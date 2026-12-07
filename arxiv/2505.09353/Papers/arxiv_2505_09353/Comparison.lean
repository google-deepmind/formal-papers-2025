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

public import Papers.arxiv_2505_09353.TrackingDFA
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Size Comparison of DSAs with Complete DFAs, Trim DFAs, and Trim DGAs

This module formalizes the remaining results of Section 4 of Keerthan, Srivathsan, Venkatesh,
and Verma, *"Deterministic Suffix-reading Automata"* (`arXiv:2505.09353`):

- **Lemma `lem:dsa-small`** (`dsa_small`): For `Σ = Fin n` (`n ≥ 1`) and
  `L_n = Σ* a₁ a₂ … aₙ`, there is a DSA of size `4 + 2n`, while any complete or trim DFA for
  `L_n` has size at least `n²` (in fact at least `(n + 1)(2n + 1)`).
- Trie expansion `DGA.toTrimDFA` showing every trim DGA `H` has an equivalent trim DFA with at
  most `∑_{t ∈ H.edges} |t.label|` edges, giving `minTrimDGASize (L_n) ≥ n (n + 1)`.
- **Theorem `thm:comparing-dsa-with-dfa-dga`** (`comparing_dsa_with_dfa_dga`):
  1. For every regular language `L` over finite `Σ`,
     `n_F^{cmp} / (2 (1 + 2 |Σ|)) ≤ n_S ≤ n_F^{cmp}` (both in `ℕ` and in `ℝ`).
  2. `n_S` is incomparable with `n_F^{trim}` and `n_G^{trim}`: for `L₃` over `Fin 3`,
     `n_S < n_F^{trim}` and `n_S < n_G^{trim}`; for `(ab)*` over `Bool`,
     `n_F^{trim} < n_S` and `n_G^{trim} < n_S`.
-/

public section

namespace Papers.arxiv_2505_09353

universe u v

/-! ### Lemma `lem:dsa-small`: The Language Family `L_n = Σ* a₁ … aₙ` -/

/-- The word `a₁ a₂ … aₙ = [0, 1, …, n - 1]` over `Fin n`. -/
public def fullWord (n : ℕ) : List (Fin n) :=
  List.finRange n

/-- The language `L_n = Σ* a₁ a₂ … aₙ` over `Σ = Fin n` (Lemma `lem:dsa-small`). -/
public def suffixPatternLang (n : ℕ) : Language (Fin n) :=
  { w | fullWord n <:+ w }

/-- Membership characterization for `suffixPatternLang`. -/
public theorem mem_suffixPatternLang_iff {n : ℕ} {w : List (Fin n)} :
    w ∈ suffixPatternLang n ↔ fullWord n <:+ w :=
  Iff.rfl

private theorem fullWord_length (n : ℕ) : (fullWord n).length = n :=
  List.length_finRange

private theorem fullWord_nodup (n : ℕ) : (fullWord n).Nodup :=
  List.nodup_finRange n

/-- `fullWord n` is unbordered: no nonempty proper prefix of `fullWord n` is a suffix of
`fullWord n`. -/
private theorem fullWord_unbordered {n : ℕ} {u : List (Fin n)}
    (hne : u ≠ []) (hpref : u <+: fullWord n) (hneFull : u ≠ fullWord n) :
    ¬ (u <:+ fullWord n) := by
  intro hsuf
  have hfn : fullWord n ≠ [] := by
    intro hnil; rw [hnil] at hpref; exact hne (List.prefix_nil.1 hpref)
  have hhead : (fullWord n).head hfn ∈ u := by
    obtain ⟨s, hs⟩ := hpref
    cases u with
    | nil => exact False.elim (hne rfl)
    | cons x xs =>
      simp only [List.cons_append] at hs
      have : (fullWord n).head hfn = x := by simp [← hs]
      rw [this]
      exact List.mem_cons_self
  exact hneFull ((fullWord_nodup n).eq_of_head_mem_of_suffix hsuf hhead)

/-- Key non-overlap lemma for `fullWord n`: if `fullWord n <:+ w₁`, then `fullWord n <:+ w₁ ++ w₂`
iff `w₂ = []` or `fullWord n <:+ w₂`. -/
private theorem fullWord_isSuffix_append_iff {n : ℕ} {w₁ w₂ : List (Fin n)}
    (hw₁ : fullWord n <:+ w₁) :
    fullWord n <:+ w₁ ++ w₂ ↔ w₂ = [] ∨ fullWord n <:+ w₂ := by
  constructor
  · intro hsuf
    by_cases hw₂ : w₂ = []
    · exact Or.inl hw₂
    · right
      by_cases hlen : (fullWord n).length ≤ w₂.length
      · exact isSuffix_of_isSuffix_of_length_le hsuf (List.suffix_append w₁ w₂) hlen
      · push Not at hlen
        -- `w₂` is a nonempty proper suffix of `fullWord n`, so `fullWord n = u ++ w₂`
        -- with `u` nonempty proper prefix of `fullWord n` and `u <:+ w₁`.
        have hw₂suf : w₂ <:+ fullWord n :=
          isSuffix_of_isSuffix_of_length_le (List.suffix_append w₁ w₂) hsuf hlen.le
        obtain ⟨u, hu⟩ := hw₂suf
        obtain ⟨p, hp⟩ := hsuf
        rw [← hu, ← List.append_assoc] at hp
        have huw₁ : u <:+ w₁ := ⟨p, List.append_cancel_right hp⟩
        have hupref : u <+: fullWord n := ⟨w₂, hu⟩
        have hune : u ≠ [] := by
          intro hnil
          rw [hnil, List.nil_append] at hu
          have := congrArg List.length hu
          omega
        have huneFull : u ≠ fullWord n := by
          intro heq
          rw [heq] at hu
          have := congrArg List.length hu
          simp only [List.length_append] at this
          have hpos : 0 < w₂.length := List.length_pos_iff.2 hw₂
          omega
        have hule : u.length ≤ (fullWord n).length := hupref.length_le
        exact False.elim (fullWord_unbordered hune hupref huneFull
          (isSuffix_of_isSuffix_of_length_le huw₁ hw₁ hule))
  · rintro (rfl | hw₂)
    · simpa using hw₁
    · exact hw₂.trans (List.suffix_append w₁ w₂)

/-- The 2-state DSA of size `4 + 2n` recognizing `L_n = Σ* a₁ … aₙ` (Lemma `lem:dsa-small`). -/
public def smallDSA (n : ℕ) (hn : 1 ≤ n) : DSA (Fin n) Bool where
  init := false
  transitions := { ⟨false, fullWord n, true⟩, ⟨true, fullWord n, true⟩ }
  accept := {true}
  nonempty_label := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    have hne : fullWord n ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      rw [fullWord_length, List.length_nil] at this
      omega
    rcases ht with rfl | rfl <;> exact hne
  deterministic := by
    intro t₁ ht₁ t₂ ht₂ _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> rfl

public theorem smallDSA_totalSize (n : ℕ) (hn : 1 ≤ n) :
    (smallDSA n hn).totalSize = 4 + 2 * n := by
  let t₁ : Transition (Fin n) Bool := ⟨false, fullWord n, true⟩
  let t₂ : Transition (Fin n) Bool := ⟨true, fullWord n, true⟩
  have hne : t₁ ≠ t₂ := fun h => Bool.noConfusion (congrArg Transition.src h)
  rw [DSA.totalSize_eq]
  change Fintype.card Bool + ({t₁, t₂} : Finset (Transition (Fin n) Bool)).card
    + ∑ t ∈ ({t₁, t₂} : Finset (Transition (Fin n) Bool)), t.label.length = 4 + 2 * n
  rw [Finset.card_pair hne, Finset.sum_pair hne]
  simp only [Fintype.card_bool, t₁, t₂, fullWord_length]
  omega

public theorem smallDSA_language (n : ℕ) (hn : 1 ≤ n) :
    (smallDSA n hn).language = suffixPatternLang n := by
  have hout : ∀ q l, l ∈ (smallDSA n hn).out q ↔ l = fullWord n := by
    intro q l
    simp only [DSA.mem_out, smallDSA, Finset.mem_insert, Finset.mem_singleton, Transition.mk.injEq]
    cases q
    · constructor
      · rintro ⟨_, ⟨_, rfl, _⟩ | ⟨h, _, _⟩⟩
        · rfl
        · cases h
      · rintro rfl; exact ⟨true, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · constructor
      · rintro ⟨_, ⟨h, _, _⟩ | ⟨_, rfl, _⟩⟩
        · cases h
        · rfl
      · rintro rfl; exact ⟨true, Or.inr ⟨rfl, rfl, rfl⟩⟩
  have hacc : ∀ (w : List (Fin n)) (q : Bool),
      w ∈ (smallDSA n hn).AcceptsFrom q ↔ (q = true ∧ w = []) ∨ fullWord n <:+ w := by
    intro w
    induction hlen : w.length using Nat.strong_induction_on generalizing w with
    | ind m ih =>
      intro q
      by_cases hno : (smallDSA n hn).HasNoMovePrefix q w
      · rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix hno]
        constructor
        · rintro ⟨rfl, hq⟩
          exact Or.inl ⟨hq, rfl⟩
        · rintro (⟨rfl, rfl⟩ | hsuf)
          · exact ⟨rfl, rfl⟩
          · exact False.elim ((DSA.hasNoMovePrefix_iff.1 hno) w (List.prefix_refl w)
              (fullWord n) ((hout q _).2 rfl) hsuf)
      · rw [DSA.hasNoMovePrefix_iff_no_move] at hno
        push Not at hno
        obtain ⟨w₁, hw₁p, t, hsrc, hmv⟩ := hno
        obtain ⟨w₂, rfl⟩ := hw₁p
        have htlbl : t.label = fullWord n := (hout q t.label).1 (hsrc ▸ hmv.longest.mem)
        have htdst : t.dst = true := by
          have htmem := hmv.mem_transitions
          simp only [smallDSA, Finset.mem_insert, Finset.mem_singleton] at htmem
          rcases htmem with rfl | rfl <;> rfl
        have hw₁suf : fullWord n <:+ w₁ := htlbl ▸ hmv.longest.isSuffix
        have hw₁ne : w₁ ≠ [] := hmv.ne_nil
        have hw₂lt : w₂.length < m := by
          have hpos : 0 < w₁.length := List.length_pos_iff.2 hw₁ne
          rw [List.length_append] at hlen
          omega
        rw [DSA.mem_acceptsFrom_of_isMove hsrc hmv, htdst, ih w₂.length hw₂lt w₂ rfl true,
          fullWord_isSuffix_append_iff hw₁suf]
        constructor
        · rintro (⟨_, rfl⟩ | hsuf)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr hsuf)
        · rintro (⟨_, hnil⟩ | h)
          · exact False.elim (hw₁ne (List.append_eq_nil_iff.1 hnil).1)
          · rcases h with rfl | hsuf
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr hsuf
  ext w
  rw [DSA.language_eq_acceptsFrom_init]
  change w ∈ (smallDSA n hn).AcceptsFrom false ↔ fullWord n <:+ w
  rw [hacc w false]
  simp

/-- Any finite trim DFA recognizing `L_n = Σ* a₁ … aₙ` (`n ≥ 1`) has at least `n + 1` states and
at least `(n + 1) * n` transitions. -/
public theorem trimDFA_card_and_edges_ge_of_suffixPatternLang {n : ℕ} {Q : Type*} [Fintype Q]
    (M : TrimDFA (Fin n) Q) (hM : M.accepts = suffixPatternLang n) :
    n + 1 ≤ Fintype.card Q ∧ (n + 1) * n ≤ M.edgeCount := by
  classical
  let pref : Fin (n + 1) → List (Fin n) := fun i => (fullWord n).take i.val
  have heval_exists : ∀ i : Fin (n + 1), ∃ q : Q, M.evalFrom M.start (pref i) = some q := by
    intro i
    have hfull : fullWord n ∈ M.accepts := by
      rw [hM, mem_suffixPatternLang_iff]
    obtain ⟨qEnd, _, hev⟩ := TrimDFA.mem_accepts_iff.1 hfull
    rw [← List.take_append_drop i.val (fullWord n), TrimDFA.evalFrom_append] at hev
    cases h : M.evalFrom M.start (pref i) with
    | none => simp [pref, h] at hev
    | some q => exact ⟨q, rfl⟩
  let qOf : Fin (n + 1) → Q := fun i => (heval_exists i).choose
  have hqOf : ∀ i, M.evalFrom M.start (pref i) = some (qOf i) :=
    fun i => (heval_exists i).choose_spec
  have hinj : Function.Injective qOf := by
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    let suf := (fullWord n).drop j.val
    have hjsuf : pref j ++ suf = fullWord n := List.take_append_drop j.val (fullWord n)
    have hjacc : pref j ++ suf ∈ M.accepts := by
      rw [hjsuf, hM, mem_suffixPatternLang_iff]
    have hiacc : pref i ++ suf ∈ M.accepts := by
      obtain ⟨qEnd, hqEnd, hev⟩ := TrimDFA.mem_accepts_iff.1 hjacc
      rw [TrimDFA.evalFrom_append, hqOf j, Option.bind_some] at hev
      refine TrimDFA.mem_accepts_iff.2 ⟨qEnd, hqEnd, ?_⟩
      rw [TrimDFA.evalFrom_append, hqOf i, hij, Option.bind_some]
      exact hev
    rw [hM, mem_suffixPatternLang_iff] at hiacc
    have hlen_le := hiacc.length_le
    simp only [fullWord_length, pref, suf, List.length_append, List.length_take,
      List.length_drop] at hlen_le
    omega
  have hcardQ : n + 1 ≤ Fintype.card Q := by
    simpa using Fintype.card_le_of_injective qOf hinj
  have hstep_some : ∀ (i : Fin (n + 1)) (a : Fin n), (M.step (qOf i) a).isSome = true := by
    intro i a
    have hmem : pref i ++ [a] ++ fullWord n ∈ M.accepts := by
      rw [hM, mem_suffixPatternLang_iff]
      exact List.suffix_append _ _
    obtain ⟨qEnd, _, hev⟩ := TrimDFA.mem_accepts_iff.1 hmem
    rw [TrimDFA.evalFrom_append, TrimDFA.evalFrom_append, hqOf i, Option.bind_some,
      TrimDFA.evalFrom_cons] at hev
    cases hs : M.step (qOf i) a with
    | none => simp [hs] at hev
    | some _ => rfl
  have hedges : (n + 1) * n ≤ M.edgeCount := by
    rw [TrimDFA.edgeCount_eq]
    let f : Fin (n + 1) × Fin n → Q × Fin n := fun p => (qOf p.1, p.2)
    have hfinj : Function.Injective f := fun p₁ p₂ h => by
      simp only [f, Prod.mk.injEq] at h
      exact Prod.ext (hinj h.1) h.2
    have hsub : Finset.univ.image f ⊆
        Finset.univ.filter (fun p : Q × Fin n => (M.step p.1 p.2).isSome) := by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨⟨i, a⟩, _, rfl⟩ := hp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hstep_some i a⟩
    calc
      (n + 1) * n = Fintype.card (Fin (n + 1) × Fin n) := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ (Finset.univ.filter (fun p : Q × Fin n => (M.step p.1 p.2).isSome)).card :=
          Finset.card_le_card hsub
  exact ⟨hcardQ, hedges⟩

/-- **Lemma `lem:dsa-small`** (Section 4): For `Σ = Fin n` (`n ≥ 1`), `L_n = Σ* a₁ … aₙ` has a
DSA of size `4 + 2n`, and any complete or trim DFA for `L_n` has size at least `n²`. -/
public theorem dsa_small (n : ℕ) (hn : 1 ≤ n) :
    (∃ A : DSA (Fin n) Bool, A.language = suffixPatternLang n ∧ A.totalSize = 4 + 2 * n) ∧
    (∀ {Q : Type*} [Fintype Q] (M : DFA (Fin n) Q),
      M.accepts = suffixPatternLang n → n ^ 2 ≤ completeDFATotalSize M) ∧
    (∀ {Q : Type*} [Fintype Q] (M : TrimDFA (Fin n) Q),
      M.accepts = suffixPatternLang n → n ^ 2 ≤ M.totalSize) := by
  refine ⟨⟨smallDSA n hn, smallDSA_language n hn, smallDSA_totalSize n hn⟩, ?_, ?_⟩
  · intro Q _ M hM
    have htrim := trimDFA_card_and_edges_ge_of_suffixPatternLang (TrimDFA.ofDFA M)
      (by rw [TrimDFA.ofDFA_accepts, hM])
    rw [← TrimDFA.ofDFA_totalSize, TrimDFA.totalSize_eq]
    nlinarith
  · intro Q _ M hM
    have htrim := trimDFA_card_and_edges_ge_of_suffixPatternLang M hM
    rw [TrimDFA.totalSize_eq]
    nlinarith

/-! ### Trie-DFA Expansion of Trim DGAs (Lower Bound on `n_G^{trim}(L_n)`) -/

section DGATrie

variable {α : Type u} {Q : Type v}

/-- Proper prefixes of outgoing DGA edge labels at state `q` (including `[]`). -/
private def dgaProperPrefixes (H : DGA α Q) (q : Q) : Set (List α) :=
  { β | β = [] ∨ ∃ t ∈ H.edges, t.src = q ∧ β <+: t.label ∧ β ≠ t.label }

/-- Nonempty proper prefixes of outgoing DGA edge labels at `q`, as a `Finset`. -/
private def dgaNonemptyProperPrefixesFinset [DecidableEq α] [DecidableEq Q]
    (H : DGA α Q) (q : Q) : Finset (List α) :=
  (H.edges.filter (fun t => t.src = q)).biUnion (fun t =>
    ((List.range (t.label.length - 1)).map (fun i => t.label.take (i + 1))).toFinset)

private theorem mem_dgaNonemptyProperPrefixesFinset [DecidableEq α] [DecidableEq Q]
    {H : DGA α Q} {q : Q} {β : List α} :
    β ∈ dgaNonemptyProperPrefixesFinset H q ↔ β ∈ dgaProperPrefixes H q ∧ β ≠ [] := by
  simp only [dgaNonemptyProperPrefixesFinset, Finset.mem_biUnion, Finset.mem_filter,
    List.mem_toFinset, List.mem_map, List.mem_range, dgaProperPrefixes, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ⟨ht, hsrc⟩, i, hi, rfl⟩
    have hlt : i + 1 < t.label.length := by omega
    have hne : t.label.take (i + 1) ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp only [List.length_take, List.length_nil] at this
      omega
    have hneL : t.label.take (i + 1) ≠ t.label := by
      intro heq
      have := congrArg List.length heq
      simp only [List.length_take] at this
      omega
    exact ⟨Or.inr ⟨t, ht, hsrc, List.take_prefix _ _, hneL⟩, hne⟩
  · rintro ⟨rfl | ⟨t, ht, hsrc, hpref, hneL⟩, hne⟩
    · exact False.elim (hne rfl)
    · have hpos : 0 < β.length := List.length_pos_iff.2 hne
      have hlt : β.length < t.label.length :=
        Nat.lt_of_le_of_ne hpref.length_le
          (fun hlen => hneL (eq_of_isPrefix_of_length_eq hpref (List.prefix_refl _) hlen))
      refine ⟨t, ⟨ht, hsrc⟩, β.length - 1, by omega, ?_⟩
      have hlen : β.length - 1 + 1 = β.length := by omega
      rw [hlen]
      obtain ⟨s, hs⟩ := hpref
      rw [← hs]
      simp

/-- State type of the trie-expanded trim DFA for a DGA `H`. -/
private structure DGATrieState (H : DGA α Q) where
  state : Q
  pref : List α
  hpref : pref ∈ dgaProperPrefixes H state

private def dgaTrieEquiv [DecidableEq α] [DecidableEq Q] (H : DGA α Q) :
    DGATrieState H ≃
      Q ⊕ Σ q : Q, { β : List α // β ∈ dgaNonemptyProperPrefixesFinset H q } where
  toFun s :=
    if h : s.pref = [] then Sum.inl s.state
    else Sum.inr ⟨s.state, ⟨s.pref, mem_dgaNonemptyProperPrefixesFinset.2 ⟨s.hpref, h⟩⟩⟩
  invFun
    | Sum.inl q => ⟨q, [], Or.inl rfl⟩
    | Sum.inr ⟨q, ⟨β, hβ⟩⟩ => ⟨q, β, (mem_dgaNonemptyProperPrefixesFinset.1 hβ).1⟩
  left_inv s := by
    cases s with | mk q β hβ =>
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv x := by
    rcases x with q | ⟨q, ⟨β, hβ⟩⟩
    · simp
    · have hne : β ≠ [] := (mem_dgaNonemptyProperPrefixesFinset.1 hβ).2
      simp [hne]

private noncomputable instance instFintypeDGATrieState [Fintype Q] (H : DGA α Q) :
    Fintype (DGATrieState H) := by
  classical
  exact Fintype.ofEquiv _ (dgaTrieEquiv H).symm

/-- Trie-DFA expansion of a trim DGA `H`: subdivides each edge `q --u--> q'` along the prefix
trie of outgoing edges at `q`. -/
private noncomputable def dgaToTrimDFA (H : DGA α Q) : TrimDFA α (DGATrieState H) where
  start := ⟨H.init, [], Or.inl rfl⟩
  accept := { s | s.state ∈ H.accept ∧ s.pref = [] }
  step s a := by
    classical
    let w := s.pref ++ [a]
    exact if h1 : ∃ t ∈ H.edges, t.src = s.state ∧ t.label = w then
      some ⟨h1.choose.dst, [], Or.inl rfl⟩
    else if h2 : w ∈ dgaProperPrefixes H s.state then
      some ⟨s.state, w, h2⟩
    else
      none

private theorem dgaToTrimDFA_evalFrom_edge (H : DGA α Q) {t : Transition α Q}
    (ht : t ∈ H.edges) :
    (dgaToTrimDFA H).evalFrom ⟨t.src, [], Or.inl rfl⟩ t.label = some ⟨t.dst, [], Or.inl rfl⟩ := by
  classical
  have hgen : ∀ u v : List α, u ++ v = t.label →
      (hu : u ∈ dgaProperPrefixes H t.src) →
      (dgaToTrimDFA H).evalFrom ⟨t.src, u, hu⟩ v = some ⟨t.dst, [], Or.inl rfl⟩ := by
    intro u v huv hu
    induction v generalizing u with
    | nil =>
      rw [List.append_nil] at huv
      rcases hu with rfl | ⟨t', ht', hsrc', hpref', hne⟩
      · exact False.elim (H.nonempty_label t ht huv.symm)
      · exact False.elim (hne (huv.trans (H.prefix_free t ht t' ht' hsrc'.symm (huv ▸ hpref'))))
    | cons a v ih =>
      rw [TrimDFA.evalFrom_cons]
      have hsplit : (u ++ [a]) ++ v = t.label := by simpa [List.append_assoc] using huv
      by_cases hv : v = []
      · subst hv
        rw [List.append_nil] at hsplit
        have h1 : ∃ t' ∈ H.edges, t'.src = t.src ∧ t'.label = u ++ [a] := ⟨t, ht, rfl, hsplit.symm⟩
        have hstep : (dgaToTrimDFA H).step ⟨t.src, u, hu⟩ a = some ⟨t.dst, [], Or.inl rfl⟩ := by
          dsimp only [dgaToTrimDFA]
          simp only [h1, ↓reduceDIte]
          obtain ⟨ht', hsrc', hlbl'⟩ := h1.choose_spec
          have hdst := H.deterministic h1.choose ht' t ht hsrc' (hlbl'.trans hsplit)
          exact congrArg some (by simp only [hdst])
        rw [hstep, Option.bind_some, TrimDFA.evalFrom_nil]
      · have hnot1 : ¬ ∃ t' ∈ H.edges, t'.src = t.src ∧ t'.label = u ++ [a] := by
          rintro ⟨t', ht', hsrc', hlbl'⟩
          have hpref : t'.label <+: t.label := ⟨v, hlbl'.symm ▸ hsplit⟩
          have heq := H.prefix_free t' ht' t ht hsrc' hpref
          have := congrArg List.length hsplit
          rw [← hlbl', heq, List.length_append] at this
          have hpos : 0 < v.length := List.length_pos_iff.2 hv
          omega
        have h2 : u ++ [a] ∈ dgaProperPrefixes H t.src := by
          refine Or.inr ⟨t, ht, rfl, ⟨v, hsplit⟩, ?_⟩
          intro heq
          have := congrArg List.length hsplit
          rw [heq, List.length_append] at this
          have hpos : 0 < v.length := List.length_pos_iff.2 hv
          omega
        have hstep : (dgaToTrimDFA H).step ⟨t.src, u, hu⟩ a = some ⟨t.src, u ++ [a], h2⟩ := by
          dsimp only [dgaToTrimDFA]
          simp only [hnot1, ↓reduceDIte, h2]
        rw [hstep, Option.bind_some]
        exact ih (u ++ [a]) hsplit h2
  exact hgen [] t.label rfl (Or.inl rfl)

private theorem dgaToTrimDFA_accepts (H : DGA α Q) :
    (dgaToTrimDFA H).accepts = H.language := by
  classical
  ext w
  rw [TrimDFA.mem_accepts_iff, DGA.mem_language_iff]
  constructor
  · -- Extract DGA run from trie-DFA run.
    rintro ⟨⟨qEnd, prefEnd, hprefEnd⟩, ⟨hqEndAcc, hprefNil⟩, hev⟩
    subst hprefNil
    have hgen : ∀ (w : List α) (q : Q) (u : List α) (hu : u ∈ dgaProperPrefixes H q),
        (dgaToTrimDFA H).evalFrom ⟨q, u, hu⟩ w = some ⟨qEnd, [], Or.inl rfl⟩ →
        H.RunFrom q (u ++ w) qEnd := by
      intro w
      induction w with
      | nil =>
        intro q u hu h
        rw [TrimDFA.evalFrom_nil, Option.some.injEq] at h
        cases h
        exact DGA.RunFrom.nil _
      | cons a w ih =>
        intro q u hu h
        rw [TrimDFA.evalFrom_cons] at h
        change ((if h1 : ∃ t ∈ H.edges, t.src = q ∧ t.label = u ++ [a] then
            some (⟨h1.choose.dst, [], Or.inl rfl⟩ : DGATrieState H)
          else if h2 : u ++ [a] ∈ dgaProperPrefixes H q then
            some ⟨q, u ++ [a], h2⟩
          else none).bind _) = _ at h
        split_ifs at h with h1 h2
        · simp only [Option.bind_some] at h
          obtain ⟨ht, hsrc, hlbl⟩ := h1.choose_spec
          have hrest := ih h1.choose.dst [] (Or.inl rfl) h
          rw [List.nil_append] at hrest
          have hcat : u ++ a :: w = h1.choose.label ++ w := by
            rw [hlbl, List.append_assoc]; rfl
          rw [hcat]
          exact DGA.RunFrom.step ht hsrc rfl hrest
        · simp only [Option.bind_some] at h
          have hrest := ih q (u ++ [a]) h2 h
          simpa [List.append_assoc] using hrest
        · simp at h
    exact ⟨qEnd, hqEndAcc, by simpa using hgen w H.init [] (Or.inl rfl) hev⟩
  · rintro ⟨qEnd, hqEndAcc, hrun⟩
    refine ⟨⟨qEnd, [], Or.inl rfl⟩, ⟨hqEndAcc, rfl⟩, ?_⟩
    have hrun_eval : ∀ {q₀ q₁ : Q} {u : List α}, H.RunFrom q₀ u q₁ →
        (dgaToTrimDFA H).evalFrom ⟨q₀, [], Or.inl rfl⟩ u = some ⟨q₁, [], Or.inl rfl⟩ := by
      intro q₀ q₁ u hr
      induction hr with
      | nil q => exact TrimDFA.evalFrom_nil _ _
      | @step q q' qEnd' w' t ht hsrc hdst _ ih =>
        rw [TrimDFA.evalFrom_append]
        have h1 := dgaToTrimDFA_evalFrom_edge H ht
        rw [hsrc, hdst] at h1
        rw [h1, Option.bind_some]
        exact ih
    exact hrun_eval hrun

/-- Every defined edge of `dgaToTrimDFA H` injects into `{ (q, γ) | γ nonempty prefix of some edge
out of q }`, giving `edgeCount ≤ ∑_{t ∈ H.edges} |t.label|`. -/
private theorem dgaToTrimDFA_edgeCount_le [Fintype α] [Fintype Q] (H : DGA α Q) :
    (dgaToTrimDFA H).edgeCount ≤ ∑ t ∈ H.edges, t.label.length := by
  classical
  rw [TrimDFA.edgeCount_eq]
  let prefFin (t : Transition α Q) : Finset (Q × List α) :=
    ((List.range t.label.length).map (fun i => (t.src, t.label.take (i + 1)))).toFinset
  let allPrefs : Finset (Q × List α) := H.edges.biUnion prefFin
  let φ : DGATrieState H × α → Q × List α := fun p => (p.1.state, p.1.pref ++ [p.2])
  have hφ_inj : Function.Injective φ := by
    intro ⟨⟨q₁, β₁, h₁⟩, a₁⟩ ⟨⟨q₂, β₂, h₂⟩, a₂⟩ h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨rfl, hlist⟩ := h
    have hβ := List.append_inj_left' hlist rfl
    have ha := List.append_inj_right' hlist rfl
    simp only [List.cons.injEq, and_true] at ha
    subst hβ; subst ha; rfl
  have hmaps : ∀ p ∈ Finset.univ.filter (fun p : DGATrieState H × α =>
      ((dgaToTrimDFA H).step p.1 p.2).isSome), φ p ∈ allPrefs := by
    intro ⟨⟨q, β, hβ⟩, a⟩ hp
    rw [Finset.mem_filter] at hp
    have hsome := hp.2
    have hex : ∃ t ∈ H.edges, t.src = q ∧ (β ++ [a]) <+: t.label := by
      change (if h1 : ∃ t ∈ H.edges, t.src = q ∧ t.label = β ++ [a] then
          some (⟨h1.choose.dst, [], Or.inl rfl⟩ : DGATrieState H)
        else if h2 : β ++ [a] ∈ dgaProperPrefixes H q then
          some ⟨q, β ++ [a], h2⟩
        else none).isSome = true at hsome
      split_ifs at hsome with h1 h2
      · obtain ⟨t, ht, hsrc, hlbl⟩ := h1
        exact ⟨t, ht, hsrc, hlbl ▸ List.prefix_refl _⟩
      · rcases h2 with hnil | ⟨t, ht, hsrc, hpref, _⟩
        · simp at hnil
        · exact ⟨t, ht, hsrc, hpref⟩
      · simp at hsome
    obtain ⟨t, ht, hsrc, hpref⟩ := hex
    rw [Finset.mem_biUnion]
    refine ⟨t, ht, ?_⟩
    simp only [prefFin, List.mem_toFinset, List.mem_map, List.mem_range, φ]
    have hle : (β ++ [a]).length ≤ t.label.length := hpref.length_le
    simp only [List.length_append, List.length_singleton] at hle
    refine ⟨β.length, by omega, ?_⟩
    refine Prod.ext hsrc ?_
    obtain ⟨s, hs⟩ := hpref
    rw [← hs]
    have hlen : (β ++ [a]).length = β.length + 1 := by simp
    rw [← hlen, List.take_left]
  calc
    (Finset.univ.filter (fun p : DGATrieState H × α =>
        ((dgaToTrimDFA H).step p.1 p.2).isSome)).card
      ≤ allPrefs.card := Finset.card_le_card_of_injOn φ hmaps (fun _ _ _ _ h => hφ_inj h)
    _ ≤ ∑ t ∈ H.edges, (prefFin t).card := Finset.card_biUnion_le
    _ ≤ ∑ t ∈ H.edges, t.label.length := Finset.sum_le_sum fun t _ => by
        calc (prefFin t).card
            ≤ ((List.range t.label.length).map
                (fun i => (t.src, t.label.take (i + 1)))).length := List.toFinset_card_le _
          _ = t.label.length := by simp

/-- Any finite trim DGA for `L_n = Σ* a₁ … aₙ` has total size at least `(n + 1) * n`. -/
public theorem dga_totalSize_ge_of_suffixPatternLang {n : ℕ} {Q : Type*} [Fintype Q]
    (H : DGA (Fin n) Q) (hH : H.language = suffixPatternLang n) :
    (n + 1) * n ≤ H.totalSize := by
  have htrim := trimDFA_card_and_edges_ge_of_suffixPatternLang (dgaToTrimDFA H)
    (by rw [dgaToTrimDFA_accepts, hH])
  have hedge := dgaToTrimDFA_edgeCount_le H
  rw [DGA.totalSize_eq]
  omega

end DGATrie

/-! ### The Language `(ab)*` (Theorem `thm:comparing-dsa-with-dfa-dga` Part 2) -/

/-- The language `(ab)*` over `Bool` (`false` represents `a`, `true` represents `b`). -/
public def abStarLang : Language Bool :=
  { w | ∃ k : ℕ, w = (List.replicate k [false, true]).flatten }

private theorem nil_mem_abStarLang : ([] : List Bool) ∈ abStarLang :=
  ⟨0, rfl⟩

private theorem ab_mem_abStarLang : ([false, true] : List Bool) ∈ abStarLang :=
  ⟨1, rfl⟩

private theorem a_not_mem_abStarLang : ([false] : List Bool) ∉ abStarLang := by
  rintro ⟨k, hk⟩
  have := congrArg List.length hk
  simp at this
  omega

private theorem b_not_mem_abStarLang : ([true] : List Bool) ∉ abStarLang := by
  rintro ⟨k, hk⟩
  have := congrArg List.length hk
  simp at this
  omega

private theorem aab_not_mem_abStarLang : ([false, false, true] : List Bool) ∉ abStarLang := by
  rintro ⟨k, hk⟩
  have := congrArg List.length hk
  simp at this
  omega

private theorem bab_not_mem_abStarLang : ([true, false, true] : List Bool) ∉ abStarLang := by
  rintro ⟨k, hk⟩
  have := congrArg List.length hk
  simp at this
  omega

private theorem ba_not_mem_abStarLang : ([true, false] : List Bool) ∉ abStarLang := by
  rintro ⟨k, hk⟩
  rcases k with _ | _ | k
  · simp at hk
  · simp at hk
  · have := congrArg List.length hk; simp at this

/-- A 2-state trim DFA of total size `6` recognizing `(ab)*`. -/
private def abStarTrimDFA : TrimDFA Bool Bool where
  start := false
  accept := {false}
  step
    | false, false => some true
    | true, true => some false
    | _, _ => none

private theorem abStarTrimDFA_accepts : abStarTrimDFA.accepts = abStarLang := by
  have hstep2 : ∀ w, abStarTrimDFA.evalFrom false ([false, true] ++ w) =
      abStarTrimDFA.evalFrom false w := fun w => by
    simp only [List.cons_append, List.nil_append, TrimDFA.evalFrom_cons, abStarTrimDFA,
      Option.bind_some]
  ext w
  rw [TrimDFA.mem_accepts_iff]
  constructor
  · rintro ⟨q, hq, hev⟩
    have hq' : q = false := hq
    subst hq'
    induction hlen : w.length using Nat.strong_induction_on generalizing w with
    | ind m ih =>
      rcases w with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · exact ⟨0, rfl⟩
      · cases x <;>
          simp only [TrimDFA.evalFrom_cons, TrimDFA.evalFrom_nil, abStarTrimDFA,
            Option.bind_some, Option.bind_none, Option.some.injEq] at hev <;>
          cases hev
      · cases x <;> cases y <;>
          simp only [TrimDFA.evalFrom_cons, abStarTrimDFA, Option.bind_some,
            Option.bind_none] at hev
        · cases hev
        · obtain ⟨k, hk⟩ := ih rest.length (by simp at hlen; omega) rest hev rfl
          refine ⟨k + 1, ?_⟩
          simp [List.replicate_succ, hk]
        · cases hev
        · cases hev
  · rintro ⟨k, rfl⟩
    refine ⟨false, rfl, ?_⟩
    induction k with
    | zero => exact TrimDFA.evalFrom_nil _ _
    | succ k ih =>
      change abStarTrimDFA.evalFrom false _ = some false
      rw [List.replicate_succ, List.flatten_cons, hstep2]
      exact ih

private theorem abStarTrimDFA_totalSize : abStarTrimDFA.totalSize = 6 := by
  rw [TrimDFA.totalSize_eq, TrimDFA.edgeCount_eq]
  decide

/-- A 1-state trim DGA of total size `4` recognizing `(ab)*`. -/
private def abStarDGA : DGA Bool Unit where
  init := ()
  edges := { ⟨(), [false, true], ()⟩ }
  accept := {()}
  nonempty_label := by
    intro t ht; simp only [Finset.mem_singleton] at ht; subst ht; decide
  deterministic := by intro _ _ _ _ _ _; rfl
  prefix_free := by
    intro t₁ ht₁ t₂ ht₂ _ _
    simp only [Finset.mem_singleton] at ht₁ ht₂
    subst ht₁; subst ht₂; rfl

private theorem abStarDGA_language : abStarDGA.language = abStarLang := by
  ext w
  rw [DGA.mem_language_iff]
  constructor
  · rintro ⟨_, _, hrun⟩
    have hrun_mem : ∀ {q₁ q₂ : Unit} {u : List Bool}, abStarDGA.RunFrom q₁ u q₂ →
        u ∈ abStarLang := by
      intro q₁ q₂ u hr
      induction hr with
      | nil _ => exact ⟨0, rfl⟩
      | @step _ _ _ w' t ht _ _ _ ih =>
        simp only [abStarDGA, Finset.mem_singleton] at ht
        subst ht
        obtain ⟨k, rfl⟩ := ih
        exact ⟨k + 1, by simp [List.replicate_succ]⟩
    exact hrun_mem hrun
  · rintro ⟨k, rfl⟩
    refine ⟨(), rfl, ?_⟩
    induction k with
    | zero => exact DGA.RunFrom.nil ()
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons]
      exact DGA.RunFrom.step (t := ⟨(), [false, true], ()⟩)
        (Finset.mem_singleton_self _) rfl rfl ih

private theorem abStarDGA_totalSize : abStarDGA.totalSize = 4 := by
  rw [DGA.totalSize_eq]
  decide

/-- Every finite DSA recognizing `(ab)*` has total size at least `10` (in particular strictly
larger than `n_F^{trim}((ab)*) ≤ 6` and `n_G^{trim}((ab)*) ≤ 4`). -/
public theorem dsa_totalSize_ge_of_abStarLang {Q : Type*} [Fintype Q]
    (A : DSA Bool Q) (hA : A.language = abStarLang) : 10 ≤ A.totalSize := by
  classical
  have hinit_acc : A.init ∈ A.accept := by
    have h0 : ([] : List Bool) ∈ A.AcceptsFrom A.init := by
      rw [← DSA.language_eq_acceptsFrom_init, hA]; exact nil_mem_abStarLang
    exact DSA.mem_acceptsFrom_nil.1 h0
  -- Helper: any word accepted from `q` that is nonempty triggers a first move.
  have exists_first_move : ∀ {q : Q} {w : List Bool}, w ≠ [] → w ∈ A.AcceptsFrom q →
      ∃ t w₁ w₂, t.src = q ∧ w = w₁ ++ w₂ ∧ A.IsMove t w₁ ∧ w₂ ∈ A.AcceptsFrom t.dst := by
    intro q w hwne hwacc
    obtain ⟨qEnd, hqEnd, hrun⟩ := DSA.mem_acceptsFrom_iff.1 hwacc
    cases hrun with
    | stop _ => exact False.elim (hwne rfl)
    | @step _ q' _ w₁ w₂ _ t hsrc hdst hmv hrest =>
      exact ⟨t, w₁, w₂, hsrc, rfl, hmv, DSA.mem_acceptsFrom_iff.2 ⟨qEnd, hqEnd, hdst ▸ hrest⟩⟩
  -- Helper: a single-letter label `[c] ∈ A.out q` always gives a move on `[c]`.
  have move_of_singleton : ∀ {q q' : Q} {c : Bool},
      (⟨q, [c], q'⟩ : Transition Bool Q) ∈ A.transitions →
      A.IsMove ⟨q, [c], q'⟩ [c] := by
    intro q q' c ht
    refine ⟨ht, ⟨DSA.mem_out.2 ⟨q', ht⟩, List.suffix_refl _, fun l _ hls => hls.length_le⟩, ?_⟩
    intro u hu hne l hl hlu
    rcases u with _ | ⟨x, xs⟩
    · exact A.ne_nil_of_mem_out hl (List.suffix_nil.1 hlu)
    · have hle := hu.length_le
      have hlen : (x :: xs).length = 1 := by
        simp only [List.length_cons, List.length_nil] at hle ⊢; omega
      exact hne (eq_of_isPrefix_of_length_eq hu (List.prefix_refl _) hlen)
  -- Helper: if `[a]` is not in `A.out q`, `[b]` is in `A.out q`, and `[a, b]` is not in `A.out q`,
  -- then `(q, [b], q')` moves on `[a, b]`.
  have move_pair_of_snd : ∀ {q q' : Q} {a b : Bool},
      (⟨q, [b], q'⟩ : Transition Bool Q) ∈ A.transitions →
      [a] ∉ A.out q → [a, b] ∉ A.out q →
      A.IsMove ⟨q, [b], q'⟩ [a, b] := by
    intro q q' a b ht hna hnab
    refine ⟨ht, ⟨DSA.mem_out.2 ⟨q', ht⟩, ⟨[a], rfl⟩, ?_⟩, ?_⟩
    · intro l hl hls
      have hle := hls.length_le
      rcases l with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · exact False.elim (A.ne_nil_of_mem_out hl rfl)
      · simp
      · rcases ys with _ | ⟨z, zs⟩
        · have heq : [x, y] = [a, b] := eq_of_isSuffix_of_length_eq hls (List.suffix_refl _) rfl
          exact False.elim (hnab (heq ▸ hl))
        · simp at hle
    · intro u hu hne l hl hlu
      rcases u with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · exact A.ne_nil_of_mem_out hl (List.suffix_nil.1 hlu)
      · obtain ⟨s, hs⟩ := hu
        simp only [List.cons_append, List.cons.injEq] at hs
        rcases hs with ⟨rfl, _⟩
        have hlen := hlu.length_le
        rcases l with _ | ⟨z, zs⟩
        · exact A.ne_nil_of_mem_out hl rfl
        · rcases zs with _ | ⟨w, ws⟩
          · have heq : [z] = [x] := eq_of_isSuffix_of_length_eq hlu (List.suffix_refl _) rfl
            exact hna (heq ▸ hl)
          · simp at hlen
      · have hle := hu.length_le
        have hlen : (x :: y :: ys).length = 2 := by
          simp only [List.length_cons, List.length_nil] at hle ⊢; omega
        exact hne (eq_of_isPrefix_of_length_eq hu (List.prefix_refl _) hlen)
  -- Helper: size bound from a subset of transitions.
  have size_ge_of_subset : ∀ {S : Finset (Transition Bool Q)},
      S ⊆ A.transitions → 2 ≤ Fintype.card Q →
      2 + S.card + ∑ t ∈ S, t.label.length ≤ A.totalSize := by
    intro S hsub hQ
    rw [DSA.totalSize_eq]
    have h1 := Finset.card_le_card hsub
    have h2 : ∑ t ∈ S, t.label.length ≤ ∑ t ∈ A.transitions, t.label.length :=
      Finset.sum_le_sum_of_subset hsub
    omega
  -- First, inspect the accepting run of `[false, true]` from `A.init`.
  have hab : ([false, true] : List Bool) ∈ A.AcceptsFrom A.init := by
    rw [← DSA.language_eq_acceptsFrom_init, hA]; exact ab_mem_abStarLang
  obtain ⟨t₁, w₁, w₂, hsrc₁, hw₁₂, hmv₁, hw₂acc⟩ := exists_first_move (by decide) hab
  have hw₁ne : w₁ ≠ [] := hmv₁.ne_nil
  rcases w₁ with _ | ⟨x₁, _ | ⟨x₂, xs⟩⟩
  · exact False.elim (hw₁ne rfl)
  · -- Case A: `w₁ = [false]`, `w₂ = [true]`.
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw₁₂
    obtain ⟨rfl, rfl⟩ := hw₁₂
    have ht₁lbl : t₁.label = [false] := by
      have hlen := hmv₁.longest.isSuffix.length_le
      have hne := A.nonempty_label t₁ hmv₁.mem_transitions
      rcases hl : t₁.label with _ | ⟨c, cs⟩
      · exact False.elim (hne hl)
      · rcases cs with _ | ⟨d, ds⟩
        · exact eq_of_isSuffix_of_length_eq (hl ▸ hmv₁.longest.isSuffix) (List.suffix_refl _) rfl
        · rw [hl] at hlen; simp at hlen
    -- `t₁.dst ∉ A.accept`, because otherwise `[false]` would be accepted!
    have hq₁_not_acc : t₁.dst ∉ A.accept := by
      intro hacc
      have hfalse : ([false] : List Bool) ∈ A.language := by
        rw [DSA.language_eq_acceptsFrom_init, show ([false] : List Bool) = [false] ++ [] from rfl,
          DSA.mem_acceptsFrom_of_isMove hsrc₁ hmv₁, DSA.mem_acceptsFrom_nil]
        exact hacc
      rw [hA] at hfalse
      exact a_not_mem_abStarLang hfalse
    have hq₁_ne : t₁.dst ≠ A.init := fun h => hq₁_not_acc (h ▸ hinit_acc)
    have hcardQ : 2 ≤ Fintype.card Q := by
      have hsub : ({A.init, t₁.dst} : Finset Q) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hq₁_ne.symm, Finset.card_univ] at this
      exact this
    -- From `t₁.dst`, `[true]` is accepted, so `(t₁.dst, [true], q₂)` exists with `q₂ ∈ A.accept`.
    obtain ⟨t₂, u₁, u₂, hsrc₂, hu₁₂, hmv₂, hu₂acc⟩ := exists_first_move (by decide) hw₂acc
    have hu₁eq : u₁ = [true] ∧ u₂ = [] := by
      rcases u₁ with _ | ⟨y, _ | ⟨z, zs⟩⟩
      · exact False.elim (hmv₂.ne_nil rfl)
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hu₁₂
        exact ⟨congrArg (fun x => [x]) hu₁₂.1.symm, hu₁₂.2.symm⟩
      · have := congrArg List.length hu₁₂; simp at this
    obtain ⟨rfl, rfl⟩ := hu₁eq
    have ht₂lbl : t₂.label = [true] := by
      have hlen := hmv₂.longest.isSuffix.length_le
      have hne := A.nonempty_label t₂ hmv₂.mem_transitions
      rcases hl : t₂.label with _ | ⟨c, cs⟩
      · exact False.elim (hne hl)
      · rcases cs with _ | ⟨d, ds⟩
        · exact eq_of_isSuffix_of_length_eq (hl ▸ hmv₂.longest.isSuffix) (List.suffix_refl _) rfl
        · rw [hl] at hlen; simp at hlen
    -- Either `[true] ∈ A.out A.init` or `[true, false] ∈ A.out A.init` (else `bab` is accepted!).
    have hex₃ : ∃ t₃ ∈ A.transitions, t₃.src = A.init ∧
        (t₃.label = [true] ∨ t₃.label = [true, false]) := by
      by_contra hnot
      push Not at hnot
      have hnb : ([true] : List Bool) ∉ A.out A.init := fun h => by
        obtain ⟨q', hmem⟩ := DSA.mem_out.1 h
        exact (hnot ⟨A.init, [true], q'⟩ hmem rfl).1 rfl
      have hnba : ([true, false] : List Bool) ∉ A.out A.init := fun h => by
        obtain ⟨q', hmem⟩ := DSA.mem_out.1 h
        exact (hnot ⟨A.init, [true, false], q'⟩ hmem rfl).2 rfl
      have ht₁' : (⟨A.init, [false], t₁.dst⟩ : Transition Bool Q) ∈ A.transitions := by
        convert hmv₁.mem_transitions using 1; exact Transition.ext hsrc₁.symm ht₁lbl.symm rfl
      have hmv_ba := move_pair_of_snd ht₁' hnb hnba
      have hbab : ([true, false, true] : List Bool) ∈ A.language := by
        rw [DSA.language_eq_acceptsFrom_init,
          show ([true, false, true] : List Bool) = [true, false] ++ [true] from rfl,
          DSA.mem_acceptsFrom_of_isMove (t := ⟨A.init, [false], t₁.dst⟩) rfl hmv_ba]
        exact hw₂acc
      rw [hA] at hbab
      exact bab_not_mem_abStarLang hbab
    -- Either `[false] ∈ A.out t₁.dst` or `[false, true] ∈ A.out t₁.dst` (else `aab` is accepted!).
    have hex₄ : ∃ t₄ ∈ A.transitions, t₄.src = t₁.dst ∧
        (t₄.label = [false] ∨ t₄.label = [false, true]) := by
      by_contra hnot
      push Not at hnot
      have hna : ([false] : List Bool) ∉ A.out t₁.dst := fun h => by
        obtain ⟨q', hmem⟩ := DSA.mem_out.1 h
        exact (hnot ⟨t₁.dst, [false], q'⟩ hmem rfl).1 rfl
      have hnab : ([false, true] : List Bool) ∉ A.out t₁.dst := fun h => by
        obtain ⟨q', hmem⟩ := DSA.mem_out.1 h
        exact (hnot ⟨t₁.dst, [false, true], q'⟩ hmem rfl).2 rfl
      have ht₂' : (⟨t₁.dst, [true], t₂.dst⟩ : Transition Bool Q) ∈ A.transitions := by
        convert hmv₂.mem_transitions using 1; exact Transition.ext hsrc₂.symm ht₂lbl.symm rfl
      have hmv_ab := move_pair_of_snd ht₂' hna hnab
      have haab : ([false, false, true] : List Bool) ∈ A.language := by
        rw [DSA.language_eq_acceptsFrom_init,
          show ([false, false, true] : List Bool) = [false] ++ ([false, true] ++ []) from rfl,
          DSA.mem_acceptsFrom_of_isMove hsrc₁ hmv₁,
          DSA.mem_acceptsFrom_of_isMove (t := ⟨t₁.dst, [true], t₂.dst⟩) rfl hmv_ab]
        exact hu₂acc
      rw [hA] at haab
      exact aab_not_mem_abStarLang haab
    obtain ⟨t₃, ht₃, hsrc₃, hlbl₃⟩ := hex₃
    obtain ⟨t₄, ht₄, hsrc₄, hlbl₄⟩ := hex₄
    -- The four transitions `t₁, t₂, t₃, t₄` are pairwise distinct.
    have h12 : t₁ ≠ t₂ := fun h =>
      hq₁_ne (hsrc₂.symm.trans ((congrArg Transition.src h).symm.trans hsrc₁))
    have h13 : t₁ ≠ t₃ := fun h => by
      rw [← h, ht₁lbl] at hlbl₃; rcases hlbl₃ with h' | h' <;> cases h'
    have h14 : t₁ ≠ t₄ := fun h =>
      hq₁_ne (hsrc₄.symm.trans ((congrArg Transition.src h).symm.trans hsrc₁))
    have h23 : t₂ ≠ t₃ := fun h =>
      hq₁_ne (hsrc₂.symm.trans ((congrArg Transition.src h).trans hsrc₃))
    have h24 : t₂ ≠ t₄ := fun h => by
      rw [← h, ht₂lbl] at hlbl₄; rcases hlbl₄ with h' | h' <;> cases h'
    have h34 : t₃ ≠ t₄ := fun h =>
      hq₁_ne (hsrc₄.symm.trans ((congrArg Transition.src h).symm.trans hsrc₃))
    let S : Finset (Transition Bool Q) := {t₁, t₂, t₃, t₄}
    have hSsub : S ⊆ A.transitions := by
      intro t ht
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact hmv₁.mem_transitions
      · exact hmv₂.mem_transitions
      · exact ht₃
      · exact ht₄
    have hScard : S.card = 4 := by
      simp [S, h12, h13, h14, h23, h24, h34]
    have hSsum : 4 ≤ ∑ t ∈ S, t.label.length := by
      have hpos : ∀ t ∈ S, 1 ≤ t.label.length := fun t ht =>
        List.length_pos_iff.2 (A.nonempty_label t (hSsub ht))
      calc 4 = S.card := hScard.symm
        _ = ∑ _t ∈ S, 1 := by simp
        _ ≤ ∑ t ∈ S, t.label.length := Finset.sum_le_sum hpos
    have hle := size_ge_of_subset hSsub hcardQ
    omega
  · -- Case B: `w₁ = [false, true]`, `w₂ = []`.
    rcases xs with _ | ⟨x₃, xs'⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw₁₂
      obtain ⟨rfl, rfl, rfl⟩ := hw₁₂
      have hna : ([false] : List Bool) ∉ A.out A.init := fun h =>
        hmv₁.no_proper_prefix [false] ⟨[true], rfl⟩ (by decide) [false] (hsrc₁ ▸ h)
          (List.suffix_refl _)
      have ht₁lbl : t₁.label = [false, true] := by
        have hlen := hmv₁.longest.isSuffix.length_le
        have hne := A.nonempty_label t₁ hmv₁.mem_transitions
        rcases hl : t₁.label with _ | ⟨c, _ | ⟨d, ds⟩⟩
        · exact False.elim (hne hl)
        · -- `t₁.label = [c]` must be `[true]` (suffix of `[false, true]`), which accepts `[true]`!
          have hc : [c] = [true] :=
            eq_of_isSuffix_of_length_eq (hl ▸ hmv₁.longest.isSuffix) ⟨[false], rfl⟩ rfl
          have ht' : (⟨A.init, [true], t₁.dst⟩ : Transition Bool Q) ∈ A.transitions := by
            convert hmv₁.mem_transitions using 1
            exact Transition.ext hsrc₁.symm (hl.trans hc).symm rfl
          have hbacc : ([true] : List Bool) ∈ A.language := by
            rw [DSA.language_eq_acceptsFrom_init,
              show ([true] : List Bool) = [true] ++ [] from rfl,
              DSA.mem_acceptsFrom_of_isMove (t := ⟨A.init, [true], t₁.dst⟩) rfl
                (move_of_singleton ht')]
            exact hw₂acc
          rw [hA] at hbacc
          exact False.elim (b_not_mem_abStarLang hbacc)
        · rcases ds with _ | ⟨e, es⟩
          · exact eq_of_isSuffix_of_length_eq (hl ▸ hmv₁.longest.isSuffix) (List.suffix_refl _) rfl
          · rw [hl] at hlen; simp at hlen
      -- Must have at least one transition in `A.out A.init` among `{[true], [true, false],
      -- [true, false, true]}` (else `bab` is accepted!).
      have hex₂ : ∃ t₂ ∈ A.transitions, t₂.src = A.init ∧
          (t₂.label = [true] ∨ t₂.label = [true, false] ∨ t₂.label = [true, false, true]) := by
        by_contra hnot
        push Not at hnot
        have hnb : ([true] : List Bool) ∉ A.out A.init := fun h => by
          obtain ⟨q', hmem⟩ := DSA.mem_out.1 h
          exact (hnot ⟨A.init, [true], q'⟩ hmem rfl).1 rfl
        have hnba : ([true, false] : List Bool) ∉ A.out A.init := fun h => by
          obtain ⟨q', hmem⟩ := DSA.mem_out.1 h
          exact (hnot ⟨A.init, [true, false], q'⟩ hmem rfl).2.1 rfl
        have hnbab : ([true, false, true] : List Bool) ∉ A.out A.init := fun h => by
          obtain ⟨q', hmem⟩ := DSA.mem_out.1 h
          exact (hnot ⟨A.init, [true, false, true], q'⟩ hmem rfl).2.2 rfl
        have hmv_bab : A.IsMove t₁ [true, false, true] := by
          refine ⟨hmv₁.mem_transitions, ⟨hmv₁.longest.mem, ht₁lbl ▸ ⟨[true], rfl⟩, ?_⟩, ?_⟩
          · intro l hl hls
            rw [hsrc₁] at hl
            rw [ht₁lbl]
            have hle := hls.length_le
            rcases l with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, cs⟩⟩⟩
            · exact False.elim (A.ne_nil_of_mem_out hl rfl)
            · simp
            · simp
            · rcases cs with _ | ⟨c₄, cs'⟩
              · have heq : [c₁, c₂, c₃] = [true, false, true] :=
                  eq_of_isSuffix_of_length_eq hls (List.suffix_refl _) rfl
                exact False.elim (hnbab (heq ▸ hl))
              · simp at hle
          · intro u hu hne l hl hlu
            rw [hsrc₁] at hl
            rcases u with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, cs⟩⟩⟩
            · exact A.ne_nil_of_mem_out hl (List.suffix_nil.1 hlu)
            · obtain ⟨s, hs⟩ := hu; simp only [List.cons_append, List.cons.injEq] at hs
              obtain ⟨rfl, _⟩ := hs
              have hle := hlu.length_le
              rcases l with _ | ⟨d, ds⟩
              · exact A.ne_nil_of_mem_out hl rfl
              · rcases ds with _ | ⟨e, es⟩
                · have heq := eq_of_isSuffix_of_length_eq hlu (List.suffix_refl _) rfl
                  exact hnb (heq ▸ hl)
                · simp at hle
            · obtain ⟨s, hs⟩ := hu; simp only [List.cons_append, List.cons.injEq] at hs
              obtain ⟨rfl, rfl, _⟩ := hs
              have hle := hlu.length_le
              rcases l with _ | ⟨d₁, _ | ⟨d₂, ds⟩⟩
              · exact A.ne_nil_of_mem_out hl rfl
              · have heq := eq_of_isSuffix_of_length_eq hlu ⟨[true], rfl⟩ rfl
                exact hna (heq ▸ hl)
              · rcases ds with _ | ⟨e, es⟩
                · have heq := eq_of_isSuffix_of_length_eq hlu (List.suffix_refl _) rfl
                  exact hnba (heq ▸ hl)
                · simp at hle
            · have hle := hu.length_le
              have hlen : (c₁ :: c₂ :: c₃ :: cs).length = 3 := by
                simp only [List.length_cons, List.length_nil] at hle ⊢; omega
              exact hne (eq_of_isPrefix_of_length_eq hu (List.prefix_refl _) hlen)
        have hbab : ([true, false, true] : List Bool) ∈ A.language := by
          rw [DSA.language_eq_acceptsFrom_init,
            show ([true, false, true] : List Bool) = [true, false, true] ++ [] from rfl,
            DSA.mem_acceptsFrom_of_isMove hsrc₁ hmv_bab]
          exact hw₂acc
        rw [hA] at hbab
        exact bab_not_mem_abStarLang hbab
      -- Must have at least one transition in `A.out A.init` among `{[false, false],
      -- [false, false, true]}` (else `aab` is accepted!).
      have hex₃ : ∃ t₃ ∈ A.transitions, t₃.src = A.init ∧
          (t₃.label = [false, false] ∨ t₃.label = [false, false, true]) := by
        by_contra hnot
        push Not at hnot
        have hnaa : ([false, false] : List Bool) ∉ A.out A.init := fun h => by
          obtain ⟨q', hmem⟩ := DSA.mem_out.1 h
          exact (hnot ⟨A.init, [false, false], q'⟩ hmem rfl).1 rfl
        have hnaab : ([false, false, true] : List Bool) ∉ A.out A.init := fun h => by
          obtain ⟨q', hmem⟩ := DSA.mem_out.1 h
          exact (hnot ⟨A.init, [false, false, true], q'⟩ hmem rfl).2 rfl
        have hmv_aab : A.IsMove t₁ [false, false, true] := by
          refine ⟨hmv₁.mem_transitions, ⟨hmv₁.longest.mem, ht₁lbl ▸ ⟨[false], rfl⟩, ?_⟩, ?_⟩
          · intro l hl hls
            rw [hsrc₁] at hl
            rw [ht₁lbl]
            have hle := hls.length_le
            rcases l with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, cs⟩⟩⟩
            · exact False.elim (A.ne_nil_of_mem_out hl rfl)
            · simp
            · simp
            · rcases cs with _ | ⟨c₄, cs'⟩
              · have heq := eq_of_isSuffix_of_length_eq hls (List.suffix_refl _) rfl
                exact False.elim (hnaab (heq ▸ hl))
              · simp at hle
          · intro u hu hne l hl hlu
            rw [hsrc₁] at hl
            rcases u with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, cs⟩⟩⟩
            · exact A.ne_nil_of_mem_out hl (List.suffix_nil.1 hlu)
            · obtain ⟨s, hs⟩ := hu; simp only [List.cons_append, List.cons.injEq] at hs
              obtain ⟨rfl, _⟩ := hs
              have hle := hlu.length_le
              rcases l with _ | ⟨d, ds⟩
              · exact A.ne_nil_of_mem_out hl rfl
              · rcases ds with _ | ⟨e, es⟩
                · have heq := eq_of_isSuffix_of_length_eq hlu (List.suffix_refl _) rfl
                  exact hna (heq ▸ hl)
                · simp at hle
            · obtain ⟨s, hs⟩ := hu; simp only [List.cons_append, List.cons.injEq] at hs
              obtain ⟨rfl, rfl, _⟩ := hs
              have hle := hlu.length_le
              rcases l with _ | ⟨d₁, _ | ⟨d₂, ds⟩⟩
              · exact A.ne_nil_of_mem_out hl rfl
              · have heq := eq_of_isSuffix_of_length_eq hlu ⟨[false], rfl⟩ rfl
                exact hna (heq ▸ hl)
              · rcases ds with _ | ⟨e, es⟩
                · have heq := eq_of_isSuffix_of_length_eq hlu (List.suffix_refl _) rfl
                  exact hnaa (heq ▸ hl)
                · simp at hle
            · have hle := hu.length_le
              have hlen : (c₁ :: c₂ :: c₃ :: cs).length = 3 := by
                simp only [List.length_cons, List.length_nil] at hle ⊢; omega
              exact hne (eq_of_isPrefix_of_length_eq hu (List.prefix_refl _) hlen)
        have haab : ([false, false, true] : List Bool) ∈ A.language := by
          rw [DSA.language_eq_acceptsFrom_init,
            show ([false, false, true] : List Bool) = [false, false, true] ++ [] from rfl,
            DSA.mem_acceptsFrom_of_isMove hsrc₁ hmv_aab]
          exact hw₂acc
        rw [hA] at haab
        exact aab_not_mem_abStarLang haab
      obtain ⟨t₂, ht₂, hsrc₂, hlbl₂⟩ := hex₂
      obtain ⟨t₃, ht₃, hsrc₃, hlbl₃⟩ := hex₃
      -- Also `A` must have at least 2 states (if `Q = {A.init}`, then `t₂.dst = A.init ∈ A.accept`
      -- accepts `t₂.label ∈ {[true], [true, false], [true, false, true]}`, contradiction!).
      have hcardQ : 2 ≤ Fintype.card Q := by
        by_contra hlt
        have hsub : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.1 (by omega)
        -- Look at the first move of `A` on `[true, false, true]`:
        -- Since `t₂.label` is a prefix of `[true, false, true]`, some move fires from `A.init`
        -- on a prefix of `[true, false, true]` and lands in `A.init ∈ A.accept`!
        have hnotno : ¬ A.HasNoMovePrefix A.init [true, false, true] := by
          intro hno
          have hpref : t₂.label <+: [true, false, true] := by
            rcases hlbl₂ with h | h | h <;> rw [h]
            · exact ⟨[false, true], rfl⟩
            · exact ⟨[true], rfl⟩
          exact (DSA.hasNoMovePrefix_iff.1 hno) t₂.label hpref t₂.label
            (DSA.mem_out.2 ⟨t₂.dst, hsrc₂ ▸ ht₂⟩) (List.suffix_refl _)
        rw [DSA.hasNoMovePrefix_iff_no_move] at hnotno
        push Not at hnotno
        obtain ⟨u, hupref, t, hsrc, hmv⟩ := hnotno
        have hdst : t.dst = A.init := Subsingleton.elim _ _
        have huacc : u ∈ A.language := by
          rw [DSA.language_eq_acceptsFrom_init, show u = u ++ [] from (List.append_nil u).symm,
            DSA.mem_acceptsFrom_of_isMove hsrc hmv, hdst, DSA.mem_acceptsFrom_nil]
          exact hinit_acc
        rw [hA] at huacc
        have hune : u ≠ [] := hmv.ne_nil
        rcases u with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, cs⟩⟩⟩
        · exact hune rfl
        · obtain ⟨s, hs⟩ := hupref; simp only [List.cons_append, List.cons.injEq] at hs
          rw [hs.1] at huacc; exact b_not_mem_abStarLang huacc
        · obtain ⟨s, hs⟩ := hupref; simp only [List.cons_append, List.cons.injEq] at hs
          rw [hs.1, hs.2.1] at huacc; exact ba_not_mem_abStarLang huacc
        · rcases cs with _ | ⟨c₄, cs'⟩
          · obtain ⟨s, hs⟩ := hupref; simp only [List.cons_append, List.cons.injEq] at hs
            rw [hs.1, hs.2.1, hs.2.2.1] at huacc; exact bab_not_mem_abStarLang huacc
          · have := hupref.length_le; simp at this
      have h12 : t₁ ≠ t₂ := fun h => by
        rw [← h, ht₁lbl] at hlbl₂; rcases hlbl₂ with h' | h' | h' <;> cases h'
      have h13 : t₁ ≠ t₃ := fun h => by
        rw [← h, ht₁lbl] at hlbl₃; rcases hlbl₃ with h' | h' <;> cases h'
      have h23 : t₂ ≠ t₃ := fun h => by
        rw [← h] at hlbl₃
        rcases hlbl₂ with h' | h' | h' <;> rcases hlbl₃ with h'' | h'' <;>
          rw [h'] at h'' <;> cases h''
      let S : Finset (Transition Bool Q) := {t₁, t₂, t₃}
      have hSsub : S ⊆ A.transitions := by
        intro t ht
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact hmv₁.mem_transitions
        · exact ht₂
        · exact ht₃
      have hScard : S.card = 3 := by simp [S, h12, h13, h23]
      have hSsum : 5 ≤ ∑ t ∈ S, t.label.length := by
        have hlen1 : t₁.label.length = 2 := by rw [ht₁lbl]; rfl
        have hlen2 : 1 ≤ t₂.label.length := by
          rcases hlbl₂ with h | h | h <;> rw [h] <;> decide
        have hlen3 : 2 ≤ t₃.label.length := by
          rcases hlbl₃ with h | h <;> rw [h] <;> decide
        have hsum_eq : ∑ t ∈ S, t.label.length =
            t₁.label.length + (t₂.label.length + t₃.label.length) := by
          have h123 : t₁ ∉ ({t₂, t₃} : Finset (Transition Bool Q)) := by
            simp [h12, h13]
          simp only [S, Finset.sum_insert h123, Finset.sum_pair h23]
        omega
      have hle := size_ge_of_subset hSsub hcardQ
      omega
    · have := congrArg List.length hw₁₂; simp at this

/-! ### Theorem `thm:comparing-dsa-with-dfa-dga` -/

/-- **Theorem `thm:comparing-dsa-with-dfa-dga`** (Section 4):
1. For any regular language `L` over a finite alphabet `Σ`,
   `n_F^{cmp} ≤ 2 (1 + 2 |Σ|) n_S` (equivalently `n_F^{cmp} / (2 (1 + 2 |Σ|)) ≤ n_S`) and
   `n_S ≤ n_F^{cmp}`.
2. There is no fixed ordering between `n_S` and `n_F^{trim}, n_G^{trim}`:
   - for `L₃ = (Fin 3)* [0, 1, 2]`, `n_S < n_F^{trim}` and `n_S < n_G^{trim}`;
   - for `(ab)*` over `Bool`, `n_F^{trim} < n_S` and `n_G^{trim} < n_S`. -/
public theorem comparing_dsa_with_dfa_dga_part1 {α : Type u} [Fintype α] {L : Language α}
    (hreg : L.IsRegular) :
    minCompleteDFASize L ≤ 2 * (1 + 2 * Fintype.card α) * minDSASize L ∧
    ((minCompleteDFASize L : ℝ) / (2 * (1 + 2 * (Fintype.card α : ℝ))) ≤ (minDSASize L : ℝ)) ∧
    minDSASize L ≤ minCompleteDFASize L := by
  classical
  -- First obtain a minimal complete DFA for `L`.
  have hexDFA : ∃ (n : ℕ) (M : DFA α (Fin n)), M.accepts = L := by
    rw [Language.isRegular_iff.{_, 0}] at hreg
    obtain ⟨Q, _, M, rfl⟩ := hreg
    let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
    exact ⟨Fintype.card Q, M.reindex e, M.accepts_reindex e⟩
  obtain ⟨nF, MF, hMFacc, hMFsize⟩ := exists_minCompleteDFASize hexDFA
  have hS_le_F : minDSASize L ≤ minCompleteDFASize L := by
    rw [← hMFsize, ← DSA.ofCompleteDFA_totalSize MF, ← hMFacc, ← DSA.ofCompleteDFA_language MF]
    exact minDSASize_le (DSA.ofCompleteDFA MF)
  -- Next obtain a minimal DSA for `L`.
  have hexDSA : ∃ (n : ℕ) (A : DSA α (Fin n)), A.language = L :=
    ⟨nF, DSA.ofCompleteDFA MF, (DSA.ofCompleteDFA_language MF).trans hMFacc⟩
  obtain ⟨nS, AS, hASlang, hASsize⟩ := exists_minDSASize hexDSA
  have hF_le : minCompleteDFASize L ≤ 2 * (1 + 2 * Fintype.card α) * minDSASize L := by
    calc
      minCompleteDFASize L
        = minCompleteDFASize (DSA.trackingDFA AS).accepts := by
            rw [DSA.trackingDFA_accepts, hASlang]
      _ ≤ completeDFATotalSize (DSA.trackingDFA AS) := minCompleteDFASize_le _
      _ = Fintype.card (DSA.TrackingState AS) * (1 + 2 * Fintype.card α) :=
            completeDFATotalSize_eq _
      _ ≤ (2 * AS.totalSize) * (1 + 2 * Fintype.card α) :=
            Nat.mul_le_mul_right _ (DSA.TrackingState.card_le_two_mul_totalSize AS)
      _ = 2 * (1 + 2 * Fintype.card α) * minDSASize L := by rw [hASsize]; ring
  have hreal :
      (minCompleteDFASize L : ℝ) / (2 * (1 + 2 * (Fintype.card α : ℝ))) ≤ (minDSASize L : ℝ) := by
    have hpos : (0 : ℝ) < 2 * (1 + 2 * (Fintype.card α : ℝ)) := by positivity
    rw [div_le_iff₀ hpos]
    have hcast : ((minCompleteDFASize L : ℕ) : ℝ) ≤
        ((2 * (1 + 2 * Fintype.card α) * minDSASize L : ℕ) : ℝ) := by exact_mod_cast hF_le
    push_cast at hcast
    linarith
  exact ⟨hF_le, hreal, hS_le_F⟩

/-- Part 2 of **Theorem `thm:comparing-dsa-with-dfa-dga`**: concrete regular languages showing
`n_S < min(n_F^{trim}, n_G^{trim})` (via `L₃`) and `max(n_F^{trim}, n_G^{trim}) < n_S`
(via `(ab)*`). -/
public theorem comparing_dsa_with_dfa_dga_part2 :
    (minDSASize (suffixPatternLang 3) < minTrimDFASize (suffixPatternLang 3) ∧
     minDSASize (suffixPatternLang 3) < minTrimDGASize (suffixPatternLang 3)) ∧
    (minTrimDFASize abStarLang < minDSASize abStarLang ∧
     minTrimDGASize abStarLang < minDSASize abStarLang) := by
  classical
  -- First language: `L₃ = (Fin 3)* [0, 1, 2]`.
  have hS3 : minDSASize (suffixPatternLang 3) ≤ 10 := by
    have := minDSASize_le (smallDSA 3 (by omega))
    rw [smallDSA_language, smallDSA_totalSize] at this
    exact this
  have hreg3 : (suffixPatternLang 3).IsRegular := by
    rw [← smallDSA_language 3 (by omega)]
    exact DSA.dsa_language_isRegular _
  have hexTrim3 : ∃ (n : ℕ) (M : TrimDFA (Fin 3) (Fin n)), M.accepts = suffixPatternLang 3 := by
    rw [Language.isRegular_iff.{_, 0}] at hreg3
    obtain ⟨Q, _, M, hM⟩ := hreg3
    let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
    exact ⟨Fintype.card Q, TrimDFA.ofDFA (M.reindex e),
      by rw [TrimDFA.ofDFA_accepts, M.accepts_reindex, hM]⟩
  have hexDGA3 : ∃ (n : ℕ) (H : DGA (Fin 3) (Fin n)), H.language = suffixPatternLang 3 := by
    obtain ⟨n, M, hM⟩ := hexTrim3
    exact ⟨n, DGA.ofTrimDFA M, by rw [DGA.ofTrimDFA_language, hM]⟩
  have hF3 : 12 ≤ minTrimDFASize (suffixPatternLang 3) := by
    refine le_minTrimDFASize hexTrim3 fun n M hM => ?_
    have h := trimDFA_card_and_edges_ge_of_suffixPatternLang M hM
    rw [TrimDFA.totalSize_eq]
    omega
  have hG3 : 12 ≤ minTrimDGASize (suffixPatternLang 3) := by
    refine le_minTrimDGASize hexDGA3 fun n H hH => ?_
    exact dga_totalSize_ge_of_suffixPatternLang H hH
  -- Second language: `(ab)*` over `Bool`.
  have hFab : minTrimDFASize abStarLang ≤ 6 := by
    have := minTrimDFASize_le abStarTrimDFA
    rwa [abStarTrimDFA_accepts, abStarTrimDFA_totalSize] at this
  have hGab : minTrimDGASize abStarLang ≤ 4 := by
    have := minTrimDGASize_le abStarDGA
    rwa [abStarDGA_language, abStarDGA_totalSize] at this
  -- `abStarLang` is regular (complete 3-state DFA from `abStarTrimDFA`), hence has a DSA.
  have hexDSAab : ∃ (n : ℕ) (A : DSA Bool (Fin n)), A.language = abStarLang := by
    let M : DFA Bool (Option Bool) :=
      { start := some false
        accept := {some false}
        step s a := s.bind (fun q => abStarTrimDFA.step q a) }
    have hMacc : M.accepts = abStarLang := by
      have hev : ∀ (q : Bool) (w : List Bool),
          M.evalFrom (some q) w = abStarTrimDFA.evalFrom q w := by
        intro q w
        induction w generalizing q with
        | nil => rw [DFA.evalFrom_nil, TrimDFA.evalFrom_nil]
        | cons a w ih =>
          rw [DFA.evalFrom_cons, TrimDFA.evalFrom_cons]
          change M.evalFrom (abStarTrimDFA.step q a) w = _
          cases hs : abStarTrimDFA.step q a with
          | none =>
            have hnone : ∀ u, M.evalFrom none u = none := by
              intro u; induction u with | nil => rfl | cons b u ihu => exact ihu
            exact hnone w
          | some q' => exact ih q'
      ext w
      rw [DFA.mem_accepts, DFA.eval, ← abStarTrimDFA_accepts, TrimDFA.mem_accepts_iff]
      change M.evalFrom (some false) w = some false ↔
        ∃ q, q = false ∧ abStarTrimDFA.evalFrom false w = some q
      rw [hev]
      simp
    let e : Option Bool ≃ Fin (Fintype.card (Option Bool)) := Fintype.equivFin (Option Bool)
    exact ⟨Fintype.card (Option Bool), DSA.ofCompleteDFA (M.reindex e),
      by rw [DSA.ofCompleteDFA_language, M.accepts_reindex, hMacc]⟩
  have hSab : 10 ≤ minDSASize abStarLang :=
    le_minDSASize hexDSAab fun _ A hA => dsa_totalSize_ge_of_abStarLang A hA
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

end Papers.arxiv_2505_09353
