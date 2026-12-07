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

public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Deterministic Suffix-reading Automata (DSA)

This module defines the fundamental objects from Sections 2–3 of Keerthan, Srivathsan, Venkatesh,
and Verma, *"Deterministic Suffix-reading Automata"* (`arXiv:2505.09353`):

- Longest-suffix notation (`IsLongestSuffixIn`, Definition `def:notation`).
- Deterministic Suffix-reading Automata (`DSA`, Definition `def:suff-reading-aut`), their
  moves (`DSA.IsMove`, Definition `def:DSA-moves`), runs and recognized languages (`DSA.RunFrom`,
  `DSA.AcceptsFrom`, `DSA.language`, Definition 3), total size, and isomorphism.
- Complete DFA total size (on Mathlib's `DFA`), trim DFAs (`TrimDFA`), Deterministic Generalized
  Automata (`DGA`), and the minimal total sizes `minCompleteDFASize`, `minTrimDFASize`,
  `minTrimDGASize`, and `minDSASize` used in Section 3.
-/

public section

namespace Papers.arxiv_2505_09353

universe u v

/-! ### Suffix and Prefix Helpers -/

section Words

variable {α : Type u}

/-- Two suffixes of the same word with equal length are equal. -/
public theorem eq_of_isSuffix_of_length_eq {u v w : List α}
    (hu : u <:+ w) (hv : v <:+ w) (hlen : u.length = v.length) : u = v := by
  obtain ⟨p₁, hp₁⟩ := hu
  obtain ⟨p₂, hp₂⟩ := hv
  have hp : p₁.length = p₂.length := by
    have h₁ := congrArg List.length hp₁
    have h₂ := congrArg List.length hp₂
    simp only [List.length_append] at h₁ h₂
    omega
  have hEq : p₁ ++ u = p₂ ++ v := hp₁.trans hp₂.symm
  exact (List.append_inj hEq hp).2

/-- Two prefixes of the same word with equal length are equal. -/
public theorem eq_of_isPrefix_of_length_eq {u v w : List α}
    (hu : u <+: w) (hv : v <+: w) (hlen : u.length = v.length) : u = v := by
  obtain ⟨s₁, hs₁⟩ := hu
  obtain ⟨s₂, hs₂⟩ := hv
  have hEq : u ++ s₁ = v ++ s₂ := hs₁.trans hs₂.symm
  exact (List.append_inj hEq hlen).1

/-- Among two suffixes of the same word, the shorter one is a suffix of the longer one. -/
public theorem isSuffix_of_isSuffix_of_length_le {u v w : List α}
    (hu : u <:+ w) (hv : v <:+ w) (hle : u.length ≤ v.length) : u <:+ v := by
  obtain ⟨p₁, hp₁⟩ := hu
  obtain ⟨p₂, hp₂⟩ := hv
  have hEq : p₁ ++ u = p₂ ++ v := hp₁.trans hp₂.symm
  have hlen : p₂.length ≤ p₁.length := by
    have h₁ := congrArg List.length hp₁
    have h₂ := congrArg List.length hp₂
    simp only [List.length_append] at h₁ h₂
    omega
  refine ⟨p₁.drop p₂.length, ?_⟩
  have hdrop := congrArg (List.drop p₂.length) hEq
  rw [List.drop_append_of_le_length hlen, List.drop_left] at hdrop
  exact hdrop

/-- Among two prefixes of the same word, the shorter one is a prefix of the longer one. -/
public theorem isPrefix_of_isPrefix_of_length_le {u v w : List α}
    (hu : u <+: w) (hv : v <+: w) (hle : u.length ≤ v.length) : u <+: v := by
  obtain ⟨s₁, hs₁⟩ := hu
  obtain ⟨s₂, hs₂⟩ := hv
  have hEq : u ++ s₁ = v ++ s₂ := hs₁.trans hs₂.symm
  refine ⟨v.drop u.length, ?_⟩
  have htake := congrArg (List.take u.length) hEq
  rw [List.take_left, List.take_append_of_le_length hle] at htake
  conv_lhs => arg 1; rw [htake]
  exact List.take_append_drop u.length v

/-- `u` is the longest word in `U` which is a suffix of `β` (Definition `def:notation`). -/
public structure IsLongestSuffixIn (U : Set (List α)) (u β : List α) : Prop where
  /-- `u` belongs to `U`. -/
  mem : u ∈ U
  /-- `u` is a suffix of `β`. -/
  isSuffix : u <:+ β
  /-- Every suffix of `β` belonging to `U` has length at most `u.length`. -/
  le_length : ∀ γ ∈ U, γ <:+ β → γ.length ≤ u.length

/-- The longest suffix of `β` in `U`, when it exists, is unique. -/
public theorem IsLongestSuffixIn.unique {U : Set (List α)} {u₁ u₂ β : List α}
    (h₁ : IsLongestSuffixIn U u₁ β) (h₂ : IsLongestSuffixIn U u₂ β) : u₁ = u₂ :=
  eq_of_isSuffix_of_length_eq h₁.isSuffix h₂.isSuffix
    (le_antisymm (h₂.le_length u₁ h₁.mem h₁.isSuffix) (h₁.le_length u₂ h₂.mem h₂.isSuffix))

/-- Transport `IsLongestSuffixIn` along set equality. -/
public theorem IsLongestSuffixIn.of_set_eq {U V : Set (List α)} (hUV : U = V) {u β : List α}
    (h : IsLongestSuffixIn U u β) : IsLongestSuffixIn V u β :=
  hUV ▸ h

/-- Any suffix in `U` of `β` is a suffix of the longest suffix in `U` of `β`. -/
public theorem IsLongestSuffixIn.isSuffix_of_mem {U : Set (List α)} {u β γ : List α}
    (h : IsLongestSuffixIn U u β) (hγU : γ ∈ U) (hγβ : γ <:+ β) : γ <:+ u :=
  isSuffix_of_isSuffix_of_length_le hγβ h.isSuffix (h.le_length γ hγU hγβ)

/-- Every finite set of words containing at least one suffix of `β` has a longest suffix of `β`. -/
public theorem exists_isLongestSuffixIn_of_finset {U : Finset (List α)} {β : List α}
    (h : ∃ γ ∈ U, γ <:+ β) : ∃ u, IsLongestSuffixIn (U : Set (List α)) u β := by
  classical
  let S := U.filter (· <:+ β)
  have hS : S.Nonempty := by
    obtain ⟨γ, hγU, hγβ⟩ := h
    exact ⟨γ, Finset.mem_filter.2 ⟨hγU, hγβ⟩⟩
  obtain ⟨u, huS, hmax⟩ := Finset.exists_max_image S List.length hS
  rw [Finset.mem_filter] at huS
  exact ⟨u, ⟨huS.1, huS.2, fun γ hγU hγβ => hmax γ (Finset.mem_filter.2 ⟨hγU, hγβ⟩)⟩⟩

/-- For any nonempty word `γ`, if `γ <:+ w ++ [a]` then `γ = γ' ++ [a]` with `γ' <:+ w`. -/
public theorem exists_prefix_of_isSuffix_append_singleton {γ w : List α} {a : α}
    (hne : γ ≠ []) (h : γ <:+ w ++ [a]) : ∃ γ', γ = γ' ++ [a] ∧ γ' <:+ w := by
  have hdecomp : γ.dropLast ++ [γ.getLast hne] = γ := List.dropLast_append_getLast hne
  obtain ⟨p, hp⟩ := h
  rw [← hdecomp, ← List.append_assoc] at hp
  have h1 := List.append_inj_left' hp rfl
  have h2 := List.append_inj_right' hp rfl
  simp only [List.cons.injEq, and_true] at h2
  exact ⟨γ.dropLast, by rw [← h2, hdecomp], ⟨p, h1⟩⟩

/-- If `U` is closed under nonempty prefixes and `σ` is the longest suffix of `w` in `U`, then
the nonempty suffixes of `w ++ [a]` in `U` coincide with those of `σ ++ [a]` in `U`. -/
public theorem isSuffix_append_singleton_iff_of_prefixClosed {U : Set (List α)}
    (hclosed : ∀ u v, u ++ v ∈ U → u ≠ [] → u ∈ U)
    {σ w : List α} (hσ : IsLongestSuffixIn U σ w) (a : α) {γ : List α}
    (hγU : γ ∈ U) (hγne : γ ≠ []) :
    γ <:+ w ++ [a] ↔ γ <:+ σ ++ [a] := by
  constructor
  · intro hγ
    obtain ⟨γ', rfl, hγ'w⟩ := exists_prefix_of_isSuffix_append_singleton hγne hγ
    by_cases hγ'nil : γ' = []
    · subst hγ'nil
      exact ⟨σ, by simp⟩
    · have hγ'U : γ' ∈ U := hclosed γ' [a] hγU hγ'nil
      have hγ'σ : γ' <:+ σ := hσ.isSuffix_of_mem hγ'U hγ'w
      obtain ⟨p, hp⟩ := hγ'σ
      exact ⟨p, by rw [← List.append_assoc, hp]⟩
  · intro hγ
    obtain ⟨p, hp⟩ := hσ.isSuffix
    exact hγ.trans ⟨p, by rw [← List.append_assoc, hp]⟩

/-- Prefix-closedness variant when `[] ∈ U` and `σ` is the longest suffix of `w` in `U`. -/
public theorem isSuffix_append_singleton_iff_of_prefixClosed' {U : Set (List α)}
    (hclosed : ∀ u v, u ++ v ∈ U → u ∈ U)
    {σ w : List α} (hσ : IsLongestSuffixIn U σ w) (a : α) {γ : List α} (hγU : γ ∈ U) :
    γ <:+ w ++ [a] ↔ γ <:+ σ ++ [a] := by
  by_cases hγne : γ = []
  · subst hγne; simp
  · exact isSuffix_append_singleton_iff_of_prefixClosed (fun u v huv _ => hclosed u v huv)
      hσ a hγU hγne

end Words

/-! ### Transitions and Deterministic Suffix-reading Automata (DSA) -/

/-- A word-labeled transition `(src, label, dst)` used in DSAs and DGAs. -/
@[ext]
public structure Transition (α : Type u) (Q : Type v) where
  /-- Source state of the transition. -/
  src : Q
  /-- Nonempty word label of the transition. -/
  label : List α
  /-- Target state of the transition. -/
  dst : Q
  deriving DecidableEq

/-- A **Deterministic Suffix-reading Automaton (DSA)** over alphabet `α` and state type `Q`
(Definition `def:suff-reading-aut`). -/
@[ext]
public structure DSA (α : Type u) (Q : Type v) where
  /-- Initial state `q^{init}`. -/
  init : Q
  /-- Finite set of transitions `Δ ⊆ Q × Σ⁺ × Q`. -/
  transitions : Finset (Transition α Q)
  /-- Set of accepting states `F ⊆ Q`. -/
  accept : Set Q
  /-- Every transition label is nonempty (`label ∈ Σ⁺`). -/
  nonempty_label : ∀ t ∈ transitions, t.label ≠ []
  /-- No state has two outgoing transitions with the same label. -/
  deterministic : ∀ t₁ ∈ transitions, ∀ t₂ ∈ transitions,
    t₁.src = t₂.src → t₁.label = t₂.label → t₁.dst = t₂.dst

namespace DSA

variable {α : Type u} {Q : Type v}

/-- The set `Out(q)` of outgoing transition labels from state `q`
(Definition `def:suff-reading-aut`). -/
public def out (A : DSA α Q) (q : Q) : Set (List α) :=
  { u | ∃ q', (⟨q, u, q'⟩ : Transition α Q) ∈ A.transitions }

/-- The finite set of outgoing transition labels from `q`. -/
public def outFinset [DecidableEq α] [DecidableEq Q] (A : DSA α Q) (q : Q) : Finset (List α) :=
  (A.transitions.filter (fun t => t.src = q)).image Transition.label

@[simp]
public theorem mem_out {A : DSA α Q} {q : Q} {u : List α} :
    u ∈ A.out q ↔ ∃ q', (⟨q, u, q'⟩ : Transition α Q) ∈ A.transitions :=
  Iff.rfl

public theorem mem_outFinset [DecidableEq α] [DecidableEq Q] {A : DSA α Q} {q : Q} {u : List α} :
    u ∈ A.outFinset q ↔ u ∈ A.out q := by
  simp only [outFinset, Finset.mem_image, Finset.mem_filter, mem_out]
  constructor
  · rintro ⟨⟨s, l, d⟩, ⟨ht, rfl⟩, rfl⟩
    exact ⟨d, ht⟩
  · rintro ⟨d, ht⟩
    exact ⟨⟨q, u, d⟩, ⟨ht, rfl⟩, rfl⟩

public theorem coe_outFinset [DecidableEq α] [DecidableEq Q] (A : DSA α Q) (q : Q) :
    (A.outFinset q : Set (List α)) = A.out q := by
  ext u
  exact mem_outFinset

public theorem ne_nil_of_mem_out {A : DSA α Q} {q : Q} {u : List α} (h : u ∈ A.out q) :
    u ≠ [] := by
  obtain ⟨q', hmem⟩ := h
  exact A.nonempty_label ⟨q, u, q'⟩ hmem

/-- Outgoing labels from `q` form a finite set. -/
public theorem finite_out (A : DSA α Q) (q : Q) : (A.out q).Finite := by
  classical
  rw [← A.coe_outFinset q]
  exact (A.outFinset q).finite_toSet

/-- Total size `|A| = |Q| + |Δ| + ∑_{t ∈ Δ} |t.label|` (Definition `def:suff-reading-aut`). -/
public def totalSize [Fintype Q] (A : DSA α Q) : ℕ :=
  Fintype.card Q + A.transitions.card + ∑ t ∈ A.transitions, t.label.length

/-- Formula for the total size of a DSA. -/
public theorem totalSize_eq [Fintype Q] (A : DSA α Q) :
    A.totalSize = Fintype.card Q + A.transitions.card + ∑ t ∈ A.transitions, t.label.length := by
  rfl

/-- Equivalence of `∑_{t ∈ Δ} |t.label|` with `∑_{q ∈ Q} ∑_{u ∈ Out(q)} |u|`. -/
public theorem sum_label_length_eq_sum_out [DecidableEq α] [DecidableEq Q] [Fintype Q]
    (A : DSA α Q) :
    ∑ t ∈ A.transitions, t.label.length =
      ∑ q : Q, ∑ u ∈ A.outFinset q, u.length := by
  have hpart :
      ∑ t ∈ A.transitions, t.label.length =
        ∑ q : Q, ∑ t ∈ A.transitions.filter (fun t => t.src = q), t.label.length := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Transition.src)
      (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [outFinset, Finset.sum_image]
  intro t₁ ht₁ t₂ ht₂ hlbl
  simp only [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
  have hsrc : t₁.src = t₂.src := ht₁.2.trans ht₂.2.symm
  have hdst : t₁.dst = t₂.dst := A.deterministic t₁ ht₁.1 t₂ ht₂.1 hsrc hlbl
  exact Transition.ext hsrc hlbl hdst

/-- Total size equals `|Q| + |Δ| + ∑ q, ∑ u ∈ Out(q), |u|`. -/
public theorem totalSize_eq_sum_out [DecidableEq α] [DecidableEq Q] [Fintype Q] (A : DSA α Q) :
    A.totalSize =
      Fintype.card Q + A.transitions.card + ∑ q : Q, ∑ u ∈ A.outFinset q, u.length := by
  rw [totalSize, sum_label_length_eq_sum_out]

/-- A move `q --[u / w]--> q'` of DSA `A` (Definition `def:DSA-moves`). -/
public structure IsMove (A : DSA α Q) (t : Transition α Q) (w : List α) : Prop where
  /-- The fired transition belongs to `A.transitions`. -/
  mem_transitions : t ∈ A.transitions
  /-- The label `t.label` is the longest suffix of `w` in `A.out t.src`. -/
  longest : IsLongestSuffixIn (A.out t.src) t.label w
  /-- No proper prefix of `w` has any label from `A.out t.src` as a suffix. -/
  no_proper_prefix : ∀ u, u <+: w → u ≠ w → ∀ l ∈ A.out t.src, ¬ (l <:+ u)

public theorem IsMove.ne_nil {A : DSA α Q} {t : Transition α Q} {w : List α}
    (h : A.IsMove t w) : w ≠ [] := by
  intro hw
  subst hw
  exact A.nonempty_label t h.mem_transitions (List.suffix_nil.1 h.longest.isSuffix)

/-- If two moves from the same state consume prefixes of a common word, they consume the exact
same prefix and fire the exact same transition. -/
public theorem IsMove.eq_of_isPrefix {A : DSA α Q} {t₁ t₂ : Transition α Q} {w₁ w₂ w : List α}
    (h₁ : A.IsMove t₁ w₁) (h₂ : A.IsMove t₂ w₂)
    (hsrc : t₁.src = t₂.src) (hp₁ : w₁ <+: w) (hp₂ : w₂ <+: w) :
    w₁ = w₂ ∧ t₁ = t₂ := by
  have hw : w₁ = w₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne (fun hlen => hne (eq_of_isPrefix_of_length_eq hp₁ hp₂ hlen)) with
      hlt | hgt
    · have h12 : w₁ <+: w₂ := isPrefix_of_isPrefix_of_length_le hp₁ hp₂ hlt.le
      exact h₂.no_proper_prefix w₁ h12 hne t₁.label (hsrc ▸ h₁.longest.mem) h₁.longest.isSuffix
    · have h21 : w₂ <+: w₁ := isPrefix_of_isPrefix_of_length_le hp₂ hp₁ hgt.le
      exact h₁.no_proper_prefix w₂ h21 (Ne.symm hne) t₂.label (hsrc.symm ▸ h₂.longest.mem)
        h₂.longest.isSuffix
  subst hw
  have hlbl : t₁.label = t₂.label :=
    h₁.longest.unique (hsrc.symm ▸ h₂.longest)
  have hdst : t₁.dst = t₂.dst := A.deterministic t₁ h₁.mem_transitions t₂ h₂.mem_transitions
    hsrc hlbl
  exact ⟨rfl, Transition.ext hsrc hlbl hdst⟩

/-- Predicate stating that no prefix of `w` (including `w` itself) has a suffix in `A.out q`. -/
public def HasNoMovePrefix (A : DSA α Q) (q : Q) (w : List α) : Prop :=
  ∀ u, u <+: w → ∀ l ∈ A.out q, ¬ (l <:+ u)

/-- Unfolding characterization of `HasNoMovePrefix`. -/
public theorem hasNoMovePrefix_iff {A : DSA α Q} {q : Q} {w : List α} :
    A.HasNoMovePrefix q w ↔ ∀ u, u <+: w → ∀ l ∈ A.out q, ¬ (l <:+ u) :=
  Iff.rfl

public theorem hasNoMovePrefix_nil (A : DSA α Q) (q : Q) : A.HasNoMovePrefix q [] := by
  intro u hu l hl hsub
  have hu' : u = [] := List.prefix_nil.1 hu
  subst hu'
  exact A.ne_nil_of_mem_out hl (List.suffix_nil.1 hsub)

/-- Equivalence between `HasNoMovePrefix` and having no move on any prefix of `w`. -/
public theorem hasNoMovePrefix_iff_no_move {A : DSA α Q} {q : Q} {w : List α} :
    A.HasNoMovePrefix q w ↔ ∀ u, u <+: w → ∀ t : Transition α Q, t.src = q → ¬ A.IsMove t u := by
  classical
  constructor
  · intro h u hu t hsrc hmv
    exact h u hu t.label (hsrc ▸ hmv.longest.mem) hmv.longest.isSuffix
  · intro h
    by_contra hnot
    simp only [HasNoMovePrefix, not_forall, Classical.not_not] at hnot
    have hex : ∃ n, ∃ u, u.length = n ∧ u <+: w ∧ ∃ l ∈ A.out q, l <:+ u := by
      obtain ⟨u, hu, l, hl, hsuf⟩ := hnot
      exact ⟨u.length, u, rfl, hu, l, hl, hsuf⟩
    obtain ⟨u, hulen, huw, l₀, hl₀, hl₀u⟩ := Nat.find_spec hex
    have hmin : ∀ u', u' <+: u → u' ≠ u → ∀ l ∈ A.out q, ¬ (l <:+ u') := by
      intro u' hu'u hne l hl hsuf
      have hlt : u'.length < Nat.find hex := by
        rw [← hulen]
        exact Nat.lt_of_le_of_ne hu'u.length_le
          (fun hEq => hne (eq_of_isPrefix_of_length_eq hu'u (List.prefix_refl u) hEq))
      exact Nat.find_min hex hlt ⟨u', rfl, hu'u.trans huw, l, hl, hsuf⟩
    have hfin : ∃ γ ∈ A.outFinset q, γ <:+ u :=
      ⟨l₀, mem_outFinset.2 hl₀, hl₀u⟩
    obtain ⟨l, hllong⟩ := exists_isLongestSuffixIn_of_finset hfin
    have hllong' : IsLongestSuffixIn (A.out q) l u := hllong.of_set_eq (A.coe_outFinset q)
    obtain ⟨q', hmem⟩ := hllong'.mem
    exact h u huw ⟨q, l, q'⟩ rfl ⟨hmem, hllong', hmin⟩

/-- Inductive characterization of a DSA run starting at `q` on word `w`, ending at state `qEnd`
with unmatched dangling suffix `rem` (Definition 3). -/
public inductive RunFrom (A : DSA α Q) : Q → List α → Q → List α → Prop
  /-- No move is possible on `w` or any of its prefixes. -/
  | stop {q : Q} {w : List α} (h : A.HasNoMovePrefix q w) : RunFrom A q w q w
  /-- Fire a move `t` consuming a nonempty prefix `w₁`, then continue on `w₂`. -/
  | step {q q' qEnd : Q} {w₁ w₂ rem : List α} {t : Transition α Q}
      (hsrc : t.src = q) (hdst : t.dst = q') (hmv : A.IsMove t w₁)
      (hrest : RunFrom A q' w₂ qEnd rem) :
      RunFrom A q (w₁ ++ w₂) qEnd rem

/-- Every `(q, w)` has a unique run endpoint `(qEnd, rem)` (Section 3, line 732). -/
public theorem existsUnique_runFrom (A : DSA α Q) (q : Q) (w : List α) :
    ∃! p : Q × List α, A.RunFrom q w p.1 p.2 := by
  classical
  induction hlen : w.length using Nat.strong_induction_on generalizing q w with
  | ind n ih =>
    by_cases hstop : A.HasNoMovePrefix q w
    · refine ⟨(q, w), RunFrom.stop hstop, ?_⟩
      rintro ⟨q₂, rem₂⟩ hrun
      cases hrun with
      | stop _ => rfl
      | @step _ _ _ w₁ w₂ _ t hsrc _ hmv _ =>
        exact False.elim (hstop w₁ (List.prefix_append w₁ w₂) t.label
          (hsrc ▸ hmv.longest.mem) hmv.longest.isSuffix)
    · rw [hasNoMovePrefix_iff_no_move] at hstop
      push Not at hstop
      obtain ⟨w₁, hw₁p, t, hsrc, hmv⟩ := hstop
      obtain ⟨w₂, rfl⟩ := hw₁p
      have hw₁ne : w₁ ≠ [] := hmv.ne_nil
      have hw₂lt : w₂.length < n := by
        have hpos : 0 < w₁.length := List.length_pos_iff.2 hw₁ne
        rw [List.length_append] at hlen
        omega
      obtain ⟨⟨qEnd, rem⟩, hrest, huniq⟩ := ih w₂.length hw₂lt t.dst w₂ rfl
      refine ⟨(qEnd, rem), RunFrom.step hsrc rfl hmv hrest, ?_⟩
      rintro ⟨q₂, rem₂⟩ hrun
      generalize hw : w₁ ++ w₂ = w₀ at hrun
      cases hrun with
      | stop hno =>
        subst hw
        exact False.elim (hno w₁ (List.prefix_append w₁ w₂) t.label
          (hsrc ▸ hmv.longest.mem) hmv.longest.isSuffix)
      | @step _ q' _ w₁' w₂' _ t' hsrc' hdst' hmv' hrest' =>
        have ⟨hw₁eq, hteq⟩ := hmv.eq_of_isPrefix hmv' (hsrc.trans hsrc'.symm)
          (List.prefix_append w₁ w₂) (hw ▸ List.prefix_append w₁' w₂')
        subst hw₁eq
        subst hteq
        have hw₂eq : w₂' = w₂ := List.append_cancel_left hw.symm
        subst hw₂eq
        subst hdst'
        exact huniq (q₂, rem₂) hrest'

/-- Uniqueness of the endpoint `(qEnd, rem)` of a DSA run. -/
public theorem RunFrom.unique {A : DSA α Q} {q q₁ q₂ : Q} {w rem₁ rem₂ : List α}
    (h₁ : A.RunFrom q w q₁ rem₁) (h₂ : A.RunFrom q w q₂ rem₂) :
    q₁ = q₂ ∧ rem₁ = rem₂ := by
  obtain ⟨_, _, huniq⟩ := A.existsUnique_runFrom q w
  have heq := (huniq (q₁, rem₁) h₁).trans (huniq (q₂, rem₂) h₂).symm
  exact Prod.mk.inj heq

/-- Residual language `L^A(q)` of state `q` in DSA `A`: words with an accepting run from `q`
(Section 3 & Section 6.2). -/
public def AcceptsFrom (A : DSA α Q) (q : Q) : Language α :=
  { w | ∃ qEnd ∈ A.accept, A.RunFrom q w qEnd [] }

/-- Membership characterization for `DSA.AcceptsFrom`. -/
public theorem mem_acceptsFrom_iff {A : DSA α Q} {q : Q} {w : List α} :
    w ∈ A.AcceptsFrom q ↔ ∃ qEnd ∈ A.accept, A.RunFrom q w qEnd [] :=
  Iff.rfl

/-- Language `L(A)` recognized by DSA `A` (Definition 3). -/
public def language (A : DSA α Q) : Language α :=
  A.AcceptsFrom A.init

/-- `A.language` equals `A.AcceptsFrom A.init`. -/
public theorem language_eq_acceptsFrom_init (A : DSA α Q) :
    A.language = A.AcceptsFrom A.init := by
  rfl

public theorem mem_acceptsFrom_nil {A : DSA α Q} {q : Q} :
    [] ∈ A.AcceptsFrom q ↔ q ∈ A.accept := by
  constructor
  · rintro ⟨qEnd, hacc, hrun⟩
    have ⟨hq, _⟩ := hrun.unique (RunFrom.stop (A.hasNoMovePrefix_nil q))
    rwa [← hq]
  · intro hacc
    exact ⟨q, hacc, RunFrom.stop (A.hasNoMovePrefix_nil q)⟩

/-- Firing a move from `q` on `w₁` reduces acceptance of `w₁ ++ w₂` from `q` to acceptance of
`w₂` from `t.dst`. -/
public theorem mem_acceptsFrom_of_isMove {A : DSA α Q} {q : Q} {t : Transition α Q}
    {w₁ w₂ : List α} (hsrc : t.src = q) (hmv : A.IsMove t w₁) :
    w₁ ++ w₂ ∈ A.AcceptsFrom q ↔ w₂ ∈ A.AcceptsFrom t.dst := by
  constructor
  · rintro ⟨qEnd, hacc, hrun⟩
    obtain ⟨⟨q', rem'⟩, hrest, _⟩ := A.existsUnique_runFrom t.dst w₂
    have hrun' : A.RunFrom q (w₁ ++ w₂) q' rem' := RunFrom.step hsrc rfl hmv hrest
    obtain ⟨rfl, rfl⟩ := hrun.unique hrun'
    exact ⟨qEnd, hacc, hrest⟩
  · rintro ⟨qEnd, hacc, hrest⟩
    exact ⟨qEnd, hacc, RunFrom.step hsrc rfl hmv hrest⟩

/-- A word with no move prefix from `q` is accepted from `q` iff it is empty and `q ∈ F`. -/
public theorem mem_acceptsFrom_of_hasNoMovePrefix {A : DSA α Q} {q : Q} {w : List α}
    (h : A.HasNoMovePrefix q w) :
    w ∈ A.AcceptsFrom q ↔ w = [] ∧ q ∈ A.accept := by
  constructor
  · rintro ⟨qEnd, hacc, hrun⟩
    obtain ⟨rfl, hw⟩ := hrun.unique (RunFrom.stop h)
    exact ⟨hw.symm, hacc⟩
  · rintro ⟨rfl, hacc⟩
    exact mem_acceptsFrom_nil.2 hacc

/-- Explicit list-of-moves characterization of a DSA run (Definition 3). -/
public def IsMoveChain (A : DSA α Q) : Q → List (Transition α Q × List α) → Q → Prop
  | q, [], qEnd => q = qEnd
  | q, (t, w₁) :: ms, qEnd => t.src = q ∧ A.IsMove t w₁ ∧ IsMoveChain A t.dst ms qEnd

public theorem runFrom_nil_iff_exists_moveChain {A : DSA α Q} {q qEnd : Q} {w : List α} :
    A.RunFrom q w qEnd [] ↔
      ∃ ms : List (Transition α Q × List α),
        A.IsMoveChain q ms qEnd ∧ (ms.map Prod.snd).flatten = w := by
  constructor
  · intro hrun
    generalize hrem : ([] : List α) = rem at hrun
    induction hrun with
    | stop _ =>
      subst hrem
      exact ⟨[], rfl, rfl⟩
    | step hsrc hdst hmv _ ih =>
      rename_i w₁ _ _ t _
      obtain ⟨ms, hchain, hflat⟩ := ih hrem
      refine ⟨(t, w₁) :: ms, ⟨hsrc, hmv, hdst ▸ hchain⟩, ?_⟩
      simp [hflat]
  · rintro ⟨ms, hchain, rfl⟩
    induction ms generalizing q with
    | nil =>
      cases hchain
      exact RunFrom.stop (A.hasNoMovePrefix_nil _)
    | cons m ms ih =>
      obtain ⟨t, w₁⟩ := m
      obtain ⟨hsrc, hmv, hrest⟩ := hchain
      exact RunFrom.step hsrc rfl hmv (ih hrest)

/-- Map a transition's endpoints along a state bijection. -/
public def mapTransition {α Q Q' : Type*} (e : Q ≃ Q') :
    Transition α Q ↪ Transition α Q' where
  toFun t := ⟨e t.src, t.label, e t.dst⟩
  inj' := by
    intro t₁ t₂ h
    cases t₁; cases t₂
    simp only [Transition.mk.injEq] at h
    exact Transition.ext (e.injective h.1) h.2.1 (e.injective h.2.2)

/-- Reindex the state type of a DSA along a bijection `e : Q ≃ Q'`. -/
public def reindex {Q' : Type*} (e : Q ≃ Q') (A : DSA α Q) : DSA α Q' where
  init := e A.init
  transitions := A.transitions.map (mapTransition e)
  accept := e.symm ⁻¹' A.accept
  nonempty_label := by
    intro t ht
    rw [Finset.mem_map] at ht
    obtain ⟨t₀, ht₀, rfl⟩ := ht
    exact A.nonempty_label t₀ ht₀
  deterministic := by
    intro t₁ ht₁ t₂ ht₂ hsrc hlbl
    rw [Finset.mem_map] at ht₁ ht₂
    obtain ⟨s₁, hs₁, rfl⟩ := ht₁
    obtain ⟨s₂, hs₂, rfl⟩ := ht₂
    exact congrArg e (A.deterministic s₁ hs₁ s₂ hs₂ (e.injective hsrc) hlbl)

/-- Two DSAs are isomorphic if there is a bijection of states preserving initial state,
accepting states, and transitions. -/
public structure Isomorphic {Q₁ Q₂ : Type*} (A : DSA α Q₁) (B : DSA α Q₂) : Prop where
  /-- Existence of a state bijection preserving all DSA structure. -/
  exists_equiv : ∃ e : Q₁ ≃ Q₂,
    e A.init = B.init ∧
    (∀ q, q ∈ A.accept ↔ e q ∈ B.accept) ∧
    (∀ q u q', (⟨q, u, q'⟩ : Transition α Q₁) ∈ A.transitions ↔
      (⟨e q, u, e q'⟩ : Transition α Q₂) ∈ B.transitions)

public theorem Isomorphic.refl (A : DSA α Q) : A.Isomorphic A :=
  ⟨⟨Equiv.refl Q, rfl, fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩⟩

public theorem Isomorphic.symm {Q₁ Q₂ : Type*} {A : DSA α Q₁} {B : DSA α Q₂}
    (h : A.Isomorphic B) : B.Isomorphic A := by
  obtain ⟨e, hinit, hacc, htr⟩ := h.exists_equiv
  refine ⟨⟨e.symm, by rw [← hinit, e.symm_apply_apply], fun q => ?_, fun q u q' => ?_⟩⟩
  · simpa using (hacc (e.symm q)).symm
  · simpa using (htr (e.symm q) u (e.symm q')).symm

public theorem Isomorphic.trans {Q₁ Q₂ Q₃ : Type*} {A : DSA α Q₁} {B : DSA α Q₂} {C : DSA α Q₃}
    (h₁ : A.Isomorphic B) (h₂ : B.Isomorphic C) : A.Isomorphic C := by
  obtain ⟨e₁, hi₁, ha₁, ht₁⟩ := h₁.exists_equiv
  obtain ⟨e₂, hi₂, ha₂, ht₂⟩ := h₂.exists_equiv
  refine ⟨⟨e₁.trans e₂, by simp [hi₁, hi₂], fun q => (ha₁ q).trans (ha₂ (e₁ q)),
    fun q u q' => (ht₁ q u q').trans (ht₂ (e₁ q) u (e₁ q'))⟩⟩

public theorem isomorphic_reindex {Q' : Type*} (e : Q ≃ Q') (A : DSA α Q) :
    A.Isomorphic (A.reindex e) := by
  refine ⟨⟨e, rfl, fun q => by simp [reindex], fun q u q' => ?_⟩⟩
  simp only [reindex, Finset.mem_map]
  constructor
  · intro h; exact ⟨⟨q, u, q'⟩, h, rfl⟩
  · rintro ⟨⟨s, l, d⟩, h, hEq⟩
    change (⟨e s, l, e d⟩ : Transition α Q') = ⟨e q, u, e q'⟩ at hEq
    simp only [Transition.mk.injEq] at hEq
    have hs := e.injective hEq.1
    have hd := e.injective hEq.2.2
    subst hs; subst hd; cases hEq.2.1; exact h

public theorem Isomorphic.totalSize_eq {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    {A : DSA α Q₁} {B : DSA α Q₂} (h : A.Isomorphic B) :
    A.totalSize = B.totalSize := by
  obtain ⟨e, _, _, htr⟩ := h.exists_equiv
  have hcardQ : Fintype.card Q₁ = Fintype.card Q₂ := Fintype.card_congr e
  let f : Transition α Q₁ ↪ Transition α Q₂ :=
    ⟨fun t => ⟨e t.src, t.label, e t.dst⟩, fun t₁ t₂ heq => by
      cases t₁; cases t₂
      simp only [Transition.mk.injEq] at heq
      exact Transition.ext (e.injective heq.1) heq.2.1 (e.injective heq.2.2)⟩
  have hmap : A.transitions.map f = B.transitions := by
    ext ⟨q, u, q'⟩
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨⟨s, l, d⟩, hs, hEq⟩
      change (⟨e s, l, e d⟩ : Transition α Q₂) = ⟨q, u, q'⟩ at hEq
      simp only [Transition.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      exact (htr s l d).1 hs
    · intro hb
      refine ⟨⟨e.symm q, u, e.symm q'⟩, (htr _ _ _).2 (by simpa using hb), ?_⟩
      change (⟨e (e.symm q), u, e (e.symm q')⟩ : Transition α Q₂) = ⟨q, u, q'⟩
      simp
  simp only [totalSize, hcardQ, ← hmap, Finset.card_map, Finset.sum_map]
  rfl

public theorem Isomorphic.language_eq {Q₁ Q₂ : Type*} {A : DSA α Q₁} {B : DSA α Q₂}
    (h : A.Isomorphic B) : A.language = B.language := by
  obtain ⟨e, hinit, hacc, htr⟩ := h.exists_equiv
  have hout : ∀ q, A.out q = B.out (e q) := by
    intro q; ext u; simp only [mem_out]
    constructor
    · rintro ⟨q', hq'⟩; exact ⟨e q', (htr q u q').1 hq'⟩
    · rintro ⟨q', hq'⟩; exact ⟨e.symm q', (htr q u (e.symm q')).2 (by simpa using hq')⟩
  have hmv : ∀ t w, A.IsMove t w ↔ B.IsMove ⟨e t.src, t.label, e t.dst⟩ w := by
    intro ⟨q, u, q'⟩ w
    constructor
    · intro h
      exact ⟨(htr q u q').1 h.mem_transitions,
        h.longest.of_set_eq (hout q),
        fun p hp hne l hl => h.no_proper_prefix p hp hne l ((hout q).symm ▸ hl)⟩
    · intro h
      exact ⟨(htr q u q').2 h.mem_transitions,
        h.longest.of_set_eq (hout q).symm,
        fun p hp hne l hl => h.no_proper_prefix p hp hne l ((hout q) ▸ hl)⟩
  have hno : ∀ q w, A.HasNoMovePrefix q w ↔ B.HasNoMovePrefix (e q) w := by
    intro q w
    simp only [HasNoMovePrefix, hout]
  have hrun : ∀ q w qEnd rem, A.RunFrom q w qEnd rem ↔ B.RunFrom (e q) w (e qEnd) rem := by
    intro q w qEnd rem
    constructor
    · intro hr
      induction hr with
      | stop hs => exact RunFrom.stop ((hno _ _).1 hs)
      | step hsrc hdst hm _ ih =>
        exact RunFrom.step (congrArg e hsrc) (congrArg e hdst) ((hmv _ _).1 hm) ih
    · intro hr
      generalize hq' : e q = q₁ at hr
      generalize hqEnd' : e qEnd = qEnd₁ at hr
      induction hr generalizing q qEnd with
      | stop hs =>
        subst hq'
        have hEq : q = qEnd := e.injective hqEnd'.symm
        subst hEq
        exact RunFrom.stop ((hno _ _).2 hs)
      | step hsrc hdst hm _ ih =>
        rename_i q₁' q₂' qE' w₁ w₂ rem' t' _
        subst hq'
        let t₀ : Transition α Q₁ := ⟨e.symm t'.src, t'.label, e.symm t'.dst⟩
        have hm₀ : A.IsMove t₀ w₁ := (hmv t₀ w₁).2 (by simpa [t₀] using hm)
        exact RunFrom.step (by simp [t₀, hsrc]) (by simp [t₀, hdst]) hm₀
          (ih (e.symm q₂') qEnd (by simp) hqEnd')
  ext w
  change (∃ qEnd ∈ A.accept, A.RunFrom A.init w qEnd []) ↔
    (∃ qEnd ∈ B.accept, B.RunFrom B.init w qEnd [])
  rw [← hinit]
  constructor
  · rintro ⟨qEnd, ha, hr⟩
    exact ⟨e qEnd, (hacc qEnd).1 ha, (hrun _ _ _ _).1 hr⟩
  · rintro ⟨qEnd, ha, hr⟩
    exact ⟨e.symm qEnd, (hacc (e.symm qEnd)).2 (by simpa using ha),
      (hrun _ _ _ _).2 (by simpa using hr)⟩

public theorem reindex_language {Q' : Type*} (e : Q ≃ Q') (A : DSA α Q) :
    (A.reindex e).language = A.language :=
  (A.isomorphic_reindex e).language_eq.symm

public theorem reindex_totalSize {Q' : Type*} [Fintype Q] [Fintype Q'] (e : Q ≃ Q')
    (A : DSA α Q) : (A.reindex e).totalSize = A.totalSize :=
  (A.isomorphic_reindex e).totalSize_eq.symm

end DSA

/-! ### Complete DFAs, Trim DFAs, and Trim DGAs (Section 2) -/

/-- Total size of a complete DFA `M : DFA α Q` (states + edges + label lengths =
`|Q| * (1 + 2 * |Σ|)`). -/
public def completeDFATotalSize {α : Type u} {Q : Type v} [Fintype α] [Fintype Q]
    (_M : DFA α Q) : ℕ :=
  Fintype.card Q * (1 + 2 * Fintype.card α)

/-- Formula for `completeDFATotalSize`. -/
public theorem completeDFATotalSize_eq {α : Type u} {Q : Type v} [Fintype α] [Fintype Q]
    (M : DFA α Q) :
    completeDFATotalSize M = Fintype.card Q * (1 + 2 * Fintype.card α) := by
  rfl

/-- A **trim DFA** with partial transition function `step : Q → α → Option Q`
(Section 2, line 444). -/
@[ext]
public structure TrimDFA (α : Type u) (Q : Type v) where
  /-- Partial transition function `δ : Q × Σ ⇀ Q`. -/
  step : Q → α → Option Q
  /-- Initial state `q^{init}`. -/
  start : Q
  /-- Accepting states `F ⊆ Q`. -/
  accept : Set Q

namespace TrimDFA

variable {α : Type u} {Q : Type v}

/-- Evaluate a trim DFA from state `q` on word `w`, returning `none` if no run exists. -/
public def evalFrom (M : TrimDFA α Q) (q : Q) : List α → Option Q
  | [] => some q
  | a :: w => (M.step q a).bind (fun q' => M.evalFrom q' w)

@[simp]
public theorem evalFrom_nil (M : TrimDFA α Q) (q : Q) : M.evalFrom q [] = some q := by
  rfl

@[simp]
public theorem evalFrom_cons (M : TrimDFA α Q) (q : Q) (a : α) (w : List α) :
    M.evalFrom q (a :: w) = (M.step q a).bind (fun q' => M.evalFrom q' w) := by
  rfl

public theorem evalFrom_append (M : TrimDFA α Q) (q : Q) (u v : List α) :
    M.evalFrom q (u ++ v) = (M.evalFrom q u).bind (fun q' => M.evalFrom q' v) := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, evalFrom_cons]
    cases h : M.step q a with
    | none => rfl
    | some q' => exact ih q'

/-- Evaluate a trim DFA from its start state. -/
public def eval (M : TrimDFA α Q) (w : List α) : Option Q :=
  M.evalFrom M.start w

/-- Language recognized by a trim DFA. -/
public def accepts (M : TrimDFA α Q) : Language α :=
  { w | ∃ q ∈ M.accept, M.eval w = some q }

/-- Membership characterization for `TrimDFA.accepts`. -/
public theorem mem_accepts_iff {M : TrimDFA α Q} {w : List α} :
    w ∈ M.accepts ↔ ∃ q ∈ M.accept, M.evalFrom M.start w = some q :=
  Iff.rfl

/-- Number of defined transitions of a trim DFA. -/
public def edgeCount [Fintype α] [Fintype Q] (M : TrimDFA α Q) : ℕ :=
  (Finset.univ.filter (fun p : Q × α => (M.step p.1 p.2).isSome)).card

/-- Formula for `TrimDFA.edgeCount`. -/
public theorem edgeCount_eq [Fintype α] [Fintype Q] (M : TrimDFA α Q) :
    M.edgeCount = (Finset.univ.filter (fun p : Q × α => (M.step p.1 p.2).isSome)).card := by
  rfl

/-- Total size of a trim DFA (states + edges + unit label lengths = `|Q| + 2 * |E|`). -/
public def totalSize [Fintype α] [Fintype Q] (M : TrimDFA α Q) : ℕ :=
  Fintype.card Q + 2 * M.edgeCount

/-- Formula for `TrimDFA.totalSize`. -/
public theorem totalSize_eq [Fintype α] [Fintype Q] (M : TrimDFA α Q) :
    M.totalSize = Fintype.card Q + 2 * M.edgeCount := by
  rfl

/-- Reindex a trim DFA along a bijection of state types. -/
public def reindex {Q' : Type*} (e : Q ≃ Q') (M : TrimDFA α Q) : TrimDFA α Q' where
  step q a := (M.step (e.symm q) a).map e
  start := e M.start
  accept := e.symm ⁻¹' M.accept

public theorem evalFrom_reindex {Q' : Type*} (e : Q ≃ Q') (M : TrimDFA α Q) (q : Q) (w : List α) :
    (M.reindex e).evalFrom (e q) w = (M.evalFrom q w).map e := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [evalFrom_cons, reindex, Equiv.symm_apply_apply]
    cases h : M.step q a with
    | none => rfl
    | some q' => exact ih q'

public theorem accepts_reindex {Q' : Type*} (e : Q ≃ Q') (M : TrimDFA α Q) :
    (M.reindex e).accepts = M.accepts := by
  ext w
  change (∃ q, e.symm q ∈ M.accept ∧ (M.reindex e).evalFrom (e M.start) w = some q) ↔
    (∃ q ∈ M.accept, M.evalFrom M.start w = some q)
  rw [evalFrom_reindex]
  constructor
  · rintro ⟨q, hacc, hmap⟩
    cases h : M.evalFrom M.start w with
    | none => simp [h] at hmap
    | some q₀ =>
      simp only [h, Option.map_some, Option.some.injEq] at hmap
      subst hmap
      exact ⟨q₀, by simpa using hacc, rfl⟩
  · rintro ⟨q₀, hacc, hev⟩
    exact ⟨e q₀, by simpa using hacc, by simp [hev]⟩

public theorem totalSize_reindex {Q' : Type*} [Fintype α] [Fintype Q] [Fintype Q']
    (e : Q ≃ Q') (M : TrimDFA α Q) : (M.reindex e).totalSize = M.totalSize := by
  simp only [totalSize, Fintype.card_congr e.symm, edgeCount]
  congr 2
  refine Finset.card_bij (fun p _ => (e.symm p.1, p.2)) ?_ ?_ ?_
  · intro ⟨q, a⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, reindex, Option.isSome_map] at hp ⊢
    exact hp
  · intro ⟨q₁, a₁⟩ _ ⟨q₂, a₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.symm.injective h.1) h.2
  · intro ⟨q, a⟩ hp
    refine ⟨(e q, a), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, reindex, Equiv.symm_apply_apply,
      Option.isSome_map] at hp ⊢
    exact hp

/-- Embed a complete Mathlib `DFA` as a `TrimDFA` with the same language and total size. -/
public def ofDFA (M : DFA α Q) : TrimDFA α Q where
  step q a := some (M.step q a)
  start := M.start
  accept := M.accept

public theorem ofDFA_accepts (M : DFA α Q) : (ofDFA M).accepts = M.accepts := by
  have heval : ∀ q w, (ofDFA M).evalFrom q w = some (M.evalFrom q w) := by
    intro q w
    induction w generalizing q with
    | nil => rfl
    | cons a w ih => exact ih (M.step q a)
  ext w
  change (∃ q ∈ M.accept, (ofDFA M).evalFrom M.start w = some q) ↔ M.evalFrom M.start w ∈ M.accept
  rw [heval]
  simp

public theorem ofDFA_totalSize [Fintype α] [Fintype Q] (M : DFA α Q) :
    (ofDFA M).totalSize = completeDFATotalSize M := by
  simp only [totalSize, edgeCount, ofDFA, Option.isSome_some, Finset.filter_true,
    Finset.card_univ, Fintype.card_prod, completeDFATotalSize]
  ring

end TrimDFA

/-- A **Deterministic Generalized Automaton (DGA)** (Section 2, line 472; Giammarresi et al. 1999).
Outgoing edge labels from each state are nonempty and form a prefix-free set. -/
@[ext]
public structure DGA (α : Type u) (Q : Type v) where
  /-- Initial state `q^{init}`. -/
  init : Q
  /-- Finite set of word-labeled edges `E ⊆ Q × Σ⁺ × Q`. -/
  edges : Finset (Transition α Q)
  /-- Accepting states `F ⊆ Q`. -/
  accept : Set Q
  /-- Every edge label is nonempty (`label ∈ Σ⁺`). -/
  nonempty_label : ∀ t ∈ edges, t.label ≠ []
  /-- Determinism: at most one edge for each `(src, label)`. -/
  deterministic : ∀ t₁ ∈ edges, ∀ t₂ ∈ edges,
    t₁.src = t₂.src → t₁.label = t₂.label → t₁.dst = t₂.dst
  /-- Prefix-freeness of outgoing labels from each state. -/
  prefix_free : ∀ t₁ ∈ edges, ∀ t₂ ∈ edges,
    t₁.src = t₂.src → t₁.label <+: t₂.label → t₁.label = t₂.label

namespace DGA

variable {α : Type u} {Q : Type v}

/-- Inductive DGA run from state `q` consuming word `w` to state `qEnd`. -/
public inductive RunFrom (H : DGA α Q) : Q → List α → Q → Prop
  /-- Empty run staying at `q`. -/
  | nil (q : Q) : RunFrom H q [] q
  /-- Step along an edge `t ∈ H.edges` consuming `t.label`. -/
  | step {q q' qEnd : Q} {w : List α} {t : Transition α Q}
      (ht : t ∈ H.edges) (hsrc : t.src = q) (hdst : t.dst = q')
      (hrest : RunFrom H q' w qEnd) :
      RunFrom H q (t.label ++ w) qEnd

/-- Language recognized by a DGA. -/
public def language (H : DGA α Q) : Language α :=
  { w | ∃ qEnd ∈ H.accept, H.RunFrom H.init w qEnd }

/-- Membership characterization for `DGA.language`. -/
public theorem mem_language_iff {H : DGA α Q} {w : List α} :
    w ∈ H.language ↔ ∃ qEnd ∈ H.accept, H.RunFrom H.init w qEnd :=
  Iff.rfl

/-- Total size of a DGA: `|Q| + |E| + ∑_{e ∈ E} |e.label|`. -/
public def totalSize [Fintype Q] (H : DGA α Q) : ℕ :=
  Fintype.card Q + H.edges.card + ∑ t ∈ H.edges, t.label.length

/-- Formula for `DGA.totalSize`. -/
public theorem totalSize_eq [Fintype Q] (H : DGA α Q) :
    H.totalSize = Fintype.card Q + H.edges.card + ∑ t ∈ H.edges, t.label.length := by
  rfl

/-- Determinism of DGA runs: every word has at most one run endpoint from `q`. -/
public theorem RunFrom.unique {H : DGA α Q} {q q₁ q₂ : Q} {w : List α}
    (h₁ : H.RunFrom q w q₁) (h₂ : H.RunFrom q w q₂) : q₁ = q₂ := by
  induction h₁ generalizing q₂ with
  | nil q =>
    generalize hw : ([] : List α) = w₀ at h₂
    cases h₂ with
    | nil => rfl
    | @step _ _ _ _ t ht _ _ _ =>
      have := List.append_eq_nil_iff.1 hw.symm
      exact False.elim (H.nonempty_label t ht this.1)
  | @step _ q₁' qEnd₁ w₁ t₁ ht₁ hsrc₁ hdst₁ _ ih =>
    generalize hw : t₁.label ++ w₁ = w₀ at h₂
    cases h₂ with
    | nil =>
      have := List.append_eq_nil_iff.1 hw
      exact False.elim (H.nonempty_label t₁ ht₁ this.1)
    | @step _ q₂' _ w₂ t₂ ht₂ hsrc₂ hdst₂ hrest₂ =>
      have hsrc : t₁.src = t₂.src := hsrc₁.trans hsrc₂.symm
      have hp₁ : t₁.label <+: t₁.label ++ w₁ := List.prefix_append _ _
      have hp₂ : t₂.label <+: t₁.label ++ w₁ := hw ▸ List.prefix_append _ _
      have hlbl : t₁.label = t₂.label := by
        rcases le_total t₁.label.length t₂.label.length with hle | hle
        · exact H.prefix_free t₁ ht₁ t₂ ht₂ hsrc
            (isPrefix_of_isPrefix_of_length_le hp₁ hp₂ hle)
        · exact (H.prefix_free t₂ ht₂ t₁ ht₁ hsrc.symm
            (isPrefix_of_isPrefix_of_length_le hp₂ hp₁ hle)).symm
      have hdst : t₁.dst = t₂.dst := H.deterministic t₁ ht₁ t₂ ht₂ hsrc hlbl
      have hw' : w₁ = w₂ := by
        rw [hlbl] at hw
        exact List.append_cancel_left hw
      subst hw'
      have hq' : q₁' = q₂' := hdst₁.symm.trans (hdst.trans hdst₂)
      subst hq'
      exact ih hrest₂

/-- Reindex a DGA along a state bijection. -/
public def reindex {Q' : Type*} (e : Q ≃ Q') (H : DGA α Q) : DGA α Q' where
  init := e H.init
  edges := H.edges.map (DSA.mapTransition e)
  accept := e.symm ⁻¹' H.accept
  nonempty_label := by
    intro t ht
    rw [Finset.mem_map] at ht
    obtain ⟨t₀, ht₀, rfl⟩ := ht
    exact H.nonempty_label t₀ ht₀
  deterministic := by
    intro t₁ ht₁ t₂ ht₂ hsrc hlbl
    rw [Finset.mem_map] at ht₁ ht₂
    obtain ⟨s₁, hs₁, rfl⟩ := ht₁
    obtain ⟨s₂, hs₂, rfl⟩ := ht₂
    exact congrArg e (H.deterministic s₁ hs₁ s₂ hs₂ (e.injective hsrc) hlbl)
  prefix_free := by
    intro t₁ ht₁ t₂ ht₂ hsrc hpref
    rw [Finset.mem_map] at ht₁ ht₂
    obtain ⟨s₁, hs₁, rfl⟩ := ht₁
    obtain ⟨s₂, hs₂, rfl⟩ := ht₂
    exact H.prefix_free s₁ hs₁ s₂ hs₂ (e.injective hsrc) hpref

public theorem reindex_language {Q' : Type*} (e : Q ≃ Q') (H : DGA α Q) :
    (H.reindex e).language = H.language := by
  have hrun : ∀ q w qEnd, H.RunFrom q w qEnd ↔ (H.reindex e).RunFrom (e q) w (e qEnd) := by
    intro q w qEnd
    constructor
    · intro hr
      induction hr with
      | nil _ => exact RunFrom.nil _
      | @step _ _ _ _ t ht hsrc hdst _ ih =>
        refine RunFrom.step (t := DSA.mapTransition e t) ?_ (congrArg e hsrc)
          (congrArg e hdst) ih
        exact Finset.mem_map.2 ⟨t, ht, rfl⟩
    · intro hr
      generalize hq₁ : e q = q₁ at hr
      generalize hq₂ : e qEnd = q₂ at hr
      induction hr generalizing q qEnd with
      | nil _ =>
        subst hq₁
        have hEq := e.injective hq₂.symm
        subst hEq
        exact RunFrom.nil q
      | @step _ q₂' _ _ t' ht hsrc hdst _ ih =>
        subst hq₁
        rw [reindex, Finset.mem_map] at ht
        obtain ⟨t₀, ht₀, rfl⟩ := ht
        exact RunFrom.step ht₀ (e.injective hsrc) rfl (ih t₀.dst qEnd hdst hq₂)
  ext w
  change (∃ qEnd, e.symm qEnd ∈ H.accept ∧ (H.reindex e).RunFrom (e H.init) w qEnd) ↔
    (∃ qEnd ∈ H.accept, H.RunFrom H.init w qEnd)
  constructor
  · rintro ⟨qEnd, hacc, hr⟩
    exact ⟨e.symm qEnd, hacc, (hrun _ _ _).2 (by simpa using hr)⟩
  · rintro ⟨qEnd, hacc, hr⟩
    exact ⟨e qEnd, by simpa using hacc, (hrun _ _ _).1 hr⟩

public theorem reindex_totalSize {Q' : Type*} [Fintype Q] [Fintype Q'] (e : Q ≃ Q')
    (H : DGA α Q) : (H.reindex e).totalSize = H.totalSize := by
  simp only [totalSize, reindex, Fintype.card_congr e.symm, Finset.card_map, Finset.sum_map]
  rfl

/-- Embed a trim DFA as a trim DGA with the same language and total size. -/
public def ofTrimDFA [DecidableEq α] [DecidableEq Q] [Fintype α] [Fintype Q]
    (M : TrimDFA α Q) : DGA α Q where
  init := M.start
  edges :=
    (Finset.univ.filter (fun p : Q × α => (M.step p.1 p.2).isSome)).attach.image
      (fun ⟨p, hp⟩ =>
        ⟨p.1, [p.2], (M.step p.1 p.2).get (Finset.mem_filter.1 hp).2⟩)
  accept := M.accept
  nonempty_label := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := ht
    simp
  deterministic := by
    intro t₁ ht₁ t₂ ht₂ hsrc hlbl
    rw [Finset.mem_image] at ht₁ ht₂
    obtain ⟨⟨p₁, hp₁⟩, _, rfl⟩ := ht₁
    obtain ⟨⟨p₂, hp₂⟩, _, rfl⟩ := ht₂
    simp only [List.cons.injEq, and_true] at hsrc hlbl ⊢
    cases p₁; cases p₂
    simp only at hsrc hlbl ⊢
    subst hsrc; subst hlbl; rfl
  prefix_free := by
    intro t₁ ht₁ t₂ ht₂ _ hpref
    rw [Finset.mem_image] at ht₁ ht₂
    obtain ⟨⟨p₁, hp₁⟩, _, rfl⟩ := ht₁
    obtain ⟨⟨p₂, hp₂⟩, _, rfl⟩ := ht₂
    obtain ⟨s, hs⟩ := hpref
    simp only [List.singleton_append, List.cons.injEq] at hs
    exact congrArg (fun x => [x]) hs.1

public theorem ofTrimDFA_language [DecidableEq α] [DecidableEq Q] [Fintype α] [Fintype Q]
    (M : TrimDFA α Q) : (ofTrimDFA M).language = M.accepts := by
  have hmem : ∀ q a q', (⟨q, [a], q'⟩ : Transition α Q) ∈ (ofTrimDFA M).edges ↔
      M.step q a = some q' := by
    intro q a q'
    simp only [ofTrimDFA, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨⟨p₁, p₂⟩, hp, hEq⟩
      simp only [Transition.mk.injEq, List.cons.injEq, and_true] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      exact (Option.some_get _).symm
    · intro h
      refine ⟨(q, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [h]⟩, ?_⟩
      simp [h]
  have hrun : ∀ q w qEnd, (ofTrimDFA M).RunFrom q w qEnd ↔ M.evalFrom q w = some qEnd := by
    intro q w qEnd
    constructor
    · intro hr
      induction hr with
      | nil _ => rfl
      | step ht hsrc hdst _ ih =>
        rename_i t _
        have hlen : ∃ a, t.label = [a] := by
          simp only [ofTrimDFA, Finset.mem_image] at ht
          obtain ⟨⟨p, _⟩, _, rfl⟩ := ht
          exact ⟨p.2, rfl⟩
        obtain ⟨a, ha⟩ := hlen
        have hteq : t = ⟨t.src, [a], t.dst⟩ := Transition.ext rfl ha rfl
        rw [hteq] at ht
        have hstep := (hmem t.src a t.dst).1 ht
        rw [ha, List.singleton_append, TrimDFA.evalFrom_cons, ← hsrc, hstep, Option.bind_some, hdst]
        exact ih
    · intro hev
      induction w generalizing q with
      | nil =>
        simp only [TrimDFA.evalFrom_nil, Option.some.injEq] at hev
        subst hev
        exact RunFrom.nil q
      | cons a w ih =>
        simp only [TrimDFA.evalFrom_cons] at hev
        cases hstep : M.step q a with
        | none => simp [hstep] at hev
        | some q' =>
          simp only [hstep, Option.bind_some] at hev
          exact RunFrom.step (t := ⟨q, [a], q'⟩) ((hmem q a q').2 hstep) rfl rfl (ih q' hev)
  ext w
  change (∃ qEnd ∈ M.accept, (ofTrimDFA M).RunFrom M.start w qEnd) ↔
    (∃ q ∈ M.accept, M.evalFrom M.start w = some q)
  simp only [hrun]

public theorem ofTrimDFA_totalSize [DecidableEq α] [DecidableEq Q] [Fintype α] [Fintype Q]
    (M : TrimDFA α Q) : (ofTrimDFA M).totalSize = M.totalSize := by
  have hcard : (ofTrimDFA M).edges.card = M.edgeCount := by
    rw [ofTrimDFA, Finset.card_image_of_injective]
    · rw [Finset.card_attach]; rfl
    · intro ⟨p₁, _⟩ ⟨p₂, _⟩ h
      simp only [Transition.mk.injEq, List.cons.injEq, and_true] at h
      exact Subtype.ext (Prod.ext h.1 h.2.1)
  have hsum : ∑ t ∈ (ofTrimDFA M).edges, t.label.length = (ofTrimDFA M).edges.card := by
    rw [Finset.sum_congr rfl (g := fun _ => 1)]
    · simp
    · intro t ht
      simp only [ofTrimDFA, Finset.mem_image] at ht
      obtain ⟨⟨p, _⟩, _, rfl⟩ := ht
      rfl
  simp only [totalSize, TrimDFA.totalSize, hsum, hcard]
  ring

end DGA

/-! ### Minimal Automaton Sizes for a Language -/

section MinDFASizes

variable {α : Type u} [Fintype α]

/-- Size `n_F^{cmp}` of the minimal complete DFA for `L` (Theorem `thm:comparing-dsa-with-dfa-dga`).
-/
public noncomputable def minCompleteDFASize (L : Language α) : ℕ :=
  sInf { k : ℕ | ∃ (n : ℕ) (M : DFA α (Fin n)), M.accepts = L ∧ completeDFATotalSize M = k }

/-- Size `n_F^{trim}` of the minimal trim DFA for `L` (Theorem `thm:comparing-dsa-with-dfa-dga`).
-/
public noncomputable def minTrimDFASize (L : Language α) : ℕ :=
  sInf { k : ℕ | ∃ (n : ℕ) (M : TrimDFA α (Fin n)), M.accepts = L ∧ M.totalSize = k }

/-- Any finite complete DFA accepting `L` upper-bounds `minCompleteDFASize L`. -/
public theorem minCompleteDFASize_le {Q : Type*} [Fintype Q] (M : DFA α Q) :
    minCompleteDFASize M.accepts ≤ completeDFATotalSize M := by
  classical
  let e := Fintype.equivFin Q
  refine Nat.sInf_le ⟨Fintype.card Q, M.reindex e, M.accepts_reindex e, ?_⟩
  simp [completeDFATotalSize]

/-- Any finite trim DFA accepting `L` upper-bounds `minTrimDFASize L`. -/
public theorem minTrimDFASize_le {Q : Type*} [Fintype Q] (M : TrimDFA α Q) :
    minTrimDFASize M.accepts ≤ M.totalSize := by
  classical
  let e := Fintype.equivFin Q
  exact Nat.sInf_le ⟨Fintype.card Q, M.reindex e, M.accepts_reindex e, M.totalSize_reindex e⟩

/-- Lower-bound principle for `minCompleteDFASize`. -/
public theorem le_minCompleteDFASize {L : Language α} {c : ℕ}
    (hnonempty : ∃ (n : ℕ) (M : DFA α (Fin n)), M.accepts = L)
    (hle : ∀ (n : ℕ) (M : DFA α (Fin n)), M.accepts = L → c ≤ completeDFATotalSize M) :
    c ≤ minCompleteDFASize L := by
  obtain ⟨n, M, hM⟩ := hnonempty
  refine le_csInf ⟨completeDFATotalSize M, n, M, hM, rfl⟩ ?_
  rintro k ⟨n', M', hM', rfl⟩
  exact hle n' M' hM'

/-- Lower-bound principle for `minTrimDFASize`. -/
public theorem le_minTrimDFASize {L : Language α} {c : ℕ}
    (hnonempty : ∃ (n : ℕ) (M : TrimDFA α (Fin n)), M.accepts = L)
    (hle : ∀ (n : ℕ) (M : TrimDFA α (Fin n)), M.accepts = L → c ≤ M.totalSize) :
    c ≤ minTrimDFASize L := by
  obtain ⟨n, M, hM⟩ := hnonempty
  refine le_csInf ⟨M.totalSize, n, M, hM, rfl⟩ ?_
  rintro k ⟨n', M', hM', rfl⟩
  exact hle n' M' hM'

/-- Existence of a finite complete DFA achieving `minCompleteDFASize L`. -/
public theorem exists_minCompleteDFASize {L : Language α}
    (hnonempty : ∃ (n : ℕ) (M : DFA α (Fin n)), M.accepts = L) :
    ∃ (n : ℕ) (M : DFA α (Fin n)),
      M.accepts = L ∧ completeDFATotalSize M = minCompleteDFASize L := by
  obtain ⟨n, M, hM⟩ := hnonempty
  have hmem : minCompleteDFASize L ∈
      { k : ℕ | ∃ (n : ℕ) (M : DFA α (Fin n)), M.accepts = L ∧ completeDFATotalSize M = k } :=
    Nat.sInf_mem ⟨completeDFATotalSize M, n, M, hM, rfl⟩
  exact hmem

end MinDFASizes

section MinWordAutomataSizes

variable {α : Type u}

/-- Size `n_G^{trim}` of the minimal trim DGA for `L` (Theorem `thm:comparing-dsa-with-dfa-dga`).
-/
public noncomputable def minTrimDGASize (L : Language α) : ℕ :=
  sInf { k : ℕ | ∃ (n : ℕ) (H : DGA α (Fin n)), H.language = L ∧ H.totalSize = k }

/-- Size `n_S` of the minimal DSA for `L` (Theorem `thm:comparing-dsa-with-dfa-dga`). -/
public noncomputable def minDSASize (L : Language α) : ℕ :=
  sInf { k : ℕ | ∃ (n : ℕ) (A : DSA α (Fin n)), A.language = L ∧ A.totalSize = k }

/-- Any finite trim DGA accepting `L` upper-bounds `minTrimDGASize L`. -/
public theorem minTrimDGASize_le {Q : Type*} [Fintype Q] (H : DGA α Q) :
    minTrimDGASize H.language ≤ H.totalSize := by
  classical
  let e := Fintype.equivFin Q
  exact Nat.sInf_le ⟨Fintype.card Q, H.reindex e, H.reindex_language e, H.reindex_totalSize e⟩

/-- Any finite DSA accepting `L` upper-bounds `minDSASize L`. -/
public theorem minDSASize_le {Q : Type*} [Fintype Q] (A : DSA α Q) :
    minDSASize A.language ≤ A.totalSize := by
  classical
  let e := Fintype.equivFin Q
  exact Nat.sInf_le ⟨Fintype.card Q, A.reindex e, A.reindex_language e, A.reindex_totalSize e⟩

/-- Lower-bound principle for `minTrimDGASize`. -/
public theorem le_minTrimDGASize {L : Language α} {c : ℕ}
    (hnonempty : ∃ (n : ℕ) (H : DGA α (Fin n)), H.language = L)
    (hle : ∀ (n : ℕ) (H : DGA α (Fin n)), H.language = L → c ≤ H.totalSize) :
    c ≤ minTrimDGASize L := by
  obtain ⟨n, H, hH⟩ := hnonempty
  refine le_csInf ⟨H.totalSize, n, H, hH, rfl⟩ ?_
  rintro k ⟨n', H', hH', rfl⟩
  exact hle n' H' hH'

/-- Lower-bound principle for `minDSASize`. -/
public theorem le_minDSASize {L : Language α} {c : ℕ}
    (hnonempty : ∃ (n : ℕ) (A : DSA α (Fin n)), A.language = L)
    (hle : ∀ (n : ℕ) (A : DSA α (Fin n)), A.language = L → c ≤ A.totalSize) :
    c ≤ minDSASize L := by
  obtain ⟨n, A, hA⟩ := hnonempty
  refine le_csInf ⟨A.totalSize, n, A, hA, rfl⟩ ?_
  rintro k ⟨n', A', hA', rfl⟩
  exact hle n' A' hA'

/-- Existence of a finite DSA achieving `minDSASize L` whenever `L` is recognized by some DSA. -/
public theorem exists_minDSASize {L : Language α}
    (hnonempty : ∃ (n : ℕ) (A : DSA α (Fin n)), A.language = L) :
    ∃ (n : ℕ) (A : DSA α (Fin n)), A.language = L ∧ A.totalSize = minDSASize L := by
  obtain ⟨n, A, hA⟩ := hnonempty
  have hmem : minDSASize L ∈
      { k : ℕ | ∃ (n : ℕ) (A : DSA α (Fin n)), A.language = L ∧ A.totalSize = k } :=
    Nat.sInf_mem ⟨A.totalSize, n, A, hA, rfl⟩
  exact hmem

/-- A DSA `A` is minimal for its language if no finite DSA accepting the same language has
strictly smaller total size. -/
public def DSA.IsMinimal {Q : Type*} [Fintype Q] (A : DSA α Q) : Prop :=
  ∀ {Q' : Type} [Fintype Q'] (B : DSA α Q'), B.language = A.language → A.totalSize ≤ B.totalSize

public theorem DSA.isMinimal_iff {Q : Type*} [Fintype Q] {A : DSA α Q} :
    A.IsMinimal ↔
      ∀ {Q' : Type} [Fintype Q'] (B : DSA α Q'),
        B.language = A.language → A.totalSize ≤ B.totalSize :=
  Iff.rfl

public theorem DSA.IsMinimal.le_totalSize {Q : Type*} [Fintype Q] {A : DSA α Q}
    (hmin : A.IsMinimal) {Q' : Type*} [Fintype Q'] (B : DSA α Q')
    (hlang : B.language = A.language) : A.totalSize ≤ B.totalSize := by
  classical
  let e := Fintype.equivFin Q'
  have := hmin (B.reindex e) (by rw [B.reindex_language e, hlang])
  rwa [B.reindex_totalSize e] at this

public theorem DSA.IsMinimal.totalSize_eq_minDSASize {Q : Type*} [Fintype Q] {A : DSA α Q}
    (hmin : A.IsMinimal) : A.totalSize = minDSASize A.language := by
  refine le_antisymm ?_ (minDSASize_le A)
  refine le_csInf ⟨A.totalSize, ?_⟩ ?_
  · classical
    let e := Fintype.equivFin Q
    exact ⟨Fintype.card Q, A.reindex e, A.reindex_language e, A.reindex_totalSize e⟩
  · rintro k ⟨n, B, hlang, rfl⟩
    exact hmin B hlang

end MinWordAutomataSizes

end Papers.arxiv_2505_09353
