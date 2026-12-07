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

public import Papers.arxiv_2505_09353.UselessTransitions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Canonical DFAs Need Not Derive Minimal DSAs (Section 5, Figures `fig:dfa-m-star-dsa` &
`fig:m-star-star`)

This module formalizes the Section 5 observation of Keerthan, Srivathsan, Venkatesh, and Verma,
*"Deterministic Suffix-reading Automata"* (`arXiv:2505.09353`):

- `dfaMStar` is a minimal 5-state complete DFA `M*` over `Fin 12` (`0 = a`, `1 = b`,
  `2..11 = Σ \ {a, b}`).
- `dfaMStarStar` is a 6-state language-equivalent complete DFA `M**` obtained by splitting state `p`
  into equivalent states `p'` and `p`.
- `canonical_dfa_may_not_derive_minimal_dsa`: the DSA derived from `M**` using `S = {q₀, p, q₄}`
  has total size at most `66`, whereas every DSA derived from the canonical minimal DFA `M*` has
  total size at least `70`. Hence no DSA derived from `M*` is a minimal DSA for `L(M*)`.
-/

public section

namespace Papers.arxiv_2505_09353

/-- The 5-state minimal DFA `M*` from Figure `fig:dfa-m-star-dsa` over alphabet `Fin 12`
(`0 = a`, `1 = b`, `2..11 = Σ \ {a, b}`; states `0 = q₀`, `1 = q₁`, `2 = q₂`, `3 = q₄ (accept)`,
`4 = p`). -/
private def dfaMStar : DFA (Fin 12) (Fin 5) where
  start := 0
  accept := {3}
  step
    | 0, x => if x = 0 then 1 else if x = 1 then 4 else 0
    | 1, x => if x = 0 then 1 else if x = 1 then 2 else 0
    | 2, x => if x = 0 then 3 else 0
    | 3, _ => 3
    | 4, x => if x = 0 then 4 else if x = 1 then 3 else 0

/-- The 6-state equivalent DFA `M**` from Figure `fig:m-star-star` obtained by splitting `p` into
`4 = p'` and `5 = p`. -/
private def dfaMStarStar : DFA (Fin 12) (Fin 6) where
  start := 0
  accept := {3}
  step
    | 0, x => if x = 0 then 1 else if x = 1 then 4 else 0
    | 1, x => if x = 0 then 1 else if x = 1 then 2 else 0
    | 2, x => if x = 0 then 3 else 0
    | 3, _ => 3
    | 4, x => if x = 0 then 5 else if x = 1 then 3 else 0
    | 5, x => if x = 0 then 4 else if x = 1 then 3 else 0

/-- `dfaMStar` is a minimal complete DFA: no equivalent complete DFA has fewer than `5` states. -/
private theorem dfaMStar_minimal :
    ∀ {Q' : Type*} [Fintype Q'] (M' : DFA (Fin 12) Q'),
      M'.accepts = dfaMStar.accepts → 5 ≤ Fintype.card Q' := by
  intro Q' _ M' hM'
  let w : Fin 5 → List (Fin 12)
    | 0 => []
    | 1 => [0]
    | 2 => [0, 1]
    | 3 => [1, 1]
    | 4 => [1]
  let f : Fin 5 → Q' := fun i => M'.eval (w i)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have heqv : ∀ suf : List (Fin 12),
        dfaMStar.evalFrom 0 (w i ++ suf) = 3 ↔ dfaMStar.evalFrom 0 (w j ++ suf) = 3 := by
      intro suf
      have h1 : w i ++ suf ∈ dfaMStar.accepts ↔ w j ++ suf ∈ dfaMStar.accepts := by
        rw [← hM', DFA.mem_accepts, DFA.mem_accepts]
        change M'.evalFrom M'.start (w i ++ suf) ∈ M'.accept ↔
          M'.evalFrom M'.start (w j ++ suf) ∈ M'.accept
        rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append]
        change M'.evalFrom (f i) suf ∈ M'.accept ↔ M'.evalFrom (f j) suf ∈ M'.accept
        rw [hij]
      simpa only [DFA.mem_accepts, DFA.eval, dfaMStar, Set.mem_singleton_iff] using h1
    fin_cases i <;> fin_cases j <;>
      first
      | exact hne rfl
      | (have h := heqv []; revert h; decide)
      | (have h := heqv [0]; revert h; decide)
      | (have h := heqv [1]; revert h; decide)
      | (have h := heqv [1, 0]; revert h; decide)
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj

/-- `dfaMStarStar` recognizes the exact same language as `dfaMStar` (quotient `4, 5 ↦ 4`). -/
private theorem dfaMStarStar_accepts : dfaMStarStar.accepts = dfaMStar.accepts := by
  let proj : Fin 6 → Fin 5
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 3
    | 4 => 4
    | 5 => 4
  have hstep : ∀ (q : Fin 6) (x : Fin 12),
      proj (dfaMStarStar.step q x) = dfaMStar.step (proj q) x := by
    intro q x
    fin_cases q <;> (by_cases hx0 : x = 0 <;> by_cases hx1 : x = 1 <;>
      simp [proj, dfaMStarStar, dfaMStar, hx0, hx1])
  have heval : ∀ (q : Fin 6) (w : List (Fin 12)),
      proj (dfaMStarStar.evalFrom q w) = dfaMStar.evalFrom (proj q) w := by
    intro q w
    induction w generalizing q with
    | nil => rfl
    | cons a w ih => rw [DFA.evalFrom_cons, DFA.evalFrom_cons, ih, hstep]
  ext w
  rw [DFA.mem_accepts, DFA.mem_accepts]
  change dfaMStarStar.evalFrom 0 w = 3 ↔ dfaMStar.evalFrom 0 w = 3
  have h := heval 0 w
  rw [← h]
  generalize dfaMStarStar.evalFrom 0 w = q
  fin_cases q <;> decide

private theorem finset_sum_insert_le {ι : Type*} [DecidableEq ι] (f : ι → ℕ)
    (a : ι) (s : Finset ι) : ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]; omega
  · rw [Finset.sum_insert ha]

private theorem finset_sum_union_le {ι : Type*} [DecidableEq ι] (f : ι → ℕ)
    (s t : Finset ι) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

/-- **Section 5 Observation (Figures `fig:dfa-m-star-dsa` & `fig:m-star-star`)**:
There exists a minimal complete DFA `M*` (`dfaMStar`) and a larger equivalent complete DFA `M**`
(`dfaMStarStar`) such that a DSA derived from `M**` has strictly smaller total size than EVERY
DSA derived from `M*`. -/
public theorem canonical_dfa_may_not_derive_minimal_dsa :
    ∃ (M_min : DFA (Fin 12) (Fin 5)) (M_big : DFA (Fin 12) (Fin 6)),
      (∀ {Q' : Type*} [Fintype Q'] (M' : DFA (Fin 12) Q'),
        M'.accepts = M_min.accepts → 5 ≤ Fintype.card Q') ∧
      M_big.accepts = M_min.accepts ∧
      ∃ (S_big : Set (Fin 6)) (_ : Fintype S_big) (hst_big : IsSuffixTrackingSet M_big S_big),
        ∀ (S_min : Set (Fin 5)) [Fintype S_min] (hst_min : IsSuffixTrackingSet M_min S_min),
          (derivedDSA M_big S_big hst_big).totalSize <
            (derivedDSA M_min S_min hst_min).totalSize := by
  classical
  refine ⟨dfaMStar, dfaMStarStar, dfaMStar_minimal, dfaMStarStar_accepts, ?_⟩
  let S_big : Set (Fin 6) := {0, 3, 5}
  -- Step 1: Characterize simple words of `dfaMStarStar` modulo `S_big` ending in `{1, 2, 4}`.
  have hstep_to_1 : ∀ (q : Fin 6) (x : Fin 12),
      dfaMStarStar.step q x = 1 → (q = 0 ∨ q = 1) ∧ x = 0 := by
    intro q x h
    fin_cases q <;> (by_cases hx0 : x = 0 <;> by_cases hx1 : x = 1 <;>
      simp [dfaMStarStar, hx0, hx1] at h ⊢)
  have hstep_to_2 : ∀ (q : Fin 6) (x : Fin 12), dfaMStarStar.step q x = 2 → q = 1 ∧ x = 1 := by
    intro q x h
    fin_cases q <;> (by_cases hx0 : x = 0 <;> by_cases hx1 : x = 1 <;>
      simp [dfaMStarStar, hx0, hx1] at h ⊢)
  have hstep_to_4 : ∀ (q : Fin 6) (x : Fin 12),
      dfaMStarStar.step q x = 4 → (q = 0 ∧ x = 1) ∨ (q = 5 ∧ x = 0) := by
    intro q x h
    fin_cases q <;> (by_cases hx0 : x = 0 <;> by_cases hx1 : x = 1 <;>
      simp [dfaMStarStar, hx0, hx1] at h ⊢)
  have hbig_q1 : ∀ p ∈ S_big, ∀ w, IsSimpleWord dfaMStarStar S_big p 1 w ↔ p = 0 ∧ w = [0] := by
    intro p hp w
    constructor
    · intro hw
      obtain ⟨w', a, hwa⟩ : ∃ w' a, w = w' ++ [a] :=
        ⟨w.dropLast, w.getLast hw.ne_nil, (List.dropLast_append_getLast hw.ne_nil).symm⟩
      subst hwa
      have heval : dfaMStarStar.step (dfaMStarStar.evalFrom p w') a = 1 := by
        have := hw.eval_eq; rwa [DFA.evalFrom_append_singleton] at this
      obtain ⟨hq01, rfl⟩ := hstep_to_1 _ _ heval
      by_cases hw' : w' = []
      · subst hw'
        rw [DFA.evalFrom_nil] at hq01
        rcases hq01 with rfl | rfl
        · exact ⟨rfl, rfl⟩
        · simp [S_big] at hp
      · exfalso
        have hpos : 0 < w'.length := List.length_pos_iff.2 hw'
        have hlt : w'.length < (w' ++ [0]).length := by simp
        have htake : (w' ++ [0]).take w'.length = w' := by simp
        have hnotS : dfaMStarStar.evalFrom p w' ∉ S_big :=
          htake ▸ hw.inter_not_mem w'.length hpos hlt
        rcases hq01 with h0 | h1
        · exact hnotS (h0 ▸ (by simp [S_big] : (0 : Fin 6) ∈ S_big))
        · have hcyc := hw.no_cycle w'.length (w' ++ [0]).length (by simp) (le_refl _)
            (by rw [htake, List.take_length, h1, hw.eval_eq])
          omega
    · rintro ⟨rfl, rfl⟩
      exact isSimpleWord_singleton dfaMStarStar S_big 0 0
  have hbig_q2 : ∀ p ∈ S_big, ∀ w, IsSimpleWord dfaMStarStar S_big p 2 w ↔ p = 0 ∧ w = [0, 1] := by
    intro p hp w
    constructor
    · intro hw
      obtain ⟨w', a, hwa⟩ : ∃ w' a, w = w' ++ [a] :=
        ⟨w.dropLast, w.getLast hw.ne_nil, (List.dropLast_append_getLast hw.ne_nil).symm⟩
      subst hwa
      have heval : dfaMStarStar.step (dfaMStarStar.evalFrom p w') a = 2 := by
        have := hw.eval_eq; rwa [DFA.evalFrom_append_singleton] at this
      obtain ⟨hq1, rfl⟩ := hstep_to_2 _ _ heval
      by_cases hw' : w' = []
      · subst hw'; rw [DFA.evalFrom_nil] at hq1; rw [hq1] at hp; simp [S_big] at hp
      · have hpos : 0 < w'.length := List.length_pos_iff.2 hw'
        have hlt : w'.length < (w' ++ [1]).length := by simp
        have htake : (w' ++ [1]).take w'.length = w' := by simp
        have hsimp' : IsSimpleWord dfaMStarStar S_big p 1 w' :=
          hq1 ▸ (htake ▸ hw.take hpos hlt)
        obtain ⟨rfl, rfl⟩ := (hbig_q1 p hp w').1 hsimp'
        exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨by decide, by decide, ?_, ?_⟩
      · intro i hi hlt
        have hi1 : i = 1 := by simp at hlt; omega
        subst hi1; simp [dfaMStarStar, S_big]
      · intro i j hij hj heq
        have hj' : j ≤ 2 := by simpa using hj
        have hi' : i < 2 := lt_of_lt_of_le hij hj'
        interval_cases i <;> interval_cases j <;> simp [dfaMStarStar] at heq
  have hbig_p' : ∀ p ∈ S_big, ∀ w,
      IsSimpleWord dfaMStarStar S_big p 4 w ↔ (p = 0 ∧ w = [1]) ∨ (p = 5 ∧ w = [0]) := by
    intro p hp w
    constructor
    · intro hw
      obtain ⟨w', a, hwa⟩ : ∃ w' a, w = w' ++ [a] :=
        ⟨w.dropLast, w.getLast hw.ne_nil, (List.dropLast_append_getLast hw.ne_nil).symm⟩
      subst hwa
      have heval : dfaMStarStar.step (dfaMStarStar.evalFrom p w') a = 4 := by
        have := hw.eval_eq; rwa [DFA.evalFrom_append_singleton] at this
      have hsrc := hstep_to_4 _ _ heval
      by_cases hw' : w' = []
      · subst hw'; rw [DFA.evalFrom_nil] at hsrc
        rcases hsrc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · exfalso
        have hpos : 0 < w'.length := List.length_pos_iff.2 hw'
        have hlt : w'.length < (w' ++ [a]).length := by simp
        have htake : (w' ++ [a]).take w'.length = w' := by simp
        have hnotS : dfaMStarStar.evalFrom p w' ∉ S_big :=
          htake ▸ hw.inter_not_mem w'.length hpos hlt
        rcases hsrc with ⟨h0, _⟩ | ⟨h5, _⟩
        · exact hnotS (h0 ▸ (by simp [S_big] : (0 : Fin 6) ∈ S_big))
        · exact hnotS (h5 ▸ (by simp [S_big] : (5 : Fin 6) ∈ S_big))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact isSimpleWord_singleton dfaMStarStar S_big 0 1
      · exact isSimpleWord_singleton dfaMStarStar S_big 5 0
  -- Step 2: Prove `IsSuffixTrackingSet dfaMStarStar S_big`.
  have hst_big : IsSuffixTrackingSet dfaMStarStar S_big := by
    refine ⟨by simp [dfaMStarStar, S_big], by intro x hx; cases hx; simp [S_big], ?_, ?_⟩
    · rw [allTransitionsSuffixCompatible_iff]
      intro q a
      rw [isSuffixCompatibleTrans_iff]
      fin_cases q
      · exact Or.inl (by simp [S_big])
      · by_cases ha0 : a = 0
        · subst ha0
          right; right; intro p hp σ hσ
          obtain ⟨rfl, rfl⟩ := (hbig_q1 p hp σ).1 (mem_simpleWords.1 hσ)
          refine ⟨[0], mem_simpleWords.2 (isSimpleWord_singleton dfaMStarStar S_big 0 0),
            ⟨mem_simpleWordsFrom.2 ⟨1, isSimpleWord_singleton dfaMStarStar S_big 0 0⟩,
              ⟨[0], rfl⟩, ?_⟩⟩
          intro γ hγ hγs
          obtain ⟨qγ, hqγ⟩ := mem_simpleWordsFrom.1 hγ
          have hlen := hγs.length_le
          rcases γ with _ | ⟨c₁, _ | ⟨c₂, cs⟩⟩
          · exact False.elim (hqγ.ne_nil rfl)
          · simp
          · rcases cs with _ | ⟨c₃, cs'⟩
            · have heq : [c₁, c₂] = [0, 0] :=
                eq_of_isSuffix_of_length_eq hγs (List.suffix_refl _) rfl
              rw [heq] at hqγ
              have hcyc := hqγ.no_cycle 1 2 (by omega) (by simp) (by simp [dfaMStarStar])
              omega
            · simp at hlen
        · by_cases ha1 : a = 1
          · subst ha1
            right; right; intro p hp σ hσ
            obtain ⟨rfl, rfl⟩ := (hbig_q1 p hp σ).1 (mem_simpleWords.1 hσ)
            have h01 := (hbig_q2 0 (by simp [S_big]) [0, 1]).2 ⟨rfl, rfl⟩
            exact ⟨[0, 1], mem_simpleWords.2 h01,
              ⟨mem_simpleWordsFrom.2 ⟨2, h01⟩, List.suffix_refl _, fun _ _ hl => hl.length_le⟩⟩
          · right; left; simp [dfaMStarStar, ha0, ha1, S_big]
      · right; left; by_cases ha0 : a = 0 <;> simp [dfaMStarStar, ha0, S_big]
      · exact Or.inl (by simp [S_big])
      · right; left; by_cases ha0 : a = 0 <;> by_cases ha1 : a = 1 <;>
          simp [dfaMStarStar, ha0, ha1, S_big]
      · exact Or.inl (by simp [S_big])
    · rw [isWellFormedSet_iff]
      intro p hp q hq q' hq' w₁ hw₁ w₂ hw₂ hsuf
      have hw₁' := mem_simpleWords.1 hw₁
      have hw₂' := mem_simpleWords.1 hw₂
      have hq'cases : q' = 1 ∨ q' = 2 ∨ q' = 4 := by
        fin_cases q' <;> simp [S_big] at hq' ⊢
      rcases hq'cases with rfl | rfl | rfl
      · obtain ⟨rfl, rfl⟩ := (hbig_q1 p hp w₂).1 hw₂'
        have hw1eq : w₁ = [0] := by
          have hlen := hsuf.length_le
          rcases w₁ with _ | ⟨x, _ | ⟨y, ys⟩⟩
          · exact False.elim (hw₁'.ne_nil rfl)
          · exact eq_of_isSuffix_of_length_eq hsuf (List.suffix_refl _) rfl
          · simp at hlen
        rw [hw1eq] at hw₁'; have h1eq : q = 1 := hw₁'.eval_eq.symm
        rw [h1eq] at hq; simp [S_big] at hq
      · obtain ⟨rfl, rfl⟩ := (hbig_q2 p hp w₂).1 hw₂'
        have hlen := hsuf.length_le
        rcases w₁ with _ | ⟨x, _ | ⟨y, ys⟩⟩
        · exact False.elim (hw₁'.ne_nil rfl)
        · have hx : [x] = [1] := eq_of_isSuffix_of_length_eq hsuf ⟨[0], rfl⟩ rfl
          rw [hx] at hw₁'; have h4 : q = 4 := hw₁'.eval_eq.symm; rw [h4] at hq; simp [S_big] at hq
        · rcases ys with _ | ⟨z, zs⟩
          · have hxy : [x, y] = [0, 1] :=
              eq_of_isSuffix_of_length_eq hsuf (List.suffix_refl _) rfl
            rw [hxy] at hw₁'; have h2 : q = 2 := hw₁'.eval_eq.symm
            rw [h2] at hq; simp [S_big] at hq
          · simp at hlen
      · rcases (hbig_p' p hp w₂).1 hw₂' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hw1eq : w₁ = [1] := by
            have hlen := hsuf.length_le
            rcases w₁ with _ | ⟨x, _ | ⟨y, ys⟩⟩
            · exact False.elim (hw₁'.ne_nil rfl)
            · exact eq_of_isSuffix_of_length_eq hsuf (List.suffix_refl _) rfl
            · simp at hlen
          rw [hw1eq] at hw₁'; have h4 : q = 4 := hw₁'.eval_eq.symm
          rw [h4] at hq; simp [S_big] at hq
        · have hw1eq : w₁ = [0] := by
            have hlen := hsuf.length_le
            rcases w₁ with _ | ⟨x, _ | ⟨y, ys⟩⟩
            · exact False.elim (hw₁'.ne_nil rfl)
            · exact eq_of_isSuffix_of_length_eq hsuf (List.suffix_refl _) rfl
            · simp at hlen
          rw [hw1eq] at hw₁'; have h4 : q = 4 := hw₁'.eval_eq.symm
          rw [h4] at hq; simp [S_big] at hq
  refine ⟨S_big, inferInstance, hst_big, ?_⟩
  -- Step 3: Upper bound `(derivedDSA dfaMStarStar S_big hst_big).totalSize ≤ 66`.
  have hbig_le : (derivedDSA dfaMStarStar S_big hst_big).totalSize ≤ 66 := by
    let p0 : S_big := ⟨0, by simp [S_big]⟩
    let p3 : S_big := ⟨3, by simp [S_big]⟩
    let p5 : S_big := ⟨5, by simp [S_big]⟩
    let A_ind := inducedDSA dfaMStarStar S_big hst_big.start_mem hst_big.accept_sub
    let A_der := A_ind.removeAllUselessTransitions
    let F5 : Finset (Fin 12) := Finset.univ.filter fun c : Fin 12 => c ≠ 0 ∧ c ≠ 1
    let K0 : Finset (Transition (Fin 12) S_big) :=
      { ⟨p0, [0, 1, 0], p3⟩, ⟨p0, [0, 1, 1], p0⟩, ⟨p0, [1, 0], p5⟩, ⟨p0, [1, 1], p3⟩ }
    let K5 : Finset (Transition (Fin 12) S_big) :=
      insert ⟨p5, [0, 0], p5⟩
        (insert ⟨p5, [1], p3⟩ (F5.image fun c => ⟨p5, [c], p0⟩))
    let K3 : Finset (Transition (Fin 12) S_big) :=
      (Finset.univ : Finset (Fin 12)).image fun c => ⟨p3, [c], p3⟩
    let K : Finset (Transition (Fin 12) S_big) := K0 ∪ K5 ∪ K3
    have hsubK : A_der.transitions ⊆ K := by
      intro t ht
      have ht_ind : t ∈ A_ind.transitions :=
        DSA.removeAllUselessTransitions_transitions_subset A_ind ht
      have hno_u := DSA.removeAllUselessTransitions_hasNoUselessTransitions A_ind
      have hsimp := (mem_inducedDSA_transitions _ _ _ _).1 ht_ind
      have hnot_big : ¬ A_ind.IsUselessBiggerSuffixTrans t :=
        (DSA.mem_removeAllUselessBiggerSuffix_transitions.1
          (DSA.removeAllUselessTransitions_transitions_subset_biggerSuffix A_ind ht)).2
      obtain ⟨w', a, hwa⟩ : ∃ w' a, t.label = w' ++ [a] :=
        ⟨t.label.dropLast, t.label.getLast hsimp.ne_nil,
          (List.dropLast_append_getLast hsimp.ne_nil).symm⟩
      rcases t.src.2 with h0 | h3 | h5
      · have hsrc_eq : t.src = p0 := Subtype.ext h0
        by_cases hw' : w' = []
        · subst hw'; rw [List.nil_append] at hwa
          have heval : dfaMStarStar.step 0 a = t.dst.1 := by
            have := hsimp.eval_eq; rwa [h0, hwa, DFA.evalFrom_singleton] at this
          by_cases ha0 : a = 0
          · subst ha0
            have := t.dst.2; rw [← heval] at this; simp [dfaMStarStar, S_big] at this
          · by_cases ha1 : a = 1
            · subst ha1
              have := t.dst.2; rw [← heval] at this; simp [dfaMStarStar, S_big] at this
            · exfalso
              have hdst0 : t.dst = p0 := Subtype.ext (by
                rw [← heval]; simp [p0, dfaMStarStar, ha0, ha1])
              refine (DSA.hasNoUselessTransitions_iff.1 hno_u).2 t
                (DSA.isUselessSelfLoop_iff.2 ⟨ht, hsrc_eq.trans hdst0.symm, ?_, ?_⟩)
              · rw [hsrc_eq, DSA.removeAllUselessTransitions_accept, mem_inducedDSA_accept]
                simp [p0, dfaMStarStar]
              · intro v hv hvne s hsne hst hsv
                have hseq : s = [a] := by
                  rw [hwa] at hst
                  have hlen := hst.length_le
                  rcases s with _ | ⟨x, _ | ⟨y, ys⟩⟩
                  · exact False.elim (hsne rfl)
                  · exact eq_of_isSuffix_of_length_eq hst (List.suffix_refl _) rfl
                  · simp at hlen
                subst hseq
                obtain ⟨r, hr⟩ := DSA.mem_out.1 hv
                have hr_simp := (mem_inducedDSA_transitions _ _ _ _).1
                  (DSA.removeAllUselessTransitions_transitions_subset A_ind hr)
                obtain ⟨suf, hsuf⟩ := hsv
                cases suf with
                | nil => rw [List.append_nil] at hsuf; exact hvne (hsuf.symm.trans hwa.symm)
                | cons b bs =>
                  have h1 : 1 < v.length := by rw [← hsuf]; simp
                  have htake1 : v.take 1 = [a] := by rw [← hsuf]; simp
                  exact hr_simp.inter_not_mem 1 (by omega) h1 (by
                    rw [h0, htake1]; simp [dfaMStarStar, ha0, ha1, S_big])
        · have hpos : 0 < w'.length := List.length_pos_iff.2 hw'
          have hlt : w'.length < t.label.length := by rw [hwa]; simp
          have htake : t.label.take w'.length = w' := by rw [hwa]; simp
          have hq'notS : dfaMStarStar.evalFrom 0 w' ∉ S_big := by
            rw [← h0, ← htake]; exact hsimp.inter_not_mem w'.length hpos hlt
          have hsimp' : IsSimpleWord dfaMStarStar S_big 0 (dfaMStarStar.evalFrom 0 w') w' := by
            rw [← h0]; exact htake ▸ hsimp.take hpos hlt
          have heval : dfaMStarStar.step (dfaMStarStar.evalFrom 0 w') a = t.dst.1 := by
            have := hsimp.eval_eq; rwa [h0, hwa, DFA.evalFrom_append_singleton] at this
          have hq'cases : dfaMStarStar.evalFrom 0 w' = 1 ∨
              dfaMStarStar.evalFrom 0 w' = 2 ∨ dfaMStarStar.evalFrom 0 w' = 4 := by
            generalize dfaMStarStar.evalFrom 0 w' = q' at hq'notS
            fin_cases q' <;> simp [S_big] at hq'notS ⊢
          rcases hq'cases with hq1 | hq2 | hq4
          · rw [hq1] at hsimp' heval
            obtain ⟨_, rfl⟩ := (hbig_q1 0 (by simp [S_big]) w').1 hsimp'
            by_cases ha0 : a = 0
            · subst ha0
              have := t.dst.2; rw [← heval] at this; simp [dfaMStarStar, S_big] at this
            · by_cases ha1 : a = 1
              · subst ha1
                have := t.dst.2; rw [← heval] at this; simp [dfaMStarStar, S_big] at this
              · exfalso
                have hdst0 : t.dst = p0 := Subtype.ext (by
                  rw [← heval]; simp [p0, dfaMStarStar, ha0, ha1])
                have ha_simp : IsSimpleWord dfaMStarStar S_big 0 0 [a] := by
                  simpa [dfaMStarStar, ha0, ha1] using isSimpleWord_singleton dfaMStarStar S_big 0 a
                refine hnot_big (DSA.isUselessBiggerSuffixTrans_iff.2 ⟨ht_ind, ⟨p0, [a], p0⟩,
                  (mem_inducedDSA_transitions _ _ _ _).2 ha_simp, hsrc_eq.symm, hdst0.symm,
                  by rw [hwa]; intro h; have := congrArg List.length h; simp at this,
                  by rw [hwa]; exact ⟨[0], rfl⟩, ?_⟩)
                intro s hs hssrc h1 h2
                rw [hwa] at h2
                have hlen2 := h2.length_le
                rcases hs_lbl : s.label with _ | ⟨x, _ | ⟨y, ys⟩⟩
                · exact False.elim (A_ind.nonempty_label s hs hs_lbl)
                · have hx : [x] = [a] :=
                    eq_of_isSuffix_of_length_eq (hs_lbl ▸ h2) ⟨[0], rfl⟩ rfl
                  exact (A_ind.deterministic s hs ⟨p0, [a], p0⟩
                    ((mem_inducedDSA_transitions _ _ _ _).2 ha_simp) (hssrc.trans hsrc_eq)
                    (hs_lbl.trans hx)).trans hdst0.symm
                · rcases ys with _ | ⟨z, zs⟩
                  · have hxy : [x, y] = [0, a] :=
                      eq_of_isSuffix_of_length_eq (hs_lbl ▸ h2) (List.suffix_refl _) rfl
                    exact A_ind.deterministic s hs t ht_ind hssrc
                      (hs_lbl.trans (hxy.trans hwa.symm))
                  · rw [hs_lbl] at hlen2; simp at hlen2
          · rw [hq2] at hsimp' heval
            obtain ⟨_, rfl⟩ := (hbig_q2 0 (by simp [S_big]) w').1 hsimp'
            by_cases ha0 : a = 0
            · subst ha0
              have hdst3 : t.dst = p3 := Subtype.ext (by rw [← heval]; rfl)
              have hteq : t = ⟨p0, [0, 1, 0], p3⟩ := Transition.ext hsrc_eq hwa hdst3
              rw [hteq]; simp [K, K0]
            · by_cases ha1 : a = 1
              · subst ha1
                have hdst0 : t.dst = p0 := Subtype.ext (by rw [← heval]; rfl)
                have hteq : t = ⟨p0, [0, 1, 1], p0⟩ := Transition.ext hsrc_eq hwa hdst0
                rw [hteq]; simp [K, K0]
              · exfalso
                have hdst0 : t.dst = p0 := Subtype.ext (by
                  rw [← heval]; simp [p0, dfaMStarStar, ha0])
                have ha_simp : IsSimpleWord dfaMStarStar S_big 0 0 [a] := by
                  simpa [dfaMStarStar, ha0, ha1] using isSimpleWord_singleton dfaMStarStar S_big 0 a
                refine hnot_big (DSA.isUselessBiggerSuffixTrans_iff.2 ⟨ht_ind, ⟨p0, [a], p0⟩,
                  (mem_inducedDSA_transitions _ _ _ _).2 ha_simp, hsrc_eq.symm, hdst0.symm,
                  by rw [hwa]; intro h; have := congrArg List.length h; simp at this,
                  by rw [hwa]; exact ⟨[0, 1], rfl⟩, ?_⟩)
                intro s hs hssrc h1 h2
                rw [hwa] at h2
                have hs_simp := (mem_inducedDSA_transitions _ _ _ _).1 hs
                rw [hssrc, hsrc_eq] at hs_simp
                have hlen2 := h2.length_le
                rcases hs_lbl : s.label with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, xs⟩⟩⟩
                · exact False.elim (A_ind.nonempty_label s hs hs_lbl)
                · have hx : [x₁] = [a] :=
                    eq_of_isSuffix_of_length_eq (hs_lbl ▸ h2) ⟨[0, 1], rfl⟩ rfl
                  exact (A_ind.deterministic s hs ⟨p0, [a], p0⟩
                    ((mem_inducedDSA_transitions _ _ _ _).2 ha_simp) (hssrc.trans hsrc_eq)
                    (hs_lbl.trans hx)).trans hdst0.symm
                · have hxy : [x₁, x₂] = [1, a] :=
                    eq_of_isSuffix_of_length_eq (hs_lbl ▸ h2) ⟨[0], rfl⟩ rfl
                  have hev := hs_simp.eval_eq; rw [hs_lbl, hxy] at hev
                  have hdst0' : s.dst = p0 := Subtype.ext (by
                    rw [← hev]; simp [p0, dfaMStarStar, ha0, ha1])
                  exact hdst0'.trans hdst0.symm
                · rcases xs with _ | ⟨x₄, xs'⟩
                  · have hxyz : [x₁, x₂, x₃] = [0, 1, a] :=
                      eq_of_isSuffix_of_length_eq (hs_lbl ▸ h2) (List.suffix_refl _) rfl
                    exact A_ind.deterministic s hs t ht_ind hssrc
                      (hs_lbl.trans (hxyz.trans hwa.symm))
                  · rw [hs_lbl] at hlen2; simp at hlen2
          · rw [hq4] at hsimp' heval
            rcases (hbig_p' 0 (by simp [S_big]) w').1 hsimp' with ⟨_, rfl⟩ | ⟨h05, _⟩
            · by_cases ha0 : a = 0
              · subst ha0
                have hdst5 : t.dst = p5 := Subtype.ext (by rw [← heval]; rfl)
                have hteq : t = ⟨p0, [1, 0], p5⟩ := Transition.ext hsrc_eq hwa hdst5
                rw [hteq]; simp [K, K0]
              · by_cases ha1 : a = 1
                · subst ha1
                  have hdst3 : t.dst = p3 := Subtype.ext (by rw [← heval]; rfl)
                  have hteq : t = ⟨p0, [1, 1], p3⟩ := Transition.ext hsrc_eq hwa hdst3
                  rw [hteq]; simp [K, K0]
                · exfalso
                  have hdst0 : t.dst = p0 := Subtype.ext (by
                    rw [← heval]; simp [p0, dfaMStarStar, ha0, ha1])
                  have ha_simp : IsSimpleWord dfaMStarStar S_big 0 0 [a] := by
                    simpa [dfaMStarStar, ha0, ha1] using
                      isSimpleWord_singleton dfaMStarStar S_big 0 a
                  refine hnot_big (DSA.isUselessBiggerSuffixTrans_iff.2 ⟨ht_ind, ⟨p0, [a], p0⟩,
                    (mem_inducedDSA_transitions _ _ _ _).2 ha_simp, hsrc_eq.symm, hdst0.symm,
                    by rw [hwa]; intro h; have := congrArg List.length h; simp at this,
                    by rw [hwa]; exact ⟨[1], rfl⟩, ?_⟩)
                  intro s hs hssrc h1 h2
                  rw [hwa] at h2
                  have hlen2 := h2.length_le
                  rcases hs_lbl : s.label with _ | ⟨x, _ | ⟨y, ys⟩⟩
                  · exact False.elim (A_ind.nonempty_label s hs hs_lbl)
                  · have hx : [x] = [a] :=
                      eq_of_isSuffix_of_length_eq (hs_lbl ▸ h2) ⟨[1], rfl⟩ rfl
                    exact (A_ind.deterministic s hs ⟨p0, [a], p0⟩
                      ((mem_inducedDSA_transitions _ _ _ _).2 ha_simp) (hssrc.trans hsrc_eq)
                      (hs_lbl.trans hx)).trans hdst0.symm
                  · rcases ys with _ | ⟨z, zs⟩
                    · have hxy : [x, y] = [1, a] :=
                        eq_of_isSuffix_of_length_eq (hs_lbl ▸ h2) (List.suffix_refl _) rfl
                      exact A_ind.deterministic s hs t ht_ind hssrc
                        (hs_lbl.trans (hxy.trans hwa.symm))
                    · rw [hs_lbl] at hlen2; simp at hlen2
            · cases h05
      · have hsrc_eq : t.src = p3 := Subtype.ext h3
        by_cases hw' : w' = []
        · subst hw'; rw [List.nil_append] at hwa
          have hdst3 : t.dst = p3 := Subtype.ext (by
            have := hsimp.eval_eq; rw [h3, hwa, DFA.evalFrom_singleton] at this
            exact this.symm)
          have hteq : t = ⟨p3, [a], p3⟩ := Transition.ext hsrc_eq hwa hdst3
          rw [hteq]; simp [K, K3]
        · exfalso
          have h1 : 1 < t.label.length := by
            have := List.length_pos_iff.2 hw'; rw [hwa]; simp; omega
          obtain ⟨b, bs, hbs⟩ := List.exists_cons_of_ne_nil hsimp.ne_nil
          exact hsimp.inter_not_mem 1 (by omega) h1 (by
            rw [h3, hbs]; simp [dfaMStarStar, S_big])
      · have hsrc_eq : t.src = p5 := Subtype.ext h5
        by_cases hw' : w' = []
        · subst hw'; rw [List.nil_append] at hwa
          have heval : dfaMStarStar.step 5 a = t.dst.1 := by
            have := hsimp.eval_eq; rwa [h5, hwa, DFA.evalFrom_singleton] at this
          by_cases ha0 : a = 0
          · subst ha0
            have := t.dst.2; rw [← heval] at this; simp [dfaMStarStar, S_big] at this
          · by_cases ha1 : a = 1
            · subst ha1
              have hdst3 : t.dst = p3 := Subtype.ext (by rw [← heval]; rfl)
              have hteq : t = ⟨p5, [1], p3⟩ := Transition.ext hsrc_eq hwa hdst3
              rw [hteq]; simp [K, K5]
            · have hdst0 : t.dst = p0 := Subtype.ext (by
                rw [← heval]; simp [p0, dfaMStarStar, ha0, ha1])
              have hteq : t = ⟨p5, [a], p0⟩ := Transition.ext hsrc_eq hwa hdst0
              rw [hteq]
              refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha0, ha1⟩, rfl⟩))
        · have hpos : 0 < w'.length := List.length_pos_iff.2 hw'
          have hlt : w'.length < t.label.length := by rw [hwa]; simp
          have htake : t.label.take w'.length = w' := by rw [hwa]; simp
          have hq'notS : dfaMStarStar.evalFrom 5 w' ∉ S_big := by
            rw [← h5, ← htake]; exact hsimp.inter_not_mem w'.length hpos hlt
          have hsimp' : IsSimpleWord dfaMStarStar S_big 5 (dfaMStarStar.evalFrom 5 w') w' := by
            rw [← h5]; exact htake ▸ hsimp.take hpos hlt
          have heval : dfaMStarStar.step (dfaMStarStar.evalFrom 5 w') a = t.dst.1 := by
            have := hsimp.eval_eq; rwa [h5, hwa, DFA.evalFrom_append_singleton] at this
          have hq'cases : dfaMStarStar.evalFrom 5 w' = 1 ∨
              dfaMStarStar.evalFrom 5 w' = 2 ∨ dfaMStarStar.evalFrom 5 w' = 4 := by
            generalize dfaMStarStar.evalFrom 5 w' = q' at hq'notS
            fin_cases q' <;> simp [S_big] at hq'notS ⊢
          rcases hq'cases with hq1 | hq2 | hq4
          · rw [hq1] at hsimp'; have := (hbig_q1 5 (by simp [S_big]) w').1 hsimp'; cases this.1
          · rw [hq2] at hsimp'; have := (hbig_q2 5 (by simp [S_big]) w').1 hsimp'; cases this.1
          · rw [hq4] at hsimp' heval
            rcases (hbig_p' 5 (by simp [S_big]) w').1 hsimp' with ⟨h50, _⟩ | ⟨_, rfl⟩
            · cases h50
            · by_cases ha0 : a = 0
              · subst ha0
                have hdst5 : t.dst = p5 := Subtype.ext (by rw [← heval]; rfl)
                have hteq : t = ⟨p5, [0, 0], p5⟩ := Transition.ext hsrc_eq hwa hdst5
                rw [hteq]; simp [K, K5]
              · by_cases ha1 : a = 1
                · exfalso; subst ha1
                  have hdst3 : t.dst = p3 := Subtype.ext (by rw [← heval]; rfl)
                  have h1_simp : IsSimpleWord dfaMStarStar S_big 5 3 [1] :=
                    isSimpleWord_singleton dfaMStarStar S_big 5 1
                  refine hnot_big (DSA.isUselessBiggerSuffixTrans_iff.2 ⟨ht_ind, ⟨p5, [1], p3⟩,
                    (mem_inducedDSA_transitions _ _ _ _).2 h1_simp, hsrc_eq.symm, hdst3.symm,
                    by rw [hwa]; intro h; have := congrArg List.length h; simp at this,
                    by rw [hwa]; exact ⟨[0], rfl⟩, ?_⟩)
                  intro s hs hssrc h1 h2
                  rw [hwa] at h2
                  have hlen2 := h2.length_le
                  rcases hs_lbl : s.label with _ | ⟨x, _ | ⟨y, ys⟩⟩
                  · exact False.elim (A_ind.nonempty_label s hs hs_lbl)
                  · have hx : [x] = [1] :=
                      eq_of_isSuffix_of_length_eq (hs_lbl ▸ h2) ⟨[0], rfl⟩ rfl
                    exact (A_ind.deterministic s hs ⟨p5, [1], p3⟩
                      ((mem_inducedDSA_transitions _ _ _ _).2 h1_simp) (hssrc.trans hsrc_eq)
                      (hs_lbl.trans hx)).trans hdst3.symm
                  · rcases ys with _ | ⟨z, zs⟩
                    · have hxy : [x, y] = [0, 1] :=
                        eq_of_isSuffix_of_length_eq (hs_lbl ▸ h2) (List.suffix_refl _) rfl
                      exact A_ind.deterministic s hs t ht_ind hssrc
                        (hs_lbl.trans (hxy.trans hwa.symm))
                    · rw [hs_lbl] at hlen2; simp at hlen2
                · exfalso
                  have hdst0 : t.dst = p0 := Subtype.ext (by
                    rw [← heval]; simp [p0, dfaMStarStar, ha0, ha1])
                  have ha_simp : IsSimpleWord dfaMStarStar S_big 5 0 [a] := by
                    simpa [dfaMStarStar, ha0, ha1] using
                      isSimpleWord_singleton dfaMStarStar S_big 5 a
                  refine hnot_big (DSA.isUselessBiggerSuffixTrans_iff.2 ⟨ht_ind, ⟨p5, [a], p0⟩,
                    (mem_inducedDSA_transitions _ _ _ _).2 ha_simp, hsrc_eq.symm, hdst0.symm,
                    by rw [hwa]; intro h; have := congrArg List.length h; simp at this,
                    by rw [hwa]; exact ⟨[0], rfl⟩, ?_⟩)
                  intro s hs hssrc h1 h2
                  rw [hwa] at h2
                  have hlen2 := h2.length_le
                  rcases hs_lbl : s.label with _ | ⟨x, _ | ⟨y, ys⟩⟩
                  · exact False.elim (A_ind.nonempty_label s hs hs_lbl)
                  · have hx : [x] = [a] :=
                      eq_of_isSuffix_of_length_eq (hs_lbl ▸ h2) ⟨[0], rfl⟩ rfl
                    exact (A_ind.deterministic s hs ⟨p5, [a], p0⟩
                      ((mem_inducedDSA_transitions _ _ _ _).2 ha_simp) (hssrc.trans hsrc_eq)
                      (hs_lbl.trans hx)).trans hdst0.symm
                  · rcases ys with _ | ⟨z, zs⟩
                    · have hxy : [x, y] = [0, a] :=
                        eq_of_isSuffix_of_length_eq (hs_lbl ▸ h2) (List.suffix_refl _) rfl
                      exact A_ind.deterministic s hs t ht_ind hssrc
                        (hs_lbl.trans (hxy.trans hwa.symm))
                    · rw [hs_lbl] at hlen2; simp at hlen2
    have hcardS : Fintype.card S_big = 3 := by
      have h : (Finset.univ.filter fun x : Fin 6 => x ∈ S_big) = {0, 3, 5} := by
        ext x; simp [S_big]
      rw [Fintype.card_subtype, h]; decide
    have hK0 : K0.card ≤ 4 ∧ ∑ t ∈ K0, t.label.length ≤ 10 := by
      constructor
      · calc K0.card
            ≤ ({⟨p0, [0, 1, 1], p0⟩, ⟨p0, [1, 0], p5⟩, ⟨p0, [1, 1], p3⟩} :
                Finset (Transition (Fin 12) S_big)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({⟨p0, [1, 0], p5⟩, ⟨p0, [1, 1], p3⟩} :
                Finset (Transition (Fin 12) S_big)).card + 1 + 1 :=
                Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ ≤ ({⟨p0, [1, 1], p3⟩} : Finset (Transition (Fin 12) S_big)).card + 1 + 1 + 1 :=
                Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
          _ = 4 := by simp
      · let f := fun t : Transition (Fin 12) S_big => t.label.length
        calc ∑ t ∈ K0, f t
            ≤ 3 + ∑ t ∈ ({⟨p0, [0, 1, 1], p0⟩, ⟨p0, [1, 0], p5⟩, ⟨p0, [1, 1], p3⟩} :
                Finset (Transition (Fin 12) S_big)), f t := finset_sum_insert_le f _ _
          _ ≤ 3 + (3 + ∑ t ∈ ({⟨p0, [1, 0], p5⟩, ⟨p0, [1, 1], p3⟩} :
                Finset (Transition (Fin 12) S_big)), f t) :=
                Nat.add_le_add_left (finset_sum_insert_le f _ _) _
          _ ≤ 3 + (3 + (2 + ∑ t ∈ ({⟨p0, [1, 1], p3⟩} :
                Finset (Transition (Fin 12) S_big)), f t)) :=
                Nat.add_le_add_left (Nat.add_le_add_left (finset_sum_insert_le f _ _) _) _
          _ = 10 := by simp [f]
    have hK5 : K5.card ≤ 12 ∧ ∑ t ∈ K5, t.label.length ≤ 13 := by
      have hF5card : F5.card = 10 := by decide
      let I5 := F5.image fun c => (⟨p5, [c], p0⟩ : Transition (Fin 12) S_big)
      have hI5card : I5.card ≤ 10 := le_trans Finset.card_image_le (by rw [hF5card])
      have hI5sum : ∑ t ∈ I5, t.label.length ≤ 10 := by
        calc ∑ t ∈ I5, t.label.length = ∑ _t ∈ I5, 1 := by
              refine Finset.sum_congr rfl fun t ht => ?_
              obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 ht; rfl
          _ ≤ 10 := by simpa using hI5card
      constructor
      · calc K5.card
            ≤ (insert ⟨p5, [1], p3⟩ I5).card + 1 := Finset.card_insert_le _ _
          _ ≤ I5.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ ≤ 12 := by omega
      · let f := fun t : Transition (Fin 12) S_big => t.label.length
        calc ∑ t ∈ K5, f t
            ≤ 2 + ∑ t ∈ insert ⟨p5, [1], p3⟩ I5, f t := finset_sum_insert_le f _ _
          _ ≤ 2 + (1 + ∑ t ∈ I5, f t) := Nat.add_le_add_left (finset_sum_insert_le f _ _) _
          _ ≤ 13 := by dsimp only [f] at hI5sum ⊢; omega
    have hK3 : K3.card ≤ 12 ∧ ∑ t ∈ K3, t.label.length ≤ 12 := by
      have hc : K3.card ≤ 12 := le_trans Finset.card_image_le (by simp)
      refine ⟨hc, ?_⟩
      calc ∑ t ∈ K3, t.label.length = ∑ _t ∈ K3, 1 := by
            refine Finset.sum_congr rfl fun t ht => ?_
            obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 ht; rfl
        _ ≤ 12 := by simpa using hc
    have hKcard : K.card ≤ 28 := by
      calc K.card ≤ (K0 ∪ K5).card + K3.card := Finset.card_union_le _ _
        _ ≤ K0.card + K5.card + K3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 28 := by omega
    have hKsum : ∑ t ∈ K, t.label.length ≤ 35 := by
      let f := fun t : Transition (Fin 12) S_big => t.label.length
      calc ∑ t ∈ K, f t
          ≤ ∑ t ∈ K0 ∪ K5, f t + ∑ t ∈ K3, f t := finset_sum_union_le f _ _
        _ ≤ ∑ t ∈ K0, f t + ∑ t ∈ K5, f t + ∑ t ∈ K3, f t :=
            Nat.add_le_add_right (finset_sum_union_le f _ _) _
        _ ≤ 35 := by dsimp only [f] at hK0 hK5 hK3 ⊢; omega
    have hcardT := Finset.card_le_card hsubK
    have hsumT := Finset.sum_le_sum_of_subset
      (f := fun t : Transition (Fin 12) S_big => t.label.length) hsubK
    rw [derivedDSA_eq]
    change A_der.totalSize ≤ 66
    rw [DSA.totalSize_eq]
    omega
  -- Step 4: Lower bound `70 ≤ (derivedDSA dfaMStar S_min hst_min).totalSize` for EVERY `S_min`.
  intro S_min _ hst_min
  have h0S : (0 : Fin 5) ∈ S_min := hst_min.start_mem
  have h3S : (3 : Fin 5) ∈ S_min := hst_min.accept_sub rfl
  have h4S : (4 : Fin 5) ∈ S_min := by
    by_contra h4not
    rcases (isSuffixCompatibleTrans_iff.1 ((allTransitionsSuffixCompatible_iff.1
        hst_min.suffix_compatible) 4 0)) with h1 | h2 | h3
    · exact h4not h1
    · exact h4not h2
    · obtain ⟨w, hwmem, hwlong⟩ := h3 0 h0S [1]
        (mem_simpleWords.2 (isSimpleWord_singleton dfaMStar S_min 0 1))
      have hw' := mem_simpleWords.1 hwmem
      have hlen := hwlong.isSuffix.length_le
      rcases w with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · exact hw'.ne_nil rfl
      · have hx : [x] = [0] := eq_of_isSuffix_of_length_eq hwlong.isSuffix ⟨[1], rfl⟩ rfl
        have := hw'.eval_eq; rw [hx] at this; simp [dfaMStar] at this
      · rcases ys with _ | ⟨z, zs⟩
        · have hxy : [x, y] = [1, 0] :=
            eq_of_isSuffix_of_length_eq hwlong.isSuffix (List.suffix_refl _) rfl
          rw [hxy] at hw'
          have hcyc := hw'.no_cycle 1 2 (by omega) (by simp) (by simp [dfaMStar])
          omega
        · simp at hlen
  have h12S : (1 : Fin 5) ∈ S_min ∨ (2 : Fin 5) ∈ S_min := by
    by_contra hnot
    push Not at hnot
    obtain ⟨h1not, h2not⟩ := hnot
    have h01 : IsSimpleWord dfaMStar S_min 0 2 [0, 1] := by
      refine ⟨by decide, by decide, ?_, ?_⟩
      · intro i hi hlt
        have hi1 : i = 1 := by simp at hlt; omega
        subst hi1; simpa [dfaMStar] using h1not
      · intro i j hij hj heq
        have hj' : j ≤ 2 := by simpa using hj
        have hi' : i < 2 := lt_of_lt_of_le hij hj'
        interval_cases i <;> interval_cases j <;> simp [dfaMStar] at heq
    exact (isWellFormedSet_iff.1 hst_min.well_formed) 0 h0S 4 h4S 2 h2not [1]
      (mem_simpleWords.2 (isSimpleWord_singleton dfaMStar S_min 0 1)) [0, 1]
      (mem_simpleWords.2 h01) ⟨[0], rfl⟩
  let A_min_ind := inducedDSA dfaMStar S_min hst_min.start_mem hst_min.accept_sub
  let A_min := A_min_ind.removeAllUselessTransitions
  let m0 : S_min := ⟨0, h0S⟩
  let m3 : S_min := ⟨3, h3S⟩
  let m4 : S_min := ⟨4, h4S⟩
  have hsurv : ∀ (p q : S_min) (a : Fin 12), dfaMStar.step p.1 a = q.1 →
      (p ≠ q ∨ p.1 = 3) → (⟨p, [a], q⟩ : Transition (Fin 12) S_min) ∈ A_min.transitions := by
    intro p q a hstep hne
    have ht_ind : (⟨p, [a], q⟩ : Transition (Fin 12) S_min) ∈ A_min_ind.transitions :=
      (mem_inducedDSA_transitions _ _ _ _).2
        (by rw [← hstep]; exact isSimpleWord_singleton dfaMStar S_min p.1 a)
    exact DSA.mem_removeAllUselessTransitions_of_length_one ht_ind rfl
      (by rcases hne with h | h
          · exact Or.inl h
          · exact Or.inr ((mem_inducedDSA_accept ..).2 (by simpa [dfaMStar] using h)))
  let E4 : Finset (Transition (Fin 12) S_min) :=
    insert ⟨m4, [1], m3⟩
      ((Finset.univ.filter fun c : Fin 12 => c ≠ 0 ∧ c ≠ 1).image fun c => ⟨m4, [c], m0⟩)
  let E3 : Finset (Transition (Fin 12) S_min) :=
    (Finset.univ : Finset (Fin 12)).image fun c => ⟨m3, [c], m3⟩
  have hE4sub : E4 ⊆ A_min.transitions := by
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht'
    · exact hsurv m4 m3 1 rfl (Or.inl (by intro h; have := congrArg Subtype.val h; cases this))
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ht'
      obtain ⟨_, hc0, hc1⟩ := Finset.mem_filter.1 hc
      exact hsurv m4 m0 c (by simp [m4, m0, dfaMStar, hc0, hc1])
        (Or.inl (by intro h; have := congrArg Subtype.val h; cases this))
  have hE3sub : E3 ⊆ A_min.transitions := by
    intro t ht
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 ht
    exact hsurv m3 m3 c rfl (Or.inr rfl)
  have hE4card : E4.card = 11 := by
    have hnot : (⟨m4, [1], m3⟩ : Transition (Fin 12) S_min) ∉
        (Finset.univ.filter fun c : Fin 12 => c ≠ 0 ∧ c ≠ 1).image fun c => ⟨m4, [c], m0⟩ := by
      intro hmem; obtain ⟨c, _, heq⟩ := Finset.mem_image.1 hmem
      have := congrArg Subtype.val (congrArg Transition.dst heq); cases this
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective]
    · decide
    · intro x y heq; exact List.singleton_injective (congrArg Transition.label heq)
  have hE3card : E3.card = 12 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y heq; exact List.singleton_injective (congrArg Transition.label heq)
  have hdisj43 : Disjoint E4 E3 := by
    rw [Finset.disjoint_left]
    intro t ht4 ht3
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 ht3
    rcases Finset.mem_insert.1 ht4 with h | h
    · have := congrArg Subtype.val (congrArg Transition.src h); cases this
    · obtain ⟨d, _, hd⟩ := Finset.mem_image.1 h
      have := congrArg Subtype.val (congrArg Transition.src hd); cases this
  have hmin_ge : 70 ≤ A_min.totalSize := by
    rcases h12S with h1S | h2S
    · let m1 : S_min := ⟨1, h1S⟩
      let E1 : Finset (Transition (Fin 12) S_min) :=
        insert ⟨m0, [0], m1⟩ (insert ⟨m0, [1], m4⟩
          ((Finset.univ.filter fun c : Fin 12 => c ≠ 0 ∧ c ≠ 1).image fun c => ⟨m1, [c], m0⟩))
      have hE1sub : E1 ⊆ A_min.transitions := by
        intro t ht
        rcases Finset.mem_insert.1 ht with rfl | ht'
        · exact hsurv m0 m1 0 rfl (Or.inl (by intro h; have := congrArg Subtype.val h; cases this))
        · rcases Finset.mem_insert.1 ht' with rfl | ht''
          · exact hsurv m0 m4 1 rfl
              (Or.inl (by intro h; have := congrArg Subtype.val h; cases this))
          · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ht''
            obtain ⟨_, hc0, hc1⟩ := Finset.mem_filter.1 hc
            exact hsurv m1 m0 c (by simp [m1, m0, dfaMStar, hc0, hc1])
              (Or.inl (by intro h; have := congrArg Subtype.val h; cases this))
      have hE1card : E1.card = 12 := by
        have hnot2 : (⟨m0, [1], m4⟩ : Transition (Fin 12) S_min) ∉
            (Finset.univ.filter fun c : Fin 12 => c ≠ 0 ∧ c ≠ 1).image fun c => ⟨m1, [c], m0⟩ := by
          intro hmem; obtain ⟨c, _, heq⟩ := Finset.mem_image.1 hmem
          have := congrArg Subtype.val (congrArg Transition.src heq); cases this
        have hnot1 : (⟨m0, [0], m1⟩ : Transition (Fin 12) S_min) ∉
            insert ⟨m0, [1], m4⟩
              ((Finset.univ.filter fun c : Fin 12 => c ≠ 0 ∧ c ≠ 1).image fun c =>
                ⟨m1, [c], m0⟩) := by
          intro hmem
          rcases Finset.mem_insert.1 hmem with h | h
          · have := congrArg Subtype.val (congrArg Transition.dst h); cases this
          · obtain ⟨c, _, heq⟩ := Finset.mem_image.1 h
            have := congrArg Subtype.val (congrArg Transition.src heq); cases this
        rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
          Finset.card_image_of_injective]
        · decide
        · intro x y heq; exact List.singleton_injective (congrArg Transition.label heq)
      have hdisj1 : Disjoint E1 (E4 ∪ E3) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht43
        have hsrc1 : t.src.1 = 0 ∨ t.src.1 = 1 := by
          rcases Finset.mem_insert.1 ht1 with rfl | ht'
          · exact Or.inl rfl
          · rcases Finset.mem_insert.1 ht' with rfl | ht''
            · exact Or.inl rfl
            · obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 ht''; exact Or.inr rfl
        have hsrc43 : t.src.1 = 4 ∨ t.src.1 = 3 := by
          rcases Finset.mem_union.1 ht43 with ht4 | ht3
          · rcases Finset.mem_insert.1 ht4 with rfl | ht'
            · exact Or.inl rfl
            · obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 ht'; exact Or.inl rfl
          · obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 ht3; exact Or.inr rfl
        rcases hsrc1 with h | h <;> rcases hsrc43 with h' | h' <;> rw [h] at h' <;> cases h'
      have hcardE : (E1 ∪ (E4 ∪ E3)).card = 35 := by
        rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj43,
          hE1card, hE4card, hE3card]
      have hEsub : E1 ∪ (E4 ∪ E3) ⊆ A_min.transitions :=
        Finset.union_subset hE1sub (Finset.union_subset hE4sub hE3sub)
      have hcardT : 35 ≤ A_min.transitions.card := hcardE ▸ Finset.card_le_card hEsub
      have hsumT : 35 ≤ ∑ t ∈ A_min.transitions, t.label.length := by
        calc 35 = ∑ _t ∈ E1 ∪ (E4 ∪ E3), 1 := by simp [hcardE]
          _ ≤ ∑ t ∈ E1 ∪ (E4 ∪ E3), t.label.length :=
              Finset.sum_le_sum fun t ht =>
                List.length_pos_iff.2 (A_min.nonempty_label t (hEsub ht))
          _ ≤ ∑ t ∈ A_min.transitions, t.label.length := Finset.sum_le_sum_of_subset hEsub
      rw [DSA.totalSize_eq]; omega
    · let m2 : S_min := ⟨2, h2S⟩
      let E2 : Finset (Transition (Fin 12) S_min) :=
        insert ⟨m2, [0], m3⟩
          ((Finset.univ.filter fun c : Fin 12 => c ≠ 0).image fun c => ⟨m2, [c], m0⟩)
      have hE2sub : E2 ⊆ A_min.transitions := by
        intro t ht
        rcases Finset.mem_insert.1 ht with rfl | ht'
        · exact hsurv m2 m3 0 rfl (Or.inl (by intro h; have := congrArg Subtype.val h; cases this))
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ht'
          obtain ⟨_, hc0⟩ := Finset.mem_filter.1 hc
          exact hsurv m2 m0 c (by simp [m2, m0, dfaMStar, hc0])
            (Or.inl (by intro h; have := congrArg Subtype.val h; cases this))
      have hE2card : E2.card = 12 := by
        have hnot : (⟨m2, [0], m3⟩ : Transition (Fin 12) S_min) ∉
            (Finset.univ.filter fun c : Fin 12 => c ≠ 0).image fun c => ⟨m2, [c], m0⟩ := by
          intro hmem; obtain ⟨c, _, heq⟩ := Finset.mem_image.1 hmem
          have := congrArg Subtype.val (congrArg Transition.dst heq); cases this
        rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective]
        · decide
        · intro x y heq; exact List.singleton_injective (congrArg Transition.label heq)
      have hdisj2 : Disjoint E2 (E4 ∪ E3) := by
        rw [Finset.disjoint_left]
        intro t ht2 ht43
        have hsrc2 : t.src.1 = 2 := by
          rcases Finset.mem_insert.1 ht2 with rfl | ht'
          · rfl
          · obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 ht'; rfl
        have hsrc43 : t.src.1 = 4 ∨ t.src.1 = 3 := by
          rcases Finset.mem_union.1 ht43 with ht4 | ht3
          · rcases Finset.mem_insert.1 ht4 with rfl | ht'
            · exact Or.inl rfl
            · obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 ht'; exact Or.inl rfl
          · obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 ht3; exact Or.inr rfl
        rcases hsrc43 with h' | h' <;> rw [hsrc2] at h' <;> cases h'
      have hcardE : (E2 ∪ (E4 ∪ E3)).card = 35 := by
        rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj43,
          hE2card, hE4card, hE3card]
      have hEsub : E2 ∪ (E4 ∪ E3) ⊆ A_min.transitions :=
        Finset.union_subset hE2sub (Finset.union_subset hE4sub hE3sub)
      have hcardT : 35 ≤ A_min.transitions.card := hcardE ▸ Finset.card_le_card hEsub
      have hsumT : 35 ≤ ∑ t ∈ A_min.transitions, t.label.length := by
        calc 35 = ∑ _t ∈ E2 ∪ (E4 ∪ E3), 1 := by simp [hcardE]
          _ ≤ ∑ t ∈ E2 ∪ (E4 ∪ E3), t.label.length :=
              Finset.sum_le_sum fun t ht =>
                List.length_pos_iff.2 (A_min.nonempty_label t (hEsub ht))
          _ ≤ ∑ t ∈ A_min.transitions, t.label.length := Finset.sum_le_sum_of_subset hEsub
      rw [DSA.totalSize_eq]; omega
  rw [derivedDSA_eq, derivedDSA_eq]
  rw [derivedDSA_eq] at hbig_le
  change (inducedDSA dfaMStarStar S_big hst_big.start_mem
    hst_big.accept_sub).removeAllUselessTransitions.totalSize < A_min.totalSize
  omega

end Papers.arxiv_2505_09353
