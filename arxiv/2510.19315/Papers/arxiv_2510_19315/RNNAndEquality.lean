module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Ryan Cotterell, Anthony
   W. Lin, "Transformers are Inherently Succinct", arXiv:2510.19315 (v3),
   https://arxiv.org/abs/2510.19315. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19315.Defs
public import Papers.arxiv_2510_19315.UHATReversal
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Fixed-Precision RNN-to-DFA, Finite-Automaton Shortest Words, and Equality Attention

This module formalizes:
- **Proposition 3 (`prop:rnn-dfa`)**: Every fixed-precision RNN `g : (ℝ^d × Σ) → ℝ^d` with
  precision `k` is equivalent to a deterministic finite automaton with `2^(k * d)` states.
- **Shortest accepted word bounds** for Mathlib `NFA`, `DFA`, and fixed-precision `RealRNN`s.
- **Lemma 9 (`lem:equality`)**: Construction of a masked UHA layer detecting exact equality of
  dual-rail bit vectors `(b_1, 1 - b_1, ..., b_d, 1 - b_d)` via dot-product attention scores
  (Appendix A.2 of `arXiv:2510.19315v3`).
-/

public section

namespace Papers.arxiv_2510_19315

/-! ### Proposition 3 (`prop:rnn-dfa`): Fixed-Precision RNNs as Finite Automata -/

/-- Exact cardinality of the fixed-precision state space `Fin d → Fin k → Bool`. -/
private theorem card_fixedPrecisionState (d k : ℕ) :
    Fintype.card (Fin d → Fin k → Bool) = 2 ^ (k * d) := by
  simp [Fintype.card_fin, ← pow_mul]

/-- The deterministic finite automaton with `2^(k * d)` states representing a bit-level
`FixedPrecisionRNN` (Proposition 3 / `prop:rnn-dfa` of `arXiv:2510.19315v3`). -/
def FixedPrecisionRNN.toDFA {α : Type*} {d k : ℕ} (M : FixedPrecisionRNN α d k) :
    DFA α (Fin d → Fin k → Bool) where
  step := M.step
  start := M.init
  accept := { s | M.accept s = true }

theorem FixedPrecisionRNN.toDFA_accepts {α : Type*} {d k : ℕ} (M : FixedPrecisionRNN α d k) :
    M.toDFA.accepts = M.language := by
  cases M
  ext w
  rfl

/-- **Proposition 3 (`prop:rnn-dfa`)**: Every RNN `g : (ℝ^d × α) → ℝ^d` with fixed precision `k`
can be represented by a deterministic finite automaton with `2^(k * d)` states. -/
theorem realRNN_to_dfa {α : Type*} {d k : ℕ} (M : RealRNN α d) (hk : M.HasFixedPrecision k) :
    ∃ A : DFA α (Fin d → Fin k → Bool),
      Fintype.card (Fin d → Fin k → Bool) = 2 ^ (k * d) ∧ A.accepts = M.language := by
  classical
  rcases hk with ⟨repr, hinit, hstep⟩
  let initBits : Fin d → Fin k → Bool := fun c ↦ Classical.choose (hinit c)
  have hinitBits : ∀ c, repr (initBits c) = M.init c :=
    fun c ↦ Classical.choose_spec (hinit c)
  let decode : (Fin d → Fin k → Bool) → (Fin d → ℝ) := fun s c ↦ repr (s c)
  have hdecode_mem : ∀ s c, decode s c ∈ Set.range repr := fun s c ↦ ⟨s c, rfl⟩
  let stepBits : (Fin d → Fin k → Bool) → α → (Fin d → Fin k → Bool) :=
    fun s a c ↦ Classical.choose (hstep (decode s) a (hdecode_mem s) c)
  have hstepBits : ∀ s a, decode (stepBits s a) = M.step (decode s) a := by
    intro s a
    funext c
    exact Classical.choose_spec (hstep (decode s) a (hdecode_mem s) c)
  let A : DFA α (Fin d → Fin k → Bool) :=
    { step := stepBits
      start := initBits
      accept := { s | M.accept (decode s) = true } }
  refine ⟨A, card_fixedPrecisionState d k, ?_⟩
  have hfold : ∀ (w : List α) (s : Fin d → Fin k → Bool),
      decode (w.foldl stepBits s) = w.foldl M.step (decode s) := by
    intro w
    induction w with
    | nil => intro s; rfl
    | cons a ws ih =>
      intro s
      simp only [List.foldl_cons, ih, hstepBits]
  ext w
  have hinit_eq : decode initBits = M.init := funext hinitBits
  change M.accept (decode (w.foldl stepBits initBits)) = true ↔
    M.accept (w.foldl M.step M.init) = true
  rw [hfold w initBits, hinit_eq]

/-! ### Shortest Accepted Word Bounds for NFA, DFA, and Fixed-Precision RNNs -/

private theorem nfa_evalFrom_length_lt_card {α Q : Type*} [Fintype Q] (A : NFA α Q) :
    ∀ {n : ℕ} {w : List α} {s t : Q}, w.length = n → t ∈ A.evalFrom {s} w →
      ∃ w' : List α, t ∈ A.evalFrom {s} w' ∧ w'.length < Fintype.card Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w s t hlen hmem
    by_cases hlt : n < Fintype.card Q
    · exact ⟨w, hmem, hlen ▸ hlt⟩
    · have hstates : ∃ f : Fin (n + 1) → Q,
          f ⟨0, Nat.zero_lt_succ n⟩ = s ∧
          f ⟨n, Nat.lt_succ_self n⟩ = t ∧
          ∀ i : Fin n, f i.succ ∈ A.step (f i.castSucc) (w[i.val]'(by omega)) := by
        clear ih hlt
        induction n generalizing w s t with
        | zero =>
          have hw : w = [] := List.eq_nil_of_length_eq_zero hlen
          subst hw
          simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at hmem
          subst hmem
          exact ⟨fun _ ↦ t, rfl, rfl, fun i ↦ i.elim0⟩
        | succ m ihm =>
          cases w with
          | nil => simp at hlen
          | cons a ws =>
            have hws : ws.length = m := by simpa using hlen
            simp only [NFA.evalFrom_cons, NFA.stepSet_singleton] at hmem
            rw [NFA.mem_evalFrom_iff_exists] at hmem
            rcases hmem with ⟨q₁, hq₁, hmem'⟩
            obtain ⟨g, hg0, hglast, hgstep⟩ := ihm hws hmem'
            refine ⟨Fin.cons s g, rfl, ?_, ?_⟩
            · simpa [Fin.cons] using hglast
            · intro i
              refine Fin.cases ?_ ?_ i
              · change g ⟨0, Nat.zero_lt_succ m⟩ ∈ A.step s a
                rw [hg0]
                exact hq₁
              · intro j
                simpa [Fin.cons] using hgstep j
      rcases hstates with ⟨f, hf0, hflast, hfstep⟩
      have hcard : Fintype.card Q < Fintype.card (Fin (n + 1)) := by
        rw [Fintype.card_fin]
        omega
      obtain ⟨i, j, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hij_or : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
      wlog hij : i.val < j.val generalizing i j
      · exact this j i hne.symm hfeq.symm hij_or.symm (hij_or.resolve_left hij)
      -- Excise the cycle between positions `i` and `j` to get a strictly shorter word.
      let w' := w.take i.val ++ w.drop j.val
      have hlen' : w'.length < n := by
        have h1 : (w.take i.val).length = i.val := List.length_take_of_le (by omega)
        have h2 : (w.drop j.val).length = n - j.val := by rw [List.length_drop, hlen]
        simp only [w', List.length_append, h1, h2]
        omega
      have hseg : ∀ (a b : ℕ) (hb : b ≤ n) (hab : a ≤ b),
          f ⟨b, Nat.lt_succ_of_le hb⟩ ∈
            A.evalFrom {f ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩} ((w.drop a).take (b - a)) := by
        intro a b hb hab
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction k with
        | zero => simp
        | succ k ihk =>
          have hak : a + k < n := by omega
          have hsub : a + (k + 1) - a = (a + k - a) + 1 := by omega
          have htake : (w.drop a).take ((a + k - a) + 1) =
              (w.drop a).take (a + k - a) ++ [w[a + k]'(by omega)] := by
            rw [List.take_succ_eq_append_getElem (by rw [List.length_drop, hlen]; omega)]
            simp [List.getElem_drop]
          rw [hsub, htake, NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
          refine ⟨f ⟨a + k, by omega⟩, ihk (by omega) (Nat.le_add_right a k), ?_⟩
          exact hfstep ⟨a + k, hak⟩
      have hprefix : f i ∈ A.evalFrom {s} (w.take i.val) := by
        have h := hseg 0 i.val (by omega) (Nat.zero_le _)
        have hf0' : f 0 = s := hf0
        simpa [hf0'] using h
      have hsuffix : t ∈ A.evalFrom {f j} (w.drop j.val) := by
        have h := hseg j.val n le_rfl (by omega)
        have htake : (w.drop j.val).take (n - j.val) = w.drop j.val := by
          rw [List.take_of_length_le (by rw [List.length_drop, hlen])]
        simpa [hflast, htake] using h
      have hmem' : t ∈ A.evalFrom {s} w' := by
        rw [show w' = w.take i.val ++ w.drop j.val from rfl, NFA.evalFrom_append]
        rw [NFA.mem_evalFrom_iff_exists]
        exact ⟨f j, hfeq ▸ hprefix, hsuffix⟩
      exact ih w'.length hlen' rfl hmem'

/-- Any `NFA` recognizing a non-empty language accepts a word of length strictly less than its
number of states. -/
theorem nfa_shortest_accepted_word {α Q : Type*} [Fintype Q] (A : NFA α Q)
    (h : A.accepts.Nonempty) :
    ∃ w ∈ A.accepts, w.length < Fintype.card Q := by
  rcases h with ⟨w, hw⟩
  have hw' : ∃ t ∈ A.accept, t ∈ A.evalFrom A.start w := NFA.mem_accepts.mp hw
  rcases hw' with ⟨t, ht_acc, ht_eval⟩
  rw [NFA.mem_evalFrom_iff_exists] at ht_eval
  rcases ht_eval with ⟨s, hs_start, hst⟩
  obtain ⟨w', hw'_eval, hw'_len⟩ := nfa_evalFrom_length_lt_card A rfl hst
  refine ⟨w', NFA.mem_accepts.mpr ⟨t, ht_acc, ?_⟩, hw'_len⟩
  rw [NFA.mem_evalFrom_iff_exists]
  exact ⟨s, hs_start, hw'_eval⟩

/-- Any `DFA` recognizing a non-empty language accepts a word of length strictly less than its
number of states. -/
theorem dfa_shortest_accepted_word {α Q : Type*} [Fintype Q] (A : DFA α Q)
    (h : A.accepts.Nonempty) :
    ∃ w ∈ A.accepts, w.length < Fintype.card Q := by
  rw [← A.toNFA_correct] at h ⊢
  exact nfa_shortest_accepted_word A.toNFA h

/-- Any fixed-precision `RealRNN` of dimension `d` and precision `k` recognizing a non-empty
language accepts a word of length strictly less than `2^(k * d)`. -/
theorem realRNN_shortest_accepted_word {α : Type*} {d k : ℕ} (M : RealRNN α d)
    (hk : M.HasFixedPrecision k) (h : M.language.Nonempty) :
    ∃ w ∈ M.language, w.length < 2 ^ (k * d) := by
  obtain ⟨A, hcard, hacc⟩ := realRNN_to_dfa M hk
  rw [← hacc] at h ⊢
  simpa [hcard] using dfa_shortest_accepted_word A h

/-! ### Lemma 9 (`lem:equality`): Dual-Rail Equality-Testing Attention Layer -/

/-- Dual-rail rational encoding `(b_0, 1 - b_0, ..., b_{d-1}, 1 - b_{d-1}) ∈ {0, 1}^{2d}` of a
`d`-bit Boolean vector `b : Fin d → Bool`. -/
@[expose] def dualRailVec {d : ℕ} (b : Fin d → Bool) : List ℚ :=
  (List.finRange d).flatMap fun r ↦ if b r then [1, 0] else [0, 1]

theorem length_dualRailVec {d : ℕ} (b : Fin d → Bool) : (dualRailVec b).length = 2 * d := by
  have h : ∀ l : List (Fin d),
      (l.flatMap fun r ↦ if b r then [(1 : ℚ), 0] else [0, 1]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons r rs ih =>
      cases hbr : b r <;> simp [hbr, ih] <;> omega
  simpa [dualRailVec] using h (List.finRange d)

/-- The `r × r` identity affine map `x ↦ x` over `ℚ`. -/
@[expose] def idAffineMap (r : ℕ) : AffineMap where
  inDim := r
  outDim := r
  matrix := (List.range r).map fun i ↦ (List.range r).map fun j ↦ if i = j then 1 else 0
  bias := List.replicate r 0

theorem idAffineMap_wellFormed {r : ℕ} (hr : 0 < r) : (idAffineMap r).WellFormed := by
  refine ⟨hr, hr, by simp [idAffineMap], ?_, by simp [idAffineMap]⟩
  intro row hrow
  simp only [idAffineMap, List.mem_map, List.mem_range] at hrow
  rcases hrow with ⟨i, _, rfl⟩
  simp [idAffineMap]

private theorem dotProd_unit_eq (r : ℕ) (x : List ℚ) (hx : x.length = r) {i : ℕ} (hi : i < r) :
    dotProd ((List.range r).map fun j ↦ if i = j then (1 : ℚ) else 0) x =
      x[i]'(hx.symm ▸ hi) := by
  rw [dotProd_eq_sum_zipWith]
  have hzip : List.zipWith (· * ·)
      ((List.range r).map fun j ↦ if i = j then (1 : ℚ) else 0) x =
      (List.range r).map fun j ↦ if i = j then x[i]'(hx.symm ▸ hi) else 0 := by
    apply List.ext_getElem
    · simp [hx]
    · intro k h1 h2
      have hk : k < r := by simpa using h2
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
  rw [hzip]
  have hsum : ∀ (m : ℕ), i < m →
      ((List.range m).map fun j ↦ if i = j then x[i]'(hx.symm ▸ hi) else 0).sum =
        x[i]'(hx.symm ▸ hi) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ihm =>
      intro hm
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      by_cases him : i = m
      · have hzero :
            ((List.range m).map fun j ↦ if i = j then x[i]'(hx.symm ▸ hi) else 0).sum = 0 := by
          apply List.sum_eq_zero
          intro q hq
          simp only [List.mem_map, List.mem_range] at hq
          rcases hq with ⟨j, hj, rfl⟩
          have : i ≠ j := by omega
          simp [this]
        rw [hzero, zero_add]
        simp [him]
      · have hlt : i < m := by omega
        rw [ihm hlt]
        simp [him]
  exact hsum r hi

theorem idAffineMap_eval {r : ℕ} (x : List ℚ) (hx : x.length = r) :
    (idAffineMap r).eval x = x := by
  apply List.ext_getElem
  · rw [AffineMap.length_eval_eq_min]; simp [idAffineMap, hx]
  · intro i h1 h2
    have hi : i < r := hx ▸ h2
    rw [AffineMap.eval_getElem _ _ (by simp [idAffineMap, hi]) (by simp [idAffineMap, hi])]
    simp only [idAffineMap, List.getElem_map, List.getElem_range, List.getElem_replicate, add_zero]
    exact dotProd_unit_eq r x hx hi

/-- Output affine map `(v, a) ↦ a` extracting the second `r`-block from `ℚ^(2r)`. -/
@[expose] def sndAffineMap (r : ℕ) : AffineMap where
  inDim := 2 * r
  outDim := r
  matrix := (List.range r).map fun i ↦ (List.range (2 * r)).map fun j ↦ if r + i = j then 1 else 0
  bias := List.replicate r 0

theorem sndAffineMap_wellFormed {r : ℕ} (hr : 0 < r) : (sndAffineMap r).WellFormed := by
  refine ⟨by change 0 < 2 * r; omega, hr, by simp [sndAffineMap], ?_, by simp [sndAffineMap]⟩
  intro row hrow
  simp only [sndAffineMap, List.mem_map, List.mem_range] at hrow
  rcases hrow with ⟨i, _, rfl⟩
  simp [sndAffineMap]

theorem sndAffineMap_eval {r : ℕ} (v a : List ℚ) (hv : v.length = r) (ha : a.length = r) :
    (sndAffineMap r).eval (v ++ a) = a := by
  have hva : (v ++ a).length = 2 * r := by simp [hv, ha]; omega
  apply List.ext_getElem
  · rw [AffineMap.length_eval_eq_min]; simp [sndAffineMap, ha]
  · intro i h1 h2
    have hi : i < r := ha ▸ h2
    rw [AffineMap.eval_getElem _ _ (by simp [sndAffineMap, hi]) (by simp [sndAffineMap, hi])]
    simp only [sndAffineMap, List.getElem_map, List.getElem_range, List.getElem_replicate, add_zero]
    rw [dotProd_unit_eq (2 * r) (v ++ a) hva (by omega)]
    rw [List.getElem_append_right (by omega)]
    congr 1
    omega

/-- Equality-picking attention layer of width `2 * d` from Lemma 9 (`lem:equality`) of
`arXiv:2510.19315v3`: uses `A = B = id` and outputs the attention vector `a_i`. -/
@[expose] def equalityAttentionLayer (d : ℕ) (m : Mask) (τ : TieBreak) : UHALayer where
  inDim := 2 * d
  outDim := 2 * d
  query := idAffineMap (2 * d)
  key := idAffineMap (2 * d)
  outMap := sndAffineMap (2 * d)
  mask := m
  tieBreak := τ

theorem equalityAttentionLayer_wellFormed {d : ℕ} (hd : 0 < d) (m : Mask) (τ : TieBreak) :
    (equalityAttentionLayer d m τ).WellFormed := by
  have h2d : 0 < 2 * d := by omega
  refine ⟨h2d, h2d, idAffineMap_wellFormed h2d, rfl, rfl,
    idAffineMap_wellFormed h2d, rfl, rfl, sndAffineMap_wellFormed h2d, rfl, rfl⟩

private theorem dotProd_dualRailVec {d : ℕ} (b₁ b₂ : Fin d → Bool) :
    dotProd (dualRailVec b₁) (dualRailVec b₂) =
      ((List.finRange d).map fun r ↦ if b₁ r = b₂ r then (1 : ℚ) else 0).sum := by
  have h : ∀ l : List (Fin d),
      dotProd (l.flatMap fun r ↦ if b₁ r then [(1 : ℚ), 0] else [0, 1])
        (l.flatMap fun r ↦ if b₂ r then [(1 : ℚ), 0] else [0, 1]) =
      (l.map fun r ↦ if b₁ r = b₂ r then (1 : ℚ) else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons r rs ih =>
      cases h1 : b₁ r <;> cases h2 : b₂ r <;> simp [h1, h2, ih]
  exact h (List.finRange d)

private theorem dotProd_dualRailVec_le {d : ℕ} (b₁ b₂ : Fin d → Bool) :
    dotProd (dualRailVec b₁) (dualRailVec b₂) ≤ d := by
  rw [dotProd_dualRailVec]
  have h : ∀ l : List (Fin d),
      (l.map fun r ↦ if b₁ r = b₂ r then (1 : ℚ) else 0).sum ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      split_ifs <;> linarith
  simpa using h (List.finRange d)

private theorem dotProd_dualRailVec_eq_iff {d : ℕ} (b₁ b₂ : Fin d → Bool) :
    dotProd (dualRailVec b₁) (dualRailVec b₂) = d ↔ b₁ = b₂ := by
  rw [dotProd_dualRailVec]
  have h : ∀ l : List (Fin d),
      (l.map fun r ↦ if b₁ r = b₂ r then (1 : ℚ) else 0).sum = l.length ↔
        ∀ r ∈ l, b₁ r = b₂ r := by
    intro l
    induction l with
    | nil => simp
    | cons r rs ih =>
      have hle : (rs.map fun r ↦ if b₁ r = b₂ r then (1 : ℚ) else 0).sum ≤ rs.length := by
        clear ih
        induction rs with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          split_ifs <;> linarith
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        List.mem_cons, forall_eq_or_imp]
      by_cases hr : b₁ r = b₂ r
      · simp only [hr, ↓reduceIte, true_and]
        constructor
        · intro heq; exact ih.mp (by linarith)
        · intro hall; rw [ih.mpr hall]; ring
      · simp only [hr, ↓reduceIte, false_and, iff_false]
        linarith
  have hfin := h (List.finRange d)
  simp only [List.length_finRange, List.mem_finRange, true_implies] at hfin
  rw [hfin]
  exact ⟨fun hx ↦ funext hx, fun hx r ↦ congrFun hx r⟩

/-- **Lemma 9 (`lem:equality`)**: Given a mask predicate `m` and tie-breaking function `τ`,
`equalityAttentionLayer d m τ` is a well-formed attention layer using `m` and `τ` such that on
any sequence of dual-rail vectors `v_k = (b_{k,0}, 1 - b_{k,0}, ..., b_{k,d-1}, 1 - b_{k,d-1})`,
at every position `i` where some unmasked position `j₀` agrees with `b_i`, the layer selects an
unmasked position `j*` with `b i = b j*` and attention vector `a_i = v_{j*}`. -/
theorem equalityAttentionLayer_spec {d : ℕ} (hd : 0 < d) (m : Mask) (τ : TieBreak)
    {n : ℕ} (b : Fin n → Fin d → Bool) (i : Fin n)
    (hex : ∃ j₀ : Fin n, m.holds i.val j₀.val = true ∧ b i = b j₀) :
    let L := equalityAttentionLayer d m τ
    let vs := (List.finRange n).map fun k ↦ dualRailVec (b k)
    L.WellFormed ∧ L.mask = m ∧ L.tieBreak = τ ∧
      ∃ jStar : Fin n,
        L.selectIndex vs i.val = some jStar.val ∧
        m.holds i.val jStar.val = true ∧
        b i = b jStar ∧
        L.attnVec vs i.val = vs[jStar.val]'(by simp [vs]) := by
  intro L vs
  have hvs_len : vs.length = n := by simp [vs]
  have hget : ∀ k : Fin n, vs.getD k.val (List.replicate L.inDim 0) = dualRailVec (b k) := by
    intro k
    have hk : k.val < vs.length := by simp [vs]
    rw [getD_eq_getElem _ _ hk]
    simp [vs]
  have hscore : ∀ k₁ k₂ : Fin n,
      L.score (vs.getD k₁.val (List.replicate L.inDim 0))
        (vs.getD k₂.val (List.replicate L.inDim 0)) =
      dotProd (dualRailVec (b k₁)) (dualRailVec (b k₂)) := by
    intro k₁ k₂
    rw [hget k₁, hget k₂, UHALayer.score_eq_dotProd]
    simp only [L, equalityAttentionLayer]
    rw [idAffineMap_eval _ (length_dualRailVec (b k₁)),
      idAffineMap_eval _ (length_dualRailVec (b k₂))]
  refine ⟨equalityAttentionLayer_wellFormed hd m τ, rfl, rfl, ?_⟩
  rcases hex with ⟨j₀, hm₀, hb₀⟩
  cases hsel : L.selectIndex vs i.val with
  | none =>
    rw [UHALayer.selectIndex_eq_none_iff] at hsel
    have hfalse := hsel j₀.val (by omega)
    simp [L, equalityAttentionLayer, hm₀] at hfalse
  | some jStarVal =>
    have hspec := (UHALayer.selectIndex_eq_some_iff L vs i.val jStarVal).mp hsel
    rcases hspec with ⟨hjStar_lt, hmask, hmax, _, _⟩
    let jStar : Fin n := ⟨jStarVal, hvs_len ▸ hjStar_lt⟩
    have hge : (d : ℚ) ≤ dotProd (dualRailVec (b i)) (dualRailVec (b jStar)) := by
      have h1 := hmax j₀.val (by omega) hm₀
      rw [hscore i j₀, hscore i jStar, (dotProd_dualRailVec_eq_iff (b i) (b j₀)).mpr hb₀] at h1
      exact h1
    have hle : dotProd (dualRailVec (b i)) (dualRailVec (b jStar)) ≤ d :=
      dotProd_dualRailVec_le (b i) (b jStar)
    have hbeq : b i = b jStar :=
      (dotProd_dualRailVec_eq_iff (b i) (b jStar)).mp (le_antisymm hle hge)
    refine ⟨jStar, rfl, hmask, hbeq, ?_⟩
    rw [L.attnVec_of_selectIndex_some hsel]
    exact getD_eq_getElem _ _ hjStar_lt

end Papers.arxiv_2510_19315
