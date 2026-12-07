module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Andreas Wiese, "A simpler
   QPTAS for scheduling jobs with precedence constraints", arXiv:2501.09091,
   https://arxiv.org/abs/2501.09091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09091.EDF
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Recursive QPTAS Algorithm (`arXiv:2501.09091`)

This module formalizes the recursive "guess and recurse" algorithm from Section 2 of Syamantak Das
and Andreas Wiese, *"A simpler QPTAS for scheduling jobs with precedence constraints"*
(`arXiv:2501.09091`, `main.tex:270-400`).

## Main definitions

* `paramK`, `maxDepth`: algorithm parameters `k = (m · q · ⌊log₂ n⌋) ^ (m · q + 1)`
  (with `q = 1 / ε ∈ ℕ₊`, flooring at `1` for `n ≤ 1`) and recursion depth cap
  `⌊log₂ n⌋ / (m · q) + 1` (`main.tex:286,380-384`).
* `allAssignLists`, `allPartitionLists`: explicit computable enumerations of all candidate
  guessed-job slot assignments of size `≤ k` and all partitions of `I` into `k` intervals.
* `solveRec`: computable recursive solver maximizing the number of scheduled jobs (equivalently
  minimizing `#J_disc`) across all valid candidate guesses (`main.tex:285-385`).
* `solveFixedTPartial`, `solveFixedT`: full Section 2 algorithm for a guessed horizon `T`
  (calling `solveRec` on `[0, T)` followed by greedy reinsertion `reinsertAll`; `main.tex:386-400`).

## Main results

* `solveRec_spec`: `solveRec` always returns a feasible partial schedule preserving all
  inherited guessed jobs `G_in`.
* `card_solveRec_ge_of_guess`: optimality of `solveRec` over every valid guess `(G_add, σ, P)`
  with `#G_add ≤ k` and `1 ≤ P.numSegs ≤ k`.
* `card_solveRec_eq_all_of_card_le`: exact completeness (0 discarded) whenever `#J_bottom ≤ k`.
* `isFeasible_solveFixedT`: feasibility and makespan bound `T + #J_disc` for `solveFixedT`.
-/

public section

namespace Papers.arxiv_2501_09091

open Finset Cslib.Algorithms.Lean.Scheduling.Precedence

/-! ### Algorithm parameters -/

/-- Parameter `k := (m · q · max 1 ⌊log₂ n⌋) ^ (m · q + 1)` with `q = 1 / ε` (`main.tex:286`).
For `n ≥ 2`, `max 1 (Nat.log 2 n) = Nat.log 2 n`. -/
@[expose] def paramK (m q n : ℕ) : ℕ :=
  (m * q * max 1 (Nat.log 2 n)) ^ (m * q + 1)

/-- Maximum active recursion depth `⌊log₂ n⌋ / (m · q) + 1` (`main.tex:380-384`): calls at
recursion depth `⌊log₂ n⌋ / (m · q) + 1` (remaining fuel `0`) discard all unscheduled jobs. -/
@[expose] def maxDepth (m q n : ℕ) : ℕ :=
  Nat.log 2 n / (m * q) + 1

/-- `paramK` is positive whenever `m > 0` and `q > 0`. -/
theorem paramK_pos {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (n : ℕ) :
    0 < paramK m q n := by
  unfold paramK
  exact Nat.pow_pos (Nat.mul_pos (Nat.mul_pos hm hq) (lt_of_lt_of_le Nat.one_pos (le_max_left _ _)))

/-- Lower bound `(Nat.log 2 n) ^ (m * q + 1) ≤ paramK m q n` for `m, q ≥ 1` and `n ≥ 2`. -/
theorem log_pow_le_paramK {m q n : ℕ} (hm : 0 < m) (hq : 0 < q) (hn : 2 ≤ n) :
    (Nat.log 2 n) ^ (m * q + 1) ≤ paramK m q n := by
  unfold paramK
  have hL : 1 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega : 2 ^ 1 ≤ n)
  rw [max_eq_right hL]
  exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Nat.mul_pos hm hq)) _

/-- Exact power formula `paramK m q n = (m * q * Nat.log 2 n) ^ (m * q + 1)` whenever `n ≥ 2`. -/
theorem paramK_eq_of_ge_two {m q n : ℕ} (hn : 2 ≤ n) :
    paramK m q n = (m * q * Nat.log 2 n) ^ (m * q + 1) := by
  unfold paramK
  have hL : 1 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega : 2 ^ 1 ≤ n)
  rw [max_eq_right hL]

/-- `maxDepth` is always at least `1`. -/
theorem one_le_maxDepth (m q n : ℕ) : 1 ≤ maxDepth m q n :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Predecessor of `maxDepth`: `maxDepth m q n - 1 = Nat.log 2 n / (m * q)`. -/
theorem maxDepth_sub_one (m q n : ℕ) : maxDepth m q n - 1 = Nat.log 2 n / (m * q) :=
  Nat.add_sub_cancel _ 1

/-- Lower-bound characterization for `maxDepth`: `r + 1 ≤ maxDepth m q n ↔ r ≤ log₂ n / (m * q)`. -/
theorem le_maxDepth_iff {m q n r : ℕ} :
    r + 1 ≤ maxDepth m q n ↔ r ≤ Nat.log 2 n / (m * q) := by
  unfold maxDepth; omega

/-- Upper bound `maxDepth m q n ≤ k + 1` from `Nat.log 2 n / (m * q) ≤ k`. -/
theorem maxDepth_le_of_div_le {m q n k : ℕ} (h : Nat.log 2 n / (m * q) ≤ k) :
    maxDepth m q n ≤ k + 1 := by
  unfold maxDepth; omega

/-- For `n ≥ 4`, `maxDepth m q n + 1 ≤ n`. -/
theorem maxDepth_add_one_le_self {m q n : ℕ} (hn : 4 ≤ n) : maxDepth m q n + 1 ≤ n := by
  have hlog : Nat.log 2 n ≤ n - 2 := by
    have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hlt : Nat.log 2 n < 2 ^ Nat.log 2 n := Nat.lt_two_pow_self
    by_cases hl : Nat.log 2 n ≤ 2
    · omega
    · have : Nat.log 2 n + 2 ≤ 2 ^ Nat.log 2 n := by
        have hge3 : 3 ≤ Nat.log 2 n := by omega
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hge3
        rw [hr]
        clear hpow hlt hl hge3 hr
        induction r with
        | zero => norm_num
        | succ r ihr => rw [Nat.add_assoc, pow_succ]; omega
      omega
  have hdiv : Nat.log 2 n / (m * q) ≤ Nat.log 2 n := Nat.div_le_self _ _
  unfold maxDepth; omega

/-! ### Computable enumeration of candidate guesses -/

section Enumeration

/-- Enumerate all lists of length `≤ k` of `(job, slot)` pairs drawn from `jobs × slots`. -/
def allAssignLists {J : Type*} (jobs : List J) (slots : List ℕ) : ℕ → List (List (J × ℕ))
  | 0 => [[]]
  | k + 1 =>
    let prev := allAssignLists jobs slots k
    prev ++ (jobs.flatMap fun j => slots.flatMap fun t => prev.map fun l => (j, t) :: l)

/-- Exact length recurrence of `allAssignLists`. -/
theorem length_allAssignLists {J : Type*} (jobs : List J) (slots : List ℕ) (k : ℕ) :
    (allAssignLists jobs slots k).length = (1 + jobs.length * slots.length) ^ k := by
  induction k with
  | zero => simp [allAssignLists]
  | succ k ih =>
    simp only [allAssignLists, List.length_append, List.length_flatMap, List.length_map, ih]
    have hsum2 : (jobs.map fun _ =>
        (slots.map fun _ => (1 + jobs.length * slots.length) ^ k).sum).sum =
        jobs.length * (slots.length * (1 + jobs.length * slots.length) ^ k) := by
      simp [List.sum_replicate, smul_eq_mul]
    rw [hsum2, pow_succ]
    ring

/-- Every list of length `≤ k` whose elements lie in `jobs × slots` appears in
`allAssignLists jobs slots k`. -/
theorem mem_allAssignLists {J : Type*} {jobs : List J} {slots : List ℕ} :
    ∀ {k : ℕ} {l : List (J × ℕ)}, l.length ≤ k →
      (∀ p ∈ l, p.1 ∈ jobs ∧ p.2 ∈ slots) → l ∈ allAssignLists jobs slots k
  | 0, [], _, _ => by simp [allAssignLists]
  | 0, _ :: _, hlen, _ => by simp at hlen
  | k + 1, [], _, _ => by
    simp only [allAssignLists, List.mem_append]
    exact Or.inl (mem_allAssignLists (Nat.zero_le k) (by simp))
  | k + 1, (j, t) :: rest, hlen, hmem => by
    simp only [allAssignLists, List.mem_append, List.mem_flatMap, List.mem_map]
    refine Or.inr ⟨j, (hmem (j, t) List.mem_cons_self).1,
      t, (hmem (j, t) List.mem_cons_self).2, rest, ?_, rfl⟩
    exact mem_allAssignLists (by simp at hlen; omega)
      (fun p hp => hmem p (List.mem_cons_of_mem _ hp))

/-- Every pair in a list from `allAssignLists jobs slots k` lies in `jobs × slots`. -/
theorem mem_allAssignLists_subset {J : Type*} {jobs : List J} {slots : List ℕ} :
    ∀ {k : ℕ} {l : List (J × ℕ)}, l ∈ allAssignLists jobs slots k →
      ∀ p ∈ l, p.1 ∈ jobs ∧ p.2 ∈ slots
  | 0, l, hl => by
    simp only [allAssignLists, List.mem_singleton] at hl
    subst hl; simp
  | k + 1, l, hl => by
    simp only [allAssignLists, List.mem_append, List.mem_flatMap, List.mem_map] at hl
    rcases hl with hprev | ⟨j, hj, t, ht, rest, hrest, rfl⟩
    · exact mem_allAssignLists_subset hprev
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpr
      · exact ⟨hj, ht⟩
      · exact mem_allAssignLists_subset hrest p hpr

/-- Enumerate all lists of length exactly `r` with entries in `vals`. -/
def allTuples (vals : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | r + 1 =>
    let prev := allTuples vals r
    vals.flatMap fun v => prev.map fun l => v :: l

/-- Exact length of `allTuples`. -/
theorem length_allTuples (vals : List ℕ) (r : ℕ) :
    (allTuples vals r).length = vals.length ^ r := by
  induction r with
  | zero => simp [allTuples]
  | succ r ih =>
    simp only [allTuples, List.length_flatMap, List.length_map, ih]
    have hsum : (vals.map fun _ => vals.length ^ r).sum = vals.length * vals.length ^ r := by
      simp [List.sum_replicate, smul_eq_mul]
    rw [hsum, pow_succ]
    ring

/-- Every list of length `r` with entries in `vals` appears in `allTuples vals r`. -/
theorem mem_allTuples {vals : List ℕ} :
    ∀ {r : ℕ} {l : List ℕ}, l.length = r → (∀ v ∈ l, v ∈ vals) → l ∈ allTuples vals r
  | 0, [], _, _ => by simp [allTuples]
  | 0, _ :: _, hlen, _ => by simp at hlen
  | r + 1, [], hlen, _ => by simp at hlen
  | r + 1, v :: rest, hlen, hmem => by
    simp only [allTuples, List.mem_flatMap, List.mem_map]
    exact ⟨v, hmem v List.mem_cons_self, rest,
      mem_allTuples (by simp at hlen; omega) (fun u hu => hmem u (List.mem_cons_of_mem _ hu)), rfl⟩

/-- List of all integers in `[lo, hi]` (`lo, lo + 1, ..., hi`). -/
def closedRange (lo hi : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (hi - lo + 1) => lo + i.val

/-- Length of `closedRange lo hi`. -/
theorem length_closedRange (lo hi : ℕ) : (closedRange lo hi).length = hi - lo + 1 := by
  simp [closedRange]

/-- Membership in `closedRange lo hi` when `lo ≤ hi`. -/
theorem mem_closedRange_iff {lo hi v : ℕ} (hle : lo ≤ hi) :
    v ∈ closedRange lo hi ↔ lo ≤ v ∧ v ≤ hi := by
  simp only [closedRange, List.mem_ofFn]
  constructor
  · rintro ⟨⟨i, hi'⟩, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨⟨v - lo, by omega⟩, by dsimp; omega⟩

/-- Enumerate all candidate `k`-segment endpoint lists `[I.lo, p₁, ..., p_{k-1}, I.hi]` for
`k ≥ 1` (each entry `p_i ∈ [I.lo, I.hi]`). -/
def allPartitionLists (I : TimeInterval) (k : ℕ) : List (List ℕ) :=
  (allTuples (closedRange I.lo I.hi) (max 1 k - 1)).map fun mid => I.lo :: mid ++ [I.hi]

/-- Length of `allPartitionLists I k`. -/
theorem length_allPartitionLists (I : TimeInterval) (k : ℕ) :
    (allPartitionLists I k).length = (I.len + 1) ^ (max 1 k - 1) := by
  simp only [allPartitionLists, List.length_map, length_allTuples, length_closedRange]
  rw [TimeInterval.len_mk]

/-- Every endpoint list in `allPartitionLists I k` has length `max 1 k + 1`. -/
theorem length_of_mem_allPartitionLists {I : TimeInterval} {k : ℕ} {pts : List ℕ}
    (hpts : pts ∈ allPartitionLists I k) : pts.length = max 1 k + 1 := by
  simp only [allPartitionLists, List.mem_map] at hpts
  obtain ⟨mid, hmid, rfl⟩ := hpts
  have hml : mid.length = max 1 k - 1 := by
    have : ∀ (vals : List ℕ) (r : ℕ) (l : List ℕ), l ∈ allTuples vals r → l.length = r := by
      intro vals r
      induction r with
      | zero => intro l hl; simp only [allTuples, List.mem_singleton] at hl; subst hl; rfl
      | succ r ihr =>
        intro l hl
        simp only [allTuples, List.mem_flatMap, List.mem_map] at hl
        obtain ⟨_, _, rest, hrest, rfl⟩ := hl
        simp [ihr rest hrest]
    exact this _ _ _ hmid
  have h1mk : 1 ≤ max 1 k := le_max_left 1 k
  simp only [List.length_cons, List.length_append, List.length_nil, hml]
  omega

/-- Pad a partition `P` of `I` with `P.numSegs ≤ max 1 k` by appending copies of `I.hi`
so that its endpoint list has length `max 1 k + 1` and appears in `allPartitionLists I k`. -/
def padPartition {I : TimeInterval} (P : IntervalPartition I) (k : ℕ)
    (hk : P.numSegs ≤ max 1 k) : IntervalPartition I where
  pts := P.pts ++ List.replicate (max 1 k - P.numSegs) I.hi
  len_ge := by
    simp only [List.length_append, List.length_replicate]
    have := P.len_ge
    omega
  head_eq := by
    have h0 : 0 < P.pts.length := by have := P.len_ge; omega
    rw [List.getElem_append_left h0]
    exact P.head_eq
  last_eq := by
    by_cases heq : max 1 k = P.numSegs
    · have h0 : max 1 k - P.numSegs = 0 := by omega
      simp only [h0, List.replicate_zero, List.append_nil]
      exact P.last_eq
    · have hpos : 0 < max 1 k - P.numSegs := by omega
      have hlen : P.pts.length ≤
          (P.pts ++ List.replicate (max 1 k - P.numSegs) I.hi).length - 1 := by
        simp only [List.length_append, List.length_replicate]; omega
      rw [List.getElem_append_right hlen, List.getElem_replicate]
  mono := by
    rw [List.pairwise_append]
    refine ⟨P.mono, List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    intro a ha b hb
    rw [List.mem_replicate] at hb
    rw [hb.2]
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ha
    rw [← hget]
    exact (P.pts_bounds hidx).2

/-- Number of segments of `padPartition P k hk` equals `max 1 k`. -/
theorem numSegs_padPartition {I : TimeInterval} (P : IntervalPartition I) (k : ℕ)
    (hk : P.numSegs ≤ max 1 k) :
    (padPartition P k hk).numSegs = max 1 k := by
  have h1 := (padPartition P k hk).numSegs_add_one
  have h2 := P.numSegs_add_one
  have hlen : (padPartition P k hk).pts.length = P.pts.length + (max 1 k - P.numSegs) := by
    simp only [padPartition, List.length_append, List.length_replicate]
  omega

/-- The endpoint list of `padPartition P k hk` appears in `allPartitionLists I k`. -/
theorem pts_padPartition_mem {I : TimeInterval} (hI : I.lo ≤ I.hi) (P : IntervalPartition I)
    (k : ℕ) (hk : P.numSegs ≤ max 1 k) :
    (padPartition P k hk).pts ∈ allPartitionLists I k := by
  set Q := padPartition P k hk
  have hlenQ : Q.pts.length = max 1 k + 1 := by
    have hns : Q.pts.length - 1 = max 1 k := numSegs_padPartition P k hk
    have := Q.len_ge
    omega
  set mid := (Q.pts.tail).dropLast
  have hmid_len : mid.length = max 1 k - 1 := by
    simp only [mid, List.length_dropLast, List.length_tail, hlenQ]
    omega
  have hQeq : I.lo :: mid ++ [I.hi] = Q.pts := by
    have hneQ : Q.pts ≠ [] := List.ne_nil_of_length_pos (by have := Q.len_ge; omega)
    have hcons : Q.pts = Q.pts[0]'(by omega) :: Q.pts.tail := by
      rw [← List.head_eq_getElem_zero hneQ]
      exact (List.cons_head_tail hneQ).symm
    have htail_ne : Q.pts.tail ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp [hlenQ] at this
    have hsnoc : Q.pts.tail = mid ++ [Q.pts.tail.getLast htail_ne] :=
      (List.dropLast_append_getLast htail_ne).symm
    have hlast : Q.pts.tail.getLast htail_ne = I.hi := by
      rw [List.getLast_eq_getElem]
      have hidx : Q.pts.tail.length - 1 + 1 = Q.pts.length - 1 := by
        simp only [List.length_tail]; omega
      have hget : Q.pts.tail[Q.pts.tail.length - 1]'(by simp [hlenQ]; omega) =
          Q.pts[Q.pts.length - 1]'(by omega) := by
        rw [List.getElem_tail]
        congr 1
      rw [hget]
      exact Q.last_eq
    rw [List.cons_append, ← hlast, ← hsnoc, ← Q.head_eq]
    exact hcons.symm
  simp only [allPartitionLists, List.mem_map]
  refine ⟨mid, mem_allTuples hmid_len ?_, hQeq⟩
  intro v hv
  have hvQ : v ∈ Q.pts := by
    rw [← hQeq, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inr hv)
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hvQ
  rw [mem_closedRange_iff hI, ← hget]
  exact Q.pts_bounds hidx

/-- Converting an assignment list `List (J × ℕ)` into a pair `(G_add, σ_add)`. -/
def assignToFinset {J : Type*} [DecidableEq J] (l : List (J × ℕ)) : Finset J × (J → ℕ) :=
  ((l.map Prod.fst).toFinset, fun j => (l.find? fun p => p.1 == j).map Prod.snd |>.getD 0)

/-- If `l` has no duplicate keys, `assignToFinset l` agrees with every `(j, t) ∈ l`. -/
theorem assignToFinset_apply {J : Type*} [DecidableEq J] :
    ∀ {l : List (J × ℕ)}, (l.map Prod.fst).Nodup →
      ∀ {j t}, (j, t) ∈ l → (assignToFinset l).2 j = t
  | [], _, _, _, hmem => by simp at hmem
  | (a, b) :: rest, hnd, j, t, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [assignToFinset, List.find?_cons]
    rcases List.mem_cons.mp hmem with heq | hrest
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp
    · have hne : (a == j) = false := by
        simp only [beq_eq_false_iff_ne]
        intro hab
        subst hab
        exact hnd.1 (List.mem_map.mpr ⟨(a, t), hrest, rfl⟩)
      simp only [hne]
      exact assignToFinset_apply hnd.2 hrest

/-- Every finite subset `G_add ⊆ J_bottom` of size `≤ k` with slots `σ_add` in `I` is realized
by a list `l ∈ allAssignLists`. -/
theorem exists_assignList {J : Type*} [LinearOrder J] {I : TimeInterval}
    {J_bottom G_add : Finset J} {σ_add : J → ℕ} {k : ℕ}
    (hsub : G_add ⊆ J_bottom) (hcard : #G_add ≤ k)
    (hslots : ∀ g ∈ G_add, I.contains (σ_add g)) :
    ∃ l ∈ allAssignLists (J_bottom.sort (· ≤ ·)) (I.toFinset.sort (· ≤ ·)) k,
      (assignToFinset l).1 = G_add ∧ ∀ g ∈ G_add, (assignToFinset l).2 g = σ_add g := by
  set l := (G_add.sort (· ≤ ·)).map fun g => (g, σ_add g)
  have hlen : l.length ≤ k := by
    simp only [l, List.length_map, Finset.length_sort]
    exact hcard
  have hmem : l ∈ allAssignLists (J_bottom.sort (· ≤ ·)) (I.toFinset.sort (· ≤ ·)) k := by
    refine mem_allAssignLists hlen ?_
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨g, hg, rfl⟩ := hp
    have hgG : g ∈ G_add := (Finset.mem_sort (· ≤ ·)).mp hg
    exact ⟨(Finset.mem_sort (· ≤ ·)).mpr (hsub hgG),
      (Finset.mem_sort (· ≤ ·)).mpr (TimeInterval.mem_toFinset.mpr (hslots g hgG))⟩
  have hmap : l.map Prod.fst = G_add.sort (· ≤ ·) := by
    simp [l, Function.comp_def]
  have hnd : (l.map Prod.fst).Nodup := by
    rw [hmap]
    exact Finset.sort_nodup G_add (· ≤ ·)
  refine ⟨l, hmem, ?_, ?_⟩
  · simp only [assignToFinset, hmap]
    ext g
    simp
  · intro g hg
    exact assignToFinset_apply hnd
      (List.mem_map.mpr ⟨g, (Finset.mem_sort (· ≤ ·)).mpr hg, rfl⟩)

/-- Try to build an `IntervalPartition I` from an arbitrary list of natural numbers. -/
def toPartition? (I : TimeInterval) (pts : List ℕ) : Option (IntervalPartition I) :=
  if hlen : 2 ≤ pts.length then
    if hhead : pts[0]'(by omega) = I.lo then
      if hlast : pts[pts.length - 1]'(by omega) = I.hi then
        if hmono : pts.Pairwise (· ≤ ·) then
          some ⟨pts, hlen, hhead, hlast, hmono⟩
        else none
      else none
    else none
  else none

/-- `toPartition? I P.pts = some P` for every valid `P : IntervalPartition I`. -/
theorem toPartition?_eq_some {I : TimeInterval} (P : IntervalPartition I) :
    toPartition? I P.pts = some P := by
  unfold toPartition?
  simp only [P.len_ge, P.head_eq, P.last_eq, P.mono, ↓reduceDIte]

/-- If `toPartition? I pts = some P`, then `P.pts = pts`. -/
theorem pts_eq_of_toPartition?_eq_some {I : TimeInterval} {pts : List ℕ}
    {P : IntervalPartition I} (h : toPartition? I pts = some P) : P.pts = pts := by
  unfold toPartition? at h
  split_ifs at h
  · cases h; rfl

end Enumeration

/-! ### Combining disjoint recursive subinterval schedules -/

section CombineSubschedules

variable {J : Type*} [DecidableEq J]

/-- Combine schedules `(subS i, subSlot i)` across all `i : Fin P.numSegs` into one schedule
on `I`: `baseS := biUnion univ subS`, and `baseSlot j := subSlot (fixedSegIdx j) j`. -/
def combineSubschedules (prec : J → J → Prop) [DecidableRel prec]
    {I : TimeInterval} (P : IntervalPartition I) (G : Finset J) (σ : J → ℕ)
    (subRes : Fin P.numSegs → Finset J × (J → ℕ)) : Finset J × (J → ℕ) :=
  (Finset.univ.biUnion fun i => (subRes i).1,
   fun j => (subRes (fixedSegIdx prec P G σ j)).2 j)

/-- Combining feasible subschedules `(subS i, subSlot i)` over all `i : Fin P.numSegs` (where
each `subS i ⊆ G_i ∪ bottomJobsIn i` and matches `σ` on `G_i`) yields a feasible partial
schedule on `I` matching `σ` on `G` and placing every job in its `fixedSegIdx` segment. -/
theorem combineSubschedules_spec {m : ℕ} {prec : J → J → Prop} [DecidableRel prec]
    (htrans : IsTrans J prec) {I : TimeInterval} {P : IntervalPartition I}
    {G Jbar : Finset J} {σ : J → ℕ}
    (hval : IsValidGuess m prec I G σ Jbar)
    {subRes : Fin P.numSegs → Finset J × (J → ℕ)}
    (hsub_G : ∀ i : Fin P.numSegs,
      (G.filter fun g => (P.seg i).contains (σ g)) ⊆ (subRes i).1)
    (hsub_range : ∀ i : Fin P.numSegs,
      (subRes i).1 ⊆ (G.filter fun g => (P.seg i).contains (σ g)) ∪
        bottomJobsIn prec P G σ Jbar i)
    (hsub_agree : ∀ i : Fin P.numSegs, ∀ g ∈ G, (P.seg i).contains (σ g) →
      (subRes i).2 g = σ g)
    (hsub_feas : ∀ i : Fin P.numSegs,
      IsFeasibleOn m prec (P.seg i) (subRes i).1 (subRes i).2) :
    let comb := combineSubschedules prec P G σ subRes
    G ⊆ comb.1 ∧
    comb.1 ⊆ G ∪ bottomJobs prec P G σ Jbar ∧
    (∀ g ∈ G, comb.2 g = σ g) ∧
    (∀ u ∈ comb.1, (P.seg (fixedSegIdx prec P G σ u)).contains (comb.2 u)) ∧
    IsFeasibleOn m prec I comb.1 comb.2 ∧
    #comb.1 = ∑ i : Fin P.numSegs, #(subRes i).1 := by
  intro comb
  have hmem_idx : ∀ i (u : J), u ∈ (subRes i).1 → fixedSegIdx prec P G σ u = i := by
    intro i u hu
    rcases Finset.mem_union.mp (hsub_range i hu) with huG | huB
    · rw [Finset.mem_filter] at huG
      rw [fixedSegIdx_of_mem_guess huG.1]
      exact P.findSeg_eq_of_contains huG.2
    · exact fixedSegIdx_of_mem_bottomIn hval huB
  have hsub_disj : Pairwise fun i₁ i₂ : Fin P.numSegs =>
      Disjoint (subRes i₁).1 (subRes i₂).1 := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exact hne ((hmem_idx i₁ u hu₁).symm.trans (hmem_idx i₂ u hu₂))
  have hG_sub : G ⊆ comb.1 := by
    intro g hg
    have hcont := P.seg_findSeg_contains (hval.guess_feasible.slot_mem g hg)
    exact Finset.mem_biUnion.mpr ⟨P.findSeg (σ g), Finset.mem_univ _,
      hsub_G _ (Finset.mem_filter.mpr ⟨hg, hcont⟩)⟩
  have hcomb_sub : comb.1 ⊆ G ∪ bottomJobs prec P G σ Jbar := by
    intro u hu
    obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu
    rcases Finset.mem_union.mp (hsub_range i hui) with huG | huB
    · exact Finset.mem_union_left _ (Finset.mem_filter.mp huG).1
    · rw [mem_bottomJobsIn] at huB
      exact Finset.mem_union_right _ (mem_bottomJobs.mpr ⟨huB.1, i, huB.2⟩)
  have hG_agree : ∀ g ∈ G, comb.2 g = σ g := by
    intro g hg
    dsimp only [comb, combineSubschedules]
    rw [fixedSegIdx_of_mem_guess hg]
    exact hsub_agree _ g hg (P.seg_findSeg_contains (hval.guess_feasible.slot_mem g hg))
  have hseg_cont : ∀ u ∈ comb.1, (P.seg (fixedSegIdx prec P G σ u)).contains (comb.2 u) := by
    intro u hu
    obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu
    have hi := hmem_idx i u hui
    dsimp only [comb, combineSubschedules]
    rw [hi]
    exact (hsub_feas i).slot_mem u hui
  have hfeas : IsFeasibleOn m prec I comb.1 comb.2 := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      have hc := hseg_cont u hu
      have hb := P.seg_bounds (fixedSegIdx prec P G σ u)
      exact ⟨hb.1.trans hc.1, lt_of_lt_of_le hc.2 hb.2⟩
    · intro u hu v hv huv
      have hle := fixedSegIdx_le_of_prec htrans hval (hcomb_sub hu) (hcomb_sub hv) huv
      rcases eq_or_lt_of_le hle with heq | hlt
      · obtain ⟨iu, _, hiu⟩ := Finset.mem_biUnion.mp hu
        obtain ⟨iv, _, hiv⟩ := Finset.mem_biUnion.mp hv
        have hiu_eq := hmem_idx iu u hiu
        have hiv_eq := hmem_idx iv v hiv
        have hi_eq : iu = iv := hiu_eq.symm.trans (Fin.ext heq |>.trans hiv_eq)
        subst hi_eq
        dsimp only [comb, combineSubschedules]
        rw [hiu_eq, hiv_eq]
        exact (hsub_feas iu).prec_le u hiu v hiv huv
      · have hu_c := hseg_cont u hu
        have hv_c := hseg_cont v hv
        have hgap := P.seg_hi_le_seg_lo hlt
        rw [TimeInterval.contains_iff] at hu_c hv_c
        omega
    · intro τ
      by_cases hτ : I.contains τ
      · obtain ⟨i₀, hi₀, _⟩ := P.existsUnique_seg_contains hτ
        have hfilt_sub : (comb.1.filter fun u => comb.2 u = τ) ⊆
            ((subRes i₀).1.filter fun u => (subRes i₀).2 u = τ) := by
          intro u hu
          rw [Finset.mem_filter] at hu ⊢
          obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu.1
          have hi := hmem_idx i u hui
          have hcu : (P.seg i).contains τ := by
            have := hseg_cont u hu.1
            rw [hu.2, hi] at this
            exact this
          have hi_eq : i = i₀ := (P.existsUnique_seg_contains hτ).unique hcu hi₀
          subst hi_eq
          refine ⟨hui, ?_⟩
          have h2 := hu.2
          dsimp only [comb, combineSubschedules] at h2
          rwa [hi] at h2
        exact (Finset.card_le_card hfilt_sub).trans ((hsub_feas i₀).card_le τ)
      · have hemp : (comb.1.filter fun u => comb.2 u = τ) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro u hu heq
          have hc := hseg_cont u hu
          have hb := P.seg_bounds (fixedSegIdx prec P G σ u)
          exact hτ ⟨hb.1.trans (heq ▸ hc.1), lt_of_lt_of_le (heq ▸ hc.2) hb.2⟩
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le m
  have hcard : #comb.1 = ∑ i : Fin P.numSegs, #(subRes i).1 :=
    Finset.card_biUnion fun i₁ _ i₂ _ hne => hsub_disj hne
  exact ⟨hG_sub, hcomb_sub, hG_agree, hseg_cont, hfeas, hcard⟩

end CombineSubschedules

/-! ### Recursive QPTAS algorithm (Section 2, `main.tex:285-400`) -/

section Algorithm

/-- Decidable check for `IsValidGuess m prec I G σ Jbar` (assuming `I.lo ≤ I.hi`). -/
def checkValidGuess {J : Type*} [DecidableEq J] (m : ℕ) (prec : J → J → Prop) [DecidableRel prec]
    (I : TimeInterval) (G : Finset J) (σ : J → ℕ) (Jbar : Finset J) : Bool :=
  decide (∀ g ∈ G, I.contains (σ g)) &&
  decide (∀ u ∈ G, ∀ v ∈ G, prec u v → σ u + 1 ≤ σ v) &&
  decide (∀ t ∈ I.toFinset, #(G.filter fun g => σ g = t) ≤ m) &&
  decide (∀ j ∈ Jbar \ G, earliestSlot prec I G σ j < latestSlot prec I G σ j)

/-- `checkValidGuess` is equivalent to `IsValidGuess` whenever `0 ≤ m` (every slot outside `I`
has 0 jobs of `G` when every `g ∈ G` satisfies `I.contains (σ g)`). -/
theorem checkValidGuess_eq_true_iff {J : Type*} [DecidableEq J] {m : ℕ}
    {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {G Jbar : Finset J} {σ : J → ℕ} :
    checkValidGuess m prec I G σ Jbar = true ↔ IsValidGuess m prec I G σ Jbar := by
  simp only [checkValidGuess, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hslot, hprec⟩, hcap⟩, hwin⟩
    refine ⟨⟨hslot, hprec, fun t => ?_⟩, hwin⟩
    by_cases ht : I.contains t
    · exact hcap t (TimeInterval.mem_toFinset.mpr ht)
    · have hemp : (G.filter fun g => σ g = t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro g hg heq
        exact ht (heq ▸ hslot g hg)
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le m
  · intro hv
    exact ⟨⟨⟨hv.guess_feasible.slot_mem, hv.guess_feasible.prec_le⟩,
      fun t _ => hv.guess_feasible.card_le t⟩, hv.window_nonempty⟩

/-- Evaluate a single candidate guess `(G_add, σ_add, P)` given the recursive subresults
`subRes : Fin P.numSegs → Finset J × (J → ℕ)`: combines subschedules and schedules `topJobs`
via `edfRun`. -/
def evalGuessWith {J : Type*} [LinearOrder J] (m : ℕ) (prec : J → J → Prop) [DecidableRel prec]
    {I : TimeInterval} (P : IntervalPartition I) (G : Finset J) (σ : J → ℕ) (Jbar : Finset J)
    (subRes : Fin P.numSegs → Finset J × (J → ℕ)) : Finset J × (J → ℕ) :=
  let comb := combineSubschedules prec P G σ subRes
  let topSet := topJobs prec P G σ Jbar
  let busy := fun τ => #(comb.1.filter fun u => comb.2 u = τ)
  let r := releaseDate prec P G σ Jbar
  let d := deadline prec P G σ Jbar
  let edf := edfRun m prec busy topSet r d I
  (comb.1 ∪ edf.1, fun j => if j ∈ comb.1 then comb.2 j else edf.2 j)

/-- The scheduled job set of `evalGuessWith` is the union of the combined subschedules and the
EDF-scheduled top jobs. -/
theorem evalGuessWith_fst {J : Type*} [LinearOrder J] (m : ℕ) (prec : J → J → Prop)
    [DecidableRel prec] {I : TimeInterval} (P : IntervalPartition I) (G : Finset J)
    (σ : J → ℕ) (Jbar : Finset J) (subRes : Fin P.numSegs → Finset J × (J → ℕ)) :
    (evalGuessWith m prec P G σ Jbar subRes).1 =
      (combineSubschedules prec P G σ subRes).1 ∪
        (edfRun m prec (fun τ => #((combineSubschedules prec P G σ subRes).1.filter fun u =>
          (combineSubschedules prec P G σ subRes).2 u = τ))
          (topJobs prec P G σ Jbar)
          (releaseDate prec P G σ Jbar) (deadline prec P G σ Jbar) I).1 :=
  by rfl

/-- Pick the best partial schedule (maximizing `#sched`) from a list of candidates, starting
with fallback `init`. -/
def pickBest {J : Type*} (init : Finset J × (J → ℕ)) :
    List (Finset J × (J → ℕ)) → Finset J × (J → ℕ)
  | [] => init
  | c :: rest =>
    let best := pickBest init rest
    if best.1.card < c.1.card then c else best

/-- `pickBest` satisfies any property preserved by `init` and all candidates, and maximizes
cardinality over `init :: cands`. -/
theorem pickBest_spec {J : Type*} {P : Finset J × (J → ℕ) → Prop}
    {init : Finset J × (J → ℕ)} {cands : List (Finset J × (J → ℕ))}
    (hinit : P init) (hcands : ∀ c ∈ cands, P c) :
    P (pickBest init cands) ∧
    init.1.card ≤ (pickBest init cands).1.card ∧
    ∀ c ∈ cands, c.1.card ≤ (pickBest init cands).1.card := by
  induction cands with
  | nil => exact ⟨hinit, le_rfl, by simp⟩
  | cons c rest ih =>
    obtain ⟨hP, hI, hR⟩ := ih (fun x hx => hcands x (List.mem_cons_of_mem c hx))
    simp only [pickBest]
    split_ifs with hlt
    · refine ⟨hcands c List.mem_cons_self, hI.trans hlt.le, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact le_rfl
      · exact (hR x hxr).trans hlt.le
    · refine ⟨hP, hI, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · omega
      · exact hR x hxr

/-- Candidate list evaluated at a recursive step of `solveRec`. -/
private def solveRecCands {J : Type*} [LinearOrder J] (m : ℕ) (prec : J → J → Prop)
    [DecidableRel prec] (k : ℕ) (I : TimeInterval) (G_in : Finset J) (σ_in : J → ℕ)
    (J_bottom : Finset J)
    (recurse : TimeInterval → Finset J → (J → ℕ) → Finset J → Finset J × (J → ℕ)) :
    List (Finset J × (J → ℕ)) :=
  (allAssignLists (J_bottom.sort (· ≤ ·)) (I.toFinset.sort (· ≤ ·)) k).flatMap fun al =>
    let (G_add, σ_add) := assignToFinset al
    let G := G_in ∪ G_add
    let σ := fun j => if j ∈ G_in then σ_in j else σ_add j
    if checkValidGuess m prec I G σ (G_in ∪ J_bottom) then
      (allPartitionLists I k).filterMap fun pts =>
        (toPartition? I pts).map fun (P : IntervalPartition I) =>
          let subRes : Fin P.numSegs → Finset J × (J → ℕ) := fun i =>
            let seg := P.seg i
            let Gi := G.filter fun g => seg.contains (σ g)
            let Bi := bottomJobsIn prec P G σ (G_in ∪ J_bottom) i
            recurse seg Gi σ Bi
          evalGuessWith m prec P G σ (G_in ∪ J_bottom) subRes
    else []

/-- **Section 2 Recursive Algorithm (`main.tex:285-385`)**:
Given machine count `m`, precedence `prec`, guess budget `k`, remaining fuel `fuel`,
interval `I`, inherited guessed jobs `(G_in, σ_in)`, and remaining bottom jobs `J_bottom`:
- At `fuel = 0` (depth cap hit): discard all of `J_bottom` and keep `(G_in, σ_in)`.
- At `I.len ≤ 1` (base case `|I| = 1`): schedule as many ready jobs of `J_bottom` as fit in `I`
  via `edfRun` without recursing further.
- Otherwise (`fuel = d + 1` and `1 < I.len`): enumerate all candidate guesses `(G_add, σ_add, P)`
  with `#G_add ≤ k` and `P` a `max 1 k`-interval partition of `I`, recurse on each segment,
  schedule `topJobs` via `edfRun`, and return the feasible schedule maximizing `#sched`
  (minimizing `#J_disc`). -/
def solveRec {J : Type*} [LinearOrder J] (m : ℕ) (prec : J → J → Prop) [DecidableRel prec]
    (k : ℕ) : ℕ → TimeInterval → Finset J → (J → ℕ) → Finset J → Finset J × (J → ℕ)
  | 0, _, G_in, σ_in, _ => (G_in, σ_in)
  | fuel + 1, I, G_in, σ_in, J_bottom =>
    if I.len ≤ 1 then
      let busy := fun τ => #(G_in.filter fun g => σ_in g = τ)
      let J_free := J_bottom.filter fun j => ∀ g ∈ G_in, ¬ prec g j ∧ ¬ prec j g
      let edf := edfRun m prec busy J_free (fun _ => I.lo) (fun _ => I.hi) I
      (G_in ∪ edf.1, fun j => if j ∈ G_in then σ_in j else edf.2 j)
    else
      pickBest (G_in, σ_in)
        (solveRecCands m prec k I G_in σ_in J_bottom (solveRec m prec k fuel))

/-- Feasibility and guessed-job preservation invariant for `solveRec`. -/
theorem solveRec_spec {J : Type*} [LinearOrder J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] (hord : IsStrictOrder J prec) (k : ℕ) :
    ∀ (fuel : ℕ) (I : TimeInterval) (G_in : Finset J) (σ_in : J → ℕ) (J_bottom : Finset J),
      I.lo ≤ I.hi → Disjoint G_in J_bottom → IsFeasibleOn m prec I G_in σ_in →
      let res := solveRec m prec k fuel I G_in σ_in J_bottom
      G_in ⊆ res.1 ∧ res.1 ⊆ G_in ∪ J_bottom ∧
      (∀ g ∈ G_in, res.2 g = σ_in g) ∧
      IsFeasibleOn m prec I res.1 res.2
  | 0, I, G_in, σ_in, J_bottom, _, _, hGfeas =>
    ⟨Finset.Subset.refl G_in, Finset.subset_union_left, fun _ _ => rfl, hGfeas⟩
  | fuel + 1, I, G_in, σ_in, J_bottom, hI, hdisj, hGfeas => by
    unfold solveRec
    split_ifs with hlen1
    · -- Base case `I.len ≤ 1`
      set busy := fun τ => #(G_in.filter fun g => σ_in g = τ)
      set J_free := J_bottom.filter fun j => ∀ g ∈ G_in, ¬ prec g j ∧ ¬ prec j g
      set edf := edfRun m prec busy J_free (fun _ => I.lo) (fun _ => I.hi) I
      have hinv := edfRun_inv (m := m) (prec := prec) (busy := busy)
        (fun τ => hGfeas.card_le τ) (topSet := J_free) (r := fun _ => I.lo)
        (d := fun _ => I.hi) hI
      have hfree_sub : J_free ⊆ J_bottom := Finset.filter_subset _ _
      have hdisjE : Disjoint G_in edf.1 := hdisj.mono_right (hinv.sub_top.trans hfree_sub)
      refine ⟨Finset.subset_union_left,
        Finset.union_subset_union_right (hinv.sub_top.trans hfree_sub),
        fun g hg => by simp [hg], ⟨?_, ?_, ?_⟩⟩
      · intro j hj
        rcases Finset.mem_union.mp hj with hjG | hjE
        · simp only [hjG, ↓reduceIte]; exact hGfeas.slot_mem j hjG
        · have hjnotG : j ∉ G_in := Finset.disjoint_right.mp hdisjE hjE
          simp only [hjnotG, ↓reduceIte]
          have hr := hinv.slot_range j hjE
          exact ⟨hr.1, hr.2.1⟩
      · intro u hu v hv huv
        rcases Finset.mem_union.mp hu with huG | huE
        · rcases Finset.mem_union.mp hv with hvG | hvE
          · simp only [huG, hvG, ↓reduceIte]; exact hGfeas.prec_le u huG v hvG huv
          · exact False.elim (((Finset.mem_filter.mp (hinv.sub_top hvE)).2 u huG).1 huv)
        · rcases Finset.mem_union.mp hv with hvG | hvE
          · exact False.elim (((Finset.mem_filter.mp (hinv.sub_top huE)).2 v hvG).2 huv)
          · have hunotG : u ∉ G_in := Finset.disjoint_right.mp hdisjE huE
            have hvnotG : v ∉ G_in := Finset.disjoint_right.mp hdisjE hvE
            simp only [hunotG, hvnotG, ↓reduceIte]
            rcases hinv.pred_done u (hinv.sub_top huE) v hvE huv with ⟨_, hlt⟩ | hdu
            · omega
            · have hv_lt := (hinv.slot_range v hvE).2.1
              omega
      · intro τ
        have hsplit : ((G_in ∪ edf.1).filter fun j =>
            (if j ∈ G_in then σ_in j else edf.2 j) = τ) =
            (G_in.filter fun j => σ_in j = τ) ∪ (edf.1.filter fun j => edf.2 j = τ) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hjG | hjE, heq⟩
            · simp only [hjG, ↓reduceIte] at heq; exact Or.inl ⟨hjG, heq⟩
            · have hjnotG : j ∉ G_in := Finset.disjoint_right.mp hdisjE hjE
              simp only [hjnotG, ↓reduceIte] at heq; exact Or.inr ⟨hjE, heq⟩
          · rintro (⟨hjG, heq⟩ | ⟨hjE, heq⟩)
            · exact ⟨Or.inl hjG, by simp [hjG, heq]⟩
            · have hjnotG : j ∉ G_in := Finset.disjoint_right.mp hdisjE hjE
              exact ⟨Or.inr hjE, by simp [hjnotG, heq]⟩
        have hdisj_f := hdisjE.mono
          (Finset.filter_subset (fun j => σ_in j = τ) G_in)
          (Finset.filter_subset (fun j => edf.2 j = τ) edf.1)
        rw [hsplit, Finset.card_union_of_disjoint hdisj_f]
        exact hinv.cap_le τ
    · -- Recursive case `1 < I.len`
      set cands := solveRecCands m prec k I G_in σ_in J_bottom (solveRec m prec k fuel)
      have hgood : ∀ c ∈ cands,
          G_in ⊆ c.1 ∧ c.1 ⊆ G_in ∪ J_bottom ∧
          (∀ g ∈ G_in, c.2 g = σ_in g) ∧ IsFeasibleOn m prec I c.1 c.2 := by
        intro c hc
        simp only [cands, solveRecCands, List.mem_flatMap] at hc
        obtain ⟨al, hal, hcin⟩ := hc
        split_ifs at hcin with hvalid
        · obtain ⟨pts, _, hsome⟩ := List.mem_filterMap.mp hcin
          cases htp : toPartition? I pts with
          | none => simp [htp] at hsome
          | some P =>
            simp only [htp, Option.map_some, Option.some.injEq] at hsome
            subst hsome
            have hv : IsValidGuess m prec I (G_in ∪ (assignToFinset al).1)
                (fun j => if j ∈ G_in then σ_in j else (assignToFinset al).2 j)
                (G_in ∪ J_bottom) := checkValidGuess_eq_true_iff.mp hvalid
            set G_add := (assignToFinset al).1
            set σ_add := (assignToFinset al).2
            set G := G_in ∪ G_add
            set σ := fun j => if j ∈ G_in then σ_in j else σ_add j
            have hGadd_sub : G_add ⊆ J_bottom := by
              intro g hg
              have hgL : g ∈ al.map Prod.fst := List.mem_toFinset.mp hg
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hgL
              exact (Finset.mem_sort (· ≤ ·)).mp (mem_allAssignLists_subset hal p hp).1
            set subRes : Fin P.numSegs → Finset J × (J → ℕ) := fun i =>
              solveRec m prec k fuel (P.seg i)
                (G.filter fun g => (P.seg i).contains (σ g)) σ
                (bottomJobsIn prec P G σ (G_in ∪ J_bottom) i)
            have hsub_ih : ∀ i : Fin P.numSegs,
                (G.filter fun g => (P.seg i).contains (σ g)) ⊆ (subRes i).1 ∧
                (subRes i).1 ⊆ (G.filter fun g => (P.seg i).contains (σ g)) ∪
                  bottomJobsIn prec P G σ (G_in ∪ J_bottom) i ∧
                (∀ g ∈ G, (P.seg i).contains (σ g) → (subRes i).2 g = σ g) ∧
                IsFeasibleOn m prec (P.seg i) (subRes i).1 (subRes i).2 := by
              intro i
              have hdisj_i : Disjoint (G.filter fun g => (P.seg i).contains (σ g))
                  (bottomJobsIn prec P G σ (G_in ∪ J_bottom) i) := by
                rw [Finset.disjoint_left]
                intro u huG huB
                exact (Finset.mem_sdiff.mp (mem_bottomJobsIn.mp huB).1).2
                  (Finset.mem_filter.mp huG).1
              have hfeas_i : IsFeasibleOn m prec (P.seg i)
                  (G.filter fun g => (P.seg i).contains (σ g)) σ :=
                ⟨fun g hg => (Finset.mem_filter.mp hg).2,
                 fun u hu v hv' huv => hv.guess_feasible.prec_le u (Finset.mem_filter.mp hu).1
                   v (Finset.mem_filter.mp hv').1 huv,
                 fun t => (Finset.card_le_card (Finset.filter_subset_filter _
                   (Finset.filter_subset _ _))).trans (hv.guess_feasible.card_le t)⟩
              have hres := solveRec_spec hord k fuel (P.seg i)
                (G.filter fun g => (P.seg i).contains (σ g)) σ
                (bottomJobsIn prec P G σ (G_in ∪ J_bottom) i)
                (P.seg_lo_le_hi i) hdisj_i hfeas_i
              exact ⟨hres.1, hres.2.1,
                fun g hg hcont => hres.2.2.1 g (Finset.mem_filter.mpr ⟨hg, hcont⟩),
                hres.2.2.2⟩
            obtain ⟨hGsub_c, hcomb_sub, hGagree_c, hseg_c, hfeas_c, _⟩ :=
              combineSubschedules_spec hord.toIsTrans hv
                (fun i => (hsub_ih i).1) (fun i => (hsub_ih i).2.1)
                (fun i => (hsub_ih i).2.2.1) (fun i => (hsub_ih i).2.2.2)
            obtain ⟨hdisj_ce, hfeas_all⟩ :=
              isFeasibleOn_combine_edfRun hI hcomb_sub hfeas_c hseg_c
            have hinv_e := edfRun_inv (m := m) (prec := prec)
              (busy := fun τ => #((combineSubschedules prec P G σ subRes).1.filter
                fun u => (combineSubschedules prec P G σ subRes).2 u = τ))
              (fun τ => hfeas_c.card_le τ)
              (topSet := topJobs prec P G σ (G_in ∪ J_bottom))
              (r := releaseDate prec P G σ (G_in ∪ J_bottom))
              (d := deadline prec P G σ (G_in ∪ J_bottom)) hI
            refine ⟨Finset.subset_union_left.trans (hGsub_c.trans Finset.subset_union_left),
              ?_, ?_, hfeas_all⟩
            · refine Finset.union_subset ?_ ?_
              · exact hcomb_sub.trans (Finset.union_subset
                  (Finset.union_subset Finset.subset_union_left
                    (hGadd_sub.trans Finset.subset_union_right))
                  (fun u hu => (Finset.mem_sdiff.mp (mem_bottomJobs.mp hu).1).1))
              · exact hinv_e.sub_top.trans
                  (fun u hu => (Finset.mem_sdiff.mp (mem_topJobs.mp hu).1).1)
            · intro g hg
              have hgC : g ∈ (combineSubschedules prec P G σ subRes).1 :=
                hGsub_c (Finset.mem_union_left _ hg)
              dsimp only [evalGuessWith]
              simp only [hgC, ↓reduceIte]
              have h1 := hGagree_c g (Finset.mem_union_left _ hg)
              simpa [σ, hg] using h1
        · simp at hcin
      exact (pickBest_spec ⟨Finset.Subset.refl G_in, Finset.subset_union_left,
        fun _ _ => rfl, hGfeas⟩ hgood).1

end Algorithm

/-! ### Slot congruence, partition padding invariance, and optimality of `solveRec` -/

section Optimality

private theorem pickBest_congr_init {J : Type*} {init₁ init₂ : Finset J × (J → ℕ)}
    (h1 : init₁.1 = init₂.1) (h2 : ∀ j ∈ init₁.1, init₁.2 j = init₂.2 j)
    (cands : List (Finset J × (J → ℕ))) :
    (pickBest init₁ cands).1 = (pickBest init₂ cands).1 ∧
    ∀ j ∈ (pickBest init₁ cands).1, (pickBest init₁ cands).2 j = (pickBest init₂ cands).2 j := by
  induction cands with
  | nil => exact ⟨h1, h2⟩
  | cons c rest ih =>
    simp only [pickBest, ih.1]
    split_ifs
    · exact ⟨rfl, fun _ _ => rfl⟩
    · exact ih

/-- `solveRec` depends on `σ_in` only on `G_in`. -/
theorem solveRec_congr_σ {J : Type*} [LinearOrder J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] (k fuel : ℕ) (I : TimeInterval) (G_in : Finset J)
    {σ₁ σ₂ : J → ℕ} (hσ : ∀ g ∈ G_in, σ₁ g = σ₂ g) (J_bottom : Finset J) :
    (solveRec m prec k fuel I G_in σ₁ J_bottom).1 =
      (solveRec m prec k fuel I G_in σ₂ J_bottom).1 ∧
    ∀ j ∈ (solveRec m prec k fuel I G_in σ₁ J_bottom).1,
      (solveRec m prec k fuel I G_in σ₁ J_bottom).2 j =
        (solveRec m prec k fuel I G_in σ₂ J_bottom).2 j := by
  cases fuel with
  | zero => exact ⟨rfl, hσ⟩
  | succ fuel =>
    unfold solveRec
    split_ifs with hlen1
    · have hbusy : (fun τ => #(G_in.filter fun g => σ₁ g = τ)) =
          (fun τ => #(G_in.filter fun g => σ₂ g = τ)) := by
        funext τ
        congr 1
        exact Finset.filter_congr fun g hg => by rw [hσ g hg]
      rw [hbusy]
      refine ⟨rfl, fun j hj => ?_⟩
      by_cases hjG : j ∈ G_in
      · simp [hjG, hσ j hjG]
      · simp [hjG]
    · have hcands : ∀ al : List (J × ℕ),
          (fun j => if j ∈ G_in then σ₁ j else (assignToFinset al).2 j) =
          (fun j => if j ∈ G_in then σ₂ j else (assignToFinset al).2 j) := by
        intro al; funext j; split_ifs with hjG
        · exact hσ j hjG
        · rfl
      have hlist :
          solveRecCands m prec k I G_in σ₁ J_bottom (solveRec m prec k fuel) =
          solveRecCands m prec k I G_in σ₂ J_bottom (solveRec m prec k fuel) := by
        unfold solveRecCands
        congr 1; funext al
        have hpt : ∀ x, (if x ∈ G_in then σ₁ x else (assignToFinset al).2 x) =
            (if x ∈ G_in then σ₂ x else (assignToFinset al).2 x) := fun x => congrFun (hcands al) x
        simp only [hpt]
      rw [hlist]
      exact pickBest_congr_init (init₁ := (G_in, σ₁)) (init₂ := (G_in, σ₂)) rfl hσ _

/-- `evalGuessWith` depends on `σ` only on `G` and on `subRes i` only via `(subRes i).1` and
`(subRes i).2` on `(subRes i).1`. -/
theorem evalGuessWith_congr {J : Type*} [LinearOrder J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] {I : TimeInterval} {P : IntervalPartition I}
    {G Jbar : Finset J} {σ₁ σ₂ : J → ℕ}
    (hσ : ∀ g ∈ G, σ₁ g = σ₂ g)
    {sub₁ sub₂ : Fin P.numSegs → Finset J × (J → ℕ)}
    (hsub_range : ∀ i, (sub₁ i).1 ⊆
      (G.filter fun g => (P.seg i).contains (σ₁ g)) ∪ bottomJobsIn prec P G σ₁ Jbar i)
    (hval : IsValidGuess m prec I G σ₁ Jbar)
    (hsub1 : ∀ i, (sub₁ i).1 = (sub₂ i).1)
    (hsub2 : ∀ i, ∀ u ∈ (sub₁ i).1, (sub₁ i).2 u = (sub₂ i).2 u) :
    (evalGuessWith m prec P G σ₁ Jbar sub₁).1 =
      (evalGuessWith m prec P G σ₂ Jbar sub₂).1 := by
  have hcomb1 : (combineSubschedules prec P G σ₁ sub₁).1 =
      (combineSubschedules prec P G σ₂ sub₂).1 := by
    unfold combineSubschedules
    exact Finset.biUnion_congr rfl fun i _ => hsub1 i
  have hcomb2 : ∀ u ∈ (combineSubschedules prec P G σ₁ sub₁).1,
      (combineSubschedules prec P G σ₁ sub₁).2 u =
        (combineSubschedules prec P G σ₂ sub₂).2 u := by
    intro u hu
    obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu
    have hidx : fixedSegIdx prec P G σ₁ u = i := by
      rcases Finset.mem_union.mp (hsub_range i hui) with huG | huB
      · rw [Finset.mem_filter] at huG
        rw [fixedSegIdx_of_mem_guess huG.1]
        exact P.findSeg_eq_of_contains huG.2
      · exact fixedSegIdx_of_mem_bottomIn hval huB
    dsimp only [combineSubschedules]
    rw [← fixedSegIdx_congr hσ, hidx]
    exact hsub2 i u hui
  have hbusy : (fun τ => #((combineSubschedules prec P G σ₁ sub₁).1.filter
      fun u => (combineSubschedules prec P G σ₁ sub₁).2 u = τ)) =
      (fun τ => #((combineSubschedules prec P G σ₂ sub₂).1.filter
      fun u => (combineSubschedules prec P G σ₂ sub₂).2 u = τ)) := by
    funext τ
    congr 1
    rw [← hcomb1]
    exact Finset.filter_congr fun u hu => by rw [hcomb2 u hu]
  have hr : releaseDate prec P G σ₁ Jbar = releaseDate prec P G σ₂ Jbar :=
    funext fun j => releaseDate_congr hσ j
  have hd : deadline prec P G σ₁ Jbar = deadline prec P G σ₂ Jbar :=
    funext fun j => deadline_congr hσ j
  dsimp only [evalGuessWith]
  rw [hbusy, hcomb1, topJobs_congr hσ, hr, hd]

/-- For `i < P.numSegs`, the `i`-th segment of `padPartition P k hk` equals `P.seg i`. -/
theorem padPartition_seg_lt {I : TimeInterval} (P : IntervalPartition I) (k : ℕ)
    (hk : P.numSegs ≤ max 1 k) (i : Fin P.numSegs) :
    (padPartition P k hk).seg ⟨i.val, lt_of_lt_of_le i.isLt
      (by rw [numSegs_padPartition]; exact hk)⟩ = P.seg i := by
  have hlenP := P.numSegs_add_one
  have hi0 : i.val < P.pts.length := by omega
  have hi1 : i.val + 1 < P.pts.length := by omega
  ext
  · rw [IntervalPartition.seg_lo, IntervalPartition.seg_lo]
    simp only [padPartition, List.getElem_append_left hi0]
  · rw [IntervalPartition.seg_hi, IntervalPartition.seg_hi]
    simp only [padPartition, List.getElem_append_left hi1]

/-- For `i ≥ P.numSegs`, the `i`-th segment of `padPartition P k hk` is the empty interval
`[I.hi, I.hi)`. -/
theorem padPartition_seg_ge {I : TimeInterval} (P : IntervalPartition I) (k : ℕ)
    (hk : P.numSegs ≤ max 1 k) {i : Fin (padPartition P k hk).numSegs}
    (hge : P.numSegs ≤ i.val) :
    (padPartition P k hk).seg i = ⟨I.hi, I.hi⟩ := by
  have hlenP := P.numSegs_add_one
  have hlenQ := (padPartition P k hk).numSegs_add_one
  have hi_lt : i.val < (P.pts ++ List.replicate (max 1 k - P.numSegs) I.hi).length - 1 := by
    have := i.isLt
    change (padPartition P k hk).numSegs + 1 =
      (P.pts ++ List.replicate (max 1 k - P.numSegs) I.hi).length at hlenQ
    omega
  have hlo : (P.pts ++ List.replicate (max 1 k - P.numSegs) I.hi)[i.val]'(by omega) = I.hi := by
    rcases eq_or_lt_of_le hge with heq | hlt
    · have hidx : i.val = P.pts.length - 1 := by omega
      rw [List.getElem_append_left (by omega)]
      convert P.last_eq using 2
    · rw [List.getElem_append_right (by omega), List.getElem_replicate]
  have hhi : (P.pts ++ List.replicate (max 1 k - P.numSegs) I.hi)[i.val + 1]'(by omega) = I.hi := by
    rw [List.getElem_append_right (by omega), List.getElem_replicate]
  ext
  · rw [IntervalPartition.seg_lo]; exact hlo
  · rw [IntervalPartition.seg_hi]; exact hhi

/-- Under a valid guess, padding `P` preserves `bottomJobs`, `topJobs`, `releaseDate`,
`deadline`, and `evalGuessWith` (when padded empty segments have empty subschedules). -/
theorem evalGuessWith_padPartition {J : Type*} [LinearOrder J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] {I : TimeInterval} (P : IntervalPartition I) (k : ℕ)
    (hk : P.numSegs ≤ max 1 k) {G Jbar : Finset J} {σ : J → ℕ}
    (hval : IsValidGuess m prec I G σ Jbar)
    {subP : Fin P.numSegs → Finset J × (J → ℕ)}
    {subQ : Fin (padPartition P k hk).numSegs → Finset J × (J → ℕ)}
    (hsubP_range : ∀ i, (subP i).1 ⊆
      (G.filter fun g => (P.seg i).contains (σ g)) ∪ bottomJobsIn prec P G σ Jbar i)
    (hsub_lt : ∀ i : Fin P.numSegs,
      let iq : Fin (padPartition P k hk).numSegs :=
        ⟨i.val, lt_of_lt_of_le i.isLt (by rw [numSegs_padPartition]; exact hk)⟩
      (subQ iq).1 = (subP i).1 ∧ ∀ u ∈ (subP i).1, (subQ iq).2 u = (subP i).2 u)
    (hsub_ge : ∀ i : Fin (padPartition P k hk).numSegs, P.numSegs ≤ i.val → (subQ i).1 = ∅) :
    (evalGuessWith m prec (padPartition P k hk) G σ Jbar subQ).1 =
      (evalGuessWith m prec P G σ Jbar subP).1 := by
  let Q := padPartition P k hk
  have hQns : Q.numSegs = max 1 k := numSegs_padPartition P k hk
  have hbot : bottomJobs prec Q G σ Jbar = bottomJobs prec P G σ Jbar := by
    ext j
    simp only [mem_bottomJobs]
    constructor
    · rintro ⟨hj, iq, hfq⟩
      by_cases hlt : iq.val < P.numSegs
      · refine ⟨hj, ⟨iq.val, hlt⟩, ?_⟩
        rwa [← padPartition_seg_lt P k hk ⟨iq.val, hlt⟩]
      · have hge : P.numSegs ≤ iq.val := by omega
        have hseg := padPartition_seg_ge P k hk hge
        rw [hseg] at hfq
        exact absurd hfq (not_isForcedInto_empty le_rfl)
    · rintro ⟨hj, ip, hfp⟩
      refine ⟨hj, ⟨ip.val, lt_of_lt_of_le ip.isLt (by omega)⟩, ?_⟩
      rwa [padPartition_seg_lt P k hk ip]
  have htop : topJobs prec Q G σ Jbar = topJobs prec P G σ Jbar := by
    ext j
    simp only [mem_topJobs, hbot]
  have hseg_fixed : ∀ u ∈ G ∪ bottomJobs prec P G σ Jbar,
      (fixedSegIdx prec Q G σ u).val = (fixedSegIdx prec P G σ u).val ∧
      Q.seg (fixedSegIdx prec Q G σ u) = P.seg (fixedSegIdx prec P G σ u) := by
    intro u hu
    rcases Finset.mem_union.mp hu with huG | huB
    · have hcontP := P.seg_findSeg_contains (hval.guess_feasible.slot_mem u huG)
      set ip := P.findSeg (σ u)
      set iq : Fin Q.numSegs := ⟨ip.val, lt_of_lt_of_le ip.isLt (by omega)⟩
      have hseg_eq : Q.seg iq = P.seg ip := padPartition_seg_lt P k hk ip
      have hfindQ : Q.findSeg (σ u) = iq := Q.findSeg_eq_of_contains (hseg_eq.symm ▸ hcontP)
      rw [fixedSegIdx_of_mem_guess huG, fixedSegIdx_of_mem_guess huG, hfindQ]
      exact ⟨rfl, hseg_eq⟩
    · obtain ⟨hu_sdiff, ip, hfp⟩ := mem_bottomJobs.mp huB
      set iq : Fin Q.numSegs := ⟨ip.val, lt_of_lt_of_le ip.isLt (by omega)⟩
      have hseg_eq : Q.seg iq = P.seg ip := padPartition_seg_lt P k hk ip
      have hfQ : isForcedInto prec I G σ u (Q.seg iq) := hseg_eq.symm ▸ hfp
      have hidxP : fixedSegIdx prec P G σ u = ip :=
        fixedSegIdx_of_mem_bottomIn hval (mem_bottomJobsIn.mpr ⟨hu_sdiff, hfp⟩)
      have hidxQ : fixedSegIdx prec Q G σ u = iq :=
        fixedSegIdx_of_mem_bottomIn hval (mem_bottomJobsIn.mpr ⟨hu_sdiff, hfQ⟩)
      rw [hidxP, hidxQ]
      exact ⟨rfl, hseg_eq⟩
  have hr : releaseDate prec Q G σ Jbar = releaseDate prec P G σ Jbar := by
    funext j
    apply le_antisymm
    · rw [releaseDate_le_iff]
      refine ⟨(releaseDate_bounds P G Jbar σ j).1, fun u hu huj => ?_⟩
      rw [hbot] at hu
      rw [(hseg_fixed u hu).2]
      exact (releaseDate_le_iff (prec := prec)).mp le_rfl |>.2 u hu huj
    · rw [releaseDate_le_iff]
      refine ⟨(releaseDate_bounds Q G Jbar σ j).1, fun u hu huj => ?_⟩
      rw [← (hseg_fixed u hu).2]
      exact (releaseDate_le_iff (prec := prec)).mp le_rfl |>.2 u (by rwa [hbot]) huj
  have hd : deadline prec Q G σ Jbar = deadline prec P G σ Jbar := by
    funext j
    apply le_antisymm
    · rw [le_deadline_iff]
      refine ⟨(deadline_bounds Q G Jbar σ j).2, fun w hw hjw => ?_⟩
      rw [← (hseg_fixed w hw).2]
      exact (le_deadline_iff (prec := prec)).mp le_rfl |>.2 w (by rwa [hbot]) hjw
    · rw [le_deadline_iff]
      refine ⟨(deadline_bounds P G Jbar σ j).2, fun w hw hjw => ?_⟩
      rw [hbot] at hw
      rw [(hseg_fixed w hw).2]
      exact (le_deadline_iff (prec := prec)).mp le_rfl |>.2 w hw hjw
  have hcomb1 : (combineSubschedules prec Q G σ subQ).1 =
      (combineSubschedules prec P G σ subP).1 := by
    ext u
    simp only [combineSubschedules, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨iq, huq⟩
      by_cases hlt : iq.val < P.numSegs
      · refine ⟨⟨iq.val, hlt⟩, ?_⟩
        have hEq := (hsub_lt ⟨iq.val, hlt⟩).1
        have hiq_eq : iq = ⟨iq.val, lt_of_lt_of_le hlt (by rw [numSegs_padPartition]; exact hk)⟩ :=
          Fin.ext rfl
        rw [hiq_eq, hEq] at huq
        exact huq
      · have hemp : (subQ iq).1 = ∅ := hsub_ge iq (by omega)
        rw [hemp] at huq
        simp at huq
    · rintro ⟨ip, hup⟩
      refine ⟨⟨ip.val, lt_of_lt_of_le ip.isLt (by rw [numSegs_padPartition]; exact hk)⟩, ?_⟩
      rw [(hsub_lt ip).1]
      exact hup
  have hcomb2 : ∀ u ∈ (combineSubschedules prec P G σ subP).1,
      (combineSubschedules prec Q G σ subQ).2 u =
        (combineSubschedules prec P G σ subP).2 u := by
    intro u hu
    obtain ⟨ip, _, hup⟩ := Finset.mem_biUnion.mp hu
    have huGB : u ∈ G ∪ bottomJobs prec P G σ Jbar := by
      rcases Finset.mem_union.mp (hsubP_range ip hup) with huG | huB
      · exact Finset.mem_union_left _ (Finset.mem_filter.mp huG).1
      · rw [mem_bottomJobsIn] at huB
        exact Finset.mem_union_right _ (mem_bottomJobs.mpr ⟨huB.1, ip, huB.2⟩)
    have hidxP : fixedSegIdx prec P G σ u = ip := by
      rcases Finset.mem_union.mp (hsubP_range ip hup) with huG | huB
      · rw [Finset.mem_filter] at huG
        rw [fixedSegIdx_of_mem_guess huG.1]
        exact P.findSeg_eq_of_contains huG.2
      · exact fixedSegIdx_of_mem_bottomIn hval huB
    have hidxQ : fixedSegIdx prec Q G σ u =
        ⟨ip.val, lt_of_lt_of_le ip.isLt (by rw [numSegs_padPartition]; exact hk)⟩ := by
      ext
      rw [(hseg_fixed u huGB).1, hidxP]
    dsimp only [combineSubschedules]
    rw [hidxP, hidxQ]
    exact (hsub_lt ip).2 u hup
  have hbusy : (fun τ => #((combineSubschedules prec Q G σ subQ).1.filter
      fun u => (combineSubschedules prec Q G σ subQ).2 u = τ)) =
      (fun τ => #((combineSubschedules prec P G σ subP).1.filter
      fun u => (combineSubschedules prec P G σ subP).2 u = τ)) := by
    funext τ
    congr 1
    rw [hcomb1]
    exact Finset.filter_congr fun u hu => by rw [hcomb2 u hu]
  dsimp only [evalGuessWith]
  rw [hbusy, hcomb1, htop, hr, hd]

/-- Base-case completeness (`|I| ≤ 1`): if `G_in ∪ J_bottom` admits a feasible schedule on `I`
agreeing with `σ_in` on `G_in`, then `solveRec` with `fuel + 1` schedules every job in
`G_in ∪ J_bottom` (0 discarded). -/
theorem solveRec_base_len_one {J : Type*} [LinearOrder J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] (k fuel : ℕ) {I : TimeInterval} (hI : I.lo ≤ I.hi) (hlen1 : I.len ≤ 1)
    {G_in J_bottom : Finset J} {σ_in sOpt : J → ℕ}
    (hdisj : Disjoint G_in J_bottom)
    (hagree : ∀ g ∈ G_in, sOpt g = σ_in g)
    (hOpt : IsFeasibleOn m prec I (G_in ∪ J_bottom) sOpt) :
    (solveRec m prec k (fuel + 1) I G_in σ_in J_bottom).1 = G_in ∪ J_bottom := by
  unfold solveRec
  simp only [hlen1, ↓reduceIte]
  set busy := fun τ => #(G_in.filter fun g => σ_in g = τ)
  set J_free := J_bottom.filter fun j => ∀ g ∈ G_in, ¬ prec g j ∧ ¬ prec j g
  set edf := edfRun m prec busy J_free (fun _ => I.lo) (fun _ => I.hi) I
  have hbusy : ∀ τ, busy τ ≤ m := fun τ => by
    have hsub : (G_in.filter fun g => σ_in g = τ) ⊆
        ((G_in ∪ J_bottom).filter fun g => sOpt g = τ) := by
      intro g hg
      rw [Finset.mem_filter] at hg ⊢
      exact ⟨Finset.mem_union_left _ hg.1, (hagree g hg.1).trans hg.2⟩
    exact (Finset.card_le_card hsub).trans (hOpt.card_le τ)
  have hinv := edfRun_inv (m := m) (prec := prec) hbusy (topSet := J_free)
    (r := fun _ => I.lo) (d := fun _ => I.hi) hI
  apply Finset.Subset.antisymm
  · exact Finset.union_subset_union_right (hinv.sub_top.trans (Finset.filter_subset _ _))
  · intro j hj
    rcases Finset.mem_union.mp hj with hjG | hjB
    · exact Finset.mem_union_left _ hjG
    · refine Finset.mem_union_right _ ?_
      have hcont := hOpt.slot_mem j (Finset.mem_union_right _ hjB)
      rw [TimeInterval.contains_iff] at hcont
      have hlen_pos : I.lo < I.hi := by omega
      have hhi_eq : I.hi = I.lo + 1 := by
        have := TimeInterval.len_le_iff.mp hlen1; omega
      have hall_slot : ∀ u ∈ G_in ∪ J_bottom, sOpt u = I.lo := fun u hu => by
        have hc := hOpt.slot_mem u hu; rw [TimeInterval.contains_iff] at hc; omega
      have hno_prec : ∀ u ∈ G_in ∪ J_bottom, ∀ v ∈ G_in ∪ J_bottom, ¬ prec u v := by
        intro u hu v hv huv
        have h1 := hOpt.prec_le u hu v hv huv
        rw [hall_slot u hu, hall_slot v hv] at h1
        omega
      have hjFree : j ∈ J_free := Finset.mem_filter.mpr ⟨hjB, fun g hg =>
        ⟨hno_prec g (Finset.mem_union_left _ hg) j (Finset.mem_union_right _ hjB),
         hno_prec j (Finset.mem_union_right _ hjB) g (Finset.mem_union_left _ hg)⟩⟩
      by_contra hjNot
      have hprio := hinv.priority I.lo le_rfl hlen_pos j hjFree (Or.inl hjNot) le_rfl hlen_pos
        (fun u huFree huj => False.elim (hno_prec u
          (Finset.mem_union_right _ (Finset.mem_filter.mp huFree).1) j
          (Finset.mem_union_right _ hjB) huj))
      have hcard_lt : #edf.1 < #J_bottom :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hinv.sub_top.trans (Finset.filter_subset _ _), fun heq => hjNot (heq ▸ hjB)⟩)
      have hbusy_le : busy I.lo ≤ #G_in := Finset.card_filter_le _ _
      have hm_le : m ≤ #G_in + #edf.1 :=
        hprio.symm.le.trans (Nat.add_le_add hbusy_le (Finset.card_filter_le _ _))
      have htot_le : #(G_in ∪ J_bottom) ≤ m := by
        have hfilt : ((G_in ∪ J_bottom).filter fun u => sOpt u = I.lo) = G_in ∪ J_bottom :=
          Finset.filter_true_of_mem hall_slot
        rw [← hfilt]
        exact hOpt.card_le I.lo
      rw [Finset.card_union_of_disjoint hdisj] at htot_le
      omega

/-- Optimality of `solveRec`: for any valid guess `(G_add, σ, P)` with `G_add ⊆ J_bottom`,
`#G_add ≤ k`, `σ` agreeing with `σ_in` on `G_in`, and `P.numSegs ≤ max 1 k`, `solveRec`
schedules at least as many jobs as evaluating `(G_add, σ, P)` with `solveRec` on its segments. -/
theorem card_solveRec_ge_of_guess {J : Type*} [LinearOrder J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] (hord : IsStrictOrder J prec) (k fuel : ℕ)
    {I : TimeInterval} (hI : I.lo ≤ I.hi) (hlen : 1 < I.len)
    {G_in J_bottom G_add : Finset J} {σ_in σ : J → ℕ}
    (hGadd_sub : G_add ⊆ J_bottom) (hGadd_card : #G_add ≤ k)
    (hσ_agree : ∀ g ∈ G_in, σ g = σ_in g)
    (P : IntervalPartition I) (hP : P.numSegs ≤ max 1 k)
    (hval : IsValidGuess m prec I (G_in ∪ G_add) σ (G_in ∪ J_bottom)) :
    let G := G_in ∪ G_add
    let subRes : Fin P.numSegs → Finset J × (J → ℕ) := fun i =>
      solveRec m prec k fuel (P.seg i)
        (G.filter fun g => (P.seg i).contains (σ g)) σ
        (bottomJobsIn prec P G σ (G_in ∪ J_bottom) i)
    #(evalGuessWith m prec P G σ (G_in ∪ J_bottom) subRes).1 ≤
      #(solveRec m prec k (fuel + 1) I G_in σ_in J_bottom).1 := by
  intro G subRes
  obtain ⟨al, hal_mem, hal_set, hal_slot⟩ := exists_assignList (I := I) hGadd_sub hGadd_card
    (fun g hg => hval.guess_feasible.slot_mem g (Finset.mem_union_right _ hg))
  set σ' : J → ℕ := fun j => if j ∈ G_in then σ_in j else (assignToFinset al).2 j
  have hσ'_eq : ∀ g ∈ G, σ' g = σ g := by
    intro g hg
    by_cases hgIn : g ∈ G_in
    · simp only [σ', hgIn, ↓reduceIte]; exact (hσ_agree g hgIn).symm
    · have hgAdd : g ∈ G_add := by
        rcases Finset.mem_union.mp hg with h | h
        · exact absurd h hgIn
        · exact h
      simp only [σ', hgIn, ↓reduceIte]; exact hal_slot g hgAdd
  have hval' : IsValidGuess m prec I G σ' (G_in ∪ J_bottom) :=
    (isValidGuess_congr hσ'_eq).mpr hval
  have hchk' : checkValidGuess m prec I G σ' (G_in ∪ J_bottom) = true :=
    checkValidGuess_eq_true_iff.mpr hval'
  set Q := padPartition P k hP
  have hQmem : Q.pts ∈ allPartitionLists I k := pts_padPartition_mem hI P k hP
  set subResQ' : Fin Q.numSegs → Finset J × (J → ℕ) := fun i =>
    solveRec m prec k fuel (Q.seg i)
      (G.filter fun g => (Q.seg i).contains (σ' g)) σ'
      (bottomJobsIn prec Q G σ' (G_in ∪ J_bottom) i)
  set subResQ : Fin Q.numSegs → Finset J × (J → ℕ) := fun i =>
    solveRec m prec k fuel (Q.seg i)
      (G.filter fun g => (Q.seg i).contains (σ g)) σ
      (bottomJobsIn prec Q G σ (G_in ∪ J_bottom) i)
  have hcand_in : evalGuessWith m prec Q G σ' (G_in ∪ J_bottom) subResQ' ∈
      solveRecCands m prec k I G_in σ_in J_bottom (solveRec m prec k fuel) := by
    unfold solveRecCands
    rw [List.mem_flatMap]
    refine ⟨al, hal_mem, ?_⟩
    simp only [hal_set]
    change evalGuessWith m prec Q G σ' (G_in ∪ J_bottom) subResQ' ∈
      if checkValidGuess m prec I G σ' (G_in ∪ J_bottom) then
        (allPartitionLists I k).filterMap fun pts =>
          (toPartition? I pts).map fun (P : IntervalPartition I) =>
            let subRes : Fin P.numSegs → Finset J × (J → ℕ) := fun i =>
              let seg := P.seg i
              let Gi := G.filter fun g => seg.contains (σ' g)
              let Bi := bottomJobsIn prec P G σ' (G_in ∪ J_bottom) i
              solveRec m prec k fuel seg Gi σ' Bi
            evalGuessWith m prec P G σ' (G_in ∪ J_bottom) subRes
      else []
    simp only [hchk', ↓reduceIte, List.mem_filterMap]
    exact ⟨Q.pts, hQmem, by rw [toPartition?_eq_some Q]; rfl⟩
  have hle_pick : #(evalGuessWith m prec Q G σ' (G_in ∪ J_bottom) subResQ').1 ≤
      #(solveRec m prec k (fuel + 1) I G_in σ_in J_bottom).1 := by
    unfold solveRec
    have hnot : ¬ I.len ≤ 1 := by omega
    simp only [hnot, ↓reduceIte]
    exact (pickBest_spec (P := fun _ => True) trivial (fun _ _ => trivial)).2.2 _ hcand_in
  have hsubQ'_range : ∀ i, (subResQ' i).1 ⊆
      (G.filter fun g => (Q.seg i).contains (σ' g)) ∪
        bottomJobsIn prec Q G σ' (G_in ∪ J_bottom) i := by
    intro i
    have hdisj_i : Disjoint (G.filter fun g => (Q.seg i).contains (σ' g))
        (bottomJobsIn prec Q G σ' (G_in ∪ J_bottom) i) := by
      rw [Finset.disjoint_left]
      intro u huG huB
      exact (Finset.mem_sdiff.mp (mem_bottomJobsIn.mp huB).1).2 (Finset.mem_filter.mp huG).1
    have hfeas_i : IsFeasibleOn m prec (Q.seg i)
        (G.filter fun g => (Q.seg i).contains (σ' g)) σ' :=
      ⟨fun g hg => (Finset.mem_filter.mp hg).2,
       fun u hu v hv' huv => hval'.guess_feasible.prec_le u (Finset.mem_filter.mp hu).1
         v (Finset.mem_filter.mp hv').1 huv,
       fun t => (Finset.card_le_card (Finset.filter_subset_filter _
         (Finset.filter_subset _ _))).trans (hval'.guess_feasible.card_le t)⟩
    exact (solveRec_spec hord k fuel (Q.seg i) _ σ' _ (Q.seg_lo_le_hi i) hdisj_i hfeas_i).2.1
  have hsubQ_congr : ∀ i, (subResQ' i).1 = (subResQ i).1 ∧
      ∀ u ∈ (subResQ' i).1, (subResQ' i).2 u = (subResQ i).2 u := by
    intro i
    have hGi : (G.filter fun g => (Q.seg i).contains (σ' g)) =
        (G.filter fun g => (Q.seg i).contains (σ g)) :=
      Finset.filter_congr fun g hg => by rw [hσ'_eq g hg]
    have hBi : bottomJobsIn prec Q G σ' (G_in ∪ J_bottom) i =
        bottomJobsIn prec Q G σ (G_in ∪ J_bottom) i :=
      bottomJobsIn_congr hσ'_eq i
    dsimp only [subResQ', subResQ]
    rw [hGi, hBi]
    exact solveRec_congr_σ k fuel (Q.seg i) _
      (fun g hg => hσ'_eq g (Finset.mem_filter.mp hg).1) _
  have heq1 : (evalGuessWith m prec Q G σ' (G_in ∪ J_bottom) subResQ').1 =
      (evalGuessWith m prec Q G σ (G_in ∪ J_bottom) subResQ).1 :=
    evalGuessWith_congr hσ'_eq hsubQ'_range hval'
      (fun i => (hsubQ_congr i).1) (fun i => (hsubQ_congr i).2)
  have hsubP_range : ∀ i, (subRes i).1 ⊆
      (G.filter fun g => (P.seg i).contains (σ g)) ∪
        bottomJobsIn prec P G σ (G_in ∪ J_bottom) i := by
    intro i
    have hdisj_i : Disjoint (G.filter fun g => (P.seg i).contains (σ g))
        (bottomJobsIn prec P G σ (G_in ∪ J_bottom) i) := by
      rw [Finset.disjoint_left]
      intro u huG huB
      exact (Finset.mem_sdiff.mp (mem_bottomJobsIn.mp huB).1).2 (Finset.mem_filter.mp huG).1
    have hfeas_i : IsFeasibleOn m prec (P.seg i)
        (G.filter fun g => (P.seg i).contains (σ g)) σ :=
      ⟨fun g hg => (Finset.mem_filter.mp hg).2,
       fun u hu v hv' huv => hval.guess_feasible.prec_le u (Finset.mem_filter.mp hu).1
         v (Finset.mem_filter.mp hv').1 huv,
       fun t => (Finset.card_le_card (Finset.filter_subset_filter _
         (Finset.filter_subset _ _))).trans (hval.guess_feasible.card_le t)⟩
    exact (solveRec_spec hord k fuel (P.seg i) _ σ _ (P.seg_lo_le_hi i) hdisj_i hfeas_i).2.1
  have hsubQ_lt : ∀ i : Fin P.numSegs,
      let iq : Fin Q.numSegs :=
        ⟨i.val, lt_of_lt_of_le i.isLt (by rw [numSegs_padPartition]; exact hP)⟩
      (subResQ iq).1 = (subRes i).1 ∧ ∀ u ∈ (subRes i).1, (subResQ iq).2 u = (subRes i).2 u := by
    intro i
    set iq : Fin Q.numSegs :=
      ⟨i.val, lt_of_lt_of_le i.isLt (by rw [numSegs_padPartition]; exact hP)⟩
    have hseg : Q.seg iq = P.seg i := padPartition_seg_lt P k hP i
    have hBi : bottomJobsIn prec Q G σ (G_in ∪ J_bottom) iq =
        bottomJobsIn prec P G σ (G_in ∪ J_bottom) i := by
      ext j; simp only [mem_bottomJobsIn, hseg]
    have hres_eq : subResQ iq = subRes i := by
      dsimp only [subResQ, subRes]
      rw [hseg, hBi]
    dsimp only
    change (subResQ iq).1 = (subRes i).1 ∧ ∀ u ∈ (subRes i).1, (subResQ iq).2 u = (subRes i).2 u
    rw [hres_eq]
    exact ⟨rfl, fun _ _ => rfl⟩
  have hsubQ_ge : ∀ i : Fin Q.numSegs, P.numSegs ≤ i.val → (subResQ i).1 = ∅ := by
    intro i hge
    have hseg : Q.seg i = ⟨I.hi, I.hi⟩ := padPartition_seg_ge P k hP hge
    have hGi : (G.filter fun g => (Q.seg i).contains (σ g)) = ∅ := by
      rw [hseg, Finset.filter_eq_empty_iff]
      intro g _; simp only [TimeInterval.contains_iff]; omega
    have hBi : bottomJobsIn prec Q G σ (G_in ∪ J_bottom) i = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have hf := (mem_bottomJobsIn.mp hj).2
      rw [hseg] at hf
      exact not_isForcedInto_empty le_rfl hf
    have hsub := (solveRec_spec (m := m) hord k fuel (Q.seg i)
      (G.filter fun g => (Q.seg i).contains (σ g)) σ
      (bottomJobsIn prec Q G σ (G_in ∪ J_bottom) i) (Q.seg_lo_le_hi i)
      (by rw [hGi]; exact Finset.disjoint_empty_left _)
      (by rw [hGi]; exact ⟨by simp, by simp, fun _ => by simp⟩)).2.1
    exact Finset.subset_empty.mp (hsub.trans (by rw [hGi, hBi]; simp))
  have heq2 : (evalGuessWith m prec Q G σ (G_in ∪ J_bottom) subResQ).1 =
      (evalGuessWith m prec P G σ (G_in ∪ J_bottom) subRes).1 :=
    evalGuessWith_padPartition P k hP hval hsubP_range hsubQ_lt hsubQ_ge
  rw [← heq2, ← heq1]
  exact hle_pick

/-- When `#J_bottom ≤ k` and `G_in ∪ J_bottom` admits a feasible schedule on `I` agreeing with
`σ_in` on `G_in`, `solveRec` with `fuel + 1` schedules 100% of `G_in ∪ J_bottom` (0 discarded). -/
theorem card_solveRec_eq_all_of_card_le {J : Type*} [LinearOrder J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] (hord : IsStrictOrder J prec) (k fuel : ℕ)
    {I : TimeInterval} (hI : I.lo ≤ I.hi)
    {G_in J_bottom : Finset J} {σ_in sOpt : J → ℕ}
    (hdisj : Disjoint G_in J_bottom) (hcard : #J_bottom ≤ k)
    (hagree : ∀ g ∈ G_in, sOpt g = σ_in g)
    (hOpt : IsFeasibleOn m prec I (G_in ∪ J_bottom) sOpt) :
    #(solveRec m prec k (fuel + 1) I G_in σ_in J_bottom).1 = #(G_in ∪ J_bottom) := by
  have hGfeas : IsFeasibleOn m prec I G_in σ_in :=
    ⟨fun g hg => hagree g hg ▸ hOpt.slot_mem g (Finset.mem_union_left _ hg),
     fun u hu v hv huv => by
       rw [← hagree u hu, ← hagree v hv]
       exact hOpt.prec_le u (Finset.mem_union_left _ hu) v (Finset.mem_union_left _ hv) huv,
     fun t => by
       have hsub : (G_in.filter fun g => σ_in g = t) ⊆
           ((G_in ∪ J_bottom).filter fun g => sOpt g = t) := by
         intro g hg; rw [Finset.mem_filter] at hg ⊢
         exact ⟨Finset.mem_union_left _ hg.1, (hagree g hg.1).trans hg.2⟩
       exact (Finset.card_le_card hsub).trans (hOpt.card_le t)⟩
  have hle_all : #(solveRec m prec k (fuel + 1) I G_in σ_in J_bottom).1 ≤ #(G_in ∪ J_bottom) :=
    Finset.card_le_card (solveRec_spec hord k (fuel + 1) I G_in σ_in J_bottom hI hdisj hGfeas).2.1
  by_cases hlen1 : I.len ≤ 1
  · rw [solveRec_base_len_one k fuel hI hlen1 hdisj hagree hOpt]
  · push Not at hlen1
    let P : IntervalPartition I :=
      ⟨[I.lo, I.hi], by simp, rfl, rfl, by simp [hI]⟩
    have hPnum : P.numSegs = 1 := rfl
    have hP : P.numSegs ≤ max 1 k := by rw [hPnum]; exact le_max_left 1 k
    have hval : IsValidGuess m prec I (G_in ∪ J_bottom) sOpt (G_in ∪ J_bottom) :=
      ⟨hOpt, fun j hj => by simp at hj⟩
    have hge := card_solveRec_ge_of_guess hord k fuel hI hlen1
      (Finset.Subset.refl J_bottom) hcard hagree P hP hval
    have hseg0 : P.seg ⟨0, by rw [hPnum]; omega⟩ = I := rfl
    have hG0 : ((G_in ∪ J_bottom).filter fun g =>
        (P.seg ⟨0, by rw [hPnum]; omega⟩).contains (sOpt g)) = G_in ∪ J_bottom :=
      Finset.filter_true_of_mem fun g hg => hseg0.symm ▸ hOpt.slot_mem g hg
    have hB0 : bottomJobsIn prec P (G_in ∪ J_bottom) sOpt (G_in ∪ J_bottom)
        ⟨0, by rw [hPnum]; omega⟩ = ∅ := by
      ext j; simp [mem_bottomJobsIn]
    have hsub0 : G_in ∪ J_bottom ⊆
        (solveRec m prec k fuel (P.seg ⟨0, by rw [hPnum]; omega⟩)
          ((G_in ∪ J_bottom).filter fun g =>
            (P.seg ⟨0, by rw [hPnum]; omega⟩).contains (sOpt g)) sOpt
          (bottomJobsIn prec P (G_in ∪ J_bottom) sOpt (G_in ∪ J_bottom)
            ⟨0, by rw [hPnum]; omega⟩)).1 := by
      rw [hG0, hB0, hseg0]
      exact (solveRec_spec hord k fuel I (G_in ∪ J_bottom) sOpt ∅ hI
        (Finset.disjoint_empty_right _) hOpt).1
    have hcomb_ge : G_in ∪ J_bottom ⊆
        (evalGuessWith m prec P (G_in ∪ J_bottom) sOpt (G_in ∪ J_bottom) (fun i =>
          solveRec m prec k fuel (P.seg i)
            ((G_in ∪ J_bottom).filter fun g => (P.seg i).contains (sOpt g)) sOpt
            (bottomJobsIn prec P (G_in ∪ J_bottom) sOpt (G_in ∪ J_bottom) i))).1 := by
      intro g hg
      dsimp only [evalGuessWith]
      refine Finset.mem_union_left _ ?_
      exact Finset.mem_biUnion.mpr ⟨⟨0, by rw [hPnum]; omega⟩, Finset.mem_univ _, hsub0 hg⟩
    exact le_antisymm hle_all ((Finset.card_le_card hcomb_ge).trans hge)

end Optimality

/-! ### Top-level fixed-`T` algorithm (`main.tex:386-400`) -/

section FixedTAlgorithm

/-- Partial schedule produced by calling `solveRec` at root level (`r = 0`) on `[0, T)` with
`G_in = ∅`, `J_bottom = univ`, budget `k = paramK m q n`, and depth `maxDepth m q n`. -/
def solveFixedTPartial {J : Type*} [Fintype J] [LinearOrder J]
    (m q : ℕ) (prec : J → J → Prop) [DecidableRel prec] (T : ℕ) : Finset J × (J → ℕ) :=
  solveRec m prec (paramK m q (Fintype.card J)) (maxDepth m q (Fintype.card J))
    ⟨0, T⟩ ∅ (fun _ => 0) Finset.univ

/-- Since `G_in = ∅` at root level, the partial schedule produced by `solveFixedTPartial` agrees
with `solveRec` for any slot map `σ : J → ℕ`. -/
theorem solveFixedTPartial_eq_solveRec {J : Type*} [Fintype J] [LinearOrder J]
    (m q : ℕ) (prec : J → J → Prop) [DecidableRel prec] (T : ℕ) (σ : J → ℕ) :
    (solveFixedTPartial m q prec T).1 =
      (solveRec m prec (paramK m q (Fintype.card J)) (maxDepth m q (Fintype.card J))
        ⟨0, T⟩ ∅ σ Finset.univ).1 :=
  (solveRec_congr_σ (m := m) (prec := prec) (paramK m q (Fintype.card J))
    (maxDepth m q (Fintype.card J)) ⟨0, T⟩ ∅ (σ₁ := fun _ => 0) (σ₂ := σ) (by simp)
    Finset.univ).1

/-- **Full Section 2 algorithm for a guessed horizon `T`** (`main.tex:285-400`): runs
`solveFixedTPartial` on `[0, T)` and greedily reinserts all discarded jobs via `reinsertAll`. -/
def solveFixedT {J : Type*} [Fintype J] [LinearOrder J]
    (m q : ℕ) (prec : J → J → Prop) [DecidableRel prec] (T : ℕ) : J → ℕ :=
  let res := solveFixedTPartial m q prec T
  reinsertAll prec res.1 res.2

/-- `solveFixedT` always produces a feasible schedule with makespan at most
`T + #(univ \ (solveFixedTPartial m q prec T).1)` (`main.tex:386-400`). -/
theorem isFeasible_solveFixedT {J : Type*} [Fintype J] [LinearOrder J]
    {m q : ℕ} (hm : 0 < m) {prec : J → J → Prop} [DecidableRel prec]
    (hord : IsStrictOrder J prec) (T : ℕ) :
    IsFeasible m prec unitProc (solveFixedT m q prec T) ∧
    makespan unitProc (solveFixedT m q prec T) ≤
      T + #(Finset.univ \ (solveFixedTPartial m q prec T).1) := by
  have hspec := solveRec_spec (m := m) hord (paramK m q (Fintype.card J))
    (maxDepth m q (Fintype.card J)) ⟨0, T⟩ ∅ (fun _ => 0) Finset.univ
    (Nat.zero_le T) (Finset.disjoint_empty_left _) ⟨by simp, by simp, fun _ => by simp⟩
  exact isFeasible_reinsertAll hord hm hspec.2.2.2

end FixedTAlgorithm

end Papers.arxiv_2501_09091
