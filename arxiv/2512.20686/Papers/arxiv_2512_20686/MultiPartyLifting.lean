module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Jones, Brittany Ohlinger,
   Jennifer Wilson, "Sequential Apportionment from Stationary Divisor Methods", arXiv:2512.20686
   (v2), https://arxiv.org/abs/2512.20686. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20686.GeneralMethods
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Nth

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Consistency and Pairwise Lifting for Multi-Party Sequential Apportionment

This module formalizes the first part of Section 4 of `arXiv:2512.20686v2`
under standard Lean axioms:
1. Subset consistency (`seqApportPrefix_filter_mem`, `seqApportCount_subset_eq`) and the
   Balinski-Young complement formulation (`consistency_compl`), together with pairwise
   projections (`seqApportPrefix_filter_pair`, `seqApportCount_pair`) and infinite subsequence
   extraction (`extractPair_seqApport`).
2. The pairwise lifting algorithm (`pairPeriodLists`, `liftHeadCount`, `liftPick?`,
   `liftConsume`, `liftStep`, `liftRun`, `liftAlgorithm`).
3. Correctness of lifting (`liftPick?_eq_some_seqApport`, `liftAlgorithm_eq_seqApportPrefix`,
   `liftRun_empties_lists`, `seqApport_eq_getElem_liftAlgorithm`) and uniqueness of a sequence
   determined by its pairwise extractions (`eq_of_extractPair_eq`,
   `seqApport_eq_of_extractPair_eq`).

## Main declarations
* `Papers.«arxiv-2512.20686».seqApportPrefix_filter_mem`: restricting a prefix to a nonempty
  subset of parties yields the subset apportionment prefix.
* `Papers.«arxiv-2512.20686».consistency_compl`: Balinski-Young complement consistency.
* `Papers.«arxiv-2512.20686».extractPair_seqApport`: infinite pairwise subsequence extraction
  matches 2-party sequential apportionment.
* `Papers.«arxiv-2512.20686».liftAlgorithm`: lifting the pairwise periodic prefixes to an
  `n`-party prefix of length `(∑ i, p i) / gcd p`.
* `Papers.«arxiv-2512.20686».liftPick?_eq_some_seqApport`: unique greedy choice at every step.
* `Papers.«arxiv-2512.20686».liftAlgorithm_eq_seqApportPrefix`: lifting reconstructs the exact
  `n`-party apportionment period prefix.
* `Papers.«arxiv-2512.20686».seqApport_eq_of_extractPair_eq`: pairwise projections uniquely
  determine the `n`-party sequential apportionment sequence.

## Source correspondence
* `jones-wilson-arxiv2.tex`, Section 4:
  consistency, Example 8, Algorithm 1, and Theorem 6.
-/

public section

namespace Papers.arxiv_2512_20686

/-! ### Subset and Pairwise Consistency -/

/-- Index embedding sending `0 ↦ i` and `1 ↦ j`. -/
def pairEmb {n : ℕ} (i j : Fin n) (k : Fin 2) : Fin n :=
  if k = 0 then i else j

lemma pairEmb_def {n : ℕ} (i j : Fin n) :
    pairEmb i j = fun k : Fin 2 ↦ if k = 0 then i else j := by
  unfold pairEmb; rfl

@[simp]
lemma pairEmb_apply {n : ℕ} (i j : Fin n) (k : Fin 2) :
    pairEmb i j k = if k = 0 then i else j := by
  unfold pairEmb; rfl

lemma pairEmb_zero {n : ℕ} (i j : Fin n) : pairEmb i j 0 = i := by simp

lemma pairEmb_one {n : ℕ} (i j : Fin n) : pairEmb i j 1 = j := by simp

/-- Order embedding `Fin 2 ↪o Fin n` for a pair `i < j`. -/
def pairOrderEmb {n : ℕ} {i j : Fin n} (hij : i < j) : Fin 2 ↪o Fin n where
  toFun := pairEmb i j
  inj' a b h := by
    fin_cases a <;> fin_cases b <;>
      first
      | rfl
      | exact absurd (by simpa using h) hij.ne
      | exact absurd (by simpa using h.symm) hij.ne
  map_rel_iff' {a b} := by
    change pairEmb i j a ≤ pairEmb i j b ↔ a ≤ b
    fin_cases a <;> fin_cases b <;> simp [hij.le, hij.not_ge]

lemma pairOrderEmb_coe_eq_pairEmb {n : ℕ} {i j : Fin n} (hij : i < j) (k : Fin 2) :
    pairOrderEmb hij k = pairEmb i j k := by
  unfold pairOrderEmb; rfl

@[simp]
lemma pairOrderEmb_apply {n : ℕ} {i j : Fin n} (hij : i < j) (k : Fin 2) :
    pairOrderEmb hij k = if k = 0 then i else j := by
  rw [pairOrderEmb_coe_eq_pairEmb, pairEmb_apply]

/-- Real vote vector restricted to the ordered pair `(i, j)`. -/
def pairVotes {n : ℕ} (p : Fin n → ℝ) (i j : Fin n) (k : Fin 2) : ℝ :=
  if k = 0 then p i else p j

lemma pairVotes_def {n : ℕ} (p : Fin n → ℝ) (i j : Fin n) :
    pairVotes p i j = fun k : Fin 2 ↦ if k = 0 then p i else p j := by
  unfold pairVotes; rfl

@[simp]
lemma pairVotes_apply {n : ℕ} (p : Fin n → ℝ) (i j : Fin n) (k : Fin 2) :
    pairVotes p i j k = if k = 0 then p i else p j := by
  unfold pairVotes; rfl

lemma pairVotes_zero {n : ℕ} (p : Fin n → ℝ) (i j : Fin n) : pairVotes p i j 0 = p i := by simp

lemma pairVotes_one {n : ℕ} (p : Fin n → ℝ) (i j : Fin n) : pairVotes p i j 1 = p j := by simp

lemma pairVotes_comp_pairEmb {n : ℕ} (p : Fin n → ℝ) (i j : Fin n) :
    p ∘ pairEmb i j = pairVotes p i j := by
  ext k
  fin_cases k <;> simp

/-- Natural-number vote vector restricted to the ordered pair `(i, j)`. -/
def pairNatVotes {n : ℕ} (p : Fin n → ℕ) (i j : Fin n) (k : Fin 2) : ℕ :=
  if k = 0 then p i else p j

lemma pairNatVotes_def {n : ℕ} (p : Fin n → ℕ) (i j : Fin n) :
    pairNatVotes p i j = fun k : Fin 2 ↦ if k = 0 then p i else p j := by
  unfold pairNatVotes; rfl

@[simp]
lemma pairNatVotes_apply {n : ℕ} (p : Fin n → ℕ) (i j : Fin n) (k : Fin 2) :
    pairNatVotes p i j k = if k = 0 then p i else p j := by
  unfold pairNatVotes; rfl

lemma pairNatVotes_zero {n : ℕ} (p : Fin n → ℕ) (i j : Fin n) :
    pairNatVotes p i j 0 = p i := by simp

lemma pairNatVotes_one {n : ℕ} (p : Fin n → ℕ) (i j : Fin n) :
    pairNatVotes p i j 1 = p j := by simp

private lemma seqApportPrefix_filter_orderEmb_aux {n m : ℕ} [NeZero n] [NeZero m]
    (p : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) (e : Fin m ↪o Fin n) (h : ℕ) :
    let s := Finset.univ.map e.toEmbedding
    (seqApportPrefix p c h).filter (· ∈ s) =
      (seqApportPrefix (p ∘ e) c (∑ i ∈ s, seqApportCount p c h i)).map e ∧
    (∀ k : Fin m,
      seqApportCount (p ∘ e) c (∑ i ∈ s, seqApportCount p c h i) k =
        seqApportCount p c h (e k)) := by
  classical
  intro s
  induction h with
  | zero =>
    simp
  | succ h ih =>
    rcases ih with ⟨ih_pref, ih_cnt⟩
    set u := ∑ i ∈ s, seqApportCount p c h i
    set w := seqApport p c h
    have hsum_succ :
        ∑ i ∈ s, seqApportCount p c (h + 1) i = u + if w ∈ s then 1 else 0 := by
      have hsplit : ∑ i ∈ s, seqApportCount p c (h + 1) i =
          ∑ i ∈ s, (seqApportCount p c h i + if i = w then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [seqApportCount_succ_apply]
        split_ifs <;> omega
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [seqApportPrefix_succ, List.filter_append, hsum_succ]
    by_cases hw : w ∈ s
    · have hw_range : ∃ k₀ : Fin m, e k₀ = w := by
        simpa [s] using hw
      obtain ⟨k₀, hk₀⟩ := hw_range
      have hwin : seqApport (p ∘ e) c u = k₀ := by
        rw [seqApport_eq_iff hc]
        intro k hk
        have hek : e k ≠ w := by
          rw [← hk₀]
          exact fun h' ↦ hk (e.injective h')
        have hbeats := stationaryBeats_seqApport hc h hek
        change stationaryBeats p c (seqApportCount p c h) w (e k) at hbeats
        rw [← hk₀] at hbeats
        simp only [stationaryBeats_def, Function.comp_apply, ih_cnt, e.lt_iff_lt] at hbeats ⊢
        exact hbeats
      have hfilt_w : ([w].filter (· ∈ s)) = [w] := by
        simp [hw]
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hw h'), hfilt_w, ih_pref,
        seqApportPrefix_succ, List.map_append, List.map_singleton, hwin, hk₀]
      refine ⟨rfl, fun k ↦ ?_⟩
      rw [seqApportCount_succ_apply, seqApportCount_succ_apply, hwin, ih_cnt k]
      change (if k = k₀ then seqApportCount p c h (e k) + 1 else seqApportCount p c h (e k)) =
        if e k = w then seqApportCount p c h (e k) + 1 else seqApportCount p c h (e k)
      by_cases hk : k = k₀
      · subst hk; simp [hk₀]
      · have hek : e k ≠ w := by
          rw [← hk₀]
          exact fun h' ↦ hk (e.injective h')
        simp [hk, hek]
    · have hfilt_w : ([w].filter (· ∈ s)) = [] := by
        simp [hw]
      rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hw), hfilt_w, List.append_nil, add_zero]
      refine ⟨ih_pref, fun k ↦ ?_⟩
      have hek : e k ≠ w := by
        intro h'
        apply hw
        rw [← h']
        exact Finset.mem_map_of_mem _ (Finset.mem_univ k)
      rw [seqApportCount_succ_apply, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hek)]
      exact ih_cnt k

/-- **Subset consistency (prefix form)**: restricting `seqApportPrefix p c h` to a nonempty
subset `s` of parties yields the `m`-party sequential prefix for `p ∘ s.orderEmbOfFin hm`
with house size equal to the total seats allocated to `s`. -/
theorem seqApportPrefix_filter_mem {n m : ℕ} [NeZero n] [NeZero m] (p : Fin n → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (h : ℕ) {s : Finset (Fin n)} (hm : s.card = m) :
    (seqApportPrefix p c h).filter (· ∈ s) =
      (seqApportPrefix (p ∘ s.orderEmbOfFin hm) c
        (∑ i ∈ s, seqApportCount p c h i)).map (s.orderEmbOfFin hm) := by
  classical
  have haux := (seqApportPrefix_filter_orderEmb_aux p hc (s.orderEmbOfFin hm) h).1
  simpa [Finset.map_orderEmbOfFin_univ s hm] using haux

/-- **Subset consistency (seat counts)**: apportioning the seats won by `s` among the
parties in `s` reproduces each party's original seat count. -/
theorem seqApportCount_subset_eq {n m : ℕ} [NeZero n] [NeZero m] (p : Fin n → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (h : ℕ) {s : Finset (Fin n)} (hm : s.card = m) (k : Fin m) :
    seqApportCount (p ∘ s.orderEmbOfFin hm) c (∑ i ∈ s, seqApportCount p c h i) k =
      seqApportCount p c h (s.orderEmbOfFin hm k) := by
  have haux := (seqApportPrefix_filter_orderEmb_aux p hc (s.orderEmbOfFin hm) h).2 k
  simpa [Finset.map_orderEmbOfFin_univ s hm] using haux

/-- **Balinski-Young complement consistency**: removing a subset `N'` of parties whose
complement is nonempty and reapportioning the remaining `h - ∑ i ∈ N', seqApportCount p c h i`
seats among `N'ᶜ` leaves every remaining party's allocation unchanged. -/
theorem consistency_compl {n m : ℕ} [NeZero n] [NeZero m] (p : Fin n → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ℕ) {N' : Finset (Fin n)} (hm : N'ᶜ.card = m) (k : Fin m) :
    seqApportCount (p ∘ N'ᶜ.orderEmbOfFin hm) c
        (h - ∑ i ∈ N', seqApportCount p c h i) k =
      seqApportCount p c h (N'ᶜ.orderEmbOfFin hm k) := by
  have htot : ∑ i ∈ N', seqApportCount p c h i + ∑ i ∈ N'ᶜ, seqApportCount p c h i = h := by
    rw [Finset.sum_add_sum_compl, sum_seqApportCount]
  have hrem : h - ∑ i ∈ N', seqApportCount p c h i = ∑ i ∈ N'ᶜ, seqApportCount p c h i := by
    omega
  rw [hrem]
  exact seqApportCount_subset_eq p hc h hm k

/-- Complement consistency stated directly for every party `j ∉ N'`. -/
theorem consistency_compl_mem {n m : ℕ} [NeZero n] [NeZero m] (p : Fin n → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ℕ) {N' : Finset (Fin n)} (hm : N'ᶜ.card = m)
    {j : Fin n} (hj : j ∉ N') :
    seqApportCount (p ∘ N'ᶜ.orderEmbOfFin hm) c
        (h - ∑ i ∈ N', seqApportCount p c h i)
        ((N'ᶜ.orderIsoOfFin hm).symm ⟨j, Finset.mem_compl.mpr hj⟩) =
      seqApportCount p c h j := by
  have heq := consistency_compl p hc h hm
    ((N'ᶜ.orderIsoOfFin hm).symm ⟨j, Finset.mem_compl.mpr hj⟩)
  have hcoe : N'ᶜ.orderEmbOfFin hm
      ((N'ᶜ.orderIsoOfFin hm).symm ⟨j, Finset.mem_compl.mpr hj⟩) = j := by
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  rwa [hcoe] at heq

private lemma map_pairOrderEmb_univ {n : ℕ} {i j : Fin n} (hij : i < j) :
    Finset.univ.map (pairOrderEmb hij).toEmbedding = ({i, j} : Finset (Fin n)) := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding,
    pairOrderEmb_apply, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k <;> simp at hk <;> simp [hk]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- **Pairwise consistency (prefix form)**: extracting parties `i < j` from `seqApportPrefix`
produces the 2-party sequential prefix mapped by `pairEmb i j`. -/
theorem seqApportPrefix_filter_pair {n : ℕ} [NeZero n] (p : Fin n → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ℕ) {i j : Fin n} (hij : i < j) :
    (seqApportPrefix p c h).filter (fun x ↦ x = i ∨ x = j) =
      (seqApportPrefix (pairVotes p i j) c
        (seqApportCount p c h i + seqApportCount p c h j)).map (pairEmb i j) := by
  have haux := (seqApportPrefix_filter_orderEmb_aux p hc (pairOrderEmb hij) h).1
  rw [map_pairOrderEmb_univ hij, Finset.sum_pair hij.ne] at haux
  have hcomp : p ∘ ⇑(pairOrderEmb hij) = pairVotes p i j := by
    ext k
    fin_cases k <;> simp
  have hmap : ⇑(pairOrderEmb hij) = pairEmb i j := funext (pairOrderEmb_coe_eq_pairEmb hij)
  have hfilt : (fun x : Fin n ↦ decide (x ∈ ({i, j} : Finset (Fin n)))) =
      (fun x : Fin n ↦ decide (x = i ∨ x = j)) := by
    ext x
    simp [Finset.mem_insert, Finset.mem_singleton]
  rw [hcomp, hmap] at haux
  simpa [hfilt] using haux

/-- **Pairwise consistency (seat counts)**: the 2-party allocation for `seqApportCount p c h i +
seqApportCount p c h j` seats reproduces the `n`-party counts for `i` and `j`. -/
theorem seqApportCount_pair {n : ℕ} [NeZero n] (p : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ℕ) {i j : Fin n} (hij : i < j) (k : Fin 2) :
    seqApportCount (pairVotes p i j) c
        (seqApportCount p c h i + seqApportCount p c h j) k =
      if k = 0 then seqApportCount p c h i else seqApportCount p c h j := by
  have haux := (seqApportPrefix_filter_orderEmb_aux p hc (pairOrderEmb hij) h).2 k
  rw [map_pairOrderEmb_univ hij, Finset.sum_pair hij.ne] at haux
  have hcomp : p ∘ ⇑(pairOrderEmb hij) = pairVotes p i j := by
    ext x
    fin_cases x <;> simp
  rw [hcomp] at haux
  fin_cases k <;> simpa using haux

/-- Extract the subsequence of entries `i` and `j` from `S : ℕ → Fin n`, relabeled as `0` and
`1` in `Fin 2`. -/
noncomputable def extractPair {n : ℕ} (S : ℕ → Fin n) (i j : Fin n) (m : ℕ) : Fin 2 :=
  if S (Nat.nth (fun t ↦ S t = i ∨ S t = j) m) = i then 0 else 1

lemma extractPair_def {n : ℕ} (S : ℕ → Fin n) (i j : Fin n) :
    extractPair S i j = fun m ↦
      if S (Nat.nth (fun t ↦ S t = i ∨ S t = j) m) = i then 0 else 1 := by
  unfold extractPair; rfl

@[simp]
lemma extractPair_apply {n : ℕ} (S : ℕ → Fin n) (i j : Fin n) (m : ℕ) :
    extractPair S i j m =
      if S (Nat.nth (fun t ↦ S t = i ∨ S t = j) m) = i then 0 else 1 := by
  unfold extractPair; rfl

/-- Every party with strictly positive votes receives seats infinitely often in
`seqApport p c`. -/
theorem infinite_seqApport_eq {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp : ∀ k, 0 < p k)
    {c : ℝ} (hc : 0 ≤ c) (i : Fin n) :
    Set.Infinite {t : ℕ | seqApport p c t = i} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨h, hh⟩ := seqApportCount_unbounded hp hc i (N + 2)
  have hle_N : seqApportCount p c (N + 1) i ≤ N + 1 := by
    calc seqApportCount p c (N + 1) i
        ≤ ∑ k : Fin n, seqApportCount p c (N + 1) k :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = N + 1 := sum_seqApportCount p c (N + 1)
  have hlt : seqApportCount p c (N + 1) i < seqApportCount p c h i := by omega
  obtain ⟨t, _, hst, hct⟩ := exists_step_eq_of_lt_seqApportCount hlt
  have hNt : N < t := by
    by_contra hle
    have ht1 : t + 1 ≤ N + 1 := by omega
    have hmono := seqApportCount_mono p c i ht1
    dsimp only at hmono
    rw [seqApportCount_succ_apply, ite_eq_left_iff.mpr (fun h' ↦ absurd hst.symm h'), hct]
      at hmono
    omega
  exact ⟨t, hst, hNt⟩

private lemma length_filter_seqApportPrefix {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ)
    (P : Fin n → Prop) [DecidablePred P] (h : ℕ) :
    ((seqApportPrefix p c h).filter (fun x ↦ decide (P x))).length =
      Nat.count (fun t ↦ P (seqApport p c t)) h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [seqApportPrefix_succ, List.filter_append, List.length_append, ih, Nat.count_succ]
    by_cases hp : P (seqApport p c h)
    · simp [hp]
    · simp [hp]

/-- Infinite pairwise extraction from `seqApport p c` coincides with the 2-party sequential
apportionment `seqApport (pairVotes p i j) c`. -/
theorem extractPair_seqApport {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp : ∀ k, 0 < p k)
    {c : ℝ} (hc : 0 ≤ c) {i j : Fin n} (hij : i < j) :
    extractPair (seqApport p c) i j = seqApport (pairVotes p i j) c := by
  classical
  funext m
  set Q : ℕ → Prop := fun t ↦ seqApport p c t = i ∨ seqApport p c t = j
  have hinf : Set.Infinite {t : ℕ | Q t} :=
    (infinite_seqApport_eq hp hc i).mono fun t ht ↦ Or.inl ht
  set t := Nat.nth Q m
  have hQt : Q t := Nat.nth_mem_of_infinite hinf m
  have hcnt_succ : Nat.count Q (t + 1) = m + 1 := Nat.count_nth_succ_of_infinite hinf m
  have hlen :
      ((seqApportPrefix p c (t + 1)).filter (fun x ↦ x = i ∨ x = j)).length = m + 1 := by
    calc ((seqApportPrefix p c (t + 1)).filter (fun x ↦ x = i ∨ x = j)).length
        = Nat.count (fun u ↦ seqApport p c u = i ∨ seqApport p c u = j) (t + 1) :=
          length_filter_seqApportPrefix p c (fun x ↦ x = i ∨ x = j) (t + 1)
      _ = Nat.count Q (t + 1) := by convert rfl
      _ = m + 1 := hcnt_succ
  have hfilt_eq := seqApportPrefix_filter_pair p hc (t + 1) hij
  have hfilt_len :
      ((seqApportPrefix p c (t + 1)).filter (fun x ↦ x = i ∨ x = j)).length =
        seqApportCount p c (t + 1) i + seqApportCount p c (t + 1) j := by
    rw [hfilt_eq, List.length_map, length_seqApportPrefix]
  have hsum_eq :
      seqApportCount p c (t + 1) i + seqApportCount p c (t + 1) j = m + 1 := by
    rw [← hfilt_len]
    exact hlen
  have hlast :
      ((seqApportPrefix p c (t + 1)).filter (fun x ↦ x = i ∨ x = j))[m]'(by
        rw [hfilt_len, hsum_eq]; exact Nat.lt_succ_self m) = seqApport p c t := by
    have hstep : (seqApportPrefix p c (t + 1)).filter (fun x ↦ x = i ∨ x = j) =
        (seqApportPrefix p c t).filter (fun x ↦ x = i ∨ x = j) ++ [seqApport p c t] := by
      rw [seqApportPrefix_succ, List.filter_append]
      congr 1
      rw [List.filter_cons, List.filter_nil,
        ite_eq_left_iff.mpr (fun hn ↦ absurd (decide_eq_true hQt) hn)]
    have hlen_pre : ((seqApportPrefix p c t).filter (fun x ↦ x = i ∨ x = j)).length = m := by
      have := congrArg List.length hstep
      rw [List.length_append, List.length_singleton, hfilt_len, hsum_eq] at this
      omega
    simp only [hstep]
    rw [List.getElem_append_right (by omega)]
    simp
  have hrhs :
      ((seqApportPrefix (pairVotes p i j) c (m + 1)).map (pairEmb i j))[m]'(by
        simp) = pairEmb i j (seqApport (pairVotes p i j) c m) := by
    rw [List.getElem_map, getElem_seqApportPrefix]
  have hSt : seqApport p c t = pairEmb i j (seqApport (pairVotes p i j) c m) := by
    rw [← hlast, ← hrhs]
    congr 1
    rw [hfilt_eq, hsum_eq]
  rw [extractPair_apply]
  change (if seqApport p c t = i then (0 : Fin 2) else 1) =
    seqApport (pairVotes p i j) c m
  rw [hSt]
  generalize seqApport (pairVotes p i j) c m = r
  fin_cases r
  · simp
  · simp [hij.ne.symm]

/-! ### The Lifting Algorithm (`algorithm-lift`) -/

/-- Pairwise periodic prefix for `(i, j)` of length `(p i + p j) / gcd p`, mapped into `Fin n`
via `pairEmb i j`. -/
noncomputable def pairPeriodLists {n : ℕ} (p : Fin n → ℕ) (c : ℝ) (i j : Fin n) :
    List (Fin n) :=
  (seqApportPrefix (pairVotes (fun k ↦ (p k : ℝ)) i j) c
    ((p i + p j) / Finset.univ.gcd p)).map (pairEmb i j)

lemma pairPeriodLists_def {n : ℕ} (p : Fin n → ℕ) (c : ℝ) :
    pairPeriodLists p c = fun i j ↦
      (seqApportPrefix (pairVotes (fun k ↦ (p k : ℝ)) i j) c
        ((p i + p j) / Finset.univ.gcd p)).map (pairEmb i j) := by
  unfold pairPeriodLists; rfl

lemma pairPeriodLists_apply {n : ℕ} (p : Fin n → ℕ) (c : ℝ) (i j : Fin n) :
    pairPeriodLists p c i j =
      (seqApportPrefix (pairVotes (fun k ↦ (p k : ℝ)) i j) c
        ((p i + p j) / Finset.univ.gcd p)).map (pairEmb i j) := by
  unfold pairPeriodLists; rfl

@[simp]
lemma length_pairPeriodLists {n : ℕ} (p : Fin n → ℕ) (c : ℝ) (i j : Fin n) :
    (pairPeriodLists p c i j).length = (p i + p j) / Finset.univ.gcd p := by
  simp [pairPeriodLists_apply]

/-- For positive votes `p`, `(p i + p j) / gcd p` is an integer multiple of the minimal
pairwise period `(p i + p j) / gcd (p i) (p j)`. -/
lemma div_univ_gcd_eq_mul_div_gcd {n : ℕ} [NeZero n] {p : Fin n → ℕ} (hp : ∀ k, 0 < p k)
    (i j : Fin n) :
    (p i + p j) / Finset.univ.gcd p =
      (Nat.gcd (p i) (p j) / Finset.univ.gcd p) *
        ((p i + p j) / Nat.gcd (p i) (p j)) := by
  set d := Finset.univ.gcd p
  set dij := Nat.gcd (p i) (p j)
  have hd_pos : 0 < d := by
    rw [Nat.pos_iff_ne_zero]
    exact Finset.gcd_ne_zero_iff.mpr ⟨0, Finset.mem_univ 0, (hp 0).ne'⟩
  have hd_dvd_i : d ∣ p i := Finset.gcd_dvd (Finset.mem_univ i)
  have hd_dvd_j : d ∣ p j := Finset.gcd_dvd (Finset.mem_univ j)
  have hd_dvd_dij : d ∣ dij := Nat.dvd_gcd hd_dvd_i hd_dvd_j
  have hdij_dvd_sum : dij ∣ p i + p j :=
    Nat.dvd_add (Nat.gcd_dvd_left (p i) (p j)) (Nat.gcd_dvd_right (p i) (p j))
  have hdij_pos : 0 < dij := Nat.gcd_pos_of_pos_left (p j) (hp i)
  have h1 : d * (dij / d) = dij := Nat.mul_div_cancel' hd_dvd_dij
  have h2 : dij * ((p i + p j) / dij) = p i + p j := Nat.mul_div_cancel' hdij_dvd_sum
  have h3 : d * ((dij / d) * ((p i + p j) / dij)) = p i + p j := by
    rw [← mul_assoc, h1, h2]
  conv_lhs => rw [← h3]
  rw [Nat.mul_div_cancel_left _ hd_pos]

private lemma sum_lt_pairs_add_eq {n : ℕ} [NeZero n] (f : Fin n → ℕ) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin n × Fin n ↦ e.1 < e.2), (f e.1 + f e.2) =
      (n - 1) * ∑ i : Fin n, f i := by
  set A := Finset.univ.filter (fun e : Fin n × Fin n ↦ e.1 < e.2)
  set B := Finset.univ.filter (fun e : Fin n × Fin n ↦ e.2 < e.1)
  set D := Finset.univ.filter (fun e : Fin n × Fin n ↦ e.1 = e.2)
  have hAB : ∑ e ∈ B, (f e.1 + f e.2) = ∑ e ∈ A, (f e.1 + f e.2) := by
    refine Finset.sum_bij (fun e _ ↦ (e.2, e.1)) ?_ ?_ ?_ ?_
    · intro e he
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact he
    · intro e₁ _ e₂ _ h
      ext <;> simp_all
    · intro e he
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨(e.2, e.1), he, rfl⟩
    · intro e _
      ring
  have hD : ∑ e ∈ D, (f e.1 + f e.2) = 2 * ∑ i : Fin n, f i := by
    have hbij : ∑ e ∈ D, (f e.1 + f e.2) = ∑ i : Fin n, (f i + f i) := by
      refine Finset.sum_bij (fun e _ ↦ e.1) ?_ ?_ ?_ ?_
      · intro e _; exact Finset.mem_univ e.1
      · intro e₁ he₁ e₂ he₂ h
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        exact Prod.ext h (he₁.symm.trans (h.trans he₂))
      · intro i _
        exact ⟨(i, i), by simp [D], rfl⟩
      · intro e he
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rw [he]
    rw [hbij, Finset.sum_add_distrib, two_mul]
  have hpart : A ∪ B ∪ D = Finset.univ := by
    ext e
    simp only [A, B, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy e.1 e.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at heA heB
    exact lt_asymm heA heB
  have hdisjABD : Disjoint (A ∪ B) D := by
    rw [Finset.disjoint_left]
    intro e heAB heD
    simp only [A, B, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at heAB heD
    rcases heAB with hlt | hgt
    · exact hlt.ne heD
    · exact hgt.ne' heD
  have hsum_all : ∑ e : Fin n × Fin n, (f e.1 + f e.2) = 2 * n * ∑ i : Fin n, f i := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : Fin n, ∑ y : Fin n, (f x + f y) = n * f x + ∑ y : Fin n, f y := by
      intro x
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  have hsplit : ∑ e : Fin n × Fin n, (f e.1 + f e.2) =
      ∑ e ∈ A, (f e.1 + f e.2) + ∑ e ∈ B, (f e.1 + f e.2) + ∑ e ∈ D, (f e.1 + f e.2) := by
    rw [← hpart, Finset.sum_union hdisjABD, Finset.sum_union hdisjAB]
  rw [hAB, hD] at hsplit
  rw [hsum_all] at hsplit
  have hn : 1 ≤ n := Nat.succ_le_of_lt (NeZero.pos n)
  have hmul : 2 * n * ∑ i : Fin n, f i =
      2 * ((n - 1) * ∑ i : Fin n, f i) + 2 * ∑ i : Fin n, f i := by
    calc 2 * n * ∑ i : Fin n, f i
        = 2 * ((n - 1 + 1) * ∑ i : Fin n, f i) := by rw [Nat.sub_add_cancel hn]; ring
      _ = 2 * ((n - 1) * ∑ i : Fin n, f i) + 2 * ∑ i : Fin n, f i := by ring
  omega

/-- The total number of entries across all `\binom{n}{2}` pairwise periodic sequences equals
`(n - 1) * ((∑ i, p i) / gcd p)`. -/
lemma sum_length_pairPeriodLists {n : ℕ} [NeZero n] {p : Fin n → ℕ} (hp : ∀ k, 0 < p k)
    (c : ℝ) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin n × Fin n ↦ e.1 < e.2),
        (pairPeriodLists p c e.1 e.2).length =
      (n - 1) * ((∑ i, p i) / Finset.univ.gcd p) := by
  set d := Finset.univ.gcd p
  have hd_pos : 0 < d := by
    rw [Nat.pos_iff_ne_zero]
    exact Finset.gcd_ne_zero_iff.mpr ⟨0, Finset.mem_univ 0, (hp 0).ne'⟩
  have hdiv_add : ∀ i j : Fin n,
      (p i + p j) / Finset.univ.gcd p = p i / d + p j / d := by
    intro i j
    have hi : d * (p i / d) = p i := Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
    have hj : d * (p j / d) = p j := Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ j))
    have hij : p i + p j = d * (p i / d + p j / d) := by rw [mul_add, hi, hj]
    change (p i + p j) / d = p i / d + p j / d
    rw [hij, Nat.mul_div_cancel_left _ hd_pos]
  simp_rw [length_pairPeriodLists, hdiv_add]
  rw [sum_lt_pairs_add_eq (fun k ↦ p k / d), sum_div_gcd_eq_div_gcd hp]

/-- Number of pairs `(i, j)` with `i < j` whose current sequence starts with `k`. -/
def liftHeadCount {n : ℕ} (lists : Fin n → Fin n → List (Fin n)) (k : Fin n) : ℕ :=
  (Finset.univ.filter fun e : Fin n × Fin n ↦ e.1 < e.2 ∧ (lists e.1 e.2).head? = some k).card

lemma liftHeadCount_def {n : ℕ} (lists : Fin n → Fin n → List (Fin n)) :
    liftHeadCount lists = fun k ↦
      (Finset.univ.filter fun e : Fin n × Fin n ↦
        e.1 < e.2 ∧ (lists e.1 e.2).head? = some k).card := by
  unfold liftHeadCount; rfl

@[simp]
lemma liftHeadCount_apply {n : ℕ} (lists : Fin n → Fin n → List (Fin n)) (k : Fin n) :
    liftHeadCount lists k =
      (Finset.univ.filter fun e : Fin n × Fin n ↦
        e.1 < e.2 ∧ (lists e.1 e.2).head? = some k).card := by
  unfold liftHeadCount; rfl

/-- Deterministic selection of the smallest-index party `k` whose `liftHeadCount` equals
`n - 1`. -/
def liftPick? {n : ℕ} (lists : Fin n → Fin n → List (Fin n)) : Option (Fin n) :=
  (List.finRange n).find? (fun k ↦ decide (liftHeadCount lists k = n - 1))

lemma liftPick?_def {n : ℕ} (lists : Fin n → Fin n → List (Fin n)) :
    liftPick? lists =
      (List.finRange n).find? (fun k ↦ decide (liftHeadCount lists k = n - 1)) := by
  unfold liftPick?; rfl

/-- Remove the leftmost entry from every pairwise list starting with `w`. -/
def liftConsume {n : ℕ} (lists : Fin n → Fin n → List (Fin n)) (w : Fin n)
    (i j : Fin n) : List (Fin n) :=
  if (lists i j).head? = some w then (lists i j).tail else lists i j

lemma liftConsume_def {n : ℕ} (lists : Fin n → Fin n → List (Fin n)) (w : Fin n) :
    liftConsume lists w = fun i j ↦
      if (lists i j).head? = some w then (lists i j).tail else lists i j := by
  unfold liftConsume; rfl

@[simp]
lemma liftConsume_apply {n : ℕ} (lists : Fin n → Fin n → List (Fin n)) (w i j : Fin n) :
    liftConsume lists w i j =
      if (lists i j).head? = some w then (lists i j).tail else lists i j := by
  unfold liftConsume; rfl

/-- One greedy peeling step of Algorithm `algorithm-lift`. -/
def liftStep {n : ℕ} (state : (Fin n → Fin n → List (Fin n)) × List (Fin n)) :
    (Fin n → Fin n → List (Fin n)) × List (Fin n) :=
  match liftPick? state.1 with
  | some w => (liftConsume state.1 w, state.2 ++ [w])
  | none => state

lemma liftStep_def {n : ℕ} (state : (Fin n → Fin n → List (Fin n)) × List (Fin n)) :
    liftStep state =
      match liftPick? state.1 with
      | some w => (liftConsume state.1 w, state.2 ++ [w])
      | none => state := by
  unfold liftStep; rfl

/-- Iterate `liftStep` for `steps` steps starting from `(lists, [])`. -/
def liftRun {n : ℕ} :
    ℕ → (Fin n → Fin n → List (Fin n)) → (Fin n → Fin n → List (Fin n)) × List (Fin n)
  | 0, lists => (lists, [])
  | steps + 1, lists => liftStep (liftRun steps lists)

@[simp]
lemma liftRun_zero {n : ℕ} (lists : Fin n → Fin n → List (Fin n)) :
    liftRun 0 lists = (lists, []) := by
  rw [liftRun]

@[simp]
lemma liftRun_succ {n : ℕ} (steps : ℕ) (lists : Fin n → Fin n → List (Fin n)) :
    liftRun (steps + 1) lists = liftStep (liftRun steps lists) := by
  rw [liftRun]

/-- Full lifting algorithm outputting a combinatorial word of length `(∑ i, p i) / gcd p`. -/
noncomputable def liftAlgorithm {n : ℕ} (p : Fin n → ℕ) (c : ℝ) : List (Fin n) :=
  (liftRun ((∑ i, p i) / Finset.univ.gcd p) (pairPeriodLists p c)).2

lemma liftAlgorithm_def {n : ℕ} (p : Fin n → ℕ) (c : ℝ) :
    liftAlgorithm p c =
      (liftRun ((∑ i, p i) / Finset.univ.gcd p) (pairPeriodLists p c)).2 := by
  unfold liftAlgorithm; rfl

/-! ### Correctness of Lifting (Theorem `lifting`) and Pairwise Uniqueness -/

private lemma card_pairs_containing {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun e : Fin n × Fin n ↦ e.1 < e.2 ∧ (e.1 = k ∨ e.2 = k)).card =
      n - 1 := by
  have hbij :
      (Finset.univ.filter fun e : Fin n × Fin n ↦ e.1 < e.2 ∧ (e.1 = k ∨ e.2 = k)).card =
        (Finset.univ.erase k).card := by
    refine (Finset.card_bij (fun u _ ↦ if u < k then (u, k) else (k, u)) ?_ ?_ ?_).symm
    · intro u hu
      rw [Finset.mem_erase] at hu
      rcases lt_or_gt_of_ne hu.1 with hlt | hgt
      · simp [hlt]
      · have hnot : ¬ u < k := hgt.not_gt
        simp [hnot, hgt]
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [Finset.mem_erase] at hu₁ hu₂
      by_cases h1 : u₁ < k <;> by_cases h2 : u₂ < k
      · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
        exact heq.1
      · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
        exact absurd heq.1 hu₁.1
      · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
        exact absurd heq.1.symm hu₂.1
      · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
        exact heq.2
    · rintro ⟨a, b⟩ he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨hlt, rfl | rfl⟩
      · refine ⟨b, Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_univ _⟩, ?_⟩
        simp [hlt.not_gt]
      · refine ⟨a, Finset.mem_erase.mpr ⟨hlt.ne, Finset.mem_univ _⟩, ?_⟩
        simp [hlt]
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]

private lemma drop_filter_head?_eq_some_iff {n : ℕ} {W : List (Fin n)} {t : ℕ}
    (ht : t < W.length) {lists : Fin n → Fin n → List (Fin n)}
    (hlists : ∀ i j : Fin n, i < j →
      lists i j = (W.drop t).filter (fun x ↦ x = i ∨ x = j))
    {i j : Fin n} (hij : i < j) :
    (lists i j).head? = some W[t] ↔ W[t] = i ∨ W[t] = j := by
  have hdrop : W.drop t = W[t] :: W.drop (t + 1) := (List.getElem_cons_drop ht).symm
  rw [hlists i j hij, hdrop, List.filter_cons]
  by_cases hmem : W[t] = i ∨ W[t] = j
  · simp [hmem]
  · rw [ite_eq_right_iff.mpr (by simpa using hmem)]
    refine ⟨fun hhead ↦ ?_, fun h ↦ absurd h hmem⟩
    have hmem' := List.mem_of_mem_head? hhead
    rw [List.mem_filter] at hmem'
    exact absurd (decide_eq_true_iff.mp hmem'.2) hmem

private lemma liftHeadCount_drop_eq {n : ℕ} {W : List (Fin n)} {t : ℕ}
    (ht : t < W.length) {lists : Fin n → Fin n → List (Fin n)}
    (hlists : ∀ i j : Fin n, i < j →
      lists i j = (W.drop t).filter (fun x ↦ x = i ∨ x = j)) :
    liftHeadCount lists W[t] = n - 1 ∧
      ∀ k : Fin n, k ≠ W[t] → liftHeadCount lists k < n - 1 := by
  constructor
  · rw [liftHeadCount_apply]
    have hfilt :
        (Finset.univ.filter fun e : Fin n × Fin n ↦
            e.1 < e.2 ∧ (lists e.1 e.2).head? = some W[t]) =
          Finset.univ.filter fun e : Fin n × Fin n ↦
            e.1 < e.2 ∧ (e.1 = W[t] ∨ e.2 = W[t]) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hlt, hh⟩ ↦ ?_, fun ⟨hlt, he⟩ ↦ ?_⟩
      · refine ⟨hlt, ?_⟩
        rw [drop_filter_head?_eq_some_iff ht hlists hlt] at hh
        rcases hh with h1 | h2
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm
      · refine ⟨hlt, (drop_filter_head?_eq_some_iff ht hlists hlt).mpr ?_⟩
        rcases he with h1 | h2
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm
    rw [hfilt, card_pairs_containing]
  · intro k hk
    rw [liftHeadCount_apply, ← card_pairs_containing k]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      refine ⟨he.1, ?_⟩
      have hmem := List.mem_of_mem_head? he.2
      rw [hlists e.1 e.2 he.1, List.mem_filter] at hmem
      rcases decide_eq_true_iff.mp hmem.2 with h1 | h2
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
    · intro heq
      set e₀ : Fin n × Fin n := if k < W[t] then (k, W[t]) else (W[t], k)
      have he₀_T : e₀ ∈ Finset.univ.filter
          (fun e : Fin n × Fin n ↦ e.1 < e.2 ∧ (e.1 = k ∨ e.2 = k)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, e₀]
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · simp [hlt]
        · simp [hgt.not_gt, hgt]
      rw [← heq, Finset.mem_filter] at he₀_T
      have he₀_lt : e₀.1 < e₀.2 := he₀_T.2.1
      have he₀_W : W[t] = e₀.1 ∨ W[t] = e₀.2 := by
        simp only [e₀]
        split_ifs <;> simp
      have hhead_W := (drop_filter_head?_eq_some_iff ht hlists he₀_lt).mpr he₀_W
      have hcontra : some k = some W[t] := he₀_T.2.2.symm.trans hhead_W
      exact hk (Option.some.inj hcontra)

private lemma liftPick?_drop_eq {n : ℕ} {W : List (Fin n)} {t : ℕ}
    (ht : t < W.length) {lists : Fin n → Fin n → List (Fin n)}
    (hlists : ∀ i j : Fin n, i < j →
      lists i j = (W.drop t).filter (fun x ↦ x = i ∨ x = j)) :
    liftPick? lists = some W[t] := by
  have ⟨hw, hne⟩ := liftHeadCount_drop_eq ht hlists
  rw [liftPick?_def]
  cases hfind : (List.finRange n).find? (fun k ↦ decide (liftHeadCount lists k = n - 1)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind W[t] (List.mem_finRange _)
    rw [hw] at hnone
    exact absurd (decide_eq_true rfl) hnone
  | some k =>
    have hsome := List.find?_some hfind
    rw [decide_eq_true_iff] at hsome
    by_contra hkw
    have hlt := hne k (fun h ↦ hkw (congrArg some h))
    omega

private lemma liftRun_drop_invariant {n : ℕ} (W : List (Fin n))
    {lists₀ : Fin n → Fin n → List (Fin n)}
    (h₀ : ∀ i j : Fin n, i < j → lists₀ i j = W.filter (fun x ↦ x = i ∨ x = j))
    (t : ℕ) (ht : t ≤ W.length) :
    (∀ i j : Fin n, i < j →
      (liftRun t lists₀).1 i j = (W.drop t).filter (fun x ↦ x = i ∨ x = j)) ∧
    (liftRun t lists₀).2 = W.take t := by
  induction t with
  | zero =>
    simpa using h₀
  | succ t ih =>
    have ht_lt : t < W.length := ht
    obtain ⟨ih_lists, ih_out⟩ := ih ht_lt.le
    have hpick := liftPick?_drop_eq ht_lt ih_lists
    rw [liftRun_succ, liftStep_def, hpick]
    dsimp only
    constructor
    · intro i j hij
      have hdrop : W.drop t = W[t] :: W.drop (t + 1) := (List.getElem_cons_drop ht_lt).symm
      rw [liftConsume_apply]
      by_cases hmem : W[t] = i ∨ W[t] = j
      · have hhead : ((liftRun t lists₀).1 i j).head? = some W[t] :=
          (drop_filter_head?_eq_some_iff ht_lt ih_lists hij).mpr hmem
        rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hhead h'), ih_lists i j hij, hdrop,
          List.filter_cons, decide_eq_true hmem]
        rfl
      · have hhead : ((liftRun t lists₀).1 i j).head? ≠ some W[t] := by
          intro hh
          exact hmem ((drop_filter_head?_eq_some_iff ht_lt ih_lists hij).mp hh)
        rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hhead), ih_lists i j hij, hdrop,
          List.filter_cons, decide_eq_false hmem]
        rfl
    · rw [ih_out, List.take_add_one, List.getElem?_eq_getElem ht_lt, Option.toList_some]

private lemma pairPeriodLists_eq_filter {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ k, 0 < p k) (hp_anti : Antitone p) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {i j : Fin n} (hij : i < j) :
    pairPeriodLists p c i j =
      (seqApportPrefix (fun k ↦ (p k : ℝ)) c ((∑ k, p k) / Finset.univ.gcd p)).filter
        (fun x ↦ x = i ∨ x = j) := by
  set d := Finset.univ.gcd p
  set P := (∑ k, p k) / d
  have hd_pos : 0 < d := by
    rw [Nat.pos_iff_ne_zero]
    exact Finset.gcd_ne_zero_iff.mpr ⟨0, Finset.mem_univ 0, (hp 0).ne'⟩
  have hP_sum : P = ∑ k, p k / d := (sum_div_gcd_eq_div_gcd hp).symm
  have hcnt := seqApportCount_mul_period hp hp_anti hc0 hc1 1
  simp only [one_mul] at hcnt
  have hcnt_i : seqApportCount (fun k ↦ (p k : ℝ)) c P i = p i / d := by
    rw [hP_sum]
    exact congrFun hcnt i
  have hcnt_j : seqApportCount (fun k ↦ (p k : ℝ)) c P j = p j / d := by
    rw [hP_sum]
    exact congrFun hcnt j
  have hdiv_add : p i / d + p j / d = (p i + p j) / d := by
    have hi : d * (p i / d) = p i := Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
    have hj : d * (p j / d) = p j := Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ j))
    have hij_eq : p i + p j = d * (p i / d + p j / d) := by rw [mul_add, hi, hj]
    rw [hij_eq, Nat.mul_div_cancel_left _ hd_pos]
  rw [seqApportPrefix_filter_pair (fun k ↦ (p k : ℝ)) hc0 P hij, hcnt_i, hcnt_j, hdiv_add,
    pairPeriodLists_apply]

private lemma liftRun_seqApportPrefix_invariant {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ k, 0 < p k) (hp_anti : Antitone p) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {t : ℕ} (ht : t ≤ (∑ i, p i) / Finset.univ.gcd p) :
    let W := seqApportPrefix (fun k ↦ (p k : ℝ)) c ((∑ i, p i) / Finset.univ.gcd p)
    (∀ i j : Fin n, i < j →
      (liftRun t (pairPeriodLists p c)).1 i j = (W.drop t).filter (fun x ↦ x = i ∨ x = j)) ∧
    (liftRun t (pairPeriodLists p c)).2 = W.take t := by
  intro W
  have hW_len : W.length = (∑ i, p i) / Finset.univ.gcd p := length_seqApportPrefix _ _ _
  have h0 : ∀ i j : Fin n, i < j →
      pairPeriodLists p c i j = W.filter (fun x ↦ x = i ∨ x = j) :=
    fun _ _ hij ↦ pairPeriodLists_eq_filter hp hp_anti hc0 hc1 hij
  exact liftRun_drop_invariant W h0 t (hW_len.symm ▸ ht)

/-- **Theorem `lifting` (unique greedy choice at step `t`)**: for every `t < P`, `liftPick?`
selects the exact party `seqApport p c t` receiving the `(t + 1)`-th seat. -/
theorem liftPick?_eq_some_seqApport {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ k, 0 < p k) (hp_anti : Antitone p) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {t : ℕ} (ht : t < (∑ i, p i) / Finset.univ.gcd p) :
    liftPick? (liftRun t (pairPeriodLists p c)).1 =
      some (seqApport (fun k ↦ (p k : ℝ)) c t) := by
  have htW : t < (seqApportPrefix (fun k ↦ (p k : ℝ)) c
      ((∑ i, p i) / Finset.univ.gcd p)).length := by
    rw [length_seqApportPrefix]; exact ht
  have hinv := (liftRun_seqApportPrefix_invariant hp hp_anti hc0 hc1 ht.le).1
  have hpick := liftPick?_drop_eq htW hinv
  have hWt : (seqApportPrefix (fun k ↦ (p k : ℝ)) c
      ((∑ i, p i) / Finset.univ.gcd p))[t] =
      seqApport (fun k ↦ (p k : ℝ)) c t := getElem_seqApportPrefix _ _ _ htW
  rwa [hWt] at hpick

/-- **Theorem `lifting` (uniqueness of count `n - 1`)**: at every step `t < P`,
`seqApport p c t` is the unique party whose head count equals `n - 1`. -/
theorem liftHeadCount_eq_sub_one_iff {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ k, 0 < p k) (hp_anti : Antitone p) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {t : ℕ} (ht : t < (∑ i, p i) / Finset.univ.gcd p) (k : Fin n) :
    liftHeadCount (liftRun t (pairPeriodLists p c)).1 k = n - 1 ↔
      k = seqApport (fun k ↦ (p k : ℝ)) c t := by
  have htW : t < (seqApportPrefix (fun k ↦ (p k : ℝ)) c
      ((∑ i, p i) / Finset.univ.gcd p)).length := by
    rw [length_seqApportPrefix]; exact ht
  have hinv := (liftRun_seqApportPrefix_invariant hp hp_anti hc0 hc1 ht.le).1
  obtain ⟨hw, hne⟩ := liftHeadCount_drop_eq htW hinv
  have hWt : (seqApportPrefix (fun k ↦ (p k : ℝ)) c
      ((∑ i, p i) / Finset.univ.gcd p))[t] =
      seqApport (fun k ↦ (p k : ℝ)) c t := getElem_seqApportPrefix _ _ _ htW
  rw [hWt] at hw hne
  constructor
  · intro hk
    by_contra hne_w
    have hlt := hne k hne_w
    omega
  · rintro rfl
    exact hw

/-- **Theorem `lifting` (run output)**: running `liftRun` for `P = (∑ i, p i) / gcd p` steps
produces `seqApportPrefix p c P`. -/
theorem liftRun_period_snd {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ k, 0 < p k) (hp_anti : Antitone p) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (liftRun ((∑ i, p i) / Finset.univ.gcd p) (pairPeriodLists p c)).2 =
      seqApportPrefix (fun k ↦ (p k : ℝ)) c ((∑ i, p i) / Finset.univ.gcd p) := by
  have hinv := (liftRun_seqApportPrefix_invariant hp hp_anti hc0 hc1 le_rfl).2
  rw [hinv, List.take_of_length_le (length_seqApportPrefix _ _ _).le]

/-- **Theorem `lifting` (output equality)**: running the lifting algorithm for `P = (∑ i, p i)
/ gcd p` steps produces `seqApportPrefix p c P`. -/
theorem liftAlgorithm_eq_seqApportPrefix {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ k, 0 < p k) (hp_anti : Antitone p) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    liftAlgorithm p c =
      seqApportPrefix (fun k ↦ (p k : ℝ)) c ((∑ i, p i) / Finset.univ.gcd p) := by
  rw [liftAlgorithm_def]
  exact liftRun_period_snd hp hp_anti hc0 hc1

/-- **Theorem `lifting` (exhaustion)**: after `P` steps, every pairwise list `(i, j)` with
`i < j` is empty. -/
theorem liftRun_empties_lists {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ k, 0 < p k) (hp_anti : Antitone p) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {i j : Fin n} (hij : i < j) :
    (liftRun ((∑ k, p k) / Finset.univ.gcd p) (pairPeriodLists p c)).1 i j = [] := by
  have hinv := (liftRun_seqApportPrefix_invariant hp hp_anti hc0 hc1 le_rfl).1 i j hij
  rw [hinv, List.drop_eq_nil_of_le (length_seqApportPrefix _ _ _).le, List.filter_nil]

/-- The word produced by `liftAlgorithm p c` has length `(∑ i, p i) / gcd p`. -/
lemma length_liftAlgorithm {n : ℕ} [NeZero n] {p : Fin n → ℕ} (hp : ∀ k, 0 < p k)
    (hp_anti : Antitone p) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (liftAlgorithm p c).length = (∑ i, p i) / Finset.univ.gcd p := by
  rw [liftAlgorithm_eq_seqApportPrefix hp hp_anti hc0 hc1, length_seqApportPrefix]

private lemma period_pos_of_pos {n : ℕ} [NeZero n] {p : Fin n → ℕ} (hp : ∀ k, 0 < p k) :
    0 < (∑ i, p i) / Finset.univ.gcd p := by
  rw [← sum_div_gcd_eq_div_gcd hp]
  have hd_pos : 0 < Finset.univ.gcd p := by
    rw [Nat.pos_iff_ne_zero]
    exact Finset.gcd_ne_zero_iff.mpr ⟨0, Finset.mem_univ 0, (hp 0).ne'⟩
  exact Finset.sum_pos
    (fun i _ ↦ Nat.div_pos (Nat.le_of_dvd (hp i) (Finset.gcd_dvd (Finset.mem_univ i))) hd_pos)
    Finset.univ_nonempty

/-- Because `seqApport p c` is periodic with period `P = (∑ i, p i) / gcd p`, every term of the
infinite sequence is directly given by modular indexing into `liftAlgorithm p c`. -/
theorem seqApport_eq_getElem_liftAlgorithm {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ k, 0 < p k) (hp_anti : Antitone p) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (t : ℕ) :
    seqApport (fun k ↦ (p k : ℝ)) c t =
      (liftAlgorithm p c)[t % (liftAlgorithm p c).length]'(Nat.mod_lt t (by
        rw [length_liftAlgorithm hp hp_anti hc0 hc1]
        exact period_pos_of_pos hp)) := by
  have hper := seqApport_periodic hp hp_anti hc0 hc1
  rw [sum_div_gcd_eq_div_gcd hp] at hper
  have hmod : seqApport (fun k ↦ (p k : ℝ)) c t =
      seqApport (fun k ↦ (p k : ℝ)) c (t % ((∑ i, p i) / Finset.univ.gcd p)) := by
    conv_lhs => rw [← Nat.mod_add_div t ((∑ i, p i) / Finset.univ.gcd p), mul_comm]
    exact (hper.nat_mul _) _
  rw [hmod]
  simp only [liftAlgorithm_eq_seqApportPrefix hp hp_anti hc0 hc1, length_seqApportPrefix,
    getElem_seqApportPrefix]

/-- Two infinite sequences `ℕ → Fin n` with identical pairwise extractions `extractPair` are
equal. -/
theorem eq_of_extractPair_eq {n : ℕ} {S₁ S₂ : ℕ → Fin n}
    (h : ∀ i j : Fin n, i < j → extractPair S₁ i j = extractPair S₂ i j) :
    S₁ = S₂ := by
  classical
  funext t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_contra hne
    set i := min (S₁ t) (S₂ t)
    set j := max (S₁ t) (S₂ t)
    have hij : i < j := min_lt_max.mpr hne
    set Q₁ : ℕ → Prop := fun u ↦ S₁ u = i ∨ S₁ u = j
    set Q₂ : ℕ → Prop := fun u ↦ S₂ u = i ∨ S₂ u = j
    have hcnt : Nat.count Q₁ t = Nat.count Q₂ t := by
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      congr 1
      refine Finset.filter_congr fun u hu ↦ ?_
      rw [Finset.mem_range] at hu
      simp only [Q₁, Q₂, ih u hu]
    set m := Nat.count Q₁ t
    have hQ₁t : Q₁ t := by
      rcases lt_or_gt_of_ne hne with h12 | h21
      · left; exact (min_eq_left h12.le).symm
      · right; exact (max_eq_left h21.le).symm
    have hQ₂t : Q₂ t := by
      rcases lt_or_gt_of_ne hne with h12 | h21
      · right; exact (max_eq_right h12.le).symm
      · left; exact (min_eq_right h21.le).symm
    have hnth₁ : Nat.nth Q₁ m = t := Nat.nth_count hQ₁t
    have hnth₂ : Nat.nth Q₂ m = t := by
      rw [hcnt]
      exact Nat.nth_count hQ₂t
    have heq := congrFun (h i j hij) m
    rw [extractPair_apply, extractPair_apply] at heq
    change (if S₁ (Nat.nth Q₁ m) = i then (0 : Fin 2) else 1) =
      (if S₂ (Nat.nth Q₂ m) = i then (0 : Fin 2) else 1) at heq
    rw [hnth₁, hnth₂] at heq
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hi1 : S₁ t = i := (min_eq_left h12.le).symm
      have hi2 : S₂ t ≠ i := by rw [← hi1]; exact Ne.symm hne
      simp [hi1, hi2] at heq
    · have hi2 : S₂ t = i := (min_eq_right h21.le).symm
      have hi1 : S₁ t ≠ i := by rw [← hi2]; exact hne
      simp [hi1, hi2] at heq

/-- Any sequence `S : ℕ → Fin n` whose pairwise extractions match the 2-party stationary
sequential apportionments for `p` and `c` is equal to `seqApport p c`. -/
theorem seqApport_eq_of_extractPair_eq {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : ∀ k, 0 < p k) {c : ℝ} (hc : 0 ≤ c) {S : ℕ → Fin n}
    (h : ∀ i j : Fin n, i < j → extractPair S i j = seqApport (pairVotes p i j) c) :
    S = seqApport p c := by
  refine eq_of_extractPair_eq fun i j hij ↦ ?_
  rw [h i j hij, extractPair_seqApport hp hc hij]

-- Suppress false-positive `defsWithUnderscore` triggered by the `arxiv_2512_20686` namespace.
attribute [nolint defsWithUnderscore]
  pairEmb pairOrderEmb pairVotes pairNatVotes extractPair pairPeriodLists
  liftHeadCount liftPick? liftConsume liftStep liftRun liftAlgorithm

end Papers.arxiv_2512_20686
