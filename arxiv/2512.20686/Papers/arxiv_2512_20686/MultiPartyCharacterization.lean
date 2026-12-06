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

public import Papers.arxiv_2512_20686.TwoPartyStructure
public import Papers.arxiv_2512_20686.MultiPartyLifting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pairwise Characterization of Multi-Party Apportionment Sequences

This module formalizes the pairwise structural properties and characterization of multi-party
sequential apportionment sequences in Section 4 of `arXiv:2512.20686v2` under standard Lean
axioms:
1. Equivalence between restricted pair vote vectors (`pairVotes`, `pairNatVotes`) and two-party
   vote vectors (`twoPartyVotes`, `twoPartyNatVotes`), together with the alternating seat sequence
   for equal-vote pairs (`seqApportCount_twoParty_same`, `seqApport_twoParty_same`,
   `extractPair_seqApport_of_eq`).
2. Multi-party non-consecutive seat properties for smaller parties
   (`exists_earlier_seat_of_lt_votes`, `no_two_between_of_lt_votes`,
   `no_two_before_next_seat_of_lt_votes`, `seqApportCount_le_succ_before_next_seat`), extending
   the two-party separation property via pairwise consistency.
3. Reduced coprime pairwise vote totals (`reducedVotes₁`, `reducedVotes₂`) and positive-scaling
   reduction (`seqApport_twoPartyVotes_reducedVotes`, `seqApport_pairVotes_eq_reducedVotes`).
4. Pairwise characterization of `n`-party stationary apportionment sequences: both fixed-vote
   forms (`seqApport_eq_of_pairwise_twoPartySeq_iff`,
   `seqApport_eq_of_pairwise_satisfiesGapBounds_iff`, `setOf_mem_Icc_seqApport_eq`,
   `exists_cutPoint_seqApport_iff_pairwise`, `seqApport_eq_iff_pairwise_antitone`,
   `exists_cutPoint_seqApport_iff_pairwise_antitone`) and the vote-free Theorem 7
   characterizations from period counts (`periodCount`, `eq_smul_periodCount_of_seqApport_eq`,
   `exists_votes_cutPoint_seqApport_iff_pairwise`, `seqApport_periodCount_eq_of_mem_inter`,
   `exists_votes_cutPoint_seqApport_iff_pairwise_antitone`,
   `seqApport_periodCount_eq_of_mem_inter_antitone`), together with concrete errata
   counterexamples and a three-party instantiation on `p = ![16, 11, 7]`.

## Main declarations
* `Papers.«arxiv-2512.20686».pairVotes_eq_twoPartyVotes`, `pairNatVotes_eq_twoPartyNatVotes`:
  identification of pairwise restrictions with two-party vote vectors.
* `Papers.«arxiv-2512.20686».seqApport_twoParty_same`: equal positive votes alternate
  `0, 1, 0, 1, ...` for every `c ≥ 0`.
* `Papers.«arxiv-2512.20686».no_two_between_of_lt_votes`, `no_two_before_next_seat_of_lt_votes`,
  `seqApportCount_le_succ_before_next_seat`: multi-party separation between seats of a smaller
  party when `p ℓ < p k`.
* `Papers.«arxiv-2512.20686».reducedVotes₁`, `reducedVotes₂`: coprime reduced pairwise votes
  `p i / gcd(p i, p j)` and `p j / gcd(p i, p j)`.
* `Papers.«arxiv-2512.20686».seqApport_eq_of_pairwise_twoPartySeq_iff`: cut-point membership
  equivalence with the intersection of pairwise `gapInterval`s.
* `Papers.«arxiv-2512.20686».exists_cutPoint_seqApport_iff_pairwise`: fixed-vote pairwise
  characterization of `n`-party stationary sequences for `StrictAnti p`.
* `Papers.«arxiv-2512.20686».exists_cutPoint_seqApport_iff_pairwise_antitone`: fixed-vote general
  pairwise characterization for `Antitone p`, incorporating equal-vote pairs.
* `Papers.«arxiv-2512.20686».periodCount`, `eq_smul_periodCount_of_seqApport_eq`:
  period-count vector `q_i` of a periodic sequence and proportionality of any generating positive
  real vote vector.
* `Papers.«arxiv-2512.20686».exists_votes_cutPoint_seqApport_iff_pairwise`,
  `seqApport_periodCount_eq_of_mem_inter`: vote-free Theorem 7 characterization for periodic
  sequences with strictly decreasing positive period counts `q_i`.
* `Papers.«arxiv-2512.20686».exists_votes_cutPoint_seqApport_iff_pairwise_antitone`,
  `seqApport_periodCount_eq_of_mem_inter_antitone`: vote-free Theorem 7 characterization for
  antitone positive period counts allowing equal-count ties.
* `Papers.«arxiv-2512.20686».characterization_errata_counterexample`: concrete counterexample
  (`n = 2`, `p = ![7, 3]`, `S = twoPartySeq 7 3 ![2, 3, 2]`) showing that omitting `[0, 1]` from
  the nonempty intersection condition makes the characterization false.

## Source correspondence
* `jones-wilson-arxiv2.tex`, Section 4:
  Proposition 8 and Theorem 7.
-/

public section

namespace Papers.arxiv_2512_20686

/-! ### Pairwise Vote Bridges and Equal-Vote Two-Party Apportionment -/

@[simp]
lemma pairVotes_eq_twoPartyVotes {n : ℕ} (p : Fin n → ℝ) (i j : Fin n) :
    pairVotes p i j = twoPartyVotes (p i) (p j) := by
  rw [pairVotes_def, twoPartyVotes_def]

@[simp]
lemma pairNatVotes_eq_twoPartyNatVotes {n : ℕ} (p : Fin n → ℕ) (i j : Fin n) :
    pairNatVotes p i j = twoPartyNatVotes (p i) (p j) := by
  rw [pairNatVotes_def, twoPartyNatVotes_def]

private lemma stationaryWinner_twoParty_same_even {q c : ℝ} (hc : 0 ≤ c) (r : ℕ) :
    stationaryWinner (twoPartyVotes q q) c (twoPartyNatVotes r r) = 0 := by
  rw [stationaryWinner_eq_iff hc]
  intro j hj
  have hj1 : j = 1 := by fin_cases j <;> [exact absurd rfl hj; rfl]
  subst hj1
  by_cases hrc : (r : ℝ) + c = 0
  · exact (stationaryBeats_zero_zero_iff (twoPartyVotes_antitone le_rfl)
      (by simpa using hrc) (by simpa using hrc)).mpr Fin.zero_lt_one
  · have hpos : 0 < (r : ℝ) + c := lt_of_le_of_ne (by positivity) (Ne.symm hrc)
    rw [stationaryBeats_iff_of_pos (by simpa using hpos) (by simpa using hpos)]
    exact Or.inr ⟨by simp, Fin.zero_lt_one⟩

private lemma stationaryWinner_twoParty_same_odd {q c : ℝ} (hq : 0 < q) (hc : 0 ≤ c) (r : ℕ) :
    stationaryWinner (twoPartyVotes q q) c (twoPartyNatVotes (r + 1) r) = 1 := by
  rw [stationaryWinner_eq_iff hc]
  intro j hj
  have hj0 : j = 0 := by fin_cases j <;> [rfl; exact absurd rfl hj]
  subst hj0
  have hpos0 : 0 < ((r + 1 : ℕ) : ℝ) + c := by positivity
  by_cases hrc : (r : ℝ) + c = 0
  · exact stationaryBeats_of_zero_pos (by simpa using hrc) (by simpa using hpos0.ne')
  · have hpos1 : 0 < (r : ℝ) + c := lt_of_le_of_ne (by positivity) (Ne.symm hrc)
    rw [stationaryBeats_iff_of_pos (by simpa using hpos1) (by simpa using hpos0)]
    left
    simp only [twoPartyVotes_zero, twoPartyVotes_one, twoPartyNatVotes_zero,
      twoPartyNatVotes_one, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- For two parties with equal positive vote total `0 < q` and any `0 ≤ c`, after `m` seats
party `0` has `(m + 1) / 2` seats and party `1` has `m / 2` seats. -/
theorem seqApportCount_twoParty_same {q : ℝ} (hq : 0 < q) {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    seqApportCount (twoPartyVotes q q) c m = twoPartyNatVotes ((m + 1) / 2) (m / 2) := by
  induction m with
  | zero =>
    ext k; fin_cases k <;> simp
  | succ m ih =>
    have hwin : seqApport (twoPartyVotes q q) c m = if m % 2 = 0 then 0 else 1 := by
      rw [seqApport_def, ih]
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · have heq : (m + 1) / 2 = m / 2 := by omega
        rw [heq, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
        exact stationaryWinner_twoParty_same_even hc (m / 2)
      · have heq : (m + 1) / 2 = m / 2 + 1 := by omega
        rw [heq, ite_eq_right_iff.mpr (fun h ↦ by omega)]
        exact stationaryWinner_twoParty_same_odd hq hc (m / 2)
    ext k
    rw [seqApportCount_succ_apply, ih, hwin]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, twoPartyNatVotes_zero,
      twoPartyNatVotes_one] <;> split_ifs <;> omega

/-- For two parties with equal positive vote total `0 < q` and any `0 ≤ c`, the sequential
apportionment sequence alternates `0, 1, 0, 1, ...` by smallest-index tie-breaking. -/
theorem seqApport_twoParty_same {q : ℝ} (hq : 0 < q) {c : ℝ} (hc : 0 ≤ c) :
    seqApport (twoPartyVotes q q) c = fun m ↦ if m % 2 = 0 then 0 else 1 := by
  funext m
  rw [seqApport_def, seqApportCount_twoParty_same hq hc m]
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · have heq : (m + 1) / 2 = m / 2 := by omega
    rw [heq, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
    exact stationaryWinner_twoParty_same_even hc (m / 2)
  · have heq : (m + 1) / 2 = m / 2 + 1 := by omega
    rw [heq, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    exact stationaryWinner_twoParty_same_odd hq hc (m / 2)

/-- Extracting an ordered pair `i < j` with equal positive votes `p i = p j` from `seqApport p c`
yields the alternating sequence `0, 1, 0, 1, ...`. -/
theorem extractPair_seqApport_of_eq {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp : ∀ m, 0 < p m)
    {c : ℝ} (hc : 0 ≤ c) {i j : Fin n} (hij : i < j) (hpij : p i = p j) :
    extractPair (seqApport p c) i j = fun m ↦ if m % 2 = 0 then 0 else 1 := by
  rw [extractPair_seqApport hp hc hij, pairVotes_eq_twoPartyVotes, hpij]
  exact seqApport_twoParty_same (hp j) hc

/-! ### Multi-Party Separation for Smaller Parties -/

private lemma lt_index_of_lt_votes {n : ℕ} {p : Fin n → ℝ} (hp_anti : Antitone p)
    {k ℓ : Fin n} (hp_lt : p ℓ < p k) : k < ℓ := by
  by_contra hle
  exact (not_lt_of_ge (hp_anti (not_lt.mp hle))) hp_lt

/-- Under antitone positive votes and `0 ≤ c`, if `p ℓ < p k` and party `ℓ` receives a seat at
step `t`, then party `k` has already received a seat at some earlier step `u < t`. -/
theorem exists_earlier_seat_of_lt_votes {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : ∀ m, 0 < p m) (hp_anti : Antitone p) {c : ℝ} (hc : 0 ≤ c)
    {k ℓ : Fin n} (hp_lt : p ℓ < p k) {t : ℕ} (hℓ : seqApport p c t = ℓ) :
    ∃ u < t, seqApport p c u = k := by
  classical
  have hkℓ : k < ℓ := lt_index_of_lt_votes hp_anti hp_lt
  set Q : ℕ → Prop := fun u ↦ seqApport p c u = k ∨ seqApport p c u = ℓ
  have hinf : (Set.ofPred Q).Infinite :=
    (infinite_seqApport_eq hp hc k).mono fun u hu ↦ Or.inl hu
  set u₀ := Nat.nth Q 0
  have hext0 := congrFun (extractPair_seqApport hp hc hkℓ) 0
  rw [extractPair_apply, pairVotes_eq_twoPartyVotes,
    seqApport_zero (twoPartyVotes_antitone hp_lt.le) hc] at hext0
  have hu₀_k : seqApport p c u₀ = k := by
    by_contra hne
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hext0
    exact Fin.zero_ne_one hext0.symm
  have hQt : Q t := Or.inr hℓ
  have hu₀_le : u₀ ≤ t := by
    rw [← Nat.nth_count hQt]
    exact Nat.nth_monotone hinf (Nat.zero_le _)
  have hu₀_ne : u₀ ≠ t := fun heq ↦ hkℓ.ne (hu₀_k.symm.trans (heq ▸ hℓ))
  exact ⟨u₀, lt_of_le_of_ne hu₀_le hu₀_ne, hu₀_k⟩

/-- Under antitone positive votes and `0 ≤ c`, if `p ℓ < p k`, party `ℓ` never receives two seats
at steps `t₁ < t₂` without party `k` receiving a seat strictly between `t₁` and `t₂`. -/
theorem no_two_between_of_lt_votes {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : ∀ m, 0 < p m) (hp_anti : Antitone p) {c : ℝ} (hc : 0 ≤ c)
    {k ℓ : Fin n} (hp_lt : p ℓ < p k) {t₁ t₂ : ℕ} (ht : t₁ < t₂)
    (hℓ₁ : seqApport p c t₁ = ℓ) (hℓ₂ : seqApport p c t₂ = ℓ) :
    ∃ u, t₁ < u ∧ u < t₂ ∧ seqApport p c u = k := by
  classical
  have hkℓ : k < ℓ := lt_index_of_lt_votes hp_anti hp_lt
  set Q : ℕ → Prop := fun u ↦ seqApport p c u = k ∨ seqApport p c u = ℓ
  have hinf : (Set.ofPred Q).Infinite :=
    (infinite_seqApport_eq hp hc k).mono fun u hu ↦ Or.inl hu
  have hQt₁ : Q t₁ := Or.inr hℓ₁
  have hQt₂ : Q t₂ := Or.inr hℓ₂
  set m := Nat.count Q t₁
  have hnth_m : Nat.nth Q m = t₁ := Nat.nth_count hQt₁
  set u := Nat.nth Q (m + 1)
  have ht₁_lt_u : t₁ < u := by
    rw [← hnth_m]
    exact Nat.nth_strictMono hinf (Nat.lt_succ_self m)
  have hu_le_t₂ : u ≤ t₂ :=
    (Nat.nth_add_one_le_iff hinf hQt₂).mpr (hnth_m.symm ▸ ht)
  rcases Nat.nth_mem_of_infinite hinf (m + 1) with huk | huℓ
  · have huk' : seqApport p c u = k := huk
    have hu_ne : u ≠ t₂ := fun heq ↦ hkℓ.ne (huk'.symm.trans (heq ▸ hℓ₂.symm).symm)
    exact ⟨u, ht₁_lt_u, lt_of_le_of_ne hu_le_t₂ hu_ne, huk'⟩
  · exfalso
    have hext := extractPair_seqApport hp hc hkℓ
    have hm0 : seqApport (twoPartyVotes (p k) (p ℓ)) c m = 1 := by
      have h := congrFun hext m
      rw [extractPair_apply, pairVotes_eq_twoPartyVotes] at h
      change (if seqApport p c (Nat.nth Q m) = k then (0 : Fin 2) else 1) = _ at h
      rw [hnth_m, hℓ₁, ite_eq_right_iff.mpr (fun hk ↦ absurd hk.symm hkℓ.ne)] at h
      exact h.symm
    have hm1 : seqApport (twoPartyVotes (p k) (p ℓ)) c (m + 1) = 1 := by
      have h := congrFun hext (m + 1)
      rw [extractPair_apply, pairVotes_eq_twoPartyVotes] at h
      change (if seqApport p c u = k then (0 : Fin 2) else 1) = _ at h
      rw [huℓ, ite_eq_right_iff.mpr (fun hk ↦ absurd hk.symm hkℓ.ne)] at h
      exact h.symm
    exact twoParty_no_two_in_a_row (hp ℓ) hp_lt hc m ⟨hm0, hm1⟩

/-- Under antitone positive votes and `0 ≤ c`, if `p ℓ < p k` and party `k` receives no seat
strictly between `t₀` and `t₂`, then party `ℓ` cannot receive two seats at `t₀ < t₁ < t₂`. -/
theorem no_two_before_next_seat_of_lt_votes {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : ∀ m, 0 < p m) (hp_anti : Antitone p) {c : ℝ} (hc : 0 ≤ c)
    {k ℓ : Fin n} (hp_lt : p ℓ < p k) {t₀ t₁ t₂ : ℕ}
    (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂)
    (hno : ∀ u, t₀ < u → u < t₂ → seqApport p c u ≠ k) :
    ¬ (seqApport p c t₁ = ℓ ∧ seqApport p c t₂ = ℓ) := by
  rintro ⟨hℓ₁, hℓ₂⟩
  obtain ⟨u, hu₁, hu₂, huk⟩ := no_two_between_of_lt_votes hp hp_anti hc hp_lt ht₁₂ hℓ₁ hℓ₂
  exact hno u (lt_trans ht₀₁ hu₁) hu₂ huk

/-- Seat-count form of multi-party separation: if `p ℓ < p k`, party `k` receives seat `t₀`, and
at house size `h` party `k` has not yet received another seat (`seqApportCount p c h k ≤
seqApportCount p c t₀ k + 1`), then party `ℓ` has gained at most one seat since `t₀`. -/
theorem seqApportCount_le_succ_before_next_seat {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : ∀ m, 0 < p m) (hp_anti : Antitone p) {c : ℝ} (hc : 0 ≤ c)
    {k ℓ : Fin n} (hp_lt : p ℓ < p k) {t₀ h : ℕ}
    (ht₀ : seqApport p c t₀ = k)
    (hk : seqApportCount p c h k ≤ seqApportCount p c t₀ k + 1) :
    seqApportCount p c h ℓ ≤ seqApportCount p c t₀ ℓ + 1 := by
  by_contra hgt
  have hkℓ : k ≠ ℓ := (lt_index_of_lt_votes hp_anti hp_lt).ne
  have hlt1 : seqApportCount p c t₀ ℓ < seqApportCount p c h ℓ := by omega
  have hlt2 : seqApportCount p c t₀ ℓ + 1 < seqApportCount p c h ℓ := by omega
  obtain ⟨t₁, ht₁_h, hst₁, hct₁⟩ := exists_step_eq_of_lt_seqApportCount hlt1
  obtain ⟨t₂, ht₂_h, hst₂, hct₂⟩ := exists_step_eq_of_lt_seqApportCount hlt2
  have ht₀_lt_t₁ : t₀ < t₁ := by
    rcases lt_trichotomy t₀ t₁ with hlt | rfl | hgt'
    · exact hlt
    · exact absurd (ht₀.symm.trans hst₁) hkℓ
    · have hmono := seqApportCount_mono p c ℓ (Nat.succ_le_of_lt hgt')
      dsimp only at hmono
      rw [seqApportCount_succ_apply, ite_eq_left_iff.mpr (fun h' ↦ absurd hst₁.symm h'), hct₁]
        at hmono
      omega
  have ht₁_lt_t₂ : t₁ < t₂ := by
    by_contra hle
    have hmono := seqApportCount_mono p c ℓ (not_lt.mp hle)
    dsimp only at hmono
    omega
  obtain ⟨u, ht₁_u, hu_t₂, hsu⟩ :=
    no_two_between_of_lt_votes hp hp_anti hc hp_lt ht₁_lt_t₂ hst₁ hst₂
  have hcnt_t₀1 : seqApportCount p c (t₀ + 1) k = seqApportCount p c t₀ k + 1 := by
    rw [seqApportCount_succ_apply, ite_eq_left_iff.mpr (fun h' ↦ absurd ht₀.symm h')]
  have hcnt_u : seqApportCount p c t₀ k + 1 ≤ seqApportCount p c u k := by
    rw [← hcnt_t₀1]
    exact seqApportCount_mono p c k (by omega : t₀ + 1 ≤ u)
  have hcnt_u1 : seqApportCount p c (u + 1) k = seqApportCount p c u k + 1 := by
    rw [seqApportCount_succ_apply, ite_eq_left_iff.mpr (fun h' ↦ absurd hsu.symm h')]
  have hcnt_h : seqApportCount p c (u + 1) k ≤ seqApportCount p c h k :=
    seqApportCount_mono p c k (by omega : u + 1 ≤ h)
  omega

/-! ### Reduced Pairwise Votes and Scaling Invariance -/

/-- First coprime reduced vote total `p i / Nat.gcd (p i) (p j)` for the pair `(i, j)`. -/
def reducedVotes₁ {n : ℕ} (p : Fin n → ℕ) (i j : Fin n) : ℕ :=
  p i / Nat.gcd (p i) (p j)

lemma reducedVotes₁_def {n : ℕ} (p : Fin n → ℕ) (i j : Fin n) :
    reducedVotes₁ p i j = p i / Nat.gcd (p i) (p j) := by
  unfold reducedVotes₁; rfl

/-- Second coprime reduced vote total `p j / Nat.gcd (p i) (p j)` for the pair `(i, j)`. -/
def reducedVotes₂ {n : ℕ} (p : Fin n → ℕ) (i j : Fin n) : ℕ :=
  p j / Nat.gcd (p i) (p j)

lemma reducedVotes₂_def {n : ℕ} (p : Fin n → ℕ) (i j : Fin n) :
    reducedVotes₂ p i j = p j / Nat.gcd (p i) (p j) := by
  unfold reducedVotes₂; rfl

lemma gcd_mul_reducedVotes₁ {n : ℕ} (p : Fin n → ℕ) (i j : Fin n) :
    Nat.gcd (p i) (p j) * reducedVotes₁ p i j = p i := by
  rw [reducedVotes₁_def]
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_left (p i) (p j))

lemma gcd_mul_reducedVotes₂ {n : ℕ} (p : Fin n → ℕ) (i j : Fin n) :
    Nat.gcd (p i) (p j) * reducedVotes₂ p i j = p j := by
  rw [reducedVotes₂_def]
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_right (p i) (p j))

lemma reducedVotes₁_pos {n : ℕ} {p : Fin n → ℕ} (hp : ∀ m, 0 < p m) (i j : Fin n) :
    0 < reducedVotes₁ p i j := by
  rw [reducedVotes₁_def]
  exact Nat.div_pos (Nat.le_of_dvd (hp i) (Nat.gcd_dvd_left (p i) (p j)))
    (Nat.gcd_pos_of_pos_left (p j) (hp i))

lemma reducedVotes₂_pos {n : ℕ} {p : Fin n → ℕ} (hp : ∀ m, 0 < p m) (i j : Fin n) :
    0 < reducedVotes₂ p i j := by
  rw [reducedVotes₂_def]
  exact Nat.div_pos (Nat.le_of_dvd (hp j) (Nat.gcd_dvd_right (p i) (p j)))
    (Nat.gcd_pos_of_pos_right (p i) (hp j))

lemma reducedVotes₂_le_reducedVotes₁ {n : ℕ} {p : Fin n → ℕ} (hp_anti : Antitone p)
    {i j : Fin n} (hij : i ≤ j) :
    reducedVotes₂ p i j ≤ reducedVotes₁ p i j := by
  rw [reducedVotes₁_def, reducedVotes₂_def]
  exact Nat.div_le_div_right (hp_anti hij)

lemma reducedVotes₂_lt_reducedVotes₁_of_lt {n : ℕ} {p : Fin n → ℕ} {i j : Fin n}
    (hlt : p j < p i) :
    reducedVotes₂ p i j < reducedVotes₁ p i j := by
  have hmul : Nat.gcd (p i) (p j) * reducedVotes₂ p i j <
      Nat.gcd (p i) (p j) * reducedVotes₁ p i j := by
    rwa [gcd_mul_reducedVotes₂, gcd_mul_reducedVotes₁]
  exact lt_of_mul_lt_mul_left' hmul

lemma reducedVotes₂_lt_reducedVotes₁ {n : ℕ} {p : Fin n → ℕ} (hp_strict : StrictAnti p)
    {i j : Fin n} (hij : i < j) :
    reducedVotes₂ p i j < reducedVotes₁ p i j :=
  reducedVotes₂_lt_reducedVotes₁_of_lt (hp_strict hij)

lemma coprime_reducedVotes {n : ℕ} {p : Fin n → ℕ} (hp : ∀ m, 0 < p m) (i j : Fin n) :
    Nat.Coprime (reducedVotes₁ p i j) (reducedVotes₂ p i j) := by
  set d := Nat.gcd (p i) (p j)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (p j) (hp i)
  have hmul : d * Nat.gcd (reducedVotes₁ p i j) (reducedVotes₂ p i j) = d * 1 := by
    rw [← Nat.gcd_mul_left, gcd_mul_reducedVotes₁, gcd_mul_reducedVotes₂, mul_one]
  exact Nat.mul_left_cancel hd_pos hmul

/-- Two-party stationary sequential apportionment for `(p i, p j)` coincides with that of the
coprime reduced pair `(reducedVotes₁ p i j, reducedVotes₂ p i j)` for all `0 ≤ c`. -/
theorem seqApport_twoPartyVotes_reducedVotes {n : ℕ} {p : Fin n → ℕ} (hp : ∀ m, 0 < p m)
    {c : ℝ} (hc : 0 ≤ c) (i j : Fin n) :
    seqApport (twoPartyVotes (p i : ℝ) (p j)) c =
      seqApport (twoPartyVotes (reducedVotes₁ p i j : ℝ) (reducedVotes₂ p i j)) c := by
  set d := Nat.gcd (p i) (p j)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast Nat.gcd_pos_of_pos_left (p j) (hp i)
  have hsmul : twoPartyVotes (p i : ℝ) (p j) =
      fun k ↦ (d : ℝ) * twoPartyVotes (reducedVotes₁ p i j : ℝ) (reducedVotes₂ p i j) k := by
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, twoPartyVotes_zero]
      exact_mod_cast (gcd_mul_reducedVotes₁ p i j).symm
    · simp only [Fin.mk_one, Fin.isValue, twoPartyVotes_one]
      exact_mod_cast (gcd_mul_reducedVotes₂ p i j).symm
  rw [hsmul, seqApport_smul _ hc hd_pos]

/-- Pairwise stationary sequential apportionment for `pairVotes p i j` coincides with that of the
coprime reduced two-party votes `(reducedVotes₁ p i j, reducedVotes₂ p i j)` for all `0 ≤ c`. -/
theorem seqApport_pairVotes_eq_reducedVotes {n : ℕ} {p : Fin n → ℕ} (hp : ∀ m, 0 < p m)
    {c : ℝ} (hc : 0 ≤ c) (i j : Fin n) :
    seqApport (pairVotes (fun m ↦ (p m : ℝ)) i j) c =
      seqApport (twoPartyVotes (reducedVotes₁ p i j : ℝ) (reducedVotes₂ p i j)) c := by
  rw [pairVotes_eq_twoPartyVotes]
  exact seqApport_twoPartyVotes_reducedVotes hp hc i j

/-! ### Pairwise Characterization of Multi-Party Stationary Sequences -/

/-- For positive strictly decreasing integer votes `p` and any sequence `S : ℕ → Fin n` whose
pairwise extractions `extractPair S i j` (`i < j`) are periodic block sequences `twoPartySeq` with
positive exponents summing to at most `reducedVotes₁ p i j`, a cut point `0 ≤ c` generates `S` if
and only if `c` lies in the intersection of all pairwise `gapInterval`s. -/
theorem seqApport_eq_of_pairwise_twoPartySeq_iff {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ m, 0 < p m) (hp_strict : StrictAnti p) {S : ℕ → Fin n}
    {K : (i j : Fin n) → Fin (reducedVotes₂ p i j) → ℕ}
    (hpair : ∀ i j : Fin n, i < j →
      extractPair S i j = twoPartySeq (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j))
    (hK_pos : ∀ i j : Fin n, i < j → ∀ r, 1 ≤ K i j r)
    (hK_sum : ∀ i j : Fin n, i < j → ∑ r, K i j r ≤ reducedVotes₁ p i j)
    {c : ℝ} (hc : 0 ≤ c) :
    seqApport (fun m ↦ (p m : ℝ)) c = S ↔
      c ∈ ⋂ (i : Fin n) (j : Fin n) (_ : i < j),
        gapInterval (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) := by
  have hpR : ∀ m, 0 < (p m : ℝ) := fun m ↦ by exact_mod_cast hp m
  constructor
  · rintro rfl
    simp only [Set.mem_iInter]
    intro i j hij
    have hseq : seqApport (twoPartyVotes (reducedVotes₁ p i j : ℝ) (reducedVotes₂ p i j)) c =
        twoPartySeq (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) := by
      rw [← seqApport_pairVotes_eq_reducedVotes hp hc i j, ← extractPair_seqApport hpR hc hij]
      exact hpair i j hij
    exact (seqApport_twoParty_eq_twoPartySeq_iff (reducedVotes₂_pos hp i j)
      (reducedVotes₂_lt_reducedVotes₁ hp_strict hij) hc (hK_pos i j hij)
      (hK_sum i j hij)).mp hseq
  · intro hmem
    simp only [Set.mem_iInter] at hmem
    refine (seqApport_eq_of_extractPair_eq hpR hc fun i j hij ↦ ?_).symm
    rw [hpair i j hij, seqApport_pairVotes_eq_reducedVotes hp hc i j]
    exact ((seqApport_twoParty_eq_twoPartySeq_iff (reducedVotes₂_pos hp i j)
      (reducedVotes₂_lt_reducedVotes₁ hp_strict hij) hc (hK_pos i j hij)
      (hK_sum i j hij)).mpr (hmem i j hij)).symm

/-- Cut-point characterization under `SatisfiesGapBounds`: when every pairwise extraction
`extractPair S i j` (`i < j`) has block form `twoPartySeq` satisfying `SatisfiesGapBounds`, any
cut point `0 ≤ c` generates `S` if and only if `c` belongs to all pairwise `gapInterval`s. -/
theorem seqApport_eq_of_pairwise_satisfiesGapBounds_iff {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ m, 0 < p m) (hp_strict : StrictAnti p) {S : ℕ → Fin n}
    {K : (i j : Fin n) → Fin (reducedVotes₂ p i j) → ℕ}
    (hpair : ∀ i j : Fin n, i < j →
      extractPair S i j = twoPartySeq (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) ∧
      SatisfiesGapBounds (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j))
    {c : ℝ} (hc : 0 ≤ c) :
    seqApport (fun m ↦ (p m : ℝ)) c = S ↔
      c ∈ ⋂ (i : Fin n) (j : Fin n) (_ : i < j),
        gapInterval (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) :=
  seqApport_eq_of_pairwise_twoPartySeq_iff hp hp_strict
    (fun i j hij ↦ (hpair i j hij).1)
    (fun i j hij ↦ one_le_of_satisfiesGapBounds (reducedVotes₂_pos hp i j)
      (reducedVotes₂_lt_reducedVotes₁ hp_strict hij) (hpair i j hij).2)
    (fun i j hij ↦ sum_le_of_satisfiesGapBounds (reducedVotes₂_pos hp i j)
      (reducedVotes₂_lt_reducedVotes₁ hp_strict hij) (coprime_reducedVotes hp i j)
      (hpair i j hij).2)
    hc

/-- Exact set of stationary cut points in `[0, 1]` generating `S` when `extractPair S i j` has
block form `twoPartySeq` satisfying `SatisfiesGapBounds` for all `i < j`. -/
theorem setOf_mem_Icc_seqApport_eq {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ m, 0 < p m) (hp_strict : StrictAnti p) {S : ℕ → Fin n}
    {K : (i j : Fin n) → Fin (reducedVotes₂ p i j) → ℕ}
    (hpair : ∀ i j : Fin n, i < j →
      extractPair S i j = twoPartySeq (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) ∧
      SatisfiesGapBounds (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j)) :
    {c ∈ Set.Icc (0 : ℝ) 1 | seqApport (fun m ↦ (p m : ℝ)) c = S} =
      Set.Icc (0 : ℝ) 1 ∩
        ⋂ (i : Fin n) (j : Fin n) (_ : i < j),
          gapInterval (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) := by
  ext c
  simp only [Set.mem_sep_iff, Set.mem_inter_iff]
  exact and_congr_right fun hc ↦
    seqApport_eq_of_pairwise_satisfiesGapBounds_iff hp hp_strict hpair hc.1

/-- Uniqueness of the pairwise block-exponent vectors `K i j` (`i < j`) associated to a sequence
`S : ℕ → Fin n`. -/
theorem pairwise_twoPartySeq_unique {n : ℕ} {p : Fin n → ℕ} (hp : ∀ m, 0 < p m)
    (hp_strict : StrictAnti p) {S : ℕ → Fin n}
    {K K' : (i j : Fin n) → Fin (reducedVotes₂ p i j) → ℕ}
    (hK : ∀ i j : Fin n, i < j →
      extractPair S i j = twoPartySeq (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) ∧
      SatisfiesGapBounds (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j))
    (hK' : ∀ i j : Fin n, i < j →
      extractPair S i j = twoPartySeq (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K' i j) ∧
      SatisfiesGapBounds (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K' i j))
    {i j : Fin n} (hij : i < j) :
    K i j = K' i j :=
  twoPartySeq_injective
    (sum_le_of_satisfiesGapBounds (reducedVotes₂_pos hp i j)
      (reducedVotes₂_lt_reducedVotes₁ hp_strict hij) (coprime_reducedVotes hp i j) (hK i j hij).2)
    (sum_le_of_satisfiesGapBounds (reducedVotes₂_pos hp i j)
      (reducedVotes₂_lt_reducedVotes₁ hp_strict hij) (coprime_reducedVotes hp i j)
      (hK' i j hij).2)
    ((hK i j hij).1.symm.trans (hK' i j hij).1)

/-- Pairwise characterization of `n`-party stationary apportionment sequences for strictly
decreasing positive integer votes: a sequence `S : ℕ → Fin n` equals `seqApport p c` for some
cut point `c ∈ [0, 1]` if and only if every pairwise subsequence `extractPair S i j` (`i < j`) has
the periodic block form `twoPartySeq` satisfying `SatisfiesGapBounds` for reduced votes and the
intersection of `[0, 1]` with all pairwise `gapInterval`s is nonempty. -/
theorem exists_cutPoint_seqApport_iff_pairwise {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ m, 0 < p m) (hp_strict : StrictAnti p) (S : ℕ → Fin n) :
    (∃ c ∈ Set.Icc (0 : ℝ) 1, seqApport (fun m ↦ (p m : ℝ)) c = S) ↔
      ∃ K : (i j : Fin n) → Fin (reducedVotes₂ p i j) → ℕ,
        (∀ i j : Fin n, i < j →
          extractPair S i j =
            twoPartySeq (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) ∧
          SatisfiesGapBounds (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j)) ∧
        (Set.Icc (0 : ℝ) 1 ∩
          ⋂ (i : Fin n) (j : Fin n) (_ : i < j),
            gapInterval (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j)).Nonempty := by
  have hpR : ∀ m, 0 < (p m : ℝ) := fun m ↦ by exact_mod_cast hp m
  constructor
  · rintro ⟨c, hc, rfl⟩
    let hex : ∀ i j : Fin n, i < j →
        ∃ k : Fin (reducedVotes₂ p i j) → ℕ,
          SatisfiesGapBounds (reducedVotes₁ p i j) (reducedVotes₂ p i j) k ∧
          (∀ r, ∑ s ∈ Finset.Iic r, k s ≤
            ((r.1 + 1) * reducedVotes₁ p i j) / reducedVotes₂ p i j) ∧
          seqApport (twoPartyVotes (reducedVotes₁ p i j : ℝ) (reducedVotes₂ p i j)) c =
            twoPartySeq (reducedVotes₁ p i j) (reducedVotes₂ p i j) k :=
      fun i j hij ↦ (exists_twoPartySeq_of_seqApport (reducedVotes₂_pos hp i j)
        (reducedVotes₂_lt_reducedVotes₁ hp_strict hij) hc.1 hc.2).exists
    let K : (i j : Fin n) → Fin (reducedVotes₂ p i j) → ℕ :=
      fun i j ↦ if hij : i < j then (hex i j hij).choose else fun _ ↦ 1
    have hpair : ∀ i j : Fin n, i < j →
        extractPair (seqApport (fun m ↦ (p m : ℝ)) c) i j =
          twoPartySeq (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) ∧
        SatisfiesGapBounds (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) := by
      intro i j hij
      have hKij : K i j = (hex i j hij).choose := by simp only [K, hij, ↓reduceDIte]
      obtain ⟨hgap, _, hseq⟩ := (hex i j hij).choose_spec
      rw [hKij]
      refine ⟨?_, hgap⟩
      rw [extractPair_seqApport hpR hc.1 hij, seqApport_pairVotes_eq_reducedVotes hp hc.1 i j]
      exact hseq
    refine ⟨K, hpair, ⟨c, hc, ?_⟩⟩
    exact (seqApport_eq_of_pairwise_satisfiesGapBounds_iff hp hp_strict hpair hc.1).mp rfl
  · rintro ⟨K, hpair, ⟨c, hc, hc_mem⟩⟩
    exact ⟨c, hc,
      (seqApport_eq_of_pairwise_satisfiesGapBounds_iff hp hp_strict hpair hc.1).mpr hc_mem⟩

/-- General cut-point characterization for antitone positive integer votes `p` (allowing
equal-vote ties `p i = p j`): when equal-vote pairs alternate `0, 1, 0, 1, ...` and unequal pairs
`p j < p i` have block form `twoPartySeq` with `1 ≤ K i j r` and `∑ r, K i j r ≤
reducedVotes₁ p i j`, a cut point `0 ≤ c` generates `S` iff `c` lies in the `gapInterval` of
every strictly unequal pair. -/
theorem seqApport_eq_iff_pairwise_antitone {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ m, 0 < p m) (hp_anti : Antitone p) {S : ℕ → Fin n}
    {K : (i j : Fin n) → Fin (reducedVotes₂ p i j) → ℕ}
    (heq_pair : ∀ i j : Fin n, i < j → p i = p j →
      extractPair S i j = fun m ↦ if m % 2 = 0 then 0 else 1)
    (hlt_pair : ∀ i j : Fin n, i < j → p j < p i →
      extractPair S i j = twoPartySeq (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j))
    (hK_pos : ∀ i j : Fin n, i < j → p j < p i → ∀ r, 1 ≤ K i j r)
    (hK_sum : ∀ i j : Fin n, i < j → p j < p i → ∑ r, K i j r ≤ reducedVotes₁ p i j)
    {c : ℝ} (hc : 0 ≤ c) :
    seqApport (fun m ↦ (p m : ℝ)) c = S ↔
      c ∈ ⋂ (i : Fin n) (j : Fin n) (_ : i < j) (_ : p j < p i),
        gapInterval (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) := by
  have hpR : ∀ m, 0 < (p m : ℝ) := fun m ↦ by exact_mod_cast hp m
  constructor
  · rintro rfl
    simp only [Set.mem_iInter]
    intro i j hij hpji
    have hseq : seqApport (twoPartyVotes (reducedVotes₁ p i j : ℝ) (reducedVotes₂ p i j)) c =
        twoPartySeq (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) := by
      rw [← seqApport_pairVotes_eq_reducedVotes hp hc i j, ← extractPair_seqApport hpR hc hij]
      exact hlt_pair i j hij hpji
    exact (seqApport_twoParty_eq_twoPartySeq_iff (reducedVotes₂_pos hp i j)
      (reducedVotes₂_lt_reducedVotes₁_of_lt hpji) hc (hK_pos i j hij hpji)
      (hK_sum i j hij hpji)).mp hseq
  · intro hmem
    simp only [Set.mem_iInter] at hmem
    refine (seqApport_eq_of_extractPair_eq hpR hc fun i j hij ↦ ?_).symm
    rcases eq_or_lt_of_le (hp_anti hij.le) with hpij | hpji
    · rw [heq_pair i j hij hpij.symm, pairVotes_eq_twoPartyVotes, hpij]
      exact (seqApport_twoParty_same (hpR i) hc).symm
    · rw [hlt_pair i j hij hpji, seqApport_pairVotes_eq_reducedVotes hp hc i j]
      exact ((seqApport_twoParty_eq_twoPartySeq_iff (reducedVotes₂_pos hp i j)
        (reducedVotes₂_lt_reducedVotes₁_of_lt hpji) hc (hK_pos i j hij hpji)
        (hK_sum i j hij hpji)).mpr (hmem i j hij hpji)).symm

/-- General pairwise characterization of `n`-party stationary apportionment sequences for antitone
positive integer votes (allowing equal-vote pairs): `S` is generated by some `c ∈ [0, 1]` iff
every equal-vote pair `i < j` (`p i = p j`) alternates `0, 1, 0, 1, ...`, every strictly unequal
pair `i < j` (`p j < p i`) has periodic block form `twoPartySeq` satisfying `SatisfiesGapBounds`,
and `[0, 1]` has nonempty intersection with the `gapInterval`s of all strictly unequal pairs. -/
theorem exists_cutPoint_seqApport_iff_pairwise_antitone {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ m, 0 < p m) (hp_anti : Antitone p) (S : ℕ → Fin n) :
    (∃ c ∈ Set.Icc (0 : ℝ) 1, seqApport (fun m ↦ (p m : ℝ)) c = S) ↔
      (∀ i j : Fin n, i < j → p i = p j →
        extractPair S i j = fun m ↦ if m % 2 = 0 then 0 else 1) ∧
      ∃ K : (i j : Fin n) → Fin (reducedVotes₂ p i j) → ℕ,
        (∀ i j : Fin n, i < j → p j < p i →
          extractPair S i j =
            twoPartySeq (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) ∧
          SatisfiesGapBounds (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j)) ∧
        (Set.Icc (0 : ℝ) 1 ∩
          ⋂ (i : Fin n) (j : Fin n) (_ : i < j) (_ : p j < p i),
            gapInterval (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j)).Nonempty := by
  have hpR : ∀ m, 0 < (p m : ℝ) := fun m ↦ by exact_mod_cast hp m
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i j hij hpij ↦
      extractPair_seqApport_of_eq hpR hc.1 hij (by exact_mod_cast hpij), ?_⟩
    let hex : ∀ i j : Fin n, p j < p i →
        ∃ k : Fin (reducedVotes₂ p i j) → ℕ,
          SatisfiesGapBounds (reducedVotes₁ p i j) (reducedVotes₂ p i j) k ∧
          (∀ r, ∑ s ∈ Finset.Iic r, k s ≤
            ((r.1 + 1) * reducedVotes₁ p i j) / reducedVotes₂ p i j) ∧
          seqApport (twoPartyVotes (reducedVotes₁ p i j : ℝ) (reducedVotes₂ p i j)) c =
            twoPartySeq (reducedVotes₁ p i j) (reducedVotes₂ p i j) k :=
      fun i j hpji ↦ (exists_twoPartySeq_of_seqApport (reducedVotes₂_pos hp i j)
        (reducedVotes₂_lt_reducedVotes₁_of_lt hpji) hc.1 hc.2).exists
    let K : (i j : Fin n) → Fin (reducedVotes₂ p i j) → ℕ :=
      fun i j ↦ if hpji : p j < p i then (hex i j hpji).choose else fun _ ↦ 1
    have hlt_pair : ∀ i j : Fin n, i < j → p j < p i →
        extractPair (seqApport (fun m ↦ (p m : ℝ)) c) i j =
          twoPartySeq (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) ∧
        SatisfiesGapBounds (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) := by
      intro i j hij hpji
      have hKij : K i j = (hex i j hpji).choose := by simp only [K, hpji, ↓reduceDIte]
      obtain ⟨hgap, _, hseq⟩ := (hex i j hpji).choose_spec
      rw [hKij]
      refine ⟨?_, hgap⟩
      rw [extractPair_seqApport hpR hc.1 hij, seqApport_pairVotes_eq_reducedVotes hp hc.1 i j]
      exact hseq
    refine ⟨K, hlt_pair, ⟨c, hc, ?_⟩⟩
    exact (seqApport_eq_iff_pairwise_antitone hp hp_anti
      (fun i j hij hpij ↦ extractPair_seqApport_of_eq hpR hc.1 hij (by exact_mod_cast hpij))
      (fun i j hij hpji ↦ (hlt_pair i j hij hpji).1)
      (fun i j hij hpji ↦ one_le_of_satisfiesGapBounds (reducedVotes₂_pos hp i j)
        (reducedVotes₂_lt_reducedVotes₁_of_lt hpji) (hlt_pair i j hij hpji).2)
      (fun i j hij hpji ↦ sum_le_of_satisfiesGapBounds (reducedVotes₂_pos hp i j)
        (reducedVotes₂_lt_reducedVotes₁_of_lt hpji) (coprime_reducedVotes hp i j)
        (hlt_pair i j hij hpji).2)
      hc.1).mp rfl
  · rintro ⟨heq_pair, K, hlt_pair, ⟨c, hc, hc_mem⟩⟩
    exact ⟨c, hc, (seqApport_eq_iff_pairwise_antitone hp hp_anti heq_pair
      (fun i j hij hpji ↦ (hlt_pair i j hij hpji).1)
      (fun i j hij hpji ↦ one_le_of_satisfiesGapBounds (reducedVotes₂_pos hp i j)
        (reducedVotes₂_lt_reducedVotes₁_of_lt hpji) (hlt_pair i j hij hpji).2)
      (fun i j hij hpji ↦ sum_le_of_satisfiesGapBounds (reducedVotes₂_pos hp i j)
        (reducedVotes₂_lt_reducedVotes₁_of_lt hpji) (coprime_reducedVotes hp i j)
        (hlt_pair i j hij hpji).2)
      hc.1).mpr hc_mem⟩

/-! ### Vote-Free Pairwise Characterization (Theorem `working-backwards`) -/

/-- Number of times party `i` appears in the first `Q` terms of `S : ℕ → Fin n`. -/
def periodCount {n : ℕ} (S : ℕ → Fin n) (Q : ℕ) (i : Fin n) : ℕ :=
  (List.ofFn fun t : Fin Q ↦ S t).count i

lemma periodCount_def {n : ℕ} (S : ℕ → Fin n) (Q : ℕ) (i : Fin n) :
    periodCount S Q i = (List.ofFn fun t : Fin Q ↦ S t).count i := by
  unfold periodCount; rfl

@[simp]
lemma periodCount_seqApport {n : ℕ} [NeZero n] (v : Fin n → ℝ) (c : ℝ) (Q : ℕ) (i : Fin n) :
    periodCount (seqApport v c) Q i = seqApportCount v c Q i := by
  rw [periodCount_def, seqApportCount_eq_count, seqApportPrefix_def]

private lemma seqApportCount_mul_of_periodic' {n : ℕ} [NeZero n] {v : Fin n → ℝ} {c : ℝ}
    {Q : ℕ} (hper : Function.Periodic (seqApport v c) Q) (m : ℕ) :
    seqApportCount v c (m * Q) = fun i ↦ m * seqApportCount v c Q i := by
  have hadd : ∀ k : ℕ, seqApportCount v c (k + Q) =
      fun i ↦ seqApportCount v c k i + seqApportCount v c Q i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      ext i
      have hsucc : k + 1 + Q = (k + Q) + 1 := by omega
      rw [hsucc, seqApportCount_succ_apply, seqApportCount_succ_apply, hper k, ih]
      simp only
      split_ifs <;> omega
  induction m with
  | zero => ext i; simp
  | succ m ih =>
    ext i
    rw [Nat.succ_mul, hadd (m * Q), ih]
    ring

/-- If a periodic sequence `S` of period `Q > 0` equals `seqApport v c` for some positive real
vote vector `v` and `0 ≤ c`, then every party appears positively often in the first `Q` terms
and `v` is a positive scalar multiple of `periodCount S Q`. -/
theorem eq_smul_periodCount_of_seqApport_eq {n : ℕ} [NeZero n] {v : Fin n → ℝ}
    (hv : ∀ m, 0 < v m) {c : ℝ} (hc : 0 ≤ c) {S : ℕ → Fin n} {Q : ℕ} (hQ : 0 < Q)
    (hper : Function.Periodic S Q) (heq : seqApport v c = S) :
    (∀ m, 0 < periodCount S Q m) ∧
      ∃ lam : ℝ, 0 < lam ∧ ∀ m : Fin n, v m = lam * (periodCount S Q m : ℝ) := by
  have hvper : Function.Periodic (seqApport v c) Q := by rwa [heq]
  have hcnt_eq : ∀ m, seqApportCount v c Q m = periodCount S Q m := fun m ↦ by
    rw [← heq, periodCount_seqApport]
  have hq_pos : ∀ m : Fin n, 0 < periodCount S Q m := by
    intro m
    rw [← hcnt_eq m]
    obtain ⟨h, hh⟩ := seqApportCount_unbounded hv hc m 1
    by_contra hm0
    have hmz : seqApportCount v c Q m = 0 := Nat.eq_zero_of_not_pos hm0
    have hq : h ≤ (h + 1) * Q := by nlinarith [hQ]
    have hle := seqApportCount_mono v c m hq
    dsimp only at hle
    rw [seqApportCount_mul_of_periodic' hvper (h + 1)] at hle
    dsimp only at hle
    rw [hmz, mul_zero] at hle
    omega
  refine ⟨hq_pos, v 0 / (periodCount S Q 0 : ℝ),
    div_pos (hv 0) (by exact_mod_cast hq_pos 0), fun i ↦ ?_⟩
  by_cases hi0 : i = 0
  · subst hi0
    have h0pos : (periodCount S Q 0 : ℝ) ≠ 0 := by exact_mod_cast (hq_pos 0).ne'
    field_simp
  · set a := seqApportCount v c Q
    have ha_pos : ∀ k : Fin n, 1 ≤ a k := fun k ↦ by
      rw [hcnt_eq k]; exact hq_pos k
    have hineq1 : ∀ m : ℕ, 1 ≤ m →
        v i * ((m * a 0 : ℕ) - 1 + c) ≤ v 0 * ((m * a i : ℕ) + c) := by
      intro m hm
      have hpos0 : 1 ≤ seqApportCount v c (m * Q) 0 := by
        rw [seqApportCount_mul_of_periodic' hvper m]
        exact Nat.mul_pos hm (ha_pos 0)
      have h := seat_priority_ineq hc hv (Ne.symm hi0) hpos0
      simpa [seqApportCount_mul_of_periodic' hvper m] using h
    have hineq2 : ∀ m : ℕ, 1 ≤ m →
        v 0 * ((m * a i : ℕ) - 1 + c) ≤ v i * ((m * a 0 : ℕ) + c) := by
      intro m hm
      have hposi : 1 ≤ seqApportCount v c (m * Q) i := by
        rw [seqApportCount_mul_of_periodic' hvper m]
        exact Nat.mul_pos hm (ha_pos i)
      have h := seat_priority_ineq hc hv hi0 hposi
      simpa [seqApportCount_mul_of_periodic' hvper m] using h
    have hle1 : v i * (a 0 : ℝ) ≤ v 0 * (a i : ℝ) := by
      by_contra hlt
      have hdiff_pos : 0 < v i * (a 0 : ℝ) - v 0 * (a i : ℝ) := by linarith
      obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (v i * (1 - c) + v 0 * c) /
        (v i * (a 0 : ℝ) - v 0 * (a i : ℝ)) + 1)
      have hm1 : 1 ≤ m := by
        have hnum : 0 ≤ max 0 (v i * (1 - c) + v 0 * c) := le_max_left _ _
        have hpos : (0 : ℝ) < max 0 (v i * (1 - c) + v 0 * c) /
            (v i * (a 0 : ℝ) - v 0 * (a i : ℝ)) + 1 := by positivity
        exact Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_trans hpos hm))
      have hstep := hineq1 m hm1
      push_cast at hstep
      have hmul : max 0 (v i * (1 - c) + v 0 * c) <
          (m : ℝ) * (v i * (a 0 : ℝ) - v 0 * (a i : ℝ)) := by
        rw [← div_lt_iff₀ hdiff_pos]
        linarith
      have hle_max := le_max_right (0 : ℝ) (v i * (1 - c) + v 0 * c)
      linarith
    have hle2 : v 0 * (a i : ℝ) ≤ v i * (a 0 : ℝ) := by
      by_contra hlt
      have hdiff_pos : 0 < v 0 * (a i : ℝ) - v i * (a 0 : ℝ) := by linarith
      obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (v 0 * (1 - c) + v i * c) /
        (v 0 * (a i : ℝ) - v i * (a 0 : ℝ)) + 1)
      have hm1 : 1 ≤ m := by
        have hnum : 0 ≤ max 0 (v 0 * (1 - c) + v i * c) := le_max_left _ _
        have hpos : (0 : ℝ) < max 0 (v 0 * (1 - c) + v i * c) /
            (v 0 * (a i : ℝ) - v i * (a 0 : ℝ)) + 1 := by positivity
        exact Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_trans hpos hm))
      have hstep := hineq2 m hm1
      push_cast at hstep
      have hmul : max 0 (v 0 * (1 - c) + v i * c) <
          (m : ℝ) * (v 0 * (a i : ℝ) - v i * (a 0 : ℝ)) := by
        rw [← div_lt_iff₀ hdiff_pos]
        linarith
      have hle_max := le_max_right (0 : ℝ) (v 0 * (1 - c) + v i * c)
      linarith
    have hprod : v i * (periodCount S Q 0 : ℝ) = v 0 * (periodCount S Q i : ℝ) := by
      simpa [a, hcnt_eq] using le_antisymm hle1 hle2
    have h0pos : (periodCount S Q 0 : ℝ) ≠ 0 := by exact_mod_cast (hq_pos 0).ne'
    calc
      v i = (v i * (periodCount S Q 0 : ℝ)) / (periodCount S Q 0 : ℝ) := by
        field_simp
      _ = (v 0 * (periodCount S Q i : ℝ)) / (periodCount S Q 0 : ℝ) := by rw [hprod]
      _ = v 0 / (periodCount S Q 0 : ℝ) * (periodCount S Q i : ℝ) := by ring

/-- Any periodic sequence `S` generated by `seqApport v c` with `∀ m, 0 < v m` and `0 ≤ c` is
also generated at the same cut point `c` by its integer period-count vector `periodCount S Q`. -/
lemma seqApport_eq_periodCount_of_seqApport_eq {n : ℕ} [NeZero n] {v : Fin n → ℝ}
    (hv : ∀ m, 0 < v m) {c : ℝ} (hc : 0 ≤ c) {S : ℕ → Fin n} {Q : ℕ} (hQ : 0 < Q)
    (hper : Function.Periodic S Q) (heq : seqApport v c = S) :
    seqApport (fun m ↦ (periodCount S Q m : ℝ)) c = S := by
  obtain ⟨_, lam, hlam, hv_eq⟩ := eq_smul_periodCount_of_seqApport_eq hv hc hQ hper heq
  have hvfun : v = fun m ↦ lam * (periodCount S Q m : ℝ) := funext hv_eq
  have hsmul : seqApport v c = seqApport (fun m ↦ (periodCount S Q m : ℝ)) c := by
    rw [hvfun, seqApport_smul _ hc hlam]
  exact hsmul.symm.trans heq

/-- **Theorem `working-backwards` (Theorem 7, vote-free pairwise characterization)**:
for a periodic sequence `S : ℕ → Fin n` of period `Q > 0` with positive strictly decreasing
period counts `q = periodCount S Q`, `S` is generated by a stationary divisor method (some
positive vote vector `v : Fin n → ℝ` and cut point `c ∈ [0, 1]`) if and only if every pairwise
extraction `extractPair S i j` (`i < j`) has periodic block form `twoPartySeq` satisfying
`SatisfiesGapBounds` for `(q i / gcd(q i, q j), q j / gcd(q i, q j))` and `[0, 1]` has nonempty
intersection with all pairwise `gapInterval`s. -/
theorem exists_votes_cutPoint_seqApport_iff_pairwise {n : ℕ} [NeZero n]
    {S : ℕ → Fin n} {Q : ℕ} (hQ : 0 < Q) (hper : Function.Periodic S Q)
    (hq_pos : ∀ i, 0 < periodCount S Q i)
    (hq_strict : StrictAnti (periodCount S Q)) :
    let q := periodCount S Q
    (∃ v : Fin n → ℝ, (∀ m, 0 < v m) ∧
        ∃ c ∈ Set.Icc (0 : ℝ) 1, seqApport v c = S) ↔
      ∃ K : (i j : Fin n) → Fin (reducedVotes₂ q i j) → ℕ,
        (∀ i j : Fin n, i < j →
          extractPair S i j =
            twoPartySeq (reducedVotes₁ q i j) (reducedVotes₂ q i j) (K i j) ∧
          SatisfiesGapBounds (reducedVotes₁ q i j) (reducedVotes₂ q i j) (K i j)) ∧
        (Set.Icc (0 : ℝ) 1 ∩
          ⋂ (i : Fin n) (j : Fin n) (_ : i < j),
            gapInterval (reducedVotes₁ q i j) (reducedVotes₂ q i j) (K i j)).Nonempty := by
  dsimp only
  rw [← exists_cutPoint_seqApport_iff_pairwise hq_pos hq_strict S]
  constructor
  · rintro ⟨v, hv, c, hc, heq⟩
    exact ⟨c, hc, seqApport_eq_periodCount_of_seqApport_eq hv hc.1 hQ hper heq⟩
  · rintro ⟨c, hc, heq⟩
    exact ⟨fun m ↦ (periodCount S Q m : ℝ), fun m ↦ Nat.cast_pos.mpr (hq_pos m), c, hc, heq⟩

/-- **Theorem `working-backwards` (cut-point realization across the interval intersection)**:
when the pairwise block and gap-bound conditions hold for `q = periodCount S Q`, `S` is generated
by `seqApport (fun m ↦ (q m : ℝ)) c` for every `c` in `[0, 1]` intersected with all pairwise
`gapInterval`s. -/
theorem seqApport_periodCount_eq_of_mem_inter {n : ℕ} [NeZero n]
    {S : ℕ → Fin n} {Q : ℕ} (hq_pos : ∀ i, 0 < periodCount S Q i)
    (hq_strict : StrictAnti (periodCount S Q))
    {K : (i j : Fin n) → Fin (reducedVotes₂ (periodCount S Q) i j) → ℕ}
    (hpair : ∀ i j : Fin n, i < j →
      extractPair S i j =
        twoPartySeq (reducedVotes₁ (periodCount S Q) i j)
          (reducedVotes₂ (periodCount S Q) i j) (K i j) ∧
      SatisfiesGapBounds (reducedVotes₁ (periodCount S Q) i j)
        (reducedVotes₂ (periodCount S Q) i j) (K i j))
    {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1 ∩
      ⋂ (i : Fin n) (j : Fin n) (_ : i < j),
        gapInterval (reducedVotes₁ (periodCount S Q) i j)
          (reducedVotes₂ (periodCount S Q) i j) (K i j)) :
    seqApport (fun m ↦ (periodCount S Q m : ℝ)) c = S :=
  (seqApport_eq_of_pairwise_satisfiesGapBounds_iff hq_pos hq_strict hpair hc.1.1).mpr hc.2

/-- Vote-free pairwise characterization for periodic sequences `S` of period `Q > 0` with
positive antitone period counts `q = periodCount S Q` (allowing equal-count ties `q i = q j`):
`S` is generated by some positive vote vector `v : Fin n → ℝ` and `c ∈ [0, 1]` iff equal-count
pairs `i < j` (`q i = q j`) alternate `0, 1, 0, 1, ...`, strictly unequal pairs `i < j`
(`q j < q i`) have block form `twoPartySeq` satisfying `SatisfiesGapBounds`, and `[0, 1]` has
nonempty intersection with all unequal-pair `gapInterval`s. -/
theorem exists_votes_cutPoint_seqApport_iff_pairwise_antitone {n : ℕ} [NeZero n]
    {S : ℕ → Fin n} {Q : ℕ} (hQ : 0 < Q) (hper : Function.Periodic S Q)
    (hq_pos : ∀ i, 0 < periodCount S Q i)
    (hq_anti : Antitone (periodCount S Q)) :
    let q := periodCount S Q
    (∃ v : Fin n → ℝ, (∀ m, 0 < v m) ∧
        ∃ c ∈ Set.Icc (0 : ℝ) 1, seqApport v c = S) ↔
      (∀ i j : Fin n, i < j → q i = q j →
        extractPair S i j = fun m ↦ if m % 2 = 0 then 0 else 1) ∧
      ∃ K : (i j : Fin n) → Fin (reducedVotes₂ q i j) → ℕ,
        (∀ i j : Fin n, i < j → q j < q i →
          extractPair S i j =
            twoPartySeq (reducedVotes₁ q i j) (reducedVotes₂ q i j) (K i j) ∧
          SatisfiesGapBounds (reducedVotes₁ q i j) (reducedVotes₂ q i j) (K i j)) ∧
        (Set.Icc (0 : ℝ) 1 ∩
          ⋂ (i : Fin n) (j : Fin n) (_ : i < j) (_ : q j < q i),
            gapInterval (reducedVotes₁ q i j) (reducedVotes₂ q i j) (K i j)).Nonempty := by
  dsimp only
  rw [← exists_cutPoint_seqApport_iff_pairwise_antitone hq_pos hq_anti S]
  constructor
  · rintro ⟨v, hv, c, hc, heq⟩
    exact ⟨c, hc, seqApport_eq_periodCount_of_seqApport_eq hv hc.1 hQ hper heq⟩
  · rintro ⟨c, hc, heq⟩
    exact ⟨fun m ↦ (periodCount S Q m : ℝ), fun m ↦ Nat.cast_pos.mpr (hq_pos m), c, hc, heq⟩

/-- Cut-point realization across the interval intersection in the general antitone case with
possible equal-count ties. -/
theorem seqApport_periodCount_eq_of_mem_inter_antitone {n : ℕ} [NeZero n]
    {S : ℕ → Fin n} {Q : ℕ} (hq_pos : ∀ i, 0 < periodCount S Q i)
    (hq_anti : Antitone (periodCount S Q))
    (heq_pair : ∀ i j : Fin n, i < j → periodCount S Q i = periodCount S Q j →
      extractPair S i j = fun m ↦ if m % 2 = 0 then 0 else 1)
    {K : (i j : Fin n) → Fin (reducedVotes₂ (periodCount S Q) i j) → ℕ}
    (hlt_pair : ∀ i j : Fin n, i < j → periodCount S Q j < periodCount S Q i →
      extractPair S i j =
        twoPartySeq (reducedVotes₁ (periodCount S Q) i j)
          (reducedVotes₂ (periodCount S Q) i j) (K i j) ∧
      SatisfiesGapBounds (reducedVotes₁ (periodCount S Q) i j)
        (reducedVotes₂ (periodCount S Q) i j) (K i j))
    {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1 ∩
      ⋂ (i : Fin n) (j : Fin n) (_ : i < j) (_ : periodCount S Q j < periodCount S Q i),
        gapInterval (reducedVotes₁ (periodCount S Q) i j)
          (reducedVotes₂ (periodCount S Q) i j) (K i j)) :
    seqApport (fun m ↦ (periodCount S Q m : ℝ)) c = S :=
  (seqApport_eq_iff_pairwise_antitone hq_pos hq_anti heq_pair
    (fun i j hij hpji ↦ (hlt_pair i j hij hpji).1)
    (fun i j hij hpji ↦ one_le_of_satisfiesGapBounds (reducedVotes₂_pos hq_pos i j)
      (reducedVotes₂_lt_reducedVotes₁_of_lt hpji) (hlt_pair i j hij hpji).2)
    (fun i j hij hpji ↦ sum_le_of_satisfiesGapBounds (reducedVotes₂_pos hq_pos i j)
      (reducedVotes₂_lt_reducedVotes₁_of_lt hpji) (coprime_reducedVotes hq_pos i j)
      (hlt_pair i j hij hpji).2)
    hc.1.1).mpr hc.2

/-! ### Errata Counterexamples and Concrete Three-Party Instantiation -/

/-- For a two-party sequence `S : ℕ → Fin 2`, extracting the unique ordered pair `(0, 1)` returns
`S` unchanged. -/
@[simp]
lemma extractPair_fin2_zero_one (S : ℕ → Fin 2) :
    extractPair S 0 1 = S := by
  classical
  funext m
  rw [extractPair_apply]
  have hnth : Nat.nth (fun t ↦ S t = 0 ∨ S t = 1) m = m :=
    Nat.nth_of_forall fun t _ ↦ by
      generalize S t = x
      fin_cases x <;> simp
  rw [hnth]
  generalize S m = y
  fin_cases y <;> simp

private lemma exists_K_fin2_of_reducedVotes {p : Fin 2 → ℕ} {p₁ p₂ : ℕ}
    (h1 : reducedVotes₁ p 0 1 = p₁) (h2 : reducedVotes₂ p 0 1 = p₂)
    (k : Fin p₂ → ℕ) :
    ∃ K : (i j : Fin 2) → Fin (reducedVotes₂ p i j) → ℕ,
      ∀ i j : Fin 2, i < j →
        twoPartySeq (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) = twoPartySeq p₁ p₂ k ∧
        (SatisfiesGapBounds (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) ↔
          SatisfiesGapBounds p₁ p₂ k) ∧
        gapInterval (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) =
          gapInterval p₁ p₂ k := by
  subst h1; subst h2
  refine ⟨fun i j ↦ if h : i = 0 ∧ j = 1 then h.1 ▸ h.2 ▸ k else fun _ ↦ 1, fun i j hij ↦ ?_⟩
  have hij01 : i = 0 ∧ j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
  rcases hij01 with ⟨rfl, rfl⟩
  simp

/-- Counterexample demonstrating that omitting `Set.Icc 0 1` from the nonempty intersection
condition in `exists_cutPoint_seqApport_iff_pairwise` makes the characterization false: for
`n = 2`, `p = ![7, 3]`, and `S = twoPartySeq 7 3 ![2, 3, 2]`, all pairwise extractions satisfy
`twoPartySeq` and `SatisfiesGapBounds` with nonempty intersection `[5/4, 6/4)`, yet no
`c ∈ [0, 1]` generates `S`. -/
theorem characterization_errata_counterexample :
    let p : Fin 2 → ℕ := ![7, 3]
    let S : ℕ → Fin 2 := twoPartySeq 7 3 ![2, 3, 2]
    (∀ m : Fin 2, 0 < p m) ∧ StrictAnti p ∧
      (∃ K : (i j : Fin 2) → Fin (reducedVotes₂ p i j) → ℕ,
        (∀ i j : Fin 2, i < j →
          extractPair S i j =
            twoPartySeq (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) ∧
          SatisfiesGapBounds (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j)) ∧
        (⋂ (i : Fin 2) (j : Fin 2) (_ : i < j),
          gapInterval (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j)).Nonempty) ∧
      ¬ ∃ c ∈ Set.Icc (0 : ℝ) 1, seqApport (fun m ↦ (p m : ℝ)) c = S := by
  intro p S
  have hp_pos : ∀ m : Fin 2, 0 < p m := fun m ↦ by fin_cases m <;> decide
  have hp_strict : StrictAnti p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have h1 : reducedVotes₁ p 0 1 = 7 := by rw [reducedVotes₁_def]; decide
  have h2 : reducedVotes₂ p 0 1 = 3 := by rw [reducedVotes₂_def]; decide
  obtain ⟨hk_gap, _, _, hinterval, hno_c⟩ := gapBounds_counterexample_seven_three
  obtain ⟨K, hK⟩ := exists_K_fin2_of_reducedVotes h1 h2 ![2, 3, 2]
  refine ⟨hp_pos, hp_strict, ⟨K, fun i j hij ↦ ?_, ?_⟩, ?_⟩
  · have hij01 : i = 0 ∧ j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
    rcases hij01 with ⟨rfl, rfl⟩
    obtain ⟨hseq, hgap_iff, _⟩ := hK 0 1 (by decide)
    rw [extractPair_fin2_zero_one, hseq, hgap_iff]
    exact ⟨rfl, hk_gap⟩
  · refine ⟨5 / 4, ?_⟩
    simp only [Set.mem_iInter]
    intro i j hij
    rw [(hK i j hij).2.2, hinterval, Set.mem_Ico]
    norm_num
  · rintro ⟨c, hc, heq⟩
    have hvotes : (fun m : Fin 2 ↦ (p m : ℝ)) = twoPartyVotes 7 3 := by
      ext m; fin_cases m <;> simp [p]
    rw [hvotes] at heq
    exact hno_c ⟨c, hc, heq⟩

/-- Counterexample showing that even when `S` IS realized by a stationary divisor method with
`c ∈ [0, 1]` (`n = 2`, `p = ![7, 3]`, `S = twoPartySeq 7 3 ![2, 2, 3]` at `c = 1`), the
intersection of the pairwise `gapInterval`s (`[1, 5/4)`) is not contained in `[0, 1]`. -/
theorem characterization_inter_not_subset_Icc_counterexample :
    let p : Fin 2 → ℕ := ![7, 3]
    let S : ℕ → Fin 2 := twoPartySeq 7 3 ![2, 2, 3]
    (∃ c ∈ Set.Icc (0 : ℝ) 1, seqApport (fun m ↦ (p m : ℝ)) c = S) ∧
      ∃ K : (i j : Fin 2) → Fin (reducedVotes₂ p i j) → ℕ,
        (∀ i j : Fin 2, i < j →
          extractPair S i j =
            twoPartySeq (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) ∧
          SatisfiesGapBounds (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j)) ∧
        ¬ (⋂ (i : Fin 2) (j : Fin 2) (_ : i < j),
            gapInterval (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j)) ⊆
          Set.Icc (0 : ℝ) 1 := by
  intro p S
  have hp_pos : ∀ m : Fin 2, 0 < p m := fun m ↦ by fin_cases m <;> decide
  have hp_strict : StrictAnti p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p]
  obtain ⟨hc1_eq, hinterval, hnot_sub⟩ := gapInterval_not_subset_unit_seven_three
  have hvotes : (fun m : Fin 2 ↦ (p m : ℝ)) = twoPartyVotes 7 3 := by
    ext m; fin_cases m <;> simp [p]
  have hex_c : ∃ c ∈ Set.Icc (0 : ℝ) 1, seqApport (fun m ↦ (p m : ℝ)) c = S :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, by rwa [hvotes]⟩
  obtain ⟨K, hpair, _⟩ :=
    (exists_cutPoint_seqApport_iff_pairwise hp_pos hp_strict S).mp hex_c
  refine ⟨hex_c, K, hpair, fun hsub ↦ hnot_sub fun c hc ↦ hsub ?_⟩
  have h1 : reducedVotes₁ p 0 1 = 7 := by rw [reducedVotes₁_def]; decide
  have h2 : reducedVotes₂ p 0 1 = 3 := by rw [reducedVotes₂_def]; decide
  obtain ⟨K₀, hK₀⟩ := exists_K_fin2_of_reducedVotes h1 h2 ![2, 2, 3]
  have hK₀_pair : ∀ i j : Fin 2, i < j →
      extractPair S i j =
        twoPartySeq (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K₀ i j) ∧
      SatisfiesGapBounds (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K₀ i j) := by
    intro i j hij
    have hij01 : i = 0 ∧ j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
    rcases hij01 with ⟨rfl, rfl⟩
    obtain ⟨hseq, hgap_iff, _⟩ := hK₀ 0 1 (by decide)
    have hgap0 : SatisfiesGapBounds 7 3 ![2, 2, 3] :=
      ((exists_cutPoint_twoPartySeq_iff (by decide : 0 < 3) (by decide : 3 < 7)
        (by decide : Nat.Coprime 7 3) ![2, 2, 3]).mp ⟨1, ⟨zero_le_one, le_rfl⟩, hc1_eq⟩).1
    rw [extractPair_fin2_zero_one, hseq, hgap_iff]
    exact ⟨rfl, hgap0⟩
  simp only [Set.mem_iInter]
  intro i j hij
  have heqK := pairwise_twoPartySeq_unique hp_pos hp_strict hpair hK₀_pair hij
  rwa [heqK, (hK₀ i j hij).2.2]

private lemma Ico_zero_inv_sub_subset_gapInterval_of_zero_mem {p₁ p₂ : ℕ} (hp : p₂ < p₁)
    {k : Fin p₂ → ℕ} (h0 : (0 : ℝ) ∈ gapInterval p₁ p₂ k) :
    Set.Ico (0 : ℝ) (1 / ((p₁ : ℝ) - p₂)) ⊆ gapInterval p₁ p₂ k := by
  intro c ⟨hc0, hclt⟩
  rw [mem_gapInterval_iff] at h0 ⊢
  intro r
  obtain ⟨hlo0, hhi0⟩ := h0 r
  refine ⟨hlo0.trans hc0, ?_⟩
  have hden_pos : (0 : ℝ) < (p₁ : ℝ) - p₂ := sub_pos.mpr (by exact_mod_cast hp)
  rw [gapUpperBound_def] at hhi0 ⊢
  have hnum_pos_R : (0 : ℝ) < (p₂ : ℝ) * (∑ j ∈ Finset.Iic r, k j : ℕ) - (p₁ : ℝ) * (r.1 : ℝ) :=
    (div_pos_iff_of_pos_right hden_pos).mp hhi0
  have hnum_pos_Z : (0 : ℤ) < (p₂ : ℤ) * (∑ j ∈ Finset.Iic r, k j : ℕ) - (p₁ : ℤ) * r.1 := by
    exact_mod_cast hnum_pos_R
  have hnum_ge_one_R : (1 : ℝ) ≤
      (p₂ : ℝ) * (∑ j ∈ Finset.Iic r, k j : ℕ) - (p₁ : ℝ) * (r.1 : ℝ) := by
    exact_mod_cast (Int.add_one_le_iff.mpr hnum_pos_Z)
  exact lt_of_lt_of_le hclt (div_le_div_of_nonneg_right hnum_ge_one_R hden_pos.le)

/-- Concrete three-party instantiation on `p = ![16, 11, 7]`: `p` is positive and strictly
decreasing, and for `S = seqApport p 0` the pairwise block-exponent family `K` realizes `S` across
the entire initial interval `c ∈ [0, 1/9)` (`[0, 1/5) ∩ [0, 1/9) ∩ [0, 1/4)`). -/
theorem threeParty_sixteen_eleven_seven_adams_interval :
    let p : Fin 3 → ℕ := ![16, 11, 7]
    let S : ℕ → Fin 3 := seqApport (fun m ↦ (p m : ℝ)) 0
    (∀ m : Fin 3, 0 < p m) ∧ StrictAnti p ∧
      ∃ K : (i j : Fin 3) → Fin (reducedVotes₂ p i j) → ℕ,
        (∀ i j : Fin 3, i < j →
          extractPair S i j =
            twoPartySeq (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) ∧
          SatisfiesGapBounds (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j)) ∧
        ∀ c ∈ Set.Ico (0 : ℝ) (1 / 9), seqApport (fun m ↦ (p m : ℝ)) c = S := by
  intro p S
  have hp_pos : ∀ m : Fin 3, 0 < p m := fun m ↦ by fin_cases m <;> decide
  have hp_strict : StrictAnti p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hex0 : ∃ c ∈ Set.Icc (0 : ℝ) 1, seqApport (fun m ↦ (p m : ℝ)) c = S :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨K, hpair, _⟩ :=
    (exists_cutPoint_seqApport_iff_pairwise hp_pos hp_strict S).mp hex0
  have h0_mem : (0 : ℝ) ∈ ⋂ (i : Fin 3) (j : Fin 3) (_ : i < j),
      gapInterval (reducedVotes₁ p i j) (reducedVotes₂ p i j) (K i j) :=
    (seqApport_eq_of_pairwise_satisfiesGapBounds_iff hp_pos hp_strict hpair le_rfl).mp rfl
  simp only [Set.mem_iInter] at h0_mem
  refine ⟨hp_pos, hp_strict, K, hpair, fun c hc ↦ ?_⟩
  rw [seqApport_eq_of_pairwise_satisfiesGapBounds_iff hp_pos hp_strict hpair hc.1]
  simp only [Set.mem_iInter]
  intro i j hij
  have hsub_le : ((reducedVotes₁ p i j : ℝ) - reducedVotes₂ p i j) ≤ 9 := by
    have hnat : reducedVotes₁ p i j - reducedVotes₂ p i j ≤ 9 := by
      rw [reducedVotes₁_def, reducedVotes₂_def]
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
    have hle := reducedVotes₂_lt_reducedVotes₁ hp_strict hij
    have hcast : ((reducedVotes₁ p i j - reducedVotes₂ p i j : ℕ) : ℝ) =
        (reducedVotes₁ p i j : ℝ) - reducedVotes₂ p i j := Nat.cast_sub hle.le
    rw [← hcast]
    exact_mod_cast hnat
  have hden_pos : (0 : ℝ) < (reducedVotes₁ p i j : ℝ) - reducedVotes₂ p i j :=
    sub_pos.mpr (by exact_mod_cast reducedVotes₂_lt_reducedVotes₁ hp_strict hij)
  have hc_lt_pair : c < 1 / ((reducedVotes₁ p i j : ℝ) - reducedVotes₂ p i j) :=
    lt_of_lt_of_le hc.2 (one_div_le_one_div_of_le hden_pos hsub_le)
  exact Ico_zero_inv_sub_subset_gapInterval_of_zero_mem
    (reducedVotes₂_lt_reducedVotes₁ hp_strict hij) (h0_mem i j hij) ⟨hc.1, hc_lt_pair⟩

-- Suppress false-positive `defsWithUnderscore` triggered by the `arxiv_2512_20686` namespace.
attribute [nolint defsWithUnderscore] reducedVotes₁ reducedVotes₂ periodCount

end Papers.arxiv_2512_20686
