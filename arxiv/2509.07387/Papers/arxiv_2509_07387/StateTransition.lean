module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Tianchun Li, Mengshi Lu, Pengyi
   Shi, "Dynamic Redeployment of Nurses Across Hospitals: A Sample Robust Optimization
   Approach", arXiv:2509.07387, https://arxiv.org/abs/2509.07387v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07387.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Secondment State Vector and Window-to-State Equivalences (`arXiv:2509.07387`, Section 3)

Formalization of the dynamic secondment state vector `z_t^{ij}(k)` (`1 ≤ k ≤ ω - 1`) and its exact
transition and aggregation properties from Section 3.1–3.2 of Wei Liu,
Tianchun Li, Mengshi Lu, and Pengyi Shi, *Dynamic Redeployment of Nurses Across Hospitals: A Sample
Robust Optimization Approach* (`arXiv:2509.07387`,
`Nurse_transshipment_problem_2.tex`):

1. **Secondment state vector (`secondmentState`)**: tracks nurses transferred from `i` to `j` having
   `k` remaining days at the start of day `t`, together with initial vanishing (`z_1 = 0`),
   terminal vanishing (`z_{T+1} = 0`), vanishing above `maxMinStay`, nonnegativity, and the state
   transition recursion `secondmentState_succ` (`secondmentState_succ_top` at `k = ω - 1`).
2. **Exact window-to-state equivalence**: identities bridging the active-window sums (`activeOut`,
   `activeIn`, `staffingImbalance` in Eq. (4)) to the state-vector
   representation whenever
   `1 ≤ spec.minStay i j`.
3. **Capacity invariance across steps (`secondmentState_sum_succ_le_of_step`)**: proving that
   state-capacity feasibility at step `t` preserves the committed-state bound
   `∑_{j,k} z_{t+1}^{ij}(k) ≤ spec.capacity i` into day `t + 1`.

## Main declarations

- `Papers.arxiv_2509_07387.secondmentState`,
  `Papers.arxiv_2509_07387.secondmentState_zero`,
  `Papers.arxiv_2509_07387.secondmentState_terminal`,
  `Papers.arxiv_2509_07387.secondmentState_succ`,
  `Papers.arxiv_2509_07387.secondmentState_succ_top`.
- `Papers.arxiv_2509_07387.sum_secondmentState_eq_sum_pastActiveWindow`,
  `Papers.arxiv_2509_07387.activeOut_eq_state_add_today`,
  `Papers.arxiv_2509_07387.activeIn_eq_state_add_today`,
  `Papers.arxiv_2509_07387.staffingImbalance_eq_state_form`,
  `Papers.arxiv_2509_07387.activeOut_le_iff_state_cap`.
- `Papers.arxiv_2509_07387.secondmentState_sum_succ_le_of_step`,
  `Papers.arxiv_2509_07387.secondmentState_sum_le_capacity_of_steps`.

## Source correspondence

- `Nurse_transshipment_problem_2.tex`, Section 3.1–3.2:
  - State definition and recursion (L725–736): `secondmentState`, `secondmentState_zero`,
    `secondmentState_terminal`, `secondmentState_succ`, `secondmentState_succ_top`.
  - Window-sum vs. state-vector imbalance Eq. (4) = Eq. (7) (L697–744):
    `staffingImbalance_eq_state_form`.
  - Inner capacity constraint equivalence Eq. (12) (L783):
    `activeOut_le_iff_state_cap`.

## Formalization Notes

- For `minStay i j = 0`, Eq. (4) has an empty day-`t` window sum and
  differs from Eq. (7) (`b_t^{ij} + ∑ k, z_t^{ij}(k)`); in the model's
  regime `∀ i j, 1 ≤ spec.minStay i j`, both agree identically (`staffingImbalance_eq_state_form`).

Zero `sorry`s, standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2509_07387

section SecondmentState

variable {L T : ℕ}

/-- State vector `z_t^{ij}(k)` tracking nurses transferred from `i` to `j` having `k` remaining
secondment days (`1 ≤ k`) at the beginning of day `t` before day-`t` deployment: the sum of
`b k₀ i j` over past days `k₀ < t` whose effective stay `effectiveStay spec i j k₀` satisfies
`k₀ + effectiveStay spec i j k₀ = t + k`. -/
@[expose] def secondmentState (spec : NetworkSpec L T) (b : TransferSchedule L T)
    (t : ℕ) (i j : Fin L) (k : ℕ) : ℝ :=
  ∑ k₀ : Fin T, if k₀.1 < t ∧ k₀.1 + effectiveStay spec i j k₀ = t + k then b k₀ i j else 0

/-- Definitional unfolding lemma for `secondmentState`. -/
lemma secondmentState_def (spec : NetworkSpec L T) (b : TransferSchedule L T)
    (t : ℕ) (i j : Fin L) (k : ℕ) :
    secondmentState spec b t i j k =
      ∑ k₀ : Fin T,
        if k₀.1 < t ∧ k₀.1 + effectiveStay spec i j k₀ = t + k then b k₀ i j else 0 := rfl

/-- At the start of day `0` (corresponding to `t = 1` in 1-based indexing), the secondment state
vanishes identically (`z_1 = 0`). -/
@[simp, grind =]
lemma secondmentState_zero (spec : NetworkSpec L T) (b : TransferSchedule L T)
    (i j : Fin L) (k : ℕ) :
    secondmentState spec b 0 i j k = 0 := by
  simp [secondmentState_def spec]

/-- At the terminal horizon `T` (corresponding to `z_{T+1} = 0` in 1-based indexing), all nurses
have returned home: `secondmentState spec b T i j k = 0` for all `k ≥ 1`. -/
@[simp, grind =]
lemma secondmentState_terminal (spec : NetworkSpec L T) (b : TransferSchedule L T)
    (i j : Fin L) {k : ℕ} (hk : 1 ≤ k) :
    secondmentState spec b T i j k = 0 := by
  rw [secondmentState_def]
  refine Finset.sum_eq_zero fun k₀ _ ↦ ?_
  rw [ite_eq_right_iff]
  rintro ⟨_, heq⟩
  have hrem := effectiveStay_le_rem spec i j k₀
  omega

/-- For `k ≥ maxMinStay spec`, `secondmentState spec b t i j k = 0` since no transfer has
strictly more than `maxMinStay spec - 1` remaining days after its departure day. -/
lemma secondmentState_eq_zero_of_le (spec : NetworkSpec L T) (b : TransferSchedule L T)
    (t : ℕ) (i j : Fin L) {k : ℕ} (hk : maxMinStay spec ≤ k) :
    secondmentState spec b t i j k = 0 := by
  rw [secondmentState_def]
  refine Finset.sum_eq_zero fun k₀ _ ↦ ?_
  rw [ite_eq_right_iff]
  rintro ⟨hk₀t, heq⟩
  have h1 := effectiveStay_le_minStay spec i j k₀
  have h2 := minStay_le_maxMinStay spec i j
  omega

/-- Nonnegativity of `secondmentState` when all prior deployment entries `b s i j` (`s < t`) are
nonnegative. -/
lemma secondmentState_nonneg_of_lt (spec : NetworkSpec L T) {b : TransferSchedule L T}
    {t : ℕ} (hb : ∀ s : Fin T, s.1 < t → ∀ i j, 0 ≤ b s i j) (i j : Fin L) (k : ℕ) :
    0 ≤ secondmentState spec b t i j k := by
  rw [secondmentState_def spec]
  refine Finset.sum_nonneg fun k₀ _ ↦ ?_
  split_ifs with h
  · exact hb k₀ h.1 i j
  · exact le_rfl

/-- Agreement of `secondmentState` whenever two schedules agree strictly before day `t`. -/
lemma secondmentState_eq_of_lt (spec : NetworkSpec L T) {b₁ b₂ : TransferSchedule L T}
    (t : ℕ) (hb : ∀ s : Fin T, s.1 < t → b₁ s = b₂ s) (i j : Fin L) (k : ℕ) :
    secondmentState spec b₁ t i j k = secondmentState spec b₂ t i j k := by
  rw [secondmentState_def spec, secondmentState_def spec]
  refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
  split_ifs with h
  · rw [hb k₀ h.1]
  · rfl

/-- State transition recursion (`z_{t+1}^{ij}(k) = z_t^{ij}(k+1) + b_t^{ij} 1_{μ^{ij}(t) = k+1}`)
holding uniformly for all `k : ℕ`. -/
theorem secondmentState_succ (spec : NetworkSpec L T) (b : TransferSchedule L T)
    (t : Fin T) (i j : Fin L) (k : ℕ) :
    secondmentState spec b (t.1 + 1) i j k =
      secondmentState spec b t.1 i j (k + 1) +
        if effectiveStay spec i j t = k + 1 then b t i j else 0 := by
  rw [secondmentState_def, secondmentState_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
  have hterm : (if t.1 < t.1 + 1 ∧ t.1 + effectiveStay spec i j t = t.1 + 1 + k then
      b t i j else 0) = if effectiveStay spec i j t = k + 1 then b t i j else 0 := by
    have hcond : (t.1 < t.1 + 1 ∧ t.1 + effectiveStay spec i j t = t.1 + 1 + k) ↔
        effectiveStay spec i j t = k + 1 := by omega
    simp only [hcond]
  rw [hterm, add_comm]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
  have hself : (if t.1 < t.1 ∧ t.1 + effectiveStay spec i j t = t.1 + (k + 1) then
      b t i j else 0) = 0 := by simp
  rw [hself, zero_add]
  refine Finset.sum_congr rfl fun k₀ hk₀ ↦ ?_
  have hne : k₀ ≠ t := (Finset.mem_erase.mp hk₀).1
  have hval : k₀.1 ≠ t.1 := fun h ↦ hne (Fin.ext h)
  have hcond : (k₀.1 < t.1 + 1 ∧ k₀.1 + effectiveStay spec i j k₀ = t.1 + 1 + k) ↔
      (k₀.1 < t.1 ∧ k₀.1 + effectiveStay spec i j k₀ = t.1 + (k + 1)) := by omega
  simp only [hcond]

/-- Top-level state transition equation (`z_{t+1}^{ij}(ω - 1) = b_t^{ij} 1_{μ^{ij}(t) = ω}`) when
`1 ≤ maxMinStay spec`. -/
theorem secondmentState_succ_top (spec : NetworkSpec L T) (b : TransferSchedule L T)
    (hω : 1 ≤ maxMinStay spec) (t : Fin T) (i j : Fin L) :
    secondmentState spec b (t.1 + 1) i j (maxMinStay spec - 1) =
      if effectiveStay spec i j t = maxMinStay spec then b t i j else 0 := by
  rw [secondmentState_succ, Nat.sub_add_cancel hω,
    secondmentState_eq_zero_of_le spec b t.1 i j le_rfl, zero_add]

/-- Remaining-days sum of the state vector equals the sum of past active transfers strictly before
day `t`. -/
lemma sum_secondmentState_eq_sum_pastActiveWindow (spec : NetworkSpec L T)
    (b : TransferSchedule L T) (t : Fin T) (i j : Fin L) :
    (∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec b t.1 i j k) =
      ∑ k₀ ∈ pastActiveWindow (spec.minStay i j) t, b k₀ i j := by
  rw [Finset.sum_congr rfl fun k _ ↦ secondmentState_def spec b t.1 i j k, Finset.sum_comm]
  have hterm (k₀ : Fin T) :
      (∑ k ∈ Finset.Ico 1 (maxMinStay spec),
        if k₀.1 < t.1 ∧ k₀.1 + effectiveStay spec i j k₀ = t.1 + k then b k₀ i j else 0) =
      if k₀ ∈ pastActiveWindow (spec.minStay i j) t then b k₀ i j else 0 := by
    by_cases hk₀ : k₀ ∈ pastActiveWindow (spec.minStay i j) t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk₀ h]
      obtain ⟨hk₀t, hlt⟩ := (mem_pastActiveWindow_iff (spec.minStay i j) t k₀).mp hk₀
      have hkt_nat : k₀.1 < t.1 := hk₀t
      have hmin : min (spec.minStay i j) (T - k₀.1) ≥ t.1 - k₀.1 + 1 :=
        le_min (by omega) (by omega)
      let r : ℕ := k₀.1 + effectiveStay spec i j k₀ - t.1
      have hr_ge : 1 ≤ r := by
        rw [show r = k₀.1 + effectiveStay spec i j k₀ - t.1 from rfl, effectiveStay_def]
        omega
      have hr_lt : r < maxMinStay spec := by
        have h1 := effectiveStay_le_minStay spec i j k₀
        have h2 := minStay_le_maxMinStay spec i j
        dsimp [r]
        omega
      rw [Finset.sum_eq_single r]
      · rw [ite_eq_left_iff]
        intro hnot
        exact False.elim (hnot ⟨hkt_nat, by dsimp [r]; omega⟩)
      · intro k _ hkr
        rw [ite_eq_right_iff]
        rintro ⟨_, heq⟩
        exact False.elim (hkr (by dsimp [r]; omega))
      · intro hr_not
        exact False.elim (hr_not (Finset.mem_Ico.mpr ⟨hr_ge, hr_lt⟩))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk₀]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [ite_eq_right_iff]
      rintro ⟨hk₀t, heq⟩
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have h1 := effectiveStay_le_minStay spec i j k₀
      have hlt : t.1 < k₀.1 + spec.minStay i j := by omega
      exact False.elim (hk₀ ((mem_pastActiveWindow_iff (spec.minStay i j) t k₀).mpr ⟨hk₀t, hlt⟩))
  rw [Finset.sum_congr rfl fun k₀ _ ↦ hterm k₀, ← Finset.sum_filter]
  congr 1
  simp [Finset.ext_iff]

/-- Exact equivalence between active outbound window sum (`activeOut`) and state vector plus
day-`t` outbound deployment (`∑_j ∑_{k=1}^{ω-1} z_t^{ij}(k) + ∑_j b_t^{ij}`), provided every
outbound pair satisfies `1 ≤ spec.minStay i j`. -/
theorem activeOut_eq_state_add_today (spec : NetworkSpec L T)
    (hω : ∀ i j, 1 ≤ spec.minStay i j) (b : TransferSchedule L T) (t : Fin T) (i : Fin L) :
    activeOut spec b t i =
      (∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec b t.1 i j k) +
        ∑ j : Fin L, b t i j := by
  rw [activeOut_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [activeWindow_eq_insert_past (hω i j) t,
    Finset.sum_insert (not_mem_pastActiveWindow_self (spec.minStay i j) t),
    sum_secondmentState_eq_sum_pastActiveWindow, add_comm]

/-- Exact equivalence between active inbound window sum (`activeIn`) and state vector plus
day-`t` inbound deployment (`∑_j ∑_{k=1}^{ω-1} z_t^{ji}(k) + ∑_j b_t^{ji}`), provided every
inbound pair satisfies `1 ≤ spec.minStay j i`. -/
theorem activeIn_eq_state_add_today (spec : NetworkSpec L T)
    (hω : ∀ i j, 1 ≤ spec.minStay i j) (b : TransferSchedule L T) (t : Fin T) (i : Fin L) :
    activeIn spec b t i =
      (∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec b t.1 j i k) +
        ∑ j : Fin L, b t j i := by
  rw [activeIn_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [activeWindow_eq_insert_past (hω j i) t,
    Finset.sum_insert (not_mem_pastActiveWindow_self (spec.minStay j i) t),
    sum_secondmentState_eq_sum_pastActiveWindow, add_comm]

/-- Exact identity between the window-sum imbalance and the
state-based imbalance for all `minStay ≥ 1`. -/
theorem staffingImbalance_eq_state_form (spec : NetworkSpec L T)
    (hω : ∀ i j, 1 ≤ spec.minStay i j) (b : TransferSchedule L T) (ξ : DemandMatrix L T)
    (t : Fin T) (i : Fin L) :
    staffingImbalance spec b ξ t i =
      ξ t i - (spec.capacity i -
        (∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec b t.1 i j k) -
        ∑ j : Fin L, b t i j +
        (∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec b t.1 j i k) +
        ∑ j : Fin L, b t j i) := by
  rw [staffingImbalance_def, activeOut_eq_state_add_today spec hω b t i,
    activeIn_eq_state_add_today spec hω b t i]
  ring

/-- Equivalence between the stochastic-program deployment capacity constraint
and the dynamic-programming state capacity constraint for all
`minStay ≥ 1`. -/
theorem activeOut_le_iff_state_cap (spec : NetworkSpec L T)
    (hω : ∀ i j, 1 ≤ spec.minStay i j) (b : TransferSchedule L T) (t : Fin T) (i : Fin L) :
    activeOut spec b t i ≤ spec.capacity i ↔
      ∑ j : Fin L, b t i j ≤ spec.capacity i -
        ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec b t.1 i j k := by
  rw [activeOut_eq_state_add_today spec hω b t i, le_sub_iff_add_le']

/-- Advancing one day preserves the committed-state upper bound `∑_{j,k} z_{t+1}^{ij}(k) ≤ K^i`
whenever `bHist` is nonnegative before day `t` and `bToday` is nonnegative and satisfies the
day-`t` state-capacity inequality. -/
theorem secondmentState_sum_succ_le_of_step (spec : NetworkSpec L T)
    {bHist : TransferSchedule L T} {t : Fin T}
    (hbHist : ∀ s : Fin T, s.1 < t.1 → ∀ i j, 0 ≤ bHist s i j)
    {bToday : Fin L → Fin L → ℝ} (hb0 : ∀ i j, 0 ≤ bToday i j)
    (hcap : ∀ i, ∑ j : Fin L, bToday i j ≤ spec.capacity i -
      ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec bHist t.1 i j k)
    (i : Fin L) :
    ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
      secondmentState spec (fun s ↦ if s = t then bToday else bHist s) (t.1 + 1) i j k ≤
      spec.capacity i := by
  let bNext : TransferSchedule L T := fun s ↦ if s = t then bToday else bHist s
  have hshift (j : Fin L) :
      ∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec bNext (t.1 + 1) i j k ≤
        (∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec bHist t.1 i j k) +
          bToday i j := by
    have hsucc : ∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec bNext (t.1 + 1) i j k =
        (∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec bHist t.1 i j (k + 1)) +
        ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
          if effectiveStay spec i j t = k + 1 then bToday i j else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [secondmentState_succ,
        secondmentState_eq_of_lt spec (b₁ := bNext) (b₂ := bHist) t.1 (fun s hs ↦ by
          have hne : s ≠ t := fun h ↦ by subst h; omega
          dsimp [bNext]
          split_ifs with h
          · exact False.elim (hne h)
          · rfl) i j (k + 1)]
      simp [bNext]
    have h1 : ∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec bHist t.1 i j (k + 1) ≤
        ∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec bHist t.1 i j k := by
      have htel : ∀ n : ℕ, 1 ≤ n →
          ∑ k ∈ Finset.Ico 1 n,
            (secondmentState spec bHist t.1 i j k - secondmentState spec bHist t.1 i j (k + 1)) =
          secondmentState spec bHist t.1 i j 1 - secondmentState spec bHist t.1 i j n := by
        intro n hn
        induction n with
        | zero => omega
        | succ m ih =>
          by_cases hm : m = 0
          · subst hm
            have hIco : Finset.Ico 1 1 = ∅ := by ext x; simp
            rw [hIco, Finset.sum_empty, sub_self]
          · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
            have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            have hm_not : m ∉ Finset.Ico 1 m := by simp
            rw [hIco, Finset.sum_insert hm_not, ih hm1]
            ring
      by_cases hω : maxMinStay spec = 0
      · rw [hω]; simp
      · have hω1 : 1 ≤ maxMinStay spec := Nat.pos_of_ne_zero hω
        have ht := htel (maxMinStay spec) hω1
        rw [Finset.sum_sub_distrib,
          secondmentState_eq_zero_of_le spec bHist t.1 i j le_rfl, sub_zero] at ht
        linarith [secondmentState_nonneg_of_lt spec hbHist i j 1]
    have h2 : (∑ k ∈ Finset.Ico 1 (maxMinStay spec),
          if effectiveStay spec i j t = k + 1 then bToday i j else 0) ≤ bToday i j := by
      by_cases hex : ∃ k ∈ Finset.Ico 1 (maxMinStay spec), effectiveStay spec i j t = k + 1
      · obtain ⟨r, hr, hreq⟩ := hex
        rw [Finset.sum_eq_single r]
        · split_ifs
          exact le_rfl
        · intro k _ hkr
          split_ifs with h
          · exact False.elim (hkr (by omega))
          · rfl
        · intro hrn
          exact False.elim (hrn hr)
      · rw [Finset.sum_eq_zero]
        · exact hb0 i j
        · intro k hk
          split_ifs with h
          · exact False.elim (hex ⟨k, hk, h⟩)
          · rfl
    linarith
  calc ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec bNext (t.1 + 1) i j k
      ≤ ∑ j : Fin L, ((∑ k ∈ Finset.Ico 1 (maxMinStay spec),
          secondmentState spec bHist t.1 i j k) + bToday i j) :=
        Finset.sum_le_sum fun j _ ↦ hshift j
    _ = (∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
          secondmentState spec bHist t.1 i j k) + ∑ j : Fin L, bToday i j :=
        Finset.sum_add_distrib
    _ ≤ spec.capacity i := by linarith [hcap i]

/-- Inductively, any schedule satisfying nonnegativity and the step capacity bound on all days
`s < m` satisfies the committed-state upper bound `∑_{j,k} z_m^{ij}(k) ≤ K^i` at day `m ≤ T`. -/
theorem secondmentState_sum_le_capacity_of_steps (spec : NetworkSpec L T)
    (hK : ∀ i, 0 ≤ spec.capacity i) (b : TransferSchedule L T) :
    ∀ (m : ℕ), m ≤ T →
      (∀ s : Fin T, s.1 < m →
        (∀ i j, 0 ≤ b s i j) ∧
        ∀ i, ∑ j : Fin L, b s i j ≤ spec.capacity i -
          ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec b s.1 i j k) →
      ∀ i, ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
        secondmentState spec b m i j k ≤ spec.capacity i := by
  intro m
  induction m with
  | zero =>
    intro _ _ i
    simp [hK i]
  | succ m ih =>
    intro hm hstep i
    have hmT : m < T := by omega
    let mFin : Fin T := ⟨m, hmT⟩
    have hm_bound := hstep mFin (by dsimp [mFin]; omega)
    have hb_eq : (fun s ↦ if s = mFin then b mFin else b s) = b := by
      ext s i' j'; split_ifs with h <;> [rw [h]; rfl]
    have hsucc := secondmentState_sum_succ_le_of_step spec (t := mFin)
      (fun s hs i' j' ↦ (hstep s (by dsimp [mFin] at hs; omega)).1 i' j')
      hm_bound.1 hm_bound.2 i
    simpa only [hb_eq] using hsucc

end SecondmentState

end Papers.arxiv_2509_07387
