module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lindermayr, Kirk Pruhs, Andréa W.
   Richa, Tegan Wilson, "Indirect Coflow Scheduling", arXiv:2511.12854,
   https://arxiv.org/abs/2511.12854. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12854.MainResults
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of the Average-Completion-Time Corollary and Non-Vacuity Witnesses

This module formally refutes the average-completion-time half of the Corollary at `main.tex`
lines 492–497 of *Indirect Coflow Scheduling* (`arXiv:2511.12854`) and its supporting premise
that `⌈B⌉` lower-bounds the optimal average completion time, under standard Lean axioms and
without any extra hypotheses:

- `counterexampleDemand`: for `q ≥ 2`, a zero-diagonal nonnegative integer demand matrix on
  `n = 2 * q ^ 2 + 2` nodes with `maxRowColSum = q`, `totalDemand = q ^ 2 + q`, and a direct
  integral feasible routing `counterexampleOptRouting` achieving `avgCompletionTime < 2`.
- `refute_ceil_B_avg_lower_bound`: disproves the premise `⌈B⌉ ≤ OPT_avg` (`main.tex:492`).
- `refute_corollary_avg_completion_vlb`: disproves the `O(log n)` average-completion-time
  approximation claim (`main.tex:494–497`) for **every** VLB uniform schedule feasible for
  `uniformDemand n (maxRowColSum D)`.
- `refute_corollary_avg_completion_alg`: disproves the same claim for the concrete unified
  Theorem-2 VLB algorithm `indirectIntegralRouting` under **both** standard completion time
  (`avgCompletionTime`) and early-arrival completion time (`avgEarlyCompletionTime`).
- `witness_thm_main1`, `witness_thm_main2`, `witness_corollary_makespan_approx`, and
  `witness_refutation_instance`: concrete non-degenerate joint-hypothesis witnesses.
-/

namespace Papers.arxiv_2511_12854

public section

/-! ### Counterexample Demand Matrix Family (`n = 2 * q ^ 2 + 2`, `B = q`) -/

/-- Counterexample demand matrix on `2 * q ^ 2 + 2` nodes: demand `q` on `(0, 1)` and unit
demand `1` on each disjoint pair `(2 * j, 2 * j + 1)` for `1 ≤ j ≤ q ^ 2`. -/
@[expose] public def counterexampleDemand (q : ℕ) :
    Matrix (Fin (2 * q ^ 2 + 2)) (Fin (2 * q ^ 2 + 2)) ℝ :=
  fun i j ↦
    if i.val = 0 ∧ j.val = 1 then (q : ℝ)
    else if i.val % 2 = 0 ∧ 2 ≤ i.val ∧ j.val = i.val + 1 then 1
    else 0

public theorem counterexampleDemand_nonneg (q : ℕ) (i j : Fin (2 * q ^ 2 + 2)) :
    0 ≤ counterexampleDemand q i j := by
  dsimp only [counterexampleDemand]
  split_ifs
  · exact Nat.cast_nonneg q
  · norm_num
  · exact le_rfl

public theorem counterexampleDemand_diag (q : ℕ) (i : Fin (2 * q ^ 2 + 2)) :
    counterexampleDemand q i i = 0 := by
  dsimp only [counterexampleDemand]
  have h1 : ¬ (i.val = 0 ∧ i.val = 1) := by omega
  have h2 : ¬ (i.val % 2 = 0 ∧ 2 ≤ i.val ∧ i.val = i.val + 1) := by omega
  simp only [h1, h2, ↓reduceIte]

public theorem counterexampleDemand_rowSum (q : ℕ) (i : Fin (2 * q ^ 2 + 2)) :
    rowSum (counterexampleDemand q) i =
      if i.val = 0 then (q : ℝ)
      else if i.val % 2 = 0 then 1
      else 0 := by
  rw [rowSum_eq_sum]
  dsimp only [counterexampleDemand]
  by_cases hi0 : i.val = 0
  · simp only [hi0, true_and, ↓reduceIte]
    rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (2 * q ^ 2 + 2))]
    · simp
    · intro j _ hj
      have hne : j.val ≠ 1 := fun h ↦ hj (Fin.ext h)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp only [hi0, false_and, ↓reduceIte]
    by_cases hev : i.val % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hi2 : 2 ≤ i.val := by omega
      have hilt : i.val + 1 < 2 * q ^ 2 + 2 := by have := i.isLt; omega
      rw [Finset.sum_eq_single (⟨i.val + 1, hilt⟩ : Fin (2 * q ^ 2 + 2))]
      · simp [hi2]
      · intro j _ hj
        have hne : j.val ≠ i.val + 1 := fun h ↦ hj (Fin.ext h)
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp only [hev, ↓reduceIte]
      apply Finset.sum_eq_zero; intro j _
      simp only [false_and, ↓reduceIte]

public theorem counterexampleDemand_colSum (q : ℕ) (j : Fin (2 * q ^ 2 + 2)) :
    colSum (counterexampleDemand q) j =
      if j.val = 1 then (q : ℝ)
      else if j.val % 2 = 1 then 1
      else 0 := by
  rw [colSum_eq_sum]
  dsimp only [counterexampleDemand]
  by_cases hj1 : j.val = 1
  · simp only [hj1, and_true, ↓reduceIte]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * q ^ 2 + 2))]
    · simp
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp only [hj1, and_false, ↓reduceIte]
    by_cases hodd : j.val % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have hj3 : 3 ≤ j.val := by omega
      have hjlt : j.val - 1 < 2 * q ^ 2 + 2 := by have := j.isLt; omega
      rw [Finset.sum_eq_single (⟨j.val - 1, hjlt⟩ : Fin (2 * q ^ 2 + 2))]
      · split_ifs with hc
        · rfl
        · exfalso; apply hc
          change (j.val - 1) % 2 = 0 ∧ 2 ≤ j.val - 1 ∧ j.val = j.val - 1 + 1
          omega
      · intro i _ hi
        have hne : ¬ (i.val % 2 = 0 ∧ 2 ≤ i.val ∧ j.val = i.val + 1) := by
          rintro ⟨_, _, h⟩; exact hi (Fin.ext (show i.val = j.val - 1 by omega))
        simp only [hne, ↓reduceIte]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp only [hodd, ↓reduceIte]
      apply Finset.sum_eq_zero; intro i _
      have hne : ¬ (i.val % 2 = 0 ∧ 2 ≤ i.val ∧ j.val = i.val + 1) := by omega
      simp only [hne, ↓reduceIte]

public theorem counterexampleDemand_maxRowColSum {q : ℕ} (hq : 2 ≤ q) :
    maxRowColSum (counterexampleDemand q) = (q : ℝ) := by
  have hge : (q : ℝ) ≤ maxRowColSum (counterexampleDemand q) := by
    have h0 := rowSum_le_maxRowColSum (counterexampleDemand q) (⟨0, by omega⟩)
    rw [counterexampleDemand_rowSum] at h0
    simpa using h0
  have hle : maxRowColSum (counterexampleDemand q) ≤ (q : ℝ) := by
    rw [maxRowColSum_le_iff (by omega)]
    constructor
    · intro i
      rw [counterexampleDemand_rowSum]
      split_ifs
      · exact le_rfl
      · exact_mod_cast (by omega : 1 ≤ q)
      · exact Nat.cast_nonneg q
    · intro j
      rw [counterexampleDemand_colSum]
      split_ifs
      · exact le_rfl
      · exact_mod_cast (by omega : 1 ≤ q)
      · exact Nat.cast_nonneg q
  exact le_antisymm hle hge

public theorem counterexampleDemand_totalDemand (q : ℕ) :
    totalDemand (counterexampleDemand q) = (q : ℝ) + ((q ^ 2 : ℕ) : ℝ) := by
  have htot : totalDemand (counterexampleDemand q) =
      ∑ i : Fin (2 * q ^ 2 + 2), rowSum (counterexampleDemand q) i := rfl
  rw [htot]
  simp only [counterexampleDemand_rowSum]
  have hsplit :
      ∑ i : Fin (2 * q ^ 2 + 2),
        (if i.val = 0 then (q : ℝ) else if i.val % 2 = 0 then 1 else 0) =
      (q : ℝ) + ∑ i : Fin (2 * q ^ 2 + 2) with i.val ≠ 0 ∧ i.val % 2 = 0, (1 : ℝ) := by
    let z0 : Fin (2 * q ^ 2 + 2) := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    conv_rhs =>
      rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hz_l : (if z0.val = 0 then (q : ℝ) else if z0.val % 2 = 0 then 1 else 0) = (q : ℝ) := by
      simp [z0]
    have hz_r : (if z0.val ≠ 0 ∧ z0.val % 2 = 0 then (1 : ℝ) else 0) = 0 := by simp [z0]
    rw [hz_l, hz_r, zero_add]
    congr 1
    apply Finset.sum_congr rfl; intro i hi
    have hne : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    simp [hne]
  rw [hsplit, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  let e : Fin (q ^ 2) ↪ Fin (2 * q ^ 2 + 2) :=
    { toFun := fun m ↦ ⟨2 * (m.val + 1), by have := m.isLt; omega⟩
      inj' := fun m₁ m₂ h ↦ Fin.ext (by
        have h1 : 2 * (m₁.val + 1) = 2 * (m₂.val + 1) := congrArg Fin.val h; omega) }
  have hset : (Finset.univ.filter fun i : Fin (2 * q ^ 2 + 2) ↦ i.val ≠ 0 ∧ i.val % 2 = 0) =
      Finset.univ.map e := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨hne, hev⟩
      have hlt : i.val / 2 - 1 < q ^ 2 := by
        have hdiv : i.val / 2 < q ^ 2 + 1 := Nat.div_lt_of_lt_mul (by have := i.isLt; omega)
        omega
      refine ⟨⟨i.val / 2 - 1, hlt⟩, Fin.ext ?_⟩
      change 2 * (i.val / 2 - 1 + 1) = i.val
      omega
    · rintro ⟨m, rfl⟩
      change 2 * (m.val + 1) ≠ 0 ∧ (2 * (m.val + 1)) % 2 = 0
      omega
  rw [hset, Finset.card_map, Finset.card_fin]

/-! ### Explicit Direct Integral Optimal Routing (`avgCompletionTime < 2`) -/

/-- Direct matching schedule of makespan `q` for `counterexampleDemand q`:
step `0` matches every `(2 * j, 2 * j + 1)` (`0 ≤ j ≤ q ^ 2`), and steps `1, …, q - 1`
match `(0, 1)`. -/
@[expose] public def counterexampleOptSchedule (q : ℕ) :
    Fin q → Matrix (Fin (2 * q ^ 2 + 2)) (Fin (2 * q ^ 2 + 2)) ℝ :=
  fun s i j ↦
    if s.val = 0 then
      if i.val % 2 = 0 ∧ j.val = i.val + 1 then 1 else 0
    else
      if i.val = 0 ∧ j.val = 1 then 1 else 0

/-- Direct integral routing induced by `counterexampleOptSchedule q`. -/
@[expose] public noncomputable def counterexampleOptRouting {q : ℕ} (hq : 2 ≤ q) :
    TimePath (2 * q ^ 2 + 2) q → ℝ :=
  directScheduleToRouting (by omega : 0 < q) (counterexampleDemand q)
    (counterexampleOptSchedule q)

/-- Elementary triangular sum `2 * ∑_{s : Fin q} (s.val + 1) = q * (q + 1)`. -/
private theorem two_mul_sum_fin_succ (q : ℕ) :
    2 * ∑ s : Fin q, (s.val + 1) = q * (q + 1) := by
  induction q with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Nat.mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- The explicit routing `counterexampleOptRouting hq` is feasible, direct, integral,
and has `avgCompletionTime < 2` for every `2 ≤ q`. -/
public theorem counterexampleOptRouting_spec {q : ℕ} (hq : 2 ≤ q) :
    IsFeasibleRouting (counterexampleDemand q) (counterexampleOptRouting hq) ∧
    IsDirect (counterexampleOptRouting hq) ∧
    IsIntegral (counterexampleOptRouting hq) ∧
    avgCompletionTime (counterexampleDemand q) (counterexampleOptRouting hq) < 2 := by
  let D := counterexampleDemand q
  let M := counterexampleOptSchedule q
  have hoff_eq : offDiagDemand D = D := by
    ext i j
    rw [offDiagDemand_apply]
    by_cases hij : i = j
    · subst hij; simp [D, counterexampleDemand_diag]
    · simp [hij]
  have hsched : IsDirectMatchingSchedule (offDiagDemand D) M := by
    rw [hoff_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s i j; dsimp only [M, counterexampleOptSchedule]; split_ifs <;> norm_num
    · intro s i
      rw [rowSum_eq_sum]
      dsimp only [M, counterexampleOptSchedule]
      by_cases hs0 : s.val = 0
      · simp only [hs0, ↓reduceIte]
        by_cases hev : i.val % 2 = 0
        · have hilt : i.val + 1 < 2 * q ^ 2 + 2 := by have := i.isLt; omega
          rw [Finset.sum_eq_single (⟨i.val + 1, hilt⟩ : Fin (2 * q ^ 2 + 2))]
          · simp [hev]
          · intro j _ hj; have hne : j.val ≠ i.val + 1 := fun h ↦ hj (Fin.ext h); simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · have h0 : ∑ j : Fin (2 * q ^ 2 + 2),
              (if i.val % 2 = 0 ∧ j.val = i.val + 1 then (1 : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro j _; simp [hev]
          linarith
      · simp only [hs0, ↓reduceIte]
        by_cases hi0 : i.val = 0
        · rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (2 * q ^ 2 + 2))]
          · simp [hi0]
          · intro j _ hj; have hne : j.val ≠ 1 := fun h ↦ hj (Fin.ext h); simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · have h0 : ∑ j : Fin (2 * q ^ 2 + 2),
              (if i.val = 0 ∧ j.val = 1 then (1 : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro j _; simp [hi0]
          linarith
    · intro s j
      rw [colSum_eq_sum]
      dsimp only [M, counterexampleOptSchedule]
      by_cases hs0 : s.val = 0
      · simp only [hs0, ↓reduceIte]
        by_cases hodd : j.val % 2 = 1
        · have hjlt : j.val - 1 < 2 * q ^ 2 + 2 := by have := j.isLt; omega
          rw [Finset.sum_eq_single (⟨j.val - 1, hjlt⟩ : Fin (2 * q ^ 2 + 2))]
          · split_ifs with hc
            · exact le_rfl
            · exfalso; apply hc
              change (j.val - 1) % 2 = 0 ∧ j.val = j.val - 1 + 1
              omega
          · intro i _ hi
            have hne : ¬ (i.val % 2 = 0 ∧ j.val = i.val + 1) := by
              rintro ⟨_, h⟩; exact hi (Fin.ext (show i.val = j.val - 1 by omega))
            simp only [hne, ↓reduceIte]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · have h0 : ∑ i : Fin (2 * q ^ 2 + 2),
              (if i.val % 2 = 0 ∧ j.val = i.val + 1 then (1 : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro i _
            have hne : ¬ (i.val % 2 = 0 ∧ j.val = i.val + 1) := by omega
            simp only [hne, ↓reduceIte]
          linarith
      · simp only [hs0, ↓reduceIte]
        by_cases hj1 : j.val = 1
        · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * q ^ 2 + 2))]
          · simp [hj1]
          · intro i _ hi; have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · have h0 : ∑ i : Fin (2 * q ^ 2 + 2),
              (if i.val = 0 ∧ j.val = 1 then (1 : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro i _; simp [hj1]
          linarith
    · intro i j
      dsimp only [D, M, counterexampleDemand, counterexampleOptSchedule]
      by_cases h01 : i.val = 0 ∧ j.val = 1
      · rcases h01 with ⟨hi, hj⟩
        simp [hi, hj]
      · simp only [h01, ↓reduceIte]
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin q)]
        · simp only [↓reduceIte]
          by_cases hstep : i.val % 2 = 0 ∧ j.val = i.val + 1
          · have hi2 : 2 ≤ i.val := by omega
            simp only [hstep, hi2, and_self, ↓reduceIte]
          · have hnot : ¬ (i.val % 2 = 0 ∧ 2 ≤ i.val ∧ j.val = i.val + 1) := by omega
            simp only [hstep, hnot, ↓reduceIte]
        · intro s _ hs
          have hne : s.val ≠ 0 := fun h ↦ hs (Fin.ext h)
          simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
  have hspec := directScheduleToRouting_spec (by omega : 0 < q)
    (counterexampleDemand_nonneg q) hsched
  have hdir : IsDirect (counterexampleOptRouting hq) :=
    directScheduleToRouting_isDirect (by omega : 0 < q) D M
  have hint : IsIntegral (counterexampleOptRouting hq) := by
    let Mconn : ConnectionSchedule (2 * q ^ 2 + 2) q := fun s ↦
      { outEdge := fun a ↦
          if s.val = 0 then
            if h : a.val % 2 = 0 then some ⟨a.val + 1, by have := a.isLt; omega⟩ else none
          else
            if a.val = 0 then some ⟨1, by omega⟩ else none
        irrefl := fun u v h ↦ by
          split_ifs at h with h1 h2 h3
          · injection h with h'; intro heq; subst heq
            have : u.val + 1 = u.val := congrArg Fin.val h'; omega
          · injection h with h'; intro heq; subst heq
            have : (1 : ℕ) = u.val := congrArg Fin.val h'; omega
        inDeg_le_one := fun u₁ u₂ v h₁ h₂ ↦ by
          by_cases hs0 : s.val = 0
          · simp only [hs0, ↓reduceIte] at h₁ h₂
            split_ifs at h₁ h₂ with hu₁ hu₂
            · injection h₁ with h₁'; injection h₂ with h₂'
              apply Fin.ext
              have e1 : u₁.val + 1 = v.val := congrArg Fin.val h₁'
              have e2 : u₂.val + 1 = v.val := congrArg Fin.val h₂'
              omega
          · simp only [hs0, ↓reduceIte] at h₁ h₂
            split_ifs at h₁ h₂ with hu₁ hu₂
            · exact Fin.ext (by omega) }
    have huses : UsesSchedule (counterexampleOptRouting hq) Mconn := by
      intro P hpos s a b huse
      have hex : ∃ s' i' j', i' ≠ j' ∧ P = TimePath.directHop s' i' j' ∧ 0 < M s' i' j' := by
        by_contra hno
        push Not at hno
        have h0 : counterexampleOptRouting hq P = 0 := by
          dsimp only [counterexampleOptRouting]
          rw [directScheduleToRouting_eq_sum]
          have hv : ∑ k : Fin (2 * q ^ 2 + 2),
              (if P = TimePath.virtualOne (by omega : 0 < q) k then
                counterexampleDemand q k k else 0) = 0 := by
            apply Finset.sum_eq_zero; intro k _
            rw [counterexampleDemand_diag]; simp
          rw [hv, zero_add]
          apply Finset.sum_eq_zero; intro s' _
          apply Finset.sum_eq_zero; intro i' _
          apply Finset.sum_eq_zero; intro j' _
          split_ifs with hc
          · exact le_antisymm (hno s' i' j' hc.1 hc.2) (hsched.nonneg s' i' j')
          · rfl
        linarith
      rcases hex with ⟨s', i', j', _, rfl, hmpos⟩
      rw [TimePath.directHop_usesPhysEdge_iff] at huse
      rcases huse with ⟨_, rfl, rfl, rfl⟩
      dsimp only [M, counterexampleOptSchedule] at hmpos
      dsimp only [Mconn]
      by_cases hs0 : s.val = 0
      · simp only [hs0, ↓reduceIte] at hmpos ⊢
        by_cases hc : a.val % 2 = 0 ∧ b.val = a.val + 1
        · simp only [hc.1, ↓reduceDIte]
          congr 1; exact Fin.ext hc.2.symm
        · simp only [hc, ↓reduceIte] at hmpos; linarith
      · simp only [hs0, ↓reduceIte] at hmpos ⊢
        by_cases hc : a.val = 0 ∧ b.val = 1
        · simp only [hc.1, ↓reduceIte]
          congr 1; exact Fin.ext hc.2.symm
        · simp only [hc, ↓reduceIte] at hmpos; linarith
    exact isIntegral_of_usesSchedule hspec.1.nonneg huses
  have hdiag0 : ∑ i : Fin (2 * q ^ 2 + 2), D i i = 0 := by
    apply Finset.sum_eq_zero; intro i _; exact counterexampleDemand_diag q i
  have hcost_eq : totalCompletionTime (counterexampleOptRouting hq) = directScheduleCost M := by
    dsimp only [counterexampleOptRouting]
    rw [hspec.2.2, hdiag0, zero_add]
  have hstep_sum : ∀ s : Fin q,
      ∑ i : Fin (2 * q ^ 2 + 2), ∑ j : Fin (2 * q ^ 2 + 2), M s i j =
      if s.val = 0 then ((q ^ 2 : ℕ) : ℝ) + 1 else 1 := by
    intro s
    dsimp only [M, counterexampleOptSchedule]
    by_cases hs0 : s.val = 0
    · simp only [hs0, ↓reduceIte]
      have hinner : ∀ i : Fin (2 * q ^ 2 + 2),
          ∑ j : Fin (2 * q ^ 2 + 2), (if i.val % 2 = 0 ∧ j.val = i.val + 1 then (1 : ℝ) else 0) =
          if i.val % 2 = 0 then 1 else 0 := by
        intro i
        by_cases hev : i.val % 2 = 0
        · simp only [hev, true_and, ↓reduceIte]
          have hilt : i.val + 1 < 2 * q ^ 2 + 2 := by have := i.isLt; omega
          rw [Finset.sum_eq_single (⟨i.val + 1, hilt⟩ : Fin (2 * q ^ 2 + 2))]
          · simp
          · intro j _ hj; have hne : j.val ≠ i.val + 1 := fun h ↦ hj (Fin.ext h); simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · simp only [hev, false_and, ↓reduceIte, Finset.sum_const_zero]
      simp only [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      let e : Fin (q ^ 2 + 1) ↪ Fin (2 * q ^ 2 + 2) :=
        { toFun := fun m ↦ ⟨2 * m.val, by have := m.isLt; omega⟩
          inj' := fun m₁ m₂ h ↦ Fin.ext (by
            have h1 : 2 * m₁.val = 2 * m₂.val := congrArg Fin.val h; omega) }
      have hset : (Finset.univ.filter fun i : Fin (2 * q ^ 2 + 2) ↦ i.val % 2 = 0) =
          Finset.univ.map e := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hev
          have hlt : i.val / 2 < q ^ 2 + 1 := Nat.div_lt_of_lt_mul (by have := i.isLt; omega)
          refine ⟨⟨i.val / 2, hlt⟩, Fin.ext ?_⟩
          change 2 * (i.val / 2) = i.val; omega
        · rintro ⟨m, rfl⟩; change (2 * m.val) % 2 = 0; omega
      rw [hset, Finset.card_map, Finset.card_fin]
      push_cast; rfl
    · simp only [hs0, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * q ^ 2 + 2))]
      · rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (2 * q ^ 2 + 2))]
        · simp
        · intro j _ hj; have hne : j.val ≠ 1 := fun h ↦ hj (Fin.ext h); simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro i _ hi
        apply Finset.sum_eq_zero; intro j _
        have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
  have hcost_val : 2 * totalCompletionTime (counterexampleOptRouting hq) =
      2 * ((q ^ 2 : ℕ) : ℝ) + (q : ℝ) * ((q : ℝ) + 1) := by
    rw [hcost_eq]
    have hre : ∑ s : Fin q, (((s.val : ℝ) + 1) *
        ∑ i : Fin (2 * q ^ 2 + 2), ∑ j : Fin (2 * q ^ 2 + 2), M s i j) =
        ((q ^ 2 : ℕ) : ℝ) + ∑ s : Fin q, ((s.val : ℝ) + 1) := by
      simp only [hstep_sum]
      have hsplit : ∑ s : Fin q, ((s.val : ℝ) + 1) *
            (if s.val = 0 then ((q ^ 2 : ℕ) : ℝ) + 1 else 1) =
          ∑ s : Fin q, ((if s.val = 0 then ((q ^ 2 : ℕ) : ℝ) else 0) + ((s.val : ℝ) + 1)) := by
        apply Finset.sum_congr rfl; intro s _
        by_cases hs0 : s.val = 0
        · simp [hs0]
        · simp [hs0]
      rw [hsplit, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin q)]
      · simp
      · intro s _ hs; have hne : s.val ≠ 0 := fun h ↦ hs (Fin.ext h); simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have htri : (2 : ℝ) * ∑ s : Fin q, ((s.val : ℝ) + 1) = (q : ℝ) * ((q : ℝ) + 1) := by
      have hnat := two_mul_sum_fin_succ q
      have hcast : ((2 * ∑ s : Fin q, (s.val + 1) : ℕ) : ℝ) = ((q * (q + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    have hcost_comm : directScheduleCost M =
        ∑ s : Fin q, ((s.val : ℝ) + 1) *
          ∑ i : Fin (2 * q ^ 2 + 2), ∑ j : Fin (2 * q ^ 2 + 2), M s i j := by
      rw [directScheduleCost_eq_sum]
      calc
        ∑ i : Fin (2 * q ^ 2 + 2), ∑ j : Fin (2 * q ^ 2 + 2), ∑ s : Fin q,
            ((s.val + 1 : ℕ) : ℝ) * M s i j
          = ∑ i : Fin (2 * q ^ 2 + 2), ∑ s : Fin q, ∑ j : Fin (2 * q ^ 2 + 2),
              ((s.val + 1 : ℕ) : ℝ) * M s i j :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ s : Fin q, ∑ i : Fin (2 * q ^ 2 + 2), ∑ j : Fin (2 * q ^ 2 + 2),
              ((s.val + 1 : ℕ) : ℝ) * M s i j := Finset.sum_comm
        _ = _ := by
              apply Finset.sum_congr rfl; intro s _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
              push_cast; rfl
    rw [← hcost_comm] at hre
    linarith
  have htot_eq : totalDemand D = (q : ℝ) + ((q ^ 2 : ℕ) : ℝ) := counterexampleDemand_totalDemand q
  have htot_pos : 0 < totalDemand D := by
    rw [htot_eq]
    have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    positivity
  have havg_lt : avgCompletionTime D (counterexampleOptRouting hq) < 2 := by
    rw [avgCompletionTime_eq_div, div_lt_iff₀ htot_pos, htot_eq]
    have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq2 : ((q ^ 2 : ℕ) : ℝ) = (q : ℝ) ^ 2 := by push_cast; rfl
    rw [hq2] at hcost_val ⊢
    nlinarith
  exact ⟨hspec.1, hdir, hint, havg_lt⟩

/-! ### Refutations of `main.tex` Lines 492–497 -/

/-- **Refutation of the premise at `main.tex:492`**: `⌈B⌉` is NOT a lower bound on the optimal
average completion time (even for zero-diagonal nonnegative integer demand matrices and direct
integral routings). For every `C : ℝ`, there exist `n ≥ 2` and a zero-diagonal nonnegative demand
matrix `D` with `C < maxRowColSum D` and a feasible direct integral routing with
`avgCompletionTime D f < 2`. -/
public theorem refute_ceil_B_avg_lower_bound :
    ∀ C : ℝ, ∃ (n : ℕ), 2 ≤ n ∧
      ∃ D : Matrix (Fin n) (Fin n) ℝ,
        (∀ i j, 0 ≤ D i j) ∧ (∀ i, D i i = 0) ∧ 0 < totalDemand D ∧
        C < maxRowColSum D ∧
        ∃ (T : ℕ) (f : TimePath n T → ℝ),
          IsFeasibleRouting D f ∧ IsDirect f ∧ IsIntegral f ∧
          avgCompletionTime D f < 2 := by
  intro C
  let q : ℕ := max 2 (Nat.ceil C + 1)
  have hq : 2 ≤ q := le_max_left _ _
  have hCq : C < (q : ℝ) := by
    have h1 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have h2 : Nat.ceil C + 1 ≤ q := le_max_right _ _
    have h3 : (Nat.ceil C : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast h2
    linarith
  have hopt := counterexampleOptRouting_spec hq
  refine ⟨2 * q ^ 2 + 2, by omega, counterexampleDemand q,
    counterexampleDemand_nonneg q, counterexampleDemand_diag q, ?_, ?_,
    q, counterexampleOptRouting hq, hopt.1, hopt.2.1, hopt.2.2.1, hopt.2.2.2⟩
  · rw [counterexampleDemand_totalDemand]
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    positivity
  · rw [counterexampleDemand_maxRowColSum hq]
    exact hCq

/-- Helper: log₂ bound for `n = 2 * (2 ^ (2 * s)) ^ 2 + 2` (`s ≥ 4`). -/
private theorem counterexample_log_bound {s : ℕ} (hs : 4 ≤ s) :
    Real.logb 2 ((2 * (2 ^ (2 * s)) ^ 2 + 2 : ℕ) : ℝ) ≤ 6 * (s : ℝ) := by
  have hpow : 2 * (2 ^ (2 * s)) ^ 2 + 2 ≤ 2 ^ (4 * s + 2) := by
    have h1 : 2 * (2 ^ (2 * s)) ^ 2 = 2 ^ (4 * s + 1) := by
      rw [← pow_mul, ← pow_succ']; ring_nf
    have h2 : 2 ≤ 2 ^ (4 * s + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (4 * s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    have h3 : 2 ^ (4 * s + 2) = 2 ^ (4 * s + 1) + 2 ^ (4 * s + 1) := by
      rw [pow_succ]; ring
    omega
  have hpow_r : ((2 * (2 ^ (2 * s)) ^ 2 + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (4 * s + 2) := by
    exact_mod_cast hpow
  have hpos : (0 : ℝ) < ((2 * (2 ^ (2 * s)) ^ 2 + 2 : ℕ) : ℝ) := by positivity
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hpow_r
  have hlog' : Real.logb 2 ((2 * (2 ^ (2 * s)) ^ 2 + 2 : ℕ) : ℝ) ≤ ((4 * s + 2 : ℕ) : ℝ) := by
    simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hlog
  have hcast : ((4 * s + 2 : ℕ) : ℝ) = 4 * (s : ℝ) + 2 := by push_cast; rfl
  have hs_r : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  linarith

/-- **Refutation of the Average-Completion-Time Half of the Corollary (`main.tex:494–497`)
for EVERY VLB Uniform Schedule**: for every `C : ℝ`, there exist `n ≥ 2`, a zero-diagonal
nonnegative demand matrix `D` (`0 < totalDemand D`), and a feasible direct integral routing
`f_opt` such that for EVERY connection schedule `(T, M)` and feasible uniform routing `f_unif`
for `uniformDemand n (maxRowColSum D)`,
`C * log₂ n * avgCompletionTime D f_opt < avgCompletionTime D (vlbRouting D f_unif)`. -/
public theorem refute_corollary_avg_completion_vlb :
    ∀ C : ℝ, ∃ (n : ℕ), 2 ≤ n ∧
      ∃ D : Matrix (Fin n) (Fin n) ℝ,
        (∀ i j, 0 ≤ D i j) ∧ (∀ i, D i i = 0) ∧ 0 < totalDemand D ∧
        ∃ (T_opt : ℕ) (f_opt : TimePath n T_opt → ℝ),
          IsFeasibleRouting D f_opt ∧ IsDirect f_opt ∧ IsIntegral f_opt ∧
          ∀ (T : ℕ) (M : ConnectionSchedule n T) (f_unif : TimePath n T → ℝ),
            IsFeasibleRouting (uniformDemand n (maxRowColSum D)) f_unif →
            UsesSchedule f_unif M →
            C * Real.logb 2 (n : ℝ) * avgCompletionTime D f_opt <
              avgCompletionTime D (vlbRouting D f_unif) := by
  intro C
  let C' : ℝ := max C 1
  let s : ℕ := max 4 (Nat.ceil (864 * C') + 1)
  have hs4 : 4 ≤ s := le_max_left _ _
  have hs_gt : 864 * C' < (s : ℝ) := by
    have h1 : 864 * C' ≤ (Nat.ceil (864 * C') : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (864 * C') : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast le_max_right 4 _
    linarith
  let q : ℕ := 2 ^ (2 * s)
  let n : ℕ := 2 * q ^ 2 + 2
  have hq2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [q] using this
  have hn2 : 2 ≤ n := by dsimp only [n]; omega
  let D := counterexampleDemand q
  have hB_eq : maxRowColSum D = (q : ℝ) := counterexampleDemand_maxRowColSum hq2
  have htot_pos : 0 < totalDemand D := by
    rw [counterexampleDemand_totalDemand]
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    positivity
  have hopt := counterexampleOptRouting_spec hq2
  refine ⟨n, hn2, D, counterexampleDemand_nonneg q, counterexampleDemand_diag q, htot_pos,
    q, counterexampleOptRouting hq2, hopt.1, hopt.2.1, hopt.2.2.1, ?_⟩
  intro T M f_unif hf_unif hM
  rw [hB_eq] at hf_unif
  have hB2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hBpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hint_unif : IsIntegral f_unif := isIntegral_of_usesSchedule hf_unif.nonneg hM
  have hlow := uniform_mid_B_lower hn2 hB2 hf_unif hint_unif
  have hvlb := vlb_reduction (by omega : 0 < n) hBpos hf_unif hM
    (counterexampleDemand_nonneg q) (le_of_eq hB_eq)
  have havg_ge_T : (T : ℝ) + 1 ≤ avgCompletionTime D (vlbRouting D f_unif) := by
    have h1 := (hvlb.2.2.2.2 htot_pos).1
    push_cast at h1
    exact h1
  have hq_sq_le : (q : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) := by
    have : q ^ 2 ≤ n := by dsimp only [n]; omega
    exact_mod_cast this
  have hlogq_pos : 0 < Real.logb 2 (q : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hB2
    rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h1
    linarith
  have h2logq_le : 2 * Real.logb 2 (q : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hq_sq_le
    rw [Real.logb_pow] at h1
    push_cast at h1
    exact h1
  have hratio_ge : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) / Real.logb 2 (q : ℝ) :=
    (le_div_iff₀ hlogq_pos).mpr h2logq_le
  have hT_ge : (q : ℝ) / 72 ≤ (T : ℝ) := by
    have h1 := hlow.1
    have h2 : (q : ℝ) * Real.logb 2 (n : ℝ) / Real.logb 2 (q : ℝ) =
        (q : ℝ) * (Real.logb 2 (n : ℝ) / Real.logb 2 (q : ℝ)) := by ring
    rw [h2] at h1
    have h3 : (q : ℝ) * 2 ≤ (q : ℝ) * (Real.logb 2 (n : ℝ) / Real.logb 2 (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hratio_ge (by positivity)
    linarith
  have hs_lt_pow : s < 2 ^ s := Nat.lt_two_pow_self
  have hq_ge_s2 : (s : ℝ) * (s : ℝ) ≤ (q : ℝ) := by
    have hnat : s * s ≤ q := by
      have h1 : s * s ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul (le_of_lt hs_lt_pow) (le_of_lt hs_lt_pow)
      have h2 : 2 ^ s * 2 ^ s = q := by dsimp only [q]; rw [← pow_add]; congr 1; omega
      omega
    exact_mod_cast hnat
  have hlogn_le : Real.logb 2 (n : ℝ) ≤ 6 * (s : ℝ) := counterexample_log_bound hs4
  have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  have havg_opt_nn : 0 ≤ avgCompletionTime D (counterexampleOptRouting hq2) := by
    rw [avgCompletionTime_eq_div]
    apply div_nonneg (totalCompletionTime_nonneg hopt.1.nonneg) (le_of_lt htot_pos)
  have hC_le : C ≤ C' := le_max_left _ _
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have h4 : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4
    linarith
  have hupper : C * Real.logb 2 (n : ℝ) * avgCompletionTime D (counterexampleOptRouting hq2) ≤
      12 * C' * (s : ℝ) := by
    have h1 : C' * Real.logb 2 (n : ℝ) ≤ C' * (6 * (s : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogn_le (le_of_lt hC'_pos)
    have h2 : C' * Real.logb 2 (n : ℝ) * avgCompletionTime D (counterexampleOptRouting hq2) ≤
        C' * (6 * (s : ℝ)) * 2 :=
      mul_le_mul h1 (le_of_lt hopt.2.2.2) havg_opt_nn (by positivity)
    have h3 : C * Real.logb 2 (n : ℝ) * avgCompletionTime D (counterexampleOptRouting hq2) ≤
        C' * Real.logb 2 (n : ℝ) * avgCompletionTime D (counterexampleOptRouting hq2) := by
      gcongr
    linarith
  nlinarith

/-- Dependent transport helper for `vlbRouting` along an equality of Phase-1 makespans. -/
private theorem vlbRouting_avgEarly_transport {n T₁ T₂ : ℕ} (hT : T₁ = T₂)
    (D : Matrix (Fin n) (Fin n) ℝ) (f_unif : TimePath n T₂ → ℝ) :
    avgEarlyCompletionTime D (vlbRouting D (hT ▸ f_unif)) =
      avgEarlyCompletionTime D (vlbRouting D f_unif) := by
  subst hT; rfl

/-- Dependent transport helper for `indirectIntegralRouting` along an equality of bandwidth `B`. -/
private theorem indirectIntegralRouting_avgEarly_congr {n : ℕ} {B₁ B₂ : ℝ} (hB : B₁ = B₂)
    (hn : 2 ≤ n) (h₁ : 0 < B₁) (h₂ : 0 < B₂) (D : Matrix (Fin n) (Fin n) ℝ) :
    avgEarlyCompletionTime D (indirectIntegralRouting n B₁ hn h₁ D) =
      avgEarlyCompletionTime D (indirectIntegralRouting n B₂ hn h₂ D) := by
  subst hB; rfl

/-- **Refutation on the Concrete Theorem-2 Algorithm `indirectIntegralRouting`
(BOTH standard `avgCompletionTime` AND early-arrival `avgEarlyCompletionTime`)**:
even if each flow unit is credited with the earliest step `t ≥ 1` at which its path visits its
destination (`avgEarlyCompletionTime`), the unified mixed-radix VLB algorithm of Theorem 2 fails
to achieve an `O(log n)` approximation to optimal average completion time. -/
public theorem refute_corollary_avg_completion_alg :
    ∀ C : ℝ, ∃ (n : ℕ) (hn : 2 ≤ n) (D : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, 0 ≤ D i j) ∧ (∀ i, D i i = 0) ∧ 0 < totalDemand D ∧
      ∃ (hB : 0 < maxRowColSum D) (T_opt : ℕ) (f_opt : TimePath n T_opt → ℝ),
        IsFeasibleRouting D f_opt ∧ IsDirect f_opt ∧ IsIntegral f_opt ∧
        C * Real.logb 2 (n : ℝ) * avgCompletionTime D f_opt <
          avgCompletionTime D (indirectIntegralRouting n (maxRowColSum D) hn hB D) ∧
        C * Real.logb 2 (n : ℝ) * avgCompletionTime D f_opt <
          avgEarlyCompletionTime D (indirectIntegralRouting n (maxRowColSum D) hn hB D) := by
  classical
  intro C
  let C' : ℝ := max C 1
  let s : ℕ := max 4 (Nat.ceil (864 * C') + 1)
  have hs4 : 4 ≤ s := le_max_left _ _
  have hs_gt : 864 * C' < (s : ℝ) := by
    have h1 : 864 * C' ≤ (Nat.ceil (864 * C') : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (864 * C') : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast le_max_right 4 _
    linarith
  let q : ℕ := 2 ^ (2 * s)
  let n : ℕ := 2 * q ^ 2 + 2
  have hq4 : 4 ≤ q := by
    have : 2 ^ 2 ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [q] using this
  have hq2 : 2 ≤ q := by omega
  have hn2 : 2 ≤ n := by dsimp only [n]; omega
  let D := counterexampleDemand q
  have hB_eq : maxRowColSum D = (q : ℝ) := counterexampleDemand_maxRowColSum hq2
  have hB2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hBpos_q : (0 : ℝ) < (q : ℝ) := by linarith
  have hBpos : 0 < maxRowColSum D := hB_eq ▸ hBpos_q
  have hBn : (q : ℝ) ≤ (n : ℝ) := by
    have : q ≤ n := by
      have : q ≤ q * q := Nat.le_mul_self q
      dsimp only [n]; rw [sq]; omega
    exact_mod_cast this
  have htot_eq : totalDemand D = (q : ℝ) + ((q ^ 2 : ℕ) : ℝ) := counterexampleDemand_totalDemand q
  have htot_pos : 0 < totalDemand D := by rw [htot_eq]; positivity
  have hopt := counterexampleOptRouting_spec hq2
  let c := midBConfig n (q : ℝ) hn2 hB2 hBn
  have hc_b : c.b = q := Nat.floor_natCast q
  have hc_k : c.k = 2 := by
    change Nat.log (Nat.floor (q : ℝ)) n = 2
    rw [Nat.floor_natCast]
    rw [Nat.log_eq_iff (Or.inr ⟨by omega, by dsimp only [n]; omega⟩)]
    constructor
    · dsimp only [n]; omega
    · dsimp only [n]
      have hq3 : q ^ 3 = q * q ^ 2 := by ring
      rw [hq3]
      nlinarith
  have hc_r : c.r = 2 := by
    change n / (Nat.floor (q : ℝ)) ^ (Nat.log (Nat.floor (q : ℝ)) n) = 2
    have hlog2 : Nat.log (Nat.floor (q : ℝ)) n = 2 := hc_k
    rw [hlog2, Nat.floor_natCast]
    dsimp only [n]
    have hq2_pos : 0 < q ^ 2 := by positivity
    have h2lt : 2 < q ^ 2 := by nlinarith
    rw [Nat.mul_comm 2 (q ^ 2), Nat.mul_add_div hq2_pos, Nat.div_eq_of_lt h2lt, Nat.add_zero]
  have hc_M : c.M = 2 * q ^ 2 := by
    rw [c.M_eq, hc_r, hc_b, hc_k]
  have hc_T_ge : 2 * q ≤ c.T := by
    have hmf : c.mf = q := by
      change Nat.ceil (q : ℝ) = q
      exact Nat.ceil_natCast q
    rw [c.T_eq, c.len0_eq, c.len3_eq]
    omega
  let f_c : TimePath n c.T → ℝ := c.routing (q : ℝ)
  have hEqT : uniformAlgMakespan n (q : ℝ) hn2 = c.T :=
    uniformAlgMakespan_of_mid hn2 hB2 hBn
  have hEqR : uniformAlgRouting n (q : ℝ) hn2 hBpos_q = hEqT ▸ f_c :=
    uniformAlgRouting_of_mid hn2 hBpos_q hB2 hBn
  have hearly_eq :
      avgEarlyCompletionTime D (indirectIntegralRouting n (maxRowColSum D) hn2 hBpos D) =
      avgEarlyCompletionTime D (vlbRouting D f_c) := by
    rw [indirectIntegralRouting_avgEarly_congr hB_eq hn2 hBpos hBpos_q D,
      indirectIntegralRouting_eq_vlb, hEqR]
    exact vlbRouting_avgEarly_transport hEqT D f_c
  have hspec_c := uniform_mid_B_upper hn2 hB2 hBn
  have hf_c_nn : ∀ P : TimePath n c.T, 0 ≤ f_c P := hspec_c.1.nonneg
  have hpair_c : ∀ u w : Fin n, pairFlow f_c u w = (q : ℝ) / (n : ℝ) := hspec_c.2.2.2.1
  have hpf_pos : ∀ u w : Fin n, 0 < pairFlow f_c u w := fun u w ↦ by
    rw [hpair_c]; positivity
  have hnorm : ∀ u w : Fin n,
      ∑ P : TimePath n c.T with P.src = u ∧ P.dst = w, f_c P / pairFlow f_c u w = 1 := by
    intro u w
    rw [← Finset.sum_div (Finset.univ.filter fun P : TimePath n c.T ↦ P.src = u ∧ P.dst = w)
      f_c (pairFlow f_c u w)]
    exact div_self (ne_of_gt (hpf_pos u w))
  have hterm_nn : ∀ P₁ P₂ : TimePath n c.T,
      0 ≤ ((P₁.concat P₂).earliestVisit (P₁.concat P₂).dst : ℝ) *
        ((D P₁.src P₂.dst / (n : ℝ)) *
          (f_c P₁ / pairFlow f_c P₁.src P₁.dst) *
          (f_c P₂ / pairFlow f_c P₂.src P₂.dst)) := by
    intro P₁ P₂
    have h1 : 0 ≤ D P₁.src P₂.dst := counterexampleDemand_nonneg q P₁.src P₂.dst
    have h2 : 0 ≤ f_c P₁ := hf_c_nn P₁
    have h3 : 0 ≤ f_c P₂ := hf_c_nn P₂
    have h4 : 0 < pairFlow f_c P₁.src P₁.dst := hpf_pos P₁.src P₁.dst
    have h5 : 0 < pairFlow f_c P₂.src P₂.dst := hpf_pos P₂.src P₂.dst
    positivity
  have hearly_sum :
      totalEarlyCompletionTime (vlbRouting D f_c) =
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        ∑ P₁ : TimePath n c.T with P₁.src = u ∧ P₁.dst = w,
          ∑ P₂ : TimePath n c.T with P₂.src = w ∧ P₂.dst = v,
            ((P₁.concat P₂).earliestVisit v : ℝ) *
              ((D u v / (n : ℝ)) *
                (f_c P₁ / pairFlow f_c u w) *
                (f_c P₂ / pairFlow f_c w v)) := by
    rw [totalEarlyCompletionTime_eq_sum, sum_mul_vlbRouting]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := (Finset.univ : Finset (Fin n)))
      (g := TimePath.src) (fun _ _ ↦ Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_comm]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun P₁ : TimePath n c.T ↦ P₁.src = u)
      (t := (Finset.univ : Finset (Fin n)))
      (g := TimePath.dst) (fun _ _ ↦ Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro w _
    have hfilt1 : (Finset.univ.filter fun P₁ : TimePath n c.T ↦ P₁.src = u).filter
        (fun P₁ ↦ P₁.dst = w) =
        Finset.univ.filter fun P₁ : TimePath n c.T ↦ P₁.src = u ∧ P₁.dst = w := by
      ext P₁; simp
    rw [hfilt1]
    have hinner : ∀ P₁ ∈ Finset.univ.filter (fun P₁ : TimePath n c.T ↦ P₁.src = u ∧ P₁.dst = w),
        ∑ P₂ : TimePath n c.T with P₁.dst = P₂.src,
          ((P₁.concat P₂).earliestVisit (P₁.concat P₂).dst : ℝ) *
            ((D P₁.src P₂.dst / (n : ℝ)) *
              (f_c P₁ / pairFlow f_c P₁.src P₁.dst) *
              (f_c P₂ / pairFlow f_c P₂.src P₂.dst)) =
        ∑ v : Fin n, ∑ P₂ : TimePath n c.T with P₂.src = w ∧ P₂.dst = v,
          ((P₁.concat P₂).earliestVisit v : ℝ) *
            ((D u v / (n : ℝ)) *
              (f_c P₁ / pairFlow f_c u w) *
              (f_c P₂ / pairFlow f_c w v)) := by
      intro P₁ hP₁
      rcases (Finset.mem_filter.mp hP₁).2 with ⟨hu1, hw1⟩
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter fun P₂ : TimePath n c.T ↦ P₁.dst = P₂.src)
        (t := (Finset.univ : Finset (Fin n)))
        (g := TimePath.dst) (fun _ _ ↦ Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro v _
      apply Finset.sum_congr
      · ext P₂; simp [hw1, eq_comm]
      · intro P₂ hP₂
        rw [Finset.mem_filter] at hP₂
        have hw2 : P₂.src = w := hP₂.2.1
        have hv2 : P₂.dst = v := hP₂.2.2
        simp only [TimePath.concat_dst, hu1, hw1, hw2, hv2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hpair_early_lower : ∀ (j : Fin (q ^ 2 - 1)),
      let u : Fin n := ⟨2 * (j.val + 1), by have := j.isLt; dsimp only [n]; omega⟩
      let v : Fin n := ⟨2 * (j.val + 1) + 1, by have := j.isLt; dsimp only [n]; omega⟩
      (c.T : ℝ) * (1 / 2 : ℝ) ≤
        ∑ w : Fin n,
          ∑ P₁ : TimePath n c.T with P₁.src = u ∧ P₁.dst = w,
            ∑ P₂ : TimePath n c.T with P₂.src = w ∧ P₂.dst = v,
              ((P₁.concat P₂).earliestVisit v : ℝ) *
                ((D u v / (n : ℝ)) *
                  (f_c P₁ / pairFlow f_c u w) *
                  (f_c P₂ / pairFlow f_c w v)) := by
    intro j
    let u : Fin n := ⟨2 * (j.val + 1), by have := j.isLt; dsimp only [n]; omega⟩
    let v : Fin n := ⟨2 * (j.val + 1) + 1, by have := j.isLt; dsimp only [n]; omega⟩
    have huM : u.val < c.M := by rw [hc_M]; have := j.isLt; dsimp only [u]; omega
    have hvM : v.val < c.M := by rw [hc_M]; have := j.isLt; dsimp only [v]; omega
    have hv_ge3 : 3 ≤ v.val := by dsimp only [v]; omega
    have hmod : u.val % c.b ≠ v.val % c.b := by
      rw [hc_b]
      have h1 : v.val = u.val + 1 := rfl
      rw [h1]
      intro h
      have hmod1 : (u.val + 1) % q = (u.val % q + 1) % q := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)]
      have hlt : u.val % q < q := Nat.mod_lt _ (by omega)
      by_cases htop : u.val % q + 1 < q
      · rw [hmod1, Nat.mod_eq_of_lt htop] at h; omega
      · have heq : u.val % q + 1 = q := by omega
        rw [hmod1, heq, Nat.mod_self] at h; omega
    have hDuv : D u v = 1 := by
      dsimp only [D, counterexampleDemand, u, v]
      have h1 : ¬ (2 * (j.val + 1) = 0 ∧ 2 * (j.val + 1) + 1 = 1) := by omega
      have h2 : (2 * (j.val + 1)) % 2 = 0 := by omega
      have h3 : 2 ≤ 2 * (j.val + 1) := by omega
      simp only [h1, h2, h3, and_self, ↓reduceIte]
    let goodW := Finset.univ.filter fun w : Fin n ↦ c.foldIdx w ≠ v.val
    have hgoodW_card : n - 1 ≤ goodW.card := by
      have hbad_sub : (Finset.univ.filter fun w : Fin n ↦ c.foldIdx w = v.val) ⊆
          ({v} : Finset (Fin n)) := by
        intro w hw
        have hfw : c.foldIdx w = v.val := (Finset.mem_filter.mp hw).2
        simp only [Finset.mem_singleton]
        by_cases hwM : w.val < c.M
        · apply Fin.ext; rw [c.foldIdx_of_lt hwM] at hfw; exact hfw
        · exfalso
          rw [c.foldIdx_of_ge (not_lt.mp hwM)] at hfw
          have hwlt : w.val < 2 * q ^ 2 + 2 := w.isLt
          rw [hc_M] at hfw hwM
          omega
      have hbad_le : (Finset.univ.filter fun w : Fin n ↦ c.foldIdx w = v.val).card ≤ 1 := by
        calc
          _ ≤ ({v} : Finset (Fin n)).card := Finset.card_le_card hbad_sub
          _ = 1 := Finset.card_singleton v
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun w : Fin n ↦ c.foldIdx w = v.val)
      have hcard_u : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
      have hgood_eq : goodW = Finset.univ.filter (fun w : Fin n ↦ ¬ c.foldIdx w = v.val) := rfl
      rw [hgood_eq]
      omega
    have hgood_term : ∀ w ∈ goodW,
        (c.T : ℝ) * (1 / (n : ℝ)) ≤
          ∑ P₁ : TimePath n c.T with P₁.src = u ∧ P₁.dst = w,
            ∑ P₂ : TimePath n c.T with P₂.src = w ∧ P₂.dst = v,
              ((P₁.concat P₂).earliestVisit v : ℝ) *
                ((D u v / (n : ℝ)) *
                  (f_c P₁ / pairFlow f_c u w) *
                  (f_c P₂ / pairFlow f_c w v)) := by
      intro w hw
      have hfw : c.foldIdx w ≠ v.val := (Finset.mem_filter.mp hw).2
      have hstep :
          (c.T : ℝ) * (1 / (n : ℝ)) =
          ∑ P₁ : TimePath n c.T with P₁.src = u ∧ P₁.dst = w,
            ∑ P₂ : TimePath n c.T with P₂.src = w ∧ P₂.dst = v,
              (c.T : ℝ) *
                ((D u v / (n : ℝ)) *
                  (f_c P₁ / pairFlow f_c u w) *
                  (f_c P₂ / pairFlow f_c w v)) := by
        rw [hDuv]
        have hfac : ∀ P₁ : TimePath n c.T,
            ∑ P₂ : TimePath n c.T with P₂.src = w ∧ P₂.dst = v,
              (c.T : ℝ) *
                ((1 / (n : ℝ)) *
                  (f_c P₁ / pairFlow f_c u w) *
                  (f_c P₂ / pairFlow f_c w v)) =
            (c.T : ℝ) * (1 / (n : ℝ)) *
              (f_c P₁ / pairFlow f_c u w) *
              ∑ P₂ : TimePath n c.T with P₂.src = w ∧ P₂.dst = v,
                (f_c P₂ / pairFlow f_c w v) := by
          intro P₁
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro P₂ _; ring
        simp only [hfac, hnorm w v, mul_one, ← Finset.mul_sum, hnorm u w, mul_one]
      rw [hstep]
      apply Finset.sum_le_sum; intro P₁ hP₁
      apply Finset.sum_le_sum; intro P₂ _
      by_cases hp1 : 0 < f_c P₁
      · rcases c.routing_support hp1 with ⟨tup, rfl⟩
        rcases (Finset.mem_filter.mp hP₁).2 with ⟨hsrc, hdst⟩
        have htu : tup.1 = u := (c.mrPath_src _ _ _ _ _ _).symm.trans hsrc
        have htw : tup.2.1 = w := (c.mrPath_dst _ _ _ _ _ _).symm.trans hdst
        have hno : ∀ k : ℕ, 1 ≤ k → (hk : k ≤ (c.tuplePath tup).completionTime) →
            (c.tuplePath tup).nodeAt k hk ≠ v := by
          rw [c.tuplePath_eq_mrPath tup, htu, htw]
          intro k _ hk
          rw [TimePath.nodeAt_eq_nodes]
          exact c.mrPath_not_visit huM hvM hmod hfw tup.2.2.1 tup.2.2.2.1
            tup.2.2.2.2.1 tup.2.2.2.2.2 ⟨k, Nat.lt_succ_of_le hk⟩
        have hdst_ne : (c.tuplePath tup).dst ≠ v := by
          have hdst_c : (c.tuplePath tup).dst = w := hdst
          rw [hdst_c]; intro heq; subst heq
          apply hfw; exact c.foldIdx_of_lt hvM
        have hlt : c.T < ((c.tuplePath tup).concat P₂).earliestVisit v :=
          TimePath.concat_lt_earliestVisit (c.tuplePath tup) P₂ v hno hdst_ne
        have hle_r : (c.T : ℝ) ≤ (((c.tuplePath tup).concat P₂).earliestVisit v : ℝ) := by
          exact_mod_cast le_of_lt hlt
        have hw_nn : 0 ≤ (D u v / (n : ℝ)) *
            (f_c (c.tuplePath tup) / pairFlow f_c u w) *
            (f_c P₂ / pairFlow f_c w v) := by
          have h1 : 0 ≤ D u v := counterexampleDemand_nonneg q u v
          have h2 : 0 ≤ f_c (c.tuplePath tup) := hf_c_nn (c.tuplePath tup)
          have h3 : 0 ≤ f_c P₂ := hf_c_nn P₂
          have h4 := hpf_pos u w; have h5 := hpf_pos w v
          positivity
        exact mul_le_mul_of_nonneg_right hle_r hw_nn
      · have hzero : f_c P₁ = 0 := le_antisymm (not_lt.mp hp1) (hf_c_nn P₁)
        simp [hzero]
    calc
      (c.T : ℝ) * (1 / 2 : ℝ)
        ≤ (c.T : ℝ) * ((goodW.card : ℝ) / (n : ℝ)) := by
            have hn_r : (0 : ℝ) < (n : ℝ) := by dsimp only [n]; positivity
            have hfrac : (1 / 2 : ℝ) ≤ (goodW.card : ℝ) / (n : ℝ) := by
              rw [div_le_div_iff₀ (by norm_num) hn_r]
              have h1 : (n : ℝ) ≤ 2 * (goodW.card : ℝ) := by
                have hn_ge2 : 2 ≤ n := hn2
                have : n ≤ 2 * goodW.card := by omega
                exact_mod_cast this
              linarith
            exact mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
      _ = ∑ _w ∈ goodW, (c.T : ℝ) * (1 / (n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ w ∈ goodW,
            ∑ P₁ : TimePath n c.T with P₁.src = u ∧ P₁.dst = w,
              ∑ P₂ : TimePath n c.T with P₂.src = w ∧ P₂.dst = v,
                ((P₁.concat P₂).earliestVisit v : ℝ) *
                  ((D u v / (n : ℝ)) *
                    (f_c P₁ / pairFlow f_c u w) *
                    (f_c P₂ / pairFlow f_c w v)) :=
            Finset.sum_le_sum hgood_term
      _ ≤ _ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            intro w _ _
            apply Finset.sum_nonneg; intro P₁ hP₁
            apply Finset.sum_nonneg; intro P₂ hP₂
            rcases (Finset.mem_filter.mp hP₁).2 with ⟨hu1, hw1⟩
            rcases (Finset.mem_filter.mp hP₂).2 with ⟨hw2, hv2⟩
            have h := hterm_nn P₁ P₂
            simpa only [TimePath.concat_dst, hu1, hw1, hw2, hv2] using h
  have htot_early : (c.T : ℝ) * (1 / 2 : ℝ) * ((q ^ 2 - 1 : ℕ) : ℝ) ≤
      totalEarlyCompletionTime (vlbRouting D f_c) := by
    rw [hearly_sum]
    let ePair : Fin (q ^ 2 - 1) ↪ Fin n × Fin n :=
      { toFun := fun j ↦
          (⟨2 * (j.val + 1), by have := j.isLt; dsimp only [n]; omega⟩,
           ⟨2 * (j.val + 1) + 1, by have := j.isLt; dsimp only [n]; omega⟩)
        inj' := fun j₁ j₂ h ↦ Fin.ext (by
          have h1 : 2 * (j₁.val + 1) = 2 * (j₂.val + 1) :=
            congrArg (fun p : Fin n × Fin n ↦ p.1.val) h
          omega) }
    rw [← Finset.sum_product']
    calc
      (c.T : ℝ) * (1 / 2 : ℝ) * ((q ^ 2 - 1 : ℕ) : ℝ)
        = ∑ _j : Fin (q ^ 2 - 1), (c.T : ℝ) * (1 / 2 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ j : Fin (q ^ 2 - 1),
            ∑ w : Fin n,
              ∑ P₁ : TimePath n c.T with P₁.src = (ePair j).1 ∧ P₁.dst = w,
                ∑ P₂ : TimePath n c.T with P₂.src = w ∧ P₂.dst = (ePair j).2,
                  ((P₁.concat P₂).earliestVisit (ePair j).2 : ℝ) *
                    ((D (ePair j).1 (ePair j).2 / (n : ℝ)) *
                      (f_c P₁ / pairFlow f_c (ePair j).1 w) *
                      (f_c P₂ / pairFlow f_c w (ePair j).2)) :=
            Finset.sum_le_sum fun j _ ↦ hpair_early_lower j
      _ = ∑ p ∈ Finset.univ.map ePair,
            ∑ w : Fin n,
              ∑ P₁ : TimePath n c.T with P₁.src = p.1 ∧ P₁.dst = w,
                ∑ P₂ : TimePath n c.T with P₂.src = w ∧ P₂.dst = p.2,
                  ((P₁.concat P₂).earliestVisit p.2 : ℝ) *
                    ((D p.1 p.2 / (n : ℝ)) *
                      (f_c P₁ / pairFlow f_c p.1 w) *
                      (f_c P₂ / pairFlow f_c w p.2)) := by
            rw [Finset.sum_map]
      _ ≤ _ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            intro p _ _
            apply Finset.sum_nonneg; intro w _
            apply Finset.sum_nonneg; intro P₁ hP₁
            apply Finset.sum_nonneg; intro P₂ hP₂
            rcases (Finset.mem_filter.mp hP₁).2 with ⟨hu1, hw1⟩
            rcases (Finset.mem_filter.mp hP₂).2 with ⟨hw2, hv2⟩
            have h := hterm_nn P₁ P₂
            simpa only [TimePath.concat_dst, hu1, hw1, hw2, hv2] using h
  have hearly_ge : (q : ℝ) / 2 ≤
      avgEarlyCompletionTime D (indirectIntegralRouting n (maxRowColSum D) hn2 hBpos D) := by
    rw [hearly_eq, avgEarlyCompletionTime_eq_div, le_div_iff₀ htot_pos, htot_eq]
    have hq2_sub : ((q ^ 2 - 1 : ℕ) : ℝ) = ((q ^ 2 : ℕ) : ℝ) - 1 := by
      have : 1 ≤ q ^ 2 := by nlinarith
      rw [Nat.cast_sub this]; simp
    have hcT_r : 2 * (q : ℝ) ≤ (c.T : ℝ) := by exact_mod_cast hc_T_ge
    have hq_r : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
    have hq2_r : ((q ^ 2 : ℕ) : ℝ) = (q : ℝ) ^ 2 := by push_cast; rfl
    rw [hq2_sub, hq2_r] at htot_early
    rw [hq2_r]
    nlinarith
  have havg_ge : (q : ℝ) / 2 ≤
      avgCompletionTime D (indirectIntegralRouting n (maxRowColSum D) hn2 hBpos D) := by
    have hunif := uniformAlg_spec hn2 hBpos
    have hvlb := vlb_reduction (by omega : 0 < n) hBpos hunif.1 hunif.2.1
      (counterexampleDemand_nonneg q) le_rfl
    have h1 := (hvlb.2.2.2.2 htot_pos).1
    have hT_eq : uniformAlgMakespan n (maxRowColSum D) hn2 = c.T := by
      rw [hB_eq]; exact hEqT
    have hT_r :
        ((c.T + 1 : ℕ) : ℝ) = ((uniformAlgMakespan n (maxRowColSum D) hn2 + 1 : ℕ) : ℝ) := by
      rw [hT_eq]
    have hcT_r : 2 * (q : ℝ) ≤ (c.T : ℝ) := by exact_mod_cast hc_T_ge
    have hlow : (q : ℝ) / 2 ≤ ((uniformAlgMakespan n (maxRowColSum D) hn2 + 1 : ℕ) : ℝ) := by
      rw [← hT_r]; push_cast; linarith [hcT_r, hBpos_q]
    exact le_trans hlow h1
  have hs_lt_pow : s < 2 ^ s := Nat.lt_two_pow_self
  have hq_ge_s2 : (s : ℝ) * (s : ℝ) ≤ (q : ℝ) := by
    have hnat : s * s ≤ q := by
      have h1 : s * s ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul (le_of_lt hs_lt_pow) (le_of_lt hs_lt_pow)
      have h2 : 2 ^ s * 2 ^ s = q := by dsimp only [q]; rw [← pow_add]; congr 1; omega
      omega
    exact_mod_cast hnat
  have hlogn_le : Real.logb 2 (n : ℝ) ≤ 6 * (s : ℝ) := counterexample_log_bound hs4
  have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  have havg_opt_nn : 0 ≤ avgCompletionTime D (counterexampleOptRouting hq2) := by
    rw [avgCompletionTime_eq_div]
    apply div_nonneg (totalCompletionTime_nonneg hopt.1.nonneg) (le_of_lt htot_pos)
  have hC_le : C ≤ C' := le_max_left _ _
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have h4 : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4
    linarith
  have hupper : C * Real.logb 2 (n : ℝ) * avgCompletionTime D (counterexampleOptRouting hq2) ≤
      12 * C' * (s : ℝ) := by
    have h1 : C' * Real.logb 2 (n : ℝ) ≤ C' * (6 * (s : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogn_le (le_of_lt hC'_pos)
    have h2 : C' * Real.logb 2 (n : ℝ) * avgCompletionTime D (counterexampleOptRouting hq2) ≤
        C' * (6 * (s : ℝ)) * 2 :=
      mul_le_mul h1 (le_of_lt hopt.2.2.2) havg_opt_nn (by positivity)
    have h3 : C * Real.logb 2 (n : ℝ) * avgCompletionTime D (counterexampleOptRouting hq2) ≤
        C' * Real.logb 2 (n : ℝ) * avgCompletionTime D (counterexampleOptRouting hq2) := by
      gcongr
    linarith
  refine ⟨n, hn2, D, counterexampleDemand_nonneg q, counterexampleDemand_diag q, htot_pos,
    hBpos, q, counterexampleOptRouting hq2, hopt.1, hopt.2.1, hopt.2.2.1, ?_, ?_⟩
  · linarith [hupper, havg_ge, show 12 * C' * (s : ℝ) < (q : ℝ) / 2 by nlinarith]
  · linarith [hupper, hearly_ge, show 12 * C' * (s : ℝ) < (q : ℝ) / 2 by nlinarith]

/-! ### Concrete Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-degenerate 4-node asymmetric zero-diagonal demand matrix with distinct positive entries
`D 0 1 = 3`, `D 1 2 = 2`, `D 2 3 = 1` (and `0` elsewhere). -/
@[expose] public def witnessDemand4 : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j ↦
    if i = 0 ∧ j = 1 then 3
    else if i = 1 ∧ j = 2 then 2
    else if i = 2 ∧ j = 3 then 1
    else 0

private theorem witnessDemand4_nonneg (i j : Fin 4) : 0 ≤ witnessDemand4 i j := by
  dsimp only [witnessDemand4]; split_ifs <;> norm_num

private theorem witnessDemand4_diag (i : Fin 4) : witnessDemand4 i i = 0 := by
  fin_cases i <;> simp [witnessDemand4]

private theorem witnessDemand4_totalDemand : totalDemand witnessDemand4 = 6 := by
  simp only [totalDemand_eq_sum, Fin.sum_univ_four, witnessDemand4]
  norm_num

private theorem witnessDemand4_maxRowColSum : maxRowColSum witnessDemand4 = 3 := by
  have hge : (3 : ℝ) ≤ maxRowColSum witnessDemand4 := by
    have h0 := rowSum_le_maxRowColSum witnessDemand4 0
    have hr0 : rowSum witnessDemand4 0 = 3 := by
      simp only [rowSum_eq_sum, Fin.sum_univ_four, witnessDemand4]; norm_num
    linarith
  have hle : maxRowColSum witnessDemand4 ≤ 3 := by
    rw [maxRowColSum_le_iff (by omega)]
    constructor
    · intro i; fin_cases i <;>
        (simp only [rowSum_eq_sum, Fin.sum_univ_four, witnessDemand4]; norm_num)
    · intro j; fin_cases j <;>
        (simp only [colSum_eq_sum, Fin.sum_univ_four, witnessDemand4]; norm_num)
  exact le_antisymm hle hge

/-- Concrete non-vacuity witness for Theorem 1 (`thm_main1`) on a non-degenerate 4-node
asymmetric demand matrix (`totalDemand = 6`). -/
public theorem witness_thm_main1 :
    IsFeasibleRouting witnessDemand4 (greedyRouting witnessDemand4) ∧
    IsDirect (greedyRouting witnessDemand4) ∧
    0 < totalDemand witnessDemand4 := by
  have h := thm_main1 witnessDemand4 witnessDemand4_nonneg
  exact ⟨h.1, h.2.1, by rw [witnessDemand4_totalDemand]; norm_num⟩

/-- Concrete non-vacuity witness for Theorem 2 (`thm_main2`) on `n = 4, B = 3` and
`witnessDemand4`. -/
public theorem witness_thm_main2 :
    IsFeasibleRouting witnessDemand4
      (indirectIntegralRouting 4 3 (by omega) (by norm_num) witnessDemand4) ∧
    IsIntegral (indirectIntegralRouting 4 3 (by omega) (by norm_num) witnessDemand4) ∧
    avgCompletionTime witnessDemand4
      (indirectIntegralRouting 4 3 (by omega) (by norm_num) witnessDemand4) ≤
      52 * worstCaseBound 4 3 := by
  have h := thm_main2_upper (n := 4) (B := 3) (by omega) (by norm_num)
    witnessDemand4_nonneg (by rw [witnessDemand4_maxRowColSum])
  exact ⟨h.1, h.2.2.1, h.2.2.2.2.2 (by rw [witnessDemand4_totalDemand]; norm_num)⟩

/-- Concrete non-vacuity witness for the makespan Corollary (`corollary_makespan_approx`) on
`witnessDemand4` (`n = 4`, zero diagonal, `maxRowColSum = 3`). -/
public theorem witness_corollary_makespan_approx :
    (∃ i j : Fin 4, 0 < witnessDemand4 i j) ∧
      let hB : 0 < maxRowColSum witnessDemand4 := by
        rw [witnessDemand4_maxRowColSum]; norm_num
      IsFeasibleRouting witnessDemand4
        (indirectIntegralRouting 4 (maxRowColSum witnessDemand4) (by omega) hB witnessDemand4) ∧
      IsIntegral
        (indirectIntegralRouting 4 (maxRowColSum witnessDemand4) (by omega) hB witnessDemand4) := by
  have hpos : ∃ i j : Fin 4, 0 < witnessDemand4 i j := ⟨0, 1, by simp [witnessDemand4]⟩
  have h := corollary_makespan_approx (n := 4) (by omega)
    witnessDemand4_nonneg witnessDemand4_diag hpos
  exact ⟨hpos, h.1, h.2.2.1⟩

/-- Concrete non-vacuity witness for the counterexample family (`q = 4`, `n = 34`, `B = 4`,
`totalDemand = 20`, optimal direct integral `avgCompletionTime < 2 < 4 = maxRowColSum`). -/
public theorem witness_refutation_instance :
    maxRowColSum (counterexampleDemand 4) = 4 ∧
    totalDemand (counterexampleDemand 4) = 20 ∧
    IsFeasibleRouting (counterexampleDemand 4) (counterexampleOptRouting (q := 4) (by omega)) ∧
    IsDirect (counterexampleOptRouting (q := 4) (by omega)) ∧
    IsIntegral (counterexampleOptRouting (q := 4) (by omega)) ∧
    avgCompletionTime (counterexampleDemand 4)
      (counterexampleOptRouting (q := 4) (by omega)) < 2 := by
  have hopt := counterexampleOptRouting_spec (q := 4) (by omega)
  refine ⟨by simpa using counterexampleDemand_maxRowColSum (q := 4) (by omega),
    by rw [counterexampleDemand_totalDemand]; norm_num,
    hopt.1, hopt.2.1, hopt.2.2.1, hopt.2.2.2⟩

end

end Papers.arxiv_2511_12854
