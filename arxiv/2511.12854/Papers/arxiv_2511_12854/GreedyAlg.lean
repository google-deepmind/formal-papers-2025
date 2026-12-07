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

public import Papers.arxiv_2511_12854.DualFitting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Indirect Coflow Scheduling: Greedy Algorithm and Theorem 1

Constructive greedy maximal fractional matching algorithm and proof of Theorem 1 (`thm:main1`)
from Section 3 of Alexander Lindermayr, Kirk Pruhs, Andréa W. Richa, and Tegan Wilson,
*Indirect Coflow Scheduling* (`arXiv:2511.12854`, `main.tex` lines 395–399, 750–752, 946–958).

## Main definitions

- `directScheduleToRouting`: embeds any direct fractional matching schedule into a direct
  time-expanded routing (handling diagonal self-demands on length-1 virtual paths).
- `greedyMatchingStep`, `greedyDirectSchedule`, `greedyRouting`: constructive greedy maximal
  fractional matching algorithm.

## Main results

- `maximal_direct_schedule_sixteen_approx`: any maximal direct fractional matching schedule
  achieves a `16`-approximation for total completion time against all indirect fractional
  routings.
- `thm_main1`: Theorem 1 (`thm:main1`, `main.tex` lines 395–399), proving that `greedyRouting D`
  is direct, feasible, and `16`-approximate for both total and average completion time.
-/

public section

namespace Papers.arxiv_2511_12854

/-! ### Converting Direct Fractional Schedules to Time-Expanded Direct Routings -/

/-- Embed a direct matching schedule `M` for `offDiagDemand D` (plus diagonal virtual edges
for `D i i`) into a `TimePath n T → ℝ` routing (assuming `0 < T`). -/
@[expose] noncomputable def directScheduleToRouting {n T : ℕ} (hT : 0 < T)
    (D : Matrix (Fin n) (Fin n) ℝ) (M : Fin T → Matrix (Fin n) (Fin n) ℝ) :
    TimePath n T → ℝ :=
  fun P ↦
    (∑ i : Fin n, if P = TimePath.virtualOne hT i then D i i else 0) +
    ∑ s : Fin T, ∑ i : Fin n, ∑ j : Fin n,
      if i ≠ j ∧ P = TimePath.directHop s i j then M s i j else 0

/-- Expansion of `directScheduleToRouting` at a path `P`. -/
theorem directScheduleToRouting_eq_sum {n T : ℕ} (hT : 0 < T)
    (D : Matrix (Fin n) (Fin n) ℝ) (M : Fin T → Matrix (Fin n) (Fin n) ℝ) (P : TimePath n T) :
    directScheduleToRouting hT D M P =
      (∑ i : Fin n, if P = TimePath.virtualOne hT i then D i i else 0) +
      ∑ s : Fin T, ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ P = TimePath.directHop s i j then M s i j else 0 := rfl

/-- `directScheduleToRouting` is a direct routing. -/
theorem directScheduleToRouting_isDirect {n T : ℕ} (hT : 0 < T)
    (D : Matrix (Fin n) (Fin n) ℝ) (M : Fin T → Matrix (Fin n) (Fin n) ℝ) :
    IsDirect (directScheduleToRouting hT D M) := by
  intro P hP
  by_contra hgt
  have h0 : directScheduleToRouting hT D M P = 0 := by
    unfold directScheduleToRouting
    have h1 : ∑ i : Fin n, (if P = TimePath.virtualOne hT i then D i i else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have hne : P ≠ TimePath.virtualOne hT i := by
        intro heq; subst heq; simp at hgt
      simp only [hne, ↓reduceIte]
    have h2 : ∑ s : Fin T, ∑ i : Fin n, ∑ j : Fin n,
        (if i ≠ j ∧ P = TimePath.directHop s i j then M s i j else 0) = 0 := by
      apply Finset.sum_eq_zero; intro s _
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      have hnot : ¬ (i ≠ j ∧ P = TimePath.directHop s i j) := by
        rintro ⟨_, heq⟩; subst heq
        exact hgt (TimePath.directHop_physEdgeCount_le_one s i j)
      simp only [hnot, ↓reduceIte]
    linarith
  linarith

/-- `directScheduleToRouting` is feasible for `D` and has exact total completion time
`(∑ i, D i i) + directScheduleCost M`. -/
theorem directScheduleToRouting_spec {n T : ℕ} (hT : 0 < T)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : ∀ i j, 0 ≤ D i j)
    {M : Fin T → Matrix (Fin n) (Fin n) ℝ}
    (hM : IsDirectMatchingSchedule (offDiagDemand D) M) :
    IsFeasibleRouting D (directScheduleToRouting hT D M) ∧
    (∀ i j, pairFlow (directScheduleToRouting hT D M) i j = D i j) ∧
    totalCompletionTime (directScheduleToRouting hT D M) =
      (∑ i : Fin n, D i i) + directScheduleCost M := by
  have hnonneg : ∀ P, 0 ≤ directScheduleToRouting hT D M P := by
    intro P
    apply add_nonneg
    · apply Finset.sum_nonneg; intro i _
      split_ifs
      · exact hD i i
      · exact le_rfl
    · apply Finset.sum_nonneg; intro s _
      apply Finset.sum_nonneg; intro i _
      apply Finset.sum_nonneg; intro j _
      split_ifs
      · exact hM.nonneg s i j
      · exact le_rfl
  have hphys : ∀ s a b, physEdgeFlow (directScheduleToRouting hT D M) s a b =
      if a ≠ b then M s a b else 0 := by
    intro s a b
    simp only [physEdgeFlow_eq_sum, directScheduleToRouting, Finset.sum_add_distrib]
    have hv : ∑ P : TimePath n T with P.usesPhysEdge s a b,
        ∑ i : Fin n, (if P = TimePath.virtualOne hT i then D i i else 0) = 0 := by
      apply Finset.sum_eq_zero; intro P hP
      rw [Finset.mem_filter] at hP
      apply Finset.sum_eq_zero; intro i _
      have hne : P ≠ TimePath.virtualOne hT i := by
        intro heq; subst heq
        exact TimePath.virtualOne_not_usesPhysEdge hT i s a b hP.2
      simp only [hne, ↓reduceIte]
    rw [hv, zero_add]
    have hswap :
        ∑ P : TimePath n T with P.usesPhysEdge s a b,
          ∑ r : Fin T, ∑ i : Fin n, ∑ j : Fin n,
            (if i ≠ j ∧ P = TimePath.directHop r i j then M r i j else 0) =
        ∑ r : Fin T, ∑ i : Fin n, ∑ j : Fin n,
          ∑ P : TimePath n T with P.usesPhysEdge s a b,
            (if i ≠ j ∧ P = TimePath.directHop r i j then M r i j else 0) := by
      calc
        _ = ∑ r : Fin T, ∑ P : TimePath n T with P.usesPhysEdge s a b,
              ∑ i : Fin n, ∑ j : Fin n,
                (if i ≠ j ∧ P = TimePath.directHop r i j then M r i j else 0) :=
            Finset.sum_comm
        _ = ∑ r : Fin T, ∑ i : Fin n, ∑ P : TimePath n T with P.usesPhysEdge s a b,
              ∑ j : Fin n,
                (if i ≠ j ∧ P = TimePath.directHop r i j then M r i j else 0) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    have hinner : ∀ r i j,
        ∑ P : TimePath n T with P.usesPhysEdge s a b,
          (if i ≠ j ∧ P = TimePath.directHop r i j then M r i j else 0) =
        if a ≠ b ∧ r = s ∧ i = a ∧ j = b then M r i j else 0 := by
      intro r i j
      by_cases hcond : a ≠ b ∧ r = s ∧ i = a ∧ j = b
      · rcases hcond with ⟨hab, rfl, rfl, rfl⟩
        rw [Finset.sum_eq_single (TimePath.directHop r i j)]
        · simp [hab]
        · intro P _ hne; simp [hne]
        · intro hnot
          exfalso
          apply hnot
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (TimePath.directHop_usesPhysEdge_iff r r i j i j).mpr
            ⟨hab, rfl, rfl, rfl⟩⟩
      · simp only [hcond, ↓reduceIte]
        apply Finset.sum_eq_zero; intro P hP
        rw [Finset.mem_filter] at hP
        have hnot : ¬ (i ≠ j ∧ P = TimePath.directHop r i j) := by
          rintro ⟨hij, rfl⟩
          rw [TimePath.directHop_usesPhysEdge_iff] at hP
          rcases hP.2 with ⟨_, hrs, ha, hb⟩
          exact hcond ⟨ha ▸ hb ▸ hij, hrs.symm, ha.symm, hb.symm⟩
        simp only [hnot, ↓reduceIte]
    simp only [hinner]
    by_cases hab : a ≠ b
    · rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp [hab]
          · intro j _ hjb; simp [hjb]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro i _ hia
          apply Finset.sum_eq_zero; intro j _; simp [hia]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro r _ hrs
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _; simp [hrs]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp only [hab, ↓reduceIte]
      apply Finset.sum_eq_zero; intro r _
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _; simp
  have hpair : ∀ i j, pairFlow (directScheduleToRouting hT D M) i j = D i j := by
    intro i j
    simp only [pairFlow_eq_sum, directScheduleToRouting, Finset.sum_add_distrib]
    have hv : ∑ P : TimePath n T with P.src = i ∧ P.dst = j,
        ∑ k : Fin n, (if P = TimePath.virtualOne hT k then D k k else 0) =
        if i = j then D i i else 0 := by
      rw [Finset.sum_comm]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single (TimePath.virtualOne hT i)]
          · simp
          · intro P _ hne; simp [hne]
          · intro h
            exact False.elim (h (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, TimePath.virtualOne_src hT i, TimePath.virtualOne_dst hT i⟩))
        · intro k _ hki
          apply Finset.sum_eq_zero; intro P hP
          rw [Finset.mem_filter] at hP
          have hne : P ≠ TimePath.virtualOne hT k := by
            intro heq; subst heq
            exact hki ((TimePath.virtualOne_src hT k).symm.trans hP.2.1)
          simp only [hne, ↓reduceIte]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · simp only [hij, ↓reduceIte]
        apply Finset.sum_eq_zero; intro k _
        apply Finset.sum_eq_zero; intro P hP
        rw [Finset.mem_filter] at hP
        have hne : P ≠ TimePath.virtualOne hT k := by
          intro heq; subst heq
          have h1 : k = i := (TimePath.virtualOne_src hT k).symm.trans hP.2.1
          have h2 : k = j := (TimePath.virtualOne_dst hT k).symm.trans hP.2.2
          exact hij (h1.symm.trans h2)
        simp only [hne, ↓reduceIte]
    have hdir : ∑ P : TimePath n T with P.src = i ∧ P.dst = j,
        ∑ s : Fin T, ∑ a : Fin n, ∑ b : Fin n,
          (if a ≠ b ∧ P = TimePath.directHop s a b then M s a b else 0) =
        if i = j then 0 else D i j := by
      have hswap :
          ∑ P : TimePath n T with P.src = i ∧ P.dst = j,
            ∑ s : Fin T, ∑ a : Fin n, ∑ b : Fin n,
              (if a ≠ b ∧ P = TimePath.directHop s a b then M s a b else 0) =
          ∑ s : Fin T, ∑ a : Fin n, ∑ b : Fin n,
            ∑ P : TimePath n T with P.src = i ∧ P.dst = j,
              (if a ≠ b ∧ P = TimePath.directHop s a b then M s a b else 0) := by
        calc
          _ = ∑ s : Fin T, ∑ P : TimePath n T with P.src = i ∧ P.dst = j,
                ∑ a : Fin n, ∑ b : Fin n,
                  (if a ≠ b ∧ P = TimePath.directHop s a b then M s a b else 0) :=
              Finset.sum_comm
          _ = ∑ s : Fin T, ∑ a : Fin n, ∑ P : TimePath n T with P.src = i ∧ P.dst = j,
                ∑ b : Fin n,
                  (if a ≠ b ∧ P = TimePath.directHop s a b then M s a b else 0) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap]
      have hinner : ∀ s a b,
          ∑ P : TimePath n T with P.src = i ∧ P.dst = j,
            (if a ≠ b ∧ P = TimePath.directHop s a b then M s a b else 0) =
          if i ≠ j ∧ a = i ∧ b = j then M s a b else 0 := by
        intro s a b
        by_cases hcond : i ≠ j ∧ a = i ∧ b = j
        · rcases hcond with ⟨hij, rfl, rfl⟩
          rw [Finset.sum_eq_single (TimePath.directHop s a b)]
          · simp [hij]
          · intro P _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, TimePath.directHop_src s a b, TimePath.directHop_dst s a b⟩))
        · simp only [hcond, ↓reduceIte]
          apply Finset.sum_eq_zero; intro P hP
          rw [Finset.mem_filter] at hP
          have hnot : ¬ (a ≠ b ∧ P = TimePath.directHop s a b) := by
            rintro ⟨hab, rfl⟩
            simp only [TimePath.directHop_src, TimePath.directHop_dst] at hP
            exact hcond ⟨hP.2.1 ▸ hP.2.2 ▸ hab, hP.2.1, hP.2.2⟩
          simp only [hnot, ↓reduceIte]
      simp only [hinner]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        apply Finset.sum_eq_zero; intro s _
        apply Finset.sum_eq_zero; intro a _
        apply Finset.sum_eq_zero; intro b _; simp
      · simp only [hij, ↓reduceIte]
        trans ∑ s : Fin T, M s i j
        · apply Finset.sum_congr rfl; intro s _
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp [hij]
            · intro b _ hbj; simp [hbj]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · intro a _ hai
            apply Finset.sum_eq_zero; intro b _; simp [hai]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · rw [hM.covers i j, offDiagDemand_apply]
          simp only [hij, ↓reduceIte]
    rw [hv, hdir]
    split_ifs with hij
    · subst hij; ring
    · ring
  have hcost : totalCompletionTime (directScheduleToRouting hT D M) =
      (∑ i : Fin n, D i i) + directScheduleCost M := by
    simp only [totalCompletionTime_eq_sum, directScheduleToRouting, mul_add,
      Finset.sum_add_distrib]
    have hv : ∑ P : TimePath n T, (P.completionTime : ℝ) *
        ∑ i : Fin n, (if P = TimePath.virtualOne hT i then D i i else 0) =
        ∑ i : Fin n, D i i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single (TimePath.virtualOne hT i)]
      · simp
      · intro P _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hdir : ∑ P : TimePath n T, (P.completionTime : ℝ) *
        ∑ s : Fin T, ∑ i : Fin n, ∑ j : Fin n,
          (if i ≠ j ∧ P = TimePath.directHop s i j then M s i j else 0) =
        directScheduleCost M := by
      simp only [Finset.mul_sum, directScheduleCost_eq_sum]
      have hswap :
          ∑ P : TimePath n T, ∑ s : Fin T, ∑ i : Fin n, ∑ j : Fin n,
            (P.completionTime : ℝ) *
              (if i ≠ j ∧ P = TimePath.directHop s i j then M s i j else 0) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin T, ∑ P : TimePath n T,
            (P.completionTime : ℝ) *
              (if i ≠ j ∧ P = TimePath.directHop s i j then M s i j else 0) := by
        calc
          _ = ∑ s : Fin T, ∑ P : TimePath n T, ∑ i : Fin n, ∑ j : Fin n,
                (P.completionTime : ℝ) *
                  (if i ≠ j ∧ P = TimePath.directHop s i j then M s i j else 0) := Finset.sum_comm
          _ = ∑ s : Fin T, ∑ i : Fin n, ∑ P : TimePath n T, ∑ j : Fin n,
                (P.completionTime : ℝ) *
                  (if i ≠ j ∧ P = TimePath.directHop s i j then M s i j else 0) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ s : Fin T, ∑ i : Fin n, ∑ j : Fin n, ∑ P : TimePath n T,
                (P.completionTime : ℝ) *
                  (if i ≠ j ∧ P = TimePath.directHop s i j then M s i j else 0) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i : Fin n, ∑ s : Fin T, ∑ j : Fin n, ∑ P : TimePath n T,
                (P.completionTime : ℝ) *
                  (if i ≠ j ∧ P = TimePath.directHop s i j then M s i j else 0) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro s _
      by_cases hij : i = j
      · subst hij
        have hM0 : M s i i = 0 := by
          have hsum0 : ∑ q : Fin T, M q i i = 0 := by
            rw [hM.covers i i, offDiagDemand_apply]
            simp
          have hle : M s i i ≤ ∑ q : Fin T, M q i i :=
            Finset.single_le_sum (fun q _ ↦ hM.nonneg q i i) (Finset.mem_univ s)
          linarith [hM.nonneg s i i]
        simp [hM0]
      · rw [Finset.sum_eq_single (TimePath.directHop s i j)]
        · simp [hij]
        · intro P _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hv, hdir]
  refine ⟨⟨hnonneg, ?_, ?_, fun i j ↦ le_of_eq (hpair i j).symm⟩, hpair, hcost⟩
  · intro s a
    rw [outPhysFlow_eq_sum]
    calc
      ∑ b : Fin n, physEdgeFlow (directScheduleToRouting hT D M) s a b
        = ∑ b : Fin n, if a ≠ b then M s a b else 0 :=
          Finset.sum_congr rfl fun b _ ↦ hphys s a b
      _ ≤ ∑ b : Fin n, M s a b := Finset.sum_le_sum fun b _ ↦ by
          split_ifs
          · exact le_rfl
          · exact hM.nonneg s a b
      _ ≤ 1 := hM.row_cap s a
  · intro s b
    rw [inPhysFlow_eq_sum]
    calc
      ∑ a : Fin n, physEdgeFlow (directScheduleToRouting hT D M) s a b
        = ∑ a : Fin n, if a ≠ b then M s a b else 0 :=
          Finset.sum_congr rfl fun a _ ↦ hphys s a b
      _ ≤ ∑ a : Fin n, M s a b := Finset.sum_le_sum fun a _ ↦ by
          split_ifs
          · exact le_rfl
          · exact hM.nonneg s a b
      _ ≤ 1 := hM.col_cap s b

/-- Core 16-approximation theorem for any maximal direct fractional matching schedule:
given any maximal direct schedule `M` covering `offDiagDemand D` (`0 < T_alg`),
`directScheduleToRouting hT D M` has total completion time at most `16 * totalCompletionTime f`
for every feasible indirect fractional routing `f` of `D`. -/
theorem maximal_direct_schedule_sixteen_approx {n T_alg T_opt : ℕ} (hT_alg : 0 < T_alg)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : ∀ i j, 0 ≤ D i j)
    {M : Fin T_alg → Matrix (Fin n) (Fin n) ℝ}
    (hM : IsDirectMatchingSchedule (offDiagDemand D) M) (hmax : IsMaximalDirectSchedule M)
    {f : TimePath n T_opt → ℝ} (hf : IsFeasibleRouting D f) :
    totalCompletionTime (directScheduleToRouting hT_alg D M) ≤
      16 * totalCompletionTime f := by
  let T' := max (4 * T_opt) T_alg
  have hT'_opt : 4 * T_opt ≤ T' := le_max_left _ _
  have hT'_alg : T_alg ≤ T' := le_max_right _ _
  rcases sender_bound_le_four_mul_opt hT'_opt hf with ⟨xS, hxS_feas, hxS_obj⟩
  rcases receiver_bound_le_four_mul_opt hT'_opt hf with ⟨xR, hxR_feas, hxR_obj⟩
  have hdS := dual_feasible_sender (T' := T') hM
  have hdR := dual_feasible_receiver (T' := T') hM
  have hwS := weak_duality_sender hxS_feas hdS
  have hwR := weak_duality_receiver hxR_feas hdR
  have hdual := dual_obj_sum_ge_half_shifted hT'_alg hM hmax
  have hcost_alg := (directScheduleToRouting_spec hT_alg hD hM).2.2
  have hcost_zero := directScheduleCost_eq_zero_add_totalDemand hM
  have hdiag_opt : ∑ i : Fin n, D i i ≤
      ∑ P : TimePath n T_opt with P.src = P.dst, (P.completionTime : ℝ) * f P := by
    calc
      ∑ i : Fin n, D i i
        ≤ ∑ i : Fin n, pairFlow f i i := Finset.sum_le_sum fun i _ ↦ hf.demand_sat i i
      _ = ∑ P : TimePath n T_opt with P.src = P.dst, f P := by
          simp only [pairFlow_eq_sum]
          rw [← Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter fun P : TimePath n T_opt ↦ P.src = P.dst)
            (t := (Finset.univ : Finset (Fin n)))
            (g := TimePath.src) (fun _ _ ↦ Finset.mem_univ _)]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr _ fun _ _ ↦ rfl
          ext P
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hi, hj⟩; exact ⟨hi.trans hj.symm, hi⟩
          · rintro ⟨heq, hi⟩; exact ⟨hi, heq.symm.trans hi⟩
      _ ≤ ∑ P : TimePath n T_opt with P.src = P.dst, (P.completionTime : ℝ) * f P := by
          apply Finset.sum_le_sum; intro P _
          have h1 : (1 : ℝ) ≤ (P.completionTime : ℝ) := by
            exact_mod_cast P.one_le_completionTime
          nlinarith [hf.nonneg P]
  have hsplit_opt : totalCompletionTime f =
      (∑ P : TimePath n T_opt with P.src = P.dst, (P.completionTime : ℝ) * f P) +
      (∑ P : TimePath n T_opt with P.src ≠ P.dst, (P.completionTime : ℝ) * f P) := by
    rw [totalCompletionTime_eq_sum]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun P : TimePath n T_opt ↦ P.src = P.dst) _).symm
  have hDoff_nn : 0 ≤ totalDemand (offDiagDemand D) := by
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    rw [offDiagDemand_apply]
    split_ifs
    · exact le_rfl
    · exact hD i j
  have hdiag_nn : 0 ≤ ∑ i : Fin n, D i i := Finset.sum_nonneg fun i _ ↦ hD i i
  linarith

/-! ### Constructive Greedy Maximal Fractional Matching Algorithm (`thm:main1`) -/

/-- One greedy augmentation step on pair `(i, j)` for residual demand `R` and current
partial fractional matching `M`. -/
noncomputable def greedyAddPair {n : ℕ} (R M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  let δ := max 0 (min (R i j - M i j) (min (1 - rowSum M i) (1 - colSum M j)))
  Matrix.of fun a b ↦ if a = i ∧ b = j then M a b + δ else M a b

private theorem greedyAddPair_spec {n : ℕ} {R M : Matrix (Fin n) (Fin n) ℝ} (i j : Fin n)
    (h0 : ∀ a b, 0 ≤ M a b) (hle : ∀ a b, M a b ≤ R a b)
    (hrow : ∀ a, rowSum M a ≤ 1) (hcol : ∀ b, colSum M b ≤ 1) :
    let M' := greedyAddPair R M i j
    (∀ a b, M a b ≤ M' a b) ∧
    (∀ a b, 0 ≤ M' a b) ∧
    (∀ a b, M' a b ≤ R a b) ∧
    (∀ a, rowSum M' a ≤ 1) ∧
    (∀ b, colSum M' b ≤ 1) ∧
    (M' i j = R i j ∨ rowSum M' i = 1 ∨ colSum M' j = 1) := by
  intro M'
  set δ := max 0 (min (R i j - M i j) (min (1 - rowSum M i) (1 - colSum M j))) with hδ_def
  have hδ_nn : 0 ≤ δ := le_max_left _ _
  have hδ_eq : δ = min (R i j - M i j) (min (1 - rowSum M i) (1 - colSum M j)) := by
    apply max_eq_right
    exact le_min (sub_nonneg.mpr (hle i j))
      (le_min (sub_nonneg.mpr (hrow i)) (sub_nonneg.mpr (hcol j)))
  have hδ_le_R : δ ≤ R i j - M i j := hδ_eq ▸ min_le_left _ _
  have hδ_le_row : δ ≤ 1 - rowSum M i := hδ_eq ▸ le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_col : δ ≤ 1 - colSum M j := hδ_eq ▸ le_trans (min_le_right _ _) (min_le_right _ _)
  have hM'_apply : ∀ a b, M' a b = if a = i ∧ b = j then M a b + δ else M a b := fun a b ↦ rfl
  have hM'_row : ∀ a, rowSum M' a = if a = i then rowSum M i + δ else rowSum M a := by
    intro a
    rw [rowSum_eq_sum]
    simp only [hM'_apply]
    by_cases hai : a = i
    · subst hai
      simp only [true_and, ↓reduceIte]
      have hadd : ∑ b : Fin n, (if b = j then M a b + δ else M a b) =
          (∑ b : Fin n, M a b) + ∑ b : Fin n, (if b = j then δ else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _
        split_ifs <;> ring
      rw [hadd]
      simp [rowSum_eq_sum]
    · simp [hai, rowSum_eq_sum]
  have hM'_col : ∀ b, colSum M' b = if b = j then colSum M j + δ else colSum M b := by
    intro b
    rw [colSum_eq_sum]
    simp only [hM'_apply]
    by_cases hbj : b = j
    · subst hbj
      simp only [and_true, ↓reduceIte]
      have hadd : ∑ a : Fin n, (if a = i then M a b + δ else M a b) =
          (∑ a : Fin n, M a b) + ∑ a : Fin n, (if a = i then δ else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro a _
        split_ifs <;> ring
      rw [hadd]
      simp [colSum_eq_sum]
    · simp [hbj, colSum_eq_sum]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b; rw [hM'_apply]; split_ifs <;> linarith
  · intro a b; rw [hM'_apply]; split_ifs <;> linarith [h0 a b]
  · intro a b
    rw [hM'_apply]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; linarith
    · exact hle a b
  · intro a; rw [hM'_row a]; split_ifs <;> linarith [hrow a]
  · intro b; rw [hM'_col b]; split_ifs <;> linarith [hcol b]
  · have hM'_ij : M' i j = M i j + δ := by simp [hM'_apply]
    have hM'_ri : rowSum M' i = rowSum M i + δ := by simp [hM'_row i]
    have hM'_cj : colSum M' j = colSum M j + δ := by simp [hM'_col j]
    rcases min_choice (R i j - M i j) (min (1 - rowSum M i) (1 - colSum M j)) with h1 | h1
    · left; linarith
    · rcases min_choice (1 - rowSum M i) (1 - colSum M j) with h2 | h2
      · right; left; linarith
      · right; right; linarith

/-- Helper recursion sweeping over the first `k` pairs `(r / n, r % n)` to build a maximal
fractional matching of `R`. -/
private noncomputable def greedyStepAux {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 0
  | k + 1 =>
    let M := greedyStepAux R k
    if hk : k < n * n then
      have hn : 0 < n := by
        by_contra h0
        have : n = 0 := by omega
        subst this; omega
      greedyAddPair R M ⟨k / n, Nat.div_lt_of_lt_mul hk⟩ ⟨k % n, Nat.mod_lt k hn⟩
    else M

/-- One round of the greedy maximal fractional matching algorithm on residual demand `R`. -/
noncomputable def greedyMatchingStep {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  greedyStepAux R (n * n)

/-- Correctness and maximality of `greedyMatchingStep`. -/
theorem greedyMatchingStep_spec {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : ∀ i j, 0 ≤ R i j) :
    let M := greedyMatchingStep R
    (∀ i j, 0 ≤ M i j) ∧
    (∀ i j, M i j ≤ R i j) ∧
    (∀ i, rowSum M i ≤ 1) ∧
    (∀ j, colSum M j ≤ 1) ∧
    (∀ i j, M i j = R i j ∨ rowSum M i = 1 ∨ colSum M j = 1) := by
  have hinv : ∀ k, k ≤ n * n →
      let M := greedyStepAux R k
      (∀ i j, 0 ≤ M i j) ∧
      (∀ i j, M i j ≤ R i j) ∧
      (∀ i, rowSum M i ≤ 1) ∧
      (∀ j, colSum M j ≤ 1) ∧
      (∀ i j, i.val * n + j.val < k → M i j = R i j ∨ rowSum M i = 1 ∨ colSum M j = 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ _ ↦ le_rfl, hR,
        fun _ ↦ by simp [greedyStepAux, rowSum_eq_sum],
        fun _ ↦ by simp [greedyStepAux, colSum_eq_sum],
        fun _ _ h ↦ by omega⟩
    | succ k ih =>
      intro hk_le
      have hk : k < n * n := by omega
      rcases ih (le_of_lt hk) with ⟨h0, hle, hrow, hcol, hsat⟩
      have hn : 0 < n := by
        by_contra h0n
        have : n = 0 := by omega
        subst this; omega
      set i₀ : Fin n := ⟨k / n, Nat.div_lt_of_lt_mul hk⟩
      set j₀ : Fin n := ⟨k % n, Nat.mod_lt k hn⟩
      have hstep := greedyAddPair_spec i₀ j₀ h0 hle hrow hcol
      have heq : greedyStepAux R (k + 1) = greedyAddPair R (greedyStepAux R k) i₀ j₀ := by
        simp [greedyStepAux, hk, i₀, j₀]
      rw [heq]
      refine ⟨hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1, ?_⟩
      intro i j hij
      by_cases hlt : i.val * n + j.val < k
      · rcases hsat i j hlt with h1 | h1 | h1
        · left
          exact le_antisymm (hstep.2.2.1 i j) (h1 ▸ hstep.1 i j)
        · right; left
          have hmono : rowSum (greedyStepAux R k) i ≤
              rowSum (greedyAddPair R (greedyStepAux R k) i₀ j₀) i :=
            Finset.sum_le_sum fun j' _ ↦ hstep.1 i j'
          exact le_antisymm (hstep.2.2.2.1 i) (h1 ▸ hmono)
        · right; right
          have hmono : colSum (greedyStepAux R k) j ≤
              colSum (greedyAddPair R (greedyStepAux R k) i₀ j₀) j :=
            Finset.sum_le_sum fun i' _ ↦ hstep.1 i' j
          exact le_antisymm (hstep.2.2.2.2.1 j) (h1 ▸ hmono)
      · have heqk : i.val * n + j.val = k := by omega
        have hi : i = i₀ := by
          apply Fin.ext
          dsimp [i₀]
          have hltj : j.val < n := j.isLt
          have hdiv : (i.val * n + j.val) / n = i.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn,
              Nat.div_eq_of_lt hltj, Nat.zero_add]
          exact (heqk ▸ hdiv).symm
        have hj : j = j₀ := by
          apply Fin.ext
          dsimp [j₀]
          have hltj : j.val < n := j.isLt
          have hmod : (i.val * n + j.val) % n = j.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltj]
          exact (heqk ▸ hmod).symm
        rw [hi, hj]
        exact hstep.2.2.2.2.2
  rcases hinv (n * n) le_rfl with ⟨h0, hle, hrow, hcol, hsat⟩
  refine ⟨h0, hle, hrow, hcol, fun i j ↦ hsat i j ?_⟩
  have hi := i.isLt
  have hj := j.isLt
  nlinarith

/-- Residual demand matrix after `t` greedy maximal fractional matching rounds. -/
noncomputable def greedyResidual {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => D
  | t + 1 => greedyResidual D t - greedyMatchingStep (greedyResidual D t)

/-- Makespan bound `T_greedy(D) = ⌈2 * maxRowColSum D⌉ + 1` sufficient for the greedy maximal
fractional matching algorithm to finish all demands. -/
noncomputable def greedyHorizon {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  Nat.ceil (2 * maxRowColSum D) + 1

/-- `greedyHorizon D` is always strictly positive. -/
theorem greedyHorizon_pos {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : 0 < greedyHorizon D :=
  Nat.succ_pos _

/-- The direct fractional matching schedule produced by the greedy algorithm on `D`. -/
noncomputable def greedyDirectSchedule {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Fin (greedyHorizon D) → Matrix (Fin n) (Fin n) ℝ :=
  fun s ↦ greedyMatchingStep (greedyResidual D s.val)

/-- The greedy direct matching schedule is valid, covers `D`, and is maximal. -/
theorem greedyDirectSchedule_spec {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : ∀ i j, 0 ≤ D i j) :
    IsDirectMatchingSchedule D (greedyDirectSchedule D) ∧
    IsMaximalDirectSchedule (greedyDirectSchedule D) := by
  have hres_nn : ∀ t i j, 0 ≤ greedyResidual D t i j := by
    intro t
    induction t with
    | zero => exact hD
    | succ t ih =>
      intro i j
      have hspec := greedyMatchingStep_spec ih
      simp only [greedyResidual, Matrix.sub_apply]
      linarith [hspec.2.1 i j]
  have htele : ∀ t i j,
      (∑ s ∈ Finset.range t, greedyMatchingStep (greedyResidual D s) i j) +
        greedyResidual D t i j = D i j := by
    intro t
    induction t with
    | zero => intro i j; simp [greedyResidual]
    | succ t ih =>
      intro i j
      rw [Finset.sum_range_succ]
      have hsub : greedyResidual D (t + 1) i j =
          greedyResidual D t i j - greedyMatchingStep (greedyResidual D t) i j := rfl
      linarith [ih i j]
  have hres_anti : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → ∀ i j,
      greedyResidual D t₂ i j ≤ greedyResidual D t₁ i j := by
    intro t₁ t₂ hle i j
    have h1 := htele t₁ i j
    have h2 := htele t₂ i j
    have hsum_le : ∑ s ∈ Finset.range t₁, greedyMatchingStep (greedyResidual D s) i j ≤
        ∑ s ∈ Finset.range t₂, greedyMatchingStep (greedyResidual D s) i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
        fun s _ _ ↦ (greedyMatchingStep_spec (hres_nn s)).1 i j
    linarith
  have hzero_end : ∀ i j, greedyResidual D (greedyHorizon D) i j = 0 := by
    intro i j
    by_contra hne
    have hpos : 0 < greedyResidual D (greedyHorizon D) i j :=
      lt_of_le_of_ne (hres_nn _ i j) (Ne.symm hne)
    have hsat_each : ∀ s ∈ Finset.range (greedyHorizon D),
        1 ≤ rowSum (greedyMatchingStep (greedyResidual D s)) i +
          colSum (greedyMatchingStep (greedyResidual D s)) j := by
      intro s hs
      rw [Finset.mem_range] at hs
      have hspec := greedyMatchingStep_spec (hres_nn s)
      have hpos_next : 0 < greedyResidual D (s + 1) i j :=
        lt_of_lt_of_le hpos (hres_anti hs i j)
      have hlt_R : greedyMatchingStep (greedyResidual D s) i j < greedyResidual D s i j := by
        have hsub : greedyResidual D (s + 1) i j =
            greedyResidual D s i j - greedyMatchingStep (greedyResidual D s) i j := rfl
        linarith
      rcases hspec.2.2.2.2 i j with heq | hrow | hcol
      · linarith
      · have hcol_nn : 0 ≤ colSum (greedyMatchingStep (greedyResidual D s)) j :=
          Finset.sum_nonneg fun i' _ ↦ hspec.1 i' j
        linarith
      · have hrow_nn : 0 ≤ rowSum (greedyMatchingStep (greedyResidual D s)) i :=
          Finset.sum_nonneg fun j' _ ↦ hspec.1 i j'
        linarith
    have hsum_ge : (greedyHorizon D : ℝ) ≤
        ∑ s ∈ Finset.range (greedyHorizon D),
          (rowSum (greedyMatchingStep (greedyResidual D s)) i +
            colSum (greedyMatchingStep (greedyResidual D s)) j) := by
      calc
        (greedyHorizon D : ℝ) = ∑ _s ∈ Finset.range (greedyHorizon D), (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum hsat_each
    have hsum_le :
        ∑ s ∈ Finset.range (greedyHorizon D),
          (rowSum (greedyMatchingStep (greedyResidual D s)) i +
            colSum (greedyMatchingStep (greedyResidual D s)) j) ≤
        rowSum D i + colSum D j := by
      rw [Finset.sum_add_distrib]
      have hr : ∑ s ∈ Finset.range (greedyHorizon D),
          rowSum (greedyMatchingStep (greedyResidual D s)) i ≤ rowSum D i := by
        simp only [rowSum_eq_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum; intro j' _
        linarith [htele (greedyHorizon D) i j', hres_nn (greedyHorizon D) i j']
      have hc : ∑ s ∈ Finset.range (greedyHorizon D),
          colSum (greedyMatchingStep (greedyResidual D s)) j ≤ colSum D j := by
        simp only [colSum_eq_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum; intro i' _
        linarith [htele (greedyHorizon D) i' j, hres_nn (greedyHorizon D) i' j]
      linarith
    have hceil : 2 * maxRowColSum D ≤ (Nat.ceil (2 * maxRowColSum D) : ℝ) :=
      Nat.le_ceil _
    have hB : rowSum D i + colSum D j ≤ 2 * maxRowColSum D := by
      linarith [rowSum_le_maxRowColSum D i, colSum_le_maxRowColSum D j]
    have hH : (greedyHorizon D : ℝ) = (Nat.ceil (2 * maxRowColSum D) : ℝ) + 1 := by
      simp [greedyHorizon]
    linarith
  have hcov : ∀ i j, ∑ s : Fin (greedyHorizon D), greedyDirectSchedule D s i j = D i j := by
    intro i j
    have h1 := htele (greedyHorizon D) i j
    rw [hzero_end i j, add_zero] at h1
    rw [← h1]
    exact Fin.sum_univ_eq_sum_range (fun s ↦ greedyMatchingStep (greedyResidual D s) i j) _
  have hsched : IsDirectMatchingSchedule D (greedyDirectSchedule D) :=
    ⟨fun s i j ↦ (greedyMatchingStep_spec (hres_nn s.val)).1 i j,
     fun s i ↦ (greedyMatchingStep_spec (hres_nn s.val)).2.2.1 i,
     fun s j ↦ (greedyMatchingStep_spec (hres_nn s.val)).2.2.2.1 j,
     hcov⟩
  refine ⟨hsched, ?_⟩
  intro s i j hrem
  have hrem_eq : resDemand (greedyDirectSchedule D) (s.val + 1) i j =
      greedyResidual D (s.val + 1) i j := by
    have htot := hcov i j
    have hpart :
        ∑ q : Fin (greedyHorizon D), greedyDirectSchedule D q i j =
        (∑ q : Fin (greedyHorizon D) with q.val < s.val + 1, greedyDirectSchedule D q i j) +
        resDemand (greedyDirectSchedule D) (s.val + 1) i j := by
      have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun q : Fin (greedyHorizon D) ↦ q.val < s.val + 1)
        (fun q ↦ greedyDirectSchedule D q i j)).symm
      rw [h1, resDemand_eq_sum]
      congr 1
      apply Finset.sum_congr _ fun _ _ ↦ rfl
      ext q; simp
    have hpref :
        ∑ q : Fin (greedyHorizon D) with q.val < s.val + 1, greedyDirectSchedule D q i j =
        ∑ k ∈ Finset.range (s.val + 1), greedyMatchingStep (greedyResidual D k) i j := by
      symm
      refine Finset.sum_bij (fun k hk ↦
          (⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) s.isLt⟩ : Fin (greedyHorizon D)))
        ?_ ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩
      · intro k₁ _ k₂ _ heq
        exact congrArg Fin.val heq
      · intro q hq
        have hqlt : q.val < s.val + 1 := (Finset.mem_filter.mp hq).2
        exact ⟨q.val, Finset.mem_range.mpr hqlt, Fin.ext rfl⟩
      · intro _ _; rfl
    linarith [htele (s.val + 1) i j]
  rw [hrem_eq] at hrem
  have hspec := greedyMatchingStep_spec (hres_nn s.val)
  have hlt_R : greedyMatchingStep (greedyResidual D s.val) i j < greedyResidual D s.val i j := by
    have hsub : greedyResidual D (s.val + 1) i j =
        greedyResidual D s.val i j - greedyMatchingStep (greedyResidual D s.val) i j := rfl
    linarith
  rcases hspec.2.2.2.2 i j with heq | hrow | hcol
  · linarith
  · exact Or.inl hrow
  · exact Or.inr hcol

/-- The explicit constructive routing output by Algorithm `ALG` of Theorem 1 on demand matrix `D`:
routes diagonal self-demands on length-1 virtual paths and off-diagonal demands via
`greedyDirectSchedule (offDiagDemand D)`. -/
noncomputable def greedyRouting {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    TimePath n (greedyHorizon (offDiagDemand D)) → ℝ :=
  directScheduleToRouting (greedyHorizon_pos (offDiagDemand D)) D
    (greedyDirectSchedule (offDiagDemand D))

/-- Theorem 1 (`thm:main1`, `main.tex` lines 395–399):
for every nonnegative demand matrix `D`, the greedy maximal fractional matching algorithm
outputs a feasible direct fractional routing `greedyRouting D` whose total completion time
(and, when `0 < totalDemand D`, average completion time) is at most `16` times that of any
feasible indirect (or direct) fractional routing `f`. -/
theorem thm_main1 {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hD : ∀ i j, 0 ≤ D i j) :
    IsFeasibleRouting D (greedyRouting D) ∧
    IsDirect (greedyRouting D) ∧
    (∀ (T_opt : ℕ) (f_opt : TimePath n T_opt → ℝ),
      IsFeasibleRouting D f_opt →
      totalCompletionTime (greedyRouting D) ≤ 16 * totalCompletionTime f_opt ∧
      (0 < totalDemand D →
        avgCompletionTime D (greedyRouting D) ≤ 16 * avgCompletionTime D f_opt)) := by
  have hDoff : ∀ i j, 0 ≤ offDiagDemand D i j := by
    intro i j
    rw [offDiagDemand_apply]
    split_ifs
    · exact le_rfl
    · exact hD i j
  rcases greedyDirectSchedule_spec hDoff with ⟨hsched, hmax⟩
  have hspec := directScheduleToRouting_spec (greedyHorizon_pos (offDiagDemand D)) hD hsched
  refine ⟨hspec.1, directScheduleToRouting_isDirect _ _ _, ?_⟩
  intro T_opt f_opt hf_opt
  have htot := maximal_direct_schedule_sixteen_approx
    (greedyHorizon_pos (offDiagDemand D)) hD hsched hmax hf_opt
  refine ⟨htot, fun hDpos ↦ ?_⟩
  rw [avgCompletionTime_eq_div, avgCompletionTime_eq_div, mul_div_assoc']
  exact div_le_div_of_nonneg_right htot (le_of_lt hDpos)

end Papers.arxiv_2511_12854
