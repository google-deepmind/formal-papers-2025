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

public import Papers.arxiv_2509_07387.StateTransition

import Mathlib.Tactic.Linarith

/-!
# Stochastic Dynamic Program and Equivalence with Multi-Stage Program (`arXiv:2509.07387`)

Formalization of the finite-scenario Bellman dynamic program and its exact equivalence with the
multi-stage stochastic optimization formulation from Section 3.3 of Wei Liu,
Tianchun Li, Mengshi Lu, and Pengyi Shi, *Dynamic Redeployment of Nurses Across Hospitals: A
Sample Robust Optimization Approach* (`arXiv:2509.07387`,
`Nurse_transshipment_problem_2.tex`):

1. **Backward Bellman recursion (`dpRec`)**: conditional expected cost-to-go `v_t(a, z_t)` over
   scenario support `(w, ξ)` on `Ω`, with terminal condition `dpRec_terminal` (`v_{T+1} = 0`).
2. **Boundedness below**: uniform absolute bounds on state variables, daily deployment costs, and
   the single-step Bellman minimization set (`dpRec_step_bddBelow`).
3. **Bellman lower bound**: proving
   `plannedCost spec a + dpRec spec a w ξ 0 0 0 ≤ stochasticObj spec w ξ a π` for all feasible
   non-anticipative policies `π` (`plannedCost_add_dpRec_zero_le_stochasticObj`). Exact
   optimal-value equality (`sInf`) via `ε`-optimal policies follows in `StochasticEquiv.lean`.

## Main declarations

- `Papers.arxiv_2509_07387.dpRec`, `Papers.arxiv_2509_07387.dpRec_terminal`.
- `Papers.arxiv_2509_07387.dpRec_zero_le_sum_deployCost`,
  `Papers.arxiv_2509_07387.plannedCost_add_dpRec_zero_le_stochasticObj`.

## Source correspondence

- `Nurse_transshipment_problem_2.tex`, Section 3.3–3.4
  (L757–788, Eq. (16) L946–956): `dpRec`, `dpRec_terminal`,
  `plannedCost_add_dpRec_zero_le_stochasticObj`.

## Formalization Notes

- Minor notation note: L759 writes `v_{T+1}(a_{[T]}, z_T) = 0` for the terminal condition instead
  of `z_{T+1}`; in the recursion `dpRec_terminal`, the terminal state at `t = T` evaluates to `0`.

Zero `sorry`s, standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2509_07387

section DynamicProgram

variable {L T : ℕ}

/-- Backward dynamic-programming Bellman value `dpRec spec a w ξ t bHist ξHist` for a finite
scenario tree `(w, ξ)` over `Ω`, given planned schedule `a`, day index `t : ℕ`, prior deployment
prefix `bHist`, and realized demand prefix `ξHist`. -/
@[expose] noncomputable def dpRec {Ω : Type*} [Fintype Ω] (spec : NetworkSpec L T)
    (a : TransferSchedule L T) (w : Ω → ℝ) (ξ : Ω → DemandMatrix L T) :
    (t : ℕ) → TransferSchedule L T → DemandMatrix L T → ℝ
  | t, bHist, ξHist =>
    if ht : t < T then
      let tFin : Fin T := ⟨t, ht⟩
      let S : Finset Ω :=
        Finset.univ.filter fun ω ↦ ∀ s : Fin T, s < tFin → ξ ω s = ξHist s
      ∑ ω ∈ S,
        (w ω / ∑ ω' ∈ S, w ω') *
          sInf ((fun bToday : Fin L → Fin L → ℝ ↦
            let bNext : TransferSchedule L T := fun s ↦ if s = tFin then bToday else bHist s
            let ξNext : DemandMatrix L T := fun s ↦ if s = tFin then ξ ω tFin else ξHist s
            dailyDeployCost spec a bNext ξNext tFin +
              dpRec spec a w ξ (t + 1) bNext ξNext) ''
            {bToday : Fin L → Fin L → ℝ |
              (∀ i j, 0 ≤ bToday i j) ∧ (∀ i, bToday i i = 0) ∧
                ∀ i, ∑ j : Fin L, bToday i j ≤ spec.capacity i -
                  ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
                    secondmentState spec bHist t i j k})
    else 0
termination_by t _ _ => T - t

/-- Terminal Bellman value at `t = T` vanishes identically: `v_{T+1} = 0`. -/
@[simp]
lemma dpRec_terminal {Ω : Type*} [Fintype Ω] (spec : NetworkSpec L T)
    (a : TransferSchedule L T) (w : Ω → ℝ) (ξ : Ω → DemandMatrix L T)
    (bHist : TransferSchedule L T) (ξHist : DemandMatrix L T) :
    dpRec spec a w ξ T bHist ξHist = 0 := by
  rw [dpRec.eq_1 (spec := spec)]
  simp

/-- Single-step feasible day-`t` deployment decision set given prior deployment history `bHist`. -/
@[expose] def dpStepFeasibleSet (spec : NetworkSpec L T) (bHist : TransferSchedule L T)
    (t : ℕ) : Set (Fin L → Fin L → ℝ) :=
  {bToday : Fin L → Fin L → ℝ |
    (∀ i j, 0 ≤ bToday i j) ∧ (∀ i, bToday i i = 0) ∧
      ∀ i, ∑ j : Fin L, bToday i j ≤ spec.capacity i -
        ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
          secondmentState spec bHist t i j k}

/-- Definitional unfolding lemma for `dpStepFeasibleSet`. -/
lemma dpStepFeasibleSet_def (spec : NetworkSpec L T) (bHist : TransferSchedule L T) (t : ℕ) :
    dpStepFeasibleSet spec bHist t =
      {bToday : Fin L → Fin L → ℝ |
        (∀ i j, 0 ≤ bToday i j) ∧ (∀ i, bToday i i = 0) ∧
          ∀ i, ∑ j : Fin L, bToday i j ≤ spec.capacity i -
            ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
              secondmentState spec bHist t i j k} := rfl

@[grind =]
lemma mem_dpStepFeasibleSet_iff {spec : NetworkSpec L T} {bHist : TransferSchedule L T}
    {t : ℕ} {bToday : Fin L → Fin L → ℝ} :
    bToday ∈ dpStepFeasibleSet spec bHist t ↔
      (∀ i j, 0 ≤ bToday i j) ∧ (∀ i, bToday i i = 0) ∧
        ∀ i, ∑ j : Fin L, bToday i j ≤ spec.capacity i -
          ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
            secondmentState spec bHist t i j k := Iff.rfl

/-- One-step Bellman recursion unfolding lemma for `dpRec` when `t < T`. -/
lemma dpRec_step_eq {Ω : Type*} [Fintype Ω] (spec : NetworkSpec L T)
    (a : TransferSchedule L T) (w : Ω → ℝ) (ξ : Ω → DemandMatrix L T)
    {t : ℕ} (ht : t < T) (bHist : TransferSchedule L T) (ξHist : DemandMatrix L T) :
    dpRec spec a w ξ t bHist ξHist =
      let tFin : Fin T := ⟨t, ht⟩
      let S : Finset Ω :=
        Finset.univ.filter fun ω ↦ ∀ s : Fin T, s < tFin → ξ ω s = ξHist s
      ∑ ω ∈ S,
        (w ω / ∑ ω' ∈ S, w ω') *
          sInf ((fun bToday : Fin L → Fin L → ℝ ↦
            let bNext : TransferSchedule L T := fun s ↦ if s = tFin then bToday else bHist s
            let ξNext : DemandMatrix L T := fun s ↦ if s = tFin then ξ ω tFin else ξHist s
            dailyDeployCost spec a bNext ξNext tFin +
              dpRec spec a w ξ (t + 1) bNext ξNext) ''
            dpStepFeasibleSet spec bHist t) := by
  rw [dpRec, dite_eq_left_of_eq_true (eq_true ht)]
  rfl

/-- Daily deployment cost on day `t` depends only on the deployment prefix `s ≤ t` and day-`t`
demand `ξ t`. -/
lemma dailyDeployCost_eq_of_prefix {spec : NetworkSpec L T}
    (a : TransferSchedule L T) {t : Fin T} {b₁ b₂ : TransferSchedule L T}
    (hb : ∀ s : Fin T, s ≤ t → b₁ s = b₂ s) {ξ₁ ξ₂ : DemandMatrix L T}
    (hξ : ξ₁ t = ξ₂ t) :
    dailyDeployCost spec a b₁ ξ₁ t = dailyDeployCost spec a b₂ ξ₂ t := by
  rw [dailyDeployCost_def, dailyDeployCost_def]
  have hbt : b₁ t = b₂ t := hb t le_rfl
  congr 1
  · congr 1 with i
    congr 1 with j
    rw [hbt]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    rw [staffingImbalance_def, staffingImbalance_def, hξ]
    have hOut : activeOut spec b₁ t i = activeOut spec b₂ t i := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hb k (activeWindow_le hk)]
    have hIn : activeIn spec b₁ t i = activeIn spec b₂ t i := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hb k (activeWindow_le hk)]
    rw [hOut, hIn]

private lemma abs_secondmentState_le {spec : NetworkSpec L T} {bHist : TransferSchedule L T}
    {t : ℕ} {M : ℝ} (hM : 0 ≤ M) (hb : ∀ s : Fin T, s.1 < t → ∀ i j, |bHist s i j| ≤ M)
    (i j : Fin L) (k : ℕ) :
    |secondmentState spec bHist t i j k| ≤ (T : ℝ) * M := by
  rw [secondmentState_def]
  calc |∑ k₀ : Fin T,
        if k₀.1 < t ∧ k₀.1 + effectiveStay spec i j k₀ = t + k then bHist k₀ i j else 0|
      ≤ ∑ k₀ : Fin T,
          |if k₀.1 < t ∧ k₀.1 + effectiveStay spec i j k₀ = t + k then bHist k₀ i j else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k₀ : Fin T, M := by
        refine Finset.sum_le_sum fun k₀ _ ↦ ?_
        split_ifs with h
        · exact hb k₀ h.1 i j
        · simp [hM]
    _ = (T : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]

private def dailyCostAbsCap (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (t : Fin T) (M_b M_ξ : ℝ) : ℝ :=
  (∑ i : Fin L, ∑ j : Fin L,
    (|emergencyUnitCost spec t i j| * (M_b + |a t i j|) +
      |cancelAdjUnitCost spec t i j| * (|a t i j| + M_b))) +
  ∑ i : Fin L, |spec.shortageCost t i| *
    (M_ξ + (|spec.capacity i| + (L : ℝ) * (T : ℝ) * M_b + (L : ℝ) * (T : ℝ) * M_b))

private lemma dailyCostAbsCap_nonneg (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (t : Fin T) {M_b M_ξ : ℝ} (hMb : 0 ≤ M_b) (hMξ : 0 ≤ M_ξ) :
    0 ≤ dailyCostAbsCap spec a t M_b M_ξ := by
  rw [dailyCostAbsCap]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    (Finset.sum_nonneg fun i _ ↦ ?_)
  · exact add_nonneg (mul_nonneg (abs_nonneg _) (add_nonneg hMb (abs_nonneg _)))
      (mul_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) hMb))
  · exact mul_nonneg (abs_nonneg _) (by positivity)

private lemma abs_activeFlow_le {M : ℝ} (hM : 0 ≤ M)
    (w : Fin L → Finset (Fin T)) (f : Fin T → Fin L → ℝ)
    (hf : ∀ j, ∀ k ∈ w j, |f k j| ≤ M) :
    |∑ j : Fin L, ∑ k ∈ w j, f k j| ≤ (L : ℝ) * (T : ℝ) * M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : Fin L, |∑ k ∈ w j, f k j|
      ≤ ∑ j : Fin L, ∑ k ∈ w j, |f k j| :=
        Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin L, (T : ℝ) * M := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc ∑ k ∈ w j, |f k j|
            ≤ ∑ _k ∈ w j, M := Finset.sum_le_sum fun k hk ↦ hf j k hk
          _ = ((w j).card : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (T : ℝ) * M := by
              have hc : (w j).card ≤ T := by
                simpa [Fintype.card_fin] using Finset.card_le_univ (w j)
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hM
    _ = (L : ℝ) * (T : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma abs_dailyDeployCost_le (spec : NetworkSpec L T) (a : TransferSchedule L T)
    {t : Fin T} {b : TransferSchedule L T} {ξ : DemandMatrix L T} {M_b M_ξ : ℝ}
    (hMb : 0 ≤ M_b) (hMξ : 0 ≤ M_ξ)
    (hb : ∀ s : Fin T, s ≤ t → ∀ i j, |b s i j| ≤ M_b)
    (hξ : ∀ i, |ξ t i| ≤ M_ξ) :
    |dailyDeployCost spec a b ξ t| ≤ dailyCostAbsCap spec a t M_b M_ξ := by
  rw [dailyDeployCost_def, dailyCostAbsCap]
  have h1 : |∑ i : Fin L, ∑ j : Fin L,
      (emergencyUnitCost spec t i j * max (b t i j - a t i j) 0 +
        cancelAdjUnitCost spec t i j * max (a t i j - b t i j) 0)| ≤
      ∑ i : Fin L, ∑ j : Fin L,
        (|emergencyUnitCost spec t i j| * (M_b + |a t i j|) +
          |cancelAdjUnitCost spec t i j| * (|a t i j| + M_b)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hbt : |b t i j| ≤ M_b := hb t le_rfl i j
    have hmax1 : |max (b t i j - a t i j) 0| ≤ M_b + |a t i j| := by
      rw [abs_le]
      have hba : b t i j - a t i j ≤ M_b + |a t i j| := by
        linarith [le_abs_self (b t i j), neg_le_abs (a t i j)]
      exact ⟨by linarith [le_max_right (b t i j - a t i j) 0, abs_nonneg (a t i j)],
        max_le hba (by linarith [abs_nonneg (a t i j)])⟩
    have hmax2 : |max (a t i j - b t i j) 0| ≤ |a t i j| + M_b := by
      rw [abs_le]
      have hab : a t i j - b t i j ≤ |a t i j| + M_b := by
        linarith [le_abs_self (a t i j), neg_le_abs (b t i j)]
      exact ⟨by linarith [le_max_right (a t i j - b t i j) 0, abs_nonneg (a t i j)],
        max_le hab (by linarith [abs_nonneg (a t i j)])⟩
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hmax1 (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hmax2 (abs_nonneg _)
  have h2 : |∑ i : Fin L, spec.shortageCost t i * max (staffingImbalance spec b ξ t i) 0| ≤
      ∑ i : Fin L, |spec.shortageCost t i| *
        (M_ξ + (|spec.capacity i| +
          (L : ℝ) * (T : ℝ) * M_b + (L : ℝ) * (T : ℝ) * M_b)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hOut : |activeOut spec b t i| ≤ (L : ℝ) * (T : ℝ) * M_b := by
      rw [activeOut_def]
      exact abs_activeFlow_le hMb (fun j ↦ activeWindow (spec.minStay i j) t)
        (fun k j ↦ b k i j) (fun j k hk ↦ hb k (activeWindow_le hk) i j)
    have hIn : |activeIn spec b t i| ≤ (L : ℝ) * (T : ℝ) * M_b := by
      rw [activeIn_def]
      exact abs_activeFlow_le hMb (fun j ↦ activeWindow (spec.minStay j i) t)
        (fun k j ↦ b k j i) (fun j k hk ↦ hb k (activeWindow_le hk) j i)
    have himb : |staffingImbalance spec b ξ t i| ≤
        M_ξ + (|spec.capacity i| + (L : ℝ) * (T : ℝ) * M_b + (L : ℝ) * (T : ℝ) * M_b) := by
      rw [staffingImbalance_def]
      have hsub1 := abs_sub (ξ t i) (spec.capacity i - activeOut spec b t i + activeIn spec b t i)
      have hsub2 : |spec.capacity i - activeOut spec b t i + activeIn spec b t i| ≤
          |spec.capacity i| + |activeOut spec b t i| + |activeIn spec b t i| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      linarith [hξ i]
    rw [abs_le]
    have hnonneg : 0 ≤ M_ξ + (|spec.capacity i| +
        (L : ℝ) * (T : ℝ) * M_b + (L : ℝ) * (T : ℝ) * M_b) := by positivity
    exact ⟨by linarith [le_max_right (staffingImbalance spec b ξ t i) 0],
      max_le (le_trans (le_abs_self _) himb) hnonneg⟩
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma abs_today_le_of_cap {spec : NetworkSpec L T} {bHist : TransferSchedule L T}
    {t : ℕ} {M_b M_b' : ℝ} (hMb : 0 ≤ M_b)
    (hbHist : ∀ s : Fin T, s.1 < t → ∀ i j, |bHist s i j| ≤ M_b)
    (hMb'_cap : ∑ i : Fin L, (|spec.capacity i| +
        (L : ℝ) * (maxMinStay spec : ℝ) * ((T : ℝ) * M_b)) ≤ M_b')
    {bToday : Fin L → Fin L → ℝ} (hbToday : bToday ∈ dpStepFeasibleSet spec bHist t)
    (i j : Fin L) :
    |bToday i j| ≤ M_b' := by
  have h0 : 0 ≤ bToday i j := hbToday.1 i j
  have hle : bToday i j ≤ ∑ j' : Fin L, bToday i j' :=
    Finset.single_le_sum (fun j' _ ↦ hbToday.1 i j') (Finset.mem_univ j)
  have hcap := hbToday.2.2 i
  have hst : |∑ j' : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
      secondmentState spec bHist t i j' k| ≤
      (L : ℝ) * (maxMinStay spec : ℝ) * ((T : ℝ) * M_b) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j' : Fin L, |∑ k ∈ Finset.Ico 1 (maxMinStay spec),
            secondmentState spec bHist t i j' k|
        ≤ ∑ j' : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
            |secondmentState spec bHist t i j' k| :=
          Finset.sum_le_sum fun j' _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j' : Fin L, ∑ _k ∈ Finset.Ico 1 (maxMinStay spec), (T : ℝ) * M_b :=
          Finset.sum_le_sum fun j' _ ↦ Finset.sum_le_sum fun k _ ↦
            abs_secondmentState_le hMb hbHist i j' k
      _ ≤ (L : ℝ) * (maxMinStay spec : ℝ) * ((T : ℝ) * M_b) := by
          have hcard : (Finset.Ico 1 (maxMinStay spec)).card ≤ maxMinStay spec := by
            rw [Nat.card_Ico]; omega
          calc ∑ _j' : Fin L, ∑ _k ∈ Finset.Ico 1 (maxMinStay spec), (T : ℝ) * M_b
              = (L : ℝ) * (((Finset.Ico 1 (maxMinStay spec)).card : ℝ) * ((T : ℝ) * M_b)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (L : ℝ) * (maxMinStay spec : ℝ) * ((T : ℝ) * M_b) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
                    (mul_nonneg (Nat.cast_nonneg _) hMb))
                  (Nat.cast_nonneg _)
  have hsum_i : |spec.capacity i| + (L : ℝ) * (maxMinStay spec : ℝ) * ((T : ℝ) * M_b) ≤
      ∑ i' : Fin L, (|spec.capacity i'| +
        (L : ℝ) * (maxMinStay spec : ℝ) * ((T : ℝ) * M_b)) :=
    Finset.single_le_sum
      (f := fun i' : Fin L ↦
        |spec.capacity i'| + (L : ℝ) * (maxMinStay spec : ℝ) * ((T : ℝ) * M_b))
      (fun i' _ ↦ by positivity) (Finset.mem_univ i)
  have hsub : spec.capacity i -
      ∑ j' : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
        secondmentState spec bHist t i j' k ≤
      |spec.capacity i| + |∑ j' : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
        secondmentState spec bHist t i j' k| := by
    rw [sub_eq_add_neg]
    exact add_le_add (le_abs_self _) (neg_le_abs _)
  rw [abs_of_nonneg h0]
  exact le_trans hle (le_trans hcap (le_trans hsub
    (le_trans (add_le_add le_rfl hst) (le_trans hsum_i hMb'_cap))))

private def nextMbBound (spec : NetworkSpec L T) (M_b : ℝ) : ℝ :=
  max M_b (∑ i : Fin L, (|spec.capacity i| + (L : ℝ) * (maxMinStay spec : ℝ) * ((T : ℝ) * M_b)))

private lemma dpRec_step_term_abs_le {Ω : Type*} [Fintype Ω] (spec : NetworkSpec L T)
    (a : TransferSchedule L T) (w : Ω → ℝ) (ξ : Ω → DemandMatrix L T) (ξNow : Fin L → ℝ)
    {t : ℕ} (ht : t < T) {M_b M_ξ M_ξ' C_next : ℝ}
    (hMb : 0 ≤ M_b) (hMξ' : 0 ≤ M_ξ') (hMξ_le : M_ξ ≤ M_ξ')
    (hω_le : ∀ i, |ξNow i| ≤ M_ξ')
    {bHist : TransferSchedule L T} {ξHist : DemandMatrix L T}
    (hbHist : ∀ s : Fin T, s.1 < t → ∀ i j, |bHist s i j| ≤ M_b)
    (hξHist : ∀ s : Fin T, s.1 < t → ∀ i, |ξHist s i| ≤ M_ξ)
    (hCnext : ∀ (bNext : TransferSchedule L T) (ξNext : DemandMatrix L T),
      (∀ s : Fin T, s.1 < t + 1 → ∀ i j, |bNext s i j| ≤ nextMbBound spec M_b) →
      (∀ s : Fin T, s.1 < t + 1 → ∀ i, |ξNext s i| ≤ M_ξ') →
      |dpRec spec a w ξ (t + 1) bNext ξNext| ≤ C_next)
    {bToday : Fin L → Fin L → ℝ} (hbToday : bToday ∈ dpStepFeasibleSet spec bHist t) :
    |dailyDeployCost spec a (fun s ↦ if s = ⟨t, ht⟩ then bToday else bHist s)
        (fun s ↦ if s = ⟨t, ht⟩ then ξNow else ξHist s) ⟨t, ht⟩ +
      dpRec spec a w ξ (t + 1) (fun s ↦ if s = ⟨t, ht⟩ then bToday else bHist s)
        (fun s ↦ if s = ⟨t, ht⟩ then ξNow else ξHist s)| ≤
      dailyCostAbsCap spec a ⟨t, ht⟩ (nextMbBound spec M_b) M_ξ' + C_next := by
  let tFin : Fin T := ⟨t, ht⟩
  let M_b' := nextMbBound spec M_b
  have hMb' : 0 ≤ M_b' := le_trans hMb (le_max_left _ _)
  let bNext : TransferSchedule L T := fun s ↦ if s = tFin then bToday else bHist s
  let ξNext : DemandMatrix L T := fun s ↦ if s = tFin then ξNow else ξHist s
  have hbNext : ∀ s : Fin T, s.1 < t + 1 → ∀ i j, |bNext s i j| ≤ M_b' := by
    intro s hs i j
    dsimp [bNext]
    split_ifs with hst
    · exact abs_today_le_of_cap hMb hbHist (le_max_right _ _) hbToday i j
    · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
      exact (hbHist s (by omega) i j).trans (le_max_left _ _)
  have hξNext : ∀ s : Fin T, s.1 < t + 1 → ∀ i, |ξNext s i| ≤ M_ξ' := by
    intro s hs i
    dsimp [ξNext]
    split_ifs with hst
    · exact hω_le i
    · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
      exact (hξHist s (by omega) i).trans hMξ_le
  have hd := abs_dailyDeployCost_le spec a hMb' hMξ'
    (fun s hs i j ↦ hbNext s (by have : s.1 ≤ t := hs; omega) i j)
    (fun i ↦ hξNext tFin (by dsimp [tFin]; omega) i)
  have hc := hCnext bNext ξNext hbNext hξNext
  exact (abs_add_le _ _).trans (add_le_add hd hc)

private lemma dpRec_abs_bound {Ω : Type*} [Fintype Ω] (spec : NetworkSpec L T)
    (a : TransferSchedule L T) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (ξ : Ω → DemandMatrix L T) :
    ∀ (n : ℕ) (t : ℕ), t + n = T → ∀ (M_b M_ξ : ℝ), 0 ≤ M_b → 0 ≤ M_ξ →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (bHist : TransferSchedule L T) (ξHist : DemandMatrix L T),
          (∀ s : Fin T, s.1 < t → ∀ i j, |bHist s i j| ≤ M_b) →
          (∀ s : Fin T, s.1 < t → ∀ i, |ξHist s i| ≤ M_ξ) →
          |dpRec spec a w ξ t bHist ξHist| ≤ C := by
  intro n
  induction n with
  | zero =>
    intro t ht M_b M_ξ _ _
    subst ht
    refine ⟨0, le_rfl, fun bHist ξHist _ _ ↦ ?_⟩
    simp [dpRec_terminal]
  | succ n ih =>
    intro t ht M_b M_ξ hMb hMξ
    have ht_lt : t < T := by omega
    let tFin : Fin T := ⟨t, ht_lt⟩
    let M_b' : ℝ := nextMbBound spec M_b
    have hMb' : 0 ≤ M_b' := le_trans hMb (le_max_left _ _)
    let M_ξ' : ℝ := max M_ξ (∑ ω : Ω, ∑ s : Fin T, ∑ i : Fin L, |ξ ω s i|)
    have hMξ' : 0 ≤ M_ξ' := le_trans hMξ (le_max_left _ _)
    obtain ⟨C_next, hCnext0, hCnext⟩ := ih (t + 1) (by omega) M_b' M_ξ' hMb' hMξ'
    let D : ℝ := dailyCostAbsCap spec a tFin M_b' M_ξ'
    have hD0 : 0 ≤ D := dailyCostAbsCap_nonneg spec a tFin hMb' hMξ'
    refine ⟨D + C_next, add_nonneg hD0 hCnext0, fun bHist ξHist hbHist hξHist ↦ ?_⟩
    rw [dpRec_step_eq spec a w ξ ht_lt bHist ξHist]
    dsimp only
    let S : Finset Ω := Finset.univ.filter fun ω ↦ ∀ s : Fin T, s < tFin → ξ ω s = ξHist s
    have h_elem (ω : Ω) (bToday : Fin L → Fin L → ℝ)
        (hbToday : bToday ∈ dpStepFeasibleSet spec bHist t) :
        |dailyDeployCost spec a (fun s ↦ if s = tFin then bToday else bHist s)
            (fun s ↦ if s = tFin then ξ ω tFin else ξHist s) tFin +
          dpRec spec a w ξ (t + 1) (fun s ↦ if s = tFin then bToday else bHist s)
            (fun s ↦ if s = tFin then ξ ω tFin else ξHist s)| ≤ D + C_next := by
      have hω_le (i : Fin L) : |ξ ω tFin i| ≤ M_ξ' := by
        refine le_trans ?_ (le_max_right _ _)
        have h1 : |ξ ω tFin i| ≤ ∑ i' : Fin L, |ξ ω tFin i'| :=
          Finset.single_le_sum (f := fun i' : Fin L ↦ |ξ ω tFin i'|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        have h2 : ∑ i' : Fin L, |ξ ω tFin i'| ≤ ∑ s' : Fin T, ∑ i' : Fin L, |ξ ω s' i'| :=
          Finset.single_le_sum (f := fun s' : Fin T ↦ ∑ i' : Fin L, |ξ ω s' i'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ tFin)
        have h3 : ∑ s' : Fin T, ∑ i' : Fin L, |ξ ω s' i'| ≤
            ∑ ω' : Ω, ∑ s' : Fin T, ∑ i' : Fin L, |ξ ω' s' i'| :=
          Finset.single_le_sum (f := fun ω' : Ω ↦ ∑ s' : Fin T, ∑ i' : Fin L, |ξ ω' s' i'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ ω)
        exact le_trans h1 (le_trans h2 h3)
      exact dpRec_step_term_abs_le spec a w ξ (ξ ω tFin) ht_lt hMb hMξ' (le_max_left _ _) hω_le
        hbHist hξHist hCnext hbToday
    have hsInf_le (ω : Ω) :
        |sInf ((fun bToday : Fin L → Fin L → ℝ ↦
          dailyDeployCost spec a (fun s ↦ if s = tFin then bToday else bHist s)
            (fun s ↦ if s = tFin then ξ ω tFin else ξHist s) tFin +
          dpRec spec a w ξ (t + 1) (fun s ↦ if s = tFin then bToday else bHist s)
            (fun s ↦ if s = tFin then ξ ω tFin else ξHist s)) ''
          dpStepFeasibleSet spec bHist t)| ≤ D + C_next := by
      let img := (fun bToday : Fin L → Fin L → ℝ ↦
          dailyDeployCost spec a (fun s ↦ if s = tFin then bToday else bHist s)
            (fun s ↦ if s = tFin then ξ ω tFin else ξHist s) tFin +
          dpRec spec a w ξ (t + 1) (fun s ↦ if s = tFin then bToday else bHist s)
            (fun s ↦ if s = tFin then ξ ω tFin else ξHist s)) ''
          dpStepFeasibleSet spec bHist t
      change |sInf img| ≤ D + C_next
      by_cases hne : img.Nonempty
      · have hlb : -(D + C_next) ≤ sInf img := by
          refine le_csInf hne ?_
          rintro _ ⟨bToday, hbToday, rfl⟩
          exact (abs_le.mp (h_elem ω bToday hbToday)).1
        have hub : sInf img ≤ D + C_next := by
          obtain ⟨y, hy⟩ := hne
          have hbdd : BddBelow img := ⟨-(D + C_next), by
            rintro _ ⟨bToday, hbToday, rfl⟩
            exact (abs_le.mp (h_elem ω bToday hbToday)).1⟩
          rcases hy with ⟨bToday, hbToday, rfl⟩
          exact le_trans (csInf_le hbdd ⟨bToday, hbToday, rfl⟩)
            (abs_le.mp (h_elem ω bToday hbToday)).2
        exact abs_le.mpr ⟨hlb, hub⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty, abs_zero]
        exact add_nonneg hD0 hCnext0
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ ω ∈ S, |(w ω / ∑ ω' ∈ S, w ω') *
          sInf ((fun bToday : Fin L → Fin L → ℝ ↦
            dailyDeployCost spec a (fun s ↦ if s = tFin then bToday else bHist s)
              (fun s ↦ if s = tFin then ξ ω tFin else ξHist s) tFin +
            dpRec spec a w ξ (t + 1) (fun s ↦ if s = tFin then bToday else bHist s)
              (fun s ↦ if s = tFin then ξ ω tFin else ξHist s)) ''
            dpStepFeasibleSet spec bHist t)|
        ≤ ∑ ω ∈ S, (w ω / ∑ ω' ∈ S, w ω') * (D + C_next) := by
          refine Finset.sum_le_sum fun ω _ ↦ ?_
          have hdiv0 : 0 ≤ w ω / ∑ ω' ∈ S, w ω' :=
            div_nonneg (hw ω) (Finset.sum_nonneg fun ω' _ ↦ hw ω')
          rw [abs_mul, abs_of_nonneg hdiv0]
          exact mul_le_mul_of_nonneg_left (hsInf_le ω) hdiv0
      _ = (∑ ω ∈ S, w ω / ∑ ω' ∈ S, w ω') * (D + C_next) := by rw [Finset.sum_mul]
      _ ≤ 1 * (D + C_next) := by
          refine mul_le_mul_of_nonneg_right ?_ (add_nonneg hD0 hCnext0)
          by_cases hW0 : ∑ ω' ∈ S, w ω' = 0
          · simp [hW0]
          · simp_rw [div_eq_mul_inv]
            rw [← Finset.sum_mul, mul_inv_cancel₀ hW0]
      _ = D + C_next := one_mul _

/-- Boundedness below of the single-step Bellman minimization set at arbitrary day-`t` demand
`ξNow`. -/
lemma dpRec_step_bddBelow_at {Ω : Type*} [Fintype Ω] (spec : NetworkSpec L T)
    (a : TransferSchedule L T) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (ξ : Ω → DemandMatrix L T)
    (t : ℕ) (ht : t < T) (bHist : TransferSchedule L T) (ξHist : DemandMatrix L T)
    (ξNow : Fin L → ℝ) :
    BddBelow ((fun bToday : Fin L → Fin L → ℝ ↦
      let bNext : TransferSchedule L T := fun s ↦ if s = ⟨t, ht⟩ then bToday else bHist s
      let ξNext : DemandMatrix L T := fun s ↦ if s = ⟨t, ht⟩ then ξNow else ξHist s
      dailyDeployCost spec a bNext ξNext ⟨t, ht⟩ +
        dpRec spec a w ξ (t + 1) bNext ξNext) ''
      dpStepFeasibleSet spec bHist t) := by
  let tFin : Fin T := ⟨t, ht⟩
  let M_b : ℝ := ∑ s : Fin T, ∑ i : Fin L, ∑ j : Fin L, |bHist s i j|
  have hMb : 0 ≤ M_b := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let M_ξ : ℝ := ∑ s : Fin T, ∑ i : Fin L, |ξHist s i|
  have hMξ : 0 ≤ M_ξ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let M_b' : ℝ := nextMbBound spec M_b
  have hMb' : 0 ≤ M_b' := le_trans hMb (le_max_left _ _)
  let M_ξ' : ℝ := max M_ξ (∑ i : Fin L, |ξNow i|)
  have hMξ' : 0 ≤ M_ξ' := le_trans hMξ (le_max_left _ _)
  obtain ⟨C_next, _, hCnext⟩ := dpRec_abs_bound spec a w hw ξ (T - (t + 1)) (t + 1)
    (by omega) M_b' M_ξ' hMb' hMξ'
  refine ⟨-(dailyCostAbsCap spec a tFin M_b' M_ξ' + C_next), ?_⟩
  rintro _ ⟨bToday, hbToday, rfl⟩
  have hbHist : ∀ s : Fin T, s.1 < t → ∀ i j, |bHist s i j| ≤ M_b := fun s _ i j ↦
    le_trans (Finset.single_le_sum (f := fun j' ↦ |bHist s i j'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
      (le_trans (Finset.single_le_sum (f := fun i' ↦ ∑ j', |bHist s i' j'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
        (Finset.single_le_sum (f := fun s' ↦ ∑ i', ∑ j', |bHist s' i' j'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ s)))
  have hξHist : ∀ s : Fin T, s.1 < t → ∀ i, |ξHist s i| ≤ M_ξ := fun s _ i ↦
    le_trans (Finset.single_le_sum (f := fun i' ↦ |ξHist s i'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun s' ↦ ∑ i', |ξHist s' i'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s))
  have hω_le : ∀ i, |ξNow i| ≤ M_ξ' := fun i ↦
    le_trans (Finset.single_le_sum (f := fun i' ↦ |ξNow i'|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) (le_max_right _ _)
  exact (abs_le.mp (dpRec_step_term_abs_le spec a w ξ ξNow ht hMb hMξ' (le_max_left _ _) hω_le
    hbHist hξHist hCnext hbToday)).1

/-- Boundedness below of the single-step Bellman minimization set along scenario `ω`. -/
lemma dpRec_step_bddBelow {Ω : Type*} [Fintype Ω] (spec : NetworkSpec L T)
    (a : TransferSchedule L T) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (ξ : Ω → DemandMatrix L T)
    (t : ℕ) (ht : t < T) (bHist : TransferSchedule L T) (ξHist : DemandMatrix L T) (ω : Ω) :
    BddBelow ((fun bToday : Fin L → Fin L → ℝ ↦
      let bNext : TransferSchedule L T := fun s ↦ if s = ⟨t, ht⟩ then bToday else bHist s
      let ξNext : DemandMatrix L T := fun s ↦ if s = ⟨t, ht⟩ then ξ ω ⟨t, ht⟩ else ξHist s
      dailyDeployCost spec a bNext ξNext ⟨t, ht⟩ +
        dpRec spec a w ξ (t + 1) bNext ξNext) ''
      dpStepFeasibleSet spec bHist t) :=
  dpRec_step_bddBelow_at spec a w hw ξ t ht bHist ξHist (ξ ω ⟨t, ht⟩)

/-- **Bellman DP lower bound vs. multi-stage stochastic program Eq. (16)**: for any
non-anticipative deploy-feasible policy `π` and nonnegative scenario weights `w` with unit total
mass, the Bellman DP value at day `t = 0` lower-bounds the expected deployment cost of `π`. -/
theorem dpRec_zero_le_sum_deployCost {Ω : Type*} [Fintype Ω]
    (spec : NetworkSpec L T) (hω : ∀ i j, 1 ≤ spec.minStay i j)
    (a : TransferSchedule L T) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (ξ : Ω → DemandMatrix L T) (π : DemandMatrix L T → TransferSchedule L T)
    (hπ : IsPolicyFeasible spec (Set.range ξ) π) :
    dpRec spec a w ξ 0 0 0 ≤ ∑ ω : Ω, w ω * deployCost spec a (π (ξ ω)) (ξ ω) := by
  have hrec : ∀ (n : ℕ) (t : ℕ) (ht : t + n = T)
      (bHist : TransferSchedule L T) (ξHist : DemandMatrix L T)
      (S : Finset Ω)
      (hSdef : S = Finset.univ.filter fun ω ↦ ∀ s : Fin T, s.1 < t → ξ ω s = ξHist s)
      (hbHist : ∀ ω ∈ S, ∀ s : Fin T, s.1 < t → bHist s = π (ξ ω) s),
      (∑ ω ∈ S, w ω) * dpRec spec a w ξ t bHist ξHist ≤
        ∑ ω ∈ S, w ω * ∑ s : Fin T,
          if t ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0 := by
    intro n
    induction n with
    | zero =>
      intro t ht bHist ξHist S _ _
      subst ht
      have hfalse : ∀ s : Fin (t + 0), ¬ (t ≤ s.1) := fun s ↦ Nat.not_le.mpr s.isLt
      simp [dpRec_terminal, hfalse]
    | succ n ih =>
      intro t ht bHist ξHist S hSdef hbHist
      have ht_lt : t < T := by omega
      let tFin : Fin T := ⟨t, ht_lt⟩
      rw [dpRec_step_eq spec a w ξ ht_lt bHist ξHist]
      dsimp only
      have hS_filt :
          (Finset.univ.filter fun ω ↦ ∀ s : Fin T, s < tFin → ξ ω s = ξHist s) = S := by
        rw [hSdef]; rfl
      rw [hS_filt]
      by_cases hW0 : ∑ ω ∈ S, w ω = 0
      · have hw_zero : ∀ ω ∈ S, w ω = 0 := fun ω hωS ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hw x).mp hW0 ω hωS
        have hR : (∑ ω ∈ S, w ω * ∑ s : Fin T,
            if t ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0) = 0 :=
          Finset.sum_eq_zero fun ω hωS ↦ by rw [hw_zero ω hωS, zero_mul]
        rw [hW0, zero_mul, hR]
      · rw [Finset.mul_sum]
        have hterm_le (ω : Ω) :
            (w ω / ∑ ω' ∈ S, w ω') *
              ((∑ ω' ∈ S, w ω') *
                sInf ((fun bToday : Fin L → Fin L → ℝ ↦
                  let bNext : TransferSchedule L T := fun s ↦
                    if s = tFin then bToday else bHist s
                  let ξNext : DemandMatrix L T := fun s ↦
                    if s = tFin then ξ ω tFin else ξHist s
                  dailyDeployCost spec a bNext ξNext tFin +
                    dpRec spec a w ξ (t + 1) bNext ξNext) ''
                  dpStepFeasibleSet spec bHist t)) =
            w ω * sInf ((fun bToday : Fin L → Fin L → ℝ ↦
                  let bNext : TransferSchedule L T := fun s ↦
                    if s = tFin then bToday else bHist s
                  let ξNext : DemandMatrix L T := fun s ↦
                    if s = tFin then ξ ω tFin else ξHist s
                  dailyDeployCost spec a bNext ξNext tFin +
                    dpRec spec a w ξ (t + 1) bNext ξNext) ''
                  dpStepFeasibleSet spec bHist t) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hW0]
        rw [Finset.sum_congr rfl fun ω _ ↦ by rw [mul_left_comm, hterm_le ω]]
        let S_next (ω : Ω) : Finset Ω :=
          Finset.univ.filter fun ω' ↦ ∀ s : Fin T, s.1 < t + 1 →
            ξ ω' s = (fun s' ↦ if s' = tFin then ξ ω tFin else ξHist s') s
        have hS_eq_filter {ω : Ω} :
            S_next ω = S.filter (fun ω' ↦ ξ ω' tFin = ξ ω tFin) := by
          ext ω'
          simp only [S_next, Finset.mem_filter, Finset.mem_univ, true_and, hSdef]
          constructor
          · intro h
            refine ⟨fun s hs ↦ ?_, ?_⟩
            · have hne : s ≠ tFin := fun heq ↦ by subst heq; simp [tFin] at hs
              simpa [hne] using h s (by omega)
            · simpa [tFin] using h tFin (by simp [tFin])
          · rintro ⟨hprev, hnow⟩ s hs
            by_cases hst : s = tFin
            · subst hst; simpa using hnow
            · have hlt : s.1 < t := by have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h); omega
              simpa [hst] using hprev s hlt
        have h_inf_le (ω : Ω) (hωS : ω ∈ S) :
            sInf ((fun bToday : Fin L → Fin L → ℝ ↦
              let bNext : TransferSchedule L T := fun s ↦ if s = tFin then bToday else bHist s
              let ξNext : DemandMatrix L T := fun s ↦ if s = tFin then ξ ω tFin else ξHist s
              dailyDeployCost spec a bNext ξNext tFin +
                dpRec spec a w ξ (t + 1) bNext ξNext) ''
              dpStepFeasibleSet spec bHist t) ≤
              dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin +
                dpRec spec a w ξ (t + 1)
                  (fun s ↦ if s = tFin then π (ξ ω) tFin else bHist s)
                  (fun s ↦ if s = tFin then ξ ω tFin else ξHist s) := by
          have hbω : IsDeployFeasible spec (π (ξ ω)) := hπ.2 (ξ ω) ⟨ω, rfl⟩
          have hmem : π (ξ ω) tFin ∈ dpStepFeasibleSet spec bHist t := by
            refine ⟨fun i j ↦ hbω.1 tFin i j, fun i ↦ hbω.2.1 tFin i, fun i ↦ ?_⟩
            have hcap := (activeOut_le_iff_state_cap spec hω (π (ξ ω)) tFin i).mp (hbω.2.2 tFin i)
            have hst_eq : ∀ j, ∀ k ∈ Finset.Ico 1 (maxMinStay spec),
                secondmentState spec bHist tFin.1 i j k =
                  secondmentState spec (π (ξ ω)) tFin.1 i j k := fun j k _ ↦
              secondmentState_eq_of_lt spec tFin.1 (hbHist ω hωS) i j k
            refine hcap.trans_eq ?_
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
            exact (hst_eq j k hk).symm
          have hcs := csInf_le (dpRec_step_bddBelow spec a w hw ξ t ht_lt bHist ξHist ω)
            (Set.mem_image_of_mem _ hmem)
          refine hcs.trans_eq ?_
          dsimp only
          congr 1
          refine dailyDeployCost_eq_of_prefix a (fun s hs ↦ ?_) (by simp)
          by_cases hst : s = tFin
          · subst hst; simp [tFin]
          · have hlt : s.1 < t := lt_of_le_of_ne hs (fun h ↦ hst (Fin.ext h))
            have hne : s ≠ ⟨t, ht_lt⟩ := fun h ↦ hst h
            simp [hne, hbHist ω hωS s hlt]
        have hstep1 :
            ∑ ω ∈ S, w ω *
              sInf ((fun bToday : Fin L → Fin L → ℝ ↦
                let bNext : TransferSchedule L T := fun s ↦ if s = tFin then bToday else bHist s
                let ξNext : DemandMatrix L T := fun s ↦ if s = tFin then ξ ω tFin else ξHist s
                dailyDeployCost spec a bNext ξNext tFin +
                  dpRec spec a w ξ (t + 1) bNext ξNext) ''
                dpStepFeasibleSet spec bHist t) ≤
            ∑ ω ∈ S, w ω *
              (dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin +
                dpRec spec a w ξ (t + 1)
                  (fun s ↦ if s = tFin then π (ξ ω) tFin else bHist s)
                  (fun s ↦ if s = tFin then ξ ω tFin else ξHist s)) :=
          Finset.sum_le_sum fun ω hωS ↦ mul_le_mul_of_nonneg_left (h_inf_le ω hωS) (hw ω)
        refine hstep1.trans ?_
        classical
        let imgs := S.image (fun ω ↦ ξ ω tFin)
        have hpart : ∀ f : Ω → ℝ,
            ∑ ω ∈ S, f ω =
              ∑ v ∈ imgs, ∑ ω ∈ S.filter (fun ω' ↦ ξ ω' tFin = v), f ω := by
          intro f
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω ↦ ξ ω tFin)
            (fun ω hωS ↦ Finset.mem_image_of_mem _ hωS)]
        rw [Finset.sum_congr rfl fun ω hωS ↦ mul_add (w ω) _ _, Finset.sum_add_distrib]
        have h_fib_le :
            ∑ ω ∈ S, w ω * dpRec spec a w ξ (t + 1)
              (fun s ↦ if s = tFin then π (ξ ω) tFin else bHist s)
              (fun s ↦ if s = tFin then ξ ω tFin else ξHist s) ≤
            ∑ ω ∈ S, w ω * ∑ s : Fin T,
              if t + 1 ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0 := by
          rw [hpart, hpart (f := fun ω ↦ w ω * ∑ s : Fin T,
              if t + 1 ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0)]
          refine Finset.sum_le_sum fun v hv ↦ ?_
          obtain ⟨ω₀, hω₀S, rfl⟩ := Finset.mem_image.mp hv
          let S_v := S.filter (fun ω' ↦ ξ ω' tFin = ξ ω₀ tFin)
          let bNext₀ : TransferSchedule L T := fun s ↦ if s = tFin then π (ξ ω₀) tFin else bHist s
          let ξNext₀ : DemandMatrix L T := fun s ↦ if s = tFin then ξ ω₀ tFin else ξHist s
          have hSv_eq : S_v = Finset.univ.filter fun ω' ↦ ∀ s : Fin T, s.1 < t + 1 →
              ξ ω' s = ξNext₀ s := hS_eq_filter.symm
          have h_const :
              ∑ ω ∈ S_v, w ω * dpRec spec a w ξ (t + 1)
                (fun s ↦ if s = tFin then π (ξ ω) tFin else bHist s)
                (fun s ↦ if s = tFin then ξ ω tFin else ξHist s) =
              (∑ ω ∈ S_v, w ω) * dpRec spec a w ξ (t + 1) bNext₀ ξNext₀ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ω hωv ↦ ?_
            have hωS : ω ∈ S := (Finset.mem_filter.mp hωv).1
            have hξt : ξ ω tFin = ξ ω₀ tFin := (Finset.mem_filter.mp hωv).2
            have hωS_f : ω ∈ Finset.univ.filter (fun ω' ↦ ∀ s : Fin T, s.1 < t →
                ξ ω' s = ξHist s) := hSdef ▸ hωS
            have hω₀S_f : ω₀ ∈ Finset.univ.filter (fun ω' ↦ ∀ s : Fin T, s.1 < t →
                ξ ω' s = ξHist s) := hSdef ▸ hω₀S
            have hpref : DemandPrefixEq tFin (ξ ω) (ξ ω₀) := by
              intro s hs
              rcases eq_or_lt_of_le hs with rfl | hslt
              · exact hξt
              · exact ((Finset.mem_filter.mp hωS_f).2 s hslt).trans
                  ((Finset.mem_filter.mp hω₀S_f).2 s hslt).symm
            have hπ_eq : π (ξ ω) tFin = π (ξ ω₀) tFin := hπ.1 tFin (ξ ω) (ξ ω₀) hpref
            have hb_fn : (fun s ↦ if s = tFin then π (ξ ω) tFin else bHist s) = bNext₀ := by
              ext s i j; dsimp [bNext₀]; split_ifs <;> [rw [hπ_eq]; rfl]
            have hξ_fn : (fun s ↦ if s = tFin then ξ ω tFin else ξHist s) = ξNext₀ := by
              ext s i; dsimp [ξNext₀]; split_ifs <;> [rw [hξt]; rfl]
            rw [hb_fn, hξ_fn]
          rw [h_const]
          refine ih (t + 1) (by omega) bNext₀ ξNext₀ S_v hSv_eq fun ω hωv s hs ↦ ?_
          have hωS : ω ∈ S := (Finset.mem_filter.mp hωv).1
          have hξt : ξ ω tFin = ξ ω₀ tFin := (Finset.mem_filter.mp hωv).2
          have hωS_f : ω ∈ Finset.univ.filter (fun ω' ↦ ∀ s : Fin T, s.1 < t →
              ξ ω' s = ξHist s) := hSdef ▸ hωS
          have hω₀S_f : ω₀ ∈ Finset.univ.filter (fun ω' ↦ ∀ s : Fin T, s.1 < t →
              ξ ω' s = ξHist s) := hSdef ▸ hω₀S
          by_cases hst : s = tFin
          · subst hst
            have hpref : DemandPrefixEq tFin (ξ ω₀) (ξ ω) := by
              intro s' hs'
              rcases eq_or_lt_of_le hs' with rfl | hs'lt
              · exact hξt.symm
              · exact ((Finset.mem_filter.mp hω₀S_f).2 s' hs'lt).trans
                  ((Finset.mem_filter.mp hωS_f).2 s' hs'lt).symm
            simp [bNext₀, hπ.1 tFin (ξ ω₀) (ξ ω) hpref]
          · have hlt : s.1 < t := by have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h); omega
            simpa [bNext₀, hst] using hbHist ω hωS s hlt
        calc
          (∑ ω ∈ S, w ω * dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin) +
              ∑ ω ∈ S, w ω * dpRec spec a w ξ (t + 1)
                (fun s ↦ if s = tFin then π (ξ ω) tFin else bHist s)
                (fun s ↦ if s = tFin then ξ ω tFin else ξHist s)
            ≤ (∑ ω ∈ S, w ω * dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin) +
                ∑ ω ∈ S, w ω * ∑ s : Fin T,
                  if t + 1 ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0 :=
              add_le_add le_rfl h_fib_le
          _ = ∑ ω ∈ S, w ω * ∑ s : Fin T,
                if t ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ω _ ↦ ?_
              rw [← mul_add]
              congr 1
              symm
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tFin),
                ite_eq_left_iff.mpr fun h ↦ absurd (show t ≤ tFin.1 from le_rfl) h]
              congr 1
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tFin),
                ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp [tFin]; omega), zero_add]
              refine Finset.sum_congr rfl fun s hs ↦ ?_
              have hne : s ≠ tFin := (Finset.mem_erase.mp hs).1
              have hs_ne : s.1 ≠ t := fun h ↦ hne (Fin.ext h)
              have hcond : t ≤ s.1 ↔ t + 1 ≤ s.1 := by omega
              simp only [hcond]
  have hmain := hrec T 0 (zero_add T) 0 0 Finset.univ (by ext ω; simp) (fun _ _ s hs ↦ by omega)
  simpa [hwsum, deployCost_def] using hmain

/-- Full objective Bellman lower bound comparing the two-stage/bilevel DP objective
`plannedCost spec a + dpRec spec a w ξ 0 0 0` against the multi-stage stochastic optimization
objective `stochasticObj spec w ξ a π`. -/
theorem plannedCost_add_dpRec_zero_le_stochasticObj {Ω : Type*} [Fintype Ω]
    (spec : NetworkSpec L T) (hω : ∀ i j, 1 ≤ spec.minStay i j)
    (a : TransferSchedule L T) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (ξ : Ω → DemandMatrix L T) (π : DemandMatrix L T → TransferSchedule L T)
    (hπ : IsPolicyFeasible spec (Set.range ξ) π) :
    plannedCost spec a + dpRec spec a w ξ 0 0 0 ≤ stochasticObj spec w ξ a π := by
  rw [stochasticObj_def]
  exact add_le_add le_rfl (dpRec_zero_le_sum_deployCost spec hω a w hw hwsum ξ π hπ)

end DynamicProgram

end Papers.arxiv_2509_07387
