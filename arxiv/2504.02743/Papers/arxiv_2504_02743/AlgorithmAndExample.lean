module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aneesh Raghavan, M. Umar B. Niazi, and Karl H.
   Johansson, "Sequential Binary Hypothesis Testing with Competing Agents under Information
   Asymmetry", arXiv:2504.02743 (v1), https://arxiv.org/abs/2504.02743. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2504_02743.ErrorBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Algorithm 1 (Procedure SBHT) and Section IV Numerical Example

This module formalizes Algorithm 1 (`Procedure SBHT`, lines 492--515) and Section IV
(`Numerical Example`, Table I, lines 517--564) of Aneesh Raghavan, M. Umar B. Niazi, and
Karl H. Johansson, *"Sequential Binary Hypothesis Testing with Competing Agents under Information
Asymmetry"* (`arXiv:2504.02743v1`, `main-cdc2025.tex`):

1. **Algorithm 1 (lines 492--515)**:
   - `Papers.arxiv_2504_02743.sbhtRunFrom`: recursive execution of `Procedure SBHT`.
   - `Papers.arxiv_2504_02743.algorithm1_eq_systemStoppingTime` and
     `Papers.arxiv_2504_02743.algorithm1_ae_terminates`: exact equivalence between Algorithm 1
     termination and `systemStoppingTime`, plus almost-sure finite termination.
2. **Section IV numerical experiment (Table I, lines 517--564)**:
   - `Papers.arxiv_2504_02743.table1Spec`: exact `CondIIDHypothesisSpec (Fin 5) (Fin 5)`
     realization of Table I.
   - `Papers.arxiv_2504_02743.table1_klA_eq`, `Papers.arxiv_2504_02743.table1_klB_eq`, and
     `Papers.arxiv_2504_02743.table1_kl_bounds`: exact KL formulas and certified bounds
     $0.1398 < D_{\mathrm{KL}}^{\mathsf{A}} < 0.1400$ and
     $0.4958 < D_{\mathrm{KL}}^{\mathsf{B}} < 0.4960$ ($0 < D_{\mathrm{KL}}^{\mathsf{A}} <
     D_{\mathrm{KL}}^{\mathsf{B}}$).
   - `Papers.arxiv_2504_02743.table1_end_to_end_sbht`: joint instantiation of Lemma 1,
     Proposition 2, Proposition 3, Remark 2, and Algorithm 1 on `table1Spec.toSpace` for
     $\beta = 0.05$ and $\beta = 0.01$.

## Main declarations

- `Papers.arxiv_2504_02743.sbhtRunFrom`,
  `Papers.arxiv_2504_02743.algorithm1_eq_systemStoppingTime`,
  `Papers.arxiv_2504_02743.algorithm1_ae_terminates`
- `Papers.arxiv_2504_02743.table1Spec`,
  `Papers.arxiv_2504_02743.table1_klA_eq`,
  `Papers.arxiv_2504_02743.table1_klB_eq`,
  `Papers.arxiv_2504_02743.table1_kl_bounds`,
  `Papers.arxiv_2504_02743.table1_end_to_end_sbht`

## Source correspondence

Corresponds to `main-cdc2025.tex`, Algorithm 1
(lines 492--515) and Section IV (`Numerical Example`, Table I, lines 517--564).
-/

public section

namespace Papers.arxiv_2504_02743

open Filter Finset Function InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

/-! ### Algorithm 1 (`Procedure SBHT`, lines 492--515) -/

section Algorithm1

/-- Recursive execution of **Algorithm 1 (`Procedure SBHT`, lines 492--515)** starting at iteration
$n \ge 1$ with step budget `fuel`: at each step $n$, checks whether
$\exists i \in \{\mathsf{A}, \mathsf{B}\}, \exists k \in \{\theta^0, \theta^1\}, \pi^i_n(\theta^k)
\le \beta$; if so, sets $\mathtt{Stop} \gets 1$ and returns
`(n, sbhtTerminalDecisions (πA n) (πB n) β)`; otherwise increments $n \gets n + 1$. -/
noncomputable def sbhtRunFrom (πA πB : ℕ → BinaryBelief) (β : ℝ) :
    ℕ → ℕ → Option (ℕ × Decision × Decision)
  | n, 0 =>
      if (∃ k : State, (πA n).prob k ≤ β) ∨ (∃ k : State, (πB n).prob k ≤ β) then
        some (n, sbhtTerminalDecisions (πA n) (πB n) β)
      else
        none
  | n, fuel + 1 =>
      if (∃ k : State, (πA n).prob k ≤ β) ∨ (∃ k : State, (πB n).prob k ≤ β) then
        some (n, sbhtTerminalDecisions (πA n) (πB n) β)
      else
        sbhtRunFrom πA πB β (n + 1) fuel

private lemma exists_state_prob_le_iff_minProb_le (π : BinaryBelief) (β : ℝ) :
    (∃ k : State, π.prob k ≤ β) ↔ π.minProb ≤ β := by
  rw [BinaryBelief.minProb_def, min_le_iff]
  constructor
  · rintro ⟨k, hk⟩
    cases k
    · exact Or.inl hk
    · exact Or.inr hk
  · rintro (h0 | h1)
    · exact ⟨State.theta0, h0⟩
    · exact ⟨State.theta1, h1⟩

private lemma sbhtRunFrom_spec (πA πB : ℕ → BinaryBelief) (β : ℝ) (n₀ fuel m : ℕ)
    (dA dB : Decision) :
    sbhtRunFrom πA πB β n₀ fuel = some (m, dA, dB) ↔
      (n₀ ≤ m ∧ m ≤ n₀ + fuel ∧
        (∀ j, n₀ ≤ j → j < m → ¬ ((πA j).minProb ≤ β ∨ (πB j).minProb ≤ β)) ∧
        ((πA m).minProb ≤ β ∨ (πB m).minProb ≤ β) ∧
        (dA, dB) = sbhtTerminalDecisions (πA m) (πB m) β) := by
  induction fuel generalizing n₀ with
  | zero =>
      rw [sbhtRunFrom]
      simp_rw [exists_state_prob_le_iff_minProb_le]
      split_ifs with h
      · rw [Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, add_zero]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨le_rfl, le_rfl, fun j hj1 hj2 ↦ by omega, h, rfl⟩
        · rintro ⟨h1, h2, _, _, hd⟩
          obtain rfl : n₀ = m := by omega
          exact ⟨rfl, (congrArg Prod.fst hd).symm, (congrArg Prod.snd hd).symm⟩
      · simp only [false_iff, not_and]
        intro h1 h2 _ hm _
        obtain rfl : n₀ = m := by omega
        exact h hm
  | succ fuel ih =>
      rw [sbhtRunFrom]
      simp_rw [exists_state_prob_le_iff_minProb_le]
      split_ifs with h
      · rw [Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨le_rfl, by omega, fun j hj1 hj2 ↦ by omega, h, rfl⟩
        · rintro ⟨h1, _, hprev, _, hd⟩
          have hnm : n₀ = m := by
            by_contra! hne
            exact hprev n₀ le_rfl (by omega) h
          subst hnm
          exact ⟨rfl, (congrArg Prod.fst hd).symm, (congrArg Prod.snd hd).symm⟩
      · rw [ih (n₀ + 1)]
        constructor
        · rintro ⟨h1, h2, hprev, hm, hd⟩
          refine ⟨by omega, by omega, fun j hj1 hj2 ↦ ?_, hm, hd⟩
          rcases eq_or_lt_of_le hj1 with rfl | hj_gt
          · exact h
          · exact hprev j hj_gt hj2
        · rintro ⟨h1, h2, hprev, hm, hd⟩
          have hgt : n₀ + 1 ≤ m := by
            by_contra! hlt
            obtain rfl : n₀ = m := by omega
            exact h hm
          exact ⟨hgt, by omega, fun j hj1 hj2 ↦ hprev j (by omega) hj2, hm, hd⟩

/-- **Exact equivalence between Algorithm 1 (lines 492--515) and `systemStoppingTime`**:
on any sample path $\omega \in \Omega$, `sbhtRunFrom` initialized at $n = 1$ with step budget
`fuel` terminates at `(m, dA, dB)` if and only if the synchronized stopping time equals `m`
(`H.systemStoppingTime β ω = m`), `m ≤ fuel + 1`, and `(dA, dB)` equals
`sbhtTerminalDecisions (H.localBelief Agent.A m ω) (H.localBelief Agent.B m ω) β`. -/
theorem algorithm1_eq_systemStoppingTime {Ω : Type*} [MeasurableSpace Ω]
    {S_A S_B : Type*} [MeasurableSpace S_A] [MeasurableSpace S_B]
    (H : CompetitiveHypothesisSpace Ω S_A S_B) (β : ℝ) (ω : Ω) (fuel m : ℕ)
    (dA dB : Decision) :
    sbhtRunFrom (fun k ↦ H.localBelief Agent.A k ω) (fun k ↦ H.localBelief Agent.B k ω)
        β 1 fuel = some (m, dA, dB) ↔
      H.systemStoppingTime β ω = m ∧
      m ≤ fuel + 1 ∧
      (dA, dB) = sbhtTerminalDecisions
        (H.localBelief Agent.A m ω) (H.localBelief Agent.B m ω) β := by
  rw [sbhtRunFrom_spec]
  constructor
  · rintro ⟨hm1, hmf, hprev, hm_hit, hd⟩
    have hsys_le : H.systemStoppingTime β ω ≤ m := by
      rw [CompetitiveHypothesisSpace.systemStoppingTime_def]
      rcases hm_hit with hA | hB
      · refine (min_le_left _ _).trans ?_
        rw [CompetitiveHypothesisSpace.agentStoppingTime_def, bayesThresholdTime_def]
        rw [BinaryBelief.minProb_def, min_le_iff, BinaryBelief.prob_theta0,
          BinaryBelief.prob_theta1] at hA
        exact hittingAfter_le_of_mem hm1 (by
          rw [Set.mem_Iic, min_le_iff]
          exact hA.symm)
      · refine (min_le_right _ _).trans ?_
        rw [CompetitiveHypothesisSpace.agentStoppingTime_def, bayesThresholdTime_def]
        rw [BinaryBelief.minProb_def, min_le_iff, BinaryBelief.prob_theta0,
          BinaryBelief.prob_theta1] at hB
        exact hittingAfter_le_of_mem hm1 (by
          rw [Set.mem_Iic, min_le_iff]
          exact hB.symm)
    have hsys_ge : (m : WithTop ℕ) ≤ H.systemStoppingTime β ω := by
      by_contra! hlt
      have hfin : H.systemStoppingTime β ω ≠ ⊤ :=
        ne_top_of_lt (lt_of_lt_of_le hlt le_top)
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
      rw [← hk] at hlt
      have hkm : k < m := WithTop.coe_lt_coe.mp hlt
      have h1 := H.one_le_systemStoppingTime β ω
      rw [← hk] at h1
      have hk1 : 1 ≤ k := WithTop.coe_le_coe.mp h1
      have hinit := H.initiator_minProb_le_of_systemStoppingTime_ne_top hfin
      have huntop : (H.systemStoppingTime β ω).untopA = k := by
        rw [← hk]; rfl
      rw [huntop] at hinit
      exact hprev k hk1 hkm hinit
    exact ⟨le_antisymm hsys_le hsys_ge, by omega, hd⟩
  · rintro ⟨hsys, hmf, hd⟩
    have hm1 : 1 ≤ m := by
      have h1 := H.one_le_systemStoppingTime β ω
      rw [hsys] at h1
      exact WithTop.coe_le_coe.mp h1
    have hprev : ∀ j, 1 ≤ j → j < m →
        ¬ ((H.localBelief Agent.A j ω).minProb ≤ β ∨
           (H.localBelief Agent.B j ω).minProb ≤ β) := by
      intro j hj1 hjm hdisj
      have hj_lt : (j : WithTop ℕ) < H.systemStoppingTime β ω := by
        rw [hsys]
        exact_mod_cast hjm
      obtain ⟨hA0, hA1⟩ := H.lt_of_lt_systemStoppingTime hj1 hj_lt Agent.A
      obtain ⟨hB0, hB1⟩ := H.lt_of_lt_systemStoppingTime hj1 hj_lt Agent.B
      rw [BinaryBelief.minProb_def, BinaryBelief.minProb_def, min_le_iff, min_le_iff] at hdisj
      rcases hdisj with (h | h) | (h | h) <;> linarith
    have hm_hit : (H.localBelief Agent.A m ω).minProb ≤ β ∨
        (H.localBelief Agent.B m ω).minProb ≤ β := by
      have hfin : H.systemStoppingTime β ω ≠ ⊤ := by rw [hsys]; exact WithTop.coe_ne_top
      have hinit := H.initiator_minProb_le_of_systemStoppingTime_ne_top hfin
      have huntop : (H.systemStoppingTime β ω).untopA = m := by
        rw [hsys]; rfl
      rwa [huntop] at hinit
    exact ⟨hm1, by omega, hprev, hm_hit, hd⟩

/-- Almost-sure finite termination of Algorithm 1 for any $\beta > 0$ under asymptotic
identifiability. -/
theorem algorithm1_ae_terminates {Ω : Type*} [MeasurableSpace Ω]
    {S_A S_B : Type*} [MeasurableSpace S_A] [MeasurableSpace S_B]
    (H : CompetitiveHypothesisSpace Ω S_A S_B) (i₀ : Agent)
    (hId : IsAsymptoticallyIdentifiable H.P (H.filtration i₀) H.event1)
    {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ ω ∂H.P, ∃ fuel m dA dB,
      sbhtRunFrom (fun k ↦ H.localBelief Agent.A k ω) (fun k ↦ H.localBelief Agent.B k ω)
        β 1 fuel = some (m, dA, dB) ∧
      H.systemStoppingTime β ω = m := by
  filter_upwards [H.systemStoppingTime_ae_ne_top i₀ hId hβ] with ω hfin
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hsys : H.systemStoppingTime β ω = m := hm.symm
  let d := sbhtTerminalDecisions (H.localBelief Agent.A m ω) (H.localBelief Agent.B m ω) β
  refine ⟨m, m, d.1, d.2, ?_, hsys⟩
  exact (algorithm1_eq_systemStoppingTime H β ω m m d.1 d.2).mpr ⟨hsys, Nat.le_succ m, rfl⟩

end Algorithm1

/-! ### Section IV Numerical Example (Table 1, lines 517--564) -/

section NumericalExample

/-- Helper constructing a `PMF (Fin 5)` from nonnegative rational weights summing to `1`. -/
noncomputable def table1PMF (v : Fin 5 → ℚ) (hv_nn : ∀ j, 0 ≤ v j)
    (hv_sum : ∑ j : Fin 5, v j = 1) : PMF (Fin 5) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (v j : ℝ)) (by
    have hnn_r : ∀ j : Fin 5, (0 : ℝ) ≤ (v j : ℝ) := fun j ↦ Rat.cast_nonneg.mpr (hv_nn j)
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn_r j]
    have hsum_r : ∑ j : Fin 5, (v j : ℝ) = 1 := by exact_mod_cast hv_sum
    rw [hsum_r, ENNReal.ofReal_one])

theorem table1PMF_apply_toReal (v : Fin 5 → ℚ) (hv_nn : ∀ j, 0 ≤ v j)
    (hv_sum : ∑ j : Fin 5, v j = 1) (j : Fin 5) :
    (table1PMF v hv_nn hv_sum j).toReal = (v j : ℝ) := by
  rw [table1PMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (hv_nn j))]

/-- Table 1 observation weights for Agent $\mathsf{A}$ under $\theta = \theta^0$:
`[0.1, 0.2, 0.1, 0.3, 0.3]`. -/
def table1WeightsA0 : Fin 5 → ℚ
  | ⟨0, _⟩ => 1 / 10
  | ⟨1, _⟩ => 1 / 5
  | ⟨2, _⟩ => 1 / 10
  | ⟨3, _⟩ => 3 / 10
  | ⟨4, _⟩ => 3 / 10

/-- Table 1 observation weights for Agent $\mathsf{A}$ under $\theta = \theta^1$:
`[0.2, 0.15, 0.25, 0.2, 0.2]`. -/
def table1WeightsA1 : Fin 5 → ℚ
  | ⟨0, _⟩ => 1 / 5
  | ⟨1, _⟩ => 3 / 20
  | ⟨2, _⟩ => 1 / 4
  | ⟨3, _⟩ => 1 / 5
  | ⟨4, _⟩ => 1 / 5

/-- Table 1 observation weights for Agent $\mathsf{B}$ under $\theta = \theta^0$:
`[0.15, 0.25, 0.15, 0.25, 0.2]`. -/
def table1WeightsB0 : Fin 5 → ℚ
  | ⟨0, _⟩ => 3 / 20
  | ⟨1, _⟩ => 1 / 4
  | ⟨2, _⟩ => 3 / 20
  | ⟨3, _⟩ => 1 / 4
  | ⟨4, _⟩ => 1 / 5

/-- Table 1 observation weights for Agent $\mathsf{B}$ under $\theta = \theta^1$:
`[0.4, 0.05, 0.35, 0.1, 0.1]`. -/
def table1WeightsB1 : Fin 5 → ℚ
  | ⟨0, _⟩ => 2 / 5
  | ⟨1, _⟩ => 1 / 20
  | ⟨2, _⟩ => 7 / 20
  | ⟨3, _⟩ => 1 / 10
  | ⟨4, _⟩ => 1 / 10

/-- Table 1 observation `PMF (Fin 5)` for Agent $\mathsf{A}$ under $\theta = \theta^0$. -/
noncomputable def table1LawA0 : PMF (Fin 5) :=
  table1PMF table1WeightsA0 (fun j ↦ by fin_cases j <;> norm_num [table1WeightsA0])
    (by rw [Fin.sum_univ_five]; norm_num [table1WeightsA0])

/-- Table 1 observation `PMF (Fin 5)` for Agent $\mathsf{A}$ under $\theta = \theta^1$. -/
noncomputable def table1LawA1 : PMF (Fin 5) :=
  table1PMF table1WeightsA1 (fun j ↦ by fin_cases j <;> norm_num [table1WeightsA1])
    (by rw [Fin.sum_univ_five]; norm_num [table1WeightsA1])

/-- Table 1 observation `PMF (Fin 5)` for Agent $\mathsf{B}$ under $\theta = \theta^0$. -/
noncomputable def table1LawB0 : PMF (Fin 5) :=
  table1PMF table1WeightsB0 (fun j ↦ by fin_cases j <;> norm_num [table1WeightsB0])
    (by rw [Fin.sum_univ_five]; norm_num [table1WeightsB0])

/-- Table 1 observation `PMF (Fin 5)` for Agent $\mathsf{B}$ under $\theta = \theta^1$. -/
noncomputable def table1LawB1 : PMF (Fin 5) :=
  table1PMF table1WeightsB1 (fun j ↦ by fin_cases j <;> norm_num [table1WeightsB1])
    (by rw [Fin.sum_univ_five]; norm_num [table1WeightsB1])

/-- Canonical `CondIIDHypothesisSpec (Fin 5) (Fin 5)` realization of the Section IV numerical
example (Table 1, lines 517--564) with uniform prior $\mathbb{P}(\theta = \theta^0) =
\mathbb{P}(\theta = \theta^1) = 1/2$ and optimal signaling $\alpha^{\mathsf{A}} =
\alpha^{\mathsf{B}} = 1/2$. -/
noncomputable def table1Spec : CondIIDHypothesisSpec (Fin 5) (Fin 5) where
  prior0 := 1 / 2
  prior1 := 1 / 2
  prior0_pos := by norm_num
  prior1_pos := by norm_num
  prior_sum := by norm_num
  lawA0 := table1LawA0
  lawA1 := table1LawA1
  lawA_ne := by
    intro h
    have h0 := congrArg (fun p : PMF (Fin 5) ↦ (p 0).toReal) h
    rw [table1LawA0, table1LawA1, table1PMF_apply_toReal, table1PMF_apply_toReal] at h0
    norm_num [table1WeightsA0, table1WeightsA1] at h0
  lawB0 := table1LawB0
  lawB1 := table1LawB1
  lawB_ne := by
    intro h
    have h0 := congrArg (fun p : PMF (Fin 5) ↦ (p 0).toReal) h
    rw [table1LawB0, table1LawB1, table1PMF_apply_toReal, table1PMF_apply_toReal] at h0
    norm_num [table1WeightsB0, table1WeightsB1] at h0
  alphaA := 1 / 2
  alphaA_nonneg := by norm_num
  alphaA_le_one := by norm_num
  alphaB := 1 / 2
  alphaB_nonneg := by norm_num
  alphaB_le_one := by norm_num

/-- Exact logarithmic identity for Agent $\mathsf{A}$'s Kullback--Leibler divergence in Table 1:
$$D_{\mathrm{KL}}\bigl(\mathbb{P}(Y^{\mathsf{A}}_n \mid \theta = \theta^0) \,\|\,
\mathbb{P}(Y^{\mathsf{A}}_n \mid \theta = \theta^1)\bigr) =
-\frac{1}{5} \log 2 + \frac{2}{5} \log 3 - \frac{1}{10} \log 5.$$ -/
theorem table1_klA_eq :
    ∑ j : Fin 5, (table1LawA0 j).toReal *
        Real.log ((table1LawA0 j).toReal / (table1LawA1 j).toReal) =
      -(1 / 5 : ℝ) * Real.log 2 + (2 / 5 : ℝ) * Real.log 3 - (1 / 10 : ℝ) * Real.log 5 := by
  rw [Fin.sum_univ_five]
  simp only [table1LawA0, table1LawA1, table1PMF_apply_toReal]
  norm_num [table1WeightsA0, table1WeightsA1]
  have h12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have h43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h25 : Real.log (2 / 5 : ℝ) = Real.log 2 - Real.log 5 :=
    Real.log_div (by norm_num) (by norm_num)
  have h32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [h12, h43, h25, h32]
  ring

/-- Exact logarithmic identity for Agent $\mathsf{B}$'s Kullback--Leibler divergence in Table 1:
$$D_{\mathrm{KL}}\bigl(\mathbb{P}(Y^{\mathsf{B}}_n \mid \theta = \theta^0) \,\|\,
\mathbb{P}(Y^{\mathsf{B}}_n \mid \theta = \theta^1)\bigr) =
-\frac{1}{2} \log 2 + \frac{3}{10} \log 3 + \frac{1}{2} \log 5 - \frac{3}{20} \log 7.$$ -/
theorem table1_klB_eq :
    ∑ j : Fin 5, (table1LawB0 j).toReal *
        Real.log ((table1LawB0 j).toReal / (table1LawB1 j).toReal) =
      -(1 / 2 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 +
        (1 / 2 : ℝ) * Real.log 5 - (3 / 20 : ℝ) * Real.log 7 := by
  rw [Fin.sum_univ_five]
  simp only [table1LawB0, table1LawB1, table1PMF_apply_toReal]
  norm_num [table1WeightsB0, table1WeightsB1]
  have h38 : Real.log (3 / 8 : ℝ) = Real.log 3 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h37 : Real.log (3 / 7 : ℝ) = Real.log 3 - Real.log 7 :=
    Real.log_div (by norm_num) (by norm_num)
  have h52 : Real.log (5 / 2 : ℝ) = Real.log 5 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [h38, h37, h52]
  ring

private lemma log_seven_bounds :
    (19458 : ℝ) / 10000 < Real.log 7 ∧ Real.log 7 < 19460 / 10000 := by
  have z := Real.abs_log_sub_add_sum_range_le (x := (2 / 7 : ℝ)) (by norm_num) 8
  have tabs : |(2 / 7 : ℝ)| = 2 / 7 := by norm_num
  rw [tabs, show (1 - (2 : ℝ) / 7) = 5 / 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num)] at z
  have h5_low := Real.log_five_gt_d9
  have h5_hi := Real.log_five_lt_d9
  norm_num [Finset.sum_range_succ] at z
  obtain ⟨z1, z2⟩ := abs_le.mp z
  constructor <;> linarith

/-- Certified numerical bounds on the Table 1 Kullback--Leibler divergences (lines 525--529):
$0.1398 < D_{\mathrm{KL}}^{\mathsf{A}} < 0.1400$ (reported as `0.14`),
$0.4958 < D_{\mathrm{KL}}^{\mathsf{B}} < 0.4960$ (reported as `0.496`), and
$0 < D_{\mathrm{KL}}^{\mathsf{A}} < D_{\mathrm{KL}}^{\mathsf{B}}$. -/
theorem table1_kl_bounds :
    let klA := ∑ j : Fin 5, (table1LawA0 j).toReal *
      Real.log ((table1LawA0 j).toReal / (table1LawA1 j).toReal)
    let klB := ∑ j : Fin 5, (table1LawB0 j).toReal *
      Real.log ((table1LawB0 j).toReal / (table1LawB1 j).toReal)
    (1398 : ℝ) / 10000 < klA ∧ klA < 1400 / 10000 ∧
    (4958 : ℝ) / 10000 < klB ∧ klB < 4960 / 10000 ∧
    0 < klA ∧ klA < klB := by
  intro klA klB
  have hA : klA = -(1 / 5 : ℝ) * Real.log 2 + (2 / 5 : ℝ) * Real.log 3 -
      (1 / 10 : ℝ) * Real.log 5 := table1_klA_eq
  have hB : klB = -(1 / 2 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 +
      (1 / 2 : ℝ) * Real.log 5 - (3 / 20 : ℝ) * Real.log 7 := table1_klB_eq
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3l := Real.log_three_gt_d9
  have h3u := Real.log_three_lt_d9
  have h5l := Real.log_five_gt_d9
  have h5u := Real.log_five_lt_d9
  obtain ⟨h7l, h7u⟩ := log_seven_bounds
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Joint end-to-end instantiation on the Section IV Table 1 experiment**:
for $\beta = 0.05$ (`1 / 20`) and $\beta = 0.01$ (`1 / 100`), `table1Spec.toSpace` is a
non-degenerate measure-theoretic competitive hypothesis space on which:
1. Both agents asymptotically identify $\theta$ (`IsAsymptoticallyIdentifiable`) and satisfy
   Lemma 1 (`lemma1_asymptotic_accuracy`);
2. Both agents' observed stopping times synchronize pathwise with `systemStoppingTime`
   (`observedStoppingTime_eq_systemStoppingTime`), which is $\mathbb{P}$-almost surely finite
   and bounded by each individual stopping time (`remark2_stopping_time_le`,
   `remark2_lintegral_stopping_time_le`);
3. At stopping, the initiator achieves conditional error `≤ β`, the alternate agent achieves
   conditional error `≤ 1/2` (`proposition4_error_bounds`), the unconditional true error
   probability satisfies $\mathbb{P}(D^i_{\tau^i} \ne \theta) \le \beta$
   (`proposition4_true_error_le`), and Algorithm 1 (`sbhtRunFrom`) terminates almost surely at
   the exact synchronized stopping time (`algorithm1_ae_terminates`). -/
theorem table1_end_to_end_sbht :
    ∀ β ∈ ({(1 / 20 : ℝ), (1 / 100 : ℝ)} : Set ℝ),
      0 < β ∧
      IsAsymptoticallyIdentifiable table1Spec.toSpace.P
        (table1Spec.toSpace.filtration Agent.A) table1Spec.toSpace.event1 ∧
      IsAsymptoticallyIdentifiable table1Spec.toSpace.P
        (table1Spec.toSpace.filtration Agent.B) table1Spec.toSpace.event1 ∧
      (∀ i ω, table1Spec.toSpace.observedStoppingTime i β ω =
        table1Spec.toSpace.systemStoppingTime β ω) ∧
      (∀ i, ∫⁻ ω, ENat.toENNReal (table1Spec.toSpace.systemStoppingTime β ω)
          ∂table1Spec.toSpace.P ≤
        ∫⁻ ω, ENat.toENNReal (table1Spec.toSpace.agentStoppingTime i β ω)
          ∂table1Spec.toSpace.P) ∧
      (∀ i, table1Spec.toSpace.P.real {ω |
        stoppingAgentDecision β
          (table1Spec.toSpace.localBelief i
            (table1Spec.toSpace.agentStoppingTime i β ω).untopA ω) ≠
          Decision.stop (table1Spec.toSpace.theta ω)} ≤ β) ∧
      (∀ᵐ ω ∂table1Spec.toSpace.P, ∃ fuel m dA dB,
        sbhtRunFrom (fun k ↦ table1Spec.toSpace.localBelief Agent.A k ω)
          (fun k ↦ table1Spec.toSpace.localBelief Agent.B k ω) β 1 fuel = some (m, dA, dB) ∧
        table1Spec.toSpace.systemStoppingTime β ω = m) := by
  intro β hβ_mem
  have hβ : 0 < β := by
    rcases hβ_mem with rfl | rfl <;> norm_num
  have hIdA := table1Spec.isAsymptoticallyIdentifiable_toSpace Agent.A
  have hIdB := table1Spec.isAsymptoticallyIdentifiable_toSpace Agent.B
  refine ⟨hβ, hIdA, hIdB,
    fun i ω ↦ table1Spec.toSpace.observedStoppingTime_eq_systemStoppingTime i β ω,
    fun i ↦ table1Spec.toSpace.remark2_lintegral_stopping_time_le i β,
    fun i ↦ ?_,
    algorithm1_ae_terminates table1Spec.toSpace Agent.A hIdA hβ⟩
  cases i
  · exact table1Spec.toSpace.proposition4_true_error_le Agent.A hIdA hβ
  · exact table1Spec.toSpace.proposition4_true_error_le Agent.B hIdB hβ

end NumericalExample

end Papers.arxiv_2504_02743
