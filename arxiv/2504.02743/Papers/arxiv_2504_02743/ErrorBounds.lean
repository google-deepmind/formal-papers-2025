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

public import Papers.arxiv_2504_02743.StoppingAndFusion

/-!
# Conditional and Unconditional Error Bounds and Stopping-Time Advantage

This module formalizes Section III-C (`Conditional Probability of Error`, Proposition 3 and
Remark 2) of Aneesh Raghavan, M. Umar B. Niazi, and Karl H. Johansson, *"Sequential Binary
Hypothesis Testing with Competing Agents under Information Asymmetry"* (`arXiv:2504.02743v1`,
`main-cdc2025.tex`):

1. **Conditional and unconditional probability of error (Proposition 3, lines 473--480)**:
   - `Papers.arxiv_2504_02743.sbhtTerminalDecisions`: terminal decision pair at stopping
     combining Eq. (10) and Eq. (11).
   - `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.proposition4_error_bounds`: for every
     $\beta > 0$ and $\mathbb{P}$-almost every sample path $\omega$ (where $\tau(\omega) < \infty$),
     the agent initiating the stopping achieves conditional error probability `≤ β` while the
     counterpart achieves conditional error probability `≤ 1 / 2` (and both achieve `≤ β` on ties).
   - `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.proposition4_true_error_le` and
     `proposition4_synchronized_true_error_le`: exact measure-theoretic Bayes risk bounds
     $\mathbb{P}(D^i_{\tau^i} \ne \theta) \le \beta$ and
     $\mathbb{P}(\tau = \tau^i \land D^i_\tau \ne \theta) \le \beta$ under $\mathbb{P}$.
2. **Stopping-time advantage of information sharing (Remark 2, lines 485--488)**:
   - `CompetitiveHypothesisSpace.remark2_stopping_time_le`: pathwise inequality
     $\tau(\omega) \le \tau^i(\omega)$ for $i \in \{\mathsf{A}, \mathsf{B}\}$.
   - `CompetitiveHypothesisSpace.remark2_lintegral_stopping_time_le` and
     `CompetitiveHypothesisSpace.remark2_expected_stopping_time_le`: expected stopping-time
     inequalities $\mathbb{E}[\tau] \le \mathbb{E}[\tau^i]$ in $\mathbb{R}_{\ge 0}^\infty$ and
     $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2504_02743.sbhtTerminalDecisions`,
  `Papers.arxiv_2504_02743.sbhtTerminalDecisions_spec`
- `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.proposition4_error_bounds`,
  `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.proposition4_true_error_le`,
  `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.proposition4_synchronized_true_error_le`
- `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.remark2_stopping_time_le`,
  `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.remark2_lintegral_stopping_time_le`,
  `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.remark2_expected_stopping_time_le`

## Source correspondence

Corresponds to `main-cdc2025.tex`, Section III-C (`Conditional
Probability of Error`, Proposition 3 and Remark 2, lines 468--490).
-/

public section

namespace Papers.arxiv_2504_02743

open Filter Finset Function InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

/-! ### Terminal decisions and Proposition 3 conditional & true error bounds -/

section Proposition4

/-- Terminal decision pair `(dA, dB)` at synchronized stopping (Proposition 3, Algorithm 1):
any agent whose local belief satisfies `π.minProb ≤ β` uses `stoppingAgentDecision β π`
(Eq. (10)), while a non-initiating counterpart uses `alternateAgentDecision π` (Eq. (11)). -/
@[expose] noncomputable def sbhtTerminalDecisions (πA πB : BinaryBelief) (β : ℝ) :
    Decision × Decision :=
  if πA.minProb ≤ β ∧ πB.minProb ≤ β then
    (stoppingAgentDecision β πA, stoppingAgentDecision β πB)
  else if πA.minProb ≤ β then
    (stoppingAgentDecision β πA, alternateAgentDecision πB)
  else
    (alternateAgentDecision πA, stoppingAgentDecision β πB)

theorem sbhtTerminalDecisions_def (πA πB : BinaryBelief) (β : ℝ) :
    sbhtTerminalDecisions πA πB β =
      if πA.minProb ≤ β ∧ πB.minProb ≤ β then
        (stoppingAgentDecision β πA, stoppingAgentDecision β πB)
      else if πA.minProb ≤ β then
        (stoppingAgentDecision β πA, alternateAgentDecision πB)
      else
        (alternateAgentDecision πA, stoppingAgentDecision β πB) :=
  rfl

/-- Whenever at least one of `πA`, `πB` reaches confidence `≤ β` (`0 ≤ β`), `sbhtTerminalDecisions`
produces terminal stopping decisions (`≠ Decision.continue`) where every initiating agent achieves
conditional error probability `≤ β` and any alternate agent achieves conditional error probability
`≤ 1 / 2`. -/
theorem sbhtTerminalDecisions_spec {πA πB : BinaryBelief} {β : ℝ} (hβ0 : 0 ≤ β)
    (hinit : πA.minProb ≤ β ∨ πB.minProb ≤ β) :
    let d := sbhtTerminalDecisions πA πB β
    d.1 ≠ Decision.continue ∧
    d.2 ≠ Decision.continue ∧
    (πA.minProb ≤ β → fusedErrorProb d.1 πA ≤ β) ∧
    (πB.minProb ≤ β → fusedErrorProb d.2 πB ≤ β) ∧
    (¬ πA.minProb ≤ β → fusedErrorProb d.1 πA ≤ 1 / 2) ∧
    (¬ πB.minProb ≤ β → fusedErrorProb d.2 πB ≤ 1 / 2) := by
  have hstop_ne : ∀ (π : BinaryBelief), π.minProb ≤ β →
      stoppingAgentDecision β π ≠ Decision.continue := fun π hle ↦
    (proposition3_stopping_agent_optimality hβ0 π).1 hle |>.1
  have hstop_err : ∀ (π : BinaryBelief),
      fusedErrorProb (stoppingAgentDecision β π) π ≤ β := fun π ↦ by
    rw [stoppingAgentDecision_def]
    exact fusedErrorProb_decisionPolicy_le le_rfl le_rfl hβ0 π
  have halt_ne : ∀ (π : BinaryBelief), alternateAgentDecision π ≠ Decision.continue := fun π ↦ by
    rw [alternateAgentDecision_def]
    exact mapDecisionPolicy_ne_continue π
  have halt_err : ∀ (π : BinaryBelief),
      fusedErrorProb (alternateAgentDecision π) π ≤ 1 / 2 := fun π ↦ by
    rw [alternateAgentDecision_def]
    exact fusedErrorProb_mapDecisionPolicy_le_half π
  dsimp only
  rw [sbhtTerminalDecisions_def]
  split_ifs with hboth hA
  · exact ⟨hstop_ne πA hboth.1, hstop_ne πB hboth.2, fun _ ↦ hstop_err πA,
      fun _ ↦ hstop_err πB, fun hna ↦ absurd hboth.1 hna, fun hnb ↦ absurd hboth.2 hnb⟩
  · have hnB : ¬ πB.minProb ≤ β := fun hB ↦ hboth ⟨hA, hB⟩
    exact ⟨hstop_ne πA hA, halt_ne πB, fun _ ↦ hstop_err πA,
      fun hB ↦ absurd hB hnB, fun hna ↦ absurd hA hna, fun _ ↦ halt_err πB⟩
  · have hB : πB.minProb ≤ β := hinit.resolve_left hA
    exact ⟨halt_ne πA, hstop_ne πB hB, fun hA' ↦ absurd hA' hA,
      fun _ ↦ hstop_err πB, fun _ ↦ halt_err πA, fun hnB ↦ absurd hB hnB⟩

namespace CompetitiveHypothesisSpace

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {S_A S_B : Type*}
  [MeasurableSpace S_A] [MeasurableSpace S_B]
  (H : CompetitiveHypothesisSpace Ω S_A S_B)

/-- At least one agent achieves `minProb ≤ β` at the synchronized stopping time `τ = min τ^A τ^B`
whenever `H.systemStoppingTime β ω ≠ ⊤`. -/
theorem initiator_minProb_le_of_systemStoppingTime_ne_top {β : ℝ} {ω : Ω}
    (hfin : H.systemStoppingTime β ω ≠ ⊤) :
    (H.localBelief Agent.A (H.systemStoppingTime β ω).untopA ω).minProb ≤ β ∨
      (H.localBelief Agent.B (H.systemStoppingTime β ω).untopA ω).minProb ≤ β := by
  rcases le_total (H.agentStoppingTime Agent.A β ω) (H.agentStoppingTime Agent.B β ω) with
    hle | hle
  · have hsys : H.systemStoppingTime β ω = H.agentStoppingTime Agent.A β ω := by
      rw [systemStoppingTime_def, min_eq_left hle]
    rw [hsys]
    exact Or.inl (H.stoppedValue_agentStoppingTime_le Agent.A (hsys ▸ hfin))
  · have hsys : H.systemStoppingTime β ω = H.agentStoppingTime Agent.B β ω := by
      rw [systemStoppingTime_def, min_eq_right hle]
    rw [hsys]
    exact Or.inr (H.stoppedValue_agentStoppingTime_le Agent.B (hsys ▸ hfin))

/-- **Proposition 3 (source label `prop:prob-error`, lines 473--480)**:
for every desired error bound $\beta > 0$, for $\mathbb{P}$-almost every sample path $\omega \in
\Omega$, the competitive system terminates at a finite synchronized stopping time $n =
\tau(\omega) \in \mathbb{N}$ (`1 ≤ n`), and the agent initiating the stopping achieves conditional
probability of error $\le \beta$ while the counterpart agent achieves conditional probability of
error $\le 1/2$ (with both achieving $\le \beta$ when both reach $\beta$ simultaneously). -/
theorem proposition4_error_bounds (i₀ : Agent)
    (hId : IsAsymptoticallyIdentifiable H.P (H.filtration i₀) H.event1)
    {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ ω ∂H.P,
      let τ := H.systemStoppingTime β ω
      let n := τ.untopA
      let πA := H.localBelief Agent.A n ω
      let πB := H.localBelief Agent.B n ω
      let d := sbhtTerminalDecisions πA πB β
      τ ≠ ⊤ ∧
      1 ≤ n ∧
      d.1 ≠ Decision.continue ∧
      d.2 ≠ Decision.continue ∧
      (πA.minProb ≤ β ∨ πB.minProb ≤ β) ∧
      (πA.minProb ≤ β → fusedErrorProb d.1 πA ≤ β) ∧
      (πB.minProb ≤ β → fusedErrorProb d.2 πB ≤ β) ∧
      (πA.minProb ≤ β → ¬ πB.minProb ≤ β → fusedErrorProb d.2 πB ≤ 1 / 2) ∧
      (πB.minProb ≤ β → ¬ πA.minProb ≤ β → fusedErrorProb d.1 πA ≤ 1 / 2) ∧
      (β ≤ 1 / 2 → fusedErrorProb d.1 πA ≤ 1 / 2 ∧ fusedErrorProb d.2 πB ≤ 1 / 2) := by
  filter_upwards [H.systemStoppingTime_ae_ne_top i₀ hId hβ] with ω hfin
  dsimp only
  set n := (H.systemStoppingTime β ω).untopA
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hnk : n = k := by simp only [n]; rw [← hk]; rfl
  have hn1 : 1 ≤ n := by
    have h1 := H.one_le_systemStoppingTime β ω
    rw [← hk] at h1
    exact hnk ▸ WithTop.coe_le_coe.mp h1
  have hinit := H.initiator_minProb_le_of_systemStoppingTime_ne_top hfin
  obtain ⟨hd1, hd2, ha1, hb1, ha2, hb2⟩ :=
    sbhtTerminalDecisions_spec hβ.le hinit
  refine ⟨hfin, hn1, hd1, hd2, hinit, ha1, hb1, fun _ ↦ hb2, fun _ ↦ ha2, fun hhalf ↦ ⟨?_, ?_⟩⟩
  · by_cases hA : (H.localBelief Agent.A n ω).minProb ≤ β
    · exact (ha1 hA).trans hhalf
    · exact ha2 hA
  · by_cases hB : (H.localBelief Agent.B n ω).minProb ≤ β
    · exact (hb1 hB).trans hhalf
    · exact hb2 hB

/-- True unconditional Bayes error bound under $\mathbb{P}$ at agent $i$'s stopping time
$\tau^i = H.\mathrm{agentStoppingTime}\, i\, \beta$:
$$\mathbb{P}\bigl(D^i_{\tau^i} \ne \theta\bigr) \le \beta.$$ -/
theorem proposition4_true_error_le (i : Agent)
    (hId : IsAsymptoticallyIdentifiable H.P (H.filtration i) H.event1)
    {β : ℝ} (hβ : 0 < β) :
    H.P.real {ω |
      stoppingAgentDecision β (H.localBelief i (H.agentStoppingTime i β ω).untopA ω) ≠
        Decision.stop (H.theta ω)} ≤ β := by
  let τ := H.agentStoppingTime i β
  have hτ_stop : IsStoppingTime (H.filtration i) τ := H.isStoppingTime_agentStoppingTime i β
  have hτ_fin : ∀ᵐ ω ∂H.P, τ ω ≠ ⊤ := H.agentStoppingTime_ae_ne_top i hId hβ
  let errSet : Set Ω := {ω |
    stoppingAgentDecision β (H.localBelief i (τ ω).untopA ω) ≠ Decision.stop (H.theta ω)}
  have hslice_le : ∀ n : ℕ,
      H.P (errSet ∩ {ω | τ ω = n}) ≤ ENNReal.ofReal β * H.P {ω | τ ω = n} := by
    intro n
    let En : Set Ω := {ω | τ ω = n}
    have hEn_meas : MeasurableSet[H.filtration i n] En := hτ_stop.measurableSet_eq n
    let b0 : Ω → ℝ := fun ω ↦ (H.localBelief i n ω).prob State.theta0
    let b1 : Ω → ℝ := fun ω ↦ (H.localBelief i n ω).prob State.theta1
    have hb0_sm : StronglyMeasurable[H.filtration i n] b0 :=
      H.stronglyMeasurable_localBelief_prob i n State.theta0
    have hb1_sm : StronglyMeasurable[H.filtration i n] b1 :=
      H.stronglyMeasurable_localBelief_prob i n State.theta1
    let Fn1 : Set Ω := En ∩ {ω | b0 ω ≤ β}
    let Fn0 : Set Ω := (En \ Fn1) ∩ {ω | b1 ω ≤ β}
    have hFn1_meas : MeasurableSet[H.filtration i n] Fn1 :=
      hEn_meas.inter (hb0_sm.measurable measurableSet_Iic)
    have hFn0_meas : MeasurableSet[H.filtration i n] Fn0 :=
      (hEn_meas.diff hFn1_meas).inter (hb1_sm.measurable measurableSet_Iic)
    have hFn_sub : En ⊆ Fn1 ∪ Fn0 := by
      intro ω hω
      have hfin_ω : τ ω ≠ ⊤ := fun htop ↦ by
        change τ ω = n at hω
        rw [htop] at hω
        exact WithTop.top_ne_coe hω
      have hmin := H.stoppedValue_agentStoppingTime_le i hfin_ω
      have huntop : (τ ω).untopA = n := by
        rw [show τ ω = (n : WithTop ℕ) from hω]
        rfl
      rw [huntop, BinaryBelief.minProb_def, min_le_iff] at hmin
      by_cases h0 : b0 ω ≤ β
      · exact Or.inl ⟨hω, h0⟩
      · exact Or.inr ⟨⟨hω, fun hmem ↦ h0 hmem.2⟩, hmin.resolve_left h0⟩
    have h_on_Fn1 : H.P (errSet ∩ Fn1) ≤ ENNReal.ofReal β * H.P Fn1 := by
      have hsub1 : errSet ∩ Fn1 ⊆ Fn1 ∩ H.event0 := by
        intro ω ⟨herr_ω, hFn1_ω⟩
        refine ⟨hFn1_ω, ?_⟩
        have huntop : (τ ω).untopA = n := by
          rw [show τ ω = (n : WithTop ℕ) from hFn1_ω.1]
          rfl
        have hdec : stoppingAgentDecision β (H.localBelief i (τ ω).untopA ω) =
            Decision.stop State.theta1 := by
          rw [huntop, stoppingAgentDecision_def, decisionPolicy_eq_stop_theta1_iff]
          exact hFn1_ω.2
        simp only [errSet, Set.mem_ofPred_eq, hdec, ne_eq, Decision.stop.injEq] at herr_ω
        change H.theta ω = State.theta0
        cases hth : H.theta ω
        · rfl
        · exact absurd hth.symm herr_ω
      have hint_eq : ∫ ω in Fn1, H.posterior0 i n ω ∂H.P =
          (H.P (Fn1 ∩ H.event0)).toReal := by
        have hce := setIntegral_condExp (μ := H.P) ((H.filtration i).le n)
          ((integrable_const (1 : ℝ)).indicator H.measurableSet_event0) hFn1_meas
        have hpost_eq : (fun ω ↦ H.posterior0 i n ω) =
            H.P[H.event0.indicator (fun _ ↦ (1 : ℝ)) | H.filtration i n] := by
          ext ω; rw [H.posterior0_def, posteriorProb_def]
        rw [hpost_eq, hce, ← integral_indicator ((H.filtration i).le n Fn1 hFn1_meas),
          Set.indicator_indicator,
          show (Fn1 ∩ H.event0).indicator (fun _ ↦ (1 : ℝ)) =
            (Fn1 ∩ H.event0).indicator 1 from rfl,
          integral_indicator_one (((H.filtration i).le n Fn1 hFn1_meas).inter
            H.measurableSet_event0), measureReal_def]
      have hint_le : ∫ ω in Fn1, H.posterior0 i n ω ∂H.P ≤ β * (H.P Fn1).toReal := by
        have hae_le : ∀ᵐ ω ∂H.P.restrict Fn1, H.posterior0 i n ω ≤ β := by
          rw [ae_restrict_iff' ((H.filtration i).le n Fn1 hFn1_meas)]
          filter_upwards [(H.localBelief_ae_eq i n).2] with ω hω hmem
          rw [← hω]
          exact hmem.2
        have hint1 : IntegrableOn (H.posterior0 i n) Fn1 H.P :=
          (integrable_posteriorProb H.P (H.filtration i) H.event0 n).integrableOn
        have hint2 : IntegrableOn (fun _ : Ω ↦ β) Fn1 H.P := integrableOn_const
        have hmono := setIntegral_mono_ae_restrict hint1 hint2 hae_le
        rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def] at hmono
        exact hmono
      have hreal_le : (H.P (errSet ∩ Fn1)).toReal ≤ β * (H.P Fn1).toReal :=
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub1)).trans
          (hint_eq ▸ hint_le)
      rw [← ENNReal.ofReal_toReal (measure_ne_top H.P (errSet ∩ Fn1)),
        ← ENNReal.ofReal_toReal (measure_ne_top H.P Fn1), ← ENNReal.ofReal_mul hβ.le]
      exact ENNReal.ofReal_le_ofReal hreal_le
    have h_on_Fn0 : H.P (errSet ∩ Fn0) ≤ ENNReal.ofReal β * H.P Fn0 := by
      have hsub0 : errSet ∩ Fn0 ⊆ Fn0 ∩ H.event1 := by
        intro ω ⟨herr_ω, hFn0_ω⟩
        refine ⟨hFn0_ω, ?_⟩
        have huntop : (τ ω).untopA = n := by
          rw [show τ ω = (n : WithTop ℕ) from hFn0_ω.1.1]
          rfl
        have hnot0 : ¬ (H.localBelief i n ω).prob State.theta0 ≤ β := fun hle ↦
          hFn0_ω.1.2 ⟨hFn0_ω.1.1, hle⟩
        have hb1_le : (H.localBelief i n ω).prob State.theta1 ≤ β := hFn0_ω.2
        have hdec : stoppingAgentDecision β (H.localBelief i (τ ω).untopA ω) =
            Decision.stop State.theta0 := by
          rw [huntop, stoppingAgentDecision_def, decisionPolicy_def]
          split_ifs
          rfl
        simp only [errSet, Set.mem_ofPred_eq, hdec, ne_eq, Decision.stop.injEq] at herr_ω
        change H.theta ω = State.theta1
        cases hth : H.theta ω
        · exact absurd hth.symm herr_ω
        · rfl
      have hint_eq : ∫ ω in Fn0, H.posterior1 i n ω ∂H.P =
          (H.P (Fn0 ∩ H.event1)).toReal := by
        have hce := setIntegral_condExp (μ := H.P) ((H.filtration i).le n)
          ((integrable_const (1 : ℝ)).indicator H.measurableSet_event1) hFn0_meas
        have hpost_eq : (fun ω ↦ H.posterior1 i n ω) =
            H.P[H.event1.indicator (fun _ ↦ (1 : ℝ)) | H.filtration i n] := by
          ext ω; rw [H.posterior1_def, posteriorProb_def]
        rw [hpost_eq, hce, ← integral_indicator ((H.filtration i).le n Fn0 hFn0_meas),
          Set.indicator_indicator,
          show (Fn0 ∩ H.event1).indicator (fun _ ↦ (1 : ℝ)) =
            (Fn0 ∩ H.event1).indicator 1 from rfl,
          integral_indicator_one (((H.filtration i).le n Fn0 hFn0_meas).inter
            H.measurableSet_event1), measureReal_def]
      have hint_le : ∫ ω in Fn0, H.posterior1 i n ω ∂H.P ≤ β * (H.P Fn0).toReal := by
        have hae_le : ∀ᵐ ω ∂H.P.restrict Fn0, H.posterior1 i n ω ≤ β := by
          rw [ae_restrict_iff' ((H.filtration i).le n Fn0 hFn0_meas)]
          filter_upwards [(H.localBelief_ae_eq i n).1] with ω hω hmem
          rw [← hω]
          exact hmem.2
        have hint1 : IntegrableOn (H.posterior1 i n) Fn0 H.P :=
          (integrable_posteriorProb H.P (H.filtration i) H.event1 n).integrableOn
        have hint2 : IntegrableOn (fun _ : Ω ↦ β) Fn0 H.P := integrableOn_const
        have hmono := setIntegral_mono_ae_restrict hint1 hint2 hae_le
        rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def] at hmono
        exact hmono
      have hreal_le : (H.P (errSet ∩ Fn0)).toReal ≤ β * (H.P Fn0).toReal :=
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub0)).trans
          (hint_eq ▸ hint_le)
      rw [← ENNReal.ofReal_toReal (measure_ne_top H.P (errSet ∩ Fn0)),
        ← ENNReal.ofReal_toReal (measure_ne_top H.P Fn0), ← ENNReal.ofReal_mul hβ.le]
      exact ENNReal.ofReal_le_ofReal hreal_le
    have hdisj : Disjoint Fn1 Fn0 := by
      rw [Set.disjoint_left]
      intro ω h1 h0
      exact h0.1.2 h1
    have hEn_eq : En = Fn1 ∪ Fn0 := by
      refine Set.Subset.antisymm hFn_sub (Set.union_subset ?_ ?_)
      · exact fun ω h ↦ h.1
      · exact fun ω h ↦ h.1.1
    calc H.P (errSet ∩ En)
        = H.P ((errSet ∩ Fn1) ∪ (errSet ∩ Fn0)) := by rw [hEn_eq, Set.inter_union_distrib_left]
      _ ≤ H.P (errSet ∩ Fn1) + H.P (errSet ∩ Fn0) := measure_union_le _ _
      _ ≤ ENNReal.ofReal β * H.P Fn1 + ENNReal.ofReal β * H.P Fn0 :=
          add_le_add h_on_Fn1 h_on_Fn0
      _ = ENNReal.ofReal β * (H.P Fn1 + H.P Fn0) := by ring
      _ = ENNReal.ofReal β * H.P En := by
          rw [← measure_union hdisj ((H.filtration i).le n Fn0 hFn0_meas), ← hEn_eq]
  have hcover : H.P errSet ≤ ∑' n : ℕ, H.P (errSet ∩ {ω | τ ω = n}) := by
    have hae_sub : errSet ≤ᵐ[H.P] ⋃ n : ℕ, (errSet ∩ {ω | τ ω = n}) := by
      filter_upwards [hτ_fin] with ω hfin_ω herr_ω
      lift τ ω to ℕ using hfin_ω with n hn
      exact Set.mem_iUnion.mpr ⟨n, herr_ω, hn.symm⟩
    exact (measure_mono_ae hae_sub).trans (measure_iUnion_le _)
  have hdisj_all : Pairwise (fun n m : ℕ ↦ Disjoint ({ω | τ ω = n} : Set Ω) {ω | τ ω = m}) := by
    intro n m hnm
    rw [Set.disjoint_left]
    intro ω hn hm
    have h1 : (n : WithTop ℕ) = τ ω := hn.symm
    have h2 : (m : WithTop ℕ) = τ ω := hm.symm
    exact hnm (WithTop.coe_injective (h1.trans h2.symm))
  have hmeas_all : ∀ n : ℕ, MeasurableSet ({ω | τ ω = n} : Set Ω) := fun n ↦
    (H.filtration i).le n _ (hτ_stop.measurableSet_eq n)
  have hsum_eq : (∑' n : ℕ, H.P {ω | τ ω = n}) = H.P (⋃ n : ℕ, {ω | τ ω = n}) :=
    (measure_iUnion hdisj_all hmeas_all).symm
  have hP_le : H.P errSet ≤ ENNReal.ofReal β :=
    calc H.P errSet
        ≤ ∑' n : ℕ, H.P (errSet ∩ {ω | τ ω = n}) := hcover
      _ ≤ ∑' n : ℕ, ENNReal.ofReal β * H.P {ω | τ ω = n} :=
          tsum_le_tsum hslice_le
      _ = ENNReal.ofReal β * ∑' n : ℕ, H.P {ω | τ ω = n} := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal β * H.P (⋃ n : ℕ, {ω | τ ω = n}) := by rw [hsum_eq]
      _ ≤ ENNReal.ofReal β * H.P Set.univ :=
          mul_le_mul_of_nonneg_left (measure_mono (Set.subset_univ _)) zero_le
      _ = ENNReal.ofReal β := by rw [measure_univ, mul_one]
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le).trans_eq (ENNReal.toReal_ofReal hβ.le)

/-- Synchronized stopping-time true Bayes risk bound: the probability that agent $i$ initiates
stopping ($\tau(\omega) = \tau^i(\omega) < \infty$) and declares an incorrect state is at most
$\beta$. -/
theorem proposition4_synchronized_true_error_le (i : Agent)
    (hId : IsAsymptoticallyIdentifiable H.P (H.filtration i) H.event1)
    {β : ℝ} (hβ : 0 < β) :
    H.P.real {ω |
      H.systemStoppingTime β ω ≠ ⊤ ∧
      H.systemStoppingTime β ω = H.agentStoppingTime i β ω ∧
      let n := (H.systemStoppingTime β ω).untopA
      let d := sbhtTerminalDecisions (H.localBelief Agent.A n ω) (H.localBelief Agent.B n ω) β
      (match i with | Agent.A => d.1 | Agent.B => d.2) ≠ Decision.stop (H.theta ω)} ≤ β := by
  refine (measureReal_mono ?_ (measure_ne_top H.P _)).trans (H.proposition4_true_error_le i hId hβ)
  intro ω ⟨hfin, heq, herr⟩
  simp only [Set.mem_ofPred_eq] at herr ⊢
  have hfin_i : H.agentStoppingTime i β ω ≠ ⊤ := heq ▸ hfin
  have hmin := H.stoppedValue_agentStoppingTime_le i hfin_i
  have huntop : (H.systemStoppingTime β ω).untopA = (H.agentStoppingTime i β ω).untopA :=
    congrArg WithTop.untopA heq
  rw [huntop] at herr
  cases i
  · have hminA : (H.localBelief Agent.A (H.agentStoppingTime Agent.A β ω).untopA ω).minProb ≤ β :=
      hmin
    have hd1 : (sbhtTerminalDecisions
        (H.localBelief Agent.A (H.agentStoppingTime Agent.A β ω).untopA ω)
        (H.localBelief Agent.B (H.agentStoppingTime Agent.A β ω).untopA ω) β).1 =
        stoppingAgentDecision β
          (H.localBelief Agent.A (H.agentStoppingTime Agent.A β ω).untopA ω) := by
      rw [sbhtTerminalDecisions_def]
      split_ifs <;> rfl
    rwa [hd1] at herr
  · have hminB : (H.localBelief Agent.B (H.agentStoppingTime Agent.B β ω).untopA ω).minProb ≤ β :=
      hmin
    have hd2 : (sbhtTerminalDecisions
        (H.localBelief Agent.A (H.agentStoppingTime Agent.B β ω).untopA ω)
        (H.localBelief Agent.B (H.agentStoppingTime Agent.B β ω).untopA ω) β).2 =
        stoppingAgentDecision β
          (H.localBelief Agent.B (H.agentStoppingTime Agent.B β ω).untopA ω) := by
      rw [sbhtTerminalDecisions_def]
      split_ifs with h1 h2
      · rfl
      · exact absurd hminB (fun h ↦ h1 ⟨h2, h⟩)
      · rfl
    rwa [hd2] at herr

end CompetitiveHypothesisSpace

end Proposition4

/-! ### Stopping-time advantage of information sharing (Remark 2, lines 485--488) -/

section Remark2

namespace CompetitiveHypothesisSpace

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {S_A S_B : Type*}
  [MeasurableSpace S_A] [MeasurableSpace S_B]
  (H : CompetitiveHypothesisSpace Ω S_A S_B)

/-- **Remark 2 (lines 485--488), pathwise bound**:
for every sample path $\omega \in \Omega$, the synchronized stopping time $\tau(\omega) =
\min(\tau^{\mathsf{A}}(\omega), \tau^{\mathsf{B}}(\omega))$ is less than or equal to each
agent's individual stopping time $\tau^i(\omega)$. -/
theorem remark2_stopping_time_le (i : Agent) (β : ℝ) (ω : Ω) :
    H.systemStoppingTime β ω ≤ H.agentStoppingTime i β ω := by
  rw [systemStoppingTime_def]
  cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- **Remark 2 (lines 485--488), extended-real expectation bound**:
$$\mathbb{E}_{\mathbb{P}}[\tau] \le \mathbb{E}_{\mathbb{P}}[\tau^i] \quad \text{in }
\mathbb{R}_{\ge 0}^\infty.$$ -/
theorem remark2_lintegral_stopping_time_le (i : Agent) (β : ℝ) :
    ∫⁻ ω, ENat.toENNReal (H.systemStoppingTime β ω) ∂H.P ≤
      ∫⁻ ω, ENat.toENNReal (H.agentStoppingTime i β ω) ∂H.P := by
  refine lintegral_mono fun ω ↦ ?_
  have hle := H.remark2_stopping_time_le i β ω
  rcases eq_or_ne (H.agentStoppingTime i β ω) ⊤ with htop | hne
  · rw [htop]
    exact le_top
  · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
    have hne_sys : H.systemStoppingTime β ω ≠ ⊤ :=
      ne_top_of_le_ne_top (hm ▸ WithTop.coe_ne_top) hle
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne_sys
    have hkm : k ≤ m := WithTop.coe_le_coe.mp (hk ▸ hm ▸ hle)
    rw [← hk, ← hm]
    exact Nat.cast_le.mpr hkm

/-- **Remark 2 (lines 485--488), Bochner real expectation bound**:
whenever agent $i$'s individual stopping time has finite real expectation, so does the
synchronized stopping time $\tau = \min(\tau^{\mathsf{A}}, \tau^{\mathsf{B}})$, and
$\mathbb{E}_{\mathbb{P}}[\tau] \le \mathbb{E}_{\mathbb{P}}[\tau^i]$. -/
theorem remark2_expected_stopping_time_le (i : Agent) (β : ℝ)
    (hfin : ∀ᵐ ω ∂H.P, H.agentStoppingTime i β ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ ((H.agentStoppingTime i β ω).untopA : ℝ)) H.P) :
    Integrable (fun ω ↦ ((H.systemStoppingTime β ω).untopA : ℝ)) H.P ∧
    ∫ ω, ((H.systemStoppingTime β ω).untopA : ℝ) ∂H.P ≤
      ∫ ω, ((H.agentStoppingTime i β ω).untopA : ℝ) ∂H.P := by
  have hsys_stop : IsStoppingTime (H.filtration Agent.A ⊔ H.filtration Agent.B)
      (H.systemStoppingTime β) := fun n ↦ by
    convert ((le_sup_left : H.filtration Agent.A n ≤
        (H.filtration Agent.A ⊔ H.filtration Agent.B) n)
      _ (H.isStoppingTime_agentStoppingTime Agent.A β n)).union
      ((le_sup_right : H.filtration Agent.B n ≤
        (H.filtration Agent.A ⊔ H.filtration Agent.B) n)
      _ (H.isStoppingTime_agentStoppingTime Agent.B β n)) using 1
    ext ω
    simp [CompetitiveHypothesisSpace.systemStoppingTime_def, min_le_iff]
  have hsys_meas : Measurable (H.systemStoppingTime β) :=
    hsys_stop.measurable.mono hsys_stop.measurableSpace_le le_rfl
  have hae_le : ∀ᵐ ω ∂H.P,
      ((H.systemStoppingTime β ω).untopA : ℝ) ≤ ((H.agentStoppingTime i β ω).untopA : ℝ) := by
    filter_upwards [hfin] with ω hω
    have hle := H.remark2_stopping_time_le i β ω
    lift H.agentStoppingTime i β ω to ℕ using hω with m hm
    have hne_sys : H.systemStoppingTime β ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
    lift H.systemStoppingTime β ω to ℕ using hne_sys with k hk
    have hkm : k ≤ m := WithTop.coe_le_coe.mp hle
    exact_mod_cast hkm
  have hsys_int : Integrable (fun ω ↦ ((H.systemStoppingTime β ω).untopA : ℝ)) H.P := by
    refine hint.mono' (measurable_from_nat.comp hsys_meas.untopA).aestronglyMeasurable ?_
    filter_upwards [hae_le] with ω hω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hω
  exact ⟨hsys_int, integral_mono_ae hsys_int hint hae_le⟩

end CompetitiveHypothesisSpace

end Remark2

end Papers.arxiv_2504_02743
