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

public import PaperLib.Statistics.Bayesian.SequentialPosterior
public import Mathlib.Probability.ConditionalExpectation
public import Papers.arxiv_2504_02743.Defs

/-!
# Measure-Theoretic Two-Agent Competitive Hypothesis Testing Spaces

This module formalizes the measure-theoretic probability space, local observation filtrations,
sequential Bayesian posterior processes, and randomized signaling conditional probabilities from
Section II-A, Section II-B, and Section III-A of Aneesh Raghavan, M. Umar B. Niazi, and Karl H.
Johansson, *"Sequential Binary Hypothesis Testing with Competing Agents under Information
Asymmetry"* (`arXiv:2504.02743v1`, `main-cdc2025.tex`):

1. **Competitive hypothesis space**: `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace` on a
   probability space $(\Omega, \mathcal{F}, \mathbb{P})$ equipped with binary state
   $\theta : \Omega \to \Theta$, private observation sequences
   $\{Y^{\mathsf{A}}_n\}_{n \in \mathbb{N}}$, $\{Y^{\mathsf{B}}_n\}_{n \in \mathbb{N}}$, and
   signaling coin tosses $\{Z^{\mathsf{A}}_n\}_{n \in \mathbb{N}}$,
   $\{Z^{\mathsf{B}}_n\}_{n \in \mathbb{N}}$.
2. **Local Bayesian posterior beliefs**: `CompetitiveHypothesisSpace.filtration`,
   `CompetitiveHypothesisSpace.posterior1`, `CompetitiveHypothesisSpace.posterior0`,
   `CompetitiveHypothesisSpace.localBelief`, and `CompetitiveHypothesisSpace.localBelief_ae_eq`
   bridging to `ProbabilityTheory.posteriorProb`.
3. **Measure-theoretic signaling distribution**:
   `CompetitiveHypothesisSpace.inducedSignaledBelief_eq_condProb`, proving that independent
   Bernoulli signaling with truthfulness $\alpha \in [0, 1]$ induces conditional state
   probabilities $\alpha \pi^i_n(\theta^k) + (1 - \alpha) \pi^i_n(\theta^{\sim k})$
   $\mathbb{P}$-almost everywhere (Eq. (1), lines 313--320).

## Main declarations

- `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace`
- `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.event1`,
  `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.event0`,
  `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.filtration`,
  `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.coin`
- `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.posterior1`,
  `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.posterior0`,
  `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.localBelief`,
  `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.localBelief_ae_eq`
- `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.inducedSignaledBelief_eq_condProb`

## Source correspondence

Corresponds to `main-cdc2025.tex`, Section II-A (`Setup`,
lines 133--156), Section II-B (`Belief Signaling and Decision Policies`, lines 166--203), and
Section III-A (`Optimal Signaling`, lines 312--321).
-/

public section

namespace Papers.arxiv_2504_02743

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

/-- Measure-theoretic two-agent sequential binary hypothesis testing space
$(\Omega, \mathcal{F}, \mathbb{P}, \theta, \{Y^{\mathsf{A}}_n\}, \{Y^{\mathsf{B}}_n\},
\{Z^{\mathsf{A}}_n\}, \{Z^{\mathsf{B}}_n\})$ as formulated in Section II-A and II-B of
`arXiv:2504.02743v1`. Iteration $n \in \mathbb{N}$ corresponds to observing the $n$-element prefix
$(Y^i_0, \dots, Y^i_{n-1})$. -/
structure CompetitiveHypothesisSpace (Ω : Type*) [MeasurableSpace Ω]
    (S_A S_B : Type*) [MeasurableSpace S_A] [MeasurableSpace S_B] where
  /-- Underlying probability measure $\mathbb{P}$. -/
  P : Measure Ω
  /-- Proof that $\mathbb{P}$ is a probability measure. -/
  isProb : IsProbabilityMeasure P
  /-- Fixed true state of nature $\theta : \Omega \to \Theta$. -/
  theta : Ω → State
  /-- Measurability of $\theta$. -/
  measTheta : Measurable theta
  /-- Private observation sequence $\{Y^{\mathsf{A}}_n\}_{n \in \mathbb{N}}$ of agent
  $\mathsf{A}$. -/
  obsA : ℕ → Ω → S_A
  /-- Measurability of agent $\mathsf{A}$'s observations. -/
  measObsA : ∀ n, Measurable (obsA n)
  /-- Private observation sequence $\{Y^{\mathsf{B}}_n\}_{n \in \mathbb{N}}$ of agent
  $\mathsf{B}$. -/
  obsB : ℕ → Ω → S_B
  /-- Measurability of agent $\mathsf{B}$'s observations. -/
  measObsB : ∀ n, Measurable (obsB n)
  /-- Signaling coin toss process $\{Z^{\mathsf{A}}_n\}_{n \in \mathbb{N}}$ (`true` = Heads). -/
  coinA : ℕ → Ω → Bool
  /-- Measurability of agent $\mathsf{A}$'s coin tosses. -/
  measCoinA : ∀ n, Measurable (coinA n)
  /-- Signaling coin toss process $\{Z^{\mathsf{B}}_n\}_{n \in \mathbb{N}}$ (`true` = Heads). -/
  coinB : ℕ → Ω → Bool
  /-- Measurability of agent $\mathsf{B}$'s coin tosses. -/
  measCoinB : ∀ n, Measurable (coinB n)
  /-- Non-degenerate prior $\mathbb{P}(\theta = \theta^0) > 0$. -/
  priorPos0 : P {ω | theta ω = State.theta0} ≠ 0
  /-- Non-degenerate prior $\mathbb{P}(\theta = \theta^1) > 0$. -/
  priorPos1 : P {ω | theta ω = State.theta1} ≠ 0

namespace CompetitiveHypothesisSpace

section BasicAPI

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {S_A S_B : Type*}
  [MeasurableSpace S_A] [MeasurableSpace S_B]
  (H : CompetitiveHypothesisSpace Ω S_A S_B)

instance instIsProbabilityMeasure : IsProbabilityMeasure H.P := H.isProb

/-- Event $\{\theta = \theta^1\} \subseteq \Omega$. -/
@[expose] def event1 : Set Ω := {ω | H.theta ω = State.theta1}

theorem event1_def : H.event1 = {ω | H.theta ω = State.theta1} := rfl

/-- Event $\{\theta = \theta^0\} \subseteq \Omega$. -/
@[expose] def event0 : Set Ω := {ω | H.theta ω = State.theta0}

theorem event0_def : H.event0 = {ω | H.theta ω = State.theta0} := rfl

theorem measurableSet_event1 : MeasurableSet H.event1 :=
  H.measTheta (measurableSet_singleton State.theta1)

theorem measurableSet_event0 : MeasurableSet H.event0 :=
  H.measTheta (measurableSet_singleton State.theta0)

@[simp] theorem event0_eq_compl_event1 : H.event0 = H.event1ᶜ := by
  ext ω
  simp only [event0_def, event1_def, Set.mem_compl_iff, Set.mem_ofPred_eq]
  cases H.theta ω <;> simp

theorem event1_eq_compl_event0 : H.event1 = H.event0ᶜ := by
  rw [event0_eq_compl_event1, compl_compl]

theorem event1_ne_zero : H.P H.event1 ≠ 0 := H.priorPos1

theorem event0_ne_zero : H.P H.event0 ≠ 0 := H.priorPos0

/-- Private observation filtration $\mathcal{F}^i_n = \sigma(Y^i_0, \dots, Y^i_{n-1})$ of agent
$i \in \{\mathsf{A}, \mathsf{B}\}$. -/
@[expose] def filtration : Agent → Filtration ℕ mΩ
  | Agent.A => prefixFiltration H.obsA H.measObsA
  | Agent.B => prefixFiltration H.obsB H.measObsB

@[simp, grind =] theorem filtration_A :
    H.filtration Agent.A = prefixFiltration H.obsA H.measObsA := rfl

@[simp, grind =] theorem filtration_B :
    H.filtration Agent.B = prefixFiltration H.obsB H.measObsB := rfl

/-- Signaling coin toss process $\{Z^i_n\}_{n \in \mathbb{N}}$ of agent
$i \in \{\mathsf{A}, \mathsf{B}\}$. -/
@[expose] def coin : Agent → ℕ → Ω → Bool
  | Agent.A => H.coinA
  | Agent.B => H.coinB

@[simp, grind =] theorem coin_A : H.coin Agent.A = H.coinA := rfl

@[simp, grind =] theorem coin_B : H.coin Agent.B = H.coinB := rfl

theorem measCoin (i : Agent) (n : ℕ) : Measurable (H.coin i n) := by
  cases i <;> [exact H.measCoinA n; exact H.measCoinB n]

/-- Real-valued sequential Bayesian posterior $\mathbb{P}(\theta = \theta^1 \mid \mathcal{F}^i_n)$
for agent $i \in \{\mathsf{A}, \mathsf{B}\}$ at iteration $n$. -/
@[expose] noncomputable def posterior1 (i : Agent) (n : ℕ) (ω : Ω) : ℝ :=
  posteriorProb H.P (H.filtration i) H.event1 n ω

theorem posterior1_def (i : Agent) (n : ℕ) (ω : Ω) :
    H.posterior1 i n ω = posteriorProb H.P (H.filtration i) H.event1 n ω := rfl

/-- Real-valued sequential Bayesian posterior $\mathbb{P}(\theta = \theta^0 \mid \mathcal{F}^i_n)$
for agent $i \in \{\mathsf{A}, \mathsf{B}\}$ at iteration $n$. -/
@[expose] noncomputable def posterior0 (i : Agent) (n : ℕ) (ω : Ω) : ℝ :=
  posteriorProb H.P (H.filtration i) H.event0 n ω

theorem posterior0_def (i : Agent) (n : ℕ) (ω : Ω) :
    H.posterior0 i n ω = posteriorProb H.P (H.filtration i) H.event0 n ω := rfl

theorem stronglyMeasurable_posterior1 (i : Agent) (n : ℕ) :
    StronglyMeasurable[H.filtration i n] (H.posterior1 i n) :=
  stronglyMeasurable_posteriorProb H.P (H.filtration i) H.event1 n

theorem stronglyAdapted_posterior1 (i : Agent) :
    StronglyAdapted (H.filtration i) (H.posterior1 i) :=
  fun n ↦ H.stronglyMeasurable_posterior1 i n

theorem posterior0_ae_eq_one_sub_posterior1 (i : Agent) (n : ℕ) :
    H.posterior0 i n =ᵐ[H.P] fun ω ↦ 1 - H.posterior1 i n ω := by
  have hfn : H.posterior0 i n = posteriorProb H.P (H.filtration i) H.event1ᶜ n := by
    ext ω; rw [posterior0_def, event0_eq_compl_event1]
  rw [hfn]
  exact posteriorProb_compl_ae_eq H.P (H.filtration i) H.event1 H.measurableSet_event1 n

/-- Local Bayesian belief $\pi^i_n(\omega) \in \Delta(\Theta)$ of agent $i$ at iteration $n$. -/
@[expose] noncomputable def localBelief (i : Agent) (n : ℕ) (ω : Ω) : BinaryBelief :=
  BinaryBelief.clamped (H.posterior1 i n ω)

theorem localBelief_def (i : Agent) (n : ℕ) (ω : Ω) :
    H.localBelief i n ω = BinaryBelief.clamped (H.posterior1 i n ω) := rfl

@[simp] theorem localBelief_prob1 (i : Agent) (n : ℕ) (ω : Ω) :
    (H.localBelief i n ω).prob1 = max 0 (min 1 (H.posterior1 i n ω)) := rfl

theorem stronglyMeasurable_localBelief_prob (i : Agent) (n : ℕ) (k : State) :
    StronglyMeasurable[H.filtration i n] (fun ω ↦ (H.localBelief i n ω).prob k) := by
  have hm1 : Measurable[H.filtration i n] (fun ω ↦ (H.localBelief i n ω).prob1) := by
    simp only [localBelief_prob1]
    exact measurable_const.max
      (measurable_const.min (H.stronglyMeasurable_posterior1 i n).measurable)
  cases k
  · simp only [BinaryBelief.prob_theta0]
    exact (measurable_const.sub hm1).stronglyMeasurable
  · simp only [BinaryBelief.prob_theta1]
    exact hm1.stronglyMeasurable

/-- Almost-sure coincidence between `(H.localBelief i n ω).prob State.theta1` and
`H.posterior1 i n ω`, and between `(H.localBelief i n ω).prob State.theta0` and
`H.posterior0 i n ω`. -/
theorem localBelief_ae_eq (i : Agent) (n : ℕ) :
    (∀ᵐ ω ∂H.P, (H.localBelief i n ω).prob State.theta1 = H.posterior1 i n ω) ∧
      (∀ᵐ ω ∂H.P, (H.localBelief i n ω).prob State.theta0 = H.posterior0 i n ω) := by
  have hnn := ae_nonneg_posteriorProb H.P (H.filtration i) H.event1 n
  have hle := ae_le_one_posteriorProb H.P (H.filtration i) H.event1 H.measurableSet_event1 n
  have hcomp := H.posterior0_ae_eq_one_sub_posterior1 i n
  refine ⟨?_, ?_⟩
  · filter_upwards [hnn, hle] with ω h0 h1
    exact BinaryBelief.clamped_prob1_of_mem_Icc h0 h1
  · filter_upwards [hnn, hle, hcomp] with ω h0 h1 hc
    have h0' : 0 ≤ H.posterior1 i n ω := h0
    have h1' : H.posterior1 i n ω ≤ 1 := h1
    have hc' : H.posterior0 i n ω = 1 - H.posterior1 i n ω := hc
    rw [BinaryBelief.prob_theta0, localBelief_def, BinaryBelief.clamped_prob1_of_mem_Icc h0' h1',
      hc']

/-- **Measure-theoretic signaling distribution identity** (Eq. (1), lines 313--320):
when agent $i$'s coin toss $Z^i_n$ is independent of $\mathcal{F}^i_n \vee \sigma(\theta)$ with
$\mathbb{P}(Z^i_n = \mathrm{true}) = \alpha$, the conditional probability of state $\theta^k$
induced by $\tilde{\pi}^i_n$ equals
$\alpha \pi^i_n(\theta^k) + (1 - \alpha) \pi^i_n(\theta^{\sim k})$
$\mathbb{P}$-almost everywhere. -/
theorem inducedSignaledBelief_eq_condProb (i : Agent) (n : ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hcoin_prob : H.P.real {ω | H.coin i n ω = true} = α)
    (hcoin_indep : Indep
      (H.filtration i n ⊔ MeasurableSpace.comap H.theta inferInstance)
      (MeasurableSpace.comap (H.coin i n) inferInstance) H.P)
    (k : State) :
    H.P[({ω | H.coin i n ω = true ∧ H.theta ω = k} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) |
        H.filtration i n] +
      H.P[({ω | H.coin i n ω = false ∧ H.theta ω = k.other} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) |
        H.filtration i n] =ᵐ[H.P]
      fun ω ↦ (inducedSignaledBelief α hα0 hα1 (H.localBelief i n ω)).prob k := by
  set Z : Ω → Bool := H.coin i n
  have hmZ : Measurable Z := H.measCoin i n
  have hm₁_le : H.filtration i n ⊔ MeasurableSpace.comap H.theta inferInstance ≤ mΩ :=
    sup_le ((H.filtration i).le n) H.measTheta.comap_le
  have hm₂_le : MeasurableSpace.comap Z inferInstance ≤ mΩ := hmZ.comap_le
  have hle_m₁ : H.filtration i n ≤ H.filtration i n ⊔ MeasurableSpace.comap H.theta inferInstance :=
    le_sup_left
  have hZ_exp : ∀ (b : Bool) (p : ℝ), H.P.real {ω | Z ω = b} = p →
      H.P[({ω | Z ω = b} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) |
        H.filtration i n ⊔ MeasurableSpace.comap H.theta inferInstance] =ᵐ[H.P] fun _ ↦ p := by
    intro b p hprob
    have hind_b : StronglyMeasurable[MeasurableSpace.comap Z inferInstance]
        (fun ω ↦ ({ω' | Z ω' = b} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω) :=
      (@stronglyMeasurable_const Ω ℝ (MeasurableSpace.comap Z inferInstance) _ 1).indicator
        (comap_measurable Z (measurableSet_singleton b))
    refine (condExp_indep_eq hm₂_le hm₁_le hind_b hcoin_indep.symm).trans ?_
    rw [show ({ω' | Z ω' = b} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) =
        (Z ⁻¹' {b}).indicator 1 from rfl,
      integral_indicator_one (hmZ (measurableSet_singleton b)), ← hprob]
    rfl
  have hZ_false_prob : H.P.real {ω | Z ω = false} = 1 - α := by
    have hcomp : Z ⁻¹' {false} = (Z ⁻¹' {true})ᶜ := by ext ω; cases Z ω <;> simp
    change H.P.real (Z ⁻¹' {false}) = 1 - α
    rw [hcomp, probReal_compl_eq_one_sub (hmZ (measurableSet_singleton true))]
    exact congrArg (1 - ·) hcoin_prob
  have hterm : ∀ (b : Bool) (s : State) (p : ℝ),
      H.P[({ω | Z ω = b} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) |
        H.filtration i n ⊔ MeasurableSpace.comap H.theta inferInstance] =ᵐ[H.P] (fun _ ↦ p) →
      H.P[({ω | Z ω = b ∧ H.theta ω = s} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) |
        H.filtration i n] =ᵐ[H.P]
      fun ω ↦ p * posteriorProb H.P (H.filtration i) {ω' | H.theta ω' = s} n ω := by
    intro b s p hZb
    have hind_b : StronglyMeasurable[MeasurableSpace.comap Z inferInstance]
        (fun ω ↦ ({ω' | Z ω' = b} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω) :=
      (@stronglyMeasurable_const Ω ℝ (MeasurableSpace.comap Z inferInstance) _ 1).indicator
        (comap_measurable Z (measurableSet_singleton b))
    have htheta_sm :
        StronglyMeasurable[H.filtration i n ⊔ MeasurableSpace.comap H.theta inferInstance]
        (fun ω ↦ ({ω' | H.theta ω' = s} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω) :=
      (@stronglyMeasurable_const Ω ℝ
        (H.filtration i n ⊔ MeasurableSpace.comap H.theta inferInstance) _ 1).indicator
        ((le_sup_right : MeasurableSpace.comap H.theta inferInstance ≤
          H.filtration i n ⊔ MeasurableSpace.comap H.theta inferInstance) _
          (comap_measurable H.theta (measurableSet_singleton s)))
    have hint_b : Integrable
        (fun ω ↦ ({ω' | Z ω' = b} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω) H.P :=
      (integrable_const (1 : ℝ)).indicator (hmZ (measurableSet_singleton b))
    have hprod_int : Integrable
        (fun ω ↦ ({ω' | H.theta ω' = s} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω *
          ({ω' | Z ω' = b} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω) H.P := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
      · exact ((htheta_sm.mono hm₁_le).mul (hind_b.mono hm₂_le)).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        by_cases h1 : H.theta ω = s <;> by_cases h2 : Z ω = b <;> simp [h1, h2]
    have hfn : ({ω | Z ω = b ∧ H.theta ω = s} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) =
        (fun ω ↦ ({ω' | H.theta ω' = s} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω) *
          (fun ω ↦ ({ω' | Z ω' = b} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω) := by
      ext ω; by_cases h1 : H.theta ω = s <;> by_cases h2 : Z ω = b <;> simp [h1, h2]
    rw [hfn]
    refine (condExp_condExp_of_le hle_m₁ hm₁_le).symm.trans ?_
    have hmul := condExp_mul_of_stronglyMeasurable_left htheta_sm hprod_int hint_b
    have hcond :
        H.P[(fun ω ↦ ({ω' | H.theta ω' = s} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω) *
          (fun ω ↦ ({ω' | Z ω' = b} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω) |
          H.filtration i n ⊔ MeasurableSpace.comap H.theta inferInstance] =ᵐ[H.P]
        fun ω ↦ p * ({ω' | H.theta ω' = s} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω := by
      filter_upwards [hmul, hZb] with ω h1 h2
      simp only [Pi.mul_apply] at h1
      rw [h1, h2, mul_comm]
    exact (condExp_congr_ae hcond (m := H.filtration i n)).trans
      (condExp_smul p _ (H.filtration i n))
  have hterm1 := hterm true k α (hZ_exp true α hcoin_prob)
  have hterm2 := hterm false k.other (1 - α) (hZ_exp false (1 - α) hZ_false_prob)
  obtain ⟨hlb1, hlb0⟩ := H.localBelief_ae_eq i n
  filter_upwards [hterm1, hterm2, hlb1, hlb0] with ω h1 h2 hb1 hb0
  simp only [Pi.add_apply, inducedSignaledBelief_prob]
  rw [h1, h2]
  cases k
  · simp only [State.other_theta0, BinaryBelief.prob_theta0, BinaryBelief.prob_theta1]
    change α * H.posterior0 i n ω + (1 - α) * H.posterior1 i n ω =
      α * (1 - (H.localBelief i n ω).prob1) + (1 - α) * (H.localBelief i n ω).prob1
    have hb1' : (H.localBelief i n ω).prob1 = H.posterior1 i n ω := hb1
    have hb0' : 1 - (H.localBelief i n ω).prob1 = H.posterior0 i n ω := hb0
    rw [← hb0', ← hb1']
  · simp only [State.other_theta1, BinaryBelief.prob_theta1, BinaryBelief.prob_theta0]
    change α * H.posterior1 i n ω + (1 - α) * H.posterior0 i n ω =
      α * (H.localBelief i n ω).prob1 + (1 - α) * (1 - (H.localBelief i n ω).prob1)
    have hb1' : (H.localBelief i n ω).prob1 = H.posterior1 i n ω := hb1
    have hb0' : 1 - (H.localBelief i n ω).prob1 = H.posterior0 i n ω := hb0
    rw [← hb0', ← hb1']

end BasicAPI

end CompetitiveHypothesisSpace

end Papers.arxiv_2504_02743
