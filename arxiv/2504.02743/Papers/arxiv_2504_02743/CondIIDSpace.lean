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

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2504_02743.HypothesisSpace

/-!
# Conditionally I.I.D. Product Construction for Competitive Hypothesis Testing

This module constructs the canonical measure-theoretic probability space realizing a two-agent
conditionally i.i.d. sequential binary hypothesis testing experiment from Section II-A, II-B, and
Section IV of Aneesh Raghavan, M. Umar B. Niazi, and Karl H. Johansson, *"Sequential Binary
Hypothesis Testing with Competing Agents under Information Asymmetry"* (`arXiv:2504.02743v1`,
`main-cdc2025.tex`):

1. **Product experiment specification**: `Papers.arxiv_2504_02743.CondIIDHypothesisSpec`
   parameterizing finite observation alphabets $S_{\mathsf{A}}, S_{\mathsf{B}}$, positive state
   priors $(p_0, p_1)$, distinct state-conditional observation PMFs $f^i_0 \ne f^i_1$, and
   signaling truthfulness parameters $\alpha^{\mathsf{A}}, \alpha^{\mathsf{B}} \in [0, 1]$.
2. **Product measure realization**: `CondIIDHypothesisSpec.SampleOmega`,
   `CondIIDHypothesisSpec.condMeasureGivenState`, and `CondIIDHypothesisSpec.toSpace` yielding a
   `CompetitiveHypothesisSpace` with verified conditional distributions (`map_obsA_cond`,
   `map_obsB_cond`), conditional i.i.d. independence (`iIndepFun_obsA_cond`,
   `iIndepFun_obsB_cond`), coin-flip distributions (`coin_prob_toSpace`), and joint
   observation-state independence (`coin_indep_toSpace`).
3. **Asymptotic identifiability and discrete Bayes coincidence**:
   `CondIIDHypothesisSpec.isAsymptoticallyIdentifiable_toSpace` and
   `CondIIDHypothesisSpec.localBelief_toSpace_ae_eq_discretePosteriorProb`.

## Main declarations

- `Papers.arxiv_2504_02743.CondIIDHypothesisSpec`
- `Papers.arxiv_2504_02743.CondIIDHypothesisSpec.coinPMF`
- `Papers.arxiv_2504_02743.CondIIDHypothesisSpec.SampleOmega`
- `Papers.arxiv_2504_02743.CondIIDHypothesisSpec.condMeasureGivenState`
- `Papers.arxiv_2504_02743.CondIIDHypothesisSpec.toSpace`
- `Papers.arxiv_2504_02743.CondIIDHypothesisSpec.coin_prob_toSpace`,
  `Papers.arxiv_2504_02743.CondIIDHypothesisSpec.coin_indep_toSpace`
- `Papers.arxiv_2504_02743.CondIIDHypothesisSpec.isAsymptoticallyIdentifiable_toSpace`,
  `Papers.arxiv_2504_02743.CondIIDHypothesisSpec.localBelief_toSpace_ae_eq_discretePosteriorProb`

## Source correspondence

Corresponds to `main-cdc2025.tex`, Section II-A (`Setup`,
lines 145--156), Section II-B (`Belief Signaling and Decision Policies`, lines 169--203),
Section III-B (Lemma 1, lines 401--407), and Section IV (`Numerical Example`,
lines 517--564).
-/

public section

namespace Papers.arxiv_2504_02743

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

/-- Specification of a conditionally i.i.d. two-agent binary hypothesis testing experiment on
finite observation alphabets $S_{\mathsf{A}}, S_{\mathsf{B}}$ with positive prior
$(p_0, p_1)$, distinct state-conditional observation laws $f^i_0 \ne f^i_1$, and signaling
truthfulness parameters $\alpha^{\mathsf{A}}, \alpha^{\mathsf{B}} \in [0, 1]$. -/
structure CondIIDHypothesisSpec (S_A S_B : Type*) [Fintype S_A] [Fintype S_B] where
  /-- Prior probability $p_0 = \mathbb{P}(\theta = \theta^0) > 0$. -/
  prior0 : ℝ
  /-- Prior probability $p_1 = \mathbb{P}(\theta = \theta^1) > 0$. -/
  prior1 : ℝ
  /-- Positivity $0 < p_0$. -/
  prior0_pos : 0 < prior0
  /-- Positivity $0 < p_1$. -/
  prior1_pos : 0 < prior1
  /-- Normalization $p_0 + p_1 = 1$. -/
  prior_sum : prior0 + prior1 = 1
  /-- Agent $\mathsf{A}$'s observation PMF under $\theta^0$. -/
  lawA0 : PMF S_A
  /-- Agent $\mathsf{A}$'s observation PMF under $\theta^1$. -/
  lawA1 : PMF S_A
  /-- Distinctness of agent $\mathsf{A}$'s conditional distributions. -/
  lawA_ne : lawA0 ≠ lawA1
  /-- Agent $\mathsf{B}$'s observation PMF under $\theta^0$. -/
  lawB0 : PMF S_B
  /-- Agent $\mathsf{B}$'s observation PMF under $\theta^1$. -/
  lawB1 : PMF S_B
  /-- Distinctness of agent $\mathsf{B}$'s conditional distributions. -/
  lawB_ne : lawB0 ≠ lawB1
  /-- Truthfulness parameter $\alpha^{\mathsf{A}} \in [0, 1]$. -/
  alphaA : ℝ
  /-- Nonnegativity $0 \le \alpha^{\mathsf{A}}$. -/
  alphaA_nonneg : 0 ≤ alphaA
  /-- Unit bound $\alpha^{\mathsf{A}} \le 1$. -/
  alphaA_le_one : alphaA ≤ 1
  /-- Truthfulness parameter $\alpha^{\mathsf{B}} \in [0, 1]$. -/
  alphaB : ℝ
  /-- Nonnegativity $0 \le \alpha^{\mathsf{B}}$. -/
  alphaB_nonneg : 0 ≤ alphaB
  /-- Unit bound $\alpha^{\mathsf{B}} \le 1$. -/
  alphaB_le_one : alphaB ≤ 1

namespace CondIIDHypothesisSpec

/-- Bernoulli coin PMF on `Bool` (`true` with probability `α`, `false` with probability `1 - α`). -/
@[expose] noncomputable def coinPMF (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal α else ENNReal.ofReal (1 - α)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1),
      add_sub_cancel, ENNReal.ofReal_one])

@[simp] theorem coinPMF_true (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    coinPMF α h0 h1 true = ENNReal.ofReal α := by
  simp [coinPMF]

@[simp] theorem coinPMF_false (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    coinPMF α h0 h1 false = ENNReal.ofReal (1 - α) := by
  have hsum := (coinPMF α h0 h1).tsum_coe
  rw [tsum_fintype, Fintype.sum_bool, coinPMF_true] at hsum
  have hne : coinPMF α h0 h1 false ≠ ∞ := PMF.apply_ne_top _ false
  have htr := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hne, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_one] at htr
  rw [← ENNReal.ofReal_toReal hne]
  exact congrArg ENNReal.ofReal (by linarith)

/-- Canonical sample space $\Omega = \Theta \times S_{\mathsf{A}}^{\mathbb{N}} \times
S_{\mathsf{B}}^{\mathbb{N}} \times \mathrm{Bool}^{\mathbb{N}} \times \mathrm{Bool}^{\mathbb{N}}$
supporting a conditionally i.i.d. competitive sequential hypothesis testing experiment. -/
abbrev SampleOmega (S_A S_B : Type*) :=
  State × (ℕ → S_A) × (ℕ → S_B) × (ℕ → Bool) × (ℕ → Bool)

section Construction

variable {S_A S_B : Type*} [Fintype S_A] [Fintype S_B]
  [MeasurableSpace S_A] [MeasurableSpace S_B]
  (spec : CondIIDHypothesisSpec S_A S_B)

/-- State-conditional product probability measure $Q_k$ given $\theta = \theta^k$ on
`SampleOmega S_A S_B`. -/
@[expose] noncomputable def condMeasureGivenState (k : State) :
    Measure (SampleOmega S_A S_B) :=
  let mA : Measure (ℕ → S_A) :=
    Measure.infinitePi (fun _ ↦
      (match k with | State.theta0 => spec.lawA0 | State.theta1 => spec.lawA1).toMeasure)
  let mB : Measure (ℕ → S_B) :=
    Measure.infinitePi (fun _ ↦
      (match k with | State.theta0 => spec.lawB0 | State.theta1 => spec.lawB1).toMeasure)
  let cA : Measure (ℕ → Bool) :=
    Measure.infinitePi (fun _ ↦
      (coinPMF spec.alphaA spec.alphaA_nonneg spec.alphaA_le_one).toMeasure)
  let cB : Measure (ℕ → Bool) :=
    Measure.infinitePi (fun _ ↦
      (coinPMF spec.alphaB spec.alphaB_nonneg spec.alphaB_le_one).toMeasure)
  (Measure.dirac k).prod (mA.prod (mB.prod (cA.prod cB)))

theorem condMeasureGivenState_def (k : State) :
    spec.condMeasureGivenState k =
      (Measure.dirac k).prod
        ((Measure.infinitePi fun _ ↦
            (match k with | State.theta0 => spec.lawA0 | State.theta1 => spec.lawA1).toMeasure).prod
          ((Measure.infinitePi fun _ ↦
              (match k with
                | State.theta0 => spec.lawB0
                | State.theta1 => spec.lawB1).toMeasure).prod
            ((Measure.infinitePi fun _ ↦
                (coinPMF spec.alphaA spec.alphaA_nonneg spec.alphaA_le_one).toMeasure).prod
              (Measure.infinitePi fun _ ↦
                (coinPMF spec.alphaB spec.alphaB_nonneg spec.alphaB_le_one).toMeasure)))) :=
  rfl

instance instIsProbCondMeasure (k : State) :
    IsProbabilityMeasure (spec.condMeasureGivenState k) := by
  rw [condMeasureGivenState_def]
  infer_instance

/-- Canonical `CompetitiveHypothesisSpace` realized on `SampleOmega S_A S_B` via the mixture
$\mathbb{P} = p_0 Q_0 + p_1 Q_1$. -/
@[expose] noncomputable def toSpace :
    CompetitiveHypothesisSpace (SampleOmega S_A S_B) S_A S_B where
  P := ENNReal.ofReal spec.prior0 • spec.condMeasureGivenState State.theta0 +
    ENNReal.ofReal spec.prior1 • spec.condMeasureGivenState State.theta1
  isProb := by
    refine ⟨?_⟩
    have h0 : spec.condMeasureGivenState State.theta0 Set.univ = 1 := measure_univ
    have h1 : spec.condMeasureGivenState State.theta1 Set.univ = 1 := measure_univ
    simp [h0, h1, ← ENNReal.ofReal_add spec.prior0_pos.le spec.prior1_pos.le, spec.prior_sum]
  theta ω := ω.1
  measTheta := measurable_fst
  obsA n ω := ω.2.1 n
  measObsA n := (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)
  obsB n ω := ω.2.2.1 n
  measObsB n := (measurable_pi_apply n).comp
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
  coinA n ω := ω.2.2.2.1 n
  measCoinA n := (measurable_pi_apply n).comp
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  coinB n ω := ω.2.2.2.2 n
  measCoinB n := (measurable_pi_apply n).comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  priorPos0 := by
    intro h0
    have hle : ENNReal.ofReal spec.prior0 *
        spec.condMeasureGivenState State.theta0 {ω : SampleOmega S_A S_B | ω.1 = State.theta0} ≤
        (ENNReal.ofReal spec.prior0 • spec.condMeasureGivenState State.theta0 +
          ENNReal.ofReal spec.prior1 • spec.condMeasureGivenState State.theta1)
          {ω : SampleOmega S_A S_B | ω.1 = State.theta0} := le_self_add
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero] at hle
    rcases hle with hp0 | hq0
    · exact not_le.mpr spec.prior0_pos hp0
    · have hset : {ω : SampleOmega S_A S_B | ω.1 = State.theta0} =
          ({State.theta0} : Set State) ×ˢ Set.univ := by
        ext ⟨s, r⟩; simp
      rw [condMeasureGivenState_def, hset, Measure.prod_prod,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (Set.mem_singleton _), measure_univ, mul_one] at hq0
      exact one_ne_zero hq0
  priorPos1 := by
    intro h0
    have hle : ENNReal.ofReal spec.prior1 *
        spec.condMeasureGivenState State.theta1 {ω : SampleOmega S_A S_B | ω.1 = State.theta1} ≤
        (ENNReal.ofReal spec.prior0 • spec.condMeasureGivenState State.theta0 +
          ENNReal.ofReal spec.prior1 • spec.condMeasureGivenState State.theta1)
          {ω : SampleOmega S_A S_B | ω.1 = State.theta1} := le_add_self
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero] at hle
    rcases hle with hp1 | hq1
    · exact not_le.mpr spec.prior1_pos hp1
    · have hset : {ω : SampleOmega S_A S_B | ω.1 = State.theta1} =
          ({State.theta1} : Set State) ×ˢ Set.univ := by
        ext ⟨s, r⟩; simp
      rw [condMeasureGivenState_def, hset, Measure.prod_prod,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (Set.mem_singleton _), measure_univ, mul_one] at hq1
      exact one_ne_zero hq1

theorem toSpace_P_eq :
    spec.toSpace.P =
      ENNReal.ofReal spec.prior0 • spec.condMeasureGivenState State.theta0 +
        ENNReal.ofReal spec.prior1 • spec.condMeasureGivenState State.theta1 := rfl

@[simp] theorem toSpace_theta (ω : SampleOmega S_A S_B) :
    spec.toSpace.theta ω = ω.1 := rfl

@[simp] theorem toSpace_obsA (n : ℕ) (ω : SampleOmega S_A S_B) :
    spec.toSpace.obsA n ω = ω.2.1 n := rfl

@[simp] theorem toSpace_obsB (n : ℕ) (ω : SampleOmega S_A S_B) :
    spec.toSpace.obsB n ω = ω.2.2.1 n := rfl

@[simp] theorem toSpace_coinA (n : ℕ) (ω : SampleOmega S_A S_B) :
    spec.toSpace.coinA n ω = ω.2.2.2.1 n := rfl

@[simp] theorem toSpace_coinB (n : ℕ) (ω : SampleOmega S_A S_B) :
    spec.toSpace.coinB n ω = ω.2.2.2.2 n := rfl

private lemma map_fst_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] :
    (μ.prod ν).map Prod.fst = μ := Measure.fst_prod

private lemma map_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] [IsProbabilityMeasure μ] :
    (μ.prod ν).map Prod.snd = ν := Measure.snd_prod

theorem condMeasureGivenState_theta_event (k j : State) :
    spec.condMeasureGivenState k {ω : SampleOmega S_A S_B | ω.1 = j} =
      if k = j then 1 else 0 := by
  have hset : {ω : SampleOmega S_A S_B | ω.1 = j} = ({j} : Set State) ×ˢ Set.univ := by
    ext ⟨s, r⟩; simp
  rw [condMeasureGivenState_def, hset, Measure.prod_prod,
    Measure.dirac_apply' _ (measurableSet_singleton j), measure_univ, mul_one]
  by_cases h : k = j <;> simp [h]

private lemma cond_toSpace_event_aux (k : State) (p : ℝ) (hp : 0 < p)
    (heq : ∀ s : Set (SampleOmega S_A S_B),
      spec.toSpace.P ({ω : SampleOmega S_A S_B | ω.1 = k} ∩ s) =
        ENNReal.ofReal p * spec.condMeasureGivenState k s) :
    spec.toSpace.P[|{ω : SampleOmega S_A S_B | ω.1 = k}] = spec.condMeasureGivenState k := by
  have hm : MeasurableSet {ω : SampleOmega S_A S_B | ω.1 = k} :=
    spec.toSpace.measTheta (measurableSet_singleton k)
  have hP : spec.toSpace.P {ω : SampleOmega S_A S_B | ω.1 = k} = ENNReal.ofReal p := by
    simpa [Set.inter_univ, measure_univ, mul_one] using heq Set.univ
  ext s _
  rw [cond_apply hm, hP, heq s, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top, one_mul]

private lemma condMeasureGivenState_inter_eq {k : State} {E : Set (SampleOmega S_A S_B)}
    (hEc : spec.condMeasureGivenState k Eᶜ = 0) (s : Set (SampleOmega S_A S_B)) :
    spec.condMeasureGivenState k (E ∩ s) = spec.condMeasureGivenState k s := by
  classical
  refine le_antisymm (measure_mono Set.inter_subset_right) ?_
  have hsub : s ⊆ (E ∩ s) ∪ Eᶜ := fun ω hω ↦
    if hmem : ω ∈ E then Set.mem_union_left _ ⟨hmem, hω⟩ else Set.mem_union_right _ hmem
  calc spec.condMeasureGivenState k s
      ≤ spec.condMeasureGivenState k ((E ∩ s) ∪ Eᶜ) := measure_mono hsub
    _ ≤ spec.condMeasureGivenState k (E ∩ s) + spec.condMeasureGivenState k Eᶜ :=
        measure_union_le _ _
    _ = spec.condMeasureGivenState k (E ∩ s) := by rw [hEc, add_zero]

theorem cond_toSpace_event0 :
    spec.toSpace.P[|spec.toSpace.event0] = spec.condMeasureGivenState State.theta0 := by
  refine spec.cond_toSpace_event_aux State.theta0 spec.prior0 spec.prior0_pos fun s ↦ ?_
  have hQ1 : spec.condMeasureGivenState State.theta1 {ω | ω.1 = State.theta0} = 0 :=
    spec.condMeasureGivenState_theta_event State.theta1 State.theta0
  have hQ0c : spec.condMeasureGivenState State.theta0
      ({ω : SampleOmega S_A S_B | ω.1 = State.theta0}ᶜ) = 0 := by
    have hc : ({ω : SampleOmega S_A S_B | ω.1 = State.theta0}ᶜ) =
        {ω : SampleOmega S_A S_B | ω.1 = State.theta1} := by
      ext ω; rcases hω : ω.1 with _ | _ <;> simp [hω]
    rw [hc]
    exact spec.condMeasureGivenState_theta_event State.theta0 State.theta1
  rw [toSpace_P_eq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    spec.condMeasureGivenState_inter_eq hQ0c s, measure_mono_null Set.inter_subset_left hQ1,
    mul_zero, add_zero]

theorem cond_toSpace_event1 :
    spec.toSpace.P[|spec.toSpace.event1] = spec.condMeasureGivenState State.theta1 := by
  refine spec.cond_toSpace_event_aux State.theta1 spec.prior1 spec.prior1_pos fun s ↦ ?_
  have hQ0 : spec.condMeasureGivenState State.theta0 {ω | ω.1 = State.theta1} = 0 :=
    spec.condMeasureGivenState_theta_event State.theta0 State.theta1
  have hQ1c : spec.condMeasureGivenState State.theta1
      ({ω : SampleOmega S_A S_B | ω.1 = State.theta1}ᶜ) = 0 := by
    have hc : ({ω : SampleOmega S_A S_B | ω.1 = State.theta1}ᶜ) =
        {ω : SampleOmega S_A S_B | ω.1 = State.theta0} := by
      ext ω; rcases hω : ω.1 with _ | _ <;> simp [hω]
    rw [hc]
    exact spec.condMeasureGivenState_theta_event State.theta1 State.theta0
  rw [toSpace_P_eq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_mono_null Set.inter_subset_left hQ0, spec.condMeasureGivenState_inter_eq hQ1c s,
    mul_zero, zero_add]

private lemma map_seqA_cond (k : State) :
    (spec.condMeasureGivenState k).map (Prod.fst ∘ Prod.snd : SampleOmega S_A S_B → ℕ → S_A) =
      Measure.infinitePi (fun _ : ℕ ↦
        (match k with | State.theta0 => spec.lawA0 | State.theta1 => spec.lawA1).toMeasure) := by
  rw [condMeasureGivenState_def, ← Measure.map_map measurable_fst measurable_snd,
    map_snd_prod, map_fst_prod]

private lemma map_seqB_cond (k : State) :
    (spec.condMeasureGivenState k).map
        (Prod.fst ∘ Prod.snd ∘ Prod.snd : SampleOmega S_A S_B → ℕ → S_B) =
      Measure.infinitePi (fun _ : ℕ ↦
        (match k with | State.theta0 => spec.lawB0 | State.theta1 => spec.lawB1).toMeasure) := by
  rw [condMeasureGivenState_def,
    ← Measure.map_map measurable_fst (measurable_snd.comp measurable_snd),
    ← Measure.map_map measurable_snd measurable_snd, map_snd_prod, map_snd_prod, map_fst_prod]

private lemma map_coinSeqA_cond (k : State) :
    (spec.condMeasureGivenState k).map
        (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd : SampleOmega S_A S_B → ℕ → Bool) =
      Measure.infinitePi (fun _ : ℕ ↦
        (coinPMF spec.alphaA spec.alphaA_nonneg spec.alphaA_le_one).toMeasure) := by
  rw [condMeasureGivenState_def,
    ← Measure.map_map measurable_fst (measurable_snd.comp (measurable_snd.comp measurable_snd)),
    ← Measure.map_map measurable_snd (measurable_snd.comp measurable_snd),
    ← Measure.map_map measurable_snd measurable_snd,
    map_snd_prod, map_snd_prod, map_snd_prod, map_fst_prod]

private lemma map_coinSeqB_cond (k : State) :
    (spec.condMeasureGivenState k).map
        (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd : SampleOmega S_A S_B → ℕ → Bool) =
      Measure.infinitePi (fun _ : ℕ ↦
        (coinPMF spec.alphaB spec.alphaB_nonneg spec.alphaB_le_one).toMeasure) := by
  rw [condMeasureGivenState_def,
    ← Measure.map_map measurable_snd (measurable_snd.comp (measurable_snd.comp measurable_snd)),
    ← Measure.map_map measurable_snd (measurable_snd.comp measurable_snd),
    ← Measure.map_map measurable_snd measurable_snd,
    map_snd_prod, map_snd_prod, map_snd_prod, map_snd_prod]

theorem map_obsA_cond (k : State) (n : ℕ) :
    (spec.condMeasureGivenState k).map (spec.toSpace.obsA n) =
      (match k with | State.theta0 => spec.lawA0 | State.theta1 => spec.lawA1).toMeasure := by
  have hcomp : spec.toSpace.obsA n =
      (fun f : ℕ → S_A ↦ f n) ∘ (Prod.fst ∘ Prod.snd) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply n) (measurable_fst.comp measurable_snd),
    spec.map_seqA_cond k, Measure.infinitePi_map_eval]

theorem map_obsB_cond (k : State) (n : ℕ) :
    (spec.condMeasureGivenState k).map (spec.toSpace.obsB n) =
      (match k with | State.theta0 => spec.lawB0 | State.theta1 => spec.lawB1).toMeasure := by
  have hcomp : spec.toSpace.obsB n =
      (fun f : ℕ → S_B ↦ f n) ∘ (Prod.fst ∘ Prod.snd ∘ Prod.snd) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply n)
    (measurable_fst.comp (measurable_snd.comp measurable_snd)),
    spec.map_seqB_cond k, Measure.infinitePi_map_eval]

theorem iIndepFun_obsA_cond (k : State) :
    iIndepFun spec.toSpace.obsA (spec.condMeasureGivenState k) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map spec.toSpace.measObsA]
  change (spec.condMeasureGivenState k).map (Prod.fst ∘ Prod.snd) = _
  rw [spec.map_seqA_cond k]
  exact congrArg Measure.infinitePi (funext fun n ↦ (spec.map_obsA_cond k n).symm)

theorem iIndepFun_obsB_cond (k : State) :
    iIndepFun spec.toSpace.obsB (spec.condMeasureGivenState k) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map spec.toSpace.measObsB]
  change (spec.condMeasureGivenState k).map (Prod.fst ∘ Prod.snd ∘ Prod.snd) = _
  rw [spec.map_seqB_cond k]
  exact congrArg Measure.infinitePi (funext fun n ↦ (spec.map_obsB_cond k n).symm)

theorem coin_prob_toSpace (i : Agent) (n : ℕ) :
    spec.toSpace.P.real {ω | spec.toSpace.coin i n ω = true} =
      match i with | Agent.A => spec.alphaA | Agent.B => spec.alphaB := by
  have hp_sum : ENNReal.ofReal spec.prior0 + ENNReal.ofReal spec.prior1 = 1 := by
    rw [← ENNReal.ofReal_add spec.prior0_pos.le spec.prior1_pos.le, spec.prior_sum,
      ENNReal.ofReal_one]
  cases i
  · have hcond : ∀ k : State,
        spec.condMeasureGivenState k {ω : SampleOmega S_A S_B | spec.toSpace.coinA n ω = true} =
          ENNReal.ofReal spec.alphaA := fun k ↦ by
      have hcomp : spec.toSpace.coinA n =
          (fun f : ℕ → Bool ↦ f n) ∘ (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) := rfl
      have heval : (spec.condMeasureGivenState k).map (spec.toSpace.coinA n) =
          (coinPMF spec.alphaA spec.alphaA_nonneg spec.alphaA_le_one).toMeasure := by
        rw [hcomp, ← Measure.map_map (measurable_pi_apply n)
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))),
          spec.map_coinSeqA_cond k, Measure.infinitePi_map_eval]
      change spec.condMeasureGivenState k (spec.toSpace.coinA n ⁻¹' {true}) = _
      rw [← Measure.map_apply (spec.toSpace.measCoinA n) (measurableSet_singleton true), heval,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true), coinPMF_true]
    rw [measureReal_def, toSpace_P_eq]
    simp only [CompetitiveHypothesisSpace.coin_A, add_apply, smul_apply, smul_eq_mul]
    rw [hcond State.theta0, hcond State.theta1, ← add_mul, hp_sum, one_mul,
      ENNReal.toReal_ofReal spec.alphaA_nonneg]
  · have hcond : ∀ k : State,
        spec.condMeasureGivenState k {ω : SampleOmega S_A S_B | spec.toSpace.coinB n ω = true} =
          ENNReal.ofReal spec.alphaB := fun k ↦ by
      have hcomp : spec.toSpace.coinB n =
          (fun f : ℕ → Bool ↦ f n) ∘ (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) := rfl
      have heval : (spec.condMeasureGivenState k).map (spec.toSpace.coinB n) =
          (coinPMF spec.alphaB spec.alphaB_nonneg spec.alphaB_le_one).toMeasure := by
        rw [hcomp, ← Measure.map_map (measurable_pi_apply n)
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))),
          spec.map_coinSeqB_cond k, Measure.infinitePi_map_eval]
      change spec.condMeasureGivenState k (spec.toSpace.coinB n ⁻¹' {true}) = _
      rw [← Measure.map_apply (spec.toSpace.measCoinB n) (measurableSet_singleton true), heval,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true), coinPMF_true]
    rw [measureReal_def, toSpace_P_eq]
    simp only [CompetitiveHypothesisSpace.coin_B, add_apply, smul_apply, smul_eq_mul]
    rw [hcond State.theta0, hcond State.theta1, ← add_mul, hp_sum, one_mul,
      ENNReal.toReal_ofReal spec.alphaB_nonneg]

theorem coin_indep_toSpace (i : Agent) (n : ℕ) :
    Indep (spec.toSpace.filtration i n ⊔ MeasurableSpace.comap spec.toSpace.theta inferInstance)
      (MeasurableSpace.comap (spec.toSpace.coin i n) inferInstance) spec.toSpace.P := by
  classical
  let U : SampleOmega S_A S_B → State × (ℕ → S_A) × (ℕ → S_B) := fun ω ↦ (ω.1, ω.2.1, ω.2.2.1)
  let V : SampleOmega S_A S_B → (ℕ → Bool) × (ℕ → Bool) := fun ω ↦ (ω.2.2.2.1, ω.2.2.2.2)
  have hU_meas : Measurable U :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hV_meas : Measurable V :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hindUV : IndepFun U V spec.toSpace.P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro E F hE hF
    let cA : Measure (ℕ → Bool) :=
      Measure.infinitePi (fun _ ↦
        (coinPMF spec.alphaA spec.alphaA_nonneg spec.alphaA_le_one).toMeasure)
    let cB : Measure (ℕ → Bool) :=
      Measure.infinitePi (fun _ ↦
        (coinPMF spec.alphaB spec.alphaB_nonneg spec.alphaB_le_one).toMeasure)
    let cAB : Measure ((ℕ → Bool) × (ℕ → Bool)) := cA.prod cB
    let mA : State → Measure (ℕ → S_A) := fun k ↦
      Measure.infinitePi (fun _ ↦
        (match k with | State.theta0 => spec.lawA0 | State.theta1 => spec.lawA1).toMeasure)
    let mB : State → Measure (ℕ → S_B) := fun k ↦
      Measure.infinitePi (fun _ ↦
        (match k with | State.theta0 => spec.lawB0 | State.theta1 => spec.lawB1).toMeasure)
    have hcond_split : ∀ (k : State)
        (E' : Set (State × (ℕ → S_A) × (ℕ → S_B))) (hE' : MeasurableSet E')
        (F' : Set ((ℕ → Bool) × (ℕ → Bool))) (hF' : MeasurableSet F'),
        spec.condMeasureGivenState k (U ⁻¹' E' ∩ V ⁻¹' F') =
          (∫⁻ yA, ∫⁻ yB, (if (k, yA, yB) ∈ E' then (1 : ℝ≥0∞) else 0) ∂(mB k) ∂(mA k)) *
            cAB F' := by
      intro k E' hE' F' hF'
      have hs : MeasurableSet (U ⁻¹' E' ∩ V ⁻¹' F') := (hU_meas hE').inter (hV_meas hF')
      have hs1 : MeasurableSet (Prod.mk k ⁻¹' (U ⁻¹' E' ∩ V ⁻¹' F')) :=
        measurable_prodMk_left hs
      have hinner : ∀ yA : ℕ → S_A,
          ((mB k).prod cAB) (Prod.mk yA ⁻¹' (Prod.mk k ⁻¹' (U ⁻¹' E' ∩ V ⁻¹' F'))) =
          (∫⁻ yB, (if (k, yA, yB) ∈ E' then (1 : ℝ≥0∞) else 0) ∂(mB k)) * cAB F' := by
        intro yA
        rw [Measure.prod_apply (measurable_prodMk_left hs1)]
        have hcongr : (∫⁻ yB, cAB (Prod.mk yB ⁻¹' (Prod.mk yA ⁻¹'
            (Prod.mk k ⁻¹' (U ⁻¹' E' ∩ V ⁻¹' F')))) ∂(mB k)) =
            ∫⁻ yB, (if (k, yA, yB) ∈ E' then (1 : ℝ≥0∞) else 0) * cAB F' ∂(mB k) := by
          refine lintegral_congr fun yB ↦ ?_
          have hset : Prod.mk yB ⁻¹' (Prod.mk yA ⁻¹' (Prod.mk k ⁻¹' (U ⁻¹' E' ∩ V ⁻¹' F'))) =
              if (k, yA, yB) ∈ E' then F' else ∅ := by
            ext z; by_cases hm : (k, yA, yB) ∈ E' <;> simp [U, V, hm]
          rw [hset]
          by_cases hm : (k, yA, yB) ∈ E' <;> simp [hm, cAB]
        have hmB : Measurable (fun yB ↦ if (k, yA, yB) ∈ E' then (1 : ℝ≥0∞) else 0) :=
          Measurable.ite (measurableSet_preimage
            (measurable_const.prodMk (measurable_const.prodMk measurable_id)) hE')
            measurable_const measurable_const
        rw [hcongr, lintegral_mul_const _ hmB]
      rw [condMeasureGivenState_def, Measure.prod_apply hs,
        lintegral_dirac' _ (measurable_measure_prodMk_left hs), Measure.prod_apply hs1]
      refine (lintegral_congr fun yA ↦ hinner yA).trans ?_
      have hmA : Measurable (fun yA ↦
          ∫⁻ yB, (if (k, yA, yB) ∈ E' then (1 : ℝ≥0∞) else 0) ∂(mB k)) :=
        Measurable.lintegral_prod_right' <| Measurable.ite (measurableSet_preimage
          (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)) hE')
          measurable_const measurable_const
      exact lintegral_mul_const _ hmA
    have hcond_EF : ∀ k : State,
        spec.condMeasureGivenState k (U ⁻¹' E ∩ V ⁻¹' F) =
          spec.condMeasureGivenState k (U ⁻¹' E) * cAB F := fun k ↦ by
      have h2 := hcond_split k E hE Set.univ MeasurableSet.univ
      rw [Set.preimage_univ, Set.inter_univ, measure_univ, mul_one] at h2
      rw [hcond_split k E hE F hF, h2]
    have hcond_F : ∀ k : State, spec.condMeasureGivenState k (V ⁻¹' F) = cAB F := fun k ↦ by
      have h2 := hcond_split k Set.univ MeasurableSet.univ F hF
      have h3 := hcond_split k Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ
      simp only [Set.preimage_univ, Set.univ_inter, measure_univ, mul_one] at h2 h3
      rw [h2, ← h3, one_mul]
    have hp_sum : ENNReal.ofReal spec.prior0 + ENNReal.ofReal spec.prior1 = 1 := by
      rw [← ENNReal.ofReal_add spec.prior0_pos.le spec.prior1_pos.le, spec.prior_sum,
        ENNReal.ofReal_one]
    rw [toSpace_P_eq]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hcond_EF State.theta0, hcond_EF State.theta1, hcond_F State.theta0, hcond_F State.theta1,
      ← add_mul, hp_sum, one_mul]
    ring
  have hle_left :
      spec.toSpace.filtration i n ⊔ MeasurableSpace.comap spec.toSpace.theta inferInstance ≤
        MeasurableSpace.comap U inferInstance := by
    refine sup_le ?_ ?_
    · cases i
      · simp only [CompetitiveHypothesisSpace.filtration_A, prefixFiltration_def]
        refine iSup₂_le fun t _ ↦ Measurable.comap_le ?_
        change Measurable[MeasurableSpace.comap U inferInstance]
          ((fun x : State × (ℕ → S_A) × (ℕ → S_B) ↦ x.2.1 t) ∘ U)
        exact ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)).comp
          (comap_measurable U)
      · simp only [CompetitiveHypothesisSpace.filtration_B, prefixFiltration_def]
        refine iSup₂_le fun t _ ↦ Measurable.comap_le ?_
        change Measurable[MeasurableSpace.comap U inferInstance]
          ((fun x : State × (ℕ → S_A) × (ℕ → S_B) ↦ x.2.2 t) ∘ U)
        exact ((measurable_pi_apply t).comp
          (measurable_snd.comp measurable_snd)).comp (comap_measurable U)
    · refine Measurable.comap_le ?_
      change Measurable[MeasurableSpace.comap U inferInstance]
        ((fun x : State × (ℕ → S_A) × (ℕ → S_B) ↦ x.1) ∘ U)
      exact measurable_fst.comp (comap_measurable U)
  have hle_right :
      MeasurableSpace.comap (spec.toSpace.coin i n) inferInstance ≤
        MeasurableSpace.comap V inferInstance := by
    refine Measurable.comap_le ?_
    cases i
    · change Measurable[MeasurableSpace.comap V inferInstance]
        ((fun x : (ℕ → Bool) × (ℕ → Bool) ↦ x.1 n) ∘ V)
      exact ((measurable_pi_apply n).comp measurable_fst).comp (comap_measurable V)
    · change Measurable[MeasurableSpace.comap V inferInstance]
        ((fun x : (ℕ → Bool) × (ℕ → Bool) ↦ x.2 n) ∘ V)
      exact ((measurable_pi_apply n).comp measurable_snd).comp (comap_measurable V)
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hindUV hle_left) hle_right

section MeasurableSingletons

variable [MeasurableSingletonClass S_A] [MeasurableSingletonClass S_B]

/-- Under `CondIIDHypothesisSpec`, `spec.toSpace.event1` is asymptotically identifiable with
respect to both agents' observation filtrations. -/
theorem isAsymptoticallyIdentifiable_toSpace (i : Agent) :
    IsAsymptoticallyIdentifiable spec.toSpace.P (spec.toSpace.filtration i)
      spec.toSpace.event1 := by
  have he1 : MeasurableSet spec.toSpace.event1 := spec.toSpace.measurableSet_event1
  have h1_ne : spec.toSpace.P spec.toSpace.event1 ≠ 0 := spec.toSpace.event1_ne_zero
  have h1c_ne : spec.toSpace.P spec.toSpace.event1ᶜ ≠ 0 := by
    rw [← spec.toSpace.event0_eq_compl_event1]
    exact spec.toSpace.event0_ne_zero
  cases i
  · change IsAsymptoticallyIdentifiable spec.toSpace.P
      (prefixFiltration spec.toSpace.obsA spec.toSpace.measObsA) spec.toSpace.event1
    refine isAsymptoticallyIdentifiable_of_condIID spec.toSpace.measObsA he1 h1_ne h1c_ne
      (fun _ _ hij ↦ ?_) (fun n ↦ ?_) (fun _ _ hij ↦ ?_) (fun n ↦ ?_) ?_
    · rw [spec.cond_toSpace_event1]
      exact (spec.iIndepFun_obsA_cond State.theta1).indepFun hij
    · rw [spec.cond_toSpace_event1]
      exact ⟨(spec.toSpace.measObsA n).aemeasurable, (spec.toSpace.measObsA 0).aemeasurable,
        (spec.map_obsA_cond State.theta1 n).trans (spec.map_obsA_cond State.theta1 0).symm⟩
    · rw [← spec.toSpace.event0_eq_compl_event1, spec.cond_toSpace_event0]
      exact (spec.iIndepFun_obsA_cond State.theta0).indepFun hij
    · rw [← spec.toSpace.event0_eq_compl_event1, spec.cond_toSpace_event0]
      exact ⟨(spec.toSpace.measObsA n).aemeasurable, (spec.toSpace.measObsA 0).aemeasurable,
        (spec.map_obsA_cond State.theta0 n).trans (spec.map_obsA_cond State.theta0 0).symm⟩
    · rw [← spec.toSpace.event0_eq_compl_event1, spec.cond_toSpace_event1,
        spec.cond_toSpace_event0, spec.map_obsA_cond State.theta1 0,
        spec.map_obsA_cond State.theta0 0]
      exact mt PMF.toMeasure_inj.mp spec.lawA_ne.symm
  · change IsAsymptoticallyIdentifiable spec.toSpace.P
      (prefixFiltration spec.toSpace.obsB spec.toSpace.measObsB) spec.toSpace.event1
    refine isAsymptoticallyIdentifiable_of_condIID spec.toSpace.measObsB he1 h1_ne h1c_ne
      (fun _ _ hij ↦ ?_) (fun n ↦ ?_) (fun _ _ hij ↦ ?_) (fun n ↦ ?_) ?_
    · rw [spec.cond_toSpace_event1]
      exact (spec.iIndepFun_obsB_cond State.theta1).indepFun hij
    · rw [spec.cond_toSpace_event1]
      exact ⟨(spec.toSpace.measObsB n).aemeasurable, (spec.toSpace.measObsB 0).aemeasurable,
        (spec.map_obsB_cond State.theta1 n).trans (spec.map_obsB_cond State.theta1 0).symm⟩
    · rw [← spec.toSpace.event0_eq_compl_event1, spec.cond_toSpace_event0]
      exact (spec.iIndepFun_obsB_cond State.theta0).indepFun hij
    · rw [← spec.toSpace.event0_eq_compl_event1, spec.cond_toSpace_event0]
      exact ⟨(spec.toSpace.measObsB n).aemeasurable, (spec.toSpace.measObsB 0).aemeasurable,
        (spec.map_obsB_cond State.theta0 n).trans (spec.map_obsB_cond State.theta0 0).symm⟩
    · rw [← spec.toSpace.event0_eq_compl_event1, spec.cond_toSpace_event1,
        spec.cond_toSpace_event0, spec.map_obsB_cond State.theta1 0,
        spec.map_obsB_cond State.theta0 0]
      exact mt PMF.toMeasure_inj.mp spec.lawB_ne.symm

/-- Almost-sure coincidence between the measure-theoretic local belief on `spec.toSpace` and
`ProbabilityTheory.discretePosteriorProb` evaluated along the agent's observation sequence. -/
theorem localBelief_toSpace_ae_eq_discretePosteriorProb (i : Agent) (n : ℕ) :
    (fun ω ↦ (spec.toSpace.localBelief i n ω).prob State.theta1) =ᵐ[spec.toSpace.P]
      fun ω ↦ match i with
        | Agent.A => discretePosteriorProb spec.prior0 spec.prior1
            (fun y ↦ (spec.lawA0 y).toReal) (fun y ↦ (spec.lawA1 y).toReal)
            (fun k ↦ spec.toSpace.obsA k ω) n
        | Agent.B => discretePosteriorProb spec.prior0 spec.prior1
            (fun y ↦ (spec.lawB0 y).toReal) (fun y ↦ (spec.lawB1 y).toReal)
            (fun k ↦ spec.toSpace.obsB k ω) n := by
  have he1 : MeasurableSet spec.toSpace.event1 := spec.toSpace.measurableSet_event1
  have hQ0 : spec.condMeasureGivenState State.theta0 spec.toSpace.event1 = 0 :=
    spec.condMeasureGivenState_theta_event State.theta0 State.theta1
  have hQ1 : spec.condMeasureGivenState State.theta1 spec.toSpace.event1ᶜ = 0 := by
    rw [← spec.toSpace.event0_eq_compl_event1]
    exact spec.condMeasureGivenState_theta_event State.theta1 State.theta0
  obtain ⟨hlb1, _⟩ := spec.toSpace.localBelief_ae_eq i n
  cases i
  · have hdisc := posteriorProb_ae_eq_discretePosteriorProb
      spec.prior0_pos.le spec.prior1_pos.le spec.prior_sum he1 hQ0 hQ1
      spec.toSpace.measObsA (spec.iIndepFun_obsA_cond State.theta0)
      (spec.map_obsA_cond State.theta0) (spec.iIndepFun_obsA_cond State.theta1)
      (spec.map_obsA_cond State.theta1) n
    filter_upwards [hlb1, hdisc] with ω h1 h2
    exact h1.trans h2
  · have hdisc := posteriorProb_ae_eq_discretePosteriorProb
      spec.prior0_pos.le spec.prior1_pos.le spec.prior_sum he1 hQ0 hQ1
      spec.toSpace.measObsB (spec.iIndepFun_obsB_cond State.theta0)
      (spec.map_obsB_cond State.theta0) (spec.iIndepFun_obsB_cond State.theta1)
      (spec.map_obsB_cond State.theta1) n
    filter_upwards [hlb1, hdisc] with ω h1 h2
    exact h1.trans h2

end MeasurableSingletons

end Construction

end CondIIDHypothesisSpec

end Papers.arxiv_2504_02743
