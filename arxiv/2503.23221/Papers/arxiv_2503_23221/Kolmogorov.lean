module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, "Modeling Maximum drawdown Records
with Piecewise Deterministic Markov Processe in Capital Markets", arXiv:2503.23221 (v1),
https://arxiv.org/abs/2503.23221. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2503_23221.PDMPMarkov

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# PDMP Transition Probabilities, Conditional Expectations, and Renewal Equation (`arXiv:2503.23221`)

Formalizes the transition probabilities, unconditional distribution identity,
conditional expectation operator `\mathcal{P}_t f(r, \nu) = \mathbb{E}_{(r, \nu)}[f(R_t, \nu_t)]`,
expectation-level Lemma 1 affine scaling, and first-jump renewal Volterra integral equation from
Section 2.2 of Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, *Modeling Maximum
drawdown Records with Piecewise Deterministic Markov Processe in Capital Markets*
(`arXiv:2503.23221v1`).

## Main declarations

- **Path measurability**: `measurable_pdmpRecordProcess`, `measurable_pdmpRegimeProcess`.
- **Transition probabilities and unconditional law**: `pdmpTransitionProb`, `pdmpUncondPathLaw`,
  `isProbabilityMeasure_pdmpUncondPathLaw`, `pdmpUncondProb`, `pdmpUncondProb_eq_sum`,
  `pdmpTransitionProb_sum_eq_one`.
- **Conditional expectations, Lemma 1 scaling, and renewal equation**: `pdmpExpectation`,
  `pdmpExpectation_abs_le`, `pdmpExpectation_of_nonpos`, `pdmpExpectation_zero`,
  `pdmpExpectation_record_affine`, `continuous_pdmpExpectation_record`,
  `pdmpExpectation_renewal_eq`.

## Source correspondence

- Eq. (9): transition probability
  `P_{\nu j}(r, B, t) = \mathbb{P}(R_t \in B, \nu_t = j \mid R_0 = r, \nu_0 = \nu)` and
  unconditional law
  `\mathbb{P}(R_t \in B, \nu_t = j \mid R_0 = r) = \sum_{\nu \in K} \pi_\nu P_{\nu j}(r, B, t)`.
- Eq. (10): conditional expectation
  `z(t, r, \nu) = \mathbb{E}_{(r, \nu)}[f(R_t, \nu_t)] = (\mathcal{P}_t f)(r, \nu)` and
  first-jump renewal Volterra integral equation.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2503_23221

/-! ### 1. Joint Measurability of Continuous-Time PDMP Paths -/

section PathMeasurability

private lemma measurable_recordState_coord {K : Type*} [MeasurableSpace K] (m : ℕ) :
    Measurable (fun ω : ℕ → PDMPStepState K ↦
      recordState (pdmpRecordSeq ω 0) (pdmpJumpFrac ω) m) := by
  induction m with
  | zero =>
    simp only [recordState_zero]
    exact measurable_pdmpRecordSeq 0
  | succ n ihn =>
    simp only [recordState_succ, recordUpdate_def]
    exact ihn.add ((measurable_pdmpJumpFrac (n + 1)).mul (measurable_const.sub ihn))

private lemma measurable_recordJumpSize_coord {K : Type*} [MeasurableSpace K] (k : ℕ) :
    Measurable (fun ω : ℕ → PDMPStepState K ↦
      recordJumpSize (pdmpRecordSeq ω 0) (pdmpJumpFrac ω) k) := by
  cases k with
  | zero =>
    simp only [recordJumpSize_zero]
    exact measurable_const
  | succ m =>
    simp only [recordJumpSize_succ]
    exact (measurable_pdmpJumpFrac (m + 1)).mul
      (measurable_const.sub (measurable_recordState_coord m))

lemma measurable_pdmpRecordProcess_pair {K : Type*} [MeasurableSpace K] :
    Measurable (fun p : ℝ × (ℕ → PDMPStepState K) ↦ pdmpRecordProcess p.2 p.1) := by
  simp only [pdmpRecordProcess_def, recordProcess_def]
  refine (measurable_pdmpRecordSeq 0 |>.comp measurable_snd).add (Measurable.tsum fun k ↦ ?_)
  by_cases hk : 1 ≤ k
  · simp only [hk, true_and]
    exact Measurable.ite (measurableSet_le (measurable_pdmpJumpTime k |>.comp measurable_snd)
      measurable_fst) ((measurable_recordJumpSize_coord k).comp measurable_snd) measurable_const
  · simp only [hk, false_and, ↓reduceIte]
    exact measurable_const

lemma measurable_pdmpRegimeProcess_pair {K : Type*} [MeasurableSpace K] :
    Measurable (fun p : ℝ × (ℕ → PDMPStepState K) ↦ pdmpRegimeProcess p.2 p.1) := by
  intro s hs
  let E : ℕ → Set (ℝ × (ℕ → PDMPStepState K)) := fun n ↦
    {p | pdmpJumpTime p.2 n ≤ p.1 ∧ p.1 < pdmpJumpTime p.2 (n + 1)}
  have hE : ∀ n, MeasurableSet (E n) := fun n ↦
    (measurableSet_le (measurable_pdmpJumpTime n |>.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst (measurable_pdmpJumpTime (n + 1) |>.comp measurable_snd))
  have hpre : (fun p : ℝ × (ℕ → PDMPStepState K) ↦ pdmpRegimeProcess p.2 p.1) ⁻¹' s =
      (⋃ n : ℕ, ((E n \ ⋃ m ∈ Finset.range n, E m) ∩
        {p : ℝ × (ℕ → PDMPStepState K) | pdmpRegimeSeq p.2 n ∈ s})) ∪
      ((⋃ n : ℕ, E n)ᶜ ∩
        {p : ℝ × (ℕ → PDMPStepState K) | pdmpRegimeSeq p.2 0 ∈ s}) := by
    ext p
    simp only [Set.mem_preimage, pdmpRegimeProcess_def, regimeProcess_def, Set.mem_union,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Finset.mem_range]
    split_ifs with hex
    · have hex' : ∃ n : ℕ, p ∈ E n := hex
      constructor
      · intro hp
        left
        refine ⟨Nat.find hex, ⟨⟨Nat.find_spec hex, ?_⟩, hp⟩⟩
        rintro ⟨m, hm, hEm⟩
        exact Nat.find_min hex hm hEm
      · rintro (⟨n, ⟨hEn, hmin⟩, hJn⟩ | ⟨hnot, _⟩)
        · have hfind : Nat.find hex = n := by
            refine le_antisymm (Nat.find_min' hex hEn) ?_
            by_contra hlt
            exact hmin ⟨Nat.find hex, not_le.mp hlt, Nat.find_spec hex⟩
          rwa [hfind]
        · exact False.elim (hnot hex')
    · have hex' : ¬ ∃ n : ℕ, p ∈ E n := hex
      constructor
      · intro hp
        right
        exact ⟨hex', hp⟩
      · rintro (⟨n, ⟨hEn, _⟩, _⟩ | ⟨_, hJ0⟩)
        · exact False.elim (hex' ⟨n, hEn⟩)
        · exact hJ0
  rw [hpre]
  refine (MeasurableSet.iUnion fun n ↦ ((hE n).diff
    (Finset.measurableSet_biUnion (Finset.range n) fun m _ ↦ hE m)).inter
      (hs.preimage ((measurable_pdmpRegimeSeq n).comp measurable_snd))).union
    ((MeasurableSet.iUnion hE).compl.inter
      (hs.preimage ((measurable_pdmpRegimeSeq 0).comp measurable_snd)))

/-- Measurability of the continuous-time record evaluation `ω ↦ R_t(ω)`. -/
@[fun_prop]
lemma measurable_pdmpRecordProcess {K : Type*} [MeasurableSpace K] (t : ℝ) :
    Measurable (fun ω : ℕ → PDMPStepState K ↦ pdmpRecordProcess ω t) :=
  measurable_pdmpRecordProcess_pair.comp (measurable_const.prodMk measurable_id)

/-- Measurability of the continuous-time regime evaluation `ω ↦ ν_t(ω)`. -/
@[fun_prop]
lemma measurable_pdmpRegimeProcess {K : Type*} [MeasurableSpace K] (t : ℝ) :
    Measurable (fun ω : ℕ → PDMPStepState K ↦ pdmpRegimeProcess ω t) :=
  measurable_pdmpRegimeProcess_pair.comp (measurable_const.prodMk measurable_id)

private lemma measurableSet_pdmpEvent {K : Type*} [MeasurableSpace K]
    [MeasurableSingletonClass K] {B : Set ℝ} (hB : MeasurableSet B) (j : K) (t : ℝ) :
    MeasurableSet {ω : ℕ → PDMPStepState K |
      pdmpRecordProcess ω t ∈ B ∧ pdmpRegimeProcess ω t = j} :=
  (hB.preimage (measurable_pdmpRecordProcess t)).inter
    ((measurableSet_singleton j).preimage (measurable_pdmpRegimeProcess t))

end PathMeasurability

/-! ### 2. Transition Probabilities and Unconditional Law -/

section TransitionProbabilities

/-- Transition probability `P_{\nu j}(r, B, t) = \mathbb{P}(R_t \in B, \nu_t = j \mid
R_0 = r, \nu_0 = \nu)` of the PDMP record-regime process `(R_t, \nu_t)`. -/
@[expose] noncomputable def pdmpTransitionProb {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (ν j : K) (r : ℝ) (B : Set ℝ) (t : ℝ) : ℝ :=
  (pdmpPathLaw lam hlam Q hQ G hG r ν).real
    {ω | pdmpRecordProcess ω t ∈ B ∧ pdmpRegimeProcess ω t = j}

/-- Definitional unfolding of `pdmpTransitionProb`. -/
theorem pdmpTransitionProb_def {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (ν j : K) (r : ℝ) (B : Set ℝ) (t : ℝ) :
    pdmpTransitionProb lam hlam Q hQ G hG ν j r B t =
      (pdmpPathLaw lam hlam Q hQ G hG r ν).real
        {ω | pdmpRecordProcess ω t ∈ B ∧ pdmpRegimeProcess ω t = j} := rfl

/-- Unconditional path measure `\sum_{\nu \in K} \pi_\nu \mathbb{P}_{(r, \nu)}` for initial
regime weights `\pi : K → ℝ` and initial record `r`. -/
@[expose] noncomputable def pdmpUncondPathLaw {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (pi : K → ℝ) (r : ℝ) : Measure (ℕ → PDMPStepState K) :=
  Measure.sum (fun ν : K ↦ ENNReal.ofReal (pi ν) • pdmpPathLaw lam hlam Q hQ G hG r ν)

/-- Definitional unfolding of `pdmpUncondPathLaw`. -/
theorem pdmpUncondPathLaw_def {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (pi : K → ℝ) (r : ℝ) :
    pdmpUncondPathLaw lam hlam Q hQ G hG pi r =
      Measure.sum (fun ν : K ↦ ENNReal.ofReal (pi ν) • pdmpPathLaw lam hlam Q hQ G hG r ν) :=
  rfl

/-- `pdmpUncondPathLaw` is a probability measure whenever `pi` is a probability distribution. -/
theorem isProbabilityMeasure_pdmpUncondPathLaw {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    {pi : K → ℝ} (hpi : IsProbabilityDist pi) (r : ℝ) :
    IsProbabilityMeasure (pdmpUncondPathLaw lam hlam Q hQ G hG pi r) := by
  refine ⟨?_⟩
  rw [pdmpUncondPathLaw_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ν _ ↦ hpi.nonneg ν), hpi.sum_eq_one,
    ENNReal.ofReal_one]

/-- Unconditional transition probability `\mathbb{P}(R_t \in B, \nu_t = j \mid R_0 = r)` given
initial regime distribution `\pi`. -/
noncomputable def pdmpUncondProb {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (pi : K → ℝ) (j : K) (r : ℝ) (B : Set ℝ) (t : ℝ) : ℝ :=
  (pdmpUncondPathLaw lam hlam Q hQ G hG pi r).real
    {ω | pdmpRecordProcess ω t ∈ B ∧ pdmpRegimeProcess ω t = j}

/-- **Unconditional probability law** (Eq. (9)):
`\mathbb{P}(R_t \in B, \nu_t = j \mid R_0 = r) = \sum_{\nu \in K} \pi_\nu P_{\nu j}(r, B, t)`
for every measurable set `B \subseteq \mathbb{R}` and nonnegative initial weights
`\pi_\nu \ge 0`. -/
theorem pdmpUncondProb_eq_sum {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    {pi : K → ℝ} (hpi : ∀ ν, 0 ≤ pi ν) (j : K) (r : ℝ)
    {B : Set ℝ} (hB : MeasurableSet B) (t : ℝ) :
    pdmpUncondProb lam hlam Q hQ G hG pi j r B t =
      ∑ ν : K, pi ν * pdmpTransitionProb lam hlam Q hQ G hG ν j r B t := by
  let E : Set (ℕ → PDMPStepState K) :=
    {ω | pdmpRecordProcess ω t ∈ B ∧ pdmpRegimeProcess ω t = j}
  have hE : MeasurableSet E := measurableSet_pdmpEvent hB j t
  rw [pdmpUncondProb, Measure.real_def, pdmpUncondPathLaw_def, Measure.sum_apply _ hE,
    tsum_fintype]
  simp only [smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun ν _ ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hpi ν), ← Measure.real_def, pdmpTransitionProb_def]

/-- Total-mass normalization of the transition kernel `P_{\nu j}(r, \cdot, t)`: summing over all
target regimes `j \in K` on `[0, 1]` yields `1` whenever `r \in [0, 1]` and each `G_i` is
supported on `[0, 1]`. -/
theorem pdmpTransitionProb_sum_eq_one {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (ν : K) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    ∑ j : K, pdmpTransitionProb lam hlam Q hQ G hG ν j r (Set.Icc (0 : ℝ) 1) t = 1 := by
  let μ := pdmpPathLaw lam hlam Q hQ G hG r ν
  let E : K → Set (ℕ → PDMPStepState K) := fun j ↦
    {ω | pdmpRecordProcess ω t ∈ Set.Icc (0 : ℝ) 1 ∧ pdmpRegimeProcess ω t = j}
  have hE_meas : ∀ j, MeasurableSet (E j) := fun j ↦
    measurableSet_pdmpEvent measurableSet_Icc j t
  have hE_disj : Pairwise (Disjoint on E) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hi hj
    exact hij (hi.2.symm.trans hj.2)
  have hsum_meas : (∑ j : K, μ (E j)) = μ (⋃ j : K, E j) := by
    have hbi := (measure_biUnion_finset (μ := μ) (s := Finset.univ)
      (fun i _ j _ hij ↦ hE_disj hij) (fun j _ ↦ hE_meas j)).symm
    simpa only [Finset.mem_univ, Set.iUnion_true] using hbi
  have hunion_ae : μ (⋃ j : K, E j) = 1 := by
    rw [← prob_compl_eq_zero_iff (MeasurableSet.iUnion hE_meas)]
    refine measure_mono_null (fun ω hω ↦ ?_)
      (ae_iff.mp (pdmpPathLaw_ae_path_properties hlam hQ hG hG_supp hr.2 ν))
    intro hprop
    apply hω
    refine Set.mem_iUnion.mpr ⟨pdmpRegimeProcess ω t, ?_⟩
    exact ⟨⟨hr.1.trans (hprop.2.2.2.2.2.1 t).1, (hprop.2.2.2.2.2.1 t).2⟩, rfl⟩
  have hfin : ∀ j ∈ (Finset.univ : Finset K), μ (E j) ≠ ⊤ := fun j _ ↦ measure_ne_top _ _
  simp only [pdmpTransitionProb_def, Measure.real_def]
  rw [← ENNReal.toReal_sum hfin, hsum_meas, hunion_ae, ENNReal.toReal_one]

end TransitionProbabilities

/-! ### 3. Conditional Expectations, Lemma 1 Scaling, and Renewal Equation -/

section ExpectationsAndRenewal

/-- Conditional expectation `\mathcal{P}_t f(r, \nu) = \mathbb{E}_{(r, \nu)}[f(R_t, \nu_t)]`
for bounded measurable observables `f : PDMPObs K` (`\mathcal{M}_0`). -/
@[expose] noncomputable def pdmpExpectation {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (f : PDMPObs K) (t r : ℝ) (ν : K) : ℝ :=
  ∫ ω, extendPDMPObs f (pdmpRecordProcess ω t) (pdmpRegimeProcess ω t)
    ∂(pdmpPathLaw lam hlam Q hQ G hG r ν)

/-- Definitional unfolding of `pdmpExpectation`. -/
theorem pdmpExpectation_def {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (f : PDMPObs K) (t r : ℝ) (ν : K) :
    pdmpExpectation lam hlam Q hQ G hG f t r ν =
      ∫ ω, extendPDMPObs f (pdmpRecordProcess ω t) (pdmpRegimeProcess ω t)
        ∂(pdmpPathLaw lam hlam Q hQ G hG r ν) := rfl

lemma extendPDMPObs_abs_le {K : Type*} [Fintype K] (f : PDMPObs K) (r : ℝ) (ν : K) :
    |extendPDMPObs f r ν| ≤ ‖f‖ := by
  rw [extendPDMPObs_def]
  exact (BoundedMeasurableIcc.norm_coe_le_norm (f ν) _).trans (norm_le_pi_norm f ν)

lemma measurable_extendPDMPObs_pair {K : Type*} [Finite K]
    [MeasurableSpace K] [MeasurableSingletonClass K] (f : PDMPObs K) :
    Measurable (fun q : ℝ × K ↦ extendPDMPObs f q.1 q.2) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hfin : (fun q : ℝ × K ↦ extendPDMPObs f q.1 q.2) =
      fun q : ℝ × K ↦ ∑ j : K, if q.2 = j then extendPDMPObs f q.1 j else 0 := by
    ext q
    simp
  rw [hfin]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite
    (measurableSet_eq_fun measurable_snd measurable_const)
    ((measurable_extendPDMPObs f j).comp measurable_fst) measurable_const

/-- Uniform sup-norm bound `|\mathbb{E}_{(r, \nu)}[f(R_t, \nu_t)]| \le \|f\|`. -/
theorem pdmpExpectation_abs_le {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (f : PDMPObs K) (t r : ℝ) (ν : K) :
    |pdmpExpectation lam hlam Q hQ G hG f t r ν| ≤ ‖f‖ := by
  rw [pdmpExpectation_def]
  refine abs_integral_le_integral_abs.trans ?_
  have hint1 : Integrable
      (fun ω ↦ |extendPDMPObs f (pdmpRecordProcess ω t) (pdmpRegimeProcess ω t)|)
      (pdmpPathLaw lam hlam Q hQ G hG r ν) :=
    Integrable.of_bound
      (continuous_abs.measurable.comp ((measurable_extendPDMPObs_pair f).comp
        ((measurable_pdmpRecordProcess t).prodMk
          (measurable_pdmpRegimeProcess t)))).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun ω ↦ by simpa using extendPDMPObs_abs_le f _ _)
  exact (integral_mono hint1 (integrable_const ‖f‖)
    (fun ω ↦ extendPDMPObs_abs_le f _ _)).trans_eq (by simp)

private lemma recordProcess_eq_init_of_lt_jumpOne (r : ℝ) (ρ T : ℕ → ℝ)
    (hmono : Monotone T) {t : ℝ} (ht : t < T 1) :
    recordProcess r ρ T t = r := by
  rw [recordProcess_def]
  have hzero : ∀ k : ℕ, (if 1 ≤ k ∧ T k ≤ t then recordJumpSize r ρ k else 0) = 0 := by
    intro k
    split_ifs with hk
    · have hle : T 1 ≤ T k := hmono hk.1
      linarith
    · rfl
  simp [hzero]

private lemma regimeProcess_eq_init_of_nonpos_lt_jumpOne {K : Type*} (J : ℕ → K) (T : ℕ → ℝ)
    (hT0 : T 0 = 0) (hmono : Monotone T) {t : ℝ} (ht_nonpos : t ≤ 0) (ht_lt : t < T 1) :
    regimeProcess J T t = J 0 := by
  rcases eq_or_lt_of_le ht_nonpos with rfl | ht_neg
  · exact regimeProcess_eq_of_mem_Ico hmono hT0.le ht_lt
  · rw [regimeProcess_def]
    split_ifs with hex
    · obtain ⟨n, hn, _⟩ := hex
      have h0 : T 0 ≤ T n := hmono (Nat.zero_le n)
      linarith
    · rfl

/-- For any nonpositive time `t \le 0`, `\mathbb{E}_{(r, \nu)}[f(R_t, \nu_t)]` equals
`extendPDMPObs f r \nu`. -/
theorem pdmpExpectation_of_nonpos {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) {t : ℝ} (ht : t ≤ 0) (r : ℝ) (ν : K) :
    pdmpExpectation lam hlam Q hQ G hG f t r ν = extendPDMPObs f r ν := by
  rw [pdmpExpectation_def]
  have hae : ∀ᵐ ω ∂(pdmpPathLaw lam hlam Q hQ G hG r ν),
      extendPDMPObs f (pdmpRecordProcess ω t) (pdmpRegimeProcess ω t) =
        extendPDMPObs f r ν := by
    filter_upwards [pdmpPathLaw_step_relations_ae hlam hQ hG hG_supp r ν] with ω ⟨h0, hstep⟩
    have ht0 : pdmpJumpTime ω 0 = 0 := by rw [pdmpJumpTime_apply, h0]
    have ht_strict : StrictMono (pdmpJumpTime ω) := strictMono_nat_of_lt_succ fun n ↦ (hstep n).1
    have ht1 : t < pdmpJumpTime ω 1 := lt_of_le_of_lt ht (ht0 ▸ ht_strict Nat.zero_lt_one)
    have hr0 : pdmpRecordSeq ω 0 = r := by rw [pdmpRecordSeq_apply, h0]
    have hJ0 : pdmpRegimeSeq ω 0 = ν := by rw [pdmpRegimeSeq_apply, h0]
    rw [pdmpRecordProcess_def, recordProcess_eq_init_of_lt_jumpOne _ _ _ ht_strict.monotone ht1,
      hr0, pdmpRegimeProcess_def,
      regimeProcess_eq_init_of_nonpos_lt_jumpOne _ _ ht0 ht_strict.monotone ht ht1, hJ0]
  rw [integral_congr_ae hae, integral_const, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_smul]

/-- Initial condition at `t = 0`: `z(0, r, \nu) = extendPDMPObs f r \nu`
(Eq. (10)). -/
@[simp]
theorem pdmpExpectation_zero {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) (r : ℝ) (ν : K) :
    pdmpExpectation lam hlam Q hQ G hG f 0 r ν = extendPDMPObs f r ν :=
  pdmpExpectation_of_nonpos lam hlam Q hQ G hG hG_supp f le_rfl r ν

/-- **Expectation-level Lemma 1**: for any initial record `r \in \mathbb{R}`,
`\mathbb{E}_{(r, \nu)}[f(R_t, \nu_t)] = \mathbb{E}_{(0, \nu)}[f(r + (1 - r) R_t^0, \nu_t)]`. -/
theorem pdmpExpectation_record_affine {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) (t r : ℝ) (ν : K) :
    pdmpExpectation lam hlam Q hQ G hG f t r ν =
      ∫ ω, extendPDMPObs f (r + (1 - r) * pdmpRecordProcess ω t) (pdmpRegimeProcess ω t)
        ∂(pdmpPathLaw lam hlam Q hQ G hG 0 ν) := by
  have haff_meas : Measurable (fun (ω : ℕ → PDMPStepState K) (n : ℕ) ↦
      affineStateMap r (ω n)) :=
    measurable_pi_iff.2 fun n ↦ (measurable_affineStateMap r).comp (measurable_pi_apply n)
  have hint_meas : AEStronglyMeasurable (fun ω : ℕ → PDMPStepState K ↦
      extendPDMPObs f (pdmpRecordProcess ω t) (pdmpRegimeProcess ω t))
      ((pdmpPathLaw lam hlam Q hQ G hG 0 ν).map (fun ω n ↦ affineStateMap r (ω n))) :=
    ((measurable_extendPDMPObs_pair f).comp
      ((measurable_pdmpRecordProcess t).prodMk
        (measurable_pdmpRegimeProcess t))).aestronglyMeasurable
  rw [pdmpExpectation_def, ← pdmpPathLaw_map_affineState lam hlam Q hQ G hG r ν,
    integral_map haff_meas.aemeasurable hint_meas]
  refine integral_congr_ae ?_
  filter_upwards [pdmpPathLaw_step_relations_ae hlam hQ hG hG_supp 0 ν] with ω ⟨h0, _⟩
  have hrec0 : pdmpRecordSeq (fun n ↦ affineStateMap r (ω n)) 0 = r := by
    simp [pdmpRecordSeq_apply, h0]
  have hr0 : pdmpRecordSeq ω 0 = 0 := by simp [pdmpRecordSeq_apply, h0]
  have hfrac : pdmpJumpFrac (fun n ↦ affineStateMap r (ω n)) = pdmpJumpFrac ω := rfl
  have htime : pdmpJumpTime (fun n ↦ affineStateMap r (ω n)) = pdmpJumpTime ω := rfl
  have hreg : pdmpRegimeSeq (fun n ↦ affineStateMap r (ω n)) = pdmpRegimeSeq ω := rfl
  simp only [pdmpRecordProcess_def, pdmpRegimeProcess_def, hrec0, hr0, hfrac, htime, hreg]
  rw [lemma1_recordProcess_decomposition r (pdmpJumpFrac ω) (pdmpJumpTime ω) t]
  rfl

lemma measurable_pdmpExpectation_comp {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) (ν : K) {α : Type*} [MeasurableSpace α]
    {τ ρ : α → ℝ} (hτ : Measurable τ) (hρ : Measurable ρ) :
    Measurable (fun x : α ↦ pdmpExpectation lam hlam Q hQ G hG f (τ x) (ρ x) ν) := by
  have hfun : (fun x : α ↦ pdmpExpectation lam hlam Q hQ G hG f (τ x) (ρ x) ν) =
      fun x : α ↦ ∫ ω,
        extendPDMPObs f (ρ x + (1 - ρ x) * pdmpRecordProcess ω (τ x)) (pdmpRegimeProcess ω (τ x))
          ∂(pdmpPathLaw lam hlam Q hQ G hG 0 ν) := by
    ext x
    exact pdmpExpectation_record_affine lam hlam Q hQ G hG hG_supp f (τ x) (ρ x) ν
  rw [hfun]
  let Ψ : (ℕ → PDMPStepState K) → α → ℝ := fun ω x ↦
    extendPDMPObs f (ρ x + (1 - ρ x) * pdmpRecordProcess ω (τ x)) (pdmpRegimeProcess ω (τ x))
  have hΨ_meas : Measurable (Function.uncurry Ψ) := by
    have hrec : Measurable (fun q : (ℕ → PDMPStepState K) × α ↦
        ρ q.2 + (1 - ρ q.2) * pdmpRecordProcess q.1 (τ q.2)) :=
      (hρ.comp measurable_snd).add ((measurable_const.sub (hρ.comp measurable_snd)).mul
        (measurable_pdmpRecordProcess_pair.comp ((hτ.comp measurable_snd).prodMk measurable_fst)))
    have hreg : Measurable (fun q : (ℕ → PDMPStepState K) × α ↦
        pdmpRegimeProcess q.1 (τ q.2)) :=
      measurable_pdmpRegimeProcess_pair.comp ((hτ.comp measurable_snd).prodMk measurable_fst)
    exact (measurable_extendPDMPObs_pair f).comp (hrec.prodMk hreg)
  exact (hΨ_meas.stronglyMeasurable.integral_prod_left).measurable

lemma measurable_integral_pdmpExpectation_update {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) (r : ℝ) (j : K) :
    Measurable (fun u : ℝ ↦
      ∫ ρ, pdmpExpectation lam hlam Q hQ G hG f u (recordUpdate r ρ) j ∂(G j)) := by
  have hmeas : Measurable (Function.uncurry fun (ρ : ℝ) (u : ℝ) ↦
      pdmpExpectation lam hlam Q hQ G hG f u (recordUpdate r ρ) j) :=
    measurable_pdmpExpectation_comp lam hlam Q hQ G hG hG_supp f j
      measurable_snd (measurable_const.add (measurable_fst.mul measurable_const))
  exact (hmeas.stronglyMeasurable.integral_prod_left).measurable

lemma integral_eq_setIntegral_Icc {μ : Measure ℝ}
    (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (g : ℝ → ℝ) :
    ∫ ρ, g ρ ∂μ = ∫ ρ in Set.Icc (0 : ℝ) 1, g ρ ∂μ := by
  have hae : ∀ᵐ ρ ∂μ, ρ ∈ Set.Icc (0 : ℝ) 1 := ae_iff.mpr hμ
  rw [← integral_indicator measurableSet_Icc]
  exact integral_congr_ae (hae.mono fun ρ hρ ↦ (Set.indicator_of_mem hρ g).symm)

lemma integrable_abs_pdmpExpectation_update {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) (u r : ℝ) (j : K) :
    Integrable (fun ρ ↦ |pdmpExpectation lam hlam Q hQ G hG f u (recordUpdate r ρ) j|) (G j) := by
  refine Integrable.of_bound ?_ ‖f‖ (ae_of_all _ fun ρ ↦ by
    simpa using pdmpExpectation_abs_le lam hlam Q hQ G hG f _ _ _)
  exact (continuous_abs.measurable.comp (measurable_pdmpExpectation_comp
    lam hlam Q hQ G hG hG_supp f j measurable_const
    (measurable_const.add (measurable_id.mul measurable_const)))).aestronglyMeasurable

/-- Continuity of `r ↦ \mathbb{E}_{(r, \nu)}[f(R_t, \nu_t)]` on `\mathbb{R}` for fixed `t, \nu`
when `f` is continuous in `r`. -/
theorem continuous_pdmpExpectation_record {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {f : PDMPObs K} (hf : ∀ j, Continuous (f j)) (t : ℝ) (ν : K) :
    Continuous (fun r : ℝ ↦ pdmpExpectation lam hlam Q hQ G hG f t r ν) := by
  have hfun : (fun r : ℝ ↦ pdmpExpectation lam hlam Q hQ G hG f t r ν) =
      fun r : ℝ ↦ ∫ ω,
        extendPDMPObs f (r + (1 - r) * pdmpRecordProcess ω t) (pdmpRegimeProcess ω t)
          ∂(pdmpPathLaw lam hlam Q hQ G hG 0 ν) := by
    ext r
    exact pdmpExpectation_record_affine lam hlam Q hQ G hG hG_supp f t r ν
  rw [hfun]
  refine continuous_of_dominated (bound := fun _ ↦ ‖f‖) ?_ ?_ (integrable_const ‖f‖) ?_
  · intro r
    refine Measurable.aestronglyMeasurable ?_
    exact (measurable_extendPDMPObs_pair f).comp
      ((measurable_const.add (measurable_const.mul
        (measurable_pdmpRecordProcess t))).prodMk (measurable_pdmpRegimeProcess t))
  · intro r
    exact ae_of_all _ fun ω ↦ by simpa using extendPDMPObs_abs_le f _ _
  · refine ae_of_all _ fun ω ↦ (continuous_extendPDMPObs hf (pdmpRegimeProcess ω t)).comp
      (continuous_id.add ((continuous_const.sub continuous_id).mul continuous_const))

private lemma recordState_rezeroTail_eq {K : Type*} (ω : ℕ → PDMPStepState K)
    (hrec0 : pdmpRecordSeq (rezeroTail ω) 0 = recordUpdate (pdmpRecordSeq ω 0) (pdmpJumpFrac ω 1))
    (m : ℕ) :
    recordState (pdmpRecordSeq (rezeroTail ω) 0) (pdmpJumpFrac (rezeroTail ω)) m =
      recordState (pdmpRecordSeq ω 0) (pdmpJumpFrac ω) (m + 1) := by
  rw [hrec0]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [recordState_succ, pdmpJumpFrac_rezeroTail_succ, ih, ← recordState_succ]

private lemma rezeroTail_shift_eval {K : Type*} (ω : ℕ → PDMPStepState K)
    (ht_strict : StrictMono (pdmpJumpTime ω))
    (ht_tend : Filter.Tendsto (pdmpJumpTime ω) Filter.atTop Filter.atTop)
    (hr_rec : ∀ n, pdmpRecordSeq ω n = recordState (pdmpRecordSeq ω 0) (pdmpJumpFrac ω) n)
    {t : ℝ} (ht1 : pdmpJumpTime ω 1 ≤ t) :
    pdmpRecordProcess (rezeroTail ω) (t - pdmpJumpTime ω 1) = pdmpRecordProcess ω t ∧
      pdmpRegimeProcess (rezeroTail ω) (t - pdmpJumpTime ω 1) = pdmpRegimeProcess ω t := by
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp ht_tend) (t + 1)
  have hex : ∃ n : ℕ, pdmpJumpTime ω n ≤ t ∧ t < pdmpJumpTime ω (n + 1) := by
    let S : Finset ℕ := (Finset.range (N + 1)).filter (fun n ↦ pdmpJumpTime ω n ≤ t)
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N),
        (ht_strict.monotone (Nat.zero_le 1)).trans ht1⟩⟩
    let n := S.max' hS_ne
    have hn_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
    refine ⟨n, hn_mem.2, ?_⟩
    by_contra hnot
    have hle : pdmpJumpTime ω (n + 1) ≤ t := not_lt.mp hnot
    have hn1_lt : n + 1 < N + 1 := by
      by_contra hge
      have hNle : N ≤ n + 1 := by omega
      have h1 : t + 1 ≤ pdmpJumpTime ω N := hN N le_rfl
      have h2 : pdmpJumpTime ω N ≤ pdmpJumpTime ω (n + 1) := ht_strict.monotone hNle
      linarith
    have hn1_mem : n + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn1_lt, hle⟩
    have hle_max := Finset.le_max' S (n + 1) hn1_mem
    omega
  obtain ⟨n, hlo, hhi⟩ := hex
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmono_rezero : Monotone (pdmpJumpTime (rezeroTail ω)) := by
    intro a b hab
    rw [pdmpJumpTime_rezeroTail, pdmpJumpTime_rezeroTail]
    exact sub_le_sub_right (ht_strict.monotone (Nat.add_le_add_right hab 1)) _
  have hlo' : pdmpJumpTime (rezeroTail ω) m ≤ t - pdmpJumpTime ω 1 := by
    rw [pdmpJumpTime_rezeroTail]
    exact sub_le_sub_right hlo _
  have hhi' : t - pdmpJumpTime ω 1 < pdmpJumpTime (rezeroTail ω) (m + 1) := by
    rw [pdmpJumpTime_rezeroTail]
    exact sub_lt_sub_right hhi _
  have hrec0 : pdmpRecordSeq (rezeroTail ω) 0 =
      recordUpdate (pdmpRecordSeq ω 0) (pdmpJumpFrac ω 1) := by
    rw [pdmpRecordSeq_rezeroTail_zero]
    have h1 := hr_rec 1
    rw [recordState_succ, recordState_zero] at h1
    exact h1
  have hstate_tail := recordState_rezeroTail_eq ω hrec0 m
  refine ⟨?_, ?_⟩
  · rw [pdmpRecordProcess_def, pdmpRecordProcess_def,
      recordProcess_eq_of_mem_Ico _ _ hmono_rezero hlo' hhi',
      recordProcess_eq_of_mem_Ico _ _ ht_strict.monotone hlo hhi, hstate_tail]
  · rw [pdmpRegimeProcess_def, pdmpRegimeProcess_def,
      regimeProcess_eq_of_mem_Ico hmono_rezero hlo' hhi',
      regimeProcess_eq_of_mem_Ico ht_strict.monotone hlo hhi, pdmpRegimeSeq_rezeroTail]

private lemma setIntegral_Iic_expMeasure {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t)
    (h : ℝ → ℝ) :
    ∫ s in Set.Iic t, h s ∂(expMeasure r) =
      ∫ s in (0 : ℝ)..t, (r * Real.exp (-(r * s))) * h s := by
  have hdens :
      expMeasure r = volume.withDensity (fun x ↦ ENNReal.ofReal (exponentialPDFReal r x)) := rfl
  rw [← integral_indicator measurableSet_Iic, hdens,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_exponentialPDFReal r).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (∫ x, (ENNReal.ofReal (exponentialPDFReal r x)).toReal •
      (Set.Iic t).indicator h x ∂volume) =
      ∫ x, exponentialPDFReal r x * (Set.Iic t).indicator h x ∂volume := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hr _), smul_eq_mul]
  rw [hcongr]
  let φ : ℝ → ℝ := fun s ↦ exponentialPDFReal r s * (Set.Iic t).indicator h s
  have hsupp : Function.support φ ⊆ Set.Icc (0 : ℝ) t := by
    intro s hs
    by_contra hnot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    apply hs
    rcases hnot with hs0 | hts
    · simp [φ, exponentialPDFReal, gammaPDFReal, hs0.not_ge]
    · simp [φ, Set.indicator_of_notMem (Set.notMem_Iic.mpr hts)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs ↦
      Function.notMem_support.mp fun hsup ↦ hs (hsupp hsup)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
  rw [Set.uIoc_of_le ht, Set.mem_Ioc] at hs
  simp [φ, exponentialPDFReal, gammaPDFReal, hs.1.le, hs.2]

private lemma integral_ite_lt_expMeasure {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t)
    (c : ℝ) {h : ℝ → ℝ} (hh : Measurable h) (hbdd : ∃ C, ∀ s ∈ Set.Icc (0 : ℝ) t, |h s| ≤ C) :
    ∫ s, (if t < s then c else h s) ∂(expMeasure r) =
      Real.exp (-(r * t)) * c + ∫ s in (0 : ℝ)..t, (r * Real.exp (-(r * s))) * h s := by
  obtain ⟨C, hC⟩ := hbdd
  have hprob : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h_ae0 : ∀ᵐ s ∂(expMeasure r), 0 ≤ s :=
    (TauCeti.Probability.ae_pos_expMeasure r).mono fun _ hs ↦ hs.le
  have hint_oi : IntegrableOn (fun s ↦ if t < s then c else h s) (Set.Ioi t) (expMeasure r) := by
    refine IntegrableOn.congr_fun (integrableOn_const (C := c)) (fun s hs ↦ ?_)
      measurableSet_Ioi
    exact (ite_eq_left (Set.mem_Ioi.mp hs)).symm
  have hint_ic : IntegrableOn (fun s ↦ if t < s then c else h s) (Set.Iic t) (expMeasure r) := by
    refine Integrable.integrableOn ?_
    refine Integrable.of_bound
      (Measurable.ite measurableSet_Ioi measurable_const hh).aestronglyMeasurable
      (max |c| C) (h_ae0.mono fun s hs ↦ ?_)
    rw [Real.norm_eq_abs]
    split_ifs with hlt
    · exact le_max_left _ _
    · exact (hC s ⟨hs, not_lt.mp hlt⟩).trans (le_max_right _ _)
  have hint_univ : Integrable (fun s ↦ if t < s then c else h s) (expMeasure r) := by
    rw [← integrableOn_univ, ← Set.Ioi_union_Iic]
    exact hint_oi.union hint_ic
  have h1 : ∫ s in Set.Ioi t, (if t < s then c else h s) ∂(expMeasure r) =
      Real.exp (-(r * t)) * c := by
    rw [setIntegral_congr_fun measurableSet_Ioi
        (fun s hs ↦ ite_eq_left (Set.mem_Ioi.mp hs)),
      setIntegral_const, smul_eq_mul, TauCeti.Probability.measureReal_Ioi_expMeasure hr t,
      ite_eq_left ht]
  have h2 : ∫ s in (Set.Ioi t)ᶜ, (if t < s then c else h s) ∂(expMeasure r) =
      ∫ s in (0 : ℝ)..t, (r * Real.exp (-(r * s))) * h s := by
    rw [Set.compl_Ioi, setIntegral_congr_fun measurableSet_Iic
      (fun s hs ↦ ite_eq_right (not_lt.mpr (Set.mem_Iic.mp hs)))]
    exact setIntegral_Iic_expMeasure hr ht h
  rw [← integral_add_compl (s := Set.Ioi t) measurableSet_Ioi hint_univ, h1, h2]

/-- **First-jump renewal Volterra integral equation** for `\mathbb{E}_{(r, \nu)}[f(R_t, \nu_t)]`
on `t \ge 0` (Eq. (10)). -/
theorem pdmpExpectation_renewal_eq {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (ν : K) :
    pdmpExpectation lam hlam Q hQ G hG f t r ν =
      Real.exp (-(lam ν * t)) * extendPDMPObs f r ν +
      ∫ u in (0 : ℝ)..t,
        (lam ν * Real.exp (-(lam ν * (t - u)))) *
          (∑ j : K, Q ν j *
            ∫ ρ in Set.Icc (0 : ℝ) 1,
              pdmpExpectation lam hlam Q hQ G hG f u (recordUpdate r ρ) j ∂(G j)) := by
  let H : ℝ → (ℕ → PDMPStepState K) → ℝ := fun s η ↦
    if t < s then extendPDMPObs f r ν
    else extendPDMPObs f (pdmpRecordProcess η (t - s)) (pdmpRegimeProcess η (t - s))
  have hH_meas : Measurable (fun p : ℝ × (ℕ → PDMPStepState K) ↦ H p.1 p.2) := by
    have hsub : Measurable (fun p : ℝ × (ℕ → PDMPStepState K) ↦ (t - p.1, p.2)) :=
      (measurable_const.sub measurable_fst).prodMk measurable_snd
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
      ((measurable_extendPDMPObs_pair f).comp
        ((measurable_pdmpRecordProcess_pair.comp hsub).prodMk
          (measurable_pdmpRegimeProcess_pair.comp hsub)))
  have hH_bdd : ∀ s η, |H s η| ≤ ‖f‖ := fun s η ↦ by
    dsimp only [H]
    split_ifs <;> exact extendPDMPObs_abs_le f _ _
  have hae_split : ∀ᵐ ω ∂(pdmpPathLaw lam hlam Q hQ G hG r ν),
      extendPDMPObs f (pdmpRecordProcess ω t) (pdmpRegimeProcess ω t) =
        H (pdmpJumpTime ω 1) (rezeroTail ω) := by
    filter_upwards [pdmpPathLaw_step_relations_ae hlam hQ hG hG_supp r ν,
      pdmpJumpTime_tendsto_atTop_ae lam hlam Q hQ G hG hG_supp r ν] with ω ⟨h0, hstep⟩ htend
    have ht0 : pdmpJumpTime ω 0 = 0 := by rw [pdmpJumpTime_apply, h0]
    have hr0 : pdmpRecordSeq ω 0 = r := by rw [pdmpRecordSeq_apply, h0]
    have hJ0 : pdmpRegimeSeq ω 0 = ν := by rw [pdmpRegimeSeq_apply, h0]
    have ht_strict : StrictMono (pdmpJumpTime ω) := strictMono_nat_of_lt_succ fun n ↦ (hstep n).1
    have hrec : ∀ n, pdmpRecordSeq ω n = recordState (pdmpRecordSeq ω 0) (pdmpJumpFrac ω) n := by
      intro n
      induction n with
      | zero => rw [recordState_zero]
      | succ k ih => rw [(hstep k).2.1, ih, recordState_succ]
    dsimp only [H]
    split_ifs with hlt
    · have hrec_eq : pdmpRecordProcess ω t = r := by
        rw [pdmpRecordProcess_def,
          recordProcess_eq_init_of_lt_jumpOne _ _ _ ht_strict.monotone hlt, hr0]
      have hreg_eq : pdmpRegimeProcess ω t = ν := by
        rw [pdmpRegimeProcess_def,
          regimeProcess_eq_of_mem_Ico ht_strict.monotone (ht0 ▸ ht) hlt, hJ0]
      rw [hrec_eq, hreg_eq]
    · have hle : pdmpJumpTime ω 1 ≤ t := not_lt.mp hlt
      obtain ⟨h1, h2⟩ := rezeroTail_shift_eval ω ht_strict htend hrec hle
      rw [h1, h2]
  rw [pdmpExpectation_def, integral_congr_ae hae_split,
    integral_pdmpPathLaw_firstJump lam hlam Q hQ G hG r ν hH_meas ⟨‖f‖, hH_bdd⟩]
  let F : ℝ × K × ℝ → ℝ := fun w ↦
    if t < w.1 then extendPDMPObs f r ν
    else pdmpExpectation lam hlam Q hQ G hG f (t - w.1) (recordUpdate r w.2.2) w.2.1
  have hF_val : ∀ w : ℝ × K × ℝ,
      (∫ η, H w.1 η ∂(pdmpPathLaw lam hlam Q hQ G hG (recordUpdate r w.2.2) w.2.1)) = F w := by
    intro w
    dsimp only [H, F]
    split_ifs
    · simp
    · rfl
  have hF_meas : Measurable F := by
    refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const ?_
    have hsum : (fun w : ℝ × K × ℝ ↦
        pdmpExpectation lam hlam Q hQ G hG f (t - w.1) (recordUpdate r w.2.2) w.2.1) =
        fun w : ℝ × K × ℝ ↦ ∑ j : K, if w.2.1 = j then
          pdmpExpectation lam hlam Q hQ G hG f (t - w.1) (recordUpdate r w.2.2) j else 0 := by
      ext w
      simp
    rw [hsum]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite
      (measurableSet_eq_fun measurable_snd.fst measurable_const)
      (measurable_pdmpExpectation_comp lam hlam Q hQ G hG hG_supp f j
        (measurable_const.sub measurable_fst)
        (measurable_const.add (measurable_snd.snd.mul measurable_const)))
      measurable_const
  have hF_bdd : ∀ w, |F w| ≤ ‖f‖ := fun w ↦ by
    dsimp only [F]
    split_ifs
    · exact extendPDMPObs_abs_le f r ν
    · exact pdmpExpectation_abs_le lam hlam Q hQ G hG f _ _ _
  simp_rw [hF_val]
  rw [integral_pdmpInnovationMeasure hlam hQ hG ν hF_meas ⟨‖f‖, hF_bdd⟩]
  let h : ℝ → ℝ := fun s ↦ ∑ j : K, Q ν j *
    ∫ ρ, pdmpExpectation lam hlam Q hQ G hG f (t - s) (recordUpdate r ρ) j ∂(G j)
  have hh_eq : ∀ s : ℝ, (∑ j : K, Q ν j * ∫ ρ, F (s, j, ρ) ∂(G j)) =
      if t < s then extendPDMPObs f r ν else h s := fun s ↦ by
    split_ifs with hlt
    · simp only [F, hlt, ↓reduceIte, integral_const, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_smul, ← Finset.sum_mul,
        Matrix.sum_row_of_mem_rowStochastic hQ ν, one_mul]
    · exact Finset.sum_congr rfl fun j _ ↦
        congrArg (Q ν j * ·) (integral_congr_ae (ae_of_all _ fun ρ ↦ by simp [F, hlt]))
  have hh_meas : Measurable h :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
      ((measurable_integral_pdmpExpectation_update lam hlam Q hQ G hG hG_supp f r j).comp
        (measurable_const.sub measurable_id))
  have hh_bdd : ∀ s, |h s| ≤ ‖f‖ := fun s ↦ (Finset.abs_sum_le_sum_abs _ _).trans <| by
    calc ∑ j : K, |Q ν j *
          ∫ ρ, pdmpExpectation lam hlam Q hQ G hG f (t - s) (recordUpdate r ρ) j ∂(G j)|
        ≤ ∑ j : K, Q ν j * ‖f‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hQ)]
          refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_)
            (Matrix.nonneg_of_mem_rowStochastic hQ)
          exact (integral_mono
            (integrable_abs_pdmpExpectation_update lam hlam Q hQ G hG hG_supp f (t - s) r j)
            (integrable_const ‖f‖)
            (fun ρ ↦ pdmpExpectation_abs_le lam hlam Q hQ G hG f _ _ _)).trans_eq (by simp)
      _ = ‖f‖ := by rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hQ ν, one_mul]
  simp_rw [hh_eq]
  rw [integral_ite_lt_expMeasure (hlam ν) ht (extendPDMPObs f r ν) hh_meas
    ⟨‖f‖, fun s _ ↦ hh_bdd s⟩]
  congr 1
  let Gfn : ℝ → ℝ := fun u ↦ (lam ν * Real.exp (-(lam ν * (t - u)))) *
    (∑ j : K, Q ν j * ∫ ρ, pdmpExpectation lam hlam Q hQ G hG f u (recordUpdate r ρ) j ∂(G j))
  have hsub_eq : (∫ s in (0 : ℝ)..t, (lam ν * Real.exp (-(lam ν * s))) * h s) =
      ∫ s in (0 : ℝ)..t, Gfn (t - s) :=
    intervalIntegral.integral_congr_ae
      (ae_of_all _ fun s _ ↦ by dsimp [Gfn, h]; rw [sub_sub_cancel])
  rw [hsub_eq, intervalIntegral.integral_comp_sub_left Gfn t, sub_self, sub_zero]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u _ ↦ ?_)
  dsimp only [Gfn]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦
    congrArg (Q ν j * ·) (integral_eq_setIntegral_Icc (hG_supp j) _)

end ExpectationsAndRenewal

end Papers.arxiv_2503_23221
