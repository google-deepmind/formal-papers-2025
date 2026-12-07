module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan De Gregorio, David Sánchez, Raúl
   Toral, "Information-theoretic analysis of temporal dependence in discrete stochastic
   processes: Application to precipitation predictability", arXiv:2510.11276 (v2),
   https://arxiv.org/abs/2510.11276, DOI: https://doi.org/10.1063/5.0307092. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11276.Defs
public import Papers.arxiv_2510_11276.PredictabilityGain
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Higher-Order Stationary Markov Chains and Binary First-Order Geometry

Construction of general $m$-th order stationary Markov chains via sliding-window state space
embeddings (`m ≥ 1`), minimal Markov memory characterization, concrete binary Markov benchmarks of
orders $1$, $2$, and $3$, and analytical geometry of the first-order predictability gain
$\mathcal{G}_0(p_{00}, p_{11})$ for Juan De Gregorio, David Sánchez, and Raúl Toral,
*"Information-theoretic analysis of temporal dependence in discrete stochastic processes:
Application to precipitation predictability"* (`arXiv:2510.11276v2`), formalized under standard
Lean axioms.

## Main declarations

- `orderMarkovKernel`, `invariant_orderMarkovKernel`, `orderMarkovProcess`,
  `isStationaryProcess_orderMarkovProcess`, `blockProb_orderMarkovProcess_le`,
  `blockProb_orderMarkovProcess_ge`, `hasMarkovMemory_orderMarkovProcess`,
  `processMemory_eq_of_hasMarkovMemory`: general $m$-th order stationary Markov chain construction,
  finite-dimensional block laws, and exact minimal memory characterization.
- `fig6Measure`, `fig6Process`, `fig2Measure`, `fig2Process`, `fig1Measure`, `fig1Process`:
  concrete non-degenerate binary Markov chains of orders $2$ (with $\mathcal{G}_0 = 0$), $1$,
  and $3$.
- `binaryFirstOrderGain`, `binaryFirstOrderMeasure`, `binaryFirstOrderProcess`,
  `binaryFirstOrderGain_symm`, `binaryFirstOrderGain_eq_zero_iff`,
  `hasDerivAt_binaryFirstOrderGain`, `strictMonoOn_binaryFirstOrderGain_snd`,
  `strictMonoOn_binaryFirstOrderGain_fst`, `strictAntiOn_binaryFirstOrderGain_snd`,
  `tendsto_binaryFirstOrderGain_one_left`: closed-form $\mathcal{G}_0$, symmetry, i.i.d.
  anti-diagonal characterization, partial derivatives, monotonicity regimes, and boundary limit.

## Source correspondence

Corresponds to Section II, Section IV.C, and Appendix B of
`main_v1.tex` (`arXiv:2510.11276v2`):
- Section II (Fig. 1 `\label{fig:example}`, Fig. 2 `\label{fig:example_prop}`):
  `orderMarkovKernel`, `orderMarkovProcess`, `fig1Measure`, `fig1Process`, `fig2Measure`,
  `fig2Process`.
- Section IV.C (Fig. 4 `\label{fig:all_G0}`): `binaryFirstOrderGain`, `binaryFirstOrderMeasure`,
  `binaryFirstOrderProcess`, `binaryFirstOrderGain_symm`, `binaryFirstOrderGain_eq_zero_iff`,
  `hasDerivAt_binaryFirstOrderGain`, `strictMonoOn_binaryFirstOrderGain_snd`,
  `strictMonoOn_binaryFirstOrderGain_fst`, `strictAntiOn_binaryFirstOrderGain_snd`,
  `tendsto_binaryFirstOrderGain_one_left`.
- Appendix B (Fig. 8 `\label{fig:m=2}`): `fig6Measure`, `fig6Process`,
  `predictabilityGain_fig6Process_zero`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2510_11276

section HigherOrderMarkovChain

/-- Sliding-window shift step on `Fin m → α`, dropping the oldest coordinate and appending `y : α`
at the end. -/
def shiftStep {α : Type*} {m : ℕ} (u : Fin m → α) (y : α) : Fin m → α :=
  fun i : Fin m ↦ if h : i.1 + 1 < m then u ⟨i.1 + 1, h⟩ else y

/-- Definitional expansion of `shiftStep`. -/
lemma shiftStep_def {α : Type*} {m : ℕ} (u : Fin m → α) (y : α) :
    shiftStep u y =
      fun i : Fin m ↦ if h : i.1 + 1 < m then u ⟨i.1 + 1, h⟩ else y := rfl

@[simp]
lemma shiftStep_apply_lt {α : Type*} {m : ℕ} (u : Fin m → α) (y : α)
    {i : Fin m} (hi : i.1 + 1 < m) :
    shiftStep u y i = u ⟨i.1 + 1, hi⟩ := by
  rw [shiftStep_def]; dsimp only; split_ifs; rfl

@[simp]
lemma shiftStep_apply_last {α : Type*} {m : ℕ} (hm : 1 ≤ m) (u : Fin m → α) (y : α) :
    shiftStep u y ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = y := by
  rw [shiftStep_def]; dsimp only; split_ifs with h
  · exact False.elim (by omega)
  · rfl

/-- Characterization of `shiftStep u y = v` via prefix overlap and final coordinate. -/
lemma shiftStep_eq_iff {α : Type*} {m : ℕ} (hm : 1 ≤ m) (u v : Fin m → α) (y : α) :
    shiftStep u y = v ↔
      (∀ i : Fin (m - 1), v ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩) ∧
        y = v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hinit, hlast⟩ ↦ ?_⟩
  · have hi : (⟨i.1, by omega⟩ : Fin m).1 + 1 < m := by dsimp; omega
    simpa [shiftStep_apply_lt u y hi] using (congrFun h ⟨i.1, by omega⟩).symm
  · simpa [shiftStep_apply_last hm] using congrFun h ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  · ext j
    by_cases hj : j.1 + 1 < m
    · rw [shiftStep_apply_lt u y hj]; exact (hinit ⟨j.1, by omega⟩).symm
    · have hj_eq : j = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext (by dsimp; omega)
      subst hj_eq; rw [shiftStep_apply_last hm]; exact hlast

/-- One-step Markov transition kernel on `m`-blocks `Fin m → α` induced by `m`th-order
transition PMF `Q : (Fin m → α) → PMF α`. -/
def orderMarkovKernel {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {m : ℕ}
    (Q : (Fin m → α) → PMF α) : Kernel (Fin m → α) (Fin m → α) :=
  ProbabilityTheory.Kernel.ofPMF fun u ↦ PMF.bind (Q u) fun y ↦ PMF.pure (shiftStep u y)

/-- Definitional expansion of `orderMarkovKernel`. -/
lemma orderMarkovKernel_def {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {m : ℕ}
    (Q : (Fin m → α) → PMF α) :
    orderMarkovKernel Q = ProbabilityTheory.Kernel.ofPMF
      (fun u ↦ PMF.bind (Q u) fun y ↦ PMF.pure (shiftStep u y)) := rfl

/-- `orderMarkovKernel Q` is a Markov kernel. -/
instance isMarkovKernel_orderMarkovKernel {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {m : ℕ}
    (Q : (Fin m → α) → PMF α) :
    IsMarkovKernel (orderMarkovKernel Q) := by
  rw [orderMarkovKernel_def]; infer_instance

/-- Singleton evaluation of `orderMarkovKernel Q` in `ℝ≥0∞`. -/
theorem orderMarkovKernel_apply_singleton_ennreal {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    (Q : (Fin m → α) → PMF α) (u v : Fin m → α) :
    orderMarkovKernel Q u {v} =
      if (∀ i : Fin (m - 1), v ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩)
      then Q u (v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) else 0 := by
  rw [orderMarkovKernel_def, ProbabilityTheory.Kernel.ofPMF_apply_singleton, PMF.bind_apply]
  split_ifs with hinit
  · rw [tsum_eq_single (v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) fun y hy ↦ ?_]
    · simp [PMF.pure_apply, (shiftStep_eq_iff hm u v _).2 ⟨hinit, rfl⟩]
    · have hne : v ≠ shiftStep u y := fun heq ↦
        hy ((shiftStep_eq_iff hm u v y).1 heq.symm).2
      simp [PMF.pure_apply, hne]
  · refine tsum_eq_zero_iff.2 fun y ↦ ?_
    have hne : v ≠ shiftStep u y := fun heq ↦
      hinit ((shiftStep_eq_iff hm u v y).1 heq.symm).1
    simp [PMF.pure_apply, hne]

/-- Invariance of an `m`-block distribution `π` under `orderMarkovKernel Q`. -/
theorem invariant_orderMarkovKernel {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    (Q : (Fin m → α) → PMF α) (π : PMF (Fin m → α))
    (hπ : ∀ v : Fin m → α, π v = ∑ u : Fin m → α,
      π u * (if (∀ i : Fin (m - 1), v ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩)
        then Q u (v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) else 0)) :
    (orderMarkovKernel Q).Invariant π.toMeasure := by
  rw [ProbabilityTheory.Kernel.Invariant, orderMarkovKernel_def, ← PMF.toMeasure_bind]
  congr 1; ext v
  rw [PMF.bind_apply, tsum_fintype, hπ v]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsing := orderMarkovKernel_apply_singleton_ennreal hm Q u v
  rw [orderMarkovKernel_def, ProbabilityTheory.Kernel.ofPMF_apply_singleton] at hsing
  rw [hsing]

/-- Coordinate readout process extracting the first symbol of the `m`-block state at time `n`. -/
def orderMarkovProcess {α : Type*} {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (ω : ℕ → Fin m → α) : α :=
  ω n ⟨0, hm⟩

/-- Definitional expansion of `orderMarkovProcess`. -/
lemma orderMarkovProcess_def {α : Type*} {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (ω : ℕ → Fin m → α) :
    orderMarkovProcess hm n ω = ω n ⟨0, hm⟩ := rfl

/-- Pointwise evaluation of `orderMarkovProcess`. -/
@[simp, grind =]
lemma orderMarkovProcess_apply {α : Type*} {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (ω : ℕ → Fin m → α) :
    orderMarkovProcess hm n ω = ω n ⟨0, hm⟩ := rfl

/-- Strict stationarity of `orderMarkovProcess hm` under `markovChainLaw π.toMeasure
(orderMarkovKernel Q)` for any stationary `m`-block distribution `π`. -/
theorem isStationaryProcess_orderMarkovProcess {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    (Q : (Fin m → α) → PMF α) (π : PMF (Fin m → α))
    (hπ : ∀ v : Fin m → α, π v = ∑ u : Fin m → α,
      π u * (if (∀ i : Fin (m - 1), v ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩)
        then Q u (v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) else 0)) :
    IsStationaryProcess (orderMarkovProcess hm)
      (TauCeti.Probability.markovChainLaw π.toMeasure (orderMarkovKernel Q)) :=
  ((ProbabilityTheory.isStationaryProcess_markovChainLaw_iff π.toMeasure
    (orderMarkovKernel Q)).2 (invariant_orderMarkovKernel hm Q π hπ)).comp_measurable
    (measurable_pi_apply (⟨0, hm⟩ : Fin m))

private lemma ae_shiftStep_orderMarkov {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {m : ℕ}
    (Q : (Fin m → α) → PMF α) (π : PMF (Fin m → α)) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw π.toMeasure (orderMarkovKernel Q)),
      ∀ t : ℕ, ∃ y : α, ω (t + 1) = shiftStep (ω t) y := by
  let μ := TauCeti.Probability.markovChainLaw π.toMeasure (orderMarkovKernel Q)
  rw [ae_all_iff]; intro t
  let S : Set ((Fin m → α) × (Fin m → α)) := {p | ∃ y : α, p.2 = shiftStep p.1 y}
  have hnull : μ {ω | ¬ ∃ y : α, ω (t + 1) = shiftStep (ω t) y} = 0 := by
    change μ ((fun ω : ℕ → Fin m → α ↦ (ω t, ω (t + 1))) ⁻¹' Sᶜ) = 0
    rw [← Measure.map_apply ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))
        MeasurableSet.of_discrete,
      TauCeti.Probability.markovChainLaw_map_pair_succ π.toMeasure (orderMarkovKernel Q) t,
      Measure.compProd_apply MeasurableSet.of_discrete]
    have hzero : ∀ u : Fin m → α, orderMarkovKernel Q u (Prod.mk u ⁻¹' Sᶜ) = 0 := fun u ↦ by
      have hpre : Prod.mk u ⁻¹' Sᶜ = (Set.range (shiftStep u))ᶜ := by ext v; simp [S, eq_comm]
      rw [hpre]
      change ProbabilityTheory.Kernel.ofPMF (fun u' ↦
        PMF.bind (Q u') fun y ↦ PMF.pure (shiftStep u' y)) u (Set.range (shiftStep u))ᶜ = 0
      rw [ProbabilityTheory.Kernel.ofPMF_apply,
        PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete,
        Set.disjoint_compl_right_iff_subset]
      intro v hv; rw [PMF.mem_support_iff, PMF.bind_apply] at hv
      by_contra hnot; refine hv (tsum_eq_zero_iff.2 fun y ↦ ?_)
      have hne : v ≠ shiftStep u y := fun heq ↦ hnot ⟨y, heq.symm⟩
      simp [PMF.pure_apply, hne]
    simp_rw [hzero, lintegral_zero]
  exact ae_iff.2 hnull

private lemma traj_coord_eq_of_shiftStep {α : Type*} {m : ℕ} (hm : 1 ≤ m)
    {ω : ℕ → Fin m → α} (hω : ∀ t : ℕ, ∃ y : α, ω (t + 1) = shiftStep (ω t) y) :
    ∀ (n : ℕ) (hn : n < m) (k : ℕ), ω (k + n) ⟨0, hm⟩ = ω k ⟨n, hn⟩ := by
  intro n; induction n with
  | zero => intro hn k; rfl
  | succ n ih =>
    intro hn k; obtain ⟨y, hy⟩ := hω k
    rw [show k + (n + 1) = (k + 1) + n by omega, ih (by omega) (k + 1), hy,
      shiftStep_apply_lt (ω k) y hn]

/-- Short-block probabilities (`r ≤ m`) of `orderMarkovProcess hm` are marginals of `π`. -/
theorem blockProb_orderMarkovProcess_le {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    (Q : (Fin m → α) → PMF α) (π : PMF (Fin m → α)) {r : ℕ} (hrm : r ≤ m)
    (w : Fin r → α) :
    blockProb (TauCeti.Probability.markovChainLaw π.toMeasure (orderMarkovKernel Q))
      (orderMarkovProcess hm) r w =
      ∑ u : Fin m → α,
        if (∀ i : Fin r, u ⟨i.1, lt_of_lt_of_le i.2 hrm⟩ = w i) then (π u).toReal else 0 := by
  classical
  let μ := TauCeti.Probability.markovChainLaw π.toMeasure (orderMarkovKernel Q)
  have hX : ∀ n, AEMeasurable (orderMarkovProcess hm n) μ := fun n ↦
    ((measurable_pi_apply (⟨0, hm⟩ : Fin m)).comp (measurable_pi_apply n)).aemeasurable
  let S : Set (Fin m → α) := {u | ∀ i : Fin r, u ⟨i.1, lt_of_lt_of_le i.2 hrm⟩ = w i}
  have hae : {ω : ℕ → Fin m → α | ∀ i : Fin r, orderMarkovProcess hm i.1 ω = w i} =ᵐ[μ]
      (fun ω : ℕ → Fin m → α ↦ ω 0) ⁻¹' S := by
    filter_upwards [ae_shiftStep_orderMarkov Q π] with ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, orderMarkovProcess_apply, S]
    refine forall_congr' fun i ↦ ?_
    rw [← traj_coord_eq_of_shiftStep hm hω i.1 (lt_of_lt_of_le i.2 hrm) 0, zero_add]
  have henn : TauCeti.Probability.prefixLaw μ (orderMarkovProcess hm) r {w} = π.toMeasure S := by
    rw [TauCeti.Probability.prefixLaw_singleton_eq_measure hX w, measure_congr hae,
      ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
      TauCeti.Probability.markovChainLaw_map_eval_zero]
  rw [blockProb_def, Measure.real_def, henn, π.toMeasure_apply MeasurableSet.of_discrete,
    tsum_fintype,
    ENNReal.toReal_sum fun u _ ↦ by by_cases hu : u ∈ S <;> simp [hu, π.apply_ne_top u]]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Set.indicator_apply, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
  simp only [S, Set.mem_ofPred_eq]

private def windowWord {α : Type*} {m r : ℕ} (hmr : m ≤ r) (w : Fin r → α)
    (t : Fin (r - m + 1)) : Fin m → α :=
  fun j : Fin m ↦ w ⟨t.1 + j.1, by omega⟩

/-- Long-block probabilities (`m ≤ r`) of `orderMarkovProcess hm` factor as `π` on the initial
`m`-block times the product of `Q` transitions along the `r - m` steps. -/
theorem blockProb_orderMarkovProcess_ge {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {m : ℕ} (hm : 1 ≤ m)
    (Q : (Fin m → α) → PMF α) (π : PMF (Fin m → α)) {r : ℕ} (hmr : m ≤ r)
    (w : Fin r → α) :
    blockProb (TauCeti.Probability.markovChainLaw π.toMeasure (orderMarkovKernel Q))
      (orderMarkovProcess hm) r w =
      (π (fun j : Fin m ↦ w ⟨j.1, lt_of_lt_of_le j.2 hmr⟩)).toReal *
        ∏ t : Fin (r - m),
          (Q (fun j : Fin m ↦ w ⟨t.1 + j.1, by omega⟩) (w ⟨t.1 + m, by omega⟩)).toReal := by
  classical
  let μ := TauCeti.Probability.markovChainLaw π.toMeasure (orderMarkovKernel Q)
  have hX : ∀ n, AEMeasurable (orderMarkovProcess hm n) μ := fun n ↦
    ((measurable_pi_apply (⟨0, hm⟩ : Fin m)).comp (measurable_pi_apply n)).aemeasurable
  let z : Fin (r - m + 1) → (Fin m → α) := windowWord hmr w
  have hae : {ω : ℕ → Fin m → α | ∀ i : Fin r, orderMarkovProcess hm i.1 ω = w i} =ᵐ[μ]
      {ω : ℕ → Fin m → α | ∀ t : Fin (r - m + 1), ω t.1 = z t} := by
    filter_upwards [ae_shiftStep_orderMarkov Q π] with ω hω
    simp only [orderMarkovProcess_apply]
    constructor
    · intro hw t
      ext j; rw [← traj_coord_eq_of_shiftStep hm hω j.1 j.2 t.1]; exact hw ⟨t.1 + j.1, by omega⟩
    · intro hz i
      by_cases hi : i.1 ≤ r - m
      · simpa [z, windowWord] using congrFun (hz ⟨i.1, Nat.lt_succ_of_le hi⟩) ⟨0, hm⟩
      · have hj : i.1 - (r - m) < m := by omega
        have hti := congrFun (hz ⟨r - m, Nat.lt_succ_self (r - m)⟩) ⟨i.1 - (r - m), hj⟩
        dsimp [z, windowWord] at hti
        rw [← traj_coord_eq_of_shiftStep hm hω (i.1 - (r - m)) hj (r - m)] at hti
        simpa [show r - m + (i.1 - (r - m)) = i.1 by omega] using hti
  have hmap : μ {ω : ℕ → Fin m → α | ∀ t : Fin (r - m + 1), ω t.1 = z t} =
      ((μ.map fun ω (t : Fin (r - m + 1)) ↦ ω t.1)) {z} := by
    rw [Measure.map_apply (Measurable.of_eval fun t ↦ measurable_pi_apply t.1)
      (measurableSet_singleton z)]
    congr 1; ext ω; simp [funext_iff, eq_comm]
  have henn : TauCeti.Probability.prefixLaw μ (orderMarkovProcess hm) r {w} =
      π (z 0) * ∏ t : Fin (r - m), Q (z t.castSucc) (w ⟨t.1 + m, by omega⟩) := by
    rw [TauCeti.Probability.prefixLaw_singleton_eq_measure hX w, measure_congr hae, hmap,
      TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    congr 1
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hstep : z t.succ = shiftStep (z t.castSucc) (w ⟨t.1 + m, by omega⟩) := by
      ext j
      by_cases hj : j.1 + 1 < m
      · rw [shiftStep_apply_lt (z t.castSucc) _ hj]
        simp only [z, windowWord, Fin.val_succ, Fin.val_castSucc]
        exact congrArg w (Fin.ext (by dsimp; omega))
      · have hj_eq : j = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext (by dsimp; omega)
        subst hj_eq; rw [shiftStep_apply_last hm]
        simp only [z, windowWord, Fin.val_succ]
        exact congrArg w (Fin.ext (by dsimp; omega))
    rw [hstep, orderMarkovKernel_apply_singleton_ennreal hm]
    split_ifs with hcond
    · rw [shiftStep_apply_last hm]
    · exact False.elim (hcond ((shiftStep_eq_iff hm (z t.castSucc) _ _).1 rfl).1)
  rw [blockProb_def, Measure.real_def, henn, ENNReal.toReal_mul, ENNReal.toReal_prod]
  have hz0 : z 0 = fun j : Fin m ↦ w ⟨j.1, lt_of_lt_of_le j.2 hmr⟩ :=
    funext fun j ↦ congrArg w (Fin.ext (zero_add j.1))
  rw [hz0]; rfl

/-- Exact `m`-block marginal probability of `orderMarkovProcess hm`. -/
theorem blockProb_orderMarkovProcess_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {m : ℕ} (hm : 1 ≤ m)
    (Q : (Fin m → α) → PMF α) (π : PMF (Fin m → α)) (w : Fin m → α) :
    blockProb (TauCeti.Probability.markovChainLaw π.toMeasure (orderMarkovKernel Q))
      (orderMarkovProcess hm) m w = (π w).toReal := by
  rw [blockProb_orderMarkovProcess_ge hm Q π le_rfl w]
  have hempty : IsEmpty (Fin (m - m)) := by rw [Nat.sub_self]; exact Fin.isEmpty
  rw [Fintype.prod_empty, mul_one]

private lemma blockProb_orderMarkovProcess_snoc {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {m : ℕ} (hm : 1 ≤ m)
    (Q : (Fin m → α) → PMF α) (π : PMF (Fin m → α)) {u : ℕ} (hmu : m ≤ u)
    (w : Fin u → α) (y : α) :
    blockProb (TauCeti.Probability.markovChainLaw π.toMeasure (orderMarkovKernel Q))
      (orderMarkovProcess hm) (u + 1) (Fin.snoc w y) =
      blockProb (TauCeti.Probability.markovChainLaw π.toMeasure (orderMarkovKernel Q))
        (orderMarkovProcess hm) u w * (Q (tailBlock hmu w) y).toReal := by
  have hmu1 : m ≤ u + 1 := Nat.le_succ_of_le hmu
  let w' : Fin (u + 1) → α := Fin.snoc w y
  change blockProb _ _ (u + 1) w' = _
  rw [blockProb_orderMarkovProcess_ge hm Q π hmu1 w', blockProb_orderMarkovProcess_ge hm Q π hmu w]
  have hpref : (fun j : Fin m ↦ w' ⟨j.1, lt_of_lt_of_le j.2 hmu1⟩) =
      fun j : Fin m ↦ w ⟨j.1, lt_of_lt_of_le j.2 hmu⟩ := funext fun j ↦ by
    have hij : (⟨j.1, lt_of_lt_of_le j.2 hmu1⟩ : Fin (u + 1)) =
        (⟨j.1, lt_of_lt_of_le j.2 hmu⟩ : Fin u).castSucc := rfl
    simp only [w', hij, Fin.snoc_castSucc]
  rw [hpref]
  let g : ℕ → ℝ := fun t ↦ if ht : t < u + 1 - m then
    (Q (fun j : Fin m ↦ w' ⟨t + j.1, by omega⟩) (w' ⟨t + m, by omega⟩)).toReal else 1
  have h1 : (∏ t : Fin (u + 1 - m),
      (Q (fun j : Fin m ↦ w' ⟨t.1 + j.1, by omega⟩) (w' ⟨t.1 + m, by omega⟩)).toReal) =
      ∏ t ∈ Finset.range (u + 1 - m), g t := by
    rw [← Fin.prod_univ_eq_prod_range g (u + 1 - m)]
    exact Finset.prod_congr rfl fun t _ ↦ by simp [g, t.2]
  have hprod : (∏ t : Fin (u + 1 - m),
      (Q (fun j : Fin m ↦ w' ⟨t.1 + j.1, by omega⟩) (w' ⟨t.1 + m, by omega⟩)).toReal) =
      (∏ t : Fin (u - m),
        (Q (fun j : Fin m ↦ w ⟨t.1 + j.1, by omega⟩) (w ⟨t.1 + m, by omega⟩)).toReal) *
        (Q (tailBlock hmu w) y).toReal := by
    rw [h1, show u + 1 - m = (u - m) + 1 by omega, Finset.prod_range_succ,
      ← Fin.prod_univ_eq_prod_range g (u - m)]
    congr 1
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      simp only [g, dite_eq_left (by omega : t.1 < u + 1 - m)]
      have hblk : (fun j : Fin m ↦ w' ⟨t.1 + j.1, by omega⟩) =
          fun j : Fin m ↦ w ⟨t.1 + j.1, by omega⟩ := funext fun j ↦ by
        have hij : (⟨t.1 + j.1, by omega⟩ : Fin (u + 1)) =
            (⟨t.1 + j.1, by omega⟩ : Fin u).castSucc := rfl
        simp only [w', hij, Fin.snoc_castSucc]
      have hsym : w' ⟨t.1 + m, by omega⟩ = w ⟨t.1 + m, by omega⟩ := by
        have hij : (⟨t.1 + m, by omega⟩ : Fin (u + 1)) =
            (⟨t.1 + m, by omega⟩ : Fin u).castSucc := rfl
        simp only [w', hij, Fin.snoc_castSucc]
      rw [hblk, hsym]
    · simp only [g, dite_eq_left (by omega : u - m < u + 1 - m)]
      have hblk : (fun j : Fin m ↦ w' ⟨u - m + j.1, by omega⟩) = tailBlock hmu w :=
        funext fun j ↦ by
          have hij : (⟨u - m + j.1, by omega⟩ : Fin (u + 1)) =
              (⟨u - m + j.1, by omega⟩ : Fin u).castSucc := rfl
          simp only [w', hij, Fin.snoc_castSucc, tailBlock_apply]
      have hsym : w' ⟨u - m + m, by omega⟩ = y := by
        have hij : (⟨u - m + m, by omega⟩ : Fin (u + 1)) = Fin.last u := by ext; dsimp; omega
        simp only [w', hij, Fin.snoc_last]
      rw [hblk, hsym]
  rw [hprod, mul_assoc]

/-- The coordinate readout process `orderMarkovProcess hm` has Markov memory of order `m`. -/
theorem hasMarkovMemory_orderMarkovProcess {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {m : ℕ} (hm : 1 ≤ m)
    (Q : (Fin m → α) → PMF α) (π : PMF (Fin m → α)) :
    HasMarkovMemory
      (TauCeti.Probability.markovChainLaw π.toMeasure (orderMarkovKernel Q))
      (orderMarkovProcess hm) m := by
  rw [hasMarkovMemory_def]; intro u hmu w y
  rw [blockProb_orderMarkovProcess_snoc hm Q π hmu w y,
    blockProb_orderMarkovProcess_snoc hm Q π le_rfl (tailBlock hmu w) y, tailBlock_self]; ring

end HigherOrderMarkovChain

section BenchmarkProcesses

/-- Minimal Markov memory characterization: if `1 ≤ m`, `HasMarkovMemory μ X m`, and
`¬ HasMarkovMemory μ X (m - 1)`, then `X` has finite memory, `processMemory μ X = m`, and
`0 < predictabilityGain μ X (m - 1)`. -/
theorem processMemory_eq_of_hasMarkovMemory {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : HasMarkovMemory μ X m) (hnot : ¬ HasMarkovMemory μ X (m - 1)) :
    HasFiniteMemory μ X ∧ processMemory μ X = m ∧ 0 < predictabilityGain μ X (m - 1) := by
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm1
  have hzero := (hasMarkovMemory_iff_forall_predictabilityGain_eq_zero hX m).1 hm
  have hpos : 0 < predictabilityGain μ X (m - 1) := by
    refine lt_of_le_of_ne (predictabilityGain_nonneg hX (m - 1)) fun heq ↦ hnot ?_
    rw [← globalNullHyp_iff_hasMarkovMemory hX (m - 1), globalNullHyp_def]
    intro u hu; rcases eq_or_lt_of_le hu with rfl | hlt
    · exact (predictabilityGain_eq_zero_iff_localNullHyp hX (m - 1)).1 heq.symm
    · exact (predictabilityGain_eq_zero_iff_localNullHyp hX u).1 (hzero u (hm_eq ▸ hlt))
  refine ⟨⟨m, hzero⟩, le_antisymm (processMemory_le hzero)
    (le_processMemory ⟨m, hzero⟩ fun η hη ↦ ?_), hpos⟩
  by_contra! hlt
  exact hpos.ne' (hη (m - 1) (Nat.le_pred_of_lt hlt))

/-- Binary probability mass function on `Fin 2` assigning mass `p0` to `0` and `1 - p0` to `1`. -/
def fin2PMF (p0 : ℝ) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun y : Fin 2 ↦ ENNReal.ofReal (if y = 0 then p0 else 1 - p0)) (by
    rw [Fin.sum_univ_two]; simp only [Fin.isValue, ↓reduceIte]
    split_ifs with h
    · exact absurd h (by decide)
    · rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one])

/-- Probability weight assigned to `0 : Fin 2` by `fin2PMF`. -/
@[simp]
lemma fin2PMF_apply_zero (p0 : ℝ) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) :
    (fin2PMF p0 hp0 hp1 0).toReal = p0 := by simp [fin2PMF, hp0]

/-- Probability weight assigned to `1 : Fin 2` by `fin2PMF`. -/
@[simp]
lemma fin2PMF_apply_one (p0 : ℝ) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) :
    (fin2PMF p0 hp0 hp1 1).toReal = 1 - p0 := by
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  simp [fin2PMF, h1, sub_nonneg.mpr hp1]

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> decide

private lemma fin2PMF_apply_ite (p0 : ℝ) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (y : Fin 2) :
    (fin2PMF p0 hp0 hp1 y).toReal = if y = 0 then p0 else 1 - p0 := by
  rcases fin2_cases y with rfl | rfl <;> simp

/-- Finite probability mass function built from nonnegative real weights summing to `1`. -/
def realPMF {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hsum : ∑ a, w a = 1) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a))
    (by rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hw a, hsum, ENNReal.ofReal_one])

/-- Real-valued probability weight of `realPMF`. -/
@[simp]
lemma realPMF_toReal {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hsum : ∑ a, w a = 1) (a : α) :
    (realPMF w hw hsum a).toReal = w a := by simp [realPMF, hw a]

private lemma sum_fin_succ {α M : Type*} [Fintype α] [AddCommMonoid M] (n : ℕ)
    (f : (Fin (n + 1) → α) → M) :
    ∑ u : Fin (n + 1) → α, f u = ∑ x : α, ∑ v : Fin n → α, f (Fin.cons x v) := by
  let e : α × (Fin n → α) ≃ (Fin (n + 1) → α) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun w ↦ (w 0, tailBlock (Nat.le_succ n) w)
      left_inv := fun p ↦ by
        ext i
        · rfl
        · simp only [tailBlock_apply]
          have hi : (⟨(n + 1) - n + i.1, by omega⟩ : Fin (n + 1)) = i.succ :=
            Fin.ext (by dsimp; omega)
          rw [hi, Fin.cons_succ]
      right_inv := fun w ↦ funext fun i ↦ by
        induction i using Fin.cases with
        | zero => rfl
        | succ j =>
          dsimp only; rw [Fin.cons_succ, tailBlock_apply]
          exact congrArg w (Fin.ext (by dsimp; omega)) }
  exact (Equiv.sum_comp e f).symm.trans (Fintype.sum_prod_type _)

private lemma sum_fin_zero {α M : Type*} [AddCommMonoid M] [Fintype (Fin 0 → α)]
    (f : (Fin 0 → α) → M) : ∑ u : Fin 0 → α, f u = f Fin.elim0 := by
  rw [Fintype.sum_unique]; congr 1

private lemma sum_fin_one {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : (Fin 1 → α) → M) : ∑ u : Fin 1 → α, f u = ∑ x : α, f (fun _ ↦ x) := by
  rw [sum_fin_succ]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sum_fin_zero]; congr 1; ext i; fin_cases i; rfl

private lemma sum_fin_two {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : (Fin 2 → α) → M) :
    ∑ u : Fin 2 → α, f u = ∑ x : α, ∑ y : α, f (Fin.cons x (Fin.cons y Fin.elim0)) := by
  rw [sum_fin_succ]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [sum_fin_succ]; exact Finset.sum_congr rfl fun y _ ↦ sum_fin_zero _

private lemma sum_fin_three {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : (Fin 3 → α) → M) :
    ∑ u : Fin 3 → α, f u =
      ∑ x : α, ∑ y : α, ∑ z : α, f (Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0))) := by
  rw [sum_fin_succ]; exact Finset.sum_congr rfl fun x _ ↦ sum_fin_two _

private lemma isStationaryProcess_orderMarkovProcess_of_real {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    (Q : (Fin m → α) → PMF α) (π : PMF (Fin m → α))
    (hπ : ∀ v : Fin m → α, (π v).toReal = ∑ u : Fin m → α,
      (π u).toReal * (if (∀ i : Fin (m - 1), v ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩)
        then (Q u (v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)).toReal else 0)) :
    IsStationaryProcess (orderMarkovProcess hm)
      (TauCeti.Probability.markovChainLaw π.toMeasure (orderMarkovKernel Q)) := by
  refine isStationaryProcess_orderMarkovProcess hm Q π fun v ↦ ?_
  have hne_term : ∀ u : Fin m → α,
      (π u * (if (∀ i : Fin (m - 1), v ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩)
        then Q u (v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) else 0)) ≠ ⊤ := fun u ↦ by
    refine ENNReal.mul_ne_top (π.apply_ne_top u) ?_
    split_ifs
    · exact (Q u).apply_ne_top _
    · exact ENNReal.zero_ne_top
  rw [← ENNReal.toReal_eq_toReal_iff' (π.apply_ne_top v)
    (ENNReal.sum_ne_top.2 fun u _ ↦ hne_term u), hπ v, ENNReal.toReal_sum fun u _ ↦ hne_term u]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [ENNReal.toReal_mul]; split_ifs <;> simp

private lemma not_hasMarkovMemory_succ_of_witness {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] (k m : ℕ) (hkm : k + 1 = m)
    (Q : (Fin m → α) → PMF α) (π : PMF (Fin m → α)) (a : α)
    (hne : (π (fun _ ↦ a)).toReal * (Q (fun _ ↦ a) a).toReal *
      (∑ u : Fin m → α,
        if (∀ i : Fin k, u ⟨i.1, by omega⟩ = a) then (π u).toReal else 0) ≠
      (π (fun _ ↦ a)).toReal * (π (fun _ ↦ a)).toReal) :
    ¬ HasMarkovMemory
      (TauCeti.Probability.markovChainLaw π.toMeasure (orderMarkovKernel Q))
      (orderMarkovProcess (by omega : 1 ≤ m)) k := by
  subst hkm; rw [hasMarkovMemory_def]; intro hmem
  let w₀ : Fin (k + 1) → α := fun _ ↦ a
  have hspec := hmem (k + 1) (Nat.le_succ k) w₀ a
  have htail : tailBlock (Nat.le_succ k) w₀ = fun _ : Fin k ↦ a := by
    ext i; simp [w₀, tailBlock_apply]
  have hsnoc : Fin.snoc (fun _ : Fin k ↦ a) a = w₀ := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [w₀]
  rw [blockProb_orderMarkovProcess_snoc (Nat.succ_pos k) Q π le_rfl w₀ a,
    tailBlock_self le_rfl w₀, htail,
    blockProb_orderMarkovProcess_le (Nat.succ_pos k) Q π (Nat.le_succ k) (fun _ : Fin k ↦ a),
    blockProb_orderMarkovProcess_eq (Nat.succ_pos k) Q π w₀, hsnoc,
    blockProb_orderMarkovProcess_eq (Nat.succ_pos k) Q π w₀] at hspec
  exact hne hspec

/-- Second-order transition kernel for the order-$2$ binary benchmark chain `fig6Process`,
with $p(0\mid 0,0) = 1/2$, $p(0\mid 0,1) = 4/5$, $p(0\mid 1,0) = 3/5$, $p(0\mid 1,1) = 6/25$. -/
def fig6Transition : (Fin 2 → Fin 2) → PMF (Fin 2) :=
  fun u ↦
    if u 0 = 0 then
      if u 1 = 0 then fin2PMF (1 / 2) (by norm_num) (by norm_num)
      else fin2PMF (4 / 5) (by norm_num) (by norm_num)
    else
      if u 1 = 0 then fin2PMF (3 / 5) (by norm_num) (by norm_num)
      else fin2PMF (6 / 25) (by norm_num) (by norm_num)

/-- Pointwise evaluation of `fig6Transition`. -/
@[simp]
lemma fig6Transition_apply (u : Fin 2 → Fin 2) :
    fig6Transition u =
      if u 0 = 0 then
        if u 1 = 0 then fin2PMF (1 / 2) (by norm_num) (by norm_num)
        else fin2PMF (4 / 5) (by norm_num) (by norm_num)
      else
        if u 1 = 0 then fin2PMF (3 / 5) (by norm_num) (by norm_num)
        else fin2PMF (6 / 25) (by norm_num) (by norm_num) := rfl

/-- Real-valued stationary $2$-block weights of `fig6Transition`. -/
def fig6StatReal (u : Fin 2 → Fin 2) : ℝ :=
  (if u 0 = 0 then (6 / 11 : ℝ) else 5 / 11) * (if u 1 = 0 then 6 / 11 else 5 / 11)

/-- Pointwise evaluation of `fig6StatReal`. -/
@[simp]
lemma fig6StatReal_apply (u : Fin 2 → Fin 2) :
    fig6StatReal u =
      (if u 0 = 0 then (6 / 11 : ℝ) else 5 / 11) * (if u 1 = 0 then 6 / 11 else 5 / 11) := rfl

/-- Stationary $2$-block distribution of `fig6Transition` (`π(0,0) = 36/121`,
`π(0,1) = π(1,0) = 30/121`, `π(1,1) = 25/121`, with $1$-block marginals $6/11$ and $5/11$). -/
def fig6Stationary : PMF (Fin 2 → Fin 2) :=
  realPMF fig6StatReal (fun u ↦ by dsimp [fig6StatReal]; split_ifs <;> positivity) (by
    rw [sum_fin_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [fig6StatReal])

/-- Real-valued weights of `fig6Stationary`. -/
@[simp]
lemma fig6Stationary_toReal (u : Fin 2 → Fin 2) :
    (fig6Stationary u).toReal = fig6StatReal u := realPMF_toReal _ _ _ u

/-- Stationary Markov path measure on `ℕ → Fin 2 → Fin 2` for the order-$2$ binary chain. -/
def fig6Measure : Measure (ℕ → Fin 2 → Fin 2) :=
  TauCeti.Probability.markovChainLaw fig6Stationary.toMeasure (orderMarkovKernel fig6Transition)

/-- Definitional expansion of `fig6Measure`. -/
lemma fig6Measure_def :
    fig6Measure =
      TauCeti.Probability.markovChainLaw fig6Stationary.toMeasure
        (orderMarkovKernel fig6Transition) := rfl

/-- Coordinate readout process of the order-$2$ binary benchmark chain. -/
def fig6Process (n : ℕ) (ω : ℕ → Fin 2 → Fin 2) : Fin 2 :=
  orderMarkovProcess (by omega : 1 ≤ 2) n ω

/-- `fig6Measure` is a probability measure. -/
instance isProbabilityMeasure_fig6Measure : IsProbabilityMeasure fig6Measure := by
  rw [fig6Measure]; infer_instance

/-- Strict stationarity of `fig6Process` under `fig6Measure`. -/
theorem isStationaryProcess_fig6Process : IsStationaryProcess fig6Process fig6Measure := by
  refine isStationaryProcess_orderMarkovProcess_of_real (by omega : 1 ≤ 2)
    fig6Transition fig6Stationary fun v ↦ ?_
  rw [fig6Stationary_toReal, sum_fin_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [fig6Stationary_toReal]
  have hv : v = Fin.cons (v 0) (Fin.cons (v 1) Fin.elim0) := by ext i; fin_cases i <;> rfl
  rw [hv]
  rcases fin2_cases (v 0) with hv0 | hv0 <;> rcases fin2_cases (v 1) with hv1 | hv1 <;>
    norm_num [hv0, hv1, fig6StatReal, fig6Transition]

/-- Exact $1$-block stationary marginal distribution of `fig6Process`:
$p(0) = 6/11$ and $p(1) = 5/11$. -/
theorem blockProb_fig6Process_one (w : Fin 1 → Fin 2) :
    blockProb fig6Measure fig6Process 1 w = if w 0 = 0 then 6 / 11 else 5 / 11 := by
  have hproc : fig6Process = orderMarkovProcess (by omega : 1 ≤ 2) := rfl
  rw [fig6Measure, hproc, blockProb_orderMarkovProcess_le (by omega) fig6Transition
    fig6Stationary (by omega) w, sum_fin_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [fig6Stationary_toReal]
  rcases fin2_cases (w 0) with hw | hw <;> norm_num [fig6StatReal, hw]

/-- `fig6Process` has Markov memory of order $2$. -/
theorem hasMarkovMemory_fig6Process_two : HasMarkovMemory fig6Measure fig6Process 2 :=
  hasMarkovMemory_orderMarkovProcess (by omega) fig6Transition fig6Stationary

/-- `fig6Process` does not have Markov memory of order $1$. -/
theorem not_hasMarkovMemory_fig6Process_one : ¬ HasMarkovMemory fig6Measure fig6Process 1 := by
  refine not_hasMarkovMemory_succ_of_witness 1 2 rfl fig6Transition fig6Stationary 0 ?_
  rw [sum_fin_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [fig6Stationary_toReal]; norm_num [fig6StatReal, fig6Transition]

/-- Minimal memory order of `fig6Process` is $2$, with $\mathcal{G}_1 > 0$. -/
theorem processMemory_fig6Process :
    HasFiniteMemory fig6Measure fig6Process ∧
      processMemory fig6Measure fig6Process = 2 ∧
      0 < predictabilityGain fig6Measure fig6Process 1 :=
  processMemory_eq_of_hasMarkovMemory isStationaryProcess_fig6Process (by omega)
    hasMarkovMemory_fig6Process_two not_hasMarkovMemory_fig6Process_one

/-- Zero-order predictability gain vanishes identically for `fig6Process` ($\mathcal{G}_0 = 0$). -/
theorem predictabilityGain_fig6Process_zero :
    predictabilityGain fig6Measure fig6Process 0 = 0 := by
  rw [predictabilityGain_eq_zero_iff_localNullHyp isStationaryProcess_fig6Process 0,
    localNullHyp_def]
  intro w y
  have hw_eq : w = fun _ : Fin 1 ↦ w 0 := funext fun i ↦ congrArg w (Fin.ext (by omega))
  rw [hw_eq]
  have h1 := blockProb_fig6Process_one (fun _ : Fin 1 ↦ w 0)
  have h2 : blockProb fig6Measure fig6Process 1
      (Fin.snoc (tailBlock (Nat.le_succ 0) (fun _ : Fin 1 ↦ w 0)) y) =
      if y = 0 then 6 / 11 else 5 / 11 := by
    have h0' : (0 : Fin 1) = Fin.last 0 := rfl; rw [blockProb_fig6Process_one, h0', Fin.snoc_last]
  have h0 := blockProb_zero_eq_one fig6Measure fig6Process
    (tailBlock (Nat.le_succ 0) (fun _ : Fin 1 ↦ w 0))
  have hproc : fig6Process = orderMarkovProcess (by omega : 1 ≤ 2) := rfl
  have h3 : blockProb fig6Measure fig6Process 2 (Fin.snoc (fun _ : Fin 1 ↦ w 0) y) =
      (if w 0 = 0 then (6 / 11 : ℝ) else 5 / 11) * (if y = 0 then 6 / 11 else 5 / 11) := by
    rw [fig6Measure, hproc, blockProb_orderMarkovProcess_eq (by omega)
      fig6Transition fig6Stationary, fig6Stationary_toReal, fig6StatReal]
    have h0' : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
    have h1' : (1 : Fin 2) = Fin.last 1 := rfl
    rw [h0', Fin.snoc_castSucc, h1', Fin.snoc_last]
  rw [h3, h0, h1, h2, mul_one]

/-- First-order transition kernel for the order-$1$ binary benchmark chain `fig2Process`,
with $p(0\mid 0) = 3/4$ and $p(1\mid 1) = 2/3$ ($p(0\mid 1) = 1/3$). -/
def fig2Transition : (Fin 1 → Fin 2) → PMF (Fin 2) :=
  fun u ↦ if u 0 = 0 then fin2PMF (3 / 4) (by norm_num) (by norm_num)
    else fin2PMF (1 / 3) (by norm_num) (by norm_num)

/-- Real-valued stationary $1$-block weights of `fig2Transition`. -/
def fig2StatReal (u : Fin 1 → Fin 2) : ℝ := if u 0 = 0 then 4 / 7 else 3 / 7

/-- Stationary $1$-block distribution of `fig2Transition` (`π(0) = 4/7`, `π(1) = 3/7`). -/
def fig2Stationary : PMF (Fin 1 → Fin 2) :=
  realPMF fig2StatReal (fun u ↦ by dsimp [fig2StatReal]; split_ifs <;> positivity) (by
    rw [sum_fin_one, Fin.sum_univ_two]; norm_num [fig2StatReal])

@[simp]
private lemma fig2Stationary_toReal (u : Fin 1 → Fin 2) :
    (fig2Stationary u).toReal = fig2StatReal u := realPMF_toReal _ _ _ u

/-- Stationary Markov path measure on `ℕ → Fin 1 → Fin 2` for the order-$1$ binary chain. -/
def fig2Measure : Measure (ℕ → Fin 1 → Fin 2) :=
  TauCeti.Probability.markovChainLaw fig2Stationary.toMeasure (orderMarkovKernel fig2Transition)

/-- Coordinate readout process of the order-$1$ binary benchmark chain. -/
def fig2Process (n : ℕ) (ω : ℕ → Fin 1 → Fin 2) : Fin 2 := orderMarkovProcess le_rfl n ω

/-- `fig2Measure` is a probability measure. -/
instance isProbabilityMeasure_fig2Measure : IsProbabilityMeasure fig2Measure := by
  rw [fig2Measure]; infer_instance

/-- Strict stationarity of `fig2Process` under `fig2Measure`. -/
theorem isStationaryProcess_fig2Process : IsStationaryProcess fig2Process fig2Measure := by
  refine isStationaryProcess_orderMarkovProcess_of_real le_rfl
    fig2Transition fig2Stationary fun v ↦ ?_
  rw [fig2Stationary_toReal, sum_fin_one, Fin.sum_univ_two]; simp only [fig2Stationary_toReal]
  have hv : v = fun _ ↦ v 0 := funext fun i ↦ by fin_cases i; rfl
  rw [hv]; rcases fin2_cases (v 0) with hv0 | hv0 <;> norm_num [hv0, fig2StatReal, fig2Transition]

/-- Minimal memory order of `fig2Process` is $1$, with $\mathcal{G}_0 > 0$. -/
theorem processMemory_fig2Process :
    HasFiniteMemory fig2Measure fig2Process ∧
      processMemory fig2Measure fig2Process = 1 ∧
      0 < predictabilityGain fig2Measure fig2Process 0 := by
  refine processMemory_eq_of_hasMarkovMemory isStationaryProcess_fig2Process le_rfl
    (hasMarkovMemory_orderMarkovProcess le_rfl fig2Transition fig2Stationary) ?_
  refine not_hasMarkovMemory_succ_of_witness 0 1 rfl fig2Transition fig2Stationary 0 ?_
  rw [sum_fin_one, Fin.sum_univ_two]; simp only [fig2Stationary_toReal]
  norm_num [fig2StatReal, fig2Transition]

/-- Two-branch binary `PMF` selector used in defining concrete transition tables. -/
@[reducible]
def fig2Leaf (c : Fin 2) (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) :
    PMF (Fin 2) := if c = 0 then fin2PMF a ha0 ha1 else fin2PMF b hb0 hb1

/-- Third-order transition kernel for the order-$3$ binary benchmark chain `fig1Process`. -/
def fig1Transition : (Fin 3 → Fin 2) → PMF (Fin 2) :=
  fun u ↦
    if u 0 = 0 then
      if u 1 = 0 then fig2Leaf (u 2) (3 / 4) (2 / 3) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      else fig2Leaf (u 2) (3 / 5) (5 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    else
      if u 1 = 0 then fig2Leaf (u 2) (1 / 4) (1 / 3) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      else fig2Leaf (u 2) (2 / 5) (3 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Uniform stationary $3$-block distribution of `fig1Transition` (`π ≡ 1/8`). -/
def fig1Stationary : PMF (Fin 3 → Fin 2) :=
  realPMF (fun _ ↦ 1 / 8) (fun _ ↦ by norm_num) (by
    rw [sum_fin_three, Fin.sum_univ_two]; simp_rw [Fin.sum_univ_two]; norm_num)

@[simp]
private lemma fig1Stationary_toReal (u : Fin 3 → Fin 2) :
    (fig1Stationary u).toReal = 1 / 8 := realPMF_toReal _ _ _ u

/-- Stationary Markov path measure on `ℕ → Fin 3 → Fin 2` for the order-$3$ binary chain. -/
def fig1Measure : Measure (ℕ → Fin 3 → Fin 2) :=
  TauCeti.Probability.markovChainLaw fig1Stationary.toMeasure (orderMarkovKernel fig1Transition)

/-- Coordinate readout process of the order-$3$ binary benchmark chain. -/
def fig1Process (n : ℕ) (ω : ℕ → Fin 3 → Fin 2) : Fin 2 :=
  orderMarkovProcess (by omega : 1 ≤ 3) n ω

/-- `fig1Measure` is a probability measure. -/
instance isProbabilityMeasure_fig1Measure : IsProbabilityMeasure fig1Measure := by
  rw [fig1Measure]; infer_instance

@[simp]
private lemma fin3_cons_zero {α : Type*} (x y z : α) :
    @Fin.cons 2 (fun _ ↦ α) x
      (@Fin.cons 1 (fun _ ↦ α) y (@Fin.cons 0 (fun _ ↦ α) z Fin.elim0)) 0 = x := rfl

@[simp]
private lemma fin3_cons_one {α : Type*} (x y z : α) :
    @Fin.cons 2 (fun _ ↦ α) x
      (@Fin.cons 1 (fun _ ↦ α) y (@Fin.cons 0 (fun _ ↦ α) z Fin.elim0)) 1 = y := rfl

@[simp]
private lemma fin3_cons_two {α : Type*} (x y z : α) :
    @Fin.cons 2 (fun _ ↦ α) x
      (@Fin.cons 1 (fun _ ↦ α) y (@Fin.cons 0 (fun _ ↦ α) z Fin.elim0)) 2 = z := rfl

/-- Strict stationarity of `fig1Process` under `fig1Measure`. -/
theorem isStationaryProcess_fig1Process : IsStationaryProcess fig1Process fig1Measure := by
  refine isStationaryProcess_orderMarkovProcess_of_real (by omega : 1 ≤ 3)
    fig1Transition fig1Stationary fun v ↦ ?_
  rw [fig1Stationary_toReal, sum_fin_three, Fin.sum_univ_two]; simp_rw [Fin.sum_univ_two]
  simp only [fig1Stationary_toReal, Nat.reduceSub, Fin.forall_fin_two,
    fin3_cons_zero, fin3_cons_one, fin3_cons_two, fig1Transition, fig2Leaf]
  have hv : v = Fin.cons (v 0) (Fin.cons (v 1) (Fin.cons (v 2) Fin.elim0)) := by
    ext i; fin_cases i <;> rfl
  rw [hv]
  rcases fin2_cases (v 0) with hv0 | hv0 <;> rcases fin2_cases (v 1) with hv1 | hv1 <;>
    rcases fin2_cases (v 2) with hv2 | hv2 <;> · simp only [hv0, hv1, hv2]; norm_num

/-- Minimal memory order of `fig1Process` is $3$, with $\mathcal{G}_2 > 0$. -/
theorem processMemory_fig1Process :
    HasFiniteMemory fig1Measure fig1Process ∧
      processMemory fig1Measure fig1Process = 3 ∧
      0 < predictabilityGain fig1Measure fig1Process 2 := by
  refine processMemory_eq_of_hasMarkovMemory isStationaryProcess_fig1Process (by omega)
    (hasMarkovMemory_orderMarkovProcess (by omega) fig1Transition fig1Stationary) ?_
  refine not_hasMarkovMemory_succ_of_witness 2 3 rfl fig1Transition fig1Stationary 0 ?_
  rw [sum_fin_three, Fin.sum_univ_two]; simp_rw [Fin.sum_univ_two]
  simp only [fig1Stationary_toReal, Fin.forall_fin_two, fig1Transition, fig2Leaf]; norm_num

end BenchmarkProcesses

section BinaryFirstOrderGeometry

/-- Closed-form zero-order predictability gain $\mathcal{G}_0(p_{00}, p_{11})$ of a binary
first-order Markov chain parameterized by its diagonal transition probabilities `p00 = p(0|0)`
and `p11 = p(1|1)`. -/
def binaryFirstOrderGain (p00 p11 : ℝ) : ℝ :=
  let d := 2 - p00 - p11; let pi0 := (1 - p11) / d; let pi1 := (1 - p00) / d
  pi0 * (p00 * Real.log (p00 / pi0) + (1 - p00) * Real.log ((1 - p00) / pi1)) +
    pi1 * ((1 - p11) * Real.log ((1 - p11) / pi0) + p11 * Real.log (p11 / pi1))

/-- Definitional expansion of `binaryFirstOrderGain`. -/
lemma binaryFirstOrderGain_def (p00 p11 : ℝ) :
    binaryFirstOrderGain p00 p11 =
      let d := 2 - p00 - p11; let pi0 := (1 - p11) / d; let pi1 := (1 - p00) / d
      pi0 * (p00 * Real.log (p00 / pi0) + (1 - p00) * Real.log ((1 - p00) / pi1)) +
        pi1 * ((1 - p11) * Real.log ((1 - p11) / pi0) + p11 * Real.log (p11 / pi1)) := rfl

/-- Symmetry of `binaryFirstOrderGain` under swapping states `0` and `1`:
$\mathcal{G}_0(p_{00}, p_{11}) = \mathcal{G}_0(p_{11}, p_{00})$. -/
theorem binaryFirstOrderGain_symm (p00 p11 : ℝ) :
    binaryFirstOrderGain p00 p11 = binaryFirstOrderGain p11 p00 := by
  simp only [binaryFirstOrderGain_def, sub_right_comm (2 : ℝ) p00 p11]; ring

/-- Clamping map onto `[0, 1]` used to totalize probability parameters. -/
def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Lower bound `0 ≤ clampUnit x`. -/
lemma clampUnit_nonneg (x : ℝ) : 0 ≤ clampUnit x := le_max_left 0 _

/-- Upper bound `clampUnit x ≤ 1`. -/
lemma clampUnit_le_one (x : ℝ) : clampUnit x ≤ 1 := max_le zero_le_one (min_le_left 1 x)

private lemma clampUnit_eq_self {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : clampUnit x = x := by
  rw [clampUnit, min_eq_right hx1, max_eq_right hx0]

/-- Transition kernel `Q : (Fin 1 → Fin 2) → PMF (Fin 2)` of a binary first-order Markov chain
with diagonal transition probabilities `p00 = p(0|0)` and `p11 = p(1|1)`. -/
def binaryFirstOrderTransition (p00 p11 : ℝ) : (Fin 1 → Fin 2) → PMF (Fin 2) :=
  fun u ↦ if u 0 = 0
    then fin2PMF (clampUnit p00) (clampUnit_nonneg p00) (clampUnit_le_one p00)
    else fin2PMF (clampUnit (1 - p11)) (clampUnit_nonneg _) (clampUnit_le_one _)

/-- Stationary $1$-block distribution `π : PMF (Fin 1 → Fin 2)` of a binary first-order Markov
chain with diagonal transition probabilities `p00` and `p11`. -/
def binaryFirstOrderStatPMF (p00 p11 : ℝ) : PMF (Fin 1 → Fin 2) :=
  let pi0 := clampUnit ((1 - p11) / (2 - p00 - p11))
  (fin2PMF pi0 (clampUnit_nonneg _) (clampUnit_le_one _)).map (fun a (_ : Fin 1) ↦ a)

/-- Latent first-order Markov path measure on `ℕ → Fin 1 → Fin 2` underlying
`binaryFirstOrderMeasure`. -/
abbrev binaryFirstOrderLatentMeasure (p00 p11 : ℝ) : Measure (ℕ → Fin 1 → Fin 2) :=
  TauCeti.Probability.markovChainLaw (binaryFirstOrderStatPMF p00 p11).toMeasure
    (orderMarkovKernel (binaryFirstOrderTransition p00 p11))

/-- Path measure on `ℕ → Fin 2` of a binary first-order Markov chain with diagonal transition
probabilities `p00` and `p11`, induced by projecting `orderMarkovKernel` from `Fin 1 → Fin 2`. -/
def binaryFirstOrderMeasure (p00 p11 : ℝ) : Measure (ℕ → Fin 2) :=
  (binaryFirstOrderLatentMeasure p00 p11).map (fun ω n ↦ ω n 0)

/-- Coordinate process on `ℕ → Fin 2`. -/
def binaryFirstOrderProcess (n : ℕ) (ω : ℕ → Fin 2) : Fin 2 := ω n

/-- `binaryFirstOrderMeasure p00 p11` is a probability measure. -/
instance isProbabilityMeasure_binaryFirstOrderMeasure (p00 p11 : ℝ) :
    IsProbabilityMeasure (binaryFirstOrderMeasure p00 p11) :=
  ⟨by
    let φ : (ℕ → Fin 1 → Fin 2) → (ℕ → Fin 2) := fun ω n ↦ ω n 0
    have hφ : Measurable φ :=
      Measurable.of_eval fun n ↦ (measurable_pi_apply 0).comp (measurable_pi_apply n)
    rw [binaryFirstOrderMeasure, Measure.map_apply hφ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

private lemma binaryFirstOrderStatPMF_toReal (p00 p11 : ℝ) (u : Fin 1 → Fin 2) :
    (binaryFirstOrderStatPMF p00 p11 u).toReal =
      let pi0 := clampUnit ((1 - p11) / (2 - p00 - p11))
      if u 0 = 0 then pi0 else 1 - pi0 := by
  dsimp [binaryFirstOrderStatPMF]; rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
  rcases fin2_cases (u 0) with h0 | h0
  · have hu : u = fun _ ↦ 0 := funext fun i ↦ by fin_cases i; exact h0
    have h01 : (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ (fun _ : Fin 1 ↦ (1 : Fin 2)) :=
      fun h ↦ absurd (congrFun h 0) (by decide)
    subst hu; simp [h01]
  · have hu : u = fun _ ↦ 1 := funext fun i ↦ by fin_cases i; exact h0
    have h10 : (fun _ : Fin 1 ↦ (1 : Fin 2)) ≠ (fun _ : Fin 1 ↦ (0 : Fin 2)) :=
      fun h ↦ absurd (congrFun h 0) (by decide)
    subst hu; simp [h10]

private lemma binaryFirstOrder_latent_stationary {p00 p11 : ℝ}
    (hp00 : p00 ∈ Set.Icc (0 : ℝ) 1) (hp11 : p11 ∈ Set.Icc (0 : ℝ) 1)
    (hden : p00 + p11 < 2) :
    IsStationaryProcess (orderMarkovProcess le_rfl)
      (binaryFirstOrderLatentMeasure p00 p11) := by
  have hd_pos : 0 < 2 - p00 - p11 := by linarith
  let pi0 := (1 - p11) / (2 - p00 - p11)
  have hpi0_nn : 0 ≤ pi0 := div_nonneg (sub_nonneg.mpr hp11.2) hd_pos.le
  have hpi0_le : pi0 ≤ 1 := (div_le_one hd_pos).mpr (by linarith [hp00.2])
  refine isStationaryProcess_orderMarkovProcess_of_real le_rfl
    (binaryFirstOrderTransition p00 p11) (binaryFirstOrderStatPMF p00 p11) fun v ↦ ?_
  rw [binaryFirstOrderStatPMF_toReal, sum_fin_one, Fin.sum_univ_two]
  simp only [binaryFirstOrderStatPMF_toReal, binaryFirstOrderTransition,
    apply_ite (fun f : PMF (Fin 2) ↦ (f (v ⟨1 - 1, Nat.sub_lt zero_lt_one zero_lt_one⟩)).toReal),
    fin2PMF_apply_ite]
  rw [clampUnit_eq_self hpi0_nn hpi0_le, clampUnit_eq_self hp00.1 hp00.2,
    clampUnit_eq_self (sub_nonneg.mpr hp11.2) (sub_le_self 1 hp11.1)]
  rcases fin2_cases (v 0) with hv | hv <;>
    simp only [hv, Fin.isValue, ↓reduceIte, Nat.add_one_sub_one, IsEmpty.forall_iff, tsub_self,
      Fin.zero_eta, one_ne_zero, sub_sub_cancel]
  · change pi0 = pi0 * p00 + (1 - pi0) * (1 - p11); dsimp [pi0]; field_simp [hd_pos.ne']; ring
  · change 1 - pi0 = pi0 * (1 - p00) + (1 - pi0) * p11; dsimp [pi0]; field_simp [hd_pos.ne']; ring

/-- Strict stationarity of `binaryFirstOrderProcess` under `binaryFirstOrderMeasure p00 p11`
for all `(p00, p11) ∈ [0, 1]² \ {(1, 1)}`. -/
theorem isStationaryProcess_binaryFirstOrderProcess {p00 p11 : ℝ}
    (hp00 : p00 ∈ Set.Icc (0 : ℝ) 1) (hp11 : p11 ∈ Set.Icc (0 : ℝ) 1)
    (hden : p00 + p11 < 2) :
    IsStationaryProcess binaryFirstOrderProcess (binaryFirstOrderMeasure p00 p11) := by
  have hstat₀ := binaryFirstOrder_latent_stationary hp00 hp11 hden
  rw [isStationaryProcess_iff] at hstat₀ ⊢
  refine ⟨fun n ↦ (measurable_pi_apply n).aemeasurable, ?_⟩
  have hpath : TauCeti.Probability.pathLaw (binaryFirstOrderMeasure p00 p11)
      binaryFirstOrderProcess =
      TauCeti.Probability.pathLaw (binaryFirstOrderLatentMeasure p00 p11)
        (orderMarkovProcess le_rfl) := by
    rw [TauCeti.Probability.pathLaw_def, TauCeti.Probability.pathLaw_def, binaryFirstOrderMeasure]
    exact Measure.map_id
  rw [hpath]; exact hstat₀.2

private lemma blockProb_binaryFirstOrderProcess (p00 p11 : ℝ) (r : ℕ) (w : Fin r → Fin 2) :
    blockProb (binaryFirstOrderMeasure p00 p11) binaryFirstOrderProcess r w =
      blockProb (binaryFirstOrderLatentMeasure p00 p11) (orderMarkovProcess le_rfl) r w := by
  have hφ : Measurable (fun (ω : ℕ → Fin 1 → Fin 2) n ↦ ω n 0) :=
    Measurable.of_eval fun n ↦ (measurable_pi_apply 0).comp (measurable_pi_apply n)
  have hX0 : ∀ n, AEMeasurable (orderMarkovProcess (le_rfl : 1 ≤ 1) n)
      (binaryFirstOrderLatentMeasure p00 p11) := fun n ↦
    ((measurable_pi_apply 0).comp (measurable_pi_apply n)).aemeasurable
  have hX1 : ∀ n, AEMeasurable (binaryFirstOrderProcess n) (binaryFirstOrderMeasure p00 p11) :=
    fun n ↦ (measurable_pi_apply n).aemeasurable
  rw [blockProb_def, blockProb_def, Measure.real_def, Measure.real_def,
    TauCeti.Probability.prefixLaw_singleton_eq_measure hX1 w,
    TauCeti.Probability.prefixLaw_singleton_eq_measure hX0 w, binaryFirstOrderMeasure]
  have hset : {ω : ℕ → Fin 2 | ∀ i : Fin r, binaryFirstOrderProcess i.1 ω = w i} =
      ⋂ i : Fin r, (fun ω : ℕ → Fin 2 ↦ ω i.1) ⁻¹' {w i} := by
    ext ω; simp [binaryFirstOrderProcess]
  rw [hset, Measure.map_apply hφ (MeasurableSet.iInter fun i ↦
    (measurable_pi_apply i.1) (measurableSet_singleton (w i)))]
  congr 2; ext ω; simp [orderMarkovProcess]

private lemma blockProb_binaryFirstOrder_one {p00 p11 : ℝ}
    (hp00 : p00 ∈ Set.Icc (0 : ℝ) 1) (hp11 : p11 ∈ Set.Icc (0 : ℝ) 1)
    (hden : p00 + p11 < 2) (a : Fin 2) :
    blockProb (binaryFirstOrderLatentMeasure p00 p11) (orderMarkovProcess le_rfl) 1
      (fun _ ↦ a) =
      if a = 0 then (1 - p11) / (2 - p00 - p11) else (1 - p00) / (2 - p00 - p11) := by
  have hd_pos : 0 < 2 - p00 - p11 := by linarith
  rw [blockProb_orderMarkovProcess_eq le_rfl, binaryFirstOrderStatPMF_toReal,
    clampUnit_eq_self (div_nonneg (sub_nonneg.mpr hp11.2) hd_pos.le)
      ((div_le_one hd_pos).mpr (by linarith [hp00.2]))]
  rcases fin2_cases a with rfl | rfl
  · simp
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]; field_simp [hd_pos.ne']; ring

private lemma blockProb_binaryFirstOrder_two {p00 p11 : ℝ}
    (hp00 : p00 ∈ Set.Icc (0 : ℝ) 1) (hp11 : p11 ∈ Set.Icc (0 : ℝ) 1)
    (hden : p00 + p11 < 2) (a b : Fin 2) :
    blockProb (binaryFirstOrderLatentMeasure p00 p11) (orderMarkovProcess le_rfl)
      (0 + 1 + 1) (Fin.snoc (fun _ : Fin 1 ↦ a) b) =
      (if a = 0 then (1 - p11) / (2 - p00 - p11) else (1 - p00) / (2 - p00 - p11)) *
        (if a = 0 then (if b = 0 then p00 else 1 - p00)
          else (if b = 0 then 1 - p11 else p11)) := by
  rw [blockProb_orderMarkovProcess_snoc le_rfl _ _ le_rfl,
    blockProb_binaryFirstOrder_one hp00 hp11 hden a]
  have htail : tailBlock (le_rfl : 1 ≤ 1) (fun _ : Fin 1 ↦ a) = fun _ ↦ a := by
    ext i; fin_cases i; rfl
  rw [htail, binaryFirstOrderTransition]
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    simp [clampUnit_eq_self hp00.1 hp00.2,
      clampUnit_eq_self (sub_nonneg.mpr hp11.2) (sub_le_self 1 hp11.1)]

/-- Under `binaryFirstOrderMeasure p00 p11`, the zero-order predictability gain equals
`binaryFirstOrderGain p00 p11`. -/
theorem predictabilityGain_binaryFirstOrderProcess {p00 p11 : ℝ}
    (hp00 : p00 ∈ Set.Icc (0 : ℝ) 1) (hp11 : p11 ∈ Set.Icc (0 : ℝ) 1)
    (hden : p00 + p11 < 2) :
    predictabilityGain (binaryFirstOrderMeasure p00 p11) binaryFirstOrderProcess 0 =
      binaryFirstOrderGain p00 p11 := by
  have hstat := isStationaryProcess_binaryFirstOrderProcess hp00 hp11 hden
  rw [predictabilityGain_eq_klDiv hstat 0, sum_fin_one, Fin.sum_univ_two]
  simp only [InformationTheory.discreteKLDiv_eq_sum, Fin.sum_univ_two, condTransProb_def,
    blockProb_binaryFirstOrderProcess, blockProb_zero_eq_one, div_one]
  have hsnoc : ∀ a y : Fin 2, Fin.snoc (tailBlock (Nat.le_succ 0) (fun _ : Fin 1 ↦ a)) y =
      fun _ : Fin 1 ↦ y := fun a y ↦
    funext fun i ↦ Fin.cases (@Fin.snoc_last 0 (fun _ ↦ Fin 2) y _) (fun j ↦ Fin.elim0 j) i
  simp only [hsnoc, blockProb_binaryFirstOrder_one hp00 hp11 hden,
    blockProb_binaryFirstOrder_two hp00 hp11 hden, binaryFirstOrderGain_def]
  set pi0 := (1 - p11) / (2 - p00 - p11); set pi1 := (1 - p00) / (2 - p00 - p11)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [↓reduceIte, h10]; congr 1
  · by_cases h0 : pi0 = 0
    · simp [h0]
    · rw [mul_div_cancel_left₀ _ h0, mul_div_cancel_left₀ _ h0]
  · by_cases h1 : pi1 = 0
    · simp [h1]
    · rw [mul_div_cancel_left₀ _ h1, mul_div_cancel_left₀ _ h1]

/-- Characterization of zero predictability gain for binary first-order Markov chains on
`(0, 1)²`: $\mathcal{G}_0(p_{00}, p_{11}) = 0 \iff p_{00} + p_{11} = 1$ (the i.i.d. anti-diagonal
where $p(0\mid 0) = p(0\mid 1)$). -/
theorem binaryFirstOrderGain_eq_zero_iff {p00 p11 : ℝ}
    (hp00 : p00 ∈ Set.Ioo (0 : ℝ) 1) (hp11 : p11 ∈ Set.Ioo (0 : ℝ) 1) :
    binaryFirstOrderGain p00 p11 = 0 ↔ p00 + p11 = 1 := by
  have h00_icc := Ioo_subset_Icc_self hp00; have h11_icc := Ioo_subset_Icc_self hp11
  have hden : p00 + p11 < 2 := by linarith [hp00.2, hp11.2]
  have hd_pos : 0 < 2 - p00 - p11 := by linarith
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let z0 : Fin 1 → Fin 2 := fun _ ↦ 0
    have hspec := (predictabilityGain_eq_zero_iff_localNullHyp
      (isStationaryProcess_binaryFirstOrderProcess h00_icc h11_icc hden) 0).1
      ((predictabilityGain_binaryFirstOrderProcess h00_icc h11_icc hden).trans h) z0 0
    have hsnoc1 : Fin.snoc (tailBlock (Nat.le_succ 0) z0) (0 : Fin 2) = z0 :=
      funext fun i ↦ by
        fin_cases i
        exact @Fin.snoc_last 0 (fun _ ↦ Fin 2) (0 : Fin 2) (tailBlock (Nat.le_succ 0) z0)
    have hbp1 : blockProb (binaryFirstOrderMeasure p00 p11) binaryFirstOrderProcess
        (0 + 1) z0 = (1 - p11) / (2 - p00 - p11) := by
      rw [blockProb_binaryFirstOrderProcess]; dsimp only [z0]
      simpa using blockProb_binaryFirstOrder_one h00_icc h11_icc hden 0
    rw [blockProb_binaryFirstOrderProcess, blockProb_binaryFirstOrderProcess,
      blockProb_binaryFirstOrderProcess, blockProb_zero_eq_one, mul_one, hsnoc1] at hspec
    dsimp only [z0] at hspec
    rw [blockProb_binaryFirstOrder_one h00_icc h11_icc hden 0,
      blockProb_binaryFirstOrder_two h00_icc h11_icc hden 0 0] at hspec
    simp only [↓reduceIte] at hspec
    have hp_eq := mul_left_cancel₀ (div_pos (sub_pos.mpr hp11.2) hd_pos).ne' hspec
    have hp00_eq : p00 = (1 - p11) / (2 - p00 - p11) :=
      hp_eq.trans (by simpa [z0] using hbp1)
    have hcross : p00 * (2 - p00 - p11) = 1 - p11 := by
      conv_lhs => arg 1; rw [hp00_eq]
      exact div_mul_cancel₀ _ hd_pos.ne'
    have hfac : (1 - p00) * (p00 + p11 - 1) = 0 := by linarith
    linarith [(mul_eq_zero.1 hfac).resolve_left (sub_pos.mpr hp00.2).ne']
  · have hp11_eq : p11 = 1 - p00 := by linarith
    rw [binaryFirstOrderGain_def, hp11_eq]; dsimp only
    rw [show 2 - p00 - (1 - p00) = 1 by ring, show 1 - (1 - p00) = p00 by ring,
      div_one, div_one, div_self hp00.1.ne', div_self (sub_pos.mpr hp00.2).ne']; simp

private def binaryGainSplit (a b : ℝ) : ℝ :=
  (a * (1 - b) * (Real.log a - Real.log (1 - b)) +
    b * (1 - a) * (Real.log b - Real.log (1 - a))) / (2 - a - b) +
    Real.log (2 - a - b)

private lemma binaryGainSplit_eq {a b : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    binaryFirstOrderGain a b = binaryGainSplit a b := by
  have ha0 : 0 < a := ha.1; have ha1 : 0 < 1 - a := sub_pos.mpr ha.2
  have hb0 : 0 < b := hb.1; have hb1 : 0 < 1 - b := sub_pos.mpr hb.2
  have hd : 0 < 2 - a - b := by linarith
  rw [binaryFirstOrderGain_def, binaryGainSplit]; dsimp only
  set d := 2 - a - b; set pi0 := (1 - b) / d; set pi1 := (1 - a) / d
  have hq1 : a / pi0 = (a / (1 - b)) * d := by dsimp [pi0]; field_simp [hb1.ne', hd.ne']
  have hq2 : (1 - a) / pi1 = d := by dsimp [pi1]; field_simp [ha1.ne', hd.ne']
  have hq3 : (1 - b) / pi0 = d := by dsimp [pi0]; field_simp [hb1.ne', hd.ne']
  have hq4 : b / pi1 = (b / (1 - a)) * d := by dsimp [pi1]; field_simp [ha1.ne', hd.ne']
  rw [hq1, hq2, hq3, hq4, Real.log_mul (div_pos ha0 hb1).ne' hd.ne',
    Real.log_mul (div_pos hb0 ha1).ne' hd.ne',
    Real.log_div ha0.ne' hb1.ne', Real.log_div hb0.ne' ha1.ne']
  dsimp [pi0, pi1]; field_simp [hd.ne']; ring

/-- Simplified closed form for `binaryFirstOrderGain p00 p11` on `(0, 1)²`:
$$\mathcal{G}_0(p_{00}, p_{11}) = \frac{p_{00}(1 - p_{11}) \log\frac{p_{00}}{1 - p_{11}} +
p_{11}(1 - p_{00}) \log\frac{p_{11}}{1 - p_{00}}}{2 - p_{00} - p_{11}} +
\log(2 - p_{00} - p_{11}).$$ -/
theorem binaryFirstOrderGain_eq_simplified {p00 p11 : ℝ}
    (hp00 : p00 ∈ Set.Ioo (0 : ℝ) 1) (hp11 : p11 ∈ Set.Ioo (0 : ℝ) 1) :
    binaryFirstOrderGain p00 p11 =
      (p00 * (1 - p11) * Real.log (p00 / (1 - p11)) +
        p11 * (1 - p00) * Real.log (p11 / (1 - p00))) / (2 - p00 - p11) +
        Real.log (2 - p00 - p11) := by
  rw [binaryGainSplit_eq hp00 hp11, binaryGainSplit,
    Real.log_div hp00.1.ne' (sub_pos.mpr hp11.2).ne',
    Real.log_div hp11.1.ne' (sub_pos.mpr hp00.2).ne']

/-- Partial derivative of `p11 ↦ binaryFirstOrderGain p00 p11` on `(0, 1)²`. -/
theorem hasDerivAt_binaryFirstOrderGain {p00 p11 : ℝ}
    (hp00 : p00 ∈ Set.Ioo (0 : ℝ) 1) (hp11 : p11 ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ binaryFirstOrderGain p00 x)
      ((1 - p00) / (2 - p00 - p11) ^ 2 *
        (p00 * Real.log ((1 - p11) / p00) +
          (2 - p00) * Real.log (p11 / (1 - p00)))) p11 := by
  have ha0 : 0 < p00 := hp00.1; have ha1 : 0 < 1 - p00 := sub_pos.mpr hp00.2
  have hb0 : 0 < p11 := hp11.1; have hb1 : 0 < 1 - p11 := sub_pos.mpr hp11.2
  have hd : 0 < 2 - p00 - p11 := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) p11 :=
    (hasDerivAt_const p11 (1 : ℝ)).sub (hasDerivAt_id p11)
  have hden : HasDerivAt (fun x : ℝ ↦ 2 - p00 - x) (0 - 1) p11 :=
    (hasDerivAt_const p11 (2 - p00)).sub (hasDerivAt_id p11)
  have htot := ((((((hasDerivAt_const p11 p00).mul h1)).mul
    ((hasDerivAt_const p11 (Real.log p00)).sub (h1.log hb1.ne'))).add
    ((((hasDerivAt_id p11).mul (hasDerivAt_const p11 (1 - p00)))).mul
      (((hasDerivAt_id p11).log hb0.ne').sub (hasDerivAt_const p11 (Real.log (1 - p00)))))).div
    hden hd.ne').add (hden.log hd.ne')
  refine (htot.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hb0 hp11.2)
    fun x hx ↦ binaryGainSplit_eq hp00 hx)).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq,
    Real.log_div hb1.ne' ha0.ne', Real.log_div hb0.ne' ha1.ne']
  field_simp [hb1.ne', hb0.ne', hd.ne']; ring

/-- Partial derivative of `p00 ↦ binaryFirstOrderGain p00 p11` on `(0, 1)²`. -/
theorem hasDerivAt_binaryFirstOrderGain_fst {p00 p11 : ℝ}
    (hp00 : p00 ∈ Set.Ioo (0 : ℝ) 1) (hp11 : p11 ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ binaryFirstOrderGain x p11)
      ((1 - p11) / (2 - p00 - p11) ^ 2 *
        (p11 * Real.log ((1 - p00) / p11) +
          (2 - p11) * Real.log (p00 / (1 - p11)))) p00 := by
  have h := (hasDerivAt_binaryFirstOrderGain hp11 hp00).congr_deriv
    (by rw [show (2 - p11 - p00) ^ 2 = (2 - p00 - p11) ^ 2 by ring])
  simpa only [binaryFirstOrderGain_symm _ p11] using h

private lemma binaryGainAux_hasDerivAt {a y : ℝ} (ha0 : 0 < a) (ha1 : 0 < 1 - a)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun z : ℝ ↦ a * Real.log ((1 - z) / a) + (2 - a) * Real.log (z / (1 - a)))
      (-a / (1 - y) + (2 - a) / y) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ (1 - z) / a) (-1 / a) y := by
    simpa using ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).div_const a
  refine (((hasDerivAt_const y a).mul (h1.log (div_pos (sub_pos.mpr hy.2) ha0).ne')).add
    ((hasDerivAt_const y (2 - a)).mul
      (((hasDerivAt_id y).div_const (1 - a)).log (div_pos hy.1 ha1).ne'))).congr_deriv ?_
  simp only [id_eq]; field_simp [ha0.ne', ha1.ne', (sub_pos.mpr hy.2).ne', hy.1.ne']; ring

private lemma binaryGainAuxDeriv_anti {a y₁ y₂ : ℝ} (ha0 : 0 < a) (ha2 : a < 2)
    (hy₁ : y₁ ∈ Set.Ioo (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Ioo (0 : ℝ) 1) (hy : y₁ < y₂) :
    -a / (1 - y₂) + (2 - a) / y₂ < -a / (1 - y₁) + (2 - a) / y₁ := by
  have h1 := div_lt_div_of_pos_left ha0 (sub_pos.mpr hy₂.2) (sub_lt_sub_left hy 1)
  have h2 := div_lt_div_of_pos_left (sub_pos.mpr ha2) hy₁.1 hy
  simp_rw [neg_div]; linarith

private lemma binaryGainDerivFactor_pos {a x : ℝ}
    (ha : a ∈ Set.Ioo (1 / 2 : ℝ) 1) (hx : x ∈ Set.Ioo (1 - a) a) :
    0 < a * Real.log ((1 - x) / a) + (2 - a) * Real.log (x / (1 - a)) := by
  have ha0 : 0 < a := by linarith [ha.1]
  have ha1 : 0 < 1 - a := sub_pos.mpr ha.2
  let g : ℝ → ℝ := fun y ↦ a * Real.log ((1 - y) / a) + (2 - a) * Real.log (y / (1 - a))
  let g' : ℝ → ℝ := fun y ↦ -a / (1 - y) + (2 - a) / y
  have hsub1 : Set.Icc (1 - a) x ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2, hx.2, ha.2]⟩
  have hsub2 : Set.Icc x a ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun y hy ↦ ⟨by linarith [hy.1, hx.1], by linarith [hy.2, ha.2]⟩
  by_contra! hle
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope g g' hx.1
    (fun y hy ↦ (binaryGainAux_hasDerivAt ha0 ha1 (hsub1 hy)).continuousAt.continuousWithinAt)
    (fun y hy ↦ binaryGainAux_hasDerivAt ha0 ha1 (hsub1 (Ioo_subset_Icc_self hy)))
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope g g' hx.2
    (fun y hy ↦ (binaryGainAux_hasDerivAt ha0 ha1 (hsub2 hy)).continuousAt.continuousWithinAt)
    (fun y hy ↦ binaryGainAux_hasDerivAt ha0 ha1 (hsub2 (Ioo_subset_Icc_self hy)))
  have hg_zero : g (1 - a) = 0 := by simp [g, div_self ha1.ne', div_self ha0.ne']
  have hg_pos : 0 < g a := by
    have hga : g a = 2 * (1 - a) * Real.log (a / (1 - a)) := by
      dsimp [g]; rw [show (1 - a) / a = (a / (1 - a))⁻¹ by rw [inv_div], Real.log_inv]; ring
    rw [hga]
    exact mul_pos (by linarith [ha.2]) (Real.log_pos ((one_lt_div ha1).mpr (by linarith [ha.1])))
  have hc₁_le : g' c₁ ≤ 0 := by
    rw [hs₁, hg_zero, sub_zero]; exact div_nonpos_of_nonpos_of_nonneg hle (sub_pos.mpr hx.1).le
  have hc₂_pos : 0 < g' c₂ := by rw [hs₂]; exact div_pos (by linarith) (sub_pos.mpr hx.2)
  have hanti := binaryGainAuxDeriv_anti ha0 (by linarith [ha.2])
    (hsub1 (Ioo_subset_Icc_self hc₁)) (hsub2 (Ioo_subset_Icc_self hc₂)) (hc₁.2.trans hc₂.1)
  linarith

private lemma binaryGainDerivFactor_neg {a x : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hx : x ∈ Set.Ioo 0 (1 - a)) :
    a * Real.log ((1 - x) / a) + (2 - a) * Real.log (x / (1 - a)) < 0 := by
  have ha0 : 0 < a := ha.1; have ha1 : 0 < 1 - a := sub_pos.mpr ha.2
  let g : ℝ → ℝ := fun y ↦ a * Real.log ((1 - y) / a) + (2 - a) * Real.log (y / (1 - a))
  let g' : ℝ → ℝ := fun y ↦ -a / (1 - y) + (2 - a) / y
  have hsub : Set.Icc x (1 - a) ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun y hy ↦ ⟨by linarith [hy.1, hx.1], by linarith [hy.2, ha.1]⟩
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope g g' hx.2
    (fun y hy ↦ (binaryGainAux_hasDerivAt ha0 ha1 (hsub hy)).continuousAt.continuousWithinAt)
    (fun y hy ↦ binaryGainAux_hasDerivAt ha0 ha1 (hsub (Ioo_subset_Icc_self hy)))
  have h1ma : 0 < g' (1 - a) := by
    have h1 : g' (1 - a) = 1 / (1 - a) := by dsimp [g']; field_simp [ha0.ne', ha1.ne']; ring
    rw [h1]; exact one_div_pos.mpr ha1
  have hanti := binaryGainAuxDeriv_anti ha0 (by linarith [ha.2])
    (hsub (Ioo_subset_Icc_self hc)) ⟨ha1, by linarith [ha.1]⟩ hc.2
  have hg_zero : g (1 - a) = 0 := by simp [g, div_self ha1.ne', div_self ha0.ne']
  have hc_pos : 0 < g' c := by dsimp [g'] at h1ma hanti ⊢; linarith
  rw [hs, hg_zero, zero_sub] at hc_pos
  exact neg_pos.1 ((div_pos_iff_of_pos_right (sub_pos.mpr hx.2)).1 hc_pos)

/-- For `p00 ∈ (1/2, 1)`, `p11 ↦ binaryFirstOrderGain p00 p11` is strictly increasing on
`[1 - p00, p00]`. -/
theorem strictMonoOn_binaryFirstOrderGain_snd {p00 : ℝ} (hp00 : p00 ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    StrictMonoOn (fun p11 ↦ binaryFirstOrderGain p00 p11) (Set.Icc (1 - p00) p00) := by
  have hp00_unit : p00 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp00.1], hp00.2⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc (1 - p00) p00)
    (fun x hx ↦ (hasDerivAt_binaryFirstOrderGain hp00_unit
      ⟨by linarith [hx.1, hp00.2], by linarith [hx.2, hp00.2]⟩).continuousAt.continuousWithinAt)
    (fun x hx ↦ ?_)
  rw [interior_Icc] at hx
  rw [(hasDerivAt_binaryFirstOrderGain hp00_unit
    ⟨by linarith [hx.1, hp00.2], by linarith [hx.2, hp00.2]⟩).deriv]
  exact mul_pos (div_pos (sub_pos.mpr hp00.2) (sq_pos_of_pos (by linarith [hp00.2, hx.2])))
    (binaryGainDerivFactor_pos hp00 hx)

/-- For `p00 ∈ (0, 1)`, `p11 ↦ binaryFirstOrderGain p00 p11` is strictly decreasing on
`(0, 1 - p00]`. -/
theorem strictAntiOn_binaryFirstOrderGain_snd {p00 : ℝ} (hp00 : p00 ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun p11 ↦ binaryFirstOrderGain p00 p11) (Set.Ioc 0 (1 - p00)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (1 - p00))
    (fun x hx ↦ (hasDerivAt_binaryFirstOrderGain hp00
      ⟨hx.1, by linarith [hx.2, hp00.1]⟩).continuousAt.continuousWithinAt)
    (fun x hx ↦ ?_)
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_binaryFirstOrderGain hp00 ⟨hx.1, by linarith [hx.2, hp00.1]⟩).deriv]
  exact mul_neg_of_pos_of_neg
    (div_pos (sub_pos.mpr hp00.2) (sq_pos_of_pos (by linarith [hp00.1, hx.2])))
    (binaryGainDerivFactor_neg hp00 hx)

/-- For `p11 ∈ (1/2, 1)`, `p00 ↦ binaryFirstOrderGain p00 p11` is strictly increasing on
`[1 - p11, p11]`. -/
theorem strictMonoOn_binaryFirstOrderGain_fst {p11 : ℝ} (hp11 : p11 ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    StrictMonoOn (fun p00 ↦ binaryFirstOrderGain p00 p11) (Set.Icc (1 - p11) p11) := by
  simpa only [binaryFirstOrderGain_symm _ p11] using strictMonoOn_binaryFirstOrderGain_snd hp11

/-- For `p11 ∈ (0, 1)`, `p00 ↦ binaryFirstOrderGain p00 p11` is strictly decreasing on
`(0, 1 - p11]`. -/
theorem strictAntiOn_binaryFirstOrderGain_fst {p11 : ℝ} (hp11 : p11 ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun p00 ↦ binaryFirstOrderGain p00 p11) (Set.Ioc 0 (1 - p11)) := by
  simpa only [binaryFirstOrderGain_symm _ p11] using strictAntiOn_binaryFirstOrderGain_snd hp11

/-- Boundary limit as $p_{11} \to 1^-$: for any $p_{00} \in (0, 1)$,
$\lim_{p_{11} \to 1^-} \mathcal{G}_0(p_{00}, p_{11}) = 0$. -/
theorem tendsto_binaryFirstOrderGain_one_left {p00 : ℝ} (hp00 : p00 ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun p11 ↦ binaryFirstOrderGain p00 p11) (𝓝[<] 1) (𝓝 0) := by
  have ha1 : 0 < 1 - p00 := sub_pos.mpr hp00.2
  let F : ℝ → ℝ := fun b ↦
    (p00 * (1 - b) * Real.log p00 + p00 * Real.negMulLog (1 - b) +
      b * (1 - p00) * (Real.log b - Real.log (1 - p00))) / (2 - p00 - b) +
      Real.log (2 - p00 - b)
  have hd_ne : 2 - p00 - 1 ≠ 0 := by linarith [hp00.2]
  have hF_cont : ContinuousAt F 1 :=
    ((((by fun_prop : ContinuousAt (fun b : ℝ ↦ p00 * (1 - b) * Real.log p00) 1).add
      (continuousAt_const.mul (Real.continuous_negMulLog.continuousAt.comp (by fun_prop)))).add
      ((continuousAt_id.mul continuousAt_const).mul
        ((Real.continuousAt_log one_ne_zero).sub continuousAt_const))).div
      (by fun_prop : ContinuousAt (fun b : ℝ ↦ 2 - p00 - b) 1) hd_ne).add
      ((Real.continuousAt_log hd_ne).comp (by fun_prop))
  have hF_val : F 1 = 0 := by
    dsimp [F]; simp only [sub_self, mul_zero, zero_mul, Real.negMulLog_zero, add_zero, zero_add,
      one_mul, Real.log_one, zero_sub]
    rw [show 2 - p00 - 1 = 1 - p00 by ring]; field_simp [ha1.ne']; ring
  refine (hF_val ▸ hF_cont.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun b hb ↦ ?_)
  dsimp only; rw [binaryGainSplit_eq hp00 hb, binaryGainSplit]; dsimp [F]
  rw [Real.negMulLog_def]; ring

end BinaryFirstOrderGeometry

end Papers.arxiv_2510_11276

end
