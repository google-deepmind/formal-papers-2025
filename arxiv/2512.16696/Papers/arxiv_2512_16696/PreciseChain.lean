module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Sangalli, Rick Reubsaet, Erik Quaeghebeur, and Thomas Krak, "Computing Lower and Upper
Hitting Probabilities for Imprecise Markov Chains", arXiv:2512.16696 (v2, 2026-03-17),
https://arxiv.org/abs/2512.16696. Original paper copyright (c) 2025-2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Probability.MarkovChain.PotentialTheory
public import TauCeti.Probability.Kernel.Matrix.Basic

/-!
# Homogeneous Markov Chains, Simple-Path Reachability, and Closed-Form Hitting Probabilities

Foundations for finite-state homogeneous Markov chains and their hitting probabilities from
Sections 2.1–2.4 and Appendix A of Sangalli, Reubsaet, Quaeghebeur, and Krak
(`arXiv:2512.16696v2`): coordinate projections, elementary Markov and time-homogeneity properties,
path laws, simple-path reachability, hitting indicators and minimal Bellman equations, subspace
restrictions and zero-extensions, submatrix and `ℓ_∞`-operator-norm contractions, Neumann-series
fundamental matrices, closed-form hitting probabilities, and monotone simple paths to the target.

## Main declarations
* `Papers.«arxiv-2512.16696».coordProcess`, `Papers.«arxiv-2512.16696».IsMarkovProcess`,
  `Papers.«arxiv-2512.16696».IsTimeHomogeneous`, `Papers.«arxiv-2512.16696».markovMeasure`,
  `Papers.«arxiv-2512.16696».markovStartMeasure`, `Papers.«arxiv-2512.16696».SimpleReaches`,
  `Papers.«arxiv-2512.16696».tfae_simpleReaches`.
* `Papers.«arxiv-2512.16696».hittingIndicator`, `Papers.«arxiv-2512.16696».processHitProb`,
  `Papers.«arxiv-2512.16696».hitProb`, `Papers.«arxiv-2512.16696».nonReachSet`,
  `Papers.«arxiv-2512.16696».hitProb_eq_bellman`, `Papers.«arxiv-2512.16696».isLeast_hitProb`.
* `Papers.«arxiv-2512.16696».vecRestrict`, `Papers.«arxiv-2512.16696».vecExtend`,
  `Papers.«arxiv-2512.16696».opRestrict`, `Papers.«arxiv-2512.16696».matRestrict`,
  `Papers.«arxiv-2512.16696».linftyMatrixCLM`.
* `Papers.«arxiv-2512.16696».vecRestrict_hitProb_eq_inv_one_sub_mulVec`,
  `Papers.«arxiv-2512.16696».exists_simplePath_hitProb_monotone`.

## Source correspondence
Corresponds to `main.tex` (`\label{sec:preli}` and `\label{app1}`):
* `\label{eq:markovprop}`: `coordProcess`, `IsMarkovProcess`, `IsTimeHomogeneous`, `markovMeasure`,
  `markovStartMeasure`, `isMarkovProcess_markovMeasure`, `isTimeHomogeneous_markovMeasure`.
* `\label{def:reach}`, `\label{prop:reachcond}`: `SimpleReaches`, `simpleReaches_iff_of_ne`,
  `tfae_simpleReaches`, `simpleReaches_iff_exists_pow_pos`.
* `\label{prop:hitprob}`, `\label{eq:hitprob}`: `hittingIndicator`, `processHitProb`, `hitProb`,
  `nonReachSet`, `hitProb_eq_one_of_mem`, `hitProb_eq_zero_iff_mem_nonReachSet`,
  `hitProb_eq_bellman`, `isLeast_hitProb`, `hitProb_le_of_superharmonic`.
* `\label{eq:hitprobAc}`, `\label{lemma:rewritehitprob}`: `vecRestrict_mulVec_eq_matRestrict_add`.
* `\label{lemma:412}`: `exists_step_pos_pow_sub_one_pos`.
* `\label{lemma:413}`, `\label{pizza1}`: `matRestrict_pow_mulVec_mono`,
  `matRestrict_pow_mulVec_one_nonneg`, `matRestrict_pow_mulVec_one_le_one`.
* `\label{lemma:414}`, `\label{cor:415}`: `exists_pow_matRestrict_nonReachSet_lt_one`,
  `exists_pow_matRestrict_lt_one`.
* `\label{cor:416}`: `linftyMatrixCLM`, `norm_linftyMatrixCLM_eq_sSup_sphere`,
  `exists_pow_norm_linftyMatrixCLM_matRestrict_lt_one`.
* `\label{lemma:417}`: `tendsto_pow_matRestrict_mulVec_one`, `tendsto_pow_matRestrict_zero`,
  `isUnit_one_sub_matRestrict`, `hasSum_pow_matRestrict`, `inv_one_sub_matRestrict_eq_tsum`,
  `le_inv_one_sub_matRestrict_mulVec_of_le`, `inv_one_sub_matRestrict_mulVec_le_of_le`.
* `\label{prop:418}`: `vecRestrict_hitProb_eq_inv_one_sub_mulVec`,
  `vecRestrict_hitProb_eq_inv_one_sub_mulVec_of_subset`.
* `\label{lemma:419}`: `exists_simplePath_hitProb_monotone`.
-/

@[expose] public section

namespace Papers.arxiv_2512_16696

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology

/-! ### 1. Sample paths, Markov property, path laws, and simple-path reachability (§2.1) -/

section ProcessDefs

/-- Canonical coordinate random variable `X_n(ω) = ω n` on discrete-time path space `ℕ → X`. -/
def coordProcess {X : Type*} (n : ℕ) (ω : ℕ → X) : X := ω n
theorem coordProcess_def {X : Type*} (n : ℕ) : coordProcess (X := X) n = fun ω ↦ ω n := rfl
@[simp, grind =] theorem coordProcess_apply {X : Type*} (n : ℕ) (ω : ℕ → X) :
    coordProcess n ω = ω n := rfl

section MeasurableProcess
variable {X : Type*} [MeasurableSpace X]

@[fun_prop] theorem measurable_coordProcess (n : ℕ) : Measurable (coordProcess (X := X) n) :=
  measurable_pi_apply n

/-- Elementary Markov property for `P` on `ℕ → X` along finite prefixes of positive measure. -/
def IsMarkovProcess (P : Measure (ℕ → X)) : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → X) (y : X), P {ω | ∀ k : Fin (n + 1), ω k = x k} ≠ 0 →
    P[{ω | ω (n + 1) = y} | {ω | ∀ k : Fin (n + 1), ω k = x k}] =
      P[{ω | ω (n + 1) = y} | {ω | ω n = x (Fin.last n)}]
theorem isMarkovProcess_def (P : Measure (ℕ → X)) :
    IsMarkovProcess P ↔ ∀ (n : ℕ) (x : Fin (n + 1) → X) (y : X),
      P {ω | ∀ k : Fin (n + 1), ω k = x k} ≠ 0 →
        P[{ω | ω (n + 1) = y} | {ω | ∀ k : Fin (n + 1), ω k = x k}] =
          P[{ω | ω (n + 1) = y} | {ω | ω n = x (Fin.last n)}] := Iff.rfl
@[grind =] theorem isMarkovProcess_iff {P : Measure (ℕ → X)} :
    IsMarkovProcess P ↔ ∀ (n : ℕ) (x : Fin (n + 1) → X) (y : X),
      P {ω | ∀ k : Fin (n + 1), ω k = x k} ≠ 0 →
        P[{ω | ω (n + 1) = y} | {ω | ∀ k : Fin (n + 1), ω k = x k}] =
          P[{ω | ω (n + 1) = y} | {ω | ω n = x (Fin.last n)}] := Iff.rfl

/-- Elementary time-homogeneity for a measure `P` on `ℕ → X`. -/
def IsTimeHomogeneous (P : Measure (ℕ → X)) : Prop :=
  ∀ (n : ℕ) (x y : X), P {ω | ω n = y} ≠ 0 → P {ω | ω 0 = y} ≠ 0 →
    P[{ω | ω (n + 1) = x} | {ω | ω n = y}] = P[{ω | ω 1 = x} | {ω | ω 0 = y}]
theorem isTimeHomogeneous_def (P : Measure (ℕ → X)) :
    IsTimeHomogeneous P ↔ ∀ (n : ℕ) (x y : X), P {ω | ω n = y} ≠ 0 → P {ω | ω 0 = y} ≠ 0 →
      P[{ω | ω (n + 1) = x} | {ω | ω n = y}] = P[{ω | ω 1 = x} | {ω | ω 0 = y}] := Iff.rfl
@[grind =] theorem isTimeHomogeneous_iff {P : Measure (ℕ → X)} :
    IsTimeHomogeneous P ↔ ∀ (n : ℕ) (x y : X), P {ω | ω n = y} ≠ 0 → P {ω | ω 0 = y} ≠ 0 →
      P[{ω | ω (n + 1) = x} | {ω | ω n = y}] = P[{ω | ω 1 = x} | {ω | ω 0 = y}] := Iff.rfl

end MeasurableProcess
end ProcessDefs

section MarkovMeasure
private lemma measurableSet_coord_eq {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (n : ℕ) (y : X) : MeasurableSet {ω : ℕ → X | ω n = y} :=
  (measurableSet_singleton y).preimage (measurable_pi_apply n)
private lemma eq_top_measurableSpace {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] :
    (‹MeasurableSpace X› : MeasurableSpace X) = ⊤ :=
  MeasurableSpace.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ .of_discrete⟩

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Lift of `T : Matrix X X ℝ` to `Matrix.rowStochastic ℝ≥0 X`, defaulting to `1` outside
`Matrix.rowStochastic ℝ X`. -/
noncomputable def toRowStochasticNNReal (T : Matrix X X ℝ) : Matrix.rowStochastic ℝ≥0 X :=
  let _ := Classical.propDecidable (T ∈ Matrix.rowStochastic ℝ X)
  if hT : T ∈ Matrix.rowStochastic ℝ X then ⟨T.map Real.toNNReal, by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ zero_le, fun i ↦ NNReal.coe_injective ?_⟩
    rw [NNReal.coe_sum, NNReal.coe_one]
    exact (Finset.sum_congr rfl fun j _ ↦
      Real.coe_toNNReal _ (Matrix.nonneg_of_mem_rowStochastic hT)).trans
      (Matrix.sum_row_of_mem_rowStochastic hT i)⟩ else 1
theorem toRowStochasticNNReal_def (T : Matrix X X ℝ) [Decidable (T ∈ Matrix.rowStochastic ℝ X)] :
    (toRowStochasticNNReal T).val =
      if T ∈ Matrix.rowStochastic ℝ X then T.map Real.toNNReal else 1 := by
  unfold toRowStochasticNNReal; by_cases hT : T ∈ Matrix.rowStochastic ℝ X <;> simp [hT]
private lemma coe_toRowStochasticNNReal_pow_apply {T : Matrix X X ℝ}
    (hT : T ∈ Matrix.rowStochastic ℝ X) (n : ℕ) (x y : X) :
    (((toRowStochasticNNReal T ^ n).val x y : ℝ≥0) : ℝ) = (T ^ n) x y := by
  induction n generalizing x y with
  | zero => by_cases h : x = y <;> simp [h]
  | succ n ih =>
    classical
    rw [pow_succ, Submonoid.coe_mul, Matrix.mul_apply, NNReal.coe_sum, pow_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [NNReal.coe_mul, ih x z, toRowStochasticNNReal_def, ite_eq_left hT, Matrix.map_apply,
      Real.coe_toNNReal _ (Matrix.nonneg_of_mem_rowStochastic hT)]

section WithMeasurableSpace
variable [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Markov transition kernel on a discrete finite state space `X` associated with `T`. -/
noncomputable def transitionKernel (T : Matrix X X ℝ) : Kernel X X :=
  Matrix.rowStochastic.toKernel (toRowStochasticNNReal T)
theorem transitionKernel_def (T : Matrix X X ℝ) :
    transitionKernel T = Matrix.rowStochastic.toKernel (toRowStochasticNNReal T) := rfl
/-- `transitionKernel T` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelTransitionKernel (T : Matrix X X ℝ) :
    IsMarkovKernel (transitionKernel T) :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel _))

private lemma transitionKernel_pow_apply_singleton {T : Matrix X X ℝ}
    (hT : T ∈ Matrix.rowStochastic ℝ X) (n : ℕ) (x y : X) :
    ((transitionKernel T ^ n) x) {y} = ENNReal.ofReal ((T ^ n) x y) := by
  rw [transitionKernel_def, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton,
    ← coe_toRowStochasticNNReal_pow_apply hT n x y, ENNReal.ofReal_coe_nnreal]
private lemma transitionKernel_apply_singleton {T : Matrix X X ℝ}
    (hT : T ∈ Matrix.rowStochastic ℝ X) (x y : X) :
    transitionKernel T x {y} = ENNReal.ofReal (T x y) := by
  simpa using transitionKernel_pow_apply_singleton hT 1 x y

/-- Path measure `ℙ_T` of the homogeneous Markov chain with matrix `T` and initial law `ν`. -/
noncomputable def markovMeasure (T : Matrix X X ℝ) (ν : Measure X) : Measure (ℕ → X) :=
  markovChainLaw ν (transitionKernel T)
theorem markovMeasure_def (T : Matrix X X ℝ) (ν : Measure X) :
    markovMeasure T ν = markovChainLaw ν (transitionKernel T) := rfl

/-- Path measure `ℙ_{T,x}` of the homogeneous Markov chain with matrix `T` started at `x : X`. -/
noncomputable def markovStartMeasure (T : Matrix X X ℝ) (x : X) : Measure (ℕ → X) :=
  markovMeasure T (Measure.dirac x)
theorem markovStartMeasure_def (T : Matrix X X ℝ) (x : X) :
    markovStartMeasure T x = markovMeasure T (Measure.dirac x) := rfl

/-- Whenever `ν` is a probability measure, `markovMeasure T ν` is a probability measure. -/
instance instIsProbabilityMeasureMarkovMeasure (T : Matrix X X ℝ) (ν : Measure X)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (markovMeasure T ν) :=
  inferInstanceAs (IsProbabilityMeasure (markovChainLaw ν (transitionKernel T)))
/-- Whenever `ν` is a finite measure, `markovMeasure T ν` is a finite measure. -/
instance instIsFiniteMeasureMarkovMeasure (T : Matrix X X ℝ) (ν : Measure X)
    [IsFiniteMeasure ν] : IsFiniteMeasure (markovMeasure T ν) :=
  inferInstanceAs (IsFiniteMeasure (markovChainLaw ν (transitionKernel T)))
/-- `markovStartMeasure T x` is unconditionally a probability measure on `ℕ → X`. -/
instance instIsProbabilityMeasureMarkovStartMeasure (T : Matrix X X ℝ) (x : X) :
    IsProbabilityMeasure (markovStartMeasure T x) :=
  inferInstanceAs (IsProbabilityMeasure (markovMeasure T (Measure.dirac x)))

private lemma cond_on_piLE_eval_succ (T : Matrix X X ℝ) (ν : Measure X) [IsFiniteMeasure ν]
    {n : ℕ} {B : Set (ℕ → X)} (hB_pi : MeasurableSet[Filtration.piLE n] B) (z y : X)
    (hBz : ∀ ω ∈ B, ω n = z) (hc : markovMeasure T ν B ≠ 0) :
    (markovMeasure T ν)[{ω | ω (n + 1) = y} | B] = transitionKernel T z {y} := by
  have hB : MeasurableSet B := Filtration.le _ n _ hB_pi
  have hint : (markovMeasure T ν) (B ∩ {ω | ω (n + 1) = y}) =
      transitionKernel T z {y} * markovMeasure T ν B := by
    rw [markovMeasure_def]
    change (markovChainLaw ν (transitionKernel T)) (B ∩ (fun ω ↦ ω (n + 1)) ⁻¹' {y}) = _
    rw [Measure.markovChainLaw_inter_preimage_eval_succ ν (transitionKernel T) n hB_pi
      (measurableSet_singleton y)]
    exact (setLIntegral_congr_fun hB fun ω hω ↦ by rw [hBz ω hω]).trans (by rw [setLIntegral_const])
  rw [cond_apply hB, hint, mul_comm (transitionKernel T z {y}), ← mul_assoc,
    ENNReal.inv_mul_cancel hc (measure_ne_top _ _), one_mul]
private lemma cond_eval_succ_eq_kernel (T : Matrix X X ℝ) (ν : Measure X) [IsFiniteMeasure ν]
    (n : ℕ) {x : X} (y : X) (hc : markovMeasure T ν {ω | ω n = x} ≠ 0) :
    (markovMeasure T ν)[{ω | ω (n + 1) = y} | {ω | ω n = x}] = transitionKernel T x {y} := by
  have hpi : MeasurableSet[Filtration.piLE n] {ω : ℕ → X | ω n = x} := by
    rw [Filtration.piLE_eq_comap_prefix]
    exact ⟨(fun w : Fin (n + 1) → X ↦ w (Fin.last n)) ⁻¹' {x},
      (measurableSet_singleton x).preimage (measurable_pi_apply _), rfl⟩
  exact cond_on_piLE_eval_succ T ν hpi x y (fun _ hω ↦ hω) hc

/-- One-step conditional transition probabilities of `markovMeasure T ν` recover `T x y`. -/
theorem markovMeasure_cond_step {T : Matrix X X ℝ} (hT : T ∈ Matrix.rowStochastic ℝ X)
    (ν : Measure X) [IsFiniteMeasure ν] (n : ℕ) {x : X} (y : X)
    (hc : markovMeasure T ν {ω | ω n = x} ≠ 0) :
    (markovMeasure T ν)[{ω | ω (n + 1) = y} | {ω | ω n = x}] = ENNReal.ofReal (T x y) := by
  rw [cond_eval_succ_eq_kernel T ν n y hc, transitionKernel_apply_singleton hT x y]
/-- For every finite initial measure `ν`, `markovMeasure T ν` satisfies `IsMarkovProcess`. -/
theorem isMarkovProcess_markovMeasure (T : Matrix X X ℝ) (ν : Measure X) [IsFiniteMeasure ν] :
    IsMarkovProcess (markovMeasure T ν) := fun n x y hc ↦ by
  set H : Set (ℕ → X) := {ω | ∀ k : Fin (n + 1), ω k = x k}
  have hcS : markovMeasure T ν {ω | ω n = x (Fin.last n)} ≠ 0 :=
    fun h0 ↦ hc (measure_mono_null (fun ω hω ↦ hω (Fin.last n)) h0)
  have hH_pi : MeasurableSet[Filtration.piLE n] H := by
    rw [Filtration.piLE_eq_comap_prefix]
    exact ⟨{x}, measurableSet_singleton x, by ext ω; simp [H, funext_iff]⟩
  rw [cond_on_piLE_eval_succ T ν hH_pi (x (Fin.last n)) y (fun ω hω ↦ hω (Fin.last n)) hc,
    cond_eval_succ_eq_kernel T ν n y hcS]
/-- For every finite initial measure `ν`, `markovMeasure T ν` is time-homogeneous. -/
theorem isTimeHomogeneous_markovMeasure (T : Matrix X X ℝ) (ν : Measure X) [IsFiniteMeasure ν] :
    IsTimeHomogeneous (markovMeasure T ν) := fun n x y hny h0y ↦ by
  rw [cond_eval_succ_eq_kernel T ν n x hny, cond_eval_succ_eq_kernel T ν 0 x h0y]

/-- Conditioning `markovMeasure T ν` on `{ω | ω 0 = x}` yields `markovStartMeasure T x` when
`ν {x}` is finite and nonzero. -/
theorem markovMeasure_cond_eval_zero_eq (T : Matrix X X ℝ) (ν : Measure X) {x : X}
    (hx₀ : ν {x} ≠ 0) (hx_top : ν {x} ≠ ∞) :
    (markovMeasure T ν)[| {ω | ω 0 = x}] = markovStartMeasure T x := by
  set S₀ : Set (ℕ → X) := {ω | ω 0 = x}
  have hS₀ : MeasurableSet S₀ := measurableSet_coord_eq 0 x
  have hμS₀ : markovMeasure T ν S₀ = ν {x} := by
    rw [markovMeasure_def, Measure.markovChainLaw_setOf_apply_eq_comp, pow_zero, Kernel.one_def,
      Measure.id_comp]
  refine Measure.ext fun E hE ↦ ?_
  rw [cond_apply hS₀, hμS₀, markovMeasure_def, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply (hS₀.inter hE) (Kernel.aemeasurable _)]
  have hfib : (fun z : X ↦ (transitionKernel T).markovChainKernel z (S₀ ∩ E)) =
      ({x} : Set X).indicator (fun _ ↦ markovStartMeasure T x E) := by
    ext z; rw [Kernel.markovChainKernel_apply]; by_cases hzx : z = x
    · subst hzx; rw [indicator_of_mem (mem_singleton z)]; refine measure_congr ?_
      filter_upwards [markovChainLaw_dirac_ae_apply_zero (transitionKernel T) z] with ω hω
      simp [S₀, hω]
    · rw [indicator_of_notMem hzx, measure_eq_zero_iff_ae_notMem]
      filter_upwards [markovChainLaw_dirac_ae_apply_zero (transitionKernel T) z] with ω hω hmem
      exact hzx (hω.symm.trans hmem.1)
  rw [hfib, lintegral_indicator (measurableSet_singleton x), setLIntegral_const,
    mul_comm (markovStartMeasure T x E), ← mul_assoc, ENNReal.inv_mul_cancel hx₀ hx_top, one_mul]
@[simp] theorem markovStartMeasure_cond_eval_zero (T : Matrix X X ℝ) (x : X) :
    (markovStartMeasure T x)[| {ω | ω 0 = x}] = markovStartMeasure T x :=
  markovMeasure_cond_eval_zero_eq T (Measure.dirac x) (by simp) (by simp)
/-- Exact `ℝ≥0∞`-valued `n`-step marginal mass of `markovStartMeasure T x` at `y`. -/
theorem markovStartMeasure_coord_eq {T : Matrix X X ℝ} (hT : T ∈ Matrix.rowStochastic ℝ X)
    (n : ℕ) (x y : X) : markovStartMeasure T x {ω | ω n = y} = ENNReal.ofReal ((T ^ n) x y) := by
  rw [markovStartMeasure_def, markovMeasure_def, Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.dirac_bind (Kernel.measurable _), transitionKernel_pow_apply_singleton hT n x y]
/-- Conditional `n`-step transition probability under `markovStartMeasure T x`. -/
theorem markovStartMeasure_cond_coord_eq {T : Matrix X X ℝ} (hT : T ∈ Matrix.rowStochastic ℝ X)
    (n : ℕ) (x y : X) :
    (markovStartMeasure T x)[{ω | ω n = y} | {ω | ω 0 = x}] = ENNReal.ofReal ((T ^ n) x y) := by
  rw [markovStartMeasure_cond_eval_zero, markovStartMeasure_coord_eq hT n x y]
/-- Real-valued `n`-step marginal `(markovStartMeasure T x).real {ω | ω n = y} = (T ^ n) x y`. -/
theorem markovStartMeasure_real_coord_eq {T : Matrix X X ℝ} (hT : T ∈ Matrix.rowStochastic ℝ X)
    (n : ℕ) (x y : X) : (markovStartMeasure T x).real {ω | ω n = y} = (T ^ n) x y := by
  rw [measureReal_def, markovStartMeasure_coord_eq hT n x y,
    ENNReal.toReal_ofReal (((Matrix.IsRowSubstochastic.of_mem_rowStochastic hT).pow n).nonneg x y)]

end WithMeasurableSpace
end MarkovMeasure

section SimpleReachability
private lemma reflTransGen_iff_exists_chain {α : Type*} (R : α → α → Prop) (x y : α) :
    Relation.ReflTransGen R x y ↔ ∃ (n : ℕ) (γ : Fin (n + 1) → α),
      γ 0 = x ∧ γ (Fin.last n) = y ∧ ∀ k : Fin n, R (γ k.castSucc) (γ k.succ) := by
  constructor
  · intro h; induction h with
    | refl => exact ⟨0, fun _ ↦ x, rfl, rfl, fun k ↦ Fin.elim0 k⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, γ, h0, hlast, hstep⟩ := ih
      refine ⟨n + 1, Fin.snoc γ c, by simpa [Fin.snoc] using h0, by simp, fun k ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hlast]; exact hbc
      · rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]; exact hstep j
  · rintro ⟨n, γ, h0, hlast, hstep⟩; induction n generalizing y with
    | zero => exact (h0.symm.trans hlast) ▸ .refl
    | succ m ih =>
      have hprev : Relation.ReflTransGen R x (γ (Fin.last m).castSucc) :=
        ih (y := γ (Fin.last m).castSucc) (fun i : Fin (m + 1) ↦ γ i.castSucc) h0 rfl
          fun k : Fin m ↦ by simpa only [Fin.castSucc_succ] using hstep k.castSucc
      exact hprev.tail (by simpa only [Fin.succ_last, hlast] using hstep (Fin.last m))
private lemma exists_injective_chain_of_chain {α : Type*} {R : α → α → Prop} {x y : α} :
    ∀ (n : ℕ) (γ : Fin (n + 1) → α), γ 0 = x → γ (Fin.last n) = y →
      (∀ k : Fin n, R (γ k.castSucc) (γ k.succ)) → ∃ (m : ℕ) (η : Fin (m + 1) → α),
        η 0 = x ∧ η (Fin.last m) = y ∧ Function.Injective η ∧
          ∀ k : Fin m, R (η k.castSucc) (η k.succ) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro γ h0 hlast hstep; by_cases hinj : Function.Injective γ
    · exact ⟨n, γ, h0, hlast, hinj, hstep⟩
    · classical
      simp only [Function.Injective, not_forall] at hinj; obtain ⟨a, b, hab_eq, hab_ne⟩ := hinj
      obtain ⟨i, j, hij_lt, hij_eq⟩ : ∃ i j : Fin (n + 1), i < j ∧ γ i = γ j :=
        (lt_or_gt_of_ne hab_ne).elim (fun h ↦ ⟨a, b, h, hab_eq⟩) fun h ↦ ⟨b, a, h, hab_eq.symm⟩
      have hd_pos : 0 < j.1 - i.1 := Nat.sub_pos_of_lt hij_lt
      have hj_le : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
      have hm_lt : n - (j.1 - i.1) < n := Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) hd_pos
      let η : Fin (n - (j.1 - i.1) + 1) → α := fun t ↦
        if ht : t.1 ≤ i.1 then γ ⟨t.1, by omega⟩ else γ ⟨t.1 + (j.1 - i.1), by omega⟩
      refine ih (n - (j.1 - i.1)) hm_lt η (by simp [η, h0]) ?_ ?_
      · simp only [η, Fin.val_last]; split_ifs with hmi
        · have hmi_eq : n - (j.1 - i.1) = i.1 := le_antisymm hmi (by omega)
          have hjn : j = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
          exact (congrArg γ (Fin.ext hmi_eq)).trans (hij_eq.trans (hjn ▸ hlast))
        · exact (congrArg γ (Fin.ext (by simp [Fin.val_last]; omega))).trans hlast
      · intro k; simp only [η, Fin.val_castSucc, Fin.val_succ]; by_cases hk1 : k.1 < i.1
        · rw [dite_eq_left hk1.le, dite_eq_left (Nat.succ_le_of_lt hk1)]
          exact hstep ⟨k.1, by omega⟩
        · by_cases hk2 : k.1 = i.1
          · rw [dite_eq_left hk2.le, dite_eq_right (by omega)]
            have hgi : γ ⟨k.1, by omega⟩ = γ ⟨j.1, j.2⟩ := (congrArg γ (Fin.ext hk2)).trans hij_eq
            have hgj : γ ⟨k.1 + 1 + (j.1 - i.1), by omega⟩ = γ (⟨j.1, by omega⟩ : Fin n).succ :=
              congrArg γ (Fin.ext (by simp; omega))
            rw [hgi, hgj]; exact hstep ⟨j.1, by omega⟩
          · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            have hgk : γ ⟨k.1 + 1 + (j.1 - i.1), by omega⟩ =
                γ (⟨k.1 + (j.1 - i.1), by omega⟩ : Fin n).succ :=
              congrArg γ (Fin.ext (by simp; omega))
            rw [hgk]; exact hstep ⟨k.1 + (j.1 - i.1), by omega⟩
private lemma reflTransGen_iff_exists_injective_chain {α : Type*} (R : α → α → Prop) (x y : α) :
    Relation.ReflTransGen R x y ↔ ∃ (n : ℕ) (γ : Fin (n + 1) → α),
      γ 0 = x ∧ γ (Fin.last n) = y ∧ Function.Injective γ ∧
        ∀ k : Fin n, R (γ k.castSucc) (γ k.succ) :=
  (reflTransGen_iff_exists_chain R x y).trans
    ⟨fun ⟨n, γ, h0, hl, hs⟩ ↦ exists_injective_chain_of_chain n γ h0 hl hs,
      fun ⟨n, γ, h0, hl, _, hs⟩ ↦ ⟨n, γ, h0, hl, hs⟩⟩

/-- State `x` reaches `y` under `T` (`x →^T y`) via an injective path along positive weights. -/
def SimpleReaches {X : Type*} (T : Matrix X X ℝ) (x y : X) : Prop :=
  ∃ (n : ℕ) (γ : Fin (n + 1) → X),
    γ 0 = x ∧ γ (Fin.last n) = y ∧ Function.Injective γ ∧
      ∀ k : Fin n, 0 < T (γ k.castSucc) (γ k.succ)
theorem simpleReaches_def {X : Type*} (T : Matrix X X ℝ) (x y : X) :
    SimpleReaches T x y ↔ ∃ (n : ℕ) (γ : Fin (n + 1) → X),
      γ 0 = x ∧ γ (Fin.last n) = y ∧ Function.Injective γ ∧
        ∀ k : Fin n, 0 < T (γ k.castSucc) (γ k.succ) := Iff.rfl
/-- `SimpleReaches T x y` is equivalent to directed walk reachability in `T.supportDigraph`. -/
theorem simpleReaches_iff_reflTransGen {X : Type*} (T : Matrix X X ℝ) (x y : X) :
    SimpleReaches T x y ↔ Relation.ReflTransGen T.supportDigraph.Adj x y := by
  have hadj : T.supportDigraph.Adj = fun a b ↦ 0 < T a b :=
    funext₂ fun a b ↦ propext (T.supportDigraph_adj a b)
  rw [simpleReaches_def, hadj]
  exact (reflTransGen_iff_exists_injective_chain (fun a b ↦ 0 < T a b) x y).symm
/-- Every state reaches itself via the length-`0` simple path. -/
@[refl] theorem SimpleReaches.refl {X : Type*} (T : Matrix X X ℝ) (x : X) : SimpleReaches T x x :=
  (simpleReaches_iff_reflTransGen T x x).mpr .refl
/-- Simple-path reachability is transitive (via loop erasure on concatenated walks). -/
theorem SimpleReaches.trans {X : Type*} {T : Matrix X X ℝ} {x y z : X}
    (hxy : SimpleReaches T x y) (hyz : SimpleReaches T y z) : SimpleReaches T x z :=
  (simpleReaches_iff_reflTransGen T x z).mpr
    (((simpleReaches_iff_reflTransGen T x y).mp hxy).trans
      ((simpleReaches_iff_reflTransGen T y z).mp hyz))
/-- For `x ≠ y`, `SimpleReaches T x y` is equivalent to a positive-length simple path. -/
theorem simpleReaches_iff_of_ne {X : Type*} {T : Matrix X X ℝ} {x y : X} (hne : x ≠ y) :
    SimpleReaches T x y ↔ ∃ n : ℕ, 1 ≤ n ∧ ∃ γ : Fin (n + 1) → X,
      γ 0 = x ∧ γ (Fin.last n) = y ∧ Function.Injective γ ∧
        ∀ k : Fin n, 0 < T (γ k.castSucc) (γ k.succ) := by
  refine ⟨fun ⟨n, γ, h0, hl, hi, hs⟩ ↦ ?_, fun ⟨n, _, γ, h0, hl, hi, hs⟩ ↦ ⟨n, γ, h0, hl, hi, hs⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn; · exact absurd (h0.symm.trans hl) hne
  exact ⟨n, hn, γ, h0, hl, hi, hs⟩
/-- For row-stochastic `T`, `SimpleReaches T x y` holds iff `(T ^ n) x y > 0` for some `n : ℕ`. -/
theorem simpleReaches_iff_exists_pow_pos {X : Type*} [Fintype X] [DecidableEq X]
    {T : Matrix X X ℝ} (hT : T ∈ Matrix.rowStochastic ℝ X) (x y : X) :
    SimpleReaches T x y ↔ ∃ n : ℕ, 0 < (T ^ n) x y := by
  rw [simpleReaches_iff_reflTransGen, Matrix.reflTransGen_supportDigraph_iff_exists_pow_pos
    (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hT)]
/-- Equivalence of positive conditional `n`-step probability, simple-path reachability, and
positivity of an `n`-th matrix power entry for a homogeneous Markov chain. -/
theorem tfae_simpleReaches {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {T : Matrix X X ℝ} (hT : T ∈ Matrix.rowStochastic ℝ X) (x y : X) :
    List.TFAE [∃ n : ℕ, 0 < (markovStartMeasure T x)[{ω | ω n = y} | {ω | ω 0 = x}],
      SimpleReaches T x y, ∃ n : ℕ, 0 < (T ^ n) x y] := by
  tfae_have 1 ↔ 3 := exists_congr fun n ↦ by
    rw [markovStartMeasure_cond_coord_eq hT n x y, ENNReal.ofReal_pos]
  tfae_have 2 ↔ 3 := simpleReaches_iff_exists_pow_pos hT x y
  tfae_finish
end SimpleReachability

/-! ### 2. Hitting indicators, hitting probabilities, and minimal Bellman system (§2.2) -/

section HittingIndicatorAndProcess

/-- The hitting indicator `ϕ_A(ω) = ⨆ n : ℕ, 𝟙_A(ω n)` of `A : Set X` along `ω : ℕ → X`. -/
noncomputable def hittingIndicator {X : Type*} (A : Set X) (ω : ℕ → X) : ℝ :=
  ⨆ n : ℕ, A.indicator (fun _ : X ↦ (1 : ℝ)) (ω n)
theorem hittingIndicator_def {X : Type*} (A : Set X) (ω : ℕ → X) :
    hittingIndicator A ω = ⨆ n : ℕ, A.indicator (fun _ : X ↦ (1 : ℝ)) (ω n) := rfl

private lemma hittingIndicator_eq_indicator_iUnion {X : Type*} (A : Set X) :
    hittingIndicator A = (⋃ n : ℕ, {ω : ℕ → X | ω n ∈ A}).indicator 1 := by
  ext ω; rw [hittingIndicator_def]
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ A.indicator (fun _ : X ↦ (1 : ℝ)) (ω n)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; by_cases h : ω n ∈ A <;> simp [h]⟩
  by_cases hex : ∃ n : ℕ, ω n ∈ A
  · obtain ⟨n₀, hn₀⟩ := hex; rw [indicator_of_mem (mem_iUnion.mpr ⟨n₀, hn₀⟩), Pi.one_apply]
    exact le_antisymm (ciSup_le fun n ↦ by by_cases h : ω n ∈ A <;> simp [h])
      (le_trans (by simp [hn₀]) (le_ciSup hbdd n₀))
  · have hnot : ω ∉ ⋃ n : ℕ, {v : ℕ → X | v n ∈ A} := by simpa [mem_iUnion] using hex
    push Not at hex; rw [indicator_of_notMem hnot]; simp [hex]

@[simp, grind =] theorem hittingIndicator_eq_one_iff {X : Type*} {A : Set X} {ω : ℕ → X} :
    hittingIndicator A ω = 1 ↔ ∃ n : ℕ, ω n ∈ A := by
  rw [hittingIndicator_eq_indicator_iUnion]
  by_cases h : ω ∈ ⋃ n : ℕ, {v : ℕ → X | v n ∈ A} <;> simp [mem_iUnion] at h ⊢ <;> simp [h]
@[simp, grind =] theorem hittingIndicator_eq_zero_iff {X : Type*} {A : Set X} {ω : ℕ → X} :
    hittingIndicator A ω = 0 ↔ ∀ n : ℕ, ω n ∉ A := by
  rw [hittingIndicator_eq_indicator_iUnion]
  by_cases h : ω ∈ ⋃ n : ℕ, {v : ℕ → X | v n ∈ A}
  · obtain ⟨n, hn⟩ := mem_iUnion.mp h
    simp [h, show ¬ ∀ k : ℕ, ω k ∉ A from fun hall ↦ hall n hn]
  · have hall : ∀ n : ℕ, ω n ∉ A := by simpa [mem_iUnion] using h
    simp [h, hall]
/-- `hittingIndicator A ω` always lies in `[0, 1]`. -/
theorem hittingIndicator_mem_Icc {X : Type*} (A : Set X) (ω : ℕ → X) :
    hittingIndicator A ω ∈ Set.Icc 0 1 := by
  rw [hittingIndicator_eq_indicator_iUnion]
  by_cases h : ω ∈ ⋃ n : ℕ, {v : ℕ → X | v n ∈ A} <;> simp [h]
/-- Measurability of `hittingIndicator A` on a discrete measurable state space `X`. -/
@[fun_prop] theorem measurable_hittingIndicator {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (A : Set X) : Measurable (hittingIndicator A) := by
  rw [hittingIndicator_eq_indicator_iUnion]
  exact measurable_const.indicator
    (MeasurableSet.iUnion fun n ↦ MeasurableSet.of_discrete.preimage (measurable_pi_apply n))

/-- Hitting probability `p_A^P(x) = ∫ ω, ϕ_A(ω) ∂P(· ∣ X_0 = x)` of `A` under a path measure `P`. -/
noncomputable def processHitProb {X : Type*} [MeasurableSpace X]
    (P : Measure (ℕ → X)) (A : Set X) (x : X) : ℝ :=
  ∫ ω, hittingIndicator A ω ∂(P[| {ω | ω 0 = x}])
theorem processHitProb_def {X : Type*} [MeasurableSpace X]
    (P : Measure (ℕ → X)) (A : Set X) (x : X) :
    processHitProb P A x = ∫ ω, hittingIndicator A ω ∂(P[| {ω | ω 0 = x}]) := rfl

/-- Representation of `processHitProb P A x` as the conditional probability of hitting `A` in `ℕ`
steps (and, when `x ∉ A`, in positive time `n + 1`). -/
theorem processHitProb_eq_cond_iUnion {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (P : Measure (ℕ → X)) (A : Set X) (x : X) :
    processHitProb P A x = (P[⋃ n : ℕ, {ω | ω n ∈ A} | {ω | ω 0 = x}]).toReal ∧
      (x ∉ A →
        processHitProb P A x = (P[⋃ n : ℕ, {ω | ω (n + 1) ∈ A} | {ω | ω 0 = x}]).toReal) := by
  let E : Set (ℕ → X) := ⋃ n : ℕ, {ω | ω n ∈ A}
  have hE : MeasurableSet E :=
    MeasurableSet.iUnion fun n ↦ MeasurableSet.of_discrete.preimage (measurable_pi_apply n)
  have _ : IsFiniteMeasure (P[| {ω | ω 0 = x}]) := ⟨by
    rw [cond_apply' .univ P, inter_univ]
    rcases eq_or_ne (P {ω | ω 0 = x}) 0 with h0 | h0; · simp [h0]
    rcases eq_or_ne (P {ω | ω 0 = x}) ∞ with htop | htop; · simp [htop]
    simp [ENNReal.inv_mul_cancel h0 htop]⟩
  have h1 : processHitProb P A x = (P[E | {ω | ω 0 = x}]).toReal := by
    rw [processHitProb_def, hittingIndicator_eq_indicator_iUnion, integral_indicator_one hE,
      measureReal_def]
  refine ⟨h1, fun hx ↦ ?_⟩; have hS₀ := measurableSet_coord_eq 0 x
  have hinter : {ω : ℕ → X | ω 0 = x} ∩ E =
      {ω : ℕ → X | ω 0 = x} ∩ ⋃ n : ℕ, {ω | ω (n + 1) ∈ A} := by
    ext ω; simp only [E, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨h0, n, hn⟩ ↦ ⟨h0, ?_⟩, fun ⟨h0, n, hn⟩ ↦ ⟨h0, n + 1, hn⟩⟩
    rcases n with _ | m; · exact absurd (h0 ▸ hn) hx
    exact ⟨m, hn⟩
  rw [h1, cond_apply hS₀, cond_apply hS₀, hinter]

end HittingIndicatorAndProcess

section MarkovHitProb

/-- Set `𝒞_T = {x ∈ Aᶜ | ∀ y ∈ A, ¬ SimpleReaches T x y}` of states outside `A` not reaching `A`. -/
def nonReachSet {Y : Type*} (T : Matrix Y Y ℝ) (A : Set Y) : Set Y :=
  {x ∈ Aᶜ | ∀ y ∈ A, ¬ SimpleReaches T x y}
theorem nonReachSet_def {Y : Type*} (T : Matrix Y Y ℝ) (A : Set Y) :
    nonReachSet T A = {x ∈ Aᶜ | ∀ y ∈ A, ¬ SimpleReaches T x y} := rfl
@[simp, grind =] theorem mem_nonReachSet_iff {Y : Type*} {T : Matrix Y Y ℝ} {A : Set Y} {x : Y} :
    x ∈ nonReachSet T A ↔ x ∈ Aᶜ ∧ ∀ y ∈ A, ¬ SimpleReaches T x y := Iff.rfl
/-- Every state in `nonReachSet T A` lies in `Aᶜ`. -/
theorem nonReachSet_subset_compl {Y : Type*} (T : Matrix Y Y ℝ) (A : Set Y) :
    nonReachSet T A ⊆ Aᶜ := fun _ hx ↦ hx.1

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Hitting probability `p^T(x) = 𝔼_{ℙ_T}[ϕ_A ∣ X_0 = x]` of `A` from `x` under `T`. -/
noncomputable def hitProb (T : Matrix X X ℝ) (A : Set X) (x : X) : ℝ :=
  let _ : MeasurableSpace X := ⊤
  have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  processHitProb (markovStartMeasure T x) A x
theorem hitProb_def (T : Matrix X X ℝ) (A : Set X) (x : X) :
    hitProb T A x = (let _ : MeasurableSpace X := ⊤
      have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
      processHitProb (markovStartMeasure T x) A x) := rfl

section BridgeMeasurable
variable [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Agreement of `hitProb T A x` with `processHitProb (markovStartMeasure T x) A x`. -/
theorem hitProb_eq_processHitProb_markovStartMeasure (T : Matrix X X ℝ) (A : Set X) (x : X) :
    hitProb T A x = processHitProb (markovStartMeasure T x) A x := by
  have hm : (‹MeasurableSpace X› : MeasurableSpace X) = ⊤ := eq_top_measurableSpace
  subst hm; rfl
/-- Integral formula `hitProb T A x = ∫ ω, hittingIndicator A ω ∂(markovStartMeasure T x)`. -/
theorem hitProb_eq_integral_markovStartMeasure (T : Matrix X X ℝ) (A : Set X) (x : X) :
    hitProb T A x = ∫ ω, hittingIndicator A ω ∂(markovStartMeasure T x) := by
  rw [hitProb_eq_processHitProb_markovStartMeasure, processHitProb_def,
    markovStartMeasure_cond_eval_zero]
/-- Agreement of `hitProb T A x` with `processHitProb (markovMeasure T ν) A x` when `ν {x} ≠ 0`. -/
theorem hitProb_eq_processHitProb_markovMeasure (T : Matrix X X ℝ) (ν : Measure X)
    [IsFiniteMeasure ν] (A : Set X) {x : X} (hν : ν {x} ≠ 0) :
    hitProb T A x = processHitProb (markovMeasure T ν) A x := by
  rw [hitProb_eq_integral_markovStartMeasure, processHitProb_def,
    markovMeasure_cond_eval_zero_eq T ν hν (measure_ne_top ν {x})]
/-- Bridge between `hitProb T A x` and `(transitionKernel T).entranceProb A x`. -/
theorem ennreal_ofReal_hitProb_eq_entranceProb (T : Matrix X X ℝ) (A : Set X) (x : X) :
    ENNReal.ofReal (hitProb T A x) = (transitionKernel T).entranceProb A x := by
  have hevent : (⋃ n : ℕ, {ω : ℕ → X | ω n ∈ A}) =
      {ω : ℕ → X | hittingAfter (fun n ω ↦ ω n) A 0 ω ≠ ⊤} := by
    ext ω; simp [mem_iUnion, hittingAfter_eq_top_iff]
  rw [hitProb_eq_processHitProb_markovStartMeasure,
    (processHitProb_eq_cond_iUnion (markovStartMeasure T x) A x).1,
    markovStartMeasure_cond_eval_zero, hevent, markovStartMeasure_def, markovMeasure_def,
    ← Kernel.entranceProb_def, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((transitionKernel T).entranceProb_le_one A x))]
private lemma toReal_entranceProb_eq_hitProb (T : Matrix X X ℝ) (A : Set X) (x : X) :
    ((transitionKernel T).entranceProb A x).toReal = hitProb T A x := by
  have h0 : 0 ≤ hitProb T A x := hitProb_eq_integral_markovStartMeasure T A x ▸
    integral_nonneg fun ω ↦ (hittingIndicator_mem_Icc A ω).1
  rw [← ennreal_ofReal_hitProb_eq_entranceProb, ENNReal.toReal_ofReal h0]

end BridgeMeasurable

/-- Matrix-power characterization of `nonReachSet T A`. -/
theorem mem_nonReachSet_iff_forall_pow_eq_zero {T : Matrix X X ℝ}
    (hT : T ∈ Matrix.rowStochastic ℝ X) {A : Set X} {x : X} :
    x ∈ nonReachSet T A ↔ x ∈ Aᶜ ∧ ∀ y ∈ A, ∀ n : ℕ, (T ^ n) x y = 0 := by
  rw [mem_nonReachSet_iff]; refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [simpleReaches_iff_exists_pow_pos hT x y, not_exists]
  exact forall_congr' fun n ↦ ⟨fun hle ↦ le_antisymm (not_lt.mp hle)
    (((Matrix.IsRowSubstochastic.of_mem_rowStochastic hT).pow n).nonneg x y), fun h0 ↦ by simp [h0]⟩
/-- Indicator-vector characterization of `nonReachSet T A`. -/
theorem mem_nonReachSet_iff_forall_mulVec_indicator_eq_zero {T : Matrix X X ℝ}
    (hT : T ∈ Matrix.rowStochastic ℝ X) {A : Set X} {x : X} :
    x ∈ nonReachSet T A ↔ x ∈ Aᶜ ∧ ∀ n : ℕ, ((T ^ n) *ᵥ A.indicator 1) x = 0 := by
  rw [mem_nonReachSet_iff_forall_pow_eq_zero hT]
  refine and_congr_right fun _ ↦ ⟨fun h n ↦ ?_, fun h y hy n ↦ ?_⟩
  · simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : y ∈ A <;> [simp [hy, h y hy n]; simp [hy]]
  · have hnn : ∀ z ∈ (Finset.univ : Finset X), 0 ≤ (T ^ n) x z * A.indicator (1 : X → ℝ) z :=
      fun z _ ↦ mul_nonneg (((Matrix.IsRowSubstochastic.of_mem_rowStochastic hT).pow n).nonneg x z)
        (by by_cases hz : z ∈ A <;> simp [hz])
    simpa [hy] using (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (h n) y (Finset.mem_univ y)

/-- Every hitting probability `hitProb T A x` lies in `[0, 1]`. -/
theorem hitProb_mem_Icc (T : Matrix X X ℝ) (A : Set X) (x : X) :
    0 ≤ hitProb T A x ∧ hitProb T A x ≤ 1 := by
  let _ : MeasurableSpace X := ⊤; have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  rw [← toReal_entranceProb_eq_hitProb]; exact ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_mono ENNReal.one_ne_top ((transitionKernel T).entranceProb_le_one A x)⟩
/-- Hitting probability equals `1` at every target state `x ∈ A`. -/
theorem hitProb_eq_one_of_mem (T : Matrix X X ℝ) {A : Set X} {x : X} (hx : x ∈ A) :
    hitProb T A x = 1 := by
  let _ : MeasurableSpace X := ⊤; have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  rw [← toReal_entranceProb_eq_hitProb,
    (transitionKernel T).entranceProb_eq_one_of_mem .of_discrete hx, ENNReal.toReal_one]

private lemma transitionOp_ofReal_eq {T : Matrix X X ℝ} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (hT : T ∈ Matrix.rowStochastic ℝ X)
    {p : X → ℝ} (hp : 0 ≤ p) (x : X) :
    (transitionKernel T).transitionOp (fun y ↦ ENNReal.ofReal (p y)) x =
      ENNReal.ofReal ((T *ᵥ p) x) := by
  rw [Kernel.transitionOp_apply, lintegral_fintype, Matrix.mulVec, dotProduct,
    ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hT)
      (hp y))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [transitionKernel_apply_singleton hT x y,
    ENNReal.ofReal_mul (Matrix.nonneg_of_mem_rowStochastic hT), mul_comm]

/-- Exterior harmonicity: for `x ∉ A`, `hitProb T A x = (T *ᵥ hitProb T A) x`. -/
theorem hitProb_apply_of_notMem {T : Matrix X X ℝ} (hT : T ∈ Matrix.rowStochastic ℝ X)
    {A : Set X} {x : X} (hx : x ∉ A) : hitProb T A x = (T *ᵥ hitProb T A) x := by
  let _ : MeasurableSpace X := ⊤; have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have heq := (transitionKernel T).entranceProb_eq_transitionOp_of_notMem .of_discrete hx
  have hfun : (transitionKernel T).entranceProb A = fun y ↦ ENNReal.ofReal (hitProb T A y) :=
    funext fun y ↦ (ennreal_ofReal_hitProb_eq_entranceProb T A y).symm
  rw [hfun, transitionOp_ofReal_eq hT (fun y ↦ (hitProb_mem_Icc T A y).1) x] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff (hitProb_mem_Icc T A x).1
    (Matrix.nonneg_mulVec_of_mem_rowStochastic hT (fun y ↦ (hitProb_mem_Icc T A y).1) x)).mp heq
/-- Bellman fixed-point equation `hitProb T A = A.indicator 1 + Aᶜ.indicator 1 * (T *ᵥ hitProb T A)`
for a row-stochastic matrix `T`. -/
theorem hitProb_eq_bellman {T : Matrix X X ℝ} (hT : T ∈ Matrix.rowStochastic ℝ X) (A : Set X) :
    hitProb T A = A.indicator 1 + Aᶜ.indicator 1 * (T *ᵥ hitProb T A) := by
  ext x; by_cases hx : x ∈ A
  · simp [hx, hitProb_eq_one_of_mem T hx]
  · have hx' : x ∈ Aᶜ := hx; simp [hx, hx', hitProb_apply_of_notMem hT hx]
/-- Superharmonic comparison: any nonnegative `p : X → ℝ` with `1 ≤ p` on `A` and `T *ᵥ p ≤ p`
outside `A` dominates `hitProb T A` pointwise. -/
theorem hitProb_le_of_superharmonic {T : Matrix X X ℝ} (hT : T ∈ Matrix.rowStochastic ℝ X)
    {A : Set X} {p : X → ℝ} (hp0 : 0 ≤ p) (hA : ∀ x ∈ A, 1 ≤ p x)
    (hsub : ∀ x ∉ A, (T *ᵥ p) x ≤ p x) : hitProb T A ≤ p := by
  let _ : MeasurableSpace X := ⊤; have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  intro x; have hle := (transitionKernel T).entranceProb_le_of_exterior_dirichlet .of_discrete
    (v := fun y ↦ ENNReal.ofReal (p y))
    (fun y hy ↦ by simpa using ENNReal.ofReal_le_ofReal (hA y hy))
    (fun y hy ↦ by
      rw [transitionOp_ofReal_eq hT hp0 y]; exact ENNReal.ofReal_le_ofReal (hsub y hy)) x
  rw [← ennreal_ofReal_hitProb_eq_entranceProb] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (hp0 x)).mp hle
/-- `hitProb T A` is the least nonnegative solution of
`p = A.indicator 1 + Aᶜ.indicator 1 * (T *ᵥ p)`. -/
theorem isLeast_hitProb {T : Matrix X X ℝ} (hT : T ∈ Matrix.rowStochastic ℝ X) (A : Set X) :
    IsLeast {p : X → ℝ | 0 ≤ p ∧ p = A.indicator 1 + Aᶜ.indicator 1 * (T *ᵥ p)} (hitProb T A) := by
  refine ⟨⟨fun x ↦ (hitProb_mem_Icc T A x).1, hitProb_eq_bellman hT A⟩, fun p ⟨hp0, hp_eq⟩ ↦
    hitProb_le_of_superharmonic hT hp0 (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · have hx_eq := congrFun hp_eq x; simp [hx] at hx_eq; exact hx_eq.ge
  · have hx_eq := congrFun hp_eq x; have hx' : x ∈ Aᶜ := hx; simp [hx, hx'] at hx_eq; exact hx_eq.ge

/-- `hitProb T A x = 0` if and only if `x ∈ nonReachSet T A`. -/
theorem hitProb_eq_zero_iff_mem_nonReachSet {T : Matrix X X ℝ}
    (hT : T ∈ Matrix.rowStochastic ℝ X) {A : Set X} {x : X} :
    hitProb T A x = 0 ↔ x ∈ nonReachSet T A := by
  let _ : MeasurableSpace X := ⊤; have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have hent_eq : (transitionKernel T).entranceProb A x =
      markovStartMeasure T x (⋃ n : ℕ, {ω | ω n ∈ A}) := by
    rw [Kernel.entranceProb_def, ← markovMeasure_def, ← markovStartMeasure_def]
    congr 1; ext ω; simp [mem_iUnion, hittingAfter_eq_top_iff]
  have hzero : hitProb T A x = 0 ↔ (transitionKernel T).entranceProb A x = 0 := by
    rw [← ennreal_ofReal_hitProb_eq_entranceProb, ENNReal.ofReal_eq_zero]
    exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (hitProb_mem_Icc T A x).1⟩
  rw [hzero, hent_eq, measure_iUnion_null_iff, mem_nonReachSet_iff_forall_pow_eq_zero hT]
  have hstep : ∀ n : ℕ, markovStartMeasure T x {ω | ω n ∈ A} = 0 ↔
      ∀ y ∈ A, (T ^ n) x y = 0 := fun n ↦ by
    have hunion : {ω : ℕ → X | ω n ∈ A} = ⋃ y ∈ A, {ω : ℕ → X | ω n = y} := by ext ω; simp
    rw [hunion, measure_biUnion_null_iff A.to_countable]; refine forall₂_congr fun y _ ↦ ?_
    rw [markovStartMeasure_coord_eq hT n x y, ENNReal.ofReal_eq_zero]
    exact ⟨fun hle ↦ le_antisymm hle
      (((Matrix.IsRowSubstochastic.of_mem_rowStochastic hT).pow n).nonneg x y), fun h0 ↦ h0.le⟩
  simp_rw [hstep]
  refine ⟨fun h ↦ ⟨fun hxA ↦ ?_, fun y hy n ↦ h n y hy⟩, fun ⟨_, h⟩ n y hy ↦ h y hy n⟩
  have h00 := h 0 x hxA; simp at h00
/-- `0 < hitProb T A x` if and only if `x ∉ nonReachSet T A`. -/
theorem hitProb_pos_iff_notMem_nonReachSet {T : Matrix X X ℝ}
    (hT : T ∈ Matrix.rowStochastic ℝ X) {A : Set X} {x : X} :
    0 < hitProb T A x ↔ x ∉ nonReachSet T A := by
  rw [← hitProb_eq_zero_iff_mem_nonReachSet hT]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (hitProb_mem_Icc T A x).1 (Ne.symm h)⟩

end MarkovHitProb

/-! ### 3. Restrictions and zero-extensions to a subspace (§2.3) -/

section RestrictionsAndExtensions
section VecOps
variable {Y : Type*}

/-- Restriction `f|_S : S → ℝ` of `f : Y → ℝ` to a subset `S : Set Y`. -/
def vecRestrict (S : Set Y) (f : Y → ℝ) : S → ℝ := S.domRestrict f
theorem vecRestrict_def (S : Set Y) (f : Y → ℝ) : vecRestrict S f = S.domRestrict f := rfl
@[simp, grind =] theorem vecRestrict_apply (S : Set Y) (f : Y → ℝ) (x : S) :
    vecRestrict S f x = f x.1 := rfl
@[simp] theorem vecRestrict_zero (S : Set Y) : vecRestrict S (0 : Y → ℝ) = 0 := rfl
@[simp] theorem vecRestrict_one (S : Set Y) : vecRestrict S (1 : Y → ℝ) = 1 := rfl
@[simp] theorem vecRestrict_add (S : Set Y) (f₁ f₂ : Y → ℝ) :
    vecRestrict S (f₁ + f₂) = vecRestrict S f₁ + vecRestrict S f₂ := rfl
@[simp] theorem vecRestrict_sub (S : Set Y) (f₁ f₂ : Y → ℝ) :
    vecRestrict S (f₁ - f₂) = vecRestrict S f₁ - vecRestrict S f₂ := rfl
@[simp] theorem vecRestrict_smul (S : Set Y) (c : ℝ) (f : Y → ℝ) :
    vecRestrict S (c • f) = c • vecRestrict S f := rfl
theorem vecRestrict_mono {S : Set Y} {f₁ f₂ : Y → ℝ} (h : f₁ ≤ f₂) :
    vecRestrict S f₁ ≤ vecRestrict S f₂ := fun x ↦ h x.1

/-- Zero-extension `g^{↑Y} : Y → ℝ` of `g : S → ℝ` outside `S : Set Y`. -/
noncomputable def vecExtend (S : Set Y) (g : S → ℝ) (x : Y) : ℝ :=
  let _ := Classical.decPred (· ∈ S); if hx : x ∈ S then g ⟨x, hx⟩ else 0
theorem vecExtend_def (S : Set Y) (g : S → ℝ) [DecidablePred (· ∈ S)] (x : Y) :
    vecExtend S g x = if hx : x ∈ S then g ⟨x, hx⟩ else 0 := by
  change @dite ℝ (x ∈ S) (Classical.decPred (· ∈ S) x) (fun hx ↦ g ⟨x, hx⟩) (fun _ ↦ 0) = _; congr
theorem vecExtend_apply_of_mem {S : Set Y} (g : S → ℝ) {x : Y} (hx : x ∈ S) :
    vecExtend S g x = g ⟨x, hx⟩ := by classical rw [vecExtend_def, dite_eq_left hx]
@[simp, grind =] theorem vecExtend_coe (S : Set Y) (g : S → ℝ) (x : S) :
    vecExtend S g x.1 = g x := vecExtend_apply_of_mem g x.2
theorem vecExtend_apply_of_notMem {S : Set Y} (g : S → ℝ) {x : Y} (hx : x ∉ S) :
    vecExtend S g x = 0 := by classical rw [vecExtend_def, dite_eq_right hx]
@[simp, grind =] theorem vecRestrict_vecExtend (S : Set Y) (g : S → ℝ) :
    vecRestrict S (vecExtend S g) = g := funext fun x ↦ vecExtend_coe S g x
@[simp] theorem vecExtend_zero (S : Set Y) : vecExtend S (0 : S → ℝ) = 0 := by
  ext x; by_cases hx : x ∈ S <;> simp [vecExtend_apply_of_mem, vecExtend_apply_of_notMem, hx]
@[simp] theorem vecExtend_one (S : Set Y) : vecExtend S (1 : S → ℝ) = S.indicator 1 := by
  ext x; by_cases hx : x ∈ S <;> simp [vecExtend_apply_of_mem, vecExtend_apply_of_notMem, hx]
@[simp] theorem vecExtend_vecRestrict (S : Set Y) (f : Y → ℝ) :
    vecExtend S (vecRestrict S f) = S.indicator f := by
  ext x; by_cases hx : x ∈ S <;> simp [vecExtend_apply_of_mem, vecExtend_apply_of_notMem, hx]
@[simp] theorem vecExtend_add (S : Set Y) (g₁ g₂ : S → ℝ) :
    vecExtend S (g₁ + g₂) = vecExtend S g₁ + vecExtend S g₂ := by
  ext x; by_cases hx : x ∈ S <;> simp [vecExtend_apply_of_mem, vecExtend_apply_of_notMem, hx]
@[simp] theorem vecExtend_smul (S : Set Y) (c : ℝ) (g : S → ℝ) :
    vecExtend S (c • g) = c • vecExtend S g := by
  ext x; by_cases hx : x ∈ S <;> simp [vecExtend_apply_of_mem, vecExtend_apply_of_notMem, hx]
theorem vecExtend_mono {S : Set Y} {g₁ g₂ : S → ℝ} (h : g₁ ≤ g₂) :
    vecExtend S g₁ ≤ vecExtend S g₂ := fun x ↦ by
  by_cases hx : x ∈ S
  · rw [vecExtend_apply_of_mem _ hx, vecExtend_apply_of_mem _ hx]; exact h ⟨x, hx⟩
  · simp [vecExtend_apply_of_notMem _ hx]

/-- Restriction `M|_S : (S → ℝ) → (S → ℝ)` of `M : (Y → ℝ) → (Y → ℝ)` via zero-extension. -/
noncomputable def opRestrict (S : Set Y) (M : (Y → ℝ) → (Y → ℝ)) (g : S → ℝ) : S → ℝ :=
  vecRestrict S (M (vecExtend S g))
theorem opRestrict_def (S : Set Y) (M : (Y → ℝ) → (Y → ℝ)) (g : S → ℝ) :
    opRestrict S M g = vecRestrict S (M (vecExtend S g)) := rfl
@[simp, grind =] theorem opRestrict_apply (S : Set Y) (M : (Y → ℝ) → (Y → ℝ)) (g : S → ℝ) (x : S) :
    opRestrict S M g x = M (vecExtend S g) x.1 := rfl
end VecOps

/-- Principal submatrix `T|_S : Matrix S S ℝ` of `T : Matrix X X ℝ` indexed by `S : Set X`. -/
def matRestrict {X : Type*} (S : Set X) (T : Matrix X X ℝ) : Matrix S S ℝ :=
  T.submatrix Subtype.val Subtype.val
theorem matRestrict_def {X : Type*} (S : Set X) (T : Matrix X X ℝ) :
    matRestrict S T = T.submatrix Subtype.val Subtype.val := rfl
@[simp, grind =] theorem matRestrict_apply {X : Type*} (S : Set X) (T : Matrix X X ℝ) (x y : S) :
    matRestrict S T x y = T x.1 y.1 := rfl
theorem matRestrict_eq_submatrixClass {X : Type*} (S : Set X) (T : Matrix X X ℝ) :
    matRestrict S T = T.submatrixClass S := rfl
/-- Operator restriction of `T *ᵥ ·` to `S` coincides with multiplication by `matRestrict S T`. -/
theorem opRestrict_mulVec_eq_matRestrict {X : Type*} [Fintype X] (S : Set X) [Fintype S]
    (T : Matrix X X ℝ) (g : S → ℝ) : opRestrict S (T *ᵥ ·) g = matRestrict S T *ᵥ g := by
  ext x; simp only [opRestrict_apply, Matrix.mulVec, dotProduct, matRestrict_apply]
  let emb : S ↪ X := ⟨Subtype.val, Subtype.coe_injective⟩
  have hsub : ∑ y ∈ (Finset.univ : Finset S).map emb, T x.1 y * vecExtend S g y =
      ∑ y : X, T x.1 y * vecExtend S g y :=
    Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ by
      have hyS : y ∉ S := fun hmem ↦ hy (Finset.mem_map.mpr ⟨⟨y, hmem⟩, Finset.mem_univ _, rfl⟩)
      rw [vecExtend_apply_of_notMem _ hyS, mul_zero]
  rw [← hsub, Finset.sum_map]; exact Finset.sum_congr rfl fun y _ ↦ by simp [emb]
/-- `k`-fold iteration of `opRestrict S (T *ᵥ ·)` coincides with `((matRestrict S T) ^ k) *ᵥ ·`. -/
theorem opRestrict_mulVec_iterate_eq_matRestrict_pow {X : Type*} [Fintype X] [DecidableEq X]
    (S : Set X) [Fintype S] (T : Matrix X X ℝ) (k : ℕ) (g : S → ℝ) :
    (opRestrict S (T *ᵥ ·))^[k] g = ((matRestrict S T) ^ k) *ᵥ g := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, opRestrict_mulVec_eq_matRestrict,
      Matrix.mulVec_mulVec, ← pow_succ']
end RestrictionsAndExtensions

/-! ### 4. Closed-form hitting probabilities and hitting-probability monotone paths (§2.4) -/

section ClosedFormAndMonotonePath
private lemma mulVec_mono_of_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {f g : ι → ℝ} (hfg : f ≤ g) : M *ᵥ f ≤ M *ᵥ g :=
  fun i ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hfg j) (hM i j)
private lemma reaches_compl_of_subset_nonReachSet {X : Type*} {T : Matrix X X ℝ}
    {A S : Set X} (hCS : nonReachSet T A ⊆ S) {x : X} (hx : x ∈ Aᶜ \ S) :
    ∃ y ∉ Aᶜ \ S, Relation.ReflTransGen T.supportDigraph.Adj x y := by
  have hx_notC : x ∉ nonReachSet T A := fun hC ↦ hx.2 (hCS hC)
  have hex : ∃ y ∈ A, SimpleReaches T x y := by
    by_contra hnone; push Not at hnone; exact hx_notC ⟨hx.1, hnone⟩
  obtain ⟨y, hyA, hreach⟩ := hex
  exact ⟨y, fun hyU ↦ hyU.1 hyA, (simpleReaches_iff_reflTransGen T x y).mp hreach⟩

/-- Subspace decomposition `(T *ᵥ f)|_{Aᶜ \ S} = T|_{Aᶜ \ S} *ᵥ f|_{Aᶜ \ S} + (T *ᵥ 𝟙_A)|_{Aᶜ \ S}`
for `f : X → ℝ` equal to `1` on `A` and `0` on `S ⊆ Aᶜ`. -/
theorem vecRestrict_mulVec_eq_matRestrict_add {X : Type*} [Fintype X]
    (T : Matrix X X ℝ) {A S : Set X} [Fintype ↥(Aᶜ \ S)]
    (hS : S ⊆ Aᶜ) {f : X → ℝ} (hfA : ∀ x ∈ A, f x = 1) (hfS : ∀ x ∈ S, f x = 0) :
    vecRestrict (Aᶜ \ S) (T *ᵥ f) = matRestrict (Aᶜ \ S) T *ᵥ vecRestrict (Aᶜ \ S) f +
      vecRestrict (Aᶜ \ S) (T *ᵥ A.indicator 1) := by
  have hf_decomp : f = vecExtend (Aᶜ \ S) (vecRestrict (Aᶜ \ S) f) + A.indicator 1 := by
    ext y; by_cases hyS : y ∈ S
    · rw [Pi.add_apply, vecExtend_apply_of_notMem _ (fun h : y ∈ Aᶜ \ S ↦ h.2 hyS),
        indicator_of_notMem (hS hyS), hfS y hyS, add_zero]
    · by_cases hyA : y ∈ A
      · rw [Pi.add_apply, vecExtend_apply_of_notMem _ (fun h : y ∈ Aᶜ \ S ↦ h.1 hyA),
          indicator_of_mem hyA, Pi.one_apply, hfA y hyA, zero_add]
      · rw [Pi.add_apply, vecExtend_apply_of_mem _ (⟨hyA, hyS⟩ : y ∈ Aᶜ \ S), vecRestrict_apply,
          indicator_of_notMem hyA, add_zero]
  conv_lhs => rw [hf_decomp]
  rw [Matrix.mulVec_add, vecRestrict_add, ← opRestrict_def, opRestrict_mulVec_eq_matRestrict]

/-- Continuous linear endomorphism `f ↦ M *ᵥ f` on `(ι → ℝ)` equipped with the supremum norm. -/
noncomputable def linftyMatrixCLM {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.mkContinuous
    { toFun := (M *ᵥ ·), map_add' := M.mulVec_add,
      map_smul' := fun c f ↦ by simp [Matrix.mulVec_smul] }
    (∑ i : ι, ∑ j : ι, ‖M i j‖)
    fun f ↦ (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (norm_nonneg f))).mpr fun i ↦ by
      calc ‖(M *ᵥ f) i‖ ≤ ∑ j : ι, ‖M i j * f j‖ := norm_sum_le _ _
        _ ≤ ∑ j : ι, ‖M i j‖ * ‖f‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm f j) (norm_nonneg _)
        _ = (∑ j : ι, ‖M i j‖) * ‖f‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ k : ι, ∑ j : ι, ‖M k j‖) * ‖f‖ := mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              (Finset.mem_univ i)) (norm_nonneg f)
theorem linftyMatrixCLM_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    ⇑(linftyMatrixCLM M) = (M *ᵥ ·) := rfl
@[simp, grind =] theorem linftyMatrixCLM_apply {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (f : ι → ℝ) : linftyMatrixCLM M f = M *ᵥ f := rfl
/-- On a nonempty finite index type, `‖linftyMatrixCLM M‖` equals the supremum of `‖M *ᵥ f‖` over
the unit `ℓ_∞`-sphere `{f | ‖f‖ = 1}`. -/
theorem norm_linftyMatrixCLM_eq_sSup_sphere {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) :
    ‖linftyMatrixCLM M‖ = sSup ((fun f : ι → ℝ ↦ ‖M *ᵥ f‖) '' {f | ‖f‖ = 1}) := by
  set S : Set ℝ := (fun f : ι → ℝ ↦ ‖M *ᵥ f‖) '' {f | ‖f‖ = 1}
  have hone : ‖(1 : ι → ℝ)‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp)
    (by obtain ⟨i₀⟩ := ‹Nonempty ι›; simpa only [Pi.one_apply, norm_one] using
      norm_le_pi_norm (1 : ι → ℝ) i₀)
  have hS_bdd : BddAbove S := ⟨‖linftyMatrixCLM M‖, by
    rintro _ ⟨f, hf, rfl⟩; have hf1 : ‖f‖ = 1 := hf
    simpa [hf1] using (linftyMatrixCLM M).le_opNorm f⟩
  refine le_antisymm ((linftyMatrixCLM M).opNorm_le_of_unit_norm
    ((norm_nonneg (M *ᵥ 1)).trans (le_csSup hS_bdd ⟨1, hone, rfl⟩)) fun f hf ↦
      le_csSup hS_bdd ⟨f, hf, rfl⟩)
    (csSup_le ⟨‖M *ᵥ 1‖, 1, hone, rfl⟩ fun _ ⟨f, hf, hrfl⟩ ↦ by
      have hf1 : ‖f‖ = 1 := hf; simpa [← hrfl, hf1] using (linftyMatrixCLM M).le_opNorm f)
/-- For any entrywise nonnegative matrix `M`, `‖linftyMatrixCLM M‖ = ‖M *ᵥ 1‖`. -/
theorem norm_linftyMatrixCLM_eq_norm_mulVec_one_of_nonneg {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    ‖linftyMatrixCLM M‖ = ‖M *ᵥ (1 : ι → ℝ)‖ := by
  refine le_antisymm ?_ ((linftyMatrixCLM M).unit_le_opNorm 1
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp))
  refine (linftyMatrixCLM M).opNorm_le_bound (norm_nonneg (M *ᵥ 1)) fun f ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun i ↦ ?_
  calc ‖(M *ᵥ f) i‖ ≤ ∑ j : ι, ‖M i j * f j‖ := norm_sum_le _ _
    _ ≤ ∑ j : ι, M i j * ‖f‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hM i j)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm f j) (hM i j)
    _ = (M *ᵥ (1 : ι → ℝ)) i * ‖f‖ := by simp [Matrix.mulVec, dotProduct, Finset.sum_mul]
    _ ≤ ‖M *ᵥ (1 : ι → ℝ)‖ * ‖f‖ := mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (norm_le_pi_norm (M *ᵥ (1 : ι → ℝ)) i)) (norm_nonneg f)

section RowStochasticClosedForm
variable {X : Type*} [Fintype X] [DecidableEq X] {T : Matrix X X ℝ}

/-- Minimal-step predecessor property: if `n > 1` is minimal with
`((T ^ n) *ᵥ A.indicator 1) x > 0`, then some `y ∈ Aᶜ \ nonReachSet T A` with `y ≠ x` satisfies
`T x y > 0` and `((T ^ (n - 1)) *ᵥ A.indicator 1) y > 0`. -/
theorem exists_step_pos_pow_sub_one_pos (hT : T ∈ Matrix.rowStochastic ℝ X)
    {A : Set X} {x : X} {n : ℕ} (hn : 1 < n) (hpos : 0 < ((T ^ n) *ᵥ A.indicator 1) x)
    (hmin : ∀ m : ℕ, 1 ≤ m → m < n → ((T ^ m) *ᵥ A.indicator 1) x = 0) :
    ∃ y ∈ Aᶜ \ nonReachSet T A,
      y ≠ x ∧ 0 < T x y ∧ 0 < ((T ^ (n - 1)) *ᵥ A.indicator 1) y := by
  have hvec_nn : ∀ (k : ℕ) (z : X), 0 ≤ ((T ^ k) *ᵥ A.indicator 1) z := fun k z ↦
    Finset.sum_nonneg fun w _ ↦ mul_nonneg
      (((Matrix.IsRowSubstochastic.of_mem_rowStochastic hT).pow k).nonneg z w)
      (by by_cases hw : w ∈ A <;> simp [hw])
  have hsum : ((T ^ n) *ᵥ A.indicator 1) x =
      ∑ z : X, T x z * ((T ^ (n - 1)) *ᵥ A.indicator 1) z := by
    conv_lhs => rw [(Nat.sub_add_cancel hn.le).symm, pow_succ', ← Matrix.mulVec_mulVec]
    rfl
  obtain ⟨y, _, hy_prod⟩ := (Finset.sum_pos_iff_of_nonneg fun z _ ↦
    mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hT) (hvec_nn (n - 1) z)).mp (hsum ▸ hpos)
  have hTxy : 0 < T x y := lt_of_le_of_ne (Matrix.nonneg_of_mem_rowStochastic hT) fun h0 ↦
    by simp [← h0] at hy_prod
  have hy_pow : 0 < ((T ^ (n - 1)) *ᵥ A.indicator 1) y :=
    lt_of_le_of_ne (hvec_nn (n - 1) y) fun h0 ↦ by simp [← h0] at hy_prod
  have hy_notA : y ∉ A := fun hyA ↦ by
    have h1 : 0 < ((T ^ 1) *ᵥ A.indicator 1) x := by
      rw [pow_one, Matrix.mulVec, dotProduct]
      exact lt_of_lt_of_le (by simpa [hyA] using hTxy) (Finset.single_le_sum
        (fun z _ ↦ mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hT)
          (by by_cases hz : z ∈ A <;> simp [hz])) (Finset.mem_univ y))
    exact h1.ne' (hmin 1 le_rfl hn)
  exact ⟨y, ⟨hy_notA, fun hyC ↦
    hy_pow.ne' (((mem_nonReachSet_iff_forall_mulVec_indicator_eq_zero hT).mp hyC).2 (n - 1))⟩,
    fun hyx ↦ hy_pow.ne' (hyx ▸ hmin (n - 1) (by omega) (by omega)), hTxy, hy_pow⟩
/-- Powers of `matRestrict S T` act monotonically on `S → ℝ` for row-stochastic `T`. -/
theorem matRestrict_pow_mulVec_mono (hT : T ∈ Matrix.rowStochastic ℝ X)
    (S : Set X) [Fintype S] (k : ℕ) {f g : S → ℝ} (hfg : f ≤ g) :
    ((matRestrict S T) ^ k) *ᵥ f ≤ ((matRestrict S T) ^ k) *ᵥ g := by
  rw [matRestrict_eq_submatrixClass]
  exact mulVec_mono_of_nonneg
    (((Matrix.IsRowSubstochastic.of_mem_rowStochastic hT).submatrixClass S).pow k).nonneg hfg
/-- For every row-stochastic `T` and subset `S`, `0 ≤ ((matRestrict S T) ^ k) *ᵥ 1`. -/
theorem matRestrict_pow_mulVec_one_nonneg (hT : T ∈ Matrix.rowStochastic ℝ X)
    (S : Set X) [Fintype S] (k : ℕ) : 0 ≤ ((matRestrict S T) ^ k) *ᵥ (1 : S → ℝ) := by
  simpa using matRestrict_pow_mulVec_mono hT S k (zero_le_one : (0 : S → ℝ) ≤ 1)
/-- For every row-stochastic `T` and subset `S`, `((matRestrict S T) ^ k) *ᵥ 1 ≤ 1`. -/
theorem matRestrict_pow_mulVec_one_le_one (hT : T ∈ Matrix.rowStochastic ℝ X)
    (S : Set X) [Fintype S] (k : ℕ) : ((matRestrict S T) ^ k) *ᵥ (1 : S → ℝ) ≤ 1 := fun x ↦ by
  rw [matRestrict_eq_submatrixClass]
  simpa [Matrix.mulVec, dotProduct] using
    (((Matrix.IsRowSubstochastic.of_mem_rowStochastic hT).submatrixClass S).pow k).rowSum_le_one x

section SubspaceContraction
variable {A S : Set X} [Fintype ↥(Aᶜ \ S)]

/-- Eventual strict row-sum contraction on every subset `Aᶜ \ S` with `nonReachSet T A ⊆ S`. -/
theorem exists_pow_matRestrict_lt_one (hT : T ∈ Matrix.rowStochastic ℝ X)
    (hCS : nonReachSet T A ⊆ S) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ k ≥ n, ∀ x : ↥(Aᶜ \ S), (((matRestrict (Aᶜ \ S) T) ^ k) *ᵥ 1) x < 1 := by
  have hsub := Matrix.IsRowSubstochastic.of_mem_rowStochastic hT
  have hMsub := hsub.submatrixClass (Aᶜ \ S)
  obtain ⟨n, hn_pos, hn_lt⟩ := hMsub.exists_pow_forall_rowSum_lt_one fun x ↦
    Matrix.exists_pow_rowSum_lt_one_of_reaches_compl hsub (Aᶜ \ S) x
      (reaches_compl_of_subset_nonReachSet hCS x.2)
  refine ⟨n, hn_pos, fun k hk x ↦ ?_⟩; rw [matRestrict_eq_submatrixClass]
  simpa [Matrix.mulVec, dotProduct] using (hMsub.rowSum_pow_antitone x hk).trans_lt (hn_lt x)

/-- Strict `ℓ_∞`-operator-norm contraction of `(matRestrict (Aᶜ \ S) T) ^ n` when
`nonReachSet T A ⊆ S`. -/
theorem exists_pow_norm_linftyMatrixCLM_matRestrict_lt_one (hT : T ∈ Matrix.rowStochastic ℝ X)
    (hCS : nonReachSet T A ⊆ S) :
    ∃ n : ℕ, 1 ≤ n ∧ ‖linftyMatrixCLM ((matRestrict (Aᶜ \ S) T) ^ n)‖ < 1 := by
  obtain ⟨n, hn1, hn_lt⟩ := exists_pow_matRestrict_lt_one hT hCS
  have hMnn : ∀ x y : ↥(Aᶜ \ S), 0 ≤ ((matRestrict (Aᶜ \ S) T) ^ n) x y := by
    rw [matRestrict_eq_submatrixClass]
    exact (((Matrix.IsRowSubstochastic.of_mem_rowStochastic hT).submatrixClass (Aᶜ \ S)).pow
      n).nonneg
  refine ⟨n, hn1, ?_⟩; rw [norm_linftyMatrixCLM_eq_norm_mulVec_one_of_nonneg hMnn]
  cases isEmpty_or_nonempty ↥(Aᶜ \ S) with
  | inl _ =>
    rw [Subsingleton.elim (((matRestrict (Aᶜ \ S) T) ^ n) *ᵥ (1 : ↥(Aᶜ \ S) → ℝ)) 0, norm_zero]
    exact zero_lt_one
  | inr _ =>
    obtain ⟨x_max, _, hx_max⟩ := Finset.exists_max_image Finset.univ
      (fun x : ↥(Aᶜ \ S) ↦ ‖(((matRestrict (Aᶜ \ S) T) ^ n) *ᵥ (1 : ↥(Aᶜ \ S) → ℝ)) x‖)
      Finset.univ_nonempty
    exact ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x ↦
      hx_max x (Finset.mem_univ x)).trans_lt (by
        rw [Real.norm_of_nonneg (matRestrict_pow_mulVec_one_nonneg hT (Aᶜ \ S) n x_max)]
        exact hn_lt n le_rfl x_max)

/-- Whenever `nonReachSet T A ⊆ S`, `matRestrict (Aᶜ \ S) T` has Perron root strictly below `1`. -/
theorem perronRoot_matRestrict_lt_one (hT : T ∈ Matrix.rowStochastic ℝ X)
    (hCS : nonReachSet T A ⊆ S) : Matrix.perronRoot (matRestrict (Aᶜ \ S) T) < 1 := by
  rw [matRestrict_eq_submatrixClass]
  exact Matrix.perronRoot_submatrixClass_lt_one_of_forall_reaches_compl
    (Matrix.IsRowSubstochastic.of_mem_rowStochastic hT) (Aᶜ \ S)
    fun _ hx ↦ reaches_compl_of_subset_nonReachSet hCS hx

/-- Powers `(matRestrict (Aᶜ \ S) T) ^ k` converge to `0` as `k → ∞` when `nonReachSet T A ⊆ S`. -/
theorem tendsto_pow_matRestrict_zero (hT : T ∈ Matrix.rowStochastic ℝ X)
    (hCS : nonReachSet T A ⊆ S) : Tendsto (fun k : ℕ ↦ (matRestrict (Aᶜ \ S) T) ^ k) atTop (𝓝 0) :=
  Matrix.tendsto_pow_atTop_zero_of_perronRoot_lt_one (perronRoot_matRestrict_lt_one hT hCS)
/-- Survival vectors `((matRestrict (Aᶜ \ S) T) ^ k) *ᵥ 1` decay to `0` as `k → ∞`. -/
theorem tendsto_pow_matRestrict_mulVec_one (hT : T ∈ Matrix.rowStochastic ℝ X)
    (hCS : nonReachSet T A ⊆ S) :
    Tendsto (fun k : ℕ ↦ ((matRestrict (Aᶜ \ S) T) ^ k) *ᵥ (1 : ↥(Aᶜ \ S) → ℝ)) atTop (𝓝 0) := by
  have hcont : Continuous (fun M : Matrix ↥(Aᶜ \ S) ↥(Aᶜ \ S) ℝ ↦ M *ᵥ (1 : ↥(Aᶜ \ S) → ℝ)) := by
    fun_prop
  simpa only [Function.comp_def, Matrix.zero_mulVec] using
    (hcont.tendsto 0).comp (tendsto_pow_matRestrict_zero hT hCS)
/-- Invertibility of `1 - matRestrict (Aᶜ \ S) T` whenever `nonReachSet T A ⊆ S`. -/
theorem isUnit_one_sub_matRestrict (hT : T ∈ Matrix.rowStochastic ℝ X)
    (hCS : nonReachSet T A ⊆ S) : IsUnit (1 - matRestrict (Aᶜ \ S) T) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one (perronRoot_matRestrict_lt_one hT hCS)
/-- Neumann-series `HasSum` expansion of `(1 - matRestrict (Aᶜ \ S) T)⁻¹`. -/
theorem hasSum_pow_matRestrict (hT : T ∈ Matrix.rowStochastic ℝ X) (hCS : nonReachSet T A ⊆ S) :
    HasSum (fun k : ℕ ↦ (matRestrict (Aᶜ \ S) T) ^ k) (1 - matRestrict (Aᶜ \ S) T)⁻¹ :=
  Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one (perronRoot_matRestrict_lt_one hT hCS)
/-- Series identity `(1 - matRestrict (Aᶜ \ S) T)⁻¹ = ∑' k, (matRestrict (Aᶜ \ S) T) ^ k`. -/
theorem inv_one_sub_matRestrict_eq_tsum (hT : T ∈ Matrix.rowStochastic ℝ X)
    (hCS : nonReachSet T A ⊆ S) :
    (1 - matRestrict (Aᶜ \ S) T)⁻¹ = ∑' k : ℕ, (matRestrict (Aᶜ \ S) T) ^ k :=
  (hasSum_pow_matRestrict hT hCS).tsum_eq.symm
/-- Entrywise nonnegativity of `(1 - matRestrict (Aᶜ \ S) T)⁻¹` whenever `nonReachSet T A ⊆ S`. -/
theorem inv_one_sub_matRestrict_nonneg (hT : T ∈ Matrix.rowStochastic ℝ X)
    (hCS : nonReachSet T A ⊆ S) (x y : ↥(Aᶜ \ S)) : 0 ≤ (1 - matRestrict (Aᶜ \ S) T)⁻¹ x y :=
  Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hT)
    (perronRoot_matRestrict_lt_one hT hCS) x y

/-- Subsolution resolvent bound: `u ≤ matRestrict (Aᶜ \ S) T *ᵥ u + b` implies
`u ≤ (1 - matRestrict (Aᶜ \ S) T)⁻¹ *ᵥ b`. -/
theorem le_inv_one_sub_matRestrict_mulVec_of_le (hT : T ∈ Matrix.rowStochastic ℝ X)
    (hCS : nonReachSet T A ⊆ S) {u b : ↥(Aᶜ \ S) → ℝ}
    (hu : u ≤ matRestrict (Aᶜ \ S) T *ᵥ u + b) : u ≤ (1 - matRestrict (Aᶜ \ S) T)⁻¹ *ᵥ b := by
  have hsub : (1 - matRestrict (Aᶜ \ S) T) *ᵥ u ≤ b := fun x ↦ by
    have hx := hu x
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply] at hx ⊢; linarith
  have hmul := mulVec_mono_of_nonneg (inv_one_sub_matRestrict_nonneg hT hCS) hsub
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_matRestrict hT hCS)
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul
/-- Supersolution resolvent bound: `matRestrict (Aᶜ \ S) T *ᵥ u + b ≤ u` implies
`(1 - matRestrict (Aᶜ \ S) T)⁻¹ *ᵥ b ≤ u`. -/
theorem inv_one_sub_matRestrict_mulVec_le_of_le (hT : T ∈ Matrix.rowStochastic ℝ X)
    (hCS : nonReachSet T A ⊆ S) {u b : ↥(Aᶜ \ S) → ℝ}
    (hu : matRestrict (Aᶜ \ S) T *ᵥ u + b ≤ u) : (1 - matRestrict (Aᶜ \ S) T)⁻¹ *ᵥ b ≤ u := by
  have hneg := le_inv_one_sub_matRestrict_mulVec_of_le hT hCS (u := -u) (b := -b) fun x ↦ by
    have hx := hu x; simp only [Matrix.mulVec_neg, Pi.add_apply, Pi.neg_apply] at hx ⊢; linarith
  intro x; have hx := hneg x; simp only [Matrix.mulVec_neg, Pi.neg_apply] at hx; linarith
/-- Closed-form expression for `vecRestrict (Aᶜ \ S) (hitProb T A)` when `nonReachSet T A ⊆ S ⊆ Aᶜ`
and `hitProb T A` vanishes on `S`. -/
theorem vecRestrict_hitProb_eq_inv_one_sub_mulVec_of_subset (hT : T ∈ Matrix.rowStochastic ℝ X)
    (hCS : nonReachSet T A ⊆ S) (hSA : S ⊆ Aᶜ) (hzero : ∀ x ∈ S, hitProb T A x = 0) :
    vecRestrict (Aᶜ \ S) (hitProb T A) =
      (1 - matRestrict (Aᶜ \ S) T)⁻¹ *ᵥ vecRestrict (Aᶜ \ S) (T *ᵥ A.indicator 1) := by
  have hfixed : vecRestrict (Aᶜ \ S) (hitProb T A) =
      matRestrict (Aᶜ \ S) T *ᵥ vecRestrict (Aᶜ \ S) (hitProb T A) +
        vecRestrict (Aᶜ \ S) (T *ᵥ A.indicator 1) :=
    (funext fun x ↦ hitProb_apply_of_notMem hT x.2.1).trans
      (vecRestrict_mulVec_eq_matRestrict_add T hSA (fun _ hx ↦ hitProb_eq_one_of_mem T hx) hzero)
  exact le_antisymm (le_inv_one_sub_matRestrict_mulVec_of_le hT hCS hfixed.le)
    (inv_one_sub_matRestrict_mulVec_le_of_le hT hCS hfixed.ge)

end SubspaceContraction

/-- Eventual strict row-sum contraction on `Aᶜ \ nonReachSet T A`. -/
theorem exists_pow_matRestrict_nonReachSet_lt_one (hT : T ∈ Matrix.rowStochastic ℝ X) (A : Set X)
    [Fintype ↥(Aᶜ \ nonReachSet T A)] : ∃ n : ℕ, 1 ≤ n ∧ ∀ k ≥ n,
      ∀ x : ↥(Aᶜ \ nonReachSet T A),
        (((matRestrict (Aᶜ \ nonReachSet T A) T) ^ k) *ᵥ 1) x < 1 :=
  exists_pow_matRestrict_lt_one hT Subset.rfl
/-- Closed-form formula for `vecRestrict (Aᶜ \ nonReachSet T A) (hitProb T A)`. -/
theorem vecRestrict_hitProb_eq_inv_one_sub_mulVec (hT : T ∈ Matrix.rowStochastic ℝ X) (A : Set X)
    [Fintype ↥(Aᶜ \ nonReachSet T A)] :
    vecRestrict (Aᶜ \ nonReachSet T A) (hitProb T A) =
      (1 - matRestrict (Aᶜ \ nonReachSet T A) T)⁻¹ *ᵥ
        vecRestrict (Aᶜ \ nonReachSet T A) (T *ᵥ A.indicator 1) :=
  vecRestrict_hitProb_eq_inv_one_sub_mulVec_of_subset hT Subset.rfl (nonReachSet_subset_compl T A)
    fun _ hx ↦ (hitProb_eq_zero_iff_mem_nonReachSet hT).mpr hx

/-- From every state `x ∈ Aᶜ \ nonReachSet T A`, there exists a positive-length simple path to `A`
along positive-weight transitions of `T` on which `hitProb T A` is nondecreasing. -/
theorem exists_simplePath_hitProb_monotone (hT : T ∈ Matrix.rowStochastic ℝ X) {A : Set X} {x : X}
    (hx : x ∈ Aᶜ \ nonReachSet T A) :
    ∃ (n : ℕ) (γ : Fin (n + 1) → X),
      1 ≤ n ∧ γ 0 = x ∧ γ (Fin.last n) ∈ A ∧ Function.Injective γ ∧
        ∀ k : Fin n, 0 < T (γ k.castSucc) (γ k.succ) ∧
          hitProb T A (γ k.castSucc) ≤ hitProb T A (γ k.succ) := by
  classical
  let R : X → X → Prop := fun u v ↦ 0 < T u v ∧ hitProb T A u ≤ hitProb T A v
  have hreachA : ∃ z ∈ A, Relation.ReflTransGen R x z := by
    by_contra hno; push Not at hno
    let D : Finset X := Finset.univ.filter fun z ↦ Relation.ReflTransGen R x z
    have hxD : x ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ x, .refl⟩
    obtain ⟨z_max, hz_max_D, hz_max⟩ := Finset.exists_max_image D (hitProb T A) ⟨x, hxD⟩
    have hz_pos : 0 < hitProb T A z_max :=
      lt_of_lt_of_le ((hitProb_pos_iff_notMem_nonReachSet hT).mpr hx.2) (hz_max x hxD)
    let C : Set X := {z | z ∈ D ∧ hitProb T A z = hitProb T A z_max}
    have hC_sub_compl : C ⊆ Aᶜ := fun z hz hzA ↦ hno z hzA (Finset.mem_filter.mp hz.1).2
    have hC_closed : ∀ z ∈ C, ∀ u : X, 0 < T z u → u ∈ C := by
      intro z ⟨hzD, hzp⟩ u hTzu
      have hz_rt : Relation.ReflTransGen R x z := (Finset.mem_filter.mp hzD).2
      have hle_all : ∀ w : X, 0 < T z w → hitProb T A w ≤ hitProb T A z := fun w hTzw ↦ by
        by_cases hle : hitProb T A z ≤ hitProb T A w
        · have hwD : w ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hz_rt.tail ⟨hTzw, hle⟩⟩
          exact (hz_max w hwD).trans_eq hzp.symm
        · exact (not_le.mp hle).le
      have hdiff_zero : ∑ w : X, T z w * (hitProb T A z - hitProb T A w) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          Matrix.sum_row_of_mem_rowStochastic hT z, one_mul]
        have hbell := hitProb_apply_of_notMem hT (hC_sub_compl ⟨hzD, hzp⟩)
        simp only [Matrix.mulVec, dotProduct] at hbell; linarith
      have hterm_nn : ∀ w ∈ (Finset.univ : Finset X),
          0 ≤ T z w * (hitProb T A z - hitProb T A w) := fun w _ ↦ by
        rcases eq_or_lt_of_le (Matrix.nonneg_of_mem_rowStochastic hT (i := z) (j := w)) with
          h0 | hpos
        · simp [← h0]
        · exact mul_nonneg hpos.le (sub_nonneg.mpr (hle_all w hpos))
      have hu_term :=
        (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff_zero u (Finset.mem_univ u)
      have hup : hitProb T A u = hitProb T A z :=
        (mul_eq_zero.mp hu_term).elim (fun h0 ↦ absurd h0 hTzu.ne') fun hsub0 ↦ by linarith
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hz_rt.tail ⟨hTzu, hup.ge⟩⟩, hup.trans hzp⟩
    have hz_in_C : z_max ∈ C := ⟨hz_max_D, rfl⟩
    have hrt_mem : ∀ y : X, Relation.ReflTransGen T.supportDigraph.Adj z_max y → y ∈ C := by
      intro y hrt; induction hrt with
      | refl => exact hz_in_C
      | @tail a b _ hab ih => exact hC_closed a ih b hab
    have hz_nonReach : z_max ∈ nonReachSet T A := ⟨hC_sub_compl hz_in_C, fun y hyA hreach ↦
      hC_sub_compl (hrt_mem y ((simpleReaches_iff_reflTransGen T z_max y).mp hreach)) hyA⟩
    exact hz_pos.ne' ((hitProb_eq_zero_iff_mem_nonReachSet hT).mpr hz_nonReach)
  obtain ⟨z, hzA, hrz⟩ := hreachA
  obtain ⟨n, γ, h0, hlast, hinj, hstep⟩ := (reflTransGen_iff_exists_injective_chain R x z).mp hrz
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (h0.symm.trans hlast ▸ hzA) hx.1
  · exact ⟨n, γ, hn, h0, hlast.symm ▸ hzA, hinj, hstep⟩

end RowStochasticClosedForm
end ClosedFormAndMonotonePath

end Papers.arxiv_2512_16696
