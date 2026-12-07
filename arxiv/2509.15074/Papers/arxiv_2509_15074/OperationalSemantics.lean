module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Geißler, Tobias Winkler, "Weighted
   Automata for Exact Inference in Discrete Probabilistic Programs", arXiv:2509.15074,
   https://arxiv.org/abs/2509.15074. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15074.Semantics
public import Papers.arxiv_2509_15074.MassComputation
public import TauCeti.Probability.Process.MarkovChain
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Soundness Relative to Operational Markov Chain Semantics (Section 5, Def. 8, Thm. 2, Ex. 4)

This module formalizes Section 5 (`main.tex:1101-1200`) of Geißler & Winkler (`arXiv:2509.15074`):

* **Definition 8 (`def:operationalMarkovChain`, `main.tex:1114-1129`)**: `OpState`, `stepRun`,
  `stepPMF`, `opKernel`, `initMeasure`, and `opMarkovChain` constructed via TauCeti's
  `TauCeti.Probability.markovChainLaw`.
* **Theorem 2 (`thm:opequiv`, `main.tex:1139-1149`)**: `operational_soundness`, proving that for
  every normalized PGA `A`, every `iid`-free `ReDiP` program `P` with positive posterior mass, and
  every valuation `σ : V →₀ ℕ`,
  `‖normalize(⟦P⟧(A))‖(σ) = ℙ_P[◇⟨↓, σ⟩ | ¬◇⟨⚡⟩]`.
* **Example 4 (`ex:mc-semantics`, `main.tex:1151-1175`)**: exact operational and denotational
  verification of `({X += Y}[1/2]{skip}) ; observe (X = 0)` on prior `½ + ½ Y²` (`1/2`, `1/4`,
  `1/4`, `2/3`, `1/3`), plus an executable witness for Lemma 1 (`computeMassRat_correct`).
-/

public section

namespace Papers.arxiv_2509_15074

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

/-! ### Definition 8: Operational Markov Chain `ℳ_P(𝒜)` (`def:operationalMarkovChain`) -/

/-- States of the operational Markov chain (`def:operationalMarkovChain`, `main.tex:1119`):
`S = (ReDiP ∪ {↓}) × ℕ^V ∪ {⟨⚡⟩}`. -/
inductive OpState (V : Type) where
  /-- Active execution state `⟨P, σ⟩`. -/
  | run (P : ReDiP V) (σ : V →₀ ℕ)
  /-- Terminated state `⟨↓, σ⟩`. -/
  | term (σ : V →₀ ℕ)
  /-- Absorbing observation-failure sink `⟨⚡⟩`. -/
  | error

/-- Discrete measurable space on operational Markov chain states. -/
instance instMeasurableSpaceOpState (V : Type) : MeasurableSpace (OpState V) := ⊤

/-- Every subset of `OpState V` is measurable. -/
instance instDiscreteMeasurableSpaceOpState (V : Type) : DiscreteMeasurableSpace (OpState V) :=
  ⟨fun _ => trivial⟩

namespace OpState

/-- Predicate selecting non-absorbing running configurations `⟨P, σ⟩`. -/
@[expose] def isRun {V : Type} : OpState V → Prop
  | .run _ _ => True
  | .term _ => False
  | .error => False

end OpState

/-- Two-point Bernoulli PMF on `Bool` with probability `p` for `true` and `1 - p` for `false`. -/
@[expose] noncomputable def coinPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  ⟨fun b => if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞),
    CompleteLattice.summable.hasSum_iff.mpr (by
      rw [tsum_bool]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [← ENNReal.coe_add, tsub_add_cancel_of_le hp, ENNReal.coe_one])⟩

@[simp] theorem coinPMF_true (p : ℝ≥0) (hp : p ≤ 1) : coinPMF p hp true = (p : ℝ≥0∞) := rfl

@[simp] theorem coinPMF_false (p : ℝ≥0) (hp : p ≤ 1) :
    coinPMF p hp false = ((1 - p : ℝ≥0) : ℝ≥0∞) := rfl

/-- Sequential-composition lifting map for small-step transitions (Olmedo et al. 2018). -/
@[expose] def liftSeq {V : Type} (P₂ : ReDiP V) : OpState V → OpState V
  | .run P₁' σ' => .run (.seq P₁' P₂) σ'
  | .term σ' => .run P₂ σ'
  | .error => .error

/-- One-step operational transition PMF from a running state `⟨P, σ⟩` (`fig:opsem`,
`main.tex:1177-1191`, Olmedo et al. 2018 + `Sample` rule). -/
@[expose] noncomputable def stepRun {V : Type} : ReDiP V → (V →₀ ℕ) → PMF (OpState V)
  | .assignZero X, σ => PMF.pure (.term (σ.erase X))
  | .incrConst X n, σ => PMF.pure (.term (σ + Finsupp.single X n))
  | .incrDist X D, σ => D.pmf.map fun n => .term (σ + Finsupp.single X n)
  | .incrVar X Y, σ => PMF.pure (.term (σ + Finsupp.single X (σ Y)))
  | .incrIID _ _ _, _ => PMF.pure .error
  | .coinFlip P₁ p hp P₂, σ =>
      (coinPMF p hp).map fun b => if b then .run P₁ σ else .run P₂ σ
  | .ite φ P₁ P₂, σ => PMF.pure (if φ.evalBool σ then .run P₁ σ else .run P₂ σ)
  | .decr X, σ => PMF.pure (.term (σ - Finsupp.single X 1))
  | .observe φ, σ => PMF.pure (if φ.evalBool σ then .term σ else .error)
  | .seq P₁ P₂, σ => (stepRun P₁ σ).map (liftSeq P₂)

/-- One-step transition PMF of the operational Markov chain (`def:operationalMarkovChain`,
`main.tex:1124-1127`): terminal states `⟨↓, σ⟩` and the error state `⟨⚡⟩` are absorbing. -/
@[expose] noncomputable def stepPMF {V : Type} : OpState V → PMF (OpState V)
  | .run P σ => stepRun P σ
  | .term σ => PMF.pure (.term σ)
  | .error => PMF.pure .error

/-- One-step Markov transition kernel `P` of the operational Markov chain. -/
@[expose] noncomputable def opKernel {V : Type} : Kernel (OpState V) (OpState V) where
  toFun s := (stepPMF s).toMeasure
  measurable' := fun _ _ => MeasurableSet.of_discrete

theorem opKernel_apply {V : Type} (s : OpState V) :
    opKernel s = (stepPMF s).toMeasure := rfl

/-- `opKernel` is a Markov (row-stochastic) transition kernel. -/
instance instIsMarkovKernelOpKernel {V : Type} : IsMarkovKernel (opKernel (V := V)) :=
  ⟨fun s => by rw [opKernel_apply]; infer_instance⟩

/-- Initial sub-probability measure `ι` of `ℳ_P(𝒜)` (`def:operationalMarkovChain`,
`main.tex:1120-1123`), assigning mass `‖𝒜‖(σ)` to `⟨P, σ⟩` and `0` elsewhere. -/
noncomputable def initMeasure {V : Type} (A : FinLinAut V) (P : ReDiP V) : Measure (OpState V) :=
  Measure.sum fun σ : V →₀ ℕ => MvPowerSeries.coeff σ A.behavior • Measure.dirac (.run P σ)

theorem initMeasure_apply {V : Type} (A : FinLinAut V) (P : ReDiP V) (E : Set (OpState V)) :
    initMeasure A P E =
      ∑' σ : V →₀ ℕ, (by
        classical exact if OpState.run P σ ∈ E then MvPowerSeries.coeff σ A.behavior else 0) := by
  classical
  unfold initMeasure
  rw [Measure.sum_apply _ MeasurableSet.of_discrete]
  refine tsum_congr fun σ => ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_apply]
  split_ifs <;> simp

theorem initMeasure_univ {V : Type} (A : FinLinAut V) (P : ReDiP V) :
    initMeasure A P Set.univ = A.mass := by
  rw [initMeasure_apply, FinLinAut.mass_eq_tsum]
  refine tsum_congr fun σ => by simp

theorem initMeasure_isFiniteMeasure {V : Type} {A : FinLinAut V} (hPGA : A.IsPGA) (P : ReDiP V) :
    IsFiniteMeasure (initMeasure A P) :=
  ⟨by rw [initMeasure_univ]; exact lt_of_le_of_lt hPGA ENNReal.one_lt_top⟩

/-- **Definition 8 (`def:operationalMarkovChain`, `main.tex:1114-1129`)**: path measure of the
operational Markov chain `ℳ_P(𝒜)` initialized with `A` and program `P`, built using TauCeti's
`TauCeti.Probability.markovChainLaw`. -/
noncomputable def opMarkovChain {V : Type} (A : FinLinAut V) (P : ReDiP V) :
    Measure (ℕ → OpState V) :=
  TauCeti.Probability.markovChainLaw (initMeasure A P) opKernel

/-- Reachability event `◇⟨↓, σ⟩`: the execution path eventually reaches terminal state `⟨↓, σ⟩`. -/
@[expose] def eventuallyTerm {V : Type} (σ : V →₀ ℕ) : Set (ℕ → OpState V) :=
  {ω | ∃ k : ℕ, ω k = .term σ}

/-- Reachability event `◇⟨⚡⟩`: the execution path eventually violates an `observe` statement. -/
@[expose] def eventuallyError {V : Type} : Set (ℕ → OpState V) :=
  {ω | ∃ k : ℕ, ω k = .error}

/-- Conditional operational termination probability `ℙ_P[◇⟨↓, σ⟩ | ¬◇⟨⚡⟩]`
(`main.tex:1145-1148`). -/
@[expose] noncomputable def condTermProb {V : Type} (A : FinLinAut V) (P : ReDiP V)
    (σ : V →₀ ℕ) : ℝ≥0∞ :=
  opMarkovChain A P (eventuallyTerm σ ∩ eventuallyErrorᶜ) / opMarkovChain A P eventuallyErrorᶜ

/-! ### Reduction of `n`-Step Kernel Powers to `PMF` Algebra -/

section OpSemCore

variable {V : Type}

private theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  rw [PMF.map, PMF.pure_bind]
  rfl

private theorem pmf_map_id {α : Type*} (p : PMF α) : p.map id = p := by
  rw [PMF.map]
  exact PMF.bind_pure p

private theorem pmf_toMeasure_eq_sum (p : PMF (OpState V)) :
    p.toMeasure = Measure.sum fun s => p s • Measure.dirac s := by
  classical
  refine Measure.ext fun E _ => ?_
  rw [PMF.toMeasure_apply_eq_tsum, Measure.sum_apply _ MeasurableSet.of_discrete]
  refine tsum_congr fun s => ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_apply, Set.indicator_apply]
  split_ifs <;> simp

private theorem lintegral_pmf_toMeasure (p : PMF (OpState V)) (f : OpState V → ℝ≥0∞) :
    ∫⁻ s, f s ∂p.toMeasure = ∑' s : OpState V, p s * f s := by
  rw [pmf_toMeasure_eq_sum, lintegral_sum_measure]
  refine tsum_congr fun s => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (fun _ _ => MeasurableSet.of_discrete),
    smul_eq_mul]

/-- `n`-step operational transition PMF obtained by iterating `PMF.bind stepPMF`. -/
noncomputable def stepPMFPow : ℕ → OpState V → PMF (OpState V)
  | 0, s => PMF.pure s
  | n + 1, s => (stepPMFPow n s).bind stepPMF

private theorem stepPMFPow_succ_left (n : ℕ) (s : OpState V) :
    stepPMFPow (n + 1) s = (stepPMF s).bind (stepPMFPow n) := by
  induction n with
  | zero =>
    dsimp only [stepPMFPow]
    rw [PMF.pure_bind, PMF.bind_pure]
  | succ n ih =>
    change (stepPMFPow (n + 1) s).bind stepPMF =
      (stepPMF s).bind (fun t => (stepPMFPow n t).bind stepPMF)
    rw [ih, PMF.bind_bind]

private theorem stepPMFPow_term (n : ℕ) (σ : V →₀ ℕ) :
    stepPMFPow n (.term σ) = PMF.pure (.term σ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [stepPMFPow]
    rw [ih, PMF.pure_bind]
    rfl

private theorem stepPMFPow_error (n : ℕ) :
    stepPMFPow n (.error : OpState V) = PMF.pure .error := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [stepPMFPow]
    rw [ih, PMF.pure_bind]
    rfl

private theorem opKernel_pow_apply (n : ℕ) (s : OpState V) :
    (opKernel ^ n) s = (stepPMFPow n s).toMeasure := by
  induction n with
  | zero =>
    rw [pow_zero]
    change Kernel.id s = (PMF.pure s).toMeasure
    rw [Kernel.id_apply, PMF.toMeasure_pure]
  | succ n ih =>
    refine Measure.ext fun E _ => ?_
    rw [Kernel.pow_succ_apply_eq_lintegral _ n s MeasurableSet.of_discrete, ih,
      lintegral_pmf_toMeasure]
    change (∑' b : OpState V, stepPMFPow n s b * (stepPMF b).toMeasure E) = _
    rw [stepPMFPow, PMF.toMeasure_bind_apply _ _ _ MeasurableSet.of_discrete]

private theorem opKernel_pow_comp_initMeasure (n : ℕ) (A : FinLinAut V) (P : ReDiP V)
    (E : Set (OpState V)) :
    ((opKernel ^ n) ∘ₘ initMeasure A P) E =
      ∑' σ : V →₀ ℕ, MvPowerSeries.coeff σ A.behavior * (stepPMFPow n (.run P σ)).toMeasure E := by
  rw [Measure.bind_apply MeasurableSet.of_discrete (Kernel.aemeasurable _), initMeasure,
    lintegral_sum_measure]
  refine tsum_congr fun σ => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (fun _ _ => MeasurableSet.of_discrete),
    smul_eq_mul, opKernel_pow_apply]

/-! ### Bounded Termination & Big-Step Characterization `finalPMF` -/

/-- Upper bound on the number of small-step transitions needed for a loop-free `ReDiP` program `P`
to reach an absorbing state (`⟨↓, σ⟩` or `⟨⚡⟩`). -/
@[expose] def stepBound : ReDiP V → ℕ
  | .assignZero _ => 1
  | .incrConst _ _ => 1
  | .incrDist _ _ => 1
  | .incrVar _ _ => 1
  | .incrIID _ _ _ => 1
  | .coinFlip P₁ _ _ P₂ => 1 + max (stepBound P₁) (stepBound P₂)
  | .ite _ P₁ P₂ => 1 + max (stepBound P₁) (stepBound P₂)
  | .decr _ => 1
  | .observe _ => 1
  | .seq P₁ P₂ => stepBound P₁ + stepBound P₂

/-- Eventual absorbing-state PMF reached by `P` from initial valuation `σ`. -/
noncomputable def finalPMF : ReDiP V → (V →₀ ℕ) → PMF (OpState V)
  | .assignZero X, σ => PMF.pure (.term (σ.erase X))
  | .incrConst X n, σ => PMF.pure (.term (σ + Finsupp.single X n))
  | .incrDist X D, σ => D.pmf.map fun n => .term (σ + Finsupp.single X n)
  | .incrVar X Y, σ => PMF.pure (.term (σ + Finsupp.single X (σ Y)))
  | .incrIID _ _ _, _ => PMF.pure .error
  | .coinFlip P₁ p hp P₂, σ =>
      (coinPMF p hp).bind fun b => if b then finalPMF P₁ σ else finalPMF P₂ σ
  | .ite φ P₁ P₂, σ => if φ.evalBool σ then finalPMF P₁ σ else finalPMF P₂ σ
  | .decr X, σ => PMF.pure (.term (σ - Finsupp.single X 1))
  | .observe φ, σ => PMF.pure (if φ.evalBool σ then .term σ else .error)
  | .seq P₁ P₂, σ =>
      (finalPMF P₁ σ).bind fun s => match s with
        | .term σ' => finalPMF P₂ σ'
        | _ => PMF.pure .error

private theorem finalPMF_not_isRun (P : ReDiP V) (σ : V →₀ ℕ) {s : OpState V} (hs : s.isRun) :
    finalPMF P σ s = 0 := by
  induction P generalizing σ s with
  | assignZero X =>
    cases s with
    | run _ _ => simp [finalPMF]
    | term _ | error => cases hs
  | incrConst X n =>
    cases s with
    | run _ _ => simp [finalPMF]
    | term _ | error => cases hs
  | incrDist X D =>
    cases s with
    | run _ _ => simp [finalPMF, PMF.map_apply]
    | term _ | error => cases hs
  | incrVar X Y =>
    cases s with
    | run _ _ => simp [finalPMF]
    | term _ | error => cases hs
  | incrIID X D Y =>
    cases s with
    | run _ _ => simp [finalPMF]
    | term _ | error => cases hs
  | coinFlip P₁ p hp P₂ ih₁ ih₂ =>
    dsimp only [finalPMF]
    rw [PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun b => ?_
    cases b <;> simp [ih₁ σ hs, ih₂ σ hs]
  | ite φ P₁ P₂ ih₁ ih₂ =>
    dsimp only [finalPMF]
    split_ifs
    · exact ih₁ σ hs
    · exact ih₂ σ hs
  | decr X =>
    cases s with
    | run _ _ => simp [finalPMF]
    | term _ | error => cases hs
  | observe φ =>
    cases s with
    | run _ _ =>
      dsimp only [finalPMF]
      split_ifs <;> simp
    | term _ | error => cases hs
  | seq P₁ P₂ ih₁ ih₂ =>
    dsimp only [finalPMF]
    rw [PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun t => ?_
    cases t with
    | run Q τ =>
      rw [ih₁ σ (s := OpState.run Q τ) trivial, zero_mul]
    | term σ' =>
      rw [ih₂ σ' hs, mul_zero]
    | error =>
      cases s with
      | run _ _ => simp
      | term _ | error => cases hs

/-- Helper combining a continuation PMF on terminal states with error propagation. -/
private noncomputable def bindCont (cont : (V →₀ ℕ) → PMF (OpState V)) :
    OpState V → PMF (OpState V)
  | .term σ' => cont σ'
  | _ => PMF.pure .error

private theorem bindCont_finalPMF_seq (P₁ P₂ : ReDiP V) (σ : V →₀ ℕ)
    (cont : (V →₀ ℕ) → PMF (OpState V)) :
    (finalPMF (.seq P₁ P₂) σ).bind (bindCont cont) =
      (finalPMF P₁ σ).bind fun s => match s with
        | .term σ' => (finalPMF P₂ σ').bind (bindCont cont)
        | _ => PMF.pure .error := by
  dsimp only [finalPMF]
  rw [PMF.bind_bind]
  refine PMF.ext fun u => ?_
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun s => ?_
  cases s with
  | run Q τ => simp [PMF.pure_bind, bindCont]
  | term σ' => rfl
  | error => simp [PMF.pure_bind, bindCont]

/-- Continuation-polymorphic bounded-termination theorem: under any small-step-compatible
continuation wrapper `wrap` (such as `id` or nested `liftSeq`), executing `P` for at least
`stepBound P + B` steps yields `(finalPMF P σ).bind (bindCont cont)`. -/
private theorem stepPMFPow_wrap (P : ReDiP V) :
    ∀ (wrap : OpState V → OpState V) (cont : (V →₀ ℕ) → PMF (OpState V)) (B : ℕ)
      (_h_err : wrap .error = .error)
      (_h_step : ∀ Q σ, stepPMF (wrap (.run Q σ)) = (stepRun Q σ).map wrap)
      (_h_term : ∀ σ m, B ≤ m → stepPMFPow m (wrap (.term σ)) = cont σ)
      (σ : V →₀ ℕ) (k : ℕ) (_hk : stepBound P + B ≤ k),
      stepPMFPow k (wrap (.run P σ)) = (finalPMF P σ).bind (bindCont cont) := by
  induction P with
  | assignZero X =>
    intro wrap cont B _ h_step h_term σ k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by dsimp only [stepBound] at hk; omega⟩
    have hm : B ≤ m := by dsimp only [stepBound] at hk; omega
    rw [stepPMFPow_succ_left, h_step]
    dsimp only [stepRun, finalPMF]
    rw [pmf_map_pure, PMF.pure_bind, PMF.pure_bind, bindCont, h_term _ _ hm]
  | incrConst X n =>
    intro wrap cont B _ h_step h_term σ k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by dsimp only [stepBound] at hk; omega⟩
    have hm : B ≤ m := by dsimp only [stepBound] at hk; omega
    rw [stepPMFPow_succ_left, h_step]
    dsimp only [stepRun, finalPMF]
    rw [pmf_map_pure, PMF.pure_bind, PMF.pure_bind, bindCont, h_term _ _ hm]
  | incrDist X D =>
    intro wrap cont B _ h_step h_term σ k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by dsimp only [stepBound] at hk; omega⟩
    have hm : B ≤ m := by dsimp only [stepBound] at hk; omega
    rw [stepPMFPow_succ_left, h_step]
    dsimp only [stepRun, finalPMF]
    rw [PMF.map_comp, PMF.bind_map, PMF.bind_map]
    refine PMF.ext fun u => ?_
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun n => ?_
    dsimp only [Function.comp_apply, bindCont]
    rw [h_term _ _ hm]
  | incrVar X Y =>
    intro wrap cont B _ h_step h_term σ k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by dsimp only [stepBound] at hk; omega⟩
    have hm : B ≤ m := by dsimp only [stepBound] at hk; omega
    rw [stepPMFPow_succ_left, h_step]
    dsimp only [stepRun, finalPMF]
    rw [pmf_map_pure, PMF.pure_bind, PMF.pure_bind, bindCont, h_term _ _ hm]
  | incrIID X D Y =>
    intro wrap cont B h_err h_step _ σ k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by dsimp only [stepBound] at hk; omega⟩
    rw [stepPMFPow_succ_left, h_step]
    dsimp only [stepRun, finalPMF]
    rw [pmf_map_pure, PMF.pure_bind, PMF.pure_bind]
    dsimp only [bindCont]
    rw [h_err, stepPMFPow_error]
  | coinFlip P₁ p hp P₂ ih₁ ih₂ =>
    intro wrap cont B h_err h_step h_term σ k hk
    dsimp only [stepBound] at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm1 : stepBound P₁ + B ≤ m := by omega
    have hm2 : stepBound P₂ + B ≤ m := by omega
    rw [stepPMFPow_succ_left, h_step]
    dsimp only [stepRun, finalPMF]
    rw [PMF.map_comp, PMF.bind_map, PMF.bind_bind]
    refine PMF.ext fun u => ?_
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun b => ?_
    cases b
    · dsimp only [Function.comp_apply]
      simp only [Bool.false_eq_true, ite_false]
      rw [ih₂ wrap cont B h_err h_step h_term σ m hm2]
    · dsimp only [Function.comp_apply]
      simp only [ite_true]
      rw [ih₁ wrap cont B h_err h_step h_term σ m hm1]
  | ite φ P₁ P₂ ih₁ ih₂ =>
    intro wrap cont B h_err h_step h_term σ k hk
    dsimp only [stepBound] at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm1 : stepBound P₁ + B ≤ m := by omega
    have hm2 : stepBound P₂ + B ≤ m := by omega
    rw [stepPMFPow_succ_left, h_step]
    dsimp only [stepRun, finalPMF]
    rw [pmf_map_pure, PMF.pure_bind]
    cases hφ : φ.evalBool σ
    · simp only [Bool.false_eq_true, ite_false]
      exact ih₂ wrap cont B h_err h_step h_term σ m hm2
    · simp only [ite_true]
      exact ih₁ wrap cont B h_err h_step h_term σ m hm1
  | decr X =>
    intro wrap cont B _ h_step h_term σ k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by dsimp only [stepBound] at hk; omega⟩
    have hm : B ≤ m := by dsimp only [stepBound] at hk; omega
    rw [stepPMFPow_succ_left, h_step]
    dsimp only [stepRun, finalPMF]
    rw [pmf_map_pure, PMF.pure_bind, PMF.pure_bind, bindCont, h_term _ _ hm]
  | observe φ =>
    intro wrap cont B h_err h_step h_term σ k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by dsimp only [stepBound] at hk; omega⟩
    have hm : B ≤ m := by dsimp only [stepBound] at hk; omega
    rw [stepPMFPow_succ_left, h_step]
    dsimp only [stepRun, finalPMF]
    rw [pmf_map_pure, PMF.pure_bind, PMF.pure_bind]
    cases hφ : φ.evalBool σ
    · simp only [Bool.false_eq_true, ite_false]
      dsimp only [bindCont]
      rw [h_err]
      exact stepPMFPow_error m
    · simp only [ite_true]
      dsimp only [bindCont]
      exact h_term _ _ hm
  | seq P₁ P₂ ih₁ ih₂ =>
    intro wrap cont B h_err h_step h_term σ k hk
    dsimp only [stepBound] at hk
    let wrap' : OpState V → OpState V := wrap ∘ liftSeq P₂
    let cont' : (V →₀ ℕ) → PMF (OpState V) := fun σ' => (finalPMF P₂ σ').bind (bindCont cont)
    have h_err' : wrap' .error = .error := by simp [wrap', liftSeq, h_err]
    have h_step' : ∀ Q τ, stepPMF (wrap' (.run Q τ)) = (stepRun Q τ).map wrap' := by
      intro Q τ
      change stepPMF (wrap (.run (.seq Q P₂) τ)) = (stepRun Q τ).map (wrap ∘ liftSeq P₂)
      rw [h_step (.seq Q P₂) τ, stepRun, PMF.map_comp]
    have h_term' : ∀ τ m, stepBound P₂ + B ≤ m → stepPMFPow m (wrap' (.term τ)) = cont' τ := by
      intro τ m hm
      change stepPMFPow m (wrap (.run P₂ τ)) = (finalPMF P₂ τ).bind (bindCont cont)
      exact ih₂ wrap cont B h_err h_step h_term τ m hm
    have h1 := ih₁ wrap' cont' (stepBound P₂ + B) h_err' h_step' h_term' σ k (by omega)
    rw [bindCont_finalPMF_seq]
    exact h1

/-- Every loop-free `ReDiP` program `P` reaches its absorbing distribution `finalPMF P σ` within
`stepBound P` transitions. -/
theorem stepPMFPow_eq_finalPMF (P : ReDiP V) (σ : V →₀ ℕ) {k : ℕ} (hk : stepBound P ≤ k) :
    stepPMFPow k (.run P σ) = finalPMF P σ := by
  classical
  have h := stepPMFPow_wrap P id (fun σ' => PMF.pure (.term σ')) 0 rfl
    (fun Q τ => by dsimp only [id, stepPMF]; exact (pmf_map_id _).symm)
    (fun τ m _ => stepPMFPow_term m τ) σ k (by omega)
  dsimp only [id] at h
  rw [h]
  refine PMF.ext fun u => ?_
  rw [PMF.bind_apply]
  have hterm : ∀ s : OpState V, finalPMF P σ s * bindCont (fun σ' => PMF.pure (.term σ')) s u =
      if s = u then finalPMF P σ u else 0 := by
    intro s
    cases s with
    | run Q τ =>
      have h0 : finalPMF P σ (.run Q τ) = 0 :=
        finalPMF_not_isRun P σ (s := OpState.run Q τ) trivial
      by_cases hsu : OpState.run Q τ = u
      · subst hsu; simp [h0]
      · simp [h0, hsu]
    | term σ' =>
      dsimp only [bindCont]
      rw [PMF.pure_apply]
      by_cases hsu : OpState.term σ' = u
      · subst hsu; simp
      · have hne : u ≠ OpState.term σ' := Ne.symm hsu
        simp [hsu, hne]
    | error =>
      dsimp only [bindCont]
      rw [PMF.pure_apply]
      by_cases hsu : (OpState.error : OpState V) = u
      · subst hsu; simp
      · have hne : u ≠ (OpState.error : OpState V) := Ne.symm hsu
        simp [hsu, hne]
  simp_rw [hterm, tsum_ite_eq]

/-! ### Path-Event Reduction for Absorbing Terminal and Error States -/

private theorem measure_eq_of_symmDiff_subset_null {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E₁ E₂ Bad : Set α}
    (h1 : E₁ ⊆ E₂ ∪ Bad) (h2 : E₂ ⊆ E₁ ∪ Bad) (hBad : μ Bad = 0) :
    μ E₁ = μ E₂ :=
  le_antisymm
    ((measure_mono h1).trans ((measure_union_le _ _).trans (by rw [hBad, add_zero])))
    ((measure_mono h2).trans ((measure_union_le _ _).trans (by rw [hBad, add_zero])))

private theorem opMarkovChain_null_pair {A : FinLinAut V} (hPGA : A.IsPGA) (P : ReDiP V)
    (S₁ S₂ : Set (OpState V)) (hzero : ∀ a ∈ S₁, opKernel a S₂ = 0) (n : ℕ) :
    opMarkovChain A P {ω | ω n ∈ S₁ ∧ ω (n + 1) ∈ S₂} = 0 := by
  have : IsFiniteMeasure (initMeasure A P) := initMeasure_isFiniteMeasure hPGA P
  have hpre : {ω : ℕ → OpState V | ω n ∈ S₁ ∧ ω (n + 1) ∈ S₂} =
      (fun ω : ℕ → OpState V => (ω n, ω (n + 1))) ⁻¹' (S₁ ×ˢ S₂) := rfl
  have hmeas_prod : MeasurableSet (S₁ ×ˢ S₂) :=
    MeasurableSet.prod MeasurableSet.of_discrete MeasurableSet.of_discrete
  have hmeas_pair : Measurable (fun ω : ℕ → OpState V => (ω n, ω (n + 1))) :=
    (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
  rw [hpre, ← Measure.map_apply hmeas_pair hmeas_prod]
  unfold opMarkovChain
  rw [TauCeti.Probability.markovChainLaw_map_pair_succ, Measure.compProd_apply hmeas_prod]
  have hint : ∀ a : OpState V, opKernel a (Prod.mk a ⁻¹' (S₁ ×ˢ S₂)) = 0 := by
    intro a
    by_cases ha : a ∈ S₁
    · have hsec : Prod.mk a ⁻¹' (S₁ ×ˢ S₂) = S₂ := by ext b; simp [ha]
      rw [hsec]
      exact hzero a ha
    · have hsec : Prod.mk a ⁻¹' (S₁ ×ˢ S₂) = ∅ := by ext b; simp [ha]
      rw [hsec, measure_empty]
  rw [lintegral_congr hint, lintegral_zero]

private theorem opKernel_of_not_isRun {s : OpState V} (hs : ¬ s.isRun) :
    opKernel s = Measure.dirac s := by
  cases s with
  | run _ _ => exact absurd trivial hs
  | term σ => rw [opKernel_apply, stepPMF, PMF.toMeasure_pure]
  | error => rw [opKernel_apply, stepPMF, PMF.toMeasure_pure]

private theorem opMarkovChain_run_at_stepBound_null (A : FinLinAut V) (P : ReDiP V) :
    opMarkovChain A P {ω | (ω (stepBound P)).isRun} = 0 := by
  classical
  have hpre : {ω : ℕ → OpState V | (ω (stepBound P)).isRun} =
      (fun ω : ℕ → OpState V => ω (stepBound P)) ⁻¹' {s | s.isRun} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply (stepBound P)) MeasurableSet.of_discrete]
  unfold opMarkovChain
  rw [Measure.markovChainLaw_map_eval, opKernel_pow_comp_initMeasure]
  refine tsum_eq_zero_iff.mpr fun σ => ?_
  rw [stepPMFPow_eq_finalPMF P σ le_rfl, PMF.toMeasure_apply_eq_tsum]
  have h0 : (∑' s : OpState V, ({s : OpState V | s.isRun}).indicator (finalPMF P σ) s) = 0 := by
    refine tsum_eq_zero_iff.mpr fun s => ?_
    rw [Set.indicator_apply]
    split_ifs with hs
    · exact finalPMF_not_isRun P σ hs
    · rfl
  rw [h0, mul_zero]

private theorem opMarkovChain_badAbsorbing_null {A : FinLinAut V} (hPGA : A.IsPGA) (P : ReDiP V)
    (y : OpState V) (hy : ¬ y.isRun) :
    opMarkovChain A P
      ({ω | (ω (stepBound P)).isRun} ∪
        (⋃ n : ℕ, {ω | ω n = y ∧ ω (n + 1) ≠ y}) ∪
        (⋃ n : ℕ, {ω | ¬ (ω n).isRun ∧ ω n ≠ y ∧ ω (n + 1) = y}) ∪
        (⋃ n : ℕ, {ω | ¬ (ω n).isRun ∧ (ω (n + 1)).isRun})) = 0 := by
  refine measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_) ?_
  · exact opMarkovChain_run_at_stepBound_null A P
  · refine measure_iUnion_null fun n =>
      opMarkovChain_null_pair hPGA P {y} {y}ᶜ (fun a ha => ?_) n
    rw [Set.mem_singleton_iff.mp ha, opKernel_of_not_isRun hy,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp
  · refine measure_iUnion_null fun n => ?_
    have hset : {ω : ℕ → OpState V | ¬ (ω n).isRun ∧ ω n ≠ y ∧ ω (n + 1) = y} =
        {ω | ω n ∈ ({s : OpState V | ¬ s.isRun ∧ s ≠ y} : Set (OpState V)) ∧
          ω (n + 1) ∈ ({y} : Set (OpState V))} := by
      ext ω; simp [and_assoc]
    rw [hset]
    refine opMarkovChain_null_pair hPGA P {s | ¬ s.isRun ∧ s ≠ y} {y} (fun a ha => ?_) n
    rw [opKernel_of_not_isRun ha.1, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp [ha.2]
  · refine measure_iUnion_null fun n =>
      opMarkovChain_null_pair hPGA P {s | ¬ s.isRun} {s | s.isRun} (fun a ha => ?_) n
    have hnot : a ∉ ({s : OpState V | s.isRun} : Set (OpState V)) := ha
    rw [opKernel_of_not_isRun ha, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    exact Set.indicator_of_notMem hnot _

private theorem eventually_iff_at_stepBound_of_not_bad (P : ReDiP V) (y : OpState V)
    {ω : ℕ → OpState V}
    (hnot : ω ∉
      ({ω | (ω (stepBound P)).isRun} ∪
        (⋃ n : ℕ, {ω | ω n = y ∧ ω (n + 1) ≠ y}) ∪
        (⋃ n : ℕ, {ω | ¬ (ω n).isRun ∧ ω n ≠ y ∧ ω (n + 1) = y}) ∪
        (⋃ n : ℕ, {ω | ¬ (ω n).isRun ∧ (ω (n + 1)).isRun}))) :
    (∃ k : ℕ, ω k = y) ↔ ω (stepBound P) = y := by
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hnot
  rcases hnot with ⟨⟨⟨hN_notRun, h_stay⟩, h_noEnter⟩, h_noRevive⟩
  have h_notRun_ge : ∀ d : ℕ, ¬ (ω (stepBound P + d)).isRun := by
    intro d
    induction d with
    | zero => exact hN_notRun
    | succ d ih =>
      intro hrun
      exact h_noRevive (stepBound P + d) ⟨ih, hrun⟩
  have h_stay_ge : ∀ k d : ℕ, ω k = y → ω (k + d) = y := by
    intro k d hk
    induction d with
    | zero => exact hk
    | succ d ih =>
      by_contra hne
      exact h_stay (k + d) ⟨ih, hne⟩
  have h_avoid_ge : ω (stepBound P) ≠ y → ∀ d : ℕ, ω (stepBound P + d) ≠ y := by
    intro hne d
    induction d with
    | zero => exact hne
    | succ d ih =>
      intro heq
      exact h_noEnter (stepBound P + d) ⟨h_notRun_ge d, ih, heq⟩
  constructor
  · rintro ⟨k, hk⟩
    by_cases hle : k ≤ stepBound P
    · have h := h_stay_ge k (stepBound P - k) hk
      rwa [Nat.add_sub_cancel' hle] at h
    · by_contra hne
      have h := h_avoid_ge hne (k - stepBound P)
      rw [Nat.add_sub_cancel' (by omega)] at h
      exact h hk
  · intro hN
    exact ⟨stepBound P, hN⟩

private theorem opMarkovChain_eventually_eq_stepBound {A : FinLinAut V} (hPGA : A.IsPGA)
    (P : ReDiP V) (y : OpState V) (hy : ¬ y.isRun) :
    opMarkovChain A P {ω | ∃ k : ℕ, ω k = y} =
      ∑' σ : V →₀ ℕ, MvPowerSeries.coeff σ A.behavior * finalPMF P σ y := by
  let Bad : Set (ℕ → OpState V) :=
    {ω | (ω (stepBound P)).isRun} ∪
      (⋃ n : ℕ, {ω | ω n = y ∧ ω (n + 1) ≠ y}) ∪
      (⋃ n : ℕ, {ω | ¬ (ω n).isRun ∧ ω n ≠ y ∧ ω (n + 1) = y}) ∪
      (⋃ n : ℕ, {ω | ¬ (ω n).isRun ∧ (ω (n + 1)).isRun})
  have hBad : opMarkovChain A P Bad = 0 := opMarkovChain_badAbsorbing_null hPGA P y hy
  have heq : opMarkovChain A P {ω | ∃ k : ℕ, ω k = y} =
      opMarkovChain A P {ω | ω (stepBound P) = y} := by
    refine measure_eq_of_symmDiff_subset_null ?_ ?_ hBad
    · intro ω hω
      by_cases hb : ω ∈ Bad
      · exact Or.inr hb
      · exact Or.inl ((eventually_iff_at_stepBound_of_not_bad P y hb).mp hω)
    · intro ω hω
      by_cases hb : ω ∈ Bad
      · exact Or.inr hb
      · exact Or.inl ((eventually_iff_at_stepBound_of_not_bad P y hb).mpr hω)
  rw [heq]
  unfold opMarkovChain
  rw [Measure.markovChainLaw_setOf_apply_eq_comp, opKernel_pow_comp_initMeasure]
  refine tsum_congr fun σ => ?_
  rw [stepPMFPow_eq_finalPMF P σ le_rfl,
    PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]

/-! ### Exact Denotational-Operational Agreement (`thm:opequiv`) -/

private theorem tsum_finalPMF_term_add_error (P : ReDiP V) (σ : V →₀ ℕ) :
    (∑' τ : V →₀ ℕ, finalPMF P σ (.term τ)) + finalPMF P σ .error = 1 := by
  classical
  have htot : (∑' s : OpState V, finalPMF P σ s) = 1 := (finalPMF P σ).tsum_coe
  let S : Set (OpState V) := {s | ∃ τ, s = .term τ}
  have hsplit : ∀ s : OpState V, finalPMF P σ s =
      (if s ∈ S then finalPMF P σ s else 0) + (if s = .error then finalPMF P σ .error else 0) := by
    intro s
    cases s with
    | run Q τ =>
      have hnotS : OpState.run Q τ ∉ S := by rintro ⟨_, h⟩; cases h
      simp [hnotS, finalPMF_not_isRun P σ (s := OpState.run Q τ) trivial]
    | term τ =>
      have hS : OpState.term τ ∈ S := ⟨τ, rfl⟩
      simp [hS]
    | error =>
      have hnotS : (OpState.error : OpState V) ∉ S := by rintro ⟨_, h⟩; cases h
      simp [hnotS]
  rw [← htot]
  have hsum : (∑' s : OpState V, finalPMF P σ s) =
      ∑' s : OpState V, ((if s ∈ S then finalPMF P σ s else 0) +
        (if s = .error then finalPMF P σ .error else 0)) :=
    tsum_congr hsplit
  rw [hsum, tsum_add, tsum_ite_eq]
  congr 1
  let e : (V →₀ ℕ) ≃ ↥S :=
    { toFun := fun τ => ⟨.term τ, ⟨τ, rfl⟩⟩
      invFun := fun s => match s.1 with | .term τ => τ | _ => 0
      left_inv := fun _ => rfl
      right_inv := fun ⟨s, hs⟩ => Subtype.ext (by rcases hs with ⟨τ, rfl⟩; rfl) }
  rw [← tsum_subtype_eq_of_support_subset (s := S)]
  · rw [← Equiv.tsum_eq e]
    refine tsum_congr fun τ => ?_
    have hS : OpState.term τ ∈ S := ⟨τ, rfl⟩
    change _ = if OpState.term τ ∈ S then finalPMF P σ (.term τ) else 0
    simp [hS]
  · intro s hs
    simp only [Function.mem_support, ne_eq] at hs
    by_contra hnot
    exact hs (by simp [hnot])

private theorem tsum_coeff_mul_finalPMF_term [DecidableEq V] {A : FinLinAut V} (hA : A.IsNormalized)
    {P : ReDiP V} (hP : P.HasNoIID) (τ : V →₀ ℕ) :
    (∑' σ : V →₀ ℕ, MvPowerSeries.coeff σ A.behavior * finalPMF P σ (.term τ)) =
      MvPowerSeries.coeff τ (evalProg P A).behavior := by
  induction P generalizing A τ with
  | assignZero X =>
    rw [coeff_evalProg_assignZero hA]
    dsimp only [finalPMF]
    have hterm : ∀ σ : V →₀ ℕ,
        MvPowerSeries.coeff σ A.behavior * (PMF.pure (OpState.term (σ.erase X))) (OpState.term τ) =
        if σ.erase X = τ then MvPowerSeries.coeff σ A.behavior else 0 := fun σ => by
      rw [PMF.pure_apply]
      by_cases h : σ.erase X = τ
      · simp [h]
      · have hne : (OpState.term τ : OpState V) ≠ OpState.term (σ.erase X) := fun heq =>
          h (OpState.term.inj heq).symm
        simp [h, hne]
    simp_rw [hterm]
    by_cases hτ : τ X = 0
    · simp only [hτ, ite_true]
      let e : ℕ ≃ ↥{σ : V →₀ ℕ | σ.erase X = τ} :=
        { toFun := fun k => ⟨τ + Finsupp.single X k, by
            change (τ + Finsupp.single X k).erase X = τ
            ext Y
            by_cases hY : Y = X
            · subst hY; simp [hτ]
            · simp [Finsupp.erase_ne hY]⟩
          invFun := fun σ => σ.1 X
          left_inv := fun k => by simp [hτ]
          right_inv := fun ⟨σ, hσ⟩ => Subtype.ext (by
            change σ.erase X = τ at hσ
            ext Y
            by_cases hY : Y = X
            · subst hY; simp [hτ]
            · have hY' := DFunLike.congr_fun hσ Y
              rw [Finsupp.erase_ne hY] at hY'
              simp [Finsupp.single_eq_of_ne hY, hY']) }
      rw [← tsum_subtype_eq_of_support_subset (s := {σ : V →₀ ℕ | σ.erase X = τ})]
      · rw [← Equiv.tsum_eq e]
        refine tsum_congr fun k => ?_
        have hok : (τ + Finsupp.single X k).erase X = τ := (e k).2
        simp only [e, Equiv.coe_fn_mk, hok, ite_true]
      · intro σ hσ
        simp only [Function.mem_support, ne_eq] at hσ
        by_contra hnot
        change ¬ σ.erase X = τ at hnot
        exact hσ (by simp [hnot])
    · simp only [hτ, ite_false]
      refine tsum_eq_zero_iff.mpr fun σ => ?_
      have hne : σ.erase X ≠ τ := fun h => hτ (by rw [← h, Finsupp.erase_same])
      simp [hne]
  | incrConst X n =>
    rw [coeff_evalProg_incrConst hA]
    dsimp only [finalPMF]
    have hterm : ∀ σ : V →₀ ℕ,
        MvPowerSeries.coeff σ A.behavior *
          (PMF.pure (OpState.term (σ + Finsupp.single X n))) (OpState.term τ) =
        if σ + Finsupp.single X n = τ then MvPowerSeries.coeff σ A.behavior else 0 := fun σ => by
      rw [PMF.pure_apply]
      by_cases h : σ + Finsupp.single X n = τ
      · simp [h]
      · have hne : (OpState.term τ : OpState V) ≠ OpState.term (σ + Finsupp.single X n) :=
          fun heq => h (OpState.term.inj heq).symm
        simp [h, hne]
    simp_rw [hterm]
    by_cases hle : n ≤ τ X
    · simp only [hle, ite_true]
      have hsub : (τ - Finsupp.single X n) + Finsupp.single X n = τ := by
        ext Y
        by_cases hY : Y = X
        · subst hY; simp; omega
        · simp [Finsupp.single_eq_of_ne hY]
      have hrew : ∀ σ : V →₀ ℕ,
          (if σ + Finsupp.single X n = τ then MvPowerSeries.coeff σ A.behavior else 0) =
          if σ = τ - Finsupp.single X n then MvPowerSeries.coeff σ A.behavior else 0 := fun σ => by
        by_cases h : σ = τ - Finsupp.single X n
        · subst h; simp [hsub]
        · have hne : σ + Finsupp.single X n ≠ τ := fun heq =>
            h (add_right_cancel (heq.trans hsub.symm))
          simp [h, hne]
      simp_rw [hrew, tsum_ite_eq]
    · simp only [hle, ite_false]
      refine tsum_eq_zero_iff.mpr fun σ => ?_
      have hne : σ + Finsupp.single X n ≠ τ := fun heq => by
        have hX := DFunLike.congr_fun heq X
        simp at hX
        omega
      simp [hne]
  | incrDist X D =>
    rw [coeff_evalProg_incrDist hA]
    dsimp only [finalPMF]
    have hmap : ∀ σ : V →₀ ℕ,
        (D.pmf.map fun n => OpState.term (σ + Finsupp.single X n)) (OpState.term τ) =
        ∑' n : ℕ, if σ + Finsupp.single X n = τ then D.prob n else 0 := fun σ => by
      rw [PMF.map_apply]
      refine tsum_congr fun n => ?_
      rw [DistPGA.pmf_apply]
      by_cases h : σ + Finsupp.single X n = τ
      · simp [h]
      · have hne : (OpState.term τ : OpState V) ≠ OpState.term (σ + Finsupp.single X n) :=
          fun heq => h (OpState.term.inj heq).symm
        simp [h, hne]
    simp_rw [hmap, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun k => ?_
    have hterm : ∀ σ : V →₀ ℕ,
        MvPowerSeries.coeff σ A.behavior *
          (if σ + Finsupp.single X k = τ then D.prob k else 0) =
        if σ + Finsupp.single X k = τ then MvPowerSeries.coeff σ A.behavior * D.prob k else 0 :=
      fun σ => by split_ifs <;> simp
    simp_rw [hterm]
    by_cases hle : k ≤ τ X
    · simp only [hle, ite_true]
      have hsub : (τ - Finsupp.single X k) + Finsupp.single X k = τ := by
        ext Y
        by_cases hY : Y = X
        · subst hY; simp; omega
        · simp [Finsupp.single_eq_of_ne hY]
      have hrew : ∀ σ : V →₀ ℕ,
          (if σ + Finsupp.single X k = τ then MvPowerSeries.coeff σ A.behavior * D.prob k else 0) =
          if σ = τ - Finsupp.single X k then MvPowerSeries.coeff σ A.behavior * D.prob k else 0 :=
        fun σ => by
          by_cases h : σ = τ - Finsupp.single X k
          · subst h; simp [hsub]
          · have hne : σ + Finsupp.single X k ≠ τ := fun heq =>
              h (add_right_cancel (heq.trans hsub.symm))
            simp [h, hne]
      simp_rw [hrew, tsum_ite_eq]
    · simp only [hle, ite_false]
      refine tsum_eq_zero_iff.mpr fun σ => ?_
      have hne : σ + Finsupp.single X k ≠ τ := fun heq => by
        have hX := DFunLike.congr_fun heq X
        simp at hX
        omega
      simp [hne]
  | incrVar X Y =>
    rw [coeff_evalProg_incrVar hA]
    dsimp only [finalPMF]
    refine tsum_congr fun σ => ?_
    rw [PMF.pure_apply]
    by_cases h : σ + Finsupp.single X (σ Y) = τ
    · simp [h]
    · have hne : (OpState.term τ : OpState V) ≠ OpState.term (σ + Finsupp.single X (σ Y)) :=
        fun heq => h (OpState.term.inj heq).symm
      simp [h, hne]
  | incrIID X D Y =>
    exact False.elim hP
  | coinFlip P₁ p hp P₂ ih₁ ih₂ =>
    rcases hP with ⟨hP₁, hP₂⟩
    rw [coeff_evalProg_coinFlip]
    dsimp only [finalPMF]
    have hsplit : ∀ σ : V →₀ ℕ,
        MvPowerSeries.coeff σ A.behavior *
          ((coinPMF p hp).bind fun b => if b then finalPMF P₁ σ else finalPMF P₂ σ) (.term τ) =
        (p : ℝ≥0∞) * (MvPowerSeries.coeff σ A.behavior * finalPMF P₁ σ (.term τ)) +
          ((1 - p : ℝ≥0) : ℝ≥0∞) * (MvPowerSeries.coeff σ A.behavior * finalPMF P₂ σ (.term τ)) :=
      fun σ => by
        rw [PMF.bind_apply, tsum_bool]
        simp only [coinPMF_true, coinPMF_false, ite_true, ite_false, Bool.false_eq_true]
        ring
    simp_rw [hsplit]
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ih₁ hA hP₁ τ, ih₂ hA hP₂ τ]
  | ite φ P₁ P₂ ih₁ ih₂ =>
    rcases hP with ⟨hP₁, hP₂⟩
    rw [coeff_evalProg_ite, ← ih₁ (FinLinAut.prodDFA_isNormalized hA _) hP₁ τ,
      ← ih₂ (FinLinAut.prodDFA_isNormalized hA _) hP₂ τ, ← tsum_add]
    refine tsum_congr fun σ => ?_
    have hc1 : MvPowerSeries.coeff σ (A.prodDFA (guardDFA φ)).behavior =
        if φ.evalBool σ = true then MvPowerSeries.coeff σ A.behavior else 0 := by
      change MvPowerSeries.coeff σ (evalProg (.observe φ) A).behavior = _
      rw [coeff_evalProg_observe hA]
      by_cases hφ : φ.eval σ
      · have hb : φ.evalBool σ = true := (Guard.evalBool_eq_true φ σ).mpr hφ
        simp [hφ, hb]
      · have hb : φ.evalBool σ ≠ true := fun ht => hφ ((Guard.evalBool_eq_true φ σ).mp ht)
        simp [hφ, hb]
    have hc2 : MvPowerSeries.coeff σ (A.prodDFA (guardDFA (.not φ))).behavior =
        if φ.evalBool σ = true then 0 else MvPowerSeries.coeff σ A.behavior := by
      change MvPowerSeries.coeff σ (evalProg (.observe (.not φ)) A).behavior = _
      rw [coeff_evalProg_observe hA]
      by_cases hφ : φ.eval σ
      · have hb : φ.evalBool σ = true := (Guard.evalBool_eq_true φ σ).mpr hφ
        have hnot : ¬ (Guard.not φ).eval σ := by simp [hφ]
        simp [hnot, hb]
      · have hb : φ.evalBool σ ≠ true := fun ht => hφ ((Guard.evalBool_eq_true φ σ).mp ht)
        have hnot : (Guard.not φ).eval σ := by simp [hφ]
        simp [hnot, hb]
    rw [hc1, hc2]
    dsimp only [finalPMF]
    by_cases hb : φ.evalBool σ = true <;> simp [hb]
  | decr X =>
    rw [coeff_evalProg_decr hA]
    dsimp only [finalPMF]
    have hterm : ∀ σ : V →₀ ℕ,
        MvPowerSeries.coeff σ A.behavior *
          (PMF.pure (OpState.term (σ - Finsupp.single X 1))) (OpState.term τ) =
        if σ - Finsupp.single X 1 = τ then MvPowerSeries.coeff σ A.behavior else 0 := fun σ => by
      rw [PMF.pure_apply]
      by_cases h : σ - Finsupp.single X 1 = τ
      · simp [h]
      · have hne : (OpState.term τ : OpState V) ≠ OpState.term (σ - Finsupp.single X 1) :=
          fun heq => h (OpState.term.inj heq).symm
        simp [h, hne]
    simp_rw [hterm]
    have hsub1 : (τ + Finsupp.single X 1) - Finsupp.single X 1 = τ := by
      ext Y
      by_cases hY : Y = X
      · subst hY; simp
      · simp
    by_cases hτ : τ X = 0
    · simp only [hτ, ite_true]
      have hsub0 : τ - Finsupp.single X 1 = τ := by
        ext Y
        by_cases hY : Y = X
        · subst hY; simp [hτ]
        · simp [Finsupp.single_eq_of_ne hY]
      have hne01 : τ ≠ τ + Finsupp.single X 1 := fun h => by
        have hX := DFunLike.congr_fun h X
        simp [hτ] at hX
      have hsplit : ∀ σ : V →₀ ℕ,
          (if σ - Finsupp.single X 1 = τ then MvPowerSeries.coeff σ A.behavior else 0) =
          (if σ = τ then MvPowerSeries.coeff σ A.behavior else 0) +
            (if σ = τ + Finsupp.single X 1 then MvPowerSeries.coeff σ A.behavior else 0) := by
        intro σ
        by_cases h1 : σ = τ
        · subst h1; simp [hsub0, hne01]
        · by_cases h2 : σ = τ + Finsupp.single X 1
          · subst h2; simp [hsub1, h1]
          · have hne : σ - Finsupp.single X 1 ≠ τ := by
              intro hsub
              have hX := DFunLike.congr_fun hsub X
              simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hτ] at hX
              have hσX : σ X = 0 ∨ σ X = 1 := by omega
              rcases hσX with h0 | h1'
              · apply h1; ext Y
                by_cases hY : Y = X
                · subst hY; omega
                · have hY' := DFunLike.congr_fun hsub Y
                  simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hY, tsub_zero] at hY'
                  exact hY'
              · apply h2; ext Y
                by_cases hY : Y = X
                · subst hY; simp [hτ, h1']
                · have hY' := DFunLike.congr_fun hsub Y
                  simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hY, tsub_zero] at hY'
                  simp [Finsupp.single_eq_of_ne hY, hY']
            simp [h1, h2, hne]
      simp_rw [hsplit]
      rw [tsum_add, tsum_ite_eq, tsum_ite_eq]
    · simp only [hτ, ite_false]
      have hrew : ∀ σ : V →₀ ℕ,
          (if σ - Finsupp.single X 1 = τ then MvPowerSeries.coeff σ A.behavior else 0) =
          if σ = τ + Finsupp.single X 1 then MvPowerSeries.coeff σ A.behavior else 0 := by
        intro σ
        by_cases h2 : σ = τ + Finsupp.single X 1
        · subst h2; simp [hsub1]
        · have hne : σ - Finsupp.single X 1 ≠ τ := by
            intro hsub
            apply h2; ext Y
            by_cases hY : Y = X
            · subst Y
              have hX := DFunLike.congr_fun hsub X
              simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hX
              simp; omega
            · have hY' := DFunLike.congr_fun hsub Y
              simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hY, tsub_zero] at hY'
              simp [Finsupp.single_eq_of_ne hY, hY']
          simp [h2, hne]
      simp_rw [hrew, tsum_ite_eq]
  | observe φ =>
    rw [coeff_evalProg_observe hA]
    dsimp only [finalPMF]
    have hrew : ∀ σ : V →₀ ℕ,
        MvPowerSeries.coeff σ A.behavior *
          (PMF.pure (if φ.evalBool σ = true then OpState.term σ else .error)) (OpState.term τ) =
        if σ = τ then
          (if φ.evalBool τ = true then MvPowerSeries.coeff τ A.behavior else 0)
        else 0 := fun σ => by
      by_cases hστ : σ = τ
      · subst hστ
        rw [PMF.pure_apply]
        by_cases hb : φ.evalBool σ = true <;> simp [hb]
      · rw [PMF.pure_apply]
        by_cases hb : φ.evalBool σ = true
        · have hne : (OpState.term τ : OpState V) ≠ OpState.term σ := fun h =>
            hστ (OpState.term.inj h).symm
          simp [hστ, hb, hne]
        · simp [hστ, hb]
    simp_rw [hrew, tsum_ite_eq]
    by_cases hφ : φ.eval τ
    · have hb : φ.evalBool τ = true := (Guard.evalBool_eq_true φ τ).mpr hφ
      simp [hφ, hb]
    · have hb : φ.evalBool τ ≠ true := fun ht => hφ ((Guard.evalBool_eq_true φ τ).mp ht)
      simp [hφ, hb]
  | seq P₁ P₂ ih₁ ih₂ =>
    rcases hP with ⟨hP₁, hP₂⟩
    rw [coeff_evalProg_seq, ← ih₂ (evalProg_isNormalized P₁ hA) hP₂ τ]
    have hstep : ∀ σ : V →₀ ℕ,
        finalPMF (.seq P₁ P₂) σ (.term τ) =
        ∑' μ : V →₀ ℕ, finalPMF P₁ σ (.term μ) * finalPMF P₂ μ (.term τ) := by
      intro σ
      dsimp only [finalPMF]
      rw [PMF.bind_apply]
      let e : (V →₀ ℕ) ≃ ↥{s : OpState V | ∃ μ, s = .term μ} :=
        { toFun := fun μ => ⟨.term μ, ⟨μ, rfl⟩⟩
          invFun := fun s => match s.1 with
            | .term μ => μ
            | _ => 0
          left_inv := fun _ => rfl
          right_inv := fun ⟨s, hs⟩ => Subtype.ext (by rcases hs with ⟨μ, rfl⟩; rfl) }
      rw [← tsum_subtype_eq_of_support_subset (s := {s : OpState V | ∃ μ, s = .term μ})]
      · rw [← Equiv.tsum_eq e]
        rfl
      · intro s hs
        simp only [Function.mem_support, ne_eq] at hs
        cases s with
        | run Q μ =>
          exact absurd (by simp [finalPMF_not_isRun P₁ σ (s := OpState.run Q μ) trivial]) hs
        | term μ => exact ⟨μ, rfl⟩
        | error => exact absurd (by simp) hs
    simp_rw [hstep, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun μ => ?_
    simp_rw [← mul_assoc]
    rw [ENNReal.tsum_mul_right, ih₁ hA hP₁ μ]

/-- Unnormalized operational termination probability equals the corresponding coefficient of
`⟦P⟧(A)` (`main.tex:1166-1167`). -/
theorem opMarkovChain_eventuallyTerm_eq [DecidableEq V] {A : FinLinAut V} (hNorm : A.IsNormalized)
    (hPGA : A.IsPGA) {P : ReDiP V} (hP : P.HasNoIID) (σ : V →₀ ℕ) :
    opMarkovChain A P (eventuallyTerm σ) = MvPowerSeries.coeff σ (evalProg P A).behavior := by
  rw [eventuallyTerm, opMarkovChain_eventually_eq_stepBound hPGA P (.term σ) id]
  exact tsum_coeff_mul_finalPMF_term hNorm hP σ

/-- Operational observation-failure probability equals the mass lost by `evalProg P`
(`main.tex:1168`). -/
theorem opMarkovChain_eventuallyError_eq [DecidableEq V] {A : FinLinAut V} (hNorm : A.IsNormalized)
    (hPGA : A.IsPGA) {P : ReDiP V} (hP : P.HasNoIID) :
    opMarkovChain A P eventuallyError = A.mass - (evalProg P A).mass := by
  rw [eventuallyError, opMarkovChain_eventually_eq_stepBound hPGA P .error id]
  have hsum : (evalProg P A).mass +
      (∑' σ : V →₀ ℕ, MvPowerSeries.coeff σ A.behavior * finalPMF P σ .error) = A.mass := by
    simp only [FinLinAut.mass_eq_tsum]
    have hterm : (∑' τ : V →₀ ℕ, MvPowerSeries.coeff τ (evalProg P A).behavior) =
        ∑' σ : V →₀ ℕ, MvPowerSeries.coeff σ A.behavior *
          (∑' τ : V →₀ ℕ, finalPMF P σ (.term τ)) := by
      simp_rw [← tsum_coeff_mul_finalPMF_term hNorm hP]
      rw [tsum_comm]
      refine tsum_congr fun σ => ?_
      rw [ENNReal.tsum_mul_left]
    rw [hterm, ← tsum_add]
    refine tsum_congr fun σ => ?_
    rw [← mul_add, tsum_finalPMF_term_add_error, mul_one]
  have hfin : (evalProg P A).mass ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((evalProg_mass_le P hNorm).trans hPGA)
  rw [← hsum, ENNReal.add_sub_cancel_left hfin]

/-- Operational probability of not violating any `observe` statement equals `mass(⟦P⟧(A))`. -/
theorem opMarkovChain_compl_eventuallyError_eq [DecidableEq V] {A : FinLinAut V}
    (hNorm : A.IsNormalized) (hPGA : A.IsPGA) {P : ReDiP V} (hP : P.HasNoIID) :
    opMarkovChain A P eventuallyErrorᶜ = (evalProg P A).mass := by
  let Bad : Set (ℕ → OpState V) :=
    {ω | (ω (stepBound P)).isRun} ∪
      (⋃ n : ℕ, {ω | ω n = .error ∧ ω (n + 1) ≠ .error}) ∪
      (⋃ n : ℕ, {ω | ¬ (ω n).isRun ∧ ω n ≠ .error ∧ ω (n + 1) = .error}) ∪
      (⋃ n : ℕ, {ω | ¬ (ω n).isRun ∧ (ω (n + 1)).isRun})
  have hBad : opMarkovChain A P Bad = 0 := opMarkovChain_badAbsorbing_null hPGA P .error id
  have heq : opMarkovChain A P eventuallyErrorᶜ =
      opMarkovChain A P ({ω | ω (stepBound P) = .error}ᶜ) := by
    refine measure_eq_of_symmDiff_subset_null ?_ ?_ hBad
    · intro ω hω
      by_cases hb : ω ∈ Bad
      · exact Or.inr hb
      · exact Or.inl (fun hN => hω ((eventually_iff_at_stepBound_of_not_bad P .error hb).mpr hN))
    · intro ω hω
      by_cases hb : ω ∈ Bad
      · exact Or.inr hb
      · exact Or.inl (fun hev => hω ((eventually_iff_at_stepBound_of_not_bad P .error hb).mp hev))
  have hE : opMarkovChain A P {ω | ω (stepBound P) = .error} =
      opMarkovChain A P eventuallyError := by
    refine measure_eq_of_symmDiff_subset_null ?_ ?_ hBad
    · intro ω hω
      by_cases hb : ω ∈ Bad
      · exact Or.inr hb
      · exact Or.inl ((eventually_iff_at_stepBound_of_not_bad P .error hb).mpr hω)
    · intro ω hω
      by_cases hb : ω ∈ Bad
      · exact Or.inr hb
      · exact Or.inl ((eventually_iff_at_stepBound_of_not_bad P .error hb).mp hω)
  have hmeas : MeasurableSet {ω : ℕ → OpState V | ω (stepBound P) = OpState.error} :=
    show MeasurableSet ((fun ω : ℕ → OpState V => ω (stepBound P)) ⁻¹' {OpState.error}) from
      measurable_pi_apply (stepBound P) (measurableSet_singleton (OpState.error : OpState V))
  have htot : opMarkovChain A P Set.univ = A.mass := by
    have h1 := TauCeti.Probability.markovChainLaw_map_eval_zero (initMeasure A P) opKernel
    have h2 : (opMarkovChain A P).map (fun ω => ω 0) Set.univ = opMarkovChain A P Set.univ := by
      rw [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.univ, Set.preimage_univ]
    unfold opMarkovChain at h2
    rw [h1, initMeasure_univ] at h2
    exact h2.symm
  have hadd : opMarkovChain A P {ω | ω (stepBound P) = .error} +
      opMarkovChain A P ({ω | ω (stepBound P) = .error}ᶜ) = A.mass := by
    rw [measure_add_measure_compl hmeas, htot]
  rw [hE, opMarkovChain_eventuallyError_eq hNorm hPGA hP, ← heq] at hadd
  have hle : (evalProg P A).mass ≤ A.mass := evalProg_mass_le P hNorm
  have hfin : A.mass - (evalProg P A).mass ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self.trans hPGA)
  have hA : A.mass = (A.mass - (evalProg P A).mass) + (evalProg P A).mass :=
    (tsub_add_cancel_of_le hle).symm
  exact (ENNReal.add_right_inj hfin).mp (hadd.trans hA)

/-- Reaching `⟨↓, σ⟩` and avoiding `⟨⚡⟩` has the same operational probability as reaching
`⟨↓, σ⟩`. -/
theorem opMarkovChain_eventuallyTerm_inter_compl_error {A : FinLinAut V} (hPGA : A.IsPGA)
    (P : ReDiP V) (σ : V →₀ ℕ) :
    opMarkovChain A P (eventuallyTerm σ ∩ eventuallyErrorᶜ) =
      opMarkovChain A P (eventuallyTerm σ) := by
  let Bad₁ : Set (ℕ → OpState V) :=
    {ω | (ω (stepBound P)).isRun} ∪
      (⋃ n : ℕ, {ω | ω n = .term σ ∧ ω (n + 1) ≠ .term σ}) ∪
      (⋃ n : ℕ, {ω | ¬ (ω n).isRun ∧ ω n ≠ .term σ ∧ ω (n + 1) = .term σ}) ∪
      (⋃ n : ℕ, {ω | ¬ (ω n).isRun ∧ (ω (n + 1)).isRun})
  let Bad₂ : Set (ℕ → OpState V) :=
    {ω | (ω (stepBound P)).isRun} ∪
      (⋃ n : ℕ, {ω | ω n = .error ∧ ω (n + 1) ≠ .error}) ∪
      (⋃ n : ℕ, {ω | ¬ (ω n).isRun ∧ ω n ≠ .error ∧ ω (n + 1) = .error}) ∪
      (⋃ n : ℕ, {ω | ¬ (ω n).isRun ∧ (ω (n + 1)).isRun})
  have hBad : opMarkovChain A P (Bad₁ ∪ Bad₂) = 0 :=
    measure_union_null (opMarkovChain_badAbsorbing_null hPGA P (.term σ) id)
      (opMarkovChain_badAbsorbing_null hPGA P .error id)
  refine measure_eq_of_symmDiff_subset_null ?_ ?_ hBad
  · intro ω hω; exact Or.inl hω.1
  · intro ω hω
    by_cases hb : ω ∈ Bad₁ ∪ Bad₂
    · exact Or.inr hb
    · rw [Set.mem_union, not_or] at hb
      refine Or.inl ⟨hω, fun herr => ?_⟩
      have h1 := (eventually_iff_at_stepBound_of_not_bad P (.term σ) hb.1).mp hω
      have h2 := (eventually_iff_at_stepBound_of_not_bad P .error hb.2).mp herr
      rw [h1] at h2
      cases h2

/-- **Theorem 2 (`thm:opequiv`, `main.tex:1139-1149`) — Soundness with Respect to Operational
Semantics**: for every normalized PGA `A`, every `iid`-free `ReDiP` program `P` whose posterior
normalization `normalizePGA (evalProg P A)` is defined (`0 < (evalProg P A).mass`), and every
valuation `σ : V →₀ ℕ`,
`‖normalize(⟦P⟧(A))‖(σ) = ℙ_P[◇⟨↓, σ⟩ | ¬◇⟨⚡⟩]`. -/
theorem operational_soundness [DecidableEq V] {A : FinLinAut V} (hNorm : A.IsNormalized)
    (hPGA : A.IsPGA) {P : ReDiP V} (hP : P.HasNoIID) (hpos : 0 < (evalProg P A).mass)
    (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (evalProg P A).normalizePGA.behavior = condTermProb A P σ := by
  rw [FinLinAut.normalizePGA_behavior hpos, MvPowerSeries.coeff_C_mul, condTermProb,
    opMarkovChain_eventuallyTerm_inter_compl_error hPGA P σ,
    opMarkovChain_eventuallyTerm_eq hNorm hPGA hP σ,
    opMarkovChain_compl_eventuallyError_eq hNorm hPGA hP,
    div_eq_mul_inv, mul_comm]

/-- Necessity of `A.IsNormalized` in `operational_soundness`: without normalization, `evalProg`
leaves initial weights untouched, so a 1-state unnormalized PGA with `I₀ = X`, `M = 0`, `F₀ = 1`
satisfies `A.IsPGA`, `P.HasNoIID`, and `0 < (evalProg P A).mass`, yet disagrees at `0`. -/
theorem operational_soundness_requires_isNormalized :
    ∃ (A : FinLinAut Unit) (P : ReDiP Unit),
      A.IsPGA ∧ P.HasNoIID ∧ 0 < (evalProg P A).mass ∧
      MvPowerSeries.coeff 0 (evalProg P A).normalizePGA.behavior ≠ condTermProb A P 0 := by
  let A : FinLinAut Unit :=
    ⟨1, Nat.one_pos, fun _ _ => LinEntry.zero, fun _ => LinEntry.ofVar 1 (),
      fun _ => LinEntry.eps 1⟩
  let P : ReDiP Unit := .assignZero ()
  have hbeh : A.behavior = MvPowerSeries.X () := by
    rw [FinLinAut.behavior_eq_toWeightedAutomaton, WeightedAutomaton.behavior_eq_sum,
      Fin.sum_univ_one, Fin.sum_univ_one]
    have hM : A.toWeightedAutomaton.trans = 0 := by
      ext q r; rw [FinLinAut.toWeightedAutomaton_trans]; simp [A]
    have hstar : matStar A.toWeightedAutomaton.trans 0 0 = 1 := by
      rw [matStar_eq_one_add_mul, hM]; simp
    simp [hstar, A]
  have heval : evalProg P A = A := rfl
  have hmass : A.mass = 1 := by
    simpa [FinLinAut.mass_eq_seriesMass, hbeh, diracPGA_behavior] using diracPGA_mass 1 ()
  have hPGA : A.IsPGA := by rw [FinLinAut.isPGA_iff, hmass]
  have hpos : 0 < (evalProg P A).mass := by rw [heval, hmass]; exact zero_lt_one
  have hterm : opMarkovChain A P (eventuallyTerm 0) = 1 := by
    rw [eventuallyTerm, opMarkovChain_eventually_eq_stepBound hPGA P (.term 0) id, hbeh,
      tsum_eq_single (Finsupp.single () 1)]
    · simp [P, finalPMF]
    · intro σ hσ; simp [MvPowerSeries.coeff_X, hσ]
  have herr : opMarkovChain A P eventuallyError = 0 := by
    rw [eventuallyError, opMarkovChain_eventually_eq_stepBound hPGA P .error id]; simp [P, finalPMF]
  have hcompl : opMarkovChain A P eventuallyErrorᶜ = 1 := by
    have hmeas : MeasurableSet (eventuallyError (V := Unit)) := by
      rw [show (eventuallyError (V := Unit)) =
        ⋃ k : ℕ, (fun ω : ℕ → OpState Unit => ω k) ⁻¹' {OpState.error} by
          ext ω; simp [eventuallyError]]
      exact MeasurableSet.iUnion fun k =>
        measurable_pi_apply k (measurableSet_singleton (OpState.error : OpState Unit))
    have htot : opMarkovChain A P Set.univ = 1 := by
      have h1 := congrArg (· Set.univ)
        (TauCeti.Probability.markovChainLaw_map_eval_zero (initMeasure A P) opKernel)
      rw [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.univ, Set.preimage_univ] at h1
      exact h1.trans (initMeasure_univ A P ▸ hmass)
    simpa [herr, htot] using measure_add_measure_compl hmeas (μ := opMarkovChain A P)
  refine ⟨A, P, hPGA, trivial, hpos, ?_⟩
  rw [FinLinAut.normalizePGA_behavior hpos, MvPowerSeries.coeff_C_mul, heval, hbeh, hmass,
    condTermProb, opMarkovChain_eventuallyTerm_inter_compl_error hPGA P 0, hterm, hcompl]
  simp

end OpSemCore

/-! ### Example 4 (`ex:mc-semantics`, `main.tex:1151-1175`) & Non-Vacuity Witnesses -/

section OperationalExample

private theorem half_nnreal_le_one : (2⁻¹ : ℝ≥0) ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

private theorem one_sub_half_nnreal' : ((1 : ℝ≥0) - 2⁻¹ : ℝ≥0) = (2⁻¹ : ℝ≥0) := by
  ext
  rw [NNReal.coe_sub half_nnreal_le_one]
  push_cast; norm_num

private theorem coe_half_ennreal' : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) := by
  rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]

/-- Initial PGA `𝒜` of Example 4 (`main.tex:1162`) with behavior `½ + ½ Y²` over `X = 0, Y = 1`. -/
noncomputable def ex4Prior : FinLinAut (Fin 2) :=
  FinLinAut.weightedUnion (diracPGA 0 (0 : Fin 2)) (diracPGA 2 (1 : Fin 2)) (2⁻¹ : ℝ≥0) (2⁻¹ : ℝ≥0)

theorem ex4Prior_isNormalized : ex4Prior.IsNormalized :=
  FinLinAut.weightedUnion_isNormalized (diracPGA_isNormalized 0 0) (diracPGA_isNormalized 2 1) _ _

theorem ex4Prior_mass : ex4Prior.mass = 1 := by
  unfold ex4Prior
  rw [FinLinAut.weightedUnion_mass, diracPGA_mass, diracPGA_mass, mul_one, ← ENNReal.coe_add]
  have h : (2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) = 1 := by ext; push_cast; norm_num
  rw [h, ENNReal.coe_one]

theorem ex4Prior_isPGA : ex4Prior.IsPGA := by
  rw [FinLinAut.isPGA_iff, ex4Prior_mass]

theorem ex4Prior_coeff (σ : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff σ ex4Prior.behavior =
      if σ = 0 then (2⁻¹ : ℝ≥0∞)
      else if σ = Finsupp.single 1 2 then (2⁻¹ : ℝ≥0∞)
      else 0 := by
  unfold ex4Prior
  rw [FinLinAut.weightedUnion_behavior, map_add, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_C_mul, diracPGA_behavior, diracPGA_behavior, pow_zero,
    MvPowerSeries.coeff_one, MvPowerSeries.coeff_X_pow, coe_half_ennreal']
  by_cases h0 : σ = 0
  · subst h0
    have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 2 := fun h => by
      have := DFunLike.congr_fun h 1; simp at this
    simp [hne]
  · by_cases h2 : σ = Finsupp.single (1 : Fin 2) 2
    · subst h2; simp [h0]
    · simp [h0, h2]

/-- Program `P = ({X += Y}[1/2]{skip}) ; observe (X = 0)` of Example 4 (`main.tex:1154-1161`). -/
noncomputable def ex4Prog : ReDiP (Fin 2) :=
  .seq (.coinFlip (.incrVar 0 1) (2⁻¹ : ℝ≥0) half_nnreal_le_one (ReDiP.skip 0))
    (.observe (Guard.eq 0 0))

theorem ex4Prog_hasNoIID : ex4Prog.HasNoIID := ⟨⟨trivial, trivial⟩, trivial⟩

/-- Exact unnormalized posterior coefficients of Example 4. -/
theorem ex4Prog_coeff (σ : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff σ (evalProg ex4Prog ex4Prior).behavior =
      if σ = 0 then (2⁻¹ : ℝ≥0∞)
      else if σ = Finsupp.single 1 2 then (4⁻¹ : ℝ≥0∞)
      else 0 := by
  have hincr : ∀ τ : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff τ (evalProg (.incrVar (0 : Fin 2) 1) ex4Prior).behavior =
        if τ = 0 then (2⁻¹ : ℝ≥0∞)
        else if τ = Finsupp.single 0 2 + Finsupp.single 1 2 then (2⁻¹ : ℝ≥0∞)
        else 0 := by
    intro τ
    rw [coeff_evalProg_incrVar ex4Prior_isNormalized]
    simp_rw [ex4Prior_coeff]
    have hne02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 2 := fun h => by
      have := DFunLike.congr_fun h 1; simp at this
    have hsplit : ∀ μ : Fin 2 →₀ ℕ,
        (if μ + Finsupp.single (0 : Fin 2) (μ 1) = τ then
          if μ = 0 then (2⁻¹ : ℝ≥0∞) else if μ = Finsupp.single 1 2 then 2⁻¹ else 0
        else 0) =
        (if μ = 0 then (if (0 : Fin 2 →₀ ℕ) = τ then (2⁻¹ : ℝ≥0∞) else 0) else 0) +
          (if μ = Finsupp.single 1 2 then
            (if Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 2 = τ then (2⁻¹ : ℝ≥0∞) else 0)
          else 0) := fun μ => by
      by_cases h0 : μ = 0
      · subst h0; simp [hne02]
      · by_cases h2 : μ = Finsupp.single (1 : Fin 2) 2
        · subst h2
          have hadd : Finsupp.single (1 : Fin 2) 2 + Finsupp.single 0 2 =
              Finsupp.single 0 2 + Finsupp.single 1 2 := add_comm _ _
          simp [h0, hadd]
        · simp [h0, h2]
    simp_rw [hsplit]
    rw [tsum_add, tsum_ite_eq, tsum_ite_eq]
    by_cases hτ0 : τ = 0
    · subst hτ0
      have hne : Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 2 ≠ 0 := fun h => by
        have := DFunLike.congr_fun h 0; simp at this
      simp [hne]
    · by_cases hτ22 : τ = Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 2
      · subst hτ22; simp [Ne.symm hτ0]
      · simp [hτ0, hτ22, Ne.symm hτ0, Ne.symm hτ22]
  dsimp only [ex4Prog]
  rw [coeff_evalProg_seq,
    coeff_evalProg_observe (evalProg_isNormalized _ ex4Prior_isNormalized),
    Guard.eval_eq, coeff_evalProg_coinFlip, hincr, coeff_evalProg_skip ex4Prior_isNormalized,
    ex4Prior_coeff, one_sub_half_nnreal', coe_half_ennreal']
  have hq4 : (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) = (4⁻¹ : ℝ≥0∞) := by
    rw [← coe_half_ennreal', ← ENNReal.coe_mul,
      show (4⁻¹ : ℝ≥0∞) = (((4 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) by
        rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]]
    congr 1; ext; push_cast; norm_num
  have hhalf : (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) + (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) := by
    rw [hq4, show (4⁻¹ : ℝ≥0∞) = (((4 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) by
        rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat],
      ← ENNReal.coe_add, ← coe_half_ennreal']
    congr 1; ext; push_cast; norm_num
  by_cases h0 : σ = 0
  · subst h0; simp [hhalf]
  · by_cases h2 : σ = Finsupp.single (1 : Fin 2) 2
    · subst h2
      have hne22 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 2 + Finsupp.single 1 2 :=
        fun h => by have := DFunLike.congr_fun h 0; simp at this
      simp [h0, hne22, hq4]
    · by_cases h22 : σ = Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 2
      · subst h22; simp [h0, h2]
      · simp [h0, h2, h22]

/-- Total posterior mass of Example 4 is `3 / 4`. -/
theorem ex4Prog_mass : (evalProg ex4Prog ex4Prior).mass = (3 : ℝ≥0∞) / 4 := by
  rw [FinLinAut.mass_eq_tsum]
  simp_rw [ex4Prog_coeff]
  have hne02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 2 := fun h => by
    have := DFunLike.congr_fun h 1; simp at this
  have hsplit : ∀ σ : Fin 2 →₀ ℕ,
      (if σ = 0 then (2⁻¹ : ℝ≥0∞) else if σ = Finsupp.single 1 2 then 4⁻¹ else 0) =
      (if σ = 0 then (2⁻¹ : ℝ≥0∞) else 0) +
        (if σ = Finsupp.single 1 2 then (4⁻¹ : ℝ≥0∞) else 0) := fun σ => by
    by_cases h0 : σ = 0
    · subst h0; simp [hne02]
    · by_cases h2 : σ = Finsupp.single (1 : Fin 2) 2
      · subst h2; simp [h0]
      · simp [h0, h2]
  simp_rw [hsplit]
  rw [tsum_add, tsum_ite_eq, tsum_ite_eq, ← coe_half_ennreal',
    show (4⁻¹ : ℝ≥0∞) = (((4 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) by
      rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat],
    show (3 : ℝ≥0∞) / 4 = (((3 : ℝ≥0) / 4 : ℝ≥0) : ℝ≥0∞) by
      rw [ENNReal.coe_div (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat],
    ← ENNReal.coe_add]
  congr 1; ext; push_cast; norm_num

/-- **Example 4 (`ex:mc-semantics`, `main.tex:1166-1170`)**: simultaneous verification of all five
operational-vs-denotational identities and joint non-vacuity of Theorem 2 (`operational_soundness`).
-/
theorem ex4_identities :
    opMarkovChain ex4Prior ex4Prog (eventuallyTerm 0) = (2⁻¹ : ℝ≥0∞) ∧
    opMarkovChain ex4Prior ex4Prog (eventuallyTerm (Finsupp.single 1 2)) = (4⁻¹ : ℝ≥0∞) ∧
    opMarkovChain ex4Prior ex4Prog eventuallyError = (4⁻¹ : ℝ≥0∞) ∧
    condTermProb ex4Prior ex4Prog 0 = (2 : ℝ≥0∞) / 3 ∧
    condTermProb ex4Prior ex4Prog (Finsupp.single 1 2) = (1 : ℝ≥0∞) / 3 := by
  have hpos : 0 < (evalProg ex4Prog ex4Prior).mass := by
    rw [ex4Prog_mass]; exact ENNReal.div_pos (by simp) (by simp)
  have h34 : (3 : ℝ≥0∞) / 4 = (((3 : ℝ≥0) / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat]
  have h4inv : (4⁻¹ : ℝ≥0∞) = (((4 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  have hne : Finsupp.single (1 : Fin 2) 2 ≠ 0 := Finsupp.single_ne_zero.mpr (by norm_num)
  have h1 : opMarkovChain ex4Prior ex4Prog (eventuallyTerm 0) = (2⁻¹ : ℝ≥0∞) := by
    rw [opMarkovChain_eventuallyTerm_eq ex4Prior_isNormalized ex4Prior_isPGA ex4Prog_hasNoIID,
      ex4Prog_coeff]; simp
  have h2 : opMarkovChain ex4Prior ex4Prog (eventuallyTerm (Finsupp.single 1 2)) =
      (4⁻¹ : ℝ≥0∞) := by
    rw [opMarkovChain_eventuallyTerm_eq ex4Prior_isNormalized ex4Prior_isPGA ex4Prog_hasNoIID,
      ex4Prog_coeff]; simp [hne]
  have h3 : opMarkovChain ex4Prior ex4Prog eventuallyError = (4⁻¹ : ℝ≥0∞) := by
    rw [opMarkovChain_eventuallyError_eq ex4Prior_isNormalized ex4Prior_isPGA ex4Prog_hasNoIID,
      ex4Prior_mass, ex4Prog_mass, ← ENNReal.coe_one, h34, h4inv, ← ENNReal.coe_sub]
    congr 1; ext
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]; push_cast; norm_num
  have h4 : condTermProb ex4Prior ex4Prog 0 = (2 : ℝ≥0∞) / 3 := by
    rw [← operational_soundness ex4Prior_isNormalized ex4Prior_isPGA ex4Prog_hasNoIID hpos 0,
      FinLinAut.normalizePGA_behavior hpos, MvPowerSeries.coeff_C_mul, ex4Prog_mass, ex4Prog_coeff]
    simp only [ite_true]
    rw [h34, ← coe_half_ennreal', show (2 : ℝ≥0∞) / 3 = (((2 : ℝ≥0) / 3 : ℝ≥0) : ℝ≥0∞) by
        rw [ENNReal.coe_div (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat],
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_mul]
    congr 1; ext; push_cast; norm_num
  have h5 : condTermProb ex4Prior ex4Prog (Finsupp.single 1 2) = (1 : ℝ≥0∞) / 3 := by
    rw [← operational_soundness ex4Prior_isNormalized ex4Prior_isPGA ex4Prog_hasNoIID hpos,
      FinLinAut.normalizePGA_behavior hpos, MvPowerSeries.coeff_C_mul, ex4Prog_mass, ex4Prog_coeff]
    simp only [hne, ite_false, ite_true]
    rw [h34, h4inv, show (1 : ℝ≥0∞) / 3 = (((1 : ℝ≥0) / 3 : ℝ≥0) : ℝ≥0∞) by
        rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat],
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_mul]
    congr 1; ext; push_cast; norm_num
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Concrete non-degenerate joint non-vacuity witness for Lemma 1 (`computeMassRat_correct`):
a 1-state rational `Geom(1/2)` automaton has executable rational mass `some 1` matching its
infinite-series total mass. -/
theorem geomHalfRat_mass_witness :
    let R : RatLinAut := ⟨1, [[⟨1 / 2, some 0⟩]], [⟨1, none⟩], [⟨1 / 2, none⟩]⟩
    ∃ hvalid : R.Valid,
      computeMassRat R = some 1 ∧
      optionRatToENNReal (computeMassRat R) = (R.toFinLinAut hvalid.numStates_pos).mass := by
  let R : RatLinAut := ⟨1, [[⟨1 / 2, some 0⟩]], [⟨1, none⟩], [⟨1 / 2, none⟩]⟩
  have hvalid : R.Valid :=
    { numStates_pos := Nat.one_pos
      trans_nonneg := fun q r => by fin_cases q; fin_cases r; change (0 : ℚ) ≤ 1 / 2; norm_num
      init_nonneg := fun q => by fin_cases q; change (0 : ℚ) ≤ 1; norm_num
      final_nonneg := fun q => by fin_cases q; change (0 : ℚ) ≤ 1 / 2; norm_num }
  have hmass : (R.toFinLinAut hvalid.numStates_pos).mass = 1 := by
    let A := R.toFinLinAut hvalid.numStates_pos
    let z : Fin A.numStates := ⟨0, hvalid.numStates_pos⟩
    have hsum1 (f : Fin A.numStates → ℝ≥0∞) : (∑ q : Fin A.numStates, f q) = f z :=
      Fin.sum_univ_one f
    have hI : A.stripVars.init z = (1 : ℝ≥0∞) := by
      rw [RatLinAut.toFinLinAut_stripVars_init]
      change (Real.toNNReal ((1 : ℚ) : ℝ) : ℝ≥0∞) = 1; simp
    have hF : A.stripVars.final z = (2⁻¹ : ℝ≥0∞) := by
      rw [RatLinAut.toFinLinAut_stripVars_final]
      change (Real.toNNReal ((1 / 2 : ℚ) : ℝ) : ℝ≥0∞) = 2⁻¹
      rw [← coe_half_ennreal']; congr 1; ext; push_cast; norm_num
    have hM : A.stripVars.trans z z = (2⁻¹ : ℝ≥0∞) := by
      rw [RatLinAut.toFinLinAut_stripVars_trans]
      exact (RatLinAut.toFinLinAut_stripVars_final R hvalid.numStates_pos z).symm.trans hF
    have hpow : ∀ n : ℕ, (A.stripVars.trans ^ n) z z = (2⁻¹ : ℝ≥0∞) ^ n := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Matrix.mul_apply, hsum1, ih, hM, pow_succ]
    change A.mass = 1
    rw [FinLinAut.mass_behavior_eq_stripVars, WeightedAutomaton.behavior_eq_sum, hsum1]
    simp_rw [hsum1]; rw [hI, hF, one_mul, matStar_apply, natInfSum_ennreal]
    simp_rw [hpow]; rw [ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      rw [← ENNReal.coe_one, ← coe_half_ennreal', ← ENNReal.coe_sub]
      congr 1; exact one_sub_half_nnreal'
    rw [hsub, inv_inv, ENNReal.mul_inv_cancel (by simp) (by simp)]
  have hcorr := computeMassRat_correct R hvalid
  have hopt : optionRatToENNReal (computeMassRat R) = 1 := hcorr.trans hmass
  refine ⟨hvalid, ?_, hcorr⟩
  cases hq : computeMassRat R with
  | none => simp [hq] at hopt
  | some q =>
    rw [hq, optionRatToENNReal_some] at hopt
    have hpos : (0 : ℝ) < (q : ℝ) := by
      by_contra hle; rw [ENNReal.ofReal_of_nonpos (not_lt.mp hle)] at hopt; simp at hopt
    have ht := congrArg ENNReal.toReal hopt
    rw [ENNReal.toReal_ofReal hpos.le, ENNReal.toReal_one] at ht
    congr 1; exact_mod_cast ht

end OperationalExample

end Papers.arxiv_2509_15074
