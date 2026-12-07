module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, "Modeling Maximum drawdown Records
with Piecewise Deterministic Markov Processe in Capital Markets", arXiv:2503.23221 (v1),
https://arxiv.org/abs/2503.23221. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2503_23221.PDMPGenerator
public import Papers.arxiv_2503_23221.Preliminaries
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Canonical PDMP Probability Space and Sample-Path Laws (`arXiv:2503.23221`, §2.2)

Formalizes the canonical probability space `(ℕ → PDMPStepState K, pdmpPathLaw)` for the
piecewise deterministic Markov record process `(R_t, \nu_t)_{t \in \mathbb{R}_+}` from Section 2.2
(and Figure 1) of Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, *Modeling Maximum
drawdown Records with Piecewise Deterministic Markov Processe in Capital Markets*
(`arXiv:2503.23221v1`).

## Main declarations

- **Canonical Markov step kernel and path law**: `PDMPStepState`, `regimeStepMeasure`,
  `pdmpInnovationMeasure`, `pdmpNextState`, `pdmpStepKernel`, `isMarkovKernel_pdmpStepKernel`,
  `pdmpPathLaw`, `isProbabilityMeasure_pdmpPathLaw`.
- **Coordinate processes and continuous-time PDMP paths**: `pdmpJumpTime`, `pdmpRegimeSeq`,
  `pdmpRecordSeq`, `pdmpJumpFrac`, `pdmpRecordProcess`, `pdmpRegimeProcess`.
- **Almost-sure sample-path & Figure 1 properties**: `pdmpPathLaw_step_relations_ae`,
  `pdmpPathLaw_jumpTime_ae`, `pdmpPathLaw_ae_path_properties`, `pdmpRecordProcess_eq_of_mem_Ico_ae`,
  `pdmpRegimeProcess_eq_of_mem_Ico_ae`, `pdmpRecordProcess_jump_diff_ae`.

## Source correspondence

- Section 2.2 (`Definition of record process`) and Figure 1: inductive sample-path
  construction `(R_{T_n}, J_n, T_n, \rho_n)_{n \in \mathbb{N}}` with exponential waiting times
  `S_n \sim \mathrm{Exponential}(\lambda_{J_n})`, Markov transitions `q_{ij}`, and jump fractions
  `\rho_{n+1} \sim G_{J_{n+1}}`, yielding piecewise-constant paths `R_t = R_{T_n}` and
  `\nu_t = J_n` on `[T_n, T_{n+1})` and jumps `\Delta_n = R_{T_n} - R_{T_{n-1}}`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2503_23221

/-! ### 1. Canonical Markov Chain Construction for `(R_{T_n}, J_n, T_n, ρ_n)` -/

section CanonicalMarkovChain

/-- One jump-epoch state `(r, \nu, t, \rho)` of the PDMP skeleton chain, recording current
record `r`, regime `\nu`, jump time `t`, and relative jump fraction `\rho`. -/
abbrev PDMPStepState (K : Type*) := ℝ × K × ℝ × ℝ

/-- Current record coordinate `r` of a `PDMPStepState`. -/
@[expose] def pdmpStepRecord {K : Type*} (x : PDMPStepState K) : ℝ := x.1

/-- Current regime coordinate `\nu` of a `PDMPStepState`. -/
@[expose] def pdmpStepRegime {K : Type*} (x : PDMPStepState K) : K := x.2.1

/-- Current jump-occurrence time coordinate `t` of a `PDMPStepState`. -/
@[expose] def pdmpStepTime {K : Type*} (x : PDMPStepState K) : ℝ := x.2.2.1

/-- Current relative jump-fraction coordinate `\rho` of a `PDMPStepState`. -/
@[expose] def pdmpStepFrac {K : Type*} (x : PDMPStepState K) : ℝ := x.2.2.2

@[simp]
theorem pdmpStepRecord_mk {K : Type*} (r : ℝ) (ν : K) (t ρ : ℝ) :
    pdmpStepRecord (r, ν, t, ρ) = r := rfl

@[simp]
theorem pdmpStepRegime_mk {K : Type*} (r : ℝ) (ν : K) (t ρ : ℝ) :
    pdmpStepRegime (r, ν, t, ρ) = ν := rfl

@[simp]
theorem pdmpStepTime_mk {K : Type*} (r : ℝ) (ν : K) (t ρ : ℝ) :
    pdmpStepTime (r, ν, t, ρ) = t := rfl

@[simp]
theorem pdmpStepFrac_mk {K : Type*} (r : ℝ) (ν : K) (t ρ : ℝ) :
    pdmpStepFrac (r, ν, t, ρ) = ρ := rfl

/-- Discrete probability distribution on `K` given by row `i` of transition matrix `Q`. -/
@[expose] noncomputable def regimeStepMeasure {K : Type*} [MeasurableSpace K]
    (Q : Matrix K K ℝ) (i : K) : Measure K :=
  Measure.sum (fun j : K ↦ ENNReal.ofReal (Q i j) • Measure.dirac j)

/-- Definitional unfolding of `regimeStepMeasure`. -/
theorem regimeStepMeasure_def {K : Type*} [MeasurableSpace K]
    (Q : Matrix K K ℝ) (i : K) :
    regimeStepMeasure Q i =
      Measure.sum (fun j : K ↦ ENNReal.ofReal (Q i j) • Measure.dirac j) := rfl

/-- Row-stochasticity of `Q` implies `regimeStepMeasure Q i` is a probability measure. -/
theorem isProbabilityMeasure_regimeStepMeasure {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K) (i : K) :
    IsProbabilityMeasure (regimeStepMeasure Q i) := by
  refine ⟨?_⟩
  rw [regimeStepMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ Matrix.nonneg_of_mem_rowStochastic hQ)]
  rw [Matrix.sum_row_of_mem_rowStochastic hQ i, ENNReal.ofReal_one]

/-- Integration against `regimeStepMeasure Q i` equals the `Q i`-weighted sum over `j : K`. -/
theorem integral_regimeStepMeasure {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K) (i : K) (f : K → ℝ) :
    ∫ j, f j ∂(regimeStepMeasure Q i) = ∑ j : K, Q i j * f j := by
  have : IsProbabilityMeasure (regimeStepMeasure Q i) :=
    isProbabilityMeasure_regimeStepMeasure hQ i
  have hf_int :
      Integrable f (Measure.sum fun j : K ↦ ENNReal.ofReal (Q i j) • Measure.dirac j) := by
    rw [← regimeStepMeasure_def]
    exact Integrable.of_finite
  rw [regimeStepMeasure_def, integral_sum_measure hf_int, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (Matrix.nonneg_of_mem_rowStochastic hQ)]

/-- Joint one-step innovation law on `(s, j, ρ) : ℝ × K × ℝ` out of regime `ν`: exponential
waiting time `s ~ expMeasure (lam ν)`, next regime `j ~ regimeStepMeasure Q ν`, and relative jump
fraction `ρ ~ G j`. -/
@[expose] noncomputable def pdmpInnovationMeasure {K : Type*} [Fintype K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (lam : K → ℝ) (Q : Matrix K K ℝ) (G : K → Measure ℝ)
    (ν : K) : Measure (ℝ × K × ℝ) :=
  (expMeasure (lam ν)).prod ((regimeStepMeasure Q ν) ⊗ₘ Kernel.ofFunOfCountable G)

/-- Definitional unfolding of `pdmpInnovationMeasure`. -/
theorem pdmpInnovationMeasure_def {K : Type*} [Fintype K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (lam : K → ℝ) (Q : Matrix K K ℝ) (G : K → Measure ℝ)
    (ν : K) :
    pdmpInnovationMeasure lam Q G ν =
      (expMeasure (lam ν)).prod ((regimeStepMeasure Q ν) ⊗ₘ Kernel.ofFunOfCountable G) := rfl

/-- When all rates `lam i > 0`, `Q` is row-stochastic, and each `G i` is a probability measure,
`pdmpInnovationMeasure lam Q G ν` is a probability measure. -/
theorem isProbabilityMeasure_pdmpInnovationMeasure {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    {lam : K → ℝ} (hlam : ∀ i, 0 < lam i)
    {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    {G : K → Measure ℝ} (hG : ∀ i, IsProbabilityMeasure (G i)) (ν : K) :
    IsProbabilityMeasure (pdmpInnovationMeasure lam Q G ν) := by
  have : IsProbabilityMeasure (expMeasure (lam ν)) := isProbabilityMeasure_expMeasure (hlam ν)
  have : IsProbabilityMeasure (regimeStepMeasure Q ν) :=
    isProbabilityMeasure_regimeStepMeasure hQ ν
  have : IsMarkovKernel (Kernel.ofFunOfCountable G) := ⟨hG⟩
  rw [pdmpInnovationMeasure_def]
  infer_instance

/-- Disintegration of bounded measurable integrals against `pdmpInnovationMeasure lam Q G ν`. -/
theorem integral_pdmpInnovationMeasure {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    {lam : K → ℝ} (hlam : ∀ i, 0 < lam i)
    {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    {G : K → Measure ℝ} (hG : ∀ i, IsProbabilityMeasure (G i))
    (ν : K) {F : ℝ × K × ℝ → ℝ} (hF_meas : Measurable F)
    (hF_bdd : ∃ C, ∀ w, |F w| ≤ C) :
    ∫ w, F w ∂(pdmpInnovationMeasure lam Q G ν) =
      ∫ s, (∑ j : K, Q ν j * ∫ ρ, F (s, j, ρ) ∂(G j)) ∂(expMeasure (lam ν)) := by
  obtain ⟨C, hC⟩ := hF_bdd
  have : IsProbabilityMeasure (expMeasure (lam ν)) := isProbabilityMeasure_expMeasure (hlam ν)
  have : IsProbabilityMeasure (regimeStepMeasure Q ν) :=
    isProbabilityMeasure_regimeStepMeasure hQ ν
  have : IsMarkovKernel (Kernel.ofFunOfCountable G) := ⟨hG⟩
  have : IsProbabilityMeasure (regimeStepMeasure Q ν ⊗ₘ Kernel.ofFunOfCountable G) :=
    inferInstance
  have : IsProbabilityMeasure (pdmpInnovationMeasure lam Q G ν) :=
    isProbabilityMeasure_pdmpInnovationMeasure hlam hQ hG ν
  rw [pdmpInnovationMeasure_def]
  have hF_int : Integrable F
      ((expMeasure (lam ν)).prod ((regimeStepMeasure Q ν) ⊗ₘ Kernel.ofFunOfCountable G)) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable C (ae_of_all _ hC)
  rw [integral_prod F hF_int]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only
  have hG_int : Integrable (fun p : K × ℝ ↦ F (s, p.1, p.2))
      ((regimeStepMeasure Q ν) ⊗ₘ Kernel.ofFunOfCountable G) :=
    Integrable.of_bound (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      C (ae_of_all _ fun p ↦ hC (s, p.1, p.2))
  rw [Measure.integral_compProd hG_int]
  exact integral_regimeStepMeasure hQ ν (fun j ↦ ∫ ρ, F (s, j, ρ) ∂(G j))

/-- Deterministic one-step state update sending current state `(r, \nu, t, _)` and innovation
`(s, j, \rho)` to `(r + \rho(1 - r), j, t + s, \rho)`. -/
@[expose] def pdmpNextState {K : Type*} (x : PDMPStepState K) (w : ℝ × K × ℝ) : PDMPStepState K :=
  (recordUpdate x.1 w.2.2, w.2.1, x.2.2.1 + w.1, w.2.2)

@[simp]
theorem pdmpNextState_apply {K : Type*} (x : PDMPStepState K) (s : ℝ) (j : K) (ρ : ℝ) :
    pdmpNextState x (s, j, ρ) = (recordUpdate x.1 ρ, j, x.2.2.1 + s, ρ) := rfl

lemma measurable_pdmpNextState {K : Type*} [MeasurableSpace K] :
    Measurable (fun p : PDMPStepState K × (ℝ × K × ℝ) ↦ pdmpNextState p.1 p.2) := by
  simp only [pdmpNextState, recordUpdate_def]
  fun_prop

/-- Canonical one-step Markov transition kernel on `PDMPStepState K = ℝ × K × ℝ × ℝ`. -/
@[expose] noncomputable def pdmpStepKernel {K : Type*} [Fintype K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (lam : K → ℝ) (Q : Matrix K K ℝ) (G : K → Measure ℝ) :
    Kernel (PDMPStepState K) (PDMPStepState K) :=
  let innovK : Kernel (PDMPStepState K) (ℝ × K × ℝ) :=
    (Kernel.ofFunOfCountable (pdmpInnovationMeasure lam Q G)).comap
      (fun x : PDMPStepState K ↦ x.2.1) measurable_snd.fst
  (Kernel.id ×ₖ innovK).map (fun p ↦ pdmpNextState p.1 p.2)

/-- Definitional unfolding of `pdmpStepKernel`. -/
theorem pdmpStepKernel_def {K : Type*} [Fintype K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (lam : K → ℝ) (Q : Matrix K K ℝ) (G : K → Measure ℝ) :
    pdmpStepKernel lam Q G =
      ((Kernel.id ×ₖ ((Kernel.ofFunOfCountable (pdmpInnovationMeasure lam Q G)).comap
        (fun x : PDMPStepState K ↦ x.2.1) measurable_snd.fst)).map
        (fun p ↦ pdmpNextState p.1 p.2)) := rfl

/-- `pdmpStepKernel lam Q G` is a Markov kernel whenever `lam > 0`, `Q` is row-stochastic, and
each `G i` is a probability measure. -/
theorem isMarkovKernel_pdmpStepKernel {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    {lam : K → ℝ} (hlam : ∀ i, 0 < lam i)
    {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    {G : K → Measure ℝ} (hG : ∀ i, IsProbabilityMeasure (G i)) :
    IsMarkovKernel (pdmpStepKernel lam Q G) := by
  have : IsMarkovKernel (Kernel.ofFunOfCountable (pdmpInnovationMeasure lam Q G)) :=
    ⟨isProbabilityMeasure_pdmpInnovationMeasure hlam hQ hG⟩
  rw [pdmpStepKernel_def]
  exact Kernel.IsMarkovKernel.map _ measurable_pdmpNextState

/-- Evaluating `pdmpStepKernel lam Q G x` as the pushforward of
`pdmpInnovationMeasure lam Q G x.2.1` along `pdmpNextState x`. -/
theorem pdmpStepKernel_apply {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    {lam : K → ℝ} (hlam : ∀ i, 0 < lam i)
    {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    {G : K → Measure ℝ} (hG : ∀ i, IsProbabilityMeasure (G i))
    (x : PDMPStepState K) :
    pdmpStepKernel lam Q G x =
      (pdmpInnovationMeasure lam Q G x.2.1).map (pdmpNextState x) := by
  have : IsMarkovKernel (Kernel.ofFunOfCountable (pdmpInnovationMeasure lam Q G)) :=
    ⟨isProbabilityMeasure_pdmpInnovationMeasure hlam hQ hG⟩
  rw [pdmpStepKernel_def, Kernel.map_apply _ measurable_pdmpNextState, Kernel.prod_apply,
    Kernel.id_apply, Kernel.comap_apply, Measure.dirac_prod,
    Measure.map_map measurable_pdmpNextState measurable_prodMk_left]
  rfl

/-- Integration against the one-step transition kernel `pdmpStepKernel lam Q G x`. -/
theorem integral_pdmpStepKernel {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    {lam : K → ℝ} (hlam : ∀ i, 0 < lam i)
    {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    {G : K → Measure ℝ} (hG : ∀ i, IsProbabilityMeasure (G i))
    (x : PDMPStepState K) {f : PDMPStepState K → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ C, ∀ y, |f y| ≤ C) :
    ∫ y, f y ∂(pdmpStepKernel lam Q G x) =
      ∫ s, (∑ j : K, Q x.2.1 j *
        ∫ ρ, f (recordUpdate x.1 ρ, j, x.2.2.1 + s, ρ) ∂(G j)) ∂(expMeasure (lam x.2.1)) := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hnext_meas : Measurable (pdmpNextState x) :=
    measurable_pdmpNextState.comp (measurable_const.prodMk measurable_id)
  rw [pdmpStepKernel_apply hlam hQ hG x,
    integral_map hnext_meas.aemeasurable hf_meas.aestronglyMeasurable]
  exact integral_pdmpInnovationMeasure hlam hQ hG x.2.1 (hf_meas.comp hnext_meas)
    ⟨C, fun w ↦ hC (pdmpNextState x w)⟩

/-- Canonical probability measure `pdmpPathLaw lam hlam Q hQ G hG r \nu` on path space
`ℕ → PDMPStepState K` started at `(r, \nu, 0, 0)`. -/
@[expose] noncomputable def pdmpPathLaw {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (r : ℝ) (ν : K) : Measure (ℕ → PDMPStepState K) :=
  @TauCeti.Probability.markovChainLaw (PDMPStepState K) _
    (Measure.dirac (r, ν, 0, 0)) (pdmpStepKernel lam Q G)
    (isMarkovKernel_pdmpStepKernel hlam hQ hG)

/-- Definitional unfolding of `pdmpPathLaw`. -/
theorem pdmpPathLaw_def {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (r : ℝ) (ν : K) :
    pdmpPathLaw lam hlam Q hQ G hG r ν =
      @TauCeti.Probability.markovChainLaw (PDMPStepState K) _
        (Measure.dirac (r, ν, 0, 0)) (pdmpStepKernel lam Q G)
        (isMarkovKernel_pdmpStepKernel hlam hQ hG) := rfl

/-- `pdmpPathLaw lam hlam Q hQ G hG r ν` is a probability measure. -/
instance isProbabilityMeasure_pdmpPathLaw {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (r : ℝ) (ν : K) :
    IsProbabilityMeasure (pdmpPathLaw lam hlam Q hQ G hG r ν) := by
  have : IsMarkovKernel (pdmpStepKernel lam Q G) := isMarkovKernel_pdmpStepKernel hlam hQ hG
  rw [pdmpPathLaw_def]
  infer_instance

end CanonicalMarkovChain

/-! ### 2. Continuous-Time PDMP Coordinate Processes & Sample-Path Properties -/

section ContinuousTimePaths

/-- Sequence of jump occurrence times `(T_n)_{n ∈ ℕ}` along a PDMP trajectory. -/
@[expose] def pdmpJumpTime {K : Type*} (ω : ℕ → PDMPStepState K) (n : ℕ) : ℝ :=
  (ω n).2.2.1

/-- Sequence of embedded regime states `(J_n)_{n ∈ ℕ}` along a PDMP trajectory. -/
@[expose] def pdmpRegimeSeq {K : Type*} (ω : ℕ → PDMPStepState K) (n : ℕ) : K :=
  (ω n).2.1

/-- Sequence of drawdown records `(R_{T_n})_{n ∈ ℕ}` along a PDMP trajectory. -/
@[expose] def pdmpRecordSeq {K : Type*} (ω : ℕ → PDMPStepState K) (n : ℕ) : ℝ :=
  (ω n).1

/-- Sequence of relative jump fractions `(\rho_n)_{n ∈ ℕ}` along a PDMP trajectory. -/
@[expose] def pdmpJumpFrac {K : Type*} (ω : ℕ → PDMPStepState K) (n : ℕ) : ℝ :=
  (ω n).2.2.2

@[simp, grind =]
theorem pdmpJumpTime_apply {K : Type*} (ω : ℕ → PDMPStepState K) (n : ℕ) :
    pdmpJumpTime ω n = (ω n).2.2.1 := rfl

@[simp, grind =]
theorem pdmpRegimeSeq_apply {K : Type*} (ω : ℕ → PDMPStepState K) (n : ℕ) :
    pdmpRegimeSeq ω n = (ω n).2.1 := rfl

@[simp, grind =]
theorem pdmpRecordSeq_apply {K : Type*} (ω : ℕ → PDMPStepState K) (n : ℕ) :
    pdmpRecordSeq ω n = (ω n).1 := rfl

@[simp, grind =]
theorem pdmpJumpFrac_apply {K : Type*} (ω : ℕ → PDMPStepState K) (n : ℕ) :
    pdmpJumpFrac ω n = (ω n).2.2.2 := rfl

@[fun_prop]
lemma measurable_pdmpJumpTime {K : Type*} [MeasurableSpace K] (n : ℕ) :
    Measurable (fun ω : ℕ → PDMPStepState K ↦ pdmpJumpTime ω n) := by
  simp only [pdmpJumpTime_apply]
  fun_prop

@[fun_prop]
lemma measurable_pdmpRecordSeq {K : Type*} [MeasurableSpace K] (n : ℕ) :
    Measurable (fun ω : ℕ → PDMPStepState K ↦ pdmpRecordSeq ω n) := by
  simp only [pdmpRecordSeq_apply]
  fun_prop

@[fun_prop]
lemma measurable_pdmpJumpFrac {K : Type*} [MeasurableSpace K] (n : ℕ) :
    Measurable (fun ω : ℕ → PDMPStepState K ↦ pdmpJumpFrac ω n) := by
  simp only [pdmpJumpFrac_apply]
  fun_prop

@[fun_prop]
lemma measurable_pdmpRegimeSeq {K : Type*} [MeasurableSpace K] (n : ℕ) :
    Measurable (fun ω : ℕ → PDMPStepState K ↦ pdmpRegimeSeq ω n) := by
  simp only [pdmpRegimeSeq_apply]
  fun_prop

/-- Continuous-time PDMP record process
`R_t(\omega) = R_0(\omega) + \sum_{k \ge 1} \Delta_k \mathbf{1}_{t \ge T_k}`
(Eq. (5)). -/
@[expose] noncomputable def pdmpRecordProcess {K : Type*} (ω : ℕ → PDMPStepState K) (t : ℝ) : ℝ :=
  recordProcess (pdmpRecordSeq ω 0) (pdmpJumpFrac ω) (pdmpJumpTime ω) t

/-- Definitional unfolding of `pdmpRecordProcess`. -/
theorem pdmpRecordProcess_def {K : Type*} (ω : ℕ → PDMPStepState K) (t : ℝ) :
    pdmpRecordProcess ω t =
      recordProcess (pdmpRecordSeq ω 0) (pdmpJumpFrac ω) (pdmpJumpTime ω) t := rfl

/-- Continuous-time PDMP regime process
`\nu_t(\omega) = \sum_{n \ge 0} J_n \mathbf{1}_{[T_n, T_{n+1})}(t)` (Section 2.1.1). -/
@[expose] noncomputable def pdmpRegimeProcess {K : Type*} (ω : ℕ → PDMPStepState K) (t : ℝ) : K :=
  regimeProcess (pdmpRegimeSeq ω) (pdmpJumpTime ω) t

/-- Definitional unfolding of `pdmpRegimeProcess`. -/
theorem pdmpRegimeProcess_def {K : Type*} (ω : ℕ → PDMPStepState K) (t : ℝ) :
    pdmpRegimeProcess ω t = regimeProcess (pdmpRegimeSeq ω) (pdmpJumpTime ω) t := rfl

private lemma pdmpInnovationMeasure_ae {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    {lam : K → ℝ} (hlam : ∀ i, 0 < lam i)
    {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    {G : K → Measure ℝ} (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0) (ν : K) :
    ∀ᵐ w : ℝ × K × ℝ ∂(pdmpInnovationMeasure lam Q G ν),
      0 < w.1 ∧ w.2.2 ∈ Set.Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure (expMeasure (lam ν)) := isProbabilityMeasure_expMeasure (hlam ν)
  have : IsProbabilityMeasure (regimeStepMeasure Q ν) :=
    isProbabilityMeasure_regimeStepMeasure hQ ν
  have : IsMarkovKernel (Kernel.ofFunOfCountable G) := ⟨hG⟩
  rw [ae_iff, pdmpInnovationMeasure_def]
  let S : Set (ℝ × K × ℝ) := {w | ¬ (0 < w.1 ∧ w.2.2 ∈ Set.Icc (0 : ℝ) 1)}
  have hS : MeasurableSet S :=
    ((measurableSet_Ioi.preimage measurable_fst).inter
      (measurableSet_Icc.preimage measurable_snd.snd)).compl
  rw [Measure.prod_apply hS]
  have hae_s : ∀ᵐ s ∂(expMeasure (lam ν)),
      ((regimeStepMeasure Q ν) ⊗ₘ Kernel.ofFunOfCountable G) (Prod.mk s ⁻¹' S) = 0 := by
    refine (TauCeti.Probability.ae_pos_expMeasure (lam ν)).mono fun s (hs : 0 < s) ↦ ?_
    rw [Measure.compProd_apply (measurable_prodMk_left hS)]
    refine (lintegral_congr_ae (ae_of_all _ fun j ↦ ?_)).trans lintegral_zero
    refine measure_mono_null (fun ρ hρ ↦ ?_) (hG_supp j)
    simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, not_and] at hρ
    exact hρ hs
  exact (lintegral_congr_ae hae_s).trans lintegral_zero

/-- Almost sure step-by-step relations along `pdmpPathLaw`: `T_n < T_{n+1}`,
`r_{n+1} = r_n + \rho_{n+1}(1 - r_n)`, and `\rho_{n+1} \in [0, 1]`. -/
theorem pdmpPathLaw_step_relations_ae {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    {lam : K → ℝ} (hlam : ∀ i, 0 < lam i)
    {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    {G : K → Measure ℝ} (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0) (r : ℝ) (ν : K) :
    ∀ᵐ ω ∂(pdmpPathLaw lam hlam Q hQ G hG r ν),
      ω 0 = (r, ν, 0, 0) ∧
      ∀ n : ℕ, pdmpJumpTime ω n < pdmpJumpTime ω (n + 1) ∧
        pdmpRecordSeq ω (n + 1) = recordUpdate (pdmpRecordSeq ω n) (pdmpJumpFrac ω (n + 1)) ∧
        pdmpJumpFrac ω (n + 1) ∈ Set.Icc (0 : ℝ) 1 := by
  have : IsMarkovKernel (pdmpStepKernel lam Q G) := isMarkovKernel_pdmpStepKernel hlam hQ hG
  let P := pdmpPathLaw lam hlam Q hQ G hG r ν
  have h0 : ∀ᵐ ω ∂P, ω 0 = (r, ν, 0, 0) :=
    TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (pdmpStepKernel lam Q G) (r, ν, 0, 0)
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂P,
      pdmpJumpTime ω n < pdmpJumpTime ω (n + 1) ∧
      pdmpRecordSeq ω (n + 1) = recordUpdate (pdmpRecordSeq ω n) (pdmpJumpFrac ω (n + 1)) ∧
      pdmpJumpFrac ω (n + 1) ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    let S : Set (PDMPStepState K × PDMPStepState K) :=
      {p | pdmpStepTime p.1 < pdmpStepTime p.2 ∧
        pdmpStepRecord p.2 = recordUpdate (pdmpStepRecord p.1) (pdmpStepFrac p.2) ∧
        pdmpStepFrac p.2 ∈ Set.Icc (0 : ℝ) 1}
    have hS_meas : MeasurableSet S := by
      have h1 : MeasurableSet {p : PDMPStepState K × PDMPStepState K |
          pdmpStepTime p.1 < pdmpStepTime p.2} :=
        measurableSet_lt (measurable_snd.snd.fst.comp measurable_fst)
          (measurable_snd.snd.fst.comp measurable_snd)
      have h2 : MeasurableSet {p : PDMPStepState K × PDMPStepState K |
          pdmpStepRecord p.2 = recordUpdate (pdmpStepRecord p.1) (pdmpStepFrac p.2)} := by
        refine measurableSet_eq_fun (measurable_fst.comp measurable_snd) ?_
        simp only [pdmpStepRecord, pdmpStepFrac, recordUpdate_def]
        fun_prop
      have h3 : MeasurableSet {p : PDMPStepState K × PDMPStepState K |
          pdmpStepFrac p.2 ∈ Set.Icc (0 : ℝ) 1} :=
        measurableSet_Icc.preimage (measurable_snd.snd.snd.comp measurable_snd)
      exact h1.inter (h2.inter h3)
    have hpair_meas : Measurable (fun ω : ℕ → PDMPStepState K ↦ (ω n, ω (n + 1))) :=
      (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
    suffices h : ∀ᵐ p : PDMPStepState K × PDMPStepState K
        ∂(P.map (fun ω ↦ (ω n, ω (n + 1)))), p ∈ S from
      ae_of_ae_map hpair_meas.aemeasurable h
    dsimp only [P]
    rw [pdmpPathLaw_def, TauCeti.Probability.markovChainLaw_map_pair_succ]
    refine Measure.ae_compProd_of_ae_ae hS_meas (ae_of_all _ fun x ↦ ?_)
    rw [pdmpStepKernel_apply hlam hQ hG x]
    have hmap_meas : Measurable (pdmpNextState x) :=
      measurable_pdmpNextState.comp (measurable_const.prodMk measurable_id)
    have hpre_meas : MeasurableSet {y : PDMPStepState K | (x, y) ∈ S} :=
      hS_meas.preimage (measurable_const.prodMk measurable_id)
    rw [ae_map_iff hmap_meas.aemeasurable hpre_meas]
    filter_upwards [pdmpInnovationMeasure_ae hlam hQ hG hG_supp x.2.1] with w hw
    simp only [S, Set.mem_ofPred_eq]
    exact ⟨lt_add_of_pos_right x.2.2.1 hw.1, rfl, hw.2⟩
  exact h0.and (ae_all_iff.mpr hstep)

/-- Almost sure strict monotonicity and nonnegativity of jump times `(T_n)_{n ∈ ℕ}`. -/
lemma pdmpPathLaw_jumpTime_ae {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    {lam : K → ℝ} (hlam : ∀ i, 0 < lam i)
    {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    {G : K → Measure ℝ} (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0) (r : ℝ) (ν : K) :
    ∀ᵐ ω ∂(pdmpPathLaw lam hlam Q hQ G hG r ν),
      pdmpJumpTime ω 0 = 0 ∧
      StrictMono (pdmpJumpTime ω) ∧
      (∀ n, 0 ≤ pdmpJumpTime ω n) := by
  filter_upwards [pdmpPathLaw_step_relations_ae hlam hQ hG hG_supp r ν] with ω ⟨h0, hstep⟩
  have ht0 : pdmpJumpTime ω 0 = 0 := by rw [pdmpJumpTime_apply, h0]
  have ht_strict : StrictMono (pdmpJumpTime ω) :=
    strictMono_nat_of_lt_succ fun n ↦ (hstep n).1
  have ht_nonneg : ∀ n, 0 ≤ pdmpJumpTime ω n := fun n ↦ by
    rw [← ht0]
    exact ht_strict.monotone (Nat.zero_le n)
  exact ⟨ht0, ht_strict, ht_nonneg⟩

/-- Almost sure sample-path monotonicity and range properties of `(R_t)_{t \in \mathbb{R}}` and
`(T_n)_{n \in \mathbb{N}}` under `pdmpPathLaw`. -/
theorem pdmpPathLaw_ae_path_properties {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    {lam : K → ℝ} (hlam : ∀ i, 0 < lam i)
    {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    {G : K → Measure ℝ} (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {r : ℝ} (hr : r ≤ 1) (ν : K) :
    ∀ᵐ ω ∂(pdmpPathLaw lam hlam Q hQ G hG r ν),
      pdmpJumpTime ω 0 = 0 ∧
      StrictMono (pdmpJumpTime ω) ∧
      (∀ n, 0 ≤ pdmpJumpTime ω n) ∧
      (∀ k ≥ 1, pdmpJumpFrac ω k ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n, pdmpRecordSeq ω n = recordState r (pdmpJumpFrac ω) n) ∧
      (∀ t, pdmpRecordProcess ω t ∈ Set.Icc r 1) ∧
      Monotone (pdmpRecordProcess ω) := by
  filter_upwards [pdmpPathLaw_step_relations_ae hlam hQ hG hG_supp r ν] with ω ⟨h0, hstep⟩
  have ht0 : pdmpJumpTime ω 0 = 0 := by rw [pdmpJumpTime_apply, h0]
  have ht_strict : StrictMono (pdmpJumpTime ω) :=
    strictMono_nat_of_lt_succ fun n ↦ (hstep n).1
  have ht_nonneg : ∀ n, 0 ≤ pdmpJumpTime ω n := by
    intro n
    rw [← ht0]
    exact ht_strict.monotone (Nat.zero_le n)
  have hfrac : ∀ k ≥ 1, pdmpJumpFrac ω k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k hk
    cases k with
    | zero => omega
    | succ m => exact (hstep m).2.2
  have hrec : ∀ n, pdmpRecordSeq ω n = recordState r (pdmpJumpFrac ω) n := by
    intro n
    induction n with
    | zero => rw [pdmpRecordSeq_apply, h0, recordState_zero]
    | succ m ih => rw [(hstep m).2.1, ih, recordState_succ]
  have hr0 : pdmpRecordSeq ω 0 = r := hrec 0
  have hproc_mem : ∀ t, pdmpRecordProcess ω t ∈ Set.Icc r 1 := by
    intro t
    rw [pdmpRecordProcess_def, hr0]
    exact recordProcess_mem_Icc hr hfrac (pdmpJumpTime ω) t
  have hproc_mono : Monotone (pdmpRecordProcess ω) := by
    intro s t hst
    simp only [pdmpRecordProcess_def, hr0]
    exact recordProcess_mono_time hr hfrac (pdmpJumpTime ω) hst
  exact ⟨ht0, ht_strict, ht_nonneg, hfrac, hrec, hproc_mem, hproc_mono⟩

/-- Almost sure inter-jump constancy of the PDMP record and regime processes (Figure 1):
for `t ∈ [T_n(\omega), T_{n+1}(\omega))`, `R_t(\omega) = R_{T_n}(\omega)` and
`\nu_t(\omega) = J_n(\omega)`. -/
theorem pdmpPathLaw_interJump_const_ae {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    {lam : K → ℝ} (hlam : ∀ i, 0 < lam i)
    {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    {G : K → Measure ℝ} (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0) (r : ℝ) (ν : K) :
    ∀ᵐ ω ∂(pdmpPathLaw lam hlam Q hQ G hG r ν),
      ∀ (n : ℕ) {t : ℝ}, pdmpJumpTime ω n ≤ t → t < pdmpJumpTime ω (n + 1) →
        pdmpRecordProcess ω t = pdmpRecordSeq ω n ∧
        pdmpRegimeProcess ω t = pdmpRegimeSeq ω n ∧
        pdmpRecordSeq ω (n + 1) - pdmpRecordSeq ω n =
          recordJumpSize r (pdmpJumpFrac ω) (n + 1) := by
  filter_upwards [pdmpPathLaw_step_relations_ae hlam hQ hG hG_supp r ν] with ω ⟨h0, hstep⟩
  have ht_mono : Monotone (pdmpJumpTime ω) :=
    (strictMono_nat_of_lt_succ fun n ↦ (hstep n).1).monotone
  have hrec : ∀ n, pdmpRecordSeq ω n = recordState r (pdmpJumpFrac ω) n := by
    intro n
    induction n with
    | zero => rw [pdmpRecordSeq_apply, h0, recordState_zero]
    | succ m ih => rw [(hstep m).2.1, ih, recordState_succ]
  intro n t hlo hhi
  refine ⟨?_, ?_, ?_⟩
  · rw [pdmpRecordProcess_def, hrec 0, recordState_zero,
      recordProcess_eq_of_mem_Ico _ _ ht_mono hlo hhi, hrec n]
  · rw [pdmpRegimeProcess_def, regimeProcess_eq_of_mem_Ico ht_mono hlo hhi]
  · rw [hrec (n + 1), hrec n, recordState_jump_diff]

end ContinuousTimePaths

end Papers.arxiv_2503_23221
