module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Broderick, Ali Jadbabaie, Vanessa
   Lin, Manuel Quintero, Arnab Sarker, Sean R. Sinclair, "Network and Risk Analysis of Surety
   Bonds", arXiv:2511.05691 (v2), https://arxiv.org/abs/2511.05691. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2511_05691.Defs
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Stochastic Failure Propagation Dynamics and Canonical Markov Chain Law

This module formalizes the discrete-time stochastic failure propagation process `(X^t)_{t ∈ ℕ}` on
the binary state space `V → Bool` for a surety `ContractorNetwork` (`arXiv:2511.05691v2`, §2):

1. **Failure indicators and Bernoulli product laws**: `failInd`, `bernoulliMass`, probability-mass
   normalization `isProbDist_prod_bernoulliMass`, and marginal expectation
   `sum_prod_bernoulliMass_mul_failInd`.
2. **Transition dynamics and global financial loss**: `globalLoss` (`βᵀ x`), conditional node
   failure probabilities `condFailProb` (`(I - A) r + A W x`), initial product distribution
   `initDist`, Markov transition matrix `transitionMatrix`, time-`t` distribution `stateDist`,
   marginal failure probabilities `meanFailProb`, and expected global financial loss `expectedLoss`
   (`E[L(X^t)] = βᵀ m^t`).
3. **Path-space Markov chain law**: `transitionKernel` and `chainLaw` on `ℕ → V → Bool` via
   `TauCeti.Probability.markovChainLaw`, together with pushforward marginals `chainLaw_map_eval`,
   point probabilities `chainLaw_eval_singleton`, and Bochner integral identities
   `integral_failInd_chainLaw` and `integral_globalLoss_chainLaw`.

## Main declarations

- `Papers.«arxiv-2511.05691».failInd`
- `Papers.«arxiv-2511.05691».bernoulliMass`
- `Papers.«arxiv-2511.05691».ContractorNetwork.globalLoss`
- `Papers.«arxiv-2511.05691».ContractorNetwork.condFailProb`
- `Papers.«arxiv-2511.05691».ContractorNetwork.initDist`
- `Papers.«arxiv-2511.05691».ContractorNetwork.transitionMatrix`
- `Papers.«arxiv-2511.05691».ContractorNetwork.stateDist`
- `Papers.«arxiv-2511.05691».ContractorNetwork.meanFailProb`
- `Papers.«arxiv-2511.05691».ContractorNetwork.expectedLoss`
- `Papers.«arxiv-2511.05691».ContractorNetwork.transitionKernel`
- `Papers.«arxiv-2511.05691».ContractorNetwork.chainLaw`

## Source correspondence

- `parts/preliminary.tex` (`\label{sec:preliminary}`, lines 25–58):
  initial independent failures, `\label{eq:sp_dynamics}`, and `\label{eq:gar}`.
- `parts/notation.tex` (`\label{app:notation}`, Table 1).

-/

public section

namespace Papers.arxiv_2511_05691

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section StochasticProcess

/-- Real failure indicator vector `x_i ∈ {0, 1}` associated with a boolean configuration
`x : V → Bool`. -/
def failInd {V : Type*} (x : V → Bool) (i : V) : ℝ :=
  if x i then 1 else 0

lemma failInd_def {V : Type*} (x : V → Bool) :
    failInd x = fun i ↦ if x i then 1 else 0 := by rfl

@[simp, grind =]
lemma failInd_apply {V : Type*} (x : V → Bool) (i : V) :
    failInd x i = if x i then 1 else 0 := by rfl

@[simp]
lemma failInd_false {V : Type*} : failInd (fun _ : V ↦ false) = 0 := by
  ext i; simp

lemma failInd_nonneg {V : Type*} (x : V → Bool) (i : V) : 0 ≤ failInd x i := by
  by_cases h : x i <;> simp [failInd, h]

lemma failInd_le_one {V : Type*} (x : V → Bool) (i : V) : failInd x i ≤ 1 := by
  by_cases h : x i <;> simp [failInd, h]

/-- Bernoulli probability mass at `b : Bool` with success parameter `p : ℝ`. -/
def bernoulliMass (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

lemma bernoulliMass_def (p : ℝ) (b : Bool) :
    bernoulliMass p b = if b then p else 1 - p := by rfl

@[simp, grind =]
lemma bernoulliMass_true (p : ℝ) : bernoulliMass p true = p := by rfl

@[simp, grind =]
lemma bernoulliMass_false (p : ℝ) : bernoulliMass p false = 1 - p := by rfl

lemma sum_bernoulliMass (p : ℝ) : ∑ b : Bool, bernoulliMass p b = 1 := by
  simp

lemma bernoulliMass_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernoulliMass p b := by
  cases b <;> simp <;> linarith

lemma sum_bernoulliMass_mul_ite (p : ℝ) :
    ∑ b : Bool, bernoulliMass p b * (if b then (1 : ℝ) else 0) = p := by
  simp

/-- Any product of independent Bernoulli masses with parameters in `[0, 1]` is a probability
distribution on `V → Bool`. -/
lemma isProbDist_prod_bernoulliMass {V : Type*} [Fintype V] [DecidableEq V] {q : V → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    IsProbDist (fun x : V → Bool ↦ ∏ i : V, bernoulliMass (q i) (x i)) := by
  refine ⟨fun x ↦ Finset.prod_nonneg fun i _ ↦ bernoulliMass_nonneg (hq0 i) (hq1 i) (x i), ?_⟩
  rw [← Fintype.prod_sum]
  simp

/-- Marginal expectation of coordinate `i` under an independent Bernoulli product on `V → Bool`. -/
lemma sum_prod_bernoulliMass_mul_failInd {V : Type*} [Fintype V] [DecidableEq V]
    (q : V → ℝ) (i : V) :
    ∑ x : V → Bool, (∏ j : V, bernoulliMass (q j) (x j)) * failInd x i = q i := by
  have hsplit : ∀ x : V → Bool,
      (∏ j : V, bernoulliMass (q j) (x j)) * failInd x i =
        (bernoulliMass (q i) (x i) * failInd x i) *
          ∏ j ∈ Finset.univ.erase i, bernoulliMass (q j) (x j) := fun x ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ bernoulliMass (q j) (x j)) (Finset.mem_univ i)]
    ring
  simp_rw [hsplit]
  let e : (V → Bool) ≃ Bool × (↥(Finset.univ.erase i) → Bool) :=
    { toFun := fun x ↦ (x i, fun j ↦ x j.1)
      invFun := fun p j ↦ if h : j = i then p.1 else p.2 ⟨j, Finset.mem_erase.mpr ⟨h, mem_univ j⟩⟩
      left_inv := fun x ↦ by ext j; by_cases h : j = i <;> simp [h]
      right_inv := fun ⟨b, f⟩ ↦ by
        ext
        · simp
        · rename_i j
          change (if h : j.1 = i then b else f ⟨j.1, _⟩) = f j
          split_ifs with hji
          · exact (Finset.ne_of_mem_erase j.2 hji).elim
          · rfl }
  rw [← Equiv.sum_comp e.symm]
  have hterm : ∀ p : Bool × (↥(Finset.univ.erase i) → Bool),
      (bernoulliMass (q i) (e.symm p i) * failInd (e.symm p) i) *
        (∏ j ∈ Finset.univ.erase i, bernoulliMass (q j) (e.symm p j)) =
      (bernoulliMass (q i) p.1 * (if p.1 then 1 else 0)) *
        ∏ j : ↥(Finset.univ.erase i), bernoulliMass (q j.1) (p.2 j) := fun ⟨b, f⟩ ↦ by
    have hi : e.symm (b, f) i = b := by
      change (if h : i = i then b else _) = b
      split_ifs with hii
      · rfl
      · exact (hii rfl).elim
    rw [failInd_apply, hi]
    congr 1
    rw [← Finset.prod_attach (Finset.univ.erase i)
      (fun j ↦ bernoulliMass (q j) (e.symm (b, f) j))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : e.symm (b, f) j.1 = f j := by
      change (if h : j.1 = i then b else f ⟨j.1, _⟩) = f j
      split_ifs with hji
      · exact (Finset.ne_of_mem_erase j.2 hji).elim
      · rfl
    rw [hj]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (sum_bernoulliMass_mul_ite (q i))
  cases x <;> simp [← Finset.mul_sum, ← Fintype.prod_sum, ← Finset.prod_coe_sort_eq_attach]

namespace ContractorNetwork

section TransitionDefs

variable {V : Type*} [Fintype V] (net : ContractorNetwork V)

/-- Global financial loss `L(x) = ∑_{i ∈ V} β_i x_i = βᵀ x` incurred in failure configuration
`x : V → Bool`. -/
def globalLoss (x : V → Bool) : ℝ :=
  net.loss ⬝ᵥ failInd x

lemma globalLoss_def (x : V → Bool) :
    net.globalLoss x = net.loss ⬝ᵥ failInd x := by rfl

@[simp, grind =]
lemma globalLoss_apply (x : V → Bool) :
    net.globalLoss x = ∑ i : V, net.loss i * failInd x i := by rfl

/-- Conditional failure probability `(1 - α_i) r_i + α_i ∑_{j ∈ δ_in(i)} w_{ij} x_j` of node `i`
given previous state `x : V → Bool`. -/
noncomputable def condFailProb (x : V → Bool) (i : V) : ℝ :=
  (1 - net.exposure i) * net.risk i +
    net.exposure i * ∑ j ∈ net.inNeighborFinset i, net.weight i j * failInd x j

lemma condFailProb_def (x : V → Bool) (i : V) :
    net.condFailProb x i =
      (1 - net.exposure i) * net.risk i +
        net.exposure i * ∑ j ∈ net.inNeighborFinset i, net.weight i j * failInd x j := by rfl

lemma condFailProb_eq_sum_univ (x : V → Bool) (i : V) :
    net.condFailProb x i =
      (1 - net.exposure i) * net.risk i +
        net.exposure i * ∑ j : V, net.weight i j * failInd x j := by
  rw [condFailProb_def, net.sum_inNeighborFinset_weight_mul]

lemma condFailProb_eq_mulVec [DecidableEq V] (x : V → Bool) :
    net.condFailProb x =
      (1 - net.exposureMatrix) *ᵥ net.risk +
        (net.exposureMatrix * net.weight) *ᵥ failInd x := by
  ext i
  rw [Pi.add_apply, condFailProb_eq_sum_univ, Matrix.sub_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, exposureMatrix_def, Matrix.mulVec_diagonal,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct]
  ring

lemma condFailProb_nonneg (x : V → Bool) (i : V) : 0 ≤ net.condFailProb x i := by
  rw [condFailProb_eq_sum_univ]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (net.exposure_le_one i)) (net.risk_nonneg i))
    (mul_nonneg (net.exposure_nonneg i)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (net.weight_nonneg i j) (failInd_nonneg x j)))

lemma condFailProb_le_one (x : V → Bool) (i : V) : net.condFailProb x i ≤ 1 := by
  rw [condFailProb_eq_sum_univ]
  have hw : ∑ j : V, net.weight i j * failInd x j ≤ 1 := by
    calc ∑ j : V, net.weight i j * failInd x j
        ≤ ∑ j : V, net.weight i j * 1 := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (failInd_le_one x j) (net.weight_nonneg i j)
      _ = ∑ j : V, net.weight i j := by simp
      _ ≤ 1 := net.rowSum_weight_le_one i
  calc (1 - net.exposure i) * net.risk i + net.exposure i * ∑ j : V, net.weight i j * failInd x j
      ≤ (1 - net.exposure i) * 1 + net.exposure i * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (net.risk_le_one i) (sub_nonneg.mpr (net.exposure_le_one i)))
          (mul_le_mul_of_nonneg_left hw (net.exposure_nonneg i))
    _ = 1 := by ring

/-- Initial independent failure probability mass function `P(X^0 = x)` on `V → Bool`. -/
def initDist (x : V → Bool) : ℝ :=
  ∏ i : V, bernoulliMass (net.risk i) (x i)

lemma initDist_def :
    net.initDist = fun x : V → Bool ↦ ∏ i : V, bernoulliMass (net.risk i) (x i) := by rfl

@[simp, grind =]
lemma initDist_apply (x : V → Bool) :
    net.initDist x = ∏ i : V, bernoulliMass (net.risk i) (x i) := by rfl

/-- One-step Markov transition matrix `P(x, y) = P(X^{t+1} = y | X^t = x)` on `{0, 1}^V`. -/
noncomputable def transitionMatrix : Matrix (V → Bool) (V → Bool) ℝ :=
  Matrix.of fun x y ↦ ∏ i : V, bernoulliMass (net.condFailProb x i) (y i)

lemma transitionMatrix_def :
    net.transitionMatrix =
      Matrix.of fun x y ↦ ∏ i : V, bernoulliMass (net.condFailProb x i) (y i) := by rfl

@[simp, grind =]
lemma transitionMatrix_apply (x y : V → Bool) :
    net.transitionMatrix x y = ∏ i : V, bernoulliMass (net.condFailProb x i) (y i) := by rfl

end TransitionDefs

section ChainDynamics

variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

lemma isProbDist_initDist : IsProbDist net.initDist :=
  isProbDist_prod_bernoulliMass net.risk_nonneg net.risk_le_one

lemma isProbDist_transitionMatrix_row (x : V → Bool) :
    IsProbDist (net.transitionMatrix x) :=
  isProbDist_prod_bernoulliMass (net.condFailProb_nonneg x) (net.condFailProb_le_one x)

lemma isStochasticMatrix_transitionMatrix : IsStochasticMatrix net.transitionMatrix :=
  ⟨fun x y ↦ (net.isProbDist_transitionMatrix_row x).nonneg y,
   fun x ↦ (net.isProbDist_transitionMatrix_row x).sum_eq_one⟩

/-- Time-`t` joint failure distribution `P(X^t = x) = (initDist ᵥ* transitionMatrix ^ t) x`. -/
noncomputable def stateDist (t : ℕ) : (V → Bool) → ℝ :=
  net.initDist ᵥ* (net.transitionMatrix ^ t)

lemma stateDist_def (t : ℕ) :
    net.stateDist t = net.initDist ᵥ* (net.transitionMatrix ^ t) := by rfl

@[simp]
lemma stateDist_zero : net.stateDist 0 = net.initDist := by
  rw [stateDist_def, pow_zero, Matrix.vecMul_one]

lemma stateDist_succ (t : ℕ) :
    net.stateDist (t + 1) = net.stateDist t ᵥ* net.transitionMatrix := by
  rw [stateDist_def, pow_succ, ← Matrix.vecMul_vecMul, ← stateDist_def]

lemma isProbDist_stateDist (t : ℕ) : IsProbDist (net.stateDist t) :=
  (net.isStochasticMatrix_transitionMatrix.pow t).vecMul_isProbDist net.isProbDist_initDist

/-- Marginal node failure probability `m_i^t = E[X_i^t]` at step `t`. -/
@[irreducible] noncomputable def meanFailProb (t : ℕ) (i : V) : ℝ :=
  ∑ x : V → Bool, net.stateDist t x * failInd x i

lemma meanFailProb_def (t : ℕ) :
    net.meanFailProb t = fun i ↦ ∑ x : V → Bool, net.stateDist t x * failInd x i := by
  with_unfolding_all rfl

@[simp, grind =]
lemma meanFailProb_apply (t : ℕ) (i : V) :
    net.meanFailProb t i = ∑ x : V → Bool, net.stateDist t x * failInd x i := by
  with_unfolding_all rfl

lemma meanFailProb_nonneg (t : ℕ) (i : V) : 0 ≤ net.meanFailProb t i := by
  rw [meanFailProb_apply]
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg ((net.isProbDist_stateDist t).nonneg x) (failInd_nonneg x i)

lemma meanFailProb_le_one (t : ℕ) (i : V) : net.meanFailProb t i ≤ 1 := by
  rw [meanFailProb_apply]
  calc ∑ x : V → Bool, net.stateDist t x * failInd x i
      ≤ ∑ x : V → Bool, net.stateDist t x * 1 := Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (failInd_le_one x i) ((net.isProbDist_stateDist t).nonneg x)
    _ = 1 := by simp [(net.isProbDist_stateDist t).sum_eq_one]

/-- Expected global financial loss `E[L(X^t)]` at step `t`. -/
noncomputable def expectedLoss (t : ℕ) : ℝ :=
  ∑ x : V → Bool, net.stateDist t x * net.globalLoss x

lemma expectedLoss_def (t : ℕ) :
    net.expectedLoss t = ∑ x : V → Bool, net.stateDist t x * net.globalLoss x := by rfl

/-- Linearity of expectation for global financial loss: `E[L(X^t)] = βᵀ m^t`. -/
lemma expectedLoss_eq_dotProduct_meanFailProb (t : ℕ) :
    net.expectedLoss t = net.loss ⬝ᵥ net.meanFailProb t := by
  rw [expectedLoss_def, dotProduct]
  simp_rw [globalLoss_apply, meanFailProb_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- Markov transition kernel on `V → Bool` induced by `transitionMatrix`. -/
noncomputable def transitionKernel : Kernel (V → Bool) (V → Bool) :=
  Kernel.ofPMF fun x ↦ (net.isProbDist_transitionMatrix_row x).toPMF

lemma transitionKernel_def :
    net.transitionKernel = Kernel.ofPMF fun x ↦ (net.isProbDist_transitionMatrix_row x).toPMF := by
  rfl

/-- `transitionKernel` is a Markov kernel. -/
instance instIsMarkovKernelTransitionKernel : IsMarkovKernel net.transitionKernel := by
  rw [transitionKernel_def]
  infer_instance

/-- Canonical path-space Markov chain law on `ℕ → V → Bool` of the failure process `(X^t)_{t∈ℕ}`
constructed via `TauCeti.Probability.markovChainLaw`. -/
noncomputable def chainLaw : Measure (ℕ → V → Bool) :=
  TauCeti.Probability.markovChainLaw net.isProbDist_initDist.toPMF.toMeasure net.transitionKernel

lemma chainLaw_def :
    net.chainLaw =
      TauCeti.Probability.markovChainLaw
        net.isProbDist_initDist.toPMF.toMeasure net.transitionKernel := by rfl

/-- `chainLaw` is a probability measure on path space `ℕ → V → Bool`. -/
instance instIsProbabilityMeasureChainLaw : IsProbabilityMeasure net.chainLaw := by
  rw [chainLaw_def]
  infer_instance

/-- Pushing forward `chainLaw` to time `t` yields `(net.isProbDist_stateDist t).toPMF.toMeasure`. -/
theorem chainLaw_map_eval (t : ℕ) :
    net.chainLaw.map (fun ω ↦ ω t) = (net.isProbDist_stateDist t).toPMF.toMeasure := by
  induction t with
  | zero =>
    rw [chainLaw_def, TauCeti.Probability.markovChainLaw_map_eval_zero]
    congr 1
    ext x
    simp [IsProbDist.toPMF_apply, stateDist_zero]
  | succ t ih =>
    have hstep := TauCeti.Probability.markovChainLaw_map_eval_succ
      (ν := net.isProbDist_initDist.toPMF.toMeasure) (κ := net.transitionKernel) t
    rw [chainLaw_def] at ih ⊢
    rw [hstep, ih, transitionKernel, ← PMF.toMeasure_bind]
    congr 1
    ext y
    simp only [PMF.bind_apply, IsProbDist.toPMF_apply, stateDist_succ, Matrix.vecMul, dotProduct,
      tsum_fintype]
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg ((net.isProbDist_stateDist t).nonneg x)
        ((net.isProbDist_transitionMatrix_row x).nonneg y)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.ofReal_mul ((net.isProbDist_stateDist t).nonneg x)]

/-- Time-`t` marginal probability of state `x` under `chainLaw` equals `stateDist t x`. -/
theorem chainLaw_eval_singleton (t : ℕ) (x : V → Bool) :
    net.chainLaw.real {ω | ω t = x} = net.stateDist t x := by
  have hm : Measurable (fun ω : ℕ → V → Bool ↦ ω t) := measurable_pi_apply t
  have hpre : {ω : ℕ → V → Bool | ω t = x} = (fun ω ↦ ω t) ⁻¹' {x} := rfl
  rw [measureReal_def, hpre, ← Measure.map_apply hm (MeasurableSet.singleton x),
    net.chainLaw_map_eval t, PMF.toMeasure_apply_singleton _ x (MeasurableSet.singleton x),
    IsProbDist.toReal_toPMF_apply]

/-- Bochner integral of the node failure indicator `failInd (ω t) i` under `chainLaw` equals
`meanFailProb t i`. -/
theorem integral_failInd_chainLaw (t : ℕ) (i : V) :
    ∫ ω, failInd (ω t) i ∂net.chainLaw = net.meanFailProb t i := by
  have hm : AEMeasurable (fun ω : ℕ → V → Bool ↦ ω t) net.chainLaw :=
    (measurable_pi_apply t).aemeasurable
  have hmap := integral_map hm (f := fun x : V → Bool ↦ failInd x i)
    AEStronglyMeasurable.of_discrete
  rw [← hmap, net.chainLaw_map_eval t, integral_fintype Integrable.of_finite, meanFailProb_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ x (MeasurableSet.singleton x),
    IsProbDist.toReal_toPMF_apply, smul_eq_mul]

/-- Bochner integral of `globalLoss (ω t)` under `chainLaw` equals `expectedLoss t`. -/
theorem integral_globalLoss_chainLaw (t : ℕ) :
    ∫ ω, net.globalLoss (ω t) ∂net.chainLaw = net.expectedLoss t := by
  have hm : AEMeasurable (fun ω : ℕ → V → Bool ↦ ω t) net.chainLaw :=
    (measurable_pi_apply t).aemeasurable
  rw [← integral_map hm (AEStronglyMeasurable.of_discrete), net.chainLaw_map_eval t,
    integral_fintype Integrable.of_finite, expectedLoss_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ x (MeasurableSet.singleton x),
    IsProbDist.toReal_toPMF_apply, smul_eq_mul]

end ChainDynamics

end ContractorNetwork

end StochasticProcess

end Papers.arxiv_2511_05691
