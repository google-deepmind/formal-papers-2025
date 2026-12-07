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

public import PaperLib.Probability.MarkovChain.Inhomogeneous
public import Papers.arxiv_2511_05691.ProcessDefs

/-!
# Time-Varying Surety Contractor Networks and Uniform Two-Step Contraction

This module formalizes the time-varying contractor network model (`\label{eq:time-varying_sp}`),
role-invariance and uniform exposure assumptions (`\label{ass:no_immediate_flip}`,
`\label{ass:alpha_uniform_bound}`), and uniform two-step operator-norm contraction
(`\label{lemma:two_step_contraction}`) from Appendix C.1 (`\label{app:time_varying_mixing}`,
lines 107–212 and 257–272) of `arXiv:2511.05691v2`.

## Main declarations

- `Papers.«arxiv-2511.05691».TimeVaryingContractorNetwork`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.toTimeVarying`
- `Papers.«arxiv-2511.05691».TimeVaryingContractorNetwork`: `propMatrix`, `propMatrixProd`,
  `stateDistFrom`, `trajLaw`, `HasInvariantPureObligees`, `HasUniformExposureBound`,
  `norm_two_step_propMatrix_le`, `iSup_norm_two_step_propMatrix_le`,
  `iSup_norm_two_step_propMatrix_lt_one`, `norm_propMatrixProd_le_pow`

## Source correspondence

- `parts/app_stochastic_process_proofs.tex`
  (`\label{app:time_varying_mixing}`, lines 107–212 and 257–272): `\label{eq:time-varying_sp}`,
  `\label{ass:no_immediate_flip}`, `\label{ass:alpha_uniform_bound}`, and
  `\label{lemma:two_step_contraction}`.

-/

public section

namespace Papers.arxiv_2511_05691

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Time-Varying Contractor Surety Networks and Inhomogeneous Chain Law -/

/-- A time-varying surety contractor network `(G_t, W_t, α_t)_{t ∈ ℕ}` over a finite node set `V`
with fixed idiosyncratic default risk vector `r : V → ℝ`.
Time-invariance of `O^t` is not baked into the structure fields so `HasInvariantPureObligees` is
genuinely non-tautological. -/
@[ext]
structure TimeVaryingContractorNetwork (V : Type*) [Fintype V] where
  /-- Directed contractor relationship graph `G_t = (V, E_t)` at step `t`. -/
  digraph : ℕ → Digraph V
  /-- Row-substochastic contract weight matrix `W_t = (w_{ij}^t)` at step `t`. -/
  weight : ℕ → Matrix V V ℝ
  /-- Failure propagation probability vector `α^t : V → [0, 1]` at step `t`. -/
  exposure : ℕ → V → ℝ
  /-- Idiosyncratic independent default risk vector `r : V → [0, 1]`. -/
  risk : V → ℝ
  /-- An arc `(j, i) ∈ E_t` is present if and only if `w_{ij}^t > 0`. -/
  adj_iff_weight_pos : ∀ t i j, (digraph t).Adj j i ↔ 0 < weight t i j
  /-- All contract weights are nonnegative at every step `t`. -/
  weight_nonneg : ∀ t i j, 0 ≤ weight t i j
  /-- Incoming contract weights sum to at most `1` at every step `t`. -/
  rowSum_weight_le_one : ∀ t i, ∑ j : V, weight t i j ≤ 1
  /-- Propagation probabilities are nonnegative (`0 ≤ α_i^t`). -/
  exposure_nonneg : ∀ t i, 0 ≤ exposure t i
  /-- Propagation probabilities are at most `1` (`α_i^t ≤ 1`). -/
  exposure_le_one : ∀ t i, exposure t i ≤ 1
  /-- Pure principals at step `t` (`δ_in^t(i) = ∅`) satisfy `α_i^t = 0`. -/
  exposure_eq_zero_of_purePrincipal : ∀ t i, (digraph t).inNeighborSet i = ∅ → exposure t i = 0
  /-- Pure obligees at step `t` (`δ_out^t(i) = ∅`) have incoming weights summing to `1`. -/
  rowSum_weight_eq_one_of_pureObligee :
    ∀ t i, (digraph t).outNeighborSet i = ∅ → ∑ j : V, weight t i j = 1
  /-- Pure obligees at step `t` (`δ_out^t(i) = ∅`) satisfy `α_i^t = 1`. -/
  exposure_eq_one_of_pureObligee : ∀ t i, (digraph t).outNeighborSet i = ∅ → exposure t i = 1
  /-- Idiosyncratic failure risks are nonnegative (`0 ≤ r_i`). -/
  risk_nonneg : ∀ i, 0 ≤ risk i
  /-- Idiosyncratic failure risks are bounded by `1` (`r_i ≤ 1`). -/
  risk_le_one : ∀ i, risk i ≤ 1

/-- Constant time-homogeneous embedding of a static `ContractorNetwork`. -/
def ContractorNetwork.toTimeVarying {V : Type*} [Fintype V] (net : ContractorNetwork V) :
    TimeVaryingContractorNetwork V where
  digraph _ := net.digraph
  weight _ := net.weight
  exposure _ := net.exposure
  risk := net.risk
  adj_iff_weight_pos _ := net.adj_iff_weight_pos
  weight_nonneg _ := net.weight_nonneg
  rowSum_weight_le_one _ := net.rowSum_weight_le_one
  exposure_nonneg _ := net.exposure_nonneg
  exposure_le_one _ := net.exposure_le_one
  exposure_eq_zero_of_purePrincipal _ := net.exposure_eq_zero_of_purePrincipal
  rowSum_weight_eq_one_of_pureObligee _ := net.rowSum_weight_eq_one_of_pureObligee
  exposure_eq_one_of_pureObligee _ := net.exposure_eq_one_of_pureObligee
  risk_nonneg := net.risk_nonneg
  risk_le_one := net.risk_le_one

@[simp, grind =] lemma ContractorNetwork.toTimeVarying_digraph {V : Type*} [Fintype V]
    (net : ContractorNetwork V) (t : ℕ) : net.toTimeVarying.digraph t = net.digraph := by rfl
@[simp, grind =] lemma ContractorNetwork.toTimeVarying_weight {V : Type*} [Fintype V]
    (net : ContractorNetwork V) (t : ℕ) : net.toTimeVarying.weight t = net.weight := by rfl
@[simp, grind =] lemma ContractorNetwork.toTimeVarying_exposure {V : Type*} [Fintype V]
    (net : ContractorNetwork V) (t : ℕ) : net.toTimeVarying.exposure t = net.exposure := by rfl
@[simp, grind =] lemma ContractorNetwork.toTimeVarying_risk {V : Type*} [Fintype V]
    (net : ContractorNetwork V) : net.toTimeVarying.risk = net.risk := by rfl

namespace TimeVaryingContractorNetwork

section BasicRoles
variable {V : Type*} [Fintype V] (tv : TimeVaryingContractorNetwork V)

/-- Finite set of incoming neighbors `δ_in^t(i) = {j ∈ V | (j, i) ∈ E_t}` at step `t`. -/
noncomputable def inNeighborFinset (t : ℕ) (i : V) : Finset V := by
  classical exact Finset.univ.filter fun j ↦ (tv.digraph t).Adj j i

@[simp, grind =] lemma mem_inNeighborFinset {t : ℕ} {i j : V} :
    j ∈ tv.inNeighborFinset t i ↔ (tv.digraph t).Adj j i := by classical simp [inNeighborFinset]

/-- Set of pure obligees `O^t = {i ∈ V | δ_out^t(i) = ∅}` at step `t`. -/
def pureObligees (t : ℕ) : Set V := {i : V | (tv.digraph t).outNeighborSet i = ∅}
lemma pureObligees_def (t : ℕ) :
    tv.pureObligees t = {i : V | (tv.digraph t).outNeighborSet i = ∅} := by rfl
@[simp, grind =] lemma mem_pureObligees {t : ℕ} {i : V} :
    i ∈ tv.pureObligees t ↔ (tv.digraph t).outNeighborSet i = ∅ := by rfl

/-- Set of principals and intermediaries `P^t = V \ O^t` at step `t`. -/
def principals (t : ℕ) : Set V := (tv.pureObligees t)ᶜ
lemma principals_def (t : ℕ) : tv.principals t = (tv.pureObligees t)ᶜ := by rfl
@[simp, grind =] lemma mem_principals {t : ℕ} {i : V} :
    i ∈ tv.principals t ↔ (tv.digraph t).outNeighborSet i ≠ ∅ := by rfl

lemma weight_eq_zero_of_not_adj {t : ℕ} {i j : V} (h : ¬ (tv.digraph t).Adj j i) :
    tv.weight t i j = 0 :=
  le_antisymm (not_lt.mp (mt (tv.adj_iff_weight_pos t i j).mpr h)) (tv.weight_nonneg t i j)

lemma sum_inNeighborFinset_weight_mul (t : ℕ) (i : V) (f : V → ℝ) :
    ∑ j ∈ tv.inNeighborFinset t i, tv.weight t i j * f j = ∑ j : V, tv.weight t i j * f j := by
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [mem_inNeighborFinset] at hj; rw [tv.weight_eq_zero_of_not_adj hj, zero_mul]

/-- Any node `k` with `w_{ik}^t > 0` has an outgoing arc at step `t` and lies in `P^t`. -/
lemma mem_principals_of_weight_pos {t : ℕ} {i k : V} (hw : 0 < tv.weight t i k) :
    k ∈ tv.principals t := by
  rw [mem_principals]; exact Set.nonempty_iff_ne_empty.mp ⟨i, (tv.adj_iff_weight_pos t i k).mpr hw⟩

lemma isRowSubstochastic_weight (t : ℕ) : (tv.weight t).IsRowSubstochastic :=
  ⟨tv.weight_nonneg t, tv.rowSum_weight_le_one t⟩

/-- Conditional failure probability `(1 - α_i^t) r_i + α_i^t ∑_{j ∈ δ_in^t(i)} w_{ij}^t x_j`
of node `i` at step `t` given configuration `x : V → Bool`. -/
noncomputable def condFailProb (t : ℕ) (x : V → Bool) (i : V) : ℝ :=
  (1 - tv.exposure t i) * tv.risk i +
    tv.exposure t i * ∑ j ∈ tv.inNeighborFinset t i, tv.weight t i j * failInd x j

lemma condFailProb_def (t : ℕ) (x : V → Bool) (i : V) :
    tv.condFailProb t x i = (1 - tv.exposure t i) * tv.risk i +
      tv.exposure t i * ∑ j ∈ tv.inNeighborFinset t i, tv.weight t i j * failInd x j := by rfl

lemma condFailProb_eq_sum_univ (t : ℕ) (x : V → Bool) (i : V) :
    tv.condFailProb t x i = (1 - tv.exposure t i) * tv.risk i +
      tv.exposure t i * ∑ j : V, tv.weight t i j * failInd x j := by
  rw [condFailProb_def, tv.sum_inNeighborFinset_weight_mul]

lemma condFailProb_nonneg (t : ℕ) (x : V → Bool) (i : V) : 0 ≤ tv.condFailProb t x i := by
  rw [condFailProb_eq_sum_univ]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (tv.exposure_le_one t i)) (tv.risk_nonneg i))
    (mul_nonneg (tv.exposure_nonneg t i)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (tv.weight_nonneg t i j) (failInd_nonneg x j)))

lemma condFailProb_le_one (t : ℕ) (x : V → Bool) (i : V) : tv.condFailProb t x i ≤ 1 := by
  rw [condFailProb_eq_sum_univ]
  have hw : ∑ j : V, tv.weight t i j * failInd x j ≤ 1 :=
    (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (failInd_le_one x j) (tv.weight_nonneg t i j)).trans
      (by simpa using tv.rowSum_weight_le_one t i)
  calc (1 - tv.exposure t i) * tv.risk i + tv.exposure t i * ∑ j : V, tv.weight t i j * failInd x j
      ≤ (1 - tv.exposure t i) * 1 + tv.exposure t i * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (tv.risk_le_one i) (sub_nonneg.mpr (tv.exposure_le_one t i)))
          (mul_le_mul_of_nonneg_left hw (tv.exposure_nonneg t i))
    _ = 1 := by ring

/-- Step-`t` Markov transition matrix `P_t(x, y) = P(X^{t+1} = y | X^t = x)` on `V → Bool`. -/
noncomputable def transitionMatrix (t : ℕ) : Matrix (V → Bool) (V → Bool) ℝ :=
  Matrix.of fun x y ↦ ∏ i : V, bernoulliMass (tv.condFailProb t x i) (y i)

lemma transitionMatrix_def (t : ℕ) : tv.transitionMatrix t =
    Matrix.of fun x y ↦ ∏ i : V, bernoulliMass (tv.condFailProb t x i) (y i) := by rfl
@[simp, grind =] lemma transitionMatrix_apply (t : ℕ) (x y : V → Bool) :
    tv.transitionMatrix t x y = ∏ i : V, bernoulliMass (tv.condFailProb t x i) (y i) := by rfl
@[simp, grind =] lemma toTimeVarying_condFailProb (net : ContractorNetwork V) (t : ℕ)
    (x : V → Bool) (i : V) : net.toTimeVarying.condFailProb t x i = net.condFailProb x i := by
  simp [condFailProb_eq_sum_univ, ContractorNetwork.condFailProb_eq_sum_univ]
@[simp, grind =] lemma toTimeVarying_transitionMatrix (net : ContractorNetwork V) (t : ℕ) :
    net.toTimeVarying.transitionMatrix t = net.transitionMatrix := by
  ext x y; simp [transitionMatrix_apply, ContractorNetwork.transitionMatrix_apply]

end BasicRoles

section PropagationProducts
open scoped Matrix.Norms.Operator
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Diagonal exposure matrix `A_t = diag(α^t)` at step `t`. -/
def exposureMatrix (tv : TimeVaryingContractorNetwork V) (t : ℕ) : Matrix V V ℝ :=
  Matrix.diagonal (tv.exposure t)
lemma exposureMatrix_def (tv : TimeVaryingContractorNetwork V) (t : ℕ) :
    tv.exposureMatrix t = Matrix.diagonal (tv.exposure t) := by rfl
@[simp, grind =] lemma exposureMatrix_apply_same (tv : TimeVaryingContractorNetwork V)
    (t : ℕ) (i : V) : tv.exposureMatrix t i i = tv.exposure t i :=
  Matrix.diagonal_apply_eq (tv.exposure t) i
lemma exposureMatrix_apply (tv : TimeVaryingContractorNetwork V) (t : ℕ) (i j : V) :
    tv.exposureMatrix t i j = if i = j then tv.exposure t i else 0 :=
  Matrix.diagonal_apply (tv.exposure t) i j

/-- One-step failure propagation matrix `M_t = A_t * W_t` at step `t`. -/
def propMatrix (tv : TimeVaryingContractorNetwork V) (t : ℕ) : Matrix V V ℝ :=
  tv.exposureMatrix t * tv.weight t
lemma propMatrix_def (tv : TimeVaryingContractorNetwork V) (t : ℕ) :
    tv.propMatrix t = tv.exposureMatrix t * tv.weight t := by rfl
@[simp, grind =] lemma propMatrix_apply (tv : TimeVaryingContractorNetwork V) (t : ℕ) (i j : V) :
    tv.propMatrix t i j = tv.exposure t i * tv.weight t i j := by
  rw [propMatrix_def, exposureMatrix_def, Matrix.diagonal_mul]
lemma propMatrix_nonneg (tv : TimeVaryingContractorNetwork V) (t : ℕ) (i j : V) :
    0 ≤ tv.propMatrix t i j := by
  rw [propMatrix_apply]; exact mul_nonneg (tv.exposure_nonneg t i) (tv.weight_nonneg t i j)

lemma isRowSubstochastic_propMatrix (tv : TimeVaryingContractorNetwork V) (t : ℕ) :
    (tv.propMatrix t).IsRowSubstochastic := by
  refine ⟨tv.propMatrix_nonneg t, fun i ↦ ?_⟩
  calc ∑ j : V, tv.propMatrix t i j
      = tv.exposure t i * ∑ j : V, tv.weight t i j := by
          simp_rw [propMatrix_apply, ← Finset.mul_sum]
    _ ≤ 1 * 1 := mul_le_mul (tv.exposure_le_one t i) (tv.rowSum_weight_le_one t i)
          (Finset.sum_nonneg fun j _ ↦ tv.weight_nonneg t i j) zero_le_one
    _ = 1 := one_mul 1

/-- The $\ell_\infty$-induced operator norm of `M_t = A_t * W_t` is at most `1`. -/
lemma norm_propMatrix_le_one (tv : TimeVaryingContractorNetwork V) (t : ℕ) :
    ‖tv.propMatrix t‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp <| by
    push_cast
    rw [show (∑ j : V, ‖tv.propMatrix t i j‖) = ∑ j : V, tv.propMatrix t i j from
      Finset.sum_congr rfl fun j _ ↦ Real.norm_of_nonneg (tv.propMatrix_nonneg t i j)]
    exact (tv.isRowSubstochastic_propMatrix t).rowSum_le_one i

/-- Ordered propagation matrix product `M_{t-1} * M_{t-2} * ⋯ * M_0`, with empty product `1`. -/
def propMatrixProd (tv : TimeVaryingContractorNetwork V) : ℕ → Matrix V V ℝ
  | 0 => 1
  | t + 1 => tv.propMatrix t * propMatrixProd tv t
@[simp, grind =] lemma propMatrixProd_zero (tv : TimeVaryingContractorNetwork V) :
    tv.propMatrixProd 0 = 1 := by rfl
@[simp, grind =] lemma propMatrixProd_succ (tv : TimeVaryingContractorNetwork V) (t : ℕ) :
    tv.propMatrixProd (t + 1) = tv.propMatrix t * tv.propMatrixProd t := by rfl
lemma isRowSubstochastic_propMatrixProd (tv : TimeVaryingContractorNetwork V) :
    ∀ t : ℕ, (tv.propMatrixProd t).IsRowSubstochastic
  | 0 => Matrix.isRowSubstochastic_one
  | t + 1 => (tv.isRowSubstochastic_propMatrix t).mul (isRowSubstochastic_propMatrixProd tv t)
lemma propMatrixProd_nonneg (tv : TimeVaryingContractorNetwork V) (t : ℕ) (i j : V) :
    0 ≤ tv.propMatrixProd t i j := (tv.isRowSubstochastic_propMatrixProd t).nonneg i j

@[simp, grind =] lemma toTimeVarying_exposureMatrix (net : ContractorNetwork V) (t : ℕ) :
    net.toTimeVarying.exposureMatrix t = net.exposureMatrix := by
  rw [exposureMatrix_def, ContractorNetwork.exposureMatrix_def,
    ContractorNetwork.toTimeVarying_exposure]
@[simp, grind =] lemma toTimeVarying_propMatrix (net : ContractorNetwork V) (t : ℕ) :
    net.toTimeVarying.propMatrix t = net.propMatrix := by
  rw [propMatrix_def, ContractorNetwork.propMatrix_def, toTimeVarying_exposureMatrix,
    ContractorNetwork.toTimeVarying_weight]
@[simp, grind =] lemma toTimeVarying_propMatrixProd (net : ContractorNetwork V) :
    ∀ t : ℕ, net.toTimeVarying.propMatrixProd t = net.propMatrix ^ t
  | 0 => (pow_zero _).symm
  | t + 1 => by
    rw [propMatrixProd_succ, toTimeVarying_propMatrix, toTimeVarying_propMatrixProd net t,
      pow_succ']

lemma condFailProb_eq_mulVec (tv : TimeVaryingContractorNetwork V) (t : ℕ) (x : V → Bool) :
    tv.condFailProb t x =
      (1 - tv.exposureMatrix t) *ᵥ tv.risk + (tv.exposureMatrix t * tv.weight t) *ᵥ failInd x := by
  ext i
  rw [Pi.add_apply, condFailProb_eq_sum_univ, Matrix.sub_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, exposureMatrix_def, Matrix.mulVec_diagonal,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct]; ring
end PropagationProducts

section ChainDynamics
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma isProbDist_transitionMatrix_row (tv : TimeVaryingContractorNetwork V)
    (t : ℕ) (x : V → Bool) : IsProbDist (tv.transitionMatrix t x) :=
  isProbDist_prod_bernoulliMass (tv.condFailProb_nonneg t x) (tv.condFailProb_le_one t x)
lemma isStochasticMatrix_transitionMatrix (tv : TimeVaryingContractorNetwork V) (t : ℕ) :
    IsStochasticMatrix (tv.transitionMatrix t) :=
  ⟨fun x y ↦ (tv.isProbDist_transitionMatrix_row t x).nonneg y,
   fun x ↦ (tv.isProbDist_transitionMatrix_row t x).sum_eq_one⟩

/-- Time-`t` state distribution `P(X^t = · | X^0 = x)` initialized deterministically at `x`. -/
noncomputable def stateDistFrom (tv : TimeVaryingContractorNetwork V)
    (x : V → Bool) : ℕ → (V → Bool) → ℝ
  | 0 => Pi.single x 1
  | t + 1 => stateDistFrom tv x t ᵥ* tv.transitionMatrix t
@[simp, grind =] lemma stateDistFrom_zero (tv : TimeVaryingContractorNetwork V) (x : V → Bool) :
    tv.stateDistFrom x 0 = Pi.single x 1 := by rfl
@[simp, grind =] lemma stateDistFrom_succ (tv : TimeVaryingContractorNetwork V)
    (x : V → Bool) (t : ℕ) :
    tv.stateDistFrom x (t + 1) = tv.stateDistFrom x t ᵥ* tv.transitionMatrix t := by rfl
lemma isProbDist_stateDistFrom (tv : TimeVaryingContractorNetwork V) (x : V → Bool) :
    ∀ t : ℕ, IsProbDist (tv.stateDistFrom x t)
  | 0 => isProbDist_pi_single x
  | t + 1 =>
    (tv.isStochasticMatrix_transitionMatrix t).vecMul_isProbDist (isProbDist_stateDistFrom tv x t)

/-- Time-`t` Markov transition kernel on `V → Bool` induced by `transitionMatrix t`. -/
noncomputable def transitionKernel (tv : TimeVaryingContractorNetwork V) (t : ℕ) :
    Kernel (V → Bool) (V → Bool) :=
  Kernel.ofPMF fun x ↦ (tv.isProbDist_transitionMatrix_row t x).toPMF
lemma transitionKernel_def (tv : TimeVaryingContractorNetwork V) (t : ℕ) :
    tv.transitionKernel t =
      Kernel.ofPMF fun x ↦ (tv.isProbDist_transitionMatrix_row t x).toPMF := by rfl
instance instIsMarkovKernelTransitionKernel (tv : TimeVaryingContractorNetwork V) (t : ℕ) :
    IsMarkovKernel (tv.transitionKernel t) := by unfold transitionKernel; infer_instance

/-- Canonical Ionescu–Tulcea path-space law on `ℕ → V → Bool` started from `X^0 = x`. -/
noncomputable def trajLaw (tv : TimeVaryingContractorNetwork V) (x : V → Bool) :
    Measure (ℕ → V → Bool) :=
  ProbabilityTheory.inhomMarkovChainLaw (PMF.pure x).toMeasure tv.transitionKernel
lemma trajLaw_def (tv : TimeVaryingContractorNetwork V) (x : V → Bool) :
    tv.trajLaw x =
      ProbabilityTheory.inhomMarkovChainLaw (PMF.pure x).toMeasure tv.transitionKernel := by rfl
instance instIsProbabilityMeasureTrajLaw (tv : TimeVaryingContractorNetwork V) (x : V → Bool) :
    IsProbabilityMeasure (tv.trajLaw x) := by rw [trajLaw_def]; infer_instance

/-- Identification of `ProbabilityTheory.inhomMarginal` with `tv.stateDistFrom x t`. -/
theorem inhomMarginal_eq_stateDistFrom (tv : TimeVaryingContractorNetwork V)
    (x : V → Bool) (t : ℕ) :
    ProbabilityTheory.inhomMarginal (PMF.pure x).toMeasure tv.transitionKernel t =
      (tv.isProbDist_stateDistFrom x t).toPMF.toMeasure := by
  induction t with
  | zero =>
    rw [ProbabilityTheory.inhomMarginal_zero]; congr 1; ext y
    rcases eq_or_ne y x with rfl | hne
    · simp [IsProbDist.toPMF_apply, stateDistFrom_zero]
    · simp [IsProbDist.toPMF_apply, stateDistFrom_zero, hne]
  | succ t ih =>
    rw [ProbabilityTheory.inhomMarginal_succ, ih, transitionKernel_def, ← PMF.toMeasure_bind]
    congr 1; ext y
    simp only [PMF.bind_apply, IsProbDist.toPMF_apply, stateDistFrom_succ, Matrix.vecMul,
      dotProduct, tsum_fintype]
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ ↦
      mul_nonneg ((tv.isProbDist_stateDistFrom x t).nonneg z)
        ((tv.isProbDist_transitionMatrix_row t z).nonneg y)]
    exact Finset.sum_congr rfl fun z _ ↦
      (ENNReal.ofReal_mul ((tv.isProbDist_stateDistFrom x t).nonneg z)).symm

/-- Pushing forward `trajLaw x` to time `t` yields `(tv.isProbDist_stateDistFrom x t).toPMF`. -/
theorem trajLaw_map_eval (tv : TimeVaryingContractorNetwork V) (x : V → Bool) (t : ℕ) :
    (tv.trajLaw x).map (fun ω ↦ ω t) = (tv.isProbDist_stateDistFrom x t).toPMF.toMeasure := by
  rw [trajLaw_def, ProbabilityTheory.inhomMarkovChainLaw_map_eval,
    tv.inhomMarginal_eq_stateDistFrom]

end ChainDynamics

/-! ### 2. Role Persistence, Uniform Exposure Bound, and Two-Step Contraction -/

section TwoStepContraction
variable {V : Type*} [Fintype V]

/-- Role-persistence predicate requiring `pureObligees (t + 1) = pureObligees t` for all `t ∈ ℕ`. -/
def HasInvariantPureObligees (tv : TimeVaryingContractorNetwork V) : Prop :=
  ∀ t : ℕ, tv.pureObligees (t + 1) = tv.pureObligees t
lemma hasInvariantPureObligees_def (tv : TimeVaryingContractorNetwork V) :
    tv.HasInvariantPureObligees = ∀ t : ℕ, tv.pureObligees (t + 1) = tv.pureObligees t := by rfl
@[simp, grind =] lemma hasInvariantPureObligees_iff {tv : TimeVaryingContractorNetwork V} :
    tv.HasInvariantPureObligees ↔ ∀ t : ℕ, tv.pureObligees (t + 1) = tv.pureObligees t := by rfl

/-- Equivalent formulation in terms of principal sets: `P^{t+1} = P^t` for all `t ∈ ℕ`. -/
lemma hasInvariantPureObligees_iff_principals (tv : TimeVaryingContractorNetwork V) :
    tv.HasInvariantPureObligees ↔ ∀ t : ℕ, tv.principals (t + 1) = tv.principals t := by
  simp [principals_def, compl_inj_iff]

lemma toTimeVarying_hasInvariantPureObligees (net : ContractorNetwork V) :
    net.toTimeVarying.HasInvariantPureObligees := fun _ ↦ rfl

/-- Uniform exposure bound requiring `ᾱ ∈ (0, 1)` with `exposure t i ≤ ᾱ`
for every non-pure-obligee node `i ∉ O^t` across all `t ∈ ℕ`. -/
def HasUniformExposureBound (tv : TimeVaryingContractorNetwork V) (αBar : ℝ) : Prop :=
  0 < αBar ∧ αBar < 1 ∧ ∀ t : ℕ, ∀ i : V, i ∉ tv.pureObligees t → tv.exposure t i ≤ αBar
lemma hasUniformExposureBound_def (tv : TimeVaryingContractorNetwork V) (αBar : ℝ) :
    tv.HasUniformExposureBound αBar = (0 < αBar ∧ αBar < 1 ∧
      ∀ t : ℕ, ∀ i : V, i ∉ tv.pureObligees t → tv.exposure t i ≤ αBar) := by rfl
@[simp, grind =] lemma hasUniformExposureBound_iff
    {tv : TimeVaryingContractorNetwork V} {αBar : ℝ} :
    tv.HasUniformExposureBound αBar ↔ 0 < αBar ∧ αBar < 1 ∧
      ∀ t : ℕ, ∀ i : V, i ∉ tv.pureObligees t → tv.exposure t i ≤ αBar := by rfl

/-- Every static `ContractorNetwork` admits a uniform principal exposure bound via
`toTimeVarying`. -/
lemma exists_hasUniformExposureBound_toTimeVarying (net : ContractorNetwork V) :
    ∃ αBar : ℝ, net.toTimeVarying.HasUniformExposureBound αBar := by
  classical
  let P : Finset V := Finset.univ.filter fun i ↦ net.IsPrincipal i
  by_cases hP : P.Nonempty
  · refine ⟨max (1 / 2) (P.sup' hP net.exposure),
      lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) ((Finset.sup'_lt_iff hP).mpr fun i hi ↦
        net.exposure_lt_one_of_isPrincipal (Finset.mem_filter.mp hi).2), fun _ i hi ↦ ?_⟩
    have hi' : net.IsPrincipal i := by simpa using hi
    exact (Finset.le_sup' net.exposure (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi'⟩)).trans
      (le_max_right _ _)
  · refine ⟨1 / 2, by norm_num, by norm_num, fun _ i hi ↦ ?_⟩
    have hi' : net.IsPrincipal i := by simpa using hi
    exact (hP ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi'⟩⟩).elim

section NormContraction
open scoped Matrix.Norms.Operator
variable [DecidableEq V]

/-- Row-sum bound for `A_{t+1} W_{t+1} A_t W_t`. -/
lemma rowSum_two_step_propMatrix_le (tv : TimeVaryingContractorNetwork V) {αBar : ℝ}
    (hInv : tv.HasInvariantPureObligees) (hBound : tv.HasUniformExposureBound αBar)
    (t : ℕ) (i : V) :
    ∑ j : V, (tv.exposureMatrix (t + 1) * tv.weight (t + 1) *
      (tv.exposureMatrix t * tv.weight t)) i j ≤ αBar := by
  change ∑ j : V, (tv.propMatrix (t + 1) * tv.propMatrix t) i j ≤ αBar
  have hstep1 : ∑ j : V, (tv.propMatrix (t + 1) * tv.propMatrix t) i j ≤
      ∑ k : V, tv.exposure t k * tv.weight (t + 1) i k := by
    calc ∑ j : V, (tv.propMatrix (t + 1) * tv.propMatrix t) i j
        = ∑ j : V, ∑ k : V, tv.exposure (t + 1) i * tv.weight (t + 1) i k *
            (tv.exposure t k * tv.weight t k j) := by simp_rw [Matrix.mul_apply, propMatrix_apply]
      _ = tv.exposure (t + 1) i * ∑ k : V, tv.exposure t k * tv.weight (t + 1) i k *
            ∑ j : V, tv.weight t k j := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ 1 * ∑ k : V, tv.exposure t k * tv.weight (t + 1) i k * 1 := by
          refine mul_le_mul (tv.exposure_le_one (t + 1) i) (Finset.sum_le_sum fun k _ ↦ ?_)
            (Finset.sum_nonneg fun k _ ↦ mul_nonneg
              (mul_nonneg (tv.exposure_nonneg t k) (tv.weight_nonneg (t + 1) i k))
              (Finset.sum_nonneg fun j _ ↦ tv.weight_nonneg t k j)) zero_le_one
          exact mul_le_mul_of_nonneg_left (tv.rowSum_weight_le_one t k)
            (mul_nonneg (tv.exposure_nonneg t k) (tv.weight_nonneg (t + 1) i k))
      _ = ∑ k : V, tv.exposure t k * tv.weight (t + 1) i k := by simp
  refine hstep1.trans ?_
  calc ∑ k : V, tv.exposure t k * tv.weight (t + 1) i k
      ≤ ∑ k : V, αBar * tv.weight (t + 1) i k := Finset.sum_le_sum fun k _ ↦ by
        rcases eq_or_lt_of_le (tv.weight_nonneg (t + 1) i k) with hw0 | hwpos
        · rw [← hw0, mul_zero, mul_zero]
        · have hk1 : k ∈ tv.principals (t + 1) := tv.mem_principals_of_weight_pos hwpos
          have hk0 : k ∉ tv.pureObligees t := by
            rwa [tv.hasInvariantPureObligees_iff_principals.mp hInv t] at hk1
          exact mul_le_mul_of_nonneg_right (hBound.2.2 t k hk0) hwpos.le
    _ = αBar * ∑ k : V, tv.weight (t + 1) i k := (Finset.mul_sum ..).symm
    _ ≤ αBar * 1 := mul_le_mul_of_nonneg_left (tv.rowSum_weight_le_one (t + 1) i) hBound.1.le
    _ = αBar := mul_one αBar

/-- Two-step operator-norm contraction at step `t`:
`‖A_{t+1} W_{t+1} A_t W_t‖_∞ ≤ ᾱ`. -/
theorem norm_two_step_propMatrix_le (tv : TimeVaryingContractorNetwork V) {αBar : ℝ}
    (hInv : tv.HasInvariantPureObligees) (hBound : tv.HasUniformExposureBound αBar) (t : ℕ) :
    ‖tv.exposureMatrix (t + 1) * tv.weight (t + 1) *
        (tv.exposureMatrix t * tv.weight t)‖ ≤ αBar := by
  let M := tv.exposureMatrix (t + 1) * tv.weight (t + 1) * (tv.exposureMatrix t * tv.weight t)
  have hM : M.IsRowSubstochastic :=
    (tv.isRowSubstochastic_propMatrix (t + 1)).mul (tv.isRowSubstochastic_propMatrix t)
  let αNN : ℝ≥0 := ⟨αBar, hBound.1.le⟩
  rw [Matrix.linfty_opNorm_def]
  change ((Finset.univ.sup fun i : V ↦ ∑ j : V, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤ (αNN : ℝ)
  exact NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp <| by
    push_cast
    rw [show (∑ j : V, ‖M i j‖) = ∑ j : V, M i j from
      Finset.sum_congr rfl fun j _ ↦ Real.norm_of_nonneg (hM.nonneg i j)]
    exact tv.rowSum_two_step_propMatrix_le hInv hBound t i)

/-- `t ↦ ‖A_{t+1} W_{t+1} A_t W_t‖_∞` is bounded above on every time-varying network. -/
lemma bddAbove_range_norm_two_step_propMatrix (tv : TimeVaryingContractorNetwork V) :
    BddAbove (Set.range fun t : ℕ ↦
      ‖tv.exposureMatrix (t + 1) * tv.weight (t + 1) * (tv.exposureMatrix t * tv.weight t)‖) := by
  refine ⟨1, ?_⟩; rintro _ ⟨t, rfl⟩
  change ‖tv.propMatrix (t + 1) * tv.propMatrix t‖ ≤ 1
  exact (Matrix.linfty_opNorm_mul _ _).trans <|
    (mul_le_mul (tv.norm_propMatrix_le_one (t + 1)) (tv.norm_propMatrix_le_one t)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Uniform two-step operator-norm contraction across all time steps:
`sup_{t ∈ ℕ} ‖A_{t+1} W_{t+1} A_t W_t‖_∞ ≤ ᾱ`. -/
theorem iSup_norm_two_step_propMatrix_le (tv : TimeVaryingContractorNetwork V) {αBar : ℝ}
    (hInv : tv.HasInvariantPureObligees) (hBound : tv.HasUniformExposureBound αBar) :
    (⨆ t : ℕ, ‖tv.exposureMatrix (t + 1) * tv.weight (t + 1) *
      (tv.exposureMatrix t * tv.weight t)‖) ≤ αBar :=
  ciSup_le (tv.norm_two_step_propMatrix_le hInv hBound)

/-- Strict uniform two-step contraction `< 1`. -/
theorem iSup_norm_two_step_propMatrix_lt_one (tv : TimeVaryingContractorNetwork V) {αBar : ℝ}
    (hInv : tv.HasInvariantPureObligees) (hBound : tv.HasUniformExposureBound αBar) :
    (⨆ t : ℕ, ‖tv.exposureMatrix (t + 1) * tv.weight (t + 1) *
      (tv.exposureMatrix t * tv.weight t)‖) < 1 :=
  (tv.iSup_norm_two_step_propMatrix_le hInv hBound).trans_lt hBound.2.1

/-- Submultiplicative ordered-product contraction `‖M_{t-1} ⋯ M_0‖_∞ ≤ ᾱ^{⌊t / 2⌋}`. -/
theorem norm_propMatrixProd_le_pow (tv : TimeVaryingContractorNetwork V) {αBar : ℝ}
    (hInv : tv.HasInvariantPureObligees) (hBound : tv.HasUniformExposureBound αBar) :
    ∀ t : ℕ, ‖tv.propMatrixProd t‖ ≤ αBar ^ (t / 2)
  | 0 => by
    rw [propMatrixProd_zero, Nat.zero_div, pow_zero]
    cases isEmpty_or_nonempty V with
    | inl _ => simp [Matrix.linfty_opNorm_def]
    | inr _ => exact norm_one.le
  | 1 => by
    rw [show (1 : ℕ) = 0 + 1 from rfl, propMatrixProd_succ, propMatrixProd_zero, mul_one,
      show (0 + 1) / 2 = 0 from rfl, pow_zero]
    exact tv.norm_propMatrix_le_one 0
  | t + 2 => by
    rw [Nat.add_div_right t (by positivity), pow_succ', propMatrixProd_succ, propMatrixProd_succ,
      ← Matrix.mul_assoc]
    exact (Matrix.linfty_opNorm_mul _ _).trans <| mul_le_mul
      (tv.norm_two_step_propMatrix_le hInv hBound t)
      (norm_propMatrixProd_le_pow tv hInv hBound t) (norm_nonneg _) hBound.1.le

end NormContraction
end TwoStepContraction

end TimeVaryingContractorNetwork

end Papers.arxiv_2511_05691
