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

public import Papers.arxiv_2511_05691.ProcessDefs

/-!
# Mean-Field Dynamics, Neumann Resolvent, Convergence Rate, and Risk Centrality

Mean-field analysis of node failure probabilities and structural risk centrality for surety
contractor networks (`arXiv:2511.05691v2`, §§3.1–3.2 and Appendix B.1).

## Main declarations

- `Papers.«arxiv-2511.05691».ContractorNetwork.meanFailProb_zero`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.meanFailProb_succ`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.meanFailProb_succ_mulVec`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.meanFailProb_eq_geom_sum`
- `Papers.«arxiv-2511.05691».ContractorNetwork.perronRoot_propMatrix_lt_one`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.isUnit_one_sub_propMatrix`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.hasSum_propMatrix_pow`
- `Papers.«arxiv-2511.05691».ContractorNetwork.limitMeanProb`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.tendsto_meanFailProb_vec`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.limitMeanProb_fixed_point`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.existsUnique_meanField_fixed_point`
- `Papers.«arxiv-2511.05691».ContractorNetwork.norm_meanFailProb_sub_limitMeanProb_le`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.meanFailProb_eq_limitMeanProb_of_isAcyclic`
- `Papers.«arxiv-2511.05691».ContractorNetwork.riskCentrality`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.average_limitMeanProb_eq_riskCentrality_dotProduct`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.lossCentrality`

## Source correspondence

- `parts/mean_field_analysis.tex` (`\label{sec:mean_field}`,
  `\label{sec:mean_failure_probabilities}`, `\label{lem:mean_field_recurrence}`,
  `\label{eq:mean_field_recurrence}`, `\label{eq:mean_field_limit}`,
  `\label{thm:inverse_fixed_point}`, `\label{eq:mean_field_fixed_point}`,
  `\label{eq:mean_field_solution}`, `\label{cor:neumann}`,
  `\label{thm:limiting_probabilities_rate_of_convergence}`, `\label{sec:page_rank}`,
  `\label{eqn:gar_x}`, `\label{def:page_rank}`, `\label{eq:network_page_rank}`, lines 1–152).
- `parts/app_mean_field_proofs.tex`
  (`\label{app:mean_field_proofs}`, `\label{sec:limit_mean_proofs}`, lines 1–120).

-/

public section

namespace Papers.arxiv_2511_05691

open Filter Finset Matrix
open scoped Topology NNReal

namespace ContractorNetwork

/-! ### 1. Mean-Field Recurrence and Finite-Step Unrolling -/

section MeanFieldRecurrence

variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

private lemma one_sub_exposureMatrix_eq_diagonal :
    (1 : Matrix V V ℝ) - net.exposureMatrix = Matrix.diagonal (fun k ↦ 1 - net.exposure k) := by
  rw [exposureMatrix_def, ← Matrix.diagonal_one, ← Matrix.diagonal_sub]

/-- At time `t = 0`, the marginal failure probability of node `i` equals `r_i`. -/
theorem meanFailProb_zero (i : V) : net.meanFailProb 0 i = net.risk i := by
  rw [meanFailProb_apply, stateDist_zero, initDist_def, sum_prod_bernoulliMass_mul_failInd]

@[simp]
lemma meanFailProb_zero_eq : net.meanFailProb 0 = net.risk := funext net.meanFailProb_zero

/-- Coordinatewise mean-field recurrence
`m_i^{t+1} = (1 - α_i) r_i + α_i ∑_{j ∈ δ_in(i)} w_{ij} m_j^t`. -/
theorem meanFailProb_succ (t : ℕ) (i : V) :
    net.meanFailProb (t + 1) i = (1 - net.exposure i) * net.risk i +
      net.exposure i * ∑ j ∈ net.inNeighborFinset i, net.weight i j * net.meanFailProb t j := by
  rw [meanFailProb_apply, stateDist_succ]
  simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]; rw [Finset.sum_comm]
  have hinner : ∀ x : V → Bool,
      ∑ y : V → Bool, net.stateDist t x * net.transitionMatrix x y * failInd y i =
        net.stateDist t x * net.condFailProb x i := fun x ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum, transitionMatrix_apply]
    rw [sum_prod_bernoulliMass_mul_failInd]
  simp_rw [hinner, condFailProb_def, mul_add, Finset.sum_add_distrib]
  have hconst : ∑ x : V → Bool, net.stateDist t x * ((1 - net.exposure i) * net.risk i) =
      (1 - net.exposure i) * net.risk i := by
    rw [← Finset.sum_mul, (net.isProbDist_stateDist t).sum_eq_one, one_mul]
  have hnet : ∑ x : V → Bool, net.stateDist t x *
        (net.exposure i * ∑ j ∈ net.inNeighborFinset i, net.weight i j * failInd x j) =
      net.exposure i * ∑ j ∈ net.inNeighborFinset i, net.weight i j * net.meanFailProb t j := by
    simp_rw [← mul_assoc, mul_comm (net.stateDist t _) (net.exposure i), mul_assoc,
      ← Finset.mul_sum]
    congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← mul_assoc, mul_comm (net.stateDist t _) (net.weight i j), mul_assoc,
      ← Finset.mul_sum, meanFailProb_apply]
  rw [hconst, hnet]

lemma meanFailProb_succ_eq_sum_univ (t : ℕ) (i : V) :
    net.meanFailProb (t + 1) i = (1 - net.exposure i) * net.risk i +
      net.exposure i * ∑ j : V, net.weight i j * net.meanFailProb t j := by
  rw [net.meanFailProb_succ t i, net.sum_inNeighborFinset_weight_mul]

/-- Matrix-vector mean-field recurrence `m^{t+1} = (I - A) r + (A * W) m^t`. -/
theorem meanFailProb_succ_mulVec (t : ℕ) :
    net.meanFailProb (t + 1) = (1 - net.exposureMatrix) *ᵥ net.risk +
      (net.exposureMatrix * net.weight) *ᵥ net.meanFailProb t := by
  ext i
  rw [Pi.add_apply, meanFailProb_succ_eq_sum_univ, Matrix.sub_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, exposureMatrix_def, Matrix.mulVec_diagonal, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct]; ring

lemma meanFailProb_succ_propMatrix (t : ℕ) :
    net.meanFailProb (t + 1) =
      (1 - net.exposureMatrix) *ᵥ net.risk + net.propMatrix *ᵥ net.meanFailProb t := by
  rw [propMatrix_def, net.meanFailProb_succ_mulVec t]

/-- Finite-step unrolling `m^t = (∑_{k < t} (A * W)^k) (I - A) r + (A * W)^t r`. -/
theorem meanFailProb_eq_geom_sum (t : ℕ) :
    net.meanFailProb t =
      (∑ k ∈ Finset.range t, net.propMatrix ^ k) *ᵥ ((1 - net.exposureMatrix) *ᵥ net.risk) +
        (net.propMatrix ^ t) *ᵥ net.risk := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [net.meanFailProb_succ_propMatrix t, ih]
    set b : V → ℝ := (1 - net.exposureMatrix) *ᵥ net.risk
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec b net.propMatrix _,
      Matrix.mulVec_mulVec net.risk net.propMatrix (net.propMatrix ^ t), ← pow_succ']
    have hsum : (∑ k ∈ Finset.range (t + 1), net.propMatrix ^ k) *ᵥ b =
        b + (net.propMatrix * ∑ k ∈ Finset.range t, net.propMatrix ^ k) *ᵥ b := by
      rw [Finset.sum_range_succ', pow_zero, Matrix.add_mulVec, Matrix.one_mulVec, add_comm]
      congr 1; rw [Matrix.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ pow_succ' net.propMatrix k
    rw [hsum, add_assoc]

end MeanFieldRecurrence

/-! ### 2. Perron Contraction and Neumann Resolvent Series -/

section NeumannResolvent

variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

/-- The Perron root (spectral radius) of `A * W` is strictly less than `1`. -/
theorem perronRoot_propMatrix_lt_one : net.propMatrix.perronRoot < 1 :=
  Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one
    net.isRowSubstochastic_propMatrix fun i ↦ ⟨2, Nat.two_pos, net.rowSum_propMatrix_sq_lt_one i⟩

/-- The matrix `I - A * W` is invertible (`IsUnit`). -/
theorem isUnit_one_sub_propMatrix : IsUnit (1 - net.exposureMatrix * net.weight) := by
  rw [← propMatrix_def]
  exact Matrix.isUnit_one_sub_of_perronRoot_lt_one net.perronRoot_propMatrix_lt_one

/-- The Neumann series `∑_{t=0}^∞ (A * W)^t` converges to `(I - A * W)⁻¹`. -/
theorem hasSum_propMatrix_pow :
    HasSum (fun t : ℕ ↦ (net.exposureMatrix * net.weight) ^ t)
      (1 - net.exposureMatrix * net.weight)⁻¹ := by
  simpa only [propMatrix_def] using
    Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one net.perronRoot_propMatrix_lt_one

lemma summable_propMatrix_pow : Summable (fun t : ℕ ↦ (net.exposureMatrix * net.weight) ^ t) :=
  net.hasSum_propMatrix_pow.summable

/-- Closed-form Neumann `tsum` representation `(I - A * W)⁻¹ = ∑' t, (A * W)^t`. -/
theorem inv_one_sub_propMatrix_eq_tsum :
    (1 - net.exposureMatrix * net.weight)⁻¹ = ∑' t : ℕ, (net.exposureMatrix * net.weight) ^ t :=
  net.hasSum_propMatrix_pow.tsum_eq.symm

/-- Every entry of `(I - A * W)⁻¹` is nonnegative. -/
theorem inv_one_sub_propMatrix_nonneg (i j : V) :
    0 ≤ (1 - net.exposureMatrix * net.weight)⁻¹ i j := by
  rw [← propMatrix_def]
  exact Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one
    net.propMatrix_nonneg net.perronRoot_propMatrix_lt_one i j

/-- Right-inverse identity `(I - A * W) * (I - A * W)⁻¹ = I` in terms of `propMatrix`. -/
theorem one_sub_propMatrix_mul_inv : (1 - net.propMatrix) * (1 - net.propMatrix)⁻¹ = 1 := by
  have hu : IsUnit (1 - net.propMatrix) := by
    rw [propMatrix_def]; exact net.isUnit_one_sub_propMatrix
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)

/-- Left-inverse identity `(I - A * W)⁻¹ * (I - A * W) = I` in terms of `propMatrix`. -/
theorem inv_mul_one_sub_propMatrix : (1 - net.propMatrix)⁻¹ * (1 - net.propMatrix) = 1 := by
  have hu : IsUnit (1 - net.propMatrix) := by
    rw [propMatrix_def]; exact net.isUnit_one_sub_propMatrix
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)

lemma one_le_inv_one_sub_propMatrix_diag (i : V) :
    1 ≤ (1 - net.exposureMatrix * net.weight)⁻¹ i i := by
  rw [← propMatrix_def]
  have hid := congrFun (congrFun net.one_sub_propMatrix_mul_inv i) i
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.one_apply_eq] at hid
  have hmul : 0 ≤ (net.propMatrix * (1 - net.propMatrix)⁻¹) i i := by
    rw [Matrix.mul_apply]
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (net.propMatrix_nonneg i k) ?_
    rw [propMatrix_def]; exact net.inv_one_sub_propMatrix_nonneg k i
  linarith

end NeumannResolvent

/-! ### 3. Limiting Failure Probabilities and Unique Fixed Point -/

private lemma continuous_sum_univ {V X : Type*} [Fintype V] [TopologicalSpace X]
    (f : V → X → ℝ) (hf : ∀ j, Continuous (f j)) : Continuous (fun x ↦ ∑ j : V, f j x) := by
  classical
  have h : ∀ s : Finset V, Continuous (fun x ↦ ∑ j ∈ s, f j x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert j s hjs ih =>
      simp only [Finset.sum_insert hjs]; exact continuous_add.comp ((hf j).prodMk ih)
  exact h Finset.univ

private lemma continuous_mulVec_const {V : Type*} [Fintype V] (v : V → ℝ) :
    Continuous (fun M : Matrix V V ℝ ↦ M *ᵥ v) :=
  continuous_pi fun i ↦
    continuous_sum_univ (fun (j : V) (M : Matrix V V ℝ) ↦ M i j * v j) fun j ↦
      continuous_mul.comp (((continuous_apply j).comp (continuous_apply i)).prodMk continuous_const)

section InverseFixedPoint

variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

/-- Closed-form limiting failure probability vector `m = (I - A * W)⁻¹ (I - A) r`. -/
@[irreducible] noncomputable def limitMeanProb : V → ℝ :=
  (1 - net.exposureMatrix * net.weight)⁻¹ *ᵥ ((1 - net.exposureMatrix) *ᵥ net.risk)

lemma limitMeanProb_def :
    net.limitMeanProb =
      (1 - net.exposureMatrix * net.weight)⁻¹ *ᵥ ((1 - net.exposureMatrix) *ᵥ net.risk) := by
  with_unfolding_all rfl

lemma limitMeanProb_eq_propMatrix :
    net.limitMeanProb = (1 - net.propMatrix)⁻¹ *ᵥ ((1 - net.exposureMatrix) *ᵥ net.risk) := by
  rw [limitMeanProb_def, propMatrix_def]

/-- The marginal failure probability vector `m^t` converges to `limitMeanProb` as `t → ∞`. -/
theorem tendsto_meanFailProb_vec : Tendsto net.meanFailProb atTop (𝓝 net.limitMeanProb) := by
  set b : V → ℝ := (1 - net.exposureMatrix) *ᵥ net.risk
  have hhas : HasSum (fun k : ℕ ↦ net.propMatrix ^ k) (1 - net.propMatrix)⁻¹ := by
    simpa only [← propMatrix_def] using net.hasSum_propMatrix_pow
  have h1 : Tendsto (fun t : ℕ ↦ (∑ k ∈ Finset.range t, net.propMatrix ^ k) *ᵥ b)
      atTop (𝓝 net.limitMeanProb) := by
    rw [net.limitMeanProb_eq_propMatrix]
    exact ((continuous_mulVec_const b).tendsto _).comp hhas.tendsto_sum_nat
  have hpow : Tendsto (fun t : ℕ ↦ net.propMatrix ^ t) atTop (𝓝 0) :=
    Matrix.tendsto_pow_atTop_zero_of_perronRoot_lt_one net.perronRoot_propMatrix_lt_one
  have h2 : Tendsto (fun t : ℕ ↦ (net.propMatrix ^ t) *ᵥ net.risk) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Matrix.zero_mulVec] using
      ((continuous_mulVec_const net.risk).tendsto (0 : Matrix V V ℝ)).comp hpow
  have hsum := h1.add h2; rw [add_zero] at hsum
  exact hsum.congr fun t ↦ (net.meanFailProb_eq_geom_sum t).symm

/-- Coordinatewise convergence `m_i^t → m_i` as `t → ∞` for every node `i : V`. -/
theorem tendsto_meanFailProb (i : V) :
    Tendsto (fun t : ℕ ↦ net.meanFailProb t i) atTop (𝓝 (net.limitMeanProb i)) :=
  (tendsto_pi_nhds.mp net.tendsto_meanFailProb_vec) i

/-- Expected global financial loss `E[L(X^t)]` converges to `βᵀ m` as `t → ∞`. -/
theorem tendsto_expectedLoss_limitMeanProb :
    Tendsto net.expectedLoss atTop (𝓝 (net.loss ⬝ᵥ net.limitMeanProb)) := by
  have hcont : Continuous (fun v : V → ℝ ↦ net.loss ⬝ᵥ v) :=
    continuous_sum_univ (fun (i : V) (v : V → ℝ) ↦ net.loss i * v i) fun i ↦
      continuous_mul.comp (continuous_const.prodMk (continuous_apply i))
  exact ((hcont.tendsto _).comp net.tendsto_meanFailProb_vec).congr fun t ↦
    (net.expectedLoss_eq_dotProduct_meanFailProb t).symm

/-- Matrix-vector fixed-point equation `m = (I - A) r + (A * W) m`. -/
theorem limitMeanProb_fixed_point_mulVec :
    net.limitMeanProb = (1 - net.exposureMatrix) *ᵥ net.risk +
      (net.exposureMatrix * net.weight) *ᵥ net.limitMeanProb := by
  rw [← propMatrix_def]
  have hsub : (1 - net.propMatrix) *ᵥ net.limitMeanProb = (1 - net.exposureMatrix) *ᵥ net.risk := by
    rw [net.limitMeanProb_eq_propMatrix, Matrix.mulVec_mulVec,
      net.one_sub_propMatrix_mul_inv, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hsub
  exact eq_add_of_sub_eq hsub

lemma limitMeanProb_fixed_point_sum_univ (i : V) :
    net.limitMeanProb i = (1 - net.exposure i) * net.risk i +
      net.exposure i * ∑ j : V, net.weight i j * net.limitMeanProb j := by
  have hi := congrFun net.limitMeanProb_fixed_point_mulVec i
  rw [Pi.add_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, exposureMatrix_def,
    Matrix.mulVec_diagonal, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at hi
  simp only [Matrix.mulVec, dotProduct] at hi; linarith

/-- Coordinatewise mean-field fixed-point equation
`m_i = (1 - α_i) r_i + α_i ∑_{j ∈ δ_in(i)} w_{ij} m_j`. -/
theorem limitMeanProb_fixed_point (i : V) :
    net.limitMeanProb i = (1 - net.exposure i) * net.risk i +
      net.exposure i * ∑ j ∈ net.inNeighborFinset i, net.weight i j * net.limitMeanProb j := by
  rw [net.limitMeanProb_fixed_point_sum_univ i, ← net.sum_inNeighborFinset_weight_mul]

/-- Any solution `v` to `v = (I - A) r + (A * W) v` equals `limitMeanProb`. -/
theorem eq_limitMeanProb_of_fixed_point {v : V → ℝ}
    (hv : v = (1 - net.exposureMatrix) *ᵥ net.risk + (net.exposureMatrix * net.weight) *ᵥ v) :
    v = net.limitMeanProb := by
  rw [← propMatrix_def] at hv
  have hsub : (1 - net.propMatrix) *ᵥ v = (1 - net.exposureMatrix) *ᵥ net.risk := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add]; exact hv
  calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
    _ = ((1 - net.propMatrix)⁻¹ * (1 - net.propMatrix)) *ᵥ v := by
          rw [net.inv_mul_one_sub_propMatrix]
    _ = (1 - net.propMatrix)⁻¹ *ᵥ ((1 - net.propMatrix) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = net.limitMeanProb := by rw [hsub, ← net.limitMeanProb_eq_propMatrix]

/-- Existence and uniqueness of the mean-field fixed point `v = (I - A) r + (A * W) v`. -/
theorem existsUnique_meanField_fixed_point :
    ∃! v : V → ℝ,
      v = (1 - net.exposureMatrix) *ᵥ net.risk + (net.exposureMatrix * net.weight) *ᵥ v :=
  ⟨net.limitMeanProb, net.limitMeanProb_fixed_point_mulVec,
    fun _ hv ↦ net.eq_limitMeanProb_of_fixed_point hv⟩

/-- Limiting failure probabilities are nonnegative (`0 ≤ m_i`). -/
theorem limitMeanProb_nonneg (i : V) : 0 ≤ net.limitMeanProb i :=
  ge_of_tendsto (net.tendsto_meanFailProb i)
    (Eventually.of_forall fun t ↦ net.meanFailProb_nonneg t i)

/-- Limiting failure probabilities are at most `1` (`m_i ≤ 1`). -/
theorem limitMeanProb_le_one (i : V) : net.limitMeanProb i ≤ 1 :=
  le_of_tendsto (net.tendsto_meanFailProb i)
    (Eventually.of_forall fun t ↦ net.meanFailProb_le_one t i)

/-- Every pure principal `i` experiences zero network propagation, so `m_i = r_i`. -/
theorem limitMeanProb_eq_risk_of_isPurePrincipal {i : V} (hi : net.IsPurePrincipal i) :
    net.limitMeanProb i = net.risk i := by
  rw [net.limitMeanProb_fixed_point i,
    net.exposure_eq_zero_of_purePrincipal i (net.isPurePrincipal_iff.mp hi)]; ring

/-- Every pure obligee `i` has limiting failure probability equal to the contract-weighted average
of its incoming principals' limiting failure probabilities. -/
theorem limitMeanProb_eq_sum_of_isPureObligee {i : V} (hi : net.IsPureObligee i) :
    net.limitMeanProb i = ∑ j ∈ net.inNeighborFinset i, net.weight i j * net.limitMeanProb j := by
  rw [net.limitMeanProb_fixed_point i,
    net.exposure_eq_one_of_pureObligee i (net.isPureObligee_iff.mp hi)]; ring

end InverseFixedPoint

/-! ### 4. Convergence Rate and Finite-Time Convergence on Acyclic Networks -/

section ConvergenceRate

open scoped Matrix.Norms.Operator

variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

/-- The `ℓ_∞`-induced operator norm of `I - A` is at most `1`. -/
theorem norm_one_sub_exposureMatrix_le_one : ‖(1 : Matrix V V ℝ) - net.exposureMatrix‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast Finset.sup_le fun i _ ↦ by
    have hsum : ∑ j : V, (‖((1 : Matrix V V ℝ) - net.exposureMatrix) i j‖₊ : ℝ) ≤ 1 := by
      rw [net.one_sub_exposureMatrix_eq_diagonal, Finset.sum_eq_single i]
      · rw [Matrix.diagonal_apply_eq, coe_nnNorm,
          Real.norm_of_nonneg (sub_nonneg.mpr (net.exposure_le_one i))]
        linarith [net.exposure_nonneg i]
      · intro j _ hji; rw [Matrix.diagonal_apply_ne _ hji.symm, nnNorm_zero, NNReal.coe_zero]
      · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
    exact_mod_cast hsum

private lemma sum_range_two_mul_div_two (f : ℕ → ℝ) :
    ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N), f (k / 2) = 2 * ∑ m ∈ Finset.range N, f m
  | 0 => by simp
  | N + 1 => by
    have h1 : (2 * N) / 2 = N := by omega
    have h2 : (2 * N + 1) / 2 = N := by omega
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul_div_two f N, h1, h2, Finset.sum_range_succ]; ring

/-- Quantitative `ℓ_∞` convergence rate of `m^t` to `m` for all `t ∈ ℕ`:
`‖m^t - m‖ ≤ (1 + 2 / (1 - ‖(A * W)^2‖)) * ‖r‖ * ‖(A * W)^2‖ ^ (t / 2)`. -/
theorem norm_meanFailProb_sub_limitMeanProb_le (t : ℕ) :
    ‖net.meanFailProb t - net.limitMeanProb‖ ≤
      (1 + 2 / (1 - ‖(net.exposureMatrix * net.weight) ^ 2‖)) * ‖net.risk‖ *
        ‖(net.exposureMatrix * net.weight) ^ 2‖ ^ (t / 2) := by
  set b : V → ℝ := (1 - net.exposureMatrix) *ᵥ net.risk
  set q : ℝ := ‖(net.exposureMatrix * net.weight) ^ 2‖
  set u : ℕ → V → ℝ := fun N ↦ (∑ k ∈ Finset.range (t + N), net.propMatrix ^ k) *ᵥ b
  have hq0 : 0 ≤ q := norm_nonneg _
  have hq1 : q < 1 := net.norm_propMatrix_sq_lt_one
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hhas : HasSum (fun k : ℕ ↦ net.propMatrix ^ k) (1 - net.propMatrix)⁻¹ := by
    simpa only [← propMatrix_def] using net.hasSum_propMatrix_pow
  have ht_add : Tendsto (fun N : ℕ ↦ t + N) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat t
  have hu_tendsto : Tendsto u atTop (𝓝 net.limitMeanProb) := by
    rw [net.limitMeanProb_eq_propMatrix]
    exact (((continuous_mulVec_const b).tendsto _).comp hhas.tendsto_sum_nat).comp ht_add
  have hnorm_tendsto :
      Tendsto (fun N : ℕ ↦ ‖net.meanFailProb t - u N‖)
        atTop (𝓝 ‖net.meanFailProb t - net.limitMeanProb‖) :=
    ((continuous_const.sub continuous_id).norm.tendsto _).comp hu_tendsto
  refine le_of_tendsto hnorm_tendsto (Eventually.of_forall fun N ↦ ?_)
  have hdiff : net.meanFailProb t - u N =
      (net.propMatrix ^ t) *ᵥ (net.risk - (∑ k ∈ Finset.range N, net.propMatrix ^ k) *ᵥ b) := by
    have hsplit : ∑ k ∈ Finset.range (t + N), net.propMatrix ^ k =
        (∑ k ∈ Finset.range t, net.propMatrix ^ k) +
          net.propMatrix ^ t * ∑ k ∈ Finset.range N, net.propMatrix ^ k := by
      rw [Finset.sum_range_add, Matrix.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ pow_add net.propMatrix t k
    dsimp only [u]
    rw [net.meanFailProb_eq_geom_sum t, hsplit, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      add_sub_add_left_eq_sub, ← Matrix.mulVec_sub]
  have hb_norm : ‖b‖ ≤ ‖net.risk‖ := by
    calc ‖(1 - net.exposureMatrix) *ᵥ net.risk‖
        ≤ ‖(1 : Matrix V V ℝ) - net.exposureMatrix‖ * ‖net.risk‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ 1 * ‖net.risk‖ :=
          mul_le_mul_of_nonneg_right net.norm_one_sub_exposureMatrix_le_one (norm_nonneg _)
      _ = ‖net.risk‖ := one_mul _
  have hsum_norm : ‖∑ k ∈ Finset.range N, net.propMatrix ^ k‖ ≤ 2 / (1 - q) := by
    calc ‖∑ k ∈ Finset.range N, net.propMatrix ^ k‖
        ≤ ∑ k ∈ Finset.range N, ‖net.propMatrix ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, q ^ (k / 2) := Finset.sum_le_sum fun k _ ↦ by
            simpa only [propMatrix_def] using net.norm_propMatrix_pow_le k
      _ ≤ ∑ k ∈ Finset.range (2 * N), q ^ (k / 2) := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega)) fun k _ _ ↦ pow_nonneg hq0 _
      _ = 2 * ∑ m ∈ Finset.range N, q ^ m := sum_range_two_mul_div_two (fun m ↦ q ^ m) N
      _ ≤ 2 / (1 - q) := by
          have hgeom : ∀ M : ℕ, (1 - q) * ∑ m ∈ Finset.range M, q ^ m = 1 - q ^ M := fun M ↦ by
            induction M with
            | zero => simp
            | succ M ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
          rw [le_div_iff₀ h1q]; nlinarith [hgeom N, pow_nonneg hq0 N]
  have hinner_norm :
      ‖net.risk - (∑ k ∈ Finset.range N, net.propMatrix ^ k) *ᵥ b‖ ≤
        (1 + 2 / (1 - q)) * ‖net.risk‖ := by
    calc ‖net.risk - (∑ k ∈ Finset.range N, net.propMatrix ^ k) *ᵥ b‖
        ≤ ‖net.risk‖ + ‖(∑ k ∈ Finset.range N, net.propMatrix ^ k) *ᵥ b‖ := norm_sub_le _ _
      _ ≤ ‖net.risk‖ + ‖∑ k ∈ Finset.range N, net.propMatrix ^ k‖ * ‖b‖ :=
          add_le_add_right (Matrix.linfty_opNorm_mulVec _ _) _
      _ ≤ ‖net.risk‖ + (2 / (1 - q)) * ‖net.risk‖ := add_le_add_right
          (mul_le_mul hsum_norm hb_norm (norm_nonneg _) (div_nonneg zero_le_two h1q.le)) _
      _ = (1 + 2 / (1 - q)) * ‖net.risk‖ := by ring
  have hpt : ‖net.propMatrix ^ t‖ ≤ q ^ (t / 2) := by
    simpa only [propMatrix_def] using net.norm_propMatrix_pow_le t
  rw [hdiff]
  calc ‖(net.propMatrix ^ t) *ᵥ (net.risk - (∑ k ∈ Finset.range N, net.propMatrix ^ k) *ᵥ b)‖
      ≤ ‖net.propMatrix ^ t‖ * ‖net.risk - (∑ k ∈ Finset.range N, net.propMatrix ^ k) *ᵥ b‖ :=
        Matrix.linfty_opNorm_mulVec _ _
    _ ≤ q ^ (t / 2) * ((1 + 2 / (1 - q)) * ‖net.risk‖) :=
        mul_le_mul hpt hinner_norm (norm_nonneg _) (pow_nonneg hq0 _)
    _ = (1 + 2 / (1 - q)) * ‖net.risk‖ * q ^ (t / 2) := by ring

end ConvergenceRate

section DagConvergence

variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

/-- On a directed acyclic contractor network, `(I - A * W)⁻¹` equals the finite sum
`∑_{k ≤ d} (A * W)^k` up to the maximum path length `d`. -/
theorem inv_one_sub_propMatrix_eq_sum_of_isAcyclic (hDAG : net.digraph.IsAcyclic) :
    (1 - net.exposureMatrix * net.weight)⁻¹ =
      ∑ k ∈ Finset.range (net.maxPathLength + 1), (net.exposureMatrix * net.weight) ^ k := by
  refine net.hasSum_propMatrix_pow.unique (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_)
  rw [Finset.mem_range, not_lt] at hk; rw [← propMatrix_def]
  exact net.propMatrix_pow_eq_zero_of_gt_maxPathLength hDAG (by omega)

private lemma meanFailProb_add_eq_limitMeanProb_of_eq {t : ℕ}
    (ht : net.meanFailProb t = net.limitMeanProb) :
    ∀ k : ℕ, net.meanFailProb (t + k) = net.limitMeanProb
  | 0 => ht
  | k + 1 => by
    rw [← Nat.add_assoc, net.meanFailProb_succ_mulVec (t + k),
      meanFailProb_add_eq_limitMeanProb_of_eq ht k, ← net.limitMeanProb_fixed_point_mulVec]

/-- On a directed acyclic contractor network, `m^t = m` for all `t ≥ net.maxPathLength`. -/
theorem meanFailProb_vec_eq_limitMeanProb_of_isAcyclic (hDAG : net.digraph.IsAcyclic)
    {t : ℕ} (ht : net.maxPathLength ≤ t) : net.meanFailProb t = net.limitMeanProb := by
  have hd : net.meanFailProb net.maxPathLength = net.limitMeanProb := by
    set d := net.maxPathLength
    set b : V → ℝ := (1 - net.exposureMatrix) *ᵥ net.risk
    have hterm : (net.propMatrix ^ d) *ᵥ net.risk = (net.propMatrix ^ d) *ᵥ b := by
      dsimp only [b]
      rw [Matrix.mulVec_mulVec, net.propMatrix_pow_maxPathLength_mul_one_sub_exposureMatrix hDAG]
    rw [net.meanFailProb_eq_geom_sum d, hterm, ← Matrix.add_mulVec, ← Finset.sum_range_succ,
      net.limitMeanProb_def, net.inv_one_sub_propMatrix_eq_sum_of_isAcyclic hDAG, ← propMatrix_def]
  rw [← Nat.add_sub_of_le ht]
  exact net.meanFailProb_add_eq_limitMeanProb_of_eq hd (t - net.maxPathLength)

/-- On a directed acyclic contractor network, `m_i^t = m_i` for every node `i` and all
`t ≥ net.maxPathLength`. -/
theorem meanFailProb_eq_limitMeanProb_of_isAcyclic (hDAG : net.digraph.IsAcyclic)
    {t : ℕ} (ht : net.maxPathLength ≤ t) (i : V) :
    net.meanFailProb t i = net.limitMeanProb i :=
  congrFun (net.meanFailProb_vec_eq_limitMeanProb_of_isAcyclic hDAG ht) i

end DagConvergence

/-! ### 5. Risk-Based Centrality and Average Risk Re-Weighting -/

section RiskCentrality

variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

/-- Risk-based centrality vector `uᵀ = (1ᵀ / n) (I - A * W)⁻¹ (I - A)`. -/
noncomputable def riskCentrality : V → ℝ :=
  ((fun _ : V ↦ (Fintype.card V : ℝ)⁻¹) ᵥ* (1 - net.exposureMatrix * net.weight)⁻¹) ᵥ*
    (1 - net.exposureMatrix)

lemma riskCentrality_def :
    net.riskCentrality =
      ((fun _ : V ↦ (Fintype.card V : ℝ)⁻¹) ᵥ* (1 - net.exposureMatrix * net.weight)⁻¹) ᵥ*
        (1 - net.exposureMatrix) := by rfl

lemma riskCentrality_apply (i : V) :
    net.riskCentrality i =
      (∑ j : V, (Fintype.card V : ℝ)⁻¹ * (1 - net.exposureMatrix * net.weight)⁻¹ j i) *
        (1 - net.exposure i) := by
  rw [riskCentrality_def, net.one_sub_exposureMatrix_eq_diagonal, Matrix.vecMul_diagonal]; rfl

/-- Average limiting failure probability re-weighted via risk-based centrality:
`n⁻¹ * ∑_{i ∈ V} m_i = u ⬝ᵥ r`. -/
theorem average_limitMeanProb_eq_riskCentrality_dotProduct :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, net.limitMeanProb i = net.riskCentrality ⬝ᵥ net.risk := by
  rw [riskCentrality_def, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec,
    ← limitMeanProb_def, dotProduct, ← Finset.mul_sum]

/-- Division form `(∑_{i ∈ V} m_i) / n = u ⬝ᵥ r` of average limiting failure probability. -/
theorem sum_limitMeanProb_div_card_eq_riskCentrality_dotProduct :
    (∑ i : V, net.limitMeanProb i) / (Fintype.card V : ℝ) = net.riskCentrality ⬝ᵥ net.risk := by
  rw [div_eq_inv_mul, net.average_limitMeanProb_eq_riskCentrality_dotProduct]

/-- Every node has nonnegative risk-based centrality (`0 ≤ u_i`). -/
theorem riskCentrality_nonneg (i : V) : 0 ≤ net.riskCentrality i := by
  rw [net.riskCentrality_apply i]
  exact mul_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (net.inv_one_sub_propMatrix_nonneg j i))
    (sub_nonneg.mpr (net.exposure_le_one i))

/-- Every pure obligee `i` (`α_i = 1`) has zero risk-based centrality (`u_i = 0`). -/
theorem riskCentrality_eq_zero_of_isPureObligee {i : V} (hi : net.IsPureObligee i) :
    net.riskCentrality i = 0 := by
  rw [net.riskCentrality_apply i,
    net.exposure_eq_one_of_pureObligee i (net.isPureObligee_iff.mp hi), sub_self, mul_zero]

/-- Every non-pure-obligee (`i ∈ N`) has strictly positive risk-based centrality (`0 < u_i`). -/
theorem riskCentrality_pos_of_isPrincipal {i : V} (hi : net.IsPrincipal i) :
    0 < net.riskCentrality i := by
  have : Nonempty V := ⟨i⟩
  have hinv_pos : 0 < (Fintype.card V : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hterm_pos : 0 < (Fintype.card V : ℝ)⁻¹ * (1 - net.exposureMatrix * net.weight)⁻¹ i i :=
    mul_pos hinv_pos (lt_of_lt_of_le zero_lt_one (net.one_le_inv_one_sub_propMatrix_diag i))
  have hsum_pos :
      0 < ∑ j : V, (Fintype.card V : ℝ)⁻¹ * (1 - net.exposureMatrix * net.weight)⁻¹ j i :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg hinv_pos.le (net.inv_one_sub_propMatrix_nonneg j i))
      ⟨i, Finset.mem_univ i, hterm_pos⟩
  rw [net.riskCentrality_apply i]
  exact mul_pos hsum_pos (sub_pos.mpr (net.exposure_lt_one_of_isPrincipal hi))

/-- A node has zero risk-based centrality if and only if it is a pure obligee. -/
theorem riskCentrality_eq_zero_iff {i : V} :
    net.riskCentrality i = 0 ↔ net.IsPureObligee i := by
  refine ⟨fun h0 ↦ ?_, net.riskCentrality_eq_zero_of_isPureObligee⟩
  by_contra hno
  exact (net.riskCentrality_pos_of_isPrincipal ((net.isPrincipal_def i).symm ▸ hno)).ne' h0

/-- On any nonempty contractor network, total risk-based centrality is strictly positive. -/
theorem sum_riskCentrality_pos [Nonempty V] : 0 < ∑ i : V, net.riskCentrality i := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hex : ∃ j : V, net.IsPrincipal j := by
    by_cases ho : net.IsPureObligee i₀
    · obtain ⟨j, hj⟩ := net.inNeighborSet_nonempty_of_isPureObligee ho
      exact ⟨j, net.isPrincipal_of_adj hj⟩
    · exact ⟨i₀, (net.isPrincipal_def i₀).symm ▸ ho⟩
  obtain ⟨j, hj⟩ := hex
  exact Finset.sum_pos' (fun i _ ↦ net.riskCentrality_nonneg i)
    ⟨j, Finset.mem_univ j, net.riskCentrality_pos_of_isPrincipal hj⟩

/-- Loss-weighted centrality vector `ũᵀ = βᵀ (I - A * W)⁻¹ (I - A)`. -/
noncomputable def lossCentrality : V → ℝ :=
  (net.loss ᵥ* (1 - net.exposureMatrix * net.weight)⁻¹) ᵥ* (1 - net.exposureMatrix)

lemma lossCentrality_def :
    net.lossCentrality =
      (net.loss ᵥ* (1 - net.exposureMatrix * net.weight)⁻¹) ᵥ* (1 - net.exposureMatrix) := by rfl

lemma lossCentrality_apply (i : V) :
    net.lossCentrality i =
      (∑ j : V, net.loss j * (1 - net.exposureMatrix * net.weight)⁻¹ j i) *
        (1 - net.exposure i) := by
  rw [lossCentrality_def, net.one_sub_exposureMatrix_eq_diagonal, Matrix.vecMul_diagonal]; rfl

/-- Steady-state expected global loss decomposes as `β ⬝ᵥ m = ũ ⬝ᵥ r`. -/
theorem loss_dotProduct_limitMeanProb_eq_lossCentrality_dotProduct :
    net.loss ⬝ᵥ net.limitMeanProb = net.lossCentrality ⬝ᵥ net.risk := by
  rw [lossCentrality_def, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec,
    ← limitMeanProb_def]

/-- Every node has nonnegative loss-weighted centrality (`0 ≤ ũ_i`). -/
theorem lossCentrality_nonneg (i : V) : 0 ≤ net.lossCentrality i := by
  rw [net.lossCentrality_apply i]
  exact mul_nonneg
    (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (net.loss_nonneg j) (net.inv_one_sub_propMatrix_nonneg j i))
    (sub_nonneg.mpr (net.exposure_le_one i))

/-- Every pure obligee `i` (`α_i = 1`) has zero loss-weighted centrality (`ũ_i = 0`). -/
theorem lossCentrality_eq_zero_of_isPureObligee {i : V} (hi : net.IsPureObligee i) :
    net.lossCentrality i = 0 := by
  rw [net.lossCentrality_apply i,
    net.exposure_eq_one_of_pureObligee i (net.isPureObligee_iff.mp hi), sub_self, mul_zero]

end RiskCentrality

end ContractorNetwork

end Papers.arxiv_2511_05691
