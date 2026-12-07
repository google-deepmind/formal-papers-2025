module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangcheng Zhang, Yige Hong, Weina Wang,
   "Projection-based Lyapunov method for fully heterogeneous weakly-coupled MDPs",
   arXiv:2502.06072 (v6), https://arxiv.org/abs/2502.06072v6. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Unichain
public import Papers.arxiv_2502_06072.ReindexTransport

import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Operator Norms, Uniform Mixing Series, and Finite-Product Doob Inequality

This module formalizes finite-dimensional vector and matrix operator norms, Assumption 1
(uniformly mixing aperiodic unichain single-armed Markov chains), Lemma `lem:cgamma` bounding
the geometrically weighted mixing series $\sum_{\ell=0}^\infty \max_i \|(P_i - \Xi_i)^\ell\|_\infty
\gamma^{-\ell} \le C_\tau$, and finite-product Doob $L^2$ maximal inequalities for independent
zero-mean bounded random variables.

## Main declarations

* `Papers.arxiv_2502_06072.vecL1Norm`, `Papers.arxiv_2502_06072.vecLInfNorm`,
  `Papers.arxiv_2502_06072.vecDot`, `Papers.arxiv_2502_06072.matLInfNorm`: finite-dimensional
  $\ell_1$, $\ell_\infty$, inner product, and operator $\infty$-norms.
* `Papers.arxiv_2502_06072.IsClosedClassAperiodic`,
  `Papers.arxiv_2502_06072.WCMDP.IsUniformlyMixingUnichain`: Assumption 1 on the induced
  single-armed Markov transition matrices $P_i$.
* `Papers.arxiv_2502_06072.gammaMix`, `Papers.arxiv_2502_06072.cTau`,
  `Papers.arxiv_2502_06072.WCMDP.tsum_max_matLInfNorm_pow_div_gamma_le`: Lemma `lem:cgamma`.
* `Papers.arxiv_2502_06072.prodPMF_expected_abs_sum_le`,
  `Papers.arxiv_2502_06072.prodPMF_expected_max_prefix_abs_sum_le`: $L^2$ and Doob maximal
  bounds on finite product probability spaces.

## Source correspondence

Corresponds to Assumption 1 in Section 4 and Appendix B.1 of `arXiv:2502.06072v6`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2502_06072

/-! ### 1. Finite Vector and Matrix Operator Norms -/

section Norms

variable {S : Type*} [Fintype S]

/-- Finite-dimensional $\ell_1$-norm $\|v\|_1 = \sum_{s \in S} |v(s)|$. -/
def vecL1Norm (v : S → ℝ) : ℝ :=
  ∑ s : S, |v s|

lemma vecL1Norm_def (v : S → ℝ) : vecL1Norm v = ∑ s : S, |v s| := rfl

lemma vecL1Norm_nonneg (v : S → ℝ) : 0 ≤ vecL1Norm v :=
  Finset.sum_nonneg fun s _ ↦ abs_nonneg (v s)

lemma vecL1Norm_sub_comm (u v : S → ℝ) : vecL1Norm (u - v) = vecL1Norm (v - u) :=
  Finset.sum_congr rfl fun s _ ↦ abs_sub_comm (u s) (v s)

/-- Finite-dimensional $\ell_\infty$-norm $\|v\|_\infty = \max_{s \in S} |v(s)|$. -/
noncomputable def vecLInfNorm (v : S → ℝ) : ℝ :=
  (((Finset.univ : Finset S).sup fun s ↦ ‖v s‖₊ : ℝ≥0) : ℝ)

lemma vecLInfNorm_nonneg (v : S → ℝ) : 0 ≤ vecLInfNorm v :=
  NNReal.coe_nonneg _

lemma abs_apply_le_vecLInfNorm (v : S → ℝ) (s : S) : |v s| ≤ vecLInfNorm v :=
  NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun s' ↦ ‖v s'‖₊) (Finset.mem_univ s))

lemma vecLInfNorm_le {v : S → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ s : S, |v s| ≤ B) :
    vecLInfNorm v ≤ B := by
  rw [vecLInfNorm, ← NNReal.coe_mk B hB, NNReal.coe_le_coe]
  refine Finset.sup_le fun s _ ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_mk]
  exact h s

/-- Finite-dimensional inner product $\langle u, v \rangle = \sum_{s \in S} u(s) v(s)$. -/
def vecDot (u v : S → ℝ) : ℝ :=
  ∑ s : S, u s * v s

lemma vecDot_def (u v : S → ℝ) : vecDot u v = ∑ s : S, u s * v s := rfl

lemma abs_vecDot_le (u v : S → ℝ) : |vecDot u v| ≤ vecL1Norm u * vecLInfNorm v := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ s : S, |u s * v s|
        ≤ ∑ s : S, |u s| * vecLInfNorm v := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_apply_le_vecLInfNorm v s) (abs_nonneg (u s))
    _ = vecL1Norm u * vecLInfNorm v := by rw [← Finset.sum_mul, vecL1Norm_def]

/-- Operator $\infty$-norm $\|A\|_\infty = \max_{s \in S} \sum_{s' \in S} |A(s, s')|$. -/
noncomputable def matLInfNorm (A : Matrix S S ℝ) : ℝ :=
  (((Finset.univ : Finset S).sup fun s ↦ ‖∑ s' : S, |A s s'|‖₊ : ℝ≥0) : ℝ)

lemma matLInfNorm_nonneg (A : Matrix S S ℝ) : 0 ≤ matLInfNorm A :=
  NNReal.coe_nonneg _

lemma sum_abs_row_le_matLInfNorm (A : Matrix S S ℝ) (s : S) :
    ∑ s' : S, |A s s'| ≤ matLInfNorm A := by
  have hnonneg : 0 ≤ ∑ s' : S, |A s s'| := Finset.sum_nonneg fun s' _ ↦ abs_nonneg (A s s')
  have hle := Finset.le_sup (f := fun s₀ : S ↦ ‖∑ s' : S, |A s₀ s'|‖₊) (Finset.mem_univ s)
  have hcoe := NNReal.coe_le_coe.mpr hle
  simpa [matLInfNorm, abs_of_nonneg hnonneg] using hcoe

lemma matLInfNorm_le {A : Matrix S S ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ s : S, ∑ s' : S, |A s s'| ≤ B) :
    matLInfNorm A ≤ B := by
  rw [matLInfNorm, ← NNReal.coe_mk B hB, NNReal.coe_le_coe]
  refine Finset.sup_le fun s _ ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_mk]
  simpa [abs_of_nonneg (Finset.sum_nonneg fun s' _ ↦ abs_nonneg (A s s'))] using h s

lemma matLInfNorm_one_le [DecidableEq S] : matLInfNorm (1 : Matrix S S ℝ) ≤ 1 := by
  refine matLInfNorm_le zero_le_one fun s ↦ ?_
  rw [Finset.sum_eq_single s]
  · simp
  · intro s' _ hs'; simp [hs'.symm]
  · intro h; exact absurd (Finset.mem_univ s) h

lemma matLInfNorm_mul_le (A B : Matrix S S ℝ) :
    matLInfNorm (A * B) ≤ matLInfNorm A * matLInfNorm B := by
  refine matLInfNorm_le (mul_nonneg (matLInfNorm_nonneg A) (matLInfNorm_nonneg B)) fun s ↦ ?_
  calc
    ∑ s'' : S, |(A * B) s s''|
        = ∑ s'' : S, |∑ s' : S, A s s' * B s' s''| := by
          simp_rw [Matrix.mul_apply]
    _ ≤ ∑ s'' : S, ∑ s' : S, |A s s'| * |B s' s''| := by
          refine Finset.sum_le_sum fun s'' _ ↦ ?_
          simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun s' ↦ A s s' * B s' s'') _
    _ = ∑ s' : S, |A s s'| * ∑ s'' : S, |B s' s''| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s' _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ s' : S, |A s s'| * matLInfNorm B := by
          refine Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (sum_abs_row_le_matLInfNorm B s') (abs_nonneg (A s s'))
    _ = (∑ s' : S, |A s s'|) * matLInfNorm B := (Finset.sum_mul _ _ _).symm
    _ ≤ matLInfNorm A * matLInfNorm B :=
          mul_le_mul_of_nonneg_right (sum_abs_row_le_matLInfNorm A s) (matLInfNorm_nonneg B)

lemma matLInfNorm_pow_le [DecidableEq S] (A : Matrix S S ℝ) (n : ℕ) :
    matLInfNorm (A ^ n) ≤ (matLInfNorm A) ^ n := by
  induction n with
  | zero => simp [matLInfNorm_one_le]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (matLInfNorm_mul_le (A ^ n) A).trans
      (mul_le_mul_of_nonneg_right ih (matLInfNorm_nonneg A))

lemma vecL1Norm_vecMul_le (v : S → ℝ) (A : Matrix S S ℝ) :
    vecL1Norm (v ᵥ* A) ≤ vecL1Norm v * matLInfNorm A := by
  calc
    vecL1Norm (v ᵥ* A)
        = ∑ s' : S, |∑ s : S, v s * A s s'| := rfl
    _ ≤ ∑ s' : S, ∑ s : S, |v s| * |A s s'| := by
          refine Finset.sum_le_sum fun s' _ ↦ ?_
          simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun s ↦ v s * A s s') _
    _ = ∑ s : S, |v s| * ∑ s' : S, |A s s'| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ s : S, |v s| * matLInfNorm A :=
          Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (sum_abs_row_le_matLInfNorm A s) (abs_nonneg (v s))
    _ = vecL1Norm v * matLInfNorm A := (Finset.sum_mul _ _ _).symm

lemma vecMul_constRow_eq_zero {v : S → ℝ} (hv : ∑ s : S, v s = 0) (μ : S → ℝ) :
    v ᵥ* (Matrix.of fun _ s' ↦ μ s') = 0 := by
  ext s'
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, ← Finset.sum_mul, hv, zero_mul,
    Pi.zero_apply]

lemma sum_vecMul_eq_of_isStochasticMatrix {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (v : S → ℝ) :
    ∑ s' : S, (v ᵥ* P) s' = ∑ s : S, v s := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.mul_sum, hP.row_sum s, mul_one]

lemma vecMul_sub_statMatrix_pow [DecidableEq S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (μ : S → ℝ) {v : S → ℝ} (hv : ∑ s : S, v s = 0) (ℓ : ℕ) :
    v ᵥ* (P - Matrix.of fun _ s' ↦ μ s') ^ ℓ = v ᵥ* P ^ ℓ := by
  set Xi : Matrix S S ℝ := Matrix.of fun _ s' ↦ μ s'
  have hsum : ∀ k : ℕ, ∑ s : S, (v ᵥ* (P - Xi) ^ k) s = 0 := by
    intro k
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul, Matrix.vecMul_sub, vecMul_constRow_eq_zero ih,
        sub_zero]
      exact (sum_vecMul_eq_of_isStochasticMatrix hP _).trans ih
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [pow_succ, pow_succ, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      Matrix.vecMul_sub, vecMul_constRow_eq_zero (hsum ℓ), sub_zero, ih]

lemma sub_statMatrix_pow_succ [DecidableEq S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {μ : S → ℝ} (hprob : IsProbDist μ) (hstat : IsStationaryMeasure P μ) (ℓ : ℕ) :
    (P - Matrix.of fun _ s' ↦ μ s') ^ (ℓ + 1) = P ^ (ℓ + 1) - Matrix.of fun _ s' ↦ μ s' := by
  set Xi : Matrix S S ℝ := Matrix.of fun _ s' ↦ μ s'
  have hPXi : P * Xi = Xi := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [Xi, Matrix.of_apply, ← Finset.sum_mul, hP.row_sum i, one_mul]
  have hXiP : Xi * P = Xi := by
    ext i j
    rw [Matrix.mul_apply]
    simpa [Xi, Matrix.vecMul, dotProduct] using congrFun hstat j
  have hXiXi : Xi * Xi = Xi := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [Xi, Matrix.of_apply, ← Finset.sum_mul, hprob.sum_eq_one, one_mul]
  have hpowPXi : ∀ k : ℕ, P ^ (k + 1) * Xi = Xi := by
    intro k
    induction k with
    | zero => simpa using hPXi
    | succ k ihk => rw [pow_succ, Matrix.mul_assoc, hPXi, ihk]
  induction ℓ with
  | zero => simp [Xi]
  | succ ℓ ih =>
    rw [pow_succ, ih, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hpowPXi ℓ, hXiP, hXiXi,
      ← pow_succ]
    ext i j
    simp only [Matrix.sub_apply]
    ring

lemma matLInfNorm_sub_statMatrix_pow_le [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {μ : S → ℝ} (hprob : IsProbDist μ)
    (hstat : IsStationaryMeasure P μ) (ℓ : ℕ) :
    matLInfNorm ((P - Matrix.of fun _ s' ↦ μ s') ^ ℓ) ≤ 2 := by
  rcases ℓ with _ | ℓ
  · rw [pow_zero]
    exact matLInfNorm_one_le.trans (by norm_num)
  · rw [sub_statMatrix_pow_succ hP hprob hstat ℓ]
    refine matLInfNorm_le (by norm_num) fun s ↦ ?_
    have hpow := hP.pow (ℓ + 1)
    let Xi : Matrix S S ℝ := Matrix.of fun _ u ↦ μ u
    calc
      ∑ s' : S, |(P ^ (ℓ + 1) - Xi) s s'|
          = ∑ s' : S, |(P ^ (ℓ + 1)) s s' - μ s'| := by
              simp only [Matrix.sub_apply, Xi, Matrix.of_apply]
      _ ≤ ∑ s' : S, ((P ^ (ℓ + 1)) s s' + μ s') := by
            refine Finset.sum_le_sum fun s' _ ↦ ?_
            exact (abs_sub _ _).trans_eq (by
              rw [abs_of_nonneg (hpow.nonneg s s'), abs_of_nonneg (hprob.nonneg s')])
      _ = (∑ s' : S, (P ^ (ℓ + 1)) s s') + ∑ s' : S, μ s' := Finset.sum_add_distrib
      _ = 2 := by rw [hpow.row_sum s, hprob.sum_eq_one]; norm_num

end Norms

/-! ### 2. Assumption 1 (`IsUniformlyMixingUnichain`) and Lemma `lem:cgamma` -/

section MixingAndCGamma

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

/-- Closed-class aperiodicity for a unichain transition matrix `P`: every state in the unique
closed communicating class has positive return probabilities for all sufficiently large steps. -/
def IsClosedClassAperiodic (P : Matrix S S ℝ) (hP : P.IsUnichain) : Prop :=
  ∀ x ∈ hP.uniqueClosedClass, ∃ N₀ : ℕ, ∀ k : ℕ, N₀ ≤ k → 0 < (P ^ k) x x

/-- Assumption 1 (`ass:unichain`): for every arm `i`, the single-armed transition matrix $P_i$
under $\bar{\pi}_i^*$ is an aperiodic unichain with mixing time $t_{\mathrm{mix}, i} \le \tau$
for a positive integer $\tau \ge 1$. -/
structure WCMDP.IsUniformlyMixingUnichain (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) : Prop where
  tau_pos : 1 ≤ τ
  unichain : ∀ i : Fin N, (M.armTransitionMatrix y hy i).IsUnichain
  aperiodic : ∀ i : Fin N, IsClosedClassAperiodic (M.armTransitionMatrix y hy i) (unichain i)
  mixingTime_le : ∀ i : Fin N,
    (M.armTransitionMatrix y hy i).mixingTime (WCMDP.armStationaryDist y i)
      (1 / (2 * Real.exp 1)) ≤ τ

/-- Geometric contraction factor $\gamma = \exp(-1 / (2\tau))$ in Lemma `lem:cgamma`. -/
noncomputable def gammaMix (τ : ℕ) : ℝ :=
  Real.exp (- (1 : ℝ) / (2 * (τ : ℝ)))

lemma gammaMix_def (τ : ℕ) : gammaMix τ = Real.exp (- (1 : ℝ) / (2 * (τ : ℝ))) := rfl

lemma gammaMix_pos (τ : ℕ) : 0 < gammaMix τ :=
  Real.exp_pos _

lemma gammaMix_lt_one {τ : ℕ} (hτ : 1 ≤ τ) : gammaMix τ < 1 := by
  rw [gammaMix, Real.exp_lt_one_iff]
  have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

/-- Mixing-series constant $C_\tau = \frac{4e}{1 - 1/\sqrt{e}} \tau$ in Lemma `lem:cgamma`. -/
noncomputable def cTau (τ : ℕ) : ℝ :=
  (4 * Real.exp 1 / (1 - 1 / Real.sqrt (Real.exp 1))) * (τ : ℝ)

lemma cTau_def (τ : ℕ) :
    cTau τ = (4 * Real.exp 1 / (1 - 1 / Real.sqrt (Real.exp 1))) * (τ : ℝ) := rfl

private lemma one_sub_inv_sqrt_exp_pos : 0 < 1 - 1 / Real.sqrt (Real.exp 1) := by
  have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hsqrt : 1 < Real.sqrt (Real.exp 1) := Real.lt_sqrt_of_sq_lt (by simp [h1])
  have hinv : 1 / Real.sqrt (Real.exp 1) < 1 := div_lt_one (by positivity) |>.mpr hsqrt
  linarith

lemma cTau_pos {τ : ℕ} (hτ : 1 ≤ τ) : 0 < cTau τ := by
  rw [cTau]
  have h1 : 0 < 4 * Real.exp 1 := mul_pos (by norm_num) (Real.exp_pos 1)
  have h2 := one_sub_inv_sqrt_exp_pos
  have h3 : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  positivity

lemma WCMDP.isStochasticMatrix_armTransitionMatrix (M : WCMDP S A N K)
    (y : Fin N → S → A → ℝ) (hy : M.IsLPFeasible y) (i : Fin N) :
    IsStochasticMatrix (M.armTransitionMatrix y hy i) :=
  ⟨M.armTransitionMatrix_nonneg y hy i, M.sum_armTransitionMatrix_eq_one y hy i⟩

lemma isProbDist_armStationaryDist
    (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) (hy : M.IsLPFeasible y) (i : Fin N) :
    IsProbDist (WCMDP.armStationaryDist y i) :=
  ⟨WCMDP.armStationaryDist_nonneg hy.nonneg i, WCMDP.sum_armStationaryDist_eq_one hy.sum_eq_one i⟩

lemma WCMDP.isStationaryMeasure_armTransitionMatrix (M : WCMDP S A N K)
    (y : Fin N → S → A → ℝ) (hy : M.IsLPFeasible y) (i : Fin N) :
    IsStationaryMeasure (M.armTransitionMatrix y hy i) (WCMDP.armStationaryDist y i) := by
  ext s'
  exact M.sum_armStationaryDist_mul_armTransitionMatrix y hy i s'

private lemma tendsto_maxTvDist_of_closedClassAperiodic {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (hAp : IsClosedClassAperiodic P hP) :
    Tendsto (P.maxTvDist hP.stationary) atTop (𝓝 0) := by
  have : Nonempty S := hP.nonempty
  have hentry (i j : S) : Tendsto (fun t : ℕ ↦ (P ^ t) i j) atTop (𝓝 (hP.stationary j)) :=
    hP.tendsto_pow_of_isAperiodic_on_closedClass hAp i j
  rw [Metric.tendsto_atTop]; intro ε hε
  have hpick (i : S) : ∃ N₀ : ℕ, ∀ t ≥ N₀, tvDistVec ((P ^ t) i) hP.stationary < ε := by
    have hrow : Tendsto (fun t : ℕ ↦ tvDistVec ((P ^ t) i) hP.stationary) atTop (𝓝 0) := by
      have hsum : Tendsto (fun t : ℕ ↦ ∑ j : S, |(P ^ t) i j - hP.stationary j|)
          atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun j _ ↦
          ((hentry i j).sub (tendsto_const_nhds (x := hP.stationary j))).abs
      simpa [tvDistVec_apply] using hsum.const_mul (1 / 2 : ℝ)
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hrow) ε hε
    exact ⟨N₀, fun t ht ↦ by
      simpa [Real.dist_eq, abs_of_nonneg (tvDistVec_nonneg _ _)] using hN₀ t ht⟩
  choose N₀ hN₀ using hpick
  refine ⟨Finset.univ.sup N₀, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Matrix.maxTvDist_nonneg P hP.stationary t),
    Matrix.maxTvDist_eq_sup']
  exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦
    hN₀ i t ((Finset.le_sup (f := N₀) (Finset.mem_univ i)).trans ht)

lemma WCMDP.matLInfNorm_pow_sub_statMatrix_tau_le (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ) (i : Fin N) :
    matLInfNorm ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ τ) ≤
      Real.exp (-1) := by
  set P := M.armTransitionMatrix y hy i
  set μ := WCMDP.armStationaryDist y i
  have hStoch := M.isStochasticMatrix_armTransitionMatrix y hy i
  have hProb := isProbDist_armStationaryDist M y hy i
  have hStat := M.isStationaryMeasure_armTransitionMatrix y hy i
  have hU := hAss.unichain i
  have hμ_eq : μ = hU.stationary := hU.eq_stationary hProb hStat
  have hε : (0 : ℝ) < 1 / (2 * Real.exp 1) :=
    div_pos one_pos (mul_pos (by norm_num) (Real.exp_pos 1))
  have hex : ∃ t : ℕ, P.maxTvDist μ t ≤ 1 / (2 * Real.exp 1) := by
    have hlim := tendsto_maxTvDist_of_closedClassAperiodic hU (hAss.aperiodic i)
    rw [← hμ_eq] at hlim
    obtain ⟨t, ht⟩ := (Metric.tendsto_atTop.mp hlim) (1 / (2 * Real.exp 1)) hε
    exact ⟨t, by
      have ht' := ht t le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Matrix.maxTvDist_nonneg P μ t)] at ht'
      exact ht'.le⟩
  have hmix : P.maxTvDist μ τ ≤ 1 / (2 * Real.exp 1) := by
    have hanti := Matrix.maxTvDist_antitone hStoch hStat (hAss.mixingTime_le i)
    exact hanti.trans (Matrix.maxTvDist_mixingTime_le hex)
  obtain ⟨τ', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hAss.tau_pos)
  let Xi : Matrix S S ℝ := Matrix.of fun _ s' ↦ μ s'
  have hstat_eq : WCMDP.armStatMatrix y i = Xi := rfl
  rw [hstat_eq, sub_statMatrix_pow_succ hStoch hProb hStat τ']
  refine matLInfNorm_le (Real.exp_pos _).le fun s ↦ ?_
  have : Nonempty S := hU.nonempty
  have hrow : tvDistVec ((P ^ (τ' + 1)) s) μ ≤ P.maxTvDist μ (τ' + 1) := by
    rw [Matrix.maxTvDist_eq_sup']
    exact Finset.le_sup' (fun x : S ↦ tvDistVec ((P ^ (τ' + 1)) x) μ) (Finset.mem_univ s)
  have hsum : ∑ s' : S, |(P ^ (τ' + 1) - Xi) s s'| =
      2 * tvDistVec ((P ^ (τ' + 1)) s) μ := by
    rw [tvDistVec_apply]
    simp only [Matrix.sub_apply, Xi, Matrix.of_apply]
    ring
  rw [hsum]
  calc
    2 * tvDistVec ((P ^ (τ' + 1)) s) μ
        ≤ 2 * (1 / (2 * Real.exp 1)) := by linarith
    _ = Real.exp (-1) := by rw [Real.exp_neg]; ring

private lemma exp_neg_le_linear_half {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    Real.exp (-a) ≤ 1 - (1 - 1 / Real.sqrt (Real.exp 1)) * a := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(1 / 2 : ℝ)))
    (show (0 : ℝ) ≤ 1 - 2 * a by linarith) (show (0 : ℝ) ≤ 2 * a by linarith)
    (by ring)
  have harg : (1 - 2 * a) * (0 : ℝ) + (2 * a) * (-(1 / 2 : ℝ)) = -a := by ring
  have hsqrt : Real.exp (-(1 / 2 : ℝ)) = 1 / Real.sqrt (Real.exp 1) := by
    rw [eq_comm, one_div, Real.exp_neg, inv_inj,
      Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos 1).le (Real.exp_pos _).le, ← Real.exp_add]
    norm_num
  simp only [smul_eq_mul, Real.exp_zero, mul_one, hsqrt] at hconv
  rw [harg] at hconv
  have hpos := one_sub_inv_sqrt_exp_pos
  have hid : (1 - 2 * a) + 2 * a * (1 / Real.sqrt (Real.exp 1)) =
      1 - 2 * (a * (1 - 1 / Real.sqrt (Real.exp 1))) := by ring
  have hnn : 0 ≤ a * (1 - 1 / Real.sqrt (Real.exp 1)) := mul_nonneg ha0 hpos.le
  linarith

/-- **Lemma `lem:cgamma` (mixing series bound)**:
Under Assumption 1,
$$\sum_{\ell=0}^{\infty} \max_{i \in [N]} \frac{\|(P_i - \Xi_i)^\ell\|_\infty}{\gamma^\ell}
\le C_\tau.$$ -/
theorem WCMDP.tsum_max_matLInfNorm_pow_div_gamma_le (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ) :
    Summable (fun ℓ : ℕ ↦
      ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
        fun i ↦ matLInfNorm ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)) /
        (gammaMix τ) ^ ℓ) ∧
      (∑' ℓ : ℕ,
        ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
          fun i ↦ matLInfNorm ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)) /
          (gammaMix τ) ^ ℓ) ≤ cTau τ := by
  have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hAss.tau_pos
  have hterm_le : ∀ ℓ : ℕ,
      ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
        fun i ↦ matLInfNorm ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)) /
        (gammaMix τ) ^ ℓ ≤ 2 * Real.exp 1 * (gammaMix τ) ^ ℓ := by
    intro ℓ
    rw [div_le_iff₀ (pow_pos (gammaMix_pos τ) ℓ)]
    have hsup_le : (Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
        (fun i ↦ matLInfNorm ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)) ≤
        2 * Real.exp (- ((ℓ / τ : ℕ) : ℝ)) := by
      refine Finset.sup'_le ⟨0, Finset.mem_univ 0⟩ _ fun i _ ↦ ?_
      set D := M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i
      have hdiv : ℓ = τ * (ℓ / τ) + ℓ % τ := (Nat.div_add_mod ℓ τ).symm
      calc
        matLInfNorm (D ^ ℓ)
            = matLInfNorm ((D ^ τ) ^ (ℓ / τ) * D ^ (ℓ % τ)) := by
              rw [← pow_mul, ← pow_add, ← hdiv]
        _ ≤ matLInfNorm ((D ^ τ) ^ (ℓ / τ)) * matLInfNorm (D ^ (ℓ % τ)) :=
              matLInfNorm_mul_le _ _
        _ ≤ (matLInfNorm (D ^ τ)) ^ (ℓ / τ) * 2 :=
              mul_le_mul (matLInfNorm_pow_le (D ^ τ) (ℓ / τ))
                (by
                  rw [show D = M.armTransitionMatrix y hy i -
                    Matrix.of fun _ s' ↦ WCMDP.armStationaryDist y i s' from rfl]
                  exact matLInfNorm_sub_statMatrix_pow_le
                    (M.isStochasticMatrix_armTransitionMatrix y hy i)
                    (isProbDist_armStationaryDist M y hy i)
                    (M.isStationaryMeasure_armTransitionMatrix y hy i) (ℓ % τ))
                (matLInfNorm_nonneg _) (pow_nonneg (matLInfNorm_nonneg _) _)
        _ ≤ (Real.exp (-1)) ^ (ℓ / τ) * 2 :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (matLInfNorm_nonneg _)
                  (M.matLInfNorm_pow_sub_statMatrix_tau_le hAss i) _)
                (by norm_num)
        _ = 2 * Real.exp (- ((ℓ / τ : ℕ) : ℝ)) := by
              rw [mul_comm, ← Real.exp_nat_mul]; ring_nf
    refine hsup_le.trans ?_
    have hmod : ℓ % τ < τ := Nat.mod_lt ℓ hAss.tau_pos
    have hlt_nat : ℓ < τ * (ℓ / τ + 1) := by
      have hdm := Nat.div_add_mod ℓ τ
      rw [mul_add, mul_one]
      omega
    have hlt_real : (ℓ : ℝ) < (((ℓ / τ : ℕ) : ℝ) + 1) * (τ : ℝ) := by
      have h1 : (ℓ : ℝ) < (τ : ℝ) * (((ℓ / τ : ℕ) : ℝ) + 1) := by exact_mod_cast hlt_nat
      linarith
    have hexp_arg : - ((ℓ / τ : ℕ) : ℝ) ≤ - (ℓ : ℝ) / (τ : ℝ) + 1 := by
      have hdiv_lt : (ℓ : ℝ) / (τ : ℝ) < ((ℓ / τ : ℕ) : ℝ) + 1 := (div_lt_iff₀ hτpos).mpr hlt_real
      rw [neg_div]
      linarith
    calc
      2 * Real.exp (- ((ℓ / τ : ℕ) : ℝ))
          ≤ 2 * Real.exp (- (ℓ : ℝ) / (τ : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by norm_num)
      _ = 2 * Real.exp 1 * (gammaMix τ) ^ ℓ * (gammaMix τ) ^ ℓ := by
            simp only [gammaMix, ← Real.exp_nat_mul]
            have hprod : Real.exp 1 * Real.exp ((ℓ : ℝ) * (-1 / (2 * (τ : ℝ)))) *
                Real.exp ((ℓ : ℝ) * (-1 / (2 * (τ : ℝ)))) =
                Real.exp (- (ℓ : ℝ) / (τ : ℝ) + 1) := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 1; ring
            linarith
  have hgeom : Summable (fun ℓ : ℕ ↦ 2 * Real.exp 1 * (gammaMix τ) ^ ℓ) :=
    (summable_geometric_of_lt_one (gammaMix_pos τ).le (gammaMix_lt_one hAss.tau_pos)).mul_left _
  have hsup_nonneg : ∀ ℓ : ℕ,
      0 ≤ (Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
        fun i ↦ matLInfNorm ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ) :=
    fun ℓ ↦ (matLInfNorm_nonneg _).trans
      (Finset.le_sup'
        (fun i ↦ matLInfNorm ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ))
        (Finset.mem_univ 0))
  have hsumm : Summable (fun ℓ : ℕ ↦
      ((Finset.univ : Finset (Fin N)).sup' ⟨0, Finset.mem_univ 0⟩
        fun i ↦ matLInfNorm ((M.armTransitionMatrix y hy i - WCMDP.armStatMatrix y i) ^ ℓ)) /
        (gammaMix τ) ^ ℓ) :=
    Summable.of_nonneg_of_le
      (fun ℓ ↦ div_nonneg (hsup_nonneg ℓ) (pow_pos (gammaMix_pos τ) ℓ).le)
      hterm_le hgeom
  refine ⟨hsumm, ?_⟩
  have htsum_le := hsumm.tsum_le_tsum hterm_le hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (gammaMix_pos τ).le (gammaMix_lt_one hAss.tau_pos)]
    at htsum_le
  have ha0 : 0 ≤ (1 : ℝ) / (2 * (τ : ℝ)) := by positivity
  have ha1 : (1 : ℝ) / (2 * (τ : ℝ)) ≤ 1 / 2 := by
    have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hAss.tau_pos
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hexp := exp_neg_le_linear_half ha0 ha1
  have hden : (1 - 1 / Real.sqrt (Real.exp 1)) / (2 * (τ : ℝ)) ≤ 1 - gammaMix τ := by
    rw [gammaMix, div_eq_mul_one_div]
    have hneg : -(1 : ℝ) / (2 * (τ : ℝ)) = -(1 / (2 * (τ : ℝ))) := by ring
    rw [hneg]
    linarith
  have hden_pos : 0 < (1 - 1 / Real.sqrt (Real.exp 1)) / (2 * (τ : ℝ)) :=
    div_pos one_sub_inv_sqrt_exp_pos (by positivity)
  have hnum_nonneg : 0 ≤ 2 * Real.exp 1 := by positivity
  have hquot := div_le_div_of_nonneg_left hnum_nonneg hden_pos hden
  refine htsum_le.trans (hquot.trans_eq ?_)
  rw [cTau]
  field_simp [hτpos.ne', one_sub_inv_sqrt_exp_pos.ne']
  ring

end MixingAndCGamma

/-! ### 3. Finite-Product Orthogonality and Doob $L^2$ Maximal Inequality -/

section FiniteProductDoob

lemma sum_pmf_toReal {α : Type*} [Fintype α] (q : PMF α) :
    ∑ a : α, (q a).toReal = 1 := by
  classical
  have hs : (∑ a : α, q a) = 1 := (tsum_fintype _).symm.trans q.tsum_coe
  have hto := congrArg ENNReal.toReal hs
  rwa [ENNReal.toReal_sum (fun a _ ↦ q.apply_ne_top a), ENNReal.toReal_one] at hto

lemma sum_prodPMF_one {n : ℕ} {α : Type*} [Fintype α] (ν : Fin n → PMF α) :
    ∑ ω : Fin n → α, (prodPMF ν ω).toReal = 1 := by
  rcases n with _ | m
  · simp
  · simpa [sum_pmf_toReal (ν 0)] using sum_prodPMF_eval ν 0 (fun _ ↦ (1 : ℝ))

private lemma prodPMF_split_coord {n : ℕ} {α : Type*} [Fintype α] (ν : Fin (n + 1) → PMF α)
    (i₀ : Fin (n + 1)) (F : (Fin (n + 1) → α) → ℝ) :
    (∑ ω : Fin (n + 1) → α, (prodPMF ν ω).toReal * F ω) =
      ∑ ω' : Fin n → α,
        (∏ j : Fin n, (ν (i₀.succAbove j) (ω' j)).toReal) *
          ∑ a : α, (ν i₀ a).toReal * F (Fin.insertNth (α := fun _ ↦ α) i₀ a ω') := by
  let e := Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ α) i₀
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have he : e (a, ω') = Fin.insertNth (α := fun _ ↦ α) i₀ a ω' := rfl
  have hprod : (prodPMF ν (Fin.insertNth (α := fun _ ↦ α) i₀ a ω')).toReal =
      (ν i₀ a).toReal * ∏ j : Fin n, (ν (i₀.succAbove j) (ω' j)).toReal := by
    rw [prodPMF_apply, ENNReal.toReal_prod, Fin.prod_univ_succAbove _ i₀]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp
  rw [he, hprod]; ring

private lemma prodPMF_expected_sq_sum_le {n : ℕ} {α : Type*} [Fintype α] (ν : Fin n → PMF α)
    (Y : Fin n → α → ℝ) (hmean : ∀ i : Fin n, ∑ a : α, (ν i a).toReal * Y i a = 0)
    {B : ℝ} (_hB : 0 ≤ B) (hbound : ∀ i : Fin n, ∀ a : α, |Y i a| ≤ B) :
    (∑ ω : Fin n → α, (prodPMF ν ω).toReal * (∑ i : Fin n, Y i (ω i)) ^ 2) ≤
      (n : ℝ) * B ^ 2 := by
  rcases n with _ | m
  · simp
  · have hpair : ∀ i j : Fin (m + 1),
        (∑ ω : Fin (m + 1) → α, (prodPMF ν ω).toReal * (Y i (ω i) * Y j (ω j))) ≤
          if i = j then B ^ 2 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, ← sq]
        calc
          ∑ ω : Fin (m + 1) → α, (prodPMF ν ω).toReal * (Y i (ω i)) ^ 2
              ≤ ∑ ω : Fin (m + 1) → α, (prodPMF ν ω).toReal * B ^ 2 := by
                refine Finset.sum_le_sum fun ω _ ↦
                  mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hbound i (ω i)) 2
          _ = B ^ 2 := by
                rw [← Finset.sum_mul, sum_prodPMF_one, one_mul]
      · simp only [hij, ↓reduceIte]
        rw [prodPMF_split_coord ν i]
        have hzero : ∀ ω' : Fin m → α,
            (∑ a : α, (ν i a).toReal *
              (Y i ((Fin.insertNth (α := fun _ ↦ α) i a ω') i) *
                Y j ((Fin.insertNth (α := fun _ ↦ α) i a ω') j))) = 0 := by
          intro ω'
          obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          have hpull : (∑ a : α, (ν i a).toReal * (Y i a * Y (i.succAbove j') (ω' j'))) =
              (∑ a : α, (ν i a).toReal * Y i a) * Y (i.succAbove j') (ω' j') := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
          rw [hpull, hmean i, zero_mul]
        simp_rw [hzero, mul_zero, Finset.sum_const_zero, le_rfl]
    have hexpand : ∀ ω : Fin (m + 1) → α,
        (prodPMF ν ω).toReal * (∑ i : Fin (m + 1), Y i (ω i)) ^ 2 =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (prodPMF ν ω).toReal * (Y i (ω i) * Y j (ω j)) := fun ω ↦ by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    calc
      ∑ i : Fin (m + 1), ∑ ω : Fin (m + 1) → α,
          ∑ j : Fin (m + 1), (prodPMF ν ω).toReal * (Y i (ω i) * Y j (ω j))
          = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              ∑ ω : Fin (m + 1) → α, (prodPMF ν ω).toReal * (Y i (ω i) * Y j (ω j)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (if i = j then B ^ 2 else 0) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
      _ = ((m + 1 : ℕ) : ℝ) * B ^ 2 := by simp

private lemma expected_sq_le_implies_expected_le {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1) (Z : Ω → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hsq : ∑ ω : Ω, p ω * (Z ω) ^ 2 ≤ C ^ 2) :
    ∑ ω : Ω, p ω * Z ω ≤ C := by
  have hcs2 : (∑ ω : Ω, Real.sqrt (p ω) * (Real.sqrt (p ω) * Z ω)) ^ 2 ≤
      (∑ ω : Ω, (Real.sqrt (p ω)) ^ 2) * ∑ ω : Ω, (Real.sqrt (p ω) * Z ω) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ω ↦ Real.sqrt (p ω))
      (fun ω ↦ Real.sqrt (p ω) * Z ω)
  have hlhs : ∑ ω : Ω, Real.sqrt (p ω) * (Real.sqrt (p ω) * Z ω) = ∑ ω : Ω, p ω * Z ω := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hp_nonneg ω)]
  have hp1 : ∑ ω : Ω, (Real.sqrt (p ω)) ^ 2 = 1 := by
    simpa [Real.sq_sqrt (hp_nonneg _)] using hp_sum
  have hp2 : ∑ ω : Ω, (Real.sqrt (p ω) * Z ω) ^ 2 = ∑ ω : Ω, p ω * (Z ω) ^ 2 := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hp_nonneg ω)]
  rw [hlhs, hp1, one_mul, hp2] at hcs2
  exact (Real.le_sqrt_of_sq_le (hcs2.trans hsq)).trans_eq (Real.sqrt_sq hC)

/-- Expected absolute value of a sum of independent zero-mean bounded random variables on a
finite product PMF is at most $B \sqrt{n}$. -/
theorem prodPMF_expected_abs_sum_le {n : ℕ} {α : Type*} [Fintype α] (ν : Fin n → PMF α)
    (Y : Fin n → α → ℝ) (hmean : ∀ i : Fin n, ∑ a : α, (ν i a).toReal * Y i a = 0)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ i : Fin n, ∀ a : α, |Y i a| ≤ B) :
    (∑ ω : Fin n → α, (prodPMF ν ω).toReal * |∑ i : Fin n, Y i (ω i)|) ≤
      B * Real.sqrt n := by
  have hsq : (∑ ω : Fin n → α, (prodPMF ν ω).toReal * |∑ i : Fin n, Y i (ω i)| ^ 2) ≤
      (B * Real.sqrt n) ^ 2 := by
    simp_rw [sq_abs]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_comm (B ^ 2) (n : ℝ)]
    exact prodPMF_expected_sq_sum_le ν Y hmean hB hbound
  exact expected_sq_le_implies_expected_le
    (fun ω ↦ (prodPMF ν ω).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg)
    (sum_prodPMF_one ν)
    (fun ω ↦ |∑ i : Fin n, Y i (ω i)|)
    (mul_nonneg hB (Real.sqrt_nonneg n))
    hsq

/-- Doob $L^2$ maximal inequality for partial sums of independent zero-mean bounded random
variables on a finite product PMF:
$$\mathbb{E}\Big[\max_{k \le m} \Big|\sum_{i < k} Y_i\Big|\Big] \le 2 B \sqrt{n}$$
for any $m \le n$. -/
theorem prodPMF_expected_max_prefix_abs_sum_le {n : ℕ} (m : ℕ) (hm : m ≤ n)
    {α : Type*} [Fintype α] (ν : Fin n → PMF α) (Y : Fin n → α → ℝ)
    (hmean : ∀ i : Fin n, ∑ a : α, (ν i a).toReal * Y i a = 0)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ i : Fin n, ∀ a : α, |Y i a| ≤ B) :
    (∑ ω : Fin n → α, (prodPMF ν ω).toReal *
      partialSups (fun k (ω : Fin n → α) ↦ |∑ i : Fin n, if i.1 < k then Y i (ω i) else 0|) m ω)
      ≤ 2 * B * Real.sqrt n := by
  rcases n with _ | N'
  · have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    simp
  · have hnonempty : Nonempty α := ⟨Classical.choose (PMF.support_nonempty (ν 0))⟩
    let S_proc : (Fin (N' + 1) → α) → ℕ → ℝ :=
      fun ω k ↦ |∑ i : Fin (N' + 1), if i.1 < k then Y i (ω i) else 0|
    have hsubmart : ∀ k ∈ Finset.range m,
        0 ≤ ∑ ω : Fin (N' + 1) → α, (prodPMF ν ω).toReal *
          (partialSups (S_proc ω) k * (S_proc ω (k + 1) - S_proc ω k)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      let i₀ : Fin (N' + 1) := ⟨k, lt_of_lt_of_le hk hm⟩
      have hi₀_val : i₀.1 = k := rfl
      rw [prodPMF_split_coord ν i₀]
      refine Finset.sum_nonneg fun ω' _ ↦
        mul_nonneg (Finset.prod_nonneg fun j _ ↦ ENNReal.toReal_nonneg) ?_
      let a₀ : α := Classical.arbitrary α
      have hconst : ∀ a : α,
          partialSups (S_proc (Fin.insertNth (α := fun _ ↦ α) i₀ a ω')) k =
            partialSups (S_proc (Fin.insertNth (α := fun _ ↦ α) i₀ a₀ ω')) k := by
        intro a
        simp only [partialSups_apply]
        refine Finset.sup'_congr ⟨0, Finset.mem_Iic.2 (Nat.zero_le k)⟩ rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Finset.mem_Iic.mp hj
        simp only [S_proc]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hik : i.1 < j
        · have hine : i ≠ i₀ := fun h ↦ by
            have h1 : i.1 = k := (congrArg Fin.val h).trans hi₀_val
            omega
          obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hine
          simp [hik]
        · simp [hik]
      have hSk : ∀ a : α,
          (∑ i : Fin (N' + 1),
            if i.1 < k then Y i ((Fin.insertNth (α := fun _ ↦ α) i₀ a ω') i) else 0) =
            ∑ i : Fin (N' + 1),
              if i.1 < k then Y i ((Fin.insertNth (α := fun _ ↦ α) i₀ a₀ ω') i) else 0 := by
        intro a
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hik : i.1 < k
        · have hine : i ≠ i₀ := fun h ↦ by
            have h1 : i.1 = k := (congrArg Fin.val h).trans hi₀_val
            omega
          obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hine
          simp [hik]
        · simp [hik]
      have hSk1 : ∀ a : α,
          (∑ i : Fin (N' + 1),
            if i.1 < k + 1 then Y i ((Fin.insertNth (α := fun _ ↦ α) i₀ a ω') i) else 0) =
            (∑ i : Fin (N' + 1),
              if i.1 < k then Y i ((Fin.insertNth (α := fun _ ↦ α) i₀ a₀ ω') i) else 0) +
              Y i₀ a := by
        intro a
        rw [← hSk a, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hi0_lt : ¬ (i₀.1 < k) := by simp [i₀]
        have hi0_lt1 : i₀.1 < k + 1 := by simp [i₀]
        simp only [hi0_lt, ↓reduceIte, zero_add, hi0_lt1, Fin.insertNth_apply_same]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hine : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        have hine_nat : i.1 ≠ k := fun h ↦ hine (Fin.ext h)
        have hiff : i.1 < k + 1 ↔ i.1 < k := by omega
        simp [hiff]
      set M₀ : ℝ := partialSups (S_proc (Fin.insertNth (α := fun _ ↦ α) i₀ a₀ ω')) k
      set c₀ : ℝ := ∑ i : Fin (N' + 1),
        if i.1 < k then Y i ((Fin.insertNth (α := fun _ ↦ α) i₀ a₀ ω') i) else 0
      have hM₀_nonneg : 0 ≤ M₀ :=
        le_trans (abs_nonneg _)
          (le_partialSups (S_proc (Fin.insertNth (α := fun _ ↦ α) i₀ a₀ ω')) k)
      have hsum_term :
          (∑ a : α, (ν i₀ a).toReal *
            (partialSups (S_proc (Fin.insertNth (α := fun _ ↦ α) i₀ a ω')) k *
              (S_proc (Fin.insertNth (α := fun _ ↦ α) i₀ a ω') (k + 1) -
                S_proc (Fin.insertNth (α := fun _ ↦ α) i₀ a ω') k))) =
            M₀ * ((∑ a : α, (ν i₀ a).toReal * |c₀ + Y i₀ a|) - |c₀|) := by
        have hterm : ∀ a : α,
            (ν i₀ a).toReal *
              (partialSups (S_proc (Fin.insertNth (α := fun _ ↦ α) i₀ a ω')) k *
                (S_proc (Fin.insertNth (α := fun _ ↦ α) i₀ a ω') (k + 1) -
                  S_proc (Fin.insertNth (α := fun _ ↦ α) i₀ a ω') k)) =
              M₀ * ((ν i₀ a).toReal * |c₀ + Y i₀ a| - (ν i₀ a).toReal * |c₀|) := by
          intro a
          rw [hconst a]
          have hs1 : S_proc (Fin.insertNth (α := fun _ ↦ α) i₀ a ω') (k + 1) =
              |c₀ + Y i₀ a| := hSk1 a ▸ rfl
          have hs0 : S_proc (Fin.insertNth (α := fun _ ↦ α) i₀ a ω') k = |c₀| :=
            hSk a ▸ rfl
          rw [hs1, hs0]
          ring
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
          sum_pmf_toReal, one_mul]
      rw [hsum_term]
      refine mul_nonneg hM₀_nonneg (sub_nonneg.mpr ?_)
      have hc₀ : c₀ = ∑ a : α, (ν i₀ a).toReal * (c₀ + Y i₀ a) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_pmf_toReal, one_mul,
          hmean i₀, add_zero]
      calc
        |c₀| = |∑ a : α, (ν i₀ a).toReal * (c₀ + Y i₀ a)| := by rw [← hc₀]
        _ ≤ ∑ a : α, |(ν i₀ a).toReal * (c₀ + Y i₀ a)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a : α, (ν i₀ a).toReal * |c₀ + Y i₀ a| := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have hpoint : ∀ ω : Fin (N' + 1) → α,
        (prodPMF ν ω).toReal * (partialSups (S_proc ω) m) ^ 2 ≤
          4 * ((prodPMF ν ω).toReal * (S_proc ω m) ^ 2) -
            4 * ∑ k ∈ Finset.range m,
              (prodPMF ν ω).toReal *
                (partialSups (S_proc ω) k * (S_proc ω (k + 1) - S_proc ω k)) := by
      intro ω
      have hdoob := TauCeti.sq_partialSups_le_four_mul_sq_sub_sum (S_proc ω) m
      have hprob_nn : 0 ≤ (prodPMF ν ω).toReal := ENNReal.toReal_nonneg
      have hmul := mul_le_mul_of_nonneg_left hdoob hprob_nn
      refine hmul.trans_eq ?_
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    have hsum_doob :
        (∑ ω : Fin (N' + 1) → α, (prodPMF ν ω).toReal * (partialSups (S_proc ω) m) ^ 2) ≤
          4 * ∑ ω : Fin (N' + 1) → α, (prodPMF ν ω).toReal * (S_proc ω m) ^ 2 := by
      have h1 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) ↦ hpoint ω
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at h1
      have h2 : 0 ≤ 4 * ∑ k ∈ Finset.range m, ∑ ω : Fin (N' + 1) → α,
          (prodPMF ν ω).toReal *
            (partialSups (S_proc ω) k * (S_proc ω (k + 1) - S_proc ω k)) :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg hsubmart)
      linarith
    let Y' : Fin (N' + 1) → α → ℝ := fun i a ↦ if i.1 < m then Y i a else 0
    have hmean' : ∀ i : Fin (N' + 1), ∑ a : α, (ν i a).toReal * Y' i a = 0 := by
      intro i
      by_cases him : i.1 < m
      · simp [Y', him, hmean i]
      · simp [Y', him]
    have hbound' : ∀ i : Fin (N' + 1), ∀ a : α, |Y' i a| ≤ B := by
      intro i a
      by_cases him : i.1 < m
      · simp [Y', him, hbound i a]
      · simp [Y', him, hB]
    have hSm : ∑ ω : Fin (N' + 1) → α, (prodPMF ν ω).toReal * (S_proc ω m) ^ 2 ≤
        ((N' + 1 : ℕ) : ℝ) * B ^ 2 := by
      have hS_eq : ∀ ω : Fin (N' + 1) → α,
          (S_proc ω m) ^ 2 = (∑ i : Fin (N' + 1), Y' i (ω i)) ^ 2 := fun ω ↦ by
        simp [S_proc, Y', sq_abs]
      simp_rw [hS_eq]
      exact prodPMF_expected_sq_sum_le ν Y' hmean' hB hbound'
    have hsq_final :
        (∑ ω : Fin (N' + 1) → α, (prodPMF ν ω).toReal * (partialSups (S_proc ω) m) ^ 2) ≤
          (2 * B * Real.sqrt ((N' + 1 : ℕ) : ℝ)) ^ 2 := by
      have h4 : 4 * (((N' + 1 : ℕ) : ℝ) * B ^ 2) =
          (2 * B * Real.sqrt ((N' + 1 : ℕ) : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (N' + 1))]
        ring
      linarith
    have hmain := expected_sq_le_implies_expected_le
      (fun ω ↦ (prodPMF ν ω).toReal)
      (fun _ ↦ ENNReal.toReal_nonneg)
      (sum_prodPMF_one ν)
      (fun ω ↦ partialSups (S_proc ω) m)
      (mul_nonneg (mul_nonneg (by norm_num) hB) (Real.sqrt_nonneg _))
      hsq_final
    have heq : (∑ ω : Fin (N' + 1) → α, (prodPMF ν ω).toReal * partialSups (S_proc ω) m) =
        ∑ ω : Fin (N' + 1) → α, (prodPMF ν ω).toReal *
          partialSups (fun k (ω : Fin (N' + 1) → α) ↦
            |∑ i : Fin (N' + 1), if i.1 < k then Y i (ω i) else 0|) m ω := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      congr 1
      simp only [partialSups_apply, Pi.partialSups_apply, S_proc]
    rwa [heq] at hmain

end FiniteProductDoob

end Papers.arxiv_2502_06072
