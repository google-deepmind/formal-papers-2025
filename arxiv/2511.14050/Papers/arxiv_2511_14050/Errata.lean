module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqian Qin, Aviv Gibali, Cuijie Zhang,
   Yuchao Tang, "Nonlinear three-operator splitting algorithms with momentum for monotone
   inclusions", arXiv:2511.14050, https://arxiv.org/abs/2511.14050. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14050.SFRBS
public import Papers.arxiv_2511_14050.SRFBS
public import Papers.arxiv_2511_14050.ORFBS

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Formalization Notes Counterexamples and Joint Non-Vacuity Witnesses

Explicit counterexamples and parameter-inconsistency proofs for the six mathematical errata in
*Nonlinear three-operator splitting algorithms with momentum for monotone inclusions*
(`arXiv:2511.14050v1`, `momentum.tex`), together with simultaneous non-vacuity witnesses on
$\mathbb{R}^2$ demonstrating that all hypotheses of the repaired SFRBS, SRFBS, and ORFBS weak and
linear convergence theorems are jointly satisfiable on non-degenerate monotone inclusions:

1. **Erratum 1 (Lemma 3.1, `momentum.tex:303-377`)**: `lemma2_fails_for_varying_gamma`
   constructs a 1D instance satisfying `ThreeOperatorAssumption`, `MomentumKernelAssumption`,
   `IsSFRBSSeq`, and condition Eq. (18) with margin $3/8 > 0$, for which Eq. (9) fails
   at $k = 1$ because $\gamma_{k+1} \ne \gamma_k$ and $B \ne 0$; `sfrbsPsi_neg_for_gamma_one`
   exhibits a 1D instance with $\gamma_1 = 1$, $\beta = 1/10$, and $L_0 = 1/4$ (without Eq. (18))
   where $1 - L_0 - \gamma_1 \mu = -1/4 < 0$ and $\Psi_1(0) = -1/225 < 0$.
2. **Erratum 2 (Theorem 3.1 & Theorem 3.2, `momentum.tex:379-531`)**:
   `theorem2_linear1_fails_for_periodic_varying_gamma` constructs a 2D instance with a
   $1/1000$-strongly monotone operator $A$, a $90^\circ$ rotation $B$ ($\mu = 1$), a
   $1/1000$-cocoercive operator $C$, and periodic step sizes $\gamma_{2m} = 1/40$,
   $\gamma_{2m+1} = 19/20$ satisfying Eq. (18) with margin $\ge 1/100 > 0$, whose iterates
   grow exponentially ($\|x_{2m}\|^2 \ge (5/4)^m$) and fail to converge to the unique zero $0$.
3. **Erratum 3 (Lemma 3.2, `momentum.tex:564-576`)**: `lemma3_fails_at_k_eq_one` exhibits
   a 1D instance with $u_0 = 1$ where Lemma 3.2 (Eq. (25)) fails at $k = 1$.
4. **Erratum 4 (Remark 3.1(iii) & Remark 3.2(ii), `momentum.tex:445-448, 807-815`)**:
   `remark1_iii_sum_not_monotone` shows $D = A_2 + B$ need not be monotone when $A_2$ is only
   Lipschitz; `remark2_ii_printed_diverges` shows the printed iteration Eq. (41) with
   $- \gamma C y_k + A_2 x_{k-1}$ diverges exponentially to $+\infty$ for $A_2 = \mathrm{Id}$,
   $\gamma = 1/10$.
5. **Erratum 5 (Theorem 3.5, `momentum.tex:1059-1074`)**: `theorem4_conditions_inconsistent`
   proves that whenever $\mu > 0$ and $1 - (1 + \varepsilon_6)\gamma^2\mu^2 > 0$, conditions (i)
   and (iii) of Theorem 3.5 cannot hold simultaneously.
6. **Erratum 6 (Theorem 3.6, `momentum.tex:1186-1200`)**:
   `linear3_alpha_lower_bound_inconsistent` proves that the lower bound on $\alpha$ in Theorem 3.6
   forces $\nu_k < 0$, contradicting Theorem 3.5(i).
7. **Joint non-vacuity (`nontrivial_joint_witness_all_algorithms`)**: simultaneous satisfaction of
   all repaired SFRBS, SRFBS, and ORFBS weak and $R$-linear convergence hypotheses on
   $\mathbb{R}^2$ with $S = 2\,\mathrm{Id}$, strongly monotone $A$, skew-symmetric rotation $B$,
   and cocoercive $C$.
-/

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2511_14050

open MonotoneOperator

public section

section OneDimHelpers

private lemma real_metricNorm_id (x : ℝ) :
    metricNorm (ContinuousLinearMap.id ℝ ℝ) x = |x| := by
  rw [metricNorm_def, ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial, ← sq,
    Real.sqrt_sq_eq_abs]

private lemma real_metricNorm_id_sq (x : ℝ) :
    metricNorm (ContinuousLinearMap.id ℝ ℝ) x ^ 2 = x ^ 2 := by
  rw [real_metricNorm_id, sq_abs]

private lemma real_metricNormInv_id (x : ℝ) :
    metricNorm (metricInv (isMetricOperator_id (H := ℝ))) x = |x| := by
  have h := metricNorm_metricInv_apply (isMetricOperator_id (H := ℝ)) x
  rw [ContinuousLinearMap.id_apply, real_metricNorm_id] at h
  exact h

private lemma real_isMetricCocoercive_linear {c : ℝ} (hc : 0 < c) :
    IsMetricCocoercive (isMetricOperator_id (H := ℝ)) c (fun x : ℝ ↦ c * x) := fun x y ↦ by
  rw [real_metricNormInv_id, sq_abs, RCLike.inner_apply, conj_trivial]
  have heq : c⁻¹ * (c * x - c * y) ^ 2 = (x - y) * (c * x - c * y) := by
    field_simp [hc.ne']
  exact heq.le

private lemma real_resolvent_zero (γ : ℝ) (z : ℝ) :
    resolvent (ofFun (0 : ℝ → ℝ)) γ z = z := by
  by_cases hγ : 0 < γ
  · symm
    refine (isMaximalMonotone_zero.eq_resolvent_iff_mem hγ).mpr ?_
    rw [sub_self, smul_zero, mem_ofFun_iff]
    rfl
  · have hex : ∃ x : ℝ, ∃ u ∈ ofFun (0 : ℝ → ℝ) x, x + γ • u = z :=
      ⟨z, 0, rfl, by simp⟩
    obtain ⟨u, hu, heq⟩ := resolvent_spec_of_exists hex
    rw [mem_ofFun_iff] at hu
    subst hu
    simpa using heq

end OneDimHelpers

section Erratum1And2

private noncomputable def err1Gamma (k : ℕ) : ℝ :=
  if k = 1 then 1 / 2 else 1 / 10

private noncomputable def err1State : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k + 1 =>
    let st := err1State k
    (st.2, st.2 - err1Gamma k * ((21 / 10 : ℝ) * st.2 - st.1))

private noncomputable def err1X (k : ℕ) : ℝ :=
  (err1State k).2

private lemma err1State_fst (k : ℕ) :
    (err1State k).1 = seqPrev (1 : ℝ) err1X k := by
  cases k <;> rfl

/-- **Erratum 1 (`momentum.tex:303-377`)**: Lemma 3.1 (Eq. (9)) fails at
$k = 1$ when $\gamma_{k+1} \ne \gamma_k$ and $B \ne 0$, even when all hypotheses of Assumption 3.1
and step-size condition Eq. (18) hold with uniform margin $3/8 > 0$. -/
theorem lemma2_fails_for_varying_gamma :
    let S : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let A : ℝ → Set ℝ := ofFun 0
    let B : ℝ → ℝ := id
    let C : ℝ → ℝ := fun x ↦ (1 / 10 : ℝ) * x
    let γSeq : ℕ → ℝ := fun k ↦ if k = 1 then 1 / 2 else 1 / 10
    let M : ℕ → ℝ → ℝ := fun k x ↦ (γSeq k)⁻¹ * x
    let L : ℕ → ℝ := fun _ ↦ 0
    ∃ x u : ℕ → ℝ,
      ThreeOperatorAssumption isMetricOperator_id A B C 1 (1 / 10) ∧
      MomentumKernelAssumption isMetricOperator_id M γSeq L (1 / 10) ∧
      IsSFRBSSeq S A B C M γSeq 1 0 0 x u ∧
      (0 : ℝ) ∈ zeroSet (opAdd A (ofFun fun z ↦ B z + C z)) ∧
      (∀ k : ℕ, 1 ≤ k →
        1 - L (k - 1) - L k - γSeq k * 1 - γSeq (k + 1) * 1 -
          γSeq k * (1 / 10) / 2 ≥ 3 / 8) ∧
      sfrbsPsi S B 1 γSeq L 1 x u 2 0 >
        sfrbsPsi S B 1 γSeq L 1 x u 1 0 -
          (1 - L 0 - L 1 - γSeq 1 * 1 - γSeq 2 * 1 -
            γSeq 1 * (1 / 10) / 2) * metricNorm S (x 2 - x 1) ^ 2 := by
  dsimp only
  change ∃ x u : ℕ → ℝ,
    ThreeOperatorAssumption isMetricOperator_id (ofFun 0) id (fun x ↦ (1 / 10 : ℝ) * x) 1 (1 / 10) ∧
    MomentumKernelAssumption isMetricOperator_id
      (fun k x ↦ (err1Gamma k)⁻¹ * x) err1Gamma (fun _ ↦ 0) (1 / 10) ∧
    IsSFRBSSeq (ContinuousLinearMap.id ℝ ℝ) (ofFun 0) id
      (fun x ↦ (1 / 10 : ℝ) * x) (fun k x ↦ (err1Gamma k)⁻¹ * x) err1Gamma 1 0 0 x u ∧
    (0 : ℝ) ∈ zeroSet (opAdd (ofFun 0) (ofFun fun z ↦ id z + (1 / 10 : ℝ) * z)) ∧
    (∀ k : ℕ, 1 ≤ k →
      1 - (0 : ℝ) - 0 - err1Gamma k * 1 - err1Gamma (k + 1) * 1 -
        err1Gamma k * (1 / 10) / 2 ≥ 3 / 8) ∧
    sfrbsPsi (ContinuousLinearMap.id ℝ ℝ) id 1 err1Gamma (fun _ ↦ 0) 1 x u 2 0 >
      sfrbsPsi (ContinuousLinearMap.id ℝ ℝ) id 1 err1Gamma (fun _ ↦ 0) 1 x u 1 0 -
        (1 - (0 : ℝ) - 0 - err1Gamma 1 * 1 - err1Gamma 2 * 1 -
          err1Gamma 1 * (1 / 10) / 2) *
          metricNorm (ContinuousLinearMap.id ℝ ℝ) (x 2 - x 1) ^ 2
  have hγ_pos : ∀ k, 0 < err1Gamma k := fun k ↦ by
    dsimp only [err1Gamma]; split_ifs <;> norm_num
  have hγ_ge : ∀ k, (1 / 10 : ℝ) ≤ err1Gamma k := fun k ↦ by
    dsimp only [err1Gamma]; split_ifs <;> norm_num
  have hzer : (0 : ℝ) ∈ zeroSet (opAdd (ofFun (0 : ℝ → ℝ))
      (ofFun fun x : ℝ ↦ id x + (1 / 10 : ℝ) * x)) := by
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    refine ⟨(0 : ℝ), rfl, (0 : ℝ), ?_, by norm_num⟩
    rw [mem_ofFun_iff]
    norm_num
  have hThree : ThreeOperatorAssumption isMetricOperator_id (ofFun (0 : ℝ → ℝ)) id
      (fun x : ℝ ↦ (1 / 10 : ℝ) * x) 1 (1 / 10) :=
    ⟨isMaximalMonotone_zero,
      fun x y ↦ by rw [RCLike.inner_apply, conj_trivial]; exact mul_self_nonneg (x - y),
      zero_le_one,
      fun x y ↦ by rw [real_metricNormInv_id, real_metricNorm_id, one_mul]; rfl,
      by norm_num, real_isMetricCocoercive_linear (by norm_num), ⟨0, hzer⟩⟩
  have hM : MomentumKernelAssumption isMetricOperator_id
      (fun k (x : ℝ) ↦ (err1Gamma k)⁻¹ * x) err1Gamma (fun _ ↦ 0) (1 / 10) := by
    refine ⟨by norm_num, hγ_ge, fun _ ↦ le_rfl, fun _ ↦ zero_lt_one, fun k x y ↦ ?_⟩
    have hk := (hγ_pos k).ne'
    have hzero : err1Gamma k • ((err1Gamma k)⁻¹ * x) - ContinuousLinearMap.id ℝ ℝ x -
        (err1Gamma k • ((err1Gamma k)⁻¹ * y) - ContinuousLinearMap.id ℝ ℝ y) = (0 : ℝ) := by
      simp only [ContinuousLinearMap.id_apply, smul_eq_mul]
      field_simp [hk]
      ring
    rw [hzero, metricNorm_zero, zero_mul]
  have hseq : IsSFRBSSeq (ContinuousLinearMap.id ℝ ℝ) (ofFun 0) id
      (fun x : ℝ ↦ (1 / 10 : ℝ) * x) (fun k x ↦ (err1Gamma k)⁻¹ * x) err1Gamma
      1 0 0 err1X (fun _ ↦ 0) := by
    refine ⟨rfl, rfl, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [mem_ofFun_iff, Pi.zero_apply, ← err1State_fst k]
      have hk := (hγ_pos k).ne'
      simp only [err1X, err1State, id_eq, smul_eq_mul, mul_zero, add_zero]
      field_simp [hk]
      ring
    · have hk := (hγ_pos k).ne'
      simp only [ContinuousLinearMap.id_apply, smul_eq_mul]
      field_simp [hk]
      ring
  have hcond : ∀ k : ℕ, 1 ≤ k →
      1 - (0 : ℝ) - 0 - err1Gamma k * 1 - err1Gamma (k + 1) * 1 -
        err1Gamma k * (1 / 10) / 2 ≥ 3 / 8 := by
    intro k hk
    rcases k with _ | _ | k
    · omega
    · simp only [err1Gamma]; norm_num
    · simp only [err1Gamma]; norm_num
  have hx0 : err1X 0 = 0 := rfl
  have hx1 : err1X 1 = 1 / 10 := by
    simp only [err1X, err1State, err1Gamma]; norm_num
  have hx2 : err1X 2 = -1 / 200 := by
    simp only [err1X, err1State, err1Gamma]; norm_num
  refine ⟨err1X, fun _ ↦ 0, hThree, hM, hseq, hzer, hcond, ?_⟩
  simp only [sfrbsPsi_def, real_metricNorm_id_sq, seqPrev_succ, hx0, hx1, hx2, err1Gamma,
    RCLike.inner_apply, conj_trivial]
  norm_num

private noncomputable def err1bGamma (k : ℕ) : ℝ :=
  if k = 1 then 1 else 1 / 10

private noncomputable def err1bL (k : ℕ) : ℝ :=
  if k = 0 then 1 / 4 else 0

private noncomputable def err1bM (k : ℕ) (x : ℝ) : ℝ :=
  ((1 - err1bL k) / err1bGamma k) * x

private noncomputable def err1bState : ℕ → ℝ × ℝ × ℝ
  | 0 => (1, 0, 0)
  | k + 1 =>
    let st := err1bState k
    let y := err1bM k st.2.1 - 2 * st.2.1 + st.1 - (1 / 10 : ℝ) * st.2.1 +
      (err1bGamma k)⁻¹ * st.2.2
    let xNext := (err1bGamma k / (1 - err1bL k)) * y
    let uNext := (err1bGamma k * err1bM k xNext - xNext) -
      (err1bGamma k * err1bM k st.2.1 - st.2.1)
    (st.2.1, xNext, uNext)

private noncomputable def err1bX (k : ℕ) : ℝ :=
  (err1bState k).2.1

private noncomputable def err1bU (k : ℕ) : ℝ :=
  (err1bState k).2.2

private lemma err1bState_fst (k : ℕ) :
    (err1bState k).1 = seqPrev (1 : ℝ) err1bX k := by
  cases k <;> rfl

/-- **Erratum 1 & 2 (Lyapunov nonnegativity requires step-size bound, Eq. (19))**: on
$\mathbb{R}$ with $\gamma_1 = 1$, $\beta = 1/10$, and $L_0 = 1/4$, Assumption 3.1 and `IsSFRBSSeq`
hold (without step-size condition Eq. (18)), yet $1 - L_0 - \gamma_1 \mu = -1/4 < 0$ and
$\Psi_1(0) = -1/225 < 0$, showing Eq. (19) in Theorems 3.1 and 3.2 does not follow from
Assumption 3.1 alone. -/
theorem sfrbsPsi_neg_for_gamma_one :
    let S : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let A : ℝ → Set ℝ := ofFun 0
    let B : ℝ → ℝ := id
    let C : ℝ → ℝ := fun x ↦ (1 / 10 : ℝ) * x
    let γSeq : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 1 / 10
    let L : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 4 else 0
    let M : ℕ → ℝ → ℝ := fun k x ↦ ((1 - L k) / γSeq k) * x
    ∃ x u : ℕ → ℝ,
      ThreeOperatorAssumption isMetricOperator_id A B C 1 (1 / 10) ∧
      MomentumKernelAssumption isMetricOperator_id M γSeq L (1 / 10) ∧
      IsSFRBSSeq S A B C M γSeq 1 0 0 x u ∧
      (0 : ℝ) ∈ zeroSet (opAdd A (ofFun fun z ↦ B z + C z)) ∧
      1 - L 0 - γSeq 1 * 1 < 0 ∧
      sfrbsPsi S B 1 γSeq L 1 x u 1 0 < 0 := by
  dsimp only
  change ∃ x u : ℕ → ℝ,
    ThreeOperatorAssumption isMetricOperator_id (ofFun 0) id (fun x ↦ (1 / 10 : ℝ) * x) 1 (1 / 10) ∧
    MomentumKernelAssumption isMetricOperator_id err1bM err1bGamma err1bL (1 / 10) ∧
    IsSFRBSSeq (ContinuousLinearMap.id ℝ ℝ) (ofFun 0) id
      (fun x ↦ (1 / 10 : ℝ) * x) err1bM err1bGamma 1 0 0 x u ∧
    (0 : ℝ) ∈ zeroSet (opAdd (ofFun 0) (ofFun fun z ↦ id z + (1 / 10 : ℝ) * z)) ∧
    1 - err1bL 0 - err1bGamma 1 * 1 < 0 ∧
    sfrbsPsi (ContinuousLinearMap.id ℝ ℝ) id 1 err1bGamma err1bL 1 x u 1 0 < 0
  have hγ_pos : ∀ k, 0 < err1bGamma k := fun k ↦ by
    dsimp only [err1bGamma]; split_ifs <;> norm_num
  have hγ_ge : ∀ k, (1 / 10 : ℝ) ≤ err1bGamma k := fun k ↦ by
    dsimp only [err1bGamma]; split_ifs <;> norm_num
  have hL_nn : ∀ k, 0 ≤ err1bL k := fun k ↦ by
    dsimp only [err1bL]; split_ifs <;> norm_num
  have hL_lt : ∀ k, err1bL k < 1 := fun k ↦ by
    dsimp only [err1bL]; split_ifs <;> norm_num
  have hzer : (0 : ℝ) ∈ zeroSet (opAdd (ofFun (0 : ℝ → ℝ))
      (ofFun fun x : ℝ ↦ id x + (1 / 10 : ℝ) * x)) := by
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    refine ⟨(0 : ℝ), rfl, (0 : ℝ), ?_, by norm_num⟩
    rw [mem_ofFun_iff]
    norm_num
  have hThree : ThreeOperatorAssumption isMetricOperator_id (ofFun (0 : ℝ → ℝ)) id
      (fun x : ℝ ↦ (1 / 10 : ℝ) * x) 1 (1 / 10) :=
    ⟨isMaximalMonotone_zero,
      fun x y ↦ by rw [RCLike.inner_apply, conj_trivial]; exact mul_self_nonneg (x - y),
      zero_le_one,
      fun x y ↦ by rw [real_metricNormInv_id, real_metricNorm_id, one_mul]; rfl,
      by norm_num, real_isMetricCocoercive_linear (by norm_num), ⟨0, hzer⟩⟩
  have hM : MomentumKernelAssumption isMetricOperator_id err1bM err1bGamma err1bL (1 / 10) := by
    refine ⟨by norm_num, hγ_ge, hL_nn, hL_lt, fun k x y ↦ ?_⟩
    have hk := (hγ_pos k).ne'
    have hdiff : err1bGamma k • err1bM k x - ContinuousLinearMap.id ℝ ℝ x -
        (err1bGamma k • err1bM k y - ContinuousLinearMap.id ℝ ℝ y) =
        -(err1bL k * (x - y)) := by
      simp only [err1bM, ContinuousLinearMap.id_apply, smul_eq_mul]
      field_simp [hk]
      ring
    rw [hdiff, real_metricNormInv_id, real_metricNorm_id, abs_neg, abs_mul,
      abs_of_nonneg (hL_nn k)]
  have hseq : IsSFRBSSeq (ContinuousLinearMap.id ℝ ℝ) (ofFun 0) id
      (fun x : ℝ ↦ (1 / 10 : ℝ) * x) err1bM err1bGamma 1 0 0 err1bX err1bU := by
    refine ⟨rfl, rfl, fun k ↦ ?_, fun k ↦ rfl⟩
    rw [mem_ofFun_iff, Pi.zero_apply, ← err1bState_fst k]
    have hk := (hγ_pos k).ne'
    have hLk : 1 - err1bL k ≠ 0 := sub_ne_zero.mpr (hL_lt k).ne'
    simp only [err1bX, err1bU, err1bState, err1bM, id_eq, smul_eq_mul]
    field_simp [hk, hLk]
    ring
  have hx0 : err1bX 0 = 0 := rfl
  have hx1 : err1bX 1 = 2 / 15 := by
    simp only [err1bX, err1bState, err1bM, err1bGamma, err1bL]; norm_num
  have hu1 : err1bU 1 = -1 / 30 := by
    simp only [err1bU, err1bState, err1bM, err1bGamma, err1bL]; norm_num
  refine ⟨err1bX, err1bU, hThree, hM, hseq, hzer,
    by simp only [err1bL, err1bGamma]; norm_num, ?_⟩
  simp only [sfrbsPsi_def, real_metricNorm_id_sq, seqPrev_succ, hx0, hx1, hu1, err1bGamma, err1bL,
    RCLike.inner_apply, conj_trivial]
  norm_num

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def vec2Of (a b : ℝ) : Vec2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

private lemma vec2Of_zero (a b : ℝ) : vec2Of a b 0 = a := rfl
private lemma vec2Of_one (a b : ℝ) : vec2Of a b 1 = b := rfl

private lemma vec2_inner_eq (x y : Vec2) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

private lemma vec2_norm_sq_eq (x : Vec2) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, vec2_inner_eq]
  ring

private noncomputable def rot90 : Vec2 → Vec2 :=
  fun x ↦ vec2Of (-x 1) (x 0)

private lemma rot90_zero (x : Vec2) : rot90 x 0 = -x 1 := rfl
private lemma rot90_one (x : Vec2) : rot90 x 1 = x 0 := rfl

private lemma rot90_sub (x y : Vec2) : rot90 (x - y) = rot90 x - rot90 y := by
  ext i; fin_cases i <;> simp [rot90, vec2Of_zero, vec2Of_one, sub_eq_add_neg, add_comm]

private lemma rot90_inner_self (x : Vec2) : ⟪rot90 x, x⟫_ℝ = 0 := by
  rw [vec2_inner_eq, rot90_zero, rot90_one]; ring

private lemma rot90_norm_sq (x : Vec2) : ‖rot90 x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [vec2_norm_sq_eq, vec2_norm_sq_eq, rot90_zero, rot90_one]; ring

private noncomputable def err2Gamma : ℕ → ℝ
  | 0 => 1 / 40
  | 1 => 19 / 20
  | k + 2 => err2Gamma k

private lemma err2Gamma_even (m : ℕ) : err2Gamma (2 * m) = 1 / 40 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]
    exact ih

private lemma err2Gamma_odd (m : ℕ) : err2Gamma (2 * m + 1) = 19 / 20 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega]
    exact ih

private noncomputable def err2State : ℕ → Vec2 × Vec2
  | 0 => (0, vec2Of 1 0)
  | k + 1 =>
    let st := err2State k
    let xNext := (1 / (1 + err2Gamma k * (1 / 1000 : ℝ))) •
      ((1 - err2Gamma k * (1 / 1000 : ℝ)) • st.2 -
        (2 * err2Gamma k) • rot90 st.2 + err2Gamma k • rot90 st.1)
    (st.2, xNext)

private noncomputable def err2X (k : ℕ) : Vec2 :=
  (err2State k).2

private lemma err2State_fst (k : ℕ) :
    (err2State k).1 = seqPrev 0 err2X k := by
  cases k <;> rfl

private lemma err2X_zero : err2X 0 = vec2Of 1 0 := rfl

private lemma err2X_succ (k : ℕ) :
    err2X (k + 1) = (1 / (1 + err2Gamma k * (1 / 1000 : ℝ))) •
      ((1 - err2Gamma k * (1 / 1000 : ℝ)) • err2X k -
        (2 * err2Gamma k) • rot90 (err2X k) +
        err2Gamma k • rot90 (seqPrev 0 err2X k)) := by
  simp only [err2X, err2State, err2State_fst]

private lemma err2X_step1_norm_sq (m : ℕ) :
    ‖err2X (2 * m + 1)‖ ^ 2 ≤
      (5 / 2 : ℝ) * ‖err2X (2 * m)‖ ^ 2 + (1 / 2 : ℝ) * ‖seqPrev 0 err2X (2 * m)‖ ^ 2 := by
  have hstep : err2X (2 * m + 1) =
      (40000 / 40001 : ℝ) •
        ((39999 / 40000 : ℝ) • err2X (2 * m) - (1 / 20 : ℝ) • rot90 (err2X (2 * m)) +
          (1 / 40 : ℝ) • rot90 (seqPrev 0 err2X (2 * m))) := by
    rw [err2X_succ, err2Gamma_even]; norm_num
  set a := err2X (2 * m)
  set b := seqPrev 0 err2X (2 * m)
  have h0 : err2X (2 * m + 1) 0 = (40000 / 40001 : ℝ) *
      ((39999 / 40000 : ℝ) * a 0 + (1 / 20 : ℝ) * a 1 - (1 / 40 : ℝ) * b 1) := by
    rw [hstep]
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, rot90_zero]
    ring
  have h1 : err2X (2 * m + 1) 1 = (40000 / 40001 : ℝ) *
      ((39999 / 40000 : ℝ) * a 1 - (1 / 20 : ℝ) * a 0 + (1 / 40 : ℝ) * b 0) := by
    rw [hstep]
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, rot90_one]
  rw [vec2_norm_sq_eq, vec2_norm_sq_eq, vec2_norm_sq_eq, h0, h1]
  have s1 := sq_nonneg (a 0 + b 1)
  have s2 := sq_nonneg (a 1 - b 0)
  have s3 := sq_nonneg (a 0 + b 0)
  have s4 := sq_nonneg (a 1 + b 1)
  have ha0 := sq_nonneg (a 0)
  have ha1 := sq_nonneg (a 1)
  have hb0 := sq_nonneg (b 0)
  have hb1 := sq_nonneg (b 1)
  ring_nf at s1 s2 s3 s4 ⊢
  linarith

private lemma err2X_step2_norm_sq (m : ℕ) :
    (4 / 3 : ℝ) * ‖err2X (2 * m)‖ ^ 2 - (1 / 50 : ℝ) * ‖seqPrev 0 err2X (2 * m)‖ ^ 2 ≤
      ‖err2X (2 * (m + 1))‖ ^ 2 := by
  have hstep1 : err2X (2 * m + 1) =
      (40000 / 40001 : ℝ) •
        ((39999 / 40000 : ℝ) • err2X (2 * m) - (1 / 20 : ℝ) • rot90 (err2X (2 * m)) +
          (1 / 40 : ℝ) • rot90 (seqPrev 0 err2X (2 * m))) := by
    rw [err2X_succ, err2Gamma_even]; norm_num
  have hstep2 : err2X (2 * (m + 1)) =
      (20000 / 20019 : ℝ) •
        ((19981 / 20000 : ℝ) • err2X (2 * m + 1) - (19 / 10 : ℝ) • rot90 (err2X (2 * m + 1)) +
          (19 / 20 : ℝ) • rot90 (err2X (2 * m))) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, err2X_succ, err2Gamma_odd, seqPrev_succ]
    norm_num
  set a := err2X (2 * m)
  set b := seqPrev 0 err2X (2 * m)
  have h10 : err2X (2 * m + 1) 0 = (40000 / 40001 : ℝ) *
      ((39999 / 40000 : ℝ) * a 0 + (1 / 20 : ℝ) * a 1 - (1 / 40 : ℝ) * b 1) := by
    rw [hstep1]
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, rot90_zero]
    ring
  have h11 : err2X (2 * m + 1) 1 = (40000 / 40001 : ℝ) *
      ((39999 / 40000 : ℝ) * a 1 - (1 / 20 : ℝ) * a 0 + (1 / 40 : ℝ) * b 0) := by
    rw [hstep1]
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, rot90_one]
  have h20 : err2X (2 * (m + 1)) 0 = (20000 / 20019 : ℝ) *
      ((19981 / 20000 : ℝ) * err2X (2 * m + 1) 0 + (19 / 10 : ℝ) * err2X (2 * m + 1) 1 -
        (19 / 20 : ℝ) * a 1) := by
    rw [hstep2]
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, rot90_zero]
    ring
  have h21 : err2X (2 * (m + 1)) 1 = (20000 / 20019 : ℝ) *
      ((19981 / 20000 : ℝ) * err2X (2 * m + 1) 1 - (19 / 10 : ℝ) * err2X (2 * m + 1) 0 +
        (19 / 20 : ℝ) * a 0) := by
    rw [hstep2]
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, rot90_one]
  rw [vec2_norm_sq_eq, vec2_norm_sq_eq, vec2_norm_sq_eq, h20, h21, h10, h11]
  have s1 := sq_nonneg (5 * a 0 + b 0)
  have s2 := sq_nonneg (5 * a 0 - b 0)
  have s3 := sq_nonneg (5 * a 1 + b 1)
  have s4 := sq_nonneg (5 * a 1 - b 1)
  have s5 := sq_nonneg (5 * a 0 + b 1)
  have s6 := sq_nonneg (5 * a 0 - b 1)
  have s7 := sq_nonneg (5 * a 1 + b 0)
  have s8 := sq_nonneg (5 * a 1 - b 0)
  have ha0 := sq_nonneg (a 0)
  have ha1 := sq_nonneg (a 1)
  have hb0 := sq_nonneg (b 0)
  have hb1 := sq_nonneg (b 1)
  ring_nf at s1 s2 s3 s4 s5 s6 s7 s8 ⊢
  linarith

private lemma err2X_even_growth (m : ℕ) :
    (5 / 4 : ℝ) ^ m ≤ ‖err2X (2 * m)‖ ^ 2 ∧
    ‖seqPrev 0 err2X (2 * m)‖ ^ 2 ≤ 4 * ‖err2X (2 * m)‖ ^ 2 := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, seqPrev_zero, err2X_zero, vec2_norm_sq_eq, vec2_norm_sq_eq]
    simp [vec2Of_zero, vec2Of_one]
  | succ m ih =>
    rcases ih with ⟨hx_pow, hy_le⟩
    have hprev : seqPrev 0 err2X (2 * (m + 1)) = err2X (2 * m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]; rfl
    have h1 := err2X_step1_norm_sq m
    have h2 := err2X_step2_norm_sq m
    have hX_nn : 0 ≤ ‖err2X (2 * m)‖ ^ 2 := sq_nonneg _
    rw [hprev]
    have hx_step : (5 / 4 : ℝ) * ‖err2X (2 * m)‖ ^ 2 ≤ ‖err2X (2 * (m + 1))‖ ^ 2 := by
      linarith
    have hx_ge : (5 / 4 : ℝ) ^ (m + 1) ≤ ‖err2X (2 * (m + 1))‖ ^ 2 := by
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left hx_pow (by norm_num)).trans hx_step
    exact ⟨hx_ge, by linarith⟩

/-- **Erratum 2 (`momentum.tex:379-531`)**: both Theorem 3.1
and Theorem 3.2 fail when $\gamma_k$ is allowed to vary, even when $A$ is $(1/1000)$-strongly
monotone, $B$ is a $1$-Lipschitz skew-symmetric rotation, $C$ is $(1/1000)$-cocoercive, and
condition Eq. (18) holds uniformly with margin $\ge 1/100 > 0$: the iterates grow
exponentially ($\|x_{2m}\|^2 \ge (5/4)^m \ge 1$) and fail to converge to the unique zero $0$. -/
theorem theorem2_linear1_fails_for_periodic_varying_gamma :
    let H := EuclideanSpace ℝ (Fin 2)
    let S : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
    let A : H → Set H := ofFun fun x ↦ (1 / 1000 : ℝ) • x
    let B : H → H := fun x ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-x 1, x 0]
    let C : H → H := fun x ↦ (1 / 1000 : ℝ) • x
    let L : ℕ → ℝ := fun _ ↦ 0
    ∃ (γSeq : ℕ → ℝ) (x₀ : H) (x u : ℕ → H),
      ThreeOperatorAssumption (isMetricOperator_id (H := H)) A B C 1 (1 / 1000) ∧
      IsSetMetricStronglyMonotone (isMetricOperator_id (H := H)) (1 / 1000) A ∧
      MomentumKernelAssumption (isMetricOperator_id (H := H))
        (fun k z ↦ (γSeq k)⁻¹ • z) γSeq L (1 / 40) ∧
      IsSFRBSSeq S A B C (fun k z ↦ (γSeq k)⁻¹ • z) γSeq (0 : H) x₀ (0 : H) x u ∧
      zeroSet (opAdd A (ofFun fun z ↦ B z + C z)) = {(0 : H)} ∧
      (∀ k : ℕ, 1 ≤ k →
        1 - L (k - 1) - L k - γSeq k * 1 - γSeq (k + 1) * 1 -
          γSeq k * (1 / 1000) / 2 ≥ 1 / 100) ∧
      (∀ m : ℕ, (5 / 4 : ℝ) ^ m ≤ ‖x (2 * m)‖ ^ 2) ∧
      ¬ Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H 0)) ∧
      ¬ ∃ K ≥ 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖x k - 0‖ ≤ K * r ^ k := by
  dsimp only
  have hγ_pos : ∀ k, 0 < err2Gamma k := fun k ↦ by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, err2Gamma_even]; norm_num
    · rw [err2Gamma_odd]; norm_num
  have hγ_ge : ∀ k, (1 / 40 : ℝ) ≤ err2Gamma k := fun k ↦ by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, err2Gamma_even]
    · rw [err2Gamma_odd]; norm_num
  have hA_sm : IsSetMetricStronglyMonotone isMetricOperator_id (1 / 1000)
      (ofFun fun x : Vec2 ↦ (1 / 1000 : ℝ) • x) := by
    intro x y u' v' hu' hv'
    rw [mem_ofFun_iff] at hu' hv'
    subst hu' hv'
    rw [metricNorm_sq isMetricOperator_id, ContinuousLinearMap.id_apply, real_inner_comm,
      ← smul_sub, real_inner_smul_left]
  have hThree : ThreeOperatorAssumption isMetricOperator_id
      (ofFun fun x : Vec2 ↦ (1 / 1000 : ℝ) • x) rot90
      (fun x : Vec2 ↦ (1 / 1000 : ℝ) • x) 1 (1 / 1000) := by
    refine ⟨isMaximalMonotone_ofFun_of_continuous
      (fun x y ↦ by
        rw [← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]; positivity)
      (continuous_id.const_smul (1 / 1000 : ℝ)),
      fun x y ↦ by rw [← rot90_sub]; exact (rot90_inner_self (x - y)).ge,
      zero_le_one, ?_, by norm_num, ?_, ?_⟩
    · intro x y
      have h1 := metricNorm_metricInv_apply isMetricOperator_id (rot90 x - rot90 y)
      rw [ContinuousLinearMap.id_apply] at h1
      rw [h1, one_mul, metricNorm_def, metricNorm_def, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        ← rot90_sub, rot90_norm_sq]
    · intro x y
      have h1 := metricNorm_metricInv_apply isMetricOperator_id
        ((1 / 1000 : ℝ) • x - (1 / 1000 : ℝ) • y)
      rw [ContinuousLinearMap.id_apply] at h1
      rw [h1, metricNorm_def, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
        ← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000), Real.sqrt_sq (by positivity)]
      nlinarith [sq_nonneg ‖x - y‖]
    · refine ⟨0, ?_⟩
      rw [mem_zeroSet_iff, mem_opAdd_iff]
      refine ⟨0, by simp, 0, ?_, by simp⟩
      ext i; fin_cases i <;> simp [rot90, vec2Of_zero, vec2Of_one]
  have hM : MomentumKernelAssumption isMetricOperator_id
      (fun k (x : Vec2) ↦ (err2Gamma k)⁻¹ • x) err2Gamma (fun _ ↦ 0) (1 / 40) := by
    refine ⟨by norm_num, hγ_ge, fun _ ↦ le_rfl, fun _ ↦ zero_lt_one, fun k x y ↦ ?_⟩
    have hk := (hγ_pos k).ne'
    have hzero : err2Gamma k • ((err2Gamma k)⁻¹ • x) - ContinuousLinearMap.id ℝ Vec2 x -
        (err2Gamma k • ((err2Gamma k)⁻¹ • y) - ContinuousLinearMap.id ℝ Vec2 y) = (0 : Vec2) := by
      simp only [ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hk, one_smul, sub_self]
    rw [hzero, metricNorm_zero, zero_mul]
  have hseq : IsSFRBSSeq (ContinuousLinearMap.id ℝ Vec2)
      (ofFun fun x : Vec2 ↦ (1 / 1000 : ℝ) • x) rot90
      (fun x : Vec2 ↦ (1 / 1000 : ℝ) • x) (fun k x ↦ (err2Gamma k)⁻¹ • x) err2Gamma
      0 (vec2Of 1 0) 0 err2X (fun _ ↦ 0) := by
    refine ⟨rfl, rfl, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [mem_ofFun_iff, err2X_succ]
      have hk := (hγ_pos k).ne'
      have hden : (1 + err2Gamma k * (1 / 1000 : ℝ)) ≠ 0 := by
        have := hγ_pos k; linarith
      have hden2 : (1000 + err2Gamma k) ≠ 0 := by
        have := hγ_pos k; linarith
      simp only [smul_zero, add_zero, smul_sub, smul_add, smul_smul]
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hk, hden, hden2]
      ring
    · have hk := (hγ_pos k).ne'
      simp only [ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hk, one_smul, sub_self]
  have hzer : zeroSet (opAdd (ofFun fun x : Vec2 ↦ (1 / 1000 : ℝ) • x)
      (ofFun fun x ↦ rot90 x + (1 / 1000 : ℝ) • x)) = {(0 : Vec2)} := by
    ext x
    simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff, mem_singleton_iff, exists_eq_left]
    constructor
    · intro hsum
      have hx0 := congr_arg (fun v : Vec2 ↦ v 0) hsum
      have hx1 := congr_arg (fun v : Vec2 ↦ v 1) hsum
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, rot90_zero, rot90_one,
        smul_eq_mul] at hx0 hx1
      ext i; fin_cases i <;> simp <;> linarith
    · rintro rfl; ext i; fin_cases i <;> simp [rot90, vec2Of_zero, vec2Of_one]
  have hcond : ∀ k : ℕ, 1 ≤ k →
      1 - (0 : ℝ) - 0 - err2Gamma k * 1 - err2Gamma (k + 1) * 1 -
        err2Gamma k * (1 / 1000) / 2 ≥ 1 / 100 := by
    intro k _
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, err2Gamma_even, err2Gamma_odd]; norm_num
    · rw [err2Gamma_odd, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, err2Gamma_even]; norm_num
  have hnot_weak : ¬ Tendsto (fun k ↦ toWeakSpace ℝ Vec2 (err2X k)) atTop
      (𝓝 (toWeakSpace ℝ Vec2 0)) := by
    intro hweak
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak
    have h0 := hweak (EuclideanSpace.proj 0)
    have h1 := hweak (EuclideanSpace.proj 1)
    simp only [map_zero] at h0 h1
    have hnorm0 : Tendsto (fun k ↦ ‖err2X k‖ ^ 2) atTop (𝓝 0) := by
      have hlim := ((h0.pow 2).add (h1.pow 2)).congr fun k ↦ (vec2_norm_sq_eq (err2X k)).symm
      simpa using hlim
    have h2m : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun _ _ hab ↦ Nat.mul_le_mul_left 2 hab)
        fun b ↦ ⟨b, by omega⟩
    have heven := hnorm0.comp h2m
    rw [tendsto_order] at heven
    obtain ⟨N, hN⟩ := eventually_atTop.mp (heven.2 (1 / 2) (by norm_num))
    have hge := (err2X_even_growth N).1
    have h1N : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have hlt := hN N le_rfl
    dsimp only [Function.comp_apply] at hlt
    linarith
  have hnot_rlin : ¬ ∃ K ≥ 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ k : ℕ, ‖err2X k - 0‖ ≤ K * r ^ k := by
    rintro ⟨K, hK, r, ⟨hr0, hr1⟩, hbd⟩
    have hlim : Tendsto (fun m ↦ K * (r ^ 2) ^ m) atTop (𝓝 0) := by
      have hr2 : r ^ 2 < 1 := by nlinarith
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hr2).const_mul K
    rw [tendsto_order] at hlim
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.2 (1 / 2) (by norm_num))
    have h1 := hbd (2 * N)
    rw [sub_zero, pow_mul] at h1
    have h2 := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5 / 4)) (err2X_even_growth N).1
    have h3 : 1 ≤ ‖err2X (2 * N)‖ := by nlinarith [norm_nonneg (err2X (2 * N))]
    have h4 := hN N le_rfl
    linarith
  exact ⟨err2Gamma, vec2Of 1 0, err2X, fun _ ↦ 0,
    hThree, hA_sm, hM, hseq, hzer, hcond, fun m ↦ (err2X_even_growth m).1, hnot_weak, hnot_rlin⟩

end Erratum1And2

section Erratum3

private noncomputable def err3X : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 3 / 4
  | k + 3 => err3X (k + 2) - (1 / 4 : ℝ) * err3X (k + 2)

private noncomputable def err3Y : ℕ → ℝ :=
  fun k ↦ 2 * err3X k - seqPrev 0 err3X k

private noncomputable def err3U : ℕ → ℝ
  | 0 => 1
  | _ + 1 => 0

/-- **Erratum 3 (`momentum.tex:564-576`)**: Lemma 3.2 (Eq. (25)) fails at
$k = 1$ for arbitrary initial $u_0 \in \mathcal{H}$ (here $u_0 = 1$, $x_{-1} = x_0 = y_{-1} = 0$,
$\gamma = 1/4$, $\varepsilon_2 = 1$). -/
theorem lemma3_fails_at_k_eq_one :
    let S := ContinuousLinearMap.id ℝ ℝ
    let A : ℝ → Set ℝ := ofFun 0
    let B : ℝ → ℝ := 0
    let C : ℝ → ℝ := id
    let M : ℕ → ℝ → ℝ := fun _ x ↦ (1 / 4 : ℝ)⁻¹ * x
    let L : ℕ → ℝ := fun _ ↦ 0
    let γ : ℝ := 1 / 4
    let ε₂ : ℝ := 1
    ∃ x y u : ℕ → ℝ,
      ThreeOperatorAssumption isMetricOperator_id A B C 0 1 ∧
      MomentumKernelAssumption isMetricOperator_id M (fun _ ↦ γ) L γ ∧
      IsSRFBSSeq S A B C M γ 0 x y u ∧
      x 0 = 0 ∧ u 0 = 1 ∧
      (0 : ℝ) ∈ zeroSet (opAdd A (ofFun fun z ↦ B z + C z)) ∧
      srfbsGamma isMetricOperator_id B γ 0 0 x y u 2 0 +
        (2 - (1 + 2 * ε₂) * γ * 1 / 2 - L 0) * metricNorm S (x 2 - x 1) ^ 2 +
        metricNorm S (x 2 - y 1) ^ 2 >
      srfbsGamma isMetricOperator_id B γ 0 0 x y u 1 0 +
        (1 + 2 * L 0 + γ * 1 / ε₂ + γ * 0 * (Real.sqrt 2 + 1)) *
          metricNorm S (x 1 - seqPrev 0 x 1) ^ 2 +
        L (1 - 2) * metricNorm S (seqPrev 0 x 1 - seqPrev 0 x (1 - 2)) ^ 2 +
        γ * 0 * metricNorm S (x 1 - seqPrev 0 y 1) ^ 2 +
        (Real.sqrt 2 * (γ * 0) + L 0 + L (1 - 2)) * metricNorm S (x 2 - y 1) ^ 2 := by
  dsimp only
  have hzer : (0 : ℝ) ∈ zeroSet (opAdd (ofFun (0 : ℝ → ℝ))
      (ofFun fun z : ℝ ↦ (0 : ℝ → ℝ) z + id z)) := by
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    refine ⟨0, rfl, 0, ?_, by norm_num⟩
    rw [mem_ofFun_iff]
    norm_num
  have hThree : ThreeOperatorAssumption isMetricOperator_id (ofFun (0 : ℝ → ℝ)) 0 id 0 1 :=
    ⟨isMaximalMonotone_zero, fun _ _ ↦ by simp, le_rfl,
      fun _ _ ↦ by simp [metricNorm_zero], zero_lt_one,
      by simpa using real_isMetricCocoercive_linear zero_lt_one, ⟨0, hzer⟩⟩
  have hM : MomentumKernelAssumption isMetricOperator_id
      (fun _ (x : ℝ) ↦ (1 / 4 : ℝ)⁻¹ * x) (fun _ ↦ 1 / 4) (fun _ ↦ 0) (1 / 4) := by
    refine ⟨by norm_num, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ zero_lt_one, fun _ x y ↦ ?_⟩
    have hzero : (1 / 4 : ℝ) • ((1 / 4 : ℝ)⁻¹ * x) - ContinuousLinearMap.id ℝ ℝ x -
        ((1 / 4 : ℝ) • ((1 / 4 : ℝ)⁻¹ * y) - ContinuousLinearMap.id ℝ ℝ y) = (0 : ℝ) := by
      simp only [ContinuousLinearMap.id_apply, smul_eq_mul]; ring
    rw [hzero, metricNorm_zero, zero_mul]
  have hseq : IsSRFBSSeq (ContinuousLinearMap.id ℝ ℝ) (ofFun 0) 0 id
      (fun _ x ↦ (1 / 4 : ℝ)⁻¹ * x) (1 / 4) 0 err3X err3Y err3U := by
    intro k
    refine ⟨by simp [err3Y], ?_, ?_⟩
    · rw [mem_ofFun_iff]
      rcases k with _ | _ | k
      · simp [err3X, err3U]
      · simp [err3X, err3U]; norm_num
      · simp only [err3X, err3U, Pi.zero_apply, id_eq, smul_eq_mul]; ring
    · rcases k with _ | k <;> simp [err3U, smul_eq_mul]
  refine ⟨err3X, err3Y, err3U, hThree, hM, hseq, rfl, rfl, hzer, ?_⟩
  simp only [srfbsGamma_def, real_metricNorm_id_sq, seqPrev_succ, seqPrev_zero,
    err3X, err3Y, err3U, Pi.zero_apply, RCLike.inner_apply, conj_trivial]
  norm_num

end Erratum3

section Erratum4

/-- **Erratum 4(i) (Remark 3.1(iii), `momentum.tex:445-448`)**: when $A_2$ is only
$L$-Lipschitz (without assuming $A_2$ is monotone) and $B$ is monotone, the sum $D = A_2 + B$ need
not be monotone. -/
theorem remark1_iii_sum_not_monotone :
    IsMetricLipschitz isMetricOperator_id 1 (Neg.neg : ℝ → ℝ) ∧
    LipschitzWith 1 (Neg.neg : ℝ → ℝ) ∧
    IsMonotoneOperator (0 : ℝ → ℝ) ∧
    ¬ IsMonotoneOperator (fun x : ℝ ↦ Neg.neg x + (0 : ℝ → ℝ) x) := by
  refine ⟨fun x y ↦ ?_, LipschitzWith.id.neg, fun _ _ ↦ by simp, fun hmono ↦ ?_⟩
  · rw [real_metricNormInv_id, real_metricNorm_id, one_mul, neg_sub_neg, abs_sub_comm]
  · have h := hmono (1 : ℝ) 0
    simp only [Pi.zero_apply, add_zero, sub_zero, neg_zero, RCLike.inner_apply, conj_trivial] at h
    linarith

private noncomputable def err4X : ℕ → ℝ
  | 0 => 1
  | 1 => 17 / 10
  | k + 2 => (3 / 5 : ℝ) * err4X (k + 1) + (11 / 10 : ℝ) * err4X k

private lemma err4X_step (k : ℕ) :
    err4X (k + 1) = (3 / 5 : ℝ) * err4X k + (11 / 10 : ℝ) * seqPrev 1 err4X k := by
  rcases k with _ | k
  · simp [err4X, seqPrev_zero]; norm_num
  · simp [err4X, seqPrev_succ]

private lemma err4X_ratio_bounds (k : ℕ) :
    1 ≤ err4X k ∧ (6 / 5 : ℝ) * err4X k ≤ err4X (k + 1) ∧
      err4X (k + 1) ≤ (17 / 10 : ℝ) * err4X k := by
  induction k with
  | zero =>
    simp only [err4X]; norm_num
  | succ k ih =>
    rcases ih with ⟨hk1, hk_lo, hk_hi⟩
    have hstep : err4X (k + 1 + 1) = (3 / 5 : ℝ) * err4X (k + 1) + (11 / 10 : ℝ) * err4X k := rfl
    rw [hstep]
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma err4X_geom_growth (k : ℕ) :
    (6 / 5 : ℝ) ^ k ≤ err4X k := by
  induction k with
  | zero =>
    simp [err4X]
  | succ k ih =>
    have hlo := (err4X_ratio_bounds k).2.1
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans hlo

/-- **Erratum 4(ii) (Remark 3.2(ii), Eq. (41), `momentum.tex:807-815`)**: the
printed four-operator update $x_{k+1} = J_{\gamma A_1}(x_k - 2\gamma A_2 x_k - \gamma B y_k -
\gamma C y_k + A_2 x_{k-1})$ diverges exponentially to $+\infty$ for $A_1 = 0$, $A_2 = \mathrm{Id}$,
$B = 0$, $C = \mathrm{Id}$, $\gamma = 1/10$, $x_{-1} = x_0 = 1$, never converging to the unique
zero $0$ of $A_1 + A_2 + B + C$. -/
theorem remark2_ii_printed_diverges :
    let A₁ : ℝ → Set ℝ := ofFun 0
    let A₂ : ℝ → ℝ := id
    let B : ℝ → ℝ := 0
    let C : ℝ → ℝ := id
    let γ : ℝ := 1 / 10
    ∃ x y : ℕ → ℝ,
      x 0 = 1 ∧
      zeroSet (opAdd (opAdd A₁ (ofFun A₂)) (ofFun fun z ↦ B z + C z)) = {(0 : ℝ)} ∧
      (∀ k : ℕ,
        y k = (2 : ℝ) • x k - seqPrev 1 x k ∧
        x (k + 1) = resolvent A₁ γ
          (x k - (2 * γ) • A₂ (x k) - γ • B (y k) - γ • C (y k) +
            A₂ (seqPrev 1 x k))) ∧
      (∀ k : ℕ, 1 ≤ x k) ∧
      (∀ k : ℕ, 1 ≤ k → (6 / 5 : ℝ) * x k ≤ x (k + 1)) ∧
      Tendsto x atTop atTop := by
  dsimp only
  refine ⟨err4X, fun k ↦ (2 : ℝ) • err4X k - seqPrev 1 err4X k,
    rfl, ?_, fun k ↦ ⟨rfl, ?_⟩, fun k ↦ (err4X_ratio_bounds k).1,
    fun k _ ↦ (err4X_ratio_bounds k).2.1, ?_⟩
  · ext x
    simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff, mem_singleton_iff,
      exists_eq_left, Pi.zero_apply, id_eq, zero_add]
    constructor
    · rintro ⟨u, rfl, hux⟩; linarith
    · rintro rfl; exact ⟨0, rfl, by norm_num⟩
  · rw [real_resolvent_zero, err4X_step k]
    simp only [id_eq, Pi.zero_apply, smul_eq_mul, mul_zero, sub_zero]
    ring
  · exact tendsto_atTop_mono err4X_geom_growth
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

end Erratum4

section Erratum5And6

/-- **Erratum 5 (`momentum.tex:1059-1074`)**: whenever $\mu > 0$ and
$1 - (1 + \varepsilon_6)\gamma^2\mu^2 > 0$, the step-size condition (iii) of Theorem 3.5 forces
$\nu_k < 0$, making conditions (i) and (iii) mutually inconsistent. -/
theorem theorem4_conditions_inconsistent
    {μ β α ε₅ ε₆ ε₇ γ : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hα : 0 < α)
    (hε₅ : 0 < ε₅) (hε₆ : 0 < ε₆) (hγ : 0 < γ)
    (hdenom : 0 < 1 - (1 + ε₆) * γ ^ 2 * μ ^ 2)
    {L : ℕ → ℝ} (hL : ∀ k, 0 ≤ L k) (k : ℕ)
    (hiii : max ε₇ (Real.sqrt ((1 - ε₇ * μ * (ε₅ * μ + 1)) / ((1 + ε₆) * μ ^ 2))) ≤ γ) :
    orfbsNu μ β γ ε₅ ε₆ α L k < 0 := by
  have hε₇_le : ε₇ ≤ γ := le_trans (le_max_left _ _) hiii
  have hsqrt_le : Real.sqrt ((1 - ε₇ * μ * (ε₅ * μ + 1)) / ((1 + ε₆) * μ ^ 2)) ≤ γ :=
    le_trans (le_max_right _ _) hiii
  have hsq_le : (1 - ε₇ * μ * (ε₅ * μ + 1)) / ((1 + ε₆) * μ ^ 2) ≤ γ ^ 2 :=
    (Real.sqrt_le_iff.mp hsqrt_le).2
  have hden_pos : 0 < (1 + ε₆) * μ ^ 2 := by positivity
  have hmul : 1 - ε₇ * μ * (ε₅ * μ + 1) ≤ γ ^ 2 * ((1 + ε₆) * μ ^ 2) :=
    (div_le_iff₀ hden_pos).mp hsq_le
  have hprod_pos : 0 < μ * (ε₅ * μ + 1) := by positivity
  have hmono : ε₇ * (μ * (ε₅ * μ + 1)) ≤ γ * (μ * (ε₅ * μ + 1)) :=
    mul_le_mul_of_nonneg_right hε₇_le hprod_pos.le
  have hnum_gt : 1 - (1 + ε₆) * γ ^ 2 * μ ^ 2 < α + γ * μ * (ε₅ * μ + 1) := by
    linarith [show γ ^ 2 * ((1 + ε₆) * μ ^ 2) = (1 + ε₆) * γ ^ 2 * μ ^ 2 by ring,
      show ε₇ * (μ * (ε₅ * μ + 1)) = ε₇ * μ * (ε₅ * μ + 1) by ring,
      show γ * (μ * (ε₅ * μ + 1)) = γ * μ * (ε₅ * μ + 1) by ring]
  have hfrac1 : 1 < (α + γ * μ * (ε₅ * μ + 1)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) :=
    (one_lt_div hdenom).mpr hnum_gt
  have hnum_pos : 0 < α + γ * μ * (ε₅ * μ + 1) := by positivity
  have hε₆_gt : 1 < 1 + ε₆⁻¹ := lt_add_of_pos_right 1 (inv_pos.mpr hε₆)
  have hfrac2 : (α + γ * μ * (ε₅ * μ + 1)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) <
      ((α + γ * μ * (ε₅ * μ + 1)) * (1 + ε₆⁻¹)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) :=
    div_lt_div_of_pos_right (lt_mul_of_one_lt_right hnum_pos hε₆_gt) hdenom
  rw [orfbsNu_apply]
  have hLk1 := hL (k - 1)
  have hLk := hL k
  have h1 : 0 ≤ γ * L k ^ 2 * μ := by positivity
  have h2 : 0 < γ * β / 2 := by positivity
  have h3 : 0 < γ / ε₅ := by positivity
  linarith

/-- **Erratum 6 (`momentum.tex:1186-1200`)**: the lower bound
$\alpha > 1 - (1 + \varepsilon_6)\gamma^2\mu^2 - \gamma\mu(\varepsilon_5\mu + 1)$ in Theorem 3.6
forces $\nu_k < 0$, directly contradicting Theorem 3.5(i) ($\nu_k \ge \varepsilon > 0$). -/
theorem linear3_alpha_lower_bound_inconsistent
    {μ β α ε₅ ε₆ γ : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hα : 0 < α)
    (hε₅ : 0 < ε₅) (hε₆ : 0 < ε₆) (hγ : 0 < γ)
    (hdenom : 0 < 1 - (1 + ε₆) * γ ^ 2 * μ ^ 2)
    {L : ℕ → ℝ} (hL : ∀ k, 0 ≤ L k) (k : ℕ)
    (halpha : α > 1 - (1 + ε₆) * γ ^ 2 * μ ^ 2 - γ * μ * (ε₅ * μ + 1)) :
    orfbsNu μ β γ ε₅ ε₆ α L k < 0 := by
  have hnum_gt : 1 - (1 + ε₆) * γ ^ 2 * μ ^ 2 < α + γ * μ * (ε₅ * μ + 1) := by linarith
  have hfrac1 : 1 < (α + γ * μ * (ε₅ * μ + 1)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) :=
    (one_lt_div hdenom).mpr hnum_gt
  have hnum_pos : 0 < α + γ * μ * (ε₅ * μ + 1) := by positivity
  have hε₆_gt : 1 < 1 + ε₆⁻¹ := lt_add_of_pos_right 1 (inv_pos.mpr hε₆)
  have hfrac2 : (α + γ * μ * (ε₅ * μ + 1)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) <
      ((α + γ * μ * (ε₅ * μ + 1)) * (1 + ε₆⁻¹)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) :=
    div_lt_div_of_pos_right (lt_mul_of_one_lt_right hnum_pos hε₆_gt) hdenom
  rw [orfbsNu_apply]
  have hLk1 := hL (k - 1)
  have hLk := hL k
  have h1 : 0 ≤ γ * L k ^ 2 * μ := by positivity
  have h2 : 0 < γ * β / 2 := by positivity
  have h3 : 0 < γ / ε₅ := by positivity
  linarith

end Erratum5And6

section JointNonVacuityWitness

private noncomputable def witnessS : Vec2 →L[ℝ] Vec2 :=
  (2 : ℝ) • ContinuousLinearMap.id ℝ Vec2

private lemma witnessS_isMetricOperator : IsMetricOperator witnessS 2 2 := by
  refine ⟨fun x y ↦ ?_, by norm_num, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp [witnessS, real_inner_smul_left, real_inner_smul_right]
  · simp [witnessS, real_inner_smul_right]
  · simp [witnessS, real_inner_smul_right]

private lemma witness_metricNorm_sq (x : Vec2) :
    metricNorm witnessS x ^ 2 = 2 * ‖x‖ ^ 2 := by
  rw [metricNorm_sq witnessS_isMetricOperator]
  simp [witnessS, real_inner_smul_right]

private lemma witness_metricNormInv_sq (x : Vec2) :
    metricNorm (metricInv witnessS_isMetricOperator) x ^ 2 = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  have hSinv := isMetricOperator_metricInv witnessS_isMetricOperator (by norm_num : (0 : ℝ) < 2)
  have hinv_eq : metricInv witnessS_isMetricOperator x = (1 / 2 : ℝ) • x := by
    apply witnessS_isMetricOperator.bijective.injective
    rw [apply_metricInv]
    simp [witnessS, smul_smul]
  rw [metricNorm_sq hSinv, hinv_eq, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- **Joint non-vacuity witness**: on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with metric
operator $S = 2\,\mathrm{Id}$, $A = \mathrm{Id}$ ($1/2$-strongly monotone w.r.t. $S$), $B$ the
$90^\circ$ rotation $(x_0, x_1) \mapsto (-x_1, x_0)$ (monotone, $\mu = 1/2$-Lipschitz w.r.t. $S$),
$C = \mathrm{Id}$ ($\beta = 2$-cocoercive w.r.t. $S$), $M_k = \gamma^{-1} S$ ($L_k = 0$), and
step size $\gamma = 1/20$, all hypotheses of the repaired SFRBS, SRFBS, and ORFBS weak and
$R$-linear convergence theorems hold simultaneously. -/
theorem nontrivial_joint_witness_all_algorithms :
    let H := EuclideanSpace ℝ (Fin 2)
    let S : H →L[ℝ] H := (2 : ℝ) • ContinuousLinearMap.id ℝ H
    let A : H → Set H := ofFun id
    let B : H → H := fun x ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-x 1, x 0]
    let C : H → H := id
    let γ : ℝ := 1 / 20
    let M : ℕ → H → H := fun _ x ↦ γ⁻¹ • S x
    let L : ℕ → ℝ := fun _ ↦ 0
    let μ : ℝ := 1 / 2
    let β : ℝ := 2
    let ρ : ℝ := 1 / 2
    let ε₂ : ℝ := 1
    let ε₅ : ℝ := 1
    let ε₆ : ℝ := 1
    let α : ℝ := 1 / 10
    let ε₇ : ℝ := 1
    ∃ hS : IsMetricOperator S 2 2,
      ThreeOperatorAssumption hS A B C μ β ∧
      IsSetMetricStronglyMonotone hS ρ A ∧
      MomentumKernelAssumption hS M (fun _ ↦ γ) L γ ∧
      (∀ k : ℕ, 1 ≤ k → 1 - L (k - 1) - L k - 2 * γ * μ - γ * β / 2 ≥ 9 / 10) ∧
      (∀ k : ℕ, 2 ≤ k →
        1 - 3 * L k - (2 + ε₂ + 2 * ε₂ ^ 2) * γ * β / (2 * ε₂) - L (k - 1) -
          γ * μ * (Real.sqrt 2 + 1) ≥ 1 / 2 ∧
        1 - L (k - 1) - L (k - 2) - γ * μ * (Real.sqrt 2 + 1) ≥ 1 / 2) ∧
      (0 < ε₅ ∧ 0 < ε₆ ∧ 0 < α ∧ 0 < 1 - (1 + ε₆) * γ ^ 2 * μ ^ 2 ∧
        (∀ k : ℕ, orfbsNu μ β γ ε₅ ε₆ α L k ≥ 1 / 2) ∧
        0 < ε₇ ∧ ε₇ < γ⁻¹ ∧ 2 * γ ^ 2 * ρ * μ ^ 2 * (ε₇⁻¹ - γ) < α) ∧
      (∀ x₀ : H, ∀ x u : ℕ → H, IsSFRBSSeq S A B C M (fun _ ↦ γ) (0 : H) x₀ (0 : H) x u →
        (∃! xStar : H, xStar ∈ zeroSet (opAdd A (ofFun fun z ↦ B z + C z)) ∧
          Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) ∧
        (∃ xStar : H, xStar ∈ zeroSet (opAdd A (ofFun fun z ↦ B z + C z)) ∧
          ∃ K ≥ 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖x k - xStar‖ ≤ K * r ^ k)) ∧
      (∀ x y u : ℕ → H, IsSRFBSSeq S A B C M γ (0 : H) x y u →
        (∃! xStar : H, xStar ∈ zeroSet (opAdd A (ofFun fun z ↦ B z + C z)) ∧
          Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) ∧
        (∃ xStar ∈ zeroSet (opAdd A (ofFun fun z ↦ B z + C z)),
          ∃ K ≥ 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖x k - xStar‖ ≤ K * r ^ k)) := by
  dsimp only
  have hS : IsMetricOperator witnessS 2 2 := witnessS_isMetricOperator
  have hA_max : IsMaximalMonotone (ofFun (id : Vec2 → Vec2)) :=
    isMaximalMonotone_ofFun_of_continuous
      (fun x y ↦ by
        change 0 ≤ ⟪x - y, x - y⟫_ℝ
        rw [real_inner_self_eq_norm_sq]
        exact sq_nonneg _)
      continuous_id
  have hA_sm : IsSetMetricStronglyMonotone hS (1 / 2) (ofFun (id : Vec2 → Vec2)) := by
    intro x y u v hu hv
    rw [mem_ofFun_iff, id_eq] at hu hv
    subst hu hv
    rw [witness_metricNorm_sq, real_inner_self_eq_norm_sq]
    linarith
  have hB_lip : IsMetricLipschitz hS (1 / 2) rot90 := by
    intro x y
    have hsq : metricNorm (metricInv hS) (rot90 x - rot90 y) ^ 2 ≤
        ((1 / 2 : ℝ) * metricNorm witnessS (x - y)) ^ 2 := by
      rw [witness_metricNormInv_sq, mul_pow, witness_metricNorm_sq, ← rot90_sub, rot90_norm_sq]
      ring_nf; exact le_rfl
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (metricNorm_nonneg _ _),
      Real.sqrt_sq (mul_nonneg (by norm_num) (metricNorm_nonneg _ _))] at h1
  have hC_coc : IsMetricCocoercive hS 2 (id : Vec2 → Vec2) := by
    intro x y
    simp only [id_eq]
    rw [witness_metricNormInv_sq, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖x - y‖]
  have hzer : (0 : Vec2) ∈ zeroSet (opAdd (ofFun (id : Vec2 → Vec2))
      (ofFun fun z ↦ rot90 z + id z)) := by
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    refine ⟨0, rfl, 0, ?_, by simp⟩
    ext i; fin_cases i <;> simp [rot90, vec2Of_zero, vec2Of_one]
  have hThree : ThreeOperatorAssumption hS (ofFun (id : Vec2 → Vec2)) rot90 id (1 / 2) 2 :=
    ⟨hA_max, fun x y ↦ by rw [← rot90_sub]; exact (rot90_inner_self (x - y)).ge,
      by norm_num, hB_lip, by norm_num, hC_coc, ⟨0, hzer⟩⟩
  have hM : MomentumKernelAssumption hS
      (fun _ x ↦ (1 / 20 : ℝ)⁻¹ • witnessS x) (fun _ ↦ 1 / 20) (fun _ ↦ 0) (1 / 20) := by
    refine ⟨by norm_num, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ zero_lt_one, fun _ x y ↦ ?_⟩
    have hzero : (1 / 20 : ℝ) • ((1 / 20 : ℝ)⁻¹ • witnessS x) - witnessS x -
        ((1 / 20 : ℝ) • ((1 / 20 : ℝ)⁻¹ • witnessS y) - witnessS y) = (0 : Vec2) := by
      simp only [smul_smul]; norm_num
    rw [hzero, metricNorm_zero, zero_mul]
  have hcond_sfrbs : ∀ k : ℕ, 1 ≤ k →
      1 - (0 : ℝ) - 0 - 2 * (1 / 20) * (1 / 2) - (1 / 20) * 2 / 2 ≥ 9 / 10 := fun _ _ ↦ by
    norm_num
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hcond_srfbs : ∀ k : ℕ, 2 ≤ k →
      1 - 3 * (0 : ℝ) - (2 + 1 + 2 * 1 ^ 2) * (1 / 20) * 2 / (2 * 1) - 0 -
        (1 / 20) * (1 / 2) * (Real.sqrt 2 + 1) ≥ 1 / 2 ∧
      1 - (0 : ℝ) - 0 - (1 / 20) * (1 / 2) * (Real.sqrt 2 + 1) ≥ 1 / 2 := fun _ _ ↦
    ⟨by linarith, by linarith⟩
  have horfbs_cond : 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 / 10 : ℝ) ∧
      0 < 1 - (1 + 1) * (1 / 20 : ℝ) ^ 2 * (1 / 2) ^ 2 ∧
      (∀ k : ℕ, orfbsNu (1 / 2) 2 (1 / 20) 1 1 (1 / 10) (fun _ ↦ 0) k ≥ 1 / 2) ∧
      0 < (1 : ℝ) ∧ (1 : ℝ) < (1 / 20 : ℝ)⁻¹ ∧
      2 * (1 / 20 : ℝ) ^ 2 * (1 / 2) * (1 / 2) ^ 2 * ((1 : ℝ)⁻¹ - 1 / 20) < 1 / 10 := by
    refine ⟨zero_lt_one, zero_lt_one, by norm_num, by norm_num, fun _ ↦ ?_,
      zero_lt_one, by norm_num, by norm_num⟩
    rw [orfbsNu_apply]; norm_num
  refine ⟨hS, hThree, hA_sm, hM, hcond_sfrbs, hcond_srfbs, horfbs_cond, ?_, ?_⟩
  · intro _ x u hseq
    exact ⟨sfrbs_tendsto_toWeakSpace hS hThree hM hseq (by norm_num) hcond_sfrbs,
      sfrbs_rlinear_of_stronglyMonotone_A hS hThree (by norm_num) hA_sm hM hseq
        (by norm_num) hcond_sfrbs⟩
  · intro x y u hseq
    exact ⟨srfbs_tendsto_toWeakSpace hThree hM zero_lt_one (by norm_num) hcond_srfbs hseq,
      srfbs_rlinear_of_stronglyMonotone_A hThree (by norm_num) hA_sm hM zero_lt_one (by norm_num)
        hcond_srfbs hseq⟩

end JointNonVacuityWitness

end

end Papers.arxiv_2511_14050
