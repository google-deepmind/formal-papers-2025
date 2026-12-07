module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Dandan Wang, Zixuan Liu, and
Jie Lu, "Distributed Nonconvex Optimization with Double Privacy Protection and Exact
Convergence", arXiv:2511.02283 (v1), https://arxiv.org/abs/2511.02283. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_02283.StepsizeExistence
public import Papers.arxiv_2511_02283.LaplacePrivacy
public import Papers.arxiv_2511_02283.PrivacyParameters

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Repaired Convergence, Discrepancy Counterexamples, and Joint Privacy-Convergence Feasibility

Finite-horizon convergence theory of the repaired $\mathrm{DPP}^2$ algorithm ($\tau > 0$,
$\rho \ge \tau$), genuine-carrier discrepancy counterexamples, and joint convergence-privacy
parameter selection from Zichong Ou, Dandan Wang, Zixuan Liu, and Jie Lu, *Distributed Nonconvex
Optimization with Double Privacy Protection and Exact Convergence* (`arXiv:2511.02283v1`), under
standard Lean axioms (`single-column_SupplementaryMaterial.tex`).

## Main declarations and source correspondence

- **Measurability/integrability**: `continuous_dpp2GenState_omega`,
  `integrable_optimalityGapW_horizon`, `integrable_lyapunovV_horizon`,
  `integrable_lyapunovHatV_horizon`, `integrable_consensusAndGap_horizon`.
- **Theorem 1 (`single-column_SupplementaryMaterial.tex:480-498`, Appendix C at lines 805-850)**:
  `dpp2GenState_nonconvex_convergence`, `dpp2GenState_nonconvex_convergence_of_stepsize`,
  `theorem1_unamended_hatV0_counterexample`.
- **Theorem 2 (`single-column_SupplementaryMaterial.tex:516-527`, Appendix D at lines 867-896)**:
  `lyapZeta6`, `lyapZeta6_def`, `lyapZeta6_apply`, `lyapZeta6_div_lyapZeta4_mem_Ioo`,
  `dpp2GenState_PL_convergence`, `theorem2_unamended_zeta6_singularity`,
  `theorem2_unamended_rate_counterexample`.
- **Section V**: `exists_dpp2_convergent_and_dp_params`,
  `exists_dpp2_pl_convergent_and_dp_params`, `nonconvexSumPL_joint_convergent_and_dp_witness`.
- **Discrepancies**: omitted $\|\mathbf{s}^0\|_{\mathbf{K}}^2$ in $\hat{V}_0$ (Theorem 1),
  $\zeta_6^{\mathrm{orig}} \le \zeta_4(1 - \bar{r}^2)$ singularity (Theorem 2), and omitted
  $1/N$ factor in $\frac{\alpha\nu}{4N}$ (Theorem 2).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_02283

open InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### 1. Continuity, Norm Growth, Quadratic Bounds, and Integrability -/

private abbrev EVec (N d : ℕ) := EuclideanSpace ℝ (Fin N × Fin d)
private abbrev NPair (N d K : ℕ) := Fin K → EVec N d × EVec N d

section IntegrabilityHelpers

private lemma continuous_nodeSlice_conv {N d : ℕ} (i : Fin N) :
    Continuous (fun x : EVec N d ↦ nodeSlice x i) :=
  ({ toFun := fun x ↦ nodeSlice x i, map_add' := fun x y ↦ nodeSlice_add x y i,
     map_smul' := fun c x ↦ nodeSlice_smul c x i } :
    EVec N d →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).toContinuousLinearMap.continuous

private lemma continuous_consensusAvg_conv {N d : ℕ} :
    Continuous (fun x : EVec N d ↦ consensusAvg x) :=
  funext (consensusAvg_def (N := N) (d := d)) ▸ (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_nodeSlice_conv (d := d) i).const_smul (N : ℝ)⁻¹

/-- Continuity of the generalized $\mathrm{DPP}^2$ trajectory `(x_k, d_k, q_k)` with respect
to the finite-horizon noise realization $\omega$ when all local objectives are smooth. -/
theorem continuous_dpp2GenState_omega {N d : ℕ} [NeZero N]
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    ∀ k : ℕ, Continuous (fun ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦
        dpp2GenState f L ρ τ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ k)
  | 0 => by simp only [dpp2GenState_zero]; exact continuous_const
  | k + 1 => by
    have := continuous_dpp2GenState_omega hf L ρ τ α β η x₀ K k
    have := (hasLipschitzGrad_stackedObjective hf).continuous_grad
    have := L.toEuclideanLin.continuous_of_finiteDimensional
    have hw : Continuous (fun ω : NPair N d K ↦ horizonNoiseW ω k) := by
      by_cases hk : k < K <;> simp only [horizonNoiseW_apply, hk, ↓reduceDIte]
      exacts [continuous_fst.comp (continuous_apply (⟨k, hk⟩ : Fin K)), continuous_const]
    have he : Continuous (fun ω : NPair N d K ↦ horizonNoiseE ω k) := by
      by_cases hk : k < K <;> simp only [horizonNoiseE_apply, hk, ↓reduceDIte]
      exacts [continuous_snd.comp (continuous_apply (⟨k, hk⟩ : Fin K)), continuous_const]
    simp only [dpp2GenState_succ, dpp2MsgY_def, dpp2MsgZ_def, dpp2NextX_def, dpp2GenNextD_def,
      dpp2GenNextQ_def]; fun_prop

private lemma continuous_globalObjective {N d : ℕ} {M : Fin N → ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f) :
    Continuous (globalObjective f) :=
  funext (globalObjective_apply f) ▸ continuous_finsetSum Finset.univ fun i _ ↦ (hf i).continuous

private lemma continuous_dualGradVarS {N d : ℕ} [NeZero N] {M : Fin N → ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f) :
    Continuous (fun p : EVec N d × EVec N d ↦ dualGradVarS f p.1 p.2) := by
  have := (projJ N d).toEuclideanLin.continuous_of_finiteDimensional
  have := (hasLipschitzGrad_stackedObjective hf).continuous_grad
  simp only [dualGradVarS_def, gradAvgAtConsensus_def]; fun_prop

private lemma continuous_quadFormNormSq {N d : ℕ}
    (A : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) : Continuous (quadFormNormSq A) :=
  funext (quadFormNormSq_def A) ▸
    continuous_id.inner A.toEuclideanLin.continuous_of_finiteDimensional

private lemma norm_smul_add_smul_le' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b U V : ℝ} {u v : E} (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ V) :
    ‖a • u + b • v‖ ≤ |a| * U + |b| * V :=
  (norm_add_le _ _).trans <| by simp only [norm_smul, Real.norm_eq_abs]; gcongr

private lemma horizonNoise_norm_le_sum {N d : ℕ} (K k : ℕ) (ω : NPair N d K) :
    ‖horizonNoiseW ω k‖ + ‖horizonNoiseE ω k‖ ≤ ∑ t : Fin K, (‖(ω t).1‖ + ‖(ω t).2‖) := by
  by_cases hk : k < K <;> simp only [horizonNoiseW_apply, horizonNoiseE_apply, hk, ↓reduceDIte]
  · exact Finset.single_le_sum (f := fun t : Fin K ↦ ‖(ω t).1‖ + ‖(ω t).2‖)
      (fun _ _ ↦ by positivity) (Finset.mem_univ (⟨k, hk⟩ : Fin K))
  · rw [norm_zero, add_zero]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma dpp2GenState_norm_le_linear {N d : ℕ} [NeZero N]
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EVec N d) (K : ℕ) :
    ∀ k : ℕ, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ ω : NPair N d K,
      let s := dpp2GenState f L ρ τ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ k
      ‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖ ≤ A + B * ∑ t : Fin K, (‖(ω t).1‖ + ‖(ω t).2‖)
  | 0 => ⟨‖x₀‖, 0, norm_nonneg _, le_rfl, fun _ ↦ by simp⟩
  | k + 1 => by
    obtain ⟨A, B, hA, hB, ih⟩ := dpp2GenState_norm_le_linear hf L ρ τ α β η x₀ K k
    let CL := L.toEuclideanLin.toContinuousLinearMap; let g := gradient (stackedObjective f)
    let Cg := ‖g 0‖; let MBar := maxSmoothness M; have _ : 0 ≤ MBar := maxSmoothness_nonneg hf
    let cη := |1 - η k|; let c₁ := |1 - (τ / ρ) * (1 - η k)|; let c₂ := |τ / ρ|
    let a₁ := MBar + |η k| + |ρ| * ‖CL‖ * (1 + cη); let a₂ := |ρ| * ‖CL‖ + 1
    let M1 := 1 + (|α| + |β| * ‖CL‖) * a₁ + (c₁ + c₂ * (1 + cη)) + (c₁ + |τ| * ‖CL‖ * (1 + cη))
    let M2 := 1 + |α| * |ρ| * ‖CL‖ + |β| * ‖CL‖ * a₂ + c₂ + |τ| * ‖CL‖
    refine ⟨(|α| + |β| * ‖CL‖) * Cg + M1 * A, M1 * B + M2,
      by positivity, by positivity, fun ω ↦ ?_⟩
    set s := dpp2GenState f L ρ τ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ k
    set wk := horizonNoiseW ω k; set ek := horizonNoiseE ω k
    set y := dpp2MsgY (η k) s.1 s.2.1 wk; set z := dpp2MsgZ f L ρ (η k) s.1 s.2.2 y ek
    set X := ‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖; set W := ‖wk‖ + ‖ek‖
    have hs1 : ‖s.1‖ ≤ X := by linarith [norm_nonneg s.2.1, norm_nonneg s.2.2]
    have hs21 : ‖s.2.1‖ ≤ X := by linarith [norm_nonneg s.1, norm_nonneg s.2.2]
    have hs22 : ‖s.2.2‖ ≤ X := by linarith [norm_nonneg s.1, norm_nonneg s.2.1]
    have hy : ‖y‖ ≤ (1 + cη) * X + W := by
      have h := norm_smul_add_smul_le' (a := 1) (b := 1 - η k) hs1 hs21
      simp only [one_smul, abs_one, one_mul] at h; dsimp only [y]; rw [dpp2MsgY_def]
      exact (norm_add_le _ wk).trans (by linarith [norm_nonneg ek])
    have hLy : ‖L.toEuclideanLin y‖ ≤ ‖CL‖ * ((1 + cη) * X + W) :=
      (CL.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg CL))
    have hze : ‖z - ek‖ ≤ Cg + a₁ * X + |ρ| * ‖CL‖ * W := by
      dsimp only [z, g]; rw [dpp2MsgZ_def, add_sub_cancel_right, add_assoc]
      have := (hasLipschitzGrad_stackedObjective hf).lipschitz s.1 0; rw [sub_zero] at this
      nlinarith [norm_le_insert' (gradient (stackedObjective f) s.1) (g 0),
        norm_add_le (gradient (stackedObjective f) s.1) (η k • s.2.2 + ρ • L.toEuclideanLin y),
        norm_smul_add_smul_le' (a := η k) (b := ρ) hs22 hLy, norm_nonneg CL]
    have hLz : ‖L.toEuclideanLin z‖ ≤ ‖CL‖ * (Cg + a₁ * X + a₂ * W) := (CL.le_opNorm z).trans
      (mul_le_mul_of_nonneg_left (by linarith [norm_le_insert' z ek, norm_nonneg wk])
        (norm_nonneg CL))
    have hx_ub : ‖dpp2NextX L α β s.1 wk z ek‖ ≤ (|α| + |β| * ‖CL‖) * Cg +
        (1 + (|α| + |β| * ‖CL‖) * a₁) * X + (1 + |α| * |ρ| * ‖CL‖ + |β| * ‖CL‖ * a₂) * W := by
      rw [dpp2NextX_def, sub_eq_add_neg, ← neg_smul, add_assoc]
      have h1 := (norm_add_le (s.1 + wk) _).trans (add_le_add (norm_add_le s.1 wk)
        (norm_smul_add_smul_le' (a := -α) (b := β) hze hLz))
      rw [abs_neg] at h1; linarith [hs1, norm_nonneg ek]
    have hd_ub : ‖dpp2GenNextD ρ τ (η k) s.2.1 y‖ ≤ (c₁ + c₂ * (1 + cη)) * X + c₂ * W := by
      rw [dpp2GenNextD_def]; exact (norm_smul_add_smul_le' hs21 hy).trans_eq (by ring)
    have hq_ub : ‖dpp2GenNextQ L ρ τ (η k) s.2.2 y‖ ≤
        (c₁ + |τ| * ‖CL‖ * (1 + cη)) * X + |τ| * ‖CL‖ * W := by
      rw [dpp2GenNextQ_def]; exact (norm_smul_add_smul_le' hs22 hLy).trans_eq (by ring)
    have h1 := mul_le_mul_of_nonneg_left (ih ω) (by positivity : 0 ≤ M1)
    have h2 := mul_le_mul_of_nonneg_left (horizonNoise_norm_le_sum K k ω) (by positivity : 0 ≤ M2)
    rw [dpp2GenState_succ]; dsimp only [M1, M2] at h1 h2 ⊢; linarith

private lemma norm_nodeSlice_le {N d : ℕ} (x : EVec N d) (i : Fin N) : ‖nodeSlice x i‖ ≤ ‖x‖ :=
  nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) <| by
    rw [← sq, ← sq, norm_sq_eq_sum_nodeSlice]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖nodeSlice x j‖) (Finset.mem_univ i)

private lemma norm_consensusAvg_le {N d : ℕ} [NeZero N] (x : EVec N d) :
    ‖consensusAvg x‖ ≤ ‖x‖ := nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) <| by
  have h1 : ‖consensusAvg x‖ ^ 2 ≤ (N : ℝ) * ‖consensusAvg x‖ ^ 2 := le_mul_of_one_le_left
    (sq_nonneg _) (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))
  rw [← norm_replicateVec_sq (consensusAvg x) N, ← projJ_toEuclideanLin_apply] at h1
  rw [← sq, ← sq]; exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) (norm_projJ_le x) 2)

private lemma globalObjective_sub_optValue_le_quadratic {N d : ℕ} {M : Fin N → ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ y : EuclideanSpace ℝ (Fin d), globalObjective f y - optValue f ≤ C + D * ‖y‖ ^ 2 := by
  let g0 := ∑ i : Fin N, ‖gradient (f i) 0‖
  have hg0_nn : 0 ≤ g0 := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have _ : 0 ≤ ∑ i : Fin N, M i / 2 := Finset.sum_nonneg fun i _ ↦ by linarith [hf.nonneg i]
  refine ⟨|globalObjective f 0 - optValue f| + (1 / 2 : ℝ) * g0,
    (1 / 2 : ℝ) * g0 + ∑ i : Fin N, M i / 2, by positivity, by positivity, fun y ↦ ?_⟩
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ show f i y ≤
      f i 0 + (1 / 2 : ℝ) * ‖gradient (f i) 0‖ * (1 + ‖y‖ ^ 2) + (M i / 2) * ‖y‖ ^ 2 by
    have := (hf i).apply_le_add_inner_add_div_norm_sq 0 y; rw [sub_zero] at this
    nlinarith [sq_nonneg (‖y‖ - 1), norm_nonneg (gradient (f i) 0),
      real_inner_le_norm (gradient (f i) 0) y]
  simp only [Finset.sum_add_distrib, ← globalObjective_apply, ← Finset.mul_sum,
    ← Finset.sum_mul] at hsum; linarith [le_abs_self (globalObjective f 0 - optValue f)]

private lemma optimalityGapW_le_quadratic {N d : ℕ} [NeZero N] {M : Fin N → ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ x : EVec N d, optimalityGapW f x ≤ C + D * ‖x‖ ^ 2 := by
  let g0 := ∑ i : Fin N, ‖gradient (f i) 0‖; let Ms := ∑ i : Fin N, M i
  have hg0_nn : 0 ≤ g0 := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hMs_nn : 0 ≤ Ms := Finset.sum_nonneg fun i _ ↦ hf.nonneg i
  refine ⟨2 * (N : ℝ)⁻¹ * g0 ^ 2, 4 + 2 * (N : ℝ)⁻¹ * Ms ^ 2, by positivity, by positivity,
    fun x ↦ ?_⟩
  rw [optimalityGapW_apply]
  have hKx : ‖x - (projJ N d).toEuclideanLin x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
    have := norm_sub_le x ((projJ N d).toEuclideanLin x); have := norm_projJ_le x
    nlinarith [norm_nonneg x, norm_nonneg (x - (projJ N d).toEuclideanLin x)]
  have hgrad_sum : ‖∑ i : Fin N, gradient (f i) (nodeSlice x i)‖ ≤ g0 + Ms * ‖x‖ :=
    (norm_sum_le Finset.univ _).trans <| by
      simpa only [Finset.sum_add_distrib, ← Finset.sum_mul] using
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
          show ‖gradient (f i) (nodeSlice x i)‖ ≤ ‖gradient (f i) 0‖ + M i * ‖x‖ by
          have := norm_le_insert' (gradient (f i) (nodeSlice x i)) (gradient (f i) 0)
          have := hf.lipschitz i (nodeSlice x i) 0; rw [sub_zero] at this
          linarith [mul_le_mul_of_nonneg_left (norm_nodeSlice_le x i) (hf.nonneg i)]
  have hsq : ‖∑ i : Fin N, gradient (f i) (nodeSlice x i)‖ ^ 2 ≤ 2 * g0 ^ 2 + 2 * Ms ^ 2 * ‖x‖ ^ 2
    := by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hgrad_sum 2, sq_nonneg (g0 - Ms * ‖x‖)]
  linarith [mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (Nat.cast_nonneg N))]

private lemma dualGradVarS_norm_le_linear {N d : ℕ} [NeZero N] {M : Fin N → ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ x q : EVec N d, ‖dualGradVarS f x q‖ ≤ C + D * (‖x‖ + ‖q‖) := by
  have hMBar : 0 ≤ maxSmoothness M := maxSmoothness_nonneg hf
  refine ⟨‖gradient (stackedObjective f) 0‖, maxSmoothness M + 1, norm_nonneg _, by positivity,
    fun x q ↦ ?_⟩
  rw [dualGradVarS_def, gradAvgAtConsensus_def]
  have := norm_add_le q (gradient (stackedObjective f) ((projJ N d).toEuclideanLin x))
  have := norm_le_insert' (gradient (stackedObjective f) ((projJ N d).toEuclideanLin x))
    (gradient (stackedObjective f) 0)
  have h3 := (hasLipschitzGrad_stackedObjective hf).lipschitz ((projJ N d).toEuclideanLin x) 0
  rw [sub_zero] at h3
  nlinarith [mul_le_mul_of_nonneg_left (norm_projJ_le x) hMBar, norm_nonneg x, norm_nonneg q]

private lemma quadFormNormSq_abs_le_opNorm {N d : ℕ}
    (A : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (v : EVec N d) :
    |quadFormNormSq A v| ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ ^ 2 := by
  rw [quadFormNormSq_def]
  have h2 : ‖A.toEuclideanLin v‖ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ :=
    A.toEuclideanLin.toContinuousLinearMap.le_opNorm v
  nlinarith [abs_real_inner_le_norm v (A.toEuclideanLin v), norm_nonneg v]

private lemma lyapunovV_abs_le_quadratic {N d : ℕ} [NeZero N]
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    (hf_lb : IsLowerBoundedGlobal f) (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
    (τ θ α β : ℝ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ x q : EVec N d, |lyapunovV f L τ θ α β x q| ≤ C + D * (‖x‖ + ‖q‖) ^ 2 := by
  obtain ⟨Cf, Df, _, _, hf_ub⟩ := globalObjective_sub_optValue_le_quadratic hf
  obtain ⟨Cs, Ds, _, _, hs_ub⟩ := dualGradVarS_norm_le_linear hf
  let A₂ := θ • (weightMatrixG L α β * projK N d) + τ⁻¹ • (pinvQ L * weightMatrixG L α β)
  let na := ‖A₂.toEuclideanLin.toContinuousLinearMap‖; have _ : 0 ≤ na := norm_nonneg _
  refine ⟨na * Cs ^ 2 + (1 / 2 : ℝ) * |θ| * Cs ^ 2 + Cf,
    (1 / 2 : ℝ) + na * Ds ^ 2 + (1 / 4 : ℝ) * |θ| + (1 / 2 : ℝ) * |θ| * Ds ^ 2 + Df,
    by positivity, by positivity, fun x q ↦ ?_⟩
  rw [lyapunovV_apply]; set s := dualGradVarS f x q; set X := ‖x‖ + ‖q‖
  have hx_le := pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_right (norm_nonneg q)) 2
  have hs_sq : ‖s‖ ^ 2 ≤ 2 * Cs ^ 2 + 2 * Ds ^ 2 * X ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hs_ub x q) 2, sq_nonneg (Cs - Ds * X)]
  have hq1 : |(1 / 2 : ℝ) * quadFormNormSq (projK N d) x| ≤ (1 / 2 : ℝ) * X ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity), quadFormNormSq_projK, abs_of_nonneg (sq_nonneg _)]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_projK_le x) 2]
  have hq2 : |(1 / 2 : ℝ) * quadFormNormSq A₂ s| ≤ na * Cs ^ 2 + na * Ds ^ 2 * X ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]; nlinarith [quadFormNormSq_abs_le_opNorm A₂ s]
  have hin : |(1 / 2 : ℝ) * θ * ⟪x, (projK N d).toEuclideanLin s⟫| ≤ (1 / 2 : ℝ) * |θ| * Cs ^ 2 +
      ((1 / 4 : ℝ) * |θ| + (1 / 2 : ℝ) * |θ| * Ds ^ 2) * X ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    have := (abs_real_inner_le_norm x ((projK N d).toEuclideanLin s)).trans
      (mul_le_mul_of_nonneg_left (norm_projK_le s) (norm_nonneg x))
    nlinarith [abs_nonneg θ, sq_nonneg (‖x‖ - ‖s‖), this]
  have hobj : |globalObjective f (consensusAvg x) - optValue f| ≤ Cf + Df * X ^ 2 := by
    rw [abs_of_nonneg (globalObjective_sub_optValue_nonneg hf_lb _)]
    nlinarith [hf_ub (consensusAvg x),
      (pow_le_pow_left₀ (norm_nonneg _) (norm_consensusAvg_le x) 2).trans hx_le]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hq1 hq2)) hin)) hobj)).trans_eq (by ring)

private lemma lyapunovHatV_le_quadratic {N d : ℕ} [NeZero N] {M : Fin N → ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ x q : EVec N d, lyapunovHatV f x q ≤ C + D * (‖x‖ + ‖q‖) ^ 2 := by
  obtain ⟨Cf, Df, _, _, hf_ub⟩ := globalObjective_sub_optValue_le_quadratic hf
  obtain ⟨Cs, Ds, _, _, hs_ub⟩ := dualGradVarS_norm_le_linear hf
  refine ⟨2 * Cs ^ 2 + Cf, 1 + 2 * Ds ^ 2 + Df, by positivity, by positivity, fun x q ↦ ?_⟩
  rw [lyapunovHatV_apply, quadFormNormSq_projK, quadFormNormSq_projK]
  set s := dualGradVarS f x q; set X := ‖x‖ + ‖q‖
  have hxq := pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_right (norm_nonneg q)) 2
  have := (pow_le_pow_left₀ (norm_nonneg _) (norm_projK_le x) 2).trans hxq
  have := (pow_le_pow_left₀ (norm_nonneg _) (norm_projK_le s) 2).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hs_ub x q) 2)
  have := (pow_le_pow_left₀ (norm_nonneg _) (norm_consensusAvg_le x) 2).trans hxq
  nlinarith [sq_nonneg (Cs - Ds * X), hf_ub (consensusAvg x)]

private lemma integrable_horizonNoise_step {N d : ℕ} {r u_w u_e : Fin N → ℝ}
    (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, 0 < r i) (K : ℕ) (t : Fin K) (g : EVec N d × EVec N d → ℝ)
    (hg : Integrable g (stepNoiseMeasure (d := d) r u_w u_e t.1)) :
    Integrable (fun ω : NPair N d K ↦ g (ω t)) (horizonNoiseMeasure (d := d) r u_w u_e K) := by
  let ν : Fin K → Measure _ := fun j ↦ stepNoiseMeasure (d := d) r u_w u_e j.1
  have _ := fun j : Fin K ↦ isProbabilityMeasure_stepNoiseMeasure (d := d) hu_w hu_e hr j.1
  have hg' : Integrable g (ν t) := hg; rw [← (measurePreserving_eval ν t).map_eq] at hg'
  rw [horizonNoiseMeasure_def]; exact (integrable_map_measure hg'.aestronglyMeasurable
    (measurable_pi_apply t).aemeasurable).mp hg'

private lemma horizonNoise_linear_sq_le {N d : ℕ} (K : ℕ) (A B : ℝ) (ω : NPair N d K) :
    (A + B * ∑ t : Fin K, (‖(ω t).1‖ + ‖(ω t).2‖)) ^ 2 ≤
      2 * A ^ 2 + 4 * (K : ℝ) * B ^ 2 * ∑ t : Fin K, (‖(ω t).1‖ ^ 2 + ‖(ω t).2‖ ^ 2) := by
  set S := ∑ t : Fin K, (‖(ω t).1‖ + ‖(ω t).2‖)
  have hS : S ^ 2 ≤ (K : ℝ) * ∑ t : Fin K, (‖(ω t).1‖ + ‖(ω t).2‖) ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (Fin K))) (f := fun t ↦ ‖(ω t).1‖ + ‖(ω t).2‖)
  have hp : ∑ t : Fin K, (‖(ω t).1‖ + ‖(ω t).2‖) ^ 2 ≤
      2 * ∑ t : Fin K, (‖(ω t).1‖ ^ 2 + ‖(ω t).2‖ ^ 2) := (Finset.sum_le_sum fun t _ ↦ by
    nlinarith [sq_nonneg (‖(ω t).1‖ - ‖(ω t).2‖)]).trans_eq (Finset.mul_sum _ _ _).symm
  have _ : 0 ≤ (K : ℝ) * ∑ t : Fin K, (‖(ω t).1‖ ^ 2 + ‖(ω t).2‖ ^ 2) := by positivity
  nlinarith [sq_nonneg (A - B * S), sq_nonneg B,
    hS.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg K))]

private lemma integrable_horizonNoise_weighted_eval {N d : ℕ} {r u_w u_e : Fin N → ℝ}
    (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, 0 < r i) (D₁ D₂ : ℝ) (K : ℕ) (t : Fin K) :
    Integrable (fun ω : NPair N d K ↦ D₁ * ‖(ω t).1‖ ^ 2 + D₂ * ‖(ω t).2‖ ^ 2)
      (horizonNoiseMeasure (d := d) r u_w u_e K) :=
  integrable_horizonNoise_step hu_w hu_e hr K t (fun p ↦ D₁ * ‖p.1‖ ^ 2 + D₂ * ‖p.2‖ ^ 2) <| by
    rw [stepNoiseMeasure_def]
    exact (((integrable_norm_sq_stackedLaplaceMeasure (d := d) 0 (noiseScale r u_w t.1)).const_mul
      D₁).comp_fst _).add (((integrable_norm_sq_stackedLaplaceMeasure (d := d) 0 (noiseScale r
      u_e t.1)).const_mul D₂).comp_snd _)

private lemma integrable_dpp2_of_quad_bound {N d : ℕ} [NeZero N]
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ) (x₀ : EVec N d)
    {u_w u_e r : Fin N → ℝ} (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, 0 < r i) (K k : ℕ) {F : EVec N d → EVec N d → ℝ}
    (hF_cont : Continuous (fun p : EVec N d × EVec N d ↦ F p.1 p.2))
    (C D : ℝ) (hD : 0 ≤ D) (hF_le : ∀ x q, |F x q| ≤ C + D * (‖x‖ + ‖q‖) ^ 2) :
    Integrable (fun ω : NPair N d K ↦
      let s := dpp2GenState f L ρ τ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ k
      F s.1 s.2.2) (horizonNoiseMeasure (d := d) r u_w u_e K) := by
  obtain ⟨A, B, _, _, hlin⟩ := dpp2GenState_norm_le_linear hf L ρ τ α β η x₀ K k
  have htraj := continuous_dpp2GenState_omega hf L ρ τ α β η x₀ K k
  have _ := isProbabilityMeasure_horizonNoiseMeasure (d := d) hu_w hu_e hr K
  have hsum : Integrable (fun ω : NPair N d K ↦ ∑ t : Fin K, (‖(ω t).1‖ ^ 2 + ‖(ω t).2‖ ^ 2))
      (horizonNoiseMeasure (d := d) r u_w u_e K) := integrable_finsetSum Finset.univ fun t _ ↦
    by simpa using integrable_horizonNoise_weighted_eval hu_w hu_e hr 1 1 K t
  have hdom : Integrable (fun ω : NPair N d K ↦ C + D * (2 * A ^ 2 + 4 * (K : ℝ) * B ^ 2 *
      ∑ t : Fin K, (‖(ω t).1‖ ^ 2 + ‖(ω t).2‖ ^ 2)))
      (horizonNoiseMeasure (d := d) r u_w u_e K) := (integrable_const C).add
    (((integrable_const (2 * A ^ 2)).add (hsum.const_mul (4 * (K : ℝ) * B ^ 2))).const_mul D)
  refine hdom.mono' (hF_cont.comp ((continuous_fst.comp htraj).prodMk (continuous_snd.comp
    (continuous_snd.comp htraj)))).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  set s := dpp2GenState f L ρ τ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ k
  have := pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (show ‖s.1‖ + ‖s.2.2‖ ≤ A + B * ∑ t : Fin K, (‖(ω t).1‖ + ‖(ω t).2‖) by
      have := hlin ω; linarith [norm_nonneg s.2.1]) 2
  rw [Real.norm_eq_abs]
  exact (hF_le s.1 s.2.2).trans (by nlinarith [horizonNoise_linear_sq_le K A B ω])

end IntegrabilityHelpers

section Integrability

/-- Under positive initial noise scales and decay rates, `ω ↦ optimalityGapW f (s_k ω).1`
is integrable with respect to `horizonNoiseMeasure`. -/
theorem integrable_optimalityGapW_horizon {N d : ℕ} [NeZero N]
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) {u_w u_e r : Fin N → ℝ}
    (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, 0 < r i) (K k : ℕ) :
    Integrable (fun ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) ×
        EuclideanSpace ℝ (Fin N × Fin d) ↦ optimalityGapW f (dpp2GenState f L ρ τ α β η
          (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).1)
      (horizonNoiseMeasure (d := d) r u_w u_e K) := by
  obtain ⟨C, D, _, hD, hquad⟩ := optimalityGapW_le_quadratic hf
  have hcw : Continuous (optimalityGapW f) := by
    have := (projJ N d).toEuclideanLin.continuous_of_finiteDimensional
    have : Continuous (fun x : EVec N d ↦ ∑ i : Fin N, gradient (f i) (nodeSlice x i)) :=
      continuous_finsetSum Finset.univ fun i _ ↦
        (hf i).continuous_grad.comp (continuous_nodeSlice_conv i)
    rw [funext (optimalityGapW_apply f)]; fun_prop
  exact integrable_dpp2_of_quad_bound hf L ρ τ α β η x₀ hu_w hu_e hr K k (hcw.comp continuous_fst)
    C D hD fun x q ↦ (abs_of_nonneg (optimalityGapW_nonneg f x)).trans_le ((hquad x).trans (by
      nlinarith [pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_right (norm_nonneg q)) 2]))

/-- Under positive initial noise scales and decay rates and global lower boundedness,
`ω ↦ lyapunovV f L τ θ α β (s_k ω).1 (s_k ω).2.2` is integrable with respect to
`horizonNoiseMeasure`. -/
theorem integrable_lyapunovV_horizon {N d : ℕ} [NeZero N]
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    (hf_lb : IsLowerBoundedGlobal f) (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
    (ρ τ θ α β : ℝ) (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin N × Fin d))
    {u_w u_e r : Fin N → ℝ} (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, 0 < r i) (K k : ℕ) :
    Integrable (fun ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) ×
        EuclideanSpace ℝ (Fin N × Fin d) ↦
      let s := dpp2GenState f L ρ τ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ k
      lyapunovV f L τ θ α β s.1 s.2.2) (horizonNoiseMeasure (d := d) r u_w u_e K) := by
  obtain ⟨C, D, _, hD, hquad⟩ := lyapunovV_abs_le_quadratic hf hf_lb L τ θ α β
  have := continuous_dualGradVarS hf; have := continuous_quadFormNormSq (projK N d)
  have := (projK N d).toEuclideanLin.continuous_of_finiteDimensional
  have := continuous_quadFormNormSq
    (θ • (weightMatrixG L α β * projK N d) + τ⁻¹ • (pinvQ L * weightMatrixG L α β))
  have := continuous_globalObjective hf; have := continuous_consensusAvg_conv (N := N) (d := d)
  exact integrable_dpp2_of_quad_bound hf L ρ τ α β η x₀ hu_w hu_e hr K k
    (F := fun x q ↦ lyapunovV f L τ θ α β x q) (by simp only [lyapunovV_apply]; fun_prop)
    C D hD hquad

/-- Under positive initial noise scales and decay rates and global lower boundedness,
`ω ↦ lyapunovHatV f (s_k ω).1 (s_k ω).2.2` is integrable with respect to
`horizonNoiseMeasure`. -/
theorem integrable_lyapunovHatV_horizon {N d : ℕ} [NeZero N]
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    (hf_lb : IsLowerBoundedGlobal f) (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
    (ρ τ α β : ℝ) (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin N × Fin d))
    {u_w u_e r : Fin N → ℝ} (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, 0 < r i) (K k : ℕ) :
    Integrable (fun ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) ×
        EuclideanSpace ℝ (Fin N × Fin d) ↦
      let s := dpp2GenState f L ρ τ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ k
      lyapunovHatV f s.1 s.2.2) (horizonNoiseMeasure (d := d) r u_w u_e K) := by
  obtain ⟨C, D, _, hD, hquad⟩ := lyapunovHatV_le_quadratic hf
  have := continuous_dualGradVarS hf; have := continuous_quadFormNormSq (projK N d)
  have := continuous_globalObjective hf; have := continuous_consensusAvg_conv (N := N) (d := d)
  exact integrable_dpp2_of_quad_bound hf L ρ τ α β η x₀ hu_w hu_e hr K k
    (F := fun x q ↦ lyapunovHatV f x q) (by simp only [lyapunovHatV_apply]; fun_prop) C D hD
    fun x q ↦ (abs_of_nonneg (lyapunovHatV_nonneg hf_lb x q)).trans_le (hquad x q)

/-- Under positive initial noise scales and decay rates and global lower boundedness, the
Theorem 2 error functional `ω ↦ ‖K x_k(ω)‖^2 + (f(x̄_k(ω)) - f^*)` is integrable with respect to
`horizonNoiseMeasure`. -/
theorem integrable_consensusAndGap_horizon {N d : ℕ} [NeZero N]
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    (hf_lb : IsLowerBoundedGlobal f) (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
    (ρ τ α β : ℝ) (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin N × Fin d))
    {u_w u_e r : Fin N → ℝ} (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, 0 < r i) (K k : ℕ) :
    Integrable (fun ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ let x := (dpp2GenState f L ρ τ α β η
        (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).1
      ‖(projK N d).toEuclideanLin x‖ ^ 2 + (globalObjective f (consensusAvg x) - optValue f))
      (horizonNoiseMeasure (d := d) r u_w u_e K) := by
  obtain ⟨C, D, _, hD, hquad⟩ := lyapunovHatV_le_quadratic hf
  have := (projK N d).toEuclideanLin.continuous_of_finiteDimensional
  have := continuous_globalObjective hf; have := continuous_consensusAvg_conv (N := N) (d := d)
  refine integrable_dpp2_of_quad_bound hf L ρ τ α β η x₀ hu_w hu_e hr K k (F := fun x _ ↦
    ‖(projK N d).toEuclideanLin x‖ ^ 2 + (globalObjective f (consensusAvg x) - optValue f))
    (by fun_prop) C D hD fun x q ↦ (abs_of_nonneg (add_nonneg (sq_nonneg _)
      (globalObjective_sub_optValue_nonneg hf_lb _))).trans_le (le_trans ?_ (hquad x q))
  rw [lyapunovHatV_apply, quadFormNormSq_projK, quadFormNormSq_projK]
  linarith [sq_nonneg ‖(projK N d).toEuclideanLin (dualGradVarS f x q)‖]

end Integrability

section MomentHelpers

private lemma integral_comp_mp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : MeasurePreserving f μ ν)
    {g : Y → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg)]

private lemma integral_comp_eval_pi {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {ν : ι → Measure X} [∀ i, IsProbabilityMeasure (ν i)] (i : ι) {g : X → ℝ}
    (hg : AEStronglyMeasurable g (ν i)) :
    ∫ ω : ι → X, g (ω i) ∂Measure.pi ν = ∫ x, g x ∂ν i :=
  integral_comp_mp (measurePreserving_eval ν i) hg

private lemma integral_horizonNoise_weighted_eval {N d : ℕ} {r u_w u_e : Fin N → ℝ}
    (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, 0 < r i) (D₁ D₂ : ℝ) (K : ℕ) (t : Fin K) :
    ∫ ω : NPair N d K, (D₁ * ‖(ω t).1‖ ^ 2 + D₂ * ‖(ω t).2‖ ^ 2)
      ∂(horizonNoiseMeasure (d := d) r u_w u_e K) =
      ∫ p, (D₁ * ‖p.1‖ ^ 2 + D₂ * ‖p.2‖ ^ 2) ∂stepNoiseMeasure (d := d) r u_w u_e t.1 := by
  have _ := fun j : Fin K ↦ isProbabilityMeasure_stepNoiseMeasure (d := d) hu_w hu_e hr j.1
  rw [horizonNoiseMeasure_def]
  exact integral_comp_eval_pi t <| Continuous.aestronglyMeasurable <|
    show Continuous (fun p : EVec N d × EVec N d ↦ D₁ * ‖p.1‖ ^ 2 + D₂ * ‖p.2‖ ^ 2) by fun_prop

private lemma horizonNoise_clm_pair_zero {N d : ℕ} {r u_w u_e : Fin N → ℝ}
    (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, 0 < r i) (K : ℕ) (t : Fin K) (T₁ T₂ : EVec N d →L[ℝ] ℝ) :
    Integrable (fun ω : NPair N d K ↦ T₁ (ω t).1 + T₂ (ω t).2)
        (horizonNoiseMeasure (d := d) r u_w u_e K) ∧
      ∫ ω : NPair N d K, (T₁ (ω t).1 + T₂ (ω t).2)
        ∂(horizonNoiseMeasure (d := d) r u_w u_e K) = 0 := by
  let μw := stackedLaplaceMeasure (d := d) 0 (noiseScale r u_w t.1)
  let μe := stackedLaplaceMeasure (d := d) 0 (noiseScale r u_e t.1)
  have hw := noiseScale_pos hr hu_w t.1; have he := noiseScale_pos hr hu_e t.1
  have _ := isProbabilityMeasure_stackedLaplaceMeasure (d := d) 0 hw
  have _ := isProbabilityMeasure_stackedLaplaceMeasure (d := d) 0 he
  have h1 : Integrable (fun p : EVec N d × EVec N d ↦ T₁ p.1) (μw.prod μe) :=
    (T₁.integrable_comp (integrable_id_stackedLaplaceMeasure (d := d) 0 _)).comp_fst μe
  have h2 : Integrable (fun p : EVec N d × EVec N d ↦ T₂ p.2) (μw.prod μe) :=
    (T₂.integrable_comp (integrable_id_stackedLaplaceMeasure (d := d) 0 _)).comp_snd μw
  have _ := fun j : Fin K ↦ isProbabilityMeasure_stepNoiseMeasure (d := d) hu_w hu_e hr j.1
  have hclm {sc : Fin N → ℝ} (hsc : ∀ i, 0 < sc i) (T : EVec N d →L[ℝ] ℝ) :
      ∫ w, T w ∂stackedLaplaceMeasure (d := d) 0 sc = 0 := by
    rw [show (fun w ↦ T w) = fun w ↦ T (id w) from rfl,
      T.integral_comp_comm (integrable_id_stackedLaplaceMeasure (d := d) 0 sc)]
    simp [integral_id_stackedLaplaceMeasure_zero hsc]
  refine ⟨integrable_horizonNoise_step hu_w hu_e hr K t (fun p ↦ T₁ p.1 + T₂ p.2)
    (by rw [stepNoiseMeasure_def]; exact h1.add h2), ?_⟩
  rw [horizonNoiseMeasure_def, integral_comp_eval_pi t (Continuous.aestronglyMeasurable
      (show Continuous (fun p : EVec N d × EVec N d ↦ T₁ p.1 + T₂ p.2) by fun_prop)),
    stepNoiseMeasure_def, integral_add h1 h2, integral_comp_mp (measurePreserving_fst (μ := μw)
      (ν := μe)) T₁.continuous.aestronglyMeasurable, integral_comp_mp (measurePreserving_snd
      (μ := μw) (ν := μe)) T₂.continuous.aestronglyMeasurable, hclm hw T₁, hclm he T₂, add_zero]

private lemma sq_mean_mul_le_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ ψ : Ω → ℝ} {M : ℝ} (hM : 0 < M) (hφ : Integrable φ μ)
    (hφ_meas : AEStronglyMeasurable (fun ω ↦ (φ ω) ^ 2) μ) (hψ : Integrable ψ μ)
    (hpt : ∀ ω, M * (φ ω) ^ 2 ≤ ψ ω) : M * (∫ ω, φ ω ∂μ) ^ 2 ≤ ∫ ω, ψ ω ∂μ := by
  have hφ2 : Integrable (fun ω ↦ (φ ω) ^ 2) μ := (hψ.const_mul M⁻¹).mono' hφ_meas
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), show (φ ω) ^ 2 = M⁻¹ * (M * (φ ω) ^ 2) by
        field_simp [hM.ne']]; exact mul_le_mul_of_nonneg_left (hpt ω) (inv_nonneg.mpr hM.le))
  set c := ∫ ω, φ ω ∂μ; have h2c : Integrable (fun ω ↦ -(2 * c) * φ ω) μ := hφ.const_mul _
  have hadd1 : Integrable (fun ω ↦ -(2 * c) * φ ω + c ^ 2) μ := h2c.add (integrable_const _)
  have hsub : 0 ≤ ∫ ω, (φ ω - c) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (φ ω - c)
  rw [show (fun ω ↦ (φ ω - c) ^ 2) = fun ω ↦ φ ω ^ 2 + (-(2 * c) * φ ω + c ^ 2) from
      funext fun _ ↦ by ring, integral_add hφ2 hadd1, integral_add h2c (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hsub
  exact (mul_le_mul_of_nonneg_left (by linarith : c ^ 2 ≤ ∫ ω, (φ ω) ^ 2 ∂μ) hM.le).trans
    (by simpa only [integral_const_mul] using integral_mono (hφ2.const_mul M) hψ hpt)

end MomentHelpers

/-! ### 2. Theorem 1: Sublinear Convergence and Discrepancy -/

section NonconvexConvergence

/-- **Repaired Theorem 1**: finite-horizon sublinear convergence of
the running average expected optimality gap $\frac{1}{K+1}\sum_{k=0}^K \mathbb{E}[\hat{W}^k]$ for
`dpp2GenState`. -/
theorem dpp2GenState_nonconvex_convergence {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothLocalObjectives M f) (hf_lb : IsLowerBoundedGlobal f)
    {c_α c_θ γ ρ τ θ α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (hgBar : lambdaMaxG L α β = gBar) (hγ : 0 < γ) (hτ : 0 < τ)
    (hτlMin : 1 ≤ τ * lambdaMinPosL L) (hτρ : τ ≤ ρ) (hα_pos : 0 < α) (hα : α = c_α * gBar)
    (hc_θ : 0 < c_θ) (hθ : θ = c_θ * gBar) (hθ_le : θ ≤ 1) (hgBar_le : gBar ≤ 1)
    (hρgBar : ρ * lambdaMaxL L * gBar ≤ 1)
    (hgBar_hi : gBar < 4 / (kappaG L α β * c_θ ^ 2 * τ * lambdaMaxL L))
    (h12 : lyapXi2 (lambdaMaxL L) (maxSmoothness M) c_θ γ τ ρ * gBar <
      lyapXi1 (lambdaMinPosL L) (lambdaMaxL L) (kappaG L α β) (maxSmoothness M) c_α c_θ τ ρ)
    (h345 : 0 < lyapXi3 (lambdaMinPosL L) (kappaG L α β) c_θ γ τ -
      lyapXi4 c_θ * gBar - lyapXi5 c_θ * gBar ^ 2)
    (h67 : lyapXi7 (maxSmoothness M) * α < lyapXi6)
    {u_w u_e r : Fin N → ℝ} (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, r i ∈ Set.Ioo (0 : ℝ) 1)
    (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    let lMin := lambdaMinPosL L; let lMax := lambdaMaxL L; let kG := kappaG L α β
    let MBar := maxSmoothness M; let xi1 := lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ
    let xi2 := lyapXi2 lMax MBar c_θ γ τ ρ; let ζ₄ := lyapZeta4 lMin θ τ gBar
    let ζ₅ := lyapZeta5 xi1 xi2 lyapXi6 (lyapXi7 MBar) gBar α
    let D₁ := noiseWeightD1 lMax MBar τ gBar α; let D₂ := noiseWeightD2 lMax gBar β
    let μ := horizonNoiseMeasure (d := d) r u_w u_e (K + 1)
    (∑ k : Fin (K + 1), ∫ ω, optimalityGapW f (dpp2GenState f L ρ τ α β η
        (horizonNoiseW ω) (horizonNoiseE ω) x₀ k.1).1 ∂μ) / ((K : ℝ) + 1) ≤
      (ζ₄ * lyapunovHatV f x₀ 0 + (D₁ + D₂) * (2 * (N : ℝ) * (d : ℝ) *
        (maxNoiseInit u_w u_e) ^ 2 / (1 - (maxNoiseDecay r) ^ 2))) / (ζ₅ * ((K : ℝ) + 1)) := by
  dsimp only; set lMin := lambdaMinPosL L; set lMax := lambdaMaxL L; set kG := kappaG L α β
  set MBar := maxSmoothness M; set ζ₄ := lyapZeta4 lMin θ τ gBar
  set ζ₅ := lyapZeta5 (lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ) (lyapXi2 lMax MBar c_θ γ τ ρ)
    lyapXi6 (lyapXi7 MBar) gBar α; set D₁ := noiseWeightD1 lMax MBar τ gBar α
  set D₂ := noiseWeightD2 lMax gBar β; set μ := horizonNoiseMeasure (d := d) r u_w u_e (K + 1)
  have hr_pos : ∀ i : Fin N, 0 < r i := fun i ↦ (hr i).1
  have _ := isProbabilityMeasure_horizonNoiseMeasure (d := d) hu_w hu_e hr_pos (K + 1)
  have hgBar_pos : 0 < gBar := hgBar ▸ lambdaMaxG_pos hN hd hL hβ hβα
  have hζ₅_pos : 0 < ζ₅ := lyapZeta5_pos hgBar_pos hα_pos h12 h67
  obtain ⟨_, _⟩ := lyapZeta3_pos hgBar_pos (by linarith [one_le_kappaG hN hd hL hβ hβα])
    hτ (hL.lambdaMaxL_pos hN hd) hc_θ hθ hgBar_hi
  have hθ_pos : 0 < θ := by rw [hθ]; positivity
  have hpt : ∀ ω, ζ₅ * ∑ k : Fin (K + 1), optimalityGapW f (dpp2GenState f L ρ τ α β η
        (horizonNoiseW ω) (horizonNoiseE ω) x₀ k.1).1 ≤ ζ₄ * lyapunovHatV f x₀ 0 +
      ∑ k : Fin (K + 1), (D₁ * ‖(ω k).1‖ ^ 2 + D₂ * ‖(ω k).2‖ ^ 2) := fun ω ↦ by
    let s := dpp2GenState f L ρ τ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀
    let V : ℕ → ℝ := fun k ↦ lyapunovV f L τ θ α β (s k).1 (s k).2.2
    have hsum : ∑ k ∈ Finset.range (K + 1), ζ₅ * optimalityGapW f (s k).1 ≤
        ∑ k ∈ Finset.range (K + 1), ((V k - V (k + 1)) +
          (D₁ * ‖horizonNoiseW ω k‖ ^ 2 + D₂ * ‖horizonNoiseE ω k‖ ^ 2)) :=
      Finset.sum_le_sum fun k _ ↦ by
        have hdesc := lyapunovV_dpp2GenState_succ_sub_le hN hd hL hf hβ hβα hgBar hγ hτ hτlMin
          hτρ hα_pos hα hc_θ hθ hθ_le hgBar_le hρgBar η (horizonNoiseW ω) (horizonNoiseE ω) x₀ k
        dsimp only [V, s] at *
        set xk := (dpp2GenState f L ρ τ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).1
        set qk := (dpp2GenState f L ρ τ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).2.2
        rw [optimalityGapW_eq_quadFormNormSq_add (fun i ↦ hf.differentiable i (nodeSlice xk i)),
          quadFormNormSq_projK]
        have hζ₅e : ζ₅ = min _ _ := lyapZeta5_apply _ _ _ _ _ _
        nlinarith [mul_le_mul_of_nonneg_right (hζ₅e ▸ min_le_left _ _)
            (sq_nonneg ‖(projK N d).toEuclideanLin xk‖),
          mul_le_mul_of_nonneg_right (hζ₅e ▸ min_le_right _ _)
            (sq_nonneg ‖(projJ N d).toEuclideanLin (gradient (stackedObjective f) xk)‖),
          mul_nonneg (mul_nonneg (sq_nonneg gBar) h345.le)
            (sq_nonneg ‖(projK N d).toEuclideanLin (dualGradVarS f xk qk)‖),
          mul_nonneg (by positivity : 0 ≤ α / 8)
            (sq_nonneg ‖(projJ N d).toEuclideanLin (gradAvgAtConsensus f xk)‖)]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub' V (K + 1)] at hsum
    have hV0 : V 0 ≤ ζ₄ * lyapunovHatV f x₀ 0 := by
      simpa only [V, s, dpp2GenState_zero, hgBar] using
        lyapunovV_le_zeta4_mul_hatV hN hd hL hf_lb hβ hβα hτ hθ_pos x₀ 0
    have hge := lyapunovV_ge_zeta3_mul_hatV hN hd hL hf_lb hβ hβα hτ hc_θ (hgBar ▸ hθ)
      (hgBar ▸ hgBar_hi) (s (K + 1)).1 (s (K + 1)).2.2
    rw [hgBar] at hge
    simp only [← Fin.sum_univ_eq_sum_range, horizonNoiseW_coe, horizonNoiseE_coe] at hsum
    nlinarith [lyapunovHatV_nonneg hf_lb (s (K + 1)).1 (s (K + 1)).2.2]
  have hint_w (k : Fin (K + 1)) : Integrable (fun ω ↦ optimalityGapW f (dpp2GenState f L ρ τ α β
      η (horizonNoiseW ω) (horizonNoiseE ω) x₀ k.1).1) μ :=
    integrable_optimalityGapW_horizon hf L ρ τ α β η x₀ hu_w hu_e hr_pos (K + 1) k.1
  have hsum_n : Integrable (fun ω ↦ ∑ k : Fin (K + 1),
      (D₁ * ‖(ω k).1‖ ^ 2 + D₂ * ‖(ω k).2‖ ^ 2)) μ := integrable_finsetSum Finset.univ
    fun k _ ↦ integrable_horizonNoise_weighted_eval (d := d) hu_w hu_e hr_pos D₁ D₂ (K + 1) k
  have hm := integral_mono ((integrable_finsetSum Finset.univ fun k _ ↦ hint_w k).const_mul ζ₅)
    ((integrable_const _).add hsum_n) hpt
  dsimp only [Pi.add_apply] at hm
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun k _ ↦ hint_w k), integral_add
    (integrable_const _) hsum_n, integral_const, probReal_univ, smul_eq_mul, one_mul] at hm
  have hbd := expected_weighted_noise_sum_le (d := d)
    (noiseWeightD1_nonneg (lMax := lMax) (τ := τ) (maxSmoothness_nonneg hf) hgBar_pos hα_pos)
    (noiseWeightD2_nonneg lMax hgBar_pos β) hu_w hu_e hr K
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hK1 (mul_pos hζ₅_pos hK1)]
  exact (mul_le_mul_of_nonneg_right (hm.trans (add_le_add le_rfl hbd)) hK1.le).trans_eq' (by ring)

/-- Existence specialization of repaired Theorem 1 for any prescribed stepsize cap $\alpha_{\max}
> 0$, yielding horizon-, initialization-, noise-schedule-, and mixing-independent admissible
stepsizes. -/
theorem dpp2GenState_nonconvex_convergence_of_stepsize {N d : ℕ} [NeZero N] (hN : 2 ≤ N)
    (hd : 0 < d) {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothLocalObjectives M f) (hf_lb : IsLowerBoundedGlobal f)
    {α_max : ℝ} (hα_max : 0 < α_max) :
    ∃ c_α c_θ γ ρ τ θ α β gBar : ℝ,
      let lMin := lambdaMinPosL L; let lMax := lambdaMaxL L; let kG := kappaG L α β
      let MBar := maxSmoothness M; let xi1 := lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ
      let xi2 := lyapXi2 lMax MBar c_θ γ τ ρ; let ζ₄ := lyapZeta4 lMin θ τ gBar
      let ζ₅ := lyapZeta5 xi1 xi2 lyapXi6 (lyapXi7 MBar) gBar α
      let D₁ := noiseWeightD1 lMax MBar τ gBar α; let D₂ := noiseWeightD2 lMax gBar β
      Dpp2StepsizeAdmissible L M c_α c_θ γ ρ τ θ α β gBar ∧ 0 < α ∧ α < α_max ∧ 0 < ζ₅ ∧
        ∀ {u_w u_e r : Fin N → ℝ}, (∀ i : Fin N, 0 < u_w i) → (∀ i : Fin N, 0 < u_e i) →
          (∀ i : Fin N, r i ∈ Set.Ioo (0 : ℝ) 1) →
          ∀ (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ),
            let μ := horizonNoiseMeasure (d := d) r u_w u_e (K + 1)
            (∑ k : Fin (K + 1), ∫ ω, optimalityGapW f
                (dpp2GenState f L ρ τ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ k.1).1 ∂μ) /
                  ((K : ℝ) + 1) ≤ (ζ₄ * lyapunovHatV f x₀ 0 + (D₁ + D₂) * (2 * (N : ℝ) * (d : ℝ) *
                (maxNoiseInit u_w u_e) ^ 2 / (1 - (maxNoiseDecay r) ^ 2))) /
                  (ζ₅ * ((K : ℝ) + 1)) := by
  obtain ⟨c_α, c_θ, γ, ρ, τ, θ, α, β, gBar, _, _, hβnn, hβpos, hβα, hgBar, hgBar_pos, hgBar_le,
    hγ, hτ, hτlMin, hτρ, _, hα_pos, hα, hα_lt, hc_θ, hθ_pos, hθ, hθ_le, hρgBar, hgBar_hi, h12, _,
    h345, h67, _, hz5⟩ := exists_dpp2_stepsize_lt hN hd hL hf hα_max
  obtain ⟨_, hz3_pos, _, hz4_ge, _, _, _, _⟩ :=
    dpp2_admissible_sandwich_and_posDef hN hd hL hf hβnn hβα hgBar hτ hα_pos hc_θ hθ hgBar_hi h67
  exact ⟨c_α, c_θ, γ, ρ, τ, θ, α, β, gBar,
    (dpp2StepsizeAdmissible_iff L M c_α c_θ γ ρ τ θ α β gBar).mpr ⟨hβpos, hβα, hgBar, hgBar_pos,
      hgBar_le, hγ, hτ, hτlMin, hτρ, hα_pos, hα, hc_θ, hθ_pos, hθ, hθ_le, hρgBar, hgBar_hi, h12,
      h345, h67, hz3_pos, hz4_ge, hz5⟩,
    hα_pos, hα_lt, hz5, fun hu_w hu_e hr η x₀ K ↦
      dpp2GenState_nonconvex_convergence hN hd hL hf hf_lb hβnn hβα hgBar hγ hτ hτlMin hτρ hα_pos
        hα hc_θ hθ hθ_le hgBar_le hρgBar hgBar_hi h12 h345 h67 hu_w hu_e hr η x₀ K⟩

/-- **Theorem 1 discrepancy counterexample (omitted $\|\mathbf{s}^0\|_{\mathbf{K}}^2$ in
$\hat{V}_0$)**: on `L = pathMatrixL3 1` and `f = shiftedQuadObjectives a` ($a \ne 0$) initialized
at $\mathbf{x}^0 = 0$ with horizon $K = 1$, under admissible Theorem 1 stepsizes ($0 < \beta <
\alpha / \bar{\lambda}_{\mathbf{L}}$, $0 < \zeta_3$, $1 \le \zeta_4$, $0 < \zeta_5$) and any
$\eta^k \in (0, 1)$, printed $\hat{V}_0^{\mathrm{orig}}$ vanishes while the average expected
optimality gap is at least $\bar{g}^2 \|a\|^2 > 0$. -/
theorem theorem1_unamended_hatV0_counterexample {a : EuclideanSpace ℝ (Fin 1)} (ha : a ≠ 0) :
    let L := pathMatrixL3 1; let M : Fin 3 → ℝ := fun _ ↦ 1; let f := shiftedQuadObjectives a
    let hatV0_orig : ℝ := optimalityGapW f 0 +
      (globalObjective f (consensusAvg (0 : EuclideanSpace ℝ (Fin 3 × Fin 1))) - optValue f)
    ∃ c_α c_θ γ ρ τ θ α β gBar : ℝ, ∃ u_w u_e r : Fin 3 → ℝ,
      let MBar := maxSmoothness M; let lMin := lambdaMinPosL L; let lMax := lambdaMaxL L
      let ζ₄ := lyapZeta4 lMin θ τ gBar; let kG := kappaG L α β
      let ζ₅ := lyapZeta5 (lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ)
        (lyapXi2 lMax MBar c_θ γ τ ρ) lyapXi6 (lyapXi7 MBar) gBar α
      let D₁ := noiseWeightD1 lMax MBar τ gBar α; let D₂ := noiseWeightD2 lMax gBar β
      let μ := horizonNoiseMeasure (N := 3) (d := 1) r u_w u_e (1 + 1)
      IsConsensusLaplacian L ∧ IsSmoothLocalObjectives M f ∧ IsLowerBoundedGlobal f ∧
        Dpp2StepsizeAdmissible L M c_α c_θ γ ρ τ θ α β gBar ∧
        (∀ i : Fin 3, 0 < u_w i) ∧ (∀ i : Fin 3, 0 < u_e i) ∧
        (∀ i : Fin 3, r i ∈ Set.Ioo (0 : ℝ) 1) ∧ hatV0_orig = 0 ∧
        ∀ η : ℕ → ℝ, (∀ k : ℕ, η k ∈ Set.Ioo (0 : ℝ) 1) →
          (ζ₄ * hatV0_orig + (D₁ + D₂) * (2 * (3 : ℝ) * (1 : ℝ) *
            (maxNoiseInit u_w u_e) ^ 2 / (1 - (maxNoiseDecay r) ^ 2))) / (ζ₅ * ((1 : ℝ) + 1)) <
          (∑ k : Fin (1 + 1), ∫ ω, optimalityGapW f (dpp2GenState f L ρ τ α β η
              (horizonNoiseW ω) (horizonNoiseE ω) 0 k.1).1 ∂μ) / ((1 : ℝ) + 1) := by
  dsimp only; let L := pathMatrixL3 1; let M : Fin 3 → ℝ := fun _ ↦ 1
  let f := shiftedQuadObjectives a; have hL := isConsensusLaplacian_pathMatrixL3 1
  have hf := isSmoothLocalObjectives_shiftedQuadObjectives a
  obtain ⟨c_α, c_θ, γ, ρ, τ, θ, α, β, gBar, _, _, hβnn, hβpos, hβα, hgBar, hgBar_pos, hgBar_le,
    hγ, hτ, hτlMin, hτρ, _, hα_pos, hα, _, hc_θ, hθ_pos, hθ, hθ_le, hρgBar, hgBar_hi, h12, _,
    h345, h67, _, hz5⟩ := exists_dpp2_stepsize_lt (by omega : 2 ≤ 3) Nat.one_pos hL hf one_pos
  obtain ⟨_, hz3_pos, _, hz4_ge, _, _, _, _⟩ :=
    dpp2_admissible_sandwich_and_posDef (by omega : 2 ≤ 3) Nat.one_pos hL hf hβnn hβα hgBar hτ
      hα_pos hc_θ hθ hgBar_hi h67
  let D₁ := noiseWeightD1 (lambdaMaxL L) (maxSmoothness M) τ gBar α
  let D₂ := noiseWeightD2 (lambdaMaxL L) gBar β
  have hD1_nn : 0 ≤ D₁ := noiseWeightD1_nonneg (maxSmoothness_nonneg hf) hgBar_pos hα_pos
  have hD2_nn : 0 ≤ D₂ := noiseWeightD2_nonneg (lambdaMaxL L) hgBar_pos β
  let ζ₅ := lyapZeta5 (lyapXi1 (lambdaMinPosL L) (lambdaMaxL L) (kappaG L α β) (maxSmoothness M)
    c_α c_θ τ ρ) (lyapXi2 (lambdaMaxL L) (maxSmoothness M) c_θ γ τ ρ)
    lyapXi6 (lyapXi7 (maxSmoothness M)) gBar α
  have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  let u₀ := Real.sqrt (gBar ^ 2 * ‖a‖ ^ 2 * ζ₅ / (16 * (D₁ + D₂ + 1)))
  have hu₀_pos : 0 < u₀ := Real.sqrt_pos.mpr (by positivity)
  let u_w : Fin 3 → ℝ := fun _ ↦ u₀; let u_e := u_w; let r : Fin 3 → ℝ := fun _ ↦ 1 / 2
  have hhat0 : optimalityGapW f 0 +
      (globalObjective f (consensusAvg (0 : EVec 3 1)) - optValue f) = 0 := by
    rw [optimalityGapW_apply, map_zero, sub_zero, norm_zero, sq, mul_zero, zero_add,
      Fin.sum_univ_three, consensusAvg_zero, globalObjective_shiftedQuadObjectives]
    simp [f, nodeSlice_zero]
  refine ⟨c_α, c_θ, γ, ρ, τ, θ, α, β, gBar, u_w, u_e, r, hL, hf,
    isLowerBoundedGlobal_shiftedQuadObjectives a,
    ((dpp2StepsizeAdmissible_iff ..).mpr ⟨hβpos, hβα, hgBar, hgBar_pos, hgBar_le, hγ, hτ, hτlMin,
      hτρ, hα_pos, hα, hc_θ, hθ_pos, hθ, hθ_le, hρgBar, hgBar_hi, h12, h345, h67, hz3_pos,
      hz4_ge, hz5⟩),
    fun _ ↦ hu₀_pos, fun _ ↦ hu₀_pos, fun _ ↦ ⟨by norm_num, by norm_num⟩, hhat0,
    fun η _ ↦ ?_⟩
  let μ := horizonNoiseMeasure (N := 3) (d := 1) r u_w u_e (1 + 1)
  have _ := isProbabilityMeasure_horizonNoiseMeasure (d := 1) (r := r) (fun _ ↦ hu₀_pos)
    (fun _ ↦ hu₀_pos) (fun _ ↦ by norm_num) (1 + 1)
  have hαβ : α - β = gBar := by
    simpa [lambdaMaxG_def, lambdaMinPosL_pathMatrixL3 Nat.one_pos] using hgBar
  let GwL := (LinearMap.id - ρ • ((weightMatrixG L α β).toEuclideanLin.comp
    L.toEuclideanLin)).toContinuousLinearMap
  let BeL := (β • L.toEuclideanLin).toContinuousLinearMap
  let π := (innerSL ℝ (antisymMode3 a)).comp (projK 3 1).toEuclideanLin.toContinuousLinearMap
  let Lw := π.comp GwL; let Le := π.comp BeL; let traj := dpp2GenState f L ρ τ α β η
  have hx1_eq (ω : NPair 3 1 (1 + 1)) : (traj (horizonNoiseW ω) (horizonNoiseE ω) 0 1).1 =
      gBar • antisymMode3 a + (GwL (ω 0).1 + BeL (ω 0).2) := by
    have hp := congrArg Prod.fst (dpp2GenState_proj_eq_dpp2ReducedState f L (hτ.trans_le hτρ).ne'
      τ α β η (horizonNoiseW ω) (horizonNoiseE ω) 0 1)
    dsimp only [traj] at *; rw [hp, dpp2ReducedState_succ_fst, dpp2ReducedState_zero]; dsimp only
    rw [show horizonNoiseW ω 0 = (ω 0).1 from horizonNoiseW_coe ω 0,
      show horizonNoiseE ω 0 = (ω 0).2 from horizonNoiseE_coe ω 0, zero_add, add_zero,
      gradient_stackedObjective_shiftedQuadObjectives_zero, map_add, map_smul, map_neg,
      weightMatrixG_toEuclideanLin_apply, pathMatrixL3_toEuclideanLin_antisymMode3, ← sub_smul,
      hαβ]
    dsimp only [GwL, BeL]; simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply]; module
  let φ : NPair 3 1 (1 + 1) → ℝ := fun ω ↦ π (traj (horizonNoiseW ω) (horizonNoiseE ω) 0 1).1
  have hφ_eq : φ = fun ω ↦ 2 * gBar * ‖a‖ ^ 2 + (Lw (ω 0).1 + Le (ω 0).2) := funext fun ω ↦ by
    dsimp only [φ, π, Lw, Le]; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      LinearMap.coe_toContinuousLinearMap']
    rw [hx1_eq ω, map_add, map_add, map_smul, projK_antisymMode3, inner_add_right,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_antisymMode3_sq]
    ring
  obtain ⟨hni, hnz⟩ := horizonNoise_clm_pair_zero (N := 3) (d := 1) (r := r) (u_w := u_w)
    (u_e := u_e) (fun _ ↦ hu₀_pos) (fun _ ↦ hu₀_pos) (fun _ ↦ by norm_num) (1 + 1) 0 Lw Le
  have hφ_mean : ∫ ω, φ ω ∂μ = 2 * gBar * ‖a‖ ^ 2 := by
    rw [hφ_eq, integral_add (integrable_const _) hni, hnz]; simp [integral_const]
  have hE1_lb : 2 * gBar ^ 2 * ‖a‖ ^ 2 ≤
      ∫ ω, optimalityGapW f (traj (horizonNoiseW ω) (horizonNoiseE ω) 0 1).1 ∂μ := by
    have hle := sq_mean_mul_le_integral (inv_pos.mpr (mul_pos two_pos ha_pos))
      (by rw [hφ_eq]; exact (integrable_const _).add hni : Integrable φ μ)
      (by rw [hφ_eq]; exact Continuous.aestronglyMeasurable (by fun_prop))
      (integrable_optimalityGapW_horizon hf L ρ τ α β η 0 (fun _ ↦ hu₀_pos)
        (fun _ ↦ hu₀_pos) (fun _ ↦ by norm_num) (1 + 1) 1) fun ω ↦ by
        set x₁ := (traj (horizonNoiseW ω) (horizonNoiseE ω) 0 1).1
        have hsq := pow_le_pow_left₀ (abs_nonneg _)
          (abs_real_inner_le_norm (antisymMode3 a) ((projK 3 1).toEuclideanLin x₁)) 2
        rw [sq_abs, mul_pow, norm_antisymMode3_sq] at hsq
        rw [optimalityGapW_eq_quadFormNormSq_add (fun i ↦ hf.differentiable i (nodeSlice x₁ i)),
          quadFormNormSq_projK]
        have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (2 * ‖a‖ ^ 2)⁻¹)
        rw [← mul_assoc, inv_mul_cancel₀ (mul_pos two_pos ha_pos).ne', one_mul] at hm
        exact hm.trans (le_add_of_nonneg_right (sq_nonneg _))
    rw [hφ_mean] at hle; linarith [show (2 * ‖a‖ ^ 2)⁻¹ * (2 * gBar * ‖a‖ ^ 2) ^ 2 =
      2 * gBar ^ 2 * ‖a‖ ^ 2 by field_simp [ha_pos.ne']]
  have hD_pos : 0 < D₁ + D₂ + 1 := by positivity
  rw [hhat0, Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one]
  have hE0 : 0 ≤ ∫ ω, optimalityGapW f (traj (horizonNoiseW ω) (horizonNoiseE ω) 0 0).1 ∂μ :=
    integral_nonneg fun _ ↦ optimalityGapW_nonneg f _
  rw [maxNoiseInit_const, maxNoiseDecay_const, max_self, Real.sq_sqrt (by positivity)]
  have hdiv := (div_lt_one hD_pos).mpr (lt_add_one (D₁ + D₂))
  calc _ = (D₁ + D₂) / (D₁ + D₂ + 1) * (1 / 4 : ℝ) * gBar ^ 2 * ‖a‖ ^ 2 := by
          field_simp [hD_pos.ne', (hz5 : 0 < ζ₅).ne']; ring
    _ < gBar ^ 2 * ‖a‖ ^ 2 := by nlinarith [mul_pos (sq_pos_of_pos hgBar_pos) ha_pos]
    _ ≤ _ := by linarith

end NonconvexConvergence

/-! ### 3. Theorem 2: Linear Convergence under P-Ł and Discrepancies -/

section PLConvergence

/-- Repaired linear-convergence rate numerator
$\zeta_6 = \min\{\bar{g}(\xi_1 - \xi_2\bar{g}), \bar{g}^2(\xi_3 - \xi_4\bar{g} - \xi_5\bar{g}^2),
\frac{\alpha \nu}{4 N}, \frac{1}{2}\zeta_4(1 - \bar{r}^2)\}$. -/
def lyapZeta6 (lMin lMax kG MBar c_α c_θ γ τ ρ gBar α ν : ℝ) (N : ℕ) (ζ₄ rBar : ℝ) : ℝ :=
  min (gBar * (lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ - lyapXi2 lMax MBar c_θ γ τ ρ * gBar))
    (min (gBar ^ 2 * (lyapXi3 lMin kG c_θ γ τ - lyapXi4 c_θ * gBar - lyapXi5 c_θ * gBar ^ 2))
      (min (α * ν / (4 * (N : ℝ))) ((1 / 2 : ℝ) * ζ₄ * (1 - rBar ^ 2))))

theorem lyapZeta6_def : lyapZeta6 = fun lMin lMax kG MBar c_α c_θ γ τ ρ gBar α ν (N : ℕ)
    ζ₄ rBar ↦ min (gBar * (lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ - lyapXi2 lMax MBar c_θ γ τ ρ *
      gBar)) (min (gBar ^ 2 * (lyapXi3 lMin kG c_θ γ τ - lyapXi4 c_θ * gBar - lyapXi5 c_θ *
        gBar ^ 2)) (min (α * ν / (4 * (N : ℝ))) ((1 / 2 : ℝ) * ζ₄ * (1 - rBar ^ 2)))) := by rfl

@[simp, grind =] theorem lyapZeta6_apply (lMin lMax kG MBar c_α c_θ γ τ ρ gBar α ν : ℝ)
    (N : ℕ) (ζ₄ rBar : ℝ) : lyapZeta6 lMin lMax kG MBar c_α c_θ γ τ ρ gBar α ν N ζ₄ rBar =
      min (gBar * (lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ - lyapXi2 lMax MBar c_θ γ τ ρ * gBar))
        (min (gBar ^ 2 * (lyapXi3 lMin kG c_θ γ τ - lyapXi4 c_θ * gBar - lyapXi5 c_θ * gBar ^ 2))
          (min (α * ν / (4 * (N : ℝ))) ((1 / 2 : ℝ) * ζ₄ * (1 - rBar ^ 2)))) := by rfl

/-- Repaired linear contraction bounds: $0 < \zeta_6$, $0 < \zeta < 1 - \bar{r}^2 < 1$, and
$0 < 1 - \zeta - \bar{r}^2$ for $\zeta = \zeta_6 / \zeta_4$. -/
theorem lyapZeta6_div_lyapZeta4_mem_Ioo {lMin lMax kG MBar c_α c_θ γ τ ρ gBar α ν ζ₄ rBar : ℝ}
    {N : ℕ} (hN : 0 < N) (hgBar : 0 < gBar) (hα : 0 < α) (hν : 0 < ν) (hζ₄ : 0 < ζ₄)
    (hrBar : rBar ∈ Set.Ioo (0 : ℝ) 1)
    (h12 : lyapXi2 lMax MBar c_θ γ τ ρ * gBar < lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ)
    (h345 : 0 < lyapXi3 lMin kG c_θ γ τ - lyapXi4 c_θ * gBar - lyapXi5 c_θ * gBar ^ 2) :
    let ζ₆ := lyapZeta6 lMin lMax kG MBar c_α c_θ γ τ ρ gBar α ν N ζ₄ rBar
    let ζ := ζ₆ / ζ₄
    0 < ζ₆ ∧ 0 < ζ ∧ ζ < 1 - rBar ^ 2 ∧ ζ < 1 ∧ rBar ^ 2 < 1 - ζ ∧ 0 < 1 - ζ - rBar ^ 2 := by
  dsimp only; set ζ₆ := lyapZeta6 lMin lMax kG MBar c_α c_θ γ τ ρ gBar α ν N ζ₄ rBar
  have _ : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have _ : 0 < rBar ^ 2 := sq_pos_of_pos hrBar.1
  have h1mr_pos : 0 < 1 - rBar ^ 2 := sub_pos.mpr (by nlinarith [hrBar.1, hrBar.2])
  have hζ₆_pos : 0 < ζ₆ := lt_min (mul_pos hgBar (sub_pos.mpr h12))
    (lt_min (mul_pos (sq_pos_of_pos hgBar) h345) (lt_min (by positivity) (by positivity)))
  have hle : ζ₆ ≤ (1 / 2 : ℝ) * ζ₄ * (1 - rBar ^ 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have : ζ₆ / ζ₄ ≤ (1 / 2 : ℝ) * (1 - rBar ^ 2) := (div_le_iff₀ hζ₄).mpr (by linarith)
  exact ⟨hζ₆_pos, div_pos hζ₆_pos hζ₄, by linarith, by linarith, by linarith, by linarith⟩

/-- **Repaired Theorem 2**: finite-horizon linear convergence to the global
optimum under the Polyak–Łojasiewicz condition for `dpp2GenState`. -/
theorem dpp2GenState_PL_convergence {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothLocalObjectives M f) (hf_lb : IsLowerBoundedGlobal f)
    {ν : ℝ} (hPL : IsPolyakLojasiewicz ν f)
    {c_α c_θ γ ρ τ θ α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (hgBar : lambdaMaxG L α β = gBar) (hγ : 0 < γ) (hτ : 0 < τ)
    (hτlMin : 1 ≤ τ * lambdaMinPosL L) (hτρ : τ ≤ ρ) (hα_pos : 0 < α) (hα : α = c_α * gBar)
    (hc_θ : 0 < c_θ) (hθ : θ = c_θ * gBar) (hθ_le : θ ≤ 1) (hgBar_le : gBar ≤ 1)
    (hρgBar : ρ * lambdaMaxL L * gBar ≤ 1)
    (hgBar_hi : gBar < 4 / (kappaG L α β * c_θ ^ 2 * τ * lambdaMaxL L))
    (h12 : lyapXi2 (lambdaMaxL L) (maxSmoothness M) c_θ γ τ ρ * gBar <
      lyapXi1 (lambdaMinPosL L) (lambdaMaxL L) (kappaG L α β) (maxSmoothness M) c_α c_θ τ ρ)
    (h345 : 0 < lyapXi3 (lambdaMinPosL L) (kappaG L α β) c_θ γ τ -
      lyapXi4 c_θ * gBar - lyapXi5 c_θ * gBar ^ 2)
    (h67 : lyapXi7 (maxSmoothness M) * α < lyapXi6)
    {u_w u_e r : Fin N → ℝ} (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, r i ∈ Set.Ioo (0 : ℝ) 1)
    (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ) :
    let lMin := lambdaMinPosL L; let lMax := lambdaMaxL L; let kG := kappaG L α β
    let MBar := maxSmoothness M; let ζ₃ := lyapZeta3 lMax kG θ τ gBar
    let ζ₄ := lyapZeta4 lMin θ τ gBar; let rBar := maxNoiseDecay r
    let ζ₆ := lyapZeta6 lMin lMax kG MBar c_α c_θ γ τ ρ gBar α ν N ζ₄ rBar
    let ζ := ζ₆ / ζ₄; let D₁ := noiseWeightD1 lMax MBar τ gBar α
    let D₂ := noiseWeightD2 lMax gBar β; let μ := horizonNoiseMeasure (d := d) r u_w u_e k
    ∫ ω, (‖(projK N d).toEuclideanLin (dpp2GenState f L ρ τ α β η (horizonNoiseW ω)
          (horizonNoiseE ω) x₀ k).1‖ ^ 2 + (globalObjective f (consensusAvg
        (dpp2GenState f L ρ τ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).1) - optValue f))
      ∂μ ≤ (1 - ζ) ^ k * (1 / ζ₃) * (ζ₄ * lyapunovHatV f x₀ 0 +
      2 * (N : ℝ) * (d : ℝ) * (D₁ + D₂) * (maxNoiseInit u_w u_e) ^ 2 / (1 - ζ - rBar ^ 2)) := by
  dsimp only; set lMin := lambdaMinPosL L; set lMax := lambdaMaxL L; set kG := kappaG L α β
  set MBar := maxSmoothness M; set ζ₃ := lyapZeta3 lMax kG θ τ gBar; set rBar := maxNoiseDecay r
  set ζ₄ := lyapZeta4 lMin θ τ gBar; set D₁ := noiseWeightD1 lMax MBar τ gBar α
  set ζ₆ := lyapZeta6 lMin lMax kG MBar c_α c_θ γ τ ρ gBar α ν N ζ₄ rBar; set ζ := ζ₆ / ζ₄
  set D₂ := noiseWeightD2 lMax gBar β; set μ := horizonNoiseMeasure (d := d) r u_w u_e k
  have hr_pos : ∀ i : Fin N, 0 < r i := fun i ↦ (hr i).1
  have _ := isProbabilityMeasure_horizonNoiseMeasure (d := d) hu_w hu_e hr_pos k
  have hgBar_pos : 0 < gBar := hgBar ▸ lambdaMaxG_pos hN hd hL hβ hβα
  have hζ₄_pos : 0 < ζ₄ := by linarith [one_le_lyapZeta4 lMin θ τ gBar]
  obtain ⟨_, hζ_pos, _, hζ_lt1, hrζ, _⟩ := lyapZeta6_div_lyapZeta4_mem_Ioo (by omega : 0 < N)
    hgBar_pos hα_pos hPL.pos hζ₄_pos (maxNoiseDecay_mem_Ioo hr) h12 h345
  obtain ⟨hζ₃_pos, _⟩ := lyapZeta3_pos hgBar_pos (by linarith [one_le_kappaG hN hd hL hβ hβα])
    hτ (hL.lambdaMaxL_pos hN hd) hc_θ hθ hgBar_hi
  let traj := dpp2GenState f L ρ τ α β η; let V : ℕ → NPair N d k → ℝ := fun m ω ↦
    let s := traj (horizonNoiseW ω) (horizonNoiseE ω) x₀ m; lyapunovV f L τ θ α β s.1 s.2.2
  have hstep_pt : ∀ m ω, V (m + 1) ω ≤ (1 - ζ) * V m ω +
      (D₁ * ‖horizonNoiseW ω m‖ ^ 2 + D₂ * ‖horizonNoiseE ω m‖ ^ 2) := fun m ω ↦ by
    dsimp only [V]
    have hdesc := lyapunovV_dpp2GenState_succ_sub_le hN hd hL hf hβ hβα hgBar hγ hτ hτlMin hτρ
      hα_pos hα hc_θ hθ hθ_le hgBar_le hρgBar η (horizonNoiseW ω) (horizonNoiseE ω) x₀ m
    dsimp only at hdesc; set xm := (traj (horizonNoiseW ω) (horizonNoiseE ω) x₀ m).1
    set qm := (traj (horizonNoiseW ω) (horizonNoiseE ω) x₀ m).2.2
    have hga_lb : α * ν / (4 * (N : ℝ)) * (globalObjective f (consensusAvg xm) - optValue f) ≤
        (α / 8) * ‖(projJ N d).toEuclideanLin (gradAvgAtConsensus f xm)‖ ^ 2 := by
      have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
      rw [norm_projJ_gradAvgAtConsensus_sq (fun i ↦ hf.differentiable i (consensusAvg xm))]
      exact ((mul_le_mul_of_nonneg_left (hPL.two_mul_sub_le_norm_grad_sq (consensusAvg xm))
        (by positivity : 0 ≤ α / (8 * (N : ℝ)))).trans_eq'
        (by field_simp [hNp.ne']; ring)).trans_eq (by field_simp [hNp.ne'])
    have hζ₆e : ζ₆ = _ := lyapZeta6_apply lMin lMax kG MBar c_α c_θ γ τ ρ gBar α ν N ζ₄ rBar
    have hVle : ζ * lyapunovV f L τ θ α β xm qm ≤ ζ₆ * lyapunovHatV f xm qm := by
      have hle := lyapunovV_le_zeta4_mul_hatV hN hd hL hf_lb hβ hβα hτ
        (hθ ▸ mul_pos hc_θ hgBar_pos : 0 < θ) xm qm
      rw [hgBar, show lyapZeta4 (lambdaMinPosL L) θ τ gBar = ζ₄ from rfl] at hle
      exact (mul_le_mul_of_nonneg_left hle hζ_pos.le).trans_eq
        (by dsimp only [ζ₆, rBar]; field_simp [hζ₄_pos.ne'])
    rw [lyapunovHatV_apply, quadFormNormSq_projK, quadFormNormSq_projK] at hVle
    linarith [mul_le_mul_of_nonneg_right (hζ₆e ▸ min_le_left _ _)
        (sq_nonneg ‖(projK N d).toEuclideanLin xm‖),
      mul_le_mul_of_nonneg_right (hζ₆e ▸ (min_le_right _ _).trans (min_le_left _ _))
        (sq_nonneg ‖(projK N d).toEuclideanLin (dualGradVarS f xm qm)‖),
      mul_le_mul_of_nonneg_right (hζ₆e ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))) (globalObjective_sub_optValue_nonneg hf_lb (consensusAvg xm)),
      mul_nonneg (mul_nonneg hα_pos.le (sub_pos.mpr h67).le)
        (sq_nonneg ‖(projJ N d).toEuclideanLin (gradient (stackedObjective f) xm)‖)]
  have hV_int m := integrable_lyapunovV_horizon hf hf_lb L ρ τ θ α β η x₀ hu_w hu_e hr_pos k m
  let stepE (t : ℕ) : ℝ :=
    ∫ p, (D₁ * ‖p.1‖ ^ 2 + D₂ * ‖p.2‖ ^ 2) ∂stepNoiseMeasure (d := d) r u_w u_e t
  have hind : ∀ m ≤ k, ∫ ω, V m ω ∂μ ≤ (1 - ζ) ^ m * (∫ ω, V 0 ω ∂μ) +
      ∑ t ∈ Finset.range m, (1 - ζ) ^ (m - 1 - t) * stepE t := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; let t0 : Fin k := ⟨m, hm⟩
      have hwn := integrable_horizonNoise_weighted_eval (d := d) hu_w hu_e hr_pos D₁ D₂ k t0
      have hint := integral_mono (hV_int (m + 1)) (((hV_int m).const_mul (1 - ζ)).add hwn)
        fun ω ↦ by
          dsimp only [Pi.add_apply]; rw [← horizonNoiseW_coe ω t0, ← horizonNoiseE_coe ω t0]
          exact hstep_pt m ω
      dsimp only [Pi.add_apply] at hint
      rw [integral_add ((hV_int m).const_mul (1 - ζ)) hwn, integral_const_mul,
        integral_horizonNoise_weighted_eval hu_w hu_e hr_pos D₁ D₂ k t0] at hint
      have hsum_eq : (1 - ζ) * ∑ t ∈ Finset.range m, (1 - ζ) ^ (m - 1 - t) * stepE t + stepE m =
          ∑ t ∈ Finset.range (m + 1), (1 - ζ) ^ (m - t) * stepE t := by
        rw [Finset.mul_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
        exact congrArg (· + _) (Finset.sum_congr rfl fun t ht ↦ by rw [← mul_assoc, ← pow_succ',
          show m - 1 - t + 1 = m - t by have := Finset.mem_range.mp ht; omega])
      refine hint.trans ?_; simp only [Nat.add_sub_cancel]; rw [← hsum_eq, pow_succ', mul_assoc]
      linarith [mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hm)) (sub_nonneg.mpr hζ_lt1.le)]
  have hV0_le : ∫ ω, V 0 ω ∂μ ≤ ζ₄ * lyapunovHatV f x₀ 0 := by
    rw [show ∫ ω, V 0 ω ∂μ = lyapunovV f L τ θ α β x₀ 0 from by
      dsimp only [V, traj]; simp [integral_const, probReal_univ]]
    dsimp only [ζ₄]; rw [← hgBar]
    exact lyapunovV_le_zeta4_mul_hatV hN hd hL hf_lb hβ hβα hτ
      (hθ ▸ mul_pos hc_θ hgBar_pos : 0 < θ) x₀ 0
  have hVk_le : ∫ ω, V k ω ∂μ ≤ (1 - ζ) ^ k * (ζ₄ * lyapunovHatV f x₀ 0 + 2 * (N : ℝ) * (d : ℝ) *
      (D₁ + D₂) * (maxNoiseInit u_w u_e) ^ 2 / (1 - ζ - rBar ^ 2)) := by
    have hdisc := expected_discounted_noise_sum_le (d := d)
      (noiseWeightD1_nonneg (lMax := lMax) (τ := τ) (maxSmoothness_nonneg hf) hgBar_pos hα_pos)
      (noiseWeightD2_nonneg lMax hgBar_pos β) hu_w hu_e hr_pos hrζ k
    change ∑ t ∈ Finset.range k, (1 - ζ) ^ (k - 1 - t) * stepE t ≤ _ at hdisc; linarith
      [hind k le_rfl, mul_le_mul_of_nonneg_left hV0_le (pow_nonneg (sub_nonneg.mpr hζ_lt1.le) k)]
  have hmono := integral_mono ((integrable_consensusAndGap_horizon hf hf_lb L ρ τ α β η x₀ hu_w
      hu_e hr_pos k k).const_mul ζ₃) (hV_int k) fun ω ↦ by
    set sk := traj (horizonNoiseW ω) (horizonNoiseE ω) x₀ k
    have hge := (lyapunovV_ge_zeta3_mul_hatV hN hd hL hf_lb hβ hβα hτ hc_θ (hgBar ▸ hθ)
      (hgBar ▸ hgBar_hi) sk.1 sk.2.2).1
    rw [hgBar] at hge; refine (mul_le_mul_of_nonneg_left ?_ hζ₃_pos.le).trans hge
    rw [lyapunovHatV_apply, quadFormNormSq_projK, quadFormNormSq_projK]
    linarith [sq_nonneg ‖(projK N d).toEuclideanLin (dualGradVarS f sk.1 sk.2.2)‖]
  rw [integral_const_mul] at hmono
  have hm2 := mul_le_mul_of_nonneg_left (hmono.trans hVk_le) (inv_nonneg.mpr hζ₃_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hζ₃_pos.ne', one_mul, ← one_div, mul_left_comm, ← mul_assoc]
    at hm2

/-- **Theorem 2 discrepancy counterexample (singularity in $\zeta_6^{\mathrm{orig}}$)**: with
`L = pathMatrixL3 1`, `f = shiftedQuadObjectives 0` ($\nu = 3$), and repaired stepsizes, choosing
$r_i = \sqrt{1 - \min(1/2, m / (2 \zeta_4))} \in (0, 1)$ makes the unamended branch
$\zeta_4(1 - \bar{r}^2)$ minimal in $\zeta_6^{\mathrm{orig}}$, forcing
$1 - \zeta^{\mathrm{orig}} - \bar{r}^2 = 0$ (refuting $1 - \zeta > \bar{r}^2$). -/
theorem theorem2_unamended_zeta6_singularity :
    let L := pathMatrixL3 1; let M : Fin 3 → ℝ := fun _ ↦ 1
    let f := shiftedQuadObjectives (0 : EuclideanSpace ℝ (Fin 1))
    ∃ c_α c_θ γ ρ τ θ α β gBar : ℝ, ∃ r : Fin 3 → ℝ,
      let lMin := lambdaMinPosL L; let lMax := lambdaMaxL L; let kG := kappaG L α β
      let MBar := maxSmoothness M; let ζ₄ := lyapZeta4 lMin θ τ gBar; let rBar := maxNoiseDecay r
      let ζ₆_orig := min (gBar * (lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ -
          lyapXi2 lMax MBar c_θ γ τ ρ * gBar))
        (min (gBar ^ 2 * (lyapXi3 lMin kG c_θ γ τ - lyapXi4 c_θ * gBar - lyapXi5 c_θ * gBar ^ 2))
          (min (α * 3 * (3 : ℝ) / 4) (ζ₄ * (1 - rBar ^ 2))))
      let ζ_orig := ζ₆_orig / ζ₄
      IsConsensusLaplacian L ∧ IsSmoothLocalObjectives M f ∧ IsLowerBoundedGlobal f ∧
        IsPolyakLojasiewicz 3 f ∧ Dpp2StepsizeAdmissible L M c_α c_θ γ ρ τ θ α β gBar ∧
        (∀ i : Fin 3, r i ∈ Set.Ioo (0 : ℝ) 1) ∧
        0 < ζ_orig ∧ ζ_orig < 1 ∧ 1 - ζ_orig - rBar ^ 2 = 0 := by
  dsimp only; let L := pathMatrixL3 1; let M : Fin 3 → ℝ := fun _ ↦ 1
  let f := shiftedQuadObjectives (0 : EuclideanSpace ℝ (Fin 1))
  have hL := isConsensusLaplacian_pathMatrixL3 1
  have hf := isSmoothLocalObjectives_shiftedQuadObjectives (0 : EuclideanSpace ℝ (Fin 1))
  obtain ⟨c_α, c_θ, γ, ρ, τ, θ, α, β, gBar, _, _, hβnn, hβpos, hβα, hgBar, hgBar_pos, hgBar_le,
    hγ, hτ, hτlMin, hτρ, _, hα_pos, hα, _, hc_θ, hθ_pos, hθ, hθ_le, hρgBar, hgBar_hi, h12,
    h12_pos, h345, h67, _, hz5⟩ :=
    exists_dpp2_stepsize_lt (by omega : 2 ≤ 3) Nat.one_pos hL hf one_pos
  obtain ⟨_, hz3_pos, _, hz4_ge, _, _, _, _⟩ :=
    dpp2_admissible_sandwich_and_posDef (by omega : 2 ≤ 3) Nat.one_pos hL hf hβnn hβα hgBar hτ
      hα_pos hc_θ hθ hgBar_hi h67
  set ζ₄ := lyapZeta4 (lambdaMinPosL L) θ τ gBar
  have hζ₄_pos : 0 < ζ₄ := by linarith [one_le_lyapZeta4 (lambdaMinPosL L) θ τ gBar]
  set b1 := gBar * (lyapXi1 (lambdaMinPosL L) (lambdaMaxL L) (kappaG L α β)
    (maxSmoothness M) c_α c_θ τ ρ - lyapXi2 (lambdaMaxL L) (maxSmoothness M) c_θ γ τ ρ * gBar)
  set b2 := gBar ^ 2 * (lyapXi3 (lambdaMinPosL L) (kappaG L α β) c_θ γ τ -
    lyapXi4 c_θ * gBar - lyapXi5 c_θ * gBar ^ 2)
  let m := min b1 (min b2 (α * 3 * (3 : ℝ) / 4)); let s := min (1 / 2 : ℝ) (m / (2 * ζ₄))
  have hm_pos : 0 < m := lt_min (mul_pos hgBar_pos h12_pos)
    (lt_min (mul_pos (sq_pos_of_pos hgBar_pos) h345) (by positivity))
  have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hm_pos (by positivity))
  have hs_le : s ≤ 1 / 2 := min_le_left _ _
  have hζ₄s_lt : ζ₄ * s < m := by
    linarith [mul_le_mul_of_nonneg_left (min_le_right (1 / 2 : ℝ) (m / (2 * ζ₄))) hζ₄_pos.le,
      show ζ₄ * (m / (2 * ζ₄)) = m / 2 by field_simp [hζ₄_pos.ne']]
  let r : Fin 3 → ℝ := fun _ ↦ Real.sqrt (1 - s)
  have hrBar_sq : (maxNoiseDecay r) ^ 2 = 1 - s :=
    (maxNoiseDecay_const (N := 3) _).symm ▸ Real.sq_sqrt (by linarith)
  have hζ₆_div : min b1 (min b2 (min (α * 3 * (3 : ℝ) / 4)
      (ζ₄ * (1 - (maxNoiseDecay r) ^ 2)))) / ζ₄ = s := by
    rw [hrBar_sq, show 1 - (1 - s) = s by ring,
      show min b1 (min b2 (min (α * 3 * (3 : ℝ) / 4) (ζ₄ * s))) = ζ₄ * s by
        simpa only [m, min_assoc] using min_eq_right hζ₄s_lt.le]; field_simp [hζ₄_pos.ne']
  exact ⟨c_α, c_θ, γ, ρ, τ, θ, α, β, gBar, r, hL, hf,
    isLowerBoundedGlobal_shiftedQuadObjectives _, isPolyakLojasiewicz_shiftedQuadObjectives _,
    ((dpp2StepsizeAdmissible_iff ..).mpr ⟨hβpos, hβα, hgBar, hgBar_pos, hgBar_le, hγ, hτ, hτlMin,
      hτρ, hα_pos, hα, hc_θ, hθ_pos, hθ, hθ_le, hρgBar, hgBar_hi, h12, h345, h67, hz3_pos,
      hz4_ge, hz5⟩),
    fun _ ↦ ⟨Real.sqrt_pos.mpr (by linarith),
      (Real.sqrt_lt_sqrt (by linarith) (by linarith)).trans_eq Real.sqrt_one⟩,
    hζ₆_div ▸ hs_pos, by rw [hζ₆_div]; linarith, by rw [hζ₆_div, hrBar_sq]; ring⟩

private lemma scaledQuad3_props {a₀ : ℝ} (ha₀ : 0 < a₀) :
    let f : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (a₀ / 2) * ‖x‖ ^ 2
    IsSmoothLocalObjectives (fun _ : Fin 3 ↦ a₀) f ∧ IsLowerBoundedGlobal f ∧
      IsPolyakLojasiewicz (3 * a₀) f ∧ (∀ x, globalObjective f x = (3 * a₀ / 2) * ‖x‖ ^ 2) ∧
      optValue f = 0 ∧ (∀ x, gradient (stackedObjective f) x = a₀ • x) := by
  let f : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (a₀ / 2) * ‖x‖ ^ 2
  have hgrad_f (i : Fin 3) (x : EuclideanSpace ℝ (Fin 1)) : HasGradientAt (f i) (a₀ • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt,
      show f i = fun y ↦ (a₀ / 2) * ‖y - 0‖ ^ 2 from by ext; simp [f]]
    exact ((hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub 0 x)).const_mul
      (a₀ / 2)).congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
  have hgrad_eq : ∀ i x, gradient (f i) x = a₀ • x := fun i x ↦ (hgrad_f i x).gradient
  have hglob : ∀ x, globalObjective f x = (3 * a₀ / 2) * ‖x‖ ^ 2 := fun x ↦ by
    rw [globalObjective_apply, Fin.sum_univ_three]; dsimp only [f]; ring
  have hopt0 : optValue f = 0 := by
    rw [optValue_def]
    exact le_antisymm
      (csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; rw [hglob y]; positivity⟩ ⟨0, by rw [hglob 0]; simp⟩)
      (le_csInf ⟨0, ⟨0, by rw [hglob 0]; simp⟩⟩ (by rintro _ ⟨y, rfl⟩; rw [hglob y]; positivity))
  refine ⟨isSmoothLocalObjectives_iff_lipschitz.mpr fun i ↦ ⟨ha₀.le, fun x ↦
      (hgrad_f i x).differentiableAt, fun x y ↦ by
        rw [hgrad_eq i x, hgrad_eq i y, ← smul_sub, norm_smul, Real.norm_of_nonneg ha₀.le]⟩,
    isLowerBoundedGlobal_iff.mpr ⟨0, by rintro _ ⟨x, rfl⟩; rw [hglob x]; positivity⟩,
    isPolyakLojasiewicz_iff.mpr ⟨by positivity, fun x ↦ ?_⟩, hglob, hopt0, fun x ↦ by
      rw [gradient_stackedObjective (fun i ↦ (hgrad_f i (nodeSlice x i)).differentiableAt)]
      exact ext_nodeSlice fun i ↦ by simp [hgrad_eq]⟩
  have hg : gradient (globalObjective f) x = (3 * a₀) • x := by
    rw [gradient_globalObjective (fun i ↦ (hgrad_f i x).differentiableAt), Fin.sum_univ_three]
    simp_rw [hgrad_eq]; module
  rw [hglob, hopt0, hg, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 3 * a₀), mul_pow]
  linarith [show 2 * (3 * a₀) * ((3 * a₀ / 2) * ‖x‖ ^ 2 - 0) = (3 * a₀) ^ 2 * ‖x‖ ^ 2 by ring]

/-- **Theorem 2 discrepancy counterexample (omitted $1/N$ factor in $\frac{\alpha \nu N}{4}$)**:
on `L = pathMatrixL3 1` ($N = 3, d = 1$) with $f_i(x) = \frac{a_0}{2}\|x\|^2$ ($a_0 = 10^{-10}$,
$\nu = 3 a_0$, $\bar{M} = a_0$), $x_0 = \mathbf{1}_3 \otimes e_0$, $r = 1/2$, $u_w = u_e = 1$, and
valid repaired stepsizes yielding $\zeta_4 = 1$, the unamended rate $\zeta^{\mathrm{orig}} =
\frac{9}{4} \alpha a_0$ overstates the true contraction $(1 - \alpha a_0)^2$, so for any
$\eta^k \in (0, 1)$ there exists a finite horizon $k$ where the unamended Theorem 2 bound fails
strictly. -/
theorem theorem2_unamended_rate_counterexample :
    let L := pathMatrixL3 1; let a₀ : ℝ := 1 / 10 ^ 10; let M : Fin 3 → ℝ := fun _ ↦ a₀
    let f : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (a₀ / 2) * ‖x‖ ^ 2
    let ν : ℝ := 3 * a₀
    let x₀ : EuclideanSpace ℝ (Fin 3 × Fin 1) := replicateVec 3 (EuclideanSpace.single 0 1)
    let u_w : Fin 3 → ℝ := fun _ ↦ 1; let u_e : Fin 3 → ℝ := fun _ ↦ 1
    let r : Fin 3 → ℝ := fun _ ↦ 1 / 2
    let hatV0_orig : ℝ := optimalityGapW f x₀ + (globalObjective f (consensusAvg x₀) - optValue f)
    ∃ c_α c_θ γ ρ τ θ α β gBar : ℝ,
      let lMin := lambdaMinPosL L; let lMax := lambdaMaxL L; let kG := kappaG L α β
      let MBar := maxSmoothness M; let ζ₃ := lyapZeta3 lMax kG θ τ gBar
      let ζ₄ := lyapZeta4 lMin θ τ gBar; let rBar := maxNoiseDecay r
      let ζ₆_orig := min (gBar * (lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ -
          lyapXi2 lMax MBar c_θ γ τ ρ * gBar))
        (min (gBar ^ 2 * (lyapXi3 lMin kG c_θ γ τ - lyapXi4 c_θ * gBar - lyapXi5 c_θ * gBar ^ 2))
          (min (α * ν * (3 : ℝ) / 4) (ζ₄ * (1 - rBar ^ 2))))
      let ζ_orig := ζ₆_orig / ζ₄; let D₁ := noiseWeightD1 lMax MBar τ gBar α
      let D₂ := noiseWeightD2 lMax gBar β
      IsConsensusLaplacian L ∧ IsSmoothLocalObjectives M f ∧ IsLowerBoundedGlobal f ∧
        IsPolyakLojasiewicz ν f ∧ Dpp2StepsizeAdmissible L M c_α c_θ γ ρ τ θ α β gBar ∧
        (∀ i : Fin 3, 0 < u_w i) ∧ (∀ i : Fin 3, 0 < u_e i) ∧
        (∀ i : Fin 3, r i ∈ Set.Ioo (0 : ℝ) 1) ∧ 0 < ζ_orig ∧ ζ_orig < 1 ∧
        0 < 1 - ζ_orig - rBar ^ 2 ∧ lyapunovHatV f x₀ 0 ≤ hatV0_orig ∧
        ∀ η : ℕ → ℝ, (∀ k : ℕ, η k ∈ Set.Ioo (0 : ℝ) 1) →
          ∃ k : ℕ, (1 - ζ_orig) ^ k * (1 / ζ₃) * (ζ₄ * hatV0_orig +
            2 * (3 : ℝ) * (1 : ℝ) * (D₁ + D₂) * (maxNoiseInit u_w u_e) ^ 2 /
              (1 - ζ_orig - rBar ^ 2)) <
          ∫ ω, (‖(projK 3 1).toEuclideanLin (dpp2GenState f L ρ τ α β η (horizonNoiseW ω)
              (horizonNoiseE ω) x₀ k).1‖ ^ 2 + (globalObjective f (consensusAvg (dpp2GenState f L
              ρ τ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).1) - optValue f))
            ∂(horizonNoiseMeasure (N := 3) (d := 1) r u_w u_e k) := by
  dsimp only; let L := pathMatrixL3 1; let a₀ : ℝ := 1 / 10 ^ 10; let ν : ℝ := 3 * a₀
  let M : Fin 3 → ℝ := fun _ ↦ a₀
  let f : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (a₀ / 2) * ‖x‖ ^ 2
  let x₀ : EVec 3 1 := replicateVec 3 (EuclideanSpace.single 0 1)
  let u_w : Fin 3 → ℝ := fun _ ↦ 1; let u_e := u_w; let r : Fin 3 → ℝ := fun _ ↦ 1 / 2
  have hL := isConsensusLaplacian_pathMatrixL3 1
  obtain ⟨hf, hf_lb, hPL, hglob, hopt, hgrad_stk⟩ := scaledQuad3_props (by norm_num : 0 < a₀)
  let c_α : ℝ := 5 / 4; let c_θ : ℝ := 8; let γ : ℝ := 1 / 8; let ρ : ℝ := 100; let τ : ℝ := 2
  let gBar : ℝ := 1 / 10 ^ 7; let θ := c_θ * gBar; let α := c_α * gBar; let β := (α - gBar) / 1
  have hlMin := lambdaMinPosL_pathMatrixL3 Nat.one_pos; have hkL := kappaL_pathMatrixL3 Nat.one_pos
  have hlMax : lambdaMaxL L = 3 := lambdaMaxL_pathMatrixL3 Nat.one_pos
  have hkG : kappaG L α β = 2 := by
    rw [show α = c_α * gBar from rfl,
      show β = (c_α * gBar - gBar) / lambdaMinPosL L by rw [hlMin],
      kappaG_param (by omega : 2 ≤ 3) Nat.one_pos hL (by rw [hkL]; norm_num [c_α])
        (by norm_num [gBar]), hkL]; norm_num [c_α]
  have hMBar : maxSmoothness M = a₀ := maxSmoothness_const a₀
  have hrBar : maxNoiseDecay r = 1 / 2 := maxNoiseDecay_const _
  set ζ₃ := lyapZeta3 (lambdaMaxL L) (kappaG L α β) θ τ gBar
  set ζ₄ := lyapZeta4 (lambdaMinPosL L) θ τ gBar
  have hζ₃_pos : 0 < ζ₃ := (lyapZeta3_pos (by norm_num [gBar]) (by rw [hkG]; norm_num)
    (by norm_num [τ]) (by rw [hlMax]; norm_num) (by norm_num [c_θ]) rfl
    (by rw [hkG, hlMax]; norm_num [c_θ, τ, gBar])).1
  have hζ₄_eq : ζ₄ = 1 := by
    dsimp only [ζ₄]; rw [lyapZeta4_apply, hlMin, lyapZeta2_apply]; dsimp only
    have hs : Real.sqrt ((gBar * (θ + 1 / (τ * 1)) - 1) ^ 2 + θ ^ 2) ≤
        1 - gBar * (θ + 1 / (τ * 1)) + θ :=
      (Real.sqrt_le_left (by norm_num [gBar, θ, c_θ, τ])).mpr (by norm_num [gBar, θ, c_θ, τ])
    exact max_eq_right (by linarith)
  set b1 := gBar * (lyapXi1 (lambdaMinPosL L) (lambdaMaxL L) (kappaG L α β) (maxSmoothness M)
    c_α c_θ τ ρ - lyapXi2 (lambdaMaxL L) (maxSmoothness M) c_θ γ τ ρ * gBar)
  set b2 := gBar ^ 2 * (lyapXi3 (lambdaMinPosL L) (kappaG L α β) c_θ γ τ -
    lyapXi4 c_θ * gBar - lyapXi5 c_θ * gBar ^ 2)
  set b3 := α * ν * (3 : ℝ) / 4; set b4 := ζ₄ * (1 - (maxNoiseDecay r) ^ 2)
  have hb3_b1 : b3 ≤ b1 := by
    dsimp only [b3, b1]; rw [hlMin, hlMax, hkG, hMBar, lyapXi1_apply, lyapXi2_apply]
    norm_num [a₀, ν, c_α, c_θ, γ, ρ, τ, gBar, α]
  have hb3_b2 : b3 ≤ b2 := by
    dsimp only [b3, b2]; rw [hlMin, hkG, lyapXi3_apply, lyapXi4_apply, lyapXi5_apply]
    norm_num [a₀, ν, c_α, c_θ, γ, τ, gBar, α]
  have hb3_b4 : b3 ≤ b4 := by
    dsimp only [b3, b4]; rw [hζ₄_eq, hrBar]; norm_num [a₀, ν, c_α, gBar, α]
  have hb3_pos : 0 < b3 := by norm_num [b3, α, ν, c_α, gBar, a₀]
  have hgBar_pos : 0 < gBar := by norm_num [gBar]
  have h12 : lyapXi2 (lambdaMaxL L) (maxSmoothness M) c_θ γ τ ρ * gBar <
      lyapXi1 (lambdaMinPosL L) (lambdaMaxL L) (kappaG L α β) (maxSmoothness M) c_α c_θ τ ρ :=
    sub_pos.mp ((mul_pos_iff_of_pos_left hgBar_pos).mp (hb3_pos.trans_le hb3_b1 : 0 < b1))
  have h345 : 0 < lyapXi3 (lambdaMinPosL L) (kappaG L α β) c_θ γ τ -
      lyapXi4 c_θ * gBar - lyapXi5 c_θ * gBar ^ 2 :=
    (mul_pos_iff_of_pos_left (sq_pos_of_pos hgBar_pos)).mp (hb3_pos.trans_le hb3_b2 : 0 < b2)
  have h67 : lyapXi7 (maxSmoothness M) * α < lyapXi6 := by
    rw [hMBar, lyapXi7_apply, lyapXi6_def]; norm_num [a₀, α, c_α, gBar]
  set ζ_orig := min b1 (min b2 (min b3 b4)) / ζ₄
  have hζ_eq : ζ_orig = (9 / 4 : ℝ) * α * a₀ := by
    rw [show ζ_orig = min b1 (min b2 (min b3 b4)) / ζ₄ from rfl, min_eq_left hb3_b4,
      min_eq_right hb3_b2, min_eq_right hb3_b1, hζ₄_eq, div_one]; dsimp only [b3, ν]; ring
  have hden_pos : 0 < 1 - ζ_orig - (maxNoiseDecay r) ^ 2 := by
    rw [hζ_eq, hrBar]; norm_num [α, c_α, gBar, a₀]
  have hx₀_avg : consensusAvg x₀ = EuclideanSpace.single 0 1 := consensusAvg_replicateVec _
  have hhat_le : lyapunovHatV f x₀ 0 ≤
      optimalityGapW f x₀ + (globalObjective f (consensusAvg x₀) - optValue f) := by
    rw [lyapunovHatV_apply, optimalityGapW_apply, quadFormNormSq_projK_eq_norm_sub_sq,
      projJ_toEuclideanLin_apply, dualGradVarS_def, zero_add, gradAvgAtConsensus_def,
      projJ_toEuclideanLin_apply, hgrad_stk, hx₀_avg, quadFormNormSq_projK_eq_norm_sub_sq,
      map_smul, projJ_toEuclideanLin_apply, hx₀_avg, sub_self, norm_zero, sq, mul_zero, zero_add]
    change ‖a₀ • x₀ - a₀ • x₀‖ ^ 2 + _ ≤ _
    rw [sub_self, norm_zero, sq, mul_zero, zero_add]; exact le_add_of_nonneg_left (by positivity)
  refine ⟨c_α, c_θ, γ, ρ, τ, θ, α, β, gBar, hL, hf, hf_lb, hPL,
    ((dpp2StepsizeAdmissible_iff ..).mpr ⟨by norm_num [β, α, c_α, gBar],
      by rw [hlMax]; norm_num [β, α, c_α, gBar],
      (by rw [show β = (c_α * gBar - gBar) / lambdaMinPosL L by rw [hlMin]]
          exact lambdaMaxG_param (by omega) Nat.one_pos hL c_α gBar),
      hgBar_pos, by norm_num [gBar], by norm_num [γ], by norm_num [τ], by rw [hlMin]; norm_num [τ],
      by norm_num [τ, ρ], by norm_num [α, c_α, gBar], rfl, by norm_num [c_θ],
      by norm_num [θ, c_θ, gBar], rfl, by norm_num [θ, c_θ, gBar],
      by rw [hlMax]; norm_num [ρ, gBar], by rw [hkG, hlMax]; norm_num [gBar, c_θ, τ],
      h12, h345, h67, hζ₃_pos, hζ₄_eq.ge,
      lyapZeta5_pos hgBar_pos (by norm_num [α, c_α, gBar]) h12 h67⟩),
    fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ ⟨by norm_num, by norm_num⟩,
    by change 0 < ζ_orig; rw [hζ_eq]; norm_num [α, c_α, gBar, a₀],
    by change ζ_orig < 1; rw [hζ_eq]; norm_num [α, c_α, gBar, a₀], hden_pos, hhat_le, fun η _ ↦ ?_⟩
  let traj := dpp2GenState f L ρ τ α β η
  let avg0 : EVec 3 1 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ consensusAvg w 0
      map_add' := fun u v ↦ by simp [consensusAvg_add]
      map_smul' := fun c u ↦ by simp [consensusAvg_smul] }
  have hrec w e (m : ℕ) : consensusAvg (traj w e x₀ (m + 1)).1 0 =
      (1 - α * a₀) * consensusAvg (traj w e x₀ m).1 0 + consensusAvg (w m) 0 := by
    have hp n := congrArg Prod.fst
      (dpp2GenState_proj_eq_dpp2ReducedState f L (by norm_num [ρ] : ρ ≠ 0) τ α β η w e x₀ n)
    have hs := congrArg (fun v : EVec 3 1 ↦ v (0, 0))
      (projJ_dpp2ReducedState_sub hL f ρ τ α β w e x₀ m)
    rw [← hp m, ← hp (m + 1), map_sub, projJ_toEuclideanLin_apply, projJ_toEuclideanLin_apply,
      hgrad_stk, map_smul, projJ_toEuclideanLin_apply, projJ_toEuclideanLin_apply] at hs
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      replicateVec_apply] at hs; linarith
  have hbase_pos : 0 < (1 - α * a₀) ^ 2 := by norm_num [α, c_α, gBar, a₀]
  set q : ℝ := (1 - ζ_orig) / (1 - α * a₀) ^ 2
  have hq_nn : 0 ≤ q := div_nonneg (by rw [hζ_eq]; norm_num [α, c_α, gBar, a₀]) hbase_pos.le
  set D₁ := noiseWeightD1 (lambdaMaxL L) (maxSmoothness M) τ gBar α
  set D₂ := noiseWeightD2 (lambdaMaxL L) gBar β
  set C := (1 / ζ₃) * (ζ₄ * (optimalityGapW f x₀ + (globalObjective f (consensusAvg x₀) -
    optValue f)) + 2 * (3 : ℝ) * (1 : ℝ) * (D₁ + D₂) * (maxNoiseInit u_w u_e) ^ 2 /
      (1 - ζ_orig - (maxNoiseDecay r) ^ 2))
  have hD1_nn : 0 ≤ D₁ := noiseWeightD1_nonneg (maxSmoothness_nonneg hf)
    (by norm_num [gBar]) (by norm_num [α, c_α, gBar])
  have hD2_nn : 0 ≤ D₂ := noiseWeightD2_nonneg (lambdaMaxL L) (by norm_num [gBar]) β
  have hgap_pos : 0 < optimalityGapW f x₀ + (globalObjective f (consensusAvg x₀) - optValue f) :=
    add_pos_of_nonneg_of_pos (optimalityGapW_nonneg f x₀)
      (by rw [hx₀_avg, hglob, hopt]; norm_num [a₀])
  have hC_pos : 0 < C := by dsimp only [C]; rw [hζ₄_eq, one_mul]; positivity
  obtain ⟨k, hk_ge⟩ := Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn
    ((div_lt_one hbase_pos).mpr (by rw [hζ_eq]; norm_num [α, c_α, gBar, a₀])))
    ((3 * a₀ / 2) / C) (by positivity)
  have hRHS_lt : (1 - ζ_orig) ^ k * C < (3 * a₀ / 2) * (1 - α * a₀) ^ (2 * k) := by
    have hk1 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (by simpa [Real.dist_eq, abs_of_nonneg hq_nn] using hk_ge k le_rfl)
      (pow_pos hbase_pos k)) hC_pos
    rw [← mul_pow, show q * (1 - α * a₀) ^ 2 = 1 - ζ_orig by
      dsimp only [q]; exact div_mul_cancel₀ _ hbase_pos.ne'] at hk1
    exact hk1.trans_eq (by rw [← pow_mul]; field_simp [hC_pos.ne'])
  let μ := horizonNoiseMeasure (N := 3) (d := 1) r u_w u_e k
  have _ := isProbabilityMeasure_horizonNoiseMeasure (d := 1) (r := r) (u_w := u_w) (u_e := u_e)
    (fun _ ↦ one_pos) (fun _ ↦ one_pos) (fun _ ↦ by norm_num) k
  let φm (m : ℕ) (ω : NPair 3 1 k) := avg0 (traj (horizonNoiseW ω) (horizonNoiseE ω) x₀ m).1
  have hmean : ∀ m ≤ k, Integrable (φm m) μ ∧ ∫ ω, φm m ω ∂μ = (1 - α * a₀) ^ m := by
    intro m; induction m with
    | zero => intro _; simp [φm, avg0, traj, dpp2GenState_zero, hx₀_avg, integral_const]
    | succ m ih =>
      intro hm; obtain ⟨ih_i, ih_v⟩ := ih (Nat.le_of_lt hm); let t0 : Fin k := ⟨m, hm⟩
      obtain ⟨hni, hnz⟩ := horizonNoise_clm_pair_zero (r := r) (u_w := u_w) (u_e := u_e)
        (fun _ ↦ one_pos) (fun _ ↦ one_pos) (fun _ ↦ by norm_num) k t0 avg0 0
      rw [show φm (m + 1) = fun ω ↦ (1 - α * a₀) * φm m ω +
          (avg0 (ω t0).1 + (0 : EVec 3 1 →L[ℝ] ℝ) (ω t0).2) from funext fun ω ↦ by
        change consensusAvg (traj _ _ x₀ (m + 1)).1 0 =
          (1 - α * a₀) * consensusAvg (traj _ _ x₀ m).1 0 + (consensusAvg (ω t0).1 0 + 0)
        rw [hrec, horizonNoiseW_coe ω t0, add_zero]]
      exact ⟨(ih_i.const_mul _).add hni, by
        rw [integral_add (ih_i.const_mul _) hni, integral_const_mul, hnz, ih_v, add_zero]
        exact (pow_succ' _ _).symm⟩
  obtain ⟨hφ_int, hφ_mean⟩ := hmean k le_rfl
  have hE_lb := sq_mean_mul_le_integral (by positivity : 0 < 3 * a₀ / 2) hφ_int
    ((avg0.continuous.comp (continuous_fst.comp
      (continuous_dpp2GenState_omega hf L ρ τ α β η x₀ k k))).pow 2).aestronglyMeasurable
    (integrable_consensusAndGap_horizon hf hf_lb L ρ τ α β η x₀ (r := r) (u_w := u_w)
      (u_e := u_e) (fun _ ↦ one_pos) (fun _ ↦ one_pos) (fun _ ↦ by norm_num) k k)
    fun ω ↦ by
      set xk := (traj (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).1; dsimp only [φm]
      change _ ≤ ‖(projK 3 1).toEuclideanLin xk‖ ^ 2 +
        (globalObjective f (consensusAvg xk) - optValue f)
      rw [hglob, hopt, sub_zero, show (avg0 xk) ^ 2 = ‖consensusAvg xk‖ ^ 2 by
        change (consensusAvg xk 0) ^ 2 = _
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]]
      exact le_add_of_nonneg_left (sq_nonneg _)
  rw [hφ_mean, ← pow_mul, mul_comm k 2] at hE_lb
  exact ⟨k, by rw [mul_assoc]; exact hRHS_lt.trans_le hE_lb⟩

end PLConvergence

/-! ### 4. Joint Convergence and Differential Privacy Feasibility (Section V) -/

section JointFeasibility

private lemma exists_dpp2_joint_params_core {N d K : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    (hK : 1 ≤ K) {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ c_α c_θ γ ρ τ θ α β gBar : ℝ, ∃ u_w u_e r : Fin N → ℝ,
      0 ≤ β ∧ 0 < β ∧ β * lambdaMaxL L < α ∧ lambdaMaxG L α β = gBar ∧ 0 < gBar ∧ gBar ≤ 1 ∧
      0 < γ ∧ 0 < τ ∧ 1 ≤ τ * lambdaMinPosL L ∧ τ ≤ ρ ∧ 0 < α ∧ α = c_α * gBar ∧
      α * maxSmoothness M < 1 ∧ 0 < c_θ ∧ 0 < θ ∧ θ = c_θ * gBar ∧ θ ≤ 1 ∧
      ρ * lambdaMaxL L * gBar ≤ 1 ∧ gBar < 4 / (kappaG L α β * c_θ ^ 2 * τ * lambdaMaxL L) ∧
      lyapXi2 (lambdaMaxL L) (maxSmoothness M) c_θ γ τ ρ * gBar <
        lyapXi1 (lambdaMinPosL L) (lambdaMaxL L) (kappaG L α β) (maxSmoothness M) c_α c_θ τ ρ ∧
      0 < lyapXi3 (lambdaMinPosL L) (kappaG L α β) c_θ γ τ -
        lyapXi4 c_θ * gBar - lyapXi5 c_θ * gBar ^ 2 ∧
      lyapXi7 (maxSmoothness M) * α < lyapXi6 ∧
      0 < lyapZeta5 (lyapXi1 (lambdaMinPosL L) (lambdaMaxL L) (kappaG L α β) (maxSmoothness M)
        c_α c_θ τ ρ) (lyapXi2 (lambdaMaxL L) (maxSmoothness M) c_θ γ τ ρ) lyapXi6
        (lyapXi7 (maxSmoothness M)) gBar α ∧
      (∀ i : Fin N, 0 < u_w i ∧ 0 < u_e i ∧ r i ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ i₀ : Fin N, ∑ k ∈ Finset.Icc 1 K, Real.sqrt (d : ℝ) * (1 / (α * u_e i₀) + 1 / u_w i₀) *
        (α * δ) / ((r i₀) ^ k * (1 - α * maxSmoothness M)) ≤ ε := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let MBar := maxSmoothness M; have hMBar : 0 ≤ MBar := maxSmoothness_nonneg hf
  let u_e0 : ℝ := 2 * ((K : ℝ) * Real.sqrt (d : ℝ) * δ / ε)
  have hu_e0_lb : (K : ℝ) * Real.sqrt (d : ℝ) * δ / ε < u_e0 := by
    dsimp only [u_e0]; linarith [show 0 < (K : ℝ) * Real.sqrt (d : ℝ) * δ / ε by positivity]
  have hnum_pos : 0 < ε - (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_e0 := by
    rw [show (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_e0 = ε / 2 by
      dsimp only [u_e0]; field_simp [hKpos.ne', hsqrt_pos.ne', hδ.ne', hε.ne']]; linarith
  obtain ⟨c_α, c_θ, γ, ρ, τ, θ, α, β, gBar, _, _, hβnn, hβpos, hβα, hgBar, hgBar_pos,
    hgBar_le, hγ, hτ, hτlMin, hτρ, _, hα_pos, hα, hα_lt_ub, hc_θ, hθ_pos, hθ, hθ_le, hρgBar,
    hgBar_hi, h12, _, h345, h67, _, hz5⟩ := exists_dpp2_stepsize_lt hN hd hL hf
    (div_pos hnum_pos (by positivity) : 0 < (ε - (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_e0) /
      ((K : ℝ) * Real.sqrt (d : ℝ) * δ / 1 + ε * MBar))
  have hαM : α * MBar < 1 := (mul_lt_one_of_xi7_mul_lt_xi6 hα_pos.le h67).1
  obtain ⟨hc_nn, hKc_lt⟩ :=
    corollary_dp_param_bound hK hδ hε hMBar one_pos hu_e0_lb hα_pos hαM hα_lt_ub
  let cTilde := Real.sqrt (d : ℝ) * (1 / (α * u_e0) + 1 / 1) * (α * δ) / (1 - α * MBar)
  let a := ((K : ℝ) * cTilde / ε) ^ ((K : ℝ)⁻¹); let r0 : ℝ := (a + 1) / 2
  have ha_lt1 : a < 1 := (Real.rpow_lt_rpow (div_nonneg (mul_nonneg hKpos.le hc_nn) hε.le)
    ((div_lt_one hε).mpr hKc_lt) (inv_pos.mpr hKpos)).trans_eq (Real.one_rpow _)
  have ha_nn : 0 ≤ a := Real.rpow_nonneg (div_nonneg (mul_nonneg hKpos.le hc_nn) hε.le) _
  obtain ⟨hr0_pos, hr0_lt, har0⟩ : 0 < r0 ∧ r0 < 1 ∧ a ≤ r0 := by
    dsimp only [r0]; exact ⟨by linarith, by linarith, by linarith⟩
  exact ⟨c_α, c_θ, γ, ρ, τ, θ, α, β, gBar, fun _ ↦ 1, fun _ ↦ u_e0, fun _ ↦ r0, hβnn, hβpos,
    hβα, hgBar, hgBar_pos, hgBar_le, hγ, hτ, hτlMin, hτρ, hα_pos, hα, hαM, hc_θ, hθ_pos, hθ,
    hθ_le, hρgBar, hgBar_hi, h12, h345, h67, hz5, fun _ ↦ ⟨one_pos, by positivity, hr0_pos,
    hr0_lt⟩, fun _ ↦ le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [cTilde]; rw [mul_comm (r0 ^ k) (1 - α * MBar), ← div_div]))
      (sum_inv_pow_le_of_geom_decay hK hc_nn hε hr0_pos hr0_lt har0)⟩

/-- **Joint convergence and differential privacy parameter existence (Theorem 1 + Theorem 3)**:
for any $N \ge 2$, $d > 0$, $K \ge 1$, $\delta > 0$, $\varepsilon > 0$, smooth lower-bounded local
objectives, and consensus Laplacian $\mathbf{L}$, there exist repaired stepsize and Laplace noise
parameters jointly guaranteeing Theorem 1's sublinear convergence for all horizons $K'$ and
nodewise pure $(\varepsilon, 0)$-differential privacy (and Bayesian posterior bounds) at horizon
$K$. -/
theorem exists_dpp2_convergent_and_dp_params {N d K : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    (hK : 1 ≤ K) {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothLocalObjectives M f) (hf_lb : IsLowerBoundedGlobal f)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ c_α c_θ γ ρ τ θ α β gBar : ℝ, ∃ u_w u_e r : Fin N → ℝ,
      let lMin := lambdaMinPosL L; let lMax := lambdaMaxL L; let kG := kappaG L α β
      let MBar := maxSmoothness M; let xi1 := lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ
      let xi2 := lyapXi2 lMax MBar c_θ γ τ ρ; let ζ₃ := lyapZeta3 lMax kG θ τ gBar
      let ζ₄ := lyapZeta4 lMin θ τ gBar; let ζ₅ := lyapZeta5 xi1 xi2 lyapXi6 (lyapXi7 MBar) gBar α
      let D₁ := noiseWeightD1 lMax MBar τ gBar α; let D₂ := noiseWeightD2 lMax gBar β
      Dpp2StepsizeAdmissible L M c_α c_θ γ ρ τ θ α β gBar ∧
        0 < α ∧ α * MBar < 1 ∧ 0 < β ∧ β * lMax < α ∧ 0 < gBar ∧ gBar ≤ 1 ∧
        0 < γ ∧ 0 < τ ∧ 1 ≤ τ * lMin ∧ τ ≤ ρ ∧ 0 < θ ∧ θ ≤ 1 ∧
        0 < ζ₃ ∧ 1 ≤ ζ₄ ∧ 0 < ζ₅ ∧
        (∀ i : Fin N, 0 < u_w i ∧ 0 < u_e i ∧ r i ∈ Set.Ioo (0 : ℝ) 1) ∧
        (∀ η x₀ K', (∑ k : Fin (K' + 1), ∫ ω, optimalityGapW f
            (dpp2GenState f L ρ τ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ k.1).1
            ∂(horizonNoiseMeasure (d := d) r u_w u_e (K' + 1))) / ((K' : ℝ) + 1) ≤
          (ζ₄ * lyapunovHatV f x₀ 0 + (D₁ + D₂) * (2 * (N : ℝ) * (d : ℝ) *
            (maxNoiseInit u_w u_e) ^ 2 / (1 - (maxNoiseDecay r) ^ 2))) /
            (ζ₅ * ((K' : ℝ) + 1))) ∧
        (∀ (i₀ : Fin N) (F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ),
          IsNodeDeltaAdjacent δ i₀ f F₂ → ∀ η x₀,
            InformationTheory.IsApproxIndistinguishable ε 0
              (dpp2GenTranscriptMeasure f L ρ τ α β η r u_w u_e x₀ K)
              (dpp2GenTranscriptMeasure F₂ L ρ τ α β η r u_w u_e x₀ K) ∧
            ∀ E, MeasurableSet E →
              (jointPriorObs (dpp2GenTranscriptMeasure f L ρ τ α β η r u_w u_e x₀ K)
                (dpp2GenTranscriptMeasure F₂ L ρ τ α β η r u_w u_e x₀ K)).real (Set.univ ×ˢ E)
                  ≠ 0 →
              posteriorProb (dpp2GenTranscriptMeasure f L ρ τ α β η r u_w u_e x₀ K)
                (dpp2GenTranscriptMeasure F₂ L ρ τ α β η r u_w u_e x₀ K) true E ≤ Real.exp ε *
                posteriorProb (dpp2GenTranscriptMeasure f L ρ τ α β η r u_w u_e x₀ K)
                  (dpp2GenTranscriptMeasure F₂ L ρ τ α β η r u_w u_e x₀ K) false E) := by
  obtain ⟨c_α, c_θ, γ, ρ, τ, θ, α, β, gBar, u_w, u_e, r, hβnn, hβpos, hβα, hgBar, hgBar_pos,
    hgBar_le, hγ, hτ, hτlMin, hτρ, hα_pos, hα, hαM, hc_θ, hθ_pos, hθ, hθ_le, hρgBar, hgBar_hi,
    h12, h345, h67, hz5, hn, hbud⟩ := exists_dpp2_joint_params_core hN hd hK hL hf hδ hε
  obtain ⟨_, hz3_pos, _, hz4_ge, _, _, _, _⟩ :=
    dpp2_admissible_sandwich_and_posDef hN hd hL hf hβnn hβα hgBar hτ hα_pos hc_θ hθ hgBar_hi h67
  have hw i := (hn i).1; have he i := (hn i).2.1; have hr i := (hn i).2.2
  exact ⟨c_α, c_θ, γ, ρ, τ, θ, α, β, gBar, u_w, u_e, r,
    (dpp2StepsizeAdmissible_iff L M c_α c_θ γ ρ τ θ α β gBar).mpr ⟨hβpos, hβα, hgBar, hgBar_pos,
      hgBar_le, hγ, hτ, hτlMin, hτρ, hα_pos, hα, hc_θ, hθ_pos, hθ, hθ_le, hρgBar, hgBar_hi, h12,
      h345, h67, hz3_pos, hz4_ge, hz5⟩,
    hα_pos, hαM, hβpos, hβα, hgBar_pos, hgBar_le, hγ, hτ, hτlMin, hτρ, hθ_pos, hθ_le, hz3_pos,
    hz4_ge, hz5, hn, fun η x₀ K' ↦ dpp2GenState_nonconvex_convergence hN hd hL hf hf_lb hβnn hβα
      hgBar hγ hτ hτlMin hτρ hα_pos hα hc_θ hθ hθ_le hgBar_le hρgBar hgBar_hi h12 h345 h67 hw he
      hr η x₀ K',
    fun i₀ F₂ hadj η x₀ ↦ ⟨dpp2GenTranscript_isApproxIndistinguishable hf hadj L ρ τ α β η x₀
      hw he hr hα_pos hαM (hbud i₀), fun E hE hpos ↦ dpp2GenTranscript_posterior_prob_le hf hadj
      L ρ τ α β η x₀ hw he hr hα_pos hαM (hbud i₀) hE hpos⟩⟩

/-- **Joint P-Ł linear convergence and differential privacy parameter existence (Theorem 2 +
Theorem 1 + Theorem 3)**: under `IsPolyakLojasiewicz ν f`, there exist repaired parameters jointly
guaranteeing linear convergence at all steps $k$ and nodewise $(\varepsilon, 0)$-DP at horizon
$K$. -/
theorem exists_dpp2_pl_convergent_and_dp_params {N d K : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    (hK : 1 ≤ K) {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothLocalObjectives M f) (hf_lb : IsLowerBoundedGlobal f)
    {ν : ℝ} (hPL : IsPolyakLojasiewicz ν f) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ c_α c_θ γ ρ τ θ α β gBar : ℝ, ∃ u_w u_e r : Fin N → ℝ,
      let lMin := lambdaMinPosL L; let lMax := lambdaMaxL L; let kG := kappaG L α β
      let MBar := maxSmoothness M; let xi1 := lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ
      let xi2 := lyapXi2 lMax MBar c_θ γ τ ρ; let ζ₃ := lyapZeta3 lMax kG θ τ gBar
      let ζ₄ := lyapZeta4 lMin θ τ gBar; let ζ₅ := lyapZeta5 xi1 xi2 lyapXi6 (lyapXi7 MBar) gBar α
      let rBar := maxNoiseDecay r
      let ζ₆ := lyapZeta6 lMin lMax kG MBar c_α c_θ γ τ ρ gBar α ν N ζ₄ rBar
      let ζ := ζ₆ / ζ₄; let D₁ := noiseWeightD1 lMax MBar τ gBar α
      let D₂ := noiseWeightD2 lMax gBar β
      Dpp2StepsizeAdmissible L M c_α c_θ γ ρ τ θ α β gBar ∧
        0 < α ∧ α * MBar < 1 ∧ 0 < ζ₃ ∧ 1 ≤ ζ₄ ∧ 0 < ζ₅ ∧ 0 < ζ₆ ∧
        0 < ζ ∧ ζ < 1 - rBar ^ 2 ∧ 0 < 1 - ζ - rBar ^ 2 ∧
        (∀ i : Fin N, 0 < u_w i ∧ 0 < u_e i ∧ r i ∈ Set.Ioo (0 : ℝ) 1) ∧
        (∀ η x₀ k, ∫ ω, (‖(projK N d).toEuclideanLin (dpp2GenState f L ρ τ α β η
            (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).1‖ ^ 2 + (globalObjective f (consensusAvg
              (dpp2GenState f L ρ τ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).1) -
            optValue f)) ∂(horizonNoiseMeasure (d := d) r u_w u_e k) ≤ (1 - ζ) ^ k * (1 / ζ₃) *
          (ζ₄ * lyapunovHatV f x₀ 0 + 2 * (N : ℝ) * (d : ℝ) * (D₁ + D₂) *
            (maxNoiseInit u_w u_e) ^ 2 / (1 - ζ - rBar ^ 2))) ∧
        (∀ (i₀ : Fin N) (F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ),
          IsNodeDeltaAdjacent δ i₀ f F₂ → ∀ η x₀,
            InformationTheory.IsApproxIndistinguishable ε 0
              (dpp2GenTranscriptMeasure f L ρ τ α β η r u_w u_e x₀ K)
              (dpp2GenTranscriptMeasure F₂ L ρ τ α β η r u_w u_e x₀ K) ∧
            ∀ E, MeasurableSet E →
              (jointPriorObs (dpp2GenTranscriptMeasure f L ρ τ α β η r u_w u_e x₀ K)
                (dpp2GenTranscriptMeasure F₂ L ρ τ α β η r u_w u_e x₀ K)).real (Set.univ ×ˢ E)
                  ≠ 0 →
              posteriorProb (dpp2GenTranscriptMeasure f L ρ τ α β η r u_w u_e x₀ K)
                (dpp2GenTranscriptMeasure F₂ L ρ τ α β η r u_w u_e x₀ K) true E ≤ Real.exp ε *
                posteriorProb (dpp2GenTranscriptMeasure f L ρ τ α β η r u_w u_e x₀ K)
                  (dpp2GenTranscriptMeasure F₂ L ρ τ α β η r u_w u_e x₀ K) false E) := by
  obtain ⟨c_α, c_θ, γ, ρ, τ, θ, α, β, gBar, u_w, u_e, r, hβnn, hβpos, hβα, hgBar, hgBar_pos,
    hgBar_le, hγ, hτ, hτlMin, hτρ, hα_pos, hα, hαM, hc_θ, hθ_pos, hθ, hθ_le, hρgBar, hgBar_hi,
    h12, h345, h67, hz5, hn, hbud⟩ := exists_dpp2_joint_params_core hN hd hK hL hf hδ hε
  obtain ⟨_, hz3_pos, _, hz4_ge, _, _, _, _⟩ :=
    dpp2_admissible_sandwich_and_posDef hN hd hL hf hβnn hβα hgBar hτ hα_pos hc_θ hθ hgBar_hi h67
  have hw i := (hn i).1; have he i := (hn i).2.1; have hr i := (hn i).2.2
  obtain ⟨hz6_pos, hz_pos, hz_lt, _, _, hden_pos⟩ := lyapZeta6_div_lyapZeta4_mem_Ioo
    (by omega : 0 < N) hgBar_pos hα_pos hPL.pos
    (by linarith [hz4_ge] : 0 < lyapZeta4 (lambdaMinPosL L) θ τ gBar)
    (maxNoiseDecay_mem_Ioo hr) h12 h345
  exact ⟨c_α, c_θ, γ, ρ, τ, θ, α, β, gBar, u_w, u_e, r,
    (dpp2StepsizeAdmissible_iff L M c_α c_θ γ ρ τ θ α β gBar).mpr ⟨hβpos, hβα, hgBar, hgBar_pos,
      hgBar_le, hγ, hτ, hτlMin, hτρ, hα_pos, hα, hc_θ, hθ_pos, hθ, hθ_le, hρgBar, hgBar_hi, h12,
      h345, h67, hz3_pos, hz4_ge, hz5⟩,
    hα_pos, hαM, hz3_pos, hz4_ge, hz5, hz6_pos, hz_pos, hz_lt, hden_pos, hn, fun η x₀ k ↦
      dpp2GenState_PL_convergence hN hd hL hf hf_lb hPL hβnn hβα hgBar hγ hτ hτlMin hτρ hα_pos hα
        hc_θ hθ hθ_le hgBar_le hρgBar hgBar_hi h12 h345 h67 hw he hr η x₀ k,
    fun i₀ F₂ hadj η x₀ ↦ ⟨dpp2GenTranscript_isApproxIndistinguishable hf hadj L ρ τ α β η x₀
      hw he hr hα_pos hαM (hbud i₀), fun E hE hpos ↦ dpp2GenTranscript_posterior_prob_le hf hadj
      L ρ τ α β η x₀ hw he hr hα_pos hαM (hbud i₀) hE hpos⟩⟩

/-- **Joint non-vacuity witness on genuinely nonconvex local objectives with P-Ł global sum**:
for $d > 0$, $K \ge 1$, $\delta > 0$, $\varepsilon > 0$, `pathMatrixL3 d` and
`nonconvexSumPLObjectives d` satisfy nonconvexity of $f_0, f_2$, smoothness, lower boundedness,
P-Ł ($\nu = 1/2$), Theorem 2 linear convergence, and $(\varepsilon, 0)$-DP under
`perturbNodeSin δ e i₀` at every node $i_0$. -/
theorem nonconvexSumPL_joint_convergent_and_dp_witness {d K : ℕ} (hd : 0 < d) (hK : 1 ≤ K)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    let L := pathMatrixL3 d; let M := nonconvexSumPLSmoothness
    let f := nonconvexSumPLObjectives d; let ν : ℝ := 1 / 2
    ¬ ConvexOn ℝ univ (f 0) ∧ ¬ ConvexOn ℝ univ (f 2) ∧
      IsConsensusLaplacian L ∧ IsSmoothLocalObjectives M f ∧ IsLowerBoundedGlobal f ∧
      IsPolyakLojasiewicz ν f ∧
      ∃ c_α c_θ γ ρ τ θ α β gBar : ℝ, ∃ u_w u_e r : Fin 3 → ℝ,
        let lMin := lambdaMinPosL L; let lMax := lambdaMaxL L; let kG := kappaG L α β
        let MBar := maxSmoothness M; let ζ₃ := lyapZeta3 lMax kG θ τ gBar
        let ζ₄ := lyapZeta4 lMin θ τ gBar; let rBar := maxNoiseDecay r
        let ζ₆ := lyapZeta6 lMin lMax kG MBar c_α c_θ γ τ ρ gBar α ν 3 ζ₄ rBar
        let ζ := ζ₆ / ζ₄; let D₁ := noiseWeightD1 lMax MBar τ gBar α
        let D₂ := noiseWeightD2 lMax gBar β
        Dpp2StepsizeAdmissible L M c_α c_θ γ ρ τ θ α β gBar ∧
          0 < ζ ∧ ζ < 1 - rBar ^ 2 ∧ 0 < 1 - ζ - rBar ^ 2 ∧
          (∀ i : Fin 3, 0 < u_w i ∧ 0 < u_e i ∧ r i ∈ Set.Ioo (0 : ℝ) 1) ∧
          (∀ η x₀ k, ∫ ω, (‖(projK 3 d).toEuclideanLin (dpp2GenState f L ρ τ α β η
              (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).1‖ ^ 2 + (globalObjective f (consensusAvg
                (dpp2GenState f L ρ τ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).1) -
              optValue f)) ∂(horizonNoiseMeasure (d := d) r u_w u_e k) ≤ (1 - ζ) ^ k * (1 / ζ₃) *
            (ζ₄ * lyapunovHatV f x₀ 0 + 2 * (3 : ℝ) * (d : ℝ) * (D₁ + D₂) *
              (maxNoiseInit u_w u_e) ^ 2 / (1 - ζ - rBar ^ 2))) ∧
          (∀ (i₀ : Fin 3) (e : EuclideanSpace ℝ (Fin d)), ‖e‖ = 1 →
            IsNodeDeltaAdjacent δ i₀ f (perturbNodeSin δ e i₀ f) ∧
            ∀ η x₀, InformationTheory.IsApproxIndistinguishable ε 0
                (dpp2GenTranscriptMeasure f L ρ τ α β η r u_w u_e x₀ K)
                (dpp2GenTranscriptMeasure (perturbNodeSin δ e i₀ f) L ρ τ α β η r u_w u_e x₀ K)
              ∧ ∀ E, MeasurableSet E →
                (jointPriorObs (dpp2GenTranscriptMeasure f L ρ τ α β η r u_w u_e x₀ K)
                  (dpp2GenTranscriptMeasure (perturbNodeSin δ e i₀ f)
                    L ρ τ α β η r u_w u_e x₀ K)).real (Set.univ ×ˢ E) ≠ 0 →
                posteriorProb (dpp2GenTranscriptMeasure f L ρ τ α β η r u_w u_e x₀ K)
                  (dpp2GenTranscriptMeasure (perturbNodeSin δ e i₀ f) L ρ τ α β η r u_w u_e x₀ K)
                  true E ≤ Real.exp ε * posteriorProb
                    (dpp2GenTranscriptMeasure f L ρ τ α β η r u_w u_e x₀ K)
                    (dpp2GenTranscriptMeasure (perturbNodeSin δ e i₀ f)
                      L ρ τ α β η r u_w u_e x₀ K) false E) := by
  have hL := isConsensusLaplacian_pathMatrixL3 d; have hPL := isPolyakLojasiewicz_nonconvexSumPL d
  have hf := isSmoothLocalObjectives_nonconvexSumPL d
  have hf_lb := isLowerBoundedGlobal_nonconvexSumPL d
  obtain ⟨c_α, c_θ, γ, ρ, τ, θ, α, β, gBar, u_w, u_e, r, hadm, _, _, _, _, _, _, hz_pos, hz_lt,
    hden_pos, hnoise, hconv, hdp⟩ :=
    exists_dpp2_pl_convergent_and_dp_params (by omega : 2 ≤ 3) hd hK hL hf hf_lb hPL hδ hε
  exact ⟨not_convexOn_nonconvexSumPLObjectives_zero hd,
    not_convexOn_nonconvexSumPLObjectives_two hd, hL, hf, hf_lb, hPL, c_α, c_θ, γ, ρ, τ, θ, α,
    β, gBar, u_w, u_e, r, hadm, hz_pos, hz_lt, hden_pos, hnoise, hconv, fun i₀ e he ↦
      let ha := isNodeDeltaAdjacent_perturbNodeSin i₀ hf hδ he; ⟨ha, hdp i₀ _ ha⟩⟩

end JointFeasibility

end Papers.arxiv_2511_02283

end
