module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingcheng Lu, Li Wang, Jeff Calder,
   "Controlling instability in the Vlasov-Poisson system through moment-based optimization",
   arXiv:2508.18412, https://arxiv.org/abs/2508.18412v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18412.AdjointVariation
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Continuous Adjoint Gradient Formula and Joint Non-Vacuity Witness

This module formalizes the continuous adjoint gradient formula (`eq:cont adjoint gradient`,
`main_v1.tex:744-747`) on top of `AdjointVariation`, together with a concrete non-vacuous joint
witness satisfying all hypotheses of `momentObjective_adjoint_grad` with nonzero gradient `-1`.

## Main declarations

- `Papers.arxiv_2508_18412.momentObjective_adjoint_grad`: exact derivative of the truncated
  moment tracking objective along solutions of the moment system and continuous adjoint PDE
  (`eq:cont adjoint gradient`, `main_v1.tex:745-747`).
- `Papers.arxiv_2508_18412.exists_joint_momentObjective_adjoint_grad_witness`: concrete `N = 1`
  joint non-vacuity witness satisfying all regularity, PDE, adjoint, and boundary hypotheses with
  gradient `-1 ≠ 0`.
-/

public section

namespace Papers.arxiv_2508_18412

open MeasureTheory Matrix Finset

/-- Continuous adjoint gradient formula (`eq:cont adjoint gradient`, `main_v1.tex:745-747`):
when `(m p, E p, φ p, H p)` solves the truncated moment system for `p ∈ Metric.ball p₀ ε` and
`lam` solves the continuous adjoint PDE `isAdjointStateSol`, the tracking objective derivative is
$-\int_0^T \int_a^b \lambda(x,t)^\top (\partial_{\alpha_k} E_N + \psi_k) D_N \mathbf{m}\,dx\,dt$.
-/
theorem momentObjective_adjoint_grad (N : ℕ) {a b T p₀ ε : ℝ}
    (hab : a ≤ b) (hT : 0 ≤ T) (hε : 0 < ε)
    {m : ℝ → ℝ → ℝ → Fin (N + 1) → ℝ} {dm : ℝ → ℝ → Fin (N + 1) → ℝ}
    {mEq : ℝ → Fin (N + 1) → ℝ} {mEqNext : ℝ → ℝ}
    {E φ H : ℝ → ℝ → ℝ → ℝ} {dE ψ : ℝ → ℝ → ℝ} {lam : ℝ → ℝ → Fin (N + 1) → ℝ}
    {ρ_ion : ℝ}
    (hsol : ∀ p ∈ Metric.ball p₀ ε, isTruncatedMomentSol N (m p) mEqNext (E p) (φ p) (H p) ρ_ion)
    (hadj : isAdjointStateSol N T lam (m p₀) mEq (E p₀) (H p₀))
    (hm_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ m q.1 q.2.1 q.2.2)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hm_dt_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ fun i : Fin (N + 1) ↦ deriv (fun s ↦ m q.1 q.2.1 s i) q.2.2)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hm_dx_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ fun i : Fin (N + 1) ↦ deriv (fun y ↦ m q.1 y q.2.2 i) q.2.1)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hE_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ E q.1 q.2.1 q.2.2)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hH_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hm_pderiv : ∀ q ∈ Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T),
      ∀ i : Fin (N + 1), DifferentiableAt ℝ (fun r ↦ m r q.2.1 q.2.2 i) q.1)
    (hm_dt_pderiv : ∀ q ∈ Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T),
      ∀ i : Fin (N + 1), DifferentiableAt ℝ (fun r ↦ deriv (fun s ↦ m r q.2.1 s i) q.2.2) q.1)
    (hm_dx_pderiv : ∀ q ∈ Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T),
      ∀ i : Fin (N + 1), DifferentiableAt ℝ (fun r ↦ deriv (fun y ↦ m r y q.2.2 i) q.2.1) q.1)
    (hE_pderiv : ∀ q ∈ Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T),
      DifferentiableAt ℝ (fun r ↦ E r q.2.1 q.2.2) q.1)
    (hH_pderiv : ∀ q ∈ Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T),
      DifferentiableAt ℝ (fun r ↦ H r q.2.1 q.2.2) q.1)
    (hm_pderiv_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ fun i : Fin (N + 1) ↦ deriv (fun r ↦ m r q.2.1 q.2.2 i) q.1)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hm_dt_pderiv_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ fun i : Fin (N + 1) ↦
        deriv (fun r ↦ deriv (fun s ↦ m r q.2.1 s i) q.2.2) q.1)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hm_dx_pderiv_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ fun i : Fin (N + 1) ↦
        deriv (fun r ↦ deriv (fun y ↦ m r y q.2.2 i) q.2.1) q.1)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hE_pderiv_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ deriv (fun r ↦ E r q.2.1 q.2.2) q.1)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hH_pderiv_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ deriv (fun r ↦ H r q.2.1 q.2.2) q.1)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hdm : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, ∀ i : Fin (N + 1),
      deriv (fun r ↦ m r x t i) p₀ = dm x t i)
    (hdm_dt : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, ∀ i : Fin (N + 1),
      deriv (fun r ↦ deriv (fun s ↦ m r x s i) t) p₀ = deriv (fun s ↦ dm x s i) t)
    (hdm_dx : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, ∀ i : Fin (N + 1),
      deriv (fun r ↦ deriv (fun y ↦ m r y t i) x) p₀ = deriv (fun y ↦ dm y t i) x)
    (hdE : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, deriv (fun r ↦ E r x t) p₀ = dE x t)
    (hψ : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, deriv (fun r ↦ H r x t) p₀ = ψ x t)
    (hmEq_cont : ContinuousOn mEq (Set.Icc a b))
    (hmEqNext_cont : ContinuousOn (deriv mEqNext) (Set.Icc a b))
    (hlam_cont : ContinuousOn (fun q : ℝ × ℝ ↦ lam q.1 q.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hdm_t_diff : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, ∀ i : Fin (N + 1),
      DifferentiableAt ℝ (fun s ↦ dm x s i) t)
    (hlam_dt_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ fun i : Fin (N + 1) ↦ deriv (fun s ↦ lam q.1 s i) q.2)
      (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hdm_x_diff : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, ∀ i : Fin (N + 1),
      DifferentiableAt ℝ (fun y ↦ dm y t i) x)
    (hlam_dx_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ fun i : Fin (N + 1) ↦ deriv (fun y ↦ lam y q.2 i) q.1)
      (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hdm_init : ∀ x ∈ Set.Icc a b, dm x 0 = 0)
    (hlam_per : ∀ t ∈ Set.Icc 0 T, lam b t = lam a t)
    (hdm_per : ∀ t ∈ Set.Icc 0 T, dm b t = dm a t) :
    HasDerivAt (fun p ↦ momentControlObjective N (Set.Icc a b) (fun x ↦ m p x T) mEq)
      (-∫ t in (0 : ℝ)..T, ∫ x in a..b,
        dotProduct (lam x t) ((dE x t + ψ x t) • (sourceMatrix N *ᵥ m p₀ x t)))
      p₀ := by
  rw [isAdjointStateSol_def] at hadj
  obtain ⟨hlam_t_diff, hlam_x_diff, hadj_pde, hadj_term⟩ := hadj
  have hibp := augmentedLagrangian_deriv_ibp N hab hT hε hm_cont hm_dt_cont hm_dx_cont hE_cont
    hH_cont hm_pderiv hm_dt_pderiv hm_dx_pderiv hE_pderiv hH_pderiv hm_pderiv_cont hm_dt_pderiv_cont
    hm_dx_pderiv_cont hE_pderiv_cont hH_pderiv_cont hdm hdm_dt hdm_dx hdE hψ hmEq_cont hmEqNext_cont
    hlam_cont hdm_t_diff (fun x _ t _ i ↦ hlam_t_diff x t i) hlam_dt_cont hdm_x_diff
    (fun x _ t _ i ↦ hlam_x_diff x t i) hlam_dx_cont hdm_init hlam_per hdm_per
  have hterm0 : ∀ x : ℝ, m p₀ x T - mEq x + lam x T = 0 := fun x ↦ by
    rw [hadj_term x]; abel
  have hpde0 : ∀ x t : ℝ,
      (fun i : Fin (N + 1) ↦ deriv (fun s ↦ lam x s i) t) +
        (convectionMatrix N)ᵀ *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun y ↦ lam y t i) x) +
        (E p₀ x t + H p₀ x t) • ((sourceMatrix N)ᵀ *ᵥ lam x t) = 0 := fun x t ↦ by
    rw [hadj_pde x t, neg_smul, neg_add_cancel]
  simp only [hterm0, zero_dotProduct, intervalIntegral.integral_zero, hpde0,
    sub_zero, zero_sub] at hibp
  have hev : (fun p ↦ momentControlObjective N (Set.Icc a b) (fun x ↦ m p x T) mEq) =ᶠ[nhds p₀]
      fun p ↦ momentAugmentedLagrangian N a b T (m p) mEq mEqNext (E p) (H p) lam := by
    filter_upwards [Metric.ball_mem_nhds p₀ hε] with p hp
    exact (augmentedLagrangian_eq_objective (hsol p hp) lam).symm
  exact hibp.congr_of_eventuallyEq hev

/-- Joint non-vacuity witness for `momentObjective_adjoint_grad`: taking `N = 1`, `[a, b] = [0, 1]`,
`T = 1`, `p₀ = 0`, `ε = 1`, `ρ_ion = (2π)^{1/4}`, `m(p, x, t) = ![1, p * t]`, `E = φ = 0`,
`H(p, x, t) = p`, `λ(x, t) = ![-1, 1]`, all hypotheses of `momentObjective_adjoint_grad` hold
jointly and the resulting tracking-objective derivative is `-1 ≠ 0`. -/
theorem exists_joint_momentObjective_adjoint_grad_witness :
    ∃ (N : ℕ) (a b T p₀ ε ρ_ion : ℝ)
      (m : ℝ → ℝ → ℝ → Fin (N + 1) → ℝ)
      (mEq : ℝ → Fin (N + 1) → ℝ) (mEqNext : ℝ → ℝ)
      (E φ H : ℝ → ℝ → ℝ → ℝ) (dE ψ : ℝ → ℝ → ℝ) (lam : ℝ → ℝ → Fin (N + 1) → ℝ),
      a < b ∧ 0 < T ∧ 0 < ε ∧
      (∀ p ∈ Metric.ball p₀ ε, isTruncatedMomentSol N (m p) mEqNext (E p) (φ p) (H p) ρ_ion) ∧
      isAdjointStateSol N T lam (m p₀) mEq (E p₀) (H p₀) ∧
      ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ m q.1 q.2.1 q.2.2)
        (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ lam q.1 q.2) (Set.Icc a b ×ˢ Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, lam b t = lam a t) ∧
      (∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, deriv (fun r ↦ H r x t) p₀ = ψ x t) ∧
      ψ a 0 ≠ 0 ∧
      HasDerivAt (fun p ↦ momentControlObjective N (Set.Icc a b) (fun x ↦ m p x T) mEq)
        (-∫ t in (0 : ℝ)..T, ∫ x in a..b,
          dotProduct (lam x t) ((dE x t + ψ x t) • (sourceMatrix N *ᵥ m p₀ x t)))
        p₀ ∧
      (-∫ t in (0 : ℝ)..T, ∫ x in a..b,
        dotProduct (lam x t) ((dE x t + ψ x t) • (sourceMatrix N *ᵥ m p₀ x t))) = -1 ∧
      (-1 : ℝ) ≠ 0 := by
  let a : ℝ := 0
  let b : ℝ := 1
  let T : ℝ := 1
  let p₀ : ℝ := 0
  let ε : ℝ := 1
  let ρ_ion : ℝ := (2 * Real.pi) ^ ((1 : ℝ) / 4)
  let m : ℝ → ℝ → ℝ → Fin 2 → ℝ := fun p _ t i ↦ if i = 0 then 1 else p * t
  let dm : ℝ → ℝ → Fin 2 → ℝ := fun _ t i ↦ if i = 0 then 0 else t
  let mEq : ℝ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 0 else 1
  let mEqNext : ℝ → ℝ := fun _ ↦ 0
  let E : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  let φ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  let H : ℝ → ℝ → ℝ → ℝ := fun p _ _ ↦ p
  let dE : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let ψ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let lam : ℝ → ℝ → Fin 2 → ℝ := fun _ _ i ↦ if i = 0 then -1 else 1
  have hsol : ∀ p ∈ Metric.ball p₀ ε,
      isTruncatedMomentSol 1 (m p) mEqNext (E p) (φ p) (H p) ρ_ion := fun p _ ↦ by
    rw [isTruncatedMomentSol_def]
    refine ⟨fun _ _ i ↦ ?_, fun _ _ _ ↦ differentiableAt_const _, differentiable_const _,
      fun _ _ ↦ differentiableAt_const _, fun _ _ ↦ differentiableAt_const _,
      fun x t ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
    · fin_cases i
      · exact differentiableAt_const _
      · exact (differentiableAt_id.const_mul p)
    · ext i
      fin_cases i
      · simp [convectionMatrix_mulVec_apply, sourceMatrix_mulVec_apply, m, mEqNext]
      · simp [convectionMatrix_mulVec_apply, sourceMatrix_mulVec_apply, m, mEqNext, E, H]
    · simp [E, φ]
    · simp [E, m, ρ_ion]
  have hadj : isAdjointStateSol 1 T lam (m p₀) mEq (E p₀) (H p₀) := by
    rw [isAdjointStateSol_def]
    refine ⟨fun _ _ _ ↦ differentiableAt_const _, fun _ _ _ ↦ differentiableAt_const _,
      fun x t ↦ ?_, fun x ↦ ?_⟩
    · ext i; simp [lam, E, H, p₀, Matrix.mulVec, dotProduct]
    · ext i; fin_cases i <;> simp [lam, m, mEq, p₀, T]
  have hm_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ m q.1 q.2.1 q.2.2)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)) :=
    continuousOn_pi.mpr fun i ↦ by
      fin_cases i
      · exact (continuousOn_const : ContinuousOn (fun _ ↦ (1 : ℝ)) _).congr
          fun _ _ ↦ by simp [m]
      · exact (continuous_fst.mul (continuous_snd.comp continuous_snd)).continuousOn.congr
          fun _ _ ↦ by simp [m]
  have hlam_cont : ContinuousOn (fun q : ℝ × ℝ ↦ lam q.1 q.2) (Set.Icc a b ×ˢ Set.Icc 0 T) :=
    continuousOn_const
  have hlam_per : ∀ t ∈ Set.Icc 0 T, lam b t = lam a t := fun _ _ ↦ rfl
  have hψ : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, deriv (fun r ↦ H r x t) p₀ = ψ x t :=
    fun _ _ _ _ ↦ by simp [H, ψ]
  have hgrad := momentObjective_adjoint_grad 1 (a := a) (b := b) (T := T) (p₀ := p₀) (ε := ε)
    (dm := dm) (dE := dE) (ψ := ψ) (by norm_num) (by norm_num) (by norm_num) hsol hadj
    hm_cont
    (continuousOn_pi.mpr fun i ↦ by
      fin_cases i
      · exact (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _).congr
          fun _ _ ↦ by simp [m]
      · exact continuous_fst.continuousOn.congr fun _ _ ↦ by simp [m])
    (continuousOn_pi.mpr fun i ↦
      (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _).congr
        fun _ _ ↦ by fin_cases i <;> simp [m])
    continuousOn_const continuousOn_fst
    (fun _ _ i ↦ by fin_cases i <;> simp [m])
    (fun _ _ i ↦ by fin_cases i <;> simp [m])
    (fun _ _ _ ↦ by simp [m])
    (fun _ _ ↦ differentiableAt_const _)
    (fun _ _ ↦ differentiableAt_id)
    (continuousOn_pi.mpr fun i ↦ by
      fin_cases i
      · exact (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _).congr
          fun _ _ ↦ by simp [m]
      · exact (continuous_snd.comp continuous_snd).continuousOn.congr fun _ _ ↦ by simp [m])
    (continuousOn_pi.mpr fun i ↦ by
      fin_cases i
      · exact (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _).congr
          fun _ _ ↦ by simp [m]
      · exact (continuousOn_const : ContinuousOn (fun _ ↦ (1 : ℝ)) _).congr
          fun _ _ ↦ by simp [m])
    (continuousOn_pi.mpr fun i ↦
      (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _).congr
        fun _ _ ↦ by fin_cases i <;> simp [m])
    ((continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _).congr fun _ _ ↦ by simp [E])
    ((continuousOn_const : ContinuousOn (fun _ ↦ (1 : ℝ)) _).congr fun _ _ ↦ by simp [H])
    (fun _ _ _ _ i ↦ by fin_cases i <;> simp [m, dm])
    (fun _ _ _ _ i ↦ by fin_cases i <;> simp [m, dm])
    (fun _ _ _ _ _ ↦ by simp [m, dm])
    (fun _ _ _ _ ↦ by simp [E, dE])
    hψ
    continuousOn_const
    ((continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _).congr fun _ _ ↦ by simp [mEqNext])
    hlam_cont
    (fun _ _ _ _ i ↦ by fin_cases i <;> simp [dm])
    ((continuousOn_const : ContinuousOn (fun _ ↦ fun _ : Fin 2 ↦ (0 : ℝ)) _).congr
      fun _ _ ↦ by ext i; simp [lam])
    (fun _ _ _ _ _ ↦ differentiableAt_const _)
    ((continuousOn_const : ContinuousOn (fun _ ↦ fun _ : Fin 2 ↦ (0 : ℝ)) _).congr
      fun _ _ ↦ by ext i; simp [lam])
    (fun _ _ ↦ by ext i; fin_cases i <;> simp [dm])
    hlam_per
    (fun _ _ ↦ rfl)
  have hval : (-∫ t in (0 : ℝ)..T, ∫ x in a..b,
      dotProduct (lam x t) ((dE x t + ψ x t) • (sourceMatrix 1 *ᵥ m p₀ x t))) = -1 := by
    have hdot : ∀ x t : ℝ,
        dotProduct (lam x t) ((dE x t + ψ x t) • (sourceMatrix 1 *ᵥ m p₀ x t)) = 1 := fun x t ↦ by
      simp [dotProduct, Matrix.mulVec, lam, dE, ψ, m, Fin.sum_univ_two]
    simp [hdot, a, b, T]
  exact ⟨1, a, b, T, p₀, ε, ρ_ion, m, mEq, mEqNext, E, φ, H, dE, ψ, lam,
    by norm_num, by norm_num, by norm_num, hsol, hadj, hm_cont, hlam_cont, hlam_per, hψ,
    by simp [ψ], hgrad, hval, by norm_num⟩

end Papers.arxiv_2508_18412
