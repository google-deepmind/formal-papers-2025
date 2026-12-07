module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant A. Joshi, Saviz Mowlavi, Mouhacine
   Benosman, "A Dual Ensemble Kalman Filter Approach to Robust Control of Nonlinear Systems: An
   Application to Partial Differential Equations", arXiv:2508.21684,
   https://arxiv.org/abs/2508.21684v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21684.Helpers
public import Papers.arxiv_2508_21684.PDEAndEnKF

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Non-Degenerate Joint Satisfiability and Closed-Loop Trajectory Witnesses

Explicit finite-dimensional non-degenerate witnesses inhabiting the hypothesis bundles and
closed-loop trajectory predicates of `arXiv:2508.21684v1`:

- `linear_robust_joint_witness`: inhabits `IsLQROptimalControlSetup`, `Matrix.IsContinuousARE`,
  `P.PosDef`, `IsLinearRobustAssumptions`, nonvanishing disturbance and initial state, and a
  classical closed-loop trajectory `IsControlAffineTrajectory` under `linearRobustControl`.
- `linear_sliding_joint_witness`: inhabits `P.PosDef`, undisturbed closed-loop nonpositivity,
  `IsLinearRobustAssumptions`, a uniform disturbance-rejection margin `δ > 0`, nonvanishing
  disturbance and initial state, and a finite-time sliding-mode trajectory
  `IsSlidingControlAffineTrajectory` under `linearRobustControl`.
- `linear_regularized_joint_witness`: inhabits `0 < r`, `IsLQROptimalControlSetup`,
  `Matrix.IsContinuousARE`, `P.PosDef`, `IsLinearRobustAssumptions`, nonvanishing disturbance and
  initial state, and a classical closed-loop trajectory under `linearRegularizedRobustTerm`.
- `nonlinear_robust_joint_witness`: inhabits `IsNonlinearRobustAssumptions`, continuity of the
  undisturbed Lyapunov derivative, radial unboundedness of `V`, nonvanishing disturbance and
  initial state, and a classical closed-loop trajectory under `nonlinearRobustControl`.
- `nonlinear_hjb_joint_witness`: inhabits `s < T`, `R.PosDef`, `IsHJBValueFunction`, an explicit
  nonzero controlled trajectory `(x, u)` on `[s, T]`, and interval integrability of the running
  cost and control residual.
- `dmdc_projection_witness`: inhabits `IsDMDcProjection` for a dimensionality-reducing
  `2 × 3` projection matrix `Φ` together with a state `z ∈ ℝ³` having both nonzero reduced
  projection `dmdcEncode Φ z` and nonzero orthogonal residual `z - dmdcDecode Φ (dmdcEncode Φ z)`.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2508_21684

section PrivateHelpers

private lemma euclidNorm_fin2_fst {a : ℝ} (ha : 0 ≤ a) :
    euclidNorm (![a, 0] : Fin 2 → ℝ) = a := by
  rw [euclidNorm_def, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.sqrt_sq ha]

private lemma sqrt_two_gt_one : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_two_lt_three_halves : Real.sqrt 2 < (3 / 2 : ℝ) := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma care_fin2_witness_setup :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let G : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := (Real.sqrt 2 - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    IsLQROptimalControlSetup A B C R G ∧
      Matrix.IsContinuousARE A B R (Cᵀ * C) P ∧
      P.PosDef := by
  intro A B C R G P
  have halpha_pos : 0 < Real.sqrt 2 - 1 := sub_pos.mpr sqrt_two_gt_one
  have halpha_quad : (Real.sqrt 2 - 1) ^ 2 + 2 * (Real.sqrt 2 - 1) - 1 = 0 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  refine ⟨?_, ?_, Matrix.PosDef.one.smul halpha_pos⟩
  · refine ⟨?_, ?_, Matrix.PosDef.one, Matrix.PosDef.one⟩
    · rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Fintype.card_fin, eq_top_iff]
      intro x _
      have hmem := Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (A := A) (B := B)
        (k := 0) (N := 2) (by omega) x
      simpa [B] using hmem
    · rw [Matrix.isObservable_iff_unobservableSubmoduleUpTo_card, Fintype.card_fin, eq_bot_iff]
      intro x hx
      rw [Matrix.mem_unobservableSubmoduleUpTo_iff] at hx
      simpa [C] using hx 0 (by omega)
  · refine ⟨?_, ?_⟩
    · simp [P, Matrix.IsSymm, Matrix.transpose_smul]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, B, C, R, P] <;>
        linarith

private lemma quad_gradV_fin2_hasGradientAt :
    let V : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ x)
    ∀ x : Fin 2 → ℝ,
      HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ V w.ofLp)
        (WithLp.toLp 2 x) (WithLp.toLp 2 x) := by
  intro V x
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) p0
      (WithLp.toLp 2 x) := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) p1
      (WithLp.toLp 2 x) := p1.hasFDerivAt
  have hg0 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) (x 0) (x 0) := by
    have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x 0) (x 0) := by
      simpa using (hasDerivAt_pow 2 (x 0))
    refine (hs2.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    ring
  have hg1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) (x 1) (x 1) := by
    have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x 1) (x 1) := by
      simpa using (hasDerivAt_pow 2 (x 1))
    refine (hs2.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    ring
  have hf0 := hg0.comp_hasFDerivAt (WithLp.toLp 2 x) hp0
  have hf1 := hg1.comp_hasFDerivAt (WithLp.toLp 2 x) hp1
  have hsum : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ V w.ofLp)
      (x 0 • p0 + x 1 • p1) (WithLp.toLp 2 x) := by
    refine (hf0.add hf1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    simp [V, dotProduct, Fin.sum_univ_two, pow_two]
    ring
  refine hsum.congr_fderiv ?_
  ext v
  dsimp only [p0, p1]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two, star_trivial, PiLp.proj_apply]
  ring

end PrivateHelpers

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section JointWitnesses

/-- Non-degenerate `Fin 2` LQR and linear robust control witness (`A = -I₂`, `B = I₂`, `C = I₂`,
`R = I₂`, `G = I₂`, `P̄ = (√2 - 1) I₂`, `d(t, x) = (e⁻²ᵗ, 0)`, `λ(t, x) = 2 e⁻²ᵗ`) together with
an explicit nonzero closed-loop classical trajectory `x(t) = (3 e⁻√²ᵗ + (2 - √2)⁻¹ e⁻²ᵗ, 0)`
satisfying `IsControlAffineTrajectory`. -/
theorem linear_robust_joint_witness :
    ∃ (sys : LTISystem (Fin 2) (Fin 2)) (C R G P : Matrix (Fin 2) (Fin 2) ℝ)
      (lam : ℝ → (Fin 2 → ℝ) → ℝ) (x : ℝ → (Fin 2 → ℝ)),
      IsLQROptimalControlSetup sys.A sys.B C R G ∧
      Matrix.IsContinuousARE sys.A sys.B R (Cᵀ * C) P ∧
      P.PosDef ∧
      IsLinearRobustAssumptions sys lam ∧
      sys.d 0 0 ≠ 0 ∧
      x 0 ≠ 0 ∧
      IsControlAffineTrajectory sys.toControlAffine (linearRobustControl sys.B R P lam) x := by
  let alpha : ℝ := Real.sqrt 2 - 1
  let c : ℝ := (2 - Real.sqrt 2)⁻¹
  let sys : LTISystem (Fin 2) (Fin 2) :=
    { A := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
      B := 1
      d := fun t _ ↦ ![Real.exp (-2 * t), 0] }
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P : Matrix (Fin 2) (Fin 2) ℝ := alpha • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let lam : ℝ → (Fin 2 → ℝ) → ℝ := fun t _ ↦ 2 * Real.exp (-2 * t)
  let x : ℝ → (Fin 2 → ℝ) := fun t ↦
    ![3 * Real.exp (-Real.sqrt 2 * t) + c * Real.exp (-2 * t), 0]
  have halpha_pos : 0 < alpha := sub_pos.mpr sqrt_two_gt_one
  have h2s_pos : 0 < 2 - Real.sqrt 2 := by linarith [sqrt_two_lt_three_halves]
  have hc_pos : 0 < c := inv_pos.mpr h2s_pos
  have hc_id : Real.sqrt 2 * c + 1 = 2 * c := by
    have hmul : (2 - Real.sqrt 2) * c = 1 := mul_inv_cancel₀ h2s_pos.ne'
    linarith
  obtain ⟨hlqr, hcare, hP⟩ := care_fin2_witness_setup
  refine ⟨sys, C, R, G, P, lam, x, hlqr, hcare, hP, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun t _ _ ↦ ?_⟩
    · rw [Matrix.rank_one, Fintype.card_fin]
    · have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
      dsimp only [sys, lam]
      rw [euclidNorm_fin2_fst hexp_pos.le]
      exact ⟨hexp_pos.le, by linarith⟩
  · intro hd0
    have h0 := congrFun hd0 0
    simp [sys] at h0
  · intro hx0
    have h0 := congrFun hx0 0
    simp only [x, mul_zero, Real.exp_zero, mul_one, Matrix.cons_val_zero, Pi.zero_apply] at h0
    linarith
  · rw [isControlAffineTrajectory_iff]
    intro t _
    have he1_pos : 0 < Real.exp (-Real.sqrt 2 * t) := Real.exp_pos _
    have he2_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
    have hxt0_pos : 0 < x t 0 := by
      simp only [x, Matrix.cons_val_zero]
      positivity
    have hdx :
        HasDerivAt x
          ![-3 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * t) - 2 * c * Real.exp (-2 * t), 0] t := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · have hd1 :
            HasDerivAt (fun τ : ℝ ↦ 3 * Real.exp (-Real.sqrt 2 * τ))
              (-3 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * t)) t := by
          have hlin : HasDerivAt (fun τ : ℝ ↦ -Real.sqrt 2 * τ) (-Real.sqrt 2) t := by
            simpa using (hasDerivAt_id t).const_mul (-Real.sqrt 2)
          refine (hlin.exp.const_mul (3 : ℝ)).congr_deriv ?_
          ring
        have hd2 :
            HasDerivAt (fun τ : ℝ ↦ c * Real.exp (-2 * τ))
              (-2 * c * Real.exp (-2 * t)) t := by
          have hlin : HasDerivAt (fun τ : ℝ ↦ -2 * τ) (-2 : ℝ) t := by
            simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
          refine (hlin.exp.const_mul c).congr_deriv ?_
          ring
        refine (hd1.add hd2).congr_deriv ?_
        dsimp
        ring
      · exact hasDerivAt_const t (0 : ℝ)
    refine hdx.congr_deriv ?_
    have hPx_eq : P *ᵥ x t = ![alpha * x t 0, 0] := by
      ext i
      fin_cases i <;> simp [P, x, Matrix.mulVec, dotProduct]
    have hPx_pos : 0 < alpha * x t 0 := mul_pos halpha_pos hxt0_pos
    have hPx_ne : P *ᵥ x t ≠ 0 := by
      intro h0
      have h00 := congrFun h0 0
      simp only [hPx_eq, Matrix.cons_val_zero, Pi.zero_apply] at h00
      linarith
    have hnorm_Px : euclidNorm (P *ᵥ x t) = alpha * x t 0 := by
      rw [hPx_eq, euclidNorm_fin2_fst hPx_pos.le]
    have hud_eq : linearRobustTerm sys.B P lam t (x t) = ![-2 * Real.exp (-2 * t), 0] := by
      rw [linearRobustTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hPx_ne),
        hnorm_Px, hPx_eq]
      ext i
      fin_cases i
      · simp only [sys, lam, Matrix.pinv_one, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
        change -(2 * Real.exp (-2 * t) / (alpha * x t 0)) * (alpha * x t 0) =
          -2 * Real.exp (-2 * t)
        field_simp [halpha_pos.ne', hxt0_pos.ne']
      · simp [sys, Matrix.pinv_one, Matrix.one_mulVec]
    have hgain_eq : Matrix.careGain sys.B R P *ᵥ x t = ![alpha * x t 0, 0] := by
      ext i
      fin_cases i <;> simp [sys, R, P, x, Matrix.mulVec, dotProduct]
    ext i
    fin_cases i
    · simp only [LTISystem.toControlAffine_a, LTISystem.toControlAffine_b,
        LTISystem.toControlAffine_d, linearRobustControl_def, hud_eq, hgain_eq,
        Pi.add_apply, Pi.neg_apply, sys, Matrix.neg_mulVec, Matrix.one_mulVec]
      dsimp
      have hx0_val : x t 0 = 3 * Real.exp (-Real.sqrt 2 * t) + c * Real.exp (-2 * t) := rfl
      have halg :
          -x t 0 + (-(alpha * x t 0) + -2 * Real.exp (-2 * t)) + Real.exp (-2 * t) =
            -3 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * t) -
              (Real.sqrt 2 * c + 1) * Real.exp (-2 * t) := by
        rw [hx0_val]
        dsimp only [alpha]
        ring
      rw [halg, hc_id]
    · simp only [LTISystem.toControlAffine_a, LTISystem.toControlAffine_b,
        LTISystem.toControlAffine_d, linearRobustControl_def, hud_eq, hgain_eq,
        Pi.add_apply, Pi.neg_apply, sys, x, Matrix.neg_mulVec, Matrix.one_mulVec]
      dsimp
      ring

/-- Non-degenerate `Fin 2` linear sliding-mode witness (`A = 0`, `B = I₂`, `R = I₂`, `P = I₂`,
`d(t, x) = (1/2, 0)`, `λ(t, x) = 1`) with uniform disturbance margin `δ = 1/2 > 0` and explicit
finite-time sliding-mode trajectory `x(t) = (max ((3/2) e⁻ᵗ - 1/2) 0, 0)`. -/
theorem linear_sliding_joint_witness :
    ∃ (sys : LTISystem (Fin 2) (Fin 2)) (R P : Matrix (Fin 2) (Fin 2) ℝ)
      (lam : ℝ → (Fin 2 → ℝ) → ℝ) (x : ℝ → (Fin 2 → ℝ)),
      P.PosDef ∧
      (∀ z : Fin 2 → ℝ, (P *ᵥ z) ⬝ᵥ (Matrix.careClosedLoop sys.A sys.B R P *ᵥ z) ≤ 0) ∧
      IsLinearRobustAssumptions sys lam ∧
      (∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, 0 ≤ t → ∀ z : Fin 2 → ℝ, euclidNorm (sys.d t z) + δ ≤ lam t z) ∧
      sys.d 0 0 ≠ 0 ∧
      x 0 ≠ 0 ∧
      IsSlidingControlAffineTrajectory sys.toControlAffine
        (linearRobustControl sys.B R P lam) x := by
  let sys : LTISystem (Fin 2) (Fin 2) :=
    { A := 0
      B := 1
      d := fun _ _ ↦ ![(1 / 2 : ℝ), 0] }
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let lam : ℝ → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 1
  let f : ℝ → ℝ := fun t ↦ (3 / 2 : ℝ) * Real.exp (-t) - (1 / 2 : ℝ)
  let x : ℝ → (Fin 2 → ℝ) := fun t ↦ ![max (f t) 0, 0]
  refine ⟨sys, R, P, lam, x, Matrix.PosDef.one, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    have hcl : Matrix.careClosedLoop sys.A sys.B R P = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.careGain_def, sys, R, P]
    rw [hcl]
    simp only [P, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.neg_apply]
    nlinarith [mul_self_nonneg (z 0), mul_self_nonneg (z 1)]
  · refine ⟨?_, fun _ _ _ ↦ ?_⟩
    · rw [Matrix.rank_one, Fintype.card_fin]
    · dsimp only [sys, lam]
      rw [euclidNorm_fin2_fst (by norm_num)]
      norm_num
  · refine ⟨1 / 2, by norm_num, fun _ _ _ ↦ ?_⟩
    dsimp only [sys, lam]
    rw [euclidNorm_fin2_fst (by norm_num)]
    norm_num
  · intro hd0
    have h0 := congrFun hd0 0
    simp [sys] at h0
  · intro hx0
    have h0 := congrFun hx0 0
    simp only [x, f, neg_zero, Real.exp_zero, mul_one, Matrix.cons_val_zero, Pi.zero_apply] at h0
    norm_num at h0
  · rw [isSlidingControlAffineTrajectory_iff]
    refine ⟨?_, fun t _ hxt ↦ ?_⟩
    · refine Continuous.continuousOn ?_
      refine continuous_pi_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact (by fun_prop : Continuous f).max continuous_const
      · exact continuous_const
    · have hft : 0 < f t := by
        by_contra hle
        push Not at hle
        apply hxt
        ext i
        fin_cases i
        · simp [x, max_eq_right hle]
        · simp [x]
      have hf_cont : Continuous f := by fun_prop
      have hnhds : ∀ᶠ τ in 𝓝 t, 0 < f τ :=
        hf_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hft)
      have hev : x =ᶠ[𝓝 t] fun τ ↦ ![f τ, 0] := by
        refine hnhds.mono fun τ hτ ↦ ?_
        simp [x, max_eq_left hτ.le]
      have hderiv_f : HasDerivAt f (-(3 / 2 : ℝ) * Real.exp (-t)) t := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ (3 / 2 : ℝ) * Real.exp (-τ))
            (-(3 / 2 : ℝ) * Real.exp (-t)) t := by
          refine ((hasDerivAt_neg t).exp.const_mul (3 / 2 : ℝ)).congr_deriv ?_
          ring
        exact h1.sub_const (1 / 2 : ℝ)
      have hderiv_vec : HasDerivAt (fun τ ↦ ![f τ, 0]) ![-(3 / 2 : ℝ) * Real.exp (-t), 0] t := by
        refine hasDerivAt_pi.mpr fun i ↦ ?_
        fin_cases i
        · exact hderiv_f
        · exact hasDerivAt_const t (0 : ℝ)
      refine (hderiv_vec.congr_of_eventuallyEq hev).congr_deriv ?_
      have hxt0 : x t 0 = f t := by simp [x, max_eq_left hft.le]
      have hPx_eq : P *ᵥ x t = ![f t, 0] := by
        ext i
        fin_cases i
        · simp [P, hxt0]
        · simp [P, x]
      have hPx_ne : P *ᵥ x t ≠ 0 := by
        intro h0
        have h00 := congrFun h0 0
        rw [hPx_eq] at h00
        simp only [Matrix.cons_val_zero, Pi.zero_apply] at h00
        linarith
      have hnorm_Px : euclidNorm (P *ᵥ x t) = f t := by
        rw [hPx_eq, euclidNorm_fin2_fst hft.le]
      have hud_eq : linearRobustTerm sys.B P lam t (x t) = ![-1, 0] := by
        rw [linearRobustTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hPx_ne),
          hnorm_Px, hPx_eq]
        ext i
        fin_cases i
        · simp only [sys, lam, Matrix.pinv_one, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
          change -(1 / f t) * f t = -1
          field_simp [hft.ne']
        · simp [sys, Matrix.pinv_one, Matrix.one_mulVec]
      have hgain_eq : Matrix.careGain sys.B R P *ᵥ x t = ![f t, 0] := by
        ext i
        fin_cases i
        · simp [Matrix.careGain_def, sys, R, P, hxt0]
        · simp [Matrix.careGain_def, sys, R, P, x]
      ext i
      fin_cases i
      · simp only [LTISystem.toControlAffine_a, LTISystem.toControlAffine_b,
          LTISystem.toControlAffine_d, linearRobustControl_def, hud_eq, hgain_eq,
          Pi.add_apply, Pi.neg_apply, sys, Matrix.zero_mulVec, Matrix.one_mulVec]
        dsimp
        dsimp only [f]
        ring
      · simp [LTISystem.toControlAffine_a, LTISystem.toControlAffine_b,
          LTISystem.toControlAffine_d, linearRobustControl_def, hud_eq, hgain_eq, sys]

/-- Non-degenerate `Fin 2` regularized linear robust control witness (`A = -I₂`, `B = I₂`,
`C = I₂`, `R = I₂`, `G = I₂`, `P̄ = (√2 - 1) I₂`, `r = 1`, `d(t, x) = ((3√2 - 3) e⁻ᵗ, 0)`,
`λ(t, x) = 2`) with explicit nonzero classical trajectory `x(t) = (e⁻ᵗ, 0)` inside the boundary
layer `‖P x(t)‖ ≤ r`. -/
theorem linear_regularized_joint_witness :
    ∃ (sys : LTISystem (Fin 2) (Fin 2)) (C R G P : Matrix (Fin 2) (Fin 2) ℝ)
      (lam : ℝ → (Fin 2 → ℝ) → ℝ) (r : ℝ) (x : ℝ → (Fin 2 → ℝ)),
      0 < r ∧
      IsLQROptimalControlSetup sys.A sys.B C R G ∧
      Matrix.IsContinuousARE sys.A sys.B R (Cᵀ * C) P ∧
      P.PosDef ∧
      IsLinearRobustAssumptions sys lam ∧
      sys.d 0 0 ≠ 0 ∧
      x 0 ≠ 0 ∧
      IsControlAffineTrajectory sys.toControlAffine
        (fun t z ↦ -(Matrix.careGain sys.B R P *ᵥ z) +
          linearRegularizedRobustTerm sys.B P lam r t z) x := by
  let alpha : ℝ := Real.sqrt 2 - 1
  let sys : LTISystem (Fin 2) (Fin 2) :=
    { A := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
      B := 1
      d := fun t _ ↦ ![(3 * Real.sqrt 2 - 3) * Real.exp (-t), 0] }
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P : Matrix (Fin 2) (Fin 2) ℝ := alpha • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let lam : ℝ → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 2
  let r : ℝ := 1
  let x : ℝ → (Fin 2 → ℝ) := fun t ↦ ![Real.exp (-t), 0]
  have halpha_pos : 0 < alpha := sub_pos.mpr sqrt_two_gt_one
  have halpha_lt : alpha < 1 / 2 := by linarith [sqrt_two_lt_three_halves]
  have hc_pos : 0 < 3 * Real.sqrt 2 - 3 := by linarith [sqrt_two_gt_one]
  have hc_lt : 3 * Real.sqrt 2 - 3 < 2 := by linarith [sqrt_two_lt_three_halves]
  obtain ⟨hlqr, hcare, hP⟩ := care_fin2_witness_setup
  refine ⟨sys, C, R, G, P, lam, r, x, zero_lt_one, hlqr, hcare, hP, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun t ht _ ↦ ?_⟩
    · rw [Matrix.rank_one, Fintype.card_fin]
    · have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hprod_nonneg : 0 ≤ (3 * Real.sqrt 2 - 3) * Real.exp (-t) :=
        mul_nonneg hc_pos.le hexp_pos.le
      dsimp only [sys, lam]
      rw [euclidNorm_fin2_fst hprod_nonneg]
      have hle : (3 * Real.sqrt 2 - 3) * Real.exp (-t) ≤ 3 * Real.sqrt 2 - 3 := by
        nlinarith
      exact ⟨hprod_nonneg, by linarith⟩
  · intro hd0
    have h0 := congrFun hd0 0
    simp only [sys, neg_zero, Real.exp_zero, mul_one, Matrix.cons_val_zero, Pi.zero_apply] at h0
    linarith
  · intro hx0
    have h0 := congrFun hx0 0
    simp [x] at h0
  · rw [isControlAffineTrajectory_iff]
    intro t ht
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hdx : HasDerivAt x ![-Real.exp (-t), 0] t := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · refine (hasDerivAt_neg t).exp.congr_deriv ?_
        dsimp
        ring
      · exact hasDerivAt_const t (0 : ℝ)
    refine hdx.congr_deriv ?_
    have hPx_eq : P *ᵥ x t = ![alpha * Real.exp (-t), 0] := by
      ext i
      fin_cases i <;> simp [P, x, Matrix.mulVec, dotProduct]
    have hPx_nonneg : 0 ≤ alpha * Real.exp (-t) := mul_nonneg halpha_pos.le hexp_pos.le
    have hnorm_Px : euclidNorm (P *ᵥ x t) = alpha * Real.exp (-t) := by
      rw [hPx_eq, euclidNorm_fin2_fst hPx_nonneg]
    have hmax_eq : max (euclidNorm (P *ᵥ x t)) r = 1 := by
      rw [hnorm_Px]
      exact max_eq_right (by dsimp only [r]; nlinarith)
    have hud_eq :
        linearRegularizedRobustTerm sys.B P lam r t (x t) =
          ![-2 * alpha * Real.exp (-t), 0] := by
      rw [linearRegularizedRobustTerm_def, hmax_eq, hPx_eq]
      ext i
      fin_cases i
      · simp only [sys, lam, Matrix.pinv_one, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
        dsimp
        ring
      · simp [sys, Matrix.pinv_one, Matrix.one_mulVec]
    have hgain_eq : Matrix.careGain sys.B R P *ᵥ x t = ![alpha * Real.exp (-t), 0] := by
      ext i
      fin_cases i <;> simp [sys, R, P, x, Matrix.mulVec, dotProduct]
    ext i
    fin_cases i
    · simp only [LTISystem.toControlAffine_a, LTISystem.toControlAffine_b,
        LTISystem.toControlAffine_d, hud_eq, hgain_eq, Pi.add_apply, Pi.neg_apply,
        sys, x, Matrix.neg_mulVec, Matrix.one_mulVec]
      dsimp
      dsimp only [alpha]
      ring
    · simp only [LTISystem.toControlAffine_a, LTISystem.toControlAffine_b,
        LTISystem.toControlAffine_d, hud_eq, hgain_eq, Pi.add_apply, Pi.neg_apply,
        sys, x, Matrix.neg_mulVec, Matrix.one_mulVec]
      dsimp
      ring

/-- Non-degenerate `Fin 2` nonlinear control-affine witness (`a(x) = (-x₀ - x₀³ + x₁,
-x₀ - x₁ - x₁³)`, `b(x) = I₂`, `ū(x) = 0`, `V(x) = (1/2) (x₀² + x₁²)`, `gradV(x) = x`,
`d(t, x) = (e⁻²ᵗ + (1/8) e⁻⁶ᵗ, (1/2) e⁻²ᵗ)`, `λ(t, x) = (3/2) e⁻²ᵗ`), jointly inhabiting
`IsNonlinearRobustAssumptions`, continuity of the undisturbed Lyapunov derivative, radial
unboundedness of `V`, nonvanishing disturbance and initial state, and a classical closed-loop
trajectory `x(t) = ((1/2) e⁻²ᵗ, 0)`. -/
theorem nonlinear_robust_joint_witness :
    ∃ (sys : ControlAffineSystem (Fin 2) (Fin 2)) (ubar : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (V : (Fin 2 → ℝ) → ℝ) (gradV : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (lam : ℝ → (Fin 2 → ℝ) → ℝ) (x : ℝ → (Fin 2 → ℝ)),
      IsNonlinearRobustAssumptions sys ubar V gradV lam ∧
      Continuous (fun z ↦ gradV z ⬝ᵥ (sys.a z + sys.b z *ᵥ ubar z)) ∧
      (∀ M : ℝ, ∃ R_ball : ℝ, ∀ z : Fin 2 → ℝ, V z ≤ M → euclidNorm z ≤ R_ball) ∧
      sys.d 0 0 ≠ 0 ∧
      x 0 ≠ 0 ∧
      IsControlAffineTrajectory sys (nonlinearRobustControl sys.b ubar gradV lam) x := by
  let sys : ControlAffineSystem (Fin 2) (Fin 2) :=
    { a := fun z ↦ ![-z 0 - (z 0) ^ 3 + z 1, -z 0 - z 1 - (z 1) ^ 3]
      b := fun _ ↦ 1
      d := fun t _ ↦ ![Real.exp (-2 * t) + (1 / 8 : ℝ) * Real.exp (-6 * t),
        (1 / 2 : ℝ) * Real.exp (-2 * t)] }
  let ubar : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ 0
  let V : (Fin 2 → ℝ) → ℝ := fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ z)
  let gradV : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦ z
  let lam : ℝ → (Fin 2 → ℝ) → ℝ := fun t _ ↦ (3 / 2 : ℝ) * Real.exp (-2 * t)
  let x : ℝ → (Fin 2 → ℝ) := fun t ↦ ![(1 / 2 : ℝ) * Real.exp (-2 * t), 0]
  refine ⟨sys, ubar, V, gradV, lam, x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨quad_gradV_fin2_hasGradientAt, ?_, ?_, ?_, ?_⟩
    · refine ⟨by simp [V, dotProduct], fun z hz ↦ ?_⟩
      dsimp only [V]
      have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hz
        ext i
        fin_cases i <;> simp [h]
      simp only [dotProduct, Fin.sum_univ_two]
      rcases hne with h0 | h1
      · have : 0 < z 0 * z 0 := mul_self_pos.mpr h0
        have : 0 ≤ z 1 * z 1 := mul_self_nonneg (z 1)
        linarith
      · have : 0 ≤ z 0 * z 0 := mul_self_nonneg (z 0)
        have : 0 < z 1 * z 1 := mul_self_pos.mpr h1
        linarith
    · intro z hz
      have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hz
        ext i
        fin_cases i <;> simp [h]
      dsimp only [gradV, sys, ubar]
      simp only [Matrix.mulVec_zero, add_zero, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have h4_0 : 0 ≤ z 0 * (z 0) ^ 3 := by
        have : z 0 * (z 0) ^ 3 = ((z 0) ^ 2) ^ 2 := by ring
        rw [this]; exact sq_nonneg _
      have h4_1 : 0 ≤ z 1 * (z 1) ^ 3 := by
        have : z 1 * (z 1) ^ 3 = ((z 1) ^ 2) ^ 2 := by ring
        rw [this]; exact sq_nonneg _
      rcases hne with h0 | h1
      · have : 0 < z 0 * z 0 := mul_self_pos.mpr h0
        have : 0 ≤ z 1 * z 1 := mul_self_nonneg (z 1)
        nlinarith
      · have : 0 ≤ z 0 * z 0 := mul_self_nonneg (z 0)
        have : 0 < z 1 * z 1 := mul_self_pos.mpr h1
        nlinarith
    · intro _
      dsimp only [sys]
      rw [Matrix.rank_one, Fintype.card_fin]
    · intro t ht z
      refine ⟨euclidNorm_nonneg _, ?_⟩
      set e2 : ℝ := Real.exp (-2 * t)
      have he2_pos : 0 < e2 := Real.exp_pos _
      have he2_le : e2 ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have he6_eq : Real.exp (-6 * t) = e2 ^ 3 := by
        dsimp only [e2]
        rw [← Real.exp_nat_mul]
        ring_nf
      have hnorm_sq : euclidNorm (sys.d t z) ^ 2 < ((3 / 2 : ℝ) * e2) ^ 2 := by
        rw [euclidNorm_sq]
        simp only [sys, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          ← pow_two]
        change (e2 + (1 / 8 : ℝ) * Real.exp (-6 * t)) ^ 2 + ((1 / 2 : ℝ) * e2) ^ 2 <
          ((3 / 2 : ℝ) * e2) ^ 2
        rw [he6_eq]
        have he2_sq_le : e2 ^ 2 ≤ 1 := by nlinarith
        have hpoly :
            (e2 + (1 / 8 : ℝ) * e2 ^ 3) ^ 2 + ((1 / 2 : ℝ) * e2) ^ 2 =
              e2 ^ 2 * ((1 + (1 / 8 : ℝ) * e2 ^ 2) ^ 2 + 1 / 4) := by ring
        have hfac : (1 + (1 / 8 : ℝ) * e2 ^ 2) ^ 2 + 1 / 4 < 9 / 4 := by
          have h1 : 1 + (1 / 8 : ℝ) * e2 ^ 2 ≤ 9 / 8 := by linarith
          have h0 : 0 ≤ 1 + (1 / 8 : ℝ) * e2 ^ 2 := by positivity
          nlinarith
        have he2_sq_pos : 0 < e2 ^ 2 := sq_pos_of_pos he2_pos
        have hmul :
            e2 ^ 2 * ((1 + (1 / 8 : ℝ) * e2 ^ 2) ^ 2 + 1 / 4) < e2 ^ 2 * (9 / 4) :=
          mul_lt_mul_of_pos_left hfac he2_sq_pos
        linarith
      have hlam_eq : lam t z = (3 / 2 : ℝ) * e2 := rfl
      nlinarith [euclidNorm_nonneg (sys.d t z)]
  · simp only [gradV, sys, ubar, Matrix.mulVec_zero, add_zero, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  · intro M
    refine ⟨Real.sqrt (max (2 * M) 0), fun z hz ↦ ?_⟩
    have hsq : euclidNorm z ^ 2 ≤ max (2 * M) 0 := by
      rw [euclidNorm_sq]
      have hVz : (1 / 2 : ℝ) * (z ⬝ᵥ z) ≤ M := hz
      linarith [le_max_left (2 * M) 0]
    rw [← Real.sqrt_sq (euclidNorm_nonneg z)]
    exact Real.sqrt_le_sqrt hsq
  · intro hd0
    have h1 := congrFun hd0 1
    simp [sys] at h1
  · intro hx0
    have h0 := congrFun hx0 0
    simp [x] at h0
  · rw [isControlAffineTrajectory_iff]
    intro t _
    set e2 : ℝ := Real.exp (-2 * t)
    have he2_pos : 0 < e2 := Real.exp_pos _
    have hxt0_pos : 0 < x t 0 := by
      simp only [x, Matrix.cons_val_zero]
      positivity
    have hdx : HasDerivAt x ![-e2, 0] t := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · have hlin : HasDerivAt (fun τ : ℝ ↦ -2 * τ) (-2 : ℝ) t := by
          simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
        refine (hlin.exp.const_mul (1 / 2 : ℝ)).congr_deriv ?_
        dsimp
        dsimp only [e2]
        ring
      · exact hasDerivAt_const t (0 : ℝ)
    refine hdx.congr_deriv ?_
    have hg_ne : gradV (x t) ≠ 0 := by
      intro h0
      have h00 := congrFun h0 0
      simp only [gradV, Pi.zero_apply] at h00
      linarith
    have hnorm_g : euclidNorm (gradV (x t)) = x t 0 := by
      dsimp only [gradV, x]
      exact euclidNorm_fin2_fst hxt0_pos.le
    have hud_eq : nonlinearRobustTerm sys.b gradV lam t (x t) = ![-(3 / 2 : ℝ) * e2, 0] := by
      rw [nonlinearRobustTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hg_ne), hnorm_g]
      ext i
      fin_cases i
      · simp only [sys, gradV, lam, x, Matrix.pinv_one, Matrix.one_mulVec, Pi.smul_apply,
          smul_eq_mul]
        change -((3 / 2 : ℝ) * e2 / ((1 / 2 : ℝ) * e2)) * ((1 / 2 : ℝ) * e2) = -(3 / 2 : ℝ) * e2
        field_simp [he2_pos.ne']
      · simp [sys, gradV, x, Matrix.pinv_one, Matrix.one_mulVec]
    have he6_eq : Real.exp (-6 * t) = e2 ^ 3 := by
      dsimp only [e2]
      rw [← Real.exp_nat_mul]
      ring_nf
    ext i
    fin_cases i
    · simp only [nonlinearRobustControl_def, hud_eq, Pi.add_apply, sys, ubar, x,
        Matrix.one_mulVec, zero_add]
      dsimp
      rw [he6_eq]
      ring
    · simp only [nonlinearRobustControl_def, hud_eq, Pi.add_apply, sys, ubar, x,
        Matrix.one_mulVec, zero_add]
      dsimp
      ring

/-- Non-degenerate `Fin 2 × Fin 2` joint satisfiability witness for `IsHJBValueFunction` and all
hypotheses of `nonlinear_hjb_verification` (Eq. (5), `main.tex:384-396`):
nonlinear cubic drift `a(z) = (-z₀³, -z₁³)`, `b(z) = I₂`, nonnegative running cost
`c(z) = 2 (z₀⁴ + z₁⁴) + z ⬝ᵥ z`, `R = I₂`, terminal cost `G(z) = (1/2) (z ⬝ᵥ z)` on `[0, 1]`,
stationary HJB value function `φ(t, z) = (1/2) (z ⬝ᵥ z)`, and explicit nonzero controlled
trajectory `x(t) = (e⁻ᵗ, 0)` with `u(t) = (e⁻³ᵗ - e⁻ᵗ, 0)`. -/
theorem nonlinear_hjb_joint_witness :
    ∃ (a : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (b : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (c : (Fin 2 → ℝ) → ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ) (G : (Fin 2 → ℝ) → ℝ)
      (s T : ℝ) (φ : ℝ → (Fin 2 → ℝ) → ℝ) (dφ_dt : ℝ → (Fin 2 → ℝ) → ℝ)
      (gradPhi : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (x : ℝ → (Fin 2 → ℝ)) (u : ℝ → (Fin 2 → ℝ)),
      s < T ∧
      R.PosDef ∧
      (∀ z : Fin 2 → ℝ, 0 ≤ c z ∧ 0 ≤ G z) ∧
      IsHJBValueFunction a b c R G s T φ dφ_dt gradPhi ∧
      x s ≠ 0 ∧
      (∀ t ∈ Set.Icc s T, HasDerivAt x (a (x t) + b (x t) *ᵥ u t) t) ∧
      IntervalIntegrable (fun t ↦ nonlinearRunningCost c R (x t) (u t)) volume s T ∧
      IntervalIntegrable
        (fun t ↦ (u t - nonlinearOptimalControl b R gradPhi t (x t)) ⬝ᵥ
          (R *ᵥ (u t - nonlinearOptimalControl b R gradPhi t (x t)))) volume s T := by
  let a : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦ ![-(z 0 ^ 3), -(z 1 ^ 3)]
  let b : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let c : (Fin 2 → ℝ) → ℝ := fun z ↦ 2 * (z 0 ^ 4 + z 1 ^ 4) + z ⬝ᵥ z
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  let G : (Fin 2 → ℝ) → ℝ := fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ z)
  let φ : ℝ → (Fin 2 → ℝ) → ℝ := fun _ z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ z)
  let dφ_dt : ℝ → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 0
  let gradPhi : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ z ↦ z
  let x : ℝ → (Fin 2 → ℝ) := fun t ↦ ![Real.exp (-t), 0]
  let u : ℝ → (Fin 2 → ℝ) := fun t ↦ ![Real.exp (-t) ^ 3 - Real.exp (-t), 0]
  have h1inv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  refine ⟨a, b, c, R, G, 0, 1, φ, dφ_dt, gradPhi, x, u, zero_lt_one, Matrix.PosDef.one,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    simp only [c, G, dotProduct, Fin.sum_univ_two]
    constructor <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1),
      sq_nonneg (z 0 ^ 2), sq_nonneg (z 1 ^ 2)]
  · refine ⟨?_, ?_, fun _ ↦ rfl⟩
    · intro x' dx' t _ hx'
      have hg := quad_gradV_fin2_hasGradientAt
      dsimp only at hg
      simpa only [φ, dφ_dt, gradPhi, zero_add] using
        hasDerivAt_of_hasGradientAt (V := fun z : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (z ⬝ᵥ z))
          (gradV := fun z ↦ z) hg hx'
    · intro t _ z
      simp only [nonlinearOptimalControl_def, nonlinearRunningCost_apply, a, b, c, R, dφ_dt,
        gradPhi, h1inv, Matrix.transpose_one, Matrix.one_mulVec, dotProduct,
        Fin.sum_univ_two, Pi.add_apply, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  · intro hx0
    have h0 := congrFun hx0 0
    simp [x] at h0
  · intro t _
    have hdx : HasDerivAt x ![-Real.exp (-t), 0] t := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · simpa [x] using (hasDerivAt_neg t).exp
      · exact hasDerivAt_const t (0 : ℝ)
    refine hdx.congr_deriv ?_
    ext i
    fin_cases i <;> simp [a, b, x, u]
    ring
  · have hcont : Continuous (fun t ↦ nonlinearRunningCost c R (x t) (u t)) := by
      have heq : (fun t ↦ nonlinearRunningCost c R (x t) (u t)) =
          fun t ↦ 2 * Real.exp (-t) ^ 4 + Real.exp (-t) ^ 2 +
            (Real.exp (-t) ^ 3 - Real.exp (-t)) ^ 2 := by
        ext t
        simp only [nonlinearRunningCost_apply, c, R, x, u, Matrix.one_mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [heq]
      fun_prop
    exact hcont.intervalIntegrable 0 1
  · have hcont : Continuous
        (fun t ↦ (u t - nonlinearOptimalControl b R gradPhi t (x t)) ⬝ᵥ
          (R *ᵥ (u t - nonlinearOptimalControl b R gradPhi t (x t)))) := by
      have heq :
          (fun t ↦ (u t - nonlinearOptimalControl b R gradPhi t (x t)) ⬝ᵥ
              (R *ᵥ (u t - nonlinearOptimalControl b R gradPhi t (x t)))) =
            fun t ↦ (Real.exp (-t) ^ 3) ^ 2 := by
        ext t
        simp only [nonlinearOptimalControl_def, b, R, gradPhi, x, u, h1inv,
          Matrix.transpose_one, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
          Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [heq]
      fun_prop
    exact hcont.intervalIntegrable 0 1

/-- Non-degenerate dimensionality-reducing witness for `IsDMDcProjection` (Eq. (9),
`main.tex:560-565`): the `2 × 3` projection matrix `Φ = !![1, 0, 0; 0, 1, 0]` has orthonormal rows
`Φ * Φᵀ = 1`, and on `z = ![1, 2, 3]` both the reduced state `dmdcEncode Φ z = ![1, 2]` and the
orthogonal residual `z - dmdcDecode Φ (dmdcEncode Φ z) = ![0, 0, 3]` are nonzero. -/
theorem dmdc_projection_witness :
    ∃ (Phi : Matrix (Fin 2) (Fin 3) ℝ) (z : Fin 3 → ℝ),
      IsDMDcProjection Phi ∧
      dmdcEncode Phi z ≠ 0 ∧
      z - dmdcDecode Phi (dmdcEncode Phi z) ≠ 0 := by
  let Phi : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0]
  let z : Fin 3 → ℝ := ![1, 2, 3]
  refine ⟨Phi, z, ⟨?_⟩, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Phi, Matrix.mul_apply, Fin.sum_univ_three]
  · intro h0
    have h00 := congrFun h0 0
    simp [dmdcEncode_apply, Phi, z, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h00
  · intro h0
    have h02 := congrFun h0 2
    simp [dmdcDecode_apply, dmdcEncode_apply, Phi, z, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at h02

end JointWitnesses

end Papers.arxiv_2508_21684
