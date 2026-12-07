module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Kraisler, Mehran Mesbahi, Behcet
   Acikmese, "Intrinsic Successive Convexification: Trajectory Optimization on Smooth
   Manifolds", arXiv:2503.12711, https://arxiv.org/abs/2503.12711. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12711.IntrinsicSCvx
public import Papers.arxiv_2503_12711.QuaternionAttitude

import Mathlib.Analysis.Calculus.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Counterexamples for Source Discrepancies (`arXiv:2503.12711v1`)

This module formalizes four machine-checked counterexamples on genuine carriers satisfying all
standing and local hypotheses of `arXiv:2503.12711v1` (`root.tex`),
accompanied by the sharp repaired statements proved in `IntrinsicSCvx.lean` and
`QuaternionAttitude.lean`:

1. **`erratum_quatInvRetract_formula`** (`root.tex`, Section III, unnumbered display equation at
   line 257):
   The paper writes `R_q⁻¹(p) := q · log(q · p⁻¹)`. On `UnitQuaternion = S³ ⊂ H` at `q = 1` and
   `p = R_1(ω) = exp(ω)` with `ω = (π/4, 0, 0)`, `q · log(q · p⁻¹)` evaluates to `-pureQuat ω`
   rather than `pureQuat ω` (and fails to invert `R_q`). The sharp formula is
   `R_q⁻¹(p) = log(q⁻¹ * p) ∈ q ≅ ℝ³` (`quatInvRetract`, proved in
   `quatInvRetract_quatRetract_of_lt_pi` and `quatRetract_quatInvRetract_of_re_gt_neg_one`).
2. **`erratum_quatRotate_diff_sign`** (`root.tex`, Section III, line 241 vs. Section V-A,
   line 500):
   Line 241 writes `df_q(v) = q · [y_b, q⁻¹ · v] · q⁻¹` for `f(q) = q · y_b · q⁻¹`, which has the
   opposite sign from the true derivative `q · [q⁻¹ · v, y_b] · q⁻¹` (used later in Section V-A,
   line 500, and proved in `fderiv_quatRotate_apply`).
3. **`erratum_lemma_locp_unbounded`** (`root.tex`, Section IV-D, Lemma 4.2 in
   *Geodesic Local Sub-problem*, lines 406–411):
   Geodesic convexity and `C²` smoothness of the stage and terminal costs `φ, h` alone do not
   imply existence of a minimizer for Problem (14) even with strictly positive penalty weights
   `λ_i > 0` and trust-region radius `r > 0`: on `M = U = ℝ` with `φ = 0`, `h(x) = x`,
   `λ_0 = 1 / 2 > 0`, and `r = 1 > 0`, the linearized subproblem is feasible yet unbounded below
   (`L^k → -∞`).
4. **`erratum_attRiemannianHess_nonSymmetric`** (`root.tex`, Section V-A, line 511):
   Line 511 writes `∇²h(q)[v] = q · d log_{q_d⁻¹ · q}(q_d⁻¹ · v)`, omitting the tangential
   Levi-Civita connection term `Proj_{T_q Q}(v · log(q_d⁻¹ · q))`. Without this term, the linear
   operator on `T_q Q` is not symmetric inside the strongly geodesically convex domain `D`
   (at `q_d = 1`, `q = exp((π/4) e_1)`, `w = q · e_2`, `u = q · e_3`, it evaluates to `+π/4` vs.
   `-π/4`), whereas the repaired `attRiemannianHess` is symmetric (`attRiemannianHess_symmetric`)
   and positive definite on `D` (`attRiemannianHess_pos_of_lt_pi_div_two`).
-/

open scoped Bundle InnerProductSpace Manifold Quaternion

namespace Papers.arxiv_2503_12711

public section
noncomputable section

/-- **Erratum 1 counterexample (`root.tex`, Section III, unnumbered display equation at line 257)**:
At `q = 1 ∈ Q` and `p = R_1(ω) = exp(ω)` with `ω = (π/4, 0, 0)`, the paper's expression
`q * pureQuat (log (q * p⁻¹))` yields `-pureQuat ω ≠ pureQuat ω` (whereas `quatInvRetract q p =
log (q⁻¹ * p)` recovers `ω` identically). -/
theorem erratum_quatInvRetract_formula :
    let q : UnitQuaternion := ⟨1, by simp⟩
    let ω : EuclideanSpace ℝ (Fin 3) := (Real.pi / 4) • EuclideanSpace.single 0 1
    let p : UnitQuaternion := quatRetract q ω
    (q : ℍ) * pureQuat (quatLog ((q : ℍ) * (p : ℍ)⁻¹)) = -pureQuat ω ∧
    (q : ℍ) * pureQuat (quatLog ((q : ℍ) * (p : ℍ)⁻¹)) ≠ pureQuat ω ∧
    quatInvRetract q p = ω := by
  intro q ω p
  have hnorm_e0 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  have hnorm_ω : ‖ω‖ = Real.pi / 4 := by
    dsimp only [ω]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm_e0, mul_one]
  have hlt_pi : ‖ω‖ < Real.pi := by
    rw [hnorm_ω]
    linarith [Real.pi_pos]
  have hω_ne : ω ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm_ω]
    positivity
  have hp_val : (p : ℍ) = quatExp ω := by
    dsimp only [p, q]
    rw [quatRetract_coe]
    exact one_mul _
  have hpinv : (p : ℍ)⁻¹ = quatExp (-ω) := by
    rw [unitQuat_inv_eq_star p, hp_val]
    apply QuaternionAlgebra.ext <;> simp
  have hpaper : (q : ℍ) * pureQuat (quatLog ((q : ℍ) * (p : ℍ)⁻¹)) = -pureQuat ω := by
    dsimp only [q]
    simp only [one_mul, hpinv]
    have hneg_lt : ‖-ω‖ < Real.pi := by simpa [norm_neg] using hlt_pi
    rw [quatLog_quatExp_of_lt_pi hneg_lt]
    apply QuaternionAlgebra.ext <;> simp
  refine ⟨hpaper, ?_, quatInvRetract_quatRetract_of_lt_pi q hlt_pi⟩
  rw [hpaper]
  intro heq
  have h2 : (2 : ℝ) • pureQuat ω = 0 := by
    have : pureQuat ω + pureQuat ω = 0 := by
      calc pureQuat ω + pureQuat ω = -pureQuat ω + pureQuat ω := by rw [heq]
        _ = 0 := neg_add_cancel _
    rwa [two_smul]
  have hpure_zero : pureQuat ω = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have : ω = 0 := by
    rw [← quatVec_pureQuat ω, hpure_zero, quatVec_zero]
  exact hω_ne this

/-- **Erratum 2 counterexample (`root.tex`, Section III, line 241 vs. Section V-A, line 500)**:
At `q = 1 ∈ Q`, `y_b = e_3`, and `v = e_1 ∈ T_1 Q`, the true derivative `df_1(v)` of
`f(q) = q * y_b * q⁻¹` equals `-2 e_2`, whereas line 241's `q * [y_b, q⁻¹ * v] * q⁻¹`
evaluates to `+2 e_2 ≠ -2 e_2`. -/
theorem erratum_quatRotate_diff_sign :
    let q : UnitQuaternion := ⟨1, by simp⟩
    let y_b : ℍ := pureQuat (EuclideanSpace.single 2 1)
    let v : ℍ := pureQuat (EuclideanSpace.single 0 1)
    isUnitQuatTangent q v ∧
    fderiv ℝ (quatRotate y_b) (q : ℍ) v = (-2 : ℝ) • pureQuat (EuclideanSpace.single 1 1) ∧
    (q : ℍ) * quatCommutator y_b ((q : ℍ)⁻¹ * v) * (q : ℍ)⁻¹ =
      (2 : ℝ) • pureQuat (EuclideanSpace.single 1 1) ∧
    fderiv ℝ (quatRotate y_b) (q : ℍ) v ≠
      (q : ℍ) * quatCommutator y_b ((q : ℍ)⁻¹ * v) * (q : ℍ)⁻¹ := by
  intro q y_b v
  have htan : isUnitQuatTangent q v := by
    have hv_eq : v = quatTangentLeftMul q (EuclideanSpace.single 0 1) := by
      dsimp only [v, q]
      rw [quatTangentLeftMul_def]
      exact (one_mul _).symm
    rw [hv_eq]
    exact quatTangentLeftMul_isTangent q _
  have htrue : fderiv ℝ (quatRotate y_b) (q : ℍ) v =
      (-2 : ℝ) • pureQuat (EuclideanSpace.single 1 1) := by
    rw [fderiv_quatRotate_apply y_b (unitQuat_ne_zero q) v]
    dsimp only [q, y_b, v]
    rw [quatCommutator_def]
    simp only [inv_one, one_mul, mul_one]
    (apply QuaternionAlgebra.ext <;> simp [EuclideanSpace.single, Fin.isValue]); ring
  have hpaper : (q : ℍ) * quatCommutator y_b ((q : ℍ)⁻¹ * v) * (q : ℍ)⁻¹ =
      (2 : ℝ) • pureQuat (EuclideanSpace.single 1 1) := by
    dsimp only [q, y_b, v]
    rw [quatCommutator_def]
    simp only [inv_one, one_mul, mul_one]
    (apply QuaternionAlgebra.ext <;> simp [EuclideanSpace.single, Fin.isValue]); ring
  refine ⟨htan, htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  intro heq
  have himJ := congrArg QuaternionAlgebra.imJ heq
  simp [EuclideanSpace.single, Fin.isValue] at himJ
  linarith

/-- **Erratum 3 counterexample (`root.tex`, Section IV-D, Lemma 4.2 in
*Geodesic Local Sub-problem*, lines 406–411)**:
On the Euclidean Riemannian manifold `M = U = ℝ` with `N = 1`, `C²` convex costs `φ(x, u) = 0` and
`h(x) = x`, dynamics `f(x, u) = x`, constraint `s(x, u) = 0`, exact penalty
`P(v, s') = ‖v‖ + max 0 s'`, positive penalty weight `λ_0 = 1 / 2 > 0`, and trust-region radius
`r = 1 > 0`, the geodesic local subproblem (Problem (14)) is feasible yet its objective `L^k` is
unbounded below (`∀ M : ℝ, ∃ feasible w, L^k(w) < M`), so no minimizer exists. -/
theorem erratum_lemma_locp_unbounded :
    let x : Fin 2 → ℝ := fun _ ↦ 0
    let u : Fin 1 → ℝ := fun _ ↦ 0
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1
    let s : ℝ × ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    let R : SmoothRetraction 𝓘(ℝ, ℝ) ℝ := euclideanRetraction ℝ
    let Rinv : ∀ i : Fin 1, LocalInverseRetraction R (x i.succ) :=
      fun i ↦ euclideanLocalInverseRetraction ℝ (x i.succ)
    let φ : ℝ × ℝ → ℝ := fun _ ↦ 0
    let h : ℝ → ℝ := fun z ↦ z
    let lam : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let r : ℝ := 1
    let P : ∀ y : ℝ, TangentSpace 𝓘(ℝ, ℝ) y → (Fin 1 → ℝ) → ℝ :=
      fun y v s' ↦ |tangentSpaceCastModel 𝓘(ℝ, ℝ) y v| + max 0 (s' 0)
    (∀ i : Fin 1, 0 < lam i) ∧
    0 < r ∧
    (∀ M : ℝ, ∃ w : LOCPVariable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) x u,
      IsLOCPFeasible f s x u Rinv r w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
      penalizedLinearizedCost φ h lam P x u w.1 w.2.1 w.2.2.1 w.2.2.2 < M) ∧
    ¬ ∃ wStar : LOCPVariable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) x u,
      IsLOCPFeasible f s x u Rinv r wStar.1 wStar.2.1 wStar.2.2.1 wStar.2.2.2 ∧
      ∀ w : LOCPVariable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) x u,
        IsLOCPFeasible f s x u Rinv r w.1 w.2.1 w.2.2.1 w.2.2.2 →
        penalizedLinearizedCost φ h lam P x u wStar.1 wStar.2.1 wStar.2.2.1 wStar.2.2.2 ≤
          penalizedLinearizedCost φ h lam P x u w.1 w.2.1 w.2.2.1 w.2.2.2 := by
  intro x u f s R Rinv φ h lam r P
  have hgrad_const : gradient h = fun _ : ℝ ↦ (1 : ℝ) := by
    ext y
    apply ext_inner_right ℝ
    intro w
    have hgw : inner ℝ w (gradient id y) = starRingEnd ℝ (fderiv ℝ id y w) :=
      inner_gradient_right
    dsimp only [h]
    change inner ℝ (gradient id y) w = inner ℝ (1 : ℝ) w
    rw [real_inner_comm, hgw, fderiv_id, ContinuousLinearMap.id_apply, conj_trivial,
      RCLike.inner_apply, conj_trivial, mul_one]
  have hgrad_h : TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) h 0 = (1 : ℝ) := by
    rw [TauCeti.Manifold.mgradient_eq_gradient, hgrad_const]
  have hhess_h : ∀ t : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ),
      TauCeti.Manifold.hessian 𝓘(ℝ, ℝ) h (0 : ℝ) t t = 0 := by
    intro t
    have hdiff : DifferentiableAt ℝ (gradient h) (0 : ℝ) := by
      rw [hgrad_const]
      exact differentiableAt_const (1 : ℝ)
    rw [TauCeti.Manifold.hessian_eq_iteratedFDeriv_model_space hdiff t t]
    have h2 : iteratedFDeriv ℝ 2 h (0 : ℝ) = 0 := by
      refine ContinuousMultilinearMap.ext fun m ↦ ?_
      rw [iteratedFDeriv_succ_apply_left]
      have hf1 : fderiv ℝ (iteratedFDeriv ℝ 1 h) (0 : ℝ) = 0 := by
        have h1eq : iteratedFDeriv ℝ 1 h =
            fun _ : ℝ ↦ ContinuousMultilinearMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
              (ContinuousLinearMap.id ℝ ℝ) := by
          ext y
          rw [iteratedFDeriv_one_apply]
          dsimp only [h]
          change (fderiv ℝ id y) 1 = 1
          rw [fderiv_id, ContinuousLinearMap.id_apply]
        rw [h1eq]
        exact fderiv_const_apply _
      rw [hf1]
      simp
    rw [h2]
    simp
  have hunb : ∀ M : ℝ, ∃ w : LOCPVariable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) x u,
      IsLOCPFeasible f s x u Rinv r w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
      penalizedLinearizedCost φ h lam P x u w.1 w.2.1 w.2.2.1 w.2.2.2 < M := by
    intro M
    let tVal : ℝ := min (2 * M - 2) 0
    let t : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) :=
      (tangentSpaceCastModel 𝓘(ℝ, ℝ) (0 : ℝ)).symm tVal
    let w : LOCPVariable (nₛ := 1) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) x u :=
      (fun k ↦ if k = 0 then 0 else t, fun _ ↦ 0, fun _ ↦ t, fun _ _ ↦ 0)
    refine ⟨w, ?_, ?_⟩
    · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · intro i
        obtain rfl : i = 0 := Subsingleton.elim i 0
        have hpred0 : stagePredictedState f x u 0 = x (Fin.succ 0) := rfl
        have hinv0 : (Rinv 0).invFun (stagePredictedState f x u 0) = 0 := by
          rw [hpred0]
          exact (Rinv 0).inv_self
        have hst0 : tiltedDynStateOp 𝓘(ℝ, ℝ) f x u 0 (Rinv 0) (w.1 (Fin.castSucc 0)) = 0 := by
          dsimp only [w]
          simp only [Fin.castSucc_zero, ite_true, map_zero]
        have hct0 : tiltedDynControlOp 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x u 0 (Rinv 0) (w.2.1 0) = 0 := by
          dsimp only [w]
          exact map_zero _
        rw [hinv0, hst0, hct0, zero_add, zero_add, zero_add]
        rfl
      · intro i j
        obtain rfl : i = 0 := Subsingleton.elim i 0
        obtain rfl : j = 0 := Subsingleton.elim j 0
        have hcs0 : linConStateOp 𝓘(ℝ, ℝ) s x u 0 (w.1 (Fin.castSucc 0)) = 0 := by
          dsimp only [w]
          simp only [Fin.castSucc_zero, ite_true, map_zero]
        have hcc0 : linConControlOp 𝓘(ℝ, ℝ) s x u 0 (w.2.1 0) = 0 := by
          dsimp only [w]
          exact map_zero _
        rw [hcs0, hcc0, add_zero, map_zero]
        dsimp only [s, w]
        simp only [Pi.zero_apply, add_zero, le_rfl]
      · intro i j
        dsimp only [w]
        exact le_rfl
      · intro i
        simp only [w, u, r, norm_zero, zero_le_one]
    · have h1_ne_0 : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by decide
      have h1t := TauCeti.Manifold.inner_mgradient (I := 𝓘(ℝ, ℝ)) (f := h) (x := (0 : ℝ)) t
      rw [hgrad_h] at h1t
      have hmf_t : (d% h (0 : ℝ)) t = tVal := by
        dsimp only [h, t]
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id (0 : ℝ)
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ) (0 : ℝ)).symm tVal) = tVal
        rw [(hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (x := (0 : ℝ))).mfderiv]
        rfl
      rw [hmf_t] at h1t
      have hcast_t : tangentSpaceCastModel 𝓘(ℝ, ℝ) (0 : ℝ) t = tVal :=
        (tangentSpaceCastModel 𝓘(ℝ, ℝ) (0 : ℝ)).apply_symm_apply tVal
      have ht_nonpos : tVal ≤ 0 := min_le_right _ 0
      have ht_bound : tVal ≤ 2 * M - 2 := min_le_left _ 0
      rw [penalizedLinearizedCost_def, secondOrderTrajectoryCost_def]
      dsimp only [w, φ, x, u, lam, P]
      simp only [Fin.sum_univ_one, Fin.last, hgrad_h, hhess_h,
        TauCeti.Manifold.mgradient_const, TauCeti.Manifold.hessian_const, Pi.zero_apply,
        h1_ne_0, ite_false, inner_zero_left, zero_add, add_zero,
        max_self, h1t, hcast_t, abs_of_nonpos ht_nonpos]
      linarith
  refine ⟨fun _ ↦ by norm_num [lam], by norm_num [r], hunb, ?_⟩
  rintro ⟨wStar, _, hmin⟩
  obtain ⟨w, hw_feas, hw_lt⟩ :=
    hunb (penalizedLinearizedCost φ h lam P x u wStar.1 wStar.2.1 wStar.2.2.1 wStar.2.2.2)
  linarith [hmin w hw_feas]

/-- **Erratum 4 counterexample (`root.tex`, Section V-A, line 511)**:
At `q_d = 1`, `q = exp((π/4) e₁) ∈ D` (inside the strongly geodesically convex ball `d_g < π/2`),
`w = q * e₂ ∈ T_q Q`, and `u = q * e₃ ∈ T_q Q`, the paper's unprojected formula
`H_paper(v) = q * d log_{q_d⁻¹ * q}(q_d⁻¹ * v)` yields `⟪H_paper(w), u⟫ = π/4` whereas
`⟪w, H_paper(u)⟫ = -π/4`, failing symmetry (`⟪H_paper(w), u⟫ ≠ ⟪w, H_paper(u)⟫`), while the
repaired `attRiemannianHess` is symmetric. -/
theorem erratum_attRiemannianHess_nonSymmetric :
    let q_d : UnitQuaternion := ⟨1, by simp⟩
    let q : UnitQuaternion := unitQuatExp ((Real.pi / 4) • EuclideanSpace.single 0 1)
    let w : ℍ := (q : ℍ) * pureQuat (EuclideanSpace.single 1 1)
    let u : ℍ := (q : ℍ) * pureQuat (EuclideanSpace.single 2 1)
    let H_paper : ℍ → ℍ := fun v ↦
      (q : ℍ) * pureQuat (fderiv ℝ quatLog ((q_d : ℍ)⁻¹ * (q : ℍ)) ((q_d : ℍ)⁻¹ * v))
    isUnitQuatTangent q w ∧
    isUnitQuatTangent q u ∧
    attGeodesicDistSq q q_d < (Real.pi / 2) ^ 2 ∧
    ⟪H_paper w, u⟫_ℝ = Real.pi / 4 ∧
    ⟪w, H_paper u⟫_ℝ = -(Real.pi / 4) ∧
    ⟪H_paper w, u⟫_ℝ ≠ ⟪w, H_paper u⟫_ℝ ∧
    ⟪attRiemannianHess q_d q w, u⟫_ℝ = ⟪w, attRiemannianHess q_d q u⟫_ℝ := by
  intro q_d q w u H_paper
  have hnorm_e0 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  have hnorm_ω : ‖(Real.pi / 4) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = Real.pi / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm_e0, mul_one]
  have hdist : attGeodesicDistSq q q_d < (Real.pi / 2) ^ 2 := by
    rw [attGeodesicDistSq_symm, attGeodesicDistSq_def]
    dsimp only [q_d, q]
    rw [unitQuatExp_coe]
    simp only [inv_one, one_mul]
    rw [quatLog_quatExp_of_lt_pi (by linarith [Real.pi_pos]), hnorm_ω]
    nlinarith [Real.pi_pos]
  set r : ℍ := (q_d : ℍ)⁻¹ * (q : ℍ)
  have hr_eq : r = quatExp ((Real.pi / 4) • EuclideanSpace.single 0 1) := by
    dsimp only [r, q_d, q]
    rw [unitQuatExp_coe]
    simp
  have hr_norm : ‖r‖ = 1 := by rw [hr_eq, norm_quatExp]
  have hr_re : r.re = Real.sqrt 2 / 2 := by
    rw [hr_eq, quatExp_re, hnorm_ω, Real.cos_pi_div_four]
  have hr_vec : quatVec r = (Real.sqrt 2 / 2) • EuclideanSpace.single (0 : Fin 3) 1 := by
    rw [hr_eq, quatExp_quatVec, hnorm_ω, Real.sinc_of_ne_zero (by positivity),
      Real.sin_pi_div_four, smul_smul]
    congr 1
    field_simp [Real.pi_pos.ne']
  have hre1 : -1 < r.re := by
    have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    rw [hr_re]
    linarith
  have hre2 : r.re < 1 := by
    rw [hr_re]
    have hs2 : Real.sqrt 2 < 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hvec_norm : ‖quatVec r‖ = Real.sqrt 2 / 2 := by
    rw [hr_vec, norm_smul, Real.norm_of_nonneg (by positivity), hnorm_e0, mul_one]
  have hsqrt_1 : Real.sqrt (1 - r.re ^ 2) = Real.sqrt 2 / 2 := by
    have hsq : 1 - r.re ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
      rw [hr_re]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsq, Real.sqrt_sq (by positivity)]
  have harc : Real.arccos r.re = Real.pi / 4 := by
    rw [hr_re, ← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have h_e0_e1 : ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ)⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single]
  have h_e0_e2 : ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single]
  have h_e1_e2 : ⟪EuclideanSpace.single (1 : Fin 3) (1 : ℝ),
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single]
  have h_e1_e1 : ⟪EuclideanSpace.single (1 : Fin 3) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ)⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single]
  have h_e2_e2 : ⟪EuclideanSpace.single (2 : Fin 3) (1 : ℝ),
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single]
  have hr_decomp : r = (Real.sqrt 2 / 2) • (1 : ℍ) +
      (Real.sqrt 2 / 2) • pureQuat (EuclideanSpace.single 0 1) := by
    apply QuaternionAlgebra.ext <;>
      simp [hr_eq, hnorm_ω, Real.cos_pi_div_four,
        Real.sinc_of_ne_zero (by positivity : Real.pi / 4 ≠ 0), Real.sin_pi_div_four,
        EuclideanSpace.single, Fin.isValue]
  have hr_w : (q_d : ℍ)⁻¹ * w = (Real.sqrt 2 / 2) • pureQuat (EuclideanSpace.single 1 1) +
      (Real.sqrt 2 / 2) • pureQuat (EuclideanSpace.single 2 1) := by
    have : (q_d : ℍ)⁻¹ * w = r * pureQuat (EuclideanSpace.single 1 1) := by
      dsimp only [r, w]; rw [mul_assoc]
    rw [this, hr_decomp]
    apply QuaternionAlgebra.ext <;> simp [EuclideanSpace.single, Fin.isValue]
  have hr_u : (q_d : ℍ)⁻¹ * u = (Real.sqrt 2 / 2) • pureQuat (EuclideanSpace.single 2 1) -
      (Real.sqrt 2 / 2) • pureQuat (EuclideanSpace.single 1 1) := by
    have : (q_d : ℍ)⁻¹ * u = r * pureQuat (EuclideanSpace.single 2 1) := by
      dsimp only [r, u]; rw [mul_assoc]
    rw [this, hr_decomp]
    apply QuaternionAlgebra.ext <;> simp [EuclideanSpace.single, Fin.isValue]
  have hHw : ⟪H_paper w, u⟫_ℝ = Real.pi / 4 := by
    dsimp only [H_paper, u]
    rw [inner_unitQuat_mul_left, inner_pureQuat]
    change ⟪fderiv ℝ quatLog r ((q_d : ℍ)⁻¹ * w), EuclideanSpace.single 2 1⟫_ℝ = Real.pi / 4
    rw [fderiv_quatLog_apply hr_norm hre1 hre2 ((q_d : ℍ)⁻¹ * w), hr_w]
    have hre0 : ((Real.sqrt 2 / 2) • pureQuat (EuclideanSpace.single (1 : Fin 3) 1) +
        (Real.sqrt 2 / 2) • pureQuat (EuclideanSpace.single (2 : Fin 3) 1)).re = 0 := by
      simp
    have hvec_rw : quatVec ((Real.sqrt 2 / 2) • pureQuat (EuclideanSpace.single (1 : Fin 3) 1) +
        (Real.sqrt 2 / 2) • pureQuat (EuclideanSpace.single (2 : Fin 3) 1)) =
        (Real.sqrt 2 / 2) • EuclideanSpace.single 1 1 +
          (Real.sqrt 2 / 2) • EuclideanSpace.single 2 1 := by
      simp
    have horth_rv : ⟪quatVec r,
        (Real.sqrt 2 / 2) • EuclideanSpace.single (1 : Fin 3) 1 +
          (Real.sqrt 2 / 2) • EuclideanSpace.single (2 : Fin 3) 1⟫_ℝ = 0 := by
      simp only [hr_vec, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, h_e0_e1, h_e0_e2]
      ring
    rw [hre0, hvec_rw, horth_rv, neg_zero, zero_div, zero_smul, zero_add, zero_div, zero_smul,
      sub_zero, harc, hvec_norm]
    simp only [inner_smul_left, inner_add_left, RCLike.conj_to_real, h_e1_e2,
      real_inner_self_eq_norm_sq]
    have he2_norm : ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = 1 := by
      simp [PiLp.norm_single]
    rw [he2_norm]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs2]
    ring
  have hHu : ⟪w, H_paper u⟫_ℝ = -(Real.pi / 4) := by
    rw [real_inner_comm]
    dsimp only [H_paper, w]
    rw [inner_unitQuat_mul_left, inner_pureQuat]
    change ⟪fderiv ℝ quatLog r ((q_d : ℍ)⁻¹ * u), EuclideanSpace.single 1 1⟫_ℝ = -(Real.pi / 4)
    rw [fderiv_quatLog_apply hr_norm hre1 hre2 ((q_d : ℍ)⁻¹ * u), hr_u]
    have hre0 : ((Real.sqrt 2 / 2) • pureQuat (EuclideanSpace.single (2 : Fin 3) 1) -
        (Real.sqrt 2 / 2) • pureQuat (EuclideanSpace.single (1 : Fin 3) 1)).re = 0 := by
      simp
    have hvec_ru : quatVec ((Real.sqrt 2 / 2) • pureQuat (EuclideanSpace.single (2 : Fin 3) 1) -
        (Real.sqrt 2 / 2) • pureQuat (EuclideanSpace.single (1 : Fin 3) 1)) =
        (Real.sqrt 2 / 2) • EuclideanSpace.single 2 1 -
          (Real.sqrt 2 / 2) • EuclideanSpace.single 1 1 := by
      simp
    have horth_ru : ⟪quatVec r,
        (Real.sqrt 2 / 2) • EuclideanSpace.single (2 : Fin 3) 1 -
          (Real.sqrt 2 / 2) • EuclideanSpace.single (1 : Fin 3) 1⟫_ℝ = 0 := by
      simp only [hr_vec, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, h_e0_e2, h_e0_e1]
      ring
    rw [hre0, hvec_ru, horth_ru, neg_zero, zero_div, zero_smul, zero_add, zero_div, zero_smul,
      sub_zero, harc, hvec_norm]
    have h_e2_e1 : ⟪EuclideanSpace.single (2 : Fin 3) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact h_e1_e2
    simp only [inner_smul_left, inner_sub_left, RCLike.conj_to_real, h_e2_e1, h_e1_e1]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs2]
    ring
  have hne_sym : ⟪H_paper w, u⟫_ℝ ≠ ⟪w, H_paper u⟫_ℝ := by
    rw [hHw, hHu]
    linarith [Real.pi_pos]
  exact ⟨quatTangentLeftMul_isTangent q _, quatTangentLeftMul_isTangent q _, hdist, hHw, hHu,
    hne_sym, attRiemannianHess_symmetric q_d q hre1
      (quatTangentLeftMul_isTangent q _) (quatTangentLeftMul_isTangent q _)⟩

end
end

end Papers.arxiv_2503_12711
