module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: De-xuan Xu, Zhun Gou, Nan-jing Huang,
   "Linear-quadratic stochastic nonzero-sum differential games between graphon teams",
   arXiv:2506.11468, https://arxiv.org/abs/2506.11468. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11468.Dynamics
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt

/-!
# Infinitesimal Generator and Covariance-Trace Identities

Defines the second-order Kolmogorov infinitesimal generator for the two-team linear-quadratic
graphon differential game on `JointStateSpace` under standard Lean axioms, and proves quadratic
gradient/Hessian identities, noise-covariance operator-trace bounds, and martingale increment
orthogonality identities for cylindrical Hilbert-Schmidt Wiener integrals.

## Main declarations

* `Papers.«arxiv-2506.11468».stateGrad`, `Papers.«arxiv-2506.11468».stateHessOp`:
  Riesz gradient and Fréchet Hessian operator on `JointStateSpace`.
* `Papers.«arxiv-2506.11468».gameGenerator`, `Papers.«arxiv-2506.11468».gameGenerator_quad`:
  infinitesimal generator `\mathcal{L}_{u¹ u²} V(x)` and its specialization to quadratic forms.
* `Papers.«arxiv-2506.11468».continuous_noiseCov_operatorTrace`,
  `Papers.«arxiv-2506.11468».abs_noiseCov_operatorTrace_le`:
  continuity and norm bounds for traces against `Σ Q Σ^*`.
* `Papers.«arxiv-2506.11468».integral_grad_inner_wiener_inc_eq_zero`,
  `Papers.«arxiv-2506.11468».integral_hess_wiener_inc_eq_trace`:
  first- and second-order Wiener increment expectation identities.

## Source correspondence

Cites `LQSNDGBGFT.tex` (`arXiv:2506.11468v1`):
* Lines 200–203: `stateGrad`, `stateHessOp`, `gameGenerator`.
* Lines 266–271: `stateGrad_quad`, `stateHessOp_quad`, `gameGenerator_quad`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Filter Set
open scoped NNReal ENNReal InnerProductSpace lp Topology

namespace Papers.arxiv_2506_11468

/-! ### Section 1: Infinitesimal generator and quadratic specialization -/

section Generator

/-- Riesz gradient `V_x(x) ∈ JointStateSpace` of a scalar function `V : JointStateSpace → ℝ`. -/
@[expose] def stateGrad (V : JointStateSpace → ℝ) (x : JointStateSpace) : JointStateSpace :=
  (InnerProductSpace.toDual ℝ JointStateSpace).symm (fderiv ℝ V x)

/-- Riesz Hessian operator `V_{xx}(x) : JointStateSpace →L[ℝ] JointStateSpace`, the Fréchet
derivative of `y ↦ stateGrad V y` at `x`. -/
@[expose] def stateHessOp (V : JointStateSpace → ℝ) (x : JointStateSpace) :
    JointStateSpace →L[ℝ] JointStateSpace :=
  fderiv ℝ (stateGrad V) x

/-- Defining equation for `stateGrad`. -/
theorem stateGrad_def (V : JointStateSpace → ℝ) (x : JointStateSpace) :
    stateGrad V x = (InnerProductSpace.toDual ℝ JointStateSpace).symm (fderiv ℝ V x) := rfl

/-- Defining equation for `stateHessOp`. -/
theorem stateHessOp_def (V : JointStateSpace → ℝ) (x : JointStateSpace) :
    stateHessOp V x = fderiv ℝ (stateGrad V) x := rfl

/-- Second-order Kolmogorov infinitesimal generator for the joint controlled diffusion
`dx_t = (A_ε x_t + B₁ u¹_t + B₂ u²_t) dt + Σ dW_t`. -/
@[expose] def gameGenerator (P : TeamGameParams) (ε : ℝ)
    (Q : JointStateSpace →L[ℝ] JointStateSpace) (u₁ u₂ : TeamSpace) (V : JointStateSpace → ℝ)
    (x : JointStateSpace) : ℝ :=
  ⟪stateGrad V x, driftOp P ε x + controlOp₁ P u₁ + controlOp₂ P u₂⟫_ℝ +
    (1 / 2 : ℝ) *
      (stateHessOp V x ∘L (noiseOp P ∘L Q ∘L (noiseOp P).adjoint)).operatorTrace

/-- Defining equation for `gameGenerator`. -/
theorem gameGenerator_def (P : TeamGameParams) (ε : ℝ) (Q : JointStateSpace →L[ℝ] JointStateSpace)
    (u₁ u₂ : TeamSpace) (V : JointStateSpace → ℝ) (x : JointStateSpace) :
    gameGenerator P ε Q u₁ u₂ V x =
      ⟪stateGrad V x, driftOp P ε x + controlOp₁ P u₁ + controlOp₂ P u₂⟫_ℝ +
        (1 / 2 : ℝ) *
          (stateHessOp V x ∘L (noiseOp P ∘L Q ∘L (noiseOp P).adjoint)).operatorTrace := rfl

/-- Fréchet derivative of a shifted self-adjoint quadratic form `y ↦ ⟪PiOp y, y⟫ + q`. -/
theorem hasFDerivAt_inner_selfAdjoint {PiOp : JointStateSpace →L[ℝ] JointStateSpace}
    (hPi : IsSelfAdjoint PiOp) (q : ℝ) (x : JointStateSpace) :
    HasFDerivAt (fun y : JointStateSpace ↦ ⟪PiOp y, y⟫_ℝ + q)
      (InnerProductSpace.toDual ℝ JointStateSpace ((2 : ℝ) • PiOp x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hdiff (h : JointStateSpace) :
      (⟪PiOp (x + h), x + h⟫_ℝ + q) - (⟪PiOp x, x⟫_ℝ + q) -
        (InnerProductSpace.toDual ℝ JointStateSpace ((2 : ℝ) • PiOp x)) h =
      ⟪PiOp h, h⟫_ℝ := by
    rw [InnerProductSpace.toDual_apply_apply]
    simp only [map_add, inner_add_left, inner_add_right, inner_smul_left, RCLike.conj_to_real]
    have hsymm : ⟪PiOp h, x⟫_ℝ = ⟪PiOp x, h⟫_ℝ := by
      rw [real_inner_comm, ← hPi.adjoint_eq, adjoint_inner_right, hPi.adjoint_eq]
    linarith
  simp_rw [hdiff]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : JointStateSpace)
    (div_pos hc (add_pos_of_nonneg_of_pos (norm_nonneg PiOp) zero_lt_one))] with h hh
  rw [mem_ball_zero_iff] at hh
  calc ‖⟪PiOp h, h⟫_ℝ‖
      ≤ ‖PiOp h‖ * ‖h‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖PiOp‖ + 1) * ‖h‖ * ‖h‖ := by
        nlinarith [PiOp.le_opNorm h, norm_nonneg h, sq_nonneg ‖h‖]
    _ ≤ c * ‖h‖ := by
        have h1 : (‖PiOp‖ + 1) * ‖h‖ ≤ c := by
          have := (le_div_iff₀' (add_pos_of_nonneg_of_pos (norm_nonneg PiOp) zero_lt_one)).mp hh.le
          linarith
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg h)

/-- Riesz gradient of a shifted self-adjoint quadratic form `y ↦ ⟪PiOp y, y⟫ + q`. -/
theorem stateGrad_quad {PiOp : JointStateSpace →L[ℝ] JointStateSpace}
    (hPi : IsSelfAdjoint PiOp) (q : ℝ) :
    stateGrad (fun y : JointStateSpace ↦ ⟪PiOp y, y⟫_ℝ + q) = ⇑((2 : ℝ) • PiOp) := by
  funext x
  rw [stateGrad_def, (hasFDerivAt_inner_selfAdjoint hPi q x).fderiv]
  simp

/-- Riesz Hessian operator of a shifted self-adjoint quadratic form `y ↦ ⟪PiOp y, y⟫ + q`. -/
theorem stateHessOp_quad {PiOp : JointStateSpace →L[ℝ] JointStateSpace}
    (hPi : IsSelfAdjoint PiOp) (q : ℝ) (x : JointStateSpace) :
    stateHessOp (fun y : JointStateSpace ↦ ⟪PiOp y, y⟫_ℝ + q) x = (2 : ℝ) • PiOp := by
  rw [stateHessOp_def, stateGrad_quad hPi q, ((2 : ℝ) • PiOp).fderiv]

/-- Specialization of `gameGenerator` to `V(x) = ⟪PiOp x, x⟫ + q` with `PiOp` self-adjoint. -/
theorem gameGenerator_quad (P : TeamGameParams) (ε : ℝ) (Q : JointStateSpace →L[ℝ] JointStateSpace)
    (u₁ u₂ : TeamSpace) {PiOp : JointStateSpace →L[ℝ] JointStateSpace}
    (hPi : IsSelfAdjoint PiOp) (q : ℝ) (x : JointStateSpace) :
    gameGenerator P ε Q u₁ u₂ (fun y ↦ ⟪PiOp y, y⟫_ℝ + q) x =
      ⟪(2 : ℝ) • PiOp x, driftOp P ε x + controlOp₁ P u₁ + controlOp₂ P u₂⟫_ℝ +
        (PiOp ∘L (noiseOp P ∘L Q ∘L (noiseOp P).adjoint)).operatorTrace := by
  rw [gameGenerator_def, stateGrad_quad hPi q, stateHessOp_quad hPi q x,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.operatorTrace_smul]
  simp only [FunLike.coe_smul, Pi.smul_apply]
  ring

end Generator

/-! ### Section 2: Noise-covariance traces and Wiener increment orthogonality -/

section TraceAndWienerIncrements

private lemma tsum_inner_comp_comp_adjoint_eq
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ι ℝ H) (B : H →L[ℝ] H) {Φ : H →L[ℝ] H} (hΦ : Φ.IsHilbertSchmidt) :
    (∑' i : ι, ⟪b i, (B ∘L Φ ∘L Φ.adjoint) (b i)⟫_ℝ) =
      ∑' j : ι, ⟪Φ (b j), B (Φ (b j))⟫_ℝ := by
  have hrow_sum (j : ι) :
      Summable fun i : ι ↦ ‖⟪b i, B (Φ (b j))⟫_ℝ * ⟪Φ (b j), b i⟫_ℝ‖ := by
    refine (b.summable_inner_mul_inner (Φ (b j)) (B (Φ (b j)))).norm.congr fun i ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  have hcol_norm_sum (i : ι) :
      Summable fun j : ι ↦ ‖⟪b i, B (Φ (b j))⟫_ℝ * ⟪Φ (b j), b i⟫_ℝ‖ := by
    refine (b.summable_inner_mul_inner (Φ.adjoint (b i))
      (Φ.adjoint (B.adjoint (b i)))).norm.congr fun j ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, adjoint_inner_left, adjoint_inner_right,
      adjoint_inner_right, real_inner_comm (Φ (b j)) (b i),
      real_inner_comm (B (Φ (b j))) (b i), mul_comm]
  have hrow_bound (j : ι) :
      (∑' i : ι, ‖⟪b i, B (Φ (b j))⟫_ℝ * ⟪Φ (b j), b i⟫_ℝ‖) ≤
        ((1 + ‖B‖ ^ 2) / 2) * ‖Φ (b j)‖ ^ 2 := by
    have hle_i (i : ι) :
        ‖⟪b i, B (Φ (b j))⟫_ℝ * ⟪Φ (b j), b i⟫_ℝ‖ ≤
          (1 / 2 : ℝ) * (⟪Φ (b j), b i⟫_ℝ * ⟪b i, Φ (b j)⟫_ℝ +
            ⟪B (Φ (b j)), b i⟫_ℝ * ⟪b i, B (Φ (b j))⟫_ℝ) := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm,
        real_inner_comm (b i) (Φ (b j)), real_inner_comm (b i) (B (Φ (b j)))]
      have h1 : |⟪b i, Φ (b j)⟫_ℝ| * |⟪b i, B (Φ (b j))⟫_ℝ| ≤
          (1 / 2 : ℝ) * (|⟪b i, Φ (b j)⟫_ℝ| ^ 2 + |⟪b i, B (Φ (b j))⟫_ℝ| ^ 2) := by
        nlinarith [sq_nonneg (|⟪b i, Φ (b j)⟫_ℝ| - |⟪b i, B (Φ (b j))⟫_ℝ|)]
      have hsq1 : |⟪b i, Φ (b j)⟫_ℝ| ^ 2 = ⟪b i, Φ (b j)⟫_ℝ * ⟪b i, Φ (b j)⟫_ℝ := by
        rw [sq_abs, sq]
      have hsq2 : |⟪b i, B (Φ (b j))⟫_ℝ| ^ 2 =
          ⟪b i, B (Φ (b j))⟫_ℝ * ⟪b i, B (Φ (b j))⟫_ℝ := by
        rw [sq_abs, sq]
      rw [hsq1, hsq2] at h1; exact h1
    have hs1 := b.summable_inner_mul_inner (Φ (b j)) (Φ (b j))
    have hs2 := b.summable_inner_mul_inner (B (Φ (b j))) (B (Φ (b j)))
    calc (∑' i : ι, ‖⟪b i, B (Φ (b j))⟫_ℝ * ⟪Φ (b j), b i⟫_ℝ‖)
        ≤ ∑' i : ι, (1 / 2 : ℝ) * (⟪Φ (b j), b i⟫_ℝ * ⟪b i, Φ (b j)⟫_ℝ +
            ⟪B (Φ (b j)), b i⟫_ℝ * ⟪b i, B (Φ (b j))⟫_ℝ) :=
          (hrow_sum j).tsum_le_tsum hle_i ((hs1.add hs2).mul_left _)
      _ = (1 / 2 : ℝ) * (‖Φ (b j)‖ ^ 2 + ‖B (Φ (b j))‖ ^ 2) := by
          rw [tsum_mul_left, hs1.tsum_add hs2, b.tsum_inner_mul_inner, b.tsum_inner_mul_inner,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      _ ≤ ((1 + ‖B‖ ^ 2) / 2) * ‖Φ (b j)‖ ^ 2 := by
          have hB : ‖B (Φ (b j))‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖Φ (b j)‖ ^ 2 := by
            simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm (Φ (b j))) 2
          linarith
  have hprod_sum :
      Summable (Function.uncurry fun j i : ι ↦ ⟪b i, B (Φ (b j))⟫_ℝ * ⟪Φ (b j), b i⟫_ℝ) :=
    ((summable_prod_of_nonneg
      (f := fun p : ι × ι ↦ ‖⟪b p.2, B (Φ (b p.1))⟫_ℝ * ⟪Φ (b p.1), b p.2⟫_ℝ‖)
      (fun _ ↦ norm_nonneg _)).mpr ⟨hrow_sum,
        ((hΦ.summable_norm_sq_apply b).mul_left ((1 + ‖B‖ ^ 2) / 2)).of_nonneg_of_le
          (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hrow_bound⟩).of_norm
  have hcol_tsum (i : ι) :
      (∑' j : ι, ⟪b i, B (Φ (b j))⟫_ℝ * ⟪Φ (b j), b i⟫_ℝ) =
        ⟪b i, (B ∘L Φ ∘L Φ.adjoint) (b i)⟫_ℝ := by
    have heq : (fun j : ι ↦ ⟪b i, B (Φ (b j))⟫_ℝ * ⟪Φ (b j), b i⟫_ℝ) =
        fun j : ι ↦ ⟪Φ.adjoint (b i), b j⟫_ℝ * ⟪b j, Φ.adjoint (B.adjoint (b i))⟫_ℝ := by
      funext j
      rw [adjoint_inner_left, adjoint_inner_right, adjoint_inner_right,
        real_inner_comm (Φ (b j)) (b i), real_inner_comm (B (Φ (b j))) (b i), mul_comm]
    rw [heq, b.tsum_inner_mul_inner, comp_apply, comp_apply, adjoint_inner_right,
      adjoint_inner_right, real_inner_comm]
  simp_rw [← hcol_tsum]
  rw [hprod_sum.tsum_comm' (fun j ↦ (hrow_sum j).of_norm) (fun i ↦ (hcol_norm_sum i).of_norm)]
  refine tsum_congr fun j ↦ ?_
  rw [← b.tsum_inner_mul_inner (Φ (b j)) (B (Φ (b j)))]
  exact tsum_congr fun i ↦ mul_comm _ _

private lemma operatorTrace_comp_comp_adjoint_eq_hilbertSchmidtInner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : H →L[ℝ] H) {Φ : H →L[ℝ] H} (hΦ : Φ.IsHilbertSchmidt) :
    (B ∘L Φ ∘L Φ.adjoint).operatorTrace = Φ.hilbertSchmidtInner (B ∘L Φ) :=
  tsum_inner_comp_comp_adjoint_eq (exists_hilbertBasis ℝ H).choose_spec.choose B hΦ

private lemma two_mul_operatorTrace_comp_comp_adjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : H →L[ℝ] H) {Φ : H →L[ℝ] H} (hΦ : Φ.IsHilbertSchmidt) :
    2 * (B ∘L Φ ∘L Φ.adjoint).operatorTrace =
      ((B + ContinuousLinearMap.id ℝ H) ∘L Φ).hilbertSchmidtNorm ^ 2 -
        (B ∘L Φ).hilbertSchmidtNorm ^ 2 - Φ.hilbertSchmidtNorm ^ 2 := by
  have hBΦ : (B ∘L Φ).IsHilbertSchmidt := hΦ.comp_left B
  rw [operatorTrace_comp_comp_adjoint_eq_hilbertSchmidtInner B hΦ]
  have hsq (Ψ : H →L[ℝ] H) : (Ψ.hilbertSchmidtNorm : ℝ) ^ 2 = Ψ.hilbertSchmidtInner Ψ := by
    simpa using (hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm Ψ).symm
  rw [hsq, hsq, hsq, ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp,
    hilbertSchmidtInner_add_left hBΦ hΦ (hBΦ.add hΦ),
    hilbertSchmidtInner_add_right hBΦ hBΦ hΦ,
    hilbertSchmidtInner_add_right hΦ hBΦ hΦ]
  have hsymm : (B ∘L Φ).hilbertSchmidtInner Φ = Φ.hilbertSchmidtInner (B ∘L Φ) := by
    simpa using hilbertSchmidtInner_conj_symm Φ (B ∘L Φ)
  linarith

private lemma abs_operatorTrace_comp_comp_adjoint_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) {Φ : H →L[ℝ] H} (hΦ : Φ.IsHilbertSchmidt) :
    |(A ∘L Φ ∘L Φ.adjoint).operatorTrace| ≤ Φ.hilbertSchmidtNorm ^ 2 * ‖A‖ := by
  rw [operatorTrace_comp_comp_adjoint_eq_hilbertSchmidtInner A hΦ, ← Real.norm_eq_abs]
  exact (norm_hilbertSchmidtInner_le hΦ (hΦ.comp_left A)).trans
    (by nlinarith [hilbertSchmidtNorm_comp_left_le hΦ A,
      ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ])

private lemma continuous_hsNorm_comp_right
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H →L[ℝ] H} (hΦ : Φ.IsHilbertSchmidt) :
    Continuous fun A : H →L[ℝ] H ↦ (A ∘L Φ).hilbertSchmidtNorm := by
  let b := (exists_hilbertBasis ℝ H).choose_spec.choose
  have hpos : 0 < Φ.hilbertSchmidtNorm + 1 :=
    add_pos_of_nonneg_of_pos (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ) zero_lt_one
  refine Metric.continuous_iff.mpr fun A ε hε ↦
    ⟨ε / (Φ.hilbertSchmidtNorm + 1), div_pos hε hpos, fun {B} hBA ↦ ?_⟩
  have hsub (X Y : H →L[ℝ] H) :
      (X ∘L Φ).hilbertSchmidtNorm - (Y ∘L Φ).hilbertSchmidtNorm ≤
        ‖X - Y‖ * Φ.hilbertSchmidtNorm := by
    have h1 := ContinuousLinearMap.hilbertSchmidtNorm_add_le ((X - Y) ∘L Φ) (Y ∘L Φ) b
      ((hΦ.comp_left (X - Y)).hilbertSchmidtEnergy_ne_top b)
    have h2 : (X - Y) ∘L Φ + Y ∘L Φ = X ∘L Φ := by
      rw [← ContinuousLinearMap.add_comp, sub_add_cancel]
    rw [h2] at h1; linarith [hilbertSchmidtNorm_comp_left_le hΦ (X - Y)]
  have hlt := (lt_div_iff₀ hpos).mp (by simpa [dist_eq_norm] using hBA)
  rw [dist_eq_norm, Real.norm_eq_abs, abs_sub_lt_iff]
  refine ⟨?_, ?_⟩
  · have := hsub B A
    nlinarith [ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ, norm_nonneg (B - A)]
  · have := hsub A B; rw [norm_sub_rev] at this
    nlinarith [ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ, norm_nonneg (B - A)]

private lemma continuous_operatorTrace_comp_comp_adjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H →L[ℝ] H} (hΦ : Φ.IsHilbertSchmidt) :
    Continuous fun A : H →L[ℝ] H ↦ (A ∘L Φ ∘L Φ.adjoint).operatorTrace := by
  have hc1 : Continuous fun A : H →L[ℝ] H ↦
      ((A + ContinuousLinearMap.id ℝ H) ∘L Φ).hilbertSchmidtNorm ^ 2 :=
    ((continuous_hsNorm_comp_right hΦ).comp (continuous_id.add continuous_const)).pow 2
  have hc2 : Continuous fun A : H →L[ℝ] H ↦ (A ∘L Φ).hilbertSchmidtNorm ^ 2 :=
    (continuous_hsNorm_comp_right hΦ).pow 2
  have hc3 : Continuous fun A : H →L[ℝ] H ↦
      (1 / 2 : ℝ) * (((A + ContinuousLinearMap.id ℝ H) ∘L Φ).hilbertSchmidtNorm ^ 2 -
        (A ∘L Φ).hilbertSchmidtNorm ^ 2 - Φ.hilbertSchmidtNorm ^ 2) :=
    continuous_const.mul ((hc1.sub hc2).sub continuous_const)
  refine hc3.congr fun A ↦ ?_
  have h := two_mul_operatorTrace_comp_comp_adjoint A hΦ; linarith

variable {κ₁ κ₂ : Type*}

private lemma operatorTrace_noiseCov_eq (P : TeamGameParams)
    (e₁ : HilbertBasis κ₁ ℝ TeamSpace) {lam₁ : κ₁ → ℝ}
    (hlam₁_nn : ∀ k, 0 ≤ lam₁ k) (hlam₁_sum : Summable lam₁)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) {lam₂ : κ₂ → ℝ}
    (hlam₂_nn : ∀ k, 0 ≤ lam₂ k) (hlam₂_sum : Summable lam₂)
    (A : JointStateSpace →L[ℝ] JointStateSpace) :
    (A ∘L (noiseOp P ∘L
      jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum ∘L
      (noiseOp P).adjoint)).operatorTrace =
      (A ∘L (noiseOp P ∘L jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum) ∘L
        (noiseOp P ∘L
          jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum).adjoint).operatorTrace := by
  rw [noiseOp_comp_jointCovOp_comp_adjoint_noiseOp P e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum,
    ContinuousLinearMap.comp_assoc]

/-- Continuity of `A ↦ tr(A Σ Q Σ^*)` on bounded operators over `JointStateSpace`. -/
theorem continuous_noiseCov_operatorTrace (P : TeamGameParams)
    (e₁ : HilbertBasis κ₁ ℝ TeamSpace) {lam₁ : κ₁ → ℝ}
    (hlam₁_nn : ∀ k, 0 ≤ lam₁ k) (hlam₁_sum : Summable lam₁)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) {lam₂ : κ₂ → ℝ}
    (hlam₂_nn : ∀ k, 0 ≤ lam₂ k) (hlam₂_sum : Summable lam₂) :
    Continuous fun A : JointStateSpace →L[ℝ] JointStateSpace ↦
      (A ∘L (noiseOp P ∘L
        jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum ∘L
        (noiseOp P).adjoint)).operatorTrace :=
  (continuous_operatorTrace_comp_comp_adjoint
    (isHilbertSchmidt_noiseOp_comp_jointSqrtCovOp P e₁ hlam₁_nn hlam₁_sum
      e₂ hlam₂_nn hlam₂_sum)).congr
    fun A ↦ (operatorTrace_noiseCov_eq P e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum A).symm

/-- Operator-norm trace bound `|tr(A Σ Q Σ^*)| ≤ ‖Σ Q^{1/2}‖_HS^2 * ‖A‖`. -/
theorem abs_noiseCov_operatorTrace_le (P : TeamGameParams)
    (e₁ : HilbertBasis κ₁ ℝ TeamSpace) {lam₁ : κ₁ → ℝ}
    (hlam₁_nn : ∀ k, 0 ≤ lam₁ k) (hlam₁_sum : Summable lam₁)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) {lam₂ : κ₂ → ℝ}
    (hlam₂_nn : ∀ k, 0 ≤ lam₂ k) (hlam₂_sum : Summable lam₂)
    (A : JointStateSpace →L[ℝ] JointStateSpace) :
    |(A ∘L (noiseOp P ∘L
      jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum ∘L
      (noiseOp P).adjoint)).operatorTrace| ≤
      (noiseOp P ∘L
        jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum).hilbertSchmidtNorm ^ 2 *
        ‖A‖ := by
  rw [operatorTrace_noiseCov_eq P e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum A]
  exact abs_operatorTrace_comp_comp_adjoint_le A
    (isHilbertSchmidt_noiseOp_comp_jointSqrtCovOp P e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum)

/-- Linearity of `A ↦ tr(A Σ Q Σ^*)` under subtraction on `JointStateSpace`. -/
theorem noiseCov_operatorTrace_sub (P : TeamGameParams)
    (e₁ : HilbertBasis κ₁ ℝ TeamSpace) {lam₁ : κ₁ → ℝ}
    (hlam₁_nn : ∀ k, 0 ≤ lam₁ k) (hlam₁_sum : Summable lam₁)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) {lam₂ : κ₂ → ℝ}
    (hlam₂_nn : ∀ k, 0 ≤ lam₂ k) (hlam₂_sum : Summable lam₂)
    (A B : JointStateSpace →L[ℝ] JointStateSpace) :
    ((A - B) ∘L (noiseOp P ∘L
      jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum ∘L
      (noiseOp P).adjoint)).operatorTrace =
    (A ∘L (noiseOp P ∘L
      jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum ∘L
      (noiseOp P).adjoint)).operatorTrace -
    (B ∘L (noiseOp P ∘L
      jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum ∘L
      (noiseOp P).adjoint)).operatorTrace := by
  have hΦ₀ :
      (noiseOp P ∘L
        jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum).IsHilbertSchmidt :=
    isHilbertSchmidt_noiseOp_comp_jointSqrtCovOp P e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
  rw [operatorTrace_noiseCov_eq P e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum (A - B),
    operatorTrace_noiseCov_eq P e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum A,
    operatorTrace_noiseCov_eq P e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum B,
    operatorTrace_comp_comp_adjoint_eq_hilbertSchmidtInner (A - B) hΦ₀,
    operatorTrace_comp_comp_adjoint_eq_hilbertSchmidtInner A hΦ₀,
    operatorTrace_comp_comp_adjoint_eq_hilbertSchmidtInner B hΦ₀,
    ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.hilbertSchmidtInner_sub_right hΦ₀ (hΦ₀.comp_left A) (hΦ₀.comp_left B)]

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω}

/-- First-order martingale increment orthogonality: `E[⟪ξ, I_b - I_a⟫] = 0` for `ℱ_a`-measurable
square-integrable `ξ`. -/
theorem integral_grad_inner_wiener_inc_eq_zero
    {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β μP) {e : HilbertBasis κ ℝ JointStateSpace}
    {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    {Φ : ℝ≥0 → Ω → (JointStateSpace →L[ℝ] JointStateSpace)}
    {I : ℝ≥0 → Ω → JointStateSpace}
    (hI : IsCylindricalHSWienerIntegral ℱ μP β e T Φ I)
    {ξ : Ω → JointStateSpace} (hξ_meas : StronglyMeasurable[ℱ a] ξ)
    (hξ_mem : MemLp ξ 2 μP) :
    ∫ ω, ⟪ξ ω, I b ω - I a ω⟫_ℝ ∂μP = 0 := by
  let _ : IsProbabilityMeasure μP := hβ.isProbabilityMeasure
  let ΔI : Ω → JointStateSpace := fun ω ↦ I b ω - I a ω
  have hΔI_mem : MemLp ΔI 2 μP :=
    (hI.hasContinuousSupMoment.memLp_eval hbT).sub
      (hI.hasContinuousSupMoment.memLp_eval (hab.trans hbT))
  let ξR : ℕ → Ω → JointStateSpace := fun R ω ↦ if ‖ξ ω‖ ≤ (R : ℝ) then ξ ω else 0
  have hξR_meas (R : ℕ) : StronglyMeasurable[ℱ a] (ξR R) :=
    hξ_meas.ite (measurableSet_Iic.preimage hξ_meas.norm.measurable) stronglyMeasurable_const
  have hR_zero (R : ℕ) : ∫ ω, ⟪ξR R ω, ΔI ω⟫_ℝ ∂μP = 0 := by
    let L : Ω → (JointStateSpace →L[ℝ] ℝ) :=
      fun ω ↦ InnerProductSpace.toDual ℝ JointStateSpace (ξR R ω)
    have hL_meas : StronglyMeasurable[ℱ a] L :=
      (InnerProductSpace.toDual ℝ JointStateSpace).continuous.comp_stronglyMeasurable (hξR_meas R)
    have hL_bd (ω : Ω) : ‖L ω‖ ≤ (R : ℝ) := by
      rw [LinearIsometryEquiv.norm_map]; dsimp only [ξR]; split_ifs with h <;> simp [h]
    have hloc := hI.indicator_Ioc_comp_left hβ hab hbT (L := L) hL_meas (Nat.cast_nonneg R) hL_bd
    have h0 := hloc.integral_eq_zero le_rfl
    have hmax : min (max T a) b = b := by rw [max_eq_left (hab.trans hbT), min_eq_right hbT]
    simpa only [hmax, L, InnerProductSpace.toDual_apply_apply] using h0
  have htend : Tendsto (fun R : ℕ ↦ ∫ ω, ⟪ξR R ω, ΔI ω⟫_ℝ ∂μP) atTop
      (𝓝 (∫ ω, ⟪ξ ω, ΔI ω⟫_ℝ ∂μP)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ (1 / 2 : ℝ) * (‖ξ ω‖ ^ 2 + ‖ΔI ω‖ ^ 2))
      (fun R ↦ ((hξR_meas R).mono (ℱ.le a)).inner
        (((hI.hasContinuousSupMoment.stronglyAdapted hbT).mono (ℱ.le b)).sub
          ((hI.hasContinuousSupMoment.stronglyAdapted (hab.trans hbT)).mono
            (ℱ.le a))) |>.aestronglyMeasurable)
      ((hξ_mem.norm.integrable_sq.fun_add hΔI_mem.norm.integrable_sq).const_mul (1 / 2 : ℝ))
      (fun R ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun ω ↦ ?_)
    · rw [Real.norm_eq_abs]
      have hleR : ‖ξR R ω‖ ≤ ‖ξ ω‖ := by dsimp only [ξR]; split_ifs <;> simp [norm_nonneg]
      calc |⟪ξR R ω, ΔI ω⟫_ℝ| ≤ ‖ξR R ω‖ * ‖ΔI ω‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖ξ ω‖ * ‖ΔI ω‖ := mul_le_mul_of_nonneg_right hleR (norm_nonneg _)
        _ ≤ (1 / 2 : ℝ) * (‖ξ ω‖ ^ 2 + ‖ΔI ω‖ ^ 2) := by
            nlinarith [sq_nonneg (‖ξ ω‖ - ‖ΔI ω‖)]
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖ξ ω‖
      exact tendsto_atTop_of_eventually_const (i₀ := N) fun R hR ↦ by
        simp [ξR, hN.le.trans (Nat.cast_le.mpr hR)]
  exact tendsto_nhds_unique (by simpa only [hR_zero] using htend) tendsto_const_nhds

/-- Second-order Wiener increment trace identity: `E[⟪H (I_b - I_a), I_b - I_a⟫]` equals
`(b - a) * E[tr(H Σ Q Σ^*)]` for bounded `ℱ_a`-measurable `H`. -/
theorem integral_hess_wiener_inc_eq_trace
    {P : TeamGameParams} {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β μP)
    {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    {I : ℝ≥0 → Ω → JointStateSpace}
    (hI : IsCylindricalHSWienerIntegral ℱ μP β (jointBasis e₁ e₂) P.T
      (fun _ _ ↦ noiseOp P ∘L jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum) I)
    {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ P.T)
    {H : Ω → JointStateSpace →L[ℝ] JointStateSpace}
    (hH_meas : StronglyMeasurable[ℱ a] H)
    {C : ℝ} (hC_nn : 0 ≤ C) (hH_bd : ∀ ω, ‖H ω‖ ≤ C) :
    ∫ ω, ⟪H ω (I b ω - I a ω), I b ω - I a ω⟫_ℝ ∂μP =
      ∫ ω, ((b : ℝ) - (a : ℝ)) *
        (H ω ∘L (noiseOp P ∘L
          jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum ∘L
          (noiseOp P).adjoint)).operatorTrace ∂μP := by
  let _ : IsProbabilityMeasure μP := hβ.isProbabilityMeasure
  let Φ₀ := noiseOp P ∘L jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
  have hΦ₀ : Φ₀.IsHilbertSchmidt :=
    isHilbertSchmidt_noiseOp_comp_jointSqrtCovOp P e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
  let idOp : JointStateSpace →L[ℝ] JointStateSpace := ContinuousLinearMap.id ℝ JointStateSpace
  have hΔI_mem : MemLp (fun ω ↦ I b ω - I a ω) 2 μP :=
    (hI.hasContinuousSupMoment.memLp_eval hbT).sub
      (hI.hasContinuousSupMoment.memLp_eval (hab.trans hbT))
  have hquad_id (A : Ω → JointStateSpace →L[ℝ] JointStateSpace)
      (hA_meas : StronglyMeasurable[ℱ a] A) (CA : ℝ) (hCA_nn : 0 ≤ CA) (hA_bd : ∀ ω, ‖A ω‖ ≤ CA) :
      (∫ ω, ‖A ω (I b ω - I a ω)‖ ^ 2 ∂μP =
        ∫ ω, ((b : ℝ) - (a : ℝ)) * (A ω ∘L Φ₀).hilbertSchmidtNorm ^ 2 ∂μP) ∧
      Integrable (fun ω ↦ ‖A ω (I b ω - I a ω)‖ ^ 2) μP ∧
      Integrable (fun ω ↦ ((b : ℝ) - (a : ℝ)) * (A ω ∘L Φ₀).hilbertSchmidtNorm ^ 2) μP := by
    have hloc := hI.indicator_Ioc_comp_left hβ hab hbT hA_meas hCA_nn hA_bd
    have hiso := hloc.integral_norm_sq_eq le_rfl
    have hmax : min (max P.T a) b = b := by rw [max_eq_left (hab.trans hbT), min_eq_right hbT]
    simp only [hmax] at hiso
    have hdt : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
    refine ⟨hiso.trans (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)), ?_, ?_⟩
    · have h1 : (∫ s in Icc (0 : ℝ) P.T,
            (if s.toNNReal ∈ Ioc a b then (A ω).comp Φ₀ else 0).hilbertSchmidtNorm ^ 2) =
          ∫ s in Icc (0 : ℝ) P.T,
            (Ioc (a : ℝ) (b : ℝ)).indicator (fun _ ↦ (A ω ∘L Φ₀).hilbertSchmidtNorm ^ 2) s := by
        refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
        by_cases hmem : s ∈ Ioc (a : ℝ) (b : ℝ)
        · have hs_nn : s.toNNReal ∈ Ioc a b :=
            ⟨Real.lt_toNNReal_iff_coe_lt.mpr hmem.1, Real.toNNReal_le_iff_le_coe.mpr hmem.2⟩
          simp [hmem, hs_nn]
        · have hs_nn : s.toNNReal ∉ Ioc a b := fun h ↦ hmem
            ⟨by have := NNReal.coe_lt_coe.mpr h.1; rwa [Real.coe_toNNReal s hs.1] at this,
              Real.toNNReal_le_iff_le_coe.mp h.2⟩
          simp [hmem, hs_nn]
      dsimp only [Φ₀] at h1 ⊢
      rw [h1, integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (Ioc_subset_Ioc (NNReal.coe_nonneg a) (NNReal.coe_le_coe.mpr hbT)),
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal hdt]
    · have hsm : StronglyMeasurable (fun ω ↦ ‖A ω (I b ω - I a ω)‖ ^ 2) :=
        (((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_stronglyMeasurable
          ((hA_meas.mono (ℱ.le a)).prodMk
            (((hI.hasContinuousSupMoment.stronglyAdapted hbT).mono (ℱ.le b)).sub
              ((hI.hasContinuousSupMoment.stronglyAdapted (hab.trans hbT)).mono
                (ℱ.le a))))).norm.pow 2)
      refine (hΔI_mem.norm.integrable_sq.const_mul (CA ^ 2)).mono' hsm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle : ‖A ω (I b ω - I a ω)‖ ≤ CA * ‖I b ω - I a ω‖ :=
        ((A ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA_bd ω) (norm_nonneg _))
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
    · have hsm : StronglyMeasurable
          (fun ω ↦ ((b : ℝ) - (a : ℝ)) * (A ω ∘L Φ₀).hilbertSchmidtNorm ^ 2) :=
        (((continuous_hsNorm_comp_right hΦ₀).comp_stronglyMeasurable
          (hA_meas.mono (ℱ.le a))).pow 2).const_mul ((b : ℝ) - (a : ℝ))
      refine (integrable_const (((b : ℝ) - (a : ℝ)) * (CA * Φ₀.hilbertSchmidtNorm) ^ 2)).mono'
        hsm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg hdt (sq_nonneg _))]
      have hle := (hilbertSchmidtNorm_comp_left_le hΦ₀ (A ω)).trans
        (mul_le_mul_of_nonneg_right (hA_bd ω) (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hle 2) hdt
  obtain ⟨h1, hi1, hri1⟩ := hquad_id (fun ω ↦ H ω + idOp) (hH_meas.add stronglyMeasurable_const)
    (C + ‖idOp‖) (by positivity) fun ω ↦ (norm_add_le _ _).trans (add_le_add (hH_bd ω) le_rfl)
  obtain ⟨h2, hi2, hri2⟩ := hquad_id H hH_meas C hC_nn hH_bd
  obtain ⟨h3, hi3, hri3⟩ :=
    hquad_id (fun _ ↦ idOp) stronglyMeasurable_const ‖idOp‖ (norm_nonneg _) fun _ ↦ le_rfl
  have hlhs : 2 * ∫ ω, ⟪H ω (I b ω - I a ω), I b ω - I a ω⟫_ℝ ∂μP =
      (∫ ω, ‖(H ω + idOp) (I b ω - I a ω)‖ ^ 2 ∂μP) -
        (∫ ω, ‖H ω (I b ω - I a ω)‖ ^ 2 ∂μP) -
        (∫ ω, ‖idOp (I b ω - I a ω)‖ ^ 2 ∂μP) := by
    calc 2 * ∫ ω, ⟪H ω (I b ω - I a ω), I b ω - I a ω⟫_ℝ ∂μP
        = ∫ ω, (‖(H ω + idOp) (I b ω - I a ω)‖ ^ 2 -
            ‖H ω (I b ω - I a ω)‖ ^ 2 - ‖idOp (I b ω - I a ω)‖ ^ 2) ∂μP := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          simp only [add_apply, idOp, ContinuousLinearMap.coe_id', id_eq]
          rw [norm_add_sq_real]; ring
      _ = (∫ ω, (‖(H ω + idOp) (I b ω - I a ω)‖ ^ 2 -
            ‖H ω (I b ω - I a ω)‖ ^ 2) ∂μP) -
            (∫ ω, ‖idOp (I b ω - I a ω)‖ ^ 2 ∂μP) :=
          integral_sub (hi1.sub hi2) hi3
      _ = (∫ ω, ‖(H ω + idOp) (I b ω - I a ω)‖ ^ 2 ∂μP) -
            (∫ ω, ‖H ω (I b ω - I a ω)‖ ^ 2 ∂μP) -
            (∫ ω, ‖idOp (I b ω - I a ω)‖ ^ 2 ∂μP) := by
          rw [integral_sub hi1 hi2]
  have h2eq : 2 * ∫ ω, ⟪H ω (I b ω - I a ω), I b ω - I a ω⟫_ℝ ∂μP =
      2 * ∫ ω, ((b : ℝ) - (a : ℝ)) *
        (H ω ∘L (noiseOp P ∘L
          jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum ∘L
          (noiseOp P).adjoint)).operatorTrace ∂μP := by
    calc 2 * ∫ ω, ⟪H ω (I b ω - I a ω), I b ω - I a ω⟫_ℝ ∂μP
        = (∫ ω, ((b : ℝ) - (a : ℝ)) * ((H ω + idOp) ∘L Φ₀).hilbertSchmidtNorm ^ 2 ∂μP) -
            (∫ ω, ((b : ℝ) - (a : ℝ)) * (H ω ∘L Φ₀).hilbertSchmidtNorm ^ 2 ∂μP) -
            (∫ ω, ((b : ℝ) - (a : ℝ)) * (idOp ∘L Φ₀).hilbertSchmidtNorm ^ 2 ∂μP) := by
          rw [hlhs, h1, h2, h3]
      _ = (∫ ω, (((b : ℝ) - (a : ℝ)) * ((H ω + idOp) ∘L Φ₀).hilbertSchmidtNorm ^ 2 -
            ((b : ℝ) - (a : ℝ)) * (H ω ∘L Φ₀).hilbertSchmidtNorm ^ 2) ∂μP) -
            (∫ ω, ((b : ℝ) - (a : ℝ)) * (idOp ∘L Φ₀).hilbertSchmidtNorm ^ 2 ∂μP) := by
          rw [← integral_sub hri1 hri2]
      _ = ∫ ω, (((b : ℝ) - (a : ℝ)) * ((H ω + idOp) ∘L Φ₀).hilbertSchmidtNorm ^ 2 -
            ((b : ℝ) - (a : ℝ)) * (H ω ∘L Φ₀).hilbertSchmidtNorm ^ 2 -
            ((b : ℝ) - (a : ℝ)) * (idOp ∘L Φ₀).hilbertSchmidtNorm ^ 2) ∂μP :=
          (integral_sub (hri1.sub hri2) hri3).symm
      _ = 2 * ∫ ω, ((b : ℝ) - (a : ℝ)) *
            (H ω ∘L (noiseOp P ∘L
              jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum ∘L
              (noiseOp P).adjoint)).operatorTrace ∂μP := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          have htr := two_mul_operatorTrace_comp_comp_adjoint (H ω) hΦ₀
          have hN : noiseOp P ∘L jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum ∘L
              (noiseOp P).adjoint = Φ₀ ∘L Φ₀.adjoint :=
            noiseOp_comp_jointCovOp_comp_adjoint_noiseOp P e₁ hlam₁_nn hlam₁_sum
              e₂ hlam₂_nn hlam₂_sum
          rw [hN]
          dsimp only [idOp]
          rw [ContinuousLinearMap.id_comp, ← mul_sub, ← mul_sub, ← htr]
          ring
  linarith

end TraceAndWienerIncrements

end Papers.arxiv_2506_11468
