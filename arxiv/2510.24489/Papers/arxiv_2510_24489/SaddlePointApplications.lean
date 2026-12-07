module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqian Qin, Yuchao Tang, Jigen Peng,
   "Nonlinear forward-backward-half forward splitting with momentum for monotone inclusions",
   arXiv:2510.24489 (arXiv:2510.24489v2), https://arxiv.org/abs/2510.24489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2510_24489.WarpedResolvent

/-!
# Primal-Dual Saddle-Point Splitting Applications and Non-Vacuity Witnesses

Formalizes the mathematical operator-splitting properties of Section 5 of Qin, Tang, and Peng
(`arXiv:2510.24489v2`, L1108–1260), together with intended-domain joint non-vacuity witnesses for
Assumption 3.1, Theorem 3.1, and repaired Theorem 3.2:

- **Section 5.1 Constrained Optimization Saddle-Point Splitting** (`\label{ABCxu}`, L1111–1149):
  maximal monotonicity of `∂ f × N_K` and `N_{C₁} × N_K` on
  `WithLp 2 (H × G)`, skew-symmetric primal-dual linear operator `B(x, u) = (D^* u, -D x)`
  (`saddleSkewOp`), monotonicity and `‖D‖`-Lipschitz continuity, half-splitting `B = B₁ + B₂`
  (`saddleSkewHalfOp`) with maximal monotonicity of `A + B₁`, and `(‖G_op‖ ^ 2)⁻¹`-cocoercivity of
  the least-squares primal operator `C(x, u) = (G^*(G x - b), 0)` (`leastSquaresPrimalOp`).
- **Section 5.2 Portfolio Optimization Saddle-Point Splitting** (`\label{portfolio-problem}`,
  L1183–1239): affine skew-symmetric operator `B(x, u) = (D^* u, -D x - b)`
  (`affineSaddleSkewOp`), its half-splitting (`affineSaddleSkewHalfOp`), the self-adjoint positive
  semidefinite norm-inner inequality `‖H_cov x‖ ^ 2 ≤ ‖H_cov‖ * ⟪H_cov x, x⟫_ℝ`, and
  `‖H_cov‖⁻¹`-cocoercivity of `C(x, u) = (H_cov x, 0)` (`covariancePrimalOp`).
- **Intended-Domain Joint Non-Vacuity Witnesses**: non-degenerate constrained primal-dual witnesses
  on `WithLp 2 (ℝ × ℝ)` satisfying all fields of `Assumption3_1` and Theorem 3.1's step-size bound
  (`exists_saddlePoint_assumption3_1_witness`), as well as a non-identity metric operator witness
  `S(x, u) = (2 x, 3 u)` satisfying `Assumption3_1`, `IsStronglyMonotoneWrt S ρ A`, and all
  repaired Theorem 3.2 inequalities jointly (`exists_nonIdMetric_stronglyMonotone_witness`).
-/

public section

namespace Papers.arxiv_2510_24489

open Bornology Filter Set Topology MonotoneOperator VariationalAnalysis
open scoped InnerProductSpace NNReal

private lemma norm_sq_withLp_prod {H G : Type*} [SeminormedAddCommGroup H]
    [SeminormedAddCommGroup G] (w : WithLp 2 (H × G)) :
    ‖w‖ ^ 2 = ‖w.ofLp.1‖ ^ 2 + ‖w.ofLp.2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 w

private lemma real_inner_mul (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
  rw [RCLike.inner_apply]
  simp [mul_comm]

/-! ### Section 5.1 Constrained Optimization Saddle-Point Splitting -/

section ConstrainedOptimizationSaddlePoint

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Maximal monotonicity of the primal-dual product operator `A(x, u) = ∂ f(x) × N_K(u)` on
`WithLp 2 (H × G)` for proper, epigraph-convex, lower semicontinuous `f : H → EReal` and nonempty
closed convex `K ⊆ G` (Section 5.1, eq. `\label{ABCxu}`, L1127). -/
theorem isMaximalMonotone_subdiff_prod_normalCone {f : H → EReal} (hf : IsProperPotential f)
    (hconv : Convex ℝ {q : H × ℝ | f q.1 ≤ q.2}) (hlsc : LowerSemicontinuous f)
    {K : Set G} (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) :
    IsMaximalMonotone (prodPairOp (TauCeti.subdifferential (innerₗ H) f) (convexNormalCone K)) :=
  (isMaximalMonotone_subdifferential hf hconv hlsc).prodPairOp
    (isMaximalMonotone_convexNormalCone hK_ne hK_closed hK_conv)

/-- Maximal monotonicity of the primal-dual normal-cone product operator
`A(x, u) = N_{C₁}(x) × N_K(u)` on `WithLp 2 (H × G)` for nonempty closed convex `C₁ ⊆ H` and
`K ⊆ G` (Section 5.1 eq. `\label{A1}`, L1133, and Section 5.2 eq. `\label{A2}`, L1233). -/
theorem isMaximalMonotone_normalCone_prod_normalCone
    {C₁ : Set H} (hC₁_ne : C₁.Nonempty) (hC₁_closed : IsClosed C₁) (hC₁_conv : Convex ℝ C₁)
    {K : Set G} (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) :
    IsMaximalMonotone (prodPairOp (convexNormalCone C₁) (convexNormalCone K)) :=
  (isMaximalMonotone_convexNormalCone hC₁_ne hC₁_closed hC₁_conv).prodPairOp
    (isMaximalMonotone_convexNormalCone hK_ne hK_closed hK_conv)

/-- Linear skew-symmetric primal-dual operator `B(x, u) = (D^* u, -D x)` on `WithLp 2 (H × G)`
(Section 5.1, eq. `\label{A1}`, L1134). -/
noncomputable def saddleSkewOp (D : H →L[ℝ] G) (z : WithLp 2 (H × G)) : WithLp 2 (H × G) :=
  WithLp.toLp 2 (D.adjoint z.ofLp.2, -D z.ofLp.1)

/-- Definitional unfolding of `saddleSkewOp`. -/
theorem saddleSkewOp_def (D : H →L[ℝ] G) (z : WithLp 2 (H × G)) :
    saddleSkewOp D z = WithLp.toLp 2 (D.adjoint z.ofLp.2, -D z.ofLp.1) := by
  rfl

/-- Coordinate representation of `saddleSkewOp`. -/
@[simp] theorem saddleSkewOp_ofLp (D : H →L[ℝ] G) (z : WithLp 2 (H × G)) :
    (saddleSkewOp D z).ofLp = (D.adjoint z.ofLp.2, -D z.ofLp.1) := by
  rfl

private lemma saddleSkewOp_sub (D : H →L[ℝ] G) (z₁ z₂ : WithLp 2 (H × G)) :
    saddleSkewOp D z₁ - saddleSkewOp D z₂ = saddleSkewOp D (z₁ - z₂) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp [map_sub]
  · simp only [WithLp.ofLp_sub, saddleSkewOp_ofLp, Prod.fst_sub, Prod.snd_sub, map_sub]
    abel

private lemma saddleSkewOp_norm_le (D : H →L[ℝ] G) (w : WithLp 2 (H × G)) :
    ‖saddleSkewOp D w‖ ≤ ‖D‖ * ‖w‖ := by
  have h1 : ‖D.adjoint w.ofLp.2‖ ≤ ‖D‖ * ‖w.ofLp.2‖ := by
    calc
      ‖D.adjoint w.ofLp.2‖ ≤ ‖D.adjoint‖ * ‖w.ofLp.2‖ := D.adjoint.le_opNorm w.ofLp.2
      _ = ‖D‖ * ‖w.ofLp.2‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
  have h2 : ‖-D w.ofLp.1‖ ≤ ‖D‖ * ‖w.ofLp.1‖ := (norm_neg _).trans_le (D.le_opNorm w.ofLp.1)
  have hsq1 : ‖D.adjoint w.ofLp.2‖ ^ 2 ≤ ‖D‖ ^ 2 * ‖w.ofLp.2‖ ^ 2 := by
    nlinarith [norm_nonneg (D.adjoint w.ofLp.2), mul_nonneg (norm_nonneg D) (norm_nonneg w.ofLp.2)]
  have hsq2 : ‖-D w.ofLp.1‖ ^ 2 ≤ ‖D‖ ^ 2 * ‖w.ofLp.1‖ ^ 2 := by
    nlinarith [norm_nonneg (-D w.ofLp.1), mul_nonneg (norm_nonneg D) (norm_nonneg w.ofLp.1)]
  have hsq : ‖saddleSkewOp D w‖ ^ 2 ≤ (‖D‖ * ‖w‖) ^ 2 := by
    rw [norm_sq_withLp_prod, mul_pow, norm_sq_withLp_prod, saddleSkewOp_ofLp]
    linarith
  nlinarith [norm_nonneg (saddleSkewOp D w), mul_nonneg (norm_nonneg D) (norm_nonneg w)]

/-- Skew-symmetry identity `⟪B z₁ - B z₂, z₁ - z₂⟫ = 0` for `saddleSkewOp` (Section 5.1, L1134). -/
theorem saddleSkewOp_inner_sub_eq_zero (D : H →L[ℝ] G) (z₁ z₂ : WithLp 2 (H × G)) :
    ⟪saddleSkewOp D z₁ - saddleSkewOp D z₂, z₁ - z₂⟫_ℝ = 0 := by
  rw [saddleSkewOp_sub, WithLp.prod_inner_apply]
  simp only [saddleSkewOp_ofLp, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  rw [real_inner_comm]
  ring

/-- Monotonicity of `saddleSkewOp D` on `WithLp 2 (H × G)` (Section 5.1, L1127 & L1138). -/
theorem saddleSkewOp_isMonotoneOperator (D : H →L[ℝ] G) :
    IsMonotoneOperator (saddleSkewOp D) := fun z₁ z₂ ↦ by
  change 0 ≤ ⟪saddleSkewOp D z₁ - saddleSkewOp D z₂, z₁ - z₂⟫_ℝ
  rw [saddleSkewOp_inner_sub_eq_zero]

/-- `‖D‖`-Lipschitz continuity of `saddleSkewOp D` on `WithLp 2 (H × G)` (Section 5.1, L1138). -/
theorem saddleSkewOp_isMetricLipschitz (D : H →L[ℝ] G) :
    IsMetricLipschitz (ContinuousLinearMap.id ℝ (WithLp 2 (H × G))) ‖D‖ (saddleSkewOp D) := by
  refine isMetricLipschitz_iff.mpr ⟨norm_nonneg D, fun z₁ z₂ ↦ ?_⟩
  rw [metricInv_id, metricNorm_id, metricNorm_id, saddleSkewOp_sub]
  exact saddleSkewOp_norm_le D (z₁ - z₂)

/-- Half-skew-symmetric primal-dual operator `B₁(x, u) = B₂(x, u) = ((1/2) D^* u, -(1/2) D x)` in
the four-operator decomposition `B = B₁ + B₂` (Section 5.1, eq. `\label{B1B2}`, L1140–1148). -/
noncomputable def saddleSkewHalfOp (D : H →L[ℝ] G) (z : WithLp 2 (H × G)) : WithLp 2 (H × G) :=
  WithLp.toLp 2 ((1 / 2 : ℝ) • D.adjoint z.ofLp.2, -(1 / 2 : ℝ) • D z.ofLp.1)

/-- Definitional unfolding of `saddleSkewHalfOp`. -/
theorem saddleSkewHalfOp_def (D : H →L[ℝ] G) (z : WithLp 2 (H × G)) :
    saddleSkewHalfOp D z =
      WithLp.toLp 2 ((1 / 2 : ℝ) • D.adjoint z.ofLp.2, -(1 / 2 : ℝ) • D z.ofLp.1) := by
  rfl

/-- Coordinate representation of `saddleSkewHalfOp`. -/
@[simp] theorem saddleSkewHalfOp_ofLp (D : H →L[ℝ] G) (z : WithLp 2 (H × G)) :
    (saddleSkewHalfOp D z).ofLp =
      ((1 / 2 : ℝ) • D.adjoint z.ofLp.2, -(1 / 2 : ℝ) • D z.ofLp.1) := by
  rfl

private lemma saddleSkewHalfOp_eq_half_smul (D : H →L[ℝ] G) (z : WithLp 2 (H × G)) :
    saddleSkewHalfOp D z = (1 / 2 : ℝ) • saddleSkewOp D z := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [smul_neg, neg_smul]

/-- Half-splitting identity `B(x, u) = B₁(x, u) + B₂(x, u)` (Section 5.1, eq. `\label{B1B2}`,
L1140–1147). -/
theorem saddleSkewOp_eq_add_half (D : H →L[ℝ] G) (z : WithLp 2 (H × G)) :
    saddleSkewOp D z = saddleSkewHalfOp D z + saddleSkewHalfOp D z := by
  rw [saddleSkewHalfOp_eq_half_smul, ← add_smul]
  norm_num

/-- Monotonicity of `saddleSkewHalfOp D` on `WithLp 2 (H × G)` (Section 5.1, L1148). -/
theorem saddleSkewHalfOp_isMonotoneOperator (D : H →L[ℝ] G) :
    IsMonotoneOperator (saddleSkewHalfOp D) := fun z₁ z₂ ↦ by
  change 0 ≤ ⟪saddleSkewHalfOp D z₁ - saddleSkewHalfOp D z₂, z₁ - z₂⟫_ℝ
  rw [saddleSkewHalfOp_eq_half_smul, saddleSkewHalfOp_eq_half_smul, ← smul_sub,
    real_inner_smul_left, saddleSkewOp_inner_sub_eq_zero, mul_zero]

/-- `(‖D‖ / 2)`-Lipschitz continuity of `saddleSkewHalfOp D` (Section 5.1, L1148). -/
theorem saddleSkewHalfOp_isMetricLipschitz (D : H →L[ℝ] G) :
    IsMetricLipschitz (ContinuousLinearMap.id ℝ (WithLp 2 (H × G))) (‖D‖ / 2)
      (saddleSkewHalfOp D) := by
  refine isMetricLipschitz_iff.mpr ⟨div_nonneg (norm_nonneg D) zero_le_two, fun z₁ z₂ ↦ ?_⟩
  rw [metricInv_id, metricNorm_id, metricNorm_id, saddleSkewHalfOp_eq_half_smul,
    saddleSkewHalfOp_eq_half_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), saddleSkewOp_sub]
  linarith [saddleSkewOp_norm_le D (z₁ - z₂)]

/-- Maximal monotonicity of `A + B₁` for maximally monotone `A₁ : H → Set H`, `A₂ : G → Set G`,
and `B₁ = saddleSkewHalfOp D` (Section 5.1, L1148). -/
theorem isMaximalMonotone_prodPairOp_add_saddleSkewHalfOp {A₁ : H → Set H} {A₂ : G → Set G}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂) (D : H →L[ℝ] G) :
    IsMaximalMonotone (opAdd (prodPairOp A₁ A₂) (ofFun (saddleSkewHalfOp D))) := by
  obtain ⟨K, hK⟩ := (saddleSkewHalfOp_isMetricLipschitz D).exists_lipschitzWith
    isStronglyPositiveSelfAdjoint_id
  exact (hA₁.prodPairOp hA₂).add_ofFun_of_lipschitzWith (saddleSkewHalfOp_isMonotoneOperator D) hK

/-- Operator-sum identity `(A + B₁) + B₂ + C = A + B + C` for the four-operator splitting of
Section 5.1 (eq. `\label{B1B2}`, L1140–1148). -/
theorem threeOpSum_saddleSkewHalfOp_eq
    (A : WithLp 2 (H × G) → Set (WithLp 2 (H × G))) (D : H →L[ℝ] G)
    (C : WithLp 2 (H × G) → WithLp 2 (H × G)) :
    threeOpSum (opAdd A (ofFun (saddleSkewHalfOp D))) (saddleSkewHalfOp D) C =
      threeOpSum A (saddleSkewOp D) C := by
  rw [threeOpSum_def, threeOpSum_def, opAdd_assoc A (ofFun (saddleSkewHalfOp D))
    (ofFun (saddleSkewHalfOp D)), opAdd_ofFun]
  have hfun : (fun z ↦ saddleSkewHalfOp D z + saddleSkewHalfOp D z) = saddleSkewOp D :=
    funext fun z ↦ (saddleSkewOp_eq_add_half D z).symm
  rw [hfun]

end ConstrainedOptimizationSaddlePoint

section LeastSquaresPrimalOperator

/-- Least-squares primal operator `C(x, u) = (G^*(G x - b), 0)` on `WithLp 2 (H × G)`
(Section 5.1, eq. `\label{A1}`, L1135). -/
noncomputable def leastSquaresPrimalOp
    {H G E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Zero G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (G_op : H →L[ℝ] E) (b : E) (z : WithLp 2 (H × G)) : WithLp 2 (H × G) :=
  WithLp.toLp 2 (G_op.adjoint (G_op z.ofLp.1 - b), 0)

/-- Definitional unfolding of `leastSquaresPrimalOp`. -/
theorem leastSquaresPrimalOp_def
    {H G E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Zero G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (G_op : H →L[ℝ] E) (b : E) (z : WithLp 2 (H × G)) :
    leastSquaresPrimalOp G_op b z = WithLp.toLp 2 (G_op.adjoint (G_op z.ofLp.1 - b), 0) := by
  rfl

/-- Coordinate representation of `leastSquaresPrimalOp`. -/
@[simp] theorem leastSquaresPrimalOp_ofLp
    {H G E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Zero G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (G_op : H →L[ℝ] E) (b : E) (z : WithLp 2 (H × G)) :
    (leastSquaresPrimalOp G_op b z).ofLp = (G_op.adjoint (G_op z.ofLp.1 - b), 0) := by
  rfl

/-- `(‖G_op‖ ^ 2)⁻¹`-cocoercivity of `leastSquaresPrimalOp G_op b` when `G_op ≠ 0` (`β = ‖G_op‖^2`,
Section 5.1, L1138). -/
theorem leastSquaresPrimalOp_isMetricCocoercive
    {H G E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {G_op : H →L[ℝ] E} (hG : G_op ≠ 0) (b : E) :
    IsMetricCocoercive (ContinuousLinearMap.id ℝ (WithLp 2 (H × G))) (‖G_op‖ ^ 2)
      (leastSquaresPrimalOp G_op b) := by
  have hβ : 0 < ‖G_op‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hG)
  refine isMetricCocoercive_iff.mpr ⟨hβ, fun z₁ z₂ ↦ ?_⟩
  rw [metricInv_id, metricNorm_id, norm_sq_withLp_prod, WithLp.prod_inner_apply]
  set x : H := z₁.ofLp.1 - z₂.ofLp.1
  have hdiff : (G_op z₁.ofLp.1 - b) - (G_op z₂.ofLp.1 - b) = G_op x := by
    rw [sub_sub_sub_cancel_right, ← map_sub]
  simp only [WithLp.ofLp_sub, leastSquaresPrimalOp_ofLp, Prod.fst_sub, Prod.snd_sub, sub_self,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, inner_zero_left]
  rw [← map_sub, hdiff, ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  have hle : ‖G_op.adjoint (G_op x)‖ ≤ ‖G_op‖ * ‖G_op x‖ := by
    calc
      ‖G_op.adjoint (G_op x)‖ ≤ ‖G_op.adjoint‖ * ‖G_op x‖ := G_op.adjoint.le_opNorm (G_op x)
      _ = ‖G_op‖ * ‖G_op x‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
  have hsq : ‖G_op.adjoint (G_op x)‖ ^ 2 ≤ ‖G_op‖ ^ 2 * ‖G_op x‖ ^ 2 := by
    nlinarith [norm_nonneg (G_op.adjoint (G_op x)), mul_nonneg (norm_nonneg G_op)
      (norm_nonneg (G_op x))]
  calc
    (‖G_op‖ ^ 2)⁻¹ * ‖G_op.adjoint (G_op x)‖ ^ 2
        ≤ (‖G_op‖ ^ 2)⁻¹ * (‖G_op‖ ^ 2 * ‖G_op x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hβ.le)
    _ = ‖G_op x‖ ^ 2 := inv_mul_cancel_left₀ hβ.ne' _

end LeastSquaresPrimalOperator

/-! ### Section 5.2 Portfolio Optimization Saddle-Point Splitting -/

section PortfolioOptimizationSaddlePoint

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Affine skew-symmetric primal-dual operator `B(x, u) = (D^* u, -D x - b)` for portfolio
optimization (Section 5.2, eq. `\label{A2}`, L1234). -/
noncomputable def affineSaddleSkewOp (D : H →L[ℝ] G) (b : G) (z : WithLp 2 (H × G)) :
    WithLp 2 (H × G) :=
  WithLp.toLp 2 (D.adjoint z.ofLp.2, -D z.ofLp.1 - b)

/-- Definitional unfolding of `affineSaddleSkewOp`. -/
theorem affineSaddleSkewOp_def (D : H →L[ℝ] G) (b : G) (z : WithLp 2 (H × G)) :
    affineSaddleSkewOp D b z = WithLp.toLp 2 (D.adjoint z.ofLp.2, -D z.ofLp.1 - b) := by
  rfl

/-- Coordinate representation of `affineSaddleSkewOp`. -/
@[simp] theorem affineSaddleSkewOp_ofLp (D : H →L[ℝ] G) (b : G) (z : WithLp 2 (H × G)) :
    (affineSaddleSkewOp D b z).ofLp = (D.adjoint z.ofLp.2, -D z.ofLp.1 - b) := by
  rfl

private lemma affineSaddleSkewOp_sub_eq (D : H →L[ℝ] G) (b : G) (z₁ z₂ : WithLp 2 (H × G)) :
    affineSaddleSkewOp D b z₁ - affineSaddleSkewOp D b z₂ =
      saddleSkewOp D z₁ - saddleSkewOp D z₂ := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [sub_sub_sub_cancel_right]

/-- Skew-symmetry difference identity `⟪B z₁ - B z₂, z₁ - z₂⟫ = 0` for `affineSaddleSkewOp`
(Section 5.2, L1234). -/
theorem affineSaddleSkewOp_inner_sub_eq_zero (D : H →L[ℝ] G) (b : G) (z₁ z₂ : WithLp 2 (H × G)) :
    ⟪affineSaddleSkewOp D b z₁ - affineSaddleSkewOp D b z₂, z₁ - z₂⟫_ℝ = 0 := by
  rw [affineSaddleSkewOp_sub_eq, saddleSkewOp_inner_sub_eq_zero]

/-- Monotonicity of `affineSaddleSkewOp D b` on `WithLp 2 (H × G)` (Section 5.2, L1238). -/
theorem affineSaddleSkewOp_isMonotoneOperator (D : H →L[ℝ] G) (b : G) :
    IsMonotoneOperator (affineSaddleSkewOp D b) := fun z₁ z₂ ↦ by
  change 0 ≤ ⟪affineSaddleSkewOp D b z₁ - affineSaddleSkewOp D b z₂, z₁ - z₂⟫_ℝ
  rw [affineSaddleSkewOp_inner_sub_eq_zero]

/-- `‖D‖`-Lipschitz continuity of `affineSaddleSkewOp D b` (Section 5.2, L1238). -/
theorem affineSaddleSkewOp_isMetricLipschitz (D : H →L[ℝ] G) (b : G) :
    IsMetricLipschitz (ContinuousLinearMap.id ℝ (WithLp 2 (H × G))) ‖D‖
      (affineSaddleSkewOp D b) := by
  refine isMetricLipschitz_iff.mpr ⟨norm_nonneg D, fun z₁ z₂ ↦ ?_⟩
  rw [affineSaddleSkewOp_sub_eq]
  exact (saddleSkewOp_isMetricLipschitz D).bound z₁ z₂

/-- Half-splitting operator `B₁(x, u) = B₂(x, u) = (1 / 2) • affineSaddleSkewOp D b (x, u)` for
portfolio optimization (Section 5.2, L1238). -/
noncomputable def affineSaddleSkewHalfOp (D : H →L[ℝ] G) (b : G) (z : WithLp 2 (H × G)) :
    WithLp 2 (H × G) :=
  (1 / 2 : ℝ) • affineSaddleSkewOp D b z

/-- Definitional unfolding of `affineSaddleSkewHalfOp`. -/
theorem affineSaddleSkewHalfOp_def (D : H →L[ℝ] G) (b : G) (z : WithLp 2 (H × G)) :
    affineSaddleSkewHalfOp D b z = (1 / 2 : ℝ) • affineSaddleSkewOp D b z := by
  rfl

/-- Coordinate representation of `affineSaddleSkewHalfOp`. -/
@[simp] theorem affineSaddleSkewHalfOp_ofLp (D : H →L[ℝ] G) (b : G) (z : WithLp 2 (H × G)) :
    (affineSaddleSkewHalfOp D b z).ofLp =
      ((1 / 2 : ℝ) • D.adjoint z.ofLp.2, (1 / 2 : ℝ) • (-D z.ofLp.1 - b)) := by
  rfl

/-- Half-splitting identity `B(x, u) = B₁(x, u) + B₂(x, u)` for `affineSaddleSkewOp`
(Section 5.2, L1238). -/
theorem affineSaddleSkewOp_eq_add_half (D : H →L[ℝ] G) (b : G) (z : WithLp 2 (H × G)) :
    affineSaddleSkewOp D b z =
      affineSaddleSkewHalfOp D b z + affineSaddleSkewHalfOp D b z := by
  rw [affineSaddleSkewHalfOp_def, ← add_smul]
  norm_num

/-- Monotonicity of `affineSaddleSkewHalfOp D b` on `WithLp 2 (H × G)` (Section 5.2, L1238). -/
theorem affineSaddleSkewHalfOp_isMonotoneOperator (D : H →L[ℝ] G) (b : G) :
    IsMonotoneOperator (affineSaddleSkewHalfOp D b) := fun z₁ z₂ ↦ by
  change 0 ≤ ⟪affineSaddleSkewHalfOp D b z₁ - affineSaddleSkewHalfOp D b z₂, z₁ - z₂⟫_ℝ
  rw [affineSaddleSkewHalfOp_def, affineSaddleSkewHalfOp_def, ← smul_sub, real_inner_smul_left,
    affineSaddleSkewOp_inner_sub_eq_zero, mul_zero]

/-- `(‖D‖ / 2)`-Lipschitz continuity of `affineSaddleSkewHalfOp D b` (Section 5.2, L1238). -/
theorem affineSaddleSkewHalfOp_isMetricLipschitz (D : H →L[ℝ] G) (b : G) :
    IsMetricLipschitz (ContinuousLinearMap.id ℝ (WithLp 2 (H × G))) (‖D‖ / 2)
      (affineSaddleSkewHalfOp D b) := by
  refine isMetricLipschitz_iff.mpr ⟨div_nonneg (norm_nonneg D) zero_le_two, fun z₁ z₂ ↦ ?_⟩
  rw [metricInv_id, metricNorm_id, metricNorm_id, affineSaddleSkewHalfOp_def,
    affineSaddleSkewHalfOp_def, ← smul_sub, affineSaddleSkewOp_sub_eq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), saddleSkewOp_sub]
  linarith [saddleSkewOp_norm_le D (z₁ - z₂)]

/-- Maximal monotonicity of `A + B₁` for maximally monotone `A₁ : H → Set H`, `A₂ : G → Set G`,
and `B₁ = affineSaddleSkewHalfOp D b` (Section 5.2, L1238). -/
theorem isMaximalMonotone_prodPairOp_add_affineSaddleSkewHalfOp {A₁ : H → Set H} {A₂ : G → Set G}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂) (D : H →L[ℝ] G) (b : G) :
    IsMaximalMonotone (opAdd (prodPairOp A₁ A₂) (ofFun (affineSaddleSkewHalfOp D b))) := by
  obtain ⟨K, hK⟩ := (affineSaddleSkewHalfOp_isMetricLipschitz D b).exists_lipschitzWith
    isStronglyPositiveSelfAdjoint_id
  exact (hA₁.prodPairOp hA₂).add_ofFun_of_lipschitzWith
    (affineSaddleSkewHalfOp_isMonotoneOperator D b) hK

/-- Operator-sum identity `(A + B₁) + B₂ + C = A + B + C` for the four-operator splitting of
Section 5.2 (L1238). -/
theorem threeOpSum_affineSaddleSkewHalfOp_eq
    (A : WithLp 2 (H × G) → Set (WithLp 2 (H × G))) (D : H →L[ℝ] G) (b : G)
    (C : WithLp 2 (H × G) → WithLp 2 (H × G)) :
    threeOpSum (opAdd A (ofFun (affineSaddleSkewHalfOp D b))) (affineSaddleSkewHalfOp D b) C =
      threeOpSum A (affineSaddleSkewOp D b) C := by
  rw [threeOpSum_def, threeOpSum_def, opAdd_assoc A (ofFun (affineSaddleSkewHalfOp D b))
    (ofFun (affineSaddleSkewHalfOp D b)), opAdd_ofFun]
  have hfun : (fun z ↦ affineSaddleSkewHalfOp D b z + affineSaddleSkewHalfOp D b z) =
      affineSaddleSkewOp D b :=
    funext fun z ↦ (affineSaddleSkewOp_eq_add_half D b z).symm
  rw [hfun]

end PortfolioOptimizationSaddlePoint

section CovariancePrimalOperator

/-- Covariance primal operator `C(x, u) = (H_cov x, 0)` on `WithLp 2 (H × G)` for portfolio
optimization (Section 5.2, eq. `\label{A2}`, L1235). -/
def covariancePrimalOp
    {H G : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H] [Zero G]
    (H_cov : H →L[ℝ] H) (z : WithLp 2 (H × G)) : WithLp 2 (H × G) :=
  WithLp.toLp 2 (H_cov z.ofLp.1, 0)

/-- Definitional unfolding of `covariancePrimalOp`. -/
theorem covariancePrimalOp_def
    {H G : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H] [Zero G]
    (H_cov : H →L[ℝ] H) (z : WithLp 2 (H × G)) :
    covariancePrimalOp H_cov z = WithLp.toLp 2 (H_cov z.ofLp.1, 0) := by
  rfl

/-- Coordinate representation of `covariancePrimalOp`. -/
@[simp] theorem covariancePrimalOp_ofLp
    {H G : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H] [Zero G]
    (H_cov : H →L[ℝ] H) (z : WithLp 2 (H × G)) :
    (covariancePrimalOp H_cov z).ofLp = (H_cov z.ofLp.1, 0) := by
  rfl

/-- Self-adjoint positive semidefinite Baillon–Haddad inequality: if `H_cov : H →L[ℝ] H` is
symmetric and positive semidefinite, then `‖H_cov x‖ ^ 2 ≤ ‖H_cov‖ * ⟪H_cov x, x⟫_ℝ` for every
`x ∈ H` (Section 5.2, L1238). -/
theorem norm_sq_le_opNorm_mul_inner_of_isSymmetric_nonneg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {H_cov : H →L[ℝ] H} (hSym : H_cov.toLinearMap.IsSymmetric)
    (hPSD : ∀ x : H, 0 ≤ ⟪H_cov x, x⟫_ℝ) (x : H) :
    ‖H_cov x‖ ^ 2 ≤ ‖H_cov‖ * ⟪H_cov x, x⟫_ℝ := by
  by_cases hH : H_cov = 0
  · subst hH; simp
  · set t : ℝ := ‖H_cov‖
    set y : H := H_cov x
    have ht : 0 < t := norm_pos_iff.mpr hH
    have h0 : 0 ≤ ⟪H_cov (t • x - y), t • x - y⟫_ℝ := hPSD (t • x - y)
    have hsym_yx : ⟪H_cov y, x⟫_ℝ = ‖y‖ ^ 2 :=
      (hSym y x).trans (real_inner_self_eq_norm_sq y)
    have hexp : ⟪H_cov (t • x - y), t • x - y⟫_ℝ =
        t ^ 2 * ⟪H_cov x, x⟫_ℝ - 2 * t * ‖y‖ ^ 2 + ⟪H_cov y, y⟫_ℝ := by
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [real_inner_smul_left, real_inner_smul_right]
      have hyy : ⟪y, y⟫_ℝ = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
      have hyx : ⟪H_cov x, y⟫_ℝ = ‖y‖ ^ 2 := hyy
      rw [hsym_yx, hyx]
      ring
    have hub : ⟪H_cov y, y⟫_ℝ ≤ t * ‖y‖ ^ 2 := by
      calc
        ⟪H_cov y, y⟫_ℝ ≤ ‖H_cov y‖ * ‖y‖ := real_inner_le_norm (H_cov y) y
        _ ≤ (t * ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right (H_cov.le_opNorm y) (norm_nonneg y)
        _ = t * ‖y‖ ^ 2 := by ring
    have hmul : 0 ≤ t * (t * ⟪H_cov x, x⟫_ℝ - ‖y‖ ^ 2) := by linarith
    by_contra hneg
    have hlt : t * (t * ⟪H_cov x, x⟫_ℝ - ‖y‖ ^ 2) < 0 :=
      mul_neg_of_pos_of_neg ht (by linarith)
    linarith

/-- `‖H_cov‖⁻¹`-cocoercivity of `covariancePrimalOp H_cov` for nonzero symmetric positive
semidefinite `H_cov : H →L[ℝ] H` (`β = ‖H_cov‖`, Section 5.2, L1238). -/
theorem covariancePrimalOp_isMetricCocoercive
    {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {H_cov : H →L[ℝ] H} (hSym : H_cov.toLinearMap.IsSymmetric)
    (hPSD : ∀ x : H, 0 ≤ ⟪H_cov x, x⟫_ℝ) (hH : H_cov ≠ 0) :
    IsMetricCocoercive (ContinuousLinearMap.id ℝ (WithLp 2 (H × G))) ‖H_cov‖
      (covariancePrimalOp H_cov) := by
  have hβ : 0 < ‖H_cov‖ := norm_pos_iff.mpr hH
  refine isMetricCocoercive_iff.mpr ⟨hβ, fun z₁ z₂ ↦ ?_⟩
  rw [metricInv_id, metricNorm_id, norm_sq_withLp_prod, WithLp.prod_inner_apply]
  set x : H := z₁.ofLp.1 - z₂.ofLp.1
  simp only [WithLp.ofLp_sub, covariancePrimalOp_ofLp, Prod.fst_sub, Prod.snd_sub, sub_self,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, inner_zero_left]
  rw [← map_sub]
  have hbh := norm_sq_le_opNorm_mul_inner_of_isSymmetric_nonneg hSym hPSD x
  calc
    ‖H_cov‖⁻¹ * ‖H_cov x‖ ^ 2 ≤ ‖H_cov‖⁻¹ * (‖H_cov‖ * ⟪H_cov x, x⟫_ℝ) :=
      mul_le_mul_of_nonneg_left hbh (inv_nonneg.mpr hβ.le)
    _ = ⟪H_cov x, x⟫_ℝ := inv_mul_cancel_left₀ hβ.ne' _

end CovariancePrimalOperator

/-! ### Non-Degenerate Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma zero_mem_normalCone_Icc : (0 : ℝ) ∈ convexNormalCone (Set.Icc (0 : ℝ) 1) 0 := by
  rw [convexNormalCone_def]
  exact ⟨⟨le_rfl, zero_le_one⟩, fun _ _ ↦ by simp⟩

private lemma zero_mem_normalCone_Ici : (0 : ℝ) ∈ convexNormalCone (Set.Ici (0 : ℝ)) 0 := by
  rw [convexNormalCone_def]
  exact ⟨Set.self_mem_Ici, fun _ _ ↦ by simp⟩

private lemma isMaximalMonotone_normalCone_add_linear {C : Set ℝ} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {c : ℝ} (hc : 0 ≤ c) :
    IsMaximalMonotone (opAdd (convexNormalCone C) (ofFun fun x : ℝ ↦ c * x)) := by
  have hN := isMaximalMonotone_convexNormalCone hC_ne hC_closed hC_conv
  have hmono : IsMonotoneOperator (fun x : ℝ ↦ c * x) := fun x y ↦ by
    change 0 ≤ ⟪c * x - c * y, x - y⟫_ℝ
    rw [real_inner_mul]
    nlinarith [sq_nonneg (x - y)]
  have hlip : LipschitzWith ⟨c, hc⟩ (fun x : ℝ ↦ c * x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [dist_eq_norm, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
    exact le_rfl
  exact hN.add_ofFun_of_lipschitzWith hmono hlip

/-- Explicit non-degenerate primal-dual saddle-point witness on `WithLp 2 (ℝ × ℝ)` instantiating
Section 5.1 (`A = N_{[0, 1]} × N_{ℝ_+}`, nonzero `D` and `G_op`, `b = 0`, four-operator warped
kernel `M_k z = γ⁻¹ • z - saddleSkewHalfOp D z` with `L_k = γ / 2 > 0`, and `γ = 1 / 4`) and
jointly satisfying `Assumption3_1` (both on `A` and on `A + B₁`) together with Theorem 3.1's
uniform step-size condition. -/
theorem exists_saddlePoint_assumption3_1_witness :
    let A := prodPairOp (convexNormalCone (Set.Icc (0 : ℝ) 1))
      (convexNormalCone (Set.Ici (0 : ℝ)))
    let S := ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))
    ∃ (D G_op : ℝ →L[ℝ] ℝ) (M : ℕ → WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ))
      (γSeq LSeq : ℕ → ℝ) (μ β γ ε : ℝ),
      D ≠ 0 ∧ G_op ≠ 0 ∧ (∀ k : ℕ, 0 < LSeq k) ∧
      Assumption3_1 S A (saddleSkewHalfOp D) (leastSquaresPrimalOp G_op 0)
        M γSeq LSeq μ β γ ∧
      Assumption3_1 S (opAdd A (ofFun (saddleSkewHalfOp D))) (saddleSkewHalfOp D)
        (leastSquaresPrimalOp G_op 0) M γSeq LSeq μ β γ ∧
      0 < ε ∧ ∀ k : ℕ, 1 ≤ k →
        ε ≤ 1 - LSeq (k - 1) - LSeq k - 2 * γSeq k * LSeq k * μ -
          (γSeq k) ^ 2 * μ ^ 2 - γSeq k * β / 2 := by
  intro A S
  set D : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  set G_op : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  set γ : ℝ := 1 / 4
  set M : ℕ → WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) :=
    fun _ z ↦ γ⁻¹ • z - saddleSkewHalfOp D z
  have hD_norm : ‖D‖ = 1 := ContinuousLinearMap.norm_id
  have hD_ne : D ≠ 0 := norm_ne_zero_iff.mp (by rw [hD_norm]; exact one_ne_zero)
  have hIcc_max := isMaximalMonotone_convexNormalCone
    (Set.nonempty_Icc.mpr (zero_le_one' ℝ)) isClosed_Icc (convex_Icc (0 : ℝ) 1)
  have hIci_max := isMaximalMonotone_convexNormalCone
    (Set.nonempty_Ici (a := (0 : ℝ))) isClosed_Ici (convex_Ici (0 : ℝ))
  have hA_max : IsMaximalMonotone A := hIcc_max.prodPairOp hIci_max
  have hAB1_max : IsMaximalMonotone (opAdd A (ofFun (saddleSkewHalfOp D))) :=
    isMaximalMonotone_prodPairOp_add_saddleSkewHalfOp hIcc_max hIci_max D
  have hB_lip : IsMetricLipschitz S (1 / 2) (saddleSkewHalfOp D) := by
    have h := saddleSkewHalfOp_isMetricLipschitz (G := ℝ) D; rwa [hD_norm] at h
  have hC_co : IsMetricCocoercive S 1 (leastSquaresPrimalOp G_op 0) := by
    have h := leastSquaresPrimalOp_isMetricCocoercive (G := ℝ) hD_ne (0 : ℝ)
    rwa [show ‖G_op‖ ^ 2 = (1 : ℝ) by rw [hD_norm]; norm_num] at h
  have hB0 : saddleSkewHalfOp D (0 : WithLp 2 (ℝ × ℝ)) = 0 := by
    apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp
  have hC0 : leastSquaresPrimalOp G_op 0 (0 : WithLp 2 (ℝ × ℝ)) = 0 := by
    apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp
  have h0_mem_A : (0 : WithLp 2 (ℝ × ℝ)) ∈ A 0 :=
    ⟨zero_mem_normalCone_Icc, zero_mem_normalCone_Ici⟩
  have hsol_A : (zeroSet (threeOpSum A (saddleSkewHalfOp D)
      (leastSquaresPrimalOp G_op 0))).Nonempty :=
    ⟨0, by rw [mem_zeroSet_threeOpSum_iff, hB0, hC0, add_zero, neg_zero]; exact h0_mem_A⟩
  have hsol_AB1 : (zeroSet (threeOpSum (opAdd A (ofFun (saddleSkewHalfOp D)))
      (saddleSkewHalfOp D) (leastSquaresPrimalOp G_op 0))).Nonempty :=
    ⟨0, by rw [mem_zeroSet_threeOpSum_iff, hB0, hC0, add_zero, neg_zero]
           exact ⟨0, h0_mem_A, 0, hB0.symm, add_zero 0⟩⟩
  have hM_lip : ∀ k : ℕ, IsMetricLipschitz S (1 / 8) (fun z ↦ γ • M k z - S z) := fun k ↦ by
    refine isMetricLipschitz_iff.mpr ⟨by norm_num, fun z₁ z₂ ↦ ?_⟩
    have hker : ∀ z : WithLp 2 (ℝ × ℝ), γ • M k z - S z = -(γ • saddleSkewHalfOp D z) := fun z ↦ by
      change γ • (γ⁻¹ • z - saddleSkewHalfOp D z) - z = -(γ • saddleSkewHalfOp D z)
      rw [smul_sub, smul_smul, mul_inv_cancel₀ (by norm_num [γ] : γ ≠ 0), one_smul]
      abel
    have hdiff : -(γ • saddleSkewHalfOp D z₁) - -(γ • saddleSkewHalfOp D z₂) =
        -(γ • (saddleSkewHalfOp D z₁ - saddleSkewHalfOp D z₂)) := by
      rw [smul_sub]
      abel
    rw [hker z₁, hker z₂, hdiff, metricNorm_neg, metricNorm_smul,
      abs_of_nonneg (by norm_num [γ] : (0 : ℝ) ≤ γ)]
    calc
      γ * metricNorm (metricInv S) (saddleSkewHalfOp D z₁ - saddleSkewHalfOp D z₂)
          ≤ γ * ((1 / 2) * metricNorm S (z₁ - z₂)) :=
        mul_le_mul_of_nonneg_left (hB_lip.bound z₁ z₂) (by norm_num [γ])
      _ = (1 / 8) * metricNorm S (z₁ - z₂) := by norm_num [γ]; ring
  refine ⟨D, G_op, M, fun _ ↦ γ, fun _ ↦ 1 / 8, 1 / 2, 1, γ, 37 / 64,
    hD_ne, hD_ne, fun _ ↦ by norm_num, ?_, ?_, by norm_num, fun _ _ ↦ by norm_num [γ]⟩
  · exact ⟨isStronglyPositiveSelfAdjoint_id, hA_max, saddleSkewHalfOp_isMonotoneOperator D,
      hB_lip, hC_co, hsol_A, hM_lip, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      by norm_num [γ], fun _ ↦ le_rfl⟩
  · exact ⟨isStronglyPositiveSelfAdjoint_id, hAB1_max, saddleSkewHalfOp_isMonotoneOperator D,
      hB_lip, hC_co, hsol_AB1, hM_lip, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      by norm_num [γ], fun _ ↦ le_rfl⟩

/-- Explicit non-identity metric-operator primal-dual saddle-point witness on `WithLp 2 (ℝ × ℝ)`
with `S(x, u) = (2 x, 3 u)` (`S ≠ id`), `L_k > 0`, and `ρ > 0`, jointly satisfying `Assumption3_1`,
`IsStronglyMonotoneWrt S ρ A`, and all repaired Theorem 3.2 linear-convergence inequalities. -/
theorem exists_nonIdMetric_stronglyMonotone_witness :
    let S : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
      prodMetricOp ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    ∃ (A : WithLp 2 (ℝ × ℝ) → Set (WithLp 2 (ℝ × ℝ)))
      (B C : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ))
      (M : ℕ → WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ))
      (γSeq LSeq : ℕ → ℝ) (μ β γ ρ ε₁ ε₂ t : ℝ),
      S ≠ ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) ∧
      (∀ k : ℕ, 0 < LSeq k) ∧
      Assumption3_1 S A B C M γSeq LSeq μ β γ ∧
      IsStronglyMonotoneWrt S ρ A ∧
      0 < ε₁ ∧ 0 < ε₂ ∧ 0 < t ∧
      ∀ k : ℕ, 1 ≤ k →
        γSeq k < ε₁⁻¹ ∧
        let κ := 1 - LSeq (k - 1) - LSeq k - 2 * γSeq k * LSeq k * μ -
          (γSeq k) ^ 2 * μ ^ 2 - γSeq k * β / 2
        let ν := 2 * (γSeq k) ^ 2 * ρ * μ ^ 2 * (γSeq k - ε₁⁻¹)
        0 ≤ κ + ν ∧
        t * (1 + LSeq k / ε₂) ≤ 2 * γSeq k * ρ * (1 - γSeq k * ε₁) ∧
        t * (LSeq k * (ε₂ + 1)) ≤ κ + ν := by
  intro S
  have hS_ne : S ≠ ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) := by
    intro h
    have h1 := congrArg (fun T : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) ↦
      (T (WithLp.toLp 2 (1, 0))).ofLp.1) h
    norm_num [S, prodMetricOp_apply] at h1
  have hS : IsStronglyPositiveSelfAdjoint S := by
    refine isStronglyPositiveSelfAdjoint_iff.mpr ⟨fun z w ↦ ?_, 2, by norm_num, fun z ↦ ?_⟩
    · change ⟪S z, w⟫_ℝ = ⟪z, S w⟫_ℝ
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      simp only [S, prodMetricOp_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, real_inner_mul]
      ring
    · rw [norm_sq_withLp_prod, WithLp.prod_inner_apply]
      simp only [S, prodMetricOp_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, real_inner_mul]
      nlinarith [sq_nonneg z.ofLp.2]
  set S_inv : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
    prodMetricOp ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      ((1 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  have hS_inv : ∀ w : WithLp 2 (ℝ × ℝ), metricInv S w = S_inv w := fun w ↦ by
    have hSw : S (S_inv w) = w := by
      apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp [S, S_inv]
    calc
      metricInv S w = metricInv S (S (S_inv w)) := by rw [hSw]
      _ = S_inv w := metricInv_apply_self hS (S_inv w)
  have hnormS_sq : ∀ w : WithLp 2 (ℝ × ℝ),
      metricNorm S w ^ 2 = 2 * w.ofLp.1 ^ 2 + 3 * w.ofLp.2 ^ 2 := fun w ↦ by
    rw [hS.metricNorm_sq w, WithLp.prod_inner_apply]
    simp only [S, prodMetricOp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, real_inner_mul]
    ring
  have hnormInv_sq : ∀ w : WithLp 2 (ℝ × ℝ),
      metricNorm (metricInv S) w ^ 2 = (1 / 2) * w.ofLp.1 ^ 2 + (1 / 3) * w.ofLp.2 ^ 2 := fun w ↦ by
    rw [hS.metricInv.metricNorm_sq w, hS_inv w, WithLp.prod_inner_apply]
    simp only [S_inv, prodMetricOp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, real_inner_mul]
    ring
  set A₁ : ℝ → Set ℝ := opAdd (convexNormalCone (Set.Icc (0 : ℝ) 1)) (ofFun fun x : ℝ ↦ 2 * x)
  set A₂ : ℝ → Set ℝ := opAdd (convexNormalCone (Set.Ici (0 : ℝ))) (ofFun fun u : ℝ ↦ 3 * u)
  set A : WithLp 2 (ℝ × ℝ) → Set (WithLp 2 (ℝ × ℝ)) := prodPairOp A₁ A₂
  set B : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) := saddleSkewOp (ContinuousLinearMap.id ℝ ℝ)
  set C : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) :=
    covariancePrimalOp ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  set M : ℕ → WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) := fun _ z ↦ (11 : ℝ) • S z
  have hA_max : IsMaximalMonotone A :=
    (isMaximalMonotone_normalCone_add_linear (Set.nonempty_Icc.mpr (zero_le_one' ℝ))
      isClosed_Icc (convex_Icc (0 : ℝ) 1) (by norm_num)).prodPairOp
      (isMaximalMonotone_normalCone_add_linear (Set.nonempty_Ici (a := (0 : ℝ)))
        isClosed_Ici (convex_Ici (0 : ℝ)) (by norm_num))
  have hA_str : IsStronglyMonotoneWrt S 1 A := by
    refine isStronglyMonotoneWrt_iff.mpr ⟨zero_lt_one, ?_⟩
    rintro z w u v ⟨⟨n₁, hn₁, _, rfl, hu1_eq⟩, ⟨n₂, hn₂, _, rfl, hu2_eq⟩⟩
      ⟨⟨m₁, hm₁, _, rfl, hv1_eq⟩, ⟨m₂, hm₂, _, rfl, hv2_eq⟩⟩
    have hm_Icc : 0 ≤ ⟪z.ofLp.1 - w.ofLp.1, n₁ - m₁⟫_ℝ :=
      (isMaximalMonotone_convexNormalCone (Set.nonempty_Icc.mpr (zero_le_one' ℝ))
        isClosed_Icc (convex_Icc (0 : ℝ) 1)).1 hn₁ hm₁
    have hm_Ici : 0 ≤ ⟪z.ofLp.2 - w.ofLp.2, n₂ - m₂⟫_ℝ :=
      (isMaximalMonotone_convexNormalCone (Set.nonempty_Ici (a := (0 : ℝ)))
        isClosed_Ici (convex_Ici (0 : ℝ))).1 hn₂ hm₂
    rw [real_inner_mul] at hm_Icc hm_Ici
    rw [hnormS_sq (z - w), WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, ← hu1_eq, ← hu2_eq, ← hv1_eq, ← hv2_eq,
      real_inner_mul]
    nlinarith
  have hB_lip : IsMetricLipschitz S 1 B := by
    refine isMetricLipschitz_iff.mpr ⟨zero_le_one, fun z₁ z₂ ↦ ?_⟩
    rw [show B z₁ - B z₂ = B (z₁ - z₂) from saddleSkewOp_sub _ z₁ z₂, one_mul]
    have hadj : (ContinuousLinearMap.id ℝ ℝ).adjoint = ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext_ring
      apply ext_inner_right ℝ
      intro y
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp
    have hsq : metricNorm (metricInv S) (B (z₁ - z₂)) ^ 2 ≤ metricNorm S (z₁ - z₂) ^ 2 := by
      rw [hnormInv_sq, hnormS_sq]
      simp only [B, saddleSkewOp_ofLp, hadj, ContinuousLinearMap.id_apply]
      nlinarith [sq_nonneg (z₁ - z₂).ofLp.1, sq_nonneg (z₁ - z₂).ofLp.2]
    nlinarith [metricNorm_nonneg (metricInv S) (B (z₁ - z₂)), metricNorm_nonneg S (z₁ - z₂)]
  have hC_co : IsMetricCocoercive S 1 C := by
    refine isMetricCocoercive_iff.mpr ⟨zero_lt_one, fun z₁ z₂ ↦ ?_⟩
    rw [inv_one, one_mul, hnormInv_sq, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_sub, C, covariancePrimalOp_ofLp, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Prod.fst_sub, Prod.snd_sub,
      sub_self, real_inner_mul]
    linarith
  have hsol : (zeroSet (threeOpSum A B C)).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_zeroSet_threeOpSum_iff]
    have hB0 : B 0 = 0 := by apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp [B]
    have hC0 : C 0 = 0 := by apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp [C]
    rw [hB0, hC0, add_zero, neg_zero]
    exact ⟨⟨0, zero_mem_normalCone_Icc, 0, by simp, add_zero 0⟩,
      ⟨0, zero_mem_normalCone_Ici, 0, by simp, add_zero 0⟩⟩
  have hM_lip : ∀ k : ℕ, IsMetricLipschitz S (1 / 10) (fun z ↦ (1 / 10 : ℝ) • M k z - S z) :=
    fun k ↦ by
      refine isMetricLipschitz_iff.mpr ⟨by norm_num, fun z₁ z₂ ↦ ?_⟩
      have hker : ∀ z : WithLp 2 (ℝ × ℝ), (1 / 10 : ℝ) • M k z - S z = (1 / 10 : ℝ) • S z :=
        fun z ↦ by
          change (1 / 10 : ℝ) • ((11 : ℝ) • S z) - S z = (1 / 10 : ℝ) • S z
          rw [smul_smul]
          nth_rw 2 [← one_smul ℝ (S z)]
          rw [← sub_smul]
          norm_num
      rw [hker z₁, hker z₂, ← smul_sub, ← map_sub, metricNorm_smul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10), metricNorm_metricInv_apply hS]
  refine ⟨A, B, C, M, fun _ ↦ 1 / 10, fun _ ↦ 1 / 10, 1, 1, 1 / 10, 1, 5, 1, 1 / 11,
    hS_ne, fun _ ↦ by norm_num, ?_, hA_str, by norm_num, by norm_num, by norm_num,
    fun _ _ ↦ ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  exact ⟨hS, hA_max, saddleSkewOp_isMonotoneOperator _, hB_lip, hC_co, hsol, hM_lip,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num, fun _ ↦ le_rfl⟩

end NonVacuityWitnesses

end Papers.arxiv_2510_24489
