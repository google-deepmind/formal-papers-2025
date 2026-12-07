module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Huang, Jinming Xu, Jiming Chen, Karl
   Henrik Johansson, "An Optimistic Gradient Tracking Method for Distributed Minimax
   Optimization", arXiv:2508.21431 (v1), https://arxiv.org/abs/2508.21431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21431.Accelerated
public import PaperLib.LinearAlgebra.Matrix.AcceleratedGossip.ChebyshevProtocol
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Synthetic Quadratic Minimax Family, Ring Gossip Matrix, and Non-Vacuity Witness

This module formalizes the synthetic strongly convex-strongly concave quadratic minimax problem
and undirected ring gossip network from Section 4 of Yan Huang, Jinming Xu, Jiming Chen, and
Karl Henrik Johansson, *An Optimistic Gradient Tracking Method for Distributed Minimax
Optimization* (`arXiv:2508.21431v1`), proved under standard Lean axioms.

It verifies joint intended-domain non-vacuity of all standing assumptions, unique saddle-point
existence (`existsUnique_saddlePoint`), DOGT linear convergence (`thm_dogt`), DOGT iteration
complexity (`rem_iter_complexity_dogt`), PSD Liu–Morse accelerated gossip contraction
(`Matrix.l2OpNorm_sq_liuMorseMatrix_sub_completeConsensus_le_half`), and repaired ADOGT
convergence, iteration/communication complexity, and iterate residual bounds
(`thm_acc_dogt_liuMorse_constT`, `thm_acc_dogt_liuMorse_logKappa`) on the 16-node undirected
ring graph over `EuclideanSpace ℝ (Fin 2)` with pairwise distinct zero-sum heterogeneous node
shifts.

## Main declarations

- **Parametric quadratic minimax family**: `synthObj`, `synthGradX`, `synthGradY`,
  `isStronglyConvexConcave_synthObj`, `hasJointLipschitzGrad_synthObj`,
  `hasJointLipschitzGrad_synthObj_one_add`, `avgSaddleGrad_synthObj_zero_iff`,
  `isSaddlePointOn_avgObj_synthObj_zero_iff`, `isSaddlePointOn_avgObj_synthObj_iff_eq_zero`.
- **Undirected lazy ring gossip matrix**: `ringGossipMatrix`, `ringGossipMatrix_eq_zero_of_not_adj`,
  `isSymm_ringGossipMatrix`, `ringGossipMatrix_mulVec_apply`,
  `ringGossipMatrix_mem_doublyStochastic`, `isBalancedConsensus_ringGossipMatrix`,
  `ringGossipMatrix_quadForm`, `ringGossipMatrix_one_sub_quadForm`, `posSemidef_ringGossipMatrix`,
  `spectralGapSq_ringGossipMatrix_pos`, `spectralGapSq_ringGossipMatrix_lt_one`,
  `hasConsensusGap_ringGossipMatrix`.
- **Concrete 16-node ring witness**: `synthShiftA`, `synthShiftB`, `synthInitZ`,
  `synthShiftA_injective`, `synthShiftB_injective`, `sum_synthShiftA`, `sum_synthShiftB`,
  `synthExample_nonvacuous`, `synthExample_adogt`.
-/

public section

namespace Papers.arxiv_2508_21431

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Parametric Quadratic Minimax Family -/

section SyntheticFamily

variable {ι E : Type*}

/-- Local quadratic minimax objective `⟪x, y⟫ + (μ / 2) ‖x - a i‖² - (μ / 2) ‖y - b i‖²`. -/
@[expose] noncomputable def synthObj [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) (a b : ι → E) (i : ι) (x y : E) : ℝ :=
  ⟪x, y⟫_ℝ + (μ / 2) * ‖x - a i‖ ^ 2 - (μ / 2) * ‖y - b i‖ ^ 2

/-- Definitional expansion of `synthObj`. -/
theorem synthObj_def [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) (a b : ι → E) (i : ι) :
    synthObj μ a b i = fun x y ↦ ⟪x, y⟫_ℝ + (μ / 2) * ‖x - a i‖ ^ 2 - (μ / 2) * ‖y - b i‖ ^ 2 :=
  rfl

/-- Pointwise evaluation of `synthObj`. -/
@[simp] theorem synthObj_apply [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) (a b : ι → E) (i : ι) (x y : E) :
    synthObj μ a b i x y = ⟪x, y⟫_ℝ + (μ / 2) * ‖x - a i‖ ^ 2 - (μ / 2) * ‖y - b i‖ ^ 2 :=
  rfl

/-- Primal partial gradient `y + μ • (x - a i)` of `synthObj μ a b i`. -/
@[expose] def synthGradX [AddCommGroup E] [Module ℝ E] (μ : ℝ) (a : ι → E) (i : ι) (x y : E) : E :=
  y + μ • (x - a i)

/-- Definitional expansion of `synthGradX`. -/
theorem synthGradX_def [AddCommGroup E] [Module ℝ E] (μ : ℝ) (a : ι → E) (i : ι) :
    synthGradX μ a i = fun x y ↦ y + μ • (x - a i) :=
  rfl

/-- Pointwise evaluation of `synthGradX`. -/
@[simp] theorem synthGradX_apply [AddCommGroup E] [Module ℝ E]
    (μ : ℝ) (a : ι → E) (i : ι) (x y : E) :
    synthGradX μ a i x y = y + μ • (x - a i) :=
  rfl

/-- Dual partial gradient `x - μ • (y - b i)` of `synthObj μ a b i`. -/
@[expose] def synthGradY [AddCommGroup E] [Module ℝ E] (μ : ℝ) (b : ι → E) (i : ι) (x y : E) : E :=
  x - μ • (y - b i)

/-- Definitional expansion of `synthGradY`. -/
theorem synthGradY_def [AddCommGroup E] [Module ℝ E] (μ : ℝ) (b : ι → E) (i : ι) :
    synthGradY μ b i = fun x y ↦ x - μ • (y - b i) :=
  rfl

/-- Pointwise evaluation of `synthGradY`. -/
@[simp] theorem synthGradY_apply [AddCommGroup E] [Module ℝ E]
    (μ : ℝ) (b : ι → E) (i : ι) (x y : E) :
    synthGradY μ b i x y = x - μ • (y - b i) :=
  rfl

section SyntheticProperties

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasFDerivAt_half_mul_norm_sub_sq (μ : ℝ) (c u : E) :
    HasFDerivAt (fun v : E ↦ (μ / 2) * ‖v - c‖ ^ 2) (innerSL ℝ (μ • (u - c))) u := by
  have hsub : HasFDerivAt (fun v : E ↦ v - c) (ContinuousLinearMap.id ℝ E) u :=
    (hasFDerivAt_id u).sub_const c
  refine (hsub.norm_sq.const_mul (μ / 2)).congr_fderiv ?_
  ext w
  simp only [smul_apply, ContinuousLinearMap.comp_id, innerSL_apply_apply,
    real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma norm_add_smul_sq_le (μ : ℝ) (u v : E) :
    ‖u + μ • v‖ ^ 2 ≤ (1 + μ ^ 2) * (‖v‖ ^ 2 + ‖u‖ ^ 2) := by
  have htri : ‖u + μ • v‖ ≤ ‖u‖ + |μ| * ‖v‖ := by
    calc ‖u + μ • v‖ ≤ ‖u‖ + ‖μ • v‖ := norm_add_le u (μ • v)
      _ = ‖u‖ + |μ| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hsq : ‖u + μ • v‖ ^ 2 ≤ (‖u‖ + |μ| * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (‖u‖ + |μ| * ‖v‖) ^ 2 + (|μ| * ‖u‖ - ‖v‖) ^ 2 =
      (1 + μ ^ 2) * (‖v‖ ^ 2 + ‖u‖ ^ 2) := by
    have habs : |μ| ^ 2 = μ ^ 2 := sq_abs μ
    nlinarith only [habs]
  nlinarith only [hsq, hcs, sq_nonneg (|μ| * ‖u‖ - ‖v‖)]

/-- For any `μ > 0`, every local synthetic objective `synthObj μ a b i` is `μ`-strongly convex in
`x` and `μ`-strongly concave in `y`. -/
theorem isStronglyConvexConcave_synthObj {μ : ℝ} (hμ : 0 < μ) (a b : ι → E) (i : ι) :
    IsStronglyConvexConcave μ (synthObj μ a b i) := by
  rw [isStronglyConvexConcave_iff]
  refine ⟨hμ, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [strongConvexOn_iff_convex]
    have haff : ConvexOn ℝ Set.univ
        (fun x : E ↦ ⟪y - μ • a i, x⟫_ℝ +
          ((μ / 2) * ‖a i‖ ^ 2 - (μ / 2) * ‖y - b i‖ ^ 2)) :=
      ((innerSL ℝ (y - μ • a i)).toLinearMap.convexOn convex_univ).add
        (convexOn_const _ convex_univ)
    convert haff using 1
    ext x
    simp only [synthObj_apply, norm_sub_sq_real, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real]
    rw [real_inner_comm x y, real_inner_comm x (a i)]
    ring
  · rw [strongConcaveOn_iff_convex]
    have haff : ConcaveOn ℝ Set.univ
        (fun y : E ↦ ⟪x + μ • b i, y⟫_ℝ +
          ((μ / 2) * ‖x - a i‖ ^ 2 - (μ / 2) * ‖b i‖ ^ 2)) :=
      ((innerSL ℝ (x + μ • b i)).toLinearMap.concaveOn convex_univ).add
        (concaveOn_const _ convex_univ)
    convert haff using 1
    ext y
    simp only [synthObj_apply, norm_sub_sq_real, inner_add_left, inner_smul_left,
      RCLike.conj_to_real]
    rw [real_inner_comm y (b i)]
    ring

/-- Monotonicity of `HasJointLipschitzGrad` in the smoothness constant `L`. -/
theorem hasJointLipschitzGrad_mono {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {L L' : ℝ} {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (h : HasJointLipschitzGrad L f gx gy) (hLL' : L ≤ L') :
    HasJointLipschitzGrad L' f gx gy := by
  rw [hasJointLipschitzGrad_iff]
  have hLsq : L ^ 2 ≤ L' ^ 2 := pow_le_pow_left₀ h.pos.le hLL' 2
  refine ⟨lt_of_lt_of_le h.pos hLL', h.hasFDerivAt_x, h.hasFDerivAt_y, fun x x' y y' ↦ ?_,
    fun x x' y y' ↦ ?_⟩
  · exact (h.lipschitz_x_sq x x' y y').trans
      (mul_le_mul_of_nonneg_right hLsq (by positivity))
  · exact (h.lipschitz_y_sq x x' y y').trans
      (mul_le_mul_of_nonneg_right hLsq (by positivity))

/-- Every local synthetic objective `synthObj μ a b i` has jointly `√(1 + μ²)`-Lipschitz partial
gradients `synthGradX μ a i` and `synthGradY μ b i`. -/
theorem hasJointLipschitzGrad_synthObj (μ : ℝ) (a b : ι → E) (i : ι) :
    HasJointLipschitzGrad (Real.sqrt (1 + μ ^ 2)) (synthObj μ a b i)
      (synthGradX μ a i) (synthGradY μ b i) := by
  rw [hasJointLipschitzGrad_iff]
  have h1μ : 0 < 1 + μ ^ 2 := by positivity
  refine ⟨Real.sqrt_pos.mpr h1μ, fun x y ↦ ?_, fun x y ↦ ?_, fun x x' y y' ↦ ?_,
    fun x x' y y' ↦ ?_⟩
  · have hlin : HasFDerivAt (fun x' : E ↦ ⟪x', y⟫_ℝ) (innerSL ℝ y) x := by
      have heq : (fun x' : E ↦ ⟪x', y⟫_ℝ) = ⇑(innerSL ℝ y) := by
        funext x'; simp [innerSL_apply_apply, real_inner_comm]
      rw [heq]
      exact (innerSL ℝ y).hasFDerivAt
    refine (((hlin.add (hasFDerivAt_half_mul_norm_sub_sq μ (a i) x)).sub
      (hasFDerivAt_const _ x)).congr_fderiv ?_)
    ext w; simp [synthGradX_apply]
  · have hlin : HasFDerivAt (fun y' : E ↦ ⟪x, y'⟫_ℝ) (innerSL ℝ x) y :=
      (innerSL ℝ x).hasFDerivAt
    refine (((hlin.add (hasFDerivAt_const _ y)).sub
      (hasFDerivAt_half_mul_norm_sub_sq μ (b i) y)).congr_fderiv ?_)
    ext w; simp [synthGradY_apply]
  · rw [Real.sq_sqrt h1μ.le]
    have hdiff : synthGradX μ a i x y - synthGradX μ a i x' y' = (y - y') + μ • (x - x') := by
      simp only [synthGradX_apply]; module
    rw [hdiff]
    exact norm_add_smul_sq_le μ (y - y') (x - x')
  · rw [Real.sq_sqrt h1μ.le]
    have hdiff : synthGradY μ b i x y - synthGradY μ b i x' y' = (x - x') + (-μ) • (y - y') := by
      simp only [synthGradY_apply]; module
    rw [hdiff]
    simpa only [neg_sq, add_comm (‖y - y'‖ ^ 2)] using norm_add_smul_sq_le (-μ) (x - x') (y - y')

/-- Clean rational smoothness upper bound `L = 1 + μ` for `synthObj μ a b i` when `0 ≤ μ`. -/
theorem hasJointLipschitzGrad_synthObj_one_add {μ : ℝ} (hμ : 0 ≤ μ) (a b : ι → E) (i : ι) :
    HasJointLipschitzGrad (1 + μ) (synthObj μ a b i) (synthGradX μ a i) (synthGradY μ b i) := by
  refine hasJointLipschitzGrad_mono (hasJointLipschitzGrad_synthObj μ a b i) ?_
  rw [Real.sqrt_le_iff]
  exact ⟨by linarith, by nlinarith⟩

/-- For `μ ≠ 0` on a nonempty finite network, the average saddle gradient vanishes at `0` if and
only if the primal and dual node shifts both sum to `0`. -/
theorem avgSaddleGrad_synthObj_zero_iff [Fintype ι] [Nonempty ι] {μ : ℝ} (hμ : μ ≠ 0)
    (a b : ι → E) :
    avgSaddleGrad (synthGradX μ a) (synthGradY μ b) 0 = 0 ↔
      (∑ i, a i = 0) ∧ (∑ i, b i = 0) := by
  have hcard : (Fintype.card ι : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hgx : avgGradX (synthGradX μ a) 0 0 = -((Fintype.card ι : ℝ)⁻¹ * μ) • ∑ i, a i := by
    rw [avgGradX_apply]
    simp only [synthGradX_apply, zero_add, zero_sub, smul_neg, Finset.sum_neg_distrib,
      ← Finset.smul_sum, neg_smul, smul_smul]
  have hgy : avgGradY (synthGradY μ b) 0 0 = ((Fintype.card ι : ℝ)⁻¹ * μ) • ∑ i, b i := by
    rw [avgGradY_apply]
    simp only [synthGradY_apply, zero_sub, smul_neg, neg_neg, ← Finset.smul_sum, smul_smul]
  have hzero : avgSaddleGrad (synthGradX μ a) (synthGradY μ b) 0 = 0 ↔
      avgGradX (synthGradX μ a) 0 0 = 0 ∧ avgGradY (synthGradY μ b) 0 0 = 0 := by
    rw [avgSaddleGrad_apply, saddleGrad_apply]
    constructor
    · intro h
      have hp : (avgGradX (synthGradX μ a) 0 0, -avgGradY (synthGradY μ b) 0 0) = (0, 0) := by
        simpa using congrArg WithLp.ofLp h
      exact ⟨congrArg Prod.fst hp, neg_eq_zero.mp (congrArg Prod.snd hp)⟩
    · rintro ⟨hx, hy⟩
      exact (WithLp.ofLp_injective 2).eq_iff.mp <| by
        rw [WithLp.ofLp_toLp, WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero, hx, hy, neg_zero]
        rfl
  rw [hzero, hgx, hgy, neg_smul, neg_eq_zero, smul_eq_zero, smul_eq_zero]
  have hc : (Fintype.card ι : ℝ)⁻¹ * μ ≠ 0 := mul_ne_zero hcard hμ
  simp [hc]

/-- For `μ > 0` on a nonempty finite network, `(0, 0)` is a saddle point of the averaged synthetic
objective if and only if the primal and dual node shifts both sum to `0`. -/
theorem isSaddlePointOn_avgObj_synthObj_zero_iff [Fintype ι] [Nonempty ι] {μ : ℝ} (hμ : 0 < μ)
    (a b : ι → E) :
    IsSaddlePointOn Set.univ Set.univ (avgObj (synthObj μ a b)) 0 0 ↔
      (∑ i, a i = 0) ∧ (∑ i, b i = 0) := by
  have hSC := isStronglyConvexConcave_avgObj (fun i ↦ isStronglyConvexConcave_synthObj hμ a b i)
  have hLip := hasJointLipschitzGrad_avgObj (fun i ↦ hasJointLipschitzGrad_synthObj μ a b i)
  have hiff := isSaddlePointOn_iff_saddleGrad_eq_zero hSC hLip 0 0
  have h0 : (WithLp.toLp 2 ((0 : E), (0 : E)) : JointSpace E E) = 0 := rfl
  rw [hiff, h0, ← avgSaddleGrad_apply, avgSaddleGrad_synthObj_zero_iff hμ.ne']

/-- When `μ > 0` and the shifts sum to `0`, `(0, 0)` is the unique global saddle point of the
averaged synthetic objective. -/
theorem isSaddlePointOn_avgObj_synthObj_iff_eq_zero [Fintype ι] [Nonempty ι] {μ : ℝ} (hμ : 0 < μ)
    {a b : ι → E} (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) (x y : E) :
    IsSaddlePointOn Set.univ Set.univ (avgObj (synthObj μ a b)) x y ↔ x = 0 ∧ y = 0 := by
  have hSC := isStronglyConvexConcave_avgObj (fun i ↦ isStronglyConvexConcave_synthObj hμ a b i)
  have hLip := hasJointLipschitzGrad_avgObj (fun i ↦ hasJointLipschitzGrad_synthObj μ a b i)
  have hmono := isStronglyMonotone_saddleGrad hSC hLip
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff] at hmono
  constructor
  · intro hsp
    have h0 : saddleGrad (avgGradX (synthGradX μ a)) (avgGradY (synthGradY μ b))
        (WithLp.toLp 2 (x, y)) = 0 :=
      (isSaddlePointOn_iff_saddleGrad_eq_zero hSC hLip x y).mp hsp
    have h0' : saddleGrad (avgGradX (synthGradX μ a)) (avgGradY (synthGradY μ b)) 0 = 0 := by
      rw [← avgSaddleGrad_apply]
      exact (avgSaddleGrad_synthObj_zero_iff hμ.ne' a b).mpr ⟨ha, hb⟩
    have hle := hmono (WithLp.toLp 2 (x, y)) (Set.mem_univ _) 0 (Set.mem_univ _)
    rw [h0, h0', sub_self, inner_zero_left, sub_zero] at hle
    have hnorm : ‖(WithLp.toLp 2 (x, y) : JointSpace E E)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(WithLp.toLp 2 (x, y) : JointSpace E E)‖]
    have hz : (WithLp.toLp 2 (x, y) : JointSpace E E) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hp : (x, y) = (0, 0) := congrArg WithLp.ofLp hz
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  · rintro ⟨rfl, rfl⟩
    exact (isSaddlePointOn_avgObj_synthObj_zero_iff hμ a b).mpr ⟨ha, hb⟩

end SyntheticProperties

end SyntheticFamily

/-! ### 2. Undirected Lazy Ring Gossip Matrix on `Fin n` -/

section RingGraph

/-- Lazy symmetric undirected ring gossip matrix on `Fin n`, placing weight `1 / 2` on the
diagonal and `1 / 4` on each immediate cycle neighbor `i ± 1`. -/
@[expose] noncomputable def ringGossipMatrix (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (1 / 2 : ℝ)
    else if j = i + 1 ∨ j = i - 1 then (1 / 4 : ℝ)
    else 0

/-- Definitional expansion of `ringGossipMatrix`. -/
theorem ringGossipMatrix_def (n : ℕ) [NeZero n] :
    ringGossipMatrix n =
      Matrix.of fun i j ↦
        if i = j then (1 / 2 : ℝ)
        else if j = i + 1 ∨ j = i - 1 then (1 / 4 : ℝ)
        else 0 :=
  rfl

/-- Entrywise formula for `ringGossipMatrix`. -/
@[simp] theorem ringGossipMatrix_apply (n : ℕ) [NeZero n] (i j : Fin n) :
    ringGossipMatrix n i j =
      if i = j then (1 / 2 : ℝ)
      else if j = i + 1 ∨ j = i - 1 then (1 / 4 : ℝ)
      else 0 :=
  rfl

/-- `ringGossipMatrix n` vanishes outside the self-loop and immediate ring neighbors `i ± 1`. -/
theorem ringGossipMatrix_eq_zero_of_not_adj {n : ℕ} [NeZero n] {i j : Fin n}
    (hij : i ≠ j) (h1 : j ≠ i + 1) (h2 : j ≠ i - 1) :
    ringGossipMatrix n i j = 0 := by
  simp [ringGossipMatrix_apply, hij, h1, h2]

private lemma fin_one_ne_zero_of_three_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (1 : Fin n) ≠ 0 := by
  rw [ne_eq, Fin.one_eq_zero_iff]; omega

private lemma fin_two_ne_zero_of_three_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (2 : Fin n) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  have h2 : (2 : Fin n).val = 2 := by
    change 2 % n = 2
    exact Nat.mod_eq_of_lt (by omega)
  rw [h2, Fin.val_zero] at hv
  omega

private lemma fin_neighbors_distinct {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i ≠ i + 1 ∧ i ≠ i - 1 ∧ i + 1 ≠ i - 1 := by
  have h1 := fin_one_ne_zero_of_three_le hn
  have h2 := fin_two_ne_zero_of_three_le hn
  refine ⟨fun h ↦ h1 ?_, fun h ↦ h1 ?_, fun h ↦ h2 ?_⟩
  · exact add_left_cancel (a := i) (by rw [← h, add_zero])
  · exact add_left_cancel (a := i) (by
      calc i + 1 = (i - 1) + 1 := by rw [← h]
        _ = i + 0 := by abel)
  · have h' : (1 : Fin n) + 1 = 0 := add_left_cancel (a := i) (by
      calc i + (1 + 1) = (i + 1) + 1 := by abel
        _ = (i - 1) + 1 := by rw [h]
        _ = i + 0 := by abel)
    have h11 : (1 : Fin n) + 1 = 2 := by
      apply Fin.ext
      change (1 % n + 1 % n) % n = 2 % n
      rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
    rwa [h11] at h'

/-- `ringGossipMatrix n` is symmetric for every positive `n`. -/
theorem isSymm_ringGossipMatrix (n : ℕ) [NeZero n] : (ringGossipMatrix n).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, ringGossipMatrix_apply]
  have hadj : (i = j + 1 ∨ i = j - 1) ↔ (j = i + 1 ∨ j = i - 1) := by
    constructor <;> rintro (h | h)
    · right; rw [h]; abel
    · left; rw [h]; abel
    · right; rw [h]; abel
    · left; rw [h]; abel
  by_cases h1 : i = j
  · simp [h1]
  · have h1' : j ≠ i := Ne.symm h1
    simp [h1, h1', hadj]

/-- Explicit matrix-vector action of `ringGossipMatrix n` for `n ≥ 3`. -/
theorem ringGossipMatrix_mulVec_apply {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n → ℝ)
    (i : Fin n) :
    (ringGossipMatrix n *ᵥ v) i =
      (1 / 2 : ℝ) * v i + (1 / 4 : ℝ) * v (i + 1) + (1 / 4 : ℝ) * v (i - 1) := by
  obtain ⟨h01, h02, h12⟩ := fin_neighbors_distinct hn i
  have hsupp : ∀ j ∈ (Finset.univ : Finset (Fin n)), j ∉ ({i, i + 1, i - 1} : Finset (Fin n)) →
      ringGossipMatrix n i j * v j = 0 := by
    intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    obtain ⟨hj0, hj1, hj2⟩ := hj
    have h0' : i ≠ j := Ne.symm hj0
    simp [ringGossipMatrix_apply, h0', hj1, hj2]
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ {i, i + 1, i - 1}) hsupp]
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton]
  simp only [ringGossipMatrix_apply, ite_true, h01, h02, ite_false, true_or, or_true]
  ring

/-- For `n ≥ 3`, `ringGossipMatrix n` is doubly stochastic. -/
theorem ringGossipMatrix_mem_doublyStochastic {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ringGossipMatrix n ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  have hrow : ∀ i : Fin n, ∑ j : Fin n, ringGossipMatrix n i j = 1 := by
    intro i
    have h := ringGossipMatrix_mulVec_apply hn (fun _ ↦ (1 : ℝ)) i
    rw [Matrix.mulVec, dotProduct] at h
    simp only [mul_one] at h
    linarith
  refine ⟨fun i j ↦ ?_, hrow, fun j ↦ ?_⟩
  · simp only [ringGossipMatrix_apply]; split_ifs <;> norm_num
  · have hsym := isSymm_ringGossipMatrix n
    have heq : ∀ i : Fin n, ringGossipMatrix n i j = ringGossipMatrix n j i :=
      fun i ↦ congrFun (congrFun hsym.eq j) i
    simpa only [heq] using hrow j

/-- For `n ≥ 3`, `ringGossipMatrix n` is a balanced consensus matrix. -/
theorem isBalancedConsensus_ringGossipMatrix {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (ringGossipMatrix n).IsBalancedConsensus :=
  Matrix.IsBalancedConsensus.of_mem_doublyStochastic (ringGossipMatrix_mem_doublyStochastic hn)

/-- Sum-of-squares identity `vᵀ W v = (1 / 4) ∑_i (v_i + v_{i+1})²` for the lazy ring matrix. -/
theorem ringGossipMatrix_quadForm {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n → ℝ) :
    v ⬝ᵥ (ringGossipMatrix n *ᵥ v) = (1 / 4 : ℝ) * ∑ i : Fin n, (v i + v (i + 1)) ^ 2 := by
  have hshift_sq : ∑ i : Fin n, v (i + 1) ^ 2 = ∑ i : Fin n, v i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun j ↦ v j ^ 2)
  have hshift_prod : ∑ i : Fin n, v i * v (i - 1) = ∑ i : Fin n, v i * v (i + 1) := by
    have h := Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun j ↦ v j * v (j - 1))
    simp only [Equiv.coe_addRight, add_sub_cancel_right] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hlhs : v ⬝ᵥ (ringGossipMatrix n *ᵥ v) =
      (1 / 2 : ℝ) * ∑ i : Fin n, v i ^ 2 + (1 / 2 : ℝ) * ∑ i : Fin n, v i * v (i + 1) := by
    simp only [dotProduct, ringGossipMatrix_mulVec_apply hn]
    have hexp : ∀ i : Fin n,
        v i * ((1 / 2 : ℝ) * v i + (1 / 4 : ℝ) * v (i + 1) + (1 / 4 : ℝ) * v (i - 1)) =
          (1 / 2 : ℝ) * v i ^ 2 + (1 / 4 : ℝ) * (v i * v (i + 1)) +
            (1 / 4 : ℝ) * (v i * v (i - 1)) := fun i ↦ by ring
    simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hshift_prod]
    ring
  have hrhs : (1 / 4 : ℝ) * ∑ i : Fin n, (v i + v (i + 1)) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin n, v i ^ 2 + (1 / 2 : ℝ) * ∑ i : Fin n, v i * v (i + 1) := by
    have hexp : ∀ i : Fin n, (v i + v (i + 1)) ^ 2 =
        v i ^ 2 + 2 * (v i * v (i + 1)) + v (i + 1) ^ 2 := fun i ↦ by ring
    simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hshift_sq]
    ring
  linarith

/-- Dirichlet-energy identity `vᵀ v - vᵀ W v = (1 / 4) ∑_i (v_i - v_{i+1})²` for the lazy ring
matrix. -/
theorem ringGossipMatrix_one_sub_quadForm {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n → ℝ) :
    v ⬝ᵥ v - v ⬝ᵥ (ringGossipMatrix n *ᵥ v) =
      (1 / 4 : ℝ) * ∑ i : Fin n, (v i - v (i + 1)) ^ 2 := by
  have hshift_sq : ∑ i : Fin n, v (i + 1) ^ 2 = ∑ i : Fin n, v i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun j ↦ v j ^ 2)
  have hvv : v ⬝ᵥ v = ∑ i : Fin n, v i ^ 2 := by simp only [dotProduct, sq]
  rw [ringGossipMatrix_quadForm hn, hvv]
  have hcomb : ∀ i : Fin n,
      (v i + v (i + 1)) ^ 2 + (v i - v (i + 1)) ^ 2 = 2 * v i ^ 2 + 2 * v (i + 1) ^ 2 :=
    fun i ↦ by ring
  have hsum : (∑ i : Fin n, (v i + v (i + 1)) ^ 2) + (∑ i : Fin n, (v i - v (i + 1)) ^ 2) =
      4 * ∑ i : Fin n, v i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    simp only [hcomb, Finset.sum_add_distrib, ← Finset.mul_sum, hshift_sq]
    ring
  linarith

/-- For `n ≥ 3`, `ringGossipMatrix n` is positive semidefinite. -/
theorem posSemidef_ringGossipMatrix {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (ringGossipMatrix n).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_ringGossipMatrix n), fun v ↦ ?_⟩
  simp only [star_trivial]
  rw [ringGossipMatrix_quadForm hn]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- For `n ≥ 3`, `ringGossipMatrix n` differs from `Matrix.completeConsensus (Fin n)` and therefore
has strictly positive squared spectral mixing rate. -/
theorem spectralGapSq_ringGossipMatrix_pos {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    0 < spectralGapSq (ringGossipMatrix n) := by
  rw [spectralGapSq_def]
  refine sq_pos_of_ne_zero ?_
  intro hnorm
  have hclm : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (ringGossipMatrix n - Matrix.completeConsensus (Fin n)) = 0 := norm_eq_zero.mp hnorm
  let e0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single (0 : Fin n) (1 : ℝ))
  have hact := congrArg
    (fun f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ WithLp.ofLp (f e0) 0) hclm
  simp only [zero_apply, PiLp.zero_apply, Matrix.ofLp_toEuclideanCLM, e0,
    Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.sub_apply,
    ringGossipMatrix_apply, ite_true, Matrix.completeConsensus_apply, Fintype.card_fin] at hact
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hinv : (n : ℝ)⁻¹ ≤ (1 / 3 : ℝ) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hn_ge
  linarith

private lemma fin_const_of_succ_eq {n : ℕ} [NeZero n] {v : Fin n → ℝ}
    (hstep : ∀ i : Fin n, v i = v (i + 1)) (i : Fin n) : v i = v 0 := by
  have hnat : ∀ k : ℕ, (hk : k < n) → v ⟨k, hk⟩ = v 0 := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have hlt : k < n := by omega
      have hsucc : (⟨k, hlt⟩ : Fin n) + 1 = ⟨k + 1, hk⟩ := by
        apply Fin.ext
        change (k + 1 % n) % n = k + 1
        have h1 : 1 < n := by omega
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hk]
      rw [← hsucc, ← hstep ⟨k, hlt⟩, ih hlt]
  exact hnat i.val i.isLt

/-- For `n ≥ 3`, every eigenvalue of `ringGossipMatrix n - completeConsensus (Fin n)` lies in
`[0, 1)`, hence `spectralGapSq (ringGossipMatrix n) < 1`. -/
theorem spectralGapSq_ringGossipMatrix_lt_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    spectralGapSq (ringGossipMatrix n) < 1 := by
  set W := ringGossipMatrix n
  set J := Matrix.completeConsensus (Fin n)
  set A := W - J
  have hW : W.IsBalancedConsensus := isBalancedConsensus_ringGossipMatrix hn
  have hPSD : W.PosSemidef := posSemidef_ringGossipMatrix hn
  have hA : A.IsHermitian := hPSD.isHermitian.sub Matrix.isHermitian_completeConsensus
  have heig_nn : ∀ k : Fin n, 0 ≤ hA.eigenvalues k := fun k ↦
    Matrix.eigenvalue_nonneg_of_posSemidef_sub_completeConsensus hW hPSD k
  have heig_lt : ∀ k : Fin n, hA.eigenvalues k < 1 := by
    intro k
    set v : Fin n → ℝ := ⇑(hA.eigenvectorBasis k)
    have hvv : v ⬝ᵥ v = 1 := by
      have h1 : ‖hA.eigenvectorBasis k‖ ^ 2 = 1 := by
        rw [hA.eigenvectorBasis.orthonormal.1 k, one_pow]
      rw [PiLp.norm_sq_eq_of_L2] at h1
      simpa [v, dotProduct, sq] using h1
    have hAv : A *ᵥ v = hA.eigenvalues k • v := hA.mulVec_eigenvectorBasis k
    have hJv_quad : v ⬝ᵥ (J *ᵥ v) = (n : ℝ)⁻¹ * (∑ i : Fin n, v i) ^ 2 := by
      simp only [dotProduct, J, Matrix.completeConsensus_mulVec_apply, Fintype.card_fin,
        ← Finset.sum_mul, sq]
      ring
    have hdiff : 1 - hA.eigenvalues k =
        (1 / 4 : ℝ) * ∑ i : Fin n, (v i - v (i + 1)) ^ 2 +
          (n : ℝ)⁻¹ * (∑ i : Fin n, v i) ^ 2 := by
      have hquad : hA.eigenvalues k = v ⬝ᵥ (W *ᵥ v) - v ⬝ᵥ (J *ᵥ v) := by
        calc hA.eigenvalues k = hA.eigenvalues k * (v ⬝ᵥ v) := by rw [hvv, mul_one]
          _ = v ⬝ᵥ (hA.eigenvalues k • v) := by rw [dotProduct_smul, smul_eq_mul]
          _ = v ⬝ᵥ (A *ᵥ v) := by rw [hAv]
          _ = v ⬝ᵥ (W *ᵥ v - J *ᵥ v) := by dsimp [A]; rw [Matrix.sub_mulVec]
          _ = v ⬝ᵥ (W *ᵥ v) - v ⬝ᵥ (J *ᵥ v) := dotProduct_sub _ _ _
      have hdir := ringGossipMatrix_one_sub_quadForm hn v
      rw [hvv] at hdir
      linarith [hquad, hdir, hJv_quad]
    have hdir_nn : 0 ≤ (1 / 4 : ℝ) * ∑ i : Fin n, (v i - v (i + 1)) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have havg_nn : 0 ≤ (n : ℝ)⁻¹ * (∑ i : Fin n, v i) ^ 2 := by positivity
    by_contra hge
    push Not at hge
    have hdir_zero : ∑ i : Fin n, (v i - v (i + 1)) ^ 2 = 0 := by linarith
    have havg_zero : (n : ℝ)⁻¹ * (∑ i : Fin n, v i) ^ 2 = 0 := by linarith
    have hstep : ∀ i : Fin n, v i = v (i + 1) := by
      intro i
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (v j - v (j + 1)))).mp
        hdir_zero i (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hconst : ∀ i : Fin n, v i = v 0 := fin_const_of_succ_eq hstep
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsum0 : ∑ i : Fin n, v i = 0 := by
      have hsq : (∑ i : Fin n, v i) ^ 2 = 0 :=
        (mul_eq_zero.mp havg_zero).resolve_left (inv_ne_zero hn_pos.ne')
      exact sq_eq_zero_iff.mp hsq
    have hv0 : v 0 = 0 := by
      have hsum_eq : ∑ i : Fin n, v i = (n : ℝ) * v 0 := by
        simp [hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq] at hsum0
      exact (mul_eq_zero.mp hsum0).resolve_left hn_pos.ne'
    have hv_zero : ∀ i : Fin n, v i = 0 := fun i ↦ (hconst i).trans hv0
    have hvv0 : v ⬝ᵥ v = 0 := by simp [dotProduct, hv_zero]
    linarith
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦ hA.eigenvalues k)
  have hM0 : 0 ≤ M := (heig_nn 0).trans (Finset.le_sup' (fun k : Fin n ↦ hA.eigenvalues k)
    (Finset.mem_univ 0))
  have hM1 : M < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ heig_lt k
  have hnorm_le : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ ≤ M := by
    simpa only [Polynomial.aeval_X] using
      Matrix.l2OpNorm_aeval_le_of_isHermitian hA (P := Polynomial.X) hM0 fun k ↦ by
        rw [Polynomial.eval_X, abs_of_nonneg (heig_nn k)]
        exact Finset.le_sup' (fun j : Fin n ↦ hA.eigenvalues j) (Finset.mem_univ k)
  rw [spectralGapSq_def]
  have hsq_le : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  nlinarith only [hsq_le, hM0, hM1]

/-- For `n ≥ 3`, `ringGossipMatrix n` satisfies the standing consensus-gap hypothesis
`HasConsensusGap`. -/
theorem hasConsensusGap_ringGossipMatrix {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    HasConsensusGap (ringGossipMatrix n) :=
  hasConsensusGap_iff.mpr
    ⟨ringGossipMatrix_mem_doublyStochastic hn, spectralGapSq_ringGossipMatrix_lt_one hn⟩

end RingGraph

/-! ### 3. Concrete 16-Node Ring Witness and Joint Non-Vacuity -/

section ConcreteWitness

/-- Explicit pairwise-distinct primal shift vectors `a_i ∈ ℝ²` for the 16-node synthetic minimax
instance, satisfying `∑ i, synthShiftA i = 0`. -/
@[expose] noncomputable def synthShiftA (i : Fin 16) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * (i.val : ℝ) - 15, (-1 : ℝ) ^ i.val]

/-- Definitional expansion of `synthShiftA`. -/
theorem synthShiftA_def :
    synthShiftA = fun i : Fin 16 ↦ WithLp.toLp 2 ![2 * (i.val : ℝ) - 15, (-1 : ℝ) ^ i.val] :=
  rfl

/-- Pointwise evaluation of `synthShiftA`. -/
@[simp] theorem synthShiftA_apply (i : Fin 16) :
    synthShiftA i = WithLp.toLp 2 ![2 * (i.val : ℝ) - 15, (-1 : ℝ) ^ i.val] :=
  rfl

/-- Explicit pairwise-distinct dual shift vectors `b_i ∈ ℝ²` for the 16-node synthetic minimax
instance, satisfying `∑ i, synthShiftB i = 0`. -/
@[expose] noncomputable def synthShiftB (i : Fin 16) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(-1 : ℝ) ^ i.val, 15 - 2 * (i.val : ℝ)]

/-- Definitional expansion of `synthShiftB`. -/
theorem synthShiftB_def :
    synthShiftB = fun i : Fin 16 ↦ WithLp.toLp 2 ![(-1 : ℝ) ^ i.val, 15 - 2 * (i.val : ℝ)] :=
  rfl

/-- Pointwise evaluation of `synthShiftB`. -/
@[simp] theorem synthShiftB_apply (i : Fin 16) :
    synthShiftB i = WithLp.toLp 2 ![(-1 : ℝ) ^ i.val, 15 - 2 * (i.val : ℝ)] :=
  rfl

/-- Explicit non-consensus initial joint iterate on `Fin 16` with nonzero average optimality gap
relative to the unique saddle point `0`. -/
@[expose] noncomputable def synthInitZ :
    PiLp 2 fun _ : Fin 16 ↦
      JointSpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 fun i : Fin 16 ↦
    WithLp.toLp 2
      (WithLp.toLp 2 ![1, (-1 : ℝ) ^ i.val], WithLp.toLp 2 ![(-1 : ℝ) ^ i.val, 1])

/-- Definitional expansion of `synthInitZ`. -/
theorem synthInitZ_def :
    synthInitZ =
      WithLp.toLp 2 fun i : Fin 16 ↦
        WithLp.toLp 2
          (WithLp.toLp 2 ![1, (-1 : ℝ) ^ i.val], WithLp.toLp 2 ![(-1 : ℝ) ^ i.val, 1]) :=
  rfl

/-- Nodewise evaluation of `synthInitZ`. -/
@[simp] theorem synthInitZ_apply (i : Fin 16) :
    synthInitZ i =
      WithLp.toLp 2
        (WithLp.toLp 2 ![1, (-1 : ℝ) ^ i.val], WithLp.toLp 2 ![(-1 : ℝ) ^ i.val, 1]) :=
  rfl

/-- All 16 primal shift vectors `synthShiftA i` are pairwise distinct. -/
theorem synthShiftA_injective : Function.Injective synthShiftA := by
  intro i j h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp only [synthShiftA_apply, PiLp.toLp_apply, Matrix.cons_val_zero] at h0
  have hval : (i.val : ℝ) = (j.val : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective hval)

/-- All 16 dual shift vectors `synthShiftB i` are pairwise distinct. -/
theorem synthShiftB_injective : Function.Injective synthShiftB := by
  intro i j h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simp only [synthShiftB_apply, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  have hval : (i.val : ℝ) = (j.val : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective hval)

private lemma sum_fin16_linear : ∑ i : Fin 16, (2 * (i.val : ℝ) - 15) = 0 := by
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Fin.sum_univ_zero]
  norm_num

private lemma sum_fin16_alt : ∑ i : Fin 16, (-1 : ℝ) ^ i.val = 0 := by
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Fin.sum_univ_zero]
  norm_num

/-- The 16 primal shift vectors sum to zero. -/
theorem sum_synthShiftA : ∑ i : Fin 16, synthShiftA i = 0 := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply]
  fin_cases j
  · simpa [synthShiftA_apply] using sum_fin16_linear
  · simpa [synthShiftA_apply] using sum_fin16_alt

/-- The 16 dual shift vectors sum to zero. -/
theorem sum_synthShiftB : ∑ i : Fin 16, synthShiftB i = 0 := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply]
  fin_cases j
  · simpa [synthShiftB_apply] using sum_fin16_alt
  · have hneg : ∑ i : Fin 16, (15 - 2 * (i.val : ℝ)) =
        -(∑ i : Fin 16, (2 * (i.val : ℝ) - 15)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simpa [synthShiftB_apply, hneg] using congrArg Neg.neg sum_fin16_linear

private lemma nodeAvg_synthInitZ_ne_zero : nodeAvg synthInitZ ≠ 0 := by
  intro h
  have hcoord := congrArg
    (fun z : JointSpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ↦
      (WithLp.ofLp z).1 0) h
  rw [nodeAvg_def] at hcoord
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Prod.smul_fst, Prod.fst_sum, PiLp.smul_apply,
    Finset.sum_apply, synthInitZ_apply, Matrix.cons_val_zero, WithLp.ofLp_zero, Prod.fst_zero,
    PiLp.zero_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    smul_eq_mul] at hcoord
  norm_num at hcoord

/-- Joint intended-domain non-vacuity witness on the 16-node undirected ring graph over
`EuclideanSpace ℝ (Fin 2)` with `μ = 1 / 10`, `L = 11 / 10`, and pairwise-distinct zero-sum node
shifts `synthShiftA`, `synthShiftB`. Simultaneously instantiates all standing assumptions,
`existsUnique_saddlePoint`, gradient heterogeneity, `thm_dogt` with strictly positive initial
Lyapunov potential, `rem_iter_complexity_dogt`, and PSD Liu–Morse accelerated gossip contraction
`Matrix.l2OpNorm_sq_liuMorseMatrix_sub_completeConsensus_le_half`. -/
theorem synthExample_nonvacuous :
    let W := ringGossipMatrix 16
    let μ : ℝ := 1 / 10
    let L : ℝ := 11 / 10
    let f := synthObj μ synthShiftA synthShiftB
    let gx := synthGradX μ synthShiftA
    let gy := synthGradY μ synthShiftB
    let γ := dogtMaxStepsize W μ L
    (∀ i, IsStronglyConvexConcave μ (f i)) ∧
      (∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i)) ∧
      (HasConsensusGap W ∧ W.PosSemidef ∧ W.IsSymm) ∧
      (IsSaddlePointOn Set.univ Set.univ (avgObj f) 0 0 ∧
        avgSaddleGrad gx gy 0 = 0 ∧
        ∃! zStar : JointSpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
          IsSaddlePointOn Set.univ Set.univ (avgObj f)
              (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2 ∧
            avgSaddleGrad gx gy zStar = 0) ∧
      (gx 0 0 0 ≠ gx 1 0 0 ∧ gy 0 0 0 ≠ gy 1 0 0) ∧
      (0 < γ ∧ 0 < dogtContractionRate W μ γ ∧
        0 < dogtLyapunov W gx gy μ L γ synthInitZ 0 0 ∧
        (∀ k : ℕ,
          dogtLyapunov W gx gy μ L γ synthInitZ 0 k ≤
            (1 - dogtContractionRate W μ γ) ^ k *
              dogtLyapunov W gx gy μ L γ synthInitZ 0 0) ∧
        (∀ ε : ℝ, 0 < ε → ∀ k : ℕ,
          Real.log (dogtLyapunov W gx gy μ L γ synthInitZ 0 0 / ε) /
              dogtContractionRate W μ γ ≤ (k : ℝ) →
            dogtLyapunov W gx gy μ L γ synthInitZ 0 k ≤ ε)) ∧
      (∃ T : ℕ, 0 < T ∧
        ‖Matrix.toEuclideanCLM (n := Fin 16) (𝕜 := ℝ)
          (Matrix.liuMorseMatrix W (Polynomial.chebyshevGossipMomentum (spectralGapSq W)) T -
            Matrix.completeConsensus (Fin 16))‖ ^ 2 ≤ 1 / 2) := by
  dsimp only
  set W := ringGossipMatrix 16
  set μ : ℝ := 1 / 10
  set L : ℝ := 11 / 10
  set f := synthObj μ synthShiftA synthShiftB
  set gx := synthGradX μ synthShiftA
  set gy := synthGradY μ synthShiftB
  set γ := dogtMaxStepsize W μ L
  have h16 : (3 : ℕ) ≤ 16 := by decide
  have hμ : 0 < μ := by positivity
  have hL : 0 < L := by positivity
  have hSC : ∀ i, IsStronglyConvexConcave μ (f i) :=
    fun i ↦ isStronglyConvexConcave_synthObj hμ synthShiftA synthShiftB i
  have hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i) := by
    intro i
    simpa only [show (1 : ℝ) + μ = L by norm_num [μ, L]] using
      hasJointLipschitzGrad_synthObj_one_add hμ.le synthShiftA synthShiftB i
  have hGap : HasConsensusGap W := hasConsensusGap_ringGossipMatrix h16
  have hW : W.IsBalancedConsensus := hGap.isBalancedConsensus
  have hρ : spectralGapSq W < 1 := hGap.spectralGapSq_lt_one
  have hPSD : W.PosSemidef := posSemidef_ringGossipMatrix h16
  have hSym : W.IsSymm := isSymm_ringGossipMatrix 16
  have hzero : avgSaddleGrad gx gy 0 = 0 :=
    (avgSaddleGrad_synthObj_zero_iff hμ.ne' synthShiftA synthShiftB).mpr
      ⟨sum_synthShiftA, sum_synthShiftB⟩
  have hsp : IsSaddlePointOn Set.univ Set.univ (avgObj f) 0 0 :=
    (isSaddlePointOn_avgObj_synthObj_zero_iff hμ synthShiftA synthShiftB).mpr
      ⟨sum_synthShiftA, sum_synthShiftB⟩
  have huniq := existsUnique_saddlePoint hSC hLip
  have hhetX : gx 0 0 0 ≠ gx 1 0 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [gx, synthGradX_apply, synthShiftA_apply, zero_add, zero_sub, smul_neg,
      PiLp.neg_apply, PiLp.smul_apply, Matrix.cons_val_zero, Fin.val_zero,
      Fin.val_one, smul_eq_mul, μ] at h0
    norm_num at h0
  have hhetY : gy 0 0 0 ≠ gy 1 0 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [gy, synthGradY_apply, synthShiftB_apply, zero_sub, smul_neg, neg_neg,
      PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.val_zero,
      Fin.val_one, smul_eq_mul, μ] at h1
    norm_num at h1
  have hγ : 0 < γ := dogtMaxStepsize_pos hρ hμ hL
  have hstep : IsValidDOGTStepsize W μ L γ := isValidDOGTStepsize_dogtMaxStepsize hρ hμ hL
  have hrate : 0 < dogtContractionRate W μ γ := dogtContractionRate_pos hρ hμ hγ
  have hlyap0 : 0 < dogtLyapunov W gx gy μ L γ synthInitZ 0 0 := by
    have hxi_pos : 0 < ‖xiGap W gx gy γ synthInitZ 0 0‖ ^ 2 := by
      rw [xiGap_zero, sub_zero]
      exact sq_pos_of_pos (norm_pos_iff.mpr nodeAvg_synthInitZ_ne_zero)
    exact lt_of_lt_of_le hxi_pos (norm_xiGap_sq_le_dogtLyapunov hρ hμ hγ synthInitZ 0 0)
  have hdogt : ∀ k : ℕ,
      dogtLyapunov W gx gy μ L γ synthInitZ 0 k ≤
        (1 - dogtContractionRate W μ γ) ^ k * dogtLyapunov W gx gy μ L γ synthInitZ 0 0 :=
    fun k ↦ thm_dogt hSC hLip hW hρ hzero hstep synthInitZ k
  have hcomp : ∀ ε : ℝ, 0 < ε → ∀ k : ℕ,
      Real.log (dogtLyapunov W gx gy μ L γ synthInitZ 0 0 / ε) /
          dogtContractionRate W μ γ ≤ (k : ℝ) →
        dogtLyapunov W gx gy μ L γ synthInitZ 0 k ≤ ε :=
    fun ε hε k hk ↦ rem_iter_complexity_dogt hSC hLip hW hρ hzero hstep hε synthInitZ k hk
  have hacc : ∃ T : ℕ, 0 < T ∧
      ‖Matrix.toEuclideanCLM (n := Fin 16) (𝕜 := ℝ)
        (Matrix.liuMorseMatrix W (Polynomial.chebyshevGossipMomentum (spectralGapSq W)) T -
          Matrix.completeConsensus (Fin 16))‖ ^ 2 ≤ 1 / 2 := by
    set σ := ‖Matrix.toEuclideanCLM (n := Fin 16) (𝕜 := ℝ)
      (W - Matrix.completeConsensus (Fin 16))‖
    have hρ' : σ ^ 2 < 1 := by rwa [spectralGapSq_def] at hρ
    have hσ1 : σ < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa using hρ')
    have hrad : 0 < Real.sqrt (1 - σ) := Real.sqrt_pos.mpr (by linarith)
    set T := Nat.ceil (2 / Real.sqrt (1 - σ))
    have hT_le : 2 / Real.sqrt (1 - σ) ≤ (T : ℝ) := Nat.le_ceil _
    have hT_pos : 0 < T := by
      have : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT_le
      exact Nat.cast_pos.mp this
    refine ⟨T, hT_pos, ?_⟩
    simpa only [spectralGapSq_def] using
      Matrix.l2OpNorm_sq_liuMorseMatrix_sub_completeConsensus_le_half hW hPSD hρ' hT_le
  exact ⟨hSC, hLip, ⟨hGap, hPSD, hSym⟩, ⟨hsp, hzero, huniq⟩, ⟨hhetX, hhetY⟩,
    ⟨hγ, hrate, hlyap0, hdogt, hcomp⟩, hacc⟩

private lemma norm_adogtZ_sub_constVec_sq_le_fin16
    {W : Matrix (Fin 16) (Fin 16) ℝ} {T : ℕ} {μ L γ : ℝ}
    {f : Fin 16 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {gx : Fin 16 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {gy : Fin 16 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hρM : spectralGapSq (adogtLiuMorseMatrix W T) < 1)
    (hμ : 0 < μ) (hγ : 0 < γ) (hγL : γ * L ≤ 1 / 64)
    (z0 : PiLp 2 fun _ : Fin 16 ↦
      JointSpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (zStar : JointSpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    ‖adogtZ W T gx gy γ z0 k - constVec zStar‖ ^ 2 ≤
      64 * dogtLyapunov (adogtLiuMorseMatrix W T) gx gy μ L γ z0 zStar k := by
  calc ‖adogtZ W T gx gy γ z0 k - constVec zStar‖ ^ 2
      = ‖dogtZ (adogtLiuMorseMatrix W T) gx gy γ z0 k - constVec zStar‖ ^ 2 := by
        rw [adogtZ_eq_dogtZ]
    _ ≤ 4 * (Fintype.card (Fin 16) : ℝ) *
          dogtLyapunov (adogtLiuMorseMatrix W T) gx gy μ L γ z0 zStar k :=
        norm_dogtZ_sub_constVec_sq_le_dogtLyapunov hLip hρM hμ hγ hγL z0 zStar k
    _ = 64 * dogtLyapunov (adogtLiuMorseMatrix W T) gx gy μ L γ z0 zStar k := by
        simp only [Fintype.card_fin, Nat.cast_ofNat]; ring

/-- Concrete instantiation of the repaired Liu–Morse ADOGT convergence, iteration/communication
complexity, and squared iterate residual bounds (`thm_acc_dogt_liuMorse_constT`,
`thm_acc_dogt_liuMorse_logKappa`, `adogtZ_eq_dogtZ`, and
`norm_dogtZ_sub_constVec_sq_le_dogtLyapunov`) on the 16-node undirected ring graph with
`μ = 1 / 10`, `L = 11 / 10`, and initial iterate `synthInitZ`. -/
theorem synthExample_adogt :
    let W := ringGossipMatrix 16
    let μ : ℝ := 1 / 10
    let L : ℝ := 11 / 10
    let gx := synthGradX μ synthShiftA
    let gy := synthGradY μ synthShiftB
    let T₁ := ⌈2 / Real.sqrt (1 - Real.sqrt (spectralGapSq W))⌉₊
    let γ₁ := 1 / (512 * L * max 1 (L / μ) ^ ((1 : ℝ) / 3))
    let Ψ₁ := dogtLyapunov (adogtLiuMorseMatrix W T₁) gx gy μ L γ₁ synthInitZ 0 0
    let K₁ := fun ε : ℝ ↦ ⌈(2048 / 3 * (L / μ) ^ ((4 : ℝ) / 3) + 16) * Real.log (Ψ₁ / ε)⌉₊
    let T₂ := ⌈max 2 (Real.log (64 * max 1 (L / μ))) /
      Real.sqrt (1 - Real.sqrt (spectralGapSq W))⌉₊
    let γ₂ := 1 / (64 * L)
    let Ψ₂ := dogtLyapunov (adogtLiuMorseMatrix W T₂) gx gy μ L γ₂ synthInitZ 0 0
    let K₂ := fun ε : ℝ ↦ ⌈(256 / 3 * (L / μ) + 128 / 15) * Real.log (Ψ₂ / ε)⌉₊
    ((∀ k : ℕ, dogtLyapunov (adogtLiuMorseMatrix W T₁) gx gy μ L γ₁ synthInitZ 0 k ≤
        (1 - dogtContractionRate (adogtLiuMorseMatrix W T₁) μ γ₁) ^ k * Ψ₁) ∧
      (∀ k : ℕ, ‖adogtZ W T₁ gx gy γ₁ synthInitZ k - constVec 0‖ ^ 2 ≤
        64 * dogtLyapunov (adogtLiuMorseMatrix W T₁) gx gy μ L γ₁ synthInitZ 0 k) ∧
      (∀ k : ℕ, ‖adogtZ W T₁ gx gy γ₁ synthInitZ k - constVec 0‖ ^ 2 ≤
        64 * ((1 - dogtContractionRate (adogtLiuMorseMatrix W T₁) μ γ₁) ^ k * Ψ₁)) ∧
      (∀ ε : ℝ, 0 < ε →
        dogtLyapunov (adogtLiuMorseMatrix W T₁) gx gy μ L γ₁ synthInitZ 0 (K₁ ε) ≤ ε ∧
          ((K₁ ε * T₁ : ℝ) ≤
            ((2048 / 3 * (L / μ) ^ ((4 : ℝ) / 3) + 16) * max 0 (Real.log (Ψ₁ / ε)) + 1) *
              (2 / Real.sqrt (1 - Real.sqrt (spectralGapSq W)) + 1)))) ∧
    (min (3 * μ / (256 * L)) (15 / 128) ≤
        dogtContractionRate (adogtLiuMorseMatrix W T₂) μ γ₂ ∧
      (∀ k : ℕ, dogtLyapunov (adogtLiuMorseMatrix W T₂) gx gy μ L γ₂ synthInitZ 0 k ≤
        (1 - dogtContractionRate (adogtLiuMorseMatrix W T₂) μ γ₂) ^ k * Ψ₂) ∧
      (∀ k : ℕ, ‖adogtZ W T₂ gx gy γ₂ synthInitZ k - constVec 0‖ ^ 2 ≤
        64 * dogtLyapunov (adogtLiuMorseMatrix W T₂) gx gy μ L γ₂ synthInitZ 0 k) ∧
      (∀ k : ℕ, ‖adogtZ W T₂ gx gy γ₂ synthInitZ k - constVec 0‖ ^ 2 ≤
        64 * ((1 - dogtContractionRate (adogtLiuMorseMatrix W T₂) μ γ₂) ^ k * Ψ₂)) ∧
      (∀ ε : ℝ, 0 < ε →
        dogtLyapunov (adogtLiuMorseMatrix W T₂) gx gy μ L γ₂ synthInitZ 0 (K₂ ε) ≤ ε ∧
          ((K₂ ε * T₂ : ℝ) ≤
            ((256 / 3 * (L / μ) + 128 / 15) * max 0 (Real.log (Ψ₂ / ε)) + 1) *
              (max 2 (Real.log (64 * max 1 (L / μ))) /
                Real.sqrt (1 - Real.sqrt (spectralGapSq W)) + 1)))) := by
  dsimp only
  set W := ringGossipMatrix 16
  set μ : ℝ := 1 / 10
  set L : ℝ := 11 / 10
  set f := synthObj μ synthShiftA synthShiftB
  set gx := synthGradX μ synthShiftA
  set gy := synthGradY μ synthShiftB
  have h16 : (3 : ℕ) ≤ 16 := by decide
  have hμ : 0 < μ := by positivity
  have hL : 0 < L := by positivity
  have hSC : ∀ i, IsStronglyConvexConcave μ (f i) :=
    fun i ↦ isStronglyConvexConcave_synthObj hμ synthShiftA synthShiftB i
  have hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i) := by
    intro i
    simpa only [show (1 : ℝ) + μ = L by norm_num [μ, L]] using
      hasJointLipschitzGrad_synthObj_one_add hμ.le synthShiftA synthShiftB i
  have hW : W.IsBalancedConsensus := isBalancedConsensus_ringGossipMatrix h16
  have hPSD : W.PosSemidef := posSemidef_ringGossipMatrix h16
  have hρ : spectralGapSq W < 1 := spectralGapSq_ringGossipMatrix_lt_one h16
  have hzero : avgSaddleGrad gx gy 0 = 0 :=
    (avgSaddleGrad_synthObj_zero_iff hμ.ne' synthShiftA synthShiftB).mpr
      ⟨sum_synthShiftA, sum_synthShiftB⟩
  set s := Real.sqrt (1 - Real.sqrt (spectralGapSq W))
  have hs_pos : 0 < s := by
    have hsqrt_lt : Real.sqrt (spectralGapSq W) < 1 :=
      (Real.sqrt_lt_sqrt (spectralGapSq_nonneg W) hρ).trans_eq Real.sqrt_one
    exact Real.sqrt_pos.mpr (sub_pos.mpr hsqrt_lt)
  set T₁ := ⌈2 / s⌉₊
  set γ₁ := 1 / (512 * L * max 1 (L / μ) ^ ((1 : ℝ) / 3))
  have hκ13_ge : 1 ≤ max 1 (L / μ) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow (le_max_left 1 (L / μ)) (by norm_num)
  have hκ13_pos : 0 < max 1 (L / μ) ^ ((1 : ℝ) / 3) := lt_of_lt_of_le zero_lt_one hκ13_ge
  have hγ₁ : 0 < γ₁ := by positivity
  have hγ₁L : γ₁ * L ≤ 1 / 64 := by
    calc γ₁ * L = 1 / (512 * max 1 (L / μ) ^ ((1 : ℝ) / 3)) := by
          dsimp only [γ₁]; field_simp [hL.ne', hκ13_pos.ne']
      _ ≤ 1 / (512 * 1) := by gcongr
      _ ≤ 1 / 64 := by norm_num
  have hρM₁ : spectralGapSq (adogtLiuMorseMatrix W T₁) < 1 :=
    lt_of_le_of_lt
      (spectralGapSq_adogtLiuMorseMatrix_le_half hW hPSD hρ (Nat.le_ceil (2 / s)))
      (by norm_num)
  have hconst_one := thm_acc_dogt_liuMorse_constT hSC hLip hW hPSD hρ hzero zero_lt_one synthInitZ
  have hconst_lyap := hconst_one.1
  have hconst_res : ∀ k : ℕ,
      ‖adogtZ W T₁ gx gy γ₁ synthInitZ k - constVec 0‖ ^ 2 ≤
        64 * dogtLyapunov (adogtLiuMorseMatrix W T₁) gx gy μ L γ₁ synthInitZ 0 k :=
    norm_adogtZ_sub_constVec_sq_le_fin16 hLip hρM₁ hμ hγ₁ hγ₁L synthInitZ 0
  have hconst_rate : ∀ k : ℕ,
      ‖adogtZ W T₁ gx gy γ₁ synthInitZ k - constVec 0‖ ^ 2 ≤
        64 * ((1 - dogtContractionRate (adogtLiuMorseMatrix W T₁) μ γ₁) ^ k *
          dogtLyapunov (adogtLiuMorseMatrix W T₁) gx gy μ L γ₁ synthInitZ 0 0) :=
    fun k ↦ (hconst_res k).trans (mul_le_mul_of_nonneg_left (hconst_lyap k) (by norm_num))
  have hconst_eps : ∀ ε : ℝ, 0 < ε →
      dogtLyapunov (adogtLiuMorseMatrix W T₁) gx gy μ L γ₁ synthInitZ 0
          ⌈(2048 / 3 * (L / μ) ^ ((4 : ℝ) / 3) + 16) *
            Real.log (dogtLyapunov (adogtLiuMorseMatrix W T₁) gx gy μ L γ₁ synthInitZ 0 0 / ε)⌉₊ ≤
        ε ∧
      ((⌈(2048 / 3 * (L / μ) ^ ((4 : ℝ) / 3) + 16) *
          Real.log (dogtLyapunov (adogtLiuMorseMatrix W T₁) gx gy μ L γ₁ synthInitZ 0 0 / ε)⌉₊ *
        T₁ : ℝ) ≤
          ((2048 / 3 * (L / μ) ^ ((4 : ℝ) / 3) + 16) *
              max 0 (Real.log
                (dogtLyapunov (adogtLiuMorseMatrix W T₁) gx gy μ L γ₁ synthInitZ 0 0 / ε)) + 1) *
            (2 / s + 1)) :=
    fun ε hε ↦ (thm_acc_dogt_liuMorse_constT hSC hLip hW hPSD hρ hzero hε synthInitZ).2
  set T₂ := ⌈max 2 (Real.log (64 * max 1 (L / μ))) / s⌉₊
  set γ₂ := 1 / (64 * L)
  have hγ₂ : 0 < γ₂ := by positivity
  have hγ₂L : γ₂ * L ≤ 1 / 64 := by
    calc γ₂ * L = 1 / 64 := by dsimp only [γ₂]; field_simp [hL.ne']
      _ ≤ 1 / 64 := le_rfl
  have hT2_1 : 2 / s ≤ (T₂ : ℝ) :=
    (div_le_div_of_nonneg_right (le_max_left 2 _) hs_pos.le).trans (Nat.le_ceil _)
  have hT2_2 : Real.log (64 * max 1 (L / μ)) / s ≤ (T₂ : ℝ) :=
    (div_le_div_of_nonneg_right (le_max_right 2 _) hs_pos.le).trans (Nat.le_ceil _)
  have hρM₂ : spectralGapSq (adogtLiuMorseMatrix W T₂) < 1 := by
    have hdiv := spectralGapSq_adogtLiuMorseMatrix_le_div hW hPSD hρ
      (le_max_left 1 (L / μ)) hT2_1 hT2_2
    have h16_le : 1 / (16 * max 1 (L / μ)) ≤ 1 / 16 := by
      calc 1 / (16 * max 1 (L / μ)) ≤ 1 / (16 * 1) := by gcongr; exact le_max_left 1 (L / μ)
        _ = 1 / 16 := by norm_num
    linarith only [hdiv, h16_le]
  have hlog_one := thm_acc_dogt_liuMorse_logKappa hSC hLip hW hPSD hρ hzero zero_lt_one synthInitZ
  have hlog_min := hlog_one.1
  have hlog_lyap := hlog_one.2.1
  have hlog_res : ∀ k : ℕ,
      ‖adogtZ W T₂ gx gy γ₂ synthInitZ k - constVec 0‖ ^ 2 ≤
        64 * dogtLyapunov (adogtLiuMorseMatrix W T₂) gx gy μ L γ₂ synthInitZ 0 k :=
    norm_adogtZ_sub_constVec_sq_le_fin16 hLip hρM₂ hμ hγ₂ hγ₂L synthInitZ 0
  have hlog_rate : ∀ k : ℕ,
      ‖adogtZ W T₂ gx gy γ₂ synthInitZ k - constVec 0‖ ^ 2 ≤
        64 * ((1 - dogtContractionRate (adogtLiuMorseMatrix W T₂) μ γ₂) ^ k *
          dogtLyapunov (adogtLiuMorseMatrix W T₂) gx gy μ L γ₂ synthInitZ 0 0) :=
    fun k ↦ (hlog_res k).trans (mul_le_mul_of_nonneg_left (hlog_lyap k) (by norm_num))
  have hlog_eps : ∀ ε : ℝ, 0 < ε →
      dogtLyapunov (adogtLiuMorseMatrix W T₂) gx gy μ L γ₂ synthInitZ 0
          ⌈(256 / 3 * (L / μ) + 128 / 15) *
            Real.log (dogtLyapunov (adogtLiuMorseMatrix W T₂) gx gy μ L γ₂ synthInitZ 0 0 / ε)⌉₊ ≤
        ε ∧
      ((⌈(256 / 3 * (L / μ) + 128 / 15) *
          Real.log (dogtLyapunov (adogtLiuMorseMatrix W T₂) gx gy μ L γ₂ synthInitZ 0 0 / ε)⌉₊ *
        T₂ : ℝ) ≤
          ((256 / 3 * (L / μ) + 128 / 15) *
              max 0 (Real.log
                (dogtLyapunov (adogtLiuMorseMatrix W T₂) gx gy μ L γ₂ synthInitZ 0 0 / ε)) + 1) *
            (max 2 (Real.log (64 * max 1 (L / μ))) / s + 1)) :=
    fun ε hε ↦ (thm_acc_dogt_liuMorse_logKappa hSC hLip hW hPSD hρ hzero hε synthInitZ).2.2
  exact ⟨⟨hconst_lyap, hconst_res, hconst_rate, hconst_eps⟩,
    ⟨hlog_min, hlog_lyap, hlog_res, hlog_rate, hlog_eps⟩⟩

end ConcreteWitness

end Papers.arxiv_2508_21431

end
