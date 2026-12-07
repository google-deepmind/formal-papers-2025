module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhun Gou, Nan-Jing Huang, Jian-Hao Kang,
   Jen-Chih Yao, "Nash Equilibria of Noncooperative/Mixed Differential Games with Density
   Constraints in Infinite Dimensions", arXiv:2508.07623 (v2), https://arxiv.org/abs/2508.07623.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07623.WaterFilling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Dynamic Cournot Competition, Cosine Graphon Game, and Definiteness Examples

This module develops the concrete differential game models, integral and multiplication operators,
explicit equilibria, hypothesis-sharpness boundaries, and parameter-domain witnesses for dynamic
Cournot competition with infinite firms and cosine graphon network interactions, formalized in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_07623.idSpatialL2`, `Papers.arxiv_2508_07623.mulCoordOp`,
  `Papers.arxiv_2508_07623.aggProdScalar`, `Papers.arxiv_2508_07623.aggProdOp`,
  `Papers.arxiv_2508_07623.cournotDynamicGame`:
  spatial coordinate function, spatial multiplication operator `W_1`, aggregate production
  functional and operator `F`, self-adjointness of `W_1` and `W_1 F`, positivity and `[a, b]`-range
  bounds, and the single-market dynamic Cournot competition model.
- `Papers.arxiv_2508_07623.cosPiL2`, `Papers.arxiv_2508_07623.sinPiL2`,
  `Papers.arxiv_2508_07623.cosineGraphonOp`, `Papers.arxiv_2508_07623.cosineEquilibriumDensity`,
  `Papers.arxiv_2508_07623.cosineGraphonGame`:
  rank-2 cosine graphon kernel operator `W_2`, idempotence and spectrum bounds for `I + W_2`,
  counterexample to the printed `Q` formula, and repaired unique equilibrium `π cos(π x) ∨ 0`.
- `Papers.arxiv_2508_07623.cournotStationaryGame`, `Papers.arxiv_2508_07623.cournotTheta1`,
  `Papers.arxiv_2508_07623.cournotTheta2`,
  `Papers.arxiv_2508_07623.cournotTheta1Paper`,
  `Papers.arxiv_2508_07623.not_isNegativeDefinite_cournot_paperTheta1`:
  demand and price positivity, exact backward operator and payoff formulas in both `ς₁ ≠ 0` and
  `ς₁ = 0` regimes, coercivity and full potentiality for competitive Cournot games, negative
  definiteness for mixed Cournot games, loss of coercivity at `ς₅ = 0`, counterexample to the
  unsubtracted exponential term in `θ₁`, and intended-domain benchmark witnesses.

## Source correspondence

Anchored to `Gou-2025_Cournot_game.tex` (`arXiv:2508.07623v2`):

- Example 1.1: `idSpatialL2`, `mulCoordOp`, `aggProdScalar`, `aggProdOp`,
  `cournotDynamicGame`, `cournotDynamicPrice`.
- Example 3.1: `cosPiL2`, `sinPiL2`, `cosineGraphonOp`,
  `cosineEquilibriumDensity`, `cosineGraphonGame`, and Errata Item 3
  (`not_isNNEVI_printed_cosineGraphon_vi`, `not_isNNEVI_printed_cosineGraphon_game`).
- Example 3.2, Example 4.1, and Remark 4.1:
  `cournotStationaryGame`, `cournotTheta1`, `cournotTheta2`, demand/price positivity, coercivity
  and unique equilibrium convergence, negative definiteness, loss of coercivity at `ς₅ = 0`,
  Errata Item 4 (`not_isNegativeDefinite_cournot_paperTheta1`), and numerical parameter witnesses.
-/

public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal Real

namespace Papers.arxiv_2508_07623

/-! ### Section 1: Example 1.1 Spatial Multiplication and Aggregate Production Operators -/

lemma memLp_continuous_spatialMeasure {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (spatialMeasure a b) := by
  have hfinite : IsFiniteMeasure (spatialMeasure a b) := isFiniteMeasure_spatialMeasure a b
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hC x hx

/-- Embed a function continuous on `[a, b]` into `SpatialL2 a b`. -/
@[expose]
noncomputable def continuousToSpatialL2 (a b : ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) : SpatialL2 a b :=
  MemLp.toLp f (memLp_continuous_spatialMeasure hf)

/-- Almost-everywhere representative of `continuousToSpatialL2 a b f hf` on `[a, b]`. -/
theorem continuousToSpatialL2_coeFn (a b : ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) :
    (continuousToSpatialL2 a b f hf : ℝ → ℝ) =ᵐ[spatialMeasure a b] f :=
  MemLp.coeFn_toLp (memLp_continuous_spatialMeasure hf)

/-- Identity spatial coordinate function `x ↦ x` embedded in `SpatialL2 a b`. -/
@[expose]
noncomputable def idSpatialL2 (a b : ℝ) : SpatialL2 a b :=
  continuousToSpatialL2 a b id continuous_id.continuousOn

/-- Definitional unfolding of `idSpatialL2`. -/
theorem idSpatialL2_def (a b : ℝ) :
    idSpatialL2 a b = continuousToSpatialL2 a b id continuous_id.continuousOn :=
  rfl

/-- Almost-everywhere evaluation of `idSpatialL2 a b` on `[a, b]`. -/
theorem coeFn_idSpatialL2 (a b : ℝ) :
    (idSpatialL2 a b : ℝ → ℝ) =ᵐ[spatialMeasure a b] fun x ↦ x :=
  continuousToSpatialL2_coeFn a b id continuous_id.continuousOn

/-- Squared `L^2([a, b])` norm of `idSpatialL2 a b` equals `(b ^ 3 - a ^ 3) / 3` when `a ≤ b`. -/
theorem norm_idSpatialL2_sq {a b : ℝ} (hab : a ≤ b) :
    ‖idSpatialL2 a b‖ ^ 2 = (b ^ 3 - a ^ 3) / 3 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun x ↦ ⟪(idSpatialL2 a b : ℝ → ℝ) x, (idSpatialL2 a b : ℝ → ℝ) x⟫)
      =ᵐ[spatialMeasure a b] fun x ↦ x ^ 2 := by
    filter_upwards [coeFn_idSpatialL2 a b] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx]
    ring
  rw [integral_congr_ae hae]
  change ∫ x in Icc a b, x ^ 2 = (b ^ 3 - a ^ 3) / 3
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_pow]
  norm_num

/-- Inner product of `idSpatialL2 a b` with `constL2 a b 1` equals `(b ^ 2 - a ^ 2) / 2` when
`a ≤ b`. -/
theorem inner_idSpatialL2_constL2 {a b : ℝ} (hab : a ≤ b) :
    ⟪idSpatialL2 a b, constL2 a b 1⟫ = (b ^ 2 - a ^ 2) / 2 := by
  rw [inner_constL2_one_right]
  have hae : (idSpatialL2 a b : ℝ → ℝ) =ᵐ[spatialMeasure a b] fun x ↦ x := coeFn_idSpatialL2 a b
  change ∫ x, (idSpatialL2 a b : ℝ → ℝ) x ∂spatialMeasure a b = (b ^ 2 - a ^ 2) / 2
  rw [integral_congr_ae hae]
  change ∫ x in Icc a b, x = (b ^ 2 - a ^ 2) / 2
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_id]

lemma memLp_id_mul (a b : ℝ) (g : SpatialL2 a b) :
    MemLp (fun x ↦ x * g x) 2 (spatialMeasure a b) := by
  have haes : AEStronglyMeasurable (fun x ↦ x * g x) (spatialMeasure a b) :=
    continuous_id.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  have hbound : MemLp (fun x ↦ max |a| |b| * ‖g x‖) 2 (spatialMeasure a b) :=
    (Lp.memLp g).norm.const_mul (max |a| |b|)
  refine hbound.mono' haes ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hxabs : |x| ≤ max |a| |b| := abs_le_max_abs_abs hx.1 hx.2
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right hxabs (norm_nonneg (g x))

/-- Coordinatewise multiplication `(W_1 g)(x) = x g(x)` on `SpatialL2 a b`. -/
@[expose]
noncomputable def mulCoordFun (a b : ℝ) (g : SpatialL2 a b) : SpatialL2 a b :=
  (memLp_id_mul a b g).toLp (fun x ↦ x * g x)

lemma mulCoordFun_coeFn (a b : ℝ) (g : SpatialL2 a b) :
    (mulCoordFun a b g : ℝ → ℝ) =ᵐ[spatialMeasure a b] fun x ↦ x * g x :=
  (memLp_id_mul a b g).coeFn_toLp

lemma mulCoordFun_add (a b : ℝ) (g₁ g₂ : SpatialL2 a b) :
    mulCoordFun a b (g₁ + g₂) = mulCoordFun a b g₁ + mulCoordFun a b g₂ := by
  refine Lp.ext ?_
  filter_upwards [mulCoordFun_coeFn a b (g₁ + g₂), Lp.coeFn_add (mulCoordFun a b g₁)
    (mulCoordFun a b g₂), mulCoordFun_coeFn a b g₁, mulCoordFun_coeFn a b g₂,
    Lp.coeFn_add g₁ g₂] with x h1 h2 h3 h4 h5
  have hpt1 : ((mulCoordFun a b (g₁ + g₂) : SpatialL2 a b) : ℝ → ℝ) x =
      x * ((g₁ + g₂ : SpatialL2 a b) : ℝ → ℝ) x := h1
  have hpt2 : ((mulCoordFun a b g₁ + mulCoordFun a b g₂ : SpatialL2 a b) : ℝ → ℝ) x =
      ((mulCoordFun a b g₁ : SpatialL2 a b) : ℝ → ℝ) x +
        ((mulCoordFun a b g₂ : SpatialL2 a b) : ℝ → ℝ) x := h2
  have hpt5 : ((g₁ + g₂ : SpatialL2 a b) : ℝ → ℝ) x = g₁ x + g₂ x := h5
  rw [hpt1, hpt2, h3, h4, hpt5]
  ring

lemma mulCoordFun_smul (a b : ℝ) (r : ℝ) (g : SpatialL2 a b) :
    mulCoordFun a b (r • g) = r • mulCoordFun a b g := by
  refine Lp.ext ?_
  filter_upwards [mulCoordFun_coeFn a b (r • g), Lp.coeFn_smul r (mulCoordFun a b g),
    mulCoordFun_coeFn a b g, Lp.coeFn_smul r g] with x h1 h2 h3 h4
  have hpt1 : ((mulCoordFun a b (r • g) : SpatialL2 a b) : ℝ → ℝ) x =
      x * ((r • g : SpatialL2 a b) : ℝ → ℝ) x := h1
  have hpt2 : ((r • mulCoordFun a b g : SpatialL2 a b) : ℝ → ℝ) x =
      r • ((mulCoordFun a b g : SpatialL2 a b) : ℝ → ℝ) x := h2
  have hpt4 : ((r • g : SpatialL2 a b) : ℝ → ℝ) x = r • g x := h4
  rw [hpt1, hpt2, h3, hpt4, smul_eq_mul, smul_eq_mul]
  ring

lemma norm_mulCoordFun_le (a b : ℝ) (g : SpatialL2 a b) :
    ‖mulCoordFun a b g‖ ≤ max |a| |b| * ‖g‖ := by
  have hM : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  have hsq : ‖mulCoordFun a b g‖ ^ 2 ≤ (max |a| |b| * ‖g‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, mul_pow, ← real_inner_self_eq_norm_sq,
      L2.inner_def, L2.inner_def, ← integral_const_mul]
    refine integral_mono_ae (L2.integrable_inner _ _)
      ((L2.integrable_inner g g).const_mul (max |a| |b| ^ 2)) ?_
    filter_upwards [mulCoordFun_coeFn a b g, ae_restrict_mem measurableSet_Icc] with x hx hIcc
    simp only [RCLike.inner_apply, conj_trivial, hx]
    have hxabs : x ^ 2 ≤ max |a| |b| ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg x) (abs_le_max_abs_abs hIcc.1 hIcc.2) 2
    calc (x * g x) * (x * g x) = x ^ 2 * (g x * g x) := by ring
      _ ≤ max |a| |b| ^ 2 * (g x * g x) :=
          mul_le_mul_of_nonneg_right hxabs (mul_self_nonneg (g x))
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hM (norm_nonneg g))).2

/-- Bounded linear coordinate multiplication operator `W_1 ∈ L(H)` given by `(W_1 g)(x) = x g(x)`
on `SpatialL2 a b`. -/
@[expose]
noncomputable def mulCoordOp (a b : ℝ) : SpatialL2 a b →L[ℝ] SpatialL2 a b :=
  LinearMap.mkContinuous
    { toFun := mulCoordFun a b
      map_add' := mulCoordFun_add a b
      map_smul' := mulCoordFun_smul a b }
    (max |a| |b|) (norm_mulCoordFun_le a b)

/-- Almost-everywhere evaluation `(W_1 g)(x) = x * g(x)` on `[a, b]`. -/
theorem mulCoordOp_coeFn (a b : ℝ) (g : SpatialL2 a b) :
    (mulCoordOp a b g : ℝ → ℝ) =ᵐ[spatialMeasure a b] fun x ↦ x * g x :=
  mulCoordFun_coeFn a b g

/-- Operator norm bound `‖W_1‖ ≤ max |a| |b|` on `SpatialL2 a b`. -/
theorem norm_mulCoordOp_le (a b : ℝ) : ‖mulCoordOp a b‖ ≤ max |a| |b| :=
  LinearMap.mkContinuous_norm_le _ (le_trans (abs_nonneg a) (le_max_left _ _)) _

/-- Action of `W_1` on `constL2 a b 1` equals `idSpatialL2 a b`. -/
@[simp]
theorem mulCoordOp_constL2_one (a b : ℝ) :
    mulCoordOp a b (constL2 a b 1) = idSpatialL2 a b := by
  refine Lp.ext ?_
  filter_upwards [mulCoordOp_coeFn a b (constL2 a b 1), coeFn_constL2 a b 1,
    coeFn_idSpatialL2 a b] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, mul_one]

/-- Inner product formula `⟪W_1 g, h⟫_H = ∫ x in Icc a b, x * g(x) * h(x)`. -/
theorem inner_mulCoordOp (a b : ℝ) (g h : SpatialL2 a b) :
    ⟪mulCoordOp a b g, h⟫ = ∫ x in Icc a b, x * g x * h x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulCoordOp_coeFn a b g] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx]
  ring

/-- Symmetry `⟪W_1 g, h⟫_H = ⟪g, W_1 h⟫_H` of the multiplication operator `W_1`. -/
theorem isSymmetric_mulCoordOp (a b : ℝ) (g h : SpatialL2 a b) :
    ⟪mulCoordOp a b g, h⟫ = ⟪g, mulCoordOp a b h⟫ := by
  rw [inner_mulCoordOp, real_inner_comm, inner_mulCoordOp]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  ring

/-- Self-adjointness of `mulCoordOp a b` in `SpatialL2 a b →L[ℝ] SpatialL2 a b`. -/
@[simp]
theorem isSelfAdjoint_mulCoordOp (a b : ℝ) : IsSelfAdjoint (mulCoordOp a b) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_mulCoordOp a b)

/-- Lower quadratic-form bound `a * ‖g‖ ^ 2 ≤ ⟪W_1 g, g⟫_H` on `SpatialL2 a b`. -/
theorem mul_norm_sq_le_inner_mulCoordOp (a b : ℝ) (g : SpatialL2 a b) :
    a * ‖g‖ ^ 2 ≤ ⟪mulCoordOp a b g, g⟫ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul, L2.inner_def]
  refine integral_mono_ae ((L2.integrable_inner g g).const_mul a) (L2.integrable_inner _ _) ?_
  filter_upwards [mulCoordOp_coeFn a b g, ae_restrict_mem measurableSet_Icc] with x hx hIcc
  simp only [RCLike.inner_apply, conj_trivial, hx]
  calc a * (g x * g x) ≤ x * (g x * g x) :=
        mul_le_mul_of_nonneg_right hIcc.1 (mul_self_nonneg (g x))
    _ = g x * (x * g x) := by ring

/-- Upper quadratic-form bound `⟪W_1 g, g⟫_H ≤ b * ‖g‖ ^ 2` on `SpatialL2 a b`. -/
theorem inner_mulCoordOp_le_mul_norm_sq (a b : ℝ) (g : SpatialL2 a b) :
    ⟪mulCoordOp a b g, g⟫ ≤ b * ‖g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
  refine integral_mono_ae (L2.integrable_inner _ _) ((L2.integrable_inner g g).const_mul b) ?_
  filter_upwards [mulCoordOp_coeFn a b g, ae_restrict_mem measurableSet_Icc] with x hx hIcc
  simp only [RCLike.inner_apply, conj_trivial, hx]
  calc g x * (x * g x) = x * (g x * g x) := by ring
    _ ≤ b * (g x * g x) := mul_le_mul_of_nonneg_right hIcc.2 (mul_self_nonneg (g x))

/-- Aggregate production continuous linear functional `g ↦ ∫_a^b x g(x) dx` on `SpatialL2 a b`. -/
@[expose]
noncomputable def aggProdScalar (a b : ℝ) : SpatialL2 a b →L[ℝ] ℝ :=
  innerSL ℝ (idSpatialL2 a b)

/-- Definitional unfolding of `aggProdScalar`. -/
theorem aggProdScalar_def (a b : ℝ) :
    aggProdScalar a b = innerSL ℝ (idSpatialL2 a b) :=
  rfl

@[simp, grind =]
theorem aggProdScalar_apply (a b : ℝ) (g : SpatialL2 a b) :
    aggProdScalar a b g = ⟪idSpatialL2 a b, g⟫ :=
  rfl

/-- Integral representation `aggProdScalar a b g = ∫ x in Icc a b, x * g(x)`. -/
theorem aggProdScalar_eq_integral (a b : ℝ) (g : SpatialL2 a b) :
    aggProdScalar a b g = ∫ x in Icc a b, x * g x := by
  rw [aggProdScalar_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_idSpatialL2 a b] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx]
  ring

/-- For any probability density `u ∈ admissibleDensitySet a b`, its aggregate production lies in
`[a, b]`. -/
theorem aggProdScalar_mem_Icc {a b : ℝ} {u : SpatialL2 a b}
    (hu : u ∈ admissibleDensitySet a b) :
    aggProdScalar a b u ∈ Icc a b := by
  rw [aggProdScalar_eq_integral]
  have hint_u : Integrable (u : ℝ → ℝ) (spatialMeasure a b) := integrable_spatialL2 a b u
  have hint_xu : Integrable (fun x ↦ x * u x) (spatialMeasure a b) := by
    have heq : (fun x ↦ ⟪(idSpatialL2 a b : ℝ → ℝ) x, (u : ℝ → ℝ) x⟫) =ᵐ[spatialMeasure a b]
        fun x ↦ x * u x := by
      filter_upwards [coeFn_idSpatialL2 a b] with x hx
      simp only [RCLike.inner_apply, conj_trivial, hx]
      ring
    exact (L2.integrable_inner (idSpatialL2 a b) u).congr heq
  have hu_int : ∫ x in Icc a b, u x = 1 := admissibleDensitySet_integral_eq_one hu
  constructor
  · have hae : (fun x ↦ a * u x) ≤ᵐ[spatialMeasure a b] fun x ↦ x * u x := by
      filter_upwards [admissibleDensitySet_ae_nonneg hu,
        ae_restrict_mem measurableSet_Icc] with x hux hIcc
      exact mul_le_mul_of_nonneg_right hIcc.1 hux
    have hle := integral_mono_ae (hint_u.const_mul a) hint_xu hae
    change ∫ x in Icc a b, a * u x ≤ ∫ x in Icc a b, x * u x at hle
    rw [integral_const_mul, hu_int, mul_one] at hle
    exact hle
  · have hae : (fun x ↦ x * u x) ≤ᵐ[spatialMeasure a b] fun x ↦ b * u x := by
      filter_upwards [admissibleDensitySet_ae_nonneg hu,
        ae_restrict_mem measurableSet_Icc] with x hux hIcc
      exact mul_le_mul_of_nonneg_right hIcc.2 hux
    have hle := integral_mono_ae hint_xu (hint_u.const_mul b) hae
    change ∫ x in Icc a b, x * u x ≤ ∫ x in Icc a b, b * u x at hle
    rw [integral_const_mul, hu_int, mul_one] at hle
    exact hle

/-- Cauchy–Schwarz bound `(aggProdScalar a b g) ^ 2 ≤ ((b ^ 3 - a ^ 3) / 3) * ‖g‖ ^ 2` when
`a ≤ b`. -/
theorem aggProdScalar_sq_le {a b : ℝ} (hab : a ≤ b) (g : SpatialL2 a b) :
    aggProdScalar a b g ^ 2 ≤ ((b ^ 3 - a ^ 3) / 3) * ‖g‖ ^ 2 := by
  rw [aggProdScalar_apply]
  have hcs : |⟪idSpatialL2 a b, g⟫| ≤ ‖idSpatialL2 a b‖ * ‖g‖ := abs_real_inner_le_norm _ _
  have hsq : ⟪idSpatialL2 a b, g⟫ ^ 2 ≤ (‖idSpatialL2 a b‖ * ‖g‖) ^ 2 := by
    rw [← sq_abs ⟪idSpatialL2 a b, g⟫]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [mul_pow, norm_idSpatialL2_sq hab] at hsq
  exact hsq

/-- Aggregate production operator `F ∈ L(H)` mapping `g` to the constant function
`x ↦ ∫_a^b y g(y) dy` in `SpatialL2 a b`. -/
@[expose]
noncomputable def aggProdOp (a b : ℝ) : SpatialL2 a b →L[ℝ] SpatialL2 a b :=
  InnerProductSpace.rankOne ℝ (constL2 a b 1) (idSpatialL2 a b)

/-- Definitional unfolding of `aggProdOp`. -/
theorem aggProdOp_def (a b : ℝ) :
    aggProdOp a b = InnerProductSpace.rankOne ℝ (constL2 a b 1) (idSpatialL2 a b) :=
  rfl

@[simp, grind =]
theorem aggProdOp_apply (a b : ℝ) (g : SpatialL2 a b) :
    aggProdOp a b g = constL2 a b (aggProdScalar a b g) := by
  rw [aggProdOp_def, InnerProductSpace.rankOne_apply, aggProdScalar_apply, ← constL2_smul,
    mul_one]

/-- Rank-one decomposition `W_1 ∘L F = rankOne ℝ (idSpatialL2 a b) (idSpatialL2 a b)`. -/
theorem mulCoordOp_comp_aggProdOp_eq_rankOne (a b : ℝ) :
    (mulCoordOp a b).comp (aggProdOp a b) =
      InnerProductSpace.rankOne ℝ (idSpatialL2 a b) (idSpatialL2 a b) := by
  rw [aggProdOp_def, InnerProductSpace.comp_rankOne, mulCoordOp_constL2_one]

/-- Self-adjointness of `W_1 ∘L F`. -/
@[simp]
theorem isSelfAdjoint_mulCoordOp_comp_aggProdOp (a b : ℝ) :
    IsSelfAdjoint ((mulCoordOp a b).comp (aggProdOp a b)) := by
  rw [mulCoordOp_comp_aggProdOp_eq_rankOne, ContinuousLinearMap.isSelfAdjoint_iff',
    InnerProductSpace.adjoint_rankOne]

/-- Exact quadratic-form identity `⟪(W_1 ∘L F) g, g⟫_H = (aggProdScalar a b g) ^ 2`. -/
theorem inner_mulCoordOp_comp_aggProdOp (a b : ℝ) (g : SpatialL2 a b) :
    ⟪((mulCoordOp a b).comp (aggProdOp a b)) g, g⟫ = aggProdScalar a b g ^ 2 := by
  rw [mulCoordOp_comp_aggProdOp_eq_rankOne, InnerProductSpace.rankOne_apply,
    real_inner_smul_left, aggProdScalar_apply, sq]

/-- Single-market dynamic Cournot competition model (`Example 1.1`) on spatial production domain
`[a, b]` and horizon `[0, T]` with linear demand dynamics
`dX(t) = [ς₁ X(t) - ς₂ F u + ς₀(t)] dt`, `X(0) = ξ`, price
`p(t) = ς₃ X(t) + ς₄ F u + ς₅ u + ς₆(t)`, and payoff `∫_0^T W_1 [p(t) - ς₇(t)] dt`. -/
@[expose]
noncomputable def cournotDynamicGame {a b T : ℝ} (hT : 0 ≤ T)
    (ς₁ ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ ς₇ : C(Icc 0 T, SpatialL2 a b))
    (ξ : SpatialL2 a b) : DifferentialGame a b 0 T 1 where
  stateOp := fun _ ↦ ContinuousMap.const _ (ς₁ • ContinuousLinearMap.id ℝ (SpatialL2 a b))
  controlOp := fun _ _ ↦ ContinuousMap.const _ ((-ς₂) • aggProdOp a b)
  drift := fun _ ↦ ς₀
  initDemand := fun _ ↦ ξ
  basePayoff := fun _ ↦ iccIntegral hT
    ⟨fun t ↦ mulCoordOp a b (ς₆ t - ς₇ t),
      (mulCoordOp a b).continuous.comp (ς₆.continuous.sub ς₇.continuous)⟩ 0 T
  runningStatePayoff := fun _ ↦ ContinuousMap.const _ (ς₃ • mulCoordOp a b)
  runningControlPayoff := fun _ ↦ ContinuousMap.const _
    (ς₄ • ((mulCoordOp a b).comp (aggProdOp a b)) + ς₅ • mulCoordOp a b)
  terminalPayoff := fun _ ↦ 0

/-- Linear inverse-demand price profile `p(t) = ς₃ X(t) + ς₄ F u + ς₅ u + ς₆(t)` in the
dynamic Cournot competition model. -/
@[expose]
noncomputable def cournotDynamicPrice {a b T : ℝ} (hT : 0 ≤ T)
    (ς₁ ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ ς₇ : C(Icc 0 T, SpatialL2 a b))
    (ξ u : SpatialL2 a b) (t : Icc 0 T) : SpatialL2 a b :=
  let G := cournotDynamicGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ
  ς₃ • stateTrajectory G hT (WithLp.toLp 2 fun _ ↦ u) 0 t +
    ς₄ • aggProdOp a b u + ς₅ • u + ς₆ t

/-- Definitional unfolding of `cournotDynamicPrice`. -/
theorem cournotDynamicPrice_def {a b T : ℝ} (hT : 0 ≤ T)
    (ς₁ ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ ς₇ : C(Icc 0 T, SpatialL2 a b))
    (ξ u : SpatialL2 a b) (t : Icc 0 T) :
    cournotDynamicPrice hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ u t =
      ς₃ • stateTrajectory (cournotDynamicGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT
          (WithLp.toLp 2 fun _ ↦ u) 0 t +
        ς₄ • aggProdOp a b u + ς₅ • u + ς₆ t :=
  rfl

/-- Market payoff in `cournotDynamicGame` matches the Example 1.1 integral formula
`∫_0^T W_1 [p(t) - ς₇(t)] dt`. -/
theorem marketPayoff_cournotDynamicGame {a b T : ℝ} (hT : 0 ≤ T)
    (ς₁ ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ ς₇ : C(Icc 0 T, SpatialL2 a b))
    (ξ u : SpatialL2 a b) :
    let G := cournotDynamicGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ
    marketPayoff G hT (WithLp.toLp 2 fun _ ↦ u) 0 =
      iccIntegral hT
        ⟨fun t ↦ mulCoordOp a b (cournotDynamicPrice hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ u t - ς₇ t),
          by
            change Continuous fun t ↦ mulCoordOp a b
              (ς₃ • stateTrajectory G hT (WithLp.toLp 2 fun _ ↦ u) 0 t +
                ς₄ • aggProdOp a b u + ς₅ • u + ς₆ t - ς₇ t)
            fun_prop⟩
        0 T := by
  intro G
  rw [marketPayoff_def]
  simp only [G, cournotDynamicGame, ContinuousMap.const_apply, zero_apply, add_zero]
  rw [add_comm (iccIntegral hT _ 0 T), ← iccIntegral_add]
  congr 1
  refine ContinuousMap.ext fun t ↦ ?_
  dsimp only [cournotDynamicPrice, cournotDynamicGame]
  simp only [ContinuousMap.add_apply, ContinuousMap.coe_mk, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, map_sub, map_add, map_smul]
  abel

/-! ### Section 2: Example 3.1 Rank-2 Cosine Graphon Game and Errata Item 3 -/

/-- `x ↦ cos(π x)` embedded in `SpatialL2 0 1`. -/
@[expose]
noncomputable def cosPiL2 : SpatialL2 0 1 :=
  continuousToSpatialL2 0 1 (fun x ↦ Real.cos (π * x)) (by fun_prop)

/-- Definitional unfolding of `cosPiL2`. -/
theorem cosPiL2_def :
    cosPiL2 = continuousToSpatialL2 0 1 (fun x ↦ Real.cos (π * x)) (by fun_prop) :=
  rfl

/-- Almost-everywhere representative of `cosPiL2` on `[0, 1]`. -/
theorem coeFn_cosPiL2 : (cosPiL2 : ℝ → ℝ) =ᵐ[spatialMeasure 0 1] fun x ↦ Real.cos (π * x) :=
  continuousToSpatialL2_coeFn 0 1 (fun x ↦ Real.cos (π * x)) (by fun_prop)

/-- `x ↦ sin(π x)` embedded in `SpatialL2 0 1`. -/
@[expose]
noncomputable def sinPiL2 : SpatialL2 0 1 :=
  continuousToSpatialL2 0 1 (fun x ↦ Real.sin (π * x)) (by fun_prop)

/-- Definitional unfolding of `sinPiL2`. -/
theorem sinPiL2_def :
    sinPiL2 = continuousToSpatialL2 0 1 (fun x ↦ Real.sin (π * x)) (by fun_prop) :=
  rfl

/-- Almost-everywhere representative of `sinPiL2` on `[0, 1]`. -/
theorem coeFn_sinPiL2 : (sinPiL2 : ℝ → ℝ) =ᵐ[spatialMeasure 0 1] fun x ↦ Real.sin (π * x) :=
  continuousToSpatialL2_coeFn 0 1 (fun x ↦ Real.sin (π * x)) (by fun_prop)

/-- Orthonormal inner product identities for `cosPiL2`, `sinPiL2`, and `constL2 0 1 1`
on `[0, 1]`. -/
theorem norm_cosPiL2_sq : ‖cosPiL2‖ ^ 2 = 1 / 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun x ↦ ⟪(cosPiL2 : ℝ → ℝ) x, (cosPiL2 : ℝ → ℝ) x⟫) =ᵐ[spatialMeasure 0 1]
      fun x ↦ Real.cos (π * x) ^ 2 := by
    filter_upwards [coeFn_cosPiL2] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx]
    ring
  rw [integral_congr_ae hae]
  change ∫ x in Icc (0 : ℝ) 1, Real.cos (π * x) ^ 2 = 1 / 2
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t ^ 2) Real.pi_ne_zero]
  simp [integral_cos_sq]
  field_simp [Real.pi_ne_zero]

theorem norm_sinPiL2_sq : ‖sinPiL2‖ ^ 2 = 1 / 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun x ↦ ⟪(sinPiL2 : ℝ → ℝ) x, (sinPiL2 : ℝ → ℝ) x⟫) =ᵐ[spatialMeasure 0 1]
      fun x ↦ Real.sin (π * x) ^ 2 := by
    filter_upwards [coeFn_sinPiL2] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx]
    ring
  rw [integral_congr_ae hae]
  change ∫ x in Icc (0 : ℝ) 1, Real.sin (π * x) ^ 2 = 1 / 2
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun t ↦ Real.sin t ^ 2) Real.pi_ne_zero]
  simp [integral_sin_sq]
  field_simp [Real.pi_ne_zero]

theorem inner_cosPiL2_sinPiL2 : ⟪cosPiL2, sinPiL2⟫ = 0 := by
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪(cosPiL2 : ℝ → ℝ) x, (sinPiL2 : ℝ → ℝ) x⟫) =ᵐ[spatialMeasure 0 1]
      fun x ↦ Real.sin (π * x) * Real.cos (π * x) := by
    filter_upwards [coeFn_cosPiL2, coeFn_sinPiL2] with x h1 h2
    simp only [RCLike.inner_apply, conj_trivial, h1, h2]
  rw [integral_congr_ae hae]
  change ∫ x in Icc (0 : ℝ) 1, Real.sin (π * x) * Real.cos (π * x) = 0
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun t ↦ Real.sin t * Real.cos t) Real.pi_ne_zero]
  simp [integral_sin_mul_cos₁]

theorem inner_sinPiL2_cosPiL2 : ⟪sinPiL2, cosPiL2⟫ = 0 := by
  rw [real_inner_comm, inner_cosPiL2_sinPiL2]

theorem inner_cosPiL2_constL2_one : ⟪cosPiL2, constL2 0 1 1⟫ = 0 := by
  rw [inner_constL2_one_right]
  have hae : (cosPiL2 : ℝ → ℝ) =ᵐ[spatialMeasure 0 1] fun x ↦ Real.cos (π * x) := coeFn_cosPiL2
  change ∫ x, (cosPiL2 : ℝ → ℝ) x ∂spatialMeasure 0 1 = 0
  rw [integral_congr_ae hae]
  change ∫ x in Icc (0 : ℝ) 1, Real.cos (π * x) = 0
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left Real.cos Real.pi_ne_zero]
  simp [integral_cos]

theorem inner_sinPiL2_constL2_one : ⟪sinPiL2, constL2 0 1 1⟫ = 2 / π := by
  rw [inner_constL2_one_right]
  have hae : (sinPiL2 : ℝ → ℝ) =ᵐ[spatialMeasure 0 1] fun x ↦ Real.sin (π * x) := coeFn_sinPiL2
  change ∫ x, (sinPiL2 : ℝ → ℝ) x ∂spatialMeasure 0 1 = 2 / π
  rw [integral_congr_ae hae]
  change ∫ x in Icc (0 : ℝ) 1, Real.sin (π * x) = 2 / π
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left Real.sin Real.pi_ne_zero]
  simp [integral_sin]
  ring

/-- Rank-2 cosine graphon integral operator `(W_2 g)(x) = 2 ∫_0^1 cos(π (x - y)) g(y) dy` on
`SpatialL2 0 1`, realized via `cos(π(x - y)) = cos(π x) cos(π y) + sin(π x) sin(π y)`. -/
@[expose]
noncomputable def cosineGraphonOp : SpatialL2 0 1 →L[ℝ] SpatialL2 0 1 :=
  (2 : ℝ) •
    (InnerProductSpace.rankOne ℝ cosPiL2 cosPiL2 + InnerProductSpace.rankOne ℝ sinPiL2 sinPiL2)

/-- Definitional unfolding of `cosineGraphonOp`. -/
theorem cosineGraphonOp_def :
    cosineGraphonOp =
      (2 : ℝ) • (InnerProductSpace.rankOne ℝ cosPiL2 cosPiL2 +
        InnerProductSpace.rankOne ℝ sinPiL2 sinPiL2) :=
  rfl

@[simp, grind =]
theorem cosineGraphonOp_apply (g : SpatialL2 0 1) :
    cosineGraphonOp g = (2 * ⟪cosPiL2, g⟫) • cosPiL2 + (2 * ⟪sinPiL2, g⟫) • sinPiL2 := by
  rw [cosineGraphonOp_def, smul_apply, add_apply,
    InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, smul_add, smul_smul,
    smul_smul]

/-- Integral kernel representation `(W_2 g)(x) = 2 ∫_0^1 cos(π (x - y)) g(y) dy` a.e. on
`[0, 1]`. -/
theorem cosineGraphonOp_coeFn (g : SpatialL2 0 1) :
    (cosineGraphonOp g : ℝ → ℝ) =ᵐ[spatialMeasure 0 1]
      fun x ↦ 2 * ∫ y in Icc (0 : ℝ) 1, Real.cos (π * (x - y)) * g y := by
  have hint_c : Integrable (fun y ↦ Real.cos (π * y) * g y) (spatialMeasure 0 1) := by
    have hae : (fun y ↦ ⟪(cosPiL2 : ℝ → ℝ) y, (g : ℝ → ℝ) y⟫) =ᵐ[spatialMeasure 0 1]
        fun y ↦ Real.cos (π * y) * g y := by
      filter_upwards [coeFn_cosPiL2] with y hy
      simp only [RCLike.inner_apply, conj_trivial, hy]
      ring
    exact (L2.integrable_inner cosPiL2 g).congr hae
  have hint_s : Integrable (fun y ↦ Real.sin (π * y) * g y) (spatialMeasure 0 1) := by
    have hae : (fun y ↦ ⟪(sinPiL2 : ℝ → ℝ) y, (g : ℝ → ℝ) y⟫) =ᵐ[spatialMeasure 0 1]
        fun y ↦ Real.sin (π * y) * g y := by
      filter_upwards [coeFn_sinPiL2] with y hy
      simp only [RCLike.inner_apply, conj_trivial, hy]
      ring
    exact (L2.integrable_inner sinPiL2 g).congr hae
  have hinner_c : ⟪cosPiL2, g⟫ = ∫ y in Icc (0 : ℝ) 1, Real.cos (π * y) * g y := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_cosPiL2] with y hy
    simp only [RCLike.inner_apply, conj_trivial, hy]
    ring
  have hinner_s : ⟪sinPiL2, g⟫ = ∫ y in Icc (0 : ℝ) 1, Real.sin (π * y) * g y := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_sinPiL2] with y hy
    simp only [RCLike.inner_apply, conj_trivial, hy]
    ring
  filter_upwards [Lp.coeFn_add ((2 * ⟪cosPiL2, g⟫) • cosPiL2) ((2 * ⟪sinPiL2, g⟫) • sinPiL2),
    Lp.coeFn_smul (2 * ⟪cosPiL2, g⟫) cosPiL2, Lp.coeFn_smul (2 * ⟪sinPiL2, g⟫) sinPiL2,
    coeFn_cosPiL2, coeFn_sinPiL2] with x hadd hc hs hcos hsin
  rw [cosineGraphonOp_apply]
  have hadd' : (((2 * ⟪cosPiL2, g⟫) • cosPiL2 + (2 * ⟪sinPiL2, g⟫) • sinPiL2 : SpatialL2 0 1) :
      ℝ → ℝ) x =
      ((2 * ⟪cosPiL2, g⟫) • cosPiL2 : SpatialL2 0 1) x +
        ((2 * ⟪sinPiL2, g⟫) • sinPiL2 : SpatialL2 0 1) x := hadd
  have hc' : ((2 * ⟪cosPiL2, g⟫) • cosPiL2 : SpatialL2 0 1) x =
      (2 * ⟪cosPiL2, g⟫) * cosPiL2 x := hc
  have hs' : ((2 * ⟪sinPiL2, g⟫) • sinPiL2 : SpatialL2 0 1) x =
      (2 * ⟪sinPiL2, g⟫) * sinPiL2 x := hs
  rw [hadd', hc', hs', hcos, hsin, hinner_c, hinner_s]
  have hcos_sub : (fun y ↦ Real.cos (π * (x - y)) * g y) =
      fun y ↦ Real.cos (π * x) * (Real.cos (π * y) * g y) +
        Real.sin (π * x) * (Real.sin (π * y) * g y) := by
    ext y
    rw [mul_sub, Real.cos_sub]
    ring
  change 2 * (∫ y in Icc (0 : ℝ) 1, Real.cos (π * y) * g y) * Real.cos (π * x) +
      2 * (∫ y in Icc (0 : ℝ) 1, Real.sin (π * y) * g y) * Real.sin (π * x) =
    2 * ∫ y in Icc (0 : ℝ) 1, Real.cos (π * (x - y)) * g y
  rw [hcos_sub, integral_add (hint_c.const_mul _) (hint_s.const_mul _),
    integral_const_mul, integral_const_mul]
  ring

/-- Action of `cosineGraphonOp` on `cosPiL2` and `sinPiL2`. -/
theorem cosineGraphonOp_cosPiL2 : cosineGraphonOp cosPiL2 = cosPiL2 := by
  rw [cosineGraphonOp_apply, real_inner_self_eq_norm_sq, norm_cosPiL2_sq,
    inner_sinPiL2_cosPiL2]
  norm_num

theorem cosineGraphonOp_sinPiL2 : cosineGraphonOp sinPiL2 = sinPiL2 := by
  rw [cosineGraphonOp_apply, inner_cosPiL2_sinPiL2, real_inner_self_eq_norm_sq, norm_sinPiL2_sq]
  norm_num

/-- Self-adjointness of `cosineGraphonOp`. -/
@[simp]
theorem isSelfAdjoint_cosineGraphonOp : IsSelfAdjoint cosineGraphonOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', cosineGraphonOp_def, map_smul, map_add,
    InnerProductSpace.adjoint_rankOne, InnerProductSpace.adjoint_rankOne]

/-- Idempotence `W_2 ∘L W_2 = W_2` of the orthogonal projection `cosineGraphonOp`. -/
@[simp]
theorem cosineGraphonOp_comp_self : cosineGraphonOp.comp cosineGraphonOp = cosineGraphonOp := by
  refine ContinuousLinearMap.ext fun g ↦ ?_
  rw [ContinuousLinearMap.comp_apply, cosineGraphonOp_apply g, map_add, map_smul, map_smul,
    cosineGraphonOp_cosPiL2, cosineGraphonOp_sinPiL2, ← cosineGraphonOp_apply]

/-- Quadratic-form bounds `0 ≤ ⟪W_2 Z, Z⟫_H ≤ ‖Z‖^2` on `SpatialL2 0 1`. -/
theorem inner_cosineGraphonOp_nonneg (Z : SpatialL2 0 1) :
    0 ≤ ⟪cosineGraphonOp Z, Z⟫ := by
  rw [cosineGraphonOp_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith [sq_nonneg ⟪cosPiL2, Z⟫, sq_nonneg ⟪sinPiL2, Z⟫]

theorem inner_cosineGraphonOp_le_norm_sq (Z : SpatialL2 0 1) :
    ⟪cosineGraphonOp Z, Z⟫ ≤ ‖Z‖ ^ 2 := by
  have hadj : ⟪cosineGraphonOp Z, Z⟫ = ⟪cosineGraphonOp Z, cosineGraphonOp Z⟫ := by
    have h1 : ⟪cosineGraphonOp (cosineGraphonOp Z), Z⟫ =
        ⟪cosineGraphonOp Z, cosineGraphonOp Z⟫ := by
      have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        isSelfAdjoint_cosineGraphonOp
      exact hsym (cosineGraphonOp Z) Z
    have hcomp : cosineGraphonOp (cosineGraphonOp Z) = cosineGraphonOp Z := by
      change (cosineGraphonOp.comp cosineGraphonOp) Z = cosineGraphonOp Z
      rw [cosineGraphonOp_comp_self]
    rwa [hcomp] at h1
  have hdiff : ‖Z - cosineGraphonOp Z‖ ^ 2 = ‖Z‖ ^ 2 - ⟪cosineGraphonOp Z, Z⟫ := by
    rw [norm_sub_sq_real, real_inner_comm, hadj, real_inner_self_eq_norm_sq]
    ring
  have hsq : 0 ≤ ‖Z - cosineGraphonOp Z‖ ^ 2 := sq_nonneg _
  linarith

/-- Spectrum bounds `‖Z‖^2 ≤ ⟪(I + W_2) Z, Z⟫_H ≤ 2 ‖Z‖^2` on `SpatialL2 0 1`. -/
theorem norm_sq_le_inner_id_add_cosineGraphonOp (Z : SpatialL2 0 1) :
    ‖Z‖ ^ 2 ≤ ⟪(ContinuousLinearMap.id ℝ (SpatialL2 0 1) + cosineGraphonOp) Z, Z⟫ := by
  rw [add_apply, ContinuousLinearMap.id_apply, inner_add_left,
    real_inner_self_eq_norm_sq]
  linarith [inner_cosineGraphonOp_nonneg Z]

theorem inner_id_add_cosineGraphonOp_le_two_mul_norm_sq (Z : SpatialL2 0 1) :
    ⟪(ContinuousLinearMap.id ℝ (SpatialL2 0 1) + cosineGraphonOp) Z, Z⟫ ≤ 2 * ‖Z‖ ^ 2 := by
  rw [add_apply, ContinuousLinearMap.id_apply, inner_add_left,
    real_inner_self_eq_norm_sq]
  linarith [inner_cosineGraphonOp_le_norm_sq Z]

/-- Equilibrium density `u_*(x) = max (π cos(π x)) 0` on `[0, 1]` from Example 3.1. -/
@[expose]
noncomputable def cosineEquilibriumDensity : SpatialL2 0 1 :=
  continuousToSpatialL2 0 1 (fun x ↦ max (π * Real.cos (π * x)) 0) (by fun_prop)

/-- Almost-everywhere representative of `cosineEquilibriumDensity` on `[0, 1]`. -/
theorem coeFn_cosineEquilibriumDensity :
    (cosineEquilibriumDensity : ℝ → ℝ) =ᵐ[spatialMeasure 0 1]
      fun x ↦ max (π * Real.cos (π * x)) 0 :=
  continuousToSpatialL2_coeFn 0 1 (fun x ↦ max (π * Real.cos (π * x)) 0) (by fun_prop)

private lemma integral_zero_to_one_mul_cosineEquilibrium (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ x in (0 : ℝ)..1, g x * max (π * Real.cos (π * x)) 0 =
      ∫ x in (0 : ℝ)..(1 / 2 : ℝ), g x * (π * Real.cos (π * x)) := by
  have hc : Continuous fun x ↦ g x * max (π * Real.cos (π * x)) 0 := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (f := fun x ↦ g x * max (π * Real.cos (π * x)) 0) (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
    (hc.intervalIntegrable (μ := volume) 0 (1 / 2))
    (hc.intervalIntegrable (μ := volume) (1 / 2) 1)).symm
  have hleft : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), g x * max (π * Real.cos (π * x)) 0 =
      ∫ x in (0 : ℝ)..(1 / 2 : ℝ), g x * (π * Real.cos (π * x)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hx
    have harg : π * x ∈ Icc (-(π / 2)) (π / 2) :=
      ⟨by nlinarith [Real.pi_pos, hx.1], by nlinarith [Real.pi_pos, hx.2]⟩
    rw [max_eq_left (mul_nonneg Real.pi_pos.le (Real.cos_nonneg_of_mem_Icc harg))]
  have hright : ∫ x in (1 / 2 : ℝ)..1, g x * max (π * Real.cos (π * x)) 0 = 0 := by
    trans ∫ x in (1 / 2 : ℝ)..1, (0 : ℝ)
    · refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hx
      have harg1 : π / 2 ≤ π * x := by nlinarith [Real.pi_pos, hx.1]
      have harg2 : π * x ≤ π + π / 2 := by nlinarith [Real.pi_pos, hx.2]
      rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le
        (Real.cos_nonpos_of_pi_div_two_le_of_le harg1 harg2)), mul_zero]
    · exact intervalIntegral.integral_zero
  rw [hsplit, hleft, hright, add_zero]

private lemma norm_cosineEquilibriumDensity_sq :
    ⟪cosineEquilibriumDensity, cosineEquilibriumDensity⟫ = π ^ 2 / 4 := by
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪(cosineEquilibriumDensity : ℝ → ℝ) x,
        (cosineEquilibriumDensity : ℝ → ℝ) x⟫) =ᵐ[spatialMeasure 0 1]
      fun x ↦ max (π * Real.cos (π * x)) 0 * max (π * Real.cos (π * x)) 0 := by
    filter_upwards [coeFn_cosineEquilibriumDensity] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx]
  rw [integral_congr_ae hae]
  change ∫ x in Icc (0 : ℝ) 1, max (π * Real.cos (π * x)) 0 * max (π * Real.cos (π * x)) 0 =
    π ^ 2 / 4
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_zero_to_one_mul_cosineEquilibrium _ (by fun_prop)]
  have hleft : ∫ x in (0 : ℝ)..(1 / 2 : ℝ),
      max (π * Real.cos (π * x)) 0 * (π * Real.cos (π * x)) =
      ∫ x in (0 : ℝ)..(1 / 2 : ℝ), π ^ 2 * Real.cos (π * x) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hx
    have harg : π * x ∈ Icc (-(π / 2)) (π / 2) :=
      ⟨by nlinarith [Real.pi_pos, hx.1], by nlinarith [Real.pi_pos, hx.2]⟩
    rw [max_eq_left (mul_nonneg Real.pi_pos.le (Real.cos_nonneg_of_mem_Icc harg))]
    ring
  rw [hleft, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t ^ 2) Real.pi_ne_zero]
  simp only [mul_zero, show π * (1 / 2 : ℝ) = π / 2 by ring, integral_cos_sq,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_zero, Real.cos_zero]
  rw [smul_eq_mul, inv_eq_one_div]
  field_simp [Real.pi_ne_zero]
  ring

/-- Explicit integrals of `u_*(x) = max (π cos(π x)) 0` on `[0, 1]`. -/
theorem cosineEquilibriumDensity_mem :
    cosineEquilibriumDensity ∈ admissibleDensitySet 0 1 := by
  rw [mem_admissibleDensitySet_iff, inner_constL2_one_right]
  have hint : ∫ x, (cosineEquilibriumDensity : ℝ → ℝ) x ∂spatialMeasure 0 1 = 1 := by
    rw [integral_congr_ae coeFn_cosineEquilibriumDensity]
    change ∫ x in Icc (0 : ℝ) 1, max (π * Real.cos (π * x)) 0 = 1
    have h1 : (fun x ↦ max (π * Real.cos (π * x)) 0) =
        fun x ↦ (1 : ℝ) * max (π * Real.cos (π * x)) 0 := by
      ext x
      rw [one_mul]
    rw [h1, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_zero_to_one_mul_cosineEquilibrium (fun _ ↦ 1) continuous_const]
    simp only [one_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left Real.cos Real.pi_ne_zero, mul_zero,
      show π * (1 / 2 : ℝ) = π / 2 by ring, integral_cos, Real.sin_pi_div_two, Real.sin_zero]
    rw [smul_eq_mul, inv_eq_one_div]
    field_simp [Real.pi_ne_zero]
    norm_num
  refine ⟨hint, ?_⟩
  filter_upwards [coeFn_cosineEquilibriumDensity] with x hx
  rw [hx]
  exact le_max_right _ _

theorem inner_cosPiL2_cosineEquilibriumDensity :
    ⟪cosPiL2, cosineEquilibriumDensity⟫ = π / 4 := by
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪(cosPiL2 : ℝ → ℝ) x, (cosineEquilibriumDensity : ℝ → ℝ) x⟫)
      =ᵐ[spatialMeasure 0 1] fun x ↦ Real.cos (π * x) * max (π * Real.cos (π * x)) 0 := by
    filter_upwards [coeFn_cosPiL2, coeFn_cosineEquilibriumDensity] with x h1 h2
    simp only [RCLike.inner_apply, conj_trivial, h1, h2]
    ring
  rw [integral_congr_ae hae]
  change ∫ x in Icc (0 : ℝ) 1, Real.cos (π * x) * max (π * Real.cos (π * x)) 0 = π / 4
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_zero_to_one_mul_cosineEquilibrium _ (by fun_prop)]
  have heq : (fun x ↦ Real.cos (π * x) * (π * Real.cos (π * x))) =
      fun x ↦ π * Real.cos (π * x) ^ 2 := by
    ext x
    ring
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t ^ 2) Real.pi_ne_zero]
  simp only [mul_zero, show π * (1 / 2 : ℝ) = π / 2 by ring, integral_cos_sq,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_zero, Real.cos_zero]
  rw [smul_eq_mul, inv_eq_one_div]
  field_simp [Real.pi_ne_zero]
  ring

theorem inner_sinPiL2_cosineEquilibriumDensity :
    ⟪sinPiL2, cosineEquilibriumDensity⟫ = 1 / 2 := by
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪(sinPiL2 : ℝ → ℝ) x, (cosineEquilibriumDensity : ℝ → ℝ) x⟫)
      =ᵐ[spatialMeasure 0 1] fun x ↦ Real.sin (π * x) * max (π * Real.cos (π * x)) 0 := by
    filter_upwards [coeFn_sinPiL2, coeFn_cosineEquilibriumDensity] with x h1 h2
    simp only [RCLike.inner_apply, conj_trivial, h1, h2]
    ring
  rw [integral_congr_ae hae]
  change ∫ x in Icc (0 : ℝ) 1, Real.sin (π * x) * max (π * Real.cos (π * x)) 0 = 1 / 2
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_zero_to_one_mul_cosineEquilibrium _ (by fun_prop)]
  have heq : (fun x ↦ Real.sin (π * x) * (π * Real.cos (π * x))) =
      fun x ↦ π * (Real.sin (π * x) * Real.cos (π * x)) := by
    ext x
    ring
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun t ↦ Real.sin t * Real.cos t) Real.pi_ne_zero]
  simp only [mul_zero, show π * (1 / 2 : ℝ) = π / 2 by ring, integral_sin_mul_cos₁,
    Real.sin_pi_div_two, Real.sin_zero]
  rw [smul_eq_mul, inv_eq_one_div]
  field_simp [Real.pi_ne_zero]
  ring

/-- Explicit graphon image `W_2 u_* = (π / 2) cos(π x) + sin(π x)` of
`cosineEquilibriumDensity`. -/
theorem cosineGraphonOp_cosineEquilibriumDensity :
    cosineGraphonOp cosineEquilibriumDensity = (π / 2) • cosPiL2 + sinPiL2 := by
  rw [cosineGraphonOp_apply, inner_cosPiL2_cosineEquilibriumDensity,
    inner_sinPiL2_cosineEquilibriumDensity]
  norm_num
  congr 1
  ring

/-- Printed baseline drift `Q_{\mathrm{printed}}(x) = β - (5π/4) cos(π x) - (1/2) sin(π x)` from
Example 3.1 (lines 520, 526). -/
@[expose]
noncomputable def printedCosineDrift (β : ℝ) : SpatialL2 0 1 :=
  constL2 0 1 β - (5 * π / 4) • cosPiL2 - (1 / 2 : ℝ) • sinPiL2

/-- Printed differential game from Example 3.1 (line 520):
`dX(t) = [(1/2) sin(π x) - u] dt`, `X(0) = ξ₀`,
`V(u) = β - (5π/4) cos(π x) + 2 ∫_0^1 W_2 X(t) dt + ∫_0^1 u dt - 2 X(1)`. -/
@[expose]
noncomputable def printedCosineGraphonGame (β : ℝ) (ξ₀ : SpatialL2 0 1) :
    DifferentialGame 0 1 0 1 1 where
  stateOp := fun _ ↦ ContinuousMap.const _ 0
  controlOp := fun _ _ ↦ ContinuousMap.const _ (-ContinuousLinearMap.id ℝ (SpatialL2 0 1))
  drift := fun _ ↦ ContinuousMap.const _ ((1 / 2 : ℝ) • sinPiL2)
  initDemand := fun _ ↦ ξ₀
  basePayoff := fun _ ↦ constL2 0 1 β - (5 * π / 4) • cosPiL2
  runningStatePayoff := fun _ ↦ ContinuousMap.const _ ((2 : ℝ) • cosineGraphonOp)
  runningControlPayoff := fun _ ↦ ContinuousMap.const _ (ContinuousLinearMap.id ℝ (SpatialL2 0 1))
  terminalPayoff := fun _ ↦ (-2 : ℝ) • ContinuousLinearMap.id ℝ (SpatialL2 0 1)

/-- Repaired baseline drift `Q_{\mathrm{rep}}(x) = β - (3π/2) cos(π x) - sin(π x)` cancelling
`(I + W_2) u_*` on `{x ≤ 1/2}` so `P u_* + Q_{\mathrm{rep}} = β + (-π cos(π x)) ∨ 0`. -/
@[expose]
noncomputable def repairedCosineDrift (β : ℝ) : SpatialL2 0 1 :=
  constL2 0 1 β - (3 * π / 2) • cosPiL2 - sinPiL2

/-- Repaired differential game for Example 3.1 realizing `P = I + W_2` and
`Q = Q_{\mathrm{rep}}`: `dX(t) = [u - sin(π x)] dt`, `X(0) = 0`,
`V(u) = β - (3π/2) cos(π x) + 2 ∫_0^1 W_2 X(t) dt + ∫_0^1 u dt`. -/
@[expose]
noncomputable def cosineGraphonGame (β : ℝ) : DifferentialGame 0 1 0 1 1 where
  stateOp := fun _ ↦ ContinuousMap.const _ 0
  controlOp := fun _ _ ↦ ContinuousMap.const _ (ContinuousLinearMap.id ℝ (SpatialL2 0 1))
  drift := fun _ ↦ ContinuousMap.const _ (-sinPiL2)
  initDemand := fun _ ↦ 0
  basePayoff := fun _ ↦ constL2 0 1 β - (3 * π / 2) • cosPiL2
  runningStatePayoff := fun _ ↦ ContinuousMap.const _ ((2 : ℝ) • cosineGraphonOp)
  runningControlPayoff := fun _ ↦ ContinuousMap.const _ (ContinuousLinearMap.id ℝ (SpatialL2 0 1))
  terminalPayoff := fun _ ↦ 0

private lemma iccIntegral_two_one_sub_smul (v : SpatialL2 0 1) :
    iccIntegral zero_le_one
      (⟨fun t : Icc (0 : ℝ) 1 ↦ (2 * (1 - (t : ℝ))) • v, by fun_prop⟩ :
        C(Icc (0 : ℝ) 1, SpatialL2 0 1)) 0 1 = v := by
  rw [iccIntegral_def]
  have heq : (fun τ : ℝ ↦ iccExtend zero_le_one
      (⟨fun t : Icc (0 : ℝ) 1 ↦ (2 * (1 - (t : ℝ))) • v, by fun_prop⟩ :
        C(Icc (0 : ℝ) 1, SpatialL2 0 1)) τ) =
      fun τ ↦ (2 * (1 - (projIcc 0 1 zero_le_one τ : ℝ))) • v := rfl
  rw [heq]
  have hcongr : ∫ τ in (0 : ℝ)..1, (2 * (1 - (projIcc 0 1 zero_le_one τ : ℝ))) • v =
      ∫ τ in (0 : ℝ)..1, (2 * (1 - τ)) • v := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hτ
    rw [projIcc_of_mem zero_le_one hτ]
  rw [hcongr, intervalIntegral.integral_smul_const]
  have hnum : ∫ τ in (0 : ℝ)..1, 2 * (1 - τ) = 1 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((continuous_const (y := (1 : ℝ))).intervalIntegrable (μ := volume) 0 1)
        ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable (μ := volume) 0 1),
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    norm_num
  rw [hnum, one_smul]

private lemma backwardOperator_printedCosineGraphonGame (β : ℝ) (ξ₀ : SpatialL2 0 1) :
    backwardOperator (printedCosineGraphonGame β ξ₀) zero_le_one 0 =
      ⟨fun t ↦ (2 * (1 - (t : ℝ))) • cosineGraphonOp -
          (2 : ℝ) • ContinuousLinearMap.id ℝ (SpatialL2 0 1), by fun_prop⟩ := by
  symm
  refine eq_backwardOperator_of_isBackwardStrongSolution ?_
  rw [isBackwardStrongSolution_iff_iccIntegral]
  intro t
  have hdrift : backwardDriftCurve (printedCosineGraphonGame β ξ₀) 0
      ⟨fun τ ↦ (2 * (1 - (τ : ℝ))) • cosineGraphonOp -
        (2 : ℝ) • ContinuousLinearMap.id ℝ (SpatialL2 0 1), by fun_prop⟩ =
      ContinuousMap.const _ ((2 : ℝ) • cosineGraphonOp) := by
    refine ContinuousMap.ext fun τ ↦ ?_
    simp [backwardDriftCurve_apply, printedCosineGraphonGame]
  rw [hdrift, iccIntegral_const, sub_smul]
  refine ContinuousLinearMap.ext fun η ↦ ?_
  simp only [ContinuousMap.coe_mk, add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    printedCosineGraphonGame]
  module

/-- On `printedCosineGraphonGame`, the operator `P` equals `3 I - W_2` rather than `I + W_2`. -/
theorem nneGameOperator_printedCosineGraphonGame (β : ℝ) (ξ₀ : SpatialL2 0 1) :
    nneGameOperator (printedCosineGraphonGame β ξ₀) zero_le_one =
      ((PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin 1 ↦ SpatialL2 0 1)).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi fun _ ↦
          ((3 : ℝ) • ContinuousLinearMap.id ℝ (SpatialL2 0 1) - cosineGraphonOp).comp
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ SpatialL2 0 1) 0)) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  rw [nneGameOperator_apply_coord, Finset.univ_unique, Finset.sum_singleton]
  have hi0 : ((fun i : Fin 1 ↦ i) ⟨0, Nat.le_refl 1⟩) = 0 := rfl
  simp only [hi0]
  have hbw := backwardOperator_printedCosineGraphonGame β ξ₀
  have hB :
      (⟨fun t ↦ backwardOperator (printedCosineGraphonGame β ξ₀) zero_le_one 0 t
          ((printedCosineGraphonGame β ξ₀).controlOp 0 default t (u default)),
        by fun_prop⟩ : C(Icc (0 : ℝ) 1, SpatialL2 0 1)) =
      ⟨fun t ↦ (2 * (1 - (t : ℝ))) • (-cosineGraphonOp (u 0)), by fun_prop⟩ +
        ContinuousMap.const _ ((2 : ℝ) • (u 0)) := by
    refine ContinuousMap.ext fun t ↦ ?_
    rw [hbw]
    simp only [ContinuousMap.add_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply,
      printedCosineGraphonGame, neg_apply, ContinuousLinearMap.id_apply,
      sub_apply, smul_apply, map_neg, smul_neg]
    abel
  have hF :
      (⟨fun t ↦ (printedCosineGraphonGame β ξ₀).runningControlPayoff 0 t (u 0),
        by fun_prop⟩ : C(Icc (0 : ℝ) 1, SpatialL2 0 1)) = ContinuousMap.const _ (u 0) := by
    refine ContinuousMap.ext fun _ ↦ ?_
    simp [printedCosineGraphonGame]
  rw [hB, hF, iccIntegral_add, iccIntegral_const, iccIntegral_const,
    iccIntegral_two_one_sub_smul]
  simp
  module

private lemma backwardOperator_cosineGraphonGame (β : ℝ) :
    backwardOperator (cosineGraphonGame β) zero_le_one 0 =
      ⟨fun t ↦ (2 * (1 - (t : ℝ))) • cosineGraphonOp, by fun_prop⟩ := by
  symm
  refine eq_backwardOperator_of_isBackwardStrongSolution ?_
  rw [isBackwardStrongSolution_iff_iccIntegral]
  intro t
  have hdrift : backwardDriftCurve (cosineGraphonGame β) 0
      ⟨fun τ ↦ (2 * (1 - (τ : ℝ))) • cosineGraphonOp, by fun_prop⟩ =
      ContinuousMap.const _ ((2 : ℝ) • cosineGraphonOp) := by
    refine ContinuousMap.ext fun τ ↦ ?_
    simp [backwardDriftCurve_apply, cosineGraphonGame]
  rw [hdrift, iccIntegral_const, sub_smul]
  refine ContinuousLinearMap.ext fun η ↦ ?_
  simp only [ContinuousMap.coe_mk, sub_apply, smul_apply, cosineGraphonGame, zero_add]
  module

/-- Exact formula `P = I + W_2` for `nneGameOperator (cosineGraphonGame β) zero_le_one`. -/
theorem nneGameOperator_cosineGraphonGame (β : ℝ) :
    nneGameOperator (cosineGraphonGame β) zero_le_one =
      ((PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin 1 ↦ SpatialL2 0 1)).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi fun _ ↦
          ((ContinuousLinearMap.id ℝ (SpatialL2 0 1) + cosineGraphonOp)).comp
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ SpatialL2 0 1) 0)) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  rw [nneGameOperator_apply_coord, Finset.univ_unique, Finset.sum_singleton]
  have hi0 : ((fun i : Fin 1 ↦ i) ⟨0, Nat.le_refl 1⟩) = 0 := rfl
  simp only [hi0]
  have hbw := backwardOperator_cosineGraphonGame β
  have hB :
      (⟨fun t ↦ backwardOperator (cosineGraphonGame β) zero_le_one 0 t
          ((cosineGraphonGame β).controlOp 0 default t (u default)),
        by fun_prop⟩ : C(Icc (0 : ℝ) 1, SpatialL2 0 1)) =
      ⟨fun t ↦ (2 * (1 - (t : ℝ))) • cosineGraphonOp (u 0), by fun_prop⟩ := by
    refine ContinuousMap.ext fun t ↦ ?_
    rw [hbw]
    simp [cosineGraphonGame]
  have hF :
      (⟨fun t ↦ (cosineGraphonGame β).runningControlPayoff 0 t (u 0),
        by fun_prop⟩ : C(Icc (0 : ℝ) 1, SpatialL2 0 1)) = ContinuousMap.const _ (u 0) := by
    refine ContinuousMap.ext fun _ ↦ ?_
    simp [cosineGraphonGame]
  rw [hB, hF, iccIntegral_const, iccIntegral_two_one_sub_smul]
  simp [add_comm]

/-- Exact formula `Q = repairedCosineDrift β` for `gamePayoffConst (cosineGraphonGame β)
zero_le_one`. -/
theorem gamePayoffConst_cosineGraphonGame (β : ℝ) :
    gamePayoffConst (cosineGraphonGame β) zero_le_one =
      WithLp.toLp 2 (fun _ ↦ repairedCosineDrift β) := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  rw [gamePayoffConst_apply]
  have hbw := backwardOperator_cosineGraphonGame β
  have hdrift :
      (⟨fun t ↦ backwardOperator (cosineGraphonGame β) zero_le_one 0 t
          ((cosineGraphonGame β).drift 0 t), by fun_prop⟩ : C(Icc (0 : ℝ) 1, SpatialL2 0 1)) =
      ⟨fun t ↦ (2 * (1 - (t : ℝ))) • (-sinPiL2), by fun_prop⟩ := by
    refine ContinuousMap.ext fun t ↦ ?_
    rw [hbw]
    simp only [ContinuousMap.coe_mk, cosineGraphonGame, ContinuousMap.const_apply, smul_apply,
      map_neg, cosineGraphonOp_sinPiL2, smul_neg]
  change (cosineGraphonGame β).basePayoff 0 +
      ((backwardOperator (cosineGraphonGame β) zero_le_one 0) ⟨0, left_mem_Icc.mpr zero_le_one⟩)
        ((cosineGraphonGame β).initDemand 0) +
      iccIntegral zero_le_one
        (⟨fun t ↦ backwardOperator (cosineGraphonGame β) zero_le_one 0 t
            ((cosineGraphonGame β).drift 0 t), by fun_prop⟩ : C(Icc (0 : ℝ) 1, SpatialL2 0 1))
        0 1 = repairedCosineDrift β
  rw [hdrift, iccIntegral_two_one_sub_smul]
  simp only [cosineGraphonGame, map_zero, add_zero, repairedCosineDrift]
  abel

/-- Explicit value function `(I + W_2) u_* + Q_{\mathrm{rep}}` equals
`β + max (-π cos(π x)) 0` a.e. on `[0, 1]`. -/
theorem payoff_cosineEquilibriumDensity_coeFn (β : ℝ) :
    ((nneGameOperator (cosineGraphonGame β) zero_le_one
        (WithLp.toLp 2 fun _ ↦ cosineEquilibriumDensity) +
      gamePayoffConst (cosineGraphonGame β) zero_le_one) 0 : ℝ → ℝ) =ᵐ[spatialMeasure 0 1]
      fun x ↦ β + max (-π * Real.cos (π * x)) 0 := by
  have heq : (nneGameOperator (cosineGraphonGame β) zero_le_one
        (WithLp.toLp 2 fun _ ↦ cosineEquilibriumDensity) +
      gamePayoffConst (cosineGraphonGame β) zero_le_one) 0 =
      (cosineEquilibriumDensity - π • cosPiL2) + constL2 0 1 β := by
    rw [PiLp.add_apply, nneGameOperator_cosineGraphonGame, gamePayoffConst_cosineGraphonGame]
    simp [inner_cosPiL2_cosineEquilibriumDensity, inner_sinPiL2_cosineEquilibriumDensity,
      repairedCosineDrift]
    module
  rw [heq]
  filter_upwards [Lp.coeFn_add (cosineEquilibriumDensity - π • cosPiL2) (constL2 0 1 β),
    Lp.coeFn_sub cosineEquilibriumDensity (π • cosPiL2), Lp.coeFn_smul π cosPiL2,
    coeFn_cosineEquilibriumDensity, coeFn_cosPiL2, coeFn_constL2 0 1 β] with
    x hadd hsub hsmul hu hcos hbeta
  have hadd' : (((cosineEquilibriumDensity - π • cosPiL2) + constL2 0 1 β : SpatialL2 0 1) :
      ℝ → ℝ) x = ((cosineEquilibriumDensity - π • cosPiL2 : SpatialL2 0 1) : ℝ → ℝ) x +
      constL2 0 1 β x := hadd
  have hsub' : ((cosineEquilibriumDensity - π • cosPiL2 : SpatialL2 0 1) : ℝ → ℝ) x =
      cosineEquilibriumDensity x - (π • cosPiL2 : SpatialL2 0 1) x := hsub
  have hsmul' : (π • cosPiL2 : SpatialL2 0 1) x = π * cosPiL2 x := hsmul
  rw [hadd', hsub', hsmul', hu, hcos, hbeta]
  rcases le_total (π * Real.cos (π * x)) 0 with hle | hge
  · rw [max_eq_right hle, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left hge, max_eq_right (by linarith)]
    ring

/-- Coercivity (`IsCoerciveOperator 1 P`), self-adjointness, and full potentiality of
`cosineGraphonGame β`. -/
theorem isCoerciveOperator_cosineGraphonGame (β : ℝ) :
    IsCoerciveOperator 1 (nneGameOperator (cosineGraphonGame β) zero_le_one) := by
  rw [isCoerciveOperator_iff]
  intro Z
  rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Finset.sum_singleton, PiLp.inner_apply,
    Finset.univ_unique, Finset.sum_singleton, nneGameOperator_cosineGraphonGame, one_mul]
  simpa using norm_sq_le_inner_id_add_cosineGraphonOp (Z 0)

theorem isSelfAdjoint_nneGameOperator_cosineGraphonGame (β : ℝ) :
    ∀ x y, ⟪nneGameOperator (cosineGraphonGame β) zero_le_one x, y⟫ =
      ⟪x, nneGameOperator (cosineGraphonGame β) zero_le_one y⟫ := by
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton,
    Finset.sum_singleton, nneGameOperator_cosineGraphonGame]
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp isSelfAdjoint_cosineGraphonOp
  change ⟪(ContinuousLinearMap.id ℝ (SpatialL2 0 1) + cosineGraphonOp) (x 0), y 0⟫ =
    ⟪x 0, (ContinuousLinearMap.id ℝ (SpatialL2 0 1) + cosineGraphonOp) (y 0)⟫
  simp only [add_apply, ContinuousLinearMap.id_apply, inner_add_left, inner_add_right]
  exact congrArg (⟪x 0, y 0⟫ + ·) (hsym (x 0) (y 0))

theorem isFullPotentialGame_cosineGraphonGame (β : ℝ) :
    IsFullPotentialGame 0 1 (payoffVector (cosineGraphonGame β) zero_le_one) :=
  isFullPotentialGame_payoffVector_of_isSelfAdjoint (cosineGraphonGame β) zero_le_one
    (isSelfAdjoint_nneGameOperator_cosineGraphonGame β)

/-- Verification that `u_* = max (π cos(π x)) 0` is the unique `IsNNEVI` (and `IsStrongNNE`)
equilibrium of `cosineGraphonGame β`, with value function `β + max (-π cos(π x)) 0` and
OWAP `β`. -/
theorem isNNEVI_cosineEquilibriumDensity (β : ℝ) :
    IsNNEVI (cosineGraphonGame β) zero_le_one (WithLp.toLp 2 fun _ ↦ cosineEquilibriumDensity) := by
  rw [← isComponentwiseNNEVI_iff_isNNEVI, isComponentwiseNNEVI_iff_isStrongNNE, isStrongNNE_iff]
  refine ⟨mem_admissibleMarketSet_iff.mpr fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    exact cosineEquilibriumDensity_mem
  · fin_cases i
    have hV : marketPayoff (cosineGraphonGame β) zero_le_one
        (WithLp.toLp 2 fun _ ↦ cosineEquilibriumDensity) 0 =
        (nneGameOperator (cosineGraphonGame β) zero_le_one
          (WithLp.toLp 2 fun _ ↦ cosineEquilibriumDensity) +
        gamePayoffConst (cosineGraphonGame β) zero_le_one) 0 := by
      rw [marketPayoff_eq_nneGameOperator_add, PiLp.add_apply]
    have hwap : ⟪marketPayoff (cosineGraphonGame β) zero_le_one
        (WithLp.toLp 2 fun _ ↦ cosineEquilibriumDensity) 0, cosineEquilibriumDensity⟫ = β := by
      rw [hV, L2.inner_def]
      have hae : (fun x ↦ ⟪((nneGameOperator (cosineGraphonGame β) zero_le_one
            (WithLp.toLp 2 fun _ ↦ cosineEquilibriumDensity) +
            gamePayoffConst (cosineGraphonGame β) zero_le_one) 0 : ℝ → ℝ) x,
            (cosineEquilibriumDensity : ℝ → ℝ) x⟫) =ᵐ[spatialMeasure 0 1]
          fun x ↦ β * cosineEquilibriumDensity x := by
        filter_upwards [payoff_cosineEquilibriumDensity_coeFn β,
          coeFn_cosineEquilibriumDensity] with x hx hu
        simp only [RCLike.inner_apply, conj_trivial, hx, hu]
        rcases le_total (π * Real.cos (π * x)) 0 with hle | hge
        · rw [max_eq_right hle]
          ring
        · rw [max_eq_right (by linarith : -π * Real.cos (π * x) ≤ 0), add_zero]
          ring
      rw [integral_congr_ae hae, integral_const_mul]
      change β * ∫ x in Icc (0 : ℝ) 1, cosineEquilibriumDensity x = β
      rw [admissibleDensitySet_integral_eq_one cosineEquilibriumDensity_mem, mul_one]
    change ∀ᵐ x ∂spatialMeasure 0 1,
      ⟪marketPayoff (cosineGraphonGame β) zero_le_one
        (WithLp.toLp 2 fun _ ↦ cosineEquilibriumDensity) 0, cosineEquilibriumDensity⟫ ≤
      (marketPayoff (cosineGraphonGame β) zero_le_one
        (WithLp.toLp 2 fun _ ↦ cosineEquilibriumDensity) 0 : ℝ → ℝ) x
    rw [hwap, hV]
    filter_upwards [payoff_cosineEquilibriumDensity_coeFn β] with x hx
    rw [hx]
    linarith [le_max_right (-π * Real.cos (π * x)) 0]

theorem existsUnique_isNNEVI_cosineGraphonGame (β : ℝ) :
    ∃! u : MarketL2 0 1 1, IsNNEVI (cosineGraphonGame β) zero_le_one u :=
  existsUnique_isNNEVI zero_lt_one (cosineGraphonGame β) zero_le_one one_pos
    (isCoerciveOperator_cosineGraphonGame β)

private noncomputable def quarterIntervalDensity : MarketL2 0 1 1 :=
  WithLp.toLp 2 fun _ ↦
    indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Icc (1 / 4 : ℝ) (1 / 2)))
      (measure_ne_top (spatialMeasure 0 1) _) 4

private lemma quarterIntervalDensity_mem :
    quarterIntervalDensity ∈ admissibleMarketSet 0 1 1 := by
  rw [mem_admissibleMarketSet_iff]
  intro i
  fin_cases i
  rw [mem_admissibleDensitySet_iff, inner_constL2_one_right]
  have hae : (quarterIntervalDensity 0 : ℝ → ℝ) =ᵐ[spatialMeasure 0 1]
      (Icc (1 / 4 : ℝ) (1 / 2)).indicator (fun _ ↦ 4) :=
    indicatorConstLp_coeFn (hs := measurableSet_Icc)
      (hμs := measure_ne_top (spatialMeasure 0 1) _)
  refine ⟨?_, ?_⟩
  · change ∫ x, (quarterIntervalDensity 0 : ℝ → ℝ) x ∂spatialMeasure 0 1 = 1
    rw [integral_congr_ae hae, integral_indicator measurableSet_Icc, MeasureTheory.integral_const,
      smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
    have hinter : Icc (1 / 4 : ℝ) (1 / 2) ∩ Icc (0 : ℝ) 1 = Icc (1 / 4 : ℝ) (1 / 2) :=
      inter_eq_left.mpr (Icc_subset_Icc (by norm_num) (by norm_num))
    rw [Measure.restrict_apply measurableSet_Icc, hinter, Real.volume_Icc]
    norm_num
  · change ∀ᵐ x ∂spatialMeasure 0 1, 0 ≤ (quarterIntervalDensity 0 : ℝ → ℝ) x
    filter_upwards [hae] with x hx
    rw [hx]
    by_cases hxS : x ∈ Icc (1 / 4 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hxS]
      norm_num
    · rw [Set.indicator_of_notMem hxS]

private lemma integral_sub_quarterIntervalDensity_cosineEquilibrium :
    ∫ x in Icc (0 : ℝ) 1, (quarterIntervalDensity 0 - cosineEquilibriumDensity) x = 0 := by
  change ∫ x, (quarterIntervalDensity 0 - cosineEquilibriumDensity) x ∂spatialMeasure 0 1 = 0
  have hsub_int : ∫ x, (quarterIntervalDensity 0 - cosineEquilibriumDensity) x ∂spatialMeasure 0 1 =
      ∫ x, quarterIntervalDensity 0 x ∂spatialMeasure 0 1 -
        ∫ x, cosineEquilibriumDensity x ∂spatialMeasure 0 1 := by
    rw [← integral_sub (integrable_spatialL2 0 1 (quarterIntervalDensity 0))
      (integrable_spatialL2 0 1 cosineEquilibriumDensity)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (quarterIntervalDensity 0) cosineEquilibriumDensity] with x hx
    exact hx
  have hq : ∫ x, quarterIntervalDensity 0 x ∂spatialMeasure 0 1 = 1 :=
    admissibleDensitySet_integral_eq_one
      ((mem_admissibleMarketSet_iff.mp quarterIntervalDensity_mem) 0)
  have hc : ∫ x, cosineEquilibriumDensity x ∂spatialMeasure 0 1 = 1 :=
    admissibleDensitySet_integral_eq_one cosineEquilibriumDensity_mem
  rw [hsub_int, hq, hc, sub_self]

/-- Errata Item 3 (VI-level): with the printed `Q_{\mathrm{printed}}(x) = β - (5π/4) cos(π x) -
(1/2) sin(π x)` and `P = I + W_2`, the target density `u_* = max (π cos(π x)) 0` fails the
variational inequality. -/
theorem not_isNNEVI_printed_cosineGraphon_vi (β : ℝ) :
    ¬ GameTheory.IsVariationalInequalitySol (admissibleMarketSet 0 1 1)
      (fun z ↦ WithLp.toLp 2 fun _ ↦
        (ContinuousLinearMap.id ℝ (SpatialL2 0 1) + cosineGraphonOp) (z 0) +
          printedCosineDrift β)
      (WithLp.toLp 2 fun _ ↦ cosineEquilibriumDensity) := by
  intro hvi
  have hineq := (GameTheory.isVariationalInequalitySol_iff.mp hvi).2
    quarterIntervalDensity quarterIntervalDensity_mem
  rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton, PiLp.sub_apply] at hineq
  have hV_eq : (ContinuousLinearMap.id ℝ (SpatialL2 0 1) + cosineGraphonOp)
        cosineEquilibriumDensity + printedCosineDrift β =
      (cosineEquilibriumDensity - (3 * π / 4) • cosPiL2 + (1 / 2 : ℝ) • sinPiL2) +
        constL2 0 1 β := by
    simp only [add_apply, ContinuousLinearMap.id_apply,
      cosineGraphonOp_cosineEquilibriumDensity, printedCosineDrift]
    module
  change 0 ≤ ⟪(ContinuousLinearMap.id ℝ (SpatialL2 0 1) + cosineGraphonOp)
      cosineEquilibriumDensity + printedCosineDrift β,
      quarterIntervalDensity 0 - cosineEquilibriumDensity⟫ at hineq
  rw [hV_eq, inner_add_left, inner_constL2_left,
    integral_sub_quarterIntervalDensity_cosineEquilibrium, mul_zero, add_zero] at hineq
  have h1 : ⟪cosineEquilibriumDensity - (3 * π / 4) • cosPiL2 + (1 / 2 : ℝ) • sinPiL2,
      cosineEquilibriumDensity⟫ = (π ^ 2) / 16 + 1 / 4 := by
    rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      norm_cosineEquilibriumDensity_sq, inner_cosPiL2_cosineEquilibriumDensity,
      inner_sinPiL2_cosineEquilibriumDensity]
    ring
  have h2 : ⟪cosineEquilibriumDensity - (3 * π / 4) • cosPiL2 + (1 / 2 : ℝ) • sinPiL2,
      quarterIntervalDensity 0⟫ < (π ^ 2) / 16 + 1 / 4 := by
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪((cosineEquilibriumDensity - (3 * π / 4) • cosPiL2 +
          (1 / 2 : ℝ) • sinPiL2 : SpatialL2 0 1) : ℝ → ℝ) x,
          (quarterIntervalDensity 0 : ℝ → ℝ) x⟫) =ᵐ[spatialMeasure 0 1]
        (Icc (1 / 4 : ℝ) (1 / 2)).indicator
          (fun x ↦ 4 * ((π / 4) * Real.cos (π * x) + (1 / 2) * Real.sin (π * x))) := by
      filter_upwards [Lp.coeFn_add (cosineEquilibriumDensity - (3 * π / 4) • cosPiL2)
          ((1 / 2 : ℝ) • sinPiL2),
        Lp.coeFn_sub cosineEquilibriumDensity ((3 * π / 4) • cosPiL2),
        Lp.coeFn_smul (3 * π / 4) cosPiL2, Lp.coeFn_smul (1 / 2 : ℝ) sinPiL2,
        coeFn_cosineEquilibriumDensity, coeFn_cosPiL2, coeFn_sinPiL2,
        (indicatorConstLp_coeFn (hs := measurableSet_Icc)
          (hμs := measure_ne_top (spatialMeasure 0 1) _) :
          (indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Icc (1 / 4 : ℝ) (1 / 2)))
            (measure_ne_top (spatialMeasure 0 1) _) 4 : ℝ → ℝ) =ᵐ[spatialMeasure 0 1]
            (Icc (1 / 4 : ℝ) (1 / 2)).indicator (fun _ ↦ 4))] with
        x hadd hsub hsm1 hsm2 hu hcos hsin hZ
      simp only [RCLike.inner_apply, conj_trivial, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at hadd hsub hsm1 hsm2 ⊢
      have hZq : (quarterIntervalDensity 0 : ℝ → ℝ) x =
          (Icc (1 / 4 : ℝ) (1 / 2)).indicator (fun _ ↦ 4) x := hZ
      rw [hZq, hadd, hsub, hsm1, hsm2, hu, hcos, hsin]
      by_cases hxS : x ∈ Icc (1 / 4 : ℝ) (1 / 2)
      · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS]
        have harg : π * x ∈ Icc (-(π / 2)) (π / 2) :=
          ⟨by nlinarith [Real.pi_pos, hxS.1], by nlinarith [Real.pi_pos, hxS.2]⟩
        rw [max_eq_left (mul_nonneg Real.pi_pos.le (Real.cos_nonneg_of_mem_Icc harg))]
        ring
      · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxS, zero_mul]
    change ∫ x, ⟪((cosineEquilibriumDensity - (3 * π / 4) • cosPiL2 +
          (1 / 2 : ℝ) • sinPiL2 : SpatialL2 0 1) : ℝ → ℝ) x,
          (quarterIntervalDensity 0 : ℝ → ℝ) x⟫ ∂spatialMeasure 0 1 < (π ^ 2) / 16 + 1 / 4
    rw [integral_congr_ae hae, integral_indicator measurableSet_Icc, Measure.restrict_restrict
      measurableSet_Icc]
    have hinter : Icc (1 / 4 : ℝ) (1 / 2) ∩ Icc (0 : ℝ) 1 = Icc (1 / 4 : ℝ) (1 / 2) :=
      inter_eq_left.mpr (Icc_subset_Icc (by norm_num) (by norm_num))
    rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
    have hval : ∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ),
        4 * ((π / 4) * Real.cos (π * x) + (1 / 2) * Real.sin (π * x)) =
        1 - Real.sqrt 2 / 2 + Real.sqrt 2 / π := by
      have hlin : (fun x : ℝ ↦ 4 * ((π / 4) * Real.cos (π * x) + (1 / 2) * Real.sin (π * x))) =
          fun x ↦ π * Real.cos (π * x) + 2 * Real.sin (π * x) := by
        ext x
        ring
      have hc1 : Continuous fun x : ℝ ↦ π * Real.cos (π * x) := by fun_prop
      have hc2 : Continuous fun x : ℝ ↦ 2 * Real.sin (π * x) := by fun_prop
      rw [hlin, intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) (1 / 4) (1 / 2))
        (hc2.intervalIntegrable (μ := volume) (1 / 4) (1 / 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left Real.cos Real.pi_ne_zero,
        intervalIntegral.integral_comp_mul_left Real.sin Real.pi_ne_zero]
      simp only [show π * (1 / 4 : ℝ) = π / 4 by ring, show π * (1 / 2 : ℝ) = π / 2 by ring,
        integral_cos, integral_sin, Real.sin_pi_div_two, Real.cos_pi_div_two,
        Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hpi : π * π⁻¹ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
      field_simp [Real.pi_ne_zero]
      linear_combination (2 * Real.sqrt 2 - π * Real.sqrt 2 + 2 * π) * hpi
    rw [hval]
    have hpi1 : 3.14 < π := Real.pi_gt_d2
    have hpi2 : π < 3.15 := Real.pi_lt_d2
    have hsq1 : 1.41 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hsq2 : Real.sqrt 2 < 1.42 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hmul : (1 - Real.sqrt 2 / 2 + Real.sqrt 2 / π) * π < (π ^ 2 / 16 + 1 / 4) * π := by
      have hclear : (1 - Real.sqrt 2 / 2 + Real.sqrt 2 / π) * π =
          (1 - Real.sqrt 2 / 2) * π + Real.sqrt 2 := by
        field_simp [Real.pi_ne_zero]
      rw [hclear]
      nlinarith
    exact lt_of_mul_lt_mul_right hmul Real.pi_pos.le
  rw [inner_sub_right] at hineq
  linarith

/-- Errata Item 3 (Game-level): on `printedCosineGraphonGame β 0`, `u_* = max (π cos(π x)) 0`
also fails `IsNNEVI` (since the printed terminal term `-2 X(1)` yields `P = 3 I - W_2` rather
than `I + W_2`, and `Q` equals `printedCosineDrift β` rather than `repairedCosineDrift β`). -/
theorem not_isNNEVI_printed_cosineGraphon_game (β : ℝ) :
    ¬ IsNNEVI (printedCosineGraphonGame β 0) zero_le_one
      (WithLp.toLp 2 fun _ ↦ cosineEquilibriumDensity) := by
  intro hnne
  rw [isNNEVI_iff] at hnne
  have hineq := hnne.2 quarterIntervalDensity quarterIntervalDensity_mem
  rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton, PiLp.add_apply, PiLp.sub_apply]
    at hineq
  have hQ0 : gamePayoffConst (printedCosineGraphonGame β 0) zero_le_one 0 =
      printedCosineDrift β := by
    rw [gamePayoffConst_apply]
    have hbw := backwardOperator_printedCosineGraphonGame β 0
    have hdrift : (⟨fun t ↦ backwardOperator (printedCosineGraphonGame β 0) zero_le_one 0 t
          ((printedCosineGraphonGame β 0).drift 0 t), by fun_prop⟩ :
          C(Icc (0 : ℝ) 1, SpatialL2 0 1)) =
        ⟨fun t ↦ (2 * (1 - (t : ℝ))) • ((1 / 2 : ℝ) • sinPiL2), by fun_prop⟩ +
          ContinuousMap.const _ (-sinPiL2) := by
      refine ContinuousMap.ext fun t ↦ ?_
      rw [hbw]
      simp only [ContinuousMap.add_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply,
        printedCosineGraphonGame, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul,
        cosineGraphonOp_sinPiL2]
      module
    change (printedCosineGraphonGame β 0).basePayoff 0 +
        ((backwardOperator (printedCosineGraphonGame β 0) zero_le_one 0)
          ⟨0, left_mem_Icc.mpr zero_le_one⟩) ((printedCosineGraphonGame β 0).initDemand 0) +
        iccIntegral zero_le_one
          (⟨fun t ↦ backwardOperator (printedCosineGraphonGame β 0) zero_le_one 0 t
              ((printedCosineGraphonGame β 0).drift 0 t), by fun_prop⟩ :
            C(Icc (0 : ℝ) 1, SpatialL2 0 1)) 0 1 = printedCosineDrift β
    rw [hdrift, iccIntegral_add, iccIntegral_const, iccIntegral_two_one_sub_smul]
    simp only [printedCosineGraphonGame, map_zero, add_zero, printedCosineDrift]
    module
  have hP0 : nneGameOperator (printedCosineGraphonGame β 0) zero_le_one
        (WithLp.toLp 2 fun _ ↦ cosineEquilibriumDensity) 0 =
      (3 : ℝ) • cosineEquilibriumDensity - (π / 2) • cosPiL2 - sinPiL2 := by
    rw [nneGameOperator_printedCosineGraphonGame]
    simp [inner_cosPiL2_cosineEquilibriumDensity, inner_sinPiL2_cosineEquilibriumDensity]
    module
  change 0 ≤ ⟪nneGameOperator (printedCosineGraphonGame β 0) zero_le_one
      (WithLp.toLp 2 fun _ ↦ cosineEquilibriumDensity) 0 +
      gamePayoffConst (printedCosineGraphonGame β 0) zero_le_one 0,
      quarterIntervalDensity 0 - cosineEquilibriumDensity⟫ at hineq
  rw [hP0, hQ0] at hineq
  have hV_eq : ((3 : ℝ) • cosineEquilibriumDensity - (π / 2) • cosPiL2 - sinPiL2) +
        printedCosineDrift β =
      ((3 : ℝ) • cosineEquilibriumDensity - (7 * π / 4) • cosPiL2 - (3 / 2 : ℝ) • sinPiL2) +
        constL2 0 1 β := by
    simp only [printedCosineDrift]
    module
  rw [hV_eq, inner_add_left, inner_constL2_left,
    integral_sub_quarterIntervalDensity_cosineEquilibrium, mul_zero, add_zero,
    inner_sub_right] at hineq
  have h1 : ⟪(3 : ℝ) • cosineEquilibriumDensity - (7 * π / 4) • cosPiL2 - (3 / 2 : ℝ) • sinPiL2,
      cosineEquilibriumDensity⟫ = (5 * π ^ 2) / 16 - 3 / 4 := by
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, norm_cosineEquilibriumDensity_sq,
      inner_cosPiL2_cosineEquilibriumDensity, inner_sinPiL2_cosineEquilibriumDensity]
    ring
  have h2 : ⟪(3 : ℝ) • cosineEquilibriumDensity - (7 * π / 4) • cosPiL2 - (3 / 2 : ℝ) • sinPiL2,
      quarterIntervalDensity 0⟫ < (5 * π ^ 2) / 16 - 3 / 4 := by
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪(((3 : ℝ) • cosineEquilibriumDensity - (7 * π / 4) • cosPiL2 -
          (3 / 2 : ℝ) • sinPiL2 : SpatialL2 0 1) : ℝ → ℝ) x,
          (quarterIntervalDensity 0 : ℝ → ℝ) x⟫) =ᵐ[spatialMeasure 0 1]
        (Icc (1 / 4 : ℝ) (1 / 2)).indicator
          (fun x ↦ 5 * π * Real.cos (π * x) - 6 * Real.sin (π * x)) := by
      filter_upwards [Lp.coeFn_sub ((3 : ℝ) • cosineEquilibriumDensity - (7 * π / 4) • cosPiL2)
          ((3 / 2 : ℝ) • sinPiL2),
        Lp.coeFn_sub ((3 : ℝ) • cosineEquilibriumDensity) ((7 * π / 4) • cosPiL2),
        Lp.coeFn_smul (3 : ℝ) cosineEquilibriumDensity,
        Lp.coeFn_smul (7 * π / 4) cosPiL2, Lp.coeFn_smul (3 / 2 : ℝ) sinPiL2,
        coeFn_cosineEquilibriumDensity, coeFn_cosPiL2, coeFn_sinPiL2,
        (indicatorConstLp_coeFn (hs := measurableSet_Icc)
          (hμs := measure_ne_top (spatialMeasure 0 1) _) :
          (indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Icc (1 / 4 : ℝ) (1 / 2)))
            (measure_ne_top (spatialMeasure 0 1) _) 4 : ℝ → ℝ) =ᵐ[spatialMeasure 0 1]
            (Icc (1 / 4 : ℝ) (1 / 2)).indicator (fun _ ↦ 4))] with
        x hsub1 hsub2 hsm0 hsm1 hsm2 hu hcos hsin hZ
      simp only [RCLike.inner_apply, conj_trivial, hsub1, hsub2, hsm0, hsm1, hsm2,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu, hcos, hsin]
      have hZq : (quarterIntervalDensity 0 : ℝ → ℝ) x =
          (Icc (1 / 4 : ℝ) (1 / 2)).indicator (fun _ ↦ 4) x := hZ
      rw [hZq]
      by_cases hxS : x ∈ Icc (1 / 4 : ℝ) (1 / 2)
      · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS]
        have harg : π * x ∈ Icc (-(π / 2)) (π / 2) :=
          ⟨by nlinarith [Real.pi_pos, hxS.1], by nlinarith [Real.pi_pos, hxS.2]⟩
        rw [max_eq_left (mul_nonneg Real.pi_pos.le (Real.cos_nonneg_of_mem_Icc harg))]
        ring
      · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxS, zero_mul]
    change ∫ x, ⟪(((3 : ℝ) • cosineEquilibriumDensity - (7 * π / 4) • cosPiL2 -
          (3 / 2 : ℝ) • sinPiL2 : SpatialL2 0 1) : ℝ → ℝ) x,
          (quarterIntervalDensity 0 : ℝ → ℝ) x⟫ ∂spatialMeasure 0 1 < (5 * π ^ 2) / 16 - 3 / 4
    rw [integral_congr_ae hae, integral_indicator measurableSet_Icc, Measure.restrict_restrict
      measurableSet_Icc]
    have hinter : Icc (1 / 4 : ℝ) (1 / 2) ∩ Icc (0 : ℝ) 1 = Icc (1 / 4 : ℝ) (1 / 2) :=
      inter_eq_left.mpr (Icc_subset_Icc (by norm_num) (by norm_num))
    rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
    have hval : ∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ),
        (5 * π * Real.cos (π * x) - 6 * Real.sin (π * x)) =
        5 - 5 * Real.sqrt 2 / 2 - 3 * Real.sqrt 2 / π := by
      have hc1 : Continuous fun x : ℝ ↦ 5 * π * Real.cos (π * x) := by fun_prop
      have hc2 : Continuous fun x : ℝ ↦ 6 * Real.sin (π * x) := by fun_prop
      rw [intervalIntegral.integral_sub (hc1.intervalIntegrable (μ := volume) (1 / 4) (1 / 2))
        (hc2.intervalIntegrable (μ := volume) (1 / 4) (1 / 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left Real.cos Real.pi_ne_zero,
        intervalIntegral.integral_comp_mul_left Real.sin Real.pi_ne_zero]
      simp only [show π * (1 / 4 : ℝ) = π / 4 by ring, show π * (1 / 2 : ℝ) = π / 2 by ring,
        integral_cos, integral_sin, Real.sin_pi_div_two, Real.cos_pi_div_two,
        Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hpi : π * π⁻¹ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
      field_simp [Real.pi_ne_zero]
      linear_combination (-6 * Real.sqrt 2 - 5 * π * Real.sqrt 2 + 10 * π) * hpi
    rw [hval]
    have hpi1 : 3.14 < π := Real.pi_gt_d2
    have hsq1 : 1.41 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hdiv_pos : 0 < 3 * Real.sqrt 2 / π := by positivity
    nlinarith
  linarith

end Papers.arxiv_2508_07623
