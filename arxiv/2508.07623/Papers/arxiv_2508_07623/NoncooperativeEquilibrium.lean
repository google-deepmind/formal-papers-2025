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

public import Papers.arxiv_2508_07623.GameOperators
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Existence, Uniqueness, and Projected Contraction Iteration for Noncooperative Equilibria

This module formalizes the existence, uniqueness, full-potential structure, and projected
contraction iteration for noncooperative Nash equilibria (NNEs) of infinite-dimensional differential
games with density constraints, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_07623.IsIDDVISolution`,
  `Papers.arxiv_2508_07623.exists_isIDDVISolution_iff_isComponentwiseNNEVI`,
  `Papers.arxiv_2508_07623.isComponentwiseNNEVI_iff_isStrongNNE`,
  `Papers.arxiv_2508_07623.IsComponentwiseNNEVI.isNNE`,
  `Papers.arxiv_2508_07623.ae_eq_wap_of_isNNE`:
  ID-DVI system characterization, unconditional equivalence between componentwise variational
  inequalities and the strengthened global a.e. equilibrium condition, deduction of `IsNNE`, and the
  indifference identity on positive-density supports.
- `Papers.arxiv_2508_07623.nneErrataCounterexampleGame`,
  `Papers.arxiv_2508_07623.errataCounterexampleDensity`,
  `Papers.arxiv_2508_07623.isCoerciveOperator_nneErrataCounterexampleGame`,
  `Papers.arxiv_2508_07623.isNNE_errataCounterexampleDensity`,
  `Papers.arxiv_2508_07623.not_isComponentwiseNNEVI_errataCounterexampleDensity`,
  `Papers.arxiv_2508_07623.exists_ne_isNNE_nneErrataCounterexampleGame`:
  explicit coercive differential game witnessing non-equivalence of `IsNNE` and
  `IsComponentwiseNNEVI` as well as non-uniqueness of `IsNNE` under positive-definite `P`.
- `Papers.arxiv_2508_07623.quadraticPotential`,
  `Papers.arxiv_2508_07623.hasFDerivAt_quadraticPotential`,
  `Papers.arxiv_2508_07623.isFullPotentialGame_payoffVector_of_isSelfAdjoint`,
  `Papers.arxiv_2508_07623.isNNEVI_of_isMinOn_quadraticPotential`,
  `Papers.arxiv_2508_07623.isNNEVI_iff_isMinOn_quadraticPotential`,
  `Papers.arxiv_2508_07623.negPotentialCounterexampleGame`,
  `Papers.arxiv_2508_07623.not_isMinOn_negPotentialCounterexampleGame`,
  `Papers.arxiv_2508_07623.isComponentwiseNNEVI_iff_isNNEVI`:
  quadratic full potential for self-adjoint `P`, unconditional minimizer-to-VI implication,
  full equivalence under positive semidefiniteness, counterexample without semidefiniteness,
  and equivalence of componentwise and product VIs.
- `Papers.arxiv_2508_07623.projAffineStep`, `Papers.arxiv_2508_07623.projAffineIterSeq`,
  `Papers.arxiv_2508_07623.nneStepMap`, `Papers.arxiv_2508_07623.nneIterSeq`,
  `Papers.arxiv_2508_07623.contractingWith_projAffineStep`,
  `Papers.arxiv_2508_07623.existsUnique_isNNEVI`,
  `Papers.arxiv_2508_07623.existsUnique_isStrongNNE`,
  `Papers.arxiv_2508_07623.tendsto_nneIterSeq`:
  reusable operator-parametric projected contraction theory, unique existence of variational
  inequality and strengthened NNE solutions, and geometric convergence of fixed-point iterates.

## Source correspondence

Anchored to `Gou-2025_Cournot_game.tex` (`arXiv:2508.07623v2`):

- Section 3.1, Eq. (9), and Theorem 3.1:
  `IsIDDVISolution`, `exists_isIDDVISolution_iff_isComponentwiseNNEVI`,
  `isComponentwiseNNEVI_iff_isStrongNNE`, `IsComponentwiseNNEVI.isNNE`, `ae_eq_wap_of_isNNE`, and
  the Errata Item 1 counterexample (`nneErrataCounterexampleGame`).
- Remark 3.1 and Theorem 3.4:
  `quadraticPotential`, `hasFDerivAt_quadraticPotential`,
  `isFullPotentialGame_payoffVector_of_isSelfAdjoint`,
  `isNNEVI_of_isMinOn_quadraticPotential`, `isNNEVI_iff_isMinOn_quadraticPotential`,
  `negPotentialCounterexampleGame`, `isComponentwiseNNEVI_iff_isNNEVI`.
- Eq. (15), Eq. (16), and Theorem 3.5:
  `projAffineStep`, `projAffineIterSeq`, `isVariationalInequalitySol_iff_projAffineStep_fixed`,
  `contractingWith_projAffineStep`, `existsUnique_projAffineStep_fixed`,
  `tendsto_projAffineIterSeq`, `nneStepMap`, `nneIterSeq`, `isNNEVI_iff_nneStepMap_fixed`,
  `existsUnique_nneStepMap_fixed`, `existsUnique_isNNEVI`, `existsUnique_isStrongNNE`,
  `tendsto_nneIterSeq`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2508_07623

/-! ### ID-DVI System and Equilibrium Equivalence -/

/-- Solution predicate for the infinite-dimensional differential variational inequality system:
`X_i` solves the forward demand equation under `u` for every `i`, `u ∈ U^n`, and `u` satisfies the
componentwise payoff variational inequality. -/
@[expose] def IsIDDVISolution {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (X : Fin n → C(Icc s T, SpatialL2 a b)) (u : MarketL2 a b n) : Prop :=
  u ∈ admissibleMarketSet a b n ∧
    (∀ i : Fin n, IsStateTrajectory G hsT u i (X i)) ∧
    ∀ i : Fin n, ∀ Z_i ∈ admissibleDensitySet a b, 0 ≤ ⟪marketPayoff G hsT u i, Z_i - u i⟫

/-- Definitional unfolding of `IsIDDVISolution`. -/
theorem isIDDVISolution_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (X : Fin n → C(Icc s T, SpatialL2 a b)) (u : MarketL2 a b n) :
    IsIDDVISolution G hsT X u =
      (u ∈ admissibleMarketSet a b n ∧
        (∀ i : Fin n, IsStateTrajectory G hsT u i (X i)) ∧
        ∀ i : Fin n, ∀ Z_i ∈ admissibleDensitySet a b, 0 ≤ ⟪marketPayoff G hsT u i, Z_i - u i⟫) :=
  rfl

@[grind =]
theorem isIDDVISolution_iff {a b s T : ℝ} {n : ℕ} {G : DifferentialGame a b s T n} {hsT : s ≤ T}
    {X : Fin n → C(Icc s T, SpatialL2 a b)} {u : MarketL2 a b n} :
    IsIDDVISolution G hsT X u ↔
      u ∈ admissibleMarketSet a b n ∧
        (∀ i : Fin n, IsStateTrajectory G hsT u i (X i)) ∧
        ∀ i : Fin n, ∀ Z_i ∈ admissibleDensitySet a b, 0 ≤ ⟪marketPayoff G hsT u i, Z_i - u i⟫ :=
  Iff.rfl

/-- Existence of a trajectory `X` solving the ID-DVI system with strategy `u` is equivalent to
`IsComponentwiseNNEVI G hsT u`. -/
theorem exists_isIDDVISolution_iff_isComponentwiseNNEVI {a b s T : ℝ} {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (u : MarketL2 a b n) :
    (∃ X : Fin n → C(Icc s T, SpatialL2 a b), IsIDDVISolution G hsT X u) ↔
      IsComponentwiseNNEVI G hsT u := by
  rw [isComponentwiseNNEVI_iff]
  refine ⟨fun ⟨X, hu, _, hvi⟩ ↦ ⟨hu, hvi⟩, fun ⟨hu, hvi⟩ ↦ ?_⟩
  exact ⟨fun i ↦ stateTrajectory G hsT u i, hu, fun i ↦ stateTrajectory_spec G hsT u i, hvi⟩

private lemma inner_payoff_sub_const_eq {a b : ℝ} (v Z_i u_i : SpatialL2 a b)
    (hZ : Z_i ∈ admissibleDensitySet a b) :
    ⟪v - constL2 a b ⟪v, u_i⟫, Z_i⟫ = ⟪v, Z_i - u_i⟫ := by
  rw [inner_sub_left, inner_constL2_left, admissibleDensitySet_integral_eq_one hZ, mul_one,
    inner_sub_right]

private lemma integrable_sub_const_mul {a b : ℝ} (v Z_i : SpatialL2 a b) (c : ℝ) :
    Integrable (fun x ↦ (v x - c) * Z_i x) (spatialMeasure a b) := by
  have hint1 : Integrable (fun x ↦ ⟪(v : ℝ → ℝ) x, (Z_i : ℝ → ℝ) x⟫) (spatialMeasure a b) :=
    L2.integrable_inner v Z_i
  have hint2 : Integrable (fun x ↦ c * Z_i x) (spatialMeasure a b) :=
    (integrable_spatialL2 a b Z_i).const_mul c
  have heq :
      (fun x ↦ (v x - c) * Z_i x) = fun x ↦ ⟪(v : ℝ → ℝ) x, (Z_i : ℝ → ℝ) x⟫ - c * Z_i x := by
    ext x
    simp [RCLike.inner_apply]
    ring
  rw [heq]
  exact hint1.sub hint2

private lemma exists_pos_measure_sublevel_of_not_ae {a b : ℝ} (v : SpatialL2 a b) (c : ℝ)
    (hnot : ¬ ∀ᵐ x ∂spatialMeasure a b, c ≤ v x) :
    ∃ k : ℕ, 0 < spatialMeasure a b {x | v x ≤ c - 1 / ((k : ℝ) + 1)} := by
  have hnot' : ¬ ∀ᵐ x ∂spatialMeasure a b, x ∉ {x | v x < c} := by
    refine fun h ↦ hnot (h.mono fun x hx ↦ ?_)
    exact not_lt.mp hx
  have hpos : spatialMeasure a b {x | v x < c} ≠ 0 := by
    intro hzero
    exact hnot' (ae_iff.mpr (by simpa [Set.compl_ofPred] using hzero))
  have hunion : {x | v x < c} = ⋃ k : ℕ, {x | v x ≤ c - 1 / ((k : ℝ) + 1)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨k, by linarith⟩
    · have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  by_contra hnone
  push Not at hnone
  have hzero_all : ∀ k : ℕ, spatialMeasure a b {x | v x ≤ c - 1 / ((k : ℝ) + 1)} = 0 :=
    fun k ↦ nonpos_iff_eq_zero.mp (hnone k)
  rw [hunion] at hpos
  exact hpos (measure_iUnion_null hzero_all)

private lemma indicator_density_mem_admissibleDensitySet {a b : ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hS_pos : 0 < spatialMeasure a b S) :
    let m : ℝ := (spatialMeasure a b).real S
    m⁻¹ • indicatorConstLp 2 hS (measure_ne_top (spatialMeasure a b) S) 1 ∈
      admissibleDensitySet a b := by
  intro m
  have hm_pos : 0 < m :=
    ENNReal.toReal_pos hS_pos.ne' (measure_ne_top (spatialMeasure a b) S)
  let ind : SpatialL2 a b := indicatorConstLp 2 hS (measure_ne_top (spatialMeasure a b) S) (1 : ℝ)
  have hind_ae : ((m⁻¹ • ind : SpatialL2 a b) : ℝ → ℝ) =ᵐ[spatialMeasure a b]
      fun x ↦ m⁻¹ * ind x := by
    filter_upwards [Lp.coeFn_smul m⁻¹ ind] with x hx
    exact hx
  rw [mem_admissibleDensitySet_iff, inner_constL2_one_right]
  refine ⟨?_, ?_⟩
  · change ∫ x, ((m⁻¹ • ind : SpatialL2 a b) : ℝ → ℝ) x ∂spatialMeasure a b = 1
    rw [integral_congr_ae hind_ae, integral_const_mul]
    have hind_int : ∫ x, (ind : ℝ → ℝ) x ∂spatialMeasure a b = m := by
      have h1 := L2.inner_indicatorConstLp_one hS (measure_ne_top (spatialMeasure a b) S)
        (constL2 a b 1)
      have h2 : ∫ x in S, (constL2 a b 1 : ℝ → ℝ) x ∂spatialMeasure a b = m := by
        rw [integral_congr_ae (ae_restrict_of_ae (coeFn_constL2 a b 1)),
          MeasureTheory.integral_const, Measure.real, Measure.restrict_apply_univ,
          smul_eq_mul, mul_one]
        rfl
      change ∫ x in Icc a b, (ind : ℝ → ℝ) x = m
      rw [← inner_constL2_one_right, h1, h2]
    rw [hind_int, inv_mul_cancel₀ hm_pos.ne']
  · filter_upwards [hind_ae, indicatorConstLp_coeFn (p := 2) (μ := spatialMeasure a b)
      (hs := hS) (hμs := measure_ne_top (spatialMeasure a b) S) (c := (1 : ℝ))] with x hx1 hx2
    change 0 ≤ ((m⁻¹ • ind : SpatialL2 a b) : ℝ → ℝ) x
    rw [hx1, hx2]
    by_cases hxS : x ∈ S
    · simp only [Set.indicator_of_mem hxS, mul_one]
      exact inv_nonneg.mpr hm_pos.le
    · simp [Set.indicator_of_notMem hxS]

private lemma inner_sub_const_indicator_density_le {a b : ℝ} (v : SpatialL2 a b) (c ε : ℝ)
    (_hε : 0 < ε) (hS_pos : 0 < spatialMeasure a b {x | v x ≤ c - ε}) :
    ∃ Z_i ∈ admissibleDensitySet a b, ⟪v - constL2 a b c, Z_i⟫ ≤ -ε := by
  let S : Set ℝ := {x | v x ≤ c - ε}
  have hS_null : NullMeasurableSet S (spatialMeasure a b) :=
    (Lp.aestronglyMeasurable v).aemeasurable.nullMeasurable measurableSet_Iic
  let T : Set ℝ := toMeasurable (spatialMeasure a b) S
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable (spatialMeasure a b) S
  have hT_ae : T =ᵐ[spatialMeasure a b] S := NullMeasurableSet.toMeasurable_ae_eq hS_null
  have hT_pos : 0 < spatialMeasure a b T := by
    rwa [measure_congr hT_ae]
  let m : ℝ := (spatialMeasure a b).real T
  have hm_pos : 0 < m :=
    ENNReal.toReal_pos hT_pos.ne' (measure_ne_top (spatialMeasure a b) T)
  let ind : SpatialL2 a b :=
    indicatorConstLp 2 hT_meas (measure_ne_top (spatialMeasure a b) T) (1 : ℝ)
  let Z_i : SpatialL2 a b := m⁻¹ • ind
  have hZ_mem : Z_i ∈ admissibleDensitySet a b :=
    indicator_density_mem_admissibleDensitySet hT_meas hT_pos
  refine ⟨Z_i, hZ_mem, ?_⟩
  rw [L2.inner_def]
  have hcoe_sub : ((v - constL2 a b c : SpatialL2 a b) : ℝ → ℝ) =ᵐ[spatialMeasure a b]
      fun x ↦ v x - c := by
    filter_upwards [Lp.coeFn_sub v (constL2 a b c), coeFn_constL2 a b c] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2]
  have hcoe_Z : (Z_i : ℝ → ℝ) =ᵐ[spatialMeasure a b] fun x ↦ m⁻¹ * ind x := by
    filter_upwards [Lp.coeFn_smul m⁻¹ ind] with x hx
    exact hx
  have hT_mem_ae : ∀ᵐ x ∂spatialMeasure a b, x ∈ T ↔ x ∈ S := by
    filter_upwards [hT_ae] with x hx
    exact hx
  have hae_le : (fun x ↦ ⟪((v - constL2 a b c : SpatialL2 a b) : ℝ → ℝ) x, (Z_i : ℝ → ℝ) x⟫)
      ≤ᵐ[spatialMeasure a b] fun x ↦ (-ε) * Z_i x := by
    filter_upwards [hcoe_sub, hcoe_Z, hT_mem_ae,
      indicatorConstLp_coeFn (p := 2) (μ := spatialMeasure a b)
        (hs := hT_meas) (hμs := measure_ne_top (spatialMeasure a b) T) (c := (1 : ℝ))]
      with x hsub hZ hxTS hindx
    simp only [RCLike.inner_apply, conj_trivial, mul_comm (Z_i x), hsub]
    by_cases hxT : x ∈ T
    · have hxS : v x ≤ c - ε := hxTS.mp hxT
      have hZ_nonneg : 0 ≤ Z_i x := by
        rw [hZ, hindx, Set.indicator_of_mem hxT, mul_one]
        exact inv_nonneg.mpr hm_pos.le
      exact mul_le_mul_of_nonneg_right (by linarith) hZ_nonneg
    · have hZx0 : Z_i x = 0 := by
        rw [hZ, hindx, Set.indicator_of_notMem hxT, mul_zero]
      simp [hZx0]
  have hint_lhs : Integrable (fun x ↦ ⟪((v - constL2 a b c : SpatialL2 a b) : ℝ → ℝ) x,
      (Z_i : ℝ → ℝ) x⟫) (spatialMeasure a b) :=
    L2.integrable_inner (𝕜 := ℝ) (v - constL2 a b c) Z_i
  have hint_rhs : Integrable (fun x ↦ (-ε) * Z_i x) (spatialMeasure a b) :=
    (integrable_spatialL2 a b Z_i).const_mul (-ε)
  calc ∫ x, ⟪((v - constL2 a b c : SpatialL2 a b) : ℝ → ℝ) x, (Z_i : ℝ → ℝ) x⟫
        ∂spatialMeasure a b
      ≤ ∫ x, (-ε) * Z_i x ∂spatialMeasure a b := integral_mono_ae hint_lhs hint_rhs hae_le
    _ = (-ε) * ∫ x, Z_i x ∂spatialMeasure a b := integral_const_mul (-ε) _
    _ = -ε := by
        change (-ε) * ∫ x in Icc a b, Z_i x = -ε
        rw [admissibleDensitySet_integral_eq_one hZ_mem, mul_one]

/-- Componentwise payoff variational inequalities hold for `u` if and only if `u` is a strengthened
global almost-everywhere NNE (`IsStrongNNE`), unconditionally across all `[a, b]`, `[s, T]`, `n`. -/
theorem isComponentwiseNNEVI_iff_isStrongNNE {a b s T : ℝ} {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (u : MarketL2 a b n) :
    IsComponentwiseNNEVI G hsT u ↔ IsStrongNNE G hsT u := by
  rw [isComponentwiseNNEVI_iff, isStrongNNE_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ⟨fun hvi ↦ ?_, fun hae Z_i hZ ↦ ?_⟩
  · by_contra hnot
    obtain ⟨k, hk_pos⟩ :=
      exists_pos_measure_sublevel_of_not_ae (marketPayoff G hsT u i)
        ⟪marketPayoff G hsT u i, u i⟫ hnot
    have hk_eps : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨Z_i, hZ_mem, hZ_le⟩ :=
      inner_sub_const_indicator_density_le (marketPayoff G hsT u i)
        ⟪marketPayoff G hsT u i, u i⟫ (1 / ((k : ℝ) + 1)) hk_eps hk_pos
    rw [inner_payoff_sub_const_eq _ _ _ hZ_mem] at hZ_le
    linarith [hvi Z_i hZ_mem]
  · rw [← inner_payoff_sub_const_eq _ _ _ hZ, L2.inner_def]
    have hae_sub : (fun x ↦ ⟪((marketPayoff G hsT u i -
        constL2 a b ⟪marketPayoff G hsT u i, u i⟫ : SpatialL2 a b) : ℝ → ℝ) x,
        (Z_i : ℝ → ℝ) x⟫) =ᵐ[spatialMeasure a b]
        fun x ↦ (marketPayoff G hsT u i x - ⟪marketPayoff G hsT u i, u i⟫) * Z_i x := by
      filter_upwards [Lp.coeFn_sub (marketPayoff G hsT u i)
        (constL2 a b ⟪marketPayoff G hsT u i, u i⟫),
        coeFn_constL2 a b ⟪marketPayoff G hsT u i, u i⟫] with x hsub hconst
      change ⟪((marketPayoff G hsT u i -
        constL2 a b ⟪marketPayoff G hsT u i, u i⟫ : SpatialL2 a b) : ℝ → ℝ) x,
        (Z_i : ℝ → ℝ) x⟫ = (marketPayoff G hsT u i x - ⟪marketPayoff G hsT u i, u i⟫) * Z_i x
      rw [hsub, Pi.sub_apply, hconst]
      simp [mul_comm]
    rw [integral_congr_ae hae_sub]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae, admissibleDensitySet_ae_nonneg hZ] with x hV hZ0
    exact mul_nonneg (sub_nonneg.mpr hV) hZ0

/-- Reverse direction of the variational characterization: every solution of the componentwise
payoff variational inequality is an NNE of the noncooperative differential game. -/
theorem IsComponentwiseNNEVI.isNNE {a b s T : ℝ} {n : ℕ} {G : DifferentialGame a b s T n}
    {hsT : s ≤ T} {u : MarketL2 a b n} (h : IsComponentwiseNNEVI G hsT u) :
    IsNNE G hsT u :=
  ((isComponentwiseNNEVI_iff_isStrongNNE G hsT u).mp h).isNNE

/-- Indifference principle on positive-density supports: at any NNE `u`, for every market `i`,
`\widehat{V}_i(x) = ⟪\widehat{V}_i, u_i⟫_H` almost everywhere on `{x | 0 < u_i(x)}`. -/
theorem ae_eq_wap_of_isNNE {a b s T : ℝ} {n : ℕ} {G : DifferentialGame a b s T n}
    {hsT : s ≤ T} {u : MarketL2 a b n} (h : IsNNE G hsT u) (i : Fin n) :
    ∀ᵐ x ∂spatialMeasure a b, 0 < u i x →
      marketPayoff G hsT u i x = ⟪marketPayoff G hsT u i, u i⟫ := by
  let V_i := marketPayoff G hsT u i
  let c : ℝ := ⟪V_i, u i⟫
  let g : ℝ → ℝ := fun x ↦ (V_i x - c) * u i x
  have hu_mem : u i ∈ admissibleDensitySet a b := (mem_admissibleMarketSet_iff.mp h.1) i
  have hg_nonneg : 0 ≤ᵐ[spatialMeasure a b] g := by
    filter_upwards [h.2 i, admissibleDensitySet_ae_nonneg hu_mem] with x hVx hux0
    rcases lt_or_eq_of_le hux0 with hpos | hzero
    · exact mul_nonneg (sub_nonneg.mpr (hVx hpos)) hux0
    · simp [g, ← hzero]
  have hg_int : Integrable g (spatialMeasure a b) := integrable_sub_const_mul V_i (u i) c
  have hg_integral : ∫ x, g x ∂spatialMeasure a b = 0 := by
    have hsplit : (fun x ↦ g x) = fun x ↦ ⟪(V_i : ℝ → ℝ) x, (u i : ℝ → ℝ) x⟫ - c * u i x := by
      ext x
      simp only [g, RCLike.inner_apply, conj_trivial]
      ring
    rw [hsplit, integral_sub (L2.integrable_inner V_i (u i))
      ((integrable_spatialL2 a b (u i)).const_mul c), integral_const_mul]
    have h1 : ∫ x, ⟪(V_i : ℝ → ℝ) x, (u i : ℝ → ℝ) x⟫ ∂spatialMeasure a b = c :=
      (L2.inner_def V_i (u i)).symm
    have h2 : ∫ x, (u i : ℝ → ℝ) x ∂spatialMeasure a b = 1 :=
      admissibleDensitySet_integral_eq_one hu_mem
    rw [h1, h2]
    ring
  have hg_ae_zero : g =ᵐ[spatialMeasure a b] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp hg_integral
  filter_upwards [hg_ae_zero] with x hx hpos
  have hmul : (V_i x - c) * u i x = 0 := hx
  rcases mul_eq_zero.mp hmul with hsub | hu0
  · exact sub_eq_zero.mp hsub
  · exact False.elim (hpos.ne' hu0)

/-! ### Errata Item 1: Non-Equivalence of `IsNNE` and `IsComponentwiseNNEVI`, Non-Uniqueness -/

/-- One-market linear-quadratic differential game on `[0, 1] × [0, 1]` with zero dynamics and
running control payoff `F_1(t) = id`, used to separate `IsNNE` from `IsComponentwiseNNEVI`. -/
@[expose] noncomputable def nneErrataCounterexampleGame : DifferentialGame 0 1 0 1 1 where
  stateOp := fun _ ↦ ContinuousMap.const _ 0
  controlOp := fun _ _ ↦ ContinuousMap.const _ 0
  drift := fun _ ↦ ContinuousMap.const _ 0
  initDemand := fun _ ↦ 0
  basePayoff := fun _ ↦ 0
  runningStatePayoff := fun _ ↦ ContinuousMap.const _ 0
  runningControlPayoff := fun _ ↦ ContinuousMap.const _ (ContinuousLinearMap.id ℝ (SpatialL2 0 1))
  terminalPayoff := fun _ ↦ 0

/-- Admissible density on `[0, 1]` equal to `2` on `[0, 1/2]` and `0` on `(1/2, 1]`. -/
@[expose] noncomputable def errataCounterexampleDensity : MarketL2 0 1 1 :=
  WithLp.toLp 2 fun _ ↦
    indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) (1 / 2)))
      (measure_ne_top (spatialMeasure 0 1) _) 2

private lemma backwardOperator_nneErrataCounterexampleGame :
    backwardOperator nneErrataCounterexampleGame zero_le_one 0 = ContinuousMap.const _ 0 := by
  symm
  refine eq_backwardOperator_of_isBackwardStrongSolution ?_
  rw [isBackwardStrongSolution_iff_iccIntegral]
  intro t
  have hcurve : backwardDriftCurve nneErrataCounterexampleGame 0 (ContinuousMap.const _ 0) = 0 := by
    refine ContinuousMap.ext fun τ ↦ ?_
    simp [backwardDriftCurve_apply, nneErrataCounterexampleGame]
  rw [hcurve, iccIntegral_zero, add_zero]
  rfl

/-- Exact game operator `P = id` for `nneErrataCounterexampleGame`. -/
theorem nneGameOperator_nneErrataCounterexampleGame :
    nneGameOperator nneErrataCounterexampleGame zero_le_one =
      ContinuousLinearMap.id ℝ (MarketL2 0 1 1) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  have hbw := backwardOperator_nneErrataCounterexampleGame
  rw [nneGameOperator_apply_coord]
  change (∑ j : Fin 1, iccIntegral zero_le_one
      ⟨fun t ↦ backwardOperator nneErrataCounterexampleGame zero_le_one 0 t
          (nneErrataCounterexampleGame.controlOp 0 j t (u j)),
        by fun_prop⟩ 0 1) +
      iccIntegral zero_le_one
        ⟨fun t ↦ nneErrataCounterexampleGame.runningControlPayoff 0 t (u 0), by fun_prop⟩ 0 1 = u 0
  rw [Finset.univ_unique, Finset.sum_singleton]
  have hzero :
      (⟨fun t ↦ backwardOperator nneErrataCounterexampleGame zero_le_one 0 t
          (nneErrataCounterexampleGame.controlOp 0 default t (u default)),
        by fun_prop⟩ : C(Icc (0 : ℝ) 1, SpatialL2 0 1)) = 0 := by
    refine ContinuousMap.ext fun t ↦ ?_
    rw [hbw]
    simp [nneErrataCounterexampleGame]
  have hid :
      (⟨fun t ↦ nneErrataCounterexampleGame.runningControlPayoff 0 t (u 0),
        by fun_prop⟩ : C(Icc (0 : ℝ) 1, SpatialL2 0 1)) =
        ContinuousMap.const _ (u 0) := by
    refine ContinuousMap.ext fun _ ↦ ?_
    simp [nneErrataCounterexampleGame]
  rw [hzero, iccIntegral_zero, zero_add, hid, iccIntegral_const]
  simp

/-- Exact payoff drift `Q = 0` for `nneErrataCounterexampleGame`. -/
theorem gamePayoffConst_nneErrataCounterexampleGame :
    gamePayoffConst nneErrataCounterexampleGame zero_le_one = 0 := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  have hbw := backwardOperator_nneErrataCounterexampleGame
  rw [gamePayoffConst_apply]
  have hdrift0 :
      (⟨fun t ↦ backwardOperator nneErrataCounterexampleGame zero_le_one 0 t
          (nneErrataCounterexampleGame.drift 0 t),
        by fun_prop⟩ : C(Icc (0 : ℝ) 1, SpatialL2 0 1)) = 0 := by
    refine ContinuousMap.ext fun t ↦ ?_
    rw [hbw]
    simp [nneErrataCounterexampleGame]
  change nneErrataCounterexampleGame.basePayoff 0 +
      backwardOperator nneErrataCounterexampleGame zero_le_one 0 ⟨0, left_mem_Icc.mpr zero_le_one⟩
        (nneErrataCounterexampleGame.initDemand 0) +
      iccIntegral zero_le_one
        ⟨fun t ↦ backwardOperator nneErrataCounterexampleGame zero_le_one 0 t
            (nneErrataCounterexampleGame.drift 0 t), by fun_prop⟩ 0 1 = 0
  rw [hdrift0, iccIntegral_zero, hbw]
  simp [nneErrataCounterexampleGame]

private lemma marketPayoff_nneErrataCounterexampleGame (u : MarketL2 0 1 1) :
    marketPayoff nneErrataCounterexampleGame zero_le_one u 0 = u 0 := by
  rw [marketPayoff_eq_nneGameOperator_add, nneGameOperator_nneErrataCounterexampleGame,
    gamePayoffConst_nneErrataCounterexampleGame]
  simp

private lemma spatialMeasure_01_real_half :
    (spatialMeasure 0 1).real (Icc (0 : ℝ) (1 / 2)) = 1 / 2 := by
  have hinter : Icc (0 : ℝ) (1 / 2) ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) (1 / 2) :=
    inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num))
  rw [Measure.real, Measure.restrict_apply measurableSet_Icc, hinter, Real.volume_Icc]
  norm_num

private lemma spatialMeasure_01_Ioi_half_pos :
    0 < spatialMeasure 0 1 (Ioc (1 / 2 : ℝ) 1) := by
  have hinter : Ioc (1 / 2 : ℝ) 1 ∩ Icc (0 : ℝ) 1 = Ioc (1 / 2 : ℝ) 1 :=
    inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num)))
  rw [Measure.restrict_apply measurableSet_Ioc, hinter, Real.volume_Ioc]
  norm_num

/-- Squared `L^2([0, 1])` norm of `errataCounterexampleDensity 0` equals `2`. -/
theorem errataCounterexampleDensity_inner_self :
    ⟪errataCounterexampleDensity 0, errataCounterexampleDensity 0⟫ = 2 := by
  let S : Set ℝ := Icc (0 : ℝ) (1 / 2)
  have hS : MeasurableSet S := measurableSet_Icc
  let u0 : SpatialL2 0 1 :=
    indicatorConstLp 2 hS (measure_ne_top (spatialMeasure 0 1) S) (2 : ℝ)
  have hu0_def : errataCounterexampleDensity 0 = u0 := rfl
  have hnorm := norm_indicatorConstLp (p := 2) (μ := spatialMeasure 0 1)
    (hs := hS) (hμs := measure_ne_top (spatialMeasure 0 1) S) (c := (2 : ℝ))
    (by norm_num) (by norm_num)
  rw [hu0_def, real_inner_self_eq_norm_sq]
  change ‖u0‖ ^ 2 = 2
  rw [hnorm, spatialMeasure_01_real_half]
  have h12 : (1 / 2 : ℝ) ^ (1 / ENNReal.toReal 2) = (Real.sqrt 2)⁻¹ := by
    rw [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one,
      one_div]
  rw [h12, Real.norm_of_nonneg (by norm_num)]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  linarith [hsq2]

/-- `nneErrataCounterexampleGame` satisfies coercivity (`IsCoerciveOperator 1 P`). -/
theorem isCoerciveOperator_nneErrataCounterexampleGame :
    IsCoerciveOperator 1 (nneGameOperator nneErrataCounterexampleGame zero_le_one) := by
  rw [isCoerciveOperator_iff, nneGameOperator_nneErrataCounterexampleGame]
  intro Z
  rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul]

/-- `errataCounterexampleDensity` is an `IsNNE` of `nneErrataCounterexampleGame`. -/
theorem isNNE_errataCounterexampleDensity :
    IsNNE nneErrataCounterexampleGame zero_le_one errataCounterexampleDensity := by
  let S : Set ℝ := Icc (0 : ℝ) (1 / 2)
  have hS : MeasurableSet S := measurableSet_Icc
  let u0 : SpatialL2 0 1 :=
    indicatorConstLp 2 hS (measure_ne_top (spatialMeasure 0 1) S) (2 : ℝ)
  have hu0_def : errataCounterexampleDensity 0 = u0 := rfl
  have hu0_ae : (u0 : ℝ → ℝ) =ᵐ[spatialMeasure 0 1] S.indicator (fun _ ↦ 2) :=
    indicatorConstLp_coeFn
  have hu0_int : ∫ x in Icc (0 : ℝ) 1, u0 x = 1 := by
    change ∫ x, (u0 : ℝ → ℝ) x ∂spatialMeasure 0 1 = 1
    rw [integral_congr_ae hu0_ae, integral_indicator hS, MeasureTheory.integral_const,
      smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
    have hreal : ((spatialMeasure 0 1) S).toReal = 1 / 2 := spatialMeasure_01_real_half
    rw [hreal]
    norm_num
  have hu0_mem : u0 ∈ admissibleDensitySet 0 1 := by
    rw [mem_admissibleDensitySet_iff, inner_constL2_one_right]
    refine ⟨hu0_int, ?_⟩
    filter_upwards [hu0_ae] with x hx
    rw [hx]
    by_cases hxS : x ∈ S
    · simp [hxS]
    · simp [hxS]
  have hu0_norm_sq : ⟪u0, u0⟫ = 2 := by
    rw [← hu0_def]
    exact errataCounterexampleDensity_inner_self
  rw [isNNE_iff]
  refine ⟨mem_admissibleMarketSet_iff.mpr fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    exact hu0_mem
  · fin_cases i
    change ∀ᵐ x ∂spatialMeasure 0 1, 0 < errataCounterexampleDensity 0 x →
      ⟪marketPayoff nneErrataCounterexampleGame zero_le_one errataCounterexampleDensity 0,
        errataCounterexampleDensity 0⟫ ≤
      marketPayoff nneErrataCounterexampleGame zero_le_one errataCounterexampleDensity 0 x
    rw [marketPayoff_nneErrataCounterexampleGame, hu0_def, hu0_norm_sq]
    filter_upwards [hu0_ae] with x hx hpos
    rw [hx] at hpos ⊢
    by_cases hxS : x ∈ S
    · simp [hxS]
    · simp [hxS] at hpos

/-- `errataCounterexampleDensity` is not a solution of `IsComponentwiseNNEVI`, demonstrating that
`IsNNE` does not imply `IsComponentwiseNNEVI` even when `P` is coercive. -/
theorem not_isComponentwiseNNEVI_errataCounterexampleDensity :
    ¬ IsComponentwiseNNEVI nneErrataCounterexampleGame zero_le_one errataCounterexampleDensity := by
  intro hcomp
  have hstrong :=
    (isComponentwiseNNEVI_iff_isStrongNNE nneErrataCounterexampleGame zero_le_one
      errataCounterexampleDensity).mp hcomp
  let S : Set ℝ := Icc (0 : ℝ) (1 / 2)
  have hS : MeasurableSet S := measurableSet_Icc
  have hae := hstrong.2 0
  rw [marketPayoff_nneErrataCounterexampleGame, errataCounterexampleDensity_inner_self] at hae
  have hae_nonmem : ∀ᵐ x ∂spatialMeasure 0 1, x ∉ Ioc (1 / 2 : ℝ) 1 := by
    filter_upwards [hae, indicatorConstLp_coeFn (p := 2) (μ := spatialMeasure 0 1)
      (hs := hS) (hμs := measure_ne_top (spatialMeasure 0 1) S) (c := (2 : ℝ))] with x hx1 hx2 hxIoc
    have hxnotS : x ∉ S := fun hxS ↦ by linarith [hxS.2, hxIoc.1]
    have hx0 : (errataCounterexampleDensity 0 : ℝ → ℝ) x = 0 := by
      change (indicatorConstLp 2 hS (measure_ne_top (spatialMeasure 0 1) S) (2 : ℝ) : ℝ → ℝ) x = 0
      rw [hx2, Set.indicator_of_notMem hxnotS]
    linarith [hx0]
  have hzero : spatialMeasure 0 1 (Ioc (1 / 2 : ℝ) 1) = 0 :=
    measure_mono_null (fun _ hx ↦ not_not.mpr hx) (ae_iff.mp hae_nonmem)
  exact spatialMeasure_01_Ioi_half_pos.ne' hzero

/-- `nneErrataCounterexampleGame` admits at least two distinct `IsNNE` solutions (`constL2 0 1 1`
and `errataCounterexampleDensity`), even though `nneGameOperator` is `1`-coercive. -/
theorem exists_ne_isNNE_nneErrataCounterexampleGame :
    ∃ u₁ u₂ : MarketL2 0 1 1, u₁ ≠ u₂ ∧
      IsNNE nneErrataCounterexampleGame zero_le_one u₁ ∧
      IsNNE nneErrataCounterexampleGame zero_le_one u₂ := by
  let u₁ : MarketL2 0 1 1 := WithLp.toLp 2 (fun _ ↦ constL2 0 1 1)
  have hu₁_mem : u₁ ∈ admissibleMarketSet 0 1 1 := by
    rw [mem_admissibleMarketSet_iff]
    intro i
    fin_cases i
    simpa [u₁] using constL2_inv_sub_mem_admissibleDensitySet (zero_lt_one (α := ℝ))
  have hu₁_nne : IsNNE nneErrataCounterexampleGame zero_le_one u₁ := by
    rw [isNNE_iff]
    refine ⟨hu₁_mem, fun i ↦ ?_⟩
    fin_cases i
    change ∀ᵐ x ∂spatialMeasure 0 1, 0 < u₁ 0 x →
      ⟪marketPayoff nneErrataCounterexampleGame zero_le_one u₁ 0, u₁ 0⟫ ≤
      marketPayoff nneErrataCounterexampleGame zero_le_one u₁ 0 x
    rw [marketPayoff_nneErrataCounterexampleGame]
    have hu₁_norm : ⟪u₁ 0, u₁ 0⟫ = 1 := by
      change ⟪constL2 0 1 1, constL2 0 1 1⟫ = 1
      rw [real_inner_self_eq_norm_sq, norm_constL2_sq zero_le_one 1]
      norm_num
    rw [hu₁_norm]
    filter_upwards [coeFn_constL2 0 1 1] with x hx _
    change (constL2 0 1 1 : ℝ → ℝ) x = 1 at hx
    linarith
  have hne : u₁ ≠ errataCounterexampleDensity := by
    intro heq
    have heq0 : u₁ 0 = errataCounterexampleDensity 0 := congrArg (fun v ↦ v 0) heq
    have hae0 : (u₁ 0 : ℝ → ℝ) =ᵐ[spatialMeasure 0 1]
        (errataCounterexampleDensity 0 : ℝ → ℝ) := by
      rw [heq0]
    have hmem : ∀ᵐ x ∂spatialMeasure 0 1, x ∉ Ioc (1 / 2 : ℝ) 1 := by
      filter_upwards [hae0, coeFn_constL2 0 1 1,
        indicatorConstLp_coeFn (p := 2) (μ := spatialMeasure 0 1)
          (hs := (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) (1 / 2))))
          (hμs := measure_ne_top (spatialMeasure 0 1) _) (c := (2 : ℝ))] with x hx h1 h2 hxIoc
      have hxnotS : x ∉ Icc (0 : ℝ) (1 / 2) := fun hxS ↦ by linarith [hxS.2, hxIoc.1]
      change (constL2 0 1 1 : ℝ → ℝ) x =
        (indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) (1 / 2)))
          (measure_ne_top (spatialMeasure 0 1) _) (2 : ℝ) : ℝ → ℝ) x at hx
      rw [h1, h2, Set.indicator_of_notMem hxnotS] at hx
      norm_num at hx
    have hzero : spatialMeasure 0 1 (Ioc (1 / 2 : ℝ) 1) = 0 :=
      measure_mono_null (fun _ hx ↦ not_not.mpr hx) (ae_iff.mp hmem)
    exact spatialMeasure_01_Ioi_half_pos.ne' hzero
  exact ⟨u₁, errataCounterexampleDensity, hne, hu₁_nne, isNNE_errataCounterexampleDensity⟩

/-! ### Full Potential Representation and Product Variational Inequality -/

/-- Quadratic potential functional `K(u) = 2⁻¹ * ⟪P u, u⟫ + ⟪Q, u⟫` on `MarketL2 a b n`. -/
@[expose] noncomputable def quadraticPotential {a b : ℝ} {n : ℕ}
    (P : MarketL2 a b n →L[ℝ] MarketL2 a b n) (Q u : MarketL2 a b n) : ℝ :=
  (2 : ℝ)⁻¹ * ⟪P u, u⟫ + ⟪Q, u⟫

/-- Definitional unfolding of `quadraticPotential`. -/
theorem quadraticPotential_def {a b : ℝ} {n : ℕ}
    (P : MarketL2 a b n →L[ℝ] MarketL2 a b n) (Q u : MarketL2 a b n) :
    quadraticPotential P Q u = (2 : ℝ)⁻¹ * ⟪P u, u⟫ + ⟪Q, u⟫ :=
  rfl

/-- Frechet derivative of `quadraticPotential P Q` at `u` when `P` is self-adjoint:
`∇ K_u h = ⟪P u + Q, h⟫`. -/
theorem hasFDerivAt_quadraticPotential {a b : ℝ} {n : ℕ}
    {P : MarketL2 a b n →L[ℝ] MarketL2 a b n} (hsa : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫)
    (Q u : MarketL2 a b n) :
    HasFDerivAt (quadraticPotential P Q) (innerSL ℝ (P u + Q)) u := by
  let B : MarketL2 a b n →L[ℝ] MarketL2 a b n →L[ℝ] ℝ := innerSL ℝ
  have h1 : HasFDerivAt (fun x : MarketL2 a b n ↦ B (P x) x)
      (B.precompR (MarketL2 a b n) (P u) (ContinuousLinearMap.id ℝ (MarketL2 a b n)) +
        B.precompL (MarketL2 a b n) P u) u :=
    B.hasFDerivAt_of_bilinear P.hasFDerivAt (hasFDerivAt_id u)
  have h2 : HasFDerivAt (fun x : MarketL2 a b n ↦ (2 : ℝ)⁻¹ * ⟪P x, x⟫)
      ((2 : ℝ)⁻¹ • (B.precompR (MarketL2 a b n) (P u)
          (ContinuousLinearMap.id ℝ (MarketL2 a b n)) +
        B.precompL (MarketL2 a b n) P u)) u :=
    h1.const_mul (2 : ℝ)⁻¹
  have h3 : HasFDerivAt (fun x : MarketL2 a b n ↦ ⟪Q, x⟫) (innerSL ℝ Q) u :=
    (innerSL ℝ Q).hasFDerivAt
  have hsum := h2.add h3
  refine hsum.congr_fderiv ?_
  ext h
  simp only [B, add_apply, smul_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, smul_eq_mul]
  change (2 : ℝ)⁻¹ * (⟪P u, h⟫ + ⟪P h, u⟫) + ⟪Q, h⟫ = ⟪P u + Q, h⟫
  have hsym : ⟪P h, u⟫ = ⟪P u, h⟫ := (hsa h u).trans (real_inner_comm (P u) h)
  rw [hsym, inner_add_left]
  ring

/-- When `nneGameOperator G hsT` is self-adjoint, `payoffVector G hsT` is an infinite-dimensional
full potential game with potential
`quadraticPotential (nneGameOperator G hsT) (gamePayoffConst G hsT)`. -/
theorem isFullPotentialGame_payoffVector_of_isSelfAdjoint {a b s T : ℝ} {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (hsa : ∀ x y, ⟪nneGameOperator G hsT x, y⟫ = ⟪x, nneGameOperator G hsT y⟫) :
    IsFullPotentialGame a b (payoffVector G hsT) := by
  refine ⟨quadraticPotential (nneGameOperator G hsT) (gamePayoffConst G hsT), fun u _ ↦ ?_⟩
  rw [payoffVector_eq_nneGameOperator_add G hsT u]
  exact hasFDerivAt_quadraticPotential hsa (gamePayoffConst G hsT) u

private lemma quadraticPotential_sub_eq_of_isSelfAdjoint {a b : ℝ} {n : ℕ}
    {P : MarketL2 a b n →L[ℝ] MarketL2 a b n} (hsa : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫)
    (Q x y : MarketL2 a b n) :
    quadraticPotential P Q y - quadraticPotential P Q x =
      ⟪P x + Q, y - x⟫ + (2 : ℝ)⁻¹ * ⟪P (y - x), y - x⟫ := by
  have hy : y = x + (y - x) := (add_sub_cancel x y).symm
  conv_lhs => rw [hy]
  simp only [quadraticPotential_def, map_add, inner_add_left, inner_add_right]
  have h1 : ⟪P (y - x), x⟫ = ⟪P x, y - x⟫ := by
    have h' : ⟪P (y - x), x⟫ = ⟪y - x, P x⟫ := hsa (y - x) x
    rw [h', real_inner_comm]
  have hrhs : ⟪P x + Q, y - x⟫ = ⟪P x, y - x⟫ + ⟪Q, y - x⟫ := inner_add_left (P x) Q (y - x)
  rw [h1]
  change (2 : ℝ)⁻¹ * (⟪P x, x⟫ + ⟪P x, y - x⟫ + (⟪P x, y - x⟫ + ⟪P (y - x), y - x⟫)) +
      (⟪Q, x⟫ + ⟪Q, y - x⟫) - ((2 : ℝ)⁻¹ * ⟪P x, x⟫ + ⟪Q, x⟫) =
    ⟪P x, y - x⟫ + ⟪Q, y - x⟫ + (2 : ℝ)⁻¹ * ⟪P (y - x), y - x⟫
  ring

/-- Whenever `P := nneGameOperator G hsT` is self-adjoint (without requiring positive
semidefiniteness), any global minimizer of `quadraticPotential P (gamePayoffConst G hsT)` over
`admissibleMarketSet a b n` solves `IsNNEVI G hsT u` (Remark 3.1). -/
theorem isNNEVI_of_isMinOn_quadraticPotential {a b s T : ℝ} {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (hsa : ∀ x y, ⟪nneGameOperator G hsT x, y⟫ = ⟪x, nneGameOperator G hsT y⟫)
    {u : MarketL2 a b n} (hu : u ∈ admissibleMarketSet a b n)
    (hmin : IsMinOn (quadraticPotential (nneGameOperator G hsT) (gamePayoffConst G hsT))
      (admissibleMarketSet a b n) u) :
    IsNNEVI G hsT u := by
  let P := nneGameOperator G hsT
  let Q := gamePayoffConst G hsT
  rw [isNNEVI_iff]
  refine ⟨hu, fun Z hZ ↦ ?_⟩
  have hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 ≤ quadraticPotential P Q (u + t • (Z - u)) - quadraticPotential P Q u := by
    intro t ht
    have hmem : u + t • (Z - u) ∈ admissibleMarketSet a b n := by
      have hcomb : u + t • (Z - u) = (1 - t) • u + t • Z := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [hcomb]
      exact convex_admissibleMarketSet a b n hu hZ (sub_nonneg.mpr ht.2.le) ht.1.le
        (sub_add_cancel 1 t)
    exact sub_nonneg.mpr (hmin hmem)
  have hdiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 ≤ ⟪P u + Q, Z - u⟫ + t * ((2 : ℝ)⁻¹ * ⟪P (Z - u), Z - u⟫) := by
    intro t ht
    have hd := quadraticPotential_sub_eq_of_isSelfAdjoint hsa Q u (u + t • (Z - u))
    rw [add_sub_cancel_left, map_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right] at hd
    have hmul : 0 ≤ t * (⟪P u + Q, Z - u⟫ + t * ((2 : ℝ)⁻¹ * ⟪P (Z - u), Z - u⟫)) := by
      have h := hnonneg t ht
      rw [hd] at h
      linarith
    exact (mul_nonneg_iff_of_pos_left ht.1).mp hmul
  have htend : Tendsto (fun t : ℝ ↦ ⟪P u + Q, Z - u⟫ + t * ((2 : ℝ)⁻¹ * ⟪P (Z - u), Z - u⟫))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪P u + Q, Z - u⟫) := by
    have ht0 : Tendsto (fun t : ℝ ↦ ⟪P u + Q, Z - u⟫ + t * ((2 : ℝ)⁻¹ * ⟪P (Z - u), Z - u⟫))
        (𝓝[>] (0 : ℝ)) (𝓝 (⟪P u + Q, Z - u⟫ + 0 * ((2 : ℝ)⁻¹ * ⟪P (Z - u), Z - u⟫))) :=
      tendsto_const_nhds.add (continuousWithinAt_id.mul tendsto_const_nhds)
    simpa using ht0
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ ⟪P u + Q, Z - u⟫ + t * ((2 : ℝ)⁻¹ * ⟪P (Z - u), Z - u⟫) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
    exact hdiv t ht
  exact ge_of_tendsto htend hev

/-- When `P := nneGameOperator G hsT` is self-adjoint and positive semidefinite (`0 ≤ ⟪P z, z⟫`),
`IsNNEVI G hsT u` is equivalent to `u ∈ admissibleMarketSet a b n` minimizing
`quadraticPotential P (gamePayoffConst G hsT)` over `admissibleMarketSet a b n`. -/
theorem isNNEVI_iff_isMinOn_quadraticPotential {a b s T : ℝ} {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (hsa : ∀ x y, ⟪nneGameOperator G hsT x, y⟫ = ⟪x, nneGameOperator G hsT y⟫)
    (hpsd : ∀ z, 0 ≤ ⟪nneGameOperator G hsT z, z⟫) (u : MarketL2 a b n) :
    IsNNEVI G hsT u ↔
      u ∈ admissibleMarketSet a b n ∧
        IsMinOn (quadraticPotential (nneGameOperator G hsT) (gamePayoffConst G hsT))
          (admissibleMarketSet a b n) u := by
  refine ⟨fun hvi ↦ ⟨hvi.1, fun y hy ↦ ?_⟩,
    fun h ↦ isNNEVI_of_isMinOn_quadraticPotential G hsT hsa h.1 h.2⟩
  have hdiff := quadraticPotential_sub_eq_of_isSelfAdjoint hsa (gamePayoffConst G hsT) u y
  have hpos : 0 ≤ ⟪nneGameOperator G hsT u + gamePayoffConst G hsT, y - u⟫ +
      (2 : ℝ)⁻¹ * ⟪nneGameOperator G hsT (y - u), y - u⟫ :=
    add_nonneg ((isNNEVI_iff.mp hvi).2 y hy) (mul_nonneg (by positivity) (hpsd (y - u)))
  change quadraticPotential (nneGameOperator G hsT) (gamePayoffConst G hsT) u ≤
    quadraticPotential (nneGameOperator G hsT) (gamePayoffConst G hsT) y
  linarith

/-- One-market linear-quadratic differential game on `[0, 1] × [0, 1]` with zero dynamics and
running control payoff `F_1(t) = -id` (so `P = -id` is self-adjoint with `Q = 0`, yet not
positive semidefinite), used to witness the necessity of `∀ z, 0 ≤ ⟪P z, z⟫` in Remark 3.1. -/
@[expose] noncomputable def negPotentialCounterexampleGame : DifferentialGame 0 1 0 1 1 where
  stateOp := fun _ ↦ ContinuousMap.const _ 0
  controlOp := fun _ _ ↦ ContinuousMap.const _ 0
  drift := fun _ ↦ ContinuousMap.const _ 0
  initDemand := fun _ ↦ 0
  basePayoff := fun _ ↦ 0
  runningStatePayoff := fun _ ↦ ContinuousMap.const _ 0
  runningControlPayoff := fun _ ↦ ContinuousMap.const _ (-ContinuousLinearMap.id ℝ (SpatialL2 0 1))
  terminalPayoff := fun _ ↦ 0

private lemma backwardOperator_negPotentialCounterexampleGame :
    backwardOperator negPotentialCounterexampleGame zero_le_one 0 = ContinuousMap.const _ 0 := by
  symm
  refine eq_backwardOperator_of_isBackwardStrongSolution ?_
  rw [isBackwardStrongSolution_iff_iccIntegral]
  intro t
  have hcurve :
      backwardDriftCurve negPotentialCounterexampleGame 0 (ContinuousMap.const _ 0) = 0 := by
    refine ContinuousMap.ext fun τ ↦ ?_
    simp [backwardDriftCurve_apply, negPotentialCounterexampleGame]
  rw [hcurve, iccIntegral_zero, add_zero]
  rfl

private lemma nneGameOperator_negPotentialCounterexampleGame :
    nneGameOperator negPotentialCounterexampleGame zero_le_one =
      -ContinuousLinearMap.id ℝ (MarketL2 0 1 1) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  have hbw := backwardOperator_negPotentialCounterexampleGame
  rw [nneGameOperator_apply_coord]
  change (∑ j : Fin 1, iccIntegral zero_le_one
      ⟨fun t ↦ backwardOperator negPotentialCounterexampleGame zero_le_one 0 t
          (negPotentialCounterexampleGame.controlOp 0 j t (u j)),
        by fun_prop⟩ 0 1) +
      iccIntegral zero_le_one
        ⟨fun t ↦ negPotentialCounterexampleGame.runningControlPayoff 0 t (u 0),
          by fun_prop⟩ 0 1 = -u 0
  rw [Finset.univ_unique, Finset.sum_singleton]
  have hzero :
      (⟨fun t ↦ backwardOperator negPotentialCounterexampleGame zero_le_one 0 t
          (negPotentialCounterexampleGame.controlOp 0 default t (u default)),
        by fun_prop⟩ : C(Icc (0 : ℝ) 1, SpatialL2 0 1)) = 0 := by
    refine ContinuousMap.ext fun t ↦ ?_
    rw [hbw]
    simp [negPotentialCounterexampleGame]
  have hneg :
      (⟨fun t ↦ negPotentialCounterexampleGame.runningControlPayoff 0 t (u 0),
        by fun_prop⟩ : C(Icc (0 : ℝ) 1, SpatialL2 0 1)) =
        ContinuousMap.const _ (-u 0) := by
    refine ContinuousMap.ext fun _ ↦ ?_
    simp [negPotentialCounterexampleGame]
  rw [hzero, iccIntegral_zero, zero_add, hneg, iccIntegral_const]
  simp

private lemma gamePayoffConst_negPotentialCounterexampleGame :
    gamePayoffConst negPotentialCounterexampleGame zero_le_one = 0 := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  have hbw := backwardOperator_negPotentialCounterexampleGame
  rw [gamePayoffConst_apply]
  have hdrift0 :
      (⟨fun t ↦ backwardOperator negPotentialCounterexampleGame zero_le_one 0 t
          (negPotentialCounterexampleGame.drift 0 t),
        by fun_prop⟩ : C(Icc (0 : ℝ) 1, SpatialL2 0 1)) = 0 := by
    refine ContinuousMap.ext fun t ↦ ?_
    rw [hbw]
    simp [negPotentialCounterexampleGame]
  change negPotentialCounterexampleGame.basePayoff 0 +
      backwardOperator negPotentialCounterexampleGame zero_le_one 0
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ (negPotentialCounterexampleGame.initDemand 0) +
      iccIntegral zero_le_one
        ⟨fun t ↦ backwardOperator negPotentialCounterexampleGame zero_le_one 0 t
            (negPotentialCounterexampleGame.drift 0 t), by fun_prop⟩ 0 1 = 0
  rw [hdrift0, iccIntegral_zero, hbw]
  simp [negPotentialCounterexampleGame]

/-- `nneGameOperator negPotentialCounterexampleGame zero_le_one` is self-adjoint. -/
theorem isSelfAdjoint_nneGameOperator_negPotentialCounterexampleGame :
    ∀ x y, ⟪nneGameOperator negPotentialCounterexampleGame zero_le_one x, y⟫ =
      ⟪x, nneGameOperator negPotentialCounterexampleGame zero_le_one y⟫ := by
  intro x y
  rw [nneGameOperator_negPotentialCounterexampleGame]
  simp [inner_neg_left, inner_neg_right]

/-- Remark 3.1 sharpness witness: on `negPotentialCounterexampleGame` (`P = -id`, self-adjoint,
`Q = 0`), the uniform density `u₀ = const 1` solves `IsNNEVI`, yet does not globally minimize
`quadraticPotential P Q` over `admissibleMarketSet 0 1 1` (since `errataCounterexampleDensity`
achieves strictly smaller potential `-1 < -1 / 2`). -/
theorem not_isMinOn_negPotentialCounterexampleGame :
    let u₀ : MarketL2 0 1 1 := WithLp.toLp 2 fun _ ↦ constL2 0 1 1
    IsNNEVI negPotentialCounterexampleGame zero_le_one u₀ ∧
      ¬ IsMinOn (quadraticPotential (nneGameOperator negPotentialCounterexampleGame zero_le_one)
          (gamePayoffConst negPotentialCounterexampleGame zero_le_one))
        (admissibleMarketSet 0 1 1) u₀ := by
  intro u₀
  have hu₀_mem : u₀ ∈ admissibleMarketSet 0 1 1 := by
    rw [mem_admissibleMarketSet_iff]
    intro i
    fin_cases i
    simpa [u₀] using constL2_inv_sub_mem_admissibleDensitySet (zero_lt_one (α := ℝ))
  have hvi : IsNNEVI negPotentialCounterexampleGame zero_le_one u₀ := by
    rw [isNNEVI_iff, nneGameOperator_negPotentialCounterexampleGame,
      gamePayoffConst_negPotentialCounterexampleGame]
    refine ⟨hu₀_mem, fun Z hZ ↦ ?_⟩
    rw [add_zero, neg_apply, ContinuousLinearMap.id_apply, inner_neg_left,
      PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton, PiLp.sub_apply, inner_sub_right]
    have hz1 : ⟪u₀ default, Z default⟫ = 1 := by
      change ⟪constL2 0 1 1, Z default⟫ = 1
      rw [inner_constL2_one_left]
      exact admissibleDensitySet_integral_eq_one (mem_admissibleMarketSet_iff.mp hZ default)
    have hu1 : ⟪u₀ default, u₀ default⟫ = 1 := by
      change ⟪constL2 0 1 1, constL2 0 1 1⟫ = 1
      rw [real_inner_self_eq_norm_sq, norm_constL2_sq zero_le_one 1]
      norm_num
    linarith
  refine ⟨hvi, fun hmin ↦ ?_⟩
  have hz_mem : errataCounterexampleDensity ∈ admissibleMarketSet 0 1 1 :=
    isNNE_errataCounterexampleDensity.1
  have hle : quadraticPotential (nneGameOperator negPotentialCounterexampleGame zero_le_one)
        (gamePayoffConst negPotentialCounterexampleGame zero_le_one) u₀ ≤
      quadraticPotential (nneGameOperator negPotentialCounterexampleGame zero_le_one)
        (gamePayoffConst negPotentialCounterexampleGame zero_le_one)
        errataCounterexampleDensity :=
    hmin hz_mem
  rw [quadraticPotential_def, quadraticPotential_def,
    nneGameOperator_negPotentialCounterexampleGame,
    gamePayoffConst_negPotentialCounterexampleGame] at hle
  simp only [neg_apply, ContinuousLinearMap.id_apply, inner_neg_left,
    inner_zero_left, add_zero] at hle
  have hu_norm : ⟪u₀, u₀⟫ = 1 := by
    rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]
    change ⟪constL2 0 1 1, constL2 0 1 1⟫ = 1
    rw [real_inner_self_eq_norm_sq, norm_constL2_sq zero_le_one 1]
    norm_num
  have hz_norm : ⟪errataCounterexampleDensity, errataCounterexampleDensity⟫ = 2 := by
    rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]
    change ⟪errataCounterexampleDensity 0, errataCounterexampleDensity 0⟫ = 2
    exact errataCounterexampleDensity_inner_self
  rw [hu_norm, hz_norm] at hle
  norm_num at hle

/-- Equivalence between the componentwise payoff variational inequality `IsComponentwiseNNEVI`
and the product-space variational inequality `IsNNEVI`. -/
theorem isComponentwiseNNEVI_iff_isNNEVI {a b s T : ℝ} {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (u : MarketL2 a b n) :
    IsComponentwiseNNEVI G hsT u ↔ IsNNEVI G hsT u := by
  rw [isComponentwiseNNEVI_iff, isNNEVI_iff]
  refine and_congr_right fun hu ↦ ⟨fun hcomp Z hZ ↦ ?_, fun hprod i Z_i hZ_i ↦ ?_⟩
  · rw [← payoffVector_eq_nneGameOperator_add, PiLp.inner_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [payoffVector_apply, PiLp.sub_apply]
    exact hcomp i (Z i) ((mem_admissibleMarketSet_iff.mp hZ) i)
  · have hupd_mem := updateMarketStrategy_mem_admissibleMarketSet hu i hZ_i
    have htest := hprod (updateMarketStrategy u i Z_i) hupd_mem
    rw [← payoffVector_eq_nneGameOperator_add, PiLp.inner_apply] at htest
    have hsum : ∑ j : Fin n, ⟪payoffVector G hsT u j, (updateMarketStrategy u i Z_i - u) j⟫ =
        ⟪marketPayoff G hsT u i, Z_i - u i⟫ := by
      rw [Finset.sum_eq_single i]
      · rw [payoffVector_apply, PiLp.sub_apply, updateMarketStrategy_same]
      · intro j _ hji
        rw [PiLp.sub_apply, updateMarketStrategy_ne _ _ hji, sub_self, inner_zero_right]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rwa [hsum] at htest

/-! ### Reusable Operator-Parametric Projected Contraction Theory -/

/-- One step of the projected affine iteration `u ↦ P_{U^n}(u - ε₀ • (P u + Q))` for a bounded
linear operator `P : L(H^n)` and drift `Q ∈ H^n` when `a < b`. -/
@[expose] noncomputable def projAffineStep {a b : ℝ} (hab : a < b) {n : ℕ}
    (P : MarketL2 a b n →L[ℝ] MarketL2 a b n) (Q : MarketL2 a b n) (ε₀ : ℝ)
    (u : MarketL2 a b n) : MarketL2 a b n :=
  marketProjection hab n (u - ε₀ • (P u + Q))

/-- Definitional unfolding of `projAffineStep`. -/
theorem projAffineStep_def {a b : ℝ} (hab : a < b) {n : ℕ}
    (P : MarketL2 a b n →L[ℝ] MarketL2 a b n) (Q : MarketL2 a b n) (ε₀ : ℝ)
    (u : MarketL2 a b n) :
    projAffineStep hab P Q ε₀ u = marketProjection hab n (u - ε₀ • (P u + Q)) :=
  rfl

/-- Every output of `projAffineStep` lies in `admissibleMarketSet a b n`. -/
theorem projAffineStep_mem {a b : ℝ} (hab : a < b) {n : ℕ}
    (P : MarketL2 a b n →L[ℝ] MarketL2 a b n) (Q : MarketL2 a b n) (ε₀ : ℝ)
    (u : MarketL2 a b n) :
    projAffineStep hab P Q ε₀ u ∈ admissibleMarketSet a b n :=
  marketProjection_mem hab n _

/-- Projected fixed-point characterization of `GameTheory.IsVariationalInequalitySol` for an
affine operator `z ↦ P z + Q` on `admissibleMarketSet a b n` when `0 < ε₀`. -/
theorem isVariationalInequalitySol_iff_projAffineStep_fixed {a b : ℝ} (hab : a < b) {n : ℕ}
    (P : MarketL2 a b n →L[ℝ] MarketL2 a b n) (Q : MarketL2 a b n) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (u : MarketL2 a b n) :
    GameTheory.IsVariationalInequalitySol (admissibleMarketSet a b n) (fun z ↦ P z + Q) u ↔
      projAffineStep hab P Q ε₀ u = u := by
  rw [projAffineStep_def, marketProjection_def]
  exact GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
    (nonempty_admissibleMarketSet hab n) (isComplete_admissibleMarketSet a b n)
    (convex_admissibleMarketSet a b n) hε₀

/-- Iterated sequence `m ↦ (projAffineStep hab P Q ε₀)^[m] u₀` starting from `u₀`. -/
@[expose] noncomputable def projAffineIterSeq {a b : ℝ} (hab : a < b) {n : ℕ}
    (P : MarketL2 a b n →L[ℝ] MarketL2 a b n) (Q : MarketL2 a b n) (ε₀ : ℝ)
    (u₀ : MarketL2 a b n) (m : ℕ) : MarketL2 a b n :=
  (projAffineStep hab P Q ε₀)^[m] u₀

/-- Definitional unfolding of `projAffineIterSeq`. -/
theorem projAffineIterSeq_def {a b : ℝ} (hab : a < b) {n : ℕ}
    (P : MarketL2 a b n →L[ℝ] MarketL2 a b n) (Q : MarketL2 a b n) (ε₀ : ℝ)
    (u₀ : MarketL2 a b n) (m : ℕ) :
    projAffineIterSeq hab P Q ε₀ u₀ m = (projAffineStep hab P Q ε₀)^[m] u₀ :=
  rfl

@[simp, grind =]
theorem projAffineIterSeq_zero {a b : ℝ} (hab : a < b) {n : ℕ}
    (P : MarketL2 a b n →L[ℝ] MarketL2 a b n) (Q : MarketL2 a b n) (ε₀ : ℝ)
    (u₀ : MarketL2 a b n) :
    projAffineIterSeq hab P Q ε₀ u₀ 0 = u₀ :=
  rfl

@[simp, grind =]
theorem projAffineIterSeq_succ {a b : ℝ} (hab : a < b) {n : ℕ}
    (P : MarketL2 a b n →L[ℝ] MarketL2 a b n) (Q : MarketL2 a b n) (ε₀ : ℝ)
    (u₀ : MarketL2 a b n) (m : ℕ) :
    projAffineIterSeq hab P Q ε₀ u₀ (m + 1) =
      projAffineStep hab P Q ε₀ (projAffineIterSeq hab P Q ε₀ u₀ m) :=
  Function.iterate_succ_apply' (projAffineStep hab P Q ε₀) m u₀

/-- For `m ≥ 1`, every iterate `projAffineIterSeq hab P Q ε₀ u₀ m` lies in `admissibleMarketSet`. -/
theorem projAffineIterSeq_mem {a b : ℝ} (hab : a < b) {n : ℕ}
    (P : MarketL2 a b n →L[ℝ] MarketL2 a b n) (Q : MarketL2 a b n) (ε₀ : ℝ)
    (u₀ : MarketL2 a b n) {m : ℕ} (hm : 0 < m) :
    projAffineIterSeq hab P Q ε₀ u₀ m ∈ admissibleMarketSet a b n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [projAffineIterSeq_succ]
  exact projAffineStep_mem hab P Q ε₀ _

private lemma contracting_radicand_bounds {ε_P normP ε₀ : ℝ}
    (hεP : 0 < ε_P) (hP_le : ε_P ≤ normP)
    (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 2 * ε_P * normP⁻¹ ^ 2) :
    0 ≤ 1 - 2 * ε₀ * ε_P + ε₀ ^ 2 * normP ^ 2 ∧
      1 - 2 * ε₀ * ε_P + ε₀ ^ 2 * normP ^ 2 < 1 := by
  have hnorm_pos : 0 < normP := lt_of_lt_of_le hεP hP_le
  have hlt1 : 1 - 2 * ε₀ * ε_P + ε₀ ^ 2 * normP ^ 2 < 1 := by
    have hstep : ε₀ * normP ^ 2 < 2 * ε_P := by
      have h1 := mul_lt_mul_of_pos_right hε₀_lt (sq_pos_of_pos hnorm_pos)
      have hnorm2 : normP ≠ 0 := hnorm_pos.ne'
      have heq : 2 * ε_P * normP⁻¹ ^ 2 * normP ^ 2 = 2 * ε_P := by
        field_simp [hnorm2]
      linarith
    have h2 : ε₀ ^ 2 * normP ^ 2 < 2 * ε₀ * ε_P := by
      nlinarith
    linarith
  have hnonneg : 0 ≤ 1 - 2 * ε₀ * ε_P + ε₀ ^ 2 * normP ^ 2 := by
    have hmin : (1 - ε₀ * normP) ^ 2 ≥ 0 := sq_nonneg _
    have hnorm_sq : 0 ≤ 1 - 2 * ε₀ * normP + ε₀ ^ 2 * normP ^ 2 := by linarith
    have hdiff : 2 * ε₀ * ε_P ≤ 2 * ε₀ * normP := by
      nlinarith
    have hcmp : 1 - 2 * ε₀ * ε_P + ε₀ ^ 2 * normP ^ 2 ≥ 0 := by
      have h0 : 0 ≤ 1 - 2 * ε₀ * normP + ε₀ ^ 2 * normP ^ 2 := hnorm_sq
      have hsq : 0 ≤ (1 - ε₀ * normP) ^ 2 := sq_nonneg _
      have hεP2 : ε_P ^ 2 ≤ normP ^ 2 := pow_le_pow_left₀ hεP.le hP_le 2
      have hdisc : (1 - ε₀ * ε_P) ^ 2 + ε₀ ^ 2 * (normP ^ 2 - ε_P ^ 2) =
          1 - 2 * ε₀ * ε_P + ε₀ ^ 2 * normP ^ 2 := by ring
      nlinarith [sq_nonneg (1 - ε₀ * ε_P), sq_nonneg ε₀]
    exact hcmp
  exact ⟨hnonneg, hlt1⟩

/-- Contraction property of `projAffineStep hab P Q ε₀` on `MarketL2 a b n` when `P` is
`ε_P`-coercive (`0 < ε_P`), `a < b`, `[NeZero n]`, and `ε₀ ∈ (0, 2 * ε_P * ‖P‖⁻¹ ^ 2)`. -/
theorem contractingWith_projAffineStep {a b : ℝ} (hab : a < b) {n : ℕ} [NeZero n]
    {ε_P : ℝ} (hεP : 0 < ε_P) {P : MarketL2 a b n →L[ℝ] MarketL2 a b n}
    (hP : IsCoerciveOperator ε_P P) (Q : MarketL2 a b n) {ε₀ : ℝ}
    (hε₀ : ε₀ ∈ Ioo 0 (2 * ε_P * ‖P‖⁻¹ ^ 2)) :
    ContractingWith
      ⟨Real.sqrt (1 - 2 * ε₀ * ε_P + ε₀ ^ 2 * ‖P‖ ^ 2), Real.sqrt_nonneg _⟩
      (projAffineStep hab P Q ε₀) := by
  have hP_le : ε_P ≤ ‖P‖ := le_opNorm_of_isCoerciveOperator hab hP
  obtain ⟨hrad_nonneg, hrad_lt⟩ := contracting_radicand_bounds hεP hP_le hε₀.1 hε₀.2
  refine ⟨?_, ?_⟩
  · change Real.sqrt (1 - 2 * ε₀ * ε_P + ε₀ ^ 2 * ‖P‖ ^ 2) < 1
    calc Real.sqrt (1 - 2 * ε₀ * ε_P + ε₀ ^ 2 * ‖P‖ ^ 2)
        < Real.sqrt 1 := Real.sqrt_lt_sqrt hrad_nonneg hrad_lt
      _ = 1 := Real.sqrt_one
  · refine (lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_)
    simp only [dist_eq_norm]
    have hnonexp := (lipschitzWith_one_marketProjection hab n).dist_le_mul
      (u - ε₀ • (P u + Q)) (v - ε₀ • (P v + Q))
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hnonexp
    have hrew : (u - ε₀ • (P u + Q)) - (v - ε₀ • (P v + Q)) =
        (u - v) - ε₀ • P (u - v) := by
      rw [map_sub, smul_add, smul_add, sub_sub_sub_comm, add_sub_add_right_eq_sub, ← smul_sub]
    rw [hrew] at hnonexp
    set d := ‖projAffineStep hab P Q ε₀ u - projAffineStep hab P Q ε₀ v‖
    have hd_sq : d ^ 2 ≤ (1 - 2 * ε₀ * ε_P + ε₀ ^ 2 * ‖P‖ ^ 2) * ‖u - v‖ ^ 2 := by
      have h1 : d ^ 2 ≤ ‖(u - v) - ε₀ • P (u - v)‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnonexp 2
      have hexp : ‖(u - v) - ε₀ • P (u - v)‖ ^ 2 =
          ‖u - v‖ ^ 2 - 2 * (ε₀ * ⟪P (u - v), u - v⟫) + ε₀ ^ 2 * ‖P (u - v)‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (u - v), norm_smul,
          Real.norm_of_nonneg hε₀.1.le, mul_pow]
      have hcoer := hP (u - v)
      have hPnorm : ‖P (u - v)‖ ^ 2 ≤ ‖P‖ ^ 2 * ‖u - v‖ ^ 2 := by
        have hp := P.le_opNorm (u - v)
        have h0 := norm_nonneg (P (u - v))
        nlinarith [mul_le_mul hp hp h0 (mul_nonneg (norm_nonneg P) (norm_nonneg (u - v)))]
      have hinner_prod : 2 * (ε₀ * (ε_P * ‖u - v‖ ^ 2)) ≤ 2 * (ε₀ * ⟪P (u - v), u - v⟫) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoer hε₀.1.le) zero_le_two
      have hsq_prod : ε₀ ^ 2 * ‖P (u - v)‖ ^ 2 ≤ ε₀ ^ 2 * (‖P‖ ^ 2 * ‖u - v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hPnorm (sq_nonneg ε₀)
      linarith
    have hrhs_nonneg : 0 ≤ Real.sqrt (1 - 2 * ε₀ * ε_P + ε₀ ^ 2 * ‖P‖ ^ 2) * ‖u - v‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hrhs_sq : (Real.sqrt (1 - 2 * ε₀ * ε_P + ε₀ ^ 2 * ‖P‖ ^ 2) * ‖u - v‖) ^ 2 =
        (1 - 2 * ε₀ * ε_P + ε₀ ^ 2 * ‖P‖ ^ 2) * ‖u - v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad_nonneg]
    exact (abs_le_of_sq_le_sq' (hd_sq.trans_eq hrhs_sq.symm) hrhs_nonneg).2

/-- Unique existence of a fixed point for `projAffineStep hab P Q ε₀` on `MarketL2 a b n` under
coercivity of `P` and step size `ε₀ ∈ (0, 2 * ε_P * ‖P‖⁻¹ ^ 2)`. -/
theorem existsUnique_projAffineStep_fixed {a b : ℝ} (hab : a < b) {n : ℕ} [NeZero n]
    {ε_P : ℝ} (hεP : 0 < ε_P) {P : MarketL2 a b n →L[ℝ] MarketL2 a b n}
    (hP : IsCoerciveOperator ε_P P) (Q : MarketL2 a b n) {ε₀ : ℝ}
    (hε₀ : ε₀ ∈ Ioo 0 (2 * ε_P * ‖P‖⁻¹ ^ 2)) :
    ∃! u : MarketL2 a b n, projAffineStep hab P Q ε₀ u = u := by
  have hc := contractingWith_projAffineStep hab hεP hP Q hε₀
  refine ⟨hc.fixedPoint (projAffineStep hab P Q ε₀), hc.fixedPoint_isFixedPt, fun y hy ↦ ?_⟩
  exact hc.fixedPoint_unique hy

/-- Unique existence of a variational inequality solution for `z ↦ P z + Q` on
`admissibleMarketSet a b n` for any coercive bounded linear operator `P` (`0 < ε_P`) and any
`n : ℕ`. -/
theorem existsUnique_isVariationalInequalitySol_affine {a b : ℝ} (hab : a < b) (n : ℕ)
    {ε_P : ℝ} (hεP : 0 < ε_P) {P : MarketL2 a b n →L[ℝ] MarketL2 a b n}
    (hP : IsCoerciveOperator ε_P P) (Q : MarketL2 a b n) :
    ∃! u : MarketL2 a b n,
      GameTheory.IsVariationalInequalitySol (admissibleMarketSet a b n) (fun z ↦ P z + Q) u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, ⟨mem_admissibleMarketSet_iff.mpr fun i ↦ Fin.elim0 i, fun z _ ↦ ?_⟩,
      fun y _ ↦ Subsingleton.elim y 0⟩
    have hz : z = 0 := Subsingleton.elim z 0
    simp [hz]
  · have : NeZero n := ⟨hn.ne'⟩
    have hP_pos := opNorm_pos_of_isCoerciveOperator hab hεP hP
    let ε₀ := ε_P * ‖P‖⁻¹ ^ 2
    have hε₀ : ε₀ ∈ Ioo 0 (2 * ε_P * ‖P‖⁻¹ ^ 2) := by
      have hinv_pos : 0 < ‖P‖⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hP_pos)
      refine ⟨mul_pos hεP hinv_pos, ?_⟩
      dsimp only [ε₀]
      nlinarith
    obtain ⟨u, hu_fix, hu_uniq⟩ := existsUnique_projAffineStep_fixed hab hεP hP Q hε₀
    refine ⟨u, (isVariationalInequalitySol_iff_projAffineStep_fixed hab P Q hε₀.1 u).mpr hu_fix,
      fun y hy ↦ hu_uniq y
        ((isVariationalInequalitySol_iff_projAffineStep_fixed hab P Q hε₀.1 y).mp hy)⟩

/-- Geometric convergence of `projAffineIterSeq hab P Q ε₀ u₀` from any initial `u₀` to the
unique fixed point `u` of `projAffineStep hab P Q ε₀`. -/
theorem tendsto_projAffineIterSeq {a b : ℝ} (hab : a < b) {n : ℕ} [NeZero n]
    {ε_P : ℝ} (hεP : 0 < ε_P) {P : MarketL2 a b n →L[ℝ] MarketL2 a b n}
    (hP : IsCoerciveOperator ε_P P) (Q : MarketL2 a b n) {ε₀ : ℝ}
    (hε₀ : ε₀ ∈ Ioo 0 (2 * ε_P * ‖P‖⁻¹ ^ 2)) (u₀ : MarketL2 a b n)
    {u : MarketL2 a b n} (hu : projAffineStep hab P Q ε₀ u = u) :
    Tendsto (projAffineIterSeq hab P Q ε₀ u₀) atTop (𝓝 u) := by
  have hc := contractingWith_projAffineStep hab hεP hP Q hε₀
  have hfix : u = hc.fixedPoint (projAffineStep hab P Q ε₀) := hc.fixedPoint_unique hu
  rw [hfix]
  exact hc.tendsto_iterate_fixedPoint u₀

/-- Projected fixed-point map `M(u) = P_{U^n}(u - ε₀ • (P u + Q))` for the noncooperative
game `G`. -/
@[expose] noncomputable def nneStepMap {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₀ : ℝ) (u : MarketL2 a b n) :
    MarketL2 a b n :=
  projAffineStep hab (nneGameOperator G hsT) (gamePayoffConst G hsT) ε₀ u

/-- Definitional unfolding of `nneStepMap`. -/
theorem nneStepMap_def {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₀ : ℝ) (u : MarketL2 a b n) :
    nneStepMap hab G hsT ε₀ u =
      projAffineStep hab (nneGameOperator G hsT) (gamePayoffConst G hsT) ε₀ u :=
  rfl

/-- Projected fixed-point reformulation for `IsNNEVI G hsT u` when `0 < ε₀`. -/
theorem isNNEVI_iff_nneStepMap_fixed {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (u : MarketL2 a b n) :
    IsNNEVI G hsT u ↔ nneStepMap hab G hsT ε₀ u = u := by
  rw [isNNEVI_iff_isVariationalInequalitySol, nneStepMap_def]
  exact isVariationalInequalitySol_iff_projAffineStep_fixed hab
    (nneGameOperator G hsT) (gamePayoffConst G hsT) hε₀ u

/-- Contraction iteration sequence `u^{(m)}` starting at the constant vector `(1, ..., 1) ∈ H^n`. -/
@[expose] noncomputable def nneIterSeq {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₀ : ℝ) (m : ℕ) : MarketL2 a b n :=
  projAffineIterSeq hab (nneGameOperator G hsT) (gamePayoffConst G hsT) ε₀
    (WithLp.toLp 2 fun _ ↦ constL2 a b 1) m

/-- Definitional unfolding of `nneIterSeq`. -/
theorem nneIterSeq_def {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₀ : ℝ) (m : ℕ) :
    nneIterSeq hab G hsT ε₀ m =
      projAffineIterSeq hab (nneGameOperator G hsT) (gamePayoffConst G hsT) ε₀
        (WithLp.toLp 2 fun _ ↦ constL2 a b 1) m :=
  rfl

/-- Unique existence of the fixed point of `nneStepMap hab G hsT ε₀` under coercivity of `P` and
`ε₀ ∈ (0, 2 * ε_P * ‖P‖⁻¹ ^ 2)`. -/
theorem existsUnique_nneStepMap_fixed {a b s T : ℝ} (hab : a < b) {n : ℕ} [NeZero n]
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) {ε_P : ℝ} (hεP : 0 < ε_P)
    (hP : IsCoerciveOperator ε_P (nneGameOperator G hsT))
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioo 0 (2 * ε_P * ‖nneGameOperator G hsT‖⁻¹ ^ 2)) :
    ∃! u : MarketL2 a b n, nneStepMap hab G hsT ε₀ u = u :=
  existsUnique_projAffineStep_fixed hab hεP hP (gamePayoffConst G hsT) hε₀

/-- Unique existence of the variational inequality equilibrium `IsNNEVI G hsT` under coercivity of
`nneGameOperator G hsT` for all `n : ℕ`. -/
theorem existsUnique_isNNEVI {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) {ε_P : ℝ} (hεP : 0 < ε_P)
    (hP : IsCoerciveOperator ε_P (nneGameOperator G hsT)) :
    ∃! u : MarketL2 a b n, IsNNEVI G hsT u := by
  simp_rw [isNNEVI_iff_isVariationalInequalitySol]
  exact existsUnique_isVariationalInequalitySol_affine hab n hεP hP (gamePayoffConst G hsT)

/-- Unique existence of the strengthened global a.e. equilibrium `IsStrongNNE G hsT` under
coercivity of `nneGameOperator G hsT` (hence also existence of an `IsNNE`). -/
theorem existsUnique_isStrongNNE {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) {ε_P : ℝ} (hεP : 0 < ε_P)
    (hP : IsCoerciveOperator ε_P (nneGameOperator G hsT)) :
    ∃! u : MarketL2 a b n, IsStrongNNE G hsT u := by
  simp_rw [← isComponentwiseNNEVI_iff_isStrongNNE, isComponentwiseNNEVI_iff_isNNEVI]
  exact existsUnique_isNNEVI hab G hsT hεP hP

/-- Convergence of the projected contraction iterates `nneIterSeq hab G hsT ε₀` to the unique
fixed point `u` (which is also the unique `IsNNEVI` and `IsStrongNNE` solution). -/
theorem tendsto_nneIterSeq {a b s T : ℝ} (hab : a < b) {n : ℕ} [NeZero n]
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) {ε_P : ℝ} (hεP : 0 < ε_P)
    (hP : IsCoerciveOperator ε_P (nneGameOperator G hsT))
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioo 0 (2 * ε_P * ‖nneGameOperator G hsT‖⁻¹ ^ 2))
    {u : MarketL2 a b n} (hu : nneStepMap hab G hsT ε₀ u = u) :
    Tendsto (nneIterSeq hab G hsT ε₀) atTop (𝓝 u) :=
  tendsto_projAffineIterSeq hab hεP hP (gamePayoffConst G hsT) hε₀ _ hu

end Papers.arxiv_2508_07623
