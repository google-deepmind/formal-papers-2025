module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Towards
   Understanding Gradient Flow Dynamics of Homogeneous Neural Networks Beyond the Origin",
   arXiv:2502.15952 (v1), https://arxiv.org/abs/2502.15952. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Papers.arxiv_2502_15952.Setup

import PaperLib.Analysis.ODE.LocalDependence
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Maximal ODE Solutions, Global Existence, and Early Directional Convergence

Formalization of the ODE solution operators $\bm{\psi}(t, w_0)$ (`gfSol`) and
$\bm{\phi}(t, u_0)$ (`ncfSol`) on maximal forward existence intervals `[0, gfMaxTime)` and
`[0, ncfMaxTime)`, global forward existence (`L = 2` unconditionally and `L ≥ 2` for losses
bounded below), monotonicity along flows, continuous dependence on initializations, invariance away
from the origin, the stable set `stableSet`, and Lemma `\label{lemma_early_dc}`
(`early_directional_convergence_from_stableSet`) from Kumar & Haupt, `arXiv:2502.15952v3`.

## Main declarations

* `IsPosHomogNetwork.abs_le_mul_rpow`, `IsPosHomogNetwork.norm_grad_le_mul_rpow`,
  `neuralCorrelation_abs_le_mul_rpow`, `neuralCorrelation_norm_grad_le_mul_rpow`: sphere-compactness
  polynomial (`rpow`) growth bounds.
* `maximalForwardTime`, `maximalForwardSol`: maximal forward ODE time and trajectory for any
  locally Lipschitz vector field on `EuclideanSpace ℝ (Fin k)`.
* `ncfMaxTime`, `ncfSol`, `gfMaxTime`, `gfSol`: maximal forward trajectories of the NCF gradient
  flow $\dot{u} = \nabla \mathcal{N}(u)$ and the training-loss gradient flow
  $\dot{w} = -\nabla \mathcal{L}(w)$.
* `ncfMaxTime_eq_top_of_two`, `gfMaxTime_eq_top_of_two`, `gfMaxTime_eq_top_of_bddBelow`: global
  forward existence theorems.
* `ncfSol_ne_zero`, `gfSol_ne_zero`: backward-uniqueness invariance away from `0`.
* `gfSol_tendstoUniformlyOn_of_tendsto`: uniform convergence on `[0, T]` with varying initial
  conditions.
* `ncfApproachFilter`, `stableSet`, `early_directional_convergence_from_stableSet`: the stable set
  $\mathcal{S}(w_*)$ and early directional convergence.

## Source correspondence

* `sample.tex`:
  - Eq. `\label{gf_eq}`: `gfSol`, `gfMaxTime`.
  - Eq. `\label{ncf_gf}`: `ncfSol`, `ncfMaxTime`.
  - Def. of $\mathcal{S}(u_*)$: `ncfApproachFilter`, `stableSet`.
  - Lem. `\label{lemma_early_dc}`: `early_directional_convergence_from_stableSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

/-! ### 1. Polynomial Growth Estimates & Unit-Vector Geometry -/

section GrowthAndGeometry

variable {d k n : ℕ}

private lemma le_mul_rpow_of_continuous_posHomog {k : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {p : ℝ}
    (hcont : Continuous f) (hz : f 0 = 0)
    (hhom : ∀ {c : ℝ}, 0 < c → ∀ u : EuclideanSpace ℝ (Fin k), f (c • u) = c ^ p * f u) :
    ∃ μ ≥ (0 : ℝ), ∀ w : EuclideanSpace ℝ (Fin k), f w ≤ μ * ‖w‖ ^ p := by
  obtain ⟨M, hM⟩ := ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin k)) 1).image_of_continuousOn
    hcont.continuousOn).bddAbove
  refine ⟨max M 0, le_max_right M 0, fun w ↦ ?_⟩
  by_cases hw : w = 0
  · simp only [hw, hz, norm_zero]
    exact mul_nonneg (le_max_right M 0) (Real.rpow_nonneg le_rfl _)
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let u : EuclideanSpace ℝ (Fin k) := ‖w‖⁻¹ • w
    have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
    have hfu : f u ≤ max M 0 := (hM ⟨u, hu, rfl⟩).trans (le_max_left M 0)
    have hhw : w = ‖w‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hwn.ne']
    conv_lhs => rw [hhw, hhom hwn u]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hfu (Real.rpow_nonneg hwn.le _)

/-- Any positively `L`-homogeneous network output satisfies a uniform `rpow` growth bound
`|H z w| ≤ μ * ‖w‖ ^ L`. -/
theorem IsPosHomogNetwork.abs_le_mul_rpow
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (z : EuclideanSpace ℝ (Fin d)) :
    ∃ μ ≥ (0 : ℝ), ∀ w : EuclideanSpace ℝ (Fin k), |H z w| ≤ μ * ‖w‖ ^ L :=
  le_mul_rpow_of_continuous_posHomog (hH.contDiff_one z).continuous.abs
    (by simp [hH.zero_value z]) fun hc u ↦ by
      rw [hH.posHomog z hc u, abs_mul, abs_of_nonneg (Real.rpow_nonneg hc.le _)]

/-- Any positively `L`-homogeneous network gradient satisfies `‖∇ (H z) w‖ ≤ μ * ‖w‖ ^ (L - 1)`. -/
theorem IsPosHomogNetwork.norm_grad_le_mul_rpow
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (z : EuclideanSpace ℝ (Fin d)) :
    ∃ μ ≥ (0 : ℝ), ∀ w : EuclideanSpace ℝ (Fin k), ‖∇ (H z) w‖ ≤ μ * ‖w‖ ^ (L - 1) :=
  le_mul_rpow_of_continuous_posHomog (hH.locallyLipschitz_grad z).continuous.norm
    (by simp [hH.gradient_zero z]) fun hc u ↦ by
      rw [euler_gradient_smul (hH.posHomog z) hc u, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg hc.le _)]

/-- The NCF satisfies a global `rpow` growth bound `|N(w)| ≤ μ * ‖w‖ ^ L`. -/
theorem neuralCorrelation_abs_le_mul_rpow
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) :
    ∃ μ ≥ (0 : ℝ), ∀ w : EuclideanSpace ℝ (Fin k),
      |neuralCorrelation H x y ℓ w| ≤ μ * ‖w‖ ^ L :=
  let hhom := neuralCorrelation_isPosHomog hH x y ℓ
  le_mul_rpow_of_continuous_posHomog
    (neuralCorrelation_differentiable hH x y ℓ).continuous.abs
    (by rw [zero_value_of_isPosHomog (by linarith [hH.deg_ge_two]) hhom, abs_zero])
    fun hc u ↦ by
      rw [hhom hc u, abs_mul, abs_of_nonneg (Real.rpow_nonneg hc.le _)]

/-- The NCF gradient satisfies a global `rpow` growth bound `‖∇ N(w)‖ ≤ μ * ‖w‖ ^ (L - 1)`. -/
theorem neuralCorrelation_norm_grad_le_mul_rpow
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) :
    ∃ μ ≥ (0 : ℝ), ∀ w : EuclideanSpace ℝ (Fin k),
      ‖∇ (neuralCorrelation H x y ℓ) w‖ ≤ μ * ‖w‖ ^ (L - 1) :=
  let hhom := neuralCorrelation_isPosHomog hH x y ℓ
  le_mul_rpow_of_continuous_posHomog
    (neuralCorrelation_locallyLipschitz_grad hH x y ℓ).continuous.norm
    (by rw [euler_gradient_zero_of_one_lt (by linarith [hH.deg_ge_two]) hhom, norm_zero])
    fun hc u ↦ by
      rw [euler_gradient_smul hhom hc u, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg hc.le _)]

/-- Distance between two normalized nonzero vectors is bounded by `2 * ‖u - v‖ / ‖v‖`. -/
theorem norm_inv_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u - v‖ / ‖v‖ := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsplit : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v = ‖v‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • u := by
    rw [smul_sub, sub_smul]; abel
  have h1 : ‖‖v‖⁻¹ • (u - v)‖ = ‖u - v‖ / ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_eq_div]
  have h2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • u‖ ≤ ‖u - v‖ / ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hid : ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) := by
      field_simp [hun.ne', hvn.ne']
    rw [hid, abs_div, abs_of_pos (mul_pos hun hvn)]
    calc |‖v‖ - ‖u‖| / (‖u‖ * ‖v‖) * ‖u‖ = |‖v‖ - ‖u‖| / ‖v‖ := by
          field_simp [hun.ne', hvn.ne']
      _ ≤ ‖v - u‖ / ‖v‖ := div_le_div_of_nonneg_right (abs_norm_sub_norm_le v u) hvn.le
      _ = ‖u - v‖ / ‖v‖ := by rw [norm_sub_rev]
  calc ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ ‖‖v‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • u‖ :=
        hsplit ▸ norm_add_le _ _
    _ ≤ ‖u - v‖ / ‖v‖ + ‖u - v‖ / ‖v‖ := add_le_add h1.le h2
    _ = 2 * ‖u - v‖ / ‖v‖ := by ring

/-- Exact identity `1 - ⟪u, v⟫_ℝ = ‖u - v‖ ^ 2 / 2` for unit vectors `u, v`. -/
theorem one_sub_inner_unit_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    1 - ⟪u, v⟫_ℝ = ‖u - v‖ ^ 2 / 2 := by
  have h := norm_sub_sq_real u v
  rw [hu, hv] at h
  linarith

end GrowthAndGeometry

/-! ### 2. Maximal Forward ODE Flows for Locally Lipschitz Fields -/

section MaximalFlow

variable {k : ℕ}

/-- Maximal forward existence dichotomy on `EuclideanSpace ℝ (Fin k)` using `ODE.CompactExit`. -/
theorem exists_maximalForwardSol
    {v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hv : LocallyLipschitz v) (w₀ : EuclideanSpace ℝ (Fin k)) :
    ∃ Tmax : WithTop ℝ, ∃ x : ℝ → EuclideanSpace ℝ (Fin k),
      0 < Tmax ∧
      (Tmax = ⊤ → ODE.IsGlobalForwardODESol v univ w₀ x) ∧
      (∀ T : ℝ, Tmax = (T : WithTop ℝ) → 0 < T ∧
        ODE.forwardExistenceSet v univ w₀ = Ico 0 T ∧
        ODE.IsForwardODESolIco v univ w₀ T x ∧
        Tendsto (fun t ↦ ‖x t‖) (𝓝[<] T) atTop) := by
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hv.locallyLipschitzOn
      (mem_univ w₀) with
    ⟨x, hx, _⟩ | ⟨T, hT, x, hS, hx, _, hexit⟩
  · exact ⟨⊤, x, WithTop.coe_lt_top 0, fun _ ↦ hx, fun _ h ↦ by simp at h⟩
  · refine ⟨(T : WithTop ℝ), x, WithTop.coe_pos.mpr hT, fun h ↦ by simp at h, fun T' hT' ↦ ?_⟩
    obtain rfl : T = T' := WithTop.coe_inj.mp hT'
    refine ⟨hT, hS, hx, ?_⟩
    exact ODE.tendsto_norm_atTop_of_compact_exit fun K hK ↦ hexit K hK (subset_univ K)

/-- Canonical maximal forward existence time `T_max ∈ (0, ∞]` for `x' = v(x)` starting at `w₀`. -/
noncomputable def maximalForwardTime
    (v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (w₀ : EuclideanSpace ℝ (Fin k)) : WithTop ℝ := by
  classical
  exact if hv : LocallyLipschitz v then Classical.choose (exists_maximalForwardSol hv w₀) else ⊤

/-- Canonical maximal forward solution curve for `x' = v(x)` starting at `w₀`. -/
noncomputable def maximalForwardSol
    (v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (w₀ : EuclideanSpace ℝ (Fin k)) : ℝ → EuclideanSpace ℝ (Fin k) := by
  classical
  exact if hv : LocallyLipschitz v then
    Classical.choose (Classical.choose_spec (exists_maximalForwardSol hv w₀))
  else fun _ ↦ w₀

theorem maximalForwardTime_pos {v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (w₀ : EuclideanSpace ℝ (Fin k)) : 0 < maximalForwardTime v w₀ := by
  classical
  dsimp only [maximalForwardTime]
  split_ifs with hv
  · exact (Classical.choose_spec (Classical.choose_spec (exists_maximalForwardSol hv w₀))).1
  · exact WithTop.coe_lt_top 0

theorem maximalForwardSol_isGlobal {v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hv : LocallyLipschitz v) (w₀ : EuclideanSpace ℝ (Fin k))
    (hTop : maximalForwardTime v w₀ = ⊤) :
    ODE.IsGlobalForwardODESol v univ w₀ (maximalForwardSol v w₀) := by
  classical
  dsimp only [maximalForwardTime] at hTop
  dsimp only [maximalForwardSol]
  split_ifs at hTop
  split_ifs
  exact (Classical.choose_spec (Classical.choose_spec (exists_maximalForwardSol hv w₀))).2.1 hTop

theorem maximalForwardSol_isIco {v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hv : LocallyLipschitz v) (w₀ : EuclideanSpace ℝ (Fin k)) {T : ℝ}
    (hT : maximalForwardTime v w₀ = (T : WithTop ℝ)) :
    0 < T ∧ ODE.forwardExistenceSet v univ w₀ = Ico 0 T ∧
      ODE.IsForwardODESolIco v univ w₀ T (maximalForwardSol v w₀) ∧
      Tendsto (fun t ↦ ‖maximalForwardSol v w₀ t‖) (𝓝[<] T) atTop := by
  classical
  dsimp only [maximalForwardTime] at hT
  dsimp only [maximalForwardSol]
  split_ifs at hT
  split_ifs
  exact (Classical.choose_spec (Classical.choose_spec (exists_maximalForwardSol hv w₀))).2.2 T hT

theorem maximalForwardSol_zero {v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (w₀ : EuclideanSpace ℝ (Fin k)) : maximalForwardSol v w₀ 0 = w₀ := by
  classical
  by_cases hv : LocallyLipschitz v
  · cases hT : maximalForwardTime v w₀ with
    | top => exact (maximalForwardSol_isGlobal hv w₀ hT).apply_zero
    | coe T => exact (maximalForwardSol_isIco hv w₀ hT).2.2.1.apply_zero
  · dsimp only [maximalForwardSol]
    split_ifs
    rfl

theorem maximalForwardSol_isLocalForwardODESol
    {v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hv : LocallyLipschitz v) (w₀ : EuclideanSpace ℝ (Fin k))
    {T : ℝ} (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < maximalForwardTime v w₀) :
    ODE.IsLocalForwardODESol v univ w₀ T (maximalForwardSol v w₀) := by
  cases hmax : maximalForwardTime v w₀ with
  | top => exact (maximalForwardSol_isGlobal hv w₀ hmax).restrict_Icc hT0
  | coe Tm =>
    rw [hmax, WithTop.coe_lt_coe] at hT
    exact (maximalForwardSol_isIco hv w₀ hmax).2.2.1.restrict_Icc hT0 hT

theorem maximalForwardSol_continuousOn
    {v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hv : LocallyLipschitz v) (w₀ : EuclideanSpace ℝ (Fin k))
    {T : ℝ} (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < maximalForwardTime v w₀) :
    ContinuousOn (maximalForwardSol v w₀) (Icc 0 T) :=
  (maximalForwardSol_isLocalForwardODESol hv w₀ hT0 hT).continuousOn

theorem maximalForwardSol_hasDerivWithinAt
    {v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hv : LocallyLipschitz v) (w₀ : EuclideanSpace ℝ (Fin k))
    {t : ℝ} (ht0 : 0 ≤ t) (ht : (t : WithTop ℝ) < maximalForwardTime v w₀) :
    HasDerivWithinAt (maximalForwardSol v w₀) (v (maximalForwardSol v w₀ t)) (Ici t) t := by
  cases hmax : maximalForwardTime v w₀ with
  | top => exact (maximalForwardSol_isGlobal hv w₀ hmax).hasDerivWithinAt_Ici ht0
  | coe Tm =>
    rw [hmax, WithTop.coe_lt_coe] at ht
    exact (maximalForwardSol_isIco hv w₀ hmax).2.2.1.hasDerivWithinAt_Ici ⟨ht0, ht⟩

theorem maximalForwardSol_hasDerivAt
    {v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hv : LocallyLipschitz v) (w₀ : EuclideanSpace ℝ (Fin k))
    {t : ℝ} (ht0 : 0 < t) (ht : (t : WithTop ℝ) < maximalForwardTime v w₀) :
    HasDerivAt (maximalForwardSol v w₀) (v (maximalForwardSol v w₀ t)) t := by
  cases hmax : maximalForwardTime v w₀ with
  | top => exact (maximalForwardSol_isGlobal hv w₀ hmax).hasDerivAt ht0
  | coe Tm =>
    rw [hmax, WithTop.coe_lt_coe] at ht
    exact (maximalForwardSol_isIco hv w₀ hmax).2.2.1.hasDerivAt ⟨ht0, ht⟩

theorem maximalForwardSol_eqOn_of_isLocalForwardODESol
    {v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (hv : LocallyLipschitz v)
    {w₀ : EuclideanSpace ℝ (Fin k)} {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin k)}
    (hy : ODE.IsLocalForwardODESol v univ w₀ T y) :
    (T : WithTop ℝ) < maximalForwardTime v w₀ ∧
      EqOn y (maximalForwardSol v w₀) (Icc 0 T) := by
  have hT_lt : (T : WithTop ℝ) < maximalForwardTime v w₀ := by
    cases hmax : maximalForwardTime v w₀ with
    | top => exact WithTop.coe_lt_top T
    | coe Tm =>
      have hS := (maximalForwardSol_isIco hv w₀ hmax).2.1
      have hmem : T ∈ ODE.forwardExistenceSet v univ w₀ := ⟨y, hy⟩
      rw [hS] at hmem
      exact WithTop.coe_lt_coe.mpr hmem.2
  exact ⟨hT_lt, ODE.eqOn_Icc_of_locallyLipschitzOn hv.locallyLipschitzOn hy
    (maximalForwardSol_isLocalForwardODESol hv w₀ hy.nonneg hT_lt)⟩

theorem maximalForwardSol_shift
    {v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hv : LocallyLipschitz v) (w₀ : EuclideanSpace ℝ (Fin k)) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : ((s + t : ℝ) : WithTop ℝ) < maximalForwardTime v w₀) :
    ((t : ℝ) : WithTop ℝ) < maximalForwardTime v (maximalForwardSol v w₀ s) ∧
      maximalForwardSol v w₀ (s + t) =
        maximalForwardSol v (maximalForwardSol v w₀ s) t := by
  have hloc := maximalForwardSol_isLocalForwardODESol hv w₀ (add_nonneg hs ht) hst
  have hsh := hloc.shift ⟨hs, by linarith⟩
  have hsh' : ODE.IsLocalForwardODESol v univ (maximalForwardSol v w₀ s) t
      (fun u ↦ maximalForwardSol v w₀ (u + s)) := by
    simpa only [add_sub_cancel_left] using hsh
  obtain ⟨ht_lt, heq⟩ := maximalForwardSol_eqOn_of_isLocalForwardODESol hv hsh'
  refine ⟨ht_lt, ?_⟩
  have hval := heq ⟨ht, le_rfl⟩
  dsimp at hval
  rw [add_comm t s] at hval
  exact hval

/-- If `v` is locally Lipschitz and `v 0 = 0`, any nonzero initialization stays nonzero on its
entire maximal forward existence interval `[0, Tmax)`. -/
theorem maximalForwardSol_ne_zero
    {v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hv : LocallyLipschitz v) (hv0 : v 0 = 0) {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : w₀ ≠ 0)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : (t : WithTop ℝ) < maximalForwardTime v w₀) :
    maximalForwardSol v w₀ t ≠ 0 := by
  intro hzero
  have hsol := (maximalForwardSol_isLocalForwardODESol hv w₀ ht0 ht).to_isLocalODESolIcc
  have h0sol : ODE.IsLocalODESolIcc v univ 0 t (fun _ ↦ 0) :=
    ⟨ht0, fun _ _ ↦ mem_univ _, fun s _ ↦ by
      simpa only [hv0] using (hasDerivWithinAt_const s (Icc 0 t) (0 : EuclideanSpace ℝ (Fin k)))⟩
  have heq := ODE.eqOn_Icc_of_locallyLipschitzOn_right hv.locallyLipschitzOn hsol h0sol hzero
  have h0 := heq ⟨le_rfl, ht0⟩
  rw [maximalForwardSol_zero] at h0
  exact hw₀ h0

end MaximalFlow

/-! ### 3. NCF and Training-Loss Flows, Global Existence, and Monotonicity -/

section FlowOperators

variable {d k n : ℕ}

/-- Maximal forward existence time for the NCF gradient flow $\dot{u} = \nabla \mathcal{N}(u)$. -/
noncomputable def ncfMaxTime
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin k)) : WithTop ℝ :=
  maximalForwardTime (fun u ↦ ∇ (neuralCorrelation H x y ℓ) u) u₀

/-- Maximal forward trajectory $\bm{\phi}(t, u_0)$ of $\dot{u} = \nabla \mathcal{N}(u)$. -/
noncomputable def ncfSol
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin k)) : ℝ → EuclideanSpace ℝ (Fin k) :=
  maximalForwardSol (fun u ↦ ∇ (neuralCorrelation H x y ℓ) u) u₀

/-- Maximal forward existence time for training gradient flow $\dot{w} = -\nabla \mathcal{L}(w)$. -/
noncomputable def gfMaxTime
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin k)) : WithTop ℝ :=
  maximalForwardTime (fun w ↦ -trainingLossGrad H x y ℓ w) w₀

/-- Maximal forward trajectory $\bm{\psi}(t, w_0)$ of $\dot{w} = -\nabla \mathcal{L}(w)$. -/
noncomputable def gfSol
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin k)) : ℝ → EuclideanSpace ℝ (Fin k) :=
  maximalForwardSol (fun w ↦ -trainingLossGrad H x y ℓ w) w₀

theorem ncfMaxTime_pos (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin k)) : 0 < ncfMaxTime H x y ℓ u₀ :=
  maximalForwardTime_pos u₀

theorem ncfSol_zero (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin k)) : ncfSol H x y ℓ u₀ 0 = u₀ :=
  maximalForwardSol_zero u₀

theorem gfMaxTime_pos (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin k)) : 0 < gfMaxTime H x y ℓ w₀ :=
  maximalForwardTime_pos w₀

theorem gfSol_zero (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin k)) : gfSol H x y ℓ w₀ 0 = w₀ :=
  maximalForwardSol_zero w₀

theorem ncfSol_isLocalForwardODESol
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin k))
    {T : ℝ} (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < ncfMaxTime H x y ℓ u₀) :
    ODE.IsLocalForwardODESol (fun u ↦ ∇ (neuralCorrelation H x y ℓ) u) univ u₀ T
      (ncfSol H x y ℓ u₀) :=
  maximalForwardSol_isLocalForwardODESol (neuralCorrelation_locallyLipschitz_grad hH x y ℓ)
    u₀ hT0 hT

theorem gfSol_isLocalForwardODESol
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w₀ : EuclideanSpace ℝ (Fin k)) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : (T : WithTop ℝ) < gfMaxTime H x y ℓ w₀) :
    ODE.IsLocalForwardODESol (fun w ↦ -trainingLossGrad H x y ℓ w) univ w₀ T
      (gfSol H x y ℓ w₀) :=
  maximalForwardSol_isLocalForwardODESol (trainingLossGrad_locallyLipschitz hH hℓ x).neg w₀ hT0 hT

theorem gfSol_shift
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w₀ : EuclideanSpace ℝ (Fin k)) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : ((s + t : ℝ) : WithTop ℝ) < gfMaxTime H x y ℓ w₀) :
    ((t : ℝ) : WithTop ℝ) < gfMaxTime H x y ℓ (gfSol H x y ℓ w₀ s) ∧
      gfSol H x y ℓ w₀ (s + t) = gfSol H x y ℓ (gfSol H x y ℓ w₀ s) t :=
  maximalForwardSol_shift (trainingLossGrad_locallyLipschitz hH hℓ x).neg w₀ hs ht hst

theorem ncfSol_ne_zero
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) {u₀ : EuclideanSpace ℝ (Fin k)} (hu₀ : u₀ ≠ 0)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : (t : WithTop ℝ) < ncfMaxTime H x y ℓ u₀) :
    ncfSol H x y ℓ u₀ t ≠ 0 :=
  maximalForwardSol_ne_zero (neuralCorrelation_locallyLipschitz_grad hH x y ℓ)
    (euler_gradient_zero_of_one_lt (by linarith [hH.deg_ge_two])
      (neuralCorrelation_isPosHomog hH x y ℓ))
    hu₀ ht0 ht

theorem gfSol_ne_zero
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : w₀ ≠ 0)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : (t : WithTop ℝ) < gfMaxTime H x y ℓ w₀) :
    gfSol H x y ℓ w₀ t ≠ 0 :=
  maximalForwardSol_ne_zero (trainingLossGrad_locallyLipschitz hH hℓ x).neg
    (by rw [Pi.neg_apply, gradient_trainingLoss_zero_eq_zero hH ℓ x y, neg_zero])
    hw₀ ht0 ht

/-- In the 2-homogeneous case (`L = 2`), the NCF gradient flow exists globally on `[0, ∞)`. -/
theorem ncfMaxTime_eq_top_of_two
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin k)) :
    ncfMaxTime H x y ℓ u₀ = ⊤ := by
  by_contra hne
  cases hmax : ncfMaxTime H x y ℓ u₀ with
  | top => exact hne hmax
  | coe Tm =>
    have hv := neuralCorrelation_locallyLipschitz_grad hH x y ℓ
    obtain ⟨hTm_pos, _, hsol, hblow⟩ := maximalForwardSol_isIco hv u₀ hmax
    obtain ⟨μ, hμ, hN_bdd⟩ := neuralCorrelation_abs_le_mul_rpow hH x y ℓ
    let z := ncfSol H x y ℓ u₀
    have hz0 : z 0 = u₀ := ncfSol_zero H x y ℓ u₀
    have hnorm_bdd : ∀ t ∈ Ico 0 Tm,
        ‖z t‖ ^ 2 ≤ ‖u₀‖ ^ 2 * Real.exp (4 * μ * Tm) := fun t ht ↦ by
      have hloc := hsol.restrict_Icc ht.1 ht.2
      have hV_cont : ContinuousOn (fun s ↦ ‖z s‖ ^ 2) (Icc 0 t) :=
        hloc.continuousOn.norm.pow 2
      have hV_d : ∀ s ∈ Ico 0 t, HasDerivWithinAt (fun s ↦ ‖z s‖ ^ 2)
          (2 * ⟪z s, ∇ (neuralCorrelation H x y ℓ) (z s)⟫_ℝ) (Ici s) s := fun s hs ↦
        ODE.hasDerivWithinAt_norm_sq (hloc.hasDerivWithinAt_Ici hs)
      have hV_le : ∀ s ∈ Ico 0 t,
          2 * ⟪z s, ∇ (neuralCorrelation H x y ℓ) (z s)⟫_ℝ ≤ -(-4 * μ) * ‖z s‖ ^ 2 := fun s _ ↦ by
        have heul := euler_inner_gradient_self (neuralCorrelation_isPosHomog hH x y ℓ)
          (neuralCorrelation_differentiable hH x y ℓ (z s))
        have hN : |neuralCorrelation H x y ℓ (z s)| ≤ μ * ‖z s‖ ^ 2 := by
          simpa only [Real.rpow_two] using hN_bdd (z s)
        have hle := (abs_le.mp hN).2
        linarith
      have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_d hV_le
        ⟨ht.1, le_rfl⟩
      rw [hz0, sub_zero] at hgron
      have hexp : Real.exp (-((-4 * μ) * t)) ≤ Real.exp (4 * μ * Tm) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.2])
      exact hgron.trans (mul_le_mul_of_nonneg_left hexp (sq_nonneg _))
    let B : ℝ := Real.sqrt (‖u₀‖ ^ 2 * Real.exp (4 * μ * Tm))
    have hnot : ∀ t ∈ Ioo 0 Tm, ‖z t‖ ≤ B := fun t ht ↦
      Real.le_sqrt_of_sq_le (hnorm_bdd t ⟨ht.1.le, ht.2⟩)
    have hmem : ∀ᶠ t in 𝓝[<] Tm, ‖z t‖ ≤ B :=
      mem_of_superset (Ioo_mem_nhdsLT hTm_pos) hnot
    obtain ⟨t, ht1, ht2⟩ := (hmem.and (hblow.eventually (eventually_gt_atTop B))).exists
    dsimp only [z, ncfSol] at ht1
    linarith

/-- In the 2-homogeneous case (`L = 2`), the training-loss gradient flow exists globally on `[0, ∞)`
even without assuming the loss is bounded below. -/
theorem gfMaxTime_eq_top_of_two
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w₀ : EuclideanSpace ℝ (Fin k)) :
    gfMaxTime H x y ℓ w₀ = ⊤ := by
  by_contra hne
  cases hmax : gfMaxTime H x y ℓ w₀ with
  | top => exact hne hmax
  | coe Tm =>
    have hv := (trainingLossGrad_locallyLipschitz hH hℓ x).neg
    obtain ⟨hTm_pos, _, hsol, hblow⟩ := maximalForwardSol_isIco hv w₀ hmax
    obtain ⟨μ, hμ, hN_bdd⟩ := neuralCorrelation_abs_le_mul_rpow hH x y ℓ
    let z := gfSol H x y ℓ w₀
    have hz0 : z 0 = w₀ := gfSol_zero H x y ℓ w₀
    have hnorm_bdd : ∀ t ∈ Ico 0 Tm,
        ‖z t‖ ^ 2 ≤ ‖w₀‖ ^ 2 * Real.exp (4 * μ * Tm) := fun t ht ↦ by
      have hloc := hsol.restrict_Icc ht.1 ht.2
      have hV_cont : ContinuousOn (fun s ↦ ‖z s‖ ^ 2) (Icc 0 t) :=
        hloc.continuousOn.norm.pow 2
      have hV_d : ∀ s ∈ Ico 0 t, HasDerivWithinAt (fun s ↦ ‖z s‖ ^ 2)
          (2 * ⟪z s, -trainingLossGrad H x y ℓ (z s)⟫_ℝ) (Ici s) s := fun s hs ↦
        ODE.hasDerivWithinAt_norm_sq (hloc.hasDerivWithinAt_Ici hs)
      have hV_le : ∀ s ∈ Ico 0 t,
          2 * ⟪z s, -trainingLossGrad H x y ℓ (z s)⟫_ℝ ≤ -(-4 * μ) * ‖z s‖ ^ 2 := fun s _ ↦ by
        have hrad := inner_neg_trainingLossGrad_le hH hℓ x (z s)
        have hN : |neuralCorrelation H x y ℓ (z s)| ≤ μ * ‖z s‖ ^ 2 := by
          simpa only [Real.rpow_two] using hN_bdd (z s)
        have hle := (abs_le.mp hN).2
        linarith
      have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_d hV_le
        ⟨ht.1, le_rfl⟩
      rw [hz0, sub_zero] at hgron
      have hexp : Real.exp (-((-4 * μ) * t)) ≤ Real.exp (4 * μ * Tm) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.2])
      exact hgron.trans (mul_le_mul_of_nonneg_left hexp (sq_nonneg _))
    let B : ℝ := Real.sqrt (‖w₀‖ ^ 2 * Real.exp (4 * μ * Tm))
    have hnot : ∀ t ∈ Ioo 0 Tm, ‖z t‖ ≤ B := fun t ht ↦
      Real.le_sqrt_of_sq_le (hnorm_bdd t ⟨ht.1.le, ht.2⟩)
    have hmem : ∀ᶠ t in 𝓝[<] Tm, ‖z t‖ ≤ B :=
      mem_of_superset (Ioo_mem_nhdsLT hTm_pos) hnot
    obtain ⟨t, ht1, ht2⟩ := (hmem.and (hblow.eventually (eventually_gt_atTop B))).exists
    dsimp only [z, gfSol] at ht1
    change B < ‖maximalForwardSol (fun w ↦ -trainingLossGrad H x y ℓ w) w₀ t‖ at ht2
    linarith

/-- For any `L ≥ 2`, if each training loss term $p \mapsto \ell(p, y_i)$ is bounded below, then
the training-loss gradient flow exists globally on `[0, ∞)`. -/
theorem gfMaxTime_eq_top_of_bddBelow
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (hbdd : ∀ i : Fin n, BddBelow (Set.range fun p ↦ ℓ p (y i)))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (w₀ : EuclideanSpace ℝ (Fin k)) :
    gfMaxTime H x y ℓ w₀ = ⊤ := by
  by_contra hne
  cases hmax : gfMaxTime H x y ℓ w₀ with
  | top => exact hne hmax
  | coe Tm =>
    have hv := (trainingLossGrad_locallyLipschitz hH hℓ x).neg
    obtain ⟨hTm_pos, _, hsol, hblow⟩ := maximalForwardSol_isIco hv w₀ hmax
    let m : ℝ := ∑ i : Fin n, sInf (Set.range fun p ↦ ℓ p (y i))
    have hm_le : ∀ w, m ≤ trainingLoss H x y ℓ w := fun w ↦
      Finset.sum_le_sum fun i _ ↦ csInf_le (hbdd i) ⟨H (x i) w, rfl⟩
    let D : ℝ := max (trainingLoss H x y ℓ w₀ - m) 0
    have hD_nn : 0 ≤ D := le_max_right _ _
    let z := gfSol H x y ℓ w₀
    let B : ℝ := ‖w₀‖ + Real.sqrt Tm * Real.sqrt D
    have hnot : ∀ t ∈ Ioo 0 Tm, ‖z t‖ ≤ B := fun t ht ↦ by
      have hloc := hsol.restrict_Icc ht.1.le ht.2
      have hcont_z : ContinuousOn z (Icc 0 t) := hloc.continuousOn
      have hcont_v : ContinuousOn (fun s ↦ -trainingLossGrad H x y ℓ (z s)) (Icc 0 t) :=
        hv.continuous.comp_continuousOn hcont_z
      have hv_int : IntervalIntegrable (fun s ↦ -trainingLossGrad H x y ℓ (z s)) volume 0 t :=
        hcont_v.intervalIntegrable_of_Icc ht.1.le
      have hftc_z : ∫ s in (0 : ℝ)..t, -trainingLossGrad H x y ℓ (z s) = z t - w₀ := by
        have hz0 : z 0 = w₀ := gfSol_zero H x y ℓ w₀
        rw [← hz0]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hcont_z
          (fun s hs ↦ hloc.hasDerivAt hs) hv_int
      have hnorm_diff : ‖z t - w₀‖ ≤ ∫ s in (0 : ℝ)..t, ‖-trainingLossGrad H x y ℓ (z s)‖ := by
        rw [← hftc_z]
        exact intervalIntegral.norm_integral_le_integral_norm ht.1.le
      have hcont_loss : ContinuousOn (fun s ↦ trainingLoss H x y ℓ (z s)) (Icc 0 t) :=
        (trainingLoss_differentiable hH hℓ x).continuous.comp_continuousOn hcont_z
      have hcont_sq : ContinuousOn (fun s ↦ -‖-trainingLossGrad H x y ℓ (z s)‖ ^ 2) (Icc 0 t) :=
        (hcont_v.norm.pow 2).neg
      have hftc_loss : ∫ s in (0 : ℝ)..t, -‖-trainingLossGrad H x y ℓ (z s)‖ ^ 2 =
          trainingLoss H x y ℓ (z t) - trainingLoss H x y ℓ w₀ := by
        have hz0 : z 0 = w₀ := gfSol_zero H x y ℓ w₀
        rw [← hz0]
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hcont_loss
          (fun s hs ↦ ?_) (hcont_sq.intervalIntegrable_of_Icc ht.1.le)
        have hg := (hasGradientAt_iff_hasFDerivAt.mp
          (trainingLoss_hasGradientAt hH hℓ x (z s))).comp_hasDerivAt s (hloc.hasDerivAt hs)
        refine hg.congr_deriv ?_
        simp only [InnerProductSpace.toDual_apply_apply, Pi.neg_apply]
        change ⟪trainingLossGrad H x y ℓ (z s), -trainingLossGrad H x y ℓ (z s)⟫_ℝ =
          -‖-trainingLossGrad H x y ℓ (z s)‖ ^ 2
        rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]
      have hsq_int : ∫ s in (0 : ℝ)..t, ‖-trainingLossGrad H x y ℓ (z s)‖ ^ 2 ≤ D := by
        have heq : ∫ s in (0 : ℝ)..t, ‖-trainingLossGrad H x y ℓ (z s)‖ ^ 2 =
            trainingLoss H x y ℓ w₀ - trainingLoss H x y ℓ (z t) := by
          rw [← neg_neg (trainingLoss H x y ℓ w₀ - trainingLoss H x y ℓ (z t)),
            show -(trainingLoss H x y ℓ w₀ - trainingLoss H x y ℓ (z t)) =
              trainingLoss H x y ℓ (z t) - trainingLoss H x y ℓ w₀ by ring,
            ← hftc_loss, ← intervalIntegral.integral_neg]
          simp only [neg_neg]
        rw [heq]
        exact (sub_le_sub_left (hm_le (z t)) _).trans (le_max_left _ _)
      let g : ℝ → ℝ := fun s ↦ ‖-trainingLossGrad H x y ℓ (z s)‖
      let A : ℝ := ∫ s in (0 : ℝ)..t, g s
      let c : ℝ := A / t
      have hcont_g : ContinuousOn g (Icc 0 t) := hcont_v.norm
      have hg1 : IntervalIntegrable g volume 0 t := hcont_g.intervalIntegrable_of_Icc ht.1.le
      have hg2 : IntervalIntegrable (fun s ↦ g s ^ 2) volume 0 t :=
        (hcont_g.pow 2).intervalIntegrable_of_Icc ht.1.le
      have hcs_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, (g s - c) ^ 2 :=
        intervalIntegral.integral_nonneg ht.1.le fun s _ ↦ sq_nonneg _
      have hcs_expand : ∫ s in (0 : ℝ)..t, (g s - c) ^ 2 =
          (∫ s in (0 : ℝ)..t, g s ^ 2) - A ^ 2 / t := by
        have hfn : (fun s ↦ (g s - c) ^ 2) = fun s ↦ g s ^ 2 - 2 * c * g s + c ^ 2 := by
          funext s; ring
        rw [hfn, intervalIntegral.integral_add (hg2.sub (hg1.const_mul (2 * c)))
          intervalIntegrable_const, intervalIntegral.integral_sub hg2 (hg1.const_mul (2 * c)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
          sub_zero]
        change (∫ s in (0 : ℝ)..t, g s ^ 2) - 2 * c * A + t * c ^ 2 =
          (∫ s in (0 : ℝ)..t, g s ^ 2) - A ^ 2 / t
        dsimp [c]
        field_simp [ht.1.ne']
        ring
      have hA_sq : A ^ 2 ≤ Tm * D := by
        have hAt : A ^ 2 / t ≤ ∫ s in (0 : ℝ)..t, g s ^ 2 := by linarith
        have hA2 : A ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, g s ^ 2 := by
          rw [div_le_iff₀ ht.1, mul_comm] at hAt
          exact hAt
        calc A ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, g s ^ 2 := hA2
          _ ≤ Tm * D := mul_le_mul ht.2.le hsq_int
              (intervalIntegral.integral_nonneg ht.1.le fun _ _ ↦ sq_nonneg _) hTm_pos.le
      have hA_le : A ≤ Real.sqrt Tm * Real.sqrt D := by
        rw [← Real.sqrt_mul hTm_pos.le D]
        exact Real.le_sqrt_of_sq_le hA_sq
      calc ‖z t‖ = ‖w₀ + (z t - w₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖w₀‖ + ‖z t - w₀‖ := norm_add_le _ _
        _ ≤ ‖w₀‖ + A := add_le_add le_rfl hnorm_diff
        _ ≤ B := add_le_add le_rfl hA_le
    have hmem : ∀ᶠ t in 𝓝[<] Tm, ‖z t‖ ≤ B :=
      mem_of_superset (Ioo_mem_nhdsLT hTm_pos) hnot
    obtain ⟨t, ht1, ht2⟩ := (hmem.and (hblow.eventually (eventually_gt_atTop B))).exists
    dsimp only [z, gfSol] at ht1
    change B < ‖maximalForwardSol (fun w ↦ -trainingLossGrad H x y ℓ w) w₀ t‖ at ht2
    linarith

/-- The training loss decreases monotonically along `gfSol`. -/
theorem trainingLoss_gfSol_antitoneOn
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w₀ : EuclideanSpace ℝ (Fin k)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : (t : WithTop ℝ) < gfMaxTime H x y ℓ w₀) :
    trainingLoss H x y ℓ (gfSol H x y ℓ w₀ t) ≤
      trainingLoss H x y ℓ (gfSol H x y ℓ w₀ s) := by
  have hloc := gfSol_isLocalForwardODESol hH hℓ x w₀ (hs.trans hst) ht
  let z := gfSol H x y ℓ w₀
  have hcont : ContinuousOn (fun u ↦ trainingLoss H x y ℓ (z u)) (Icc s t) :=
    (trainingLoss_differentiable hH hℓ x).continuous.comp_continuousOn
      (hloc.continuousOn.mono (Icc_subset_Icc_left hs))
  have hderiv : ∀ u ∈ Ico s t, HasDerivWithinAt (fun u ↦ trainingLoss H x y ℓ (z u))
      (-‖trainingLossGrad H x y ℓ (z u)‖ ^ 2) (Ici u) u := fun u hu ↦ by
    have hd := (hasGradientAt_iff_hasFDerivAt.mp
      (trainingLoss_hasGradientAt hH hℓ x (z u))).comp_hasDerivWithinAt u
      (hloc.hasDerivWithinAt_Ici ⟨hs.trans hu.1, hu.2⟩)
    refine hd.congr_deriv ?_
    simp only [InnerProductSpace.toDual_apply_apply]
    change ⟪trainingLossGrad H x y ℓ (z u), -trainingLossGrad H x y ℓ (z u)⟫_ℝ =
      -‖trainingLossGrad H x y ℓ (z u)‖ ^ 2
    rw [inner_neg_right, real_inner_self_eq_norm_sq]
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hcont hderiv
    (fun u _ ↦ by
      rw [neg_zero, zero_mul]
      exact neg_nonpos.mpr (sq_nonneg _)) ⟨hst, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
  exact hle

/-- The NCF increases monotonically along `ncfSol`. -/
theorem neuralCorrelation_ncfSol_monotoneOn
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin k)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : (t : WithTop ℝ) < ncfMaxTime H x y ℓ u₀) :
    neuralCorrelation H x y ℓ (ncfSol H x y ℓ u₀ s) ≤
      neuralCorrelation H x y ℓ (ncfSol H x y ℓ u₀ t) := by
  have hloc := ncfSol_isLocalForwardODESol hH x y ℓ u₀ (hs.trans hst) ht
  let z := ncfSol H x y ℓ u₀
  have hcont : ContinuousOn (fun u ↦ -neuralCorrelation H x y ℓ (z u)) (Icc s t) :=
    ((neuralCorrelation_differentiable hH x y ℓ).continuous.comp_continuousOn
      (hloc.continuousOn.mono (Icc_subset_Icc_left hs))).neg
  have hderiv : ∀ u ∈ Ico s t, HasDerivWithinAt (fun u ↦ -neuralCorrelation H x y ℓ (z u))
      (-‖∇ (neuralCorrelation H x y ℓ) (z u)‖ ^ 2) (Ici u) u := fun u hu ↦ by
    have hd := ((hasGradientAt_iff_hasFDerivAt.mp
      (neuralCorrelation_hasGradientAt hH x y ℓ (z u))).comp_hasDerivWithinAt u
      (hloc.hasDerivWithinAt_Ici ⟨hs.trans hu.1, hu.2⟩)).neg
    refine hd.congr_deriv ?_
    simp only [InnerProductSpace.toDual_apply_apply]
    change -⟪∑ i : Fin n, (-deriv (fun p ↦ ℓ p (y i)) 0) • ∇ (H (x i)) (z u),
      ∇ (neuralCorrelation H x y ℓ) (z u)⟫_ℝ = -‖∇ (neuralCorrelation H x y ℓ) (z u)‖ ^ 2
    rw [← neuralCorrelation_gradient_eq hH x y ℓ (z u), real_inner_self_eq_norm_sq]
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hcont hderiv
    (fun u _ ↦ by
      rw [neg_zero, zero_mul]
      exact neg_nonpos.mpr (sq_nonneg _)) ⟨hst, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
  linarith

/-- Uniform convergence of `gfSol H x y ℓ (w₀ i)` to `gfSol H x y ℓ wlim` on `[0, T]` when
`w₀ i → wlim` and `(T : WithTop ℝ) < gfMaxTime H x y ℓ wlim`. -/
theorem gfSol_tendstoUniformlyOn_of_tendsto {ι : Type*} {p : Filter ι}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {w₀ : ι → EuclideanSpace ℝ (Fin k)} {wlim : EuclideanSpace ℝ (Fin k)}
    (hw : Tendsto w₀ p (𝓝 wlim)) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : (T : WithTop ℝ) < gfMaxTime H x y ℓ wlim) :
    (∀ᶠ i in p, (T : WithTop ℝ) < gfMaxTime H x y ℓ (w₀ i)) ∧
      TendstoUniformlyOn (fun i ↦ gfSol H x y ℓ (w₀ i)) (gfSol H x y ℓ wlim) p (Icc 0 T) := by
  have hv := (trainingLossGrad_locallyLipschitz hH hℓ x).neg
  have hx := gfSol_isLocalForwardODESol hH hℓ x wlim hT0 hT
  obtain ⟨δ₀, hδ₀, _, hex₀⟩ := ODE.exists_isLocalForwardODESol_dist_le_exp isOpen_univ
    hv.locallyLipschitzOn hx zero_lt_one
  have hev_sol : ∀ᶠ i in p, ODE.IsLocalForwardODESol (fun w ↦ -trainingLossGrad H x y ℓ w)
      univ (w₀ i) T (gfSol H x y ℓ (w₀ i)) := by
    filter_upwards [Metric.tendsto_nhds.mp hw δ₀ hδ₀] with i hi
    obtain ⟨yi, hyi, _⟩ := hex₀ (w₀ i) hi
    exact hyi.congr (maximalForwardSol_eqOn_of_isLocalForwardODESol hv hyi).2.symm
  have hev_lt : ∀ᶠ i in p, (T : WithTop ℝ) < gfMaxTime H x y ℓ (w₀ i) := by
    filter_upwards [Metric.tendsto_nhds.mp hw δ₀ hδ₀] with i hi
    obtain ⟨yi, hyi, _⟩ := hex₀ (w₀ i) hi
    exact (maximalForwardSol_eqOn_of_isLocalForwardODESol hv hyi).1
  exact ⟨hev_lt, ODE.tendsto_uniformlyOn_Icc_of_locallyLipschitzOn isOpen_univ
    hv.locallyLipschitzOn hx hev_sol hw⟩

end FlowOperators

/-! ### 4. Stable Set & Early Directional Convergence (`lemma_early_dc`) -/

section EarlyDC

variable {d k n : ℕ}

/-- Approach filter toward the maximal forward horizon `Tmax : WithTop ℝ`: `atTop` when
`Tmax = ⊤`, and `𝓝[<] T` when `Tmax = (T : WithTop ℝ)`. -/
noncomputable def ncfApproachFilter (Tmax : WithTop ℝ) : Filter ℝ :=
  WithTop.recTopCoe atTop (fun T ↦ 𝓝[<] T) Tmax

@[simp]
theorem ncfApproachFilter_top : ncfApproachFilter (⊤ : WithTop ℝ) = atTop := rfl

@[simp]
theorem ncfApproachFilter_coe (T : ℝ) : ncfApproachFilter (T : WithTop ℝ) = 𝓝[<] T := rfl

theorem ncfApproachFilter_neBot {Tmax : WithTop ℝ} (hT : 0 < Tmax) :
    (ncfApproachFilter Tmax).NeBot := by
  cases Tmax with
  | top => rw [ncfApproachFilter_top]; infer_instance
  | coe T => rw [ncfApproachFilter_coe]; infer_instance

theorem eventually_Ioo_ncfApproachFilter {Tmax : WithTop ℝ} (hT : 0 < Tmax) :
    ∀ᶠ t : ℝ in ncfApproachFilter Tmax, (0 : ℝ) < t ∧ (t : WithTop ℝ) < Tmax := by
  cases Tmax with
  | top =>
    rw [ncfApproachFilter_top]
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact ⟨ht, WithTop.coe_lt_top t⟩
  | coe T =>
    rw [ncfApproachFilter_coe]
    have hTp : 0 < T := WithTop.coe_pos.mp hT
    filter_upwards [Ioo_mem_nhdsLT hTp] with t ht
    exact ⟨ht.1, WithTop.coe_lt_coe.mpr ht.2⟩

/-- Stable set $\mathcal{S}(u_*)$ of unit-norm initializations whose normalized NCF trajectory
$\bm{\phi}(t, u_0) / \|\bm{\phi}(t, u_0)\|_2$ converges to $u_*$ along the maximal forward
existence interval. -/
def stableSet
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (ustar : EuclideanSpace ℝ (Fin k)) : Set (EuclideanSpace ℝ (Fin k)) :=
  {u₀ : EuclideanSpace ℝ (Fin k) |
    ‖u₀‖ = 1 ∧
      Tendsto (fun t ↦ ‖ncfSol H x y ℓ u₀ t‖⁻¹ • ncfSol H x y ℓ u₀ t)
        (ncfApproachFilter (ncfMaxTime H x y ℓ u₀)) (𝓝 ustar)}

theorem stableSet_def
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (ustar : EuclideanSpace ℝ (Fin k)) :
    stableSet H x y ℓ ustar = {u₀ : EuclideanSpace ℝ (Fin k) |
      ‖u₀‖ = 1 ∧
        Tendsto (fun t ↦ ‖ncfSol H x y ℓ u₀ t‖⁻¹ • ncfSol H x y ℓ u₀ t)
          (ncfApproachFilter (ncfMaxTime H x y ℓ u₀)) (𝓝 ustar)} := rfl

@[simp, grind =]
theorem mem_stableSet_iff
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {ℓ : ℝ → ℝ → ℝ}
    {ustar u₀ : EuclideanSpace ℝ (Fin k)} :
    u₀ ∈ stableSet H x y ℓ ustar ↔
      ‖u₀‖ = 1 ∧
        Tendsto (fun t ↦ ‖ncfSol H x y ℓ u₀ t‖⁻¹ • ncfSol H x y ℓ u₀ t)
          (ncfApproachFilter (ncfMaxTime H x y ℓ u₀)) (𝓝 ustar) := Iff.rfl

/-- Any limit `wstar` of a nonempty stable set has unit norm `‖wstar‖ = 1`. -/
theorem norm_eq_one_of_mem_stableSet
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) {w₀ wstar : EuclideanSpace ℝ (Fin k)} (hw₀ : w₀ ∈ stableSet H x y ℓ wstar) :
    ‖wstar‖ = 1 := by
  have hu0 : w₀ ≠ 0 := by
    rintro rfl
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using hw₀.1.symm)
  have hne : (ncfApproachFilter (ncfMaxTime H x y ℓ w₀)).NeBot :=
    ncfApproachFilter_neBot (ncfMaxTime_pos H x y ℓ w₀)
  have hnorm_lim : Tendsto (fun t ↦ ‖‖ncfSol H x y ℓ w₀ t‖⁻¹ • ncfSol H x y ℓ w₀ t‖)
      (ncfApproachFilter (ncfMaxTime H x y ℓ w₀)) (𝓝 ‖wstar‖) :=
    continuous_norm.continuousAt.tendsto.comp hw₀.2
  have hev : ∀ᶠ t in ncfApproachFilter (ncfMaxTime H x y ℓ w₀),
      ‖‖ncfSol H x y ℓ w₀ t‖⁻¹ • ncfSol H x y ℓ w₀ t‖ = 1 := by
    filter_upwards [eventually_Ioo_ncfApproachFilter (ncfMaxTime_pos H x y ℓ w₀)] with t ht
    have hne_t : ncfSol H x y ℓ w₀ t ≠ 0 := ncfSol_ne_zero hH x y ℓ hu0 ht.1.le ht.2
    have hpos : 0 < ‖ncfSol H x y ℓ w₀ t‖ := norm_pos_iff.mpr hne_t
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  exact tendsto_nhds_unique hnorm_lim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- **Lemma `lemma_early_dc` (Early directional convergence)**: for any `w₀ ∈ stableSet H x y ℓ w_*`
and any `ε > 0`, there exist `T > 0`, `C > 0`, and `δbar > 0` such that for all `δ ∈ (0, δbar)`,
the training-loss gradient flow $\bm{\psi}(t, \delta w_0)$ exists on `[0, T / δ ^ (L - 2)]`,
remains `O(δ)` (`‖ψ(t, δ w₀)‖ ≤ C * δ`), is nonzero at `T / δ ^ (L - 2)`, and attains alignment
`1 - ε ≤ ⟪ψ(T / δ ^ (L - 2), δ w₀), w_*⟫ / ‖ψ(T / δ ^ (L - 2), δ w₀)‖`. -/
theorem early_directional_convergence_from_stableSet
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {w₀ wstar : EuclideanSpace ℝ (Fin k)} (hw₀ : w₀ ∈ stableSet H x y ℓ wstar) :
    ∀ ε > (0 : ℝ), ∃ T > (0 : ℝ), ∃ C > (0 : ℝ), ∃ δbar > (0 : ℝ), ∀ δ : ℝ,
      0 < δ → δ < δbar →
        ((T / δ ^ (L - 2) : ℝ) : WithTop ℝ) < gfMaxTime H x y ℓ (δ • w₀) ∧
        (∀ t ∈ Icc 0 (T / δ ^ (L - 2)), ‖gfSol H x y ℓ (δ • w₀) t‖ ≤ C * δ) ∧
        gfSol H x y ℓ (δ • w₀) (T / δ ^ (L - 2)) ≠ 0 ∧
        1 - ε ≤ ⟪gfSol H x y ℓ (δ • w₀) (T / δ ^ (L - 2)), wstar⟫_ℝ /
          ‖gfSol H x y ℓ (δ • w₀) (T / δ ^ (L - 2))‖ := by
  intro ε hε
  have hL_pos : 0 < L := by linarith [hH.deg_ge_two]
  have hw₀_ne : w₀ ≠ 0 := by
    rintro rfl
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using hw₀.1.symm)
  have hwstar_norm : ‖wstar‖ = 1 := norm_eq_one_of_mem_stableSet hH x y ℓ hw₀
  let φ := ncfSol H x y ℓ w₀
  let Tφ := ncfMaxTime H x y ℓ w₀
  have hne_fil : (ncfApproachFilter Tφ).NeBot := ncfApproachFilter_neBot (ncfMaxTime_pos H x y ℓ w₀)
  let ε₁ : ℝ := min ε (1 / 2) / 4
  have hε₁_pos : 0 < ε₁ := by positivity
  have hev_T : ∀ᶠ t : ℝ in ncfApproachFilter Tφ,
      ((0 : ℝ) < t ∧ (t : WithTop ℝ) < Tφ) ∧ dist (‖φ t‖⁻¹ • φ t) wstar < ε₁ :=
    (eventually_Ioo_ncfApproachFilter (ncfMaxTime_pos H x y ℓ w₀)).and
      (Metric.tendsto_nhds.mp hw₀.2 ε₁ hε₁_pos)
  obtain ⟨T, ⟨hT_pos, hT_lt⟩, hT_dist⟩ := hev_T.exists
  let pT : ℝ := ‖φ T‖
  have hφT_ne : φ T ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀_ne hT_pos.le hT_lt
  have hpT_pos : 0 < pT := norm_pos_iff.mpr hφT_ne
  let r_exit : ℝ := min 1 (min (pT / 2) (pT * ε₁ / 2))
  have hr_pos : 0 < r_exit := by positivity
  have hr_le_one : r_exit ≤ 1 := min_le_left _ _
  have hφ_loc := ncfSol_isLocalForwardODESol hH x y ℓ w₀ hT_pos.le hT_lt
  obtain ⟨Mφ, hMφ⟩ := (isCompact_Icc.image_of_continuousOn hφ_loc.continuousOn.norm).bddAbove
  let R : ℝ := max Mφ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hφ_mem : ∀ τ ∈ Icc 0 T, ‖φ τ‖ + 1 ≤ R := fun τ hτ ↦ by
    have := hMφ ⟨τ, hτ, rfl⟩
    dsimp [R]; linarith [le_max_left Mφ 0]
  let K_set : Set (EuclideanSpace ℝ (Fin k)) := closedBall 0 R
  have hK_cpt : IsCompact K_set := isCompact_closedBall 0 R
  have hlipN := (neuralCorrelation_locallyLipschitz_grad hH x y ℓ).locallyLipschitzOn (s := K_set)
  obtain ⟨KN, hKN⟩ := hlipN.exists_lipschitzOnWith_of_compact hK_cpt
  have hM_H_ex : ∀ i : Fin n, ∃ c ≥ (0 : ℝ), ∀ u ∈ K_set, |H (x i) u| ≤ c := fun i ↦ by
    obtain ⟨c, hc⟩ := (hK_cpt.image_of_continuousOn
      ((hH.contDiff_one (x i)).continuous.abs.continuousOn)).bddAbove
    exact ⟨max c 0, le_max_right _ _, fun u hu ↦ (hc ⟨u, hu, rfl⟩).trans (le_max_left _ _)⟩
  have hM_G_ex : ∀ i : Fin n, ∃ c ≥ (0 : ℝ), ∀ u ∈ K_set, ‖∇ (H (x i)) u‖ ≤ c := fun i ↦ by
    obtain ⟨c, hc⟩ := (hK_cpt.image_of_continuousOn
      ((hH.locallyLipschitz_grad (x i)).continuous.norm.continuousOn)).bddAbove
    exact ⟨max c 0, le_max_right _ _, fun u hu ↦ (hc ⟨u, hu, rfl⟩).trans (le_max_left _ _)⟩
  choose cH hcH_nn hcH using hM_H_ex
  choose cG hcG_nn hcG using hM_G_ex
  let M_H : ℝ := ∑ i : Fin n, cH i
  let M_G : ℝ := ∑ i : Fin n, cG i
  have hM_H_nn : 0 ≤ M_H := Finset.sum_nonneg fun i _ ↦ hcH_nn i
  have hM_G_nn : 0 ≤ M_G := Finset.sum_nonneg fun i _ ↦ hcG_nn i
  obtain ⟨K_ℓ, hK_ℓ, hK_ℓ_lip⟩ := hℓ.smooth_lip
  let C_err : ℝ := (n : ℝ) * K_ℓ * M_H * M_G
  have hC_err_nn : 0 ≤ C_err := by positivity
  let K1 : ℝ := (KN : ℝ) + 1
  have hK1_pos : 0 < K1 := by positivity
  let thresh : ℝ := r_exit / 2 * K1 / ((C_err + 1) * Real.exp (K1 * T))
  have hthresh_pos : 0 < thresh := by positivity
  let δbar : ℝ := min 1 (thresh ^ L⁻¹)
  have hδbar_pos : 0 < δbar := lt_min one_pos (Real.rpow_pos_of_pos hthresh_pos _)
  refine ⟨T, hT_pos, R, hR_pos, δbar, hδbar_pos, fun δ hδ hδbar ↦ ?_⟩
  have hδ_lt1 : δ < 1 := hδbar.trans_le (min_le_left _ _)
  have hδL_lt : δ ^ L < thresh := by
    have h1 : δ < thresh ^ L⁻¹ := hδbar.trans_le (min_le_right _ _)
    have h2 : δ ^ L < (thresh ^ L⁻¹) ^ L := Real.rpow_lt_rpow hδ.le h1 hL_pos
    rwa [← Real.rpow_mul hthresh_pos.le, inv_mul_cancel₀ hL_pos.ne', Real.rpow_one] at h2
  have herr_small : (C_err * δ ^ L / K1) * Real.exp (K1 * T) < r_exit / 2 := by
    have hC_lt : C_err < C_err + 1 := lt_add_one _
    calc (C_err * δ ^ L / K1) * Real.exp (K1 * T)
        ≤ (C_err * thresh / K1) * Real.exp (K1 * T) := by gcongr
      _ = (C_err / (C_err + 1)) * (r_exit / 2) := by
          dsimp [thresh]; field_simp [hK1_pos.ne']
      _ < 1 * (r_exit / 2) := by
          refine mul_lt_mul_of_pos_right ?_ (half_pos hr_pos)
          rw [div_lt_one (by positivity)]; exact hC_lt
      _ = r_exit / 2 := one_mul _
  have hδL2_pos : 0 < δ ^ (L - 2) := Real.rpow_pos_of_pos hδ _
  let ψ := gfSol H x y ℓ (δ • w₀)
  let Tψ := gfMaxTime H x y ℓ (δ • w₀)
  let s : ℝ → EuclideanSpace ℝ (Fin k) := fun τ ↦ δ⁻¹ • ψ (τ / δ ^ (L - 2))
  have hs0 : s 0 = w₀ := by
    dsimp [s, ψ]; rw [zero_div, gfSol_zero, inv_smul_smul₀ hδ.ne']
  have hv_gf := (trainingLossGrad_locallyLipschitz hH hℓ x).neg
  have hres_err : ∀ u ∈ K_set,
      ‖δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • u)) -
        ∇ (neuralCorrelation H x y ℓ) u‖ ≤ C_err * δ ^ L := fun u hu ↦ by
    have hsum_eq : δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • u)) -
        ∇ (neuralCorrelation H x y ℓ) u =
        ∑ i : Fin n, (-(deriv (fun p ↦ ℓ p (y i)) (δ ^ L * H (x i) u) -
          deriv (fun p ↦ ℓ p (y i)) 0)) • ∇ (H (x i)) u := by
      rw [trainingLossGrad_apply, neuralCorrelation_gradient_eq hH x y ℓ u,
        ← Finset.sum_neg_distrib, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← neg_smul, hH.posHomog (x i) hδ u, euler_gradient_smul (hH.posHomog (x i)) hδ u,
        smul_smul, smul_smul, ← sub_smul]
      congr 1
      have hpow1 : δ ^ (-(L - 1)) * δ ^ (L - 1) = 1 := by
        rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
      calc δ ^ (-(L - 1)) * (-deriv (fun p ↦ ℓ p (y i)) (δ ^ L * H (x i) u)) * δ ^ (L - 1) -
            (-deriv (fun p ↦ ℓ p (y i)) 0)
          = -(deriv (fun p ↦ ℓ p (y i)) (δ ^ L * H (x i) u)) *
              (δ ^ (-(L - 1)) * δ ^ (L - 1)) + deriv (fun p ↦ ℓ p (y i)) 0 := by ring
        _ = -(deriv (fun p ↦ ℓ p (y i)) (δ ^ L * H (x i) u) -
              deriv (fun p ↦ ℓ p (y i)) 0) := by rw [hpow1]; ring
    rw [hsum_eq]
    have hterm_le : ∀ i : Fin n,
        ‖(-(deriv (fun p ↦ ℓ p (y i)) (δ ^ L * H (x i) u) -
          deriv (fun p ↦ ℓ p (y i)) 0)) • ∇ (H (x i)) u‖ ≤ K_ℓ * M_H * M_G * δ ^ L := fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      have hlip := hK_ℓ_lip i (δ ^ L * H (x i) u) 0
      rw [sub_zero, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ L)] at hlip
      have hHi : |H (x i) u| ≤ M_H :=
        (hcH i u hu).trans (Finset.single_le_sum (fun j _ ↦ hcH_nn j) (Finset.mem_univ i))
      have hGi : ‖∇ (H (x i)) u‖ ≤ M_G :=
        (hcG i u hu).trans (Finset.single_le_sum (fun j _ ↦ hcG_nn j) (Finset.mem_univ i))
      calc |deriv (fun p ↦ ℓ p (y i)) (δ ^ L * H (x i) u) - deriv (fun p ↦ ℓ p (y i)) 0| *
            ‖∇ (H (x i)) u‖
          ≤ (K_ℓ * (δ ^ L * |H (x i) u|)) * M_G :=
            mul_le_mul hlip hGi (norm_nonneg _) (by positivity)
        _ ≤ (K_ℓ * (δ ^ L * M_H)) * M_G := by gcongr
        _ = K_ℓ * M_H * M_G * δ ^ L := by ring
    calc ‖∑ i : Fin n, (-(deriv (fun p ↦ ℓ p (y i)) (δ ^ L * H (x i) u) -
            deriv (fun p ↦ ℓ p (y i)) 0)) • ∇ (H (x i)) u‖
        ≤ ∑ i : Fin n, ‖(-(deriv (fun p ↦ ℓ p (y i)) (δ ^ L * H (x i) u) -
            deriv (fun p ↦ ℓ p (y i)) 0)) • ∇ (H (x i)) u‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, (K_ℓ * M_H * M_G * δ ^ L) := Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = C_err * δ ^ L := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          dsimp [C_err]; ring
  -- Sublemma: for any τ₁ ∈ [0, T] with τ₁ / δ^(L-2) < Tψ, `‖s τ - φ τ‖ ≤ ... < r_exit / 2`
  have hsub_tau : ∀ τ₁ : ℝ, 0 ≤ τ₁ → τ₁ ≤ T →
      ((τ₁ / δ ^ (L - 2) : ℝ) : WithTop ℝ) < Tψ →
      ∀ τ ∈ Icc 0 τ₁,
        ‖s τ - φ τ‖ ≤ (C_err * δ ^ L / K1) * Real.exp (K1 * τ) ∧
          ‖s τ - φ τ‖ < r_exit / 2 := by
    intro τ₁ hτ₁_nn hτ₁_le hτ₁_lt
    have hψ_loc := gfSol_isLocalForwardODESol hH hℓ x (δ • w₀)
      (div_nonneg hτ₁_nn hδL2_pos.le) hτ₁_lt
    have hs_cont : ContinuousOn s (Icc 0 τ₁) := by
      have hdiv_maps : MapsTo (fun τ : ℝ ↦ τ / δ ^ (L - 2)) (Icc 0 τ₁)
          (Icc 0 (τ₁ / δ ^ (L - 2))) := fun τ hτ ↦
        ⟨div_nonneg hτ.1 hδL2_pos.le, div_le_div_of_nonneg_right hτ.2 hδL2_pos.le⟩
      exact (hψ_loc.continuousOn.comp
        ((continuous_id.div_const _).continuousOn) hdiv_maps).const_smul δ⁻¹
    have hs_deriv : ∀ τ ∈ Ico 0 τ₁,
        HasDerivWithinAt s (δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ)))
          (Ici τ) τ := fun τ hτ ↦ by
      have hmaps : MapsTo (fun u : ℝ ↦ u / δ ^ (L - 2)) (Ici τ) (Ici (τ / δ ^ (L - 2))) :=
        fun u hu ↦ div_le_div_of_nonneg_right hu hδL2_pos.le
      have ht_lt : ((τ / δ ^ (L - 2) : ℝ) : WithTop ℝ) < Tψ :=
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr (div_le_div_of_nonneg_right hτ.2.le hδL2_pos.le))
          hτ₁_lt
      have hψd := maximalForwardSol_hasDerivWithinAt hv_gf (δ • w₀)
        (div_nonneg hτ.1 hδL2_pos.le) ht_lt
      have hlin : HasDerivWithinAt (fun u : ℝ ↦ u / δ ^ (L - 2)) (δ ^ (-(L - 2))) (Ici τ) τ := by
        have hid : HasDerivAt (fun u : ℝ ↦ u / δ ^ (L - 2)) (1 / δ ^ (L - 2)) τ :=
          (hasDerivAt_id' τ).div_const (δ ^ (L - 2))
        refine hid.hasDerivWithinAt.congr_deriv ?_
        rw [one_div, ← Real.rpow_neg hδ.le]
      have hcomp := (hψd.scomp τ hlin hmaps).const_smul δ⁻¹
      refine hcomp.congr_deriv ?_
      change δ⁻¹ • δ ^ (-(L - 2)) • (-trainingLossGrad H x y ℓ (ψ (τ / δ ^ (L - 2)))) =
        δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ))
      have hds : δ • s τ = ψ (τ / δ ^ (L - 2)) := by
        dsimp [s]; rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
      rw [hds, smul_smul]
      congr 1
      calc δ⁻¹ * δ ^ (-(L - 2)) = δ ^ (-1 : ℝ) * δ ^ (-(L - 2)) := by rw [Real.rpow_neg_one]
        _ = δ ^ (-(L - 1)) := by rw [← Real.rpow_add hδ]; congr 1; ring
    have he_cont : ContinuousOn (fun τ ↦ s τ - φ τ) (Icc 0 τ₁) :=
      hs_cont.sub (hφ_loc.continuousOn.mono (Icc_subset_Icc_right hτ₁_le))
    have he_deriv : ∀ τ ∈ Ico 0 τ₁,
        HasDerivWithinAt (fun τ ↦ s τ - φ τ)
          (δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ)) -
            ∇ (neuralCorrelation H x y ℓ) (φ τ)) (Ici τ) τ := fun τ hτ ↦
      (hs_deriv τ hτ).sub (maximalForwardSol_hasDerivWithinAt
        (neuralCorrelation_locallyLipschitz_grad hH x y ℓ) w₀ hτ.1
        (lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hτ.2.le.trans hτ₁_le)) hT_lt))
    -- Exit set for ‖s τ - φ τ‖ ≥ r_exit
    let S : Set ℝ := {τ ∈ Icc 0 τ₁ | r_exit ≤ ‖s τ - φ τ‖}
    have hS_empty : S = ∅ := by
      by_contra hne
      obtain ⟨τ', hτ'⟩ := nonempty_iff_ne_empty.mpr hne
      have hS_closed : IsClosed S :=
        he_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      let τstar := sInf S
      have hmem : τstar ∈ S := hS_closed.csInf_mem ⟨τ', hτ'⟩ ⟨0, fun _ h ↦ h.1.1⟩
      have hτstar_pos : 0 < τstar := by
        refine lt_of_le_of_ne hmem.1.1 fun h0 ↦ ?_
        have := hmem.2
        dsimp only [φ] at this
        rw [← h0, hs0, ncfSol_zero, sub_self, norm_zero] at this
        linarith
      let V : ℝ → ℝ := fun τ ↦ ‖s τ - φ τ‖ + C_err * δ ^ L / K1
      have hV_cont : ContinuousOn V (Icc 0 τstar) :=
        (he_cont.mono (Icc_subset_Icc_right hmem.1.2)).norm.add continuousOn_const
      let V' : ℝ → ℝ := fun τ ↦ NormedSpace.normTangentPos (s τ - φ τ)
        (δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ)) -
          ∇ (neuralCorrelation H x y ℓ) (φ τ))
      have hV_d : ∀ τ ∈ Ico 0 τstar, HasDerivWithinAt V (V' τ) (Ici τ) τ := fun τ hτ ↦
        (ODE.hasDerivWithinAt_norm (he_deriv τ ⟨hτ.1, hτ.2.trans_le hmem.1.2⟩)).add_const _
      have hV_le : ∀ τ ∈ Ico 0 τstar, V' τ ≤ -(-K1) * V τ := fun τ hτ ↦ by
        have hlt_r : ‖s τ - φ τ‖ < r_exit := by
          by_contra hge
          exact (not_le_of_gt hτ.2) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
            ⟨⟨hτ.1, hτ.2.le.trans hmem.1.2⟩, not_lt.mp hge⟩)
        have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.le.trans (hmem.1.2.trans hτ₁_le)⟩
        have hφ_in : φ τ ∈ K_set := by
          rw [mem_closedBall_zero_iff]; linarith [hφ_mem τ hτT]
        have hs_in : s τ ∈ K_set := by
          rw [mem_closedBall_zero_iff]
          calc ‖s τ‖ = ‖(s τ - φ τ) + φ τ‖ := by rw [sub_add_cancel]
            _ ≤ ‖s τ - φ τ‖ + ‖φ τ‖ := norm_add_le _ _
            _ ≤ r_exit + ‖φ τ‖ := add_le_add hlt_r.le le_rfl
            _ ≤ 1 + ‖φ τ‖ := add_le_add hr_le_one le_rfl
            _ ≤ R := by linarith [hφ_mem τ hτT]
        have hlip_N : ‖∇ (neuralCorrelation H x y ℓ) (s τ) -
            ∇ (neuralCorrelation H x y ℓ) (φ τ)‖ ≤ (KN : ℝ) * ‖s τ - φ τ‖ := by
          simpa only [dist_eq_norm] using hKN.dist_le_mul (s τ) hs_in (φ τ) hφ_in
        have herr : ‖δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ)) -
            ∇ (neuralCorrelation H x y ℓ) (φ τ)‖ ≤ C_err * δ ^ L + (KN : ℝ) * ‖s τ - φ τ‖ := by
          calc ‖δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ)) -
                ∇ (neuralCorrelation H x y ℓ) (φ τ)‖
              ≤ ‖δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ)) -
                  ∇ (neuralCorrelation H x y ℓ) (s τ)‖ +
                ‖∇ (neuralCorrelation H x y ℓ) (s τ) -
                  ∇ (neuralCorrelation H x y ℓ) (φ τ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ C_err * δ ^ L + (KN : ℝ) * ‖s τ - φ τ‖ := add_le_add (hres_err (s τ) hs_in) hlip_N
        have hnt : V' τ ≤ ‖δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ)) -
            ∇ (neuralCorrelation H x y ℓ) (φ τ)‖ :=
          NormedSpace.normTangentPos_le_norm _ _
        have h_eq : -(-K1) * V τ = K1 * ‖s τ - φ τ‖ + C_err * δ ^ L := by
          dsimp [V]; rw [neg_neg, mul_add]; field_simp [hK1_pos.ne']
        rw [h_eq]
        have hkn_le : (KN : ℝ) ≤ K1 := by dsimp [K1]; linarith
        calc V' τ ≤ C_err * δ ^ L + (KN : ℝ) * ‖s τ - φ τ‖ := hnt.trans herr
          _ ≤ C_err * δ ^ L + K1 * ‖s τ - φ τ‖ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hkn_le (norm_nonneg _))
          _ = K1 * ‖s τ - φ τ‖ + C_err * δ ^ L := add_comm _ _
      have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_d hV_le
        ⟨hτstar_pos.le, le_rfl⟩
      have hV0 : V 0 = C_err * δ ^ L / K1 := by
        dsimp [V, φ]; rw [hs0, ncfSol_zero, sub_self, norm_zero, zero_add]
      rw [hV0, sub_zero, neg_mul, neg_neg] at hgron
      have hτstar_T : τstar ≤ T := hmem.1.2.trans hτ₁_le
      have hexp_le : Real.exp (K1 * τstar) ≤ Real.exp (K1 * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτstar_T hK1_pos.le)
      have hbd : ‖s τstar - φ τstar‖ < r_exit / 2 := by
        calc ‖s τstar - φ τstar‖ ≤ V τstar := le_add_of_nonneg_right (by positivity)
          _ ≤ (C_err * δ ^ L / K1) * Real.exp (K1 * τstar) := hgron
          _ ≤ (C_err * δ ^ L / K1) * Real.exp (K1 * T) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ < r_exit / 2 := herr_small
      linarith [hmem.2]
    have hlt_all : ∀ τ ∈ Icc 0 τ₁, ‖s τ - φ τ‖ < r_exit := fun τ hτ ↦ by
      by_contra hge
      have hmem : τ ∈ S := ⟨hτ, not_lt.mp hge⟩
      rw [hS_empty] at hmem
      exact hmem
    let V : ℝ → ℝ := fun τ ↦ ‖s τ - φ τ‖ + C_err * δ ^ L / K1
    have hV_cont : ContinuousOn V (Icc 0 τ₁) := he_cont.norm.add continuousOn_const
    let V' : ℝ → ℝ := fun τ ↦ NormedSpace.normTangentPos (s τ - φ τ)
      (δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ)) -
        ∇ (neuralCorrelation H x y ℓ) (φ τ))
    have hV_d : ∀ τ ∈ Ico 0 τ₁, HasDerivWithinAt V (V' τ) (Ici τ) τ := fun τ hτ ↦
      (ODE.hasDerivWithinAt_norm (he_deriv τ hτ)).add_const _
    have hV_le : ∀ τ ∈ Ico 0 τ₁, V' τ ≤ -(-K1) * V τ := fun τ hτ ↦ by
      have hlt_r := hlt_all τ (Ico_subset_Icc_self hτ)
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.le.trans hτ₁_le⟩
      have hφ_in : φ τ ∈ K_set := by rw [mem_closedBall_zero_iff]; linarith [hφ_mem τ hτT]
      have hs_in : s τ ∈ K_set := by
        rw [mem_closedBall_zero_iff]
        calc ‖s τ‖ = ‖(s τ - φ τ) + φ τ‖ := by rw [sub_add_cancel]
          _ ≤ ‖s τ - φ τ‖ + ‖φ τ‖ := norm_add_le _ _
          _ ≤ r_exit + ‖φ τ‖ := add_le_add hlt_r.le le_rfl
          _ ≤ 1 + ‖φ τ‖ := add_le_add hr_le_one le_rfl
          _ ≤ R := by linarith [hφ_mem τ hτT]
      have hlip_N : ‖∇ (neuralCorrelation H x y ℓ) (s τ) -
          ∇ (neuralCorrelation H x y ℓ) (φ τ)‖ ≤ (KN : ℝ) * ‖s τ - φ τ‖ := by
        simpa only [dist_eq_norm] using hKN.dist_le_mul (s τ) hs_in (φ τ) hφ_in
      have herr : ‖δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ)) -
          ∇ (neuralCorrelation H x y ℓ) (φ τ)‖ ≤ C_err * δ ^ L + (KN : ℝ) * ‖s τ - φ τ‖ :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add (hres_err (s τ) hs_in) hlip_N)
      have hnt := NormedSpace.normTangentPos_le_norm (s τ - φ τ)
        (δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ)) -
          ∇ (neuralCorrelation H x y ℓ) (φ τ))
      have h_eq : -(-K1) * V τ = K1 * ‖s τ - φ τ‖ + C_err * δ ^ L := by
        dsimp [V]; rw [neg_neg, mul_add]; field_simp [hK1_pos.ne']
      rw [h_eq]
      have hkn_le : (KN : ℝ) ≤ K1 := by dsimp [K1]; linarith
      calc V' τ ≤ C_err * δ ^ L + (KN : ℝ) * ‖s τ - φ τ‖ := hnt.trans herr
        _ ≤ C_err * δ ^ L + K1 * ‖s τ - φ τ‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hkn_le (norm_nonneg _))
        _ = K1 * ‖s τ - φ τ‖ + C_err * δ ^ L := add_comm _ _
    intro τ hτ
    have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_d hV_le hτ
    have hV0 : V 0 = C_err * δ ^ L / K1 := by
      dsimp [V, φ]; rw [hs0, ncfSol_zero, sub_self, norm_zero, zero_add]
    rw [hV0, sub_zero, neg_mul, neg_neg] at hgron
    have h1 : ‖s τ - φ τ‖ ≤ (C_err * δ ^ L / K1) * Real.exp (K1 * τ) :=
      (le_add_of_nonneg_right (by positivity)).trans hgron
    have hexp_le : Real.exp (K1 * τ) ≤ Real.exp (K1 * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hτ.2.trans hτ₁_le) hK1_pos.le)
    have hlt_small : (C_err * δ ^ L / K1) * Real.exp (K1 * τ) < r_exit / 2 :=
      (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_lt herr_small
    refine ⟨h1, h1.trans_lt hlt_small⟩
  -- Prove T / δ ^ (L - 2) < Tψ by contradiction against compact-exit norm blowup
  have hTdiv_lt : ((T / δ ^ (L - 2) : ℝ) : WithTop ℝ) < Tψ := by
    by_contra hle
    cases hTψ : Tψ with
    | top => exact hle (hTψ ▸ WithTop.coe_lt_top _)
    | coe Tm =>
      rw [hTψ, WithTop.coe_lt_coe, not_lt] at hle
      obtain ⟨hTm_pos, _, _, hblow⟩ := maximalForwardSol_isIco hv_gf (δ • w₀) hTψ
      have hnot : ∀ t ∈ Ioo 0 Tm, ‖ψ t‖ ≤ R * δ := fun t ht ↦ by
        let τ := t * δ ^ (L - 2)
        have hτ_nn : 0 ≤ τ := mul_nonneg ht.1.le hδL2_pos.le
        have hτ_le : τ ≤ T := by
          calc τ = t * δ ^ (L - 2) := rfl
            _ ≤ (T / δ ^ (L - 2)) * δ ^ (L - 2) :=
                mul_le_mul_of_nonneg_right (ht.2.le.trans hle) hδL2_pos.le
            _ = T := div_mul_cancel₀ T hδL2_pos.ne'
        have hτ_div : τ / δ ^ (L - 2) = t := mul_div_cancel_right₀ t hδL2_pos.ne'
        have hτ_lt : ((τ / δ ^ (L - 2) : ℝ) : WithTop ℝ) < Tψ := by
          rw [hτ_div, hTψ, WithTop.coe_lt_coe]; exact ht.2
        have hdiff := (hsub_tau τ hτ_nn hτ_le hτ_lt τ ⟨hτ_nn, le_rfl⟩).2
        have hs_le_R : ‖s τ‖ ≤ R := by
          calc ‖s τ‖ = ‖(s τ - φ τ) + φ τ‖ := by rw [sub_add_cancel]
            _ ≤ ‖s τ - φ τ‖ + ‖φ τ‖ := norm_add_le _ _
            _ ≤ r_exit / 2 + ‖φ τ‖ := add_le_add hdiff.le le_rfl
            _ ≤ 1 + ‖φ τ‖ := add_le_add (by linarith) le_rfl
            _ ≤ R := by linarith [hφ_mem τ ⟨hτ_nn, hτ_le⟩]
        have hψ_eq : ψ t = δ • s τ := by
          dsimp [s]; rw [hτ_div, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
        rw [hψ_eq, norm_smul, Real.norm_of_nonneg hδ.le, mul_comm]
        exact mul_le_mul_of_nonneg_right hs_le_R hδ.le
      have hmem : ∀ᶠ t in 𝓝[<] Tm, ‖ψ t‖ ≤ R * δ :=
        mem_of_superset (Ioo_mem_nhdsLT hTm_pos) hnot
      obtain ⟨t, ht1, ht2⟩ := (hmem.and (hblow.eventually (eventually_gt_atTop (R * δ)))).exists
      dsimp only [ψ, gfSol] at ht1
      change R * δ < ‖maximalForwardSol (fun w ↦ -trainingLossGrad H x y ℓ w) (δ • w₀) t‖ at ht2
      linarith
  -- Apply hsub_tau at τ₁ = T
  have hmain := hsub_tau T hT_pos.le le_rfl hTdiv_lt
  refine ⟨hTdiv_lt, fun t ht ↦ ?_, ?_, ?_⟩
  · let τ := t * δ ^ (L - 2)
    have hτ_nn : 0 ≤ τ := mul_nonneg ht.1 hδL2_pos.le
    have hτ_le : τ ≤ T := by
      calc τ ≤ (T / δ ^ (L - 2)) * δ ^ (L - 2) :=
            mul_le_mul_of_nonneg_right ht.2 hδL2_pos.le
        _ = T := div_mul_cancel₀ T hδL2_pos.ne'
    have hdiff := (hmain τ ⟨hτ_nn, hτ_le⟩).2
    have hs_le_R : ‖s τ‖ ≤ R := by
      calc ‖s τ‖ = ‖(s τ - φ τ) + φ τ‖ := by rw [sub_add_cancel]
        _ ≤ ‖s τ - φ τ‖ + ‖φ τ‖ := norm_add_le _ _
        _ ≤ r_exit / 2 + ‖φ τ‖ := add_le_add hdiff.le le_rfl
        _ ≤ 1 + ‖φ τ‖ := add_le_add (by linarith) le_rfl
        _ ≤ R := by linarith [hφ_mem τ ⟨hτ_nn, hτ_le⟩]
    have hψ_eq : ψ t = δ • s τ := by
      dsimp [s]
      rw [mul_div_cancel_right₀ t hδL2_pos.ne', smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
    change ‖ψ t‖ ≤ R * δ
    rw [hψ_eq, norm_smul, Real.norm_of_nonneg hδ.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hs_le_R hδ.le
  · have hdiffT := (hmain T ⟨hT_pos.le, le_rfl⟩).2
    have hsT_ne : s T ≠ 0 := by
      intro hs0_T
      rw [hs0_T, zero_sub, norm_neg] at hdiffT
      have : pT < r_exit / 2 := hdiffT
      linarith [min_le_right 1 (min (pT / 2) (pT * ε₁ / 2)), min_le_left (pT / 2) (pT * ε₁ / 2)]
    intro hψ0
    change ψ (T / δ ^ (L - 2)) = 0 at hψ0
    apply hsT_ne
    dsimp [s]; rw [hψ0, smul_zero]
  · have hdiffT := (hmain T ⟨hT_pos.le, le_rfl⟩).2
    have hsT_ne : s T ≠ 0 := by
      intro hs0_T
      rw [hs0_T, zero_sub, norm_neg] at hdiffT
      have : pT < r_exit / 2 := hdiffT
      linarith [min_le_right 1 (min (pT / 2) (pT * ε₁ / 2)), min_le_left (pT / 2) (pT * ε₁ / 2)]
    have hψT_ne : ψ (T / δ ^ (L - 2)) ≠ 0 := by
      intro h0; apply hsT_ne; dsimp [s]; rw [h0, smul_zero]
    have hdir_eq : ‖ψ (T / δ ^ (L - 2))‖⁻¹ • ψ (T / δ ^ (L - 2)) = ‖s T‖⁻¹ • s T := by
      dsimp [s]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), smul_smul]
      have hid : (δ⁻¹ * ‖ψ (T / δ ^ (L - 2))‖)⁻¹ * δ⁻¹ = ‖ψ (T / δ ^ (L - 2))‖⁻¹ := by
        have := (norm_pos_iff.mpr hψT_ne).ne'
        field_simp [hδ.ne']
      rw [hid]
    have hnorm_inv : ‖‖s T‖⁻¹ • s T‖ = 1 := by
      have hpos := norm_pos_iff.mpr hsT_ne
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hsT_dist : ‖‖s T‖⁻¹ • s T - wstar‖ < 2 * ε₁ := by
      have h1 : ‖‖s T‖⁻¹ • s T - ‖φ T‖⁻¹ • φ T‖ ≤ 2 * ‖s T - φ T‖ / pT :=
        norm_inv_smul_sub_le hsT_ne hφT_ne
      have h2 : 2 * ‖s T - φ T‖ / pT < ε₁ := by
        have hlt : ‖s T - φ T‖ < pT * ε₁ / 2 := by
          have : r_exit ≤ pT * ε₁ / 2 :=
            (min_le_right _ _).trans (min_le_right _ _)
          linarith
        calc 2 * ‖s T - φ T‖ / pT < 2 * (pT * ε₁ / 2) / pT := by gcongr
          _ = ε₁ := by field_simp [hpT_pos.ne']
      calc ‖‖s T‖⁻¹ • s T - wstar‖
          ≤ ‖‖s T‖⁻¹ • s T - ‖φ T‖⁻¹ • φ T‖ + ‖‖φ T‖⁻¹ • φ T - wstar‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε₁ + ε₁ := add_lt_add (h1.trans_lt h2) hT_dist
        _ = 2 * ε₁ := by ring
    have h_inner_eq : ⟪ψ (T / δ ^ (L - 2)), wstar⟫_ℝ / ‖ψ (T / δ ^ (L - 2))‖ =
        ⟪‖ψ (T / δ ^ (L - 2))‖⁻¹ • ψ (T / δ ^ (L - 2)), wstar⟫_ℝ := by
      rw [real_inner_smul_left, inv_mul_eq_div]
    rw [h_inner_eq, hdir_eq]
    have h1sub := one_sub_inner_unit_eq hnorm_inv hwstar_norm
    have hle1 : ‖‖s T‖⁻¹ • s T - wstar‖ ^ 2 / 2 ≤ 2 * ε₁ := by
      have h2e : 2 * ε₁ ≤ 1 := by dsimp [ε₁]; linarith [min_le_right ε (1 / 2)]
      have h1 : ‖‖s T‖⁻¹ • s T - wstar‖ ≤ 1 := hsT_dist.le.trans h2e
      nlinarith [norm_nonneg (‖s T‖⁻¹ • s T - wstar), sq_nonneg ‖‖s T‖⁻¹ • s T - wstar‖]
    have h2e_le : 2 * ε₁ ≤ ε := by dsimp [ε₁]; linarith [min_le_left ε (1 / 2)]
    linarith

end EarlyDC

end Papers.arxiv_2502_15952
