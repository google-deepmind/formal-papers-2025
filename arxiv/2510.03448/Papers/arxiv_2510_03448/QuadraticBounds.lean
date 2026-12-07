module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vade Shah, Yohan John, Ethan Freifeld,
Lily Y. Chen, and Jason R. Marden, "Cooling Under Convexity: An Inventory Control Perspective
on Industrial Refrigeration", arXiv:2510.03448 (v1), https://arxiv.org/abs/2510.03448.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2510_03448.Policies
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
# Second-Order Taylor Bounds and Expected-Cost Spread Bounds

Second-order Taylor quadratic bounds for `C²` convex ordering cost functions `G` with
`l ≤ G''(x) ≤ L` on `(0, ∞)`, spread definitions (`avgDemand`, `loadShiftSpread`, `lshSpread`,
`meanSpread`), and expected-cost quadratic bounds for target-tracking policies, the myopic policy,
and the load-shifting policies from `arXiv:2510.03448v1`.

## Main declarations

- **Taylor quadratic bounds from `l ≤ G''(x) ≤ L`**:
  - `Papers.arxiv_2510_03448.quadratic_upper_bound_of_deriv2_le`
  - `Papers.arxiv_2510_03448.quadratic_lower_bound_of_deriv2_ge`
- **Spreads and initial variance sum**:
  - `Papers.arxiv_2510_03448.avgDemand`: `M = (Δ + ∑_{k=0}^{N-1} μ_k) / N`.
  - `Papers.arxiv_2510_03448.loadShiftSpread`: `S_u = ∑_{k=0}^{N-1} (u_k - M)²` for
    `u = LoadShift(μ, Δ, 0)`.
  - `Papers.arxiv_2510_03448.lshSpread`: `S_{lsh} = ∑_{k=0}^{N-1} (lshBatch_k - M)²`.
  - `Papers.arxiv_2510_03448.meanSpread`: `S_μ = (μ₀ + Δ - M)² + ∑_{k=1}^{N-1} (μ_k - M)²`.
  - `Papers.arxiv_2510_03448.DemandModel.sumVarInit`: `∑_{k=0}^{N-2} σ_k²`.
- **Expected-cost quadratic bounds and integrability**:
  - `Papers.arxiv_2510_03448.targetTrackingPolicy_expectedCost_le`
  - `Papers.arxiv_2510_03448.targetTrackingPolicy_expectedCost_ge`
  - `Papers.arxiv_2510_03448.myopicPolicy_expectedCost_eq_targetTracking`
  - `Papers.arxiv_2510_03448.myopicPolicy_expectedCost_ge`
  - `Papers.arxiv_2510_03448.lshFullPolicy_expectedCost_le`
  - `Papers.arxiv_2510_03448.lshFullPolicy_integrable_cost`
  - `Papers.arxiv_2510_03448.lshPolicy_integrable_cost`
-/

public section

noncomputable section

namespace Papers.arxiv_2510_03448

open Finset MeasureTheory ProbabilityTheory Set

/-! ### 1. Second-Order Quadratic Bounds from `l ≤ G''(x) ≤ L` -/

/-- If `G` is `C²` on `(0, ∞)` and `iteratedDeriv 2 G z ≤ L` for all `z > 0`, then for all
`x, y > 0`, `G y ≤ G x + deriv G x * (y - x) + (L / 2) * (y - x)²`. -/
theorem quadratic_upper_bound_of_deriv2_le {G : ℝ → ℝ} {L : ℝ}
    (hC2 : ContDiffOn ℝ 2 G (Ioi (0 : ℝ)))
    (hL : ∀ z ∈ Ioi (0 : ℝ), iteratedDeriv 2 G z ≤ L)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    G y ≤ G x + deriv G x * (y - x) + (L / 2) * (y - x) ^ 2 := by
  have hdiff1 : ∀ z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ G z := fun z hz ↦
    (hC2.contDiffAt (isOpen_Ioi.mem_nhds hz)).differentiableAt (by norm_num)
  have hC1_deriv : ContDiffOn ℝ 1 (deriv G) (Ioi (0 : ℝ)) := by
    have h1 := hC2.deriv_of_isOpen isOpen_Ioi (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    simpa using h1
  have hdiff2 : ∀ z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv G) z := fun z hz ↦
    (hC1_deriv.contDiffAt (isOpen_Ioi.mem_nhds hz)).differentiableAt one_ne_zero
  set φ : ℝ → ℝ := fun t ↦ (L / 2) * (t - x) ^ 2 + G x + deriv G x * (t - x) - G t
  set φ' : ℝ → ℝ := fun t ↦ L * (t - x) + deriv G x - deriv G t
  have hφ_deriv : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt φ (φ' z) z := by
    intro z hz
    have h1 : HasDerivAt (fun t ↦ (L / 2) * (t - x) ^ 2) (L * (z - x)) z := by
      have hsub : HasDerivAt (fun t ↦ t - x) 1 z := (hasDerivAt_id z).sub_const x
      have hpow : HasDerivAt (fun t ↦ (t - x) ^ 2) (2 * (z - x) ^ 1 * 1) z := hsub.pow 2
      convert hpow.const_mul (L / 2) using 1
      ring
    have h2 : HasDerivAt (fun t ↦ G x + deriv G x * (t - x)) (deriv G x) z := by
      have hsub : HasDerivAt (fun t ↦ t - x) 1 z := (hasDerivAt_id z).sub_const x
      convert (hsub.const_mul (deriv G x)).const_add (G x) using 1
      ring
    have h3 : HasDerivAt G (deriv G z) z := (hdiff1 z hz).hasDerivAt
    have hsum : HasDerivAt (fun t ↦ (L / 2) * (t - x) ^ 2 + (G x + deriv G x * (t - x)) - G t)
        (L * (z - x) + deriv G x - deriv G z) z := (h1.add h2).sub h3
    convert hsum using 1
    funext t; ring
  have hφ'_deriv : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt φ' (L - iteratedDeriv 2 G z) z := by
    intro z hz
    have h1 : HasDerivAt (fun t ↦ L * (t - x) + deriv G x) L z := by
      have hsub : HasDerivAt (fun t ↦ t - x) 1 z := (hasDerivAt_id z).sub_const x
      convert (hsub.const_mul L).add_const (deriv G x) using 1
      ring
    have h2 : HasDerivAt (deriv G) (iteratedDeriv 2 G z) z := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hdiff2 z hz).hasDerivAt
    exact h1.sub h2
  have hφ'_mono : MonotoneOn φ' (Ioi (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · exact fun z hz ↦ (hφ'_deriv z hz).continuousAt.continuousWithinAt
    · exact fun z hz ↦ (hφ'_deriv z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' : z ∈ Ioi (0 : ℝ) := interior_subset hz
      rw [(hφ'_deriv z hz').deriv]
      linarith [hL z hz']
  have hφ_x : φ x = 0 := by simp [φ]
  have hφ'_x : φ' x = 0 := by simp [φ']
  have hφ_nonneg : 0 ≤ φ y := by
    rcases le_total x y with hxy | hyx
    · have hsub : Icc x y ⊆ Ioi (0 : ℝ) := fun z hz ↦ lt_of_lt_of_le hx hz.1
      have hmono : MonotoneOn φ (Icc x y) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc x y) ?_ ?_ ?_
        · exact fun z hz ↦ (hφ_deriv z (hsub hz)).continuousAt.continuousWithinAt
        · exact fun z hz ↦
            (hφ_deriv z (hsub (interior_subset hz))).differentiableAt.differentiableWithinAt
        · intro z hz
          have hz_Icc : z ∈ Icc x y := interior_subset hz
          rw [(hφ_deriv z (hsub hz_Icc)).deriv, ← hφ'_x]
          exact hφ'_mono hx (hsub hz_Icc) hz_Icc.1
      rw [← hφ_x]
      exact hmono (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
    · have hsub : Icc y x ⊆ Ioi (0 : ℝ) := fun z hz ↦ lt_of_lt_of_le hy hz.1
      have hanti : AntitoneOn φ (Icc y x) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc y x) ?_ ?_ ?_
        · exact fun z hz ↦ (hφ_deriv z (hsub hz)).continuousAt.continuousWithinAt
        · exact fun z hz ↦
            (hφ_deriv z (hsub (interior_subset hz))).differentiableAt.differentiableWithinAt
        · intro z hz
          have hz_Icc : z ∈ Icc y x := interior_subset hz
          rw [(hφ_deriv z (hsub hz_Icc)).deriv, ← hφ'_x]
          exact hφ'_mono (hsub hz_Icc) hx hz_Icc.2
      rw [← hφ_x]
      exact hanti (left_mem_Icc.mpr hyx) (right_mem_Icc.mpr hyx) hyx
  simp only [φ] at hφ_nonneg
  linarith

/-- If `G` is `C²` on `(0, ∞)` and `l ≤ iteratedDeriv 2 G z` for all `z > 0`, then for all
`x, y > 0`, `G x + deriv G x * (y - x) + (l / 2) * (y - x)² ≤ G y`. -/
theorem quadratic_lower_bound_of_deriv2_ge {G : ℝ → ℝ} {l : ℝ}
    (hC2 : ContDiffOn ℝ 2 G (Ioi (0 : ℝ)))
    (hl : ∀ z ∈ Ioi (0 : ℝ), l ≤ iteratedDeriv 2 G z)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    G x + deriv G x * (y - x) + (l / 2) * (y - x) ^ 2 ≤ G y := by
  have hneg : ContDiffOn ℝ 2 (fun t ↦ -G t) (Ioi (0 : ℝ)) := hC2.neg
  have hL : ∀ z ∈ Ioi (0 : ℝ), iteratedDeriv 2 (fun t ↦ -G t) z ≤ -l := by
    intro z hz
    have hderiv_neg : iteratedDeriv 2 (fun t ↦ -G t) z = -iteratedDeriv 2 G z := by
      change iteratedDeriv 2 (-G) z = -iteratedDeriv 2 G z
      rw [iteratedDeriv_neg]
    rw [hderiv_neg]
    linarith [hl z hz]
  have hupp := quadratic_upper_bound_of_deriv2_le hneg hL hx hy
  have hderiv1 : deriv (fun t ↦ -G t) x = -deriv G x := by
    change deriv (-G) x = -deriv G x
    exact deriv.neg
  rw [hderiv1] at hupp
  linarith

/-! ### 2. Spread Definitions and Expected-Cost Quadratic Bounds -/

/-- Average effective demand `M = (Δ + ∑_{k=0}^{N-1} μ_k) / N`. -/
def avgDemand {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) : ℝ :=
  (Δ + ∑ k : Fin N, μ k) / (N : ℝ)

/-- Definitional unfolding of `avgDemand`. -/
theorem avgDemand_def {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) :
    avgDemand μ Δ = (Δ + ∑ k : Fin N, μ k) / (N : ℝ) := by
  rw [avgDemand]

/-- Spread `S_u = ∑_{k=0}^{N-1} (u_k - M)²` of `u = loadShift μ Δ 0` around `M`. -/
def loadShiftSpread {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) : ℝ :=
  ∑ k : Fin N, (loadShift μ Δ 0 k - avgDemand μ Δ) ^ 2

/-- Definitional unfolding of `loadShiftSpread`. -/
theorem loadShiftSpread_def {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) :
    loadShiftSpread μ Δ = ∑ k : Fin N, (loadShift μ Δ 0 k - avgDemand μ Δ) ^ 2 := by
  rw [loadShiftSpread]

/-- Spread `S_{lsh} = ∑_{k=0}^{N-1} (lshBatch_k - M)²` of the Algorithm 2 batch targets around
`M`. -/
def lshSpread {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) : ℝ :=
  ∑ k : Fin N, (lshBatch μ Δ k - avgDemand μ Δ) ^ 2

/-- Definitional unfolding of `lshSpread`. -/
theorem lshSpread_def {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) :
    lshSpread μ Δ = ∑ k : Fin N, (lshBatch μ Δ k - avgDemand μ Δ) ^ 2 := by
  rw [lshSpread]

/-- Spread `S_μ = (μ₀ + Δ - M)² + ∑_{k=1}^{N-1} (μ_k - M)²` of the shifted means around `M`. -/
def meanSpread {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) : ℝ :=
  ∑ k : Fin N, (shiftDemand μ Δ k - avgDemand μ Δ) ^ 2

/-- Definitional unfolding of `meanSpread`. -/
theorem meanSpread_def {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) :
    meanSpread μ Δ = ∑ k : Fin N, (shiftDemand μ Δ k - avgDemand μ Δ) ^ 2 := by
  rw [meanSpread]

/-- Explicit formula `S_μ = (μ₀ + Δ - M)² + ∑_{k=1}^{N-1} (μ_k - M)²`. -/
theorem meanSpread_eq {N : ℕ} (hN : 0 < N) (μ : Fin N → ℝ) (Δ : ℝ) :
    meanSpread μ Δ =
      (μ ⟨0, hN⟩ + Δ - avgDemand μ Δ) ^ 2 +
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ 0 < k.val),
          (μ k - avgDemand μ Δ) ^ 2 := by
  rw [meanSpread_def]
  have hsplit : (Finset.univ : Finset (Fin N)) =
      insert ⟨0, hN⟩ (Finset.univ.filter (fun k : Fin N ↦ 0 < k.val)) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases hk : k.val = 0
    · exact Or.inl (Fin.ext hk)
    · exact Or.inr (Nat.pos_of_ne_zero hk)
  have hnot : (⟨0, hN⟩ : Fin N) ∉ Finset.univ.filter (fun k : Fin N ↦ 0 < k.val) := by simp
  conv_lhs => rw [hsplit]
  rw [Finset.sum_insert hnot, shiftDemand_apply_zero hN]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hne : k.val ≠ 0 := (Finset.mem_filter.mp hk).2.ne'
  rw [shiftDemand_apply_of_ne_zero μ Δ hne]

/-- Sum of initial variances `∑_{k = 0}^{N - 2} σ_k²`. -/
def DemandModel.sumVarInit {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : DemandModel N Ω P) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val + 1 < N), D.var k

/-- Definitional unfolding of `DemandModel.sumVarInit`. -/
theorem DemandModel.sumVarInit_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : DemandModel N Ω P) :
    D.sumVarInit = ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val + 1 < N), D.var k := by
  have := D.demand
  rw [DemandModel.sumVarInit]

private lemma sum_pred_eq_sum_init {N : ℕ} (f : Fin N → ℝ) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ 0 < k.val), f ⟨k.val - 1, by omega⟩) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N), f j := by
  refine Finset.sum_bij (fun k hk ↦ (⟨k.val - 1, by
      have := (Finset.mem_filter.mp hk).2; omega⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro k hk
    have := (Finset.mem_filter.mp hk).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro a ha b hb hab
    have ha' : 0 < a.val := (Finset.mem_filter.mp ha).2
    have hb' : 0 < b.val := (Finset.mem_filter.mp hb).2
    have hv : a.val - 1 = b.val - 1 := congrArg Fin.val hab
    exact Fin.ext (by omega)
  · intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    refine ⟨⟨j.val + 1, hj'⟩, ?_, Fin.ext (by simp)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro _ _; rfl

/-- Integrability of `ω ↦ G(u + w_j(ω) - μ_j)` when `G` is convex/increasing on `[0, ∞)` with
`G 0 = 0` and `u > Δ`. -/
theorem integrable_cost_shift {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℝ → ℝ} (hG : IsConvexOrderCost G) (D : DemandModel N Ω P)
    {u : ℝ} (hu : D.delta < u) (j : Fin N) :
    Integrable (fun ω ↦ G (u + D.demand j ω - D.mean j)) P := by
  have hmeas_arg : Measurable (fun ω ↦ u + D.demand j ω - D.mean j) :=
    (measurable_const.add (D.measurable_demand j)).sub measurable_const
  have hmem_Icc : ∀ ω : Ω, u + D.demand j ω - D.mean j ∈ Icc (u - D.delta) (u + D.delta) := by
    intro ω
    have hm := D.demand_mem_Icc j ω
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hcomp_meas : AEStronglyMeasurable (fun ω ↦ G (u + D.demand j ω - D.mean j)) P := by
    have hcont : ContinuousOn G (Icc (u - D.delta) (u + D.delta)) :=
      hG.continuousOn_Ioi.mono (fun z hz ↦ Set.mem_Ioi.mpr (by linarith [hz.1, hu]))
    have hmeas_sub : Measurable (fun ω ↦
        (⟨u + D.demand j ω - D.mean j, hmem_Icc ω⟩ : Icc (u - D.delta) (u + D.delta))) :=
      hmeas_arg.subtype_mk
    have hcont_sub : Continuous (fun z : Icc (u - D.delta) (u + D.delta) ↦ G z.1) :=
      continuousOn_iff_continuous_domRestrict.mp hcont
    exact (hcont_sub.measurable.comp hmeas_sub).aestronglyMeasurable
  refine Integrable.of_bound hcomp_meas (G (u + D.delta)) (ae_of_all P fun ω ↦ ?_)
  have hm := hmem_Icc ω
  have hpos : 0 ≤ u + D.demand j ω - D.mean j := by linarith [hm.1, hu]
  rw [Real.norm_of_nonneg (hG.nonneg hpos)]
  exact hG.monotoneOn hpos (Set.mem_Ici.mpr (by linarith [hu, D.delta_nonneg])) hm.2

private lemma integral_quad_shift_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : DemandModel N Ω P) (a b c : ℝ) (j : Fin N) :
    ∫ ω, (a + b * (D.demand j ω - D.mean j) + c * (D.demand j ω - D.mean j) ^ 2) ∂P =
      a + c * D.var j := by
  have h1 : Integrable (fun _ : Ω ↦ a) P := integrable_const a
  have h2 : Integrable (fun ω ↦ b * (D.demand j ω - D.mean j)) P :=
    ((D.integrable_demand j).sub (integrable_const (D.mean j))).const_mul b
  have h3 : Integrable (fun ω ↦ c * (D.demand j ω - D.mean j) ^ 2) P :=
    (D.integrable_sq_demand_sub_mean j).const_mul c
  calc
    ∫ ω, (a + b * (D.demand j ω - D.mean j) + c * (D.demand j ω - D.mean j) ^ 2) ∂P
        = (∫ ω, (a + b * (D.demand j ω - D.mean j)) ∂P) +
            ∫ ω, (c * (D.demand j ω - D.mean j) ^ 2) ∂P := integral_add (h1.add h2) h3
    _ = ((∫ _ : Ω, a ∂P) + ∫ ω, (b * (D.demand j ω - D.mean j)) ∂P) +
          ∫ ω, (c * (D.demand j ω - D.mean j) ^ 2) ∂P := by rw [integral_add h1 h2]
    _ = (a + b * ∫ ω, (D.demand j ω - D.mean j) ∂P) +
          c * ∫ ω, (D.demand j ω - D.mean j) ^ 2 ∂P := by
        rw [integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    _ = a + c * D.var j := by
        rw [D.integral_demand_sub_mean j, mul_zero, add_zero, ← D.var_eq_integral_sq_sub_mean j]

/-- Split a sum over `Fin N` (for `0 < N`) into the `k = 0` term and the `0 < k` terms. -/
theorem sum_fin_split_zero {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) :
    (∑ k : Fin N, f k) =
      f ⟨0, hN⟩ + ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ 0 < k.val), f k := by
  have hsplit : (Finset.univ : Finset (Fin N)) =
      insert ⟨0, hN⟩ (Finset.univ.filter (fun k : Fin N ↦ 0 < k.val)) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases hk : k.val = 0
    · exact Or.inl (Fin.ext hk)
    · exact Or.inr (Nat.pos_of_ne_zero hk)
  have hnot : (⟨0, hN⟩ : Fin N) ∉ Finset.univ.filter (fun k : Fin N ↦ 0 < k.val) := by simp
  conv_lhs => rw [hsplit]
  rw [Finset.sum_insert hnot]

/-- Upper bound on expected cost of any target-tracking profile `u : Fin N → ℝ` with `u_k > Δ`
and `∑_k u_k = Δ + ∑_k μ_k` under `G''(x) ≤ L`:
`J_π(0) ≤ N · G(M) + (L / 2) · (∑_k (u_k - M)² + ∑_{k=0}^{N-2} σ_k²)`. -/
theorem targetTrackingPolicy_expectedCost_le {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) {G : ℝ → ℝ} {L : ℝ}
    (hG : IsConvexOrderCost G) (hC2 : ContDiffOn ℝ 2 G (Ioi (0 : ℝ)))
    (hL : ∀ z ∈ Ioi (0 : ℝ), iteratedDeriv 2 G z ≤ L)
    (D : DemandModel N Ω P) {u : Fin N → ℝ}
    (hu_gt : ∀ k : Fin N, D.delta < u k)
    (hu_sum : (∑ k : Fin N, u k) = D.delta + ∑ k : Fin N, D.mean k) :
    (targetTrackingPolicy (targetLevels D.mean u)).expectedCost G D 0 ≤
      (N : ℝ) * G (avgDemand D.mean D.delta) +
        (L / 2) * ((∑ k : Fin N, (u k - avgDemand D.mean D.delta) ^ 2) + D.sumVarInit) := by
  rw [targetTrackingPolicy_expectedCost_eq hN G D hu_gt]
  set M := avgDemand D.mean D.delta
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hM_pos : 0 < M := by
    rw [show M = (D.delta + ∑ k : Fin N, D.mean k) / (N : ℝ) from avgDemand_def _ _]
    have hsum_pos : 0 < ∑ k : Fin N, D.mean k :=
      Finset.sum_pos (fun k _ ↦ D.mean_pos k) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    exact div_pos (by linarith [D.delta_nonneg]) hN_pos
  have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin N ↦ 0 < k.val),
      ∫ ω, G (u k + D.demand ⟨k.val - 1, by omega⟩ ω - D.mean ⟨k.val - 1, by omega⟩) ∂P ≤
        G (u k) + (L / 2) * D.var ⟨k.val - 1, by omega⟩ := by
    intro k hk
    have hk_pos : 0 < k.val := (Finset.mem_filter.mp hk).2
    set j : Fin N := ⟨k.val - 1, by omega⟩
    have huk_pos : 0 < u k := lt_of_le_of_lt D.delta_nonneg (hu_gt k)
    have hpt : ∀ ω : Ω,
        G (u k + D.demand j ω - D.mean j) ≤
          G (u k) + deriv G (u k) * (D.demand j ω - D.mean j) +
            (L / 2) * (D.demand j ω - D.mean j) ^ 2 := by
      intro ω
      have hy_pos : 0 < u k + D.demand j ω - D.mean j := by
        linarith [hu_gt k, (D.demand_mem_Icc j ω).1]
      have hq := quadratic_upper_bound_of_deriv2_le hC2 hL huk_pos hy_pos
      have hdiff : u k + D.demand j ω - D.mean j - u k = D.demand j ω - D.mean j := by ring
      rwa [hdiff] at hq
    have hint_lhs : Integrable (fun ω ↦ G (u k + D.demand j ω - D.mean j)) P :=
      integrable_cost_shift hG D (hu_gt k) j
    have hint_rhs : Integrable (fun ω ↦ G (u k) + deriv G (u k) * (D.demand j ω - D.mean j) +
        (L / 2) * (D.demand j ω - D.mean j) ^ 2) P :=
      ((integrable_const _).add
        (((D.integrable_demand j).sub (integrable_const _)).const_mul _)).add
        ((D.integrable_sq_demand_sub_mean j).const_mul _)
    have hint_le := integral_mono hint_lhs hint_rhs hpt
    rwa [integral_quad_shift_eq D (G (u k)) (deriv G (u k)) (L / 2) j] at hint_le
  have hstep1 :
      G (u ⟨0, hN⟩) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ 0 < k.val),
          ∫ ω, G (u k + D.demand ⟨k.val - 1, by omega⟩ ω - D.mean ⟨k.val - 1, by omega⟩) ∂P ≤
      (∑ k : Fin N, G (u k)) + (L / 2) * D.sumVarInit := by
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_pred_eq_sum_init (fun j ↦ D.var j),
      ← D.sumVarInit_def] at hsum_le
    rw [sum_fin_split_zero hN (fun k ↦ G (u k))]
    linarith
  have hstep2 : (∑ k : Fin N, G (u k)) ≤
      (N : ℝ) * G M + (L / 2) * ∑ k : Fin N, (u k - M) ^ 2 := by
    have hpt : ∀ k : Fin N,
        G (u k) ≤ G M + deriv G M * (u k - M) + (L / 2) * (u k - M) ^ 2 := fun k ↦
      quadratic_upper_bound_of_deriv2_le hC2 hL hM_pos (lt_of_le_of_lt D.delta_nonneg (hu_gt k))
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hpt k
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hlin : ∑ k : Fin N, (u k - M) = 0 := by
      rw [Finset.sum_sub_distrib, hu_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [M, avgDemand_def]
      field_simp [hN_pos.ne']
      ring
    rw [hlin, mul_zero, add_zero] at hsum
    exact hsum
  linarith

/-- Lower bound on expected cost of any target-tracking profile `u : Fin N → ℝ` with `u_k > Δ`
and `∑_k u_k = Δ + ∑_k μ_k` under `l ≤ G''(x)`:
`N · G(M) + (l / 2) · (∑_k (u_k - M)² + ∑_{k=0}^{N-2} σ_k²) ≤ J_π(0)`. -/
theorem targetTrackingPolicy_expectedCost_ge {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) {G : ℝ → ℝ} {l : ℝ}
    (hG : IsConvexOrderCost G) (hC2 : ContDiffOn ℝ 2 G (Ioi (0 : ℝ)))
    (hl : ∀ z ∈ Ioi (0 : ℝ), l ≤ iteratedDeriv 2 G z)
    (D : DemandModel N Ω P) {u : Fin N → ℝ}
    (hu_gt : ∀ k : Fin N, D.delta < u k)
    (hu_sum : (∑ k : Fin N, u k) = D.delta + ∑ k : Fin N, D.mean k) :
    (N : ℝ) * G (avgDemand D.mean D.delta) +
        (l / 2) * ((∑ k : Fin N, (u k - avgDemand D.mean D.delta) ^ 2) + D.sumVarInit) ≤
      (targetTrackingPolicy (targetLevels D.mean u)).expectedCost G D 0 := by
  rw [targetTrackingPolicy_expectedCost_eq hN G D hu_gt]
  set M := avgDemand D.mean D.delta
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hM_pos : 0 < M := by
    rw [show M = (D.delta + ∑ k : Fin N, D.mean k) / (N : ℝ) from avgDemand_def _ _]
    have hsum_pos : 0 < ∑ k : Fin N, D.mean k :=
      Finset.sum_pos (fun k _ ↦ D.mean_pos k) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    exact div_pos (by linarith [D.delta_nonneg]) hN_pos
  have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin N ↦ 0 < k.val),
      G (u k) + (l / 2) * D.var ⟨k.val - 1, by omega⟩ ≤
        ∫ ω, G (u k + D.demand ⟨k.val - 1, by omega⟩ ω - D.mean ⟨k.val - 1, by omega⟩) ∂P := by
    intro k hk
    have hk_pos : 0 < k.val := (Finset.mem_filter.mp hk).2
    set j : Fin N := ⟨k.val - 1, by omega⟩
    have huk_pos : 0 < u k := lt_of_le_of_lt D.delta_nonneg (hu_gt k)
    have hpt : ∀ ω : Ω,
        G (u k) + deriv G (u k) * (D.demand j ω - D.mean j) +
          (l / 2) * (D.demand j ω - D.mean j) ^ 2 ≤
        G (u k + D.demand j ω - D.mean j) := by
      intro ω
      have hy_pos : 0 < u k + D.demand j ω - D.mean j := by
        linarith [hu_gt k, (D.demand_mem_Icc j ω).1]
      have hq := quadratic_lower_bound_of_deriv2_ge hC2 hl huk_pos hy_pos
      have hdiff : u k + D.demand j ω - D.mean j - u k = D.demand j ω - D.mean j := by ring
      rwa [hdiff] at hq
    have hint_rhs : Integrable (fun ω ↦ G (u k + D.demand j ω - D.mean j)) P :=
      integrable_cost_shift hG D (hu_gt k) j
    have hint_lhs : Integrable (fun ω ↦ G (u k) + deriv G (u k) * (D.demand j ω - D.mean j) +
        (l / 2) * (D.demand j ω - D.mean j) ^ 2) P :=
      ((integrable_const _).add
        (((D.integrable_demand j).sub (integrable_const _)).const_mul _)).add
        ((D.integrable_sq_demand_sub_mean j).const_mul _)
    have hint_le := integral_mono hint_lhs hint_rhs hpt
    rwa [integral_quad_shift_eq D (G (u k)) (deriv G (u k)) (l / 2) j] at hint_le
  have hstep1 :
      (∑ k : Fin N, G (u k)) + (l / 2) * D.sumVarInit ≤
      G (u ⟨0, hN⟩) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ 0 < k.val),
          ∫ ω, G (u k + D.demand ⟨k.val - 1, by omega⟩ ω - D.mean ⟨k.val - 1, by omega⟩) ∂P := by
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_pred_eq_sum_init (fun j ↦ D.var j),
      ← D.sumVarInit_def] at hsum_le
    rw [sum_fin_split_zero hN (fun k ↦ G (u k))]
    linarith
  have hstep2 :
      (N : ℝ) * G M + (l / 2) * ∑ k : Fin N, (u k - M) ^ 2 ≤ ∑ k : Fin N, G (u k) := by
    have hpt : ∀ k : Fin N,
        G M + deriv G M * (u k - M) + (l / 2) * (u k - M) ^ 2 ≤ G (u k) := fun k ↦
      quadratic_lower_bound_of_deriv2_ge hC2 hl hM_pos (lt_of_le_of_lt D.delta_nonneg (hu_gt k))
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hpt k
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hlin : ∑ k : Fin N, (u k - M) = 0 := by
      rw [Finset.sum_sub_distrib, hu_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [M, avgDemand_def]
      field_simp [hN_pos.ne']
      ring
    rw [hlin, mul_zero, add_zero] at hsum
    exact hsum
  linarith

/-- The myopic policy coincides in expected cost with the target-tracking policy for the nominal
profile `u = shiftDemand D.mean D.delta`. -/
theorem myopicPolicy_expectedCost_eq_targetTracking {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) (G : ℝ → ℝ) (D : DemandModel N Ω P) :
    (myopicPolicy D.mean D.delta).expectedCost G D 0 =
      (targetTrackingPolicy (targetLevels D.mean (shiftDemand D.mean D.delta))).expectedCost
        G D 0 := by
  have hu_gt : ∀ k : Fin N, D.delta < shiftDemand D.mean D.delta k := by
    intro k
    by_cases hk : k.val = 0
    · simp only [shiftDemand_def, hk, ↓reduceIte]; linarith [D.mean_pos k]
    · simp only [shiftDemand_def, hk, ↓reduceIte]; linarith [D.mean_sub_delta_pos k]
  rw [myopicPolicy_expectedCost_eq hN G D,
    targetTrackingPolicy_expectedCost_eq hN G D hu_gt, shiftDemand_apply_zero hN]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hne : k.val ≠ 0 := (Finset.mem_filter.mp hk).2.ne'
  simp_rw [shiftDemand_apply_of_ne_zero D.mean D.delta hne]

/-- Sharp lower bound on the myopic expected cost:
`N · G(M) + (l / 2) · (S_μ + ∑_{k=0}^{N-2} σ_k²) ≤ J_{π^{my}}(0)`. -/
theorem myopicPolicy_expectedCost_ge {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hN : 0 < N) {G : ℝ → ℝ} {l : ℝ}
    (hG : IsConvexOrderCost G) (hC2 : ContDiffOn ℝ 2 G (Ioi (0 : ℝ)))
    (hl : ∀ z ∈ Ioi (0 : ℝ), l ≤ iteratedDeriv 2 G z)
    (D : DemandModel N Ω P) :
    (N : ℝ) * G (avgDemand D.mean D.delta) +
        (l / 2) * (meanSpread D.mean D.delta + D.sumVarInit) ≤
      (myopicPolicy D.mean D.delta).expectedCost G D 0 := by
  rw [myopicPolicy_expectedCost_eq_targetTracking hN G D, meanSpread_def]
  have hu_gt : ∀ k : Fin N, D.delta < shiftDemand D.mean D.delta k := by
    intro k
    by_cases hk : k.val = 0
    · simp only [shiftDemand_def, hk, ↓reduceIte]; linarith [D.mean_pos k]
    · simp only [shiftDemand_def, hk, ↓reduceIte]; linarith [D.mean_sub_delta_pos k]
  exact targetTrackingPolicy_expectedCost_ge hN hG hC2 hl D hu_gt
    (sum_shiftDemand hN D.mean D.delta)

/-- Sharp upper bound on the expected cost of `lshFullPolicy`:
`J_{π^{h,full}}(0) ≤ N · G(M) + (L / 2) · (S_u + ∑_{k=0}^{N-2} σ_k²)`. -/
theorem lshFullPolicy_expectedCost_le {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hN : 0 < N) {G : ℝ → ℝ} {L : ℝ}
    (hG : IsConvexOrderCost G) (hC2 : ContDiffOn ℝ 2 G (Ioi (0 : ℝ)))
    (hL : ∀ z ∈ Ioi (0 : ℝ), iteratedDeriv 2 G z ≤ L)
    (D : DemandModel N Ω P) :
    (lshFullPolicy D.mean D.delta).expectedCost G D 0 ≤
      (N : ℝ) * G (avgDemand D.mean D.delta) +
        (L / 2) * (loadShiftSpread D.mean D.delta + D.sumVarInit) := by
  rw [lshFullPolicy_def, loadShiftSpread_def]
  exact targetTrackingPolicy_expectedCost_le hN hG hC2 hL D
    (lt_loadShift_delta_of_forall_lt D.delta_nonneg
      (fun k ↦ by linarith [D.mean_sub_delta_pos k]))
    (loadShift_delta_sum_eq hN D.mean D.delta)

/-- Integrability of each period cost of `lshFullPolicy`. -/
theorem lshFullPolicy_integrable_cost {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℝ → ℝ} (hG : IsConvexOrderCost G) (D : DemandModel N Ω P)
    (k : Fin N) :
    Integrable (fun ω ↦
      G ((lshFullPolicy D.mean D.delta).order 0 (fun j ↦ D.demand j ω) k)) P := by
  have hu_gt : ∀ j : Fin N, D.delta < loadShift D.mean D.delta 0 j :=
    lt_loadShift_delta_of_forall_lt D.delta_nonneg
      (fun j ↦ by linarith [D.mean_sub_delta_pos j])
  by_cases hk : k.val = 0
  · have hconst : (fun ω ↦
        G ((lshFullPolicy D.mean D.delta).order 0 (fun j ↦ D.demand j ω) k)) =
        fun _ ↦ G (loadShift D.mean D.delta 0 k) := by
      funext ω
      rw [lshFullPolicy_def, (targetTrackingPolicy_state_and_order D hu_gt
        (D.samplePath_mem_supportBox ω) k).2.1 hk]
    rw [hconst]
    exact integrable_const _
  · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk
    have heq : (fun ω ↦
        G ((lshFullPolicy D.mean D.delta).order 0 (fun j ↦ D.demand j ω) k)) =
        fun ω ↦ G (loadShift D.mean D.delta 0 k +
          D.demand ⟨k.val - 1, by omega⟩ ω - D.mean ⟨k.val - 1, by omega⟩) := by
      funext ω
      rw [lshFullPolicy_def, (targetTrackingPolicy_state_and_order D hu_gt
        (D.samplePath_mem_supportBox ω) k).2.2 hk_pos]
    rw [heq]
    exact integrable_cost_shift hG D (hu_gt k) ⟨k.val - 1, by omega⟩

/-- Integrability of each period cost of `lshPolicy`. -/
theorem lshPolicy_integrable_cost {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℝ → ℝ} (hG : IsConvexOrderCost G) (D : DemandModel N Ω P)
    (k : Fin N) :
    Integrable (fun ω ↦
      G ((lshPolicy D.mean D.delta).order 0 (fun j ↦ D.demand j ω) k)) P := by
  have hu_gt : ∀ j : Fin N, D.delta < lshBatch D.mean D.delta j := by
    intro j
    by_cases hj : j.val = 0
    · simp only [lshBatch_def, hj, ↓reduceDIte]; linarith [D.mean_pos j]
    · simp only [lshBatch_def, hj, ↓reduceDIte]
      exact lt_loadShift_of_forall_lt
        (fun i ↦ by linarith [D.mean_sub_delta_pos ⟨i.val + 1, by omega⟩]) _
  by_cases hk : k.val = 0
  · have hconst : (fun ω ↦
        G ((lshPolicy D.mean D.delta).order 0 (fun j ↦ D.demand j ω) k)) =
        fun _ ↦ G (lshBatch D.mean D.delta k) := by
      funext ω
      rw [lshPolicy_def, (targetTrackingPolicy_state_and_order D hu_gt
        (D.samplePath_mem_supportBox ω) k).2.1 hk]
    rw [hconst]
    exact integrable_const _
  · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk
    have heq : (fun ω ↦
        G ((lshPolicy D.mean D.delta).order 0 (fun j ↦ D.demand j ω) k)) =
        fun ω ↦ G (lshBatch D.mean D.delta k +
          D.demand ⟨k.val - 1, by omega⟩ ω - D.mean ⟨k.val - 1, by omega⟩) := by
      funext ω
      rw [lshPolicy_def, (targetTrackingPolicy_state_and_order D hu_gt
        (D.samplePath_mem_supportBox ω) k).2.2 hk_pos]
    rw [heq]
    exact integrable_cost_shift hG D (hu_gt k) ⟨k.val - 1, by omega⟩

end Papers.arxiv_2510_03448
