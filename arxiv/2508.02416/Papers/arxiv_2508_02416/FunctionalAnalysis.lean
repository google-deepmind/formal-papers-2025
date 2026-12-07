module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Guyon, Thibault Jeannin, Benjamin
   Jourdain, "On the surjectivity of the conditional expectation given a real random variable",
   arXiv:2508.02416 (v2), https://arxiv.org/abs/2508.02416v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Papers.arxiv_2508_02416.Operators
public import TauCeti.MeasureTheory.Function.L1Space.Dual
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Probability.Cdf

/-!
# Functional Analysis Criteria for Surjectivity of Conditional Expectation

Develops the Banach-space duality characterization of surjectivity for `condExpOp π` and its
adjoint `condExpAdj π`, including the sharp Rudin Theorem 4.13 open-ball image, density of simple
functions in `L∞`, the `essSup` surjectivity criterion (`ξ > 1/2`), ball characterizations of
`HasRepPlus` and `HasRep`, and the uniform integrability obstruction to `HasRep`.

## Main declarations

* `Papers.arxiv_2508_02416.adjoint_unique`: uniqueness of the continuous linear adjoint.
* `Papers.arxiv_2508_02416.surjective_iff_adjoint_bounded_below`,
  `Papers.arxiv_2508_02416.ball_subset_image_ball_of_adjoint_bounded_below`: Banach-space
  surjectivity and open-ball image via lower bounds on the adjoint.
* `Papers.arxiv_2508_02416.integral_mul_condExpOp_eq_integral_mul_condExpAdj`,
  `Papers.arxiv_2508_02416.dualOneEquiv_condExpAdj`: identification of `condExpAdj` as the
  adjoint of `condExpOp`.
* `Papers.arxiv_2508_02416.dense_simpleFunc_Linfty`: density of simple functions in `L∞`.
* `Papers.arxiv_2508_02416.surjective_condExpOp_tfae`: equivalence of surjectivity of `T` with
  lower bounds on `T*` on `L∞(μ)` and on simple functions.
* `Papers.arxiv_2508_02416.condYEssSupInf`,
  `Papers.arxiv_2508_02416.hasRep_of_condYEssSupInf_gt_half`: `ξ > 1/2` criterion for `(R)`.
* `Papers.arxiv_2508_02416.hasRepPlus_tfae_closedBall`,
  `Papers.arxiv_2508_02416.corball_ii_iff_iii`: closed-ball and open-ball characterizations.
* `Papers.arxiv_2508_02416.not_hasRep_of_uniformIntegrable_densities`: uniform integrability
  obstruction to `(R)`.

## Source correspondence

Corresponds to Section 3 (Propositions `\label{corball}`,
Definition `\label{definition6}`, Theorems `\label{corollary1}` and `\label{corollary2}`, Lemma
`\label{lemma_simple_functions_dense}`, unlabelled closed-ball and uniform-integrability
propositions, and associated remarks) of `arXiv:2508.02416v2`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_02416

section BanachDuality

/-- Uniqueness of the adjoint operator `L* : V* →L[ℝ] U*`. -/
theorem adjoint_unique {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : U →L[ℝ] V)
    (A : StrongDual ℝ V →L[ℝ] StrongDual ℝ U) (hA : ∀ u φ, φ (L u) = A φ u) :
    A = L.precomp ℝ := by
  ext φ u; exact (hA u φ).symm

/-- A bounded linear operator between Banach spaces is surjective if and only if its adjoint is
bounded below (Rudin Theorem 4.13). -/
theorem surjective_iff_adjoint_bounded_below {U V : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (L : U →L[ℝ] V) :
    Function.Surjective L ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ φ : StrongDual ℝ V, δ * ‖φ‖ ≤ ‖L.precomp ℝ φ‖ := by
  constructor
  · intro hsurj
    obtain ⟨C, hCpos, hC⟩ := L.exists_preimage_norm_le hsurj
    refine ⟨C⁻¹, inv_pos.mpr hCpos, fun φ ↦ ?_⟩
    rw [inv_mul_le_iff₀ hCpos]
    refine ContinuousLinearMap.opNorm_le_bound φ (by positivity) fun y ↦ ?_
    obtain ⟨x, hLx, hx⟩ := hC y
    calc ‖φ y‖ = ‖(L.precomp ℝ φ) x‖ := by rw [← hLx]; rfl
      _ ≤ ‖L.precomp ℝ φ‖ * ‖x‖ := (L.precomp ℝ φ).le_opNorm x
      _ ≤ ‖L.precomp ℝ φ‖ * (C * ‖y‖) := by gcongr
      _ = C * ‖L.precomp ℝ φ‖ * ‖y‖ := by ring
  · rintro ⟨δ, hδ, hL⟩
    refine L.surjective_of_norm_le_norm_comp (K := ⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩) fun φ ↦ ?_
    change ‖φ‖ ≤ δ⁻¹ * ‖L.precomp ℝ φ‖
    rw [← mul_le_mul_iff_right₀ hδ, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
    exact hL φ

/-- Sharp open-ball image in Rudin Theorem 4.13: if `‖L* φ‖ ≥ δ ‖φ‖` for all `φ ∈ V*`, then
`ball 0 δ ⊆ L '' ball 0 1`. -/
theorem ball_subset_image_ball_of_adjoint_bounded_below {U V : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup V] [NormedSpace ℝ V] (L : U →L[ℝ] V)
    {δ : ℝ} (hδ : 0 < δ) (hL : ∀ φ : StrongDual ℝ V, δ * ‖φ‖ ≤ ‖L.precomp ℝ φ‖) :
    Metric.ball (0 : V) δ ⊆ L '' Metric.ball (0 : U) 1 := by
  have hclos : ∀ z : V, z ∈ closure (L '' Metric.closedBall 0 (δ⁻¹ * ‖z‖)) := fun z ↦
    L.mem_closure_image_closedBall_of_norm_le_norm_comp (K := ⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩)
      (fun φ ↦ by
        change ‖φ‖ ≤ δ⁻¹ * ‖L.precomp ℝ φ‖
        rw [← mul_le_mul_iff_right₀ hδ, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
        exact hL φ) z
  intro y hy
  simp only [Metric.mem_ball, dist_zero_right] at hy
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, by simp, by simp⟩
  have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let θ : ℝ := (1 - ‖y‖ / δ) / 2
  have hdiv_lt : ‖y‖ / δ < 1 := (div_lt_one hδ).mpr hy
  have hdiv_pos : 0 < ‖y‖ / δ := div_pos hynorm hδ
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_lt : θ < 1 := by dsimp only [θ]; linarith
  have happrox : ∀ z : V, ∃ x : U, dist (L x) z ≤ θ * ‖z‖ ∧ ‖x‖ ≤ δ⁻¹ * ‖z‖ := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨0, by simp, by simp⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hxz⟩ :=
      Metric.mem_closure_iff.mp (hclos z) (θ * ‖z‖) (mul_pos hθ_pos (norm_pos_iff.mpr hz))
    exact ⟨x, by rw [dist_comm]; exact hxz.le, by simpa using hx⟩
  choose g hg using happrox
  let h : V → V := fun z ↦ z - L (g z)
  have hle : ∀ z, ‖h z‖ ≤ θ * ‖z‖ := fun z ↦ by
    rw [← dist_eq_norm, dist_comm]; exact (hg z).1
  have hnle : ∀ n : ℕ, ‖h^[n] y‖ ≤ θ ^ n * ‖y‖ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ']; refine (hle _).trans ?_
      rw [pow_succ', mul_assoc]; gcongr
  let u : ℕ → U := fun n ↦ g (h^[n] y)
  have ule : ∀ n, ‖u n‖ ≤ θ ^ n * (δ⁻¹ * ‖y‖) := fun n ↦ by
    calc ‖u n‖ ≤ δ⁻¹ * ‖h^[n] y‖ := (hg _).2
      _ ≤ δ⁻¹ * (θ ^ n * ‖y‖) := by gcongr; exact hnle n
      _ = θ ^ n * (δ⁻¹ * ‖y‖) := by ring
  have hgeom : Summable fun n : ℕ ↦ θ ^ n := summable_geometric_of_lt_one hθ_pos.le hθ_lt
  have sNu : Summable fun n ↦ ‖u n‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) ule (hgeom.mul_right _)
  let x : U := ∑' n, u n
  have hx_norm : ‖x‖ < 1 := by
    have hx_le : ‖x‖ ≤ (1 - θ)⁻¹ * (δ⁻¹ * ‖y‖) :=
      calc ‖x‖ ≤ ∑' n, ‖u n‖ := norm_tsum_le_tsum_norm sNu
        _ ≤ ∑' n, θ ^ n * (δ⁻¹ * ‖y‖) := sNu.tsum_le_tsum ule (hgeom.mul_right _)
        _ = (∑' n, θ ^ n) * (δ⁻¹ * ‖y‖) := tsum_mul_right
        _ = (1 - θ)⁻¹ * (δ⁻¹ * ‖y‖) := by rw [tsum_geometric_of_lt_one hθ_pos.le hθ_lt]
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ_lt
    have hlt : (1 - θ)⁻¹ * (δ⁻¹ * ‖y‖) < 1 := by
      rw [← mul_assoc, ← mul_inv, inv_mul_lt_iff₀ (mul_pos h1θ hδ), mul_one]
      have : ‖y‖ / δ < 1 - θ := by dsimp only [θ]; linarith
      linarith [(div_lt_iff₀ hδ).mp this]
    exact hx_le.trans_lt hlt
  have fsumeq : ∀ n : ℕ, L (∑ i ∈ Finset.range n, u i) = y - h^[n] y := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, map_add, ih, Function.iterate_succ_apply', sub_add]
  have hL1 : Tendsto (fun n ↦ L (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (L x)) :=
    (L.continuous.tendsto _).comp sNu.of_norm.hasSum.tendsto_sum_nat
  simp only [fsumeq] at hL1
  have hL2 : Tendsto (fun n ↦ y - h^[n] y) atTop (𝓝 (y - 0)) := by
    refine tendsto_const_nhds.sub ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hnle ?_
    rw [← zero_mul ‖y‖]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).mul tendsto_const_nhds
  exact ⟨x, by simpa [Metric.mem_ball, dist_zero_right] using hx_norm,
    by simpa using tendsto_nhds_unique hL1 hL2⟩

end BanachDuality

section SimpleFuncDensity

private lemma ae_norm_le_Lp_norm {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    (f : Lp ℝ ∞ ρ) : ∀ᵐ x ∂ρ, ‖f x‖ ≤ ‖f‖ := by
  have h1 : ∀ᵐ x ∂ρ, ‖f x‖ₑ ≤ eLpNorm f ∞ ρ := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
    exact ae_le_eLpNormEssSup
  filter_upwards [h1] with x hx
  rw [Lp.norm_def]
  have h2 := ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne hx
  simpa [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using h2

/-- Density of simple functions in `L∞(ρ)` for any measure `ρ`, in particular any finite measure
(Stein–Shakarchi p. 35). -/
theorem dense_simpleFunc_Linfty {α : Type*} [MeasurableSpace α] (ρ : Measure α) :
    ∀ (f : Lp ℝ ∞ ρ) {ε : ℝ}, 0 < ε →
      ∃ s : SimpleFunc α ℝ, ∃ hs : MemLp s ∞ ρ, ‖f - hs.toLp s‖ < ε := by
  intro f ε hε
  let M : ℝ := ‖f‖
  let f₀ : α → ℝ := (Lp.aestronglyMeasurable f).mk f
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  let g : α → ℝ := fun x ↦ max (-M) (min M (f₀ x))
  have hg_meas : Measurable g := measurable_const.max (measurable_const.min hf₀_meas)
  have hg_bdd : ∀ x, |g x| ≤ M := fun x ↦ by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (neg_le_self (norm_nonneg f)) (min_le_left _ _)⟩
  have hfg : (f : α → ℝ) =ᵐ[ρ] g := by
    filter_upwards [(Lp.aestronglyMeasurable f).ae_eq_mk, ae_norm_le_Lp_norm f] with x hmk hx
    have habs : |f x| ≤ M := by rwa [← Real.norm_eq_abs]
    rw [abs_le] at habs
    dsimp only [g, f₀]
    rw [← hmk, min_eq_right habs.2, max_eq_right habs.1]
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨N, hN⟩ := exists_nat_ge (M / δ)
  let sFun : α → ℝ := fun x ↦ (Int.floor (g x / δ) : ℝ) * δ
  have hsFun_meas : Measurable sFun :=
    (measurable_from_top.comp (Int.measurable_floor.comp (hg_meas.div_const δ))).mul_const δ
  have hsFun_fin : (Set.range sFun).Finite := by
    have hsub : Set.range sFun ⊆
        ((Finset.Icc (-(N : ℤ) - 1) (N : ℤ)).image fun k : ℤ ↦ (k : ℝ) * δ : Set ℝ) := by
      rintro _ ⟨x, rfl⟩
      simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
      refine ⟨Int.floor (g x / δ), ⟨?_, ?_⟩, rfl⟩
      · have hM : M ≤ (N : ℝ) * δ := (div_le_iff₀ hδ).mp hN
        have h1 : -(N : ℝ) ≤ g x / δ :=
          (le_div_iff₀ hδ).mpr (by linarith [(abs_le.mp (hg_bdd x)).1])
        have h2 : (-(N : ℤ) - 1 : ℝ) < (Int.floor (g x / δ) : ℝ) := by
          have := Int.sub_one_lt_floor (g x / δ); push_cast; linarith
        exact_mod_cast h2.le
      · have hM : M ≤ (N : ℝ) * δ := (div_le_iff₀ hδ).mp hN
        have h1 : g x / δ ≤ (N : ℝ) :=
          (div_le_iff₀ hδ).mpr (by linarith [(abs_le.mp (hg_bdd x)).2])
        exact Int.floor_le_iff.mpr (by exact_mod_cast h1.trans_lt (lt_add_one (N : ℝ)))
    exact (Finset.finite_toSet _).subset hsub
  let s : SimpleFunc α ℝ :=
    SimpleFunc.mk sFun (fun r ↦ hsFun_meas (measurableSet_singleton r)) hsFun_fin
  have hdiff : ∀ x, ‖g x - s x‖ ≤ δ := fun x ↦ by
    simp only [s, SimpleFunc.apply_mk, sFun, Real.norm_eq_abs]
    have h1 : (Int.floor (g x / δ) : ℝ) ≤ g x / δ := Int.floor_le _
    have h2 : g x / δ < (Int.floor (g x / δ) : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]
    constructor <;> nlinarith [(le_div_iff₀ hδ).mp h1, (div_lt_iff₀ hδ).mp h2]
  have hs_mem : MemLp s ∞ ρ := by
    refine memLp_top_of_bound s.aestronglyMeasurable (M + δ) (ae_of_all _ fun x ↦ ?_)
    calc ‖s x‖ = ‖g x - (g x - s x)‖ := by ring_nf
      _ ≤ ‖g x‖ + ‖g x - s x‖ := norm_sub_le _ _
      _ ≤ M + δ := add_le_add (by simpa [Real.norm_eq_abs] using hg_bdd x) (hdiff x)
  refine ⟨s, hs_mem, ?_⟩
  have hnorm_le : ‖f - hs_mem.toLp s‖ ≤ δ := by
    rw [Lp.norm_def]
    have hae : (fun x ↦ ‖((f - hs_mem.toLp s : Lp ℝ ∞ ρ) : α → ℝ) x‖ₑ) ≤ᵐ[ρ]
        fun _ ↦ ENNReal.ofReal δ := by
      filter_upwards [Lp.coeFn_sub f (hs_mem.toLp s), hfg, MemLp.coeFn_toLp hs_mem]
        with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2, Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hdiff x)
    have heLp : eLpNorm (f - hs_mem.toLp s) ∞ ρ ≤ ENNReal.ofReal δ := by
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _), eLpNormEssSup_eq_essSup_eNorm]
      exact essSup_le_of_ae_le _ hae
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq (ENNReal.toReal_ofReal hδ.le)
  exact hnorm_le.trans_lt (by dsimp only [δ]; linarith)

end SimpleFuncDensity

section CondExpAdjointNorms

variable {𝒴 : Type*} [MeasurableSpace 𝒴]

private lemma norm_indicatorConstLp_top {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsFiniteMeasure ρ] {A : Set α} (hA : MeasurableSet A) (hpos : 0 < ρ A) :
    ‖indicatorConstLp ∞ hA (measure_ne_top ρ A) (1 : ℝ)‖ = 1 := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _), eLpNormEssSup_eq_essSup_eNorm]
  have hcoe := indicatorConstLp_coeFn (p := ∞) (μ := ρ) (hs := hA)
    (hμs := measure_ne_top ρ A) (c := (1 : ℝ))
  have hle : essSup (fun x ↦ ‖(indicatorConstLp ∞ hA (measure_ne_top ρ A) (1 : ℝ)) x‖ₑ) ρ ≤ 1 := by
    refine essSup_le_of_ae_le _ (hcoe.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]
    by_cases h : x ∈ A <;> simp [h]
  have hge : 1 ≤ essSup (fun x ↦ ‖(indicatorConstLp ∞ hA (measure_ne_top ρ A) (1 : ℝ)) x‖ₑ) ρ := by
    by_contra hlt; push Not at hlt
    have hae : ∀ᵐ x ∂ρ, ‖(indicatorConstLp ∞ hA (measure_ne_top ρ A) (1 : ℝ)) x‖ₑ < 1 :=
      (ENNReal.ae_le_essSup _).mono fun _ hx ↦ hx.trans_lt hlt
    have hnull : ρ A = 0 := by
      refine measure_mono_null (t := {x | ¬((indicatorConstLp ∞ hA (measure_ne_top ρ A) (1 : ℝ)) x =
          A.indicator (fun _ ↦ (1 : ℝ)) x ∧
          ‖(indicatorConstLp ∞ hA (measure_ne_top ρ A) (1 : ℝ)) x‖ₑ < 1)}) ?_ (hcoe.and hae)
      intro x hx
      simp only [mem_ofPred_eq, not_and, not_lt]
      intro h1; rw [h1, indicator_of_mem hx]; simp
    exact hpos.ne' hnull
  rw [le_antisymm hle hge]; simp

private lemma norm_condExpAdj_indicatorConstLp (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {A : Set ℝ} (hA : MeasurableSet A) :
    ‖condExpAdj π (indicatorConstLp ∞ hA (measure_ne_top π.fst A) (1 : ℝ))‖ =
      (essSup (fun y ↦ condY π y A) π.snd).toReal := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _), eLpNormEssSup_eq_essSup_eNorm]
  congr 1
  refine essSup_congr_ae ?_
  filter_upwards [condExpAdj_indicatorConstLp π hA] with y hy
  rw [hy, Real.eNorm_eq_ofReal measureReal_nonneg, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma essSup_condY_le_one (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] (A : Set ℝ) :
    essSup (fun y ↦ condY π y A) π.snd ≤ 1 :=
  essSup_le_of_ae_le _ (ae_of_all _ fun _ ↦ prob_le_one)

/-- The infimum `ξ = inf_{μ(A) > 0} essSup_ν π_{Y=y}(A)` appearing in Proposition `\label{kkk}`. -/
noncomputable def condYEssSupInf (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] : ℝ :=
  sInf {r : ℝ | ∃ A : Set ℝ, MeasurableSet A ∧ 0 < π.fst A ∧
    r = (essSup (fun y ↦ condY π y A) π.snd).toReal}

lemma condYEssSupInf_def (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    condYEssSupInf π =
      sInf {r : ℝ | ∃ A : Set ℝ, MeasurableSet A ∧ 0 < π.fst A ∧
        r = (essSup (fun y ↦ condY π y A) π.snd).toReal} := by
  rw [condYEssSupInf]

private lemma condYEssSupInf_le (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {A : Set ℝ} (hA : MeasurableSet A) (hpos : 0 < π.fst A) :
    condYEssSupInf π ≤ (essSup (fun y ↦ condY π y A) π.snd).toReal :=
  csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact ENNReal.toReal_nonneg⟩ ⟨A, hA, hpos, rfl⟩

/-- Lower bound `(2ξ - 1) ‖s‖_{L∞(μ)} ≤ ‖T* s‖_{L∞(ν)}` on simple functions
(Proposition `\label{kkk}`). -/
theorem norm_condExpAdj_ge_of_simpleFunc (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (s : SimpleFunc ℝ ℝ) (hs : MemLp s ∞ π.fst) :
    (2 * condYEssSupInf π - 1) * ‖hs.toLp s‖ ≤ ‖condExpAdj π (hs.toLp s)‖ := by
  classical
  set f := hs.toLp s
  rcases eq_or_lt_of_le (norm_nonneg f) with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  set Spos : Finset ℝ := s.range.filter (fun c ↦ 0 < π.fst (s ⁻¹' {c}))
  have hnull_bad : π.fst {x | s x ∉ Spos} = 0 := by
    have hsub : {x | s x ∉ Spos} ⊆ ⋃ c ∈ (s.range.filter (fun c ↦ π.fst (s ⁻¹' {c}) = 0) : Set ℝ),
        s ⁻¹' {c} := by
      intro x hx
      simp only [mem_ofPred_eq, Spos, Finset.mem_filter, s.mem_range_self, true_and,
        not_lt, nonpos_iff_eq_zero] at hx
      exact mem_biUnion (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨s.mem_range_self x, hx⟩)) rfl
    refine measure_mono_null hsub ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr ?_)
    intro c hc
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2
  have hae_Spos : ∀ᵐ x ∂π.fst, s x ∈ Spos := by rw [ae_iff]; exact hnull_bad
  have hSpos_ne : Spos.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : π.fst univ = 0 := by rw [← hnull_bad]; congr 1; ext x; simp [hemp]
    simp at hzero
  obtain ⟨c₀, hc₀_mem, hc₀_max⟩ := Spos.exists_max_image (fun c ↦ ‖c‖) hSpos_ne
  set A₀ : Set ℝ := s ⁻¹' {c₀}
  have hA₀_meas : MeasurableSet A₀ := s.measurableSet_fiber c₀
  have hA₀_pos : 0 < π.fst A₀ := (Finset.mem_filter.mp hc₀_mem).2
  have hae_le_c₀ : ∀ᵐ x ∂π.fst, ‖s x‖ ≤ ‖c₀‖ := hae_Spos.mono fun x hx ↦ hc₀_max (s x) hx
  have hf_eq : ‖f‖ = ‖c₀‖ := by
    apply le_antisymm
    · rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f),
        eLpNormEssSup_eq_essSup_eNorm]
      have hae : (fun x ↦ ‖f x‖ₑ) ≤ᵐ[π.fst] fun _ ↦ ENNReal.ofReal ‖c₀‖ := by
        filter_upwards [MemLp.coeFn_toLp hs, hae_le_c₀] with x hx hle
        rw [hx, Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal hle
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (essSup_le_of_ae_le _ hae)).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg _))
    · by_contra hlt; push Not at hlt
      have hnull : π.fst A₀ = 0 := by
        refine measure_mono_null (t := {x | ¬(f x = s x ∧ ‖f x‖ ≤ ‖f‖)}) ?_
          ((MemLp.coeFn_toLp hs).and (ae_norm_le_Lp_norm f))
        intro x hx; simp only [mem_ofPred_eq, not_and, not_le]
        intro h1; have hsx : s x = c₀ := hx; rw [h1, hsx]; exact hlt
      exact hA₀_pos.ne' hnull
  have hae_y : ∀ᵐ y ∂π.snd, (2 * (condY π y).real A₀ - 1) * ‖f‖ ≤ ‖condExpAdj π f‖ := by
    filter_upwards [condExpAdj_ae_apply π f, ae_condY_ae_of_ae_fst π (MemLp.coeFn_toLp hs),
      ae_condY_ae_of_ae_fst π hae_le_c₀, ae_norm_le_Lp_norm (condExpAdj π f)]
      with y hTy hfs hle hnorm
    have hsplit : ∫ x, s x ∂condY π y =
        ∫ x in A₀, s x ∂condY π y + ∫ x in A₀ᶜ, s x ∂condY π y :=
      (integral_add_compl hA₀_meas s.integrable_of_isFiniteMeasure).symm
    have hA₀_int : ∫ x in A₀, s x ∂condY π y = (condY π y).real A₀ * c₀ := by
      rw [setIntegral_congr_fun hA₀_meas (fun _ hx ↦ hx), setIntegral_const, smul_eq_mul]
    have hcompl_le : ‖∫ x in A₀ᶜ, s x ∂condY π y‖ ≤ (1 - (condY π y).real A₀) * ‖c₀‖ := by
      have h1 := norm_integral_le_of_norm_le_const (μ := (condY π y).restrict A₀ᶜ)
        (ae_restrict_of_ae hle)
      have hmr : ((condY π y).restrict A₀ᶜ).real univ = 1 - (condY π y).real A₀ := by
        rw [Measure.real, Measure.restrict_apply_univ, prob_compl_eq_one_sub hA₀_meas,
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
        rfl
      rwa [hmr, mul_comm] at h1
    have hlow : (2 * (condY π y).real A₀ - 1) * ‖c₀‖ ≤ ‖∫ x, s x ∂condY π y‖ := by
      rw [hsplit, hA₀_int]
      have htri := norm_sub_norm_le ((condY π y).real A₀ * c₀) (-∫ x in A₀ᶜ, s x ∂condY π y)
      rw [sub_neg_eq_add, norm_neg, norm_mul, Real.norm_of_nonneg measureReal_nonneg] at htri
      linarith
    have heq_int : condExpAdj π f y = ∫ x, s x ∂condY π y := by rw [hTy, integral_congr_ae hfs]
    rw [hf_eq]; linarith [heq_int ▸ hnorm]
  let B : ℝ := (‖condExpAdj π f‖ / ‖f‖ + 1) / 2
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hae_cond : ∀ᵐ y ∂π.snd, condY π y A₀ ≤ ENNReal.ofReal B := by
    filter_upwards [hae_y] with y hy
    have hreal : (condY π y).real A₀ ≤ B := by
      have h1 : 2 * (condY π y).real A₀ - 1 ≤ ‖condExpAdj π f‖ / ‖f‖ := (le_div_iff₀ hpos).mpr hy
      dsimp only [B]; linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hess : (essSup (fun y ↦ condY π y A₀) π.snd).toReal ≤ B :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (essSup_le_of_ae_le _ hae_cond)).trans_eq
      (ENNReal.toReal_ofReal hB_nn)
  have hξ : condYEssSupInf π ≤ B := (condYEssSupInf_le π hA₀_meas hA₀_pos).trans hess
  exact (le_div_iff₀ hpos).mp (by dsimp only [B] at hξ; linarith)

private lemma norm_condExpAdj_ge_of_simpleFunc_imp (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (s : SimpleFunc ℝ ℝ) (hs : MemLp s ∞ π.fst),
      c * ‖hs.toLp s‖ ≤ ‖condExpAdj π (hs.toLp s)‖)
    (f : Lp ℝ ∞ π.fst) :
    c * ‖f‖ ≤ ‖condExpAdj π f‖ := by
  by_contra hlt; push Not at hlt
  let gap : ℝ := c * ‖f‖ - ‖condExpAdj π f‖
  have hgap : 0 < gap := sub_pos.mpr hlt
  let ε : ℝ := gap / (2 * (c + 1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨s, hs, hdist⟩ := dense_simpleFunc_Linfty π.fst f hε
  have h1 : ‖f‖ ≤ ‖hs.toLp s‖ + ‖f - hs.toLp s‖ := by
    calc ‖f‖ = ‖hs.toLp s + (f - hs.toLp s)‖ := by rw [add_sub_cancel]
      _ ≤ ‖hs.toLp s‖ + ‖f - hs.toLp s‖ := norm_add_le _ _
  have h2 : ‖condExpAdj π (hs.toLp s)‖ ≤ ‖condExpAdj π f‖ + ‖f - hs.toLp s‖ := by
    calc ‖condExpAdj π (hs.toLp s)‖
        = ‖condExpAdj π f - condExpAdj π (f - hs.toLp s)‖ := by rw [← map_sub, sub_sub_cancel]
      _ ≤ ‖condExpAdj π f‖ + ‖condExpAdj π (f - hs.toLp s)‖ := norm_sub_le _ _
      _ ≤ ‖condExpAdj π f‖ + ‖f - hs.toLp s‖ := add_le_add_right (norm_condExpAdj_le π _) _
  have h3 : c * ‖f‖ ≤ ‖condExpAdj π f‖ + (c + 1) * ‖f - hs.toLp s‖ := by
    have := h s hs; nlinarith
  have h4 : (c + 1) * ‖f - hs.toLp s‖ < gap / 2 := by
    have hmul : (c + 1) * ‖f - hs.toLp s‖ < (c + 1) * ε := by gcongr
    have hsimp : (c + 1) * ε = gap / 2 := by dsimp only [ε]; field_simp
    linarith
  dsimp only [gap] at h4; linarith

/-- Lower bound `(2ξ - 1) ‖f‖_{L∞(μ)} ≤ ‖T* f‖_{L∞(ν)}` for all `f ∈ L∞(μ)`
(Proposition `\label{kkk}`). -/
theorem norm_condExpAdj_ge_two_mul_sub_one (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (f : Lp ℝ ∞ π.fst) :
    (2 * condYEssSupInf π - 1) * ‖f‖ ≤ ‖condExpAdj π f‖ := by
  by_cases hc : 0 ≤ 2 * condYEssSupInf π - 1
  · exact norm_condExpAdj_ge_of_simpleFunc_imp π hc (norm_condExpAdj_ge_of_simpleFunc π) f
  · push Not at hc
    exact (mul_nonpos_of_nonpos_of_nonneg hc.le (norm_nonneg f)).trans (norm_nonneg _)

/-- Part `(i) ⇒ (ii)` of Proposition `\label{corball}`. -/
theorem corball_i_imp_ii (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    (∀ A : Set ℝ, MeasurableSet A → 0 < π.fst A → 0 < π.snd {y | condY π y A = 1}) →
    (∀ A : Set ℝ, MeasurableSet A → 0 < π.fst A → essSup (fun y ↦ condY π y A) π.snd = 1) := by
  intro h A hA hpos
  refine le_antisymm (essSup_condY_le_one π A) ?_
  by_contra hlt; push Not at hlt
  have hae : ∀ᵐ y ∂π.snd, condY π y A < 1 :=
    (ENNReal.ae_le_essSup _).mono fun _ hy ↦ hy.trans_lt hlt
  have hnull : π.snd {y | condY π y A = 1} = 0 := by
    refine measure_mono_null (t := {y | ¬(condY π y A < 1)}) ?_ hae
    intro y hy; simp only [mem_ofPred_eq] at hy ⊢; rw [hy]; exact lt_irrefl 1
  exact (h A hA hpos).ne' hnull

/-- Equivalence `(ii) ⇔ (iv)` in Proposition `\label{corball}`: `essSup_ν π_{Y=y}(A) = 1` for all
positive-measure Borel sets iff `T*` is an isometry on `L∞(μ)`. -/
theorem corball_ii_iff_isometry (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    (∀ A : Set ℝ, MeasurableSet A → 0 < π.fst A → essSup (fun y ↦ condY π y A) π.snd = 1) ↔
      (∀ f : Lp ℝ ∞ π.fst, ‖condExpAdj π f‖ = ‖f‖) := by
  constructor
  · intro h f
    have hξ : condYEssSupInf π = 1 := by
      have hset : {r : ℝ | ∃ A : Set ℝ, MeasurableSet A ∧ 0 < π.fst A ∧
          r = (essSup (fun y ↦ condY π y A) π.snd).toReal} = {1} := by
        ext r; simp only [mem_ofPred_eq, mem_singleton_iff]
        constructor
        · rintro ⟨A, hA, hpos, rfl⟩; rw [h A hA hpos, ENNReal.toReal_one]
        · rintro rfl
          exact ⟨univ, MeasurableSet.univ, by simp,
            by rw [h univ MeasurableSet.univ (by simp), ENNReal.toReal_one]⟩
      rw [condYEssSupInf_def, hset, csInf_singleton]
    refine le_antisymm (norm_condExpAdj_le π f) ?_
    have hge := norm_condExpAdj_ge_two_mul_sub_one π f
    rw [hξ] at hge; linarith
  · intro h A hA hpos
    have hnorm := h (indicatorConstLp ∞ hA (measure_ne_top π.fst A) (1 : ℝ))
    rw [norm_condExpAdj_indicatorConstLp π hA, norm_indicatorConstLp_top hA hpos] at hnorm
    exact (ENNReal.toReal_eq_one_iff _).mp hnorm

end CondExpAdjointNorms

section CondExpDualityAndBalls

variable {𝒴 : Type*} [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]

private lemma lp_smul_nonneg {α : Type*} [MeasurableSpace α] {ρ : Measure α} {c : ℝ} (hc : 0 ≤ c)
    {g : Lp ℝ 1 ρ} (hg : 0 ≤ g) : 0 ≤ c • g := by
  rw [← Lp.coeFn_le]
  filter_upwards [Lp.coeFn_smul c g, (Lp.coeFn_le 0 g).mpr hg, Lp.coeFn_zero ℝ 1 ρ]
    with x h1 h2 h0
  rw [h0] at h2 ⊢; rw [h1]; exact mul_nonneg hc h2

/-- Duality pairing identity `∫ f (T g) dμ = ∫ g (T* f) dν` (Proposition `\label{proposition14}`).
-/
theorem integral_mul_condExpOp_eq_integral_mul_condExpAdj (π : Measure (ℝ × 𝒴))
    [IsProbabilityMeasure π] (f : Lp ℝ ∞ π.fst) (g : Lp ℝ 1 π.snd) :
    ∫ x, f x * condExpOp π g x ∂π.fst = ∫ y, g y * condExpAdj π f y ∂π.snd := by
  have hg_int : Integrable (fun p : ℝ × 𝒴 ↦ g p.2) π :=
    (L1.integrable_coeFn g).comp_measurable measurable_snd
  have hf_meas : AEStronglyMeasurable (fun p : ℝ × 𝒴 ↦ f p.1) π :=
    (Lp.aestronglyMeasurable f).comp_measurable measurable_fst
  have hprod_int : Integrable (fun p : ℝ × 𝒴 ↦ f p.1 * g p.2) π := by
    refine (hg_int.norm.const_mul ‖f‖).mono' (hf_meas.mul hg_int.aestronglyMeasurable) ?_
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (ae_norm_le_Lp_norm f)] with p hp
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  have hlhs : ∫ x, f x * condExpOp π g x ∂π.fst =
      ∫ x, ∫ y, f x * g y ∂condX π x ∂π.fst := by
    refine integral_congr_ae ?_
    filter_upwards [condExpOp_ae_apply π g] with x hx; rw [hx, integral_const_mul]
  have hrhs : ∫ y, g y * condExpAdj π f y ∂π.snd =
      ∫ y, ∫ x, f x * g y ∂condY π y ∂π.snd := by
    refine integral_congr_ae ?_
    filter_upwards [condExpAdj_ae_apply π f] with y hy
    rw [hy, ← integral_const_mul]; congr 1; ext x; ring
  rw [hlhs, hrhs, integral_condX_eq_integral_condY π hprod_int]

/-- Under the isometric identification `L∞ ≃ₗᵢ (L¹)*`, `condExpAdj π` equals the Banach-space
adjoint `(condExpOp π).precomp ℝ` (Proposition `\label{proposition14}`). -/
theorem dualOneEquiv_condExpAdj (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (f : Lp ℝ ∞ π.fst) :
    Lp.dualOneEquiv ℝ π.snd (condExpAdj π f) =
      (condExpOp π).precomp ℝ (Lp.dualOneEquiv ℝ π.fst f) := by
  ext g
  change Lp.dualOneEquiv ℝ π.snd (condExpAdj π f) g =
    Lp.dualOneEquiv ℝ π.fst f (condExpOp π g)
  rw [Lp.coe_dualOneEquiv, Lp.coe_dualOneEquiv, Lp.toDual_apply, Lp.toDual_apply]
  calc ∫ y, condExpAdj π f y * g y ∂π.snd
      = ∫ y, g y * condExpAdj π f y ∂π.snd := by congr 1; ext y; ring
    _ = ∫ x, f x * condExpOp π g x ∂π.fst :=
        (integral_mul_condExpOp_eq_integral_mul_condExpAdj π f g).symm

/-- Equivalence of surjectivity of `T`, lower bound on `T*` on `L∞(μ)`, and lower bound on `T*`
on simple functions (Theorem `\label{corollary2}`). -/
theorem surjective_condExpOp_tfae (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    List.TFAE [
      Function.Surjective (condExpOp π),
      ∃ δ : ℝ, 0 < δ ∧ ∀ f : Lp ℝ ∞ π.fst, δ * ‖f‖ ≤ ‖condExpAdj π f‖,
      ∃ δ : ℝ, 0 < δ ∧ ∀ (s : SimpleFunc ℝ ℝ) (hs : MemLp s ∞ π.fst),
        δ * ‖hs.toLp s‖ ≤ ‖condExpAdj π (hs.toLp s)‖] := by
  tfae_have 1 ↔ 2 := by
    rw [surjective_iff_adjoint_bounded_below (condExpOp π)]
    constructor <;> rintro ⟨δ, hδ, h⟩ <;> refine ⟨δ, hδ, ?_⟩
    · intro f
      have hf := h (Lp.dualOneEquiv ℝ π.fst f)
      rw [← dualOneEquiv_condExpAdj π f] at hf; simpa using hf
    · intro φ
      set f := (Lp.dualOneEquiv ℝ π.fst).symm φ
      have hφ : Lp.dualOneEquiv ℝ π.fst f = φ := LinearIsometryEquiv.apply_symm_apply _ φ
      rw [← hφ, ← dualOneEquiv_condExpAdj π f]; simpa using h f
  tfae_have 2 → 3 := fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun s hs ↦ h (hs.toLp s)⟩
  tfae_have 3 → 2 := fun ⟨δ, hδ, h⟩ ↦
    ⟨δ, hδ, fun f ↦ norm_condExpAdj_ge_of_simpleFunc_imp π hδ.le h f⟩
  tfae_finish

/-- Remark after Theorem `\label{corollary2}`: if `T` is surjective, there exists `δ > 0` with
`essSup_ν π_{Y=y}(A) ≥ δ` for every Borel set `A` with `μ(A) > 0`. -/
theorem exists_pos_le_essSup_of_surjective_condExpOp (π : Measure (ℝ × 𝒴))
    [IsProbabilityMeasure π] :
    Function.Surjective (condExpOp π) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set ℝ, MeasurableSet A → 0 < π.fst A →
        ENNReal.ofReal δ ≤ essSup (fun y ↦ condY π y A) π.snd := by
  intro hsurj
  obtain ⟨δ, hδ, h⟩ := ((surjective_condExpOp_tfae π).out 1 2).mp hsurj
  refine ⟨δ, hδ, fun A hA hpos ↦ ?_⟩
  have h1 := h (indicatorConstLp ∞ hA (measure_ne_top π.fst A) (1 : ℝ))
  rw [norm_indicatorConstLp_top hA hpos, mul_one, norm_condExpAdj_indicatorConstLp π hA] at h1
  have hne_top : essSup (fun y ↦ condY π y A) π.snd ≠ ⊤ :=
    ((essSup_condY_le_one π A).trans_lt ENNReal.one_lt_top).ne
  rw [← ENNReal.ofReal_toReal hne_top]
  exact ENNReal.ofReal_le_ofReal h1

/-- Remark after Theorem `\label{corollary2}`: if `T` is surjective, there exists `δ' > 0` with
`ν({y | π_{Y=y}(A) > δ'}) > 0` for every Borel set `A` with `μ(A) > 0`. -/
theorem exists_pos_snd_gt_pos_of_surjective_condExpOp (π : Measure (ℝ × 𝒴))
    [IsProbabilityMeasure π] :
    Function.Surjective (condExpOp π) →
      ∃ δ' : ℝ, 0 < δ' ∧ ∀ A : Set ℝ, MeasurableSet A → 0 < π.fst A →
        0 < π.snd {y | ENNReal.ofReal δ' < condY π y A} := by
  intro hsurj
  obtain ⟨δ, hδ, h⟩ := exists_pos_le_essSup_of_surjective_condExpOp π hsurj
  refine ⟨δ / 2, half_pos hδ, fun A hA hpos ↦ ?_⟩
  by_contra h0; push Not at h0
  have hae : ∀ᵐ y ∂π.snd, condY π y A ≤ ENNReal.ofReal (δ / 2) := by
    rw [ae_iff]; simpa only [not_le] using nonpos_iff_eq_zero.mp h0
  have hlt : ENNReal.ofReal (δ / 2) < ENNReal.ofReal δ :=
    (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (half_lt_self hδ)
  exact not_lt_of_ge ((h A hA hpos).trans (essSup_le_of_ae_le _ hae)) hlt

/-- Proposition `\label{kkk}`: if `ξ > 1/2`, then `(R)` holds. -/
theorem hasRep_of_condYEssSupInf_gt_half (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (h : 1 / 2 < condYEssSupInf π) : HasRep π := by
  rw [hasRep_iff_surjective_condExpOp]
  refine ((surjective_condExpOp_tfae π).out 1 2).mpr ?_
  exact ⟨2 * condYEssSupInf π - 1, by linarith, norm_condExpAdj_ge_two_mul_sub_one π⟩

/-- Unlabelled proposition (Section 3): equivalence of `(R_+)`, existence of norm-preserving
preimages under `T`, and `T(closedBall 0 1) = closedBall 0 1`. -/
theorem hasRepPlus_tfae_closedBall (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    List.TFAE [
      HasRepPlus π,
      ∀ f : Lp ℝ 1 π.fst, ∃ g : Lp ℝ 1 π.snd, condExpOp π g = f ∧ ‖g‖ = ‖f‖,
      condExpOp π '' Metric.closedBall 0 1 = Metric.closedBall 0 1] := by
  tfae_have 1 → 2 := by
    intro hR f
    rw [hasRepPlus_iff_condExpOp] at hR
    have hpos_int : Integrable (fun x ↦ max (f x) 0) π.fst := (L1.integrable_coeFn f).pos_part
    have hneg_int : Integrable (fun x ↦ max (-f x) 0) π.fst := (L1.integrable_coeFn f).neg.pos_part
    set fPos : Lp ℝ 1 π.fst := hpos_int.toL1 (fun x ↦ max (f x) 0)
    set fNeg : Lp ℝ 1 π.fst := hneg_int.toL1 (fun x ↦ max (-f x) 0)
    have hfPos_nn : 0 ≤ fPos := by
      rw [← Lp.coeFn_le]
      filter_upwards [Integrable.coeFn_toL1 hpos_int, Lp.coeFn_zero ℝ 1 π.fst] with x hx h0
      rw [h0, hx]; exact le_max_right _ _
    have hfNeg_nn : 0 ≤ fNeg := by
      rw [← Lp.coeFn_le]
      filter_upwards [Integrable.coeFn_toL1 hneg_int, Lp.coeFn_zero ℝ 1 π.fst] with x hx h0
      rw [h0, hx]; exact le_max_right _ _
    have hf_eq : f = fPos - fNeg := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub fPos fNeg, Integrable.coeFn_toL1 hpos_int,
        Integrable.coeFn_toL1 hneg_int] with x hsub hp hn
      rw [hsub, Pi.sub_apply, hp, hn]
      rcases le_total 0 (f x) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    have hnorm_split : ‖f‖ = ‖fPos‖ + ‖fNeg‖ := by
      rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm,
        ← integral_add (L1.integrable_coeFn fPos).norm (L1.integrable_coeFn fNeg).norm]
      refine integral_congr_ae ?_
      filter_upwards [Integrable.coeFn_toL1 hpos_int, Integrable.coeFn_toL1 hneg_int] with x hp hn
      rw [hp, hn, Real.norm_eq_abs, Real.norm_of_nonneg (le_max_right _ _),
        Real.norm_of_nonneg (le_max_right _ _)]
      rcases le_total 0 (f x) with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]
    obtain ⟨g₁, hg₁_nn, hg₁⟩ := hR fPos hfPos_nn
    obtain ⟨g₂, hg₂_nn, hg₂⟩ := hR fNeg hfNeg_nn
    refine ⟨g₁ - g₂, by rw [map_sub, hg₁, hg₂, ← hf_eq], le_antisymm ?_ ?_⟩
    · calc ‖g₁ - g₂‖ ≤ ‖g₁‖ + ‖g₂‖ := norm_sub_le _ _
        _ = ‖condExpOp π g₁‖ + ‖condExpOp π g₂‖ := by
          rw [norm_condExpOp_eq_of_nonneg π hg₁_nn, norm_condExpOp_eq_of_nonneg π hg₂_nn]
        _ = ‖f‖ := by rw [hg₁, hg₂, ← hnorm_split]
    · calc ‖f‖ = ‖condExpOp π (g₁ - g₂)‖ := by rw [map_sub, hg₁, hg₂, ← hf_eq]
        _ ≤ ‖g₁ - g₂‖ := norm_condExpOp_le π _
  tfae_have 2 → 3 := by
    intro h
    refine subset_antisymm ?_ fun f hf ↦ ?_
    · rintro _ ⟨g, hg, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right] at hg ⊢
      exact (norm_condExpOp_le π g).trans hg
    · obtain ⟨g, hTg, hgn⟩ := h f
      exact ⟨g, by simpa [Metric.mem_closedBall, dist_zero_right, hgn] using hf, hTg⟩
  tfae_have 3 → 1 := by
    intro hball; rw [hasRepPlus_iff_condExpOp]; intro f hf0
    rcases eq_or_ne f 0 with rfl | hfne
    · exact ⟨0, le_rfl, map_zero _⟩
    have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hfne
    set f' : Lp ℝ 1 π.fst := ‖f‖⁻¹ • f
    have hf'_norm : ‖f'‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfn.le), inv_mul_cancel₀ hfn.ne']
    have hf'_mem : f' ∈ Metric.closedBall (0 : Lp ℝ 1 π.fst) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, hf'_norm]
    rw [← hball] at hf'_mem
    obtain ⟨g', hg'_mem, hg'⟩ := hf'_mem
    simp only [Metric.mem_closedBall, dist_zero_right] at hg'_mem
    have hg'_norm : ‖g'‖ = 1 :=
      le_antisymm hg'_mem (by rw [← hf'_norm, ← hg']; exact norm_condExpOp_le π g')
    have hf'_nn : 0 ≤ f' := lp_smul_nonneg (inv_nonneg.mpr hfn.le) hf0
    have hint_g' : ∫ y, g' y ∂π.snd = 1 := by
      rw [← integral_condExpOp π g', hg']
      have h1 : ‖f'‖ = ∫ x, f' x ∂π.fst := by
        rw [L1.norm_eq_integral_norm]; refine integral_congr_ae ?_
        filter_upwards [(Lp.coeFn_le 0 f').mpr hf'_nn, Lp.coeFn_zero ℝ 1 π.fst] with x hx h0
        rw [h0] at hx; exact Real.norm_of_nonneg hx
      linarith
    have hint_abs : ∫ y, |g' y| ∂π.snd = 1 := by
      rw [← hg'_norm, L1.norm_eq_integral_norm]
      exact integral_congr_ae (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).symm)
    have hint_diff : ∫ y, (|g' y| - g' y) ∂π.snd = 0 := by
      rw [integral_sub (L1.integrable_coeFn g').abs (L1.integrable_coeFn g'), hint_abs, hint_g',
        sub_self]
    have hae_zero : (fun y ↦ |g' y| - g' y) =ᵐ[π.snd] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun y ↦ sub_nonneg.mpr (le_abs_self _))
        ((L1.integrable_coeFn g').abs.sub (L1.integrable_coeFn g'))).mp hint_diff
    have hg'_nn : 0 ≤ g' := by
      rw [← Lp.coeFn_le]
      filter_upwards [hae_zero, Lp.coeFn_zero ℝ 1 π.snd] with y hy h0
      rw [h0]; have hsub : |g' y| - g' y = 0 := hy; linarith [abs_nonneg (g' y)]
    refine ⟨‖f‖ • g', lp_smul_nonneg hfn.le hg'_nn, ?_⟩
    rw [map_smul, hg', smul_smul, mul_inv_cancel₀ hfn.ne', one_smul]
  tfae_finish

/-- Equivalence `(iv) ⇔ (iii)` in Proposition `\label{corball}`: `T*` is an isometry on `L∞(μ)`
if and only if `T(ball 0 1) = ball 0 1`. -/
theorem corball_isometry_iff_iii (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    (∀ f : Lp ℝ ∞ π.fst, ‖condExpAdj π f‖ = ‖f‖) ↔
      condExpOp π '' Metric.ball 0 1 = Metric.ball 0 1 := by
  constructor
  · intro hiso
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨g, hg, rfl⟩
      simp only [Metric.mem_ball, dist_zero_right] at hg ⊢
      exact (norm_condExpOp_le π g).trans_lt hg
    · refine ball_subset_image_ball_of_adjoint_bounded_below (condExpOp π) one_pos fun φ ↦ ?_
      set f := (Lp.dualOneEquiv ℝ π.fst).symm φ
      have hφ : Lp.dualOneEquiv ℝ π.fst f = φ := LinearIsometryEquiv.apply_symm_apply _ φ
      rw [one_mul, ← hφ, ← dualOneEquiv_condExpAdj π f]; simp [hiso f]
  · intro hball f
    refine le_antisymm (norm_condExpAdj_le π f) ?_
    set φ : StrongDual ℝ (Lp ℝ 1 π.fst) := Lp.dualOneEquiv ℝ π.fst f
    have hφ_norm : ‖φ‖ = ‖f‖ := LinearIsometryEquiv.norm_map _ f
    have hadj_norm : ‖(condExpOp π).precomp ℝ φ‖ = ‖condExpAdj π f‖ := by
      rw [← dualOneEquiv_condExpAdj π f]; exact LinearIsometryEquiv.norm_map _ _
    rw [← hφ_norm, ← hadj_norm]
    refine ContinuousLinearMap.opNorm_le_bound φ (norm_nonneg _) fun h ↦ ?_
    rcases eq_or_ne h 0 with rfl | hne
    · simp
    have hhn : 0 < ‖h‖ := norm_pos_iff.mpr hne
    by_contra hlt; push Not at hlt
    have hφh : 0 < ‖φ h‖ := lt_of_le_of_lt (by positivity) hlt
    have hratio_lt : ‖(condExpOp π).precomp ℝ φ‖ * ‖h‖ / ‖φ h‖ < 1 := (div_lt_one hφh).mpr hlt
    have hratio_nn : 0 ≤ ‖(condExpOp π).precomp ℝ φ‖ * ‖h‖ / ‖φ h‖ := by positivity
    let r : ℝ := (1 + ‖(condExpOp π).precomp ℝ φ‖ * ‖h‖ / ‖φ h‖) / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    have hr_lt : r < 1 := by dsimp only [r]; linarith
    have hr_gt : ‖(condExpOp π).precomp ℝ φ‖ * ‖h‖ / ‖φ h‖ < r := by dsimp only [r]; linarith
    set hr : Lp ℝ 1 π.fst := (r / ‖h‖) • h
    have hhr_mem : hr ∈ Metric.ball (0 : Lp ℝ 1 π.fst) 1 := by
      simp only [Metric.mem_ball, dist_zero_right, hr, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr_pos.le hhn.le)]
      rwa [div_mul_cancel₀ _ hhn.ne']
    rw [← hball] at hhr_mem
    obtain ⟨g, hg_mem, hg⟩ := hhr_mem
    simp only [Metric.mem_ball, dist_zero_right] at hg_mem
    have h1 : ‖φ hr‖ ≤ ‖(condExpOp π).precomp ℝ φ‖ := by
      calc ‖φ hr‖ = ‖((condExpOp π).precomp ℝ φ) g‖ := by rw [← hg]; rfl
        _ ≤ ‖(condExpOp π).precomp ℝ φ‖ * ‖g‖ := ((condExpOp π).precomp ℝ φ).le_opNorm g
        _ ≤ ‖(condExpOp π).precomp ℝ φ‖ * 1 :=
            mul_le_mul_of_nonneg_left hg_mem.le (norm_nonneg _)
        _ = ‖(condExpOp π).precomp ℝ φ‖ := mul_one _
    have h2 : ‖φ hr‖ = r / ‖h‖ * ‖φ h‖ := by
      simp only [hr, map_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hhn.le)]
    rw [h2, div_mul_eq_mul_div, div_le_iff₀ hhn] at h1
    linarith [(le_div_iff₀ hφh).mpr h1]

/-- Equivalence `(ii) ⇔ (iii)` in Proposition `\label{corball}`. -/
theorem corball_ii_iff_iii (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    (∀ A : Set ℝ, MeasurableSet A → 0 < π.fst A → essSup (fun y ↦ condY π y A) π.snd = 1) ↔
      condExpOp π '' Metric.ball 0 1 = Metric.ball 0 1 :=
  (corball_ii_iff_isometry π).trans (corball_isometry_iff_iii π)

/-- Remark before Proposition `\label{corball}`: `T(ball 0 1) = ball 0 1` implies `(R)`. -/
theorem hasRep_of_image_ball_eq_ball (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    condExpOp π '' Metric.ball 0 1 = Metric.ball 0 1 → HasRep π := by
  intro hball; rw [hasRep_iff_surjective_condExpOp]; intro f
  set c : ℝ := ‖f‖ + 1
  have hc : 0 < c := by positivity
  have hmem : c⁻¹ • f ∈ Metric.ball (0 : Lp ℝ 1 π.fst) 1 := by
    simp only [Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    rw [inv_mul_lt_iff₀ hc, mul_one]; linarith
  rw [← hball] at hmem
  obtain ⟨g, _, hg⟩ := hmem
  exact ⟨c • g, by rw [map_smul, hg, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]⟩

/-- Remark after the closed-ball proposition: if `T(ball 0 1) = ball 0 1` and
`T(closedBall 0 1)` is closed, then `(R_+)` holds. -/
theorem hasRepPlus_of_image_ball_eq_ball_of_isClosed (π : Measure (ℝ × 𝒴))
    [IsProbabilityMeasure π] :
    condExpOp π '' Metric.ball 0 1 = Metric.ball 0 1 →
      IsClosed (condExpOp π '' Metric.closedBall 0 1) → HasRepPlus π := by
  intro hball hclosed
  refine ((hasRepPlus_tfae_closedBall π).out 1 3).mpr (subset_antisymm ?_ ?_)
  · rintro _ ⟨g, hg, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hg ⊢
    exact (norm_condExpOp_le π g).trans hg
  · have hsub : Metric.ball (0 : Lp ℝ 1 π.fst) 1 ⊆ condExpOp π '' Metric.closedBall 0 1 := by
      rw [← hball]; exact image_mono Metric.ball_subset_closedBall
    have hcl := closure_mono hsub
    rwa [hclosed.closure_eq, closure_ball (0 : Lp ℝ 1 π.fst) one_ne_zero] at hcl

/-- Unlabelled uniform-integrability obstruction proposition (Section 3): if `π_{Y=y}` restricted
to a non-atomic Borel set `A₀` with `μ(A₀) > 0` has uniformly integrable densities with respect to
`μ`, then `(R)` fails. -/
theorem not_hasRep_of_uniformIntegrable_densities (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {A₀ : Set ℝ} (hA₀_meas : MeasurableSet A₀) (hA₀_sub : A₀ ⊆ {x : ℝ | π.fst {x} = 0})
    (hA₀_pos : 0 < π.fst A₀) {f : 𝒴 → ℝ → ℝ} (hf_nn : ∀ y x, 0 ≤ f y x)
    (hf_ui : UniformIntegrable f 1 π.fst)
    (hf_dens : ∀ᵐ y ∂π.snd,
      (condY π y).restrict A₀ = π.fst.withDensity (fun x ↦ ENNReal.ofReal (f y x))) :
    ¬ HasRep π := by
  intro hRep
  obtain ⟨δ₀, hδ₀, hlow⟩ :=
    ((surjective_condExpOp_tfae π).out 1 2).mp ((hasRep_iff_surjective_condExpOp π).mp hRep)
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  obtain ⟨hf_meas, htail⟩ := (uniformIntegrable_iff le_rfl ENNReal.one_ne_top).mp hf_ui
  obtain ⟨C, hC⟩ := htail (ENNReal.ofReal (δ / 2)) (ENNReal.ofReal_pos.mpr (half_pos hδ))
  let ε : ℝ := δ / (2 * ((C : ℝ) + 1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hA₀_ne_top : π.fst A₀ ≠ ⊤ := measure_ne_top _ _
  have hA₀_ne_zero : π.fst A₀ ≠ 0 := hA₀_pos.ne'
  set ρ : Measure ℝ := (π.fst A₀)⁻¹ • π.fst.restrict A₀
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hA₀_ne_zero hA₀_ne_top⟩
  have hρ_noAtoms : NullSingletonClass ρ := ⟨fun x ↦ by
    simp only [ρ, smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x)]
    by_cases hx : x ∈ A₀
    · simp [measure_mono_null inter_subset_left (hA₀_sub hx)]
    · simp [singleton_inter_eq_empty.mpr hx]⟩
  have hcdf_cont : Continuous (cdf ρ) := Measure.continuous_cdf_of_noAtoms ρ
  have hmass_pos : 0 < (π.fst A₀).toReal := ENNReal.toReal_pos hA₀_ne_zero hA₀_ne_top
  let t : ℝ := min (1 / 2) (ε / (2 * (π.fst A₀).toReal))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_mul_lt : t * (π.fst A₀).toReal < ε := by
    have h1 : t ≤ ε / (2 * (π.fst A₀).toReal) := min_le_right _ _
    have h2 : t * (π.fst A₀).toReal ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_right h1 hmass_pos.le
      have hsimp : ε / (2 * (π.fst A₀).toReal) * (π.fst A₀).toReal = ε / 2 := by field_simp
      linarith
    linarith
  obtain ⟨z₁, hz₁⟩ := (tendsto_cdf_atBot (μ := ρ) |>.eventually (gt_mem_nhds ht_pos)).exists
  obtain ⟨z₂, hz₂⟩ := (tendsto_cdf_atTop (μ := ρ) |>.eventually (lt_mem_nhds ht_lt1)).exists
  have hz₁₂ : z₁ ≤ z₂ := by
    by_contra hlt; push Not at hlt; linarith [monotone_cdf ρ hlt.le]
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc hz₁₂ hcdf_cont.continuousOn ⟨hz₁.le, hz₂.le⟩
  set A : Set ℝ := Iic z ∩ A₀
  have hA_meas : MeasurableSet A := measurableSet_Iic.inter hA₀_meas
  have hA_real : (π.fst A).toReal = t * (π.fst A₀).toReal := by
    have hcdf_val : cdf ρ z = (π.fst A).toReal / (π.fst A₀).toReal := by
      rw [cdf_eq_real, Measure.real,
        show ρ (Iic z) = (π.fst A₀)⁻¹ * π.fst A by
          simp [ρ, Measure.restrict_apply measurableSet_Iic, A],
        ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
    rw [hcdf_val] at hz
    exact (div_eq_iff hmass_pos.ne').mp hz
  have hA_pos : 0 < π.fst A := by
    by_contra h0; push Not at h0
    rw [nonpos_iff_eq_zero.mp h0, ENNReal.toReal_zero] at hA_real
    linarith [mul_pos ht_pos hmass_pos]
  have hA_lt : π.fst A < ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hA_real]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr ht_mul_lt
  have hae_le : ∀ᵐ y ∂π.snd, condY π y A ≤ ENNReal.ofReal δ := by
    filter_upwards [hf_dens] with y hy
    have hcond : condY π y A = ∫⁻ x in A, ENNReal.ofReal (f y x) ∂π.fst := by
      have h1 : condY π y A = (condY π y).restrict A₀ A := by
        rw [Measure.restrict_apply hA_meas, inter_eq_left.mpr inter_subset_right]
      rw [h1, hy, withDensity_apply _ hA_meas]
    rw [hcond]
    set Bset : Set ℝ := {x | C ≤ ‖f y x‖₊}
    have hpt : ∀ x, ENNReal.ofReal (f y x) ≤
        ‖Bset.indicator (f y) x‖ₑ + ENNReal.ofReal (C : ℝ) := fun x ↦ by
      by_cases hx : x ∈ Bset
      · simp only [indicator_of_mem hx, Real.eNorm_eq_ofReal (hf_nn y x)]; exact le_self_add
      · simp only [Bset, mem_ofPred_eq, not_le] at hx
        have hlt : f y x < (C : ℝ) := by
          have := NNReal.coe_lt_coe.mpr hx
          rwa [coe_nnNorm, Real.norm_of_nonneg (hf_nn y x)] at this
        exact (ENNReal.ofReal_le_ofReal hlt.le).trans le_add_self
    have hB_meas : AEStronglyMeasurable (Bset.indicator (f y)) π.fst := by
      let g : ℝ → ℝ := (hf_meas y).mk (f y)
      have hg_s : StronglyMeasurable g := (hf_meas y).stronglyMeasurable_mk
      have hBm : MeasurableSet {x | C ≤ ‖g x‖₊} :=
        measurableSet_le measurable_const hg_s.measurable.nnNorm
      refine (hg_s.indicator hBm).aestronglyMeasurable.congr ?_
      filter_upwards [(hf_meas y).ae_eq_mk] with x hx
      by_cases hc : C ≤ ‖g x‖₊
      · have hc' : x ∈ Bset := by simp only [Bset, mem_ofPred_eq]; rwa [hx]
        rw [indicator_of_mem hc, indicator_of_mem hc', hx]
      · have hc' : x ∉ Bset := by simp only [Bset, mem_ofPred_eq]; rwa [hx]
        rw [indicator_of_notMem hc, indicator_of_notMem hc']
    calc ∫⁻ x in A, ENNReal.ofReal (f y x) ∂π.fst
        ≤ ∫⁻ x in A, (‖Bset.indicator (f y) x‖ₑ + ENNReal.ofReal (C : ℝ)) ∂π.fst :=
          lintegral_mono hpt
      _ = ∫⁻ x in A, ‖Bset.indicator (f y) x‖ₑ ∂π.fst +
            ∫⁻ _ in A, ENNReal.ofReal (C : ℝ) ∂π.fst := lintegral_add_right _ measurable_const
      _ ≤ ∫⁻ x, ‖Bset.indicator (f y) x‖ₑ ∂π.fst + ENNReal.ofReal (C : ℝ) * π.fst A := by
          rw [setLIntegral_const]; gcongr; exact Measure.restrict_le_self
      _ = eLpNorm (Bset.indicator (f y)) 1 π.fst + ENNReal.ofReal (C : ℝ) * π.fst A := by
          rw [eLpNorm_one_eq_lintegral_eNorm hB_meas]
      _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (C : ℝ) * ENNReal.ofReal ε :=
          add_le_add (hC y) (mul_le_mul_right hA_lt.le _)
      _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
          gcongr
          rw [← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (C : ℝ) / ((C : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          have h2 : (C : ℝ) * ε = (δ / 2) * ((C : ℝ) / ((C : ℝ) + 1)) := by
            dsimp only [ε]; field_simp
          rw [h2]; exact mul_le_of_le_one_right (half_pos hδ).le h1
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]
  have hess : (essSup (fun y ↦ condY π y A) π.snd).toReal ≤ δ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (essSup_le_of_ae_le _ hae_le)).trans_eq
      (ENNReal.toReal_ofReal hδ.le)
  have hcontra := hlow (indicatorConstLp ∞ hA_meas (measure_ne_top π.fst A) (1 : ℝ))
  rw [norm_indicatorConstLp_top hA_meas hA_pos, mul_one,
    norm_condExpAdj_indicatorConstLp π hA_meas] at hcontra
  dsimp only [δ] at hess; linarith

end CondExpDualityAndBalls

end Papers.arxiv_2508_02416
