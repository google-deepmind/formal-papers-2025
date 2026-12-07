module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rotnitzky, Ezequiel Smucler, James
   M. Robins, "A note on the relation between one-step, outcome regression and IPW-type
   estimators of parameters with the mixed bias property", arXiv:2509.22452,
   https://arxiv.org/abs/2509.22452v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Semiparametric.CanonicalGradient.Basic
public import PaperLib.Statistics.Semiparametric.InfluenceFunction.Basic
public import PaperLib.Statistics.Semiparametric.TangentSpace.Nonparametric
public import Papers.arxiv_2509_22452.MixedBias

import PaperLib.Statistics.Semiparametric.CanonicalGradient.EfficientScore

/-!
# Joint Non-Vacuity Witness for the Mixed Bias Class

This module proves joint intended-domain non-vacuity of the mixed bias predicates
`Papers.arxiv_2509_22452.IsNonparametricModel`,
`Papers.arxiv_2509_22452.IsMixedBiasDecomposition`, and
`Papers.arxiv_2509_22452.HasMixedBiasProperty` on the strictly positive nonparametric probability
model over `Bool × Bool`, with non-constant nuisance families and a nonzero canonical influence
function.

## Main declarations

- `Papers.arxiv_2509_22452.posProbModelBoolProd`: strictly positive probability measures on
  `Bool × Bool`.
- `Papers.arxiv_2509_22452.isNonparametricModel_posProbModelBoolProd`: proof that
  `posProbModelBoolProd` is a nonparametric model (`IsNonparametricModel`).
- `Papers.arxiv_2509_22452.exists_nonparametric_isMixedBiasDecomposition_bool_prod`: explicit
  non-degenerate joint witness satisfying `IsNonparametricModel`, `IsMixedBiasDecomposition`,
  `HasMixedBiasProperty`, non-constant conditional nuisance `a P₀ true ≠ a P₀ false`, and
  `influenceFunction M χ P₀ ≠ 0`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2509_22452

/-- Strictly positive probability model on `Bool × Bool` consisting of all probability measures
charging every atom strictly positively. -/
def posProbModelBoolProd : Set (Measure (Bool × Bool)) :=
  {P : Measure (Bool × Bool) | IsProbabilityMeasure P ∧ ∀ o : Bool × Bool, P {o} ≠ 0}

private lemma ac_of_mem_posProbModelBoolProd {P Q : Measure (Bool × Bool)}
    (hQ : Q ∈ posProbModelBoolProd) : P ≪ Q := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
  have hs_empty : s = ∅ := by
    ext o
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ho
    exact hQ.2 o (measure_mono_null (Set.singleton_subset_iff.mpr ho) hs0)
  rw [hs_empty, measure_empty]

private lemma sqrt_one_add_sub_abs_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |√(1 + u) - 1 - u / 2| ≤ u ^ 2 := by
  have h1u : 1 / 2 ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have hsqrt_pos : 1 / 2 ≤ √(1 + u) := by
    calc (1 / 2 : ℝ) = √((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √(1 + u) := Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsq : √(1 + u) ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hne : √(1 + u) + 1 ≠ 0 := by linarith
  have hdiff : √(1 + u) - 1 = u / (√(1 + u) + 1) := by
    field_simp [hne]; linarith [hsq]
  have h_id : √(1 + u) - 1 - u / 2 = -(u ^ 2) / (2 * (√(1 + u) + 1) ^ 2) := by
    calc √(1 + u) - 1 - u / 2
        = u / (√(1 + u) + 1) - u / 2 := by rw [hdiff]
      _ = (-u * (√(1 + u) - 1)) / (2 * (√(1 + u) + 1)) := by field_simp [hne]; ring
      _ = (-u * (u / (√(1 + u) + 1))) / (2 * (√(1 + u) + 1)) := by rw [hdiff]
      _ = -(u ^ 2) / (2 * (√(1 + u) + 1) ^ 2) := by field_simp [hne]
  rw [h_id, abs_div, abs_neg, abs_of_nonneg (sq_nonneg u),
    abs_of_nonneg (by positivity : 0 ≤ 2 * (√(1 + u) + 1) ^ 2)]
  have hden2 : 1 ≤ 2 * (√(1 + u) + 1) ^ 2 := by nlinarith
  exact div_le_self (sq_nonneg u) hden2

/-- The strictly positive probability model `posProbModelBoolProd` on `Bool × Bool` is
nonparametric: at every positive probability measure $P$, every zero-mean function in $L^2(P)$ is
realized by a linear tilted path staying inside `posProbModelBoolProd`. -/
theorem isNonparametricModel_posProbModelBoolProd :
    IsNonparametricModel posProbModelBoolProd := by
  intro P hP _
  refine le_antisymm (MeasureTheory.semiparametricTangentSpace_le_zeroMeanL2 _ P) fun g hg ↦ ?_
  refine MeasureTheory.mem_semiparametricTangentSpace_of_mem_tangentSet ?_
  have hg_zero : ∫ o, g o ∂P = 0 := MeasureTheory.mem_zeroMeanL2_iff.mp hg
  let Mbound : ℝ := max (|g (true, true)|) (max (|g (true, false)|)
    (max (|g (false, true)|) (|g (false, false)|))) + 1
  have hM_pos : 0 < Mbound := by dsimp [Mbound]; positivity
  have hg_bdd : ∀ o : Bool × Bool, |g o| ≤ Mbound := fun o ↦ by
    have h0 : max (|g (true, true)|) (max (|g (true, false)|)
        (max (|g (false, true)|) (|g (false, false)|))) ≤ Mbound := by
      dsimp [Mbound]; linarith
    rcases o with ⟨z, y⟩
    cases z <;> cases y
    · exact (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))).trans h0
    · exact (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))).trans h0
    · exact (le_max_left _ _ |>.trans (le_max_right _ _)).trans h0
    · exact (le_max_left _ _).trans h0
  let δ : ℝ := (2 * Mbound)⁻¹
  have hδ_pos : 0 < δ := by positivity
  let ρ : ℝ → Bool × Bool → ℝ := fun t o ↦ if |t| ≤ δ then 1 + t * g o else 1
  let P_path : ℝ → Measure (Bool × Bool) := fun t ↦ P.withDensity fun o ↦ ENNReal.ofReal (ρ t o)
  have hρ_meas : ∀ t, Measurable (ρ t) := fun t ↦ measurable_of_finite _
  have hρ_ge : ∀ t o, |t| ≤ δ → 1 / 2 ≤ ρ t o := fun t o ht ↦ by
    have hρ_eq : ρ t o = 1 + t * g o := by simp [ρ, ht]
    rw [hρ_eq]
    have htg : |t * g o| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |t| * |g o| ≤ δ * Mbound := mul_le_mul ht (hg_bdd o) (abs_nonneg _) hδ_pos.le
        _ = 1 / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
    linarith [(abs_le.mp htg).1]
  have hρ_nonneg : ∀ t o, 0 ≤ ρ t o := fun t o ↦ by
    by_cases ht : |t| ≤ δ
    · linarith [hρ_ge t o ht]
    · have hρ_eq : ρ t o = 1 := by simp [ρ, ht]
      rw [hρ_eq]; norm_num
  have hpath_prob : ∀ t : ℝ, IsProbabilityMeasure (P_path t) := fun t ↦ ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ (hρ_nonneg t))]
    by_cases ht : |t| ≤ δ
    · have hρ_eq : ρ t = fun o ↦ 1 + t * g o := by ext o; simp [ρ, ht]
      rw [hρ_eq, integral_add (integrable_const 1) (Integrable.of_finite.const_mul t),
        integral_const, probReal_univ, one_smul, integral_const_mul, hg_zero, mul_zero,
        add_zero, ENNReal.ofReal_one]
    · have hρ_eq : ρ t = fun _ ↦ 1 := by ext o; simp [ρ, ht]
      rw [hρ_eq, integral_const, probReal_univ, one_smul, ENNReal.ofReal_one]⟩
  have hpath_mem : ∀ t : ℝ, P_path t ∈ posProbModelBoolProd := fun t ↦ by
    refine ⟨hpath_prob t, fun o ↦ ?_⟩
    rw [withDensity_apply _ (MeasurableSet.singleton o), lintegral_singleton]
    by_cases ht : |t| ≤ δ
    · have hpos_ρ : 0 < ENNReal.ofReal (ρ t o) :=
        ENNReal.ofReal_pos.mpr (by linarith [hρ_ge t o ht])
      exact mul_ne_zero hpos_ρ.ne' (hP.2 o)
    · have h1 : ENNReal.ofReal (ρ t o) = 1 := by simp [ρ, ht]
      rw [h1, one_mul]; exact hP.2 o
  have hpath0 : P_path 0 = P := by
    have h1 : (fun o ↦ ENNReal.ofReal (ρ 0 o)) = 1 := by ext o; simp [ρ, hδ_pos.le]
    dsimp [P_path]; rw [h1, withDensity_one]
  refine ⟨P_path, Eventually.of_forall hpath_mem, hpath0, Eventually.of_forall hpath_prob, ?_⟩
  let Cg : ℝ := ∫ o, g o ^ 4 ∂P
  have h_rem_eq : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq P (P_path t) t g =
        ∫ o, (t⁻¹ * (√(ρ t o) - 1 - (t / 2) * g o)) ^ 2 ∂P := by
    filter_upwards [self_mem_nhdsWithin] with t _
    have : IsProbabilityMeasure (P_path t) := hpath_prob t
    rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac Measure.AbsolutelyContinuous.rfl
      (withDensity_absolutelyContinuous _ _) t g, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_self P,
      Measure.rnDeriv_withDensity P (hρ_meas t).ennreal_ofReal] with o hoP hoQ
    change P.rnDeriv P o = 1 at hoP
    rw [hoP, hoQ, ENNReal.toReal_one, Real.sqrt_one, mul_one,
      ENNReal.toReal_ofReal (hρ_nonneg t o)]
    ring
  refine (tendsto_congr' h_rem_eq).mpr ?_
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ t ^ 2 * Cg) ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) hδ_pos),
      self_mem_nhdsWithin] with t ht_ball ht_ne
    have ht_le : |t| ≤ δ := by
      simpa [Real.dist_eq, sub_zero] using Metric.mem_closedBall.mp ht_ball
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), ← integral_const_mul]
    refine integral_mono Integrable.of_finite (Integrable.of_finite.const_mul _) fun o ↦ ?_
    have hρ_eq : ρ t o = 1 + t * g o := by simp [ρ, ht_le]
    have htg_le : |t * g o| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |t| * |g o| ≤ δ * Mbound := mul_le_mul ht_le (hg_bdd o) (abs_nonneg _) hδ_pos.le
        _ = 1 / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
    have h_abs := sqrt_one_add_sub_abs_le htg_le
    rw [← hρ_eq] at h_abs
    have h_sub_eq : (t / 2) * g o = (t * g o) / 2 := by ring
    rw [h_sub_eq]
    have h_mul : |t⁻¹ * (√(ρ t o) - 1 - (t * g o) / 2)| ≤ |t| * g o ^ 2 := by
      rw [abs_mul, abs_inv]
      calc |t|⁻¹ * |√(ρ t o) - 1 - (t * g o) / 2|
          ≤ |t|⁻¹ * (t * g o) ^ 2 := mul_le_mul_of_nonneg_left h_abs (inv_nonneg.mpr (abs_nonneg _))
        _ = |t| * g o ^ 2 := by
          have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
          rw [mul_pow, ← sq_abs t]; field_simp [ht_abs]
    calc (t⁻¹ * (√(ρ t o) - 1 - (t * g o) / 2)) ^ 2
        = |t⁻¹ * (√(ρ t o) - 1 - (t * g o) / 2)| ^ 2 := (sq_abs _).symm
      _ ≤ (|t| * g o ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h_mul 2
      _ = t ^ 2 * g o ^ 4 := by rw [mul_pow, sq_abs, show (g o ^ 2) ^ 2 = g o ^ 4 by ring]
  · have ht2 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using ht2.mul_const Cg

/-- Joint non-vacuity benchmark on `posProbModelBoolProd`: there exist a strictly positive
nonparametric model $M$ on `Bool × Bool`, a probability measure $P_0 \in M$, a functional $\chi$,
a statistic $s_{ab}$, linear maps $m_1, m_2$, and nuisance families $a, b$ satisfying
`IsNonparametricModel M`, `IsMixedBiasDecomposition M Prod.fst χ s_ab a b m₁ m₂ 0`, and
`HasMixedBiasProperty M Prod.fst χ s_ab a b`, with $a_{P_0}(\mathrm{true}) \neq
a_{P_0}(\mathrm{false})$ and nonzero influence function at $P_0$. -/
theorem exists_nonparametric_isMixedBiasDecomposition_bool_prod :
    ∃ (M : Set (Measure (Bool × Bool))) (P₀ : Measure (Bool × Bool))
      (_ : IsProbabilityMeasure P₀)
      (χ : Measure (Bool × Bool) → ℝ) (s_ab : Bool × Bool → ℝ)
      (a b : Measure (Bool × Bool) → Bool → ℝ)
      (m₁ m₂ : (Bool → ℝ) →ₗ[ℝ] (Bool × Bool → ℝ)),
      IsNonparametricModel M ∧ P₀ ∈ M ∧
      IsMixedBiasDecomposition M Prod.fst χ s_ab a b m₁ m₂ 0 ∧
      HasMixedBiasProperty M Prod.fst χ s_ab a b ∧
      a P₀ true ≠ a P₀ false ∧
      influenceFunction M χ P₀ ≠ 0 := by
  let f : Bool × Bool → ℝ := fun o ↦ if o.2 then (if o.1 then 2 else 1) else 0
  let P₀ : Measure (Bool × Bool) :=
    (4⁻¹ : ℝ≥0∞) • Measure.dirac (true, true) +
      (4⁻¹ : ℝ≥0∞) • Measure.dirac (true, false) +
      (4⁻¹ : ℝ≥0∞) • Measure.dirac (false, true) +
      (4⁻¹ : ℝ≥0∞) • Measure.dirac (false, false)
  have h4_ne_top : (4⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hprob₀ : IsProbabilityMeasure P₀ := ⟨by
    rw [add_apply, add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    have h44 : (4⁻¹ : ℝ≥0∞) + 4⁻¹ + 4⁻¹ + 4⁻¹ = (4 : ℝ≥0∞) * 4⁻¹ := by ring
    rw [h44, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  have hP₀_mem : P₀ ∈ posProbModelBoolProd := by
    refine ⟨hprob₀, fun o ↦ ?_⟩
    rcases o with ⟨z, y⟩
    cases z <;> cases y <;>
      simp [P₀, add_apply, smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  let χ : Measure (Bool × Bool) → ℝ := fun P ↦ ∫ o, f o ∂P
  let s_ab : Bool × Bool → ℝ := fun _ ↦ -1
  let a : Measure (Bool × Bool) → Bool → ℝ := fun P z ↦
    let mz := P.real {o : Bool × Bool | o.1 = z}
    if mz = 0 then 0 else (∫ o in {o : Bool × Bool | o.1 = z}, f o ∂P) / mz
  let b : Measure (Bool × Bool) → Bool → ℝ := fun _ _ ↦ 1
  let m₁ : (Bool → ℝ) →ₗ[ℝ] (Bool × Bool → ℝ) :=
    { toFun := fun h o ↦ h o.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let m₂ : (Bool → ℝ) →ₗ[ℝ] (Bool × Bool → ℝ) :=
    { toFun := fun g o ↦ f o * g o.1
      map_add' := fun g₁ g₂ ↦ by ext o; dsimp; ring
      map_smul' := fun c g ↦ by ext o; dsimp; ring }
  have hf_meas : Measurable f := measurable_of_finite f
  have hf_bdd : ∃ C : ℝ, ∀ o, |f o| ≤ C := ⟨2, fun o ↦ by
    rcases o with ⟨z, y⟩; cases z <;> cases y <;> norm_num [f]⟩
  have h_mean_eq : scalarToEuclidean1 χ = MeasureTheory.meanFunctional1 f := by
    ext P i; simp [scalarToEuclidean1_apply, MeasureTheory.meanFunctional1_apply, χ]
  have hsub_pos : posProbModelBoolProd ⊆ MeasureTheory.probMeasureModel (Bool × Bool) :=
    fun _ hP ↦ hP.1
  have hcan_sub : ∀ (P : Measure (Bool × Bool)) (hP : P ∈ posProbModelBoolProd)
      [IsProbabilityMeasure P] (hf_lp : MemLp f 2 P),
      MeasureTheory.IsCanonicalGradientAt posProbModelBoolProd (scalarToEuclidean1 χ) P
        (fun _ : Fin 1 ↦ (MeasureTheory.zeroMeanL2 P).starProjection (hf_lp.toLp f)) := by
    intro P hP _ hf_lp
    have hcan := MeasureTheory.isCanonicalGradientAt_meanFunctional1 (P := P) hf_meas hf_bdd hf_lp
    let proj := (MeasureTheory.zeroMeanL2 P).starProjection (hf_lp.toLp f)
    have h_tan : MeasureTheory.semiparametricTangentSpace posProbModelBoolProd P =
        MeasureTheory.zeroMeanL2 P := isNonparametricModel_posProbModelBoolProd P hP
    have h_mem : ∀ i : Fin 1, proj ∈
        MeasureTheory.semiparametricTangentSpace posProbModelBoolProd P := fun _ ↦ by
      rw [h_tan]; exact Submodule.starProjection_apply_mem _ _
    have h_deriv : MeasureTheory.HasPathwiseDerivativeAt posProbModelBoolProd
        (scalarToEuclidean1 χ) P
        (MeasureTheory.gradientOperator P
          (MeasureTheory.semiparametricTangentSpace posProbModelBoolProd P)
          (fun _ : Fin 1 ↦ proj)) := fun P_path g ⟨hmem, h0, hprob, hdqm⟩ ↦ by
      have hg_pm : MeasureTheory.HasModelDQMScoreAt
          (MeasureTheory.probMeasureModel (Bool × Bool)) P_path P g :=
        ⟨hmem.mono fun _ ht ↦ ht.1, h0, hprob, hdqm⟩
      have hlim := hcan.2 P_path g hg_pm
      have h_op_eq :
          (MeasureTheory.gradientOperator P
            (MeasureTheory.semiparametricTangentSpace posProbModelBoolProd P)
            (fun _ : Fin 1 ↦ proj))
            ⟨g, MeasureTheory.mem_semiparametricTangentSpace_of_mem_tangentSet
              ⟨P_path, hmem, h0, hprob, hdqm⟩⟩ =
          (MeasureTheory.gradientOperator P
            (MeasureTheory.semiparametricTangentSpace
              (MeasureTheory.probMeasureModel (Bool × Bool)) P)
            (fun _ : Fin 1 ↦ proj))
            ⟨g, MeasureTheory.mem_semiparametricTangentSpace_of_mem_tangentSet
              hg_pm.mem_tangentSet⟩ := by
        ext i
        rw [MeasureTheory.gradientOperator_apply_apply, MeasureTheory.gradientOperator_apply_apply]
      rw [h_mean_eq, h_op_eq]
      exact hlim
    exact MeasureTheory.isCanonicalGradientAt_iff.mpr ⟨h_mem, h_deriv⟩
  have hrep : HasMixedBiasInfluenceRep posProbModelBoolProd Prod.fst χ s_ab a b m₁ m₂ 0 := by
    refine ⟨hsub_pos, fun P hP _ ↦ ?_, fun P hP _ ↦ ?_⟩
    · have hf_lp : MemLp f 2 P := MemLp.of_bound hf_meas.aestronglyMeasurable 2
        (Eventually.of_forall fun o ↦ by
          rcases o with ⟨z, y⟩; cases z <;> cases y <;> norm_num [f])
      exact (hcan_sub P hP hf_lp).2.isPathwiseDifferentiableAt
    · have hf_lp : MemLp f 2 P := MemLp.of_bound hf_meas.aestronglyMeasurable 2
        (Eventually.of_forall fun o ↦ by
          rcases o with ⟨z, y⟩; cases z <;> cases y <;> norm_num [f])
      have hcan_eq : influenceFunction posProbModelBoolProd χ P =
          (MeasureTheory.zeroMeanL2 P).starProjection (hf_lp.toLp f) :=
        congrFun ((hcan_sub P hP hf_lp).eq_canonicalGradient) (0 : Fin 1) |>.symm
      rw [hcan_eq, MeasureTheory.starProjection_zeroMeanL2_apply]
      let u := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ)
      have hint_eq : ∫ x, (hf_lp.toLp f : Bool × Bool → ℝ) x ∂P = χ P :=
        integral_congr_ae (f := (hf_lp.toLp f : Bool × Bool → ℝ)) (g := f) hf_lp.coeFn_toLp
      have h_sub_ae := Lp.coeFn_sub (hf_lp.toLp f) (χ P • u)
      have h_smul_ae := Lp.coeFn_smul (χ P) u
      rw [hint_eq]
      filter_upwards [h_sub_ae, hf_lp.coeFn_toLp, h_smul_ae,
        indicatorConstLp_coeFn (p := 2) (s := (Set.univ : Set (Bool × Bool)))
          (hs := MeasurableSet.univ) (hμs := measure_ne_top P Set.univ) (c := (1 : ℝ))] with
        o ho₁ ho₂ ho₃ ho₄
      rw [ho₁, Pi.sub_apply, ho₂, ho₃, Pi.smul_apply, ho₄, Set.indicator_of_mem (Set.mem_univ o),
        smul_eq_mul, mul_one]
      dsimp [s_ab, b, m₁, m₂]; ring
  have hd : IsMixedBiasDecomposition posProbModelBoolProd Prod.fst χ s_ab a b m₁ m₂ 0 := by
    refine ⟨hrep, fun P hP ↦ ?_, fun P hP ↦ ?_, fun P hP _ _ _ _ ↦ ?_,
      fun P hP h _ ↦ ?_, fun P hP g _ ↦ ?_⟩
    · have : IsProbabilityMeasure P := hP.1
      exact ⟨MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable
        (max |a P true| |a P false|)
        (Eventually.of_forall fun z ↦ by
          cases z
          · simp [Real.norm_eq_abs]
          · simp [Real.norm_eq_abs]),
        memLp_const 1⟩
    · have : IsProbabilityMeasure P := hP.1; exact integrable_zero _ _ _
    · have : IsProbabilityMeasure P := hP.1; exact Integrable.of_finite
    · have : IsProbabilityMeasure P := hP.1
      refine ⟨Integrable.of_finite, ?_⟩
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun o ↦ by simp [m₁, s_ab, b])
    · have : IsProbabilityMeasure P := hP.1
      refine ⟨Integrable.of_finite, ?_⟩
      have hint_split : ∀ φ : Bool × Bool → ℝ,
          ∫ o, φ o ∂P = (∫ o in {o : Bool × Bool | o.1 = true}, φ o ∂P) +
            ∫ o in {o : Bool × Bool | o.1 = false}, φ o ∂P := fun φ ↦ by
        have hdisj : Disjoint {o : Bool × Bool | o.1 = true} {o : Bool × Bool | o.1 = false} :=
          Set.disjoint_left.mpr fun o h1 h2 ↦ by
            have ht1 : o.1 = true := h1
            have ht2 : o.1 = false := h2
            rw [ht1] at ht2; contradiction
        have huniv : ({o : Bool × Bool | o.1 = true} ∪ {o : Bool × Bool | o.1 = false} :
            Set (Bool × Bool)) = Set.univ := by
          ext ⟨z, y⟩; cases z <;> simp
        rw [← setIntegral_univ, ← huniv,
          setIntegral_union hdisj MeasurableSet.of_discrete Integrable.of_finite.integrableOn
            Integrable.of_finite.integrableOn]
      have h_fiber : ∀ z : Bool,
          ∫ o in {o : Bool × Bool | o.1 = z}, f o * g o.1 ∂P =
            -∫ o in {o : Bool × Bool | o.1 = z}, (-1 : ℝ) * a P o.1 * g o.1 ∂P := fun z ↦ by
        have h_lhs : ∫ o in {o : Bool × Bool | o.1 = z}, f o * g o.1 ∂P =
            g z * ∫ o in {o : Bool × Bool | o.1 = z}, f o ∂P := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun MeasurableSet.of_discrete fun o ho ↦ ?_
          rw [Set.mem_ofPred_eq.mp ho]; ring
        have h_rhs : -∫ o in {o : Bool × Bool | o.1 = z}, (-1 : ℝ) * a P o.1 * g o.1 ∂P =
            a P z * g z * P.real {o : Bool × Bool | o.1 = z} := by
          have h_con : ∫ o in {o : Bool × Bool | o.1 = z}, (-1 : ℝ) * a P o.1 * g o.1 ∂P =
              ∫ _ in {o : Bool × Bool | o.1 = z}, (-1 : ℝ) * a P z * g z ∂P :=
            setIntegral_congr_fun MeasurableSet.of_discrete fun o ho ↦ by
              rw [Set.mem_ofPred_eq.mp ho]
          rw [h_con, setIntegral_const, smul_eq_mul]; ring
        rw [h_lhs, h_rhs]; dsimp [a]
        by_cases hmz : P.real {o : Bool × Bool | o.1 = z} = 0
        · have hnull : P {o : Bool × Bool | o.1 = z} = 0 :=
            (measureReal_eq_zero_iff (measure_ne_top P _)).mp hmz
          have hint0 : ∫ o in {o : Bool × Bool | o.1 = z}, f o ∂P = 0 := by
            rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
          simp [hmz, hint0]
        · have h_ite : (if P.real {o : Bool × Bool | o.1 = z} = 0 then 0
              else (∫ o in {o : Bool × Bool | o.1 = z}, f o ∂P) /
                P.real {o : Bool × Bool | o.1 = z}) =
              (∫ o in {o : Bool × Bool | o.1 = z}, f o ∂P) /
                P.real {o : Bool × Bool | o.1 = z} := by
            rw [ite_eq_right_iff]; intro h; exact (hmz h).elim
          rw [h_ite]; field_simp [hmz]
      rw [hint_split (fun o ↦ m₂ g o), ← integral_neg,
        hint_split (fun o ↦ -((-1) * a P o.1 * g o.1))]
      have hm₂_t : ∫ o in {o : Bool × Bool | o.1 = true}, f o * g o.1 ∂P =
          -∫ o in {o : Bool × Bool | o.1 = true}, (-1 : ℝ) * a P o.1 * g o.1 ∂P := h_fiber true
      have hm₂_f : ∫ o in {o : Bool × Bool | o.1 = false}, f o * g o.1 ∂P =
          -∫ o in {o : Bool × Bool | o.1 = false}, (-1 : ℝ) * a P o.1 * g o.1 ∂P := h_fiber false
      change (∫ o in {o : Bool × Bool | o.1 = true}, f o * g o.1 ∂P) +
          (∫ o in {o : Bool × Bool | o.1 = false}, f o * g o.1 ∂P) =
        (∫ o in {o : Bool × Bool | o.1 = true}, -((-1 : ℝ) * a P o.1 * g o.1) ∂P) +
          (∫ o in {o : Bool × Bool | o.1 = false}, -((-1 : ℝ) * a P o.1 * g o.1) ∂P)
      rw [hm₂_t, hm₂_f, ← integral_neg, ← integral_neg]
  have hmb : HasMixedBiasProperty posProbModelBoolProd Prod.fst χ s_ab a b :=
    hd.hasMixedBiasProperty (fun _ _ _ hQ ↦ ac_of_mem_posProbModelBoolProd hQ) fun P hP P' _ ↦ by
      have : IsProbabilityMeasure P := hP.1
      exact ⟨MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable
        (max |a P' true| |a P' false|)
        (Eventually.of_forall fun z ↦ by
          cases z
          · simp [Real.norm_eq_abs]
          · simp [Real.norm_eq_abs]),
        memLp_const 1⟩
  have hP₀_int : ∀ φ : Bool × Bool → ℝ, ∫ o, φ o ∂P₀ =
      (4⁻¹ : ℝ) * φ (true, true) + (4⁻¹ : ℝ) * φ (true, false) +
      (4⁻¹ : ℝ) * φ (false, true) + (4⁻¹ : ℝ) * φ (false, false) := fun φ ↦ by
    have h_dirac : ∀ p : Bool × Bool, Integrable φ ((4⁻¹ : ℝ≥0∞) • Measure.dirac p) := fun p ↦
      Integrable.of_finite.smul_measure h4_ne_top
    rw [show P₀ = (4⁻¹ : ℝ≥0∞) • Measure.dirac (true, true) +
        ((4⁻¹ : ℝ≥0∞) • Measure.dirac (true, false) +
          ((4⁻¹ : ℝ≥0∞) • Measure.dirac (false, true) +
            (4⁻¹ : ℝ≥0∞) • Measure.dirac (false, false))) by dsimp [P₀]; abel]
    rw [integral_add_measure (h_dirac _)
        ((h_dirac _).add_measure ((h_dirac _).add_measure (h_dirac _))),
      integral_add_measure (h_dirac _) ((h_dirac _).add_measure (h_dirac _)),
      integral_add_measure (h_dirac _) (h_dirac _),
      integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, integral_dirac, integral_dirac]
    simp [smul_eq_mul, add_assoc]
  have hP₀_meas : ∀ s : Set (Bool × Bool), P₀.real s =
      ∫ o, s.indicator (fun _ ↦ (1 : ℝ)) o ∂P₀ := fun s ↦ by
    rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one]
  have ha_ne : a P₀ true ≠ a P₀ false := by
    have hm_t : P₀.real {o : Bool × Bool | o.1 = true} = 2⁻¹ := by
      rw [hP₀_meas, hP₀_int]; simp; norm_num
    have hm_f : P₀.real {o : Bool × Bool | o.1 = false} = 2⁻¹ := by
      rw [hP₀_meas, hP₀_int]; simp; norm_num
    have hi_t : ∫ o in {o : Bool × Bool | o.1 = true}, f o ∂P₀ = 2⁻¹ := by
      rw [← integral_indicator MeasurableSet.of_discrete, hP₀_int]; simp [f]; norm_num
    have hi_f : ∫ o in {o : Bool × Bool | o.1 = false}, f o ∂P₀ = 4⁻¹ := by
      rw [← integral_indicator MeasurableSet.of_discrete, hP₀_int]; simp [f]
    dsimp [a]; rw [hm_t, hm_f, hi_t, hi_f]; norm_num
  have hinf_ne : influenceFunction posProbModelBoolProd χ P₀ ≠ 0 := fun h0 ↦ by
    have hχ : χ P₀ = 3 / 4 := by dsimp [χ]; rw [hP₀_int]; simp [f]; norm_num
    have hae := hd.1.2.2 P₀ hP₀_mem
    have h0_ae : (influenceFunction posProbModelBoolProd χ P₀ : Bool × Bool → ℝ) =ᵐ[P₀] 0 := by
      rw [h0]; exact Lp.coeFn_zero ℝ 2 P₀
    have hae' : (fun o : Bool × Bool ↦ f o - χ P₀) =ᵐ[P₀] 0 := by
      filter_upwards [hae, h0_ae] with o ho₁ ho₂
      rw [ho₂, Pi.zero_apply] at ho₁
      have h_rhs : s_ab o * a P₀ o.1 * b P₀ o.1 + m₁ (a P₀) o + m₂ (b P₀) o + 0 - χ P₀ =
          f o - χ P₀ := by
        dsimp [s_ab, b, m₁, m₂]; ring
      change (0 : ℝ) = _ at ho₁
      rw [h_rhs] at ho₁
      exact ho₁.symm
    have hzero_tt : f (true, true) - χ P₀ = 0 := by
      by_contra hne
      exact hP₀_mem.2 (true, true) (measure_mono_null (Set.singleton_subset_iff.mpr hne) hae')
    simp [f, hχ] at hzero_tt
    norm_num at hzero_tt
  exact ⟨posProbModelBoolProd, P₀, hprob₀, χ, s_ab, a, b, m₁, m₂,
    isNonparametricModel_posProbModelBoolProd, hP₀_mem, hd, hmb, ha_ne, hinf_ne⟩

end Papers.arxiv_2509_22452
