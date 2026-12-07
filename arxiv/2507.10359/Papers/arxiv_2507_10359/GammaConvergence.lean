module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Laville, Théo Bertrand, "Dynamic
   off-the-grid untangling of curves by Riemannian metric", arXiv:2507.10359,
   https://arxiv.org/abs/2507.10359. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2507_10359.Defs
public import Papers.arxiv_2507_10359.DiscretisationBounds
public import Papers.arxiv_2507_10359.MetricDerivAndExtremal
public import Papers.arxiv_2507_10359.ReedsShepp

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Γ-Convergence of Curve Discretisations and UFW Framework (`arXiv:2507.10359`)

This module formalizes the Section 4 Γ-convergence theory, its instantiations for polygonal,
Bézier, and piecewise geodesic discretisations, the Section 5 Unravelling Frank–Wolfe (UFW)
mathematical objects, and concrete intended-domain non-vacuity witnesses for Bertrand and Laville,
*Dynamic off-the-grid untangling of curves by Riemannian metric* (`arXiv:2507.10359`), using only
standard Lean axioms.

## Main results

* `lowerSemicontinuous_dynamicEnergy` and `tendsto_map_of_pointwise_tendsto`: weak-star lower
  semicontinuity of the dynamic energy and weak-star convergence of pushforward measures under
  pointwise convergent curve approximations.
* `gamma_convergence_discretisation` and `minimizer_of_tendsto_discretisation`: the Section 4.2
  Γ-convergence theorem for constrained energies `E + χ_{P_n}` and convergence of minimizers.
* `approx_idempotent_of_leftInverse`, `polygonalApprox_idempotent`, and
  `piecewiseGeodesicApprox_idempotent`: the projection remark when `S_n ∘ P^n = id`.
* `tendstoGamma_polygonal`, `tendstoGamma_bezier`, and `tendstoGamma_piecewiseGeodesic`: full
  Γ-convergence instantiations for polygonal, Bézier, and piecewise geodesic discretisations.
* `ufwFeasibleSet`, `isClosed_ufwFeasibleSet`, `ufwDualCertificate`, `ufwOracleObj`,
  `ufw_stopping_criterion_bound`, `unbalancedAmplitudeReg`, and `unbalancedAmplitudeReg_zero`:
  Section 5 UFW feasible set, dual certificate, oracle bound, and amplitude regularizer.
* `crossingCurves_intersect_in_plane`, `liftedCrossingCurves_disjoint_in_rotoTrans`, and
  `nonvacuity_gamma_convergence_witness`: concrete crossing planar curves untangled in `ℝ³` and
  non-vacuity witnesses satisfying all Γ-convergence hypotheses.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval NNReal BoundedContinuousFunction

namespace Papers.arxiv_2507_10359

/-! ### Section 4.1: Lower semicontinuity of `dynamicEnergy` and pushforward convergence -/

private theorem lowerSemicontinuous_real_add_ennreal {Y : Type*} [TopologicalSpace Y]
    {f : Y → ℝ} (hf : Continuous f) {g : Y → ℝ≥0∞} (hg : LowerSemicontinuous g) :
    LowerSemicontinuous fun y ↦ (f y : EReal) + (g y : EReal) := by
  intro y₀ c hc
  induction c using EReal.rec with
  | bot =>
    refine Filter.Eventually.of_forall fun y ↦ lt_of_lt_of_le (EReal.bot_lt_coe (f y)) ?_
    simpa using add_le_add_right (EReal.coe_ennreal_nonneg (g y)) (f y : EReal)
  | top => exact absurd hc not_top_lt
  | coe r =>
    by_cases hrf : r < f y₀
    · filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds hrf)] with y hy
      refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hy) ?_
      simpa using add_le_add_right (EReal.coe_ennreal_nonneg (g y)) (f y : EReal)
    · have hs_nonneg : 0 ≤ r - f y₀ := sub_nonneg.mpr (not_lt.mp hrf)
      have hs_lt : ENNReal.ofReal (r - f y₀) < g y₀ := by
        rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
          max_eq_left hs_nonneg]
        by_contra hle; push Not at hle
        have hadd := add_le_add_right hle (f y₀ : EReal)
        rw [← EReal.coe_add, add_sub_cancel] at hadd
        exact not_lt_of_ge hadd hc
      obtain ⟨a, hsa, hag⟩ := exists_between hs_lt
      have ha_top : a ≠ ⊤ := ne_top_of_lt hag
      have hsa_real : r - f y₀ < a.toReal := by
        rw [← ENNReal.toReal_ofReal hs_nonneg]
        exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ha_top).mpr hsa
      filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds (by linarith : r - a.toReal < f y₀)),
        hg y₀ a hag] with y hyf hyg
      have h1 : (r : EReal) < (f y : EReal) + (a.toReal : EReal) := by
        rw [← EReal.coe_add]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
      have h2 : (a.toReal : EReal) = (a : EReal) := by
        rw [← max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_ennreal_ofReal,
          ENNReal.ofReal_toReal ha_top]
      rw [h2] at h1
      exact lt_of_lt_of_le h1 (add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hyg.le) _)

/-- Lower semicontinuity of the dynamic off-the-grid energy functional `dynamicEnergy A t b w`
with respect to weak-star convergence on `FiniteMeasure (CurveSpace X)`. -/
theorem lowerSemicontinuous_dynamicEnergy {X H : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup H] {m : ℕ}
    {A : Fin m → FiniteMeasure X → H} (hA : ∀ i, Continuous (A i))
    (t : Fin m → unitInterval) (b : Fin m → H)
    {w : CurveSpace X → ℝ≥0∞} (hw : LowerSemicontinuous w) :
    LowerSemicontinuous (dynamicEnergy A t b w) := by
  have hfun : dynamicEnergy A t b w =
      fun σ ↦ (dataTerm A t b σ : EReal) + (regTerm w σ : EReal) :=
    funext fun σ ↦ dynamicEnergy_def A t b w σ
  have hreg : LowerSemicontinuous (regTerm w) := by
    rw [show regTerm w = fun σ : FiniteMeasure (CurveSpace X) ↦
        ∫⁻ γ, w γ ∂(σ : Measure (CurveSpace X)) from funext fun σ ↦ regTerm_def w σ]
    exact TauCeti.lowerSemicontinuous_lintegral_finiteMeasure hw
  rw [hfun]
  exact lowerSemicontinuous_real_add_ennreal (continuous_dataTerm hA t b) hreg

/-- Pointwise convergence of measurable self-maps `T n : Γ → Γ` to the identity induces weak-star
convergence of pushforward measures `(T n)_♯ σ → σ` on `FiniteMeasure Γ`. -/
theorem tendsto_map_of_pointwise_tendsto {Γ : Type*} [MetricSpace Γ] [MeasurableSpace Γ]
    [BorelSpace Γ] {T : ℕ → Γ → Γ} (hT_meas : ∀ n, Measurable (T n))
    (hT_conv : ∀ γ, Tendsto (fun n ↦ T n γ) atTop (𝓝 γ)) (σ : FiniteMeasure Γ) :
    Tendsto (fun n ↦ σ.map (T n)) atTop (𝓝 σ) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hmap : ∀ n, ∫ γ, f γ ∂((σ.map (T n) : FiniteMeasure Γ) : Measure Γ) =
      ∫ γ, f (T n γ) ∂(σ : Measure Γ) := fun n ↦ by
    rw [FiniteMeasure.toMeasure_map]
    exact integral_map (hT_meas n).aemeasurable f.continuous.measurable.aestronglyMeasurable
  simp_rw [hmap]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (f.continuous.measurable.comp (hT_meas n)).aestronglyMeasurable)
    (integrable_const ‖f‖)
    (fun n ↦ ae_of_all _ fun γ ↦ f.norm_coe_le_norm (T n γ))
    (ae_of_all _ fun γ ↦ (f.continuous.tendsto γ).comp (hT_conv γ))

/-! ### Section 4.2: Main Γ-convergence theorem, minimizers, and projection remark -/

private theorem limsup_coe_add_ennreal_le {a : ℕ → ℝ} {L : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (c : ℝ≥0∞) :
    limsup (fun n ↦ (a n : EReal) + (c : EReal)) atTop ≤ (L : EReal) + (c : EReal) := by
  by_cases hc : c = ⊤
  · subst hc; rw [EReal.coe_ennreal_top, EReal.coe_add_top]; exact le_top
  · have hc_eq : (c : EReal) = (c.toReal : EReal) := by
      rw [← max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_ennreal_ofReal,
        ENNReal.ofReal_toReal hc]
    have hfn : (fun n ↦ (a n : EReal) + (c : EReal)) =
        fun n ↦ ((a n + c.toReal : ℝ) : EReal) :=
      funext fun n ↦ by rw [hc_eq, ← EReal.coe_add]
    rw [hfn, hc_eq, ← EReal.coe_add]
    exact ((continuous_coe_real_ereal.tendsto _).comp (ha.add tendsto_const_nhds)).limsup_eq.le

/-- **Section 4.2 Main Theorem (Γ-convergence of curve discretisations)**: given measurable
discretisation sets `P n ⊆ CurveSpace X` and measurable approximation maps `T n : CurveSpace X →
CurveSpace X` landing in `P n`, converging pointwise to the identity, and non-increasing for the
lower semicontinuous weight `w`, the constrained energies `E + χ_{P_n}` Γ-converge to `E`. -/
theorem gamma_convergence_discretisation {X H : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup H] {m : ℕ}
    {A : Fin m → FiniteMeasure X → H} (hA : ∀ i, Continuous (A i))
    (t : Fin m → unitInterval) (b : Fin m → H)
    {w : CurveSpace X → ℝ≥0∞} (hw : LowerSemicontinuous w)
    {P : ℕ → Set (CurveSpace X)} (hP_meas : ∀ n, MeasurableSet (P n))
    {T : ℕ → CurveSpace X → CurveSpace X}
    (hT_meas : ∀ n, Measurable (T n))
    (hT_mem : ∀ n γ, T n γ ∈ P n)
    (hT_conv : ∀ γ, Tendsto (fun n ↦ T n γ) atTop (𝓝 γ))
    (hT_weight : ∀ n γ, w (T n γ) ≤ w γ) :
    TauCeti.TendstoGamma
      (fun n ↦ constrainedEnergy (dynamicEnergy A t b w) (P n))
      (dynamicEnergy A t b w) where
  le_liminf σ u hu :=
    ((lowerSemicontinuous_dynamicEnergy hA t b hw).tendstoGamma_const.le_liminf hu).trans
      (liminf_le_liminf (Filter.Eventually.of_forall fun n ↦
        le_constrainedEnergy (dynamicEnergy A t b w) (P n) (u n)))
  exists_tendsto_limsup_le σ := by
    refine ⟨fun n ↦ σ.map (T n), tendsto_map_of_pointwise_tendsto hT_meas hT_conv σ, ?_⟩
    have hcompl : ∀ n, ((σ.map (T n) : FiniteMeasure (CurveSpace X)) : Measure (CurveSpace X))
        (P n)ᶜ = 0 := fun n ↦ by
      rw [FiniteMeasure.toMeasure_map, Measure.map_apply (hT_meas n) (hP_meas n).compl]
      have hempty : T n ⁻¹' (P n)ᶜ = ∅ := by
        ext γ
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
          not_not]
        exact hT_mem n γ
      rw [hempty, measure_empty]
    have hreg_le : ∀ n, regTerm w (σ.map (T n)) ≤ regTerm w σ := fun n ↦ by
      rw [regTerm_def, regTerm_def, FiniteMeasure.toMeasure_map,
        lintegral_map hw.measurable (hT_meas n)]
      exact lintegral_mono (hT_weight n)
    have hle : ∀ n,
        constrainedEnergy (dynamicEnergy A t b w) (P n) (σ.map (T n)) ≤
          (dataTerm A t b (σ.map (T n)) : EReal) + (regTerm w σ : EReal) := fun n ↦ by
      rw [constrainedEnergy_eq_of_compl_null _ (hcompl n), dynamicEnergy_def]
      exact add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hreg_le n)) _
    have hdata : Tendsto (fun n ↦ dataTerm A t b (σ.map (T n))) atTop (𝓝 (dataTerm A t b σ)) :=
      ((continuous_dataTerm hA t b).tendsto σ).comp
        (tendsto_map_of_pointwise_tendsto hT_meas hT_conv σ)
    calc limsup (fun n ↦ constrainedEnergy (dynamicEnergy A t b w) (P n) (σ.map (T n))) atTop
        ≤ limsup (fun n ↦ (dataTerm A t b (σ.map (T n)) : EReal) + (regTerm w σ : EReal)) atTop :=
          limsup_le_limsup (Filter.Eventually.of_forall hle)
      _ ≤ (dataTerm A t b σ : EReal) + (regTerm w σ : EReal) :=
          limsup_coe_add_ennreal_le hdata (regTerm w σ)
      _ = dynamicEnergy A t b w σ := (dynamicEnergy_def A t b w σ).symm

/-- **Convergence of minimizers (Section 4.1, Braides Remark 2.11)**: every weak-star cluster point
of a sequence of minimizers of the discretised energies `E + χ_{P_n}` minimizes the continuous
dynamic energy `E`. -/
theorem minimizer_of_tendsto_discretisation {X H : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup H] {m : ℕ}
    {A : Fin m → FiniteMeasure X → H} (hA : ∀ i, Continuous (A i))
    (t : Fin m → unitInterval) (b : Fin m → H)
    {w : CurveSpace X → ℝ≥0∞} (hw : LowerSemicontinuous w)
    {P : ℕ → Set (CurveSpace X)} (hP_meas : ∀ n, MeasurableSet (P n))
    {T : ℕ → CurveSpace X → CurveSpace X}
    (hT_meas : ∀ n, Measurable (T n))
    (hT_mem : ∀ n γ, T n γ ∈ P n)
    (hT_conv : ∀ γ, Tendsto (fun n ↦ T n γ) atTop (𝓝 γ))
    (hT_weight : ∀ n γ, w (T n γ) ≤ w γ)
    {σs : ℕ → FiniteMeasure (CurveSpace X)}
    (hmin : ∀ n, IsMinOn (constrainedEnergy (dynamicEnergy A t b w) (P n)) Set.univ (σs n))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {σ₀ : FiniteMeasure (CurveSpace X)} (hσ₀ : Tendsto (σs ∘ φ) atTop (𝓝 σ₀)) :
    IsMinOn (dynamicEnergy A t b w) Set.univ σ₀ :=
  (gamma_convergence_discretisation hA t b hw hP_meas hT_meas hT_mem hT_conv
    hT_weight).isMinOn_of_tendsto hmin hφ hσ₀

/-- **Projection remark (Section 4.2)**: whenever the sampling map `S` is a left inverse of the
interpolation map `P` (`S ∘ P = id`), the composite approximation operator `T := P ∘ S` is an
idempotent projection onto `Set.range P`. -/
theorem approx_idempotent_of_leftInverse {Γ C : Type*} {P : C → Γ} {S : Γ → C}
    (hSP : Function.LeftInverse S P) :
    (∀ γ, (P ∘ S) ((P ∘ S) γ) = (P ∘ S) γ) ∧ Set.range (P ∘ S) = Set.range P := by
  refine ⟨fun γ ↦ by simp only [Function.comp_apply, hSP (S γ)], ?_⟩
  ext γ
  exact ⟨fun ⟨γ', h⟩ ↦ ⟨S γ', h⟩,
    fun ⟨c, h⟩ ↦ ⟨P c, by subst h; simp only [Function.comp_apply, hSP c]⟩⟩

/-- Polygonal discretisation `polygonalCurve k hk ∘ sampleCurve k` is an idempotent projection onto
the space of polygonal curves with `k` uniform segments. -/
theorem polygonalApprox_idempotent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (hk : 0 < k) :
    (∀ γ : CurveSpace E,
      polygonalCurve k hk (sampleCurve k (polygonalCurve k hk (sampleCurve k γ))) =
        polygonalCurve k hk (sampleCurve k γ)) ∧
      Set.range (fun γ : CurveSpace E ↦ polygonalCurve k hk (sampleCurve k γ)) =
        Set.range (polygonalCurve (E := E) k hk) :=
  approx_idempotent_of_leftInverse (sampleCurve_polygonalCurve k hk)

/-- Piecewise geodesic discretisation `piecewiseGeodesic seg hseg k hk ∘ sampleCurve k` is an
idempotent projection onto the image of `piecewiseGeodesic seg hseg k hk`. -/
theorem piecewiseGeodesicApprox_idempotent {X : Type*} [MetricSpace X]
    (seg : X → X → (ℝ → X)) (hseg : ∀ x y, TauCeti.IsGeodesicSegment (seg x y) x y)
    (k : ℕ) (hk : 0 < k) :
    (∀ γ : CurveSpace X,
      piecewiseGeodesic seg hseg k hk
          (sampleCurve k (piecewiseGeodesic seg hseg k hk (sampleCurve k γ))) =
        piecewiseGeodesic seg hseg k hk (sampleCurve k γ)) ∧
      Set.range (fun γ : CurveSpace X ↦ piecewiseGeodesic seg hseg k hk (sampleCurve k γ)) =
        Set.range (piecewiseGeodesic seg hseg k hk) :=
  approx_idempotent_of_leftInverse (sampleCurve_piecewiseGeodesic seg hseg k hk)

/-! ### Instantiations for polygonal, Bézier, and piecewise geodesic discretisations -/

/-- The set of polygonal curves with `k` uniform segments is closed in `CurveSpace E`. -/
theorem isClosed_range_polygonalCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (hk : 0 < k) :
    IsClosed (Set.range (polygonalCurve (E := E) k hk)) := by
  have hset : Set.range (polygonalCurve (E := E) k hk) =
      {γ : CurveSpace E | polygonalCurve k hk (sampleCurve k γ) = γ} := by
    ext γ
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨c, hc⟩ ↦ by subst hc; rw [sampleCurve_polygonalCurve k hk c],
      fun h ↦ ⟨sampleCurve k γ, h⟩⟩
  rw [hset]
  exact isClosed_eq ((continuous_polygonalCurve k hk).comp (continuous_sampleCurve k))
    continuous_id

/-- **Polygonal Γ-convergence**: for any real normed space `E`, action weight `actionWeight α β`
(`0 < β < ⊤`), and mesh sizes `k n → ∞`, the polygonal constrained energies Γ-converge to the
continuous dynamic energy. -/
theorem tendstoGamma_polygonal {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] {m : ℕ}
    {A : Fin m → FiniteMeasure E → H} (hA : ∀ i, Continuous (A i))
    (t : Fin m → unitInterval) (b : Fin m → H)
    {α β : ℝ≥0∞} (hβ : 0 < β) (hβtop : β ≠ ⊤)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop) (hk_pos : ∀ n, 0 < k n) :
    TauCeti.TendstoGamma
      (fun n ↦ constrainedEnergy (dynamicEnergy A t b (actionWeight α β))
        (Set.range (polygonalCurve (E := E) (k n) (hk_pos n))))
      (dynamicEnergy A t b (actionWeight α β)) :=
  gamma_convergence_discretisation hA t b (lowerSemicontinuous_actionWeight hβ hβtop)
    (fun n ↦ (isClosed_range_polygonalCurve (k n) (hk_pos n)).measurableSet)
    (T := fun n γ ↦ polygonalCurve (k n) (hk_pos n) (sampleCurve (k n) γ))
    (fun n ↦ ((continuous_polygonalCurve (k n) (hk_pos n)).comp
      (continuous_sampleCurve (k n))).measurable)
    (fun n γ ↦ ⟨sampleCurve (k n) γ, rfl⟩)
    (fun γ ↦ tendsto_polygonalCurve_sampleCurve hk_top hk_pos γ)
    (fun n γ ↦ actionWeight_polygonal_le α β (hk_pos n) γ)

private lemma bernstein_poly_coeff_eq_zero (m : ℕ) :
    ∀ d : Fin (m + 1) → ℝ,
      (∑ i : Fin (m + 1), Polynomial.C (d i) * Polynomial.X ^ (i : ℕ) *
        (1 - Polynomial.X) ^ (m - (i : ℕ))) = 0 → d = 0 := by
  induction m with
  | zero =>
    intro d h
    ext i
    rw [Fin.eq_zero i]
    simpa using congrArg (Polynomial.eval 0) h
  | succ m ih =>
    intro d h
    have hd0 : d 0 = 0 := by
      have h0 := congrArg (Polynomial.eval 0) h
      rw [Fin.sum_univ_succ, Polynomial.eval_add, ← Polynomial.coe_evalRingHom, map_sum] at h0
      simpa [Polynomial.coe_evalRingHom] using h0
    have hmul : Polynomial.X * (∑ i : Fin (m + 1), Polynomial.C (d i.succ) *
        Polynomial.X ^ (i : ℕ) * (1 - Polynomial.X) ^ (m - (i : ℕ))) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin (m + 1), Polynomial.X * (Polynomial.C (d i.succ) *
              Polynomial.X ^ (i : ℕ) * (1 - Polynomial.X) ^ (m - (i : ℕ)))
          = ∑ i : Fin (m + 1), Polynomial.C (d i.succ) * Polynomial.X ^ (i.succ : ℕ) *
              (1 - Polynomial.X) ^ (m + 1 - (i.succ : ℕ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub, pow_succ]
            ring
        _ = ∑ i : Fin (m + 2), Polynomial.C (d i) * Polynomial.X ^ (i : ℕ) *
              (1 - Polynomial.X) ^ (m + 1 - (i : ℕ)) := by
            conv_rhs => rw [Fin.sum_univ_succ, hd0, Polynomial.C_0, zero_mul, zero_mul, zero_add]
        _ = 0 := h
    have hsub := (mul_eq_zero.mp hmul).resolve_left Polynomial.X_ne_zero
    have ihd := ih (fun i ↦ d i.succ) hsub
    ext i
    refine Fin.cases hd0 (fun j ↦ congrFun ihd j) i

private def bernsteinNode (m : ℕ) (j : Fin (m + 1)) : unitInterval :=
  if m = 0 then 0 else bernstein.z j

private lemma injective_bernsteinNode {m : ℕ} (hm : m ≠ 0) :
    Function.Injective (fun j : Fin (m + 1) ↦ (bernsteinNode m j : ℝ)) := by
  intro i j hij
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  simp only [bernsteinNode, hm, ↓reduceIte, bernstein.z] at hij
  have hcast : (i : ℝ) = (j : ℝ) := (div_left_inj₀ hm_pos.ne').mp hij
  exact Fin.ext (Nat.cast_injective hcast)

private def bernsteinEvalLin (m : ℕ) : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun d j := ∑ i : Fin (m + 1), bernstein m i (bernsteinNode m j) * d i
  map_add' d₁ d₂ := by
    ext j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r d := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

private lemma injective_bernsteinEvalLin (m : ℕ) :
    Function.Injective (bernsteinEvalLin m) := by
  rw [injective_iff_map_eq_zero]
  intro d hd
  by_cases hm : m = 0
  · subst hm
    ext i
    rw [Fin.eq_zero i]
    have h0 := congrFun hd 0
    simpa [bernsteinEvalLin, bernstein_apply] using h0
  · let P : Polynomial ℝ := ∑ i : Fin (m + 1),
        Polynomial.C (d i * (m.choose (i : ℕ) : ℝ)) * Polynomial.X ^ (i : ℕ) *
          (1 - Polynomial.X) ^ (m - (i : ℕ))
    have hdeg_term : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
        (Polynomial.C (d i * (m.choose (i : ℕ) : ℝ)) * Polynomial.X ^ (i : ℕ) *
          (1 - Polynomial.X) ^ (m - (i : ℕ))).natDegree ≤ m := fun i _ ↦ by
      have hi : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.isLt
      have h1 : (Polynomial.C (d i * (m.choose (i : ℕ) : ℝ)) *
          Polynomial.X ^ (i : ℕ)).natDegree ≤ (i : ℕ) :=
        (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
      have h2 : ((1 - Polynomial.X : Polynomial ℝ) ^ (m - (i : ℕ))).natDegree ≤ m - (i : ℕ) :=
        (Polynomial.natDegree_pow_le).trans (by
          have h1x : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
            (Polynomial.natDegree_sub_le _ _).trans (by simp)
          exact Nat.le_trans (Nat.mul_le_mul_left _ h1x) (by omega))
      exact (Polynomial.natDegree_mul_le).trans (by omega)
    have hP_deg : P.natDegree < (Finset.univ.image
        (fun j : Fin (m + 1) ↦ (bernsteinNode m j : ℝ))).card := by
      rw [Finset.card_image_of_injective _ (injective_bernsteinNode hm), Finset.card_fin]
      exact (Polynomial.natDegree_sum_le_of_forall_le _ _ hdeg_term).trans_lt (Nat.lt_succ_self m)
    have hP_eval : ∀ x ∈ Finset.univ.image (fun j : Fin (m + 1) ↦ (bernsteinNode m j : ℝ)),
        P.eval x = 0 := by
      rintro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      have hj := congrFun hd j
      simp only [bernsteinEvalLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hj
      change Polynomial.evalRingHom (bernsteinNode m j : ℝ) P = 0
      rw [← hj]
      dsimp only [P]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Polynomial.eval (bernsteinNode m j : ℝ) _ = _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_sub, Polynomial.eval_one, bernstein_apply]
      ring
    have hP_zero : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P _
      hP_eval hP_deg
    have hcoeff := bernstein_poly_coeff_eq_zero m (fun i ↦ d i * (m.choose (i : ℕ) : ℝ)) hP_zero
    ext i
    have hci := congrFun hcoeff i
    have hpos : (m.choose (i : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp i.isLt)).ne'
    exact (mul_eq_zero.mp hci).resolve_right hpos

private noncomputable def bernsteinInvMat (m : ℕ) : Fin (m + 1) → Fin (m + 1) → ℝ :=
  let e := LinearEquiv.ofBijective (bernsteinEvalLin m)
    ⟨injective_bernsteinEvalLin m, (LinearMap.injective_iff_surjective).mp
      (injective_bernsteinEvalLin m)⟩
  fun k j ↦ e.symm (Pi.single j 1) k

private lemma sum_bernsteinInvMat_mul (m : ℕ) (k i : Fin (m + 1)) :
    ∑ j : Fin (m + 1), bernsteinInvMat m k j * bernstein m i (bernsteinNode m j) =
      if k = i then 1 else 0 := by
  let e := LinearEquiv.ofBijective (bernsteinEvalLin m)
    ⟨injective_bernsteinEvalLin m, (LinearMap.injective_iff_surjective).mp
      (injective_bernsteinEvalLin m)⟩
  have hlin : (fun j ↦ bernstein m i (bernsteinNode m j)) =
      ∑ j : Fin (m + 1), bernstein m i (bernsteinNode m j) • Pi.single j (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hev : e (Pi.single i 1) = fun j ↦ bernstein m i (bernsteinNode m j) := by
    ext j
    simp [e, bernsteinEvalLin, Pi.single_apply]
  have hinv := congrFun (hev ▸ e.symm_apply_apply (Pi.single i (1 : ℝ))) k
  rw [hlin, map_sum] at hinv
  simpa [bernsteinInvMat, e, smul_eq_mul, mul_comm, eq_comm, Pi.single_apply] using hinv

private def bezierLeftInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (γ : CurveSpace E) : Fin (m + 1) → E :=
  fun k ↦ ∑ j : Fin (m + 1), bernsteinInvMat m k j • evalAt (bernsteinNode m j) γ

private lemma continuous_bezierLeftInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) : Continuous (bezierLeftInv (E := E) m) := by
  refine continuous_pi fun k ↦ ?_
  have hsum : ∀ s : Finset (Fin (m + 1)), Continuous (fun γ : CurveSpace E ↦
      ∑ j ∈ s, bernsteinInvMat m k j • evalAt (bernsteinNode m j) γ) := by
    intro s
    induction s using Finset.induction with
    | empty => simp [continuous_const]
    | @insert j s hjs ih =>
      simp only [Finset.sum_insert hjs]
      exact ((continuous_const (y := bernsteinInvMat m k j)).smul
        (continuous_evalAt (bernsteinNode m j))).add ih
  exact hsum Finset.univ

private lemma leftInverse_bezierLeftInv_bezierCurve {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m : ℕ) :
    Function.LeftInverse (bezierLeftInv (E := E) m) (bezierCurve (E := E) m) := by
  intro c
  ext k
  simp only [bezierLeftInv, evalAt_apply, bezierCurve_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  calc ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (bernsteinInvMat m k j * bernstein m i (bernsteinNode m j)) • c i
      = ∑ i : Fin (m + 1), (if k = i then (1 : ℝ) else 0) • c i :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_smul, sum_bernsteinInvMat_mul]
    _ = c k := by simp

/-- In any real normed space `E`, the set of degree-`m` Bézier curves is closed in `CurveSpace E`.
-/
theorem isClosed_range_bezierCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) :
    IsClosed (Set.range (bezierCurve (E := E) m)) := by
  have hset : Set.range (bezierCurve (E := E) m) =
      {γ : CurveSpace E | bezierCurve m (bezierLeftInv m γ) = γ} := by
    ext γ
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨c, hc⟩ ↦ by subst hc; rw [leftInverse_bezierLeftInv_bezierCurve m c],
      fun h ↦ ⟨bezierLeftInv m γ, h⟩⟩
  rw [hset]
  exact isClosed_eq ((continuous_bezierCurve m).comp (continuous_bezierLeftInv m)) continuous_id

/-- **Bézier Γ-convergence**: in any real normed space `E` with action weight `actionWeight α β`
(`0 < β < ⊤`), the degree-`(n + 1)` Bézier constrained energies Γ-converge to the continuous
dynamic energy. -/
theorem tendstoGamma_bezier {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] {m : ℕ}
    {A : Fin m → FiniteMeasure E → H} (hA : ∀ i, Continuous (A i))
    (t : Fin m → unitInterval) (b : Fin m → H)
    {α β : ℝ≥0∞} (hβ : 0 < β) (hβtop : β ≠ ⊤) :
    TauCeti.TendstoGamma
      (fun n ↦ constrainedEnergy (dynamicEnergy A t b (actionWeight α β))
        (Set.range (bezierCurve (E := E) (n + 1))))
      (dynamicEnergy A t b (actionWeight α β)) :=
  gamma_convergence_discretisation hA t b (lowerSemicontinuous_actionWeight hβ hβtop)
    (fun n ↦ (isClosed_range_bezierCurve (E := E) (n + 1)).measurableSet)
    (T := fun n γ ↦ bezierCurve (n + 1) (sampleCurve (n + 1) γ))
    (fun n ↦ ((continuous_bezierCurve (n + 1)).comp (continuous_sampleCurve (n + 1))).measurable)
    (fun n γ ↦ ⟨sampleCurve (n + 1) γ, rfl⟩)
    (fun γ ↦ (tendsto_bezierCurve_sampleCurve γ).comp (tendsto_add_atTop_nat 1))
    (fun n γ ↦ actionWeight_bezier_le α β (Nat.succ_pos n) γ)

/-- The set of curves in `CurveSpace X` whose restriction to each uniform grid interval
`[j / k, (j + 1) / k]` is a constant-speed minimizing geodesic segment. -/
def piecewiseGeodesicSet {X : Type*} [MetricSpace X] (k : ℕ) (_hk : 0 < k) :
    Set (CurveSpace X) :=
  {γ : CurveSpace X | ∀ j : Fin k,
    TauCeti.IsGeodesicSegment
      (fun s ↦ extendCurve γ ((j : ℝ) / (k : ℝ) + s / (k : ℝ)))
      (extendCurve γ ((j : ℝ) / (k : ℝ)))
      (extendCurve γ (((j + 1 : ℕ) : ℝ) / (k : ℝ)))}

theorem piecewiseGeodesicSet_def {X : Type*} [MetricSpace X] (k : ℕ) (hk : 0 < k) :
    piecewiseGeodesicSet (X := X) k hk =
      {γ : CurveSpace X | ∀ j : Fin k,
        TauCeti.IsGeodesicSegment
          (fun s ↦ extendCurve γ ((j : ℝ) / (k : ℝ) + s / (k : ℝ)))
          (extendCurve γ ((j : ℝ) / (k : ℝ)))
          (extendCurve γ (((j + 1 : ℕ) : ℝ) / (k : ℝ)))} := by rfl

private lemma grid_point_mem_Icc {k : ℕ} (hk : 0 < k) (j : Fin k) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ((j : ℝ) / (k : ℝ) + s / (k : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨add_nonneg (div_nonneg (Nat.cast_nonneg _) hk_pos.le) (div_nonneg hs.1 hk_pos.le), ?_⟩
  rw [← add_div, div_le_one hk_pos]
  have hj1 : ((j : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  linarith [hs.2]

/-- The piecewise geodesic curve set `piecewiseGeodesicSet k hk` is closed in `CurveSpace X` for
every metric space `X`. -/
theorem isClosed_piecewiseGeodesicSet {X : Type*} [MetricSpace X] (k : ℕ) (hk : 0 < k) :
    IsClosed (piecewiseGeodesicSet (X := X) k hk) := by
  let pt (j : Fin k) (s : unitInterval) : unitInterval :=
    ⟨(j : ℝ) / (k : ℝ) + (s : ℝ) / (k : ℝ), grid_point_mem_Icc hk j s.2⟩
  have hset : piecewiseGeodesicSet (X := X) k hk =
      ⋂ (j : Fin k) (s : unitInterval) (t : unitInterval),
        {γ : CurveSpace X |
          dist (evalAt (pt j s) γ) (evalAt (pt j t) γ) =
            |(s : ℝ) - (t : ℝ)| * dist (evalAt (pt j 0) γ) (evalAt (pt j 1) γ)} := by
    ext γ
    simp only [piecewiseGeodesicSet_def, Set.mem_ofPred_eq, Set.mem_iInter, evalAt_apply]
    have h0 : ∀ j : Fin k, extendCurve γ ((j : ℝ) / (k : ℝ)) = γ (pt j 0) := fun j ↦ by
      rw [← extendCurve_of_mem γ (pt j 0).2]; simp [pt]
    have h1 : ∀ j : Fin k, extendCurve γ (((j + 1 : ℕ) : ℝ) / (k : ℝ)) = γ (pt j 1) := fun j ↦ by
      rw [← extendCurve_of_mem γ (pt j 1).2]; simp [pt, Nat.cast_add, Nat.cast_one, add_div]
    constructor
    · intro h j s t
      have hdist := (h j).dist_eq s s.2 t t.2
      rwa [extendCurve_of_mem γ (pt j s).2, extendCurve_of_mem γ (pt j t).2, h0 j, h1 j] at hdist
    · intro h j
      refine ⟨by simp, by simp [Nat.cast_add, Nat.cast_one, add_div], fun s hs t ht ↦ ?_⟩
      rw [extendCurve_of_mem γ (grid_point_mem_Icc hk j hs),
        extendCurve_of_mem γ (grid_point_mem_Icc hk j ht), h0 j, h1 j]
      exact h j ⟨s, hs⟩ ⟨t, ht⟩
  rw [hset]
  refine isClosed_iInter fun j ↦ isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ ?_
  exact isClosed_eq
    (continuous_dist.comp ((continuous_evalAt _).prodMk (continuous_evalAt _)))
    (continuous_const.mul
      (continuous_dist.comp ((continuous_evalAt _).prodMk (continuous_evalAt _))))

/-- Every curve built by `piecewiseGeodesic seg hseg k hk` lies in `piecewiseGeodesicSet k hk`. -/
theorem piecewiseGeodesic_mem_piecewiseGeodesicSet {X : Type*} [MetricSpace X]
    (seg : X → X → (ℝ → X)) (hseg : ∀ x y, TauCeti.IsGeodesicSegment (seg x y) x y)
    {k : ℕ} (hk : 0 < k) (c : Fin (k + 1) → X) :
    piecewiseGeodesic seg hseg k hk c ∈ piecewiseGeodesicSet k hk := by
  intro j
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hcell : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      extendCurve (piecewiseGeodesic seg hseg k hk c) ((j : ℝ) / (k : ℝ) + s / (k : ℝ)) =
        seg (c ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) (c ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩) s := by
    intro s hs
    have hlo : (j : ℝ) / (k : ℝ) ≤ (j : ℝ) / (k : ℝ) + s / (k : ℝ) :=
      le_add_of_nonneg_right (div_nonneg hs.1 hk_pos.le)
    have hhi : (j : ℝ) / (k : ℝ) + s / (k : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, add_div]
      exact add_le_add_right (div_le_div_of_nonneg_right hs.2 hk_pos.le) _
    rw [extendCurve_of_mem _ (grid_point_mem_Icc hk j hs),
      piecewiseGeodesic_eq_on_cell seg hseg hk c j.isLt hlo hhi,
      show (k : ℝ) * (((j : ℝ) / (k : ℝ) + s / (k : ℝ)) - (j : ℝ) / (k : ℝ)) = s by
        field_simp [hk0]; ring]
  have hsrc : extendCurve (piecewiseGeodesic seg hseg k hk c) ((j : ℝ) / (k : ℝ)) =
      c ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩ := by
    simpa [zero_div, add_zero, (hseg _ _).source] using hcell 0 ⟨le_rfl, zero_le_one⟩
  have htgt : extendCurve (piecewiseGeodesic seg hseg k hk c) (((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) =
      c ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩ := by
    simpa [Nat.cast_add, Nat.cast_one, add_div, (hseg _ _).target] using
      hcell 1 ⟨zero_le_one, le_rfl⟩
  rw [hsrc, htgt]
  exact (hseg (c ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) (c ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩)).congr
    hcell

/-- **Piecewise geodesic Γ-convergence**: on any metric space `X` equipped with a geodesic segment
selector `seg` whose induced grid approximations are measurable, the piecewise geodesic constrained
energies Γ-converge to the continuous dynamic energy for `actionWeight α β` (`0 < β < ⊤`). -/
theorem tendstoGamma_piecewiseGeodesic {X H : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup H] {m : ℕ}
    {A : Fin m → FiniteMeasure X → H} (hA : ∀ i, Continuous (A i))
    (t : Fin m → unitInterval) (b : Fin m → H)
    {α β : ℝ≥0∞} (hβ : 0 < β) (hβtop : β ≠ ⊤)
    (seg : X → X → (ℝ → X)) (hseg : ∀ x y, TauCeti.IsGeodesicSegment (seg x y) x y)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop) (hk_pos : ∀ n, 0 < k n)
    (hT_meas : ∀ n, Measurable fun γ : CurveSpace X ↦
      piecewiseGeodesic seg hseg (k n) (hk_pos n) (sampleCurve (k n) γ)) :
    TauCeti.TendstoGamma
      (fun n ↦ constrainedEnergy (dynamicEnergy A t b (actionWeight α β))
        (piecewiseGeodesicSet (k n) (hk_pos n)))
      (dynamicEnergy A t b (actionWeight α β)) :=
  gamma_convergence_discretisation hA t b (lowerSemicontinuous_actionWeight hβ hβtop)
    (fun n ↦ (isClosed_piecewiseGeodesicSet (k n) (hk_pos n)).measurableSet)
    hT_meas
    (fun n γ ↦ piecewiseGeodesic_mem_piecewiseGeodesicSet seg hseg (hk_pos n) (sampleCurve (k n) γ))
    (fun γ ↦ tendsto_piecewiseGeodesic_sampleCurve seg hseg hk_top hk_pos γ)
    (fun n γ ↦ actionWeight_piecewiseGeodesic_le seg hseg α β (hk_pos n) γ)

/-- When the chosen geodesic segments `seg x y t` depend jointly continuously on `(x, y, t)`,
`piecewiseGeodesic seg hseg k hk` is continuous from `(Fin (k + 1) → X)` to `CurveSpace X`. -/
theorem continuous_piecewiseGeodesic {X : Type*} [MetricSpace X]
    (seg : X → X → (ℝ → X)) (hseg : ∀ x y, TauCeti.IsGeodesicSegment (seg x y) x y)
    (hseg_cont : Continuous (fun p : (X × X) × unitInterval ↦ seg p.1.1 p.1.2 (p.2 : ℝ)))
    (k : ℕ) (hk : 0 < k) :
    Continuous (piecewiseGeodesic seg hseg k hk) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  let S : Fin k → Set ((Fin (k + 1) → X) × unitInterval) := fun j ↦
    Set.univ ×ˢ {t : unitInterval | (j : ℝ) / (k : ℝ) ≤ (t : ℝ) ∧
      (t : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)}
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have huniv : Set.univ = ⋃ j : Fin k, S j := by
    ext ⟨c, t⟩
    simp only [Set.mem_univ, Set.mem_iUnion, S, Set.mem_prod, true_and, Set.mem_ofPred_eq,
      true_iff]
    by_cases ht1 : (t : ℝ) = 1
    · refine ⟨⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩, ?_, ?_⟩
      · have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        simpa [ht1] using (div_le_one hk_pos).mpr hle
      · rw [Nat.sub_add_cancel hk, div_self hk_pos.ne', ht1]
    · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
      have hkt_nonneg : 0 ≤ (k : ℝ) * (t : ℝ) := mul_nonneg hk_pos.le t.2.1
      have hkt_lt : (k : ℝ) * (t : ℝ) < (k : ℝ) := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left ht_lt hk_pos
      have hj_lt : Nat.floor ((k : ℝ) * (t : ℝ)) < k :=
        (Nat.floor_lt hkt_nonneg).mpr (by exact_mod_cast hkt_lt)
      refine ⟨⟨Nat.floor ((k : ℝ) * (t : ℝ)), hj_lt⟩, ?_, ?_⟩
      · exact (div_le_iff₀ hk_pos).mpr (by
          rw [mul_comm (t : ℝ) (k : ℝ)]; exact Nat.floor_le hkt_nonneg)
      · exact (le_div_iff₀ hk_pos).mpr (by
          rw [mul_comm (t : ℝ) (k : ℝ), Nat.cast_add, Nat.cast_one]
          exact (Nat.lt_floor_add_one ((k : ℝ) * (t : ℝ))).le)
  have hS_closed : ∀ j : Fin k, IsClosed (S j) := fun j ↦
    isClosed_univ.prod ((isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const))
  have hcont_on : ∀ j : Fin k, ContinuousOn
      (Function.uncurry fun c (t : unitInterval) ↦ piecewiseGeodesic seg hseg k hk c t)
      (S j) := fun j ↦ by
    let param : (Fin (k + 1) → X) × unitInterval → (X × X) × unitInterval := fun p ↦
      ((p.1 ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩, p.1 ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩),
        Set.projIcc 0 1 zero_le_one ((k : ℝ) * ((p.2 : ℝ) - (j : ℝ) / (k : ℝ))))
    have hparam_cont : Continuous param :=
      (((continuous_apply _).comp continuous_fst).prodMk
        ((continuous_apply _).comp continuous_fst)).prodMk
        (continuous_projIcc.comp (continuous_const.mul
          ((continuous_subtype_val.comp continuous_snd).sub continuous_const)))
    refine (hseg_cont.comp hparam_cont).continuousOn.congr fun ⟨c, t⟩ ht ↦ ?_
    simp only [S, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq] at ht
    have hmem : (k : ℝ) * ((t : ℝ) - (j : ℝ) / (k : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg hk_pos.le (sub_nonneg.mpr ht.1), ?_⟩
      have hdiff : ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ) - (j : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      calc (k : ℝ) * ((t : ℝ) - (j : ℝ) / (k : ℝ))
          ≤ (k : ℝ) * (((j.1 + 1 : ℕ) : ℝ) / (k : ℝ) - (j : ℝ) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hk_pos.le
        _ = (k : ℝ) * (1 / (k : ℝ)) := by rw [hdiff]
        _ = 1 := mul_one_div_cancel hk_pos.ne'
    change piecewiseGeodesic seg hseg k hk c t =
      seg (c ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) (c ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩)
        (Set.projIcc 0 1 zero_le_one ((k : ℝ) * ((t : ℝ) - (j : ℝ) / (k : ℝ))) : ℝ)
    rw [piecewiseGeodesic_eq_on_cell seg hseg hk c j.isLt ht.1 ht.2,
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)]
  have hS_lf : LocallyFinite S := fun _ ↦ ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
  rw [← continuousOn_univ, huniv]
  exact hS_lf.continuousOn_iUnion hS_closed hcont_on

/-- **Piecewise geodesic Γ-convergence for continuous geodesic selectors**: discharges `hT_meas`
automatically whenever `seg x y t` depends jointly continuously on `(x, y, t)`. -/
theorem tendstoGamma_piecewiseGeodesic_of_continuous {X H : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup H] {m : ℕ}
    {A : Fin m → FiniteMeasure X → H} (hA : ∀ i, Continuous (A i))
    (t : Fin m → unitInterval) (b : Fin m → H)
    {α β : ℝ≥0∞} (hβ : 0 < β) (hβtop : β ≠ ⊤)
    (seg : X → X → (ℝ → X)) (hseg : ∀ x y, TauCeti.IsGeodesicSegment (seg x y) x y)
    (hseg_cont : Continuous (fun p : (X × X) × unitInterval ↦ seg p.1.1 p.1.2 (p.2 : ℝ)))
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop) (hk_pos : ∀ n, 0 < k n) :
    TauCeti.TendstoGamma
      (fun n ↦ constrainedEnergy (dynamicEnergy A t b (actionWeight α β))
        (piecewiseGeodesicSet (k n) (hk_pos n)))
      (dynamicEnergy A t b (actionWeight α β)) :=
  tendstoGamma_piecewiseGeodesic hA t b hβ hβtop seg hseg hk_top hk_pos fun n ↦
    ((continuous_piecewiseGeodesic seg hseg hseg_cont (k n) (hk_pos n)).comp
      (continuous_sampleCurve (k n))).measurable

/-! ### Section 5: Unravelling Frank–Wolfe (UFW) definitions and stopping criterion -/

/-- The UFW feasible curve set `C = {γ | w(γ) ≤ B}` (Section 5). -/
def ufwFeasibleSet {X : Type*} [TopologicalSpace X] (w : CurveSpace X → ℝ≥0∞) (B : ℝ≥0∞) :
    Set (CurveSpace X) :=
  {γ : CurveSpace X | w γ ≤ B}

theorem ufwFeasibleSet_def {X : Type*} [TopologicalSpace X] (w : CurveSpace X → ℝ≥0∞) (B : ℝ≥0∞) :
    ufwFeasibleSet w B = {γ : CurveSpace X | w γ ≤ B} := by rfl

@[simp]
theorem mem_ufwFeasibleSet_iff {X : Type*} [TopologicalSpace X] {w : CurveSpace X → ℝ≥0∞}
    {B : ℝ≥0∞} {γ : CurveSpace X} :
    γ ∈ ufwFeasibleSet w B ↔ w γ ≤ B := by rfl

/-- For any lower semicontinuous weight `w`, the UFW feasible curve set `ufwFeasibleSet w B` is
closed in `CurveSpace X`. -/
theorem isClosed_ufwFeasibleSet {X : Type*} [TopologicalSpace X]
    {w : CurveSpace X → ℝ≥0∞} (hw : LowerSemicontinuous w) (B : ℝ≥0∞) :
    IsClosed (ufwFeasibleSet w B) :=
  lowerSemicontinuous_iff_isClosed_preimage.mp hw B

/-- The UFW dual certificate `η = α⁻¹ • Φ*(Φ σ - y)` in `C_b(Γ, ℝ)` (Section 5, Algorithm 1). -/
def ufwDualCertificate {X H : Type*} [TopologicalSpace X] [Sub H]
    (Φ : FiniteMeasure (CurveSpace X) → H) (ΦAdj : H → CurveSpace X →ᵇ ℝ)
    (α : ℝ) (y : H) (σ : FiniteMeasure (CurveSpace X)) : CurveSpace X →ᵇ ℝ :=
  α⁻¹ • ΦAdj (Φ σ - y)

theorem ufwDualCertificate_def {X H : Type*} [TopologicalSpace X] [Sub H]
    (Φ : FiniteMeasure (CurveSpace X) → H) (ΦAdj : H → CurveSpace X →ᵇ ℝ)
    (α : ℝ) (y : H) (σ : FiniteMeasure (CurveSpace X)) :
    ufwDualCertificate Φ ΦAdj α y σ = α⁻¹ • ΦAdj (Φ σ - y) := by rfl

/-- The Frank–Wolfe linear minimization oracle objective `γ ↦ ⟨η, δ_γ⟩` (Section 5, Algorithm 1).
-/
def ufwOracleObj {X : Type*} [TopologicalSpace X]
    (η : CurveSpace X →ᵇ ℝ) (γ : CurveSpace X) : ℝ :=
  toWeakDualBC (diracFM γ) η

theorem ufwOracleObj_def {X : Type*} [TopologicalSpace X]
    (η : CurveSpace X →ᵇ ℝ) (γ : CurveSpace X) :
    ufwOracleObj η γ = toWeakDualBC (diracFM γ) η := by rfl

@[simp]
theorem ufwOracleObj_eq_apply {X : Type*} [MetricSpace X]
    (η : CurveSpace X →ᵇ ℝ) (γ : CurveSpace X) :
    ufwOracleObj η γ = η γ := by
  rw [ufwOracleObj_def, toWeakDualBC_apply]
  exact integral_diracFM γ η

/-- **UFW stopping-criterion bound (Section 5, Algorithm 1)**: if a continuous dual certificate
`η` satisfies `‖η γ‖ ≤ 1` for every curve `γ ∈ C`, then pairing `η` with any nonnegative discrete
measure `σ = ∑ i, a_i • δ_{γ_i}` supported on `C` satisfies `|∫ η dσ| ≤ ∑ i, a_i`. -/
theorem ufw_stopping_criterion_bound {X : Type*} [MetricSpace X]
    {C : Set (CurveSpace X)} {η : CurveSpace X →ᵇ ℝ} (hη : ∀ γ ∈ C, ‖η γ‖ ≤ 1)
    {N : ℕ} (a : Fin N → ℝ≥0) (γ : Fin N → CurveSpace X) (hγ : ∀ i, γ i ∈ C) :
    let σ : FiniteMeasure (CurveSpace X) := ∑ i : Fin N, a i • diracFM (γ i)
    |∫ x, η x ∂(σ : Measure (CurveSpace X))| ≤ ∑ i : Fin N, (a i : ℝ) := by
  intro σ
  have hlin : ∫ x, η x ∂(σ : Measure (CurveSpace X)) = ∑ i : Fin N, (a i : ℝ) * η (γ i) := by
    have hsum : ∀ s : Finset (Fin N),
        ∫ x, η x ∂((∑ i ∈ s, a i • diracFM (γ i) : FiniteMeasure (CurveSpace X)) :
            Measure (CurveSpace X)) = ∑ i ∈ s, (a i : ℝ) * η (γ i) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, FiniteMeasure.toMeasure_add,
          integral_add_measure (η.integrable _) (η.integrable _),
          FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
          integral_diracFM (γ i) η, ih, Finset.sum_insert hi]
    exact hsum Finset.univ
  rw [hlin]
  calc |∑ i : Fin N, (a i : ℝ) * η (γ i)|
      ≤ ∑ i : Fin N, |(a i : ℝ) * η (γ i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin N, (a i : ℝ) * ‖η (γ i)‖ := Finset.sum_congr rfl fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (a i).coe_nonneg, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin N, (a i : ℝ) * 1 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hη (γ i) (hγ i)) (a i).coe_nonneg
    _ = ∑ i : Fin N, (a i : ℝ) := by simp

/-- The unbalanced amplitude regularizer `R(a) = ζ ∫₀¹ a(t)² dt` added in Section 5 to prevent the
winner-takes-all effect. -/
def unbalancedAmplitudeReg (ζ : ℝ) (a : unitInterval → ℝ) : ℝ :=
  ζ * ∫ t in (0 : ℝ)..1, a (Set.projIcc 0 1 zero_le_one t) ^ 2

theorem unbalancedAmplitudeReg_def (ζ : ℝ) (a : unitInterval → ℝ) :
    unbalancedAmplitudeReg ζ a =
      ζ * ∫ t in (0 : ℝ)..1, a (Set.projIcc 0 1 zero_le_one t) ^ 2 := by rfl

/-- At `ζ = 0`, the unbalanced amplitude regularizer vanishes identically, recovering the classical
unregularized Wasserstein–Fisher–Rao formulation (Section 5). -/
@[simp]
theorem unbalancedAmplitudeReg_zero (a : unitInterval → ℝ) :
    unbalancedAmplitudeReg 0 a = 0 := by
  rw [unbalancedAmplitudeReg_def, zero_mul]

theorem unbalancedAmplitudeReg_nonneg {ζ : ℝ} (hζ : 0 ≤ ζ) (a : unitInterval → ℝ) :
    0 ≤ unbalancedAmplitudeReg ζ a := by
  rw [unbalancedAmplitudeReg_def]
  exact mul_nonneg hζ (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)

/-! ### Concrete intended-domain non-vacuity witnesses -/

/-- First planar crossing curve `γ₁(t) = (t - 1/2, t - 1/2)` in `ℝ²`. -/
def crossingCurve₁ : CurveSpace (EuclideanSpace ℝ (Fin 2)) where
  toFun t := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(t : ℝ) - 1 / 2, (t : ℝ) - 1 / 2]
  continuous_toFun :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i : Fin 2 ↦ by
      fin_cases i <;> dsimp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop)

/-- Second planar crossing curve `γ₂(t) = (t - 1/2, 1/2 - t)` in `ℝ²`. -/
def crossingCurve₂ : CurveSpace (EuclideanSpace ℝ (Fin 2)) where
  toFun t := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(t : ℝ) - 1 / 2, 1 / 2 - (t : ℝ)]
  continuous_toFun :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i : Fin 2 ↦ by
      fin_cases i <;> dsimp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop)

@[simp]
theorem crossingCurve₁_apply (t : unitInterval) :
    crossingCurve₁ t =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(t : ℝ) - 1 / 2, (t : ℝ) - 1 / 2] := by rfl

@[simp]
theorem crossingCurve₂_apply (t : unitInterval) :
    crossingCurve₂ t =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(t : ℝ) - 1 / 2, 1 / 2 - (t : ℝ)] := by rfl

/-- Lift of `crossingCurve₁` to `(x, y, θ) ∈ ℝ³` with constant orientation `θ₁ = π / 4`. -/
def liftedCrossingCurve₁ : CurveSpace (EuclideanSpace ℝ (Fin 3)) where
  toFun t :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![(t : ℝ) - 1 / 2, (t : ℝ) - 1 / 2, Real.pi / 4]
  continuous_toFun :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i : Fin 3 ↦ by
      fin_cases i <;> dsimp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop)

/-- Lift of `crossingCurve₂` to `(x, y, θ) ∈ ℝ³` with constant orientation `θ₂ = -π / 4`. -/
def liftedCrossingCurve₂ : CurveSpace (EuclideanSpace ℝ (Fin 3)) where
  toFun t :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![(t : ℝ) - 1 / 2, 1 / 2 - (t : ℝ), -(Real.pi / 4)]
  continuous_toFun :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i : Fin 3 ↦ by
      fin_cases i <;> dsimp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop)

@[simp]
theorem liftedCrossingCurve₁_apply (t : unitInterval) :
    liftedCrossingCurve₁ t =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ![(t : ℝ) - 1 / 2, (t : ℝ) - 1 / 2, Real.pi / 4] := by rfl

@[simp]
theorem liftedCrossingCurve₂_apply (t : unitInterval) :
    liftedCrossingCurve₂ t =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ![(t : ℝ) - 1 / 2, 1 / 2 - (t : ℝ), -(Real.pi / 4)] := by rfl

/-- The two planar curves `crossingCurve₁` and `crossingCurve₂` intersect at the origin `(0, 0)`
at time `t = 1 / 2`. -/
theorem crossingCurves_intersect_in_plane :
    crossingCurve₁ ⟨1 / 2, by norm_num, by norm_num⟩ =
      crossingCurve₂ ⟨1 / 2, by norm_num, by norm_num⟩ := by
  ext i
  fin_cases i <;> simp

/-- Lifting `crossingCurve₁` and `crossingCurve₂` into the orientation-position coordinates
`(x, y, θ)` separates them globally: their lifted trajectories never intersect. -/
theorem liftedCrossingCurves_disjoint_in_rotoTrans :
    ∀ t : unitInterval, liftedCrossingCurve₁ t ≠ liftedCrossingCurve₂ t := by
  intro t heq
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) heq
  change Real.pi / 4 = -(Real.pi / 4) at h2
  linarith [Real.pi_pos]

private lemma abs_projIcc_sub_le (x y : ℝ) :
    |(Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) - (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)| ≤
      |x - y| := by
  simp only [Set.coe_projIcc, max_def, min_def]
  have h1 : x - y ≤ |x - y| := le_abs_self (x - y)
  have h2 : -(x - y) ≤ |x - y| := neg_le_abs (x - y)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private lemma lipschitzWith_extend_crossingCurve₁ :
    LipschitzWith 2 (extendCurve crossingCurve₁) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hdist : dist (extendCurve crossingCurve₁ x) (extendCurve crossingCurve₁ y) =
      √2 * |(Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) -
        (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)| := by
    rw [extendCurve_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    change √(dist ((Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) - 1 / 2)
        ((Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ) - 1 / 2) ^ 2 +
      dist ((Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) - 1 / 2)
        ((Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ) - 1 / 2) ^ 2) = _
    simp only [Real.dist_eq, sub_sub_sub_cancel_right]
    rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq (abs_nonneg _)]
  rw [hdist, Real.dist_eq, NNReal.coe_ofNat]
  have hsq2 : √2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  nlinarith [abs_projIcc_sub_le x y, abs_nonneg ((Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) -
    (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ))]

private lemma lipschitzWith_extend_crossingCurve₂ :
    LipschitzWith 2 (extendCurve crossingCurve₂) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hdist : dist (extendCurve crossingCurve₂ x) (extendCurve crossingCurve₂ y) =
      √2 * |(Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) -
        (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)| := by
    rw [extendCurve_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    change √(dist ((Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) - 1 / 2)
        ((Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ) - 1 / 2) ^ 2 +
      dist (1 / 2 - (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ))
        (1 / 2 - (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)) ^ 2) = _
    simp only [Real.dist_eq, sub_sub_sub_cancel_right, sub_sub_sub_cancel_left]
    rw [abs_sub_comm (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ), ← two_mul,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (abs_nonneg _)]
  rw [hdist, Real.dist_eq, NNReal.coe_ofNat]
  have hsq2 : √2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  nlinarith [abs_projIcc_sub_le x y, abs_nonneg ((Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) -
    (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ))]

private lemma actionWeight_lt_top_of_lipschitz {X : Type*} [PseudoMetricSpace X]
    {γ : CurveSpace X} {K : ℝ≥0} (hK : LipschitzWith K (extendCurve γ)) :
    actionWeight 1 1 γ < ⊤ := by
  have hac : AbsolutelyContinuousOnInterval (extendCurve γ) 0 1 := by
    refine TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral
      (m := fun _ ↦ (K : ℝ≥0∞))
      (by rw [setLIntegral_const, Real.volume_uIoc]
          exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      fun s _ u _ ↦ ?_
    rw [setLIntegral_const, Real.volume_uIoc, ← Real.dist_eq, ← edist_dist, edist_comm u s]
    exact hK s u
  rw [actionWeight_of_ac 1 1 hac, one_mul]
  have hact := hK.curveAction_le (by norm_num : (0 : ℝ) ≤ 2) 0 1
  have hlt : (K : ℝ≥0∞) ^ (2 : ℝ) * edist (0 : ℝ) 1 < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)
      (by rw [edist_dist, Real.dist_eq]; norm_num)
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, lt_of_le_of_lt hact hlt⟩

/-- **Non-vacuity witness for the Γ-convergence theorems**: the two-curve superposition
`σ = δ_{γ₁} + δ_{γ₂}` of `crossingCurve₁` and `crossingCurve₂` on `ℝ²` has positive finite action
regularization weight and finite dynamic energy, and the polygonal and Bézier Γ-convergence
theorems hold simultaneously for a continuous forward observation operator on `FiniteMeasure ℝ²`.
-/
theorem nonvacuity_gamma_convergence_witness :
    let A : Fin 1 → FiniteMeasure (EuclideanSpace ℝ (Fin 2)) → ℝ := fun _ μ ↦ (μ.mass : ℝ)
    let t : Fin 1 → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    let b : Fin 1 → ℝ := fun _ ↦ 2
    let σ : FiniteMeasure (CurveSpace (EuclideanSpace ℝ (Fin 2))) :=
      diracFM crossingCurve₁ + diracFM crossingCurve₂
    0 < actionWeight 1 1 crossingCurve₁ ∧ actionWeight 1 1 crossingCurve₁ < ⊤ ∧
    0 < actionWeight 1 1 crossingCurve₂ ∧ actionWeight 1 1 crossingCurve₂ < ⊤ ∧
    0 < regTerm (actionWeight 1 1) σ ∧ regTerm (actionWeight 1 1) σ < ⊤ ∧
    dynamicEnergy A t b (actionWeight 1 1) σ < ⊤ ∧
    TauCeti.TendstoGamma
      (fun n ↦ constrainedEnergy (dynamicEnergy A t b (actionWeight 1 1))
        (Set.range (polygonalCurve (E := EuclideanSpace ℝ (Fin 2)) (n + 1) (Nat.succ_pos n))))
      (dynamicEnergy A t b (actionWeight 1 1)) ∧
    TauCeti.TendstoGamma
      (fun n ↦ constrainedEnergy (dynamicEnergy A t b (actionWeight 1 1))
        (Set.range (bezierCurve (E := EuclideanSpace ℝ (Fin 2)) (n + 1))))
      (dynamicEnergy A t b (actionWeight 1 1)) := by
  intro A t b σ
  have hA : ∀ i : Fin 1, Continuous (A i) := fun _ ↦
    NNReal.continuous_coe.comp FiniteMeasure.continuous_mass
  have hw_lsc : LowerSemicontinuous (actionWeight (X := EuclideanSpace ℝ (Fin 2)) 1 1) :=
    lowerSemicontinuous_actionWeight zero_lt_one ENNReal.one_ne_top
  have hw1_pos : 0 < actionWeight 1 1 crossingCurve₁ := actionWeight_pos zero_lt_one 1 _
  have hw1_lt : actionWeight 1 1 crossingCurve₁ < ⊤ :=
    actionWeight_lt_top_of_lipschitz lipschitzWith_extend_crossingCurve₁
  have hw2_pos : 0 < actionWeight 1 1 crossingCurve₂ := actionWeight_pos zero_lt_one 1 _
  have hw2_lt : actionWeight 1 1 crossingCurve₂ < ⊤ :=
    actionWeight_lt_top_of_lipschitz lipschitzWith_extend_crossingCurve₂
  have hreg_eq : regTerm (actionWeight 1 1) σ =
      actionWeight 1 1 crossingCurve₁ + actionWeight 1 1 crossingCurve₂ := by
    rw [regTerm_def, FiniteMeasure.toMeasure_add, lintegral_add_measure,
      lintegral_diracFM crossingCurve₁ hw_lsc.measurable,
      lintegral_diracFM crossingCurve₂ hw_lsc.measurable]
  have hreg_lt : regTerm (actionWeight 1 1) σ < ⊤ :=
    hreg_eq ▸ ENNReal.add_lt_top.mpr ⟨hw1_lt, hw2_lt⟩
  refine ⟨hw1_pos, hw1_lt, hw2_pos, hw2_lt,
    hreg_eq ▸ lt_of_lt_of_le hw1_pos le_self_add, hreg_lt, ?_,
    tendstoGamma_polygonal hA t b zero_lt_one ENNReal.one_ne_top
      (tendsto_add_atTop_nat 1) Nat.succ_pos,
    tendstoGamma_bezier hA t b zero_lt_one ENNReal.one_ne_top⟩
  rw [dynamicEnergy_def, lt_top_iff_ne_top]
  exact EReal.add_ne_top (EReal.coe_ne_top _) (EReal.coe_ennreal_eq_top_iff.not.mpr hreg_lt.ne)

end Papers.arxiv_2507_10359
