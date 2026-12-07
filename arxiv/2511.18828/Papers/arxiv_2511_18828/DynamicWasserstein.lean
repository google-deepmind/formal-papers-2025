module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, "Solving a Research Problem
   in Mathematical Statistics with AI Assistance", arXiv:2511.18828v3,
   https://arxiv.org/abs/2511.18828v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18828.Defs
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.BenamouBrenier
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Dynamic Benamou–Brenier Local Wasserstein Bounds

Upper bounds on the `W_{q,r}` Wasserstein distance between a reference probability density `G` and
a localized zero-mean perturbation `G ± g` supported on a bounded region `I`, obtained via the
dynamic Benamou–Brenier formulation (`TauCeti.IsContinuityEquation.wassersteinEDist_rpow_le`)
applied to the linear density interpolation `ρ_t = G + t s g` and velocity field
`v_t(x) = -(s / ρ_t(x)) U(x)` where `div U = g`.

## Main results

* `Papers.arxiv_2511_18828.local_wassersteinEDist_rpow_le_of_div`: general Benamou–Brenier local
  `W_r^r` bound on any finite-dimensional real normed space `E` for a measurable flux field `U`
  satisfying `div U = g` distributionally.
* `Papers.arxiv_2511_18828.local_wassersteinEDist_rpow_le_box`: multivariate `W_{q,r}^r` bound on
  a bounded coordinate box in `LpVec q p` (`GPT.tex:509-542`, Lemma 3.2) for a `C¹`
  vector field `U` supported in the box.
* `Papers.arxiv_2511_18828.local_wassersteinTwo_sq_le_oneDim`: one-dimensional `W_2^2` bound on an
  interval `[a, b]` (`GPT.tex:469-496`, Lemma 3.1) using the primitive `G(x) = ∫_a^x g(t) dt`, with
  leading factor `2 / c_I = 2^(2 - 1) / c_I^(2 - 1)`.

## Source correspondence

* Section 3, Lemma 3.1 (`GPT.tex:469-496`): refined 1D local `W_2` upper bound.
* Section 3, Lemma 3.2 (`GPT.tex:509-542`): multivariate local `W_{q,r}`
  upper bound on `ℝ^p` via the Benamou–Brenier dynamic formulation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_18828

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction Interval

/-- Canonical Lebesgue measure on `LpVec q p` (`ℝ^p` equipped with the `ℓ_q` norm), realized as
the pushforward of Lebesgue `volume` on `EuclideanSpace ℝ (Fin p)` along `toLpVec q`. -/
noncomputable def lebLp (q : ℝ≥0∞) (p : ℕ) : Measure (LpVec q p) :=
  (volume : Measure (EuclideanSpace ℝ (Fin p))).map (toLpVec q)

lemma lebLp_def (q : ℝ≥0∞) (p : ℕ) :
    lebLp q p = (volume : Measure (EuclideanSpace ℝ (Fin p))).map (toLpVec q) := by
  rfl

lemma lebLp_eq_map_pi (q : ℝ≥0∞) (p : ℕ) :
    lebLp q p = (volume : Measure (Fin p → ℝ)).map (WithLp.toLp q) := by
  have hvol := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin p)).map_eq
  rw [MeasurableEquiv.coe_toLp_symm] at hvol
  rw [lebLp_def, ← hvol, Measure.map_map (WithLp.measurable_toLp q _) (WithLp.measurable_ofLp 2 _)]
  rfl

lemma lpDensityMeasure_eq_withDensity (q : ℝ≥0∞) {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : AEMeasurable f volume) :
    lpDensityMeasure q f = (lebLp q p).withDensity fun x ↦ ENNReal.ofReal (f (ofLpVec x)) := by
  ext s hs
  have hEmb : MeasurableEmbedding (toLpVec q (p := p)) :=
    ⟨fun x y h ↦ congrArg (ofLpVec (q := q)) h, measurable_toLpVec q p, fun A hA ↦ by
      have heq : toLpVec q '' A = ofLpVec ⁻¹' A := by
        ext x
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (by simpa using hy), fun hx ↦ ⟨ofLpVec x, hx, rfl⟩⟩
      rw [heq]
      exact (measurable_ofLpVec q p) hA⟩
  let f₀ : EuclideanSpace ℝ (Fin p) → ℝ := hf.mk f
  have hf₀_meas : Measurable f₀ := hf.measurable_mk
  have hff₀ : f =ᵐ[volume] f₀ := hf.ae_eq_mk
  have hf₀_lp_meas : Measurable fun x : LpVec q p ↦ ENNReal.ofReal (f₀ (ofLpVec x)) :=
    (ENNReal.measurable_ofReal.comp hf₀_meas).comp (measurable_ofLpVec q p)
  have hff₀_lp : (fun x : LpVec q p ↦ ENNReal.ofReal (f (ofLpVec x))) =ᵐ[lebLp q p]
      fun x ↦ ENNReal.ofReal (f₀ (ofLpVec x)) := by
    rw [lebLp_def]
    refine hEmb.ae_map_iff.2 ?_
    exact hff₀.mono fun y hy ↦ congrArg ENNReal.ofReal hy
  rw [lpDensityMeasure_def, densityMeasure_def,
    Measure.map_apply (measurable_toLpVec q p) hs,
    withDensity_apply _ ((measurable_toLpVec q p) hs),
    withDensity_apply _ hs,
    lintegral_congr_ae (ae_restrict_of_ae hff₀_lp),
    lebLp_def, setLIntegral_map hs hf₀_lp_meas (measurable_toLpVec q p)]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  exact hff₀.mono fun y hy ↦ congrArg ENNReal.ofReal hy

section GeneralNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
  [BorelSpace E] in
/-- Pointwise lower and nonnegativity bounds along the linear density path
`ρ_t(x) = G(x) + t * (s * g(x))` for `t ∈ [0, 1]` and `s ∈ {1, -1}`. -/
private lemma linearInterp_bounds {G g : E → ℝ} {I : Set E} {c_I s t : ℝ}
    (hc_I : 0 < c_I) (hG_nonneg : ∀ x, 0 ≤ G x) (hGI : ∀ x ∈ I, c_I ≤ G x)
    (hg_supp : ∀ x ∉ I, g x = 0) (hg_bound : ∀ x, |g x| ≤ c_I / 2)
    (hs : s ∈ ({1, -1} : Set ℝ)) (ht : t ∈ Icc (0 : ℝ) 1) :
    (∀ x ∈ I, c_I / 2 ≤ G x + t * (s * g x)) ∧ ∀ x, 0 ≤ G x + t * (s * g x) := by
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have ht_abs : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
  have htsg (x : E) : |t * (s * g x)| ≤ c_I / 2 := by
    calc |t * (s * g x)| = |t| * (|s| * |g x|) := by simp [abs_mul]
      _ = |t| * |g x| := by rw [hs_abs, one_mul]
      _ ≤ 1 * (c_I / 2) :=
        mul_le_mul ht_abs (hg_bound x) (abs_nonneg _) zero_le_one
      _ = c_I / 2 := one_mul _
  have hI_ge (x : E) (hx : x ∈ I) : c_I / 2 ≤ G x + t * (s * g x) := by
    have h1 := (abs_le.1 (htsg x)).1
    have h2 := hGI x hx
    linarith
  refine ⟨hI_ge, fun x ↦ ?_⟩
  by_cases hx : x ∈ I
  · linarith [hI_ge x hx]
  · simp [hg_supp x hx, hG_nonneg x]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Integrability and unit mass of the linear density path `ρ_t(x) = G(x) + t * (s * g(x))`. -/
private lemma linearInterp_integrable_and_integral {G g : E → ℝ} {s t : ℝ}
    (hG_int : Integrable G volume) (hG_one : ∫ x, G x = 1)
    (hg_int : Integrable g volume) (hg_zero : ∫ x, g x = 0) :
    Integrable (fun x ↦ G x + t * (s * g x)) volume ∧ ∫ x, (G x + t * (s * g x)) = 1 := by
  have hint : Integrable (fun x ↦ G x + t * (s * g x)) volume :=
    hG_int.add ((hg_int.const_mul s).const_mul t)
  refine ⟨hint, ?_⟩
  rw [integral_add hG_int ((hg_int.const_mul s).const_mul t), integral_const_mul,
    integral_const_mul, hG_one, hg_zero]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The union of the supports of two integrable functions carries a `SigmaFinite` restriction of
`volume`, allowing Fubini's theorem without assuming `SigmaFinite volume` globally on `E`. -/
private lemma sigmaFinite_restrict_support_add {G g : E → ℝ}
    (hG_meas : Measurable G) (hg_meas : Measurable g)
    (hG_int : Integrable G volume) (hg_int : Integrable g volume) :
    SigmaFinite (volume.restrict {x : E | |G x| + |g x| ≠ 0}) := by
  let Z : Set E := {x : E | |G x| + |g x| = 0}
  let S : ℕ → Set E := fun n ↦ {x : E | ((n : ℝ) + 1)⁻¹ ≤ |G x| + |g x|} ∪ Z
  have hInt : Integrable (fun x ↦ |G x| + |g x|) volume := hG_int.abs.add hg_int.abs
  have hMeas : Measurable (fun x ↦ |G x| + |g x|) := by fun_prop
  have hZ_meas : MeasurableSet Z := measurableSet_eq_fun hMeas measurable_const
  refine ⟨⟨⟨S, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · have hSn_meas : MeasurableSet (S n) :=
      (measurableSet_le measurable_const hMeas).union hZ_meas
    rw [Measure.restrict_apply hSn_meas, union_inter_distrib_right,
      show Z ∩ {x : E | |G x| + |g x| ≠ 0} = ∅ by ext x; simp [Z], union_empty]
    refine lt_of_le_of_lt (measure_mono inter_subset_left) ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmul := mul_meas_ge_le_lintegral₀ (μ := volume)
      (ENNReal.measurable_ofReal.comp hMeas).aemeasurable (ENNReal.ofReal (((n : ℝ) + 1)⁻¹))
    have hne0 : ENNReal.ofReal (((n : ℝ) + 1)⁻¹) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.2 (inv_pos.2 hpos)
    have htop : ∫⁻ x, ENNReal.ofReal (|G x| + |g x|) < ∞ := by
      have hfin := hInt.2
      rw [hasFiniteIntegral_iff_eNorm] at hfin
      have hnn (x : E) : 0 ≤ |G x| + |g x| := add_nonneg (abs_nonneg _) (abs_nonneg _)
      simp_rw [← ofReal_norm, Real.norm_of_nonneg (hnn _)] at hfin
      exact hfin
    have hsub : {x : E | ((n : ℝ) + 1)⁻¹ ≤ |G x| + |g x|} ⊆
        {x : E | ENNReal.ofReal (((n : ℝ) + 1)⁻¹) ≤ ENNReal.ofReal (|G x| + |g x|)} :=
      fun _ hx ↦ ENNReal.ofReal_le_ofReal hx
    exact lt_of_le_of_lt (measure_mono hsub)
      (lt_of_le_of_lt ((ENNReal.le_div_iff_mul_le (Or.inl hne0)
        (Or.inl ENNReal.ofReal_ne_top)).2 (by simpa [mul_comm] using hmul))
        (ENNReal.div_lt_top htop.ne hne0))
  · ext x
    simp only [mem_iUnion, mem_union, mem_ofPred_eq, mem_univ, iff_true, S, Z]
    by_cases hx : |G x| + |g x| = 0
    · exact ⟨0, Or.inr hx⟩
    · have hpos : 0 < |G x| + |g x| :=
        lt_of_le_of_ne (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Ne.symm hx)
      obtain ⟨n, hn⟩ := exists_nat_gt ((|G x| + |g x|)⁻¹)
      refine ⟨n, Or.inl ?_⟩
      rw [inv_le_comm₀ (by positivity) hpos]
      linarith

/-- **Dynamic Benamou–Brenier local Wasserstein bound on a finite-dimensional normed space.**
Given a probability density `G` bounded below by `c_I > 0` on a measurable set `I`, an integrable
zero-mean perturbation `g` supported on `I` with `|g| ≤ c_I / 2`, a sign `s ∈ {1, -1}`, an
exponent `r ≥ 1`, and a measurable vector field `U` supported on `I` with `‖U‖ ^ r ∈ L¹` and
distributional divergence `div U = g`, the perturbed density `G + s • g` is a probability density
and satisfies `W_r^r(G + s g, G) ≤ (2 / c_I)^(r - 1) * ∫ ‖U‖^r`. -/
theorem local_wassersteinEDist_rpow_le_of_div
    {G g : E → ℝ} {I : Set E} {c_I s r : ℝ}
    (hI : MeasurableSet I) (hc_I : 0 < c_I)
    (hG_nonneg : ∀ x, 0 ≤ G x) (hG_int : Integrable G volume) (hG_one : ∫ x, G x = 1)
    (hGI : ∀ x ∈ I, c_I ≤ G x)
    (hg_int : Integrable g volume) (hg_supp : ∀ x ∉ I, g x = 0)
    (hg_zero : ∫ x, g x = 0) (hg_bound : ∀ x, |g x| ≤ c_I / 2)
    (hs : s ∈ ({1, -1} : Set ℝ)) (hr : 1 ≤ r)
    {U : E → E} (hU_meas : Measurable U) (hU_supp : ∀ x ∉ I, U x = 0)
    (hU_int : Integrable (fun x ↦ ‖U x‖ ^ r) volume)
    (hU_div : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, fderiv ℝ φ x (U x) = - ∫ x, φ x * g x) :
    ((∀ x, 0 ≤ (G + s • g) x) ∧ Integrable (G + s • g) volume ∧ ∫ x, (G + s • g) x = 1) ∧
      TauCeti.wassersteinEDist (ENNReal.ofReal r)
        (volume.withDensity fun x ↦ ENNReal.ofReal (G x + s * g x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (G x)) ^ r ≤
        ENNReal.ofReal ((2 / c_I) ^ (r - 1) * ∫ x, ‖U x‖ ^ r) := by
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  -- Step 1: `G + s • g` is a probability density.
  have h1_bnds := linearInterp_bounds hc_I hG_nonneg hGI hg_supp hg_bound hs
    (right_mem_Icc.2 zero_le_one)
  have h1_int := linearInterp_integrable_and_integral (t := 1) (s := s) hG_int hG_one hg_int hg_zero
  have h_dens : (∀ x, 0 ≤ (G + s • g) x) ∧ Integrable (G + s • g) volume ∧
      ∫ x, (G + s • g) x = 1 := by
    refine ⟨fun x ↦ by simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1_bnds.2 x, ?_, ?_⟩
    · have heq : (G + s • g) = fun x ↦ G x + 1 * (s * g x) := by
        ext x
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq]
      exact h1_int.1
    · simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1_int.2
  refine ⟨h_dens, ?_⟩
  -- Step 2: Replace `G, g` by measurable versions `G', g'` agreeing a.e., then build `ν_t`.
  let G' : E → ℝ := hG_int.1.mk G
  let g' : E → ℝ := hg_int.1.mk g
  have hG'_meas : Measurable G' := hG_int.1.stronglyMeasurable_mk.measurable
  have hg'_meas : Measurable g' := hg_int.1.stronglyMeasurable_mk.measurable
  have hGG' : G =ᵐ[volume] G' := hG_int.1.ae_eq_mk
  have hgg' : g =ᵐ[volume] g' := hg_int.1.ae_eq_mk
  have hG'_int : Integrable G' volume := hG_int.congr hGG'
  have hg'_int : Integrable g' volume := hg_int.congr hgg'
  let ρ : ℝ → E → ℝ := fun t x ↦ G x + t * (s * g x)
  let ρ' : ℝ → E → ℝ := fun t x ↦ G' x + t * (s * g' x)
  have hρ'_meas : Measurable (Function.uncurry ρ') :=
    (hG'_meas.comp measurable_snd).add
      (measurable_fst.mul (measurable_const.mul (hg'_meas.comp measurable_snd)))
  have hρ_ae (t : ℝ) : ρ t =ᵐ[volume] ρ' t := by
    filter_upwards [hGG', hgg'] with x hx1 hx2
    simp [ρ, ρ', hx1, hx2]
  have hρ'_fin (t : ℝ) : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (ρ' t x)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hdom : Integrable (fun x ↦ G x + |t| * |g x|) volume :=
      hG_int.add (hg_int.abs.const_mul |t|)
    have hdom_lt : ∫⁻ x, ENNReal.ofReal (G x + |t| * |g x|) < ∞ := by
      have hnn (x : E) : 0 ≤ G x + |t| * |g x| :=
        add_nonneg (hG_nonneg x) (mul_nonneg (abs_nonneg t) (abs_nonneg (g x)))
      have hfin := hdom.2
      rw [hasFiniteIntegral_iff_eNorm] at hfin
      simp_rw [← ofReal_norm, Real.norm_of_nonneg (hnn _)] at hfin
      exact hfin
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hdom_lt
    filter_upwards [hρ_ae t] with x hx
    rw [← hx]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : t * (s * g x) ≤ |t| * |g x| := by
      calc t * (s * g x) ≤ |t * (s * g x)| := le_abs_self _
        _ = |t| * (|s| * |g x|) := by simp [abs_mul]
        _ = |t| * |g x| := by rw [hs_abs, one_mul]
    linarith
  let ν : ℝ → FiniteMeasure E := fun t ↦
    ⟨volume.withDensity fun x ↦ ENNReal.ofReal (ρ' t x), hρ'_fin t⟩
  have hν_coe (t : ℝ) : (ν t : Measure E) = volume.withDensity fun x ↦ ENNReal.ofReal (ρ t x) := by
    change volume.withDensity (fun x ↦ ENNReal.ofReal (ρ' t x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x))
    exact withDensity_congr_ae ((hρ_ae t).symm.mono fun _ hx ↦ congrArg ENNReal.ofReal hx)
  have hν0 : (ν 0 : Measure E) = volume.withDensity fun x ↦ ENNReal.ofReal (G x) := by
    rw [hν_coe]
    simp [ρ]
  have hν1 : (ν 1 : Measure E) = volume.withDensity fun x ↦ ENNReal.ofReal (G x + s * g x) := by
    rw [hν_coe]
    simp [ρ]
  have hν_prob (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : IsProbabilityMeasure (ν t : Measure E) := by
    have hb := linearInterp_bounds hc_I hG_nonneg hGI hg_supp hg_bound hs ht
    have hi := linearInterp_integrable_and_integral (t := t) (s := s) hG_int hG_one hg_int hg_zero
    constructor
    rw [hν_coe, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi.1 (ae_of_all _ hb.2), hi.2, ENNReal.ofReal_one]
  -- Step 3: Narrow continuity of `ν` on `[0, 1]` via affine dependence of integrals.
  have hν_cont : ContinuousOn ν (Icc 0 1) := by
    intro t₀ ht₀
    rw [ContinuousWithinAt, FiniteMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have h_aff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ∫ x, f x ∂(ν t : Measure E) =
          (∫ x, G x * f x) + t * (s * ∫ x, g x * f x) := by
      have hb := linearInterp_bounds hc_I hG_nonneg hGI hg_supp hg_bound hs ht
      have hi := linearInterp_integrable_and_integral (t := t) (s := s) hG_int hG_one hg_int hg_zero
      change ∫ x, f x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (ρ' t x)) = _
      rw [integral_withDensity_eq_integral_toReal_smul
        (f := fun x ↦ ENNReal.ofReal (ρ' t x))
        (ENNReal.measurable_ofReal.comp (hρ'_meas.comp measurable_prodMk_left))
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hGf : Integrable (fun x ↦ G x * f x) volume :=
        (hG_int.bdd_mul f.continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ f.norm_coe_le_norm x)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
      have hgf : Integrable (fun x ↦ g x * f x) volume :=
        (hg_int.bdd_mul f.continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ f.norm_coe_le_norm x)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
      have hae : (fun x ↦ (ENNReal.ofReal (ρ' t x)).toReal • f x) =ᵐ[volume]
          fun x ↦ G x * f x + t * (s * (g x * f x)) := by
        filter_upwards [hρ_ae t] with x hx
        rw [← hx, ENNReal.toReal_ofReal (hb.2 x), smul_eq_mul]
        ring
      rw [integral_congr_ae hae, integral_add hGf ((hgf.const_mul s).const_mul t),
        integral_const_mul, integral_const_mul]
    have hlim : Tendsto (fun t : ℝ ↦ (∫ x, G x * f x) + t * (s * ∫ x, g x * f x))
        (nhdsWithin t₀ (Icc 0 1))
        (𝓝 ((∫ x, G x * f x) + t₀ * (s * ∫ x, g x * f x))) :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousWithinAt
    rw [h_aff t₀ ht₀]
    exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (h_aff t ht).symm)
  -- Step 4: Velocity field `v t x = -(s / ρ' t x) • U x` and a.e. flux identity.
  let v : ℝ → E → E := fun t x ↦ (-(s / ρ' t x)) • U x
  have hv_flux (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∀ᵐ x, ρ' t x • v t x = (-s) • U x := by
    filter_upwards [hρ_ae t] with x hx
    by_cases hxI : x ∈ I
    · have hpos : 0 < ρ' t x := by
        rw [← hx]
        exact lt_of_lt_of_le (half_pos hc_I)
          ((linearInterp_bounds hc_I hG_nonneg hGI hg_supp hg_bound hs ht).1 x hxI)
      simp only [v, smul_smul]
      congr 1
      field_simp [hpos.ne']
    · simp [v, hU_supp x hxI]
  -- Step 5: Action bound for `v` on `Ioo 0 1`.
  have hv_action_slice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ∫⁻ x, ‖v t x‖ₑ ^ r ∂(ν t : Measure E) ≤
        ENNReal.ofReal ((2 / c_I) ^ (r - 1) * ∫ x, ‖U x‖ ^ r) := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hb := linearInterp_bounds hc_I hG_nonneg hGI hg_supp hg_bound hs ht'
    change ∫⁻ x, ‖v t x‖ₑ ^ r ∂(volume.withDensity fun x ↦ ENNReal.ofReal (ρ' t x)) ≤ _
    have hρ't_meas : Measurable (ρ' t) := hρ'_meas.comp measurable_prodMk_left
    have hvt_meas : Measurable (v t) := (measurable_const.div hρ't_meas).neg.smul hU_meas
    rw [lintegral_withDensity_eq_lintegral_mul volume
      (f := fun x ↦ ENNReal.ofReal (ρ' t x))
      (g := fun x ↦ ‖v t x‖ₑ ^ r)
      (ENNReal.measurable_ofReal.comp hρ't_meas)
      (hvt_meas.eNorm.pow_const r)]
    have hpt : (fun x ↦ ENNReal.ofReal (ρ' t x) * ‖v t x‖ₑ ^ r) ≤ᵐ[volume]
        fun x ↦ ENNReal.ofReal ((2 / c_I) ^ (r - 1) * ‖U x‖ ^ r) := by
      filter_upwards [hρ_ae t] with x hx
      by_cases hxI : x ∈ I
      · have hρ_ge : c_I / 2 ≤ ρ' t x := hx ▸ hb.1 x hxI
        have hρ_pos : 0 < ρ' t x := lt_of_lt_of_le (half_pos hc_I) hρ_ge
        have hnorm_v : ‖v t x‖ = ‖U x‖ / ρ' t x := by
          simp only [v, norm_smul, Real.norm_eq_abs, abs_neg, abs_div, hs_abs,
            abs_of_pos hρ_pos, one_div, inv_mul_eq_div]
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le,
          ← ENNReal.ofReal_mul hρ_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hnorm_v, Real.div_rpow (norm_nonneg _) hρ_pos.le]
        have hpow_eq : ρ' t x * (‖U x‖ ^ r / ρ' t x ^ r) =
            (1 / ρ' t x) ^ (r - 1) * ‖U x‖ ^ r := by
          have hr1 : ρ' t x ^ r = ρ' t x * ρ' t x ^ (r - 1) := by
            conv_lhs => rw [show r = 1 + (r - 1) by ring]
            rw [Real.rpow_add hρ_pos, Real.rpow_one]
          rw [hr1, one_div, Real.inv_rpow hρ_pos.le]
          field_simp [hρ_pos.ne', (Real.rpow_pos_of_pos hρ_pos (r - 1)).ne']
        rw [hpow_eq]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) r)
        refine Real.rpow_le_rpow (by positivity) ?_ (sub_nonneg.2 hr)
        rw [div_le_div_iff₀ hρ_pos hc_I]
        linarith
      · simp [v, hU_supp x hxI, ENNReal.zero_rpow_of_pos hr_pos]
    calc ∫⁻ x, ENNReal.ofReal (ρ' t x) * ‖v t x‖ₑ ^ r
        ≤ ∫⁻ x, ENNReal.ofReal ((2 / c_I) ^ (r - 1) * ‖U x‖ ^ r) := lintegral_mono_ae hpt
      _ = ENNReal.ofReal ((2 / c_I) ^ (r - 1) * ∫ x, ‖U x‖ ^ r) := by
        have hint_c := hU_int.const_mul ((2 / c_I) ^ (r - 1))
        have hnn (x : E) : 0 ≤ (2 / c_I) ^ (r - 1) * ‖U x‖ ^ r :=
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (norm_nonneg _) _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_c (ae_of_all _ hnn),
          integral_const_mul]
  have hv_action :
      ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x, ‖v t x‖ₑ ^ r ∂(ν t : Measure E) ≤
        ENNReal.ofReal ((2 / c_I) ^ (r - 1) * ∫ x, ‖U x‖ ^ r) := by
    calc ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x, ‖v t x‖ₑ ^ r ∂(ν t : Measure E)
        ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal ((2 / c_I) ^ (r - 1) * ∫ x, ‖U x‖ ^ r) :=
          setLIntegral_mono' measurableSet_Ioo hv_action_slice
      _ = ENNReal.ofReal ((2 / c_I) ^ (r - 1) * ∫ x, ‖U x‖ ^ r) := by
        simp [Real.volume_Ioo]
  -- Step 6: Verify `TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v 0 1`.
  have hce : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v 0 1 := by
    let S : Set E := {x : E | |G' x| + |g' x| ≠ 0}
    have hS_meas : MeasurableSet S := by
      have hM : Measurable fun x : E ↦ |G' x| + |g' x| := by fun_prop
      exact (measurableSet_singleton 0).compl.preimage hM
    have hS_sf : SigmaFinite (volume.restrict S) :=
      sigmaFinite_restrict_support_add hG'_meas hg'_meas hG'_int hg'_int
    have hν_restrict (t : ℝ) :
        (ν t : Measure E) = (volume.restrict S).withDensity fun x ↦ ENNReal.ofReal (ρ' t x) := by
      ext A hA
      change (volume.withDensity fun x ↦ ENNReal.ofReal (ρ' t x)) A =
        ((volume.restrict S).withDensity fun x ↦ ENNReal.ofReal (ρ' t x)) A
      rw [withDensity_apply _ hA, withDensity_apply _ hA,
        Measure.restrict_restrict hA, ← lintegral_indicator hA,
        ← lintegral_indicator (hA.inter hS_meas)]
      congr 1 with x
      by_cases hx : x ∈ S
      · by_cases hxA : x ∈ A
        · simp [indicator_of_mem, hx, hxA]
        · simp [indicator_of_notMem, hxA]
      · have h0 : |G' x| + |g' x| = 0 := not_not.1 hx
        have hG0 : G' x = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (G' x), abs_nonneg (g' x)])
        have hg0 : g' x = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (G' x), abs_nonneg (g' x)])
        have hxAS : x ∉ A ∩ S := fun h ↦ hx h.2
        simp [indicator_of_notMem hxAS, ρ', hG0, hg0]
    have hI_fin : volume I < ∞ := by
      have hmul := mul_meas_ge_le_lintegral₀ (μ := volume)
        (ENNReal.measurable_ofReal.comp hG'_meas).aemeasurable (ENNReal.ofReal c_I)
      have hne0 : ENNReal.ofReal c_I ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hc_I
      have htop : ∫⁻ x, ENNReal.ofReal (G' x) < ∞ := by
        have hae : ∀ᵐ x, 0 ≤ G' x := hGG'.mono fun x hx ↦ hx ▸ hG_nonneg x
        have hnn : (fun x ↦ ENNReal.ofReal (G' x)) =ᵐ[volume] fun x ↦ ‖G' x‖ₑ := by
          filter_upwards [hae] with x hx
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
        rw [lintegral_congr_ae hnn]
        have hfin := hG'_int.2
        rwa [hasFiniteIntegral_iff_eNorm] at hfin
      have hsub : I ⊆ {x : E | G x ≠ G' x} ∪
          {x : E | ENNReal.ofReal c_I ≤ ENNReal.ofReal (G' x)} := by
        intro x hx
        by_cases hxeq : G x = G' x
        · exact Or.inr (ENNReal.ofReal_le_ofReal (hxeq ▸ hGI x hx))
        · exact Or.inl hxeq
      have hnull : volume {x : E | G x ≠ G' x} = 0 := ae_iff.1 hGG'
      have hunion :
          volume ({x : E | G x ≠ G' x} ∪
            {x : E | ENNReal.ofReal c_I ≤ ENNReal.ofReal (G' x)}) =
          volume {x : E | ENNReal.ofReal c_I ≤ ENNReal.ofReal (G' x)} :=
        le_antisymm ((measure_union_le _ _).trans (by simp [hnull]))
          (measure_mono Set.subset_union_right)
      refine lt_of_le_of_lt (measure_mono hsub) ?_
      rw [hunion]
      exact lt_of_le_of_lt ((ENNReal.le_div_iff_mul_le (Or.inl hne0)
        (Or.inl ENNReal.ofReal_ne_top)).2 (by rw [mul_comm]; exact hmul))
        (ENNReal.div_lt_top htop.ne hne0)
    have hU_norm_int : Integrable (fun x ↦ ‖U x‖) volume := by
      have hdom : Integrable (fun x ↦ I.indicator (fun _ ↦ (1 : ℝ)) x + ‖U x‖ ^ r) volume :=
        ((integrableOn_const (C := (1 : ℝ)) (hs := hI_fin.ne)).integrable_indicator hI).add hU_int
      refine hdom.mono' hU_meas.norm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      by_cases hxI : x ∈ I
      · rw [indicator_of_mem hxI]
        rcases le_or_gt ‖U x‖ 1 with h1 | h1
        · linarith [Real.rpow_nonneg (norm_nonneg (U x)) r]
        · have : ‖U x‖ ≤ ‖U x‖ ^ r := by
            conv_lhs => rw [← Real.rpow_one ‖U x‖]
            exact Real.rpow_le_rpow_of_exponent_le h1.le hr
          linarith
      · rw [indicator_of_notMem hxI, hU_supp x hxI]
        simp [Real.zero_rpow hr_pos.ne']
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Measurability of `t ↦ (ν t : Measure E)`.
      refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
      have heq : (fun t ↦ (ν t : Measure E) A) =
          fun t ↦ ∫⁻ x, ENNReal.ofReal (ρ' t x) ∂(volume.restrict (A ∩ S)) := by
        ext t
        rw [hν_restrict t, withDensity_apply _ hA, Measure.restrict_restrict hA]
      rw [heq]
      have : SigmaFinite (volume.restrict (A ∩ S)) := by
        rw [← Measure.restrict_restrict hA]
        exact Restrict.sigmaFinite (volume.restrict S) A
      exact (ENNReal.measurable_ofReal.comp hρ'_meas).lintegral_prod_right'
        (ν := volume.restrict (A ∩ S))
    · -- Joint measurability of `uncurry v`.
      refine Measurable.smul ?_ (hU_meas.comp measurable_snd)
      exact (measurable_const.div hρ'_meas).neg
    · -- Integrability of total mass over `(0, 1)`.
      have heq : EqOn (fun t ↦ (ν t : Measure E) univ) (fun _ ↦ 1) (Ioo 0 1) := by
        intro t ht
        have := hν_prob t (Ioo_subset_Icc_self ht)
        exact measure_univ
      rw [setLIntegral_congr_fun measurableSet_Ioo heq]
      simp [Real.volume_Ioo]
    · -- Integrability of `∫ ‖v_t‖ dν_t` over `(0, 1)`.
      have hslice_le (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
          ∫⁻ x, ‖v t x‖ₑ ∂(ν t : Measure E) ≤ ∫⁻ x, ‖U x‖ₑ := by
        have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
        change ∫⁻ x, ‖v t x‖ₑ ∂(volume.withDensity fun x ↦ ENNReal.ofReal (ρ' t x)) ≤ _
        have hρ't_meas : Measurable (ρ' t) := hρ'_meas.comp measurable_prodMk_left
        have hvt_meas : Measurable (v t) := (measurable_const.div hρ't_meas).neg.smul hU_meas
        rw [lintegral_withDensity_eq_lintegral_mul volume
          (f := fun x ↦ ENNReal.ofReal (ρ' t x))
          (g := fun x ↦ ‖v t x‖ₑ)
          (ENNReal.measurable_ofReal.comp hρ't_meas)
          hvt_meas.eNorm]
        refine lintegral_mono_ae ?_
        filter_upwards [hρ_ae t, hv_flux t ht'] with x hx hfl
        by_cases hxI : x ∈ I
        · have hρ_nn : 0 ≤ ρ' t x := by
            rw [← hx]
            exact (linearInterp_bounds hc_I hG_nonneg hGI hg_supp hg_bound hs ht').2 x
          dsimp only [Pi.mul_apply]
          rw [← abs_of_nonneg hρ_nn, ← Real.eNorm_eq_ofReal_abs, ← eNorm_smul, hfl,
            eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_neg, hs_abs, ENNReal.ofReal_one, one_mul]
        · simp [v, hU_supp x hxI]
      calc ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x, ‖v t x‖ₑ ∂(ν t : Measure E)
          ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ∫⁻ x, ‖U x‖ₑ :=
            setLIntegral_mono' measurableSet_Ioo hslice_le
        _ = ∫⁻ x, ‖U x‖ₑ := by simp [Real.volume_Ioo]
        _ < ∞ := by
          simpa only [hasFiniteIntegral_iff_eNorm, eNorm_norm] using hU_norm_int.2
    · -- Distributional continuity equation identity.
      intro φ hφ hφc hφs
      have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
      have hφ_diff : Differentiable ℝ φ := hφ1.differentiable one_ne_zero
      obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
      obtain ⟨CDφ, hCDφ⟩ :=
        (hφ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hφc.fderiv ℝ)
      have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
      have hCDφ0 : 0 ≤ CDφ := (norm_nonneg _).trans (hCDφ 0)
      have hop_bound (q : ℝ × E) : ‖fderiv ℝ φ q ((1 : ℝ), (0 : E))‖ ≤ CDφ := by
        calc ‖fderiv ℝ φ q ((1 : ℝ), (0 : E))‖
            ≤ ‖fderiv ℝ φ q‖ * ‖((1 : ℝ), (0 : E))‖ := (fderiv ℝ φ q).le_opNorm _
          _ ≤ CDφ * 1 := mul_le_mul (hCDφ q) (by simp [Prod.norm_def]) (norm_nonneg _) hCDφ0
          _ = CDφ := mul_one _
      -- Split each time slice into time-derivative and spatial-divergence parts.
      have hslice_eq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
          ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(ν t : Measure E) =
            (∫ x, ρ' t x * fderiv ℝ φ (t, x) (1, 0)) +
              ∫ x, φ (t, x) * (s * g' x) := by
        have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
        have hb := linearInterp_bounds hc_I hG_nonneg hGI hg_supp hg_bound hs ht'
        change ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂
          (volume.withDensity fun x ↦ ENNReal.ofReal (ρ' t x)) = _
        rw [integral_withDensity_eq_integral_toReal_smul
          (f := fun x ↦ ENNReal.ofReal (ρ' t x))
          (ENNReal.measurable_ofReal.comp (hρ'_meas.comp measurable_prodMk_left))
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        have h_ae :
            (fun x ↦ (ENNReal.ofReal (ρ' t x)).toReal • fderiv ℝ φ (t, x) (1, v t x)) =ᵐ[volume]
              fun x ↦ ρ' t x * fderiv ℝ φ (t, x) (1, 0) + (-s) * fderiv ℝ φ (t, x) (0, U x) := by
          filter_upwards [hρ_ae t, hv_flux t ht'] with x hx hfl
          have hρ_nn : 0 ≤ ρ' t x := hx ▸ hb.2 x
          change (ENNReal.ofReal (ρ' t x)).toReal • fderiv ℝ φ (t, x) (1, v t x) = _
          rw [ENNReal.toReal_ofReal hρ_nn, smul_eq_mul]
          have hsplit : (1, v t x) = ((1 : ℝ), (0 : E)) + ((0 : ℝ), v t x) := by simp
          have hsmul : ((0 : ℝ), (-s) • U x) = (-s) • ((0 : ℝ), U x) := by simp
          rw [hsplit, map_add, mul_add]
          congr 1
          rw [← smul_eq_mul, ← map_smul, Prod.smul_mk, smul_zero, hfl, hsmul, map_smul,
            smul_eq_mul]
        have h_term1 : Integrable (fun x ↦ ρ' t x * fderiv ℝ φ (t, x) (1, 0)) volume := by
          have hρ'_int : Integrable (ρ' t) volume :=
            (linearInterp_integrable_and_integral (t := t) (s := s)
              hG_int hG_one hg_int hg_zero).1.congr (hρ_ae t)
          have hcont : Continuous fun x ↦ fderiv ℝ φ (t, x) (1, 0) :=
            ((hφ1.continuous_fderiv one_ne_zero).comp
              (Continuous.prodMk_right t)).clm_apply continuous_const
          refine (hρ'_int.bdd_mul hcont.aestronglyMeasurable
            (ae_of_all _ fun x ↦ hop_bound (t, x))).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
        have h_term2 : Integrable (fun x ↦ (-s) * fderiv ℝ φ (t, x) (0, U x)) volume := by
          have hDφ_cont : Continuous fun x ↦ fderiv ℝ φ (t, x) :=
            (hφ1.continuous_fderiv one_ne_zero).comp (Continuous.prodMk_right t)
          have hmeas2 : Measurable fun x ↦ (-s) * fderiv ℝ φ (t, x) (0, U x) :=
            measurable_const.mul (isBoundedBilinearMap_apply.continuous.measurable.comp
              (hDφ_cont.measurable.prodMk (measurable_const.prodMk hU_meas)))
          refine (hU_norm_int.const_mul CDφ).mono' hmeas2.aestronglyMeasurable
            (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_neg, hs_abs, one_mul]
          calc ‖fderiv ℝ φ (t, x) ((0 : ℝ), U x)‖
              ≤ ‖fderiv ℝ φ (t, x)‖ * ‖((0 : ℝ), U x)‖ := (fderiv ℝ φ (t, x)).le_opNorm _
            _ ≤ CDφ * ‖U x‖ :=
              mul_le_mul (hCDφ _) (by simp [Prod.norm_def]) (norm_nonneg _) hCDφ0
        rw [integral_congr_ae h_ae, integral_add h_term1 h_term2]
        congr 1
        have hφt_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ φ (t, y)) :=
          hφ.comp (contDiff_const.prodMk contDiff_id)
        have hφt_supp : HasCompactSupport (fun y ↦ φ (t, y)) := by
          refine IsCompact.of_isClosed_subset (hφc.isCompact.image continuous_snd)
            (isClosed_tsupport _) (closure_minimal ?_ (hφc.isCompact.image continuous_snd).isClosed)
          rintro y hy
          exact ⟨(t, y), subset_tsupport φ hy, rfl⟩
        have hfderiv_eq (x : E) :
            fderiv ℝ (fun y ↦ φ (t, y)) x (U x) = fderiv ℝ φ (t, x) (0, U x) := by
          have hcomp := ((hφ_diff (t, x)).hasFDerivAt.comp x
            (hasFDerivAt_prodMk_right t x)).fderiv
          change fderiv ℝ (φ ∘ Prod.mk t) x (U x) = _
          rw [hcomp, ContinuousLinearMap.comp_apply]
          simp
        have hdiv_t : ∫ x, fderiv ℝ φ (t, x) (0, U x) = - ∫ x, φ (t, x) * g' x := by
          simp_rw [← hfderiv_eq]
          rw [hU_div _ hφt_smooth hφt_supp]
          congr 1
          refine integral_congr_ae ?_
          filter_upwards [hgg'] with x hx
          rw [hx]
        rw [integral_const_mul, hdiv_t, neg_mul_neg, ← integral_const_mul]
        congr 1 with x
        ring
      -- Integrate over `t ∈ Ioo 0 1`, restrict space to `S`, and apply Fubini + 1D IBP.
      have hM_int : Integrable (fun x ↦ |G' x| + |g' x|) volume := hG'_int.abs.add hg'_int.abs
      have hρ_dom (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (x : E) :
          |ρ' t x| ≤ |G' x| + |g' x| := by
        have ht_le : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        calc |G' x + t * (s * g' x)| ≤ |G' x| + |t * (s * g' x)| := abs_add_le _ _
          _ = |G' x| + |t| * (|s| * |g' x|) := by simp [abs_mul]
          _ = |G' x| + |t| * |g' x| := by rw [hs_abs, one_mul]
          _ ≤ |G' x| + 1 * |g' x| :=
            add_le_add_right (mul_le_mul_of_nonneg_right ht_le (abs_nonneg _)) _
          _ = |G' x| + |g' x| := by rw [one_mul]
      have hint_part1 :
          IntegrableOn (fun t ↦ ∫ x, ρ' t x * fderiv ℝ φ (t, x) (1, 0)) (Ioo 0 1) := by
        refine (integrableOn_const
          (C := (∫ x, |G' x| + |g' x|) * CDφ) (hs := measure_Ioo_lt_top.ne)).mono' ?_ ?_
        · have hmeas_prod : Measurable fun q : ℝ × E ↦ ρ' q.1 q.2 * fderiv ℝ φ q (1, 0) :=
            hρ'_meas.mul
              (((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable)
          have hsub : ∀ t, ∫ x, ρ' t x * fderiv ℝ φ (t, x) (1, 0) =
              ∫ x in S, ρ' t x * fderiv ℝ φ (t, x) (1, 0) := by
            intro t
            refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
            have h0 : |G' x| + |g' x| = 0 := not_not.1 hx
            have hG0 : G' x = 0 :=
              abs_eq_zero.1 (by linarith [abs_nonneg (G' x), abs_nonneg (g' x)])
            have hg0 : g' x = 0 :=
              abs_eq_zero.1 (by linarith [abs_nonneg (G' x), abs_nonneg (g' x)])
            simp [ρ', hG0, hg0]
          simp_rw [hsub]
          exact hmeas_prod.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hdom : Integrable (fun x ↦ (|G' x| + |g' x|) * CDφ) volume := hM_int.mul_const CDφ
          refine (norm_integral_le_of_norm_le hdom (ae_of_all _ fun x ↦ ?_)).trans_eq ?_
          · rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hρ_dom t ht x) (hop_bound (t, x)) (abs_nonneg _)
              (add_nonneg (abs_nonneg _) (abs_nonneg _))
          · rw [integral_mul_const]
      have hint_part2 : IntegrableOn (fun t ↦ ∫ x, φ (t, x) * (s * g' x)) (Ioo 0 1) := by
        refine (integrableOn_const
          (C := Cφ * ∫ x, |g' x|) (hs := measure_Ioo_lt_top.ne)).mono' ?_ ?_
        · have hmeas_prod : Measurable fun q : ℝ × E ↦ φ q * (s * g' q.2) :=
            hφ.continuous.measurable.mul (measurable_const.mul (hg'_meas.comp measurable_snd))
          have hsub : ∀ t, ∫ x, φ (t, x) * (s * g' x) = ∫ x in S, φ (t, x) * (s * g' x) := by
            intro t
            refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
            have h0 : |G' x| + |g' x| = 0 := not_not.1 hx
            have hg0 : g' x = 0 :=
              abs_eq_zero.1 (by linarith [abs_nonneg (G' x), abs_nonneg (g' x)])
            simp [hg0]
          simp_rw [hsub]
          exact hmeas_prod.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
          have hdom : Integrable (fun x ↦ Cφ * |g' x|) volume := hg'_int.abs.const_mul Cφ
          refine (norm_integral_le_of_norm_le hdom (ae_of_all _ fun x ↦ ?_)).trans_eq ?_
          · rw [Real.norm_eq_abs, abs_mul, abs_mul, hs_abs, one_mul]
            exact mul_le_mul_of_nonneg_right (hCφ (t, x)) (abs_nonneg _)
          · rw [integral_const_mul]
      rw [setIntegral_congr_fun measurableSet_Ioo hslice_eq,
        integral_add hint_part1 hint_part2]
      -- Swap integrals on both terms using `SigmaFinite (volume.restrict S)`.
      have hprod_sf : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
        ⟨by simp [Real.volume_Ioo]⟩
      have hF1_int : Integrable (fun q : ℝ × E ↦ ρ' q.1 q.2 * fderiv ℝ φ q (1, 0))
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict S)) := by
        have hmeas_prod : Measurable fun q : ℝ × E ↦ ρ' q.1 q.2 * fderiv ℝ φ q (1, 0) :=
          hρ'_meas.mul
            (((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable)
        have hdom_prod : Integrable (fun q : ℝ × E ↦ (1 : ℝ) * ((|G' q.2| + |g' q.2|) * CDφ))
            ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict S)) :=
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mul_prod
            (hM_int.mul_const CDφ).integrableOn
        refine hdom_prod.mono' hmeas_prod.aestronglyMeasurable ?_
        have hq_fst :
            ∀ᵐ q ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict S)), q.1 ∈ Ioo 0 1 :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
        filter_upwards [hq_fst] with q hq
        rw [Real.norm_eq_abs, abs_mul, one_mul]
        exact mul_le_mul (hρ_dom q.1 hq q.2) (hop_bound q) (abs_nonneg _)
          (add_nonneg (abs_nonneg _) (abs_nonneg _))
      have hF2_int : Integrable (fun q : ℝ × E ↦ φ q * (s * g' q.2))
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict S)) := by
        have hmeas_prod : Measurable fun q : ℝ × E ↦ φ q * (s * g' q.2) :=
          hφ.continuous.measurable.mul (measurable_const.mul (hg'_meas.comp measurable_snd))
        have hdom_prod : Integrable (fun q : ℝ × E ↦ (1 : ℝ) * (Cφ * |g' q.2|))
            ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict S)) :=
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mul_prod
            (hg'_int.abs.const_mul Cφ).integrableOn
        refine hdom_prod.mono' hmeas_prod.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, hs_abs, one_mul, one_mul]
        exact mul_le_mul_of_nonneg_right (hCφ q) (abs_nonneg _)
      have hsub1 (t : ℝ) : ∫ x, ρ' t x * fderiv ℝ φ (t, x) (1, 0) =
          ∫ x in S, ρ' t x * fderiv ℝ φ (t, x) (1, 0) := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
        have h0 : |G' x| + |g' x| = 0 := not_not.1 hx
        have hG0 : G' x = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (G' x), abs_nonneg (g' x)])
        have hg0 : g' x = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (G' x), abs_nonneg (g' x)])
        simp [ρ', hG0, hg0]
      have hsub2 (t : ℝ) : ∫ x, φ (t, x) * (s * g' x) = ∫ x in S, φ (t, x) * (s * g' x) := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
        have h0 : |G' x| + |g' x| = 0 := not_not.1 hx
        have hg0 : g' x = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (G' x), abs_nonneg (g' x)])
        simp [hg0]
      simp_rw [hsub1, hsub2]
      rw [integral_integral_swap (f := fun t x ↦ ρ' t x * fderiv ℝ φ (t, x) (1, 0)) hF1_int,
        integral_integral_swap (f := fun t x ↦ φ (t, x) * (s * g' x)) hF2_int,
        ← integral_add hF1_int.integral_prod_right hF2_int.integral_prod_right]
      refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      -- 1D integration by parts in `t ∈ (0, 1)` for fixed `x`.
      have hφ0 : φ (0, x) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
        have := (hφs h).1
        simp at this
      have hφ1_end : φ (1, x) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
        have := (hφs h).1
        simp at this
      have hderiv_t (t : ℝ) :
          HasDerivAt (fun r ↦ φ (r, x)) (fderiv ℝ φ (t, x) (1, 0)) t := by
        have h1 : HasDerivAt (fun r : ℝ ↦ (r, x)) ((1 : ℝ), (0 : E)) t :=
          (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
        exact (hφ_diff (t, x)).hasFDerivAt.comp_hasDerivAt t h1
      have hderiv_ρ (t : ℝ) : HasDerivAt (fun r ↦ ρ' r x) (s * g' x) t := by
        simpa [ρ'] using ((hasDerivAt_id' t).mul_const (s * g' x)).const_add (G' x)
      have hcont_t : Continuous fun r : ℝ ↦ fderiv ℝ φ (r, x) (1, 0) :=
        ((hφ1.continuous_fderiv one_ne_zero).comp
          (Continuous.prodMk_left x)).clm_apply continuous_const
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun r ↦ ρ' r x) (v := fun r ↦ φ (r, x))
        (u' := fun _ ↦ s * g' x) (v' := fun r ↦ fderiv ℝ φ (r, x) (1, 0))
        (fun t _ ↦ hderiv_ρ t) (fun t _ ↦ hderiv_t t)
        intervalIntegrable_const (hcont_t.intervalIntegrable 0 1)
      rw [hφ1_end, hφ0, mul_zero, mul_zero, sub_self, zero_sub] at hibp
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_of_le zero_le_one, hibp]
      have hmul_comm : (∫ t in (0 : ℝ)..1, (s * g' x) * φ (t, x)) =
          ∫ t in (0 : ℝ)..1, φ (t, x) * (s * g' x) := by
        refine intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
      rw [hmul_comm, neg_add_cancel]
      rfl
  -- Step 7: Apply Benamou–Brenier lower bound `wassersteinEDist_rpow_le` and symmetry.
  have : IsProbabilityMeasure (ν 0 : Measure E) := hν_prob 0 (left_mem_Icc.2 zero_le_one)
  have hbb := hce.wassersteinEDist_rpow_le hν_cont zero_le_one
    (ENNReal.one_le_ofReal.2 hr) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr_pos.le, sub_zero, Real.one_rpow, ENNReal.ofReal_one,
    one_mul, hν0, hν1] at hbb
  rw [TauCeti.wassersteinEDist_comm measurable_edist]
  exact hbb.trans hv_action

end GeneralNormedSpace

section MultivariateBox

/-- A `C¹` function on `Fin p → ℝ` vanishing outside the open coordinate box `∏ j, (a_j, b_j)` has
zero integral for each partial derivative `∂_j F`. -/
private lemma integral_fderiv_piSingle_eq_zero_of_box {p : ℕ} {a b : Fin p → ℝ}
    {F : (Fin p → ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    (hF_supp : ∀ z : Fin p → ℝ, (∃ j : Fin p, z j ∉ Ioo (a j) (b j)) → F z = 0)
    (j : Fin p) :
    ∫ z : Fin p → ℝ, fderiv ℝ F z (Pi.single j 1) = 0 := by
  cases p with
  | zero => exact Fin.elim0 j
  | succ n =>
    have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
    let ψ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
    have hF_int : Integrable (fun z : Fin (n + 1) → ℝ ↦ fderiv ℝ F z (Pi.single j 1)) volume := by
      have hbox_comp : IsCompact (Set.univ.pi fun i : Fin (n + 1) ↦ Icc (a i) (b i)) :=
        isCompact_univ_pi fun _ ↦ isCompact_Icc
      have hsupp_sub : tsupport F ⊆ Set.univ.pi fun i : Fin (n + 1) ↦ Icc (a i) (b i) := by
        refine closure_minimal (fun z hz ↦ ?_) hbox_comp.isClosed
        rw [Set.mem_pi]
        intro i _
        by_contra hi
        exact hz (hF_supp z ⟨i, fun hioo ↦ hi (Ioo_subset_Icc_self hioo)⟩)
      have hFc : HasCompactSupport F :=
        IsCompact.of_isClosed_subset hbox_comp (isClosed_tsupport F) hsupp_sub
      have hcont : Continuous fun z : Fin (n + 1) → ℝ ↦ fderiv ℝ F z (Pi.single j 1) :=
        (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.comp_left
          (g := fun L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) (hFc.fderiv ℝ) rfl)
    have hF_int_prod :
        Integrable (fun x : ℝ × (Fin n → ℝ) ↦ fderiv ℝ F (ψ.symm x) (Pi.single j 1))
          (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp.symm.integrable_comp_emb ψ.symm.measurableEmbedding).2 hF_int
    rw [← hmp.symm.integral_comp' (g := fun w ↦ fderiv ℝ F w (Pi.single j 1)),
      Measure.volume_eq_prod (α := ℝ) (β := Fin n → ℝ),
      integral_prod _ hF_int_prod, integral_integral_swap hF_int_prod]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
    have hins_apply (t : ℝ) : ψ.symm (t, y) = j.insertNth t y := rfl
    simp_rw [hins_apply]
    have hins_eq : (fun r : ℝ ↦ (j.insertNth r y : Fin (n + 1) → ℝ)) =
        fun r : ℝ ↦ r • Pi.single j 1 + j.insertNth (0 : ℝ) y := by
      funext r
      funext i
      by_cases hij : i = j
      · subst hij
        simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        simp [Fin.succAbove_ne]
    have hins_deriv (t : ℝ) :
        HasDerivAt (fun r : ℝ ↦ (j.insertNth r y : Fin (n + 1) → ℝ)) (Pi.single j 1) t := by
      rw [hins_eq]
      simpa using ((hasDerivAt_id' t).smul_const (Pi.single j 1)).add_const
        (j.insertNth (0 : ℝ) y)
    by_cases hab : a j < b j
    · have hderiv (t : ℝ) :
          HasDerivAt (fun r : ℝ ↦ F (j.insertNth r y))
            (fderiv ℝ F (j.insertNth t y) (Pi.single j 1)) t :=
        (hF_diff (j.insertNth t y)).hasFDerivAt.comp_hasDerivAt t (hins_deriv t)
      have hvanish (t : ℝ) (ht : t ∉ Ioo (a j) (b j)) : F (j.insertNth t y) = 0 :=
        hF_supp (j.insertNth t y) ⟨j, by simpa using ht⟩
      have hderiv_zero (t : ℝ) (ht : t ∉ Icc (a j) (b j)) :
          fderiv ℝ F (j.insertNth t y) (Pi.single j 1) = 0 := by
        have ht_open : IsOpen (Icc (a j) (b j))ᶜ := isClosed_Icc.isOpen_compl
        have hev : (fun r ↦ F (j.insertNth r y)) =ᶠ[𝓝 t] 0 := by
          filter_upwards [ht_open.mem_nhds ht] with r hr
          exact hvanish r fun hioo ↦ hr (Ioo_subset_Icc_self hioo)
        exact (hderiv t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
      have hins_cont : Continuous fun t : ℝ ↦ (j.insertNth t y : Fin (n + 1) → ℝ) :=
        Differentiable.continuous fun t ↦ (hins_deriv t).differentiableAt
      have hcont_t : Continuous fun t : ℝ ↦ fderiv ℝ F (j.insertNth t y) (Pi.single j 1) :=
        ((hF.continuous_fderiv one_ne_zero).comp hins_cont).clm_apply continuous_const
      have hcompl_zero : ∀ t ∈ (Ioc (a j) (b j))ᶜ,
          fderiv ℝ F (j.insertNth t y) (Pi.single j 1) = 0 := by
        intro t ht
        by_cases hta : t = a j
        · subst hta
          by_contra hne
          have hopen : IsOpen {r : ℝ | fderiv ℝ F (j.insertNth r y) (Pi.single j 1) ≠ 0} :=
            isOpen_ne_fun hcont_t continuous_const
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen (a j) hne
          have hlt : a j - δ / 2 ∈ Metric.ball (a j) δ := by
            rw [Metric.mem_ball, Real.dist_eq]
            simp [abs_of_pos (half_pos hδ), half_lt_self hδ]
          exact hball hlt (hderiv_zero (a j - δ / 2) (by simp [half_pos hδ]))
        · exact hderiv_zero t fun hcc ↦ ht ⟨hcc.1.lt_of_ne (Ne.symm hta), hcc.2⟩
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (a j) (b j)) hcompl_zero,
        ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
          (hcont_t.intervalIntegrable (a j) (b j)),
        hvanish (b j) (by simp), hvanish (a j) (by simp), sub_self]
      rfl
    · have hzero_all (t : ℝ) : fderiv ℝ F (j.insertNth t y) (Pi.single j 1) = 0 := by
        have hF0 : (fun r ↦ F (j.insertNth r y)) = 0 := by
          ext r
          exact hF_supp _ ⟨j, by simp [Ioo_eq_empty hab]⟩
        have hd0 : HasDerivAt (fun r ↦ F (j.insertNth r y)) 0 t := by
          rw [hF0]
          exact hasDerivAt_const t (0 : ℝ)
        exact ((hF_diff (j.insertNth t y)).hasFDerivAt.comp_hasDerivAt t (hins_deriv t)).unique hd0
      simp [hzero_all]

/-- **Multivariate local `W_{q,r}` bound on a box (`GPT.tex:509-542`, Lemma 3.2).**
Let `G` be a probability density on `LpVec q p` (`ℝ^p` with the `ℓ_q` norm, `1 ≤ q ≤ ∞`) bounded
below by `c_I > 0` on the coordinate box `I = {x | ∀ j, x j ∈ [a_j, b_j]}`, and let `g ∈ L¹` be
supported on `I` with `∫ g = 0` and `|g| ≤ c_I / 2`. For `r ≥ 1`, `s ∈ {1, -1}`, and any `C¹`
vector field `U : LpVec q p → LpVec q p` supported in `I` with
`∑ j, ∂_j U_j = g`, `G + s • g` is a probability density and
`W_{q,r}^r(G + s g, G) ≤ (2 / c_I)^(r - 1) * ∫ ‖U(x)‖_q^r dx`. -/
theorem local_wassersteinEDist_rpow_le_box
    {p : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] {a b : Fin p → ℝ}
    {G g : LpVec q p → ℝ} {c_I s r : ℝ}
    (hc_I : 0 < c_I)
    (hG_nonneg : ∀ x, 0 ≤ G x) (hG_int : Integrable G (lebLp q p))
    (hG_one : ∫ x, G x ∂(lebLp q p) = 1)
    (hGI : ∀ x ∈ {x : LpVec q p | ∀ j : Fin p, x j ∈ Set.Icc (a j) (b j)}, c_I ≤ G x)
    (hg_int : Integrable g (lebLp q p))
    (hg_supp : ∀ x ∉ {x : LpVec q p | ∀ j : Fin p, x j ∈ Set.Icc (a j) (b j)}, g x = 0)
    (hg_zero : ∫ x, g x ∂(lebLp q p) = 0)
    (hg_bound : ∀ x, |g x| ≤ c_I / 2)
    (hs : s ∈ ({1, -1} : Set ℝ)) (hr : 1 ≤ r)
    {U : LpVec q p → LpVec q p} (hU_diff : ContDiff ℝ 1 U)
    (hU_supp : ∀ x ∉ {x : LpVec q p | ∀ j : Fin p, x j ∈ Set.Icc (a j) (b j)}, U x = 0)
    (hU_div : ∀ x, ∑ j : Fin p, fderiv ℝ (fun y ↦ U y j) x (PiLp.single (p := q) j 1) = g x) :
    ((∀ x, 0 ≤ (G + s • g) x) ∧ Integrable (G + s • g) (lebLp q p) ∧
        ∫ x, (G + s • g) x ∂(lebLp q p) = 1) ∧
      TauCeti.wassersteinEDist (ENNReal.ofReal r)
        ((lebLp q p).withDensity fun x ↦ ENNReal.ofReal (G x + s * g x))
        ((lebLp q p).withDensity fun x ↦ ENNReal.ofReal (G x)) ^ r ≤
        ENNReal.ofReal ((2 / c_I) ^ (r - 1) * ∫ x, ‖U x‖ ^ r ∂(lebLp q p)) := by
  let I : Set (LpVec q p) := {x : LpVec q p | ∀ j : Fin p, x j ∈ Set.Icc (a j) (b j)}
  let e : (Fin p → ℝ) ≃L[ℝ] LpVec q p :=
    (PiLp.continuousLinearEquiv q ℝ (fun _ : Fin p ↦ ℝ)).symm
  have he_apply (z : Fin p → ℝ) : e z = WithLp.toLp q z := rfl
  have he_symm_apply (x : LpVec q p) : e.symm x = WithLp.ofLp x := rfl
  have he_homeo (x : LpVec q p) : e.symm.toHomeomorph x = WithLp.ofLp x := rfl
  have hI_eq_preimage : I = e.symm ⁻¹' (Set.univ.pi fun j : Fin p ↦ Set.Icc (a j) (b j)) := by
    ext x
    simp only [I, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq, Set.mem_preimage,
      he_symm_apply]
  have hI_meas : MeasurableSet I := by
    rw [hI_eq_preimage]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage e.symm.continuous.measurable
  have hI_comp : IsCompact I := by
    rw [hI_eq_preimage]
    exact e.symm.toHomeomorph.isCompact_preimage.2 (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hint_eq : interior I = {x : LpVec q p | ∀ j : Fin p, x j ∈ Set.Ioo (a j) (b j)} := by
    rw [hI_eq_preimage]
    change interior (e.symm.toHomeomorph ⁻¹' (Set.univ.pi fun j : Fin p ↦ Set.Icc (a j) (b j))) = _
    rw [← e.symm.toHomeomorph.preimage_interior, interior_pi_set (Set.toFinite Set.univ)]
    ext x
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, interior_Icc, Set.mem_ofPred_eq,
      Set.mem_preimage, he_homeo]
  have hU_supp_int : ∀ x ∉ interior I, U x = 0 := by
    intro x hx
    by_contra hne
    have hopen : IsOpen {y : LpVec q p | U y ≠ 0} :=
      isOpen_ne_fun hU_diff.continuous continuous_const
    have hsub : {y : LpVec q p | U y ≠ 0} ⊆ I := by
      intro y hy
      by_contra hyI
      exact hy (hU_supp y hyI)
    exact hx (interior_maximal hsub hopen hne)
  have hU_comp : HasCompactSupport U := by
    refine IsCompact.of_isClosed_subset hI_comp (isClosed_tsupport U)
      (closure_minimal (fun x hx ↦ ?_) hI_comp.isClosed)
    by_contra hxI
    exact hx (hU_supp x hxI)
  have hU_int : Integrable (fun x ↦ ‖U x‖ ^ r) (lebLp q p) := by
    have hcont : Continuous fun x : LpVec q p ↦ ‖U x‖ ^ r :=
      hU_diff.continuous.norm.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hr)
    obtain ⟨M, hM⟩ := hU_diff.continuous.bounded_above_of_compact_support hU_comp
    have hI_leb_fin : (lebLp q p) I < ∞ := by
      rw [lebLp_eq_map_pi, Measure.map_apply (WithLp.measurable_toLp q _) hI_meas]
      have hpre : WithLp.toLp q ⁻¹' I = Set.univ.pi fun j : Fin p ↦ Set.Icc (a j) (b j) := by
        ext z
        simp only [I, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq,
          Set.mem_preimage]
      rw [hpre]
      exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
    have hdom : Integrable (fun x : LpVec q p ↦ I.indicator (fun _ ↦ M ^ r) x) (lebLp q p) :=
      (integrableOn_const (C := M ^ r) (hs := hI_leb_fin.ne)).integrable_indicator hI_meas
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
    by_cases hxI : x ∈ I
    · rw [indicator_of_mem hxI]
      exact Real.rpow_le_rpow (norm_nonneg _) (hM x) (zero_le_one.trans hr)
    · rw [indicator_of_notMem hxI, hU_supp x hxI, norm_zero,
        Real.zero_rpow (zero_lt_one.trans_le hr).ne']
  -- Verify distributional divergence on `(LpVec q p, lebLp q p)` by transferring to `Fin p → ℝ`.
  have hU_div_dist : ∀ φ : LpVec q p → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, fderiv ℝ φ x (U x) ∂(lebLp q p) = - ∫ x, φ x * g x ∂(lebLp q p) := by
    intro φ hφ hφc
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hφ_diff : Differentiable ℝ φ := hφ1.differentiable one_ne_zero
    have hU_diff' : Differentiable ℝ U := hU_diff.differentiable one_ne_zero
    have hleb : lebLp q p = (volume : Measure (Fin p → ℝ)).map e := lebLp_eq_map_pi q p
    have hcont_lhs : Continuous fun x : LpVec q p ↦ fderiv ℝ φ x (U x) :=
      (hφ1.continuous_fderiv one_ne_zero).clm_apply hU_diff.continuous
    have hmeas_rhs : AEStronglyMeasurable (fun x : LpVec q p ↦ φ x * g x) (lebLp q p) :=
      hφ.continuous.aestronglyMeasurable.mul hg_int.1
    rw [hleb, integral_map e.continuous.measurable.aemeasurable hcont_lhs.aestronglyMeasurable,
      integral_map e.continuous.measurable.aemeasurable
        (by rwa [← hleb])]
    let φ₀ : (Fin p → ℝ) → ℝ := φ ∘ e
    let U₀ : (Fin p → ℝ) → (Fin p → ℝ) := fun z ↦ e.symm (U (e z))
    let g₀ : (Fin p → ℝ) → ℝ := g ∘ e
    have hφ₀_c1 : ContDiff ℝ 1 φ₀ := hφ1.comp e.contDiff
    have hφ₀_diff : Differentiable ℝ φ₀ := hφ₀_c1.differentiable one_ne_zero
    have hU₀_c1 : ContDiff ℝ 1 U₀ := e.symm.contDiff.comp (hU_diff.comp e.contDiff)
    have hU₀_diff : Differentiable ℝ U₀ := hU₀_c1.differentiable one_ne_zero
    have hchain_lhs (z : Fin p → ℝ) :
        fderiv ℝ φ (e z) (U (e z)) = fderiv ℝ φ₀ z (U₀ z) := by
      have h1 : fderiv ℝ φ₀ z = (fderiv ℝ φ (e z)).comp (e : (Fin p → ℝ) →L[ℝ] LpVec q p) :=
        ((hφ_diff (e z)).hasFDerivAt.comp z e.hasFDerivAt).fderiv
      simp [h1, U₀]
    have hchain_coord (j : Fin p) (z : Fin p → ℝ) :
        fderiv ℝ (fun w ↦ U₀ w j) z (Pi.single j 1) =
          fderiv ℝ (fun y ↦ U y j) (e z) (PiLp.single (p := q) j 1) := by
      have heq : (fun w ↦ U₀ w j) = (fun y ↦ U y j) ∘ e := rfl
      have hcoord_diff : Differentiable ℝ (fun y : LpVec q p ↦ U y j) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j).differentiable.comp
          (e.symm.differentiable.comp hU_diff'))
      have h1 : fderiv ℝ (fun w ↦ U₀ w j) z =
          (fderiv ℝ (fun y ↦ U y j) (e z)).comp (e : (Fin p → ℝ) →L[ℝ] LpVec q p) := by
        rw [heq]
        exact ((hcoord_diff (e z)).hasFDerivAt.comp z e.hasFDerivAt).fderiv
      have he_single : (e : (Fin p → ℝ) →L[ℝ] LpVec q p) (Pi.single j 1) =
          PiLp.single (p := q) j 1 := by
        ext i
        simp [e, PiLp.single_apply]
      rw [h1, ContinuousLinearMap.comp_apply, he_single]
    have hprod_id (z : Fin p → ℝ) :
        ∑ j : Fin p, fderiv ℝ (fun w ↦ φ₀ w * U₀ w j) z (Pi.single j 1) =
          φ₀ z * g₀ z + fderiv ℝ φ₀ z (U₀ z) := by
      have hcoord_u (j : Fin p) : Differentiable ℝ (fun w ↦ U₀ w j) :=
        (differentiable_pi.1 hU₀_diff) j
      have hterm (j : Fin p) :
          fderiv ℝ (fun w ↦ φ₀ w * U₀ w j) z (Pi.single j 1) =
            φ₀ z * fderiv ℝ (fun w ↦ U₀ w j) z (Pi.single j 1) +
              U₀ z j * fderiv ℝ φ₀ z (Pi.single j 1) := by
        have hmul := ((hφ₀_diff z).hasFDerivAt.mul ((hcoord_u j z).hasFDerivAt)).fderiv
        change (fderiv ℝ (φ₀ * fun w ↦ U₀ w j) z) (Pi.single j 1) = _
        rw [hmul]
        simp [mul_comm]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hchain_coord, hU_div, g₀,
        Function.comp_apply]
      congr 1
      have hbasis : U₀ z = ∑ j : Fin p, U₀ z j • Pi.single j 1 := by
        rw [pi_eq_sum_univ (U₀ z)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        funext k
        simp [Pi.single_apply, eq_comm]
      conv_rhs => rw [hbasis, map_sum]
      simp_rw [map_smul, smul_eq_mul]
    have hsum_zero :
        ∫ z : Fin p → ℝ, ∑ j : Fin p, fderiv ℝ (fun w ↦ φ₀ w * U₀ w j) z (Pi.single j 1) = 0 := by
      have hint_j (j : Fin p) :
          Integrable (fun z : Fin p → ℝ ↦ fderiv ℝ (fun w ↦ φ₀ w * U₀ w j) z (Pi.single j 1))
            volume := by
        have hFj_c1 : ContDiff ℝ 1 (fun w : Fin p → ℝ ↦ φ₀ w * U₀ w j) :=
          hφ₀_c1.mul ((contDiff_pi.1 hU₀_c1) j)
        have hcomp_c : HasCompactSupport fun w : Fin p → ℝ ↦ φ₀ w * U₀ w j := by
          have hφ₀_comp : HasCompactSupport φ₀ := hφc.comp_homeomorph e.toHomeomorph
          exact hφ₀_comp.mul_right
        have hcont_j : Continuous fun z : Fin p → ℝ ↦
            fderiv ℝ (fun w ↦ φ₀ w * U₀ w j) z (Pi.single j 1) :=
          (hFj_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
        exact hcont_j.integrable_of_hasCompactSupport
          (HasCompactSupport.comp_left (g := fun L : (Fin p → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1))
            (hcomp_c.fderiv ℝ) rfl)
      have hsum_aux (s : Finset (Fin p)) :
          Integrable (fun z : Fin p → ℝ ↦ ∑ j ∈ s,
            fderiv ℝ (fun w ↦ φ₀ w * U₀ w j) z (Pi.single j 1)) volume ∧
          ∫ z : Fin p → ℝ, ∑ j ∈ s, fderiv ℝ (fun w ↦ φ₀ w * U₀ w j) z (Pi.single j 1) =
            ∑ j ∈ s, ∫ z : Fin p → ℝ, fderiv ℝ (fun w ↦ φ₀ w * U₀ w j) z (Pi.single j 1) := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          have h1 : (fun z : Fin p → ℝ ↦ ∑ j ∈ insert a s,
              fderiv ℝ (fun w ↦ φ₀ w * U₀ w j) z (Pi.single j 1)) =
              fun z ↦ fderiv ℝ (fun w ↦ φ₀ w * U₀ w a) z (Pi.single a 1) +
                ∑ j ∈ s, fderiv ℝ (fun w ↦ φ₀ w * U₀ w j) z (Pi.single j 1) := by
            ext z
            exact Finset.sum_insert ha
          rw [h1]
          exact ⟨(hint_j a).add ih.1,
            by rw [integral_add (hint_j a) ih.1, ih.2, Finset.sum_insert ha]⟩
      rw [(hsum_aux Finset.univ).2]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      refine integral_fderiv_piSingle_eq_zero_of_box (a := a) (b := b)
        (hφ₀_c1.mul ((contDiff_pi.1 hU₀_c1) j)) (fun z ⟨i, hi⟩ ↦ ?_) j
      have hez : e z ∉ interior I := by
        rw [hint_eq]
        simp only [Set.mem_ofPred_eq, not_forall]
        exact ⟨i, hi⟩
      simp [U₀, hU_supp_int (e z) hez]
    obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    have hint_fg : Integrable (fun x : LpVec q p ↦ φ x * g x) (lebLp q p) :=
      hg_int.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ hCφ x)
    have hint_fg₀ : Integrable (fun z : Fin p → ℝ ↦ φ₀ z * g₀ z) volume := by
      have hmeas' : AEStronglyMeasurable (fun x : LpVec q p ↦ φ x * g x)
          ((volume : Measure (Fin p → ℝ)).map e) := hleb ▸ hmeas_rhs
      have hint' : Integrable (fun x : LpVec q p ↦ φ x * g x)
          ((volume : Measure (Fin p → ℝ)).map e) := hleb ▸ hint_fg
      exact (integrable_map_measure hmeas' e.continuous.measurable.aemeasurable).1 hint'
    have hint_dfφ₀ : Integrable (fun z : Fin p → ℝ ↦ fderiv ℝ φ₀ z (U₀ z)) volume := by
      have hφ₀_comp : HasCompactSupport φ₀ := hφc.comp_homeomorph e.toHomeomorph
      have hsupp_dfφ₀ : HasCompactSupport fun z : Fin p → ℝ ↦ fderiv ℝ φ₀ z (U₀ z) := by
        refine IsCompact.of_isClosed_subset hφ₀_comp.isCompact (isClosed_tsupport _)
          (closure_minimal (fun z hz ↦ ?_) hφ₀_comp.isCompact.isClosed)
        by_contra hzφ
        have hev : φ₀ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hzφ
        have hdf0 : fderiv ℝ φ₀ z = 0 :=
          ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev).fderiv
        simp [hdf0] at hz
      have hcont_dfφ₀ : Continuous fun z : Fin p → ℝ ↦ fderiv ℝ φ₀ z (U₀ z) :=
        (hφ₀_c1.continuous_fderiv one_ne_zero).clm_apply hU₀_diff.continuous
      exact hcont_dfφ₀.integrable_of_hasCompactSupport hsupp_dfφ₀
    simp_rw [hchain_lhs]
    have h0 : ∫ z : Fin p → ℝ, (φ₀ z * g₀ z + fderiv ℝ φ₀ z (U₀ z)) = 0 := by
      simp_rw [← hprod_id]
      exact hsum_zero
    rw [integral_add hint_fg₀ hint_dfφ₀] at h0
    exact eq_neg_of_add_eq_zero_right h0
  let _ : MeasureSpace (LpVec q p) := ⟨lebLp q p⟩
  exact local_wassersteinEDist_rpow_le_of_div hI_meas hc_I hG_nonneg hG_int hG_one hGI
    hg_int hg_supp hg_zero hg_bound hs hr hU_diff.continuous.measurable hU_supp hU_int
    hU_div_dist

/-- Bridge corollary of `local_wassersteinEDist_rpow_le_box` stated directly on the canonical
pushforward measures `lpDensityMeasure q` (`Defs.lean`) for densities on
`EuclideanSpace ℝ (Fin p)`. -/
theorem local_wassersteinEDist_rpow_le_box_lpDensityMeasure
    {p : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] {a b : Fin p → ℝ}
    {G g : EuclideanSpace ℝ (Fin p) → ℝ} {c_I s r : ℝ}
    (hc_I : 0 < c_I)
    (hG : IsProbDensity G)
    (hGI : ∀ x ∈ {x : EuclideanSpace ℝ (Fin p) | ∀ j : Fin p, x j ∈ Set.Icc (a j) (b j)},
      c_I ≤ G x)
    (hg_int : Integrable g volume)
    (hg_supp : ∀ x ∉ {x : EuclideanSpace ℝ (Fin p) | ∀ j : Fin p, x j ∈ Set.Icc (a j) (b j)},
      g x = 0)
    (hg_zero : ∫ x, g x = 0)
    (hg_bound : ∀ x, |g x| ≤ c_I / 2)
    (hs : s ∈ ({1, -1} : Set ℝ)) (hr : 1 ≤ r)
    {U : LpVec q p → LpVec q p} (hU_diff : ContDiff ℝ 1 U)
    (hU_supp : ∀ x ∉ {x : LpVec q p | ∀ j : Fin p, x j ∈ Set.Icc (a j) (b j)}, U x = 0)
    (hU_div : ∀ x, ∑ j : Fin p,
      fderiv ℝ (fun y ↦ U y j) x (PiLp.single (p := q) j 1) = g (ofLpVec x)) :
    IsProbDensity (G + s • g) ∧
      TauCeti.wassersteinEDist (ENNReal.ofReal r)
        (lpDensityMeasure q (G + s • g)) (lpDensityMeasure q G) ^ r ≤
        ENNReal.ofReal ((2 / c_I) ^ (r - 1) * ∫ x, ‖U x‖ ^ r ∂(lebLp q p)) := by
  have hmp : MeasurePreserving (ofLpVec (q := q) (p := p)) (lebLp q p) volume := by
    refine ⟨measurable_ofLpVec q p, ?_⟩
    rw [lebLp_def, Measure.map_map (measurable_ofLpVec q p) (measurable_toLpVec q p)]
    simp [Function.comp_def]
  have hEmb : MeasurableEmbedding (ofLpVec (q := q) (p := p)) :=
    ⟨fun x y h ↦ (WithLp.ofLp_injective q) (congrArg (WithLp.ofLp (p := 2)) h),
      measurable_ofLpVec q p, fun s hs ↦ by
      have heq : ofLpVec '' s = toLpVec q ⁻¹' s := by
        ext y
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (by simpa using hx), fun hy ↦ ⟨toLpVec q y, hy, rfl⟩⟩
      rw [heq]
      exact (measurable_toLpVec q p) hs⟩
  have hG_lp : Integrable (fun x : LpVec q p ↦ G (ofLpVec x)) (lebLp q p) :=
    (hmp.integrable_comp_emb hEmb).2 hG.2.1
  have hg_lp : Integrable (fun x : LpVec q p ↦ g (ofLpVec x)) (lebLp q p) :=
    (hmp.integrable_comp_emb hEmb).2 hg_int
  have hres := local_wassersteinEDist_rpow_le_box (q := q) (a := a) (b := b)
    (G := fun x ↦ G (ofLpVec x)) (g := fun x ↦ g (ofLpVec x))
    hc_I (fun x ↦ hG.1 _) hG_lp
    (by
      rw [lebLp_def] at hG_lp ⊢
      rw [integral_map (measurable_toLpVec q p).aemeasurable hG_lp.1]
      exact hG.2.2)
    (fun x hx ↦ hGI (ofLpVec x) hx)
    hg_lp (fun x hx ↦ hg_supp (ofLpVec x) hx)
    (by
      rw [lebLp_def] at hg_lp ⊢
      rw [integral_map (measurable_toLpVec q p).aemeasurable hg_lp.1]
      exact hg_zero)
    (fun x ↦ hg_bound (ofLpVec x))
    hs hr hU_diff hU_supp hU_div
  have hcomp : (G + s • g) =
      ((fun y ↦ G (ofLpVec y)) + s • fun y ↦ g (ofLpVec y)) ∘ toLpVec q := by
    ext x
    simp [Pi.add_apply, Pi.smul_apply]
  have h_dens_int : Integrable (G + s • g) volume := by
    rw [hcomp]
    exact (integrable_map_measure hres.1.2.1.1 (measurable_toLpVec q p).aemeasurable).1
      hres.1.2.1
  refine ⟨⟨fun x ↦ hres.1.1 (toLpVec q x), h_dens_int, ?_⟩, ?_⟩
  · rw [hcomp]
    dsimp only [Function.comp_apply]
    rw [← integral_map (measurable_toLpVec q p).aemeasurable hres.1.2.1.1]
    exact hres.1.2.2
  · rw [lpDensityMeasure_eq_withDensity q h_dens_int.aemeasurable,
      lpDensityMeasure_eq_withDensity q hG.2.1.aemeasurable]
    exact hres.2

end MultivariateBox

section OneDim

/-- **Refined 1D local `W_2` bound via the dynamic formulation (`GPT.tex:469-496`, Lemma 3.1).**
Let `q` be a probability density on `ℝ` bounded below by `c_I > 0` on a finite interval `[a, b]`,
and let `g ∈ L¹(ℝ)` satisfy `supp(g) ⊆ [a, b]`, `∫ g = 0`, and `|g| ≤ c_I / 2`. Writing
`G(x) = ∫_a^x g(t) dt` for the cumulative primitive of `g`, for either sign `s ∈ {1, -1}` the
perturbed function `q + s • g` is a probability density and satisfies
`W_2^2(q + s g, q) ≤ (2 / c_I) * ∫ G(x)^2 dx`.

The prefactor `2 / c_I` matches `2^(2 - 1) / c_I^(2 - 1)` from Lemma 3.2
(`GPT.tex:519`) at `r = 2` (correcting the factor `2 c_I` printed in `GPT.tex:472-474`). -/
theorem local_wassersteinTwo_sq_le_oneDim
    {a b : ℝ} (hab : a ≤ b) {q g : ℝ → ℝ} {c_I s : ℝ}
    (hc_I : 0 < c_I)
    (hq_nonneg : ∀ x, 0 ≤ q x) (hq_int : Integrable q volume) (hq_one : ∫ x, q x = 1)
    (hqI : ∀ x ∈ Set.Icc a b, c_I ≤ q x)
    (hg_int : Integrable g volume) (hg_supp : ∀ x ∉ Set.Icc a b, g x = 0)
    (hg_zero : ∫ x, g x = 0) (hg_bound : ∀ x, |g x| ≤ c_I / 2)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    ((∀ x, 0 ≤ (q + s • g) x) ∧ Integrable (q + s • g) volume ∧ ∫ x, (q + s • g) x = 1) ∧
      TauCeti.wassersteinEDist 2
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x + s * g x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) ^ 2 ≤
        ENNReal.ofReal ((2 / c_I) * ∫ x, (∫ t in a..x, g t) ^ 2) := by
  let G : ℝ → ℝ := fun x ↦ ∫ t in a..x, g t
  have hg_ioc : ∫ t in Ioc a b, g t = 0 := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc,
      setIntegral_eq_integral_of_forall_compl_eq_zero hg_supp, hg_zero]
  have hG_supp : ∀ x ∉ Set.Icc a b, G x = 0 := by
    intro x hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hxa | hbx
    · dsimp only [G]
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hxa.le, neg_eq_zero]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        compl_mem_ae_iff.2 (measure_singleton a)] with t ht hta
      exact hg_supp t fun hcc ↦ not_lt.2 hcc.1 (lt_of_le_of_ne ht.2 hta)
    · dsimp only [G]
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := b)
        hg_int.intervalIntegrable hg_int.intervalIntegrable,
        intervalIntegral.integral_of_le hab, hg_ioc, zero_add,
        intervalIntegral.integral_of_le hbx.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      exact hg_supp t fun hcc ↦ not_lt.2 hcc.2 ht.1
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive (fun y z ↦ hg_int.intervalIntegrable) a
  have hG_comp : HasCompactSupport G := by
    refine IsCompact.of_isClosed_subset (s := Set.Icc a b) isCompact_Icc (isClosed_tsupport G)
      (closure_minimal (fun x hx ↦ ?_) isClosed_Icc)
    by_contra hxI
    exact hx (hG_supp x hxI)
  have hG_int_sq : Integrable (fun x ↦ ‖G x‖ ^ (2 : ℝ)) volume := by
    have hsq : Integrable (fun x ↦ G x ^ 2) volume :=
      (hG_cont.pow 2).integrable_of_hasCompactSupport
        (IsCompact.of_isClosed_subset (s := Set.Icc a b) isCompact_Icc (isClosed_tsupport _)
          (closure_minimal (fun x hx ↦ by
            by_contra hxI
            simp [hG_supp x hxI] at hx) isClosed_Icc))
    refine hsq.congr (ae_of_all _ fun x ↦ ?_)
    simp [Real.norm_eq_abs, sq_abs]
  have hG_div : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, fderiv ℝ φ x (G x) = - ∫ x, φ x * g x := by
    intro φ hφ hφc
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hφ_diff : Differentiable ℝ φ := hφ1.differentiable one_ne_zero
    have hfderiv_eq (x : ℝ) : fderiv ℝ φ x (G x) = deriv φ x * G x := by
      have h1 := ((hφ_diff x).hasDerivAt.hasFDerivAt).fderiv
      rw [h1]
      simp [mul_comm]
    simp_rw [hfderiv_eq]
    have hrestrict_lhs : ∫ x, deriv φ x * G x = ∫ x in Ioc a b, deriv φ x * G x := by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      simp [hG_supp x hx]
    have hrestrict_rhs : ∫ x, φ x * g x = ∫ x in Ioc a b, φ x * g x := by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      simp [hg_supp x hx]
    rw [hrestrict_lhs, hrestrict_rhs]
    have hslice_x : EqOn (fun x ↦ deriv φ x * G x)
        (fun x ↦ ∫ t in Ioc a b, (Ioc a x).indicator (fun t ↦ deriv φ x * g t) t) (Ioc a b) := by
      intro x hx
      rw [mem_Ioc] at hx
      dsimp only [G]
      have hsub : Ioc a x ⊆ Ioc a b := Ioc_subset_Ioc_right hx.2
      rw [intervalIntegral.integral_of_le hx.1.le, ← integral_const_mul,
        setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 hsub]
    rw [setIntegral_congr_fun measurableSet_Ioc hslice_x]
    obtain ⟨CDφ, hCDφ⟩ :=
      (hφ1.continuous_deriv le_rfl).bounded_above_of_compact_support (hφc.deriv)
    have hprod_int :
        Integrable (fun p : ℝ × ℝ ↦ (Ioc a p.1).indicator (fun t ↦ deriv φ p.1 * g t) p.2)
          ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
      have hmeas : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ (Ioc a p.1).indicator (fun t ↦ deriv φ p.1 * g t) p.2)
          ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
        have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc a p.1} :=
          (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd measurable_fst)
        have heq : (fun p : ℝ × ℝ ↦ (Ioc a p.1).indicator (fun t ↦ deriv φ p.1 * g t) p.2) =
            {p : ℝ × ℝ | p.2 ∈ Ioc a p.1}.indicator (fun p ↦ deriv φ p.1 * g p.2) := by
          ext p
          by_cases hp : p.2 ∈ Ioc a p.1
          · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hp, ↓reduceIte]
          · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hp, ↓reduceIte]
        rw [heq]
        have hf1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv φ p.1)
            ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
          (hφ1.continuous_deriv le_rfl).aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        have hf2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.2)
            ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
          hg_int.1.restrict.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        exact (hf1.mul hf2).indicator hset
      have hdom : Integrable (fun p : ℝ × ℝ ↦ CDφ * |g p.2|)
          ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mul_prod
          (hg_int.abs.const_mul CDφ).integrableOn |>.congr (ae_of_all _ fun _ ↦ one_mul _)
      refine hdom.mono' hmeas (ae_of_all _ fun p ↦ ?_)
      by_cases hp : p.2 ∈ Ioc a p.1
      · rw [indicator_of_mem hp, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hCDφ p.1) (abs_nonneg _)
      · rw [indicator_of_notMem hp, norm_zero]
        exact mul_nonneg ((norm_nonneg _).trans (hCDφ 0)) (abs_nonneg _)
    rw [integral_integral_swap (f := fun x t ↦ (Ioc a x).indicator (fun t ↦ deriv φ x * g t) t)
      hprod_int]
    have hslice_t : EqOn
        (fun t ↦ ∫ x in Ioc a b, (Ioc a x).indicator (fun t ↦ deriv φ x * g t) t)
        (fun t ↦ φ b * g t - φ t * g t) (Ioc a b) := by
      intro t ht
      rw [mem_Ioc] at ht
      dsimp only
      have hae_x : ∀ᵐ x ∂volume.restrict (Ioc a b),
          (Ioc a x).indicator (fun t ↦ deriv φ x * g t) t =
            (Ioc t b).indicator (fun x ↦ deriv φ x * g t) x := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          compl_mem_ae_iff.2 (measure_singleton t)] with x hx hxt
        rw [mem_Ioc] at hx
        by_cases htx : t < x
        · rw [indicator_of_mem (s := Ioc a x) ⟨ht.1, htx.le⟩,
            indicator_of_mem (s := Ioc t b) ⟨htx, hx.2⟩]
        · have hx_lt_t : x < t := lt_of_le_of_ne (not_lt.1 htx) hxt
          rw [indicator_of_notMem (s := Ioc a x) fun h ↦ not_lt.2 h.2 hx_lt_t,
            indicator_of_notMem (s := Ioc t b) fun h ↦ htx h.1]
      rw [integral_congr_ae hae_x,
        setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.2 (Ioc_subset_Ioc_left ht.1.le),
        integral_mul_const, ← intervalIntegral.integral_of_le ht.2,
        intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hφ_diff.differentiableAt)
          ((hφ1.continuous_deriv le_rfl).intervalIntegrable t b),
        sub_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc hslice_t]
    obtain ⟨Cφ, hCφ⟩ := hφ1.continuous.bounded_above_of_compact_support hφc
    have h_int1 : IntegrableOn (fun t ↦ φ b * g t) (Ioc a b) volume :=
      (hg_int.const_mul (φ b)).integrableOn
    have h_int2 : IntegrableOn (fun t ↦ φ t * g t) (Ioc a b) volume := by
      refine (hg_int.abs.const_mul Cφ).integrableOn.mono'
        (hφ1.continuous.aestronglyMeasurable.mul hg_int.1.restrict) (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hCφ t) (abs_nonneg _)
    rw [integral_sub h_int1 h_int2, integral_const_mul, hg_ioc, mul_zero, zero_sub]
  have hres := local_wassersteinEDist_rpow_le_of_div measurableSet_Icc hc_I
    hq_nonneg hq_int hq_one hqI hg_int hg_supp hg_zero hg_bound hs one_le_two
    hG_cont.measurable hG_supp hG_int_sq hG_div
  refine ⟨hres.1, ?_⟩
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hrpow2 : (TauCeti.wassersteinEDist 2
      (volume.withDensity fun x ↦ ENNReal.ofReal (q x + s * g x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) ^ (2 : ℝ) =
      (TauCeti.wassersteinEDist 2
      (volume.withDensity fun x ↦ ENNReal.ofReal (q x + s * g x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) ^ (2 : ℕ) :=
    ENNReal.rpow_two _
  have hrhs : (2 / c_I) ^ ((2 : ℝ) - 1) * ∫ x, ‖G x‖ ^ (2 : ℝ) =
      (2 / c_I) * ∫ x, (∫ t in a..x, g t) ^ 2 := by
    norm_num [Real.norm_eq_abs, Real.rpow_two, sq_abs, G]
  rw [h2, hrpow2, hrhs] at hres
  exact hres.2

/-- Improper-primitive form of `local_wassersteinTwo_sq_le_oneDim` using
`G(x) = ∫ t in Iic x, g t` (`∫_{-∞}^x g(t) dt`) in place of `∫ t in a..x, g t`. -/
theorem local_wassersteinTwo_sq_le_oneDim_Iic
    {a b : ℝ} (hab : a ≤ b) {q g : ℝ → ℝ} {c_I s : ℝ}
    (hc_I : 0 < c_I)
    (hq_nonneg : ∀ x, 0 ≤ q x) (hq_int : Integrable q volume) (hq_one : ∫ x, q x = 1)
    (hqI : ∀ x ∈ Set.Icc a b, c_I ≤ q x)
    (hg_int : Integrable g volume) (hg_supp : ∀ x ∉ Set.Icc a b, g x = 0)
    (hg_zero : ∫ x, g x = 0) (hg_bound : ∀ x, |g x| ≤ c_I / 2)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    ((∀ x, 0 ≤ (q + s • g) x) ∧ Integrable (q + s • g) volume ∧ ∫ x, (q + s • g) x = 1) ∧
      TauCeti.wassersteinEDist 2
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x + s * g x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) ^ 2 ≤
        ENNReal.ofReal ((2 / c_I) * ∫ x, (∫ t in Iic x, g t) ^ 2) := by
  have hbase := local_wassersteinTwo_sq_le_oneDim hab hc_I
    hq_nonneg hq_int hq_one hqI hg_int hg_supp hg_zero hg_bound hs
  have hprim : ∀ x : ℝ, ∫ t in Iic x, g t = ∫ t in a..x, g t := by
    intro x
    by_cases hx : x ≤ a
    · have hlhs : ∫ t in Iic x, g t = 0 := by
        rw [integral_Iic_eq_integral_Iio]
        exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
          hg_supp t fun hcc ↦ not_lt.mpr hcc.1 (lt_of_lt_of_le (mem_Iio.mp ht) hx)
      have hrhs : ∫ t in a..x, g t = 0 := by
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx, neg_eq_zero]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          compl_mem_ae_iff.2 (measure_singleton a)] with t ht hta
        exact hg_supp t fun hcc ↦ not_lt.mpr hcc.1 (lt_of_le_of_ne ht.2 hta)
      rw [hlhs, hrhs]
    · push Not at hx
      have hsplit : Iic x = Iic a ∪ Ioc a x := (Iic_union_Ioc_eq_Iic hx.le).symm
      have hdisj : Disjoint (Iic a) (Ioc a x) :=
        Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt.mpr ht1 ht2.1
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hg_int.integrableOn
        hg_int.integrableOn]
      have hleft : ∫ t in Iic a, g t = 0 := by
        rw [integral_Iic_eq_integral_Iio]
        exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
          hg_supp t fun hcc ↦ not_lt.mpr hcc.1 (mem_Iio.mp ht)
      rw [hleft, zero_add, ← intervalIntegral.integral_of_le hx.le]
  have hint_eq : (∫ x, (∫ t in Iic x, g t) ^ 2) = ∫ x, (∫ t in a..x, g t) ^ 2 :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hprim x])
  refine ⟨hbase.1, ?_⟩
  rw [hint_eq]
  exact hbase.2

end OneDim

end Papers.arxiv_2511_18828
