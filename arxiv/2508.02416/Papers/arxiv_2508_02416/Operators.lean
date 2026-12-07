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

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Papers.arxiv_2508_02416.Defs
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Conditional Expectation Operators `T` and `T*` on `L¹` and `L∞`

Defines the bounded linear conditional expectation operator `condExpOp π : L¹(ν) →L[ℝ] L¹(μ)`
and its `L∞` dual operator `condExpAdj π : L∞(μ) →L[ℝ] L∞(ν)`, together with their norm bounds,
positivity, and exact equivalences with `HasRepPlus` and `HasRep`.

## Main declarations

* `Papers.arxiv_2508_02416.hasRepPlus_iff_lintegral`,
  `Papers.arxiv_2508_02416.hasRepPlus_iff_measurable_nonneg`: equivalent formulations of `(R_+)`.
* `Papers.arxiv_2508_02416.condExpOp`: the non-expansive operator `T : L¹(ν) →L[ℝ] L¹(μ)`.
* `Papers.arxiv_2508_02416.hasRep_iff_surjective_condExpOp`,
  `Papers.arxiv_2508_02416.hasRepPlus_iff_condExpOp`: operator-theoretic characterizations of
  `(R)` and `(R_+)`.
* `Papers.arxiv_2508_02416.condExpAdj`: the non-expansive operator `T* : L∞(μ) →L[ℝ] L∞(ν)`.

## Source correspondence

Corresponds to Section 1 (eq. `\label{eq:def_T_operator}`) and Section 3 (eq. `\label{egtoutf2}`,
Proposition `\label{proposition14}` setup) of `arXiv:2508.02416v2`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_02416

section CondExpOperator

variable {𝒴 : Type*} [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]

/-- Equivalence of `HasRepPlus` with the `ℝ≥0∞` Lebesgue integral formulation (which enforces
integrability of `g` automatically via Tonelli's theorem). -/
theorem hasRepPlus_iff_lintegral (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    HasRepPlus π ↔
      ∀ f : ℝ → ℝ, Integrable f π.fst → (∀ᵐ x ∂π.fst, 0 ≤ f x) →
        ∃ g : 𝒴 → ℝ, Measurable g ∧ (∀ y, 0 ≤ g y) ∧
          ∀ᵐ x ∂π.fst, ENNReal.ofReal (f x) = ∫⁻ y, ENNReal.ofReal (g y) ∂condX π x := by
  constructor
  · intro h f hf hf0
    obtain ⟨g, hg_meas, hg0, hg_int, hrep⟩ := (hasRepPlus_def π).mp h f hf hf0
    refine ⟨g, hg_meas, hg0, ?_⟩
    filter_upwards [hrep, ae_integrable_condX π hg_int] with x hx hgx
    rw [hx, ofReal_integral_eq_lintegral_ofReal hgx (ae_of_all _ hg0)]
  · intro h
    rw [hasRepPlus_def]
    intro f hf hf0
    obtain ⟨g, hg_meas, hg0, hrep⟩ := h f hf hf0
    have hlint_g : ∫⁻ y, ENNReal.ofReal (g y) ∂π.snd = ∫⁻ x, ENNReal.ofReal (f x) ∂π.fst := by
      have h1 : ∫⁻ y, ENNReal.ofReal (g y) ∂π.snd =
          ∫⁻ p : ℝ × 𝒴, ENNReal.ofReal (g p.2) ∂π := by
        rw [Measure.snd, lintegral_map (f := fun y ↦ ENNReal.ofReal (g y))
          (ENNReal.measurable_ofReal.comp hg_meas) measurable_snd]
      rw [h1, lintegral_condX π (f := fun p : ℝ × 𝒴 ↦ ENNReal.ofReal (g p.2))
        (ENNReal.measurable_ofReal.comp (hg_meas.comp measurable_snd))]
      exact lintegral_congr_ae (hrep.mono fun x hx ↦ hx.symm)
    have hfin : ∫⁻ y, ENNReal.ofReal (g y) ∂π.snd < ⊤ := by
      rw [hlint_g]
      have hle : ∫⁻ x, ENNReal.ofReal (f x) ∂π.fst ≤ ∫⁻ x, ‖f x‖ₑ ∂π.fst := by
        refine lintegral_mono fun x ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self (f x))
      exact lt_of_le_of_lt hle hf.2
    have hg_int : Integrable g π.snd := by
      refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (fun y ↦ ‖g y‖ₑ) = fun y ↦ ENNReal.ofReal (g y) := by
        ext y; rw [Real.eNorm_eq_ofReal (hg0 y)]
      rwa [heq]
    refine ⟨g, hg_meas, hg0, hg_int, ?_⟩
    filter_upwards [hrep, hf0, ae_integrable_condX π hg_int] with x hx hfx hgx
    have h2 : ENNReal.ofReal (f x) = ENNReal.ofReal (∫ y, g y ∂condX π x) := by
      rw [hx, ofReal_integral_eq_lintegral_ofReal hgx (ae_of_all _ hg0)]
    have hnn : 0 ≤ ∫ y, g y ∂condX π x := integral_nonneg hg0
    exact (ENNReal.ofReal_eq_ofReal_iff hfx hnn).mp h2

/-- Equivalence of `HasRepPlus` with testing only measurable pointwise non-negative `f ∈ L¹(μ)`. -/
theorem hasRepPlus_iff_measurable_nonneg (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    HasRepPlus π ↔
      ∀ f : ℝ → ℝ, Measurable f → (∀ x, 0 ≤ f x) → Integrable f π.fst →
        ∃ g : 𝒴 → ℝ, Measurable g ∧ (∀ y, 0 ≤ g y) ∧ Integrable g π.snd ∧
          ∀ᵐ x ∂π.fst, f x = ∫ y, g y ∂condX π x := by
  constructor
  · intro h f _ hf0 hfint; exact (hasRepPlus_def π).mp h f hfint (ae_of_all _ hf0)
  · intro h
    rw [hasRepPlus_def]
    intro f hfint hf0
    set f' : ℝ → ℝ := fun x ↦ max (hfint.aestronglyMeasurable.mk f x) 0
    have hf'_meas : Measurable f' :=
      (hfint.aestronglyMeasurable.stronglyMeasurable_mk.measurable).max measurable_const
    have hf'_nn : ∀ x, 0 ≤ f' x := fun x ↦ le_max_right _ _
    have hff' : f =ᵐ[π.fst] f' := by
      filter_upwards [hfint.aestronglyMeasurable.ae_eq_mk, hf0] with x hx h0
      simp only [f', ← hx, max_eq_left h0]
    have hf'_int : Integrable f' π.fst := hfint.congr hff'
    obtain ⟨g, hg_meas, hg0, hg_int, hrep⟩ := h f' hf'_meas hf'_nn hf'_int
    refine ⟨g, hg_meas, hg0, hg_int, ?_⟩
    filter_upwards [hff', hrep] with x h1 h2
    exact h1.trans h2

/-- `L¹`-norm contractivity of conditional expectation given `X`. -/
theorem lintegral_enorm_integral_condX_le (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {g : 𝒴 → ℝ} (hg : Integrable g π.snd) :
    ∫⁻ x, ‖∫ y, g y ∂condX π x‖ₑ ∂π.fst ≤ ∫⁻ y, ‖g y‖ₑ ∂π.snd := by
  have h1 : ∀ x, ‖∫ y, g y ∂condX π x‖ₑ ≤ ∫⁻ y, ‖g y‖ₑ ∂condX π x := fun x ↦
    eNorm_integral_le_lintegral_eNorm g
  calc ∫⁻ x, ‖∫ y, g y ∂condX π x‖ₑ ∂π.fst
      ≤ ∫⁻ x, ∫⁻ y, ‖g y‖ₑ ∂condX π x ∂π.fst := lintegral_mono h1
    _ = ∫⁻ y, ‖g y‖ₑ ∂π.snd := by
      set g' : 𝒴 → ℝ≥0∞ := fun y ↦ ‖hg.aestronglyMeasurable.mk g y‖ₑ
      have hmeas : Measurable g' :=
        hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable.eNorm
      have hae : ∀ᵐ y ∂π.snd, ‖g y‖ₑ = g' y :=
        hg.aestronglyMeasurable.ae_eq_mk.mono fun y hy ↦ by simp only [g', hy]
      have hae_x : ∀ᵐ x ∂π.fst, ∫⁻ y, ‖g y‖ₑ ∂condX π x = ∫⁻ y, g' y ∂condX π x :=
        (ae_condX_ae_of_ae_snd π hae).mono fun x hx ↦ lintegral_congr_ae hx
      rw [lintegral_congr_ae hae_x, lintegral_congr_ae hae]
      rw [← lintegral_condX π (f := fun p : ℝ × 𝒴 ↦ g' p.2) (hmeas.comp measurable_snd)]
      rw [Measure.snd, lintegral_map hmeas measurable_snd]

/-- The bounded linear conditional expectation operator `T : L¹(ν) →L[ℝ] L¹(μ)`. -/
noncomputable def condExpOp (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    Lp ℝ 1 π.snd →L[ℝ] Lp ℝ 1 π.fst :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        (integrable_integral_condX π (L1.integrable_coeFn g)).toL1
          (fun x ↦ ∫ y, g y ∂condX π x)
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        have h1' := Integrable.coeFn_toL1
          (integrable_integral_condX π (L1.integrable_coeFn g₁))
        have h2' := Integrable.coeFn_toL1
          (integrable_integral_condX π (L1.integrable_coeFn g₂))
        have h12' := Integrable.coeFn_toL1
          (integrable_integral_condX π (L1.integrable_coeFn (g₁ + g₂)))
        filter_upwards [h12', h1', h2',
          Lp.coeFn_add
            ((integrable_integral_condX π (L1.integrable_coeFn g₁)).toL1 _)
            ((integrable_integral_condX π (L1.integrable_coeFn g₂)).toL1 _),
          ae_condX_ae_of_ae_snd π (Lp.coeFn_add g₁ g₂),
          ae_integrable_condX π (L1.integrable_coeFn g₁),
          ae_integrable_condX π (L1.integrable_coeFn g₂)] with x h0 h1 h2 hadd hfg hg1 hg2
        rw [h0, hadd, Pi.add_apply, h1, h2, integral_congr_ae hfg]
        simp only [Pi.add_apply]
        exact integral_add hg1 hg2
      map_smul' := fun c g ↦ by
        apply Lp.ext
        have h1' := Integrable.coeFn_toL1
          (integrable_integral_condX π (L1.integrable_coeFn g))
        have hc' := Integrable.coeFn_toL1
          (integrable_integral_condX π (L1.integrable_coeFn (c • g)))
        filter_upwards [hc', h1',
          Lp.coeFn_smul c ((integrable_integral_condX π (L1.integrable_coeFn g)).toL1 _),
          ae_condX_ae_of_ae_snd π (Lp.coeFn_smul c g)] with x h0 h1 hsmul hcg
        rw [h0, RingHom.id_apply, hsmul, Pi.smul_apply, h1, integral_congr_ae hcg]
        simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul] }
    1 fun g ↦ by
      rw [one_mul]
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
        eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]
      refine ENNReal.toReal_mono (L1.integrable_coeFn g).2.ne ?_
      have hcoe := Integrable.coeFn_toL1 (integrable_integral_condX π (L1.integrable_coeFn g))
      have hae : (fun x ↦ ‖((integrable_integral_condX π (L1.integrable_coeFn g)).toL1
          (fun x ↦ ∫ y, g y ∂condX π x)) x‖ₑ) =ᵐ[π.fst]
          fun x ↦ ‖∫ y, g y ∂condX π x‖ₑ :=
        hcoe.mono fun x hx ↦ congrArg eNorm hx
      rw [lintegral_congr_ae hae]
      exact lintegral_enorm_integral_condX_le π (L1.integrable_coeFn g)

/-- A.e. formula `(T g)(x) = ∫ g(y) π_{X=x}(dy)` for `condExpOp`. -/
theorem condExpOp_ae_apply (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] (g : Lp ℝ 1 π.snd) :
    (condExpOp π g : ℝ → ℝ) =ᵐ[π.fst] fun x ↦ ∫ y, g y ∂condX π x :=
  Integrable.coeFn_toL1 (integrable_integral_condX π (L1.integrable_coeFn g))

/-- Operator norm bound `‖T‖ ≤ 1`. -/
theorem opNorm_condExpOp_le_one (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    ‖condExpOp π‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num : (0 : ℝ) ≤ 1) _

/-- Non-expansiveness `‖T g‖_{L¹(μ)} ≤ ‖g‖_{L¹(ν)}`. -/
theorem norm_condExpOp_le (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] (g : Lp ℝ 1 π.snd) :
    ‖condExpOp π g‖ ≤ ‖g‖ :=
  (ContinuousLinearMap.le_opNorm (condExpOp π) g).trans
    (mul_le_of_le_one_left (norm_nonneg g) (opNorm_condExpOp_le_one π))

/-- `T` preserves non-negativity. -/
theorem condExpOp_nonneg (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {g : Lp ℝ 1 π.snd} (hg : 0 ≤ g) : 0 ≤ condExpOp π g := by
  rw [← Lp.coeFn_le] at hg ⊢
  have hg' : ∀ᵐ y ∂π.snd, 0 ≤ g y := by
    filter_upwards [hg, Lp.coeFn_zero ℝ 1 π.snd] with y hy h0
    rwa [h0] at hy
  filter_upwards [condExpOp_ae_apply π g, ae_condX_ae_of_ae_snd π hg',
    Lp.coeFn_zero ℝ 1 π.fst] with x hx hgx h0
  rw [h0, hx]
  exact integral_nonneg_of_ae hgx

/-- `∫ (T g) dμ = ∫ g dν`. -/
theorem integral_condExpOp (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] (g : Lp ℝ 1 π.snd) :
    ∫ x, condExpOp π g x ∂π.fst = ∫ y, g y ∂π.snd := by
  rw [integral_congr_ae (condExpOp_ae_apply π g)]
  exact integral_integral_condX π (L1.integrable_coeFn g)

/-- `T` is isometric on `L¹_+(ν)`. -/
theorem norm_condExpOp_eq_of_nonneg (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {g : Lp ℝ 1 π.snd} (hg : 0 ≤ g) : ‖condExpOp π g‖ = ‖g‖ := by
  have hTg : 0 ≤ condExpOp π g := condExpOp_nonneg π hg
  have h1 : ‖condExpOp π g‖ = ∫ x, condExpOp π g x ∂π.fst := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.coeFn_le 0 (condExpOp π g)).mpr hTg, Lp.coeFn_zero ℝ 1 π.fst] with x hx h0
    rw [h0] at hx
    exact Real.norm_of_nonneg hx
  have h2 : ‖g‖ = ∫ y, g y ∂π.snd := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.coeFn_le 0 g).mpr hg, Lp.coeFn_zero ℝ 1 π.snd] with y hy h0
    rw [h0] at hy
    exact Real.norm_of_nonneg hy
  rw [h1, h2, integral_condExpOp π g]

/-- `(R)` is equivalent to surjectivity of `T : L¹(ν) →L[ℝ] L¹(μ)`. -/
theorem hasRep_iff_surjective_condExpOp (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    HasRep π ↔ Function.Surjective (condExpOp π) := by
  constructor
  · intro h f
    obtain ⟨g, _, hg_int, hrep⟩ := (hasRep_def π).mp h f (L1.integrable_coeFn f)
    refine ⟨hg_int.toL1 g, ?_⟩
    apply Lp.ext
    have hae : (hg_int.toL1 g : 𝒴 → ℝ) =ᵐ[π.snd] g := Integrable.coeFn_toL1 hg_int
    filter_upwards [condExpOp_ae_apply π (hg_int.toL1 g),
      ae_condX_ae_of_ae_snd π hae, hrep] with x hT hgx hf
    rw [hT, integral_congr_ae hgx, ← hf]
  · intro h
    rw [hasRep_def]
    intro f hf_int
    obtain ⟨g, hg⟩ := h (hf_int.toL1 f)
    set g' : 𝒴 → ℝ := (L1.integrable_coeFn g).aestronglyMeasurable.mk g
    have hg'_meas : Measurable g' :=
      (L1.integrable_coeFn g).aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hgg' : (g : 𝒴 → ℝ) =ᵐ[π.snd] g' := (L1.integrable_coeFn g).aestronglyMeasurable.ae_eq_mk
    have hg'_int : Integrable g' π.snd := (L1.integrable_coeFn g).congr hgg'
    refine ⟨g', hg'_meas, hg'_int, ?_⟩
    have hTg : (condExpOp π g : ℝ → ℝ) =ᵐ[π.fst] f := by
      rw [hg]; exact Integrable.coeFn_toL1 hf_int
    filter_upwards [hTg, condExpOp_ae_apply π g, ae_condX_ae_of_ae_snd π hgg'] with x h1 h2 h3
    rw [← h1, h2, integral_congr_ae h3]

/-- `(R_+)` is equivalent to surjectivity of `T` from `L¹_+(ν)` onto `L¹_+(μ)`. -/
theorem hasRepPlus_iff_condExpOp (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    HasRepPlus π ↔
      ∀ f : Lp ℝ 1 π.fst, 0 ≤ f → ∃ g : Lp ℝ 1 π.snd, 0 ≤ g ∧ condExpOp π g = f := by
  constructor
  · intro h f hf0
    have hf0' : ∀ᵐ x ∂π.fst, 0 ≤ f x := by
      filter_upwards [(Lp.coeFn_le 0 f).mpr hf0, Lp.coeFn_zero ℝ 1 π.fst] with x hx h0
      rwa [h0] at hx
    obtain ⟨g, _, hg0, hg_int, hrep⟩ := (hasRepPlus_def π).mp h f (L1.integrable_coeFn f) hf0'
    refine ⟨hg_int.toL1 g, ?_, ?_⟩
    · rw [← Lp.coeFn_le]
      filter_upwards [Integrable.coeFn_toL1 hg_int, Lp.coeFn_zero ℝ 1 π.snd] with y hy h0
      rw [h0, hy]; exact hg0 y
    · apply Lp.ext
      have hae : (hg_int.toL1 g : 𝒴 → ℝ) =ᵐ[π.snd] g := Integrable.coeFn_toL1 hg_int
      filter_upwards [condExpOp_ae_apply π (hg_int.toL1 g),
        ae_condX_ae_of_ae_snd π hae, hrep] with x hT hgx hfx
      rw [hT, integral_congr_ae hgx, ← hfx]
  · intro h
    rw [hasRepPlus_def]
    intro f hf_int hf0
    have hf_nn : 0 ≤ hf_int.toL1 f := by
      rw [← Lp.coeFn_le]
      filter_upwards [Integrable.coeFn_toL1 hf_int, Lp.coeFn_zero ℝ 1 π.fst, hf0] with x hx h0 hnn
      rwa [h0, hx]
    obtain ⟨g, hg0, hg⟩ := h (hf_int.toL1 f) hf_nn
    set g' : 𝒴 → ℝ := fun y ↦ max ((L1.integrable_coeFn g).aestronglyMeasurable.mk g y) 0
    have hg'_meas : Measurable g' :=
      ((L1.integrable_coeFn g).aestronglyMeasurable.stronglyMeasurable_mk.measurable).max
        measurable_const
    have hg'_nn : ∀ y, 0 ≤ g' y := fun y ↦ le_max_right _ _
    have hgg' : (g : 𝒴 → ℝ) =ᵐ[π.snd] g' := by
      filter_upwards [(L1.integrable_coeFn g).aestronglyMeasurable.ae_eq_mk,
        (Lp.coeFn_le 0 g).mpr hg0, Lp.coeFn_zero ℝ 1 π.snd] with y hy h0 hz
      rw [hz] at h0
      simp only [g', ← hy]
      exact (max_eq_left (show (0 : ℝ) ≤ g y from h0)).symm
    have hg'_int : Integrable g' π.snd := (L1.integrable_coeFn g).congr hgg'
    refine ⟨g', hg'_meas, hg'_nn, hg'_int, ?_⟩
    have hTg : (condExpOp π g : ℝ → ℝ) =ᵐ[π.fst] f := by
      rw [hg]; exact Integrable.coeFn_toL1 hf_int
    filter_upwards [hTg, condExpOp_ae_apply π g, ae_condX_ae_of_ae_snd π hgg'] with x h1 h2 h3
    rw [← h1, h2, integral_congr_ae h3]

end CondExpOperator

section AdjointOperator

variable {𝒴 : Type*} [MeasurableSpace 𝒴]

private lemma memLp_top_integral_condY (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (f : Lp ℝ ∞ π.fst) :
    MemLp (fun y ↦ ∫ x, f x ∂condY π y) ∞ π.snd ∧
      eLpNorm (fun y ↦ ∫ x, f x ∂condY π y) ∞ π.snd ≤ eLpNorm f ∞ π.fst := by
  have hf_int : Integrable f π.fst := (Lp.memLp f).integrable le_top
  have hsnd_map : (π.map Prod.swap).snd = π.fst := by
    rw [Measure.snd, Measure.fst, Measure.map_map measurable_snd measurable_swap]
    rfl
  have hf_prod : Integrable (fun p : 𝒴 × ℝ ↦ f p.2) (π.snd ⊗ₘ condY π) := by
    rw [condY_compProd π]
    have haesm : AEStronglyMeasurable (fun p : 𝒴 × ℝ ↦ f p.2) (π.map Prod.swap) := by
      have h1 : AEStronglyMeasurable f ((π.map Prod.swap).map Prod.snd) := by
        rw [← Measure.snd, hsnd_map]; exact hf_int.aestronglyMeasurable
      exact h1.comp_measurable measurable_snd
    exact (integrable_map_measure haesm measurable_swap.aemeasurable).mpr
      (by convert hf_int.comp_measurable measurable_fst using 1; ext ⟨a, b⟩; rfl)
  have haesm : AEStronglyMeasurable (fun y ↦ ∫ x, f x ∂condY π y) π.snd :=
    hf_prod.integral_compProd.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂π.fst, ‖f x‖ₑ ≤ eLpNorm f ∞ π.fst := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
    exact ae_le_eLpNormEssSup
  have hae_y : ∀ᵐ y ∂π.snd, ‖∫ x, f x ∂condY π y‖ₑ ≤ eLpNorm f ∞ π.fst := by
    filter_upwards [ae_condY_ae_of_ae_fst π hbound] with y hy
    calc ‖∫ x, f x ∂condY π y‖ₑ
        ≤ ∫⁻ x, ‖f x‖ₑ ∂condY π y := eNorm_integral_le_lintegral_eNorm f
      _ ≤ ∫⁻ _x, eLpNorm f ∞ π.fst ∂condY π y := lintegral_mono_ae hy
      _ = eLpNorm f ∞ π.fst := by simp
  have hle : eLpNorm (fun y ↦ ∫ x, f x ∂condY π y) ∞ π.snd ≤ eLpNorm f ∞ π.fst := by
    rw [eLpNorm_exponent_top haesm]
    exact essSup_le_of_ae_le _ hae_y
  exact ⟨lt_of_le_of_lt hle (Lp.memLp f), hle⟩

/-- The bounded linear operator `T* : L∞(μ) →L[ℝ] L∞(ν)` given by
`(T* f)(y) = ∫ f(x) π_{Y=y}(dx)`. -/
noncomputable def condExpAdj (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    Lp ℝ ∞ π.fst →L[ℝ] Lp ℝ ∞ π.snd :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_top_integral_condY π f).1.toLp (fun y ↦ ∫ x, f x ∂condY π y)
      map_add' := fun f₁ f₂ ↦ by
        apply Lp.ext
        have hf1 : Integrable f₁ π.fst := (Lp.memLp f₁).integrable le_top
        have hf2 : Integrable f₂ π.fst := (Lp.memLp f₂).integrable le_top
        have h1' := MemLp.coeFn_toLp (memLp_top_integral_condY π f₁).1
        have h2' := MemLp.coeFn_toLp (memLp_top_integral_condY π f₂).1
        have h12' := MemLp.coeFn_toLp (memLp_top_integral_condY π (f₁ + f₂)).1
        filter_upwards [h12', h1', h2',
          Lp.coeFn_add
            ((memLp_top_integral_condY π f₁).1.toLp _)
            ((memLp_top_integral_condY π f₂).1.toLp _),
          ae_condY_ae_of_ae_fst π (Lp.coeFn_add f₁ f₂),
          ae_integrable_condY π hf1, ae_integrable_condY π hf2] with y h0 h1 h2 hadd hfg hi1 hi2
        rw [h0, hadd, Pi.add_apply, h1, h2, integral_congr_ae hfg]
        simp only [Pi.add_apply]
        exact integral_add hi1 hi2
      map_smul' := fun c f ↦ by
        apply Lp.ext
        have h1' := MemLp.coeFn_toLp (memLp_top_integral_condY π f).1
        have hc' := MemLp.coeFn_toLp (memLp_top_integral_condY π (c • f)).1
        filter_upwards [hc', h1',
          Lp.coeFn_smul c ((memLp_top_integral_condY π f).1.toLp _),
          ae_condY_ae_of_ae_fst π (Lp.coeFn_smul c f)] with y h0 h1 hsmul hcf
        rw [h0, RingHom.id_apply, hsmul, Pi.smul_apply, h1, integral_congr_ae hcf]
        simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul] }
    1 fun f ↦ by
      rw [one_mul]
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne ?_
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_top_integral_condY π f).1)]
      exact (memLp_top_integral_condY π f).2

/-- A.e. formula `(T* f)(y) = ∫ f(x) π_{Y=y}(dx)` for `condExpAdj`. -/
theorem condExpAdj_ae_apply (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] (f : Lp ℝ ∞ π.fst) :
    (condExpAdj π f : 𝒴 → ℝ) =ᵐ[π.snd] fun y ↦ ∫ x, f x ∂condY π y :=
  MemLp.coeFn_toLp (memLp_top_integral_condY π f).1

/-- Operator norm bound `‖T*‖ ≤ 1`. -/
theorem opNorm_condExpAdj_le_one (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    ‖condExpAdj π‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num : (0 : ℝ) ≤ 1) _

/-- Non-expansiveness `‖T* f‖_{L∞(ν)} ≤ ‖f‖_{L∞(μ)}`. -/
theorem norm_condExpAdj_le (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] (f : Lp ℝ ∞ π.fst) :
    ‖condExpAdj π f‖ ≤ ‖f‖ :=
  (ContinuousLinearMap.le_opNorm (condExpAdj π) f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (opNorm_condExpAdj_le_one π))

/-- Action of `T*` on an indicator function: `(T* 1_A)(y) = π_{Y=y}(A)` `ν`-a.e. -/
theorem condExpAdj_indicatorConstLp (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {A : Set ℝ} (hA : MeasurableSet A) :
    (condExpAdj π (indicatorConstLp ∞ hA (measure_ne_top π.fst A) (1 : ℝ)) :
      𝒴 → ℝ) =ᵐ[π.snd] fun y ↦ (condY π y).real A := by
  have hind := indicatorConstLp_coeFn (p := ∞) (μ := π.fst) (hs := hA)
    (hμs := measure_ne_top π.fst A) (c := (1 : ℝ))
  filter_upwards [condExpAdj_ae_apply π _, ae_condY_ae_of_ae_fst π hind] with y hT h1
  rw [hT, integral_congr_ae h1, integral_indicator_const _ hA]
  simp

end AdjointOperator

end Papers.arxiv_2508_02416
