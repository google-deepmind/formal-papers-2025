module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Lafargue, Adriana Laurindo
   Monteiro, Emmanuelle Claeys, Laurent Risser, Jean-Michel Loubes, "Exposing the Illusion of
   Fairness: Auditing Vulnerabilities to Distributional Manipulation Attacks", arXiv:2507.20708
   (v3), https://arxiv.org/abs/2507.20708. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20708.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Joint Convexity of Quadratic Wasserstein Distance under Mixture-Preserving Couplings

Formalization of the mixture-coupling convexity theorem and its protected-attribute conditional
disintegration corollary from Lafargue, Monteiro, Claeys, Risser, and Loubes (`arXiv:2507.20708v3`).

## Main declarations

* `Papers.arxiv_2507_20708.mixtureCoupling`: convex/linear mixture `w₁ • γ₁ + w₀ • γ₀` of two
  transport plans, with marginal preservation (`isCoupling_mixture`), probability normalization
  (`isProbabilityMeasure_mixture`), and transport-cost linearity
  (`lintegral_mixtureCoupling_edist_sq`, `integral_mixtureCoupling_dist_sq`).
* `Papers.arxiv_2507_20708.wassersteinEDist_two_mixture_sq_le` and
  `Papers.arxiv_2507_20708.wassersteinEDist_two_mixture_toReal_sq_le`: joint convexity of
  `W₂²` under mixture-preserving couplings in `ℝ≥0∞` and `ℝ`.
* `Papers.arxiv_2507_20708.condFeatureMeasure`,
  `Papers.arxiv_2507_20708.map_fst_eq_smul_condFeatureMeasure`,
  `Papers.arxiv_2507_20708.wassersteinEDist_two_fst_le_cond_mixture`: exact protected-group
  marginal disintegration on `X × Bool` and the conditional mixture bound on `W₂²`.
* `Papers.arxiv_2507_20708.strict_cond_mixture_wasserstein_witness` and
  `Papers.arxiv_2507_20708.eq_cond_mixture_wasserstein_witness`: explicit `ℝ × Bool` witnesses
  showing both strict inequality and attained equality.

## Source correspondence

* Appendix K.3 (`main_all.tex:1370`) and Appendix H.4 (`\label{app:sec:proof_ineq}`,
  "Joint convexity of the Wasserstein distance under mixture-preserving coupling",
  `main_all.tex:1069-1119`): `mixtureCoupling`, `isCoupling_mixture`,
  `lintegral_mixtureCoupling_edist_sq`, `integral_mixtureCoupling_dist_sq`,
  `wassersteinEDist_two_mixture_sq_le`, `wassersteinEDist_two_fst_le_cond_mixture`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2507_20708

/-! ### 1. Constructive mixture couplings and transport-cost linearity -/

section MixtureCoupling

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Weighted mixture `w₁ • γ₁ + w₀ • γ₀` of two transport plans `γ₀, γ₁ : Measure (X × Y)`. -/
def mixtureCoupling (w₀ w₁ : ℝ≥0∞) (γ₀ γ₁ : Measure (X × Y)) : Measure (X × Y) :=
  w₁ • γ₁ + w₀ • γ₀

/-- Definitional equation for `mixtureCoupling`. -/
theorem mixtureCoupling_def (w₀ w₁ : ℝ≥0∞) (γ₀ γ₁ : Measure (X × Y)) :
    mixtureCoupling w₀ w₁ γ₀ γ₁ = w₁ • γ₁ + w₀ • γ₀ := by
  rfl

/-- Set evaluation formula for `mixtureCoupling`. -/
@[simp]
theorem mixtureCoupling_apply (w₀ w₁ : ℝ≥0∞) (γ₀ γ₁ : Measure (X × Y)) (s : Set (X × Y)) :
    mixtureCoupling w₀ w₁ γ₀ γ₁ s = w₁ * γ₁ s + w₀ * γ₀ s := by
  rw [mixtureCoupling_def]
  simp only [add_apply, smul_apply, smul_eq_mul]

/-- The mixture `w₁ • γ₁ + w₀ • γ₀` of couplings `γ₀` of `(μ₀, ν₀)` and `γ₁` of `(μ₁, ν₁)`
couples the mixture marginals `w₁ • μ₁ + w₀ • μ₀` and `w₁ • ν₁ + w₀ • ν₀`. -/
theorem isCoupling_mixture {w₀ w₁ : ℝ≥0∞} {γ₀ γ₁ : Measure (X × Y)}
    {μ₀ μ₁ : Measure X} {ν₀ ν₁ : Measure Y}
    (hγ₀ : TauCeti.IsCoupling γ₀ μ₀ ν₀) (hγ₁ : TauCeti.IsCoupling γ₁ μ₁ ν₁) :
    TauCeti.IsCoupling (mixtureCoupling w₀ w₁ γ₀ γ₁) (w₁ • μ₁ + w₀ • μ₀) (w₁ • ν₁ + w₀ • ν₀) := by
  rw [mixtureCoupling_def]
  exact (hγ₁.smul w₁).add (hγ₀.smul w₀)

/-- A convex mixture `w₁ • γ₁ + w₀ • γ₀` (`w₁ + w₀ = 1`) of two probability plans is a
probability measure. -/
theorem isProbabilityMeasure_mixture_of_prob {w₀ w₁ : ℝ≥0∞} (hw : w₁ + w₀ = 1)
    {γ₀ γ₁ : Measure (X × Y)} [IsProbabilityMeasure γ₀] [IsProbabilityMeasure γ₁] :
    IsProbabilityMeasure (mixtureCoupling w₀ w₁ γ₀ γ₁) := by
  refine ⟨?_⟩
  rw [mixtureCoupling_apply, measure_univ, measure_univ, mul_one, mul_one, hw]

/-- A convex mixture (`w₁ + w₀ = 1`) of couplings whose source marginals are probability measures
is a probability measure. -/
theorem isProbabilityMeasure_mixture {w₀ w₁ : ℝ≥0∞} (hw : w₁ + w₀ = 1)
    {γ₀ γ₁ : Measure (X × Y)} {μ₀ μ₁ : Measure X} {ν₀ ν₁ : Measure Y}
    (hγ₀ : TauCeti.IsCoupling γ₀ μ₀ ν₀) (hγ₁ : TauCeti.IsCoupling γ₁ μ₁ ν₁)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] :
    IsProbabilityMeasure (mixtureCoupling w₀ w₁ γ₀ γ₁) := by
  have := hγ₀.isProbabilityMeasure
  have := hγ₁.isProbabilityMeasure
  exact isProbabilityMeasure_mixture_of_prob hw

/-- Exact `ℝ≥0∞` linearity of the squared extended-distance transport cost under
`mixtureCoupling`. -/
theorem lintegral_mixtureCoupling_edist_sq [EDist X] (w₀ w₁ : ℝ≥0∞) (γ₀ γ₁ : Measure (X × X)) :
    ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂mixtureCoupling w₀ w₁ γ₀ γ₁ =
      w₁ * ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ₁ +
        w₀ * ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ₀ := by
  rw [mixtureCoupling_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, smul_eq_mul, smul_eq_mul]

/-- Exact real linearity of the squared-distance Bochner transport cost under `mixtureCoupling` for
finite weights and integrable component transport costs. -/
theorem integral_mixtureCoupling_dist_sq [PseudoMetricSpace X] {w₀ w₁ : ℝ≥0∞}
    (hw₀ : w₀ ≠ ∞) (hw₁ : w₁ ≠ ∞) {γ₀ γ₁ : Measure (X × X)}
    (h₀ : Integrable (fun z : X × X ↦ dist z.1 z.2 ^ 2) γ₀)
    (h₁ : Integrable (fun z : X × X ↦ dist z.1 z.2 ^ 2) γ₁) :
    ∫ z, dist z.1 z.2 ^ 2 ∂mixtureCoupling w₀ w₁ γ₀ γ₁ =
      w₁.toReal * ∫ z, dist z.1 z.2 ^ 2 ∂γ₁ +
        w₀.toReal * ∫ z, dist z.1 z.2 ^ 2 ∂γ₀ := by
  rw [mixtureCoupling_def,
    integral_add_measure (h₁.smul_measure hw₁) (h₀.smul_measure hw₀),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]

/-- Real-weight version of `integral_mixtureCoupling_dist_sq` for `π ∈ [0, 1]`. -/
theorem integral_mixtureCoupling_real_dist_sq [PseudoMetricSpace X] {π : ℝ}
    (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1) {γ₀ γ₁ : Measure (X × X)}
    (h₀ : Integrable (fun z : X × X ↦ dist z.1 z.2 ^ 2) γ₀)
    (h₁ : Integrable (fun z : X × X ↦ dist z.1 z.2 ^ 2) γ₁) :
    ∫ z, dist z.1 z.2 ^ 2 ∂mixtureCoupling (ENNReal.ofReal (1 - π)) (ENNReal.ofReal π) γ₀ γ₁ =
      π * ∫ z, dist z.1 z.2 ^ 2 ∂γ₁ + (1 - π) * ∫ z, dist z.1 z.2 ^ 2 ∂γ₀ := by
  rw [integral_mixtureCoupling_dist_sq ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top h₀ h₁,
    ENNReal.toReal_ofReal hπ₀, ENNReal.toReal_ofReal (sub_nonneg.2 hπ₁)]

end MixtureCoupling

/-! ### 2. Joint convexity of `W₂²` and conditional disintegration on `X × Bool` -/

section JointConvexity

variable {X : Type*} [MeasurableSpace X]

/-- Coupling-level quadratic Wasserstein upper bound via `mixtureCoupling`. -/
theorem wassersteinEDist_two_mixture_sq_le_of_isCoupling [EDist X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (w₀ w₁ : ℝ≥0∞) {γ₀ γ₁ : Measure (X × X)} {μ₀ μ₁ ν₀ ν₁ : Measure X}
    (hγ₀ : TauCeti.IsCoupling γ₀ μ₀ ν₀) (hγ₁ : TauCeti.IsCoupling γ₁ μ₁ ν₁) :
    TauCeti.wassersteinEDist 2 (w₁ • μ₁ + w₀ • μ₀) (w₁ • ν₁ + w₀ • ν₀) ^ (2 : ℝ) ≤
      w₁ * ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ₁ +
        w₀ * ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ₀ := by
  have hmix := isCoupling_mixture (w₀ := w₀) (w₁ := w₁) hγ₀ hγ₁
  have hle := TauCeti.wassersteinEDist_rpow_le_lintegral hd two_ne_zero ENNReal.ofNat_ne_top hmix
  rw [ENNReal.toReal_ofNat] at hle
  exact hle.trans_eq (lintegral_mixtureCoupling_edist_sq w₀ w₁ γ₀ γ₁)

private lemma wassersteinEDist_two_smul_sq [EDist X]
    (w : ℝ≥0∞) (hw : w ≠ ∞) (μ ν : Measure X) :
    TauCeti.wassersteinEDist 2 (w • μ) (w • ν) ^ (2 : ℝ) =
      w * TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) := by
  rcases eq_or_ne w 0 with rfl | hw₀
  · have h0 : TauCeti.wassersteinEDist 2 (0 : Measure X) 0 = 0 :=
      le_zero_iff.1
        ((TauCeti.wassersteinEDist_le (TauCeti.isCoupling_zero (X := X) (Y := X)) 2).trans_eq
          eLpNorm_measure_zero)
    simp [h0]
  · rw [TauCeti.wassersteinEDist_smul hw₀ hw, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul]
    have hdiv : ((1 / (2 : ℝ≥0∞)).toReal) * 2 = 1 := by
      rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    rw [hdiv, ENNReal.rpow_one]

/-- **Joint convexity of `W₂²` under mixture-preserving coupling** (`ℝ≥0∞` form,
`main_all.tex:1084-1086, 1115-1117`). -/
theorem wassersteinEDist_two_mixture_sq_le [EDist X] {p₀ p₁ : ℝ≥0∞}
    (hp₀ : p₀ ≠ ∞) (hp₁ : p₁ ≠ ∞) (μ₀ μ₁ ν₀ ν₁ : Measure X) :
    TauCeti.wassersteinEDist 2 (p₁ • μ₁ + p₀ • μ₀) (p₁ • ν₁ + p₀ • ν₀) ^ (2 : ℝ) ≤
      p₁ * TauCeti.wassersteinEDist 2 μ₁ ν₁ ^ (2 : ℝ) +
        p₀ * TauCeti.wassersteinEDist 2 μ₀ ν₀ ^ (2 : ℝ) := by
  have hadd := TauCeti.wassersteinEDist_add_rpow_le (p := 2) (p₁ • μ₁) (p₀ • μ₀)
    (p₁ • ν₁) (p₀ • ν₀)
  rw [ENNReal.toReal_ofNat] at hadd
  exact hadd.trans_eq (by
    rw [wassersteinEDist_two_smul_sq p₁ hp₁ μ₁ ν₁, wassersteinEDist_two_smul_sq p₀ hp₀ μ₀ ν₀])

/-- Convex-combination (`p₁ + p₀ = 1`) specialization of `wassersteinEDist_two_mixture_sq_le`. -/
theorem wassersteinEDist_two_conv_mixture_sq_le [EDist X] {p₀ p₁ : ℝ≥0∞}
    (hp : p₁ + p₀ = 1) (μ₀ μ₁ ν₀ ν₁ : Measure X) :
    TauCeti.wassersteinEDist 2 (p₁ • μ₁ + p₀ • μ₀) (p₁ • ν₁ + p₀ • ν₀) ^ (2 : ℝ) ≤
      p₁ * TauCeti.wassersteinEDist 2 μ₁ ν₁ ^ (2 : ℝ) +
        p₀ * TauCeti.wassersteinEDist 2 μ₀ ν₀ ^ (2 : ℝ) := by
  obtain ⟨hp₁, hp₀⟩ := ENNReal.add_ne_top.1 (hp ▸ ENNReal.one_ne_top)
  exact wassersteinEDist_two_mixture_sq_le hp₀ hp₁ μ₀ μ₁ ν₀ ν₁

/-- Real-valued `.toReal ^ 2` joint convexity of `W₂²` for finite-distance components and real
weights `π ∈ [0, 1]`. -/
theorem wassersteinEDist_two_mixture_toReal_sq_le [EDist X] {π : ℝ}
    (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1) {μ₀ μ₁ ν₀ ν₁ : Measure X}
    (hfin₀ : TauCeti.wassersteinEDist 2 μ₀ ν₀ ≠ ∞)
    (hfin₁ : TauCeti.wassersteinEDist 2 μ₁ ν₁ ≠ ∞) :
    (TauCeti.wassersteinEDist 2
        (ENNReal.ofReal π • μ₁ + ENNReal.ofReal (1 - π) • μ₀)
        (ENNReal.ofReal π • ν₁ + ENNReal.ofReal (1 - π) • ν₀)).toReal ^ 2 ≤
      π * (TauCeti.wassersteinEDist 2 μ₁ ν₁).toReal ^ 2 +
        (1 - π) * (TauCeti.wassersteinEDist 2 μ₀ ν₀).toReal ^ 2 := by
  have hle := wassersteinEDist_two_mixture_sq_le
    (ENNReal.ofReal_ne_top (r := 1 - π)) (ENNReal.ofReal_ne_top (r := π)) μ₀ μ₁ ν₀ ν₁
  have htop₁ : ENNReal.ofReal π * TauCeti.wassersteinEDist 2 μ₁ ν₁ ^ (2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin₁)
  have htop₀ : ENNReal.ofReal (1 - π) * TauCeti.wassersteinEDist 2 μ₀ ν₀ ^ (2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin₀)
  have hfin_rhs := ENNReal.add_ne_top.2 ⟨htop₁, htop₀⟩
  have hreal := ENNReal.toReal_mono hfin_rhs hle
  rw [ENNReal.toReal_add htop₁ htop₀, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hπ₀, ENNReal.toReal_ofReal (sub_nonneg.2 hπ₁)] at hreal
  simpa only [ENNReal.rpow_two, ENNReal.toReal_pow] using hreal

/-- Protected-group conditional feature distribution `Q_s := (Q[|{z | z.2 = s}]).map Prod.fst`
on `X` induced by a joint measure `Q : Measure (X × Bool)`. -/
def condFeatureMeasure (Q : Measure (X × Bool)) (s : Bool) : Measure X :=
  (Q[|{z : X × Bool | z.2 = s}]).map Prod.fst

/-- Definitional equation for `condFeatureMeasure`. -/
theorem condFeatureMeasure_def (Q : Measure (X × Bool)) (s : Bool) :
    condFeatureMeasure Q s = (Q[|{z : X × Bool | z.2 = s}]).map Prod.fst := by
  rfl

/-- Evaluation of `condFeatureMeasure` on a measurable set `A : Set X`. -/
@[simp]
theorem condFeatureMeasure_apply (Q : Measure (X × Bool)) (s : Bool) {A : Set X}
    (hA : MeasurableSet A) :
    condFeatureMeasure Q s A =
      (Q {z : X × Bool | z.2 = s})⁻¹ * Q ({z : X × Bool | z.2 = s} ∩ (Prod.fst ⁻¹' A)) := by
  have hs : MeasurableSet {z : X × Bool | z.2 = s} :=
    measurable_snd (measurableSet_singleton s)
  rw [condFeatureMeasure_def, Measure.map_apply measurable_fst hA, ProbabilityTheory.cond_apply hs]

/-- When `Q` is a finite measure and the protected group `s` has positive probability,
`condFeatureMeasure Q s` is a probability measure. -/
theorem isProbabilityMeasure_condFeatureMeasure (Q : Measure (X × Bool)) [IsFiniteMeasure Q]
    {s : Bool} (hs : 0 < Q {z : X × Bool | z.2 = s}) :
    IsProbabilityMeasure (condFeatureMeasure Q s) := by
  have : IsProbabilityMeasure (Q[|{z : X × Bool | z.2 = s}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hs.ne'
  rw [condFeatureMeasure_def]
  infer_instance

/-- **Exact marginal disintegration on `X × Bool`**: the feature marginal `Q.map Prod.fst` equals
the protected-group mixture of the conditional feature distributions. -/
theorem map_fst_eq_smul_condFeatureMeasure (Q : Measure (X × Bool)) [IsFiniteMeasure Q] :
    Q.map Prod.fst =
      Q {z : X × Bool | z.2 = true} • condFeatureMeasure Q true +
        Q {z : X × Bool | z.2 = false} • condFeatureMeasure Q false := by
  have hfib := ProbabilityTheory.sum_meas_smul_cond_fiber (X := Prod.snd) measurable_snd Q
  rw [Fintype.sum_bool] at hfib
  have hQ : Q = Q {z : X × Bool | z.2 = true} • Q[|{z : X × Bool | z.2 = true}] +
      Q {z : X × Bool | z.2 = false} • Q[|{z : X × Bool | z.2 = false}] := by
    simpa [Set.preimage, Set.mem_singleton_iff] using hfib.symm
  conv_lhs => rw [hQ]
  rw [Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_fst.aemeasurable, condFeatureMeasure_def,
    condFeatureMeasure_def]

/-- **Corollary (joint convexity of `W₂²` for conditional protected-group distributions, `ℝ≥0∞`)**
(`main_all.tex:1071-1086, 1370`): whenever `Q_n` and `Q_t` share the same group proportion
`π := Q_n {z | z.2 = true} = Q_t {z | z.2 = true}`, the marginal `W₂²` is bounded by the
`π`-weighted mixture of the conditional `W₂²` values. -/
theorem wassersteinEDist_two_fst_le_cond_mixture [EDist X]
    (Q_n Q_t : Measure (X × Bool)) [IsProbabilityMeasure Q_n] [IsProbabilityMeasure Q_t]
    (hπ : Q_n {z : X × Bool | z.2 = true} = Q_t {z : X × Bool | z.2 = true}) :
    let π := Q_n {z : X × Bool | z.2 = true}
    TauCeti.wassersteinEDist 2 (Q_n.map Prod.fst) (Q_t.map Prod.fst) ^ (2 : ℝ) ≤
      π * TauCeti.wassersteinEDist 2
          (condFeatureMeasure Q_n true) (condFeatureMeasure Q_t true) ^ (2 : ℝ) +
        (1 - π) * TauCeti.wassersteinEDist 2
          (condFeatureMeasure Q_n false) (condFeatureMeasure Q_t false) ^ (2 : ℝ) := by
  intro π
  have hm : MeasurableSet {z : X × Bool | z.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  have hcompl : {z : X × Bool | z.2 = false} = {z : X × Bool | z.2 = true}ᶜ := by
    ext z; cases z.2 <;> simp
  have hfalse_n : Q_n {z : X × Bool | z.2 = false} = 1 - π := by
    rw [hcompl, measure_compl hm (measure_ne_top Q_n _), measure_univ]
  have hfalse_t : Q_t {z : X × Bool | z.2 = false} = 1 - π := by
    rw [hcompl, measure_compl hm (measure_ne_top Q_t _), measure_univ, ← hπ]
  rw [map_fst_eq_smul_condFeatureMeasure Q_n, map_fst_eq_smul_condFeatureMeasure Q_t,
    ← hπ, hfalse_n, hfalse_t]
  exact wassersteinEDist_two_mixture_sq_le
    (ENNReal.sub_ne_top ENNReal.one_ne_top) (measure_ne_top Q_n _)
    (condFeatureMeasure Q_n false) (condFeatureMeasure Q_n true)
    (condFeatureMeasure Q_t false) (condFeatureMeasure Q_t true)

/-- Real-valued `.toReal ^ 2` conditional mixture bound on `W₂²(Q_n.map fst, Q_t.map fst)`. -/
theorem wassersteinEDist_two_fst_toReal_sq_le_cond_mixture [EDist X]
    (Q_n Q_t : Measure (X × Bool)) [IsProbabilityMeasure Q_n] [IsProbabilityMeasure Q_t]
    (hπ : Q_n {z : X × Bool | z.2 = true} = Q_t {z : X × Bool | z.2 = true})
    (hfin_true : TauCeti.wassersteinEDist 2
      (condFeatureMeasure Q_n true) (condFeatureMeasure Q_t true) ≠ ∞)
    (hfin_false : TauCeti.wassersteinEDist 2
      (condFeatureMeasure Q_n false) (condFeatureMeasure Q_t false) ≠ ∞) :
    let π := (Q_n {z : X × Bool | z.2 = true}).toReal
    (TauCeti.wassersteinEDist 2 (Q_n.map Prod.fst) (Q_t.map Prod.fst)).toReal ^ 2 ≤
      π * (TauCeti.wassersteinEDist 2
          (condFeatureMeasure Q_n true) (condFeatureMeasure Q_t true)).toReal ^ 2 +
        (1 - π) * (TauCeti.wassersteinEDist 2
          (condFeatureMeasure Q_n false) (condFeatureMeasure Q_t false)).toReal ^ 2 := by
  intro π
  have hle := wassersteinEDist_two_fst_le_cond_mixture Q_n Q_t hπ
  have hπ_top : Q_n {z : X × Bool | z.2 = true} ≠ ∞ := measure_ne_top Q_n _
  have hsub_top : 1 - Q_n {z : X × Bool | z.2 = true} ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
  have hle_one : Q_n {z : X × Bool | z.2 = true} ≤ 1 := prob_le_one
  have hsub_real : (1 - Q_n {z : X × Bool | z.2 = true}).toReal = 1 - π := by
    rw [ENNReal.toReal_sub_of_le hle_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have hfin_rhs :
      Q_n {z : X × Bool | z.2 = true} * TauCeti.wassersteinEDist 2
          (condFeatureMeasure Q_n true) (condFeatureMeasure Q_t true) ^ (2 : ℝ) +
        (1 - Q_n {z : X × Bool | z.2 = true}) * TauCeti.wassersteinEDist 2
          (condFeatureMeasure Q_n false) (condFeatureMeasure Q_t false) ^ (2 : ℝ) ≠ ∞ := by
    refine ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top hπ_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin_true),
       ENNReal.mul_ne_top hsub_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin_false)⟩
  have hreal := ENNReal.toReal_mono hfin_rhs hle
  rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top hπ_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin_true))
      (ENNReal.mul_ne_top hsub_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin_false)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, hsub_real] at hreal
  simpa only [ENNReal.rpow_two, ENNReal.toReal_pow] using hreal

end JointConvexity

/-! ### 3. Sharpness witnesses on `ℝ × Bool` -/

section Witnesses

private lemma condFeatureMeasure_two_dirac (x₀ x₁ : ℝ) :
    let Q : Measure (ℝ × Bool) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (x₀, false) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (x₁, true)
    IsProbabilityMeasure Q ∧
    Q {z : ℝ × Bool | z.2 = true} = 2⁻¹ ∧
    Q.map Prod.fst = (2⁻¹ : ℝ≥0∞) • Measure.dirac x₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁ ∧
    condFeatureMeasure Q true = Measure.dirac x₁ ∧
    condFeatureMeasure Q false = Measure.dirac x₀ := by
  intro Q
  have hprob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    simp only [Q, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [ENNReal.inv_two_add_inv_two]
  have hπ : Q {z : ℝ × Bool | z.2 = true} = 2⁻¹ := by
    simp [Q]
  have hmap : Q.map Prod.fst =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac x₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁ := by
    rw [Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst,
      Measure.map_dirac' measurable_fst]
  have hcond_t : condFeatureMeasure Q true = Measure.dirac x₁ := by
    ext A hA
    rw [condFeatureMeasure_apply Q true hA, hπ, inv_inv]
    have hinter : {z : ℝ × Bool | z.2 = true} ∩ (Prod.fst ⁻¹' A) =
        {z : ℝ × Bool | z.2 = true ∧ z.1 ∈ A} := rfl
    rw [hinter]
    simp only [Q, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases hx₁ : x₁ ∈ A
    · simp only [hx₁, and_self, Set.indicator_of_mem, Set.mem_ofPred_eq, Pi.one_apply, mul_one,
        Bool.false_eq_true, false_and, not_false_eq_true, Set.indicator_of_notMem, mul_zero,
        zero_add]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    · simp [hx₁]
  have hcond_f : condFeatureMeasure Q false = Measure.dirac x₀ := by
    ext A hA
    have hπf : Q {z : ℝ × Bool | z.2 = false} = 2⁻¹ := by simp [Q]
    rw [condFeatureMeasure_apply Q false hA, hπf, inv_inv]
    have hinter : {z : ℝ × Bool | z.2 = false} ∩ (Prod.fst ⁻¹' A) =
        {z : ℝ × Bool | z.2 = false ∧ z.1 ∈ A} := rfl
    rw [hinter]
    simp only [Q, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases hx₀ : x₀ ∈ A
    · simp only [hx₀, and_self, Set.indicator_of_mem, Set.mem_ofPred_eq, Pi.one_apply, mul_one,
        Bool.true_eq_false, false_and, not_false_eq_true, Set.indicator_of_notMem, mul_zero,
        add_zero]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    · simp [hx₀]
  exact ⟨hprob, hπ, hmap, hcond_t, hcond_f⟩

/-- **Strict-inequality witness on `ℝ × Bool`**: swapping the feature values `0` and `1` across
groups yields identical `Prod.fst` marginals (`W₂² = 0`) while the conditional mixture bound equals
`1`. -/
theorem strict_cond_mixture_wasserstein_witness :
    let Q_n : Measure (ℝ × Bool) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (0, false) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, true)
    let Q_t : Measure (ℝ × Bool) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, false) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (0, true)
    let π := Q_n {z : ℝ × Bool | z.2 = true}
    IsProbabilityMeasure Q_n ∧ IsProbabilityMeasure Q_t ∧
      Q_n {z : ℝ × Bool | z.2 = true} = Q_t {z : ℝ × Bool | z.2 = true} ∧
      π = 2⁻¹ ∧
      TauCeti.wassersteinEDist 2 (Q_n.map Prod.fst) (Q_t.map Prod.fst) ^ (2 : ℝ) = 0 ∧
      π * TauCeti.wassersteinEDist 2
          (condFeatureMeasure Q_n true) (condFeatureMeasure Q_t true) ^ (2 : ℝ) +
        (1 - π) * TauCeti.wassersteinEDist 2
          (condFeatureMeasure Q_n false) (condFeatureMeasure Q_t false) ^ (2 : ℝ) = 1 ∧
      TauCeti.wassersteinEDist 2 (Q_n.map Prod.fst) (Q_t.map Prod.fst) ^ (2 : ℝ) <
        π * TauCeti.wassersteinEDist 2
            (condFeatureMeasure Q_n true) (condFeatureMeasure Q_t true) ^ (2 : ℝ) +
          (1 - π) * TauCeti.wassersteinEDist 2
            (condFeatureMeasure Q_n false) (condFeatureMeasure Q_t false) ^ (2 : ℝ) := by
  intro Q_n Q_t π
  obtain ⟨hpn, hπn, hmapn, hcnt, hcnf⟩ := condFeatureMeasure_two_dirac 0 1
  obtain ⟨hpt, hπt, hmapt, hctt, hctf⟩ := condFeatureMeasure_two_dirac 1 0
  have hmap_eq : Q_n.map Prod.fst = Q_t.map Prod.fst := by
    rw [hmapn, hmapt, add_comm]
  have hW_lhs : TauCeti.wassersteinEDist 2 (Q_n.map Prod.fst) (Q_t.map Prod.fst) ^ (2 : ℝ) = 0 := by
    rw [hmap_eq, TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist]
    simp
  have hWt : TauCeti.wassersteinEDist 2
      (condFeatureMeasure Q_n true) (condFeatureMeasure Q_t true) ^ (2 : ℝ) = 1 := by
    rw [hcnt, hctt, TauCeti.wassersteinEDist_dirac_dirac two_ne_zero, edist_dist, Real.dist_eq]
    norm_num
  have hWf : TauCeti.wassersteinEDist 2
      (condFeatureMeasure Q_n false) (condFeatureMeasure Q_t false) ^ (2 : ℝ) = 1 := by
    rw [hcnf, hctf, TauCeti.wassersteinEDist_dirac_dirac two_ne_zero, edist_dist, Real.dist_eq]
    norm_num
  have hsub : 1 - π = (2⁻¹ : ℝ≥0∞) := by
    dsimp only [π]; rw [hπn]
    exact ENNReal.sub_eq_of_eq_add (by simp) ENNReal.inv_two_add_inv_two.symm
  have hπ_eq : π = 2⁻¹ := hπn
  have hW_rhs :
      π * TauCeti.wassersteinEDist 2
          (condFeatureMeasure Q_n true) (condFeatureMeasure Q_t true) ^ (2 : ℝ) +
        (1 - π) * TauCeti.wassersteinEDist 2
          (condFeatureMeasure Q_n false) (condFeatureMeasure Q_t false) ^ (2 : ℝ) = 1 := by
    rw [hWt, hWf, mul_one, mul_one, hsub, hπ_eq, ENNReal.inv_two_add_inv_two]
  refine ⟨hpn, hpt, hπn.trans hπt.symm, hπn, hW_lhs, hW_rhs, ?_⟩
  rw [hW_lhs, hW_rhs]
  exact zero_lt_one

/-- **Equality witness on `ℝ × Bool`**: uniformly shifting both groups by `+1` achieves exact
equality `W₂²(Q_n.map fst, Q_t.map fst) = 1 = π * 1 + (1 - π) * 1`. -/
theorem eq_cond_mixture_wasserstein_witness :
    let Q_n : Measure (ℝ × Bool) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (0, false) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, true)
    let Q_t : Measure (ℝ × Bool) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, false) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (2, true)
    let π := Q_n {z : ℝ × Bool | z.2 = true}
    IsProbabilityMeasure Q_n ∧ IsProbabilityMeasure Q_t ∧
      Q_n {z : ℝ × Bool | z.2 = true} = Q_t {z : ℝ × Bool | z.2 = true} ∧
      π = 2⁻¹ ∧
      TauCeti.wassersteinEDist 2 (Q_n.map Prod.fst) (Q_t.map Prod.fst) ^ (2 : ℝ) = 1 ∧
      TauCeti.wassersteinEDist 2 (Q_n.map Prod.fst) (Q_t.map Prod.fst) ^ (2 : ℝ) =
        π * TauCeti.wassersteinEDist 2
            (condFeatureMeasure Q_n true) (condFeatureMeasure Q_t true) ^ (2 : ℝ) +
          (1 - π) * TauCeti.wassersteinEDist 2
            (condFeatureMeasure Q_n false) (condFeatureMeasure Q_t false) ^ (2 : ℝ) := by
  intro Q_n Q_t π
  obtain ⟨hpn, hπn, hmapn, hcnt, hcnf⟩ := condFeatureMeasure_two_dirac 0 1
  obtain ⟨hpt, hπt, hmapt, hctt, hctf⟩ := condFeatureMeasure_two_dirac 1 2
  have hWt : TauCeti.wassersteinEDist 2
      (condFeatureMeasure Q_n true) (condFeatureMeasure Q_t true) ^ (2 : ℝ) = 1 := by
    rw [hcnt, hctt, TauCeti.wassersteinEDist_dirac_dirac two_ne_zero, edist_dist, Real.dist_eq]
    norm_num
  have hWf : TauCeti.wassersteinEDist 2
      (condFeatureMeasure Q_n false) (condFeatureMeasure Q_t false) ^ (2 : ℝ) = 1 := by
    rw [hcnf, hctf, TauCeti.wassersteinEDist_dirac_dirac two_ne_zero, edist_dist, Real.dist_eq]
    norm_num
  have hsub : 1 - π = (2⁻¹ : ℝ≥0∞) := by
    dsimp only [π]; rw [hπn]
    exact ENNReal.sub_eq_of_eq_add (by simp) ENNReal.inv_two_add_inv_two.symm
  have hπ_eq : π = 2⁻¹ := hπn
  have hW_rhs :
      π * TauCeti.wassersteinEDist 2
          (condFeatureMeasure Q_n true) (condFeatureMeasure Q_t true) ^ (2 : ℝ) +
        (1 - π) * TauCeti.wassersteinEDist 2
          (condFeatureMeasure Q_n false) (condFeatureMeasure Q_t false) ^ (2 : ℝ) = 1 := by
    rw [hWt, hWf, mul_one, mul_one, hsub, hπ_eq, ENNReal.inv_two_add_inv_two]
  have hle : TauCeti.wassersteinEDist 2 (Q_n.map Prod.fst) (Q_t.map Prod.fst) ^ (2 : ℝ) ≤ 1 :=
    (wassersteinEDist_two_fst_le_cond_mixture Q_n Q_t (hπn.trans hπt.symm)).trans_eq hW_rhs
  have hge_one :
      1 ≤ TauCeti.wassersteinEDist 2 (Q_n.map Prod.fst) (Q_t.map Prod.fst) := by
    refine TauCeti.le_wassersteinEDist fun σ hσ ↦ ?_
    have : IsProbabilityMeasure (Q_n.map Prod.fst) := inferInstance
    have : IsProbabilityMeasure (Q_t.map Prod.fst) := inferInstance
    have : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
    have h2inv : (2⁻¹ : ℝ≥0∞) ≠ ∞ := by simp
    have hi0 : Integrable (fun x : ℝ ↦ x) (Measure.dirac 0) :=
      integrable_dirac (a := (0 : ℝ)) (f := fun x : ℝ ↦ x) eNorm_lt_top
    have hi1 : Integrable (fun x : ℝ ↦ x) (Measure.dirac 1) :=
      integrable_dirac (a := (1 : ℝ)) (f := fun x : ℝ ↦ x) eNorm_lt_top
    have hi2 : Integrable (fun x : ℝ ↦ x) (Measure.dirac 2) :=
      integrable_dirac (a := (2 : ℝ)) (f := fun x : ℝ ↦ x) eNorm_lt_top
    have hint_n : Integrable (fun x : ℝ ↦ x) (Q_n.map Prod.fst) := by
      rw [hmapn]
      exact (hi0.smul_measure h2inv).add_measure (hi1.smul_measure h2inv)
    have hint_t : Integrable (fun x : ℝ ↦ x) (Q_t.map Prod.fst) := by
      rw [hmapt]
      exact (hi1.smul_measure h2inv).add_measure (hi2.smul_measure h2inv)
    have hmean_n : ∫ x : ℝ, x ∂(Q_n.map Prod.fst) = 1 / 2 := by
      rw [hmapn, integral_add_measure (hi0.smul_measure h2inv) (hi1.smul_measure h2inv),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp [ENNReal.toReal_inv]
    have hmean_t : ∫ x : ℝ, x ∂(Q_t.map Prod.fst) = 3 / 2 := by
      rw [hmapt, integral_add_measure (hi1.smul_measure h2inv) (hi2.smul_measure h2inv),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp [ENNReal.toReal_inv]; norm_num
    have hdiff : ∫ z : ℝ × ℝ, (z.2 - z.1) ∂σ = 1 := by
      have hfst : ∫ z : ℝ × ℝ, z.1 ∂σ = 1 / 2 :=
        (hσ.integral_comp_fst (f := fun x : ℝ ↦ x) aestronglyMeasurable_id).trans hmean_n
      have hsnd : ∫ z : ℝ × ℝ, z.2 ∂σ = 3 / 2 :=
        (hσ.integral_comp_snd (f := fun x : ℝ ↦ x) aestronglyMeasurable_id).trans hmean_t
      rw [integral_sub (hσ.integrable_comp_snd hint_t) (hσ.integrable_comp_fst hint_n),
        hsnd, hfst]
      norm_num
    have hint_sub : Integrable (fun z : ℝ × ℝ ↦ z.2 - z.1) σ :=
      (hσ.integrable_comp_snd hint_t).sub (hσ.integrable_comp_fst hint_n)
    have habs : (1 : ℝ) ≤ ∫ z : ℝ × ℝ, ‖z.2 - z.1‖ ∂σ := by
      calc (1 : ℝ) = ‖∫ z : ℝ × ℝ, (z.2 - z.1) ∂σ‖ := by rw [hdiff]; norm_num
        _ ≤ ∫ z : ℝ × ℝ, ‖z.2 - z.1‖ ∂σ := norm_integral_le_integral_norm _
    have h1_enn : (1 : ℝ≥0∞) ≤ eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 1 σ := by
      rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
      calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
        _ ≤ ENNReal.ofReal (∫ z : ℝ × ℝ, ‖z.2 - z.1‖ ∂σ) := ENNReal.ofReal_le_ofReal habs
        _ = ∫⁻ z : ℝ × ℝ, ENNReal.ofReal ‖z.2 - z.1‖ ∂σ :=
            ofReal_integral_eq_lintegral_ofReal hint_sub.norm (.of_forall fun z ↦ norm_nonneg _)
        _ = ∫⁻ z : ℝ × ℝ, ‖edist z.1 z.2‖ₑ ∂σ := by
            refine lintegral_congr fun z ↦ ?_
            rw [ofReal_norm, edist_comm, eDist_eq_eNorm_sub, eNorm_eNorm]
    exact h1_enn.trans (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  have hge : 1 ≤ TauCeti.wassersteinEDist 2 (Q_n.map Prod.fst) (Q_t.map Prod.fst) ^ (2 : ℝ) := by
    simpa using ENNReal.rpow_le_rpow hge_one (by norm_num : (0 : ℝ) ≤ 2)
  have hW_eq : TauCeti.wassersteinEDist 2 (Q_n.map Prod.fst) (Q_t.map Prod.fst) ^ (2 : ℝ) = 1 :=
    le_antisymm hle hge
  exact ⟨hpn, hpt, hπn.trans hπt.symm, hπn, hW_eq, hW_eq.trans hW_rhs.symm⟩

end Witnesses

end Papers.arxiv_2507_20708
