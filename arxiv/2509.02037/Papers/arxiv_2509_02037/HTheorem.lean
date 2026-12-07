module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeon Cho, Byung-Hoon Hwang, Myeong-Su
   Lee, Seok-Bae Yun, "Relativistic BGK model for reactive gas mixtures", arXiv:2509.02037 (v1),
   https://arxiv.org/abs/2509.02037, DOI: https://doi.org/10.3934/krm.2026018. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2509_02037.Defs
public import Papers.arxiv_2509_02037.LorentzInvariance

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Relativistic H-Theorem and 1D Spatially Homogeneous ODE Properties

This module formalizes Theorem 3.4 (`\label{htheorem2}`, the relativistic H-theorem with
equality characterization) and the Section 4 one-dimensional spatially homogeneous ODE
conservation and entropy dissipation laws (`\eqref{simplified}`–`\eqref{H thm num}`) for
`arXiv:2509.02037v1`, verified under standard Lean axioms.

## Main declarations

* `sub_mul_log_div_nonpos`, `sub_mul_log_div_eq_zero_iff`: elementary scalar H-inequality
  `(b - a) * log (a / b) ≤ 0` with equality iff `a = b`.
* `integral_bgkRelaxation_mul_log_juttner_eq_zero`: vanishing of the BGK relaxation operator
  tested against `log (h³ J_i / g_{s_i})` under `MassActionLaw` and `ConservationConstraints`.
* `theorem_htheorem2`, `theorem_htheorem2_continuous_eq_iff`: Theorem 3.4,
  establishing non-positivity of entropy production and equality characterization
  `f_i = J_i` (a.e. and pointwise when continuous).
* `energy1D`, `juttner1D`, `bgkRelaxation1D`, `ConservationConstraints1D`: 1D momentum-space
  definitions from Section 4 (`\eqref{simplified}`).
* `ode1D_pair_conservation`, `ode1D_energy_momentum_conservation`, `ode1D_entropy_dissipation`:
  time derivatives of species pairs (`\eqref{conservation1}`), energy and momentum
  (`\eqref{conservation2}`), and entropy (`\eqref{H thm num}`) along 1D homogeneous solutions.

## Source correspondence

* `relativistic_BGK_model_gas_mixtures_07_04_2024.tex`
  (`htheorem2`, `\eqref{simplified}`, `\eqref{conservation1}`, `\eqref{conservation2}`,
  `\eqref{H thm num}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2509_02037

/-! ### Elementary scalar H-inequality -/

/-- Strict negativity of `(b - a) * log (a / b)` for distinct positive reals `a ≠ b`. -/
private theorem sub_mul_log_div_lt_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    (b - a) * Real.log (a / b) < 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : 0 < b - a := sub_pos.mpr hlt
    have hlog : Real.log (a / b) < 0 :=
      Real.log_neg (div_pos ha hb) ((div_lt_one hb).mpr hlt)
    exact mul_neg_of_pos_of_neg hsub hlog
  · have hsub : b - a < 0 := sub_neg.mpr hgt
    have hlog : 0 < Real.log (a / b) := Real.log_pos ((one_lt_div hb).mpr hgt)
    exact mul_neg_of_neg_of_pos hsub hlog

/-- Elementary H-inequality `(b - a) * log (a / b) ≤ 0` for positive reals `a, b`. -/
theorem sub_mul_log_div_nonpos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) * Real.log (a / b) ≤ 0 := by
  by_cases h : a = b
  · subst h
    simp
  · exact (sub_mul_log_div_lt_zero ha hb h).le

/-- Equality characterization in the elementary H-inequality `(b - a) * log (a / b) = 0 ↔ a = b`
for positive reals `a, b`. -/
theorem sub_mul_log_div_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) * Real.log (a / b) = 0 ↔ a = b := by
  constructor
  · intro heq
    by_contra hne
    exact (sub_mul_log_div_lt_zero ha hb hne).ne heq
  · rintro rfl
    simp

/-! ### Private 3D integrability and Lorentz-pairing helpers -/

/-- Continuous linear map `v ↦ lorentzInner U v` for a fixed `U : FourVec`. -/
private def lorentzInnerCLM (U : FourVec) : FourVec →L[ℝ] ℝ :=
  U.1 • ContinuousLinearMap.fst ℝ ℝ Mom3 -
    (innerSL ℝ U.2).comp (ContinuousLinearMap.snd ℝ ℝ Mom3)

private theorem lorentzInnerCLM_apply (U v : FourVec) :
    lorentzInnerCLM U v = lorentzInner U v := by
  rw [lorentzInner_apply]
  simp [lorentzInnerCLM]

private theorem continuous_fourMom_local (c m : ℝ) : Continuous (fourMom c m) := by
  rw [show fourMom c m = fun p ↦ (energy c m p, p) from funext (fourMom_def c m)]
  exact (continuous_energy c m).prodMk continuous_id

private theorem norm_fourMom_eq_local {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (p : Mom3) :
    ‖fourMom c m p‖ = energy c m p := by
  rw [fourMom_def, Prod.norm_mk, Real.norm_of_nonneg (energy_nonneg c m p)]
  exact max_eq_left (norm_lt_energy hc hm p).le

private theorem integrable_div_energy_local {c m : ℝ} {φ : Mom3 → ℝ} (hc : 0 < c) (hm : 0 < m)
    (hφ : Integrable φ) : Integrable (fun p : Mom3 ↦ φ p / energy c m p) := by
  have hdom : Integrable (fun p : Mom3 ↦ (c * m)⁻¹ * ‖φ p‖) := hφ.norm.const_mul (c * m)⁻¹
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
  · exact (hφ.aemeasurable.div (measurable_energy c m).aemeasurable).aestronglyMeasurable
  · have hEpos : 0 < energy c m p := energy_pos hc hm p
    rw [norm_div, Real.norm_of_nonneg hEpos.le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (mul_pos hc hm) (mul_le_energy hc.le hm.le p)) (norm_nonneg _)

private theorem integrable_fourMom_smul_div_energy_local {c m : ℝ} {φ : Mom3 → ℝ}
    (hc : 0 < c) (hm : 0 < m) (hφ : Integrable φ) :
    Integrable (fun p : Mom3 ↦ (φ p / energy c m p) • fourMom c m p) := by
  refine hφ.norm.mono' ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
  · exact (integrable_div_energy_local hc hm hφ).aestronglyMeasurable.smul
      (continuous_fourMom_local c m).aestronglyMeasurable
  · have hEpos : 0 < energy c m p := energy_pos hc hm p
    rw [norm_smul, norm_div, Real.norm_of_nonneg hEpos.le, norm_fourMom_eq_local hc hm p,
      div_mul_cancel₀ _ hEpos.ne']

private theorem integrable_bgkRelaxation_local {c : ℝ} (h : ℝ) {β : ℝ} {m : Fin 4 → ℝ}
    (τ g : Fin 4 → ℝ) {f : Fin 4 → Mom3 → ℝ} (μ : Fin 4 → ℝ) {U : FourVec} (hc : 0 < c)
    (hm : ∀ i, 0 < m i) (hβ : 0 < β) (hU0 : 0 < U.1) (hUc : TauCeti.minkowskiNormSq U = c ^ 2)
    (hf_int : ∀ i, Integrable (f i)) (i : Fin 4) :
    Integrable (bgkRelaxation c h m τ g f μ U β i) := by
  rw [show bgkRelaxation c h m τ g f μ U β i =
      fun p ↦ nu c m τ i *
        (juttner c h (g i) (m i) (μ i) U β p / energy c (m i) p - f i p / energy c (m i) p) from
    funext fun p ↦ by rw [bgkRelaxation_def]; ring]
  exact ((integrable_juttner_div_energy hc (hm i) hβ hU0 hUc).sub
    (integrable_div_energy_local hc (hm i) (hf_int i))).const_mul (nu c m τ i)

private theorem integrable_fourMom_smul_bgkRelaxation_local {c : ℝ} (h : ℝ) {β : ℝ}
    {m : Fin 4 → ℝ} (τ g : Fin 4 → ℝ) {f : Fin 4 → Mom3 → ℝ} (μ : Fin 4 → ℝ) {U : FourVec}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hβ : 0 < β) (hU0 : 0 < U.1)
    (hUc : TauCeti.minkowskiNormSq U = c ^ 2) (hf_int : ∀ i, Integrable (f i)) (i : Fin 4) :
    Integrable (fun p : Mom3 ↦ bgkRelaxation c h m τ g f μ U β i p • fourMom c (m i) p) := by
  have heq :
      (fun p : Mom3 ↦ bgkRelaxation c h m τ g f μ U β i p • fourMom c (m i) p) =
        fun p : Mom3 ↦ nu c m τ i •
          ((juttner c h (g i) (m i) (μ i) U β p / energy c (m i) p) • fourMom c (m i) p -
            (f i p / energy c (m i) p) • fourMom c (m i) p) := by
    funext p
    rw [bgkRelaxation_def, ← sub_smul, smul_smul]
    congr 1
    ring
  rw [heq]
  exact ((integrable_fourMom_smul_juttner_div_energy hc (hm i) hβ hU0 hUc).sub
    (integrable_fourMom_smul_div_energy_local hc (hm i) (hf_int i))).smul (nu c m τ i)

private theorem log_norm_juttner {c h g m μ β : ℝ} (hh : 0 < h) (hg : 0 < g) (U : FourVec)
    (p : Mom3) :
    Real.log (h ^ 3 * juttner c h g m μ U β p / g) =
      β * μ - β * lorentzInner U (fourMom c m p) := by
  rw [juttner_def]
  have harg :
      h ^ 3 * ((g / h ^ 3) * Real.exp (β * μ - β * lorentzInner U (fourMom c m p))) / g =
        Real.exp (β * μ - β * lorentzInner U (fourMom c m p)) := by
    field_simp [hh.ne', hg.ne']
  rw [harg, Real.log_exp]

private theorem integrable_bgkRelaxation_mul_log_juttner_local {c h β : ℝ} {m τ g : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} {μ : Fin 4 → ℝ} {U : FourVec} (hc : 0 < c) (hh : 0 < h)
    (hm : ∀ i, 0 < m i) (hg : ∀ i, 0 < g i) (hf_int : ∀ i, Integrable (f i)) (hβ : 0 < β)
    (hU0 : 0 < U.1) (hUc : TauCeti.minkowskiNormSq U = c ^ 2) (i : Fin 4) :
    Integrable (fun p : Mom3 ↦
      bgkRelaxation c h m τ g f μ U β i p *
        Real.log (h ^ 3 * juttner c h (g i) (m i) (μ i) U β p / g i)) := by
  have heq :
      (fun p : Mom3 ↦
        bgkRelaxation c h m τ g f μ U β i p *
          Real.log (h ^ 3 * juttner c h (g i) (m i) (μ i) U β p / g i)) =
        fun p : Mom3 ↦
          (β * μ i) * bgkRelaxation c h m τ g f μ U β i p -
            β * lorentzInnerCLM U
              (bgkRelaxation c h m τ g f μ U β i p • fourMom c (m i) p) := by
    ext p
    rw [log_norm_juttner hh (hg i) U p, lorentzInnerCLM_apply, lorentzInner_smul_right]
    ring
  rw [heq]
  have h1 :=
    (integrable_bgkRelaxation_local h τ g μ hc hm hβ hU0 hUc hf_int i).const_mul (β * μ i)
  have h2 := ((lorentzInnerCLM U).integrable_comp
    (integrable_fourMom_smul_bgkRelaxation_local h τ g μ hc hm hβ hU0 hUc hf_int i)).const_mul β
  exact h1.sub h2

/-! ### Theorem 3.4 -/

/-- Vanishing of the BGK relaxation operator tested against `log (h³ J_i / g_{s_i})` under
the mass-action law and conservation constraints. -/
theorem integral_bgkRelaxation_mul_log_juttner_eq_zero
    {c h β : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} {μ : Fin 4 → ℝ} {U : FourVec}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hg : ∀ i, 0 < g i)
    (hf_int : ∀ i, Integrable (f i)) (hβ : 0 < β) (hU0 : 0 < U.1)
    (hUc : TauCeti.minkowskiNormSq U = c ^ 2) (hma : MassActionLaw μ)
    (hcons : ConservationConstraints c h m τ g f μ U β) :
    (∑ i : Fin 4, ∫ p : Mom3,
      bgkRelaxation c h m τ g f μ U β i p *
        Real.log (h ^ 3 * juttner c h (g i) (m i) (μ i) U β p / g i)) = 0 := by
  have hterm : ∀ i : Fin 4,
      (∫ p : Mom3,
        bgkRelaxation c h m τ g f μ U β i p *
          Real.log (h ^ 3 * juttner c h (g i) (m i) (μ i) U β p / g i)) =
        (β * μ i) * (∫ p : Mom3, bgkRelaxation c h m τ g f μ U β i p) -
          β * lorentzInnerCLM U
            (∫ p : Mom3, bgkRelaxation c h m τ g f μ U β i p • fourMom c (m i) p) := by
    intro i
    have h1 :=
      (integrable_bgkRelaxation_local h τ g μ hc hm hβ hU0 hUc hf_int i).const_mul (β * μ i)
    have hsmul := integrable_fourMom_smul_bgkRelaxation_local h τ g μ hc hm hβ hU0 hUc hf_int i
    have h2 := ((lorentzInnerCLM U).integrable_comp hsmul).const_mul β
    have heq :
        (fun p : Mom3 ↦
          bgkRelaxation c h m τ g f μ U β i p *
            Real.log (h ^ 3 * juttner c h (g i) (m i) (μ i) U β p / g i)) =
          fun p : Mom3 ↦
            (β * μ i) * bgkRelaxation c h m τ g f μ U β i p -
              β * lorentzInnerCLM U
                (bgkRelaxation c h m τ g f μ U β i p • fourMom c (m i) p) := by
      ext p
      rw [log_norm_juttner hh (hg i) U p, lorentzInnerCLM_apply, lorentzInner_smul_right]
      ring
    rw [heq, integral_sub h1 h2, integral_const_mul, integral_const_mul,
      (lorentzInnerCLM U).integral_comp_comm hsmul]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum]
  rcases (conservationConstraints_iff c h m τ g f μ U β).mp hcons with ⟨h02, h03, h13, hmom⟩
  rw [hmom, map_zero, mul_zero, sub_zero]
  rw [massActionLaw_iff] at hma
  have hsum_mu :
      (∑ i : Fin 4, (β * μ i) * ∫ p : Mom3, bgkRelaxation c h m τ g f μ U β i p) = 0 := by
    rw [Fin.sum_univ_four]
    linear_combination
      (β * μ 2) * h02 + (β * μ 3) * h03 + (β * μ 1) * h13 +
        (β * ∫ p : Mom3, bgkRelaxation c h m τ g f μ U β 0 p) * hma -
        (β * μ 1) * h03
  exact hsum_mu

/-- Relativistic reactive BGK H-theorem: entropy production of the Marle-type reactive BGK
relaxation operator is non-positive, and vanishes if and only if each distribution agrees
almost everywhere with the Jüttner attractor. -/
theorem theorem_htheorem2
    {c h β : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} {μ : Fin 4 → ℝ} {U : FourVec}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i)
    (hf_pos : ∀ i, ∀ᵐ p : Mom3, 0 < f i p) (hf_int : ∀ i, Integrable (f i))
    (hH_int : ∀ i, Integrable (fun p : Mom3 ↦
      bgkRelaxation c h m τ g f μ U β i p * Real.log (h ^ 3 * f i p / g i)))
    (hβ : 0 < β) (hU0 : 0 < U.1) (hUc : TauCeti.minkowskiNormSq U = c ^ 2)
    (hma : MassActionLaw μ) (hcons : ConservationConstraints c h m τ g f μ U β) :
    (∑ i : Fin 4, ∫ p : Mom3,
        bgkRelaxation c h m τ g f μ U β i p * Real.log (h ^ 3 * f i p / g i)) ≤ 0 ∧
      ((∑ i : Fin 4, ∫ p : Mom3,
          bgkRelaxation c h m τ g f μ U β i p * Real.log (h ^ 3 * f i p / g i)) = 0 ↔
        ∀ i, f i =ᵐ[volume] juttner c h (g i) (m i) (μ i) U β) := by
  let J := fun i p ↦ juttner c h (g i) (m i) (μ i) U β p
  let diff := fun i p ↦
    bgkRelaxation c h m τ g f μ U β i p * Real.log (h ^ 3 * f i p / g i) -
      bgkRelaxation c h m τ g f μ U β i p * Real.log (h ^ 3 * J i p / g i)
  have hJ_int : ∀ i, Integrable (fun p : Mom3 ↦
      bgkRelaxation c h m τ g f μ U β i p * Real.log (h ^ 3 * J i p / g i)) :=
    fun i ↦ integrable_bgkRelaxation_mul_log_juttner_local hc hh hm hg hf_int hβ hU0 hUc i
  have hdiff_int : ∀ i, Integrable (diff i) := fun i ↦ (hH_int i).sub (hJ_int i)
  have hJ_zero :
      (∑ i : Fin 4, ∫ p : Mom3,
        bgkRelaxation c h m τ g f μ U β i p * Real.log (h ^ 3 * J i p / g i)) = 0 :=
    integral_bgkRelaxation_mul_log_juttner_eq_zero hc hh hm hg hf_int hβ hU0 hUc hma hcons
  have hsum_eq :
      (∑ i : Fin 4, ∫ p : Mom3,
        bgkRelaxation c h m τ g f μ U β i p * Real.log (h ^ 3 * f i p / g i)) =
        ∑ i : Fin 4, ∫ p : Mom3, diff i p := by
    have hsplit : ∀ i,
        (∫ p : Mom3, diff i p) =
          (∫ p : Mom3, bgkRelaxation c h m τ g f μ U β i p * Real.log (h ^ 3 * f i p / g i)) -
            ∫ p : Mom3, bgkRelaxation c h m τ g f μ U β i p * Real.log (h ^ 3 * J i p / g i) :=
      fun i ↦ integral_sub (hH_int i) (hJ_int i)
    simp_rw [hsplit, Finset.sum_sub_distrib, hJ_zero, sub_zero]
  have hdiff_ae_eq : ∀ i, ∀ᵐ p : Mom3,
      diff i p =
        (nu c m τ i / energy c (m i) p) *
          ((J i p - f i p) * Real.log (f i p / J i p)) := by
    intro i
    filter_upwards [hf_pos i] with p hfp
    have hJpos : 0 < J i p := juttner_pos hh (hg i) (m i) (μ i) U β p
    have h1 : 0 < h ^ 3 * f i p / g i := div_pos (mul_pos (pow_pos hh 3) hfp) (hg i)
    have h2 : 0 < h ^ 3 * J i p / g i := div_pos (mul_pos (pow_pos hh 3) hJpos) (hg i)
    have hdiv : (h ^ 3 * f i p / g i) / (h ^ 3 * J i p / g i) = f i p / J i p := by
      field_simp [hh.ne', (hg i).ne']
    dsimp only [diff]
    rw [← mul_sub, ← Real.log_div h1.ne' h2.ne', hdiv, bgkRelaxation_def, mul_assoc]
  have hdiff_nonpos_ae : ∀ i, ∀ᵐ p : Mom3, diff i p ≤ 0 := by
    intro i
    filter_upwards [hdiff_ae_eq i, hf_pos i] with p heq hfp
    rw [heq]
    have hnu : 0 < nu c m τ i / energy c (m i) p :=
      div_pos (nu_pos hc hm hτ i) (energy_pos hc (hm i) p)
    have hJpos : 0 < J i p := juttner_pos hh (hg i) (m i) (μ i) U β p
    exact mul_nonpos_of_nonneg_of_nonpos hnu.le (sub_mul_log_div_nonpos hfp hJpos)
  have hterm_nonpos : ∀ i, (∫ p : Mom3, diff i p) ≤ 0 :=
    fun i ↦ integral_nonpos_of_ae (hdiff_nonpos_ae i)
  refine ⟨?_, ?_⟩
  · rw [hsum_eq]
    exact Finset.sum_nonpos fun i _ ↦ hterm_nonpos i
  · rw [hsum_eq]
    constructor
    · intro hzero i
      have hneg_zero : (∑ j : Fin 4, -∫ p : Mom3, diff j p) = 0 := by
        rw [Finset.sum_neg_distrib, hzero, neg_zero]
      have hneg_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ -∫ p : Mom3, diff j p :=
        fun j _ ↦ neg_nonneg.mpr (hterm_nonpos j)
      have hi_zero : ∫ p : Mom3, (-diff i p) = 0 := by
        rw [integral_neg]
        exact (Finset.sum_eq_zero_iff_of_nonneg hneg_nonneg).mp hneg_zero i (Finset.mem_univ i)
      have hneg_ae_nonneg : 0 ≤ᵐ[volume] fun p : Mom3 ↦ -diff i p :=
        (hdiff_nonpos_ae i).mono fun p hp ↦ neg_nonneg.mpr hp
      have hneg_ae_zero : (fun p : Mom3 ↦ -diff i p) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hneg_ae_nonneg (hdiff_int i).neg).mp hi_zero
      filter_upwards [hneg_ae_zero, hdiff_ae_eq i, hf_pos i] with p h0 heq hfp
      have hdiff0 : diff i p = 0 := neg_eq_zero.mp (by simpa using h0)
      rw [heq] at hdiff0
      have hnu : (nu c m τ i / energy c (m i) p) ≠ 0 :=
        (div_pos (nu_pos hc hm hτ i) (energy_pos hc (hm i) p)).ne'
      have hmul0 : (J i p - f i p) * Real.log (f i p / J i p) = 0 :=
        (mul_eq_zero.mp hdiff0).resolve_left hnu
      have hJpos : 0 < J i p := juttner_pos hh (hg i) (m i) (μ i) U β p
      exact (sub_mul_log_div_eq_zero_iff hfp hJpos).mp hmul0
    · intro hae
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae i, hdiff_ae_eq i] with p hEq heq
      change diff i p = 0
      rw [heq, hEq, sub_self, zero_mul, mul_zero]

/-- Pointwise equality characterization for zero BGK entropy production when each momentum
distribution `f_i` is continuous and everywhere positive. -/
theorem theorem_htheorem2_continuous_eq_iff
    {c h β : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} {μ : Fin 4 → ℝ} {U : FourVec}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i)
    (hf_cont : ∀ i, Continuous (f i)) (hf_pos : ∀ i p, 0 < f i p)
    (hf_int : ∀ i, Integrable (f i))
    (hH_int : ∀ i, Integrable (fun p : Mom3 ↦
      bgkRelaxation c h m τ g f μ U β i p * Real.log (h ^ 3 * f i p / g i)))
    (hβ : 0 < β) (hU0 : 0 < U.1) (hUc : TauCeti.minkowskiNormSq U = c ^ 2)
    (hma : MassActionLaw μ) (hcons : ConservationConstraints c h m τ g f μ U β) :
    (∑ i : Fin 4, ∫ p : Mom3,
        bgkRelaxation c h m τ g f μ U β i p * Real.log (h ^ 3 * f i p / g i)) = 0 ↔
      ∀ i p, f i p = juttner c h (g i) (m i) (μ i) U β p := by
  have hmain := (theorem_htheorem2 hc hh hm hτ hg
    (fun i ↦ Filter.Eventually.of_forall (hf_pos i)) hf_int hH_int hβ hU0 hUc hma hcons).2
  rw [hmain]
  refine forall_congr' fun i ↦ ?_
  rw [Continuous.ae_eq_iff_eq (μ := (volume : Measure Mom3)) (hf_cont i)
    (continuous_juttner c h (g i) (m i) (μ i) U β), funext_iff]

/-! ### Section 4: 1D spatially homogeneous ODE definitions and properties -/

/-- One-dimensional relativistic particle energy divided by `c`, `p⁰ = √((c m)² + p²)`. -/
def energy1D (c m p : ℝ) : ℝ :=
  √((c * m) ^ 2 + p ^ 2)

/-- Unfolding formula for `energy1D`. -/
theorem energy1D_def (c m p : ℝ) :
    energy1D c m p = √((c * m) ^ 2 + p ^ 2) := by rfl

/-- Square of `energy1D`. -/
@[simp]
theorem energy1D_sq (c m p : ℝ) :
    energy1D c m p ^ 2 = (c * m) ^ 2 + p ^ 2 := by
  rw [energy1D_def]
  exact Real.sq_sqrt (by positivity)

/-- `energy1D` is always nonnegative. -/
theorem energy1D_nonneg (c m p : ℝ) : 0 ≤ energy1D c m p := by
  rw [energy1D_def]
  exact Real.sqrt_nonneg _

/-- `energy1D` is strictly positive whenever `0 < c` and `0 < m`. -/
theorem energy1D_pos {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (p : ℝ) :
    0 < energy1D c m p := by
  rw [energy1D_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Lower bound `|p| ≤ energy1D c m p`. -/
theorem abs_le_energy1D (c m p : ℝ) : |p| ≤ energy1D c m p := by
  rw [energy1D_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Lower bound `c * m ≤ energy1D c m p` for nonnegative `c, m`. -/
theorem mul_le_energy1D {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (p : ℝ) :
    c * m ≤ energy1D c m p := by
  rw [energy1D_def]
  exact (Real.sqrt_sq (mul_nonneg hc hm)).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

/-- Continuity of `p ↦ energy1D c m p`. -/
@[fun_prop]
theorem continuous_energy1D (c m : ℝ) : Continuous (energy1D c m) := by
  rw [show energy1D c m = fun p ↦ √((c * m) ^ 2 + p ^ 2) from funext (energy1D_def c m)]
  exact Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))

/-- Measurability of `p ↦ energy1D c m p`. -/
@[fun_prop]
theorem measurable_energy1D (c m : ℝ) : Measurable (energy1D c m) :=
  (continuous_energy1D c m).measurable

/-- One-dimensional relativistic Jüttner distribution
`J_i(p) = (g_{s_i} / h³) exp(β̃ μ̃_i - β̃ (Ũ⁰ p_i⁰ - Ũ¹ p))`. -/
def juttner1D (c h g m μ : ℝ) (U : ℝ × ℝ) (β p : ℝ) : ℝ :=
  (g / h ^ 3) * Real.exp (β * μ - β * (U.1 * energy1D c m p - U.2 * p))

/-- Unfolding formula for `juttner1D`. -/
theorem juttner1D_def (c h g m μ : ℝ) (U : ℝ × ℝ) (β p : ℝ) :
    juttner1D c h g m μ U β p =
      (g / h ^ 3) * Real.exp (β * μ - β * (U.1 * energy1D c m p - U.2 * p)) := by rfl

/-- Positivity of `juttner1D` whenever `0 < h` and `0 < g`. -/
theorem juttner1D_pos {c h g : ℝ} (hh : 0 < h) (hg : 0 < g) (m μ : ℝ) (U : ℝ × ℝ)
    (β p : ℝ) : 0 < juttner1D c h g m μ U β p := by
  rw [juttner1D_def]
  exact mul_pos (div_pos hg (pow_pos hh 3)) (Real.exp_pos _)

/-- Continuity of `p ↦ juttner1D c h g m μ U β p`. -/
@[fun_prop]
theorem continuous_juttner1D (c h g m μ : ℝ) (U : ℝ × ℝ) (β : ℝ) :
    Continuous (juttner1D c h g m μ U β) := by
  rw [show juttner1D c h g m μ U β =
      fun p ↦ (g / h ^ 3) * Real.exp (β * μ - β * (U.1 * energy1D c m p - U.2 * p)) from
    funext (juttner1D_def c h g m μ U β)]
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.sub
    (continuous_const.mul ((continuous_const.mul (continuous_energy1D c m)).sub
      (continuous_const.mul continuous_id)))))

/-- Measurability of `p ↦ juttner1D c h g m μ U β p`. -/
@[fun_prop]
theorem measurable_juttner1D (c h g m μ : ℝ) (U : ℝ × ℝ) (β : ℝ) :
    Measurable (juttner1D c h g m μ U β) :=
  (continuous_juttner1D c h g m μ U β).measurable

/-- One-dimensional Marle-type reactive BGK relaxation operator
`C̃_i(p) = (ν_i / p_i⁰) (J_i(p) - f_i(p))`. -/
def bgkRelaxation1D (c h : ℝ) (m τ g : Fin 4 → ℝ) (f : Fin 4 → ℝ → ℝ)
    (μ : Fin 4 → ℝ) (U : ℝ × ℝ) (β : ℝ) (i : Fin 4) (p : ℝ) : ℝ :=
  nu c m τ i / energy1D c (m i) p * (juttner1D c h (g i) (m i) (μ i) U β p - f i p)

/-- Unfolding formula for `bgkRelaxation1D`. -/
theorem bgkRelaxation1D_def (c h : ℝ) (m τ g : Fin 4 → ℝ) (f : Fin 4 → ℝ → ℝ)
    (μ : Fin 4 → ℝ) (U : ℝ × ℝ) (β : ℝ) (i : Fin 4) (p : ℝ) :
    bgkRelaxation1D c h m τ g f μ U β i p =
      nu c m τ i / energy1D c (m i) p *
        (juttner1D c h (g i) (m i) (μ i) U β p - f i p) := by rfl

/-- One-dimensional species-pair and energy-momentum conservation constraints for the
spatially homogeneous relativistic reactive BGK operator. -/
def ConservationConstraints1D (c h : ℝ) (m τ g : Fin 4 → ℝ) (f : Fin 4 → ℝ → ℝ)
    (μ : Fin 4 → ℝ) (U : ℝ × ℝ) (β : ℝ) : Prop :=
  (∫ p : ℝ, bgkRelaxation1D c h m τ g f μ U β 0 p) +
      (∫ p : ℝ, bgkRelaxation1D c h m τ g f μ U β 2 p) = 0 ∧
    (∫ p : ℝ, bgkRelaxation1D c h m τ g f μ U β 0 p) +
      (∫ p : ℝ, bgkRelaxation1D c h m τ g f μ U β 3 p) = 0 ∧
    (∫ p : ℝ, bgkRelaxation1D c h m τ g f μ U β 1 p) +
      (∫ p : ℝ, bgkRelaxation1D c h m τ g f μ U β 3 p) = 0 ∧
    (∑ i : Fin 4, ∫ p : ℝ, energy1D c (m i) p * bgkRelaxation1D c h m τ g f μ U β i p) = 0 ∧
    (∑ i : Fin 4, ∫ p : ℝ, p * bgkRelaxation1D c h m τ g f μ U β i p) = 0

/-- Characterization of `ConservationConstraints1D`. -/
@[simp]
theorem conservationConstraints1D_iff (c h : ℝ) (m τ g : Fin 4 → ℝ) (f : Fin 4 → ℝ → ℝ)
    (μ : Fin 4 → ℝ) (U : ℝ × ℝ) (β : ℝ) :
    ConservationConstraints1D c h m τ g f μ U β ↔
      (∫ p : ℝ, bgkRelaxation1D c h m τ g f μ U β 0 p) +
          (∫ p : ℝ, bgkRelaxation1D c h m τ g f μ U β 2 p) = 0 ∧
        (∫ p : ℝ, bgkRelaxation1D c h m τ g f μ U β 0 p) +
          (∫ p : ℝ, bgkRelaxation1D c h m τ g f μ U β 3 p) = 0 ∧
        (∫ p : ℝ, bgkRelaxation1D c h m τ g f μ U β 1 p) +
          (∫ p : ℝ, bgkRelaxation1D c h m τ g f μ U β 3 p) = 0 ∧
        (∑ i : Fin 4,
          ∫ p : ℝ, energy1D c (m i) p * bgkRelaxation1D c h m τ g f μ U β i p) = 0 ∧
        (∑ i : Fin 4, ∫ p : ℝ, p * bgkRelaxation1D c h m τ g f μ U β i p) = 0 :=
  Iff.rfl

/-! ### Private 1D integrability and H-theorem helpers -/

private theorem aestronglyMeasurable_bgkRelaxation1D {c h : ℝ} {m τ g : Fin 4 → ℝ}
    {f : Fin 4 → ℝ → ℝ} {μ : Fin 4 → ℝ} {U : ℝ × ℝ} {β : ℝ} (i : Fin 4)
    (hf_meas : AEStronglyMeasurable (f i) volume) :
    AEStronglyMeasurable (bgkRelaxation1D c h m τ g f μ U β i) volume := by
  rw [show bgkRelaxation1D c h m τ g f μ U β i =
      fun p ↦ nu c m τ i / energy1D c (m i) p * (juttner1D c h (g i) (m i) (μ i) U β p - f i p)
    from funext (bgkRelaxation1D_def c h m τ g f μ U β i)]
  have h1 : AEStronglyMeasurable (fun p : ℝ ↦ nu c m τ i / energy1D c (m i) p) volume :=
    (measurable_const.div (measurable_energy1D c (m i))).aestronglyMeasurable
  have h2 :
      AEStronglyMeasurable (fun p : ℝ ↦ juttner1D c h (g i) (m i) (μ i) U β p - f i p) volume :=
    (measurable_juttner1D c h (g i) (m i) (μ i) U β).aestronglyMeasurable.sub hf_meas
  exact h1.mul h2

private theorem abs_sub_pos_of_sq_sub_eq {c u0 u1 : ℝ} (hc : 0 < c) (hu0 : 0 < u0)
    (huc : u0 ^ 2 - u1 ^ 2 = c ^ 2) : 0 < u0 - |u1| := by
  have hsq : |u1| ^ 2 < u0 ^ 2 := by
    rw [sq_abs]
    linarith [sq_pos_of_pos hc]
  have hlt : |u1| < u0 := by nlinarith [abs_nonneg u1]
  linarith

private theorem integrable_juttner1D_local {c : ℝ} (h g : ℝ) {m : Fin 4 → ℝ} (μ : ℝ)
    {β : ℝ} {U : ℝ × ℝ} {i : Fin 4} (hc : 0 < c) (hβ : 0 < β) (hU0 : 0 < U.1)
    (hUc : U.1 ^ 2 - U.2 ^ 2 = c ^ 2) :
    Integrable (juttner1D c h g (m i) μ U β) := by
  have hpos : 0 < U.1 - |U.2| := abs_sub_pos_of_sq_sub_eq hc hU0 hUc
  have hdom :
      Integrable (fun p : ℝ ↦
        |g / h ^ 3| * Real.exp (β * μ) * Real.exp (-(β * (U.1 - |U.2|) * |p|))) :=
    ((TauCeti.integrable_exp_neg_mul_abs (mul_pos hβ hpos)).const_mul
      (|g / h ^ 3| * Real.exp (β * μ))).congr
      (Filter.Eventually.of_forall fun p ↦ by ring_nf)
  refine hdom.mono' (measurable_juttner1D c h g (m i) μ U β).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [juttner1D_def, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [sub_eq_add_neg, Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  have hup : U.2 * p ≤ |U.2| * |p| := by
    rw [← abs_mul]
    exact le_abs_self _
  have hle : |U.2| * |p| ≤ |U.2| * energy1D c (m i) p :=
    mul_le_mul_of_nonneg_left (abs_le_energy1D c (m i) p) (abs_nonneg _)
  have hge1 : (U.1 - |U.2|) * |p| ≤ (U.1 - |U.2|) * energy1D c (m i) p :=
    mul_le_mul_of_nonneg_left (abs_le_energy1D c (m i) p) hpos.le
  have hge2 : (U.1 - |U.2|) * energy1D c (m i) p ≤ U.1 * energy1D c (m i) p - U.2 * p := by
    linarith
  nlinarith

private theorem integrable_div_energy1D_local {c m : ℝ} {φ : ℝ → ℝ} (hc : 0 < c) (hm : 0 < m)
    (hφ : Integrable φ) : Integrable (fun p : ℝ ↦ φ p / energy1D c m p) := by
  have hdom : Integrable (fun p : ℝ ↦ (c * m)⁻¹ * ‖φ p‖) := hφ.norm.const_mul (c * m)⁻¹
  refine hdom.mono'
    (hφ.aemeasurable.div (measurable_energy1D c m).aemeasurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hEpos : 0 < energy1D c m p := energy1D_pos hc hm p
  rw [norm_div, Real.norm_of_nonneg hEpos.le, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (mul_pos hc hm) (mul_le_energy1D hc.le hm.le p)) (norm_nonneg _)

private theorem integrable_id_mul_div_energy1D_local {c m : ℝ} {φ : ℝ → ℝ} (hc : 0 < c)
    (hm : 0 < m) (hφ : Integrable φ) :
    Integrable (fun p : ℝ ↦ p * (φ p / energy1D c m p)) := by
  refine hφ.norm.mono' (measurable_id.aestronglyMeasurable.mul
    (integrable_div_energy1D_local hc hm hφ).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hEpos : 0 < energy1D c m p := energy1D_pos hc hm p
  rw [norm_mul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg hEpos.le]
  calc
    |p| * (|φ p| / energy1D c m p) = (|p| / energy1D c m p) * |φ p| := by ring
    _ ≤ 1 * |φ p| :=
      mul_le_mul_of_nonneg_right ((div_le_one hEpos).mpr (abs_le_energy1D c m p)) (abs_nonneg _)
    _ = |φ p| := one_mul _

private theorem integrable_bgkRelaxation1D_local {c : ℝ} (h : ℝ) {β : ℝ} {m : Fin 4 → ℝ}
    (τ g : Fin 4 → ℝ) {f : Fin 4 → ℝ → ℝ} (μ : Fin 4 → ℝ) {U : ℝ × ℝ} (hc : 0 < c)
    (hm : ∀ i, 0 < m i) (hβ : 0 < β) (hU0 : 0 < U.1) (hUc : U.1 ^ 2 - U.2 ^ 2 = c ^ 2)
    (hf_int : ∀ i, Integrable (f i)) (i : Fin 4) :
    Integrable (bgkRelaxation1D c h m τ g f μ U β i) := by
  rw [show bgkRelaxation1D c h m τ g f μ U β i =
      fun p ↦ nu c m τ i *
        (juttner1D c h (g i) (m i) (μ i) U β p / energy1D c (m i) p -
          f i p / energy1D c (m i) p) from
    funext fun p ↦ by rw [bgkRelaxation1D_def]; ring]
  have hJ := integrable_juttner1D_local h (g i) (μ i) (m := m) (i := i) hc hβ hU0 hUc
  exact ((integrable_div_energy1D_local hc (hm i) hJ).sub
    (integrable_div_energy1D_local hc (hm i) (hf_int i))).const_mul (nu c m τ i)

private theorem integrable_energy1D_mul_bgkRelaxation1D_local {c : ℝ} (h : ℝ) {β : ℝ}
    {m : Fin 4 → ℝ} (τ g : Fin 4 → ℝ) {f : Fin 4 → ℝ → ℝ} (μ : Fin 4 → ℝ) {U : ℝ × ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hβ : 0 < β) (hU0 : 0 < U.1)
    (hUc : U.1 ^ 2 - U.2 ^ 2 = c ^ 2) (hf_int : ∀ i, Integrable (f i)) (i : Fin 4) :
    Integrable (fun p : ℝ ↦ energy1D c (m i) p * bgkRelaxation1D c h m τ g f μ U β i p) := by
  have heq :
      (fun p : ℝ ↦ energy1D c (m i) p * bgkRelaxation1D c h m τ g f μ U β i p) =
        fun p : ℝ ↦ nu c m τ i * (juttner1D c h (g i) (m i) (μ i) U β p - f i p) := by
    ext p
    rw [bgkRelaxation1D_def]
    have hEne : energy1D c (m i) p ≠ 0 := (energy1D_pos hc (hm i) p).ne'
    field_simp [hEne]
  rw [heq]
  exact ((integrable_juttner1D_local h (g i) (μ i) (m := m) (i := i) hc hβ hU0 hUc).sub
    (hf_int i)).const_mul (nu c m τ i)

private theorem integrable_id_mul_bgkRelaxation1D_local {c : ℝ} (h : ℝ) {β : ℝ}
    {m : Fin 4 → ℝ} (τ g : Fin 4 → ℝ) {f : Fin 4 → ℝ → ℝ} (μ : Fin 4 → ℝ) {U : ℝ × ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hβ : 0 < β) (hU0 : 0 < U.1)
    (hUc : U.1 ^ 2 - U.2 ^ 2 = c ^ 2) (hf_int : ∀ i, Integrable (f i)) (i : Fin 4) :
    Integrable (fun p : ℝ ↦ p * bgkRelaxation1D c h m τ g f μ U β i p) := by
  have heq :
      (fun p : ℝ ↦ p * bgkRelaxation1D c h m τ g f μ U β i p) =
        fun p : ℝ ↦ nu c m τ i *
          (p * (juttner1D c h (g i) (m i) (μ i) U β p / energy1D c (m i) p) -
            p * (f i p / energy1D c (m i) p)) := by
    ext p
    rw [bgkRelaxation1D_def]
    ring
  rw [heq]
  have hJ := integrable_juttner1D_local h (g i) (μ i) (m := m) (i := i) hc hβ hU0 hUc
  exact ((integrable_id_mul_div_energy1D_local hc (hm i) hJ).sub
    (integrable_id_mul_div_energy1D_local hc (hm i) (hf_int i))).const_mul (nu c m τ i)

private theorem log_norm_juttner1D {c h g m μ β : ℝ} (hh : 0 < h) (hg : 0 < g)
    (U : ℝ × ℝ) (p : ℝ) :
    Real.log (h ^ 3 * juttner1D c h g m μ U β p / g) =
      β * μ - β * (U.1 * energy1D c m p - U.2 * p) := by
  rw [juttner1D_def]
  have harg :
      h ^ 3 * ((g / h ^ 3) * Real.exp (β * μ - β * (U.1 * energy1D c m p - U.2 * p))) / g =
        Real.exp (β * μ - β * (U.1 * energy1D c m p - U.2 * p)) := by
    field_simp [hh.ne', hg.ne']
  rw [harg, Real.log_exp]

private theorem integrable_bgkRelaxation1D_mul_log_juttner1D_local {c h β : ℝ}
    {m τ g : Fin 4 → ℝ} {f : Fin 4 → ℝ → ℝ} {μ : Fin 4 → ℝ} {U : ℝ × ℝ} (hc : 0 < c)
    (hh : 0 < h) (hm : ∀ i, 0 < m i) (hg : ∀ i, 0 < g i) (hf_int : ∀ i, Integrable (f i))
    (hβ : 0 < β) (hU0 : 0 < U.1) (hUc : U.1 ^ 2 - U.2 ^ 2 = c ^ 2) (i : Fin 4) :
    Integrable (fun p : ℝ ↦
      bgkRelaxation1D c h m τ g f μ U β i p *
        Real.log (h ^ 3 * juttner1D c h (g i) (m i) (μ i) U β p / g i)) := by
  have heq :
      (fun p : ℝ ↦
        bgkRelaxation1D c h m τ g f μ U β i p *
          Real.log (h ^ 3 * juttner1D c h (g i) (m i) (μ i) U β p / g i)) =
        fun p : ℝ ↦
          (β * μ i) * bgkRelaxation1D c h m τ g f μ U β i p -
            (β * U.1) * (energy1D c (m i) p * bgkRelaxation1D c h m τ g f μ U β i p) +
            (β * U.2) * (p * bgkRelaxation1D c h m τ g f μ U β i p) := by
    ext p
    rw [log_norm_juttner1D hh (hg i) U p]
    ring
  rw [heq]
  have h1 :=
    (integrable_bgkRelaxation1D_local h τ g μ hc hm hβ hU0 hUc hf_int i).const_mul (β * μ i)
  have h2 := (integrable_energy1D_mul_bgkRelaxation1D_local h τ g μ hc hm hβ hU0 hUc hf_int i
    ).const_mul (β * U.1)
  have h3 := (integrable_id_mul_bgkRelaxation1D_local h τ g μ hc hm hβ hU0 hUc hf_int i
    ).const_mul (β * U.2)
  exact (h1.sub h2).add h3

private theorem integral_bgkRelaxation1D_mul_log_juttner1D_eq_zero {c h β : ℝ}
    {m τ g : Fin 4 → ℝ} {f : Fin 4 → ℝ → ℝ} {μ : Fin 4 → ℝ} {U : ℝ × ℝ} (hc : 0 < c)
    (hh : 0 < h) (hm : ∀ i, 0 < m i) (hg : ∀ i, 0 < g i) (hf_int : ∀ i, Integrable (f i))
    (hβ : 0 < β) (hU0 : 0 < U.1) (hUc : U.1 ^ 2 - U.2 ^ 2 = c ^ 2) (hma : MassActionLaw μ)
    (hcons : ConservationConstraints1D c h m τ g f μ U β) :
    (∑ i : Fin 4, ∫ p : ℝ,
      bgkRelaxation1D c h m τ g f μ U β i p *
        Real.log (h ^ 3 * juttner1D c h (g i) (m i) (μ i) U β p / g i)) = 0 := by
  have hterm : ∀ i : Fin 4,
      (∫ p : ℝ,
        bgkRelaxation1D c h m τ g f μ U β i p *
          Real.log (h ^ 3 * juttner1D c h (g i) (m i) (μ i) U β p / g i)) =
        (β * μ i) * (∫ p : ℝ, bgkRelaxation1D c h m τ g f μ U β i p) -
          (β * U.1) *
            (∫ p : ℝ, energy1D c (m i) p * bgkRelaxation1D c h m τ g f μ U β i p) +
          (β * U.2) * (∫ p : ℝ, p * bgkRelaxation1D c h m τ g f μ U β i p) := by
    intro i
    have h1 :=
      (integrable_bgkRelaxation1D_local h τ g μ hc hm hβ hU0 hUc hf_int i).const_mul (β * μ i)
    have h2 := (integrable_energy1D_mul_bgkRelaxation1D_local h τ g μ hc hm hβ hU0 hUc hf_int i
      ).const_mul (β * U.1)
    have h3 := (integrable_id_mul_bgkRelaxation1D_local h τ g μ hc hm hβ hU0 hUc hf_int i
      ).const_mul (β * U.2)
    have h12 : Integrable (fun p : ℝ ↦
        (β * μ i) * bgkRelaxation1D c h m τ g f μ U β i p -
          (β * U.1) * (energy1D c (m i) p * bgkRelaxation1D c h m τ g f μ U β i p)) :=
      h1.sub h2
    have heq :
        (fun p : ℝ ↦
          bgkRelaxation1D c h m τ g f μ U β i p *
            Real.log (h ^ 3 * juttner1D c h (g i) (m i) (μ i) U β p / g i)) =
          fun p : ℝ ↦
            (β * μ i) * bgkRelaxation1D c h m τ g f μ U β i p -
              (β * U.1) * (energy1D c (m i) p * bgkRelaxation1D c h m τ g f μ U β i p) +
              (β * U.2) * (p * bgkRelaxation1D c h m τ g f μ U β i p) := by
      ext p
      rw [log_norm_juttner1D hh (hg i) U p]
      ring
    rw [heq, integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
      integral_const_mul, integral_const_mul]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rcases (conservationConstraints1D_iff c h m τ g f μ U β).mp hcons with
    ⟨h02, h03, h13, henergy, hmom⟩
  rw [henergy, hmom, mul_zero, mul_zero, sub_zero, add_zero]
  rw [massActionLaw_iff] at hma
  rw [Fin.sum_univ_four]
  linear_combination
    (β * μ 2) * h02 + (β * μ 3) * h03 + (β * μ 1) * h13 +
      (β * ∫ p : ℝ, bgkRelaxation1D c h m τ g f μ U β 0 p) * hma -
      (β * μ 1) * h03

private theorem htheorem2_1D_nonpos {c h β : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → ℝ → ℝ}
    {μ : Fin 4 → ℝ} {U : ℝ × ℝ} (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i) (hf_pos : ∀ i, ∀ᵐ p : ℝ, 0 < f i p)
    (hf_int : ∀ i, Integrable (f i))
    (hH_int : ∀ i, Integrable (fun p : ℝ ↦
      bgkRelaxation1D c h m τ g f μ U β i p * Real.log (h ^ 3 * f i p / g i)))
    (hβ : 0 < β) (hU0 : 0 < U.1) (hUc : U.1 ^ 2 - U.2 ^ 2 = c ^ 2)
    (hma : MassActionLaw μ) (hcons : ConservationConstraints1D c h m τ g f μ U β) :
    (∑ i : Fin 4, ∫ p : ℝ,
      bgkRelaxation1D c h m τ g f μ U β i p * Real.log (h ^ 3 * f i p / g i)) ≤ 0 := by
  let J := fun i p ↦ juttner1D c h (g i) (m i) (μ i) U β p
  let diff := fun i p ↦
    bgkRelaxation1D c h m τ g f μ U β i p * Real.log (h ^ 3 * f i p / g i) -
      bgkRelaxation1D c h m τ g f μ U β i p * Real.log (h ^ 3 * J i p / g i)
  have hJ_int : ∀ i, Integrable (fun p : ℝ ↦
      bgkRelaxation1D c h m τ g f μ U β i p * Real.log (h ^ 3 * J i p / g i)) :=
    fun i ↦ integrable_bgkRelaxation1D_mul_log_juttner1D_local hc hh hm hg hf_int hβ hU0 hUc i
  have hJ_zero :
      (∑ i : Fin 4, ∫ p : ℝ,
        bgkRelaxation1D c h m τ g f μ U β i p * Real.log (h ^ 3 * J i p / g i)) = 0 :=
    integral_bgkRelaxation1D_mul_log_juttner1D_eq_zero hc hh hm hg hf_int hβ hU0 hUc hma hcons
  have hsum_eq :
      (∑ i : Fin 4, ∫ p : ℝ,
        bgkRelaxation1D c h m τ g f μ U β i p * Real.log (h ^ 3 * f i p / g i)) =
        ∑ i : Fin 4, ∫ p : ℝ, diff i p := by
    have hsplit : ∀ i,
        (∫ p : ℝ, diff i p) =
          (∫ p : ℝ, bgkRelaxation1D c h m τ g f μ U β i p * Real.log (h ^ 3 * f i p / g i)) -
            ∫ p : ℝ, bgkRelaxation1D c h m τ g f μ U β i p * Real.log (h ^ 3 * J i p / g i) :=
      fun i ↦ integral_sub (hH_int i) (hJ_int i)
    simp_rw [hsplit, Finset.sum_sub_distrib, hJ_zero, sub_zero]
  rw [hsum_eq]
  refine Finset.sum_nonpos fun i _ ↦ integral_nonpos_of_ae ?_
  filter_upwards [hf_pos i] with p hfp
  have hJpos : 0 < J i p := juttner1D_pos hh (hg i) (m i) (μ i) U β p
  have h1 : 0 < h ^ 3 * f i p / g i := div_pos (mul_pos (pow_pos hh 3) hfp) (hg i)
  have h2 : 0 < h ^ 3 * J i p / g i := div_pos (mul_pos (pow_pos hh 3) hJpos) (hg i)
  have hdiv : (h ^ 3 * f i p / g i) / (h ^ 3 * J i p / g i) = f i p / J i p := by
    field_simp [hh.ne', (hg i).ne']
  have hnu : 0 < nu c m τ i / energy1D c (m i) p :=
    div_pos (nu_pos hc hm hτ i) (energy1D_pos hc (hm i) p)
  dsimp only [diff]
  rw [← mul_sub, ← Real.log_div h1.ne' h2.ne', hdiv, bgkRelaxation1D_def, mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos hnu.le (sub_mul_log_div_nonpos hfp hJpos)

/-! ### Section 4: 1D ODE conservation and entropy dissipation theorems -/

/-- Pairwise species-number conservation: along a 1D spatially homogeneous solution of the
reactive BGK relaxation equation, the species-pair particle numbers `(0, 2)`, `(0, 3)`, and
`(1, 3)` have zero time derivative at `t`. -/
theorem ode1D_pair_conservation
    {c h : ℝ} {m τ g : Fin 4 → ℝ} {f : ℝ → Fin 4 → ℝ → ℝ}
    {μ : ℝ → Fin 4 → ℝ} {U : ℝ → ℝ × ℝ} {β : ℝ → ℝ} {t : ℝ} {u : Set ℝ}
    (hu : u ∈ 𝓝 t)
    (hf_meas : ∀ i, ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s i) volume)
    (hf_int : ∀ i, Integrable (f t i))
    (h_ode : ∀ i, ∀ᵐ p : ℝ, ∀ s ∈ u,
      HasDerivAt (fun r ↦ f r i p)
        (bgkRelaxation1D c h m τ g (f s) (μ s) (U s) (β s) i p) s)
    (bound : Fin 4 → ℝ → ℝ)
    (h_bound_int : ∀ i, Integrable (bound i))
    (h_bound : ∀ i, ∀ᵐ p : ℝ, ∀ s ∈ u,
      |bgkRelaxation1D c h m τ g (f s) (μ s) (U s) (β s) i p| ≤ bound i p)
    (hcons : ConservationConstraints1D c h m τ g (f t) (μ t) (U t) (β t)) :
    HasDerivAt (fun s ↦ (∫ p : ℝ, f s 0 p) + ∫ p : ℝ, f s 2 p) 0 t ∧
      HasDerivAt (fun s ↦ (∫ p : ℝ, f s 0 p) + ∫ p : ℝ, f s 3 p) 0 t ∧
      HasDerivAt (fun s ↦ (∫ p : ℝ, f s 1 p) + ∫ p : ℝ, f s 3 p) 0 t := by
  have hderiv : ∀ i : Fin 4,
      HasDerivAt (fun s ↦ ∫ p : ℝ, f s i p)
        (∫ p : ℝ, bgkRelaxation1D c h m τ g (f t) (μ t) (U t) (β t) i p) t := by
    intro i
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hu (hf_meas i) (hf_int i)
      (aestronglyMeasurable_bgkRelaxation1D i (hf_int i).aestronglyMeasurable)
      ((h_bound i).mono fun p hp s hs ↦ by simpa only [Real.norm_eq_abs] using hp s hs)
      (h_bound_int i) (h_ode i)).2
  rcases (conservationConstraints1D_iff c h m τ g (f t) (μ t) (U t) (β t)).mp hcons with
    ⟨h02, h03, h13, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [h02] using (hderiv 0).fun_add (hderiv 2)
  · simpa only [h03] using (hderiv 0).fun_add (hderiv 3)
  · simpa only [h13] using (hderiv 1).fun_add (hderiv 3)

/-- Total energy and momentum conservation: along a 1D spatially homogeneous solution of the
reactive BGK relaxation equation, the total energy and total momentum have zero time
derivative at `t`. -/
theorem ode1D_energy_momentum_conservation
    {c h : ℝ} {m τ g : Fin 4 → ℝ} {f : ℝ → Fin 4 → ℝ → ℝ}
    {μ : ℝ → Fin 4 → ℝ} {U : ℝ → ℝ × ℝ} {β : ℝ → ℝ} {t : ℝ} {u : Set ℝ}
    (hu : u ∈ 𝓝 t)
    (hf_meas : ∀ i, ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s i) volume)
    (hE_int : ∀ i, Integrable (fun p : ℝ ↦ energy1D c (m i) p * f t i p))
    (h_ode : ∀ i, ∀ᵐ p : ℝ, ∀ s ∈ u,
      HasDerivAt (fun r ↦ f r i p)
        (bgkRelaxation1D c h m τ g (f s) (μ s) (U s) (β s) i p) s)
    (boundE : Fin 4 → ℝ → ℝ)
    (h_boundE_int : ∀ i, Integrable (boundE i))
    (h_boundE : ∀ i, ∀ᵐ p : ℝ, ∀ s ∈ u,
      |energy1D c (m i) p * bgkRelaxation1D c h m τ g (f s) (μ s) (U s) (β s) i p| ≤
        boundE i p)
    (hcons : ConservationConstraints1D c h m τ g (f t) (μ t) (U t) (β t)) :
    HasDerivAt (fun s ↦ ∑ i : Fin 4, ∫ p : ℝ, energy1D c (m i) p * f s i p) 0 t ∧
      HasDerivAt (fun s ↦ ∑ i : Fin 4, ∫ p : ℝ, p * f s i p) 0 t := by
  have hf_meas_t : ∀ i, AEStronglyMeasurable (f t i) volume :=
    fun i ↦ (hf_meas i).self_of_nhds
  have hderivE : ∀ i : Fin 4,
      HasDerivAt (fun s ↦ ∫ p : ℝ, energy1D c (m i) p * f s i p)
        (∫ p : ℝ,
          energy1D c (m i) p * bgkRelaxation1D c h m τ g (f t) (μ t) (U t) (β t) i p) t := by
    intro i
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hu
      ((hf_meas i).mono fun s hs ↦
        (measurable_energy1D c (m i)).aestronglyMeasurable.mul hs)
      (hE_int i)
      ((measurable_energy1D c (m i)).aestronglyMeasurable.mul
        (aestronglyMeasurable_bgkRelaxation1D i (hf_meas_t i)))
      ((h_boundE i).mono fun p hp s hs ↦ by simpa only [Real.norm_eq_abs] using hp s hs)
      (h_boundE_int i)
      ((h_ode i).mono fun p hp s hs ↦ (hp s hs).const_mul (energy1D c (m i) p))).2
  have hP_int : ∀ i : Fin 4, Integrable (fun p : ℝ ↦ p * f t i p) := by
    intro i
    refine (hE_int i).norm.mono'
      (measurable_id.aestronglyMeasurable.mul (hf_meas_t i))
      (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (energy1D_nonneg c (m i) p)]
    exact mul_le_mul_of_nonneg_right (abs_le_energy1D c (m i) p) (abs_nonneg _)
  have h_boundP : ∀ i : Fin 4, ∀ᵐ p : ℝ, ∀ s ∈ u,
      ‖p * bgkRelaxation1D c h m τ g (f s) (μ s) (U s) (β s) i p‖ ≤ boundE i p := by
    intro i
    filter_upwards [h_boundE i] with p hp s hs
    rw [Real.norm_eq_abs, abs_mul]
    have hle :
        |p| * |bgkRelaxation1D c h m τ g (f s) (μ s) (U s) (β s) i p| ≤
          |energy1D c (m i) p * bgkRelaxation1D c h m τ g (f s) (μ s) (U s) (β s) i p| := by
      rw [abs_mul, abs_of_nonneg (energy1D_nonneg c (m i) p)]
      exact mul_le_mul_of_nonneg_right (abs_le_energy1D c (m i) p) (abs_nonneg _)
    exact hle.trans (hp s hs)
  have hderivP : ∀ i : Fin 4,
      HasDerivAt (fun s ↦ ∫ p : ℝ, p * f s i p)
        (∫ p : ℝ, p * bgkRelaxation1D c h m τ g (f t) (μ t) (U t) (β t) i p) t := by
    intro i
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hu
      ((hf_meas i).mono fun s hs ↦ measurable_id.aestronglyMeasurable.mul hs)
      (hP_int i)
      (measurable_id.aestronglyMeasurable.mul
        (aestronglyMeasurable_bgkRelaxation1D i (hf_meas_t i)))
      (h_boundP i)
      (h_boundE_int i)
      ((h_ode i).mono fun p hp s hs ↦ (hp s hs).const_mul p)).2
  rcases (conservationConstraints1D_iff c h m τ g (f t) (μ t) (U t) (β t)).mp hcons with
    ⟨_, _, _, henergy, hmom⟩
  refine ⟨?_, ?_⟩
  · have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hderivE i
    simpa only [henergy] using hsum
  · have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hderivP i
    simpa only [hmom] using hsum

/-- Entropy dissipation: along a positive 1D spatially homogeneous solution of the reactive
BGK relaxation equation, the H-functional is differentiable at `t` with non-positive time
derivative `dH ≤ 0`. -/
theorem ode1D_entropy_dissipation
    {c h : ℝ} {m τ g : Fin 4 → ℝ} {f : ℝ → Fin 4 → ℝ → ℝ}
    {μ : ℝ → Fin 4 → ℝ} {U : ℝ → ℝ × ℝ} {β : ℝ → ℝ} {t : ℝ} {u : Set ℝ}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i)
    (hβt : 0 < β t) (hUt0 : 0 < (U t).1) (hUtc : (U t).1 ^ 2 - (U t).2 ^ 2 = c ^ 2)
    (hu : u ∈ 𝓝 t)
    (hf_pos : ∀ i, ∀ᵐ p : ℝ, ∀ s ∈ u, 0 < f s i p)
    (hf_meas : ∀ i, ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s i) volume)
    (hf_int : ∀ i, Integrable (f t i))
    (hS_int : ∀ i, Integrable (fun p : ℝ ↦ f t i p * Real.log (h ^ 3 * f t i p / g i)))
    (h_ode : ∀ i, ∀ᵐ p : ℝ, ∀ s ∈ u,
      HasDerivAt (fun r ↦ f r i p)
        (bgkRelaxation1D c h m τ g (f s) (μ s) (U s) (β s) i p) s)
    (boundH : Fin 4 → ℝ → ℝ)
    (h_boundH_int : ∀ i, Integrable (boundH i))
    (h_boundH : ∀ i, ∀ᵐ p : ℝ, ∀ s ∈ u,
      |bgkRelaxation1D c h m τ g (f s) (μ s) (U s) (β s) i p *
          (Real.log (h ^ 3 * f s i p / g i) + 1)| ≤ boundH i p)
    (hma : MassActionLaw (μ t))
    (hcons : ConservationConstraints1D c h m τ g (f t) (μ t) (U t) (β t)) :
    ∃ dH : ℝ,
      HasDerivAt (fun s ↦ ∑ i : Fin 4, ∫ p : ℝ, f s i p * Real.log (h ^ 3 * f s i p / g i))
        dH t ∧ dH ≤ 0 := by
  let F : Fin 4 → ℝ → ℝ → ℝ :=
    fun i s p ↦ f s i p * Real.log (h ^ 3 * f s i p / g i)
  let F' : Fin 4 → ℝ → ℝ → ℝ :=
    fun i s p ↦
      bgkRelaxation1D c h m τ g (f s) (μ s) (U s) (β s) i p *
        (Real.log (h ^ 3 * f s i p / g i) + 1)
  have hF_meas : ∀ i s, AEStronglyMeasurable (f s i) volume →
      AEStronglyMeasurable (F i s) volume := by
    intro i s hfs
    have hlog : AEStronglyMeasurable (fun p : ℝ ↦ Real.log (h ^ 3 * f s i p / g i)) volume :=
      (Real.measurable_log.comp_aemeasurable
        ((hfs.aemeasurable.const_mul (h ^ 3)).div_const (g i))).aestronglyMeasurable
    exact hfs.mul hlog
  have hF'_meas : ∀ i, AEStronglyMeasurable (F' i t) volume := by
    intro i
    have hlog1 :
        AEStronglyMeasurable (fun p : ℝ ↦ Real.log (h ^ 3 * f t i p / g i) + 1) volume :=
      (Real.measurable_log.comp_aemeasurable
        (((hf_int i).aemeasurable.const_mul (h ^ 3)).div_const (g i))
        ).aestronglyMeasurable.add_const 1
    exact (aestronglyMeasurable_bgkRelaxation1D i (hf_int i).aestronglyMeasurable).mul hlog1
  have hF_diff : ∀ i, ∀ᵐ p : ℝ, ∀ s ∈ u, HasDerivAt (fun r ↦ F i r p) (F' i s p) s := by
    intro i
    filter_upwards [hf_pos i, h_ode i] with p hfp hode s hs
    have hfpos_s : 0 < f s i p := hfp s hs
    have hode_s := hode s hs
    have harg_deriv :
        HasDerivAt (fun r ↦ h ^ 3 * f r i p / g i)
          (h ^ 3 * bgkRelaxation1D c h m τ g (f s) (μ s) (U s) (β s) i p / g i) s :=
      (hode_s.const_mul (h ^ 3)).div_const (g i)
    have harg_ne : h ^ 3 * f s i p / g i ≠ 0 :=
      (div_pos (mul_pos (pow_pos hh 3) hfpos_s) (hg i)).ne'
    have hlog_deriv :
        HasDerivAt (fun r ↦ Real.log (h ^ 3 * f r i p / g i))
          ((h ^ 3 * bgkRelaxation1D c h m τ g (f s) (μ s) (U s) (β s) i p / g i) /
            (h ^ 3 * f s i p / g i)) s :=
      harg_deriv.log harg_ne
    have hprod := hode_s.mul hlog_deriv
    have hsimp :
        bgkRelaxation1D c h m τ g (f s) (μ s) (U s) (β s) i p *
            Real.log (h ^ 3 * f s i p / g i) +
          f s i p *
            ((h ^ 3 * bgkRelaxation1D c h m τ g (f s) (μ s) (U s) (β s) i p / g i) /
              (h ^ 3 * f s i p / g i)) = F' i s p := by
      dsimp only [F']
      field_simp [hh.ne', (hg i).ne', hfpos_s.ne']
    rwa [hsimp] at hprod
  have hleib : ∀ i : Fin 4,
      Integrable (F' i t) ∧ HasDerivAt (fun s ↦ ∫ p : ℝ, F i s p) (∫ p : ℝ, F' i t p) t := by
    intro i
    exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hu
      ((hf_meas i).mono fun s hs ↦ hF_meas i s hs) (hS_int i) (hF'_meas i)
      ((h_boundH i).mono fun p hp s hs ↦ by simpa only [Real.norm_eq_abs] using hp s hs)
      (h_boundH_int i) (hF_diff i)
  have hC_int : ∀ i, Integrable (bgkRelaxation1D c h m τ g (f t) (μ t) (U t) (β t) i) :=
    fun i ↦ integrable_bgkRelaxation1D_local h τ g (μ t) hc hm hβt hUt0 hUtc hf_int i
  have hH_int : ∀ i, Integrable (fun p : ℝ ↦
      bgkRelaxation1D c h m τ g (f t) (μ t) (U t) (β t) i p *
        Real.log (h ^ 3 * f t i p / g i)) := by
    intro i
    have heq :
        (fun p : ℝ ↦
          bgkRelaxation1D c h m τ g (f t) (μ t) (U t) (β t) i p *
            Real.log (h ^ 3 * f t i p / g i)) =
          fun p : ℝ ↦ F' i t p - bgkRelaxation1D c h m τ g (f t) (μ t) (U t) (β t) i p := by
      ext p
      dsimp only [F']
      ring
    rw [heq]
    exact (hleib i).1.sub (hC_int i)
  have ht_mem : t ∈ u := mem_of_mem_nhds hu
  have hf_pos_t : ∀ i, ∀ᵐ p : ℝ, 0 < f t i p :=
    fun i ↦ (hf_pos i).mono fun p hp ↦ hp t ht_mem
  have hnonpos :
      (∑ i : Fin 4, ∫ p : ℝ,
        bgkRelaxation1D c h m τ g (f t) (μ t) (U t) (β t) i p *
          Real.log (h ^ 3 * f t i p / g i)) ≤ 0 :=
    htheorem2_1D_nonpos hc hh hm hτ hg hf_pos_t hf_int hH_int hβt hUt0 hUtc hma hcons
  have hderiv_sum :
      HasDerivAt (fun s ↦ ∑ i : Fin 4, ∫ p : ℝ, F i s p)
        (∑ i : Fin 4, ∫ p : ℝ, F' i t p) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hleib i).2
  have hF'_sum :
      (∑ i : Fin 4, ∫ p : ℝ, F' i t p) =
        ∑ i : Fin 4, ∫ p : ℝ,
          bgkRelaxation1D c h m τ g (f t) (μ t) (U t) (β t) i p *
            Real.log (h ^ 3 * f t i p / g i) := by
    have hsplit : ∀ i : Fin 4,
        (∫ p : ℝ, F' i t p) =
          (∫ p : ℝ, bgkRelaxation1D c h m τ g (f t) (μ t) (U t) (β t) i p *
            Real.log (h ^ 3 * f t i p / g i)) +
          ∫ p : ℝ, bgkRelaxation1D c h m τ g (f t) (μ t) (U t) (β t) i p := by
      intro i
      have heq :
          F' i t =
            fun p : ℝ ↦
              bgkRelaxation1D c h m τ g (f t) (μ t) (U t) (β t) i p *
                Real.log (h ^ 3 * f t i p / g i) +
              bgkRelaxation1D c h m τ g (f t) (μ t) (U t) (β t) i p := by
        ext p
        dsimp only [F']
        ring
      rw [heq, integral_add (hH_int i) (hC_int i)]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rcases (conservationConstraints1D_iff c h m τ g (f t) (μ t) (U t) (β t)).mp hcons with
      ⟨h02, _, h13, _, _⟩
    have hsumC :
        (∑ i : Fin 4, ∫ p : ℝ, bgkRelaxation1D c h m τ g (f t) (μ t) (U t) (β t) i p) = 0 := by
      rw [Fin.sum_univ_four]
      linear_combination h02 + h13
    rw [hsumC, add_zero]
  refine ⟨∑ i : Fin 4, ∫ p : ℝ,
      bgkRelaxation1D c h m τ g (f t) (μ t) (U t) (β t) i p * Real.log (h ^ 3 * f t i p / g i),
    ?_, hnonpos⟩
  rwa [hF'_sum] at hderiv_sum

end Papers.arxiv_2509_02037
