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

public import Papers.arxiv_2509_02037.Defs
public import Papers.arxiv_2509_02037.LorentzInvariance

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Eckart Frame Properties, Proposition `JF1`, and Mass-Action Reduction

This module establishes the integrability and future-timelike properties of partial particle
four-flows, the Eckart frame decomposition identities, the equivalence between the BGK
conservation constraints and the algebraic system of Proposition `JF1`, and the reduction of the
mass-action law to the scalar equation in `(μ̃₀, β̃)` and `β̃` (`arXiv:2509.02037v1`,
Sections 2–3), verified under standard Lean axioms.

## Main declarations

* `integrable_f_div_energy`, `integrable_fourMom_smul_f_div_energy`, `integral_f_pos`,
  `integral_f_div_energy_pos`, `partialParticleFourFlow_mem_futureCone`: integrability, strict
  positivity, and strict future-timelike membership of each species four-flow.
* `eckartNumberDensity_pos`, `eckartFourVelocity_fst_pos`, `minkowskiNormSq_eckartFourVelocity`,
  `eckartNumberDensity_smul_eckartFourVelocity`, `eckartNumberDensity_eq_lorentzInner`,
  `eckartNumberDensity_eq_sqrt`: Eckart frame properties of each species.
* `sum_nu_smul_partialParticleFourFlow_mem_futureCone`, `zInvariant_pos`, `zInvariant_eq_eckart`:
  positivity and Eckart expression for the mixture invariant `Z`.
* `proposition_JF1`, `conservationConstraints_of_JF1`, `conservationConstraints_iff_JF1`:
  forward and converse algebraic characterization of the BGK conservation constraints.
* `massActionLaw_iff_juttnerCoeff_ratio`, `massActionLaw_of_muRelLHS`,
  `muRelLHS_eq_of_massActionLaw`, `phiFun_eq_muRelLHS`: reduction of the mass-action law to the
  feasible domains `D` and `D_β`.

## Source correspondence

* `relativistic_BGK_model_gas_mixtures_07_04_2024.tex`
  (`sec-preli`, `\eqref{ma}`, `\eqref{ma2}`, `\eqref{mu_rel}`, `\eqref{mu_rel2}`,
  L278–380, L412–427).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped InnerProductSpace

namespace Papers.arxiv_2509_02037

/-! ### Integrability, positivity, and future-cone membership of particle four-flows -/

/-- Continuity of `p ↦ fourMom c m p`. -/
private theorem continuous_fourMom (c m : ℝ) : Continuous (fourMom c m) := by
  rw [show fourMom c m = fun p ↦ (energy c m p, p) from funext (fourMom_def c m)]
  exact (continuous_energy c m).prodMk continuous_id

/-- Norm identity `‖fourMom c m p‖ = energy c m p` for positive `c, m`. -/
private theorem norm_fourMom_eq {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (p : Mom3) :
    ‖fourMom c m p‖ = energy c m p := by
  rw [fourMom_def, Prod.norm_mk, Real.norm_of_nonneg (energy_nonneg c m p)]
  exact max_eq_left (norm_lt_energy hc hm p).le

/-- For an integrable `f`, the invariant-measure density `p ↦ f p / p⁰` is integrable on
`Mom3`. -/
theorem integrable_f_div_energy {c m : ℝ} {f : Mom3 → ℝ} (hc : 0 < c) (hm : 0 < m)
    (hf_int : Integrable f) :
    Integrable (fun p : Mom3 ↦ f p / energy c m p) := by
  have hdom : Integrable (fun p : Mom3 ↦ (c * m)⁻¹ * ‖f p‖) :=
    hf_int.norm.const_mul (c * m)⁻¹
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
  · exact (hf_int.aestronglyMeasurable.mul
      (measurable_energy c m).inv.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun p ↦ (div_eq_mul_inv _ _).symm)
  · have hEpos : 0 < energy c m p := energy_pos hc hm p
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hEpos, div_eq_inv_mul, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (mul_pos hc hm) (mul_le_energy hc.le hm.le p)) (norm_nonneg _)

/-- For an integrable `f`, `p ↦ (f p / p⁰) • p^μ` is integrable on `Mom3`. -/
theorem integrable_fourMom_smul_f_div_energy {c m : ℝ} {f : Mom3 → ℝ} (hc : 0 < c) (hm : 0 < m)
    (hf_int : Integrable f) :
    Integrable (fun p : Mom3 ↦ (f p / energy c m p) • fourMom c m p) := by
  refine hf_int.norm.mono' ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
  · exact ((hf_int.aestronglyMeasurable.mul
      (measurable_energy c m).inv.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun p ↦ (div_eq_mul_inv _ _).symm)).smul
      (continuous_fourMom c m).aestronglyMeasurable
  · have hEpos : 0 < energy c m p := energy_pos hc hm p
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hEpos, norm_fourMom_eq hc hm p,
      div_mul_cancel₀ _ hEpos.ne', ← Real.norm_eq_abs]

/-- Any nonnegative integrable distribution not almost everywhere zero has strictly positive
integral. -/
theorem integral_f_pos {f : Mom3 → ℝ} (hf_nonneg : ∀ p, 0 ≤ f p) (hf_int : Integrable f)
    (hf_nz : ¬ f =ᵐ[volume] 0) : 0 < ∫ p : Mom3, f p := by
  refine lt_of_le_of_ne (integral_nonneg hf_nonneg) ?_
  intro heq
  exact hf_nz ((integral_eq_zero_iff_of_nonneg hf_nonneg hf_int).mp heq.symm)

/-- Any nonnegative integrable distribution not almost everywhere zero has strictly positive
Lorentz-invariant zeroth moment `∫ f(p) / p⁰ dp`. -/
theorem integral_f_div_energy_pos {c m : ℝ} {f : Mom3 → ℝ} (hc : 0 < c) (hm : 0 < m)
    (hf_nonneg : ∀ p, 0 ≤ f p) (hf_int : Integrable f) (hf_nz : ¬ f =ᵐ[volume] 0) :
    0 < ∫ p : Mom3, f p / energy c m p := by
  have hnonneg : ∀ p : Mom3, 0 ≤ f p / energy c m p :=
    fun p ↦ div_nonneg (hf_nonneg p) (energy_nonneg c m p)
  refine lt_of_le_of_ne (integral_nonneg hnonneg) ?_
  intro heq
  have hae :=
    (integral_eq_zero_iff_of_nonneg hnonneg (integrable_f_div_energy hc hm hf_int)).mp heq.symm
  refine hf_nz (hae.mono fun p hp ↦ ?_)
  exact (div_eq_zero_iff.mp hp).resolve_right (energy_pos hc hm p).ne'

private theorem partialParticleFourFlow_fst {c m : ℝ} {f : Mom3 → ℝ} (hc : 0 < c) (hm : 0 < m)
    (hf_int : Integrable f) :
    (partialParticleFourFlow c m f).1 = c * ∫ p : Mom3, f p := by
  have hint := integrable_fourMom_smul_f_div_energy hc hm hf_int
  have h1 := (ContinuousLinearMap.fst ℝ ℝ Mom3).integral_comp_comm hint
  dsimp only [ContinuousLinearMap.coe_fst'] at h1
  rw [partialParticleFourFlow_def, Prod.smul_fst, smul_eq_mul, ← h1]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [Prod.smul_fst, smul_eq_mul, fourMom_fst]
  exact div_mul_cancel₀ _ (energy_pos hc hm p).ne'

private theorem partialParticleFourFlow_snd {c m : ℝ} {f : Mom3 → ℝ} (hc : 0 < c) (hm : 0 < m)
    (hf_int : Integrable f) :
    (partialParticleFourFlow c m f).2 = c • ∫ p : Mom3, (f p / energy c m p) • p := by
  have hint := integrable_fourMom_smul_f_div_energy hc hm hf_int
  have h2 := (ContinuousLinearMap.snd ℝ ℝ Mom3).integral_comp_comm hint
  dsimp only [ContinuousLinearMap.coe_snd'] at h2
  rw [partialParticleFourFlow_def, Prod.smul_snd, ← h2]
  simp only [Prod.smul_snd, fourMom_snd]

/-- Each partial particle four-flow `N_i` lies strictly inside the future light cone. -/
theorem partialParticleFourFlow_mem_futureCone {c m : ℝ} {f : Mom3 → ℝ} (hc : 0 < c) (hm : 0 < m)
    (hf_nonneg : ∀ p, 0 ≤ f p) (hf_int : Integrable f) (hf_nz : ¬ f =ᵐ[volume] 0) :
    partialParticleFourFlow c m f ∈ TauCeti.futureCone Mom3 := by
  rw [TauCeti.mem_futureCone, partialParticleFourFlow_fst hc hm hf_int,
    partialParticleFourFlow_snd hc hm hf_int, norm_smul, Real.norm_of_nonneg hc.le]
  refine mul_lt_mul_of_pos_left ?_ hc
  have hint_s : Integrable (fun p : Mom3 ↦ (f p / energy c m p) • p) := by
    simpa only [ContinuousLinearMap.coe_snd', Prod.smul_snd, fourMom_snd] using
      (ContinuousLinearMap.snd ℝ ℝ Mom3).integrable_comp
        (integrable_fourMom_smul_f_div_energy hc hm hf_int)
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  let g : Mom3 → ℝ := fun p ↦ f p - ‖(f p / energy c m p) • p‖
  have hg_eq : ∀ p : Mom3, g p = (f p / energy c m p) * (energy c m p - ‖p‖) := by
    intro p
    have hEpos : 0 < energy c m p := energy_pos hc hm p
    have hdiv : 0 ≤ f p / energy c m p := div_nonneg (hf_nonneg p) hEpos.le
    dsimp [g]
    rw [norm_smul, Real.norm_of_nonneg hdiv]
    calc
      f p - (f p / energy c m p) * ‖p‖
        = (f p / energy c m p) * energy c m p - (f p / energy c m p) * ‖p‖ := by
            rw [div_mul_cancel₀ _ hEpos.ne']
      _ = (f p / energy c m p) * (energy c m p - ‖p‖) := by ring
  have hg_nonneg : ∀ p : Mom3, 0 ≤ g p := by
    intro p
    rw [hg_eq p]
    exact mul_nonneg (div_nonneg (hf_nonneg p) (energy_nonneg c m p))
      (sub_nonneg.mpr (norm_lt_energy hc hm p).le)
  have hg_int : Integrable g := hf_int.sub hint_s.norm
  have hg_pos : 0 < ∫ p : Mom3, g p := by
    refine lt_of_le_of_ne (integral_nonneg hg_nonneg) ?_
    intro heq
    have hae := (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp heq.symm
    refine hf_nz (hae.mono fun p hp ↦ ?_)
    dsimp only [Pi.zero_apply] at hp
    rw [hg_eq p] at hp
    have hdiff : energy c m p - ‖p‖ ≠ 0 := sub_ne_zero.mpr (norm_lt_energy hc hm p).ne'
    have hdiv0 : f p / energy c m p = 0 := (mul_eq_zero.mp hp).resolve_right hdiff
    exact (div_eq_zero_iff.mp hdiv0).resolve_right (energy_pos hc hm p).ne'
  rw [show ∫ p : Mom3, g p = (∫ p : Mom3, f p) - ∫ p : Mom3, ‖(f p / energy c m p) • p‖ from
    integral_sub hf_int hint_s.norm] at hg_pos
  linarith

/-! ### Eckart decomposition properties -/

/-- Strict positivity of the Eckart macroscopic number density `n_i`. -/
theorem eckartNumberDensity_pos {c m : ℝ} {f : Mom3 → ℝ} (hc : 0 < c) (hm : 0 < m)
    (hf_nonneg : ∀ p, 0 ≤ f p) (hf_int : Integrable f) (hf_nz : ¬ f =ᵐ[volume] 0) :
    0 < eckartNumberDensity c m f := by
  rw [eckartNumberDensity_def]
  exact div_pos (Real.sqrt_pos.mpr (TauCeti.minkowskiNormSq_pos
    (partialParticleFourFlow_mem_futureCone hc hm hf_nonneg hf_int hf_nz))) hc

/-- Strict positivity of the time component `U_i⁰` of the Eckart four-velocity. -/
theorem eckartFourVelocity_fst_pos {c m : ℝ} {f : Mom3 → ℝ} (hc : 0 < c) (hm : 0 < m)
    (hf_nonneg : ∀ p, 0 ≤ f p) (hf_int : Integrable f) (hf_nz : ¬ f =ᵐ[volume] 0) :
    0 < (eckartFourVelocity c m f).1 := by
  rw [eckartFourVelocity_def, Prod.smul_fst, smul_eq_mul]
  have hn : 0 < (eckartNumberDensity c m f)⁻¹ :=
    inv_pos.mpr (eckartNumberDensity_pos hc hm hf_nonneg hf_int hf_nz)
  have hN0 : 0 < (partialParticleFourFlow c m f).1 :=
    (norm_nonneg _).trans_lt
      (TauCeti.mem_futureCone.mp (partialParticleFourFlow_mem_futureCone hc hm hf_nonneg hf_int
        hf_nz))
  exact mul_pos hn hN0

/-- Constant Minkowski length `U_i^μ U_{iμ} = c²` of the Eckart four-velocity. -/
theorem minkowskiNormSq_eckartFourVelocity {c m : ℝ} {f : Mom3 → ℝ} (hc : 0 < c) (hm : 0 < m)
    (hf_nonneg : ∀ p, 0 ≤ f p) (hf_int : Integrable f) (hf_nz : ¬ f =ᵐ[volume] 0) :
    TauCeti.minkowskiNormSq (eckartFourVelocity c m f) = c ^ 2 := by
  rw [eckartFourVelocity_eq_hyperboloidNormalize, TauCeti.minkowskiNormSq_smul]
  have hmem := TauCeti.hyperboloidNormalize_mem
    (partialParticleFourFlow_mem_futureCone hc hm hf_nonneg hf_int hf_nz)
  rw [(TauCeti.mem_hyperboloid.mp hmem).2, mul_one]

/-- Eckart decomposition `n_i U_i^μ = N_i^μ`. -/
theorem eckartNumberDensity_smul_eckartFourVelocity {c m : ℝ} {f : Mom3 → ℝ} (hc : 0 < c)
    (hm : 0 < m) (hf_nonneg : ∀ p, 0 ≤ f p) (hf_int : Integrable f)
    (hf_nz : ¬ f =ᵐ[volume] 0) :
    eckartNumberDensity c m f • eckartFourVelocity c m f = partialParticleFourFlow c m f := by
  rw [eckartFourVelocity_def, smul_smul,
    mul_inv_cancel₀ (eckartNumberDensity_pos hc hm hf_nonneg hf_int hf_nz).ne', one_smul]

/-- Lorentz-pairing formula `n_i = (1/c) ∫ (U_i^μ p_{iμ}) f_i / p_i⁰ dp_i` for the Eckart
number density. -/
theorem eckartNumberDensity_eq_lorentzInner {c m : ℝ} {f : Mom3 → ℝ} (hc : 0 < c) (hm : 0 < m)
    (hf_nonneg : ∀ p, 0 ≤ f p) (hf_int : Integrable f) (hf_nz : ¬ f =ᵐ[volume] 0) :
    eckartNumberDensity c m f =
      (1 / c) * ∫ p : Mom3,
        lorentzInner (eckartFourVelocity c m f) (fourMom c m p) * (f p / energy c m p) := by
  let U := eckartFourVelocity c m f
  let N := partialParticleFourFlow c m f
  have hLHS : lorentzInner U N = eckartNumberDensity c m f * c ^ 2 := by
    dsimp only [U, N]
    rw [← eckartNumberDensity_smul_eckartFourVelocity hc hm hf_nonneg hf_int hf_nz,
      lorentzInner_smul_right, lorentzInner_self,
      minkowskiNormSq_eckartFourVelocity hc hm hf_nonneg hf_int hf_nz]
  have hRHS :
      lorentzInner U N =
        c * ∫ p : Mom3, lorentzInner U (fourMom c m p) * (f p / energy c m p) := by
    have hint := integrable_fourMom_smul_f_div_energy hc hm hf_int
    have hclm := (TauCeti.lorentzForm U).integral_comp_comm hint
    dsimp only [U, N]
    rw [partialParticleFourFlow_def, lorentzInner_smul_right, lorentzInner_def, ← hclm,
      ← integral_neg]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [map_smul, smul_eq_mul, neg_mul_eq_mul_neg, ← lorentzInner_def, mul_comm]
  have hEq :
      eckartNumberDensity c m f * c ^ 2 =
        c * ∫ p : Mom3, lorentzInner U (fourMom c m p) * (f p / energy c m p) :=
    hLHS.symm.trans hRHS
  rw [one_div, mul_comm (c⁻¹)]
  calc
    eckartNumberDensity c m f = (eckartNumberDensity c m f * c ^ 2) / c ^ 2 := by
      field_simp [hc.ne']
    _ = (c * ∫ p : Mom3, lorentzInner U (fourMom c m p) * (f p / energy c m p)) / c ^ 2 := by
      rw [hEq]
    _ = (∫ p : Mom3, lorentzInner U (fourMom c m p) * (f p / energy c m p)) * c⁻¹ := by
      field_simp [hc.ne']

/-- Explicit square-root formula for the Eckart number density in terms of momentum integrals. -/
theorem eckartNumberDensity_eq_sqrt {c m : ℝ} {f : Mom3 → ℝ} (hc : 0 < c) (hm : 0 < m)
    (hf_int : Integrable f) :
    eckartNumberDensity c m f =
      √((∫ p : Mom3, f p) ^ 2 - ‖∫ p : Mom3, (f p / energy c m p) • p‖ ^ 2) := by
  rw [eckartNumberDensity_def, TauCeti.minkowskiNormSq_def,
    partialParticleFourFlow_fst hc hm hf_int, partialParticleFourFlow_snd hc hm hf_int,
    norm_smul, Real.norm_of_nonneg hc.le]
  have hsq :
      (c * ∫ p : Mom3, f p) ^ 2 - (c * ‖∫ p : Mom3, (f p / energy c m p) • p‖) ^ 2 =
        c ^ 2 * ((∫ p : Mom3, f p) ^ 2 - ‖∫ p : Mom3, (f p / energy c m p) • p‖ ^ 2) := by
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_div_cancel_left₀ _ hc.ne']

/-! ### Mixture invariant `Z` and combined four-flow -/

private theorem mem_futureCone_smul {r : ℝ} {v : FourVec} (hr : 0 < r)
    (hv : v ∈ TauCeti.futureCone Mom3) : r • v ∈ TauCeti.futureCone Mom3 := by
  rw [TauCeti.mem_futureCone, Prod.smul_snd, Prod.smul_fst, norm_smul, Real.norm_of_nonneg hr.le,
    smul_eq_mul]
  exact mul_lt_mul_of_pos_left (TauCeti.mem_futureCone.mp hv) hr

private theorem mem_futureCone_add {u v : FourVec} (hu : u ∈ TauCeti.futureCone Mom3)
    (hv : v ∈ TauCeti.futureCone Mom3) : u + v ∈ TauCeti.futureCone Mom3 := by
  rw [TauCeti.mem_futureCone, Prod.snd_add, Prod.fst_add]
  exact (norm_add_le u.2 v.2).trans_lt
    (add_lt_add (TauCeti.mem_futureCone.mp hu) (TauCeti.mem_futureCone.mp hv))

/-- The weighted mixture particle four-flow `∑ ν_i N_i` lies strictly inside the future light
cone. -/
theorem sum_nu_smul_partialParticleFourFlow_mem_futureCone {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_nz : ∀ i, ¬ f i =ᵐ[volume] 0) :
    (∑ i : Fin 4, nu c m τ i • partialParticleFourFlow c (m i) (f i)) ∈
      TauCeti.futureCone Mom3 := by
  have hterm : ∀ i : Fin 4,
      nu c m τ i • partialParticleFourFlow c (m i) (f i) ∈ TauCeti.futureCone Mom3 := fun i ↦
    mem_futureCone_smul (nu_pos hc hm hτ i)
      (partialParticleFourFlow_mem_futureCone hc (hm i) (hf_nonneg i) (hf_int i) (hf_nz i))
  rw [Fin.sum_univ_four]
  exact mem_futureCone_add (mem_futureCone_add (mem_futureCone_add (hterm 0) (hterm 1)) (hterm 2))
    (hterm 3)

/-- Strict positivity of the Lorentz-invariant mixture scale `Z`. -/
theorem zInvariant_pos {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c)
    (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_nz : ∀ i, ¬ f i =ᵐ[volume] 0) :
    0 < zInvariant c m τ f := by
  rw [zInvariant_def]
  exact div_pos (Real.sqrt_pos.mpr (TauCeti.minkowskiNormSq_pos
    (sum_nu_smul_partialParticleFourFlow_mem_futureCone hc hm hτ hf_nonneg hf_int hf_nz))) hc

private theorem sum_nu_mul_eckart_eq_sum_nu_smul_flow {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_nz : ∀ i, ¬ f i =ᵐ[volume] 0) :
    (∑ i : Fin 4,
        (nu c m τ i * eckartNumberDensity c (m i) (f i)) • eckartFourVelocity c (m i) (f i)) =
      ∑ i : Fin 4, nu c m τ i • partialParticleFourFlow c (m i) (f i) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_smul,
    eckartNumberDensity_smul_eckartFourVelocity hc (hm i) (hf_nonneg i) (hf_int i) (hf_nz i)]

/-- Expression of the mixture invariant `Z` in terms of Eckart densities and four-velocities. -/
theorem zInvariant_eq_eckart {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c)
    (hm : ∀ i, 0 < m i) (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_nz : ∀ i, ¬ f i =ᵐ[volume] 0) :
    zInvariant c m τ f =
      √(TauCeti.minkowskiNormSq
          (∑ i : Fin 4,
            (nu c m τ i * eckartNumberDensity c (m i) (f i)) •
              eckartFourVelocity c (m i) (f i))) /
        c := by
  rw [zInvariant_def,
    sum_nu_mul_eckart_eq_sum_nu_smul_flow hc hm hf_nonneg hf_int hf_nz]

/-- Positivity of the time component of the Eckart mixture four-velocity `Ũ`. -/
theorem eckartMixtureFourVelocity_fst_pos {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_nz : ∀ i, ¬ f i =ᵐ[volume] 0) :
    0 <
      ((zInvariant c m τ f)⁻¹ •
        ∑ i : Fin 4,
          (nu c m τ i * eckartNumberDensity c (m i) (f i)) •
            eckartFourVelocity c (m i) (f i)).1 := by
  rw [sum_nu_mul_eckart_eq_sum_nu_smul_flow hc hm hf_nonneg hf_int hf_nz, Prod.smul_fst,
    smul_eq_mul]
  have hZ : 0 < (zInvariant c m τ f)⁻¹ :=
    inv_pos.mpr (zInvariant_pos hc hm hτ hf_nonneg hf_int hf_nz)
  have hS :
      0 < (∑ i : Fin 4, nu c m τ i • partialParticleFourFlow c (m i) (f i)).1 :=
    (norm_nonneg _).trans_lt (TauCeti.mem_futureCone.mp
      (sum_nu_smul_partialParticleFourFlow_mem_futureCone hc hm hτ hf_nonneg hf_int hf_nz))
  exact mul_pos hZ hS

/-- Constant Minkowski length `Ũ^μ Ũ_μ = c²` of the Eckart mixture four-velocity `Ũ`. -/
theorem minkowskiNormSq_eckartMixtureFourVelocity {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_nz : ∀ i, ¬ f i =ᵐ[volume] 0) :
    TauCeti.minkowskiNormSq
        ((zInvariant c m τ f)⁻¹ •
          ∑ i : Fin 4,
            (nu c m τ i * eckartNumberDensity c (m i) (f i)) •
              eckartFourVelocity c (m i) (f i)) =
      c ^ 2 := by
  rw [sum_nu_mul_eckart_eq_sum_nu_smul_flow hc hm hf_nonneg hf_int hf_nz,
    TauCeti.minkowskiNormSq_smul]
  have hZ : 0 < zInvariant c m τ f := zInvariant_pos hc hm hτ hf_nonneg hf_int hf_nz
  have hSpos :
      0 ≤ TauCeti.minkowskiNormSq
        (∑ i : Fin 4, nu c m τ i • partialParticleFourFlow c (m i) (f i)) :=
    (TauCeti.minkowskiNormSq_pos
      (sum_nu_smul_partialParticleFourFlow_mem_futureCone hc hm hτ hf_nonneg hf_int hf_nz)).le
  have hnorm :
      TauCeti.minkowskiNormSq
          (∑ i : Fin 4, nu c m τ i • partialParticleFourFlow c (m i) (f i)) =
        c ^ 2 * zInvariant c m τ f ^ 2 := by
    rw [zInvariant_def, div_pow, mul_div_cancel₀ _ (sq_pos_of_pos hc).ne', Real.sq_sqrt hSpos]
  rw [hnorm]
  field_simp [hZ.ne']

/-! ### Proposition `JF1` and its converse -/

private theorem integral_bgkRelaxation_eq {c h : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    {μ : Fin 4 → ℝ} {U : FourVec} {β : ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hβ : 0 < β)
    (hU0 : 0 < U.1) (hUc : TauCeti.minkowskiNormSq U = c ^ 2) (hf_int : ∀ i, Integrable (f i))
    (i : Fin 4) :
    (∫ p : Mom3, bgkRelaxation c h m τ g f μ U β i p) =
      nu c m τ i *
        (mTildeIntegral c (m i) β * juttnerCoeff h (g i) (μ i) β -
          ∫ p : Mom3, f i p / energy c (m i) p) := by
  have hintJ :
      Integrable (fun p : Mom3 ↦ juttner c h (g i) (m i) (μ i) U β p / energy c (m i) p) :=
    integrable_juttner_div_energy hc (hm i) hβ hU0 hUc
  have hintF : Integrable (fun p : Mom3 ↦ f i p / energy c (m i) p) :=
    integrable_f_div_energy hc (hm i) (hf_int i)
  have hrewrite :
      (fun p : Mom3 ↦ bgkRelaxation c h m τ g f μ U β i p) =
        fun p : Mom3 ↦
          nu c m τ i *
            (juttner c h (g i) (m i) (μ i) U β p / energy c (m i) p -
              f i p / energy c (m i) p) := by
    ext p
    rw [bgkRelaxation_def]
    ring
  rw [hrewrite, integral_const_mul, integral_sub hintJ hintF,
    integral_juttner_div_energy hc (hm i) hβ hU0 hUc]

private theorem sum_integral_bgkRelaxation_smul_fourMom_eq {c h : ℝ} {m τ g : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} {μ : Fin 4 → ℝ} {U : FourVec} {β : ℝ} (hc : 0 < c)
    (hm : ∀ i, 0 < m i) (hβ : 0 < β) (hU0 : 0 < U.1) (hUc : TauCeti.minkowskiNormSq U = c ^ 2)
    (hf_int : ∀ i, Integrable (f i)) :
    (∑ i : Fin 4, ∫ p : Mom3, bgkRelaxation c h m τ g f μ U β i p • fourMom c (m i) p) =
      ((∑ i : Fin 4, nu c m τ i * juttnerCoeff h (g i) (μ i) β * mIntegral c (m i) β) / c) •
          U -
        c⁻¹ • (∑ i : Fin 4, nu c m τ i • partialParticleFourFlow c (m i) (f i)) := by
  have hterm : ∀ i : Fin 4,
      (∫ p : Mom3, bgkRelaxation c h m τ g f μ U β i p • fourMom c (m i) p) =
        (nu c m τ i * juttnerCoeff h (g i) (μ i) β * mIntegral c (m i) β / c) • U -
          c⁻¹ • (nu c m τ i • partialParticleFourFlow c (m i) (f i)) := by
    intro i
    have hintJ :
        Integrable (fun p : Mom3 ↦
          (juttner c h (g i) (m i) (μ i) U β p / energy c (m i) p) • fourMom c (m i) p) :=
      integrable_fourMom_smul_juttner_div_energy hc (hm i) hβ hU0 hUc
    have hintF :
        Integrable (fun p : Mom3 ↦ (f i p / energy c (m i) p) • fourMom c (m i) p) :=
      integrable_fourMom_smul_f_div_energy hc (hm i) (hf_int i)
    have hrewrite :
        (fun p : Mom3 ↦ bgkRelaxation c h m τ g f μ U β i p • fourMom c (m i) p) =
          fun p : Mom3 ↦
            nu c m τ i •
              ((juttner c h (g i) (m i) (μ i) U β p / energy c (m i) p) • fourMom c (m i) p -
                (f i p / energy c (m i) p) • fourMom c (m i) p) := by
      funext p
      rw [bgkRelaxation_def, div_mul_eq_mul_div, mul_div_assoc, mul_smul, sub_div, sub_smul]
    rw [hrewrite, integral_smul, integral_sub hintJ hintF,
      integral_fourMom_smul_juttner_div_energy hc (hm i) hβ hU0 hUc, smul_sub, smul_smul]
    congr 1
    · congr 1
      ring
    · rw [partialParticleFourFlow_def, smul_smul, smul_smul]
      congr 1
      field_simp [hc.ne']
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.smul_sum]
  congr 1
  congr 1
  rw [Finset.sum_div]

private theorem sum_nu_juttnerCoeff_mIntegral_eq_of_ma {c h : ℝ} {m τ g : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} {μ : Fin 4 → ℝ} {β : ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hβ : 0 < β)
    (hma1 :
      mTildeIntegral c (m 1) β * juttnerCoeff h (g 1) (μ 1) β =
        (∫ p : Mom3, f 1 p / energy c (m 1) p) +
          (nu c m τ 0 / nu c m τ 1) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p))
    (hma2 :
      mTildeIntegral c (m 2) β * juttnerCoeff h (g 2) (μ 2) β =
        (∫ p : Mom3, f 2 p / energy c (m 2) p) -
          (nu c m τ 0 / nu c m τ 2) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p))
    (hma3 :
      mTildeIntegral c (m 3) β * juttnerCoeff h (g 3) (μ 3) β =
        (∫ p : Mom3, f 3 p / energy c (m 3) p) -
          (nu c m τ 0 / nu c m τ 3) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p)) :
    (∑ i : Fin 4, nu c m τ i * juttnerCoeff h (g i) (μ i) β * mIntegral c (m i) β) =
      sigmaFun c m τ f β +
        nu c m τ 0 *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p) *
          xiFun c m β := by
  have hmRatio : ∀ i : Fin 4,
      mIntegral c (m i) β = mRatio c (m i) β * mTildeIntegral c (m i) β := by
    intro i
    rw [mRatio_apply, div_mul_cancel₀ _ (mTildeIntegral_pos hc (hm i) hβ).ne']
  have hterm : ∀ i : Fin 4,
      nu c m τ i * juttnerCoeff h (g i) (μ i) β * mIntegral c (m i) β =
        mRatio c (m i) β *
          (nu c m τ i * (mTildeIntegral c (m i) β * juttnerCoeff h (g i) (μ i) β)) := by
    intro i
    rw [hmRatio i]
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_four, hma1, hma2, hma3, sigmaFun_def, Fin.sum_univ_four, xiFun_def]
  have h1 : nu c m τ 1 ≠ 0 := (nu_pos hc hm hτ 1).ne'
  have h2 : nu c m τ 2 ≠ 0 := (nu_pos hc hm hτ 2).ne'
  have h3 : nu c m τ 3 ≠ 0 := (nu_pos hc hm hτ 3).ne'
  field_simp [h1, h2, h3]
  ring

private theorem solve_ma_add {a B C d D : ℝ} (ha : a ≠ 0) (h : a * (B - C) = d * D) :
    B = C + (d / a) * D := by
  have hdiv := congrArg (· / a) h
  rw [mul_div_cancel_left₀ _ ha] at hdiv
  linarith [show d * D / a = (d / a) * D from by ring]

private theorem solve_ma_sub {a B C d D : ℝ} (ha : a ≠ 0) (h : d * D + a * (B - C) = 0) :
    B = C - (d / a) * D := by
  have hdiv := congrArg (· / a) (show a * (B - C) = -(d * D) by linarith)
  rw [mul_div_cancel_left₀ _ ha] at hdiv
  linarith [show -(d * D) / a = -((d / a) * D) from by ring]

/-- Forward algebraic reduction: the BGK conservation constraints imply the explicit formula
for `Ũ`, the pairwise chemical-potential relations, and the inverse-temperature relation. -/
theorem proposition_JF1
    {c h : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} {μ : Fin 4 → ℝ} {U : FourVec} {β : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_nz : ∀ i, ¬ f i =ᵐ[volume] 0) (hβ : 0 < β) (hU0 : 0 < U.1)
    (hUc : TauCeti.minkowskiNormSq U = c ^ 2)
    (hcons : ConservationConstraints c h m τ g f μ U β) :
    U =
        (zInvariant c m τ f)⁻¹ •
          ∑ i : Fin 4,
            (nu c m τ i * eckartNumberDensity c (m i) (f i)) •
              eckartFourVelocity c (m i) (f i) ∧
      mTildeIntegral c (m 1) β * juttnerCoeff h (g 1) (μ 1) β =
        (∫ p : Mom3, f 1 p / energy c (m 1) p) +
          (nu c m τ 0 / nu c m τ 1) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
      mTildeIntegral c (m 2) β * juttnerCoeff h (g 2) (μ 2) β =
        (∫ p : Mom3, f 2 p / energy c (m 2) p) -
          (nu c m τ 0 / nu c m τ 2) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
      mTildeIntegral c (m 3) β * juttnerCoeff h (g 3) (μ 3) β =
        (∫ p : Mom3, f 3 p / energy c (m 3) p) -
          (nu c m τ 0 / nu c m τ 3) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
      nu c m τ 0 *
          (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
            ∫ p : Mom3, f 0 p / energy c (m 0) p) *
          xiFun c m β =
        zInvariant c m τ f - sigmaFun c m τ f β := by
  rcases (conservationConstraints_iff c h m τ g f μ U β).mp hcons with
    ⟨hc02, hc03, hc13, hmom⟩
  have hbgk : ∀ i : Fin 4,
      (∫ p : Mom3, bgkRelaxation c h m τ g f μ U β i p) =
        nu c m τ i *
          (mTildeIntegral c (m i) β * juttnerCoeff h (g i) (μ i) β -
            ∫ p : Mom3, f i p / energy c (m i) p) :=
    integral_bgkRelaxation_eq hc hm hβ hU0 hUc hf_int
  rw [hbgk 0, hbgk 2] at hc02
  rw [hbgk 0, hbgk 3] at hc03
  rw [hbgk 1, hbgk 3] at hc13
  have hnu1 : nu c m τ 1 ≠ 0 := (nu_pos hc hm hτ 1).ne'
  have hnu2 : nu c m τ 2 ≠ 0 := (nu_pos hc hm hτ 2).ne'
  have hnu3 : nu c m τ 3 ≠ 0 := (nu_pos hc hm hτ 3).ne'
  have hma1 :
      mTildeIntegral c (m 1) β * juttnerCoeff h (g 1) (μ 1) β =
        (∫ p : Mom3, f 1 p / energy c (m 1) p) +
          (nu c m τ 0 / nu c m τ 1) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p) :=
    solve_ma_add hnu1 (by linarith)
  have hma2 :
      mTildeIntegral c (m 2) β * juttnerCoeff h (g 2) (μ 2) β =
        (∫ p : Mom3, f 2 p / energy c (m 2) p) -
          (nu c m τ 0 / nu c m τ 2) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p) :=
    solve_ma_sub hnu2 hc02
  have hma3 :
      mTildeIntegral c (m 3) β * juttnerCoeff h (g 3) (μ 3) β =
        (∫ p : Mom3, f 3 p / energy c (m 3) p) -
          (nu c m τ 0 / nu c m τ 3) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p) :=
    solve_ma_sub hnu3 hc03
  let K : ℝ := ∑ i : Fin 4, nu c m τ i * juttnerCoeff h (g i) (μ i) β * mIntegral c (m i) β
  let S : FourVec := ∑ i : Fin 4, nu c m τ i • partialParticleFourFlow c (m i) (f i)
  have hKpos : 0 < K := by
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    exact mul_pos (mul_pos (nu_pos hc hm hτ i) (juttnerCoeff_pos hh (hg i) (μ i) β))
      (mIntegral_pos hc (hm i) hβ)
  rw [sum_integral_bgkRelaxation_smul_fourMom_eq hc hm hβ hU0 hUc hf_int] at hmom
  have hKU : K • U = S := by
    have h1 : (K / c) • U = c⁻¹ • S := sub_eq_zero.mp hmom
    have h2 := congrArg (c • ·) h1
    rw [smul_smul, smul_smul, mul_div_cancel₀ _ hc.ne', mul_inv_cancel₀ hc.ne', one_smul] at h2
    exact h2
  have hKZ : K = zInvariant c m τ f := by
    have hnorm := congrArg TauCeti.minkowskiNormSq hKU
    rw [TauCeti.minkowskiNormSq_smul, hUc] at hnorm
    have hsqrt := congrArg Real.sqrt hnorm
    rw [← mul_pow, Real.sqrt_sq (mul_pos hKpos hc).le] at hsqrt
    rw [zInvariant_def, ← hsqrt, mul_div_cancel_right₀ _ hc.ne']
  have hU_eq :
      U =
        (zInvariant c m τ f)⁻¹ •
          ∑ i : Fin 4,
            (nu c m τ i * eckartNumberDensity c (m i) (f i)) •
              eckartFourVelocity c (m i) (f i) := by
    rw [sum_nu_mul_eckart_eq_sum_nu_smul_flow hc hm hf_nonneg hf_int hf_nz]
    have hZpos : 0 < zInvariant c m τ f := zInvariant_pos hc hm hτ hf_nonneg hf_int hf_nz
    have hZU : zInvariant c m τ f • U = S := hKZ ▸ hKU
    have h3 := congrArg ((zInvariant c m τ f)⁻¹ • ·) hZU
    rw [smul_smul, inv_mul_cancel₀ hZpos.ne', one_smul] at h3
    exact h3
  have hxi :
      nu c m τ 0 *
          (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
            ∫ p : Mom3, f 0 p / energy c (m 0) p) *
          xiFun c m β =
        zInvariant c m τ f - sigmaFun c m τ f β := by
    have hsum := sum_nu_juttnerCoeff_mIntegral_eq_of_ma hc hm hτ hβ hma1 hma2 hma3
    change K = _ at hsum
    linarith
  exact ⟨hU_eq, hma1, hma2, hma3, hxi⟩

/-- Converse algebraic characterization: if `(μ, U, β)` satisfies the explicit mixture
four-velocity formula, the pairwise chemical-potential relations, and the inverse-temperature
relation, then all BGK conservation constraints hold. -/
theorem conservationConstraints_of_JF1
    {c h : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} {μ : Fin 4 → ℝ} {U : FourVec} {β : ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_nz : ∀ i, ¬ f i =ᵐ[volume] 0) (hβ : 0 < β) (hU0 : 0 < U.1)
    (hUc : TauCeti.minkowskiNormSq U = c ^ 2)
    (hU :
      U =
        (zInvariant c m τ f)⁻¹ •
          ∑ i : Fin 4,
            (nu c m τ i * eckartNumberDensity c (m i) (f i)) •
              eckartFourVelocity c (m i) (f i))
    (hma1 :
      mTildeIntegral c (m 1) β * juttnerCoeff h (g 1) (μ 1) β =
        (∫ p : Mom3, f 1 p / energy c (m 1) p) +
          (nu c m τ 0 / nu c m τ 1) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p))
    (hma2 :
      mTildeIntegral c (m 2) β * juttnerCoeff h (g 2) (μ 2) β =
        (∫ p : Mom3, f 2 p / energy c (m 2) p) -
          (nu c m τ 0 / nu c m τ 2) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p))
    (hma3 :
      mTildeIntegral c (m 3) β * juttnerCoeff h (g 3) (μ 3) β =
        (∫ p : Mom3, f 3 p / energy c (m 3) p) -
          (nu c m τ 0 / nu c m τ 3) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p))
    (hxi :
      nu c m τ 0 *
          (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
            ∫ p : Mom3, f 0 p / energy c (m 0) p) *
          xiFun c m β =
        zInvariant c m τ f - sigmaFun c m τ f β) :
    ConservationConstraints c h m τ g f μ U β := by
  rw [conservationConstraints_iff]
  have hbgk : ∀ i : Fin 4,
      (∫ p : Mom3, bgkRelaxation c h m τ g f μ U β i p) =
        nu c m τ i *
          (mTildeIntegral c (m i) β * juttnerCoeff h (g i) (μ i) β -
            ∫ p : Mom3, f i p / energy c (m i) p) :=
    integral_bgkRelaxation_eq hc hm hβ hU0 hUc hf_int
  have hnu1 : nu c m τ 1 ≠ 0 := (nu_pos hc hm hτ 1).ne'
  have hnu2 : nu c m τ 2 ≠ 0 := (nu_pos hc hm hτ 2).ne'
  have hnu3 : nu c m τ 3 ≠ 0 := (nu_pos hc hm hτ 3).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hbgk 0, hbgk 2, hma2]
    field_simp [hnu2]
    ring
  · rw [hbgk 0, hbgk 3, hma3]
    field_simp [hnu3]
    ring
  · rw [hbgk 1, hbgk 3, hma1, hma3]
    field_simp [hnu1, hnu3]
    ring
  · rw [sum_integral_bgkRelaxation_smul_fourMom_eq hc hm hβ hU0 hUc hf_int]
    have hK :
        (∑ i : Fin 4, nu c m τ i * juttnerCoeff h (g i) (μ i) β * mIntegral c (m i) β) =
          zInvariant c m τ f := by
      rw [sum_nu_juttnerCoeff_mIntegral_eq_of_ma hc hm hτ hβ hma1 hma2 hma3, hxi]
      ring
    rw [hK, hU, sum_nu_mul_eckart_eq_sum_nu_smul_flow hc hm hf_nonneg hf_int hf_nz, smul_smul]
    rw [show zInvariant c m τ f / c * (zInvariant c m τ f)⁻¹ = c⁻¹ by
      field_simp [(zInvariant_pos hc hm hτ hf_nonneg hf_int hf_nz).ne'], sub_self]

/-- Equivalence between the BGK conservation constraints and the coupled algebraic relations
for `(μ, U, β)`. -/
theorem conservationConstraints_iff_JF1
    {c h : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} {μ : Fin 4 → ℝ} {U : FourVec} {β : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_nz : ∀ i, ¬ f i =ᵐ[volume] 0) (hβ : 0 < β) (hU0 : 0 < U.1)
    (hUc : TauCeti.minkowskiNormSq U = c ^ 2) :
    ConservationConstraints c h m τ g f μ U β ↔
      U =
          (zInvariant c m τ f)⁻¹ •
            ∑ i : Fin 4,
              (nu c m τ i * eckartNumberDensity c (m i) (f i)) •
                eckartFourVelocity c (m i) (f i) ∧
        mTildeIntegral c (m 1) β * juttnerCoeff h (g 1) (μ 1) β =
          (∫ p : Mom3, f 1 p / energy c (m 1) p) +
            (nu c m τ 0 / nu c m τ 1) *
              (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
                ∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
        mTildeIntegral c (m 2) β * juttnerCoeff h (g 2) (μ 2) β =
          (∫ p : Mom3, f 2 p / energy c (m 2) p) -
            (nu c m τ 0 / nu c m τ 2) *
              (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
                ∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
        mTildeIntegral c (m 3) β * juttnerCoeff h (g 3) (μ 3) β =
          (∫ p : Mom3, f 3 p / energy c (m 3) p) -
            (nu c m τ 0 / nu c m τ 3) *
              (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
                ∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
        nu c m τ 0 *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p) *
            xiFun c m β =
          zInvariant c m τ f - sigmaFun c m τ f β :=
  ⟨proposition_JF1 hc hh hm hτ hg hf_nonneg hf_int hf_nz hβ hU0 hUc,
    fun hJ ↦
      conservationConstraints_of_JF1 hc hm hτ hf_nonneg hf_int hf_nz hβ hU0 hUc
        hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2.1 hJ.2.2.2.2⟩

/-! ### Mass-action law reduction -/

private theorem juttnerCoeff_ratio_eq {h : ℝ} {g μ : Fin 4 → ℝ} {β : ℝ} (hh : 0 < h)
    (hg : ∀ i, 0 < g i) :
    juttnerCoeff h (g 0) (μ 0) β * juttnerCoeff h (g 1) (μ 1) β /
        (juttnerCoeff h (g 2) (μ 2) β * juttnerCoeff h (g 3) (μ 3) β) =
      (g 0 * g 1 / (g 2 * g 3)) * Real.exp (β * (μ 0 + μ 1 - μ 2 - μ 3)) := by
  simp only [juttnerCoeff_apply]
  have hh3 : h ^ 3 ≠ 0 := (pow_pos hh 3).ne'
  have hg2 : g 2 ≠ 0 := (hg 2).ne'
  have hg3 : g 3 ≠ 0 := (hg 3).ne'
  have hexp :
      Real.exp (β * μ 0) * Real.exp (β * μ 1) / (Real.exp (β * μ 2) * Real.exp (β * μ 3)) =
        Real.exp (β * (μ 0 + μ 1 - μ 2 - μ 3)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  rw [← hexp]
  field_simp [hh3, hg2, hg3]

/-- Equivalence between `MassActionLaw μ` and the Jüttner-coefficient ratio
`A₀ A₁ / (A₂ A₃) = g₀ g₁ / (g₂ g₃)`. -/
theorem massActionLaw_iff_juttnerCoeff_ratio {h : ℝ} {g μ : Fin 4 → ℝ} {β : ℝ} (hh : 0 < h)
    (hg : ∀ i, 0 < g i) (hβ : 0 < β) :
    MassActionLaw μ ↔
      juttnerCoeff h (g 0) (μ 0) β * juttnerCoeff h (g 1) (μ 1) β /
          (juttnerCoeff h (g 2) (μ 2) β * juttnerCoeff h (g 3) (μ 3) β) =
        g 0 * g 1 / (g 2 * g 3) := by
  rw [juttnerCoeff_ratio_eq hh hg, massActionLaw_iff]
  have hgpos : 0 < g 0 * g 1 / (g 2 * g 3) :=
    div_pos (mul_pos (hg 0) (hg 1)) (mul_pos (hg 2) (hg 3))
  calc
    μ 0 + μ 1 = μ 2 + μ 3 ↔ μ 0 + μ 1 - μ 2 - μ 3 = 0 := by constructor <;> intro h <;> linarith
    _ ↔ β * (μ 0 + μ 1 - μ 2 - μ 3) = 0 := by simp [hβ.ne']
    _ ↔ Real.exp (β * (μ 0 + μ 1 - μ 2 - μ 3)) = 1 := (Real.exp_eq_one_iff _).symm
    _ ↔ (g 0 * g 1 / (g 2 * g 3)) * Real.exp (β * (μ 0 + μ 1 - μ 2 - μ 3)) =
        g 0 * g 1 / (g 2 * g 3) := by
      constructor
      · intro h1; rw [h1, mul_one]
      · intro hm
        have := congrArg (· / (g 0 * g 1 / (g 2 * g 3))) hm
        rwa [mul_div_cancel_left₀ _ hgpos.ne', div_self hgpos.ne'] at this

private theorem muRelLHS_eq_juttnerCoeff_ratio
    {c h : ℝ} {m τ g μ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} {β : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hm : ∀ i, 0 < m i) (hg : ∀ i, 0 < g i) (hβ : 0 < β)
    (hma1 :
      mTildeIntegral c (m 1) β * juttnerCoeff h (g 1) (μ 1) β =
        (∫ p : Mom3, f 1 p / energy c (m 1) p) +
          (nu c m τ 0 / nu c m τ 1) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p))
    (hma2 :
      mTildeIntegral c (m 2) β * juttnerCoeff h (g 2) (μ 2) β =
        (∫ p : Mom3, f 2 p / energy c (m 2) p) -
          (nu c m τ 0 / nu c m τ 2) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p))
    (hma3 :
      mTildeIntegral c (m 3) β * juttnerCoeff h (g 3) (μ 3) β =
        (∫ p : Mom3, f 3 p / energy c (m 3) p) -
          (nu c m τ 0 / nu c m τ 3) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p)) :
    muRelLHS c h m τ g f (μ 0) β =
      juttnerCoeff h (g 0) (μ 0) β * juttnerCoeff h (g 1) (μ 1) β /
        (juttnerCoeff h (g 2) (μ 2) β * juttnerCoeff h (g 3) (μ 3) β) := by
  rw [muRelLHS_def, ← hma1, ← hma2, ← hma3]
  have hm0 : mTildeIntegral c (m 0) β ≠ 0 := (mTildeIntegral_pos hc (hm 0) hβ).ne'
  have hm1 : mTildeIntegral c (m 1) β ≠ 0 := (mTildeIntegral_pos hc (hm 1) hβ).ne'
  have hm2 : mTildeIntegral c (m 2) β ≠ 0 := (mTildeIntegral_pos hc (hm 2) hβ).ne'
  have hm3 : mTildeIntegral c (m 3) β ≠ 0 := (mTildeIntegral_pos hc (hm 3) hβ).ne'
  have hA2 : juttnerCoeff h (g 2) (μ 2) β ≠ 0 := (juttnerCoeff_pos hh (hg 2) (μ 2) β).ne'
  have hA3 : juttnerCoeff h (g 3) (μ 3) β ≠ 0 := (juttnerCoeff_pos hh (hg 3) (μ 3) β).ne'
  field_simp [hm0, hm1, hm2, hm3, hA2, hA3]

/-- Under the chemical-potential relations and feasible-domain membership, `MassActionLaw μ`
implies `muRelLHS c h m τ g f (μ 0) β = g 0 * g 1 / (g 2 * g 3)`. -/
theorem muRelLHS_eq_of_massActionLaw
    {c h : ℝ} {m τ g μ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} {β : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hm : ∀ i, 0 < m i) (hg : ∀ i, 0 < g i) (hmem : (μ 0, β) ∈ feasibleDomain c h m τ g f)
    (hma1 :
      mTildeIntegral c (m 1) β * juttnerCoeff h (g 1) (μ 1) β =
        (∫ p : Mom3, f 1 p / energy c (m 1) p) +
          (nu c m τ 0 / nu c m τ 1) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p))
    (hma2 :
      mTildeIntegral c (m 2) β * juttnerCoeff h (g 2) (μ 2) β =
        (∫ p : Mom3, f 2 p / energy c (m 2) p) -
          (nu c m τ 0 / nu c m τ 2) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p))
    (hma3 :
      mTildeIntegral c (m 3) β * juttnerCoeff h (g 3) (μ 3) β =
        (∫ p : Mom3, f 3 p / energy c (m 3) p) -
          (nu c m τ 0 / nu c m τ 3) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p))
    (hmas : MassActionLaw μ) :
    muRelLHS c h m τ g f (μ 0) β = g 0 * g 1 / (g 2 * g 3) := by
  have hβ : 0 < β := ((mem_feasibleDomain c h m τ g f (μ 0, β)).mp hmem).1
  rw [muRelLHS_eq_juttnerCoeff_ratio hc hh hm hg hβ hma1 hma2 hma3]
  exact (massActionLaw_iff_juttnerCoeff_ratio hh hg hβ).mp hmas

/-- Under the chemical-potential relations and feasible-domain membership,
`muRelLHS c h m τ g f (μ 0) β = g 0 * g 1 / (g 2 * g 3)` implies `MassActionLaw μ`. -/
theorem massActionLaw_of_muRelLHS
    {c h : ℝ} {m τ g μ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} {β : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hm : ∀ i, 0 < m i) (hg : ∀ i, 0 < g i) (hmem : (μ 0, β) ∈ feasibleDomain c h m τ g f)
    (hma1 :
      mTildeIntegral c (m 1) β * juttnerCoeff h (g 1) (μ 1) β =
        (∫ p : Mom3, f 1 p / energy c (m 1) p) +
          (nu c m τ 0 / nu c m τ 1) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p))
    (hma2 :
      mTildeIntegral c (m 2) β * juttnerCoeff h (g 2) (μ 2) β =
        (∫ p : Mom3, f 2 p / energy c (m 2) p) -
          (nu c m τ 0 / nu c m τ 2) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p))
    (hma3 :
      mTildeIntegral c (m 3) β * juttnerCoeff h (g 3) (μ 3) β =
        (∫ p : Mom3, f 3 p / energy c (m 3) p) -
          (nu c m τ 0 / nu c m τ 3) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p))
    (hlhs : muRelLHS c h m τ g f (μ 0) β = g 0 * g 1 / (g 2 * g 3)) :
    MassActionLaw μ := by
  have hβ : 0 < β := ((mem_feasibleDomain c h m τ g f (μ 0, β)).mp hmem).1
  rw [muRelLHS_eq_juttnerCoeff_ratio hc hh hm hg hβ hma1 hma2 hma3] at hlhs
  exact (massActionLaw_iff_juttnerCoeff_ratio hh hg hβ).mpr hlhs

/-- When `μ̃₀` and `β̃` are linked by the reduced inverse-temperature relation with `ξ(β̃) ≠ 0`,
`muRelLHS` coincides with `phiFun` and the feasible domains `D` and `D_β` correspond. -/
theorem phiFun_eq_muRelLHS
    {c h : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} {μ0 β : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i) (hβ : 0 < β)
    (hxi : xiFun c m β ≠ 0)
    (hm0 :
      mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β =
        (∫ p : Mom3, f 0 p / energy c (m 0) p) +
          (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 0 * xiFun c m β)) :
    muRelLHS c h m τ g f μ0 β = phiFun c m τ f β ∧
      ((μ0, β) ∈ feasibleDomain c h m τ g f ↔ β ∈ feasibleBetaDomain c m τ f) := by
  have hnu0 : 0 < nu c m τ 0 := nu_pos hc hm hτ 0
  have hdiff :
      mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β -
          (∫ p : Mom3, f 0 p / energy c (m 0) p) =
        ((zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) / nu c m τ 0 := by
    rw [hm0]
    field_simp [hnu0.ne', hxi]
    ring
  refine ⟨?_, ?_⟩
  · rw [muRelLHS_def, phiFun_def, hdiff, hm0]
    have h1 :
        (nu c m τ 0 / nu c m τ 1) *
            (((zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) / nu c m τ 0) =
          (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 1 * xiFun c m β) := by
      field_simp [hnu0.ne', hxi]
    have h2 :
        (nu c m τ 0 / nu c m τ 2) *
            (((zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) / nu c m τ 0) =
          (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 2 * xiFun c m β) := by
      field_simp [hnu0.ne', hxi]
    have h3 :
        (nu c m τ 0 / nu c m τ 3) *
            (((zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) / nu c m τ 0) =
          (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 3 * xiFun c m β) := by
      field_simp [hnu0.ne', hxi]
    rw [h1, h2, h3]
  · rw [mem_feasibleDomain, mem_feasibleBetaDomain, hdiff]
    set I0 := ∫ p : Mom3, f 0 p / energy c (m 0) p
    set I1 := ∫ p : Mom3, f 1 p / energy c (m 1) p
    set I2 := ∫ p : Mom3, f 2 p / energy c (m 2) p
    set I3 := ∫ p : Mom3, f 3 p / energy c (m 3) p
    set D := (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β
    have hD0 : -(nu c m τ 0 * I0) < D := by
      have hpos : 0 < mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β :=
        mul_pos (mTildeIntegral_pos hc (hm 0) hβ) (juttnerCoeff_pos hh (hg 0) μ0 β)
      rw [hm0] at hpos
      have hmul := mul_pos hnu0 hpos
      have heq : nu c m τ 0 * (I0 + (zInvariant c m τ f - sigmaFun c m τ f β) /
          (nu c m τ 0 * xiFun c m β)) = nu c m τ 0 * I0 + D := by
        dsimp [D]
        field_simp [hnu0.ne', hxi]
      rw [heq] at hmul
      linarith
    have hlow : -(nu c m τ 1 / nu c m τ 0) * I1 < D / nu c m τ 0 ↔ -(nu c m τ 1 * I1) < D := by
      rw [show -(nu c m τ 1 / nu c m τ 0) * I1 = -(nu c m τ 1 * I1) / nu c m τ 0 from by ring,
        div_lt_div_iff_of_pos_right hnu0]
    have hup2 : D / nu c m τ 0 < (nu c m τ 2 / nu c m τ 0) * I2 ↔ D < nu c m τ 2 * I2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hnu0]
    have hup3 : D / nu c m τ 0 < (nu c m τ 3 / nu c m τ 0) * I3 ↔ D < nu c m τ 3 * I3 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hnu0]
    simp only [lt_min_iff, max_lt_iff, hlow, hup2, hup3]
    constructor
    · rintro ⟨_, h1, h2, h3⟩
      exact ⟨hβ, hxi, ⟨hD0, h1⟩, h2, h3⟩
    · rintro ⟨_, _, ⟨_, h1⟩, h2, h3⟩
      exact ⟨hβ, h1, h2, h3⟩

end Papers.arxiv_2509_02037
