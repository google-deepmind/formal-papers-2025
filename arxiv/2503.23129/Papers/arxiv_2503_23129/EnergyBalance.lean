module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Darche, Raphaël Assier, Sébastien
   Guenneau, Bruno Lombard, Marie Touboul, "Scattering of transient waves by an interface with
   time-modulated jump conditions", arXiv:2503.23129 (v2), https://arxiv.org/abs/2503.23129.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2503_23129.Defs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Energy Balance for Time-Modulated Imperfect Interfaces

Half-line integration-by-parts power identities, interface jump-power decomposition, total
mechanical energy balance, compact-support wave-packet specialization, conservation and dissipation
corollaries, and bidirectional sinusoidal modulation energy-rate witnesses for 1D wave scattering
across a time-modulated imperfect interface (`arXiv:2503.23129v2`, Section 2.2) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2503_23129.left_halfLine_power_identity`,
  `Papers.arxiv_2503_23129.right_halfLine_power_identity`,
  `Papers.arxiv_2503_23129.bulk_power_identity`,
  `Papers.arxiv_2503_23129.hasDerivAt_bulkEnergy`: half-line and whole-line bulk power rates.
- `Papers.arxiv_2503_23129.hasDerivAt_interfaceEnergy`,
  `Papers.arxiv_2503_23129.interface_jump_power_identity`: interface jump-power decomposition.
- `Papers.arxiv_2503_23129.hasDerivAt_totalEnergy`,
  `Papers.arxiv_2503_23129.deriv_totalEnergy_eq`,
  `Papers.arxiv_2503_23129.hasDerivAt_totalEnergy_of_compactSupport`: total mechanical energy
  balance and transient compact-support specialization.
- `Papers.arxiv_2503_23129.interfaceEnergy_static_eq_springMass`,
  `Papers.arxiv_2503_23129.totalEnergy_antitone_of_unmodulated`,
  `Papers.arxiv_2503_23129.totalEnergy_eq_of_unmodulated_undamped`,
  `Papers.arxiv_2503_23129.exists_modulation_totalEnergy_deriv_pos_and_neg`,
  `Papers.arxiv_2503_23129.displacement_jump_eq_compliance_mul_meanStress_of_zero_dissip`:
  spring-mass form, monotone dissipation, energy conservation, bidirectional sinusoidal modulation
  witnesses, and integrated displacement-jump identity for zero compliance dissipation.

## Source correspondence

- `crmeca-V2_clean.tex`, Section 2.1 (lines 270–283, fifth remark) and Section 2.2
  (lines 294–356, `Eq. (2.6)`–`Eq. (2.13)`, `Proposition 1`, and the five remarks following
  Proposition 1).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2503_23129

open Filter Topology MeasureTheory Set

/-! ### Private improper-integral and measurability helpers -/

private theorem integral_Iio_of_hasDerivAt_of_tendsto_left {f f' : ℝ → ℝ} {x₀ a : ℝ}
    (hd : ∀ x ∈ Iio x₀, HasDerivAt f (f' x) x) (hf' : IntegrableOn f' (Iio x₀))
    (hlim : Tendsto f (𝓝[<] x₀) (𝓝 a)) (hbot : Tendsto f atBot (𝓝 0)) :
    ∫ x in Iio x₀, f' x = a := by
  let g : ℝ → ℝ := Function.update f x₀ a
  have hIic : Iic x₀ = insert x₀ (Iio x₀) := by ext y; simp [le_iff_eq_or_lt, eq_comm]
  have hcont : ContinuousWithinAt g (Iic x₀) x₀ := by
    rw [ContinuousWithinAt, hIic, nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_nhds g x₀, ?_⟩; dsimp only [g]; rw [Function.update_self]
    exact hlim.congr' <| eventually_nhdsWithin_of_forall fun _ hy ↦
      (Function.update_of_ne hy.out.ne a f).symm
  rw [← integral_Iic_eq_integral_Iio, integral_Iic_of_hasDerivAt_of_tendsto hcont
    (fun x hx ↦ (hd x hx).congr_of_eventuallyEq <| by
      filter_upwards [Iio_mem_nhds hx] with _ hy; exact Function.update_of_ne hy.out.ne a f)
    (hf'.congr_set_ae Iio_ae_eq_Iic.symm)
    (hbot.congr' <| by
      filter_upwards [Iio_mem_atBot x₀] with _ hy
      exact (Function.update_of_ne hy.out.ne a f).symm)]
  simp [g]

private theorem integral_Ioi_of_hasDerivAt_of_tendsto_right {f f' : ℝ → ℝ} {x₀ a : ℝ}
    (hd : ∀ x ∈ Ioi x₀, HasDerivAt f (f' x) x) (hf' : IntegrableOn f' (Ioi x₀))
    (hlim : Tendsto f (𝓝[>] x₀) (𝓝 a)) (htop : Tendsto f atTop (𝓝 0)) :
    ∫ x in Ioi x₀, f' x = -a := by
  let g : ℝ → ℝ := Function.update f x₀ a
  have hIci : Ici x₀ = insert x₀ (Ioi x₀) := by ext y; simp [le_iff_eq_or_lt]
  have hcont : ContinuousWithinAt g (Ici x₀) x₀ := by
    rw [ContinuousWithinAt, hIci, nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_nhds g x₀, ?_⟩; dsimp only [g]; rw [Function.update_self]
    exact hlim.congr' <| eventually_nhdsWithin_of_forall fun _ hy ↦
      (Function.update_of_ne hy.out.ne' a f).symm
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun x hx ↦ (hd x hx).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds hx] with _ hy; exact Function.update_of_ne hy.out.ne' a f) hf'
    (htop.congr' <| by
      filter_upwards [Ioi_mem_atTop x₀] with _ hy
      exact (Function.update_of_ne hy.out.ne' a f).symm)]
  simp [g]

private theorem aestronglyMeasurable_of_continuousOn_compl_singleton {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContinuousOn f {x₀}ᶜ) : AEStronglyMeasurable f volume := by
  have hm := hf.aestronglyMeasurable (μ := volume) (MeasurableSet.singleton x₀).compl
  have hae : ∀ᵐ x : ℝ ∂volume, x ∈ ({x₀}ᶜ : Set ℝ) := compl_mem_ae_iff.mpr (measure_singleton x₀)
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at hm

private theorem integral_Iio_add_integral_Ioi {f : ℝ → ℝ} (x₀ : ℝ) (hf : Integrable f) :
    (∫ x in Iio x₀, f x) + (∫ x in Ioi x₀, f x) = ∫ x, f x := by
  rw [← integral_Iic_eq_integral_Iio, ← compl_Iic]; exact integral_add_compl measurableSet_Iic hf

private theorem wave_flux_deriv_and_power {M : ElasticMedium} {x₀ : ℝ} {Tset : Set ℝ}
    {F v σ : ℝ → ℝ → ℝ} (hw : IsWaveFieldOffOn M x₀ Tset F v σ) {x t : ℝ}
    (hx : x ≠ x₀) (ht : t ∈ Tset) :
    HasDerivAt (fun y ↦ v y t * σ y t)
      (deriv (fun y ↦ v y t) x * σ x t + v x t * deriv (fun y ↦ σ y t) x) x ∧
    M.density x * v x t * deriv (fun s ↦ v x s) t +
        σ x t * deriv (fun s ↦ σ x s) t / M.youngModulus x =
      deriv (fun y ↦ v y t * σ y t) x + F x t * v x t := by
  rw [isWaveFieldOffOn_def] at hw
  obtain ⟨_, hσx, hvx, _, hmom, hhooke⟩ := hw x hx t ht
  have hprod := hvx.hasDerivAt.fun_mul hσx.hasDerivAt
  refine ⟨hprod, ?_⟩; rw [hprod.deriv, hhooke]
  have hσ_term : σ x t * (M.youngModulus x * deriv (fun y ↦ v y t) x) / M.youngModulus x =
      deriv (fun y ↦ v y t) x * σ x t := by field_simp [M.youngModulus_ne_zero x]
  have hv_term : M.density x * v x t * deriv (fun s ↦ v x s) t =
      v x t * (M.density x * deriv (fun s ↦ v x s) t) := by ring
  rw [hσ_term, hv_term, hmom]; ring

/-! ### Half-line integration by parts and bulk mechanical energy balance -/

/-- Left half-line mechanical power identity on `(-∞, x₀)` for a classical solution of the bulk
velocity-stress wave equations with one-sided limits at `x₀` and vanishing flux at `-∞`. -/
theorem left_halfLine_power_identity {M : ElasticMedium} {x₀ : ℝ} {Tset : Set ℝ}
    {F v σ : ℝ → ℝ → ℝ} {t : ℝ} (hw : IsWaveFieldOffOn M x₀ Tset F v σ) (ht : t ∈ Tset)
    (hv_lim : HasSideLimitsAt (fun x ↦ v x t) x₀) (hσ_lim : HasSideLimitsAt (fun x ↦ σ x t) x₀)
    (h_bot : Tendsto (fun x ↦ v x t * σ x t) atBot (𝓝 0))
    (hint_kin : IntegrableOn (fun x ↦ M.density x * v x t * deriv (fun s ↦ v x s) t) (Iio x₀))
    (hint_pot : IntegrableOn (fun x ↦ σ x t * deriv (fun s ↦ σ x s) t / M.youngModulus x) (Iio x₀))
    (hint_force : IntegrableOn (fun x ↦ F x t * v x t) (Iio x₀)) :
    ∫ x in Iio x₀, M.density x * v x t * deriv (fun s ↦ v x s) t =
      -(∫ x in Iio x₀, σ x t * deriv (fun s ↦ σ x s) t / M.youngModulus x) +
        leftLimit (fun x ↦ v x t) x₀ * leftLimit (fun x ↦ σ x t) x₀ +
        ∫ x in Iio x₀, F x t * v x t := by
  have heq : EqOn (fun x ↦ deriv (fun y ↦ v y t * σ y t) x)
      (fun x ↦ M.density x * v x t * deriv (fun s ↦ v x s) t +
        σ x t * deriv (fun s ↦ σ x s) t / M.youngModulus x - F x t * v x t) (Iio x₀) := by
    intro x hx; dsimp only; linarith [(wave_flux_deriv_and_power hw hx.out.ne ht).2]
  have hsum : IntegrableOn (fun x ↦ M.density x * v x t * deriv (fun s ↦ v x s) t +
      σ x t * deriv (fun s ↦ σ x s) t / M.youngModulus x) (Iio x₀) := hint_kin.add hint_pot
  have hftc := integral_Iio_of_hasDerivAt_of_tendsto_left
    (fun x hx ↦ let hp := (wave_flux_deriv_and_power hw hx.out.ne ht).1; hp.deriv ▸ hp)
    ((hsum.sub hint_force).congr_fun heq.symm measurableSet_Iio)
    (hv_lim.tendsto_left.mul hσ_lim.tendsto_left) h_bot
  rw [setIntegral_congr_fun measurableSet_Iio heq, integral_sub hsum hint_force,
    integral_add hint_kin hint_pot] at hftc; linarith

/-- Right half-line mechanical power identity on `(x₀, +∞)` for a classical solution of the bulk
velocity-stress wave equations with one-sided limits at `x₀` and vanishing flux at `+∞`. -/
theorem right_halfLine_power_identity {M : ElasticMedium} {x₀ : ℝ} {Tset : Set ℝ}
    {F v σ : ℝ → ℝ → ℝ} {t : ℝ} (hw : IsWaveFieldOffOn M x₀ Tset F v σ) (ht : t ∈ Tset)
    (hv_lim : HasSideLimitsAt (fun x ↦ v x t) x₀) (hσ_lim : HasSideLimitsAt (fun x ↦ σ x t) x₀)
    (h_top : Tendsto (fun x ↦ v x t * σ x t) atTop (𝓝 0))
    (hint_kin : IntegrableOn (fun x ↦ M.density x * v x t * deriv (fun s ↦ v x s) t) (Ioi x₀))
    (hint_pot : IntegrableOn (fun x ↦ σ x t * deriv (fun s ↦ σ x s) t / M.youngModulus x) (Ioi x₀))
    (hint_force : IntegrableOn (fun x ↦ F x t * v x t) (Ioi x₀)) :
    ∫ x in Ioi x₀, M.density x * v x t * deriv (fun s ↦ v x s) t =
      -(∫ x in Ioi x₀, σ x t * deriv (fun s ↦ σ x s) t / M.youngModulus x) -
        rightLimit (fun x ↦ v x t) x₀ * rightLimit (fun x ↦ σ x t) x₀ +
        ∫ x in Ioi x₀, F x t * v x t := by
  have heq : EqOn (fun x ↦ deriv (fun y ↦ v y t * σ y t) x)
      (fun x ↦ M.density x * v x t * deriv (fun s ↦ v x s) t +
        σ x t * deriv (fun s ↦ σ x s) t / M.youngModulus x - F x t * v x t) (Ioi x₀) := by
    intro x hx; dsimp only; linarith [(wave_flux_deriv_and_power hw hx.out.ne' ht).2]
  have hsum : IntegrableOn (fun x ↦ M.density x * v x t * deriv (fun s ↦ v x s) t +
      σ x t * deriv (fun s ↦ σ x s) t / M.youngModulus x) (Ioi x₀) := hint_kin.add hint_pot
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto_right
    (fun x hx ↦ let hp := (wave_flux_deriv_and_power hw hx.out.ne' ht).1; hp.deriv ▸ hp)
    ((hsum.sub hint_force).congr_fun heq.symm measurableSet_Ioi)
    (hv_lim.tendsto_right.mul hσ_lim.tendsto_right) h_top
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub hsum hint_force,
    integral_add hint_kin hint_pot] at hftc; linarith

/-- Summed whole-line bulk power identity equating the spatial integral of the bulk mechanical
energy rate density to `-⟦v σ⟧_{x₀} + 𝒫(t)`. -/
theorem bulk_power_identity {M : ElasticMedium} {x₀ : ℝ} {Tset : Set ℝ}
    {F v σ : ℝ → ℝ → ℝ} {t : ℝ} (hw : IsWaveFieldOffOn M x₀ Tset F v σ) (ht : t ∈ Tset)
    (hv_lim : HasSideLimitsAt (fun x ↦ v x t) x₀) (hσ_lim : HasSideLimitsAt (fun x ↦ σ x t) x₀)
    (h_bot : Tendsto (fun x ↦ v x t * σ x t) atBot (𝓝 0))
    (h_top : Tendsto (fun x ↦ v x t * σ x t) atTop (𝓝 0))
    (hint_kin : Integrable (fun x ↦ M.density x * v x t * deriv (fun s ↦ v x s) t))
    (hint_pot : Integrable (fun x ↦ σ x t * deriv (fun s ↦ σ x s) t / M.youngModulus x))
    (hint_force : Integrable (fun x ↦ F x t * v x t)) :
    ∫ x : ℝ, (M.density x * v x t * deriv (fun s ↦ v x s) t +
        σ x t * deriv (fun s ↦ σ x s) t / M.youngModulus x) =
      -jumpAt (fun x ↦ v x t * σ x t) x₀ + externalPower F v t := by
  have hL := left_halfLine_power_identity hw ht hv_lim hσ_lim h_bot
    hint_kin.integrableOn hint_pot.integrableOn hint_force.integrableOn
  have hR := right_halfLine_power_identity hw ht hv_lim hσ_lim h_top
    hint_kin.integrableOn hint_pot.integrableOn hint_force.integrableOn
  have hkin := integral_Iio_add_integral_Ioi x₀ hint_kin
  have hpot := integral_Iio_add_integral_Ioi x₀ hint_pot
  have hforce := integral_Iio_add_integral_Ioi x₀ hint_force
  have hjump := jumpAt_eq_of_tendsto (hv_lim.tendsto_right.mul hσ_lim.tendsto_right)
    (hv_lim.tendsto_left.mul hσ_lim.tendsto_left)
  rw [integral_add hint_kin hint_pot, externalPower_def, hjump]; linarith

/-- Time derivative of the bulk mechanical energy `ℰ_b(t)` across an interface `x₀`:
`(d/dt) ℰ_b(t) = -⟦v(·, t) σ(·, t)⟧_{x₀} + 𝒫(t)`. -/
theorem hasDerivAt_bulkEnergy {M : ElasticMedium} {x₀ : ℝ} {Tset : Set ℝ}
    {F v σ : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} {t : ℝ}
    (hw : IsWaveFieldOffOn M x₀ Tset F v σ) (hT : Tset ∈ 𝓝 t)
    (hρ : AEStronglyMeasurable M.density volume) (hE : AEStronglyMeasurable M.youngModulus volume)
    (hv_lim : HasSideLimitsAt (fun x ↦ v x t) x₀) (hσ_lim : HasSideLimitsAt (fun x ↦ σ x t) x₀)
    (h_bot : Tendsto (fun x ↦ v x t * σ x t) atBot (𝓝 0))
    (h_top : Tendsto (fun x ↦ v x t * σ x t) atTop (𝓝 0))
    (hint_bulk : Integrable (fun x ↦ M.density x * (v x t) ^ 2 + (σ x t) ^ 2 / M.youngModulus x))
    (hint_force : Integrable (fun x ↦ F x t * v x t))
    (hbound_int : Integrable bound)
    (hbound : ∀ x ≠ x₀, ∀ s ∈ Tset,
      |M.density x * v x s * deriv (fun τ ↦ v x τ) s +
        σ x s * deriv (fun τ ↦ σ x τ) s / M.youngModulus x| ≤ bound x) :
    HasDerivAt (bulkEnergy M v σ)
      (-jumpAt (fun x ↦ v x t * σ x t) x₀ + externalPower F v t) t := by
  have ht : t ∈ Tset := mem_of_mem_nhds hT
  have hw_u := hw; rw [isWaveFieldOffOn_def] at hw_u
  have hae : ∀ᵐ x : ℝ ∂volume, x ≠ x₀ := compl_mem_ae_iff.mpr (measure_singleton x₀)
  let Φ (s x : ℝ) : ℝ := M.density x * (v x s) ^ 2 + (σ x s) ^ 2 / M.youngModulus x
  let ψ (s x : ℝ) : ℝ := M.density x * v x s * deriv (fun τ ↦ v x τ) s +
    σ x s * deriv (fun τ ↦ σ x τ) s / M.youngModulus x
  let Φ' (s x : ℝ) : ℝ := 2 * ψ s x
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (Φ s) volume := by
    filter_upwards [hT] with s hs
    have hv_m := aestronglyMeasurable_of_continuousOn_compl_singleton fun x hx ↦
      (hw_u x hx s hs).2.2.1.continuousAt.continuousWithinAt
    have hσ_m := aestronglyMeasurable_of_continuousOn_compl_singleton fun x hx ↦
      (hw_u x hx s hs).2.1.continuousAt.continuousWithinAt
    exact ((hρ.aemeasurable.mul (hv_m.aemeasurable.pow_const 2)).add
      ((hσ_m.aemeasurable.pow_const 2).div hE.aemeasurable)).aestronglyMeasurable
  have hψ_ae : ψ t =ᵐ[volume] fun x ↦ deriv (fun y ↦ v y t * σ y t) x + F x t * v x t := by
    filter_upwards [hae] with x hx; exact (wave_flux_deriv_and_power hw hx ht).2
  have hF'_meas : AEStronglyMeasurable (Φ' t) volume :=
    (((aestronglyMeasurable_deriv (fun y ↦ v y t * σ y t) volume).add
      hint_force.aestronglyMeasurable).const_mul 2).congr (hψ_ae.symm.fun_comp (2 * ·))
  have h_bound : ∀ᵐ x ∂volume, ∀ s ∈ Tset, ‖Φ' s x‖ ≤ 2 * bound x := by
    filter_upwards [hae] with x hx s hs; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (hbound x hx s hs) (by norm_num)
  have h_diff : ∀ᵐ x ∂volume, ∀ s ∈ Tset, HasDerivAt (Φ · x) (Φ' s x) s := by
    filter_upwards [hae] with x hx s hs
    obtain ⟨hvt, _, _, hσt, _, _⟩ := hw_u x hx s hs
    have hd1 : HasDerivAt (fun τ ↦ M.density x * (v x τ) ^ 2)
        (M.density x * (2 * v x s * deriv (fun τ ↦ v x τ) s)) s :=
      ((hvt.hasDerivAt.fun_pow 2).const_mul (M.density x)).congr_deriv (by push_cast; ring)
    have hd2 : HasDerivAt (fun τ ↦ (σ x τ) ^ 2 / M.youngModulus x)
        ((2 * σ x s * deriv (fun τ ↦ σ x τ) s) / M.youngModulus x) s := by
      simpa [div_eq_mul_inv] using
        ((hσt.hasDerivAt.fun_pow 2).mul_const (M.youngModulus x)⁻¹).congr_deriv (by push_cast; ring)
    exact (hd1.add hd2).congr_deriv (by dsimp [Φ', ψ]; ring)
  obtain ⟨hΦ'_int, hΦ_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hT hF_meas hint_bulk hF'_meas h_bound (hbound_int.const_mul 2) h_diff
  have hψ_int : Integrable (ψ t) :=
    (hΦ'_int.const_mul (1 / 2 : ℝ)).congr (.of_forall fun _ ↦ by dsimp [Φ']; ring)
  have hflux_int : Integrable (fun x ↦ deriv (fun y ↦ v y t * σ y t) x) :=
    ((hψ_int.congr hψ_ae).sub hint_force).congr (.of_forall fun _ ↦ add_sub_cancel_right _ _)
  have hL_flux := integral_Iio_of_hasDerivAt_of_tendsto_left
    (fun x hx ↦ let hp := (wave_flux_deriv_and_power hw hx.out.ne ht).1; hp.deriv ▸ hp)
    hflux_int.integrableOn (hv_lim.tendsto_left.mul hσ_lim.tendsto_left) h_bot
  have hR_flux := integral_Ioi_of_hasDerivAt_of_tendsto_right
    (fun x hx ↦ let hp := (wave_flux_deriv_and_power hw hx.out.ne' ht).1; hp.deriv ▸ hp)
    hflux_int.integrableOn (hv_lim.tendsto_right.mul hσ_lim.tendsto_right) h_top
  have hjump := jumpAt_eq_of_tendsto (hv_lim.tendsto_right.mul hσ_lim.tendsto_right)
    (hv_lim.tendsto_left.mul hσ_lim.tendsto_left)
  rw [show bulkEnergy M v σ = fun s ↦ (1 / 2 : ℝ) * ∫ x, Φ s x from funext (bulkEnergy_def M v σ)]
  refine (hΦ_deriv.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  have hint_eq : (1 / 2 : ℝ) * ∫ x, Φ' t x = ∫ x, ψ t x := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp [Φ']; ring)
  rw [hint_eq, integral_congr_ae hψ_ae, integral_add hflux_int hint_force,
    ← integral_Iio_add_integral_Ioi x₀ hflux_int, hL_flux, hR_flux, hjump, externalPower_def]; ring

/-! ### Interface jump-power identity -/

/-- Time derivative of the interface mechanical energy
`ℰ_i(t) = (1/2) ℳ(t) ⟪v⟫² + (1/2) 𝒞(t) ⟪σ⟫²`. -/
theorem hasDerivAt_interfaceEnergy {I : InterfaceModulation} {x₀ : ℝ} {v σ : ℝ → ℝ → ℝ} {t : ℝ}
    (hC : DifferentiableAt ℝ I.compliance t) (hM : DifferentiableAt ℝ I.inertia t)
    (hσ_mean : DifferentiableAt ℝ (fun s ↦ meanAt (fun x ↦ σ x s) x₀) t)
    (hv_mean : DifferentiableAt ℝ (fun s ↦ meanAt (fun x ↦ v x s) x₀) t) :
    HasDerivAt (interfaceEnergy I x₀ v σ)
      (((1 / 2 : ℝ) * deriv I.inertia t * meanAt (fun x ↦ v x t) x₀ ^ 2 +
          I.inertia t * meanAt (fun x ↦ v x t) x₀ *
            deriv (fun s ↦ meanAt (fun x ↦ v x s) x₀) t) +
        ((1 / 2 : ℝ) * deriv I.compliance t * meanAt (fun x ↦ σ x t) x₀ ^ 2 +
          I.compliance t * meanAt (fun x ↦ σ x t) x₀ *
            deriv (fun s ↦ meanAt (fun x ↦ σ x s) x₀) t)) t := by
  rw [show interfaceEnergy I x₀ v σ = fun s ↦
      (1 / 2 : ℝ) * I.inertia s * (meanAt (fun x ↦ v x s) x₀) ^ 2 +
        (1 / 2 : ℝ) * I.compliance s * (meanAt (fun x ↦ σ x s) x₀) ^ 2
    from funext (interfaceEnergy_def I x₀ v σ)]
  have hv_sq : HasDerivAt (fun s ↦ (meanAt (fun x ↦ v x s) x₀) ^ 2)
      (2 * meanAt (fun x ↦ v x t) x₀ * deriv (fun s ↦ meanAt (fun x ↦ v x s) x₀) t) t :=
    (hv_mean.hasDerivAt.fun_pow 2).congr_deriv (by push_cast; ring)
  have hσ_sq : HasDerivAt (fun s ↦ (meanAt (fun x ↦ σ x s) x₀) ^ 2)
      (2 * meanAt (fun x ↦ σ x t) x₀ * deriv (fun s ↦ meanAt (fun x ↦ σ x s) x₀) t) t :=
    (hσ_mean.hasDerivAt.fun_pow 2).congr_deriv (by push_cast; ring)
  exact (((hM.hasDerivAt.const_mul (1 / 2 : ℝ)).fun_mul hv_sq).congr_deriv (by ring)).add
    (((hC.hasDerivAt.const_mul (1 / 2 : ℝ)).fun_mul hσ_sq).congr_deriv (by ring))

/-- Interface jump-power identity decomposing the velocity-stress flux jump `⟦v(·, t) σ(·, t)⟧_{x₀}`
into the time derivative of the interface energy `ℰ_i(t)`, the parametric modulation power
`(1/2)(ℳ'(t) ⟪v⟫² + 𝒞'(t) ⟪σ⟫²)`, and the interface dissipation `𝒬_C(t) ⟪σ⟫² + 𝒬_M(t) ⟪v⟫²`. -/
theorem interface_jump_power_identity {I : InterfaceModulation} {x₀ : ℝ} {v σ : ℝ → ℝ → ℝ} {t : ℝ}
    (hj : HasModulatedJumpAt I x₀ v σ t)
    (hC : DifferentiableAt ℝ I.compliance t) (hM : DifferentiableAt ℝ I.inertia t)
    (hσ_mean : DifferentiableAt ℝ (fun s ↦ meanAt (fun x ↦ σ x s) x₀) t)
    (hv_mean : DifferentiableAt ℝ (fun s ↦ meanAt (fun x ↦ v x s) x₀) t) :
    HasDerivAt (interfaceEnergy I x₀ v σ) (deriv (interfaceEnergy I x₀ v σ) t) t ∧
      jumpAt (fun x ↦ v x t * σ x t) x₀ =
        deriv (interfaceEnergy I x₀ v σ) t +
          (1 / 2 : ℝ) * (deriv I.inertia t * meanAt (fun x ↦ v x t) x₀ ^ 2 +
            deriv I.compliance t * meanAt (fun x ↦ σ x t) x₀ ^ 2) +
          I.complianceDissip t * meanAt (fun x ↦ σ x t) x₀ ^ 2 +
          I.inertiaDissip t * meanAt (fun x ↦ v x t) x₀ ^ 2 := by
  have hdEi := hasDerivAt_interfaceEnergy (x₀ := x₀) (v := v) (σ := σ) hC hM hσ_mean hv_mean
  refine ⟨hdEi.differentiableAt.hasDerivAt, ?_⟩
  rw [hasModulatedJumpAt_def] at hj; obtain ⟨hv_lim, hσ_lim, _, _, hjv, hjσ⟩ := hj
  rw [jumpAt_mul hv_lim hσ_lim, hjv, hjσ, (hC.hasDerivAt.fun_mul hσ_mean.hasDerivAt).deriv,
    (hM.hasDerivAt.fun_mul hv_mean.hasDerivAt).deriv, hdEi.deriv]; ring

/-! ### Total mechanical energy balance and compact-support specialization -/

/-- Total mechanical energy balance for 1D wave scattering across a time-modulated imperfect
interface: `(d/dt) ℰ_m(t) = 𝒫(t) - (1/2)(ℳ'(t) ⟪v⟫² + 𝒞'(t) ⟪σ⟫²) - (𝒬_C(t) ⟪σ⟫² + 𝒬_M(t) ⟪v⟫²)`. -/
theorem hasDerivAt_totalEnergy {M : ElasticMedium} {I : InterfaceModulation} {x₀ : ℝ}
    {Tset : Set ℝ} {F v σ : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} {t : ℝ}
    (hw : IsWaveFieldOffOn M x₀ Tset F v σ) (hT : Tset ∈ 𝓝 t) (hj : HasModulatedJumpAt I x₀ v σ t)
    (hC : DifferentiableAt ℝ I.compliance t) (hM : DifferentiableAt ℝ I.inertia t)
    (hσ_mean : DifferentiableAt ℝ (fun s ↦ meanAt (fun x ↦ σ x s) x₀) t)
    (hv_mean : DifferentiableAt ℝ (fun s ↦ meanAt (fun x ↦ v x s) x₀) t)
    (hρ : AEStronglyMeasurable M.density volume) (hE : AEStronglyMeasurable M.youngModulus volume)
    (h_bot : Tendsto (fun x ↦ v x t * σ x t) atBot (𝓝 0))
    (h_top : Tendsto (fun x ↦ v x t * σ x t) atTop (𝓝 0))
    (hint_bulk : Integrable (fun x ↦ M.density x * (v x t) ^ 2 + (σ x t) ^ 2 / M.youngModulus x))
    (hint_force : Integrable (fun x ↦ F x t * v x t))
    (hbound_int : Integrable bound)
    (hbound : ∀ x ≠ x₀, ∀ s ∈ Tset,
      |M.density x * v x s * deriv (fun τ ↦ v x τ) s +
        σ x s * deriv (fun τ ↦ σ x τ) s / M.youngModulus x| ≤ bound x) :
    HasDerivAt (totalEnergy M I x₀ v σ)
      (externalPower F v t -
        (1 / 2 : ℝ) * (deriv I.inertia t * meanAt (fun x ↦ v x t) x₀ ^ 2 +
          deriv I.compliance t * meanAt (fun x ↦ σ x t) x₀ ^ 2) -
        (I.complianceDissip t * meanAt (fun x ↦ σ x t) x₀ ^ 2 +
          I.inertiaDissip t * meanAt (fun x ↦ v x t) x₀ ^ 2)) t := by
  have hj_u := hj; rw [hasModulatedJumpAt_def] at hj_u
  obtain ⟨hv_lim, hσ_lim, _, _, _, _⟩ := hj_u
  have hbulk := hasDerivAt_bulkEnergy hw hT hρ hE hv_lim hσ_lim h_bot h_top
    hint_bulk hint_force hbound_int hbound
  obtain ⟨hdEi, hjump_eq⟩ := interface_jump_power_identity hj hC hM hσ_mean hv_mean
  rw [show totalEnergy M I x₀ v σ = fun s ↦ bulkEnergy M v σ s + interfaceEnergy I x₀ v σ s
    from funext (totalEnergy_def M I x₀ v σ)]
  exact (hbulk.add hdEi).congr_deriv (by rw [hjump_eq]; ring)

/-- Explicit derivative formula for the total mechanical energy `ℰ_m(t)` across a time-modulated
imperfect interface. -/
theorem deriv_totalEnergy_eq {M : ElasticMedium} {I : InterfaceModulation} {x₀ : ℝ}
    {Tset : Set ℝ} {F v σ : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} {t : ℝ}
    (hw : IsWaveFieldOffOn M x₀ Tset F v σ) (hT : Tset ∈ 𝓝 t) (hj : HasModulatedJumpAt I x₀ v σ t)
    (hC : DifferentiableAt ℝ I.compliance t) (hM : DifferentiableAt ℝ I.inertia t)
    (hσ_mean : DifferentiableAt ℝ (fun s ↦ meanAt (fun x ↦ σ x s) x₀) t)
    (hv_mean : DifferentiableAt ℝ (fun s ↦ meanAt (fun x ↦ v x s) x₀) t)
    (hρ : AEStronglyMeasurable M.density volume) (hE : AEStronglyMeasurable M.youngModulus volume)
    (h_bot : Tendsto (fun x ↦ v x t * σ x t) atBot (𝓝 0))
    (h_top : Tendsto (fun x ↦ v x t * σ x t) atTop (𝓝 0))
    (hint_bulk : Integrable (fun x ↦ M.density x * (v x t) ^ 2 + (σ x t) ^ 2 / M.youngModulus x))
    (hint_force : Integrable (fun x ↦ F x t * v x t))
    (hbound_int : Integrable bound)
    (hbound : ∀ x ≠ x₀, ∀ s ∈ Tset,
      |M.density x * v x s * deriv (fun τ ↦ v x τ) s +
        σ x s * deriv (fun τ ↦ σ x τ) s / M.youngModulus x| ≤ bound x) :
    deriv (totalEnergy M I x₀ v σ) t =
      externalPower F v t -
        (1 / 2 : ℝ) * (deriv I.inertia t * meanAt (fun x ↦ v x t) x₀ ^ 2 +
          deriv I.compliance t * meanAt (fun x ↦ σ x t) x₀ ^ 2) -
        (I.complianceDissip t * meanAt (fun x ↦ σ x t) x₀ ^ 2 +
          I.inertiaDissip t * meanAt (fun x ↦ v x t) x₀ ^ 2) :=
  (hasDerivAt_totalEnergy hw hT hj hC hM hσ_mean hv_mean hρ hE h_bot h_top
    hint_bulk hint_force hbound_int hbound).deriv

/-- Total mechanical energy balance for transient wave packets with spatial support in `[-R, R]`,
discharging spatial integrability, dominated differentiation, and decay at `±∞` automatically. -/
theorem hasDerivAt_totalEnergy_of_compactSupport {M : ElasticMedium} {I : InterfaceModulation}
    {x₀ R B : ℝ} {Tset : Set ℝ} {F v σ : ℝ → ℝ → ℝ} {t : ℝ}
    (hw : IsWaveFieldOffOn M x₀ Tset F v σ) (hT : Tset ∈ 𝓝 t) (hj : HasModulatedJumpAt I x₀ v σ t)
    (hC : DifferentiableAt ℝ I.compliance t) (hM : DifferentiableAt ℝ I.inertia t)
    (hσ_mean : DifferentiableAt ℝ (fun s ↦ meanAt (fun x ↦ σ x s) x₀) t)
    (hv_mean : DifferentiableAt ℝ (fun s ↦ meanAt (fun x ↦ v x s) x₀) t)
    (hρ : AEStronglyMeasurable M.density volume) (hE : AEStronglyMeasurable M.youngModulus volume)
    (hF_meas : AEStronglyMeasurable (fun x ↦ F x t) volume)
    (hsupp : ∀ x, R ≤ |x| → ∀ s ∈ Tset, v x s = 0 ∧ σ x s = 0)
    (hM_bound : ∀ x ≠ x₀, |x| < R → M.density x ≤ B ∧ (M.youngModulus x)⁻¹ ≤ B)
    (hF_bound : ∀ x ≠ x₀, |x| < R → |F x t| ≤ B)
    (hfield_bound : ∀ x ≠ x₀, |x| < R → ∀ s ∈ Tset,
      |v x s| ≤ B ∧ |σ x s| ≤ B ∧
        |deriv (fun τ ↦ v x τ) s| ≤ B ∧ |deriv (fun τ ↦ σ x τ) s| ≤ B) :
    HasDerivAt (totalEnergy M I x₀ v σ)
      (externalPower F v t -
        (1 / 2 : ℝ) * (deriv I.inertia t * meanAt (fun x ↦ v x t) x₀ ^ 2 +
          deriv I.compliance t * meanAt (fun x ↦ σ x t) x₀ ^ 2) -
        (I.complianceDissip t * meanAt (fun x ↦ σ x t) x₀ ^ 2 +
          I.inertiaDissip t * meanAt (fun x ↦ v x t) x₀ ^ 2)) t := by
  have ht : t ∈ Tset := mem_of_mem_nhds hT
  have hw_u := hw; rw [isWaveFieldOffOn_def] at hw_u
  have hae : ∀ᵐ x : ℝ ∂volume, x ≠ x₀ := compl_mem_ae_iff.mpr (measure_singleton x₀)
  have h_bot : Tendsto (fun x ↦ v x t * σ x t) atBot (𝓝 0) := tendsto_const_nhds.congr' <| by
    filter_upwards [Iic_mem_atBot (-max R 0)] with x hx
    rw [(hsupp x ((le_max_left R 0).trans ((by linarith [hx.out] : max R 0 ≤ -x).trans
      (neg_le_abs x))) t ht).1, zero_mul]
  have h_top : Tendsto (fun x ↦ v x t * σ x t) atTop (𝓝 0) := tendsto_const_nhds.congr' <| by
    filter_upwards [Ici_mem_atTop (max R 0)] with x hx
    rw [(hsupp x ((le_max_left R 0).trans (hx.out.trans (le_abs_self x))) t ht).1, zero_mul]
  let K : ℝ := max B 0
  have hK : 0 ≤ K := le_max_right B 0
  have hBK : B ≤ K := le_max_left B 0
  have hmul3 {a b c : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) :
      |a * b * c| ≤ K ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha0, show K ^ 3 = K * K * K by ring]
    exact mul_le_mul (mul_le_mul (ha.trans hBK) (hb.trans hBK) (abs_nonneg _) hK)
      (hc.trans hBK) (abs_nonneg _) (mul_nonneg hK hK)
  have hind {g : ℝ → ℝ} {C : ℝ} (hC_nn : 0 ≤ C) (hm : AEStronglyMeasurable g volume)
      (h0 : ∀ x, R ≤ |x| → g x = 0) (hb : ∀ x ≠ x₀, |x| < R → |g x| ≤ C) : Integrable g := by
    have h_env : Integrable ((Icc (-R) R).indicator fun _ ↦ C) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    refine h_env.mono' hm ?_; filter_upwards [hae] with x hx; rw [Real.norm_eq_abs]
    by_cases hlt : |x| < R
    · have hxIcc : x ∈ Icc (-R) R := abs_le.mp hlt.le
      simpa [indicator_of_mem hxIcc] using hb x hx hlt
    · rw [h0 x (not_lt.mp hlt), abs_zero]; exact indicator_nonneg (fun _ _ ↦ hC_nn) x
  have hv_m := aestronglyMeasurable_of_continuousOn_compl_singleton fun x hx ↦
    (hw_u x hx t ht).2.2.1.continuousAt.continuousWithinAt
  have hσ_m := aestronglyMeasurable_of_continuousOn_compl_singleton fun x hx ↦
    (hw_u x hx t ht).2.1.continuousAt.continuousWithinAt
  have hint_bulk := hind (g := fun x ↦ M.density x * (v x t) ^ 2 + (σ x t) ^ 2 / M.youngModulus x)
    (C := 2 * K ^ 3) (by positivity)
    (((hρ.aemeasurable.mul (hv_m.aemeasurable.pow_const 2)).add
      ((hσ_m.aemeasurable.pow_const 2).div hE.aemeasurable)).aestronglyMeasurable)
    (fun x hRx ↦ by rw [(hsupp x hRx t ht).1, (hsupp x hRx t ht).2]; simp)
    (fun x hx hlt ↦ by
      obtain ⟨hρB, hEB⟩ := hM_bound x hx hlt
      obtain ⟨hvB, hσB, _, _⟩ := hfield_bound x hx hlt t ht
      have h1 := hmul3 (M.density_pos x).le hρB hvB hvB
      have h2 := hmul3 (inv_nonneg.mpr (M.youngModulus_pos x).le) hEB hσB hσB
      have heq1 : M.density x * (v x t) ^ 2 = M.density x * v x t * v x t := by ring
      have heq2 : (σ x t) ^ 2 / M.youngModulus x = (M.youngModulus x)⁻¹ * σ x t * σ x t := by ring
      linarith [abs_add_le (M.density x * (v x t) ^ 2) ((σ x t) ^ 2 / M.youngModulus x),
        heq1 ▸ h1, heq2 ▸ h2])
  have hint_force := hind (g := fun x ↦ F x t * v x t) (C := K * K) (by positivity)
    (hF_meas.mul hv_m) (fun x hRx ↦ by rw [(hsupp x hRx t ht).1, mul_zero])
    (fun x hx hlt ↦ by
      rw [abs_mul]
      exact mul_le_mul ((hF_bound x hx hlt).trans hBK)
        ((hfield_bound x hx hlt t ht).1.trans hBK) (abs_nonneg _) hK)
  let env3 : ℝ → ℝ := (Icc (-R) R).indicator fun _ ↦ 2 * K ^ 3
  have henv3_int : Integrable env3 :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hbound : ∀ x ≠ x₀, ∀ s ∈ Tset,
      |M.density x * v x s * deriv (fun τ ↦ v x τ) s +
        σ x s * deriv (fun τ ↦ σ x τ) s / M.youngModulus x| ≤ env3 x := by
    intro x hx s hs
    by_cases hlt : |x| < R
    · have hxIcc : x ∈ Icc (-R) R := abs_le.mp hlt.le
      simp only [env3, indicator_of_mem hxIcc]
      obtain ⟨hρB, hEB⟩ := hM_bound x hx hlt
      obtain ⟨hvB, hσB, hdvtB, hdσtB⟩ := hfield_bound x hx hlt s hs
      have h1 := hmul3 (M.density_pos x).le hρB hvB hdvtB
      have h2 := hmul3 (inv_nonneg.mpr (M.youngModulus_pos x).le) hEB hσB hdσtB
      have heq2 : σ x s * deriv (fun τ ↦ σ x τ) s / M.youngModulus x =
          (M.youngModulus x)⁻¹ * σ x s * deriv (fun τ ↦ σ x τ) s := by ring
      linarith [abs_add_le (M.density x * v x s * deriv (fun τ ↦ v x τ) s)
        (σ x s * deriv (fun τ ↦ σ x τ) s / M.youngModulus x), h1, heq2 ▸ h2]
    · obtain ⟨hv0, hσ0⟩ := hsupp x (not_lt.mp hlt) s hs; rw [hv0, hσ0]
      simpa using indicator_nonneg (s := Icc (-R) R) (fun _ _ ↦ by positivity) x
  exact hasDerivAt_totalEnergy hw hT hj hC hM hσ_mean hv_mean hρ hE h_bot h_top
    hint_bulk hint_force henv3_int hbound

/-! ### Physical remarks: spring-mass energy, dissipation, conservation, and amplification -/

/-- For static imperfect interface parameters with compliance `𝒞₀ = K₀⁻¹` and undamped displacement
jump `⟦u⟧ = 𝒞₀ ⟪σ⟫`, the interface energy splits into the kinetic energy `(1/2) ℳ₀ ⟪v⟫²` of a point
mass `ℳ₀` and the elastic potential energy `(1/2) K₀ ⟦u⟧²` of a linear spring of stiffness `K₀`. -/
theorem interfaceEnergy_static_eq_springMass {C₀ M₀ QC₀ QM₀ K₀ x₀ t : ℝ}
    {u v σ : ℝ → ℝ → ℝ} (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hQC₀ : 0 ≤ QC₀) (hQM₀ : 0 ≤ QM₀)
    (hK₀ : 0 < K₀) (hCK : C₀ = K₀⁻¹)
    (hjump_u : jumpAt (fun x ↦ u x t) x₀ = C₀ * meanAt (fun x ↦ σ x t) x₀) :
    interfaceEnergy (staticInterfaceModulation C₀ M₀ QC₀ QM₀ hC₀ hM₀ hQC₀ hQM₀) x₀ v σ t =
      (1 / 2 : ℝ) * M₀ * meanAt (fun x ↦ v x t) x₀ ^ 2 +
        (1 / 2 : ℝ) * K₀ * jumpAt (fun x ↦ u x t) x₀ ^ 2 := by
  rw [interfaceEnergy_def, staticInterfaceModulation_inertia, staticInterfaceModulation_compliance,
    hjump_u, hCK]
  have hKne : K₀ ≠ 0 := hK₀.ne'; field_simp [hKne]

private theorem hasDerivAt_totalEnergy_of_unmodulated_at {M : ElasticMedium}
    {I : InterfaceModulation} {x₀ t : ℝ} {Tset : Set ℝ} {F v σ : ℝ → ℝ → ℝ} {bound : ℝ → ℝ}
    (hw : IsWaveFieldOffOn M x₀ Tset F v σ) (hT : Tset ∈ 𝓝 t) (hj : HasModulatedJumpAt I x₀ v σ t)
    (hC0 : HasDerivAt I.compliance 0 t) (hM0 : HasDerivAt I.inertia 0 t)
    (hσ_mean : DifferentiableAt ℝ (fun s ↦ meanAt (fun x ↦ σ x s) x₀) t)
    (hv_mean : DifferentiableAt ℝ (fun s ↦ meanAt (fun x ↦ v x s) x₀) t)
    (hF0 : ∀ x, F x t = 0)
    (hρ : AEStronglyMeasurable M.density volume) (hE : AEStronglyMeasurable M.youngModulus volume)
    (h_bot : Tendsto (fun x ↦ v x t * σ x t) atBot (𝓝 0))
    (h_top : Tendsto (fun x ↦ v x t * σ x t) atTop (𝓝 0))
    (hint_bulk : Integrable (fun x ↦ M.density x * (v x t) ^ 2 + (σ x t) ^ 2 / M.youngModulus x))
    (hbound_int : Integrable bound)
    (hbound : ∀ x ≠ x₀, ∀ s ∈ Tset,
      |M.density x * v x s * deriv (fun τ ↦ v x τ) s +
        σ x s * deriv (fun τ ↦ σ x τ) s / M.youngModulus x| ≤ bound x) :
    HasDerivAt (totalEnergy M I x₀ v σ)
      (-(I.complianceDissip t * meanAt (fun x ↦ σ x t) x₀ ^ 2 +
        I.inertiaDissip t * meanAt (fun x ↦ v x t) x₀ ^ 2)) t := by
  have hFv0 : (fun x ↦ F x t * v x t) = fun _ ↦ 0 := funext fun x ↦ by rw [hF0 x, zero_mul]
  exact (hasDerivAt_totalEnergy hw hT hj hC0.differentiableAt hM0.differentiableAt
    hσ_mean hv_mean hρ hE h_bot h_top hint_bulk (hFv0 ▸ integrable_zero ℝ ℝ volume)
    hbound_int hbound).congr_deriv
    (by rw [externalPower_def, hFv0, integral_zero, hM0.deriv, hC0.deriv]; ring)

/-- Without body forcing (`F = 0`) and without time modulation of inertia or compliance
(`ℳ' = 0` and `𝒞' = 0`), the total mechanical energy is nonincreasing over `[t₁, t₂]` due to
nonnegative interface dissipation `𝒬_C, 𝒬_M ≥ 0`. -/
theorem totalEnergy_antitone_of_unmodulated {M : ElasticMedium} {I : InterfaceModulation}
    {x₀ t₁ t₂ : ℝ} {Tset : Set ℝ} {F v σ : ℝ → ℝ → ℝ} {bound : ℝ → ℝ}
    (hT : IsOpen Tset) (hsub : Icc t₁ t₂ ⊆ Tset) (ht₁₂ : t₁ ≤ t₂)
    (hw : IsWaveFieldOffOn M x₀ Tset F v σ)
    (hj : ∀ t ∈ Icc t₁ t₂, HasModulatedJumpAt I x₀ v σ t)
    (hC0 : ∀ t ∈ Icc t₁ t₂, HasDerivAt I.compliance 0 t)
    (hM0 : ∀ t ∈ Icc t₁ t₂, HasDerivAt I.inertia 0 t)
    (hσ_mean : ∀ t ∈ Icc t₁ t₂, DifferentiableAt ℝ (fun s ↦ meanAt (fun x ↦ σ x s) x₀) t)
    (hv_mean : ∀ t ∈ Icc t₁ t₂, DifferentiableAt ℝ (fun s ↦ meanAt (fun x ↦ v x s) x₀) t)
    (hF0 : ∀ x, ∀ t ∈ Icc t₁ t₂, F x t = 0)
    (hρ : AEStronglyMeasurable M.density volume) (hE : AEStronglyMeasurable M.youngModulus volume)
    (h_bot : ∀ t ∈ Icc t₁ t₂, Tendsto (fun x ↦ v x t * σ x t) atBot (𝓝 0))
    (h_top : ∀ t ∈ Icc t₁ t₂, Tendsto (fun x ↦ v x t * σ x t) atTop (𝓝 0))
    (hint_bulk : ∀ t ∈ Icc t₁ t₂,
      Integrable (fun x ↦ M.density x * (v x t) ^ 2 + (σ x t) ^ 2 / M.youngModulus x))
    (hbound_int : Integrable bound)
    (hbound : ∀ x ≠ x₀, ∀ s ∈ Tset,
      |M.density x * v x s * deriv (fun τ ↦ v x τ) s +
        σ x s * deriv (fun τ ↦ σ x τ) s / M.youngModulus x| ≤ bound x) :
    totalEnergy M I x₀ v σ t₂ ≤ totalEnergy M I x₀ v σ t₁ := by
  have hd (t : ℝ) (ht : t ∈ Icc t₁ t₂) := hasDerivAt_totalEnergy_of_unmodulated_at hw
    (hT.mem_nhds (hsub ht)) (hj t ht) (hC0 t ht) (hM0 t ht) (hσ_mean t ht) (hv_mean t ht)
    (fun x ↦ hF0 x t ht) hρ hE (h_bot t ht) (h_top t ht) (hint_bulk t ht) hbound_int hbound
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt) (fun t _ ↦ ?_)
    ⟨le_rfl, ht₁₂⟩ ⟨ht₁₂, le_rfl⟩ ht₁₂
  linarith [add_nonneg (mul_nonneg (I.complianceDissip_nonneg t)
    (sq_nonneg (meanAt (fun x ↦ σ x t) x₀)))
    (mul_nonneg (I.inertiaDissip_nonneg t) (sq_nonneg (meanAt (fun x ↦ v x t) x₀)))]

/-- Conservation of total mechanical energy `ℰ_m(t₂) = ℰ_m(t₁)` when there is no body forcing
(`F = 0`), no time modulation (`ℳ' = 0` and `𝒞' = 0`), and no interface dissipation
(`𝒬_C = 0` and `𝒬_M = 0`) on `[t₁, t₂]`. -/
theorem totalEnergy_eq_of_unmodulated_undamped {M : ElasticMedium} {I : InterfaceModulation}
    {x₀ t₁ t₂ : ℝ} {Tset : Set ℝ} {F v σ : ℝ → ℝ → ℝ} {bound : ℝ → ℝ}
    (hT : IsOpen Tset) (hsub : Icc t₁ t₂ ⊆ Tset) (ht₁₂ : t₁ ≤ t₂)
    (hw : IsWaveFieldOffOn M x₀ Tset F v σ)
    (hj : ∀ t ∈ Icc t₁ t₂, HasModulatedJumpAt I x₀ v σ t)
    (hC0 : ∀ t ∈ Icc t₁ t₂, HasDerivAt I.compliance 0 t)
    (hM0 : ∀ t ∈ Icc t₁ t₂, HasDerivAt I.inertia 0 t)
    (hσ_mean : ∀ t ∈ Icc t₁ t₂, DifferentiableAt ℝ (fun s ↦ meanAt (fun x ↦ σ x s) x₀) t)
    (hv_mean : ∀ t ∈ Icc t₁ t₂, DifferentiableAt ℝ (fun s ↦ meanAt (fun x ↦ v x s) x₀) t)
    (hF0 : ∀ x, ∀ t ∈ Icc t₁ t₂, F x t = 0)
    (hQC0 : ∀ t ∈ Icc t₁ t₂, I.complianceDissip t = 0)
    (hQM0 : ∀ t ∈ Icc t₁ t₂, I.inertiaDissip t = 0)
    (hρ : AEStronglyMeasurable M.density volume) (hE : AEStronglyMeasurable M.youngModulus volume)
    (h_bot : ∀ t ∈ Icc t₁ t₂, Tendsto (fun x ↦ v x t * σ x t) atBot (𝓝 0))
    (h_top : ∀ t ∈ Icc t₁ t₂, Tendsto (fun x ↦ v x t * σ x t) atTop (𝓝 0))
    (hint_bulk : ∀ t ∈ Icc t₁ t₂,
      Integrable (fun x ↦ M.density x * (v x t) ^ 2 + (σ x t) ^ 2 / M.youngModulus x))
    (hbound_int : Integrable bound)
    (hbound : ∀ x ≠ x₀, ∀ s ∈ Tset,
      |M.density x * v x s * deriv (fun τ ↦ v x τ) s +
        σ x s * deriv (fun τ ↦ σ x τ) s / M.youngModulus x| ≤ bound x) :
    totalEnergy M I x₀ v σ t₂ = totalEnergy M I x₀ v σ t₁ := by
  have hd (t : ℝ) (ht : t ∈ Icc t₁ t₂) : HasDerivAt (totalEnergy M I x₀ v σ) 0 t :=
    (hasDerivAt_totalEnergy_of_unmodulated_at hw (hT.mem_nhds (hsub ht)) (hj t ht)
      (hC0 t ht) (hM0 t ht) (hσ_mean t ht) (hv_mean t ht) (fun x ↦ hF0 x t ht) hρ hE
      (h_bot t ht) (h_top t ht) (hint_bulk t ht) hbound_int hbound).congr_deriv
      (by rw [hQC0 t ht, hQM0 t ht]; ring)
  exact le_antisymm
    (totalEnergy_antitone_of_unmodulated hT hsub ht₁₂ hw hj hC0 hM0 hσ_mean hv_mean
      hF0 hρ hE h_bot h_top hint_bulk hbound_int hbound)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₁ t₂)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
      ⟨le_rfl, ht₁₂⟩ ⟨ht₁₂, le_rfl⟩ ht₁₂)

private theorem hasDerivAt_totalEnergy_sinusoidal_wavePacket (ε : ℝ) (hε : |ε| < 1)
    (habs0 : |(0 : ℝ)| < 1) :
    let M := homogeneousMedium 1 1 zero_lt_one zero_lt_one
    let I := sinusoidalInterfaceModulation 1 1 0 0 ε ε 0 0 1
      zero_le_one zero_le_one le_rfl le_rfl hε hε habs0 habs0
    ∃ v σ : ℝ → ℝ → ℝ,
      IsWaveFieldOff M 0 (fun _ _ ↦ 0) v σ ∧
      (∀ t : ℝ, HasModulatedJumpAt I 0 v σ t) ∧
      (∀ t : ℝ, ∃ R : ℝ, ∀ x, R ≤ |x| → v x t = 0 ∧ σ x t = 0) ∧
      HasDerivAt (totalEnergy M I 0 v σ) (-ε) 0 := by
  intro M I
  let ψ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hψ_smooth : ContDiff ℝ (2 : ℕ∞) ψ := ψ.contDiff
  have hψ_d1 := (contDiff_succ_iff_deriv (n := (1 : ℕ∞))).mp hψ_smooth
  have hψ_diff : Differentiable ℝ ψ := hψ_d1.1
  have hdψ_diff : Differentiable ℝ (deriv ψ) := hψ_d1.2.2.differentiable (by decide)
  let C : ℝ → ℝ := fun s ↦ 1 + ε * Real.sin s
  let d : ℝ → ℝ := fun s ↦ -(ε * Real.cos s * ψ s + C s * deriv ψ s) / 2
  let f : ℝ → ℝ := fun s ↦ ψ s - d s
  let g : ℝ → ℝ := fun s ↦ ψ s + d s
  have hC_deriv (s : ℝ) : HasDerivAt C (ε * Real.cos s) s :=
    ((Real.hasDerivAt_sin s).const_mul ε).const_add 1
  have hC_diff : Differentiable ℝ C := fun s ↦ (hC_deriv s).differentiableAt
  have hd_diff : Differentiable ℝ d :=
    ((((Real.differentiable_cos.const_mul ε).mul hψ_diff).add (hC_diff.mul hdψ_diff)).neg).div_const
      2
  have hf_diff : Differentiable ℝ f := hψ_diff.sub hd_diff
  have hg_diff : Differentiable ℝ g := hψ_diff.add hd_diff
  let v (x s : ℝ) : ℝ := if x < 0 then f (s - x) else g (s - x)
  let σ (x s : ℝ) : ℝ := -v x s
  have hv_s (x s : ℝ) :
      HasDerivAt (fun τ ↦ v x τ) (if x < 0 then deriv f (s - x) else deriv g (s - x)) s := by
    by_cases hx : x < 0
    · simpa [v, hx, Function.comp_def] using ((hf_diff (s - x)).hasDerivAt.comp s
        ((hasDerivAt_id s).sub_const x)).congr_deriv (by ring)
    · simpa [v, hx, Function.comp_def] using ((hg_diff (s - x)).hasDerivAt.comp s
        ((hasDerivAt_id s).sub_const x)).congr_deriv (by ring)
  have hv_x {x : ℝ} (hx : x ≠ 0) (s : ℝ) :
      HasDerivAt (fun y ↦ v y s) (if x < 0 then -deriv f (s - x) else -deriv g (s - x)) x := by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hbase : HasDerivAt (fun y ↦ f (s - y)) (-deriv f (s - x)) x := by
        simpa [Function.comp_def] using
          ((hf_diff (s - x)).hasDerivAt.comp x ((hasDerivAt_id x).const_sub s)).congr_deriv
            (mul_neg_one _)
      rw [show (if x < 0 then -deriv f (s - x) else -deriv g (s - x)) = -deriv f (s - x) from
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      refine hbase.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with y hy
      simp [v, hy.out]
    · have hbase : HasDerivAt (fun y ↦ g (s - y)) (-deriv g (s - x)) x := by
        simpa [Function.comp_def] using
          ((hg_diff (s - x)).hasDerivAt.comp x ((hasDerivAt_id x).const_sub s)).congr_deriv
            (mul_neg_one _)
      rw [show (if x < 0 then -deriv f (s - x) else -deriv g (s - x)) = -deriv g (s - x) from
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hgt)]
      refine hbase.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      simp [v, not_lt_of_gt hy.out]
  have hw_univ : IsWaveFieldOffOn M 0 univ (fun _ _ ↦ 0) v σ := by
    rw [isWaveFieldOffOn_def]; intro x hx s _
    have hσs : HasDerivAt (fun τ ↦ σ x τ)
        (-(if x < 0 then deriv f (s - x) else deriv g (s - x))) s := (hv_s x s).fun_neg
    have hσx : HasDerivAt (fun y ↦ σ y s)
        (-(if x < 0 then -deriv f (s - x) else -deriv g (s - x))) x := (hv_x hx s).fun_neg
    refine ⟨(hv_s x s).differentiableAt, hσx.differentiableAt, (hv_x hx s).differentiableAt,
      hσs.differentiableAt, ?_, ?_⟩
    · rw [(hv_s x s).deriv, hσx.deriv]; simp [M]; split_ifs <;> ring
    · rw [hσs.deriv, (hv_x hx s).deriv]; simp [M]; split_ifs <;> ring
  have htr (s : ℝ) : HasSideLimitsAt (fun x ↦ v x s) 0 ∧
      HasSideLimitsAt (fun x ↦ σ x s) 0 ∧
      rightLimit (fun x ↦ v x s) 0 = g s ∧
      leftLimit (fun x ↦ v x s) 0 = f s ∧
      rightLimit (fun x ↦ σ x s) 0 = -g s ∧
      leftLimit (fun x ↦ σ x s) 0 = -f s := by
    have hR : Tendsto (fun x ↦ g (s - x)) (𝓝[>] 0) (𝓝 (g s)) := by
      have hc : Continuous (fun x ↦ g (s - x)) := hg_diff.continuous.comp (by fun_prop)
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hL : Tendsto (fun x ↦ f (s - x)) (𝓝[<] 0) (𝓝 (f s)) := by
      have hc : Continuous (fun x ↦ f (s - x)) := hf_diff.continuous.comp (by fun_prop)
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hv_eq : (fun x ↦ v x s) = fun x ↦ if x < 0 then f (s - x) else g (s - x) := rfl
    have hσ_eq : (fun x ↦ σ x s) = fun x ↦ if x < 0 then -f (s - x) else -g (s - x) := by
      ext x; dsimp [σ, v]; split_ifs <;> rfl
    have hRσ : Tendsto (fun x ↦ -g (s - x)) (𝓝[>] 0) (𝓝 (-g s)) := hR.neg
    have hLσ : Tendsto (fun x ↦ -f (s - x)) (𝓝[<] 0) (𝓝 (-f s)) := hL.neg
    exact ⟨hv_eq ▸ hasSideLimitsAt_piecewise hR hL, hσ_eq ▸ hasSideLimitsAt_piecewise hRσ hLσ,
      hv_eq ▸ rightLimit_piecewise hR, hv_eq ▸ leftLimit_piecewise hL,
      hσ_eq ▸ rightLimit_piecewise hRσ, hσ_eq ▸ leftLimit_piecewise hLσ⟩
  have hmean_v (s : ℝ) : meanAt (fun x ↦ v x s) 0 = ψ s := by
    rw [meanAt_real_eq, (htr s).2.2.1, (htr s).2.2.2.1]; dsimp [f, g]; ring
  have hmean_σ (s : ℝ) : meanAt (fun x ↦ σ x s) 0 = -ψ s := by
    rw [meanAt_real_eq, (htr s).2.2.2.2.1, (htr s).2.2.2.2.2]; dsimp [f, g]; ring
  have hC_eq : I.compliance = C := funext fun s ↦ by simp [I, C]
  have hM_eq : I.inertia = C := funext fun s ↦ by simp [I, C]
  have hCψ (t : ℝ) : HasDerivAt (fun s ↦ C s * ψ s)
      (ε * Real.cos t * ψ t + C t * deriv ψ t) t :=
    (hC_deriv t).mul (hψ_diff t).hasDerivAt
  have hj_all (t : ℝ) : HasModulatedJumpAt I 0 v σ t := by
    have hCσ : HasDerivAt (fun s ↦ I.compliance s * meanAt (fun x ↦ σ x s) 0)
        (-(ε * Real.cos t * ψ t + C t * deriv ψ t)) t := by
      simpa [hC_eq, hmean_σ] using (hCψ t).fun_neg
    have hMv : HasDerivAt (fun s ↦ I.inertia s * meanAt (fun x ↦ v x s) 0)
        (ε * Real.cos t * ψ t + C t * deriv ψ t) t := by
      simpa [hM_eq, hmean_v] using hCψ t
    rw [hasModulatedJumpAt_def]
    refine ⟨(htr t).1, (htr t).2.1, hCσ.differentiableAt, hMv.differentiableAt, ?_, ?_⟩
    · rw [jumpAt_def, (htr t).2.2.1, (htr t).2.2.2.1, hCσ.deriv]
      simp [I, f, g, d]
    · rw [jumpAt_def, (htr t).2.2.2.2.1, (htr t).2.2.2.2.2, hMv.deriv]
      simp [I, f, g, d]; ring
  have hzero_gt2 : ∀ r : ℝ, 2 < |r| → f r = 0 ∧ g r = 0 := fun r hr ↦ by
    have hev : ψ =ᶠ[𝓝 r] 0 := by
      have hopen : IsOpen {y : ℝ | 2 < |y|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hr] with y hy
      exact ψ.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hy.le)
    have hψr : ψ r = 0 := hev.eq_of_nhds
    have hdψr : deriv ψ r = 0 :=
      (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev |>.deriv
    simp [f, g, d, hψr, hdψr]
  have hsupp_all (t : ℝ) : ∃ R : ℝ, ∀ x, R ≤ |x| → v x t = 0 ∧ σ x t = 0 :=
    ⟨|t| + 3, fun x hx ↦ by
      have hr : 2 < |t - x| := by
        have h1 := abs_sub_abs_le_abs_sub x t
        rw [abs_sub_comm] at h1
        linarith [abs_nonneg t]
      obtain ⟨hf0, hg0⟩ := hzero_gt2 (t - x) hr
      have hv0 : v x t = 0 := by dsimp [v]; split_ifs <;> assumption
      exact ⟨hv0, by simp [σ, hv0]⟩⟩
  have hsupp3 : ∀ x, 3 ≤ |x| → ∀ s ∈ Ioo (-1 : ℝ) 1, v x s = 0 ∧ σ x s = 0 := fun x hx s hs ↦ by
    have hr : 2 < |s - x| := by
      have h1 := abs_sub_abs_le_abs_sub x s
      rw [abs_sub_comm] at h1
      linarith [abs_lt.mpr hs]
    obtain ⟨hf0, hg0⟩ := hzero_gt2 (s - x) hr
    have hv0 : v x s = 0 := by dsimp [v]; split_ifs <;> assumption
    exact ⟨hv0, by simp [σ, hv0]⟩
  refine ⟨v, σ, (isWaveFieldOff_iff M 0 _ v σ).mpr hw_univ, hj_all, hsupp_all, ?_⟩
  obtain ⟨K1, hK1⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-4 : ℝ) 4)
    hf_diff.continuous.continuousOn
  obtain ⟨K2, hK2⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-4 : ℝ) 4)
    hg_diff.continuous.continuousOn
  have hd_cont_deriv : Continuous (deriv d) := by
    have hd_eq : deriv d = fun r ↦ -(((ε * -Real.sin r * ψ r + ε * Real.cos r * deriv ψ r) +
        (ε * Real.cos r * deriv ψ r + C r * deriv (deriv ψ) r)) / 2) := by
      ext r
      have hd1 : HasDerivAt (fun τ ↦ ε * Real.cos τ * ψ τ)
          (ε * (-Real.sin r) * ψ r + ε * Real.cos r * deriv ψ r) r :=
        ((Real.hasDerivAt_cos r).const_mul ε).mul (hψ_diff r).hasDerivAt
      have hd2 : HasDerivAt (fun τ ↦ C τ * deriv ψ τ)
          (ε * Real.cos r * deriv ψ r + C r * deriv (deriv ψ) r) r :=
        (hC_deriv r).mul (hdψ_diff r).hasDerivAt
      exact ((((hd1.add hd2).fun_neg).div_const 2).congr_deriv (by ring)).deriv
    rw [hd_eq]
    have hddψ : Continuous (deriv (deriv ψ)) :=
      ((contDiff_succ_iff_deriv (n := (0 : ℕ∞))).mp hψ_d1.2.2).2.2.continuous
    have hψc : Continuous ψ := hψ_diff.continuous
    have hdψc : Continuous (deriv ψ) := hdψ_diff.continuous
    have hCc : Continuous C := hC_diff.continuous
    exact (((((Real.continuous_sin.neg.const_mul ε).mul hψc).add
      ((Real.continuous_cos.const_mul ε).mul hdψc)).add
      (((Real.continuous_cos.const_mul ε).mul hdψc).add (hCc.mul hddψ))).div_const 2).neg
  have hderiv_f_cont : Continuous (deriv f) := by
    have hf_eq : deriv f = fun r ↦ deriv ψ r - deriv d r := funext fun r ↦
      ((hψ_diff r).hasDerivAt.sub (hd_diff r).hasDerivAt).deriv
    rw [hf_eq]; exact hdψ_diff.continuous.sub hd_cont_deriv
  have hderiv_g_cont : Continuous (deriv g) := by
    have hg_eq : deriv g = fun r ↦ deriv ψ r + deriv d r := funext fun r ↦
      ((hψ_diff r).hasDerivAt.add (hd_diff r).hasDerivAt).deriv
    rw [hg_eq]; exact hdψ_diff.continuous.add hd_cont_deriv
  obtain ⟨K4, hK4⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-4 : ℝ) 4)
    hderiv_f_cont.continuousOn
  obtain ⟨K5, hK5⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-4 : ℝ) 4)
    hderiv_g_cont.continuousOn
  let B : ℝ := max 1 (max (max K1 K2) (max K4 K5))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hfield_B : ∀ x ≠ 0, |x| < 3 → ∀ s ∈ Ioo (-1 : ℝ) 1,
      |v x s| ≤ B ∧ |σ x s| ≤ B ∧
        |deriv (fun τ ↦ v x τ) s| ≤ B ∧ |deriv (fun τ ↦ σ x τ) s| ≤ B := by
    intro x _ hlt3 s hs
    obtain ⟨hx1, hx2⟩ := abs_lt.mp hlt3
    have hmem : s - x ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hvB : |v x s| ≤ B := by
      dsimp [v]; split_ifs
      · exact (Real.norm_eq_abs _ ▸ hK1 _ hmem).trans
          ((le_max_left K1 K2).trans ((le_max_left _ _).trans (le_max_right _ _)))
      · exact (Real.norm_eq_abs _ ▸ hK2 _ hmem).trans
          ((le_max_right K1 K2).trans ((le_max_left _ _).trans (le_max_right _ _)))
    have hdvB : |deriv (fun τ ↦ v x τ) s| ≤ B := by
      rw [(hv_s x s).deriv]; split_ifs
      · exact (Real.norm_eq_abs _ ▸ hK4 _ hmem).trans
          ((le_max_left K4 K5).trans ((le_max_right _ _).trans (le_max_right _ _)))
      · exact (Real.norm_eq_abs _ ▸ hK5 _ hmem).trans
          ((le_max_right K4 K5).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hσB : |σ x s| ≤ B := by simpa [σ, abs_neg] using hvB
    have hdσB : |deriv (fun τ ↦ σ x τ) s| ≤ B := by
      rw [show (fun τ ↦ σ x τ) = fun τ ↦ -v x τ from rfl, deriv.fun_neg, abs_neg]; exact hdvB
    exact ⟨hvB, hσB, hdvB, hdσB⟩
  have hw_on : IsWaveFieldOffOn M 0 (Ioo (-1 : ℝ) 1) (fun _ _ ↦ 0) v σ := by
    rw [isWaveFieldOffOn_def] at hw_univ ⊢; exact fun x hx s _ ↦ hw_univ x hx s trivial
  have hconst1 : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) volume := aestronglyMeasurable_const
  have hψ0 : ψ 0 = 1 := ψ.one_of_mem_closedBall (by simp [ψ.rIn_pos.le])
  have hC0 : HasDerivAt I.compliance ε 0 := by
    simpa [hC_eq, Real.cos_zero] using hC_deriv 0
  have hM0 : HasDerivAt I.inertia ε 0 := by
    simpa [hM_eq, Real.cos_zero] using hC_deriv 0
  have hmean_v_diff : DifferentiableAt ℝ (fun s ↦ meanAt (fun x ↦ v x s) 0) 0 := by
    simp_rw [hmean_v]; exact hψ_diff 0
  have hmean_σ_diff : DifferentiableAt ℝ (fun s ↦ meanAt (fun x ↦ σ x s) 0) 0 := by
    simp_rw [hmean_σ]; exact (hψ_diff 0).neg
  exact (hasDerivAt_totalEnergy_of_compactSupport (R := 3) (B := B) hw_on
    (Ioo_mem_nhds (by norm_num) (by norm_num)) (hj_all 0)
    hC0.differentiableAt hM0.differentiableAt hmean_σ_diff hmean_v_diff
    ((show M.density = fun _ ↦ 1 by ext x; simp [M]) ▸ hconst1)
    ((show M.youngModulus = fun _ ↦ 1 by ext x; simp [M]) ▸ hconst1) aestronglyMeasurable_const
    hsupp3 (fun _ _ _ ↦ ⟨by simp [M]; linarith, by simp [M]; linarith⟩)
    (fun _ _ _ ↦ by simp; linarith) hfield_B).congr_deriv (by
      rw [externalPower_zero_left, hM0.deriv, hC0.deriv, hmean_v, hmean_σ, hψ0]
      simp [I]; ring)

/-- With zero body force (`F = 0`) and zero interface dissipation (`𝒬_C = 𝒬_M = 0`), sinusoidal
interface modulations (`ε = -3/4` vs `ε = 3/4`) produce compactly supported classical scattered
wave packets solving the bulk PDE globally and the modulated jump condition for all `t ∈ ℝ`, whose
total mechanical energy rate `(d/dt) ℰ_m(0)` is strictly positive in one case and strictly negative
in the other. -/
theorem exists_modulation_totalEnergy_deriv_pos_and_neg :
    let M := homogeneousMedium 1 1 zero_lt_one zero_lt_one
    let I_pos := sinusoidalInterfaceModulation 1 1 0 0 (-3 / 4) (-3 / 4) 0 0 1
      zero_le_one zero_le_one le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let I_neg := sinusoidalInterfaceModulation 1 1 0 0 (3 / 4) (3 / 4) 0 0 1
      zero_le_one zero_le_one le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ∃ v_pos σ_pos v_neg σ_neg : ℝ → ℝ → ℝ,
      IsWaveFieldOff M 0 (fun _ _ ↦ 0) v_pos σ_pos ∧
      (∀ t : ℝ, HasModulatedJumpAt I_pos 0 v_pos σ_pos t) ∧
      (∀ t : ℝ, ∃ R : ℝ, ∀ x, R ≤ |x| → v_pos x t = 0 ∧ σ_pos x t = 0) ∧
      DifferentiableAt ℝ (totalEnergy M I_pos 0 v_pos σ_pos) 0 ∧
      0 < deriv (totalEnergy M I_pos 0 v_pos σ_pos) 0 ∧
      IsWaveFieldOff M 0 (fun _ _ ↦ 0) v_neg σ_neg ∧
      (∀ t : ℝ, HasModulatedJumpAt I_neg 0 v_neg σ_neg t) ∧
      (∀ t : ℝ, ∃ R : ℝ, ∀ x, R ≤ |x| → v_neg x t = 0 ∧ σ_neg x t = 0) ∧
      DifferentiableAt ℝ (totalEnergy M I_neg 0 v_neg σ_neg) 0 ∧
      deriv (totalEnergy M I_neg 0 v_neg σ_neg) 0 < 0 := by
  intro M I_pos I_neg
  obtain ⟨v_pos, σ_pos, hw_pos, hj_pos, hsupp_pos, hd_pos⟩ :=
    hasDerivAt_totalEnergy_sinusoidal_wavePacket (-3 / 4) (by norm_num) (by norm_num)
  obtain ⟨v_neg, σ_neg, hw_neg, hj_neg, hsupp_neg, hd_neg⟩ :=
    hasDerivAt_totalEnergy_sinusoidal_wavePacket (3 / 4) (by norm_num) (by norm_num)
  exact ⟨v_pos, σ_pos, v_neg, σ_neg, hw_pos, hj_pos, hsupp_pos, hd_pos.differentiableAt,
    by rw [hd_pos.deriv]; norm_num, hw_neg, hj_neg, hsupp_neg, hd_neg.differentiableAt,
    by rw [hd_neg.deriv]; norm_num⟩

/-- Integrated displacement-jump identity when `𝒬_C = 0`: if `I.complianceDissip = 0` on `(t₀, t)`,
`s ↦ ⟦u(·, s)⟧_{x₀}` has time derivative `⟦v(·, s)⟧_{x₀}` on `(t₀, t)` and is continuous on
`[t₀, t]`, `s ↦ 𝒞(s) ⟪σ(·, s)⟫_{x₀}` is continuous on `[t₀, t]`, the modulated jump condition holds
on `(t₀, t)`, and `⟦u(·, t₀)⟧_{x₀} = 𝒞(t₀) ⟪σ(·, t₀)⟫_{x₀}`, then
`⟦u(·, t)⟧_{x₀} = 𝒞(t) ⟪σ(·, t)⟫_{x₀}`. -/
theorem displacement_jump_eq_compliance_mul_meanStress_of_zero_dissip
    {I : InterfaceModulation} {x₀ t₀ t : ℝ} {u v σ : ℝ → ℝ → ℝ} (ht₀ : t₀ ≤ t)
    (hQC : ∀ s ∈ Ioo t₀ t, I.complianceDissip s = 0)
    (hu_cont : ContinuousOn (fun s ↦ jumpAt (fun x ↦ u x s) x₀) (Icc t₀ t))
    (hσ_cont : ContinuousOn (fun s ↦ I.compliance s * meanAt (fun x ↦ σ x s) x₀) (Icc t₀ t))
    (hu_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt (fun τ ↦ jumpAt (fun x ↦ u x τ) x₀)
      (jumpAt (fun x ↦ v x s) x₀) s)
    (hjump : ∀ s ∈ Ioo t₀ t, HasModulatedJumpAt I x₀ v σ s)
    (hinit : jumpAt (fun x ↦ u x t₀) x₀ = I.compliance t₀ * meanAt (fun x ↦ σ x t₀) x₀) :
    jumpAt (fun x ↦ u x t) x₀ = I.compliance t * meanAt (fun x ↦ σ x t) x₀ := by
  let g : ℝ → ℝ := fun s ↦
    jumpAt (fun x ↦ u x s) x₀ - I.compliance s * meanAt (fun x ↦ σ x s) x₀
  have hgd : ∀ s ∈ interior (Icc t₀ t), HasDerivWithinAt g 0 (interior (Icc t₀ t)) s := by
    rw [interior_Icc]
    intro s hs
    obtain ⟨_, _, hdσ, _, hjv, _⟩ := (hasModulatedJumpAt_def I x₀ v σ s).mp (hjump s hs)
    have hd : HasDerivAt g (jumpAt (fun x ↦ v x s) x₀ -
        deriv (fun τ ↦ I.compliance τ * meanAt (fun x ↦ σ x τ) x₀) s) s :=
      (hu_deriv s hs).sub hdσ.hasDerivAt
    rw [hjv, hQC s hs, zero_mul, add_zero, sub_self] at hd
    exact hd.hasDerivWithinAt
  have hle : g t₀ ≤ g t := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t)
    (hu_cont.sub hσ_cont) hgd (fun _ _ ↦ le_rfl) ⟨le_rfl, ht₀⟩ ⟨ht₀, le_rfl⟩ ht₀
  have hge : g t ≤ g t₀ := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t)
    (hu_cont.sub hσ_cont) hgd (fun _ _ ↦ le_rfl) ⟨le_rfl, ht₀⟩ ⟨ht₀, le_rfl⟩ ht₀
  dsimp only [g] at hle hge
  linarith

end Papers.arxiv_2503_23129
