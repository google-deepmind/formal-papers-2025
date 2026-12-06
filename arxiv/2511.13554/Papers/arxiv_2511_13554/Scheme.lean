module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Elie Attal, Dimitri
   Sotnikov, "Efficient Simulation of Hawkes Processes using their Affine Volterra Structure",
   arXiv:2511.13554, https://arxiv.org/abs/2511.13554. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13554.SchemeBase

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Measurability

/-!
# Hawkes iVi Scheme: Moment Estimates, Martingales, and Volterra Representation

This module builds on `Papers.«arxiv-2511.13554».SchemeBase` to prove the three foundational
lemmas for the Hawkes iVi simulation scheme in `arXiv:2511.13554`:

1. `HawkesIviScheme.estimates_random_variables`, `HawkesIviScheme.condExp_Nhat_eq`, and
   `HawkesIviScheme.condExp_Zhat_sq_eq`: second-order moment estimates (`MemLp · 2 P`) for all
   steps `i < n` and conditional first/second-moment identities.
2. `HawkesIviScheme.martingale_schemeZ`, `HawkesIviScheme.martingale_schemeQuadVar_sub`, and
   `HawkesIviScheme.integral_schemeQuadVar_eq`: martingality of $Z^n = N^n - \Lambda^n$ and
   $[Z^n] - ((k_0^n)^2 + (1 - k_0^n)^2)\Lambda^n$ on $[0, T]$.
3. `HawkesIviScheme.schemeLambda_eq_volterra`: the measure-valued stochastic Volterra equation
   $\Lambda_t^n = G_0^n(t) + \int_{[0, t]} N_{t-s}^n\, K^n(ds)$.

## Main declarations

* `Papers.«arxiv-2511.13554».HawkesIviScheme.estimates_random_variables`,
  `Papers.«arxiv-2511.13554».HawkesIviScheme.condExp_Nhat_eq`,
  `Papers.«arxiv-2511.13554».HawkesIviScheme.condExp_Zhat_sq_eq`
* `Papers.«arxiv-2511.13554».HawkesIviScheme.martingale_schemeZ`,
  `Papers.«arxiv-2511.13554».HawkesIviScheme.martingale_schemeQuadVar_sub`,
  `Papers.«arxiv-2511.13554».HawkesIviScheme.integral_schemeQuadVar_eq`
* `Papers.«arxiv-2511.13554».HawkesIviScheme.schemeLambda_eq_volterra`

## Source correspondence

* Lemma 5.1 (Equation (5.1),
  Equation (5.2)): `HawkesIviScheme.estimates_random_variables`,
  `HawkesIviScheme.condExp_Nhat_eq`, `HawkesIviScheme.condExp_Zhat_sq_eq`.
* Lemma 5.2 (Equation (5.4)):
  `HawkesIviScheme.martingale_schemeZ`, `HawkesIviScheme.martingale_schemeQuadVar_sub`,
  `HawkesIviScheme.integral_schemeQuadVar_eq`.
* Lemma 5.3 (Equation (5.5)):
  `HawkesIviScheme.schemeLambda_eq_volterra`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2511_13554

namespace HawkesIviScheme

section Lemmas

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {g₀ K : ℝ → ℝ} {n : ℕ} (S : HawkesIviScheme P T g₀ K n)

/-! ### 1. Second-Order Moments (`lemma:estimates_random_variables`) -/

private lemma ae_nonneg_xi {i : ℕ} (hi : i < n) : ∀ᵐ ω ∂P, 0 ≤ S.ξ i ω := by
  let κ : Ω → Measure ℝ := fun ω ↦ igSchemeKernel (S.alpha i ω) (kernelWeight K T n 0)
  have hκ_meas : @Measurable Ω (Measure ℝ) (S.rawFiltration (gridPt T n i)) _ κ :=
    (measurable_igSchemeKernel_left _).comp (S.stronglyMeasurable_alpha_raw i).measurable
  have _ (ω : Ω) : IsProbabilityMeasure (κ ω) := isProbabilityMeasure_igSchemeKernel S.hk0
  have hind_m : Measurable (fun x : ℝ ↦ (Set.Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) :=
    measurable_const.indicator measurableSet_Iio
  have hset : (∫⁻ ω in Set.univ, (Set.Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (S.ξ i ω) ∂P) =
      ∫⁻ ω in Set.univ, κ ω (Set.Iio 0) ∂P := by
    have h := setLIntegral_comp_eq_of_condLaw (S.rawFiltration.le (gridPt T n i))
      (S.measurable_ξ i) hκ_meas (S.condLaw_xi i hi) hind_m .univ
    refine h.trans (setLIntegral_congr_fun MeasurableSet.univ fun ω _ ↦ ?_)
    exact lintegral_indicator_one measurableSet_Iio
  have hzero : ∫⁻ ω in Set.univ, κ ω (Set.Iio 0) ∂P = 0 := by
    refine lintegral_eq_zero_iff' ?_ |>.mpr (ae_of_all _ fun ω ↦ ?_)
    · exact ((Measure.measurable_coe measurableSet_Iio).comp
        (hκ_meas.mono (S.rawFiltration.le _) le_rfl)).aemeasurable
    · change κ ω (Set.Iio 0) = 0
      have hae := ae_nonneg_igSchemeKernel (S.alpha_nonneg hi ω) S.hk0 (k₀ := kernelWeight K T n 0)
      rw [ae_iff] at hae
      have hIio : Set.Iio (0 : ℝ) = {x : ℝ | ¬ 0 ≤ x} := by ext x; simp [not_le]
      rw [hIio, hae]
  rw [Measure.restrict_univ] at hset hzero
  rw [hzero] at hset
  have hnull : ∀ᵐ ω ∂P,
      (Set.Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (S.ξ i ω) = 0 :=
    (lintegral_eq_zero_iff (hind_m.comp (S.measurable_ξ i))).mp hset
  filter_upwards [hnull] with ω hω
  by_contra! hlt
  rw [Set.indicator_of_mem (Set.mem_Iio.mpr hlt)] at hω
  exact one_ne_zero hω

private lemma measurable_poissonKernel_step (i : ℕ) :
    @Measurable Ω (Measure ℕ)
      (S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance) _
      (fun ω ↦ poissonMeasure (S.ξ i ω).toNNReal) :=
  have hξ_sub : @Measurable Ω ℝ (S.rawFiltration (gridPt T n i) ⊔
      MeasurableSpace.comap (S.ξ i) inferInstance) _ (S.ξ i) :=
    (Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl
  TauCeti.Probability.measurable_poissonMeasure.comp (measurable_real_toNNReal.comp hξ_sub)

private lemma memLp_two_step {i : ℕ} (hi : i < n)
    (hprev : ∀ j < i, MemLp (fun ω ↦ (S.Nhat j ω : ℝ)) 2 P) :
    MemLp (S.alpha i) 2 P ∧ MemLp (S.ξ i) 2 P ∧
      MemLp (fun ω ↦ (S.Nhat i ω : ℝ)) 2 P ∧ MemLp (S.lamHat i) 2 P := by
  let k0 := kernelWeight K T n 0
  have hk0_nonneg : 0 ≤ k0 := kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn S.hn
  have hk0_lt : k0 < 1 := S.hk0
  have hα_L2 : MemLp (S.alpha i) 2 P := by
    have hsum : S.alpha i = (fun _ ↦ g0Weight g₀ T n i) +
        ∑ j ∈ Finset.range i, (fun ω ↦ kernelWeight K T n (i - j) * (S.Nhat j ω : ℝ)) := by
      ext ω; simp [alpha_def]
    rw [hsum]
    refine (memLp_const _).add (memLp_finsetSum' (ε' := ℝ) _ fun j hj ↦ ?_)
    exact (hprev j (Finset.mem_range.mp hj)).const_mul _
  have hα_L1 : Integrable (S.alpha i) P := hα_L2.integrable one_le_two
  have hα_sq : Integrable (fun ω ↦ S.alpha i ω ^ 2) P := hα_L2.integrable_sq
  let κξ : Ω → Measure ℝ := fun ω ↦ igSchemeKernel (S.alpha i ω) k0
  have hκξ_meas : @Measurable Ω (Measure ℝ) (S.rawFiltration (gridPt T n i)) _ κξ :=
    (measurable_igSchemeKernel_left k0).comp (S.stronglyMeasurable_alpha_raw i).measurable
  have _ (ω : Ω) : IsProbabilityMeasure (κξ ω) := isProbabilityMeasure_igSchemeKernel hk0_lt
  have hξ_sq_int : Integrable (fun ω ↦ S.ξ i ω ^ 2) P := by
    have hκ_int : Integrable (fun ω ↦ ∫ x, x ^ 2 ∂(κξ ω)) P := by
      have h_eq : (fun ω ↦ ∫ x, x ^ 2 ∂(κξ ω)) =
          fun ω ↦ k0 ^ 2 / (1 - k0) ^ 3 * S.alpha i ω + (S.alpha i ω / (1 - k0)) ^ 2 := by
        ext ω; exact integral_sq_igSchemeKernel (S.alpha_nonneg hi ω) hk0_nonneg hk0_lt
      rw [h_eq]
      refine (hα_L1.const_mul _).add ?_
      have h_sq_eq : (fun ω ↦ (S.alpha i ω / (1 - k0)) ^ 2) =
          fun ω ↦ (1 - k0)⁻¹ ^ 2 * S.alpha i ω ^ 2 := by
        ext ω; ring
      rw [h_sq_eq]
      exact hα_sq.const_mul _
    exact (integrable_comp_iff_of_condLaw_nonneg (S.rawFiltration.le (gridPt T n i))
      (S.measurable_ξ i) hκξ_meas (S.condLaw_xi i hi) (measurable_id.pow_const 2)
      (fun y ↦ sq_nonneg y) (fun ω ↦ (memLp_id_igSchemeKernel _ _ 2).integrable_sq)).mpr hκ_int
  have hξ_L2 : MemLp (S.ξ i) 2 P :=
    (memLp_two_iff_integrable_sq (S.measurable_ξ i).aestronglyMeasurable).mpr hξ_sq_int
  have hξ_L1 : Integrable (S.ξ i) P := hξ_L2.integrable one_le_two
  let κN : Ω → Measure ℕ := fun ω ↦ poissonMeasure (S.ξ i ω).toNNReal
  have hm_sub : S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance ≤ m :=
    sup_le (S.rawFiltration.le _) (S.measurable_ξ i).comap_le
  have hN_sq_int : Integrable (fun ω ↦ (S.Nhat i ω : ℝ) ^ 2) P := by
    have hκ_int : Integrable (fun ω ↦ ∫ m : ℕ, (m : ℝ) ^ 2 ∂(κN ω)) P := by
      have h_eq : (fun ω ↦ ∫ m : ℕ, (m : ℝ) ^ 2 ∂(κN ω)) =
          fun ω ↦ ((S.ξ i ω).toNNReal : ℝ) ^ 2 + (S.ξ i ω).toNNReal := by
        ext ω
        have h := TauCeti.Probability.integral_sq_map_cast_poissonMeasure (S.ξ i ω).toNNReal
        rwa [integral_map (by fun_prop) (by fun_prop)] at h
      rw [h_eq]
      have hm_toNN : Measurable fun ω ↦ ((S.ξ i ω).toNNReal : ℝ) :=
        NNReal.continuous_coe.measurable.comp (measurable_real_toNNReal.comp (S.measurable_ξ i))
      have htoNN_L1 : Integrable (fun ω ↦ ((S.ξ i ω).toNNReal : ℝ)) P := by
        refine hξ_L1.norm.mono' hm_toNN.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), coe_toNNReal']
        exact max_le (le_abs_self _) (abs_nonneg _)
      have htoNN_sq : Integrable (fun ω ↦ ((S.ξ i ω).toNNReal : ℝ) ^ 2) P := by
        refine hξ_sq_int.mono' (hm_toNN.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), coe_toNNReal']
        by_cases h0 : 0 ≤ S.ξ i ω
        · rw [max_eq_left h0]
        · rw [max_eq_right (not_le.mp h0).le]; nlinarith [sq_nonneg (S.ξ i ω)]
      exact htoNN_sq.add htoNN_L1
    have hκ_sq_int : ∀ ω, Integrable (fun m : ℕ ↦ (m : ℝ) ^ 2) (κN ω) := fun ω ↦ by
      have h :=
        (TauCeti.Probability.memLp_id_map_cast_poissonMeasure (S.ξ i ω).toNNReal 2).integrable_sq
      rwa [integrable_map_measure (by fun_prop) (by fun_prop)] at h
    exact (integrable_comp_iff_of_condLaw_nonneg hm_sub (S.measurable_Nhat i)
      (S.measurable_poissonKernel_step i) (S.condLaw_Nhat i hi)
      (by fun_prop : Measurable fun m : ℕ ↦ (m : ℝ) ^ 2)
      (fun m ↦ sq_nonneg (m : ℝ)) hκ_sq_int).mpr hκ_int
  have hN_L2 : MemLp (fun ω ↦ (S.Nhat i ω : ℝ)) 2 P :=
    (memLp_two_iff_integrable_sq
      ((measurable_from_top.comp (S.measurable_Nhat i)).aestronglyMeasurable)).mpr hN_sq_int
  have hlam_L2 : MemLp (S.lamHat i) 2 P := by
    have heq : S.lamHat i = S.alpha i + fun ω ↦ kernelWeight K T n 0 * (S.Nhat i ω : ℝ) := by
      ext ω; simp [lamHat_def]
    rw [heq]
    exact hα_L2.add (hN_L2.const_mul _)
  exact ⟨hα_L2, hξ_L2, hN_L2, hlam_L2⟩

/-- For every `i < n`, the scheme random variables `α_i^n`, `ξ_i^n`, `N̂_{i,i+1}^n`, and
`Λ̂_{i,i+1}^n` have finite second moments (`MemLp · 2 P`). -/
theorem estimates_random_variables {i : ℕ} (hi : i < n) :
    MemLp (S.alpha i) 2 P ∧ MemLp (S.ξ i) 2 P ∧
      MemLp (fun ω ↦ (S.Nhat i ω : ℝ)) 2 P ∧ MemLp (S.lamHat i) 2 P := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    exact S.memLp_two_step hi fun j hj ↦ (ih j hj (hj.trans hi)).2.2.1

/-- Finite second moment of `α_i^n` for `i < n`. -/
lemma memLp_alpha {i : ℕ} (hi : i < n) : MemLp (S.alpha i) 2 P :=
  (S.estimates_random_variables hi).1

/-- Finite second moment of `ξ_i^n` for `i < n`. -/
lemma memLp_xi {i : ℕ} (hi : i < n) : MemLp (S.ξ i) 2 P :=
  (S.estimates_random_variables hi).2.1

/-- Finite second moment of `N̂_{i,i+1}^n` for `i < n`. -/
lemma memLp_Nhat {i : ℕ} (hi : i < n) : MemLp (fun ω ↦ (S.Nhat i ω : ℝ)) 2 P :=
  (S.estimates_random_variables hi).2.2.1

/-- Finite second moment of `Λ̂_{i,i+1}^n` for `i < n`. -/
lemma memLp_lamHat {i : ℕ} (hi : i < n) : MemLp (S.lamHat i) 2 P :=
  (S.estimates_random_variables hi).2.2.2

private lemma condExp_xi_step {i : ℕ} (hi : i < n) :
    P[S.ξ i | S.rawFiltration (gridPt T n i)] =ᵐ[P]
      fun ω ↦ S.alpha i ω / (1 - kernelWeight K T n 0) := by
  let k0 := kernelWeight K T n 0
  let κξ : Ω → Measure ℝ := fun ω ↦ igSchemeKernel (S.alpha i ω) k0
  have hκξ_meas : @Measurable Ω (Measure ℝ) (S.rawFiltration (gridPt T n i)) _ κξ :=
    (measurable_igSchemeKernel_left k0).comp (S.stronglyMeasurable_alpha_raw i).measurable
  have _ (ω : Ω) : IsProbabilityMeasure (κξ ω) := isProbabilityMeasure_igSchemeKernel S.hk0
  have h1 := condExp_comp_ae_eq_of_condLaw (S.rawFiltration.le (gridPt T n i))
    (S.measurable_ξ i) hκξ_meas (S.condLaw_xi i hi) measurable_id
    (fun ω ↦ (memLp_id_igSchemeKernel _ _ 1).integrable le_rfl)
    ((S.memLp_xi hi).integrable one_le_two)
  filter_upwards [h1] with ω hω
  dsimp only [id_eq] at hω
  rw [hω]
  exact integral_id_igSchemeKernel S.hk0

private lemma condExp_xi_sq_step {i : ℕ} (hi : i < n) :
    P[fun ω ↦ S.ξ i ω ^ 2 | S.rawFiltration (gridPt T n i)] =ᵐ[P]
      fun ω ↦ kernelWeight K T n 0 ^ 2 / (1 - kernelWeight K T n 0) ^ 3 * S.alpha i ω +
        (S.alpha i ω / (1 - kernelWeight K T n 0)) ^ 2 := by
  let k0 := kernelWeight K T n 0
  have hk0_nonneg : 0 ≤ k0 := kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn S.hn
  let κξ : Ω → Measure ℝ := fun ω ↦ igSchemeKernel (S.alpha i ω) k0
  have hκξ_meas : @Measurable Ω (Measure ℝ) (S.rawFiltration (gridPt T n i)) _ κξ :=
    (measurable_igSchemeKernel_left k0).comp (S.stronglyMeasurable_alpha_raw i).measurable
  have _ (ω : Ω) : IsProbabilityMeasure (κξ ω) := isProbabilityMeasure_igSchemeKernel S.hk0
  have h1 := condExp_comp_ae_eq_of_condLaw (S.rawFiltration.le (gridPt T n i))
    (S.measurable_ξ i) hκξ_meas (S.condLaw_xi i hi) (measurable_id.pow_const 2)
    (fun ω ↦ (memLp_id_igSchemeKernel _ _ 2).integrable_sq)
    (S.memLp_xi hi).integrable_sq
  filter_upwards [h1] with ω hω
  dsimp only [id_eq] at hω
  rw [hω]
  exact integral_sq_igSchemeKernel (S.alpha_nonneg hi ω) hk0_nonneg S.hk0

private lemma condExp_Nhat_step {i : ℕ} (hi : i < n) :
    P[fun ω ↦ (S.Nhat i ω : ℝ) |
      S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance] =ᵐ[P]
      S.ξ i := by
  let κN : Ω → Measure ℕ := fun ω ↦ poissonMeasure (S.ξ i ω).toNNReal
  have hm_sub : S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance ≤ m :=
    sup_le (S.rawFiltration.le _) (S.measurable_ξ i).comap_le
  have hκ_int : ∀ ω, Integrable (fun m : ℕ ↦ (m : ℝ)) (κN ω) := fun ω ↦ by
    have h :=
      (TauCeti.Probability.memLp_id_map_cast_poissonMeasure (S.ξ i ω).toNNReal 1).integrable le_rfl
    rwa [integrable_map_measure (by fun_prop) (by fun_prop)] at h
  have h1 := condExp_comp_ae_eq_of_condLaw hm_sub (S.measurable_Nhat i)
    (S.measurable_poissonKernel_step i) (S.condLaw_Nhat i hi) measurable_from_top hκ_int
    ((S.memLp_Nhat hi).integrable one_le_two)
  filter_upwards [h1, S.ae_nonneg_xi hi] with ω hω h0
  rw [hω, TauCeti.Probability.integral_natCast_poissonMeasure, coe_toNNReal _ h0]

private lemma condExp_Nhat_sq_step {i : ℕ} (hi : i < n) :
    P[fun ω ↦ (S.Nhat i ω : ℝ) ^ 2 |
      S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance] =ᵐ[P]
      fun ω ↦ S.ξ i ω ^ 2 + S.ξ i ω := by
  let κN : Ω → Measure ℕ := fun ω ↦ poissonMeasure (S.ξ i ω).toNNReal
  have hm_sub : S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance ≤ m :=
    sup_le (S.rawFiltration.le _) (S.measurable_ξ i).comap_le
  have hκ_int : ∀ ω, Integrable (fun m : ℕ ↦ (m : ℝ) ^ 2) (κN ω) := fun ω ↦ by
    have h :=
      (TauCeti.Probability.memLp_id_map_cast_poissonMeasure (S.ξ i ω).toNNReal 2).integrable_sq
    rwa [integrable_map_measure (by fun_prop) (by fun_prop)] at h
  have h1 := condExp_comp_ae_eq_of_condLaw hm_sub (S.measurable_Nhat i)
    (S.measurable_poissonKernel_step i) (S.condLaw_Nhat i hi)
    (by fun_prop : Measurable fun m : ℕ ↦ (m : ℝ) ^ 2) hκ_int (S.memLp_Nhat hi).integrable_sq
  filter_upwards [h1, S.ae_nonneg_xi hi] with ω hω h0
  rw [hω]
  have h := TauCeti.Probability.integral_sq_map_cast_poissonMeasure (S.ξ i ω).toNNReal
  rw [integral_map (by fun_prop) (by fun_prop)] at h
  change ∫ (m : ℕ), (m : ℝ) ^ 2 ∂poissonMeasure (S.ξ i ω).toNNReal = _
  rw [h, coe_toNNReal _ h0]

private lemma condExp_Nhat_given_raw_i {i : ℕ} (hi : i < n) :
    P[fun ω ↦ (S.Nhat i ω : ℝ) | S.rawFiltration (gridPt T n i)] =ᵐ[P]
      fun ω ↦ S.alpha i ω / (1 - kernelWeight K T n 0) := by
  have hm_sup : S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance ≤ m :=
    sup_le (S.rawFiltration.le _) (S.measurable_ξ i).comap_le
  have htower := condExp_condExp_of_le (le_sup_left :
    S.rawFiltration (gridPt T n i) ≤
      S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance) hm_sup
    (f := fun ω ↦ (S.Nhat i ω : ℝ)) (μ := P)
  exact htower.symm.trans ((condExp_congr_ae (S.condExp_Nhat_step hi)).trans (S.condExp_xi_step hi))

/-- For all `j ≤ i < n`, `𝔼[N̂_{i,i+1}^n | ℱ_{t_j^n}^n] = 𝔼[Λ̂_{i,i+1}^n | ℱ_{t_j^n}^n]`
almost surely. -/
theorem condExp_Nhat_eq {j i : ℕ} (hji : j ≤ i) (hi : i < n) :
    P[fun ω ↦ (S.Nhat i ω : ℝ) | S.filtration (gridPt T n j)] =ᵐ[P]
      P[S.lamHat i | S.filtration (gridPt T n j)] := by
  have hN_raw : P[fun ω ↦ (S.Nhat i ω : ℝ) | S.rawFiltration (gridPt T n i)] =ᵐ[P]
      P[S.lamHat i | S.rawFiltration (gridPt T n i)] := by
    let k0 := kernelWeight K T n 0
    have h1k_ne : 1 - k0 ≠ 0 := (sub_pos.mpr S.hk0).ne'
    have hlam_eq : S.lamHat i = S.alpha i + fun ω ↦ k0 * (S.Nhat i ω : ℝ) := by
      ext ω; simp [lamHat_def, k0]
    have hα_int := (S.memLp_alpha hi).integrable one_le_two
    have hN_int := (S.memLp_Nhat hi).integrable one_le_two
    have hadd := condExp_add hα_int (hN_int.const_mul k0) (S.rawFiltration (gridPt T n i))
    have hsmul := condExp_smul (μ := P) k0 (fun ω ↦ (S.Nhat i ω : ℝ))
      (S.rawFiltration (gridPt T n i))
    have hα_cond : P[S.alpha i | S.rawFiltration (gridPt T n i)] = S.alpha i :=
      condExp_of_stronglyMeasurable (S.rawFiltration.le _) (S.stronglyMeasurable_alpha_raw i) hα_int
    filter_upwards [S.condExp_Nhat_given_raw_i hi, hadd, hsmul] with ω hN haddω hsmulω
    change P[fun ω' ↦ (S.Nhat i ω' : ℝ) | S.rawFiltration (gridPt T n i)] ω =
      P[S.lamHat i | S.rawFiltration (gridPt T n i)] ω
    rw [hlam_eq, haddω, Pi.add_apply, hα_cond]
    have hsmul_eq : P[fun x ↦ k0 * (S.Nhat i x : ℝ) | S.rawFiltration (gridPt T n i)] ω =
        k0 * P[fun ω' ↦ (S.Nhat i ω' : ℝ) | S.rawFiltration (gridPt T n i)] ω := by
      change P[k0 • (fun ω ↦ (S.Nhat i ω : ℝ)) | S.rawFiltration (gridPt T n i)] ω =
        (k0 • P[fun ω ↦ (S.Nhat i ω : ℝ) | S.rawFiltration (gridPt T n i)]) ω
      exact hsmulω
    rw [hsmul_eq, hN]
    change S.alpha i ω / (1 - k0) = S.alpha i ω + k0 * (S.alpha i ω / (1 - k0))
    field_simp
    ring
  have hle : S.rawFiltration (gridPt T n j) ≤ S.rawFiltration (gridPt T n i) :=
    S.rawFiltration.mono (gridPt_mono S.hT.le n hji)
  have hfilt_eq : P[fun ω ↦ (S.Nhat i ω : ℝ) | S.filtration (gridPt T n j)] =ᵐ[P]
      P[fun ω ↦ (S.Nhat i ω : ℝ) | S.rawFiltration (gridPt T n j)] :=
    S.condExp_filtration_ae_eq (gridPt T n j) _
  have hfilt_eq2 : P[S.lamHat i | S.filtration (gridPt T n j)] =ᵐ[P]
      P[S.lamHat i | S.rawFiltration (gridPt T n j)] :=
    S.condExp_filtration_ae_eq (gridPt T n j) _
  have ht1 := condExp_condExp_of_le hle (S.rawFiltration.le (gridPt T n i))
    (f := fun ω ↦ (S.Nhat i ω : ℝ)) (μ := P)
  have ht2 := condExp_condExp_of_le hle (S.rawFiltration.le (gridPt T n i))
    (f := S.lamHat i) (μ := P)
  exact hfilt_eq.trans (ht1.symm.trans ((condExp_congr_ae hN_raw).trans (ht2.trans hfilt_eq2.symm)))

private lemma condExp_Zhat_sq_given_joint {i : ℕ} (hi : i < n) :
    P[fun ω ↦ ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2 |
        S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance] =ᵐ[P]
      fun ω ↦ (1 - kernelWeight K T n 0) ^ 2 * (S.ξ i ω ^ 2 + S.ξ i ω) -
        2 * (1 - kernelWeight K T n 0) * (S.alpha i ω * S.ξ i ω) + S.alpha i ω ^ 2 := by
  let k0 := kernelWeight K T n 0
  have hm_i : S.rawFiltration (gridPt T n i) ≤ m := S.rawFiltration.le (gridPt T n i)
  have hG_i : S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance ≤ m :=
    sup_le hm_i (S.measurable_ξ i).comap_le
  have hα_L2 : MemLp (S.alpha i) 2 P := S.memLp_alpha hi
  have hN_L2 : MemLp (fun ω ↦ (S.Nhat i ω : ℝ)) 2 P := S.memLp_Nhat hi
  have hN_L1 : Integrable (fun ω ↦ (S.Nhat i ω : ℝ)) P := hN_L2.integrable one_le_two
  have hα_sq : Integrable (fun ω ↦ S.alpha i ω ^ 2) P := hα_L2.integrable_sq
  have hN_sq : Integrable (fun ω ↦ (S.Nhat i ω : ℝ) ^ 2) P := hN_L2.integrable_sq
  have hαN_int : Integrable (fun ω ↦ S.alpha i ω * (S.Nhat i ω : ℝ)) P :=
    hα_L2.integrable_mul hN_L2
  have hα_Gi : StronglyMeasurable[S.rawFiltration (gridPt T n i) ⊔
      MeasurableSpace.comap (S.ξ i) inferInstance] (S.alpha i) :=
    (S.stronglyMeasurable_alpha_raw i).mono le_sup_left
  have hα_sq_Gi : StronglyMeasurable[S.rawFiltration (gridPt T n i) ⊔
      MeasurableSpace.comap (S.ξ i) inferInstance] (fun ω ↦ S.alpha i ω ^ 2) :=
    hα_Gi.pow 2
  have hZ_eq : (fun ω ↦ ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2) =
      (fun ω ↦ (1 - k0) ^ 2 * (S.Nhat i ω : ℝ) ^ 2 -
        2 * (1 - k0) * (S.alpha i ω * (S.Nhat i ω : ℝ)) + S.alpha i ω ^ 2) := by
    ext ω; simp only [lamHat_def, k0]; ring
  rw [hZ_eq]
  have hadd1 : P[fun ω ↦ ((1 - k0) ^ 2 * (S.Nhat i ω : ℝ) ^ 2 -
        2 * (1 - k0) * (S.alpha i ω * (S.Nhat i ω : ℝ))) + S.alpha i ω ^ 2 |
      S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ (1 - k0) ^ 2 * (S.Nhat i ω' : ℝ) ^ 2 -
          2 * (1 - k0) * (S.alpha i ω' * (S.Nhat i ω' : ℝ)) |
        S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance] ω +
        P[fun ω' ↦ S.alpha i ω' ^ 2 |
          S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance] ω :=
    condExp_add ((hN_sq.const_mul ((1 - k0) ^ 2)).sub (hαN_int.const_mul (2 * (1 - k0))))
      hα_sq _
  have hsub1 : P[fun ω ↦ (1 - k0) ^ 2 * (S.Nhat i ω : ℝ) ^ 2 -
        2 * (1 - k0) * (S.alpha i ω * (S.Nhat i ω : ℝ)) |
      S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ (1 - k0) ^ 2 * (S.Nhat i ω' : ℝ) ^ 2 |
          S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance] ω -
        P[fun ω' ↦ 2 * (1 - k0) * (S.alpha i ω' * (S.Nhat i ω' : ℝ)) |
          S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance] ω :=
    condExp_sub (hN_sq.const_mul ((1 - k0) ^ 2)) (hαN_int.const_mul (2 * (1 - k0))) _
  have hs1 : P[fun ω ↦ (1 - k0) ^ 2 * (S.Nhat i ω : ℝ) ^ 2 |
      S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance] =ᵐ[P]
      fun ω ↦ (1 - k0) ^ 2 * P[fun ω' ↦ (S.Nhat i ω' : ℝ) ^ 2 |
        S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance] ω :=
    condExp_smul (μ := P) ((1 - k0) ^ 2) (fun ω ↦ (S.Nhat i ω : ℝ) ^ 2) _
  have hs2 : P[fun ω ↦ 2 * (1 - k0) * (S.alpha i ω * (S.Nhat i ω : ℝ)) |
      S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance] =ᵐ[P]
      fun ω ↦ 2 * (1 - k0) * P[fun ω' ↦ S.alpha i ω' * (S.Nhat i ω' : ℝ) |
        S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance] ω :=
    condExp_smul (μ := P) (2 * (1 - k0)) (fun ω ↦ S.alpha i ω * (S.Nhat i ω : ℝ)) _
  have hpull : P[fun ω ↦ S.alpha i ω * (S.Nhat i ω : ℝ) |
      S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance] =ᵐ[P]
      fun ω ↦ S.alpha i ω * P[fun ω' ↦ (S.Nhat i ω' : ℝ) |
        S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance] ω :=
    condExp_mul_of_stronglyMeasurable_left (m := S.rawFiltration (gridPt T n i) ⊔
      MeasurableSpace.comap (S.ξ i) inferInstance) hα_Gi hαN_int hN_L1
  have hα_sq_c : P[fun ω ↦ S.alpha i ω ^ 2 |
      S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance] =
      fun ω ↦ S.alpha i ω ^ 2 :=
    condExp_of_stronglyMeasurable hG_i hα_sq_Gi hα_sq
  filter_upwards [hadd1, hsub1, hs1, hs2, hpull, S.condExp_Nhat_sq_step hi,
    S.condExp_Nhat_step hi] with ω ha hb hc hd he hN2 hN1
  rw [ha, hb, hc, hd, he, hα_sq_c, hN2, hN1]

private lemma condExp_Zhat_sq_given_raw {i : ℕ} (hi : i < n) :
    P[fun ω ↦ ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2 | S.rawFiltration (gridPt T n i)] =ᵐ[P]
      fun ω ↦ (kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2) *
        P[S.lamHat i | S.rawFiltration (gridPt T n i)] ω := by
  let k0 := kernelWeight K T n 0
  have h1k_ne : 1 - k0 ≠ 0 := (sub_pos.mpr S.hk0).ne'
  have hm_i : S.rawFiltration (gridPt T n i) ≤ m := S.rawFiltration.le (gridPt T n i)
  have hG_i : S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance ≤ m :=
    sup_le hm_i (S.measurable_ξ i).comap_le
  have hα_L2 : MemLp (S.alpha i) 2 P := S.memLp_alpha hi
  have hξ_L2 : MemLp (S.ξ i) 2 P := S.memLp_xi hi
  have hξ_L1 : Integrable (S.ξ i) P := hξ_L2.integrable one_le_two
  have hα_sq : Integrable (fun ω ↦ S.alpha i ω ^ 2) P := hα_L2.integrable_sq
  have hξ_sq : Integrable (fun ω ↦ S.ξ i ω ^ 2) P := hξ_L2.integrable_sq
  have hαξ_int : Integrable (fun ω ↦ S.alpha i ω * S.ξ i ω) P :=
    hα_L2.integrable_mul hξ_L2
  have hα_sq_mi : StronglyMeasurable[S.rawFiltration (gridPt T n i)] (fun ω ↦ S.alpha i ω ^ 2) :=
    (S.stronglyMeasurable_alpha_raw i).pow 2
  have htower := condExp_condExp_of_le (le_sup_left :
    S.rawFiltration (gridPt T n i) ≤
      S.rawFiltration (gridPt T n i) ⊔ MeasurableSpace.comap (S.ξ i) inferInstance) hG_i
    (f := fun ω ↦ ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2) (μ := P)
  have h1 := htower.symm.trans (condExp_congr_ae (S.condExp_Zhat_sq_given_joint hi))
  have hadd1 : P[fun ω ↦ ((1 - k0) ^ 2 * (S.ξ i ω ^ 2 + S.ξ i ω) -
        2 * (1 - k0) * (S.alpha i ω * S.ξ i ω)) + S.alpha i ω ^ 2 |
      S.rawFiltration (gridPt T n i)] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ (1 - k0) ^ 2 * (S.ξ i ω' ^ 2 + S.ξ i ω') -
          2 * (1 - k0) * (S.alpha i ω' * S.ξ i ω') | S.rawFiltration (gridPt T n i)] ω +
        P[fun ω' ↦ S.alpha i ω' ^ 2 | S.rawFiltration (gridPt T n i)] ω :=
    condExp_add ((hξ_sq.add hξ_L1).const_mul ((1 - k0) ^ 2) |>.sub
      (hαξ_int.const_mul (2 * (1 - k0)))) hα_sq _
  have hsub1 : P[fun ω ↦ (1 - k0) ^ 2 * (S.ξ i ω ^ 2 + S.ξ i ω) -
        2 * (1 - k0) * (S.alpha i ω * S.ξ i ω) | S.rawFiltration (gridPt T n i)] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ (1 - k0) ^ 2 * (S.ξ i ω' ^ 2 + S.ξ i ω') |
          S.rawFiltration (gridPt T n i)] ω -
        P[fun ω' ↦ 2 * (1 - k0) * (S.alpha i ω' * S.ξ i ω') |
          S.rawFiltration (gridPt T n i)] ω :=
    condExp_sub ((hξ_sq.add hξ_L1).const_mul ((1 - k0) ^ 2))
      (hαξ_int.const_mul (2 * (1 - k0))) _
  have hs1 : P[fun ω ↦ (1 - k0) ^ 2 * (S.ξ i ω ^ 2 + S.ξ i ω) |
      S.rawFiltration (gridPt T n i)] =ᵐ[P]
      fun ω ↦ (1 - k0) ^ 2 * P[fun ω' ↦ S.ξ i ω' ^ 2 + S.ξ i ω' |
        S.rawFiltration (gridPt T n i)] ω :=
    condExp_smul (μ := P) ((1 - k0) ^ 2) (fun ω ↦ S.ξ i ω ^ 2 + S.ξ i ω) _
  have hadd_ξ : P[fun ω ↦ S.ξ i ω ^ 2 + S.ξ i ω | S.rawFiltration (gridPt T n i)] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ S.ξ i ω' ^ 2 | S.rawFiltration (gridPt T n i)] ω +
        P[S.ξ i | S.rawFiltration (gridPt T n i)] ω :=
    condExp_add hξ_sq hξ_L1 _
  have hs2 : P[fun ω ↦ 2 * (1 - k0) * (S.alpha i ω * S.ξ i ω) |
      S.rawFiltration (gridPt T n i)] =ᵐ[P]
      fun ω ↦ 2 * (1 - k0) * P[fun ω' ↦ S.alpha i ω' * S.ξ i ω' |
        S.rawFiltration (gridPt T n i)] ω :=
    condExp_smul (μ := P) (2 * (1 - k0)) (fun ω ↦ S.alpha i ω * S.ξ i ω) _
  have hpull : P[fun ω ↦ S.alpha i ω * S.ξ i ω | S.rawFiltration (gridPt T n i)] =ᵐ[P]
      fun ω ↦ S.alpha i ω * P[S.ξ i | S.rawFiltration (gridPt T n i)] ω :=
    condExp_mul_of_stronglyMeasurable_left (m := S.rawFiltration (gridPt T n i))
      (S.stronglyMeasurable_alpha_raw i) hαξ_int hξ_L1
  have hα_sq_c : P[fun ω ↦ S.alpha i ω ^ 2 | S.rawFiltration (gridPt T n i)] =
      fun ω ↦ S.alpha i ω ^ 2 :=
    condExp_of_stronglyMeasurable hm_i hα_sq_mi hα_sq
  have hN_lam := condExp_Nhat_eq S (le_refl i) hi
  have hfilt := S.condExp_filtration_ae_eq (gridPt T n i) (fun ω ↦ (S.Nhat i ω : ℝ))
  have hfilt2 := S.condExp_filtration_ae_eq (gridPt T n i) (S.lamHat i)
  filter_upwards [h1, hadd1, hsub1, hs1, hadd_ξ, hs2, hpull, S.condExp_xi_sq_step hi,
    S.condExp_xi_step hi, hN_lam, hfilt, hfilt2, S.condExp_Nhat_given_raw_i hi]
    with ω h1ω ha hb hc hd he hf hξ2 hξ1 hN1 hf1 hf2 hraw
  have hlam : P[S.lamHat i | S.rawFiltration (gridPt T n i)] ω = S.alpha i ω / (1 - k0) := by
    rw [← hf2, ← hN1, hf1, hraw]
  rw [h1ω, ha, hb, hc, hd, he, hf, hα_sq_c, hξ2, hξ1, hlam]
  change (1 - k0) ^ 2 * (k0 ^ 2 / (1 - k0) ^ 3 * S.alpha i ω +
      (S.alpha i ω / (1 - k0)) ^ 2 + S.alpha i ω / (1 - k0)) -
    2 * (1 - k0) * (S.alpha i ω * (S.alpha i ω / (1 - k0))) + S.alpha i ω ^ 2 =
    (k0 ^ 2 + (1 - k0) ^ 2) * (S.alpha i ω / (1 - k0))
  field_simp
  ring

/-- For all `j ≤ i < n`,
`𝔼[(N̂_{i,i+1}^n - Λ̂_{i,i+1}^n)^2 | ℱ_{t_j^n}^n] =`
`((k_0^n)^2 + (1 - k_0^n)^2) 𝔼[Λ̂_{i,i+1}^n | ℱ_{t_j^n}^n]` almost surely. -/
theorem condExp_Zhat_sq_eq {j i : ℕ} (hji : j ≤ i) (hi : i < n) :
    P[fun ω ↦ ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2 | S.filtration (gridPt T n j)] =ᵐ[P]
      fun ω ↦ (kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2) *
        P[S.lamHat i | S.filtration (gridPt T n j)] ω := by
  let c := kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2
  have hm_i : S.rawFiltration (gridPt T n i) ≤ m := S.rawFiltration.le (gridPt T n i)
  have hle : S.rawFiltration (gridPt T n j) ≤ S.rawFiltration (gridPt T n i) :=
    S.rawFiltration.mono (gridPt_mono S.hT.le n hji)
  have ht1 := condExp_condExp_of_le hle hm_i
    (f := fun ω ↦ ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2) (μ := P)
  have ht2 := condExp_condExp_of_le hle hm_i
    (f := fun ω ↦ c * S.lamHat i ω) (μ := P)
  have hf1 := S.condExp_filtration_ae_eq (gridPt T n j)
    (fun ω ↦ ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2)
  have hf2 := S.condExp_filtration_ae_eq (gridPt T n j) (S.lamHat i)
  have hcond_mi_lam : P[fun ω ↦ ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2 |
      S.rawFiltration (gridPt T n i)] =ᵐ[P]
      P[fun ω ↦ c * S.lamHat i ω | S.rawFiltration (gridPt T n i)] := by
    have hs := condExp_smul (μ := P) c (S.lamHat i) (S.rawFiltration (gridPt T n i))
    filter_upwards [S.condExp_Zhat_sq_given_raw hi, hs] with ω h1 h2
    rw [h1]
    exact h2.symm
  have hs_j : P[fun ω ↦ c * S.lamHat i ω | S.rawFiltration (gridPt T n j)] =ᵐ[P]
      fun ω ↦ c * P[S.lamHat i | S.rawFiltration (gridPt T n j)] ω :=
    condExp_smul (μ := P) c (S.lamHat i) (S.rawFiltration (gridPt T n j))
  filter_upwards [hf1, ht1, condExp_congr_ae hcond_mi_lam, ht2, hs_j, hf2]
    with ω h1 h2 h3 h4 h5 h6
  rw [h1, ← h2, h3, h4, h5, h6]

/-! ### 2. Martingale Properties -/

private lemma floor_le_n_of_le_T {T : ℝ} (hT : 0 < T) (n : ℕ) {t : ℝ} (ht : t ≤ T) :
    ⌊(n : ℝ) * t / T⌋₊ ≤ n := by
  by_cases ht0 : t ≤ 0
  · rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) ht0) hT.le)]
    exact Nat.zero_le n
  · refine Nat.floor_le_of_le ?_
    rw [div_le_iff₀ hT]
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)

/-- Square-integrability of `Λ_t^n` for `t ≤ T`. -/
lemma memLp_schemeLambda {t : ℝ} (ht : t ≤ T) : MemLp (S.schemeLambda t) 2 P := by
  have hle : ⌊(n : ℝ) * t / T⌋₊ ≤ n := floor_le_n_of_le_T S.hT n ht
  have heq : S.schemeLambda t =
      ∑ i ∈ Finset.range ⌊(n : ℝ) * t / T⌋₊, S.lamHat i := by
    ext ω; simp [schemeLambda_def]
  rw [heq]
  exact memLp_finsetSum' (ε' := ℝ) _ fun i hi ↦
    S.memLp_lamHat ((Finset.mem_range.mp hi).trans_le hle)

/-- Square-integrability of `N_t^n` for `t ≤ T`. -/
lemma memLp_schemeCount {t : ℝ} (ht : t ≤ T) : MemLp (S.schemeCount t) 2 P := by
  have hle : ⌊(n : ℝ) * t / T⌋₊ ≤ n := floor_le_n_of_le_T S.hT n ht
  have heq : S.schemeCount t =
      ∑ i ∈ Finset.range ⌊(n : ℝ) * t / T⌋₊, (fun ω ↦ (S.Nhat i ω : ℝ)) := by
    ext ω; simp [schemeCount_def]
  rw [heq]
  exact memLp_finsetSum' (ε' := ℝ) _ fun i hi ↦ S.memLp_Nhat ((Finset.mem_range.mp hi).trans_le hle)

/-- Square-integrability of `Z_t^n = N_t^n - Λ_t^n` for `t ≤ T`. -/
lemma memLp_schemeZ {t : ℝ} (ht : t ≤ T) : MemLp (S.schemeZ t) 2 P := by
  have heq : S.schemeZ t = S.schemeCount t - S.schemeLambda t := by
    ext ω; simp [schemeZ_def]
  rw [heq]
  exact (S.memLp_schemeCount ht).sub (S.memLp_schemeLambda ht)

/-- Integrability of `[Z^n]_t` for `t ≤ T`. -/
lemma integrable_schemeQuadVar {t : ℝ} (ht : t ≤ T) : Integrable (S.schemeQuadVar t) P := by
  have hle : ⌊(n : ℝ) * t / T⌋₊ ≤ n := floor_le_n_of_le_T S.hT n ht
  have heq : S.schemeQuadVar t =
      ∑ i ∈ Finset.range ⌊(n : ℝ) * t / T⌋₊,
        (fun ω ↦ ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2) := by
    ext ω; simp [schemeQuadVar_def]
  rw [heq]
  refine integrable_finsetSum' _ fun i hi ↦ ?_
  exact ((S.memLp_Nhat ((Finset.mem_range.mp hi).trans_le hle)).sub
    (S.memLp_lamHat ((Finset.mem_range.mp hi).trans_le hle))).integrable_sq

/-- `N^n` is strongly adapted to `ℱ^n`. -/
lemma stronglyAdapted_schemeCount :
    StronglyAdapted S.filtration S.schemeCount := by
  intro t
  have heq : S.schemeCount t =
      ∑ i ∈ Finset.range ⌊(n : ℝ) * t / T⌋₊, (fun ω ↦ (S.Nhat i ω : ℝ)) := by
    ext ω; simp [schemeCount_def]
  rw [heq]
  refine Finset.stronglyMeasurable_sum (m := S.filtration t) _ fun i hi ↦ ?_
  have hm := measurable_Nhat_rawSchemeFiltration S.Nhat S.measurable_Nhat S.hT n
    (Finset.mem_range.mp hi)
  have hle : S.rawFiltration t ≤ S.filtration t := S.rawFiltration_le_filtration t
  exact ((measurable_from_top.comp hm).mono hle le_rfl).stronglyMeasurable

/-- `Λ^n` is strongly adapted to `ℱ^n`. -/
lemma stronglyAdapted_schemeLambda :
    StronglyAdapted S.filtration S.schemeLambda := by
  intro t
  have heq : S.schemeLambda t = ∑ i ∈ Finset.range ⌊(n : ℝ) * t / T⌋₊, S.lamHat i := by
    ext ω; simp [schemeLambda_def]
  rw [heq]
  refine Finset.stronglyMeasurable_sum (m := S.filtration t) _ fun i hi ↦ ?_
  have hi_lt : i < ⌊(n : ℝ) * t / T⌋₊ := Finset.mem_range.mp hi
  have hgrid : gridPt T n i ≤ t := by
    by_cases ht0 : 0 ≤ t
    · exact (gridPt_le_iff_le_floor S.hT S.hn ht0 i).mpr hi_lt.le
    · have h0 : ⌊(n : ℝ) * t / T⌋₊ = 0 :=
        Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (not_le.mp ht0).le) S.hT.le)
      omega
  have hle_grid : S.rawFiltration (gridPt T n i) ≤ S.filtration t :=
    (S.rawFiltration.mono hgrid).trans (S.rawFiltration_le_filtration t)
  have hα := (S.stronglyMeasurable_alpha_raw i).mono hle_grid
  have hmN := measurable_Nhat_rawSchemeFiltration S.Nhat S.measurable_Nhat S.hT n hi_lt
  have hle_t : S.rawFiltration t ≤ S.filtration t := S.rawFiltration_le_filtration t
  have hN : StronglyMeasurable[S.filtration t] (fun ω ↦ (S.Nhat i ω : ℝ)) :=
    ((measurable_from_top.comp hmN).mono hle_t le_rfl).stronglyMeasurable
  have hlam : S.lamHat i = S.alpha i + fun ω ↦ kernelWeight K T n 0 * (S.Nhat i ω : ℝ) := by
    ext ω; simp [lamHat_def]
  rw [hlam]
  exact hα.add (stronglyMeasurable_const.mul hN)

/-- `Z^n = N^n - Λ^n` is strongly adapted to `ℱ^n`. -/
lemma stronglyAdapted_schemeZ : StronglyAdapted S.filtration S.schemeZ := by
  intro t
  have heq : S.schemeZ t = S.schemeCount t - S.schemeLambda t := by
    ext ω; simp [schemeZ_def]
  rw [heq]
  exact (S.stronglyAdapted_schemeCount t).sub (S.stronglyAdapted_schemeLambda t)

/-- `[Z^n]` is strongly adapted to `ℱ^n`. -/
lemma stronglyAdapted_schemeQuadVar : StronglyAdapted S.filtration S.schemeQuadVar := by
  intro t
  have heq : S.schemeQuadVar t =
      ∑ i ∈ Finset.range ⌊(n : ℝ) * t / T⌋₊,
        (fun ω ↦ ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2) := by
    ext ω; simp [schemeQuadVar_def]
  rw [heq]
  refine Finset.stronglyMeasurable_sum (m := S.filtration t) _ fun i hi ↦ ?_
  have hi_lt : i < ⌊(n : ℝ) * t / T⌋₊ := Finset.mem_range.mp hi
  have hgrid : gridPt T n i ≤ t := by
    by_cases ht0 : 0 ≤ t
    · exact (gridPt_le_iff_le_floor S.hT S.hn ht0 i).mpr hi_lt.le
    · have h0 : ⌊(n : ℝ) * t / T⌋₊ = 0 :=
        Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (not_le.mp ht0).le) S.hT.le)
      omega
  have hle_grid : S.rawFiltration (gridPt T n i) ≤ S.filtration t :=
    (S.rawFiltration.mono hgrid).trans (S.rawFiltration_le_filtration t)
  have hα := (S.stronglyMeasurable_alpha_raw i).mono hle_grid
  have hmN := measurable_Nhat_rawSchemeFiltration S.Nhat S.measurable_Nhat S.hT n hi_lt
  have hle_t : S.rawFiltration t ≤ S.filtration t := S.rawFiltration_le_filtration t
  have hN : StronglyMeasurable[S.filtration t] (fun ω ↦ (S.Nhat i ω : ℝ)) :=
    ((measurable_from_top.comp hmN).mono hle_t le_rfl).stronglyMeasurable
  have hlam : S.lamHat i = S.alpha i + fun ω ↦ kernelWeight K T n 0 * (S.Nhat i ω : ℝ) := by
    ext ω; simp [lamHat_def]
  have h_sub : StronglyMeasurable[S.filtration t] (fun ω ↦ (S.Nhat i ω : ℝ) - S.lamHat i ω) := by
    have heq' : (fun ω ↦ (S.Nhat i ω : ℝ) - S.lamHat i ω) =
        (fun ω ↦ (S.Nhat i ω : ℝ)) - S.lamHat i := rfl
    rw [heq', hlam]
    exact hN.sub (hα.add (stronglyMeasurable_const.mul hN))
  exact h_sub.pow 2

/-- `Z^n = N^n - Λ^n` is a square-integrable `ℱ^n`-martingale on `[0, T]`. -/
theorem martingale_schemeZ :
    Martingale (fun t : Icc (0 : ℝ) T ↦ S.schemeZ t.1)
      ⟨fun t ↦ S.filtration t.1, fun _ _ h ↦ S.filtration.mono h, fun t ↦ S.filtration.le t.1⟩ P ∧
      ∀ t ≤ T, MemLp (S.schemeZ t) 2 P := by
  refine ⟨⟨fun t ↦ S.stronglyAdapted_schemeZ t.1, fun s t hst ↦ ?_⟩, fun t ht ↦ S.memLp_schemeZ ht⟩
  let j := ⌊(n : ℝ) * s.1 / T⌋₊
  let i := ⌊(n : ℝ) * t.1 / T⌋₊
  have hji : j ≤ i := Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)) S.hT.le)
  have hi_le : i ≤ n := floor_le_n_of_le_T S.hT n t.2.2
  have h_inc : (fun ω ↦ S.schemeZ t.1 ω - S.schemeZ s.1 ω) =
      ∑ l ∈ Finset.Ico j i, (fun ω ↦ (S.Nhat l ω : ℝ) - S.lamHat l ω) := by
    ext ω
    simp only [schemeZ_def, schemeCount_def, schemeLambda_def, Finset.sum_apply]
    have hsplitN : ∑ l ∈ Finset.range i, (S.Nhat l ω : ℝ) =
        ∑ l ∈ Finset.range j, (S.Nhat l ω : ℝ) + ∑ l ∈ Finset.Ico j i, (S.Nhat l ω : ℝ) := by
      rw [← Finset.sum_range_add_sum_Ico _ hji]
    have hsplitL : ∑ l ∈ Finset.range i, S.lamHat l ω =
        ∑ l ∈ Finset.range j, S.lamHat l ω + ∑ l ∈ Finset.Ico j i, S.lamHat l ω := by
      rw [← Finset.sum_range_add_sum_Ico _ hji]
    change (∑ l ∈ Finset.range i, (S.Nhat l ω : ℝ) - ∑ l ∈ Finset.range i, S.lamHat l ω) -
      (∑ l ∈ Finset.range j, (S.Nhat l ω : ℝ) - ∑ l ∈ Finset.range j, S.lamHat l ω) =
      ∑ l ∈ Finset.Ico j i, ((S.Nhat l ω : ℝ) - S.lamHat l ω)
    rw [hsplitN, hsplitL, Finset.sum_sub_distrib]
    ring
  have hcond_zero : P[fun ω ↦ S.schemeZ t.1 ω - S.schemeZ s.1 ω | S.filtration s.1] =ᵐ[P] 0 := by
    rw [h_inc]
    have hsum_cond := condExp_finsetSum (μ := P) (s := Finset.Ico j i)
      (f := fun l ω ↦ (S.Nhat l ω : ℝ) - S.lamHat l ω)
      (fun l hl ↦
        ((S.memLp_Nhat ((Finset.mem_Ico.mp hl).2.trans_le hi_le)).integrable one_le_two).sub
          ((S.memLp_lamHat ((Finset.mem_Ico.mp hl).2.trans_le hi_le)).integrable one_le_two))
      (S.filtration s.1)
    have hterm : ∀ l ∈ Finset.Ico j i,
        P[fun ω ↦ (S.Nhat l ω : ℝ) - S.lamHat l ω | S.filtration s.1] =ᵐ[P] 0 := by
      intro l hl
      have hl_ge : j ≤ l := (Finset.mem_Ico.mp hl).1
      have hl_lt : l < n := (Finset.mem_Ico.mp hl).2.trans_le hi_le
      have hsub := condExp_sub
        ((S.memLp_Nhat hl_lt).integrable one_le_two)
        ((S.memLp_lamHat hl_lt).integrable one_le_two) (S.filtration s.1)
      rw [S.filtration_eq_gridPt s.1] at hsub ⊢
      filter_upwards [hsub, S.condExp_Nhat_eq hl_ge hl_lt] with ω hsubω hNω
      change P[(fun ω' ↦ (S.Nhat l ω' : ℝ)) - S.lamHat l | S.filtration (gridPt T n j)] ω = 0
      rw [hsubω, Pi.sub_apply, hNω, sub_self]
    refine hsum_cond.trans ?_
    have hae := (Filter.eventually_all_finset (Finset.Ico j i)).mpr hterm
    filter_upwards [hae] with ω hω
    rw [Finset.sum_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun l hl ↦ hω l hl
  have hZs_int : Integrable (S.schemeZ s.1) P := (S.memLp_schemeZ s.2.2).integrable one_le_two
  have hZt_int : Integrable (S.schemeZ t.1) P := (S.memLp_schemeZ t.2.2).integrable one_le_two
  have hsub := condExp_sub hZt_int hZs_int (S.filtration s.1)
  have hZs_meas := condExp_of_stronglyMeasurable (S.filtration.le s.1)
    (S.stronglyAdapted_schemeZ s.1) hZs_int
  filter_upwards [hcond_zero, hsub] with ω hz hs
  have hs_eq : (P[fun ω' ↦ S.schemeZ t.1 ω' - S.schemeZ s.1 ω' | S.filtration s.1]) ω =
      (P[S.schemeZ t.1 | S.filtration s.1] - P[S.schemeZ s.1 | S.filtration s.1]) ω := hs
  rw [hz, Pi.zero_apply, Pi.sub_apply, hZs_meas] at hs_eq
  linarith

/-- `[Z^n] - ((k_0^n)^2 + (1 - k_0^n)^2) Λ^n` is an `ℱ^n`-martingale on `[0, T]`. -/
theorem martingale_schemeQuadVar_sub :
    Martingale
      (fun t : Icc (0 : ℝ) T ↦
        fun ω ↦ S.schemeQuadVar t.1 ω -
          (kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2) * S.schemeLambda t.1 ω)
      ⟨fun t ↦ S.filtration t.1, fun _ _ h ↦ S.filtration.mono h,
        fun t ↦ S.filtration.le t.1⟩ P := by
  let c := kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2
  refine ⟨fun t ↦ (S.stronglyAdapted_schemeQuadVar t.1).sub
    (stronglyMeasurable_const.mul (S.stronglyAdapted_schemeLambda t.1)), fun s t hst ↦ ?_⟩
  let j := ⌊(n : ℝ) * s.1 / T⌋₊
  let i := ⌊(n : ℝ) * t.1 / T⌋₊
  have hji : j ≤ i := Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)) S.hT.le)
  have hi_le : i ≤ n := floor_le_n_of_le_T S.hT n t.2.2
  let M : ℝ → Ω → ℝ := fun u ω ↦ S.schemeQuadVar u ω - c * S.schemeLambda u ω
  have h_inc : (fun ω ↦ M t.1 ω - M s.1 ω) =
      ∑ l ∈ Finset.Ico j i,
        (fun ω ↦ ((S.Nhat l ω : ℝ) - S.lamHat l ω) ^ 2 - c * S.lamHat l ω) := by
    ext ω
    simp only [M, schemeQuadVar_def, schemeLambda_def, Finset.sum_apply]
    have hsplitQ : ∑ l ∈ Finset.range i, ((S.Nhat l ω : ℝ) - S.lamHat l ω) ^ 2 =
        ∑ l ∈ Finset.range j, ((S.Nhat l ω : ℝ) - S.lamHat l ω) ^ 2 +
        ∑ l ∈ Finset.Ico j i, ((S.Nhat l ω : ℝ) - S.lamHat l ω) ^ 2 := by
      rw [← Finset.sum_range_add_sum_Ico _ hji]
    have hsplitL : ∑ l ∈ Finset.range i, S.lamHat l ω =
        ∑ l ∈ Finset.range j, S.lamHat l ω + ∑ l ∈ Finset.Ico j i, S.lamHat l ω := by
      rw [← Finset.sum_range_add_sum_Ico _ hji]
    change (∑ l ∈ Finset.range i, ((S.Nhat l ω : ℝ) - S.lamHat l ω) ^ 2 -
        c * ∑ l ∈ Finset.range i, S.lamHat l ω) -
      (∑ l ∈ Finset.range j, ((S.Nhat l ω : ℝ) - S.lamHat l ω) ^ 2 -
        c * ∑ l ∈ Finset.range j, S.lamHat l ω) =
      ∑ l ∈ Finset.Ico j i, (((S.Nhat l ω : ℝ) - S.lamHat l ω) ^ 2 - c * S.lamHat l ω)
    rw [hsplitQ, hsplitL, mul_add]
    simp only [Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  have hcond_zero : P[fun ω ↦ M t.1 ω - M s.1 ω | S.filtration s.1] =ᵐ[P] 0 := by
    rw [h_inc]
    have hint : ∀ l ∈ Finset.Ico j i,
        Integrable (fun ω ↦ ((S.Nhat l ω : ℝ) - S.lamHat l ω) ^ 2 - c * S.lamHat l ω) P := by
      intro l hl
      have hl_lt : l < n := (Finset.mem_Ico.mp hl).2.trans_le hi_le
      exact ((S.memLp_Nhat hl_lt).sub (S.memLp_lamHat hl_lt)).integrable_sq.sub
        (((S.memLp_lamHat hl_lt).integrable one_le_two).const_mul c)
    have hsum_cond := condExp_finsetSum (μ := P) (s := Finset.Ico j i) hint (S.filtration s.1)
    have hterm : ∀ l ∈ Finset.Ico j i,
        P[fun ω ↦ ((S.Nhat l ω : ℝ) - S.lamHat l ω) ^ 2 - c * S.lamHat l ω |
          S.filtration s.1] =ᵐ[P] 0 := by
      intro l hl
      have hl_ge : j ≤ l := (Finset.mem_Ico.mp hl).1
      have hl_lt : l < n := (Finset.mem_Ico.mp hl).2.trans_le hi_le
      have hZ_sq_int : Integrable (fun ω ↦ ((S.Nhat l ω : ℝ) - S.lamHat l ω) ^ 2) P :=
        ((S.memLp_Nhat hl_lt).sub (S.memLp_lamHat hl_lt)).integrable_sq
      have hlam_int : Integrable (S.lamHat l) P := (S.memLp_lamHat hl_lt).integrable one_le_two
      have hsub := condExp_sub hZ_sq_int (hlam_int.const_mul c) (S.filtration s.1)
      have hsm : P[fun x ↦ c * S.lamHat l x | S.filtration s.1] =ᵐ[P]
          fun ω ↦ c * P[S.lamHat l | S.filtration s.1] ω :=
        condExp_smul (μ := P) c (S.lamHat l) (S.filtration s.1)
      rw [S.filtration_eq_gridPt s.1] at hsub hsm ⊢
      filter_upwards [hsub, hsm, S.condExp_Zhat_sq_eq hl_ge hl_lt] with ω hsubω hsmω hZω
      change P[(fun ω' ↦ ((S.Nhat l ω' : ℝ) - S.lamHat l ω') ^ 2) -
          fun x ↦ c * S.lamHat l x | S.filtration (gridPt T n j)] ω = 0
      rw [hsubω, Pi.sub_apply, hZω, hsmω, sub_self]
    refine hsum_cond.trans ?_
    have hae := (Filter.eventually_all_finset (Finset.Ico j i)).mpr hterm
    filter_upwards [hae] with ω hω
    rw [Finset.sum_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun l hl ↦ hω l hl
  have hMs_int : Integrable (M s.1) P :=
    (S.integrable_schemeQuadVar s.2.2).sub
      (((S.memLp_schemeLambda s.2.2).integrable one_le_two).const_mul c)
  have hMt_int : Integrable (M t.1) P :=
    (S.integrable_schemeQuadVar t.2.2).sub
      (((S.memLp_schemeLambda t.2.2).integrable one_le_two).const_mul c)
  have hsub := condExp_sub hMt_int hMs_int (S.filtration s.1)
  have hMs_meas : P[M s.1 | S.filtration s.1] = M s.1 :=
    condExp_of_stronglyMeasurable (S.filtration.le s.1)
      ((S.stronglyAdapted_schemeQuadVar s.1).sub
        (stronglyMeasurable_const.mul (S.stronglyAdapted_schemeLambda s.1))) hMs_int
  filter_upwards [hcond_zero, hsub] with ω hz hs
  change P[M t.1 | S.filtration s.1] ω = M s.1 ω
  have hs_eq : P[fun ω' ↦ M t.1 ω' - M s.1 ω' | S.filtration s.1] ω =
      (P[M t.1 | S.filtration s.1] - P[M s.1 | S.filtration s.1]) ω := hs
  rw [hz, Pi.zero_apply, Pi.sub_apply, hMs_meas] at hs_eq
  linarith

/-- Expectation of the quadratic variation of `Z^n`: for all `t ∈ [0, T]`,
`𝔼[[Z^n]_t] = ((k_0^n)^2 + (1 - k_0^n)^2) 𝔼[Λ_t^n]`. -/
theorem integral_schemeQuadVar_eq {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ∫ ω, S.schemeQuadVar t ω ∂P =
      (kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2) *
        ∫ ω, S.schemeLambda t ω ∂P := by
  let c := kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2
  have hmg := S.martingale_schemeQuadVar_sub
  have hint := hmg.setIntegral_eq (i := ⟨0, le_rfl, S.hT.le⟩) (j := ⟨t, ht0, htT⟩) ht0
    (s := Set.univ) MeasurableSet.univ
  simp only [setIntegral_univ, schemeQuadVar_zero, schemeLambda_zero, mul_zero, sub_zero,
    integral_zero] at hint
  have hQ_int : Integrable (S.schemeQuadVar t) P := S.integrable_schemeQuadVar htT
  have hL_int : Integrable (fun ω ↦ c * S.schemeLambda t ω) P :=
    ((S.memLp_schemeLambda htT).integrable one_le_two).const_mul c
  rw [integral_sub hQ_int hL_int, integral_const_mul] at hint
  linarith

/-! ### 3. Measure-Valued Volterra Representation -/

/-- Measure-valued stochastic Volterra representation of the scheme integrated intensity: for all
`t ∈ [0, T]` and `ω`,
`Λ_t^n(ω) = ∫_0^{⌊nt/T⌋ T/n} g₀(s) ds + ∫_{[0,t]} N_{t-s}^n(ω) K^n(ds)`. -/
theorem schemeLambda_eq_volterra {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (ω : Ω) :
    S.schemeLambda t ω =
      (∫ s in (0 : ℝ)..gridPt T n ⌊(n : ℝ) * t / T⌋₊, g₀ s) +
        ∫ s in Icc 0 t, S.schemeCount (t - s) ω ∂(discreteKernelMeasure K T n) := by
  let i := ⌊(n : ℝ) * t / T⌋₊
  have hi_le : i ≤ n := floor_le_n_of_le_T S.hT n htT
  have hLambda_eq : S.schemeLambda t ω =
      (∑ j ∈ Finset.range i, g0Weight g₀ T n j) +
        ∑ j ∈ Finset.range i, ∑ l ∈ Finset.range (j + 1),
          kernelWeight K T n (j - l) * (S.Nhat l ω : ℝ) := by
    rw [schemeLambda_def]
    have hlam : ∀ j ∈ Finset.range i, S.lamHat j ω =
        g0Weight g₀ T n j + ∑ l ∈ Finset.range (j + 1),
          kernelWeight K T n (j - l) * (S.Nhat l ω : ℝ) := by
      intro j _
      rw [lamHat_def, alpha_def, Finset.sum_range_succ, Nat.sub_self]
      ring
    rw [Finset.sum_congr rfl hlam, Finset.sum_add_distrib]
  have hg0_eq : ∑ j ∈ Finset.range i, g0Weight g₀ T n j =
      ∫ s in (0 : ℝ)..gridPt T n i, g₀ s :=
    sum_g0Weight_eq_integral S.hT.le S.hg₀_int S.hn hi_le
  have hsum_swap :
      (∑ j ∈ Finset.range i, ∑ l ∈ Finset.range (j + 1),
        kernelWeight K T n (j - l) * (S.Nhat l ω : ℝ)) =
      ∑ m ∈ Finset.range i, kernelWeight K T n m * S.schemeCount (t - gridPt T n m) ω := by
    have h1 :
        (∑ j ∈ Finset.range i, ∑ l ∈ Finset.range (j + 1),
          kernelWeight K T n (j - l) * (S.Nhat l ω : ℝ)) =
        ∑ m ∈ Finset.range i, ∑ l ∈ Finset.range (i - m),
          kernelWeight K T n m * (S.Nhat l ω : ℝ) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij' (fun p _ ↦ ⟨p.1 - p.2, p.2⟩) (fun q _ ↦ ⟨q.1 + q.2, q.2⟩)
        (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
      · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
        omega
      · simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
        omega
      · rcases p with ⟨j, l⟩
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        exact Sigma.ext (by dsimp; omega) HEq.rfl
      · rcases q with ⟨m', l⟩
        exact Sigma.ext (Nat.add_sub_cancel m' l) HEq.rfl
      · rfl
    rw [h1]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← Finset.mul_sum, schemeCount_def]
    congr 2
    have hm_lt : m < i := Finset.mem_range.mp hm
    have hgrid_le : gridPt T n m ≤ t := (gridPt_le_iff_le_floor S.hT S.hn ht0 m).mpr hm_lt.le
    have hsub : (n : ℝ) * (t - gridPt T n m) / T = (n : ℝ) * t / T - (m : ℝ) := by
      rw [gridPt_def]
      field_simp [S.hT.ne', (Nat.cast_pos.mpr S.hn).ne']
    rw [hsub]
    have hfloor_sub : ⌊(n : ℝ) * t / T - (m : ℝ)⌋₊ = i - m := by
      rw [Nat.floor_sub_natCast]
    exact congrArg Finset.range hfloor_sub.symm
  have hint_eq :
      ∫ s in Icc 0 t, S.schemeCount (t - s) ω ∂(discreteKernelMeasure K T n) =
        ∑ m ∈ Finset.range i, kernelWeight K T n m * S.schemeCount (t - gridPt T n m) ω := by
    rw [setIntegral_Icc_discreteKernelMeasure S.hT.le S.hK_nonneg S.hn]
    have hfilt : (Finset.range n).filter (fun m ↦ gridPt T n m ≤ t) =
        Finset.range (min n (i + 1)) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff,
        gridPt_le_iff_le_floor S.hT S.hn ht0]
      omega
    rw [hfilt]
    rcases lt_or_ge i n with hi_lt | hi_ge
    · have hmin : min n (i + 1) = i + 1 := min_eq_right hi_lt
      rw [hmin, Finset.sum_range_succ]
      have hfloor0 : ⌊(n : ℝ) * (t - gridPt T n i) / T⌋₊ = 0 := by
        have hlt1 : (n : ℝ) * (t - gridPt T n i) / T < 1 := by
          rw [gridPt_def]
          have h_eq : (n : ℝ) * (t - (i : ℝ) * T / (n : ℝ)) / T = (n : ℝ) * t / T - (i : ℝ) := by
            field_simp [S.hT.ne', (Nat.cast_pos.mpr S.hn).ne']
          rw [h_eq]
          have hlt_floor : (n : ℝ) * t / T < (i : ℝ) + 1 := Nat.lt_floor_add_one _
          linarith
        exact Nat.floor_eq_zero.mpr hlt1
      have hcnt0 : S.schemeCount (t - gridPt T n i) ω = 0 := by
        simp [schemeCount_def, hfloor0]
      rw [hcnt0, mul_zero, add_zero]
    · have hi_eq : i = n := le_antisymm hi_le hi_ge
      have hmin : min n (i + 1) = n := min_eq_left (by omega)
      rw [hmin, hi_eq]
  rw [hLambda_eq, hg0_eq, hsum_swap, hint_eq]

end Lemmas

end HawkesIviScheme

end Papers.arxiv_2511_13554
