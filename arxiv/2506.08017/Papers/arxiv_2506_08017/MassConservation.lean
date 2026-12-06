module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kimura, Hisanori Miyata, "Mass
   conservation and gelation for the Smoluchowski coagulation equation: a generalized moment
   approach", arXiv:2506.08017, https://arxiv.org/abs/2506.08017. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08017.MassFlux

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Criteria for Mass Conservation for the Smoluchowski Coagulation Equation

This module formalizes Section 5 of Kimura and Miyata (`arXiv:2506.08017v2`): nonnegativity of
the comparison kernels $K_1^b, K_2^b$ defined in `Defs.lean`, the exponential-in-time bound on
generalized moments $M^b(t) \le L(t)$ (Lemma 5.1), the vanishing of the mass flux $J[u](r, t)$ and
its time integral $\int_0^t J[u](r, s)\,ds$ as $r \to \infty$ (Lemma 5.2), the general mass
conservation theorem $M_1(t) = M_1(0)$ under `(A1)` and `(A2)` (Theorem 5.3), the
Islam--Kimura--Miyata kernel criterion (Proposition 5.4, including a single-instance
counterexample showing the need for a positive linear margin $\delta(x + y)$ in `(A1)`),
mass conservation for homogeneous kernels $K(x, y) = x^\alpha y^\beta + x^\beta y^\alpha$ with
$0 \le \alpha \le \beta \le 1$ and $\alpha + \beta \le 1$ (Proposition 5.5), and a joint
non-vacuity witness using the self-similar exponential solution.

## Main declarations

* `Papers.«arxiv-2506.08017».k1Kernel_nonneg` and
  `Papers.«arxiv-2506.08017».k2Kernel_nonneg`: nonnegativity of the comparison kernels $K_1^b$
  and $K_2^b$ for nonnegative weights $b$.
* `Papers.«arxiv-2506.08017».genMoment_le_exp_bound`: Lemma 5.1 (`\label{Sahidul-Kimura-Lem1}`).
* `Papers.«arxiv-2506.08017».massFlux_tendsto_zero_of_A1_A2` and
  `Papers.«arxiv-2506.08017».integral_massFlux_tendsto_zero_of_A1_A2`:
  Lemma 5.2 (`\label{Sahidul-Kimura-Lem2}`).
* `Papers.«arxiv-2506.08017».mass_conservation_of_A1_A2` and
  `Papers.«arxiv-2506.08017».mass_conservation_of_A1_A2_of_init`: Theorem 5.3 (`\label{mainth1}`).
* `Papers.«arxiv-2506.08017».ikm_kernel_not_A1_counterexample`,
  `Papers.«arxiv-2506.08017».ikm_kernel_satisfies_A1_A2_of_margin`,
  `Papers.«arxiv-2506.08017».ikm_kernel_satisfies_A1_A2_of_superadditive`,
  `Papers.«arxiv-2506.08017».cubicWeight_satisfies_A1_A2`,
  `Papers.«arxiv-2506.08017».cubicDisplayedKernel_satisfies_A1_A2`, and
  `Papers.«arxiv-2506.08017».expWeight_satisfies_A1_A2`: Proposition 5.4 and examples.
* `Papers.«arxiv-2506.08017».homogeneous_kernel_satisfies_A1_A2` and
  `Papers.«arxiv-2506.08017».homogeneous_kernel_mass_conservation`:
  Proposition 5.5 (`\label{hk-prop}`).
* `Papers.«arxiv-2506.08017».expSolution_mass_conservation_witness`: joint non-vacuity witness.

## Source correspondence

* Lemma `\ref{Sahidul-Kimura-Lem1}` (`Kimura-Miyata-SCE-v2.tex`, lines 714--763):
  `genMoment_le_exp_bound`.
* Lemma `\ref{Sahidul-Kimura-Lem2}` (`Kimura-Miyata-SCE-v2.tex`, lines 764--808):
  `massFlux_tendsto_zero_of_A1_A2`, `integral_massFlux_tendsto_zero_of_A1_A2`.
* Theorem `\ref{mainth1}` (`Kimura-Miyata-SCE-v2.tex`, lines 810--828):
  `mass_conservation_of_A1_A2`, `mass_conservation_of_A1_A2_of_init`.
* Proposition 5.4 (`Kimura-Miyata-SCE-v2.tex`, lines 831--846):
  `ikm_kernel_not_A1_counterexample`, `ikm_kernel_satisfies_A1_A2_of_margin`,
  `ikm_kernel_satisfies_A1_A2_of_superadditive`, `cubicWeight_satisfies_A1_A2`,
  `cubicDisplayedKernel_satisfies_A1_A2`, `expWeight_satisfies_A1_A2`.
* Proposition `\ref{hk-prop}` (`Kimura-Miyata-SCE-v2.tex`, lines 849--900):
  `homogeneous_kernel_satisfies_A1_A2`, `homogeneous_kernel_mass_conservation`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_08017

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval

section ComparisonKernels

theorem k1Kernel_nonneg {b : ℝ → ℝ} (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ K1Kernel b x y :=
  mul_nonneg (by linarith [hb_nonneg x hx]) (by linarith [hb_nonneg y hy])

theorem k2Kernel_nonneg {b : ℝ → ℝ} (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ K2Kernel b x y :=
  add_nonneg (mul_nonneg (by linarith [hb_nonneg y hy]) (by linarith))
    (mul_nonneg (by linarith [hb_nonneg x hx]) (by linarith))

end ComparisonKernels

section GeneralizedMomentBound

private theorem slice_aestronglyMeasurable_Ioi {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {T : ℝ} (hu : IsWeakSolution K u₀ T u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    AEStronglyMeasurable (fun x ↦ u x t) (volume.restrict (Ioi (0 : ℝ))) := by
  have hunion : (⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ) + 1)) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hx, by linarith⟩
  rw [← hunion]
  refine aestronglyMeasurable_iUnion_iff.mpr fun n ↦ ?_
  exact (hu.u_locInt_t t ht ((n : ℝ) + 1) (by positivity)).aestronglyMeasurable

private theorem integrableOn_weight_mul_of_lt_top {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {T : ℝ} (hu : IsWeakSolution K u₀ T u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hu_nn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x t)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hlt : genMomentENNReal u b t < ⊤) :
    IntegrableOn (fun x ↦ b x * u x t) (Ioi (0 : ℝ)) := by
  have hu_meas := (slice_aestronglyMeasurable_Ioi hu ht).aemeasurable
  have hb_meas : AEMeasurable b (volume.restrict (Ioi (0 : ℝ))) :=
    (hb.mono Ioi_subset_Ici_self).aemeasurable measurableSet_Ioi
  have hnn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ b x * u x t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nn] with x hx hux
    exact mul_nonneg (hb_nonneg x (mem_Ioi.mp hx).le) hux
  exact (genMomentENNReal_lt_top_iff (hb_meas.mul hu_meas) hnn).mp hlt

private theorem integrableOn_mul_Ioc_of_continuousOn {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {T : ℝ} (hu : IsWeakSolution K u₀ T u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ici (0 : ℝ))) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun x ↦ f x * u x t) (Ioc 0 r) := by
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono (Icc_subset_Ici_self : Icc (0 : ℝ) r ⊆ Ici 0))
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioc 0 r)) :=
    (hf.mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioc
  exact (hu.u_locInt_t t ht r hr).bdd_mul (c := Mf) hf_meas
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hMf x (Ioc_subset_Icc_self hx))

private theorem truncGenMoment_le_genMoment {u : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {r t : ℝ}
    (hr : 0 ≤ r) (hint : IntegrableOn (fun x ↦ b x * u x t) (Ioi (0 : ℝ)))
    (hnn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ b x * u x t) :
    truncGenMoment u b r t ≤ genMoment u b t := by
  rw [truncGenMoment_eq_setIntegral hr, genMoment_def]
  exact setIntegral_mono_set hint hnn Ioc_subset_Ioi_self.eventuallySubset

private theorem init_moments_nonneg {u : ℝ → ℝ → ℝ}
    (hu0_nn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x 0)
    {b : ℝ → ℝ} (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x) :
    0 ≤ moment u 0 0 ∧ 0 ≤ moment u 1 0 ∧ 0 ≤ genMoment u b 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [moment_zero_order, genMoment_def]
    exact integral_nonneg_of_ae (hu0_nn.mono fun x hx ↦ by simpa using hx)
  · rw [moment_one_order, genMoment_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu0_nn] with x hx hux
    exact mul_nonneg (mem_Ioi.mp hx).le hux
  · rw [genMoment_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu0_nn] with x hx hux
    exact mul_nonneg (hb_nonneg x (mem_Ioi.mp hx).le) hux

private theorem exp_gronwall_bound {m D : ℝ → ℝ} {T t p q M₀ : ℝ}
    (hT : 0 < T) (ht : t ∈ Icc (0 : ℝ) T) (hp : 0 ≤ p) (hq : 0 ≤ q) (hm0 : m 0 ≤ M₀)
    (hD_int : IntervalIntegrable D volume 0 T)
    (h_sub : ∀ s ∈ Icc (0 : ℝ) T, m s - m 0 = ∫ τ in (0 : ℝ)..s, D τ)
    (h_deriv : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), HasDerivAt m (D s) s)
    (h_ode : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), D s ≤ p * m s + q) :
    m t ≤ (M₀ + (if p = 0 then q * t else q / p)) * Real.exp (p * t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp only [mul_zero, Real.exp_zero, mul_one]
    split_ifs with hp0
    · linarith
    · have hqp : 0 ≤ q / p := div_nonneg hq hp; linarith
  let I : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, D τ
  have hI_ac : AbsolutelyContinuousOnInterval I 0 t :=
    (hD_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (uIcc_of_le hT.le ▸ ht))).absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) left_mem_uIcc
  have he_deriv : ∀ s : ℝ,
      HasDerivAt (fun x : ℝ ↦ Real.exp (-p * x)) (-p * Real.exp (-p * s)) s := fun s ↦ by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-p)).exp
  have he_eq : (fun s : ℝ ↦ Real.exp (-p * s)) =
      fun s : ℝ ↦ (1 : ℝ) + ∫ τ in (0 : ℝ)..s, (-p * Real.exp (-p * τ)) := by
    ext s
    have hftc_e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ he_deriv τ) (Continuous.intervalIntegrable (by fun_prop) 0 s)
    simp only [mul_zero, Real.exp_zero] at hftc_e; linarith
  have he_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (-p * s)) 0 t :=
    he_eq ▸ (LipschitzWith.const 1).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (Continuous.intervalIntegrable (by fun_prop) 0
        t |>.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)
  have hprod_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (-p * s) * I s) 0 t :=
    he_ac.mul hI_ac
  have hftc := hprod_ac.integral_deriv_eq_sub
  simp only [I, mul_zero, Real.exp_zero, intervalIntegral.integral_same, sub_zero] at hftc
  have hae_ioo : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) t),
      deriv (fun x : ℝ ↦ Real.exp (-p * x) * I x) s ≤ (q + p * m 0) * Real.exp (-p * s) := by
    have hsub_ioo : Ioo (0 : ℝ) t ⊆ Ioo (0 : ℝ) T := Ioo_subset_Ioo_right ht.2
    rw [ae_restrict_iff' measurableSet_Ioo] at h_deriv h_ode ⊢
    filter_upwards [h_deriv, h_ode] with s hd_m hode_s hs_mem
    have hs_T : s ∈ Ioo (0 : ℝ) T := hsub_ioo hs_mem
    have hd_I : HasDerivAt I (D s) s := by
      have hdiff := (hd_m hs_T).sub (hasDerivAt_const s (m 0))
      rw [sub_zero] at hdiff
      refine hdiff.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs_T.1 hs_T.2] with x hx
      exact (h_sub x (Ioo_subset_Icc_self hx)).symm
    have hd_prod : HasDerivAt (fun x : ℝ ↦ Real.exp (-p * x) * I x)
        ((-p * Real.exp (-p * s)) * I s + Real.exp (-p * s) * D s) s :=
      (he_deriv s).mul hd_I
    rw [hd_prod.deriv]
    have hIs_eq : I s = m s - m 0 := (h_sub s (Ioo_subset_Icc_self hs_T)).symm
    have hlin : D s - p * (m s - m 0) ≤ q + p * m 0 := by linarith [hode_s hs_T]
    have hmul := mul_le_mul_of_nonneg_left hlin (Real.exp_pos (-p * s)).le
    rw [hIs_eq]; linarith
  have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ (q + p * m 0) * Real.exp (-p * s)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hmono : (∫ s in (0 : ℝ)..t, deriv (fun x : ℝ ↦ Real.exp (-p * x) * I x) s) ≤
      ∫ s in (0 : ℝ)..t, (q + p * m 0) * Real.exp (-p * s) := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    refine integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hprod_ac.intervalIntegrable_deriv)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hint_rhs) ?_
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [hftc] at hmono
  have hmt_eq : m t = m 0 + I t := by linarith [h_sub t ht]
  rcases eq_or_lt_of_le hp with hp0 | hp_pos
  · rw [← hp0] at hmono ⊢
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, ↓reduceIte, add_zero] at hmono ⊢
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    linarith
  · have hp_ne : p ≠ 0 := hp_pos.ne'
    have h_antideriv :
        (∫ s in (0 : ℝ)..t, (q + p * m 0) * Real.exp (-p * s)) =
          (q / p + m 0) * (1 - Real.exp (-p * t)) := by
      have hd_anti : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun x : ℝ ↦ -((q / p + m 0) * Real.exp (-p * x)))
            ((q + p * m 0) * Real.exp (-p * s)) s := fun s _ ↦ by
        convert ((he_deriv s).const_mul (q / p + m 0)).neg using 1; field_simp [hp_ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_anti hint_rhs]
      simp only [mul_zero, Real.exp_zero, mul_one]; ring
    rw [h_antideriv] at hmono
    have hqp_nn : 0 ≤ q / p := div_nonneg hq hp
    have hexp_bound : Real.exp (-p * t) * m t ≤ M₀ + q / p := by
      have hmt_mul : Real.exp (-p * t) * m t =
          Real.exp (-p * t) * m 0 + Real.exp (-p * t) * I t := by rw [hmt_eq]; ring
      dsimp only [I] at hmt_mul
      nlinarith [(Real.exp_pos (-p * t)).le]
    simp only [hp_ne, ↓reduceIte]
    have hmul := mul_le_mul_of_nonneg_right hexp_bound (Real.exp_pos (p * t)).le
    have hcancel : Real.exp (-p * t) * m t * Real.exp (p * t) = m t := by
      rw [mul_assoc, mul_comm (m t), ← mul_assoc, ← Real.exp_add]; simp
    linarith

private theorem weakSolution_moments_setup {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀) :
    (0 : ℝ) ∈ Icc (0 : ℝ) T ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x t) ∧
    momentENNReal u 0 0 < ⊤ ∧ momentENNReal u 1 0 < ⊤ ∧
    AntitoneOn (moment u 0) (Icc (0 : ℝ) T) ∧ AntitoneOn (moment u 1) (Icc (0 : ℝ) T) ∧
    AntitoneOn (momentENNReal u 0) (Icc (0 : ℝ) T) ∧
    AntitoneOn (momentENNReal u 1) (Icc (0 : ℝ) T) := by
  obtain ⟨hM0_lt, hM1_lt, _, _⟩ :=
    weakSolution_init_moments_finite_and_eq hT hu hu₀_nonneg hu₀_inL1
  exact ⟨left_mem_Icc.mpr hT.le, fun _ ht ↦ weakSolution_nonneg_at hT hu ht, hM0_lt, hM1_lt,
    moment_zero_antitoneOn hT hK hu hM0_lt, moment_one_antitoneOn hT hK hu hM1_lt,
    momentENNReal_zero_antitoneOn hT hK hu, momentENNReal_one_antitoneOn hT hK hu⟩

/-- **Lemma 5.1 (`\label{Sahidul-Kimura-Lem1}`)**: Under assumption `(A2)` and finite initial
moments $M_0(0), M_1(0), M^b(0) < \infty$, the generalized moment $M^b(t)$ remains finite on
$[0, T]$ and satisfies
$$M^b(t) \le \bigl(M^b(0) + M_0(0) + M_1(0)\bigr) e^{C_2 (M_0(0) + M_1(0)) t}.$$ -/
theorem genMoment_le_exp_bound {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    {C₂ : ℝ} (hA2 : SatisfiesA2 K b C₂)
    (hMb_lt : genMomentENNReal u b 0 < ⊤) :
    ∀ t ∈ Icc (0 : ℝ) T,
      genMomentENNReal u b t < ⊤ ∧
      genMoment u b t ≤
        (genMoment u b 0 + (moment u 0 0 + moment u 1 0)) *
          Real.exp (C₂ * (moment u 0 0 + moment u 1 0) * t) := by
  obtain ⟨h0_mem, hu_nonneg, hM0_lt, hM1_lt, hM0_anti, hM1_anti, hM0_enn_anti, hM1_enn_anti⟩ :=
    weakSolution_moments_setup hT hK hu hu₀_nonneg hu₀_inL1
  have hMb_int0 : IntegrableOn (fun x ↦ b x * u x 0) (Ioi (0 : ℝ)) :=
    integrableOn_weight_mul_of_lt_top hu h0_mem (hu_nonneg 0 h0_mem) hb hb_nonneg hMb_lt
  obtain ⟨hM0_nn, hM1_nn, hMb0_nn⟩ := init_moments_nonneg (hu_nonneg 0 h0_mem) hb_nonneg
  let μ₀ : ℝ := moment u 0 0 + moment u 1 0
  have hμ₀_nn : 0 ≤ μ₀ := add_nonneg hM0_nn hM1_nn
  have hm_le : ∀ (k : ℕ), momentENNReal u k 0 < ⊤ →
      AntitoneOn (moment u k) (Icc (0 : ℝ) T) →
      AntitoneOn (momentENNReal u k) (Icc (0 : ℝ) T) →
      ∀ r ≥ 0, ∀ s ∈ Icc (0 : ℝ) T, truncMoment u k r s ≤ moment u k 0 := by
    intro k hk_lt hk_anti hk_enn_anti r hr s hs
    have hlt : momentENNReal u k s < ⊤ := lt_of_le_of_lt (hk_enn_anti h0_mem hs hs.1) hk_lt
    have hint : IntegrableOn (fun x ↦ x ^ k * u x s) (Ioi (0 : ℝ)) :=
      integrableOn_weight_mul_of_lt_top hu hs (hu_nonneg s hs)
        (continuous_id.pow k).continuousOn (fun x hx ↦ pow_nonneg hx k)
        (momentENNReal_def u k s ▸ hlt)
    have hnn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ x ^ k * u x s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nonneg s hs] with x hx hux
      exact mul_nonneg (pow_nonneg (mem_Ioi.mp hx).le k) hux
    exact (truncMoment_def u k r s ▸ moment_def u k s ▸
      truncGenMoment_le_genMoment hr hint hnn).trans (hk_anti h0_mem hs hs.1)
  have hm0_le := hm_le 0 hM0_lt hM0_anti hM0_enn_anti
  have hm1_le := hm_le 1 hM1_lt hM1_anti hM1_enn_anti
  let p : ℝ := C₂ * μ₀
  let q : ℝ := C₂ * μ₀ ^ 2
  have hp_nn : 0 ≤ p := mul_nonneg hA2.1.le hμ₀_nn
  have hq_nn : 0 ≤ q := mul_nonneg hA2.1.le (sq_nonneg μ₀)
  have h_trunc_bound : ∀ r ≥ 0, ∀ t ∈ Icc (0 : ℝ) T,
      truncGenMoment u b r t ≤ (genMoment u b 0 + μ₀) * Real.exp (p * t) := by
    intro r hr t ht
    have hmb0_le : truncGenMoment u b r 0 ≤ genMoment u b 0 := by
      refine truncGenMoment_le_genMoment hr hMb_int0 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nonneg 0 h0_mem] with x hx hux
      exact mul_nonneg (hb_nonneg x (mem_Ioi.mp hx).le) hux
    have hderiv_le := truncGenMoment_hasDerivAt_le hT hK hu hb hb_nonneg hr
    have hderiv_raw := weakSolution_truncGenMoment_hasDerivAt hT hu hb hr
    have hint_bridge := weakSolution_coagOp_integrable_at_ae (r := r) hK hu hb
    have hae_ode : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T),
        (∫ x in (0 : ℝ)..r, b x * coagOp K u x s) ≤ p * truncGenMoment u b r s + q := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hderiv_le, hderiv_raw, hint_bridge]
        with s hs_mem ⟨d, hd_has, hd_le⟩ hraw ⟨hunn, _, _, _, _, _⟩
      have hs_icc : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hs_mem
      have hd_eq : (∫ x in (0 : ℝ)..r, b x * coagOp K u x s) = d := hraw.unique hd_has
      rw [hd_eq]
      have hu_int_r : IntegrableOn (fun x ↦ u x s) (Ioc 0 r) := hu.u_locInt_t s hs_icc r hr
      have hbu_int : IntegrableOn (fun x ↦ b x * u x s) (Ioc 0 r) :=
        integrableOn_mul_Ioc_of_continuousOn hu hs_icc hb hr
      have hxu_int : IntegrableOn (fun x ↦ x * u x s) (Ioc 0 r) :=
        integrableOn_mul_Ioc_of_continuousOn hu hs_icc continuousOn_id hr
      have hw1_int : IntegrableOn (fun x ↦ (b x + x + 1) * u x s) (Ioc 0 r) :=
        ((hbu_int.add hxu_int).add hu_int_r).congr_fun (fun _ _ ↦ by simp only [Pi.add_apply]; ring)
          measurableSet_Ioc
      have hw2_int : IntegrableOn (fun x ↦ (x + 1) * u x s) (Ioc 0 r) :=
        (hxu_int.add hu_int_r).congr_fun (fun _ _ ↦ by simp only [Pi.add_apply]; ring)
          measurableSet_Ioc
      have hK2_inner : ∀ x : ℝ, (∫ y in Ioc 0 r, C₂ * K2Kernel b x y * u x s * u y s) =
          C₂ * ((x + 1) * u x s) * (∫ y in Ioc 0 r, (b y + y + 1) * u y s) +
            C₂ * ((b x + x + 1) * u x s) * (∫ y in Ioc 0 r, (y + 1) * u y s) := by
        intro x
        have h1 : (∫ y in Ioc 0 r, C₂ * K2Kernel b x y * u x s * u y s) =
            ∫ y in Ioc 0 r,
              (C₂ * ((x + 1) * u x s) * ((b y + y + 1) * u y s) +
                C₂ * ((b x + x + 1) * u x s) * ((y + 1) * u y s)) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
          rw [k2Kernel_def]; ring
        rw [h1, integral_add (hw1_int.const_mul _) (hw2_int.const_mul _),
          integral_const_mul, integral_const_mul]
      have h_tri_step :
          (∫ x in (0 : ℝ)..r, ∫ y in (0 : ℝ)..(r - x),
            (b (x + y) - b x - b y) * K x y * u x s * u y s) ≤
          ∫ x in Ioc 0 r, ∫ y in Ioc 0 r, C₂ * K2Kernel b x y * u x s * u y s := by
        rw [intervalIntegral.integral_of_le hr]
        have hint_rhs_outer :
            IntegrableOn
              (fun x ↦ ∫ y in Ioc 0 r, C₂ * K2Kernel b x y * u x s * u y s) (Ioc 0 r) := by
          simp_rw [hK2_inner]
          exact ((hw2_int.const_mul C₂).mul_const _).add ((hw1_int.const_mul C₂).mul_const _)
        by_cases hint_lhs_outer :
            IntegrableOn (fun x ↦ ∫ y in (0 : ℝ)..(r - x),
              (b (x + y) - b x - b y) * K x y * u x s * u y s) (Ioc 0 r)
        · refine integral_mono_ae hint_lhs_outer hint_rhs_outer ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc,
            ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hunn] with x hx hux
          rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2)]
          have hsub_y : Ioc 0 (r - x) ⊆ Ioc 0 r := Ioc_subset_Ioc_right (by linarith [hx.1])
          have hint_y_rhs :
              IntegrableOn (fun y ↦ C₂ * K2Kernel b x y * u x s * u y s) (Ioc 0 r) := by
            refine IntegrableOn.congr_fun ((hw1_int.const_mul (C₂ * ((x + 1) * u x s))).add
              (hw2_int.const_mul (C₂ * ((b x + x + 1) * u x s)))) ?_ measurableSet_Ioc
            intro y _; simp only [Pi.add_apply]; rw [k2Kernel_def]; ring
          have hnn_y_rhs :
              ∀ᵐ y ∂volume.restrict (Ioc 0 r), 0 ≤ C₂ * K2Kernel b x y * u x s * u y s := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc,
              ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hunn] with y hy huy
            exact mul_nonneg (mul_nonneg (mul_nonneg hA2.1.le
              (k2Kernel_nonneg hb_nonneg hx.1.le hy.1.le)) hux) huy
          by_cases hint_y_lhs :
              IntegrableOn (fun y ↦ (b (x + y) - b x - b y) * K x y * u x s * u y s)
                (Ioc 0 (r - x))
          · calc (∫ y in Ioc 0 (r - x), (b (x + y) - b x - b y) * K x y * u x s * u y s)
                ≤ ∫ y in Ioc 0 (r - x), C₂ * K2Kernel b x y * u x s * u y s := by
                  refine integral_mono_ae hint_y_lhs (hint_y_rhs.mono_set hsub_y) ?_
                  filter_upwards [ae_restrict_mem measurableSet_Ioc,
                    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hunn] with y hy huy
                  have hA2_pt := hA2.2 x hx.1.le y hy.1.le
                  have hu_prod_nn : 0 ≤ u x s * u y s := mul_nonneg hux huy
                  calc (b (x + y) - b x - b y) * K x y * u x s * u y s
                      = ((b (x + y) - b x - b y) * K x y) * (u x s * u y s) := by ring
                    _ ≤ (C₂ * K2Kernel b x y) * (u x s * u y s) :=
                        mul_le_mul_of_nonneg_right hA2_pt hu_prod_nn
                    _ = C₂ * K2Kernel b x y * u x s * u y s := by ring
              _ ≤ ∫ y in Ioc 0 r, C₂ * K2Kernel b x y * u x s * u y s :=
                  setIntegral_mono_set hint_y_rhs hnn_y_rhs hsub_y.eventuallySubset
          · rw [integral_undef hint_y_lhs]
            exact integral_nonneg_of_ae hnn_y_rhs
        · rw [integral_undef hint_lhs_outer]
          refine integral_nonneg_of_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc,
            ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hunn] with x hx hux
          refine integral_nonneg_of_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc,
            ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hunn] with y hy huy
          exact mul_nonneg (mul_nonneg (mul_nonneg hA2.1.le
            (k2Kernel_nonneg hb_nonneg hx.1.le hy.1.le)) hux) huy
      have h_sq_eval :
          (∫ x in Ioc 0 r, ∫ y in Ioc 0 r, C₂ * K2Kernel b x y * u x s * u y s) =
          2 * C₂ * (truncGenMoment u b r s + truncMoment u 1 r s + truncMoment u 0 r s) *
            (truncMoment u 1 r s + truncMoment u 0 r s) := by
        have hw1_eq : (∫ x in Ioc 0 r, (b x + x + 1) * u x s) =
            truncGenMoment u b r s + truncMoment u 1 r s + truncMoment u 0 r s := by
          rw [truncGenMoment_eq_setIntegral hr, truncMoment_one_order,
            truncGenMoment_eq_setIntegral hr, truncMoment_zero_order,
            truncGenMoment_eq_setIntegral hr]
          have hadd1 : IntegrableOn (fun x ↦ b x * u x s + x * u x s) (Ioc 0 r) :=
            hbu_int.add hxu_int
          have hcongr : (∫ x in Ioc 0 r, (b x + x + 1) * u x s) =
              ∫ x in Ioc 0 r, ((b x * u x s + x * u x s) + 1 * u x s) :=
            setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by ring
          rw [hcongr, integral_add hadd1 (hu_int_r.const_mul 1), integral_add hbu_int hxu_int]
        have hw2_eq : (∫ x in Ioc 0 r, (x + 1) * u x s) =
            truncMoment u 1 r s + truncMoment u 0 r s := by
          rw [truncMoment_one_order, truncGenMoment_eq_setIntegral hr, truncMoment_zero_order,
            truncGenMoment_eq_setIntegral hr]
          have hcongr : (∫ x in Ioc 0 r, (x + 1) * u x s) =
              ∫ x in Ioc 0 r, (x * u x s + 1 * u x s) :=
            setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by ring
          rw [hcongr, integral_add hxu_int (hu_int_r.const_mul 1)]
        simp_rw [hK2_inner]
        rw [integral_add ((hw2_int.const_mul C₂).mul_const _)
          ((hw1_int.const_mul C₂).mul_const _), integral_mul_const, integral_mul_const,
          integral_const_mul, integral_const_mul, hw1_eq, hw2_eq]
        ring
      have hmb_nn : 0 ≤ truncGenMoment u b r s :=
        truncGenMoment_nonneg hr (fun x hx ↦ hb_nonneg x hx.1.le)
          (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hunn)
      have hm0_nn : 0 ≤ truncMoment u 0 r s := by
        rw [truncMoment_zero_order]
        exact truncGenMoment_nonneg hr (fun _ _ ↦ zero_le_one)
          (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hunn)
      have hm1_nn : 0 ≤ truncMoment u 1 r s := by
        rw [truncMoment_one_order]
        exact truncGenMoment_nonneg hr (fun x hx ↦ hx.1.le)
          (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hunn)
      have hm10_le : truncMoment u 1 r s + truncMoment u 0 r s ≤ μ₀ := by
        dsimp only [μ₀]; linarith [hm0_le r hr s hs_icc, hm1_le r hr s hs_icc]
      have hprod_le :
          (truncGenMoment u b r s + truncMoment u 1 r s + truncMoment u 0 r s) *
            (truncMoment u 1 r s + truncMoment u 0 r s) ≤
          (truncGenMoment u b r s + μ₀) * μ₀ := by nlinarith
      have h1 := mul_le_mul_of_nonneg_left hprod_le hA2.1.le
      have h2 : C₂ * ((truncGenMoment u b r s + μ₀) * μ₀) = p * truncGenMoment u b r s + q := by
        dsimp only [p, q]; ring
      linarith
    let D : ℝ → ℝ := fun s ↦ ∫ x in (0 : ℝ)..r, b x * coagOp K u x s
    have hD_int : IntervalIntegrable D volume 0 T := by
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp [D]
      · have hprod := weakSolution_truncGenMoment_integrable_prod hu hb (r := r)
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
        have hg_int : IntegrableOn D (Ioc 0 T) := by
          refine IntegrableOn.congr_fun (Integrable.integral_prod_right hprod) ?_ measurableSet_Ioc
          intro s _
          dsimp only [D]
          rw [intervalIntegral.integral_of_le hr]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hg_int
    have hgron := exp_gronwall_bound hT ht hp_nn hq_nn hmb0_le hD_int
      (fun s hs ↦ weakSolution_truncGenMoment_sub_eq_integral hT hu hb hr h0_mem hs)
      hderiv_raw hae_ode
    refine hgron.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    split_ifs with hp0
    · have hμ₀0 : μ₀ = 0 := (mul_eq_zero.mp hp0).resolve_left hA2.1.ne'
      have hq0 : q = 0 := by simp [q, hμ₀0]
      simp only [hq0, zero_mul, add_zero]
      exact le_add_of_nonneg_right hμ₀_nn
    · have hqp : q / p = μ₀ := by
        have hμ₀_ne : μ₀ ≠ 0 := fun h ↦ hp0 (by simp [p, h])
        dsimp only [p, q]
        field_simp [hA2.1.ne', hμ₀_ne]
      linarith
  intro t ht
  let L_t : ℝ :=
    (genMoment u b 0 + (moment u 0 0 + moment u 1 0)) *
      Real.exp (C₂ * (moment u 0 0 + moment u 1 0) * t)
  have hLt_nn : 0 ≤ L_t := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hnn_t : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ b x * u x t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nonneg t ht] with x hx hux
    exact mul_nonneg (hb_nonneg x (mem_Ioi.mp hx).le) hux
  have hlim_enn : Tendsto (fun r ↦ ENNReal.ofReal (truncGenMoment u b r t)) atTop
      (nhds (genMomentENNReal u b t)) :=
    tendsto_ofReal_truncGenMoment
      (fun _ hr ↦ integrableOn_mul_Ioc_of_continuousOn hu ht hb hr) hnn_t
  have hle_enn : genMomentENNReal u b t ≤ ENNReal.ofReal L_t := by
    refine le_of_tendsto hlim_enn ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact ENNReal.ofReal_le_ofReal (h_trunc_bound r hr t ht)
  have hfin : genMomentENNReal u b t < ⊤ := lt_of_le_of_lt hle_enn ENNReal.ofReal_lt_top
  refine ⟨hfin, ?_⟩
  have hint_t : IntegrableOn (fun x ↦ b x * u x t) (Ioi (0 : ℝ)) :=
    integrableOn_weight_mul_of_lt_top hu ht (hu_nonneg t ht) hb hb_nonneg hfin
  rw [genMoment_eq_toReal_genMomentENNReal hint_t hnn_t]
  change (genMomentENNReal u b t).toReal ≤ L_t
  rw [← ENNReal.toReal_ofReal hLt_nn]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn

end GeneralizedMomentBound

section MassConservationTheorem

private theorem slice_weight_integrable_and_bound {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsWeakSolution K u₀ T u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hu_nn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x t)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hM0_t_lt : momentENNReal u 0 t < ⊤) (hM1_t_lt : momentENNReal u 1 t < ⊤)
    (hMb_t_lt : genMomentENNReal u b t < ⊤) :
    IntegrableOn (fun x ↦ (b x + x + 1) * u x t) (Ioi (0 : ℝ)) ∧
    (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ (b x + x + 1) * u x t) ∧
    (∫ x in Ioi (0 : ℝ), (b x + x + 1) * u x t) =
      genMoment u b t + moment u 1 t + moment u 0 t := by
  have hbu_int : IntegrableOn (fun x ↦ b x * u x t) (Ioi (0 : ℝ)) :=
    integrableOn_weight_mul_of_lt_top hu ht hu_nn hb hb_nonneg hMb_t_lt
  have h1u_int : IntegrableOn (fun x ↦ (1 : ℝ) * u x t) (Ioi (0 : ℝ)) :=
    integrableOn_weight_mul_of_lt_top hu ht hu_nn continuousOn_const (fun _ _ ↦ zero_le_one)
      (momentENNReal_zero_order u t ▸ hM0_t_lt)
  have hxu_int : IntegrableOn (fun x ↦ x * u x t) (Ioi (0 : ℝ)) :=
    integrableOn_weight_mul_of_lt_top hu ht hu_nn continuousOn_id (fun _ hx ↦ hx)
      (momentENNReal_one_order u t ▸ hM1_t_lt)
  refine ⟨?_, ?_, ?_⟩
  · refine ((hbu_int.add hxu_int).add h1u_int).congr_fun ?_ measurableSet_Ioi
    intro x _
    simp only [Pi.add_apply]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nn] with x hx hux
    exact mul_nonneg (by linarith [hb_nonneg x (mem_Ioi.mp hx).le, mem_Ioi.mp hx]) hux
  · rw [genMoment_def, moment_one_order, genMoment_def, moment_zero_order, genMoment_def]
    calc ∫ x in Ioi (0 : ℝ), (b x + x + 1) * u x t
        = ∫ x in Ioi (0 : ℝ), ((b x * u x t + x * u x t) + 1 * u x t) :=
          setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
      _ = (∫ x in Ioi (0 : ℝ), (b x * u x t + x * u x t)) + ∫ x in Ioi (0 : ℝ), 1 * u x t :=
          integral_add (hbu_int.add hxu_int) h1u_int
      _ = (∫ x in Ioi (0 : ℝ), b x * u x t) + (∫ x in Ioi (0 : ℝ), x * u x t) +
            ∫ x in Ioi (0 : ℝ), 1 * u x t := by
          rw [integral_add hbu_int hxu_int]

/-- **Lemma 5.2 (`\label{Sahidul-Kimura-Lem2}`, pointwise flux bound and limit)**:
Under `(A1)`, `(A2)`, and finite initial moments $M_0(0), M_1(0), M^b(0) < \infty$, for all
$t \in [0, T]$ and every $r \ge 0$ the mass flux $J[u](r, t) < \infty$ is well-defined (with
a.e. inner and outer integrability on $(0, r]$) and satisfies
$$0 \le J[u](r, t) \le 2 C_1 (L(t) + \mu_0) \int_{r/2}^\infty (b(y) + y + 1) u(y, t)\,dy,$$
and hence $\lim_{r \to \infty} J[u](r, t) = 0$. -/
theorem massFlux_tendsto_zero_of_A1_A2 {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    {C₁ C₂ : ℝ} (hA1 : SatisfiesA1 K b C₁) (hA2 : SatisfiesA2 K b C₂)
    (hMb_lt : genMomentENNReal u b 0 < ⊤) :
    let μ₀ : ℝ := moment u 0 0 + moment u 1 0
    let L : ℝ → ℝ := fun t ↦ (genMoment u b 0 + μ₀) * Real.exp (C₂ * μ₀ * t)
    ∀ t ∈ Icc (0 : ℝ) T,
      (∀ r ≥ 0,
        (∀ᵐ y ∂volume.restrict (Ioc 0 r),
          IntegrableOn (fun z ↦ y * K y z * u y t * u z t) (Ioi (r - y))) ∧
        IntegrableOn (fun y ↦ ∫ z in Ioi (r - y), y * K y z * u y t * u z t) (Ioc 0 r) ∧
        0 ≤ massFlux K u r t ∧
        massFlux K u r t ≤ 2 * C₁ * (L t + μ₀) * ∫ y in Ioi (r / 2), (b y + y + 1) * u y t) ∧
      Tendsto (fun r ↦ massFlux K u r t) atTop (nhds 0) := by
  dsimp only
  let μ₀ : ℝ := moment u 0 0 + moment u 1 0
  let L : ℝ → ℝ := fun t ↦ (genMoment u b 0 + μ₀) * Real.exp (C₂ * μ₀ * t)
  obtain ⟨h0_mem, hu_nonneg, hM0_lt, hM1_lt, hM0_anti, hM1_anti, hM0_enn_anti, hM1_enn_anti⟩ :=
    weakSolution_moments_setup hT hK hu hu₀_nonneg hu₀_inL1
  have hlem1 := genMoment_le_exp_bound hT hK hu hu₀_nonneg hu₀_inL1 hb hb_nonneg hA2 hMb_lt
  have hK_meas_all : AEStronglyMeasurable (Function.uncurry K)
      (volume.restrict (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))) := by
    have hunion :
        (⋃ n : ℕ, Icc (0 : ℝ) ((n : ℝ) + 1) ×ˢ Icc (0 : ℝ) ((n : ℝ) + 1)) =
          Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by
      ext ⟨x, y⟩
      simp only [mem_iUnion, mem_prod, mem_Icc, mem_Ici]
      refine ⟨fun ⟨_, ⟨hx, _⟩, ⟨hy, _⟩⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (max x y)
      exact ⟨n, ⟨hx, by linarith [le_max_left x y]⟩, ⟨hy, by linarith [le_max_right x y]⟩⟩
    rw [← hunion]
    refine aestronglyMeasurable_iUnion_iff.mpr fun n ↦ ?_
    exact ((hK.locallyIntegrable.mono_set (prod_mono Icc_subset_Ici_self Icc_subset_Ici_self)
      ).integrableOn_isCompact (isCompact_Icc.prod isCompact_Icc)).aestronglyMeasurable
  intro t ht_icc
  have hunn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x t := hu_nonneg t ht_icc
  obtain ⟨hMb_t_lt, hMb_t_le⟩ := hlem1 t ht_icc
  have hM0_t_lt : momentENNReal u 0 t < ⊤ :=
    lt_of_le_of_lt (hM0_enn_anti h0_mem ht_icc ht_icc.1) hM0_lt
  have hM1_t_lt : momentENNReal u 1 t < ⊤ :=
    lt_of_le_of_lt (hM1_enn_anti h0_mem ht_icc ht_icc.1) hM1_lt
  let w : ℝ → ℝ := fun x ↦ (b x + x + 1) * u x t
  obtain ⟨hw_int, hw_nn, hw_int_val⟩ := slice_weight_integrable_and_bound hu ht_icc hunn
    hb hb_nonneg hM0_t_lt hM1_t_lt hMb_t_lt
  have hw_int_le : (∫ x in Ioi (0 : ℝ), w x) ≤ L t + μ₀ := by
    dsimp only [w] at *; rw [hw_int_val]; dsimp only [L, μ₀]
    linarith [hM0_anti h0_mem ht_icc ht_icc.1, hM1_anti h0_mem ht_icc ht_icc.1]
  have hw_int_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), w x := integral_nonneg_of_ae hw_nn
  let μprod : Measure (ℝ × ℝ) :=
    (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))
  have hp1 : ∀ᵐ p ∂μprod, p.1 ∈ Ioi (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hp2 : ∀ᵐ p ∂μprod, p.2 ∈ Ioi (0 : ℝ) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  have hu1 : ∀ᵐ p ∂μprod, 0 ≤ u p.1 t := Measure.quasiMeasurePreserving_fst.ae hunn
  have hu2 : ∀ᵐ p ∂μprod, 0 ≤ u p.2 t := Measure.quasiMeasurePreserving_snd.ae hunn
  have hH_int : Integrable (fun p : ℝ × ℝ ↦ C₁ * (w p.1 * w p.2)) μprod :=
    (hw_int.mul_prod hw_int).const_mul C₁
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) μprod := by
    dsimp only [μprod]
    rw [Measure.prod_restrict]
    exact hK_meas_all.mono_measure
      (Measure.restrict_mono (Set.prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self) le_rfl)
  have hu_meas := slice_aestronglyMeasurable_Ioi hu ht_icc
  have hkuu_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 * u p.1 t * u p.2 t) μprod :=
    (hK_meas.mul (hu_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mul
      (hu_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  let g : ℝ × ℝ → ℝ := fun p ↦ (p.1 + p.2) * K p.1 p.2 * u p.1 t * u p.2 t
  have hg_meas : AEStronglyMeasurable g μprod :=
    ((continuous_fst.add continuous_snd).aestronglyMeasurable.mul hkuu_meas).congr
      (ae_of_all _ fun p ↦ by dsimp [g]; ring)
  have hg_nn : ∀ᵐ p ∂μprod, 0 ≤ g p := by
    filter_upwards [hp1, hp2, hu1, hu2] with p h1 h2 h3 h4
    exact mul_nonneg (mul_nonneg (mul_nonneg (add_pos h1 h2).le
      (hK.nonneg p.1 h1.le p.2 h2.le)) h3) h4
  have hg_le_H : ∀ᵐ p ∂μprod, g p ≤ C₁ * (w p.1 * w p.2) := by
    filter_upwards [hp1, hp2, hu1, hu2] with p h1 h2 h3 h4
    calc g p = ((p.1 + p.2) * K p.1 p.2) * (u p.1 t * u p.2 t) := by dsimp [g]; ring
      _ ≤ (C₁ * K1Kernel b p.1 p.2) * (u p.1 t * u p.2 t) :=
          mul_le_mul_of_nonneg_right (hA1.2 p.1 h1.le p.2 h2.le) (mul_nonneg h3 h4)
      _ = C₁ * (w p.1 * w p.2) := by rw [k1Kernel_def]; dsimp only [w]; ring
  have hg_int : Integrable g μprod := by
    refine hH_int.mono' hg_meas ?_
    filter_upwards [hg_nn, hg_le_H] with p hgnn hle
    rwa [Real.norm_eq_abs, abs_of_nonneg hgnn]
  have h_bound : ∀ r ≥ 0,
      (∀ᵐ y ∂volume.restrict (Ioc 0 r),
        IntegrableOn (fun z ↦ y * K y z * u y t * u z t) (Ioi (r - y))) ∧
      IntegrableOn (fun y ↦ ∫ z in Ioi (r - y), y * K y z * u y t * u z t) (Ioc 0 r) ∧
      0 ≤ massFlux K u r t ∧
      massFlux K u r t ≤ 2 * C₁ * (L t + μ₀) * ∫ y in Ioi (r / 2), (b y + y + 1) * u y t := by
    intro r hr
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [massFlux_zero_of_nonpos le_rfl]
      refine ⟨by simp, by rw [Ioc_self]; exact integrableOn_empty, le_rfl, ?_⟩
      have htail_nn : 0 ≤ ∫ y in Ioi ((0 : ℝ) / 2), (b y + y + 1) * u y t :=
        integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset
          (Ioi_subset_Ioi (by norm_num)) hw_nn)
      exact mul_nonneg (by nlinarith [hA1.1, hw_int_nn, hw_int_le]) htail_nn
    · let E₀ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ r ∧ r - p.1 < p.2}
      let E₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | r / 2 < p.2}
      let E₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | r / 2 < p.1}
      have hE₀_meas : MeasurableSet E₀ :=
        (measurableSet_le measurable_fst measurable_const).inter
          (measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd)
      have hE₁_meas : MeasurableSet E₁ := measurableSet_lt measurable_const measurable_snd
      have hE₂_meas : MeasurableSet E₂ := measurableSet_lt measurable_const measurable_fst
      have hflux_pos_eq : massFlux K u r t =
          ∫ x in (0 : ℝ)..r, ∫ y in Ioi (r - x), x * K x y * u x t * u y t :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr_pos)
      have hflux_nn : 0 ≤ massFlux K u r t := by
        rw [hflux_pos_eq, intervalIntegral.integral_of_le hr_pos.le]
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hunn] with x hx hux
        refine integral_nonneg_of_ae ?_
        have hsub_y : Ioi (r - x) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (sub_nonneg.mpr hx.2)
        filter_upwards [ae_restrict_mem measurableSet_Ioi,
          ae_restrict_of_ae_restrict_of_subset hsub_y hunn] with y hy huy
        exact mul_nonneg (mul_nonneg (mul_nonneg hx.1.le
          (hK.nonneg x hx.1.le y (le_trans (sub_nonneg.mpr hx.2) (mem_Ioi.mp hy).le))) hux) huy
      have hf_le_g : ∀ᵐ q ∂μprod, q.1 * K q.1 q.2 * u q.1 t * u q.2 t ≤ g q := by
        filter_upwards [hp1, hp2, hu1, hu2] with q hq1 hq2 hqu1 hqu2
        have hnn2 : 0 ≤ K q.1 q.2 * u q.1 t * u q.2 t :=
          mul_nonneg (mul_nonneg (hK.nonneg q.1 hq1.le q.2 hq2.le) hqu1) hqu2
        dsimp only [g]; nlinarith [show 0 < q.2 from hq2]
      have hf_dom : Integrable
          (E₀.indicator (fun q : ℝ × ℝ ↦ q.1 * K q.1 q.2 * u q.1 t * u q.2 t)) μprod := by
        have hf_meas : AEStronglyMeasurable
            (fun q : ℝ × ℝ ↦ q.1 * K q.1 q.2 * u q.1 t * u q.2 t) μprod :=
          (continuous_fst.aestronglyMeasurable.mul hkuu_meas).congr
            (ae_of_all _ fun q ↦ by simp only [Pi.mul_apply]; ring)
        refine (hg_int.indicator hE₀_meas).mono' (hf_meas.indicator hE₀_meas) ?_
        filter_upwards [hp1, hp2, hu1, hu2, hf_le_g] with q hq1 hq2 hqu1 hqu2 hle
        simp only [E₀, indicator_apply, mem_ofPred_eq]
        split_ifs
        · rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hq1.le
            (hK.nonneg q.1 hq1.le q.2 hq2.le)) hqu1) hqu2)]
        · simp
      have h_inner_int : ∀ᵐ y ∂volume.restrict (Ioc 0 r),
          IntegrableOn (fun z ↦ y * K y z * u y t * u z t) (Ioi (r - y)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
            (Integrable.prod_right_ae hf_dom)] with y hy hint_y
        have hsub_y : Ioi (r - y) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (sub_nonneg.mpr hy.2)
        refine (IntegrableOn.mono_set hint_y hsub_y).congr_fun (fun z hz ↦ ?_) measurableSet_Ioi
        have hz' : r - y < z := mem_Ioi.mp hz
        simp only [E₀, indicator_apply, mem_ofPred_eq, hy.2, hz', and_self, ite_true]
      have h_inner_eq : ∀ y ∈ Ioc 0 r,
          (∫ z in Ioi (0 : ℝ),
            E₀.indicator (fun q : ℝ × ℝ ↦ q.1 * K q.1 q.2 * u q.1 t * u q.2 t) (y, z)) =
            ∫ z in Ioi (r - y), y * K y z * u y t * u z t := fun y hy ↦ by
        have hsub_y : Ioi (r - y) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (sub_nonneg.mpr hy.2)
        rw [← inter_eq_right.mpr hsub_y, ← setIntegral_indicator measurableSet_Ioi]
        refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
        simp only [E₀, indicator_apply, mem_ofPred_eq, mem_Ioi, hy.2, true_and]
      have h_outer_int :
          IntegrableOn (fun y ↦ ∫ z in Ioi (r - y), y * K y z * u y t * u z t) (Ioc 0 r) :=
        (IntegrableOn.mono_set hf_dom.integral_prod_left Ioc_subset_Ioi_self).congr_fun
          (fun y hy ↦ h_inner_eq y hy) measurableSet_Ioc
      have hflux_le_E₀ : massFlux K u r t ≤ ∫ p, E₀.indicator g p ∂μprod := by
        have hflux_eq : massFlux K u r t =
            ∫ p, E₀.indicator (fun q : ℝ × ℝ ↦ q.1 * K q.1 q.2 * u q.1 t * u q.2 t) p ∂μprod := by
          rw [hflux_pos_eq, integral_prod _ hf_dom, intervalIntegral.integral_of_le hr_pos.le]
          have houter_zero :
              (∫ x in Ioi r, ∫ y in Ioi (0 : ℝ),
                E₀.indicator
                  (fun q : ℝ × ℝ ↦ q.1 * K q.1 q.2 * u q.1 t * u q.2 t) (x, y)) = 0 := by
            refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
            refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
            have : ¬(x ≤ r ∧ r - x < y) := fun h ↦ not_lt_of_ge h.1 (mem_Ioi.mp hx)
            simp [E₀, this]
          have hunion_x := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
            (IntegrableOn.mono_set hf_dom.integral_prod_left Ioc_subset_Ioi_self)
            (IntegrableOn.mono_set hf_dom.integral_prod_left (Ioi_subset_Ioi hr_pos.le))
          rw [Ioc_union_Ioi_eq_Ioi hr_pos.le, houter_zero, add_zero] at hunion_x; rw [hunion_x]
          exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ (h_inner_eq y hy).symm
        rw [hflux_eq]
        refine integral_mono_ae hf_dom (hg_int.indicator hE₀_meas) ?_
        filter_upwards [hf_le_g] with q hle
        simp only [E₀, indicator_apply, mem_ofPred_eq]
        split_ifs
        · exact hle
        · exact le_rfl
      have hE₀_le_sum : (∫ p, E₀.indicator g p ∂μprod) ≤
          (∫ p, E₁.indicator g p ∂μprod) + (∫ p, E₂.indicator g p ∂μprod) := by
        rw [← integral_add (hg_int.indicator hE₁_meas) (hg_int.indicator hE₂_meas)]
        refine integral_mono_ae (hg_int.indicator hE₀_meas)
          ((hg_int.indicator hE₁_meas).add (hg_int.indicator hE₂_meas)) ?_
        filter_upwards [hg_nn] with p hp_nn
        simp only [E₀, E₁, E₂, indicator_apply, mem_ofPred_eq]
        by_cases h1 : r / 2 < p.2 <;> by_cases h2 : r / 2 < p.1 <;>
          by_cases h0 : p.1 ≤ r ∧ r - p.1 < p.2 <;> simp [h0, h1, h2, hp_nn]
        linarith [h0.2, not_lt.mp h1, not_lt.mp h2]
      have hE₂_eq_E₁ : (∫ p, E₂.indicator g p ∂μprod) = ∫ p, E₁.indicator g p ∂μprod := by
        rw [integral_prod _ (hg_int.indicator hE₂_meas),
          integral_prod_symm _ (hg_int.indicator hE₁_meas)]
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
        simp only [E₁, E₂, indicator_apply, mem_ofPred_eq]
        split_ifs with hx_gt
        · dsimp only [g]
          rw [add_comm y x, hK.symm y (mem_Ioi.mp hy).le x (mem_Ioi.mp hx).le]
          ring
        · rfl
      have hE₁_le_H : (∫ p, E₁.indicator g p ∂μprod) ≤
          C₁ * (L t + μ₀) * ∫ y in Ioi (r / 2), (b y + y + 1) * u y t := by
        have h1 : (∫ p, E₁.indicator g p ∂μprod) ≤
            ∫ p, E₁.indicator (fun q : ℝ × ℝ ↦ C₁ * (w q.1 * w q.2)) p ∂μprod := by
          refine integral_mono_ae (hg_int.indicator hE₁_meas) (hH_int.indicator hE₁_meas) ?_
          filter_upwards [hg_le_H] with p hle
          simp only [E₁, indicator_apply, mem_ofPred_eq]
          split_ifs
          · exact hle
          · exact le_rfl
        have h2 : (∫ p, E₁.indicator (fun q : ℝ × ℝ ↦ C₁ * (w q.1 * w q.2)) p ∂μprod) =
            C₁ * (∫ x in Ioi (0 : ℝ), w x) * ∫ y in Ioi (r / 2), w y := by
          rw [integral_prod _ (hH_int.indicator hE₁_meas)]
          have hinner : ∀ x : ℝ, (∫ y in Ioi (0 : ℝ),
              E₁.indicator (fun q : ℝ × ℝ ↦ C₁ * (w q.1 * w q.2)) (x, y)) =
              C₁ * w x * ∫ y in Ioi (r / 2), w y := by
            intro x
            have hsub_y : Ioi (r / 2) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by positivity)
            rw [← inter_eq_right.mpr hsub_y, ← setIntegral_indicator measurableSet_Ioi,
              ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
            simp only [E₁, indicator_apply, mem_ofPred_eq, mem_Ioi]
            split_ifs <;> ring
          simp_rw [hinner, integral_mul_const, integral_const_mul]
        have htail_nn : 0 ≤ ∫ y in Ioi (r / 2), w y :=
          integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset
            (Ioi_subset_Ioi (by positivity)) hw_nn)
        calc (∫ p, E₁.indicator g p ∂μprod)
            ≤ C₁ * (∫ x in Ioi (0 : ℝ), w x) * ∫ y in Ioi (r / 2), w y := h2 ▸ h1
          _ ≤ C₁ * (L t + μ₀) * ∫ y in Ioi (r / 2), (b y + y + 1) * u y t :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_int_le hA1.1.le) htail_nn
      exact ⟨h_inner_int, h_outer_int, hflux_nn, by linarith⟩
  refine ⟨h_bound, ?_⟩
  let b_sum : ℝ → ℝ := fun y ↦ b y + y + 1
  have h_tendsto_trunc : Tendsto (fun r ↦ truncGenMoment u b_sum (r / 2) t) atTop
      (nhds (genMoment u b_sum t)) :=
    (tendsto_truncGenMoment hw_int hw_nn).comp (tendsto_id.atTop_div_const zero_lt_two)
  have h_tail_tendsto : Tendsto (fun r ↦ ∫ y in Ioi (r / 2), (b y + y + 1) * u y t)
      atTop (nhds 0) := by
    have heq_tail : ∀ᶠ r in atTop,
        (∫ y in Ioi (r / 2), (b y + y + 1) * u y t) =
          genMoment u b_sum t - truncGenMoment u b_sum (r / 2) t := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      have hr2 : 0 ≤ r / 2 := by positivity
      rw [genMoment_def, truncGenMoment_eq_setIntegral hr2,
        ← Ioc_union_Ioi_eq_Ioi hr2,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hw_int.mono_set Ioc_subset_Ioi_self)
          (hw_int.mono_set (Ioi_subset_Ioi hr2))]
      dsimp only [b_sum, w]
      ring
    rw [tendsto_congr' heq_tail]
    simpa only [sub_self] using (tendsto_const_nhds (x := genMoment u b_sum t)).sub h_tendsto_trunc
  refine squeeze_zero'
    (eventually_ge_atTop (0 : ℝ) |>.mono fun r hr ↦ (h_bound r hr).2.2.1)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun r hr ↦ (h_bound r hr).2.2.2)
    ?_
  simpa only [mul_zero] using h_tail_tendsto.const_mul (2 * C₁ * (L t + μ₀))

/-- **Lemma 5.2 (`\label{Sahidul-Kimura-Lem2}`, time-integrated flux limit)**:
Under `(A1)`, `(A2)`, and finite initial moments $M_0(0), M_1(0), M^b(0) < \infty$,
$$\lim_{r \to \infty} \int_0^t J[u](r, s)\,ds = 0 \quad \text{for all } t \in [0, T].$$ -/
theorem integral_massFlux_tendsto_zero_of_A1_A2 {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    {C₁ C₂ : ℝ} (hA1 : SatisfiesA1 K b C₁) (hA2 : SatisfiesA2 K b C₂)
    (hMb_lt : genMomentENNReal u b 0 < ⊤)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t, massFlux K u r s) atTop (nhds 0) := by
  obtain ⟨h0_mem, hu_nonneg, hM0_lt, hM1_lt, hM0_anti, hM1_anti, hM0_enn_anti, hM1_enn_anti⟩ :=
    weakSolution_moments_setup hT hK hu hu₀_nonneg hu₀_inL1
  obtain ⟨hM0_nn, hM1_nn, _⟩ := init_moments_nonneg (hu_nonneg 0 h0_mem) hb_nonneg
  let μ₀ : ℝ := moment u 0 0 + moment u 1 0
  have hμ₀_nn : 0 ≤ μ₀ := add_nonneg hM0_nn hM1_nn
  let L : ℝ → ℝ := fun s ↦ (genMoment u b 0 + μ₀) * Real.exp (C₂ * μ₀ * s)
  let M_dom : ℝ := 2 * C₁ * (L T + μ₀) ^ 2
  have hlem1 := genMoment_le_exp_bound hT hK hu hu₀_nonneg hu₀_inL1 hb hb_nonneg hA2 hMb_lt
  have hlem2 := massFlux_tendsto_zero_of_A1_A2 hT hK hu hu₀_nonneg hu₀_inL1
    hb hb_nonneg hA1 hA2 hMb_lt
  have h_eq_ioc : (fun r ↦ ∫ s in (0 : ℝ)..t, massFlux K u r s) =
      fun r ↦ ∫ s in Ioc 0 t, massFlux K u r s :=
    funext fun r ↦ intervalIntegral.integral_of_le ht.1
  rw [h_eq_ioc]
  have h_zero_int : (∫ _ in Ioc (0 : ℝ) t, (0 : ℝ)) = 0 := by simp
  nth_rw 2 [← h_zero_int]
  have hsub_ioo : Ioo (0 : ℝ) t ⊆ Ioo (0 : ℝ) T := Ioo_subset_Ioo_right ht.2
  refine tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ))
    (F := fun (r : ℝ) (s : ℝ) ↦ massFlux K u r s) (f := fun _ : ℝ ↦ (0 : ℝ))
    (bound := fun _ : ℝ ↦ M_dom) (Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun r ↦ ?_)
    (integrableOn_const (μ := volume) (hs := (measure_Ioc_lt_top (a := (0 : ℝ)) (b := t)).ne)) ?_
  · by_cases hr : r ≤ 0
    · rw [show (fun s ↦ massFlux K u r s) = fun _ ↦ 0 from funext (massFlux_zero_of_nonpos hr)]
      exact aestronglyMeasurable_const
    · push Not at hr
      have hprod := weakSolution_truncGenMoment_integrable_prod hu continuousOn_id (r := r)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
      have hneg_int : IntegrableOn (fun s ↦ -∫ y in (0 : ℝ)..r, y * coagOp K u y s) (Ioc 0 t) := by
        have h1 : IntegrableOn (fun s ↦ ∫ y in (0 : ℝ)..r, y * coagOp K u y s) (Ioc 0 T) :=
          IntegrableOn.congr_fun (Integrable.integral_prod_right hprod)
            (fun s _ ↦ by dsimp only [id_eq]; rw [intervalIntegral.integral_of_le hr.le])
            measurableSet_Ioc
        exact (h1.mono_set (Ioc_subset_Ioc_right ht.2)).neg
      have hflux_ae := massFlux_eq_neg_integral_coagOp hK hu hr.le
      refine hneg_int.aestronglyMeasurable.congr ?_
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (ae_restrict_of_ae_restrict_of_subset hsub_ioo hflux_ae).mono fun _ h ↦ h.symm
  · by_cases hr : r ≤ 0
    · filter_upwards with s
      rw [massFlux_zero_of_nonpos hr s, norm_zero]
      have hLT_nn : 0 ≤ L T := by dsimp only [L]; exact mul_nonneg (by linarith) (Real.exp_pos _).le
      exact mul_nonneg (mul_nonneg zero_le_two hA1.1.le) (sq_nonneg _)
    · push Not at hr
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs_mem
      have hs_icc : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self (hsub_ioo hs_mem)
      obtain ⟨_, _, hnn_s, hle_s⟩ := (hlem2 s hs_icc).1 r hr.le
      rw [Real.norm_eq_abs, abs_of_nonneg hnn_s]
      obtain ⟨hMb_s_lt, hMb_s_le⟩ := hlem1 s hs_icc
      have hM0_s_lt : momentENNReal u 0 s < ⊤ :=
        lt_of_le_of_lt (hM0_enn_anti h0_mem hs_icc hs_icc.1) hM0_lt
      have hM1_s_lt : momentENNReal u 1 s < ⊤ :=
        lt_of_le_of_lt (hM1_enn_anti h0_mem hs_icc hs_icc.1) hM1_lt
      obtain ⟨hw_s_int, hw_s_nn, hw_s_val⟩ := slice_weight_integrable_and_bound hu hs_icc
        (hu_nonneg s hs_icc) hb hb_nonneg hM0_s_lt hM1_s_lt hMb_s_lt
      have htail_le : (∫ y in Ioi (r / 2), (b y + y + 1) * u y s) ≤ L s + μ₀ := by
        have h1 := setIntegral_mono_set hw_s_int hw_s_nn
          (Ioi_subset_Ioi (show (0 : ℝ) ≤ r / 2 by positivity)).eventuallySubset
        rw [hw_s_val] at h1; dsimp only [L, μ₀] at hMb_s_le ⊢
        linarith [hM0_anti h0_mem hs_icc hs_icc.1, hM1_anti h0_mem hs_icc hs_icc.1]
      have hLs_le_LT : L s ≤ L T :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hs_icc.2 (mul_nonneg hA2.1.le hμ₀_nn))) (by linarith)
      have hLs_nn : 0 ≤ L s := mul_nonneg (by linarith) (Real.exp_pos _).le
      have hC1_nn : 0 ≤ 2 * C₁ := by linarith [hA1.1]
      have h1 := mul_le_mul_of_nonneg_left htail_le
        (mul_nonneg hC1_nn (show 0 ≤ L s + μ₀ by linarith))
      have h2 : (L s + μ₀) * (L s + μ₀) ≤ (L T + μ₀) ^ 2 := by nlinarith
      exact hle_s.trans (h1.trans (by nlinarith))
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_of_forall_mem measurableSet_Ioo
      fun s hs ↦ (hlem2 s (Ioo_subset_Icc_self (hsub_ioo hs))).2

/-- **Theorem 5.3 (`\label{mainth1}`, Mass conservation)**:
Let $u$ be a weak solution to the SCE on $[0, T]$ with $u_0 \in L^1_1(\mathbb{R}_+)$ nonnegative
and $M_0(0), M_1(0), M^b(0) < \infty$. If there exists $b \in C^0(\overline{\mathbb{R}}_+;
\overline{\mathbb{R}}_+)$ satisfying `(A1)` and `(A2)`, then for all $t \in [0, T]$,
$$M_1(t) = M_1(0) \quad \text{and} \quad M^b(t) < \infty.$$ -/
theorem mass_conservation_of_A1_A2 {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    {C₁ C₂ : ℝ} (hA1 : SatisfiesA1 K b C₁) (hA2 : SatisfiesA2 K b C₂)
    (hMb_lt : genMomentENNReal u b 0 < ⊤) :
    ∀ t ∈ Icc (0 : ℝ) T,
      moment u 1 t = moment (fun y _ ↦ u₀ y) 1 0 ∧ genMomentENNReal u b t < ⊤ := by
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT.le
  have hu_nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x t :=
    fun _ ht ↦ weakSolution_nonneg_at hT hu ht
  obtain ⟨_, hM1_lt, _, _⟩ :=
    weakSolution_init_moments_finite_and_eq hT hu hu₀_nonneg hu₀_inL1
  have hlem1 := genMoment_le_exp_bound hT hK hu hu₀_nonneg hu₀_inL1 hb hb_nonneg hA2 hMb_lt
  have hM1_enn_anti := momentENNReal_one_antitoneOn hT hK hu
  have hu₀_int1 : IntegrableOn (fun y ↦ y * u₀ y) (Ioi (0 : ℝ)) := by
    refine hu₀_inL1.2.mono' (aemeasurable_id.mul hu₀_inL1.1.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu₀_nonneg] with y hy hu₀y
    rw [Real.norm_of_nonneg (mul_nonneg (mem_Ioi.mp hy).le hu₀y), abs_of_nonneg hu₀y]; nlinarith
  intro t ht
  refine ⟨?_, (hlem1 t ht).1⟩
  have hlim_lhs := integral_massFlux_tendsto_zero_of_A1_A2 hT hK hu hu₀_nonneg hu₀_inL1
    hb hb_nonneg hA1 hA2 hMb_lt ht
  have hM1_t_lt : momentENNReal u 1 t < ⊤ := lt_of_le_of_lt (hM1_enn_anti h0_mem ht ht.1) hM1_lt
  have hut_int1 : IntegrableOn (fun y ↦ y * u y t) (Ioi (0 : ℝ)) :=
    integrableOn_weight_mul_of_lt_top hu ht (hu_nonneg t ht)
      continuousOn_id (fun _ hy ↦ hy) (momentENNReal_one_order u t ▸ hM1_t_lt)
  have hut_nn1 : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ y * u y t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nonneg t ht] with y hy huy
    exact mul_nonneg (mem_Ioi.mp hy).le huy
  have hu₀_nn1 : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ y * u₀ y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu₀_nonneg] with y hy hu₀y
    exact mul_nonneg (mem_Ioi.mp hy).le hu₀y
  have hlim_rhs : Tendsto
      (fun r ↦ truncMoment (fun y _ ↦ u₀ y) 1 r 0 - truncMoment u 1 r t) atTop
      (nhds (moment (fun y _ ↦ u₀ y) 1 0 - moment u 1 t)) := by
    simp_rw [truncMoment_one_order]
    rw [moment_one_order, moment_one_order]
    exact (tendsto_truncGenMoment hu₀_int1 hu₀_nn1).sub (tendsto_truncGenMoment hut_int1 hut_nn1)
  have heq_flux : ∀ᶠ r in atTop,
      (∫ s in (0 : ℝ)..t, massFlux K u r s) =
        truncMoment (fun y _ ↦ u₀ y) 1 r 0 - truncMoment u 1 r t :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ hr ↦
      integral_massFlux_eq_sub_truncMoment hT hK hu hr ht
  linarith [tendsto_nhds_unique (hlim_lhs.congr' heq_flux) hlim_rhs]

/-- **Theorem 5.3 (`\label{mainth1}`, Mass conservation in terms of initial datum $u_0$)**:
Variant of `mass_conservation_of_A1_A2` assuming finiteness of the initial generalized moment
$M^b[u_0] < \infty$ directly on $u_0$. -/
theorem mass_conservation_of_A1_A2_of_init {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    {C₁ C₂ : ℝ} (hA1 : SatisfiesA1 K b C₁) (hA2 : SatisfiesA2 K b C₂)
    (hMb_lt : genMomentENNReal (fun x _ ↦ u₀ x) b 0 < ⊤) :
    ∀ t ∈ Icc (0 : ℝ) T,
      moment u 1 t = moment (fun y _ ↦ u₀ y) 1 0 ∧ genMomentENNReal u b t < ⊤ := by
  have hinit := (weakSolution_init_genMoment_eq hT hu hu₀_inL1 b).1
  exact mass_conservation_of_A1_A2 hT hK hu hu₀_nonneg hu₀_inL1 hb hb_nonneg hA1 hA2
    (hinit.symm ▸ hMb_lt)

end MassConservationTheorem

section IKMExamples

private theorem ikmKernel_continuous_and_kernel {b : ℝ → ℝ} {c : ℝ}
    (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hdenom_pos : ∀ x ≥ 0, ∀ y ≥ 0, 0 < b (x + y) - b x - b y + x + y + c) :
    ContinuousOn (Function.uncurry (ikmKernel b c)) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ∧
    IsCoagulationKernel (ikmKernel b c) := by
  have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ b p.1 + b p.2) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
    (hb.comp continuous_fst.continuousOn fun _ hp ↦ (mem_prod.mp hp).1).add
      (hb.comp continuous_snd.continuousOn fun _ hp ↦ (mem_prod.mp hp).2)
  have hden : ContinuousOn (fun p : ℝ × ℝ ↦ b (p.1 + p.2) - b p.1 - b p.2 + p.1 + p.2 + c)
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
    (((((hb.comp (continuous_fst.add continuous_snd).continuousOn
      fun _ hp ↦ add_nonneg (mem_prod.mp hp).1 (mem_prod.mp hp).2).sub
      (hb.comp continuous_fst.continuousOn fun _ hp ↦ (mem_prod.mp hp).1)).sub
      (hb.comp continuous_snd.continuousOn fun _ hp ↦ (mem_prod.mp hp).2)).add
      continuous_fst.continuousOn).add continuous_snd.continuousOn).add continuousOn_const
  have hcont_K : ContinuousOn (Function.uncurry (ikmKernel b c)) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
    hnum.div hden fun p hp ↦ (hdenom_pos p.1 (mem_prod.mp hp).1 p.2 (mem_prod.mp hp).2).ne'
  refine ⟨hcont_K,
    { locallyIntegrable := hcont_K.locallyIntegrableOn (measurableSet_Ici.prod measurableSet_Ici)
      symm := fun x _ y _ ↦ by
        rw [ikmKernel_def, ikmKernel_def, add_comm (b x) (b y), add_comm x y]; ring
      nonneg := fun x hx y hy ↦
        div_nonneg (add_nonneg (hb_nonneg x hx) (hb_nonneg y hy)) (hdenom_pos x hx y hy).le }⟩

/-- **Erratum counterexample for Proposition 5.4 (`Kimura-Miyata-SCE-v2.tex`, lines 831--841)**:
Nonnegativity of the denominator $b(x+y) - b(x) - b(y) + x + y + c \ge 0$ together with
continuity of $K$ on $\overline{\mathbb{R}}_+ \times \overline{\mathbb{R}}_+$ does not imply
`(A1)`: taking $c = 1$ and the smooth nonnegative weight
$b(x) = (x + \tfrac{1}{2})\sin^2(\tfrac{\pi x}{2}) + \tfrac{1}{2} e^{-x} \cos^2(\tfrac{\pi x}{2})$
yields a continuous coagulation kernel failing `(A1)` along $x = y = 2n + 1$ for all $C_1 > 0$. -/
theorem ikm_kernel_not_A1_counterexample :
    ∃ (b : ℝ → ℝ) (c : ℝ),
      ContinuousOn b (Ici (0 : ℝ)) ∧
      (∀ x ≥ 0, 0 ≤ b x) ∧
      0 ≤ c ∧
      (∀ x ≥ 0, ∀ y ≥ 0, 0 < b (x + y) - b x - b y + x + y + c) ∧
      ContinuousOn (Function.uncurry (ikmKernel b c)) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ∧
      IsCoagulationKernel (ikmKernel b c) ∧
      ¬ ∃ C₁ : ℝ, SatisfiesA1 (ikmKernel b c) b C₁ := by
  let b : ℝ → ℝ := fun x ↦ (x + 1 / 2) * Real.sin (Real.pi * x / 2) ^ 2 +
    (1 / 2) * Real.exp (-x) * Real.cos (Real.pi * x / 2) ^ 2
  have hb_bounds : ∀ t ≥ 0, (1 / 2) * Real.exp (-t) ≤ b t ∧ b t ≤ t + 1 / 2 := fun t ht ↦ by
    have hsin2 : 0 ≤ Real.sin (Real.pi * t / 2) ^ 2 := sq_nonneg _
    have hcos2 : 0 ≤ Real.cos (Real.pi * t / 2) ^ 2 := sq_nonneg _
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * t / 2)
    dsimp only [b]; exact ⟨by nlinarith, by nlinarith⟩
  have hb_nn : ∀ x ≥ 0, 0 ≤ b x := fun x hx ↦ le_trans (by positivity) (hb_bounds x hx).1
  have hdenom_pos : ∀ x ≥ 0, ∀ y ≥ 0, 0 < b (x + y) - b x - b y + x + y + 1 := fun x hx y hy ↦ by
    linarith [(hb_bounds (x + y) (add_nonneg hx hy)).1, (hb_bounds x hx).2, (hb_bounds y hy).2,
      show (0 : ℝ) < (1 / 2) * Real.exp (-(x + y)) by positivity]
  have hb_cont : ContinuousOn b (Ici (0 : ℝ)) := Continuous.continuousOn (by fun_prop)
  obtain ⟨hcont_K, hK⟩ := ikmKernel_continuous_and_kernel hb_cont hb_nn hdenom_pos
  refine ⟨b, 1, hb_cont, hb_nn, zero_le_one, hdenom_pos, hcont_K, hK, ?_⟩
  rintro ⟨C₁, _, hA1⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C₁)
  let x : ℝ := 2 * (n : ℝ) + 1
  have hcos_x : Real.cos (Real.pi * x / 2) = 0 := by
    rw [show Real.pi * x / 2 = (n : ℝ) * Real.pi + Real.pi / 2 by dsimp [x]; ring,
      Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  have hsin_2x : Real.sin (Real.pi * (x + x) / 2) = 0 := by
    rw [show Real.pi * (x + x) / 2 = ((2 * n + 1 : ℕ) : ℝ) * Real.pi by
      dsimp [x]; push_cast; ring, Real.sin_nat_mul_pi]
  have hbx : b x = 2 * (n : ℝ) + 3 / 2 := by
    have hsin_x : Real.sin (Real.pi * x / 2) ^ 2 = 1 := by
      rw [← Real.sin_sq_add_cos_sq (Real.pi * x / 2), hcos_x]; ring
    dsimp only [b]; rw [hcos_x, hsin_x]; dsimp only [x]; ring
  have hb2x : b (x + x) = (1 / 2) * Real.exp (-(4 * (n : ℝ) + 2)) := by
    have hcos_2x : Real.cos (Real.pi * (x + x) / 2) ^ 2 = 1 := by
      rw [← Real.sin_sq_add_cos_sq (Real.pi * (x + x) / 2), hsin_2x]; ring
    dsimp only [b]; rw [hsin_2x, hcos_2x, show x + x = 4 * (n : ℝ) + 2 by dsimp [x]; ring]; ring
  have hKxx : (x + x) * ikmKernel b 1 x x =
      2 * (4 * (n : ℝ) + 2) * (4 * (n : ℝ) + 3) * Real.exp (4 * (n : ℝ) + 2) := by
    rw [ikmKernel_def, hb2x, hbx, Real.exp_neg]; dsimp only [x]; field_simp; ring
  have hK1 : K1Kernel b x x = (4 * (n : ℝ) + 7 / 2) ^ 2 := by
    rw [k1Kernel_def, hbx]; dsimp only [x]; ring
  have hexp_gt : 2 * C₁ < Real.exp (4 * (n : ℝ) + 2) := by
    linarith [Real.add_one_le_exp (4 * (n : ℝ) + 2), show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hA1_xx := hA1 x (by positivity) x (by positivity)
  rw [hKxx, hK1] at hA1_xx
  have hpoly : (4 * (n : ℝ) + 7 / 2) ^ 2 ≤ 4 * (4 * (n : ℝ) + 2) * (4 * (n : ℝ) + 3) := by
    nlinarith
  have h1 : C₁ * (4 * (n : ℝ) + 7 / 2) ^ 2 <
      (1 / 2) * Real.exp (4 * (n : ℝ) + 2) * (4 * (n : ℝ) + 7 / 2) ^ 2 :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hpoly
    (show (0 : ℝ) ≤ (1 / 2) * Real.exp (4 * (n : ℝ) + 2) by positivity)
  linarith

/-- **Repaired Proposition 5.4 (`Kimura-Miyata-SCE-v2.tex`, lines 831--841)**:
If $b \in C^0(\overline{\mathbb{R}}_+; \overline{\mathbb{R}}_+)$, $c \ge 0$, and there exist
$\delta > 0$ and $c_0 > 0$ such that
$$b(x + y) - b(x) - b(y) + x + y + c \ge \max\{\delta(x + y), c_0\} \quad (x, y \ge 0),$$
then `ikmKernel b c` is a continuous coagulation kernel satisfying `(A1)` with $C_1 = 1 / \delta$
and `(A2)` with $C_2 = 2$. -/
theorem ikm_kernel_satisfies_A1_A2_of_margin {b : ℝ → ℝ} {c δ c₀ : ℝ}
    (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hc : 0 ≤ c) (hδ_pos : 0 < δ)
    (hδ : ∀ x ≥ 0, ∀ y ≥ 0, δ * (x + y) ≤ b (x + y) - b x - b y + x + y + c)
    (hc₀_pos : 0 < c₀)
    (hc₀ : ∀ x ≥ 0, ∀ y ≥ 0, c₀ ≤ b (x + y) - b x - b y + x + y + c) :
    IsCoagulationKernel (ikmKernel b c) ∧
    SatisfiesA1 (ikmKernel b c) b (1 / δ) ∧
    SatisfiesA2 (ikmKernel b c) b 2 := by
  have hdenom_pos : ∀ x ≥ 0, ∀ y ≥ 0, 0 < b (x + y) - b x - b y + x + y + c :=
    fun x hx y hy ↦ lt_of_lt_of_le hc₀_pos (hc₀ x hx y hy)
  obtain ⟨_, hK⟩ := ikmKernel_continuous_and_kernel hb hb_nonneg hdenom_pos
  refine ⟨hK, ?_, ?_⟩
  · refine ⟨div_pos zero_lt_one hδ_pos, fun x hx y hy ↦ ?_⟩
    set D : ℝ := b (x + y) - b x - b y + x + y + c
    have hD_pos : 0 < D := hdenom_pos x hx y hy
    have hb_sum_nn : 0 ≤ b x + b y := add_nonneg (hb_nonneg x hx) (hb_nonneg y hy)
    have hK1_ge : b x + b y ≤ K1Kernel b x y := by
      have := hb_nonneg x hx; have := hb_nonneg y hy; rw [k1Kernel_def]; nlinarith
    have hfrac_le : (x + y) * ((b x + b y) / D) ≤ (1 / δ) * (b x + b y) := by
      rw [← mul_div_assoc, one_div, inv_mul_eq_div, div_le_div_iff₀ hD_pos hδ_pos]
      have hmul := mul_le_mul_of_nonneg_left (hδ x hx y hy) hb_sum_nn
      linarith
    rw [ikmKernel_def]
    exact hfrac_le.trans (mul_le_mul_of_nonneg_left hK1_ge (div_nonneg zero_le_one hδ_pos.le))
  · refine ⟨zero_lt_two, fun x hx y hy ↦ ?_⟩
    set Δ : ℝ := b (x + y) - b x - b y
    set D : ℝ := Δ + x + y + c
    have hD_pos : 0 < D := hdenom_pos x hx y hy
    have hb_sum_nn : 0 ≤ b x + b y := add_nonneg (hb_nonneg x hx) (hb_nonneg y hy)
    have hK2_ge : b x + b y ≤ 2 * K2Kernel b x y := by
      have := hb_nonneg x hx; have := hb_nonneg y hy; rw [k2Kernel_def]; nlinarith
    have hfrac_le : Δ * ((b x + b y) / D) ≤ b x + b y := by
      rw [← mul_div_assoc, div_le_iff₀ hD_pos]
      have hmul := mul_le_mul_of_nonneg_right (show Δ ≤ D by dsimp [D]; linarith) hb_sum_nn
      linarith
    rw [ikmKernel_def]
    exact hfrac_le.trans hK2_ge

/-- **Proposition 5.4 (superadditive weight specialization)**:
If $b \in C^0(\overline{\mathbb{R}}_+; \overline{\mathbb{R}}_+)$ is superadditive on $[0, \infty)$
and $c > 0$, then `ikmKernel b c` is a coagulation kernel satisfying `(A1)` with $C_1 = 1$ and
`(A2)` with $C_2 = 2$. -/
theorem ikm_kernel_satisfies_A1_A2_of_superadditive {b : ℝ → ℝ} {c : ℝ}
    (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hb_sup : SuperadditiveOn b (Ici (0 : ℝ))) (hc : 0 < c) :
    IsCoagulationKernel (ikmKernel b c) ∧
    SatisfiesA1 (ikmKernel b c) b 1 ∧
    SatisfiesA2 (ikmKernel b c) b 2 := by
  obtain ⟨hK, hA1, hA2⟩ := ikm_kernel_satisfies_A1_A2_of_margin hb hb_nonneg hc.le zero_lt_one
    (fun x hx y hy ↦ by linarith [hb_sup x hx y hy])
    hc (fun x hx y hy ↦ by linarith [hb_sup x hx y hy])
  rw [div_one] at hA1
  exact ⟨hK, hA1, hA2⟩

/-- **Example 1 for Proposition 5.4 (`Kimura-Miyata-SCE-v2.tex`, line 844)**:
With the superlinear weight $b(x) = x^3$ and $c = 1$,
$$K(x, y) = \frac{x^3 + y^3}{3 x y (x + y) + x + y + 1}$$
is a coagulation kernel satisfying `(A1)` with $C_1 = 1$ and `(A2)` with $C_2 = 2$. -/
theorem cubicWeight_satisfies_A1_A2 :
    let b : ℝ → ℝ := fun x ↦ x ^ 3
    IsCoagulationKernel (ikmKernel b 1) ∧
    SatisfiesA1 (ikmKernel b 1) b 1 ∧
    SatisfiesA2 (ikmKernel b 1) b 2 ∧
    ∀ x ≥ 0, ∀ y ≥ 0,
      ikmKernel b 1 x y = (x ^ 3 + y ^ 3) / (3 * x * y * (x + y) + x + y + 1) := by
  dsimp only
  let b : ℝ → ℝ := fun x ↦ x ^ 3
  have hden_id : ∀ x y : ℝ, b (x + y) - b x - b y + x + y + 1 =
      3 * x * y * (x + y) + x + y + 1 := fun x y ↦ by dsimp [b]; ring
  have hbound : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → 0 ≤ 3 * x * y * (x + y) :=
    fun x hx y hy ↦ by positivity
  obtain ⟨hK, hA1, hA2⟩ := ikm_kernel_satisfies_A1_A2_of_margin (b := b)
    (continuous_id.pow 3).continuousOn (fun x hx ↦ pow_nonneg hx 3) zero_le_one
    zero_lt_one (fun x hx y hy ↦ by rw [hden_id]; linarith [hbound x hx y hy])
    zero_lt_one (fun x hx y hy ↦ by rw [hden_id]; linarith [hbound x hx y hy])
  rw [div_one] at hA1
  exact ⟨hK, hA1, hA2, fun x _ y _ ↦ by rw [ikmKernel_def, hden_id]⟩

/-- **Displayed cubic kernel in Proposition 5.4 (`Kimura-Miyata-SCE-v2.tex`, line 844)**:
Although omitting the factor $3$ from $3xy(x+y)$ in the IKM denominator yields
$K(x, y) = \frac{x^2 - x y + y^2}{x y + 1}$ instead of `ikmKernel (fun x ↦ x ^ 3) 1`, this
displayed kernel directly satisfies `(A1)` with $C_1 = 1$ and `(A2)` with $C_2 = 3$ for
$b(x) = x^3$. -/
theorem cubicDisplayedKernel_satisfies_A1_A2 :
    let K : ℝ → ℝ → ℝ := fun x y ↦ (x ^ 2 - x * y + y ^ 2) / (x * y + 1)
    let b : ℝ → ℝ := fun x ↦ x ^ 3
    IsCoagulationKernel K ∧
    SatisfiesA1 K b 1 ∧
    SatisfiesA2 K b 3 := by
  dsimp only
  let K : ℝ → ℝ → ℝ := fun x y ↦ (x ^ 2 - x * y + y ^ 2) / (x * y + 1)
  let b : ℝ → ℝ := fun x ↦ x ^ 3
  have hden_pos : ∀ x ≥ (0 : ℝ), ∀ y ≥ (0 : ℝ), 0 < x * y + 1 := fun x hx y hy ↦ by nlinarith
  have hcont_K : ContinuousOn (Function.uncurry K) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
    have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2)
        (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
      (((continuous_fst.pow 2).sub (continuous_fst.mul continuous_snd)).add
        (continuous_snd.pow 2)).continuousOn
    have hden : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * p.2 + 1) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
      ((continuous_fst.mul continuous_snd).add continuous_const).continuousOn
    exact hnum.div hden fun p hp ↦ (hden_pos p.1 (mem_prod.mp hp).1 p.2 (mem_prod.mp hp).2).ne'
  refine ⟨?_, ?_, ?_⟩
  · exact
      { locallyIntegrable := hcont_K.locallyIntegrableOn (measurableSet_Ici.prod measurableSet_Ici)
        symm := fun x _ y _ ↦ by ring
        nonneg := fun x hx y hy ↦
          div_nonneg (by nlinarith [sq_nonneg (x - y)]) (hden_pos x hx y hy).le }
  · refine ⟨zero_lt_one, fun x hx y hy ↦ ?_⟩
    have hden : 0 < x * y + 1 := hden_pos x hx y hy
    have hnum_nn : 0 ≤ x ^ 3 + y ^ 3 := by positivity
    have hxy_nn : 0 ≤ x * y := mul_nonneg hx hy
    have hmul_eq : (x + y) * K x y = (x ^ 3 + y ^ 3) / (x * y + 1) := by dsimp only [K]; ring
    have hdiv_le : (x ^ 3 + y ^ 3) / (x * y + 1) ≤ x ^ 3 + y ^ 3 := by
      rw [div_le_iff₀ hden]; nlinarith
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
    have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy 3
    have hK1 : x ^ 3 + y ^ 3 ≤ 1 * K1Kernel b x y := by
      rw [k1Kernel_def]; dsimp only [b]; nlinarith
    exact hmul_eq.symm ▸ hdiv_le.trans hK1
  · refine ⟨by norm_num, fun x hx y hy ↦ ?_⟩
    have hden : 0 < x * y + 1 := hden_pos x hx y hy
    have hnum_nn : 0 ≤ x ^ 3 + y ^ 3 := by positivity
    have hmul_eq : (b (x + y) - b x - b y) * K x y =
        3 * ((x * y * (x ^ 3 + y ^ 3)) / (x * y + 1)) := by dsimp only [K, b]; ring
    have hdiv_le : (x * y * (x ^ 3 + y ^ 3)) / (x * y + 1) ≤ x ^ 3 + y ^ 3 := by
      rw [div_le_iff₀ hden]; nlinarith
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
    have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy 3
    have hK2 : 3 * (x ^ 3 + y ^ 3) ≤ 3 * K2Kernel b x y := by
      rw [k2Kernel_def]; dsimp only [b]; nlinarith
    rw [hmul_eq]
    exact (mul_le_mul_of_nonneg_left hdiv_le (by norm_num)).trans hK2

/-- **Example 2 for Proposition 5.4 (`Kimura-Miyata-SCE-v2.tex`, line 845)**:
With the exponential weight $b(x) = e^x$ and $c = 2$,
$$K(x, y) = \frac{e^x + e^y}{(e^x - 1)(e^y - 1) + x + y + 1}$$
is a coagulation kernel satisfying `(A1)` with $C_1 = 1$ and `(A2)` with $C_2 = 2$. -/
theorem expWeight_satisfies_A1_A2 :
    IsCoagulationKernel (ikmKernel Real.exp 2) ∧
    SatisfiesA1 (ikmKernel Real.exp 2) Real.exp 1 ∧
    SatisfiesA2 (ikmKernel Real.exp 2) Real.exp 2 ∧
    ∀ x ≥ 0, ∀ y ≥ 0,
      ikmKernel Real.exp 2 x y =
        (Real.exp x + Real.exp y) / ((Real.exp x - 1) * (Real.exp y - 1) + x + y + 1) := by
  have hden_id : ∀ x y : ℝ, Real.exp (x + y) - Real.exp x - Real.exp y + x + y + 2 =
      (Real.exp x - 1) * (Real.exp y - 1) + x + y + 1 := fun x y ↦ by rw [Real.exp_add]; ring
  have hbound : ∀ x ≥ 0, ∀ y ≥ 0, 0 ≤ (Real.exp x - 1) * (Real.exp y - 1) := fun x hx y hy ↦
    mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hx)) (sub_nonneg.mpr (Real.one_le_exp hy))
  obtain ⟨hK, hA1, hA2⟩ := ikm_kernel_satisfies_A1_A2_of_margin
    Real.continuous_exp.continuousOn (fun x _ ↦ (Real.exp_pos x).le) (by norm_num : (0 : ℝ) ≤ 2)
    zero_lt_one (fun x hx y hy ↦ by rw [hden_id]; linarith [hbound x hx y hy])
    zero_lt_one (fun x hx y hy ↦ by rw [hden_id]; linarith [hbound x hx y hy])
  rw [div_one] at hA1
  exact ⟨hK, hA1, hA2, fun x _ y _ ↦ by rw [ikmKernel_def, hden_id]⟩

end IKMExamples

section HomogeneousKernels

private theorem rpow_le_rpow_add_one {x p q : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hpq : p ≤ q) :
    x ^ p ≤ x ^ q + 1 := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have hq_nn : 0 ≤ x ^ q := Real.rpow_nonneg hx q
    rcases eq_or_lt_of_le hp with rfl | hp_pos
    · simp only [Real.rpow_zero]; linarith
    · have hp_le1 : x ^ p ≤ 1 := Real.rpow_le_one hx hx1 hp_pos.le; linarith
  · have hp_le_q : x ^ p ≤ x ^ q := Real.rpow_le_rpow_of_exponent_le hx1.le hpq; linarith

private theorem mul_rpow_self {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    x * x ^ p = x ^ (p + 1) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  · rw [Real.rpow_add_one hx_pos.ne' p, mul_comm]

/-- **Proposition 5.5 (`\label{hk-prop}`, structural hypotheses)**:
For $0 \le \alpha \le \beta \le 1$ with $\alpha + \beta \le 1$, the homogeneous kernel
$K(x, y) = x^\alpha y^\beta + x^\beta y^\alpha$ is a continuous coagulation kernel satisfying
`(A1)` with $C_1 = 2$ and `(A2)` with $C_2 = (\beta + 1) 2^{\beta + 1}$ for the weight
$b(x) = x^{\beta + 1}$. -/
theorem homogeneous_kernel_satisfies_A1_A2 {α β : ℝ}
    (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hsum : α + β ≤ 1) :
    let b : ℝ → ℝ := fun x ↦ x ^ (β + 1)
    IsCoagulationKernel (homogeneousKernel α β) ∧
    SatisfiesA1 (homogeneousKernel α β) b 2 ∧
    SatisfiesA2 (homogeneousKernel α β) b ((β + 1) * (2 : ℝ) ^ (β + 1)) := by
  dsimp only
  let b : ℝ → ℝ := fun x ↦ x ^ (β + 1)
  have hβ0 : 0 ≤ β := le_trans hα0 hαβ
  have hβ1_pos : 0 < β + 1 := by linarith
  have hb_nn : ∀ x ≥ 0, 0 ≤ b x := fun x hx ↦ Real.rpow_nonneg hx (β + 1)
  have hcont_K : Continuous (Function.uncurry (homogeneousKernel α β)) :=
    ((Real.continuous_rpow_const hα0).comp continuous_fst).mul
      ((Real.continuous_rpow_const hβ0).comp continuous_snd) |>.add
      (((Real.continuous_rpow_const hβ0).comp continuous_fst).mul
        ((Real.continuous_rpow_const hα0).comp continuous_snd))
  refine ⟨?_, ?_, ?_⟩
  · exact
      { locallyIntegrable := hcont_K.continuousOn.locallyIntegrableOn
          (measurableSet_Ici.prod measurableSet_Ici)
        symm := fun x _ y _ ↦ by rw [homogeneousKernel_def, homogeneousKernel_def]; ring
        nonneg := fun x hx y hy ↦ by
          rw [homogeneousKernel_def]
          exact add_nonneg
            (mul_nonneg (Real.rpow_nonneg hx α) (Real.rpow_nonneg hy β))
            (mul_nonneg (Real.rpow_nonneg hx β) (Real.rpow_nonneg hy α)) }
  · refine ⟨zero_lt_two, fun x hx y hy ↦ ?_⟩
    have hxβ_le : x ^ β ≤ x + 1 := by simpa using rpow_le_rpow_add_one hx hβ0 hβ1
    have hyβ_le : y ^ β ≤ y + 1 := by simpa using rpow_le_rpow_add_one hy hβ0 hβ1
    have hxα_le : x ^ α ≤ x + 1 := by simpa using rpow_le_rpow_add_one hx hα0 (le_trans hαβ hβ1)
    have hyα_le : y ^ α ≤ y + 1 := by simpa using rpow_le_rpow_add_one hy hα0 (le_trans hαβ hβ1)
    have hxα1_le : x ^ (α + 1) ≤ b x + 1 := rpow_le_rpow_add_one hx (by linarith) (by linarith)
    have hyα1_le : y ^ (α + 1) ≤ b y + 1 := rpow_le_rpow_add_one hy (by linarith) (by linarith)
    have h_expand : (x + y) * homogeneousKernel α β x y =
        x ^ (α + 1) * y ^ β + b x * y ^ α + x ^ α * b y + x ^ β * y ^ (α + 1) := by
      rw [homogeneousKernel_def]
      dsimp only [b]
      calc (x + y) * (x ^ α * y ^ β + x ^ β * y ^ α)
          = (x * x ^ α) * y ^ β + (x * x ^ β) * y ^ α +
              x ^ α * (y * y ^ β) + x ^ β * (y * y ^ α) := by ring
        _ = x ^ (α + 1) * y ^ β + x ^ (β + 1) * y ^ α +
              x ^ α * y ^ (β + 1) + x ^ β * y ^ (α + 1) := by
            rw [mul_rpow_self hx hα0, mul_rpow_self hx hβ0,
              mul_rpow_self hy hβ0, mul_rpow_self hy hα0]
    have h1 : x ^ (α + 1) * y ^ β ≤ (b x + 1) * (y + 1) :=
      mul_le_mul hxα1_le hyβ_le (Real.rpow_nonneg hy β) (by linarith [hb_nn x hx])
    have h2 : b x * y ^ α ≤ b x * (y + 1) := mul_le_mul_of_nonneg_left hyα_le (hb_nn x hx)
    have h3 : x ^ α * b y ≤ (x + 1) * b y := mul_le_mul_of_nonneg_right hxα_le (hb_nn y hy)
    have h4 : x ^ β * y ^ (α + 1) ≤ (x + 1) * (b y + 1) :=
      mul_le_mul hxβ_le hyα1_le (Real.rpow_nonneg hy (α + 1)) (by linarith)
    have hbx_nn : 0 ≤ b x := hb_nn x hx
    have hby_nn : 0 ≤ b y := hb_nn y hy
    rw [k1Kernel_def]; nlinarith
  · refine ⟨mul_pos hβ1_pos (Real.rpow_pos_of_pos zero_lt_two (β + 1)), ?_⟩
    suffices h_symm : ∀ x ≥ 0, ∀ y ≥ 0, x ≤ y →
        (b (x + y) - b x - b y) * homogeneousKernel α β x y ≤
          ((β + 1) * (2 : ℝ) ^ (β + 1)) * K2Kernel b x y by
      intro x hx y hy
      rcases le_or_gt x y with hxy | hyx
      · exact h_symm x hx y hy hxy
      · have h_swap := h_symm y hy x hx hyx.le
        have h_lhs : (b (x + y) - b x - b y) * homogeneousKernel α β x y =
            (b (y + x) - b y - b x) * homogeneousKernel α β y x := by
          rw [homogeneousKernel_def, homogeneousKernel_def, add_comm x y]; ring
        have h_rhs : K2Kernel b x y = K2Kernel b y x := by
          rw [k2Kernel_def, k2Kernel_def]; ring
        rw [h_lhs, h_rhs]; exact h_swap
    intro x hx y hy hxy
    have hC2_pos : 0 < (β + 1) * (2 : ℝ) ^ (β + 1) :=
      mul_pos hβ1_pos (Real.rpow_pos_of_pos zero_lt_two (β + 1))
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · dsimp only [b]
      simp only [zero_add, Real.zero_rpow hβ1_pos.ne', sub_zero, sub_self, zero_mul]
      exact mul_nonneg hC2_pos.le (k2Kernel_nonneg hb_nn le_rfl hy)
    · let r : ℝ := y / x
      have hr_ge1 : 1 ≤ r := (one_le_div hx_pos).mpr hxy
      have hr_pos : 0 < r := by linarith
      have hy_eq : y = r * x := (div_mul_cancel₀ y hx_pos.ne').symm
      have hxy_eq : x + y = x * (r + 1) := by calc x + y = x + r * x := by rw [hy_eq]
        _ = x * (r + 1) := by ring
      have hb_factor : b (x + y) - b x - b y =
          x ^ (β + 1) * ((r + 1) ^ (β + 1) - 1 - r ^ (β + 1)) := by
        dsimp only [b]
        rw [hxy_eq, hy_eq, Real.mul_rpow hx_pos.le (by linarith),
          Real.mul_rpow hr_pos.le hx_pos.le]; ring
      have hK_factor : homogeneousKernel α β x y = x ^ (α + β) * (r ^ α + r ^ β) := by
        rw [homogeneousKernel_def, hy_eq, Real.mul_rpow hr_pos.le hx_pos.le,
          Real.mul_rpow hr_pos.le hx_pos.le, Real.rpow_add hx_pos]; ring
      have h_mvt : (r + 1) ^ (β + 1) - r ^ (β + 1) ≤ (β + 1) * (2 : ℝ) ^ β * r ^ β := by
        have h_hasDeriv : ∀ t ∈ Icc r (r + 1),
            HasDerivAt (fun s : ℝ ↦ s ^ (β + 1)) ((β + 1) * t ^ β) t := fun t ht_mem ↦ by
          simpa using Real.hasDerivAt_rpow_const (p := β + 1)
            (Or.inl (by linarith [ht_mem.1] : (t : ℝ) ≠ 0))
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (β + 1))
          (fun s : ℝ ↦ (β + 1) * s ^ β) (by linarith : r < r + 1)
          (fun t ht_mem ↦ (h_hasDeriv t ht_mem).continuousAt.continuousWithinAt)
          (fun t ht_mem ↦ h_hasDeriv t (Ioo_subset_Icc_self ht_mem))
        have hslope : ((r + 1) ^ (β + 1) - r ^ (β + 1)) / ((r + 1) - r) =
            (r + 1) ^ (β + 1) - r ^ (β + 1) := by ring
        rw [hslope] at hc_eq
        have hc_le : c ^ β ≤ (r + 1) ^ β :=
          Real.rpow_le_rpow (by linarith [hc_mem.1]) hc_mem.2.le hβ0
        have hr1_le : (r + 1) ^ β ≤ (2 : ℝ) ^ β * r ^ β := by
          calc (r + 1) ^ β ≤ (2 * r) ^ β := Real.rpow_le_rpow (by linarith) (by linarith) hβ0
            _ = (2 : ℝ) ^ β * r ^ β := Real.mul_rpow zero_le_two hr_pos.le
        have hmul_c := mul_le_mul_of_nonneg_left (hc_le.trans hr1_le) hβ1_pos.le
        linarith
      have h_diff_le : (r + 1) ^ (β + 1) - 1 - r ^ (β + 1) ≤ (β + 1) * (2 : ℝ) ^ β * r ^ β := by
        linarith
      have hr_sum_le : r ^ α + r ^ β ≤ 2 * r := by
        have h1 : r ^ α ≤ r := by
          simpa using Real.rpow_le_rpow_of_exponent_le hr_ge1 (le_trans hαβ hβ1)
        have h2 : r ^ β ≤ r := by
          simpa using Real.rpow_le_rpow_of_exponent_le hr_ge1 hβ1
        linarith
      have hr_sum_nn : 0 ≤ r ^ α + r ^ β :=
        add_nonneg (Real.rpow_nonneg hr_pos.le α) (Real.rpow_nonneg hr_pos.le β)
      have hx_sum_le : x ^ (α + β) ≤ x + 1 := by
        simpa using rpow_le_rpow_add_one hx_pos.le (add_nonneg hα0 hβ0) hsum
      have hx_prod_nn : 0 ≤ x ^ (β + 1) * x ^ (α + β) :=
        mul_nonneg (Real.rpow_nonneg hx_pos.le (β + 1)) (Real.rpow_nonneg hx_pos.le (α + β))
      have h_comb : (b (x + y) - b x - b y) * homogeneousKernel α β x y ≤
          ((β + 1) * (2 : ℝ) ^ (β + 1)) * ((x + 1) * b y) := by
        calc (b (x + y) - b x - b y) * homogeneousKernel α β x y
            = (x ^ (β + 1) * x ^ (α + β)) *
                (((r + 1) ^ (β + 1) - 1 - r ^ (β + 1)) * (r ^ α + r ^ β)) := by
              rw [hb_factor, hK_factor]; ring
          _ ≤ (x ^ (β + 1) * x ^ (α + β)) *
                (((β + 1) * (2 : ℝ) ^ β * r ^ β) * (2 * r)) := by
              refine mul_le_mul_of_nonneg_left ?_ hx_prod_nn
              exact mul_le_mul h_diff_le hr_sum_le hr_sum_nn
                (mul_nonneg (mul_nonneg hβ1_pos.le (Real.rpow_nonneg zero_le_two β))
                  (Real.rpow_nonneg hr_pos.le β))
          _ = ((β + 1) * ((2 : ℝ) ^ β * 2)) * (x ^ (α + β) * (r * r ^ β * x ^ (β + 1))) := by
              ring
          _ = ((β + 1) * (2 : ℝ) ^ (β + 1)) * (x ^ (α + β) * (r * x) ^ (β + 1)) := by
              rw [mul_rpow_self hr_pos.le hβ0, ← Real.mul_rpow hr_pos.le hx_pos.le,
                ← Real.rpow_add_one two_ne_zero β]
          _ = ((β + 1) * (2 : ℝ) ^ (β + 1)) * (x ^ (α + β) * b y) := by rw [← hy_eq]
          _ ≤ ((β + 1) * (2 : ℝ) ^ (β + 1)) * ((x + 1) * b y) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx_sum_le (hb_nn y hy))
                hC2_pos.le
      have hK2_ge : (x + 1) * b y ≤ K2Kernel b x y := by
        have := hb_nn x hx; rw [k2Kernel_def]; nlinarith
      exact h_comb.trans (mul_le_mul_of_nonneg_left hK2_ge hC2_pos.le)

/-- **Proposition 5.5 (`\label{hk-prop}`, mass conservation corollary)**:
For $0 \le \alpha \le \beta \le 1$ with $\alpha + \beta \le 1$, any weak solution $u$ to the SCE
with kernel $K(x, y) = x^\alpha y^\beta + x^\beta y^\alpha$ and finite initial moments
$M_0(0), M_1(0), M^{\beta + 1}(0) < \infty$ conserves total mass: $M_1(t) = M_1(0)$ for all
$t \in [0, T]$. -/
theorem homogeneous_kernel_mass_conservation {α β : ℝ}
    (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hsum : α + β ≤ 1)
    {u₀ : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hu : IsWeakSolution (homogeneousKernel α β) u₀ T u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    (hMb_lt : genMomentENNReal u (fun x ↦ x ^ (β + 1)) 0 < ⊤) :
    ∀ t ∈ Icc (0 : ℝ) T,
      moment u 1 t = moment (fun y _ ↦ u₀ y) 1 0 ∧
      genMomentENNReal u (fun x ↦ x ^ (β + 1)) t < ⊤ := by
  obtain ⟨hK, hA1, hA2⟩ := homogeneous_kernel_satisfies_A1_A2 hα0 hαβ hβ1 hsum
  exact mass_conservation_of_A1_A2 hT hK hu hu₀_nonneg hu₀_inL1
    (Real.continuous_rpow_const (by linarith)).continuousOn
    (fun x hx ↦ Real.rpow_nonneg hx (β + 1)) hA1 hA2 hMb_lt

end HomogeneousKernels

section NonVacuityWitness

/-- **Joint non-vacuity witness for Theorem 5.3**:
For every $T > 0$, the constant kernel $K \equiv 1$, exponential initial datum $u_0(x) = e^{-x}$,
self-similar exponential solution $u(x, t) = \frac{4}{(t + 2)^2} \exp(-\frac{2 x}{t + 2})$,
constant weight $b(x) \equiv 1$, and constants $C_1 = C_2 = 1$ jointly satisfy all hypotheses and
conclusions of `mass_conservation_of_A1_A2`. -/
theorem expSolution_mass_conservation_witness {T : ℝ} (hT : 0 < T) :
    let b : ℝ → ℝ := fun _ ↦ 1
    IsCoagulationKernel constKernel ∧
    IsWeakSolution constKernel expInit T expSolution ∧
    (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ expInit x) ∧
    InL1Weighted expInit ∧
    ContinuousOn b (Ici (0 : ℝ)) ∧
    (∀ x ≥ 0, 0 ≤ b x) ∧
    SatisfiesA1 constKernel b 1 ∧
    SatisfiesA2 constKernel b 1 ∧
    genMomentENNReal expSolution b 0 < ⊤ ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      moment expSolution 1 t = moment (fun y _ ↦ expInit y) 1 0 ∧
      genMomentENNReal expSolution b t < ⊤ := by
  dsimp only
  let b : ℝ → ℝ := fun _ ↦ 1
  have hK : IsCoagulationKernel constKernel := constKernel_isCoagulationKernel
  have hu : IsWeakSolution constKernel expInit T expSolution :=
    expSolution_isGlobalWeakSolution_on hT
  have hu₀_nn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ expInit x :=
    ae_of_all _ fun x ↦ (Real.exp_pos (-x)).le
  have hu₀_inL1 : InL1Weighted expInit := expInit_inL1Weighted
  have hb : ContinuousOn b (Ici (0 : ℝ)) := continuousOn_const
  have hb_nn : ∀ x ≥ 0, 0 ≤ b x := fun _ _ ↦ zero_le_one
  have hA1 : SatisfiesA1 constKernel b 1 := by
    refine ⟨zero_lt_one, fun x hx y hy ↦ ?_⟩
    rw [k1Kernel_def]
    change (x + y) * 1 ≤ 1 * ((b x + x + 1) * (b y + y + 1))
    dsimp only [b]
    nlinarith
  have hA2 : SatisfiesA2 constKernel b 1 := by
    refine ⟨zero_lt_one, fun x hx y hy ↦ ?_⟩
    rw [k2Kernel_def]
    change (b (x + y) - b x - b y) * 1 ≤
      1 * ((b y + y + 1) * (x + 1) + (b x + x + 1) * (y + 1))
    dsimp only [b]
    nlinarith
  obtain ⟨hM0_init, _⟩ :=
    (inL1Weighted_nonneg_iff_moments hu₀_inL1.1.aemeasurable hu₀_nn).mp hu₀_inL1
  have hMb_lt : genMomentENNReal expSolution b 0 < ⊤ := by
    rw [(weakSolution_init_genMoment_eq hT hu hu₀_inL1 b).1, ← momentENNReal_zero_order]
    exact hM0_init
  exact ⟨hK, hu, hu₀_nn, hu₀_inL1, hb, hb_nn, hA1, hA2, hMb_lt,
    mass_conservation_of_A1_A2 hT hK hu hu₀_nn hu₀_inL1 hb hb_nn hA1 hA2 hMb_lt⟩

end NonVacuityWitness

end Papers.arxiv_2506_08017
