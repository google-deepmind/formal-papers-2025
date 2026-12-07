module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuf Fayziev, Shakhnoza Jumaeva, "On the
   Cauchy problem for the Langevin-type fractional equation", arXiv:2505.08252v1,
   https://arxiv.org/abs/2505.08252v1, DOI: https://doi.org/10.29229/uzmj.2025-2-10. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import PaperLib.Analysis.UnboundedOperator.SpectralPowers
public import Papers.arxiv_2505_08252.HilbertLangevin

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Papers.arxiv_2505_08252.HilbertOperatorCalculus
import Papers.arxiv_2505_08252.MittagLefflerEstimates
import Papers.arxiv_2505_08252.ScalarLangevinStrict
import Papers.arxiv_2505_08252.SpectralSeriesEstimates
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Function.MetricDerivative.Basic

/-!
# Inhomogeneous Strict Literal Bochner Caputo Existence for Theorem 1.2

Proves literal Bochner Caputo solution existence (`IsStrictHilbertLangevinSol`) for the
Hilbert-space Cauchy problem (Eq. (1.1), Definition 1.1, Theorem 1.2) with inhomogeneous forcing
$f$ differentiable on $[0, T]$ satisfying $f(0) \in D(A^\varepsilon)$ and
$f' \in C([0, T]; D(A^\varepsilon))$ (and in particular $C^1([0, T]; D(A^\varepsilon))$),
together with a concrete nonzero-forcing Sturm–Liouville non-vacuity witness on
$\ell^2(\mathbb{N}; \mathbb{C})$.

## Main declarations

* `Papers.arxiv_2505_08252.rpow_domain_and_continuousOn_of_hasDerivWithinAt`:
  domain membership $f(s) \in D(A^\varepsilon)$ and graph-norm continuity $A^\varepsilon f \in
  C([0, T]; H)$ from $f(0) \in D(A^\varepsilon)$ and $f' \in C([0, T]; D(A^\varepsilon))$.
* `Papers.arxiv_2505_08252.hilbertLangevinSol_isStrictHilbertLangevinSol_of_hasDerivWithinAt`:
  strict literal Bochner Caputo existence for inhomogeneous differentiable forcing with
  $f(0) \in D(A^\varepsilon)$ and $f' \in C([0, T]; D(A^\varepsilon))$.
* `Papers.arxiv_2505_08252.hilbertLangevinSol_isStrictHilbertLangevinSol_of_contDiffOn`:
  specialization to $f \in C^1([0, T]; H)$ with $f(0) \in D(A^\varepsilon)$ and
  $f' \in C([0, T]; D(A^\varepsilon))$.
* `Papers.arxiv_2505_08252.sturmLiouville_inhomog_strict_witness`:
  concrete nonzero-forcing Sturm–Liouville non-vacuity witness for strict and regularized
  well-posedness.

## Source correspondence

* `main.tex`: Section 1 (Eq. (1.1), Definition 1.1, Theorem 1.2, Eq. (1.2)) and Section 3
  (integration-by-parts regularity of the inhomogeneous Duhamel term, lines 378–407).
-/

public section

namespace Papers.arxiv_2505_08252

noncomputable section

open Filter _root_.MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Interval _root_.LinearPMap NNReal _root_.Real lp

section StrictInhomogeneous

private lemma summable_and_sqrt_tsum_add_add_le {a b c : ℕ → ℂ} {M₁ M₂ M₃ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (ha : Summable fun k : ℕ ↦ ‖a k‖ ^ 2) (hb : Summable fun k : ℕ ↦ ‖b k‖ ^ 2)
    (hc : Summable fun k : ℕ ↦ ‖c k‖ ^ 2)
    (ha_le : ∑' k : ℕ, ‖a k‖ ^ 2 ≤ M₁ ^ 2)
    (hb_le : ∑' k : ℕ, ‖b k‖ ^ 2 ≤ M₂ ^ 2)
    (hc_le : ∑' k : ℕ, ‖c k‖ ^ 2 ≤ M₃ ^ 2) :
    Summable (fun k : ℕ ↦ ‖a k + b k + c k‖ ^ 2) ∧
      Real.sqrt (∑' k : ℕ, ‖a k + b k + c k‖ ^ 2) ≤ 2 * (M₁ + M₂ + M₃) := by
  obtain ⟨hsum, htsum⟩ := tsum_norm_sq_add_add_le ha hb hc
  refine ⟨hsum, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  have hbound : 3 * ∑' k : ℕ, ‖a k‖ ^ 2 + 3 * ∑' k : ℕ, ‖b k‖ ^ 2 + 3 * ∑' k : ℕ, ‖c k‖ ^ 2 ≤
      3 * M₁ ^ 2 + 3 * M₂ ^ 2 + 3 * M₃ ^ 2 := by linarith
  have halg : 3 * M₁ ^ 2 + 3 * M₂ ^ 2 + 3 * M₃ ^ 2 ≤ (2 * (M₁ + M₂ + M₃)) ^ 2 := by
    nlinarith [mul_nonneg hM₁ hM₂, mul_nonneg hM₁ hM₃, mul_nonneg hM₂ hM₃]
  exact htsum.trans (hbound.trans halg)

private lemma integrableOn_rpow_sub_mul_rpow_Ioo {a b t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ a * s ^ b) (Ioo 0 t) := by
  have hbeta := Complex.betaIntegral_convergent (u := ((b + 1 : ℝ) : ℂ))
    (v := ((a + 1 : ℝ) : ℂ)) (by simpa using (by linarith : 0 < b + 1))
    (by simpa using (by linarith : 0 < a + 1))
  have hbeta_real : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ a * u ^ b) (Ioo 0 1) := by
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hbeta.norm).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    rw [norm_mul, show ((b + 1 : ℝ) : ℂ) - 1 = (b : ℂ) by push_cast; ring,
      show ((a + 1 : ℝ) : ℂ) - 1 = (a : ℂ) by push_cast; ring,
      show (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hu.1, Complex.norm_cpow_eq_rpow_re_of_pos hu1,
      Complex.ofReal_re, Complex.ofReal_re, mul_comm]
  have hmap : IntegrableOn (fun u : ℝ ↦ t ^ (a + b + 1) * ((1 - u) ^ a * u ^ b)) (Ioo 0 1) :=
    hbeta_real.const_mul _
  have hdiff : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun u : ℝ ↦ t * u) t (Ioo 0 1) u :=
    fun u _ ↦ by simpa using ((hasDerivAt_id u).const_mul t).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ t * u) (Ioo 0 1) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ ht.ne' h
  have hsub := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    (g := fun s : ℝ ↦ (t - s) ^ a * s ^ b) measurableSet_Ioo hdiff hinj).2
  have himg_eq : (fun u : ℝ ↦ t * u) '' Ioo (0 : ℝ) 1 = Ioo 0 t := by
    ext s; simp only [mem_image, mem_Ioo]; constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩; exact ⟨mul_pos ht hu0, by nlinarith⟩
    · rintro ⟨hs0, hst⟩
      exact ⟨s / t, ⟨div_pos hs0 ht, (div_lt_one ht).2 hst⟩, mul_div_cancel₀ s ht.ne'⟩
  rw [himg_eq] at hsub
  refine hsub (hmap.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo)
  have hts : t - t * u = t * (1 - u) := by ring
  have hpow : (t - t * u) ^ a * (t * u) ^ b = t ^ (a + b) * ((1 - u) ^ a * u ^ b) := by
    rw [hts, Real.mul_rpow ht.le (sub_nonneg.mpr hu.2.le), Real.mul_rpow ht.le hu.1.le,
      Real.rpow_add ht]
    ring
  rw [smul_eq_mul, abs_of_pos ht, hpow, Real.rpow_add ht, Real.rpow_one]; ring

private lemma integrableOn_three_rpow_env {c₁ c₂ c₃ b₁ b₂ t : ℝ} (hb₁ : -1 < b₁) (hb₂ : -1 < b₂)
    (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ 2 * (c₁ * s ^ b₁ + c₂ * s ^ b₂ + c₃)) (Ioo 0 t) := by
  have h1' : IntegrableOn (fun s : ℝ ↦ s ^ b₁) (Ioo 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).1
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := b₁) hb₁)
  have h2' : IntegrableOn (fun s : ℝ ↦ s ^ b₂) (Ioo 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).1
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := b₂) hb₂)
  have h3' : IntegrableOn (fun _ : ℝ ↦ c₃) (Ioo 0 t) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  exact (((h1'.const_mul c₁).add (h2'.const_mul c₂)).add h3').const_mul 2

private lemma integrableOn_kernel_mul_three_rpow_env {ρ c₁ c₂ c₃ b₁ b₂ t : ℝ} (hρ : ρ ∈ Ioo 0 1)
    (hb₁ : -1 < b₁) (hb₂ : -1 < b₂) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦
      |(t - s) ^ (-ρ) / Real.Gamma (1 - ρ)| * (2 * (c₁ * s ^ b₁ + c₂ * s ^ b₂ + c₃)))
      (Ioo 0 t) := by
  have hG : 0 < Real.Gamma (1 - ρ) := Real.Gamma_pos_of_pos (sub_pos.mpr hρ.2)
  have hρ_lt : -1 < -ρ := by linarith [hρ.2]
  have h1 : IntegrableOn (fun s : ℝ ↦
      (2 * c₁ / Real.Gamma (1 - ρ)) * ((t - s) ^ (-ρ) * s ^ b₁)) (Ioo 0 t) :=
    (integrableOn_rpow_sub_mul_rpow_Ioo hρ_lt hb₁ ht).const_mul _
  have h2 : IntegrableOn (fun s : ℝ ↦
      (2 * c₂ / Real.Gamma (1 - ρ)) * ((t - s) ^ (-ρ) * s ^ b₂)) (Ioo 0 t) :=
    (integrableOn_rpow_sub_mul_rpow_Ioo hρ_lt hb₂ ht).const_mul _
  have h3 : IntegrableOn (fun s : ℝ ↦
      (2 * c₃ / Real.Gamma (1 - ρ)) * ((t - s) ^ (-ρ) * s ^ (0 : ℝ))) (Ioo 0 t) :=
    (integrableOn_rpow_sub_mul_rpow_Ioo hρ_lt (by norm_num : (-1 : ℝ) < 0) ht).const_mul _
  refine ((h1.add h2).add h3).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  dsimp only [Pi.add_apply]
  rw [abs_of_pos (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _) hG), Real.rpow_zero, mul_one]
  ring

private lemma intervalIntegral_eq_sub_of_hasDerivWithinAt_hilbert {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F q : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt F (q t) (Icc 0 T) t)
    (hq_cont : ContinuousOn q (Icc 0 T)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∫ u in (0 : ℝ)..s, q u = F s - F 0 := by
  have hF_cont : ContinuousOn F (Icc 0 T) := fun t ht ↦ (hderiv t ht).continuousWithinAt
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simp
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hs_pos
    (fun t ht ↦ (hderiv t ⟨ht.1.le, ht.2.le.trans hs.2⟩).hasDerivAt
      (Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hs.2)))
    ((hq_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs_pos.le) ?_ ?_
  · exact (hF_cont.continuousWithinAt ⟨le_rfl, hT.le⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
        ⟨Iio s, isOpen_Iio, hs_pos, fun _ hx ↦ ⟨hx.2.le, hx.1.le.trans hs.2⟩⟩))
  · exact (hF_cont.continuousWithinAt hs).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
        ⟨Ioi 0, isOpen_Ioi, hs_pos, fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans hs.2⟩⟩))

/-- **Domain persistence and graph-norm continuity for differentiable $D(A^\varepsilon)$ forcing**:
if $f$ is differentiable on $[0, T]$ with continuous derivative $f' \in C([0, T]; D(A^\varepsilon))$
and $f(0) \in D(A^\varepsilon)$, then $f(s) \in D(A^\varepsilon)$ for all $s \in [0, T]$ and
$s \mapsto A^\varepsilon f(s)$ is continuous on $[0, T]$. -/
theorem rpow_domain_and_continuousOn_of_hasDerivWithinAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ℕ, 0 ≤ lam k) {ε T : ℝ} (hT : 0 < T) {f f' : ℝ → H}
    (hf_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    (hf0_dom : f 0 ∈ (A.rpow hA hA_nn ε).domain)
    (hf'_cont : ContinuousOn f' (Icc 0 T))
    (hf'_dom : ∀ s ∈ Icc 0 T, f' s ∈ (A.rpow hA hA_nn ε).domain)
    (hf'_rpow_cont : ContinuousOn (fun s ↦ if hs : s ∈ Icc 0 T then
      A.rpow hA hA_nn ε ⟨f' s, hf'_dom s hs⟩ else 0) (Icc 0 T)) :
    ∃ hf_dom : ∀ s ∈ Icc 0 T, f s ∈ (A.rpow hA hA_nn ε).domain,
      ContinuousOn (fun s ↦ if hs : s ∈ Icc 0 T then
        A.rpow hA hA_nn ε ⟨f s, hf_dom s hs⟩ else 0) (Icc 0 T) := by
  let w : ℝ → H := fun s ↦
    if hs : s ∈ Icc 0 T then A.rpow hA hA_nn ε ⟨f' s, hf'_dom s hs⟩ else 0
  have hw_int : IntervalIntegrable w volume 0 T := hf'_rpow_cont.intervalIntegrable_of_Icc hT.le
  have hf'_int : IntervalIntegrable f' volume 0 T := hf'_cont.intervalIntegrable_of_Icc hT.le
  have hsub_dom : ∀ s ∈ Icc 0 T, f s - f 0 ∈ (A.rpow hA hA_nn ε).domain := by
    intro s hs
    let W := ∫ u in (0 : ℝ)..s, w u
    have hsub_set : uIcc 0 s ⊆ Icc 0 T := by
      rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    have hw_int_s : IntervalIntegrable w volume 0 s :=
      hw_int.mono_set (by rwa [uIcc_of_le hT.le])
    have hf'_int_s : IntervalIntegrable f' volume 0 s :=
      hf'_int.mono_set (by rwa [uIcc_of_le hT.le])
    have hinner_W : ∀ k : ℕ,
        ⟪v k, W⟫_ℂ = ((lam k ^ ε : ℝ) : ℂ) * ⟪v k, f s - f 0⟫_ℂ := fun k ↦ by
      have hcomm1 : ⟪v k, W⟫_ℂ = ∫ u in (0 : ℝ)..s, ⟪v k, w u⟫_ℂ :=
        (innerSL ℂ (v k)).restrictScalars ℝ |>.intervalIntegral_comp_comm hw_int_s |>.symm
      have hcomm2 : ⟪v k, f s - f 0⟫_ℂ = ∫ u in (0 : ℝ)..s, ⟪v k, f' u⟫_ℂ := by
        rw [← intervalIntegral_eq_sub_of_hasDerivWithinAt_hilbert hT hf_deriv hf'_cont hs]
        exact (innerSL ℂ (v k)).restrictScalars ℝ |>.intervalIntegral_comp_comm hf'_int_s |>.symm
      have hcongr : ∫ u in (0 : ℝ)..s, ⟪v k, w u⟫_ℂ =
          ∫ u in (0 : ℝ)..s, ((lam k ^ ε : ℝ) : ℂ) * ⟪v k, f' u⟫_ℂ := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        have hu_mem : u ∈ Icc 0 T := hsub_set hu
        dsimp only [w]
        rw [dite_eq_left hu_mem]
        exact LinearPMap.inner_eigenbasis_rpow_apply hA hA_nn v hv hlam ε
          ⟨f' u, hf'_dom u hu_mem⟩ k
      rw [hcomm1, hcongr, intervalIntegral.integral_const_mul, hcomm2]
    refine (LinearPMap.mem_rpow_domain_iff_summable_of_hilbertBasis hA hA_nn v hv hlam ε
      (f s - f 0)).2 ?_
    refine (v.summable_norm_sq_inner W).congr fun k ↦ ?_
    rw [hinner_W k, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (hlam k) _), mul_pow,
      ← Real.rpow_natCast ((lam k) ^ ε) 2, ← Real.rpow_mul (hlam k), Nat.cast_ofNat,
      mul_comm ε 2]
  have hf_dom : ∀ s ∈ Icc 0 T, f s ∈ (A.rpow hA hA_nn ε).domain := fun s hs ↦ by
    have hadd := (A.rpow hA hA_nn ε).domain.add_mem hf0_dom (hsub_dom s hs)
    simpa [add_sub_cancel] using hadd
  refine ⟨hf_dom, ?_⟩
  have hEq : EqOn (fun s ↦ if hs : s ∈ Icc 0 T then A.rpow hA hA_nn ε ⟨f s, hf_dom s hs⟩ else 0)
      (fun s ↦ A.rpow hA hA_nn ε ⟨f 0, hf0_dom⟩ + ∫ u in (0 : ℝ)..s, w u) (Icc 0 T) := by
    intro s hs
    dsimp only
    rw [dite_eq_left hs]
    refine v.repr.injective (lp.ext (funext fun k ↦ ?_))
    simp only [v.repr_apply_apply]
    have hsub_set : uIcc 0 s ⊆ Icc 0 T := by
      rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    have hw_int_s : IntervalIntegrable w volume 0 s :=
      hw_int.mono_set (by rwa [uIcc_of_le hT.le])
    have hf'_int_s : IntervalIntegrable f' volume 0 s :=
      hf'_int.mono_set (by rwa [uIcc_of_le hT.le])
    have hcomm1 : ⟪v k, ∫ u in (0 : ℝ)..s, w u⟫_ℂ = ∫ u in (0 : ℝ)..s, ⟪v k, w u⟫_ℂ :=
      (innerSL ℂ (v k)).restrictScalars ℝ |>.intervalIntegral_comp_comm hw_int_s |>.symm
    have hcomm2 : ⟪v k, f s - f 0⟫_ℂ = ∫ u in (0 : ℝ)..s, ⟪v k, f' u⟫_ℂ := by
      rw [← intervalIntegral_eq_sub_of_hasDerivWithinAt_hilbert hT hf_deriv hf'_cont hs]
      exact (innerSL ℂ (v k)).restrictScalars ℝ |>.intervalIntegral_comp_comm hf'_int_s |>.symm
    have hcongr : ∫ u in (0 : ℝ)..s, ⟪v k, w u⟫_ℂ =
        ∫ u in (0 : ℝ)..s, ((lam k ^ ε : ℝ) : ℂ) * ⟪v k, f' u⟫_ℂ := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      have hu_mem : u ∈ Icc 0 T := hsub_set hu
      dsimp only [w]
      rw [dite_eq_left hu_mem]
      exact LinearPMap.inner_eigenbasis_rpow_apply hA hA_nn v hv hlam ε ⟨f' u, hf'_dom u hu_mem⟩ k
    rw [LinearPMap.inner_eigenbasis_rpow_apply hA hA_nn v hv hlam ε ⟨f s, hf_dom s hs⟩ k,
      inner_add_right, LinearPMap.inner_eigenbasis_rpow_apply hA hA_nn v hv hlam ε
        ⟨f 0, hf0_dom⟩ k,
      hcomm1, hcongr, intervalIntegral.integral_const_mul, ← hcomm2, inner_sub_right]
    ring
  have hcont_prim : ContinuousOn
      (fun s ↦ A.rpow hA hA_nn ε ⟨f 0, hf0_dom⟩ + ∫ u in (0 : ℝ)..s, w u) (Icc 0 T) :=
    continuousOn_const.add
      ((intervalIntegral.continuousOn_primitive_interval' hw_int
        (by rw [uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩)).mono
        (by rw [uIcc_of_le hT.le]))
  exact hcont_prim.congr hEq

private lemma scalarLangevinBetaDeriv_eq_intervalIntegral {α β lam : ℝ} (ψ_k : ℂ) (f_k : ℝ → ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    Complex.scalarLangevinBetaDeriv α β lam ψ_k f_k t =
      ψ_k * ((t ^ (α - β) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) ((α + 1 - β : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
      ∫ η in (0 : ℝ)..t, ((t - η) ^ (α - 1) : ℝ) •
        (Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam * (t - η) ^ α : ℝ) : ℂ)) * f_k η) := by
  rw [Complex.scalarLangevinBetaDeriv_def, prabhakarIntegral_def]
  congr 1
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ ?_
  simp only [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_mittagLeffler, Complex.ofReal_neg, neg_mul]
  ring

private lemma scalarLangevinAlphaDeriv_eq_intervalIntegral {α β lam : ℝ} (ψ_k : ℂ) (f_k : ℝ → ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    Complex.scalarLangevinAlphaDeriv α β lam ψ_k f_k t =
      ψ_k * Complex.mittagLeffler (α : ℂ) 1 (-((lam * t ^ α : ℝ) : ℂ)) +
      ∫ η in (0 : ℝ)..t, ((t - η) ^ (β - 1) : ℝ) •
        (Complex.mittagLeffler (α : ℂ) (β : ℂ) (-((lam * (t - η) ^ α : ℝ) : ℂ)) * f_k η) := by
  rw [Complex.scalarLangevinAlphaDeriv_def, prabhakarIntegral_def]
  congr 1
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ ?_
  simp only [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_mittagLeffler, Complex.ofReal_neg, neg_mul]
  ring

private lemma prabhakarIntegral_eq_intervalIntegral_norm {α γ lam : ℝ} (f_k : ℝ → ℂ)
    {s : ℝ} (hs : 0 ≤ s) :
    prabhakarIntegral α γ (-lam) 1 0 f_k s =
      ∫ η in (0 : ℝ)..s, ((s - η) ^ (γ - 1) : ℝ) •
        (Complex.mittagLeffler (α : ℂ) (γ : ℂ) (-((lam * (s - η) ^ α : ℝ) : ℂ)) * f_k η) := by
  rw [prabhakarIntegral_def, intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ ?_
  simp only [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_mittagLeffler, Complex.ofReal_neg, neg_mul]
  ring

/-- **Strict literal Bochner Caputo existence for inhomogeneous differentiable forcing**
(Theorem 1.2): for $0 < \alpha, \beta, \varepsilon < 1$, $T > 0$, positive eigenvalues
$\lambda_k > 0$, $\varphi, \psi \in D(A)$, and $f$ differentiable on $[0, T]$ with
$f(0) \in D(A^\varepsilon)$ and $f' \in C([0, T]; D(A^\varepsilon))$, `hilbertLangevinSol`
is a literal Bochner Caputo solution `IsStrictHilbertLangevinSol A α β T φ ψ f`. -/
theorem hilbertLangevinSol_isStrictHilbertLangevinSol_of_hasDerivWithinAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative) (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ℕ, 0 < lam k) {α β ε T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (hε : ε ∈ Ioo 0 1) (hT : 0 < T) (φ ψ : A.domain) {f f' : ℝ → H}
    (hf_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    (hf0_dom : f 0 ∈ (A.rpow hA hA_nn ε).domain)
    (hf'_cont : ContinuousOn f' (Icc 0 T))
    (hf'_dom : ∀ s ∈ Icc 0 T, f' s ∈ (A.rpow hA hA_nn ε).domain)
    (hf'_rpow_cont : ContinuousOn (fun s ↦ if hs : s ∈ Icc 0 T then
      A.rpow hA hA_nn ε ⟨f' s, hf'_dom s hs⟩ else 0) (Icc 0 T)) :
    IsStrictHilbertLangevinSol A α β T φ ψ f (hilbertLangevinSol v lam α β φ ψ f) := by
  have hlam_nn : ∀ k : ℕ, 0 ≤ lam k := fun k ↦ (hlam k).le
  have hf_cont : ContinuousOn f (Icc 0 T) := fun t ht ↦ (hf_deriv t ht).continuousWithinAt
  obtain ⟨hf_dom, hf_rpow_cont⟩ := rpow_domain_and_continuousOn_of_hasDerivWithinAt hA hA_nn v hv
    hlam_nn hT hf_deriv hf0_dom hf'_cont hf'_dom hf'_rpow_cont
  let u := hilbertLangevinSol v lam α β φ ψ f
  let g := hilbertLangevinAlphaDeriv v lam α β ψ f
  let yk : ℕ → ℝ → ℂ := fun k ↦
    Complex.scalarLangevinSol α β (lam k) ⟪v k, (φ : H)⟫_ℂ ⟪v k, (ψ : H)⟫_ℂ
      (fun η ↦ ⟪v k, f η⟫_ℂ)
  let gk : ℕ → ℝ → ℂ := fun k ↦
    Complex.scalarLangevinAlphaDeriv α β (lam k) ⟪v k, (ψ : H)⟫_ℂ (fun η ↦ ⟪v k, f η⟫_ℂ)
  let dyk : ℕ → ℝ → ℂ := fun k ↦
    Complex.scalarLangevinBetaDeriv α β (lam k) ⟪v k, (ψ : H)⟫_ℂ (fun η ↦ ⟪v k, f η⟫_ℂ)
  let lyk : ℕ → ℝ → ℂ := fun k t ↦ (lam k : ℂ) * yk k t
  have hf_deriv_k : ∀ k : ℕ, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun η ↦ ⟪v k, f η⟫_ℂ) ⟪v k, f' t⟫_ℂ (Icc 0 T) t := fun k t ht ↦
    ((innerSL ℂ (v k)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hf_deriv t ht)
  have hf'_cont_k : ∀ k : ℕ, ContinuousOn (fun η ↦ ⟪v k, f' η⟫_ℂ) (Icc 0 T) := fun k ↦
    ((innerSL ℂ (v k)).restrictScalars ℝ).continuous.comp_continuousOn hf'_cont
  have hsc := fun k : ℕ ↦ Complex.scalarLangevinSol_strict_deriv_data_of_hasDerivWithinAt
    (lam := lam k) hα hβ hT ⟪v k, (φ : H)⟫_ℂ ⟪v k, (ψ : H)⟫_ℂ (hf_deriv_k k) (hf'_cont_k k)
  let qy : ℕ → ℝ → ℂ := fun k t ↦
    ⟪v k, (ψ : H)⟫_ℂ * ((t ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * t ^ α : ℝ) : ℂ)) +
      ⟪v k, f 0⟫_ℂ * ((t ^ (α + β - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ) (-((lam k * t ^ α : ℝ) : ℂ)) +
      prabhakarIntegral α (α + β) (-lam k) 1 0 (fun η ↦ ⟪v k, f' η⟫_ℂ) t
  let qg : ℕ → ℝ → ℂ := fun k t ↦
    -(lam k : ℂ) * ⟪v k, (ψ : H)⟫_ℂ * ((t ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * t ^ α : ℝ) : ℂ)) +
      ⟪v k, f 0⟫_ℂ * ((t ^ (β - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) (β : ℂ) (-((lam k * t ^ α : ℝ) : ℂ)) +
      prabhakarIntegral α β (-lam k) 1 0 (fun η ↦ ⟪v k, f' η⟫_ℂ) t
  have hψ_dom_sum : Summable fun k : ℕ ↦ (lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2 :=
    (LinearPMap.mem_domain_iff_summable_sq_mul_norm_sq_of_hilbertBasis hA v hv ψ).1 ψ.2
  have hφ_dom_sum : Summable fun k : ℕ ↦ (lam k) ^ 2 * ‖⟪v k, (φ : H)⟫_ℂ‖ ^ 2 :=
    (LinearPMap.mem_domain_iff_summable_sq_mul_norm_sq_of_hilbertBasis hA v hv φ).1 φ.2
  have hf0_rpow_sum : Summable fun k : ℕ ↦ (lam k) ^ (2 * ε) * ‖⟪v k, f 0⟫_ℂ‖ ^ 2 :=
    (LinearPMap.mem_rpow_domain_iff_summable_of_hilbertBasis hA hA_nn v hv hlam_nn ε
      (f 0)).1 hf0_dom
  obtain ⟨M₀_f', hM₀_f'⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'_cont
  let Mf' : ℝ := max M₀_f' 0
  have hMf'_nn : 0 ≤ Mf' := le_max_right _ _
  have hMf'_bd : ∀ s ∈ Icc 0 T, ∑' k : ℕ, ‖⟪v (k + 0), f' s⟫_ℂ‖ ^ 2 ≤ Mf' ^ 2 := fun s hs ↦ by
    simpa [v.tsum_norm_sq_inner (f' s)] using
      pow_le_pow_left₀ (norm_nonneg _) ((hM₀_f' s hs).trans (le_max_left _ _)) 2
  obtain ⟨M₀_εf', hM₀_εf'⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'_rpow_cont
  let Mεf' : ℝ := max M₀_εf' 0
  have hMεf'_nn : 0 ≤ Mεf' := le_max_right _ _
  have hMεf'_bd : ∀ s ∈ Icc 0 T,
      ∑' k : ℕ, (lam (k + 0)) ^ (2 * ε) * ‖⟪v (k + 0), f' s⟫_ℂ‖ ^ 2 ≤ Mεf' ^ 2 := fun s hs ↦ by
    have hparsev := LinearPMap.norm_sq_rpow_apply_eq_tsum_of_hilbertBasis hA hA_nn v hv hlam_nn ε
      ⟨f' s, hf'_dom s hs⟩
    have hbd := (hM₀_εf' s hs).trans (le_max_left M₀_εf' 0)
    rw [dite_eq_left hs] at hbd
    simpa [← hparsev] using pow_le_pow_left₀ (norm_nonneg _) hbd 2
  let Mα := mlNegConst hα α
  let Mαβ := mlNegConst hα (α + β)
  let Mβ := mlNegConst hα β
  let Rαβ := mlRpowConst hα ((α + β : ℝ) : ℂ) hε
  have hMα_pos := mlNegConst_pos hα α
  have hMαβ_pos := mlNegConst_pos hα (α + β)
  have hMβ_pos := mlNegConst_pos hα β
  have hRαβ_pos := mlRpowConst_pos hα ((α + β : ℝ) : ℂ) hε
  let Cψ : ℝ := Real.sqrt (∑' k : ℕ, ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2)
  let CAψ : ℝ := Real.sqrt (∑' k : ℕ, (lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2)
  let Cf0 : ℝ := Real.sqrt (∑' k : ℕ, ‖⟪v k, f 0⟫_ℂ‖ ^ 2)
  let Cεf0 : ℝ := Real.sqrt (∑' k : ℕ, (lam k) ^ (2 * ε) * ‖⟪v k, f 0⟫_ℂ‖ ^ 2)
  let c₃_u : ℝ := (Mαβ * T ^ (α + β) / (α + β)) * Mf'
  let c₃_g : ℝ := (Mβ * T ^ β / β) * Mf'
  let c₃_Au : ℝ := (T ^ β * Rαβ * T ^ (ε * α) / (ε * α)) * Mεf'
  have hc₃_u_nn : 0 ≤ c₃_u := mul_nonneg
    (div_nonneg (mul_nonneg hMαβ_pos.le (Real.rpow_nonneg hT.le _)) (add_pos hα.1 hβ.1).le)
    hMf'_nn
  have hc₃_g_nn : 0 ≤ c₃_g := mul_nonneg
    (div_nonneg (mul_nonneg hMβ_pos.le (Real.rpow_nonneg hT.le _)) hβ.1.le) hMf'_nn
  have hc₃_Au_nn : 0 ≤ c₃_Au := mul_nonneg
    (div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hT.le _) hRαβ_pos.le)
      (Real.rpow_nonneg hT.le _)) (mul_pos hε.1 hα.1).le) hMεf'_nn
  let Bu : ℝ → ℝ := fun s ↦ 2 * ((Mα * Cψ) * s ^ (α - 1) + (Mαβ * Cf0) * s ^ (α + β - 1) + c₃_u)
  let Bg : ℝ → ℝ := fun s ↦ 2 * ((Mα * CAψ) * s ^ (α - 1) + (Mβ * Cf0) * s ^ (β - 1) + c₃_g)
  let BAu : ℝ → ℝ :=
    fun s ↦ 2 * ((Mα * CAψ) * s ^ (α - 1) + (Rαβ * T ^ β * Cεf0) * s ^ (ε * α - 1) + c₃_Au)
  have hqy_env : ∀ s ∈ Ioo 0 T,
      Summable (fun k : ℕ ↦ ‖qy k s‖ ^ 2) ∧ Real.sqrt (∑' k : ℕ, ‖qy k s‖ ^ 2) ≤ Bu s := by
    intro s hs
    have hsT : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    let a₁ : ℕ → ℂ := fun k ↦ ⟪v k, (ψ : H)⟫_ℂ * ((s ^ (α - 1) : ℝ) : ℂ) *
      Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))
    let a₂ : ℕ → ℂ := fun k ↦ ⟪v k, f 0⟫_ℂ * ((s ^ (α + β - 1) : ℝ) : ℂ) *
      Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))
    let a₃ : ℕ → ℂ := fun k ↦ prabhakarIntegral α (α + β) (-lam k) 1 0 (fun η ↦ ⟪v k, f' η⟫_ℂ) s
    have ha₁_bd : ∀ k : ℕ, ‖a₁ k‖ ^ 2 ≤ (Mα * s ^ (α - 1)) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2 := by
      intro k
      have hle : ‖a₁ k‖ ≤ (Mα * s ^ (α - 1)) * ‖⟪v k, (ψ : H)⟫_ℂ‖ := by
        dsimp only [a₁]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
        calc ‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1) *
              ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))‖
            ≤ ‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1) * Mα :=
              mul_le_mul_of_nonneg_left (norm_mittagLeffler_neg_mul_rpow_le hα α (hlam_nn k)
                hs.1.le) (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hs.1.le _))
          _ = (Mα * s ^ (α - 1)) * ‖⟪v k, (ψ : H)⟫_ℂ‖ := by ring
      calc ‖a₁ k‖ ^ 2 ≤ ((Mα * s ^ (α - 1)) * ‖⟪v k, (ψ : H)⟫_ℂ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = (Mα * s ^ (α - 1)) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2 := mul_pow _ _ 2
    have ha₂_bd : ∀ k : ℕ, ‖a₂ k‖ ^ 2 ≤
        (Mαβ * s ^ (α + β - 1)) ^ 2 * ‖⟪v k, f 0⟫_ℂ‖ ^ 2 := by
      intro k
      have hle : ‖a₂ k‖ ≤ (Mαβ * s ^ (α + β - 1)) * ‖⟪v k, f 0⟫_ℂ‖ := by
        dsimp only [a₂]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
        calc ‖⟪v k, f 0⟫_ℂ‖ * s ^ (α + β - 1) *
              ‖Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))‖
            ≤ ‖⟪v k, f 0⟫_ℂ‖ * s ^ (α + β - 1) * Mαβ :=
              mul_le_mul_of_nonneg_left (norm_mittagLeffler_neg_mul_rpow_le hα (α + β)
                (hlam_nn k) hs.1.le) (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hs.1.le _))
          _ = (Mαβ * s ^ (α + β - 1)) * ‖⟪v k, f 0⟫_ℂ‖ := by ring
      calc ‖a₂ k‖ ^ 2 ≤ ((Mαβ * s ^ (α + β - 1)) * ‖⟪v k, f 0⟫_ℂ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = (Mαβ * s ^ (α + β - 1)) ^ 2 * ‖⟪v k, f 0⟫_ℂ‖ ^ 2 := mul_pow _ _ 2
    have ha₁_dom := (v.summable_norm_sq_inner (ψ : H)).mul_left ((Mα * s ^ (α - 1)) ^ 2)
    have ha₁_sum : Summable fun k : ℕ ↦ ‖a₁ k‖ ^ 2 :=
      ha₁_dom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) ha₁_bd
    have ha₁_tsum : ∑' k : ℕ, ‖a₁ k‖ ^ 2 ≤ (Mα * Cψ * s ^ (α - 1)) ^ 2 := by
      have hsq : Cψ ^ 2 = ∑' k : ℕ, ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2 :=
        Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)
      calc ∑' k : ℕ, ‖a₁ k‖ ^ 2
          ≤ ∑' k : ℕ, (Mα * s ^ (α - 1)) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2 :=
            ha₁_sum.tsum_le_tsum ha₁_bd ha₁_dom
        _ = (Mα * s ^ (α - 1)) ^ 2 * ∑' k : ℕ, ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2 := tsum_mul_left
        _ = (Mα * Cψ * s ^ (α - 1)) ^ 2 := by rw [← hsq]; ring
    have ha₂_dom := (v.summable_norm_sq_inner (f 0)).mul_left ((Mαβ * s ^ (α + β - 1)) ^ 2)
    have ha₂_sum : Summable fun k : ℕ ↦ ‖a₂ k‖ ^ 2 :=
      ha₂_dom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) ha₂_bd
    have ha₂_tsum : ∑' k : ℕ, ‖a₂ k‖ ^ 2 ≤ (Mαβ * Cf0 * s ^ (α + β - 1)) ^ 2 := by
      have hsq : Cf0 ^ 2 = ∑' k : ℕ, ‖⟪v k, f 0⟫_ℂ‖ ^ 2 :=
        Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)
      calc ∑' k : ℕ, ‖a₂ k‖ ^ 2
          ≤ ∑' k : ℕ, (Mαβ * s ^ (α + β - 1)) ^ 2 * ‖⟪v k, f 0⟫_ℂ‖ ^ 2 :=
            ha₂_sum.tsum_le_tsum ha₂_bd ha₂_dom
        _ = (Mαβ * s ^ (α + β - 1)) ^ 2 * ∑' k : ℕ, ‖⟪v k, f 0⟫_ℂ‖ ^ 2 := tsum_mul_left
        _ = (Mαβ * Cf0 * s ^ (α + β - 1)) ^ 2 := by rw [← hsq]; ring
    obtain ⟨ha₃_sum_raw, ha₃_tsum_raw⟩ := tsum_norm_rpow_mittagLeffler_integral_tail_le v hlam_nn
      hα (add_pos hα.1 hβ.1) (α + β) hMf'_nn hf'_cont 0 hMf'_bd hsT
    have ha₃_congr : ∀ k : ℕ, a₃ k = ∫ η in (0 : ℝ)..s, ((s - η) ^ (α + β - 1) : ℝ) •
        (Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ) (-((lam (k + 0) * (s - η) ^ α : ℝ) :
          ℂ)) * ⟪v (k + 0), f' η⟫_ℂ) := fun k ↦ by
      simpa using prabhakarIntegral_eq_intervalIntegral_norm (α := α) (γ := α + β)
        (lam := lam k) (fun η ↦ ⟪v k, f' η⟫_ℂ) hs.1.le
    have ha₃_sum : Summable fun k : ℕ ↦ ‖a₃ k‖ ^ 2 := ha₃_sum_raw.congr fun k ↦ by rw [ha₃_congr k]
    have ha₃_tsum : ∑' k : ℕ, ‖a₃ k‖ ^ 2 ≤ c₃_u ^ 2 := by
      simpa [ha₃_congr, c₃_u, mul_pow] using ha₃_tsum_raw
    have hcombined := summable_and_sqrt_tsum_add_add_le
      (mul_nonneg (mul_nonneg hMα_pos.le (Real.sqrt_nonneg _)) (Real.rpow_nonneg hs.1.le _))
      (mul_nonneg (mul_nonneg hMαβ_pos.le (Real.sqrt_nonneg _)) (Real.rpow_nonneg hs.1.le _))
      hc₃_u_nn ha₁_sum ha₂_sum ha₃_sum ha₁_tsum ha₂_tsum ha₃_tsum
    simpa [qy, a₁, a₂, a₃, Bu] using hcombined
  have hqg_env : ∀ s ∈ Ioo 0 T,
      Summable (fun k : ℕ ↦ ‖qg k s‖ ^ 2) ∧ Real.sqrt (∑' k : ℕ, ‖qg k s‖ ^ 2) ≤ Bg s := by
    intro s hs
    have hsT : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    let a₁ : ℕ → ℂ := fun k ↦ -(lam k : ℂ) * ⟪v k, (ψ : H)⟫_ℂ * ((s ^ (α - 1) : ℝ) : ℂ) *
      Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))
    let a₂ : ℕ → ℂ := fun k ↦ ⟪v k, f 0⟫_ℂ * ((s ^ (β - 1) : ℝ) : ℂ) *
      Complex.mittagLeffler (α : ℂ) (β : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))
    let a₃ : ℕ → ℂ := fun k ↦ prabhakarIntegral α β (-lam k) 1 0 (fun η ↦ ⟪v k, f' η⟫_ℂ) s
    have ha₁_bd : ∀ k : ℕ, ‖a₁ k‖ ^ 2 ≤
        (Mα * s ^ (α - 1)) ^ 2 * ((lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2) := by
      intro k
      have hle : ‖a₁ k‖ ≤ (Mα * s ^ (α - 1)) * (lam k * ‖⟪v k, (ψ : H)⟫_ℂ‖) := by
        dsimp only [a₁]
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (hlam_nn k), Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
        calc lam k * ‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1) *
              ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))‖
            ≤ lam k * ‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1) * Mα :=
              mul_le_mul_of_nonneg_left (norm_mittagLeffler_neg_mul_rpow_le hα α (hlam_nn k)
                hs.1.le) (mul_nonneg (mul_nonneg (hlam_nn k) (norm_nonneg _))
                  (Real.rpow_nonneg hs.1.le _))
          _ = (Mα * s ^ (α - 1)) * (lam k * ‖⟪v k, (ψ : H)⟫_ℂ‖) := by ring
      calc ‖a₁ k‖ ^ 2 ≤ ((Mα * s ^ (α - 1)) * (lam k * ‖⟪v k, (ψ : H)⟫_ℂ‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = (Mα * s ^ (α - 1)) ^ 2 * ((lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2) := by ring
    have ha₂_bd : ∀ k : ℕ, ‖a₂ k‖ ^ 2 ≤ (Mβ * s ^ (β - 1)) ^ 2 * ‖⟪v k, f 0⟫_ℂ‖ ^ 2 := by
      intro k
      have hle : ‖a₂ k‖ ≤ (Mβ * s ^ (β - 1)) * ‖⟪v k, f 0⟫_ℂ‖ := by
        dsimp only [a₂]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
        calc ‖⟪v k, f 0⟫_ℂ‖ * s ^ (β - 1) *
              ‖Complex.mittagLeffler (α : ℂ) (β : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))‖
            ≤ ‖⟪v k, f 0⟫_ℂ‖ * s ^ (β - 1) * Mβ :=
              mul_le_mul_of_nonneg_left (norm_mittagLeffler_neg_mul_rpow_le hα β (hlam_nn k)
                hs.1.le) (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hs.1.le _))
          _ = (Mβ * s ^ (β - 1)) * ‖⟪v k, f 0⟫_ℂ‖ := by ring
      calc ‖a₂ k‖ ^ 2 ≤ ((Mβ * s ^ (β - 1)) * ‖⟪v k, f 0⟫_ℂ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = (Mβ * s ^ (β - 1)) ^ 2 * ‖⟪v k, f 0⟫_ℂ‖ ^ 2 := mul_pow _ _ 2
    have ha₁_dom := hψ_dom_sum.mul_left ((Mα * s ^ (α - 1)) ^ 2)
    have ha₁_sum : Summable fun k : ℕ ↦ ‖a₁ k‖ ^ 2 :=
      ha₁_dom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) ha₁_bd
    have ha₁_tsum : ∑' k : ℕ, ‖a₁ k‖ ^ 2 ≤ (Mα * CAψ * s ^ (α - 1)) ^ 2 := by
      have hsq : CAψ ^ 2 = ∑' k : ℕ, (lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2 :=
        Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity)
      calc ∑' k : ℕ, ‖a₁ k‖ ^ 2
          ≤ ∑' k : ℕ, (Mα * s ^ (α - 1)) ^ 2 * ((lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2) :=
            ha₁_sum.tsum_le_tsum ha₁_bd ha₁_dom
        _ = (Mα * s ^ (α - 1)) ^ 2 * ∑' k : ℕ, (lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2 :=
            tsum_mul_left
        _ = (Mα * CAψ * s ^ (α - 1)) ^ 2 := by rw [← hsq]; ring
    have ha₂_dom := (v.summable_norm_sq_inner (f 0)).mul_left ((Mβ * s ^ (β - 1)) ^ 2)
    have ha₂_sum : Summable fun k : ℕ ↦ ‖a₂ k‖ ^ 2 :=
      ha₂_dom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) ha₂_bd
    have ha₂_tsum : ∑' k : ℕ, ‖a₂ k‖ ^ 2 ≤ (Mβ * Cf0 * s ^ (β - 1)) ^ 2 := by
      have hsq : Cf0 ^ 2 = ∑' k : ℕ, ‖⟪v k, f 0⟫_ℂ‖ ^ 2 :=
        Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)
      calc ∑' k : ℕ, ‖a₂ k‖ ^ 2
          ≤ ∑' k : ℕ, (Mβ * s ^ (β - 1)) ^ 2 * ‖⟪v k, f 0⟫_ℂ‖ ^ 2 :=
            ha₂_sum.tsum_le_tsum ha₂_bd ha₂_dom
        _ = (Mβ * s ^ (β - 1)) ^ 2 * ∑' k : ℕ, ‖⟪v k, f 0⟫_ℂ‖ ^ 2 := tsum_mul_left
        _ = (Mβ * Cf0 * s ^ (β - 1)) ^ 2 := by rw [← hsq]; ring
    obtain ⟨ha₃_sum_raw, ha₃_tsum_raw⟩ := tsum_norm_rpow_mittagLeffler_integral_tail_le v hlam_nn
      hα hβ.1 β hMf'_nn hf'_cont 0 hMf'_bd hsT
    have ha₃_congr : ∀ k : ℕ, a₃ k = ∫ η in (0 : ℝ)..s, ((s - η) ^ (β - 1) : ℝ) •
        (Complex.mittagLeffler (α : ℂ) (β : ℂ) (-((lam (k + 0) * (s - η) ^ α : ℝ) : ℂ)) *
          ⟪v (k + 0), f' η⟫_ℂ) := fun k ↦ by
      simpa using prabhakarIntegral_eq_intervalIntegral_norm (α := α) (γ := β) (lam := lam k)
        (fun η ↦ ⟪v k, f' η⟫_ℂ) hs.1.le
    have ha₃_sum : Summable fun k : ℕ ↦ ‖a₃ k‖ ^ 2 := ha₃_sum_raw.congr fun k ↦ by rw [ha₃_congr k]
    have ha₃_tsum : ∑' k : ℕ, ‖a₃ k‖ ^ 2 ≤ c₃_g ^ 2 := by
      simpa [ha₃_congr, c₃_g, mul_pow] using ha₃_tsum_raw
    have hcombined := summable_and_sqrt_tsum_add_add_le
      (mul_nonneg (mul_nonneg hMα_pos.le (Real.sqrt_nonneg _)) (Real.rpow_nonneg hs.1.le _))
      (mul_nonneg (mul_nonneg hMβ_pos.le (Real.sqrt_nonneg _)) (Real.rpow_nonneg hs.1.le _))
      hc₃_g_nn ha₁_sum ha₂_sum ha₃_sum ha₁_tsum ha₂_tsum ha₃_tsum
    simpa [qg, a₁, a₂, a₃, Bg] using hcombined
  have hlqy_env : ∀ s ∈ Ioo 0 T,
      Summable (fun k : ℕ ↦ ‖(lam k : ℂ) * qy k s‖ ^ 2) ∧
        Real.sqrt (∑' k : ℕ, ‖(lam k : ℂ) * qy k s‖ ^ 2) ≤ BAu s := by
    intro s hs
    have hsT : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    let a₁ : ℕ → ℂ := fun k ↦ (lam k : ℂ) * (⟪v k, (ψ : H)⟫_ℂ * ((s ^ (α - 1) : ℝ) : ℂ) *
      Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ)))
    let a₂ : ℕ → ℂ := fun k ↦ (lam k : ℂ) * (⟪v k, f 0⟫_ℂ * ((s ^ (α + β - 1) : ℝ) : ℂ) *
      Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ) (-((lam k * s ^ α : ℝ) : ℂ)))
    let a₃ : ℕ → ℂ := fun k ↦ (lam k : ℂ) *
      prabhakarIntegral α (α + β) (-lam k) 1 0 (fun η ↦ ⟪v k, f' η⟫_ℂ) s
    have ha₁_bd : ∀ k : ℕ, ‖a₁ k‖ ^ 2 ≤
        (Mα * s ^ (α - 1)) ^ 2 * ((lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2) := by
      intro k
      have hle : ‖a₁ k‖ ≤ (Mα * s ^ (α - 1)) * (lam k * ‖⟪v k, (ψ : H)⟫_ℂ‖) := by
        dsimp only [a₁]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_nn k), norm_mul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
        calc lam k * (‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1) *
              ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))‖)
            ≤ lam k * (‖⟪v k, (ψ : H)⟫_ℂ‖ * s ^ (α - 1) * Mα) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (norm_mittagLeffler_neg_mul_rpow_le hα α (hlam_nn k) hs.1.le)
                (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hs.1.le _))) (hlam_nn k)
          _ = (Mα * s ^ (α - 1)) * (lam k * ‖⟪v k, (ψ : H)⟫_ℂ‖) := by ring
      calc ‖a₁ k‖ ^ 2 ≤ ((Mα * s ^ (α - 1)) * (lam k * ‖⟪v k, (ψ : H)⟫_ℂ‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = (Mα * s ^ (α - 1)) ^ 2 * ((lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2) := by ring
    have ha₂_bd : ∀ k : ℕ, ‖a₂ k‖ ^ 2 ≤
        (Rαβ * T ^ β * s ^ (ε * α - 1)) ^ 2 * ((lam k) ^ (2 * ε) * ‖⟪v k, f 0⟫_ℂ‖ ^ 2) := by
      intro k
      have hml := mlRpowConst_spec hα ((α + β : ℝ) : ℂ) hε (hlam k) hs.1
      have hsβ : s ^ β ≤ T ^ β := Real.rpow_le_rpow hs.1.le hs.2.le hβ.1.le
      have hspow : s ^ (α + β - 1) = s ^ β * s ^ (α - 1) := by
        rw [← Real.rpow_add hs.1, show β + (α - 1) = α + β - 1 by ring]
      have hlam_exp : lam k * (lam k) ^ (ε - 1) = (lam k) ^ ε := by
        calc lam k * (lam k) ^ (ε - 1)
            = (lam k) ^ (1 : ℝ) * (lam k) ^ (ε - 1) := by rw [Real.rpow_one]
          _ = (lam k) ^ (1 + (ε - 1)) := (Real.rpow_add (hlam k) 1 (ε - 1)).symm
          _ = (lam k) ^ ε := by ring_nf
      have hle : ‖a₂ k‖ ≤
          (Rαβ * T ^ β * s ^ (ε * α - 1)) * ((lam k) ^ ε * ‖⟪v k, f 0⟫_ℂ‖) := by
        dsimp only [a₂]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_nn k), norm_mul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _), hspow]
        calc lam k * (‖⟪v k, f 0⟫_ℂ‖ * (s ^ β * s ^ (α - 1)) *
              ‖Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ) (-((lam k * s ^ α : ℝ) : ℂ))‖)
            = ‖⟪v k, f 0⟫_ℂ‖ * s ^ β * lam k *
                ‖((s ^ (α - 1) : ℝ) : ℂ) * Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ)
                  (-((lam k * s ^ α : ℝ) : ℂ))‖ := by
                rw [norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
                ring
          _ ≤ ‖⟪v k, f 0⟫_ℂ‖ * T ^ β * lam k *
                (Rαβ * (lam k) ^ (ε - 1) * s ^ (ε * α - 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsβ (norm_nonneg _)) (hlam_nn k))
                hml (norm_nonneg _)
                (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hT.le _)) (hlam_nn k))
          _ = (Rαβ * T ^ β * s ^ (ε * α - 1)) *
                ((lam k * (lam k) ^ (ε - 1)) * ‖⟪v k, f 0⟫_ℂ‖) := by ring
          _ = (Rαβ * T ^ β * s ^ (ε * α - 1)) * ((lam k) ^ ε * ‖⟪v k, f 0⟫_ℂ‖) := by
                rw [hlam_exp]
      calc ‖a₂ k‖ ^ 2 ≤
            ((Rαβ * T ^ β * s ^ (ε * α - 1)) * ((lam k) ^ ε * ‖⟪v k, f 0⟫_ℂ‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = (Rαβ * T ^ β * s ^ (ε * α - 1)) ^ 2 * ((lam k) ^ (2 * ε) * ‖⟪v k, f 0⟫_ℂ‖ ^ 2) := by
            have hlam2 : ((lam k) ^ ε) ^ 2 = (lam k) ^ (2 * ε) := by
              rw [← Real.rpow_natCast ((lam k) ^ ε) 2, ← Real.rpow_mul (hlam_nn k) ε (2 : ℕ),
                Nat.cast_ofNat, mul_comm ε 2]
            simp only [mul_pow, hlam2]
    have ha₁_dom := hψ_dom_sum.mul_left ((Mα * s ^ (α - 1)) ^ 2)
    have ha₁_sum : Summable fun k : ℕ ↦ ‖a₁ k‖ ^ 2 :=
      ha₁_dom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) ha₁_bd
    have ha₁_tsum : ∑' k : ℕ, ‖a₁ k‖ ^ 2 ≤ (Mα * CAψ * s ^ (α - 1)) ^ 2 := by
      have hsq : CAψ ^ 2 = ∑' k : ℕ, (lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2 :=
        Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity)
      calc ∑' k : ℕ, ‖a₁ k‖ ^ 2
          ≤ ∑' k : ℕ, (Mα * s ^ (α - 1)) ^ 2 * ((lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2) :=
            ha₁_sum.tsum_le_tsum ha₁_bd ha₁_dom
        _ = (Mα * s ^ (α - 1)) ^ 2 * ∑' k : ℕ, (lam k) ^ 2 * ‖⟪v k, (ψ : H)⟫_ℂ‖ ^ 2 :=
            tsum_mul_left
        _ = (Mα * CAψ * s ^ (α - 1)) ^ 2 := by rw [← hsq]; ring
    have ha₂_dom := hf0_rpow_sum.mul_left ((Rαβ * T ^ β * s ^ (ε * α - 1)) ^ 2)
    have ha₂_sum : Summable fun k : ℕ ↦ ‖a₂ k‖ ^ 2 :=
      ha₂_dom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) ha₂_bd
    have ha₂_tsum : ∑' k : ℕ, ‖a₂ k‖ ^ 2 ≤ (Rαβ * T ^ β * Cεf0 * s ^ (ε * α - 1)) ^ 2 := by
      have hsq : Cεf0 ^ 2 = ∑' k : ℕ, (lam k) ^ (2 * ε) * ‖⟪v k, f 0⟫_ℂ‖ ^ 2 :=
        Real.sq_sqrt (tsum_nonneg fun k ↦
          mul_nonneg (Real.rpow_nonneg (hlam_nn k) _) (sq_nonneg _))
      calc ∑' k : ℕ, ‖a₂ k‖ ^ 2
          ≤ ∑' k : ℕ, (Rαβ * T ^ β * s ^ (ε * α - 1)) ^ 2 *
              ((lam k) ^ (2 * ε) * ‖⟪v k, f 0⟫_ℂ‖ ^ 2) :=
            ha₂_sum.tsum_le_tsum ha₂_bd ha₂_dom
        _ = (Rαβ * T ^ β * s ^ (ε * α - 1)) ^ 2 *
              ∑' k : ℕ, (lam k) ^ (2 * ε) * ‖⟪v k, f 0⟫_ℂ‖ ^ 2 := tsum_mul_left
        _ = (Rαβ * T ^ β * Cεf0 * s ^ (ε * α - 1)) ^ 2 := by rw [← hsq]; ring
    obtain ⟨ha₃_sum_raw, ha₃_tsum_raw⟩ := tsum_norm_mul_duhamel_integral_tail_le hA hA_nn v hv
      hlam hα hβ.1 hε hMεf'_nn hf'_cont hf'_dom 0 hMεf'_bd hsT
    have ha₃_congr : ∀ k : ℕ, a₃ k = (lam (k + 0) : ℂ) * ∫ η in (0 : ℝ)..s,
        ((s - η) ^ (α + β - 1) : ℝ) •
          (Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ)
            (-((lam (k + 0) * (s - η) ^ α : ℝ) : ℂ)) * ⟪v (k + 0), f' η⟫_ℂ) := fun k ↦ by
      dsimp only [a₃]
      rw [prabhakarIntegral_eq_intervalIntegral_norm (α := α) (γ := α + β) (lam := lam k)
        (fun η ↦ ⟪v k, f' η⟫_ℂ) hs.1.le]
      simp
    have ha₃_sum : Summable fun k : ℕ ↦ ‖a₃ k‖ ^ 2 := ha₃_sum_raw.congr fun k ↦ by rw [ha₃_congr k]
    have ha₃_tsum : ∑' k : ℕ, ‖a₃ k‖ ^ 2 ≤ c₃_Au ^ 2 := by
      simpa [ha₃_congr, c₃_Au, Rαβ, Complex.ofReal_add, mul_pow] using ha₃_tsum_raw
    have hcombined := summable_and_sqrt_tsum_add_add_le
      (mul_nonneg (mul_nonneg hMα_pos.le (Real.sqrt_nonneg _)) (Real.rpow_nonneg hs.1.le _))
      (mul_nonneg (mul_nonneg (mul_nonneg hRαβ_pos.le (Real.rpow_nonneg hT.le _))
        (Real.sqrt_nonneg _)) (Real.rpow_nonneg hs.1.le _))
      hc₃_Au_nn ha₁_sum ha₂_sum ha₃_sum ha₁_tsum ha₂_tsum ha₃_tsum
    have ha_eq : ∀ k : ℕ, (lam k : ℂ) * qy k s = a₁ k + a₂ k + a₃ k := fun k ↦ by
      dsimp only [qy, a₁, a₂, a₃]; ring
    simpa [ha_eq, BAu, Rαβ, Complex.ofReal_add] using hcombined
  have hBu_int : IntegrableOn Bu (Ioo 0 T) :=
    integrableOn_three_rpow_env (by linarith [hα.1]) (by linarith [hα.1, hβ.1]) hT
  have hBg_int : IntegrableOn Bg (Ioo 0 T) :=
    integrableOn_three_rpow_env (by linarith [hα.1]) (by linarith [hβ.1]) hT
  have hBAu_int : IntegrableOn BAu (Ioo 0 T) :=
    integrableOn_three_rpow_env (by linarith [hα.1]) (by linarith [mul_pos hε.1 hα.1]) hT
  have hker_Bu : ∀ t ∈ Ioc 0 T,
      IntegrableOn (fun s ↦ |(t - s) ^ (-α) / Real.Gamma (1 - α)| * Bu s) (Ioo 0 t) :=
    fun t ht ↦ integrableOn_kernel_mul_three_rpow_env hα (by linarith [hα.1])
      (by linarith [hα.1, hβ.1]) ht.1
  have hker_Bg : ∀ t ∈ Ioc 0 T,
      IntegrableOn (fun s ↦ |(t - s) ^ (-β) / Real.Gamma (1 - β)| * Bg s) (Ioo 0 t) :=
    fun t ht ↦ integrableOn_kernel_mul_three_rpow_env hβ (by linarith [hα.1])
      (by linarith [hβ.1]) ht.1
  have hker_BAu : ∀ t ∈ Ioc 0 T,
      IntegrableOn (fun s ↦ |(t - s) ^ (-β) / Real.Gamma (1 - β)| * BAu s) (Ioo 0 t) :=
    fun t ht ↦ integrableOn_kernel_mul_three_rpow_env hβ (by linarith [hα.1])
      (by linarith [mul_pos hε.1 hα.1]) ht.1
  have hy_deriv_eq : ∀ s ∈ Ioo 0 T, ∀ k : ℕ, deriv (yk k) s = qy k s := fun s hs k ↦
    ((hsc k).2.1 s hs).deriv
  have hg_deriv_eq : ∀ s ∈ Ioo 0 T, ∀ k : ℕ, deriv (gk k) s = qg k s := fun s hs k ↦
    ((hsc k).2.2.2.1 s hs).deriv
  have hly_deriv_eq : ∀ s ∈ Ioo 0 T, ∀ k : ℕ, deriv (lyk k) s = (lam k : ℂ) * qy k s :=
    fun s hs k ↦ by
      have hd : deriv (lyk k) s = (lam k : ℂ) * deriv (yk k) s := deriv_const_mul_field _
      rw [hd, hy_deriv_eq s hs k]
  have hsum_yk_deriv : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Summable fun k : ℕ ↦ ‖deriv (yk k) s‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (hqy_env s hs).1.congr fun k ↦ by rw [hy_deriv_eq s hs k]
  have hBu_bd : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Real.sqrt (∑' k : ℕ, ‖deriv (yk k) s‖ ^ 2) ≤ Bu s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simpa only [hy_deriv_eq s hs _] using (hqy_env s hs).2
  have hsum_gk_deriv : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Summable fun k : ℕ ↦ ‖deriv (gk k) s‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (hqg_env s hs).1.congr fun k ↦ by rw [hg_deriv_eq s hs k]
  have hBg_bd : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Real.sqrt (∑' k : ℕ, ‖deriv (gk k) s‖ ^ 2) ≤ Bg s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simpa only [hg_deriv_eq s hs _] using (hqg_env s hs).2
  have hsum_lyk_deriv : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Summable fun k : ℕ ↦ ‖deriv (lyk k) s‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (hlqy_env s hs).1.congr fun k ↦ by rw [hly_deriv_eq s hs k]
  have hBAu_bd : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Real.sqrt (∑' k : ℕ, ‖deriv (lyk k) s‖ ^ 2) ≤ BAu s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simpa only [hly_deriv_eq s hs _] using (hlqy_env s hs).2
  have hyk_zero : Summable fun k : ℕ ↦ ‖yk k 0‖ ^ 2 := by
    simpa [yk, Complex.scalarLangevinSol_zero hα.1.ne'] using v.summable_norm_sq_inner (φ : H)
  have hgk_zero : Summable fun k : ℕ ↦ ‖gk k 0‖ ^ 2 := by
    simpa [gk, Complex.scalarLangevinAlphaDeriv_def, Real.zero_rpow hα.1.ne'] using
      v.summable_norm_sq_inner (ψ : H)
  have hlyk_zero : Summable fun k : ℕ ↦ ‖lyk k 0‖ ^ 2 := by
    refine hφ_dom_sum.congr fun k ↦ ?_
    simp [lyk, yk, Complex.scalarLangevinSol_zero hα.1.ne', mul_pow,
      Real.norm_of_nonneg (hlam_nn k)]
  have hlyk_ac : ∀ k : ℕ, AbsolutelyContinuousOnInterval (lyk k) 0 T := fun k ↦ by
    have hlip : LipschitzWith ‖(lam k : ℂ)‖₊ (fun z : ℂ ↦ (lam k : ℂ) * z) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, coe_nnNorm]
    exact hlip.comp_absolutelyContinuousOnInterval (hsc k).1
  obtain ⟨_, hu_ac, _, _⟩ := MeasureTheory.absolutelyContinuousOnInterval_tsum_hilbertBasis hT.le v
    (fun k ↦ (hsc k).1) hyk_zero hsum_yk_deriv hBu_int hBu_bd
  obtain ⟨_, hg_series_ac, _, _⟩ := MeasureTheory.absolutelyContinuousOnInterval_tsum_hilbertBasis
    hT.le v (fun k ↦ (hsc k).2.2.1) hgk_zero hsum_gk_deriv hBg_int hBg_bd
  obtain ⟨_, hAu_series_ac, _, _⟩ := MeasureTheory.absolutelyContinuousOnInterval_tsum_hilbertBasis
    hT.le v hlyk_ac hlyk_zero hsum_lyk_deriv hBAu_int hBAu_bd
  have hu_eq_fn : (fun t : ℝ ↦ ∑' k : ℕ, yk k t • v k) = u := by
    ext t; rfl
  have hg_eq_series : EqOn g (fun t : ℝ ↦ ∑' k : ℕ, gk k t • v k) (Icc 0 T) := fun t ht ↦ by
    simp only [g, gk, hilbertLangevinAlphaDeriv_def]
    exact tsum_congr fun k ↦ by
      rw [scalarLangevinAlphaDeriv_eq_intervalIntegral ⟪v k, (ψ : H)⟫_ℂ
        (fun η ↦ ⟪v k, f η⟫_ℂ) ht.1]
  rw [hu_eq_fn] at hu_ac
  have hg_ac : AbsolutelyContinuousOnInterval g 0 T :=
    hg_series_ac.congr (by simpa [uIcc_of_le hT.le] using hg_eq_series.symm)
  have hu_dom : ∀ t ∈ Icc 0 T, u t ∈ A.domain := fun t ht ↦
    hilbertLangevinSol_mem_domain hA hA_nn v hv hlam hα hβ hε φ ψ hf_cont hf_dom hf_rpow_cont ht
  let Au : ℝ → H := fun t ↦ if ht : t ∈ Icc 0 T then A ⟨u t, hu_dom t ht⟩ else 0
  have hAu_eq_series : EqOn Au (fun t ↦ ∑' k : ℕ, lyk k t • v k) (Icc 0 T) := fun t ht ↦ by
    dsimp only [Au]
    rw [dite_eq_left ht,
      apply_hilbertLangevinSol hA hA_nn v hv hlam hα hβ hε φ ψ hf_cont hf_dom hf_rpow_cont ht]
  have hAu_ac : AbsolutelyContinuousOnInterval Au 0 T :=
    hAu_series_ac.congr (by simpa [uIcc_of_le hT.le] using hAu_eq_series.symm)
  have hcap_u : ∀ t ∈ Ioc 0 T,
      RiemannLiouvilleIntegrable (1 - α) 0 (deriv u) t ∧ caputoDeriv α 0 u t = g t := fun t ht ↦ by
    obtain ⟨hRL, hcap⟩ := MeasureTheory.caputoDeriv_tsum_hilbertBasis_of_bound hT.le v
      (fun k ↦ (hsc k).1) hyk_zero hsum_yk_deriv hBu_int hBu_bd hα (Ioc_subset_Icc_self ht)
      (hker_Bu t ht)
    rw [hu_eq_fn] at hRL hcap
    refine ⟨hRL, hcap.trans ((tsum_congr fun k ↦ ?_).trans
      (hg_eq_series (Ioc_subset_Icc_self ht)).symm)⟩
    congr 1
    exact ((hsc k).2.2.2.2.1 t ht).2
  have hcap_g : ∀ t ∈ Ioc 0 T,
      RiemannLiouvilleIntegrable (1 - β) 0 (deriv g) t ∧
        caputoDeriv β 0 g t = ∑' k : ℕ, caputoDeriv β 0 (gk k) t • v k := fun t ht ↦ by
    obtain ⟨hRL_s, hcap_s⟩ := MeasureTheory.caputoDeriv_tsum_hilbertBasis_of_bound hT.le v
      (fun k ↦ (hsc k).2.2.1) hgk_zero hsum_gk_deriv hBg_int hBg_bd hβ (Ioc_subset_Icc_self ht)
      (hker_Bg t ht)
    have hRL_g : RiemannLiouvilleIntegrable (1 - β) 0 (deriv g) t :=
      hRL_s.congr ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        have hev_s : g =ᶠ[𝓝 s] fun r ↦ ∑' k : ℕ, gk k r • v k := by
          filter_upwards [Ioo_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2)] with r hr
          exact hg_eq_series (Ioo_subset_Icc_self hr)
        dsimp only
        rw [hev_s.deriv_eq])
    refine ⟨hRL_g, ?_⟩
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def] at hcap_s ⊢
    have hderiv_eq :
        (∫ s in Ioo 0 t, ((t - s) ^ (1 - β - 1) / Real.Gamma (1 - β)) • deriv g s) =
        ∫ s in Ioo 0 t, ((t - s) ^ (1 - β - 1) / Real.Gamma (1 - β)) •
          deriv (fun r ↦ ∑' k : ℕ, gk k r • v k) s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hev_s : g =ᶠ[𝓝 s] fun r ↦ ∑' k : ℕ, gk k r • v k := by
        filter_upwards [Ioo_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2)] with r hr
        exact hg_eq_series (Ioo_subset_Icc_self hr)
      rw [hev_s.deriv_eq]
    rw [hderiv_eq, hcap_s]
  have hcap_Au : ∀ t ∈ Ioc 0 T,
      RiemannLiouvilleIntegrable (1 - β) 0 (deriv Au) t ∧
        caputoDeriv β 0 Au t = hilbertLangevinApplyBetaDeriv v lam α β ψ f t := fun t ht ↦ by
    obtain ⟨hRL_s, hcap_s⟩ := MeasureTheory.caputoDeriv_tsum_hilbertBasis_of_bound hT.le v hlyk_ac
      hlyk_zero hsum_lyk_deriv hBAu_int hBAu_bd hβ (Ioc_subset_Icc_self ht) (hker_BAu t ht)
    have hRL_Au : RiemannLiouvilleIntegrable (1 - β) 0 (deriv Au) t :=
      hRL_s.congr ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        have hev_s : Au =ᶠ[𝓝 s] fun r ↦ ∑' k : ℕ, lyk k r • v k := by
          filter_upwards [Ioo_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2)] with r hr
          exact hAu_eq_series (Ioo_subset_Icc_self hr)
        dsimp only
        rw [hev_s.deriv_eq])
    refine ⟨hRL_Au, ?_⟩
    have hderiv_eq :
        caputoDeriv β 0 Au t = caputoDeriv β 0 (fun s ↦ ∑' k : ℕ, lyk k s • v k) t := by
      rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hev_s : Au =ᶠ[𝓝 s] fun r ↦ ∑' k : ℕ, lyk k r • v k := by
        filter_upwards [Ioo_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2)] with r hr
        exact hAu_eq_series (Ioo_subset_Icc_self hr)
      rw [hev_s.deriv_eq]
    rw [hderiv_eq, hcap_s]
    refine tsum_congr fun k ↦ ?_
    congr 1
    have hlyk_cap : caputoDeriv β 0 (lyk k) t = (lam k : ℂ) * caputoDeriv β 0 (yk k) t := by
      rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      have hd : deriv (lyk k) s = (lam k : ℂ) * deriv (yk k) s := deriv_const_mul_field _
      rw [hd, Complex.real_smul, Complex.real_smul]; ring
    rw [hlyk_cap, ((hsc k).2.2.2.2.2.1 t ht).2]
  have hcap_sum_eq : ∀ t ∈ Ioc 0 T,
      caputoDeriv β 0 g t + caputoDeriv β 0 Au t = f t := fun t ht ↦ by
    have htIcc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    refine v.repr.injective (lp.ext (funext fun k ↦ ?_))
    simp only [v.repr_apply_apply]
    have hinner_g : ∀ s ∈ Icc 0 T, ⟪v k, g s⟫_ℂ = gk k s := fun s hs ↦ by
      rw [inner_hilbertLangevinAlphaDeriv v hlam_nn hα hβ (ψ : H) hf_cont hs k,
        ← scalarLangevinAlphaDeriv_eq_intervalIntegral ⟪v k, (ψ : H)⟫_ℂ
          (fun η ↦ ⟪v k, f η⟫_ℂ) hs.1]
    have hinner_cap_g : ⟪v k, caputoDeriv β 0 g t⟫_ℂ = caputoDeriv β 0 (gk k) t := by
      rw [MeasureTheory.inner_eigenbasis_caputoDeriv_of_ac hT.le hg_ac v hβ htIcc
        (hcap_g t ht).1 k,
        caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hev : (fun r ↦ ⟪v k, g r⟫_ℂ) =ᶠ[𝓝 s] gk k := by
        filter_upwards [Ioo_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2)] with r hr
        exact hinner_g r (Ioo_subset_Icc_self hr)
      rw [hev.deriv_eq]
    have hinner_Au : ∀ s ∈ Icc 0 T, ⟪v k, Au s⟫_ℂ = lyk k s := fun s hs ↦ by
      rw [hAu_eq_series hs]
      have hsum_Au : Summable fun j : ℕ ↦ ‖lyk j s‖ ^ 2 := by
        have hdom_s := (LinearPMap.mem_domain_iff_summable_sq_mul_norm_sq_of_hilbertBasis hA v hv
          (u s)).1 (hu_dom s hs)
        refine hdom_s.congr fun j ↦ ?_
        have hinner_u : ⟪v j, u s⟫_ℂ = yk j s :=
          inner_hilbertLangevinSol v hlam_nn hα hβ (φ : H) (ψ : H) hf_cont hs j
        simp only [lyk, hinner_u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_nn j),
          mul_pow]
      exact inner_eq_of_summable_norm_sq v hsum_Au k
    have hinner_cap_Au : ⟪v k, caputoDeriv β 0 Au t⟫_ℂ = caputoDeriv β 0 (lyk k) t := by
      rw [MeasureTheory.inner_eigenbasis_caputoDeriv_of_ac hT.le hAu_ac v hβ htIcc
        (hcap_Au t ht).1 k,
        caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hev : (fun r ↦ ⟪v k, Au r⟫_ℂ) =ᶠ[𝓝 s] lyk k := by
        filter_upwards [Ioo_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2)] with r hr
        exact hinner_Au r (Ioo_subset_Icc_self hr)
      rw [hev.deriv_eq]
    have hlyk_cap : caputoDeriv β 0 (lyk k) t = (lam k : ℂ) * caputoDeriv β 0 (yk k) t := by
      rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      have hd : deriv (lyk k) s = (lam k : ℂ) * deriv (yk k) s := deriv_const_mul_field _
      rw [hd, Complex.real_smul, Complex.real_smul]; ring
    rw [inner_add_right, hinner_cap_g, hinner_cap_Au, hlyk_cap,
      ((hsc k).2.2.2.2.2.1 t ht).2, ((hsc k).2.2.2.2.2.2 t ht).2]
    ring
  have hcap_Au_cont : ContinuousOn (caputoDeriv β 0 Au) (Ioc 0 T) :=
    (continuousOn_hilbertLangevinApplyBetaDeriv hA hA_nn v hv hlam hα hβ hε (ψ : H)
      hf_cont hf_dom hf_rpow_cont).congr fun t ht ↦ (hcap_Au t ht).2
  have hcap_g_cont : ContinuousOn (caputoDeriv β 0 g) (Ioc 0 T) :=
    ((hf_cont.mono Ioc_subset_Icc_self).sub hcap_Au_cont).congr fun t ht ↦
      eq_sub_of_add_eq (hcap_sum_eq t ht)
  let g_strict : ℝ → H := fun t ↦ if t = 0 then (ψ : H) else caputoDeriv α 0 u t
  have hg_strict_eq : EqOn g_strict g (Icc 0 T) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa [g_strict, g] using (hilbertLangevinAlphaDeriv_zero v lam hα.1.ne' β (ψ : H) f).symm
    · simp only [g_strict, ht_pos.ne', ↓reduceIte]
      exact (hcap_u t ⟨ht_pos, ht.2⟩).2
  have hg_strict_ac : AbsolutelyContinuousOnInterval g_strict 0 T :=
    hg_ac.congr (by simpa [uIcc_of_le hT.le] using hg_strict_eq.symm)
  have hg_strict_deriv : ∀ t ∈ Ioo 0 T, deriv g_strict t = deriv g t := fun t ht ↦ by
    have hev : g_strict =ᶠ[𝓝 t] g := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hg_strict_eq (Ioo_subset_Icc_self hs)
    exact hev.deriv_eq
  refine ⟨hu_ac, hilbertLangevinSol_zero v lam hα.1.ne' β φ ψ f,
    fun t ht ↦ (hcap_u t ht).1, hg_strict_ac,
    fun t ht ↦ (hcap_g t ht).1.congr ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
      dsimp only
      rw [hg_strict_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩]),
    hu_dom, hAu_ac, fun t ht ↦ (hcap_Au t ht).1, hcap_Au_cont,
    hcap_g_cont.congr fun t ht ↦ by
      rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hg_strict_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩],
    fun t ht ↦ ?_⟩
  have hcap_gs : caputoDeriv β 0 g_strict t = caputoDeriv β 0 g t := by
    rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
      riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [hg_strict_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩]
  rw [hcap_gs]
  exact hcap_sum_eq t ht

/-- **Strict literal Bochner Caputo existence for inhomogeneous $C^1([0, T]; D(A^\varepsilon))$
forcing** (Theorem 1.2): for $0 < \alpha, \beta, \varepsilon < 1$, $T > 0$, positive eigenvalues
$\lambda_k > 0$, $\varphi, \psi \in D(A)$, and $f \in C^1([0, T]; H)$ satisfying
$f(0) \in D(A^\varepsilon)$ and $\partial_t f \in C([0, T]; D(A^\varepsilon))$,
`hilbertLangevinSol` satisfies `IsStrictHilbertLangevinSol A α β T φ ψ f`. -/
theorem hilbertLangevinSol_isStrictHilbertLangevinSol_of_contDiffOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative) (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ℕ, 0 < lam k) {α β ε T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (hε : ε ∈ Ioo 0 1) (hT : 0 < T) (φ ψ : A.domain) {f : ℝ → H}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T))
    (hf0_dom : f 0 ∈ (A.rpow hA hA_nn ε).domain)
    (hf'_dom : ∀ s ∈ Icc 0 T, derivWithin f (Icc 0 T) s ∈ (A.rpow hA hA_nn ε).domain)
    (hf'_rpow_cont : ContinuousOn (fun s ↦ if hs : s ∈ Icc 0 T then
      A.rpow hA hA_nn ε ⟨derivWithin f (Icc 0 T) s, hf'_dom s hs⟩ else 0) (Icc 0 T)) :
    IsStrictHilbertLangevinSol A α β T φ ψ f (hilbertLangevinSol v lam α β φ ψ f) :=
  hilbertLangevinSol_isStrictHilbertLangevinSol_of_hasDerivWithinAt hA hA_nn v hv hlam hα hβ hε hT
    φ ψ (fun t ht ↦ (hf.differentiableOn (by simp) t ht).hasDerivWithinAt) hf0_dom
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl) hf'_dom hf'_rpow_cont

/-- **Inhomogeneous non-vacuity witness for Theorem 1.2**: on the infinite-dimensional
Hilbert space $\ell^2(\mathbb{N}; \mathbb{C})$ with the unbounded positive self-adjoint
Sturm–Liouville operator `sturmLiouvilleOp` ($\lambda_k = (k + 1)^2$), for $\alpha = 1/2$,
$\beta = 1/3$, $T = 1$, $\varphi = v_0 \in D(A)$, $\psi = v_1 \in D(A)$, and nonzero
forcing $f(t) = t v_0 \in C^1([0, 1]; D(A^{1/4}))$, the explicit series solution
`hilbertLangevinSol` satisfies `IsStrictHilbertLangevinSol`, `IsRegularizedHilbertLangevinSol`,
and is unique in both classes. -/
theorem sturmLiouville_inhomog_strict_witness :
    let φ : sturmLiouvilleOp.domain :=
      ⟨sturmLiouvilleBasis 0, (sturmLiouvilleBasis_eigenvector 0).1⟩
    let ψ : sturmLiouvilleOp.domain :=
      ⟨sturmLiouvilleBasis 1, (sturmLiouvilleBasis_eigenvector 1).1⟩
    let f : ℝ → lp (fun _ : ℕ ↦ ℂ) 2 := fun t ↦ (t : ℂ) • sturmLiouvilleBasis 0
    let u := hilbertLangevinSol sturmLiouvilleBasis sturmLiouvilleEigenvalue (1 / 2) (1 / 3) φ ψ f
    IsStrictHilbertLangevinSol sturmLiouvilleOp (1 / 2) (1 / 3) 1 φ ψ f u ∧
      IsRegularizedHilbertLangevinSol sturmLiouvilleOp (1 / 2) (1 / 3) 1 φ ψ f u ∧
      (∀ w, IsStrictHilbertLangevinSol sturmLiouvilleOp (1 / 2) (1 / 3) 1 φ ψ f w →
        ∀ t ∈ Icc (0 : ℝ) 1, w t = u t) := by
  intro φ ψ f u
  have hε : (1 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have h0_rpow : sturmLiouvilleBasis 0 ∈
      (sturmLiouvilleOp.rpow isSelfAdjoint_sturmLiouvilleOp isNonnegative_sturmLiouvilleOp
        (1 / 4)).domain :=
    LinearPMap.domain_le_rpow_domain_of_le isSelfAdjoint_sturmLiouvilleOp
      isNonnegative_sturmLiouvilleOp hε.1.le hε.2.le (sturmLiouvilleBasis_eigenvector 0).1
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt f (sturmLiouvilleBasis 0) (Icc (0 : ℝ) 1) t := fun t _ ↦ by
    have hd := (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const (sturmLiouvilleBasis 0)
    exact hd.hasDerivWithinAt.congr_deriv (by simp)
  have hf0_dom : f 0 ∈
      (sturmLiouvilleOp.rpow isSelfAdjoint_sturmLiouvilleOp isNonnegative_sturmLiouvilleOp
        (1 / 4)).domain := by
    have hf0 : f 0 = 0 := by
      dsimp only [f]
      rw [Complex.ofReal_zero, zero_smul]
    rw [hf0]
    exact Submodule.zero_mem _
  have hf'_rpow_cont : ContinuousOn (fun s : ℝ ↦ if hs : s ∈ Icc (0 : ℝ) 1 then
      sturmLiouvilleOp.rpow isSelfAdjoint_sturmLiouvilleOp isNonnegative_sturmLiouvilleOp (1 / 4)
        ⟨sturmLiouvilleBasis 0, h0_rpow⟩ else 0) (Icc (0 : ℝ) 1) :=
    (continuousOn_const (c := sturmLiouvilleOp.rpow isSelfAdjoint_sturmLiouvilleOp
      isNonnegative_sturmLiouvilleOp (1 / 4) ⟨sturmLiouvilleBasis 0, h0_rpow⟩)).congr
      fun _ hs ↦ by simp [hs]
  have hstrict : IsStrictHilbertLangevinSol sturmLiouvilleOp (1 / 2) (1 / 3) 1 φ ψ f u :=
    hilbertLangevinSol_isStrictHilbertLangevinSol_of_hasDerivWithinAt
      isSelfAdjoint_sturmLiouvilleOp isNonnegative_sturmLiouvilleOp sturmLiouvilleBasis
      sturmLiouvilleBasis_eigenvector sturmLiouvilleEigenvalue_pos (by norm_num) (by norm_num) hε
      zero_lt_one φ ψ hf_deriv hf0_dom continuousOn_const (fun _ _ ↦ h0_rpow) hf'_rpow_cont
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := fun t ht ↦ (hf_deriv t ht).continuousWithinAt
  exact ⟨hstrict,
    hstrict.toRegularized sturmLiouvilleBasis (by norm_num) (by norm_num) zero_lt_one hf_cont,
    fun w hw _ ht ↦ eq_hilbertLangevinSol_of_isStrictHilbertLangevinSol
      isSelfAdjoint_sturmLiouvilleOp sturmLiouvilleBasis sturmLiouvilleBasis_eigenvector
      (fun k ↦ (sturmLiouvilleEigenvalue_pos k).le) (by norm_num) (by norm_num) zero_lt_one
      hf_cont hw ht⟩

end StrictInhomogeneous

end

end Papers.arxiv_2505_08252
