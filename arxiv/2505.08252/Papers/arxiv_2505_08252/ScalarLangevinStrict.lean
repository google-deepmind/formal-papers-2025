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

public import Papers.arxiv_2505_08252.ScalarLangevin

import Papers.arxiv_2505_08252.MittagLefflerEstimates
import TauCeti.MeasureTheory.Function.MetricDerivative.Basic

/-!
# Strict Literal Bochner Caputo Existence for the Scalar Fractional Langevin Problem

Proves strict literal Bochner Caputo solution existence (`IsStrictScalarLangevinSol`) for the
explicit scalar solution `Complex.scalarLangevinSol` when the forcing `f` is differentiable with
continuous derivative (in particular $C^1([0, T]; \mathbb{C})$ or $f = 0$).

## Main declarations

* `Papers.arxiv_2505_08252.Complex.scalarLangevinSol_strict_deriv_data_of_hasDerivWithinAt`,
  `Papers.arxiv_2505_08252.Complex.scalarLangevinSol_isStrictScalarLangevinSol_of_hasDerivWithinAt`:
  modal derivative data and strict literal Caputo solution existence for differentiable forcing
  with continuous derivative.
* `Papers.arxiv_2505_08252.Complex.scalarLangevinSol_isStrictScalarLangevinSol_of_contDiffOn`:
  strict literal Caputo solution existence for $f \in C^1([0, T]; \mathbb{C})$.
* `Papers.arxiv_2505_08252.Complex.scalarLangevinSol_isStrictScalarLangevinSol_zero`:
  strict literal Caputo solution existence for homogeneous forcing $f = 0$.

## Source correspondence

* `main.tex`: Section 2, Lemma 2.5 and Eq. (2.1).
-/

public section

namespace Papers.arxiv_2505_08252

noncomputable section

open Filter _root_.MeasureTheory Set Topology
open scoped _root_.Real

namespace Complex
open _root_.Complex

private lemma hasDerivAt_mittagLeffler_one_neg_rpow_scalar {α : ℝ} (hα : 0 < α) (lam : ℝ) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ mittagLeffler (α : ℂ) 1 (-((lam * s ^ α : ℝ) : ℂ)))
      (-(lam : ℂ) * ((t ^ (α - 1) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) (α : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) t := by
  have hd := hasDerivAt_ofReal_rpow_mul_mittagLeffler hα 1 (-(lam : ℂ)) ht
  have hev : (fun s : ℝ ↦ mittagLeffler (α : ℂ) 1 (-((lam * s ^ α : ℝ) : ℂ))) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ((s ^ ((1 : ℝ) - 1) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((1 : ℝ) : ℂ) (-(lam : ℂ) * ((s ^ α : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds ht] with s _
    simp only [sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul, Complex.ofReal_mul, neg_mul]
  have hd' := hd.congr_of_eventuallyEq hev
  convert hd' using 1
  have hshift := mul_mittagLeffler_add_left (α := (α : ℂ)) (by simpa using hα)
    0 (-((lam * t ^ α : ℝ) : ℂ))
  rw [add_zero, Gamma_zero, inv_zero, sub_zero] at hshift
  have hpow : ((t ^ (α - 1) : ℝ) : ℂ) = ((t ^ (-1 : ℝ) : ℝ) : ℂ) * ((t ^ α : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, show α - 1 = -1 + α by ring, Real.rpow_add ht]
  rw [show (1 : ℝ) - 2 = -1 by ring, show (1 : ℝ) - 1 = 0 by ring, Complex.ofReal_zero]
  simp only [Complex.ofReal_mul, neg_mul] at hshift ⊢
  rw [← hshift, hpow]; ring

private lemma intervalIntegrable_rpow_mul_mittagLeffler {α σ lam T : ℝ} (hα : 0 < α)
    (hσ : 0 < σ) (hT : 0 ≤ T) (p : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ ((t ^ (σ - 1) : ℝ) : ℂ) *
      mittagLeffler (α : ℂ) (p : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) volume 0 T := by
  have hpow_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (σ - 1)) volume 0 T := by
    simpa using intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (r := σ - 1)
      (by linarith)
  have hpow_α : Continuous (fun t : ℝ ↦ (t ^ α : ℝ)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hα.le
  have hml_cont : Continuous (fun t : ℝ ↦
      mittagLeffler (α : ℂ) (p : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) :=
    (differentiable_mittagLeffler (by simpa using hα) _).continuous.comp
      ((ofRealCLM.continuous.comp (continuous_const.mul hpow_α)).neg)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hml_cont.norm.continuousOn (s := Icc 0 T))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT]
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ((t ^ (σ - 1) : ℝ) : ℂ) *
      mittagLeffler (α : ℂ) (p : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) (volume.restrict (Ioo 0 T)) :=
    (ContinuousOn.mul
      (ofRealCLM.continuous.comp_continuousOn
        (continuousOn_id.rpow_const fun _ (hx : _ ∈ Ioo 0 T) ↦ Or.inl hx.1.ne'))
      hml_cont.continuousOn).aestronglyMeasurable measurableSet_Ioo
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).1
    (hpow_int.norm.const_mul (max M 0))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((hM ⟨t, Ioo_subset_Icc_self ht, rfl⟩).trans (le_max_left M 0))
    (Real.rpow_nonneg ht.1.le _)

private lemma absolutelyContinuousOnInterval_of_hasDerivAt_integrable {h q : ℝ → ℂ} {T : ℝ}
    (hT : 0 ≤ T) (hh_cont : ContinuousOn h (Icc 0 T)) (hq_int : IntervalIntegrable q volume 0 T)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt h (q t) t) :
    AbsolutelyContinuousOnInterval h 0 T := by
  have hh_ftc : ∀ s ∈ Icc 0 T, ∫ u in (0 : ℝ)..s, q u = h s - h 0 := fun s hs ↦
    intervalIntegral_eq_sub_of_continuousOn_deriv hT hh_cont hq_int hderiv hs
  refine TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral
      (m := fun r ↦ ‖q r‖ₑ) (by rw [uIoc_of_le hT]; exact hq_int.1.2.ne) fun s hs r hr ↦ ?_
  rw [uIcc_of_le hT] at hs hr
  wlog hsr : s ≤ r generalizing s r
  · rw [edist_comm, uIoc_comm]; exact this r hr s hs (le_of_not_ge hsr)
  have hsub : uIcc 0 r ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT, uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
  have hsub2 : uIcc 0 s ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
  have hdiff : h r - h s = ∫ τ in s..r, q τ := by
    have h1 := hh_ftc r hr; have h2 := hh_ftc s hs
    rw [show h r - h s = (h r - h 0) - (h s - h 0) by ring, ← h1, ← h2]
    exact intervalIntegral.integral_interval_sub_left (hq_int.mono_set hsub)
      (hq_int.mono_set hsub2)
  rw [edist_comm, eDist_eq_eNorm_sub, hdiff, uIoc_of_le hsr, intervalIntegral.integral_of_le hsr]
  exact eNorm_integral_le_lintegral_eNorm q

private lemma prabhakarIntegral_eq_const_add_of_ftc {α σ lam T : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hT : 0 < T) {f f' : ℝ → ℂ} (_hf_cont : ContinuousOn f (Icc 0 T))
    (hf'_cont : ContinuousOn f' (Icc 0 T))
    (hftc : ∀ s ∈ Icc 0 T, f s = f 0 + riemannLiouvilleIntegral 1 0 f' s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    prabhakarIntegral α σ (-lam) 1 0 f t =
      f 0 * ((t ^ σ : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((σ + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
        riemannLiouvilleIntegral 1 0 (prabhakarIntegral α σ (-lam) 1 0 f') t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [Real.zero_rpow hσ.ne']
  have h1 : prabhakarIntegral α σ (-lam) 1 0 (fun _ : ℝ ↦ f 0) t =
      f 0 * ((t ^ σ : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((σ + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) := by
    rw [prabhakarIntegral_def]
    have hcongr : (∫ u in Ioo 0 t, Real.prabhakarKernel α σ (-lam) 1 (t - u) • f 0) =
        f 0 * riemannLiouvilleIntegral 1 0 (fun u ↦ ((u ^ (σ - 1) : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) (σ : ℂ) (-(lam : ℂ) * ((u ^ α : ℝ) : ℂ))) t := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun r ↦ ((r ^ (σ - 1) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) (σ : ℂ) (-(lam : ℂ) * ((r ^ α : ℝ) : ℂ))) t (a := 0) (b := t)
      rw [sub_self, sub_zero] at hsub
      rw [riemannLiouvilleIntegral_one_eq_intervalIntegral ht_pos.le, ← hsub,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_pos.le,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [Complex.real_smul, prabhakarKernel_one_ofReal_eq, Complex.ofReal_mul, neg_mul]; ring
    have hrl := MeasureTheory.riemannLiouvilleIntegral_ofReal_rpow_mul_mittagLeffler one_pos
      (β := σ) hσ hα (-(lam : ℂ)) ht_pos
    rw [show σ + 1 - 1 = σ by ring, neg_mul] at hrl
    rw [hcongr, hrl]
    simp only [Complex.ofReal_mul]; ring
  have h2 : prabhakarIntegral α σ (-lam) 1 0 (riemannLiouvilleIntegral 1 0 f') t =
      riemannLiouvilleIntegral 1 0 (prabhakarIntegral α σ (-lam) 1 0 f') t := by
    have h_inner : riemannLiouvilleIntegral 1 0 f' = prabhakarIntegral α 1 (-lam) 0 0 f' :=
      funext fun r ↦ (prabhakarIntegral_zero_gamma α 1 (-lam) 0 f' r).symm
    rw [h_inner, ← prabhakarIntegral_zero_gamma α 1 (-lam) 0,
      prabhakarIntegral_prabhakarIntegral hα hσ one_pos hf'_cont ht,
      prabhakarIntegral_prabhakarIntegral hα one_pos hσ hf'_cont ht,
      add_comm σ 1, add_zero, zero_add]
  have hf_int1 : IntegrableOn (fun u ↦ Real.prabhakarKernel α σ (-lam) 1 (t - u) • f 0)
      (Ioo 0 t) :=
    integrableOn_prabhakarKernel_smul_of_continuousOn hα hσ continuousOn_const
  have hf_int2 : IntegrableOn (fun u ↦ Real.prabhakarKernel α σ (-lam) 1 (t - u) •
      riemannLiouvilleIntegral 1 0 f' u) (Ioo 0 t) :=
    integrableOn_prabhakarKernel_smul_of_continuousOn hα hσ
      ((continuousOn_riemannLiouvilleIntegral one_pos hT.le hf'_cont).mono
        (Icc_subset_Icc_right ht.2))
  rw [prabhakarIntegral_def]
  have hsplit : (∫ u in Ioo 0 t, Real.prabhakarKernel α σ (-lam) 1 (t - u) • f u) =
      (∫ u in Ioo 0 t, Real.prabhakarKernel α σ (-lam) 1 (t - u) • f 0) +
        (∫ u in Ioo 0 t, Real.prabhakarKernel α σ (-lam) 1 (t - u) •
          riemannLiouvilleIntegral 1 0 f' u) := by
    rw [← integral_add hf_int1 hf_int2]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [hftc u ⟨hu.1.le, hu.2.le.trans ht.2⟩, smul_add]
  rw [hsplit]
  have h1' : (∫ u in Ioo 0 t, Real.prabhakarKernel α σ (-lam) 1 (t - u) • f 0) =
      prabhakarIntegral α σ (-lam) 1 0 (fun _ : ℝ ↦ f 0) t := by
    rw [prabhakarIntegral_def]
  have h2' : (∫ u in Ioo 0 t, Real.prabhakarKernel α σ (-lam) 1 (t - u) •
        riemannLiouvilleIntegral 1 0 f' u) =
      prabhakarIntegral α σ (-lam) 1 0 (riemannLiouvilleIntegral 1 0 f') t := by
    rw [prabhakarIntegral_def]
  rw [h1', h2', h1, h2]

/-- **Modal derivative and Caputo identity data for differentiable forcing** (Lemma 2.5):
collects absolute continuity, explicit interior derivatives `qy, qg`, and Riemann–Liouville
integrability together with `caputoDeriv α 0 y = g`, `caputoDeriv β 0 y = dy`, and
`caputoDeriv β 0 g = f - lam * dy`. -/
theorem scalarLangevinSol_strict_deriv_data_of_hasDerivWithinAt {α β lam T : ℝ}
    (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) (hT : 0 < T) (φ ψ : ℂ) {f f' : ℝ → ℂ}
    (hf_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    (hf'_cont : ContinuousOn f' (Icc 0 T)) :
    let y : ℝ → ℂ := scalarLangevinSol α β lam φ ψ f
    let g : ℝ → ℂ := scalarLangevinAlphaDeriv α β lam ψ f
    let dy : ℝ → ℂ := scalarLangevinBetaDeriv α β lam ψ f
    let qy : ℝ → ℂ := fun t ↦ ψ * ((t ^ (α - 1) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) (α : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
      f 0 * ((t ^ (α + β - 1) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
      prabhakarIntegral α (α + β) (-lam) 1 0 f' t
    let qg : ℝ → ℂ := fun t ↦ -(lam : ℂ) * ψ * ((t ^ (α - 1) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) (α : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
      f 0 * ((t ^ (β - 1) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) (β : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
      prabhakarIntegral α β (-lam) 1 0 f' t
    AbsolutelyContinuousOnInterval y 0 T ∧ (∀ t ∈ Ioo 0 T, HasDerivAt y (qy t) t) ∧
      AbsolutelyContinuousOnInterval g 0 T ∧ (∀ t ∈ Ioo 0 T, HasDerivAt g (qg t) t) ∧
      (∀ t ∈ Ioc 0 T, RiemannLiouvilleIntegrable (1 - α) 0 (deriv y) t ∧
        caputoDeriv α 0 y t = g t) ∧
      (∀ t ∈ Ioc 0 T, RiemannLiouvilleIntegrable (1 - β) 0 (deriv y) t ∧
        caputoDeriv β 0 y t = dy t) ∧
      (∀ t ∈ Ioc 0 T, RiemannLiouvilleIntegrable (1 - β) 0 (deriv g) t ∧
        caputoDeriv β 0 g t = f t - (lam : ℂ) * dy t) := by
  let y := scalarLangevinSol α β lam φ ψ f
  let g := scalarLangevinAlphaDeriv α β lam ψ f
  let dy := scalarLangevinBetaDeriv α β lam ψ f
  have hf_cont : ContinuousOn f (Icc 0 T) := fun t ht ↦ (hf_deriv t ht).continuousWithinAt
  have hftc : ∀ s ∈ Icc 0 T, f s = f 0 + riemannLiouvilleIntegral 1 0 f' s := fun s hs ↦ by
    have hf_ftc := intervalIntegral_eq_sub_of_continuousOn_deriv hT.le hf_cont
      (hf'_cont.intervalIntegrable_of_Icc hT.le)
      (fun t ht ↦ (hf_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hs
    rw [riemannLiouvilleIntegral_one_eq_intervalIntegral hs.1, hf_ftc]
    ring
  let qy : ℝ → ℂ := fun t ↦ ψ * ((t ^ (α - 1) : ℝ) : ℂ) *
      mittagLeffler (α : ℂ) (α : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
    f 0 * ((t ^ (α + β - 1) : ℝ) : ℂ) *
      mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
    prabhakarIntegral α (α + β) (-lam) 1 0 f' t
  let qg : ℝ → ℂ := fun t ↦ -(lam : ℂ) * ψ * ((t ^ (α - 1) : ℝ) : ℂ) *
      mittagLeffler (α : ℂ) (α : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
    f 0 * ((t ^ (β - 1) : ℝ) : ℂ) *
      mittagLeffler (α : ℂ) (β : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
    prabhakarIntegral α β (-lam) 1 0 f' t
  have hqy_int : IntervalIntegrable qy volume 0 T := by
    have h1 := (intervalIntegrable_rpow_mul_mittagLeffler (lam := lam) hα.1 hα.1 hT.le
      α).const_mul ψ
    have h2 := (intervalIntegrable_rpow_mul_mittagLeffler (lam := lam) hα.1 (add_pos hα.1 hβ.1)
      hT.le (α + β)).const_mul (f 0)
    have h3 : IntervalIntegrable (prabhakarIntegral α (α + β) (-lam) 1 0 f') volume 0 T :=
      (continuousOn_prabhakarIntegral (ω := -lam) (γ := 1) hα.1 (add_pos hα.1 hβ.1) hT.le
        hf'_cont).intervalIntegrable_of_Icc hT.le
    simpa [qy, mul_assoc] using (h1.add h2).add h3
  have hqg_int : IntervalIntegrable qg volume 0 T := by
    have h1 := (intervalIntegrable_rpow_mul_mittagLeffler (lam := lam) hα.1 hα.1 hT.le
      α).const_mul (-(lam : ℂ) * ψ)
    have h2 := (intervalIntegrable_rpow_mul_mittagLeffler (lam := lam) hα.1 hβ.1 hT.le
      β).const_mul (f 0)
    have h3 : IntervalIntegrable (prabhakarIntegral α β (-lam) 1 0 f') volume 0 T :=
      (continuousOn_prabhakarIntegral (ω := -lam) (γ := 1) hα.1 hβ.1 hT.le
        hf'_cont).intervalIntegrable_of_Icc hT.le
    simpa [qg, mul_assoc] using (h1.add h2).add h3
  have hy_hasDeriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (qy t) t := fun t ht ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ φ + ψ * ((s ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * s ^ α : ℝ) : ℂ)))
        (ψ * ((t ^ (α - 1) : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) (α : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) t := by
      have hd := (hasDerivAt_ofReal_rpow_mul_mittagLeffler hα.1 (α + 1) (-(lam : ℂ)) ht.1).const_mul
        ψ
      have hev : (fun s : ℝ ↦ ψ * ((s ^ α : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * s ^ α : ℝ) : ℂ))) =ᶠ[𝓝 t]
          fun s : ℝ ↦ ψ * (((s ^ (α + 1 - 1) : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-(lam : ℂ) * ((s ^ α : ℝ) : ℂ))) := by
        filter_upwards [Ioi_mem_nhds ht.1] with s _
        simp only [add_sub_cancel_right, Complex.ofReal_mul, neg_mul]; ring
      convert (hd.congr_of_eventuallyEq hev).const_add φ using 1
      simp only [show α + 1 - 2 = α - 1 by ring, show α + 1 - 1 = α by ring, Complex.ofReal_mul,
        neg_mul]; ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ f 0 * ((s ^ (α + β) : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((α + β + 1 : ℝ) : ℂ) (-((lam * s ^ α : ℝ) : ℂ)))
        (f 0 * ((t ^ (α + β - 1) : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) t := by
      have hd := (hasDerivAt_ofReal_rpow_mul_mittagLeffler hα.1 (α + β + 1) (-(lam : ℂ))
        ht.1).const_mul (f 0)
      have hev : (fun s : ℝ ↦ f 0 * ((s ^ (α + β) : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) ((α + β + 1 : ℝ) : ℂ) (-((lam * s ^ α : ℝ) : ℂ))) =ᶠ[𝓝 t]
          fun s : ℝ ↦ f 0 * (((s ^ (α + β + 1 - 1) : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) ((α + β + 1 : ℝ) : ℂ) (-(lam : ℂ) * ((s ^ α : ℝ) : ℂ))) := by
        filter_upwards [Ioi_mem_nhds ht.1] with s _
        simp only [add_sub_cancel_right, Complex.ofReal_mul, neg_mul]; ring
      convert hd.congr_of_eventuallyEq hev using 1
      simp only [show α + β + 1 - 2 = α + β - 1 by ring, add_sub_cancel_right, Complex.ofReal_mul,
        neg_mul]; ring
    have hd3 := hasDerivAt_riemannLiouvilleIntegral_one_of_continuousOn
      (continuousOn_prabhakarIntegral (ω := -lam) (γ := 1) hα.1 (add_pos hα.1 hβ.1) hT.le hf'_cont)
      ht
    have hev : y =ᶠ[𝓝 t] fun s ↦ (φ + ψ * ((s ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * s ^ α : ℝ) : ℂ))) +
        (f 0 * ((s ^ (α + β) : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((α + β + 1 : ℝ) : ℂ) (-((lam * s ^ α : ℝ) : ℂ)) +
          riemannLiouvilleIntegral 1 0 (prabhakarIntegral α (α + β) (-lam) 1 0 f') s) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hsT : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
      rw [show y s = scalarLangevinSol α β lam φ ψ f s from rfl,
        scalarLangevinSol_eq_const_add hα.1 φ ψ f hs.1.le,
        prabhakarIntegral_eq_const_add_of_ftc hα.1 (add_pos hα.1 hβ.1) hT hf_cont hf'_cont hftc hsT]
    exact ((hd1.add (hd2.add hd3)).congr_of_eventuallyEq hev).congr_deriv (by dsimp only [qy]; ring)
  have hg_hasDeriv : ∀ t ∈ Ioo 0 T, HasDerivAt g (qg t) t := fun t ht ↦ by
    have hd1 := (hasDerivAt_mittagLeffler_one_neg_rpow_scalar hα.1 lam ht.1).const_mul ψ
    have hd2 : HasDerivAt (fun s : ℝ ↦ f 0 * ((s ^ β : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((β + 1 : ℝ) : ℂ) (-((lam * s ^ α : ℝ) : ℂ)))
        (f 0 * ((t ^ (β - 1) : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) (β : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) t := by
      have hd := (hasDerivAt_ofReal_rpow_mul_mittagLeffler hα.1 (β + 1) (-(lam : ℂ)) ht.1).const_mul
        (f 0)
      have hev : (fun s : ℝ ↦ f 0 * ((s ^ β : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) ((β + 1 : ℝ) : ℂ) (-((lam * s ^ α : ℝ) : ℂ))) =ᶠ[𝓝 t]
          fun s : ℝ ↦ f 0 * (((s ^ (β + 1 - 1) : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) ((β + 1 : ℝ) : ℂ) (-(lam : ℂ) * ((s ^ α : ℝ) : ℂ))) := by
        filter_upwards [Ioi_mem_nhds ht.1] with s _
        simp only [add_sub_cancel_right, Complex.ofReal_mul, neg_mul]; ring
      convert hd.congr_of_eventuallyEq hev using 1
      simp only [show β + 1 - 2 = β - 1 by ring, add_sub_cancel_right, Complex.ofReal_mul,
        neg_mul]; ring
    have hd3 := hasDerivAt_riemannLiouvilleIntegral_one_of_continuousOn
      (continuousOn_prabhakarIntegral (ω := -lam) (γ := 1) hα.1 hβ.1 hT.le hf'_cont) ht
    have hev : g =ᶠ[𝓝 t] fun s ↦ (ψ * mittagLeffler (α : ℂ) 1 (-((lam * s ^ α : ℝ) : ℂ))) +
        (f 0 * ((s ^ β : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((β + 1 : ℝ) : ℂ) (-((lam * s ^ α : ℝ) : ℂ)) +
          riemannLiouvilleIntegral 1 0 (prabhakarIntegral α β (-lam) 1 0 f') s) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hsT : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
      rw [show g s = ψ * mittagLeffler (α : ℂ) 1 (-((lam * s ^ α : ℝ) : ℂ)) +
          prabhakarIntegral α β (-lam) 1 0 f s from rfl,
        prabhakarIntegral_eq_const_add_of_ftc hα.1 hβ.1 hT hf_cont hf'_cont hftc hsT]
    exact ((hd1.add (hd2.add hd3)).congr_of_eventuallyEq hev).congr_deriv (by dsimp only [qg]; ring)
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    continuousOn_scalarLangevinSol hα.1 hβ.1 hT.le φ ψ hf_cont
  have hpow_α : Continuous (fun t : ℝ ↦ (t ^ α : ℝ)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hα.1.le
  have hml1 : Continuous (fun t : ℝ ↦
      mittagLeffler (α : ℂ) 1 (-((lam * t ^ α : ℝ) : ℂ))) :=
    (differentiable_mittagLeffler (by simpa using hα.1) _).continuous.comp
      ((ofRealCLM.continuous.comp (continuous_const.mul hpow_α)).neg)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (continuous_const.mul hml1).continuousOn.add
      (continuousOn_prabhakarIntegral hα.1 hβ.1 hT.le hf_cont)
  have hy_ac : AbsolutelyContinuousOnInterval y 0 T :=
    absolutelyContinuousOnInterval_of_hasDerivAt_integrable hT.le hy_cont hqy_int hy_hasDeriv
  have hg_ac : AbsolutelyContinuousOnInterval g 0 T :=
    absolutelyContinuousOnInterval_of_hasDerivAt_integrable hT.le hg_cont hqg_int hg_hasDeriv
  have hrl_int_term : ∀ (c : ℂ) {σ p : ℝ} (hσ : 0 < σ) (hp : 0 < p) {t : ℝ}, 0 < t →
      RiemannLiouvilleIntegrable σ 0 (fun s : ℝ ↦ c * ((s ^ (p - 1) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) (p : ℂ) (-((lam * s ^ α : ℝ) : ℂ))) t := by
    intro c σ p hσ hp t ht
    convert MeasureTheory.riemannLiouvilleIntegrable_ofReal_rpow_mul_mittagLeffler
      hσ hp hα.1 c (-(lam : ℂ)) ht using 2 with s
    simp only [Complex.ofReal_mul, neg_mul]
  have hrl_term : ∀ (c : ℂ) {σ p : ℝ} (hσ : 0 < σ) (hp : 0 < p) {t : ℝ}, 0 < t →
      riemannLiouvilleIntegral σ 0 (fun s : ℝ ↦ c * ((s ^ (p - 1) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) (p : ℂ) (-((lam * s ^ α : ℝ) : ℂ))) t =
        c * ((t ^ (p + σ - 1) : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((p + σ : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) := by
    intro c σ p hσ hp t ht
    have hcongr : riemannLiouvilleIntegral σ 0 (fun s : ℝ ↦ c * ((s ^ (p - 1) : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) (p : ℂ) (-((lam * s ^ α : ℝ) : ℂ))) t =
        c * riemannLiouvilleIntegral σ 0 (fun s : ℝ ↦ ((s ^ (p - 1) : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) (p : ℂ) (-(lam : ℂ) * ((s ^ α : ℝ) : ℂ))) t := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_mul]; simp only [neg_mul]; ring
    rw [hcongr,
      MeasureTheory.riemannLiouvilleIntegral_ofReal_rpow_mul_mittagLeffler hσ (β := p) hp hα.1
        (-(lam : ℂ)) ht]
    simp only [Complex.ofReal_mul, neg_mul]; ring
  have hrl_prabh : ∀ {σ p : ℝ} (hσ : 0 < σ) (hp : 0 < p) {t : ℝ}, t ∈ Ioc 0 T →
      RiemannLiouvilleIntegrable σ 0 (prabhakarIntegral α p (-lam) 1 0 f') t ∧
        riemannLiouvilleIntegral σ 0 (prabhakarIntegral α p (-lam) 1 0 f') t =
          prabhakarIntegral α (p + σ) (-lam) 1 0 f' t := fun {σ p} hσ hp {t} ht ↦ by
    have hcont : ContinuousOn (prabhakarIntegral α p (-lam) 1 0 f') (Icc 0 t) :=
      (continuousOn_prabhakarIntegral hα.1 hp hT.le hf'_cont).mono (Icc_subset_Icc_right ht.2)
    refine ⟨hcont.riemannLiouvilleIntegrable hσ, ?_⟩
    rw [← prabhakarIntegral_zero_gamma α σ (-lam) 0,
      prabhakarIntegral_prabhakarIntegral hα.1 hσ hp hf'_cont (Ioc_subset_Icc_self ht),
      add_comm σ p, zero_add]
  have hcap_y_α : ∀ t ∈ Ioc 0 T,
      RiemannLiouvilleIntegrable (1 - α) 0 (deriv y) t ∧ caputoDeriv α 0 y t = g t := by
    intro t ht
    have hcongr_rl : (fun s ↦ ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • deriv y s) =ᶠ[
          ae (volume.restrict (Ioo 0 t))]
        fun s ↦ ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • qy s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [(hy_hasDeriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩).deriv]
    have h1 := hrl_int_term ψ (sub_pos.mpr hα.2) hα.1 ht.1
    have h2 := hrl_int_term (f 0) (sub_pos.mpr hα.2) (add_pos hα.1 hβ.1) ht.1
    have h3 := hrl_prabh (sub_pos.mpr hα.2) (add_pos hα.1 hβ.1) ht
    have hrl_qy : RiemannLiouvilleIntegrable (1 - α) 0 qy t := ((h1.add h2).add h3.1).congr
      (Eventually.of_forall fun _ ↦ by congr 1)
    have hrl_y : RiemannLiouvilleIntegrable (1 - α) 0 (deriv y) t := hrl_qy.congr hcongr_rl.symm
    have heq_rl : riemannLiouvilleIntegral (1 - α) 0 (deriv y) t =
        riemannLiouvilleIntegral (1 - α) 0 qy t := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [(hy_hasDeriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩).deriv]
    have heq_add : riemannLiouvilleIntegral (1 - α) 0 qy t =
        (riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ ψ * ((s ^ (α - 1) : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) (α : ℂ) (-((lam * s ^ α : ℝ) : ℂ))) t +
          riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ f 0 * ((s ^ (α + β - 1) : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ) (-((lam * s ^ α : ℝ) : ℂ))) t) +
          riemannLiouvilleIntegral (1 - α) 0
            (prabhakarIntegral α (α + β) (-lam) 1 0 f') t := by
      rw [← riemannLiouvilleIntegral_add h1 h2, ← riemannLiouvilleIntegral_add (h1.add h2) h3.1]
      rfl
    have hrhs_prabh : riemannLiouvilleIntegral 1 0 (prabhakarIntegral α β (-lam) 1 0 f') t =
        prabhakarIntegral α (β + 1) (-lam) 1 0 f' t := by
      rw [← prabhakarIntegral_zero_gamma α 1 (-lam) 0,
        prabhakarIntegral_prabhakarIntegral hα.1 one_pos hβ.1 hf'_cont (Ioc_subset_Icc_self ht),
        add_comm 1 β, zero_add]
    refine ⟨hrl_y, ?_⟩
    rw [caputoDeriv_def, heq_rl, heq_add, hrl_term ψ (sub_pos.mpr hα.2) hα.1 ht.1,
      hrl_term (f 0) (sub_pos.mpr hα.2) (add_pos hα.1 hβ.1) ht.1, h3.2,
      show g t = ψ * mittagLeffler (α : ℂ) 1 (-((lam * t ^ α : ℝ) : ℂ)) +
        prabhakarIntegral α β (-lam) 1 0 f t from rfl,
      prabhakarIntegral_eq_const_add_of_ftc hα.1 hβ.1 hT hf_cont hf'_cont hftc
        (Ioc_subset_Icc_self ht),
      hrhs_prabh, show α + (1 - α) = 1 by ring, show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero,
      Complex.ofReal_one, mul_one, show α + β + (1 - α) - 1 = β by ring,
      show α + β + (1 - α) = β + 1 by ring]
    ring
  have hcap_y_β : ∀ t ∈ Ioc 0 T,
      RiemannLiouvilleIntegrable (1 - β) 0 (deriv y) t ∧ caputoDeriv β 0 y t = dy t := by
    intro t ht
    have hcongr_rl : (fun s ↦ ((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • deriv y s) =ᶠ[
          ae (volume.restrict (Ioo 0 t))]
        fun s ↦ ((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • qy s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [(hy_hasDeriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩).deriv]
    have h1 := hrl_int_term ψ (sub_pos.mpr hβ.2) hα.1 ht.1
    have h2 := hrl_int_term (f 0) (sub_pos.mpr hβ.2) (add_pos hα.1 hβ.1) ht.1
    have h3 := hrl_prabh (sub_pos.mpr hβ.2) (add_pos hα.1 hβ.1) ht
    have hrl_qy : RiemannLiouvilleIntegrable (1 - β) 0 qy t := ((h1.add h2).add h3.1).congr
      (Eventually.of_forall fun _ ↦ by congr 1)
    have hrl_y : RiemannLiouvilleIntegrable (1 - β) 0 (deriv y) t := hrl_qy.congr hcongr_rl.symm
    have heq_rl : riemannLiouvilleIntegral (1 - β) 0 (deriv y) t =
        riemannLiouvilleIntegral (1 - β) 0 qy t := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [(hy_hasDeriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩).deriv]
    have heq_add : riemannLiouvilleIntegral (1 - β) 0 qy t =
        (riemannLiouvilleIntegral (1 - β) 0 (fun s ↦ ψ * ((s ^ (α - 1) : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) (α : ℂ) (-((lam * s ^ α : ℝ) : ℂ))) t +
          riemannLiouvilleIntegral (1 - β) 0 (fun s ↦ f 0 * ((s ^ (α + β - 1) : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ) (-((lam * s ^ α : ℝ) : ℂ))) t) +
          riemannLiouvilleIntegral (1 - β) 0
            (prabhakarIntegral α (α + β) (-lam) 1 0 f') t := by
      rw [← riemannLiouvilleIntegral_add h1 h2, ← riemannLiouvilleIntegral_add (h1.add h2) h3.1]
      rfl
    have hrhs_prabh : riemannLiouvilleIntegral 1 0 (prabhakarIntegral α α (-lam) 1 0 f') t =
        prabhakarIntegral α (α + 1) (-lam) 1 0 f' t := by
      rw [← prabhakarIntegral_zero_gamma α 1 (-lam) 0,
        prabhakarIntegral_prabhakarIntegral hα.1 one_pos hα.1 hf'_cont (Ioc_subset_Icc_self ht),
        add_comm 1 α, zero_add]
    refine ⟨hrl_y, ?_⟩
    rw [caputoDeriv_def, heq_rl, heq_add, hrl_term ψ (sub_pos.mpr hβ.2) hα.1 ht.1,
      hrl_term (f 0) (sub_pos.mpr hβ.2) (add_pos hα.1 hβ.1) ht.1, h3.2,
      show dy t = ψ * ((t ^ (α - β) : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((α + 1 - β : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
        prabhakarIntegral α α (-lam) 1 0 f t from rfl,
      prabhakarIntegral_eq_const_add_of_ftc hα.1 hα.1 hT hf_cont hf'_cont hftc
        (Ioc_subset_Icc_self ht),
      hrhs_prabh, show α + (1 - β) = α + 1 - β by ring, show α + 1 - β - 1 = α - β by ring,
      show α + β + (1 - β) - 1 = α by ring, show α + β + (1 - β) = α + 1 by ring]
    ring
  have hcap_g_β : ∀ t ∈ Ioc 0 T,
      RiemannLiouvilleIntegrable (1 - β) 0 (deriv g) t ∧
        caputoDeriv β 0 g t = f t - (lam : ℂ) * dy t := by
    intro t ht
    have hcongr_rl : (fun s ↦ ((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • deriv g s) =ᶠ[
          ae (volume.restrict (Ioo 0 t))]
        fun s ↦ ((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • qg s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [(hg_hasDeriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩).deriv]
    have h1 := hrl_int_term (-(lam : ℂ) * ψ) (sub_pos.mpr hβ.2) hα.1 ht.1
    have h2 := hrl_int_term (f 0) (sub_pos.mpr hβ.2) hβ.1 ht.1
    have h3 := hrl_prabh (sub_pos.mpr hβ.2) hβ.1 ht
    have hrl_qg : RiemannLiouvilleIntegrable (1 - β) 0 qg t := ((h1.add h2).add h3.1).congr
      (Eventually.of_forall fun _ ↦ by congr 1)
    have hrl_g : RiemannLiouvilleIntegrable (1 - β) 0 (deriv g) t := hrl_qg.congr hcongr_rl.symm
    have heq_rl : riemannLiouvilleIntegral (1 - β) 0 (deriv g) t =
        riemannLiouvilleIntegral (1 - β) 0 qg t := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [(hg_hasDeriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩).deriv]
    have heq_add : riemannLiouvilleIntegral (1 - β) 0 qg t =
        (riemannLiouvilleIntegral (1 - β) 0 (fun s ↦ -(lam : ℂ) * ψ *
            ((s ^ (α - 1) : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) (α : ℂ) (-((lam * s ^ α : ℝ) : ℂ))) t +
          riemannLiouvilleIntegral (1 - β) 0 (fun s ↦ f 0 * ((s ^ (β - 1) : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) (β : ℂ) (-((lam * s ^ α : ℝ) : ℂ))) t) +
          riemannLiouvilleIntegral (1 - β) 0 (prabhakarIntegral α β (-lam) 1 0 f') t := by
      rw [← riemannLiouvilleIntegral_add h1 h2, ← riemannLiouvilleIntegral_add (h1.add h2) h3.1]
      rfl
    have hml_one_rel : f 0 * mittagLeffler (α : ℂ) 1 (-((lam * t ^ α : ℝ) : ℂ)) +
        (lam : ℂ) * (f 0 * ((t ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) = f 0 := by
      simpa only [mul_assoc] using scalarHomog_eq_const hα.1 lam (f 0) t
    have hprabh_rel : prabhakarIntegral α 1 (-lam) 1 0 f' t +
        (lam : ℂ) * prabhakarIntegral α (α + 1) (-lam) 1 0 f' t =
        riemannLiouvilleIntegral 1 0 f' t := by
      rw [prabhakarIntegral_def, prabhakarIntegral_def, riemannLiouvilleIntegral_one,
        ← integral_const_mul,
        ← integral_add
          (integrableOn_prabhakarKernel_smul_of_continuousOn hα.1 one_pos
            (hf'_cont.mono (Icc_subset_Icc_right ht.2)))
          ((integrableOn_prabhakarKernel_smul_of_continuousOn hα.1 (add_pos hα.1 one_pos)
            (hf'_cont.mono (Icc_subset_Icc_right ht.2))).const_mul (lam : ℂ))]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      rw [Complex.real_smul, Complex.real_smul, prabhakarKernel_one_ofReal_eq,
        prabhakarKernel_one_ofReal_eq, sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul,
        show α + 1 - 1 = α by ring]
      have hrel := mittagLefflerOne_neg_add_mul (α := (α : ℂ)) (by simpa using hα.1)
        ((lam * (t - u) ^ α : ℝ) : ℂ)
      rw [mittagLefflerOne_def, show (α : ℂ) + 1 = ((α + 1 : ℝ) : ℂ) by push_cast; rfl] at hrel
      calc mittagLeffler (α : ℂ) 1 (-((lam * (t - u) ^ α : ℝ) : ℂ)) * f' u +
            (lam : ℂ) * ((((t - u) ^ α : ℝ) : ℂ) *
              mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * (t - u) ^ α : ℝ) : ℂ)) * f' u)
          = (mittagLeffler (α : ℂ) 1 (-((lam * (t - u) ^ α : ℝ) : ℂ)) +
              ((lam * (t - u) ^ α : ℝ) : ℂ) *
                mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ)
                  (-((lam * (t - u) ^ α : ℝ) : ℂ))) * f' u := by push_cast; ring
        _ = 1 * f' u := by rw [hrel]
        _ = f' u := one_mul _
    have hrhs_prabh : riemannLiouvilleIntegral 1 0 (prabhakarIntegral α α (-lam) 1 0 f') t =
        prabhakarIntegral α (α + 1) (-lam) 1 0 f' t := by
      rw [← prabhakarIntegral_zero_gamma α 1 (-lam) 0,
        prabhakarIntegral_prabhakarIntegral hα.1 one_pos hα.1 hf'_cont (Ioc_subset_Icc_self ht),
        add_comm 1 α, zero_add]
    refine ⟨hrl_g, ?_⟩
    rw [caputoDeriv_def, heq_rl, heq_add,
      hrl_term (-(lam : ℂ) * ψ) (sub_pos.mpr hβ.2) hα.1 ht.1,
      hrl_term (f 0) (sub_pos.mpr hβ.2) hβ.1 ht.1, h3.2,
      show dy t = ψ * ((t ^ (α - β) : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((α + 1 - β : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
        prabhakarIntegral α α (-lam) 1 0 f t from rfl,
      prabhakarIntegral_eq_const_add_of_ftc hα.1 hα.1 hT hf_cont hf'_cont hftc
        (Ioc_subset_Icc_self ht),
      hrhs_prabh, show α + (1 - β) = α + 1 - β by ring, show α + 1 - β - 1 = α - β by ring,
      show β + (1 - β) - 1 = 0 by ring, show β + (1 - β) = 1 by ring, Real.rpow_zero,
      Complex.ofReal_one, mul_one]
    have hftc_t := hftc t (Ioc_subset_Icc_self ht)
    linear_combination -hftc_t + hml_one_rel + hprabh_rel
  exact ⟨hy_ac, hy_hasDeriv, hg_ac, hg_hasDeriv, hcap_y_α, hcap_y_β, hcap_g_β⟩

/-- **Strict literal Bochner Caputo existence for differentiable forcing** (Lemma 2.5):
for $0 < \alpha, \beta < 1$, $T > 0$, $\lambda \in \mathbb{R}$, $\varphi, \psi \in \mathbb{C}$,
and $f$ differentiable on $[0, T]$ with continuous derivative `f'`, `scalarLangevinSol` gives
a strict Caputo solution `IsStrictScalarLangevinSol`. -/
theorem scalarLangevinSol_isStrictScalarLangevinSol_of_hasDerivWithinAt {α β lam T : ℝ}
    (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) (hT : 0 < T) (φ ψ : ℂ) {f f' : ℝ → ℂ}
    (hf_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    (hf'_cont : ContinuousOn f' (Icc 0 T)) :
    IsStrictScalarLangevinSol α β lam T φ ψ f (scalarLangevinSol α β lam φ ψ f) := by
  let y := scalarLangevinSol α β lam φ ψ f
  let g := scalarLangevinAlphaDeriv α β lam ψ f
  let dy := scalarLangevinBetaDeriv α β lam ψ f
  obtain ⟨hy_ac, _, hg_ac, _, hcap_y_α, hcap_y_β, hcap_g_β⟩ :=
    scalarLangevinSol_strict_deriv_data_of_hasDerivWithinAt hα hβ hT φ ψ hf_deriv hf'_cont
  have hf_cont : ContinuousOn f (Icc 0 T) := fun t ht ↦ (hf_deriv t ht).continuousWithinAt
  have hdy_cont : ContinuousOn dy (Ioc 0 T) :=
    continuousOn_scalarLangevinBetaDeriv hα.1 hT.le ψ hf_cont
  have hdg_cont : ContinuousOn (fun t ↦ f t - (lam : ℂ) * dy t) (Ioc 0 T) :=
    (hf_cont.mono Ioc_subset_Icc_self).sub (continuousOn_const.mul hdy_cont)
  let g_strict : ℝ → ℂ := fun t ↦ if t = 0 then ψ else caputoDeriv α 0 y t
  have hg_strict_eq : EqOn g_strict g (Icc 0 T) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [g_strict, g, scalarLangevinAlphaDeriv_def, Real.zero_rpow hα.1.ne']
    · simp only [g_strict, ht_pos.ne', ↓reduceIte]
      exact (hcap_y_α t ⟨ht_pos, ht.2⟩).2
  have hg_strict_ac : AbsolutelyContinuousOnInterval g_strict 0 T :=
    hg_ac.congr (by simpa [uIcc_of_le hT.le] using hg_strict_eq.symm)
  have hg_strict_deriv : ∀ t ∈ Ioo 0 T, deriv g_strict t = deriv g t := fun t ht ↦ by
    have hev : g_strict =ᶠ[𝓝 t] g := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hg_strict_eq (Ioo_subset_Icc_self hs)
    exact hev.deriv_eq
  have hcap_g_strict : ∀ t ∈ Ioc 0 T,
      RiemannLiouvilleIntegrable (1 - β) 0 (deriv g_strict) t ∧
        caputoDeriv β 0 g_strict t = f t - (lam : ℂ) * dy t := fun t ht ↦ by
    have hae : (fun s ↦ ((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • deriv g_strict s) =ᶠ[
          ae (volume.restrict (Ioo 0 t))]
        fun s ↦ ((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • deriv g s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [hg_strict_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩]
    refine ⟨(hcap_g_β t ht).1.congr hae.symm, ?_⟩
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
    have hcongr : (∫ s in Ioo 0 t,
          ((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • deriv g_strict s) =
        ∫ s in Ioo 0 t, ((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • deriv g s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hg_strict_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩]
    rw [hcongr, ← riemannLiouvilleIntegral_def, ← caputoDeriv_def]
    exact (hcap_g_β t ht).2
  refine ⟨hy_ac, scalarLangevinSol_zero hα.1.ne' β lam φ ψ f,
    fun t ht ↦ (hcap_y_α t ht).1, hg_strict_ac,
    fun t ht ↦ (hcap_g_strict t ht).1,
    fun t ht ↦ (hcap_y_β t ht).1,
    hdg_cont.congr fun t ht ↦ (hcap_g_strict t ht).2,
    hdy_cont.congr fun t ht ↦ (hcap_y_β t ht).2,
    fun t ht ↦ ?_⟩
  change caputoDeriv β 0 g_strict t + (lam : ℂ) * caputoDeriv β 0 y t = f t
  rw [(hcap_g_strict t ht).2, (hcap_y_β t ht).2]
  ring

/-- **Strict literal Bochner Caputo existence for $C^1$ forcing** (Lemma 2.5):
for $0 < \alpha, \beta < 1$, $T > 0$, $\lambda \in \mathbb{R}$, $\varphi, \psi \in \mathbb{C}$,
and $f \in C^1([0, T]; \mathbb{C})$, `scalarLangevinSol α β lam φ ψ f` is a strict Caputo solution
`IsStrictScalarLangevinSol`. -/
theorem scalarLangevinSol_isStrictScalarLangevinSol_of_contDiffOn {α β lam T : ℝ}
    (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) (hT : 0 < T) (φ ψ : ℂ) {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T)) :
    IsStrictScalarLangevinSol α β lam T φ ψ f (scalarLangevinSol α β lam φ ψ f) :=
  scalarLangevinSol_isStrictScalarLangevinSol_of_hasDerivWithinAt hα hβ hT φ ψ
    (fun t ht ↦ (hf.differentiableOn (by simp) t ht).hasDerivWithinAt)
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl)

/-- **Strict literal Bochner Caputo existence for homogeneous forcing $f = 0$**
(Lemma 2.5): `scalarLangevinSol α β lam φ ψ 0` is a strict Caputo solution
`IsStrictScalarLangevinSol`. -/
theorem scalarLangevinSol_isStrictScalarLangevinSol_zero {α β lam T : ℝ}
    (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) (hT : 0 < T) (φ ψ : ℂ) :
    IsStrictScalarLangevinSol α β lam T φ ψ 0 (scalarLangevinSol α β lam φ ψ 0) :=
  scalarLangevinSol_isStrictScalarLangevinSol_of_hasDerivWithinAt hα hβ hT φ ψ
    (fun _ _ ↦ hasDerivWithinAt_const _ _ 0) continuousOn_const

end Complex

end

end Papers.arxiv_2505_08252
