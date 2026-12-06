module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Palmowski, Paweł Stępniak,
   "Pricing American Options Time-Capped by a Drawdown Event", arXiv:2509.00999 (v1),
   https://arxiv.org/abs/2509.00999v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00999.SmoothPasteMoll
public import TauCeti.MeasureTheory.Measure.NNReal

import Papers.arxiv_2509_00999.ScaleHJB
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Process.Adapted
import Mathlib.Tactic.Linter.Style
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# HJB Verification Supporting Lemmas via Smooth-Paste Mollification (`arXiv:2509.00999v1`)

Supporting analytical and stochastic-calculus lemmas for the HJB verification upper bound
(Lemma 1, lines 340–380 of `mainrevisionarxiv.tex`),
supporting `HJBVerificationStep.lean`, `HJBVerificationBound.lean`, and `hjb_verification_bound`
in `VerificationAndMain.lean`:
* Exact agreement of `smoothPasteGlobal` with `candidateValue` on the active domain
  $\overline{x} - c \le y \le \overline{x} \le \log K + c$.
* Gaussian occupation-time estimate
  $\mathbb{E}[\int_0^T \mathbf{1}_{(a^*-\varepsilon, a^*+\varepsilon)}(X_s)\,ds] \le
  4\varepsilon\sqrt{T} / (\sqrt{2\pi}\sigma)$.
* Stopped discounted Itô expectation identity for $C^2$ functions with bounded derivatives and
  generator residuals (`integral_mul_stopped_exp_neg_mul_comp_sub`), $C^2$ compactly supported
  cutoffs (`smoothCutoff_properties`, `exists_bdd_cutoff_mul`), Case-2 coefficient separation
  (`valueCase2_eq_v2Coeffs`), joint continuity of `smoothPasteMoll`, and time-grid / path-modulus
  utilities.

## Main declarations

* `smoothPasteGlobal_eq_candidateValue`, `integral_Ioc_indicator_logPrice_le`,
  `integral_mul_stopped_exp_neg_mul_comp_sub`, `smoothCutoff_properties`,
  `exists_bdd_cutoff_mul`, `valueCase2_eq_v2Coeffs`, `continuous_smoothPasteMoll`.

## Source correspondence

* `mainrevisionarxiv.tex` (`arXiv:2509.00999v1`):
  * Supporting lemmas for Section 2.2, Lemma 1 (lines 340–380), used in
    `HJBVerificationStep.lean`, `HJBVerificationBound.lean`, and `hjb_verification_bound` in
    `VerificationAndMain.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00999

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Real Topology

/-! ### 1. Exact Agreement of `smoothPasteGlobal` and `candidateValue` on the Active Domain -/

section SmoothPasteExact

/-- On the active region $\overline{x} - c \le y \le \overline{x} \le \log K + c$, the piecewise
smooth-paste global function `smoothPasteGlobal` agrees identically with `candidateValue`. -/
lemma smoothPasteGlobal_eq_candidateValue {r σ K c y m : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hym_lo : m - c ≤ y) (hym_hi : y ≤ m) (hmk : m ≤ Real.log K + c) :
    smoothPasteGlobal r σ K c y m = candidateValue r σ K c y m := by
  let a : ℝ := optimalBarrier r σ K c
  have haL : a < Real.log K := optimalBarrier_lt_log hr hσ hK hc
  rw [smoothPasteGlobal_def, smoothPasteLeft_def, smoothPasteRight_def, candidateValue_def]
  by_cases h1 : m ≤ a + c
  · rw [ite_eq_left h1]
    by_cases h1' : m < a + c
    · rw [ite_eq_left h1']
      by_cases h2 : y ≤ a
      · rw [ite_eq_left h2, ite_eq_left h2, max_eq_left
          (by rw [sub_nonneg, ← Real.exp_log hK]; exact Real.exp_le_exp.mpr (h2.trans haL.le))]
      · rw [ite_eq_right h2, ite_eq_right h2]
        exact (valueCase1_eq_linear_comb hr hσ hK hc (by linarith [not_le.mp h2])).symm
    · have hm_eq : m = a + c := le_antisymm h1 (not_lt.mp h1')
      subst hm_eq
      have ha_lt : a + c < Real.log K + c := by linarith [haL]
      rw [ite_eq_right (lt_irrefl _), ite_eq_left ha_lt]
      by_cases h2 : y ≤ a
      · rw [ite_eq_left h2, ite_eq_left (by linarith), max_eq_left
          (by rw [sub_nonneg, ← Real.exp_log hK]; exact Real.exp_le_exp.mpr (h2.trans haL.le))]
      · rw [ite_eq_right h2, ite_eq_right (by linarith), valueCase2_at_add hr hσ hc]
        exact (valueCase1_eq_linear_comb hr hσ hK hc (by linarith [not_le.mp h2])).symm
  · rw [ite_eq_right h1, ite_eq_right (by linarith)]
    by_cases h2 : m < Real.log K + c
    · rw [ite_eq_left h2]
      by_cases h3 : y ≤ m - c
      · have hy_eq : y = m - c := le_antisymm h3 hym_lo
        subst hy_eq
        rw [ite_eq_left le_rfl, valueCase2_at_sub hr hσ, max_eq_left
          (by rw [sub_nonneg, ← Real.exp_log hK]; exact Real.exp_le_exp.mpr (by linarith))]
      · rw [ite_eq_right h3]
    · have hm_eq : m = Real.log K + c := le_antisymm hmk (not_lt.mp h2)
      subst hm_eq
      rw [ite_eq_right (lt_irrefl _), valueCase2_at_log_add hK, max_eq_right
        (by rw [sub_nonpos, ← Real.exp_log hK]; exact Real.exp_le_exp.mpr (by linarith))]

end SmoothPasteExact

/-! ### 2. Gaussian Occupation-Time Bound for Drifted Brownian Motion -/

section GaussianOccupation

/-- Gaussian occupation-time bound for $X_s = x + (r - \sigma^2/2)s + \sigma B_s$:
$\mathbb{E}[\int_0^T \mathbf{1}_{(a-\varepsilon, a+\varepsilon)}(X_s)\,ds] \le
\frac{4\varepsilon\sqrt{T}}{\sqrt{2\pi}\sigma}$. -/
lemma integral_Ioc_indicator_logPrice_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ x a ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (T : ℝ≥0) :
    ∫ ω, (∫ s in Ioc (0 : ℝ≥0) T,
      (Ioo (a - ε) (a + ε)).indicator (fun _ : ℝ ↦ (1 : ℝ))
        (logPrice x r σ B s ω) ∂nnvolume) ∂P ≤
      4 * ε * √(T : ℝ) / (√(2 * π) * σ) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let I : Set ℝ := Ioo (a - ε) (a + ε)
  let f : ℝ≥0 → Ω → ℝ := fun s ω ↦ I.indicator (fun _ : ℝ ↦ (1 : ℝ)) (logPrice x r σ B s ω)
  have hX_prog : IsStronglyProgressive ℱ (logPrice x r σ B) :=
    ((adapted_logPrice x r σ hB.adapted).stronglyAdapted).isStronglyProgressive_of_continuous
      fun ω ↦ continuous_logPrice x r σ (hcont ω)
  have hf_aesm :
      AEStronglyMeasurable (Function.uncurry f) ((nnvolume.restrict (Ioc 0 T)).prod P) := by
    let e₁ : ℝ≥0 → Iic T := fun t ↦ ⟨min t T, min_le_right _ _⟩
    have he₁ : Measurable e₁ := ((continuous_id.min continuous_const).subtype_mk _).measurable
    let e : ℝ≥0 × Ω → Iic T × Ω := fun p ↦ (e₁ p.1, p.2)
    have he_meas : Measurable e := (he₁.comp measurable_fst).prodMk measurable_snd
    have hg_meas : Measurable (fun q : Iic T × Ω ↦
        I.indicator (fun _ : ℝ ↦ (1 : ℝ)) (logPrice x r σ B q.1 q.2)) :=
      (measurable_const.indicator measurableSet_Ioo).comp
        ((hX_prog T).measurable.mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T)) le_rfl)
    refine (hg_meas.comp he_meas).aestronglyMeasurable.congr ?_
    have hae_le : ∀ᵐ p : ℝ≥0 × Ω ∂((nnvolume.restrict (Ioc 0 T)).prod P), p.1 ≤ T := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_fst measurable_const)]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ .of_forall fun _ ↦ hs.2
    exact hae_le.mono fun p hp ↦ by
      dsimp only [Function.comp, Function.uncurry, f, e, e₁]; rw [min_eq_left hp]
  have hf_int : Integrable (Function.uncurry f) ((nnvolume.restrict (Ioc 0 T)).prod P) := by
    have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine (integrable_const (1 : ℝ)).mono' hf_aesm (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; dsimp only [Function.uncurry, f]
      simp only [Set.indicator_apply]; split_ifs <;> norm_num)
  have hswap := integral_integral_swap hf_int
  have hslice : ∀ s ∈ Ioc (0 : ℝ≥0) T,
      ∫ ω, f s ω ∂P ≤ (2 * ε / (√(2 * π) * σ)) * (s : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro s hs
    have hs_pos : (0 : ℝ) < (s : ℝ) := hs.1
    let μs : ℝ := x + (r - σ ^ 2 / 2) * (s : ℝ)
    let J : Set ℝ := Ioo ((a - ε - μs) / σ) ((a + ε - μs) / σ)
    have hpre : {ω | logPrice x r σ B s ω ∈ I} = B s ⁻¹' J := by
      ext ω; simp only [mem_ofPred_eq, mem_preimage, I, J, mem_Ioo, logPrice_apply, μs]
      constructor <;> rintro ⟨h1, h2⟩
      · exact ⟨(div_lt_iff₀ hσ).mpr (by linarith), (lt_div_iff₀ hσ).mpr (by linarith)⟩
      · exact ⟨by linarith [(div_lt_iff₀ hσ).mp h1], by linarith [(lt_div_iff₀ hσ).mp h2]⟩
    have hBs_meas : Measurable (B s) := (hB.adapted s).mono (ℱ.le s) le_rfl
    have hint_eq : ∫ ω, f s ω ∂P = ∫ u in J, gaussianPDFReal 0 s u := by
      have hf_ind : f s = (B s ⁻¹' J).indicator (fun _ : Ω ↦ (1 : ℝ)) := by
        ext ω; dsimp only [f]; rw [← hpre]; rfl
      rw [hf_ind, integral_indicator (hBs_meas measurableSet_Ioo), setIntegral_const,
        smul_eq_mul, mul_one, Measure.real_def, ← Measure.map_apply hBs_meas measurableSet_Ioo,
        (hB.hasLaw_eval s).map_eq, gaussianReal_apply_eq_integral 0 (ne_of_gt hs.1) J,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
          fun u _ ↦ gaussianPDFReal_nonneg 0 s u)]
    have hpdf_le : ∀ u : ℝ, gaussianPDFReal 0 s u ≤ (√(2 * π * (s : ℝ)))⁻¹ := fun u ↦ by
      rw [gaussianPDFReal_def]
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
        (by positivity)).trans_eq (mul_one _)
    have hJ_meas : volume.real J = 2 * ε / σ := by
      dsimp only [J]
      rw [Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by rw [sub_nonneg]; gcongr; linarith)]
      field_simp [hσ.ne']; ring
    rw [hint_eq]
    calc ∫ u in J, gaussianPDFReal 0 s u
        ≤ ∫ _ in J, (√(2 * π * (s : ℝ)))⁻¹ :=
          setIntegral_mono_on (integrable_gaussianPDFReal 0 s).integrableOn
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
            (fun u _ ↦ hpdf_le u)
      _ = (√(2 * π * (s : ℝ)))⁻¹ * volume.real J := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ = (2 * ε / (√(2 * π) * σ)) * (s : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [hJ_meas, Real.sqrt_mul (by positivity : 0 ≤ 2 * π), mul_inv,
            Real.rpow_neg hs_pos.le]; simp_rw [Real.sqrt_eq_rpow]; ring
  have hmap : (nnvolume.restrict (Ioc (0 : ℝ≥0) T)).map (fun s : ℝ≥0 ↦ (s : ℝ)) =
      volume.restrict (Ioc (0 : ℝ) (T : ℝ)) := by
    have hpre : ((fun s : ℝ≥0 ↦ (s : ℝ)) ⁻¹' Ioc (0 : ℝ) (T : ℝ)) = Ioc 0 T := by
      ext s; simp only [mem_preimage, mem_Ioc, NNReal.coe_pos, NNReal.coe_le_coe]
    have hsub : Ioc (0 : ℝ) (T : ℝ) ⊆ Ici 0 := fun _ hx ↦ hx.1.le
    rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
      map_coe_nnvolume, Measure.restrict_restrict_of_subset hsub]
  have hrpow_eq : ∫ s in Ioc (0 : ℝ≥0) T, (s : ℝ) ^ (-(1 / 2 : ℝ)) ∂nnvolume = 2 * √(T : ℝ) := by
    have hid := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
      (μ := nnvolume.restrict (Ioc (0 : ℝ≥0) T)) (g := fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))
    rw [hmap] at hid
    rw [hid.symm, ← intervalIntegral.integral_of_le T.coe_nonneg,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    norm_num; rw [← Real.sqrt_eq_rpow]; ring
  have hrpow_int : IntegrableOn (fun s : ℝ≥0 ↦ (s : ℝ) ^ (-(1 / 2 : ℝ))) (Ioc 0 T) nnvolume := by
    have hmap_int : Integrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))
        ((nnvolume.restrict (Ioc (0 : ℝ≥0) T)).map (fun s : ℝ≥0 ↦ (s : ℝ))) := by
      rw [hmap]; exact (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := (T : ℝ))
        (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).1
    exact (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff
      (f := fun s : ℝ≥0 ↦ (s : ℝ)) (g := fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))).mp hmap_int
  have h1_int : IntegrableOn (fun s : ℝ≥0 ↦ ∫ ω, f s ω ∂P) (Ioc 0 T) nnvolume := by
    refine (integrableOn_const (C := 1) (hs := measure_Ioc_lt_top.ne)).mono'
      hf_int.integral_prod_left.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω ↦ indicator_nonneg
      (fun _ _ ↦ zero_le_one) _)]
    have hfs_meas : Measurable (f s) := by
      simp_rw [f, funext (logPrice_apply x r σ B s)]
      exact (measurable_const.indicator measurableSet_Ioo).comp
        ((((hB.adapted s).mono (ℱ.le s) le_rfl).const_mul σ).const_add (x +
          (r - σ ^ 2 / 2) * (s : ℝ)))
    have hfs_int : Integrable (f s) P :=
      (integrable_const (1 : ℝ)).mono' hfs_meas.aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [f]; simp only [Set.indicator_apply]
        split_ifs <;> norm_num)
    exact (integral_mono hfs_int (integrable_const 1) fun ω ↦ by
      dsimp only [f]; simp only [Set.indicator_apply]; split_ifs <;> norm_num).trans_eq (by simp)
  change ∫ ω, ∫ s in Ioc 0 T, f s ω ∂nnvolume ∂P ≤ _
  rw [← hswap]
  calc ∫ s in Ioc (0 : ℝ≥0) T, ∫ ω, f s ω ∂P ∂nnvolume
      ≤ ∫ s in Ioc (0 : ℝ≥0) T,
          (2 * ε / (√(2 * π) * σ)) * (s : ℝ) ^ (-(1 / 2 : ℝ)) ∂nnvolume :=
        setIntegral_mono_on h1_int (hrpow_int.const_mul _) measurableSet_Ioc hslice
    _ = (2 * ε / (√(2 * π) * σ)) * (2 * √(T : ℝ)) := by rw [integral_const_mul, hrpow_eq]
    _ = 4 * ε * √(T : ℝ) / (√(2 * π) * σ) := by ring

end GaussianOccupation

/-! ### 3. Stopped Itô–Reflection Bounds and HJB Verification Inequality -/

section StoppedItoAndHJB

private lemma eventuallyEq_const_derivs {f : ℝ → ℝ} {y c : ℝ} (hev : f =ᶠ[𝓝 y] fun _ : ℝ ↦ c) :
    f y = c ∧ deriv f y = 0 ∧ deriv (deriv f) y = 0 := by
  have hev1 : deriv f =ᶠ[𝓝 y] fun _ : ℝ ↦ (0 : ℝ) := hev.deriv.mono fun u hu ↦ by simpa using hu
  exact ⟨hev.self_of_nhds, by rw [hev.deriv_eq]; simp, by rw [hev1.deriv_eq]; simp⟩

private lemma contDiff_two_bdd_secondDeriv_and_taylor {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {a₀ b₀ : ℝ} (hsupp : ∀ y ∉ Icc a₀ b₀, φ y = 0) :
    (∃ M2' : ℝ, 0 ≤ M2' ∧ ∀ y : ℝ, |deriv (deriv φ) y| ≤ M2') ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℝ, |v - u| < δ →
      |φ v - taylorWithinEval φ 2 univ u v| ≤ ε * (v - u) ^ 2) := by
  have hzero_out : ∀ y ∉ Icc a₀ b₀, φ y = 0 ∧ deriv φ y = 0 ∧ deriv (deriv φ) y = 0 := fun y hy ↦
    eventuallyEq_const_derivs (by
      filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds hy] with u hu; exact hsupp u hu)
  have hdd_cont : Continuous (deriv (deriv φ)) := (hφ.deriv' (n := 1)).continuous_deriv_one
  obtain ⟨C2, hC2⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hdd_cont.continuousOn (s := Icc a₀ b₀)
  refine ⟨⟨max C2 0, le_max_right _ _, fun y ↦ ?_⟩, fun ε hε ↦ ?_⟩
  · by_cases hy : y ∈ Icc a₀ b₀
    · exact le_trans (by simpa [Real.norm_eq_abs] using hC2 y hy) (le_max_left _ _)
    · rw [(hzero_out y hy).2.2, abs_zero]; exact le_max_right _ _
  · let K : Set ℝ := Icc (min a₀ b₀ - 1) (max a₀ b₀ + 1)
    obtain ⟨δ₀, hδ₀, hTay⟩ := TauCeti.exists_pos_forall_abs_sub_taylorWithinEval_two_le_of_isCompact
      (f := φ) (s := K) (fun _ _ ↦ hφ.contDiffAt) isCompact_Icc hε
    refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun u v hvu ↦ ?_⟩
    by_cases hu : u ∈ K
    · exact hTay u hu v (hvu.trans_le (min_le_left _ _))
    · have hvu1 : |v - u| < 1 := hvu.trans_le (min_le_right _ _)
      have hu_ab : u ∉ Icc a₀ b₀ := fun h ↦ hu
        ⟨by linarith [min_le_left a₀ b₀, h.1], by linarith [le_max_right a₀ b₀, h.2]⟩
      have hv_ab : v ∉ Icc a₀ b₀ := fun h ↦ hu
        ⟨by linarith [(abs_lt.mp hvu1).2, min_le_left a₀ b₀, h.1],
         by linarith [(abs_lt.mp hvu1).1, le_max_right a₀ b₀, h.2]⟩
      obtain ⟨hu0, hu1, hu2⟩ := hzero_out u hu_ab
      obtain ⟨hv0, _, _⟩ := hzero_out v hv_ab
      rw [TauCeti.taylorWithinEval_univ_two, hv0, hu0, hu1, hu2]
      simp only [sub_zero, mul_zero, zero_mul, add_zero, abs_zero]; positivity

private lemma exists_taylor_two_quartic_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M0 M1 M2' : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (hM2' : 0 ≤ M2')
    (hφ0 : ∀ y, |φ y| ≤ M0) (hφ1 : ∀ y, |deriv φ y| ≤ M1)
    (hφ2' : ∀ y, |deriv (deriv φ) y| ≤ M2')
    {a₀ b₀ : ℝ} (hsupp : ∀ y ∉ Icc a₀ b₀, φ y = 0) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v : ℝ,
      |φ v - taylorWithinEval φ 2 univ u v| ≤ ε₁ * (v - u) ^ 2 + K * (v - u) ^ 4 := by
  obtain ⟨δ, hδ, hTay⟩ := (contDiff_two_bdd_secondDeriv_and_taylor hφ hsupp).2 ε₁ hε₁
  let K : ℝ := 2 * M0 / δ ^ 4 + M1 / δ ^ 3 + M2' / (2 * δ ^ 2)
  have hK : 0 ≤ K := by positivity
  refine ⟨K, hK, fun u v ↦ ?_⟩
  by_cases hlt : |v - u| < δ
  · exact (hTay u v hlt).trans (le_add_of_nonneg_right (mul_nonneg hK (by positivity)))
  · have hge : δ ≤ |v - u| := not_lt.mp hlt
    have h4 : |v - u| ^ 4 = (v - u) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    have h1_4 : 1 ≤ (v - u) ^ 4 / δ ^ 4 := by rw [one_le_div (by positivity), ← h4]; gcongr
    have h1_3 : |v - u| ≤ (v - u) ^ 4 / δ ^ 3 := by
      rw [le_div_iff₀ (by positivity), ← h4, show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one]
      exact mul_le_mul_of_nonneg_left (by gcongr) (abs_nonneg _)
    have h1_2 : (v - u) ^ 2 ≤ (v - u) ^ 4 / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity), ← h4, ← sq_abs (v - u), show (4 : ℕ) = 2 + 2 by rfl, pow_add]
      exact mul_le_mul_of_nonneg_left (by gcongr) (sq_nonneg _)
    have htri : |φ v - taylorWithinEval φ 2 univ u v| ≤
        2 * M0 + M1 * |v - u| + (1 / 2) * M2' * (v - u) ^ 2 := by
      rw [TauCeti.taylorWithinEval_univ_two]
      have h1 := abs_sub (φ v) (φ u + deriv φ u * (v - u) + 1 / 2 * deriv (deriv φ) u * (v - u) ^ 2)
      have h2 := abs_add_le (φ u + deriv φ u * (v - u)) (1 / 2 * deriv (deriv φ) u * (v - u) ^ 2)
      have h3 := abs_add_le (φ u) (deriv φ u * (v - u))
      have h4' : |deriv φ u * (v - u)| ≤ M1 * |v - u| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hφ1 u) (abs_nonneg _)
      have h5' : |1 / 2 * deriv (deriv φ) u * (v - u) ^ 2| ≤ (1 / 2) * M2' * (v - u) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_nonneg (sq_nonneg (v - u))]
        gcongr; exact hφ2' u
      linarith [hφ0 v, hφ0 u]
    have h4' := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * M0) h1_4
    have h3' := mul_le_mul_of_nonneg_left h1_3 hM1
    have h2' := mul_le_mul_of_nonneg_left h1_2 (by positivity : 0 ≤ (1 / 2) * M2')
    have hK_eq : (2 * M0) * ((v - u) ^ 4 / δ ^ 4) + M1 * ((v - u) ^ 4 / δ ^ 3) +
        (1 / 2) * M2' * ((v - u) ^ 4 / δ ^ 2) = K * (v - u) ^ 4 := by dsimp only [K]; ring
    linarith [mul_nonneg hε₁.le (sq_nonneg (v - u))]

private lemma abs_exp_neg_sub_le {r s t : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hst : s ≤ t) :
    |Real.exp (-r * t) - Real.exp (-r * s)| ≤ r * (t - s) := by
  let u : ℝ := r * (t - s)
  have hu : 0 ≤ u := mul_nonneg hr.le (sub_nonneg.mpr hst)
  have h0 : Real.exp (-r * t) = Real.exp (-r * s) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
  have h1 : |Real.exp (-u) - 1| ≤ u := abs_le.mpr
    ⟨by linarith [Real.add_one_le_exp (-u)],
      by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)]⟩
  have h2 : Real.exp (-r * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [show Real.exp (-r * t) - Real.exp (-r * s) = Real.exp (-r * s) * (Real.exp (-u) - 1) from by
    rw [h0]; ring, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul h2 h1 (abs_nonneg _) zero_le_one).trans (one_mul _).le

private lemma abs_exp_neg_sub_add_mul_le {r s t : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hst : s ≤ t) :
    |Real.exp (-r * t) - Real.exp (-r * s) + r * Real.exp (-r * s) * (t - s)| ≤
      r ^ 2 * (t - s) ^ 2 := by
  let u : ℝ := r * (t - s)
  have hu : 0 ≤ u := mul_nonneg hr.le (sub_nonneg.mpr hst)
  have h0 : Real.exp (-r * t) = Real.exp (-r * s) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
  have heq : Real.exp (-r * t) - Real.exp (-r * s) + r * Real.exp (-r * s) * (t - s) =
      Real.exp (-r * s) * (Real.exp (-u) - (1 - u)) := by rw [h0]; dsimp only [u]; ring
  let h : ℝ → ℝ := fun v ↦ Real.exp (-v) - (1 - v)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := h) (f' := fun v ↦ 1 - Real.exp (-v)) (s := Icc 0 u) (C := u)
    (fun v _ ↦ by
      have hd :=
        ((hasDerivAt_id v).neg.exp).sub ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v))
      exact (show Real.exp (-v) * (-1) - (0 - 1) = 1 - Real.exp (-v) by ring) ▸ hd.hasDerivWithinAt)
    (fun v hv ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.1), hu],
        by linarith [Real.add_one_le_exp (-v), hv.2]⟩)
    (convex_Icc 0 u) ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show h 0 = 0 by simp [h], sub_zero, sub_zero,
    abs_of_nonneg hu] at hmvt
  have h2 : Real.exp (-r * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-r * s) * |Real.exp (-u) - (1 - u)| ≤ 1 * (u * u) :=
        mul_le_mul h2 hmvt (abs_nonneg _) zero_le_one
    _ = r ^ 2 * (t - s) ^ 2 := by dsimp only [u]; ring

private def subGrid (tk tk1 : ℝ≥0) (N k : ℕ) : ℝ≥0 :=
  tk + (tk1 - tk) * (k : ℝ≥0) / (N : ℝ≥0)

private lemma subGrid_zero (tk tk1 : ℝ≥0) (N : ℕ) : subGrid tk tk1 N 0 = tk := by simp [subGrid]

private lemma subGrid_self {tk tk1 : ℝ≥0} (htk : tk ≤ tk1) {N : ℕ} (hN : 0 < N) :
    subGrid tk tk1 N N = tk1 := by
  ext; simp only [subGrid, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub htk,
    NNReal.coe_natCast]
  rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hN.ne')]; ring

private lemma subGrid_mono (tk tk1 : ℝ≥0) (N : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    subGrid tk tk1 N k₁ ≤ subGrid tk tk1 N k₂ := by
  rw [← NNReal.coe_le_coe]
  simp only [subGrid, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]; gcongr

private lemma subGrid_sub_coe {tk tk1 : ℝ≥0} (htk : tk ≤ tk1) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (subGrid tk tk1 N (k + 1) : ℝ) - (subGrid tk tk1 N k : ℝ) =
      ((tk1 : ℝ) - (tk : ℝ)) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [subGrid, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub htk,
    NNReal.coe_natCast]; push_cast; field_simp [hN_ne]; ring

private lemma sum_range_ite_lt (N : ℕ) {f : ℕ → WithTop ℝ≥0} (hf : Monotone f)
    (ρ : WithTop ℝ≥0) (g : ℕ → ℝ) :
    ∃ k ≤ N, (∀ j < k, f j < ρ) ∧ (k < N → ρ ≤ f k) ∧
      (∑ j ∈ Finset.range N, if f j < ρ then g (j + 1) - g j else 0) = g k - g 0 := by
  induction N with
  | zero => exact ⟨0, le_rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
      fun h ↦ absurd h (lt_irrefl 0), by simp⟩
  | succ m ih =>
    obtain ⟨k, hkm, hlt, hge, hsum⟩ := ih
    rw [Finset.sum_range_succ, hsum]
    rcases hkm.eq_or_lt with rfl | hkm_lt
    · by_cases hm : f k < ρ
      · refine ⟨k + 1, le_rfl, fun j hj ↦ ?_, fun h ↦ absurd h (lt_irrefl _), ?_⟩
        · exact (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hlt j) (fun heq ↦ heq ▸ hm)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]; ring
      · refine ⟨k, Nat.le_succ k, hlt, fun _ ↦ not_lt.mp hm, ?_⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), add_zero]
    · have hm_not : ¬ f m < ρ := not_lt.mpr ((hge hkm_lt).trans (hf hkm_lt.le))
      refine ⟨k, hkm_lt.le.trans (Nat.le_succ m), hlt, fun _ ↦ hge hkm_lt, ?_⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm_not), add_zero]

private lemma sum_ite_lt_subGrid_eq {tk tk1 : ℝ≥0} (htk : tk < tk1) {N : ℕ} (hN : 0 < N)
    (g : ℝ≥0 → ℝ) (ρ : WithTop ℝ≥0) :
    ∃ u : ℝ≥0,
      |(u : ℝ) - ((min ρ (tk1 : WithTop ℝ≥0)).untopA : ℝ)| ≤
        ((tk1 : ℝ) - (tk : ℝ)) / (N : ℝ) ∧
      (∑ j ∈ Finset.range N,
        if (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ then
          g (subGrid tk tk1 N (j + 1)) - g (subGrid tk tk1 N j) else 0) =
        if (tk : WithTop ℝ≥0) < ρ then g u - g tk else 0 := by
  obtain ⟨k, hkN, hlt, hge, hsum⟩ := sum_range_ite_lt N
    (f := fun j ↦ (subGrid tk tk1 N j : WithTop ℝ≥0))
    (fun _ _ h ↦ WithTop.coe_le_coe.mpr (subGrid_mono tk tk1 N h)) ρ
    (fun j ↦ g (subGrid tk tk1 N j))
  rw [subGrid_zero] at hsum
  have hnonneg : 0 ≤ ((tk1 : ℝ) - (tk : ℝ)) / (N : ℝ) :=
    div_nonneg (sub_nonneg.mpr htk.le) (Nat.cast_nonneg _)
  by_cases htk_ρ : (tk : WithTop ℝ≥0) < ρ
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦
      absurd htk_ρ (not_lt.mpr (by simpa only [hk0, subGrid_zero] using hge (hk0 ▸ hN)))
    refine ⟨subGrid tk tk1 N k, ?_,
      by rw [ite_eq_left_iff.mpr (fun h ↦ absurd htk_ρ h)]; exact hsum⟩
    by_cases htk1_ρ : (tk1 : WithTop ℝ≥0) ≤ ρ
    · have hkN_eq : k = N := hkN.eq_or_lt.resolve_right fun hltN ↦ by
        have hs : subGrid tk tk1 N k < tk1 := by
          rw [← NNReal.coe_lt_coe]
          simp only [subGrid, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul,
            NNReal.coe_sub htk.le, NNReal.coe_natCast]
          have hlt' : ((tk1 : ℝ) - (tk : ℝ)) * (k : ℝ) / (N : ℝ) < (tk1 : ℝ) - (tk : ℝ) := by
            have h1 : (0 : ℝ) < (tk1 : ℝ) - (tk : ℝ) := sub_pos.mpr htk
            rw [div_lt_iff₀ (Nat.cast_pos.mpr hN)]
            nlinarith [show (k : ℝ) < (N : ℝ) from Nat.cast_lt.mpr hltN]
          linarith
        exact absurd ((WithTop.coe_lt_coe.mpr hs).trans_le htk1_ρ) (not_lt.mpr (hge hltN))
      rw [hkN_eq, subGrid_self htk.le hN, min_eq_right htk1_ρ]
      change |(tk1 : ℝ) - (tk1 : ℝ)| ≤ _; simp only [sub_self, abs_zero]; exact hnonneg
    · have hρ_lt : ρ < (tk1 : WithTop ℝ≥0) := lt_of_not_ge htk1_ρ
      rw [min_eq_left hρ_lt.le]
      have hρ_coe : ρ = ((ρ.untopA : ℝ≥0) : WithTop ℝ≥0) := by
        cases hρw : ρ with
        | top => exact absurd hρw (hρ_lt.trans_le le_top).ne
        | coe _ => rfl
      have hle_k : ρ.untopA ≤ subGrid tk tk1 N k := by
        rcases hkN.eq_or_lt with rfl | hkN_lt
        · rw [subGrid_self htk.le hN]; rw [hρ_coe] at hρ_lt; exact (WithTop.coe_lt_coe.mp hρ_lt).le
        · have h1 := hge hkN_lt; rw [hρ_coe] at h1; exact WithTop.coe_le_coe.mp h1
      have hprev : subGrid tk tk1 N (k - 1) < ρ.untopA := by
        have h1 := hlt (k - 1) (Nat.sub_lt hk_pos Nat.one_pos)
        rw [hρ_coe] at h1; exact WithTop.coe_lt_coe.mp h1
      rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle_k))]
      calc (subGrid tk tk1 N k : ℝ) - (ρ.untopA : ℝ)
          ≤ (subGrid tk tk1 N ((k - 1) + 1) : ℝ) - (subGrid tk tk1 N (k - 1) : ℝ) := by
            rw [Nat.sub_add_cancel hk_pos]; gcongr
        _ = ((tk1 : ℝ) - (tk : ℝ)) / (N : ℝ) := subGrid_sub_coe htk.le hN (k - 1)
  · have hk0 : k = 0 := by
      by_contra hne
      have h1 := hlt 0 (Nat.pos_of_ne_zero hne)
      rw [subGrid_zero] at h1; exact htk_ρ h1
    rw [hk0, subGrid_zero, sub_self] at hsum
    have hle : ρ ≤ (tk : WithTop ℝ≥0) := not_lt.mp htk_ρ
    refine ⟨ρ.untopA, ?_, by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htk_ρ)]; exact hsum⟩
    rw [min_eq_left (hle.trans (WithTop.coe_le_coe.mpr htk.le)), sub_self, abs_zero]; exact hnonneg

private lemma setIntegral_Ioc_subGrid_split {tk tk1 : ℝ≥0} (htk : tk ≤ tk1)
    {N : ℕ} (hN : 0 < N) {F : ℝ≥0 → ℝ} (hF : IntegrableOn F (Ioc tk tk1) nnvolume) :
    ∫ s in Ioc tk tk1, F s ∂nnvolume =
      ∑ j ∈ Finset.range N,
        ∫ s in Ioc (subGrid tk tk1 N j) (subGrid tk tk1 N (j + 1)), F s ∂nnvolume := by
  have hsub : ∀ m ≤ N, ∫ s in Ioc tk (subGrid tk tk1 N m), F s ∂nnvolume =
      ∑ j ∈ Finset.range m,
        ∫ s in Ioc (subGrid tk tk1 N j) (subGrid tk tk1 N (j + 1)), F s ∂nnvolume := by
    intro m hm
    induction m with
    | zero => simp [subGrid_zero]
    | succ j ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
      have h0 : tk ≤ subGrid tk tk1 N j :=
        (subGrid_zero tk tk1 N).symm.trans_le (subGrid_mono tk tk1 N (Nat.zero_le j))
      have hj : subGrid tk tk1 N j ≤ subGrid tk tk1 N (j + 1) :=
        subGrid_mono tk tk1 N (Nat.le_succ j)
      have hF' : IntegrableOn F (Ioc tk (subGrid tk tk1 N (j + 1))) nnvolume := hF.mono_set
        (Ioc_subset_Ioc_right ((subGrid_mono tk tk1 N hm).trans_eq (subGrid_self htk hN)))
      rw [← Ioc_union_Ioc_eq_Ioc h0 hj, setIntegral_union
        (disjoint_left.mpr fun s (h1 : s ∈ Ioc tk (subGrid tk tk1 N j))
          (h2 : s ∈ Ioc (subGrid tk tk1 N j) (subGrid tk tk1 N (j + 1))) ↦ not_lt_of_ge h1.2 h2.1)
        measurableSet_Ioc (hF'.mono_set (Ioc_subset_Ioc_right hj))
        (hF'.mono_set (Ioc_subset_Ioc_left h0))]
  simpa only [subGrid_self htk hN] using hsub N le_rfl

private lemma tendsto_riemannSum_subGrid {tk tk1 : ℝ≥0} (htk : tk < tk1)
    {ψ : ℝ≥0 → ℝ} (hψ_cont : Continuous ψ) {M : ℝ} (hM : 0 ≤ M) (hψ_bdd : ∀ s, |ψ s| ≤ M)
    (ρ : WithTop ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
        if (subGrid tk tk1 (n + 1) j : WithTop ℝ≥0) < ρ then
          (((tk1 : ℝ) - (tk : ℝ)) / ((n + 1 : ℕ) : ℝ)) * ψ (subGrid tk tk1 (n + 1) j) else 0)
      atTop (𝓝 (∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρ then ψ s else 0) ∂nnvolume)) := by
  let Tlen : ℝ := (tk1 : ℝ) - (tk : ℝ)
  have hTlen : 0 < Tlen := sub_pos.mpr htk
  let F : ℝ≥0 → ℝ := fun s ↦ if (s : WithTop ℝ≥0) ≤ ρ then ψ s else 0
  have hF_bdd : ∀ s, |F s| ≤ M := fun s ↦ by
    dsimp only [F]; split_ifs <;> [exact hψ_bdd s; simpa only [abs_zero] using hM]
  have hF_int : IntegrableOn F (Ioc tk tk1) nnvolume :=
    (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono'
      ((Measurable.ite (measurableSet_le WithTop.measurable_coe measurable_const)
        hψ_cont.measurable measurable_const).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by rw [Real.norm_eq_abs]; exact hF_bdd s)
  rw [Metric.tendsto_nhds]; intro ε hε
  let ε' : ℝ := ε / (4 * Tlen); have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hψ_cont.continuousOn (s := Icc tk tk1)) ε' hε'
  have hΔ_lim : Tendsto (fun n : ℕ ↦ Tlen / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  filter_upwards [hΔ_lim.eventually (Iio_mem_nhds (lt_min hδ_pos (by positivity :
    0 < ε / (4 * (M + 1)))))] with n hn
  let N : ℕ := n + 1; have hN : 0 < N := Nat.succ_pos n; let Δ : ℝ := Tlen / (N : ℝ)
  have hΔ_lt_δ : Δ < δ := hn.trans_le (min_le_left _ _)
  have hΔ_M : 2 * M * Δ ≤ ε / 2 := by
    have h1 : Δ < ε / (4 * (M + 1)) := hn.trans_le (min_le_right _ _)
    nlinarith [mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * (M + 1)),
      show 2 * (M + 1) * (ε / (4 * (M + 1))) =
        ε / 2 by field_simp [show M + 1 ≠ 0 by linarith]; ring]
  rw [Real.dist_eq, abs_sub_comm, setIntegral_Ioc_subGrid_split htk.le hN hF_int,
    ← Finset.sum_sub_distrib]
  have hcard : ((Finset.range N).filter fun j ↦
      (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ ∧ ρ < (subGrid tk tk1 N (j + 1) : WithTop ℝ≥0)).card ≤
      1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
    simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    by_contra hne; rcases lt_or_gt_of_ne hne with h12 | h21
    · exact absurd (hj₁.2.2.trans_le ((WithTop.coe_le_coe.mpr
        (subGrid_mono tk tk1 N h12)).trans_lt hj₂.2.1).le) (lt_irrefl _)
    · exact absurd (hj₂.2.2.trans_le ((WithTop.coe_le_coe.mpr
        (subGrid_mono tk tk1 N h21)).trans_lt hj₁.2.1).le) (lt_irrefl _)
  have hterm : ∀ j ∈ Finset.range N,
      |(∫ s in Ioc (subGrid tk tk1 N j) (subGrid tk tk1 N (j + 1)), F s ∂nnvolume) -
        (if (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ then Δ * ψ (subGrid tk tk1 N j) else 0)| ≤
      ε' * Δ + (if (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ ∧
          ρ < (subGrid tk tk1 N (j + 1) : WithTop ℝ≥0) then 2 * M * Δ else 0) := by
    intro j hj
    let a := subGrid tk tk1 N j; let b := subGrid tk tk1 N (j + 1)
    have ha_ge : tk ≤ a :=
      (subGrid_zero tk tk1 N).symm.trans_le (subGrid_mono tk tk1 N (Nat.zero_le j))
    have hab : a ≤ b := subGrid_mono tk tk1 N (Nat.le_succ j)
    have hb_le : b ≤ tk1 := (subGrid_mono tk tk1 N
      (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans_eq (subGrid_self htk.le hN)
    have hconst_int : ∀ c : ℝ, ∫ _ in Ioc a b, c ∂nnvolume = c * Δ := fun c ↦ by
      rw [setIntegral_const, Measure.real_def, nnvolume_Ioc, smul_eq_mul, ENNReal.coe_toReal,
        NNReal.coe_sub hab, subGrid_sub_coe htk.le hN j, mul_comm]
    have hF_sub : IntegrableOn F (Ioc a b) nnvolume := hF_int.mono_set (Ioc_subset_Ioc ha_ge hb_le)
    have hIoc : (nnvolume (Ioc a b)) ≠ ⊤ := measure_Ioc_lt_top.ne
    by_cases hρa : ρ ≤ (a : WithTop ℝ≥0)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hρa)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_lt.mpr hρa)), add_zero, sub_zero,
        setIntegral_eq_zero_of_forall_eq_zero (fun s hs ↦ by
          have hns : ¬ (s : WithTop ℝ≥0) ≤ ρ := fun h ↦
            not_lt_of_ge h (lt_of_le_of_lt hρa (WithTop.coe_lt_coe.mpr hs.1))
          dsimp only [F]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hns)), abs_zero]; positivity
    · have ha_lt_ρ : (a : WithTop ℝ≥0) < ρ := lt_of_not_ge hρa
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha_lt_ρ h), mul_comm Δ (ψ a), ← hconst_int (ψ a),
        ← integral_sub hF_sub (integrableOn_const (hs := hIoc))]
      by_cases hb_le_ρ : (b : WithTop ℝ≥0) ≤ ρ
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (not_lt.mpr hb_le_ρ)), add_zero]
        refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on
          (hF_sub.sub (integrableOn_const (hs := hIoc))).abs (integrableOn_const (hs := hIoc))
          measurableSet_Ioc fun s hs ↦ ?_).trans_eq (hconst_int ε'))
        have hs_le : (s : WithTop ℝ≥0) ≤ ρ := (WithTop.coe_le_coe.mpr hs.2).trans hb_le_ρ
        dsimp only [F, Pi.sub_apply]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs_le h)]
        have hdist : dist s a < δ := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1.le))]
          exact (sub_le_sub_right (NNReal.coe_le_coe.mpr hs.2) _).trans_lt
            (by rwa [subGrid_sub_coe htk.le hN j])
        simpa [Real.dist_eq] using
          (hδ s ⟨ha_ge.trans hs.1.le, hs.2.trans hb_le⟩ a ⟨ha_ge, hab.trans hb_le⟩ hdist).le
      · have hρ_lt_b : ρ < (b : WithTop ℝ≥0) := lt_of_not_ge hb_le_ρ
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ha_lt_ρ, hρ_lt_b⟩ h)]
        refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on
          (hF_sub.sub (integrableOn_const (hs := hIoc))).abs (integrableOn_const (hs := hIoc))
          measurableSet_Ioc fun s _ ↦ (abs_sub _ _).trans (by linarith [hF_bdd s, hψ_bdd a]))
          |>.trans_eq (hconst_int (2 * M)) |>.trans (le_add_of_nonneg_left (by positivity)))
  have hsum_straddle : (∑ j ∈ Finset.range N, if (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ ∧
      ρ < (subGrid tk tk1 N (j + 1) : WithTop ℝ≥0) then 2 * M * Δ else 0) ≤ 2 * M * Δ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (by positivity)).trans (one_mul _).le
  calc |∑ j ∈ Finset.range N, _|
      ≤ ∑ j ∈ Finset.range N, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range N, (ε' * Δ + if (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ ∧
          ρ < (subGrid tk tk1 N (j + 1) : WithTop ℝ≥0) then 2 * M * Δ else 0) :=
        Finset.sum_le_sum hterm
    _ = (N : ℝ) * (ε' * Δ) + ∑ j ∈ Finset.range N, if (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ ∧
          ρ < (subGrid tk tk1 N (j + 1) : WithTop ℝ≥0) then 2 * M * Δ else 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (ε' * Δ) + 2 * M * Δ := by linarith [hsum_straddle]
    _ = ε / 4 + 2 * M * Δ := by
        congr 1; dsimp only [ε', Δ]; field_simp [hTlen.ne', (Nat.cast_ne_zero.mpr hN.ne')]
    _ < ε := by linarith

private lemma abs_D_err_step_le {Ω : Type*} {r σ x M0 M1 M2' Cη : ℝ}
    {φ : ℝ → ℝ} (hr : 0 < r)
    (hφ0 : ∀ y, |φ y| ≤ M0) (hφ1 : ∀ y, |deriv φ y| ≤ M1) (hφ2' : ∀ y, |deriv (deriv φ) y| ≤ M2')
    {s t : ℝ≥0} (hst : s ≤ t) {B : ℝ≥0 → Ω → ℝ} {η : Ω → ℝ}
    (hη_bdd : ∀ ω, |η ω| ≤ Cη) (hCη : 0 ≤ Cη) (ω : Ω) :
    let X := logPrice x r σ B
    let Δ : ℝ := (t : ℝ) - (s : ℝ)
    let μ_d : ℝ := r - σ ^ 2 / 2
    let Et : ℝ := Real.exp (-r * (t : ℝ))
    let Es : ℝ := Real.exp (-r * (s : ℝ))
    |η ω * ((Et - Es + r * Es * Δ) * φ (X s ω) + (Et - Es) * Δ * μ_d * deriv φ (X s ω) +
      (Et * (1 / 2) * μ_d ^ 2 * Δ ^ 2) * deriv (deriv φ) (X s ω) +
      (Δ * (Et - Es) * (σ ^ 2 / 2)) * deriv (deriv φ) (X s ω))| ≤
      Cη * (r ^ 2 * M0 + r * |μ_d| * M1 + (1 / 2) * M2' * μ_d ^ 2 +
        r * (σ ^ 2 / 2) * M2') * Δ ^ 2 := by
  intro X Δ μ_d Et Es
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have hEt_le : Et ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
  have hE1 : |Et - Es| ≤ r * Δ := abs_exp_neg_sub_le hr s.coe_nonneg (NNReal.coe_le_coe.mpr hst)
  have hE2 : |Et - Es + r * Es * Δ| ≤ r ^ 2 * Δ ^ 2 :=
    abs_exp_neg_sub_add_mul_le hr s.coe_nonneg (NNReal.coe_le_coe.mpr hst)
  have ht1 : |(Et - Es + r * Es * Δ) * φ (X s ω)| ≤ r ^ 2 * M0 * Δ ^ 2 := by
    rw [abs_mul]; exact (mul_le_mul hE2 (hφ0 _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht2 : |(Et - Es) * Δ * μ_d * deriv φ (X s ω)| ≤ r * |μ_d| * M1 * Δ ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hΔ]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE1 hΔ)
      (abs_nonneg _)) (hφ1 _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht3 : |(Et * (1 / 2) * μ_d ^ 2 * Δ ^ 2) * deriv (deriv φ) (X s ω)| ≤
      (1 / 2) * M2' * μ_d ^ 2 * Δ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Et * (1 / 2) * μ_d ^ 2 * Δ ^ 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hEt_le (by norm_num)) (sq_nonneg μ_d)) (sq_nonneg Δ))
      (hφ2' _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht4 : |(Δ * (Et - Es) * (σ ^ 2 / 2)) * deriv (deriv φ) (X s ω)| ≤
      r * (σ ^ 2 / 2) * M2' * Δ ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hΔ, abs_of_nonneg (by positivity : 0 ≤ σ ^ 2 / 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE1 hΔ)
      (by positivity)) (hφ2' _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hsum : |(Et - Es + r * Es * Δ) * φ (X s ω) + (Et - Es) * Δ * μ_d * deriv φ (X s ω) +
      (Et * (1 / 2) * μ_d ^ 2 * Δ ^ 2) * deriv (deriv φ) (X s ω) +
      (Δ * (Et - Es) * (σ ^ 2 / 2)) * deriv (deriv φ) (X s ω)| ≤
      (r ^ 2 * M0 + r * |μ_d| * M1 + (1 / 2) * M2' * μ_d ^ 2 +
        r * (σ ^ 2 / 2) * M2') * Δ ^ 2 :=
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)).trans_eq (by ring)
  rw [abs_mul]
  exact (mul_le_mul (hη_bdd ω) hsum (abs_nonneg _) hCη).trans_eq (by ring)

private lemma integral_step_mart_qv_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) {x r σ : ℝ} (hr : 0 < r) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) {M1 M2' : ℝ} (hM1 : 0 ≤ M1) (hφ1 : ∀ y, |deriv φ y| ≤ M1)
    (hφ2' : ∀ y, |deriv (deriv φ) y| ≤ M2') {s t : ℝ≥0} (hst : s ≤ t)
    {η : Ω → ℝ} (hη_m : StronglyMeasurable[ℱ s] η) {Cη : ℝ}
    (hη_bdd : ∀ ω, |η ω| ≤ Cη) (hCη : 0 ≤ Cη) :
    let X := logPrice x r σ B
    let Δ : ℝ := (t : ℝ) - (s : ℝ)
    let μ_d : ℝ := r - σ ^ 2 / 2
    let Et : ℝ := Real.exp (-r * (t : ℝ))
    let ζ : Ω → ℝ := fun ω ↦
      η ω * (Et * deriv φ (X s ω) * σ + Et * deriv (deriv φ) (X s ω) * μ_d * σ * Δ)
    let κ : Ω → ℝ := fun ω ↦ η ω * (Et * (σ ^ 2 / 2) * deriv (deriv φ) (X s ω))
    Integrable (fun ω ↦ ζ ω * (B t ω - B s ω)) P ∧
    ∫ ω, ζ ω * (B t ω - B s ω) ∂P = 0 ∧
    Integrable (fun ω ↦ κ ω * ((B t ω - B s ω) ^ 2 - Δ)) P ∧
    ∫ ω, κ ω * ((B t ω - B s ω) ^ 2 - Δ) ∂P = 0 := by
  intro X Δ μ_d Et ζ κ
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have hEt_le : Et ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
  have hXs_m : Measurable[ℱ s] (X s) := adapted_logPrice x r σ hB.adapted s
  have hd1 : Continuous (deriv φ) := (hφ.of_le one_le_two).continuous_deriv le_rfl
  have hd2 : Continuous (deriv (deriv φ)) := (hφ.deriv' (n := 1)).continuous_deriv_one
  have hζ_m : StronglyMeasurable[ℱ s] ζ := hη_m.mul
    (((stronglyMeasurable_const.mul (hd1.measurable.comp hXs_m).stronglyMeasurable).mul
      stronglyMeasurable_const).add ((((stronglyMeasurable_const.mul
        (hd2.measurable.comp hXs_m).stronglyMeasurable).mul stronglyMeasurable_const).mul
        stronglyMeasurable_const).mul stronglyMeasurable_const))
  have hκ_m : StronglyMeasurable[ℱ s] κ :=
    hη_m.mul (stronglyMeasurable_const.mul (hd2.measurable.comp hXs_m).stronglyMeasurable)
  have hδB1 : Integrable (fun ω ↦ B t ω - B s ω) P := by
    simpa only [pow_one] using hB.toIsPreBrownianReal.integrable_pow_sub s t 1
  have hδB2 : Integrable (fun ω ↦ (B t ω - B s ω) ^ 2) P :=
    hB.toIsPreBrownianReal.integrable_pow_sub s t 2
  have hMart_int : Integrable (fun ω ↦ ζ ω * (B t ω - B s ω)) P := by
    refine (hδB1.norm.const_mul (Cη * (M1 * |σ| + M2' * |μ_d| * |σ| * Δ))).mono'
      ((hζ_m.mono (ℱ.le s)).aestronglyMeasurable.mul hδB1.aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    dsimp only [ζ]; rw [abs_mul]
    have h1 : |Et * deriv φ (X s ω) * σ| ≤ M1 * |σ| := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul ((mul_le_mul hEt_le (hφ1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
        le_rfl (abs_nonneg _) hM1
    have h2 : |Et * deriv (deriv φ) (X s ω) * μ_d * σ * Δ| ≤ M2' * |μ_d| * |σ| * Δ := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hΔ]
      calc Et * |deriv (deriv φ) (X s ω)| * |μ_d| * |σ| * Δ
          ≤ 1 * M2' * |μ_d| * |σ| * Δ := by gcongr; exact hφ2' _
        _ = M2' * |μ_d| * |σ| * Δ := by ring
    exact mul_le_mul (hη_bdd ω) ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _) hCη
  have hQV_int : Integrable (fun ω ↦ κ ω * ((B t ω - B s ω) ^ 2 - Δ)) P := by
    refine ((hδB2.sub (integrable_const Δ)).norm.const_mul (Cη * ((σ ^ 2 / 2) * M2'))).mono'
      ((hκ_m.mono (ℱ.le s)).aestronglyMeasurable.mul
        (hδB2.sub (integrable_const Δ)).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    dsimp only [κ]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (by positivity : 0 ≤ σ ^ 2 / 2)]
    have hκ1 : Et * (σ ^ 2 / 2) * |deriv (deriv φ) (X s ω)| ≤ (σ ^ 2 / 2) * M2' := by
      calc Et * (σ ^ 2 / 2) * |deriv (deriv φ) (X s ω)| ≤ 1 * (σ ^ 2 / 2) * M2' := by
            gcongr; exact hφ2' _
        _ = (σ ^ 2 / 2) * M2' := by ring
    exact mul_le_mul (hη_bdd ω) hκ1 (by positivity) hCη
  have hQV_zero : ∫ ω, κ ω * ((B t ω - B s ω) ^ 2 - Δ) ∂P = 0 := by
    have hind : IndepFun κ (fun ω ↦ (B t ω - B s ω) ^ 2 - Δ) P :=
      (hB.indepFun_sub hst hκ_m.measurable).comp measurable_id
        ((measurable_id.pow_const 2).sub_const Δ)
    have hprod := hind.integral_fun_mul_eq_mul_integral (hκ_m.mono (ℱ.le s)).aestronglyMeasurable
      (hδB2.sub (integrable_const Δ)).aestronglyMeasurable
    rw [hprod, hB.toIsPreBrownianReal.integral_sq_sub_sub_eq_zero hst, mul_zero]
  exact ⟨hMart_int, hB.integral_mul_sub_eq_zero hst hζ_m, hQV_int, hQV_zero⟩

private lemma integral_step_rem_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) {x r σ : ℝ} (hr : 0 < r) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) {ε₁ K : ℝ} (hε₁ : 0 ≤ ε₁) (hK : 0 ≤ K)
    (hTay : ∀ u v : ℝ,
      |φ v - taylorWithinEval φ 2 univ u v| ≤ ε₁ * (v - u) ^ 2 + K * (v - u) ^ 4)
    {s t : ℝ≥0} (hst : s ≤ t) {η : Ω → ℝ} (hη_m : StronglyMeasurable[ℱ s] η) {Cη : ℝ}
    (hη_bdd : ∀ ω, |η ω| ≤ Cη) (hCη : 0 ≤ Cη) :
    let X := logPrice x r σ B
    let Δ : ℝ := (t : ℝ) - (s : ℝ)
    let μ_d : ℝ := r - σ ^ 2 / 2
    let R_term : Ω → ℝ := fun ω ↦
      η ω * (Real.exp (-r * (t : ℝ)) * (φ (X t ω) - taylorWithinEval φ 2 univ (X s ω) (X t ω)))
    Integrable R_term P ∧
    |∫ ω, R_term ω ∂P| ≤
      Cη * (ε₁ * (2 * (μ_d ^ 2 * Δ ^ 2 + σ ^ 2 * Δ)) +
        K * (8 * (μ_d ^ 4 * Δ ^ 4 + 3 * σ ^ 4 * Δ ^ 2))) := by
  intro X Δ μ_d R_term
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have hEt_le : Real.exp (-r * (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
  have hXt_m : Measurable (X t) := (adapted_logPrice x r σ hB.adapted t).mono (ℱ.le t) le_rfl
  have hXs_m : Measurable (X s) := (adapted_logPrice x r σ hB.adapted s).mono (ℱ.le s) le_rfl
  have hη_m' : Measurable η := (hη_m.mono (ℱ.le s)).measurable
  have hd1 := (hφ.of_le one_le_two).continuous_deriv le_rfl
  have hd2 := (hφ.deriv' (n := 1)).continuous_deriv_one
  have hδB2 : Integrable (fun ω ↦ (B t ω - B s ω) ^ 2) P :=
    hB.toIsPreBrownianReal.integrable_pow_sub s t 2
  have hδB4 : Integrable (fun ω ↦ (B t ω - B s ω) ^ 4) P :=
    hB.toIsPreBrownianReal.integrable_pow_sub s t 4
  let c0 : ℝ := Cη * (2 * ε₁ * μ_d ^ 2 * Δ ^ 2 + 8 * K * μ_d ^ 4 * Δ ^ 4)
  let c2 : ℝ := Cη * (2 * ε₁ * σ ^ 2)
  let c4 : ℝ := Cη * (8 * K * σ ^ 4)
  let domR : Ω → ℝ := fun ω ↦ c0 + c2 * (B t ω - B s ω) ^ 2 + c4 * (B t ω - B s ω) ^ 4
  have hdomR_int : Integrable domR P :=
    ((integrable_const c0).add (hδB2.const_mul c2)).add (hδB4.const_mul c4)
  have hR_meas : Measurable R_term := by
    have hReq : R_term = fun ω ↦ η ω * (Real.exp (-r * (t : ℝ)) * (φ (X t ω) -
        (φ (X s ω) + deriv φ (X s ω) * (X t ω - X s ω) +
          1 / 2 * deriv (deriv φ) (X s ω) * (X t ω - X s ω) ^ 2))) := by
      ext ω; dsimp only [R_term]; rw [TauCeti.taylorWithinEval_univ_two]
    rw [hReq]
    exact hη_m'.mul (measurable_const.mul ((hφ.continuous.measurable.comp hXt_m).sub
      (((hφ.continuous.measurable.comp hXs_m).add
        ((hd1.measurable.comp hXs_m).mul (hXt_m.sub hXs_m))).add
        ((measurable_const.mul (hd2.measurable.comp hXs_m)).mul
          ((hXt_m.sub hXs_m).pow_const 2)))))
  have hR_le_dom : ∀ ω, |R_term ω| ≤ domR ω := fun ω ↦ by
    have hδX : X t ω - X s ω = μ_d * Δ + σ * (B t ω - B s ω) := by
      dsimp only [X, μ_d, Δ]; rw [logPrice_apply, logPrice_apply]; ring
    have hsq : (X t ω - X s ω) ^ 2 ≤ 2 * (μ_d ^ 2 * Δ ^ 2 + σ ^ 2 * (B t ω - B s ω) ^ 2) := by
      rw [hδX]; nlinarith [sq_nonneg (μ_d * Δ - σ * (B t ω - B s ω))]
    have hfour : (X t ω - X s ω) ^ 4 ≤ 8 * (μ_d ^ 4 * Δ ^ 4 + σ ^ 4 * (B t ω - B s ω) ^ 4) := by
      have h1 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
      have h2 : (μ_d ^ 2 * Δ ^ 2 + σ ^ 2 * (B t ω - B s ω) ^ 2) ^ 2 ≤
          2 * ((μ_d ^ 2 * Δ ^ 2) ^ 2 + (σ ^ 2 * (B t ω - B s ω) ^ 2) ^ 2) := by
        nlinarith [sq_nonneg (μ_d ^ 2 * Δ ^ 2 - σ ^ 2 * (B t ω - B s ω) ^ 2)]
      linarith [show (X t ω - X s ω) ^ 4 = ((X t ω - X s ω) ^ 2) ^ 2 by ring,
        show (μ_d ^ 2 * Δ ^ 2) ^ 2 = μ_d ^ 4 * Δ ^ 4 by ring,
        show (σ ^ 2 * (B t ω - B s ω) ^ 2) ^ 2 = σ ^ 4 * (B t ω - B s ω) ^ 4 by ring]
    dsimp only [R_term, domR]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hEtR : Real.exp (-r * (t : ℝ)) * |φ (X t ω) - taylorWithinEval φ 2 univ (X s ω) (X t ω)| ≤
        ε₁ * (2 * (μ_d ^ 2 * Δ ^ 2 + σ ^ 2 * (B t ω - B s ω) ^ 2)) +
        K * (8 * (μ_d ^ 4 * Δ ^ 4 + σ ^ 4 * (B t ω - B s ω) ^ 4)) := by
      calc Real.exp (-r * (t : ℝ)) * _
          ≤ 1 * _ := mul_le_mul_of_nonneg_right hEt_le (abs_nonneg _)
        _ = _ := one_mul _
        _ ≤ ε₁ * (X t ω - X s ω) ^ 2 + K * (X t ω - X s ω) ^ 4 := hTay (X s ω) (X t ω)
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsq hε₁) (mul_le_mul_of_nonneg_left hfour hK)
    exact (mul_le_mul (hη_bdd ω) hEtR (by positivity) hCη).trans_eq
      (by dsimp only [c0, c2, c4]; ring)
  have hR_int : Integrable R_term P :=
    hdomR_int.mono' hR_meas.aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hR_le_dom ω)
  refine ⟨hR_int, abs_integral_le_integral_abs.trans
    ((integral_mono hR_int.abs hdomR_int hR_le_dom).trans_eq ?_)⟩
  have h12 : Integrable (fun ω ↦ c0 + c2 * (B t ω - B s ω) ^ 2) P :=
    (integrable_const c0).add (hδB2.const_mul c2)
  dsimp only [domR]
  rw [integral_add h12 (hδB4.const_mul c4),
    integral_add (integrable_const c0) (hδB2.const_mul c2), integral_const,
    integral_const_mul, integral_const_mul, hB.toIsPreBrownianReal.integral_sq_sub_of_le hst,
    hB.toIsPreBrownianReal.integral_pow_four_sub_of_le hst]
  simp only [smul_eq_mul, probReal_univ, one_mul, c0, c2, c4, Δ]; ring

private lemma integral_step_diff_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P)
    {x r σ : ℝ} (hr : 0 < r) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M0 M1 M2' M2 : ℝ} (hM1 : 0 ≤ M1)
    (hφ0 : ∀ y, |φ y| ≤ M0) (hφ1 : ∀ y, |deriv φ y| ≤ M1)
    (hφ2' : ∀ y, |deriv (deriv φ) y| ≤ M2') (hφ2 : ∀ y, |bsGenerator r σ φ y - r * φ y| ≤ M2)
    {ε₁ K : ℝ} (hε₁ : 0 ≤ ε₁) (hK : 0 ≤ K)
    (hTay : ∀ u v : ℝ,
      |φ v - taylorWithinEval φ 2 univ u v| ≤ ε₁ * (v - u) ^ 2 + K * (v - u) ^ 4)
    {s t : ℝ≥0} (hst : s ≤ t)
    {η : Ω → ℝ} (hη_m : StronglyMeasurable[ℱ s] η) {Cη : ℝ} (hη_bdd : ∀ ω, |η ω| ≤ Cη) :
    let X : ℝ≥0 → Ω → ℝ := logPrice x r σ B
    let Δ : ℝ := (t : ℝ) - (s : ℝ)
    let g : ℝ≥0 → Ω → ℝ := fun u ω ↦ Real.exp (-r * (u : ℝ)) * φ (X u ω)
    let μ_eval : ℝ≥0 → Ω → ℝ := fun u ω ↦
      Real.exp (-r * (u : ℝ)) * (bsGenerator r σ φ (X u ω) - r * φ (X u ω))
    Integrable (fun ω ↦ η ω * (g t ω - g s ω)) P ∧
    Integrable (fun ω ↦ η ω * (Δ * μ_eval s ω)) P ∧
    |∫ ω, η ω * (g t ω - g s ω) ∂P - ∫ ω, η ω * (Δ * μ_eval s ω) ∂P| ≤
      Cη * (r ^ 2 * M0 + r * |r - σ ^ 2 / 2| * M1 +
        (1 / 2) * M2' * (r - σ ^ 2 / 2) ^ 2 + r * (σ ^ 2 / 2) * M2') * Δ ^ 2 +
      Cη * (ε₁ * (2 * ((r - σ ^ 2 / 2) ^ 2 * Δ ^ 2 + σ ^ 2 * Δ)) +
        K * (8 * ((r - σ ^ 2 / 2) ^ 4 * Δ ^ 4 + 3 * σ ^ 4 * Δ ^ 2))) := by
  intro X Δ g μ_eval
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hCη : 0 ≤ Cη := (abs_nonneg (η ω₀)).trans (hη_bdd ω₀)
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  let μ_d : ℝ := r - σ ^ 2 / 2
  let Et : ℝ := Real.exp (-r * (t : ℝ))
  let Es : ℝ := Real.exp (-r * (s : ℝ))
  have hEs_le : Es ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [s.coe_nonneg])
  have hXt_m : Measurable (X t) := (adapted_logPrice x r σ hB.adapted t).mono (ℱ.le t) le_rfl
  have hXs_m : Measurable (X s) := (adapted_logPrice x r σ hB.adapted s).mono (ℱ.le s) le_rfl
  have hη_m' : Measurable η := (hη_m.mono (ℱ.le s)).measurable
  have hd1 := (hφ.of_le one_le_two).continuous_deriv le_rfl
  have hd2 := (hφ.deriv' (n := 1)).continuous_deriv_one
  have hgen_cont : Continuous (fun y ↦ bsGenerator r σ φ y - r * φ y) := by
    rw [show (fun y ↦ bsGenerator r σ φ y - r * φ y) =
      fun y ↦ μ_d * deriv φ y + (σ ^ 2 / 2) * deriv (deriv φ) y - r * φ y from
      funext fun y ↦ by rw [bsGenerator_def]]; fun_prop
  have hg_int : Integrable (fun ω ↦ η ω * (g t ω - g s ω)) P := by
    refine (integrable_const (Cη * (2 * M0))).mono'
      (hη_m'.mul ((measurable_const.mul (hφ.continuous.measurable.comp hXt_m)).sub
        (measurable_const.mul (hφ.continuous.measurable.comp hXs_m)))).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    have hb : ∀ u, |g u ω| ≤ M0 := fun u ↦ by
      dsimp only [g]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [u.coe_nonneg]))
        (hφ0 _) (abs_nonneg _) zero_le_one).trans (one_mul M0).le
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hη_bdd ω) ((abs_sub _ _).trans (by linarith [hb t, hb s]))
      (abs_nonneg _) hCη
  have hμ_int : Integrable (fun ω ↦ η ω * (Δ * μ_eval s ω)) P := by
    refine (integrable_const (Cη * (Δ * M2))).mono'
      (hη_m'.mul (measurable_const.mul (measurable_const.mul
        (hgen_cont.measurable.comp hXs_m)))).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have hms : |μ_eval s ω| ≤ M2 := by
      dsimp only [μ_eval]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul hEs_le (hφ2 _) (abs_nonneg _) zero_le_one).trans (one_mul M2).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hΔ]
    exact mul_le_mul (hη_bdd ω) (mul_le_mul_of_nonneg_left hms hΔ) (by positivity) hCη
  obtain ⟨hMart_int, hMart_zero, hQV_int, hQV_zero⟩ :=
    integral_step_mart_qv_zero hB (x := x) (σ := σ) hr hφ hM1 hφ1 hφ2' hst hη_m hη_bdd hCη
  obtain ⟨hR_int, hR_bd⟩ :=
    integral_step_rem_le hB (x := x) (σ := σ) hr hφ hε₁ hK hTay hst hη_m hη_bdd hCη
  dsimp only at hMart_int hMart_zero hQV_int hQV_zero
  let D_err : Ω → ℝ := fun ω ↦ η ω * (
    (Et - Es + r * Es * Δ) * φ (X s ω) + (Et - Es) * Δ * μ_d * deriv φ (X s ω) +
    (Et * (1 / 2) * μ_d ^ 2 * Δ ^ 2) * deriv (deriv φ) (X s ω) +
    (Δ * (Et - Es) * (σ ^ 2 / 2)) * deriv (deriv φ) (X s ω))
  let C_quad : ℝ :=
    Cη * (r ^ 2 * M0 + r * |μ_d| * M1 + (1 / 2) * M2' * μ_d ^ 2 + r * (σ ^ 2 / 2) * M2')
  have hD_bdd : ∀ ω, |D_err ω| ≤ C_quad * Δ ^ 2 := fun ω ↦
    abs_D_err_step_le hr hφ0 hφ1 hφ2' hst hη_bdd hCη ω
  have hD_int : Integrable D_err P :=
    (integrable_const (C_quad * Δ ^ 2)).mono'
      (hη_m'.mul (((((measurable_const.mul (hφ.continuous.measurable.comp hXs_m)).add
        (measurable_const.mul (hd1.measurable.comp hXs_m))).add
        (measurable_const.mul (hd2.measurable.comp hXs_m))).add
        (measurable_const.mul (hd2.measurable.comp hXs_m))))).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hD_bdd ω)
  have hD_bd : |∫ ω, D_err ω ∂P| ≤ C_quad * Δ ^ 2 :=
    abs_integral_le_integral_abs.trans
      ((integral_mono hD_int.abs (integrable_const _) hD_bdd).trans_eq (by simp))
  let M_t : Ω → ℝ := fun ω ↦
    η ω * (Et * deriv φ (X s ω) * σ + Et * deriv (deriv φ) (X s ω) * μ_d * σ * Δ) *
      (B t ω - B s ω)
  let Q_t : Ω → ℝ := fun ω ↦
    η ω * (Et * (σ ^ 2 / 2) * deriv (deriv φ) (X s ω)) * ((B t ω - B s ω) ^ 2 - Δ)
  have hM_int : Integrable M_t P := hMart_int
  have hM_zero : ∫ ω, M_t ω ∂P = 0 := hMart_zero
  have hQ_int : Integrable Q_t P := hQV_int
  have hQ_zero : ∫ ω, Q_t ω ∂P = 0 := hQV_zero
  have hdecomp : (fun ω ↦ η ω * (g t ω - g s ω) - η ω * (Δ * μ_eval s ω)) =
      fun ω ↦ M_t ω + Q_t ω + D_err ω +
        η ω * (Et * (φ (X t ω) - taylorWithinEval φ 2 univ (X s ω) (X t ω))) := by
    ext ω
    have hδX : X t ω - X s ω = μ_d * Δ + σ * (B t ω - B s ω) := by
      dsimp only [X, μ_d, Δ]; rw [logPrice_apply, logPrice_apply]; ring
    dsimp only [g, μ_eval, M_t, Q_t, D_err]
    rw [TauCeti.taylorWithinEval_univ_two, hδX, bsGenerator_def]; ring
  have h12 : Integrable (fun ω ↦ M_t ω + Q_t ω) P := hM_int.add hQ_int
  have h123 : Integrable (fun ω ↦ M_t ω + Q_t ω + D_err ω) P := h12.add hD_int
  refine ⟨hg_int, hμ_int, ?_⟩
  rw [← integral_sub hg_int hμ_int, hdecomp, integral_add h123 hR_int, integral_add h12 hD_int,
    integral_add hM_int hQ_int, hM_zero, hQ_zero, zero_add, zero_add]
  exact (abs_add_le _ _).trans (add_le_add hD_bd hR_bd)

lemma integral_finset_range_eq_sum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (f : ℕ → Ω → ℝ) (N : ℕ) (hf : ∀ k < N, Integrable (f k) P) :
    (∑ k ∈ Finset.range N, ∫ ω, f k ω ∂P) = ∫ ω, (∑ k ∈ Finset.range N, f k ω) ∂P := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hsum : Integrable (fun ω ↦ ∑ k ∈ Finset.range m, f k ω) P := by
      have hf' : ∀ k < m, Integrable (f k) P := fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
      clear ih hf; induction m with
      | zero => simp
      | succ j ihj =>
        have h1 : Integrable (fun ω ↦ (∑ k ∈ Finset.range j, f k ω) + f j ω) P :=
          show Integrable ((fun ω ↦ ∑ k ∈ Finset.range j, f k ω) + f j) P from
            (ihj fun k hk ↦ hf' k (Nat.lt_succ_of_lt hk)).add (hf' j (Nat.lt_succ_self j))
        simpa only [← Finset.sum_range_succ] using h1
    simp_rw [Finset.sum_range_succ]
    rw [ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk),
      integral_add hsum (hf m (Nat.lt_succ_self m))]

lemma integral_mul_stopped_exp_neg_mul_comp_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {x r σ : ℝ} (hr : 0 < r) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M0 M1 M2 : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hφ0 : ∀ y, |φ y| ≤ M0) (hφ1 : ∀ y, |deriv φ y| ≤ M1)
    (hφ2 : ∀ y, |bsGenerator r σ φ y - r * φ y| ≤ M2)
    {a₀ b₀ : ℝ} (hφ_supp : ∀ y ∉ Icc a₀ b₀, φ y = 0)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ) {tk tk1 : ℝ≥0} (htk : tk ≤ tk1)
    {ξ : Ω → ℝ} (hξ_m : StronglyMeasurable[ℱ tk] ξ) {Cξ : ℝ} (hξ_bdd : ∀ ω, |ξ ω| ≤ Cξ) :
    let Z : ℝ≥0 → Ω → ℝ := MeasureTheory.stoppedProcess
      (fun t ω ↦ Real.exp (-r * (t : ℝ)) * φ (logPrice x r σ B t ω)) ρ
    ∫ ω, ξ ω * (Z tk1 ω - Z tk ω) ∂P =
      ∫ ω, ξ ω * (∫ s in Ioc tk tk1,
        (if (s : WithTop ℝ≥0) ≤ ρ ω then
          Real.exp (-r * (s : ℝ)) *
            (bsGenerator r σ φ (logPrice x r σ B s ω) - r * φ (logPrice x r σ B s ω))
        else 0) ∂nnvolume) ∂P := by
  intro Z; rcases htk.eq_or_lt with rfl | htk_lt; · simp [Z]
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hCξ : 0 ≤ Cξ := (abs_nonneg (ξ ω₀)).trans (hξ_bdd ω₀)
  obtain ⟨M2', hM2', hφ2'⟩ := (contDiff_two_bdd_secondDeriv_and_taylor hφ hφ_supp).1
  let X : ℝ≥0 → Ω → ℝ := logPrice x r σ B
  let g : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (-r * (t : ℝ)) * φ (X t ω)
  let μ_eval : ℝ≥0 → Ω → ℝ := fun s ω ↦
    Real.exp (-r * (s : ℝ)) * (bsGenerator r σ φ (X s ω) - r * φ (X s ω))
  let D : Ω → ℝ := fun ω ↦ ∫ s in Ioc tk tk1,
    (if (s : WithTop ℝ≥0) ≤ ρ ω then μ_eval s ω else 0) ∂nnvolume
  let Tlen : ℝ := (tk1 : ℝ) - (tk : ℝ)
  have hTlen : 0 < Tlen := sub_pos.mpr htk_lt
  let η_step : ℕ → ℕ → Ω → ℝ := fun N j ω ↦
    ξ ω * (if (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ ω then (1 : ℝ) else 0)
  have hη_m : ∀ N j, StronglyMeasurable[ℱ (subGrid tk tk1 N j)] (η_step N j) := fun N j ↦ by
    have hsj : tk ≤ subGrid tk tk1 N j :=
      (subGrid_zero tk tk1 N).symm.trans_le (subGrid_mono tk tk1 N (Nat.zero_le j))
    have hset : MeasurableSet[ℱ (subGrid tk tk1 N j)]
        {ω | (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ ω} := by
      rw [show {ω | (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ ω} =
        {ω | ρ ω ≤ (subGrid tk tk1 N j : WithTop ℝ≥0)}ᶜ from by
          ext ω; simp only [mem_compl_iff, mem_ofPred_eq, not_le]]
      exact (hρ (subGrid tk tk1 N j)).compl
    exact (hξ_m.mono (ℱ.mono hsj)).mul (stronglyMeasurable_const.ite hset stronglyMeasurable_const)
  have hη_bdd : ∀ N j ω, |η_step N j ω| ≤ Cξ := fun N j ω ↦ by
    dsimp only [η_step]; split_ifs
    · simpa only [mul_one] using hξ_bdd ω
    · simpa only [mul_zero, abs_zero] using hCξ
  let LHS_N : ℕ → Ω → ℝ := fun N ω ↦
    ∑ j ∈ Finset.range N, η_step N j ω * (g (subGrid tk tk1 N (j + 1)) ω - g (subGrid tk tk1 N j) ω)
  let RHS_N : ℕ → Ω → ℝ := fun N ω ↦
    ∑ j ∈ Finset.range N, η_step N j ω * ((Tlen / (N : ℝ)) * μ_eval (subGrid tk tk1 N j) ω)
  have hX_meas : ∀ t : ℝ≥0, Measurable (X t) := fun t ↦
    (adapted_logPrice x r σ hB.adapted t).mono (ℱ.le t) le_rfl
  have hgen_cont : Continuous (fun y ↦ bsGenerator r σ φ y - r * φ y) := by
    have hd1 := (hφ.of_le one_le_two).continuous_deriv le_rfl
    have hd2 := (hφ.deriv' (n := 1)).continuous_deriv_one
    rw [show (fun y ↦ bsGenerator r σ φ y - r * φ y) =
      fun y ↦ (r - σ ^ 2 / 2) * deriv φ y + (σ ^ 2 / 2) * deriv (deriv φ) y - r * φ y from
      funext fun y ↦ by rw [bsGenerator_def]]; fun_prop
  have hg_bdd : ∀ t ω, |g t ω| ≤ M0 := fun t ω ↦ by
    dsimp only [g]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg]))
      (hφ0 _) (abs_nonneg _) zero_le_one).trans (one_mul M0).le
  have hμ_bdd : ∀ s ω, |μ_eval s ω| ≤ M2 := fun s ω ↦ by
    dsimp only [μ_eval]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [s.coe_nonneg]))
      (hφ2 _) (abs_nonneg _) zero_le_one).trans (one_mul M2).le
  have hLHS_aesm : ∀ n : ℕ, AEStronglyMeasurable (LHS_N (n + 1)) P := fun n ↦
    Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      ((((hη_m (n + 1) j).mono (ℱ.le _)).measurable).mul
        ((measurable_const.mul (hφ.continuous.measurable.comp (hX_meas _))).sub
          (measurable_const.mul (hφ.continuous.measurable.comp (hX_meas _))))).aestronglyMeasurable
  have hRHS_aesm : ∀ n : ℕ, AEStronglyMeasurable (RHS_N (n + 1)) P := fun n ↦
    Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      ((((hη_m (n + 1) j).mono (ℱ.le _)).measurable).mul (measurable_const.mul
        (measurable_const.mul (hgen_cont.measurable.comp (hX_meas _))))).aestronglyMeasurable
  have hLHS_eq_tele : ∀ (n : ℕ) (ω : Ω), ∃ u : ℝ≥0,
      |(u : ℝ) - ((min (ρ ω) (tk1 : WithTop ℝ≥0)).untopA : ℝ)| ≤ Tlen / ((n + 1 : ℕ) : ℝ) ∧
      LHS_N (n + 1) ω = if (tk : WithTop ℝ≥0) < ρ ω then ξ ω * (g u ω - g tk ω) else 0 := by
    intro n ω
    obtain ⟨u, hu_dist, hu_sum⟩ :=
      sum_ite_lt_subGrid_eq htk_lt (Nat.succ_pos n) (fun t ↦ g t ω) (ρ ω)
    refine ⟨u, hu_dist, ?_⟩
    have hrew : LHS_N (n + 1) ω = ξ ω * ∑ j ∈ Finset.range (n + 1),
        (if (subGrid tk tk1 (n + 1) j : WithTop ℝ≥0) < ρ ω then
          g (subGrid tk tk1 (n + 1) (j + 1)) ω - g (subGrid tk tk1 (n + 1) j) ω else 0) := by
      dsimp only [LHS_N, η_step]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
    rw [hrew, hu_sum]; split_ifs <;> simp
  have hLHS_bdd : ∀ (n : ℕ) (ω : Ω), ‖LHS_N (n + 1) ω‖ ≤ Cξ * (2 * M0) := fun n ω ↦ by
    obtain ⟨u, _, hu_eq⟩ := hLHS_eq_tele n ω
    rw [Real.norm_eq_abs, hu_eq]; split_ifs
    · rw [abs_mul]; exact mul_le_mul (hξ_bdd ω)
        ((abs_sub _ _).trans (by linarith [hg_bdd u ω, hg_bdd tk ω])) (abs_nonneg _) hCξ
    · rw [abs_zero]; exact mul_nonneg hCξ (by linarith)
  have hΔ_lim : Tendsto (fun n : ℕ ↦ Tlen / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hLHS_lim : ∀ ω : Ω, Tendsto (fun n : ℕ ↦ LHS_N (n + 1) ω) atTop
      (𝓝 (ξ ω * (Z tk1 ω - Z tk ω))) := fun ω ↦ by
    have hZ_eq : Z tk1 ω - Z tk ω =
        if (tk : WithTop ℝ≥0) < ρ ω then g (min (ρ ω) (tk1 : WithTop ℝ≥0)).untopA ω - g tk ω
        else 0 := by
      dsimp only [Z, g]; split_ifs with htk_ρ
      · rw [stoppedProcess_eq_of_le htk_ρ.le]
        by_cases htk1_ρ : (tk1 : WithTop ℝ≥0) ≤ ρ ω
        · rw [stoppedProcess_eq_of_le htk1_ρ, min_eq_right htk1_ρ]; rfl
        · have hρ_lt : ρ ω < (tk1 : WithTop ℝ≥0) := lt_of_not_ge htk1_ρ
          rw [stoppedProcess_eq_of_ge hρ_lt.le, min_eq_left hρ_lt.le]
      · have hle : ρ ω ≤ (tk : WithTop ℝ≥0) := not_lt.mp htk_ρ
        rw [stoppedProcess_eq_of_ge hle, stoppedProcess_eq_of_ge (hle.trans (WithTop.coe_le_coe.mpr
          htk_lt.le)), sub_self]
    rw [hZ_eq]
    by_cases htk_ρ : (tk : WithTop ℝ≥0) < ρ ω
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd htk_ρ h)]
      choose u hu_dist hu_eq using fun n ↦ hLHS_eq_tele n ω
      simp_rw [hu_eq, ite_eq_left_iff.mpr (fun h ↦ absurd htk_ρ h)]
      have hg_cont : Continuous (fun s : ℝ≥0 ↦ g s ω) :=
        (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
          (hφ.continuous.comp (continuous_logPrice x r σ (hcont ω)))
      have hu_lim : Tendsto u atTop (𝓝 (min (ρ ω) (tk1 : WithTop ℝ≥0)).untopA) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        filter_upwards [hΔ_lim.eventually (Iio_mem_nhds hε)] with n hn
        rw [NNReal.dist_eq]; exact (hu_dist n).trans_lt hn
      exact tendsto_const_nhds.mul
        ((hg_cont.continuousAt.tendsto.comp hu_lim).sub tendsto_const_nhds)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htk_ρ), mul_zero]
      have heq0 : (fun n ↦ LHS_N (n + 1) ω) = fun _ ↦ (0 : ℝ) := by
        ext n; obtain ⟨_, _, h⟩ := hLHS_eq_tele n ω
        rw [h, ite_eq_right_iff.mpr (fun h' ↦ absurd h' htk_ρ)]
      rw [heq0]; exact tendsto_const_nhds
  have hLHS_tendsto := tendsto_integral_of_dominated_convergence (fun _ ↦ Cξ * (2 * M0)) hLHS_aesm
    (integrable_const _) (fun n ↦ .of_forall fun ω ↦ hLHS_bdd n ω) (.of_forall hLHS_lim)
  have hRHS_bdd : ∀ (n : ℕ) (ω : Ω), ‖RHS_N (n + 1) ω‖ ≤ Cξ * (M2 * Tlen) := fun n ω ↦ by
    rw [Real.norm_eq_abs]; dsimp only [RHS_N]
    calc |∑ j ∈ Finset.range (n + 1), _|
        ≤ ∑ j ∈ Finset.range (n + 1), |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range (n + 1), Cξ * (Tlen / ((n + 1 : ℕ) : ℝ) * M2) :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; refine mul_le_mul (hη_bdd (n + 1) j ω) ?_ (abs_nonneg _) hCξ
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Tlen / ((n + 1 : ℕ) : ℝ))]
            exact mul_le_mul_of_nonneg_left (hμ_bdd _ ω) (by positivity)
      _ = Cξ * (M2 * Tlen) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
  have hRHS_lim : ∀ ω : Ω, Tendsto (fun n ↦ RHS_N (n + 1) ω) atTop (𝓝 (ξ ω * D ω)) := fun ω ↦ by
    have hrew : (fun n : ℕ ↦ RHS_N (n + 1) ω) = fun n ↦
        ξ ω * ∑ j ∈ Finset.range (n + 1),
          (if (subGrid tk tk1 (n + 1) j : WithTop ℝ≥0) < ρ ω then
            (Tlen / ((n + 1 : ℕ) : ℝ)) * μ_eval (subGrid tk tk1 (n + 1) j) ω else 0) := by
      ext n; dsimp only [RHS_N, η_step]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
    rw [hrew]
    have hμ_cont : Continuous (fun s : ℝ≥0 ↦ μ_eval s ω) :=
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
        (hgen_cont.comp (continuous_logPrice x r σ (hcont ω)))
    exact tendsto_const_nhds.mul
      (tendsto_riemannSum_subGrid htk_lt hμ_cont hM2 (fun s ↦ hμ_bdd s ω) (ρ ω))
  have hRHS_tendsto :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Cξ * (M2 * Tlen)) hRHS_aesm
    (integrable_const _) (fun n ↦ .of_forall fun ω ↦ hRHS_bdd n ω) (.of_forall hRHS_lim)
  have hdiff_lim := (hLHS_tendsto.sub hRHS_tendsto).abs
  have h_eps_bound : ∀ ε₁ : ℝ, 0 < ε₁ →
      |∫ ω, ξ ω * (Z tk1 ω - Z tk ω) ∂P - ∫ ω, ξ ω * D ω ∂P| ≤
        Cξ * ε₁ * 2 * σ ^ 2 * Tlen := fun ε₁ hε₁ ↦ by
    obtain ⟨K, hK, hTay⟩ :=
      exists_taylor_two_quartic_bound hφ hM0 hM1 hM2' hφ0 hφ1 hφ2' hφ_supp hε₁
    let μ_d : ℝ := r - σ ^ 2 / 2
    let C_q : ℝ := Cξ * (r ^ 2 * M0 + r * |μ_d| * M1 + (1 / 2) * M2' * μ_d ^ 2 +
      r * (σ ^ 2 / 2) * M2')
    let err : ℝ → ℝ := fun Δ ↦ C_q * Tlen * Δ + Cξ * (ε₁ * 2 * μ_d ^ 2 * Tlen * Δ +
      K * 8 * (μ_d ^ 4 * Tlen * Δ ^ 3 + 3 * σ ^ 4 * Tlen * Δ))
    have h_step_n : ∀ n : ℕ, |∫ ω, LHS_N (n + 1) ω ∂P - ∫ ω, RHS_N (n + 1) ω ∂P| ≤
        Cξ * ε₁ * 2 * σ ^ 2 * Tlen + err (Tlen / ((n + 1 : ℕ) : ℝ)) := fun n ↦ by
      let N : ℕ := n + 1; have hN : 0 < N := Nat.succ_pos n; let Δ : ℝ := Tlen / (N : ℝ)
      have hstep : ∀ j < N,
          Integrable (fun ω ↦ η_step N j ω *
            (g (subGrid tk tk1 N (j + 1)) ω - g (subGrid tk tk1 N j) ω)) P ∧
          Integrable (fun ω ↦ η_step N j ω * (Δ * μ_eval (subGrid tk tk1 N j) ω)) P ∧
          |∫ ω, η_step N j ω * (g (subGrid tk tk1 N (j + 1)) ω -
              g (subGrid tk tk1 N j) ω) ∂P -
            ∫ ω, η_step N j ω * (Δ * μ_eval (subGrid tk tk1 N j) ω) ∂P| ≤
            C_q * Δ ^ 2 + Cξ * (ε₁ * (2 * (μ_d ^ 2 * Δ ^ 2 + σ ^ 2 * Δ)) +
              K * (8 * (μ_d ^ 4 * Δ ^ 4 + 3 * σ ^ 4 * Δ ^ 2))) := fun j _ ↦ by
        have hres := integral_step_diff_le hB (x := x) hr hφ hM1 hφ0 hφ1 hφ2' hφ2 hε₁.le hK
          hTay (subGrid_mono tk tk1 N (Nat.le_succ j)) (hη_m N j) (hη_bdd N j)
        dsimp only at hres; rwa [subGrid_sub_coe htk_lt.le hN j] at hres
      rw [(integral_finset_range_eq_sum _ N fun j hj ↦ (hstep j hj).1).symm,
        (integral_finset_range_eq_sum _ N fun j hj ↦ (hstep j hj).2.1).symm,
        ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj ↦
        (hstep j (Finset.mem_range.mp hj)).2.2).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp only [err, Δ, N]; field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring
    have herr_lim : Tendsto (fun n : ℕ ↦
        Cξ * ε₁ * 2 * σ ^ 2 * Tlen + err (Tlen / ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 (Cξ * ε₁ * 2 * σ ^ 2 * Tlen)) := by
      have h0 : Tendsto (fun n : ℕ ↦ err (Tlen / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
        dsimp only [err]
        simpa using ((tendsto_const_nhds.mul hΔ_lim).add (tendsto_const_nhds.mul
          ((tendsto_const_nhds.mul hΔ_lim).add (tendsto_const_nhds.mul
            ((tendsto_const_nhds.mul (hΔ_lim.pow 3)).add (tendsto_const_nhds.mul hΔ_lim))))))
      simpa using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto' hdiff_lim herr_lim h_step_n
  refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (abs_nonneg _)))
  rw [zero_add]; let ε₁ : ℝ := ε / (2 * Cξ * σ ^ 2 * Tlen + 1)
  refine (h_eps_bound ε₁ (by positivity)).trans ?_
  rw [show Cξ * ε₁ * 2 * σ ^ 2 * Tlen =
      ε * ((2 * Cξ * σ ^ 2 * Tlen) / (2 * Cξ * σ ^ 2 * Tlen + 1)) by dsimp only [ε₁]; ring]
  exact mul_le_of_le_one_right hε.le (by rw [div_le_one (by positivity)]; linarith)

/-- Compactly supported $C^2$ cutoff function equal to $1$ on $[a_0, b_0]$ and $0$ outside
$[a_0 - 4, b_0 + 4]$. -/
@[nolint defsWithUnderscore] def smoothCutoff (a₀ b₀ y : ℝ) : ℝ :=
  blendStep (y - a₀ + 2) * blendStep (b₀ - y + 2)

lemma smoothCutoff_properties (a₀ b₀ : ℝ) :
    ContDiff ℝ 2 (smoothCutoff a₀ b₀) ∧
    (∀ y ∈ Icc a₀ b₀,
      smoothCutoff a₀ b₀ y = 1 ∧ deriv (smoothCutoff a₀ b₀) y = 0 ∧
        deriv (deriv (smoothCutoff a₀ b₀)) y = 0) ∧
    (∀ y : ℝ, y ∉ Icc (a₀ - 4) (b₀ + 4) →
      smoothCutoff a₀ b₀ y = 0 ∧ deriv (smoothCutoff a₀ b₀) y = 0 ∧
        deriv (deriv (smoothCutoff a₀ b₀)) y = 0) := by
  refine ⟨(contDiff_two_blendStep.comp ((contDiff_id.sub contDiff_const).add contDiff_const)).mul
    (contDiff_two_blendStep.comp ((contDiff_const.sub contDiff_id).add contDiff_const)),
    fun y hy ↦ eventuallyEq_const_derivs (by
      filter_upwards [Ioo_mem_nhds (by linarith [hy.1] : a₀ - 1 / 2 < y)
        (by linarith [hy.2] : y < b₀ + 1 / 2)] with u hu
      dsimp only [smoothCutoff]
      rw [blendStep_of_one_le (by linarith [hu.1]), blendStep_of_one_le (by linarith [hu.2]),
        mul_one]),
    fun y hy ↦ eventuallyEq_const_derivs (by
      simp only [mem_Icc, not_and_or, not_le] at hy
      rcases hy with hlt | hgt
      · filter_upwards [Iio_mem_nhds hlt] with u hu
        dsimp only [smoothCutoff]
        rw [blendStep_of_le_neg_one (by linarith [mem_Iio.mp hu]), zero_mul]
      · filter_upwards [Ioi_mem_nhds hgt] with u hu
        dsimp only [smoothCutoff]
        rw [blendStep_of_le_neg_one (u := b₀ - u + 2) (by linarith [mem_Ioi.mp hu]), mul_zero])⟩

lemma exists_bdd_cutoff_mul (r σ a₀ b₀ : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    let ψ : ℝ → ℝ := fun y ↦ smoothCutoff a₀ b₀ y * φ y
    ContDiff ℝ 2 ψ ∧
    (∃ M0 M1 M2 : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧ 0 ≤ M2 ∧
      (∀ y, |ψ y| ≤ M0) ∧ (∀ y, |deriv ψ y| ≤ M1) ∧
      (∀ y, |bsGenerator r σ ψ y - r * ψ y| ≤ M2)) ∧
    (∀ y ∈ Icc a₀ b₀,
      ψ y = φ y ∧ bsGenerator r σ ψ y - r * ψ y = bsGenerator r σ φ y - r * φ y) ∧
    (∀ y, y ∉ Icc (a₀ - 4) (b₀ + 4) → ψ y = 0) := by
  intro ψ
  obtain ⟨hcut_cd, hcut_one, hcut_zero⟩ := smoothCutoff_properties a₀ b₀
  have hψ_cd : ContDiff ℝ 2 ψ := hcut_cd.mul hφ
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hψ_cd.continuous.continuousOn (s := Icc (a₀ - 4) (b₀ + 4))
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hψ_cd.of_le one_le_two).continuous_deriv le_rfl).continuousOn (s := Icc (a₀ - 4) (b₀ + 4))
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((hψ_cd.deriv' (n := 1)).continuous_deriv_one).continuousOn (s := Icc (a₀ - 4) (b₀ + 4)))
  let M0 : ℝ := max C0 0; let M1 : ℝ := max C1 0
  let M2 : ℝ := (|r - σ ^ 2 / 2| + σ ^ 2 / 2 + |r|) * (M1 + max C2 0 + M0)
  have hzero_out : ∀ y : ℝ, y ∉ Icc (a₀ - 4) (b₀ + 4) →
      ψ y = 0 ∧ deriv ψ y = 0 ∧ deriv (deriv ψ) y = 0 := fun y hy ↦
    eventuallyEq_const_derivs (by
      filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds hy] with u hu
      dsimp only [ψ]; rw [(hcut_zero u hu).1, zero_mul])
  refine ⟨hψ_cd, ⟨M0, M1, M2, le_max_right _ _, le_max_right _ _, by positivity,
    fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩, fun y hy ↦ ?_, fun y hy ↦ (hzero_out y hy).1⟩
  · by_cases hym : y ∈ Icc (a₀ - 4) (b₀ + 4)
    · exact le_trans (by simpa [Real.norm_eq_abs] using hC0 y hym) (le_max_left _ _)
    · rw [(hzero_out y hym).1, abs_zero]; exact le_max_right _ _
  · by_cases hym : y ∈ Icc (a₀ - 4) (b₀ + 4)
    · exact le_trans (by simpa [Real.norm_eq_abs] using hC1 y hym) (le_max_left _ _)
    · rw [(hzero_out y hym).2.1, abs_zero]; exact le_max_right _ _
  · by_cases hym : y ∈ Icc (a₀ - 4) (b₀ + 4)
    · have hb0 : |ψ y| ≤ M0 :=
        le_trans (by simpa [Real.norm_eq_abs] using hC0 y hym) (le_max_left _ _)
      have hb1 : |deriv ψ y| ≤ M1 :=
        le_trans (by simpa [Real.norm_eq_abs] using hC1 y hym) (le_max_left _ _)
      have hb2 : |deriv (deriv ψ) y| ≤ max C2 0 :=
        le_trans (by simpa [Real.norm_eq_abs] using hC2 y hym) (le_max_left _ _)
      rw [bsGenerator_def]
      have htri := (abs_sub _ _).trans (add_le_add (abs_add_le ((r - σ ^ 2 / 2) * deriv ψ y)
        ((σ ^ 2 / 2) * deriv (deriv ψ) y)) (le_rfl : |r * ψ y| ≤ _))
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ σ ^ 2 / 2)] at htri
      have hle : |r - σ ^ 2 / 2| * |deriv ψ y| + (σ ^ 2 / 2) * |deriv (deriv ψ) y| + |r| * |ψ y| ≤
          |r - σ ^ 2 / 2| * M1 + (σ ^ 2 / 2) * max C2 0 + |r| * M0 := by gcongr
      refine htri.trans (hle.trans ?_)
      dsimp only [M2]
      nlinarith [abs_nonneg (r - σ ^ 2 / 2), sq_nonneg σ, abs_nonneg r,
        le_max_right C0 0, le_max_right C1 0, le_max_right C2 0]
    · obtain ⟨h0, h1, h2⟩ := hzero_out y hym
      rw [bsGenerator_def, h0, h1, h2]
      simp only [mul_zero, add_zero, sub_self, abs_zero]; positivity
  · obtain ⟨hc0, hc1, hc2⟩ := hcut_one y hy
    have hψ_at : ψ y = φ y := by dsimp only [ψ]; rw [hc0, one_mul]
    have hd1 : deriv ψ y = deriv φ y := by
      have hd := ((hcut_cd.of_le one_le_two).differentiable one_ne_zero y).hasDerivAt.mul
        ((hφ.of_le one_le_two).differentiable one_ne_zero y).hasDerivAt
      rw [show ψ = smoothCutoff a₀ b₀ * φ from rfl, hd.deriv, hc0, hc1]; ring
    have hd2 : deriv (deriv ψ) y = deriv (deriv φ) y := by
      have hd_fn : deriv ψ = deriv (smoothCutoff a₀ b₀) * φ + smoothCutoff a₀ b₀ * deriv φ := by
        ext u; exact (((hcut_cd.of_le one_le_two).differentiable one_ne_zero u).hasDerivAt.mul
          ((hφ.of_le one_le_two).differentiable one_ne_zero u).hasDerivAt).deriv
      have hd2' := (((hcut_cd.deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt.mul
        ((hφ.of_le one_le_two).differentiable one_ne_zero y).hasDerivAt).add
        (((hcut_cd.of_le one_le_two).differentiable one_ne_zero y).hasDerivAt.mul
          ((hφ.deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt)
      rw [hd_fn, hd2'.deriv, hc0, hc1, hc2]; ring
    exact ⟨hψ_at, by rw [bsGenerator_def, bsGenerator_def, hψ_at, hd1, hd2]⟩

/-- Coefficient of $e^y$ in the Case-2 continuation formula `valueCase2 r σ K c y m`. -/
@[nolint defsWithUnderscore] def v2ExpCoeff (r σ K c m : ℝ) : ℝ :=
  ((K - Real.exp (m - c)) * Real.exp (scaleGamma r σ * m) -
    valueComp8 r σ K c m * Real.exp (scaleGamma r σ * (m - c))) /
    (Real.exp (m - c + scaleGamma r σ * m) - Real.exp (m + scaleGamma r σ * (m - c)))

/-- Definitional expansion of `v2ExpCoeff`. -/
lemma v2ExpCoeff_def (r σ K c m : ℝ) :
    v2ExpCoeff r σ K c m =
      ((K - Real.exp (m - c)) * Real.exp (scaleGamma r σ * m) -
        valueComp8 r σ K c m * Real.exp (scaleGamma r σ * (m - c))) /
        (Real.exp (m - c + scaleGamma r σ * m) -
          Real.exp (m + scaleGamma r σ * (m - c))) := by
  rfl

/-- Coefficient of $e^{\gamma y}$ in the Case-2 continuation formula `valueCase2 r σ K c y m`. -/
@[nolint defsWithUnderscore] def v2GammaCoeff (r σ K c m : ℝ) : ℝ :=
  (valueComp8 r σ K c m * Real.exp (m - c) - (K - Real.exp (m - c)) * Real.exp m) /
    (Real.exp (m - c + scaleGamma r σ * m) - Real.exp (m + scaleGamma r σ * (m - c)))

/-- Definitional expansion of `v2GammaCoeff`. -/
lemma v2GammaCoeff_def (r σ K c m : ℝ) :
    v2GammaCoeff r σ K c m =
      (valueComp8 r σ K c m * Real.exp (m - c) - (K - Real.exp (m - c)) * Real.exp m) /
        (Real.exp (m - c + scaleGamma r σ * m) -
          Real.exp (m + scaleGamma r σ * (m - c))) := by
  rfl

lemma valueCase2_eq_v2Coeffs {r σ K c : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c) (y m : ℝ) :
    valueCase2 r σ K c y m =
      v2ExpCoeff r σ K c m * Real.exp y +
        v2GammaCoeff r σ K c m * Real.exp (scaleGamma r σ * y) := by
  let γ : ℝ := scaleGamma r σ
  have hγ_neg : γ < 0 := scaleGamma_neg hr hσ
  have h1γ_ne : 1 - γ ≠ 0 := by linarith
  have hC_ne : scaleConst r σ ≠ 0 := (scaleConst_pos hr hσ).ne'
  have hWc_ne : Real.exp c - Real.exp (γ * c) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by nlinarith)).ne'
  have hden_ne : Real.exp (m - c + γ * m) - Real.exp (m + γ * (m - c)) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by nlinarith [mul_pos (by linarith : 0 < 1 - γ) hc])).ne
  rw [valueCase2_def, valueComp6_def, valueComp7_def, v2ExpCoeff, v2GammaCoeff]
  simp only [scaleZ_def, scaleW_def]
  rw [div_mul_eq_mul_div, mul_left_comm _ (scaleConst r σ), mul_div_mul_left _ _ hC_ne,
    mul_div_mul_left _ _ hC_ne]
  suffices hgen : ∀ W₁ W₂ : ℝ, W₁ ≠ 0 → W₂ ≠ 0 →
      W₁ = Real.exp c - Real.exp (γ * c) →
      W₂ = Real.exp (m - c + γ * m) - Real.exp (m + γ * (m - c)) →
      (K - Real.exp (m - c)) *
          ((Real.exp (γ * (y + c - m)) - γ * Real.exp (y + c - m)) / (1 - γ) -
            (Real.exp (γ * c) - γ * Real.exp c) / (1 - γ) *
              (Real.exp (y + c - m) - Real.exp (γ * (y + c - m))) / W₁) +
          (Real.exp (y + c - m) - Real.exp (γ * (y + c - m))) / W₁ * valueComp8 r σ K c m =
        ((K - Real.exp (m - c)) * Real.exp (γ * m) -
            valueComp8 r σ K c m * Real.exp (γ * (m - c))) / W₂ * Real.exp y +
        (valueComp8 r σ K c m * Real.exp (m - c) - (K - Real.exp (m - c)) * Real.exp m) / W₂ *
          Real.exp (γ * y) from
    hgen _ _ hWc_ne hden_ne rfl rfl
  intro W₁ W₂ hW₁ hW₂ hW₁_eq hW₂_eq
  field_simp [h1γ_ne, hW₁, hW₂]
  rw [hW₁_eq, hW₂_eq]
  have he1 : (m - c) * γ = γ * m - γ * c := by ring
  have he2 : γ * (y + c - m) = γ * y + γ * c - γ * m := by ring
  simp only [mul_add, mul_sub, he1, he2, mul_comm c γ, mul_comm m γ,
    show γ * (m - c) = γ * m - γ * c by ring, Real.exp_add, Real.exp_sub]
  field_simp [Real.exp_ne_zero]; ring

lemma continuous_smoothPasteMoll {r σ K c ε : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) :
    Continuous (fun p : ℝ × ℝ ↦ smoothPasteMoll r σ K c ε p.1 p.2) := by
  let a : ℝ := optimalBarrier r σ K c
  let hL : ℝ → ℝ := smoothPasteLeft K
  let hR : ℝ → ℝ := smoothPasteRight r σ K c
  let gε : ℝ → ℝ := fun u ↦ hL u + blendStep ((u - a) / ε) * (hR u - hL u)
  have hhL : Continuous hL := by
    simp_rw [hL, funext (smoothPasteLeft_def K)]
    exact continuous_const.sub Real.continuous_exp
  have hhR : Continuous hR := by
    have hs : Continuous (fun u : ℝ ↦ u - a) := continuous_id.sub continuous_const
    simp_rw [hR, funext (smoothPasteRight_def r σ K c), scaleZ_def, scaleW_def]
    exact (continuous_const.mul (((Real.continuous_exp.comp (continuous_const.mul hs)).sub
      (continuous_const.mul (Real.continuous_exp.comp hs))).div_const _)).sub
      (continuous_const.mul (continuous_const.mul ((Real.continuous_exp.comp hs).sub
        (Real.continuous_exp.comp (continuous_const.mul hs)))))
  have hgε : Continuous gε :=
    hhL.add ((contDiff_two_blendStep.continuous.comp
      ((continuous_id.sub continuous_const).div_const ε)).mul (hhR.sub hhL))
  have hV2 : Continuous (fun p : ℝ × ℝ ↦ valueCase2 r σ K c p.1 p.2) :=
    (contDiff_two_valueCase2 r σ K c).continuous
  let S₁ : Set (ℝ × ℝ) := {p | p.2 ≤ a + c}; let S₂ : Set (ℝ × ℝ) := {p | a + c ≤ p.2}
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ smoothPasteMoll r σ K c ε p.1 p.2) S₁ :=
    (hgε.comp continuous_fst).continuousOn.congr fun p hp ↦ by
      rw [smoothPasteMoll_def]; dsimp only; split_ifs with h
      · rfl
      · exact absurd hp h
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ smoothPasteMoll r σ K c ε p.1 p.2) S₂ := by
    refine (hV2.add ((hgε.comp continuous_fst).sub (hhR.comp continuous_fst))).continuousOn.congr
      fun p hp ↦ ?_
    have hp' : a + c ≤ p.2 := hp
    rcases hp'.eq_or_lt with heq | hlt
    · rw [smoothPasteMoll_def]; dsimp only; split_ifs with h
      · have hadd : valueCase2 r σ K c p.1 p.2 = hR p.1 := by
          dsimp only [hR]
          rw [← heq, valueCase2_at_add hr hσ hc, smoothPasteRight_def]
          exact valueCase1_eq_linear_comb hr hσ hK hc (by linarith : a + c ≠ a)
        dsimp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
        rw [hadd]; dsimp only [gε, hL, hR, a]; ring
      · exact absurd heq.ge h
    · rw [smoothPasteMoll_def]; dsimp only; split_ifs with h
      · exact absurd h hlt.not_ge
      · rfl
  rw [← continuousOn_univ, show (univ : Set (ℝ × ℝ)) =
    S₁ ∪ S₂ from by ext p; simp [S₁, S₂, le_total]]
  exact h1.union_of_isClosed h2 (isClosed_le continuous_snd continuous_const)
    (isClosed_le continuous_const continuous_snd)

/-- Uniform $N$-step dyadic-style partition grid point $T k / N \in \mathbb{R}_{\ge 0}$. -/
@[nolint defsWithUnderscore] def gridTime (T : ℝ≥0) (N k : ℕ) : ℝ≥0 := T * (k : ℝ≥0) / (N : ℝ≥0)

lemma gridTime_zero (T : ℝ≥0) (N : ℕ) : gridTime T N 0 = 0 := by simp [gridTime]

lemma gridTime_self (T : ℝ≥0) {N : ℕ} (hN : 0 < N) : gridTime T N N = T := by
  ext; simp only [gridTime, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
  exact mul_div_cancel_right₀ (T : ℝ) (Nat.cast_ne_zero.mpr hN.ne')

lemma gridTime_mono (T : ℝ≥0) (N : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    gridTime T N k₁ ≤ gridTime T N k₂ := by
  rw [← NNReal.coe_le_coe]
  simp only [gridTime, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]; gcongr

lemma gridTime_sub_coe (T : ℝ≥0) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (gridTime T N (k + 1) : ℝ) - (gridTime T N k : ℝ) = (T : ℝ) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [gridTime, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add,
    Nat.cast_one]
  field_simp [hN_ne]; push_cast; ring

/-- Modulus of continuity $\sup \{|f(s) - f(t)| : 0 \le s, t \le T,\ |s - t| \le \delta\}$
of a path $f : \mathbb{R}_{\ge 0} \to \mathbb{R}$ on $[0, T]$. -/
@[nolint defsWithUnderscore] def pathModulus (f : ℝ≥0 → ℝ) (T : ℝ≥0) (δ : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - (t : ℝ)| ≤ δ ∧ d = |f s - f t|}

lemma pathModulus_def (f : ℝ≥0 → ℝ) (T : ℝ≥0) (δ : ℝ) : pathModulus f T δ =
    sSup {d : ℝ | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - (t : ℝ)| ≤ δ ∧ d = |f s - f t|} := by
  rfl

lemma bddAbove_pathModulus_set (f : ℝ≥0 → ℝ) (hf : Continuous f) (T : ℝ≥0) (δ : ℝ) :
    BddAbove {d : ℝ | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - (t : ℝ)| ≤ δ ∧ d = |f s - f t|} := by
  refine ⟨2 * sSup ((fun u ↦ |f u|) '' Icc 0 T), ?_⟩
  rintro d ⟨s, t, hs, ht, _, rfl⟩
  have hbdd : BddAbove ((fun u ↦ |f u|) '' Icc 0 T) :=
    (isCompact_Icc.image (continuous_abs.comp hf)).bddAbove
  calc |f s - f t| ≤ |f s| + |f t| := abs_sub _ _
    _ ≤ 2 * sSup ((fun u ↦ |f u|) '' Icc 0 T) := by
        linarith [le_csSup hbdd ⟨s, ⟨zero_le, hs⟩, rfl⟩, le_csSup hbdd ⟨t, ⟨zero_le, ht⟩, rfl⟩]

lemma pathModulus_nonneg (f : ℝ≥0 → ℝ) (hf : Continuous f) (T : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ pathModulus f T δ :=
  le_csSup (bddAbove_pathModulus_set f hf T δ) ⟨0, 0, zero_le, zero_le, by simp [hδ], by simp⟩

lemma abs_sub_le_pathModulus {f : ℝ≥0 → ℝ} (hf : Continuous f) {T : ℝ≥0} {δ : ℝ}
    {s t : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T) (hst : |(s : ℝ) - (t : ℝ)| ≤ δ) :
    |f s - f t| ≤ pathModulus f T δ :=
  le_csSup (bddAbove_pathModulus_set f hf T δ) ⟨s, t, hs, ht, hst, rfl⟩

lemma tendsto_pathModulus_zero {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ pathModulus f T ((T : ℝ) / (n + 1 : ℝ))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn (s := Icc 0 T))
    (ε / 2) (half_pos hε)
  have ht : Tendsto (fun n : ℕ ↦ (T : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  filter_upwards [ht.eventually (Iio_mem_nhds hδ_pos)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pathModulus_nonneg f hf T (by positivity))]
  have hcsup : pathModulus f T ((T : ℝ) / (n + 1 : ℝ)) ≤ ε / 2 := by
    refine csSup_le ⟨0, ⟨0, 0, zero_le, zero_le,
      by simp only [NNReal.coe_zero, sub_self, abs_zero]; positivity, by simp⟩⟩ ?_
    rintro d ⟨s, t, hs, ht', hst, rfl⟩
    have hlt := hδ s ⟨zero_le, hs⟩ t ⟨zero_le, ht'⟩ (by rw [NNReal.dist_eq]; exact hst.trans_lt hn)
    rw [Real.dist_eq] at hlt; exact hlt.le
  linarith

lemma measurable_pathModulus_of_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Y : ℝ≥0 → Ω → ℝ} (hY_meas : ∀ t : ℝ≥0, Measurable (Y t))
    (hY_cont : ∀ ω, Continuous (Y · ω)) (T : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) :
    Measurable (fun ω ↦ pathModulus (Y · ω) T δ) := by
  let D : Set (ℝ≥0 × ℝ≥0) := {p | p.1 ≤ T} ∩ ({p | p.2 ≤ T} ∩ {p | |(p.1 : ℝ) - (p.2 : ℝ)| ≤ δ})
  have hD_closed : IsClosed D := (isClosed_le continuous_fst continuous_const).inter
    ((isClosed_le continuous_snd continuous_const).inter (isClosed_le (continuous_abs.comp
      ((NNReal.continuous_coe.comp continuous_fst).sub
        (NNReal.continuous_coe.comp continuous_snd))) continuous_const))
  have : CompactSpace D := isCompact_iff_compactSpace.mp
    ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hD_closed fun p hp ↦
      ⟨⟨zero_le, hp.1⟩, ⟨zero_le, hp.2.1⟩⟩)
  have : Nonempty D :=
    ⟨⟨(0, 0), (zero_le : (0 : ℝ≥0) ≤ T), (zero_le : (0 : ℝ≥0) ≤ T), by simp [hδ]⟩⟩
  let seq : ℕ → D := TopologicalSpace.denseSeq D
  have hdense : DenseRange seq := TopologicalSpace.denseRange_denseSeq D
  have hsup_eq : (fun ω ↦ pathModulus (Y · ω) T δ) =
      fun ω ↦ (⨆ n : ℕ, ENNReal.ofReal |Y (seq n).1.1 ω - Y (seq n).1.2 ω|).toReal := by
    ext ω
    have hcont_p : Continuous (fun p : D ↦ |Y p.1.1 ω - Y p.1.2 ω|) := continuous_abs.comp
      (((hY_cont ω).comp (continuous_fst.comp continuous_subtype_val)).sub
        ((hY_cont ω).comp (continuous_snd.comp continuous_subtype_val)))
    obtain ⟨_, ⟨⟨⟨s₀, t₀⟩, hs₀, ht₀, hst₀⟩, rfl⟩, hp₀⟩ :=
      (isCompact_range hcont_p).exists_isGreatest (range_nonempty _)
    have hsSup : pathModulus (Y · ω) T δ = |Y s₀ ω - Y t₀ ω| := by
      refine le_antisymm (csSup_le ⟨0, ⟨0, 0, zero_le, zero_le, by simp [hδ], by simp⟩⟩ ?_)
        (le_csSup (bddAbove_pathModulus_set _ (hY_cont ω) T δ) ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩)
      rintro d ⟨s, t, hs, ht, hst, rfl⟩; exact hp₀ ⟨⟨(s, t), hs, ht, hst⟩, rfl⟩
    have htop_ne : (⨆ n : ℕ, ENNReal.ofReal |Y (seq n).1.1 ω - Y (seq n).1.2 ω|) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hp₀ ⟨seq n, rfl⟩))
    have hiSup_N : (⨆ n : ℕ, ENNReal.ofReal |Y (seq n).1.1 ω - Y (seq n).1.2 ω|) =
        ENNReal.ofReal |Y s₀ ω - Y t₀ ω| := by
      refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hp₀ ⟨seq n, rfl⟩)) ?_
      rw [ENNReal.ofReal_le_iff_le_toReal htop_ne]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousAt_iff.mp
        (hcont_p.continuousAt (x := ⟨(s₀, t₀), hs₀, ht₀, hst₀⟩)) ε hε
      obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hdense ⟨(s₀, t₀), hs₀, ht₀, hst₀⟩ δ' hδ'_pos
      have hdist := hδ' (by rwa [dist_comm])
      rw [Real.dist_eq, abs_sub_lt_iff] at hdist
      have htoReal := ENNReal.toReal_mono htop_ne
        (le_iSup (fun k : ℕ ↦ ENNReal.ofReal |Y (seq k).1.1 ω - Y (seq k).1.2 ω|) n)
      rw [ENNReal.toReal_ofReal (abs_nonneg _)] at htoReal; linarith
    rw [hsSup, hiSup_N, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [hsup_eq]
  exact Measurable.ennreal_toReal (Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp ((hY_meas (seq n).1.1).sub (hY_meas (seq n).1.2))))

end StoppedItoAndHJB

end Papers.arxiv_2509_00999
