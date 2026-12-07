module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, "Constructing optimal Wannier
   functions via potential theory: isolated single band for matrix models", arXiv:2502.08641
   (v3), https://arxiv.org/abs/2502.08641v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08641.ExamplesHaldaneTopo

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Tight-Binding Example 3: Chern Number and Topological Obstruction (Section 8.3)

This file completes the formalization of Example 3 (`sec:ntrivial`, `main.tex:2860-2869`) of
Hanwen Zhang, *"Constructing optimal Wannier functions via potential theory: isolated single band
for matrix models"* (`arXiv:2502.08641v3`):

* `example3_chern_eq`: proves via Green's theorem on the two reciprocal strips `[-1/2, 0]` and
  `[0, 1/2]` covered by `ex3UMinusFrame` and `ex3UPlusFrame` and the transition winding on
  `κ₂ = 0` and `κ₂ = 1/2` that `firstChernNumber12 example3Model = 1`,
  `firstChernNumberReal example3Model = -1` (because `haldaneLattice.det = -√3/2 < 0`), and
  `firstChernNumber example3Model = -1`.
* `example3_no_periodicAnalyticBlochFrame`: deduces via `thm:chern`
  (`exists_periodicAnalyticBlochFrame_iff_firstChernNumber_eq_zero`) that no global real-analytic
  $\Lambda^*$-periodic Bloch frame exists for `example3Model`.
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

private lemma cexp_pos_I_real (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  rw [show (Complex.I * (x : ℂ)) = (x : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private lemma contDiffOn_berryConnection12_open {L : Lattice2D} {n : Type*} [Fintype n]
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 1 (berryConnection1 L u) U ∧ ContDiffOn ℝ 1 (berryConnection2 L u) U := by
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by norm_num)
  have hu0 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hdir : ∀ v : EuclideanSpace ℝ (Fin 2),
      ContDiffOn ℝ 1 (fun k ↦ (Complex.I * (star (u k) ⬝ᵥ fderiv ℝ u k v)).re) U := fun v ↦ by
    have hfdv : ContDiffOn ℝ 1 (fun k ↦ fderiv ℝ u k v) U := hu1.clm_apply contDiffOn_const
    have hdot : ContDiffOn ℝ 1 (fun k ↦ star (u k) ⬝ᵥ fderiv ℝ u k v) U := by
      have heq : (fun k ↦ star (u k) ⬝ᵥ fderiv ℝ u k v) =
          fun k ↦ ∑ i : n, Complex.conjCLE (u k i) * fderiv ℝ u k v i := by
        ext k; simp [dotProduct]
      rw [heq]
      refine ContDiffOn.sum fun i _ ↦ ?_
      have hui : ContDiffOn ℝ 1 (fun k ↦ u k i) U :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).contDiff.comp_contDiffOn hu0)
      have hvi : ContDiffOn ℝ 1 (fun k ↦ fderiv ℝ u k v i) U :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).contDiff.comp_contDiffOn hfdv)
      exact (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hui).mul hvi
    exact Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul hdot)
  constructor
  · rw [funext (berryConnection1_def L u)]
    simpa [kappaDeriv1_def] using hdir L.b₁
  · rw [funext (berryConnection2_def L u)]
    simpa [kappaDeriv2_def] using hdir L.b₂

private lemma haldane_strip_green {a b : ℝ} (hab : a ≤ b)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hbox : ∀ κ₁ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ κ₂ ∈ Set.Icc a b,
      haldaneLattice.kEquiv ![κ₁, κ₂] ∈ U)
    {u : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ}
    (hu_an : AnalyticOnNhd ℝ u U) (hu_per : haldaneLattice.IsReciprocalPeriodic u)
    (hu_frame : IsBlochFrame example3Model u U) :
    (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in a..b,
        berryCurvature12 example3Model (haldaneLattice.kEquiv ![κ₁, κ₂])) =
      ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
        berryConnection1 haldaneLattice u (haldaneLattice.kEquiv ![κ₁, a]) -
          berryConnection1 haldaneLattice u (haldaneLattice.kEquiv ![κ₁, b]) := by
  have hu_cd : ContDiffOn ℝ 2 u U := hu_an.contDiffOn (n := 2) hU.uniqueDiffOn
  obtain ⟨hA₁, hA₂⟩ := contDiffOn_berryConnection12_open (L := haldaneLattice) hU hu_cd
  let A₁ := berryConnection1 haldaneLattice u
  let A₂ := berryConnection2 haldaneLattice u
  let J : Set ℝ := Set.Icc (-1 / 2 : ℝ) (1 / 2)
  let Iab : Set ℝ := Set.Icc a b
  have hκ_cont : Continuous fun p : ℝ × ℝ ↦ haldaneLattice.kEquiv ![p.1, p.2] :=
    haldaneLattice.kEquiv.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i <;> [exact continuous_fst; exact continuous_snd])
  have hf1_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      kappaDeriv1 haldaneLattice A₂ (haldaneLattice.kEquiv ![p.1, p.2])) (J ×ˢ Iab) := by
    have hk1 : ContinuousOn (kappaDeriv1 haldaneLattice A₂) U :=
      ((hA₂.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn).clm_apply
        continuousOn_const
    exact hk1.comp hκ_cont.continuousOn fun p hp ↦ hbox p.1 hp.1 p.2 hp.2
  have hf2_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      kappaDeriv2 haldaneLattice A₁ (haldaneLattice.kEquiv ![p.1, p.2])) (J ×ˢ Iab) := by
    have hk2 : ContinuousOn (kappaDeriv2 haldaneLattice A₁) U :=
      ((hA₁.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn).clm_apply
        continuousOn_const
    exact hk2.comp hκ_cont.continuousOn fun p hp ↦ hbox p.1 hp.1 p.2 hp.2
  have hf1_int : IntegrableOn (fun p : ℝ × ℝ ↦
      kappaDeriv1 haldaneLattice A₂ (haldaneLattice.kEquiv ![p.1, p.2]))
      (J ×ˢ Iab) (volume.prod volume) :=
    hf1_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hf2_int : IntegrableOn (fun p : ℝ × ℝ ↦
      kappaDeriv2 haldaneLattice A₁ (haldaneLattice.kEquiv ![p.1, p.2]))
      (J ×ˢ Iab) (volume.prod volume) :=
    hf2_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have huJ : uIcc (-1 / 2 : ℝ) (1 / 2) = J := Set.uIcc_of_le (by norm_num)
  have huI : uIcc a b = Iab := Set.uIcc_of_le hab
  have hcomp : ∀ κ₁ ∈ J, ∀ κ₂ ∈ Iab,
      berryCurvature12 example3Model (haldaneLattice.kEquiv ![κ₁, κ₂]) =
        kappaDeriv1 haldaneLattice A₂ (haldaneLattice.kEquiv ![κ₁, κ₂]) -
          kappaDeriv2 haldaneLattice A₁ (haldaneLattice.kEquiv ![κ₁, κ₂]) :=
    fun κ₁ h₁ κ₂ h₂ ↦ (berryCurvature12_eq_curl_kappa example3Model hU hu_cd hu_frame
      (hbox κ₁ h₁ κ₂ h₂)).symm
  have hsub_eq : (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in a..b,
        berryCurvature12 example3Model (haldaneLattice.kEquiv ![κ₁, κ₂])) =
      (∫ κ₂ in a..b, ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
        kappaDeriv1 haldaneLattice A₂ (haldaneLattice.kEquiv ![κ₁, κ₂])) -
      (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in a..b,
        kappaDeriv2 haldaneLattice A₁ (haldaneLattice.kEquiv ![κ₁, κ₂])) := by
    have hcongr : (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in a..b,
          berryCurvature12 example3Model (haldaneLattice.kEquiv ![κ₁, κ₂])) =
        ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in a..b,
          (kappaDeriv1 haldaneLattice A₂ (haldaneLattice.kEquiv ![κ₁, κ₂]) -
            kappaDeriv2 haldaneLattice A₁ (haldaneLattice.kEquiv ![κ₁, κ₂])) :=
      intervalIntegral.integral_congr fun κ₁ h₁ ↦ intervalIntegral.integral_congr fun κ₂ h₂ ↦
        hcomp κ₁ (huJ ▸ h₁) κ₂ (huI ▸ h₂)
    rw [hcongr]
    simp only [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    let F₁ : ℝ × ℝ → ℝ := fun p ↦ kappaDeriv1 haldaneLattice A₂ (haldaneLattice.kEquiv ![p.1, p.2])
    let F₂ : ℝ × ℝ → ℝ := fun p ↦ kappaDeriv2 haldaneLattice A₁ (haldaneLattice.kEquiv ![p.1, p.2])
    have hint1 : (∫ κ₁ in J, ∫ κ₂ in Iab, (F₁ (κ₁, κ₂) - F₂ (κ₁, κ₂))) =
        ∫ p in J ×ˢ Iab, (F₁ p - F₂ p) ∂(volume.prod volume) :=
      (setIntegral_prod (fun p ↦ F₁ p - F₂ p) (hf1_int.sub hf2_int)).symm
    have hint2 : ∫ p in J ×ˢ Iab, (F₁ p - F₂ p) ∂(volume.prod volume) =
        (∫ p in J ×ˢ Iab, F₁ p ∂(volume.prod volume)) -
          ∫ p in J ×ˢ Iab, F₂ p ∂(volume.prod volume) :=
      integral_sub hf1_int hf2_int
    have hintF1 : ∫ p in J ×ˢ Iab, F₁ p ∂(volume.prod volume) =
        ∫ κ₂ in Iab, ∫ κ₁ in J, F₁ (κ₁, κ₂) := by
      rw [setIntegral_prod F₁ hf1_int]
      have hf1' : Integrable (Function.uncurry fun κ₁ κ₂ ↦ F₁ (κ₁, κ₂))
          ((volume.restrict J).prod (volume.restrict Iab)) := by
        rw [Measure.prod_restrict]; exact hf1_int
      exact integral_integral_swap hf1'
    change (∫ κ₁ in J, ∫ κ₂ in Iab, (F₁ (κ₁, κ₂) - F₂ (κ₁, κ₂))) =
      (∫ κ₂ in Iab, ∫ κ₁ in J, F₁ (κ₁, κ₂)) - ∫ κ₁ in J, ∫ κ₂ in Iab, F₂ (κ₁, κ₂)
    rw [hint1, hint2, hintF1, setIntegral_prod F₂ hf2_int]
  have hper_b1 : ∀ k : EuclideanSpace ℝ (Fin 2),
      A₂ (k + haldaneLattice.b₁) = A₂ k := fun k ↦ by
    have hm : haldaneLattice.b₁ = haldaneLattice.recVec ![1, 0] := by simp [Lattice2D.recVec_def]
    have hfd : fderiv ℝ u (k + haldaneLattice.recVec ![1, 0]) haldaneLattice.b₂ =
        fderiv ℝ u k haldaneLattice.b₂ :=
      hu_per.fderiv_apply haldaneLattice.b₂ k ![1, 0]
    simp only [A₂, berryConnection2_def, kappaDeriv2_def]
    rw [hm, hu_per k ![1, 0], hfd]
  have hterm1 : (∫ κ₂ in a..b, ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
        kappaDeriv1 haldaneLattice A₂ (haldaneLattice.kEquiv ![κ₁, κ₂])) = 0 := by
    have hin : ∀ κ₂ ∈ uIcc a b,
        (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
          kappaDeriv1 haldaneLattice A₂ (haldaneLattice.kEquiv ![κ₁, κ₂])) = 0 := fun κ₂ hκ₂ ↦ by
      have hκ₂I : κ₂ ∈ Iab := huI ▸ hκ₂
      have hd : ∀ κ₁ ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt (fun t : ℝ ↦ A₂ (haldaneLattice.kEquiv ![t, κ₂]))
            (kappaDeriv1 haldaneLattice A₂ (haldaneLattice.kEquiv ![κ₁, κ₂])) κ₁ :=
        fun κ₁ hκ₁ ↦ by
          have hκ₁J : κ₁ ∈ J := huJ ▸ hκ₁
          exact hasDerivAt_comp_kEquiv_fst haldaneLattice
            ((hA₂.contDiffAt (hU.mem_nhds (hbox κ₁ hκ₁J κ₂ hκ₂I))).differentiableAt one_ne_zero)
      have hint : IntervalIntegrable (fun κ₁ ↦
          kappaDeriv1 haldaneLattice A₂ (haldaneLattice.kEquiv ![κ₁, κ₂]))
          volume (-1 / 2) (1 / 2) :=
        (hf1_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun κ₁ hκ₁ ↦ ⟨hκ₁, hκ₂I⟩).intervalIntegrable_of_Icc (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      have hshift : haldaneLattice.kEquiv ![1 / 2, κ₂] =
          haldaneLattice.kEquiv ![-1 / 2, κ₂] + haldaneLattice.b₁ := by
        rw [haldaneLattice.kEquiv_apply, haldaneLattice.kEquiv_apply]
        ext i; fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring
      rw [hshift, hper_b1, sub_self]
    rw [intervalIntegral.integral_congr hin, intervalIntegral.integral_zero]
  have hterm2 : -(∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in a..b,
        kappaDeriv2 haldaneLattice A₁ (haldaneLattice.kEquiv ![κ₁, κ₂])) =
      ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), A₁ (haldaneLattice.kEquiv ![κ₁, a]) -
        A₁ (haldaneLattice.kEquiv ![κ₁, b]) := by
    have hin : (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in a..b,
          kappaDeriv2 haldaneLattice A₁ (haldaneLattice.kEquiv ![κ₁, κ₂])) =
        ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), A₁ (haldaneLattice.kEquiv ![κ₁, b]) -
          A₁ (haldaneLattice.kEquiv ![κ₁, a]) := by
      refine intervalIntegral.integral_congr fun κ₁ hκ₁ ↦ ?_
      have hκ₁J : κ₁ ∈ J := huJ ▸ hκ₁
      have hd : ∀ κ₂ ∈ uIcc a b,
          HasDerivAt (fun t : ℝ ↦ A₁ (haldaneLattice.kEquiv ![κ₁, t]))
            (kappaDeriv2 haldaneLattice A₁ (haldaneLattice.kEquiv ![κ₁, κ₂])) κ₂ :=
        fun κ₂ hκ₂ ↦ by
          have hκ₂I : κ₂ ∈ Iab := huI ▸ hκ₂
          exact hasDerivAt_comp_kEquiv_snd haldaneLattice
            ((hA₁.contDiffAt (hU.mem_nhds (hbox κ₁ hκ₁J κ₂ hκ₂I))).differentiableAt one_ne_zero)
      have hint : IntervalIntegrable (fun κ₂ ↦
          kappaDeriv2 haldaneLattice A₁ (haldaneLattice.kEquiv ![κ₁, κ₂])) volume a b :=
        (hf2_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun κ₂ hκ₂ ↦ ⟨hκ₁J, hκ₂⟩).intervalIntegrable_of_Icc hab
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [hin, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ neg_sub _ _
  rw [hsub_eq, hterm1, zero_sub, hterm2]

private lemma ex3_line_gauge_diff {κ₂ : ℝ} {θ : ℝ → ℝ} {θ' : ℝ → ℝ}
    (hplus_diff : ∀ κ₁ : ℝ, DifferentiableAt ℝ ex3UPlusFrame (haldaneLattice.kEquiv ![κ₁, κ₂]))
    (hminus_diff : ∀ κ₁ : ℝ, DifferentiableAt ℝ ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, κ₂]))
    (hminus_norm : ∀ κ₁ : ℝ,
      star (ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, κ₂])) ⬝ᵥ
        ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, κ₂]) = 1)
    (hθ : ∀ κ₁ : ℝ, HasDerivAt θ (θ' κ₁) κ₁)
    (hgauge : ∀ t : ℝ, ex3UPlusFrame (haldaneLattice.kEquiv ![t, κ₂]) =
      Complex.exp (Complex.I * (θ t : ℂ)) • ex3UMinusFrame (haldaneLattice.kEquiv ![t, κ₂]))
    (κ₁ : ℝ) :
    berryConnection1 haldaneLattice ex3UPlusFrame (haldaneLattice.kEquiv ![κ₁, κ₂]) -
      berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, κ₂]) =
        -θ' κ₁ := by
  have hd_plus := hasDerivAt_comp_kEquiv_fst haldaneLattice (κ₁ := κ₁) (κ₂ := κ₂) (hplus_diff κ₁)
  have hd_minus := hasDerivAt_comp_kEquiv_fst haldaneLattice (κ₁ := κ₁) (κ₂ := κ₂) (hminus_diff κ₁)
  have hd_c : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (θ t : ℂ)))
      ((Complex.I * (θ' κ₁ : ℂ)) * Complex.exp (Complex.I * (θ κ₁ : ℂ))) κ₁ := by
    have h1 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt κ₁ (hθ κ₁)).const_mul
      Complex.I).cexp
    simpa [mul_comm] using h1
  have hd_sm : HasDerivAt (fun t : ℝ ↦ ex3UPlusFrame (haldaneLattice.kEquiv ![t, κ₂]))
      ((Complex.I * (θ' κ₁ : ℂ) * Complex.exp (Complex.I * (θ κ₁ : ℂ))) •
          ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, κ₂]) +
        Complex.exp (Complex.I * (θ κ₁ : ℂ)) •
          kappaDeriv1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, κ₂])) κ₁ :=
    ((hd_c.smul hd_minus).congr_deriv (add_comm _ _)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by
        change ex3UPlusFrame (haldaneLattice.kEquiv ![t, κ₂]) =
          Complex.exp (Complex.I * (θ t : ℂ)) • ex3UMinusFrame (haldaneLattice.kEquiv ![t, κ₂])
        exact hgauge t)
  have hkd := hd_plus.unique hd_sm
  have hunit : star (Complex.exp (Complex.I * (θ κ₁ : ℂ))) *
      Complex.exp (Complex.I * (θ κ₁ : ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  have hdot : star (ex3UPlusFrame (haldaneLattice.kEquiv ![κ₁, κ₂])) ⬝ᵥ
        kappaDeriv1 haldaneLattice ex3UPlusFrame (haldaneLattice.kEquiv ![κ₁, κ₂]) =
      Complex.I * (θ' κ₁ : ℂ) +
        star (ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, κ₂])) ⬝ᵥ
          kappaDeriv1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, κ₂]) := by
    rw [hkd, hgauge κ₁, dotProduct_add, star_smul, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, hminus_norm κ₁, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, mul_one]
    linear_combination (I * (θ' κ₁ : ℂ) +
      star (ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, κ₂])) ⬝ᵥ
        kappaDeriv1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, κ₂])) * hunit
  rw [berryConnection1_def, berryConnection1_def, hdot, mul_add, Complex.add_re,
    show Complex.I * (Complex.I * (θ' κ₁ : ℂ)) = ((-(θ' κ₁) : ℝ) : ℂ) by
      push_cast; linear_combination (θ' κ₁ : ℂ) * Complex.I_sq]
  simp only [Complex.ofReal_re, add_sub_cancel_right]

private lemma ex3UMinusFrame_analyticAt_top (κ₁ : ℝ) :
    AnalyticAt ℝ ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, 1 / 2]) := by
  have hbot : haldaneLattice.kEquiv ![κ₁, -1 / 2] ∈ ex3UMinus := by
    rw [ex3UMinus_def, Set.mem_ofPred_eq, haldaneLattice.kEquiv.symm_apply_apply]
    norm_num
  have ha := ex3UMinusFrame_analytic (haldaneLattice.kEquiv ![κ₁, -1 / 2]) hbot
  have heq : haldaneLattice.kEquiv ![κ₁, 1 / 2] =
      haldaneLattice.kEquiv ![κ₁, -1 / 2] + haldaneLattice.recVec ![0, 1] := by
    have h1 : (![κ₁, 1 / 2] : Fin 2 → ℝ) =
        ![κ₁, -1 / 2] + fun i : Fin 2 ↦ ((![0, 1] : Fin 2 → ℤ) i : ℝ) := by
      ext i; fin_cases i <;> norm_num
    rw [h1, map_add, haldaneLattice.kEquiv_int_eq_recVec]
  rw [heq]
  have han_sub : AnalyticAt ℝ (fun y ↦ ex3UMinusFrame (y - haldaneLattice.recVec ![0, 1]))
      (haldaneLattice.kEquiv ![κ₁, -1 / 2] + haldaneLattice.recVec ![0, 1]) :=
    ha.comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp)
  exact han_sub.congr (Eventually.of_forall fun y ↦ by
    have hp := ex3UMinusFrame_periodic (y - haldaneLattice.recVec ![0, 1]) ![0, 1]
    rw [sub_add_cancel] at hp
    exact hp.symm)

private lemma ex3UPlusFrame_eq_smul_ex3UMinusFrame (k : EuclideanSpace ℝ (Fin 2))
    (hk_minus : 0 < example3E k - example3D3 k) (hk_plus : 0 < example3E k + example3D3 k)
    (w : ℂ)
    (hw : w * ((haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ)) =
      (Real.sqrt (haldaneD1 k ^ 2 + haldaneD2 k ^ 2) : ℂ))
    (hw2 : w * (example3E k - example3D3 k : ℂ) =
      (Real.sqrt (example3E k - example3D3 k) / Real.sqrt (example3E k + example3D3 k) : ℂ) *
        ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ))) :
    ex3UPlusFrame k = w • ex3UMinusFrame k := by
  have hR_pos : 0 < example3E k := lt_of_lt_of_le (by norm_num) (example3E_ge k)
  have hsq : example3E k ^ 2 = haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + example3D3 k ^ 2 := by
    exact example3E_sq k
  have hd_sq : haldaneD1 k ^ 2 + haldaneD2 k ^ 2 =
      (example3E k + example3D3 k) * (example3E k - example3D3 k) := by linarith
  have hsq_p : Real.sqrt (example3E k + example3D3 k) ≠ 0 :=
    (Real.sqrt_pos.mpr hk_plus).ne'
  have hsq_m : Real.sqrt (example3E k - example3D3 k) ≠ 0 :=
    (Real.sqrt_pos.mpr hk_minus).ne'
  have hsq_2R : Real.sqrt (2 * example3E k) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsp : Real.sqrt (2 * example3E k * (example3E k + example3D3 k)) =
      Real.sqrt (2 * example3E k) * Real.sqrt (example3E k + example3D3 k) :=
    Real.sqrt_mul (by positivity) _
  have hsm : Real.sqrt (2 * example3E k * (example3E k - example3D3 k)) =
      Real.sqrt (2 * example3E k) * Real.sqrt (example3E k - example3D3 k) :=
    Real.sqrt_mul (by positivity) _
  have hsd : Real.sqrt (haldaneD1 k ^ 2 + haldaneD2 k ^ 2) =
      Real.sqrt (example3E k + example3D3 k) * Real.sqrt (example3E k - example3D3 k) := by
    rw [hd_sq, Real.sqrt_mul hk_plus.le]
  ext i
  fin_cases i
  · change ex3UPlusFrame k 0 = w * ex3UMinusFrame k 0
    simp only [ex3UPlusFrame_def, ex3UMinusFrame_def, Pi.smul_apply,
      Matrix.cons_val_zero, Complex.real_smul, hsp, hsm]
    rw [mul_left_comm, hw, hsd]
    have hsq1 : (Real.sqrt (example3E k + example3D3 k) : ℂ) *
        (Real.sqrt (example3E k + example3D3 k) : ℂ) =
        (example3E k : ℂ) + (example3D3 k : ℂ) := by
      norm_cast; exact Real.mul_self_sqrt hk_plus.le
    push_cast
    conv_lhs => rw [← hsq1]
    field_simp [Complex.ofReal_ne_zero.mpr hsq_p, Complex.ofReal_ne_zero.mpr hsq_m,
      Complex.ofReal_ne_zero.mpr hsq_2R]
  · change ex3UPlusFrame k 1 = w * ex3UMinusFrame k 1
    simp only [ex3UPlusFrame_def, ex3UMinusFrame_def, Pi.smul_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.real_smul, hsp, hsm]
    rw [mul_left_comm, hw2]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hsq_p, Complex.ofReal_ne_zero.mpr hsq_m,
      Complex.ofReal_ne_zero.mpr hsq_2R]

private lemma haldaneD_at_half (κ₁ : ℝ) :
    let k := haldaneLattice.kEquiv ![κ₁, 1 / 2]
    haldaneD1 k = Real.cos (2 * Real.pi * κ₁) ∧
      haldaneD2 k = Real.sin (2 * Real.pi * κ₁) ∧
      haldaneD1 k ^ 2 + haldaneD2 k ^ 2 = 1 := by
  intro k
  have ha1 : ⟪k, haldaneLattice.a₁⟫ = 2 * Real.pi * κ₁ := haldane_inner_a₁_kEquiv κ₁ (1 / 2)
  have ha2 : ⟪k, haldaneLattice.a₂⟫ = Real.pi := by
    rw [show k = haldaneLattice.kEquiv ![κ₁, 1 / 2] from rfl, haldane_inner_a₂_kEquiv]; ring
  have hd1 : haldaneD1 k = Real.cos (2 * Real.pi * κ₁) := by
    rw [haldaneD1_def, ha1, ha2, Real.cos_pi]; ring
  have hd2 : haldaneD2 k = Real.sin (2 * Real.pi * κ₁) := by
    rw [haldaneD2_def, ha1, ha2, Real.sin_pi]; ring
  exact ⟨hd1, hd2, by rw [hd1, hd2, Real.cos_sq_add_sin_sq]⟩

private lemma haldaneD_at_zero (κ₁ : ℝ) :
    let k := haldaneLattice.kEquiv ![κ₁, 0]
    haldaneD1 k = 2 + Real.cos (2 * Real.pi * κ₁) ∧
      haldaneD2 k = Real.sin (2 * Real.pi * κ₁) ∧
      0 < haldaneD1 k := by
  intro k
  have ha1 : ⟪k, haldaneLattice.a₁⟫ = 2 * Real.pi * κ₁ := haldane_inner_a₁_kEquiv κ₁ 0
  have ha2 : ⟪k, haldaneLattice.a₂⟫ = 0 := by
    rw [show k = haldaneLattice.kEquiv ![κ₁, 0] from rfl, haldane_inner_a₂_kEquiv]; ring
  have hd1 : haldaneD1 k = 2 + Real.cos (2 * Real.pi * κ₁) := by
    rw [haldaneD1_def, ha1, ha2, Real.cos_zero]; ring
  have hd2 : haldaneD2 k = Real.sin (2 * Real.pi * κ₁) := by
    rw [haldaneD2_def, ha1, ha2, Real.sin_zero]; ring
  have hpos : 0 < haldaneD1 k := by rw [hd1]; linarith [Real.neg_one_le_cos (2 * Real.pi * κ₁)]
  exact ⟨hd1, hd2, hpos⟩

private lemma ex3_top_diff (κ₁ : ℝ) :
    berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, 1 / 2]) -
      berryConnection1 haldaneLattice ex3UPlusFrame (haldaneLattice.kEquiv ![κ₁, 1 / 2]) =
        2 * Real.pi := by
  have hmem_p : ∀ t : ℝ, haldaneLattice.kEquiv ![t, 1 / 2] ∈ ex3UPlus := fun t ↦ by
    rw [ex3UPlus_def, Set.mem_ofPred_eq, haldaneLattice.kEquiv.symm_apply_apply]; norm_num
  have hplus_diff : ∀ t : ℝ,
      DifferentiableAt ℝ ex3UPlusFrame (haldaneLattice.kEquiv ![t, 1 / 2]) := fun t ↦
    (ex3UPlusFrame_analytic _ (hmem_p t)).differentiableAt
  have hminus_diff : ∀ t : ℝ,
      DifferentiableAt ℝ ex3UMinusFrame (haldaneLattice.kEquiv ![t, 1 / 2]) := fun t ↦
    (ex3UMinusFrame_analyticAt_top t).differentiableAt
  have hminus_norm : ∀ t : ℝ,
      star (ex3UMinusFrame (haldaneLattice.kEquiv ![t, 1 / 2])) ⬝ᵥ
        ex3UMinusFrame (haldaneLattice.kEquiv ![t, 1 / 2]) = 1 := fun t ↦ by
    have hbot_mem : haldaneLattice.kEquiv ![t, -1 / 2] ∈ ex3UMinus := by
      rw [ex3UMinus_def, Set.mem_ofPred_eq, haldaneLattice.kEquiv.symm_apply_apply]; norm_num
    have hshift : haldaneLattice.kEquiv ![t, 1 / 2] =
        haldaneLattice.kEquiv ![t, -1 / 2] + haldaneLattice.recVec ![0, 1] := by
      have h1 : (![t, 1 / 2] : Fin 2 → ℝ) =
          ![t, -1 / 2] + fun i : Fin 2 ↦ ((![0, 1] : Fin 2 → ℤ) i : ℝ) := by
        ext i; fin_cases i <;> norm_num
      rw [h1, map_add, haldaneLattice.kEquiv_int_eq_recVec]
    rw [hshift, ex3UMinusFrame_periodic _ _]
    exact ((isBlochFrame_iff _ _ _).mp ex3UMinusFrame_isBlochFrame _ hbot_mem).2
  have hθ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hgauge : ∀ t : ℝ, ex3UPlusFrame (haldaneLattice.kEquiv ![t, 1 / 2]) =
      Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) •
        ex3UMinusFrame (haldaneLattice.kEquiv ![t, 1 / 2]) := fun t ↦ by
    set k := haldaneLattice.kEquiv ![t, 1 / 2]
    obtain ⟨hd1, hd2, hdsq⟩ := haldaneD_at_half t
    have hsq : example3E k ^ 2 = haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + example3D3 k ^ 2 := by
      exact example3E_sq k
    have hR_pos : 0 < example3E k := lt_of_lt_of_le (by norm_num) (example3E_ge k)
    have hk_plus : 0 < example3E k + example3D3 k := by
      have hgt : example3D3 k ^ 2 < example3E k ^ 2 := by linarith
      nlinarith [hR_pos]
    have hk_minus : 0 < example3E k - example3D3 k := by
      have hgt : example3D3 k ^ 2 < example3E k ^ 2 := by linarith
      nlinarith [hR_pos]
    have hpm : (example3E k + example3D3 k) * (example3E k - example3D3 k) = 1 := by linarith
    have hw_eq : Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) =
        (haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ) := by
      rw [cexp_pos_I_real, hd1, hd2]
    have hw1 : Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) *
          ((haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ)) =
        (Real.sqrt (haldaneD1 k ^ 2 + haldaneD2 k ^ 2) : ℂ) := by
      rw [hw_eq, hdsq, Real.sqrt_one, Complex.ofReal_one]
      have hsc : (haldaneD1 k : ℂ) ^ 2 + (haldaneD2 k : ℂ) ^ 2 = 1 := by exact_mod_cast hdsq
      linear_combination hsc - (haldaneD2 k : ℂ) ^ 2 * Complex.I_sq
    have hw2 : Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) *
          (example3E k - example3D3 k : ℂ) =
        (Real.sqrt (example3E k - example3D3 k) / Real.sqrt (example3E k + example3D3 k) : ℂ) *
          ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)) := by
      rw [hw_eq]
      have hmul_sq : Real.sqrt (example3E k + example3D3 k) *
          Real.sqrt (example3E k - example3D3 k) = 1 := by
        rw [← Real.sqrt_mul hk_plus.le, hpm, Real.sqrt_one]
      have hr : Real.sqrt (example3E k - example3D3 k) / Real.sqrt (example3E k + example3D3 k) =
          example3E k - example3D3 k := by
        have hs1 : Real.sqrt (example3E k - example3D3 k) ^ 2 = example3E k - example3D3 k :=
          Real.sq_sqrt hk_minus.le
        have hpos_p : Real.sqrt (example3E k + example3D3 k) ≠ 0 :=
          (Real.sqrt_pos.mpr hk_plus).ne'
        field_simp [hpos_p]
        calc Real.sqrt (example3E k - example3D3 k)
            = Real.sqrt (example3E k - example3D3 k) * 1 := (mul_one _).symm
          _ = Real.sqrt (example3E k - example3D3 k) *
                (Real.sqrt (example3E k + example3D3 k) *
                  Real.sqrt (example3E k - example3D3 k)) := by rw [hmul_sq]
          _ = Real.sqrt (example3E k - example3D3 k) ^ 2 *
                Real.sqrt (example3E k + example3D3 k) := by ring
          _ = (example3E k - example3D3 k) * Real.sqrt (example3E k + example3D3 k) := by rw [hs1]
      have hrc : (Real.sqrt (example3E k - example3D3 k) /
          Real.sqrt (example3E k + example3D3 k) : ℂ) = (example3E k - example3D3 k : ℂ) := by
        exact_mod_cast hr
      rw [hrc]; ring
    exact ex3UPlusFrame_eq_smul_ex3UMinusFrame k hk_minus hk_plus _ hw1 hw2
  have hdiff := ex3_line_gauge_diff hplus_diff hminus_diff hminus_norm hθ hgauge κ₁
  linarith

private lemma ex3_zero_integral :
    (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
      berryConnection1 haldaneLattice ex3UPlusFrame (haldaneLattice.kEquiv ![κ₁, 0]) -
        berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, 0])) = 0 := by
  let z0 : ℝ → ℂ := fun t ↦
    (haldaneD1 (haldaneLattice.kEquiv ![t, 0]) : ℂ) +
      Complex.I * (haldaneD2 (haldaneLattice.kEquiv ![t, 0]) : ℂ)
  have hz0_eq : ∀ t : ℝ, z0 t = 2 + Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) :=
    fun t ↦ by
      obtain ⟨hd1, hd2, _⟩ := haldaneD_at_zero t
      dsimp only [z0]; rw [hd1, hd2, cexp_pos_I_real]; push_cast; ring
  have hz0_re : ∀ t : ℝ, 1 ≤ (z0 t).re := fun t ↦ by
    obtain ⟨hd1, _, _⟩ := haldaneD_at_zero t
    dsimp only [z0]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero]
    rw [hd1]; linarith [Real.neg_one_le_cos (2 * Real.pi * t)]
  have hz0_slit : ∀ t : ℝ, z0 t ∈ Complex.slitPlane := fun t ↦
    Or.inl (lt_of_lt_of_le (by norm_num) (hz0_re t))
  have hz0_ne : ∀ t : ℝ, z0 t ≠ 0 := fun t ↦ Complex.slitPlane_ne_zero (hz0_slit t)
  have hz0_an : AnalyticOnNhd ℝ z0 Set.univ := fun t _ ↦ by
    have heq : z0 = fun s ↦ 2 + Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ)) :=
      funext hz0_eq
    rw [heq]
    exact analyticAt_const.add
      (((AnalyticAt.cexp (analyticAt_id (𝕜 := ℂ))).restrictScalars (𝕜 := ℝ)).comp
        (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp
          (analyticAt_const.mul analyticAt_id))))
  let θ0 : ℝ → ℝ := fun t ↦ (Complex.log (z0 t)).im
  let θ0' : ℝ → ℝ := fun t ↦ (deriv z0 t / z0 t).im
  have hθ0_der : ∀ t : ℝ, HasDerivAt θ0 (θ0' t) t := fun t ↦ by
    have hz_d : HasDerivAt z0 (deriv z0 t) t := (hz0_an t trivial).differentiableAt.hasDerivAt
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hz_d.clog_real (hz0_slit t))
  have hθ0'_cont : Continuous θ0' := by
    have hzd : Continuous (deriv z0) := by
      have hcd1 : ContDiff ℝ 1 z0 := (hz0_an.contDiff (n := 2)).of_le (by norm_num)
      have hfd := (hcd1.continuous_fderiv one_ne_zero).clm_apply
        (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
      have heq : deriv z0 = fun t ↦ fderiv ℝ z0 t 1 := funext fun t ↦ by
        exact ((hz0_an t trivial).differentiableAt.hasFDerivAt.hasDerivAt).deriv
      rw [heq]; exact hfd
    exact Complex.continuous_im.comp (hzd.div hz0_an.continuous hz0_ne)
  have hzero_diff : ∀ κ₁ : ℝ,
      berryConnection1 haldaneLattice ex3UPlusFrame (haldaneLattice.kEquiv ![κ₁, 0]) -
        berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, 0]) =
          -θ0' κ₁ := fun κ₁ ↦ by
    have hmem_p : ∀ t : ℝ, haldaneLattice.kEquiv ![t, 0] ∈ ex3UPlus := fun t ↦ by
      rw [ex3UPlus_def, Set.mem_ofPred_eq, haldaneLattice.kEquiv.symm_apply_apply]; norm_num
    have hmem_m : ∀ t : ℝ, haldaneLattice.kEquiv ![t, 0] ∈ ex3UMinus := fun t ↦ by
      rw [ex3UMinus_def, Set.mem_ofPred_eq, haldaneLattice.kEquiv.symm_apply_apply]; norm_num
    have hplus_diff : ∀ t : ℝ, DifferentiableAt ℝ ex3UPlusFrame (haldaneLattice.kEquiv ![t, 0]) :=
      fun t ↦ (ex3UPlusFrame_analytic _ (hmem_p t)).differentiableAt
    have hminus_diff : ∀ t : ℝ,
        DifferentiableAt ℝ ex3UMinusFrame (haldaneLattice.kEquiv ![t, 0]) :=
      fun t ↦ (ex3UMinusFrame_analytic _ (hmem_m t)).differentiableAt
    have hminus_norm : ∀ t : ℝ,
        star (ex3UMinusFrame (haldaneLattice.kEquiv ![t, 0])) ⬝ᵥ
          ex3UMinusFrame (haldaneLattice.kEquiv ![t, 0]) = 1 := fun t ↦
      ((isBlochFrame_iff _ _ _).mp ex3UMinusFrame_isBlochFrame _ (hmem_m t)).2
    have hgauge : ∀ t : ℝ, ex3UPlusFrame (haldaneLattice.kEquiv ![t, 0]) =
        Complex.exp (Complex.I * (θ0 t : ℂ)) •
          ex3UMinusFrame (haldaneLattice.kEquiv ![t, 0]) := fun t ↦ by
      set k := haldaneLattice.kEquiv ![t, 0]
      have hk_plus : 0 < example3E k + example3D3 k := ex3_E_add_D3_pos_on_UPlus (hmem_p t)
      have hk_minus : 0 < example3E k - example3D3 k := ex3_E_sub_D3_pos_on_UMinus (hmem_m t)
      have hsq : example3E k ^ 2 = haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + example3D3 k ^ 2 := by
        exact example3E_sq k
      have hpm : (example3E k + example3D3 k) * (example3E k - example3D3 k) =
          haldaneD1 k ^ 2 + haldaneD2 k ^ 2 := by linarith
      have hnz : 0 < ‖z0 t‖ := norm_pos_iff.mpr (hz0_ne t)
      have hznorm : ‖z0 t‖ = Real.sqrt (haldaneD1 k ^ 2 + haldaneD2 k ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]
        have hre : (z0 t).re = haldaneD1 k := by
          simp only [z0, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero]
          rfl
        have him : (z0 t).im = haldaneD2 k := by
          simp only [z0, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, one_mul, zero_mul, zero_add]
          rfl
        rw [hre, him, sq, sq]
      have hexp_log : Complex.exp (Complex.I * (θ0 t : ℂ)) = z0 t / (‖z0 t‖ : ℂ) := by
        have hl := Complex.exp_log (hz0_ne t)
        have hsplit_log : Complex.log (z0 t) =
            ((Complex.log (z0 t)).re : ℂ) + Complex.I * (θ0 t : ℂ) := by
          apply Complex.ext <;> simp [θ0]
        have hl2 : Complex.exp ((Complex.log (z0 t)).re : ℂ) *
            Complex.exp (Complex.I * (θ0 t : ℂ)) = z0 t := by
          rw [← Complex.exp_add, ← hsplit_log, hl]
        have hre_exp : Complex.exp ((Complex.log (z0 t)).re : ℂ) = (‖z0 t‖ : ℂ) := by
          rw [Complex.log_re, ← Complex.ofReal_exp, Real.exp_log hnz]
        rw [hre_exp] at hl2
        calc Complex.exp (Complex.I * (θ0 t : ℂ))
            = ((‖z0 t‖ : ℂ) * Complex.exp (Complex.I * (θ0 t : ℂ))) / (‖z0 t‖ : ℂ) :=
              (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hnz.ne')).symm
          _ = z0 t / (‖z0 t‖ : ℂ) := by rw [hl2]
      have hw1 : Complex.exp (Complex.I * (θ0 t : ℂ)) *
            ((haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ)) =
          (Real.sqrt (haldaneD1 k ^ 2 + haldaneD2 k ^ 2) : ℂ) := by
        rw [hexp_log, div_mul_eq_mul_div]
        have hzz : z0 t * ((haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ)) =
            ((haldaneD1 k ^ 2 + haldaneD2 k ^ 2 : ℝ) : ℂ) := by
          change ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)) *
              ((haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ)) = _
          push_cast
          linear_combination -((haldaneD2 k : ℂ) ^ 2) * Complex.I_sq
        rw [hzz, hznorm]
        have hsq_d : (Real.sqrt (haldaneD1 k ^ 2 + haldaneD2 k ^ 2) : ℂ) ^ 2 =
            ((haldaneD1 k ^ 2 + haldaneD2 k ^ 2 : ℝ) : ℂ) := by
          norm_cast; exact Real.sq_sqrt (by positivity)
        have hpos_d : (Real.sqrt (haldaneD1 k ^ 2 + haldaneD2 k ^ 2) : ℂ) ≠ 0 := by
          rw [← hznorm]; exact Complex.ofReal_ne_zero.mpr hnz.ne'
        rw [← hsq_d, sq, mul_div_cancel_right₀ _ hpos_d]
      have hw2 : Complex.exp (Complex.I * (θ0 t : ℂ)) * (example3E k - example3D3 k : ℂ) =
          (Real.sqrt (example3E k - example3D3 k) / Real.sqrt (example3E k + example3D3 k) : ℂ) *
            ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)) := by
        have hz_eq : (haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ) = z0 t := rfl
        rw [hexp_log, hznorm, hz_eq]
        have hsd : Real.sqrt (haldaneD1 k ^ 2 + haldaneD2 k ^ 2) =
            Real.sqrt (example3E k + example3D3 k) * Real.sqrt (example3E k - example3D3 k) := by
          rw [← hpm, Real.sqrt_mul hk_plus.le]
        have hsq_m_c : (example3E k : ℂ) - (example3D3 k : ℂ) =
            (Real.sqrt (example3E k - example3D3 k) : ℂ) *
              (Real.sqrt (example3E k - example3D3 k) : ℂ) := by
          norm_cast; exact (Real.mul_self_sqrt hk_minus.le).symm
        have hpos_p : (Real.sqrt (example3E k + example3D3 k) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk_plus).ne'
        have hpos_m : (Real.sqrt (example3E k - example3D3 k) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk_minus).ne'
        rw [hsd]
        push_cast
        conv_lhs => rw [hsq_m_c]
        field_simp [hpos_p, hpos_m]
      exact ex3UPlusFrame_eq_smul_ex3UMinusFrame k hk_minus hk_plus _ hw1 hw2
    exact ex3_line_gauge_diff hplus_diff hminus_diff hminus_norm hθ0_der hgauge κ₁
  rw [intervalIntegral.integral_congr fun κ₁ _ ↦ hzero_diff κ₁, intervalIntegral.integral_neg]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hθ0_der t) (hθ0'_cont.intervalIntegrable (-1 / 2) (1 / 2))
  have hz_per : z0 (1 / 2) = z0 (-1 / 2) := by
    rw [hz0_eq, hz0_eq]
    congr 1
    have harg : Complex.I * ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) =
        Complex.I * ((2 * Real.pi * (-1 / 2 : ℝ) : ℝ) : ℂ) +
          (1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hθ_eq : θ0 (1 / 2) = θ0 (-1 / 2) := by dsimp only [θ0]; rw [hz_per]
  rw [hftc, hθ_eq, sub_self, neg_zero]

/-- Exact topological invariants of Example 3 (`sec:ntrivial`, `main.tex:2869`):
`firstChernNumber12 = 1` (in `(κ₁, κ₂)` coordinates), `firstChernNumberReal = -1` (since
`haldaneLattice.det = -√3/2 < 0`), and `firstChernNumber = -1`. -/
theorem example3_chern_eq :
    firstChernNumber12 example3Model = 1 ∧
      firstChernNumberReal example3Model = -1 ∧ firstChernNumber example3Model = -1 := by
  have hbot : (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(0 : ℝ),
      berryCurvature12 example3Model (haldaneLattice.kEquiv ![κ₁, κ₂])) =
      ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
        berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, -1 / 2]) -
          berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, 0]) :=
    haldane_strip_green (by norm_num) isOpen_ex3UMinus
      (fun κ₁ _ κ₂ h₂ ↦ by
        rw [ex3UMinus_def, Set.mem_ofPred_eq, haldaneLattice.kEquiv.symm_apply_apply]
        change (-5 / 8 : ℝ) < κ₂ ∧ κ₂ < 1 / 8
        exact ⟨by linarith [h₂.1], by linarith [h₂.2]⟩)
      ex3UMinusFrame_analytic ex3UMinusFrame_periodic ex3UMinusFrame_isBlochFrame
  have htop : (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (0 : ℝ)..(1 / 2),
      berryCurvature12 example3Model (haldaneLattice.kEquiv ![κ₁, κ₂])) =
      ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
        berryConnection1 haldaneLattice ex3UPlusFrame (haldaneLattice.kEquiv ![κ₁, 0]) -
          berryConnection1 haldaneLattice ex3UPlusFrame (haldaneLattice.kEquiv ![κ₁, 1 / 2]) :=
    haldane_strip_green (by norm_num) isOpen_ex3UPlus
      (fun κ₁ _ κ₂ h₂ ↦ by
        rw [ex3UPlus_def, Set.mem_ofPred_eq, haldaneLattice.kEquiv.symm_apply_apply]
        change (-1 / 8 : ℝ) < κ₂ ∧ κ₂ < 5 / 8
        exact ⟨by linarith [h₂.1], by linarith [h₂.2]⟩)
      ex3UPlusFrame_analytic ex3UPlusFrame_periodic ex3UPlusFrame_isBlochFrame
  have hcurv_cont : Continuous fun p : ℝ × ℝ ↦
      berryCurvature12 example3Model (haldaneLattice.kEquiv ![p.1, p.2]) := by
    have hP_cd : ContDiff ℝ 1 example3Model.projector :=
      (example3Model.projector_analyticOnNhd.contDiff (n := 1)).of_le le_rfl
    have h1 : Continuous (kappaDeriv1 haldaneLattice example3Model.projector) :=
      (hP_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h2 : Continuous (kappaDeriv2 haldaneLattice example3Model.projector) :=
      (hP_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hP : Continuous example3Model.projector := hP_cd.continuous
    have htr_eq : (fun k ↦ (example3Model.projector k *
        (kappaDeriv1 haldaneLattice example3Model.projector k *
          kappaDeriv2 haldaneLattice example3Model.projector k -
        kappaDeriv2 haldaneLattice example3Model.projector k *
          kappaDeriv1 haldaneLattice example3Model.projector k)).trace) =
        fun k ↦ ∑ i : Fin 2, ∑ j : Fin 2, example3Model.projector k i j *
          ((∑ l : Fin 2, kappaDeriv1 haldaneLattice example3Model.projector k j l *
            kappaDeriv2 haldaneLattice example3Model.projector k l i) -
            ∑ l : Fin 2, kappaDeriv2 haldaneLattice example3Model.projector k j l *
              kappaDeriv1 haldaneLattice example3Model.projector k l i) := by
      funext k; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply]
    have hbc_cont : Continuous (berryCurvature12 example3Model) := by
      rw [show berryCurvature12 example3Model = _ from funext (berryCurvature12_def example3Model)]
      exact Complex.continuous_re.comp (continuous_const.mul (by rw [htr_eq]; fun_prop))
    exact hbc_cont.comp (haldaneLattice.kEquiv.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i <;> [exact continuous_fst; exact continuous_snd]))
  have hint_bot_fn : IntervalIntegrable (fun κ₁ ↦ ∫ κ₂ in (-1 / 2 : ℝ)..(0 : ℝ),
      berryCurvature12 example3Model (haldaneLattice.kEquiv ![κ₁, κ₂]))
      volume (-1 / 2) (1 / 2) := by
    have hc : Continuous fun κ₁ ↦ ∫ κ₂ in (-1 / 2 : ℝ)..(0 : ℝ),
        berryCurvature12 example3Model (haldaneLattice.kEquiv ![κ₁, κ₂]) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcurv_cont _ _
    exact hc.intervalIntegrable _ _
  have hint_top_fn : IntervalIntegrable (fun κ₁ ↦ ∫ κ₂ in (0 : ℝ)..(1 / 2 : ℝ),
      berryCurvature12 example3Model (haldaneLattice.kEquiv ![κ₁, κ₂]))
      volume (-1 / 2) (1 / 2) := by
    have hc : Continuous fun κ₁ ↦ ∫ κ₂ in (0 : ℝ)..(1 / 2 : ℝ),
        berryCurvature12 example3Model (haldaneLattice.kEquiv ![κ₁, κ₂]) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcurv_cont _ _
    exact hc.intervalIntegrable _ _
  have hsplit : (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
        berryCurvature12 example3Model (haldaneLattice.kEquiv ![κ₁, κ₂])) =
      (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(0 : ℝ),
        berryCurvature12 example3Model (haldaneLattice.kEquiv ![κ₁, κ₂])) +
      ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (0 : ℝ)..(1 / 2 : ℝ),
        berryCurvature12 example3Model (haldaneLattice.kEquiv ![κ₁, κ₂]) := by
    rw [← intervalIntegral.integral_add hint_bot_fn hint_top_fn]
    refine intervalIntegral.integral_congr fun κ₁ _ ↦ ?_
    have hi1 : IntervalIntegrable (fun κ₂ ↦
        berryCurvature12 example3Model (haldaneLattice.kEquiv ![κ₁, κ₂])) volume (-1 / 2) 0 :=
      (hcurv_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun κ₂ ↦
        berryCurvature12 example3Model (haldaneLattice.kEquiv ![κ₁, κ₂])) volume 0 (1 / 2) :=
      (hcurv_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hA1_cont_minus : ∀ κ₂ ∈ ({(-1 / 2 : ℝ), (0 : ℝ)} : Set ℝ),
      Continuous fun κ₁ ↦
        berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, κ₂]) := by
    intro κ₂ hκ₂
    have hcd : ContDiffOn ℝ 2 ex3UMinusFrame ex3UMinus :=
      ex3UMinusFrame_analytic.contDiffOn (n := 2) isOpen_ex3UMinus.uniqueDiffOn
    have hA := (contDiffOn_berryConnection12_open (L := haldaneLattice) isOpen_ex3UMinus hcd).1
    refine continuous_iff_continuousAt.mpr fun κ₁ ↦ ?_
    have hmem : haldaneLattice.kEquiv ![κ₁, κ₂] ∈ ex3UMinus := by
      rw [ex3UMinus_def, Set.mem_ofPred_eq, haldaneLattice.kEquiv.symm_apply_apply]
      rcases hκ₂ with rfl | rfl <;> norm_num
    have hca := hA.continuousOn.continuousAt (isOpen_ex3UMinus.mem_nhds hmem)
    have hk_cont : Continuous fun t : ℝ ↦ haldaneLattice.kEquiv ![t, κ₂] :=
      haldaneLattice.kEquiv.continuous.comp (continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_id; exact continuous_const])
    exact ContinuousAt.comp (f := fun t ↦ haldaneLattice.kEquiv ![t, κ₂]) hca hk_cont.continuousAt
  have hA1_cont_minus_top : Continuous fun κ₁ ↦
      berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, 1 / 2]) := by
    have hper : ∀ κ₁ : ℝ,
        berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, 1 / 2]) =
          berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, -1 / 2]) := by
      intro κ₁
      have hshift : haldaneLattice.kEquiv ![κ₁, 1 / 2] =
          haldaneLattice.kEquiv ![κ₁, -1 / 2] + haldaneLattice.recVec ![0, 1] := by
        have h1 : (![κ₁, 1 / 2] : Fin 2 → ℝ) =
            ![κ₁, -1 / 2] + fun i : Fin 2 ↦ ((![0, 1] : Fin 2 → ℤ) i : ℝ) := by
          ext i; fin_cases i <;> norm_num
        rw [h1, map_add, haldaneLattice.kEquiv_int_eq_recVec]
      have hu1 := ex3UMinusFrame_periodic (haldaneLattice.kEquiv ![κ₁, -1 / 2]) ![0, 1]
      have hfd : fderiv ℝ ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, -1 / 2] +
          haldaneLattice.recVec ![0, 1]) haldaneLattice.b₁ =
          fderiv ℝ ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, -1 / 2]) haldaneLattice.b₁ :=
        ex3UMinusFrame_periodic.fderiv_apply haldaneLattice.b₁ _ ![0, 1]
      simp only [berryConnection1_def, kappaDeriv1_def]
      rw [hshift, hu1, hfd]
    rw [funext hper]
    exact hA1_cont_minus (-1 / 2) (Set.mem_insert _ _)
  have hA1_cont_plus : ∀ κ₂ ∈ ({(0 : ℝ), (1 / 2 : ℝ)} : Set ℝ),
      Continuous fun κ₁ ↦
        berryConnection1 haldaneLattice ex3UPlusFrame (haldaneLattice.kEquiv ![κ₁, κ₂]) := by
    intro κ₂ hκ₂
    have hcd : ContDiffOn ℝ 2 ex3UPlusFrame ex3UPlus :=
      ex3UPlusFrame_analytic.contDiffOn (n := 2) isOpen_ex3UPlus.uniqueDiffOn
    have hA := (contDiffOn_berryConnection12_open (L := haldaneLattice) isOpen_ex3UPlus hcd).1
    refine continuous_iff_continuousAt.mpr fun κ₁ ↦ ?_
    have hmem : haldaneLattice.kEquiv ![κ₁, κ₂] ∈ ex3UPlus := by
      rw [ex3UPlus_def, Set.mem_ofPred_eq, haldaneLattice.kEquiv.symm_apply_apply]
      rcases hκ₂ with rfl | rfl <;> norm_num
    have hca := hA.continuousOn.continuousAt (isOpen_ex3UPlus.mem_nhds hmem)
    have hk_cont : Continuous fun t : ℝ ↦ haldaneLattice.kEquiv ![t, κ₂] :=
      haldaneLattice.kEquiv.continuous.comp (continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_id; exact continuous_const])
    exact ContinuousAt.comp (f := fun t ↦ haldaneLattice.kEquiv ![t, κ₂]) hca hk_cont.continuousAt
  have hA1_m_bot_eq_top : ∀ κ₁ : ℝ,
      berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, -1 / 2]) =
        berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, 1 / 2]) := by
    intro κ₁
    have hshift : haldaneLattice.kEquiv ![κ₁, 1 / 2] =
        haldaneLattice.kEquiv ![κ₁, -1 / 2] + haldaneLattice.recVec ![0, 1] := by
      have h1 : (![κ₁, 1 / 2] : Fin 2 → ℝ) =
          ![κ₁, -1 / 2] + fun i : Fin 2 ↦ ((![0, 1] : Fin 2 → ℤ) i : ℝ) := by
        ext i; fin_cases i <;> norm_num
      rw [h1, map_add, haldaneLattice.kEquiv_int_eq_recVec]
    have hu1 := ex3UMinusFrame_periodic (haldaneLattice.kEquiv ![κ₁, -1 / 2]) ![0, 1]
    have hfd : fderiv ℝ ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, -1 / 2] +
        haldaneLattice.recVec ![0, 1]) haldaneLattice.b₁ =
        fderiv ℝ ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, -1 / 2]) haldaneLattice.b₁ :=
      ex3UMinusFrame_periodic.fderiv_apply haldaneLattice.b₁ _ ![0, 1]
    simp only [berryConnection1_def, kappaDeriv1_def]
    rw [hshift, hu1, hfd]
  have hi_m_bot : IntervalIntegrable (fun κ₁ ↦
      berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, -1 / 2]))
      volume (-1 / 2) (1 / 2) :=
    (hA1_cont_minus (-1 / 2) (by simp)).intervalIntegrable _ _
  have hi_m_zero : IntervalIntegrable (fun κ₁ ↦
      berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, 0]))
      volume (-1 / 2) (1 / 2) :=
    (hA1_cont_minus 0 (by simp)).intervalIntegrable _ _
  have hi_m_top : IntervalIntegrable (fun κ₁ ↦
      berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, 1 / 2]))
      volume (-1 / 2) (1 / 2) :=
    hA1_cont_minus_top.intervalIntegrable _ _
  have hi_p_zero : IntervalIntegrable (fun κ₁ ↦
      berryConnection1 haldaneLattice ex3UPlusFrame (haldaneLattice.kEquiv ![κ₁, 0]))
      volume (-1 / 2) (1 / 2) :=
    (hA1_cont_plus 0 (by simp)).intervalIntegrable _ _
  have hi_p_top : IntervalIntegrable (fun κ₁ ↦
      berryConnection1 haldaneLattice ex3UPlusFrame (haldaneLattice.kEquiv ![κ₁, 1 / 2]))
      volume (-1 / 2) (1 / 2) :=
    (hA1_cont_plus (1 / 2) (by simp)).intervalIntegrable _ _
  have hcomb : (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
        berryCurvature12 example3Model (haldaneLattice.kEquiv ![κ₁, κ₂])) =
      (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
        berryConnection1 haldaneLattice ex3UPlusFrame (haldaneLattice.kEquiv ![κ₁, 0]) -
          berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, 0])) +
      ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
        berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, 1 / 2]) -
          berryConnection1 haldaneLattice ex3UPlusFrame (haldaneLattice.kEquiv ![κ₁, 1 / 2]) := by
    rw [hsplit, hbot, htop]
    have hbot' : (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
        berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, -1 / 2]) -
          berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, 0])) =
        (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
          berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, 1 / 2])) -
        ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
          berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, 0]) := by
      rw [intervalIntegral.integral_sub hi_m_bot hi_m_zero]
      congr 1; exact intervalIntegral.integral_congr fun κ₁ _ ↦ hA1_m_bot_eq_top κ₁
    rw [hbot', intervalIntegral.integral_sub hi_p_zero hi_p_top,
      intervalIntegral.integral_sub hi_p_zero hi_m_zero,
      intervalIntegral.integral_sub hi_m_top hi_p_top]
    ring
  have hint_top : (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
      berryConnection1 haldaneLattice ex3UMinusFrame (haldaneLattice.kEquiv ![κ₁, 1 / 2]) -
        berryConnection1 haldaneLattice ex3UPlusFrame (haldaneLattice.kEquiv ![κ₁, 1 / 2])) =
      2 * Real.pi := by
    rw [intervalIntegral.integral_congr fun κ₁ _ ↦ ex3_top_diff κ₁]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hc12 : firstChernNumber12 example3Model = 1 := by
    rw [firstChernNumber12_def, hcomb, ex3_zero_integral, hint_top, zero_add]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp
  have hcre : firstChernNumberReal example3Model = -1 := by
    have hs := firstChernNumber12_eq_signed_firstChernNumberReal example3Model
    have hdet_neg : ¬ (0 < haldaneLattice.det) := by
      rw [haldaneLattice_det]; linarith [Real.sqrt_nonneg 3]
    rw [hc12] at hs
    simp only [hdet_neg, ↓reduceIte] at hs
    linarith
  have hC : firstChernNumber example3Model = -1 := by
    rw [firstChernNumber_def, hcre, show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, round_intCast]
  exact ⟨hc12, hcre, hC⟩

/-- Topological obstruction for Example 3 (`sec:ntrivial`, `thm:chern`): because
`firstChernNumber example3Model = -1 ≠ 0`, no global real-analytic $\Lambda^*$-periodic Bloch
frame exists for `example3Model`. -/
theorem example3_no_periodicAnalyticBlochFrame :
    ¬ ∃ u : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ, IsPeriodicAnalyticBlochFrame example3Model u := by
  rw [exists_periodicAnalyticBlochFrame_iff_firstChernNumber_eq_zero]
  rw [example3_chern_eq.2.2]
  norm_num

end Papers.arxiv_2502_08641
