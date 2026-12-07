module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borna Khodabandeh, Amirabbas Afzali,
   Amirhossein Afsharrad, Seyed Shahabeddin Mousavi, Sanjay Lall, Sajjad Amini, Seyed-Mohsen
   Moosavi-Dezfooli, "LORE: Lagrangian-Optimized Robust Embeddings for Visual Encoders",
   arXiv:2505.18884 (v2), https://arxiv.org/abs/2505.18884v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18884.ParametrizationGap

/-!
# Erratum Counterexamples and Duality Gap Witnesses for Appendix B

This module provides concrete counterexamples and joint non-vacuity witnesses for Appendix B
of LORE ("Lagrangian-Optimized Robust Embeddings for Visual Encoders",
`arXiv:2505.18884v2`). Using a 1D model on `EuclideanSpace ℝ (Fin 1)` (for the erratum
counterexamples and constant-$\lambda$ strict gap witness) and a non-singleton two-point model
on `EuclideanSpace ℝ (Fin 2)` (for `exists_parametrization_gap_witness`) where the reference
encoder satisfies $\phi_0(x) = 1 + 100|x_0| \in \mathcal{H}$, $m(x) = \|\phi_0(x)\|^2$,
$\rho = 99/100$, $\eta = 1/10$, and $\phi_0$ satisfies Slater's condition strictly everywhere:

1. **Appendix B approximation assumption (`erratum_approx_hypothesis_holds`)**: every element of
   $\mathrm{conv}(\mathcal{H})$ is approximated within $\eta = 1/10$ (a.e. and in $L^1$) by an
   element of $\mathcal{H}$.
2. **Failure of vanishing multiplier (`erratum_complementary_slackness_nonzero`)**: a dual
   multiplier $\tilde\lambda^* \ge 0$ attaining strong duality for the tightened program exists,
   and every such optimizer satisfies $\tilde\lambda^*(0) = 99 \ne 0$ and
   $\mathbb{E}[\tilde\lambda^*] > 0$.
3. **Failure of $d^* \ge \tilde p^*$ (`erratum_dual_lt_tildePrimal`)**:
   $d^* = 199/100 < 1189/100 = \tilde p^*$.
4. **Necessity of $-\eta\,\mathbb{E}[\tilde\lambda^*(x)]$
   (`erratum_robey_bound_missing_dual_norm`)**: dropping $-\eta\,\mathbb{E}[\tilde\lambda^*(x)]$
   fails even when $\|g^* - \tilde\phi\| < \eta$ a.e., while retaining it yields sharp equality.
5. **Joint non-vacuity of `parametrization_gap_repaired` and `parametrization_gap_finite_support`
   (`exists_parametrization_gap_witness`)** on `EuclideanSpace ℝ (Fin 2)` with
   $\mu = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_{e_1}$, and **strict gap for constant-$\lambda$
   (`constDualOptVal_strict_gap_witness`)**.

## Main declarations

* `Papers.arxiv_2505_18884.erratum_approx_hypothesis_holds`
* `Papers.arxiv_2505_18884.erratum_complementary_slackness_nonzero`
* `Papers.arxiv_2505_18884.erratum_dual_lt_tildePrimal`
* `Papers.arxiv_2505_18884.erratum_robey_bound_missing_dual_norm`
* `Papers.arxiv_2505_18884.exists_parametrization_gap_witness`
* `Papers.arxiv_2505_18884.constDualOptVal_strict_gap_witness`

## Source correspondence

* `sec/appendix.tex:309-342`: `erratum_approx_hypothesis_holds`,
  `erratum_complementary_slackness_nonzero`, `erratum_dual_lt_tildePrimal`,
  `erratum_robey_bound_missing_dual_norm`, `exists_parametrization_gap_witness`
* `sec/appendix.tex:353-391`: `constDualOptVal_strict_gap_witness`

## Formalization Notes

In `arXiv:2505.18884v2`, Appendix B (`sec/appendix.tex:309-342`) concludes $\tilde\lambda^* = 0$
a.e. from complementary slackness, drops $-\eta\,\mathbb{E}[\tilde\lambda^*(x)]$ when
lower-bounding $d^*$ by $\tilde p^*$, and omits $L_d$ in the proximity step. The theorems
`erratum_*` exhibit a concrete counterexample satisfying $\phi_0 \in \mathcal{H}$,
$m = \|\phi_0\|^2$, global strict Slater feasibility, and the $\eta$-approximation condition where
$\tilde\lambda^*(0) = 99$ and $d^* = 199/100 < 1189/100 = \tilde p^*$.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2505_18884

section WitnessHelpers

private abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

private def errPhi (a : ℝ) (x : E1) : ℝ := (1 + a) + 100 * (1 - a) * ‖x‖

private def errPhiZero (x : E1) : ℝ := 1 + 100 * ‖x‖

private def errDist (u c : ℝ) : ℝ := |u - c|

private abbrev errDelta : Set E1 := lInfBall 1 1

private abbrev errMu : Measure E1 := Measure.dirac 0

private def errMargin : E1 → ℝ := sqL2Margin errPhiZero

private def errH : Set (E1 → ℝ) :=
  errPhi '' Set.Icc (0 : ℝ) (4 / 5) ∪ {errPhi 1}

private lemma errPhi_zero (a : ℝ) : errPhi a 0 = 1 + a := by
  simp [errPhi]

private lemma errPhiZero_zero : errPhiZero 0 = 1 := by
  simp [errPhiZero]

private lemma errPhiZero_eq : errPhiZero = errPhi 0 := by
  ext x
  simp [errPhiZero, errPhi]

private lemma errPhiZero_mem_errH : errPhiZero ∈ errH := by
  rw [errPhiZero_eq]
  exact Or.inl ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩

private lemma errDist_nonneg (u v : ℝ) : 0 ≤ errDist u v :=
  abs_nonneg _

private lemma errDist_self (u : ℝ) : errDist u u = 0 := by
  simp [errDist]

private lemma errMargin_zero : errMargin 0 = 1 := by
  rw [errMargin, sqL2Margin_def, errPhiZero_zero]
  norm_num

private lemma errMargin_ge_one (x : E1) : 1 ≤ errMargin x := by
  rw [errMargin, sqL2Margin_def, errPhiZero, Real.norm_eq_abs]
  have h1 : 1 ≤ 1 + 100 * ‖x‖ := by linarith [norm_nonneg x]
  have h2 : 1 ≤ |1 + 100 * ‖x‖| := h1.trans (le_abs_self _)
  nlinarith

private lemma errPhi_global_slater (x : E1) :
    errDist (errPhiZero x) (errPhiZero x) < (99 / 100) * errMargin x - 1 / 10 := by
  have hm := errMargin_ge_one x
  rw [errDist_self]
  linarith

private lemma errH_subset : errH ⊆ errPhi '' Set.Icc (0 : ℝ) 1 := by
  rintro φ (⟨a, ⟨ha0, ha45⟩, rfl⟩ | h1)
  · exact ⟨a, ⟨ha0, ha45.trans (by norm_num)⟩, rfl⟩
  · rw [Set.mem_singleton_iff.mp h1]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

private lemma errPhi_convexHull : convexHull ℝ errH = errPhi '' Set.Icc (0 : ℝ) 1 := by
  refine subset_antisymm ((convexHull_min errH_subset) ?_) ?_
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
    refine ⟨a * u + b * v, ⟨?_, ?_⟩, ?_⟩
    · exact add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1)
    · calc a * u + b * v ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
        _ = 1 := by linarith
    · ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, errPhi]
      calc (1 + (a * u + b * v)) + 100 * (1 - (a * u + b * v)) * ‖x‖
          = (a + b) + (a * u + b * v) + 100 * ((a + b) - (a * u + b * v)) * ‖x‖ := by rw [hab]
        _ = a * ((1 + u) + 100 * (1 - u) * ‖x‖) + b * ((1 + v) + 100 * (1 - v) * ‖x‖) := by ring
  · rintro _ ⟨a, ha, rfl⟩
    rcases le_or_gt a (4 / 5) with hle | hgt
    · exact subset_convexHull ℝ errH (Or.inl ⟨a, ⟨ha.1, hle⟩, rfl⟩)
    · let t : ℝ := 5 * (a - 4 / 5)
      have ht0 : 0 ≤ t := by dsimp [t]; linarith
      have ht1 : t ≤ 1 := by dsimp [t]; linarith [ha.2]
      have hcomb : (1 - t) • errPhi (4 / 5) + t • errPhi 1 = errPhi a := by
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, errPhi, t]
        ring
      rw [← hcomb]
      exact (convex_convexHull ℝ errH)
        (subset_convexHull ℝ errH (Or.inl ⟨4 / 5, ⟨by norm_num, le_rfl⟩, rfl⟩))
        (subset_convexHull ℝ errH (Or.inr rfl)) (sub_nonneg.mpr ht1) ht0 (by ring)

private lemma errPhi_adv_pt_le_at_zero {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {δ : E1} (hδ : δ ∈ errDelta) :
    errDist (errPhi a (0 + δ)) (errPhiZero 0) ≤ 100 - 99 * a := by
  have hnorm1 : ‖δ‖ ≤ 1 := by
    simpa using norm_le_sqrt_mul_of_mem_lInfBall hδ zero_le_one
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have hnn : 0 ≤ a + 100 * (1 - a) * ‖δ‖ :=
    add_nonneg ha0 (mul_nonneg (mul_nonneg (by norm_num) h1a) (norm_nonneg δ))
  have hval : errDist (errPhi a (0 + δ)) (errPhiZero 0) = a + 100 * (1 - a) * ‖δ‖ := by
    have hdiff : errPhi a (0 + δ) - errPhiZero 0 = a + 100 * (1 - a) * ‖δ‖ := by
      rw [errPhi, errPhiZero_zero, zero_add]
      ring
    rw [errDist, hdiff, abs_of_nonneg hnn]
  rw [hval]
  have hmul : 100 * (1 - a) * ‖δ‖ ≤ 100 * (1 - a) * 1 :=
    mul_le_mul_of_nonneg_left hnorm1 (mul_nonneg (by norm_num) h1a)
  linarith

private lemma errPhi_bddAbove_at_zero {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    BddAbove ((fun δ : E1 ↦ errDist (errPhi a (0 + δ)) (errPhiZero 0)) '' errDelta) :=
  ⟨100 - 99 * a, fun _ ⟨_, hδ, h⟩ ↦ h ▸ errPhi_adv_pt_le_at_zero ha0 ha1 hδ⟩

private lemma errPhi_expectedAdvLoss {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    expectedAdvLoss errMu errDist errDelta (errPhi a) errPhiZero = 100 - 99 * a := by
  rw [expectedAdvLoss_def, integral_dirac, pointwiseAdvLoss_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ((lInfBall_nonempty 1 zero_le_one).image _) ?_
    rintro _ ⟨δ, hδ, rfl⟩
    exact errPhi_adv_pt_le_at_zero ha0 ha1 hδ
  · let δ₁ : E1 := EuclideanSpace.single 0 (1 : ℝ)
    have hδ₁ : δ₁ ∈ errDelta := mem_lInfBall_iff.mpr fun i ↦ by fin_cases i; simp [δ₁]
    have hnormδ₁ : ‖δ₁‖ = 1 := by simp [δ₁]
    have hle := le_csSup (errPhi_bddAbove_at_zero ha0 ha1) ⟨δ₁, hδ₁, rfl⟩
    have hval : errDist (errPhi a (0 + δ₁)) (errPhiZero 0) = 100 - 99 * a := by
      have hpos : 0 ≤ 100 - 99 * a := by linarith
      have hsub : errPhi a (0 + δ₁) - errPhiZero 0 = 100 - 99 * a := by
        rw [errPhi, errPhiZero_zero, zero_add, hnormδ₁]
        ring
      rw [errDist, hsub, abs_of_nonneg hpos]
    exact hval ▸ hle

private lemma errPhi_lagrangian {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (lam : E1 → ℝ) :
    lagrangian errMu errDist errDelta errPhiZero errMargin (99 / 100) (errPhi a) lam =
      (100 - 99 * a) + lam 0 * (a - 99 / 100) := by
  have h1 : pointwiseAdvLoss errDist errDelta (errPhi a) errPhiZero 0 = 100 - 99 * a := by
    have h := errPhi_expectedAdvLoss ha0 ha1
    rwa [expectedAdvLoss_def, integral_dirac] at h
  have hd0 : errDist (errPhi a 0) (errPhiZero 0) = a := by
    rw [errDist, errPhi_zero, errPhiZero_zero, add_sub_cancel_left, abs_of_nonneg ha0]
  rw [lagrangian_def, integral_dirac, h1, hd0, errMargin_zero]
  ring

private lemma errPhi_tildeLagrangian {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (lam : E1 → ℝ) :
    tildeLagrangian errMu errDist errDelta errPhiZero errMargin (99 / 100) (1 / 10)
        (errPhi a) lam =
      (100 - 99 * a) + lam 0 * (a - 89 / 100) := by
  have h1 : pointwiseAdvLoss errDist errDelta (errPhi a) errPhiZero 0 = 100 - 99 * a := by
    have h := errPhi_expectedAdvLoss ha0 ha1
    rwa [expectedAdvLoss_def, integral_dirac] at h
  have hd0 : errDist (errPhi a 0) (errPhiZero 0) = a := by
    rw [errDist, errPhi_zero, errPhiZero_zero, add_sub_cancel_left, abs_of_nonneg ha0]
  rw [tildeLagrangian_def, integral_dirac, h1, hd0, errMargin_zero]
  ring

private lemma errPhi_tildePrimalOptVal :
    tildePrimalOptVal errMu errDist errDelta errPhiZero errMargin (99 / 100) (1 / 10) errH =
      1189 / 100 := by
  have hgStar_mem : errPhi (89 / 100) ∈
      tightFidelityClass errMu errDist errPhiZero errMargin (99 / 100) (1 / 10) errH := by
    refine mem_tightFidelityClass_iff.mpr ⟨?_, ?_⟩
    · rw [errPhi_convexHull]; exact ⟨89 / 100, ⟨by norm_num, by norm_num⟩, rfl⟩
    · rw [ae_dirac_eq, eventually_pure, errDist, errPhi_zero, errPhiZero_zero, errMargin_zero]
      norm_num
  refine le_antisymm ?_ ?_
  · have hle := tildePrimalOptVal_le_of_mem (Δ := errDelta) errDist_nonneg hgStar_mem
    have heq := errPhi_expectedAdvLoss (by norm_num : (0 : ℝ) ≤ 89 / 100) (by norm_num)
    linarith
  · rw [tildePrimalOptVal_def]
    refine le_csInf ⟨expectedAdvLoss errMu errDist errDelta (errPhi (89 / 100)) errPhiZero,
        errPhi (89 / 100), hgStar_mem, rfl⟩ ?_
    rintro _ ⟨g, hg_mem, rfl⟩
    obtain ⟨hg_conv, hg_feas⟩ := mem_tightFidelityClass_iff.mp hg_mem
    rw [errPhi_convexHull] at hg_conv
    obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := hg_conv
    rw [ae_dirac_eq, eventually_pure] at hg_feas
    have ha_le : a ≤ 89 / 100 := by
      have h1 : errDist (errPhi a 0) (errPhiZero 0) ≤ (99 / 100) * errMargin 0 - 1 / 10 :=
        hg_feas
      rw [errDist, errPhi_zero, errPhiZero_zero, errMargin_zero, add_sub_cancel_left,
        abs_of_nonneg ha0] at h1
      linarith
    dsimp only
    rw [errPhi_expectedAdvLoss ha0 ha1]
    linarith

private lemma errPhi_primalOptVal :
    primalOptVal errMu errDist errDelta errPhiZero errMargin (99 / 100) errH = 104 / 5 := by
  have hmem :
      errPhi (4 / 5) ∈ fidelityClass errMu errDist errPhiZero errMargin (99 / 100) errH := by
    refine mem_fidelityClass_iff.mpr ⟨Or.inl ⟨4 / 5, ⟨by norm_num, le_rfl⟩, rfl⟩, ?_⟩
    rw [ae_dirac_eq, eventually_pure, errDist, errPhi_zero, errPhiZero_zero, errMargin_zero]
    norm_num
  refine le_antisymm ?_ ?_
  · have hle := primalOptVal_le_of_mem (Δ := errDelta) errDist_nonneg hmem
    have heq := errPhi_expectedAdvLoss (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num)
    linarith
  · rw [primalOptVal_def]
    refine le_csInf ⟨expectedAdvLoss errMu errDist errDelta (errPhi (4 / 5)) errPhiZero,
        errPhi (4 / 5), hmem, rfl⟩ ?_
    rintro _ ⟨φ, hφ_mem, rfl⟩
    obtain ⟨hφH, hφ_feas⟩ := mem_fidelityClass_iff.mp hφ_mem
    rw [ae_dirac_eq, eventually_pure] at hφ_feas
    rcases hφH with ⟨a, ⟨ha0, ha1⟩, rfl⟩ | h1
    · dsimp only
      rw [errPhi_expectedAdvLoss ha0 (ha1.trans (by norm_num))]
      linarith
    · rw [Set.mem_singleton_iff.mp h1] at hφ_feas
      exfalso
      rw [errDist, errPhi_zero, errPhiZero_zero, errMargin_zero] at hφ_feas
      norm_num at hφ_feas

private lemma errPhi_dualEval_le {lam : E1 → ℝ} (hlam : lam ∈ dualCone E1) :
    dualEval errMu errDist errDelta errPhiZero errMargin (99 / 100) errH lam ≤ 199 / 100 := by
  have hc : 0 ≤ lam 0 := mem_dualCone_iff.mp hlam 0
  have hbdd : BddBelow ((fun φ ↦
      lagrangian errMu errDist errDelta errPhiZero errMargin (99 / 100) φ lam) '' errH) := by
    refine ⟨min (100 - 99 / 100 * lam 0) (1 + 1 / 100 * lam 0), ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := errH_subset hφ
    dsimp only
    rw [errPhi_lagrangian ha0 ha1]
    rcases le_or_gt (lam 0) 99 with h99 | h99
    · exact (min_le_right _ _).trans (by nlinarith)
    · exact (min_le_left _ _).trans (by nlinarith)
  rw [dualEval_def]
  rcases le_or_gt (lam 0) 99 with h99 | h99
  · have h1 := csInf_le hbdd ⟨errPhi 1, Or.inr rfl, rfl⟩
    dsimp only at h1
    rw [errPhi_lagrangian zero_le_one le_rfl] at h1
    linarith
  · have h0 := csInf_le hbdd ⟨errPhi 0, Or.inl ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩, rfl⟩
    dsimp only at h0
    rw [errPhi_lagrangian le_rfl zero_le_one] at h0
    linarith

private lemma errPhi_dualOptVal :
    dualOptVal errMu errDist errDelta errPhiZero errMargin (99 / 100) errH (dualCone E1) =
      199 / 100 := by
  have hbdd_dual : BddAbove ((fun lam ↦
      dualEval errMu errDist errDelta errPhiZero errMargin (99 / 100) errH lam) ''
        dualCone E1) :=
    ⟨199 / 100, fun _ ⟨_, hlam, h⟩ ↦ h ▸ errPhi_dualEval_le hlam⟩
  refine le_antisymm ?_ ?_
  · rw [dualOptVal_def]
    exact csSup_le
      ⟨dualEval errMu errDist errDelta errPhiZero errMargin (99 / 100) errH 0,
        0, mem_dualCone_iff.mpr fun _ ↦ le_rfl, rfl⟩
      fun _ ⟨_, hlam, h⟩ ↦ h ▸ errPhi_dualEval_le hlam
  · let lam99 : E1 → ℝ := fun _ ↦ 99
    have hlam99 : lam99 ∈ dualCone E1 := mem_dualCone_iff.mpr fun _ ↦ by norm_num
    have heval99 : dualEval errMu errDist errDelta errPhiZero errMargin (99 / 100) errH lam99 =
        199 / 100 := by
      rw [dualEval_def]
      have h199 : lagrangian errMu errDist errDelta errPhiZero errMargin (99 / 100)
          (errPhi 1) lam99 = 199 / 100 := by
        rw [errPhi_lagrangian zero_le_one le_rfl]
        dsimp [lam99]; norm_num
      refine le_antisymm (csInf_le ⟨199 / 100, ?_⟩ ⟨errPhi 1, Or.inr rfl, h199⟩)
          (le_csInf ⟨lagrangian errMu errDist errDelta errPhiZero errMargin (99 / 100)
            (errPhi 1) lam99, errPhi 1, Or.inr rfl, rfl⟩ ?_)
      · rintro _ ⟨φ, hφ, rfl⟩
        obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := errH_subset hφ
        dsimp only
        rw [errPhi_lagrangian ha0 ha1]
        dsimp [lam99]; linarith
      · rintro _ ⟨φ, hφ, rfl⟩
        obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := errH_subset hφ
        dsimp only
        rw [errPhi_lagrangian ha0 ha1]
        dsimp [lam99]; linarith
    rw [dualOptVal_def, ← heval99]
    exact le_csSup hbdd_dual ⟨lam99, hlam99, rfl⟩

private lemma errPhi_tilde_bddBelow (lam : E1 → ℝ) :
    BddBelow ((fun g ↦ tildeLagrangian errMu errDist errDelta errPhiZero errMargin (99 / 100)
      (1 / 10) g lam) '' convexHull ℝ errH) := by
  refine ⟨min (100 - 89 / 100 * lam 0) (1 + 11 / 100 * lam 0), ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  rw [errPhi_convexHull] at hg
  obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := hg
  dsimp only
  rw [errPhi_tildeLagrangian ha0 ha1]
  rcases le_or_gt (lam 0) 99 with h99 | h99
  · exact (min_le_right _ _).trans (by nlinarith)
  · exact (min_le_left _ _).trans (by nlinarith)

private lemma errPhi_tildeInf_lam99 :
    sInf ((fun g ↦ tildeLagrangian errMu errDist errDelta errPhiZero errMargin (99 / 100)
      (1 / 10) g (fun _ ↦ 99)) '' convexHull ℝ errH) = 1189 / 100 := by
  have hval : ∀ g ∈ convexHull ℝ errH,
      tildeLagrangian errMu errDist errDelta errPhiZero errMargin (99 / 100) (1 / 10)
        g (fun _ ↦ 99) = 1189 / 100 := by
    intro g hg
    rw [errPhi_convexHull] at hg
    obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := hg
    rw [errPhi_tildeLagrangian ha0 ha1]
    ring
  have hmem0 : errPhi 0 ∈ convexHull ℝ errH :=
    subset_convexHull ℝ errH (Or.inl ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩)
  refine le_antisymm
    (csInf_le ⟨1189 / 100, by rintro _ ⟨g, hg, rfl⟩; exact (hval g hg).ge⟩
      ⟨errPhi 0, hmem0, hval (errPhi 0) hmem0⟩)
    (le_csInf ⟨1189 / 100, errPhi 0, hmem0, hval (errPhi 0) hmem0⟩
      (by rintro _ ⟨g, hg, rfl⟩; exact (hval g hg).ge))

private lemma errPhi_diff_lipschitz (a b : ℝ) (L : ℝ≥0) (hL : 100 * |a - b| ≤ (L : ℝ)) :
    LipschitzWith L (fun x : E1 ↦ errPhi a x - errPhi b x) := by
  intro x y
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  have hdiff : errPhi a x - errPhi b x - (errPhi a y - errPhi b y) =
      -100 * (a - b) * (‖x‖ - ‖y‖) := by
    dsimp [errPhi]; ring
  have hle : ‖errPhi a x - errPhi b x - (errPhi a y - errPhi b y)‖ ≤ (L : ℝ) * ‖x - y‖ := by
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_mul, show |(-100 : ℝ)| = 100 by norm_num, mul_assoc]
    calc 100 * (|a - b| * |‖x‖ - ‖y‖|)
        = (100 * |a - b|) * |‖x‖ - ‖y‖| := by ring
      _ ≤ (L : ℝ) * ‖x - y‖ :=
          mul_le_mul hL (abs_norm_sub_norm_le x y) (abs_nonneg _) L.coe_nonneg
  calc ENNReal.ofReal ‖errPhi a x - errPhi b x - (errPhi a y - errPhi b y)‖
      ≤ ENNReal.ofReal ((L : ℝ) * ‖x - y‖) := ENNReal.ofReal_le_ofReal hle
    _ = (L : ℝ≥0∞) * ENNReal.ofReal ‖x - y‖ := by
          rw [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end WitnessHelpers

/-! ### 5. Counterexamples and Joint Non-Vacuity Witnesses (Appendix B) -/
section AppendixBWitnesses

/-- Every $g \in \mathrm{conv}(\mathcal{H})$ in the 1D counterexample model has an
$\eta$-close member $\phi \in \mathcal{H}$ both $\mu$-a.e. and in $L^1(\mu)$, verifying the
Appendix B approximation hypothesis alongside $\phi_0 \in \mathcal{H}$ and global strict Slater
feasibility. -/
theorem erratum_approx_hypothesis_holds :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let φ₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 + 100 * ‖x‖
    let m : EuclideanSpace ℝ (Fin 1) → ℝ := sqL2Margin φ₀
    let d : ℝ → ℝ → ℝ := fun u c ↦ |u - c|
    let φParam : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun a x ↦ (1 + a) + 100 * (1 - a) * ‖x‖
    let H : Set (EuclideanSpace ℝ (Fin 1) → ℝ) :=
      φParam '' Set.Icc (0 : ℝ) (4 / 5) ∪ {φParam 1}
    φ₀ ∈ H ∧
      (∀ x, d (φ₀ x) (φ₀ x) < (99 / 100) * m x - 1 / 10) ∧
      ∀ g ∈ convexHull ℝ H, ∃ φ ∈ H,
        (∀ᵐ x ∂μ, ‖g x - φ x‖ ≤ 1 / 10) ∧ ∫ x, ‖g x - φ x‖ ∂μ ≤ 1 / 10 := by
  intro μ φ₀ m d φParam H
  refine ⟨errPhiZero_mem_errH, errPhi_global_slater, fun g hg ↦ ?_⟩
  have hg' : g ∈ errPhi '' Set.Icc (0 : ℝ) 1 := by
    change g ∈ convexHull ℝ errH at hg
    rwa [← errPhi_convexHull]
  obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := hg'
  rcases le_or_gt a (4 / 5) with hle | hgt
  · refine ⟨errPhi a, Or.inl ⟨a, ⟨ha0, hle⟩, rfl⟩, ?_, ?_⟩
    · simp [μ]
    · simp [μ]
  · rcases le_or_gt a (9 / 10) with hle9 | hgt9
    · refine ⟨errPhi (4 / 5), Or.inl ⟨4 / 5, ⟨by norm_num, le_rfl⟩, rfl⟩, ?_, ?_⟩
      · rw [ae_dirac_eq, eventually_pure, Real.norm_eq_abs, errPhi_zero, errPhi_zero,
          add_sub_add_left_eq_sub, abs_of_nonneg (by linarith)]
        linarith
      · rw [integral_dirac, Real.norm_eq_abs, errPhi_zero, errPhi_zero, add_sub_add_left_eq_sub,
          abs_of_nonneg (by linarith)]
        linarith
    · refine ⟨errPhi 1, Or.inr rfl, ?_, ?_⟩
      · rw [ae_dirac_eq, eventually_pure, Real.norm_eq_abs, errPhi_zero, errPhi_zero,
          add_sub_add_left_eq_sub, abs_of_nonpos (by linarith)]
        linarith
      · rw [integral_dirac, Real.norm_eq_abs, errPhi_zero, errPhi_zero, add_sub_add_left_eq_sub,
          abs_of_nonpos (by linarith)]
        linarith

/-- Erratum 2 counterexample part 1: in the convexified tightened program with
$\phi_0 \in \mathcal{H}$, $m = \|\phi_0\|^2$, and global strict Slater feasibility,
$g^* = \phi_{89/100}$ attains $\tilde{p}^* = 1189/100$, a nonnegative strong-duality multiplier
$\tilde\lambda \ge 0$ exists, and EVERY such optimizer satisfies $\tilde\lambda(0) = 99 \ne 0$
and $0 < \mathbb{E}[\tilde\lambda]$, refuting the claim $\tilde\lambda^*(x) = 0$ a.e. -/
theorem erratum_complementary_slackness_nonzero :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let d : ℝ → ℝ → ℝ := fun u c ↦ |u - c|
    let Δ : Set (EuclideanSpace ℝ (Fin 1)) := lInfBall 1 1
    let φ₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 + 100 * ‖x‖
    let m : EuclideanSpace ℝ (Fin 1) → ℝ := sqL2Margin φ₀
    let φParam : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun a x ↦ (1 + a) + 100 * (1 - a) * ‖x‖
    let H : Set (EuclideanSpace ℝ (Fin 1) → ℝ) :=
      φParam '' Set.Icc (0 : ℝ) (4 / 5) ∪ {φParam 1}
    let gStar : EuclideanSpace ℝ (Fin 1) → ℝ := φParam (89 / 100)
    φ₀ ∈ H ∧
      (∀ x, d (φ₀ x) (φ₀ x) < (99 / 100) * m x - 1 / 10) ∧
      gStar ∈ tightFidelityClass μ d φ₀ m (99 / 100) (1 / 10) H ∧
      expectedAdvLoss μ d Δ gStar φ₀ =
        tildePrimalOptVal μ d Δ φ₀ m (99 / 100) (1 / 10) H ∧
      (∃ lam_tilde : EuclideanSpace ℝ (Fin 1) → ℝ,
        (∀ x, 0 ≤ lam_tilde x) ∧
        tildePrimalOptVal μ d Δ φ₀ m (99 / 100) (1 / 10) H =
          sInf ((fun g ↦ tildeLagrangian μ d Δ φ₀ m (99 / 100) (1 / 10) g lam_tilde) ''
            convexHull ℝ H)) ∧
      (∀ lam_tilde : EuclideanSpace ℝ (Fin 1) → ℝ, (∀ x, 0 ≤ lam_tilde x) →
        tildePrimalOptVal μ d Δ φ₀ m (99 / 100) (1 / 10) H =
          sInf ((fun g ↦ tildeLagrangian μ d Δ φ₀ m (99 / 100) (1 / 10) g lam_tilde) ''
            convexHull ℝ H) →
        lam_tilde 0 = 99 ∧ lam_tilde 0 ≠ 0 ∧ 0 < ∫ x, lam_tilde x ∂μ) := by
  intro μ d Δ φ₀ m φParam H gStar
  have hgStar_mem : gStar ∈ tightFidelityClass μ d φ₀ m (99 / 100) (1 / 10) H := by
    refine mem_tightFidelityClass_iff.mpr ⟨?_, ?_⟩
    · change errPhi (89 / 100) ∈ convexHull ℝ errH
      rw [errPhi_convexHull]
      exact ⟨89 / 100, ⟨by norm_num, by norm_num⟩, rfl⟩
    · rw [ae_dirac_eq, eventually_pure]
      change errDist (errPhi (89 / 100) 0) (errPhiZero 0) ≤ (99 / 100) * errMargin 0 - 1 / 10
      rw [errDist, errPhi_zero, errPhiZero_zero, errMargin_zero]
      norm_num
  have hloss : expectedAdvLoss μ d Δ gStar φ₀ = 1189 / 100 := by
    have h := errPhi_expectedAdvLoss (by norm_num : (0 : ℝ) ≤ 89 / 100) (by norm_num)
    change expectedAdvLoss μ d Δ gStar φ₀ = 100 - 99 * (89 / 100) at h
    linarith
  have htilde : tildePrimalOptVal μ d Δ φ₀ m (99 / 100) (1 / 10) H = 1189 / 100 :=
    errPhi_tildePrimalOptVal
  have hex : ∃ lam_tilde : EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ x, 0 ≤ lam_tilde x) ∧
      tildePrimalOptVal μ d Δ φ₀ m (99 / 100) (1 / 10) H =
        sInf ((fun g ↦ tildeLagrangian μ d Δ φ₀ m (99 / 100) (1 / 10) g lam_tilde) ''
          convexHull ℝ H) :=
    ⟨fun _ ↦ 99, fun _ ↦ by norm_num, htilde.trans errPhi_tildeInf_lam99.symm⟩
  refine ⟨errPhiZero_mem_errH, errPhi_global_slater, hgStar_mem, by linarith, hex,
    fun lam_tilde _ hstrong ↦ ?_⟩
  have hbdd := errPhi_tilde_bddBelow lam_tilde
  have h0 : tildePrimalOptVal μ d Δ φ₀ m (99 / 100) (1 / 10) H ≤
      tildeLagrangian μ d Δ φ₀ m (99 / 100) (1 / 10) (errPhi 0) lam_tilde := by
    rw [hstrong]
    exact csInf_le hbdd
      ⟨errPhi 0, subset_convexHull ℝ errH (Or.inl ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩), rfl⟩
  have h1 : tildePrimalOptVal μ d Δ φ₀ m (99 / 100) (1 / 10) H ≤
      tildeLagrangian μ d Δ φ₀ m (99 / 100) (1 / 10) (errPhi 1) lam_tilde := by
    rw [hstrong]
    exact csInf_le hbdd ⟨errPhi 1, subset_convexHull ℝ errH (Or.inr rfl), rfl⟩
  rw [htilde] at h0 h1
  change 1189 / 100 ≤ tildeLagrangian errMu errDist errDelta errPhiZero errMargin (99 / 100)
    (1 / 10) (errPhi 0) lam_tilde at h0
  change 1189 / 100 ≤ tildeLagrangian errMu errDist errDelta errPhiZero errMargin (99 / 100)
    (1 / 10) (errPhi 1) lam_tilde at h1
  rw [errPhi_tildeLagrangian le_rfl zero_le_one] at h0
  rw [errPhi_tildeLagrangian zero_le_one le_rfl] at h1
  have h99 : lam_tilde 0 = 99 := by linarith
  have hint : ∫ x, lam_tilde x ∂μ = 99 := by rw [integral_dirac, h99]
  exact ⟨h99, by linarith, by linarith⟩

/-- Erratum 2 counterexample part 2: $d^* = 199/100 < 1189/100 = \tilde{p}^*$, directly
disproving the claim $d^* \ge \tilde{p}^*$ in Appendix B. -/
theorem erratum_dual_lt_tildePrimal :
    let φ₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 + 100 * ‖x‖
    let m : EuclideanSpace ℝ (Fin 1) → ℝ := sqL2Margin φ₀
    let φParam : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun a x ↦ (1 + a) + 100 * (1 - a) * ‖x‖
    let H : Set (EuclideanSpace ℝ (Fin 1) → ℝ) :=
      φParam '' Set.Icc (0 : ℝ) (4 / 5) ∪ {φParam 1}
    dualOptVal (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) (fun u c : ℝ ↦ |u - c|)
        (lInfBall 1 1) φ₀ m (99 / 100) H (dualCone _) = 199 / 100 ∧
      tildePrimalOptVal (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) (fun u c : ℝ ↦ |u - c|)
        (lInfBall 1 1) φ₀ m (99 / 100) (1 / 10) H = 1189 / 100 ∧
      dualOptVal (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) (fun u c : ℝ ↦ |u - c|)
        (lInfBall 1 1) φ₀ m (99 / 100) H (dualCone _) <
        tildePrimalOptVal (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) (fun u c : ℝ ↦ |u - c|)
          (lInfBall 1 1) φ₀ m (99 / 100) (1 / 10) H := by
  intro φ₀ m φParam H
  have hd : dualOptVal (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) (fun u c : ℝ ↦ |u - c|)
      (lInfBall 1 1) φ₀ m (99 / 100) H (dualCone _) = 199 / 100 :=
    errPhi_dualOptVal
  have ht : tildePrimalOptVal (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
      (fun u c : ℝ ↦ |u - c|) (lInfBall 1 1) φ₀ m (99 / 100) (1 / 10) H =
      1189 / 100 :=
    errPhi_tildePrimalOptVal
  exact ⟨hd, ht, by linarith⟩

/-- Erratum 2 counterexample part 3: the unpenalized lower bound
$d^* \ge p^* - L\sqrt{k}\varepsilon - \eta$ fails for $g^* = \phi_{89/100}$ and its feasible
approximator $\tilde\phi = \phi_{4/5} \in \mathcal{H}$ (satisfying $\|g^* - \tilde\phi\| < \eta$
a.e. and $L = 9$), whereas adding $-\eta\,\mathbb{E}[\tilde\lambda^*(x)]$ restores sharp
equality. -/
theorem erratum_robey_bound_missing_dual_norm :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let d : ℝ → ℝ → ℝ := fun u c ↦ |u - c|
    let Δ : Set (EuclideanSpace ℝ (Fin 1)) := lInfBall 1 1
    let φ₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 + 100 * ‖x‖
    let m : EuclideanSpace ℝ (Fin 1) → ℝ := sqL2Margin φ₀
    let φParam : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun a x ↦ (1 + a) + 100 * (1 - a) * ‖x‖
    let H : Set (EuclideanSpace ℝ (Fin 1) → ℝ) :=
      φParam '' Set.Icc (0 : ℝ) (4 / 5) ∪ {φParam 1}
    let gStar := φParam (89 / 100)
    let φ_tilde := φParam (4 / 5)
    let lam_tilde : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 99
    primalOptVal μ d Δ φ₀ m (99 / 100) H = 104 / 5 ∧
      φ_tilde ∈ fidelityClass μ d φ₀ m (99 / 100) H ∧
      LipschitzWith 9 (fun x ↦ gStar x - φ_tilde x) ∧
      (∀ᵐ x ∂μ, ‖gStar x - φ_tilde x‖ < 1 / 10) ∧
      dualOptVal μ d Δ φ₀ m (99 / 100) H (dualCone _) <
        primalOptVal μ d Δ φ₀ m (99 / 100) H - 9 * √(1 : ℝ) * 1 - 1 / 10 ∧
      tildePrimalOptVal μ d Δ φ₀ m (99 / 100) (1 / 10) H - (1 / 10) * ∫ x, lam_tilde x ∂μ =
        dualOptVal μ d Δ φ₀ m (99 / 100) H (dualCone _) := by
  intro μ d Δ φ₀ m φParam H gStar φ_tilde lam_tilde
  have hp : primalOptVal μ d Δ φ₀ m (99 / 100) H = 104 / 5 := errPhi_primalOptVal
  have hd : dualOptVal μ d Δ φ₀ m (99 / 100) H (dualCone _) = 199 / 100 := errPhi_dualOptVal
  have ht : tildePrimalOptVal μ d Δ φ₀ m (99 / 100) (1 / 10) H = 1189 / 100 :=
    errPhi_tildePrimalOptVal
  have hφ_feas : φ_tilde ∈ fidelityClass μ d φ₀ m (99 / 100) H := by
    refine mem_fidelityClass_iff.mpr ⟨Or.inl ⟨4 / 5, ⟨by norm_num, le_rfl⟩, rfl⟩, ?_⟩
    rw [ae_dirac_eq, eventually_pure]
    change errDist (errPhi (4 / 5) 0) (errPhiZero 0) ≤ (99 / 100) * errMargin 0
    rw [errDist, errPhi_zero, errPhiZero_zero, errMargin_zero]
    norm_num
  have hLip : LipschitzWith 9 (fun x ↦ gStar x - φ_tilde x) :=
    errPhi_diff_lipschitz (89 / 100) (4 / 5) 9 (by norm_num)
  have hae : ∀ᵐ x ∂μ, ‖gStar x - φ_tilde x‖ < 1 / 10 := by
    rw [ae_dirac_eq, eventually_pure, Real.norm_eq_abs]
    change |errPhi (89 / 100) 0 - errPhi (4 / 5) 0| < 1 / 10
    rw [errPhi_zero, errPhi_zero]
    norm_num
  have hlt : dualOptVal μ d Δ φ₀ m (99 / 100) H (dualCone _) <
      primalOptVal μ d Δ φ₀ m (99 / 100) H - 9 * √(1 : ℝ) * 1 - 1 / 10 := by
    rw [hd, hp, Real.sqrt_one]; norm_num
  have hsharp : tildePrimalOptVal μ d Δ φ₀ m (99 / 100) (1 / 10) H -
      (1 / 10) * ∫ x, lam_tilde x ∂μ = dualOptVal μ d Δ φ₀ m (99 / 100) H (dualCone _) := by
    rw [ht, hd, integral_dirac]; norm_num [lam_tilde]
  exact ⟨hp, hφ_feas, hLip, hae, hlt, hsharp⟩

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private def err2Phi (a : ℝ) (x : E2) : ℝ := (1 + a) + 100 * (1 - a) * |x 0|

private def err2PhiZero (x : E2) : ℝ := 1 + 100 * |x 0|

private abbrev err2Delta : Set E2 := lInfBall 2 1

private def err2X1 : E2 := EuclideanSpace.single 1 (1 : ℝ)

private lemma err2X1_ne_zero : (0 : E2) ≠ err2X1 := by
  intro h
  have h1 := congrArg (fun x : E2 ↦ x 1) h
  simp [err2X1] at h1

private lemma err2X1_apply_zero : err2X1 0 = 0 := by
  simp [err2X1]

private abbrev err2Mu : Measure E2 :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac err2X1

private def err2Margin : E2 → ℝ := sqL2Margin err2PhiZero

private def err2H : Set (E2 → ℝ) :=
  err2Phi '' Set.Icc (0 : ℝ) (4 / 5) ∪ {err2Phi 1}

private lemma err2Phi_at_zero (a : ℝ) : err2Phi a 0 = 1 + a := by
  simp [err2Phi]

private lemma err2Phi_at_x1 (a : ℝ) : err2Phi a err2X1 = 1 + a := by
  simp [err2Phi, err2X1_apply_zero]

private lemma err2PhiZero_at_zero : err2PhiZero 0 = 1 := by
  simp [err2PhiZero]

private lemma err2PhiZero_at_x1 : err2PhiZero err2X1 = 1 := by
  simp [err2PhiZero, err2X1_apply_zero]

private lemma err2PhiZero_eq : err2PhiZero = err2Phi 0 := by
  ext x
  simp [err2PhiZero, err2Phi]

private lemma err2PhiZero_mem_err2H : err2PhiZero ∈ err2H := by
  rw [err2PhiZero_eq]
  exact Or.inl ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩

private lemma err2Margin_at_zero : err2Margin 0 = 1 := by
  rw [err2Margin, sqL2Margin_def, err2PhiZero_at_zero]
  norm_num

private lemma err2Margin_at_x1 : err2Margin err2X1 = 1 := by
  rw [err2Margin, sqL2Margin_def, err2PhiZero_at_x1]
  norm_num

private lemma err2Margin_ge_one (x : E2) : 1 ≤ err2Margin x := by
  rw [err2Margin, sqL2Margin_def, err2PhiZero, Real.norm_eq_abs]
  have h1 : 1 ≤ 1 + 100 * |x 0| := by linarith [abs_nonneg (x 0)]
  have h2 : 1 ≤ |1 + 100 * (|x 0|)| := h1.trans (le_abs_self _)
  nlinarith

private lemma err2H_subset : err2H ⊆ err2Phi '' Set.Icc (0 : ℝ) 1 := by
  rintro φ (⟨a, ⟨ha0, ha45⟩, rfl⟩ | h1)
  · exact ⟨a, ⟨ha0, ha45.trans (by norm_num)⟩, rfl⟩
  · rw [Set.mem_singleton_iff.mp h1]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

private lemma err2Phi_convexHull : convexHull ℝ err2H = err2Phi '' Set.Icc (0 : ℝ) 1 := by
  refine subset_antisymm ((convexHull_min err2H_subset) ?_) ?_
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
    refine ⟨a * u + b * v, ⟨?_, ?_⟩, ?_⟩
    · exact add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1)
    · calc a * u + b * v ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
        _ = 1 := by linarith
    · ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, err2Phi]
      calc (1 + (a * u + b * v)) + 100 * (1 - (a * u + b * v)) * |x 0|
          = (a + b) + (a * u + b * v) + 100 * ((a + b) - (a * u + b * v)) * |x 0| := by rw [hab]
        _ = a * ((1 + u) + 100 * (1 - u) * |x 0|) +
              b * ((1 + v) + 100 * (1 - v) * |x 0|) := by ring
  · rintro _ ⟨a, ha, rfl⟩
    rcases le_or_gt a (4 / 5) with hle | hgt
    · exact subset_convexHull ℝ err2H (Or.inl ⟨a, ⟨ha.1, hle⟩, rfl⟩)
    · let t : ℝ := 5 * (a - 4 / 5)
      have ht0 : 0 ≤ t := by dsimp [t]; linarith
      have ht1 : t ≤ 1 := by dsimp [t]; linarith [ha.2]
      have hcomb : (1 - t) • err2Phi (4 / 5) + t • err2Phi 1 = err2Phi a := by
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, err2Phi, t]
        ring
      rw [← hcomb]
      exact (convex_convexHull ℝ err2H)
        (subset_convexHull ℝ err2H (Or.inl ⟨4 / 5, ⟨by norm_num, le_rfl⟩, rfl⟩))
        (subset_convexHull ℝ err2H (Or.inr rfl)) (sub_nonneg.mpr ht1) ht0 (by ring)

private lemma err2Mu_prob : IsProbabilityMeasure err2Mu := ⟨by
  simp only [err2Mu, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.inv_two_add_inv_two⟩

private lemma err2Mu_int (f : E2 → ℝ) : Integrable f err2Mu :=
  ((integrable_dirac eNorm_lt_top).smul_measure (by simp)).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure (by simp))

private lemma err2Mu_integral (f : E2 → ℝ) :
    ∫ x, f x ∂err2Mu = 2⁻¹ * f 0 + 2⁻¹ * f err2X1 := by
  have hfin : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by simp
  rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure hfin)
      ((integrable_dirac eNorm_lt_top).smul_measure hfin),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]

private lemma err2Mu_ae {P : E2 → Prop} : (∀ᵐ x ∂err2Mu, P x) ↔ P 0 ∧ P err2X1 := by
  have h2 : ((2⁻¹ : ℝ≥0∞) = 0) = False := eq_false (by simp)
  rw [ae_iff, add_apply, smul_apply, smul_apply, add_eq_zero, smul_eq_mul, smul_eq_mul,
    mul_eq_zero, mul_eq_zero, h2, false_or, false_or, ← ae_iff, ← ae_iff, ae_dirac_eq,
    ae_dirac_eq, eventually_pure, eventually_pure]

private lemma err2Phi_bddAbove {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (x : E2) :
    BddAbove ((fun δ : E2 ↦ errDist (err2Phi a (x + δ)) (err2PhiZero x)) '' err2Delta) := by
  refine ⟨(1 + a) + 100 * (1 - a) * (|x 0| + 1) + |err2PhiZero x|, ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩
  have hδ0 : |δ 0| ≤ 1 := (mem_lInfBall_iff.mp hδ) 0
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have habsx : |(x + δ) 0| ≤ |x 0| + 1 := by
    rw [PiLp.add_apply]
    exact (abs_add_le (x 0) (δ 0)).trans (add_le_add le_rfl hδ0)
  have hpos : 0 ≤ (1 + a) + 100 * (1 - a) * |(x + δ) 0| :=
    add_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) h1a) (abs_nonneg _))
  calc errDist (err2Phi a (x + δ)) (err2PhiZero x)
      ≤ |err2Phi a (x + δ)| + |err2PhiZero x| := abs_sub _ _
    _ = ((1 + a) + 100 * (1 - a) * |(x + δ) 0|) + |err2PhiZero x| := by
          rw [err2Phi, abs_of_nonneg hpos]
    _ ≤ (1 + a) + 100 * (1 - a) * (|x 0| + 1) + |err2PhiZero x| := by
          have hmul :=
            mul_le_mul_of_nonneg_left habsx (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) h1a)
          linarith

private lemma err2Phi_pt_loss {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {x : E2} (hx0 : x 0 = 0) :
    pointwiseAdvLoss errDist err2Delta (err2Phi a) err2PhiZero x = 100 - 99 * a := by
  rw [pointwiseAdvLoss_def]
  have hphi0 : err2PhiZero x = 1 := by simp [err2PhiZero, hx0]
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  refine le_antisymm ?_ ?_
  · refine csSup_le ((lInfBall_nonempty 2 zero_le_one).image _) ?_
    rintro _ ⟨δ, hδ, rfl⟩
    dsimp only
    have hδ0 : |δ 0| ≤ 1 := (mem_lInfBall_iff.mp hδ) 0
    have hxd : (x + δ) 0 = δ 0 := by simp [hx0]
    have hnn : 0 ≤ a + 100 * (1 - a) * |δ 0| :=
      add_nonneg ha0 (mul_nonneg (mul_nonneg (by norm_num) h1a) (abs_nonneg _))
    have hdiff : err2Phi a (x + δ) - err2PhiZero x = a + 100 * (1 - a) * |δ 0| := by
      rw [err2Phi, hxd, hphi0]
      ring
    rw [errDist, hdiff, abs_of_nonneg hnn]
    have hmul : 100 * (1 - a) * |δ 0| ≤ 100 * (1 - a) * 1 :=
      mul_le_mul_of_nonneg_left hδ0 (mul_nonneg (by norm_num) h1a)
    linarith
  · let δ₁ : E2 := EuclideanSpace.single 0 (1 : ℝ)
    have hδ₁ : δ₁ ∈ err2Delta := mem_lInfBall_iff.mpr fun i ↦ by fin_cases i <;> simp [δ₁]
    have hxd₁ : (x + δ₁) 0 = 1 := by simp [hx0, δ₁]
    have hle := le_csSup (err2Phi_bddAbove ha0 ha1 x) ⟨δ₁, hδ₁, rfl⟩
    have hval : errDist (err2Phi a (x + δ₁)) (err2PhiZero x) = 100 - 99 * a := by
      have hpos : 0 ≤ 100 - 99 * a := by linarith
      have hsub : err2Phi a (x + δ₁) - err2PhiZero x = 100 - 99 * a := by
        rw [err2Phi, hxd₁, hphi0]
        norm_num; ring
      rw [errDist, hsub, abs_of_nonneg hpos]
    exact hval ▸ hle

private lemma err2Phi_expectedAdvLoss {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    expectedAdvLoss err2Mu errDist err2Delta (err2Phi a) err2PhiZero = 100 - 99 * a := by
  rw [expectedAdvLoss_def, err2Mu_integral, err2Phi_pt_loss ha0 ha1 (by simp),
    err2Phi_pt_loss ha0 ha1 err2X1_apply_zero]
  ring

private lemma err2Phi_lagrangian {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (lam : E2 → ℝ) :
    lagrangian err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100) (err2Phi a) lam =
      (100 - 99 * a) + (2⁻¹ * lam 0 + 2⁻¹ * lam err2X1) * (a - 99 / 100) := by
  have hpt0 := err2Phi_pt_loss ha0 ha1 (x := 0) (by simp)
  have hpt1 := err2Phi_pt_loss ha0 ha1 err2X1_apply_zero
  have hd0 : errDist (err2Phi a 0) (err2PhiZero 0) = a := by
    rw [errDist, err2Phi_at_zero, err2PhiZero_at_zero, add_sub_cancel_left, abs_of_nonneg ha0]
  have hd1 : errDist (err2Phi a err2X1) (err2PhiZero err2X1) = a := by
    rw [errDist, err2Phi_at_x1, err2PhiZero_at_x1, add_sub_cancel_left, abs_of_nonneg ha0]
  rw [lagrangian_def, err2Mu_integral, hpt0, hpt1, hd0, hd1, err2Margin_at_zero, err2Margin_at_x1]
  ring

private lemma err2Phi_tildeLagrangian {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (lam : E2 → ℝ) :
    tildeLagrangian err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100) (1 / 10)
        (err2Phi a) lam =
      (100 - 99 * a) + (2⁻¹ * lam 0 + 2⁻¹ * lam err2X1) * (a - 89 / 100) := by
  have hpt0 := err2Phi_pt_loss ha0 ha1 (x := 0) (by simp)
  have hpt1 := err2Phi_pt_loss ha0 ha1 err2X1_apply_zero
  have hd0 : errDist (err2Phi a 0) (err2PhiZero 0) = a := by
    rw [errDist, err2Phi_at_zero, err2PhiZero_at_zero, add_sub_cancel_left, abs_of_nonneg ha0]
  have hd1 : errDist (err2Phi a err2X1) (err2PhiZero err2X1) = a := by
    rw [errDist, err2Phi_at_x1, err2PhiZero_at_x1, add_sub_cancel_left, abs_of_nonneg ha0]
  rw [tildeLagrangian_def, err2Mu_integral, hpt0, hpt1, hd0, hd1, err2Margin_at_zero,
    err2Margin_at_x1]
  ring

private lemma err2Phi_tildePrimalOptVal :
    tildePrimalOptVal err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100) (1 / 10) err2H =
      1189 / 100 := by
  have hgStar_mem : err2Phi (89 / 100) ∈
      tightFidelityClass err2Mu errDist err2PhiZero err2Margin (99 / 100) (1 / 10) err2H := by
    refine mem_tightFidelityClass_iff.mpr ⟨?_, ?_⟩
    · rw [err2Phi_convexHull]; exact ⟨89 / 100, ⟨by norm_num, by norm_num⟩, rfl⟩
    · rw [err2Mu_ae]
      constructor
      · rw [errDist, err2Phi_at_zero, err2PhiZero_at_zero, err2Margin_at_zero]; norm_num
      · rw [errDist, err2Phi_at_x1, err2PhiZero_at_x1, err2Margin_at_x1]; norm_num
  refine le_antisymm ?_ ?_
  · have hle := tildePrimalOptVal_le_of_mem (Δ := err2Delta) errDist_nonneg hgStar_mem
    have heq := err2Phi_expectedAdvLoss (by norm_num : (0 : ℝ) ≤ 89 / 100) (by norm_num)
    linarith
  · rw [tildePrimalOptVal_def]
    refine le_csInf ⟨expectedAdvLoss err2Mu errDist err2Delta (err2Phi (89 / 100)) err2PhiZero,
        err2Phi (89 / 100), hgStar_mem, rfl⟩ ?_
    rintro _ ⟨g, hg_mem, rfl⟩
    obtain ⟨hg_conv, hg_feas⟩ := mem_tightFidelityClass_iff.mp hg_mem
    rw [err2Phi_convexHull] at hg_conv
    obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := hg_conv
    rw [err2Mu_ae] at hg_feas
    have ha_le : a ≤ 89 / 100 := by
      have h1 := hg_feas.1
      rw [errDist, err2Phi_at_zero, err2PhiZero_at_zero, err2Margin_at_zero,
        add_sub_cancel_left, abs_of_nonneg ha0] at h1
      linarith
    dsimp only
    rw [err2Phi_expectedAdvLoss ha0 ha1]
    linarith

private lemma err2Phi_dualEval_le {lam : E2 → ℝ} (hlam : lam ∈ dualCone E2) :
    dualEval err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100) err2H lam ≤ 199 / 100 := by
  let c : ℝ := 2⁻¹ * lam 0 + 2⁻¹ * lam err2X1
  have hc : 0 ≤ c := by
    dsimp [c]
    linarith [mem_dualCone_iff.mp hlam 0, mem_dualCone_iff.mp hlam err2X1]
  have hbdd : BddBelow ((fun φ ↦
      lagrangian err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100) φ lam) '' err2H) := by
    refine ⟨min (100 - 99 / 100 * c) (1 + 1 / 100 * c), ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := err2H_subset hφ
    dsimp only
    rw [err2Phi_lagrangian ha0 ha1]
    change min (100 - 99 / 100 * c) (1 + 1 / 100 * c) ≤ (100 - 99 * a) + c * (a - 99 / 100)
    rcases le_or_gt c 99 with h99 | h99
    · exact (min_le_right _ _).trans (by nlinarith)
    · exact (min_le_left _ _).trans (by nlinarith)
  rw [dualEval_def]
  rcases le_or_gt c 99 with h99 | h99
  · have h1 := csInf_le hbdd ⟨err2Phi 1, Or.inr rfl, rfl⟩
    dsimp only at h1
    rw [err2Phi_lagrangian zero_le_one le_rfl] at h1
    linarith [show 2⁻¹ * lam 0 + 2⁻¹ * lam err2X1 ≤ 99 from h99]
  · have h0 := csInf_le hbdd ⟨err2Phi 0, Or.inl ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩, rfl⟩
    dsimp only at h0
    rw [err2Phi_lagrangian le_rfl zero_le_one] at h0
    linarith [show (99 : ℝ) < 2⁻¹ * lam 0 + 2⁻¹ * lam err2X1 from h99]

private lemma err2Phi_dualOptVal :
    dualOptVal err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100) err2H (dualCone E2) =
      199 / 100 := by
  have hbdd_dual : BddAbove ((fun lam ↦
      dualEval err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100) err2H lam) ''
        dualCone E2) :=
    ⟨199 / 100, fun _ ⟨_, hlam, h⟩ ↦ h ▸ err2Phi_dualEval_le hlam⟩
  refine le_antisymm ?_ ?_
  · rw [dualOptVal_def]
    exact csSup_le
      ⟨dualEval err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100) err2H 0,
        0, mem_dualCone_iff.mpr fun _ ↦ le_rfl, rfl⟩
      fun _ ⟨_, hlam, h⟩ ↦ h ▸ err2Phi_dualEval_le hlam
  · let lam99 : E2 → ℝ := fun _ ↦ 99
    have hlam99 : lam99 ∈ dualCone E2 := mem_dualCone_iff.mpr fun _ ↦ by norm_num
    have heval99 : dualEval err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100) err2H
        lam99 = 199 / 100 := by
      rw [dualEval_def]
      have h199 : lagrangian err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100)
          (err2Phi 1) lam99 = 199 / 100 := by
        rw [err2Phi_lagrangian zero_le_one le_rfl]
        dsimp [lam99]; norm_num
      refine le_antisymm (csInf_le ⟨199 / 100, ?_⟩ ⟨err2Phi 1, Or.inr rfl, h199⟩)
          (le_csInf ⟨lagrangian err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100)
            (err2Phi 1) lam99, err2Phi 1, Or.inr rfl, rfl⟩ ?_)
      · rintro _ ⟨φ, hφ, rfl⟩
        obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := err2H_subset hφ
        dsimp only
        rw [err2Phi_lagrangian ha0 ha1]
        dsimp [lam99]; linarith
      · rintro _ ⟨φ, hφ, rfl⟩
        obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := err2H_subset hφ
        dsimp only
        rw [err2Phi_lagrangian ha0 ha1]
        dsimp [lam99]; linarith
    rw [dualOptVal_def, ← heval99]
    exact le_csSup hbdd_dual ⟨lam99, hlam99, rfl⟩

private lemma err2Phi_tildeInf_lam99 :
    sInf ((fun g ↦ tildeLagrangian err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100)
      (1 / 10) g (fun _ ↦ 99)) '' convexHull ℝ err2H) = 1189 / 100 := by
  have hval : ∀ g ∈ convexHull ℝ err2H,
      tildeLagrangian err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100) (1 / 10)
        g (fun _ ↦ 99) = 1189 / 100 := by
    intro g hg
    rw [err2Phi_convexHull] at hg
    obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := hg
    rw [err2Phi_tildeLagrangian ha0 ha1]
    ring
  have hmem0 : err2Phi 0 ∈ convexHull ℝ err2H :=
    subset_convexHull ℝ err2H (Or.inl ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩)
  refine le_antisymm
    (csInf_le ⟨1189 / 100, by rintro _ ⟨g, hg, rfl⟩; exact (hval g hg).ge⟩
      ⟨err2Phi 0, hmem0, hval (err2Phi 0) hmem0⟩)
    (le_csInf ⟨1189 / 100, err2Phi 0, hmem0, hval (err2Phi 0) hmem0⟩
      (by rintro _ ⟨g, hg, rfl⟩; exact (hval g hg).ge))

private lemma err2Phi_diff_lipschitz (a b : ℝ) (L : ℝ≥0) (hL : 100 * |a - b| ≤ (L : ℝ)) :
    LipschitzWith L (fun x : E2 ↦ err2Phi a x - err2Phi b x) := by
  intro x y
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  have hdiff : err2Phi a x - err2Phi b x - (err2Phi a y - err2Phi b y) =
      -100 * (a - b) * (|x 0| - |y 0|) := by
    dsimp [err2Phi]; ring
  have hcoord : |(|x 0|) - (|y 0|)| ≤ ‖x - y‖ :=
    (abs_abs_sub_abs_le_abs_sub (x 0) (y 0)).trans
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0)
  have hle : ‖err2Phi a x - err2Phi b x - (err2Phi a y - err2Phi b y)‖ ≤ (L : ℝ) * ‖x - y‖ := by
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_mul, show |(-100 : ℝ)| = 100 by norm_num, mul_assoc]
    calc 100 * (|a - b| * |(|x 0|) - (|y 0|)|)
        = (100 * |a - b|) * |(|x 0|) - (|y 0|)| := by ring
      _ ≤ (L : ℝ) * ‖x - y‖ :=
          mul_le_mul hL hcoord (abs_nonneg _) L.coe_nonneg
  calc ENNReal.ofReal ‖err2Phi a x - err2Phi b x - (err2Phi a y - err2Phi b y)‖
      ≤ ENNReal.ofReal ((L : ℝ) * ‖x - y‖) := ENNReal.ofReal_le_ofReal hle
    _ = (L : ℝ≥0∞) * ENNReal.ofReal ‖x - y‖ := by
          rw [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with a non-singleton two-point
probability measure $\mu = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_{e_1}$, $\phi_0 \in \mathcal{H}$,
$m = \|\phi_0\|^2$, global strict Slater feasibility with uniform slack $s_{\min} = 89/100 > 0$,
positive dual optimal value $d^* = 199/100$, and all hypotheses of both
`parametrization_gap_repaired` and `parametrization_gap_finite_support` simultaneously
satisfied. -/
theorem exists_parametrization_gap_witness :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2)))
      (d : ℝ → ℝ → ℝ)
      (Δ : Set (EuclideanSpace ℝ (Fin 2)))
      (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (m : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ρ η s_min : ℝ)
      (H : Set (EuclideanSpace ℝ (Fin 2) → ℝ))
      (Lambda : Set (EuclideanSpace ℝ (Fin 2) → ℝ))
      (lam_tilde : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gStar φ_tilde : EuclideanSpace ℝ (Fin 2) → ℝ)
      (L : ℝ≥0),
      (∃ x₀ x₁ : EuclideanSpace ℝ (Fin 2), x₀ ≠ x₁ ∧
        μ = (2⁻¹ : ℝ≥0∞) • Measure.dirac x₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁) ∧
      (∃ S : Finset (EuclideanSpace ℝ (Fin 2)), μ (S : Set _)ᶜ = 0) ∧
      IsProbabilityMeasure μ ∧
      IsFirstArgLipschitz d 1 ∧
      (∀ u v, 0 ≤ d u v) ∧
      (∀ c, ConvexOn ℝ Set.univ (fun u ↦ d u c)) ∧
      Δ.Nonempty ∧ Δ ⊆ lInfBall 2 1 ∧
      H.Nonempty ∧
      φ₀ ∈ H ∧
      m = sqL2Margin φ₀ ∧
      (∀ x, d (φ₀ x) (φ₀ x) < ρ * m x - η) ∧
      0 < s_min ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), 0 < μ.real {x} →
        d (φ₀ x) (φ₀ x) + s_min ≤ ρ * m x - η) ∧
      lam_tilde ∈ Lambda ∧
      BddAbove ((fun lam ↦ dualEval μ d Δ φ₀ m ρ H lam) '' Lambda) ∧
      BddBelow ((fun g ↦ tildeLagrangian μ d Δ φ₀ m ρ η g lam_tilde) '' convexHull ℝ H) ∧
      tildePrimalOptVal μ d Δ φ₀ m ρ η H ≤
        sInf ((fun g ↦ tildeLagrangian μ d Δ φ₀ m ρ η g lam_tilde) '' convexHull ℝ H) ∧
      gStar ∈ tightFidelityClass μ d φ₀ m ρ η H ∧
      (∀ g ∈ tightFidelityClass μ d φ₀ m ρ η H,
        expectedAdvLoss μ d Δ gStar φ₀ ≤ expectedAdvLoss μ d Δ g φ₀) ∧
      φ_tilde ∈ H ∧
      LipschitzWith L (fun x ↦ gStar x - φ_tilde x) ∧
      (∀ᵐ x ∂μ, 1 * ‖gStar x - φ_tilde x‖ ≤ η) ∧
      (∀ᵐ x ∂μ, BddAbove ((fun δ ↦ d (gStar (x + δ)) (φ₀ x)) '' Δ)) ∧
      (∀ᵐ x ∂μ, BddAbove ((fun δ ↦ d (φ_tilde (x + δ)) (φ₀ x)) '' Δ)) ∧
      Integrable (fun x ↦ pointwiseAdvLoss d Δ gStar φ₀ x) μ ∧
      Integrable (fun x ↦ pointwiseAdvLoss d Δ φ_tilde φ₀ x) μ ∧
      Integrable (fun x ↦ ‖gStar x - φ_tilde x‖) μ ∧
      Integrable lam_tilde μ ∧
      (∀ g ∈ convexHull ℝ H, Integrable (fun x ↦ pointwiseAdvLoss d Δ g φ₀ x +
        lam_tilde x * (d (g x) (φ₀ x) - ρ * m x)) μ) ∧
      0 < dualOptVal μ d Δ φ₀ m ρ H Lambda ∧
      primalOptVal μ d Δ φ₀ m ρ H -
          1 * (√(2 : ℝ) * (L : ℝ) * 1 + ∫ x, ‖gStar x - φ_tilde x‖ ∂μ) -
          η * ∫ x, lam_tilde x ∂μ ≤
        dualOptVal μ d Δ φ₀ m ρ H Lambda ∧
      primalOptVal μ d Δ φ₀ m ρ H -
          1 * (√(2 : ℝ) * (L : ℝ) * 1 + ∫ x, ‖gStar x - φ_tilde x‖ ∂μ) -
          η * ((expectedAdvLoss μ d Δ φ₀ φ₀ -
            tildePrimalOptVal μ d Δ φ₀ m ρ η H) / s_min) ≤
        dualOptVal μ d Δ φ₀ m ρ H (dualCone (EuclideanSpace ℝ (Fin 2))) := by
  let _ := err2Mu_prob
  let lam99 : E2 → ℝ := fun _ ↦ 99
  let gStar : E2 → ℝ := err2Phi (89 / 100)
  let φ_tilde : E2 → ℝ := err2Phi (4 / 5)
  have hfin : ∃ S : Finset E2, err2Mu (S : Set E2)ᶜ = 0 := by
    refine ⟨({0, err2X1} : Finset E2), ?_⟩
    simp only [err2Mu, add_apply, smul_apply, smul_eq_mul, Finset.coe_insert,
      Finset.coe_singleton]
    have h0 : (Measure.dirac (0 : E2)) ({0, err2X1} : Set E2)ᶜ = 0 := by
      rw [Measure.dirac_apply' _ (by measurability)]
      simp
    have h1 : (Measure.dirac err2X1) ({0, err2X1} : Set E2)ᶜ = 0 := by
      rw [Measure.dirac_apply' _ (by measurability)]
      simp
    rw [h0, h1]
    simp
  have hd_lip : IsFirstArgLipschitz errDist 1 := by
    rw [isFirstArgLipschitz_iff]
    intro u₁ u₂ c
    rw [errDist, errDist]
    have h := (isFirstArgLipschitz_iff.mp (isFirstArgLipschitz_norm_dist (Y := ℝ))) u₁ u₂ c
    simpa [Real.norm_eq_abs] using h
  have hd_conv : ∀ c : ℝ, ConvexOn ℝ Set.univ (fun u : ℝ ↦ errDist u c) := by
    intro c
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hsub : (a • u + b • v) - c = a * (u - c) + b * (v - c) := by
      calc (a • u + b • v) - c = (a * u + b * v) - (a + b) * c := by
            rw [smul_eq_mul, smul_eq_mul, hab, one_mul]
        _ = a * (u - c) + b * (v - c) := by ring
    dsimp only [errDist]
    rw [hsub, smul_eq_mul, smul_eq_mul]
    calc |a * (u - c) + b * (v - c)|
        ≤ |a * (u - c)| + |b * (v - c)| := abs_add_le _ _
      _ = a * |u - c| + b * |v - c| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hH_ne : err2H.Nonempty := ⟨err2PhiZero, err2PhiZero_mem_err2H⟩
  have hfeas : (fidelityClass err2Mu errDist err2PhiZero err2Margin (99 / 100) err2H).Nonempty := by
    refine ⟨φ_tilde, mem_fidelityClass_iff.mpr ⟨Or.inl ⟨4 / 5, ⟨by norm_num, le_rfl⟩, rfl⟩, ?_⟩⟩
    rw [err2Mu_ae]
    dsimp only [φ_tilde]
    exact ⟨by rw [errDist, err2Phi_at_zero, err2PhiZero_at_zero, err2Margin_at_zero]; norm_num,
      by rw [errDist, err2Phi_at_x1, err2PhiZero_at_x1, err2Margin_at_x1]; norm_num⟩
  have hbddConv : ∀ g ∈ convexHull ℝ err2H, ∀ x,
      BddAbove ((fun δ ↦ errDist (g (x + δ)) (err2PhiZero x)) '' err2Delta) := by
    intro g hg x
    rw [err2Phi_convexHull] at hg
    obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := hg
    exact err2Phi_bddAbove ha0 ha1 x
  have hSlater : ∀ x : E2, errDist (err2PhiZero x) (err2PhiZero x) <
      (99 / 100) * err2Margin x - 1 / 10 := by
    intro x
    rw [errDist_self]
    linarith [err2Margin_ge_one x]
  have hSlack : ∀ x : E2, 0 < err2Mu.real {x} →
      errDist (err2PhiZero x) (err2PhiZero x) + 89 / 100 ≤ (99 / 100) * err2Margin x - 1 / 10 := by
    intro x _
    rw [errDist_self]
    linarith [err2Margin_ge_one x]
  have hlam99 : lam99 ∈ dualCone E2 := mem_dualCone_iff.mpr fun _ ↦ by norm_num
  have hbddDual : BddAbove ((fun lam ↦
      dualEval err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100) err2H lam) ''
        dualCone E2) :=
    ⟨199 / 100, fun _ ⟨_, hlam, h⟩ ↦ h ▸ err2Phi_dualEval_le hlam⟩
  have hbddTilde : BddBelow ((fun g ↦ tildeLagrangian err2Mu errDist err2Delta err2PhiZero
      err2Margin (99 / 100) (1 / 10) g lam99) '' convexHull ℝ err2H) := by
    refine ⟨1189 / 100, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    rw [err2Phi_convexHull] at hg
    obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := hg
    dsimp only
    rw [err2Phi_tildeLagrangian ha0 ha1]
    dsimp [lam99]
    linarith
  have htildeStrong : tildePrimalOptVal err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100)
        (1 / 10) err2H ≤
      sInf ((fun g ↦ tildeLagrangian err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100)
        (1 / 10) g lam99) '' convexHull ℝ err2H) := by
    rw [err2Phi_tildePrimalOptVal, err2Phi_tildeInf_lam99]
  have hgMem : gStar ∈
      tightFidelityClass err2Mu errDist err2PhiZero err2Margin (99 / 100) (1 / 10) err2H := by
    refine mem_tightFidelityClass_iff.mpr ⟨?_, ?_⟩
    · rw [err2Phi_convexHull]; exact ⟨89 / 100, ⟨by norm_num, by norm_num⟩, rfl⟩
    · rw [err2Mu_ae]
      dsimp only [gStar]
      exact ⟨by rw [errDist, err2Phi_at_zero, err2PhiZero_at_zero, err2Margin_at_zero]; norm_num,
        by rw [errDist, err2Phi_at_x1, err2PhiZero_at_x1, err2Margin_at_x1]; norm_num⟩
  have hgMin : ∀ g ∈
      tightFidelityClass err2Mu errDist err2PhiZero err2Margin (99 / 100) (1 / 10) err2H,
      expectedAdvLoss err2Mu errDist err2Delta gStar err2PhiZero ≤
        expectedAdvLoss err2Mu errDist err2Delta g err2PhiZero := by
    intro g hg
    have h1 := err2Phi_expectedAdvLoss (by norm_num : (0 : ℝ) ≤ 89 / 100) (by norm_num)
    have h2 := err2Phi_tildePrimalOptVal
    have h3 := tildePrimalOptVal_le_of_mem (Δ := err2Delta) errDist_nonneg hg
    linarith
  have hφMem : φ_tilde ∈ err2H := Or.inl ⟨4 / 5, ⟨by norm_num, le_rfl⟩, rfl⟩
  have hLip : LipschitzWith 9 (fun x ↦ gStar x - φ_tilde x) :=
    err2Phi_diff_lipschitz (89 / 100) (4 / 5) 9 (by norm_num)
  have hApprox : ∀ᵐ x ∂err2Mu, 1 * ‖gStar x - φ_tilde x‖ ≤ 1 / 10 := by
    rw [err2Mu_ae]
    dsimp only [gStar, φ_tilde]
    constructor
    · rw [Real.norm_eq_abs, err2Phi_at_zero, err2Phi_at_zero]; norm_num
    · rw [Real.norm_eq_abs, err2Phi_at_x1, err2Phi_at_x1]; norm_num
  have hbddG : ∀ᵐ x ∂err2Mu, BddAbove ((fun δ ↦ errDist (gStar (x + δ)) (err2PhiZero x)) ''
      err2Delta) := by
    rw [err2Mu_ae]
    exact ⟨err2Phi_bddAbove (by norm_num) (by norm_num) 0,
      err2Phi_bddAbove (by norm_num) (by norm_num) err2X1⟩
  have hbddPhi : ∀ᵐ x ∂err2Mu, BddAbove ((fun δ ↦ errDist (φ_tilde (x + δ)) (err2PhiZero x)) ''
      err2Delta) := by
    rw [err2Mu_ae]
    exact ⟨err2Phi_bddAbove (by norm_num) (by norm_num) 0,
      err2Phi_bddAbove (by norm_num) (by norm_num) err2X1⟩
  have hbound : primalOptVal err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100) err2H -
        1 * (√(2 : ℝ) * (9 : ℝ≥0) * 1 + ∫ x, ‖gStar x - φ_tilde x‖ ∂err2Mu) -
        (1 / 10) * ∫ x, lam99 x ∂err2Mu ≤
      dualOptVal err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100) err2H
        (dualCone E2) := by
    have hraw := parametrization_gap_repaired hd_lip zero_le_one errDist_nonneg
      (lInfBall_nonempty 2 zero_le_one) Subset.rfl zero_le_one hH_ne hlam99 hbddDual hbddTilde
      htildeStrong hgMem hgMin hφMem hLip hApprox hbddG hbddPhi (err2Mu_int _) (err2Mu_int _)
      (err2Mu_int _) (err2Mu_int _) (fun _ _ ↦ err2Mu_int _)
    simpa only [Nat.cast_ofNat] using hraw
  have hbound_fin : primalOptVal err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100) err2H -
        1 * (√(2 : ℝ) * (9 : ℝ≥0) * 1 + ∫ x, ‖gStar x - φ_tilde x‖ ∂err2Mu) -
        (1 / 10) * ((expectedAdvLoss err2Mu errDist err2Delta err2PhiZero err2PhiZero -
          tildePrimalOptVal err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100) (1 / 10)
            err2H) / (89 / 100)) ≤
      dualOptVal err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100) err2H
        (dualCone E2) := by
    have hraw := parametrization_gap_finite_support hfin hd_lip zero_le_one errDist_nonneg hd_conv
      (lInfBall_nonempty 2 zero_le_one) Subset.rfl zero_le_one (by norm_num) hH_ne hfeas hbddConv
      (subset_convexHull ℝ err2H err2PhiZero_mem_err2H) (by norm_num : (0 : ℝ) < 89 / 100) hSlack
      hgMem hgMin hφMem hLip hApprox
    simpa only [Nat.cast_ofNat] using hraw
  have hdual_pos :
      0 < dualOptVal err2Mu errDist err2Delta err2PhiZero err2Margin (99 / 100) err2H
        (dualCone E2) := by
    rw [err2Phi_dualOptVal]; norm_num
  exact ⟨err2Mu, errDist, err2Delta, err2PhiZero, err2Margin, 99 / 100, 1 / 10, 89 / 100, err2H,
    dualCone E2, lam99, gStar, φ_tilde, 9, ⟨0, err2X1, err2X1_ne_zero, rfl⟩, hfin, err2Mu_prob,
    hd_lip, errDist_nonneg, hd_conv, lInfBall_nonempty 2 zero_le_one, Subset.rfl, hH_ne,
    err2PhiZero_mem_err2H, rfl, hSlater, by norm_num, hSlack, hlam99, hbddDual, hbddTilde,
    htildeStrong, hgMem, hgMin, hφMem, hLip, hApprox, hbddG, hbddPhi, err2Mu_int _, err2Mu_int _,
    err2Mu_int _, err2Mu_int _, fun _ _ ↦ err2Mu_int _, hdual_pos, hbound, hbound_fin⟩

/-- Concrete witness showing the constant-$\lambda$ weak minimax inequality
`constDualOptVal_le_avgPrimalOptVal` can be strict on a finite nonconvex class `H` containing
$\phi_0$ with $m = \|\phi_0\|^2$:
`⨆ ω ∈ Ici 0, ⨅ φ ∈ H, L(φ, ω) < ⨅ φ ∈ H_avg, l_adv(φ)` in `EReal`. -/
theorem constDualOptVal_strict_gap_witness :
    ∃ (d : ℝ → ℝ → ℝ)
      (Δ : Set (EuclideanSpace ℝ (Fin 1)))
      (φ₀ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (m : EuclideanSpace ℝ (Fin 1) → ℝ)
      (ρ : ℝ)
      (H : Set (EuclideanSpace ℝ (Fin 1) → ℝ)),
      let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
      φ₀ ∈ H ∧ m = sqL2Margin φ₀ ∧
      (⨆ ω ∈ Set.Ici (0 : ℝ), ⨅ φ ∈ H, (constLagrangian μ d Δ φ₀ m ρ φ ω : EReal)) <
        ⨅ φ ∈ avgFidelityClass μ d φ₀ m ρ H, (expectedAdvLoss μ d Δ φ φ₀ : EReal) := by
  let φ₁ : E1 → ℝ := errPhi (4 / 5)
  let φ₂ : E1 → ℝ := errPhi 1
  let H : Set (E1 → ℝ) := {errPhiZero, φ₁, φ₂}
  have hloss0 : expectedAdvLoss errMu errDist errDelta errPhiZero errPhiZero = 100 := by
    have h := errPhi_expectedAdvLoss le_rfl zero_le_one
    rw [← errPhiZero_eq] at h
    linarith
  have hloss1 : expectedAdvLoss errMu errDist errDelta φ₁ errPhiZero = 104 / 5 := by
    have h := errPhi_expectedAdvLoss (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num)
    linarith
  have hloss2 : expectedAdvLoss errMu errDist errDelta φ₂ errPhiZero = 1 := by
    have h := errPhi_expectedAdvLoss zero_le_one le_rfl
    linarith
  have hlhs : (⨆ ω ∈ Set.Ici (0 : ℝ), ⨅ φ ∈ H,
      (constLagrangian errMu errDist errDelta errPhiZero errMargin (99 / 100) φ ω : EReal)) ≤
        ((199 / 100 : ℝ) : EReal) := by
    refine iSup₂_le fun ω hω ↦ ?_
    have hc0 : constLagrangian errMu errDist errDelta errPhiZero errMargin (99 / 100)
        errPhiZero ω = 100 - (99 / 100) * ω := by
      rw [constLagrangian_def, hloss0, integral_dirac, integral_dirac, errDist_self,
        errMargin_zero]
      ring
    have hc2 : constLagrangian errMu errDist errDelta errPhiZero errMargin (99 / 100)
        φ₂ ω = 1 + (1 / 100) * ω := by
      rw [constLagrangian_def, hloss2, integral_dirac, integral_dirac, errMargin_zero]
      change 1 + ω * (errDist (errPhi 1 0) (errPhiZero 0) - 99 / 100 * 1) = 1 + 1 / 100 * ω
      rw [errDist, errPhi_zero, errPhiZero_zero]
      norm_num; ring
    rcases le_or_gt ω 99 with hle | hgt
    · refine iInf₂_le_of_le φ₂ (Or.inr (Or.inr rfl)) (EReal.coe_le_coe_iff.mpr ?_)
      rw [hc2]; linarith
    · refine iInf₂_le_of_le errPhiZero (Or.inl rfl) (EReal.coe_le_coe_iff.mpr ?_)
      rw [hc0]; linarith
  have hrhs : ((104 / 5 : ℝ) : EReal) ≤
      ⨅ φ ∈ avgFidelityClass errMu errDist errPhiZero errMargin (99 / 100) H,
        (expectedAdvLoss errMu errDist errDelta φ errPhiZero : EReal) := by
    refine le_iInf₂ fun φ hφ_mem ↦ EReal.coe_le_coe_iff.mpr ?_
    obtain ⟨hφH, hφavg⟩ := mem_avgFidelityClass_iff.mp hφ_mem
    rcases Set.mem_insert_iff.mp hφH with rfl | hφ'
    · rw [hloss0]; norm_num
    · rcases Set.mem_insert_iff.mp hφ' with rfl | hφ''
      · rw [hloss1]
      · rw [Set.mem_singleton_iff.mp hφ''] at hφavg
        exfalso
        rw [integral_dirac, integral_dirac, errMargin_zero] at hφavg
        change errDist (errPhi 1 0) (errPhiZero 0) ≤ 99 / 100 * 1 at hφavg
        rw [errDist, errPhi_zero, errPhiZero_zero] at hφavg
        norm_num at hφavg
  exact ⟨errDist, errDelta, errPhiZero, errMargin, 99 / 100, H, Or.inl rfl, rfl,
    hlhs.trans_lt (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hrhs)⟩

end AppendixBWitnesses

end Papers.arxiv_2505_18884
