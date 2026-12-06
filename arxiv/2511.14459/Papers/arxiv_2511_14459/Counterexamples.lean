module

/- Source paper attribution (adapted work):
Alberto Domínguez Corella and Vladimir M. Veliov, "Hölder Regularity in Bang-Bang Type Affine
Optimal Control Problems", arXiv:2511.14459v1 (2025-11-18; LNCS 13127, 2022, pp. 306-313,
DOI: 10.1007/978-3-030-97549-4_35), https://arxiv.org/abs/2511.14459v1.
Copyright © 2022–2025 Alberto Domínguez Corella and Vladimir M. Veliov.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2511_14459.Example

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Counterexamples Demonstrating Necessity of Switching-Function Continuity (`arXiv:2511.14459`)

Assumption 1 (`Sozopol_rev1.tex`, lines 190–202) only requires coefficients $B(t, x)$ and $s(t, x)$
to be measurable and bounded in $t$, without requiring continuity in $t$. In Lemma 2 (line 416),
Lemma 1, Lemma 3, and Theorem 2.1, continuity of the
reference switching function $\hat\sigma$ on $[0, T]$ is mathematically necessary.

This module formalizes two explicit counterexamples showing that **without**
`ContinuousOn σHat (Icc 0 P.T)`:

1. **`discontinuousProblem`** ($T = 2$, $U = [0, 1]$, $\alpha = 0$,
   $\beta(t) = t$ on $[0, 1]$ and $\beta(t) = t - 1$ on $(1, 2]$):
   satisfies Assumption 1, $0 \in \Phi(0, 0, 0)$, Assumption 3 with $\nu = 1$, and Assumption 2
   with $\nu = 1$, yet **violates** the conclusions of Lemma 2, Lemma 3, and Theorem 2.1
   (`holder_subregularity_of_l1_bound`).
2. **`flatJumpProblem`** ($T = 2$, $U = [0, 1]$, $\alpha = 0$,
   $\beta(t) = t$ on $[0, 1]$ and $\beta(t) = (t - 1)^2$ on $(1, 2]$):
   satisfies Assumption 1, $0 \in \Phi(0, 0, 0)$, and Assumption 3 with $\nu = 1$, yet **violates**
   the growth conclusion of Lemma 1 (`exists_pos_integral_switching_ge_l1_rpow`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_14459

namespace Counterexamples

open Example

/-- Discontinuous switching coefficient $\beta(t) = t$ for $t \le 1$ and $t - 1$ for $t > 1$. -/
@[nolint defsWithUnderscore]
def discontinuousBeta (t : ℝ) : ℝ :=
  if t ≤ 1 then t else t - 1

theorem discontinuousBeta_def (t : ℝ) :
    discontinuousBeta t = if t ≤ 1 then t else t - 1 := by
  unfold discontinuousBeta; rfl

/-- Affine optimal control problem on $[0, 2]$ with `discontinuousBeta` and $\alpha = 0$. -/
@[nolint defsWithUnderscore]
def discontinuousProblem : AffineControlProblem 1 1 :=
  section4Problem 2 two_pos (fun _ ↦ 0) discontinuousBeta

theorem discontinuousProblem_def :
    discontinuousProblem = section4Problem 2 two_pos (fun _ ↦ 0) discontinuousBeta := by
  unfold discontinuousProblem; rfl

private lemma discontinuousBeta_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    0 ≤ discontinuousBeta t := by
  dsimp only [discontinuousBeta]
  split_ifs with h
  · exact ht.1
  · linarith

private lemma discontinuousBeta_pos_Ioc {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 2) :
    0 < discontinuousBeta t := by
  dsimp only [discontinuousBeta]
  split_ifs with h
  · exact ht.1
  · linarith

private lemma discontinuousBeta_le_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    discontinuousBeta t ≤ 1 := by
  dsimp only [discontinuousBeta]
  split_ifs with h
  · exact h
  · linarith [ht.2]

private lemma measurable_discontinuousBeta : Measurable discontinuousBeta :=
  Measurable.ite measurableSet_Iic measurable_id (measurable_id.sub measurable_const)

private lemma section4Problem_zeroAlpha_satisfiesAssumption1 {β : ℝ → ℝ}
    (hβ_meas : Measurable β) (hβ_bnd : ∀ t ∈ Icc (0 : ℝ) 2, |β t| ≤ 1) :
    (section4Problem 2 two_pos (fun _ ↦ 0) β).SatisfiesAssumption1 := by
  refine ⟨isPolytope_unitControlSet, nonempty_unitControlSet, 0, le_rfl, 1, zero_le_one, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact aestronglyMeasurable_const
  · intro _; exact aestronglyMeasurable_const
  · intro _; exact aestronglyMeasurable_const
  · intro _
    exact (e1Iso.symm.continuous.measurable.comp hβ_meas).aestronglyMeasurable
  · intro t ht
    refine ⟨by simp [section4Problem], by simp [section4Problem], by simp [section4Problem], ?_⟩
    change ‖toE1 (β t)‖ ≤ 1
    rw [norm_toE1]
    exact hβ_bnd t ht
  · intro _ _
    exact ⟨differentiable_const _, differentiable_const _,
      differentiable_const _, differentiable_const _⟩
  · exact differentiable_const _
  · intro _ _ x₁ x₂
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [section4Problem]
    · simp [section4Problem]
    · simp [section4Problem]
    · simp [section4Problem]
    · change ‖fderiv ℝ (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) x₁ -
          fderiv ℝ (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) x₂‖ ≤ 0 * ‖x₁ - x₂‖
      simp
    · change ‖fderiv ℝ (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x₁ -
          fderiv ℝ (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x₂‖ ≤
        0 * ‖x₁ - x₂‖
      simp
    · change ‖gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) x₁ -
          gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) x₂‖ ≤ 0 * ‖x₁ - x₂‖
      simp [gradient_fun_const']
    · change ‖fderiv ℝ (fun _ ↦ toE1 (β _)) x₁ - fderiv ℝ (fun _ ↦ toE1 (β _)) x₂‖ ≤
          0 * ‖x₁ - x₂‖
      simp
  · intro _ _
    simp [section4Problem, AffineControlProblem.gradL_def, gradient_fun_const']

theorem discontinuousProblem_satisfiesAssumption1 :
    discontinuousProblem.SatisfiesAssumption1 :=
  section4Problem_zeroAlpha_satisfiesAssumption1 measurable_discontinuousBeta
    fun t ht ↦ by
      rw [abs_of_nonneg (discontinuousBeta_nonneg ht)]
      exact discontinuousBeta_le_one ht

theorem discontinuousProblem_switchingZeroSet :
    discontinuousProblem.switchingZeroSet (discontinuousProblem.switchingFunOfPair 0 0) = {0} :=
  section4_switchingZeroSet_of_pos_on_Ioc two_pos (fun _ ↦ 0) discontinuousBeta
    (by simp [discontinuousBeta]) fun _ ht ↦ discontinuousBeta_pos_Ioc ht

/-- Reference switching function for `discontinuousProblem` at `(0, 0)`. -/
@[nolint defsWithUnderscore]
abbrev discontinuousSigmaHat : ℝ → EuclideanSpace ℝ (Fin 1) :=
  discontinuousProblem.switchingFunOfPair 0 0

/-- Reference control `uHat = 0` for `discontinuousProblem`. -/
@[nolint defsWithUnderscore]
abbrev discontinuousUHat :
    AdmissibleControl discontinuousProblem.T discontinuousProblem.U
      (discontinuousProblem.switchingZeroSet discontinuousSigmaHat) :=
  AdmissibleControl.const discontinuousProblem.T
    (discontinuousProblem.switchingZeroSet discontinuousSigmaHat)
    (v := (0 : EuclideanSpace ℝ (Fin 1)))
    (by simp [discontinuousProblem, section4Problem, unitControlSet])

theorem discontinuousProblem_zero_mem_optimalityMap :
    (0 : ResidualSpace discontinuousProblem.T 1 1) ∈
      discontinuousProblem.optimalityMap ⟨0, 0, discontinuousUHat⟩ := by
  exact section4_zero_mem_optimalityMap two_pos (fun _ ↦ 0) discontinuousBeta
    (differentiableAt_const _) (by simp) fun _ ht ↦ discontinuousBeta_nonneg ht

private lemma discontinuousUHat_rep_ae :
    discontinuousUHat.rep =ᵐ[volume.restrict (Icc (0 : ℝ) 2)] 0 := by
  have h : discontinuousUHat.rep =ᵐ[volume.restrict (Icc (0 : ℝ) discontinuousProblem.T)] 0 :=
    AdmissibleControl.rep_mkOfFun_ae (T := discontinuousProblem.T)
      (U := discontinuousProblem.U)
      (Z := discontinuousProblem.switchingZeroSet discontinuousSigmaHat)
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) aestronglyMeasurable_const
      (Eventually.of_forall fun _ ↦ by simp [discontinuousProblem, section4Problem, unitControlSet])
  exact h

theorem discontinuousProblem_satisfiesAssumption3 :
    discontinuousProblem.SatisfiesAssumption3 discontinuousSigmaHat 1 := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩
  intro s hs e he hs0 t ht hts
  have hs_mem : s ∈ discontinuousProblem.switchingZeroSet discontinuousSigmaHat := ⟨hs, e, he, hs0⟩
  rw [discontinuousProblem_switchingZeroSet, mem_singleton_iff] at hs_mem
  subst hs_mem
  have ht_le_1 : t ≤ 1 := by
    rw [sub_zero, abs_of_nonneg ht.1] at hts
    exact hts
  have hβt : discontinuousBeta t = t := by simp [discontinuousBeta, ht_le_1]
  rw [show discontinuousProblem.U = unitControlSet from rfl, polytopeEdgeDirs_unitControlSet,
    mem_insert_iff, mem_singleton_iff] at he
  simp only [discontinuousSigmaHat, discontinuousProblem, section4Problem_switchingFun]
  rcases he with rfl | rfl
  · change 1 * |t - 0| ^ (1 : ℝ) ≤ |⟪toE1 (0 + discontinuousBeta t), toE1 1⟫|
    rw [zero_add, hβt, inner_toE1, mul_one, sub_zero, Real.rpow_one, one_mul]
  · change 1 * |t - 0| ^ (1 : ℝ) ≤ |⟪toE1 (0 + discontinuousBeta t), toE1 (-1)⟫|
    rw [zero_add, hβt, inner_toE1, mul_neg, mul_one, abs_neg, sub_zero, Real.rpow_one, one_mul]

private lemma interval_bathtub_lower {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc a b)))
    (hg_bnd : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ g t ∧ g t ≤ 1) :
    (1 / 2 : ℝ) * (∫ t in Ioc a b, g t) ^ 2 ≤ ∫ t in Ioc a b, (t - a) * g t := by
  set I : ℝ := ∫ t in Ioc a b, g t
  have hg_int : IntegrableOn g (Ioc a b) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' hg_meas
      (hg_bnd.mono fun _ ht ↦ by rw [Real.norm_of_nonneg ht.1]; exact ht.2)
  have hI_nn : 0 ≤ I := integral_nonneg_of_ae (hg_bnd.mono fun _ ht ↦ ht.1)
  have hI_le : I ≤ b - a := by
    calc I ≤ ∫ _ in Ioc a b, (1 : ℝ) :=
          integral_mono_ae hg_int (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            (hg_bnd.mono fun _ ht ↦ ht.2)
      _ = b - a := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_one]
  have htg_int : IntegrableOn (fun t ↦ (t - a) * g t) (Ioc a b) := by
    have hmeas : AEStronglyMeasurable (fun t ↦ (t - a) * g t) (volume.restrict (Ioc a b)) :=
      (continuous_id.sub continuous_const).aestronglyMeasurable.mul hg_meas
    refine (integrableOn_const (C := b - a) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hg_bnd] with t ht hgt
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.1.le), abs_of_nonneg hgt.1]
    have hta_le : t - a ≤ b - a := by linarith [ht.2]
    exact (mul_le_mul hta_le hgt.2 hgt.1 (sub_nonneg.mpr hab)).trans_eq (mul_one _)
  have hlin_int : IntegrableOn (fun t ↦ (t - a - I) * g t) (Ioc a b) := by
    have heq : (fun t ↦ (t - a - I) * g t) = fun t ↦ (t - a) * g t - I * g t := by
      ext t; ring
    rw [heq]
    exact htg_int.sub (hg_int.const_mul I)
  let φ : ℝ → ℝ := (Ioc a (a + I)).indicator (fun t ↦ t - a - I)
  have hφ_int : IntegrableOn φ (Ioc a b) := by
    have hmeas : AEStronglyMeasurable φ (volume.restrict (Ioc a b)) :=
      ((continuous_id.sub continuous_const).sub continuous_const).aestronglyMeasurable.indicator
        measurableSet_Ioc
    refine (integrableOn_const (C := I) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
    filter_upwards with t
    dsimp only [φ]
    by_cases ht : t ∈ Ioc a (a + I)
    · rw [indicator_of_mem ht, Real.norm_eq_abs, abs_of_nonpos (by linarith [ht.2])]
      linarith [ht.1]
    · rw [indicator_of_notMem ht, norm_zero]; exact hI_nn
  have hpt : ∀ᵐ t ∂volume.restrict (Ioc a b), φ t ≤ (t - a - I) * g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hg_bnd] with t ht hgt
    dsimp only [φ]
    by_cases hmem : t ∈ Ioc a (a + I)
    · rw [indicator_of_mem hmem]
      have hnonpos : t - a - I ≤ 0 := by linarith [hmem.2]
      nlinarith [hgt.2]
    · rw [indicator_of_notMem hmem]
      have hgt_aI : a + I < t := by
        by_contra hle
        exact hmem ⟨ht.1, not_lt.mp hle⟩
      exact mul_nonneg (by linarith) hgt.1
  have hint_le : (∫ t in Ioc a b, φ t) ≤ ∫ t in Ioc a b, (t - a - I) * g t :=
    integral_mono_ae hφ_int hlin_int hpt
  have hφ_eval : ∫ t in Ioc a b, φ t = -(I ^ 2 / 2) := by
    dsimp only [φ]
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_right (by linarith))]
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have hF : ∀ t ∈ uIcc a (a + I),
        HasDerivAt (fun r : ℝ ↦ (r - a - I) ^ 2 / 2) (t - a - I) t := fun t _ ↦ by
      have hd1 := ((hasDerivAt_id t).sub_const a).sub_const I
      have hd2 := (hd1.mul hd1).div_const 2
      have hfun : (fun r : ℝ ↦ (r - a - I) ^ 2 / 2) = fun r ↦ (r - a - I) * (r - a - I) / 2 := by
        ext r; ring
      rw [hfun]
      exact hd2.congr_deriv (by dsimp; ring)
    have hcont : Continuous (fun t : ℝ ↦ t - a - I) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
    ring
  have hlin_eval : ∫ t in Ioc a b, (t - a - I) * g t = (∫ t in Ioc a b, (t - a) * g t) - I ^ 2 := by
    have heq : (fun t ↦ (t - a - I) * g t) = fun t ↦ (t - a) * g t - I * g t := by
      ext t; ring
    rw [heq, integral_sub htg_int (hg_int.const_mul I), integral_const_mul]
    dsimp only [I]
    ring
  linarith

theorem discontinuousProblem_satisfiesAssumption2 :
    discontinuousProblem.SatisfiesAssumption2 discontinuousUHat 1 := by
  change 1 ≤ (1 : ℝ) ∧ ∃ γ₀ > (0 : ℝ), ∃ α₀ > (0 : ℝ),
    ∀ u : AdmissibleControl 2 unitControlSet
        (discontinuousProblem.switchingZeroSet discontinuousSigmaHat),
      l1Dist 2 u.rep discontinuousUHat.rep ≤ α₀ →
      ∃ x p : W11Interval 2 1, discontinuousProblem.IsStateAdjointSolution u x p ∧
        γ₀ * (l1Dist 2 u.rep discontinuousUHat.rep) ^ ((1 : ℝ) + 1) ≤
          ∫ t in Icc (0 : ℝ) 2, ⟪discontinuousProblem.switchingFunOfPair x p t,
            u.rep t - discontinuousUHat.rep t⟫
  refine ⟨le_rfl, 1 / 4, by norm_num, 1, zero_lt_one, fun u _ ↦ ?_⟩
  let xu : W11Interval 2 1 := section4State two_pos u
  have hxu_eq : ∀ t ∈ Icc (0 : ℝ) 2, xu t = section4StateFun u.rep t := fun t ht ↦
    W11Interval.ofAC_apply_of_mem two_pos.le _ ht
  have hIoo_sub : Ioo (0 : ℝ) 2 ⊆ Icc (0 : ℝ) 2 := Ioo_subset_Icc_self
  have hIoo_ae : (Ioo (0 : ℝ) 2 : Set ℝ) =ᵐ[volume] Icc (0 : ℝ) 2 := Ioo_ae_eq_Icc
  have hxu_ode : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
      deriv xu t = discontinuousProblem.dynamics t (xu t) (u.rep t) := by
    have hu_int_I : IntervalIntegrable (fun s ↦ u.rep s 0) volume 0 2 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le two_pos.le]
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        (e1Iso.continuous.comp_aestronglyMeasurable u.aestronglyMeasurable_rep) ?_
      filter_upwards [u.ae_mem_rep] with s hs
      rw [Real.norm_of_nonneg hs.1]; exact hs.2
    have hFTC := IntervalIntegrable.ae_hasDerivAt_integral hu_int_I
    rw [← Measure.restrict_congr_set hIoo_ae]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      (ae_restrict_iff' measurableSet_Ioo).mpr (by
        filter_upwards [hFTC] with t hdt htIoo
        exact hdt (Set.Icc_subset_uIcc (hIoo_sub htIoo)) (0 : ℝ) Set.left_mem_uIcc)]
      with t ht hdt
    have heq_nhds : xu =ᶠ[𝓝 t] section4StateFun u.rep := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hxu_eq s (hIoo_sub hs)
    have hx_deriv : HasDerivAt (section4StateFun u.rep) (u.rep t) t := by
      have h1 : HasDerivAt (fun s ↦ toE1 (∫ r in (0 : ℝ)..s, u.rep r 0))
          (toE1 (u.rep t 0)) t :=
        e1Iso.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdt
      refine h1.congr_deriv ?_
      ext i; fin_cases i; rfl
    rw [heq_nhds.deriv_eq, hx_deriv.deriv]
    simp [discontinuousProblem, AffineControlProblem.dynamics_def, section4Problem]
  have hpu_ode : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
      deriv (0 : W11Interval 2 1) t =
        -discontinuousProblem.gradXHamiltonian t (xu t) (u.rep t) ((0 : W11Interval 2 1) t) := by
    filter_upwards with t
    change deriv (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) t =
      -discontinuousProblem.gradXHamiltonian t (xu t) (u.rep t) 0
    have hgrad : discontinuousProblem.gradXHamiltonian t (xu t) (u.rep t) 0 =
        toE1 (deriv (fun _ : ℝ ↦ (0 : ℝ)) ((xu t) 0)) :=
      section4Problem_gradXHamiltonian _ (fun _ ↦ 0) discontinuousBeta t (xu t) 0
        (u.rep t) (differentiableAt_const _)
    rw [deriv_const, hgrad]
    simp
  have hsol : discontinuousProblem.IsStateAdjointSolution u xu 0 := by
    change (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
        deriv xu t = discontinuousProblem.dynamics t (xu t) (u.rep t)) ∧
      xu 0 = discontinuousProblem.x0 ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
        deriv (0 : W11Interval 2 1) t =
          -discontinuousProblem.gradXHamiltonian t (xu t) (u.rep t)
            ((0 : W11Interval 2 1) t)) ∧
      (0 : W11Interval 2 1) 2 = discontinuousProblem.gradL (xu 2)
    refine ⟨hxu_ode, ?_, hpu_ode, ?_⟩
    · rw [hxu_eq 0 (left_mem_Icc.mpr two_pos.le)]
      simp [section4StateFun, discontinuousProblem, section4Problem]
    · change (0 : EuclideanSpace ℝ (Fin 1)) = discontinuousProblem.gradL (xu 2)
      simp [discontinuousProblem, AffineControlProblem.gradL_def, section4Problem,
        gradient_fun_const']
  refine ⟨xu, 0, hsol, ?_⟩
  have hu_ae : discontinuousUHat.rep =ᵐ[volume.restrict (Icc (0 : ℝ) 2)] 0 :=
    discontinuousUHat_rep_ae
  let g : ℝ → ℝ := fun t ↦ u.rep t 0
  have hg_meas_Icc : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 2)) :=
    e1Iso.continuous.comp_aestronglyMeasurable u.aestronglyMeasurable_rep
  have hg_bnd_Icc : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2), 0 ≤ g t ∧ g t ≤ 1 := u.ae_mem_rep
  have hg_int_Icc : IntegrableOn g (Icc (0 : ℝ) 2) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' hg_meas_Icc
      (hg_bnd_Icc.mono fun _ ht ↦ by rw [Real.norm_of_nonneg ht.1]; exact ht.2)
  have hl1_eq : l1Dist 2 u.rep discontinuousUHat.rep = ∫ t in Icc (0 : ℝ) 2, g t := by
    rw [l1Dist_def]
    refine integral_congr_ae ?_
    filter_upwards [hu_ae, hg_bnd_Icc] with t hut hgt
    rw [hut, Pi.zero_apply, sub_zero]
    have heq : u.rep t = toE1 (g t) := by ext i; fin_cases i; rfl
    rw [heq, norm_toE1, abs_of_nonneg hgt.1]
  have hinner_eq : (fun t ↦ ⟪discontinuousProblem.switchingFunOfPair xu (0 : W11Interval 2 1) t,
      u.rep t - discontinuousUHat.rep t⟫) =ᵐ[volume.restrict (Icc (0 : ℝ) 2)]
      fun t ↦ discontinuousBeta t * g t := by
    filter_upwards [hu_ae] with t hut
    have hsw : discontinuousProblem.switchingFunOfPair xu (0 : W11Interval 2 1) t =
        toE1 (((0 : W11Interval 2 1) t) 0 + discontinuousBeta t) :=
      section4Problem_switchingFun _ _ _ _ _ _
    rw [hsw, hut, Pi.zero_apply, sub_zero]
    have h00 : ((0 : W11Interval 2 1) t) 0 = 0 := rfl
    change ⟪toE1 (((0 : W11Interval 2 1) t) 0 + discontinuousBeta t), u.rep t⟫ =
      discontinuousBeta t * g t
    rw [h00, zero_add, show u.rep t = toE1 (g t) from by ext i; fin_cases i; rfl, inner_toE1]
  have hβg_int : IntegrableOn (fun t ↦ discontinuousBeta t * g t) (Icc (0 : ℝ) 2) := by
    have hmeas : AEStronglyMeasurable (fun t ↦ discontinuousBeta t * g t)
        (volume.restrict (Icc (0 : ℝ) 2)) :=
      measurable_discontinuousBeta.aestronglyMeasurable.mul hg_meas_Icc
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hg_bnd_Icc] with t ht hgt
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (discontinuousBeta_nonneg ht),
      abs_of_nonneg hgt.1]
    calc discontinuousBeta t * g t ≤ 1 * g t :=
          mul_le_mul_of_nonneg_right (discontinuousBeta_le_one ht) hgt.1
      _ = g t := one_mul _
      _ ≤ 1 := hgt.2
  have hIoc02_ae : (Ioc (0 : ℝ) 2 : Set ℝ) =ᵐ[volume] Icc (0 : ℝ) 2 := Ioc_ae_eq_Icc
  have hun : Ioc (0 : ℝ) 1 ∪ Ioc (1 : ℝ) 2 = Ioc (0 : ℝ) 2 :=
    Ioc_union_Ioc_eq_Ioc zero_le_one one_le_two
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioc (1 : ℝ) 2) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  have hsub1 : Ioc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 2 :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_right one_le_two)
  have hsub2 : Ioc (1 : ℝ) 2 ⊆ Icc (0 : ℝ) 2 :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_left zero_le_one)
  have hI_split : ∫ t in Icc (0 : ℝ) 2, g t =
      (∫ t in Ioc (0 : ℝ) 1, g t) + ∫ t in Ioc (1 : ℝ) 2, g t := by
    rw [← Measure.restrict_congr_set hIoc02_ae, ← hun,
      setIntegral_union hdisj measurableSet_Ioc (hg_int_Icc.mono_set hsub1)
        (hg_int_Icc.mono_set hsub2)]
  have hβ_split : ∫ t in Icc (0 : ℝ) 2, discontinuousBeta t * g t =
      (∫ t in Ioc (0 : ℝ) 1, (t - 0) * g t) + ∫ t in Ioc (1 : ℝ) 2, (t - 1) * g t := by
    rw [← Measure.restrict_congr_set hIoc02_ae, ← hun,
      setIntegral_union hdisj measurableSet_Ioc (hβg_int.mono_set hsub1)
        (hβg_int.mono_set hsub2)]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      simp [discontinuousBeta, ht.2]
    · refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hgt : ¬ t ≤ 1 := not_le.mpr ht.1
      simp [discontinuousBeta, hgt]
  have h1 := interval_bathtub_lower zero_le_one g (hg_meas_Icc.mono_set hsub1)
    (ae_restrict_of_ae_restrict_of_subset hsub1 hg_bnd_Icc)
  have h2 := interval_bathtub_lower one_le_two g (hg_meas_Icc.mono_set hsub2)
    (ae_restrict_of_ae_restrict_of_subset hsub2 hg_bnd_Icc)
  rw [integral_congr_ae hinner_eq, hβ_split, hl1_eq, hI_split]
  set I₁ := ∫ t in Ioc (0 : ℝ) 1, g t
  set I₂ := ∫ t in Ioc (1 : ℝ) 2, g t
  have hpow : (I₁ + I₂) ^ ((1 : ℝ) + 1) = (I₁ + I₂) ^ 2 := by
    norm_num
  rw [hpow]
  nlinarith [sq_nonneg (I₁ - I₂)]

/-- **Counterexample to Lemma 2 without continuity of $\hat\sigma$**:
`discontinuousProblem` satisfies Assumptions 1, 2, 3 ($\nu = 1$) and $0 \in \Phi(0, 0, 0)$, yet
the uniform lower bound $|\langle \hat\sigma(t), e \rangle| \ge \kappa_0 \varepsilon^\nu$ fails. -/
theorem discontinuousProblem_not_lemma2 :
    let σHat := discontinuousProblem.switchingFunOfPair 0 0
    ¬ (∃ κ₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < discontinuousProblem.T →
        ∀ t ∈ offZeroSet discontinuousProblem.T (discontinuousProblem.switchingZeroSet σHat) ε,
        ∀ e ∈ Convex.polytopeEdgeDirs discontinuousProblem.U,
          κ₀ * ε ^ (1 : ℝ) ≤ |⟪σHat t, e⟫|) := by
  intro σHat ⟨κ₀, hκ₀, hbound⟩
  have hT2 : discontinuousProblem.T = 2 := rfl
  let t : ℝ := 1 + min (1 / 2 : ℝ) (κ₀ / 4)
  have hmin_pos : 0 < min (1 / 2 : ℝ) (κ₀ / 4) := lt_min (by norm_num) (by linarith)
  have hmin_le : min (1 / 2 : ℝ) (κ₀ / 4) ≤ 1 / 2 := min_le_left _ _
  have ht_off : t ∈ offZeroSet discontinuousProblem.T (discontinuousProblem.switchingZeroSet σHat)
      (1 / 2) := by
    rw [mem_offZeroSet_iff, discontinuousProblem_switchingZeroSet]
    refine ⟨⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith [hT2]⟩, fun z hz ↦ ?_⟩
    rw [mem_singleton_iff.mp hz, sub_zero, abs_of_pos (by dsimp only [t]; linarith)]
    dsimp only [t]; linarith
  have he : toE1 1 ∈ Convex.polytopeEdgeDirs discontinuousProblem.U := by
    rw [show discontinuousProblem.U = unitControlSet from rfl, polytopeEdgeDirs_unitControlSet]
    exact Or.inl rfl
  have hineq := hbound (1 / 2) (by norm_num) (by change (1 / 2 : ℝ) < 2; norm_num) t ht_off
    (toE1 1) he
  have hσt : |⟪σHat t, toE1 1⟫| = min (1 / 2 : ℝ) (κ₀ / 4) := by
    have hgt1 : ¬ t ≤ 1 := not_le.mpr (by dsimp only [t]; linarith)
    simp only [σHat, discontinuousProblem, section4Problem_switchingFun]
    have h00 : ((0 : W11Interval 2 1) t) 0 = 0 := rfl
    change |⟪toE1 (((0 : W11Interval 2 1) t) 0 + discontinuousBeta t), toE1 1⟫| =
      min (1 / 2 : ℝ) (κ₀ / 4)
    rw [h00, zero_add, inner_toE1, mul_one]
    simp only [discontinuousBeta, hgt1, ↓reduceIte, t, add_sub_cancel_left]
    exact abs_of_pos hmin_pos
  rw [hσt, Real.rpow_one] at hineq
  have hle_k4 : min (1 / 2 : ℝ) (κ₀ / 4) ≤ κ₀ / 4 := min_le_right _ _
  linarith

/-- **Counterexample to Lemma 3 without continuity of $\hat\sigma$**:
`discontinuousProblem` satisfies Assumptions 1, 2, 3 ($\nu = 1$) and $0 \in \Phi(0, 0, 0)$, yet
the conclusion of Lemma 3 fails. -/
theorem discontinuousProblem_not_lemma3 :
    ¬ (∃ κ₁ > (0 : ℝ), ∃ ρ₁ > (0 : ℝ),
        ∀ (σ : ℝ → EuclideanSpace ℝ (Fin 1)) (M : ℝ), 0 ≤ M → M ≤ ρ₁ →
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) discontinuousProblem.T),
          ‖σ t - discontinuousSigmaHat t‖ ≤ M) →
        ∀ u : AdmissibleControl discontinuousProblem.T discontinuousProblem.U
            (discontinuousProblem.switchingZeroSet discontinuousSigmaHat),
          (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) discontinuousProblem.T),
            -σ t ∈ VariationalAnalysis.convexNormalCone discontinuousProblem.U (u.rep t)) →
          ∀ᵐ t ∂volume.restrict (offZeroSet discontinuousProblem.T
              (discontinuousProblem.switchingZeroSet discontinuousSigmaHat)
              (κ₁ * M ^ (1 / (1 : ℝ)))),
            u.rep t = discontinuousUHat.rep t) := by
  rintro ⟨κ₁, hκ₁, ρ₁, hρ₁, hL3⟩
  change ∀ (σ : ℝ → EuclideanSpace ℝ (Fin 1)) (M : ℝ), 0 ≤ M → M ≤ ρ₁ →
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2), ‖σ t - discontinuousSigmaHat t‖ ≤ M) →
    ∀ u : AdmissibleControl 2 unitControlSet
        (discontinuousProblem.switchingZeroSet discontinuousSigmaHat),
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
        -σ t ∈ VariationalAnalysis.convexNormalCone unitControlSet (u.rep t)) →
      ∀ᵐ t ∂volume.restrict (offZeroSet 2
          (discontinuousProblem.switchingZeroSet discontinuousSigmaHat)
          (κ₁ * M ^ (1 / (1 : ℝ)))),
        u.rep t = discontinuousUHat.rep t at hL3
  let M : ℝ := min ρ₁ (min (1 / 2) (1 / (2 * κ₁)))
  have hM_pos : 0 < M := lt_min hρ₁ (lt_min (by norm_num) (one_div_pos.mpr (mul_pos two_pos hκ₁)))
  have hM_le_ρ₁ : M ≤ ρ₁ := min_le_left _ _
  have hM_le_half : M ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκM_le : κ₁ * M ≤ 1 / 2 := by
    have hM_le_k : M ≤ 1 / (2 * κ₁) := (min_le_right _ _).trans (min_le_right _ _)
    calc κ₁ * M ≤ κ₁ * (1 / (2 * κ₁)) := mul_le_mul_of_nonneg_left hM_le_k hκ₁.le
      _ = 1 / 2 := by field_simp [hκ₁.ne']
  let S : Set ℝ := Ico 0 M ∪ Ioo 1 (1 + M)
  have hS_meas : MeasurableSet S := measurableSet_Ico.union measurableSet_Ioo
  let σ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ discontinuousSigmaHat t - toE1 M
  let uFun : ℝ → EuclideanSpace ℝ (Fin 1) := S.indicator (fun _ ↦ toE1 1)
  have hu_meas : AEStronglyMeasurable uFun (volume.restrict (Icc (0 : ℝ) 2)) :=
    aestronglyMeasurable_const.indicator hS_meas
  have hu_mem : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2), uFun t ∈ unitControlSet :=
    Eventually.of_forall fun t ↦ by
      dsimp only [uFun]
      by_cases ht : t ∈ S
      · rw [indicator_of_mem ht]; simp [unitControlSet]
      · rw [indicator_of_notMem ht]; simp [unitControlSet]
  let u : AdmissibleControl 2 unitControlSet
      (discontinuousProblem.switchingZeroSet discontinuousSigmaHat) :=
    AdmissibleControl.mkOfFun uFun hu_meas hu_mem
  have hσ_diff : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2), ‖σ t - discontinuousSigmaHat t‖ ≤ M :=
    Eventually.of_forall fun t ↦ by
      simp [σ, norm_toE1, abs_of_pos hM_pos]
  have hu_ae : u.rep =ᵐ[volume.restrict (Icc (0 : ℝ) 2)] uFun :=
    AdmissibleControl.rep_mkOfFun_ae uFun hu_meas hu_mem
  have hu_opt : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
      -σ t ∈ VariationalAnalysis.convexNormalCone unitControlSet (u.rep t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu_ae] with t ht hut
    rw [hut]
    have hσ_val : σ t = toE1 (discontinuousBeta t - M) := by
      simp only [σ, discontinuousSigmaHat, discontinuousProblem, section4Problem_switchingFun]
      have h00 : ((0 : W11Interval 2 1) t) 0 = 0 := rfl
      ext i; fin_cases i
      change (((0 : W11Interval 2 1) t) 0 + discontinuousBeta t) - M = discontinuousBeta t - M
      rw [h00, zero_add]
    by_cases htS : t ∈ S
    · have hu1 : uFun t = toE1 1 := indicator_of_mem htS _
      rw [hu1, VariationalAnalysis.convexNormalCone_def]
      refine ⟨by simp [unitControlSet], fun y hy ↦ ?_⟩
      have hy1 : y 0 ≤ 1 := hy.2
      have hneg_nn : 0 ≤ -(discontinuousBeta t - M) := by
        rcases htS with ⟨_, htM⟩ | ⟨ht1, ht1M⟩
        · have hle1 : t ≤ 1 := by linarith
          simp only [discontinuousBeta, hle1, ↓reduceIte]; linarith
        · have hgt1 : ¬ t ≤ 1 := not_le.mpr ht1
          simp only [discontinuousBeta, hgt1, ↓reduceIte]; linarith
      rw [hσ_val, ← toE1_neg]
      have hy_eq : y - toE1 1 = toE1 (y 0 - 1) := by ext i; fin_cases i; simp
      rw [hy_eq, inner_toE1]
      exact mul_nonpos_of_nonneg_of_nonpos hneg_nn (by linarith)
    · have hu0 : uFun t = 0 := indicator_of_notMem htS _
      rw [hu0, convexNormalCone_unitControlSet_zero, hσ_val, ← toE1_neg, toE1_apply]
      have hnn : 0 ≤ discontinuousBeta t - M := by
        dsimp only [discontinuousBeta]
        split_ifs with hle1
        · have hnot : ¬ t < M := fun hlt ↦ htS (Or.inl ⟨ht.1, hlt⟩)
          linarith
        · have hgt1 : 1 < t := lt_of_not_ge hle1
          have hnot : ¬ t < 1 + M := fun hlt ↦ htS (Or.inr ⟨hgt1, hlt⟩)
          linarith
      linarith
  have hae := hL3 σ M hM_pos.le hM_le_ρ₁ hσ_diff u hu_opt
  have hsub_off : Ioo 1 (1 + M) ⊆
      offZeroSet 2 (discontinuousProblem.switchingZeroSet discontinuousSigmaHat)
        (κ₁ * M ^ (1 / (1 : ℝ))) := by
    intro t ht
    rw [mem_offZeroSet_iff, discontinuousProblem_switchingZeroSet]
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, fun z hz ↦ ?_⟩
    rw [mem_singleton_iff.mp hz, sub_zero, abs_of_pos (by linarith [ht.1])]
    rw [div_one, Real.rpow_one]
    linarith [ht.1]
  have hsub_Icc : Ioo 1 (1 + M) ⊆ Icc (0 : ℝ) 2 := fun _ ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have huHat_ae : discontinuousUHat.rep =ᵐ[volume.restrict (Icc (0 : ℝ) 2)] 0 :=
    discontinuousUHat_rep_ae
  have h1 := ae_restrict_of_ae_restrict_of_subset hsub_off hae
  have h2 := ae_restrict_of_ae_restrict_of_subset hsub_Icc hu_ae
  have h3 := ae_restrict_of_ae_restrict_of_subset hsub_Icc huHat_ae
  have h4 : ∀ᵐ t ∂volume.restrict (Ioo (1 : ℝ) (1 + M)), t ∈ Ioo (1 : ℝ) (1 + M) :=
    ae_restrict_mem measurableSet_Ioo
  have hne : ∀ᵐ t ∂volume.restrict (Ioo (1 : ℝ) (1 + M)), False := by
    filter_upwards [h1, h2, h3, h4] with t h_eq hu_t huH_t ht_in
    rw [hu_t, huH_t] at h_eq
    have hu1 : uFun t = toE1 1 := indicator_of_mem (Or.inr ht_in) _
    rw [hu1] at h_eq
    exact one_ne_zero (congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h_eq)
  have hvol_pos : 0 < volume (Ioo (1 : ℝ) (1 + M)) := by
    rw [Real.volume_Ioo, add_sub_cancel_left]
    exact ENNReal.ofReal_pos.mpr hM_pos
  rw [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hne
  exact hvol_pos.ne' hne

/-- **Counterexample to Theorem 2.1 (`holder_subregularity_of_l1_bound`) without
continuity of $\hat\sigma$**: `discontinuousProblem` satisfies Assumptions 1, 2, 3 ($\nu = 1$)
and $0 \in \Phi(0, 0, 0)$, yet the localized Hölder subregularity bound fails. -/
theorem discontinuousProblem_not_theorem1_l1 :
    ¬ (∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ κ > (0 : ℝ),
        ∀ (y : StateAdjointControl discontinuousProblem.T 1 1 discontinuousProblem.U
            (discontinuousProblem.switchingZeroSet discontinuousSigmaHat))
          (z : ResidualSpace discontinuousProblem.T 1 1),
          z ∈ discontinuousProblem.optimalityMap y →
          l1Dist discontinuousProblem.T y.control.rep discontinuousUHat.rep ≤ a →
          dist z 0 ≤ b →
          stateAdjointControlDist y ⟨0, 0, discontinuousUHat⟩ ≤
            κ * (dist z 0) ^ (1 / (1 : ℝ) ^ 2)) := by
  rintro ⟨a, ha, b, hb, κ, hκ, hbound⟩
  change ∀ (y : StateAdjointControl 2 1 1 unitControlSet
        (discontinuousProblem.switchingZeroSet discontinuousSigmaHat))
      (z : ResidualSpace 2 1 1),
      z ∈ discontinuousProblem.optimalityMap y →
      l1Dist 2 y.control.rep discontinuousUHat.rep ≤ a →
      dist z 0 ≤ b →
      stateAdjointControlDist y ⟨0, 0, discontinuousUHat⟩ ≤
        κ * (dist z 0) ^ (1 / (1 : ℝ) ^ 2) at hbound
  let M : ℝ := min (min a b) (min (1 / 2 : ℝ) (1 / (2 * κ)))
  have hM_pos : 0 < M := lt_min (lt_min ha hb)
    (lt_min (by norm_num) (one_div_pos.mpr (mul_pos two_pos hκ)))
  have hM_le_a : M ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hM_le_b : M ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hM_le_half : M ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκM_lt : κ * M < 1 := by
    have hM_le_k : M ≤ 1 / (2 * κ) := (min_le_right _ _).trans (min_le_right _ _)
    calc κ * M ≤ κ * (1 / (2 * κ)) := mul_le_mul_of_nonneg_left hM_le_k hκ.le
      _ = 1 / 2 := by field_simp [hκ.ne']
      _ < 1 := by norm_num
  let uFun : ℝ → EuclideanSpace ℝ (Fin 1) := (Ioo 1 (1 + M)).indicator (fun _ ↦ toE1 1)
  have hu_meas : AEStronglyMeasurable uFun (volume.restrict (Icc (0 : ℝ) 2)) :=
    aestronglyMeasurable_const.indicator measurableSet_Ioo
  have hu_mem : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2), uFun t ∈ unitControlSet :=
    Eventually.of_forall fun t ↦ by
      dsimp only [uFun]
      by_cases ht : t ∈ Ioo 1 (1 + M)
      · rw [indicator_of_mem ht]; simp [unitControlSet]
      · rw [indicator_of_notMem ht]; simp [unitControlSet]
  let u : AdmissibleControl 2 unitControlSet
      (discontinuousProblem.switchingZeroSet discontinuousSigmaHat) :=
    AdmissibleControl.mkOfFun uFun hu_meas hu_mem
  let x : W11Interval 2 1 := section4State two_pos u
  let y : StateAdjointControl 2 1 1 unitControlSet
      (discontinuousProblem.switchingZeroSet discontinuousSigmaHat) := ⟨x, 0, u⟩
  let ρFun : ℝ → EuclideanSpace ℝ (Fin 1) := (Ioo 1 (1 + M)).indicator (fun _ ↦ toE1 M)
  have hρ_meas : AEStronglyMeasurable ρFun (volume.restrict (Icc (0 : ℝ) 2)) :=
    aestronglyMeasurable_const.indicator measurableSet_Ioo
  have hρ_bnd : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2), ‖ρFun t‖ ≤ M :=
    Eventually.of_forall fun t ↦ by
      dsimp only [ρFun]
      by_cases ht : t ∈ Ioo 1 (1 + M)
      · rw [indicator_of_mem ht, norm_toE1, abs_of_pos hM_pos]
      · rw [indicator_of_notMem ht, norm_zero]; exact hM_pos.le
  have hρ_mem : MemLp ρFun ⊤ (volume.restrict (Icc (0 : ℝ) 2)) :=
    memLp_top_of_bound hρ_meas M hρ_bnd
  let ρ : Lp (EuclideanSpace ℝ (Fin 1)) ⊤ (volume.restrict (Icc (0 : ℝ) 2)) := hρ_mem.toLp ρFun
  let z : ResidualSpace 2 1 1 := ⟨0, 0, 0, 0, ρ⟩
  have hz_norm : dist z 0 ≤ M := by
    rw [ResidualSpace.dist_zero_eq_resNorm, ResidualSpace.resNorm_def]
    have h0s : ‖z.xi‖ + ‖z.eta‖ + ‖z.pi‖ + ‖z.zeta‖ = 0 := by
      change ‖(0 : Lp _ 1 _)‖ + ‖(0 : EuclideanSpace ℝ (Fin 1))‖ +
        ‖(0 : Lp _ 1 _)‖ + ‖(0 : EuclideanSpace ℝ (Fin 1))‖ = 0
      simp
    have hρ_norm : ‖ρ‖ ≤ M := by
      rw [Lp.norm_def, eLpNorm_congr_ae hρ_mem.coeFn_toLp, eLpNorm_exponent_top]
      · calc (eLpNormEssSup ρFun (volume.restrict (Icc (0 : ℝ) 2))).toReal
            ≤ (ENNReal.ofReal M).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hρ_bnd)
          _ = M := ENNReal.toReal_ofReal hM_pos.le
      · exact hρ_meas
    change ‖z.xi‖ + ‖z.eta‖ + ‖z.pi‖ + ‖z.zeta‖ + ‖ρ‖ ≤ M
    linarith
  have hu_ae : u.rep =ᵐ[volume.restrict (Icc (0 : ℝ) 2)] uFun :=
    AdmissibleControl.rep_mkOfFun_ae uFun hu_meas hu_mem
  have huHat_ae : discontinuousUHat.rep =ᵐ[volume.restrict (Icc (0 : ℝ) 2)] 0 :=
    discontinuousUHat_rep_ae
  have hx_eq : ∀ t ∈ Icc (0 : ℝ) 2, x t = section4StateFun u.rep t := fun t ht ↦
    W11Interval.ofAC_apply_of_mem two_pos.le _ ht
  have hz_mem : z ∈ discontinuousProblem.optimalityMap y := by
    change (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
        z.xi t = -deriv y.state t + discontinuousProblem.dynamics t (y.state t) (y.control.rep t)) ∧
      z.eta = y.state 0 - discontinuousProblem.x0 ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
        z.pi t = deriv y.adjoint t +
          discontinuousProblem.gradXHamiltonian t (y.state t) (y.control.rep t) (y.adjoint t)) ∧
      z.zeta = y.adjoint 2 - discontinuousProblem.gradL (y.state 2) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
        z.rho t - discontinuousProblem.gradUHamiltonian t (y.state t) (y.adjoint t) ∈
          VariationalAnalysis.convexNormalCone unitControlSet (y.control.rep t))
    have hIoo_sub : Ioo (0 : ℝ) 2 ⊆ Icc (0 : ℝ) 2 := Ioo_subset_Icc_self
    have hxi0 : z.xi =ᵐ[volume.restrict (Icc (0 : ℝ) 2)] 0 := Lp.coeFn_zero _ _ _
    have hpi0 : z.pi =ᵐ[volume.restrict (Icc (0 : ℝ) 2)] 0 := Lp.coeFn_zero _ _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hu_int_I : IntervalIntegrable (fun s ↦ u.rep s 0) volume 0 2 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le two_pos.le]
        refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
          (e1Iso.continuous.comp_aestronglyMeasurable u.aestronglyMeasurable_rep) ?_
        filter_upwards [u.ae_mem_rep] with s hs
        rw [Real.norm_of_nonneg hs.1]; exact hs.2
      have hFTC := IntervalIntegrable.ae_hasDerivAt_integral hu_int_I
      have hxi_oo : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 2),
          (0 : EuclideanSpace ℝ (Fin 1)) = -deriv x t +
            discontinuousProblem.dynamics t (x t) (u.rep t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          (ae_restrict_iff' measurableSet_Ioo).mpr (by
            filter_upwards [hFTC] with t hdt htIoo
            exact hdt (Set.Icc_subset_uIcc (hIoo_sub htIoo)) (0 : ℝ) Set.left_mem_uIcc)]
          with t ht hdt
        have heq_nhds : x =ᶠ[𝓝 t] section4StateFun u.rep := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          exact hx_eq s (hIoo_sub hs)
        have hx_deriv : HasDerivAt (section4StateFun u.rep) (u.rep t) t := by
          have h1 : HasDerivAt (fun s ↦ toE1 (∫ r in (0 : ℝ)..s, u.rep r 0))
              (toE1 (u.rep t 0)) t :=
            e1Iso.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdt
          refine h1.congr_deriv ?_
          ext i; fin_cases i; rfl
        rw [heq_nhds.deriv_eq, hx_deriv.deriv]
        simp [discontinuousProblem, AffineControlProblem.dynamics_def, section4Problem]
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hxi_oo
      filter_upwards [hxi0, hxi_oo] with t h0t hode
      rw [h0t, Pi.zero_apply]
      exact hode
    · change (0 : EuclideanSpace ℝ (Fin 1)) = x 0 - discontinuousProblem.x0
      rw [hx_eq 0 (left_mem_Icc.mpr two_pos.le)]
      simp [section4StateFun, discontinuousProblem, section4Problem]
    · filter_upwards [hpi0] with t h0t
      rw [h0t, Pi.zero_apply]
      change 0 = deriv (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) t +
        discontinuousProblem.gradXHamiltonian t (x t) (u.rep t) 0
      have hgrad : discontinuousProblem.gradXHamiltonian t (x t) (u.rep t) 0 =
          toE1 (deriv (fun _ : ℝ ↦ (0 : ℝ)) ((x t) 0)) :=
        section4Problem_gradXHamiltonian _ (fun _ ↦ 0) discontinuousBeta t (x t) 0
          (u.rep t) (differentiableAt_const _)
      rw [deriv_const, hgrad]
      simp
    · change (0 : EuclideanSpace ℝ (Fin 1)) = (0 : W11Interval 2 1) 2 -
        discontinuousProblem.gradL (x 2)
      simp [discontinuousProblem, AffineControlProblem.gradL_def, section4Problem,
        gradient_fun_const']
    · filter_upwards [ae_restrict_mem measurableSet_Icc, hρ_mem.coeFn_toLp, hu_ae] with
        t ht hρt hut
      rw [hρt, hut]
      have hgrad_eq : discontinuousProblem.gradUHamiltonian t (y.state t) (y.adjoint t) =
          toE1 (discontinuousBeta t) := by
        change discontinuousProblem.switchingFunOfPair x 0 t = toE1 (discontinuousBeta t)
        dsimp only [discontinuousProblem]
        rw [section4Problem_switchingFun]
        ext i; fin_cases i; simp
      rw [hgrad_eq]
      by_cases ht_in : t ∈ Ioo 1 (1 + M)
      · rw [show ρFun t = toE1 M from indicator_of_mem ht_in _,
          show uFun t = toE1 1 from indicator_of_mem ht_in _,
          VariationalAnalysis.convexNormalCone_def]
        refine ⟨by simp [unitControlSet], fun v hv ↦ ?_⟩
        have hv1 : v 0 ≤ 1 := hv.2
        have hdiff_nn : 0 ≤ M - discontinuousBeta t := by
          have hgt1 : ¬ t ≤ 1 := not_le.mpr ht_in.1
          simp only [discontinuousBeta, hgt1, ↓reduceIte]; linarith [ht_in.2]
        have h1 : toE1 M - toE1 (discontinuousBeta t) = toE1 (M - discontinuousBeta t) := by
          rw [toE1_sub]
        have h2 : v - toE1 1 = toE1 (v 0 - 1) := by ext i; fin_cases i; simp
        rw [h1, h2, inner_toE1]
        exact mul_nonpos_of_nonneg_of_nonpos hdiff_nn (by linarith)
      · rw [show ρFun t = 0 from indicator_of_notMem ht_in _,
          show uFun t = 0 from indicator_of_notMem ht_in _,
          zero_sub, convexNormalCone_unitControlSet_zero, ← toE1_neg, toE1_apply]
        linarith [discontinuousBeta_nonneg ht]
  have hu_l1 : l1Dist 2 y.control.rep discontinuousUHat.rep ≤ a := by
    rw [l1Dist_def]
    have hnorm_ae : (fun t ↦ ‖y.control.rep t - discontinuousUHat.rep t‖) =ᵐ[
        volume.restrict (Icc (0 : ℝ) 2)] (Ioo 1 (1 + M)).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hu_ae, huHat_ae] with t hut huHt
      change ‖u.rep t - discontinuousUHat.rep t‖ = (Ioo 1 (1 + M)).indicator (fun _ ↦ (1 : ℝ)) t
      rw [hut, huHt, Pi.zero_apply, sub_zero]
      by_cases ht : t ∈ Ioo 1 (1 + M)
      · rw [indicator_of_mem ht, show uFun t = toE1 1 from indicator_of_mem ht _, norm_toE1,
          abs_one]
      · rw [indicator_of_notMem ht, show uFun t = 0 from indicator_of_notMem ht _, norm_zero]
    rw [integral_congr_ae hnorm_ae, setIntegral_indicator measurableSet_Ioo]
    have hsub : Ioo 1 (1 + M) ⊆ Icc (0 : ℝ) 2 := fun _ ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      add_sub_cancel_left, ENNReal.toReal_ofReal hM_pos.le]
    linarith
  have hmain := hbound y z hz_mem hu_l1 (hz_norm.trans hM_le_b)
  have hdstar_ge : 1 ≤ bangBangDist 2
      (discontinuousProblem.switchingZeroSet discontinuousSigmaHat)
      y.control.rep discontinuousUHat.rep := by
    rw [bangBangDist_def]
    have hZ0 : discontinuousProblem.switchingZeroSet discontinuousSigmaHat = {0} :=
      discontinuousProblem_switchingZeroSet
    have hne : discontinuousProblem.switchingZeroSet discontinuousSigmaHat ≠ ∅ := by
      rw [hZ0]; exact singleton_ne_empty 0
    simp only [hne, ↓reduceIte]
    refine le_csInf ⟨2, by norm_num, ?_⟩ fun ε hε ↦ ?_
    · rw [offZeroSet_eq_empty_of_ge
        (by rw [hZ0]; exact singleton_nonempty 0)
        (by rw [hZ0]; exact singleton_subset_iff.mpr (left_mem_Icc.mpr two_pos.le)) le_rfl]
      simp
    · by_contra hlt
      push Not at hlt
      have hsub_off : Ioo 1 (1 + M) ⊆
          offZeroSet 2 (discontinuousProblem.switchingZeroSet discontinuousSigmaHat) ε :=
        fun t ht ↦ by
          rw [mem_offZeroSet_iff]
          refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, fun s hs ↦ ?_⟩
          rw [hZ0, mem_singleton_iff] at hs
          rw [hs, sub_zero, abs_of_pos (by linarith [ht.1])]
          linarith [ht.1]
      have hsub_Icc : Ioo 1 (1 + M) ⊆ Icc (0 : ℝ) 2 := fun _ ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h1 := ae_restrict_of_ae_restrict_of_subset hsub_off hε.2
      have h2 := ae_restrict_of_ae_restrict_of_subset hsub_Icc hu_ae
      have h3 := ae_restrict_of_ae_restrict_of_subset hsub_Icc huHat_ae
      have h4 : ∀ᵐ t ∂volume.restrict (Ioo (1 : ℝ) (1 + M)), t ∈ Ioo (1 : ℝ) (1 + M) :=
        ae_restrict_mem measurableSet_Ioo
      have hfalse : ∀ᵐ t ∂volume.restrict (Ioo (1 : ℝ) (1 + M)), False := by
        filter_upwards [h1, h2, h3, h4] with t h_eq hu_t huH_t ht_in
        change u.rep t = discontinuousUHat.rep t at h_eq
        rw [hu_t, huH_t] at h_eq
        rw [show uFun t = toE1 1 from indicator_of_mem ht_in _] at h_eq
        exact one_ne_zero (congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h_eq)
      have hvol_pos : 0 < volume (Ioo (1 : ℝ) (1 + M)) := by
        rw [Real.volume_Ioo, add_sub_cancel_left]
        exact ENNReal.ofReal_pos.mpr hM_pos
      rw [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hfalse
      exact hvol_pos.ne' hfalse
  have hdY_ge : 1 ≤ stateAdjointControlDist y ⟨0, 0, discontinuousUHat⟩ := by
    rw [stateAdjointControlDist_def]
    change 1 ≤ (y.state - (0 : W11Interval 2 1)).w11Norm +
      (y.adjoint - (0 : W11Interval 2 1)).w11Norm +
      bangBangDist 2 (discontinuousProblem.switchingZeroSet discontinuousSigmaHat)
        y.control.rep discontinuousUHat.rep
    linarith [(y.state - (0 : W11Interval 2 1)).w11Norm_nonneg,
      (y.adjoint - (0 : W11Interval 2 1)).w11Norm_nonneg]
  have hpow1 : (dist z 0) ^ (1 / (1 : ℝ) ^ 2) = dist z 0 := by norm_num
  rw [hpow1] at hmain
  have hκz_lt : κ * dist z 0 < 1 :=
    (mul_le_mul_of_nonneg_left hz_norm hκ.le).trans_lt hκM_lt
  linarith

/-- Second counterexample switching coefficient: $\beta_2(t) = t$ on $[0, 1]$ and
$(t - 1)^2$ on $(1, 2]$. -/
@[nolint defsWithUnderscore]
def flatJumpBeta (t : ℝ) : ℝ :=
  if t ≤ 1 then t else (t - 1) ^ 2

theorem flatJumpBeta_def (t : ℝ) :
    flatJumpBeta t = if t ≤ 1 then t else (t - 1) ^ 2 := by
  unfold flatJumpBeta; rfl

/-- Affine optimal control problem on $[0, 2]$ with `flatJumpBeta` and $\alpha = 0$. -/
@[nolint defsWithUnderscore]
def flatJumpProblem : AffineControlProblem 1 1 :=
  section4Problem 2 two_pos (fun _ ↦ 0) flatJumpBeta

theorem flatJumpProblem_def :
    flatJumpProblem = section4Problem 2 two_pos (fun _ ↦ 0) flatJumpBeta := by
  unfold flatJumpProblem; rfl

private lemma flatJumpBeta_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) : 0 ≤ flatJumpBeta t := by
  dsimp only [flatJumpBeta]
  split_ifs with h
  · exact ht.1
  · exact sq_nonneg _

private lemma flatJumpBeta_pos_Ioc {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 2) : 0 < flatJumpBeta t := by
  dsimp only [flatJumpBeta]
  split_ifs with h
  · exact ht.1
  · exact sq_pos_of_pos (by linarith)

theorem flatJumpProblem_satisfiesAssumption1 : flatJumpProblem.SatisfiesAssumption1 :=
  section4Problem_zeroAlpha_satisfiesAssumption1
    (Measurable.ite measurableSet_Iic measurable_id
      ((measurable_id.sub measurable_const).pow_const 2))
    fun t ht ↦ by
      rw [abs_of_nonneg (flatJumpBeta_nonneg ht)]
      dsimp only [flatJumpBeta]
      split_ifs with h
      · exact h
      · have h0 : 0 ≤ t - 1 := by linarith
        have h1 : t - 1 ≤ 1 := by linarith [ht.2]
        nlinarith

theorem flatJumpProblem_switchingZeroSet :
    flatJumpProblem.switchingZeroSet (flatJumpProblem.switchingFunOfPair 0 0) = {0} :=
  section4_switchingZeroSet_of_pos_on_Ioc two_pos (fun _ ↦ 0) flatJumpBeta
    (by simp [flatJumpBeta]) fun _ ht ↦ flatJumpBeta_pos_Ioc ht

/-- Reference switching function for `flatJumpProblem` at `(0, 0)`. -/
@[nolint defsWithUnderscore]
abbrev flatJumpSigmaHat : ℝ → EuclideanSpace ℝ (Fin 1) :=
  flatJumpProblem.switchingFunOfPair 0 0

/-- Reference control `uHat = 0` for `flatJumpProblem`. -/
@[nolint defsWithUnderscore]
abbrev flatJumpUHat :
    AdmissibleControl flatJumpProblem.T flatJumpProblem.U
      (flatJumpProblem.switchingZeroSet flatJumpSigmaHat) :=
  AdmissibleControl.const flatJumpProblem.T (flatJumpProblem.switchingZeroSet flatJumpSigmaHat)
    (v := (0 : EuclideanSpace ℝ (Fin 1)))
    (by simp [flatJumpProblem, section4Problem, unitControlSet])

theorem flatJumpProblem_zero_mem_optimalityMap :
    (0 : ResidualSpace flatJumpProblem.T 1 1) ∈
      flatJumpProblem.optimalityMap ⟨0, 0, flatJumpUHat⟩ := by
  exact section4_zero_mem_optimalityMap two_pos (fun _ ↦ 0) flatJumpBeta
    (differentiableAt_const _) (by simp) fun _ ht ↦ flatJumpBeta_nonneg ht

theorem flatJumpProblem_satisfiesAssumption3 :
    flatJumpProblem.SatisfiesAssumption3 flatJumpSigmaHat 1 := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩
  intro s hs e he hs0 t ht hts
  have hs_mem : s ∈ flatJumpProblem.switchingZeroSet flatJumpSigmaHat := ⟨hs, e, he, hs0⟩
  rw [flatJumpProblem_switchingZeroSet, mem_singleton_iff] at hs_mem
  subst hs_mem
  have ht_le_1 : t ≤ 1 := by
    rw [sub_zero, abs_of_nonneg ht.1] at hts
    exact hts
  have hβt : flatJumpBeta t = t := by simp [flatJumpBeta, ht_le_1]
  rw [show flatJumpProblem.U = unitControlSet from rfl, polytopeEdgeDirs_unitControlSet,
    mem_insert_iff, mem_singleton_iff] at he
  simp only [flatJumpSigmaHat, flatJumpProblem, section4Problem_switchingFun]
  have h00 : ((0 : W11Interval flatJumpProblem.T 1) t) 0 = 0 := rfl
  rcases he with rfl | rfl
  · change 1 * |t - 0| ^ (1 : ℝ) ≤ |⟪toE1 (((0 : W11Interval flatJumpProblem.T 1) t) 0 +
        flatJumpBeta t), toE1 1⟫|
    rw [h00, zero_add, hβt, inner_toE1, mul_one, sub_zero, Real.rpow_one, one_mul]
  · change 1 * |t - 0| ^ (1 : ℝ) ≤ |⟪toE1 (((0 : W11Interval flatJumpProblem.T 1) t) 0 +
        flatJumpBeta t), toE1 (-1)⟫|
    rw [h00, zero_add, hβt, inner_toE1, mul_neg, mul_one, abs_neg, sub_zero, Real.rpow_one,
      one_mul]

/-- **Counterexample to Lemma 1's growth estimate without continuity of
$\hat\sigma$**: `flatJumpProblem` satisfies Assumption 1, $0 \in \Phi(0, 0, 0)$, and Assumption 3
with $\nu = 1$, yet $\int_0^2 \langle \hat\sigma, u - \hat u \rangle \ge \gamma \|u - \hat u\|_1^2$
fails. -/
theorem flatJumpProblem_not_lemma1_growth :
    ¬ (∃ γ > (0 : ℝ), ∀ u : AdmissibleControl flatJumpProblem.T flatJumpProblem.U
        (flatJumpProblem.switchingZeroSet flatJumpSigmaHat),
        γ * (l1Dist flatJumpProblem.T u.rep flatJumpUHat.rep) ^ ((1 : ℝ) + 1) ≤
          ∫ t in Icc (0 : ℝ) flatJumpProblem.T,
            ⟪flatJumpSigmaHat t, u.rep t - flatJumpUHat.rep t⟫) := by
  rintro ⟨γ, hγ, hL1⟩
  change ∀ u : AdmissibleControl 2 unitControlSet
      (flatJumpProblem.switchingZeroSet flatJumpSigmaHat),
    γ * (l1Dist 2 u.rep flatJumpUHat.rep) ^ ((1 : ℝ) + 1) ≤
      ∫ t in Icc (0 : ℝ) 2, ⟪flatJumpSigmaHat t, u.rep t - flatJumpUHat.rep t⟫ at hL1
  let η : ℝ := min (1 / 2 : ℝ) γ
  have hη_pos : 0 < η := lt_min (by norm_num) hγ
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_le_γ : η ≤ γ := min_le_right _ _
  let uFun : ℝ → EuclideanSpace ℝ (Fin 1) := (Ioo 1 (1 + η)).indicator (fun _ ↦ toE1 1)
  have hu_meas : AEStronglyMeasurable uFun (volume.restrict (Icc (0 : ℝ) 2)) :=
    aestronglyMeasurable_const.indicator measurableSet_Ioo
  have hu_mem : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2), uFun t ∈ unitControlSet :=
    Eventually.of_forall fun t ↦ by
      dsimp only [uFun]
      by_cases ht : t ∈ Ioo 1 (1 + η)
      · rw [indicator_of_mem ht]; simp [unitControlSet]
      · rw [indicator_of_notMem ht]; simp [unitControlSet]
  let u : AdmissibleControl 2 unitControlSet
      (flatJumpProblem.switchingZeroSet flatJumpSigmaHat) :=
    AdmissibleControl.mkOfFun uFun hu_meas hu_mem
  have hu_ae : u.rep =ᵐ[volume.restrict (Icc (0 : ℝ) 2)] uFun :=
    AdmissibleControl.rep_mkOfFun_ae uFun hu_meas hu_mem
  have huHat_ae : flatJumpUHat.rep =ᵐ[volume.restrict (Icc (0 : ℝ) 2)] 0 := by
    have h : flatJumpUHat.rep =ᵐ[volume.restrict (Icc (0 : ℝ) flatJumpProblem.T)] 0 :=
      AdmissibleControl.rep_mkOfFun_ae (T := flatJumpProblem.T) (U := flatJumpProblem.U)
        (Z := flatJumpProblem.switchingZeroSet flatJumpSigmaHat)
        (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) aestronglyMeasurable_const
        (Eventually.of_forall fun _ ↦ by simp [flatJumpProblem, section4Problem, unitControlSet])
    exact h
  have hsub : Ioo 1 (1 + η) ⊆ Icc (0 : ℝ) 2 := fun _ ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hl1 : l1Dist 2 u.rep flatJumpUHat.rep = η := by
    rw [l1Dist_def]
    have hnorm_ae : (fun t ↦ ‖u.rep t - flatJumpUHat.rep t‖) =ᵐ[
        volume.restrict (Icc (0 : ℝ) 2)] (Ioo 1 (1 + η)).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hu_ae, huHat_ae] with t hut huHt
      rw [hut, huHt, Pi.zero_apply, sub_zero]
      by_cases ht : t ∈ Ioo 1 (1 + η)
      · rw [indicator_of_mem ht, show uFun t = toE1 1 from indicator_of_mem ht _, norm_toE1,
          abs_one]
      · rw [indicator_of_notMem ht, show uFun t = 0 from indicator_of_notMem ht _, norm_zero]
    rw [integral_congr_ae hnorm_ae, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      add_sub_cancel_left, ENNReal.toReal_ofReal hη_pos.le]
    ring
  have hint : ∫ t in Icc (0 : ℝ) 2, ⟪flatJumpSigmaHat t, u.rep t - flatJumpUHat.rep t⟫ =
      η ^ 3 / 3 := by
    have hinner_ae : (fun t ↦ ⟪flatJumpSigmaHat t, u.rep t - flatJumpUHat.rep t⟫) =ᵐ[
        volume.restrict (Icc (0 : ℝ) 2)] (Ioo 1 (1 + η)).indicator (fun t ↦ (t - 1) ^ 2) := by
      filter_upwards [hu_ae, huHat_ae] with t hut huHt
      rw [hut, huHt, Pi.zero_apply, sub_zero]
      simp only [flatJumpSigmaHat, flatJumpProblem, section4Problem_switchingFun]
      have h00 : ((0 : W11Interval 2 1) t) 0 = 0 := rfl
      change ⟪toE1 (((0 : W11Interval 2 1) t) 0 + flatJumpBeta t), uFun t⟫ =
        (Ioo 1 (1 + η)).indicator (fun s ↦ (s - 1) ^ 2) t
      rw [h00, zero_add]
      by_cases ht : t ∈ Ioo 1 (1 + η)
      · rw [indicator_of_mem ht, show uFun t = toE1 1 from indicator_of_mem ht _, inner_toE1,
          mul_one]
        have hgt1 : ¬ t ≤ 1 := not_le.mpr ht.1
        simp [flatJumpBeta, hgt1]
      · rw [indicator_of_notMem ht, show uFun t = 0 from indicator_of_notMem ht _, inner_zero_right]
    rw [integral_congr_ae hinner_ae, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr hsub, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hF : ∀ t ∈ uIcc 1 (1 + η),
        HasDerivAt (fun r : ℝ ↦ (r - 1) ^ 3 / 3) ((t - 1) ^ 2) t := fun t _ ↦ by
      have hd1 := (hasDerivAt_id t).sub_const 1
      have hd2 := ((hd1.mul hd1).mul hd1).div_const 3
      have hfun : (fun r : ℝ ↦ (r - 1) ^ 3 / 3) = fun r ↦ ((r - 1) * (r - 1)) * (r - 1) / 3 := by
        ext r; ring
      rw [hfun]
      exact hd2.congr_deriv (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  have hineq := hL1 u
  rw [hl1, hint] at hineq
  have hpow : η ^ ((1 : ℝ) + 1) = η ^ 2 := by norm_num
  rw [hpow] at hineq
  have hlt : η ^ 3 / 3 < γ * η ^ 2 := by
    have h1 : η ^ 3 / 3 < η ^ 3 := by nlinarith [pow_pos hη_pos 3]
    have h2 : η ^ 3 ≤ γ * η ^ 2 := by
      calc η ^ 3 = η * η ^ 2 := by ring
        _ ≤ γ * η ^ 2 := mul_le_mul_of_nonneg_right hη_le_γ (sq_nonneg η)
    linarith
  linarith

end Counterexamples

end Papers.arxiv_2511_14459
