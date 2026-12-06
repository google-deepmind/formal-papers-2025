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

public import Papers.arxiv_2509_00999.Defs

import Papers.arxiv_2509_00999.FluctuationIdentities
import Papers.arxiv_2509_00999.ScaleHJB
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Drawdown-Capped Expectation Identities (Eq. (53), Eq. (38))

Probabilistic evaluation of the drawdown-triggered expectations $V_8(\overline{x})$ (Eq. (53))
and $V_5$ (Eq. (38)) for Zbigniew Palmowski and Paweł Stępniak, *"Pricing American Options
Time-Capped by a Drawdown Event"* (`arXiv:2509.00999v1`), proved via the separable scale-function
martingale representation of `valueCase2` and uniform-grid normal-reflection telescoping along the
running maximum $\overline{X}_t$.

## Main declarations

* `integral_stopped_exp_neg_mul_valueCase2_eq`, `expectation_valueComp8`, `expectation_valueComp5`.

## Source correspondence

* `mainrevisionarxiv.tex` (`arXiv:2509.00999v1`):
  * Equation (53) (lines 607–651): `expectation_valueComp8`.
  * Equation (38) (lines 485–506): `expectation_valueComp5`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00999

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Separable Decomposition and Lipschitz Diagonal Reflection Bound -/

section Case2SeparableHelpers

private def valueCase2ExpCoeff (r σ K c m : ℝ) : ℝ :=
  let a := m - c
  let B := (valueComp8 r σ K c m - (K - Real.exp a) * scaleZ r σ c) / scaleW r σ c
  (K - Real.exp a) * (-scaleGamma r σ / (1 - scaleGamma r σ)) * Real.exp (-a) +
    B * scaleConst r σ * Real.exp (-a)

private def valueCase2GammaCoeff (r σ K c m : ℝ) : ℝ :=
  let a := m - c
  let B := (valueComp8 r σ K c m - (K - Real.exp a) * scaleZ r σ c) / scaleW r σ c
  (K - Real.exp a) * (1 / (1 - scaleGamma r σ)) * Real.exp (-scaleGamma r σ * a) -
    B * scaleConst r σ * Real.exp (-scaleGamma r σ * a)

private lemma valueCase2_eq_exp_add_gammaExp {r σ K c : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c) (y m : ℝ) :
    valueCase2 r σ K c y m =
      valueCase2ExpCoeff r σ K c m * Real.exp y +
        valueCase2GammaCoeff r σ K c m * Real.exp (scaleGamma r σ * y) := by
  have h1g : 1 - scaleGamma r σ ≠ 0 := (one_sub_scaleGamma_pos hr hσ).ne'
  have hW_ne : scaleW r σ c ≠ 0 := (scaleW_pos hr hσ hc).ne'
  have hW_sep : scaleW r σ (y - (m - c)) =
      scaleConst r σ * Real.exp (-(m - c)) * Real.exp y -
        scaleConst r σ * Real.exp (-scaleGamma r σ * (m - c)) *
          Real.exp (scaleGamma r σ * y) := by
    have h1 : y - (m - c) = -(m - c) + y := by ring
    have h2 : scaleGamma r σ * (y - (m - c)) =
        -scaleGamma r σ * (m - c) + scaleGamma r σ * y := by ring
    rw [scaleW_def]
    calc scaleConst r σ * (Real.exp (y - (m - c)) - Real.exp (scaleGamma r σ * (y - (m - c))))
        = scaleConst r σ * (Real.exp (-(m - c) + y) -
            Real.exp (-scaleGamma r σ * (m - c) + scaleGamma r σ * y)) := by rw [h2]; rw [h1]
      _ = scaleConst r σ * Real.exp (-(m - c)) * Real.exp y -
            scaleConst r σ * Real.exp (-scaleGamma r σ * (m - c)) *
              Real.exp (scaleGamma r σ * y) := by rw [Real.exp_add, Real.exp_add]; ring
  have hZ_sep : scaleZ r σ (y - (m - c)) =
      (1 / (1 - scaleGamma r σ)) * Real.exp (-scaleGamma r σ * (m - c)) *
          Real.exp (scaleGamma r σ * y) +
        (-scaleGamma r σ / (1 - scaleGamma r σ)) * Real.exp (-(m - c)) * Real.exp y := by
    have h1 : y - (m - c) = -(m - c) + y := by ring
    have h2 : scaleGamma r σ * (y - (m - c)) =
        -scaleGamma r σ * (m - c) + scaleGamma r σ * y := by ring
    rw [scaleZ_def]
    calc (Real.exp (scaleGamma r σ * (y - (m - c))) - scaleGamma r σ * Real.exp (y - (m - c))) /
          (1 - scaleGamma r σ)
        = (Real.exp (-scaleGamma r σ * (m - c) + scaleGamma r σ * y) -
            scaleGamma r σ * Real.exp (-(m - c) + y)) / (1 - scaleGamma r σ) := by rw [h2]; rw [h1]
      _ = 1 / (1 - scaleGamma r σ) * Real.exp (-scaleGamma r σ * (m - c)) *
            Real.exp (scaleGamma r σ * y) +
          -scaleGamma r σ / (1 - scaleGamma r σ) * Real.exp (-(m - c)) * Real.exp y := by
          rw [Real.exp_add, Real.exp_add]; field_simp [h1g]; ring
  have hv2 : valueCase2 r σ K c y m =
      (K - Real.exp (m - c)) * scaleZ r σ (y - (m - c)) +
        ((valueComp8 r σ K c m - (K - Real.exp (m - c)) * scaleZ r σ c) / scaleW r σ c) *
          scaleW r σ (y - (m - c)) := by
    rw [valueCase2_def, valueComp6_def, valueComp7_def]
    have harg : y + c - m = y - (m - c) := by ring
    rw [harg]; field_simp [hW_ne]; ring
  rw [hv2, hZ_sep, hW_sep, valueCase2ExpCoeff, valueCase2GammaCoeff]
  ring

private lemma contDiff_valueCase2ExpCoeff (r σ K c : ℝ) :
    ContDiff ℝ 2 (valueCase2ExpCoeff r σ K c) := by
  unfold valueCase2ExpCoeff; simp_rw [valueComp8_def]
  fun_prop

private lemma contDiff_valueCase2GammaCoeff (r σ K c : ℝ) :
    ContDiff ℝ 2 (valueCase2GammaCoeff r σ K c) := by
  unfold valueCase2GammaCoeff; simp_rw [valueComp8_def]
  fun_prop

private lemma lipschitz_deriv_valueCase2_xbar {r σ K c a₀ b₀ : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c) :
    ∃ L₁ : ℝ, 0 ≤ L₁ ∧ ∀ y ∈ Icc a₀ b₀, ∀ m ∈ Icc a₀ b₀,
      |deriv (fun m' ↦ valueCase2 r σ K c y m') m| ≤ L₁ * |y - m| := by
  have h1_cd : ContDiff ℝ 1 (valueCase2ExpCoeff r σ K c) :=
    (contDiff_valueCase2ExpCoeff r σ K c).of_le one_le_two
  have h2_cd : ContDiff ℝ 1 (valueCase2GammaCoeff r σ K c) :=
    (contDiff_valueCase2GammaCoeff r σ K c).of_le one_le_two
  have h1_cont : Continuous (deriv (valueCase2ExpCoeff r σ K c)) := h1_cd.continuous_deriv le_rfl
  have h2_cont : Continuous (deriv (valueCase2GammaCoeff r σ K c)) := h2_cd.continuous_deriv le_rfl
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn h1_cont.continuousOn
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn h2_cont.continuousOn
  let Cexp1 : ℝ := Real.exp b₀
  let Cexp2 : ℝ :=
    |scaleGamma r σ| * Real.exp (max (scaleGamma r σ * a₀) (scaleGamma r σ * b₀))
  let L₁ : ℝ := max M1 0 * Cexp1 + max M2 0 * Cexp2 + 1
  refine ⟨L₁, by positivity, fun y hy m hm ↦ ?_⟩
  have hd_eq : ∀ y' : ℝ, HasDerivAt (fun m' ↦ valueCase2 r σ K c y' m')
      (deriv (valueCase2ExpCoeff r σ K c) m * Real.exp y' +
        deriv (valueCase2GammaCoeff r σ K c) m * Real.exp (scaleGamma r σ * y')) m := by
    intro y'
    have hfun : (fun m' ↦ valueCase2 r σ K c y' m') =
        fun m' ↦ valueCase2ExpCoeff r σ K c m' * Real.exp y' +
          valueCase2GammaCoeff r σ K c m' * Real.exp (scaleGamma r σ * y') := by
      ext m'; exact valueCase2_eq_exp_add_gammaExp hr hσ hc y' m'
    rw [hfun]
    exact ((h1_cd.differentiable one_ne_zero m).hasDerivAt.mul_const _).add
      ((h2_cd.differentiable one_ne_zero m).hasDerivAt.mul_const _)
  have hdiag0 : deriv (valueCase2ExpCoeff r σ K c) m * Real.exp m +
      deriv (valueCase2GammaCoeff r σ K c) m * Real.exp (scaleGamma r σ * m) = 0 := by
    have h1 := (hd_eq m).deriv
    have h2 := (hasDerivAt_valueCase2_xbar_diag hr hσ hc K m).deriv
    linarith
  have hderiv_diff : deriv (fun m' ↦ valueCase2 r σ K c y m') m =
      deriv (valueCase2ExpCoeff r σ K c) m * (Real.exp y - Real.exp m) +
        deriv (valueCase2GammaCoeff r σ K c) m *
          (Real.exp (scaleGamma r σ * y) - Real.exp (scaleGamma r σ * m)) := by
    rw [(hd_eq y).deriv]; linarith
  have hlip1 : |Real.exp y - Real.exp m| ≤ Cexp1 * |y - m| := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.exp) (f' := Real.exp) (s := Icc a₀ b₀) (C := Cexp1)
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt)
      (fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
        exact Real.exp_le_exp.mpr hu.2)
      (convex_Icc a₀ b₀) hm hy
    simpa only [Real.norm_eq_abs] using hmvt
  have hlip2 : |Real.exp (scaleGamma r σ * y) - Real.exp (scaleGamma r σ * m)| ≤
      Cexp2 * |y - m| := by
    let g2 : ℝ → ℝ := fun u ↦ Real.exp (scaleGamma r σ * u)
    let g2' : ℝ → ℝ := fun u ↦ scaleGamma r σ * Real.exp (scaleGamma r σ * u)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g2) (f' := g2') (s := Icc a₀ b₀) (C := Cexp2)
      (fun u _ ↦ by
        have hd := ((hasDerivAt_id u).const_mul (scaleGamma r σ)).exp
        have hval : Real.exp (scaleGamma r σ * u) * (scaleGamma r σ * 1) = g2' u := by
          dsimp only [g2']; ring
        exact (hval ▸ hd).hasDerivWithinAt)
      (fun u hu ↦ by
        dsimp only [g2', Cexp2]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        by_cases hg : 0 ≤ scaleGamma r σ
        · exact (mul_le_mul_of_nonneg_left hu.2 hg).trans (le_max_right _ _)
        · push Not at hg
          exact (mul_le_mul_of_nonpos_left hu.1 hg.le).trans (le_max_left _ _))
      (convex_Icc a₀ b₀) hm hy
    simpa only [g2, Real.norm_eq_abs] using hmvt
  have hd1_le : |deriv (valueCase2ExpCoeff r σ K c) m| ≤ max M1 0 :=
    le_trans (by simpa [Real.norm_eq_abs] using hM1 m hm) (le_max_left _ _)
  have hd2_le : |deriv (valueCase2GammaCoeff r σ K c) m| ≤ max M2 0 :=
    le_trans (by simpa [Real.norm_eq_abs] using hM2 m hm) (le_max_left _ _)
  rw [hderiv_diff]
  calc |deriv (valueCase2ExpCoeff r σ K c) m * (Real.exp y - Real.exp m) +
        deriv (valueCase2GammaCoeff r σ K c) m *
          (Real.exp (scaleGamma r σ * y) - Real.exp (scaleGamma r σ * m))|
      ≤ |deriv (valueCase2ExpCoeff r σ K c) m * (Real.exp y - Real.exp m)| +
          |deriv (valueCase2GammaCoeff r σ K c) m *
            (Real.exp (scaleGamma r σ * y) - Real.exp (scaleGamma r σ * m))| := abs_add_le _ _
    _ = |deriv (valueCase2ExpCoeff r σ K c) m| * |Real.exp y - Real.exp m| +
          |deriv (valueCase2GammaCoeff r σ K c) m| *
            |Real.exp (scaleGamma r σ * y) - Real.exp (scaleGamma r σ * m)| := by
          rw [abs_mul, abs_mul]
    _ ≤ max M1 0 * (Cexp1 * |y - m|) + max M2 0 * (Cexp2 * |y - m|) :=
          add_le_add
            (mul_le_mul hd1_le hlip1 (abs_nonneg _) (le_max_right _ _))
            (mul_le_mul hd2_le hlip2 (abs_nonneg _) (le_max_right _ _))
    _ ≤ L₁ * |y - m| := by
          dsimp only [L₁]; nlinarith [abs_nonneg (y - m)]

end Case2SeparableHelpers

/-! ### 2. Conditional Optional Sampling and Uniform-Grid Reflection Telescoping -/

section ReflectionTelescoping

private lemma setIntegral_mul_martingale_stopped_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hcont : ∀ ω, Continuous (M · ω))
    {s T : ℝ≥0} (hsT : s ≤ T)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hsτ : ∀ ω, (s : WithTop ℝ≥0) ≤ τ ω)
    {Y : Ω → ℝ} (hY : Integrable Y P)
    (hdom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |M t ω| ≤ Y ω)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    {ξ : Ω → ℝ} (hξ_m : StronglyMeasurable[ℱ s] ξ) {Cξ : ℝ}
    (hξ_bdd : ∀ ω, |ξ ω| ≤ Cξ) :
    ∫ ω in A, ξ ω * stoppedValue M (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0)) ω ∂P =
      ∫ ω in A, ξ ω * M s ω ∂P := by
  let σs : Ω → WithTop ℝ≥0 := fun _ ↦ (s : WithTop ℝ≥0)
  have hσs_st : IsStoppingTime ℱ σs := isStoppingTime_const ℱ s
  let Mτ := stoppedValue M (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0))
  have hσ_val : stoppedValue M (fun ω' ↦ min (σs ω') (T : WithTop ℝ≥0)) = M s := by
    ext ω
    have hmin : min (σs ω) (T : WithTop ℝ≥0) = (s : WithTop ℝ≥0) :=
      min_eq_left (WithTop.coe_le_coe.mpr hsT)
    change M (min (σs ω) (T : WithTop ℝ≥0)).untopA ω = M s ω
    rw [hmin]; rfl
  have hMτ_int_univ : Integrable Mτ P := by
    have hu : MeasurableSet[hσs_st.measurableSpace] Set.univ := by
      refine ⟨MeasurableSet.univ, fun t ↦ ?_⟩
      rw [Set.univ_inter]
      exact hσs_st.measurableSet_le t
    simpa [Mτ, Measure.restrict_univ] using
      (setIntegral_stoppedValue_min_eq_of_le_of_dominated hM hcont hσs_st hτ hsτ T hY hdom hu).1
  have hce_M : P[Mτ | ℱ s] =ᵐ[P] M s := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hMτ_int_univ
      (fun B _ _ ↦ (hM.integrable s).integrableOn) (fun B hB _ ↦ ?_)
      (hM.stronglyAdapted s).aestronglyMeasurable).symm
    have hB_σs : MeasurableSet[hσs_st.measurableSpace] B := by
      refine ⟨le_iSup (fun i ↦ ℱ i) s B hB, fun t ↦ ?_⟩
      by_cases hst : s ≤ t
      · have hset : {ω | σs ω ≤ (t : WithTop ℝ≥0)} = Set.univ := by
          ext ω; simp only [σs, mem_ofPred_eq, mem_univ, iff_true]; exact WithTop.coe_le_coe.mpr hst
        rw [hset, Set.inter_univ]; exact ℱ.mono hst B hB
      · have hset : {ω | σs ω ≤ (t : WithTop ℝ≥0)} = ∅ := by
          ext ω; simp only [σs, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact mt WithTop.coe_le_coe.mp hst
        rw [hset, Set.inter_empty]; exact @MeasurableSet.empty Ω (ℱ t)
    have hopt := (setIntegral_stoppedValue_min_eq_of_le_of_dominated
      hM hcont hσs_st hτ hsτ T hY hdom hB_σs).2.2
    rw [hσ_val] at hopt
    exact hopt.symm
  have hξMτ_int : Integrable (fun ω ↦ ξ ω * Mτ ω) P :=
    (hMτ_int_univ.norm.const_mul Cξ).mono'
      ((hξ_m.mono (ℱ.le s)).aestronglyMeasurable.mul hMτ_int_univ.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hξ_bdd ω) (abs_nonneg _))
  have hce_prod : P[fun ω ↦ ξ ω * Mτ ω | ℱ s] =ᵐ[P] fun ω ↦ ξ ω * M s ω := by
    refine (condExp_mul_of_stronglyMeasurable_left hξ_m hξMτ_int hMτ_int_univ).trans ?_
    exact hce_M.mono fun ω hω ↦ by simp [hω]
  calc ∫ ω in A, ξ ω * Mτ ω ∂P
      = ∫ ω in A, P[fun ω' ↦ ξ ω' * Mτ ω' | ℱ s] ω ∂P :=
        (setIntegral_condExp (ℱ.le s) hξMτ_int hA).symm
    _ = ∫ ω in A, ξ ω * M s ω ∂P :=
        setIntegral_congr_ae (ℱ.le s A hA) (hce_prod.mono fun _ h _ ↦ h)

private def gridTime (T : ℝ≥0) (N k : ℕ) : ℝ≥0 :=
  T * (k : ℝ≥0) / (N : ℝ≥0)

private lemma gridTime_zero (T : ℝ≥0) (N : ℕ) : gridTime T N 0 = 0 := by
  simp [gridTime]

private lemma gridTime_self (T : ℝ≥0) {N : ℕ} (hN : 0 < N) : gridTime T N N = T := by
  ext
  simp only [gridTime, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
  exact mul_div_cancel_right₀ (T : ℝ) (Nat.cast_ne_zero.mpr hN.ne')

private lemma gridTime_mono (T : ℝ≥0) (N : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    gridTime T N k₁ ≤ gridTime T N k₂ := by
  rw [← NNReal.coe_le_coe]
  simp only [gridTime, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
  gcongr

private lemma gridTime_sub_coe (T : ℝ≥0) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (gridTime T N (k + 1) : ℝ) - (gridTime T N k : ℝ) = (T : ℝ) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [gridTime, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
  push_cast
  field_simp [hN_ne]; ring

private def pathModulus (f : ℝ≥0 → ℝ) (T : ℝ≥0) (δ : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - (t : ℝ)| ≤ δ ∧ d = |f s - f t|}

private lemma bddAbove_pathModulus_set (f : ℝ≥0 → ℝ) (hf : Continuous f) (T : ℝ≥0) (δ : ℝ) :
    BddAbove
      {d : ℝ | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - (t : ℝ)| ≤ δ ∧ d = |f s - f t|} := by
  have hbdd : BddAbove ((fun u ↦ |f u|) '' Icc 0 T) :=
    (isCompact_Icc.image hf.abs).bddAbove
  refine ⟨2 * sSup ((fun u ↦ |f u|) '' Icc 0 T), ?_⟩
  rintro d ⟨s, t, hs, ht, _, rfl⟩
  have hs_le : |f s| ≤ sSup ((fun u ↦ |f u|) '' Icc 0 T) :=
    le_csSup hbdd ⟨s, ⟨zero_le, hs⟩, rfl⟩
  have ht_le : |f t| ≤ sSup ((fun u ↦ |f u|) '' Icc 0 T) :=
    le_csSup hbdd ⟨t, ⟨zero_le, ht⟩, rfl⟩
  calc |f s - f t| ≤ |f s| + |f t| := abs_sub _ _
    _ ≤ 2 * sSup ((fun u ↦ |f u|) '' Icc 0 T) := by linarith

private lemma pathModulus_nonneg (f : ℝ≥0 → ℝ) (hf : Continuous f) (T : ℝ≥0) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    0 ≤ pathModulus f T δ :=
  le_csSup (bddAbove_pathModulus_set f hf T δ) ⟨0, 0, zero_le, zero_le, by simp [hδ], by simp⟩

private lemma abs_sub_le_pathModulus {f : ℝ≥0 → ℝ} (hf : Continuous f) {T : ℝ≥0} {δ : ℝ}
    {s t : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T) (hst : |(s : ℝ) - (t : ℝ)| ≤ δ) :
    |f s - f t| ≤ pathModulus f T δ :=
  le_csSup (bddAbove_pathModulus_set f hf T δ) ⟨s, t, hs, ht, hst, rfl⟩

private lemma tendsto_pathModulus_zero {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ pathModulus f T ((T : ℝ) / (n + 1 : ℝ))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have huc : UniformContinuousOn f (Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
  have ht : Tendsto (fun n : ℕ ↦ (T : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  filter_upwards [ht.eventually (Iio_mem_nhds hδ_pos)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pathModulus_nonneg f hf T (by positivity))]
  have hcsup : pathModulus f T ((T : ℝ) / (n + 1 : ℝ)) ≤ ε / 2 := by
    refine csSup_le ⟨0, ⟨0, 0, zero_le, zero_le,
      by simp only [NNReal.coe_zero, sub_self, abs_zero]; positivity, by simp⟩⟩ ?_
    rintro d ⟨s, t, hs, ht', hst, rfl⟩
    have hdist : dist s t < δ := by
      rw [NNReal.dist_eq]; exact hst.trans_lt hn
    have hlt := hδ s ⟨zero_le, hs⟩ t ⟨zero_le, ht'⟩ hdist
    rw [Real.dist_eq] at hlt
    exact hlt.le
  linarith

private lemma measurable_pathModulus_of_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Y : ℝ≥0 → Ω → ℝ} (hY_meas : ∀ t : ℝ≥0, Measurable (Y t))
    (hY_cont : ∀ ω, Continuous (Y · ω)) (T : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) :
    Measurable (fun ω ↦ pathModulus (Y · ω) T δ) := by
  let D : Set (ℝ≥0 × ℝ≥0) :=
    {p | p.1 ≤ T} ∩ ({p | p.2 ≤ T} ∩ {p | |(p.1 : ℝ) - (p.2 : ℝ)| ≤ δ})
  have hD_closed : IsClosed D := by
    dsimp only [D]
    exact (isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_le (continuous_abs.comp
          ((NNReal.continuous_coe.comp continuous_fst).sub
            (NNReal.continuous_coe.comp continuous_snd))) continuous_const))
  have hD_compact : IsCompact D :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hD_closed fun p hp ↦
      ⟨⟨zero_le, hp.1⟩, ⟨zero_le, hp.2.1⟩⟩
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD_compact
  have : Nonempty D :=
    ⟨⟨(0, 0), (zero_le : (0 : ℝ≥0) ≤ T), (zero_le : (0 : ℝ≥0) ≤ T), by simp [hδ]⟩⟩
  let seq : ℕ → D := TopologicalSpace.denseSeq D
  have hdense : DenseRange seq := TopologicalSpace.denseRange_denseSeq D
  have hsup_eq : (fun ω ↦ pathModulus (Y · ω) T δ) =
      fun ω ↦ (⨆ n : ℕ, ENNReal.ofReal |Y (seq n).1.1 ω - Y (seq n).1.2 ω|).toReal := by
    ext ω
    have hcont_p : Continuous (fun p : D ↦ |Y p.1.1 ω - Y p.1.2 ω|) :=
      continuous_abs.comp
        (((hY_cont ω).comp (continuous_fst.comp continuous_subtype_val)).sub
          ((hY_cont ω).comp (continuous_snd.comp continuous_subtype_val)))
    obtain ⟨_, ⟨⟨⟨s₀, t₀⟩, hs₀, ht₀, hst₀⟩, rfl⟩, hp₀⟩ :=
      (isCompact_range hcont_p).exists_isGreatest (range_nonempty _)
    have hsSup : pathModulus (Y · ω) T δ = |Y s₀ ω - Y t₀ ω| := by
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨0, ⟨0, 0, zero_le, zero_le, by simp [hδ], by simp⟩⟩ ?_
        rintro d ⟨s, t, hs, ht, hst, rfl⟩
        exact hp₀ ⟨⟨(s, t), hs, ht, hst⟩, rfl⟩
      · exact le_csSup (bddAbove_pathModulus_set _ (hY_cont ω) T δ)
          ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
    have htop_ne : (⨆ n : ℕ, ENNReal.ofReal |Y (seq n).1.1 ω - Y (seq n).1.2 ω|) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hp₀ ⟨seq n, rfl⟩))
    have hiSup_N : (⨆ n : ℕ, ENNReal.ofReal |Y (seq n).1.1 ω - Y (seq n).1.2 ω|) =
        ENNReal.ofReal |Y s₀ ω - Y t₀ ω| := by
      refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hp₀ ⟨seq n, rfl⟩)) ?_
      rw [ENNReal.ofReal_le_iff_le_toReal htop_ne]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hcont_at := hcont_p.continuousAt (x := ⟨(s₀, t₀), hs₀, ht₀, hst₀⟩)
      rw [Metric.continuousAt_iff] at hcont_at
      obtain ⟨δ', hδ'_pos, hδ'⟩ := hcont_at ε hε
      obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hdense ⟨(s₀, t₀), hs₀, ht₀, hst₀⟩ δ' hδ'_pos
      rw [dist_comm] at hn
      have hdist := hδ' hn
      rw [Real.dist_eq, abs_sub_lt_iff] at hdist
      have hle_n : ENNReal.ofReal |Y (seq n).1.1 ω - Y (seq n).1.2 ω| ≤
          ⨆ k : ℕ, ENNReal.ofReal |Y (seq k).1.1 ω - Y (seq k).1.2 ω| :=
        le_iSup (fun k : ℕ ↦ ENNReal.ofReal |Y (seq k).1.1 ω - Y (seq k).1.2 ω|) n
      have htoReal := ENNReal.toReal_mono htop_ne hle_n
      rw [ENNReal.toReal_ofReal (abs_nonneg _)] at htoReal
      linarith
    rw [hsSup, hiSup_N, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [hsup_eq]
  exact Measurable.ennreal_toReal
    (Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((hY_meas (seq n).1.1).sub (hY_meas (seq n).1.2))))

private lemma integral_finset_range_eq_sum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (f : ℕ → Ω → ℝ) (N : ℕ) (hf : ∀ k < N, Integrable (f k) P) :
    (∑ k ∈ Finset.range N, ∫ ω, f k ω ∂P) = ∫ ω, (∑ k ∈ Finset.range N, f k ω) ∂P := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hsum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range m, f k ω) P := by
      have hf' : ∀ k < m, Integrable (f k) P := fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
      clear ih hf
      induction m with
      | zero => simp
      | succ j ihj =>
        have h1 := (ihj fun k hk ↦ hf' k (Nat.lt_succ_of_lt hk)).add (hf' j (Nat.lt_succ_self j))
        have heq : ((fun ω ↦ ∑ k ∈ Finset.range j, f k ω) + f j) =
            fun ω ↦ ∑ k ∈ Finset.range (j + 1), f k ω := by
          ext ω; simp [Finset.sum_range_succ]
        rwa [heq] at h1
    rw [Finset.sum_range_succ, ih (fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)),
      ← integral_add hsum_int (hf m (Nat.lt_succ_self m))]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [Finset.sum_range_succ]

/-- Martingale and normal-reflection optional sampling identity for `valueCase2`: for any stopping
time `τ ≤ drawdownTime`, $\mathbb{E}_{x,\overline{x}}[e^{-r(\tau \wedge \tau^+_{\log K + c})}
\mathrm{valueCase2}(X_{\tau \wedge \tau^+_{\log K + c}}, \overline{X}_{\tau \wedge
\tau^+_{\log K + c}})] = \mathrm{valueCase2}(x, \overline{x})$. -/
theorem integral_stopped_exp_neg_mul_valueCase2_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c)
    (hxx : x ≤ xbar) (hxc : xbar - c ≤ x) (hxk : xbar ≤ Real.log K + c)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hτ_le : ∀ ω, τ ω ≤ drawdownTime x xbar r σ c B ω) :
    ∫ ω, stoppedValueReal
      (fun t ω' ↦ Real.exp (-r * (t : ℝ)) *
        valueCase2 r σ K c (logPrice x r σ B t ω') (runningMaxLogPrice x xbar r σ B t ω'))
      (fun ω' ↦ min (τ ω') (upperHitTime (driftWiener r σ B) x (Real.log K + c) ω')) ω ∂P =
      valueCase2 r σ K c x xbar := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let X : ℝ≥0 → Ω → ℝ := logPrice x r σ B
  let M : ℝ≥0 → Ω → ℝ := runningMaxLogPrice x xbar r σ B
  let a₀ : ℝ := xbar - c
  let b₀ : ℝ := Real.log K + c
  have hab : a₀ ≤ b₀ := by dsimp only [a₀, b₀]; linarith
  have hX_cont : ∀ ω, Continuous (X · ω) := fun ω ↦ continuous_logPrice x r σ (hcont ω)
  have hM_cont : ∀ ω, Continuous (M · ω) := fun ω ↦
    continuous_runningMaxLogPrice x xbar r σ (hcont ω)
  have hX_ad : Adapted ℱ X := adapted_logPrice x r σ hB.adapted
  have hM_ad : Adapted ℱ M := adapted_runningMaxLogPrice x xbar r σ hB.adapted hcont
  let τU : Ω → WithTop ℝ≥0 := upperHitTime (driftWiener r σ B) x b₀
  have hτU_st : IsStoppingTime ℱ τU :=
    isStoppingTime_upperHitTime (adapted_driftWiener r σ hB.adapted)
      (fun ω ↦ continuous_driftWiener r σ (hcont ω)) x b₀
  let ρ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ ω) (τU ω)
  have hρ_st : IsStoppingTime ℱ ρ := hτ.min hτU_st
  have hρ_fin : ∀ᵐ ω ∂P, ρ ω < ⊤ := by
    have hdd_fin := ae_min_drawdownTime_upperHitTime_lt_top (c := c) (r := r) hB hcont hσ hxx hxk
    exact hdd_fin.mono fun ω hω ↦ (min_le_min_right _ (hτ_le ω)).trans_lt hω
  have hbox_le : ∀ {ω : Ω}, B 0 ω = 0 → ∀ {t : ℝ≥0}, (t : WithTop ℝ≥0) ≤ ρ ω →
      X t ω ∈ Icc a₀ b₀ ∧ M t ω ∈ Icc a₀ b₀ := by
    intro ω hB0 t ht
    have hW0 : driftWiener r σ B 0 ω = 0 := by simp [driftWiener_apply, hB0]
    have ht_dd : (t : WithTop ℝ≥0) ≤ drawdownTime x xbar r σ c B ω :=
      (ht.trans (min_le_left _ _)).trans (hτ_le ω)
    have ht_U : (t : WithTop ℝ≥0) ≤ τU ω := ht.trans (min_le_right _ _)
    have hM_ge_xbar : xbar ≤ M t ω := by
      dsimp only [M]; rw [runningMaxLogPrice_apply]; exact le_max_left _ _
    have hX_ge_Mc : M t ω - c ≤ X t ω :=
      le_logPrice_of_le_drawdownTime x xbar r σ c (hcont ω) hB0 hxx hxc ht_dd
    have hX_le_b : X t ω ≤ b₀ := by
      dsimp only [X]
      rw [logPrice_eq_add_driftWiener]
      exact add_le_of_le_upperHitTime (continuous_driftWiener r σ (hcont ω)) hW0
        (hxx.trans hxk) ht_U
    have hM_le_b : M t ω ≤ b₀ := by
      dsimp only [M]
      rw [runningMaxLogPrice_apply, max_le_iff]
      refine ⟨hxk, ?_⟩
      obtain ⟨v, hv, hv_eq⟩ := exists_mem_Icc_eq_processRunningMax (hX_cont ω) t
      rw [← hv_eq]; dsimp only [X]; rw [logPrice_eq_add_driftWiener]
      exact add_le_of_le_upperHitTime (continuous_driftWiener r σ (hcont ω)) hW0
        (hxx.trans hxk) ((WithTop.coe_le_coe.mpr hv.2).trans ht_U)
    refine ⟨⟨by dsimp only [a₀]; linarith, hX_le_b⟩, ⟨by dsimp only [a₀]; linarith, hM_le_b⟩⟩
  let A_coeff : ℝ → ℝ := valueCase2ExpCoeff r σ K c
  let B_coeff : ℝ → ℝ := valueCase2GammaCoeff r σ K c
  have hA_cont : Continuous A_coeff := (contDiff_valueCase2ExpCoeff r σ K c).continuous
  have hB_cont : Continuous B_coeff := (contDiff_valueCase2GammaCoeff r σ K c).continuous
  obtain ⟨CA, hCA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont.continuousOn
  obtain ⟨CB, hCB⟩ := isCompact_Icc.exists_bound_of_continuousOn hB_cont.continuousOn
  let C_A : ℝ := max CA 0
  let C_B : ℝ := max CB 0
  obtain ⟨L₁, hL₁_nn, hL₁⟩ :=
    lipschitz_deriv_valueCase2_xbar (K := K) hr hσ hc (a₀ := a₀) (b₀ := b₀)
  let clamp : ℝ → ℝ := fun m ↦ max a₀ (min b₀ m)
  have hclamp_mem : ∀ m : ℝ, clamp m ∈ Icc a₀ b₀ := fun m ↦
    ⟨le_max_left a₀ _, max_le hab (min_le_left b₀ m)⟩
  have hclamp_eq : ∀ {m : ℝ}, m ∈ Icc a₀ b₀ → clamp m = m := fun hm ↦ by
    dsimp only [clamp]
    rw [min_eq_right hm.2, max_eq_right hm.1]
  have hA_bdd : ∀ m : ℝ, |A_coeff (clamp m)| ≤ C_A := fun m ↦
    le_trans (by simpa [Real.norm_eq_abs] using hCA (clamp m) (hclamp_mem m)) (le_max_left _ _)
  have hB_bdd : ∀ m : ℝ, |B_coeff (clamp m)| ≤ C_B := fun m ↦
    le_trans (by simpa [Real.norm_eq_abs] using hCB (clamp m) (hclamp_mem m)) (le_max_left _ _)
  have hV2_cont : Continuous (fun p : ℝ × ℝ ↦ valueCase2 r σ K c p.1 p.2) :=
    (contDiff_two_valueCase2 r σ K c).continuous
  obtain ⟨CV2, hCV2⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hV2_cont.continuousOn
  let C_V : ℝ := max CV2 0
  have hV2_bdd : ∀ {y m : ℝ}, y ∈ Icc a₀ b₀ → m ∈ Icc a₀ b₀ →
      |valueCase2 r σ K c y m| ≤ C_V := fun {y m} hy hm ↦
    le_trans (by simpa [Real.norm_eq_abs] using hCV2 (y, m) ⟨hy, hm⟩) (le_max_left _ _)
  let F : ℝ≥0 → Ω → ℝ := fun t ω ↦
    Real.exp (-r * (t : ℝ)) * valueCase2 r σ K c (X t ω) (M t ω)
  have hF_cont : ∀ ω, Continuous (F · ω) := fun ω ↦
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (hV2_cont.comp ((hX_cont ω).prodMk (hM_cont ω)))
  have hF_meas : ∀ t : ℝ≥0, Measurable (F t) := fun t ↦
    measurable_const.mul (hV2_cont.measurable.comp
      (((hX_ad t).mono (ℱ.le t) le_rfl).prodMk ((hM_ad t).mono (ℱ.le t) le_rfl)))
  let ℱc : Filtration ℝ≥0 mΩ := ⟨fun _ ↦ mΩ, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hF_prog : IsStronglyProgressive ℱc F :=
    StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t ↦ (hF_meas t).stronglyMeasurable) hF_cont
  have hM_prog : IsStronglyProgressive ℱc M :=
    StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t ↦ ((hM_ad t).mono (ℱ.le t) le_rfl).stronglyMeasurable) hM_cont
  have hX_prog : IsStronglyProgressive ℱc X :=
    StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t ↦ ((hX_ad t).mono (ℱ.le t) le_rfl).stronglyMeasurable) hX_cont
  have hρ_stc : IsStoppingTime ℱc ρ := fun t ↦ ℱ.le t _ (hρ_st t)
  let Xstop : ℝ≥0 → Ω → ℝ := stoppedProcess X ρ
  have hXstop_cont : ∀ ω, Continuous (Xstop · ω) := fun ω ↦ by
    cases hρw : ρ ω with
    | top =>
      have heq : (fun t ↦ Xstop t ω) = fun t ↦ X t ω := by
        ext t; dsimp only [Xstop]; rw [stoppedProcess_eq_of_le (hρw ▸ le_top)]
      rw [heq]; exact hX_cont ω
    | coe u =>
      have heq : (fun t ↦ Xstop t ω) = fun t ↦ X (min t u) ω := by
        ext t; dsimp only [Xstop]
        rcases le_total t u with htu | hut
        · rw [stoppedProcess_eq_of_le (hρw ▸ WithTop.coe_le_coe.mpr htu), min_eq_left htu]
        · rw [stoppedProcess_eq_of_ge (hρw ▸ WithTop.coe_le_coe.mpr hut),
            show (ρ ω).untopA = u by rw [hρw]; rfl, min_eq_right hut]
      rw [heq]; exact (hX_cont ω).comp (continuous_id.min continuous_const)
  have hXstop_meas : ∀ t : ℝ≥0, Measurable (Xstop t) := fun t ↦ by
    have hst : IsStoppingTime ℱc (fun ω ↦ min (ρ ω) (t : WithTop ℝ≥0)) :=
      hρ_stc.min (isStoppingTime_const ℱc t)
    have hm := (measurable_stoppedValue hX_prog hst).mono hst.measurableSpace_le le_rfl
    have heq : Xstop t = stoppedValue X (fun ω ↦ min (ρ ω) (t : WithTop ℝ≥0)) := by
      ext ω
      by_cases hle : (t : WithTop ℝ≥0) ≤ ρ ω
      · have hmin : min (ρ ω) (t : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := min_eq_right hle
        change stoppedProcess X ρ t ω = X (min (ρ ω) (t : WithTop ℝ≥0)).untopA ω
        rw [hmin, stoppedProcess_eq_of_le hle]; rfl
      · have hlt := lt_of_not_ge hle
        have hmin : min (ρ ω) (t : WithTop ℝ≥0) = ρ ω := min_eq_left hlt.le
        change stoppedProcess X ρ t ω = X (min (ρ ω) (t : WithTop ℝ≥0)).untopA ω
        rw [hmin, stoppedProcess_eq_of_ge hlt.le]
    rwa [heq]
  have hXstop_ab : ∀ {ω : Ω}, B 0 ω = 0 → ∀ t : ℝ≥0, Xstop t ω ∈ Icc a₀ b₀ := by
    intro ω hB0 t
    dsimp only [Xstop]
    by_cases hle : (t : WithTop ℝ≥0) ≤ ρ ω
    · rw [stoppedProcess_eq_of_le hle]; exact (hbox_le hB0 hle).1
    · cases hρw : ρ ω with
      | top => exact absurd (hρw ▸ le_top) hle
      | coe u =>
        rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le, show (ρ ω).untopA = u by rw [hρw]; rfl]
        exact (hbox_le hB0 (hρw ▸ le_rfl)).1
  have hmod_le_ba : ∀ {ω : Ω}, B 0 ω = 0 → ∀ (T : ℝ≥0) {δ : ℝ}, 0 ≤ δ →
      pathModulus (Xstop · ω) T δ ≤ b₀ - a₀ := by
    intro ω hB0 T δ hδ
    refine csSup_le ⟨0, ⟨0, 0, zero_le, zero_le, by simp [hδ], by simp⟩⟩ ?_
    rintro d ⟨s, t, _, _, _, rfl⟩
    have hs := hXstop_ab hB0 s; have ht := hXstop_ab hB0 t
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hT_eq : ∀ T : ℝ≥0,
      ∫ ω, stoppedValueReal F (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω ∂P =
        valueCase2 r σ K c x xbar := by
    intro T
    let M1 := expPriceMartingale x r σ B
    let M2 := gammaExpPriceMartingale x r σ B
    have hM1 : Martingale M1 ℱ P := martingale_expPriceMartingale hB x r σ
    have hM2 : Martingale M2 ℱ P := martingale_gammaExpPriceMartingale hB x r hσ
    have hM1_cont : ∀ ω, Continuous (M1 · ω) := fun ω ↦ by
      dsimp only [M1]; simp_rw [funext fun t ↦ expPriceMartingale_apply x r σ B t ω]
      exact Real.continuous_exp.comp ((continuous_const.mul NNReal.continuous_coe).add (hX_cont ω))
    have hM2_cont : ∀ ω, Continuous (M2 · ω) := fun ω ↦ by
      dsimp only [M2]; simp_rw [funext fun t ↦ gammaExpPriceMartingale_apply x r σ B t ω]
      exact Real.continuous_exp.comp ((continuous_const.mul NNReal.continuous_coe).add
        (continuous_const.mul (hX_cont ω)))
    obtain ⟨Z1, hZ1_int, hZ1_dom⟩ := exists_integrable_bound_exponentialMartingale hB hcont σ T
    obtain ⟨Z2, hZ2_int, hZ2_dom⟩ :=
      exists_integrable_bound_exponentialMartingale hB hcont (scaleGamma r σ * σ) T
    let Y1 : Ω → ℝ := fun ω ↦ Real.exp x * Z1 ω
    let Y2 : Ω → ℝ := fun ω ↦ Real.exp (scaleGamma r σ * x) * Z2 ω
    have hY1_int : Integrable Y1 P := hZ1_int.const_mul _
    have hY2_int : Integrable Y2 P := hZ2_int.const_mul _
    have hY1_dom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |M1 t ω| ≤ Y1 ω := by
      filter_upwards [hZ1_dom] with ω hω t ht
      dsimp only [M1, Y1]
      rw [expPriceMartingale_eq_mul_exponentialMartingale, abs_mul,
        abs_of_pos (Real.exp_pos x)]
      exact mul_le_mul_of_nonneg_left (hω t ht) (Real.exp_pos x).le
    have hY2_dom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |M2 t ω| ≤ Y2 ω := by
      filter_upwards [hZ2_dom] with ω hω t ht
      dsimp only [M2, Y2]
      rw [gammaExpPriceMartingale_eq_mul_exponentialMartingale hσ, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hω t ht) (Real.exp_pos _).le
    have hstop_int : ∀ τ' : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ' →
        (∀ ω, τ' ω ≤ min (ρ ω) (T : WithTop ℝ≥0)) →
        Integrable (stoppedValueReal F τ') P := by
      intro τ' hτ' hle'
      have hτ'_st : IsStoppingTime ℱc τ' := fun t ↦ ℱ.le t _ (hτ' t)
      have hm1 : Measurable (stoppedValue F τ') :=
        (measurable_stoppedValue hF_prog hτ'_st).mono hτ'_st.measurableSpace_le le_rfl
      have hfin_all : ∀ ω, τ' ω < ⊤ := fun ω ↦
        (hle' ω).trans_lt ((min_le_right _ _).trans_lt (WithTop.coe_lt_top T))
      have heq : stoppedValueReal F τ' = stoppedValue F τ' := by
        ext ω; exact stoppedValueReal_eq_stoppedValue_of_ne_top F τ' (hfin_all ω).ne
      rw [heq]
      refine (integrable_const C_V).mono' hm1.aestronglyMeasurable ?_
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
      cases hval : τ' ω with
      | top => exact absurd hval (hfin_all ω).ne
      | coe u =>
        have hu_le : (u : WithTop ℝ≥0) ≤ ρ ω := (hval ▸ hle' ω).trans (min_le_left _ _)
        obtain ⟨hXu, hMu⟩ := hbox_le hB0 hu_le
        have huntop : (τ' ω).untopA = u := by rw [hval]; rfl
        rw [Real.norm_eq_abs]; dsimp only [stoppedValue, F]; rw [huntop]
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (-r * (u : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [u.coe_nonneg])
        calc Real.exp (-r * (u : ℝ)) * |valueCase2 r σ K c (X u ω) (M u ω)|
            ≤ 1 * C_V := mul_le_mul hexp_le (hV2_bdd hXu hMu) (abs_nonneg _) zero_le_one
          _ = C_V := one_mul C_V
    have hprod_int : ∀ {τ₁ τ₂ : Ω → WithTop ℝ≥0} (hτ₁ : IsStoppingTime ℱ τ₁)
        (hτ₂ : IsStoppingTime ℱ τ₂) (hle₁ : ∀ ω, τ₁ ω ≤ min (ρ ω) (T : WithTop ℝ≥0))
        (hle₂ : ∀ ω, τ₂ ω ≤ min (ρ ω) (T : WithTop ℝ≥0)) (hle₁₂ : ∀ ω, τ₁ ω ≤ τ₂ ω) {δ : ℝ}
        (hδ : 0 ≤ δ),
        Integrable
          (fun ω ↦ pathModulus (Xstop · ω) T δ * (M (τ₂ ω).untopA ω - M (τ₁ ω).untopA ω)) P := by
      intro τ₁ τ₂ hτ₁ hτ₂ hle₁ hle₂ hle₁₂ δ hδ
      have hτ₁_stc : IsStoppingTime ℱc τ₁ := fun t ↦ ℱ.le t _ (hτ₁ t)
      have hτ₂_stc : IsStoppingTime ℱc τ₂ := fun t ↦ ℱ.le t _ (hτ₂ t)
      have hm_M1 : Measurable (fun ω ↦ M (τ₂ ω).untopA ω) :=
        (measurable_stoppedValue hM_prog hτ₂_stc).mono hτ₂_stc.measurableSpace_le le_rfl
      have hm_M0 : Measurable (fun ω ↦ M (τ₁ ω).untopA ω) :=
        (measurable_stoppedValue hM_prog hτ₁_stc).mono hτ₁_stc.measurableSpace_le le_rfl
      have hmod_meas := measurable_pathModulus_of_measurable hXstop_meas hXstop_cont T hδ
      refine (integrable_const ((b₀ - a₀) * (b₀ - a₀))).mono'
        ((hmod_meas.mul (hm_M1.sub hm_M0)).aestronglyMeasurable) ?_
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
      have hfin₁ : τ₁ ω < ⊤ :=
        (hle₁ ω).trans_lt ((min_le_right _ _).trans_lt (WithTop.coe_lt_top T))
      have hfin₂ : τ₂ ω < ⊤ :=
        (hle₂ ω).trans_lt ((min_le_right _ _).trans_lt (WithTop.coe_lt_top T))
      have hu1_le_ρ : (((τ₁ ω).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ ρ ω := by
        cases hval : τ₁ ω with
        | top => exact absurd hval hfin₁.ne
        | coe u =>
          have h1 : (u : WithTop ℝ≥0) = τ₁ ω := hval.symm
          change (u : WithTop ℝ≥0) ≤ ρ ω; rw [h1]; exact (hle₁ ω).trans (min_le_left _ _)
      have hu2_le_ρ : (((τ₂ ω).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ ρ ω := by
        cases hval : τ₂ ω with
        | top => exact absurd hval hfin₂.ne
        | coe u =>
          have h1 : (u : WithTop ℝ≥0) = τ₂ ω := hval.symm
          change (u : WithTop ℝ≥0) ≤ ρ ω; rw [h1]; exact (hle₂ ω).trans (min_le_left _ _)
      obtain ⟨_, hMu1⟩ := hbox_le hB0 hu1_le_ρ
      obtain ⟨_, hMu2⟩ := hbox_le hB0 hu2_le_ρ
      have hu12 : (τ₁ ω).untopA ≤ (τ₂ ω).untopA := by
        cases h1 : τ₁ ω <;> cases h2 : τ₂ ω
        · exact le_rfl
        · exact absurd h1 hfin₁.ne
        · exact absurd h2 hfin₂.ne
        · have hle := hle₁₂ ω
          rw [h1, h2, WithTop.coe_le_coe] at hle; exact hle
      have hM_diff_nn : 0 ≤ M (τ₂ ω).untopA ω - M (τ₁ ω).untopA ω := by
        dsimp only [M]
        rw [runningMaxLogPrice_apply, runningMaxLogPrice_apply]
        have hsub_le : processRunningMax X (τ₁ ω).untopA ω ≤
            processRunningMax X (τ₂ ω).untopA ω := by
          obtain ⟨v, hv, hv_eq⟩ := exists_mem_Icc_eq_processRunningMax (hX_cont ω) (τ₁ ω).untopA
          rw [← hv_eq]
          exact le_processRunningMax_of_mem_Icc (hX_cont ω) ⟨hv.1, hv.2.trans hu12⟩
        linarith [max_le_max (le_refl xbar) hsub_le]
      have hM_diff_le : M (τ₂ ω).untopA ω - M (τ₁ ω).untopA ω ≤ b₀ - a₀ := by
        linarith [hMu1.1, hMu2.2]
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (pathModulus_nonneg _ (hXstop_cont ω) T hδ) hM_diff_nn)]
      exact mul_le_mul (hmod_le_ba hB0 T hδ) hM_diff_le hM_diff_nn (sub_nonneg.mpr hab)
    have hstep_bound : ∀ (n : ℕ) (k : ℕ), k < n + 1 →
        let N := n + 1
        let tk := gridTime T N k
        let tk1 := gridTime T N (k + 1)
        let ρk : Ω → WithTop ℝ≥0 := fun ω ↦ min (ρ ω) (tk : WithTop ℝ≥0)
        let ρk1 : Ω → WithTop ℝ≥0 := fun ω ↦ min (ρ ω) (tk1 : WithTop ℝ≥0)
        |∫ ω, stoppedValueReal F ρk1 ω ∂P - ∫ ω, stoppedValueReal F ρk ω ∂P| ≤
          2 * L₁ * ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) *
            (M (ρk1 ω).untopA ω - M (ρk ω).untopA ω) ∂P := by
      intro n k hk N tk tk1 ρk ρk1
      have hN_pos : 0 < N := Nat.succ_pos n
      have htk_le_tk1 : tk ≤ tk1 := gridTime_mono T N (Nat.le_succ k)
      have htk1_le_T : tk1 ≤ T :=
        (gridTime_mono T N (Nat.succ_le_of_lt hk)).trans_eq (gridTime_self T hN_pos)
      have htk_le_T : tk ≤ T := htk_le_tk1.trans htk1_le_T
      have hρk_st : IsStoppingTime ℱ ρk := hρ_st.min (isStoppingTime_const ℱ tk)
      have hρk1_st : IsStoppingTime ℱ ρk1 := hρ_st.min (isStoppingTime_const ℱ tk1)
      have hρk_le_minT : ∀ ω, ρk ω ≤ min (ρ ω) (T : WithTop ℝ≥0) := fun ω ↦
        min_le_min_left _ (WithTop.coe_le_coe.mpr htk_le_T)
      have hρk1_le_minT : ∀ ω, ρk1 ω ≤ min (ρ ω) (T : WithTop ℝ≥0) := fun ω ↦
        min_le_min_left _ (WithTop.coe_le_coe.mpr htk1_le_T)
      have hρk_fin : ∀ ω, ρk ω < ⊤ := fun ω ↦
        (min_le_right _ _).trans_lt (WithTop.coe_lt_top tk)
      have hρk1_fin : ∀ ω, ρk1 ω < ⊤ := fun ω ↦
        (min_le_right _ _).trans_lt (WithTop.coe_lt_top tk1)
      have hM_ρk_meas : Measurable[ℱ tk] (fun ω ↦ M (ρk ω).untopA ω) := by
        have hM_prog_F : IsStronglyProgressive ℱ M :=
          StronglyAdapted.isStronglyProgressive_of_continuous
            (fun t ↦ (hM_ad t).stronglyMeasurable) hM_cont
        have hm_sub : Measurable[hρk_st.measurableSpace] (stoppedValue M ρk) :=
          measurable_stoppedValue hM_prog_F hρk_st
        intro S hS
        have h1 := (hm_sub hS).2 tk
        have hset : (stoppedValue M ρk ⁻¹' S) ∩ {ω | ρk ω ≤ (tk : WithTop ℝ≥0)} =
            stoppedValue M ρk ⁻¹' S :=
          Set.inter_eq_left.mpr fun ω _ ↦ min_le_right (ρ ω) (tk : WithTop ℝ≥0)
        rwa [hset] at h1
      let G : Ω → ℝ := fun ω ↦
        Real.exp (-r * ((ρk1 ω).untopA : ℝ)) *
          valueCase2 r σ K c (X (ρk1 ω).untopA ω) (clamp (M (ρk ω).untopA ω))
      have hG_int : Integrable G P := by
        have hρk1_stc : IsStoppingTime ℱc ρk1 := fun t ↦ ℱ.le t _ (hρk1_st t)
        have hm_X : Measurable (stoppedValue X ρk1) :=
          (measurable_stoppedValue hX_prog hρk1_stc).mono hρk1_stc.measurableSpace_le le_rfl
        have hm_u : Measurable (fun ω ↦ (ρk1 ω).untopA) := by
          have heq : (fun ω ↦ (ρk1 ω).untopA) = fun ω ↦ (ρk1 ω).untopD 0 := by
            ext ω
            cases hval : ρk1 ω with
            | top => exact absurd hval (hρk1_fin ω).ne
            | coe u => rfl
          rw [heq]; exact hρk1_stc.measurable'.untopD 0
        have hm_G : Measurable G :=
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul (NNReal.continuous_coe.measurable.comp hm_u))).mul
            (hV2_cont.measurable.comp
              (hm_X.prodMk
                ((continuous_const.max (continuous_const.min continuous_id)).measurable.comp
                  (hM_ρk_meas.mono (ℱ.le tk) le_rfl))))
        refine (integrable_const C_V).mono' hm_G.aestronglyMeasurable ?_
        filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
        have hu1_le : (((ρk1 ω).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ ρ ω := by
          cases hval : ρk1 ω with
          | top => exact absurd hval (hρk1_fin ω).ne
          | coe u =>
            have h1 : (u : WithTop ℝ≥0) = ρk1 ω := hval.symm
            change (u : WithTop ℝ≥0) ≤ ρ ω; rw [h1]; exact min_le_left _ _
        obtain ⟨hXu1, _⟩ := hbox_le hB0 hu1_le
        dsimp only [G]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (-r * ((ρk1 ω).untopA : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [((ρk1 ω).untopA).coe_nonneg])
        calc Real.exp (-r * ((ρk1 ω).untopA : ℝ)) *
              |valueCase2 r σ K c (X (ρk1 ω).untopA ω) (clamp (M (ρk ω).untopA ω))|
            ≤ 1 * C_V := mul_le_mul hexp_le
              (hV2_bdd hXu1 (hclamp_mem _)) (abs_nonneg _) zero_le_one
          _ = C_V := one_mul C_V
      have hG_eq_Fk : ∫ ω, G ω ∂P = ∫ ω, stoppedValueReal F ρk ω ∂P := by
        let A0 : Set Ω := {ω | ρ ω ≤ (tk : WithTop ℝ≥0)}
        have hA0 : MeasurableSet[ℱ tk] A0 := hρ_st tk
        have hA0_int : ∫ ω in A0, G ω ∂P = ∫ ω in A0, stoppedValueReal F ρk ω ∂P := by
          refine setIntegral_congr_ae (ℱ.le tk A0 hA0) ?_
          filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0 hω
          have hρ_le_tk : ρ ω ≤ (tk : WithTop ℝ≥0) := hω
          have hρ_le_tk1 : ρ ω ≤ (tk1 : WithTop ℝ≥0) :=
            hρ_le_tk.trans (WithTop.coe_le_coe.mpr htk_le_tk1)
          have hρk_eq : ρk ω = ρ ω := min_eq_left hρ_le_tk
          have hρk1_eq : ρk1 ω = ρ ω := min_eq_left hρ_le_tk1
          have hu_eq : (ρk1 ω).untopA = (ρk ω).untopA := by rw [hρk1_eq, hρk_eq]
          have hρk_coe : ρk ω = ↑((ρk ω).untopA) := by
            cases hval : ρk ω with
            | top => exact absurd hval (hρk_fin ω).ne
            | coe u => rfl
          have hu_le : (((ρk ω).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ ρ ω := by
            rw [← hρk_coe]; exact min_le_left _ _
          obtain ⟨_, hMu⟩ := hbox_le hB0 hu_le
          dsimp only [G]
          rw [hu_eq, hclamp_eq hMu, stoppedValueReal_coe F ρk hρk_coe]
        let ξ1 : Ω → ℝ := fun ω ↦ A_coeff (clamp (M (ρk ω).untopA ω))
        let ξ2 : Ω → ℝ := fun ω ↦ B_coeff (clamp (M (ρk ω).untopA ω))
        have hξ1_m : StronglyMeasurable[ℱ tk] ξ1 :=
          (hA_cont.comp
            (continuous_const.max (continuous_const.min continuous_id))).comp_stronglyMeasurable
            hM_ρk_meas.stronglyMeasurable
        have hξ2_m : StronglyMeasurable[ℱ tk] ξ2 :=
          (hB_cont.comp
            (continuous_const.max (continuous_const.min continuous_id))).comp_stronglyMeasurable
            hM_ρk_meas.stronglyMeasurable
        let τ_jump : Ω → WithTop ℝ≥0 := fun ω ↦ max (tk : WithTop ℝ≥0) (ρ ω)
        have hτ_jump_st : IsStoppingTime ℱ τ_jump := (isStoppingTime_const ℱ tk).max hρ_st
        have htk_le_jump : ∀ ω, (tk : WithTop ℝ≥0) ≤ τ_jump ω := fun _ ↦ le_max_left _ _
        have hA0c_G : ∫ ω in A0ᶜ, G ω ∂P =
            ∫ ω in A0ᶜ, (ξ1 ω * M1 tk ω + ξ2 ω * M2 tk ω) ∂P := by
          have hG_eq_sum : EqOn G
              (fun ω ↦ ξ1 ω * stoppedValue M1 (fun ω' ↦ min (τ_jump ω') (tk1 : WithTop ℝ≥0)) ω +
                ξ2 ω * stoppedValue M2 (fun ω' ↦ min (τ_jump ω') (tk1 : WithTop ℝ≥0)) ω) A0ᶜ := by
            intro ω hω
            have htk_le_ρ : (tk : WithTop ℝ≥0) ≤ ρ ω := (not_le.mp hω).le
            have hmin_eq : min (τ_jump ω) (tk1 : WithTop ℝ≥0) = ρk1 ω := by
              dsimp only [τ_jump, ρk1]
              rw [max_eq_right htk_le_ρ, min_comm]
            have hu_eq : (min (τ_jump ω) (tk1 : WithTop ℝ≥0)).untopA = (ρk1 ω).untopA :=
              congrArg WithTop.untopA hmin_eq
            dsimp only [G, ξ1, ξ2]
            rw [valueCase2_eq_exp_add_gammaExp hr hσ hc]
            change Real.exp (-r * ((ρk1 ω).untopA : ℝ)) *
                (A_coeff (clamp (M (ρk ω).untopA ω)) * Real.exp (X (ρk1 ω).untopA ω) +
                  B_coeff (clamp (M (ρk ω).untopA ω)) *
                    Real.exp (scaleGamma r σ * X (ρk1 ω).untopA ω)) =
              A_coeff (clamp (M (ρk ω).untopA ω)) *
                  M1 (min (τ_jump ω) (tk1 : WithTop ℝ≥0)).untopA ω +
                B_coeff (clamp (M (ρk ω).untopA ω)) *
                  M2 (min (τ_jump ω) (tk1 : WithTop ℝ≥0)).untopA ω
            rw [hu_eq]
            dsimp only [M1, M2, X]
            rw [expPriceMartingale_apply, gammaExpPriceMartingale_apply, neg_mul,
              Real.exp_add, Real.exp_add]
            ring
          have h1 := setIntegral_mul_martingale_stopped_eq hM1 hM1_cont htk_le_tk1 hτ_jump_st
            htk_le_jump hY1_int (hY1_dom.mono fun ω hω t ht ↦ hω t (ht.trans htk1_le_T))
            hA0.compl hξ1_m (fun ω ↦ hA_bdd _)
          have h2 := setIntegral_mul_martingale_stopped_eq hM2 hM2_cont htk_le_tk1 hτ_jump_st
            htk_le_jump hY2_int (hY2_dom.mono fun ω hω t ht ↦ hω t (ht.trans htk1_le_T))
            hA0.compl hξ2_m (fun ω ↦ hB_bdd _)
          have hi1 : IntegrableOn
              (fun ω ↦ ξ1 ω * stoppedValue M1 (fun ω' ↦ min (τ_jump ω') (tk1 : WithTop ℝ≥0)) ω)
              A0ᶜ P := by
            let σs : Ω → WithTop ℝ≥0 := fun _ ↦ (tk : WithTop ℝ≥0)
            have hσs : IsStoppingTime ℱ σs := isStoppingTime_const ℱ tk
            have hu : MeasurableSet[hσs.measurableSpace] Set.univ :=
              ⟨MeasurableSet.univ, fun t ↦ by rw [Set.univ_inter]; exact hσs.measurableSet_le t⟩
            have hM1_st : Integrable
                (stoppedValue M1 (fun ω' ↦ min (τ_jump ω') (tk1 : WithTop ℝ≥0))) P := by
              simpa [Measure.restrict_univ] using
                (setIntegral_stoppedValue_min_eq_of_le_of_dominated hM1 hM1_cont hσs hτ_jump_st
                  htk_le_jump tk1 hY1_int
                  (hY1_dom.mono fun ω hω t ht ↦ hω t (ht.trans htk1_le_T)) hu).1
            exact ((hM1_st.norm.const_mul C_A).mono'
              (((hξ1_m.mono (ℱ.le tk)).aestronglyMeasurable).mul hM1_st.aestronglyMeasurable)
              (Eventually.of_forall fun ω ↦ by
                rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (hA_bdd _) (abs_nonneg _))).integrableOn
          have hi2 : IntegrableOn
              (fun ω ↦ ξ2 ω * stoppedValue M2 (fun ω' ↦ min (τ_jump ω') (tk1 : WithTop ℝ≥0)) ω)
              A0ᶜ P := by
            let σs : Ω → WithTop ℝ≥0 := fun _ ↦ (tk : WithTop ℝ≥0)
            have hσs : IsStoppingTime ℱ σs := isStoppingTime_const ℱ tk
            have hu : MeasurableSet[hσs.measurableSpace] Set.univ :=
              ⟨MeasurableSet.univ, fun t ↦ by rw [Set.univ_inter]; exact hσs.measurableSet_le t⟩
            have hM2_st : Integrable
                (stoppedValue M2 (fun ω' ↦ min (τ_jump ω') (tk1 : WithTop ℝ≥0))) P := by
              simpa [Measure.restrict_univ] using
                (setIntegral_stoppedValue_min_eq_of_le_of_dominated hM2 hM2_cont hσs hτ_jump_st
                  htk_le_jump tk1 hY2_int
                  (hY2_dom.mono fun ω hω t ht ↦ hω t (ht.trans htk1_le_T)) hu).1
            exact ((hM2_st.norm.const_mul C_B).mono'
              (((hξ2_m.mono (ℱ.le tk)).aestronglyMeasurable).mul hM2_st.aestronglyMeasurable)
              (Eventually.of_forall fun ω ↦ by
                rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (hB_bdd _) (abs_nonneg _))).integrableOn
          have hi1_tk : IntegrableOn (fun ω ↦ ξ1 ω * M1 tk ω) A0ᶜ P :=
            (((hM1.integrable tk).norm.const_mul C_A).mono'
              ((hξ1_m.mono (ℱ.le tk)).aestronglyMeasurable.mul
                ((hM1.stronglyAdapted tk).mono (ℱ.le tk)).aestronglyMeasurable)
              (Eventually.of_forall fun ω ↦ by
                rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (hA_bdd _) (abs_nonneg _))).integrableOn
          have hi2_tk : IntegrableOn (fun ω ↦ ξ2 ω * M2 tk ω) A0ᶜ P :=
            (((hM2.integrable tk).norm.const_mul C_B).mono'
              ((hξ2_m.mono (ℱ.le tk)).aestronglyMeasurable.mul
                ((hM2.stronglyAdapted tk).mono (ℱ.le tk)).aestronglyMeasurable)
              (Eventually.of_forall fun ω ↦ by
                rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (hB_bdd _) (abs_nonneg _))).integrableOn
          rw [setIntegral_congr_fun (ℱ.le tk A0ᶜ hA0.compl) hG_eq_sum,
            integral_add hi1 hi2, h1, h2, ← integral_add hi1_tk hi2_tk]
        have hA0c_Fk : ∫ ω in A0ᶜ, (ξ1 ω * M1 tk ω + ξ2 ω * M2 tk ω) ∂P =
            ∫ ω in A0ᶜ, stoppedValueReal F ρk ω ∂P := by
          refine setIntegral_congr_ae (ℱ.le tk A0ᶜ hA0.compl) ?_
          filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0 hω
          have htk_le_ρ : (tk : WithTop ℝ≥0) ≤ ρ ω := (not_le.mp hω).le
          have hρk_eq : ρk ω = (tk : WithTop ℝ≥0) := min_eq_right htk_le_ρ
          have hu_eq : (ρk ω).untopA = tk := by rw [hρk_eq]; rfl
          obtain ⟨_, hMtk⟩ := hbox_le hB0 htk_le_ρ
          dsimp only [ξ1, ξ2, M1, M2]
          rw [hu_eq, hclamp_eq hMtk, stoppedValueReal_coe F ρk hρk_eq,
            expPriceMartingale_apply, gammaExpPriceMartingale_apply]
          have hv2 := valueCase2_eq_exp_add_gammaExp (K := K) hr hσ hc (X tk ω) (M tk ω)
          dsimp only [F, A_coeff, B_coeff, X]
          rw [hv2, Real.exp_add, Real.exp_add]; ring
        rw [← integral_add_compl (ℱ.le tk A0 hA0) hG_int,
          ← integral_add_compl (ℱ.le tk A0 hA0) (hstop_int ρk hρk_st hρk_le_minT),
          hA0_int, hA0c_G, hA0c_Fk]
      rw [← hG_eq_Fk, ← integral_sub (hstop_int ρk1 hρk1_st hρk1_le_minT) hG_int]
      have hpt_bound : ∀ᵐ ω ∂P,
          ‖stoppedValueReal F ρk1 ω - G ω‖ ≤
            2 * L₁ * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) *
              (M (ρk1 ω).untopA ω - M (ρk ω).untopA ω) := by
        filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
        let u0 : ℝ≥0 := (ρk ω).untopA
        let u1 : ℝ≥0 := (ρk1 ω).untopA
        have hρk_coe : ρk ω = (u0 : WithTop ℝ≥0) := by
          cases hval : ρk ω with
          | top => exact absurd hval (hρk_fin ω).ne
          | coe u => dsimp only [u0]; rw [hval]; rfl
        have hρk1_coe : ρk1 ω = (u1 : WithTop ℝ≥0) := by
          cases hval : ρk1 ω with
          | top => exact absurd hval (hρk1_fin ω).ne
          | coe u => dsimp only [u1]; rw [hval]; rfl
        have hu0_le_u1 : u0 ≤ u1 :=
          WithTop.coe_le_coe.mp (hρk_coe ▸ hρk1_coe ▸
            min_le_min_left _ (WithTop.coe_le_coe.mpr htk_le_tk1))
        have hu1_le_tk1 : u1 ≤ tk1 := WithTop.coe_le_coe.mp (hρk1_coe ▸ min_le_right _ _)
        have hu1_le_T : u1 ≤ T := hu1_le_tk1.trans htk1_le_T
        have hu0_le_ρ : (u0 : WithTop ℝ≥0) ≤ ρ ω := hρk_coe ▸ min_le_left _ _
        have hu1_le_ρ : (u1 : WithTop ℝ≥0) ≤ ρ ω := hρk1_coe ▸ min_le_left _ _
        obtain ⟨_, hMu0⟩ := hbox_le hB0 hu0_le_ρ
        obtain ⟨hXu1, hMu1⟩ := hbox_le hB0 hu1_le_ρ
        have hm0_le_m1 : M u0 ω ≤ M u1 ω := by
          dsimp only [M]
          rw [runningMaxLogPrice_apply, runningMaxLogPrice_apply]
          refine max_le_max le_rfl ?_
          obtain ⟨v, hv, hv_eq⟩ := exists_mem_Icc_eq_processRunningMax (hX_cont ω) u0
          rw [← hv_eq]
          exact le_processRunningMax_of_mem_Icc (hX_cont ω) ⟨hv.1, hv.2.trans hu0_le_u1⟩
        rw [Real.norm_eq_abs, stoppedValueReal_coe F ρk1 hρk1_coe]
        change |Real.exp (-r * (u1 : ℝ)) * valueCase2 r σ K c (X u1 ω) (M u1 ω) -
            Real.exp (-r * (u1 : ℝ)) * valueCase2 r σ K c (X u1 ω) (clamp (M u0 ω))| ≤ _
        rw [hclamp_eq hMu0, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (-r * (u1 : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [u1.coe_nonneg])
        rcases hm0_le_m1.eq_or_lt with heq_m | hlt_m
        · rw [heq_m, sub_self, abs_zero, mul_zero]
          dsimp only [u1]; rw [sub_self, mul_zero]
        · obtain ⟨ustar, hustar, hustar_eq⟩ := exists_mem_Icc_eq_processRunningMax (hX_cont ω) u1
          have hu0_lt_ustar : u0 < ustar := by
            by_contra hle_u
            push Not at hle_u
            have hX_le : X ustar ω ≤ M u0 ω := by
              dsimp only [M]; rw [runningMaxLogPrice_apply]
              exact (le_processRunningMax_of_mem_Icc (hX_cont ω) ⟨hustar.1, hle_u⟩).trans
                (le_max_right _ _)
            have hM1_le : M u1 ω ≤ M u0 ω := by
              dsimp only [M]
              rw [runningMaxLogPrice_apply, runningMaxLogPrice_apply, ← hustar_eq]
              exact max_le (le_max_left _ _) (by rw [← runningMaxLogPrice_apply]; exact hX_le)
            linarith
          have hm1_eq : M u1 ω = X ustar ω := by
            dsimp only [M]
            rw [runningMaxLogPrice_apply, ← hustar_eq]
            refine max_eq_right ?_
            by_contra hlt_x
            push Not at hlt_x
            have hM1_eq : M u1 ω = xbar := by
              dsimp only [M]
              rw [runningMaxLogPrice_apply, ← hustar_eq]
              exact max_eq_left hlt_x.le
            have hxbar_le : xbar ≤ M u0 ω := by
              dsimp only [M]; rw [runningMaxLogPrice_apply]; exact le_max_left _ _
            linarith
          have htk_le_u0 : tk ≤ u0 := by
            by_contra hlt_tk
            push Not at hlt_tk
            have hρ_lt : ρ ω < (tk : WithTop ℝ≥0) := by
              have h1 : ρk ω < (tk : WithTop ℝ≥0) := hρk_coe ▸ WithTop.coe_lt_coe.mpr hlt_tk
              exact (min_lt_iff.mp h1).resolve_right (lt_irrefl _)
            have hρk_eq : ρk ω = ρ ω := min_eq_left hρ_lt.le
            have hρk1_eq : ρk1 ω = ρ ω :=
              min_eq_left (hρ_lt.le.trans (WithTop.coe_le_coe.mpr htk_le_tk1))
            have hu_eq : u0 = u1 := by dsimp only [u0, u1]; rw [hρk_eq, hρk1_eq]
            rw [hu_eq] at hlt_m
            exact lt_irrefl _ hlt_m
          have hustar_le_ρ : (ustar : WithTop ℝ≥0) ≤ ρ ω :=
            (WithTop.coe_le_coe.mpr hustar.2).trans hu1_le_ρ
          have hXstop_u0 : Xstop u0 ω = X u0 ω := stoppedProcess_eq_of_le hu0_le_ρ
          have hXstop_ustar : Xstop ustar ω = X ustar ω := stoppedProcess_eq_of_le hustar_le_ρ
          have hXstop_u1 : Xstop u1 ω = X u1 ω := stoppedProcess_eq_of_le hu1_le_ρ
          have hdist1 : |(u1 : ℝ) - (ustar : ℝ)| ≤ (T : ℝ) / (N : ℝ) := by
            rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hustar.2)),
              ← gridTime_sub_coe T hN_pos k]
            have h1 : (u1 : ℝ) ≤ (tk1 : ℝ) := NNReal.coe_le_coe.mpr hu1_le_tk1
            have h2 : (tk : ℝ) ≤ (ustar : ℝ) :=
              NNReal.coe_le_coe.mpr (htk_le_u0.trans hu0_lt_ustar.le)
            linarith
          have hdist2 : |(ustar : ℝ) - (u0 : ℝ)| ≤ (T : ℝ) / (N : ℝ) := by
            rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu0_lt_ustar.le)),
              ← gridTime_sub_coe T hN_pos k]
            have h1 : (ustar : ℝ) ≤ (tk1 : ℝ) :=
              NNReal.coe_le_coe.mpr (hustar.2.trans hu1_le_tk1)
            have h2 : (tk : ℝ) ≤ (u0 : ℝ) := NNReal.coe_le_coe.mpr htk_le_u0
            linarith
          have hmod1 : |X u1 ω - M u1 ω| ≤ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) := by
            rw [hm1_eq, ← hXstop_u1, ← hXstop_ustar]
            exact abs_sub_le_pathModulus (hXstop_cont ω) hu1_le_T (hustar.2.trans hu1_le_T) hdist1
          have hmod2 : M u1 ω - M u0 ω ≤ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) := by
            have hXu0_le : X u0 ω ≤ M u0 ω := by
              dsimp only [M]; rw [runningMaxLogPrice_apply]
              exact (le_processRunningMax_of_mem_Icc (hX_cont ω) ⟨zero_le, le_rfl⟩).trans
                (le_max_right _ _)
            have h1 : M u1 ω - M u0 ω ≤ |Xstop ustar ω - Xstop u0 ω| := by
              rw [hm1_eq, hXstop_ustar, hXstop_u0]
              exact (by linarith : X ustar ω - M u0 ω ≤ X ustar ω - X u0 ω).trans (le_abs_self _)
            exact h1.trans (abs_sub_le_pathModulus (hXstop_cont ω) (hustar.2.trans hu1_le_T)
              (hu0_le_u1.trans hu1_le_T) hdist2)
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun m' ↦ valueCase2 r σ K c (X u1 ω) m')
            (f' := fun m' ↦ deriv (fun m'' ↦ valueCase2 r σ K c (X u1 ω) m'') m')
            (s := Icc (M u0 ω) (M u1 ω))
            (C := 2 * L₁ * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)))
            (fun m' _ ↦
              (((contDiff_two_valueCase2 r σ K c).differentiable two_ne_zero).differentiableAt.comp
                m' (differentiableAt_const (X u1 ω) |>.prodMk
                  differentiableAt_id)).hasDerivAt.hasDerivWithinAt)
            (fun m' hm' ↦ by
              rw [Real.norm_eq_abs]
              have hm'_ab : m' ∈ Icc a₀ b₀ := ⟨hMu0.1.trans hm'.1, hm'.2.trans hMu1.2⟩
              have hym' : |X u1 ω - m'| ≤ 2 * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) := by
                have htri : |X u1 ω - m'| ≤ |X u1 ω - M u1 ω| + |M u1 ω - m'| := by
                  simpa using abs_sub_le (X u1 ω) (M u1 ω) m'
                rw [abs_of_nonneg (sub_nonneg.mpr hm'.2)] at htri
                linarith [hm'.1]
              calc |deriv (fun m'' ↦ valueCase2 r σ K c (X u1 ω) m'') m'|
                  ≤ L₁ * |X u1 ω - m'| := hL₁ (X u1 ω) hXu1 m' hm'_ab
                _ ≤ L₁ * (2 * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ))) :=
                    mul_le_mul_of_nonneg_left hym' hL₁_nn
                _ = 2 * L₁ * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) := by ring)
            (convex_Icc _ _) ⟨le_rfl, hlt_m.le⟩ ⟨hlt_m.le, le_rfl⟩
          rw [Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr hlt_m.le)] at hmvt
          calc Real.exp (-r * (u1 : ℝ)) *
                |valueCase2 r σ K c (X u1 ω) (M u1 ω) - valueCase2 r σ K c (X u1 ω) (M u0 ω)|
              ≤ 1 * (2 * L₁ * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) *
                  (M u1 ω - M u0 ω)) :=
                mul_le_mul hexp_le hmvt (abs_nonneg _) zero_le_one
            _ = 2 * L₁ * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) *
                  (M u1 ω - M u0 ω) := one_mul _
      have hρk_le_ρk1 : ∀ ω, ρk ω ≤ ρk1 ω := fun ω ↦
        min_le_min_left _ (WithTop.coe_le_coe.mpr htk_le_tk1)
      have hint_rhs := (hprod_int hρk_st hρk1_st hρk_le_minT hρk1_le_minT hρk_le_ρk1
        (by positivity : 0 ≤ (T : ℝ) / (N : ℝ))).const_mul (2 * L₁)
      have heq_sub : ∫ ω, stoppedValueReal F ρk1 ω ∂P - ∫ ω, stoppedValueReal F ρk ω ∂P =
          ∫ ω, (stoppedValueReal F ρk1 ω - G ω) ∂P := by
        rw [← hG_eq_Fk, ← integral_sub (hstop_int ρk1 hρk1_st hρk1_le_minT) hG_int]
      rw [← Real.norm_eq_abs]
      calc ‖∫ ω, (stoppedValueReal F ρk1 ω - G ω) ∂P‖
          ≤ ∫ ω, ‖stoppedValueReal F ρk1 ω - G ω‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, 2 * L₁ * (pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) *
              (M (ρk1 ω).untopA ω - M (ρk ω).untopA ω)) ∂P := by
            refine integral_mono_ae
              ((hstop_int ρk1 hρk1_st hρk1_le_minT).sub hG_int).norm hint_rhs ?_
            exact hpt_bound.mono fun ω hω ↦ by linarith
        _ = 2 * L₁ * ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) *
              (M (ρk1 ω).untopA ω - M (ρk ω).untopA ω) ∂P := integral_const_mul _ _
    have hlim_N : Tendsto (fun _ : ℕ ↦
        ∫ ω, stoppedValueReal F (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω ∂P) atTop
        (𝓝 (valueCase2 r σ K c x xbar)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      have hmod_lim : Tendsto (fun n : ℕ ↦
          ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / (n + 1 : ℝ)) ∂P) atTop (𝓝 0) := by
        have h0 : (∫ _ : Ω, (0 : ℝ) ∂P) = 0 := integral_zero _ _
        rw [← h0]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ b₀ - a₀)
          (fun n ↦ (measurable_pathModulus_of_measurable hXstop_meas hXstop_cont T
            (by positivity)).aestronglyMeasurable)
          (integrable_const (b₀ - a₀))
          (fun n ↦ ?_) (Eventually.of_forall fun ω ↦ tendsto_pathModulus_zero (hXstop_cont ω) T)
        filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
        rw [Real.norm_eq_abs,
          abs_of_nonneg (pathModulus_nonneg _ (hXstop_cont ω) T (by positivity))]
        exact hmod_le_ba hB0 T (by positivity)
      let Ctot : ℝ := 2 * L₁ * (b₀ - a₀) + 1
      have hCtot : 0 < Ctot := by dsimp only [Ctot]; have := sub_nonneg.mpr hab; positivity
      filter_upwards [hmod_lim.eventually (Iio_mem_nhds (div_pos hε hCtot))] with n hn
      let N := n + 1
      have hN_pos : 0 < N := Nat.succ_pos n
      let ρg : ℕ → Ω → WithTop ℝ≥0 := fun k ω ↦ min (ρ ω) (gridTime T N k : WithTop ℝ≥0)
      have hρg0 : ρg 0 = fun _ ↦ (0 : WithTop ℝ≥0) := by
        ext ω; dsimp only [ρg]; rw [gridTime_zero]; exact min_eq_right bot_le
      have hρgN : ρg N = fun ω ↦ min (ρ ω) (T : WithTop ℝ≥0) := by
        ext ω; dsimp only [ρg]; rw [gridTime_self T hN_pos]
      have h0_val : ∫ ω, stoppedValueReal F (ρg 0) ω ∂P = valueCase2 r σ K c x xbar := by
        have hae : stoppedValueReal F (ρg 0) =ᵐ[P] fun _ ↦ valueCase2 r σ K c x xbar := by
          filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
          rw [hρg0, stoppedValueReal_coe F _ rfl]
          simp [F, X, M, logPrice_apply, runningMaxLogPrice_apply, hB0, max_eq_left hxx]
        rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
      have htele_sum : ∫ ω, stoppedValueReal F (ρg N) ω ∂P - ∫ ω, stoppedValueReal F (ρg 0) ω ∂P =
          ∑ k ∈ Finset.range N,
            (∫ ω, stoppedValueReal F (ρg (k + 1)) ω ∂P - ∫ ω, stoppedValueReal F (ρg k) ω ∂P) :=
        (Finset.sum_range_sub (fun k ↦ ∫ ω, stoppedValueReal F (ρg k) ω ∂P) N).symm
      have hρg_st : ∀ k, IsStoppingTime ℱ (ρg k) := fun k ↦ hρ_st.min (isStoppingTime_const ℱ _)
      have hρg_le : ∀ k ≤ N, ∀ ω, ρg k ω ≤ min (ρ ω) (T : WithTop ℝ≥0) := fun k hk ω ↦
        min_le_min_left _ (WithTop.coe_le_coe.mpr
          (by simpa only [gridTime_self T hN_pos] using gridTime_mono T N hk))
      have hρg_mono : ∀ k ω, ρg k ω ≤ ρg (k + 1) ω := fun k ω ↦
        min_le_min_left _ (WithTop.coe_le_coe.mpr (gridTime_mono T N (Nat.le_succ k)))
      have hsum_le : |∫ ω, stoppedValueReal F (ρg N) ω ∂P - ∫ ω, stoppedValueReal F (ρg 0) ω ∂P| ≤
          2 * L₁ * (b₀ - a₀) * ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) ∂P := by
        rw [htele_sum]
        calc |∑ k ∈ Finset.range N,
              (∫ ω, stoppedValueReal F (ρg (k + 1)) ω ∂P - ∫ ω, stoppedValueReal F (ρg k) ω ∂P)|
            ≤ ∑ k ∈ Finset.range N,
                |∫ ω, stoppedValueReal F (ρg (k + 1)) ω ∂P - ∫ ω, stoppedValueReal F (ρg k) ω ∂P| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range N,
                (2 * L₁ * ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) *
                  (M (ρg (k + 1) ω).untopA ω - M (ρg k ω).untopA ω) ∂P) :=
              Finset.sum_le_sum fun k hk ↦ hstep_bound n k (Finset.mem_range.mp hk)
          _ = 2 * L₁ * ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) *
                (∑ k ∈ Finset.range N, (M (ρg (k + 1) ω).untopA ω - M (ρg k ω).untopA ω)) ∂P := by
              rw [← Finset.mul_sum, integral_finset_range_eq_sum _ N (fun k hk ↦
                hprod_int (hρg_st k) (hρg_st (k + 1))
                  (hρg_le k hk.le) (hρg_le (k + 1) hk) (hρg_mono k) (by positivity))]
              congr 1; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
              dsimp only; rw [Finset.mul_sum]
          _ ≤ 2 * L₁ * ((b₀ - a₀) * ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) ∂P) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← integral_const_mul]
              have htele_pt : (fun ω ↦ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) *
                  ∑ k ∈ Finset.range N, (M (ρg (k + 1) ω).untopA ω - M (ρg k ω).untopA ω)) =
                  fun ω ↦ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) *
                    (M (ρg N ω).untopA ω - M (ρg 0 ω).untopA ω) := by
                ext ω; rw [Finset.sum_range_sub (fun k ↦ M (ρg k ω).untopA ω) N]
              rw [htele_pt]
              refine integral_mono_ae
                (hprod_int (hρg_st 0) (hρg_st N) (hρg_le 0 (Nat.zero_le N)) (hρg_le N le_rfl)
                  (fun ω ↦ min_le_min_left _ (WithTop.coe_le_coe.mpr
                    (gridTime_mono T N (Nat.zero_le N)))) (by positivity))
                (((integrable_const (b₀ - a₀)).mono'
                  (measurable_pathModulus_of_measurable hXstop_meas hXstop_cont T
                    (by positivity)).aestronglyMeasurable
                  (hB.eval_zero_ae_eq_zero.mono fun ω hB0 ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg
                      (pathModulus_nonneg _ (hXstop_cont ω) T (by positivity))]
                    exact hmod_le_ba hB0 T (by positivity))).const_mul (b₀ - a₀))
                ?_
              filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
              have huN_le : (((ρg N ω).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ ρ ω := by
                dsimp only [ρg]; rw [gridTime_self T hN_pos]
                cases hval : min (ρ ω) (T : WithTop ℝ≥0) with
                | top =>
                  exfalso
                  exact ((min_le_right _ _).trans_lt (WithTop.coe_lt_top T)).ne hval
                | coe u =>
                  have h1 : (u : WithTop ℝ≥0) = min (ρ ω) (T : WithTop ℝ≥0) := hval.symm
                  change (u : WithTop ℝ≥0) ≤ ρ ω; rw [h1]; exact min_le_left _ _
              have hu0_eq : (ρg 0 ω).untopA = 0 := by rw [hρg0]; rfl
              obtain ⟨_, hMuN⟩ := hbox_le hB0 huN_le
              have hM0_eq : M (ρg 0 ω).untopA ω = xbar := by
                rw [hu0_eq]
                simp [M, runningMaxLogPrice_apply, logPrice_apply, hB0, max_eq_left hxx]
              have hdiff_le : M (ρg N ω).untopA ω - M (ρg 0 ω).untopA ω ≤ b₀ - a₀ := by
                rw [hM0_eq]; dsimp only [a₀]; linarith [hMuN.2]
              calc pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) *
                    (M (ρg N ω).untopA ω - M (ρg 0 ω).untopA ω)
                  ≤ pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) * (b₀ - a₀) :=
                    mul_le_mul_of_nonneg_left hdiff_le
                      (pathModulus_nonneg _ (hXstop_cont ω) T (by positivity))
                _ = (b₀ - a₀) * pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) := mul_comm _ _
          _ = 2 * L₁ * (b₀ - a₀) * ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) ∂P := by ring
      rw [hρgN, h0_val] at hsum_le
      have hint_nn : 0 ≤ ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) ∂P :=
        integral_nonneg fun ω ↦ pathModulus_nonneg _ (hXstop_cont ω) T (by positivity)
      have hn' : ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) ∂P < ε / Ctot := by
        dsimp only [N]; push_cast; exact hn
      rw [Real.dist_eq]
      calc |∫ ω, stoppedValueReal F (fun ω' ↦ min (ρ ω') (T : WithTop ℝ≥0)) ω ∂P -
            valueCase2 r σ K c x xbar|
          ≤ 2 * L₁ * (b₀ - a₀) * ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) ∂P := hsum_le
        _ ≤ Ctot * ∫ ω, pathModulus (Xstop · ω) T ((T : ℝ) / (N : ℝ)) ∂P := by
            dsimp only [Ctot]; nlinarith
        _ < Ctot * (ε / Ctot) := mul_lt_mul_of_pos_left hn' hCtot
        _ = ε := mul_div_cancel₀ ε hCtot.ne'
    exact (tendsto_nhds_unique hlim_N tendsto_const_nhds).symm
  have hlim_m : Tendsto (fun m : ℕ ↦
      ∫ ω, stoppedValueReal F (fun ω' ↦ min (ρ ω') ((m : ℝ≥0) : WithTop ℝ≥0)) ω ∂P) atTop
      (𝓝 (∫ ω, stoppedValueReal F ρ ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_V) (fun m ↦ ?_)
      (integrable_const C_V) (fun m ↦ ?_) ?_
    · have hm_st : IsStoppingTime ℱc (fun ω ↦ min (ρ ω) ((m : ℝ≥0) : WithTop ℝ≥0)) :=
        hρ_stc.min (isStoppingTime_const ℱc m)
      have hm1 := (measurable_stoppedValue hF_prog hm_st).mono hm_st.measurableSpace_le le_rfl
      refine hm1.aestronglyMeasurable.congr (Eventually.of_forall fun ω ↦ ?_)
      have hfin_m : min (ρ ω) ((m : ℝ≥0) : WithTop ℝ≥0) < ⊤ :=
        (min_le_right _ _).trans_lt (WithTop.coe_lt_top _)
      exact (stoppedValueReal_eq_stoppedValue_of_ne_top F _ hfin_m.ne).symm
    · filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
      cases hval : min (ρ ω) ((m : ℝ≥0) : WithTop ℝ≥0) with
      | top => exact absurd hval ((min_le_right _ _).trans_lt (WithTop.coe_lt_top _)).ne
      | coe u =>
        have hu_le : (u : WithTop ℝ≥0) ≤ ρ ω := hval ▸ min_le_left _ _
        obtain ⟨hXu, hMu⟩ := hbox_le hB0 hu_le
        rw [stoppedValueReal_coe F _ hval, Real.norm_eq_abs]
        dsimp only [F]
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (-r * (u : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [u.coe_nonneg])
        calc Real.exp (-r * (u : ℝ)) * |valueCase2 r σ K c (X u ω) (M u ω)|
            ≤ 1 * C_V := mul_le_mul hexp_le (hV2_bdd hXu hMu) (abs_nonneg _) zero_le_one
          _ = C_V := one_mul C_V
    · filter_upwards [hρ_fin] with ω hfin
      cases hval : ρ ω with
      | top => exact absurd hval hfin.ne
      | coe u =>
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (Nat.ceil (u : ℝ))] with m hm
        have hum : u ≤ (m : ℝ≥0) := by
          rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
          exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
        have hmin : min (ρ ω) ((m : ℝ≥0) : WithTop ℝ≥0) = (u : WithTop ℝ≥0) := by
          rw [hval, min_eq_left (WithTop.coe_le_coe.mpr hum)]
        rw [stoppedValueReal_coe F (fun ω' ↦ min (ρ ω') ((m : ℝ≥0) : WithTop ℝ≥0)) hmin,
          stoppedValueReal_coe F ρ hval]
  have hconst_lim : Tendsto (fun m : ℕ ↦
      ∫ ω, stoppedValueReal F (fun ω' ↦ min (ρ ω') ((m : ℝ≥0) : WithTop ℝ≥0)) ω ∂P) atTop
      (𝓝 (valueCase2 r σ K c x xbar)) :=
    tendsto_const_nhds.congr fun m ↦ (hT_eq m).symm
  exact tendsto_nhds_unique hlim_m hconst_lim

/-- Equation (53): drawdown-triggered expectation identity for $V_8(\overline{x})$ when
$\overline{x} \le \log K + c$. -/
theorem expectation_valueComp8 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxbar : xbar ≤ Real.log K + c) :
    ∫ ω in {ω | drawdownTime xbar xbar r σ c B ω <
        upperHitTime (driftWiener r σ B) xbar (Real.log K + c) ω},
      Real.exp (-r * (((drawdownTime xbar xbar r σ c B ω).untopD 0 : ℝ≥0) : ℝ)) *
        (K - Real.exp (logPrice xbar r σ B
          ((drawdownTime xbar xbar r σ c B ω).untopD 0) ω)) ∂P =
      valueComp8 r σ K c xbar := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let τD := drawdownTime xbar xbar r σ c B
  let τU := upperHitTime (driftWiener r σ B) xbar (Real.log K + c)
  let ρ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τD ω) (τU ω)
  have hτD_st : IsStoppingTime ℱ τD := isStoppingTime_drawdownTime xbar xbar r σ c hB.adapted hcont
  have hτU_st : IsStoppingTime ℱ τU :=
    isStoppingTime_upperHitTime (adapted_driftWiener r σ hB.adapted)
      (fun ω ↦ continuous_driftWiener r σ (hcont ω)) xbar (Real.log K + c)
  have hopt := integral_stopped_exp_neg_mul_valueCase2_eq hB hcont hr hσ hc
    (le_rfl : xbar ≤ xbar) (by linarith) hxbar hτD_st (fun _ ↦ le_rfl)
  let E := {ω | τD ω < τU ω}
  have hB_meas : ∀ t, Measurable (driftWiener r σ B t) := fun t ↦ by
    simp_rw [funext (driftWiener_apply r σ B t)]
    exact (((hB.adapted t).mono (ℱ.le t) le_rfl).const_mul σ).const_add ((r - σ ^ 2 / 2) * (t : ℝ))
  have hτD_meas : Measurable τD :=
    measurable_drawdownTime xbar xbar r σ c (fun t ↦ (hB.adapted t).mono (ℱ.le t) le_rfl) hcont
  have hτU_meas : Measurable τU :=
    measurable_upperHitTime hB_meas (fun ω ↦ continuous_driftWiener r σ (hcont ω))
      xbar (Real.log K + c)
  have hE_meas : MeasurableSet E := measurableSet_lt hτD_meas hτU_meas
  have hfin := ae_min_drawdownTime_upperHitTime_lt_top (c := c) (r := r) hB hcont hσ le_rfl hxbar
  have hae_eq : stoppedValueReal
      (fun t ω' ↦ Real.exp (-r * (t : ℝ)) *
        valueCase2 r σ K c (logPrice xbar r σ B t ω') (runningMaxLogPrice xbar xbar r σ B t ω'))
      ρ =ᵐ[P]
      E.indicator (fun ω ↦
        Real.exp (-r * (((τD ω).untopD 0 : ℝ≥0) : ℝ)) *
          (K - Real.exp (logPrice xbar r σ B ((τD ω).untopD 0) ω))) := by
    filter_upwards [hB.eval_zero_ae_eq_zero, hfin] with ω hB0 hρ_fin
    have hW0 : driftWiener r σ B 0 ω = 0 := by simp [driftWiener_apply, hB0]
    by_cases hωE : ω ∈ E
    · rw [indicator_of_mem hωE]
      have hρ_eq : ρ ω = τD ω := min_eq_left (le_of_lt hωE)
      have hτD_fin : τD ω < ⊤ := hρ_eq ▸ hρ_fin
      have hspec := (drawdownTime_spec_of_lt_top xbar xbar r σ c (hcont ω) hB0 le_rfl
        (by linarith) hτD_fin).1
      have hX_eq : logPrice xbar r σ B ((τD ω).untopD 0) ω =
          runningMaxLogPrice xbar xbar r σ B ((τD ω).untopD 0) ω - c := by linarith
      have hρ_coe : ρ ω = ↑((τD ω).untopD 0) := by
        rw [hρ_eq]
        cases hval : τD ω with
        | top => exact absurd hval hτD_fin.ne
        | coe u => rfl
      rw [stoppedValueReal_coe _ _ hρ_coe, hX_eq, valueCase2_at_sub hr hσ]
    · rw [indicator_of_notMem hωE]
      have hτU_le : τU ω ≤ τD ω := not_lt.mp hωE
      have hρ_eq : ρ ω = τU ω := min_eq_right hτU_le
      have hτU_fin : τU ω < ⊤ := hρ_eq ▸ hρ_fin
      have hspec := (upperHitTime_spec_of_lt_top
        (continuous_driftWiener r σ (hcont ω)) hW0 hxbar hτU_fin).1
      have hX_eq : logPrice xbar r σ B ((τU ω).untopD 0) ω = Real.log K + c := by
        rw [logPrice_eq_add_driftWiener, hspec]
      have hM_le : runningMaxLogPrice xbar xbar r σ B ((τU ω).untopD 0) ω ≤ Real.log K + c := by
        rw [runningMaxLogPrice_apply, max_le_iff]
        refine ⟨hxbar, ?_⟩
        obtain ⟨v, hv, hv_eq⟩ :=
          exists_mem_Icc_eq_processRunningMax (continuous_logPrice xbar r σ (hcont ω))
            ((τU ω).untopD 0)
        rw [← hv_eq, logPrice_eq_add_driftWiener]
        have hv_le : (v : WithTop ℝ≥0) ≤ τU ω := by
          cases hval : τU ω with
          | top => exact absurd hval hτU_fin.ne
          | coe u =>
            have hu : (τU ω).untopD 0 = u := by rw [hval]; rfl
            exact WithTop.coe_le_coe.mpr (hu ▸ hv.2)
        exact add_le_of_le_upperHitTime (continuous_driftWiener r σ (hcont ω)) hW0 hxbar hv_le
      have hM_ge : Real.log K + c ≤ runningMaxLogPrice xbar xbar r σ B ((τU ω).untopD 0) ω := by
        rw [← hX_eq, runningMaxLogPrice_apply]
        exact (le_processRunningMax_of_mem_Icc (continuous_logPrice xbar r σ (hcont ω))
          ⟨zero_le, le_rfl⟩).trans (le_max_right _ _)
      have hM_eq : runningMaxLogPrice xbar xbar r σ B ((τU ω).untopD 0) ω = Real.log K + c :=
        le_antisymm hM_le hM_ge
      have hρ_coe : ρ ω = ↑((τU ω).untopD 0) := by
        rw [hρ_eq]
        cases hval : τU ω with
        | top => exact absurd hval hτU_fin.ne
        | coe u => rfl
      rw [stoppedValueReal_coe _ _ hρ_coe, hM_eq, valueCase2_at_log_add hK, mul_zero]
  rw [integral_congr_ae hae_eq, integral_indicator hE_meas] at hopt
  have hv2_diag : valueCase2 r σ K c xbar xbar = valueComp8 r σ K c xbar := by
    have hW_ne : scaleW r σ c ≠ 0 := (scaleW_pos hr hσ hc).ne'
    rw [valueCase2_def, valueComp6_def, valueComp7_def, show xbar + c - xbar = c by ring,
      div_self hW_ne, one_mul]
    field_simp [hW_ne]; ring
  rw [hv2_diag] at hopt
  exact hopt

/-- Equation (38): drawdown-triggered expectation identity for $V_5$. -/
theorem expectation_valueComp5 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) :
    let m₀ := optimalBarrier r σ K c + c
    ∫ ω in {ω | drawdownTime m₀ m₀ r σ c B ω <
        upperHitTime (driftWiener r σ B) m₀ (Real.log K + c) ω},
      Real.exp (-r * (((drawdownTime m₀ m₀ r σ c B ω).untopD 0 : ℝ≥0) : ℝ)) *
        (K - Real.exp (logPrice m₀ r σ B
          ((drawdownTime m₀ m₀ r σ c B ω).untopD 0) ω)) ∂P =
      valueComp5 r σ K c := by
  intro m₀
  have hm₀_le : m₀ ≤ Real.log K + c := by
    dsimp only [m₀]; linarith [optimalBarrier_lt_log hr hσ hK hc]
  rw [expectation_valueComp8 hB hcont hr hσ hK hc hm₀_le, valueComp8_at_add hr hσ hc]

end ReflectionTelescoping

end Papers.arxiv_2509_00999
