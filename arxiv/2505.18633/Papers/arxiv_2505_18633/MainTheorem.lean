module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makoto Nakamura, Takuma Yoshizumi,
   "Nonexistence of global weak solutions of Klein-Gordon equations with gauge variant
   semilinear terms in Friedmann-Lemaître-Robertson-Walker spacetimes", arXiv:2505.18633 (v1),
   https://arxiv.org/abs/2505.18633v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18633.FlrwAsymptotics
public import Papers.arxiv_2505_18633.TestFunctions
import Papers.arxiv_2505_18633.OdeComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Nonexistence of Global Weak Solutions (Theorem 1.2)

This module proves Theorem 1.2 of Nakamura–Yoshizumi (`arXiv:2505.18633v1`) on
the nonexistence of nontrivial global weak solutions to the gauge-variant semilinear
Klein-Gordon Cauchy problem in spatially flat Friedmann-Lemaître-Robertson-Walker (FLRW)
spacetimes.

## Main declarations

* `Papers.arxiv_2505_18633.weak_nlkg_test_identity`: the test-function decomposition identity
  `(Proof-Thm-2-1000)` relating $\lambda I_R$ to $-c^{-2}V_R + c^{-2}\mathrm{II}_R -
  \mathrm{III}_R + \mathrm{IV}_R$.
* `Papers.arxiv_2505_18633.ae_eq_zero_of_weak_nlkg_solution`: vanishing almost everywhere on
  $(0, \infty) \times \mathbb{R}^n$ of any global weak solution satisfying the assumptions of
  Theorem 1.2 via Hölder bounds `(Proof-Thm-2-2000)`, `(Proof-Thm-2-3000)` and dominated
  convergence `(Proof-Thm-2-4000)`.
* `Papers.arxiv_2505_18633.nonexistence_global_weak_nlkg_solution`: Theorem 1.2,
  establishing that no global weak solution exists under $w_0 > S$ and $w_1 \ge c N w_0$.

## Source correspondence

* `arXiv:2505.18633v1`, Theorem 1.2, and Section 2 equations
  `(Proof-Thm-2-1000)`–`(Proof-Thm-2-5000)`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2505_18633

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Laplacian MeasureTheory Topology

/-! ### Test-function properties and integration helpers -/

private lemma scaledSpacetimeCutoffPow_nonneg {n : ℕ} (R p' t : ℝ) (x : Space n) :
    0 ≤ scaledSpacetimeCutoffPow R p' t x := by
  rw [scaledSpacetimeCutoffPow_def]
  exact Real.rpow_nonneg (scaledSpacetimeCutoff_nonneg R t x) _

private lemma scaledSpacetimeCutoffPow_le_one {n : ℕ} {R p' : ℝ} (hp' : 0 ≤ p')
    (t : ℝ) (x : Space n) :
    scaledSpacetimeCutoffPow R p' t x ≤ 1 := by
  rw [scaledSpacetimeCutoffPow_def]
  exact Real.rpow_le_one (scaledSpacetimeCutoff_nonneg R t x)
    (scaledSpacetimeCutoff_le_one R t x) hp'

private lemma scaledSpacetimeCutoffPow_eq_one_of_le {n : ℕ} {R p' t : ℝ} (hR : 0 < R)
    (ht : t ≤ R / 2) {x : Space n} (hx : ‖x‖ ≤ R / 2) :
    scaledSpacetimeCutoffPow R p' t x = 1 := by
  have ht1 : t / R ≤ 1 / 2 := (div_le_iff₀ hR).2 (by linarith)
  have hx1 : ‖R⁻¹ • x‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), ← div_eq_inv_mul]
    exact (div_le_iff₀ hR).2 (by linarith)
  rw [scaledSpacetimeCutoffPow_def, scaledSpacetimeCutoff_def,
    timeCutoff_eq_one_of_le ht1, spaceCutoff_eq_one_of_norm_le hx1, mul_one, Real.one_rpow]

private lemma scaledSpacetimeCutoffPow_eq_zero_of_outside {n : ℕ} {R p' t : ℝ}
    (hR : 0 < R) (hp' : 0 < p') {x : Space n} (hnot : ¬ (t ≤ R ∧ ‖x‖ ≤ R)) :
    scaledSpacetimeCutoffPow R p' t x = 0 := by
  rw [not_and_or, not_le, not_le] at hnot
  rcases hnot with htR | hxR
  · have ht1 : 1 ≤ t / R := (one_le_div hR).2 htR.le
    rw [scaledSpacetimeCutoffPow_def, scaledSpacetimeCutoff_def,
      timeCutoff_eq_zero_of_ge ht1, zero_mul, Real.zero_rpow hp'.ne']
  · have hx1 : 1 ≤ ‖R⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), ← div_eq_inv_mul]
      exact (one_le_div hR).2 hxR.le
    rw [scaledSpacetimeCutoffPow_def, scaledSpacetimeCutoff_def,
      spaceCutoff_eq_zero_of_norm_ge hx1, mul_zero, Real.zero_rpow hp'.ne']

private lemma deriv_t_compactScaledSpacetimeCutoffPow_zero {n : ℕ} {R p' : ℝ}
    (hR : 0 < R) (x : Space n) :
    deriv (fun t ↦ compactScaledSpacetimeCutoffPow R p' t x) 0 = 0 := by
  have hev : (fun t ↦ compactScaledSpacetimeCutoffPow R p' t x) =ᶠ[𝓝 0]
      fun _ ↦ (spaceCutoff (R⁻¹ • x)) ^ p' := by
    filter_upwards [Ioo_mem_nhds (by linarith : -(R / 2) < 0) (by linarith : (0 : ℝ) < R / 2)]
      with t ht
    rw [compactScaledSpacetimeCutoffPow_eq_of_ge_neg_half hR ht.1.le x]
    have ht1 : t / R ≤ 1 / 2 := (div_le_iff₀ hR).2 (by linarith [ht.2])
    rw [scaledSpacetimeCutoffPow_def, scaledSpacetimeCutoff_def,
      timeCutoff_eq_one_of_le ht1, one_mul]
  rw [hev.deriv_eq]; simp

private lemma integral_u₁_mul_cutoff_eq_mass {n : ℕ} {r₀ R p' : ℝ} (hR : 2 * r₀ ≤ R)
    (hr₀ : 0 < r₀) {u₁ : Space n → ℂ} (hsupp : ∀ x : Space n, r₀ < ‖x‖ → u₁ x = 0) :
    (∫ x : Space n, u₁ x * (compactScaledSpacetimeCutoffPow R p' 0 x : ℂ)).re =
      weakInitialMass1 u₁ := by
  have hR0 : 0 < R := by linarith
  have hcongr : (fun x : Space n ↦ u₁ x * (compactScaledSpacetimeCutoffPow R p' 0 x : ℂ)) = u₁ := by
    ext x
    by_cases hx : ‖x‖ ≤ r₀
    · rw [compactScaledSpacetimeCutoffPow_eq_of_ge_neg_half hR0 (by linarith) x,
        scaledSpacetimeCutoffPow_eq_one_of_le hR0 (by linarith) (by linarith)]
      simp
    · push Not at hx
      simp [hsupp x hx]
  rw [hcongr, weakInitialMass1_def]

private lemma locallyIntegrable_mul_compact_contOn {n : ℕ} {f : ℝ × Space n → ℂ}
    (hf : LocallyIntegrable f (volume.restrict (Ici (0 : ℝ) ×ˢ univ)))
    {g : ℝ × Space n → ℂ} {R : ℝ}
    (hg_cont : ContinuousOn g (Icc 0 R ×ˢ Metric.closedBall (0 : Space n) R))
    (hg_supp : ∀ q : ℝ × Space n, 0 ≤ q.1 → ¬ (q.1 ≤ R ∧ ‖q.2‖ ≤ R) → g q = 0) :
    Integrable (fun q : ℝ × Space n ↦ f q * g q) (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
  let K : Set (ℝ × Space n) := Icc 0 R ×ˢ Metric.closedBall (0 : Space n) R
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall (0 : Space n) R)
  have hK_sub : K ⊆ Ici (0 : ℝ) ×ˢ univ := prod_mono Icc_subset_Ici_self (subset_univ _)
  have hfK : IntegrableOn f K volume := by
    have h := hf.integrableOn_isCompact hK_comp
    rwa [IntegrableOn, Measure.restrict_restrict_of_subset hK_sub] at h
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hg_cont
  have hfgK : IntegrableOn (fun q ↦ f q * g q) K volume :=
    hfK.mul_bdd (c := M) (hg_cont.aestronglyMeasurable hK_comp.measurableSet)
      (by filter_upwards [ae_restrict_mem hK_comp.measurableSet] with q hq; exact hM q hq)
  refine (integrable_indicator_iff (measurableSet_Ioi.prod MeasurableSet.univ)).mp ?_
  refine (integrableOn_iff_integrable_of_support_subset (s := K) fun q hq ↦ ?_).mp
    (hfgK.indicator (measurableSet_Ioi.prod MeasurableSet.univ))
  rw [Function.mem_support, Set.indicator_apply] at hq
  split_ifs at hq with hmem
  · obtain ⟨hq0, _⟩ := hmem
    have hg_nz : g q ≠ 0 := right_ne_zero_of_mul hq
    by_contra hqK
    apply hg_nz
    refine hg_supp q hq0.le fun hbox ↦ hqK ?_
    exact ⟨⟨hq0.le, hbox.1⟩, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hbox.2)⟩
  · exact absurd rfl hq

private lemma prod_restrict_Ioi_univ (n : ℕ) :
    (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set (Space n))) : Measure (ℝ × Space n)) =
      (volume.restrict (Ioi (0 : ℝ))).prod volume := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-! ### Test-function decomposition identity `(Proof-Thm-2-1000)` -/

private lemma cont_deriv2_t_compactScaledSpacetimeCutoffPow {n : ℕ} {R p' : ℝ}
    (hp'_gt1 : 1 < p') :
    Continuous fun q : ℝ × Space n ↦
      deriv (deriv (fun s ↦ compactScaledSpacetimeCutoffPow R p' s q.2)) q.1 := by
  have hp'_pos : 0 < p' := zero_lt_one.trans hp'_gt1
  let F_t : ℝ → ℝ := fun s ↦ (compactTimeCutoff s) ^ p'
  have hbase_c2 : ContDiff ℝ 2 (fun s ↦
      Real.smoothTransition (2 + 2 * s) * Real.smoothTransition (2 - 2 * s)) :=
    ((Real.smoothTransition.contDiff (n := 2)).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id))).mul
      ((Real.smoothTransition.contDiff (n := 2)).comp
        (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hFt_eq : F_t = fun s ↦
      (Real.smoothTransition (2 + 2 * s) * Real.smoothTransition (2 - 2 * s)) ^ (3 * p') := by
    ext s; dsimp [F_t]
    rw [compactTimeCutoff_def, ← Real.rpow_natCast,
      ← Real.rpow_mul (mul_nonneg (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.nonneg _))]
    norm_num [mul_comm]
  have hFt_c2 : ContDiff ℝ 2 F_t := by
    rw [hFt_eq]
    exact (Real.contDiff_rpow_const_of_le (n := 2) (by norm_cast; linarith)).comp hbase_c2
  have hFt_diff : Differentiable ℝ F_t := hFt_c2.differentiable (by decide)
  have hFt'_c1 : ContDiff ℝ 1 (deriv F_t) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hFt_c2).2.2
  have hFt'_diff : Differentiable ℝ (deriv F_t) := hFt'_c1.differentiable one_ne_zero
  have heq : (fun q : ℝ × Space n ↦
      deriv (deriv (fun s ↦ compactScaledSpacetimeCutoffPow R p' s q.2)) q.1) =
      fun q : ℝ × Space n ↦ R⁻¹ ^ 2 * deriv (deriv F_t) (q.1 / R) *
        (spaceCutoff (R⁻¹ • q.2)) ^ p' := by
    ext q
    set A : ℝ := (spaceCutoff (R⁻¹ • q.2)) ^ p'
    have hfun : (fun s ↦ compactScaledSpacetimeCutoffPow R p' s q.2) =
        fun s ↦ F_t (s / R) * A := by
      ext s
      dsimp [F_t, A]
      rw [compactScaledSpacetimeCutoffPow_def, compactScaledSpacetimeCutoff_def,
        compactTimeCutoff_def,
        Real.mul_rpow (pow_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.nonneg _)) 3) (spaceCutoff_nonneg _)]
    have hd1 : (deriv fun s ↦ compactScaledSpacetimeCutoffPow R p' s q.2) =
        fun s ↦ (deriv F_t (s / R) * R⁻¹) * A := by
      ext s
      rw [hfun]
      have hlin : HasDerivAt (fun r : ℝ ↦ r * R⁻¹) R⁻¹ s := by
        simpa using (hasDerivAt_id s).mul_const R⁻¹
      have h0 : HasDerivAt (F_t ∘ fun r : ℝ ↦ r * R⁻¹) (deriv F_t (s * R⁻¹) * R⁻¹) s :=
        (hFt_diff (s * R⁻¹)).hasDerivAt.comp s hlin
      have h1 : HasDerivAt (fun r ↦ F_t (r / R)) (deriv F_t (s / R) * R⁻¹) s := by
        simpa [Function.comp_def, div_eq_mul_inv] using h0
      exact (h1.mul_const A).deriv
    rw [hd1]
    have hlin : HasDerivAt (fun s : ℝ ↦ s * R⁻¹) R⁻¹ q.1 := by
      simpa using (hasDerivAt_id q.1).mul_const R⁻¹
    have h0 : HasDerivAt ((deriv F_t) ∘ fun s : ℝ ↦ s * R⁻¹)
        (deriv (deriv F_t) (q.1 * R⁻¹) * R⁻¹) q.1 :=
      (hFt'_diff (q.1 * R⁻¹)).hasDerivAt.comp q.1 hlin
    have h1 : HasDerivAt (fun s ↦ deriv F_t (s / R) * R⁻¹)
        ((deriv (deriv F_t) (q.1 / R) * R⁻¹) * R⁻¹) q.1 := by
      simpa [Function.comp_def, div_eq_mul_inv] using h0.mul_const R⁻¹
    convert (h1.mul_const A).deriv using 1
    dsimp [A]; ring
  rw [heq]
  have hFt''_cont : Continuous (deriv (deriv F_t)) :=
    ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hFt'_c1).2.2.continuous
  have hsc_cont : Continuous (spaceCutoff (n := n)) := (contDiff_spaceCutoff n).continuous
  exact ((continuous_const.mul (hFt''_cont.comp (continuous_fst.div_const R))).mul
    ((hsc_cont.comp (continuous_snd.const_smul R⁻¹)).rpow_const
      fun _ ↦ Or.inr hp'_pos.le))

private lemma cont_laplacian_compactScaledSpacetimeCutoffPow {n : ℕ} {R p' : ℝ}
    (hp'_gt1 : 1 < p') :
    Continuous fun q : ℝ × Space n ↦ Δ (compactScaledSpacetimeCutoffPow R p' q.1) q.2 := by
  have hp'_pos : 0 < p' := zero_lt_one.trans hp'_gt1
  let rb : ℝ → ℝ := fun r ↦ Real.smoothTransition (2 - 2 * Real.sqrt r)
  have hrb_c2 : ContDiff ℝ 2 rb := by
    rw [contDiff_iff_contDiffAt]
    intro r
    rcases lt_or_ge r (1 / 4) with hr | hr
    · have hev : rb =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds hr] with s hs
        rw [mem_Iio] at hs
        have hsq : Real.sqrt s ≤ 1 / 2 := by
          rcases le_or_gt s 0 with hs0 | hs0
          · rw [Real.sqrt_eq_zero_of_nonpos hs0]; norm_num
          · calc Real.sqrt s ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
              _ = 1 / 2 := Real.sqrt_sq (by norm_num)
        exact Real.smoothTransition.one_of_one_le (by linarith)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hr0 : r ≠ 0 := by linarith
      exact ((Real.smoothTransition.contDiff (n := 2)).contDiffAt).comp r
        (contDiffAt_const.sub (contDiffAt_const.mul (Real.contDiffAt_sqrt hr0)))
  let ρ : ℝ → ℝ := fun r ↦ rb r ^ (3 * p')
  have hρ2 : ContDiff ℝ 2 ρ :=
    (Real.contDiff_rpow_const_of_le (n := 2) (by norm_cast; linarith)).comp hrb_c2
  have hlap_eq : (fun q : ℝ × Space n ↦ Δ (compactScaledSpacetimeCutoffPow R p' q.1) q.2) =
      fun q : ℝ × Space n ↦ (compactTimeCutoff (q.1 / R)) ^ p' *
        (R⁻¹ ^ 2 * (4 * ‖R⁻¹ • q.2‖ ^ 2 * deriv (deriv ρ) (‖R⁻¹ • q.2‖ ^ 2) +
          2 * (n : ℝ) * deriv ρ (‖R⁻¹ • q.2‖ ^ 2))) := by
    ext q
    have hslice : compactScaledSpacetimeCutoffPow R p' q.1 =
        ((compactTimeCutoff (q.1 / R)) ^ p') •
          ((fun y : Space n ↦ ρ (‖y‖ ^ 2)) ∘ fun z : Space n ↦ R⁻¹ • z) := by
      ext z
      dsimp [ρ, rb, Function.comp_def]
      rw [compactScaledSpacetimeCutoffPow_def, compactScaledSpacetimeCutoff_def,
        compactTimeCutoff_def,
        Real.mul_rpow (pow_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.nonneg _)) 3) (spaceCutoff_nonneg _)]
      congr 1
      rw [spaceCutoff_def, Real.sqrt_sq (norm_nonneg _), ← Real.rpow_natCast,
        ← Real.rpow_mul (Real.smoothTransition.nonneg _)]
      norm_num [mul_comm]
    have hlin_c2 : ContDiff ℝ 2 (fun z : Space n ↦ R⁻¹ • z) := contDiff_id.const_smul R⁻¹
    have hlap1 : Δ (compactScaledSpacetimeCutoffPow R p' q.1) q.2 =
        ((compactTimeCutoff (q.1 / R)) ^ p') *
          Δ (fun x : Space n ↦ ρ (‖R⁻¹ • x‖ ^ 2)) q.2 := by
      rw [hslice]
      exact InnerProductSpace.laplacian_smul ((compactTimeCutoff (q.1 / R)) ^ p')
        ((hρ2.comp ((contDiff_norm_sq ℝ).comp hlin_c2)).contDiffAt (x := q.2))
    rw [hlap1,
      congrFun (TauCeti.laplacian_comp_smul_right R⁻¹ (fun y : Space n ↦ ρ (‖y‖ ^ 2))) q.2,
      hρ2.laplacian_comp_norm_sq (R⁻¹ • q.2), finrank_euclideanSpace_fin, smul_eq_mul]
  have hct_cont : Continuous fun t : ℝ ↦ (compactTimeCutoff (t / R)) ^ p' := by
    simp_rw [compactTimeCutoff_def]
    exact (((Real.smoothTransition.continuous.comp (continuous_const.add (continuous_const.mul
      (continuous_id.div_const R)))).mul
      (Real.smoothTransition.continuous.comp (continuous_const.sub (continuous_const.mul
        (continuous_id.div_const R))))).pow 3).rpow_const
      fun _ ↦ Or.inr hp'_pos.le
  have hρ'_cont : Continuous (deriv ρ) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hρ2).2.2.continuous
  have hρ''_cont : Continuous (deriv (deriv ρ)) :=
    ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp
      ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hρ2).2.2).2.2.continuous
  have hnorm_cont : Continuous fun x : Space n ↦ ‖R⁻¹ • x‖ ^ 2 :=
    ((continuous_id.const_smul R⁻¹).norm).pow 2
  rw [hlap_eq]
  exact (hct_cont.comp continuous_fst).mul
    (continuous_const.mul
      (((continuous_const.mul (hnorm_cont.comp continuous_snd)).mul
        (hρ''_cont.comp (hnorm_cont.comp continuous_snd))).add
        (continuous_const.mul (hρ'_cont.comp (hnorm_cont.comp continuous_snd)))))

/-- Test-function decomposition identity `(Proof-Thm-2-1000)` obtained by testing a global weak
solution of `(Cauchy)` against $\psi_R^{p'}$ for $R \ge 2 r_0$. -/
theorem weak_nlkg_test_identity {n : ℕ} {c lam p r₀ R : ℝ}
    {a Msq : ℝ → ℝ} {u : ℝ → Space n → ℂ} {u₀ u₁ : Space n → ℂ}
    (hp : 1 < p) (hr₀ : 0 < r₀) (hR : 2 * r₀ ≤ R)
    (ha_cont : ContinuousOn a (Ici 0)) (ha_pos : ∀ t ≥ 0, 0 < a t)
    (hM_cont : ContinuousOn Msq (Ici 0))
    (hsupp₁ : ∀ x : Space n, r₀ < ‖x‖ → u₁ x = 0)
    (hsol : IsWeakGlobalNLKGSolution c lam p a (fun t ↦ (Msq t : ℂ)) u u₀ u₁) :
    let p' := p / (p - 1)
    let ψ := compactScaledSpacetimeCutoffPow (n := n) R p'
    let I_R := ∫ q in Ioi (0 : ℝ) ×ˢ univ,
      a q.1 ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u q.1 q.2‖ ^ p * ψ q.1 q.2
    let II_R := ∫ q in Ioi (0 : ℝ) ×ˢ univ,
      (u q.1 q.2).re * deriv (deriv (fun s ↦ ψ s q.2)) q.1
    let III_R := ∫ q in Ioi (0 : ℝ) ×ˢ univ,
      (u q.1 q.2).re * (a q.1)⁻¹ ^ 2 * Δ (ψ q.1) q.2
    let IV_R := ∫ q in Ioi (0 : ℝ) ×ˢ univ,
      (u q.1 q.2).re * Msq q.1 * ψ q.1 q.2
    lam * I_R = -(c⁻¹ ^ 2 * weakInitialMass1 u₁) + c⁻¹ ^ 2 * II_R - III_R + IV_R := by
  intro p' ψ I_R II_R III_R IV_R
  have hR0 : 0 < R := by linarith
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp'_gt1 : 1 < p' := by dsimp [p']; rw [one_lt_div hp1_pos]; linarith
  have hp'_pos : 0 < p' := zero_lt_one.trans hp'_gt1
  have hψ_c2 : ContDiff ℝ 2 (Function.uncurry ψ) :=
    contDiff_compactScaledSpacetimeCutoffPow hp'_gt1
  have hψ_comp : HasCompactSupport (Function.uncurry ψ) :=
    hasCompactSupport_compactScaledSpacetimeCutoffPow hR0 hp'_gt1
  have hweak := hsol.2.2 ψ hψ_c2 hψ_comp
  have h_init0 : (∫ x : Space n, u₀ x * ((deriv (fun t ↦ ψ t x) 0 : ℝ) : ℂ)) = 0 := by
    dsimp [ψ]
    simp_rw [deriv_t_compactScaledSpacetimeCutoffPow_zero hR0, Complex.ofReal_zero, mul_zero]
    exact integral_zero _ _
  have h_init1_re : (((c⁻¹ ^ 2 : ℝ) : ℂ) * ∫ x : Space n, u₁ x * (ψ 0 x : ℂ)).re =
      c⁻¹ ^ 2 * weakInitialMass1 u₁ := by
    rw [Complex.re_ofReal_mul, integral_u₁_mul_cutoff_eq_mass hR hr₀ hsupp₁]
  have hψ_supp : ∀ q : ℝ × Space n, 0 ≤ q.1 → ¬ (q.1 ≤ R ∧ ‖q.2‖ ≤ R) → ψ q.1 q.2 = 0 := by
    intro q hq0 hbox
    dsimp [ψ]
    rw [compactScaledSpacetimeCutoffPow_eq_of_ge_neg_half hR0 (by linarith) q.2,
      scaledSpacetimeCutoffPow_eq_zero_of_outside hR0 hp'_pos hbox]
  have hψ_cont : Continuous (Function.uncurry ψ) := hψ_c2.continuous
  have hd2_cont : Continuous fun q : ℝ × Space n ↦
      ((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv (fun s ↦ ψ s q.2)) q.1 : ℝ) : ℂ) :=
    continuous_const.mul
      (Complex.continuous_ofReal.comp
        (cont_deriv2_t_compactScaledSpacetimeCutoffPow (R := R) hp'_gt1))
  have hd2_supp : ∀ q : ℝ × Space n, 0 ≤ q.1 → ¬ (q.1 ≤ R ∧ ‖q.2‖ ≤ R) →
      ((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv (fun s ↦ ψ s q.2)) q.1 : ℝ) : ℂ) = 0 := by
    intro q hq0 hbox
    obtain ⟨C, _, hC⟩ := exists_bound_deriv2_t_compactScaledSpacetimeCutoffPow n hp'_gt1
    have hb := hC hR0 hq0 q.2
    have h0 : scaledSpacetimeCutoff R q.1 q.2 ^ (p' - 1) = 0 := by
      rw [not_and_or, not_le, not_le] at hbox
      rcases hbox with htR | hxR
      · simp [scaledSpacetimeCutoff_def, timeCutoff_eq_zero_of_ge ((one_le_div hR0).2 htR.le),
          Real.zero_rpow (by linarith : p' - 1 ≠ 0)]
      · have hx1 : 1 ≤ ‖R⁻¹ • q.2‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR0.le), ← div_eq_inv_mul]
          exact (one_le_div hR0).2 hxR.le
        simp [scaledSpacetimeCutoff_def, spaceCutoff_eq_zero_of_norm_ge hx1,
          Real.zero_rpow (by linarith : p' - 1 ≠ 0)]
    rw [h0, mul_zero, abs_nonpos_iff] at hb
    dsimp [ψ]; rw [hb]; simp
  have hlap_cont : Continuous fun q : ℝ × Space n ↦ (Δ (ψ q.1) q.2 : ℂ) :=
    Complex.continuous_ofReal.comp (cont_laplacian_compactScaledSpacetimeCutoffPow (R := R) hp'_gt1)
  have hlap_term_contOn : ContinuousOn (fun q : ℝ × Space n ↦
      (((a q.1)⁻¹ ^ 2 : ℝ) : ℂ) * (Δ (ψ q.1) q.2 : ℂ))
      (Icc 0 R ×ˢ Metric.closedBall (0 : Space n) R) :=
    (Complex.continuous_ofReal.comp_continuousOn
      ((((ha_cont.mono Icc_subset_Ici_self).comp continuousOn_fst
          fun q (hq : q ∈ Icc 0 R ×ˢ Metric.closedBall (0 : Space n) R) ↦ hq.1).inv₀
        fun q (hq : q ∈ Icc 0 R ×ˢ Metric.closedBall (0 : Space n) R) ↦
          (ha_pos q.1 hq.1.1).ne').pow 2)).mul hlap_cont.continuousOn
  have hlap_supp : ∀ q : ℝ × Space n, 0 ≤ q.1 → ¬ (q.1 ≤ R ∧ ‖q.2‖ ≤ R) →
      (((a q.1)⁻¹ ^ 2 : ℝ) : ℂ) * (Δ (ψ q.1) q.2 : ℂ) = 0 := by
    intro q hq0 hbox
    obtain ⟨C, _, hC⟩ := exists_bound_laplacian_compactScaledSpacetimeCutoffPow n hp'_gt1
    have hb := hC hR0 hq0 q.2
    have h0 : scaledSpacetimeCutoff R q.1 q.2 ^ (p' - 1) = 0 := by
      rw [not_and_or, not_le, not_le] at hbox
      rcases hbox with htR | hxR
      · rw [scaledSpacetimeCutoff_def, timeCutoff_eq_zero_of_ge ((one_le_div hR0).2 htR.le),
          zero_mul, Real.zero_rpow (by linarith : p' - 1 ≠ 0)]
      · have hx1 : 1 ≤ ‖R⁻¹ • q.2‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR0.le), ← div_eq_inv_mul]
          exact (one_le_div hR0).2 hxR.le
        rw [scaledSpacetimeCutoff_def, spaceCutoff_eq_zero_of_norm_ge hx1,
          mul_zero, Real.zero_rpow (by linarith : p' - 1 ≠ 0)]
    rw [h0, mul_zero, abs_nonpos_iff] at hb
    dsimp [ψ]; rw [hb]; simp
  have hm_contOn : ContinuousOn (fun q : ℝ × Space n ↦ (Msq q.1 : ℂ) * (ψ q.1 q.2 : ℂ))
      (Icc 0 R ×ˢ Metric.closedBall (0 : Space n) R) :=
    (Complex.continuous_ofReal.comp_continuousOn
      ((hM_cont.mono Icc_subset_Ici_self).comp continuousOn_fst
        fun q (hq : q ∈ Icc 0 R ×ˢ Metric.closedBall (0 : Space n) R) ↦ hq.1)).mul
      (Complex.continuous_ofReal.comp hψ_cont).continuousOn
  have hm_supp : ∀ q : ℝ × Space n, 0 ≤ q.1 → ¬ (q.1 ≤ R ∧ ‖q.2‖ ≤ R) →
      (Msq q.1 : ℂ) * (ψ q.1 q.2 : ℂ) = 0 := fun q hq0 hbox ↦ by simp [hψ_supp q hq0 hbox]
  have hint_d2 := locallyIntegrable_mul_compact_contOn (R := R) hsol.1
    hd2_cont.continuousOn hd2_supp
  have hint_lap := locallyIntegrable_mul_compact_contOn (R := R) hsol.1
    hlap_term_contOn hlap_supp
  have hint_m := locallyIntegrable_mul_compact_contOn (R := R) hsol.1 hm_contOn hm_supp
  have hint_h := locallyIntegrable_mul_compact_contOn (R := R) hsol.2.1
    (Complex.continuous_ofReal.comp hψ_cont).continuousOn
    (fun q hq0 hbox ↦ by dsimp [Function.uncurry]; simp [hψ_supp q hq0 hbox])
  have hprod := prod_restrict_Ioi_univ n
  have h_u_split : (∫ t in Ioi (0 : ℝ), ∫ x : Space n,
      u t x * (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv (fun s ↦ ψ s x)) t : ℝ) : ℂ) -
        (((a t)⁻¹ ^ 2 : ℝ) : ℂ) * (Δ (ψ t) x : ℂ) + (Msq t : ℂ) * (ψ t x : ℂ))) =
      (∫ q in Ioi (0 : ℝ) ×ˢ univ,
        u q.1 q.2 * (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv (fun s ↦ ψ s q.2)) q.1 : ℝ) : ℂ))) -
      (∫ q in Ioi (0 : ℝ) ×ˢ univ,
        u q.1 q.2 * ((((a q.1)⁻¹ ^ 2 : ℝ) : ℂ) * (Δ (ψ q.1) q.2 : ℂ))) +
      (∫ q in Ioi (0 : ℝ) ×ˢ univ,
        u q.1 q.2 * ((Msq q.1 : ℂ) * (ψ q.1 q.2 : ℂ))) := by
    have hsum_int : Integrable (fun q : ℝ × Space n ↦
        u q.1 q.2 * (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv (fun s ↦ ψ s q.2)) q.1 : ℝ) : ℂ)) -
        u q.1 q.2 * ((((a q.1)⁻¹ ^ 2 : ℝ) : ℂ) * (Δ (ψ q.1) q.2 : ℂ)) +
        u q.1 q.2 * ((Msq q.1 : ℂ) * (ψ q.1 q.2 : ℂ)))
        (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) :=
      ((hint_d2.sub hint_lap).add hint_m).congr (ae_of_all _ fun _ ↦ rfl)
    have h1 := integral_prod (fun q : ℝ × Space n ↦
        u q.1 q.2 * (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv (fun s ↦ ψ s q.2)) q.1 : ℝ) : ℂ)) -
        u q.1 q.2 * ((((a q.1)⁻¹ ^ 2 : ℝ) : ℂ) * (Δ (ψ q.1) q.2 : ℂ)) +
        u q.1 q.2 * ((Msq q.1 : ℂ) * (ψ q.1 q.2 : ℂ))) (hsum_int.mono_measure hprod.ge)
    rw [← hprod] at h1
    have hcongr_in : (∫ t in Ioi (0 : ℝ), ∫ x : Space n,
        u t x * (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv (fun s ↦ ψ s x)) t : ℝ) : ℂ) -
          (((a t)⁻¹ ^ 2 : ℝ) : ℂ) * (Δ (ψ t) x : ℂ) + (Msq t : ℂ) * (ψ t x : ℂ))) =
        ∫ t in Ioi (0 : ℝ), ∫ x : Space n,
          (u t x * (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv (fun s ↦ ψ s x)) t : ℝ) : ℂ)) -
          u t x * ((((a t)⁻¹ ^ 2 : ℝ) : ℂ) * (Δ (ψ t) x : ℂ)) +
          u t x * ((Msq t : ℂ) * (ψ t x : ℂ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      congr 1 with x; ring
    have h_split_int : (∫ z : ℝ × Space n in Ioi (0 : ℝ) ×ˢ univ,
        u z.1 z.2 * (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv (fun s ↦ ψ s z.2)) z.1 : ℝ) : ℂ)) -
        u z.1 z.2 * ((((a z.1)⁻¹ ^ 2 : ℝ) : ℂ) * (Δ (ψ z.1) z.2 : ℂ)) +
        u z.1 z.2 * ((Msq z.1 : ℂ) * (ψ z.1 z.2 : ℂ))) =
        (∫ q in Ioi (0 : ℝ) ×ˢ univ,
          u q.1 q.2 * (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv (fun s ↦ ψ s q.2)) q.1 : ℝ) : ℂ))) -
        (∫ q in Ioi (0 : ℝ) ×ˢ univ,
          u q.1 q.2 * ((((a q.1)⁻¹ ^ 2 : ℝ) : ℂ) * (Δ (ψ q.1) q.2 : ℂ))) +
        (∫ q in Ioi (0 : ℝ) ×ˢ univ,
          u q.1 q.2 * ((Msq q.1 : ℂ) * (ψ q.1 q.2 : ℂ))) :=
      (integral_add (hint_d2.sub hint_lap) hint_m).trans
        (congrArg (· + _) (integral_sub hint_d2 hint_lap))
    rw [hcongr_in, ← h1, h_split_int]
  have h_h_prod : (∫ t in Ioi (0 : ℝ), ∫ x : Space n,
      ((-lam * a t ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u t x‖ ^ p : ℝ) : ℂ) * (ψ t x : ℂ)) =
      ∫ q in Ioi (0 : ℝ) ×ˢ univ,
        ((-lam * a q.1 ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u q.1 q.2‖ ^ p : ℝ) : ℂ) *
          (ψ q.1 q.2 : ℂ) := by
    have h1 := integral_prod (fun q : ℝ × Space n ↦
        ((-lam * a q.1 ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u q.1 q.2‖ ^ p : ℝ) : ℂ) *
          (ψ q.1 q.2 : ℂ)) (hint_h.mono_measure hprod.ge)
    rw [← hprod] at h1
    exact h1.symm
  rw [h_init0, mul_zero, zero_sub, h_u_split, h_h_prod] at hweak
  have hweak_re := congrArg Complex.re hweak
  have hre1 : (∫ q in Ioi (0 : ℝ) ×ˢ univ,
      u q.1 q.2 * (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv (fun s ↦ ψ s q.2)) q.1 : ℝ) : ℂ))).re =
      ∫ q in Ioi (0 : ℝ) ×ˢ univ,
        (u q.1 q.2 * (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv (fun s ↦ ψ s q.2)) q.1 : ℝ) : ℂ))).re :=
    (Complex.reCLM.integral_comp_comm hint_d2).symm
  have hre2 : (∫ q in Ioi (0 : ℝ) ×ˢ univ,
      u q.1 q.2 * ((((a q.1)⁻¹ ^ 2 : ℝ) : ℂ) * (Δ (ψ q.1) q.2 : ℂ))).re =
      ∫ q in Ioi (0 : ℝ) ×ˢ univ,
        (u q.1 q.2 * ((((a q.1)⁻¹ ^ 2 : ℝ) : ℂ) * (Δ (ψ q.1) q.2 : ℂ))).re :=
    (Complex.reCLM.integral_comp_comm hint_lap).symm
  have hre3 : (∫ q in Ioi (0 : ℝ) ×ˢ univ,
      u q.1 q.2 * ((Msq q.1 : ℂ) * (ψ q.1 q.2 : ℂ))).re =
      ∫ q in Ioi (0 : ℝ) ×ˢ univ,
        (u q.1 q.2 * ((Msq q.1 : ℂ) * (ψ q.1 q.2 : ℂ))).re :=
    (Complex.reCLM.integral_comp_comm hint_m).symm
  have hre4 : (∫ q in Ioi (0 : ℝ) ×ˢ univ,
      ((-lam * a q.1 ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u q.1 q.2‖ ^ p : ℝ) : ℂ) *
        (ψ q.1 q.2 : ℂ)).re =
      ∫ q in Ioi (0 : ℝ) ×ˢ univ,
        (((-lam * a q.1 ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u q.1 q.2‖ ^ p : ℝ) : ℂ) *
          (ψ q.1 q.2 : ℂ)).re :=
    (Complex.reCLM.integral_comp_comm hint_h).symm
  rw [Complex.zero_re, Complex.add_re, Complex.add_re, Complex.add_re, Complex.sub_re,
    Complex.neg_re, h_init1_re, hre1, hre2, hre3, hre4] at hweak_re
  have hre_d2 : (∫ q in Ioi (0 : ℝ) ×ˢ univ,
      (u q.1 q.2 * (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv (fun s ↦ ψ s q.2)) q.1 : ℝ) : ℂ))).re) =
      c⁻¹ ^ 2 * II_R := by
    have hcongr : (fun q : ℝ × Space n ↦
        (u q.1 q.2 * (((c⁻¹ ^ 2 : ℝ) : ℂ) *
          ((deriv (deriv (fun s ↦ ψ s q.2)) q.1 : ℝ) : ℂ))).re) =
        fun q : ℝ × Space n ↦
          c⁻¹ ^ 2 * ((u q.1 q.2).re * deriv (deriv (fun s ↦ ψ s q.2)) q.1) := by
      ext q
      rw [← Complex.ofReal_mul, Complex.re_mul_ofReal]
      ring
    rw [hcongr, integral_const_mul]
  have hre_lap : (∫ q in Ioi (0 : ℝ) ×ˢ univ,
      (u q.1 q.2 * ((((a q.1)⁻¹ ^ 2 : ℝ) : ℂ) * (Δ (ψ q.1) q.2 : ℂ))).re) = III_R := by
    congr 1 with q
    rw [← Complex.ofReal_mul, Complex.re_mul_ofReal]
    ring
  have hre_m : (∫ q in Ioi (0 : ℝ) ×ˢ univ,
      (u q.1 q.2 * ((Msq q.1 : ℂ) * (ψ q.1 q.2 : ℂ))).re) = IV_R := by
    congr 1 with q; simp [Complex.mul_re]; ring
  have hre_h : (∫ q in Ioi (0 : ℝ) ×ˢ univ,
      (((-lam * a q.1 ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u q.1 q.2‖ ^ p : ℝ) : ℂ) *
        (ψ q.1 q.2 : ℂ)).re) = -(lam * I_R) := by
    have hcongr : (fun q : ℝ × Space n ↦
        (((-lam * a q.1 ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u q.1 q.2‖ ^ p : ℝ) : ℂ) *
          (ψ q.1 q.2 : ℂ)).re) =
        fun q : ℝ × Space n ↦
          (-lam) * (a q.1 ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u q.1 q.2‖ ^ p * ψ q.1 q.2) := by
      ext q; simp; ring
    rw [hcongr, integral_const_mul]; ring
  rw [hre_d2, hre_lap, hre_m, hre_h] at hweak_re
  linarith

/-! ### Hölder bounds `(Proof-Thm-2-2000)` and `(Proof-Thm-2-3000)` -/

private lemma sphere_volume_zero {n : ℕ} (hn : 1 ≤ n) (ρ : ℝ) :
    volume {x : Space n | ‖x‖ = ρ} = 0 := by
  by_cases hρ : ρ ≤ 0
  · rcases lt_or_eq_of_le hρ with hlt | rfl
    · have hemp : {x : Space n | ‖x‖ = ρ} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ by
          have hx' : ‖x‖ = ρ := hx
          linarith [norm_nonneg x]
      rw [hemp, measure_empty]
    · have h0 : {x : Space n | ‖x‖ = (0 : ℝ)} = {(0 : Space n)} := by
        ext x; simp
      have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
      have : Nontrivial (Space n) :=
        ⟨⟨0, WithLp.toLp 2 fun _ ↦ (1 : ℝ), fun h ↦ by
          have := congr_fun (congrArg WithLp.ofLp h) ⟨0, hn_pos⟩; simp at this⟩⟩
      rw [h0, measure_singleton]
  · push Not at hρ
    have hset : {x : Space n | ‖x‖ = ρ} =
        Metric.closedBall (0 : Space n) ρ \ Metric.ball (0 : Space n) ρ := by
      ext x; simp
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
    have : Nontrivial (Space n) :=
      ⟨⟨0, WithLp.toLp 2 fun _ ↦ (1 : ℝ), fun h ↦ by
        have := congr_fun (congrArg WithLp.ofLp h) ⟨0, hn_pos⟩; simp at this⟩⟩
    rw [hset, measure_sdiff Metric.ball_subset_closedBall Metric.isOpen_ball.nullMeasurableSet
      measure_ball_lt_top.ne, Measure.addHaar_closedBall_eq_addHaar_ball, tsub_self]

private lemma holder_bounds_II_III {n : ℕ} (hn : 1 ≤ n) {c lam p r₀ : ℝ}
    {a Msq : ℝ → ℝ} {u : ℝ → Space n → ℂ} {u₀ u₁ : Space n → ℂ}
    (hc : 0 < c) (hlam : 0 < lam) (hp : 1 < p) (hr₀ : 0 < r₀)
    (ha_cont : ContinuousOn a (Ici 0)) (ha_pos : ∀ t ≥ 0, 0 < a t)
    (hsol : IsWeakGlobalNLKGSolution c lam p a (fun t ↦ (Msq t : ℂ)) u u₀ u₁)
    (hfps : HasFinitePropagationSpeed c a r₀ u) :
    let p' := p / (p - 1)
    ∃ C_t ≥ 0, ∃ C_x ≥ 0, ∀ R > 0,
      let ψ := compactScaledSpacetimeCutoffPow (n := n) R p'
      let I_R := ∫ q in Ioi (0 : ℝ) ×ˢ univ,
        a q.1 ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u q.1 q.2‖ ^ p * ψ q.1 q.2
      let II_R := ∫ q in Ioi (0 : ℝ) ×ˢ univ,
        (u q.1 q.2).re * deriv (deriv (fun s ↦ ψ s q.2)) q.1
      let III_R := ∫ q in Ioi (0 : ℝ) ×ˢ univ,
        (u q.1 q.2).re * (a q.1)⁻¹ ^ 2 * Δ (ψ q.1) q.2
      0 ≤ I_R ∧
      |II_R| ≤ C_t * R⁻¹ ^ 2 * I_R ^ (1 / p) * (testDecayTerm1 n c r₀ a R) ^ (1 / p') ∧
      |III_R| ≤ C_x * R⁻¹ ^ 2 * I_R ^ (1 / p) * (testDecayTerm2 n c r₀ p' a R) ^ (1 / p') := by
  intro p'
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp'_gt1 : 1 < p' := by dsimp [p']; rw [one_lt_div hp1_pos]; linarith
  have hp'_pos : 0 < p' := zero_lt_one.trans hp'_gt1
  have hpq : p.HolderConjugate p' := Real.HolderConjugate.conjExponent hp
  have hp'_sub1 : p' - 1 = p' / p := by dsimp [p']; field_simp [hp.ne', hp1_pos.ne']; ring
  let a_ext : ℝ → ℝ := fun s ↦ a (max 0 s)
  have ha_ext_cont : Continuous a_ext :=
    ha_cont.comp_continuous (continuous_const.max continuous_id) fun s ↦ le_max_left 0 s
  have ha_ext_pos : ∀ s : ℝ, 0 < a_ext s := fun s ↦ ha_pos (max 0 s) (le_max_left 0 s)
  let r_ext : ℝ → ℝ := fun t ↦ r₀ + ∫ s in (0 : ℝ)..t, c / a_ext s
  have hr_ext_cont : Continuous r_ext := by
    have hdiff : Differentiable ℝ (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, c / a_ext s) := by
      intro t
      have hcont_div : Continuous fun s : ℝ ↦ c / a_ext s :=
        continuous_const.div ha_ext_cont fun s ↦ (ha_ext_pos s).ne'
      exact (intervalIntegral.integral_hasDerivAt_right (hcont_div.intervalIntegrable 0 t)
        (hcont_div.stronglyMeasurableAtFilter volume (𝓝 t)) hcont_div.continuousAt).differentiableAt
    exact continuous_const.add hdiff.continuous
  have hr_eq_ext : ∀ t ≥ 0, charRadius c a r₀ t = r_ext t := by
    intro t ht; rw [charRadius_def]; dsimp [r_ext]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs; dsimp [a_ext]; rw [max_eq_right hs.1]
  have hr_pos : ∀ t ≥ 0, 0 < charRadius c a r₀ t := fun t ht ↦
    charRadius_pos hc.le ha_cont (fun s hs ↦ ha_pos s hs) hr₀ ht
  obtain ⟨C_t, hCt0, hCt⟩ := exists_bound_deriv2_t_compactScaledSpacetimeCutoffPow n hp'_gt1
  obtain ⟨C_x, hCx0, hCx⟩ := exists_bound_laplacian_compactScaledSpacetimeCutoffPow n hp'_gt1
  refine ⟨C_t, hCt0, C_x, hCx0, fun R hR ↦ ?_⟩
  intro ψ I_R II_R III_R
  let μ : Measure (ℝ × Space n) := volume.restrict (Ioi (0 : ℝ) ×ˢ univ)
  have hprod := prod_restrict_Ioi_univ n
  have hI_nonneg : 0 ≤ I_R := by
    refine setIntegral_nonneg (measurableSet_Ioi.prod MeasurableSet.univ) fun q hq ↦ ?_
    have hq1_pos : 0 < q.1 := hq.1
    dsimp [ψ]
    rw [compactScaledSpacetimeCutoffPow_eq_of_ge_neg_half hR (by linarith) q.2]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (ha_pos q.1 hq1_pos.le).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (scaledSpacetimeCutoffPow_nonneg R p' q.1 q.2)
  have hψ_cont : Continuous (Function.uncurry ψ) :=
    (contDiff_compactScaledSpacetimeCutoffPow hp'_gt1).continuous
  have hψ_supp : ∀ q : ℝ × Space n, 0 ≤ q.1 → ¬ (q.1 ≤ R ∧ ‖q.2‖ ≤ R) → ψ q.1 q.2 = 0 := by
    intro q hq0 hbox; dsimp [ψ]
    rw [compactScaledSpacetimeCutoffPow_eq_of_ge_neg_half hR (by linarith) q.2,
      scaledSpacetimeCutoffPow_eq_zero_of_outside hR hp'_pos hbox]
  have hint_h := locallyIntegrable_mul_compact_contOn (R := R) hsol.2.1
    (Complex.continuous_ofReal.comp hψ_cont).continuousOn
    (fun q hq0 hbox ↦ by dsimp [Function.uncurry]; simp [hψ_supp q hq0 hbox])
  have hint_Ip : Integrable (fun q : ℝ × Space n ↦
      a q.1 ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u q.1 q.2‖ ^ p * ψ q.1 q.2) μ := by
    have hcongr : (fun q : ℝ × Space n ↦
        a q.1 ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u q.1 q.2‖ ^ p * ψ q.1 q.2) =
        fun q : ℝ × Space n ↦ (-lam)⁻¹ *
          (((-lam * a q.1 ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u q.1 q.2‖ ^ p : ℝ) : ℂ) *
            (ψ q.1 q.2 : ℂ)).re := by
      ext q; simp; field_simp [hlam.ne']
    rw [hcongr]
    exact (Complex.reCLM.integrable_comp hint_h).const_mul (-lam)⁻¹
  have hu_meas : AEStronglyMeasurable (Function.uncurry u) μ :=
    (hsol.1.mono_measure
      (Measure.restrict_mono
        (Set.prod_mono Ioi_subset_Ici_self (subset_univ _)) le_rfl)).aestronglyMeasurable
  let u_m : ℝ × Space n → ℂ := hu_meas.mk (Function.uncurry u)
  have hu_ae_m : Function.uncurry u =ᵐ[μ] u_m := hu_meas.ae_eq_mk
  have hfps_prod : ∀ᵐ q : ℝ × Space n ∂μ, charRadius c a r₀ q.1 < ‖q.2‖ → u q.1 q.2 = 0 := by
    have hae1 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ᵐ x : Space n, u t x = u_m (t, x) := by
      dsimp only [μ] at hu_ae_m; rw [hprod] at hu_ae_m; exact Measure.ae_ae_of_ae_prod hu_ae_m
    have hae2 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        ∀ᵐ x : Space n, r_ext t < ‖x‖ → u_m (t, x) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hfps, hae1] with t ht hfps_t h_eq_t
      filter_upwards [hfps_t, h_eq_t] with x hx_fps hx_eq hx_gt
      rw [← hx_eq]; exact hx_fps (by rwa [hr_eq_ext t ht.le])
    have hmeas_set : MeasurableSet {q : ℝ × Space n | r_ext q.1 < ‖q.2‖ → u_m q = 0} := by
      have heq : {q : ℝ × Space n | r_ext q.1 < ‖q.2‖ → u_m q = 0} =
          {q : ℝ × Space n | ¬ (r_ext q.1 < ‖q.2‖)} ∪ {q : ℝ × Space n | u_m q = 0} := by
        ext q; simp [imp_iff_not_or]
      rw [heq]
      exact (isOpen_lt (hr_ext_cont.comp continuous_fst)
        (continuous_norm.comp continuous_snd)).measurableSet.compl.union
        (hu_meas.stronglyMeasurable_mk.measurable (measurableSet_singleton 0))
    have hae3 : ∀ᵐ q : ℝ × Space n ∂μ, r_ext q.1 < ‖q.2‖ → u_m q = 0 := by
      dsimp only [μ]; rw [hprod]; exact (Measure.ae_prod_iff_ae_ae hmeas_set).mpr hae2
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ),
      hu_ae_m, hae3] with q hq h_eq h_imp h_gt
    change Function.uncurry u q = 0
    rw [h_eq]; exact h_imp (by rwa [← hr_eq_ext q.1 hq.1.le])
  let F_p : ℝ × Space n → ℝ := fun q ↦
    a q.1 ^ (-((n : ℝ) * (p - 1) / (2 * p))) * ‖u q.1 q.2‖ *
      (scaledSpacetimeCutoff R q.1 q.2) ^ (p' / p)
  have hFp_meas : AEStronglyMeasurable F_p μ := by
    have hcont_a : Continuous fun q : ℝ × Space n ↦
        a_ext q.1 ^ (-((n : ℝ) * (p - 1) / (2 * p))) :=
      (ha_ext_cont.comp continuous_fst).rpow_const fun q ↦ Or.inl (ha_ext_pos q.1).ne'
    have hcont_cut : Continuous fun q : ℝ × Space n ↦
        (scaledSpacetimeCutoff R q.1 q.2) ^ (p' / p) := by
      simp_rw [scaledSpacetimeCutoff_def]
      exact ((contDiff_timeCutoff.continuous.comp (continuous_fst.div_const R)).mul
        ((contDiff_spaceCutoff n).continuous.comp (continuous_snd.const_smul R⁻¹))).rpow_const
        fun _ ↦ Or.inr (div_pos hp'_pos hp0).le
    refine ((hcont_a.aestronglyMeasurable.mul hu_meas.norm).mul
      hcont_cut.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
    dsimp [F_p, a_ext]
    rw [max_eq_right hq.1.le]
    rfl
  have hFp_pow : ∀ q ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Space n)),
      0 ≤ F_p q ∧ F_p q ^ p = a q.1 ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u q.1 q.2‖ ^ p * ψ q.1 q.2 := by
    intro q hq
    refine ⟨mul_nonneg (mul_nonneg (Real.rpow_nonneg (ha_pos q.1 hq.1.le).le _) (norm_nonneg _))
      (Real.rpow_nonneg (scaledSpacetimeCutoff_nonneg R q.1 q.2) _), ?_⟩
    have h1 : F_p q ^ p =
        (a q.1 ^ (-((n : ℝ) * (p - 1) / (2 * p)))) ^ p *
          ‖u q.1 q.2‖ ^ p * ((scaledSpacetimeCutoff R q.1 q.2) ^ (p' / p)) ^ p := by
      dsimp [F_p]
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (ha_pos q.1 hq.1.le).le _) (norm_nonneg _))
        (Real.rpow_nonneg (scaledSpacetimeCutoff_nonneg R q.1 q.2) _),
        Real.mul_rpow (Real.rpow_nonneg (ha_pos q.1 hq.1.le).le _) (norm_nonneg _)]
    rw [h1, ← Real.rpow_mul (ha_pos q.1 hq.1.le).le,
      ← Real.rpow_mul (scaledSpacetimeCutoff_nonneg R q.1 q.2),
      show -((n : ℝ) * (p - 1) / (2 * p)) * p = -((n : ℝ) * (p - 1) / 2) by
        field_simp [hp0.ne'],
      div_mul_cancel₀ _ hp0.ne']
    have hq1_pos : 0 < q.1 := hq.1
    dsimp [ψ]
    rw [compactScaledSpacetimeCutoffPow_eq_of_ge_neg_half hR (by linarith) q.2,
      scaledSpacetimeCutoffPow_def]
  have hmemLp_Fp : MemLp F_p (ENNReal.ofReal p) μ := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hFp_meas, ENNReal.toReal_ofReal hp0.le]
    have hcongr : lintegral μ (fun q ↦ ‖F_p q‖ₑ ^ p) =
        lintegral μ (fun q ↦
          ‖a q.1 ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u q.1 q.2‖ ^ p * ψ q.1 q.2‖ₑ) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
      obtain ⟨hnn, heq⟩ := hFp_pow q hq
      have hnn_rhs : 0 ≤ a q.1 ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u q.1 q.2‖ ^ p * ψ q.1 q.2 := by
        rw [← heq]; exact Real.rpow_nonneg hnn _
      rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hp0.le, heq,
        Real.eNorm_eq_ofReal hnn_rhs]
    have hfin := hint_Ip.2
    rw [HasFiniteIntegral] at hfin
    rw [hcongr]; exact hfin
  have hInt_Fp : ∫ q, F_p q ^ p ∂μ = I_R := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q hq ↦ ?_
    exact (hFp_pow q hq).2
  -- Bound on |II_R|
  let S₂ : Set (ℝ × Space n) :=
    {z : ℝ × Space n | R / 2 ≤ z.1 ∧ z.1 ≤ R ∧ ‖z.2‖ ≤ min R (r_ext z.1)}
  have hS₂_meas : MeasurableSet S₂ := by
    have heq : S₂ = {z : ℝ × Space n | R / 2 ≤ z.1} ∩ {z : ℝ × Space n | z.1 ≤ R} ∩
        {z : ℝ × Space n | ‖z.2‖ ≤ min R (r_ext z.1)} := by
      ext z; simp [S₂, and_assoc]
    rw [heq]
    exact ((isClosed_le (continuous_const (y := (R / 2 : ℝ))) continuous_fst).measurableSet.inter
      (isClosed_le continuous_fst (continuous_const (y := R))).measurableSet).inter
      (isClosed_le (continuous_norm.comp continuous_snd)
        (continuous_const.min (hr_ext_cont.comp continuous_fst))).measurableSet
  let G₂ : ℝ × Space n → ℝ := S₂.indicator fun z ↦ a z.1 ^ ((n : ℝ) * (p - 1) / (2 * p))
  have hG₂_nn : ∀ q : ℝ × Space n, 0 ≤ G₂ q := fun q ↦
    indicator_nonneg (fun z hz ↦ Real.rpow_nonneg (ha_pos z.1 (by linarith [hz.1])).le _) q
  have hG₂_meas : AEStronglyMeasurable G₂ μ := by
    have hcont : Continuous fun q : ℝ × Space n ↦
        a_ext q.1 ^ ((n : ℝ) * (p - 1) / (2 * p)) :=
      (ha_ext_cont.comp continuous_fst).rpow_const fun q ↦ Or.inl (ha_ext_pos q.1).ne'
    refine (hcont.aestronglyMeasurable.indicator hS₂_meas).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
    dsimp [G₂, a_ext]
    by_cases h : q ∈ S₂ <;> simp [h, max_eq_right hq.1.le]
  have hG₂_int : Integrable (fun q : ℝ × Space n ↦ G₂ q ^ p') μ := by
    let K : Set (ℝ × Space n) := Icc 0 R ×ˢ Metric.closedBall (0 : Space n) R
    have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall (0 : Space n) R)
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
      ((ha_ext_cont.comp continuous_fst).rpow_const
        fun q ↦ Or.inl (ha_ext_pos q.1).ne').continuousOn
    have hS₂_sub : S₂ ⊆ K := fun z hz ↦ by
      have hz' : R / 2 ≤ z.1 ∧ z.1 ≤ R ∧ ‖z.2‖ ≤ min R (r_ext z.1) := hz
      exact ⟨⟨by linarith [hz'.1], hz'.2.1⟩,
        Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hz'.2.2.trans (min_le_left R _))⟩
    have hfin_K : μ K < ⊤ := lt_of_le_of_lt (Measure.restrict_apply_le _ _) hK_comp.measure_lt_top
    refine Integrable.mono' ((integrableOn_const (hs := hfin_K.ne) (hC := ENNReal.coe_ne_top)
      (C := |M| ^ p')).integrable_indicator hK_comp.measurableSet)
      ((continuous_id.rpow_const fun _ ↦ Or.inr hp'_pos.le).comp_aestronglyMeasurable
        hG₂_meas) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hG₂_nn q) _)]
    by_cases hqS : q ∈ S₂
    · have hqK : q ∈ K := hS₂_sub hqS
      rw [indicator_of_mem hqK]; dsimp [G₂]; rw [indicator_of_mem hqS]
      have hM_q : |a_ext q.1 ^ ((n : ℝ) * (p - 1) / (2 * p))| ≤ M := hM q hqK
      have ha_eq_q : a_ext q.1 = a q.1 := by dsimp [a_ext]; rw [max_eq_right hq.1.le]
      rw [ha_eq_q] at hM_q
      have hle_M : a q.1 ^ ((n : ℝ) * (p - 1) / (2 * p)) ≤ M := le_of_abs_le hM_q
      have hnn_q : 0 ≤ a q.1 ^ ((n : ℝ) * (p - 1) / (2 * p)) :=
        Real.rpow_nonneg (ha_pos q.1 hq.1.le).le _
      exact Real.rpow_le_rpow hnn_q (hle_M.trans (le_abs_self M)) hp'_pos.le
    · dsimp [G₂]; rw [indicator_of_notMem hqS, Real.zero_rpow hp'_pos.ne']
      exact indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have hmemLp_G₂ : MemLp G₂ (ENNReal.ofReal p') μ := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp'_pos).ne'
      ENNReal.ofReal_ne_top hG₂_meas, ENNReal.toReal_ofReal hp'_pos.le]
    have hcongr : lintegral μ (fun q ↦ ‖G₂ q‖ₑ ^ p') =
        lintegral μ (fun q ↦ ENNReal.ofReal (G₂ q ^ p')) := by
      refine lintegral_congr_ae ?_
      filter_upwards with q
      have hnn : 0 ≤ G₂ q := hG₂_nn q
      rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hp'_pos.le]
    rw [hcongr]; exact hG₂_int.lintegral_lt_top
  have hInt_G₂ : ∫ q, G₂ q ^ p' ∂μ = testDecayTerm1 n c r₀ a R := by
    have hpow : (fun q : ℝ × Space n ↦ G₂ q ^ p') =
        S₂.indicator fun z ↦ a z.1 ^ ((n : ℝ) / 2) := by
      ext q; dsimp [G₂]
      by_cases hq : q ∈ S₂
      · rw [indicator_of_mem hq, indicator_of_mem hq,
          ← Real.rpow_mul (ha_pos q.1 (by linarith [hq.1])).le]
        congr 1; dsimp [p']; field_simp [hp.ne', hp1_pos.ne']
      · rw [indicator_of_notMem hq, indicator_of_notMem hq, Real.zero_rpow hp'_pos.ne']
    dsimp only [μ]
    rw [hpow, hprod, integral_prod (S₂.indicator fun z ↦ a z.1 ^ ((n : ℝ) / 2))
      (by rw [← hpow]; exact hG₂_int.mono_measure hprod.ge)]
    have h_inner : ∀ t ∈ Ioi (0 : ℝ),
        (∫ x : Space n, S₂.indicator (fun z ↦ a z.1 ^ ((n : ℝ) / 2)) (t, x)) =
          (Icc (R / 2) R).indicator
            (fun s ↦
              unitBallVol n * (min R (charRadius c a r₀ s)) ^ n * a s ^ ((n : ℝ) / 2)) t := by
      intro t ht
      by_cases ht_mem : t ∈ Icc (R / 2) R
      · rw [indicator_of_mem ht_mem]
        set ρ := min R (charRadius c a r₀ t)
        have hρ_pos : 0 < ρ := lt_min hR (hr_pos t ht.le)
        have hcongr_x : (fun x : Space n ↦ S₂.indicator (fun z ↦ a z.1 ^ ((n : ℝ) / 2)) (t, x)) =
            (Metric.closedBall (0 : Space n) ρ).indicator (fun _ ↦ a t ^ ((n : ℝ) / 2)) := by
          ext x
          by_cases hx : ‖x‖ ≤ ρ
          · have hxS : (t, x) ∈ S₂ :=
              ⟨ht_mem.1, ht_mem.2, by dsimp [ρ] at hx; dsimp; rw [← hr_eq_ext t ht.le]; exact hx⟩
            have hxB : x ∈ Metric.closedBall (0 : Space n) ρ :=
              Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx)
            rw [indicator_of_mem hxS, indicator_of_mem hxB]
          · have hxS : (t, x) ∉ S₂ :=
              fun h ↦ by
                rcases h with ⟨_, _, h3⟩
                exact hx (by dsimp [ρ]; rw [hr_eq_ext t ht.le]; exact h3)
            have hxB : x ∉ Metric.closedBall (0 : Space n) ρ := fun h ↦
              hx (by rw [Metric.mem_closedBall, dist_zero_right] at h; exact h)
            rw [indicator_of_notMem hxS, indicator_of_notMem hxB]
        rw [hcongr_x, integral_indicator Metric.isClosed_closedBall.measurableSet,
          setIntegral_const, smul_eq_mul]
        have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
        have : Nontrivial (Space n) :=
          ⟨⟨0, WithLp.toLp 2 fun _ ↦ (1 : ℝ), fun h ↦ by
            have := congr_fun (congrArg WithLp.ofLp h) ⟨0, hn_pos⟩; simp at this⟩⟩
        have hvol : volume.real (Metric.closedBall (0 : Space n) ρ) = unitBallVol n * ρ ^ n := by
          rw [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball,
            Measure.addHaar_ball_of_pos volume (0 : Space n) hρ_pos, ENNReal.toReal_mul,
            unitBallVol_def, measureReal_def, finrank_euclideanSpace_fin,
            ENNReal.toReal_ofReal (pow_nonneg hρ_pos.le n), mul_comm]
        rw [hvol]
      · rw [indicator_of_notMem ht_mem]
        have hcongr_x : (fun x : Space n ↦ S₂.indicator (fun z ↦ a z.1 ^ ((n : ℝ) / 2)) (t, x)) =
            fun _ ↦ 0 := by
          ext x
          exact indicator_of_notMem (f := fun z : ℝ × Space n ↦ a z.1 ^ ((n : ℝ) / 2))
            fun (h : (t, x) ∈ S₂) ↦ ht_mem ⟨h.1, h.2.1⟩
        rw [hcongr_x, integral_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi h_inner,
      integral_indicator measurableSet_Icc,
      Measure.restrict_restrict_of_subset
        (Icc_subset_Ioi_iff (by linarith) |>.mpr (by linarith)),
      integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : R / 2 ≤ R)]
    rw [testDecayTerm1_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have h_pt_II : ∀ᵐ q : ℝ × Space n ∂μ,
      |(u q.1 q.2).re * deriv (deriv (fun s ↦ ψ s q.2)) q.1| ≤
        C_t * R⁻¹ ^ 2 * (F_p q * G₂ q) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ), hfps_prod] with
      q hq hfps_q
    rw [abs_mul]
    by_cases hu0 : u q.1 q.2 = 0
    · simp only [hu0, Complex.zero_re, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg hCt0 (sq_nonneg _)) (mul_nonneg (hFp_pow q hq).1 (hG₂_nn q))
    · have hxr : ‖q.2‖ ≤ charRadius c a r₀ q.1 := by
        by_contra hgt; push Not at hgt; exact hu0 (hfps_q hgt)
      have hb := hCt hR hq.1.le q.2
      by_cases hbox : q.1 ∈ Icc (R / 2) R ∧ q.2 ∈ Metric.closedBall (0 : Space n) R
      · have hqS : q ∈ S₂ := ⟨hbox.1.1, hbox.1.2,
          le_min (by have := Metric.mem_closedBall.mp hbox.2; rwa [dist_zero_right] at this)
            (by rwa [← hr_eq_ext q.1 hq.1.le])⟩
        have hb' : |deriv (deriv (fun s ↦ ψ s q.2)) q.1| ≤
            C_t * R⁻¹ ^ 2 * scaledSpacetimeCutoff R q.1 q.2 ^ (p' / p) := by
          simpa [indicator_of_mem hbox.1, indicator_of_mem hbox.2, hp'_sub1] using hb
        have ha_cancel : a q.1 ^ (-((n : ℝ) * (p - 1) / (2 * p))) *
            a q.1 ^ ((n : ℝ) * (p - 1) / (2 * p)) = 1 := by
          rw [← Real.rpow_add (ha_pos q.1 hq.1.le), neg_add_cancel, Real.rpow_zero]
        have hFG : F_p q * G₂ q =
            ‖u q.1 q.2‖ * scaledSpacetimeCutoff R q.1 q.2 ^ (p' / p) := by
          dsimp [F_p, G₂]; rw [indicator_of_mem hqS]
          calc a q.1 ^ (-((n : ℝ) * (p - 1) / (2 * p))) * ‖u q.1 q.2‖ *
                scaledSpacetimeCutoff R q.1 q.2 ^ (p' / p) *
                a q.1 ^ ((n : ℝ) * (p - 1) / (2 * p))
              = (a q.1 ^ (-((n : ℝ) * (p - 1) / (2 * p))) *
                  a q.1 ^ ((n : ℝ) * (p - 1) / (2 * p))) *
                  (‖u q.1 q.2‖ * scaledSpacetimeCutoff R q.1 q.2 ^ (p' / p)) := by ring
            _ = ‖u q.1 q.2‖ * scaledSpacetimeCutoff R q.1 q.2 ^ (p' / p) := by
                rw [ha_cancel, one_mul]
        rw [hFG]
        calc |(u q.1 q.2).re| * |deriv (deriv (fun s ↦ ψ s q.2)) q.1|
            ≤ ‖u q.1 q.2‖ * (C_t * R⁻¹ ^ 2 * scaledSpacetimeCutoff R q.1 q.2 ^ (p' / p)) :=
              mul_le_mul (Complex.abs_re_le_norm _) hb' (abs_nonneg _) (norm_nonneg _)
          _ = C_t * R⁻¹ ^ 2 * (‖u q.1 q.2‖ * scaledSpacetimeCutoff R q.1 q.2 ^ (p' / p)) := by ring
      · have h0 : C_t * R⁻¹ ^ 2 * Set.indicator (Icc (R / 2) R) (fun _ ↦ (1 : ℝ)) q.1 *
            Set.indicator (Metric.closedBall (0 : Space n) R) (fun _ ↦ (1 : ℝ)) q.2 *
            scaledSpacetimeCutoff R q.1 q.2 ^ (p' - 1) = 0 := by
          rw [not_and_or] at hbox
          rcases hbox with ht | hx
          · simp [indicator_of_notMem ht]
          · simp [indicator_of_notMem hx]
        rw [h0, abs_nonpos_iff] at hb
        rw [hb, abs_zero, mul_zero]
        exact mul_nonneg (mul_nonneg hCt0 (sq_nonneg _)) (mul_nonneg (hFp_pow q hq).1 (hG₂_nn q))
  have hFp_ae_nn : ∀ᵐ q : ℝ × Space n ∂μ, 0 ≤ F_p q := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
    exact (hFp_pow q hq).1
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal p') 1 := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hp'_pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      hpq.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]⟩
  have hholder_II := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    hFp_ae_nn (ae_of_all _ hG₂_nn) hmemLp_Fp hmemLp_G₂
  have hII_bound :
      |II_R| ≤ C_t * R⁻¹ ^ 2 * I_R ^ (1 / p) * (testDecayTerm1 n c r₀ a R) ^ (1 / p') := by
    have h1 : |II_R| ≤ ∫ q, |(u q.1 q.2).re * deriv (deriv (fun s ↦ ψ s q.2)) q.1| ∂μ := by
      dsimp only [II_R, μ]; simp_rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    have h2 : (∫ q, |(u q.1 q.2).re * deriv (deriv (fun s ↦ ψ s q.2)) q.1| ∂μ) ≤
        C_t * R⁻¹ ^ 2 * ∫ q, F_p q * G₂ q ∂μ := by
      have hmeas_II : AEStronglyMeasurable
          (fun q : ℝ × Space n ↦ |(u q.1 q.2).re * deriv (deriv (fun s ↦ ψ s q.2)) q.1|) μ :=
        ((Complex.reCLM.continuous.comp_aestronglyMeasurable hu_meas).mul
          (cont_deriv2_t_compactScaledSpacetimeCutoffPow
            (R := R) hp'_gt1).aestronglyMeasurable).norm
      rw [← integral_const_mul]
      refine integral_mono_ae
        (((hmemLp_Fp.integrable_mul hmemLp_G₂).const_mul (C_t * R⁻¹ ^ 2)).mono' hmeas_II
          (by filter_upwards [h_pt_II] with q hq; rw [Real.norm_eq_abs, abs_abs]; exact hq))
        ((hmemLp_Fp.integrable_mul hmemLp_G₂).const_mul _) h_pt_II
    rw [hInt_Fp, hInt_G₂] at hholder_II
    calc |II_R| ≤ C_t * R⁻¹ ^ 2 * ∫ q, F_p q * G₂ q ∂μ := h1.trans h2
      _ ≤ C_t * R⁻¹ ^ 2 * (I_R ^ (1 / p) * (testDecayTerm1 n c r₀ a R) ^ (1 / p')) :=
          mul_le_mul_of_nonneg_left hholder_II (mul_nonneg hCt0 (sq_nonneg _))
      _ = C_t * R⁻¹ ^ 2 * I_R ^ (1 / p) * (testDecayTerm1 n c r₀ a R) ^ (1 / p') := by ring
  -- Bound on |III_R|
  let S₃ : Set (ℝ × Space n) :=
    {z : ℝ × Space n | 0 ≤ z.1 ∧ z.1 ≤ R ∧ R / 2 < ‖z.2‖ ∧ ‖z.2‖ < min R (r_ext z.1)}
  have hS₃_meas : MeasurableSet S₃ := by
    have heq : S₃ = {z : ℝ × Space n | 0 ≤ z.1} ∩ {z : ℝ × Space n | z.1 ≤ R} ∩
        {z : ℝ × Space n | R / 2 < ‖z.2‖} ∩ {z : ℝ × Space n | ‖z.2‖ < min R (r_ext z.1)} := by
      ext z; simp [S₃, and_assoc]
    rw [heq]
    have h1 : MeasurableSet {z : ℝ × Space n | 0 ≤ z.1} :=
      (isClosed_le continuous_const continuous_fst).measurableSet
    have h2 : MeasurableSet {z : ℝ × Space n | z.1 ≤ R} :=
      (isClosed_le continuous_fst continuous_const).measurableSet
    have h3 : MeasurableSet {z : ℝ × Space n | R / 2 < ‖z.2‖} :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).measurableSet
    have h4 : MeasurableSet {z : ℝ × Space n | ‖z.2‖ < min R (r_ext z.1)} :=
      (isOpen_lt (continuous_norm.comp continuous_snd)
        (continuous_const.min (hr_ext_cont.comp continuous_fst))).measurableSet
    exact ((h1.inter h2).inter h3).inter h4
  let G₃ : ℝ × Space n → ℝ := S₃.indicator fun z ↦ a z.1 ^ ((n : ℝ) * (p - 1) / (2 * p) - 2)
  have hG₃_nn : ∀ q : ℝ × Space n, 0 ≤ G₃ q := fun q ↦
    indicator_nonneg (fun z hz ↦ by
      rcases hz with ⟨hz1, _⟩; exact Real.rpow_nonneg (ha_pos z.1 hz1).le _) q
  have hG₃_meas : AEStronglyMeasurable G₃ μ := by
    have hcont : Continuous fun q : ℝ × Space n ↦
        a_ext q.1 ^ ((n : ℝ) * (p - 1) / (2 * p) - 2) :=
      (ha_ext_cont.comp continuous_fst).rpow_const fun q ↦ Or.inl (ha_ext_pos q.1).ne'
    refine (hcont.aestronglyMeasurable.indicator hS₃_meas).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
    dsimp [G₃, a_ext]
    by_cases h : q ∈ S₃ <;> simp [h, max_eq_right hq.1.le]
  have hG₃_int : Integrable (fun q : ℝ × Space n ↦ G₃ q ^ p') μ := by
    let K : Set (ℝ × Space n) := Icc 0 R ×ˢ Metric.closedBall (0 : Space n) R
    have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall (0 : Space n) R)
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
      ((ha_ext_cont.comp continuous_fst).rpow_const
        fun q ↦ Or.inl (ha_ext_pos q.1).ne').continuousOn
    have hS₃_sub : S₃ ⊆ K := fun z hz ↦ by
      have hz' : 0 ≤ z.1 ∧ z.1 ≤ R ∧ R / 2 < ‖z.2‖ ∧ ‖z.2‖ < min R (r_ext z.1) := hz
      exact ⟨⟨hz'.1, hz'.2.1⟩, Metric.mem_closedBall.mpr
        (by rw [dist_zero_right]; exact hz'.2.2.2.le.trans (min_le_left R _))⟩
    have hfin_K : μ K < ⊤ := lt_of_le_of_lt (Measure.restrict_apply_le _ _) hK_comp.measure_lt_top
    refine Integrable.mono' ((integrableOn_const (hs := hfin_K.ne) (hC := ENNReal.coe_ne_top)
      (C := |M| ^ p')).integrable_indicator hK_comp.measurableSet)
      ((continuous_id.rpow_const fun _ ↦ Or.inr hp'_pos.le).comp_aestronglyMeasurable
        hG₃_meas) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hG₃_nn q) _)]
    by_cases hqS : q ∈ S₃
    · have hqK : q ∈ K := hS₃_sub hqS
      rw [indicator_of_mem hqK]; dsimp [G₃]; rw [indicator_of_mem hqS]
      have hM_q : |a_ext q.1 ^ ((n : ℝ) * (p - 1) / (2 * p) - 2)| ≤ M := hM q hqK
      have ha_eq_q : a_ext q.1 = a q.1 := by dsimp [a_ext]; rw [max_eq_right hq.1.le]
      rw [ha_eq_q] at hM_q
      have hle_M : a q.1 ^ ((n : ℝ) * (p - 1) / (2 * p) - 2) ≤ M := le_of_abs_le hM_q
      have hnn_q : 0 ≤ a q.1 ^ ((n : ℝ) * (p - 1) / (2 * p) - 2) :=
        Real.rpow_nonneg (ha_pos q.1 hq.1.le).le _
      exact Real.rpow_le_rpow hnn_q (hle_M.trans (le_abs_self M)) hp'_pos.le
    · dsimp [G₃]; rw [indicator_of_notMem hqS, Real.zero_rpow hp'_pos.ne']
      exact indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have hmemLp_G₃ : MemLp G₃ (ENNReal.ofReal p') μ := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp'_pos).ne'
      ENNReal.ofReal_ne_top hG₃_meas, ENNReal.toReal_ofReal hp'_pos.le]
    have hcongr : lintegral μ (fun q ↦ ‖G₃ q‖ₑ ^ p') =
        lintegral μ (fun q ↦ ENNReal.ofReal (G₃ q ^ p')) := by
      refine lintegral_congr_ae ?_
      filter_upwards with q
      have hnn : 0 ≤ G₃ q := hG₃_nn q
      rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hp'_pos.le]
    rw [hcongr]; exact hG₃_int.lintegral_lt_top
  have hInt_G₃ : ∫ q, G₃ q ^ p' ∂μ = testDecayTerm2 n c r₀ p' a R := by
    have hpow : (fun q : ℝ × Space n ↦ G₃ q ^ p') =
        S₃.indicator fun z ↦ a z.1 ^ ((n : ℝ) / 2 - 2 * p') := by
      ext q; dsimp [G₃]
      by_cases hq : q ∈ S₃
      · rw [indicator_of_mem hq, indicator_of_mem hq, ← Real.rpow_mul (ha_pos q.1 hq.1).le]
        congr 1; dsimp [p']; field_simp [hp.ne', hp1_pos.ne']
      · rw [indicator_of_notMem hq, indicator_of_notMem hq, Real.zero_rpow hp'_pos.ne']
    dsimp only [μ]
    rw [hpow, hprod, integral_prod (S₃.indicator fun z ↦ a z.1 ^ ((n : ℝ) / 2 - 2 * p'))
      (by rw [← hpow]; exact hG₃_int.mono_measure hprod.ge)]
    have h_inner : ∀ t ∈ Ioi (0 : ℝ),
        (∫ x : Space n, S₃.indicator (fun z ↦ a z.1 ^ ((n : ℝ) / 2 - 2 * p')) (t, x)) =
          (Icc (0 : ℝ) R).indicator (fun s ↦
            volume.real {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ s)} *
              a s ^ ((n : ℝ) / 2 - 2 * p')) t := by
      intro t ht
      by_cases ht_mem : t ∈ Icc (0 : ℝ) R
      · rw [indicator_of_mem ht_mem]
        let A_t : Set (Space n) := {x : Space n | R / 2 < ‖x‖ ∧ ‖x‖ < min R (charRadius c a r₀ t)}
        have hA_meas : MeasurableSet A_t :=
          (isOpen_lt continuous_const continuous_norm).measurableSet.inter
            (isOpen_lt continuous_norm continuous_const).measurableSet
        have hcongr_x : (fun x : Space n ↦
            S₃.indicator (fun z ↦ a z.1 ^ ((n : ℝ) / 2 - 2 * p')) (t, x)) =
            A_t.indicator (fun _ ↦ a t ^ ((n : ℝ) / 2 - 2 * p')) := by
          ext x
          by_cases hx : x ∈ A_t
          · have hxS : (t, x) ∈ S₃ := ⟨ht_mem.1, ht_mem.2, hx.1,
              by dsimp; rw [← hr_eq_ext t ht.le]; exact hx.2⟩
            rw [indicator_of_mem hxS, indicator_of_mem hx]
          · have hxS : (t, x) ∉ S₃ := fun h ↦ hx ⟨h.2.2.1,
              by rw [hr_eq_ext t ht.le]; exact h.2.2.2⟩
            rw [indicator_of_notMem hxS, indicator_of_notMem hx]
        rw [hcongr_x, integral_indicator hA_meas, setIntegral_const, smul_eq_mul]
      · rw [indicator_of_notMem ht_mem]
        have ht_gt : R < t := by by_contra hle; push Not at hle; exact ht_mem ⟨ht.le, hle⟩
        have hcongr_x : (fun x : Space n ↦
            S₃.indicator (fun z ↦ a z.1 ^ ((n : ℝ) / 2 - 2 * p')) (t, x)) = fun _ ↦ 0 := by
          ext x
          exact indicator_of_notMem (f := fun z : ℝ × Space n ↦ a z.1 ^ ((n : ℝ) / 2 - 2 * p'))
            fun (h : (t, x) ∈ S₃) ↦ not_lt_of_ge h.2.1 ht_gt
        rw [hcongr_x, integral_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi h_inner,
      integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc,
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le hR.le,
      ← testDecayTerm2_def]
  have h_no_sph : ∀ᵐ q : ℝ × Space n ∂μ,
      ‖q.2‖ ≠ R / 2 ∧ ‖q.2‖ ≠ min R (r_ext q.1) := by
    dsimp only [μ]; rw [hprod]
    have hmeas_sph :
        MeasurableSet {q : ℝ × Space n | ‖q.2‖ ≠ R / 2 ∧ ‖q.2‖ ≠ min R (r_ext q.1)} :=
      ((isClosed_eq (continuous_norm.comp continuous_snd)
        continuous_const).measurableSet.compl).inter
        ((isClosed_eq (continuous_norm.comp continuous_snd)
          (continuous_const.min (hr_ext_cont.comp continuous_fst))).measurableSet.compl)
    refine (Measure.ae_prod_iff_ae_ae hmeas_sph).mpr (ae_of_all _ fun t ↦ ?_)
    have h1 : ∀ᵐ x : Space n, ‖x‖ ≠ R / 2 :=
      ae_iff.mpr (by simpa [Classical.not_not] using sphere_volume_zero hn (R / 2))
    have h2 : ∀ᵐ x : Space n, ‖x‖ ≠ min R (r_ext t) :=
      ae_iff.mpr (by simpa [Classical.not_not] using sphere_volume_zero hn (min R (r_ext t)))
    filter_upwards [h1, h2] with x hx1 hx2; exact ⟨hx1, hx2⟩
  have h_pt_III : ∀ᵐ q : ℝ × Space n ∂μ,
      |(u q.1 q.2).re * (a q.1)⁻¹ ^ 2 * Δ (ψ q.1) q.2| ≤
        C_x * R⁻¹ ^ 2 * (F_p q * G₃ q) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ),
      hfps_prod, h_no_sph] with q hq hfps_q hsph_q
    rw [abs_mul, abs_mul, abs_pow, abs_inv, abs_of_pos (ha_pos q.1 hq.1.le)]
    by_cases hu0 : u q.1 q.2 = 0
    · simp only [hu0, Complex.zero_re, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg hCx0 (sq_nonneg _)) (mul_nonneg (hFp_pow q hq).1 (hG₃_nn q))
    · have hxr : ‖q.2‖ ≤ charRadius c a r₀ q.1 := by
        by_contra hgt; push Not at hgt; exact hu0 (hfps_q hgt)
      have hb := hCx hR hq.1.le q.2
      by_cases hbox : q.1 ∈ Icc (0 : ℝ) R ∧ q.2 ∈ {y : Space n | R / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ R}
      · have hxr' : ‖q.2‖ ≤ min R (r_ext q.1) :=
          le_min hbox.2.2 (by rwa [← hr_eq_ext q.1 hq.1.le])
        have hqS : q ∈ S₃ := ⟨hbox.1.1, hbox.1.2, lt_of_le_of_ne hbox.2.1 hsph_q.1.symm,
          lt_of_le_of_ne hxr' hsph_q.2⟩
        have hb' : |Δ (ψ q.1) q.2| ≤
            C_x * R⁻¹ ^ 2 * scaledSpacetimeCutoff R q.1 q.2 ^ (p' / p) := by
          simpa [indicator_of_mem hbox.1, indicator_of_mem hbox.2, hp'_sub1] using hb
        have ha_split : (a q.1)⁻¹ ^ 2 =
            a q.1 ^ ((n : ℝ) * (p - 1) / (2 * p) - 2) *
              a q.1 ^ (-((n : ℝ) * (p - 1) / (2 * p))) := by
          rw [← Real.rpow_add (ha_pos q.1 hq.1.le),
            show (n : ℝ) * (p - 1) / (2 * p) - 2 +
              -((n : ℝ) * (p - 1) / (2 * p)) = (-2 : ℝ) by ring,
            Real.rpow_neg (ha_pos q.1 hq.1.le).le, Real.rpow_two, inv_pow]
        have hFG : F_p q * G₃ q =
            (a q.1)⁻¹ ^ 2 * (‖u q.1 q.2‖ * scaledSpacetimeCutoff R q.1 q.2 ^ (p' / p)) := by
          dsimp [F_p, G₃]; rw [indicator_of_mem hqS, ha_split]; ring
        rw [hFG]
        calc |(u q.1 q.2).re| * (a q.1)⁻¹ ^ 2 * |Δ (ψ q.1) q.2|
            ≤ ‖u q.1 q.2‖ * (a q.1)⁻¹ ^ 2 *
                (C_x * R⁻¹ ^ 2 * scaledSpacetimeCutoff R q.1 q.2 ^ (p' / p)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (sq_nonneg _))
                hb' (abs_nonneg _) (mul_nonneg (norm_nonneg _) (sq_nonneg _))
          _ = C_x * R⁻¹ ^ 2 *
                ((a q.1)⁻¹ ^ 2 * (‖u q.1 q.2‖ * scaledSpacetimeCutoff R q.1 q.2 ^ (p' / p))) := by
              ring
      · have h0 : C_x * R⁻¹ ^ 2 * Set.indicator (Icc 0 R) (fun _ ↦ (1 : ℝ)) q.1 *
            Set.indicator {y : Space n | R / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ R} (fun _ ↦ (1 : ℝ)) q.2 *
            scaledSpacetimeCutoff R q.1 q.2 ^ (p' - 1) = 0 := by
          rw [not_and_or] at hbox
          rcases hbox with ht | hx
          · simp [indicator_of_notMem ht]
          · simp [indicator_of_notMem hx]
        rw [h0, abs_nonpos_iff] at hb
        rw [hb, abs_zero, mul_zero]
        exact mul_nonneg (mul_nonneg hCx0 (sq_nonneg _)) (mul_nonneg (hFp_pow q hq).1 (hG₃_nn q))
  have hholder_III := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    hFp_ae_nn (ae_of_all _ hG₃_nn) hmemLp_Fp hmemLp_G₃
  have hIII_bound :
      |III_R| ≤ C_x * R⁻¹ ^ 2 * I_R ^ (1 / p) * (testDecayTerm2 n c r₀ p' a R) ^ (1 / p') := by
    have h1 : |III_R| ≤ ∫ q, |(u q.1 q.2).re * (a q.1)⁻¹ ^ 2 * Δ (ψ q.1) q.2| ∂μ := by
      dsimp only [III_R, μ]; simp_rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    have h2 : (∫ q, |(u q.1 q.2).re * (a q.1)⁻¹ ^ 2 * Δ (ψ q.1) q.2| ∂μ) ≤
        C_x * R⁻¹ ^ 2 * ∫ q, F_p q * G₃ q ∂μ := by
      have hmeas_III : AEStronglyMeasurable
          (fun q : ℝ × Space n ↦ |(u q.1 q.2).re * (a q.1)⁻¹ ^ 2 * Δ (ψ q.1) q.2|) μ := by
        have ha_inv2_cont : Continuous fun q : ℝ × Space n ↦ (a_ext q.1)⁻¹ ^ 2 :=
          ((ha_ext_cont.comp continuous_fst).inv₀ fun q ↦ (ha_ext_pos q.1).ne').pow 2
        refine (((Complex.reCLM.continuous.comp_aestronglyMeasurable hu_meas).mul
          ha_inv2_cont.aestronglyMeasurable).mul
          (cont_laplacian_compactScaledSpacetimeCutoffPow
            (R := R) hp'_gt1).aestronglyMeasurable).norm.congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
        dsimp [a_ext]
        rw [max_eq_right hq.1.le]
        rfl
      rw [← integral_const_mul]
      refine integral_mono_ae
        (((hmemLp_Fp.integrable_mul hmemLp_G₃).const_mul (C_x * R⁻¹ ^ 2)).mono' hmeas_III
          (by filter_upwards [h_pt_III] with q hq; rw [Real.norm_eq_abs, abs_abs]; exact hq))
        ((hmemLp_Fp.integrable_mul hmemLp_G₃).const_mul _) h_pt_III
    rw [hInt_Fp, hInt_G₃] at hholder_III
    calc |III_R| ≤ C_x * R⁻¹ ^ 2 * ∫ q, F_p q * G₃ q ∂μ := h1.trans h2
      _ ≤ C_x * R⁻¹ ^ 2 * (I_R ^ (1 / p) * (testDecayTerm2 n c r₀ p' a R) ^ (1 / p')) :=
          mul_le_mul_of_nonneg_left hholder_III (mul_nonneg hCx0 (sq_nonneg _))
      _ = C_x * R⁻¹ ^ 2 * I_R ^ (1 / p) * (testDecayTerm2 n c r₀ p' a R) ^ (1 / p') := by ring
  exact ⟨hI_nonneg, hII_bound, hIII_bound⟩

/-! ### Vanishing a.e. and main nonexistence theorem -/

/-- **Vanishing of global weak solutions under Theorem 1.2**: under the assumptions of
Theorem 1.2, any global weak solution `u` of `(Cauchy)` vanishes almost
everywhere on $(0, \infty) \times \mathbb{R}^n$. -/
theorem ae_eq_zero_of_weak_nlkg_solution {n : ℕ} (hn : 1 ≤ n)
    {c lam p r₀ θ N : ℝ} {a Msq : ℝ → ℝ}
    {u : ℝ → Space n → ℂ} {u₀ u₁ : Space n → ℂ}
    (hc : 0 < c) (hlam : 0 < lam) (hp : 1 < p) (hr₀ : 0 < r₀)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hN : 0 ≤ N)
    (ha_cont : ContinuousOn a (Ici 0)) (ha_pos : ∀ t ≥ 0, 0 < a t)
    (hM_cont : ContinuousOn Msq (Ici 0))
    (hu₀ : Integrable u₀ volume) (hu₁ : Integrable u₁ volume)
    (hsupp₁ : ∀ x : Space n, r₀ < ‖x‖ → u₁ x = 0)
    (hasymp : FlrwAsymptoticConditions n lam p c r₀ θ N a Msq)
    (hS_lt : initialDataThreshold n lam p c r₀ θ N a Msq < weakInitialMass0 u₀)
    (hw₁ : c * N * weakInitialMass0 u₀ ≤ weakInitialMass1 u₁)
    (hsol : IsWeakGlobalNLKGSolution c lam p a (fun t ↦ (Msq t : ℂ)) u u₀ u₁)
    (hfps : HasFinitePropagationSpeed c a r₀ u)
    (hMu_int : Integrable (fun q : ℝ × Space n ↦ (Msq q.1 : ℂ) * u q.1 q.2)
      (volume.restrict (Ioi (0 : ℝ) ×ˢ univ))) :
    Function.uncurry u =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)] 0 := by
  obtain ⟨hM_le, hM_nonneg, hS_bdd, ht1, ht2⟩ := hasymp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  set p' := p / (p - 1)
  have hp'_gt1 : 1 < p' := by dsimp [p']; rw [one_lt_div hp1_pos]; linarith
  have hp'_pos : 0 < p' := zero_lt_one.trans hp'_gt1
  let μ : Measure (ℝ × Space n) := volume.restrict (Ioi (0 : ℝ) ×ˢ univ)
  have hprod := prod_restrict_Ioi_univ n
  have hmass_ge := ae_spatial_mass_ge_initial hn hc hlam hp hr₀ hθ0 hθ1 hN ha_cont ha_pos
    hM_cont hM_nonneg hu₀ hu₁ hS_bdd hS_lt hw₁ hsol hfps
  have hw₀_pos : 0 < weakInitialMass0 u₀ := by
    have h0_le : 0 ≤ initialDataThreshold n lam p c r₀ θ N a Msq := by
      rw [initialDataThreshold_def]
      have h1_nn : 0 ≤ Real.exp (-c * N * (1 : ℝ)) *
          ((N ^ 2 + Msq 1) / ((1 - θ) * nlkgCoeffB n lam p c r₀ a 1)) ^ (1 / (p - 1)) :=
        mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (div_nonneg (hM_nonneg 1 zero_le_one)
          (mul_nonneg (sub_nonneg.mpr hθ1.le) (nlkgCoeffB_pos hlam (ha_pos 1 zero_le_one)
            (charRadius_pos hc.le ha_cont (fun s hs ↦ ha_pos s hs)
              hr₀ zero_le_one)).le)) _)
      exact h1_nn.trans (le_csSup hS_bdd ⟨⟨1, zero_lt_one⟩, rfl⟩)
    exact lt_of_le_of_lt h0_le hS_lt
  have hw₁_nonneg : 0 ≤ weakInitialMass1 u₁ :=
    le_trans (mul_nonneg (mul_nonneg hc.le hN) hw₀_pos.le) hw₁
  obtain ⟨C_t, hCt0, C_x, hCx0, h_holder⟩ :=
    holder_bounds_II_III hn hc hlam hp hr₀ ha_cont ha_pos hsol hfps
  let R_k : ℕ → ℝ := fun k ↦ 2 * ((k : ℝ) + 1) + 2 * r₀
  have hRk_ge : ∀ k : ℕ, 2 * r₀ ≤ R_k k := fun k ↦ by
    dsimp [R_k]; linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  have hRk_pos : ∀ k : ℕ, 0 < R_k k := fun k ↦ by linarith [hRk_ge k]
  have hRk_tendsto : Tendsto R_k atTop atTop := by
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun x : ℝ ↦ 2 * (x + 1) + 2 * r₀) atTop atTop :=
      ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two).atTop_add
        tendsto_const_nhds
    exact h2.comp h1
  let ψ_k : ℕ → ℝ → Space n → ℝ := fun k ↦ compactScaledSpacetimeCutoffPow (R_k k) p'
  let I_k : ℕ → ℝ := fun k ↦ ∫ q in Ioi (0 : ℝ) ×ˢ univ,
    a q.1 ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u q.1 q.2‖ ^ p * ψ_k k q.1 q.2
  let IV_k : ℕ → ℝ := fun k ↦ ∫ q in Ioi (0 : ℝ) ×ˢ univ,
    (u q.1 q.2).re * Msq q.1 * ψ_k k q.1 q.2
  have hIV_tendsto : Tendsto IV_k atTop (𝓝 (∫ q in Ioi (0 : ℝ) ×ˢ univ,
      (u q.1 q.2).re * Msq q.1)) := by
    dsimp only [IV_k]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun q : ℝ × Space n ↦ ‖(Msq q.1 : ℂ) * u q.1 q.2‖)
      (F_measurable := ?_) (h_bound := ?_) (bound_integrable := hMu_int.norm) (h_lim := ?_)
    · intro k
      have hre_meas : AEStronglyMeasurable
          (fun q : ℝ × Space n ↦ (u q.1 q.2).re * Msq q.1)
          (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
        have hcongr_re : (fun q : ℝ × Space n ↦ ((Msq q.1 : ℂ) * u q.1 q.2).re) =
            fun q : ℝ × Space n ↦ (u q.1 q.2).re * Msq q.1 := by
          ext q; simp; ring
        rw [← hcongr_re]
        exact (Complex.reCLM.integrable_comp hMu_int).aestronglyMeasurable
      exact hre_meas.mul
        ((contDiff_compactScaledSpacetimeCutoffPow hp'_gt1).continuous.aestronglyMeasurable)
    · intro k
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
      have hq1_pos : 0 < q.1 := hq.1
      have hψ_nn : 0 ≤ ψ_k k q.1 q.2 := by
        dsimp [ψ_k]
        rw [compactScaledSpacetimeCutoffPow_eq_of_ge_neg_half
          (hRk_pos k) (by linarith [hRk_pos k]) q.2]
        exact scaledSpacetimeCutoffPow_nonneg _ _ _ _
      have hψ_le : ψ_k k q.1 q.2 ≤ 1 := by
        dsimp [ψ_k]
        rw [compactScaledSpacetimeCutoffPow_eq_of_ge_neg_half
          (hRk_pos k) (by linarith [hRk_pos k]) q.2]
        exact scaledSpacetimeCutoffPow_le_one hp'_pos.le _ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hψ_nn]
      have hre_le : |(u q.1 q.2).re * Msq q.1| ≤ ‖(Msq q.1 : ℂ) * u q.1 q.2‖ := by
        have : (u q.1 q.2).re * Msq q.1 = ((Msq q.1 : ℂ) * u q.1 q.2).re := by simp; ring
        rw [this]; exact Complex.abs_re_le_norm _
      exact le_trans (mul_le_mul_of_nonneg_left hψ_le (abs_nonneg _)) (by simpa using hre_le)
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
      have hq1_pos : 0 < q.1 := hq.1
      have hev1 : ∀ᶠ k in atTop, 2 * max q.1 ‖q.2‖ ≤ R_k k :=
        hRk_tendsto.eventually (eventually_ge_atTop (2 * max q.1 ‖q.2‖))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev1] with k hk
      have hq1 : q.1 ≤ R_k k / 2 := by linarith [le_max_left q.1 ‖q.2‖]
      have hq2 : ‖q.2‖ ≤ R_k k / 2 := by linarith [le_max_right q.1 ‖q.2‖]
      dsimp [ψ_k]
      rw [compactScaledSpacetimeCutoffPow_eq_of_ge_neg_half (hRk_pos k) (by linarith) q.2,
        scaledSpacetimeCutoffPow_eq_one_of_le (hRk_pos k) hq1 hq2, mul_one]
  have hIV_lim_le : (∫ q in Ioi (0 : ℝ) ×ˢ univ, (u q.1 q.2).re * Msq q.1) ≤ 0 := by
    have hcongr : (fun q : ℝ × Space n ↦ (u q.1 q.2).re * Msq q.1) =
        fun q : ℝ × Space n ↦ ((Msq q.1 : ℂ) * u q.1 q.2).re := by
      ext q; simp; ring
    have hint_prod : Integrable (fun q : ℝ × Space n ↦ ((Msq q.1 : ℂ) * u q.1 q.2).re)
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
      (Complex.reCLM.integrable_comp hMu_int).mono_measure hprod.ge
    rw [hcongr, hprod, integral_prod _ hint_prod]
    refine setIntegral_nonpos_of_ae_restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hmass_ge] with t ht ⟨hu_t, hw_t⟩
    have h1 : (∫ x : Space n, ((Msq t : ℂ) * u t x).re) = Msq t * (∫ x : Space n, u t x).re := by
      have hcongr_x : (fun x : Space n ↦ ((Msq t : ℂ) * u t x).re) =
          fun x : Space n ↦ Msq t * Complex.reCLM (u t x) := by ext x; simp
      rw [hcongr_x, integral_const_mul, Complex.reCLM.integral_comp_comm hu_t]
      rfl
    rw [h1]
    exact mul_nonpos_of_nonpos_of_nonneg (hM_le t ht.le) (hw₀_pos.le.trans hw_t)
  have hIV_pos_tendsto : Tendsto (fun k ↦ max 0 (IV_k k)) atTop (nhds 0) := by
    have h1 : Tendsto (fun k ↦ max 0 (IV_k k)) atTop
        (nhds (max 0 (∫ q in Ioi (0 : ℝ) ×ˢ univ, (u q.1 q.2).re * Msq q.1))) :=
      tendsto_const_nhds.max hIV_tendsto
    rwa [max_eq_left hIV_lim_le] at h1
  let A_k : ℕ → ℝ := fun k ↦
    c⁻¹ ^ 2 * C_t * (R_k k)⁻¹ ^ 2 * (testDecayTerm1 n c r₀ a (R_k k)) ^ (1 / p') +
      C_x * (R_k k)⁻¹ ^ 2 * (testDecayTerm2 n c r₀ p' a (R_k k)) ^ (1 / p')
  have hA_tendsto : Tendsto A_k atTop (nhds 0) := by
    have h1 : Tendsto (fun k ↦ (R_k k) ^ (-2 : ℝ) *
        testDecayTerm1 n c r₀ a (R_k k) ^ (1 / p')) atTop (nhds 0) := ht1.comp hRk_tendsto
    have h2 : Tendsto (fun k ↦ (R_k k) ^ (-2 : ℝ) *
        testDecayTerm2 n c r₀ p' a (R_k k) ^ (1 / p')) atTop (nhds 0) := ht2.comp hRk_tendsto
    have hcongr : A_k = fun k ↦
        (c⁻¹ ^ 2 * C_t) * ((R_k k) ^ (-2 : ℝ) * testDecayTerm1 n c r₀ a (R_k k) ^ (1 / p')) +
        C_x * ((R_k k) ^ (-2 : ℝ) * testDecayTerm2 n c r₀ p' a (R_k k) ^ (1 / p')) := by
      ext k; dsimp [A_k]
      rw [Real.rpow_neg (hRk_pos k).le, Real.rpow_two, ← inv_pow]
      ring
    rw [hcongr]
    simpa [mul_zero, add_zero] using (h1.const_mul _).add (h2.const_mul _)
  have hI_le : ∀ k : ℕ, lam * I_k k ≤ A_k k * I_k k ^ (1 / p) + max 0 (IV_k k) := by
    intro k
    have hid := weak_nlkg_test_identity hp hr₀ (hRk_ge k) ha_cont ha_pos hM_cont hsupp₁ hsol
    obtain ⟨_, hII, hIII⟩ := h_holder (R_k k) (hRk_pos k)
    set II_k : ℝ := ∫ q in Ioi (0 : ℝ) ×ˢ univ,
      (u q.1 q.2).re * deriv (deriv (fun s ↦ ψ_k k s q.2)) q.1
    set III_k : ℝ := ∫ q in Ioi (0 : ℝ) ×ˢ univ,
      (u q.1 q.2).re * (a q.1)⁻¹ ^ 2 * Δ (ψ_k k q.1) q.2
    have h_v : -(c⁻¹ ^ 2 * weakInitialMass1 u₁) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg (sq_nonneg _) hw₁_nonneg)
    have h_ii : c⁻¹ ^ 2 * II_k ≤ c⁻¹ ^ 2 * |II_k| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
    have h_iii : -III_k ≤ |III_k| := neg_le_abs _
    have h_iv : IV_k k ≤ max 0 (IV_k k) := le_max_right _ _
    dsimp [p', I_k, IV_k, ψ_k, A_k, II_k, III_k] at hid hII hIII h_v h_ii h_iii h_iv ⊢
    nlinarith [sq_nonneg c⁻¹]
  have hAk_nn : ∀ k : ℕ, 0 ≤ A_k k := by
    intro k
    have hRk0 : 0 ≤ R_k k := (hRk_pos k).le
    have hRk_half0 : 0 ≤ R_k k / 2 := by positivity
    have ht1_nn : 0 ≤ testDecayTerm1 n c r₀ a (R_k k) := by
      rw [testDecayTerm1_def]
      refine mul_nonneg (unitBallVol_pos n).le
        (intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ ?_)
      have ht0 : 0 ≤ t := le_trans hRk_half0 ht.1
      exact mul_nonneg (pow_nonneg (le_min hRk0
        (charRadius_pos hc.le ha_cont (fun s hs ↦ ha_pos s hs) hr₀ ht0).le) n)
        (Real.rpow_nonneg (ha_pos t ht0).le _)
    have ht2_nn : 0 ≤ testDecayTerm2 n c r₀ p' a (R_k k) := by
      rw [testDecayTerm2_def]
      refine intervalIntegral.integral_nonneg hRk0 fun t ht ↦
        mul_nonneg measureReal_nonneg (Real.rpow_nonneg (ha_pos t ht.1).le _)
    dsimp [A_k]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hCt0) (sq_nonneg _))
        (Real.rpow_nonneg ht1_nn _))
      (mul_nonneg (mul_nonneg hCx0 (sq_nonneg _)) (Real.rpow_nonneg ht2_nn _))
  have hIk_tendsto : Tendsto I_k atTop (nhds 0) := by
    have hev_le1 : ∀ᶠ k in atTop, I_k k ≤ 1 := by
      filter_upwards [(tendsto_order.mp hA_tendsto).2 (lam / 2) (by positivity),
        (tendsto_order.mp hIV_pos_tendsto).2 (lam / 4) (by positivity)] with k hAk hIVk
      by_contra hgt; push Not at hgt
      have hpow_le : I_k k ^ (1 / p) ≤ I_k k := by
        calc I_k k ^ (1 / p) ≤ I_k k ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hgt.le (by rw [div_le_one hp0]; linarith)
          _ = I_k k := Real.rpow_one _
      have hprod_le : A_k k * I_k k ^ (1 / p) ≤ (lam / 2) * I_k k :=
        mul_le_mul hAk.le hpow_le
          (Real.rpow_nonneg (zero_le_one.trans hgt.le) _) (by positivity)
      have hAk_k0 := hAk_nn k
      nlinarith [hI_le k]
    have hev_bound : ∀ᶠ k in atTop,
        0 ≤ I_k k ∧ I_k k ≤ (A_k k + max 0 (IV_k k)) / lam := by
      filter_upwards [hev_le1] with k hk1
      obtain ⟨hI_nn, _, _⟩ := h_holder (R_k k) (hRk_pos k)
      refine ⟨hI_nn, ?_⟩
      rw [le_div_iff₀ hlam, mul_comm]
      have hpow1 : I_k k ^ (1 / p) ≤ 1 := Real.rpow_le_one hI_nn hk1 (by positivity)
      have hAk_k := hAk_nn k
      nlinarith [hI_le k]
    have h_rhs_tendsto : Tendsto (fun k ↦ (A_k k + max 0 (IV_k k)) / lam) atTop (nhds 0) := by
      simpa using (hA_tendsto.add hIV_pos_tendsto).div_const lam
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs_tendsto
      (hev_bound.mono fun _ h ↦ h.1) (hev_bound.mono fun _ h ↦ h.2)
  have hint_I : ∀ k : ℕ, Integrable (fun q : ℝ × Space n ↦
      a q.1 ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u q.1 q.2‖ ^ p * ψ_k k q.1 q.2) μ := by
    intro k
    have hRk_pos_k : 0 < R_k k := hRk_pos k
    have hψ_cont : Continuous (Function.uncurry (ψ_k k)) :=
      (contDiff_compactScaledSpacetimeCutoffPow hp'_gt1).continuous
    have hψ_supp : ∀ q : ℝ × Space n, 0 ≤ q.1 →
        ¬ (q.1 ≤ R_k k ∧ ‖q.2‖ ≤ R_k k) → ψ_k k q.1 q.2 = 0 := by
      intro q hq0 hbox; dsimp [ψ_k]
      rw [compactScaledSpacetimeCutoffPow_eq_of_ge_neg_half hRk_pos_k (by linarith) q.2,
        scaledSpacetimeCutoffPow_eq_zero_of_outside hRk_pos_k hp'_pos hbox]
    have hint_h := locallyIntegrable_mul_compact_contOn (R := R_k k) hsol.2.1
      (Complex.continuous_ofReal.comp hψ_cont).continuousOn
      (fun q hq0 hbox ↦ by dsimp [Function.comp, Function.uncurry]; rw [hψ_supp q hq0 hbox]; simp)
    have hcongr : (fun q : ℝ × Space n ↦
        a q.1 ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u q.1 q.2‖ ^ p * ψ_k k q.1 q.2) =
        fun q : ℝ × Space n ↦ (-lam)⁻¹ *
          (((-lam * a q.1 ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u q.1 q.2‖ ^ p : ℝ) : ℂ) *
            (ψ_k k q.1 q.2 : ℂ)).re := by
      ext q; simp; field_simp [hlam.ne']
    rw [hcongr]; exact (Complex.reCLM.integrable_comp hint_h).const_mul (-lam)⁻¹
  have hIk_mono : Monotone I_k := by
    intro j k hjk
    have hRjk : R_k j ≤ R_k k := by dsimp [R_k]; gcongr
    have hψ_le : ∀ q ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Space n)), ψ_k j q.1 q.2 ≤ ψ_k k q.1 q.2 := by
      intro q hq
      have hq0 : 0 < q.1 := hq.1
      dsimp [ψ_k]
      rw [compactScaledSpacetimeCutoffPow_eq_of_ge_neg_half (hRk_pos j)
          (by linarith [hq0, hRk_pos j]) q.2,
        compactScaledSpacetimeCutoffPow_eq_of_ge_neg_half (hRk_pos k)
          (by linarith [hq0, hRk_pos k]) q.2,
        scaledSpacetimeCutoffPow_def, scaledSpacetimeCutoffPow_def]
      refine Real.rpow_le_rpow (scaledSpacetimeCutoff_nonneg _ _ _) ?_ hp'_pos.le
      rw [scaledSpacetimeCutoff_def, scaledSpacetimeCutoff_def,
        timeCutoff_def, timeCutoff_def, spaceCutoff_def, spaceCutoff_def]
      refine mul_le_mul (pow_le_pow_left₀ (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.monotone (by
          have : q.1 / R_k k ≤ q.1 / R_k j := div_le_div_of_nonneg_left hq.1.le (hRk_pos j) hRjk
          linarith)) 3)
        (pow_le_pow_left₀ (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.monotone (by
            have hnorm_le : ‖(R_k k)⁻¹ • q.2‖ ≤ ‖(R_k j)⁻¹ • q.2‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hRk_pos k).le),
                Real.norm_of_nonneg (inv_nonneg.2 (hRk_pos j).le),
                ← div_eq_inv_mul, ← div_eq_inv_mul]
              exact div_le_div_of_nonneg_left (norm_nonneg _) (hRk_pos j) hRjk
            linarith)) 3)
        (pow_nonneg (Real.smoothTransition.nonneg _) 3)
        (pow_nonneg (Real.smoothTransition.nonneg _) 3)
    refine setIntegral_mono_on (hint_I j) (hint_I k)
      (measurableSet_Ioi.prod MeasurableSet.univ) fun q hq ↦
      mul_le_mul_of_nonneg_left (hψ_le q hq)
        (mul_nonneg (Real.rpow_nonneg (ha_pos q.1 hq.1.le).le _)
          (Real.rpow_nonneg (norm_nonneg _) _))
  have hIk_zero : ∀ k : ℕ, I_k k = 0 := fun k ↦
    le_antisymm (ge_of_tendsto hIk_tendsto
      (eventually_atTop.mpr ⟨k, fun m hm ↦ hIk_mono hm⟩)) (h_holder (R_k k) (hRk_pos k)).1
  have hu_zero_box : ∀ k : ℕ,
      ∀ᵐ q : ℝ × Space n ∂μ, q ∈ Ioo (0 : ℝ) (R_k k / 2) ×ˢ Metric.ball (0 : Space n) (R_k k / 2) →
        u q.1 q.2 = 0 := by
    intro k
    have hRk_pos_k : 0 < R_k k := hRk_pos k
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
          have hq1_pos : 0 < q.1 := hq.1
          dsimp [ψ_k]
          rw [compactScaledSpacetimeCutoffPow_eq_of_ge_neg_half hRk_pos_k (by linarith) q.2]
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (ha_pos q.1 hq1_pos.le).le _)
            (Real.rpow_nonneg (norm_nonneg _) _)) (scaledSpacetimeCutoffPow_nonneg _ _ _ _))
      (hint_I k)).mp (hIk_zero k)
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ), hae_zero] with
      q hq h0 hbox
    have hq1_pos : 0 < q.1 := hq.1
    dsimp [ψ_k] at h0
    rw [compactScaledSpacetimeCutoffPow_eq_of_ge_neg_half hRk_pos_k (by linarith) q.2,
      scaledSpacetimeCutoffPow_eq_one_of_le hRk_pos_k hbox.1.2.le
        (by have := Metric.mem_ball.mp hbox.2; rw [dist_zero_right] at this; exact this.le),
      mul_one, mul_eq_zero] at h0
    rcases h0 with ha0 | hu0
    · exact absurd ha0 (Real.rpow_pos_of_pos (ha_pos q.1 hq1_pos.le) _).ne'
    · rw [Real.rpow_eq_zero (norm_nonneg _) hp0.ne', norm_eq_zero] at hu0
      exact hu0
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ),
    ae_all_iff.mpr hu_zero_box] with q hq hbox_all
  have hev_box : ∀ᶠ k in atTop, 2 * max q.1 ‖q.2‖ < R_k k :=
    hRk_tendsto.eventually (eventually_gt_atTop (2 * max q.1 ‖q.2‖))
  obtain ⟨k, hk⟩ := hev_box.exists
  have h1 : q.1 < R_k k / 2 := by linarith [le_max_left q.1 ‖q.2‖]
  have h2 : ‖q.2‖ < R_k k / 2 := by linarith [le_max_right q.1 ‖q.2‖]
  exact hbox_all k ⟨⟨hq.1, h1⟩, Metric.mem_ball.mpr (by rw [dist_zero_right]; exact h2)⟩

/-- **Theorem 1.2**: Under the hypotheses on the initial data $(u_0, u_1)$,
scale factor $a$, curved mass $M^2 \le 0$, initial-data threshold $S < w_0$, velocity condition
$w_1 \ge c N w_0$, test-function decay conditions `(1.12)` and
`(1.13)`, and global $L^1$ integrability of $M^2 u$, no global weak solution $u$
of `(1.4)` with finite speed of propagation exists. -/
theorem nonexistence_global_weak_nlkg_solution {n : ℕ} (hn : 1 ≤ n)
    {c lam p r₀ θ N : ℝ} {a Msq : ℝ → ℝ} {u₀ u₁ : Space n → ℂ}
    (hc : 0 < c) (hlam : 0 < lam) (hp : 1 < p) (hr₀ : 0 < r₀)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hN : 0 ≤ N)
    (ha_cont : ContinuousOn a (Ici 0)) (ha_pos : ∀ t ≥ 0, 0 < a t)
    (hM_cont : ContinuousOn Msq (Ici 0))
    (hu₀ : Integrable u₀ volume) (hu₁ : Integrable u₁ volume)
    (hsupp₁ : ∀ x : Space n, r₀ < ‖x‖ → u₁ x = 0)
    (hasymp : FlrwAsymptoticConditions n lam p c r₀ θ N a Msq)
    (hS_lt : initialDataThreshold n lam p c r₀ θ N a Msq < weakInitialMass0 u₀)
    (hw₁ : c * N * weakInitialMass0 u₀ ≤ weakInitialMass1 u₁) :
    ¬ ∃ u : ℝ → Space n → ℂ,
      IsWeakGlobalNLKGSolution c lam p a (fun t ↦ (Msq t : ℂ)) u u₀ u₁ ∧
      HasFinitePropagationSpeed c a r₀ u ∧
      Integrable (fun q : ℝ × Space n ↦ (Msq q.1 : ℂ) * u q.1 q.2)
        (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
  rintro ⟨u, hsol, hfps, hMu_int⟩
  have hu_ae := ae_eq_zero_of_weak_nlkg_solution hn hc hlam hp hr₀ hθ0 hθ1 hN ha_cont ha_pos
    hM_cont hu₀ hu₁ hsupp₁ hasymp hS_lt hw₁ hsol hfps hMu_int
  have hmass_ge := ae_spatial_mass_ge_initial hn hc hlam hp hr₀ hθ0 hθ1 hN ha_cont ha_pos
    hM_cont hasymp.2.1 hu₀ hu₁ hasymp.2.2.1 hS_lt hw₁ hsol hfps
  have hw₀_pos : 0 < weakInitialMass0 u₀ := by
    have h0_le : 0 ≤ initialDataThreshold n lam p c r₀ θ N a Msq := by
      rw [initialDataThreshold_def]
      have h1_nn : 0 ≤ Real.exp (-c * N * (1 : ℝ)) *
          ((N ^ 2 + Msq 1) / ((1 - θ) * nlkgCoeffB n lam p c r₀ a 1)) ^ (1 / (p - 1)) :=
        mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (div_nonneg (hasymp.2.1 1 zero_le_one)
          (mul_nonneg (sub_nonneg.mpr hθ1.le) (nlkgCoeffB_pos hlam (ha_pos 1 zero_le_one)
            (charRadius_pos hc.le ha_cont (fun s hs ↦ ha_pos s hs)
              hr₀ zero_le_one)).le)) _)
      exact h1_nn.trans (le_csSup hasymp.2.2.1 ⟨⟨1, zero_lt_one⟩, rfl⟩)
    exact lt_of_le_of_lt h0_le hS_lt
  have hprod := prod_restrict_Ioi_univ n
  have hae_t : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ᵐ x : Space n, u t x = 0 := by
    rw [hprod] at hu_ae; exact Measure.ae_ae_of_ae_prod hu_ae
  have hcontra : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), False := by
    filter_upwards [hae_t, hmass_ge] with t hxt ⟨_, hwt⟩
    have h0 : ∫ x : Space n, u t x = 0 := integral_eq_zero_of_ae hxt
    rw [h0, Complex.zero_re] at hwt
    linarith
  have hzero := ae_iff.mp hcontra
  simp at hzero

end Papers.arxiv_2505_18633
