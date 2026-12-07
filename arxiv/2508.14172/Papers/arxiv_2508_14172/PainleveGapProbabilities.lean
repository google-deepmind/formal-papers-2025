module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Buijsman, "Average weighted ratio of
   consecutive level spacings for infinite-dimensional orthogonal random matrices",
   arXiv:2508.14172 (v2), https://arxiv.org/abs/2508.14172v2, DOI:
   https://doi.org/10.1103/ny3r-6cmg. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14172.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Painlevé V Gap Probability Identities (Section 4)

This module proves the differential, branch-selection, and small-$s$ asymptotic identities linking
the Painlevé V $\sigma$-function to the Fredholm gap probabilities $E_2(s), E_1(s), E_4(s/2)$ and
level spacing density $P_2(s)$ for infinite-dimensional random matrices (Section 4, Eqs. 17–23 of
`arXiv:2508.14172v2`).

## Main declarations

* `Papers.arxiv_2508_14172.unitaryGapProb_pos`: strict positivity $0 < E_2(s)$.
* `Papers.arxiv_2508_14172.hasDerivAt_unitaryGapProb`: first derivative
  $\frac{d}{ds} E_2(s) = \frac{\sigma(\pi s)}{s} E_2(s)$ for $s > 0$.
* `Papers.arxiv_2508_14172.secondDeriv_unitaryGapProb_eq`: second derivative
  $\frac{d^2}{ds^2} E_2(s) = P_2(s)$ matching `unitarySpacingFromSigma`.
* `Papers.arxiv_2508_14172.HasPainleveVSineKernelAsymptotics.tendsto_zero`,
  `Papers.arxiv_2508_14172.HasPainleveVSineKernelAsymptotics.tendsto_div_self`,
  `Papers.arxiv_2508_14172.HasPainleveVSineKernelAsymptotics.integrableOn_div_self`: small-$t$
  boundary limits $\sigma(t) \to 0$, $\sigma(t)/t \to -1/\pi$, and local integrability at $0$.
* `Papers.arxiv_2508_14172.hasDerivAt_unitaryGapProb_of_asymptotics`,
  `Papers.arxiv_2508_14172.secondDeriv_unitaryGapProb_eq_of_asymptotics`: first and second
  derivative identities deduced directly from `HasPainleveVSineKernelAsymptotics σ`.
* `Papers.arxiv_2508_14172.IsPainleveVSineKernelSigma.hasDerivAt_sub_mul_deriv`,
  `Papers.arxiv_2508_14172.deriv_div_self_eq_neg_sub_mul`,
  `Papers.arxiv_2508_14172.deriv_div_self_nonpos_of_sub_mul_nonneg`: Painlevé V differential
  identities and non-positivity of $\frac{d}{dt}(\sigma(t)/t)$ from $\sigma(t) - t\sigma'(t) \ge 0$.
* `Papers.arxiv_2508_14172.orthogonalGapProb_eq_real_exp`,
  `Papers.arxiv_2508_14172.orthogonalGapProb_re_pos`,
  `Papers.arxiv_2508_14172.orthogonalGapProb_im_eq_zero`: real exponential representation
  $E_1(s) = \sqrt{E_2(s)}\exp(-\Psi(s))$ and positivity when $\frac{d}{dt}(\sigma(t)/t) \le 0$.
* `Papers.arxiv_2508_14172.symplecticHalfGapProb_eq_real_cosh`,
  `Papers.arxiv_2508_14172.symplecticHalfGapProb_re_pos`,
  `Papers.arxiv_2508_14172.symplecticHalfGapProb_im_eq_zero`: hyperbolic cosine representation
  $E_4(s/2) = \sqrt{E_2(s)}\cosh(\Psi(s))$ and positivity.
* `Papers.arxiv_2508_14172.hasDerivAt_orthogonalGapProb_re`,
  `Papers.arxiv_2508_14172.tendsto_deriv_orthogonalGapProb_re_zero`: explicit derivative of
  $(E_1(s)).\mathrm{re}$ and small-$s$ limit $E_1'(0^+) = -1$.
* `Papers.arxiv_2508_14172.orthogonalGapProb_principal_minus_eq_companion`,
  `Papers.arxiv_2508_14172.orthogonalGapProb_principal_minus_deriv_zero_counterexample`: branch
  analysis showing the literal principal-branch `-(I / 2)` formula in Eq. (22) yields the companion
  $E_2(s)/E_1(s) = \sqrt{E_2(s)}\exp(+\Psi(s))$, which satisfies $E_+'(0^+) = 0$ and
  $E_+''(1) < 0$ on the asymptotic model $\sigma(t) = -t/\pi - (t/\pi)^2$.
* `Papers.arxiv_2508_14172.exists_painleveV_sigma_witness`,
  `Papers.arxiv_2508_14172.exists_painleveV_gapProb_witness`: unconditional non-vacuity witnesses
  for `IsPainleveVSineKernelSigma` and for all small-$t$ asymptotic and $E_2, P_2, E_1, E_4$
  identities simultaneously.
-/

public section

namespace Papers.arxiv_2508_14172

open Filter MeasureTheory Set
open scoped Topology

/-! ### Unitary Fredholm Gap Probability and Level Spacing Density (Eqs. 19–21) -/

/-- Strict positivity $0 < E_2(s)$ of the unitary Fredholm gap probability. -/
theorem unitaryGapProb_pos (σ : ℝ → ℝ) (s : ℝ) : 0 < unitaryGapProb σ s := by
  rw [unitaryGapProb_def]
  exact Real.exp_pos _

private lemma hasDerivAt_integral_Ioc_pi {q : ℝ → ℝ} {s s₀ : ℝ} (hs : 0 < s) (hss₀ : s < s₀)
    (hq_cont : ContinuousOn q (Set.Ioi 0))
    (hint_q : IntegrableOn q (Set.Ioc 0 (Real.pi * s₀))) :
    HasDerivAt (fun y : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) (Real.pi * y), q t)
      (Real.pi * q (Real.pi * s)) s := by
  have hpi_s : 0 < Real.pi * s := mul_pos Real.pi_pos hs
  have hpi_lt : Real.pi * s < Real.pi * s₀ := mul_lt_mul_of_pos_left hss₀ Real.pi_pos
  let a : ℝ := Real.pi * s / 2
  have ha_pos : 0 < a := half_pos hpi_s
  have ha_lt : a < Real.pi * s := half_lt_self hpi_s
  have hint_qa : IntegrableOn q (Set.Ioc 0 a) :=
    hint_q.mono_set (Set.Ioc_subset_Ioc_right (le_trans ha_lt.le hpi_lt.le))
  let c₀ : ℝ := ∫ t in Set.Ioc (0 : ℝ) a, q t
  let g : ℝ → ℝ := fun u ↦ c₀ + ∫ t in a..u, q t
  have h_eq : (fun y : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) (Real.pi * y), q t) =ᶠ[nhds s]
      fun y : ℝ ↦ g (Real.pi * y) := by
    filter_upwards [Ioo_mem_nhds (half_lt_self hs) (by linarith : s < (s + s₀) / 2)] with y hy
    have hpi_y_gt : a < Real.pi * y := by
      dsimp only [a]
      nlinarith [Real.pi_pos, hy.1]
    have hpi_y_lt : Real.pi * y < Real.pi * s₀ :=
      mul_lt_mul_of_pos_left (by linarith [hy.2]) Real.pi_pos
    have hint_qy : IntegrableOn q (Set.Ioc 0 (Real.pi * y)) :=
      hint_q.mono_set (Set.Ioc_subset_Ioc_right hpi_y_lt.le)
    have hsplit : (∫ t in Set.Ioc (0 : ℝ) (Real.pi * y), q t) =
        c₀ + ∫ t in Set.Ioc a (Real.pi * y), q t := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc ha_pos.le hpi_y_gt.le,
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_qa
          (hint_qy.mono_set (Set.Ioc_subset_Ioc_left ha_pos.le))]
    dsimp only [g]
    rw [intervalIntegral.integral_of_le hpi_y_gt.le, hsplit]
  have hq_at : ContinuousAt q (Real.pi * s) :=
    hq_cont.continuousAt (isOpen_Ioi.mem_nhds hpi_s)
  have hq_int_u : ContinuousOn q (Set.uIcc a (Real.pi * s)) := by
    rw [Set.uIcc_of_le ha_lt.le]
    exact hq_cont.mono (fun _ ht ↦ lt_of_lt_of_le ha_pos ht.1)
  have hg_deriv : HasDerivAt g (q (Real.pi * s)) (Real.pi * s) := by
    have h1 := (intervalIntegral.integral_hasDerivAt_right
      hq_int_u.intervalIntegrable
      ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds hpi_s, hq_cont.aestronglyMeasurable measurableSet_Ioi⟩
      hq_at).const_add c₀
    simpa [g] using h1
  have hpi_y : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi s := by
    simpa using (hasDerivAt_id s).const_mul Real.pi
  exact ((hg_deriv.comp s hpi_y).congr_deriv (mul_comm _ _)).congr_of_eventuallyEq h_eq

/-- First derivative of the unitary Fredholm gap probability for $s > 0$:
$\frac{d}{ds} E_2(s) = \frac{\sigma(\pi s)}{s} E_2(s)$, assuming $t \mapsto \sigma(t) / t$ is
continuous on $(0, \infty)$ and integrable on $(0, \pi s_0]$ for some $s_0 > s$. -/
theorem hasDerivAt_unitaryGapProb {σ : ℝ → ℝ} {s s₀ : ℝ} (hs : 0 < s) (hss₀ : s < s₀)
    (hcont : ContinuousOn (fun t : ℝ ↦ σ t / t) (Set.Ioi 0))
    (hint : IntegrableOn (fun t : ℝ ↦ σ t / t) (Set.Ioc 0 (Real.pi * s₀))) :
    HasDerivAt (unitaryGapProb σ) ((σ (Real.pi * s) / s) * unitaryGapProb σ s) s := by
  have hexp : HasDerivAt (unitaryGapProb σ)
      (Real.exp (∫ t in Set.Ioc (0 : ℝ) (Real.pi * s), σ t / t) *
        (Real.pi * (σ (Real.pi * s) / (Real.pi * s)))) s :=
    (hasDerivAt_integral_Ioc_pi hs hss₀ hcont hint).exp
  refine hexp.congr_deriv ?_
  rw [← unitaryGapProb_def]
  field_simp [Real.pi_ne_zero, hs.ne']

/-- Second derivative identity (Eq. 21 of `arXiv:2508.14172v2`):
$\frac{d^2}{ds^2} E_2(s) = \frac{1}{s^2}(\pi s\,\sigma'(\pi s) - \sigma(\pi s) + \sigma(\pi s)^2)
E_2(s) = P_2(s)$ for $s > 0$. -/
theorem secondDeriv_unitaryGapProb_eq {σ : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hdiff : ∀ u ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ σ u)
    (hint : ∀ b : ℝ, 0 < b → IntegrableOn (fun t : ℝ ↦ σ t / t) (Set.Ioc 0 b)) :
    deriv (deriv (unitaryGapProb σ)) s = unitarySpacingFromSigma σ (deriv σ) s := by
  have hcont : ContinuousOn (fun t : ℝ ↦ σ t / t) (Set.Ioi 0) := fun t ht ↦
    ((hdiff t ht).continuousAt.div continuousAt_id (ne_of_gt ht)).continuousWithinAt
  have hderiv_eq : ∀ y ∈ Set.Ioi (0 : ℝ),
      deriv (unitaryGapProb σ) y = (σ (Real.pi * y) / y) * unitaryGapProb σ y := fun y hy ↦
    (hasDerivAt_unitaryGapProb (mem_Ioi.mp hy) (lt_add_one y) hcont
      (hint (Real.pi * (y + 1)) (mul_pos Real.pi_pos (by linarith [mem_Ioi.mp hy])))).deriv
  have hpi_y : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi s := by
    simpa using (hasDerivAt_id s).const_mul Real.pi
  have hσ_pi : HasDerivAt (fun y : ℝ ↦ σ (Real.pi * y))
      (deriv σ (Real.pi * s) * Real.pi) s :=
    (hdiff (Real.pi * s) (mul_pos Real.pi_pos hs)).hasDerivAt.comp s hpi_y
  have hE₂ : HasDerivAt (unitaryGapProb σ)
      ((σ (Real.pi * s) / s) * unitaryGapProb σ s) s :=
    hasDerivAt_unitaryGapProb hs (lt_add_one s) hcont
      (hint (Real.pi * (s + 1)) (mul_pos Real.pi_pos (by linarith [hs])))
  have hprod := (hσ_pi.div (hasDerivAt_id s) hs.ne').mul hE₂
  have hprod_deriv : deriv (fun y : ℝ ↦ (σ (Real.pi * y) / y) * unitaryGapProb σ y) s =
      ((deriv σ (Real.pi * s) * Real.pi * s - σ (Real.pi * s) * 1) / s ^ 2) *
          unitaryGapProb σ s +
        (σ (Real.pi * s) / s) * ((σ (Real.pi * s) / s) * unitaryGapProb σ s) :=
    hprod.deriv
  have hev : deriv (unitaryGapProb σ) =ᶠ[nhds s]
      fun y : ℝ ↦ (σ (Real.pi * y) / y) * unitaryGapProb σ y :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) hderiv_eq
  rw [hev.deriv_eq, hprod_deriv, unitarySpacingFromSigma_def]
  field_simp [hs.ne']

/-! ### Small-$t$ Boundary Asymptotics of $\sigma(t)$ (Eq. 18) -/

/-- Under the small-$t$ asymptotic boundary condition (Eq. 18 of `arXiv:2508.14172v2`),
$\sigma(t) \to 0$ as $t \to 0^+$. -/
theorem HasPainleveVSineKernelAsymptotics.tendsto_zero {σ : ℝ → ℝ}
    (hasymp : HasPainleveVSineKernelAsymptotics σ) :
    Tendsto σ (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hid : Tendsto (fun t : ℝ ↦ t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    continuous_id.continuousWithinAt
  have h1 := ((hasymp.mul (hid.pow 2)).sub (hid.div_const Real.pi)).sub
    ((hid.div_const Real.pi).pow 2)
  have h0 : (0 : ℝ) * 0 ^ 2 - 0 / Real.pi - (0 / Real.pi) ^ 2 = 0 := by ring
  rw [h0] at h1
  refine h1.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  field_simp [ne_of_gt ht]
  ring

/-- Under the small-$t$ asymptotic boundary condition (Eq. 18 of `arXiv:2508.14172v2`),
$\sigma(t) / t \to -1 / \pi$ as $t \to 0^+$. -/
theorem HasPainleveVSineKernelAsymptotics.tendsto_div_self {σ : ℝ → ℝ}
    (hasymp : HasPainleveVSineKernelAsymptotics σ) :
    Tendsto (fun t : ℝ ↦ σ t / t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-1 / Real.pi)) := by
  have hid : Tendsto (fun t : ℝ ↦ t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    continuous_id.continuousWithinAt
  have h1 := ((hasymp.mul hid).sub (tendsto_const_nhds (x := (1 / Real.pi : ℝ)))).sub
    (hid.div_const (Real.pi ^ 2))
  have h0 : (0 : ℝ) * 0 - 1 / Real.pi - 0 / Real.pi ^ 2 = -1 / Real.pi := by ring
  rw [h0] at h1
  refine h1.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  field_simp [ne_of_gt ht]
  ring

private lemma integrableOn_Ioc_of_continuousOn_tendsto {f : ℝ → ℝ} {b L : ℝ}
    (hcont : ContinuousOn f (Set.Ioc 0 b))
    (htend : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L)) :
    IntegrableOn f (Set.Ioc 0 b) := by
  let g : ℝ → ℝ := fun t ↦ if t = 0 then L else f t
  have hg_cont : ContinuousOn g (Set.Icc 0 b) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      have h0 : g 0 = L := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
      have hlim : ContinuousWithinAt g (Set.Ioi 0) 0 := by
        rw [ContinuousWithinAt, h0]
        refine htend.congr' (eventually_nhdsWithin_of_forall fun _ hu ↦ ?_)
        exact (ite_eq_right_iff.mpr fun h ↦ ((ne_of_gt hu) h).elim).symm
      exact (continuousWithinAt_insert_self.mpr hlim).mono
        (fun _ hu ↦ (eq_or_lt_of_le hu.1).imp_left Eq.symm)
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have h_eq : g =ᶠ[nhdsWithin t (Set.Icc 0 b)] f := by
        rw [EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with _ hu _
        exact ite_eq_right_iff.mpr fun h ↦ ((ne_of_gt hu) h).elim
      have hdiv_icc : ContinuousWithinAt f (Set.Icc 0 b) t :=
        (hcont t ⟨ht_pos, ht.2⟩).mono_left
          (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, ht_pos,
            fun _ hu ↦ ⟨hu.1, hu.2.2⟩⟩))
      exact hdiv_icc.congr_of_eventuallyEq h_eq (ite_eq_right_iff.mpr fun h ↦ (ht0 h).elim)
  refine (hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
    (fun _ ht ↦ ite_eq_right_iff.mpr fun h ↦ ((ne_of_gt ht.1) h).elim) measurableSet_Ioc

private lemma tendsto_setIntegral_Ioc_zero {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hint : IntegrableOn f (Set.Ioc 0 b)) :
    Tendsto (fun x : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) x, f t)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) x, f t) (Set.Icc 0 b) :=
    intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc).mpr hint)
  have h0 : (∫ t in Set.Ioc (0 : ℝ) 0, f t) = 0 := by simp
  have hcwa : ContinuousWithinAt (fun x : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) x, f t) (Set.Icc 0 b) 0 :=
    hcont 0 ⟨le_rfl, hb.le⟩
  rw [ContinuousWithinAt, h0] at hcwa
  exact hcwa.mono_left (le_trans (nhdsWithin_le_of_mem (Ioc_mem_nhdsGT hb))
    (nhdsWithin_mono 0 fun _ hx ↦ ⟨hx.1.le, hx.2⟩))

/-- If $\sigma$ is continuous on $(0, b]$ and satisfies the small-$t$ asymptotic boundary condition
(Eq. 18), then $t \mapsto \sigma(t) / t$ is integrable on $(0, b]$. -/
theorem HasPainleveVSineKernelAsymptotics.integrableOn_div_self {σ : ℝ → ℝ} {b : ℝ}
    (hcont : ContinuousOn σ (Set.Ioc 0 b))
    (hasymp : HasPainleveVSineKernelAsymptotics σ) :
    IntegrableOn (fun t : ℝ ↦ σ t / t) (Set.Ioc 0 b) :=
  integrableOn_Ioc_of_continuousOn_tendsto
    (hcont.div continuousOn_id fun _ hu ↦ ne_of_gt hu.1)
    hasymp.tendsto_div_self

/-- First derivative of the unitary Fredholm gap probability deduced directly from continuity on
$(0, \infty)$ and the small-$t$ asymptotic boundary condition (Eq. 18). -/
theorem hasDerivAt_unitaryGapProb_of_asymptotics {σ : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hcont : ContinuousOn σ (Set.Ioi 0))
    (hasymp : HasPainleveVSineKernelAsymptotics σ) :
    HasDerivAt (unitaryGapProb σ) ((σ (Real.pi * s) / s) * unitaryGapProb σ s) s :=
  hasDerivAt_unitaryGapProb hs (lt_add_one s)
    (hcont.div continuousOn_id fun _ ht ↦ ne_of_gt ht)
    (hasymp.integrableOn_div_self (hcont.mono fun _ ht ↦ ht.1))

/-- Second derivative identity $\frac{d^2}{ds^2} E_2(s) = P_2(s)$ deduced directly from
differentiability on $(0, \infty)$ and the small-$t$ asymptotic boundary condition (Eq. 18). -/
theorem secondDeriv_unitaryGapProb_eq_of_asymptotics {σ : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hdiff : ∀ u ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ σ u)
    (hasymp : HasPainleveVSineKernelAsymptotics σ) :
    deriv (deriv (unitaryGapProb σ)) s = unitarySpacingFromSigma σ (deriv σ) s :=
  secondDeriv_unitaryGapProb_eq hs hdiff fun _ _ ↦
    hasymp.integrableOn_div_self fun u hu ↦ (hdiff u hu.1).continuousAt.continuousWithinAt

/-! ### Painlevé V $\sigma$-System Differential Identities (Eq. 17) -/

/-- Painlevé V $\sigma$-equation differential identity (Eq. 17 of `arXiv:2508.14172v2`):
since $\frac{d}{dt}(\sigma(t) - t\sigma'(t)) = -t\sigma''(t)$, a solution $\sigma$ satisfies
$\frac{d}{dt}(\sigma(t) - t\sigma'(t)) =
  2\sqrt{(\sigma(t) - t\sigma'(t))(t\sigma'(t) - \sigma(t) + \sigma'(t)^2)}$. -/
theorem IsPainleveVSineKernelSigma.hasDerivAt_sub_mul_deriv {σ : ℝ → ℝ} {I : Set ℝ}
    (hσ : IsPainleveVSineKernelSigma σ I) {t : ℝ} (ht : t ∈ I) (ht0 : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ σ u - u * deriv σ u)
      (2 * Real.sqrt ((σ t - t * deriv σ t) * (t * deriv σ t - σ t + (deriv σ t) ^ 2))) t := by
  obtain ⟨hdiff₁, hdiff₂, _, heq⟩ := hσ t ht
  have hsub : HasDerivAt (fun u : ℝ ↦ σ u - u * deriv σ u)
      (deriv σ t - (1 * deriv σ t + t * deriv (deriv σ) t)) t :=
    hdiff₁.hasDerivAt.sub ((hasDerivAt_id t).mul hdiff₂.hasDerivAt)
  have hval : deriv σ t - (1 * deriv σ t + t * deriv (deriv σ) t) =
      2 * Real.sqrt ((σ t - t * deriv σ t) * (t * deriv σ t - σ t + (deriv σ t) ^ 2)) := by
    rw [heq]
    field_simp [ht0]
    ring
  rwa [hval] at hsub

/-- Squared Jimbo–Miwa–Mori–Sato Painlevé V $\sigma$-equation (Eq. 17 of `arXiv:2508.14172v2`):
$(t\sigma''(t))^2 = 4(\sigma(t) - t\sigma'(t))(t\sigma'(t) - \sigma(t) + \sigma'(t)^2)$, using
the radicand nonnegativity guard in `IsPainleveVSineKernelSigma`. -/
theorem IsPainleveVSineKernelSigma.sq_mul_secondDeriv_eq {σ : ℝ → ℝ} {I : Set ℝ}
    (hσ : IsPainleveVSineKernelSigma σ I) {t : ℝ} (ht : t ∈ I) (ht0 : t ≠ 0) :
    (t * deriv (deriv σ) t) ^ 2 =
      4 * ((σ t - t * deriv σ t) * (t * deriv σ t - σ t + (deriv σ t) ^ 2)) := by
  obtain ⟨_, _, hnonneg, heq⟩ := hσ t ht
  rw [heq]
  have hsimp : t * (-(2 / t) * Real.sqrt
      ((σ t - t * deriv σ t) * (t * deriv σ t - σ t + (deriv σ t) ^ 2))) =
      -2 * Real.sqrt
        ((σ t - t * deriv σ t) * (t * deriv σ t - σ t + (deriv σ t) ^ 2)) := by
    field_simp [ht0]
  rw [hsimp, mul_pow, Real.sq_sqrt hnonneg]
  ring

/-- Identity $\frac{d}{dt}\bigl(\frac{\sigma(t)}{t}\bigr) = -\frac{\sigma(t) - t\sigma'(t)}{t^2}$
linking the logarithmic derivative of $E_2$ to the Painlevé V combination
$\sigma(t) - t\sigma'(t)$. -/
theorem deriv_div_self_eq_neg_sub_mul {σ : ℝ → ℝ} {t : ℝ}
    (hdiff : DifferentiableAt ℝ σ t) (ht0 : t ≠ 0) :
    deriv (fun u : ℝ ↦ σ u / u) t = -((σ t - t * deriv σ t) / t ^ 2) := by
  have hdiv : HasDerivAt (fun u : ℝ ↦ σ u / u)
      ((deriv σ t * t - σ t * 1) / t ^ 2) t :=
    hdiff.hasDerivAt.div (hasDerivAt_id t) ht0
  rw [hdiv.deriv]
  ring

/-- Whenever $\sigma(t) - t\sigma'(t) \ge 0$ (as propagated along $t > 0$ from the small-$t$
boundary condition by the Painlevé V equation), $\frac{d}{dt}(\sigma(t)/t) \le 0$. -/
theorem deriv_div_self_nonpos_of_sub_mul_nonneg {σ : ℝ → ℝ} {t : ℝ}
    (hdiff : DifferentiableAt ℝ σ t) (ht0 : t ≠ 0) (hsub : 0 ≤ σ t - t * deriv σ t) :
    deriv (fun u : ℝ ↦ σ u / u) t ≤ 0 := by
  rw [deriv_div_self_eq_neg_sub_mul hdiff ht0]
  have hsq : 0 ≤ t ^ 2 := sq_nonneg t
  linarith [div_nonneg hsub hsq]

/-! ### Orthogonal and Symplectic Fredholm Gap Probabilities (Eqs. 22–23) -/

private lemma ofReal_cpow_half_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    ((x : ℂ) ^ ((1 : ℂ) / 2)) = (Real.sqrt (-x) : ℂ) * Complex.I := by
  rcases eq_or_lt_of_le hx with rfl | hx_neg
  · simp
  · have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_neg.ne
    have hpos : 0 < -x := neg_pos.mpr hx_neg
    rw [Complex.cpow_def_of_ne_zero hx_ne]
    have hlog : Complex.log (x : ℂ) = (Real.log (-x) : ℂ) + (Real.pi : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [Complex.log_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx_neg]
        ring
      · rw [Complex.log_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.arg_ofReal_of_neg hx_neg]
        ring
    have hexp_arg : Complex.log (x : ℂ) * ((1 : ℂ) / 2) =
        ((Real.log (-x) / 2 : ℝ) : ℂ) + ((Real.pi : ℂ) / 2) * Complex.I := by
      rw [hlog]
      push_cast
      ring
    rw [hexp_arg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_pi_div_two_mul_I]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
    ring_nf

private lemma exp_mul_I_integral_cpow_half {σ : ℝ → ℝ} {s c : ℝ}
    (hnonpos : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi * s), deriv (fun u : ℝ ↦ σ u / u) t ≤ 0) :
    (Real.sqrt (unitaryGapProb σ s) : ℂ) *
        Complex.exp (((c : ℂ) * Complex.I) *
          ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s),
            ((deriv (fun u : ℝ ↦ σ u / u) t : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) =
      ((Real.sqrt (unitaryGapProb σ s) *
        Real.exp (-c *
          ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s),
            Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t)) : ℝ) : ℂ) := by
  let I_real : ℝ :=
    ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s), Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t)
  have hint_eq :
      (∫ t in Set.Ioc (0 : ℝ) (Real.pi * s),
        ((deriv (fun u : ℝ ↦ σ u / u) t : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) =
      (I_real : ℂ) * Complex.I := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      ofReal_cpow_half_of_nonpos (hnonpos t ht), integral_mul_const]
    exact congrArg (· * Complex.I) integral_ofReal
  have harg : ((c : ℂ) * Complex.I) * ((I_real : ℂ) * Complex.I) =
      ((-c * I_real : ℝ) : ℂ) := by
    push_cast
    calc
      (c : ℂ) * Complex.I * ((I_real : ℂ) * Complex.I) =
        (Complex.I * Complex.I) * ((c : ℂ) * (I_real : ℂ)) := by ring
      _ = -(c : ℂ) * (I_real : ℂ) := by
        rw [Complex.I_mul_I]
        ring
  rw [hint_eq, harg, ← Complex.ofReal_exp]
  push_cast
  rfl

/-- Real exponential representation of the orthogonal ($\beta = 1$) Fredholm gap probability
(Eq. 22 of `arXiv:2508.14172v2`): when $\frac{d}{dt}(\sigma(t)/t) \le 0$ on $(0, \pi s]$,
$E_1(s) = \sqrt{E_2(s)} \exp\bigl(-\frac{1}{2} \int_0^{\pi s}
  \sqrt{-\frac{d}{dt}\frac{\sigma(t)}{t}}\,dt\bigr)$. -/
theorem orthogonalGapProb_eq_real_exp {σ : ℝ → ℝ} {s : ℝ}
    (hnonpos : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi * s), deriv (fun u : ℝ ↦ σ u / u) t ≤ 0) :
    orthogonalGapProb σ s =
      ((Real.sqrt (unitaryGapProb σ s) *
        Real.exp (-((1 / 2 : ℝ) *
          ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s),
            Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t))) : ℝ) : ℂ) := by
  have h := exp_mul_I_integral_cpow_half (c := 1 / 2) hnonpos
  have hc1 : ((1 / 2 : ℝ) : ℂ) * Complex.I = Complex.I / 2 := by push_cast; ring
  have hc2 : -(1 / 2 : ℝ) *
      ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s), Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t) =
      -((1 / 2 : ℝ) *
        ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s), Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t)) := by
    ring
  rw [orthogonalGapProb_def, ← hc1, ← hc2]
  exact h

private lemma unitaryGapProb_div_orthogonalGapProb {σ : ℝ → ℝ} {s : ℝ}
    (hnonpos : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi * s), deriv (fun u : ℝ ↦ σ u / u) t ≤ 0) :
    (unitaryGapProb σ s : ℂ) / orthogonalGapProb σ s =
      ((Real.sqrt (unitaryGapProb σ s) *
        Real.exp ((1 / 2 : ℝ) *
          ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s),
            Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t)) : ℝ) : ℂ) := by
  let Ψ : ℝ := (1 / 2 : ℝ) *
    ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s), Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t)
  have hE₁ : orthogonalGapProb σ s =
      ((Real.sqrt (unitaryGapProb σ s) * Real.exp (-Ψ) : ℝ) : ℂ) :=
    orthogonalGapProb_eq_real_exp hnonpos
  have hsqrt_ne : (Real.sqrt (unitaryGapProb σ s) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (unitaryGapProb_pos σ s)).ne'
  have hE₂ : (unitaryGapProb σ s : ℂ) =
      (Real.sqrt (unitaryGapProb σ s) : ℂ) * (Real.sqrt (unitaryGapProb σ s) : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt (unitaryGapProb_pos σ s).le).symm
  have hexp_inv : ((Real.exp (-Ψ) : ℝ) : ℂ)⁻¹ = ((Real.exp Ψ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, Real.exp_neg, inv_inv]
  rw [hE₁, hE₂, Complex.ofReal_mul, mul_div_mul_left _ _ hsqrt_ne, div_eq_mul_inv, hexp_inv,
    ← Complex.ofReal_mul]

/-- Strict positivity of the real part of the orthogonal gap probability $E_1(s)$ when
$\frac{d}{dt}(\sigma(t)/t) \le 0$. -/
theorem orthogonalGapProb_re_pos {σ : ℝ → ℝ} {s : ℝ}
    (hnonpos : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi * s), deriv (fun u : ℝ ↦ σ u / u) t ≤ 0) :
    0 < (orthogonalGapProb σ s).re := by
  rw [orthogonalGapProb_eq_real_exp hnonpos, Complex.ofReal_re]
  exact mul_pos (Real.sqrt_pos.mpr (unitaryGapProb_pos σ s)) (Real.exp_pos _)

/-- Vanishing imaginary part of the orthogonal gap probability $E_1(s)$ when
$\frac{d}{dt}(\sigma(t)/t) \le 0$. -/
theorem orthogonalGapProb_im_eq_zero {σ : ℝ → ℝ} {s : ℝ}
    (hnonpos : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi * s), deriv (fun u : ℝ ↦ σ u / u) t ≤ 0) :
    (orthogonalGapProb σ s).im = 0 := by
  rw [orthogonalGapProb_eq_real_exp hnonpos, Complex.ofReal_im]

/-- Dyson–Mehta–Forrester hyperbolic cosine representation (Eqs. 22–23 of `arXiv:2508.14172v2`):
$E_4(s/2) = \frac{1}{2}(E_1(s) + E_2(s)/E_1(s)) = \sqrt{E_2(s)} \cosh(\Psi(s))$, where
$\Psi(s) = \frac{1}{2} \int_0^{\pi s} \sqrt{-\frac{d}{dt}\frac{\sigma(t)}{t}}\,dt$. -/
theorem symplecticHalfGapProb_eq_real_cosh {σ : ℝ → ℝ} {s : ℝ}
    (hnonpos : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi * s), deriv (fun u : ℝ ↦ σ u / u) t ≤ 0) :
    symplecticHalfGapProb (orthogonalGapProb σ) (fun u ↦ (unitaryGapProb σ u : ℂ)) s =
      ((Real.sqrt (unitaryGapProb σ s) *
        Real.cosh ((1 / 2 : ℝ) *
          ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s),
            Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t)) : ℝ) : ℂ) := by
  let Ψ : ℝ := (1 / 2 : ℝ) *
    ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s), Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t)
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [symplecticHalfGapProb_def, unitaryGapProb_div_orthogonalGapProb hnonpos,
    orthogonalGapProb_eq_real_exp hnonpos, ← Complex.ofReal_add, hhalf, ← Complex.ofReal_mul]
  have hreal : (1 / 2 : ℝ) *
      (Real.sqrt (unitaryGapProb σ s) * Real.exp (-Ψ) +
        Real.sqrt (unitaryGapProb σ s) * Real.exp Ψ) =
      Real.sqrt (unitaryGapProb σ s) * Real.cosh Ψ := by
    rw [Real.cosh_eq Ψ]
    ring
  rw [hreal]

/-- Strict positivity of the real part of the symplectic half-gap probability $E_4(s/2)$ when
$\frac{d}{dt}(\sigma(t)/t) \le 0$. -/
theorem symplecticHalfGapProb_re_pos {σ : ℝ → ℝ} {s : ℝ}
    (hnonpos : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi * s), deriv (fun u : ℝ ↦ σ u / u) t ≤ 0) :
    0 < (symplecticHalfGapProb (orthogonalGapProb σ) (fun u ↦ (unitaryGapProb σ u : ℂ)) s).re := by
  rw [symplecticHalfGapProb_eq_real_cosh hnonpos, Complex.ofReal_re]
  exact mul_pos (Real.sqrt_pos.mpr (unitaryGapProb_pos σ s)) (Real.cosh_pos _)

/-- Vanishing imaginary part of the symplectic half-gap probability $E_4(s/2)$ when
$\frac{d}{dt}(\sigma(t)/t) \le 0$. -/
theorem symplecticHalfGapProb_im_eq_zero {σ : ℝ → ℝ} {s : ℝ}
    (hnonpos : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi * s), deriv (fun u : ℝ ↦ σ u / u) t ≤ 0) :
    (symplecticHalfGapProb (orthogonalGapProb σ) (fun u ↦ (unitaryGapProb σ u : ℂ)) s).im = 0 := by
  rw [symplecticHalfGapProb_eq_real_cosh hnonpos, Complex.ofReal_im]

/-- Explicit derivative formula for $\frac{d}{ds} (E_1(s)).\mathrm{re}$ (Section 4 of
`arXiv:2508.14172v2`):
$\frac{d}{ds} E_1(s) =
  \frac{1}{2}\Bigl(\frac{\sigma(\pi s)}{s} -
    \pi\sqrt{-\frac{d}{dt}\frac{\sigma(t)}{t}\big|_{t=\pi s}}\Bigr) E_1(s)$. -/
theorem hasDerivAt_orthogonalGapProb_re {σ : ℝ → ℝ} {s s₀ : ℝ} (hs : 0 < s) (hss₀ : s < s₀)
    (hnonpos : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi * s₀), deriv (fun u : ℝ ↦ σ u / u) t ≤ 0)
    (hcont_div : ContinuousOn (fun t : ℝ ↦ σ t / t) (Set.Ioi 0))
    (hint_div : IntegrableOn (fun t : ℝ ↦ σ t / t) (Set.Ioc 0 (Real.pi * s₀)))
    (hcont_der : ContinuousOn (fun t : ℝ ↦ deriv (fun u : ℝ ↦ σ u / u) t) (Set.Ioi 0))
    (hint_sqrt : IntegrableOn (fun t : ℝ ↦ Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t))
      (Set.Ioc 0 (Real.pi * s₀))) :
    HasDerivAt (fun y : ℝ ↦ (orthogonalGapProb σ y).re)
      ((1 / 2 : ℝ) *
        (σ (Real.pi * s) / s -
          Real.pi * Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) (Real.pi * s))) *
        (orthogonalGapProb σ s).re) s := by
  let q : ℝ → ℝ := fun t ↦ Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t)
  let Ψ_fn : ℝ → ℝ := fun y ↦ -((1 / 2 : ℝ) * ∫ t in Set.Ioc (0 : ℝ) (Real.pi * y), q t)
  have hq_cont : ContinuousOn q (Set.Ioi 0) :=
    ContinuousOn.sqrt (ContinuousOn.neg hcont_der)
  have hE₂ : HasDerivAt (unitaryGapProb σ) ((σ (Real.pi * s) / s) * unitaryGapProb σ s) s :=
    hasDerivAt_unitaryGapProb hs hss₀ hcont_div hint_div
  have hsqrtE₂ : HasDerivAt (fun y : ℝ ↦ Real.sqrt (unitaryGapProb σ y))
      (((σ (Real.pi * s) / s) * unitaryGapProb σ s) / (2 * Real.sqrt (unitaryGapProb σ s))) s :=
    hE₂.sqrt (unitaryGapProb_pos σ s).ne'
  have hΨ_deriv : HasDerivAt Ψ_fn (-((1 / 2 : ℝ) * (Real.pi * q (Real.pi * s)))) s :=
    ((hasDerivAt_integral_Ioc_pi hs hss₀ hq_cont hint_sqrt).const_mul (1 / 2 : ℝ)).neg
  have hprod := hsqrtE₂.mul hΨ_deriv.exp
  have h_eq : (fun y : ℝ ↦ (orthogonalGapProb σ y).re) =ᶠ[nhds s]
      fun y : ℝ ↦ Real.sqrt (unitaryGapProb σ y) * Real.exp (Ψ_fn y) := by
    have hmem : Set.Ioo (s / 2) ((s + s₀) / 2) ∈ nhds s :=
      Ioo_mem_nhds (half_lt_self hs) (by linarith)
    filter_upwards [hmem] with y hy
    have hpi_y_lt : Real.pi * y < Real.pi * s₀ :=
      mul_lt_mul_of_pos_left (by linarith [hy.2]) Real.pi_pos
    have hnonpos_y : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi * y), deriv (fun u : ℝ ↦ σ u / u) t ≤ 0 :=
      fun t ht ↦ hnonpos t ⟨ht.1, le_trans ht.2 hpi_y_lt.le⟩
    rw [orthogonalGapProb_eq_real_exp hnonpos_y, Complex.ofReal_re]
  have hre_s : (orthogonalGapProb σ s).re =
      Real.sqrt (unitaryGapProb σ s) * Real.exp (Ψ_fn s) := h_eq.self_of_nhds
  have hval :
      (((σ (Real.pi * s) / s) * unitaryGapProb σ s) / (2 * Real.sqrt (unitaryGapProb σ s))) *
          Real.exp (Ψ_fn s) +
        Real.sqrt (unitaryGapProb σ s) *
          (Real.exp (Ψ_fn s) * (-((1 / 2 : ℝ) * (Real.pi * q (Real.pi * s))))) =
      (1 / 2 : ℝ) *
        (σ (Real.pi * s) / s -
          Real.pi * Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) (Real.pi * s))) *
        (orthogonalGapProb σ s).re := by
    rw [hre_s]
    have hE₂_sq : unitaryGapProb σ s =
        Real.sqrt (unitaryGapProb σ s) * Real.sqrt (unitaryGapProb σ s) :=
      (Real.mul_self_sqrt (unitaryGapProb_pos σ s).le).symm
    have hsqrt_ne : Real.sqrt (unitaryGapProb σ s) ≠ 0 :=
      (Real.sqrt_pos.mpr (unitaryGapProb_pos σ s)).ne'
    have hsq : Real.sqrt (Real.sqrt (unitaryGapProb σ s) ^ 2) =
        Real.sqrt (unitaryGapProb σ s) := Real.sqrt_sq (Real.sqrt_nonneg _)
    dsimp only [q]
    conv_lhs =>
      lhs
      lhs
      rw [hE₂_sq]
    field_simp [hsqrt_ne]
    rw [hsq]
    ring
  rw [hval] at hprod
  exact hprod.congr_of_eventuallyEq h_eq

private lemma sqrt_neg_neg_inv_pi_sq :
    Real.sqrt (-(-1 / Real.pi ^ 2)) = 1 / Real.pi := by
  have hsq : -(-1 / Real.pi ^ 2) = (1 / Real.pi) * (1 / Real.pi) := by ring
  rw [hsq, Real.sqrt_mul_self (one_div_nonneg.mpr Real.pi_pos.le)]

/-- Small-$s$ boundary derivative $E_1'(0^+) = -1$ confirming unit normalization
$\int_0^\infty P_1(s)\,ds = 1$ for the orthogonal gap probability. -/
theorem tendsto_deriv_orthogonalGapProb_re_zero {σ : ℝ → ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hasymp : HasPainleveVSineKernelAsymptotics σ)
    (hcont_div : ContinuousOn (fun t : ℝ ↦ σ t / t) (Set.Ioi 0))
    (hcont_der : ContinuousOn (fun t : ℝ ↦ deriv (fun u : ℝ ↦ σ u / u) t) (Set.Ioi 0))
    (htend_der : Tendsto (fun t : ℝ ↦ deriv (fun u : ℝ ↦ σ u / u) t)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-1 / Real.pi ^ 2)))
    (hnonpos : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi * s₀), deriv (fun u : ℝ ↦ σ u / u) t ≤ 0) :
    Tendsto (fun s : ℝ ↦ deriv (fun y : ℝ ↦ (orthogonalGapProb σ y).re) s)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-1)) := by
  let q : ℝ → ℝ := fun t ↦ Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t)
  have hq_cont : ContinuousOn q (Set.Ioi 0) :=
    ContinuousOn.sqrt (ContinuousOn.neg hcont_der)
  have hq_tend : Tendsto q (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 / Real.pi)) := by
    simpa [q, sqrt_neg_neg_inv_pi_sq] using htend_der.neg.sqrt
  have hpi_s₀ : 0 < Real.pi * s₀ := mul_pos Real.pi_pos hs₀
  have hint_div : IntegrableOn (fun t : ℝ ↦ σ t / t) (Set.Ioc 0 (Real.pi * s₀)) :=
    integrableOn_Ioc_of_continuousOn_tendsto (hcont_div.mono fun _ ht ↦ ht.1)
      hasymp.tendsto_div_self
  have hint_sqrt : IntegrableOn q (Set.Ioc 0 (Real.pi * s₀)) :=
    integrableOn_Ioc_of_continuousOn_tendsto (hq_cont.mono fun _ ht ↦ ht.1) hq_tend
  have hpi_tend : Tendsto (fun s : ℝ ↦ Real.pi * s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    have hwa : ContinuousWithinAt (fun s : ℝ ↦ Real.pi * s) (Set.Ioi 0) 0 :=
      (continuous_const.mul continuous_id).continuousWithinAt
    rw [ContinuousWithinAt, mul_zero] at hwa
    exact tendsto_nhdsWithin_iff.mpr ⟨hwa,
      eventually_nhdsWithin_of_forall fun _ hs ↦ mul_pos Real.pi_pos hs⟩
  have hInt_div_tend := (tendsto_setIntegral_Ioc_zero hpi_s₀ hint_div).comp hpi_tend
  have hInt_q_tend := (tendsto_setIntegral_Ioc_zero hpi_s₀ hint_sqrt).comp hpi_tend
  have hE₂_tend : Tendsto (unitaryGapProb σ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    change Tendsto (fun s : ℝ ↦ Real.exp (∫ t in Set.Ioc (0 : ℝ) (Real.pi * s), σ t / t))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1)
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hInt_div_tend
  have hsqrtE₂_tend :
      Tendsto (fun s : ℝ ↦ Real.sqrt (unitaryGapProb σ s))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hE₂_tend
  have hexpΨ_tend :
      Tendsto (fun s : ℝ ↦ Real.exp (-((1 / 2 : ℝ) * ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s), q t)))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have hneg : Tendsto (fun s : ℝ ↦ -((1 / 2 : ℝ) * ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s), q t))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, neg_zero] using
        (hInt_q_tend.const_mul (1 / 2 : ℝ)).neg
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hneg
  have hE₁_tend :
      Tendsto (fun s : ℝ ↦ (orthogonalGapProb σ s).re)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have hprod := hsqrtE₂_tend.mul hexpΨ_tend
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hs₀] with s hs
    have hle : Real.pi * s ≤ Real.pi * s₀ :=
      mul_le_mul_of_nonneg_left hs.2.le Real.pi_pos.le
    have hnonpos_s : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi * s), deriv (fun u : ℝ ↦ σ u / u) t ≤ 0 :=
      fun t ht ↦ hnonpos t ⟨ht.1, le_trans ht.2 hle⟩
    rw [orthogonalGapProb_eq_real_exp hnonpos_s, Complex.ofReal_re]
  have hterm₁ :
      Tendsto (fun s : ℝ ↦ σ (Real.pi * s) / s)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-1)) := by
    have h1 := (hasymp.tendsto_div_self.comp hpi_tend).const_mul Real.pi
    have hval : Real.pi * (-1 / Real.pi) = -1 := by field_simp [Real.pi_ne_zero]
    rw [hval] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with _ _
    dsimp only [Function.comp_def]
    field_simp [Real.pi_ne_zero]
  have hterm₂ :
      Tendsto (fun s : ℝ ↦ Real.pi * q (Real.pi * s))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have h1 := (hq_tend.comp hpi_tend).const_mul Real.pi
    have hval : Real.pi * (1 / Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
    rwa [hval] at h1
  have hlim :
      Tendsto (fun s : ℝ ↦ (1 / 2 : ℝ) * (σ (Real.pi * s) / s - Real.pi * q (Real.pi * s)) *
        (orthogonalGapProb σ s).re) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-1)) := by
    have h1 := ((hterm₁.sub hterm₂).const_mul (1 / 2 : ℝ)).mul hE₁_tend
    have hval : (1 / 2 : ℝ) * ((-1 : ℝ) - 1) * 1 = -1 := by ring
    rwa [hval] at h1
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hs₀] with s hs
  exact (hasDerivAt_orthogonalGapProb_re hs.1 hs.2 hnonpos hcont_div hint_div
    hcont_der hint_sqrt).deriv.symm

/-! ### Square-Root Branch Selection in Eq. (22) -/

private lemma principalMinusOrthogonalGapProb_eq_real_exp {σ : ℝ → ℝ} {s : ℝ}
    (hnonpos : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi * s), deriv (fun u : ℝ ↦ σ u / u) t ≤ 0) :
    (Real.sqrt (unitaryGapProb σ s) : ℂ) *
        Complex.exp (-(Complex.I / 2) *
          ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s),
            ((deriv (fun u : ℝ ↦ σ u / u) t : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) =
      ((Real.sqrt (unitaryGapProb σ s) *
        Real.exp ((1 / 2 : ℝ) *
          ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s),
            Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t)) : ℝ) : ℂ) := by
  have h := exp_mul_I_integral_cpow_half (c := -(1 / 2 : ℝ)) hnonpos
  have hc1 : ((-(1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = -(Complex.I / 2) := by push_cast; ring
  have hc2 : -(-(1 / 2 : ℝ)) *
      ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s), Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t) =
      (1 / 2 : ℝ) *
        ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s), Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t) := by
    ring
  rw [← hc1, ← hc2]
  exact h

/-- When $\frac{d}{dt}(\sigma(t)/t) \le 0$ on $(0, \pi s]$, evaluating the literal principal-branch
expression with prefactor $-i / 2$ in Eq. (22) (`average-ratio.tex:168`, `arXiv:2508.14172v2`)
produces the companion branch $E_2(s) / E_1(s) = \sqrt{E_2(s)} \exp(+\Psi(s))$ rather than
$E_1(s)$. -/
theorem orthogonalGapProb_principal_minus_eq_companion {σ : ℝ → ℝ} {s : ℝ}
    (hnonpos : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi * s), deriv (fun u : ℝ ↦ σ u / u) t ≤ 0) :
    (Real.sqrt (unitaryGapProb σ s) : ℂ) *
        Complex.exp (-(Complex.I / 2) *
          ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s),
            ((deriv (fun u : ℝ ↦ σ u / u) t : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) =
      (unitaryGapProb σ s : ℂ) / orthogonalGapProb σ s ∧
    (Real.sqrt (unitaryGapProb σ s) : ℂ) *
        Complex.exp (-(Complex.I / 2) *
          ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s),
            ((deriv (fun u : ℝ ↦ σ u / u) t : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) =
      ((Real.sqrt (unitaryGapProb σ s) *
        Real.exp ((1 / 2 : ℝ) *
          ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s),
            Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t)) : ℝ) : ℂ) := by
  have h1 := principalMinusOrthogonalGapProb_eq_real_exp hnonpos
  exact ⟨h1.trans (unitaryGapProb_div_orthogonalGapProb hnonpos).symm, h1⟩

private lemma asympModel_asymptotics :
    HasPainleveVSineKernelAsymptotics (fun t : ℝ ↦ -t / Real.pi - (t / Real.pi) ^ 2) := by
  rw [hasPainleveVSineKernelAsymptotics_def]
  have hzero : (fun t : ℝ ↦
      ((-t / Real.pi - (t / Real.pi) ^ 2) + t / Real.pi + (t / Real.pi) ^ 2) / t ^ 2) =
      fun _ ↦ 0 := by
    ext t
    ring
  rw [hzero]
  exact tendsto_const_nhds

private lemma asympModel_differentiableAt (u : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ ↦ -t / Real.pi - (t / Real.pi) ^ 2) u :=
  ((differentiableAt_id.neg).div_const Real.pi).sub
    ((differentiableAt_id.div_const Real.pi).pow 2)

private lemma asympModel_deriv_div_self {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    deriv (fun u : ℝ ↦ (-u / Real.pi - (u / Real.pi) ^ 2) / u) t = -1 / Real.pi ^ 2 := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hev : (fun u : ℝ ↦ (-u / Real.pi - (u / Real.pi) ^ 2) / u) =ᶠ[nhds t]
      fun u : ℝ ↦ -1 / Real.pi - u / Real.pi ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    field_simp [hu0, hpi_ne]
  have hlin : HasDerivAt (fun u : ℝ ↦ -1 / Real.pi - u / Real.pi ^ 2)
      (0 - 1 / Real.pi ^ 2) t :=
    (hasDerivAt_const t (-1 / Real.pi)).sub ((hasDerivAt_id t).div_const (Real.pi ^ 2))
  rw [hev.deriv_eq, hlin.deriv]
  ring

private lemma asympModel_deriv_div_self_nonpos {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    deriv (fun u : ℝ ↦ (-u / Real.pi - (u / Real.pi) ^ 2) / u) t ≤ 0 := by
  rw [asympModel_deriv_div_self ht]
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg Real.pi)

private lemma asympModel_continuousOn_deriv_div_self :
    ContinuousOn (fun t : ℝ ↦ deriv (fun u : ℝ ↦ (-u / Real.pi - (u / Real.pi) ^ 2) / u) t)
      (Set.Ioi 0) :=
  ContinuousOn.congr (continuousOn_const (c := -1 / Real.pi ^ 2))
    fun _ ht ↦ asympModel_deriv_div_self ht

private lemma asympModel_tendsto_deriv_div_self :
    Tendsto (fun t : ℝ ↦ deriv (fun u : ℝ ↦ (-u / Real.pi - (u / Real.pi) ^ 2) / u) t)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-1 / Real.pi ^ 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with _ ht
  exact (asympModel_deriv_div_self ht).symm

private lemma asympModel_integrableOn_sqrt (b : ℝ) :
    IntegrableOn (fun t : ℝ ↦
      Real.sqrt (-deriv (fun u : ℝ ↦ (-u / Real.pi - (u / Real.pi) ^ 2) / u) t))
      (Set.Ioc 0 b) :=
  integrableOn_Ioc_of_continuousOn_tendsto
    ((ContinuousOn.sqrt (ContinuousOn.neg asympModel_continuousOn_deriv_div_self)).mono
      fun _ ht ↦ ht.1)
    (by simpa [sqrt_neg_neg_inv_pi_sq] using asympModel_tendsto_deriv_div_self.neg.sqrt)

/-- Counterexample demonstrating why the principal square-root branch with prefactor $-i / 2$ in
Eq. (22) (`average-ratio.tex:168`, `arXiv:2508.14172v2`) cannot represent $E_1(s)$: on the
asymptotic solution $\sigma(t) = -t/\pi - (t/\pi)^2$, the real part $E_+(s)$ of the literal
$-i / 2$ principal-branch expression satisfies $E_+(s) = e^{-s^2 / 4}$ for $s > 0$, hence
$E_+'(0^+) = 0$ (instead of $-1$) and $E_+''(1) = -\frac{1}{4} e^{-1/4} < 0$, whereas the true
`orthogonalGapProb` branch satisfies $E_1'(0^+) = -1$. -/
theorem orthogonalGapProb_principal_minus_deriv_zero_counterexample :
    let σ : ℝ → ℝ := fun t ↦ -t / Real.pi - (t / Real.pi) ^ 2
    let E_plus : ℝ → ℝ := fun s ↦
      ((Real.sqrt (unitaryGapProb σ s) : ℂ) *
        Complex.exp (-(Complex.I / 2) *
          ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s),
            ((deriv (fun u : ℝ ↦ σ u / u) t : ℝ) : ℂ) ^ ((1 : ℂ) / 2))).re
    HasPainleveVSineKernelAsymptotics σ ∧
    (∀ t ∈ Set.Ioi (0 : ℝ), deriv (fun u : ℝ ↦ σ u / u) t ≤ 0) ∧
    (∀ s : ℝ, 0 < s → E_plus s = Real.exp (-s ^ 2 / 4)) ∧
    Tendsto (deriv E_plus) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) ∧
    deriv (deriv E_plus) 1 < 0 ∧
    Tendsto (fun s : ℝ ↦ deriv (fun y : ℝ ↦ (orthogonalGapProb σ y).re) s)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-1)) := by
  intro σ E_plus
  have hE_plus_eq : ∀ s : ℝ, 0 < s → E_plus s = Real.exp (-s ^ 2 / 4) := by
    intro s hs
    have hnonpos_s : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi * s), deriv (fun u : ℝ ↦ σ u / u) t ≤ 0 :=
      fun _ ht ↦ asympModel_deriv_div_self_nonpos ht.1
    have hpi_s : 0 < Real.pi * s := mul_pos Real.pi_pos hs
    have hE_plus_re : E_plus s = Real.sqrt (unitaryGapProb σ s) *
        Real.exp ((1 / 2 : ℝ) *
          ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s),
            Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t)) := by
      dsimp only [E_plus]
      rw [principalMinusOrthogonalGapProb_eq_real_exp hnonpos_s, Complex.ofReal_re]
    have hInt₁ : (∫ t in Set.Ioc (0 : ℝ) (Real.pi * s), σ t / t) = -s - s ^ 2 / 2 := by
      have hcongr : (∫ t in Set.Ioc (0 : ℝ) (Real.pi * s), σ t / t) =
          ∫ t in (0 : ℝ)..(Real.pi * s), (-1 / Real.pi - t / Real.pi ^ 2) := by
        rw [intervalIntegral.integral_of_le hpi_s.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        dsimp only [σ]
        field_simp [ne_of_gt ht.1, Real.pi_ne_zero]
      have hF : ∀ t ∈ Set.uIcc 0 (Real.pi * s),
          HasDerivAt (fun u : ℝ ↦ -u / Real.pi - u ^ 2 / (2 * Real.pi ^ 2))
            (-1 / Real.pi - t / Real.pi ^ 2) t := fun t _ ↦
        (((hasDerivAt_id t).neg.div_const Real.pi).sub
          (((hasDerivAt_id t).pow 2).div_const (2 * Real.pi ^ 2))).congr_deriv
          (by simp only [id_eq]; ring)
      have hint_lin : IntervalIntegrable (fun t : ℝ ↦ -1 / Real.pi - t / Real.pi ^ 2)
          volume 0 (Real.pi * s) :=
        (continuous_const.sub (continuous_id.div_const (Real.pi ^ 2))).intervalIntegrable 0 _
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_lin]
      field_simp [Real.pi_ne_zero]
      ring
    have hsqrtE₂ : Real.sqrt (unitaryGapProb σ s) = Real.exp (-s / 2 - s ^ 2 / 4) := by
      rw [unitaryGapProb_def, hInt₁]
      have hexp : Real.exp (-s - s ^ 2 / 2) =
          Real.exp (-s / 2 - s ^ 2 / 4) * Real.exp (-s / 2 - s ^ 2 / 4) := by
        rw [← Real.exp_add]
        ring_nf
      rw [hexp, Real.sqrt_mul_self (Real.exp_pos _).le]
    have hInt₂ : (∫ t in Set.Ioc (0 : ℝ) (Real.pi * s),
        Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t)) = s := by
      have hcongr : (∫ t in Set.Ioc (0 : ℝ) (Real.pi * s),
          Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t)) =
          ∫ _ in (0 : ℝ)..(Real.pi * s), (1 / Real.pi) := by
        rw [intervalIntegral.integral_of_le hpi_s.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [asympModel_deriv_div_self ht.1, sqrt_neg_neg_inv_pi_sq]
      rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [Real.pi_ne_zero]
    rw [hE_plus_re, hsqrtE₂, hInt₂, ← Real.exp_add]
    ring_nf
  have hg_deriv : ∀ y : ℝ,
      HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2 / 4)) (Real.exp (-y ^ 2 / 4) * (-y / 2)) y :=
    fun y ↦ (((hasDerivAt_id y).pow 2).neg.div_const 4).congr_deriv
      (by simp only [id_eq]; ring) |>.exp
  have hderiv_E_plus : ∀ s ∈ Set.Ioi (0 : ℝ),
      deriv E_plus s = Real.exp (-s ^ 2 / 4) * (-s / 2) := by
    intro s hs
    have hev : E_plus =ᶠ[nhds s] fun u : ℝ ↦ Real.exp (-u ^ 2 / 4) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) hE_plus_eq
    exact ((hg_deriv s).congr_of_eventuallyEq hev).deriv
  have htend_E_plus : Tendsto (deriv E_plus) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hcont_fn : Continuous (fun s : ℝ ↦ Real.exp (-s ^ 2 / 4) * (-s / 2)) :=
      (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 4)).mul
        (continuous_id.neg.div_const 2)
    have h1 := hcont_fn.continuousWithinAt (s := Set.Ioi 0) (x := 0)
    have hval : Real.exp (-0 ^ 2 / 4) * (-0 / 2) = 0 := by ring
    rw [ContinuousWithinAt, hval] at h1
    exact h1.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hderiv_E_plus s hs).symm)
  have hderiv2_neg : deriv (deriv E_plus) 1 < 0 := by
    have hev1 : deriv E_plus =ᶠ[nhds 1] fun u : ℝ ↦ Real.exp (-u ^ 2 / 4) * (-u / 2) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds one_pos) hderiv_E_plus
    have hlin1 : HasDerivAt (fun u : ℝ ↦ -u / 2) (-1 / 2) 1 :=
      (hasDerivAt_id (1 : ℝ)).neg.div_const 2
    have hprod := ((hg_deriv 1).mul hlin1).congr_deriv
      (by ring : (Real.exp (-1 ^ 2 / 4) * (-1 / 2)) * (-1 / 2) +
        Real.exp (-1 ^ 2 / 4) * (-1 / 2) = -(1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)))
    rw [(hprod.congr_of_eventuallyEq hev1).deriv]
    nlinarith [Real.exp_pos (-(1 / 4 : ℝ))]
  have hcont_div : ContinuousOn (fun t : ℝ ↦ σ t / t) (Set.Ioi 0) :=
    fun t ht ↦ ((asympModel_differentiableAt t).continuousAt.div continuousAt_id
      (ne_of_gt ht)).continuousWithinAt
  exact ⟨asympModel_asymptotics, fun _ ht ↦ asympModel_deriv_div_self_nonpos ht, hE_plus_eq,
    htend_E_plus, hderiv2_neg, tendsto_deriv_orthogonalGapProb_re_zero one_pos
      asympModel_asymptotics hcont_div asympModel_continuousOn_deriv_div_self
      asympModel_tendsto_deriv_div_self fun _ ht ↦ asympModel_deriv_div_self_nonpos ht.1⟩

/-! ### Unconditional Non-Vacuity Witnesses (Section 4) -/

/-- Unconditional non-vacuity witness for `IsPainleveVSineKernelSigma`: the affine function
$\sigma(t) = -t / \pi + 1 / \pi^2$ satisfies the Painlevé V $\sigma$-equation identically on
$(0, \infty)$ with nonnegative radicand, $\sigma'(t) = -1 / \pi \ne 0$, and
$\sigma(t) - t\sigma'(t) = 1 / \pi^2 > 0$. -/
theorem exists_painleveV_sigma_witness :
    ∃ σ : ℝ → ℝ,
      IsPainleveVSineKernelSigma σ (Set.Ioi 0) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ),
        deriv σ t ≠ 0 ∧
        0 < σ t - t * deriv σ t ∧
        0 ≤ (σ t - t * deriv σ t) * (t * deriv σ t - σ t + (deriv σ t) ^ 2)) := by
  let σ : ℝ → ℝ := fun t ↦ -t / Real.pi + 1 / Real.pi ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt σ (-1 / Real.pi) t := fun t ↦
    (((hasDerivAt_id t).neg.div_const Real.pi).add
      (hasDerivAt_const t (1 / Real.pi ^ 2))).congr_deriv (by ring)
  have hderiv_fn : deriv σ = fun _ : ℝ ↦ -1 / Real.pi := by
    ext t
    exact (hderiv t).deriv
  have hfactor : ∀ t : ℝ, t * (-1 / Real.pi) - σ t + (-1 / Real.pi) ^ 2 = 0 := fun t ↦ by
    dsimp only [σ]
    ring
  refine ⟨σ, fun t _ ↦ ⟨(hderiv t).differentiableAt, ?_, ?_, ?_⟩, fun t _ ↦ ?_⟩
  · rw [hderiv_fn]
    exact differentiableAt_const _
  · rw [hderiv_fn, hfactor t, mul_zero]
  · rw [hderiv_fn, deriv_const, hfactor t, mul_zero, Real.sqrt_zero, mul_zero]
  · rw [(hderiv t).deriv]
    refine ⟨div_ne_zero (by norm_num) Real.pi_ne_zero, ?_, ?_⟩
    · have hsub : σ t - t * (-1 / Real.pi) = 1 / Real.pi ^ 2 := by
        dsimp only [σ]
        ring
      rw [hsub]
      exact one_div_pos.mpr (sq_pos_of_pos Real.pi_pos)
    · rw [hfactor t, mul_zero]

/-- Unconditional non-vacuity witness: for every $s > 0$, the asymptotic expansion
$\sigma(t) = -t/\pi - (t/\pi)^2$ satisfies `HasPainleveVSineKernelAsymptotics`, smoothness on
$(0, \infty)$, $\frac{d}{dt}(\sigma(t)/t) \le 0$ on $(0, \pi s]$, and all $E_2, P_2, E_1, E_4$
identities (including $E_1'(0^+) = -1$) simultaneously. -/
theorem exists_painleveV_gapProb_witness {s : ℝ} (hs : 0 < s) :
    ∃ σ : ℝ → ℝ,
      HasPainleveVSineKernelAsymptotics σ ∧
      (∀ u ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ σ u) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi * s), deriv (fun u : ℝ ↦ σ u / u) t ≤ 0) ∧
      0 < unitaryGapProb σ s ∧
      HasDerivAt (unitaryGapProb σ) ((σ (Real.pi * s) / s) * unitaryGapProb σ s) s ∧
      deriv (deriv (unitaryGapProb σ)) s = unitarySpacingFromSigma σ (deriv σ) s ∧
      orthogonalGapProb σ s =
        ((Real.sqrt (unitaryGapProb σ s) *
          Real.exp (-((1 / 2 : ℝ) *
            ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s),
              Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t))) : ℝ) : ℂ) ∧
      (0 < (orthogonalGapProb σ s).re ∧ (orthogonalGapProb σ s).im = 0) ∧
      symplecticHalfGapProb (orthogonalGapProb σ) (fun u ↦ (unitaryGapProb σ u : ℂ)) s =
        ((Real.sqrt (unitaryGapProb σ s) *
          Real.cosh ((1 / 2 : ℝ) *
            ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s),
              Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) t)) : ℝ) : ℂ) ∧
      (0 < (symplecticHalfGapProb (orthogonalGapProb σ)
        (fun u ↦ (unitaryGapProb σ u : ℂ)) s).re ∧
        (symplecticHalfGapProb (orthogonalGapProb σ)
          (fun u ↦ (unitaryGapProb σ u : ℂ)) s).im = 0) ∧
      HasDerivAt (fun y : ℝ ↦ (orthogonalGapProb σ y).re)
        ((1 / 2 : ℝ) *
          (σ (Real.pi * s) / s -
            Real.pi * Real.sqrt (-deriv (fun u : ℝ ↦ σ u / u) (Real.pi * s))) *
          (orthogonalGapProb σ s).re) s ∧
      Tendsto (fun y : ℝ ↦ deriv (fun u : ℝ ↦ (orthogonalGapProb σ u).re) y)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-1)) := by
  let σ : ℝ → ℝ := fun t ↦ -t / Real.pi - (t / Real.pi) ^ 2
  have hdiff : ∀ u ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ σ u :=
    fun u _ ↦ asympModel_differentiableAt u
  have hcont : ContinuousOn σ (Set.Ioi 0) :=
    fun u hu ↦ (hdiff u hu).continuousAt.continuousWithinAt
  have hnonpos : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi * s), deriv (fun u : ℝ ↦ σ u / u) t ≤ 0 :=
    fun _ ht ↦ asympModel_deriv_div_self_nonpos ht.1
  have hcont_div : ContinuousOn (fun t : ℝ ↦ σ t / t) (Set.Ioi 0) :=
    hcont.div continuousOn_id fun _ ht ↦ ne_of_gt ht
  exact ⟨σ, asympModel_asymptotics, hdiff, hnonpos, unitaryGapProb_pos σ s,
    hasDerivAt_unitaryGapProb_of_asymptotics hs hcont asympModel_asymptotics,
    secondDeriv_unitaryGapProb_eq_of_asymptotics hs hdiff asympModel_asymptotics,
    orthogonalGapProb_eq_real_exp hnonpos,
    ⟨orthogonalGapProb_re_pos hnonpos, orthogonalGapProb_im_eq_zero hnonpos⟩,
    symplecticHalfGapProb_eq_real_cosh hnonpos,
    ⟨symplecticHalfGapProb_re_pos hnonpos, symplecticHalfGapProb_im_eq_zero hnonpos⟩,
    hasDerivAt_orthogonalGapProb_re hs (lt_add_one s)
      (fun _ ht ↦ asympModel_deriv_div_self_nonpos ht.1) hcont_div
      (asympModel_asymptotics.integrableOn_div_self (hcont.mono fun _ ht ↦ ht.1))
      asympModel_continuousOn_deriv_div_self (asympModel_integrableOn_sqrt (Real.pi * (s + 1))),
    tendsto_deriv_orthogonalGapProb_re_zero hs asympModel_asymptotics hcont_div
      asympModel_continuousOn_deriv_div_self asympModel_tendsto_deriv_div_self hnonpos⟩

end Papers.arxiv_2508_14172
