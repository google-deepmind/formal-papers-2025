module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from
   Makoto Nakamura, Takuma Yoshizumi, "Nonexistence of global weak solutions of Klein-Gordon
   equations with gauge variant semilinear terms in Friedmann-Lemaître-Robertson-Walker
   spacetimes", arXiv:2505.18633 (v1), https://arxiv.org/abs/2505.18633v1, © 2025 the authors,
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement implied. See README.md. -/

public import Papers.arxiv_2505_18633.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# ODE Positivity Comparison and Spatial-Mass Inequality

Establishes the second-order differential inequality comparison lemma and deduces the lower bound
on the spatial mass of global weak solutions to the gauge-variant semilinear Klein-Gordon
equation in FLRW spacetimes (`arXiv:2505.18633v1`, Section 2, Lemma 2.1 and `(Cauchy-w)`).

## Main declarations

* `Papers.arxiv_2505_18633.threshold_lt_imp_forall_nonneg`: extends a strict upper bound above
  the supremum on $(0, \infty)$ to $[0, \infty)$ by right-continuity at $0$.
* `Papers.arxiv_2505_18633.ode_positivity_comparison_ae_Ico`,
  `Papers.arxiv_2505_18633.ode_positivity_comparison_ae`,
  `Papers.arxiv_2505_18633.ode_positivity_comparison`,
  `Papers.arxiv_2505_18633.ode_positivity_comparison_Ico`: positivity, lower exponential bound,
  superlinear threshold bound, and derivative monotonicity on $[0, T_0)$ and $[0, \infty)$.
* `Papers.arxiv_2505_18633.ae_spatial_mass_ge_initial`: proves that for a global weak solution
  with finite speed of propagation and initial data above the threshold $S$, the spatial integral
  is integrable and satisfies $\mathrm{Re}\int_{\mathbb{R}^n} u(t, x)\,dx \ge w_0$ for almost
  every $t > 0$.
-/

public section

namespace Papers.arxiv_2505_18633

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace Laplacian ContDiff

/-- If `f` is continuous on `[0, ∞)` and `sSup {f t | t > 0} < w₀` with bounded range on `(0, ∞)`,
then `f t < w₀` for every `t ≥ 0`. -/
theorem threshold_lt_imp_forall_nonneg {f : ℝ → ℝ} {w₀ : ℝ}
    (hf : ContinuousOn f (Ici 0))
    (hbdd : BddAbove (Set.range fun t : Ioi (0 : ℝ) ↦ f t.1))
    (hlt : sSup (Set.range fun t : Ioi (0 : ℝ) ↦ f t.1) < w₀) :
    ∀ t ≥ 0, f t < w₀ := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      (hf 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hle : f 0 ≤ sSup (Set.range fun s : Ioi (0 : ℝ) ↦ f s.1) := by
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact le_csSup hbdd ⟨⟨s, hs⟩, rfl⟩
    exact lt_of_le_of_lt hle hlt
  · exact lt_of_le_of_lt (le_csSup hbdd ⟨⟨t, hpos⟩, rfl⟩) hlt

private lemma fubini_triangle_integral {φ ψ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hφ : ContinuousOn φ (Icc 0 t)) (hψ : IntervalIntegrable ψ volume 0 t) :
    (∫ u in (0 : ℝ)..t, φ u * ∫ s in (0 : ℝ)..u, ψ s) =
      ∫ s in (0 : ℝ)..t, (∫ u in s..t, φ u) * ψ s := by
  have hint_ψ : IntegrableOn ψ (Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hψ
  have hint_φ : IntegrableOn φ (Ioc 0 t) :=
    (hφ.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint_prod : Integrable (Function.uncurry fun u s : ℝ ↦
      {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q ↦ φ q.1 * ψ q.2) (u, s))
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) :=
    (hint_φ.mul_prod hint_ψ).indicator (measurableSet_le measurable_snd measurable_fst)
  have hswap := integral_integral_swap hint_prod
  have hlhs : (∫ u in (0 : ℝ)..t, φ u * ∫ s in (0 : ℝ)..u, ψ s) =
      ∫ u in Ioc 0 t, ∫ s in Ioc 0 t,
        {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q ↦ φ q.1 * ψ q.2) (u, s) := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hinter : Ioc 0 t ∩ Ioc 0 u = Ioc 0 u := inter_eq_right.mpr (Ioc_subset_Ioc_right hu.2)
    rw [intervalIntegral.integral_of_le hu.1.le, ← integral_const_mul,
      ← hinter, ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    by_cases hsu : s ≤ u <;> simp [hsu, hs.1]
  have hrhs : (∫ s in Ioc 0 t, ∫ u in Ioc 0 t,
      {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q ↦ φ q.1 * ψ q.2) (u, s)) =
      ∫ s in (0 : ℝ)..t, (∫ u in s..t, φ u) * ψ s := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hinter : Ioc 0 t ∩ Icc s t = Icc s t :=
      inter_eq_right.mpr fun u hu ↦ ⟨lt_of_lt_of_le hs.1 hu.1, hu.2⟩
    have h1 : (∫ u in Ioc 0 t, {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q ↦ φ q.1 * ψ q.2) (u, s)) =
        ∫ u in s..t, φ u * ψ s := by
      have h2 : ∫ u in Icc s t, φ u * ψ s =
          ∫ u in Ioc 0 t, {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q ↦ φ q.1 * ψ q.2) (u, s) := by
        rw [← hinter, ← setIntegral_indicator measurableSet_Icc]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        by_cases hsu : s ≤ u <;> simp [hsu, hu.2]
      have h3 : (∫ u in s..t, φ u * ψ s) = ∫ u in Icc s t, φ u * ψ s := by
        rw [intervalIntegral.integral_of_le hs.2, integral_Ioc_eq_integral_Ioo,
          ← integral_Icc_eq_integral_Ioo]
      rw [h3, h2]
    rw [h1, intervalIntegral.integral_mul_const]
  rw [hlhs, hswap, hrhs]

private lemma double_integral_eq_sub_mul {g : ℝ → ℝ}
    (hg : ∀ T ≥ 0, IntervalIntegrable g volume 0 T) {t : ℝ} (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..u, g s) = ∫ s in (0 : ℝ)..t, (t - s) * g s := by
  have h := fubini_triangle_integral (φ := fun _ ↦ (1 : ℝ)) (ψ := g) ht continuousOn_const (hg t ht)
  simpa using h

private lemma ibp_primitive {φ φ' g : ℝ → ℝ} {v₀ t : ℝ} (ht : 0 ≤ t)
    (hφ : ∀ x ∈ Icc 0 t, HasDerivAt φ (φ' x) x)
    (hφ' : ContinuousOn φ' (Icc 0 t)) (hg : IntervalIntegrable g volume 0 t) :
    ∫ s in (0 : ℝ)..t, φ s * g s =
      φ t * (v₀ + ∫ s in (0 : ℝ)..t, g s) - φ 0 * v₀ -
        ∫ u in (0 : ℝ)..t, φ' u * (v₀ + ∫ s in (0 : ℝ)..u, g s) := by
  have hftc : ∀ s ∈ Icc 0 t, ∫ u in s..t, φ' u = φ t - φ s := by
    intro s hs
    have hsub : Icc s t ⊆ Icc 0 t := fun x hx ↦ ⟨le_trans hs.1 hx.1, hx.2⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hφ x (hsub (by rwa [uIcc_of_le hs.2] at hx)))
      ((hφ'.mono hsub).intervalIntegrable_of_Icc hs.2)
  have hfub := fubini_triangle_integral ht hφ' hg
  have h_lhs : (∫ s in (0 : ℝ)..t, (∫ u in s..t, φ' u) * g s) =
      (∫ s in (0 : ℝ)..t, φ t * g s) - ∫ s in (0 : ℝ)..t, φ s * g s := by
    have hcongr : (∫ s in (0 : ℝ)..t, (∫ u in s..t, φ' u) * g s) =
        ∫ s in (0 : ℝ)..t, (φ t * g s - φ s * g s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      rw [hftc s hs, sub_mul]
    have hφ_cont : ContinuousOn φ (uIcc 0 t) := fun x hx ↦
      (hφ x (by rwa [uIcc_of_le ht] at hx)).continuousAt.continuousWithinAt
    rw [hcongr, intervalIntegral.integral_sub (hg.const_mul _) (hg.continuousOn_mul hφ_cont)]
  have h_rhs : (∫ u in (0 : ℝ)..t, φ' u * (v₀ + ∫ s in (0 : ℝ)..u, g s)) =
      (φ t - φ 0) * v₀ + ∫ u in (0 : ℝ)..t, φ' u * ∫ s in (0 : ℝ)..u, g s := by
    have hcongr : (∫ u in (0 : ℝ)..t, φ' u * (v₀ + ∫ s in (0 : ℝ)..u, g s)) =
        ∫ u in (0 : ℝ)..t, (φ' u * v₀ + φ' u * ∫ s in (0 : ℝ)..u, g s) := by
      congr 1 with u; ring
    have hint1 : IntervalIntegrable (fun u ↦ φ' u * v₀) volume 0 t :=
      (hφ'.mul continuousOn_const).intervalIntegrable_of_Icc ht
    have hint2 : IntervalIntegrable (fun u ↦ φ' u * ∫ s in (0 : ℝ)..u, g s) volume 0 t := by
      have hp : ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (Icc 0 t) := by
        have hint_icc : IntegrableOn g (uIcc 0 t) := by
          rw [uIcc_of_le ht]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hg
        have h := intervalIntegral.continuousOn_primitive_interval hint_icc
        rwa [uIcc_of_le ht] at h
      exact (hφ'.mul hp).intervalIntegrable_of_Icc ht
    rw [hcongr, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_mul_const,
      hftc 0 ⟨le_rfl, ht⟩]
  rw [intervalIntegral.integral_const_mul] at h_lhs
  linarith

private lemma continuousOn_primitive_nonneg {g : ℝ → ℝ}
    (hg : ∀ T ≥ 0, IntervalIntegrable g volume 0 T) :
    ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (Ici 0) := by
  intro u hu
  have hu1 : (0 : ℝ) ≤ u + 1 := by linarith [show (0 : ℝ) ≤ u from hu]
  have hint_icc : IntegrableOn g (uIcc 0 (u + 1)) := by
    rw [uIcc_of_le hu1]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hu1).mp (hg (u + 1) hu1)
  have h1 := intervalIntegral.continuousOn_primitive_interval hint_icc
  rw [uIcc_of_le hu1] at h1
  have hmem : Icc 0 (u + 1) ∈ 𝓝[Ici 0] u :=
    Filter.mem_of_superset
      (inter_mem (self_mem_nhdsWithin (s := Ici (0 : ℝ)))
        (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : u < u + 1))))
      Ico_subset_Icc_self
  exact (h1 u ⟨hu, by linarith⟩).mono_left (nhdsWithin_le_iff.mpr hmem)

private lemma hasDerivWithinAt_double_integral {g : ℝ → ℝ}
    (hg : ∀ T ≥ 0, IntervalIntegrable g volume 0 T)
    {w : ℝ → ℝ} {w₀ w₁ c : ℝ}
    (hw : ∀ t ≥ 0, w t = w₀ + w₁ * t + c ^ 2 * ∫ s in (0 : ℝ)..t, (t - s) * g s)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt w (w₁ + c ^ 2 * ∫ s in (0 : ℝ)..t, g s) (Ici 0) t := by
  let G : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, g s
  let G₀ : ℝ → ℝ := fun u ↦ G (max 0 u)
  let W : ℝ → ℝ := fun r ↦ w₀ + w₁ * r + c ^ 2 * ∫ u in (0 : ℝ)..r, G u
  have hG_cont : ContinuousOn G (Ici 0) := continuousOn_primitive_nonneg hg
  have hG₀_cont : Continuous G₀ :=
    continuousOn_univ.mp
      (hG_cont.comp (continuous_const.max continuous_id).continuousOn fun u _ ↦ le_max_left 0 u)
  have hF_deriv : HasDerivWithinAt (fun r ↦ ∫ u in (0 : ℝ)..r, G u) (G t) (Ici 0) t := by
    have h0 : HasDerivWithinAt (fun r ↦ ∫ u in (0 : ℝ)..r, G₀ u) (G₀ t) (Ici 0) t :=
      (intervalIntegral.integral_hasDerivAt_right (hG₀_cont.intervalIntegrable 0 t)
        (hG₀_cont.stronglyMeasurableAtFilter volume (𝓝 t))
        hG₀_cont.continuousAt).hasDerivWithinAt
    refine (h0.congr (f₁ := fun r ↦ ∫ u in (0 : ℝ)..r, G u)
      (fun r hr ↦ ?_)
      (intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le ht] at hu; dsimp [G₀]; rw [max_eq_right hu.1])).congr_deriv ?_
    · have hr0 : 0 ≤ r := hr
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hr0] at hu
      dsimp [G₀]; rw [max_eq_right hu.1]
    · dsimp [G₀]; rw [max_eq_right ht]
  have hW_deriv : HasDerivWithinAt W (w₁ + c ^ 2 * G t) (Ici 0) t := by
    have hd1 : HasDerivWithinAt (fun r : ℝ ↦ w₀ + w₁ * r) w₁ (Ici 0) t := by
      simpa using ((hasDerivWithinAt_id t (Ici 0)).const_mul w₁).const_add w₀
    convert hd1.add (hF_deriv.const_mul (c ^ 2)) using 1
  refine hW_deriv.congr (fun r hr ↦ ?_) ?_
  · dsimp [W, G]
    rw [double_integral_eq_sub_mul hg hr, hw r hr]
  · dsimp [W, G]
    rw [double_integral_eq_sub_mul hg ht, hw t ht]

private lemma exp_deriv_combo_integral {g : ℝ → ℝ}
    (hg : ∀ T ≥ 0, IntervalIntegrable g volume 0 T)
    {w : ℝ → ℝ} {w₀ w₁ c : ℝ}
    (hw : ∀ t ≥ 0, w t = w₀ + w₁ * t + c ^ 2 * ∫ s in (0 : ℝ)..t, (t - s) * g s)
    {t : ℝ} (ht : 0 ≤ t) (α : ℝ) :
    let v : ℝ → ℝ := fun r ↦ w₁ + c ^ 2 * ∫ s in (0 : ℝ)..r, g s
    Real.exp (-α * t) * (v t + α * w t) - (w₁ + α * w₀) =
      ∫ s in (0 : ℝ)..t, Real.exp (-α * s) * (c ^ 2 * g s - α ^ 2 * w s) := by
  intro v
  have hexp_cont : Continuous fun r : ℝ ↦ Real.exp (-α * r) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hexp_diff : ∀ s, HasDerivAt (fun r ↦ Real.exp (-α * r)) (-α * Real.exp (-α * s)) s :=
    fun s ↦ by simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-α)).exp
  have hv_cont : ContinuousOn v (Ici 0) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_primitive_nonneg hg))
  have hw_cont : ContinuousOn w (Ici 0) := fun u hu ↦
    (hasDerivWithinAt_double_integral hg hw hu).continuousWithinAt
  have hIBP_v := ibp_primitive (φ := fun r ↦ Real.exp (-α * r))
    (φ' := fun r ↦ -α * Real.exp (-α * r)) (g := fun s ↦ c ^ 2 * g s) (v₀ := w₁) ht
    (fun s _ ↦ hexp_diff s) (continuous_const.mul hexp_cont).continuousOn
    ((hg t ht).const_mul (c ^ 2))
  simp only [mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_const_mul] at hIBP_v
  have hIBP_w : ∫ s in (0 : ℝ)..t, Real.exp (-α * s) * (α * v s) =
      Real.exp (-α * t) * (α * w t) - α * w₀ +
        ∫ s in (0 : ℝ)..t, Real.exp (-α * s) * (α ^ 2 * w s) := by
    have hu_deriv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivWithinAt (fun r ↦ Real.exp (-α * r)) (-α * Real.exp (-α * s)) (uIcc 0 t) s :=
      fun s _ ↦ (hexp_diff s).hasDerivWithinAt
    have hv_deriv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivWithinAt (fun r ↦ α * w r) (α * v s) (uIcc 0 t) s := by
      intro s hs; rw [uIcc_of_le ht] at hs ⊢
      exact ((hasDerivWithinAt_double_integral hg hw hs.1).mono Icc_subset_Ici_self).const_mul α
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu_deriv hv_deriv
      ((continuous_const.mul hexp_cont).intervalIntegrable 0 t)
      (((hv_cont.mono Icc_subset_Ici_self).const_mul α).intervalIntegrable_of_Icc ht)
    have hw0 : w 0 = w₀ := by simp [hw 0 le_rfl]
    simp only [mul_zero, Real.exp_zero, one_mul, hw0] at h
    have h2 : (∫ s in (0 : ℝ)..t, (-α * Real.exp (-α * s)) * (α * w s)) =
        -(∫ s in (0 : ℝ)..t, Real.exp (-α * s) * (α ^ 2 * w s)) := by
      rw [← intervalIntegral.integral_neg]; congr 1 with s; ring
    linarith
  have h1 : (∫ s in (0 : ℝ)..t, (-α * Real.exp (-α * s)) * (w₁ + c ^ 2 * ∫ r in (0 : ℝ)..s, g r)) =
      -(α * ∫ s in (0 : ℝ)..t, Real.exp (-α * s) * v s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    congr 1 with s; dsimp [v]; ring
  have h2 : (∫ s in (0 : ℝ)..t, Real.exp (-α * s) * (α * v s)) =
      α * ∫ s in (0 : ℝ)..t, Real.exp (-α * s) * v s := by
    have : (fun s ↦ Real.exp (-α * s) * (α * v s)) =
        fun s ↦ α * (Real.exp (-α * s) * v s) := by ext s; ring
    rw [this, intervalIntegral.integral_const_mul]
  have hsub : (∫ s in (0 : ℝ)..t, Real.exp (-α * s) * (c ^ 2 * g s - α ^ 2 * w s)) =
      (∫ s in (0 : ℝ)..t, Real.exp (-α * s) * (c ^ 2 * g s)) -
        ∫ s in (0 : ℝ)..t, Real.exp (-α * s) * (α ^ 2 * w s) := by
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub
      (((hg t ht).const_mul (c ^ 2)).continuousOn_mul hexp_cont.continuousOn)
      ((hexp_cont.continuousOn.mul
        ((hw_cont.mono Icc_subset_Ici_self).const_mul (α ^ 2))).intervalIntegrable_of_Icc ht)
  dsimp [v]; linarith

private lemma positivity_implies_exp_and_deriv_ge {T₀ c θ p N w₀ w₁ T_end : ℝ}
    {Msq b g w : ℝ → ℝ}
    (hc : 0 < c) (hθ0 : 0 < θ) (_hp : 1 < p) (hN : 0 ≤ N)
    (hb_pos : ∀ t ∈ Ico 0 T₀, 0 < b t)
    (hw₀ : 0 < w₀) (hw₁ : c * N * w₀ ≤ w₁)
    (hg_int : ∀ T ≥ 0, IntervalIntegrable g volume 0 T)
    (hw_eq : ∀ t ≥ 0, w t = w₀ + w₁ * t + c ^ 2 * ∫ s in (0 : ℝ)..t, (t - s) * g s)
    (hg_ode : ∀ᵐ t ∂(volume.restrict (Ioo 0 T₀)),
      0 ≤ g t + Msq t * w t - b t * |w t| ^ p)
    (hT_pos : 0 < T_end) (hT_le : T_end ≤ T₀)
    (hP : ∀ r ∈ Ico 0 T_end, 0 < w r ∧ N ^ 2 < (1 - θ) * b r * w r ^ (p - 1) - Msq r) :
    w₀ * Real.exp (c * N * T_end) ≤ w T_end ∧
      w₁ ≤ w₁ + c ^ 2 * ∫ s in (0 : ℝ)..T_end, g s := by
  let v : ℝ → ℝ := fun r ↦ w₁ + c ^ 2 * ∫ s in (0 : ℝ)..r, g s
  have hw_cont : ContinuousOn w (Ici 0) := fun u hu ↦
    (hasDerivWithinAt_double_integral hg_int hw_eq hu).continuousWithinAt
  have hv_cont : ContinuousOn v (Ici 0) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_primitive_nonneg hg_int))
  have hg_bound : ∀ᵐ r ∂(volume.restrict (Ioo 0 T_end)), N ^ 2 * w r ≤ g r ∧ 0 ≤ g r := by
    have h_ae_sub : ∀ᵐ r ∂(volume.restrict (Ioo 0 T_end)),
        0 ≤ g r + Msq r * w r - b r * |w r| ^ p :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hT_le) le_rfl) hg_ode
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h_ae_sub] with r hr hode
    have hPr := hP r ⟨hr.1.le, hr.2⟩
    have habs : |w r| ^ p = w r ^ (p - 1) * w r := by
      rw [abs_of_pos hPr.1, ← Real.rpow_add_one hPr.1.ne', sub_add_cancel]
    have h1 : N ^ 2 * w r ≤ ((1 - θ) * b r * w r ^ (p - 1) - Msq r) * w r :=
      mul_le_mul_of_nonneg_right hPr.2.le hPr.1.le
    have h2 : 0 ≤ θ * b r * w r ^ (p - 1) * w r := by
      have := hb_pos r ⟨hr.1.le, lt_of_lt_of_le hr.2 hT_le⟩
      have := Real.rpow_nonneg hPr.1.le (p - 1); have := hPr.1.le; positivity
    have h3 : N ^ 2 * w r ≤ g r := by rw [habs] at hode; linarith
    exact ⟨h3, le_trans (mul_nonneg (sq_nonneg N) hPr.1.le) h3⟩
  have hv_ge : ∀ s ∈ Ico 0 T_end, w₁ ≤ v s := by
    intro s hs
    have hint_nonneg : 0 ≤ ∫ r in (0 : ℝ)..s, g r := by
      rw [intervalIntegral.integral_of_le hs.1]
      refine setIntegral_nonneg_of_ae_restrict ?_
      have h_sub : Ioc 0 s ⊆ Ioo 0 T_end := fun r hr ↦ ⟨hr.1, lt_of_le_of_lt hr.2 hs.2⟩
      exact Filter.Eventually.mono (ae_mono (Measure.restrict_mono h_sub le_rfl) hg_bound)
        fun r hr ↦ hr.2
    dsimp [v]; linarith [mul_nonneg (sq_nonneg c) hint_nonneg]
  let α := c * N
  have hα : 0 ≤ α := mul_nonneg hc.le hN
  have hexp_ge : ∀ s ∈ Ico 0 T_end, 2 * α * w₀ ≤ Real.exp (-α * s) * (v s + α * w s) := by
    intro s hs
    have hcombo := exp_deriv_combo_integral hg_int hw_eq hs.1 α
    dsimp at hcombo
    have hint_nonneg : 0 ≤ ∫ r in (0 : ℝ)..s, Real.exp (-α * r) * (c ^ 2 * g r - α ^ 2 * w r) := by
      rw [intervalIntegral.integral_of_le hs.1]
      refine setIntegral_nonneg_of_ae_restrict ?_
      have h_sub : Ioc 0 s ⊆ Ioo 0 T_end := fun r hr ↦ ⟨hr.1, lt_of_le_of_lt hr.2 hs.2⟩
      filter_upwards [ae_mono (Measure.restrict_mono h_sub le_rfl) hg_bound] with r hr
      refine mul_nonneg (Real.exp_nonneg _) ?_
      have hsq : α ^ 2 * w r = c ^ 2 * (N ^ 2 * w r) := by dsimp [α]; ring
      rw [hsq]; nlinarith [sq_nonneg c, hr.1]
    dsimp [v] at hcombo ⊢; linarith [show α * w₀ ≤ w₁ from hw₁]
  have hw_ge : ∀ s ∈ Ico 0 T_end, w₀ * Real.exp (α * s) ≤ w s := by
    intro s hs
    rcases eq_or_lt_of_le hα with hα0 | hα_pos
    · rw [← hα0, zero_mul, Real.exp_zero, mul_one]
      have hmono : MonotoneOn w (Icc 0 s) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := v) (convex_Icc 0 s)
          (hw_cont.mono Icc_subset_Ici_self) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
        · rw [interior_Icc] at hr
          exact ((hasDerivWithinAt_double_integral hg_int hw_eq hr.1.le).mono
            Icc_subset_Ici_self).hasDerivAt (Icc_mem_nhds hr.1 hr.2) |>.hasDerivWithinAt
        · rw [interior_Icc] at hr
          have hr_lt : r ∈ Ico 0 T_end := ⟨hr.1.le, lt_trans hr.2 hs.2⟩
          linarith [hv_ge r hr_lt, show (0 : ℝ) ≤ w₁ by nlinarith [hw₁]]
      have hw0 : w 0 = w₀ := by simp [hw_eq 0 le_rfl]
      exact hw0 ▸ hmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    · let Φ : ℝ → ℝ := fun r ↦ Real.exp (α * r) * w r
      have hexp_cont : Continuous fun r : ℝ ↦ Real.exp (α * r) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have hΦ_deriv : ∀ r ∈ Ioo (min 0 s) (max 0 s),
          HasDerivWithinAt Φ (Real.exp (α * r) * (v r + α * w r)) (Ioi r) r := by
        intro r hr
        rw [min_eq_left hs.1, max_eq_right hs.1] at hr
        have he : HasDerivWithinAt (fun u ↦ Real.exp (α * u))
            (α * Real.exp (α * r)) (Ioi r) r := by
          have hd : HasDerivAt (fun u ↦ Real.exp (α * u)) (α * Real.exp (α * r)) r := by
            simpa [mul_comm] using ((hasDerivAt_id r).const_mul α).exp
          exact hd.hasDerivWithinAt
        convert he.mul ((hasDerivWithinAt_double_integral hg_int hw_eq hr.1.le).mono
          (Ioi_subset_Ici hr.1.le)) using 1; ring
      have hΦ_int : IntervalIntegrable (fun r ↦ Real.exp (α * r) * (v r + α * w r)) volume 0 s :=
        (hexp_cont.continuousOn.mul ((hv_cont.mono Icc_subset_Ici_self).add
          (continuousOn_const.mul (hw_cont.mono Icc_subset_Ici_self)))).intervalIntegrable_of_Icc
          hs.1
      have hftc1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (uIcc_of_le hs.1 ▸ (hexp_cont.continuousOn.mul (hw_cont.mono Icc_subset_Ici_self)))
        hΦ_deriv hΦ_int
      have hw0 : w 0 = w₀ := by simp [hw_eq 0 le_rfl]
      have hΦ0 : Φ 0 = w₀ := by simp [Φ, hw0]
      rw [hΦ0] at hftc1
      have hftc2 : ∫ r in (0 : ℝ)..s, 2 * α * w₀ * Real.exp (2 * α * r) =
          w₀ * (Real.exp (2 * α * s) - 1) := by
        have hd : ∀ r ∈ uIcc (0 : ℝ) s,
            HasDerivAt (fun u ↦ w₀ * Real.exp (2 * α * u))
              (2 * α * w₀ * Real.exp (2 * α * r)) r := by
          intro r _
          have h1 : HasDerivAt (fun u ↦ Real.exp (2 * α * u))
              (2 * α * Real.exp (2 * α * r)) r := by
            simpa [mul_comm] using ((hasDerivAt_id r).const_mul (2 * α)).exp
          convert h1.const_mul w₀ using 1; ring
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable _ _)
        simp only [mul_zero, Real.exp_zero] at h; linarith
      have hmono_int : (∫ r in (0 : ℝ)..s, 2 * α * w₀ * Real.exp (2 * α * r)) ≤
          ∫ r in (0 : ℝ)..s, Real.exp (α * r) * (v r + α * w r) := by
        refine intervalIntegral.integral_mono_on hs.1
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable _ _)
          hΦ_int fun r hr ↦ ?_
        have h1 := mul_le_mul_of_nonneg_left (hexp_ge r ⟨hr.1, lt_of_le_of_lt hr.2 hs.2⟩)
          (Real.exp_nonneg (2 * α * r))
        have hexp_id : Real.exp (2 * α * r) * (Real.exp (-α * r) * (v r + α * w r)) =
            Real.exp (α * r) * (v r + α * w r) := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [hexp_id] at h1
        linarith [show 2 * α * w₀ * Real.exp (2 * α * r) =
          Real.exp (2 * α * r) * (2 * α * w₀) by ring]
      have hΦs : w₀ * Real.exp (2 * α * s) ≤ Real.exp (α * s) * w s := by
        dsimp [Φ] at hftc1; linarith
      have hexp_split : w₀ * Real.exp (2 * α * s) =
          Real.exp (α * s) * (w₀ * Real.exp (α * s)) := by
        have : 2 * α * s = α * s + α * s := by ring
        rw [this, Real.exp_add]; ring
      rw [hexp_split] at hΦs
      exact le_of_mul_le_mul_left hΦs (Real.exp_pos _)
  have hIci_mem : Ici (0 : ℝ) ∈ 𝓝[<] T_end :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun _ h ↦ h.1.le
  refine ⟨?_, ?_⟩
  · have hlim1 : Tendsto (fun s ↦ w₀ * Real.exp (c * N * s)) (𝓝[<] T_end)
        (𝓝 (w₀ * Real.exp (c * N * T_end))) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
        w₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto w (𝓝[<] T_end) (𝓝 (w T_end)) :=
      (hw_cont T_end hT_pos.le).mono_left (nhdsWithin_le_iff.mpr hIci_mem)
    refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
    filter_upwards [Ioo_mem_nhdsLT hT_pos] with s hs
    exact hw_ge s ⟨hs.1.le, hs.2⟩
  · have hlim2 : Tendsto v (𝓝[<] T_end) (𝓝 (v T_end)) :=
      (hv_cont T_end hT_pos.le).mono_left (nhdsWithin_le_iff.mpr hIci_mem)
    refine ge_of_tendsto hlim2 ?_
    filter_upwards [Ioo_mem_nhdsLT hT_pos] with s hs
    exact hv_ge s ⟨hs.1.le, hs.2⟩

/-- **Lemma 2.1 (`a.e.` version on `[0, T₀)`)**: if `w` solves the integral form of the
second-order differential inequality `g(t) + M^2(t) w(t) - b(t)|w(t)|^p ≥ 0` on `[0, T₀)` with
initial data above the threshold, then on `[0, T₀)` we have `w(t) ≥ w₀ e^{cNt}`,
`(1 - θ) b(t) w(t)^{p-1} - M^2(t) > N^2`, and `v(t) ≥ w₁`. -/
theorem ode_positivity_comparison_ae_Ico {T₀ c θ p N w₀ w₁ : ℝ}
    {Msq b g w : ℝ → ℝ}
    (hc : 0 < c) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 1 < p) (hN : 0 ≤ N)
    (hM_cont : ContinuousOn Msq (Ico 0 T₀))
    (hM_nonneg : ∀ t ∈ Ico 0 T₀, 0 ≤ N ^ 2 + Msq t)
    (hb_cont : ContinuousOn b (Ico 0 T₀))
    (hb_pos : ∀ t ∈ Ico 0 T₀, 0 < b t)
    (hw₀ : 0 < w₀) (hw₁ : c * N * w₀ ≤ w₁)
    (hthresh : ∀ t ∈ Ico 0 T₀,
      Real.exp (-c * N * t) * ((N ^ 2 + Msq t) / ((1 - θ) * b t)) ^ (1 / (p - 1)) < w₀)
    (hg_int : ∀ T ≥ 0, IntervalIntegrable g volume 0 T)
    (hw_eq : ∀ t ≥ 0, w t = w₀ + w₁ * t + c ^ 2 * ∫ s in (0 : ℝ)..t, (t - s) * g s)
    (hg_ode : ∀ᵐ t ∂(volume.restrict (Ioo 0 T₀)),
      0 ≤ g t + Msq t * w t - b t * |w t| ^ p) :
    ∀ t ∈ Ico 0 T₀,
      w₀ * Real.exp (c * N * t) ≤ w t ∧
      N ^ 2 < (1 - θ) * b t * w t ^ (p - 1) - Msq t ∧
      w₁ ≤ w₁ + c ^ 2 * ∫ s in (0 : ℝ)..t, g s := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let P : ℝ → Prop := fun r ↦ 0 < w r ∧ N ^ 2 < (1 - θ) * b r * w r ^ (p - 1) - Msq r
  have hw_cont : ContinuousOn w (Ici 0) := fun u hu ↦
    (hasDerivWithinAt_double_integral hg_int hw_eq hu).continuousWithinAt
  have hP0 : (0 : ℝ) ∈ Ico 0 T₀ → P 0 := by
    intro hT0
    have hw0 : w 0 = w₀ := by simp [hw_eq 0 le_rfl]
    refine ⟨hw0 ▸ hw₀, ?_⟩
    have h0 := hthresh 0 hT0
    simp only [mul_zero, Real.exp_zero, one_mul] at h0
    set A := (N ^ 2 + Msq 0) / ((1 - θ) * b 0)
    have hA_nonneg : 0 ≤ A := div_nonneg (hM_nonneg 0 hT0) (mul_nonneg h1θ.le (hb_pos 0 hT0).le)
    have hpow : (A ^ (1 / (p - 1))) ^ (p - 1) < w₀ ^ (p - 1) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg hA_nonneg _) h0 hp1
    rw [← Real.rpow_mul hA_nonneg, one_div_mul_cancel hp1.ne', Real.rpow_one] at hpow
    have hmul := (div_lt_iff₀ (mul_pos h1θ (hb_pos 0 hT0))).mp hpow
    rw [hw0]; linarith
  have hP_all : ∀ t ∈ Ico 0 T₀, P t := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁, hnP₁⟩ := hnot
    have hT0_pos : 0 < T₀ := lt_of_le_of_lt ht₁.1 ht₁.2
    let E : Set ℝ := {r ∈ Ico 0 T₀ | ¬ P r}
    have hE_ne : E.Nonempty := ⟨t₁, ht₁, hnP₁⟩
    have hE_bdd : BddBelow E := ⟨0, fun r hr ↦ hr.1.1⟩
    set tStar := sInf E
    have htStar_nonneg : 0 ≤ tStar := le_csInf hE_ne fun r hr ↦ hr.1.1
    have htStar_lt : tStar < T₀ := lt_of_le_of_lt (csInf_le hE_bdd ⟨ht₁, hnP₁⟩) ht₁.2
    have hP_before : ∀ s ∈ Ico 0 tStar, P s := by
      intro s hs; by_contra hns
      exact not_lt_of_ge (csInf_le hE_bdd ⟨⟨hs.1, lt_trans hs.2 htStar_lt⟩, hns⟩) hs.2
    have hnP_star : ¬ P tStar := by
      intro hPt
      have h_open : ∀ᶠ r in 𝓝[Ico 0 T₀] tStar, P r := by
        have hw_nhds : ∀ᶠ r in 𝓝[Ico 0 T₀] tStar, 0 < w r :=
          continuousWithinAt_const.eventually_lt
            ((hw_cont tStar htStar_nonneg).mono Ico_subset_Ici_self) hPt.1
        have hLHS_cont : ContinuousWithinAt
            (fun r ↦ (1 - θ) * b r * w r ^ (p - 1) - Msq r) (Ico 0 T₀) tStar := by
          refine (((continuousWithinAt_const.mul (hb_cont tStar ⟨htStar_nonneg, htStar_lt⟩)).mul
            ?_).sub (hM_cont tStar ⟨htStar_nonneg, htStar_lt⟩))
          exact (Real.continuousAt_rpow_const _ _ (Or.inl hPt.1.ne')).comp_continuousWithinAt
            ((hw_cont tStar htStar_nonneg).mono Ico_subset_Ici_self)
        exact hw_nhds.and (continuousWithinAt_const.eventually_lt hLHS_cont hPt.2)
      have h_mem_nhds : Ico 0 T₀ ∈ 𝓝[Ici 0] tStar :=
        inter_mem (self_mem_nhdsWithin (s := Ici (0 : ℝ)))
          (nhdsWithin_le_nhds (Iio_mem_nhds htStar_lt))
      have h_open_Ici : {r | P r} ∈ 𝓝[Ici 0] tStar := nhdsWithin_le_iff.mpr h_mem_nhds h_open
      rw [Metric.mem_nhdsWithin_iff] at h_open_Ici
      obtain ⟨δ, hδ, hδP⟩ := h_open_Ici
      have hlb : ∀ r ∈ E, tStar + δ / 2 ≤ r := by
        intro r hr; by_contra hlt; push Not at hlt
        have hr_ge : tStar ≤ r := csInf_le hE_bdd hr
        exact hr.2 (hδP ⟨by rw [Metric.mem_ball, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr hr_ge)]; linarith, hr.1.1⟩)
      linarith [le_csInf hE_ne hlb]
    have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_nonneg fun h0 ↦
      hnP_star (h0 ▸ hP0 ⟨le_rfl, hT0_pos⟩)
    have hw_star := (positivity_implies_exp_and_deriv_ge hc hθ0 hp hN hb_pos hw₀ hw₁
      hg_int hw_eq hg_ode htStar_pos htStar_lt.le hP_before).1
    have hw_star_pos : 0 < w tStar := lt_of_lt_of_le (mul_pos hw₀ (Real.exp_pos _)) hw_star
    apply hnP_star
    refine ⟨hw_star_pos, ?_⟩
    have hthr := hthresh tStar ⟨htStar_nonneg, htStar_lt⟩
    have hthr' : ((N ^ 2 + Msq tStar) / ((1 - θ) * b tStar)) ^ (1 / (p - 1)) <
        w₀ * Real.exp (c * N * tStar) := by
      have h1 := mul_lt_mul_of_pos_right hthr (Real.exp_pos (c * N * tStar))
      rwa [mul_right_comm, ← Real.exp_add,
        show -c * N * tStar + c * N * tStar = 0 by ring, Real.exp_zero, one_mul] at h1
    have hlt_w : ((N ^ 2 + Msq tStar) / ((1 - θ) * b tStar)) ^ (1 / (p - 1)) < w tStar :=
      lt_of_lt_of_le hthr' hw_star
    set A := (N ^ 2 + Msq tStar) / ((1 - θ) * b tStar)
    have hA_nonneg : 0 ≤ A := div_nonneg (hM_nonneg tStar ⟨htStar_nonneg, htStar_lt⟩)
      (mul_nonneg h1θ.le (hb_pos tStar ⟨htStar_nonneg, htStar_lt⟩).le)
    have hpow : (A ^ (1 / (p - 1))) ^ (p - 1) < w tStar ^ (p - 1) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg hA_nonneg _) hlt_w hp1
    rw [← Real.rpow_mul hA_nonneg, one_div_mul_cancel hp1.ne', Real.rpow_one] at hpow
    have hmul := (div_lt_iff₀ (mul_pos h1θ (hb_pos tStar ⟨htStar_nonneg, htStar_lt⟩))).mp hpow
    linarith
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hw0 : w 0 = w₀ := by simp [hw_eq 0 le_rfl]
    refine ⟨by simp [hw0], ?_, by simp⟩
    have h2 := (hP0 ht).2; rw [hw0] at h2 ⊢; exact h2
  · obtain ⟨h1, h3⟩ := positivity_implies_exp_and_deriv_ge hc hθ0 hp hN hb_pos hw₀ hw₁
      hg_int hw_eq hg_ode ht_pos ht.2.le (fun r hr ↦ hP_all r ⟨hr.1, lt_trans hr.2 ht.2⟩)
    exact ⟨h1, (hP_all t ht).2, h3⟩

/-- **Lemma 2.1 (`a.e.` version on `[0, ∞)`)**: global integral form of the second-order
differential inequality comparison on `[0, ∞)`. -/
theorem ode_positivity_comparison_ae {c θ p N w₀ w₁ : ℝ}
    {Msq b g w : ℝ → ℝ}
    (hc : 0 < c) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 1 < p) (hN : 0 ≤ N)
    (hM_cont : ContinuousOn Msq (Ici 0))
    (hM_nonneg : ∀ t ≥ 0, 0 ≤ N ^ 2 + Msq t)
    (hb_cont : ContinuousOn b (Ici 0))
    (hb_pos : ∀ t ≥ 0, 0 < b t)
    (hw₀ : 0 < w₀) (hw₁ : c * N * w₀ ≤ w₁)
    (hthresh : ∀ t ≥ 0,
      Real.exp (-c * N * t) * ((N ^ 2 + Msq t) / ((1 - θ) * b t)) ^ (1 / (p - 1)) < w₀)
    (hg_int : ∀ T ≥ 0, IntervalIntegrable g volume 0 T)
    (hw_eq : ∀ t ≥ 0, w t = w₀ + w₁ * t + c ^ 2 * ∫ s in (0 : ℝ)..t, (t - s) * g s)
    (hg_ode : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ g t + Msq t * w t - b t * |w t| ^ p) :
    ∀ t ≥ 0,
      w₀ * Real.exp (c * N * t) ≤ w t ∧
      N ^ 2 < (1 - θ) * b t * w t ^ (p - 1) - Msq t ∧
      w₁ ≤ w₁ + c ^ 2 * ∫ s in (0 : ℝ)..t, g s := by
  intro t ht
  exact ode_positivity_comparison_ae_Ico (T₀ := t + 1) hc hθ0 hθ1 hp hN
    (hM_cont.mono Ico_subset_Ici_self) (fun s hs ↦ hM_nonneg s hs.1)
    (hb_cont.mono Ico_subset_Ici_self) (fun s hs ↦ hb_pos s hs.1)
    hw₀ hw₁ (fun s hs ↦ hthresh s hs.1) hg_int hw_eq
    (ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hg_ode)
    t ⟨ht, by linarith⟩

/-- **Lemma 2.1 (`C²` classical version for `0 < T₀ ≤ ∞`)**: for `T₀ : WithTop ℝ` with
`0 < T₀`, if `w ∈ C²([0, T₀))` satisfies `c⁻² w''(t) + M^2(t) w(t) - b(t)|w(t)|^p ≥ 0` on
`[0, T₀)` with initial data `(w₀, w₁)` above the threshold, then for all `t ∈ [0, T₀)`:
(1) `w(t) ≥ w₀ e^{cNt}`,
(2) `(1 - θ) b(t) w(t)^{p-1} - M^2(t) > N^2`,
(3) `c⁻² w''(t) - N^2 w(t) - θ b(t) w(t)^p ≥ 0`, and
(4) `w'(t) ≥ w₁`. -/
theorem ode_positivity_comparison {T₀ : WithTop ℝ} {c θ p N w₀ w₁ : ℝ}
    {Msq b w : ℝ → ℝ}
    (hT₀ : (0 : WithTop ℝ) < T₀)
    (hc : 0 < c) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 1 < p) (hN : 0 ≤ N)
    (hM_cont : ContinuousOn Msq {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T₀})
    (hM_nonneg : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T₀ → 0 ≤ N ^ 2 + Msq t)
    (hb_cont : ContinuousOn b {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T₀})
    (hb_pos : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T₀ → 0 < b t)
    (hw₁ : c * N * w₀ ≤ w₁)
    (hthresh : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T₀ →
      Real.exp (-c * N * t) * ((N ^ 2 + Msq t) / ((1 - θ) * b t)) ^ (1 / (p - 1)) < w₀)
    (hw_c2 : ContDiffOn ℝ 2 w {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T₀})
    (hw_init0 : w 0 = w₀)
    (hw_init1 : derivWithin w {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T₀} 0 = w₁)
    (hw_ode : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T₀ →
      0 ≤ c⁻¹ ^ 2 * derivWithin
          (derivWithin w {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T₀})
          {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T₀} t +
        Msq t * w t - b t * |w t| ^ p) :
    ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T₀ →
      w₀ * Real.exp (c * N * t) ≤ w t ∧
      N ^ 2 < (1 - θ) * b t * w t ^ (p - 1) - Msq t ∧
      0 ≤ c⁻¹ ^ 2 * derivWithin
          (derivWithin w {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T₀})
          {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T₀} t -
        N ^ 2 * w t - θ * b t * w t ^ p ∧
      w₁ ≤ derivWithin w {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T₀} t := by
  have hw₀ : 0 < w₀ := lt_of_le_of_lt (Real.rpow_nonneg (div_nonneg (hM_nonneg 0 le_rfl hT₀)
    (mul_nonneg (sub_nonneg.mpr hθ1.le) (hb_pos 0 le_rfl hT₀).le)) _)
    (by simpa using hthresh 0 le_rfl hT₀)
  let J : Set ℝ := {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T₀}
  have hU : UniqueDiffOn ℝ J := by
    cases T₀ with
    | top =>
      rw [show J = Ici (0 : ℝ) by ext s; simp [J, WithTop.coe_lt_top]]; exact uniqueDiffOn_Ici 0
    | coe T =>
      rw [show J = Ico (0 : ℝ) T by ext s; simp [J, WithTop.coe_lt_coe]]; exact uniqueDiffOn_Ico 0 T
  have h1 := (contDiffOn_succ_iff_derivWithin (n := (1 : ℕ)) hU).mp hw_c2
  have h2 := (contDiffOn_succ_iff_derivWithin (n := (0 : ℕ)) hU).mp h1.2.2
  have hw_cont2 : ContinuousOn (derivWithin (derivWithin w J) J) J := h2.2.2.continuousOn
  intro t ht0 htT₀
  obtain ⟨T_end, hT_end_gt, hIcc_sub⟩ : ∃ T_end : ℝ, t < T_end ∧ Icc (0 : ℝ) T_end ⊆ J := by
    cases T₀ with
    | top => exact ⟨t + 1, by linarith, fun s hs ↦ ⟨hs.1, WithTop.coe_lt_top s⟩⟩
    | coe T =>
      have htT : t < T := WithTop.coe_lt_coe.mp htT₀
      exact ⟨(t + T) / 2, by linarith,
        fun s hs ↦ ⟨hs.1, WithTop.coe_lt_coe.mpr (by linarith [hs.2])⟩⟩
  have hT_end_pos : 0 < T_end := lt_of_le_of_lt ht0 hT_end_gt
  let g : ℝ → ℝ := fun s ↦ if s ≤ T_end then c⁻¹ ^ 2 * derivWithin (derivWithin w J) J s else 0
  have hg_int_Icc : IntervalIntegrable g volume 0 T_end :=
    ((hw_cont2.mono hIcc_sub).const_mul (c⁻¹ ^ 2)).congr
      (fun s hs ↦ by simp only [g, hs.2, ↓reduceIte]) |>.intervalIntegrable_of_Icc hT_end_pos.le
  have hg_int : ∀ T ≥ 0, IntervalIntegrable g volume 0 T := by
    intro T hT
    rcases le_total T T_end with hle | hge
    · exact hg_int_Icc.mono_set (by
        rw [uIcc_of_le hT, uIcc_of_le hT_end_pos.le]; exact Icc_subset_Icc_right hle)
    · refine hg_int_Icc.trans ((intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_)
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [uIoc_of_le hge] at hs; simp [g, not_le.mpr hs.1]
  have hJ_nhds : ∀ r ∈ Ioo (0 : ℝ) T_end, J ∈ 𝓝 r := fun r hr ↦
    mem_of_superset (Ioo_mem_nhds hr.1 hr.2) fun q hq ↦ hIcc_sub (Ioo_subset_Icc_self hq)
  have hv_eq : ∀ s ∈ Icc (0 : ℝ) T_end,
      derivWithin w J s = w₁ + c ^ 2 * ∫ r in (0 : ℝ)..s, g r := by
    intro s hs
    have hsub : Icc (0 : ℝ) s ⊆ J := (Icc_subset_Icc_right hs.2).trans hIcc_sub
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (h1.2.2.continuousOn.mono hsub)
      (fun r hr ↦ (h2.1 r (hsub (Ioo_subset_Icc_self hr))).hasDerivWithinAt.hasDerivAt
        (hJ_nhds r ⟨hr.1, hr.2.trans_le hs.2⟩))
      ((hw_cont2.mono (by rwa [uIcc_of_le hs.1])).intervalIntegrable)
    have hmul :
        c ^ 2 * ∫ r in (0 : ℝ)..s, g r = ∫ r in (0 : ℝ)..s, derivWithin (derivWithin w J) J r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hs.1] at hr; simp only [g, hr.2.trans hs.2, ↓reduceIte]; field_simp [hc.ne']
    linarith [hw_init1]
  let w_ext : ℝ → ℝ := fun s ↦ w₀ + w₁ * s + c ^ 2 * ∫ r in (0 : ℝ)..s, (s - r) * g r
  have hw_eq_ext : ∀ s ∈ Icc (0 : ℝ) T_end, w s = w_ext s := by
    intro s hs
    have hsub : Icc (0 : ℝ) s ⊆ J := (Icc_subset_Icc_right hs.2).trans hIcc_sub
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hw_c2.continuousOn.mono hsub)
      (fun r hr ↦ (h1.1 r (hsub (Ioo_subset_Icc_self hr))).hasDerivWithinAt.hasDerivAt
        (hJ_nhds r ⟨hr.1, hr.2.trans_le hs.2⟩))
      ((h1.2.2.continuousOn.mono (by rwa [uIcc_of_le hs.1])).intervalIntegrable)
    have h_prim_int : IntervalIntegrable (fun u ↦ c ^ 2 * ∫ r in (0 : ℝ)..u, g r) volume 0 s :=
      ((continuousOn_primitive_nonneg hg_int).mono Icc_subset_Ici_self |>.const_mul
        (c ^ 2)).intervalIntegrable_of_Icc hs.1
    have h_int_v : ∫ r in (0 : ℝ)..s, derivWithin w J r =
        w₁ * s + c ^ 2 * ∫ u in (0 : ℝ)..s, ∫ r in (0 : ℝ)..u, g r := by
      have hcongr : ∫ r in (0 : ℝ)..s, derivWithin w J r =
          ∫ r in (0 : ℝ)..s, (w₁ + c ^ 2 * ∫ q in (0 : ℝ)..r, g q) :=
        intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le hs.1] at hr; exact hv_eq r ⟨hr.1, hr.2.trans hs.2⟩
      rw [hcongr,
        intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 s) h_prim_int,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul]
      ring
    dsimp [w_ext]; rw [← double_integral_eq_sub_mul hg_int hs.1]; linarith [hw_init0]
  have hIco_sub : Ico (0 : ℝ) T_end ⊆ J := Ico_subset_Icc_self.trans hIcc_sub
  have hode_ext : ∀ᵐ s ∂(volume.restrict (Ioo 0 T_end)),
      0 ≤ g s + Msq s * w_ext s - b s * |w_ext s| ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_Icc : s ∈ Icc (0 : ℝ) T_end := Ioo_subset_Icc_self hs
    rw [← hw_eq_ext s hs_Icc]
    simpa [g, hs_Icc.2] using hw_ode s (hIcc_sub hs_Icc).1 (hIcc_sub hs_Icc).2
  obtain ⟨h1_ext, h2_ext, h4_ext⟩ := ode_positivity_comparison_ae_Ico (T₀ := T_end) hc hθ0 hθ1 hp hN
    (hM_cont.mono hIco_sub) (fun s hs ↦ hM_nonneg s (hIco_sub hs).1 (hIco_sub hs).2)
    (hb_cont.mono hIco_sub) (fun s hs ↦ hb_pos s (hIco_sub hs).1 (hIco_sub hs).2)
    hw₀ hw₁ (fun s hs ↦ hthresh s (hIco_sub hs).1 (hIco_sub hs).2) hg_int (fun _ _ ↦ rfl)
    hode_ext t ⟨ht0, hT_end_gt⟩
  have ht_Icc : t ∈ Icc (0 : ℝ) T_end := ⟨ht0, hT_end_gt.le⟩
  have hw_eq_t : w t = w_ext t := hw_eq_ext t ht_Icc
  dsimp [w_ext] at hw_eq_t; rw [← hw_eq_t] at h1_ext h2_ext
  have hw_pos : 0 < w t := lt_of_lt_of_le (mul_pos hw₀ (Real.exp_pos _)) h1_ext
  have hp_eq : w t ^ p = w t ^ (p - 1) * w t := by
    rw [← Real.rpow_add_one hw_pos.ne', sub_add_cancel]
  have h_ode := hw_ode t ht0 htT₀
  rw [abs_of_pos hw_pos, hp_eq] at h_ode
  have h_ineq := mul_le_mul_of_nonneg_right h2_ext.le hw_pos.le
  exact ⟨h1_ext, h2_ext, by rw [hp_eq]; linarith, by rw [hv_eq t ht_Icc]; exact h4_ext⟩

/-- **Lemma 2.1 (`C²` classical version on finite `[0, T₀)`)**: specialization of
`ode_positivity_comparison` to finite `T₀ : ℝ` with `0 < T₀`. -/
theorem ode_positivity_comparison_Ico {T₀ c θ p N w₀ w₁ : ℝ} {Msq b w : ℝ → ℝ}
    (hT₀ : 0 < T₀) (hc : 0 < c) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 1 < p) (hN : 0 ≤ N)
    (hM_cont : ContinuousOn Msq (Ico 0 T₀)) (hM_nonneg : ∀ t ∈ Ico 0 T₀, 0 ≤ N ^ 2 + Msq t)
    (hb_cont : ContinuousOn b (Ico 0 T₀)) (hb_pos : ∀ t ∈ Ico 0 T₀, 0 < b t)
    (hw₁ : c * N * w₀ ≤ w₁)
    (hthresh : ∀ t ∈ Ico 0 T₀,
      Real.exp (-c * N * t) * ((N ^ 2 + Msq t) / ((1 - θ) * b t)) ^ (1 / (p - 1)) < w₀)
    (hw_c2 : ContDiffOn ℝ 2 w (Ico 0 T₀))
    (hw_init0 : w 0 = w₀) (hw_init1 : derivWithin w (Ico 0 T₀) 0 = w₁)
    (hw_ode : ∀ t ∈ Ico 0 T₀,
      0 ≤ c⁻¹ ^ 2 * derivWithin (derivWithin w (Ico 0 T₀)) (Ico 0 T₀) t +
        Msq t * w t - b t * |w t| ^ p) :
    ∀ t ∈ Ico 0 T₀,
      w₀ * Real.exp (c * N * t) ≤ w t ∧ N ^ 2 < (1 - θ) * b t * w t ^ (p - 1) - Msq t ∧
      0 ≤ c⁻¹ ^ 2 * derivWithin (derivWithin w (Ico 0 T₀)) (Ico 0 T₀) t -
        N ^ 2 * w t - θ * b t * w t ^ p ∧ w₁ ≤ derivWithin w (Ico 0 T₀) t := by
  have hJ : {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < (T₀ : WithTop ℝ)} = Ico (0 : ℝ) T₀ := by
    ext t; simp [WithTop.coe_lt_coe]
  intro t ht
  have hres := ode_positivity_comparison (T₀ := (T₀ : WithTop ℝ)) (WithTop.coe_pos.mpr hT₀)
    hc hθ0 hθ1 hp hN (by rwa [hJ]) (fun s hs0 hsT ↦ hM_nonneg s ⟨hs0, WithTop.coe_lt_coe.mp hsT⟩)
    (by rwa [hJ]) (fun s hs0 hsT ↦ hb_pos s ⟨hs0, WithTop.coe_lt_coe.mp hsT⟩) hw₁
    (fun s hs0 hsT ↦ hthresh s ⟨hs0, WithTop.coe_lt_coe.mp hsT⟩) (by rwa [hJ]) hw_init0
    (by rwa [hJ]) (fun s hs0 hsT ↦ by
      have h := hw_ode s ⟨hs0, WithTop.coe_lt_coe.mp hsT⟩; rwa [hJ])
    t ht.1 (WithTop.coe_lt_coe.mpr ht.2)
  rwa [hJ] at hres

private lemma ae_eq_affine_of_integral_deriv_deriv_mul_eq_zero {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 T))
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Ioo 0 T →
      ∫ t, deriv (deriv η) t * f t = 0) :
    ∃ A B : ℝ, f =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ A + B * t := by
  let β : ContDiffBump (T / 2) := ⟨T / 8, T / 4, by linarith, by linarith⟩
  let ρ : ℝ → ℝ := β.normed volume
  have hρ : ContDiff ℝ ∞ ρ := β.contDiff_normed
  have hρc : HasCompactSupport ρ := β.hasCompactSupport_normed
  have hρs : tsupport ρ ⊆ Ioo 0 T := by
    rw [β.tsupport_normed_eq, Real.closedBall_eq_Icc]
    have hrOut : β.rOut = T / 4 := rfl
    rw [hrOut]; exact Icc_subset_Ioo (by linarith) (by linarith)
  have hρint : ∫ x, ρ x = 1 := β.integral_normed
  let C : ℝ := ∫ t, deriv ρ t * f t
  have hint_test : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ Ioo 0 T →
      Integrable fun t ↦ deriv g t * f t := by
    intro g hg hgs
    have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg'.continuous.continuousOn (s := Icc 0 T))
    have hint_on : IntegrableOn (fun t ↦ deriv g t * f t) (Ioo 0 T) := by
      refine hf.bdd_mul (c := M) hg'.continuous.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hM t (Ioo_subset_Icc_self ht)
    refine (integrableOn_iff_integrable_of_support_subset (s := Ioo 0 T) ?_).mp hint_on
    intro t ht; by_contra hnot
    have hd0 : deriv g t = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (tsupport_deriv_subset.trans hgs hm)
    simp [hd0] at ht
  have h_first : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo 0 T →
      ∫ t, deriv ψ t • (f t + C * t) = 0 := by
    intro ψ hψ hψs
    have hψc : HasCompactSupport ψ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self)
    let φ : ℝ → ℝ := fun t ↦ ψ t - (∫ s, ψ s) * ρ t
    have hφ : ContDiff ℝ ∞ φ := hψ.sub (contDiff_const.mul hρ)
    have hφs : tsupport φ ⊆ Ioo 0 T :=
      (tsupport_sub _ _).trans (union_subset hψs (tsupport_mul_subset_right.trans hρs))
    have hφint : ∫ t, φ t = 0 := by
      dsimp [φ]
      rw [integral_sub (hψ.continuous.integrable_of_hasCompactSupport hψc)
        ((hρ.continuous.integrable_of_hasCompactSupport hρc).const_mul _),
        MeasureTheory.integral_const_mul, hρint, mul_one, sub_self]
    obtain ⟨η, hη, hηs, hηd⟩ := hφ.exists_contDiff_deriv_eq_of_integral_eq_zero hφs hφint
    have hηdd : deriv (deriv η) = fun t ↦ deriv ψ t - (∫ s, ψ s) * deriv ρ t := by
      rw [hηd]; ext t
      exact (((hψ.differentiable (by simp) t).hasDerivAt).sub
        (((hρ.differentiable (by simp) t).hasDerivAt).const_mul _)).deriv
    have h0 := h η hη hηs
    rw [hηdd] at h0
    have hsplit : (∫ t, (deriv ψ t - (∫ s, ψ s) * deriv ρ t) * f t) =
        (∫ t, deriv ψ t * f t) - (∫ s, ψ s) * C := by
      have hsub : (fun t ↦ (deriv ψ t - (∫ s, ψ s) * deriv ρ t) * f t) =
          fun t ↦ deriv ψ t * f t - ((∫ s, ψ s) * deriv ρ t) * f t := by ext t; ring
      rw [hsub, integral_sub (hint_test ψ hψ hψs)
        (by simpa [mul_assoc] using (hint_test ρ hρ hρs).const_mul (∫ s, ψ s))]
      simp_rw [mul_assoc, integral_const_mul]; rfl
    have hψ_eq : ∫ t, deriv ψ t * f t = (∫ s, ψ s) * C := by linarith
    have hψ_ibp : ∫ t, deriv ψ t * (C * t) = -(∫ s, ψ s) * C := by
      have hψ0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (hψs hm).1.ne rfl
      have hψT : ψ T = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (hψs hm).2.ne rfl
      have h1 : ∫ t, deriv ψ t * (C * t) = ∫ t in (0 : ℝ)..T, deriv ψ t * (C * t) := by
        rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc,
          setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro t ht; by_contra hne
        have hd0 : deriv ψ t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          ht (Ioo_subset_Icc_self (tsupport_deriv_subset.trans hψs hm))
        simp [hd0] at hne
      have h2 : ∫ t, ψ t = ∫ t in (0 : ℝ)..T, ψ t := by
        rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc,
          setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro t ht; by_contra hne
        exact ht (Ioo_subset_Icc_self (hψs (subset_tsupport ψ hne)))
      rw [h1, h2]
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := (0 : ℝ)) (b := T) (u := ψ) (v := fun t ↦ C * t)
        (u' := deriv ψ) (v' := fun _ ↦ C)
        (fun t _ ↦ (hψ.differentiable (by simp) t).hasDerivAt)
        (fun t _ ↦ by simpa using (hasDerivAt_id t).const_mul C)
        (((contDiff_infty_iff_deriv.mp hψ).2.continuous).intervalIntegrable 0 T)
        (continuous_const.intervalIntegrable 0 T)
      rw [hψ0, hψT] at hibp
      simp only [zero_mul, sub_self, zero_sub, intervalIntegral.integral_mul_const] at hibp
      linarith
    have hint_Ct : Integrable fun t ↦ deriv ψ t * (C * t) :=
      Continuous.integrable_of_hasCompactSupport
        (((contDiff_infty_iff_deriv.mp hψ).2.continuous).mul
          (continuous_const.mul continuous_id))
        (HasCompactSupport.intro isCompact_Icc fun t ht ↦ by
          have hd0 : deriv ψ t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
            ht (Ioo_subset_Icc_self (tsupport_deriv_subset.trans hψs hm))
          simp [hd0])
    simp only [smul_eq_mul, mul_add]
    rw [integral_add (hint_test ψ hψ hψs) hint_Ct]; linarith
  have hloc : LocallyIntegrableOn (fun t ↦ f t + C * t) (Ioo 0 T) :=
    (hf.add ((continuous_const.mul continuous_id).integrableOn_Ioc.mono_set
      Ioo_subset_Ioc_self)).locallyIntegrableOn
  obtain ⟨D, hD⟩ := hloc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero h_first
  refine ⟨D, -C, ?_⟩
  filter_upwards [hD] with t ht; linarith

private lemma ae_eq_zero_of_integral_deriv_deriv_mul_eq_zero_Ioo {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 T))
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Iio T →
      ∫ t in Ioo 0 T, deriv (deriv η) t * f t = 0) :
    f =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  obtain ⟨A, B, hAB⟩ := ae_eq_affine_of_integral_deriv_deriv_mul_eq_zero hT hf fun η hη hηs ↦ by
    have hηc : HasCompactSupport η :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport η) (hηs.trans Ioo_subset_Icc_self)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦
        ht (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hηs) hm)]]
    exact h η (hη.of_le (by simp)) hηc (fun t ht ↦ (hηs ht).2)
  have h_bdry : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Iio T →
      B * η 0 - A * deriv η 0 = 0 := by
    intro η hη hηc hηs
    have h0 := h η (hη.of_le (by simp)) hηc hηs
    have hcongr : ∫ t in Ioo 0 T, deriv (deriv η) t * f t =
        ∫ t in Ioo 0 T, deriv (deriv η) t * (A + B * t) := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [ae_imp_of_ae_restrict hAB] with t ht ht_mem; rw [ht ht_mem]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le] at h0
    have hηT : η =ᶠ[𝓝 T] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ (hηs hm).ne rfl
    have hη1 : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
    have hη2 : ContDiff ℝ ∞ (deriv (deriv η)) := (contDiff_infty_iff_deriv.mp hη1).2
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := T) (u := fun t ↦ A + B * t) (v := deriv η)
      (u' := fun _ ↦ B) (v' := deriv (deriv η))
      (fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul B).const_add A)
      (fun t _ ↦ (hη1.differentiable (by simp) t).hasDerivAt)
      (continuous_const.intervalIntegrable 0 T) (hη2.continuous.intervalIntegrable 0 T)
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := T) (u := fun _ : ℝ ↦ B) (v := η)
      (u' := fun _ ↦ (0 : ℝ)) (v' := deriv η)
      (fun t _ ↦ hasDerivAt_const t B) (fun t _ ↦ (hη.differentiable (by simp) t).hasDerivAt)
      (continuous_const.intervalIntegrable 0 T) (hη1.continuous.intervalIntegrable 0 T)
    rw [show deriv η T = 0 by rw [hηT.deriv_eq]; simp] at hibp1
    rw [hηT.eq_of_nhds] at hibp2
    simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero, sub_zero, zero_sub,
      intervalIntegral.integral_zero] at hibp1 hibp2
    have hcomm : (∫ t in (0 : ℝ)..T, deriv (deriv η) t * (A + B * t)) =
        ∫ t in (0 : ℝ)..T, (A + B * t) * deriv (deriv η) t := by congr 1 with t; ring
    rw [hcomm, hibp1, hibp2] at h0; linarith
  obtain ⟨η₁, hη₁c, _, _, hη₁_out, hη₁_in, _⟩ :=
    TauCeti.exists_contDiff_plateau (a := -(T / 2)) (b := T / 2) (δ := T / 4) (by linarith)
  have hη₁_supp : tsupport η₁ ⊆ Icc (-(T / 2)) (T / 2) := closure_minimal
    (fun t ht ↦ Ioo_subset_Icc_self (by by_contra hnot; exact ht (hη₁_out t hnot))) isClosed_Icc
  have hη₁_Iio : tsupport η₁ ⊆ Iio T := fun t ht ↦ lt_of_le_of_lt (hη₁_supp ht).2 (by linarith)
  have hη₁_comp : HasCompactSupport η₁ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport η₁) hη₁_supp
  have hη₁_ev : η₁ =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (by linarith : -(T / 4) < 0) (by linarith : (0 : ℝ) < T / 4)]
      with t ht; exact hη₁_in t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hB0 : B = 0 := by
    have h1 := h_bdry η₁ hη₁c hη₁_comp hη₁_Iio
    rw [hη₁_in 0 ⟨by linarith, by linarith⟩,
      show deriv η₁ 0 = 0 by rw [hη₁_ev.deriv_eq]; simp] at h1; linarith
  let η₂ : ℝ → ℝ := fun t ↦ t * η₁ t
  have hη₂_ev : η₂ =ᶠ[𝓝 (0 : ℝ)] id := by filter_upwards [hη₁_ev] with t ht; simp [η₂, ht]
  have hA0 : A = 0 := by
    have h2 := h_bdry η₂ (contDiff_id.mul hη₁c) hη₁_comp.mul_left
      (tsupport_mul_subset_right.trans hη₁_Iio)
    rw [show η₂ 0 = 0 by simp [η₂], show deriv η₂ 0 = 1 by rw [hη₂_ev.deriv_eq]; simp] at h2
    linarith
  filter_upwards [hAB] with t ht; simp [ht, hA0, hB0]

private lemma exists_spatial_cutoff (n : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ φ : Space n → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧
      (∀ x ∈ Metric.closedBall (0 : Space n) R, φ x = 1) ∧
      (∀ x ∈ Metric.ball (0 : Space n) R, Δ φ x = 0) := by
  have hdenom : 0 < (R + 1) ^ 2 - R ^ 2 := by nlinarith
  let φ : Space n → ℝ := fun x ↦
    1 - Real.smoothTransition ((‖x‖ ^ 2 - R ^ 2) / ((R + 1) ^ 2 - R ^ 2))
  have hnorm_sq : ContDiff ℝ ∞ (fun x : Space n ↦ ‖x‖ ^ 2) := by
    have : (fun x : Space n ↦ ‖x‖ ^ 2) = fun x : Space n ↦ inner ℝ x x := by
      ext x; exact (real_inner_self_eq_norm_sq x).symm
    rw [this]; exact ContDiff.inner (𝕜 := ℝ) contDiff_id contDiff_id
  have hφ_in : ∀ x ∈ Metric.closedBall (0 : Space n) R, φ x = 1 := by
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hle : (‖x‖ ^ 2 - R ^ 2) / ((R + 1) ^ 2 - R ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by nlinarith [norm_nonneg x])) hdenom.le
    simp [φ, Real.smoothTransition.zero_of_nonpos hle]
  have hφ_out : ∀ x ∉ Metric.closedBall (0 : Space n) (R + 1), φ x = 0 := by
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hge : 1 ≤ (‖x‖ ^ 2 - R ^ 2) / ((R + 1) ^ 2 - R ^ 2) :=
      (one_le_div hdenom).mpr (by nlinarith [norm_nonneg x])
    simp [φ, Real.smoothTransition.one_of_one_le hge]
  refine ⟨φ, contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((hnorm_sq.sub contDiff_const).div_const _)),
    HasCompactSupport.intro (isCompact_closedBall (0 : Space n) (R + 1)) hφ_out,
    fun x ↦ sub_nonneg.mpr (Real.smoothTransition.le_one _),
    fun x ↦ sub_le_self _ (Real.smoothTransition.nonneg _), hφ_in, fun x hx ↦ ?_⟩
  have hev : φ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact hφ_in y (Metric.ball_subset_closedBall hy)
  have hfd1 : fderiv ℝ φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [hev.eventuallyEq_nhds] with y hy; rw [hy.fderiv_eq]; ext v; simp
  have hfd2 : fderiv ℝ (fderiv ℝ φ) x = 0 := by rw [hfd1.fderiv_eq]; ext v w; simp
  simp only [Laplacian.laplacian, tensorIteratedFDerivTwo, bilinearIteratedFDerivTwo, hfd2]
  have hzero12 : (ContinuousLinearMap.toLinearMap₁₂
      (0 : Space n →L[ℝ] Space n →L[ℝ] ℝ)) = 0 := by ext; simp
  have hlift0 : TensorProduct.lift (0 : Space n →ₗ[ℝ] Space n →ₗ[ℝ] ℝ) = 0 := by ext; simp
  rw [hzero12, hlift0, LinearMap.zero_apply]

private lemma tendsto_integral_mul_cutoff {n : ℕ} (f : Space n → ℂ) (hf : Integrable f volume)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    Tendsto (fun m : ℕ ↦
      let φ := (exists_spatial_cutoff n (by positivity : 0 < R₀ + (m : ℝ))).choose
      ∫ x : Space n, f x * (φ x : ℂ)) atTop (𝓝 (∫ x : Space n, f x)) := by
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun x : Space n ↦ ‖f x‖) ?_ ?_ hf.norm ?_
  · refine Eventually.of_forall fun m ↦ ?_
    obtain ⟨hφ_c, _, _, _, _, _⟩ :=
      (exists_spatial_cutoff n (by positivity : 0 < R₀ + (m : ℝ))).choose_spec
    exact hf.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp hφ_c.continuous).aestronglyMeasurable
  · refine Eventually.of_forall fun m ↦ Eventually.of_forall fun x ↦ ?_
    obtain ⟨_, _, hφ_nn, hφ_le, _, _⟩ :=
      (exists_spatial_cutoff n (by positivity : 0 < R₀ + (m : ℝ))).choose_spec
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ_nn x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hφ_le x)
  · refine Eventually.of_forall fun x ↦ ?_
    obtain ⟨m₀, hm₀⟩ := exists_nat_ge (‖x‖ - R₀)
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop m₀] with m hm
    obtain ⟨_, _, _, _, hφ_in, _⟩ :=
      (exists_spatial_cutoff n (by positivity : 0 < R₀ + (m : ℝ))).choose_spec
    have hle : ‖x‖ ≤ R₀ + (m : ℝ) := by have : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
    simp [hφ_in x (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hle))]

private lemma holder_ball_mass_le {n : ℕ} (hn : 1 ≤ n) {lam p r a_t : ℝ}
    (hlam : 0 < lam) (hp : 1 < p) (hr : 0 < r) (ha : 0 < a_t)
    {u_t : Space n → ℂ} (hu_int : Integrable u_t volume)
    (hup_int : Integrable (fun x ↦ ‖u_t x‖ ^ p) volume)
    (hsupp : ∀ᵐ x : Space n, r < ‖x‖ → u_t x = 0) :
    nlkgCoeffB n lam p 1 r (fun _ ↦ a_t) 0 * |(∫ x : Space n, u_t x).re| ^ p ≤
      lam * a_t ^ (-((n : ℝ) * (p - 1) / 2)) * ∫ x : Space n, ‖u_t x‖ ^ p := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let B : Set (Space n) := Metric.closedBall (0 : Space n) r
  have hfin : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (isCompact_closedBall (0 : Space n) r).measure_lt_top⟩
  have hp0 : 0 < p := by linarith
  have hu_eq : ∫ x : Space n, u_t x = ∫ x in B, u_t x := by
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
    filter_upwards [hsupp] with x hx hxB
    exact hx (by rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxB; exact hxB)
  have hup_eq : ∫ x : Space n, ‖u_t x‖ ^ p = ∫ x in B, ‖u_t x‖ ^ p := by
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
    filter_upwards [hsupp] with x hx hxB
    simp [hx (by rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxB; exact hxB),
      Real.zero_rpow hp0.ne']
  have habs_le : |(∫ x : Space n, u_t x).re| ≤ ∫ x in B, ‖u_t x‖ := by
    rw [hu_eq]; exact (Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)
  let q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hmemLp_f : MemLp (fun x : Space n ↦ ‖u_t x‖) (ENNReal.ofReal p) (volume.restrict B) := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hu_int.norm.aestronglyMeasurable.restrict,
      ENNReal.toReal_ofReal hp0.le]
    have h_eq : (∫⁻ x in B, ‖‖u_t x‖‖ₑ ^ p) = ∫⁻ x in B, ENNReal.ofReal (‖u_t x‖ ^ p) := by
      congr 1 with x
      rw [Real.eNorm_eq_ofReal (norm_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [h_eq]; exact hup_int.integrableOn.lintegral_lt_top
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ ↦ zero_le_one)
    hmemLp_f (memLp_const (1 : ℝ))
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul] at hholder
  have hvol : (volume.restrict B).real univ = unitBallVol n * r ^ n := by
    rw [Measure.real, Measure.restrict_apply_univ]
    dsimp [B]; rw [unitBallVol_def]
    rw [Measure.real, EuclideanSpace.volume_closedBall, EuclideanSpace.volume_ball,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le]
    simp [Fintype.card_fin, mul_comm]
  rw [hvol] at hholder
  set I := ∫ x in B, ‖u_t x‖ ^ p
  set V := unitBallVol n * r ^ n
  have hI_nonneg : 0 ≤ I := setIntegral_nonneg Metric.isClosed_closedBall.measurableSet
    fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hV_pos : 0 < V := mul_pos (unitBallVol_pos n) (pow_pos hr n)
  have hpow_le : |(∫ x : Space n, u_t x).re| ^ p ≤ I * V ^ (p - 1) := by
    have h1 := Real.rpow_le_rpow (abs_nonneg _) (habs_le.trans hholder) hp0.le
    rw [Real.mul_rpow (Real.rpow_nonneg hI_nonneg _) (Real.rpow_nonneg hV_pos.le _),
      ← Real.rpow_mul hI_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul hV_pos.le] at h1
    have hq_exp : 1 / q * p = p - 1 := by
      have hinv : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
      have : 1 / q = 1 - 1 / p := by linarith
      rw [this, sub_mul, one_mul, one_div_mul_cancel hp0.ne']
    rwa [hq_exp] at h1
  have hb_eq : nlkgCoeffB n lam p 1 r (fun _ ↦ a_t) 0 =
      lam * a_t ^ (-((n : ℝ) * (p - 1) / 2)) / V ^ (p - 1) := by
    rw [nlkgCoeffB_def, charRadius_zero]; dsimp [V]
    rw [Real.mul_rpow (unitBallVol_pos n).le (pow_nonneg hr.le n),
      Real.mul_rpow ha.le (sq_nonneg r), Real.rpow_neg ha.le, div_eq_mul_inv, mul_inv, mul_inv,
      ← Real.rpow_natCast r n, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r 2]
    have hexp : (n : ℝ) * (p - 1) = (2 : ℝ) * ((n : ℝ) * (p - 1) / 2) := by ring
    rw [hexp, ← Real.rpow_mul hr.le]; ring_nf
  have hb_pos : 0 < nlkgCoeffB n lam p 1 r (fun _ ↦ a_t) 0 :=
    nlkgCoeffB_pos hlam ha (by rw [charRadius_zero]; exact hr)
  calc nlkgCoeffB n lam p 1 r (fun _ ↦ a_t) 0 * |(∫ x : Space n, u_t x).re| ^ p
      ≤ nlkgCoeffB n lam p 1 r (fun _ ↦ a_t) 0 * (I * V ^ (p - 1)) :=
        mul_le_mul_of_nonneg_left hpow_le hb_pos.le
    _ = lam * a_t ^ (-((n : ℝ) * (p - 1) / 2)) * ∫ x : Space n, ‖u_t x‖ ^ p := by
        rw [hb_eq, hup_eq]
        have hV_pow_ne : V ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hV_pos _).ne'
        field_simp [hV_pow_ne]

/-- **Spatial-mass ODE inequality**: for a global weak solution of the gauge-variant semilinear
Klein-Gordon Cauchy problem with finite speed of propagation and initial data satisfying `S < w₀`
and `c N w₀ ≤ w₁`, the spatial slice `u t` is integrable on `ℝ^n` and satisfies
`w₀ ≤ Re ∫_{ℝ^n} u(t, x) dx` for almost every `t > 0`. -/
theorem ae_spatial_mass_ge_initial {n : ℕ} (hn : 1 ≤ n)
    {c lam p r₀ θ N : ℝ} {a Msq : ℝ → ℝ}
    {u : ℝ → Space n → ℂ} {u₀ u₁ : Space n → ℂ}
    (hc : 0 < c) (hlam : 0 < lam) (hp : 1 < p) (hr₀ : 0 < r₀)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hN : 0 ≤ N)
    (ha_cont : ContinuousOn a (Ici 0)) (ha_pos : ∀ t ≥ 0, 0 < a t)
    (hM_cont : ContinuousOn Msq (Ici 0)) (hM_nonneg : ∀ t ≥ 0, 0 ≤ N ^ 2 + Msq t)
    (hu₀ : Integrable u₀ volume) (hu₁ : Integrable u₁ volume)
    (hS_bdd : BddAbove (Set.range fun t : Ioi (0 : ℝ) ↦
      Real.exp (-c * N * t.1) *
        ((N ^ 2 + Msq t.1) / ((1 - θ) * nlkgCoeffB n lam p c r₀ a t.1)) ^ (1 / (p - 1))))
    (hS_lt : initialDataThreshold n lam p c r₀ θ N a Msq < weakInitialMass0 u₀)
    (hw₁ : c * N * weakInitialMass0 u₀ ≤ weakInitialMass1 u₁)
    (hsol : IsWeakGlobalNLKGSolution c lam p a (fun t ↦ (Msq t : ℂ)) u u₀ u₁)
    (hfps : HasFinitePropagationSpeed c a r₀ u) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      Integrable (u t) volume ∧ weakInitialMass0 u₀ ≤ (∫ x : Space n, u t x).re := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hr_cont : ContinuousOn (charRadius c a r₀) (Ici 0) := by
    rw [show charRadius c a r₀ = fun t ↦ r₀ + ∫ s in (0 : ℝ)..t, c / a s from
      funext (charRadius_def c a r₀)]
    exact continuousOn_const.add (continuousOn_primitive_nonneg fun T hT ↦
      (continuousOn_const.div (ha_cont.mono Icc_subset_Ici_self)
        (fun s (hs : s ∈ Icc 0 T) ↦ (ha_pos s hs.1).ne')).intervalIntegrable_of_Icc hT)
  have hb_cont : ContinuousOn (nlkgCoeffB n lam p c r₀ a) (Ici 0) := by
    rw [show nlkgCoeffB n lam p c r₀ a = fun t ↦
      lam / (unitBallVol n ^ (p - 1) *
        (a t * charRadius c a r₀ t ^ 2) ^ ((n : ℝ) * (p - 1) / 2)) from
      funext (nlkgCoeffB_def n lam p c r₀ a)]
    intro t ht
    have har_pos : 0 < a t * charRadius c a r₀ t ^ 2 :=
      mul_pos (ha_pos t ht) (sq_pos_of_pos (charRadius_pos hc.le ha_cont ha_pos hr₀ ht))
    refine continuousWithinAt_const.div (continuousWithinAt_const.mul ?_)
      (mul_ne_zero (Real.rpow_pos_of_pos (unitBallVol_pos n) _).ne'
        (Real.rpow_pos_of_pos har_pos _).ne')
    exact ((ha_cont t ht).mul ((hr_cont t ht).pow 2)).rpow_const (Or.inl har_pos.ne')
  have hb_pos : ∀ t ≥ 0, 0 < nlkgCoeffB n lam p c r₀ a t := fun t ht ↦
    nlkgCoeffB_pos hlam (ha_pos t ht) (charRadius_pos hc.le ha_cont ha_pos hr₀ ht)
  let f_thr : ℝ → ℝ := fun t ↦ Real.exp (-c * N * t) *
    ((N ^ 2 + Msq t) / ((1 - θ) * nlkgCoeffB n lam p c r₀ a t)) ^ (1 / (p - 1))
  have hf_thr_cont : ContinuousOn f_thr (Ici 0) := by
    intro t ht
    have hden_pos : 0 < (1 - θ) * nlkgCoeffB n lam p c r₀ a t := mul_pos h1θ (hb_pos t ht)
    have hquot : ContinuousWithinAt
        (fun s ↦ (N ^ 2 + Msq s) / ((1 - θ) * nlkgCoeffB n lam p c r₀ a s)) (Ici 0) t :=
      (continuousWithinAt_const.add (hM_cont t ht)).div
        (continuousWithinAt_const.mul (hb_cont t ht)) hden_pos.ne'
    exact ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousAt.continuousWithinAt).mul
      (hquot.rpow_const (Or.inr (by positivity)))
  have hthresh : ∀ t ≥ 0, f_thr t < weakInitialMass0 u₀ :=
    threshold_lt_imp_forall_nonneg hf_thr_cont hS_bdd (by rwa [← initialDataThreshold_def])
  have hw₀_pos : 0 < weakInitialMass0 u₀ := by
    have h0 := hthresh 0 le_rfl
    dsimp [f_thr] at h0; simp only [mul_zero, Real.exp_zero, one_mul] at h0
    exact lt_of_le_of_lt (Real.rpow_nonneg (div_nonneg (hM_nonneg 0 le_rfl)
      (mul_nonneg h1θ.le (hb_pos 0 le_rfl).le)) _) h0
  let w : ℝ → ℝ := fun t ↦ (∫ x : Space n, u t x).re
  let H : ℝ → ℝ := fun t ↦ lam * a t ^ (-((n : ℝ) * (p - 1) / 2)) * ∫ x : Space n, ‖u t x‖ ^ p
  let h_nl : ℝ → Space n → ℂ := fun t x ↦
    ((-lam * a t ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u t x‖ ^ p : ℝ) : ℂ)
  have hT_bound : ∀ T : ℝ, 0 < T →
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), Integrable (u t) volume ∧ weakInitialMass0 u₀ ≤ w t := by
    intro T hT
    let R_T := charRadius c a r₀ T + 1
    have hR_T_pos : 0 < R_T :=
      by linarith [charRadius_pos hc.le ha_cont (fun s hs ↦ ha_pos s hs) hr₀ hT.le]
    let K : Set (Space n) := Metric.closedBall (0 : Space n) (R_T + 1)
    have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
    have hcomp_prod : IsCompact (Icc (0 : ℝ) T ×ˢ K) :=
      isCompact_Icc.prod (isCompact_closedBall (0 : Space n) (R_T + 1))
    have hsub_prod : Ioo (0 : ℝ) T ×ˢ K ⊆ Ici (0 : ℝ) ×ˢ univ :=
      prod_mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self) (subset_univ _)
    have h_prod_int : ∀ {f : ℝ → Space n → ℂ},
        LocallyIntegrable (Function.uncurry f) (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) →
        Integrable (Function.uncurry f) ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) :=
      fun hf ↦ by
        rw [Measure.prod_restrict]
        have h1 := (hf.integrableOn_isCompact hcomp_prod).mono_set
          (prod_mono Ioo_subset_Icc_self subset_rfl)
        rwa [IntegrableOn, Measure.restrict_restrict_of_subset hsub_prod] at h1
    have hu_int_prod := h_prod_int hsol.1
    have hh_int_prod := h_prod_int hsol.2.1
    have hfps_T : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x : Space n,
        charRadius c a r₀ t < ‖x‖ → u t x = 0 :=
      ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hfps
    have h_ae_slice : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        Integrable (u t) volume ∧ Integrable (h_nl t) volume ∧
        Integrable (fun x : Space n ↦ ‖u t x‖ ^ p) volume ∧
        (∫ x : Space n, u t x = ∫ x in K, u t x) ∧
        (∫ x : Space n, h_nl t x = ∫ x in K, h_nl t x) ∧ ((∫ x : Space n, h_nl t x).re = -H t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hu_int_prod.prod_right_ae,
        hh_int_prod.prod_right_ae, hfps_T] with t ht hu_K hh_K hsupp_t
      have hr_le : charRadius c a r₀ t ≤ R_T + 1 := by
        have hmono := charRadius_mono hc.le ha_cont ha_pos r₀ ht.1.le hT.le ht.2.le
        dsimp [R_T]; linarith
      have hu_compl : ∀ᵐ x : Space n, x ∉ K → u t x = 0 := by
        filter_upwards [hsupp_t] with x hx hxK
        exact hx (lt_of_le_of_lt hr_le (by
          rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxK; exact hxK))
      have hh_compl : ∀ᵐ x : Space n, x ∉ K → h_nl t x = 0 := by
        filter_upwards [hu_compl] with x hx hxK
        simp [h_nl, hx hxK, Real.zero_rpow (by linarith : p ≠ 0)]
      have hu_full : Integrable (u t) volume :=
        (IntegrableOn.integrable_indicator hu_K hK_meas).congr (by
          filter_upwards [hu_compl] with x hx; by_cases hxK : x ∈ K <;> simp [hxK, hx])
      have hh_full : Integrable (h_nl t) volume :=
        (IntegrableOn.integrable_indicator hh_K hK_meas).congr (by
          filter_upwards [hh_compl] with x hx
          by_cases hxK : x ∈ K
          · simp [hxK, h_nl]
          · simpa [hxK] using (hx hxK).symm)
      have hup_full : Integrable (fun x : Space n ↦ ‖u t x‖ ^ p) volume := by
        have ha_ne : a t ^ (-((n : ℝ) * (p - 1) / 2)) ≠ 0 :=
          (Real.rpow_pos_of_pos (ha_pos t ht.1.le) _).ne'
        have heq : (fun x : Space n ↦ ‖u t x‖ ^ p) =
            fun x : Space n ↦ -(lam⁻¹ * (a t ^ (-((n : ℝ) * (p - 1) / 2)))⁻¹) * (h_nl t x).re := by
          ext x; simp only [h_nl, Complex.ofReal_re]; field_simp [hlam.ne', ha_ne]
        rw [heq]; exact hh_full.re.const_mul _
      have h_re_eq : (∫ x : Space n, h_nl t x).re = ∫ x : Space n, (h_nl t x).re :=
        (Complex.reCLM.integral_comp_comm hh_full).symm
      refine ⟨hu_full, hh_full, hup_full,
        (setIntegral_eq_integral_of_ae_compl_eq_zero hu_compl).symm,
        (setIntegral_eq_integral_of_ae_compl_eq_zero hh_compl).symm, ?_⟩
      rw [h_re_eq]; simp only [h_nl, H, Complex.ofReal_re, neg_mul]
      rw [integral_neg, integral_const_mul]
    have hw_int : IntegrableOn w (Ioo 0 T) := by
      refine (Complex.reCLM.integrable_comp hu_int_prod.integral_prod_left).congr ?_
      filter_upwards [h_ae_slice] with t ht; dsimp [w, Complex.reCLM]; rw [ht.2.2.2.1]
    have hH_int : IntegrableOn H (Ioo 0 T) := by
      refine (Complex.reCLM.integrable_comp hh_int_prod.integral_prod_left).neg.congr ?_
      filter_upwards [h_ae_slice] with t ht
      have := ht.2.2.2.2.2; rw [ht.2.2.2.2.1] at this
      simp only [Pi.neg_apply, Function.uncurry_apply_pair, Complex.reCLM_apply]; linarith
    let G : ℝ → ℝ := fun t ↦ if t ∈ Ioo 0 T then H t - Msq t * w t else 0
    have hG_int : ∀ T' ≥ 0, IntervalIntegrable G volume 0 T' := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hM_cont.mono Icc_subset_Ici_self)
      have hG_on : IntegrableOn G (Ioo 0 T) := by
        refine (hH_int.sub (hw_int.bdd_mul (c := M) ((hM_cont.mono
          (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioo)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              exact hM t (Ioo_subset_Icc_self ht)))).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        simp only [G, ht, ↓reduceIte]; rfl
      have hG_full : Integrable G volume :=
        (integrableOn_iff_integrable_of_support_subset (s := Ioo 0 T) fun t ht ↦ by
          by_contra hnot; dsimp [G] at ht
          exact absurd (ite_eq_right_iff.mpr fun h ↦ absurd h hnot) ht).mp hG_on
      exact fun T' _ ↦ hG_full.intervalIntegrable
    let W : ℝ → ℝ := fun t ↦
      weakInitialMass0 u₀ + weakInitialMass1 u₁ * t + c ^ 2 * ∫ s in (0 : ℝ)..t, (t - s) * G s
    have hW_cont : ContinuousOn W (Ici 0) := fun u hu ↦
      (hasDerivWithinAt_double_integral hG_int (fun _ _ ↦ rfl) hu).continuousWithinAt
    have hw_eq_W : w =ᵐ[volume.restrict (Ioo 0 T)] W := by
      have hW_int : IntegrableOn W (Ioo 0 T) :=
        ((hW_cont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioo_subset_Icc_self
      suffices hdiff : (fun t ↦ w t - W t) =ᵐ[volume.restrict (Ioo 0 T)] 0 by
        filter_upwards [hdiff] with t ht; exact sub_eq_zero.mp ht
      refine ae_eq_zero_of_integral_deriv_deriv_mul_eq_zero_Ioo hT (hw_int.sub hW_int) ?_
      intro η hη_c hη_comp hη_supp
      have hη1 : ContDiff ℝ 1 (deriv η) :=
        (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1)).mp hη_c |>.2.2
      have h_weak_re :
          c⁻¹ ^ 2 * deriv η 0 * (∫ x : Space n, u₀ x).re -
            c⁻¹ ^ 2 * η 0 * (∫ x : Space n, u₁ x).re +
            ((∫ t in Ioo 0 T, (∫ x : Space n, u t x) *
              (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv η) t : ℝ) : ℂ) + (Msq t : ℂ) * (η t : ℂ))) +
            ∫ t in Ioo 0 T, (∫ x : Space n, h_nl t x) * (η t : ℂ)).re = 0 := by
        let seq0 : ℕ → ℂ := fun m ↦
          let φ := (exists_spatial_cutoff n (by positivity : 0 < R_T + (m : ℝ))).choose
          ∫ x : Space n, u₀ x * (φ x : ℂ)
        let seq1 : ℕ → ℂ := fun m ↦
          let φ := (exists_spatial_cutoff n (by positivity : 0 < R_T + (m : ℝ))).choose
          ∫ x : Space n, u₁ x * (φ x : ℂ)
        let I_time : ℂ :=
          (∫ t in Ioo 0 T, (∫ x : Space n, u t x) *
            (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv η) t : ℝ) : ℂ) + (Msq t : ℂ) * (η t : ℂ))) +
          ∫ t in Ioo 0 T, (∫ x : Space n, h_nl t x) * (η t : ℂ)
        have h_const_seq : ∀ m : ℕ,
            c⁻¹ ^ 2 * deriv η 0 * (seq0 m).re - c⁻¹ ^ 2 * η 0 * (seq1 m).re + I_time.re = 0 := by
          intro m
          let φ := (exists_spatial_cutoff n (by positivity : 0 < R_T + (m : ℝ))).choose
          obtain ⟨hφ_c, hφ_comp, _, _, hφ_in, hφ_lap⟩ :=
            (exists_spatial_cutoff n (by positivity : 0 < R_T + (m : ℝ))).choose_spec
          let ψ : ℝ → Space n → ℝ := fun t x ↦ η t * φ x
          have hsol_m := congrArg Complex.re (hsol.2.2 ψ
            ((hη_c.comp contDiff_fst).mul ((hφ_c.of_le (by simp)).comp contDiff_snd))
            (HasCompactSupport.intro (hη_comp.prod hφ_comp) fun q hq ↦ by
              rw [mem_prod, not_and_or] at hq; dsimp [Function.uncurry, ψ, φ]
              rcases hq with hq1 | hq2 <;> simp [image_eq_zero_of_notMem_tsupport ‹_›]))
          have hd1 : ∀ x : Space n, deriv (fun t ↦ ψ t x) 0 = deriv η 0 * φ x := fun x ↦
            ((hη_c.differentiable (by norm_num) 0).hasDerivAt.mul_const (φ x)).deriv
          have hd2 : ∀ t x, deriv (deriv (fun s ↦ ψ s x)) t = deriv (deriv η) t * φ x := by
            intro t x
            rw [show (deriv fun s ↦ ψ s x) = fun s ↦ deriv η s * φ x from funext fun s ↦
              ((hη_c.differentiable (by norm_num) s).hasDerivAt.mul_const (φ x)).deriv]
            exact ((hη1.differentiable one_ne_zero t).hasDerivAt.mul_const (φ x)).deriv
          have hlap : ∀ t x, Δ (ψ t) x = η t * Δ φ x := fun t x ↦
            InnerProductSpace.laplacian_smul (η t) (hφ_c.of_le (by simp)).contDiffAt
          have ht0_1 : (((c⁻¹ ^ 2 : ℝ) : ℂ) *
              ∫ x : Space n, u₀ x * ((deriv (fun t ↦ ψ t x) 0 : ℝ) : ℂ)).re =
              c⁻¹ ^ 2 * deriv η 0 * (seq0 m).re := by
            have h1 : (∫ x : Space n, u₀ x * ((deriv (fun t ↦ ψ t x) 0 : ℝ) : ℂ)) =
                ((deriv η 0 : ℝ) : ℂ) * seq0 m := by
              simp_rw [hd1, Complex.ofReal_mul, ← mul_assoc, mul_comm _ ((deriv η 0 : ℝ) : ℂ),
                mul_assoc]; rw [integral_const_mul]
            rw [h1, Complex.re_ofReal_mul, Complex.re_ofReal_mul, mul_assoc]
          have ht0_2 : (((c⁻¹ ^ 2 : ℝ) : ℂ) * ∫ x : Space n, u₁ x * (ψ 0 x : ℂ)).re =
              c⁻¹ ^ 2 * η 0 * (seq1 m).re := by
            have h1 : (∫ x : Space n, u₁ x * (ψ 0 x : ℂ)) = (η 0 : ℂ) * seq1 m := by
              dsimp [ψ, seq1]
              simp_rw [Complex.ofReal_mul, ← mul_assoc, mul_comm _ (η 0 : ℂ), mul_assoc]
              rw [integral_const_mul]
            rw [h1, Complex.re_ofReal_mul, Complex.re_ofReal_mul, mul_assoc]
          have h_Ioi_u : (∫ t in Ioi (0 : ℝ), ∫ x : Space n,
              u t x * (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv (fun s ↦ ψ s x)) t : ℝ) : ℂ) -
                (((a t)⁻¹ ^ 2 : ℝ) : ℂ) * (Δ (ψ t) x : ℂ) + (Msq t : ℂ) * (ψ t x : ℂ))) =
              ∫ t in Ioo 0 T, (∫ x : Space n, u t x) *
                (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv η) t : ℝ) : ℂ) +
                  (Msq t : ℂ) * (η t : ℂ)) := by
            rw [← show Ioi (0 : ℝ) ∩ Ioo 0 T = Ioo 0 T from inter_eq_right.mpr Ioo_subset_Ioi_self,
              ← setIntegral_indicator measurableSet_Ioo]
            refine setIntegral_congr_ae measurableSet_Ioi ?_
            filter_upwards [ae_imp_of_ae_restrict hfps_T] with t hsupp_t ht_pos
            by_cases ht_mem : t ∈ Ioo 0 T
            · rw [indicator_of_mem ht_mem, ← integral_mul_const]
              refine integral_congr_ae ?_
              filter_upwards [hsupp_t ht_mem] with x hx
              by_cases hxr : charRadius c a r₀ t < ‖x‖
              · simp [hx hxr]
              · push Not at hxr
                have hlt_R : ‖x‖ < R_T + (m : ℝ) := by
                  have hmono := charRadius_mono hc.le ha_cont ha_pos r₀
                    ht_mem.1.le hT.le ht_mem.2.le
                  dsimp [R_T]; linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
                rw [hd2 t, hlap t]; dsimp [ψ, φ]
                rw [hφ_in x (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hlt_R.le)),
                  hφ_lap x (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hlt_R))]; simp
            · rw [indicator_of_notMem ht_mem]
              have ht_ge : T ≤ t := by by_contra hlt; push Not at hlt; exact ht_mem ⟨ht_pos, hlt⟩
              have hη_ev : η =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦
                not_lt_of_ge ht_ge (hη_supp hm)
              have hd2_0 : deriv (deriv η) t = 0 := by rw [(hη_ev.deriv).deriv_eq]; simp
              simp_rw [hd2 t, hlap t]; dsimp [ψ]; simp [hη_ev.eq_of_nhds, hd2_0]
          have h_Ioi_h : (∫ t in Ioi (0 : ℝ), ∫ x : Space n,
              ((-lam * a t ^ (-((n : ℝ) * (p - 1) / 2)) * ‖u t x‖ ^ p : ℝ) : ℂ) *
                (ψ t x : ℂ)) =
              ∫ t in Ioo 0 T, (∫ x : Space n, h_nl t x) * (η t : ℂ) := by
            rw [← show Ioi (0 : ℝ) ∩ Ioo 0 T = Ioo 0 T from inter_eq_right.mpr Ioo_subset_Ioi_self,
              ← setIntegral_indicator measurableSet_Ioo]
            refine setIntegral_congr_ae measurableSet_Ioi ?_
            filter_upwards [ae_imp_of_ae_restrict hfps_T] with t hsupp_t ht_pos
            by_cases ht_mem : t ∈ Ioo 0 T
            · rw [indicator_of_mem ht_mem, ← integral_mul_const]
              refine integral_congr_ae ?_
              filter_upwards [hsupp_t ht_mem] with x hx
              by_cases hxr : charRadius c a r₀ t < ‖x‖
              · simp [h_nl, hx hxr, Real.zero_rpow (by linarith : p ≠ 0)]
              · push Not at hxr
                have hlt_R : ‖x‖ ≤ R_T + (m : ℝ) := by
                  have hmono := charRadius_mono hc.le ha_cont ha_pos r₀
                    ht_mem.1.le hT.le ht_mem.2.le
                  dsimp [R_T]; linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
                dsimp [ψ, φ, h_nl]
                rw [hφ_in x (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hlt_R)),
                  mul_one]
            · rw [indicator_of_notMem ht_mem]
              have ht_ge : T ≤ t := by by_contra hlt; push Not at hlt; exact ht_mem ⟨ht_pos, hlt⟩
              dsimp [ψ]
              rw [image_eq_zero_of_notMem_tsupport fun hm ↦ not_lt_of_ge ht_ge (hη_supp hm)]; simp
          simp only [Complex.add_re, Complex.sub_re, Complex.zero_re] at hsol_m
          rw [ht0_1, ht0_2, congrArg Complex.re h_Ioi_u, congrArg Complex.re h_Ioi_h] at hsol_m
          dsimp only [I_time]; rw [Complex.add_re]; linarith
        have h_lim_tot : Tendsto (fun m ↦
            c⁻¹ ^ 2 * deriv η 0 * (seq0 m).re - c⁻¹ ^ 2 * η 0 * (seq1 m).re + I_time.re) atTop
            (𝓝 (c⁻¹ ^ 2 * deriv η 0 * (∫ x : Space n, u₀ x).re -
              c⁻¹ ^ 2 * η 0 * (∫ x : Space n, u₁ x).re + I_time.re)) :=
          ((tendsto_const_nhds.mul
              (Complex.continuous_re.continuousAt.tendsto.comp
                (tendsto_integral_mul_cutoff u₀ hu₀ hR_T_pos))).sub
            (tendsto_const_nhds.mul
              (Complex.continuous_re.continuousAt.tendsto.comp
                (tendsto_integral_mul_cutoff u₁ hu₁ hR_T_pos)))).add tendsto_const_nhds
        rw [tendsto_congr h_const_seq] at h_lim_tot
        exact tendsto_nhds_unique h_lim_tot tendsto_const_nhds
      have h_u_contOn : ContinuousOn (fun t : ℝ ↦
          ((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv η) t : ℝ) : ℂ) + (Msq t : ℂ) * (η t : ℂ))
          (Icc 0 T) :=
        (continuousOn_const.mul (Complex.continuous_ofReal.comp
          (hη1.continuous_deriv le_rfl)).continuousOn).add
          ((Complex.continuous_ofReal.comp_continuousOn (hM_cont.mono Icc_subset_Ici_self)).mul
            (Complex.continuous_ofReal.comp hη_c.continuous).continuousOn)
      obtain ⟨M_u, hM_u⟩ := isCompact_Icc.exists_bound_of_continuousOn h_u_contOn
      have h_int_u_able : IntegrableOn (fun t ↦ (∫ x : Space n, u t x) *
          (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv η) t : ℝ) : ℂ) +
            (Msq t : ℂ) * (η t : ℂ))) (Ioo 0 T) := by
        refine (hu_int_prod.integral_prod_left.congr ?_).mul_bdd (c := M_u)
          ((h_u_contOn.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_
        · filter_upwards [h_ae_slice] with t ht; exact ht.2.2.2.1.symm
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact hM_u t (Ioo_subset_Icc_self ht)
      obtain ⟨M_η, hM_η⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((Complex.continuous_ofReal.comp hη_c.continuous).continuousOn (s := Icc 0 T))
      have h_int_h_able :
          IntegrableOn (fun t ↦ (∫ x : Space n, h_nl t x) * (η t : ℂ)) (Ioo 0 T) := by
        refine (hh_int_prod.integral_prod_left.congr ?_).mul_bdd (c := M_η)
          (Complex.continuous_ofReal.comp hη_c.continuous).aestronglyMeasurable ?_
        · filter_upwards [h_ae_slice] with t ht; exact ht.2.2.2.2.1.symm
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact hM_η t (Ioo_subset_Icc_self ht)
      have hu_re : (∫ t in Ioo 0 T, (∫ x : Space n, u t x) *
          (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv η) t : ℝ) : ℂ) + (Msq t : ℂ) * (η t : ℂ))).re =
          ∫ t in Ioo 0 T, ((∫ x : Space n, u t x) *
            (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv η) t : ℝ) : ℂ) +
              (Msq t : ℂ) * (η t : ℂ))).re :=
        (Complex.reCLM.integral_comp_comm h_int_u_able).symm
      have hh_re : (∫ t in Ioo 0 T, (∫ x : Space n, h_nl t x) * (η t : ℂ)).re =
          ∫ t in Ioo 0 T, ((∫ x : Space n, h_nl t x) * (η t : ℂ)).re :=
        (Complex.reCLM.integral_comp_comm h_int_h_able).symm
      rw [Complex.add_re, hu_re, hh_re] at h_weak_re
      have h_w_id : deriv η 0 * weakInitialMass0 u₀ - η 0 * weakInitialMass1 u₁ +
          (∫ t in Ioo 0 T, (deriv (deriv η) t + c ^ 2 * Msq t * η t) * w t) -
          ∫ t in Ioo 0 T, c ^ 2 * H t * η t = 0 := by
        have hmul_c2 := congrArg (fun x ↦ c ^ 2 * x) h_weak_re
        simp only [mul_zero] at hmul_c2
        have h_re_u : (∫ t in Ioo 0 T, ((∫ x : Space n, u t x) *
            (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv η) t : ℝ) : ℂ) +
              (Msq t : ℂ) * (η t : ℂ))).re) =
            ∫ t in Ioo 0 T, (c⁻¹ ^ 2 * deriv (deriv η) t + Msq t * η t) * w t := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
          have h1 : (((c⁻¹ ^ 2 : ℝ) : ℂ) * ((deriv (deriv η) t : ℝ) : ℂ) +
              (Msq t : ℂ) * (η t : ℂ)) =
              ((c⁻¹ ^ 2 * deriv (deriv η) t + Msq t * η t : ℝ) : ℂ) := by push_cast; ring
          rw [h1, mul_comm, Complex.re_ofReal_mul]
        have h_re_h : (∫ t in Ioo 0 T, ((∫ x : Space n, h_nl t x) * (η t : ℂ)).re) =
            ∫ t in Ioo 0 T, (-H t) * η t := by
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          filter_upwards [ae_imp_of_ae_restrict h_ae_slice] with t ht ht_mem
          rw [mul_comm, Complex.re_ofReal_mul, (ht ht_mem).2.2.2.2.2, mul_comm]
        rw [h_re_u, h_re_h, mul_add, mul_add, mul_sub, ← integral_const_mul,
          ← integral_const_mul] at hmul_c2
        have h1 : c ^ 2 * (c⁻¹ ^ 2 * deriv η 0 * weakInitialMass0 u₀) =
            deriv η 0 * weakInitialMass0 u₀ := by field_simp [hc.ne']
        have h2 : c ^ 2 * (c⁻¹ ^ 2 * η 0 * weakInitialMass1 u₁) =
            η 0 * weakInitialMass1 u₁ := by field_simp [hc.ne']
        rw [← weakInitialMass0_def, ← weakInitialMass1_def] at hmul_c2
        rw [h1, h2] at hmul_c2
        have h3 : (∫ t in Ioo 0 T, c ^ 2 * ((c⁻¹ ^ 2 * deriv (deriv η) t + Msq t * η t) * w t)) =
            ∫ t in Ioo 0 T, (deriv (deriv η) t + c ^ 2 * Msq t * η t) * w t :=
          setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by field_simp [hc.ne']
        have h4 : (∫ t in Ioo 0 T, c ^ 2 * ((-H t) * η t)) =
            -(∫ t in Ioo 0 T, c ^ 2 * H t * η t) := by
          rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
        rw [h3, h4] at hmul_c2; linarith
      have hηT : η =ᶠ[𝓝 T] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ (hη_supp hm).ne rfl
      let W' : ℝ → ℝ := fun t ↦ weakInitialMass1 u₁ + c ^ 2 * ∫ s in (0 : ℝ)..t, G s
      have hW'_cont : ContinuousOn W' (Ici 0) :=
        continuousOn_const.add (continuousOn_const.mul (continuousOn_primitive_nonneg hG_int))
      have hibp_W1 : ∫ t in (0 : ℝ)..T, deriv (deriv η) t * W t =
          -deriv η 0 * weakInitialMass0 u₀ - ∫ t in (0 : ℝ)..T, deriv η t * W' t := by
        have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
          (u := deriv η) (v := W) (u' := deriv (deriv η)) (v' := W')
          (fun t _ ↦ (hη1.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt)
          (fun t ht ↦ by
            rw [uIcc_of_le hT.le] at ht ⊢
            exact (hasDerivWithinAt_double_integral hG_int (fun _ _ ↦ rfl) ht.1).mono
              Icc_subset_Ici_self)
          ((hη1.continuous_deriv le_rfl).intervalIntegrable 0 T)
          ((hW'_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le)
        rw [show deriv η T = 0 by rw [hηT.deriv_eq]; simp,
          show W 0 = weakInitialMass0 u₀ by dsimp [W]; simp] at h
        simp only [zero_mul, zero_sub] at h; linarith
      have hibp_W2 := ibp_primitive (φ := η) (φ' := deriv η) (g := fun s ↦ c ^ 2 * G s)
        (v₀ := weakInitialMass1 u₁) hT.le
        (fun t _ ↦ (hη_c.differentiable (by norm_num) t).hasDerivAt)
        hη1.continuous.continuousOn ((hG_int T hT.le).const_mul (c ^ 2))
      rw [hηT.eq_of_nhds] at hibp_W2
      simp only [Pi.zero_apply, zero_mul, zero_sub, intervalIntegral.integral_const_mul] at hibp_W2
      obtain ⟨Mη2, hMη2⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hη_c.continuous.continuousOn (s := Icc 0 T))
      have hcont_prod : ContinuousOn (fun t : ℝ ↦ c ^ 2 * Msq t * η t) (Icc 0 T) :=
        (continuousOn_const.mul (hM_cont.mono Icc_subset_Ici_self)).mul hη_c.continuous.continuousOn
      obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_prod
      obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hη1.continuous_deriv le_rfl).continuousOn (s := Icc 0 T))
      have h_bdd_mp : IntegrableOn (fun t ↦ c ^ 2 * Msq t * η t * w t) (Ioo 0 T) :=
        hw_int.bdd_mul (c := Mp)
          ((hcont_prod.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              exact hMp t (Ioo_subset_Icc_self ht))
      have h_bdd_w2 : IntegrableOn (fun t ↦ deriv (deriv η) t * w t) (Ioo 0 T) :=
        hw_int.bdd_mul (c := M2) (hη1.continuous_deriv le_rfl).aestronglyMeasurable
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              exact hM2 t (Ioo_subset_Icc_self ht))
      have h_G_split : (∫ t in (0 : ℝ)..T, η t * (c ^ 2 * G t)) =
          (∫ t in Ioo 0 T, c ^ 2 * H t * η t) - ∫ t in Ioo 0 T, c ^ 2 * Msq t * η t * w t := by
        rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
        have hcongr : ∫ t in Ioo 0 T, η t * (c ^ 2 * G t) =
            ∫ t in Ioo 0 T, (c ^ 2 * H t * η t - c ^ 2 * Msq t * η t * w t) :=
          setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by simp only [G, ht, ↓reduceIte]; ring
        rw [hcongr, integral_sub ((hH_int.const_mul (c ^ 2)).mul_bdd (c := Mη2)
          hη_c.continuous.aestronglyMeasurable
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              exact hMη2 t (Ioo_subset_Icc_self ht))) h_bdd_mp]
      have h_split_w : (∫ t in Ioo 0 T, (deriv (deriv η) t + c ^ 2 * Msq t * η t) * w t) =
          (∫ t in Ioo 0 T, deriv (deriv η) t * w t) +
            ∫ t in Ioo 0 T, c ^ 2 * Msq t * η t * w t := by
        simp_rw [add_mul]; exact integral_add h_bdd_w2 h_bdd_mp
      have h_sub_int : (∫ t in Ioo 0 T, deriv (deriv η) t * (w t - W t)) =
          (∫ t in Ioo 0 T, deriv (deriv η) t * w t) - ∫ t in Ioo 0 T, deriv (deriv η) t * W t := by
        simp_rw [mul_sub]
        exact integral_sub h_bdd_w2 (hW_int.bdd_mul (c := M2)
          (hη1.continuous_deriv le_rfl).aestronglyMeasurable
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              exact hM2 t (Ioo_subset_Icc_self ht)))
      dsimp [W'] at hibp_W1 hibp_W2; rw [h_split_w] at h_w_id
      rw [h_sub_int, show ∫ t in Ioo 0 T, deriv (deriv η) t * W t =
        ∫ t in (0 : ℝ)..T, deriv (deriv η) t * W t by
          rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo], hibp_W1]
      linarith
    have hG_ode : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)),
        0 ≤ G s + Msq s * W s - nlkgCoeffB n lam p c r₀ a s * |W s| ^ p := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, h_ae_slice, hfps_T, hw_eq_W] with
        s hs hsl hsupp_s hW_s
      have h_holder := holder_ball_mass_le hn hlam hp
        (charRadius_pos hc.le ha_cont ha_pos hr₀ hs.1.le)
        (ha_pos s hs.1.le) hsl.1 hsl.2.2.1 hsupp_s
      rw [show nlkgCoeffB n lam p 1 (charRadius c a r₀ s) (fun _ ↦ a s) 0 =
        nlkgCoeffB n lam p c r₀ a s by rw [nlkgCoeffB_def, nlkgCoeffB_def, charRadius_zero]]
        at h_holder
      have hG_s : G s = H s - Msq s * w s := ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot
      dsimp [w, H] at hG_s h_holder ⊢; rw [hG_s, ← hW_s]; linarith
    have hW_comp := ode_positivity_comparison_ae_Ico (T₀ := T) hc hθ0 hθ1 hp hN
      (hM_cont.mono Ico_subset_Ici_self) (fun t ht ↦ hM_nonneg t ht.1)
      (hb_cont.mono Ico_subset_Ici_self) (fun t ht ↦ hb_pos t ht.1)
      hw₀_pos hw₁ (fun t ht ↦ hthresh t ht.1) hG_int (fun _ _ ↦ rfl) hG_ode
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h_ae_slice, hw_eq_W] with t ht hsl hWt
    have hW_ge := (hW_comp t ⟨ht.1.le, ht.2⟩).1
    have hexp_ge := Real.one_le_exp (mul_nonneg (mul_nonneg hc.le hN) ht.1.le)
    exact ⟨hsl.1, by rw [hWt]; nlinarith⟩
  have h_union : Ioi (0 : ℝ) = ⋃ k : ℕ, Ioo (0 : ℝ) ((k : ℝ) + 1) := by
    ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun ht ↦ let ⟨k, hk⟩ := exists_nat_gt t; ⟨k, ht, by linarith⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  rw [h_union, ae_restrict_iUnion_iff]; exact fun k ↦ hT_bound ((k : ℝ) + 1) (by positivity)

end Papers.arxiv_2505_18633
