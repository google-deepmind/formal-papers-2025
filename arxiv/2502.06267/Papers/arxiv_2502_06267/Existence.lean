module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Gavish, Guy Katriel, "Optimal
   regulation in a periodic environment: insights from a simple model", arXiv:2502.06267 (v2),
   https://arxiv.org/abs/2502.06267v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06267.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.Monotone
import PaperLib.Analysis.BoundedVariation.Helly.Selection

/-!
# Existence and Uniqueness of an Optimal Periodic Effort Profile

This module establishes strict convexity of $\Phi$, pointwise continuity via right-continuous
normalization, and existence and uniqueness of the optimal effort profile $\alpha_{\mathrm{opt}}
\in \mathcal{M}(T, \bar\eta)$ for Gavish and Katriel (`arXiv:2502.06267v2`, Section 2).

## Main declarations

- `effortPath`, `stateOpPathDeriv`, `stateOpPathSecondDeriv`: convex-combination path
  $\alpha_\varepsilon = (1 - \varepsilon)\alpha + \varepsilon\beta$ and state variations.
- `hasDerivAt_stateOp_effortPath`, `hasDerivAt_deriv_stateOp_effortPath`,
  `hasDerivAt_costFunctional_effortPath`, `hasDerivAt_deriv_costFunctional_effortPath`:
  parametric differentiation along $\alpha_\varepsilon$.
- `costFunctional_secondDeriv_pos`, `strictConvex_costFunctional_path`,
  `costFunctional_convexComb_lt`, `costFunctional_effortPath_strictMono_of_deriv_nonneg`:
  strict convexity of $\varepsilon \mapsto \Phi[\alpha_\varepsilon]$.
- `PeriodicStieltjes.rightNormalize`, `tendsto_costFunctional_of_tendsto_pointwise`:
  right-continuous normalization and cost convergence (repaired `\label{lemma:pc}`).
- `existsUnique_optimal`, `optControl`, `optControl_isOptimal`, `optControl_apply_period`,
  `optControl_unique`: existence and uniqueness of the optimizer.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function intervalIntegral
open scoped Topology ENNReal Interval

namespace Papers.arxiv_2502_06267

/-! ### Convex-combination paths and parametric differentiation -/

/-- Affine convex-combination path $\alpha_\varepsilon(t) = (1 - \varepsilon)\alpha(t) +
\varepsilon\beta(t)$ between two cumulative effort profiles in $\mathcal{M}(T)$. -/
def effortPath {T : ℝ} (α β : PeriodicStieltjes T) (ε t : ℝ) : ℝ := (1 - ε) * α t + ε * β t

lemma effortPath_def {T : ℝ} (α β : PeriodicStieltjes T) (ε t : ℝ) :
    effortPath α β ε t = (1 - ε) * α t + ε * β t := by rfl

@[simp] lemma effortPath_apply {T : ℝ} (α β : PeriodicStieltjes T) (ε t : ℝ) :
    effortPath α β ε t = (1 - ε) * α t + ε * β t := by rfl

@[simp] lemma effortPath_zero {T : ℝ} (α β : PeriodicStieltjes T) : effortPath α β 0 = α := by
  ext t; simp

@[simp] lemma effortPath_one {T : ℝ} (α β : PeriodicStieltjes T) : effortPath α β 1 = β := by
  ext t; simp

lemma effortPath_eq_convexComb {T : ℝ} (α β : PeriodicStieltjes T)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    effortPath α β ε = PeriodicStieltjes.convexComb ε hε0 hε1 α β := by
  ext t; simp [PeriodicStieltjes.convexComb_apply]

lemma effortPath_measurable {T : ℝ} (α β : PeriodicStieltjes T) (ε : ℝ) :
    Measurable (effortPath α β ε) :=
  (α.mono.measurable.const_mul (1 - ε)).add (β.mono.measurable.const_mul ε)

/-- First derivative of $\varepsilon \mapsto \mathcal{S}[\alpha_\varepsilon](t)$ along
`effortPath α β ε`. -/
def stateOpPathDeriv (T δ ηBar : ℝ) (c : ℝ → ℝ) (α β : PeriodicStieltjes T) (ε t : ℝ) : ℝ :=
  stateOp T δ ηBar (fun r ↦ c r * ((β r - α r) - (β t - α t))) (effortPath α β ε) t

lemma stateOpPathDeriv_def (T δ ηBar : ℝ) (c : ℝ → ℝ) (α β : PeriodicStieltjes T) (ε t : ℝ) :
    stateOpPathDeriv T δ ηBar c α β ε t =
      stateOp T δ ηBar (fun r ↦ c r * ((β r - α r) - (β t - α t))) (effortPath α β ε) t := by rfl

/-- Second derivative of $\varepsilon \mapsto \mathcal{S}[\alpha_\varepsilon](t)$ along
`effortPath α β ε`. -/
def stateOpPathSecondDeriv (T δ ηBar : ℝ) (c : ℝ → ℝ) (α β : PeriodicStieltjes T)
    (ε t : ℝ) : ℝ :=
  stateOp T δ ηBar (fun r ↦ c r * ((β r - α r) - (β t - α t)) ^ 2) (effortPath α β ε) t

lemma stateOpPathSecondDeriv_def (T δ ηBar : ℝ) (c : ℝ → ℝ) (α β : PeriodicStieltjes T)
    (ε t : ℝ) :
    stateOpPathSecondDeriv T δ ηBar c α β ε t =
      stateOp T δ ηBar (fun r ↦ c r * ((β r - α r) - (β t - α t)) ^ 2)
        (effortPath α β ε) t := by rfl

private lemma exp_sub_mul_exp_add (a c b t r : ℝ) :
    Real.exp (-a - b * t) * Real.exp (c + b * r) = Real.exp (c - a + b * (r - t)) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma mul_bdd_uIcc {f g : ℝ → ℝ} {a b B : ℝ} (hf : IntervalIntegrable f volume a b)
    (hg : AEStronglyMeasurable g (volume.restrict (Ι a b)))
    (hbd : ∀ r ∈ Icc (min a b) (max a b), |g r| ≤ B) :
    IntervalIntegrable (fun r ↦ f r * g r) volume a b := by
  rw [intervalIntegrable_iff] at hf ⊢
  exact hf.mul_bdd hg (ae_restrict_of_forall_mem measurableSet_uIoc fun r hr ↦ by
    rw [Real.norm_eq_abs]; exact hbd r (uIoc_subset_uIcc hr))

private lemma abs_effortPath_le {T : ℝ} (α β : PeriodicStieltjes T) (ε a b : ℝ)
    {s : ℝ} (hs : s ∈ Icc (min a b) (max a b)) :
    |effortPath α β ε s| ≤ |1 - ε| * max |α (min a b)| |α (max a b)| +
      |ε| * max |β (min a b)| |β (max a b)| := by
  have hα := abs_le_max_abs_abs (α.mono hs.1) (α.mono hs.2)
  have hβ := abs_le_max_abs_abs (β.mono hs.1) (β.mono hs.2)
  simp only [effortPath_apply]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
    rw [abs_mul] <;> gcongr

private lemma abs_sub_le_Ioo {ε e : ℝ} (he : e ∈ Ioo (ε - 1) (ε + 1)) :
    |e| ≤ |ε| + 1 ∧ |1 - e| ≤ |ε| + 2 := by
  have hε := abs_le.mp (le_rfl : |ε| ≤ |ε|)
  exact ⟨abs_le.mpr ⟨by linarith [he.1, hε.1], by linarith [he.2, hε.2]⟩,
    abs_le.mpr ⟨by linarith [he.2, hε.2], by linarith [he.1, hε.1]⟩⟩

private lemma effortDiff_pow_intervalIntegrable {T : ℝ} (α β : PeriodicStieltjes T)
    {f : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) (k : ℝ) :
    ∀ n : ℕ, IntervalIntegrable (fun r ↦ f r * ((β r - α r) - k) ^ n) volume a b
  | 0 => by simpa using hf
  | n + 1 => by
    rw [show (fun r ↦ f r * ((β r - α r) - k) ^ (n + 1)) =
      fun r ↦ (f r * ((β r - α r) - k) ^ n) * ((β r - α r) - k) from funext fun r ↦ by ring]
    exact mul_bdd_uIcc (effortDiff_pow_intervalIntegrable α β hf k n)
      ((β.mono.measurable.sub α.mono.measurable).sub_const k).aestronglyMeasurable
      (B := max |β (min a b)| |β (max a b)| + max |α (min a b)| |α (max a b)| + |k|)
      fun _ hr ↦ (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
        (abs_le_max_abs_abs (β.mono hr.1) (β.mono hr.2))
        (abs_le_max_abs_abs (α.mono hr.1) (α.mono hr.2)))) le_rfl)

private lemma intervalIntegrable_mul_exp_effortPath {T : ℝ} (α β : PeriodicStieltjes T)
    (δ ε : ℝ) {f : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun r ↦ f r * Real.exp (effortPath α β ε r + δ * r)) volume a b :=
  mul_bdd_uIcc hf (Real.continuous_exp.measurable.comp
      ((effortPath_measurable α β ε).add (measurable_id.const_mul δ))).aestronglyMeasurable
    (B := Real.exp (|1 - ε| * max |α (min a b)| |α (max a b)| +
      |ε| * max |β (min a b)| |β (max a b)| + |δ| * max |min a b| |max a b|))
    fun r hr ↦ by
      have hr_abs := abs_le_max_abs_abs hr.1 hr.2; rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_add_le _ _).trans
        (add_le_add (abs_effortPath_le α β ε a b hr) (by rw [abs_mul]; gcongr))))

private lemma hasDerivAt_integral_mul_exp_effortPath {T : ℝ} (α β : PeriodicStieltjes T)
    (δ : ℝ) {f : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) (ε : ℝ) :
    HasDerivAt (fun e ↦ ∫ r in a..b, f r * Real.exp (effortPath α β e r + δ * r))
      (∫ r in a..b, (f r * (β r - α r)) * Real.exp (effortPath α β ε r + δ * r)) ε := by
  let Bα := max |α (min a b)| |α (max a b)|; let Bβ := max |β (min a b)| |β (max a b)|
  let Bexp := (|ε| + 2) * Bα + (|ε| + 1) * Bβ + |δ| * max |min a b| |max a b|
  have hexp_m : ∀ e, AEStronglyMeasurable (fun r ↦ Real.exp (effortPath α β e r + δ * r))
      (volume.restrict (Ι a b)) := fun e ↦ (Real.continuous_exp.measurable.comp
    ((effortPath_measurable α β e).add (measurable_id.const_mul δ))).aestronglyMeasurable
  have hf_m := (intervalIntegrable_iff.mp hf).aestronglyMeasurable
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun e r ↦ (f r * (β r - α r)) * Real.exp (effortPath α β e r + δ * r))
    (Ioo_mem_nhds (sub_one_lt ε) (lt_add_one ε))
    (Eventually.of_forall fun e ↦ hf_m.mul (hexp_m e))
    (intervalIntegrable_mul_exp_effortPath α β δ ε hf)
    ((hf_m.mul (β.mono.measurable.sub α.mono.measurable).aestronglyMeasurable).mul (hexp_m ε))
    (ae_of_all _ fun r hr e he ↦ ?_) (hf.abs.const_mul ((Bβ + Bα) * Real.exp Bexp))
    (ae_of_all _ fun r _ e _ ↦ ?_)).2
  · have hmem := uIoc_subset_uIcc hr; have hr_abs := abs_le_max_abs_abs hmem.1 hmem.2
    obtain ⟨he_abs, h1e_abs⟩ := abs_sub_le_Ioo he
    have hexp : Real.exp (effortPath α β e r + δ * r) ≤ Real.exp Bexp := Real.exp_le_exp.mpr
      ((le_abs_self _).trans ((abs_add_le _ _).trans (add_le_add
        (abs_effortPath_le α β e a b hmem) (by rw [abs_mul])) |>.trans
        (by dsimp only [Bexp]; gcongr)))
    have hv : |β r - α r| ≤ Bβ + Bα := (abs_sub _ _).trans (add_le_add
      (abs_le_max_abs_abs (β.mono hmem.1) (β.mono hmem.2))
      (abs_le_max_abs_abs (α.mono hmem.1) (α.mono hmem.2)))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |f r| * |β r - α r| * Real.exp (effortPath α β e r + δ * r)
        ≤ |f r| * (Bβ + Bα) * Real.exp Bexp := by gcongr
      _ = (Bβ + Bα) * Real.exp Bexp * |f r| := by ring
  · have hlin : HasDerivAt (fun x ↦ effortPath α β x r + δ * r) (β r - α r) e := by
      rw [show (fun x ↦ effortPath α β x r + δ * r) = fun x ↦ (β r - α r) * x + (α r + δ * r)
        from funext fun x ↦ by simp; ring]
      simpa using ((hasDerivAt_id e).const_mul (β r - α r)).add_const (α r + δ * r)
    exact (hlin.exp.const_mul (f r)).congr_deriv (by ring)

private lemma hasDerivAt_stateOp_effortPath_gen {T δ ηBar : ℝ}
    (α β : PeriodicStieltjes T) {f : ℝ → ℝ} (hf_int : ∀ a b, IntervalIntegrable f volume a b)
    (t ε : ℝ) :
    HasDerivAt (fun e ↦ stateOp T δ ηBar f (effortPath α β e) t)
      (stateOp T δ ηBar (fun r ↦ f r * ((β r - α r) - (β t - α t))) (effortPath α β ε) t)
      ε := by
  let D := 1 - Real.exp (-(ηBar + δ) * T); let M := Real.exp (-(ηBar + δ) * T)
  let E : ℝ → ℝ := fun e ↦ Real.exp (-(effortPath α β e t) - δ * t)
  have hE : HasDerivAt E (-(β t - α t) * E ε) ε := by
    have hlin : HasDerivAt (fun e ↦ -(effortPath α β e t) - δ * t) (-(β t - α t)) ε := by
      rw [show (fun e ↦ -(effortPath α β e t) - δ * t) =
        fun e ↦ -(β t - α t) * e + (-(α t) - δ * t) from funext fun e ↦ by simp; ring]
      simpa using ((hasDerivAt_id ε).const_mul (-(β t - α t))).add_const (-(α t) - δ * t)
    simpa [E, mul_comm] using hlin.exp
  convert (hE.div_const D).mul ((hasDerivAt_integral_mul_exp_effortPath α β δ (hf_int 0 t) ε).add
    ((hasDerivAt_integral_mul_exp_effortPath α β δ (hf_int t T) ε).const_mul M)) using 1
  · ext e; exact stateOp_def ..
  · have hJ : ∀ a b, (∫ r in a..b, (f r * (β r - α r)) * Real.exp (effortPath α β ε r + δ * r)) -
        (β t - α t) * ∫ r in a..b, f r * Real.exp (effortPath α β ε r + δ * r) =
        ∫ r in a..b, (f r * ((β r - α r) - (β t - α t))) *
          Real.exp (effortPath α β ε r + δ * r) := fun a b ↦ by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (intervalIntegrable_mul_exp_effortPath α β δ ε
          (by simpa using effortDiff_pow_intervalIntegrable α β (hf_int a b) 0 1))
        ((intervalIntegrable_mul_exp_effortPath α β δ ε (hf_int a b)).const_mul _)]
      exact intervalIntegral.integral_congr fun r _ ↦ by ring
    rw [stateOp_def, ← hJ 0 t, ← hJ t T]; dsimp only [E, D, M]; simp only [Pi.add_apply]; ring

private lemma stateOpPath_pow_hasDerivAt {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α β : PeriodicStieltjes T) (n : ℕ) (t ε : ℝ) :
    HasDerivAt
      (fun e ↦ stateOp T δ ηBar (fun r ↦ c r * ((β r - α r) - (β t - α t)) ^ n)
        (effortPath α β e) t)
      (stateOp T δ ηBar (fun r ↦ c r * ((β r - α r) - (β t - α t)) ^ (n + 1))
        (effortPath α β ε) t) ε := by
  have hd := hasDerivAt_stateOp_effortPath_gen (δ := δ) (ηBar := ηBar) α β
    (fun a b ↦ effortDiff_pow_intervalIntegrable α β (h.c_intervalIntegrable a b) (β t - α t) n)
    t ε
  rwa [show (fun r ↦ c r * ((β r - α r) - (β t - α t)) ^ n * ((β r - α r) - (β t - α t))) =
    fun r ↦ c r * ((β r - α r) - (β t - α t)) ^ (n + 1) from funext fun r ↦ by ring] at hd

/-- First derivative of $\varepsilon \mapsto \mathcal{S}[\alpha_\varepsilon](t)$
along `effortPath α β`. -/
theorem hasDerivAt_stateOp_effortPath {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α β : PeriodicStieltjes T) (t ε : ℝ) :
    HasDerivAt (fun e ↦ stateOp T δ ηBar c (effortPath α β e) t)
      (stateOpPathDeriv T δ ηBar c α β ε t) ε := by
  simpa only [stateOpPathDeriv_def, pow_zero, zero_add, pow_one, mul_one] using
    stateOpPath_pow_hasDerivAt h α β 0 t ε

private lemma stateOp_effortPath_eq_kernel {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α β : PeriodicStieltjes T) (ε : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T)
    (g : ℝ → ℝ) (hg : IntervalIntegrable (fun r ↦ c r * g r) volume 0 T) :
    stateOp T δ ηBar (fun r ↦ c r * g r) (effortPath α β ε) t =
      ∫ r in (0 : ℝ)..T, periodicKernel T δ ηBar t r * c r *
        Real.exp (effortPath α β ε r - effortPath α β ε t + δ * (r - t)) * g r := by
  rw [stateOp_eq_kernel_integral h.period_pos hδ hη
      (intervalIntegrable_mul_exp_effortPath α β δ ε hg) ht,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [← exp_sub_mul_exp_add (effortPath α β ε t) (effortPath α β ε r) δ t r]; ring

/-- Kernel-integral representation of `stateOpPathDeriv` on $[0, T]$. -/
theorem stateOpPathDeriv_eq_kernel_integral {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α β : PeriodicStieltjes T) (ε : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    stateOpPathDeriv T δ ηBar c α β ε t =
      ∫ r in (0 : ℝ)..T, periodicKernel T δ ηBar t r * c r *
        Real.exp (effortPath α β ε r - effortPath α β ε t + δ * (r - t)) *
        ((β r - α r) - (β t - α t)) := by
  rw [stateOpPathDeriv_def]
  simpa only [pow_one] using stateOp_effortPath_eq_kernel h hδ hη α β ε ht _
    (by simpa only [pow_one] using
      effortDiff_pow_intervalIntegrable α β (h.c_intervalIntegrable 0 T) (β t - α t) 1)

/-- Second derivative of $\varepsilon \mapsto \mathcal{S}[\alpha_\varepsilon](t)$ along
`effortPath α β ε`. -/
theorem hasDerivAt_deriv_stateOp_effortPath {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α β : PeriodicStieltjes T) (t ε : ℝ) :
    HasDerivAt (fun e ↦ stateOpPathDeriv T δ ηBar c α β e t)
      (stateOpPathSecondDeriv T δ ηBar c α β ε t) ε := by
  simpa only [stateOpPathDeriv_def, stateOpPathSecondDeriv_def, pow_one] using
    stateOpPath_pow_hasDerivAt h α β 1 t ε

/-- Kernel-integral representation of `stateOpPathSecondDeriv` on $[0, T]$. -/
theorem stateOpPathSecondDeriv_eq_kernel_integral {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α β : PeriodicStieltjes T) (ε : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    stateOpPathSecondDeriv T δ ηBar c α β ε t =
      ∫ r in (0 : ℝ)..T, periodicKernel T δ ηBar t r * c r *
        Real.exp (effortPath α β ε r - effortPath α β ε t + δ * (r - t)) *
        ((β r - α r) - (β t - α t)) ^ 2 :=
  stateOp_effortPath_eq_kernel h hδ hη α β ε ht _
    (effortDiff_pow_intervalIntegrable α β (h.c_intervalIntegrable 0 T) (β t - α t) 2)

private lemma aestronglyMeasurable_of_hasDerivAt {G : ℝ → ℝ → ℝ} {G' : ℝ → ℝ} {ε : ℝ}
    (hG : ∀ e, AEStronglyMeasurable (G e) volume)
    (hd : ∀ t, HasDerivAt (fun e ↦ G e t) (G' t) ε) : AEStronglyMeasurable G' volume :=
  aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun (n : ℕ) ↦ (1 / ((n : ℝ) + 1))⁻¹ • (G (ε + 1 / ((n : ℝ) + 1)) - G ε))
    (fun n ↦ ((hG _).sub (hG _)).const_smul _)
    (ae_of_all _ fun t ↦ (hd t).tendsto_slope_zero_right.comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun _ ↦ div_pos one_pos (by positivity)⟩))

private lemma stateOpPath_pow_aestronglyMeasurable {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α β : PeriodicStieltjes T) (ε : ℝ) :
    ∀ n : ℕ, AEStronglyMeasurable
      (fun t ↦ stateOp T δ ηBar (fun r ↦ c r * ((β r - α r) - (β t - α t)) ^ n)
        (effortPath α β ε) t) volume
  | 0 => by
    simp only [pow_zero, mul_one]; rw [funext (stateOp_eq_forwardStateInt T δ ηBar c _)]
    exact (((Real.continuous_exp.measurable.comp
      ((effortPath_measurable α β ε).neg.sub (measurable_id.const_mul δ))).div_const _).mul
        (forwardStateInt_continuous
          (fun a b ↦ intervalIntegrable_mul_exp_effortPath α β δ ε (h.c_intervalIntegrable a b))
          (T := T) (δ := δ) (ηBar := ηBar)).measurable).aestronglyMeasurable
  | n + 1 => aestronglyMeasurable_of_hasDerivAt
    (fun e ↦ stateOpPath_pow_aestronglyMeasurable h α β e n)
    (fun t ↦ stateOpPath_pow_hasDerivAt h α β n t ε)

private lemma kernel_integrable_pow {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α β : PeriodicStieltjes T) (ε t : ℝ) (n : ℕ) :
    IntervalIntegrable (fun r ↦ periodicKernel T δ ηBar t r * c r *
      Real.exp (effortPath α β ε r - effortPath α β ε t + δ * (r - t)) *
        ((β r - α r) - (β t - α t)) ^ n) volume 0 T := by
  have hpos : 0 < (ηBar + δ) * T := mul_pos (add_pos hη hδ) h.period_pos
  have hk_m : Measurable (periodicKernel T δ ηBar t) := by
    rw [funext (periodicKernel_def T δ ηBar t)]
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  rw [show (fun r ↦ periodicKernel T δ ηBar t r * c r *
      Real.exp (effortPath α β ε r - effortPath α β ε t + δ * (r - t)) *
        ((β r - α r) - (β t - α t)) ^ n) =
    fun r ↦ ((c r * ((β r - α r) - (β t - α t)) ^ n) * Real.exp (effortPath α β ε r + δ * r)) *
      (Real.exp (-(effortPath α β ε t) - δ * t) * periodicKernel T δ ηBar t r) from
    funext fun r ↦ by
      rw [← exp_sub_mul_exp_add (effortPath α β ε t) (effortPath α β ε r) δ t r]; ring]
  exact mul_bdd_uIcc (intervalIntegrable_mul_exp_effortPath α β δ ε
      (effortDiff_pow_intervalIntegrable α β (h.c_intervalIntegrable 0 T) (β t - α t) n))
    (hk_m.const_mul _).aestronglyMeasurable
    (B := Real.exp (-(effortPath α β ε t) - δ * t) * (1 - Real.exp (-(ηBar + δ) * T))⁻¹)
    fun r _ ↦ by
      rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (periodicKernel_nonneg hpos t r))]
      exact mul_le_mul_of_nonneg_left (periodicKernel_le_upper hpos t r) (Real.exp_pos _).le

private lemma abs_stateOpPath_pow_le {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {α β : PeriodicStieltjes T} (hα : α T = T * ηBar) (hβ : β T = T * ηBar)
    (ε : ℝ) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e ∈ Ioo (ε - 1) (ε + 1), ∀ t ∈ Icc 0 T,
      |stateOp T δ ηBar (fun r ↦ c r * ((β r - α r) - (β t - α t)) ^ n)
        (effortPath α β e) t| ≤ K := by
  have hpos : 0 < (ηBar + δ) * T := mul_pos (add_pos hη hδ) h.period_pos
  have hden : 0 < 1 - Real.exp (-(ηBar + δ) * T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let M : ℝ := (2 * |ε| + 3) * (T * ηBar)
  let C : ℝ := (1 - Real.exp (-(ηBar + δ) * T))⁻¹ * Real.exp (2 * M + δ * T) *
    (4 * (T * ηBar)) ^ n
  refine ⟨C * ∫ r in (0 : ℝ)..T, |c r|, mul_nonneg (mul_nonneg (mul_nonneg
      (inv_nonneg.mpr hden.le) (Real.exp_pos _).le)
      (pow_nonneg (by nlinarith [h.period_pos, hη]) n))
    (intervalIntegral.integral_nonneg_of_ae h.period_pos.le (ae_of_all _ fun _ ↦ abs_nonneg _)),
    fun e he t ht ↦ ?_⟩
  have hpath : ∀ s ∈ Icc 0 T, |effortPath α β e s| ≤ M := fun s hs ↦ by
    obtain ⟨he_abs, h1e_abs⟩ := abs_sub_le_Ioo he
    have hαs := (α.abs_le_of_mem_Icc hs).trans_eq hα
    have hβs := (β.abs_le_of_mem_Icc hs).trans_eq hβ
    calc |effortPath α β e s| ≤ |1 - e| * |α s| + |e| * |β s| := by
          simp only [effortPath_apply]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (|ε| + 2) * (T * ηBar) + (|ε| + 1) * (T * ηBar) := by gcongr
      _ = M := by ring
  rw [stateOp_effortPath_eq_kernel h hδ hη α β e ht _
    (effortDiff_pow_intervalIntegrable α β (h.c_intervalIntegrable 0 T) (β t - α t) n),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm h.period_pos.le).trans
    ((intervalIntegral.integral_mono_on h.period_pos.le
      (kernel_integrable_pow h hδ hη α β e t n).norm
      ((h.c_intervalIntegrable 0 T).abs.const_mul _) fun r hr ↦ ?_).trans_eq
      (intervalIntegral.integral_const_mul C _))
  have hexp : Real.exp (effortPath α β e r - effortPath α β e t + δ * (r - t)) ≤
      Real.exp (2 * M + δ * T) := Real.exp_le_exp.mpr (by
    have hrt : δ * (r - t) ≤ δ * T := mul_le_mul_of_nonneg_left (by linarith [hr.2, ht.1]) hδ.le
    linarith [le_abs_self (effortPath α β e r), neg_le_abs (effortPath α β e t),
      hpath r hr, hpath t ht])
  have hv : |(β r - α r) - (β t - α t)| ≤ 4 * (T * ηBar) := (abs_sub _ _).trans (by
    linarith [(abs_sub _ _).trans (add_le_add ((β.abs_le_of_mem_Icc hr).trans_eq hβ)
      ((α.abs_le_of_mem_Icc hr).trans_eq hα)),
      (abs_sub _ _).trans (add_le_add ((β.abs_le_of_mem_Icc ht).trans_eq hβ)
      ((α.abs_le_of_mem_Icc ht).trans_eq hα))])
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg (periodicKernel_nonneg hpos t r), abs_of_pos (Real.exp_pos _)]
  have := periodicKernel_le_upper hpos t r; have := pow_le_pow_left₀ (abs_nonneg _) hv n
  calc periodicKernel T δ ηBar t r * |c r| *
        Real.exp (effortPath α β e r - effortPath α β e t + δ * (r - t)) *
        |(β r - α r) - (β t - α t)| ^ n
      ≤ (1 - Real.exp (-(ηBar + δ) * T))⁻¹ * |c r| * Real.exp (2 * M + δ * T) *
          (4 * (T * ηBar)) ^ n := by gcongr
    _ = C * |c r| := by dsimp only [C]; ring

private lemma hasDerivAt_integral_w_stateOpPath_pow {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {α β : PeriodicStieltjes T} (hα : α T = T * ηBar) (hβ : β T = T * ηBar)
    (ε : ℝ) (n : ℕ) :
    HasDerivAt (fun e ↦ ∫ t in (0 : ℝ)..T,
        w t * stateOp T δ ηBar (fun r ↦ c r * ((β r - α r) - (β t - α t)) ^ n)
          (effortPath α β e) t)
      (∫ t in (0 : ℝ)..T,
        w t * stateOp T δ ηBar (fun r ↦ c r * ((β r - α r) - (β t - α t)) ^ (n + 1))
          (effortPath α β ε) t) ε := by
  obtain ⟨K₀, _, hK₀_bd⟩ := abs_stateOpPath_pow_le h hδ hη hα hβ ε n
  obtain ⟨K₁, _, hK₁_bd⟩ := abs_stateOpPath_pow_le h hδ hη hα hβ ε (n + 1)
  have hw_m := (intervalIntegrable_iff.mp h.w_integrable).aestronglyMeasurable
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (sub_one_lt ε) (lt_add_one ε)) (Eventually.of_forall fun e ↦
      hw_m.mul ((stateOpPath_pow_aestronglyMeasurable h α β e n).mono_measure
        Measure.restrict_le_self))
    (mul_bdd_uIcc h.w_integrable
      ((stateOpPath_pow_aestronglyMeasurable h α β ε n).mono_measure Measure.restrict_le_self)
      fun t ht ↦ hK₀_bd ε ⟨by linarith, by linarith⟩ t
        (by rwa [min_eq_left h.period_pos.le, max_eq_right h.period_pos.le] at ht))
    (hw_m.mul
      ((stateOpPath_pow_aestronglyMeasurable h α β ε (n + 1)).mono_measure
        Measure.restrict_le_self))
    (ae_of_all _ fun t ht e he ↦ by
      rw [uIoc_of_le h.period_pos.le] at ht; rw [Real.norm_eq_abs, abs_mul, mul_comm K₁]
      exact mul_le_mul_of_nonneg_left (hK₁_bd e he t (Ioc_subset_Icc_self ht)) (abs_nonneg _))
    (h.w_integrable.abs.const_mul K₁)
    (ae_of_all _ fun t _ e _ ↦ (stateOpPath_pow_hasDerivAt h α β n t e).const_mul (w t))).2

/-- First derivative of $\varepsilon \mapsto \Phi[\alpha_\varepsilon]$ along `effortPath α β`. -/
theorem hasDerivAt_costFunctional_effortPath {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {α β : PeriodicStieltjes T} (hα : α T = T * ηBar) (hβ : β T = T * ηBar) (ε : ℝ) :
    HasDerivAt (fun e ↦ costFunctional T δ ηBar c w (effortPath α β e))
      (∫ t in (0 : ℝ)..T, w t * stateOpPathDeriv T δ ηBar c α β ε t) ε := by
  simpa only [costFunctional_def, stateOpPathDeriv_def, pow_zero, zero_add, pow_one, mul_one]
    using hasDerivAt_integral_w_stateOpPath_pow h hδ hη hα hβ ε 0

/-- Second derivative of $\varepsilon \mapsto \Phi[\alpha_\varepsilon]$ along
`effortPath α β`. -/
theorem hasDerivAt_deriv_costFunctional_effortPath {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {α β : PeriodicStieltjes T} (hα : α T = T * ηBar) (hβ : β T = T * ηBar) (ε : ℝ) :
    HasDerivAt (fun e ↦ ∫ t in (0 : ℝ)..T, w t * stateOpPathDeriv T δ ηBar c α β e t)
      (∫ t in (0 : ℝ)..T, w t * stateOpPathSecondDeriv T δ ηBar c α β ε t) ε := by
  simpa only [stateOpPathDeriv_def, stateOpPathSecondDeriv_def, pow_one] using
    hasDerivAt_integral_w_stateOpPath_pow h hδ hη hα hβ ε 1

/-! ### Uniform lower bound and strict convexity -/

private lemma kernel_mul_exp_lower_bound_exp_sub {T δ ηBar : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hη : 0 < ηBar) {α β : PeriodicStieltjes T} (hα : α T = T * ηBar) (hβ : β T = T * ηBar)
    {ε : ℝ} (hε : ε ∈ Icc 0 1) {t r : ℝ} (ht : t ∈ Icc 0 T) (hr : r ∈ Icc 0 T) :
    (Real.exp ((ηBar + δ) * T) - 1)⁻¹ * Real.exp (δ * (r - t)) ≤
      periodicKernel T δ ηBar t r *
        Real.exp (effortPath α β ε r - effortPath α β ε t + δ * (r - t)) := by
  let γ := PeriodicStieltjes.convexComb ε hε.1 hε.2 α β
  have hγ_eq : ∀ s, effortPath α β ε s = γ s := fun s ↦ by
    rw [effortPath_eq_convexComb α β hε.1 hε.2]
  have hden : 0 < (Real.exp ((ηBar + δ) * T) - 1)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (add_pos hη hδ) hT)))
  rcases lt_or_ge r t with hrt | htr
  · rw [periodicKernel_of_lt hrt, show (1 - Real.exp (-(ηBar + δ) * T))⁻¹ =
        (Real.exp ((ηBar + δ) * T) - 1)⁻¹ * Real.exp ((ηBar + δ) * T) by
      rw [neg_mul, Real.exp_neg]; have := Real.exp_ne_zero ((ηBar + δ) * T); field_simp,
      mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hden.le
    rw [hγ_eq r, hγ_eq t]
    linarith [(γ.le_apply_period_of_mem_Icc hr).1, (γ.le_apply_period_of_mem_Icc ht).2.trans_eq
      (PeriodicStieltjes.convexComb_apply_period ε hε.1 hε.2 hα hβ), mul_nonneg hδ.le hT.le]
  · rw [periodicKernel_of_le htr]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hden.le
    rw [hγ_eq r, hγ_eq t]; linarith [γ.mono htr]

private lemma effortDiff_sq_mul_exp_intervalIntegrable {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    {c w : ℝ → ℝ} (h : IsExistenceData T c w) (α β : PeriodicStieltjes T) (k s : ℝ) :
    IntervalIntegrable (fun r ↦ c r * Real.exp (δ * (r - s)) * ((β r - α r) - k) ^ 2)
      volume 0 T := by
  rw [show (fun r ↦ c r * Real.exp (δ * (r - s)) * ((β r - α r) - k) ^ 2) =
      fun r ↦ (c r * ((β r - α r) - k) ^ 2) * Real.exp (δ * (r - s)) from funext fun r ↦ by ring]
  exact mul_bdd_uIcc (effortDiff_pow_intervalIntegrable α β (h.c_intervalIntegrable 0 T) k 2)
    (Real.continuous_exp.measurable.comp
      ((measurable_id.sub_const s).const_mul δ)).aestronglyMeasurable
    (B := Real.exp (δ * (T - s))) fun r hr ↦ by
      rw [min_eq_left hT.le, max_eq_right hT.le] at hr; rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 s) hδ.le)

/-- Uniform lower bound on `stateOpPathSecondDeriv` in terms of `c r * exp(δ * (r - t))`. -/
theorem stateOpPathSecondDeriv_ge_exp_sub {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {α β : PeriodicStieltjes T} (hα : α T = T * ηBar) (hβ : β T = T * ηBar)
    {ε : ℝ} (hε : ε ∈ Icc 0 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (Real.exp ((ηBar + δ) * T) - 1)⁻¹ *
        ∫ r in (0 : ℝ)..T, c r * Real.exp (δ * (r - t)) * ((β r - α r) - (β t - α t)) ^ 2 ≤
      stateOpPathSecondDeriv T δ ηBar c α β ε t := by
  rw [stateOpPathSecondDeriv_eq_kernel_integral h hδ hη α β ε ht,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_ae_restrict h.period_pos.le
    ((effortDiff_sq_mul_exp_intervalIntegrable h.period_pos hδ h α β (β t - α t) t).const_mul _)
    (kernel_integrable_pow h hδ hη α β ε t 2) ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h.c_ae_nonneg] with r hcr hr
  linarith only [mul_le_mul_of_nonneg_right
    (kernel_mul_exp_lower_bound_exp_sub h.period_pos hδ hη hα hβ hε ht hr)
    (mul_nonneg hcr (sq_nonneg ((β r - α r) - (β t - α t))))]

/-- Uniform lower bound on `stateOpPathSecondDeriv` in terms of `c r * exp(δ * r)` (with the
sharp `exp(-δ * T)` factor on $[0, T]$). -/
theorem stateOpPathSecondDeriv_ge_exp {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {α β : PeriodicStieltjes T} (hα : α T = T * ηBar) (hβ : β T = T * ηBar)
    {ε : ℝ} (hε : ε ∈ Icc 0 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (Real.exp ((ηBar + δ) * T) - 1)⁻¹ * Real.exp (-δ * T) *
        ∫ r in (0 : ℝ)..T, c r * Real.exp (δ * r) * ((β r - α r) - (β t - α t)) ^ 2 ≤
      stateOpPathSecondDeriv T δ ηBar c α β ε t := by
  have hden : 0 ≤ (Real.exp ((ηBar + δ) * T) - 1)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_exp (mul_pos (add_pos hη hδ) h.period_pos).le))
  have h0 := effortDiff_sq_mul_exp_intervalIntegrable h.period_pos hδ h α β (β t - α t) 0
  simp only [sub_zero] at h0
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ?_ hden).trans
    (stateOpPathSecondDeriv_ge_exp_sub h hδ hη hα hβ hε ht)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_ae_restrict h.period_pos.le (h0.const_mul _)
    (effortDiff_sq_mul_exp_intervalIntegrable h.period_pos hδ h α β (β t - α t) t) ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h.c_ae_nonneg] with r hcr _
  have hexp : Real.exp (-δ * T) * Real.exp (δ * r) ≤ Real.exp (δ * (r - t)) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [ht.2]
  linarith only [mul_le_mul_of_nonneg_right hexp
    (mul_nonneg hcr (sq_nonneg ((β r - α r) - (β t - α t))))]

private lemma effortDiff_ae_const_Ioc_imp_eq {T ηBar : ℝ} (hT : 0 < T)
    {α β : PeriodicStieltjes T} (hα : α T = T * ηBar) (hβ : β T = T * ηBar)
    {k : ℝ} (hae : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), β t - α t = k) : α = β := by
  have hk_on : ∀ t ∈ Ico 0 T, β t - α t = k := fun t ht ↦ by
    have hseq : ∀ n : ℕ, ∃ s ∈ Ioo t (min T (t + 1 / ((n : ℝ) + 1))), β s - α s = k := fun n ↦ by
      have hpos : 0 < volume (Ioo t (min T (t + 1 / ((n : ℝ) + 1)))) := by
        rw [Real.volume_Ioo, ENNReal.ofReal_pos]
        exact sub_pos.mpr (lt_min ht.2 (lt_add_of_pos_right t (by positivity)))
      by_contra hnone; push Not at hnone
      have hzero : volume {s | ¬ (s ∈ Ioc 0 T → β s - α s = k)} = 0 :=
        (ae_restrict_iff' measurableSet_Ioc).mp hae
      refine hpos.ne' (measure_mono_null (fun s hs ↦ ?_) hzero)
      exact fun h' ↦ hnone s hs (h' ⟨ht.1.trans_lt hs.1, hs.2.le.trans (min_le_left _ _)⟩)
    choose s hs_mem hs_eq using hseq
    refine tendsto_nhds_unique (((β.right_continuous t).sub (α.right_continuous t)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using
          (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat)
        (fun n ↦ (hs_mem n).1.le) (fun n ↦ (hs_mem n).2.le.trans (min_le_right _ _)),
        Eventually.of_forall fun n ↦ (hs_mem n).1.le⟩))
      (tendsto_const_nhds.congr fun n ↦ (hs_eq n).symm)
  have hk0 : k = 0 := by simpa using (hk_on 0 ⟨le_rfl, hT⟩).symm
  refine PeriodicStieltjes.ext_apply fun t ↦ ?_
  obtain ⟨m, hm⟩ := existsUnique_add_zsmul_mem_Ico hT t 0
  have hm_eq := hk_on (t + (m : ℝ) * T) (by simpa only [zero_add, zsmul_eq_mul] using hm.1)
  rw [hk0, sub_eq_zero, β.add_zsmul_period, α.add_zsmul_period, hβ, hα] at hm_eq; linarith

private lemma w_mul_innerSq_intervalIntegrable {T ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) {α β : PeriodicStieltjes T}
    (hα : α T = T * ηBar) (hβ : β T = T * ηBar) :
    IntervalIntegrable
      (fun t ↦ w t * ∫ r in (0 : ℝ)..T, c r * ((β r - α r) - (β t - α t)) ^ 2) volume 0 T := by
  let C₀ := ∫ r in (0 : ℝ)..T, c r; let C₁ := ∫ r in (0 : ℝ)..T, c r * (β r - α r)
  let C₂ := ∫ r in (0 : ℝ)..T, (c r * (β r - α r)) * (β r - α r)
  have hc1 : IntervalIntegrable (fun r ↦ c r * (β r - α r)) volume 0 T := by
    simpa only [pow_one, sub_zero] using
      effortDiff_pow_intervalIntegrable α β (h.c_intervalIntegrable 0 T) 0 1
  have hc2 : IntervalIntegrable (fun r ↦ (c r * (β r - α r)) * (β r - α r)) volume 0 T := by
    simpa only [pow_one, sub_zero] using effortDiff_pow_intervalIntegrable α β hc1 0 1
  have hquad : ∀ t, (∫ r in (0 : ℝ)..T, c r * ((β r - α r) - (β t - α t)) ^ 2) =
      C₂ - 2 * (β t - α t) * C₁ + (β t - α t) ^ 2 * C₀ := fun t ↦ by
    rw [show (fun r ↦ c r * ((β r - α r) - (β t - α t)) ^ 2) = fun r ↦
          (c r * (β r - α r)) * (β r - α r) - (2 * (β t - α t)) * (c r * (β r - α r)) +
          ((β t - α t) ^ 2) * c r from funext fun r ↦ by ring,
      intervalIntegral.integral_add (hc2.sub (hc1.const_mul _))
        ((h.c_intervalIntegrable 0 T).const_mul _),
      intervalIntegral.integral_sub hc2 (hc1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [hquad]
  refine mul_bdd_uIcc h.w_integrable
    ((measurable_const.sub (((β.mono.measurable.sub α.mono.measurable).const_mul 2).mul_const
      C₁)).add (((β.mono.measurable.sub α.mono.measurable).pow_const 2).mul_const
        C₀)).aestronglyMeasurable
    (B := |C₂| + 2 * (2 * (T * ηBar)) * |C₁| + (2 * (T * ηBar)) ^ 2 * |C₀|) fun t ht ↦ by
      rw [min_eq_left h.period_pos.le, max_eq_right h.period_pos.le] at ht
      have hv : |β t - α t| ≤ 2 * (T * ηBar) := (abs_sub _ _).trans (by
        linarith [(α.abs_le_of_mem_Icc ht).trans_eq hα, (β.abs_le_of_mem_Icc ht).trans_eq hβ])
      calc |C₂ - 2 * (β t - α t) * C₁ + (β t - α t) ^ 2 * C₀|
          ≤ |C₂| + |2 * (β t - α t) * C₁| + |(β t - α t) ^ 2 * C₀| :=
            (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ = |C₂| + 2 * |β t - α t| * |C₁| + |β t - α t| ^ 2 * |C₀| := by
            simp only [abs_mul, abs_pow, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        _ ≤ _ := by gcongr

private lemma ae_zero_Ioc_of_integral_zero {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume 0 T) (hf_nn : ∀ᵐ t, 0 ≤ f t)
    (hf_0 : ∫ t in (0 : ℝ)..T, f t = 0) : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), f t = 0 := by
  rw [intervalIntegral.integral_of_le hT.le] at hf_0
  exact (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hf_nn) hf_int.1).mp hf_0

private lemma exists_ae_pos_of_integral_pos {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_pos : 0 < ∫ x in (0 : ℝ)..T, f x) {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂(volume.restrict (Ioc 0 T)), 0 < f x → P x) : ∃ x, P x := by
  by_contra hnone; push Not at hnone
  have hle : ∫ x in (0 : ℝ)..T, f x ≤ 0 := by
    rw [intervalIntegral.integral_of_le hT.le]
    exact integral_nonpos_of_ae (hP.mono fun x hx ↦ by
      by_contra hpos; push Not at hpos; exact hnone x (hx hpos))
  linarith

private lemma secondDeriv_zero_imp_eq {T ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) {α β : PeriodicStieltjes T}
    (hα : α T = T * ηBar) (hβ : β T = T * ηBar)
    (hzero : ∫ t in (0 : ℝ)..T,
      w t * ∫ r in (0 : ℝ)..T, c r * ((β r - α r) - (β t - α t)) ^ 2 = 0) : α = β := by
  let v : ℝ → ℝ := fun t ↦ β t - α t
  have hae_zero := ae_zero_Ioc_of_integral_zero h.period_pos
    (w_mul_innerSq_intervalIntegrable h hα hβ)
    (h.w_ae_nonneg.mono fun t hwt ↦ mul_nonneg hwt (intervalIntegral.integral_nonneg_of_ae
      h.period_pos.le (h.c_ae_nonneg.mono fun r hcr ↦ mul_nonneg hcr (sq_nonneg _)))) hzero
  have hinner_ae : ∀ t : ℝ, ∫ r in (0 : ℝ)..T, c r * (v r - v t) ^ 2 = 0 →
      ∀ᵐ r ∂(volume.restrict (Ioc 0 T)), c r * (v r - v t) ^ 2 = 0 := fun t ht ↦
    ae_zero_Ioc_of_integral_zero h.period_pos
      (effortDiff_pow_intervalIntegrable α β (h.c_intervalIntegrable 0 T) (v t) 2)
      (h.c_ae_nonneg.mono fun r hcr ↦ mul_nonneg hcr (sq_nonneg _)) ht
  obtain ⟨t₀, ht₀⟩ := exists_ae_pos_of_integral_pos h.period_pos h.integral_w_pos
    (hae_zero.mono fun t ht hwt ↦ (mul_eq_zero.mp ht).resolve_left hwt.ne')
  have hae_t₀ := hinner_ae t₀ ht₀
  refine effortDiff_ae_const_Ioc_imp_eq h.period_pos hα hβ (k := v t₀) ?_
  rcases h.c_or_w_ae_pos with hc_pos | hw_pos
  · filter_upwards [hae_t₀, ae_restrict_of_ae hc_pos] with r hr hcr
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hr).resolve_left hcr.ne'))
  · filter_upwards [hae_zero, ae_restrict_of_ae hw_pos] with t ht hwt
    have hae_t := hinner_ae t ((mul_eq_zero.mp ht).resolve_left hwt.ne')
    obtain ⟨_, hr⟩ := exists_ae_pos_of_integral_pos h.period_pos h.integral_c_pos
      (P := fun _ ↦ v t = v t₀) (by
        filter_upwards [hae_t₀, hae_t] with r hr0 hrt hcr
        exact (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hrt).resolve_left
          hcr.ne'))).symm.trans (sub_eq_zero.mp (sq_eq_zero_iff.mp
            ((mul_eq_zero.mp hr0).resolve_left hcr.ne'))))
    exact hr

/-- Strict positivity of the second derivative of $\varepsilon \mapsto \Phi[\alpha_\varepsilon]$
for distinct $\alpha \neq \beta \in \mathcal{M}(T, \bar\eta)$ and $\varepsilon \in [0, 1]$. -/
theorem costFunctional_secondDeriv_pos {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {α β : PeriodicStieltjes T} (hα : α T = T * ηBar) (hβ : β T = T * ηBar)
    (hne : α ≠ β) {ε : ℝ} (hε : ε ∈ Icc 0 1) :
    0 < ∫ t in (0 : ℝ)..T, w t * stateOpPathSecondDeriv T δ ηBar c α β ε t := by
  let K₀ : ℝ := (Real.exp ((ηBar + δ) * T) - 1)⁻¹ * Real.exp (-δ * T)
  have hK₀_pos : 0 < K₀ := mul_pos
    (inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (add_pos hη hδ) h.period_pos))))
    (Real.exp_pos _)
  obtain ⟨K₂, _, hK₂_bd⟩ := abs_stateOpPath_pow_le h hδ hη hα hβ ε 2
  have hint_R := mul_bdd_uIcc h.w_integrable
    ((stateOpPath_pow_aestronglyMeasurable h α β ε 2).mono_measure Measure.restrict_le_self)
    (B := K₂) fun t ht ↦ by
      rw [min_eq_left h.period_pos.le, max_eq_right h.period_pos.le] at ht
      simpa [stateOpPathSecondDeriv_def] using hK₂_bd ε ⟨by linarith, by linarith⟩ t ht
  have hle_int : K₀ * ∫ t in (0 : ℝ)..T,
        w t * ∫ r in (0 : ℝ)..T, c r * ((β r - α r) - (β t - α t)) ^ 2 ≤
      ∫ t in (0 : ℝ)..T, w t * stateOpPathSecondDeriv T δ ηBar c α β ε t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict h.period_pos.le
      ((w_mul_innerSq_intervalIntegrable h hα hβ).const_mul K₀) hint_R ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h.w_ae_nonneg] with t hwt ht
    have hce_sq := effortDiff_sq_mul_exp_intervalIntegrable h.period_pos hδ h α β (β t - α t) 0
    simp only [sub_zero] at hce_sq
    have hle_in : ∫ r in (0 : ℝ)..T, c r * ((β r - α r) - (β t - α t)) ^ 2 ≤
        ∫ r in (0 : ℝ)..T, c r * Real.exp (δ * r) * ((β r - α r) - (β t - α t)) ^ 2 := by
      refine intervalIntegral.integral_mono_ae_restrict h.period_pos.le
        (effortDiff_pow_intervalIntegrable α β (h.c_intervalIntegrable 0 T) (β t - α t) 2)
        hce_sq ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [h.c_ae_nonneg] with r hcr hr
      nlinarith [Real.one_le_exp (mul_nonneg hδ.le hr.1),
        mul_nonneg hcr (sq_nonneg ((β r - α r) - (β t - α t)))]
    have hlow := (mul_le_mul_of_nonneg_left hle_in hK₀_pos.le).trans
      (stateOpPathSecondDeriv_ge_exp h hδ hη hα hβ hε ht)
    rw [← mul_assoc, mul_comm K₀ (w t), mul_assoc]; exact mul_le_mul_of_nonneg_left hlow hwt
  have hnn_int : 0 ≤ ∫ t in (0 : ℝ)..T,
      w t * ∫ r in (0 : ℝ)..T, c r * ((β r - α r) - (β t - α t)) ^ 2 :=
    intervalIntegral.integral_nonneg_of_ae h.period_pos.le (h.w_ae_nonneg.mono fun t hwt ↦
      mul_nonneg hwt (intervalIntegral.integral_nonneg_of_ae h.period_pos.le
        (h.c_ae_nonneg.mono fun r hcr ↦ mul_nonneg hcr (sq_nonneg _))))
  rcases hnn_int.eq_or_lt with h0 | hpos_int
  · exact absurd (secondDeriv_zero_imp_eq h hα hβ h0.symm) hne
  · exact (mul_pos hK₀_pos hpos_int).trans_le hle_int

private lemma strictMonoOn_deriv_costFunctional_path {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {α β : PeriodicStieltjes T} (hα : α T = T * ηBar) (hβ : β T = T * ηBar) (hne : α ≠ β) :
    StrictMonoOn (fun ε ↦ ∫ t in (0 : ℝ)..T, w t * stateOpPathDeriv T δ ηBar c α β ε t)
      (Icc 0 1) := by
  have hφ' := hasDerivAt_deriv_costFunctional_effortPath h hδ hη hα hβ
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (continuous_iff_continuousAt.mpr fun ε ↦ (hφ' ε).continuousAt).continuousOn fun ε hε ↦ ?_
  rw [(hφ' ε).deriv, interior_Icc] at *
  exact costFunctional_secondDeriv_pos h hδ hη hα hβ hne (Ioo_subset_Icc_self hε)

/-- Strict convexity of $\varepsilon \mapsto \Phi[\alpha_\varepsilon]$ on $[0, 1]$ for distinct
$\alpha \neq \beta \in \mathcal{M}(T, \bar\eta)$. -/
theorem strictConvex_costFunctional_path {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {α β : PeriodicStieltjes T} (hα : α T = T * ηBar) (hβ : β T = T * ηBar)
    (hne : α ≠ β) :
    StrictConvexOn ℝ (Icc 0 1) (fun ε ↦ costFunctional T δ ηBar c w (effortPath α β ε)) := by
  have hφ := hasDerivAt_costFunctional_effortPath h hδ hη hα hβ
  exact ((strictMonoOn_deriv_costFunctional_path h hδ hη hα hβ hne).mono interior_subset |>.congr
    (fun ε _ ↦ (hφ ε).deriv.symm)).strictConvexOn_of_deriv (convex_Icc 0 1)
    (continuous_iff_continuousAt.mpr fun ε ↦ (hφ ε).continuousAt).continuousOn

/-- Strict convexity inequality: for $\alpha \neq \beta \in
\mathcal{M}(T, \bar\eta)$ and $\varepsilon \in (0, 1)$,
$\Phi[(1 - \varepsilon)\alpha + \varepsilon\beta] < (1 - \varepsilon)\Phi[\alpha] +
\varepsilon\Phi[\beta]$. -/
theorem costFunctional_convexComb_lt {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {α β : PeriodicStieltjes T} (hα : α T = T * ηBar) (hβ : β T = T * ηBar)
    (hne : α ≠ β) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    costFunctional T δ ηBar c w (PeriodicStieltjes.convexComb ε hε0.le hε1.le α β) <
      (1 - ε) * costFunctional T δ ηBar c w α + ε * costFunctional T δ ηBar c w β := by
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add,
    effortPath_eq_convexComb α β hε0.le hε1.le, effortPath_zero, effortPath_one] using
    (strictConvex_costFunctional_path h hδ hη hα hβ hne).2
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_ne_one (sub_pos.mpr hε1) hε0 (by ring)

/-- Strict monotonicity of the cost along `effortPath α β` when $\alpha \neq \beta$ and the right
derivative at $0$ is nonnegative. -/
theorem costFunctional_effortPath_strictMono_of_deriv_nonneg {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {α β : PeriodicStieltjes T} (hα : α T = T * ηBar) (hβ : β T = T * ηBar)
    (hne : α ≠ β)
    (hderiv0 : 0 ≤ ∫ t in (0 : ℝ)..T, w t * stateOpPathDeriv T δ ηBar c α β 0 t) :
    costFunctional T δ ηBar c w α < costFunctional T δ ηBar c w β := by
  have hφ := hasDerivAt_costFunctional_effortPath h hδ hη hα hβ
  have hmono' := strictMonoOn_deriv_costFunctional_path h hδ hη hα hβ hne
  simpa only [effortPath_zero, effortPath_one] using
    (strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (continuous_iff_continuousAt.mpr fun ε ↦ (hφ ε).continuousAt).continuousOn fun ε hε ↦ by
        rw [(hφ ε).deriv]; rw [interior_Icc] at hε
        exact hderiv0.trans_lt (hmono' ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hε) hε.1))
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one

/-! ### Pointwise convergence and Helly regularization (repaired `\label{lemma:pc}`) -/

namespace PeriodicStieltjes

private lemma rightLim_add_period {T ηBar : ℝ} (β : ℝ → ℝ) (hmono : Monotone β)
    (hper : ∀ t, β (t + T) = β t + T * ηBar) (t : ℝ) :
    rightLim β (t + T) = rightLim β t + T * ηBar :=
  tendsto_nhds_unique ((hmono.tendsto_rightLim (t + T)).comp (tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_add_const T).continuousAt.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs ↦ by simp only [mem_Ioi] at hs ⊢; linarith⟩))
    (((hmono.tendsto_rightLim t).add_const (T * ηBar)).congr fun s ↦ (hper s).symm)

/-- Right-continuous normalization $t \mapsto \beta(t+) - \beta(0+)$ of a monotone function
$\beta : \mathbb{R} \to \mathbb{R}$ satisfying $\beta(t + T) = \beta(t) + T\bar\eta$, producing an
element of $\mathcal{M}(T, \bar\eta)$. -/
def rightNormalize {T ηBar : ℝ} (hT : 0 < T) (β : ℝ → ℝ) (hmono : Monotone β)
    (hper : ∀ t, β (t + T) = β t + T * ηBar) : PeriodicStieltjes T where
  toStieltjes :=
    { toFun := fun t ↦ rightLim β t - rightLim β 0
      mono' := fun _ _ hab ↦ sub_le_sub_right (hmono.rightLim hab) _
      right_continuous' := fun t ↦
        (continuousWithinAt_rightLim_Ici (hmono.tendsto_rightLim t)).sub_const _ }
  apply_zero' := by simp
  add_period' := fun t ↦ by
    have _ := hT
    change rightLim β (t + T) - rightLim β 0 =
      (rightLim β t - rightLim β 0) + (rightLim β T - rightLim β 0)
    have hT0 := rightLim_add_period β hmono hper 0
    rw [zero_add] at hT0; rw [rightLim_add_period β hmono hper t, hT0]; ring

@[simp] lemma rightNormalize_apply {T ηBar : ℝ} (hT : 0 < T) (β : ℝ → ℝ) (hmono : Monotone β)
    (hper : ∀ t, β (t + T) = β t + T * ηBar) (t : ℝ) :
    rightNormalize hT β hmono hper t = rightLim β t - rightLim β 0 := by rfl

lemma rightNormalize_apply_period {T ηBar : ℝ} (hT : 0 < T) (β : ℝ → ℝ) (hmono : Monotone β)
    (hper : ∀ t, β (t + T) = β t + T * ηBar) :
    rightNormalize hT β hmono hper T = T * ηBar := by
  have hT0 := rightLim_add_period β hmono hper 0
  rw [zero_add] at hT0; rw [rightNormalize_apply, hT0]; ring

lemma rightNormalize_ae_eq {T ηBar : ℝ} (hT : 0 < T) (β : ℝ → ℝ) (hmono : Monotone β)
    (hper : ∀ t, β (t + T) = β t + T * ηBar) :
    (rightNormalize hT β hmono hper : ℝ → ℝ) =ᵐ[volume] fun t ↦ β t - rightLim β 0 := by
  have hnull : volume {x : ℝ | ¬ ContinuousAt β x} = 0 :=
    hmono.countable_not_continuousAt.measure_zero volume
  have hrl : rightLim β =ᵐ[volume] β := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    exact fun hc ↦ hx (rightLim_eq_of_tendsto hc.continuousWithinAt)
  filter_upwards [hrl] with t ht; rw [rightNormalize_apply, ht]

end PeriodicStieltjes

private lemma costFunctional_rightNormalize_eq {T δ ηBar : ℝ} (hT : 0 < T)
    (c w : ℝ → ℝ) (β : ℝ → ℝ) (hmono : Monotone β)
    (hper : ∀ t, β (t + T) = β t + T * ηBar) :
    costFunctional T δ ηBar c w (PeriodicStieltjes.rightNormalize hT β hmono hper) =
      costFunctional T δ ηBar c w β := by
  let α := PeriodicStieltjes.rightNormalize hT β hmono hper; let k := Function.rightLim β 0
  have hae := PeriodicStieltjes.rightNormalize_ae_eq hT β hmono hper
  have hi : ∀ a b, ∫ r in a..b, c r * Real.exp (α r + δ * r) =
      Real.exp (-k) * ∫ r in a..b, c r * Real.exp (β r + δ * r) := fun a b ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (hae.mono fun r hr _ ↦ ?_)
    rw [hr, show β r - k + δ * r = -k + (β r + δ * r) by ring, Real.exp_add]; ring
  rw [costFunctional_def, costFunctional_def]
  refine intervalIntegral.integral_congr_ae (hae.mono fun t ht _ ↦ ?_)
  have hexp : Real.exp k * Real.exp (-k) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [stateOp_def, stateOp_def, ht, hi 0 t, hi t T,
    show -(β t - k) - δ * t = k + (-(β t) - δ * t) by ring, Real.exp_add]
  linear_combination (w t * (Real.exp (-(β t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
    ((∫ r in (0 : ℝ)..t, c r * Real.exp (β r + δ * r)) +
      Real.exp (-(ηBar + δ) * T) * ∫ r in t..T, c r * Real.exp (β r + δ * r)))) * hexp

private lemma tendsto_integral_mul_of_bdd {a b M : ℝ} (hab : a ≤ b) {g G : ℝ → ℝ}
    {f : ℕ → ℝ → ℝ} (hg : IntervalIntegrable g volume a b)
    (hf_m : ∀ n, AEStronglyMeasurable (f n) (volume.restrict (Ioc a b)))
    (hf_bd : ∀ n, ∀ r ∈ Ioc a b, |f n r| ≤ M)
    (hf_tend : ∀ r ∈ Ioc a b, Tendsto (fun n ↦ f n r) atTop (𝓝 (G r))) :
    Tendsto (fun n ↦ ∫ r in a..b, g r * f n r) atTop (𝓝 (∫ r in a..b, g r * G r)) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun r ↦ M * |g r|)
    (fun n ↦ hg.1.aestronglyMeasurable.mul (hf_m n)) (hg.1.abs.const_mul M)
    (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hf_bd n r hr) (abs_nonneg _))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ tendsto_const_nhds.mul (hf_tend r hr))

/-- Pointwise convergence and Helly regularization (repaired `\label{lemma:pc}`): if a sequence of
profiles $\alpha_n \in \mathcal{M}(T, \bar\eta)$ converges pointwise to $\beta$, then $\beta$ is
monotone and quasi-periodic, its right-continuous normalization belongs to
$\mathcal{M}(T, \bar\eta)$, and $\Phi[\alpha_n] \to \Phi[\mathrm{rightNormalize}(\beta)] =
\Phi[\beta]$. -/
theorem tendsto_costFunctional_of_tendsto_pointwise {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {α : ℕ → PeriodicStieltjes T} {β : ℝ → ℝ} (hα : ∀ n, α n T = T * ηBar)
    (htend : ∀ t, Tendsto (fun n ↦ α n t) atTop (𝓝 (β t))) :
    ∃ (hmono : Monotone β) (hper : ∀ t, β (t + T) = β t + T * ηBar),
      Tendsto (fun n ↦ costFunctional T δ ηBar c w (α n)) atTop
        (𝓝 (costFunctional T δ ηBar c w
          (PeriodicStieltjes.rightNormalize h.period_pos β hmono hper))) ∧
      Tendsto (fun n ↦ costFunctional T δ ηBar c w (α n)) atTop
        (𝓝 (costFunctional T δ ηBar c w β)) := by
  have hmono : Monotone β := fun x y hxy ↦
    le_of_tendsto_of_tendsto (htend x) (htend y) (Eventually.of_forall fun n ↦ (α n).mono hxy)
  have hper : ∀ t, β (t + T) = β t + T * ηBar := fun t ↦
    tendsto_nhds_unique (htend (t + T))
      (((htend t).add_const (T * ηBar)).congr fun n ↦ by rw [(α n).add_period, hα n])
  have hint : ∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b →
      Tendsto (fun n ↦ ∫ r in a..b, c r * Real.exp (α n r + δ * r)) atTop
        (𝓝 (∫ r in a..b, c r * Real.exp (β r + δ * r))) := fun a b ha hb hab ↦
    tendsto_integral_mul_of_bdd hab (h.c_intervalIntegrable a b)
      (fun n ↦ (Real.continuous_exp.measurable.comp
        ((α n).mono.measurable.add (measurable_id.const_mul δ))).aestronglyMeasurable)
      (M := Real.exp ((ηBar + δ) * T))
      (fun n r hr ↦ by
        have hr_mem : r ∈ Icc 0 T := ⟨ha.1.trans hr.1.le, hr.2.trans hb.2⟩
        have hαr := ((α n).le_apply_period_of_mem_Icc hr_mem).2.trans_eq (hα n)
        rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by nlinarith [hr_mem.2]))
      (fun r _ ↦ (Real.continuous_exp.tendsto _).comp ((htend r).add_const (δ * r)))
  have hcost_tend : Tendsto (fun n ↦ costFunctional T δ ηBar c w (α n)) atTop
      (𝓝 (costFunctional T δ ηBar c w β)) := by
    simp only [costFunctional_def]
    refine tendsto_integral_mul_of_bdd h.period_pos.le h.w_integrable
      (fun n ↦ (stateOp_aestronglyMeasurable h.period_pos h.c_periodic h.c_integrable
        (α n)).mono_measure Measure.restrict_le_self)
      (M := (∫ r in (0 : ℝ)..T, c r) / (1 - Real.exp (-(ηBar + δ) * T)))
      (fun n t ht ↦ ?_) fun t ht ↦ ?_
    · have hm := Ioc_subset_Icc_self ht
      rw [abs_of_nonneg (stateOp_nonneg h.period_pos hδ hη h.c_ae_nonneg hm)]
      exact stateOp_le_bound h.period_pos hδ hη h.c_integrable h.c_ae_nonneg (α n) (hα n) hm
    · have hm := Ioc_subset_Icc_self ht
      have hE := (((Real.continuous_exp.tendsto _).comp
        ((htend t).neg.sub_const (δ * t))).div_const (1 - Real.exp (-(ηBar + δ) * T)))
      simpa only [stateOp_def, Function.comp_apply] using
        hE.mul ((hint 0 t ⟨le_rfl, h.period_pos.le⟩ hm hm.1).add
          ((hint t T hm ⟨h.period_pos.le, le_rfl⟩ hm.2).const_mul _))
  refine ⟨hmono, hper, ?_, hcost_tend⟩
  rwa [costFunctional_rightNormalize_eq h.period_pos c w β hmono hper]

/-! ### Existence and uniqueness of the optimizer -/

/-- Existence and uniqueness of the optimal effort profile: under
`IsExistenceData T c w` with $\delta > 0$ and $\bar\eta > 0$, there exists a unique
$\alpha_{\mathrm{opt}} \in \mathcal{M}(T, \bar\eta)$ minimizing $\Phi$. -/
theorem existsUnique_optimal {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    ∃! α : PeriodicStieltjes T, IsOptimal T δ ηBar c w α := by
  let S : Set ℝ := {v | ∃ α : PeriodicStieltjes T, α T = T * ηBar ∧
    costFunctional T δ ηBar c w α = v}
  let α₀ := PeriodicStieltjes.effortFromDensity h.period_pos (fun _ ↦ ηBar)
    (fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ hη.le) intervalIntegrable_const
  have hα₀ : α₀ T = T * ηBar := by
    rw [PeriodicStieltjes.effortFromDensity_apply h.period_pos (fun _ ↦ ηBar)
      (fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ hη.le) intervalIntegrable_const T,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hS_ne : S.Nonempty := ⟨costFunctional T δ ηBar c w α₀, α₀, hα₀, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨α, hα_eq, hv⟩ ↦ by
    rw [← hv, costFunctional_def]
    exact intervalIntegral.integral_nonneg_of_ae h.period_pos.le (h.w_ae_nonneg.mono fun t hwt ↦
      mul_nonneg hwt (stateOp_nonneg_all h.period_pos hδ hη h.c_periodic h.c_integrable
        h.c_ae_nonneg α hα_eq t))⟩
  obtain ⟨u, _, hu_tend, hu_mem⟩ := exists_seq_tendsto_sInf hS_ne hS_bdd
  choose α hα_spec using (hu_mem : ∀ n, ∃ α : PeriodicStieltjes T,
    α T = T * ηBar ∧ costFunctional T δ ηBar c w α = u n)
  have hα_per : ∀ n, α n T = T * ηBar := fun n ↦ (hα_spec n).1
  have hB : ∀ t : ℝ, ∃ M : ℝ, ∀ n : ℕ, |(α n : ℝ → ℝ) t| ≤ M := fun t ↦ by
    obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico h.period_pos t 0
    have hmem := Ico_subset_Icc_self (by simpa [zsmul_eq_mul] using hk.1)
    refine ⟨T * ηBar + |(k : ℝ)| * (T * ηBar), fun n ↦ ?_⟩
    rw [show (α n) t = (α n) (t + (k : ℝ) * T) - (k : ℝ) * (T * ηBar) by
      rw [(α n).add_zsmul_period, hα_per n]; ring]
    refine (abs_sub _ _).trans (add_le_add (((α n).abs_le_of_mem_Icc hmem).trans_eq (hα_per n))
      ?_)
    rw [abs_mul, abs_of_pos (mul_pos h.period_pos hη)]
  obtain ⟨φ, β, hφ, _, htend_sub⟩ :=
    Monotone.exists_subseq_tendsto_of_pointwise_bound (fun n ↦ (α n).mono) hB
  obtain ⟨hmono, hper, hlim_norm, _⟩ :=
    tendsto_costFunctional_of_tendsto_pointwise h hδ hη (fun k ↦ hα_per (φ k)) htend_sub
  let α_opt := PeriodicStieltjes.rightNormalize h.period_pos β hmono hper
  have hα_opt_per : α_opt T = T * ηBar :=
    PeriodicStieltjes.rightNormalize_apply_period h.period_pos β hmono hper
  have hcost_opt : costFunctional T δ ηBar c w α_opt = sInf S := tendsto_nhds_unique hlim_norm
    ((hu_tend.congr (fun n ↦ (hα_spec n).2.symm)).comp hφ.tendsto_atTop)
  refine ⟨α_opt, (isOptimal_iff T δ ηBar c w α_opt).mpr ⟨hα_opt_per, fun α' hα' ↦ by
    rw [hcost_opt]; exact csInf_le hS_bdd ⟨α', hα', rfl⟩⟩, fun α' hα'_opt ↦ ?_⟩
  dsimp only at hα'_opt; rw [isOptimal_iff] at hα'_opt; by_contra hne
  let γ := PeriodicStieltjes.convexComb (1 / 2) (by norm_num) (by norm_num) α_opt α'
  have hγ_per : γ T = T * ηBar := PeriodicStieltjes.convexComb_apply_period (1 / 2)
    (by norm_num) (by norm_num) hα_opt_per hα'_opt.1
  have hlt := costFunctional_convexComb_lt h hδ hη hα_opt_per hα'_opt.1 (Ne.symm hne)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hle1 : costFunctional T δ ηBar c w α_opt ≤ costFunctional T δ ηBar c w γ :=
    hcost_opt.trans_le (csInf_le hS_bdd ⟨γ, hγ_per, rfl⟩)
  have hle3 : costFunctional T δ ηBar c w α_opt ≤ costFunctional T δ ηBar c w α' :=
    hcost_opt.trans_le (csInf_le hS_bdd ⟨α', hα'_opt.1, rfl⟩)
  linarith [hα'_opt.2 α_opt hα_opt_per]

/-- The unique optimal cumulative effort profile
$\alpha_{\mathrm{opt}} \in \mathcal{M}(T, \bar\eta)$ under `IsExistenceData`. -/
noncomputable def optControl (T δ ηBar : ℝ) (c w : ℝ → ℝ)
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) : PeriodicStieltjes T :=
  (existsUnique_optimal h hδ hη).exists.choose

theorem optControl_isOptimal {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    IsOptimal T δ ηBar c w (optControl T δ ηBar c w h hδ hη) :=
  (existsUnique_optimal h hδ hη).exists.choose_spec

theorem optControl_apply_period {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    optControl T δ ηBar c w h hδ hη T = T * ηBar :=
  ((isOptimal_iff T δ ηBar c w _).mp (optControl_isOptimal h hδ hη)).1

theorem optControl_unique {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {α : PeriodicStieltjes T} (hα : IsOptimal T δ ηBar c w α) :
    α = optControl T δ ηBar c w h hδ hη :=
  (existsUnique_optimal h hδ hη).unique hα (optControl_isOptimal h hδ hη)

end Papers.arxiv_2502_06267
