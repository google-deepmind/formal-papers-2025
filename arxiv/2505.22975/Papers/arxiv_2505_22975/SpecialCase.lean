module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Goldstein, Piotr Hajłasz,
   "$C^2$-Lusin approximation of convex functions: one variable case",
   arXiv:2505.22975 (v2), https://arxiv.org/abs/2505.22975v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Calculus.C11ToC2
import PaperLib.Analysis.Calculus.WhitneyOneDim
import PaperLib.Analysis.Convex.C11Lusin
import PaperLib.Analysis.Convex.HermiteConvex
import PaperLib.Analysis.Real.IntervalComponents
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_22975.SpecialInterpolant
import Papers.arxiv_2505_22975.Splicing

/-!
# Bounded-Interval $C^2$-Lusin Approximation of Convex Functions (Special Case)

This module formalizes the bounded-interval special case in Section 2.1 ("Proof of
a special case") of Paweł Goldstein and Piotr Hajłasz, *"$C^2$-Lusin approximation of convex
functions: one variable case"* (`arXiv:2505.22975v2`), proved under standard Lean axioms:

1. **Perfect $C^2$ hull extraction**: starting from the one-dimensional $C^{1,1}$-Lusin
   approximation `f₁` of `f` on `(a, b)`, Egorov–Lusin second-order regularity extraction, curvature
   dichotomy (`h = 0` or `h ≥ δ`), perfect-kernel pruning `E ⊆ (a, b)`, and $C^2$-Lusin extension
   `u₁` matching `(f₁, f₁', f₁'')` on `E` and extended quadratically outside `[α, β]`.
2. **Pre-splicing convexification on positive-curvature components**: on complementary open
   intervals `(c.fst, c.snd)` of `(α, β) \ E` where `(h(c.fst), h(c.snd)) ≠ (0, 0)`, the finitely
   many components where `u₁''` takes negative values are replaced by $C^2$ convex Hermite
   interpolants, producing a global $C^2$ function `u` that agrees with `(f₁, f₁', f₁'')` on `E`
   and satisfies `u'' ≥ 0` outside the zero-curvature complementary intervals `[a_i i, b_i i]`.
3. **Tent-density interpolation and splicing (`lemmaT9_perfect`, `lemmaT9`)**: on the remaining
   complementary intervals `[a_i i, b_i i]` where `h(a_i i) = h(b_i i) = 0`, the tent-density
   interpolants `u_i i := specialInterpolant (a_i i) (b_i i) ...` satisfy the local convexity and
   endpoint matching conditions by `lemmaT5`, converge to `u` in $C^2$ sup-norm along
   `Filter.cofinite` by `corollaryT6`, and splice via `lemmaT8_univ` into a globally $C^2$,
   globally convex function `g` agreeing with `f` (and `deriv f` at differentiable points) on `E`.

## Main declarations

* `Papers.arxiv_2505_22975.lemmaT9_perfect`, `Papers.arxiv_2505_22975.lemmaT9`.
* `Papers.arxiv_2505_22975.lemmaT9_nonvacuity`.

## Source correspondence

Corresponds to `GHN_v3_May_2025.tex`, Section 2.1:
* `\label{T9}`: `Papers.arxiv_2505_22975.lemmaT9_perfect`, `Papers.arxiv_2505_22975.lemmaT9`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2505_22975

/-! ### 1. Elementary Calculus and Patching Helpers -/

private lemma contDiff_two_continuous_deriv2 {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (deriv^[2] v) :=
  ((contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ ((1 : ℕ∞ω) + 1) v from hv)).2.2).continuous_deriv (by simp)

private lemma secant_mem_Ioo_of_deriv_lt {p q : ℝ} (hpq : p < q) {f₁ : ℝ → ℝ}
    (hf₁ : Differentiable ℝ f₁) (hg₁_cont : Continuous (deriv f₁))
    (hg₁_mono : Monotone (deriv f₁)) (hlt : deriv f₁ p < deriv f₁ q) :
    f₁ q - f₁ p - deriv f₁ p * (q - p) ∈ Set.Ioo 0 ((deriv f₁ q - deriv f₁ p) * (q - p)) := by
  set g₁ := deriv f₁
  have hftc : ∫ t in p..q, g₁ t = f₁ q - f₁ p :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hf₁ t).hasDerivAt)
      (hg₁_cont.intervalIntegrable p q)
  have hlow : ∫ t in p..q, (g₁ t - g₁ p) = f₁ q - f₁ p - g₁ p * (q - p) := by
    rw [intervalIntegral.integral_sub (hg₁_cont.intervalIntegrable p q) (by simp), hftc]
    simp [mul_comm]
  have hhigh : ∫ t in p..q, (g₁ q - g₁ t) =
      (g₁ q - g₁ p) * (q - p) - (f₁ q - f₁ p - g₁ p * (q - p)) := by
    rw [intervalIntegral.integral_sub (by simp) (hg₁_cont.intervalIntegrable p q), hftc]
    simp [mul_comm]; ring
  refine ⟨hlow ▸ intervalIntegral.integral_pos hpq (hg₁_cont.sub continuous_const).continuousOn
    (fun t ht ↦ sub_nonneg.mpr (hg₁_mono ht.1.le)) ⟨q, ⟨hpq.le, le_rfl⟩, sub_pos.mpr hlt⟩, ?_⟩
  have hpos2 : 0 < ∫ t in p..q, (g₁ q - g₁ t) :=
    intervalIntegral.integral_pos hpq (continuous_const.sub hg₁_cont).continuousOn
      (fun t ht ↦ sub_nonneg.mpr (hg₁_mono ht.2)) ⟨p, ⟨le_rfl, hpq.le⟩, sub_pos.mpr hlt⟩
  linarith

private lemma patch_diff_spec {p q : ℝ} (hpq : p < q) {w u₁ : ℝ → ℝ}
    (hw_cd : ContDiff ℝ 2 w) (hu₁_cd : ContDiff ℝ 2 u₁)
    (h0 : w p = u₁ p) (h1 : deriv w p = deriv u₁ p) (h2 : deriv^[2] w p = deriv^[2] u₁ p)
    (hc0 : w q = u₁ q) (hc1 : deriv w q = deriv u₁ q) (hc2 : deriv^[2] w q = deriv^[2] u₁ q) :
    let v := Real.patchIcc p q 0 (fun x ↦ w x - u₁ x)
    ContDiff ℝ 2 v ∧
      (∀ x ∈ Set.Icc p q,
        deriv v x = deriv w x - deriv u₁ x ∧ deriv^[2] v x = deriv^[2] w x - deriv^[2] u₁ x) ∧
      (∀ x ∉ Set.Ioo p q, v x = 0 ∧ deriv v x = 0 ∧ deriv^[2] v x = 0) := by
  intro v
  have hd1 : ∀ z, HasDerivAt (fun x ↦ w x - u₁ x) (deriv w z - deriv u₁ z) z := fun z ↦
    (hw_cd.differentiable (by norm_num) z).hasDerivAt.sub
      (hu₁_cd.differentiable (by norm_num) z).hasDerivAt
  have hd2 : ∀ z, HasDerivAt (deriv (fun x ↦ w x - u₁ x))
      (deriv^[2] w z - deriv^[2] u₁ z) z := fun z ↦
    ((hw_cd.differentiable_deriv_two z).hasDerivAt.sub
      (hu₁_cd.differentiable_deriv_two z).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (hd1 t).deriv)
  have h0d2 : ∀ z : ℝ, deriv (deriv (0 : ℝ → ℝ)) z = 0 := fun z ↦ by
    have h00 : deriv (0 : ℝ → ℝ) = fun _ ↦ 0 := funext fun _ ↦ by simp
    rw [h00, deriv_const]
  have hv_cd : ContDiff ℝ 2 v :=
    Real.contDiff_two_patchIcc_of_contDiff hpq contDiff_const (hw_cd.sub hu₁_cd)
      (by simp [h0]) (by rw [(hd1 p).deriv]; simp [h1])
      (by change deriv (deriv (fun x ↦ w x - u₁ x)) p = deriv (deriv (0 : ℝ → ℝ)) p
          rw [(hd2 p).deriv, h0d2 p, sub_eq_zero]; exact h2)
      (by simp [hc0]) (by rw [(hd1 q).deriv]; simp [hc1])
      (by change deriv (deriv (fun x ↦ w x - u₁ x)) q = deriv (deriv (0 : ℝ → ℝ)) q
          rw [(hd2 q).deriv, h0d2 q, sub_eq_zero]; exact hc2)
  have heq_Ioo : Set.EqOn (deriv v) (fun z ↦ deriv w z - deriv u₁ z) (Set.Ioo p q) := fun z hz ↦
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) fun t ht ↦
      Real.patchIcc_of_mem (Set.Ioo_subset_Icc_self ht)).deriv.eq_of_nhds.trans (hd1 z).deriv
  have heq2_Ioo : Set.EqOn (deriv^[2] v) (fun z ↦ deriv^[2] w z - deriv^[2] u₁ z) (Set.Ioo p q) :=
    fun z hz ↦ by
      change deriv (deriv v) z = deriv (deriv w) z - deriv (deriv u₁) z
      exact (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) heq_Ioo).deriv.eq_of_nhds.trans
        (((hw_cd.differentiable_deriv_two z).hasDerivAt.sub
          (hu₁_cd.differentiable_deriv_two z).hasDerivAt).deriv)
  have hcl : Set.Icc p q ⊆ closure (Set.Ioo p q) := by rw [closure_Ioo hpq.ne]
  have hv_Icc : ∀ x ∈ Set.Icc p q,
      deriv v x = deriv w x - deriv u₁ x ∧ deriv^[2] v x = deriv^[2] w x - deriv^[2] u₁ x :=
    fun x hx ↦
      ⟨(isClosed_eq (hv_cd.continuous_deriv (by norm_num))
          ((hw_cd.continuous_deriv (by norm_num)).sub
            (hu₁_cd.continuous_deriv (by norm_num)))).closure_subset_iff.mpr heq_Ioo (hcl hx),
       (isClosed_eq (contDiff_two_continuous_deriv2 hv_cd)
          ((contDiff_two_continuous_deriv2 hw_cd).sub
            (contDiff_two_continuous_deriv2 hu₁_cd))).closure_subset_iff.mpr heq2_Ioo (hcl hx)⟩
  refine ⟨hv_cd, hv_Icc, fun x hx ↦ ?_⟩
  by_cases hxIcc : x ∈ Set.Icc p q
  · rcases hxIcc.1.eq_or_lt with rfl | hpx
    · exact ⟨by simp [v, Real.patchIcc_of_mem hxIcc, h0],
        by rw [(hv_Icc p hxIcc).1, h1, sub_self], by rw [(hv_Icc p hxIcc).2, h2, sub_self]⟩
    · have hxq : x = q := le_antisymm hxIcc.2 (not_lt.mp fun hlt ↦ hx ⟨hpx, hlt⟩)
      subst hxq
      exact ⟨by simp [v, Real.patchIcc_of_mem hxIcc, hc0],
        by rw [(hv_Icc x hxIcc).1, hc1, sub_self], by rw [(hv_Icc x hxIcc).2, hc2, sub_self]⟩
  · have hsupp : ∀ z ∉ Set.Icc p q, v z = 0 := fun _ hz ↦ Real.patchIcc_of_notMem hz
    have hv1_out : ∀ z ∉ Set.Icc p q, deriv v z = 0 := fun z hz ↦ by
      rw [(Filter.eventuallyEq_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hz)
        hsupp).deriv.eq_of_nhds, deriv_const]
    refine ⟨hsupp x hxIcc, hv1_out x hxIcc, ?_⟩
    change deriv (deriv v) x = 0
    rw [(Filter.eventuallyEq_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hxIcc)
      hv1_out).deriv.eq_of_nhds, deriv_const]

private lemma integral_sub_mul_deriv_eq {p q : ℝ} {f₁ : ℝ → ℝ} {K : ℝ≥0}
    (hf₁_diff : Differentiable ℝ f₁) (hf₁_lip : LipschitzWith K (deriv f₁)) :
    f₁ q - f₁ p = deriv f₁ p * (q - p) + ∫ t in p..q, deriv (deriv f₁) t * (q - t) := by
  set g₁ : ℝ → ℝ := deriv f₁
  have hlip_f : LipschitzWith 1 (fun t : ℝ ↦ q - t) := fun u v ↦ by
    rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal (by
      rw [Real.dist_eq, Real.dist_eq, show (q - u) - (q - v) = -(u - v) by ring, abs_neg])
  have hac1 : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ q - t) p q :=
    (hlip_f.lipschitzOnWith.mono (Set.subset_univ _)).absolutelyContinuousOnInterval
  have hac2 : AbsolutelyContinuousOnInterval g₁ p q :=
    (hf₁_lip.lipschitzOnWith.mono (Set.subset_univ _)).absolutelyContinuousOnInterval
  have hibp := hac1.integral_mul_deriv_eq_deriv_mul hac2
  have hd_sub : (fun t ↦ deriv (fun u : ℝ ↦ q - u) t * g₁ t) = fun t ↦ -g₁ t := by
    ext t
    have hd : deriv (fun u : ℝ ↦ q - u) t = -1 := ((hasDerivAt_id' t).const_sub q).deriv
    rw [hd]; ring
  have hint_g : ∫ t in p..q, -g₁ t = -(f₁ q - f₁ p) := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hf₁_diff t).hasDerivAt) (hf₁_lip.continuous.intervalIntegrable p q)]
  have hcomm : (∫ t in p..q, deriv g₁ t * (q - t)) = ∫ t in p..q, (q - t) * deriv g₁ t :=
    intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  rw [hd_sub, hint_g, sub_self, zero_mul] at hibp
  rw [hcomm, hibp]
  ring

private noncomputable def quadTaylor (u : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  u x₀ + deriv u x₀ * (x - x₀) + (1 / 2) * deriv^[2] u x₀ * (x - x₀) ^ 2

private lemma quadTaylor_spec (u : ℝ → ℝ) (x₀ : ℝ) :
    ContDiff ℝ 2 (quadTaylor u x₀) ∧ quadTaylor u x₀ x₀ = u x₀ ∧
      deriv (quadTaylor u x₀) x₀ = deriv u x₀ ∧
      ∀ x, deriv^[2] (quadTaylor u x₀) x = deriv^[2] u x₀ := by
  have hq_d : ∀ x, HasDerivAt (quadTaylor u x₀) (deriv u x₀ + deriv^[2] u x₀ * (x - x₀)) x :=
    fun x ↦ by
      unfold quadTaylor
      have hlin := (hasDerivAt_id' x).sub_const x₀
      convert ((hasDerivAt_const x (u x₀)).add (hlin.const_mul (deriv u x₀))).add
        ((hlin.pow 2).const_mul ((1 / 2) * deriv^[2] u x₀)) using 1
      ring
  have hq_d2 : ∀ x, deriv^[2] (quadTaylor u x₀) x = deriv^[2] u x₀ := fun x ↦ by
    have hfun : deriv (quadTaylor u x₀) = fun z ↦ deriv u x₀ + deriv^[2] u x₀ * (z - x₀) :=
      funext fun z ↦ (hq_d z).deriv
    change deriv (deriv (quadTaylor u x₀)) x = deriv^[2] u x₀
    rw [hfun]
    have h1 := ((hasDerivAt_const x (deriv u x₀)).add
      (((hasDerivAt_id' x).sub_const x₀).const_mul (deriv^[2] u x₀))).deriv
    simp only [zero_add, mul_one] at h1
    exact h1
  refine ⟨by unfold quadTaylor; fun_prop, by simp [quadTaylor], ?_, hq_d2⟩
  have h1 := (hq_d x₀).deriv
  simp only [sub_self, mul_zero, add_zero] at h1
  exact h1

/-! ### 2. Perfect $C^2$ Hull and Pre-Splicing Convexification -/

private structure PerfectC2Hull (a b : ℝ) (f : ℝ → ℝ) where
  f₁ : ℝ → ℝ
  K : ℝ≥0
  u₁ : ℝ → ℝ
  E : Set ℝ
  α : ℝ
  β : ℝ
  δ : ℝ
  hf₁_diff : Differentiable ℝ f₁
  hf₁_lip : LipschitzWith K (deriv f₁)
  hg₁_mono : Monotone (deriv f₁)
  hh_nonneg : ∀ x, 0 ≤ deriv (deriv f₁) x
  hh_int : ∀ u v : ℝ, IntervalIntegrable (deriv (deriv f₁)) volume u v
  hh_ftc : ∀ u v : ℝ, ∫ t in u..v, deriv (deriv f₁) t = deriv f₁ v - deriv f₁ u
  hδ_pos : 0 < δ
  hE_sub_Ioo : E ⊆ Set.Ioo a b
  hE_compact : IsCompact E
  hE_perf : ∀ x ∈ E, ∀ r > 0, ∃ y ∈ E, y ≠ x ∧ |y - x| < r
  hE_eq_f : ∀ x ∈ E, f₁ x = f x
  hE_curv : ∀ x ∈ E, deriv (deriv f₁) x = 0 ∨ δ ≤ deriv (deriv f₁) x
  hE_diff2 : ∀ x ∈ E, HasDerivAt (deriv f₁) (deriv (deriv f₁) x) x
  hE_cont2 : ContinuousOn (deriv (deriv f₁)) E
  hE_unif2 : ∀ η > 0, ∃ r > 0, ∀ x ∈ E, ∀ y : ℝ, |y - x| ≤ r →
    |deriv f₁ y - deriv f₁ x - deriv (deriv f₁) x * (y - x)| ≤ η * |y - x|
  hαβ : α < β
  hαE : α ∈ E
  hβE : β ∈ E
  hE_sub_Icc : E ⊆ Set.Icc α β
  hu₁_cd : ContDiff ℝ 2 u₁
  hu₁_eq_Icc : Set.EqOn u₁ f₁ E
  hu₁_deriv1_E : ∀ x ∈ E, deriv u₁ x = deriv f₁ x
  hu₁_deriv2_E : ∀ x ∈ E, deriv^[2] u₁ x = deriv (deriv f₁) x
  hu₁_left : ∀ x ≤ α, 0 ≤ deriv^[2] u₁ x
  hu₁_right : ∀ x, β ≤ x → 0 ≤ deriv^[2] u₁ x

private lemma exists_perfect_c2_hull {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : PerfectC2Hull a b f, volume (Set.Ioo a b \ H.E) < ENNReal.ofReal ε := by
  classical
  set ε' : ℝ := min ε ((b - a) / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by linarith)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ (b - a) / 2 := min_le_right _ _
  obtain ⟨f₁, K, hf₁_conv, hf₁_diff, hf₁_lip, hf₁_vol⟩ :=
    hf.exists_c11_lusin_oneDim hab (by positivity : 0 < ε' / 8)
  set g₁ : ℝ → ℝ := deriv f₁
  set h : ℝ → ℝ := deriv g₁
  have hg₁_mono : Monotone g₁ := fun x y hxy ↦ by
    have h1 := hf₁_conv.monotoneOn_rightDeriv (by simp) (by simp) hxy
    change derivWithin f₁ (Set.Ioi x) x ≤ derivWithin f₁ (Set.Ioi y) y at h1
    rwa [(hf₁_diff x).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x),
      (hf₁_diff y).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi y)] at h1
  have hh_nonneg : ∀ x : ℝ, 0 ≤ h x := fun _ ↦ Monotone.deriv_nonneg hg₁_mono
  have hh_meas : Measurable h := measurable_deriv g₁
  have hh_int : ∀ u v : ℝ, IntervalIntegrable h volume u v := fun u v ↦ by
    rcases le_total u v with _ | _
    · exact (hf₁_lip.lipschitzOnWith.mono
        (Set.subset_univ (Set.uIcc u v))).absolutelyContinuousOnInterval.intervalIntegrable_deriv
    · exact ((hf₁_lip.lipschitzOnWith.mono (Set.subset_univ
        (Set.uIcc v u))).absolutelyContinuousOnInterval.intervalIntegrable_deriv).symm
  have hh_ftc : ∀ u v : ℝ, ∫ t in u..v, h t = g₁ v - g₁ u := fun u v ↦ by
    rcases le_total u v with _ | _
    · exact (hf₁_lip.lipschitzOnWith.mono
        (Set.subset_univ (Set.uIcc u v))).absolutelyContinuousOnInterval.integral_deriv_eq_sub
    · rw [intervalIntegral.integral_symm, (hf₁_lip.lipschitzOnWith.mono
        (Set.subset_univ (Set.uIcc v u))).absolutelyContinuousOnInterval.integral_deriv_eq_sub,
        neg_sub]
  set F₄ : Set ℝ := Set.Ioo a b ∩ (fun x ↦ f x - f₁ x) ⁻¹' {0}
  have hF₄_meas : MeasurableSet F₄ := by
    have hsub : MeasurableSet (((Set.Ioo a b).domRestrict (fun x ↦ f x - f₁ x)) ⁻¹' {0}) :=
      (isClosed_singleton.preimage
        (continuousOn_iff_continuous_domRestrict.mp
          ((hf.continuousOn isOpen_Ioo).sub hf₁_diff.continuous.continuousOn))).measurableSet
    convert (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image.mpr hsub
    ext x; simp [F₄, sub_eq_zero, and_comm]
  have hF₄_vol : volume (Set.Ioo a b \ F₄) < ENNReal.ofReal (ε' / 8) := by
    have heq : Set.Ioo a b \ F₄ = {x ∈ Set.Ioo a b | f x ≠ f₁ x} := by
      ext x; simp [F₄, sub_eq_zero]
    rwa [heq]
  let S : ℕ → Set ℝ := fun j ↦ Set.Ioo a b ∩ h ⁻¹' Set.Ioo 0 (1 / ((j : ℝ) + 1))
  have hS_meas : ∀ j, MeasurableSet (S j) := fun j ↦
    measurableSet_Ioo.inter (hh_meas measurableSet_Ioo)
  have hS_anti : Antitone S := fun i j hij x ⟨hxab, hx0, hxi⟩ ↦
    ⟨hxab, hx0, hxi.trans_le (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1))⟩
  have hS_fin : volume (S 0) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_left)
  have hS_iInter : (⋂ j : ℕ, S j) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hx : x ∈ Set.Ioo a b
    · by_cases hx0 : 0 < h x
      · obtain ⟨j, hj⟩ := exists_nat_one_div_lt hx0
        exact ⟨j, fun hmem ↦ lt_asymm hmem.2.2 hj⟩
      · exact ⟨0, fun hmem ↦ hx0 hmem.2.1⟩
    · exact ⟨0, fun hmem ↦ hx hmem.1⟩
  have hS_tendsto : Tendsto (fun j ↦ volume (S j)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (fun j ↦ (hS_meas j).nullMeasurableSet) hS_anti
      ⟨0, hS_fin⟩
    rwa [hS_iInter, measure_empty] at h1
  obtain ⟨J, hJ⟩ := (ENNReal.tendsto_atTop_zero.mp hS_tendsto) (ENNReal.ofReal (ε' / 8))
    (ENNReal.ofReal_pos.mpr (by positivity))
  set δ : ℝ := 1 / ((J : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  set F₃ : Set ℝ := Set.Ioo a b ∩ h ⁻¹' ({0} ∪ Set.Ici δ)
  have hF₃_meas : MeasurableSet F₃ :=
    measurableSet_Ioo.inter (hh_meas ((measurableSet_singleton 0).union measurableSet_Ici))
  have hF₃_vol : volume (Set.Ioo a b \ F₃) ≤ ENNReal.ofReal (ε' / 8) := by
    have hsub : Set.Ioo a b \ F₃ ⊆ S J := fun x ⟨hxab, hxF₃⟩ ↦
      ⟨hxab, lt_of_le_of_ne (hh_nonneg x) (fun h0 ↦ hxF₃ ⟨hxab, Or.inl h0.symm⟩),
        by by_contra! hle; exact hxF₃ ⟨hxab, Or.inr hle⟩⟩
    exact (measure_mono hsub).trans (hJ J le_rfl)
  obtain ⟨K₀, hK₀_sub, hK₀_compact, hK₀_vol, hK₀_diff, hK₀_cont, hK₀_unif⟩ :=
    Real.exists_compact_c2_egorov_of_lipschitz_deriv a b hf₁_lip (by positivity : 0 < ε' / 8)
  obtain ⟨u, E_u, hu_cd, _, hEu_compact, _, hEu_vol, _, hu_eq_Eu⟩ :=
    Real.exists_contDiff_two_lusin_of_lipschitz_deriv a b hf₁_diff hf₁_lip
      (by positivity : 0 < ε' / 8)
  set A : Set ℝ := (K₀ ∩ E_u) ∩ (F₃ ∩ F₄)
  have hA_meas : MeasurableSet A :=
    (hK₀_compact.measurableSet.inter hEu_compact.measurableSet).inter (hF₃_meas.inter hF₄_meas)
  have hA_ne_top : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono ((Set.inter_subset_left.trans Set.inter_subset_left).trans hK₀_sub))
  obtain ⟨K₁, hK₁_sub, hK₁_compact, hK₁_vol⟩ :=
    hA_meas.exists_isCompact_sdiff_lt hA_ne_top
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε' / 4)).ne'
  set E : Set ℝ := Real.perfectKernel K₁
  have hE_sub_A : E ⊆ A := (Real.perfectKernel_subset K₁).trans hK₁_sub
  have hE_sub_K₀ : E ⊆ K₀ := fun x hx ↦ (hE_sub_A hx).1.1
  have hE_sub_Eu : E ⊆ E_u := fun x hx ↦ (hE_sub_A hx).1.2
  have hE_sub_F₃ : E ⊆ F₃ := fun x hx ↦ (hE_sub_A hx).2.1
  have hE_sub_F₄ : E ⊆ F₄ := fun x hx ↦ (hE_sub_A hx).2.2
  have hE_sub_Ioo : E ⊆ Set.Ioo a b := hE_sub_K₀.trans hK₀_sub
  have hE_compact : IsCompact E := Real.isCompact_perfectKernel hK₁_compact
  have hu_eq : ∀ x ∈ E, u x = f₁ x ∧ deriv u x = g₁ x ∧ deriv^[2] u x = h x :=
    fun x hx ↦ hu_eq_Eu x (hE_sub_Eu hx)
  have hE_vol : volume (Set.Ioo a b \ E) < ENNReal.ofReal ε' := by
    have hcov : Set.Ioo a b \ E ⊆
        (((Set.Ioo a b \ K₀) ∪ (Set.Ioo a b \ E_u)) ∪ ((Set.Ioo a b \ F₃) ∪ (Set.Ioo a b \ F₄))) ∪
          ((A \ K₁) ∪ (K₁ \ E)) := by
      intro x ⟨hxab, hxE⟩
      by_cases hxK₀ : x ∈ K₀
      · by_cases hxEu : x ∈ E_u
        · by_cases hxF₃ : x ∈ F₃
          · by_cases hxF₄ : x ∈ F₄
            · by_cases hxK₁ : x ∈ K₁
              · exact Or.inr (Or.inr ⟨hxK₁, hxE⟩)
              · exact Or.inr (Or.inl ⟨⟨⟨hxK₀, hxEu⟩, hxF₃, hxF₄⟩, hxK₁⟩)
            · exact Or.inl (Or.inr (Or.inr ⟨hxab, hxF₄⟩))
          · exact Or.inl (Or.inr (Or.inl ⟨hxab, hxF₃⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hxab, hxEu⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨hxab, hxK₀⟩))
    have h1 : (volume (Set.Ioo a b \ K₀) + volume (Set.Ioo a b \ E_u)) +
        (ENNReal.ofReal (ε' / 8) + volume (Set.Ioo a b \ F₄)) <
        (ENNReal.ofReal (ε' / 8) + ENNReal.ofReal (ε' / 8)) +
          (ENNReal.ofReal (ε' / 8) + ENNReal.ofReal (ε' / 8)) :=
      ENNReal.add_lt_add (ENNReal.add_lt_add hK₀_vol hEu_vol)
        (ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hF₄_vol)
    have h2 : volume ((A \ K₁) ∪ (K₁ \ E)) < ENNReal.ofReal (ε' / 4) := by
      have hu := measure_union_le (μ := volume) (A \ K₁) (K₁ \ E)
      rw [Real.volume_sdiff_perfectKernel_eq_zero K₁, add_zero] at hu
      exact hu.trans_lt hK₁_vol
    have hsum : volume (Set.Ioo a b \ E) ≤
        ((volume (Set.Ioo a b \ K₀) + volume (Set.Ioo a b \ E_u)) +
          (ENNReal.ofReal (ε' / 8) + volume (Set.Ioo a b \ F₄))) +
          volume ((A \ K₁) ∪ (K₁ \ E)) := by
      refine (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
      refine (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) ?_)
      exact (measure_union_le _ _).trans (add_le_add hF₃_vol le_rfl)
    have hsum_eq : ((ENNReal.ofReal (ε' / 8) + ENNReal.ofReal (ε' / 8)) +
        (ENNReal.ofReal (ε' / 8) + ENNReal.ofReal (ε' / 8))) +
        ENNReal.ofReal (ε' / 4) = ENNReal.ofReal (3 * ε' / 4) := by
      repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    exact (hsum.trans_lt ((ENNReal.add_lt_add h1 h2).trans_eq hsum_eq)).trans_le
      (ENNReal.ofReal_le_ofReal (by linarith))
  have hE_ne : E.Nonempty := by
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    rw [hnot, Set.sdiff_empty, Real.volume_Ioo] at hE_vol
    exact absurd hE_vol (not_lt.mpr (ENNReal.ofReal_le_ofReal (by linarith)))
  have hE_perf : ∀ x ∈ E, ∀ r > 0, ∃ y ∈ E, y ≠ x ∧ |y - x| < r := fun x hx r hr ↦ by
    obtain ⟨y, hy, hyne⟩ := Real.no_isolated_points_perfectKernel K₁ x hx r hr
    exact ⟨y, hy.2, hyne, abs_sub_lt_iff.mpr ⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩⟩
  set α : ℝ := sInf E
  set β : ℝ := sSup E
  have hαE : α ∈ E := hE_compact.sInf_mem hE_ne
  have hβE : β ∈ E := hE_compact.sSup_mem hE_ne
  have hE_sub_Icc : E ⊆ Set.Icc α β := fun x hx ↦
    ⟨csInf_le hE_compact.bddBelow hx, le_csSup hE_compact.bddAbove hx⟩
  have hαβ : α < β := by
    obtain ⟨y, hyE, hyne, _⟩ := hE_perf α hαE 1 one_pos
    exact lt_of_le_of_ne (hE_sub_Icc hyE).1 hyne.symm |>.trans_le (hE_sub_Icc hyE).2
  set qL := quadTaylor u α
  set qR := quadTaylor u β
  obtain ⟨hqL_cd, hqL_0, hqL_1, hqL_d2⟩ := quadTaylor_spec u α
  obtain ⟨hqR_cd, hqR_0, hqR_1, hqR_d2⟩ := quadTaylor_spec u β
  have hqL_2 : deriv^[2] qL α = deriv^[2] u α := hqL_d2 α
  have hqR_2 : deriv^[2] qR β = deriv^[2] u β := hqR_d2 β
  set uR : ℝ → ℝ := Real.patchIci β u qR
  have huR_cd : ContDiff ℝ 2 uR :=
    Real.contDiff_two_patchIci β hu_cd hqR_cd hqR_0 hqR_1 hqR_2
  have huR_ev : uR =ᶠ[nhds α] u :=
    Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hαβ)
      fun y hy ↦ Real.patchIci_of_le hy.le u qR
  have huR_0 : uR α = qL α := huR_ev.eq_of_nhds.trans hqL_0.symm
  have huR_1 : deriv uR α = deriv qL α := huR_ev.deriv.eq_of_nhds.trans hqL_1.symm
  have huR_2 : deriv^[2] uR α = deriv^[2] qL α := huR_ev.deriv.deriv.eq_of_nhds.trans hqL_2.symm
  set u₁ : ℝ → ℝ := Real.patchIci α qL uR
  have hu₁_cd : ContDiff ℝ 2 u₁ :=
    Real.contDiff_two_patchIci α hqL_cd huR_cd huR_0 huR_1 huR_2
  have hu₁_deriv1_Icc : ∀ x ∈ Set.Icc α β, deriv u₁ x = deriv u x := fun x hx ↦ by
    rw [Real.deriv_patchIci α hqL_cd huR_cd huR_0 huR_1 x]
    rcases hx.1.eq_or_lt with rfl | hαx
    · rw [Real.patchIci_of_le (le_refl _), hqL_1]
    · rw [Real.patchIci_of_gt hαx,
        Real.deriv_patchIci β hu_cd hqR_cd hqR_0 hqR_1 x,
        Real.patchIci_of_le hx.2]
  have hu₁_deriv2_Icc : ∀ x ∈ Set.Icc α β, deriv^[2] u₁ x = deriv^[2] u x := fun x hx ↦ by
    rw [Real.deriv2_patchIci α hqL_cd huR_cd huR_0 huR_1 huR_2 x]
    rcases hx.1.eq_or_lt with rfl | hαx
    · rw [Real.patchIci_of_le (le_refl _), hqL_2]
    · rw [Real.patchIci_of_gt hαx,
        Real.deriv2_patchIci β hu_cd hqR_cd hqR_0 hqR_1 hqR_2 x,
        Real.patchIci_of_le hx.2]
  refine ⟨⟨f₁, K, u₁, E, α, β, δ, hf₁_diff, hf₁_lip, hg₁_mono, hh_nonneg, hh_int, hh_ftc,
    hδ_pos, hE_sub_Ioo, hE_compact, hE_perf, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ hK₀_diff x (hE_sub_K₀ hx), hK₀_cont.mono hE_sub_K₀,
    fun η hη ↦ by
      obtain ⟨r, hr, hunif⟩ := hK₀_unif η hη
      exact ⟨r, hr, fun x hx y hy ↦ hunif x (hE_sub_K₀ hx) y hy⟩,
    hαβ, hαE, hβE, hE_sub_Icc, hu₁_cd, ?_,
    fun x hx ↦ (hu₁_deriv1_Icc x (hE_sub_Icc hx)).trans (hu_eq x hx).2.1,
    fun x hx ↦ (hu₁_deriv2_Icc x (hE_sub_Icc hx)).trans (hu_eq x hx).2.2,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩, hE_vol.trans_le (ENNReal.ofReal_le_ofReal hε'_le)⟩
  · have h1 : f x - f₁ x = 0 := (hE_sub_F₄ hx).2
    linarith
  · simpa [h] using (hE_sub_F₃ hx).2
  · intro x hx
    have hxIcc := hE_sub_Icc hx
    dsimp [u₁]
    by_cases hxα : x ≤ α
    · rw [Real.patchIci_of_le hxα, le_antisymm hxα hxIcc.1]
      exact hqL_0.trans (hu_eq α hαE).1
    · dsimp [uR]
      rw [Real.patchIci_of_gt (lt_of_not_ge hxα), Real.patchIci_of_le hxIcc.2, (hu_eq x hx).1]
  · rw [Real.deriv2_patchIci α hqL_cd huR_cd huR_0 huR_1 huR_2 x, Real.patchIci_of_le hx]
    exact (hqL_d2 x).trans ((hu_eq α hαE).2.2) ▸ hh_nonneg α
  · rw [Real.deriv2_patchIci α hqL_cd huR_cd huR_0 huR_1 huR_2 x,
      Real.patchIci_of_gt (hαβ.trans_le hx),
      Real.deriv2_patchIci β hu_cd hqR_cd hqR_0 hqR_1 hqR_2 x]
    rcases hx.eq_or_lt with rfl | hβx
    · rw [Real.patchIci_of_le (le_refl _), (hu_eq β hβE).2.2]; exact hh_nonneg β
    · rw [Real.patchIci_of_gt hβx]
      exact (hqR_d2 x).trans ((hu_eq β hβE).2.2) ▸ hh_nonneg β

private lemma component_endpoints_mem {α β : ℝ} {E : Set ℝ}
    (hαE : α ∈ E) (hβE : β ∈ E)
    (c : Real.OpenIntervalComponent (Set.Ioo α β \ E)) :
    c.fst ∈ E ∧ c.snd ∈ E := by
  have hmem := c.mem_Icc_of_subset Set.sdiff_subset
  refine ⟨?_, ?_⟩
  · rcases hmem.1.eq_or_lt with h1 | h1
    · exact h1 ▸ hαE
    · by_contra hnot
      exact c.fst_notMem ⟨⟨h1, c.lt.trans_le hmem.2⟩, hnot⟩
  · rcases hmem.2.eq_or_lt with h2 | h2
    · exact h2.symm ▸ hβE
    · by_contra hnot
      exact c.snd_notMem ⟨⟨hmem.1.trans_lt c.lt, h2⟩, hnot⟩

private lemma hull_components_disjoint {a b : ℝ} {f : ℝ → ℝ} (H : PerfectC2Hull a b f) :
    Pairwise (fun c₁ c₂ : Real.OpenIntervalComponent (Set.Ioo H.α H.β \ H.E) ↦
      Disjoint (Set.Icc c₁.fst c₁.snd) (Set.Icc c₂.fst c₂.snd)) := by
  have hno_iso : ∀ x ∈ H.E ∩ Set.Ioo H.α H.β, ∀ r > 0,
      ((Set.Ioo (x - r) (x + r) ∩ H.E) \ {x}).Nonempty := fun x hx r hr ↦ by
    obtain ⟨y, hyE, hyne, hyabs⟩ := H.hE_perf x hx.1 r hr
    exact ⟨y, ⟨⟨by linarith [(abs_sub_lt_iff.mp hyabs).2],
      by linarith [(abs_sub_lt_iff.mp hyabs).1]⟩, hyE⟩, hyne⟩
  exact fun _ _ hne ↦ Real.OpenIntervalComponent.disjoint_Icc_of_no_isolated H.hE_sub_Icc hno_iso
    hne

private lemma component_deriv_lt_of_curv_pos {p q : ℝ} (hpq : p < q) {g₁ h : ℝ → ℝ}
    (hg₁_mono : Monotone g₁) (hpos : 0 < h p ∨ 0 < h q)
    (hdp : HasDerivAt g₁ (h p) p) (hdq : HasDerivAt g₁ (h q) q) :
    g₁ p < g₁ q := by
  rcases hpos with hp | hq
  · obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp hdp.tendsto_slope (h p / 2)
      (half_pos hp)
    set y : ℝ := min ((p + q) / 2) (p + r / 2)
    have hpy : p < y := lt_min (by linarith) (by linarith)
    have hyq : y ≤ q := (min_le_left _ _).trans (by linarith)
    have h1 := hr hpy.ne' (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hpy)]
                              linarith [min_le_right ((p + q) / 2) (p + r / 2)])
    rw [slope_def_field, Real.dist_eq, abs_lt] at h1
    have hslope_pos : 0 < (g₁ y - g₁ p) / (y - p) := by linarith [h1.1]
    exact (sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hpy)).mp hslope_pos)).trans_le
      (hg₁_mono hyq)
  · obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp hdq.tendsto_slope (h q / 2)
      (half_pos hq)
    set y : ℝ := max ((p + q) / 2) (q - r / 2)
    have hyq : y < q := max_lt (by linarith) (by linarith)
    have hpy : p ≤ y := (by linarith : p ≤ (p + q) / 2).trans (le_max_left _ _)
    have h1 := hr hyq.ne (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hyq)]
                             linarith [le_max_right ((p + q) / 2) (q - r / 2)])
    rw [slope_def_field, Real.dist_eq, abs_lt] at h1
    have hlt : g₁ y < g₁ q := by
      by_contra! hle
      have hnonpos : (g₁ y - g₁ q) / (y - q) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) (sub_nonpos.mpr hyq.le)
      linarith [h1.1]
    exact (hg₁_mono hpy).trans_lt hlt

private lemma exists_pos_curv_interpolant {a b : ℝ} {f : ℝ → ℝ} (H : PerfectC2Hull a b f)
    (c : Real.OpenIntervalComponent (Set.Ioo H.α H.β \ H.E)) :
    ∃ w₀ : ℝ → ℝ, ContDiff ℝ 2 w₀ ∧
      w₀ c.fst = H.u₁ c.fst ∧ deriv w₀ c.fst = deriv H.u₁ c.fst ∧
      deriv^[2] w₀ c.fst = deriv^[2] H.u₁ c.fst ∧
      w₀ c.snd = H.u₁ c.snd ∧ deriv w₀ c.snd = deriv H.u₁ c.snd ∧
      deriv^[2] w₀ c.snd = deriv^[2] H.u₁ c.snd ∧
      (¬ (deriv (deriv H.f₁) c.fst = 0 ∧ deriv (deriv H.f₁) c.snd = 0) →
        ∀ x ∈ Set.Icc c.fst c.snd, 0 ≤ deriv^[2] w₀ x) ∧
      ((deriv (deriv H.f₁) c.fst = 0 ∧ deriv (deriv H.f₁) c.snd = 0 ∨
          ∀ x ∈ Set.Icc c.fst c.snd, 0 ≤ deriv^[2] H.u₁ x) → w₀ = H.u₁) := by
  classical
  set g₁ := deriv H.f₁
  set h := deriv g₁
  by_cases hkeep : (h c.fst = 0 ∧ h c.snd = 0) ∨ ∀ x ∈ Set.Icc c.fst c.snd, 0 ≤ deriv^[2] H.u₁ x
  · exact ⟨H.u₁, H.hu₁_cd, rfl, rfl, rfl, rfl, rfl, rfl,
      fun hnot ↦ hkeep.resolve_left hnot, fun _ ↦ rfl⟩
  · push Not at hkeep
    obtain ⟨hc1E, hc2E⟩ := component_endpoints_mem H.hαE H.hβE c
    have hcurv_pos : 0 < h c.fst ∨ 0 < h c.snd := by
      rcases lt_or_eq_of_le (H.hh_nonneg c.fst) with h1 | h1
      · exact Or.inl h1
      · rcases lt_or_eq_of_le (H.hh_nonneg c.snd) with h2 | h2
        · exact Or.inr h2
        · exact False.elim (hkeep.1 h1.symm h2.symm)
    have hlt : g₁ c.fst < g₁ c.snd := component_deriv_lt_of_curv_pos c.lt H.hg₁_mono hcurv_pos
      (H.hE_diff2 c.fst hc1E) (H.hE_diff2 c.snd hc2E)
    have hsec := secant_mem_Ioo_of_deriv_lt c.lt H.hf₁_diff H.hf₁_lip.continuous H.hg₁_mono hlt
    obtain ⟨w, hw_cd, hw_conv, hw0, hw1, hw2, hwc0, hwc1, hwc2⟩ :=
      Real.exists_convex_contDiff_two_hermite c.lt (H.f₁ c.fst) (g₁ c.fst) (h c.fst)
        (H.f₁ c.snd) (g₁ c.snd) (h c.snd) (H.hh_nonneg c.fst) (H.hh_nonneg c.snd) hlt hsec
    refine ⟨w, hw_cd,
      hw0.trans (H.hu₁_eq_Icc hc1E).symm,
      hw1.trans (H.hu₁_deriv1_E c.fst hc1E).symm,
      hw2.trans (H.hu₁_deriv2_E c.fst hc1E).symm,
      hwc0.trans (H.hu₁_eq_Icc hc2E).symm,
      hwc1.trans (H.hu₁_deriv1_E c.snd hc2E).symm,
      hwc2.trans (H.hu₁_deriv2_E c.snd hc2E).symm,
      fun _ _ _ ↦ ?_,
      fun hor ↦ False.elim (hor.elim (fun h0 ↦ hkeep.1 h0.1 h0.2)
        (fun hall ↦ let ⟨x, hx, hneg⟩ := hkeep.2; hneg.not_ge (hall x hx)))⟩
    have hw1_mono : Monotone (deriv w) := fun u v huv ↦ by
      have h1 := hw_conv.monotoneOn_rightDeriv (by simp) (by simp) huv
      have hdw := hw_cd.differentiable (by norm_num)
      change derivWithin w (Set.Ioi u) u ≤ derivWithin w (Set.Ioi v) v at h1
      rwa [(hdw u).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u),
        (hdw v).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi v)] at h1
    exact Monotone.deriv_nonneg hw1_mono

private lemma add_tsum_disjoint_derivs {ι : Type*} {a_i b_i : ι → ℝ} (hab_i : ∀ i, a_i i < b_i i)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Icc (a_i i) (b_i i)) (Set.Icc (a_i j) (b_i j))))
    {u₁ : ℝ → ℝ} (hu₁ : ContDiff ℝ 2 u₁) {v : ι → ℝ → ℝ} (hv_cd : ∀ i, ContDiff ℝ 2 (v i))
    (hv_supp : ∀ i, ∀ x ∉ Set.Icc (a_i i) (b_i i), v i x = 0)
    (hv_lim : Filter.Tendsto (fun i ↦ sSup ((fun x ↦
      |v i x| + |deriv (v i) x| + |deriv^[2] (v i) x|) '' Set.Icc (a_i i) (b_i i)))
      Filter.cofinite (nhds 0)) :
    ContDiff ℝ 2 (fun x ↦ u₁ x + ∑' i, v i x) ∧
    (∀ x, deriv (fun z ↦ u₁ z + ∑' i, v i z) x = deriv u₁ x + ∑' i, deriv (v i) x) ∧
    (∀ x, deriv^[2] (fun z ↦ u₁ z + ∑' i, v i z) x =
      deriv^[2] u₁ x + ∑' i, deriv^[2] (v i) x) := by
  have hsum_cd := Real.contDiff_two_tsum_disjoint_Icc hab_i hdisj hv_cd hv_supp hv_lim
  have hsum_d1 := Real.deriv_tsum_disjoint_Icc hab_i hdisj hv_cd hv_supp hv_lim
  have hsum_d2 := Real.deriv2_tsum_disjoint_Icc hab_i hdisj hv_cd hv_supp hv_lim
  have hd1 : ∀ x, deriv (fun z ↦ u₁ z + ∑' i, v i z) x = deriv u₁ x + ∑' i, deriv (v i) x :=
    fun x ↦ (((hu₁.differentiable (by norm_num) x).hasDerivAt.add
      (hsum_cd.differentiable (by norm_num) x).hasDerivAt).deriv).trans (by rw [hsum_d1 x])
  refine ⟨hu₁.add hsum_cd, hd1, fun x ↦ ?_⟩
  change deriv (deriv (fun z ↦ u₁ z + ∑' i, v i z)) x = deriv^[2] u₁ x + ∑' i, deriv^[2] (v i) x
  have hfun2 : (fun z ↦ ∑' i, deriv (v i) z) = deriv (fun z ↦ ∑' i, v i z) :=
    funext fun z ↦ (hsum_d1 z).symm
  rw [funext hd1]
  have hdsum : DifferentiableAt ℝ (fun z ↦ ∑' i, deriv (v i) z) x := by
    rw [hfun2]; exact hsum_cd.differentiable_deriv_two x
  have heq2 : deriv (fun z ↦ ∑' i, deriv (v i) z) x = ∑' i, deriv^[2] (v i) x := by
    rw [hfun2]; exact hsum_d2 x
  exact (((hu₁.differentiable_deriv_two x).hasDerivAt.add hdsum.hasDerivAt).deriv).trans
    (by rw [heq2]; rfl)

private lemma exists_pre_splicing_u {a b : ℝ} {f : ℝ → ℝ} (H : PerfectC2Hull a b f) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧
      (∀ x ∈ H.E, u x = f x) ∧
      (∀ x ∈ H.E, deriv u x = deriv H.f₁ x) ∧
      (∀ x ∈ H.E, deriv^[2] u x = deriv (deriv H.f₁) x) ∧
      (∀ x : ℝ, (∀ c : Real.OpenIntervalComponent (Set.Ioo H.α H.β \ H.E),
        deriv (deriv H.f₁) c.fst = 0 ∧ deriv (deriv H.f₁) c.snd = 0 →
        x ∉ Set.Ioo c.fst c.snd) → 0 ≤ deriv^[2] u x) := by
  classical
  let Comp := Real.OpenIntervalComponent (Set.Ioo H.α H.β \ H.E)
  set h : ℝ → ℝ := deriv (deriv H.f₁)
  choose w₀ hw₀_cd hw0 hw1 hw2 hwc0 hwc1 hwc2 hw₀_pos hw₀_keep using
    fun c : Comp ↦ exists_pos_curv_interpolant H c
  let v₀ : Comp → ℝ → ℝ := fun c ↦ Real.patchIcc c.fst c.snd 0 (fun x ↦ w₀ c x - H.u₁ x)
  have hv₀_spec := fun c : Comp ↦
    patch_diff_spec c.lt (hw₀_cd c) H.hu₁_cd (hw0 c) (hw1 c) (hw2 c) (hwc0 c) (hwc1 c) (hwc2 c)
  have hv₀_cd : ∀ c : Comp, ContDiff ℝ 2 (v₀ c) := fun c ↦ (hv₀_spec c).1
  have hv₀_supp : ∀ (c : Comp) (x : ℝ), x ∉ Set.Icc c.fst c.snd → v₀ c x = 0 :=
    fun c _ hx ↦ Real.patchIcc_of_notMem hx
  have hv₀_deriv_Icc : ∀ (c : Comp) (x : ℝ), x ∈ Set.Icc c.fst c.snd →
      deriv (v₀ c) x = deriv (w₀ c) x - deriv H.u₁ x ∧
      deriv^[2] (v₀ c) x = deriv^[2] (w₀ c) x - deriv^[2] H.u₁ x := fun c ↦ (hv₀_spec c).2.1
  have hv₀_zero_outside : ∀ (c : Comp) (x : ℝ), x ∉ Set.Ioo c.fst c.snd →
      v₀ c x = 0 ∧ deriv (v₀ c) x = 0 ∧ deriv^[2] (v₀ c) x = 0 := fun c ↦ (hv₀_spec c).2.2
  have hdisj := hull_components_disjoint H
  have h_open : IsOpen (Set.Ioo H.α H.β \ H.E) := isOpen_Ioo.sdiff H.hE_compact.isClosed
  have h_len_tendsto : Filter.Tendsto (fun c : Comp ↦ c.snd - c.fst)
      Filter.cofinite (nhds 0) :=
    Real.OpenIntervalComponent.tendsto_length_cofinite_zero h_open Set.sdiff_subset
  have hlim₀ : Filter.Tendsto (fun c : Comp ↦ sSup ((fun x ↦
      |v₀ c x| + |deriv (v₀ c) x| + |deriv^[2] (v₀ c) x|) '' Set.Icc c.fst c.snd))
      Filter.cofinite (nhds 0) := by
    have hu₁2_cont := contDiff_two_continuous_deriv2 H.hu₁_cd
    obtain ⟨τ₁, hτ₁_pos, hunif_u₁⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hu₁2_cont.continuousOn) (H.δ / 2)
      (half_pos H.hδ_pos)
    obtain ⟨τ₂, hτ₂_pos, hunif_h⟩ := Metric.uniformContinuousOn_iff.mp
      (H.hE_compact.uniformContinuousOn_of_continuous H.hE_cont2) (H.δ / 2)
      (half_pos H.hδ_pos)
    have h_cof : ∀ᶠ c : Comp in Filter.cofinite, c.snd - c.fst < min τ₁ τ₂ :=
      (Metric.tendsto_nhds.mp h_len_tendsto (min τ₁ τ₂) (lt_min hτ₁_pos hτ₂_pos)).mono
        fun c hc ↦ by simpa [Real.dist_eq, abs_of_pos c.length_pos] using hc
    refine tendsto_nhds_of_eventually_eq (h_cof.mono fun c hc_len ↦ ?_)
    obtain ⟨hc1E, hc2E⟩ := component_endpoints_mem H.hαE H.hβE c
    have hc_Icc : Set.Icc c.fst c.snd ⊆ Set.Icc H.α H.β :=
      Set.Icc_subset_Icc (H.hE_sub_Icc hc1E).1 (H.hE_sub_Icc hc2E).2
    have hw₀_eq : w₀ c = H.u₁ := by
      by_cases h0 : h c.fst = 0 ∧ h c.snd = 0
      · exact hw₀_keep c (Or.inl h0)
      · refine hw₀_keep c (Or.inr fun x hx ↦ ?_)
        by_contra! hx_neg
        rcases H.hE_curv c.fst hc1E with h1 | h1
        · rcases H.hE_curv c.snd hc2E with h2 | h2
          · exact h0 ⟨h1, h2⟩
          · have hdist : dist c.fst c.snd < τ₂ := by
              rw [Real.dist_eq, abs_sub_comm, abs_of_pos c.length_pos]
              exact hc_len.trans_le (min_le_right _ _)
            have hdiff := hunif_h c.fst hc1E c.snd hc2E hdist
            rw [Real.dist_eq, h1, zero_sub, abs_neg, abs_of_pos (H.hδ_pos.trans_le h2)] at hdiff
            linarith [H.hδ_pos]
        · have hdist : dist x c.fst < τ₁ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
            exact (sub_le_sub_right hx.2 c.fst).trans_lt (hc_len.trans_le (min_le_left _ _))
          have hdiff := hunif_u₁ x (hc_Icc hx) c.fst (H.hE_sub_Icc hc1E) hdist
          rw [H.hu₁_deriv2_E c.fst hc1E, Real.dist_eq,
            abs_of_neg (sub_neg.mpr (hx_neg.trans (H.hδ_pos.trans_le h1)))] at hdiff
          linarith [H.hδ_pos]
    have hv₀_zero : ∀ x, v₀ c x = 0 := fun x ↦ by
      by_cases hx : x ∈ Set.Icc c.fst c.snd <;>
        simp [v₀, hw₀_eq, hx, Real.patchIcc_of_mem, Real.patchIcc_of_notMem]
    have hv₀_d1_zero : ∀ x, deriv (v₀ c) x = 0 := fun x ↦ by
      rw [funext hv₀_zero, deriv_const]
    have hv₀_d2_zero : ∀ x, deriv^[2] (v₀ c) x = 0 := fun x ↦ by
      change deriv (deriv (v₀ c)) x = 0
      rw [funext hv₀_d1_zero, deriv_const]
    have himg : ((fun x ↦ |v₀ c x| + |deriv (v₀ c) x| + |deriv^[2] (v₀ c) x|) ''
        Set.Icc c.fst c.snd) = {0} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, _, hxy⟩ ↦ by simp [← hxy, hv₀_zero, hv₀_d1_zero, hv₀_d2_zero],
        fun hy ↦ ⟨c.fst, left_mem_Icc.mpr c.lt.le,
          by simp [hy, hv₀_zero, hv₀_d1_zero, hv₀_d2_zero]⟩⟩
    rw [himg, csSup_singleton]
  set u : ℝ → ℝ := fun x ↦ H.u₁ x + ∑' c : Comp, v₀ c x
  obtain ⟨hu_cd, hu_d1, hu_d2⟩ :=
    add_tsum_disjoint_derivs (fun c ↦ c.lt) hdisj H.hu₁_cd hv₀_cd hv₀_supp hlim₀
  have hu_E : ∀ x ∈ H.E, u x = f x := fun x hx ↦ by
    have hnot : ∀ c : Comp, x ∉ Set.Ioo c.fst c.snd := fun c hxc ↦ (c.subset hxc).2 hx
    have htsum : ∑' c : Comp, v₀ c x = 0 := by
      simp only [fun c ↦ (hv₀_zero_outside c x (hnot c)).1, tsum_zero]
    dsimp [u]
    rw [htsum, add_zero, H.hu₁_eq_Icc hx, H.hE_eq_f x hx]
  have hu_d1_E : ∀ x ∈ H.E, deriv u x = deriv H.f₁ x := fun x hx ↦ by
    have hnot : ∀ c : Comp, x ∉ Set.Ioo c.fst c.snd := fun c hxc ↦ (c.subset hxc).2 hx
    have htsum : ∑' c : Comp, deriv (v₀ c) x = 0 := by
      simp only [fun c ↦ (hv₀_zero_outside c x (hnot c)).2.1, tsum_zero]
    rw [hu_d1 x, htsum, add_zero, H.hu₁_deriv1_E x hx]
  have hu_d2_E : ∀ x ∈ H.E, deriv^[2] u x = h x := fun x hx ↦ by
    have hnot : ∀ c : Comp, x ∉ Set.Ioo c.fst c.snd := fun c hxc ↦ (c.subset hxc).2 hx
    have htsum : ∑' c : Comp, deriv^[2] (v₀ c) x = 0 := by
      simp only [fun c ↦ (hv₀_zero_outside c x (hnot c)).2.2, tsum_zero]
    rw [hu_d2 x, htsum, add_zero, H.hu₁_deriv2_E x hx]
  refine ⟨u, hu_cd, hu_E, hu_d1_E, hu_d2_E, fun x hx_out ↦ ?_⟩
  by_cases hex : ∃ c : Comp, x ∈ Set.Icc c.fst c.snd
  · obtain ⟨c, hxc⟩ := hex
    by_cases h0 : h c.fst = 0 ∧ h c.snd = 0
    · obtain ⟨hc1E, hc2E⟩ := component_endpoints_mem H.hαE H.hβE c
      have hxE : x ∈ H.E := by
        rcases hxc.1.eq_or_lt with rfl | h1
        · exact hc1E
        · rcases hxc.2.eq_or_lt with rfl | h2
          · exact hc2E
          · exact False.elim (hx_out c h0 ⟨h1, h2⟩)
      rw [hu_d2_E x hxE]
      exact H.hh_nonneg x
    · have htsum : ∑' c' : Comp, deriv^[2] (v₀ c') x = deriv^[2] (v₀ c) x :=
        tsum_eq_single c fun c' hc' ↦
          (hv₀_zero_outside c' x (fun hIoo ↦
            Set.disjoint_left.mp (hdisj hc'.symm) hxc (Set.Ioo_subset_Icc_self hIoo))).2.2
      rw [hu_d2 x, htsum, (hv₀_deriv_Icc c x hxc).2]
      linarith [hw₀_pos c h0 x hxc]
  · push Not at hex
    have htsum : ∑' c : Comp, deriv^[2] (v₀ c) x = 0 := by
      simp only [fun c ↦
        (hv₀_zero_outside c x (fun hIoo ↦ hex c (Set.Ioo_subset_Icc_self hIoo))).2.2, tsum_zero]
    rw [hu_d2 x, htsum, add_zero]
    rcases le_total x H.α with hxα | hαx
    · exact H.hu₁_left x hxα
    · rcases le_total H.β x with hβx | hxβ
      · exact H.hu₁_right x hβx
      · have hxE : x ∈ H.E := by
          by_contra hxnE
          have hxU : x ∈ Set.Ioo H.α H.β \ H.E :=
            ⟨⟨lt_of_le_of_ne hαx (fun h' ↦ hxnE (h' ▸ H.hαE)),
              lt_of_le_of_ne hxβ (fun h' ↦ hxnE (h'.symm ▸ H.hβE))⟩, hxnE⟩
          obtain ⟨c, hxc⟩ := Set.mem_iUnion.mp
            ((Real.OpenIntervalComponent.iUnion_eq h_open Set.sdiff_subset).symm ▸ hxU)
          exact hex c (Set.Ioo_subset_Icc_self hxc)
        rw [H.hu₁_deriv2_E x hxE]
        exact H.hh_nonneg x

/-! ### 3. Bounded-Interval Convex $C^2$-Lusin Approximation -/

/-- **Bounded-interval convex $C^2$-Lusin approximation with compact perfect agreement set**:
for every bounded open interval `(a, b)`, every convex function `f : ℝ → ℝ` on `Set.Ioo a b`,
and every `ε > 0`, there exist a globally $C^2$ convex function `g : ℝ → ℝ` and a compact
subset `E ⊆ Set.Ioo a b` without isolated points such that
`MeasureTheory.volume (Set.Ioo a b \ E) < ENNReal.ofReal ε`, `g x = f x` for all `x ∈ E`, and
`deriv g x = deriv f x` at every `x ∈ E` where `f` is differentiable. -/
theorem lemmaT9_perfect {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioo a b) f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : ℝ → ℝ) (E : Set ℝ),
      ContDiff ℝ 2 g ∧ ConvexOn ℝ Set.univ g ∧ E ⊆ Set.Ioo a b ∧ IsCompact E ∧
      (∀ x ∈ E, ∀ r > 0, ∃ y ∈ E, y ≠ x ∧ |y - x| < r) ∧
      MeasureTheory.volume (Set.Ioo a b \ E) < ENNReal.ofReal ε ∧
      (∀ x ∈ E, g x = f x) ∧
      (∀ x ∈ E, DifferentiableAt ℝ f x → deriv g x = deriv f x) := by
  classical
  obtain ⟨H, hE_vol⟩ := exists_perfect_c2_hull hab hf hε
  obtain ⟨u, hu_cd, hu_E, hu_d1_E, hu_d2_E, hu_conv_comp⟩ := exists_pre_splicing_u H
  set h : ℝ → ℝ := deriv (deriv H.f₁)
  let Comp := Real.OpenIntervalComponent (Set.Ioo H.α H.β \ H.E)
  let ι : Type := {c : Comp // h c.fst = 0 ∧ h c.snd = 0}
  let a_i : ι → ℝ := fun i ↦ i.1.fst
  let b_i : ι → ℝ := fun i ↦ i.1.snd
  have hab_i : ∀ i : ι, a_i i < b_i i := fun i ↦ i.1.lt
  have hi_end : ∀ i : ι, a_i i ∈ H.E ∧ b_i i ∈ H.E := fun i ↦
    component_endpoints_mem H.hαE H.hβE i.1
  have hsub : ∀ i : ι, Set.Icc (a_i i) (b_i i) ⊆ Set.Icc H.α H.β := fun i ↦
    Set.Icc_subset_Icc (H.hE_sub_Icc (hi_end i).1).1 (H.hE_sub_Icc (hi_end i).2).2
  have hdisj : Pairwise (fun i j : ι ↦
      Disjoint (Set.Icc (a_i i) (b_i i)) (Set.Icc (a_i j) (b_i j))) :=
    fun _ _ hij ↦ hull_components_disjoint H (Subtype.coe_ne_coe.mpr hij)
  have hu2_left : ∀ i : ι, deriv^[2] u (a_i i) = 0 := fun i ↦
    (hu_d2_E _ (hi_end i).1).trans i.2.1
  have hu2_right : ∀ i : ι, deriv^[2] u (b_i i) = 0 := fun i ↦
    (hu_d2_E _ (hi_end i).2).trans i.2.2
  have hd_eq : ∀ i : ι, deriv u (b_i i) - deriv u (a_i i) = ∫ t in (a_i i)..(b_i i), h t :=
    fun i ↦ by
      rw [hu_d1_E _ (hi_end i).2, hu_d1_E _ (hi_end i).1]
      exact (H.hh_ftc (a_i i) (b_i i)).symm
  have hy_eq : ∀ i : ι, u (b_i i) - u (a_i i) =
      deriv u (a_i i) * (b_i i - a_i i) + ∫ t in (a_i i)..(b_i i), h t * (b_i i - t) :=
    fun i ↦ by
      rw [hu_E _ (hi_end i).2, hu_E _ (hi_end i).1,
        ← H.hE_eq_f _ (hi_end i).2, ← H.hE_eq_f _ (hi_end i).1, hu_d1_E _ (hi_end i).1]
      exact integral_sub_mul_deriv_eq H.hf₁_diff H.hf₁_lip
  have havg_le_K : ∀ p r : ℝ, 0 < r → (1 / r) * (∫ t in p..(p + r), h t) ≤ (H.K : ℝ) :=
    fun p r hr ↦ by
      have hlip : deriv H.f₁ (p + r) - deriv H.f₁ p ≤ (H.K : ℝ) * r :=
        (le_abs_self _).trans (by
          simpa [Real.dist_eq, abs_of_pos hr] using H.hf₁_lip.dist_le_mul (p + r) p)
      rw [H.hh_ftc p (p + r), one_div, inv_mul_eq_div, div_le_iff₀ hr]
      exact hlip
  have hbddL : ∀ i : ι, BddAbove ((fun x ↦ (1 / x) * ∫ t in (a_i i)..(a_i i + x), h t) ''
      Set.Ioc 0 (b_i i - a_i i)) :=
    fun i ↦ ⟨(H.K : ℝ), by rintro _ ⟨r, hr, rfl⟩; exact havg_le_K (a_i i) r hr.1⟩
  have hbddR : ∀ i : ι, BddAbove ((fun x ↦ (1 / x) * ∫ t in (b_i i - x)..(b_i i), h t) ''
      Set.Ioc 0 (b_i i - a_i i)) := fun i ↦ ⟨(H.K : ℝ), by
    rintro _ ⟨r, hr, rfl⟩
    simpa only [sub_add_cancel] using havg_le_K (b_i i - r) r hr.1⟩
  have havg_unif : ∀ η > 0, ∃ r₀ > 0, ∀ i : ι, ∀ r ∈ Set.Ioc 0 r₀,
      |(1 / r) * (∫ t in (a_i i)..(a_i i + r), h t) - h (a_i i)| ≤ η ∧
      |(1 / r) * (∫ t in (b_i i - r)..(b_i i), h t) - h (b_i i)| ≤ η := fun η hη ↦ by
    obtain ⟨r₀, hr₀_pos, hunif_grad⟩ := H.hE_unif2 η hη
    refine ⟨r₀, hr₀_pos, fun i r hr ↦ ⟨?_, ?_⟩⟩
    · have hint : ∫ t in (a_i i)..(a_i i + r), h t =
          deriv H.f₁ (a_i i + r) - deriv H.f₁ (a_i i) := H.hh_ftc (a_i i) (a_i i + r)
      have hgrad := hunif_grad (a_i i) (hi_end i).1 (a_i i + r) (by
        rw [add_sub_cancel_left, abs_of_pos hr.1]; exact hr.2)
      rw [show deriv (deriv H.f₁) (a_i i) = 0 from i.2.1, zero_mul, sub_zero,
        add_sub_cancel_left, abs_of_pos hr.1] at hgrad
      rw [hint, i.2.1, sub_zero, one_div, inv_mul_eq_div, abs_div, abs_of_pos hr.1]
      exact (div_le_iff₀ hr.1).mpr hgrad
    · have hint : ∫ t in (b_i i - r)..(b_i i), h t =
          deriv H.f₁ (b_i i) - deriv H.f₁ (b_i i - r) := H.hh_ftc (b_i i - r) (b_i i)
      have hgrad := hunif_grad (b_i i) (hi_end i).2 (b_i i - r) (by
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr.1]; exact hr.2)
      rw [show deriv (deriv H.f₁) (b_i i) = 0 from i.2.2, zero_mul, sub_zero,
        sub_sub_cancel_left, abs_neg, abs_of_pos hr.1, abs_sub_comm] at hgrad
      rw [hint, i.2.2, sub_zero, one_div, inv_mul_eq_div, abs_div, abs_of_pos hr.1]
      exact (div_le_iff₀ hr.1).mpr hgrad
  let u_i : ι → ℝ → ℝ := fun i ↦
    specialInterpolant (a_i i) (b_i i) (u (a_i i)) (deriv u (a_i i))
      (u (b_i i)) (deriv u (b_i i))
  have hT5 := fun i : ι ↦ lemmaT5 (hab_i i) (H.hh_int (a_i i) (b_i i))
    (fun t _ ↦ H.hh_nonneg t) (hbddL i) (hbddR i) (hd_eq i) (hy_eq i)
  have hT6 := corollaryT6 (H.hE_sub_Ioo H.hαE).1 (H.hE_sub_Ioo H.hβE).2
    hab_i hsub hdisj hu_cd.contDiffOn hu2_left hu2_right (H.hh_int H.α H.β)
    (fun t _ ↦ H.hh_nonneg t) hd_eq hy_eq (fun i ↦ i.2.1) (fun i ↦ i.2.2) havg_unif
  set g := splicedApprox u a_i b_i u_i
  obtain ⟨hg_cd, hg_conv, hg_out⟩ := lemmaT8_univ hab_i hsub hdisj hu_cd
    (fun i ↦ (hT5 i).1)
    (fun i ↦ (hT5 i).2.2.1)
    (fun i ↦ (hT5 i).2.2.2.1)
    (fun i ↦ (hT5 i).2.2.2.2.1.trans (hu2_left i).symm)
    (fun i ↦ (hT5 i).2.2.2.2.2.1)
    (fun i ↦ (hT5 i).2.2.2.2.2.2.1)
    (fun i ↦ (hT5 i).2.2.2.2.2.2.2.1.trans (hu2_right i).symm)
    hT6.2.2
    (fun x hx ↦ hu_conv_comp x fun c hc0 ↦ hx ⟨c, hc0⟩)
    (fun i ↦ (hT5 i).2.1.subset (Set.subset_univ _) (convex_Icc (a_i i) (b_i i)))
  have hE_out : ∀ x ∈ H.E, ∀ i : ι, x ∉ Set.Ioo (a_i i) (b_i i) :=
    fun x hx i hIoo ↦ (i.1.subset hIoo).2 hx
  refine ⟨g, H.E, hg_cd, hg_conv, H.hE_sub_Ioo, H.hE_compact, H.hE_perf, hE_vol,
    fun x hx ↦ (hg_out x (hE_out x hx)).1.trans (hu_E x hx),
    fun x hx hfx ↦ ?_⟩
  rw [(hg_out x (hE_out x hx)).2, hu_d1_E x hx]
  have hch : ∀ n : ℕ, ∃ z ∈ H.E, z ≠ x ∧ |z - x| < 1 / ((n : ℝ) + 1) :=
    fun n ↦ H.hE_perf x hx (1 / ((n : ℝ) + 1)) (by positivity)
  choose y hyE hyne hydist using hch
  have hy_lim : Tendsto y atTop (𝓝 x) := Metric.tendsto_atTop.mpr fun r hr ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    exact ⟨N, fun n hn ↦ by
      rw [Real.dist_eq]
      refine (hydist n).trans (lt_of_le_of_lt ?_ hN)
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)⟩
  have hwin : Tendsto y atTop (𝓝[≠] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hy_lim (Eventually.of_forall hyne)
  have hsl_f : Tendsto (fun n ↦ slope f x (y n)) atTop (𝓝 (deriv f x)) :=
    hfx.hasDerivAt.tendsto_slope.comp hwin
  have hsl_f₁ : Tendsto (fun n ↦ slope H.f₁ x (y n)) atTop (𝓝 (deriv H.f₁ x)) :=
    (H.hf₁_diff x).hasDerivAt.tendsto_slope.comp hwin
  have hcongr : (fun n ↦ slope H.f₁ x (y n)) = fun n ↦ slope f x (y n) := funext fun n ↦ by
    simp only [slope_def_field, H.hE_eq_f (y n) (hyE n), H.hE_eq_f x hx]
  rw [hcongr] at hsl_f₁
  exact tendsto_nhds_unique hsl_f₁ hsl_f

/-- **Bounded-interval convex $C^2$-Lusin approximation**: for every bounded open interval `(a, b)`,
every convex function `f : ℝ → ℝ` on `Set.Ioo a b`, and every `ε > 0`, there exists `g : ℝ → ℝ`
such that `ContDiffOn ℝ 2 g (Set.Ioo a b)`, `ConvexOn ℝ (Set.Ioo a b) g`, and
`MeasureTheory.volume {x ∈ Set.Ioo a b | f x ≠ g x} < ENNReal.ofReal ε`. -/
theorem lemmaT9 {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioo a b) f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 2 g (Set.Ioo a b) ∧ ConvexOn ℝ (Set.Ioo a b) g ∧
      MeasureTheory.volume {x ∈ Set.Ioo a b | f x ≠ g x} < ENNReal.ofReal ε := by
  obtain ⟨g, E, hg_cd, hg_conv, _, _, _, hE_vol, hE_eq, _⟩ := lemmaT9_perfect hab hf hε
  refine ⟨g, hg_cd.contDiffOn, hg_conv.subset (Set.subset_univ _) (convex_Ioo a b), ?_⟩
  have hsub : {x ∈ Set.Ioo a b | f x ≠ g x} ⊆ Set.Ioo a b \ E := by
    intro x ⟨hxab, hne⟩
    exact ⟨hxab, fun hxE ↦ hne (hE_eq x hxE).symm⟩
  exact (MeasureTheory.measure_mono hsub).trans_lt hE_vol

/-! ### 4. Non-Vacuity Benchmark -/

/-- Non-vacuity benchmark for bounded-interval convex $C^2$-Lusin approximation on `(-1, 1)` for
`x ↦ |x|`. -/
theorem lemmaT9_nonvacuity :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 2 g (Set.Ioo (-1) 1) ∧ ConvexOn ℝ (Set.Ioo (-1) 1) g ∧
      MeasureTheory.volume {x ∈ Set.Ioo (-1 : ℝ) 1 | |x| ≠ g x} < ENNReal.ofReal (1 / 4) :=
  lemmaT9 (by norm_num) ⟨convex_Ioo (-1) 1, fun x _ y _ u v hu hv _ ↦ by
    simpa [smul_eq_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv] using
      abs_add_le (u * x) (v * y)⟩
    (by norm_num)

end Papers.arxiv_2505_22975
