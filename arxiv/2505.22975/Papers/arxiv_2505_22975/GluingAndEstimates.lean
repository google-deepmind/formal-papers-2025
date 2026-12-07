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
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Analysis.Calculus.C11ToC2
import PaperLib.Analysis.Convex.HermiteConvex
import PaperLib.Analysis.Convex.SmoothExtension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flat-Bridge $C^{1,1} \setminus C^2$ Counterexample, $C^2$ Gluing, and Oscillation Estimate

This module formalizes three foundational results from Paweł Goldstein and Piotr Hajłasz,
*$C^2$-Lusin approximation of convex functions: one variable case* (`arXiv:2505.22975v2`):

1. **Section 1 $C^{1,1} \setminus C^2$ flat-bridge counterexample (`counterexampleFun`)**:
   the piecewise quadratic function `x ↦ x^2` on `(-∞, 0]`, `0` on `[0, 1]`, and `(x - 1)^2`
   on `[1, ∞)` is convex and differentiable on `ℝ` with `2`-Lipschitz derivative, fails to be
   of class `C^2`, agrees with a globally `C^2` (non-convex) function outside `(0, 1)`, yet admits
   no convex `C^2` function agreeing with it outside `(0, 1)`.
2. **Two-interval convex $C^2$ gluing (`lemmaT11`)**: any convex function on `[α, δ]`
   (`α < β < γ < δ`) that is `C^2` on `[α, β]` and `[γ, δ]` can be modified on
   `(β - ε, γ + ε)` for arbitrary `ε > 0` to produce a convex `C^2` function on `[α, δ]`
   matching `f` on `[α, β - ε] ∪ [γ + ε, δ]`.
3. **Three-point convex oscillation bound (`lemmaT10_pointwise`, `lemmaT10`)**: if `α < β < γ`,
   `f` is convex and `L`-Lipschitz on `[α, γ]`, and `g` is convex on `[α, γ]` agreeing with `f` at
   `α`, `β`, and `γ`, then `|f x - g x| ≤ 2 * L * |γ - α|` for all `x ∈ [α, γ]`, and hence
   `sSup ((fun x ↦ |f x - g x|) '' Set.Icc α γ) ≤ 2 * L * |γ - α|`.

## Main declarations

* `Papers.arxiv_2505_22975.counterexampleFun`,
  `Papers.arxiv_2505_22975.counterexampleFun_def`,
  `Papers.arxiv_2505_22975.counterexampleFun_of_le_zero`,
  `Papers.arxiv_2505_22975.counterexampleFun_of_Ioc`,
  `Papers.arxiv_2505_22975.counterexampleFun_of_one_lt`,
  `Papers.arxiv_2505_22975.counterexampleFun_of_Icc`,
  `Papers.arxiv_2505_22975.counterexampleFun_of_one_le`,
  `Papers.arxiv_2505_22975.convexOn_counterexampleFun`,
  `Papers.arxiv_2505_22975.differentiable_counterexampleFun`,
  `Papers.arxiv_2505_22975.lipschitzWith_deriv_counterexampleFun`,
  `Papers.arxiv_2505_22975.not_contDiff_two_counterexampleFun`,
  `Papers.arxiv_2505_22975.exists_contDiff_two_eqOn_compl_Ioo_counterexampleFun`,
  `Papers.arxiv_2505_22975.eq_counterexampleFun_of_convexOn_of_eqOn_compl_Ioo`,
  `Papers.arxiv_2505_22975.not_exists_convex_contDiff_two_eqOn_compl_Ioo_counterexampleFun`.
* `Papers.arxiv_2505_22975.lemmaT11`.
* `Papers.arxiv_2505_22975.lemmaT10_pointwise`, `Papers.arxiv_2505_22975.lemmaT10`.
* `Papers.arxiv_2505_22975.lemmaT11_nonvacuity`, `Papers.arxiv_2505_22975.lemmaT10_nonvacuity`.

## Source correspondence

Corresponds to `GHN_v3_May_2025.tex` (`arXiv:2505.22975v2`):
* Section 1 flat-bridge counterexample (lines 287–298): `counterexampleFun` and associated theorems.
* Section 2.2, Lemma `\label{T11}` (lines 742–760): `lemmaT11`.
* Section 2.2, Lemma `\label{T10}` (lines 814–835): `lemmaT10_pointwise`, `lemmaT10`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2505_22975

/-! ### 1. Section 1 $C^{1,1} \setminus C^2$ Flat-Bridge Counterexample -/

/-- Flat-bridge convex function on `ℝ` equal to `x ^ 2` for `x ≤ 0`, `0` on `[0, 1]`, and
`(x - 1) ^ 2` for `x ≥ 1`. -/
noncomputable def counterexampleFun (x : ℝ) : ℝ :=
  if x ≤ 0 then x ^ 2 else if x ≤ 1 then 0 else (x - 1) ^ 2

/-- Definitional unfolding of `counterexampleFun`. -/
theorem counterexampleFun_def (x : ℝ) :
    counterexampleFun x = if x ≤ 0 then x ^ 2 else if x ≤ 1 then 0 else (x - 1) ^ 2 := by
  rw [counterexampleFun]

@[simp, grind =]
theorem counterexampleFun_of_le_zero {x : ℝ} (hx : x ≤ 0) :
    counterexampleFun x = x ^ 2 := by
  simp [counterexampleFun, hx]

@[simp, grind =]
theorem counterexampleFun_of_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    counterexampleFun x = 0 := by
  simp [counterexampleFun, hx0.not_ge, hx1]

@[simp, grind =]
theorem counterexampleFun_of_one_lt {x : ℝ} (hx : 1 < x) :
    counterexampleFun x = (x - 1) ^ 2 := by
  have hx0 : ¬ x ≤ 0 := by linarith
  simp [counterexampleFun, hx0, hx.not_ge]

/-- Closed-interval evaluation of `counterexampleFun` on `Set.Icc 0 1`. -/
theorem counterexampleFun_of_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    counterexampleFun x = 0 := by
  rcases hx0.eq_or_lt with rfl | hx0'
  · simp
  · exact counterexampleFun_of_Ioc hx0' hx1

/-- Right-ray evaluation of `counterexampleFun` on `Set.Ici 1`. -/
theorem counterexampleFun_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    counterexampleFun x = (x - 1) ^ 2 := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp
  · exact counterexampleFun_of_one_lt hx'

private noncomputable def counterexampleDeriv (x : ℝ) : ℝ :=
  if x ≤ 0 then 2 * x else if x ≤ 1 then 0 else 2 * (x - 1)

private lemma hasDerivAt_counterexampleFun (x : ℝ) :
    HasDerivAt counterexampleFun (counterexampleDeriv x) x := by
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have heq : counterexampleDeriv x = 2 * x := by simp [counterexampleDeriv, hx0.le]
    rw [heq]
    refine ((hasDerivAt_pow 2 x).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    exact Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hx0)
      fun y hy ↦ counterexampleFun_of_le_zero hy.le
  · have heq : counterexampleDeriv 0 = 0 := by simp [counterexampleDeriv]
    rw [heq, hasDerivAt_iff_tendsto_slope_left_right]
    refine ⟨?_, ?_⟩
    · have hslope : ∀ y ∈ Set.Ioo (-1 : ℝ) 0, slope counterexampleFun 0 y = y := by
        intro y hy
        rw [slope_def_field, counterexampleFun_of_le_zero hy.2.le,
          counterexampleFun_of_le_zero le_rfl]
        have hy0 : y ≠ 0 := hy.2.ne
        field_simp
        ring
      exact (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0))
          fun y hy ↦ (hslope y hy).symm)
    · have hslope : ∀ y ∈ Set.Ioo (0 : ℝ) 1, slope counterexampleFun 0 y = 0 := by
        intro y hy
        rw [slope_def_field, counterexampleFun_of_Ioc hy.1 hy.2.le,
          counterexampleFun_of_le_zero le_rfl]
        ring
      exact tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun y hy ↦ (hslope y hy).symm)
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have heq : counterexampleDeriv x = 0 := by
        simp [counterexampleDeriv, hx0.not_ge, hx1.le]
      rw [heq]
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      exact Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩)
        fun y hy ↦ counterexampleFun_of_Ioc hy.1 hy.2.le
    · have heq : counterexampleDeriv 1 = 0 := by
        simp [counterexampleDeriv, (zero_lt_one' ℝ).not_ge]
      rw [heq, hasDerivAt_iff_tendsto_slope_left_right]
      refine ⟨?_, ?_⟩
      · have hslope : ∀ y ∈ Set.Ioo (0 : ℝ) 1, slope counterexampleFun 1 y = 0 := by
          intro y hy
          rw [slope_def_field, counterexampleFun_of_Ioc hy.1 hy.2.le,
            counterexampleFun_of_Ioc zero_lt_one le_rfl]
          ring
        exact tendsto_const_nhds.congr'
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun y hy ↦ (hslope y hy).symm)
      · have hslope : ∀ y ∈ Set.Ioo (1 : ℝ) 2, slope counterexampleFun 1 y = y - 1 := by
          intro y hy
          rw [slope_def_field, counterexampleFun_of_one_lt hy.1,
            counterexampleFun_of_Ioc zero_lt_one le_rfl]
          have hy1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy.1.ne'
          field_simp
          ring
        have htend : Tendsto (fun y : ℝ ↦ y - 1) (𝓝[>] 1) (𝓝 (1 - 1)) :=
          (continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rw [sub_self] at htend
        exact htend.congr'
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2))
            fun y hy ↦ (hslope y hy).symm)
    · have heq : counterexampleDeriv x = 2 * (x - 1) := by
        have hx0' : ¬ x ≤ 0 := by linarith
        simp [counterexampleDeriv, hx0', hx1.not_ge]
      rw [heq]
      refine ((((hasDerivAt_id' x).sub_const 1).pow 2).congr_deriv (by ring)).congr_of_eventuallyEq
        ?_
      exact Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx1)
        fun y hy ↦ counterexampleFun_of_one_lt hy

/-- `counterexampleFun` is differentiable everywhere on `ℝ`. -/
theorem differentiable_counterexampleFun : Differentiable ℝ counterexampleFun :=
  fun x ↦ (hasDerivAt_counterexampleFun x).differentiableAt

private lemma deriv_counterexampleFun_eq : deriv counterexampleFun = counterexampleDeriv :=
  funext fun x ↦ (hasDerivAt_counterexampleFun x).deriv

/-- `counterexampleFun` is globally convex on `ℝ`. -/
theorem convexOn_counterexampleFun : ConvexOn ℝ Set.univ counterexampleFun := by
  refine Monotone.convexOn_univ_of_deriv differentiable_counterexampleFun fun x y hxy ↦ ?_
  rw [deriv_counterexampleFun_eq]
  dsimp [counterexampleDeriv]
  split_ifs <;> linarith

/-- The derivative of `counterexampleFun` is globally `2`-Lipschitz on `ℝ`, so
`counterexampleFun` belongs to $C^{1,1}(\mathbb{R})$. -/
theorem lipschitzWith_deriv_counterexampleFun : LipschitzWith 2 (deriv counterexampleFun) := by
  rw [deriv_counterexampleFun_eq, lipschitzWith_iff_dist_le_mul]
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]
    exact this y x (le_of_not_ge hxy)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy)]
  norm_num
  dsimp [counterexampleDeriv]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- `counterexampleFun` is not of class $C^2$ on `ℝ` (second derivative jumps at `0` and `1`). -/
theorem not_contDiff_two_counterexampleFun : ¬ ContDiff ℝ 2 counterexampleFun := by
  intro h
  have hd1 : ContDiff ℝ 1 (deriv counterexampleFun) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ∞ω) + 1) counterexampleFun from h)).2.2
  have hd0 : DifferentiableAt ℝ (deriv counterexampleFun) 0 := hd1.differentiable (by simp) 0
  have htend : Tendsto (slope (deriv counterexampleFun) 0) (𝓝[≠] 0)
      (𝓝 (deriv (deriv counterexampleFun) 0)) :=
    hd0.hasDerivAt.tendsto_slope
  have hleft : Tendsto (slope (deriv counterexampleFun) 0) (𝓝[<] 0) (𝓝 2) := by
    have hslope : ∀ y ∈ Set.Ioo (-1 : ℝ) 0, slope (deriv counterexampleFun) 0 y = 2 := by
      intro y hy
      rw [slope_def_field, deriv_counterexampleFun_eq]
      have hdy : counterexampleDeriv y = 2 * y := by simp [counterexampleDeriv, hy.2.le]
      have hd0' : counterexampleDeriv 0 = 0 := by simp [counterexampleDeriv]
      rw [hdy, hd0']
      have hy0 : y ≠ 0 := hy.2.ne
      field_simp
      ring
    exact tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0))
        fun y hy ↦ (hslope y hy).symm)
  have hright : Tendsto (slope (deriv counterexampleFun) 0) (𝓝[>] 0) (𝓝 0) := by
    have hslope : ∀ y ∈ Set.Ioo (0 : ℝ) 1, slope (deriv counterexampleFun) 0 y = 0 := by
      intro y hy
      rw [slope_def_field, deriv_counterexampleFun_eq]
      have hdy : counterexampleDeriv y = 0 := by
        simp [counterexampleDeriv, hy.1.not_ge, hy.2.le]
      have hd0' : counterexampleDeriv 0 = 0 := by simp [counterexampleDeriv]
      rw [hdy, hd0']
      ring
    exact tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun y hy ↦ (hslope y hy).symm)
  have h2 : deriv (deriv counterexampleFun) 0 = 2 :=
    tendsto_nhds_unique (htend.mono_left (nhdsLT_le_nhdsNE 0)) hleft
  have h0 : deriv (deriv counterexampleFun) 0 = 0 :=
    tendsto_nhds_unique (htend.mono_left (nhdsGT_le_nhdsNE 0)) hright
  linarith

/-- There exists a globally $C^2$ (necessarily non-convex) function `u : ℝ → ℝ` agreeing with
`counterexampleFun` on `ℝ \ (0, 1)`. -/
theorem exists_contDiff_two_eqOn_compl_Ioo_counterexampleFun :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ Set.EqOn u counterexampleFun (Set.Ioo 0 1)ᶜ := by
  let fL : ℝ → ℝ := fun x ↦ x ^ 2
  let p : ℝ → ℝ := fun x ↦ x ^ 2 * (1 - x) ^ 2
  let fR : ℝ → ℝ := fun x ↦ (x - 1) ^ 2
  have hfL_cd : ContDiff ℝ 2 fL := by fun_prop
  have hp_cd : ContDiff ℝ 2 p := by fun_prop
  have hfR_cd : ContDiff ℝ 2 fR := by fun_prop
  have hd_fL : ∀ x, HasDerivAt fL (2 * x) x := fun x ↦
    (hasDerivAt_pow 2 x).congr_deriv (by ring)
  have hd2_fL : ∀ x, HasDerivAt (deriv fL) 2 x := fun x ↦ by
    have hfun : deriv fL = fun y ↦ 2 * y := funext fun y ↦ (hd_fL y).deriv
    rw [hfun]
    exact ((hasDerivAt_id' x).const_mul 2).congr_deriv (by ring)
  have hd_p : ∀ x, HasDerivAt p (2 * x * (1 - x) * (1 - 2 * x)) x := by
    intro x
    have hp_eq : p = fun t : ℝ ↦ t ^ 2 - 2 * t ^ 3 + t ^ 4 := by ext t; dsimp [p]; ring
    rw [hp_eq]
    convert (((hasDerivAt_pow 2 x).sub ((hasDerivAt_pow 3 x).const_mul 2)).add
      (hasDerivAt_pow 4 x)) using 1
    ring
  have hd2_p : ∀ x, HasDerivAt (deriv p) (2 * (1 - 6 * x + 6 * x ^ 2)) x := by
    intro x
    have hfun : deriv p = fun y ↦ 2 * y - 6 * y ^ 2 + 4 * y ^ 3 := by
      ext y
      rw [(hd_p y).deriv]
      ring
    rw [hfun]
    convert ((((hasDerivAt_id' x).const_mul 2).sub ((hasDerivAt_pow 2 x).const_mul 6)).add
      ((hasDerivAt_pow 3 x).const_mul 4)) using 1
    ring
  have hd_fR : ∀ x, HasDerivAt fR (2 * (x - 1)) x := fun x ↦
    (((hasDerivAt_id' x).sub_const 1).pow 2).congr_deriv (by ring)
  have hd2_fR : ∀ x, HasDerivAt (deriv fR) 2 x := fun x ↦ by
    have hfun : deriv fR = fun y ↦ 2 * (y - 1) := funext fun y ↦ (hd_fR y).deriv
    rw [hfun]
    exact (((hasDerivAt_id' x).sub_const 1).const_mul 2).congr_deriv (by ring)
  let u₁ : ℝ → ℝ := Real.patchIci 1 p fR
  have hu₁_cd : ContDiff ℝ 2 u₁ := by
    refine Real.contDiff_two_patchIci 1 hp_cd hfR_cd ?_ ?_ ?_
    · simp [fR, p]
    · rw [(hd_fR 1).deriv, (hd_p 1).deriv]; ring
    · change deriv (deriv fR) 1 = deriv (deriv p) 1
      rw [(hd2_fR 1).deriv, (hd2_p 1).deriv]; ring
  let u : ℝ → ℝ := Real.patchIci 0 fL u₁
  have hu₁_ev : u₁ =ᶠ[nhds 0] p :=
    Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds zero_lt_one)
      fun y hy ↦ Real.patchIci_of_le hy.le p fR
  have hu_cd : ContDiff ℝ 2 u := by
    refine Real.contDiff_two_patchIci 0 hfL_cd hu₁_cd ?_ ?_ ?_
    · rw [hu₁_ev.eq_of_nhds]; simp [p, fL]
    · rw [hu₁_ev.deriv.eq_of_nhds, (hd_p 0).deriv, (hd_fL 0).deriv]; ring
    · change deriv (deriv u₁) 0 = deriv (deriv fL) 0
      rw [hu₁_ev.deriv.deriv.eq_of_nhds, (hd2_p 0).deriv, (hd2_fL 0).deriv]; ring
  refine ⟨u, hu_cd, fun x hx ↦ ?_⟩
  rcases le_or_gt x 0 with hx0 | hx0
  · dsimp [u]
    rw [Real.patchIci_of_le hx0, counterexampleFun_of_le_zero hx0]
  · have hx1 : 1 ≤ x := by
      by_contra! hlt
      exact hx ⟨hx0, hlt⟩
    dsimp [u, u₁]
    rw [Real.patchIci_of_gt hx0]
    rcases hx1.eq_or_lt with rfl | hx1'
    · rw [Real.patchIci_of_le le_rfl, counterexampleFun_of_Icc zero_le_one le_rfl]
      simp [p]
    · rw [Real.patchIci_of_gt hx1', counterexampleFun_of_one_lt hx1']

/-- Any globally convex function on `ℝ` agreeing with `counterexampleFun` on `ℝ \ (0, 1)` must
equal `counterexampleFun` everywhere. -/
theorem eq_counterexampleFun_of_convexOn_of_eqOn_compl_Ioo :
    ∀ {g : ℝ → ℝ}, ConvexOn ℝ Set.univ g →
      Set.EqOn g counterexampleFun (Set.Ioo 0 1)ᶜ → g = counterexampleFun := by
  intro g hg_conv hg_eq
  ext x
  by_cases hx : x ∈ Set.Ioo 0 1
  · have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    rw [counterexampleFun_of_Ioc hx0 hx1.le]
    have hg0 : g 0 = 0 := by
      have h0 : (0 : ℝ) ∈ (Set.Ioo 0 1)ᶜ := fun h ↦ lt_irrefl 0 h.1
      rw [hg_eq h0, counterexampleFun_of_le_zero le_rfl]
      norm_num
    have hg1 : g 1 = 0 := by
      have h1 : (1 : ℝ) ∈ (Set.Ioo 0 1)ᶜ := fun h ↦ lt_irrefl 1 h.2
      rw [hg_eq h1, counterexampleFun_of_Icc zero_le_one le_rfl]
    have hupper : g x ≤ 0 := by
      have hcomb : (1 - x) • (0 : ℝ) + x • (1 : ℝ) = x := by
        simp only [smul_eq_mul]; ring
      have hconv := hg_conv.2 (Set.mem_univ 0) (Set.mem_univ 1)
        (sub_nonneg.mpr hx1.le) hx0.le (by ring)
      rw [hcomb, hg0, hg1] at hconv
      simp only [smul_eq_mul, mul_zero, add_zero] at hconv
      exact hconv
    have hlower : 0 ≤ g x := by
      by_contra! hneg
      set t : ℝ := (-g x) / (2 * x)
      have ht_pos : 0 < t := div_pos (neg_pos.mpr hneg) (by positivity)
      have hnt_mem : -t ∈ (Set.Ioo 0 1)ᶜ := fun h ↦ by linarith [h.1]
      have hgnt : g (-t) = t ^ 2 := by
        rw [hg_eq hnt_mem, counterexampleFun_of_le_zero (by linarith)]
        ring
      have hxt_pos : 0 < x + t := by linarith
      have hu : 0 ≤ x / (x + t) := div_nonneg hx0.le hxt_pos.le
      have hv : 0 ≤ t / (x + t) := div_nonneg ht_pos.le hxt_pos.le
      have huv : x / (x + t) + t / (x + t) = 1 := by
        rw [← add_div, div_self hxt_pos.ne']
      have hcomb : (x / (x + t)) • (-t) + (t / (x + t)) • x = 0 := by
        simp only [smul_eq_mul]
        field_simp [hxt_pos.ne']
        ring
      have hconv := hg_conv.2 (Set.mem_univ (-t)) (Set.mem_univ x) hu hv huv
      rw [hcomb, hg0, hgnt] at hconv
      simp only [smul_eq_mul] at hconv
      have hmul : 0 ≤ (x + t) * ((x / (x + t)) * t ^ 2 + (t / (x + t)) * g x) :=
        mul_nonneg hxt_pos.le hconv
      have hsimp : (x + t) * ((x / (x + t)) * t ^ 2 + (t / (x + t)) * g x) =
          t * (x * t + g x) := by
        field_simp [hxt_pos.ne']
      rw [hsimp] at hmul
      have hxt_gx : x * t + g x = g x / 2 := by
        dsimp [t]
        have hxne : x ≠ 0 := hx0.ne'
        field_simp
        ring
      rw [hxt_gx] at hmul
      nlinarith
    exact le_antisymm hupper hlower
  · exact hg_eq hx

/-- No globally convex $C^2$ function on `ℝ` agrees with `counterexampleFun` on `ℝ \ (0, 1)`. -/
theorem not_exists_convex_contDiff_two_eqOn_compl_Ioo_counterexampleFun :
    ¬ ∃ g : ℝ → ℝ, ConvexOn ℝ Set.univ g ∧ ContDiff ℝ 2 g ∧
      Set.EqOn g counterexampleFun (Set.Ioo 0 1)ᶜ := by
  rintro ⟨g, hg_conv, hg_cd, hg_eq⟩
  rw [eq_counterexampleFun_of_convexOn_of_eqOn_compl_Ioo hg_conv hg_eq] at hg_cd
  exact not_contDiff_two_counterexampleFun hg_cd

/-! ### 2. Two-Interval Convex $C^2$ Gluing and Three-Point Oscillation Estimate -/

private lemma convexOn_slope_le_left {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {x y z : ℝ} (hxs : x ∈ s) (hys : y ∈ s) (hzs : z ∈ s) (hxy : x < y) (hyz : y ≤ z) :
    (f y - f x) / (y - x) ≤ (f z - f x) / (z - x) := by
  simpa only [slope_def_field] using
    hf.monotoneOn_slope_gt hxs ⟨hys, hxy⟩ ⟨hzs, hxy.trans_le hyz⟩ hyz

private lemma convexOn_slope_le_right {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {x y z : ℝ} (hxs : x ∈ s) (hys : y ∈ s) (hzs : z ∈ s) (hxy : x ≤ y) (hyz : y < z) :
    (f z - f x) / (z - x) ≤ (f z - f y) / (z - y) := by
  have h1 := hf.monotoneOn_slope_lt hzs ⟨hxs, hxy.trans_lt hyz⟩ ⟨hys, hyz⟩ hxy
  rw [slope_def_field, slope_def_field] at h1
  have hzx : z - x ≠ 0 := (sub_pos.mpr (hxy.trans_lt hyz)).ne'
  have hxz : x - z ≠ 0 := (sub_neg.mpr (hxy.trans_lt hyz)).ne
  have hzy : z - y ≠ 0 := (sub_pos.mpr hyz).ne'
  have hyz' : y - z ≠ 0 := (sub_neg.mpr hyz).ne
  rwa [show (f z - f x) / (z - x) = (f x - f z) / (x - z) by field_simp; ring,
    show (f z - f y) / (z - y) = (f y - f z) / (y - z) by field_simp; ring]

private lemma deriv_le_slope_of_convexOn {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {x z : ℝ} (hxs : x ∈ s) (hzs : z ∈ s) (hdiff : DifferentiableAt ℝ f x) (hxz : x < z) :
    deriv f x ≤ (f z - f x) / (z - x) := by
  simpa only [slope_def_field] using hf.deriv_le_slope hxs hzs hxz hdiff

private lemma slope_le_deriv_of_convexOn {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {z x : ℝ} (hzs : z ∈ s) (hxs : x ∈ s) (hdiff : DifferentiableAt ℝ f x) (hzx : z < x) :
    (f x - f z) / (x - z) ≤ deriv f x := by
  simpa only [slope_def_field] using hf.slope_le_deriv hzs hxs hzx hdiff

private lemma affine_of_slope_eq_left {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {p q : ℝ} (hps : p ∈ s) (hqs : q ∈ s) (hdiff_p : DifferentiableAt ℝ f p) (hpq : p < q)
    (heq : (f q - f p) / (q - p) = deriv f p) :
    ∀ z ∈ Set.Icc p q, f z = f p + deriv f p * (z - p) := by
  intro z hz
  rcases eq_or_lt_of_le hz.1 with hpz | hpz
  · rw [← hpz]; simp
  · rcases eq_or_lt_of_le hz.2 with hzq | hzq
    · rw [hzq]
      have hne : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
      rw [← heq]; field_simp; ring
    · have hzs : z ∈ s := hf.1.ordConnected.out hps hqs ⟨hpz.le, hzq.le⟩
      have h1 : deriv f p ≤ (f z - f p) / (z - p) :=
        deriv_le_slope_of_convexOn hf hps hzs hdiff_p hpz
      have h2 : (f z - f p) / (z - p) ≤ (f q - f p) / (q - p) :=
        convexOn_slope_le_left hf hps hzs hqs hpz hzq.le
      have hdiv : (f z - f p) / (z - p) = deriv f p := le_antisymm (h2.trans heq.le) h1
      have hne : z - p ≠ 0 := (sub_pos.mpr hpz).ne'
      rw [← hdiv]; field_simp; ring

private lemma affine_of_slope_eq_right {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {p q : ℝ} (hps : p ∈ s) (hqs : q ∈ s) (hdiff_q : DifferentiableAt ℝ f q) (hpq : p < q)
    (heq : (f q - f p) / (q - p) = deriv f q) :
    ∀ z ∈ Set.Icc p q, f z = f q + deriv f q * (z - q) := by
  intro z hz
  rcases eq_or_lt_of_le hz.2 with hzq | hzq
  · rw [hzq]; simp
  · rcases eq_or_lt_of_le hz.1 with hpz | hpz
    · rw [← hpz]
      have hne : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
      rw [← heq]; field_simp; ring
    · have hzs : z ∈ s := hf.1.ordConnected.out hps hqs ⟨hpz.le, hzq.le⟩
      have h1 : (f q - f p) / (q - p) ≤ (f q - f z) / (q - z) :=
        convexOn_slope_le_right hf hps hzs hqs hpz.le hzq
      have h2 : (f q - f z) / (q - z) ≤ deriv f q :=
        slope_le_deriv_of_convexOn hf hzs hqs hdiff_q hzq
      have hdiv : (f q - f z) / (q - z) = deriv f q := le_antisymm h2 (heq ▸ h1)
      have hne : q - z ≠ 0 := (sub_pos.mpr hzq).ne'
      rw [← hdiv]; field_simp; ring

private lemma deriv2_nonneg_of_convexOn_univ {F : ℝ → ℝ}
    (hF_cd : ContDiff ℝ 2 F) (hF_conv : ConvexOn ℝ Set.univ F) (x : ℝ) :
    0 ≤ deriv^[2] F x := by
  have hmono : Monotone (deriv F) := fun u v huv ↦ by
    have h2 := hF_conv.monotoneOn_rightDeriv (a := u) (b := v) (by simp) (by simp) huv
    have hdF := hF_cd.differentiable (by norm_num)
    change derivWithin F (Set.Ioi u) u ≤ derivWithin F (Set.Ioi v) v at h2
    rwa [(hdF u).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u),
      (hdF v).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi v)] at h2
  exact Monotone.deriv_nonneg hmono

private lemma deriv_endpoints_of_eqOn_affine_Ioo {a b c d z₀ : ℝ} (hab : a < b)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (heq : ∀ t ∈ Set.Ioo a b, F t = c + d * (t - z₀)) :
    (deriv F a = d ∧ deriv^[2] F a = 0) ∧ (deriv F b = d ∧ deriv^[2] F b = 0) := by
  set A : ℝ → ℝ := fun t ↦ c + d * (t - z₀)
  have hA_d : ∀ t, HasDerivAt A d t := fun t ↦
    ((hasDerivAt_const t c).add
      (((hasDerivAt_id' t).sub_const z₀).const_mul d)).congr_deriv (by ring)
  have hAd : deriv A = fun _ ↦ d := funext fun t ↦ (hA_d t).deriv
  have hAd2 : deriv (deriv A) = fun _ ↦ 0 := by rw [hAd]; ext; exact deriv_const _ d
  have hd1_Ioo : ∀ z ∈ Set.Ioo a b, deriv F z = d := fun z hz ↦ by
    have hev : F =ᶠ[nhds z] A := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) heq
    rw [hev.deriv.eq_of_nhds, hAd]
  have hd2_Ioo : ∀ z ∈ Set.Ioo a b, deriv^[2] F z = 0 := fun z hz ↦ by
    have hev : F =ᶠ[nhds z] A := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) heq
    change deriv (deriv F) z = 0
    rw [hev.deriv.deriv.eq_of_nhds, hAd2]
  have hc1 : Continuous (deriv F) := hF.continuous_deriv (by norm_num)
  have hc2 : Continuous (deriv^[2] F) :=
    ((contDiff_succ_iff_deriv.mp
      (show ContDiff ℝ ((1 : ℕ∞ω) + 1) F from hF)).2.2).continuous_deriv (by simp)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact tendsto_nhds_unique (hc1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) fun z hz ↦ (hd1_Ioo z hz).symm))
  · exact tendsto_nhds_unique (hc2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) fun z hz ↦ (hd2_Ioo z hz).symm))
  · exact tendsto_nhds_unique (hc1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) fun z hz ↦ (hd1_Ioo z hz).symm))
  · exact tendsto_nhds_unique (hc2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) fun z hz ↦ (hd2_Ioo z hz).symm))

private lemma exists_c2_bridge_Icc {α β γ δ : ℝ}
    (hαβ : α < β) (hβγ : β < γ) (hγδ : γ < δ)
    {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Icc α δ) f)
    (hf₁ : ContDiffOn ℝ 2 f (Set.Icc α β))
    (hf₂ : ContDiffOn ℝ 2 f (Set.Icc γ δ))
    {η : ℝ} (hη_pos : 0 < η) (hη_left : η < β - α) (hη_right : η < δ - γ) :
    ∃ g : ℝ → ℝ,
      ContDiff ℝ 2 g ∧ ConvexOn ℝ Set.univ g ∧
      ∀ x ∈ Set.Icc α (β - η) ∪ Set.Icc (γ + η) δ, g x = f x := by
  have hconv₁ : ConvexOn ℝ (Set.Icc α β) f :=
    hf_conv.subset (Set.Icc_subset_Icc_right (hβγ.le.trans hγδ.le)) (convex_Icc α β)
  have hconv₂ : ConvexOn ℝ (Set.Icc γ δ) f :=
    hf_conv.subset (Set.Icc_subset_Icc_left (hαβ.le.trans hβγ.le)) (convex_Icc γ δ)
  obtain ⟨F₁, hF₁_cd, hF₁_conv, hF₁_eq⟩ := hconv₁.exists_contDiff_two_extend_Icc hαβ hf₁
  obtain ⟨F₂, hF₂_cd, hF₂_conv, hF₂_eq⟩ := hconv₂.exists_contDiff_two_extend_Icc hγδ hf₂
  have hF₁_d2 : ∀ x, 0 ≤ deriv^[2] F₁ x := deriv2_nonneg_of_convexOn_univ hF₁_cd hF₁_conv
  have hF₂_d2 : ∀ x, 0 ≤ deriv^[2] F₂ x := deriv2_nonneg_of_convexOn_univ hF₂_cd hF₂_conv
  set s₀ : ℝ := β - η
  set s₁ : ℝ := γ + η
  have hs₀_mem : s₀ ∈ Set.Ioo α β := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  have hs₁_mem : s₁ ∈ Set.Ioo γ δ := ⟨by dsimp [s₁]; linarith, by dsimp [s₁]; linarith⟩
  have hs₀₁ : s₀ < s₁ := by dsimp [s₀, s₁]; linarith
  have hs₀_Icc : s₀ ∈ Set.Icc α δ := ⟨hs₀_mem.1.le, (hs₀_mem.2.trans hβγ).le.trans hγδ.le⟩
  have hs₁_Icc : s₁ ∈ Set.Icc α δ := ⟨(hαβ.trans hβγ).le.trans hs₁_mem.1.le, hs₁_mem.2.le⟩
  have hF₁_ev : F₁ =ᶠ[nhds s₀] f :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs₀_mem)
      fun y hy ↦ hF₁_eq (Set.Ioo_subset_Icc_self hy)
  have hF₂_ev : F₂ =ᶠ[nhds s₁] f :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs₁_mem)
      fun y hy ↦ hF₂_eq (Set.Ioo_subset_Icc_self hy)
  have hf_diff_s₀ : DifferentiableAt ℝ f s₀ :=
    (hF₁_cd.differentiable (by norm_num) s₀).congr_of_eventuallyEq hF₁_ev.symm
  have hf_diff_s₁ : DifferentiableAt ℝ f s₁ :=
    (hF₂_cd.differentiable (by norm_num) s₁).congr_of_eventuallyEq hF₂_ev.symm
  have hlow_le : deriv F₁ s₀ ≤ (f s₁ - f s₀) / (s₁ - s₀) := by
    rw [hF₁_ev.deriv.eq_of_nhds]
    exact deriv_le_slope_of_convexOn hf_conv hs₀_Icc hs₁_Icc hf_diff_s₀ hs₀₁
  have hhigh_le : (f s₁ - f s₀) / (s₁ - s₀) ≤ deriv F₂ s₁ := by
    rw [hF₂_ev.deriv.eq_of_nhds]
    exact slope_le_deriv_of_convexOn hf_conv hs₀_Icc hs₁_Icc hf_diff_s₁ hs₀₁
  have hd_mono : deriv F₁ s₀ ≤ deriv F₂ s₁ := hlow_le.trans hhigh_le
  have hF₁_s₀ : F₁ s₀ = f s₀ := hF₁_eq (Set.Ioo_subset_Icc_self hs₀_mem)
  have hF₂_s₁ : F₂ s₁ = f s₁ := hF₂_eq (Set.Ioo_subset_Icc_self hs₁_mem)
  have h_s₀_affine : ∀ z₀ d : ℝ,
      (∀ z ∈ Set.Icc s₀ s₁, f z = f z₀ + d * (z - z₀)) →
      deriv F₁ s₀ = d ∧ deriv^[2] F₁ s₀ = 0 := fun z₀ d haff ↦
    (deriv_endpoints_of_eqOn_affine_Ioo hs₀_mem.2 hF₁_cd fun t ht ↦
      (hF₁_eq ⟨hs₀_mem.1.le.trans ht.1.le, ht.2.le⟩).trans
        (haff t ⟨ht.1.le, ht.2.le.trans (hβγ.le.trans hs₁_mem.1.le)⟩)).1
  have h_s₁_affine : ∀ z₀ d : ℝ,
      (∀ z ∈ Set.Icc s₀ s₁, f z = f z₀ + d * (z - z₀)) →
      deriv F₂ s₁ = d ∧ deriv^[2] F₂ s₁ = 0 := fun z₀ d haff ↦
    (deriv_endpoints_of_eqOn_affine_Ioo hs₁_mem.1 hF₂_cd fun t ht ↦
      (hF₂_eq ⟨ht.1.le, ht.2.le.trans hs₁_mem.2.le⟩).trans
        (haff t ⟨(hs₀_mem.2.trans hβγ).le.trans ht.1.le, ht.2.le⟩)).2
  obtain ⟨u, hu_cd, hu_d2, hw0, hw1, hw2, hwc0, hwc1, hwc2⟩ :
      ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ (∀ x, 0 ≤ deriv^[2] u x) ∧
        u s₀ = F₁ s₀ ∧ deriv u s₀ = deriv F₁ s₀ ∧ deriv^[2] u s₀ = deriv^[2] F₁ s₀ ∧
        u s₁ = F₂ s₁ ∧ deriv u s₁ = deriv F₂ s₁ ∧ deriv^[2] u s₁ = deriv^[2] F₂ s₁ := by
    rcases hd_mono.eq_or_lt with heq_d | hlt
    · have hsec_eq : (f s₁ - f s₀) / (s₁ - s₀) = deriv f s₀ := by
        rw [← hF₁_ev.deriv.eq_of_nhds]
        exact le_antisymm (hhigh_le.trans heq_d.symm.le) hlow_le
      have haff := affine_of_slope_eq_left hf_conv hs₀_Icc hs₁_Icc hf_diff_s₀ hs₀₁ hsec_eq
      set L : ℝ → ℝ := fun x ↦ f s₀ + deriv f s₀ * (x - s₀)
      have hL_d : ∀ z, HasDerivAt L (deriv f s₀) z := fun z ↦
        ((hasDerivAt_const z (f s₀)).add
          (((hasDerivAt_id' z).sub_const s₀).const_mul (deriv f s₀))).congr_deriv (by ring)
      have hL_d2 : ∀ z, deriv^[2] L z = 0 := fun z ↦ by
        have hfun : deriv L = fun _ ↦ deriv f s₀ := funext fun y ↦ (hL_d y).deriv
        change deriv (deriv L) z = 0
        rw [hfun, deriv_const]
      refine ⟨L, by fun_prop, fun x ↦ by rw [hL_d2], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [L, hF₁_s₀]
      · rw [(hL_d s₀).deriv, hF₁_ev.deriv.eq_of_nhds]
      · rw [hL_d2, (h_s₀_affine s₀ (deriv f s₀) haff).2]
      · dsimp [L]; rw [← haff s₁ ⟨hs₀₁.le, le_rfl⟩, hF₂_s₁]
      · rw [(hL_d s₁).deriv, ← heq_d, hF₁_ev.deriv.eq_of_nhds]
      · rw [hL_d2, (h_s₁_affine s₀ (deriv f s₀) haff).2]
    · have hsec : F₂ s₁ - F₁ s₀ - deriv F₁ s₀ * (s₁ - s₀) ∈
          Set.Ioo 0 ((deriv F₂ s₁ - deriv F₁ s₀) * (s₁ - s₀)) := by
        have hs01_pos : 0 < s₁ - s₀ := sub_pos.mpr hs₀₁
        refine ⟨?_, ?_⟩
        · by_contra! hle
          have hdiv_le : (f s₁ - f s₀) / (s₁ - s₀) ≤ deriv f s₀ := by
            rw [← hF₁_ev.deriv.eq_of_nhds]
            exact (div_le_iff₀ hs01_pos).mpr (by linarith [hF₁_s₀, hF₂_s₁])
          have hdiv_eq : (f s₁ - f s₀) / (s₁ - s₀) = deriv f s₀ :=
            le_antisymm hdiv_le (hF₁_ev.deriv.eq_of_nhds ▸ hlow_le)
          have haff := affine_of_slope_eq_left hf_conv hs₀_Icc hs₁_Icc hf_diff_s₀ hs₀₁ hdiv_eq
          have hd₂ := (h_s₁_affine s₀ (deriv f s₀) haff).1
          rw [← hF₁_ev.deriv.eq_of_nhds] at hd₂
          exact hlt.ne hd₂.symm
        · by_contra! hle
          have hle_div : deriv f s₁ ≤ (f s₁ - f s₀) / (s₁ - s₀) := by
            rw [← hF₂_ev.deriv.eq_of_nhds]
            exact (le_div_iff₀ hs01_pos).mpr (by linarith [hF₁_s₀, hF₂_s₁])
          have hdiv_eq : (f s₁ - f s₀) / (s₁ - s₀) = deriv f s₁ :=
            le_antisymm (hF₂_ev.deriv.eq_of_nhds ▸ hhigh_le) hle_div
          have haff := affine_of_slope_eq_right hf_conv hs₀_Icc hs₁_Icc hf_diff_s₁ hs₀₁ hdiv_eq
          have hd₁ := (h_s₀_affine s₁ (deriv f s₁) haff).1
          rw [← hF₂_ev.deriv.eq_of_nhds] at hd₁
          exact hlt.ne hd₁
      obtain ⟨u, hu_cd, hu_conv, hw0, hw1, hw2, hwc0, hwc1, hwc2⟩ :=
        Real.exists_convex_contDiff_two_hermite hs₀₁ (F₁ s₀) (deriv F₁ s₀) (deriv^[2] F₁ s₀)
          (F₂ s₁) (deriv F₂ s₁) (deriv^[2] F₂ s₁) (hF₁_d2 s₀) (hF₂_d2 s₁) hlt hsec
      exact ⟨u, hu_cd, deriv2_nonneg_of_convexOn_univ hu_cd hu_conv,
        hw0, hw1, hw2, hwc0, hwc1, hwc2⟩
  set gR : ℝ → ℝ := Real.patchIci s₁ u F₂
  have hgR_cd : ContDiff ℝ 2 gR :=
    Real.contDiff_two_patchIci s₁ hu_cd hF₂_cd hwc0.symm hwc1.symm hwc2.symm
  have hgR_ev : gR =ᶠ[nhds s₀] u :=
    Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hs₀₁)
      fun y hy ↦ Real.patchIci_of_le hy.le u F₂
  have hgR_0 : gR s₀ = F₁ s₀ := hgR_ev.eq_of_nhds.trans hw0
  have hgR_1 : deriv gR s₀ = deriv F₁ s₀ := hgR_ev.deriv.eq_of_nhds.trans hw1
  have hgR_2 : deriv^[2] gR s₀ = deriv^[2] F₁ s₀ := hgR_ev.deriv.deriv.eq_of_nhds.trans hw2
  set g : ℝ → ℝ := Real.patchIci s₀ F₁ gR
  have hg_cd : ContDiff ℝ 2 g :=
    Real.contDiff_two_patchIci s₀ hF₁_cd hgR_cd hgR_0 hgR_1 hgR_2
  have hg_d2_diff : Differentiable ℝ (deriv g) :=
    ((contDiff_succ_iff_deriv.mp
      (show ContDiff ℝ ((1 : ℕ∞ω) + 1) g from hg_cd)).2.2).differentiable (by simp)
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine convexOn_of_deriv2_nonneg' convex_univ
      (hg_cd.differentiable (by norm_num)).differentiableOn
      hg_d2_diff.differentiableOn fun x _ ↦ ?_
    rw [Real.deriv2_patchIci s₀ hF₁_cd hgR_cd hgR_0 hgR_1 hgR_2 x]
    rcases le_or_gt x s₀ with hxs₀ | hs₀x
    · rw [Real.patchIci_of_le hxs₀]; exact hF₁_d2 x
    · rw [Real.patchIci_of_gt hs₀x,
        Real.deriv2_patchIci s₁ hu_cd hF₂_cd hwc0.symm hwc1.symm hwc2.symm x]
      rcases le_or_gt x s₁ with hxs₁ | hs₁x
      · rw [Real.patchIci_of_le hxs₁]; exact hu_d2 x
      · rw [Real.patchIci_of_gt hs₁x]; exact hF₂_d2 x
  refine ⟨g, hg_cd, hg_conv, fun x hx ↦ ?_⟩
  dsimp [g]
  rcases hx with ⟨hαx, hxs₀⟩ | ⟨hs₁x, hxδ⟩
  · rw [Real.patchIci_of_le hxs₀]
    exact hF₁_eq ⟨hαx, hxs₀.trans hs₀_mem.2.le⟩
  · rw [Real.patchIci_of_gt (hs₀₁.trans_le hs₁x)]
    dsimp [gR]
    rcases hs₁x.eq_or_lt with rfl | hs₁x
    · rw [Real.patchIci_of_le le_rfl, hwc0, hF₂_s₁]
    · rw [Real.patchIci_of_gt hs₁x]
      exact hF₂_eq ⟨hs₁_mem.1.le.trans hs₁x.le, hxδ⟩

/-- **Two-interval convex $C^2$ gluing**: given `α < β < γ < δ`, a convex function `f` on
`Set.Icc α δ` that belongs to $C^2$ on `Set.Icc α β` and on `Set.Icc γ δ`, and any `ε > 0`,
there exists a convex function `g` of class $C^2$ on `Set.Icc α δ` such that `f x = g x` for all
`x ∈ Set.Icc α (β - ε) ∪ Set.Icc (γ + ε) δ`. -/
theorem lemmaT11 {α β γ δ : ℝ} (hαβ : α < β) (hβγ : β < γ) (hγδ : γ < δ)
    {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Icc α δ) f)
    (hf_left : ContDiffOn ℝ 2 f (Set.Icc α β))
    (hf_right : ContDiffOn ℝ 2 f (Set.Icc γ δ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 2 g (Set.Icc α δ) ∧ ConvexOn ℝ (Set.Icc α δ) g ∧
      ∀ x ∈ Set.Icc α (β - ε) ∪ Set.Icc (γ + ε) δ, f x = g x := by
  set η : ℝ := min ε (min ((β - α) / 2) ((δ - γ) / 2))
  have hη_pos : 0 < η := by
    dsimp [η]
    exact lt_min hε (lt_min (half_pos (sub_pos.mpr hαβ)) (half_pos (sub_pos.mpr hγδ)))
  have hη_left : η < β - α := by
    have h1 : η ≤ (β - α) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hη_right : η < δ - γ := by
    have h1 : η ≤ (δ - γ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hη_le : η ≤ ε := min_le_left _ _
  obtain ⟨g, hg_cd, hg_conv, hg_eq⟩ :=
    exists_c2_bridge_Icc hαβ hβγ hγδ hf_conv hf_left hf_right hη_pos hη_left hη_right
  refine ⟨g, hg_cd.contDiffOn, hg_conv.subset (Set.subset_univ _) (convex_Icc α δ), ?_⟩
  intro x hx
  rcases hx with ⟨hαx, hxβ⟩ | ⟨hγx, hxδ⟩
  · exact (hg_eq x (Or.inl ⟨hαx, by linarith⟩)).symm
  · exact (hg_eq x (Or.inr ⟨by linarith, hxδ⟩)).symm

private lemma squeeze_of_convexOn_Icc_left {α β γ : ℝ} (hαβ : α < β) (hβγ : β < γ)
    {h : ℝ → ℝ} (hh_conv : ConvexOn ℝ (Set.Icc α γ) h) {x : ℝ} (hx : x ∈ Set.Icc α β) :
    h γ + ((h γ - h β) / (γ - β)) * (x - γ) ≤ h x ∧
      h x ≤ h γ + ((h γ - h α) / (γ - α)) * (x - γ) := by
  have hαγ : α < γ := hαβ.trans hβγ
  have hγα_pos : 0 < γ - α := sub_pos.mpr hαγ
  have hγβ_pos : 0 < γ - β := sub_pos.mpr hβγ
  have hxγ_lt : x < γ := hx.2.trans_lt hβγ
  have hγx_pos : 0 < γ - x := sub_pos.mpr hxγ_lt
  have hα_mem : α ∈ Set.Icc α γ := ⟨le_rfl, hαγ.le⟩
  have hβ_mem : β ∈ Set.Icc α γ := ⟨hαβ.le, hβγ.le⟩
  have hγ_mem : γ ∈ Set.Icc α γ := ⟨hαγ.le, le_rfl⟩
  have hx_mem : x ∈ Set.Icc α γ := ⟨hx.1, hx.2.trans hβγ.le⟩
  refine ⟨?_, ?_⟩
  · set u : ℝ := (γ - β) / (γ - x)
    set v : ℝ := (β - x) / (γ - x)
    have hu : 0 ≤ u := div_nonneg hγβ_pos.le hγx_pos.le
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.2) hγx_pos.le
    have huv : u + v = 1 := by
      dsimp [u, v]
      rw [← add_div, sub_add_sub_cancel, div_self hγx_pos.ne']
    have hcomb : u • x + v • γ = β := by
      simp only [smul_eq_mul, u, v]
      field_simp [hγx_pos.ne']
      ring
    have hconv := hh_conv.2 hx_mem hγ_mem hu hv huv
    rw [hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    have hmul : ((γ - x) / (γ - β)) * h β ≤
        ((γ - x) / (γ - β)) * (u * h x + v * h γ) :=
      mul_le_mul_of_nonneg_left hconv (div_nonneg hγx_pos.le hγβ_pos.le)
    have h1 : ((γ - x) / (γ - β)) * (u * h x + v * h γ) =
        h x + ((β - x) / (γ - β)) * h γ := by
      dsimp [u, v]
      field_simp [hγx_pos.ne', hγβ_pos.ne']
    have h2 : h γ + ((h γ - h β) / (γ - β)) * (x - γ) =
        ((γ - x) / (γ - β)) * h β - ((β - x) / (γ - β)) * h γ := by
      field_simp [hγβ_pos.ne']
      ring
    linarith
  · set u : ℝ := (γ - x) / (γ - α)
    set v : ℝ := (x - α) / (γ - α)
    have hu : 0 ≤ u := div_nonneg hγx_pos.le hγα_pos.le
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.1) hγα_pos.le
    have huv : u + v = 1 := by
      dsimp [u, v]
      rw [← add_div, sub_add_sub_cancel, div_self hγα_pos.ne']
    have hcomb : u • α + v • γ = x := by
      simp only [smul_eq_mul, u, v]
      field_simp [hγα_pos.ne']
      ring
    have hconv := hh_conv.2 hα_mem hγ_mem hu hv huv
    rw [hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    have halg : u * h α + v * h γ = h γ + ((h γ - h α) / (γ - α)) * (x - γ) := by
      dsimp [u, v]
      field_simp [hγα_pos.ne']
      ring
    linarith

private lemma lemmaT10_left {α β γ L : ℝ} (hαβ : α < β) (hβγ : β < γ)
    {f g : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Icc α γ) f)
    (hf_lip : ∀ x ∈ Set.Icc α γ, ∀ y ∈ Set.Icc α γ, |f x - f y| ≤ L * |x - y|)
    (hg_conv : ConvexOn ℝ (Set.Icc α γ) g)
    (hα : f α = g α) (hβ : f β = g β) (hγ : f γ = g γ)
    {x : ℝ} (hx : x ∈ Set.Icc α β) :
    |f x - g x| ≤ 2 * L * |γ - α| := by
  have hαγ : α < γ := hαβ.trans hβγ
  have hγα_pos : 0 < γ - α := sub_pos.mpr hαγ
  have hγβ_pos : 0 < γ - β := sub_pos.mpr hβγ
  have hα_mem : α ∈ Set.Icc α γ := ⟨le_rfl, hαγ.le⟩
  have hβ_mem : β ∈ Set.Icc α γ := ⟨hαβ.le, hβγ.le⟩
  have hγ_mem : γ ∈ Set.Icc α γ := ⟨hαγ.le, le_rfl⟩
  obtain ⟨hf_low, hf_high⟩ := squeeze_of_convexOn_Icc_left hαβ hβγ hf_conv hx
  obtain ⟨hg_low, hg_high⟩ := squeeze_of_convexOn_Icc_left hαβ hβγ hg_conv hx
  simp only [← hα, ← hβ, ← hγ] at hg_low hg_high
  have hL_nonneg : 0 ≤ L := by
    have h1 := hf_lip γ hγ_mem α hα_mem
    rw [abs_of_pos hγα_pos] at h1
    nlinarith [abs_nonneg (f γ - f α)]
  have hγx_nonneg : 0 ≤ γ - x := by linarith [hx.2]
  have hγx_le : γ - x ≤ γ - α := by linarith [hx.1]
  have hterm1 : ((f γ - f α) / (γ - α)) * (x - γ) ≤ L * (γ - α) := by
    have h1 := hf_lip γ hγ_mem α hα_mem
    rw [abs_of_pos hγα_pos] at h1
    have hneg : -(f γ - f α) ≤ L * (γ - α) := (abs_le.mp h1).1 |> fun h ↦ by linarith
    have hdiv : -(f γ - f α) / (γ - α) ≤ L := (div_le_iff₀ hγα_pos).mpr hneg
    calc ((f γ - f α) / (γ - α)) * (x - γ)
        = (-(f γ - f α) / (γ - α)) * (γ - x) := by ring
      _ ≤ L * (γ - x) := mul_le_mul_of_nonneg_right hdiv hγx_nonneg
      _ ≤ L * (γ - α) := mul_le_mul_of_nonneg_left hγx_le hL_nonneg
  have hterm2 : -(((f γ - f β) / (γ - β)) * (x - γ)) ≤ L * (γ - α) := by
    have h1 := hf_lip γ hγ_mem β hβ_mem
    rw [abs_of_pos hγβ_pos] at h1
    have hpos : f γ - f β ≤ L * (γ - β) := (abs_le.mp h1).2
    have hdiv : (f γ - f β) / (γ - β) ≤ L := (div_le_iff₀ hγβ_pos).mpr hpos
    calc -(((f γ - f β) / (γ - β)) * (x - γ))
        = ((f γ - f β) / (γ - β)) * (γ - x) := by ring
      _ ≤ L * (γ - x) := mul_le_mul_of_nonneg_right hdiv hγx_nonneg
      _ ≤ L * (γ - α) := mul_le_mul_of_nonneg_left hγx_le hL_nonneg
  rw [abs_of_pos hγα_pos, abs_le]
  constructor <;> linarith

/-- **Three-point convex oscillation estimate (pointwise)**: if `α < β < γ`, `f` is convex and
`L`-Lipschitz on `Set.Icc α γ`, `g` is convex on `Set.Icc α γ`, and `f` agrees with `g` at `α`,
`β`, and `γ`, then `|f x - g x| ≤ 2 * L * |γ - α|` for every `x ∈ Set.Icc α γ`. -/
theorem lemmaT10_pointwise {α β γ L : ℝ} (hαβ : α < β) (hβγ : β < γ)
    {f g : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Icc α γ) f)
    (hf_lip : ∀ x ∈ Set.Icc α γ, ∀ y ∈ Set.Icc α γ, |f x - f y| ≤ L * |x - y|)
    (hg_conv : ConvexOn ℝ (Set.Icc α γ) g)
    (hα : f α = g α) (hβ : f β = g β) (hγ : f γ = g γ) :
    ∀ x ∈ Set.Icc α γ, |f x - g x| ≤ 2 * L * |γ - α| := by
  intro x hx
  rcases le_total x β with hxβ | hβx
  · exact lemmaT10_left hαβ hβγ hf_conv hf_lip hg_conv hα hβ hγ ⟨hx.1, hxβ⟩
  · have hf'_conv : ConvexOn ℝ (Set.Icc (-γ) (-α)) (fun t ↦ f (-t)) := by
      refine ⟨convex_Icc (-γ) (-α), fun u hu v hv a b ha hb hab ↦ ?_⟩
      have hu' : -u ∈ Set.Icc α γ := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hv' : -v ∈ Set.Icc α γ := ⟨by linarith [hv.2], by linarith [hv.1]⟩
      have hcomb : -(a • u + b • v) = a • (-u) + b • (-v) := by
        simp only [smul_eq_mul]; ring
      simpa only [hcomb] using hf_conv.2 hu' hv' ha hb hab
    have hg'_conv : ConvexOn ℝ (Set.Icc (-γ) (-α)) (fun t ↦ g (-t)) := by
      refine ⟨convex_Icc (-γ) (-α), fun u hu v hv a b ha hb hab ↦ ?_⟩
      have hu' : -u ∈ Set.Icc α γ := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hv' : -v ∈ Set.Icc α γ := ⟨by linarith [hv.2], by linarith [hv.1]⟩
      have hcomb : -(a • u + b • v) = a • (-u) + b • (-v) := by
        simp only [smul_eq_mul]; ring
      simpa only [hcomb] using hg_conv.2 hu' hv' ha hb hab
    have hf'_lip : ∀ u ∈ Set.Icc (-γ) (-α), ∀ v ∈ Set.Icc (-γ) (-α),
        |f (-u) - f (-v)| ≤ L * |u - v| := by
      intro u hu v hv
      have hu' : -u ∈ Set.Icc α γ := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hv' : -v ∈ Set.Icc α γ := ⟨by linarith [hv.2], by linarith [hv.1]⟩
      rw [show u - v = -(-u - -v) by ring, abs_neg]
      exact hf_lip (-u) hu' (-v) hv'
    have hres := lemmaT10_left (by linarith : -γ < -β) (by linarith : -β < -α)
      hf'_conv hf'_lip hg'_conv (by simpa using hγ) (by simpa using hβ) (by simpa using hα)
      (x := -x) ⟨by linarith [hx.2], by linarith [hβx]⟩
    simpa only [neg_neg, show -α - -γ = γ - α by ring] using hres

/-- **Three-point convex oscillation estimate**: if `α < β < γ`, `f` is convex and `L`-Lipschitz
on `Set.Icc α γ`, `g` is convex on `Set.Icc α γ`, and `f` agrees with `g` at `α`, `β`, and `γ`,
then `sSup ((fun x ↦ |f x - g x|) '' Set.Icc α γ) ≤ 2 * L * |γ - α|`. -/
theorem lemmaT10 {α β γ L : ℝ} (hαβ : α < β) (hβγ : β < γ)
    {f g : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Icc α γ) f)
    (hf_lip : ∀ x ∈ Set.Icc α γ, ∀ y ∈ Set.Icc α γ, |f x - f y| ≤ L * |x - y|)
    (hg_conv : ConvexOn ℝ (Set.Icc α γ) g)
    (hα : f α = g α) (hβ : f β = g β) (hγ : f γ = g γ) :
    sSup ((fun x ↦ |f x - g x|) '' Set.Icc α γ) ≤ 2 * L * |γ - α| := by
  have hαγ : α < γ := hαβ.trans hβγ
  have hnonneg : 0 ≤ 2 * L * |γ - α| := by
    have h1 := hf_lip γ ⟨hαγ.le, le_rfl⟩ α ⟨le_rfl, hαγ.le⟩
    nlinarith [abs_nonneg (f γ - f α)]
  refine Real.sSup_le ?_ hnonneg
  rintro _ ⟨x, hx, rfl⟩
  exact lemmaT10_pointwise hαβ hβγ hf_conv hf_lip hg_conv hα hβ hγ x hx

/-! ### 3. Concrete Non-Vacuity Benchmarks -/

/-- Non-vacuity benchmark for `lemmaT11` on a genuinely curved, piecewise-$C^2$ convex function
on `[0, 3]` with jump in second derivative at `3 / 2`. -/
theorem lemmaT11_nonvacuity :
    let f : ℝ → ℝ := fun x ↦ if x ≤ (3 : ℝ) / 2 then 0 else (x - 3 / 2) ^ 2
    ConvexOn ℝ (Set.Icc (0 : ℝ) 3) f ∧
      ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1) ∧
      ContDiffOn ℝ 2 f (Set.Icc (2 : ℝ) 3) ∧
      ∃ g : ℝ → ℝ, ContDiffOn ℝ 2 g (Set.Icc (0 : ℝ) 3) ∧ ConvexOn ℝ (Set.Icc (0 : ℝ) 3) g ∧
        ∀ x ∈ Set.Icc (0 : ℝ) (1 - 1 / 2) ∪ Set.Icc (2 + 1 / 2) 3, f x = g x := by
  intro f
  have hfL_eq : Set.EqOn f (fun _ ↦ (0 : ℝ)) (Set.Icc (0 : ℝ) (3 / 2)) := by
    intro x hx
    dsimp [f]
    split_ifs
    · rfl
    · exfalso; linarith [hx.2]
  have hfR_eq : Set.EqOn f (fun x ↦ (x - 3 / 2) ^ 2) (Set.Icc ((3 : ℝ) / 2) 3) := by
    intro x hx
    dsimp [f]
    split_ifs with h
    · rw [le_antisymm h hx.1]; norm_num
    · rfl
  have hconvL : ConvexOn ℝ (Set.Icc (0 : ℝ) (3 / 2)) f :=
    (convexOn_const (0 : ℝ) (convex_Icc 0 (3 / 2))).congr hfL_eq.symm
  have hconvR : ConvexOn ℝ (Set.Icc ((3 : ℝ) / 2) 3) f := by
    have hd : ∀ z : ℝ, HasDerivAt (fun t : ℝ ↦ (t - 3 / 2) ^ 2) (2 * (z - 3 / 2)) z := fun z ↦
      (((hasDerivAt_id' z).sub_const (3 / 2)).pow 2).congr_deriv (by ring)
    have hquad : ConvexOn ℝ Set.univ (fun x : ℝ ↦ (x - 3 / 2) ^ 2) := by
      refine Monotone.convexOn_univ_of_deriv (fun z ↦ (hd z).differentiableAt)
        fun x y hxy ↦ ?_
      rw [(hd x).deriv, (hd y).deriv]
      linarith
    exact (hquad.subset (Set.subset_univ _) (convex_Icc (3 / 2) 3)).congr hfR_eq.symm
  have hsupp : ∀ w ∈ Set.Icc (0 : ℝ) 3, f (3 / 2) + (0 : ℝ) * (w - 3 / 2) ≤ f w := by
    intro w _
    have hf_mid : f (3 / 2) = 0 := by
      dsimp [f]
      split_ifs
      · rfl
      · exfalso; linarith
    rw [hf_mid, zero_mul, add_zero]
    dsimp [f]
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have hf_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 3) f :=
    ConvexOn.of_breakpoint (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 : ℝ) / 2 < 3)
      hconvL hconvR hsupp
  have hf_left : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1) := by
    refine (contDiffOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
    dsimp [f]
    split_ifs
    · rfl
    · exfalso; linarith [hx.2]
  have hf_right : ContDiffOn ℝ 2 f (Set.Icc (2 : ℝ) 3) := by
    have hcd : ContDiffOn ℝ 2 (fun x : ℝ ↦ (x - 3 / 2) ^ 2) (Set.Icc (2 : ℝ) 3) := by fun_prop
    refine hcd.congr fun x hx ↦ ?_
    dsimp [f]
    split_ifs with h
    · exfalso; linarith [hx.1]
    · rfl
  exact ⟨hf_conv, hf_left, hf_right,
    lemmaT11 (by norm_num) (by norm_num) (by norm_num) hf_conv hf_left hf_right (by norm_num)⟩

/-- Non-vacuity benchmark for `lemmaT10` on distinct strictly convex polynomials
`x ↦ (x - 1) ^ 2` and `x ↦ (x - 1) ^ 4` agreeing at `0`, `1`, and `2`. -/
theorem lemmaT10_nonvacuity :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 2) (fun x ↦ (x - 1) ^ 2) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 2, ∀ y ∈ Set.Icc (0 : ℝ) 2,
        |(x - 1) ^ 2 - (y - 1) ^ 2| ≤ 2 * |x - y|) ∧
      ConvexOn ℝ (Set.Icc (0 : ℝ) 2) (fun x ↦ (x - 1) ^ 4) ∧
      ((0 - 1 : ℝ) ^ 2 = (0 - 1) ^ 4 ∧ (1 - 1 : ℝ) ^ 2 = (1 - 1) ^ 4 ∧
        (2 - 1 : ℝ) ^ 2 = (2 - 1) ^ 4) ∧
      sSup ((fun x : ℝ ↦ |(x - 1) ^ 2 - (x - 1) ^ 4|) '' Set.Icc (0 : ℝ) 2) ≤
        2 * (2 : ℝ) * |(2 : ℝ) - 0| := by
  have hf_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 2) (fun x ↦ (x - 1) ^ 2) := by
    have hd : ∀ z : ℝ, HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (2 * (z - 1)) z := fun z ↦
      (((hasDerivAt_id' z).sub_const 1).pow 2).congr_deriv (by ring)
    refine (Monotone.convexOn_univ_of_deriv (fun z ↦ (hd z).differentiableAt)
      fun x y hxy ↦ ?_).subset (Set.subset_univ _) (convex_Icc 0 2)
    rw [(hd x).deriv, (hd y).deriv]
    linarith
  have hf_lip : ∀ x ∈ Set.Icc (0 : ℝ) 2, ∀ y ∈ Set.Icc (0 : ℝ) 2,
      |(x - 1) ^ 2 - (y - 1) ^ 2| ≤ 2 * |x - y| := by
    intro x hx y hy
    have hdiff : (x - 1) ^ 2 - (y - 1) ^ 2 = (x + y - 2) * (x - y) := by ring
    have habs : |x + y - 2| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    rw [hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  have hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 2) (fun x ↦ (x - 1) ^ 4) := by
    have hd : ∀ z : ℝ, HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 4) (4 * (z - 1) ^ 3) z := fun z ↦
      (((hasDerivAt_id' z).sub_const 1).pow 4).congr_deriv (by ring)
    refine (Monotone.convexOn_univ_of_deriv (fun z ↦ (hd z).differentiableAt)
      fun x y hxy ↦ ?_).subset (Set.subset_univ _) (convex_Icc 0 2)
    rw [(hd x).deriv, (hd y).deriv]
    have hpow : (x - 1) ^ 3 ≤ (y - 1) ^ 3 :=
      (Odd.strictMono_pow (by decide : Odd 3)).monotone (by linarith)
    linarith
  have hpts : (0 - 1 : ℝ) ^ 2 = (0 - 1) ^ 4 ∧ (1 - 1 : ℝ) ^ 2 = (1 - 1) ^ 4 ∧
      (2 - 1 : ℝ) ^ 2 = (2 - 1) ^ 4 := by
    norm_num
  exact ⟨hf_conv, hf_lip, hg_conv, hpts,
    lemmaT10 (by norm_num) (by norm_num) hf_conv hf_lip hg_conv hpts.1 hpts.2.1 hpts.2.2⟩

end Papers.arxiv_2505_22975
