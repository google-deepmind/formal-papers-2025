/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengyu Li, Zhigang Wang, "Combinatorial
   Calabi flow for ideal circle pattern", arXiv:2501.01678v1, https://arxiv.org/abs/2501.01678,
   DOI: https://doi.org/10.1007/s12220-025-01993-7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01678.Preliminaries
public import Papers.arxiv_2501_01678.TwoCircleTriangles
public import PaperLib.Analysis.ODE.CompactExit

import Papers.arxiv_2501_01678.BobenkoSpringborn
import PaperLib.Analysis.Convex.SublevelCoercivity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Combinatorial Calabi Flow in Hyperbolic Background Geometry (Section 3)

This module formalizes Section 3 (together with the uniform two-circle decay form of Lemma 3 and
both the sharp statement and boundary counterexample for Lemma 7) of Shengyu Li and Zhigang Wang,
*Combinatorial Calabi flow for ideal circle pattern* (`arXiv:2501.01678v1`), under standard Lean
axioms:

1. **Uniform two-circle hyperbolic angle decay (Lemma 3)**:
   - `exists_radius_hyperTwoCircleAngle_lt_uniform`: $\vartheta_i(\Theta_k, r_i, r_j) < \varepsilon$
     for $r_i > M$ uniformly over all $r_j > 0$.
2. **Coercivity of strictly convex functions (Lemma 7) & boundary sharpness**:
   - `strictConvexOn_unique_global_min`: part (i), uniqueness of the global minimum at a critical
     point $p \in \Omega$.
   - `tendsto_atTop_of_strictConvexOn_open`, `tendsto_atTop_of_strictConvexOn_interior`: sharp
     part (ii) on open convex domains and when $p \in \mathrm{int}(\Omega)$
     ($\lim_{\|x\| \to +\infty, x \in \Omega} f(x) = +\infty$).
   - `not_lemma_3_4_1_without_interior`: explicit counterexample showing part (ii) fails on
     a non-open unbounded convex set $\Omega = \{(x, y) \in \mathbb{R}^2 \mid x > 0, y > 0\} \cup
     \{(0, 0)\}$ when the critical point $p = (0, 0)$ lies on $\partial\Omega$.
3. **Hyperbolic Calabi flow in $u$- and $r$-coordinates (Eq. (3.1) & Eq. (1.4))**:
   - `hyperCalabiFieldU`, `hyperCurvaturePartialR`, `hyperCalabiFieldR`, chain-rule equivalence
     `isGlobalForwardODESol_hyperCalabiFieldR_iff`, potential `hyperCalabiPsi`, Lyapunov function
     `hyperCalabiLambda`, and Lemma 6 (`tendsto_hyperCalabiLambda_atTop`).
4. **Long-time existence (Theorem 2) & exponential convergence (Theorem 3)**:
   - `hyperCalabiFlowU_global_existence`, `hyperCalabiEnergy`,
     `hyperCalabiFlowU_exp_convergence`, and radius-coordinate flow convergence
     `hyperCalabiFlowR_global_exp_convergence` (hyperbolic half of Theorem 1).

## Main declarations

* `Papers.arxiv_2501_01678.exists_radius_hyperTwoCircleAngle_lt_uniform`
* `Papers.arxiv_2501_01678.strictConvexOn_unique_global_min`,
  `Papers.arxiv_2501_01678.tendsto_atTop_of_strictConvexOn_open`,
  `Papers.arxiv_2501_01678.tendsto_atTop_of_strictConvexOn_interior`,
  `Papers.arxiv_2501_01678.lemma7CounterexampleDom`,
  `Papers.arxiv_2501_01678.lemma7CounterexampleFn`,
  `Papers.arxiv_2501_01678.not_lemma_3_4_1_without_interior`
* `Papers.arxiv_2501_01678.hyperCalabiFieldU`,
  `Papers.arxiv_2501_01678.hyperCurvaturePartialR`,
  `Papers.arxiv_2501_01678.hyperCalabiFieldR`,
  `Papers.arxiv_2501_01678.isGlobalForwardODESol_hyperCalabiFieldR_iff`,
  `Papers.arxiv_2501_01678.hyperCalabiPsi`,
  `Papers.arxiv_2501_01678.hyperCalabiLambda`,
  `Papers.arxiv_2501_01678.tendsto_hyperCalabiLambda_atTop`
* `Papers.arxiv_2501_01678.hyperCalabiFlowU_global_existence`,
  `Papers.arxiv_2501_01678.hyperCalabiEnergy`,
  `Papers.arxiv_2501_01678.hyperCalabiFlowU_exp_convergence`,
  `Papers.arxiv_2501_01678.hyperCalabiFlowR_global_exp_convergence`

## Source correspondence

Read against `ideal-circle-pattern.tex` (`arXiv:2501.01678v1`):
* Section 2, Lemma 3: `exists_radius_hyperTwoCircleAngle_lt_uniform`.
* Section 3.1, flow Eq. (3.1), Eq. (1.4), Lemma 6, Lemma 7:
  `hyperCalabiFieldU`, `hyperCurvaturePartialR`, `hyperCalabiFieldR`,
  `isGlobalForwardODESol_hyperCalabiFieldR_iff`, `hyperCalabiPsi`, `hyperCalabiLambda`,
  `strictConvexOn_unique_global_min`, `tendsto_atTop_of_strictConvexOn_open`,
  `tendsto_atTop_of_strictConvexOn_interior`, `not_lemma_3_4_1_without_interior`,
  `tendsto_hyperCalabiLambda_atTop`.
* Section 3.2, Theorem 2: `hyperCalabiFlowU_global_existence`.
* Section 3.3, Theorem 3 and hyperbolic Theorem 1:
  `hyperCalabiEnergy`, `hyperCalabiFlowU_exp_convergence`,
  `hyperCalabiFlowR_global_exp_convergence`.
-/

public section

namespace Papers.arxiv_2501_01678

open DiscreteConformal Filter ODE Set
open scoped ContDiff Matrix Topology

/-! ### 1. Uniform Lemma 3 and Lemma 7 (Sharp Coercivity + Boundary Counterexample) -/

section ConvexPreliminaries

/-- Uniform version of Lemma 3: for fixed $\Theta_k \in (0, \pi)$ and any
$\varepsilon > 0$, there exists $M > 0$ independent of $r_j$ such that
$\vartheta_i(\Theta_k, r_i, r_j) < \varepsilon$ for all $r_i > M$ and all $r_j > 0$. -/
theorem exists_radius_hyperTwoCircleAngle_lt_uniform {Θ_k ε : ℝ}
    (hΘ0 : 0 < Θ_k) (hΘpi : Θ_k < Real.pi) (hε : 0 < ε) :
    ∃ M > 0, ∀ r_i > M, ∀ r_j > 0, hyperTwoCircleAngle Θ_k r_i r_j < ε := by
  have hsin_Θ : 0 < Real.sin Θ_k := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘpi
  have hcos_gt : -1 < Real.cos Θ_k :=
    Real.cos_pi.symm.trans_lt
      (Real.strictAntiOn_cos ⟨hΘ0.le, hΘpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hΘpi)
  have hcos_lt : Real.cos Θ_k < 1 :=
    (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hΘ0.le, hΘpi.le⟩ hΘ0).trans_eq Real.cos_zero
  set δ := min (ε / 2) (Real.pi / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by positivity)
  have hδ_lt_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ_le_pi4 : δ ≤ Real.pi / 4 := min_le_right _ _
  have hδ_lt_pi : δ < Real.pi := by linarith [Real.pi_pos]
  have hsin_δ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
  have hcos_δ : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set K := Real.cos δ / Real.sin δ
  have hK_pos : 0 < K := div_pos hcos_δ hsin_δ
  set a := (1 + Real.cos Θ_k) / 2
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  set B := max 1 ((K * Real.sin Θ_k + 1) / a)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let M : ℝ := max 1 (Real.log B) + 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith [le_max_left (1 : ℝ) (Real.log B)]
  refine ⟨M, hM_pos, fun r_i hri_gt r_j hrj ↦ ?_⟩
  have hri : 0 < r_i := lt_trans hM_pos hri_gt
  have hsi : 0 < Real.sinh r_i := Real.sinh_pos_iff.mpr hri
  have hsj : 0 < Real.sinh r_j := Real.sinh_pos_iff.mpr hrj
  set c := Real.cosh r_i * Real.cosh r_j + Real.sinh r_i * Real.sinh r_j * Real.cos Θ_k
  have hc1 : 1 < c := by
    have h1 : 1 ≤ Real.cosh (r_i - r_j) := Real.one_le_cosh (r_i - r_j)
    rw [Real.cosh_sub] at h1
    nlinarith [mul_pos hsi hsj]
  set l := hyperTwoCircleDist Θ_k r_i r_j
  have hl_def : l = Real.arcosh c := hyperTwoCircleDist_apply Θ_k r_i r_j
  have hcl : Real.cosh l = c := by rw [hl_def]; exact Real.cosh_arcosh hc1.le
  have hl_pos : 0 < l := lt_of_le_of_ne (by rw [hl_def]; exact Real.arcosh_nonneg hc1.le)
    fun h0 ↦ by rw [← h0, Real.cosh_zero] at hcl; linarith
  have hsl : 0 < Real.sinh l := Real.sinh_pos_iff.mpr hl_pos
  set N := Real.sinh r_i * Real.cosh r_j + Real.cosh r_i * Real.sinh r_j * Real.cos Θ_k
  set D := Real.sinh r_j * Real.sin Θ_k
  have hD : 0 < D := mul_pos hsj hsin_Θ
  have hsl_sq : Real.sinh l ^ 2 = N ^ 2 + D ^ 2 := by
    have hid : c ^ 2 - 1 = N ^ 2 + D ^ 2 := by
      dsimp only [c, N, D]
      linear_combination (Real.cosh r_j ^ 2 - Real.sinh r_j ^ 2 * Real.cos Θ_k ^ 2) *
        Real.cosh_sq_sub_sinh_sq r_i + Real.cosh_sq_sub_sinh_sq r_j -
        Real.sinh r_j ^ 2 * Real.cos_sq_add_sin_sq Θ_k
    rw [← hcl] at hid
    linear_combination hid - Real.cosh_sq_sub_sinh_sq l
  have hnum : Real.cosh r_i * Real.cosh l - Real.cosh r_j = Real.sinh r_i * N := by
    rw [hcl]; dsimp only [c, N]
    linear_combination Real.cosh r_j * Real.cosh_sq_sub_sinh_sq r_i
  have hexp_gt : B < Real.exp r_i := by
    rw [← Real.exp_log hB_pos]
    exact Real.exp_lt_exp.mpr (by dsimp only [M] at hri_gt; linarith [le_max_right 1 (Real.log B)])
  have hlin_gt : K * Real.sin Θ_k < Real.sinh r_i + Real.cos Θ_k * Real.cosh r_i := by
    have hexp_neg : Real.exp (-r_i) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hexp_neg_pos : 0 < Real.exp (-r_i) := Real.exp_pos _
    have hcomb : Real.sinh r_i + Real.cos Θ_k * Real.cosh r_i =
        a * Real.exp r_i - ((1 - Real.cos Θ_k) / 2) * Real.exp (-r_i) := by
      rw [Real.sinh_eq, Real.cosh_eq]; dsimp only [a]; ring
    have haB : K * Real.sin Θ_k + 1 ≤ a * B := by
      have := (div_le_iff₀ ha_pos).mp (le_max_right 1 ((K * Real.sin Θ_k + 1) / a))
      linarith
    rw [hcomb]; nlinarith
  have hN_gt : K * D < N := by
    have hcj_gt : Real.sinh r_j < Real.cosh r_j := Real.sinh_lt_cosh r_j
    have h1 : (Real.sinh r_i + Real.cos Θ_k * Real.cosh r_i) * Real.sinh r_j < N := by
      dsimp only [N]; nlinarith
    have h2 : K * D < (Real.sinh r_i + Real.cos Θ_k * Real.cosh r_i) * Real.sinh r_j := by
      dsimp only [D]; nlinarith
    exact lt_trans h2 h1
  have hN_pos : 0 < N := lt_trans (mul_pos hK_pos hD) hN_gt
  have hsinN : Real.cos δ * D < Real.sin δ * N := by
    have := mul_lt_mul_of_pos_left hN_gt hsin_δ
    rwa [show Real.sin δ * (K * D) = Real.cos δ * D by
      dsimp only [K]; field_simp [hsin_δ.ne']] at this
  have hsq_cmp : (Real.cos δ * Real.sinh l) ^ 2 < N ^ 2 := by
    rw [mul_pow, hsl_sq]
    have hsq1 : (Real.cos δ * D) ^ 2 < (Real.sin δ * N) ^ 2 :=
      sq_lt_sq.mpr (by
        rw [abs_of_pos (mul_pos hcos_δ hD), abs_of_pos (mul_pos hsin_δ hN_pos)]
        exact hsinN)
    linear_combination hsq1 + N ^ 2 * Real.cos_sq_add_sin_sq δ
  have hcos_lt_Q : Real.cos δ < N / Real.sinh l := by
    rw [lt_div_iff₀ hsl]
    exact (sq_lt_sq₀ (mul_nonneg hcos_δ.le hsl.le) hN_pos.le).mp hsq_cmp
  have hQ_le_one : N / Real.sinh l ≤ 1 := by
    rw [div_le_one hsl]
    exact (sq_le_sq₀ hN_pos.le hsl.le).mp (by rw [hsl_sq]; linarith [sq_nonneg D])
  have hquot_eq : (Real.cosh r_i * Real.cosh l - Real.cosh r_j) /
      (Real.sinh r_i * Real.sinh l) = N / Real.sinh l := by
    rw [hnum]; field_simp [hsi.ne', hsl.ne']
  rw [hyperTwoCircleAngle_apply, show hyperTwoCircleDist Θ_k r_i r_j = l from rfl, hquot_eq]
  have harc : Real.arccos (N / Real.sinh l) < δ := by
    conv_rhs => rw [← Real.arccos_cos hδ_pos.le hδ_lt_pi.le]
    exact Real.arccos_lt_arccos (by linarith) hcos_lt_Q hQ_le_one
  exact lt_trans harc hδ_lt_eps

/-- **Lemma 7(i)**: if `f` is strictly convex on a convex set `Ω`, `p ∈ Ω`,
and `f` has Fréchet derivative `g` at `p` vanishing along `Ω - p`, then `p` is the unique global
minimum point of `f` on `Ω`. -/
theorem strictConvexOn_unique_global_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {f : E → ℝ} {g : E →L[ℝ] ℝ} {p : E}
    (hf : StrictConvexOn ℝ Ω f) (hp : p ∈ Ω) (hf' : HasFDerivAt f g p)
    (hg : ∀ x ∈ Ω, g (x - p) = 0) :
    (∀ x ∈ Ω, f p ≤ f x) ∧ ∀ x ∈ Ω, f x = f p → x = p := by
  have hmin : IsMinOn f Ω p := fun x hx ↦ by
    have hle := hf.convexOn.add_apply_sub_le_of_hasFDerivAt hp hf' hx
    rw [hg x hx, add_zero] at hle
    exact hle
  refine ⟨fun x hx ↦ hmin hx, fun x hx heq ↦ ?_⟩
  have hmin_x : IsMinOn f Ω x := fun y hy ↦ heq.symm ▸ hmin hy
  exact hf.eq_of_isMinOn hmin_x hmin hx hp

/-- **Lemma 7(ii) (sharp open-domain form)** (`[GHZ1, Lemma 2.8]`): if
`Ω` is an open convex subset of a finite-dimensional real normed space `E`, `f` is strictly convex
on `Ω`, and `p ∈ Ω` is a critical point (`HasFDerivAt f 0 p`), then `f(x) → +∞` as `‖x‖ → +∞`
within `Ω`. -/
theorem tendsto_atTop_of_strictConvexOn_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Set E} {f : E → ℝ} {p : E}
    (hΩ_open : IsOpen Ω) (hf : StrictConvexOn ℝ Ω f) (hp : p ∈ Ω)
    (hf' : HasFDerivAt f (0 : E →L[ℝ] ℝ) p) (M : ℝ) :
    ∃ R > 0, ∀ x ∈ Ω, R ≤ ‖x‖ → M ≤ f x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open p hp
  have hbdd := Convex.isBounded_sublevel_on_convex_of_hasFDerivAt_zero_of_strictConvexOn
    hf.convexOn hball hf' hr (hf.subset hball (convex_ball p r)) M
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hbdd
  let R := max R₀ 0 + 1
  refine ⟨R, by positivity, fun x hxΩ hxR ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hmem : x ∈ Metric.closedBall (0 : E) R₀ := hR₀ ⟨hxΩ, hlt.le⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  linarith [le_max_left R₀ 0]

/-- **Lemma 7(ii) (sharp interior-point form)** (`[GHZ1, Lemma 2.8]`): if
`Ω` is a convex subset of a finite-dimensional real normed space `E`, `f` is strictly convex on `Ω`,
and `p ∈ interior Ω` is a critical point (`HasFDerivAt f 0 p`), then `f(x) → +∞` as `‖x‖ → +∞`
within `Ω`. -/
theorem tendsto_atTop_of_strictConvexOn_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set E} {f : E → ℝ} {p : E}
    (hf : StrictConvexOn ℝ Ω f) (hp_int : p ∈ interior Ω)
    (hf' : HasFDerivAt f (0 : E →L[ℝ] ℝ) p) :
    Tendsto f (comap norm atTop ⊓ 𝓟 Ω) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
  have hbdd := Convex.isBounded_sublevel_on_convex_of_hasFDerivAt_zero_of_strictConvexOn
    hf.convexOn hball hf' hr (hf.subset hball (convex_ball p r)) M
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hbdd
  let R := max R₀ 0 + 1
  refine Filter.mem_inf_of_inter (Filter.preimage_mem_comap (Filter.mem_atTop R))
    (Filter.mem_principal_self _) fun x ⟨hxR, hxΩ⟩ ↦ ?_
  change R ≤ ‖x‖ at hxR
  change M ≤ f x
  by_contra hlt
  have hmem : x ∈ Metric.closedBall (0 : E) R₀ := hR₀ ⟨hxΩ, (le_of_not_ge hlt)⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  linarith [le_max_left R₀ 0]

/-- Non-open unbounded convex domain in $\mathbb{R}^2$ for the Lemma 7(ii) boundary sharpness
counterexample: $\Omega = \{(x, y) \in \mathbb{R}^2 \mid x > 0 \wedge y > 0\} \cup \{(0, 0)\}$. -/
@[nolint defsWithUnderscore]
def lemma7CounterexampleDom : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} ∪ {(0, 0)}

lemma lemma7CounterexampleDom_def :
    lemma7CounterexampleDom = {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} ∪ {(0, 0)} := by rfl

/-- Smooth counterexample function $f(x, y) = y^2 (1 + e^{-x})$ on $\mathbb{R}^2$. -/
@[nolint defsWithUnderscore]
noncomputable def lemma7CounterexampleFn (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 * (1 + Real.exp (-z.1))

lemma lemma7CounterexampleFn_def (z : ℝ × ℝ) :
    lemma7CounterexampleFn z = z.2 ^ 2 * (1 + Real.exp (-z.1)) := by rfl

@[simp, grind =]
lemma lemma7CounterexampleFn_apply (x y : ℝ) :
    lemma7CounterexampleFn (x, y) = y ^ 2 * (1 + Real.exp (-x)) := by rfl

/-- **Boundary Counterexample to Literal Lemma 7(ii)**: without requiring
$\Omega$ to be open (or $p$ to lie in the relative interior of $\Omega$), `lemma7CounterexampleDom`
is convex and unbounded, `lemma7CounterexampleFn` is $C^\infty$ and strictly convex on
`lemma7CounterexampleDom` with critical point $p = (0, 0) \in \Omega$, yet along
$z_n = (n + 1, (n + 1)^{-1}) \in \Omega$ we have $\|z_n\| \to +\infty$ while $f(z_n) \to 0$. -/
theorem not_lemma_3_4_1_without_interior :
    Convex ℝ lemma7CounterexampleDom ∧
    ¬ Bornology.IsBounded lemma7CounterexampleDom ∧
    ContDiff ℝ ⊤ lemma7CounterexampleFn ∧
    StrictConvexOn ℝ lemma7CounterexampleDom lemma7CounterexampleFn ∧
    (0, 0) ∈ lemma7CounterexampleDom ∧
    HasFDerivAt lemma7CounterexampleFn (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) ∧
    ∃ z : ℕ → ℝ × ℝ, (∀ n, z n ∈ lemma7CounterexampleDom) ∧
      Tendsto (fun n ↦ ‖z n‖) atTop atTop ∧
      Tendsto (fun n ↦ lemma7CounterexampleFn (z n)) atTop (𝓝 0) := by
  have hconv_dom : Convex ℝ lemma7CounterexampleDom := by
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using hy
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [add_zero] at hab; subst hab; simpa using hx
    rcases hx with ⟨hx1, hx2⟩ | rfl <;> rcases hy with ⟨hy1, hy2⟩ | rfl
    · exact Or.inl ⟨by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; positivity,
        by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; positivity⟩
    · exact Or.inl
        ⟨by simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.fst_add, Prod.smul_fst, add_zero]
            positivity,
         by simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.snd_add, Prod.smul_snd, add_zero]
            positivity⟩
    · exact Or.inl
        ⟨by simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.fst_add, Prod.smul_fst, zero_add]
            positivity,
         by simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.snd_add, Prod.smul_snd, zero_add]
            positivity⟩
    · exact Or.inr (by simp)
  have hunb_dom : ¬ Bornology.IsBounded lemma7CounterexampleDom := by
    intro hbdd
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hbdd
    let x : ℝ := max R 0 + 1
    have hx : 0 < x := by dsimp only [x]; positivity
    have hmem := hR (show (x, (1 : ℝ)) ∈ lemma7CounterexampleDom from Or.inl ⟨hx, zero_lt_one⟩)
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_mk, Real.norm_eq_abs,
      Real.norm_eq_abs] at hmem
    have hle : x ≤ max |x| |(1 : ℝ)| := (le_abs_self x).trans (le_max_left _ _)
    dsimp only [x] at hle hmem; linarith [le_max_left R 0]
  have hsmooth : ContDiff ℝ ⊤ lemma7CounterexampleFn := by
    rw [show lemma7CounterexampleFn = fun z : ℝ × ℝ ↦ z.2 ^ 2 * (1 + Real.exp (-z.1)) from rfl]
    exact (contDiff_snd.pow 2).mul (contDiff_const.add contDiff_fst.neg.exp)
  have hfderiv0 : HasFDerivAt lemma7CounterexampleFn (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
      simpa using ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).pow 2
    have h2 : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ 1 + Real.exp (-z.1)) (0, 0) := by
      fun_prop
    exact (h1.mul h2.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hstrict : StrictConvexOn ℝ lemma7CounterexampleDom lemma7CounterexampleFn := by
    refine ⟨hconv_dom, fun z₁ hz₁ z₂ hz₂ hne a b ha hb hab ↦ ?_⟩
    let v : ℝ × ℝ := z₂ - z₁
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne.symm
    let φ : ℝ → ℝ := fun s ↦ (z₁.2 + s * v.2) ^ 2 * (1 + Real.exp (-(z₁.1 + s * v.1)))
    let φ₁ : ℝ → ℝ := fun s ↦
      2 * (z₁.2 + s * v.2) * v.2 * (1 + Real.exp (-(z₁.1 + s * v.1))) -
        (z₁.2 + s * v.2) ^ 2 * Real.exp (-(z₁.1 + s * v.1)) * v.1
    let φ₂ : ℝ → ℝ := fun s ↦
      Real.exp (-(z₁.1 + s * v.1)) * ((z₁.2 + s * v.2) * v.1 - 2 * v.2) ^ 2 +
        2 * (1 - Real.exp (-(z₁.1 + s * v.1))) * v.2 ^ 2
    have hd1 : ∀ s : ℝ, HasDerivAt φ (φ₁ s) s := fun s ↦ by
      have hy : HasDerivAt (fun t : ℝ ↦ z₁.2 + t * v.2) v.2 s := by
        simpa using ((hasDerivAt_id s).mul_const v.2).const_add z₁.2
      have hx : HasDerivAt (fun t : ℝ ↦ -(z₁.1 + t * v.1)) (-v.1) s :=
        ((((hasDerivAt_id s).mul_const v.1).const_add z₁.1).neg).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
      have he : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-(z₁.1 + t * v.1)))
          (Real.exp (-(z₁.1 + s * v.1)) * (-v.1)) s := by
        simpa using (Real.hasDerivAt_exp _).comp s hx |>.const_add 1
      refine (((hy.pow 2).mul he).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [Pi.pow_apply, φ₁]; ring
    have hd2 : ∀ s : ℝ, HasDerivAt φ₁ (φ₂ s) s := fun s ↦ by
      have hy : HasDerivAt (fun t : ℝ ↦ z₁.2 + t * v.2) v.2 s := by
        simpa using ((hasDerivAt_id s).mul_const v.2).const_add z₁.2
      have hx : HasDerivAt (fun t : ℝ ↦ -(z₁.1 + t * v.1)) (-v.1) s :=
        ((((hasDerivAt_id s).mul_const v.1).const_add z₁.1).neg).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
      have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-(z₁.1 + t * v.1)))
          (Real.exp (-(z₁.1 + s * v.1)) * (-v.1)) s :=
        (Real.hasDerivAt_exp _).comp s hx
      have ht1 : HasDerivAt (fun t : ℝ ↦
          (2 * (z₁.2 + t * v.2) * v.2) * (1 + Real.exp (-(z₁.1 + t * v.1))))
          ((2 * v.2 * v.2) * (1 + Real.exp (-(z₁.1 + s * v.1))) +
            (2 * (z₁.2 + s * v.2) * v.2) * (Real.exp (-(z₁.1 + s * v.1)) * (-v.1))) s :=
        ((hy.const_mul 2).mul_const v.2).mul (he.const_add 1)
      have ht2 := (hy.pow 2).mul (he.mul_const v.1)
      refine ((ht1.sub ht2).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by
          dsimp only [φ₁, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring)).congr_deriv ?_
      simp only [Pi.pow_apply, φ₂]; ring
    have hφ_sc : StrictConvexOn ℝ (Icc (0 : ℝ) 1) φ := by
      refine strictConvexOn_of_deriv2_pos (convex_Icc 0 1)
        (fun s _ ↦ (hd1 s).continuousAt.continuousWithinAt) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hderiv_eq : deriv φ = φ₁ := funext fun t ↦ (hd1 t).deriv
      change 0 < deriv (deriv φ) s
      rw [hderiv_eq, (hd2 s).deriv]
      have hseg : z₁ + s • v ∈ lemma7CounterexampleDom := by
        rw [show z₁ + s • v = (1 - s) • z₁ + s • z₂ by simp [v]; module]
        exact hconv_dom hz₁ hz₂ (sub_nonneg.mpr hs.2.le) hs.1.le (sub_add_cancel 1 s)
      have hpos_seg : 0 < z₁.1 + s * v.1 ∧ 0 < z₁.2 + s * v.2 := by
        rcases hseg with ⟨h1, h2⟩ | h0
        · simpa using ⟨h1, h2⟩
        · exfalso
          have h1s : 0 < 1 - s := sub_pos.mpr hs.2
          have hz1_nn : 0 ≤ z₁.1 ∧ 0 ≤ z₁.2 := by
            rcases hz₁ with ⟨p1, p2⟩ | rfl <;> [exact ⟨p1.le, p2.le⟩; exact ⟨le_rfl, le_rfl⟩]
          have hz2_nn : 0 ≤ z₂.1 ∧ 0 ≤ z₂.2 := by
            rcases hz₂ with ⟨p1, p2⟩ | rfl <;> [exact ⟨p1.le, p2.le⟩; exact ⟨le_rfl, le_rfl⟩]
          have hcomb : (1 - s) • z₁ + s • z₂ = (0, 0) := by
            rw [← h0]; simp [v]; module
          have hc1 := congrArg Prod.fst hcomb
          have hc2 := congrArg Prod.snd hcomb
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at hc1 hc2
          exact hne (Prod.ext (by nlinarith [hs.1]) (by nlinarith [hs.1]))
      have hexp_pos : 0 < Real.exp (-(z₁.1 + s * v.1)) := Real.exp_pos _
      have hexp_lt : Real.exp (-(z₁.1 + s * v.1)) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith [hpos_seg.1])
      dsimp only [φ₂]
      by_cases hv2 : v.2 = 0
      · have hv1 : v.1 ≠ 0 := fun hv1 ↦ hv_ne (Prod.ext hv1 hv2)
        have hz12 : 0 < z₁.2 := by
          have hp2 := hpos_seg.2
          rw [hv2, mul_zero, add_zero] at hp2
          exact hp2
        have hnz : (z₁.2 + s * v.2) * v.1 - 2 * v.2 ≠ 0 := by
          rw [hv2, mul_zero, add_zero, mul_zero, sub_zero]
          exact mul_ne_zero hz12.ne' hv1
        have hsq_pos : 0 < ((z₁.2 + s * v.2) * v.1 - 2 * v.2) ^ 2 := sq_pos_of_ne_zero hnz
        nlinarith [sq_nonneg v.2]
      · have hv2_sq : 0 < v.2 ^ 2 := sq_pos_of_ne_zero hv2
        have h1e : 0 < 1 - Real.exp (-(z₁.1 + s * v.1)) := by linarith
        nlinarith [sq_nonneg ((z₁.2 + s * v.2) * v.1 - 2 * v.2), mul_pos h1e hv2_sq]
    have hineq := hφ_sc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      zero_ne_one ha hb hab
    have h0 : φ 0 = lemma7CounterexampleFn z₁ := by
      rw [← Prod.eta z₁, lemma7CounterexampleFn_apply]; simp [φ]
    have h1 : φ 1 = lemma7CounterexampleFn z₂ := by
      rw [← Prod.eta z₂, lemma7CounterexampleFn_apply]
      dsimp only [φ, v, Prod.fst_sub, Prod.snd_sub]
      congr 1 <;> [ring; (congr 1; congr 1; ring)]
    have hb_eq : φ (a • (0 : ℝ) + b • (1 : ℝ)) = lemma7CounterexampleFn (a • z₁ + b • z₂) := by
      have ha_eq : a = 1 - b := by linarith
      rw [ ← Prod.eta (a • z₁ + b • z₂), lemma7CounterexampleFn_apply]
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, φ, v,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, ha_eq]
      congr 1 <;> [ring; (congr 1; congr 1; ring)]
    rw [hb_eq, h0, h1] at hineq
    simpa only [smul_eq_mul] using hineq
  refine ⟨hconv_dom, hunb_dom, hsmooth, hstrict, Or.inr rfl, hfderiv0, ?_⟩
  let z : ℕ → ℝ × ℝ := fun n ↦ ((n : ℝ) + 1, ((n : ℝ) + 1)⁻¹)
  refine ⟨z, fun n ↦ Or.inl ⟨by positivity, by positivity⟩, ?_, ?_⟩
  · refine Filter.tendsto_atTop_mono (f := fun n : ℕ ↦ (n : ℝ) + 1) (fun n ↦ ?_)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (le_abs_self ((n : ℝ) + 1)).trans (le_max_left _ _)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (f := fun n : ℕ ↦ lemma7CounterexampleFn (z n))
      (h := fun n : ℕ ↦ 2 * (((n : ℝ) + 1)⁻¹ ^ 2)) ?_
      (Eventually.of_forall fun n ↦ by simp only [lemma7CounterexampleFn_apply, z]; positivity)
      (Eventually.of_forall fun n ↦ ?_)
    · have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (hinv.pow 2).const_mul 2
    · simp only [lemma7CounterexampleFn_apply, z]
      have hexp_le : Real.exp (-((n : ℝ) + 1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      nlinarith [sq_nonneg (((n : ℝ) + 1)⁻¹)]

end ConvexPreliminaries

/-! ### 2. Hyperbolic Calabi Flow Vector Fields, Potentials, and Lemma 6 -/

section HyperbolicFlowSetup

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Hyperbolic combinatorial Calabi flow vector field in logarithmic coordinates
$u \in \mathbb{R}_-^V$ (Eq. (3.1)):
$v_i^H(u) = \sum_{j \in V} (k_j - K_j^H(u)) \frac{\partial K_j^H}{\partial u_i}(u)$. -/
@[nolint defsWithUnderscore]
noncomputable def hyperCalabiFieldU (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k u : V → ℝ) : V → ℝ :=
  fun i ↦ ∑ j : V, (k j - hyperIdealCurvatureU T Θ u j) * hyperIdealJacobian T Θ u j i

lemma hyperCalabiFieldU_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k u : V → ℝ) :
    hyperCalabiFieldU T Θ k u =
      fun i ↦ ∑ j : V, (k j - hyperIdealCurvatureU T Θ u j) * hyperIdealJacobian T Θ u j i := by rfl

@[simp, grind =]
lemma hyperCalabiFieldU_apply (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k u : V → ℝ) (i : V) :
    hyperCalabiFieldU T Θ k u i =
      ∑ j : V, (k j - hyperIdealCurvatureU T Θ u j) * hyperIdealJacobian T Θ u j i := by rfl

/-- Partial derivative $\frac{\partial K_j^H}{\partial r_i}(r)$ of the hyperbolic curvature map
in positive radius coordinates. -/
@[nolint defsWithUnderscore]
noncomputable def hyperCurvaturePartialR (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (r : V → ℝ) (j i : V) : ℝ :=
  deriv (fun x ↦ hyperIdealCurvature T Θ (Function.update r i x) j) (r i)

lemma hyperCurvaturePartialR_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (r : V → ℝ) (j i : V) :
    hyperCurvaturePartialR T Θ r j i =
      deriv (fun x ↦ hyperIdealCurvature T Θ (Function.update r i x) j) (r i) := by rfl

/-- Hyperbolic combinatorial Calabi flow vector field in positive radius coordinates
$r \in \mathbb{R}_+^V$ (Eq. (1.4)):
$\frac{dr_i}{dt} = \sum_{j \in V} (k_j - K_j^H(r)) \frac{\partial K_j^H}{\partial r_i}(r)
\sinh^2 r_i$. -/
@[nolint defsWithUnderscore]
noncomputable def hyperCalabiFieldR (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k r : V → ℝ) : V → ℝ :=
  fun i ↦ ∑ j : V,
    (k j - hyperIdealCurvature T Θ r j) * hyperCurvaturePartialR T Θ r j i * Real.sinh (r i) ^ 2

lemma hyperCalabiFieldR_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k r : V → ℝ) :
    hyperCalabiFieldR T Θ k r = fun i ↦ ∑ j : V,
      (k j - hyperIdealCurvature T Θ r j) * hyperCurvaturePartialR T Θ r j i *
        Real.sinh (r i) ^ 2 := by rfl

@[simp, grind =]
lemma hyperCalabiFieldR_apply (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k r : V → ℝ) (i : V) :
    hyperCalabiFieldR T Θ k r i = ∑ j : V,
      (k j - hyperIdealCurvature T Θ r j) * hyperCurvaturePartialR T Θ r j i *
        Real.sinh (r i) ^ 2 := by rfl

/-- Coordinate derivative identity $\frac{\partial K_j^H}{\partial r_i}(r) =
\frac{1}{\sinh r_i} L^H_{ji}(u(r))$ for $r \in \mathbb{R}_+^V$. -/
theorem hasDerivAt_hyperIdealCurvature_coord {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {r : V → ℝ} (hr : r ∈ RadiusDom V) (j i : V) :
    HasDerivAt (fun x ↦ hyperIdealCurvature T Θ (Function.update r i x) j)
      (hyperIdealJacobian T Θ (hyperSurfaceUOfRadius r) j i / Real.sinh (r i)) (r i) := by
  have hr_pos : ∀ v, 0 < r v := mem_radiusDom_iff.mp hr
  set u := hyperSurfaceUOfRadius r
  have hu : u ∈ hyperSurfaceUDom V := hyperSurfaceUOfRadius_mem hr_pos
  let ei : V → ℝ := Pi.single i (1 : ℝ)
  have hupd : ∀ x : ℝ, hyperSurfaceUOfRadius (Function.update r i x) =
      u + (hyperUOfRadius x - u i) • ei := fun x ↦ by
    ext v
    by_cases hvi : v = i
    · subst hvi
      simp [u, ei, hyperSurfaceUOfRadius_apply]
    · simp [u, ei, hyperSurfaceUOfRadius_apply, hvi]
  have hcurve : HasDerivAt (fun x : ℝ ↦ u + (hyperUOfRadius x - u i) • ei)
      ((1 / Real.sinh (r i)) • ei) (r i) := by
    have h1 := ((hasDerivAt_hyperUOfRadius (hr_pos i)).sub_const (u i)).smul_const ei
    simpa using h1.const_add u
  have hcur_eq : u + (hyperUOfRadius (r i) - u i) • ei = u := by
    simp [u, ei, hyperSurfaceUOfRadius_apply]
  have hfd : HasFDerivAt (fun w : V → ℝ ↦ hyperIdealCurvatureU T Θ w j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).comp
        (hyperIdealJacobian T Θ u).toLin'.toContinuousLinearMap)
      (u + (hyperUOfRadius (r i) - u i) • ei) := by
    rw [hcur_eq]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).hasFDerivAt.comp u
      (hasFDerivAt_hyperIdealCurvatureU hΘ hu)
  have hcomp := hfd.comp_hasDerivAt (r i) hcurve
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · dsimp only [Function.comp_def]; rw [hyperIdealCurvature_def, hupd x]
  · simp [ei, Matrix.toLin'_apply, div_eq_inv_mul]

/-- Explicit formula for `hyperCurvaturePartialR` on `RadiusDom V`. -/
theorem hyperCurvaturePartialR_eq {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {r : V → ℝ} (hr : r ∈ RadiusDom V) (j i : V) :
    hyperCurvaturePartialR T Θ r j i =
      hyperIdealJacobian T Θ (hyperSurfaceUOfRadius r) j i / Real.sinh (r i) :=
  (hasDerivAt_hyperIdealCurvature_coord hΘ hr j i).deriv

/-- Relation between the $r$-coordinate flow field Eq. (1.4) and the $u$-coordinate flow
field Eq. (3.1): $v_i^{H,r}(r) = \sinh(r_i)\, v_i^{H,u}(u(r))$. -/
theorem hyperCalabiFieldR_eq_mul_sinh {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k r : V → ℝ} (hr : r ∈ RadiusDom V) (i : V) :
    hyperCalabiFieldR T Θ k r i =
      hyperCalabiFieldU T Θ k (hyperSurfaceUOfRadius r) i * Real.sinh (r i) := by
  have hsi : Real.sinh (r i) ≠ 0 := (Real.sinh_pos_iff.mpr (mem_radiusDom_iff.mp hr i)).ne'
  rw [hyperCalabiFieldR_apply, hyperCalabiFieldU_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hyperCurvaturePartialR_eq hΘ hr j i, hyperIdealCurvature_def]
  field_simp [hsi]

/-- Pushforward of a global solution of the $r$-coordinate flow Eq. (1.4) to the
$u$-coordinate flow Eq. (3.1). -/
theorem hyperCalabiFieldU_sol_of_fieldR {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k r₀ : V → ℝ} {r : ℝ → V → ℝ}
    (hr_sol : IsGlobalForwardODESol (hyperCalabiFieldR T Θ k) (RadiusDom V) r₀ r) :
    IsGlobalForwardODESol (hyperCalabiFieldU T Θ k) (hyperSurfaceUDom V)
      (hyperSurfaceUOfRadius r₀) (fun t ↦ hyperSurfaceUOfRadius (r t)) := by
  rw [isGlobalForwardODESol_iff] at hr_sol ⊢
  obtain ⟨h0, hmem, hderiv⟩ := hr_sol
  refine ⟨by rw [h0], fun t ht ↦ hyperSurfaceUOfRadius_mem (mem_radiusDom_iff.mp (hmem t ht)),
    fun t ht ↦ hasDerivWithinAt_pi.mpr fun i ↦ ?_⟩
  have hri_pos : 0 < r t i := mem_radiusDom_iff.mp (hmem t ht) i
  have hsi : Real.sinh (r t i) ≠ 0 := (Real.sinh_pos_iff.mpr hri_pos).ne'
  have hcoord := hasDerivWithinAt_pi.mp (hderiv t ht) i
  have hcomp := (hasDerivAt_hyperUOfRadius hri_pos).comp_hasDerivWithinAt t hcoord
  refine hcomp.congr_deriv ?_
  rw [hyperCalabiFieldR_eq_mul_sinh hΘ (hmem t ht) i]
  field_simp [hsi]

/-- Pushforward of a global solution of the $u$-coordinate flow Eq. (3.1) to the
$r$-coordinate flow Eq. (1.4). -/
theorem hyperCalabiFieldR_sol_of_fieldU {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k u₀ : V → ℝ} {u : ℝ → V → ℝ}
    (hu_sol : IsGlobalForwardODESol (hyperCalabiFieldU T Θ k) (hyperSurfaceUDom V) u₀ u) :
    IsGlobalForwardODESol (hyperCalabiFieldR T Θ k) (RadiusDom V)
      (hyperSurfaceRadiusOfU u₀) (fun t ↦ hyperSurfaceRadiusOfU (u t)) := by
  rw [isGlobalForwardODESol_iff] at hu_sol ⊢
  obtain ⟨h0, hmem, hderiv⟩ := hu_sol
  have hr_mem : ∀ t ∈ Ici (0 : ℝ), hyperSurfaceRadiusOfU (u t) ∈ RadiusDom V :=
    fun t ht ↦ mem_radiusDom_iff.mpr fun i ↦ hyperSurfaceRadiusOfU_pos (hmem t ht) i
  refine ⟨by rw [h0], hr_mem, fun t ht ↦ hasDerivWithinAt_pi.mpr fun i ↦ ?_⟩
  have hui_neg : u t i < 0 := hmem t ht i
  have hcoord := hasDerivWithinAt_pi.mp (hderiv t ht) i
  have hcomp := (hasDerivAt_hyperRadiusOfU hui_neg).comp_hasDerivWithinAt t hcoord
  refine hcomp.congr_deriv ?_
  simp only [hyperCalabiFieldR_eq_mul_sinh hΘ (hr_mem t ht) i,
    hyperSurfaceUOfRadius_hyperSurfaceRadiusOfU (hmem t ht), hyperSurfaceRadiusOfU_apply]
  ring

/-- Exact trajectory equivalence between the hyperbolic Calabi flow Eq. (1.4) in radius
coordinates and Eq. (3.1) in logarithmic coordinates on $[0, \infty)$. -/
theorem isGlobalForwardODESol_hyperCalabiFieldR_iff {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k r₀ : V → ℝ} (hr₀ : r₀ ∈ RadiusDom V) {r : ℝ → V → ℝ}
    (hr_dom : ∀ t ∈ Ici (0 : ℝ), r t ∈ RadiusDom V) :
    IsGlobalForwardODESol (hyperCalabiFieldR T Θ k) (RadiusDom V) r₀ r ↔
      IsGlobalForwardODESol (hyperCalabiFieldU T Θ k) (hyperSurfaceUDom V)
        (hyperSurfaceUOfRadius r₀) (fun t ↦ hyperSurfaceUOfRadius (r t)) := by
  constructor
  · exact hyperCalabiFieldU_sol_of_fieldR hΘ
  · intro hu_sol
    have hr_base := hyperCalabiFieldR_sol_of_fieldU hΘ hu_sol
    rw [hyperSurfaceRadiusOfU_hyperSurfaceUOfRadius (mem_radiusDom_iff.mp hr₀)] at hr_base
    exact hr_base.congr fun t ht ↦
      (hyperSurfaceRadiusOfU_hyperSurfaceUOfRadius (mem_radiusDom_iff.mp (hr_dom t ht))).symm

/-- Hyperbolic Calabi potential $\Psi(u) = \int_{u_0}^u \sum_{i \in V} (K_i^H - k_i)\,du_i$
(Section 3.1). -/
@[nolint defsWithUnderscore]
noncomputable def hyperCalabiPsi (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k u₀ u : V → ℝ) : ℝ :=
  hyperCalabiPotential T (fun e ↦ Real.cos (Θ e)) k u₀ u

lemma hyperCalabiPsi_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k u₀ u : V → ℝ) :
    hyperCalabiPsi T Θ k u₀ u = hyperCalabiPotential T (fun e ↦ Real.cos (Θ e)) k u₀ u := by rfl

@[simp, grind =]
lemma hyperCalabiPsi_self (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k u₀ : V → ℝ) :
    hyperCalabiPsi T Θ k u₀ u₀ = 0 :=
  hyperCalabiPotential_self T (fun e ↦ Real.cos (Θ e)) k u₀

/-- Hyperbolic Lyapunov function $\Lambda(u) = \Psi(u) - \Psi(u^*)$ (Section 3.1). -/
@[nolint defsWithUnderscore]
noncomputable def hyperCalabiLambda (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k u₀ u_star u : V → ℝ) : ℝ :=
  hyperCalabiPsi T Θ k u₀ u - hyperCalabiPsi T Θ k u₀ u_star

lemma hyperCalabiLambda_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k u₀ u_star u : V → ℝ) :
    hyperCalabiLambda T Θ k u₀ u_star u =
      hyperCalabiPsi T Θ k u₀ u - hyperCalabiPsi T Θ k u₀ u_star := by rfl

@[simp, grind =]
lemma hyperCalabiLambda_self (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k u₀ u_star : V → ℝ) :
    hyperCalabiLambda T Θ k u₀ u_star u_star = 0 :=
  sub_self _

/-- Fréchet derivative of `hyperCalabiPsi` on $\mathbb{R}_-^V$. -/
theorem hasFDerivAt_hyperCalabiPsi {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (k : V → ℝ) {u₀ : V → ℝ} (hu₀ : u₀ ∈ hyperSurfaceUDom V)
    {u : V → ℝ} (hu : u ∈ hyperSurfaceUDom V) :
    HasFDerivAt (hyperCalabiPsi T Θ k u₀)
      (hyperCurvatureForm T (fun e ↦ Real.cos (Θ e)) k u) u :=
  hasFDerivAt_hyperCalabiPotential
    (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
      (idealAngleCond_cosine_bounds hΘ e he).2.le⟩)
    (idealAngleCond_isStructCond hΘ) k hu₀ hu

/-- Fréchet derivative of `hyperCalabiLambda` on $\mathbb{R}_-^V$. -/
theorem hasFDerivAt_hyperCalabiLambda {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (k u_star : V → ℝ) {u₀ : V → ℝ} (hu₀ : u₀ ∈ hyperSurfaceUDom V)
    {u : V → ℝ} (hu : u ∈ hyperSurfaceUDom V) :
    HasFDerivAt (hyperCalabiLambda T Θ k u₀ u_star)
      (hyperCurvatureForm T (fun e ↦ Real.cos (Θ e)) k u) u :=
  (hasFDerivAt_hyperCalabiPsi hΘ k hu₀ hu).sub_const _

/-- Strict convexity of `hyperCalabiPsi` on $\mathbb{R}_-^V$. -/
theorem strictConvexOn_hyperCalabiPsi {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (k : V → ℝ) {u₀ : V → ℝ} (hu₀ : u₀ ∈ hyperSurfaceUDom V) :
    StrictConvexOn ℝ (hyperSurfaceUDom V) (hyperCalabiPsi T Θ k u₀) :=
  strictConvexOn_hyperCalabiPotential
    (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
      (idealAngleCond_cosine_bounds hΘ e he).2.le⟩)
    (idealAngleCond_isStructCond hΘ) k hu₀

/-- Strict convexity of `hyperCalabiLambda` on $\mathbb{R}_-^V$. -/
theorem strictConvexOn_hyperCalabiLambda {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (k u_star : V → ℝ) {u₀ : V → ℝ}
    (hu₀ : u₀ ∈ hyperSurfaceUDom V) :
    StrictConvexOn ℝ (hyperSurfaceUDom V) (hyperCalabiLambda T Θ k u₀ u_star) := by
  rw [show hyperCalabiLambda T Θ k u₀ u_star =
      fun u ↦ hyperCalabiPsi T Θ k u₀ u + (-hyperCalabiPsi T Θ k u₀ u_star) from
    funext fun _ ↦ sub_eq_add_neg _ _]
  exact (strictConvexOn_hyperCalabiPsi hΘ k hu₀).add_const _

/-- Vanishing of the Fréchet derivative of `hyperCalabiLambda` at the equilibrium $u^*$. -/
theorem hasFDerivAt_hyperCalabiLambda_zero {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k u₀ u_star : V → ℝ} (hu₀ : u₀ ∈ hyperSurfaceUDom V)
    (hu_star : u_star ∈ hyperSurfaceUDom V) (hk_eq : hyperIdealCurvatureU T Θ u_star = k) :
    HasFDerivAt (hyperCalabiLambda T Θ k u₀ u_star) (0 : (V → ℝ) →L[ℝ] ℝ) u_star := by
  refine (hasFDerivAt_hyperCalabiLambda hΘ k u_star hu₀ hu_star).congr_fderiv ?_
  ext h
  simp [hyperCurvatureForm_apply, ← hyperIdealCurvatureU_apply, hk_eq]

/-- Explicit norm-coercivity form of **Lemma 6**: $\Lambda(u) \to +\infty$ as
$\|u\| \to +\infty$ in $\mathbb{R}_-^V$. -/
theorem exists_norm_le_hyperCalabiLambda {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k u₀ u_star : V → ℝ} (hu₀ : u₀ ∈ hyperSurfaceUDom V)
    (hu_star : u_star ∈ hyperSurfaceUDom V) (hk_eq : hyperIdealCurvatureU T Θ u_star = k)
    (M : ℝ) :
    ∃ R > 0, ∀ u ∈ hyperSurfaceUDom V, R ≤ ‖u‖ →
      M ≤ hyperCalabiLambda T Θ k u₀ u_star u :=
  tendsto_atTop_of_strictConvexOn_open (isOpen_hyperSurfaceUDom V)
    (strictConvexOn_hyperCalabiLambda hΘ k u_star hu₀) hu_star
    (hasFDerivAt_hyperCalabiLambda_zero hΘ hu₀ hu_star hk_eq) M

/-- **Lemma 6**: in hyperbolic background geometry,
$\lim_{\|u\| \to +\infty,\, u \in \mathbb{R}_-^V} \Lambda(u) = +\infty$. -/
theorem tendsto_hyperCalabiLambda_atTop {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k u₀ u_star : V → ℝ} (hu₀ : u₀ ∈ hyperSurfaceUDom V)
    (hu_star : u_star ∈ hyperSurfaceUDom V) (hk_eq : hyperIdealCurvatureU T Θ u_star = k) :
    Tendsto (hyperCalabiLambda T Θ k u₀ u_star)
      (comap norm atTop ⊓ 𝓟 (hyperSurfaceUDom V)) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨R, _, hR⟩ := exists_norm_le_hyperCalabiLambda hΘ hu₀ hu_star hk_eq M
  exact Filter.mem_inf_of_inter (Filter.preimage_mem_comap (Filter.mem_atTop R))
    (Filter.mem_principal_self _) fun u ⟨huR, huΩ⟩ ↦ hR u huΩ huR

open scoped Matrix.Norms.Elementwise in
/-- $C^\infty$ smoothness of `hyperCalabiFieldU` on $\mathbb{R}_-^V$. -/
theorem contDiffOn_hyperCalabiFieldU {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (k : V → ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (hyperCalabiFieldU T Θ k) (hyperSurfaceUDom V) := by
  refine contDiffOn_pi.mpr fun i ↦ ContDiffOn.sum fun j _ ↦ ?_
  have hK := contDiffOn_pi.mp (contDiffOn_hyperIdealCurvatureU hΘ (n := n)) j
  have hJ := contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_hyperIdealJacobian hΘ (n := n)) j) i
  exact (contDiffOn_const.sub hK).mul hJ

/-- `hyperCalabiFieldU` is locally Lipschitz on $\mathbb{R}_-^V$. -/
theorem locallyLipschitzOn_hyperCalabiFieldU {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (k : V → ℝ) :
    LocallyLipschitzOn (hyperSurfaceUDom V) (hyperCalabiFieldU T Θ k) :=
  (contDiffOn_hyperCalabiFieldU hΘ k (n := 1)).locallyLipschitzOn (convex_hyperSurfaceUDom V)

end HyperbolicFlowSetup

/-! ### 3. Long-Time Existence of Hyperbolic Calabi Flow (Theorem 2) -/

section HyperbolicLongTimeExistence

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hyperCalabiFieldU_eq_neg_mulVec (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k u : V → ℝ) :
    hyperCalabiFieldU T Θ k u =
      -(hyperIdealJacobian T Θ u).mulVec (fun j ↦ hyperIdealCurvatureU T Θ u j - k j) := by
  ext i
  simp only [hyperCalabiFieldU_apply, Pi.neg_apply, Matrix.mulVec, dotProduct]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hyperIdealJacobian_isSymm T Θ u).apply j i]
  ring

private lemma hyperCalabiLambda_dissipation {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k u : V → ℝ} (hu : u ∈ hyperSurfaceUDom V) :
    hyperCurvatureForm T (fun e ↦ Real.cos (Θ e)) k u (hyperCalabiFieldU T Θ k u) ≤ 0 := by
  let w : V → ℝ := fun j ↦ hyperIdealCurvatureU T Θ u j - k j
  rw [hyperCurvatureForm_apply, hyperCalabiFieldU_eq_neg_mulVec]
  have heq : (∑ i : V, (hyperSurfaceCurvature T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u i - k i) *
      (-(hyperIdealJacobian T Θ u).mulVec w i)) =
      -dotProduct w ((hyperIdealJacobian T Θ u).mulVec w) := by
    simp only [dotProduct, w, hyperIdealCurvatureU_apply, mul_neg, Finset.sum_neg_distrib]
  change (∑ i : V, (hyperSurfaceCurvature T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u i - k i) *
    (-(hyperIdealJacobian T Θ u).mulVec w i)) ≤ 0
  rw [heq]
  by_cases hw : w = 0
  · simp [hw]
  · have hpd := hyperIdealJacobian_posDef hΘ hu
    have hpos : 0 < dotProduct w ((hyperIdealJacobian T Θ u).mulVec w) := by
      simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hw
    linarith

private lemma hyperCalabiFieldU_neg_of_large_radius {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k : V → ℝ} (hk_lt : ∀ i : V, k i < 2 * Real.pi) (i : V) :
    ∃ M > 0, ∀ u ∈ hyperSurfaceUDom V, M < hyperSurfaceRadiusOfU u i →
      hyperCalabiFieldU T Θ k u i < 0 := by
  have : Nonempty V := T.nonempty
  let kmax : ℝ := Finset.univ.sup' Finset.univ_nonempty k
  let kmin : ℝ := Finset.univ.inf' Finset.univ_nonempty k
  have hkmax_lt : kmax < 2 * Real.pi := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty k
    change kmax = k i₀ at hi₀; rw [hi₀]; exact hk_lt i₀
  have hkmin_le_kmax : kmin ≤ kmax :=
    le_trans (Finset.inf'_le k (Finset.mem_univ i)) (Finset.le_sup' k (Finset.mem_univ i))
  let η₀ : ℝ := (kmax / (2 * Real.pi) + 1) / 2
  have hη₀_lt : η₀ < 1 := by
    have := (div_lt_one (by positivity : 0 < 2 * Real.pi)).mpr hkmax_lt
    dsimp only [η₀]; linarith
  have hkmax_lt_η₀ : kmax < 2 * Real.pi * η₀ := by
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hη_eq : 2 * Real.pi * η₀ = (kmax + 2 * Real.pi) / 2 := by
      dsimp only [η₀]; field_simp [hpi]
    linarith
  let A : ℝ := 2 * Real.pi - kmin
  let B : ℝ := 2 * Real.pi * η₀ - kmax
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  have hAB_pos : 0 < A - B := by dsimp only [A, B]; nlinarith [Real.pi_pos]
  let ρ : ℝ := A / (A - B)
  have hρ : 1 < ρ := by dsimp only [ρ]; rw [one_lt_div hAB_pos]; linarith
  obtain ⟨M₁, hM₁, hcurv_gt⟩ := exists_radius_hyperIdealCurvature_gt hΘ i hη₀_lt
  obtain ⟨M₂, hM₂, hgt_bound⟩ := exists_radius_glickensteinThomas_bound hΘ i hρ
  refine ⟨max M₁ M₂, lt_max_of_lt_left hM₁, fun u hu hru ↦ ?_⟩
  have hr1 : M₁ < hyperSurfaceRadiusOfU u i := lt_of_le_of_lt (le_max_left _ _) hru
  have hr2 : M₂ < hyperSurfaceRadiusOfU u i := lt_of_le_of_lt (le_max_right _ _) hru
  let adjI := Finset.univ.filter (fun j : V ↦ s(i, j) ∈ T.edges)
  have hsplit : hyperCalabiFieldU T Θ k u i =
      (k i - hyperIdealCurvatureU T Θ u i) * hyperIdealJacobian T Θ u i i +
        ∑ j ∈ adjI, (k j - hyperIdealCurvatureU T Θ u j) * hyperIdealJacobian T Θ u j i := by
    rw [hyperCalabiFieldU_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    refine (Finset.sum_subset (fun j hj ↦ Finset.mem_erase.mpr
      ⟨(T.ne_of_mem_edges (Finset.mem_filter.mp hj).2).symm, Finset.mem_univ j⟩)
      fun j hj hnot ↦ ?_).symm
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hne_edge : s(j, i) ∉ T.edges := fun he ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simpa [Sym2.eq_swap] using he⟩)
    rw [hyperIdealJacobian_apply,
      hyperSurfaceJacobian_offDiag_eq_zero_of_not_mem_edges T _ _ _ hji hne_edge, mul_zero]
  have hdiag_lt :
      (k i - hyperIdealCurvatureU T Θ u i) * hyperIdealJacobian T Θ u i i <
        -B * hyperIdealJacobian T Θ u i i := by
    have hKi : 2 * Real.pi * η₀ < hyperIdealCurvatureU T Θ u i := hcurv_gt u hu hr1
    have hki : k i ≤ kmax := Finset.le_sup' k (Finset.mem_univ i)
    have hLii : 0 < hyperIdealJacobian T Θ u i i := hyperIdealCurvatureU_deriv_diag_pos hΘ hu i
    exact mul_lt_mul_of_pos_right (by dsimp only [B]; linarith) hLii
  have hadj_le :
      ∑ j ∈ adjI, (k j - hyperIdealCurvatureU T Θ u j) * hyperIdealJacobian T Θ u j i ≤
        -A * ∑ j ∈ adjI, hyperIdealJacobian T Θ u j i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hKj : hyperIdealCurvatureU T Θ u j < 2 * Real.pi := hyperIdealCurvatureU_lt_two_pi hΘ hu j
    have hkj : kmin ≤ k j := Finset.inf'_le k (Finset.mem_univ j)
    have hLji : hyperIdealJacobian T Θ u j i < 0 :=
      hyperIdealCurvatureU_deriv_offDiag_neg hΘ hu (Finset.mem_filter.mp hj).2
    nlinarith
  have hgt := mul_pos hAB_pos (hgt_bound u hu hr2)
  have hgt_eq : (A - B) * (ρ * (∑ j ∈ adjI, hyperIdealJacobian T Θ u j i) +
      (ρ - 1) * hyperIdealJacobian T Θ u i i) =
      A * (∑ j ∈ adjI, hyperIdealJacobian T Θ u j i) + B * hyperIdealJacobian T Θ u i i := by
    dsimp only [ρ]
    field_simp [hAB_pos.ne']
    ring
  rw [hgt_eq] at hgt
  rw [hsplit]
  linarith

private lemma local_sol_upper_barrier {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    {k u₀ : V → ℝ} {B_up T_end : ℝ} {x : ℝ → V → ℝ}
    (hu₀ : ∀ i : V, u₀ i ≤ B_up)
    (hbar : ∀ u ∈ hyperSurfaceUDom V, ∀ i : V, B_up < u i → hyperCalabiFieldU T Θ k u i < 0)
    (hx : IsLocalForwardODESol (hyperCalabiFieldU T Θ k) (hyperSurfaceUDom V) u₀ T_end x) :
    ∀ t ∈ Icc 0 T_end, ∀ i : V, x t i ≤ B_up := by
  intro t₁ ht₁ i
  by_contra hnot
  rw [not_le] at hnot
  obtain ⟨t_star, ht_star, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hx.nonneg⟩
    ((continuous_apply i).comp_continuousOn hx.continuousOn)
  have hgt : B_up < x t_star i := lt_of_lt_of_le hnot (hmax ht₁)
  have ht_pos : 0 < t_star := lt_of_le_of_ne ht_star.1 fun h0 ↦ by
    rw [← h0, hx.apply_zero] at hgt
    linarith [hu₀ i]
  have hv_neg : hyperCalabiFieldU T Θ k (x t_star) i < 0 :=
    hbar (x t_star) (hx.mem_domain ht_star) i hgt
  have hderiv : HasDerivWithinAt (fun s ↦ x s i) (hyperCalabiFieldU T Θ k (x t_star) i)
      (Ioo 0 t_star) t_star :=
    (hasDerivWithinAt_pi.mp (hx.hasDerivWithinAt ht_star) i).mono
      fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht_star.2⟩
  have hsl : Tendsto (slope (fun s ↦ x s i) t_star) (𝓝[Ioo 0 t_star] t_star)
      (𝓝 (hyperCalabiFieldU T Θ k (x t_star) i)) := by
    have hsdiff : Ioo 0 t_star \ {t_star} = Ioo 0 t_star :=
      sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr fun hm ↦ lt_irrefl _ hm.2)
    simpa [hsdiff] using hasDerivWithinAt_iff_tendsto_slope.mp hderiv
  have hne : (𝓝[Ioo 0 t_star] t_star).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT ht_pos]; infer_instance
  have hge : 0 ≤ hyperCalabiFieldU T Θ k (x t_star) i :=
    ge_of_tendsto hsl (eventually_nhdsWithin_of_forall fun s hs ↦ by
      rw [slope_def_field]
      exact div_nonneg_of_nonpos
        (sub_nonpos.mpr (hmax ⟨hs.1.le, hs.2.le.trans ht_star.2⟩))
        (sub_nonpos.mpr hs.2.le))
  linarith

/-- **Theorem 2**: for any hyperbolic attainable curvature vector $\overline{K}$
and initial vector $u_0 \in \mathbb{R}_-^V$, the hyperbolic Calabi flow Eq. (3.1) has a
unique global forward solution $u : [0, \infty) \to \mathbb{R}_-^V$ which stays in a compact box
$[a_{\mathrm{low}}, B_{\mathrm{up}}]^V \subset \mathbb{R}_-^V$. -/
theorem hyperCalabiFlowU_global_existence {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k u₀ : V → ℝ} (hk : IsHyperAttainable T Θ k)
    (hu₀ : u₀ ∈ hyperSurfaceUDom V) :
    ∃ u : ℝ → V → ℝ, ∃ R_low > 0, ∃ B_up < (0 : ℝ),
      IsGlobalForwardODESol (hyperCalabiFieldU T Θ k) (hyperSurfaceUDom V) u₀ u ∧
      (∀ t ∈ Ici 0, ∀ i : V, -R_low ≤ u t i ∧ u t i ≤ B_up) ∧
      ∀ y : ℝ → V → ℝ,
        IsGlobalForwardODESol (hyperCalabiFieldU T Θ k) (hyperSurfaceUDom V) u₀ y →
        EqOn y u (Ici 0) := by
  have : Nonempty V := T.nonempty
  obtain ⟨hk_lt, _⟩ := isHyperAttainable_iff.mp hk
  obtain ⟨u_star, ⟨hu_star, hk_eq⟩, _⟩ := existsUnique_u_hyperIdealCurvatureU_eq hΘ hk
  let M_fn : V → ℝ := fun i ↦ Classical.choose (hyperCalabiFieldU_neg_of_large_radius hΘ hk_lt i)
  have hM_spec : ∀ i : V, 0 < M_fn i ∧ ∀ u ∈ hyperSurfaceUDom V,
      M_fn i < hyperSurfaceRadiusOfU u i → hyperCalabiFieldU T Θ k u i < 0 :=
    fun i ↦ Classical.choose_spec (hyperCalabiFieldU_neg_of_large_radius hΘ hk_lt i)
  let B_fn : V → ℝ := fun i ↦ max (u₀ i) (hyperUOfRadius (M_fn i + 1))
  have hB_fn_neg : ∀ i : V, B_fn i < 0 := fun i ↦
    max_lt (hu₀ i) (hyperUOfRadius_neg (by linarith [(hM_spec i).1]))
  let B_up : ℝ := Finset.univ.sup' Finset.univ_nonempty B_fn
  have hB_up_neg : B_up < 0 := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty B_fn
    change B_up = B_fn i₀ at hi₀; rw [hi₀]; exact hB_fn_neg i₀
  have hu₀_le_B : ∀ i : V, u₀ i ≤ B_up := fun i ↦
    (le_max_left _ _).trans (Finset.le_sup' B_fn (Finset.mem_univ i))
  have hbar : ∀ u ∈ hyperSurfaceUDom V, ∀ i : V, B_up < u i → hyperCalabiFieldU T Θ k u i < 0 :=
    fun u hu i hui ↦ by
      have hu_gt : hyperUOfRadius (M_fn i + 1) < u i :=
        lt_of_le_of_lt ((le_max_right _ _).trans (Finset.le_sup' B_fn (Finset.mem_univ i))) hui
      have hr_gt : M_fn i + 1 < hyperRadiusOfU (u i) := by
        rw [← hyperRadiusOfU_hyperUOfRadius (by linarith [(hM_spec i).1] : 0 < M_fn i + 1)]
        exact strictMonoOn_hyperRadiusOfU
          (hyperUOfRadius_neg (by linarith [(hM_spec i).1])) (hu i) hu_gt
      exact (hM_spec i).2 u hu (by rw [hyperSurfaceRadiusOfU_apply]; linarith)
  let Λ := hyperCalabiLambda T Θ k u₀ u_star
  obtain ⟨R₀, hR₀_pos, hR₀_coerc⟩ :=
    exists_norm_le_hyperCalabiLambda hΘ hu₀ hu_star hk_eq (Λ u₀ + 1)
  let R_low : ℝ := max R₀ (‖u₀‖ + 1)
  have hR_low_pos : 0 < R_low := lt_max_of_lt_left hR₀_pos
  let K_trap : Set (V → ℝ) := Set.pi Set.univ (fun _ : V ↦ Icc (-R_low) B_up)
  have hK_compact : IsCompact K_trap := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_sub : K_trap ⊆ hyperSurfaceUDom V := fun u hu i ↦
    lt_of_le_of_lt (hu i (Set.mem_univ i)).2 hB_up_neg
  have hu₀_K : u₀ ∈ K_trap := fun i _ ↦ by
    refine ⟨?_, hu₀_le_B i⟩
    have habs : |u₀ i| ≤ R_low := (norm_le_pi_norm u₀ i).trans
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
    linarith [(abs_le.mp habs).1]
  have htrap : ∀ T_end ≥ 0, ∀ x : ℝ → V → ℝ,
      IsLocalForwardODESol (hyperCalabiFieldU T Θ k) (hyperSurfaceUDom V) u₀ T_end x →
      ∀ t ∈ Icc 0 T_end, x t ∈ K_trap := by
    intro T_end hT x hx t ht i _
    refine ⟨?_, local_sol_upper_barrier hu₀_le_B hbar hx t ht i⟩
    have hΛ_cont_dom : ContinuousOn Λ (hyperSurfaceUDom V) := fun u hu ↦
      (hasFDerivAt_hyperCalabiLambda hΘ k u_star hu₀ hu).continuousAt.continuousWithinAt
    have hΛ_cont : ContinuousOn (Λ ∘ x) (Icc 0 T_end) :=
      hΛ_cont_dom.comp hx.continuousOn fun s hs ↦ hx.mem_domain hs
    have hΛ_deriv : ∀ s ∈ Ico 0 T_end, HasDerivWithinAt (Λ ∘ x)
        (hyperCurvatureForm T (fun e ↦ Real.cos (Θ e)) k (x s)
          (hyperCalabiFieldU T Θ k (x s))) (Ici s) s := fun s hs ↦
      (hasFDerivAt_hyperCalabiLambda hΘ k u_star hu₀
        (hx.mem_domain (Ico_subset_Icc_self hs))).comp_hasDerivWithinAt s
        (hx.hasDerivWithinAt_Ici hs)
    have hΛ_le : Λ (x t) ≤ Λ u₀ := by
      simpa only [Function.comp_apply, hx.apply_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
        using le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := Λ ∘ x) (lam := 0)
          hΛ_cont hΛ_deriv
          (fun s hs ↦ by
            simpa using hyperCalabiLambda_dissipation hΘ (hx.mem_domain (Ico_subset_Icc_self hs)))
          ht
    have hnorm_lt : ‖x t‖ < R₀ := by
      by_contra hge
      have := hR₀_coerc (x t) (hx.mem_domain ht) (not_lt.mp hge)
      linarith
    have habs : |x t i| ≤ R_low :=
      (norm_le_pi_norm (x t) i).trans (hnorm_lt.le.trans (le_max_left _ _))
    linarith [(abs_le.mp habs).1]
  obtain ⟨u, hu_sol, hu_K, hu_uniq⟩ := existsUnique_globalForwardODESol_of_compact_trap
    (isOpen_hyperSurfaceUDom V) (locallyLipschitzOn_hyperCalabiFieldU hΘ k)
    hK_compact hK_sub hu₀_K htrap
  exact ⟨u, R_low, hR_low_pos, B_up, hB_up_neg, hu_sol,
    fun t ht i ↦ hu_K t ht i (Set.mem_univ i), hu_uniq⟩

end HyperbolicLongTimeExistence

/-! ### 4. Exponential Convergence (Theorem 3 & Hyperbolic Theorem 1) -/

section HyperbolicConvergence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Hyperbolic combinatorial Calabi energy $C^H(u) = \sum_{i \in V} (K_i^H(u) - k_i)^2$
(Section 3.3). -/
@[nolint defsWithUnderscore]
noncomputable def hyperCalabiEnergy (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (k u : V → ℝ) : ℝ :=
  ∑ i : V, (hyperIdealCurvatureU T Θ u i - k i) ^ 2

lemma hyperCalabiEnergy_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k u : V → ℝ) :
    hyperCalabiEnergy T Θ k u = ∑ i : V, (hyperIdealCurvatureU T Θ u i - k i) ^ 2 := by rfl

lemma hyperCalabiEnergy_nonneg (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k u : V → ℝ) :
    0 ≤ hyperCalabiEnergy T Θ k u := by
  rw [hyperCalabiEnergy_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exponential Cauchy tail bound for a scalar trajectory whose right-hand derivative decays
exponentially on $[0, \infty)$. -/
lemma exp_tail_of_abs_hasDerivWithinAt_le {f f' : ℝ → ℝ} {A μ : ℝ}
    (hμ : 0 < μ) (hA : 0 ≤ A) (hcont : ContinuousOn f (Ici 0))
    (hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' s) (Ici s) s)
    (hbnd : ∀ s ∈ Ici (0 : ℝ), |f' s| ≤ A * Real.exp (-μ * s))
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    |f T - f t| ≤ (A / μ) * Real.exp (-μ * t) := by
  have hexp_d : ∀ s : ℝ, HasDerivAt (fun x ↦ (A / μ) * Real.exp (-μ * x))
      (-A * Real.exp (-μ * s)) s := fun s ↦ by
    refine (((Real.hasDerivAt_exp (-μ * s)).comp s
      ((hasDerivAt_id s).const_mul (-μ))).const_mul (A / μ)).congr_deriv ?_
    field_simp [hμ.ne']
  have hexp_cont : Continuous (fun x : ℝ ↦ (A / μ) * Real.exp (-μ * x)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hT_nn : 0 ≤ (A / μ) * Real.exp (-μ * T) :=
    mul_nonneg (div_nonneg hA hμ.le) (Real.exp_pos _).le
  let g₁ : ℝ → ℝ := fun x ↦ f x + (A / μ) * Real.exp (-μ * x)
  have hg₁ := le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := g₁)
    (V' := fun s ↦ f' s + (-A * Real.exp (-μ * s))) (a := t) (lam := 0)
    ((hcont.mono (Ici_subset_Ici.mpr ht)).add hexp_cont.continuousOn)
    (fun s hs ↦ (hderiv s (ht.trans hs)).add (hexp_d s).hasDerivWithinAt)
    (fun s hs ↦ by linarith [(abs_le.mp (hbnd s (ht.trans hs))).2]) htT
  let g₂ : ℝ → ℝ := fun x ↦ -f x + (A / μ) * Real.exp (-μ * x)
  have hg₂ := le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := g₂)
    (V' := fun s ↦ -f' s + (-A * Real.exp (-μ * s))) (a := t) (lam := 0)
    ((hcont.mono (Ici_subset_Ici.mpr ht)).neg.add hexp_cont.continuousOn)
    (fun s hs ↦ (hderiv s (ht.trans hs)).neg.add (hexp_d s).hasDerivWithinAt)
    (fun s hs ↦ by linarith [(abs_le.mp (hbnd s (ht.trans hs))).1]) htT
  simp only [g₁, g₂, zero_mul, neg_zero, Real.exp_zero, mul_one] at hg₁ hg₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

open scoped Matrix.Norms.Elementwise in
private lemma exists_pos_hyperJacobian_sq_lower_bound {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {K : Set (V → ℝ)} (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hK_sub : K ⊆ hyperSurfaceUDom V) :
    ∃ μ > 0, ∀ u ∈ K, ∀ w : V → ℝ,
      μ * ∑ i : V, w i ^ 2 ≤ ∑ i : V, ((hyperIdealJacobian T Θ u).mulVec w i) ^ 2 := by
  have : Nonempty V := T.nonempty
  let i₀ : V := Classical.arbitrary V
  let S : Set (V → ℝ) := Metric.sphere (0 : V → ℝ) 1
  have hS_ne : S.Nonempty := ⟨Pi.single i₀ (1 : ℝ), by simp [S, Pi.norm_single]⟩
  have hden_pos : ∀ w ∈ S, 0 < ∑ i : V, w i ^ 2 := fun w hw ↦ by
    have hw_ne : w ≠ 0 := by intro h; simp [S, h] at hw
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw_ne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hj)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (w i)) (Finset.mem_univ j))
  let num : (V → ℝ) × (V → ℝ) → ℝ :=
    fun p ↦ ∑ i : V, ((hyperIdealJacobian T Θ p.1).mulVec p.2 i) ^ 2
  let den : (V → ℝ) × (V → ℝ) → ℝ := fun p ↦ ∑ i : V, p.2 i ^ 2
  have hnum_cont : ContinuousOn num (K ×ˢ S) := by
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hlin : ContinuousOn (fun p : (V → ℝ) × (V → ℝ) ↦
        ∑ j : V, hyperIdealJacobian T Θ p.1 i j * p.2 j) (K ×ˢ S) :=
      continuousOn_finsetSum Finset.univ fun j _ ↦ by
        have hmaps : Set.MapsTo Prod.fst (K ×ˢ S) (hyperSurfaceUDom V) :=
          fun _ hp ↦ hK_sub hp.1
        have hJ := (contDiffOn_pi.mp (contDiffOn_pi.mp
          (contDiffOn_hyperIdealJacobian hΘ (n := 1)) i) j).continuousOn.comp
          continuous_fst.continuousOn hmaps
        exact hJ.mul (((continuous_apply j).comp continuous_snd).continuousOn)
    simpa only [Matrix.mulVec, dotProduct, Function.comp_def] using
      (continuous_pow 2).comp_continuousOn hlin
  have hden_cont : ContinuousOn den (K ×ˢ S) :=
    Continuous.continuousOn (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_snd).pow 2)
  obtain ⟨p_min, hp_min, hmin⟩ := (hK.prod (isCompact_sphere (0 : V → ℝ) 1)).exists_isMinOn
    (hK_ne.prod hS_ne) (hnum_cont.div hden_cont fun p hp ↦ (hden_pos p.2 hp.2).ne')
  let μ : ℝ := num p_min / den p_min
  have hμ_pos : 0 < μ := by
    refine div_pos ?_ (hden_pos p_min.2 hp_min.2)
    have hw_ne : p_min.2 ≠ 0 := by intro h; simp [h] at hp_min
    have hpd := hyperIdealJacobian_posDef hΘ (hK_sub hp_min.1)
    have hmv_ne : (hyperIdealJacobian T Θ p_min.1).mulVec p_min.2 ≠ 0 := fun h0 ↦ by
      have hpos : 0 < dotProduct p_min.2 ((hyperIdealJacobian T Θ p_min.1).mulVec p_min.2) := by
        simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hw_ne
      rw [h0, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hmv_ne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hj)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j))
  refine ⟨μ, hμ_pos, fun u hu w ↦ ?_⟩
  by_cases hw : w = 0
  · simp [hw]
  · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let w' : V → ℝ := ‖w‖⁻¹ • w
    have hw'S : w' ∈ S := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnw.le), inv_mul_cancel₀ hnw.ne']
    have hle : μ ≤ num (u, w') / den (u, w') := hmin ⟨hu, hw'S⟩
    have hnum_eq :
        num (u, w') = ‖w‖⁻¹ ^ 2 * ∑ i : V, ((hyperIdealJacobian T Θ u).mulVec w i) ^ 2 := by
      dsimp only [num, w']
      simp_rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have hden_eq : den (u, w') = ‖w‖⁻¹ ^ 2 * ∑ i : V, w i ^ 2 := by
      dsimp only [den, w']
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have hw_sq_pos : 0 < ∑ i : V, w i ^ 2 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hj)
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j))
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hnw.ne')),
      le_div_iff₀ hw_sq_pos] at hle
    exact hle

private lemma hasDerivWithinAt_hyperCalabiEnergy_sol {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k u₀ : V → ℝ} {u : ℝ → V → ℝ}
    (hu_sol : IsGlobalForwardODESol (hyperCalabiFieldU T Θ k) (hyperSurfaceUDom V) u₀ u)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ hyperCalabiEnergy T Θ k (u s))
      (-2 * ∑ i : V, ((hyperIdealJacobian T Θ (u t)).mulVec
        (fun j ↦ hyperIdealCurvatureU T Θ (u t) j - k j) i) ^ 2) (Ici t) t := by
  let sqFn : (V → ℝ) → ℝ := fun w ↦ ∑ j : V, (w j - k j) ^ 2
  let proj : V → (V → ℝ) →L[ℝ] ℝ :=
    fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j
  let w₀ : V → ℝ := hyperIdealCurvatureU T Θ (u t)
  have hsq_fd : HasFDerivAt sqFn
      (∑ j : V, (2 • (proj j w₀ - k j) ^ (2 - 1)) • proj j) w₀ :=
    HasFDerivAt.fun_sum fun j _ ↦ ((proj j).hasFDerivAt.sub_const (k j)).pow 2
  have hK_d : HasDerivWithinAt (hyperIdealCurvatureU T Θ ∘ u)
      ((hyperIdealJacobian T Θ (u t)).mulVec (hyperCalabiFieldU T Θ k (u t))) (Ici t) t := by
    simpa [Matrix.toLin'_apply] using
      (hasFDerivAt_hyperIdealCurvatureU hΘ (hu_sol.mem_domain ht)).comp_hasDerivWithinAt t
        (hu_sol.hasDerivWithinAt_Ici ht)
  have hcomp := (hsq_fd.comp_hasDerivWithinAt t hK_d).congr
    (fun _ _ ↦ by dsimp only [Function.comp_def, sqFn, hyperCalabiEnergy])
    (by dsimp only [Function.comp_def, sqFn, hyperCalabiEnergy])
  refine hcomp.congr_deriv ?_
  let d : V → ℝ := fun j ↦ hyperIdealCurvatureU T Θ (u t) j - k j
  let v : V → ℝ := (hyperIdealJacobian T Θ (u t)).mulVec d
  have hv_eq : hyperCalabiFieldU T Θ k (u t) = -v := hyperCalabiFieldU_eq_neg_mulVec T Θ k (u t)
  simp only [sum_apply, smul_apply, proj, ContinuousLinearMap.proj_apply, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, w₀, hv_eq, Matrix.mulVec_neg]
  change (∑ j : V, 2 * d j * -((hyperIdealJacobian T Θ (u t)).mulVec v j)) = -2 * ∑ i : V, v i ^ 2
  have hsym_dot : ∑ j : V, d j * ((hyperIdealJacobian T Θ (u t)).mulVec v j) =
      ∑ i : V, v i ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : ∑ j : V, d j * (hyperIdealJacobian T Θ (u t) j i * v i) =
        (∑ j : V, hyperIdealJacobian T Θ (u t) i j * d j) * v i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hyperIdealJacobian_isSymm T Θ (u t)).apply j i]; ring
    rw [hrow]
    change v i * v i = v i ^ 2
    ring
  have hlhs : (∑ j : V, 2 * d j * -((hyperIdealJacobian T Θ (u t)).mulVec v j)) =
      -2 * ∑ j : V, d j * ((hyperIdealJacobian T Θ (u t)).mulVec v j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlhs, hsym_dot]

private lemma abs_hyperRadiusOfU_sub_le {B_up a b : ℝ} (hB : B_up < 0)
    (ha : a ≤ B_up) (hb : b ≤ B_up) :
    |hyperRadiusOfU a - hyperRadiusOfU b| ≤ Real.sinh (hyperRadiusOfU B_up) * |a - b| := by
  have hsinh_mono : ∀ {x y : ℝ}, x ≤ y → Real.sinh x ≤ Real.sinh y := fun hxy ↦ by
    rw [Real.sinh_eq, Real.sinh_eq]
    linarith [Real.exp_le_exp.mpr hxy, Real.exp_le_exp.mpr (neg_le_neg hxy)]
  have hstep : ∀ {x y : ℝ}, x ≤ y → y ≤ B_up →
      |hyperRadiusOfU y - hyperRadiusOfU x| ≤ Real.sinh (hyperRadiusOfU B_up) * (y - x) := by
    intro x y hxy hyB
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := hyperRadiusOfU)
      (f' := fun z ↦ Real.sinh (hyperRadiusOfU z)) (C := Real.sinh (hyperRadiusOfU B_up))
      (a := x) (b := y)
      (fun z hz ↦
        (hasDerivAt_hyperRadiusOfU (lt_of_le_of_lt hz.2 (hyB.trans_lt hB))).hasDerivWithinAt)
      (fun z hz ↦ by
        have hzB : z < B_up := lt_of_lt_of_le hz.2 hyB
        have hr_pos : 0 < hyperRadiusOfU z := hyperRadiusOfU_pos (lt_trans hzB hB)
        rw [Real.norm_of_nonneg (Real.sinh_pos_iff.mpr hr_pos).le]
        exact hsinh_mono (strictMonoOn_hyperRadiusOfU (lt_trans hzB hB) hB hzB).le)
      y ⟨hxy, le_rfl⟩
    simpa only [Real.norm_eq_abs] using h1
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm a b, abs_sub_comm (hyperRadiusOfU a), abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hstep hab hb
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hstep hba ha

open scoped Matrix.Norms.Elementwise in
/-- **Theorem 3**: if $\overline{K} = k$ is hyperbolic attainable, then for every
initial vector $u_0 \in \mathbb{R}_-^V$, the hyperbolic Calabi flow Eq. (3.1) exists for all
$t \ge 0$, is unique, and converges exponentially fast to the unique $u^* \in \mathbb{R}_-^V$ (and
its radius vector $r(t) = r(u(t))$ converges exponentially fast to the unique $r^* = r(u^*) \in
\mathbb{R}_+^V$ producing a hyperbolic ideal circle pattern metric with curvature $k$). -/
theorem hyperCalabiFlowU_exp_convergence {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k u₀ : V → ℝ} (hk : IsHyperAttainable T Θ k)
    (hu₀ : u₀ ∈ hyperSurfaceUDom V) :
    ∃ u : ℝ → V → ℝ, ∃ u_star ∈ hyperSurfaceUDom V, ∃ C_exp > 0, ∃ μ > 0,
      IsGlobalForwardODESol (hyperCalabiFieldU T Θ k) (hyperSurfaceUDom V) u₀ u ∧
      (∀ y : ℝ → V → ℝ,
        IsGlobalForwardODESol (hyperCalabiFieldU T Θ k) (hyperSurfaceUDom V) u₀ y →
        EqOn y u (Ici 0)) ∧
      hyperIdealCurvatureU T Θ u_star = k ∧
      ProducesHyperIdealMetric T Θ k (hyperSurfaceRadiusOfU u_star) ∧
      (∀ t ∈ Ici 0,
        hyperCalabiEnergy T Θ k (u t) ≤
          hyperCalabiEnergy T Θ k u₀ * Real.exp (-(2 * μ) * t)) ∧
      (∀ t ∈ Ici 0, ∀ i : V,
        |hyperIdealCurvatureU T Θ (u t) i - k i| ≤
          Real.sqrt (hyperCalabiEnergy T Θ k u₀) * Real.exp (-μ * t)) ∧
      (∀ t ∈ Ici 0, ‖u t - u_star‖ ≤ C_exp * Real.exp (-μ * t)) ∧
      (∀ t ∈ Ici 0,
        ‖hyperSurfaceRadiusOfU (u t) - hyperSurfaceRadiusOfU u_star‖ ≤
          C_exp * Real.exp (-μ * t)) := by
  have : Nonempty V := T.nonempty
  obtain ⟨u, R_low, _, B_up, hB_up, hu_sol, hu_box, hu_uniq⟩ :=
    hyperCalabiFlowU_global_existence hΘ hk hu₀
  obtain ⟨u_star, ⟨hu_star, hk_eq⟩, hu_star_uniq⟩ := existsUnique_u_hyperIdealCurvatureU_eq hΘ hk
  let K_trap : Set (V → ℝ) := Set.pi Set.univ (fun _ : V ↦ Icc (-R_low) B_up)
  have hK_compact : IsCompact K_trap := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_sub : K_trap ⊆ hyperSurfaceUDom V := fun z hz i ↦
    lt_of_le_of_lt (hz i (Set.mem_univ i)).2 hB_up
  have hu_K : ∀ t ∈ Ici (0 : ℝ), u t ∈ K_trap := fun t ht i _ ↦ hu_box t ht i
  have hK_ne : K_trap.Nonempty := ⟨u 0, hu_K 0 le_rfl⟩
  obtain ⟨μ, hμ_pos, hspec⟩ :=
    exists_pos_hyperJacobian_sq_lower_bound hΘ hK_compact hK_ne hK_sub
  have hE_cont : ContinuousOn (fun s ↦ hyperCalabiEnergy T Θ k (u s)) (Ici 0) := by
    simp_rw [hyperCalabiEnergy_def]
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hKi :=
      (contDiffOn_pi.mp (contDiffOn_hyperIdealCurvatureU hΘ (n := 1)) i).continuousOn.comp
        hu_sol.continuousOn fun s hs ↦ hu_sol.mem_domain hs
    exact (hKi.sub continuousOn_const).pow 2
  have hE_decay : ∀ t ∈ Ici (0 : ℝ),
      hyperCalabiEnergy T Θ k (u t) ≤
        hyperCalabiEnergy T Θ k u₀ * Real.exp (-(2 * μ) * t) := fun t ht ↦ by
    have hb := le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun s ↦ hyperCalabiEnergy T Θ k (u s))
      (V' := fun s ↦ -2 * ∑ i : V, ((hyperIdealJacobian T Θ (u s)).mulVec
        (fun j ↦ hyperIdealCurvatureU T Θ (u s) j - k j) i) ^ 2)
      (a := 0) (lam := 2 * μ) hE_cont
      (fun s hs ↦ hasDerivWithinAt_hyperCalabiEnergy_sol hΘ hu_sol hs)
      (fun s hs ↦ by
        have hsp := hspec (u s) (hu_K s hs) (fun j ↦ hyperIdealCurvatureU T Θ (u s) j - k j)
        rw [hyperCalabiEnergy_def]; linarith) ht
    simpa only [hu_sol.apply_zero, sub_zero] using hb
  have hK_decay : ∀ t ∈ Ici (0 : ℝ), ∀ i : V,
      |hyperIdealCurvatureU T Θ (u t) i - k i| ≤
        Real.sqrt (hyperCalabiEnergy T Θ k u₀) * Real.exp (-μ * t) := fun t ht i ↦ by
    have hsq_le : (hyperIdealCurvatureU T Θ (u t) i - k i) ^ 2 ≤
        hyperCalabiEnergy T Θ k u₀ * Real.exp (-μ * t) ^ 2 := by
      have h1 : (hyperIdealCurvatureU T Θ (u t) i - k i) ^ 2 ≤ hyperCalabiEnergy T Θ k (u t) := by
        rw [hyperCalabiEnergy_def]
        exact Finset.single_le_sum (f := fun j ↦ (hyperIdealCurvatureU T Θ (u t) j - k j) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hexp2 : Real.exp (-(2 * μ) * t) = Real.exp (-μ * t) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      exact h1.trans ((hE_decay t ht).trans_eq (by rw [hexp2]))
    have hrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (hyperCalabiEnergy_nonneg T Θ k u₀),
      Real.sqrt_sq (Real.exp_pos _).le] at hrt
  let J_sum : (V → ℝ) → ℝ := fun z ↦ ∑ i : V, ∑ j : V, |hyperIdealJacobian T Θ z j i|
  have hJ_cont : ContinuousOn J_sum K_trap :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
      ((contDiffOn_pi.mp (contDiffOn_pi.mp
        (contDiffOn_hyperIdealJacobian hΘ (n := 1)) j) i).continuousOn.mono hK_sub).abs
  obtain ⟨z_max, _, hJ_max⟩ := hK_compact.exists_isMaxOn hK_ne hJ_cont
  let B_J : ℝ := max (J_sum z_max) 1
  have hB_J_pos : 0 < B_J := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let A : ℝ := B_J * Real.sqrt (hyperCalabiEnergy T Θ k u₀)
  have hA_nn : 0 ≤ A := mul_nonneg hB_J_pos.le (Real.sqrt_nonneg _)
  have hv_bnd : ∀ s ∈ Ici (0 : ℝ), ∀ i : V,
      |hyperCalabiFieldU T Θ k (u s) i| ≤ A * Real.exp (-μ * s) := fun s hs i ↦ by
    rw [hyperCalabiFieldU_apply]
    have htri : |∑ j : V, (k j - hyperIdealCurvatureU T Θ (u s) j) *
        hyperIdealJacobian T Θ (u s) j i| ≤
        ∑ j : V, (Real.sqrt (hyperCalabiEnergy T Θ k u₀) * Real.exp (-μ * s)) *
          |hyperIdealJacobian T Θ (u s) j i| :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (hK_decay s hs j) (abs_nonneg _)
    rw [← Finset.mul_sum] at htri
    have hJ_le : ∑ j : V, |hyperIdealJacobian T Θ (u s) j i| ≤ B_J := by
      have h1 : ∑ j : V, |hyperIdealJacobian T Θ (u s) j i| ≤ J_sum (u s) :=
        Finset.single_le_sum (f := fun m ↦ ∑ j : V, |hyperIdealJacobian T Θ (u s) j m|)
          (fun m _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      exact h1.trans ((hJ_max (hu_K s hs)).trans (le_max_left _ _))
    calc |∑ j : V, (k j - hyperIdealCurvatureU T Θ (u s) j) * hyperIdealJacobian T Θ (u s) j i|
        ≤ (Real.sqrt (hyperCalabiEnergy T Θ k u₀) * Real.exp (-μ * s)) * B_J :=
          htri.trans (mul_le_mul_of_nonneg_left hJ_le (by positivity))
      _ = A * Real.exp (-μ * s) := by dsimp only [A]; ring
  have htail : ∀ {t T_end : ℝ}, 0 ≤ t → t ≤ T_end → ∀ i : V,
      |u T_end i - u t i| ≤ (A / μ) * Real.exp (-μ * t) := fun {t T_end} ht htT i ↦
    exp_tail_of_abs_hasDerivWithinAt_le hμ_pos hA_nn
      ((continuous_apply i).comp_continuousOn hu_sol.continuousOn)
      (fun s hs ↦ hasDerivWithinAt_pi.mp (hu_sol.hasDerivWithinAt_Ici hs) i)
      (fun s hs ↦ hv_bnd s hs i) ht htT
  obtain ⟨u_lim, hu_lim_K, φ, hφ_mono, hu_lim_tend⟩ :=
    hK_compact.tendsto_subseq (fun n : ℕ ↦ hu_K (n : ℝ) (Nat.cast_nonneg n))
  have hu_lim_dom : u_lim ∈ hyperSurfaceUDom V := hK_sub hu_lim_K
  have hexp_φ_zero : Tendsto (fun n : ℕ ↦ Real.exp (-μ * (φ n : ℝ))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ μ * (φ n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hμ_pos
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
    exact (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp hlin)).congr
      fun n ↦ by simp [Real.exp_neg]
  have hu_lim_eq : u_lim = u_star := by
    refine hu_star_uniq u_lim ⟨hu_lim_dom, funext fun j ↦ ?_⟩
    have hK_cont_at : ContinuousAt (fun z ↦ hyperIdealCurvatureU T Θ z j) u_lim :=
      ((contDiffOn_pi.mp (contDiffOn_hyperIdealCurvatureU hΘ (n := 1)) j).continuousOn
        u_lim hu_lim_dom).continuousAt ((isOpen_hyperSurfaceUDom V).mem_nhds hu_lim_dom)
    have hlim1 : Tendsto (fun n : ℕ ↦ hyperIdealCurvatureU T Θ (u (φ n : ℝ)) j - k j)
        atTop (𝓝 (hyperIdealCurvatureU T Θ u_lim j - k j)) :=
      (hK_cont_at.tendsto.comp hu_lim_tend).sub_const (k j)
    have hlim2 : Tendsto (fun n : ℕ ↦ hyperIdealCurvatureU T Θ (u (φ n : ℝ)) j - k j)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_)
        (by simpa using hexp_φ_zero.const_mul (Real.sqrt (hyperCalabiEnergy T Θ k u₀)))
      rw [Real.norm_eq_abs, ← neg_mul]
      exact hK_decay (φ n : ℝ) (Nat.cast_nonneg _) j
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim1 hlim2)
  rw [hu_lim_eq] at hu_lim_K hu_lim_tend
  have hu_conv : ∀ t ∈ Ici (0 : ℝ), ∀ i : V,
      |u t i - u_star i| ≤ (A / μ) * Real.exp (-μ * t) := fun t ht i ↦ by
    have hlim_i : Tendsto (fun n : ℕ ↦ |u (φ n : ℝ) i - u t i|) atTop
        (𝓝 |u_star i - u t i|) :=
      (((continuous_apply i).tendsto u_star).comp hu_lim_tend |>.sub_const (u t i)).abs
    have hev_le : ∀ᶠ n : ℕ in atTop,
        |u (φ n : ℝ) i - u t i| ≤ (A / μ) * Real.exp (-μ * t) := by
      filter_upwards [Filter.eventually_ge_atTop ⌈t⌉₊] with n hn
      have ht_le : t ≤ (φ n : ℝ) :=
        (Nat.le_ceil t).trans (by exact_mod_cast hn.trans (hφ_mono.id_le n))
      exact htail ht ht_le i
    rw [abs_sub_comm]
    exact le_of_tendsto hlim_i hev_le
  let L_r : ℝ := Real.sinh (hyperRadiusOfU B_up)
  have hL_r_pos : 0 < L_r := Real.sinh_pos_iff.mpr (hyperRadiusOfU_pos hB_up)
  let C_exp : ℝ := max (A / μ + 1) (L_r * (A / μ) + 1)
  have hC_exp_pos : 0 < C_exp :=
    lt_of_lt_of_le (by positivity : 0 < A / μ + 1) (le_max_left _ _)
  have hprod : ProducesHyperIdealMetric T Θ k (hyperSurfaceRadiusOfU u_star) := by
    rw [producesHyperIdealMetric_iff hΘ]
    exact ⟨mem_radiusDom_iff.mpr fun i ↦ hyperSurfaceRadiusOfU_pos hu_star i,
      by simpa [hyperIdealCurvature_def, hyperSurfaceUOfRadius_hyperSurfaceRadiusOfU hu_star]
        using hk_eq⟩
  refine ⟨u, u_star, hu_star, C_exp, hC_exp_pos, μ, hμ_pos, hu_sol, hu_uniq, hk_eq, hprod,
    hE_decay, hK_decay, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hleC : A / μ ≤ C_exp := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
    exact (hu_conv t ht i).trans (mul_le_mul_of_nonneg_right hleC (Real.exp_pos _).le)
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, hyperSurfaceRadiusOfU_apply, hyperSurfaceRadiusOfU_apply]
    have hlip := abs_hyperRadiusOfU_sub_le hB_up (hu_box t ht i).2
      (hu_lim_K i (Set.mem_univ i)).2
    have hleC : L_r * (A / μ) ≤ C_exp :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    calc |hyperRadiusOfU (u t i) - hyperRadiusOfU (u_star i)|
        ≤ L_r * ((A / μ) * Real.exp (-μ * t)) :=
          hlip.trans (mul_le_mul_of_nonneg_left (hu_conv t ht i) hL_r_pos.le)
      _ = (L_r * (A / μ)) * Real.exp (-μ * t) := by ring
      _ ≤ C_exp * Real.exp (-μ * t) := mul_le_mul_of_nonneg_right hleC (Real.exp_pos _).le

/-- **Theorem 1 (Hyperbolic Background Geometry)** (flow Eq. (1.4)): under
condition $\mathbf{(C1)}$, if $\overline{K} = k$ is hyperbolic attainable, then for every initial
radius vector $r_0 \in \mathbb{R}_+^V$, the hyperbolic combinatorial Calabi flow Eq. (1.4) has
a unique global forward solution $r : [0, \infty) \to \mathbb{R}_+^V$, which converges exponentially
fast to the unique radius vector $r^* \in \mathbb{R}_+^V$ producing a hyperbolic ideal circle
pattern metric with discrete curvatures $k$. -/
theorem hyperCalabiFlowR_global_exp_convergence {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k r₀ : V → ℝ} (hk : IsHyperAttainable T Θ k)
    (hr₀ : r₀ ∈ RadiusDom V) :
    ∃ r : ℝ → V → ℝ, ∃ r_star : V → ℝ, ∃ C_exp > 0, ∃ μ > 0,
      IsGlobalForwardODESol (hyperCalabiFieldR T Θ k) (RadiusDom V) r₀ r ∧
      (∀ y : ℝ → V → ℝ,
        IsGlobalForwardODESol (hyperCalabiFieldR T Θ k) (RadiusDom V) r₀ y →
        EqOn y r (Ici 0)) ∧
      ProducesHyperIdealMetric T Θ k r_star ∧
      (∀ r' : V → ℝ, ProducesHyperIdealMetric T Θ k r' → r' = r_star) ∧
      (∀ t ∈ Ici 0, ∀ i : V,
        |hyperIdealCurvature T Θ (r t) i - k i| ≤
          Real.sqrt (hyperCalabiEnergy T Θ k (hyperSurfaceUOfRadius r₀)) *
            Real.exp (-μ * t)) ∧
      (∀ t ∈ Ici 0, ‖r t - r_star‖ ≤ C_exp * Real.exp (-μ * t)) := by
  have hr₀_pos := mem_radiusDom_iff.mp hr₀
  have hu₀ : hyperSurfaceUOfRadius r₀ ∈ hyperSurfaceUDom V := hyperSurfaceUOfRadius_mem hr₀_pos
  obtain ⟨u, u_star, hu_star, C_exp, hC_exp, μ, hμ, hu_sol, hu_uniq, _, hprod, _, hK_dec, _,
    hr_conv⟩ := hyperCalabiFlowU_exp_convergence hΘ hk hu₀
  let r : ℝ → V → ℝ := fun t ↦ hyperSurfaceRadiusOfU (u t)
  let r_star : V → ℝ := hyperSurfaceRadiusOfU u_star
  have hr_sol : IsGlobalForwardODESol (hyperCalabiFieldR T Θ k) (RadiusDom V) r₀ r := by
    have h := hyperCalabiFieldR_sol_of_fieldU hΘ hu_sol
    rwa [hyperSurfaceRadiusOfU_hyperSurfaceUOfRadius hr₀_pos] at h
  obtain ⟨_, _, hr_star_uniq_all⟩ := existsUnique_producesHyperIdealMetric hΘ hk
  refine ⟨r, r_star, C_exp, hC_exp, μ, hμ, hr_sol, fun y hy t ht ↦ ?_, hprod,
    fun r' hr' ↦ hr_star_uniq_all r' hr' |>.trans (hr_star_uniq_all r_star hprod).symm,
    fun t ht i ↦ ?_, hr_conv⟩
  · have hy_u := hyperCalabiFieldU_sol_of_fieldR hΘ hy
    have heq_u := hu_uniq _ hy_u ht
    calc y t = hyperSurfaceRadiusOfU (hyperSurfaceUOfRadius (y t)) :=
          (hyperSurfaceRadiusOfU_hyperSurfaceUOfRadius
            (mem_radiusDom_iff.mp (hy.mem_domain ht))).symm
      _ = hyperSurfaceRadiusOfU (u t) := congrArg hyperSurfaceRadiusOfU heq_u
  · simpa only [r, hyperIdealCurvature_def,
      hyperSurfaceUOfRadius_hyperSurfaceRadiusOfU (hu_sol.mem_domain ht)] using hK_dec t ht i

end HyperbolicConvergence
end Papers.arxiv_2501_01678
