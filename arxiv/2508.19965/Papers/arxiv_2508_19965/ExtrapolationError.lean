module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hong Wang, Hongfei Fu,
   "High-order nonuniform time-stepping and MBP-preserving linear schemes for the time-fractional
   Allen-Cahn equation", arXiv:2508.19965, https://arxiv.org/abs/2508.19965. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.NonuniformCaputoL1

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Nonuniform Linear Extrapolation Error and Graded-Mesh Estimates

Formalizes the two-level nonuniform linear predictor $\hat{v}(t_n)$, the associated extrapolation
truncation error $\mathcal{R}^n[v] := v(t_n) - \hat{v}(t_n)$, its integral Taylor remainder
identities (including the weakly singular improper integral at $t_0 = 0$ for $n = 2$), the general
nonuniform-grid error estimate under weak initial singularity $|v''(t)| \le C(1 + t^{\iota - 2})$
($0 < \iota < 1$), and the optimal $\mathcal{O}(N^{-\min\{2, \gamma \iota\}})$ convergence bound on
graded temporal meshes $t_k = T(k / N)^\gamma$ ($\gamma \ge 1$).

## Main declarations

- `Papers.arxiv_2508_19965.linearExtrap`, `Papers.arxiv_2508_19965.extrapError`,
  `Papers.arxiv_2508_19965.gradedGrid`: two-level nonuniform linear extrapolation $\hat{v}(t_n)$,
  extrapolation error $\mathcal{R}^n[v]$, and graded temporal mesh $t_k = T(k / N)^\gamma$, with
  basic endpoint, positivity, boundedness, and strict-monotonicity lemmas.
- `Papers.arxiv_2508_19965.extrapError_eq_split_integral`,
  `Papers.arxiv_2508_19965.extrapError_eq_taylor_integral`: integral Taylor remainder identities
  for $\mathcal{R}^n[v]$ when $n \ge 3$ in both adjacent-interval split form and two-interval form.
- `Papers.arxiv_2508_19965.tendsto_mul_deriv_zero_right`,
  `Papers.arxiv_2508_19965.integrableOn_mul_iteratedDeriv_Ioo`,
  `Papers.arxiv_2508_19965.sub_sub_mul_deriv_eq_neg_integral_Ioo`,
  `Papers.arxiv_2508_19965.extrapError_two_eq_integral`: singular boundary limit
  $\lim_{\delta \to 0^+} \delta v'(\delta) = 0$, Lebesgue integrability of $s v''(s)$ on
  $(0, t_1)$, improper integration-by-parts Taylor identity at $t_0 = 0$, and the $n = 2$ integral
  representation of $\mathcal{R}^2[v]$.
- `Papers.arxiv_2508_19965.extrapError_nonuniform_bound`: nonuniform temporal grid bound for
  $|\mathcal{R}^n[v]|$ ($n = 2$ and $3 \le n \le N$) with constant $C_v \ge 0$ independent of $N$
  and the grid $t$.
- `Papers.arxiv_2508_19965.gradedGrid_step_le`, `Papers.arxiv_2508_19965.gradedGrid_ratio_le`,
  `Papers.arxiv_2508_19965.extrapError_graded_bound`: graded-mesh step-size and node-ratio bounds
  and the uniform $\mathcal{O}(N^{-\min\{2, \gamma \iota\}})$ extrapolation error bound.

## Source correspondence

- `tFAC_sESAV_MBP.tex` (`arXiv:2508.19965`):
  - Section 2.1 (L516): definitions of $\hat{v}(t_n)$ (`linearExtrap`),
    $\mathcal{R}^n[v]$ (`extrapError`), and graded temporal grids $t_k = T(k / N)^\gamma$
    (`gradedGrid`).
  - Lemma 2.2 (Eq. (2.16), L518–534):
    `extrapError_nonuniform_bound`.
  - Lemma 2.2 (Eq. (2.17), L535–540):
    `extrapError_graded_bound`.
  - Appendix A (Eq. (A.1), L2093–2135):
    `extrapError_eq_split_integral`, `extrapError_eq_taylor_integral`,
    `tendsto_mul_deriv_zero_right`, `integrableOn_mul_iteratedDeriv_Ioo`,
    `sub_sub_mul_deriv_eq_neg_integral_Ioo`, `extrapError_two_eq_integral`,
    `gradedGrid_step_le`, `gradedGrid_ratio_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_19965

open Filter MeasureTheory NumericalAnalysis Real Set
open scoped Topology

/-! ### 1. Nonuniform Linear Extrapolation and Graded Temporal Grids -/

/-- Two-level nonuniform linear extrapolation
$\hat{v}(t_n) = (1 + r_n) v(t_{n-1}) - r_n v(t_{n-2})$, where $r_n = \tau_n / \tau_{n-1}$ is the
adjacent temporal step-size ratio. -/
noncomputable def linearExtrap (t : ℕ → ℝ) (v : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 + gridRatio t n) * v (t (n - 1)) - gridRatio t n * v (t (n - 2))

@[simp, grind =] theorem linearExtrap_def (t : ℕ → ℝ) (v : ℝ → ℝ) (n : ℕ) :
    linearExtrap t v n =
      (1 + gridRatio t n) * v (t (n - 1)) - gridRatio t n * v (t (n - 2)) := by
  rfl

/-- Linear extrapolation error $\mathcal{R}^n[v] = v(t_n) - \hat{v}(t_n)$ on a temporal grid $t$. -/
noncomputable def extrapError (t : ℕ → ℝ) (v : ℝ → ℝ) (n : ℕ) : ℝ :=
  v (t n) - linearExtrap t v n

@[simp, grind =] theorem extrapError_def (t : ℕ → ℝ) (v : ℝ → ℝ) (n : ℕ) :
    extrapError t v n = v (t n) - linearExtrap t v n := by
  rfl

/-- Graded temporal grid $t_k = T (k / N)^\gamma$ on $[0, T]$ with $N$ subintervals and grading
exponent $\gamma$. -/
noncomputable def gradedGrid (T : ℝ) (N : ℕ) (γ : ℝ) (k : ℕ) : ℝ :=
  T * ((k : ℝ) / (N : ℝ)) ^ γ

theorem gradedGrid_def (T : ℝ) (N : ℕ) (γ : ℝ) (k : ℕ) :
    gradedGrid T N γ k = T * ((k : ℝ) / (N : ℝ)) ^ γ := by
  rfl

/-- Initial node of the graded grid: `gradedGrid T N γ 0 = 0` for `γ ≠ 0`. -/
@[simp] theorem gradedGrid_zero (T : ℝ) (N : ℕ) {γ : ℝ} (hγ : γ ≠ 0) :
    gradedGrid T N γ 0 = 0 := by
  rw [gradedGrid_def, Nat.cast_zero, zero_div, Real.zero_rpow hγ, mul_zero]

/-- Terminal node of the graded grid: `gradedGrid T N γ N = T` for `N ≠ 0`. -/
@[simp] theorem gradedGrid_self (T : ℝ) {N : ℕ} (hN : N ≠ 0) (γ : ℝ) :
    gradedGrid T N γ N = T := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [gradedGrid_def, div_self hN', Real.one_rpow, mul_one]

/-- Nonnegativity of graded grid nodes when `0 ≤ T`. -/
theorem gradedGrid_nonneg {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (γ : ℝ) (k : ℕ) :
    0 ≤ gradedGrid T N γ k := by
  rw [gradedGrid_def]
  exact mul_nonneg hT (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)) γ)

/-- Strict positivity of interior and terminal graded grid nodes `k ≥ 1` when `0 < T` and
`0 < N`. -/
theorem gradedGrid_pos {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (γ : ℝ) {k : ℕ} (hk : 0 < k) :
    0 < gradedGrid T N γ k := by
  rw [gradedGrid_def]
  have hdiv : 0 < (k : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hN)
  exact mul_pos hT (Real.rpow_pos_of_pos hdiv γ)

/-- Upper bound `gradedGrid T N γ k ≤ T` for `0 ≤ T`, `0 ≤ γ`, and `k ≤ N`. -/
theorem gradedGrid_le_self {T : ℝ} (hT : 0 ≤ T) {N : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {k : ℕ}
    (hk : k ≤ N) : gradedGrid T N γ k ≤ T := by
  rw [gradedGrid_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · simp
    · rw [Nat.cast_zero, zero_div, Real.zero_rpow hγ_pos.ne', mul_zero]
      exact hT
  · have hdiv_nn : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
    have hdiv_le : (k : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hk)
    calc T * ((k : ℝ) / (N : ℝ)) ^ γ ≤ T * 1 ^ γ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hdiv_nn hdiv_le hγ) hT
      _ = T := by rw [Real.one_rpow, mul_one]

/-- Strict monotonicity of the graded temporal grid `k ↦ gradedGrid T N γ k` for `0 < T`,
`0 < N`, and `0 < γ`. -/
theorem gradedGrid_strictMono {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {γ : ℝ} (hγ : 0 < γ) :
    StrictMono (gradedGrid T N γ) := by
  intro j k hjk
  rw [gradedGrid_def, gradedGrid_def]
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hj_nn : 0 ≤ (j : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg j) hN'.le
  have hdiv_lt : (j : ℝ) / (N : ℝ) < (k : ℝ) / (N : ℝ) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hjk) hN'
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hj_nn hdiv_lt hγ) hT

/-! ### 2. Integral Taylor Remainder Representations -/

private lemma contDiffAt_two_of_mem_Ioo {T : ℝ} {v : ℝ → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T)) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    ContDiffAt ℝ 2 v s :=
  hv_c2.contDiffAt (Ioc_mem_nhds hs.1 hs.2)

private lemma hasDerivAt_deriv_of_mem_Ioo {T : ℝ} {v : ℝ → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T)) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    HasDerivAt v (deriv v s) s ∧ HasDerivAt (deriv v) (deriv (deriv v) s) s := by
  have hcd_open : ContDiffOn ℝ 2 v (Ioo 0 T) := hv_c2.mono Ioo_subset_Ioc_self
  have hud : UniqueDiffOn ℝ (Ioo (0 : ℝ) T) := isOpen_Ioo.uniqueDiffOn
  have hd1 : DifferentiableAt ℝ v s :=
    (contDiffAt_two_of_mem_Ioo hv_c2 hs).differentiableAt (by norm_num)
  have hcd1' : ContDiffOn ℝ 1 (derivWithin v (Ioo 0 T)) (Ioo 0 T) :=
    hcd_open.derivWithin hud (by norm_num)
  have hd2_within : HasDerivAt (derivWithin v (Ioo 0 T))
      (deriv (derivWithin v (Ioo 0 T)) s) s :=
    ((hcd1'.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt
  have heq : derivWithin v (Ioo 0 T) =ᶠ[𝓝 s] deriv v := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy using
      derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hy)
  rw [heq.deriv_eq] at hd2_within
  exact ⟨hd1.hasDerivAt, hd2_within.congr_of_eventuallyEq heq.symm⟩

private lemma deriv_eq_iteratedDerivWithin_on_Ioo {a b T : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ≤ T) {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T)) :
    ContinuousOn (derivWithin v (Icc a b)) (Icc a b) ∧
    ContinuousOn (iteratedDerivWithin 2 v (Icc a b)) (Icc a b) ∧
    (∀ s ∈ Ioo a b, derivWithin v (Icc a b) s = deriv v s) ∧
    (∀ s ∈ Ioo a b, iteratedDerivWithin 2 v (Icc a b) s = deriv (deriv v) s) := by
  have hsub : Icc a b ⊆ Ioc 0 T := fun x hx ↦ ⟨lt_of_lt_of_le ha hx.1, hx.2.trans hb⟩
  have hcd : ContDiffOn ℝ 2 v (Icc a b) := hv_c2.mono hsub
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨hcd.continuousOn_derivWithin hud (by norm_num),
    hcd.continuousOn_iteratedDerivWithin le_rfl hud, ?_, ?_⟩
  · intro s hs
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  · intro s hs
    have heq : iteratedDerivWithin 2 v (Icc a b) s = iteratedDeriv 2 v s :=
      iteratedDerivWithin_eq_iteratedDeriv hud (contDiffAt_two_of_mem_Ioo hv_c2
        ⟨lt_trans ha hs.1, lt_of_lt_of_le hs.2 hb⟩) ⟨hs.1.le, hs.2.le⟩
    rw [heq, iteratedDeriv_succ, iteratedDeriv_one]

private lemma intervalIntegrable_mul_deriv_deriv {a b T : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ≤ T) {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T))
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) :
    IntervalIntegrable (fun s ↦ w s * deriv (deriv v) s) volume a b := by
  obtain ⟨-, hv2_cont, -, hv2_eq⟩ := deriv_eq_iteratedDerivWithin_on_Ioo ha hab hb hv_c2
  have hint_cont : IntervalIntegrable (fun s ↦ w s * iteratedDerivWithin 2 v (Icc a b) s)
      volume a b :=
    (hw.mul hv2_cont).intervalIntegrable_of_Icc hab.le
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le] at hint_cont ⊢
  refine hint_cont.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [hv2_eq s hs]

private lemma taylor_right_subinterval {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T)) :
    (∫ s in a..b, (b - s) * deriv (deriv v) s) = v b - v a - (b - a) * deriv v a := by
  obtain ⟨hv1_cont, -, hv1_eq, -⟩ := deriv_eq_iteratedDerivWithin_on_Ioo ha hab hb hv_c2
  have hv_cont : ContinuousOn v (Icc a b) :=
    hv_c2.continuousOn.mono fun x hx ↦ ⟨lt_of_lt_of_le ha hx.1, hx.2.trans hb⟩
  let F : ℝ → ℝ := fun s ↦ v s + (b - s) * derivWithin v (Icc a b) s
  have hF_cont : ContinuousOn F (Icc a b) :=
    hv_cont.add ((continuousOn_const.sub continuousOn_id).mul hv1_cont)
  have hF_deriv : ∀ s ∈ Ioo a b, HasDerivAt F ((b - s) * deriv (deriv v) s) s := by
    intro s hs
    have hs_Ioo : s ∈ Ioo 0 T := ⟨lt_trans ha hs.1, lt_of_lt_of_le hs.2 hb⟩
    obtain ⟨hd1, hd2⟩ := hasDerivAt_deriv_of_mem_Ioo hv_c2 hs_Ioo
    have hd1_within : HasDerivAt (derivWithin v (Icc a b)) (deriv (deriv v) s) s := by
      refine hd2.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy using hv1_eq y hy
    have hsub_d : HasDerivAt (fun x ↦ b - x) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub b
    have hF_d := hd1.add (hsub_d.mul hd1_within)
    convert hF_d using 1
    rw [hv1_eq s hs]
    ring
  have hint : IntervalIntegrable (fun s ↦ (b - s) * deriv (deriv v) s) volume a b :=
    intervalIntegrable_mul_deriv_deriv ha hab hb hv_c2 (continuousOn_const.sub continuousOn_id)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hF_cont hF_deriv hint
  have hda : DifferentiableAt ℝ v a :=
    (contDiffAt_two_of_mem_Ioo hv_c2 ⟨ha, lt_of_lt_of_le hab hb⟩).differentiableAt (by norm_num)
  have hva : derivWithin v (Icc a b) a = deriv v a :=
    hda.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab a ⟨le_rfl, hab.le⟩)
  have hFb : F b = v b := by simp [F]
  have hFa : F a = v a + (b - a) * deriv v a := by simp [F, hva]
  rw [hftc, hFb, hFa]
  ring

private lemma taylor_left_subinterval {c a T : ℝ} (hc : 0 < c) (hca : c < a) (ha : a < T)
    {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T)) :
    (∫ s in c..a, (s - c) * deriv (deriv v) s) = (a - c) * deriv v a - (v a - v c) := by
  let G : ℝ → ℝ := fun s ↦ (s - c) * deriv v s - v s
  have hG_deriv : ∀ s ∈ uIcc c a, HasDerivAt G ((s - c) * deriv (deriv v) s) s := by
    intro s hs
    rw [uIcc_of_le hca.le] at hs
    obtain ⟨hd1, hd2⟩ := hasDerivAt_deriv_of_mem_Ioo hv_c2
      ⟨lt_of_lt_of_le hc hs.1, lt_of_le_of_lt hs.2 ha⟩
    have hsub_d : HasDerivAt (fun x ↦ x - c) 1 s := by
      simpa using (hasDerivAt_id' s).sub_const c
    convert (hsub_d.mul hd2).sub hd1 using 1
    ring
  have hint : IntervalIntegrable (fun s ↦ (s - c) * deriv (deriv v) s) volume c a :=
    intervalIntegrable_mul_deriv_deriv hc hca ha.le hv_c2 (continuousOn_id.sub continuousOn_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint
  dsimp only [G] at hftc
  linarith [show (c - c) * deriv v c = 0 by ring]

/-- Split integral Taylor representation of the linear extrapolation error $\mathcal{R}^n[v]$ for
$n \ge 3$ on $(0, T]$:
$\mathcal{R}^n[v] = \int_{t_{n-1}}^{t_n} (t_n - s) v''(s)\,\mathrm{d}s
+ r_n \int_{t_{n-2}}^{t_{n-1}} (s - t_{n-2}) v''(s)\,\mathrm{d}s$. -/
theorem extrapError_eq_split_integral {t : ℕ → ℝ} (ht : StrictMono t) {n : ℕ} (hn : 3 ≤ n)
    {T : ℝ} (ht_pos : 0 < t (n - 2)) (ht_le : t n ≤ T)
    {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T)) :
    extrapError t v n =
      (∫ s in t (n - 1)..t n, (t n - s) * deriv (deriv v) s) +
        gridRatio t n * (∫ s in t (n - 2)..t (n - 1), (s - t (n - 2)) * deriv (deriv v) s) := by
  have hc_lt_a : t (n - 2) < t (n - 1) := ht (by omega)
  have ha_lt_b : t (n - 1) < t n := ht (by omega)
  have ha_pos : 0 < t (n - 1) := lt_trans ht_pos hc_lt_a
  have ha_lt_T : t (n - 1) < T := lt_of_lt_of_le ha_lt_b ht_le
  have hright := taylor_right_subinterval ha_pos ha_lt_b ht_le hv_c2
  have hleft := taylor_left_subinterval ht_pos hc_lt_a ha_lt_T hv_c2
  have hstep := gridStep_eq_mul_gridRatio ht (show 2 ≤ n by omega)
  have hsub_idx : n - 1 - 1 = n - 2 := by omega
  rw [gridStep_def, gridStep_def, hsub_idx] at hstep
  rw [extrapError_def, linearExtrap_def, hright, hleft]
  linear_combination deriv v (t (n - 1)) * hstep

/-- Two-interval integral Taylor representation of $\mathcal{R}^n[v]$ for $n \ge 3$ on $(0, T]$:
$\mathcal{R}^n[v] = (1 + r_n) \int_{t_{n-1}}^{t_n} v''(s) (t_{n-1} - s)\,\mathrm{d}s
+ r_n \int_{t_{n-2}}^{t_n} v''(s) (s - t_{n-2})\,\mathrm{d}s$. -/
theorem extrapError_eq_taylor_integral {t : ℕ → ℝ} (ht : StrictMono t) {n : ℕ} (hn : 3 ≤ n)
    {T : ℝ} (ht_pos : 0 < t (n - 2)) (ht_le : t n ≤ T)
    {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T)) :
    extrapError t v n =
      (1 + gridRatio t n) * (∫ s in t (n - 1)..t n, deriv (deriv v) s * (t (n - 1) - s)) +
        gridRatio t n * (∫ s in t (n - 2)..t n, deriv (deriv v) s * (s - t (n - 2))) := by
  rw [extrapError_eq_split_integral ht hn ht_pos ht_le hv_c2]
  have hc_lt_a : t (n - 2) < t (n - 1) := ht (by omega)
  have ha_lt_b : t (n - 1) < t n := ht (by omega)
  have ha_pos : 0 < t (n - 1) := lt_trans ht_pos hc_lt_a
  have hi_left : IntervalIntegrable (fun s ↦ deriv (deriv v) s * (s - t (n - 2)))
      volume (t (n - 2)) (t (n - 1)) := by
    simpa [mul_comm] using intervalIntegrable_mul_deriv_deriv ht_pos hc_lt_a
      (ha_lt_b.le.trans ht_le) hv_c2 (continuousOn_id.sub continuousOn_const)
  have hi_right : IntervalIntegrable (fun s ↦ deriv (deriv v) s * (s - t (n - 2)))
      volume (t (n - 1)) (t n) := by
    simpa [mul_comm] using intervalIntegrable_mul_deriv_deriv ha_pos ha_lt_b ht_le hv_c2
      (continuousOn_id.sub continuousOn_const)
  have hi_mid : IntervalIntegrable (fun s ↦ deriv (deriv v) s * (t (n - 1) - s))
      volume (t (n - 1)) (t n) := by
    simpa [mul_comm] using intervalIntegrable_mul_deriv_deriv ha_pos ha_lt_b ht_le hv_c2
      (continuousOn_const.sub continuousOn_id)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right, mul_add]
  have hstep := gridStep_eq_mul_gridRatio ht (show 2 ≤ n by omega)
  have hsub_idx : n - 1 - 1 = n - 2 := by omega
  rw [gridStep_def, gridStep_def, hsub_idx] at hstep
  have hcomb : (1 + gridRatio t n) * (∫ s in t (n - 1)..t n, deriv (deriv v) s * (t (n - 1) - s)) +
      gridRatio t n * (∫ s in t (n - 1)..t n, deriv (deriv v) s * (s - t (n - 2))) =
      ∫ s in t (n - 1)..t n, (t n - s) * deriv (deriv v) s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi_mid.const_mul _) (hi_right.const_mul _)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    linear_combination -deriv (deriv v) s * hstep
  have hcomm_left : (∫ s in t (n - 2)..t (n - 1), deriv (deriv v) s * (s - t (n - 2))) =
      ∫ s in t (n - 2)..t (n - 1), (s - t (n - 2)) * deriv (deriv v) s :=
    intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
  linear_combination -hcomb - gridRatio t n * hcomm_left

private lemma nonneg_of_deriv_deriv_bound {T ι C : ℝ} (hT : 0 < T) {v : ℝ → ℝ}
    (hv_dd : ∀ s ∈ Ioc 0 T, |deriv (deriv v) s| ≤ C * (1 + s ^ (ι - 2))) : 0 ≤ C := by
  have h1 : 0 ≤ C * (1 + T ^ (ι - 2)) := (abs_nonneg _).trans (hv_dd T ⟨hT, le_rfl⟩)
  have h2 : 0 < T ^ (ι - 2) := Real.rpow_pos_of_pos hT (ι - 2)
  nlinarith

/-- Weakly singular boundary limit $\lim_{\delta \to 0^+} \delta v'(\delta) = 0$ for
$v \in C^2(0, T]$ satisfying $|v''(s)| \le C(1 + s^{\iota - 2})$ with $0 < \iota < 1$. -/
theorem tendsto_mul_deriv_zero_right {T ι C : ℝ} (hT : 0 < T) (hι0 : 0 < ι) (hι1 : ι < 1)
    {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T))
    (hv_dd : ∀ s ∈ Ioc 0 T, |deriv (deriv v) s| ≤ C * (1 + s ^ (ι - 2))) :
    Tendsto (fun δ ↦ δ * deriv v δ) (𝓝[>] 0) (𝓝 0) := by
  have hC : 0 ≤ C := nonneg_of_deriv_deriv_bound hT hv_dd
  set a : ℝ := T / 2
  have ha0 : 0 < a := half_pos hT
  have haT : a < T := half_lt_self hT
  let B : ℝ → ℝ := fun δ ↦ (|deriv v a| + C * a) * δ + C / (1 - ι) * δ ^ ι
  have hB_lim : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h2 : Tendsto (fun δ : ℝ ↦ δ ^ ι) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ ↦ δ ^ ι) := Real.continuous_rpow_const hι0.le
      simpa [Real.zero_rpow hι0.ne'] using
        tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
    simpa [B] using (h1.const_mul (|deriv v a| + C * a)).add (h2.const_mul (C / (1 - ι)))
  refine squeeze_zero_norm' ?_ hB_lim
  filter_upwards [Ioo_mem_nhdsGT ha0] with δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδa : δ < a := hδ.2
  have hi_dd : IntervalIntegrable (fun s ↦ deriv (deriv v) s) volume δ a := by
    simpa only [one_mul] using
      intervalIntegrable_mul_deriv_deriv hδ0 hδa haT.le hv_c2 (continuousOn_const (c := (1 : ℝ)))
  have hftc : ∫ s in δ..a, deriv (deriv v) s = deriv v a - deriv v δ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_) hi_dd
    rw [uIcc_of_le hδa.le] at hs
    exact (hasDerivAt_deriv_of_mem_Ioo hv_c2
      ⟨lt_of_lt_of_le hδ0 hs.1, lt_of_le_of_lt hs.2 haT⟩).2
  have hrpow : IntervalIntegrable (fun s ↦ s ^ (ι - 2)) volume δ a :=
    (ContinuousOn.rpow_const (continuousOn_id' (Icc δ a)) fun s (hs : s ∈ Icc δ a) ↦
      Or.inl (lt_of_lt_of_le hδ0 hs.1).ne').intervalIntegrable_of_Icc hδa.le
  have hi_dom : IntervalIntegrable (fun s ↦ C * (1 + s ^ (ι - 2))) volume δ a :=
    (intervalIntegrable_const.add hrpow).const_mul C
  have hint_le : |∫ s in δ..a, deriv (deriv v) s| ≤
      ∫ s in δ..a, C * (1 + s ^ (ι - 2)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hδa.le).trans ?_
    exact intervalIntegral.integral_mono_on hδa.le hi_dd.norm hi_dom fun s hs ↦
      hv_dd s ⟨lt_of_lt_of_le hδ0 hs.1, hs.2.trans haT.le⟩
  have hint_eval : (∫ s in δ..a, C * (1 + s ^ (ι - 2))) =
      C * (a - δ + (a ^ (ι - 1) - δ ^ (ι - 1)) / (ι - 1)) := by
    have h0_not_mem : (0 : ℝ) ∉ uIcc δ a := by
      rw [uIcc_of_le hδa.le]
      intro h0
      linarith [h0.1]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const hrpow,
      intervalIntegral.integral_const, smul_eq_mul, mul_one,
      integral_rpow (Or.inr ⟨by linarith, h0_not_mem⟩)]
    ring_nf
  have hpow_le : C * ((a ^ (ι - 1) - δ ^ (ι - 1)) / (ι - 1)) ≤
      C / (1 - ι) * δ ^ (ι - 1) := by
    have h1ι : 0 < 1 - ι := sub_pos.mpr hι1
    have ha_pow : 0 ≤ a ^ (ι - 1) := Real.rpow_nonneg ha0.le (ι - 1)
    have hrew : (a ^ (ι - 1) - δ ^ (ι - 1)) / (ι - 1) =
        (δ ^ (ι - 1) - a ^ (ι - 1)) / (1 - ι) := by
      have hne1 : ι - 1 ≠ 0 := by linarith
      have hne2 : 1 - ι ≠ 0 := by linarith
      field_simp
      ring
    rw [hrew]
    calc C * ((δ ^ (ι - 1) - a ^ (ι - 1)) / (1 - ι))
        ≤ C * (δ ^ (ι - 1) / (1 - ι)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          exact div_le_div_of_nonneg_right (by linarith) h1ι.le
      _ = C / (1 - ι) * δ ^ (ι - 1) := by ring
  have hderiv_le : |deriv v δ| ≤ |deriv v a| + C * a + C / (1 - ι) * δ ^ (ι - 1) := by
    have htri : |deriv v δ| ≤ |deriv v a| + |deriv v a - deriv v δ| := by
      have := abs_add_le (deriv v a) (deriv v δ - deriv v a)
      rw [add_sub_cancel, abs_sub_comm] at this
      exact this
    rw [← hftc] at htri
    rw [hint_eval, mul_add] at hint_le
    have hca : C * (a - δ) ≤ C * a := mul_le_mul_of_nonneg_left (by linarith) hC
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hδ0]
  calc δ * |deriv v δ|
      ≤ δ * (|deriv v a| + C * a + C / (1 - ι) * δ ^ (ι - 1)) :=
        mul_le_mul_of_nonneg_left hderiv_le hδ0.le
    _ = (|deriv v a| + C * a) * δ + C / (1 - ι) * (δ ^ (ι - 1) * δ ^ (1 : ℝ)) := by
        rw [Real.rpow_one]
        ring
    _ = B δ := by
        dsimp [B]
        rw [← Real.rpow_add hδ0, show ι - 1 + 1 = ι by ring]

private lemma integrableOn_mul_iteratedDeriv_Ioo_aux {T ι C b : ℝ} (hι0 : 0 < ι) (hb0 : 0 < b)
    (hbT : b ≤ T) {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T))
    (hv_dd : ∀ s ∈ Ioc 0 T, |deriv (deriv v) s| ≤ C * (1 + s ^ (ι - 2))) :
    IntegrableOn (fun s ↦ s * deriv (deriv v) s) (Ioo 0 b) := by
  have hi1 : IntegrableOn (fun s : ℝ ↦ C * s) (Ioo 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb0.le).mp
      ((continuous_const.mul continuous_id).intervalIntegrable 0 b)
  have hi2 : IntegrableOn (fun s : ℝ ↦ C * s ^ (ι - 1)) (Ioo 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb0.le).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C)
  have hcd_open : ContDiffOn ℝ 2 v (Ioo 0 T) := hv_c2.mono Ioo_subset_Ioc_self
  have hud_open : UniqueDiffOn ℝ (Ioo (0 : ℝ) T) := isOpen_Ioo.uniqueDiffOn
  have hv2_cont : ContinuousOn (deriv (deriv v)) (Ioo 0 b) := by
    have hit_cont : ContinuousOn (iteratedDerivWithin 2 v (Ioo 0 T)) (Ioo 0 T) :=
      hcd_open.continuousOn_iteratedDerivWithin le_rfl hud_open
    refine (hit_cont.mono (Ioo_subset_Ioo_right hbT)).congr fun s hs ↦ ?_
    have hsT : s ∈ Ioo (0 : ℝ) T := ⟨hs.1, lt_of_lt_of_le hs.2 hbT⟩
    have heq := iteratedDerivWithin_eq_iteratedDeriv hud_open
      (contDiffAt_two_of_mem_Ioo hv_c2 hsT) hsT
    rw [heq, iteratedDeriv_succ, iteratedDeriv_one]
  have hmeas : AEStronglyMeasurable (fun s ↦ s * deriv (deriv v) s)
      (volume.restrict (Ioo 0 b)) :=
    (continuousOn_id.mul hv2_cont).aestronglyMeasurable measurableSet_Ioo
  refine (hi1.add hi2).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs.1]
  calc s * |deriv (deriv v) s|
      ≤ s * (C * (1 + s ^ (ι - 2))) :=
        mul_le_mul_of_nonneg_left (hv_dd s ⟨hs.1, hs.2.le.trans hbT⟩) hs.1.le
    _ = C * s + C * (s ^ (1 : ℝ) * s ^ (ι - 2)) := by
        rw [Real.rpow_one]
        ring
    _ = C * s + C * s ^ (ι - 1) := by
        rw [← Real.rpow_add hs.1, show 1 + (ι - 2) = ι - 1 by ring]

/-- Lebesgue integrability of $s \mapsto s v''(s)$ on the initial subinterval $(0, t_1)$ for a
strictly increasing grid with $t_0 = 0$ and $t_1 \le T$ when $|v''(s)| \le C(1 + s^{\iota - 2})$
($\iota > 0$). -/
theorem integrableOn_mul_iteratedDeriv_Ioo {T ι C : ℝ} (hι0 : 0 < ι)
    {t : ℕ → ℝ} (ht : StrictMono t) (ht0 : t 0 = 0) (ht1 : t 1 ≤ T)
    {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T))
    (hv_dd : ∀ s ∈ Ioc 0 T, |deriv (deriv v) s| ≤ C * (1 + s ^ (ι - 2))) :
    IntegrableOn (fun s ↦ s * deriv (deriv v) s) (Ioo 0 (t 1)) :=
  integrableOn_mul_iteratedDeriv_Ioo_aux hι0 (by simpa [ht0] using ht zero_lt_one) ht1 hv_c2 hv_dd

private lemma sub_sub_mul_deriv_eq_neg_integral_Ioo_aux {T ι C b : ℝ} (hι0 : 0 < ι) (hι1 : ι < 1)
    (hb0 : 0 < b) (hbT : b < T) {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T))
    (hv_dd : ∀ s ∈ Ioc 0 T, |deriv (deriv v) s| ≤ C * (1 + s ^ (ι - 2))) :
    v b - v 0 - b * deriv v b = -∫ s in Ioo 0 b, s * deriv (deriv v) s := by
  have hT : 0 < T := lt_trans hb0 hbT
  let H : ℝ → ℝ := fun s ↦ s * deriv v s - v s
  have hH_deriv : ∀ s ∈ Ioo 0 b, HasDerivAt H (s * deriv (deriv v) s) s := by
    intro s hs
    obtain ⟨hd1, hd2⟩ := hasDerivAt_deriv_of_mem_Ioo hv_c2 ⟨hs.1, lt_trans hs.2 hbT⟩
    convert ((hasDerivAt_id' s).mul hd2).sub hd1 using 1
    ring
  have hint_Ioo : IntegrableOn (fun s ↦ s * deriv (deriv v) s) (Ioo 0 b) :=
    integrableOn_mul_iteratedDeriv_Ioo_aux hι0 hb0 hbT.le hv_c2 hv_dd
  have hint : IntervalIntegrable (fun s ↦ s * deriv (deriv v) s) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb0.le).mpr hint_Ioo
  have ha : Tendsto H (𝓝[>] 0) (𝓝 (-v 0)) := by
    have hv0 : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := by
      have hc0 : ContinuousWithinAt v (Icc 0 T) 0 := hv_cont 0 ⟨le_rfl, hT.le⟩
      refine hc0.tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
      filter_upwards [Ioo_mem_nhdsGT hT] with s hs using ⟨hs.1.le, hs.2.le⟩
    simpa [H] using (tendsto_mul_deriv_zero_right hT hι0 hι1 hv_c2 hv_dd).sub hv0
  have hb : Tendsto H (𝓝[<] b) (𝓝 (b * deriv v b - v b)) := by
    obtain ⟨hd1, hd2⟩ := hasDerivAt_deriv_of_mem_Ioo hv_c2 ⟨hb0, hbT⟩
    have hcont_b : ContinuousAt H b := (continuousAt_id.mul hd2.continuousAt).sub hd1.continuousAt
    exact hcont_b.tendsto.mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb0 hH_deriv hint ha hb
  rw [intervalIntegral.integral_of_le hb0.le, integral_Ioc_eq_integral_Ioo] at hftc
  linarith

/-- Improper integration-by-parts Taylor identity on $(0, t_1]$ at the weakly singular initial
point $t_0 = 0$: $v(t_1) - v(0) - t_1 v'(t_1) = -\int_0^{t_1} s v''(s)\,\mathrm{d}s$. -/
theorem sub_sub_mul_deriv_eq_neg_integral_Ioo {T ι C : ℝ} (hι0 : 0 < ι) (hι1 : ι < 1)
    {t : ℕ → ℝ} (ht : StrictMono t) (ht0 : t 0 = 0) (ht2 : t 2 ≤ T)
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T))
    (hv_dd : ∀ s ∈ Ioc 0 T, |deriv (deriv v) s| ≤ C * (1 + s ^ (ι - 2))) :
    v (t 1) - v 0 - t 1 * deriv v (t 1) = -∫ s in Ioo 0 (t 1), s * deriv (deriv v) s :=
  sub_sub_mul_deriv_eq_neg_integral_Ioo_aux hι0 hι1 (by simpa [ht0] using ht zero_lt_one)
    (lt_of_lt_of_le (ht one_lt_two) ht2) hv_cont hv_c2 hv_dd

/-- Integral Taylor representation of the linear extrapolation error $\mathcal{R}^2[v]$ at step
$n = 2$ with weakly singular initial point $t_0 = 0$:
$\mathcal{R}^2[v] = \int_{t_1}^{t_2} (t_2 - s) v''(s)\,\mathrm{d}s
+ r_2 \int_0^{t_1} s v''(s)\,\mathrm{d}s$. -/
theorem extrapError_two_eq_integral {T ι C : ℝ} (hι0 : 0 < ι) (hι1 : ι < 1)
    {t : ℕ → ℝ} (ht : StrictMono t) (ht0 : t 0 = 0) (ht2 : t 2 ≤ T)
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T))
    (hv_dd : ∀ s ∈ Ioc 0 T, |deriv (deriv v) s| ≤ C * (1 + s ^ (ι - 2))) :
    extrapError t v 2 =
      (∫ s in t 1..t 2, (t 2 - s) * deriv (deriv v) s) +
        gridRatio t 2 * (∫ s in Ioo 0 (t 1), s * deriv (deriv v) s) := by
  have ht1_pos : 0 < t 1 := by simpa [ht0] using ht zero_lt_one
  have ht12 : t 1 < t 2 := ht one_lt_two
  have hright := taylor_right_subinterval ht1_pos ht12 ht2 hv_c2
  have hleft := sub_sub_mul_deriv_eq_neg_integral_Ioo hι0 hι1 ht ht0 ht2 hv_cont hv_c2 hv_dd
  have hstep := gridStep_eq_mul_gridRatio ht (le_rfl : 2 ≤ 2)
  rw [gridStep_def, gridStep_def, show (2 - 1 : ℕ) = 1 by rfl,
    show (1 - 1 : ℕ) = 0 by rfl, ht0, sub_zero] at hstep
  rw [extrapError_def, linearExtrap_def, show (2 - 1 : ℕ) = 1 by rfl,
    show (2 - 2 : ℕ) = 0 by rfl, ht0, hright]
  linear_combination -gridRatio t 2 * hleft + deriv v (t 1) * hstep

/-! ### 3. Nonuniform Grid Extrapolation Error Estimate -/

private lemma rpow_anti_of_nonpos {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [show z = -(-z) by ring, Real.rpow_neg hy.le, Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow hx.le hxy (neg_nonneg.mpr hz))

private lemma deriv_deriv_le_rpow {T ι C : ℝ} (hι1 : ι < 1) {v : ℝ → ℝ}
    (hv_dd : ∀ s ∈ Ioc 0 T, |deriv (deriv v) s| ≤ C * (1 + s ^ (ι - 2)))
    (hC : 0 ≤ C) {s : ℝ} (hs : s ∈ Ioc 0 T) :
    |deriv (deriv v) s| ≤ C * (T ^ (2 - ι) + 1) * s ^ (ι - 2) := by
  have hs0 : 0 < s := hs.1
  have hsT : s ≤ T := hs.2
  have h1 : s ^ (2 - ι) ≤ T ^ (2 - ι) := Real.rpow_le_rpow hs0.le hsT (by linarith)
  have hmul : 1 ≤ T ^ (2 - ι) * s ^ (ι - 2) := by
    calc (1 : ℝ) = s ^ (0 : ℝ) := (Real.rpow_zero s).symm
      _ = s ^ ((2 - ι) + (ι - 2)) := by ring_nf
      _ = s ^ (2 - ι) * s ^ (ι - 2) := Real.rpow_add hs0 (2 - ι) (ι - 2)
      _ ≤ T ^ (2 - ι) * s ^ (ι - 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hs0.le _)
  calc |deriv (deriv v) s|
      ≤ C * (1 + s ^ (ι - 2)) := hv_dd s hs
    _ ≤ C * (T ^ (2 - ι) * s ^ (ι - 2) + s ^ (ι - 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
    _ = C * (T ^ (2 - ι) + 1) * s ^ (ι - 2) := by ring

private lemma abs_integral_right_weight_le {a b T ι C : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ≤ T) (hι1 : ι < 1) (hC : 0 ≤ C) {v : ℝ → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T))
    (hv_dd : ∀ s ∈ Ioc 0 T, |deriv (deriv v) s| ≤ C * (1 + s ^ (ι - 2))) :
    |∫ s in a..b, (b - s) * deriv (deriv v) s| ≤
      C * (T ^ (2 - ι) + 1) * (a ^ (ι - 2) * (b - a) ^ 2) := by
  have hT : 0 < T := lt_of_lt_of_le (lt_trans ha hab) hb
  set C' : ℝ := C * (T ^ (2 - ι) + 1)
  have hC' : 0 ≤ C' := mul_nonneg hC (by positivity)
  have hint : IntervalIntegrable (fun s ↦ |(b - s) * deriv (deriv v) s|) volume a b :=
    (intervalIntegrable_mul_deriv_deriv ha hab hb hv_c2
      (continuousOn_const.sub continuousOn_id)).norm
  refine (intervalIntegral.abs_integral_le_integral_abs hab.le).trans ?_
  calc (∫ s in a..b, |(b - s) * deriv (deriv v) s|)
      ≤ ∫ _ in a..b, C' * a ^ (ι - 2) * (b - a) := by
        refine intervalIntegral.integral_mono_on hab.le hint intervalIntegrable_const fun s hs ↦ ?_
        have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
        have hbs : 0 ≤ b - s := sub_nonneg.mpr hs.2
        have hbs_le : b - s ≤ b - a := sub_le_sub_left hs.1 b
        have hrpow : s ^ (ι - 2) ≤ a ^ (ι - 2) :=
          rpow_anti_of_nonpos ha hs.1 (by linarith)
        rw [abs_mul, abs_of_nonneg hbs]
        calc (b - s) * |deriv (deriv v) s|
            ≤ (b - s) * (C' * s ^ (ι - 2)) :=
              mul_le_mul_of_nonneg_left (deriv_deriv_le_rpow hι1 hv_dd hC ⟨hs0, hs.2.trans hb⟩) hbs
          _ ≤ (b - a) * (C' * a ^ (ι - 2)) :=
              mul_le_mul hbs_le (mul_le_mul_of_nonneg_left hrpow hC')
                (mul_nonneg hC' (Real.rpow_nonneg hs0.le _)) (sub_nonneg.mpr hab.le)
          _ = C' * a ^ (ι - 2) * (b - a) := by ring
    _ = C' * (a ^ (ι - 2) * (b - a) ^ 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

private lemma abs_integral_left_weight_le {c a T ι C : ℝ} (hc : 0 < c) (hca : c < a)
    (ha : a ≤ T) (hι1 : ι < 1) (hC : 0 ≤ C) {v : ℝ → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T))
    (hv_dd : ∀ s ∈ Ioc 0 T, |deriv (deriv v) s| ≤ C * (1 + s ^ (ι - 2))) :
    |∫ s in c..a, (s - c) * deriv (deriv v) s| ≤
      C * (T ^ (2 - ι) + 1) * (c ^ (ι - 2) * (a - c) ^ 2) := by
  have hT : 0 < T := lt_of_lt_of_le (lt_trans hc hca) ha
  set C' : ℝ := C * (T ^ (2 - ι) + 1)
  have hC' : 0 ≤ C' := mul_nonneg hC (by positivity)
  have hint : IntervalIntegrable (fun s ↦ |(s - c) * deriv (deriv v) s|) volume c a :=
    (intervalIntegrable_mul_deriv_deriv hc hca ha hv_c2
      (continuousOn_id.sub continuousOn_const)).norm
  refine (intervalIntegral.abs_integral_le_integral_abs hca.le).trans ?_
  calc (∫ s in c..a, |(s - c) * deriv (deriv v) s|)
      ≤ ∫ _ in c..a, C' * c ^ (ι - 2) * (a - c) := by
        refine intervalIntegral.integral_mono_on hca.le hint intervalIntegrable_const fun s hs ↦ ?_
        have hs0 : 0 < s := lt_of_lt_of_le hc hs.1
        have hsc : 0 ≤ s - c := sub_nonneg.mpr hs.1
        have hsc_le : s - c ≤ a - c := sub_le_sub_right hs.2 c
        have hrpow : s ^ (ι - 2) ≤ c ^ (ι - 2) :=
          rpow_anti_of_nonpos hc hs.1 (by linarith)
        rw [abs_mul, abs_of_nonneg hsc]
        calc (s - c) * |deriv (deriv v) s|
            ≤ (s - c) * (C' * s ^ (ι - 2)) :=
              mul_le_mul_of_nonneg_left (deriv_deriv_le_rpow hι1 hv_dd hC ⟨hs0, hs.2.trans ha⟩) hsc
          _ ≤ (a - c) * (C' * c ^ (ι - 2)) :=
              mul_le_mul hsc_le (mul_le_mul_of_nonneg_left hrpow hC')
                (mul_nonneg hC' (Real.rpow_nonneg hs0.le _)) (sub_nonneg.mpr hca.le)
          _ = C' * c ^ (ι - 2) * (a - c) := by ring
    _ = C' * (c ^ (ι - 2) * (a - c) ^ 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

private lemma abs_integral_Ioo_singular_le {b T ι C : ℝ} (hι0 : 0 < ι) (hι1 : ι < 1)
    (hb0 : 0 < b) (hbT : b ≤ T) (hC : 0 ≤ C) {v : ℝ → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T))
    (hv_dd : ∀ s ∈ Ioc 0 T, |deriv (deriv v) s| ≤ C * (1 + s ^ (ι - 2))) :
    |∫ s in Ioo 0 b, s * deriv (deriv v) s| ≤ C * (T ^ (2 - ι) + 1) * (b ^ ι / ι) := by
  set C' : ℝ := C * (T ^ (2 - ι) + 1)
  have hint_f : IntegrableOn (fun s ↦ |s * deriv (deriv v) s|) (Ioo 0 b) :=
    (integrableOn_mul_iteratedDeriv_Ioo_aux hι0 hb0 hbT hv_c2 hv_dd).norm
  have hint_g : IntegrableOn (fun s ↦ C' * s ^ (ι - 1)) (Ioo 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb0.le).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C')
  have hle1 : |∫ s in Ioo 0 b, s * deriv (deriv v) s| ≤
      ∫ s in Ioo 0 b, |s * deriv (deriv v) s| := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (f := fun s ↦ s * deriv (deriv v) s)
        (μ := volume.restrict (Ioo 0 b))
  have hle2 : (∫ s in Ioo 0 b, |s * deriv (deriv v) s|) ≤ ∫ s in Ioo 0 b, C' * s ^ (ι - 1) := by
    refine setIntegral_mono_ae_restrict hint_f hint_g ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [abs_mul, abs_of_pos hs.1]
    calc s * |deriv (deriv v) s|
        ≤ s * (C' * s ^ (ι - 2)) :=
          mul_le_mul_of_nonneg_left (deriv_deriv_le_rpow hι1 hv_dd hC ⟨hs.1, hs.2.le.trans hbT⟩)
            hs.1.le
      _ = C' * (s ^ (1 : ℝ) * s ^ (ι - 2)) := by
          rw [Real.rpow_one]
          ring
      _ = C' * s ^ (ι - 1) := by
          rw [← Real.rpow_add hs.1, show 1 + (ι - 2) = ι - 1 by ring]
  have heval : (∫ s in Ioo 0 b, C' * s ^ (ι - 1)) = C' * (b ^ ι / ι) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb0.le,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      show ι - 1 + 1 = ι by ring, Real.zero_rpow hι0.ne', sub_zero]
  exact (hle1.trans hle2).trans_eq heval

private lemma extrapError_nonuniform_two_le {T ι C : ℝ} (hT : 0 < T) (hι0 : 0 < ι) (hι1 : ι < 1)
    (hC : 0 ≤ C) {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T))
    (hv_dd : ∀ s ∈ Ioc 0 T, |deriv (deriv v) s| ≤ C * (1 + s ^ (ι - 2)))
    {t : ℕ → ℝ} (ht : StrictMono t) (ht0 : t 0 = 0) (ht2_T : t 2 ≤ T) :
    |extrapError t v 2| ≤
      C * (T ^ (2 - ι) + 1) * (1 + 1 / ι) *
        ((gridStep t 1 + gridStep t 2) ^ ι / ι + t 1 ^ (ι - 2) * gridStep t 2 ^ 2) := by
  set C' : ℝ := C * (T ^ (2 - ι) + 1)
  have hC' : 0 ≤ C' := mul_nonneg hC (by positivity)
  have hC'_le : C' ≤ C' * (1 + 1 / ι) := by
    linarith [mul_nonneg hC' (show 0 ≤ 1 / ι by positivity)]
  have ht1_pos : 0 < t 1 := by simpa [ht0] using ht zero_lt_one
  have ht12 : t 1 < t 2 := ht one_lt_two
  have hτ1_eq : gridStep t 1 = t 1 := by simp [gridStep_def, ht0]
  have hτ1_pos : 0 < gridStep t 1 := hτ1_eq ▸ ht1_pos
  have hτ2_pos : 0 < gridStep t 2 := gridStep_pos ht (by omega)
  have hr2_pos : 0 < gridRatio t 2 := gridRatio_pos ht le_rfl
  rw [extrapError_two_eq_integral hι0 hι1 ht ht0 ht2_T hv_cont hv_c2 hv_dd]
  have hI1 := abs_integral_right_weight_le ht1_pos ht12 ht2_T hι1 hC hv_c2 hv_dd
  have hI2 := abs_integral_Ioo_singular_le hι0 hι1 ht1_pos (ht12.le.trans ht2_T) hC hv_c2 hv_dd
  rw [← gridStep_def t 2] at hI1
  have hsing_prod : gridRatio t 2 * (C' * (t 1 ^ ι / ι)) =
      C' / ι * (gridStep t 2 * t 1 ^ (ι - 1)) := by
    rw [gridRatio_def, show (2 - 1 : ℕ) = 1 by rfl, hτ1_eq]
    calc gridStep t 2 / t 1 * (C' * (t 1 ^ ι / ι))
        = C' / ι * (gridStep t 2 * (t 1 ^ ι / t 1)) := by ring
      _ = C' / ι * (gridStep t 2 * t 1 ^ (ι - 1)) := by rw [← Real.rpow_sub_one ht1_pos.ne']
  have hsing_cases : C' / ι * (gridStep t 2 * t 1 ^ (ι - 1)) ≤
      C' * ((gridStep t 1 + gridStep t 2) ^ ι / ι) +
        C' * (1 / ι) * (t 1 ^ (ι - 2) * gridStep t 2 ^ 2) := by
    rcases le_or_gt (gridStep t 2) (t 1) with hle | hgt
    · have h1 : gridStep t 2 * t 1 ^ (ι - 1) ≤ (gridStep t 1 + gridStep t 2) ^ ι := by
        calc gridStep t 2 * t 1 ^ (ι - 1)
            ≤ t 1 * t 1 ^ (ι - 1) :=
              mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht1_pos.le _)
          _ = t 1 ^ (1 : ℝ) * t 1 ^ (ι - 1) := by rw [Real.rpow_one]
          _ = t 1 ^ ι := by rw [← Real.rpow_add ht1_pos, show 1 + (ι - 1) = ι by ring]
          _ ≤ (gridStep t 1 + gridStep t 2) ^ ι :=
              Real.rpow_le_rpow ht1_pos.le (by linarith) hι0.le
      have hterm2_nn : 0 ≤ C' * (1 / ι) * (t 1 ^ (ι - 2) * gridStep t 2 ^ 2) :=
        mul_nonneg (mul_nonneg hC' (by positivity))
          (mul_nonneg (Real.rpow_nonneg ht1_pos.le _) (sq_nonneg _))
      have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hC' hι0.le)
      linarith [show C' / ι * (gridStep t 1 + gridStep t 2) ^ ι =
        C' * ((gridStep t 1 + gridStep t 2) ^ ι / ι) by ring]
    · have h2 : gridStep t 2 * t 1 ^ (ι - 1) ≤ t 1 ^ (ι - 2) * gridStep t 2 ^ 2 := by
        have hpow : t 1 ^ (ι - 1) = t 1 ^ (ι - 2) * t 1 := by
          rw [← Real.rpow_add_one ht1_pos.ne', show ι - 2 + 1 = ι - 1 by ring]
        rw [hpow]
        calc gridStep t 2 * (t 1 ^ (ι - 2) * t 1)
            = t 1 ^ (ι - 2) * (t 1 * gridStep t 2) := by ring
          _ ≤ t 1 ^ (ι - 2) * gridStep t 2 ^ 2 :=
              mul_le_mul_of_nonneg_left (by nlinarith) (Real.rpow_nonneg ht1_pos.le _)
      have hterm1_nn : 0 ≤ C' * ((gridStep t 1 + gridStep t 2) ^ ι / ι) :=
        mul_nonneg hC' (div_nonneg (Real.rpow_nonneg (by positivity) _) hι0.le)
      have hmul := mul_le_mul_of_nonneg_left h2 (div_nonneg hC' hι0.le)
      linarith [show C' / ι * (t 1 ^ (ι - 2) * gridStep t 2 ^ 2) =
        C' * (1 / ι) * (t 1 ^ (ι - 2) * gridStep t 2 ^ 2) by ring]
  have htri := abs_add_le (∫ s in t 1..t 2, (t 2 - s) * deriv (deriv v) s)
    (gridRatio t 2 * ∫ s in Ioo 0 (t 1), s * deriv (deriv v) s)
  rw [abs_mul, abs_of_pos hr2_pos] at htri
  have hr2_le := mul_le_mul_of_nonneg_left hI2 hr2_pos.le
  rw [hsing_prod] at hr2_le
  have hterm1_scale : C' * ((gridStep t 1 + gridStep t 2) ^ ι / ι) ≤
      C' * (1 + 1 / ι) * ((gridStep t 1 + gridStep t 2) ^ ι / ι) :=
    mul_le_mul_of_nonneg_right hC'_le
      (div_nonneg (Real.rpow_nonneg (by positivity) _) hι0.le)
  linarith

private lemma extrapError_nonuniform_three_le {T ι C : ℝ} (hT : 0 < T) (hι0 : 0 < ι) (hι1 : ι < 1)
    (hC : 0 ≤ C) {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T))
    (hv_dd : ∀ s ∈ Ioc 0 T, |deriv (deriv v) s| ≤ C * (1 + s ^ (ι - 2)))
    {t : ℕ → ℝ} (ht : StrictMono t) (ht0 : t 0 = 0) {n : ℕ} (hn3 : 3 ≤ n) (ht_le : t n ≤ T) :
    |extrapError t v n| ≤
      C * (T ^ (2 - ι) + 1) * (1 + 1 / ι) *
        (t (n - 2) ^ (ι - 2) * (gridStep t (n - 1) + gridStep t n) ^ 2 +
          t (n - 1) ^ (ι - 2) * gridStep t n ^ 2) := by
  set C' : ℝ := C * (T ^ (2 - ι) + 1)
  have hC' : 0 ≤ C' := mul_nonneg hC (by positivity)
  have hC'_le : C' ≤ C' * (1 + 1 / ι) := by
    linarith [mul_nonneg hC' (show 0 ≤ 1 / ι by positivity)]
  have ht_pos : 0 < t (n - 2) := by
    have : t 0 < t (n - 2) := ht (by omega)
    linarith
  have hc_lt_a : t (n - 2) < t (n - 1) := ht (by omega)
  have ha_lt_b : t (n - 1) < t n := ht (by omega)
  have ha_pos : 0 < t (n - 1) := lt_trans ht_pos hc_lt_a
  have hr_pos : 0 < gridRatio t n := gridRatio_pos ht (by omega)
  have hτ1_pos : 0 < gridStep t (n - 1) := gridStep_pos ht (by omega)
  have hτ2_pos : 0 < gridStep t n := gridStep_pos ht (by omega)
  rw [extrapError_eq_split_integral ht hn3 ht_pos ht_le hv_c2]
  have hI_right := abs_integral_right_weight_le ha_pos ha_lt_b ht_le hι1 hC hv_c2 hv_dd
  have hI_left := abs_integral_left_weight_le ht_pos hc_lt_a (ha_lt_b.le.trans ht_le)
    hι1 hC hv_c2 hv_dd
  rw [← gridStep_def t n] at hI_right
  have hstep_nm1 : t (n - 1) - t (n - 2) = gridStep t (n - 1) := by
    rw [gridStep_def, show n - 1 - 1 = n - 2 by omega]
  rw [hstep_nm1] at hI_left
  have hprod_left : gridRatio t n * (C' * (t (n - 2) ^ (ι - 2) * gridStep t (n - 1) ^ 2)) ≤
      C' * (t (n - 2) ^ (ι - 2) * (gridStep t (n - 1) + gridStep t n) ^ 2) := by
    have hstep := gridStep_eq_mul_gridRatio ht (show 2 ≤ n by omega)
    have hrew : gridRatio t n * gridStep t (n - 1) ^ 2 =
        gridStep t n * gridStep t (n - 1) := by
      calc gridRatio t n * gridStep t (n - 1) ^ 2
          = (gridRatio t n * gridStep t (n - 1)) * gridStep t (n - 1) := by ring
        _ = gridStep t n * gridStep t (n - 1) := by rw [← hstep]
    calc gridRatio t n * (C' * (t (n - 2) ^ (ι - 2) * gridStep t (n - 1) ^ 2))
        = C' * t (n - 2) ^ (ι - 2) * (gridStep t n * gridStep t (n - 1)) := by
          rw [← hrew]; ring
      _ ≤ C' * t (n - 2) ^ (ι - 2) * (gridStep t (n - 1) + gridStep t n) ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith)
            (mul_nonneg hC' (Real.rpow_nonneg ht_pos.le _))
      _ = C' * (t (n - 2) ^ (ι - 2) * (gridStep t (n - 1) + gridStep t n) ^ 2) := by ring
  have htri := abs_add_le (∫ s in t (n - 1)..t n, (t n - s) * deriv (deriv v) s)
    (gridRatio t n * ∫ s in t (n - 2)..t (n - 1), (s - t (n - 2)) * deriv (deriv v) s)
  rw [abs_mul, abs_of_pos hr_pos] at htri
  have hr_le := (mul_le_mul_of_nonneg_left hI_left hr_pos.le).trans hprod_left
  have hbr_nn : 0 ≤ t (n - 2) ^ (ι - 2) * (gridStep t (n - 1) + gridStep t n) ^ 2 +
      t (n - 1) ^ (ι - 2) * gridStep t n ^ 2 :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (sq_nonneg _))
      (mul_nonneg (Real.rpow_nonneg ha_pos.le _) (sq_nonneg _))
  have hscale := mul_le_mul_of_nonneg_right hC'_le hbr_nn
  linarith

/-- Nonuniform temporal grid estimate for the linear extrapolation error $\mathcal{R}^n[v]$ under
weak initial singularity $|v''(s)| \le C(1 + s^{\iota - 2})$ ($0 < \iota < 1$): there exists
$C_v \ge 0$ depending only on $C, T, \iota$ (uniform in $N \ge 2$ and the strictly increasing grid
$t$ with $t_0 = 0$, $t_N = T$) such that
$|\mathcal{R}^2[v]| \le C_v ((\tau_1 + \tau_2)^\iota / \iota + t_1^{\iota - 2} \tau_2^2)$ and
$|\mathcal{R}^n[v]| \le C_v (t_{n-2}^{\iota - 2} (\tau_{n-1} + \tau_n)^2
+ t_{n-1}^{\iota - 2} \tau_n^2)$ for all $3 \le n \le N$. -/
theorem extrapError_nonuniform_bound {T ι C : ℝ} (hT : 0 < T) (hι0 : 0 < ι) (hι1 : ι < 1)
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T))
    (hv_dd : ∀ s ∈ Ioc 0 T, |deriv (deriv v) s| ≤ C * (1 + s ^ (ι - 2))) :
    ∃ C_v ≥ 0, ∀ (N : ℕ), 2 ≤ N → ∀ (t : ℕ → ℝ), StrictMono t → t 0 = 0 → t N = T →
      |extrapError t v 2| ≤
        C_v * ((gridStep t 1 + gridStep t 2) ^ ι / ι + t 1 ^ (ι - 2) * gridStep t 2 ^ 2) ∧
      ∀ n, 3 ≤ n → n ≤ N →
        |extrapError t v n| ≤
          C_v * (t (n - 2) ^ (ι - 2) * (gridStep t (n - 1) + gridStep t n) ^ 2 +
            t (n - 1) ^ (ι - 2) * gridStep t n ^ 2) := by
  have hC : 0 ≤ C := nonneg_of_deriv_deriv_bound hT hv_dd
  refine ⟨C * (T ^ (2 - ι) + 1) * (1 + 1 / ι),
    mul_nonneg (mul_nonneg hC (by positivity)) (by positivity), ?_⟩
  intro N hN t ht ht0 htN
  exact ⟨extrapError_nonuniform_two_le hT hι0 hι1 hC hv_cont hv_c2 hv_dd ht ht0
      (htN ▸ ht.monotone hN),
    fun n hn3 hnN ↦ extrapError_nonuniform_three_le hT hι0 hι1 hC hv_c2 hv_dd ht ht0 hn3
      (htN ▸ ht.monotone hnN)⟩

/-! ### 4. Graded-Mesh Step Bounds and Extrapolation Convergence Rate -/

private lemma rpow_sub_rpow_le_mul {a b γ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hγ : 1 ≤ γ) :
    b ^ γ - a ^ γ ≤ γ * b ^ (γ - 1) * (b - a) := by
  have hγ0 : 0 < γ := by linarith
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (γ - 1)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have heval : (∫ x in a..b, x ^ (γ - 1)) = (b ^ γ - a ^ γ) / γ := by
    rw [integral_rpow (Or.inl (by linarith)), show γ - 1 + 1 = γ by ring]
  have hmono : (∫ x in a..b, x ^ (γ - 1)) ≤ (b - a) * b ^ (γ - 1) := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun x hx ↦
      Real.rpow_le_rpow (ha.trans hx.1) hx.2 (sub_nonneg.mpr hγ)
  rw [heval, div_le_iff₀ hγ0] at hmono
  linarith

/-- Graded-mesh local step-size estimate: for $0 < T$, $\gamma \ge 1$, and $1 \le k \le N$,
$\tau_k \le \gamma T^{1 / \gamma} t_k^{1 - 1 / \gamma} N^{-1}$. -/
theorem gradedGrid_step_le {T γ : ℝ} (hT : 0 < T) (hγ : 1 ≤ γ) {N k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    gridStep (gradedGrid T N γ) k ≤
      γ * T ^ (1 / γ) * (gradedGrid T N γ k) ^ (1 - 1 / γ) * (N : ℝ)⁻¹ := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hk1.trans hkN))
  set a : ℝ := ((k - 1 : ℕ) : ℝ) / (N : ℝ)
  set b : ℝ := (k : ℝ) / (N : ℝ)
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hN_pos.le
  have hb_pos : 0 < b := div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk1)) hN_pos
  have hab : a ≤ b := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k 1)) hN_pos.le
  have hba : b - a = (N : ℝ)⁻¹ := by
    dsimp [a, b]
    rw [Nat.cast_sub hk1, Nat.cast_one]
    field_simp
    ring
  have hmvt := rpow_sub_rpow_le_mul ha hab hγ
  rw [hba] at hmvt
  rw [gridStep_def, gradedGrid_def, gradedGrid_def]
  change T * b ^ γ - T * a ^ γ ≤ γ * T ^ (1 / γ) * (T * b ^ γ) ^ (1 - 1 / γ) * (N : ℝ)⁻¹
  have hγ_ne : γ ≠ 0 := by linarith
  have hrhs : γ * T ^ (1 / γ) * (T * b ^ γ) ^ (1 - 1 / γ) * (N : ℝ)⁻¹ =
      T * (γ * b ^ (γ - 1) * (N : ℝ)⁻¹) := by
    rw [Real.mul_rpow hT.le (Real.rpow_nonneg hb_pos.le γ), ← Real.rpow_mul hb_pos.le,
      show γ * (1 - 1 / γ) = γ - 1 by field_simp]
    calc γ * T ^ (1 / γ) * (T ^ (1 - 1 / γ) * b ^ (γ - 1)) * (N : ℝ)⁻¹
        = (T ^ (1 / γ) * T ^ (1 - 1 / γ)) * (γ * b ^ (γ - 1) * (N : ℝ)⁻¹) := by ring
      _ = T ^ (1 : ℝ) * (γ * b ^ (γ - 1) * (N : ℝ)⁻¹) := by
          rw [← Real.rpow_add hT, show 1 / γ + (1 - 1 / γ) = 1 by ring]
      _ = T * (γ * b ^ (γ - 1) * (N : ℝ)⁻¹) := by rw [Real.rpow_one]
  rw [hrhs, ← mul_sub]
  exact mul_le_mul_of_nonneg_left hmvt hT.le

/-- Graded-mesh adjacent node ratio bound: for $0 \le T$, $0 \le \gamma$, and $2 \le k$,
$t_k \le 2^\gamma t_{k-1}$. -/
theorem gradedGrid_ratio_le {T γ : ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (N : ℕ) {k : ℕ}
    (hk : 2 ≤ k) :
    gradedGrid T N γ k ≤ 2 ^ γ * gradedGrid T N γ (k - 1) := by
  rw [gradedGrid_def, gradedGrid_def]
  have hk_le : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show k ≤ 2 * (k - 1) by omega)
  have hdiv_le : (k : ℝ) / (N : ℝ) ≤ 2 * (((k - 1 : ℕ) : ℝ) / (N : ℝ)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hk_le (Nat.cast_nonneg N)
  have hnn : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
  have hnn_km1 : 0 ≤ ((k - 1 : ℕ) : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N)
  have hrpow : ((k : ℝ) / (N : ℝ)) ^ γ ≤ 2 ^ γ * (((k - 1 : ℕ) : ℝ) / (N : ℝ)) ^ γ := by
    calc ((k : ℝ) / (N : ℝ)) ^ γ
        ≤ (2 * (((k - 1 : ℕ) : ℝ) / (N : ℝ))) ^ γ := Real.rpow_le_rpow hnn hdiv_le hγ
      _ = 2 ^ γ * (((k - 1 : ℕ) : ℝ) / (N : ℝ)) ^ γ := Real.mul_rpow zero_le_two hnn_km1
  calc T * ((k : ℝ) / (N : ℝ)) ^ γ
      ≤ T * (2 ^ γ * (((k - 1 : ℕ) : ℝ) / (N : ℝ)) ^ γ) :=
        mul_le_mul_of_nonneg_left hrpow hT
    _ = 2 ^ γ * (T * (((k - 1 : ℕ) : ℝ) / (N : ℝ)) ^ γ) := by ring

private lemma gradedGrid_weighted_step_sq_le {T ι γ : ℝ} (hT : 0 < T) (hι0 : 0 < ι)
    (hγ : 1 ≤ γ) {N ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓN : ℓ ≤ N) :
    (gradedGrid T N γ ℓ) ^ (ι - 2) * (gridStep (gradedGrid T N γ) ℓ) ^ 2 ≤
      (γ * T ^ (1 / γ)) ^ (min 2 (γ * ι)) * T ^ (ι - min 2 (γ * ι) / γ) *
        (N : ℝ) ^ (-min 2 (γ * ι)) := by
  set t := gradedGrid T N γ
  set ζ : ℝ := min 2 (γ * ι)
  have hγ0 : 0 < γ := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one (hℓ1.trans hℓN)
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hζ_pos : 0 < ζ := lt_min zero_lt_two (mul_pos hγ0 hι0)
  have hζ_le2 : ζ ≤ 2 := min_le_left 2 (γ * ι)
  have hζ_le_γι : ζ ≤ γ * ι := min_le_right 2 (γ * ι)
  have ht_pos : 0 < t ℓ := gradedGrid_pos hT hN0 γ (lt_of_lt_of_le zero_lt_one hℓ1)
  have ht_le_T : t ℓ ≤ T := gradedGrid_le_self hT.le hγ0.le hℓN
  have hτ_pos : 0 < gridStep t ℓ := gridStep_pos (gradedGrid_strictMono hT hN0 hγ0) hℓ1
  have hτ_le_t : gridStep t ℓ ≤ t ℓ := by
    rw [gridStep_def]
    linarith [gradedGrid_nonneg hT.le N γ (ℓ - 1)]
  have hτ_step : gridStep t ℓ ≤ (γ * T ^ (1 / γ)) * t ℓ ^ (1 - 1 / γ) * (N : ℝ)⁻¹ :=
    gradedGrid_step_le hT hγ hℓ1 hℓN
  have hC1_pos : 0 < γ * T ^ (1 / γ) := mul_pos hγ0 (Real.rpow_pos_of_pos hT _)
  have hτ_ζ : (gridStep t ℓ) ^ ζ ≤
      (γ * T ^ (1 / γ)) ^ ζ * t ℓ ^ (ζ - ζ / γ) * (N : ℝ) ^ (-ζ) := by
    calc (gridStep t ℓ) ^ ζ
        ≤ ((γ * T ^ (1 / γ)) * t ℓ ^ (1 - 1 / γ) * (N : ℝ)⁻¹) ^ ζ :=
          Real.rpow_le_rpow hτ_pos.le hτ_step hζ_pos.le
      _ = ((γ * T ^ (1 / γ)) * t ℓ ^ (1 - 1 / γ)) ^ ζ * ((N : ℝ)⁻¹) ^ ζ :=
          Real.mul_rpow (mul_nonneg hC1_pos.le (Real.rpow_nonneg ht_pos.le _))
            (inv_nonneg.mpr hN_pos.le)
      _ = (γ * T ^ (1 / γ)) ^ ζ * (t ℓ ^ (1 - 1 / γ)) ^ ζ * (N : ℝ) ^ (-ζ) := by
          rw [Real.mul_rpow hC1_pos.le (Real.rpow_nonneg ht_pos.le _),
            Real.inv_rpow hN_pos.le, Real.rpow_neg hN_pos.le]
      _ = (γ * T ^ (1 / γ)) ^ ζ * t ℓ ^ (ζ - ζ / γ) * (N : ℝ) ^ (-ζ) := by
          rw [← Real.rpow_mul ht_pos.le, show (1 - 1 / γ) * ζ = ζ - ζ / γ by ring]
  have hτ_rem : (gridStep t ℓ) ^ (2 - ζ) ≤ t ℓ ^ (2 - ζ) :=
    Real.rpow_le_rpow hτ_pos.le hτ_le_t (sub_nonneg.mpr hζ_le2)
  have hτ_sq : (gridStep t ℓ) ^ 2 = (gridStep t ℓ) ^ ζ * (gridStep t ℓ) ^ (2 - ζ) := by
    rw [← Real.rpow_add hτ_pos, show ζ + (2 - ζ) = (2 : ℝ) by ring, Real.rpow_two]
  have hexp_nn : 0 ≤ ι - ζ / γ := by
    have : ζ / γ ≤ ι := (div_le_iff₀ hγ0).mpr (by linarith)
    linarith
  have ht_pow_le : t ℓ ^ (ι - ζ / γ) ≤ T ^ (ι - ζ / γ) :=
    Real.rpow_le_rpow ht_pos.le ht_le_T hexp_nn
  calc t ℓ ^ (ι - 2) * (gridStep t ℓ) ^ 2
      = t ℓ ^ (ι - 2) * ((gridStep t ℓ) ^ ζ * (gridStep t ℓ) ^ (2 - ζ)) := by rw [hτ_sq]
    _ ≤ t ℓ ^ (ι - 2) *
          (((γ * T ^ (1 / γ)) ^ ζ * t ℓ ^ (ζ - ζ / γ) * (N : ℝ) ^ (-ζ)) * t ℓ ^ (2 - ζ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht_pos.le _)
        exact mul_le_mul hτ_ζ hτ_rem (Real.rpow_nonneg hτ_pos.le _) (by positivity)
    _ = (γ * T ^ (1 / γ)) ^ ζ *
          (t ℓ ^ (ι - 2) * t ℓ ^ (ζ - ζ / γ) * t ℓ ^ (2 - ζ)) * (N : ℝ) ^ (-ζ) := by ring
    _ = (γ * T ^ (1 / γ)) ^ ζ * t ℓ ^ (ι - ζ / γ) * (N : ℝ) ^ (-ζ) := by
        rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos,
          show ι - 2 + (ζ - ζ / γ) + (2 - ζ) = ι - ζ / γ by ring]
    _ ≤ (γ * T ^ (1 / γ)) ^ ζ * T ^ (ι - ζ / γ) * (N : ℝ) ^ (-ζ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)
        exact mul_le_mul_of_nonneg_left ht_pow_le (by positivity)

private lemma gradedGrid_inv_rpow_ratio {T ι γ : ℝ} (hT : 0 < T) (hι1 : ι < 1) (hγ : 0 ≤ γ)
    {N k : ℕ} (hN : 0 < N) (hk : 2 ≤ k) :
    (gradedGrid T N γ (k - 1)) ^ (ι - 2) ≤
      2 ^ (γ * (2 - ι)) * (gradedGrid T N γ k) ^ (ι - 2) := by
  have hk_pos : 0 < gradedGrid T N γ k := gradedGrid_pos hT hN γ (by omega)
  have hkm1_pos : 0 < gradedGrid T N γ (k - 1) := gradedGrid_pos hT hN γ (by omega)
  have hrat := gradedGrid_ratio_le hT.le hγ N hk
  have hrpow := rpow_anti_of_nonpos hk_pos hrat (by linarith : ι - 2 ≤ 0)
  rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two γ) hkm1_pos.le,
    ← Real.rpow_mul zero_le_two] at hrpow
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (γ * (2 - ι)) := Real.rpow_pos_of_pos zero_lt_two _
  have hmul := mul_le_mul_of_nonneg_left hrpow hpos.le
  have hcancel : 2 ^ (γ * (2 - ι)) * (2 ^ (γ * (ι - 2)) * (gradedGrid T N γ (k - 1)) ^ (ι - 2)) =
      (gradedGrid T N γ (k - 1)) ^ (ι - 2) := by
    rw [← mul_assoc, ← Real.rpow_add zero_lt_two,
      show γ * (2 - ι) + γ * (ι - 2) = 0 by ring, Real.rpow_zero, one_mul]
  rwa [hcancel] at hmul

private lemma gradedGrid_rhs_two_le {T ι γ : ℝ} (hT : 0 < T) (hι0 : 0 < ι) (hγ : 1 ≤ γ)
    {N : ℕ} (hN : 2 ≤ N) :
    let t := gradedGrid T N γ
    (gridStep t 1 + gridStep t 2) ^ ι / ι + t 1 ^ (ι - 2) * gridStep t 2 ^ 2 ≤
      (T ^ ι * 2 ^ (γ * ι) / ι + T ^ ι * 2 ^ (2 * γ)) * (N : ℝ) ^ (-min 2 (γ * ι)) := by
  intro t
  have hγ0 : 0 < γ := by linarith
  have hN0 : 0 < N := by omega
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have ht_mono : StrictMono t := gradedGrid_strictMono hT hN0 hγ0
  have ht0 : t 0 = 0 := gradedGrid_zero T N hγ0.ne'
  have ht1_eq : t 1 = T * (N : ℝ) ^ (-γ) := by
    change gradedGrid T N γ 1 = T * (N : ℝ) ^ (-γ)
    rw [gradedGrid_def, Nat.cast_one, one_div, Real.inv_rpow hN_pos.le, Real.rpow_neg hN_pos.le]
  have ht2_eq : t 2 = T * 2 ^ γ * (N : ℝ) ^ (-γ) := by
    change gradedGrid T N γ 2 = T * 2 ^ γ * (N : ℝ) ^ (-γ)
    rw [gradedGrid_def, Nat.cast_two, div_eq_mul_inv, Real.mul_rpow zero_le_two
      (inv_nonneg.mpr hN_pos.le), Real.inv_rpow hN_pos.le, Real.rpow_neg hN_pos.le]
    ring
  have hsum12 : gridStep t 1 + gridStep t 2 = t 2 := by
    rw [gridStep_def, gridStep_def, ht0]
    ring
  have hτ2_le : gridStep t 2 ≤ t 2 := by
    rw [gridStep_def]
    linarith [gradedGrid_nonneg hT.le N γ 1]
  have hτ2_pos : 0 < gridStep t 2 := gridStep_pos ht_mono (by omega)
  have hterm1 : (gridStep t 1 + gridStep t 2) ^ ι / ι =
      (T ^ ι * 2 ^ (γ * ι) / ι) * (N : ℝ) ^ (-(γ * ι)) := by
    rw [hsum12, ht2_eq,
      Real.mul_rpow (mul_nonneg hT.le (Real.rpow_nonneg zero_le_two _))
        (Real.rpow_nonneg hN_pos.le _),
      Real.mul_rpow hT.le (Real.rpow_nonneg zero_le_two _),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hN_pos.le,
      show -γ * ι = -(γ * ι) by ring]
    ring
  have hterm2 : t 1 ^ (ι - 2) * gridStep t 2 ^ 2 ≤
      (T ^ ι * 2 ^ (2 * γ)) * (N : ℝ) ^ (-(γ * ι)) := by
    have hsq : gridStep t 2 ^ 2 ≤ t 2 ^ 2 := pow_le_pow_left₀ hτ2_pos.le hτ2_le 2
    have ht1_pos : 0 < t 1 := gradedGrid_pos hT hN0 γ zero_lt_one
    calc t 1 ^ (ι - 2) * gridStep t 2 ^ 2
        ≤ t 1 ^ (ι - 2) * t 2 ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg ht1_pos.le _)
      _ = (T * (N : ℝ) ^ (-γ)) ^ (ι - 2) * (T * 2 ^ γ * (N : ℝ) ^ (-γ)) ^ 2 := by
          rw [ht1_eq, ht2_eq]
      _ = (T ^ (ι - 2) * ((N : ℝ) ^ (-γ)) ^ (ι - 2)) *
            (T ^ (2 : ℝ) * (2 ^ γ) ^ (2 : ℝ) * ((N : ℝ) ^ (-γ)) ^ (2 : ℝ)) := by
          rw [Real.mul_rpow hT.le (Real.rpow_nonneg hN_pos.le _),
            Real.rpow_two, Real.rpow_two, Real.rpow_two]
          ring
      _ = (T ^ (ι - 2) * T ^ (2 : ℝ)) * 2 ^ (2 * γ) *
            ((N : ℝ) ^ (-γ * (ι - 2)) * (N : ℝ) ^ (-γ * 2)) := by
          rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_mul hN_pos.le, show γ * 2 = 2 * γ by ring]
          ring
      _ = (T ^ ι * 2 ^ (2 * γ)) * (N : ℝ) ^ (-(γ * ι)) := by
          rw [← Real.rpow_add hT, ← Real.rpow_add hN_pos,
            show ι - 2 + 2 = ι by ring, show -γ * (ι - 2) + -γ * 2 = -(γ * ι) by ring]
  have hN_pow : (N : ℝ) ^ (-(γ * ι)) ≤ (N : ℝ) ^ (-min 2 (γ * ι)) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (neg_le_neg (min_le_right 2 (γ * ι)))
  have hK₂_nn : 0 ≤ T ^ ι * 2 ^ (γ * ι) / ι + T ^ ι * 2 ^ (2 * γ) := by positivity
  calc (gridStep t 1 + gridStep t 2) ^ ι / ι + t 1 ^ (ι - 2) * gridStep t 2 ^ 2
      ≤ (T ^ ι * 2 ^ (γ * ι) / ι + T ^ ι * 2 ^ (2 * γ)) * (N : ℝ) ^ (-(γ * ι)) := by
        rw [hterm1]
        linarith
    _ ≤ (T ^ ι * 2 ^ (γ * ι) / ι + T ^ ι * 2 ^ (2 * γ)) * (N : ℝ) ^ (-min 2 (γ * ι)) :=
        mul_le_mul_of_nonneg_left hN_pow hK₂_nn

private lemma gradedGrid_rhs_three_le {T ι γ : ℝ} (hT : 0 < T) (hι0 : 0 < ι) (hι1 : ι < 1)
    (hγ : 1 ≤ γ) {N n : ℕ} (hn3 : 3 ≤ n) (hnN : n ≤ N) :
    let t := gradedGrid T N γ
    let ζ := min 2 (γ * ι)
    let R := 2 ^ (γ * (2 - ι))
    t (n - 2) ^ (ι - 2) * (gridStep t (n - 1) + gridStep t n) ^ 2 +
        t (n - 1) ^ (ι - 2) * gridStep t n ^ 2 ≤
      (2 * R + 2 * R ^ 2 + R) * ((γ * T ^ (1 / γ)) ^ ζ * T ^ (ι - ζ / γ)) * (N : ℝ) ^ (-ζ) := by
  intro t ζ R
  set K₀ : ℝ := (γ * T ^ (1 / γ)) ^ ζ * T ^ (ι - ζ / γ)
  have hγ0 : 0 < γ := by linarith
  have hN0 : 0 < N := by omega
  have hR_nn : 0 ≤ R := by positivity
  have hw_nm1 : t (n - 1) ^ (ι - 2) * gridStep t (n - 1) ^ 2 ≤ K₀ * (N : ℝ) ^ (-ζ) :=
    gradedGrid_weighted_step_sq_le hT hι0 hγ (by omega) (by omega)
  have hw_n : t n ^ (ι - 2) * gridStep t n ^ 2 ≤ K₀ * (N : ℝ) ^ (-ζ) :=
    gradedGrid_weighted_step_sq_le hT hι0 hγ (by omega) hnN
  have hr_nm1 : t (n - 2) ^ (ι - 2) ≤ R * t (n - 1) ^ (ι - 2) := by
    simpa [t, R, show n - 1 - 1 = n - 2 by omega] using
      gradedGrid_inv_rpow_ratio hT hι1 hγ0.le hN0 (show 2 ≤ n - 1 by omega)
  have hr_n : t (n - 1) ^ (ι - 2) ≤ R * t n ^ (ι - 2) :=
    gradedGrid_inv_rpow_ratio hT hι1 hγ0.le hN0 (by omega)
  have hr_nm2_n : t (n - 2) ^ (ι - 2) ≤ R ^ 2 * t n ^ (ι - 2) := by
    calc t (n - 2) ^ (ι - 2)
        ≤ R * t (n - 1) ^ (ι - 2) := hr_nm1
      _ ≤ R * (R * t n ^ (ι - 2)) := mul_le_mul_of_nonneg_left hr_n hR_nn
      _ = R ^ 2 * t n ^ (ι - 2) := by ring
  have hsq_sum : (gridStep t (n - 1) + gridStep t n) ^ 2 ≤
      2 * gridStep t (n - 1) ^ 2 + 2 * gridStep t n ^ 2 := by
    nlinarith [sq_nonneg (gridStep t (n - 1) - gridStep t n)]
  have ht_nm2_pos : 0 < t (n - 2) := gradedGrid_pos hT hN0 γ (by omega)
  have hp1 : t (n - 2) ^ (ι - 2) * gridStep t (n - 1) ^ 2 ≤ R * (K₀ * (N : ℝ) ^ (-ζ)) := by
    calc t (n - 2) ^ (ι - 2) * gridStep t (n - 1) ^ 2
        ≤ (R * t (n - 1) ^ (ι - 2)) * gridStep t (n - 1) ^ 2 :=
          mul_le_mul_of_nonneg_right hr_nm1 (sq_nonneg _)
      _ = R * (t (n - 1) ^ (ι - 2) * gridStep t (n - 1) ^ 2) := by ring
      _ ≤ R * (K₀ * (N : ℝ) ^ (-ζ)) := mul_le_mul_of_nonneg_left hw_nm1 hR_nn
  have hp2 : t (n - 2) ^ (ι - 2) * gridStep t n ^ 2 ≤ R ^ 2 * (K₀ * (N : ℝ) ^ (-ζ)) := by
    calc t (n - 2) ^ (ι - 2) * gridStep t n ^ 2
        ≤ (R ^ 2 * t n ^ (ι - 2)) * gridStep t n ^ 2 :=
          mul_le_mul_of_nonneg_right hr_nm2_n (sq_nonneg _)
      _ = R ^ 2 * (t n ^ (ι - 2) * gridStep t n ^ 2) := by ring
      _ ≤ R ^ 2 * (K₀ * (N : ℝ) ^ (-ζ)) := mul_le_mul_of_nonneg_left hw_n (sq_nonneg R)
  have hp3 : t (n - 1) ^ (ι - 2) * gridStep t n ^ 2 ≤ R * (K₀ * (N : ℝ) ^ (-ζ)) := by
    calc t (n - 1) ^ (ι - 2) * gridStep t n ^ 2
        ≤ (R * t n ^ (ι - 2)) * gridStep t n ^ 2 :=
          mul_le_mul_of_nonneg_right hr_n (sq_nonneg _)
      _ = R * (t n ^ (ι - 2) * gridStep t n ^ 2) := by ring
      _ ≤ R * (K₀ * (N : ℝ) ^ (-ζ)) := mul_le_mul_of_nonneg_left hw_n hR_nn
  have hmul_sq := mul_le_mul_of_nonneg_left hsq_sum (Real.rpow_nonneg ht_nm2_pos.le (ι - 2))
  linarith

/-- Graded-mesh convergence estimate for the linear extrapolation error $\mathcal{R}^n[v]$ on
$t_k = T(k / N)^\gamma$ ($\gamma \ge 1$) under weak initial singularity
$|v''(s)| \le C(1 + s^{\iota - 2})$ ($0 < \iota < 1$): there exists $C_{v, \gamma} \ge 0$
depending only on $C, T, \iota, \gamma$ (uniform in $N \ge 2$ and $2 \le n \le N$) such that
$|\mathcal{R}^n[v]| \le C_{v, \gamma} N^{-\min\{2, \gamma \iota\}}$. -/
theorem extrapError_graded_bound {T ι C γ : ℝ} (hT : 0 < T) (hι0 : 0 < ι) (hι1 : ι < 1)
    (hγ : 1 ≤ γ) {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_c2 : ContDiffOn ℝ 2 v (Ioc 0 T))
    (hv_dd : ∀ s ∈ Ioc 0 T, |deriv (deriv v) s| ≤ C * (1 + s ^ (ι - 2))) :
    ∃ C_vγ ≥ 0, ∀ (N : ℕ), 2 ≤ N → ∀ n, 2 ≤ n → n ≤ N →
      |extrapError (gradedGrid T N γ) v n| ≤ C_vγ * (N : ℝ) ^ (-min 2 (γ * ι)) := by
  obtain ⟨C_v, hC_v_nn, hbound⟩ :=
    extrapError_nonuniform_bound hT hι0 hι1 hv_cont hv_c2 hv_dd
  set ζ : ℝ := min 2 (γ * ι)
  set K₀ : ℝ := (γ * T ^ (1 / γ)) ^ ζ * T ^ (ι - ζ / γ)
  set R : ℝ := 2 ^ (γ * (2 - ι))
  set K₂ : ℝ := T ^ ι * 2 ^ (γ * ι) / ι + T ^ ι * 2 ^ (2 * γ)
  set K₃ : ℝ := (2 * R + 2 * R ^ 2 + R) * K₀
  have hγ0 : 0 < γ := by linarith
  have hK₂_nn : 0 ≤ K₂ := by positivity
  refine ⟨C_v * max K₂ K₃, mul_nonneg hC_v_nn (le_max_of_le_left hK₂_nn), ?_⟩
  intro N hN n hn2 hnN
  set t := gradedGrid T N γ
  have hN0 : 0 < N := by omega
  have hN_ne : N ≠ 0 := by omega
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN0
  obtain ⟨hb2, hbn⟩ := hbound N hN t (gradedGrid_strictMono hT hN0 hγ0)
    (gradedGrid_zero T N hγ0.ne') (gradedGrid_self T hN_ne γ)
  rcases eq_or_lt_of_le hn2 with rfl | hn_gt2
  · calc |extrapError t v 2|
        ≤ C_v * ((gridStep t 1 + gridStep t 2) ^ ι / ι + t 1 ^ (ι - 2) * gridStep t 2 ^ 2) := hb2
      _ ≤ C_v * (K₂ * (N : ℝ) ^ (-ζ)) :=
          mul_le_mul_of_nonneg_left (gradedGrid_rhs_two_le hT hι0 hγ hN) hC_v_nn
      _ ≤ C_v * (max K₂ K₃ * (N : ℝ) ^ (-ζ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left K₂ K₃) (Real.rpow_nonneg hN_pos.le _))
            hC_v_nn
      _ = C_v * max K₂ K₃ * (N : ℝ) ^ (-ζ) := by ring
  · have hn3 : 3 ≤ n := by omega
    calc |extrapError t v n|
        ≤ C_v * (t (n - 2) ^ (ι - 2) * (gridStep t (n - 1) + gridStep t n) ^ 2 +
            t (n - 1) ^ (ι - 2) * gridStep t n ^ 2) := hbn n hn3 hnN
      _ ≤ C_v * (K₃ * (N : ℝ) ^ (-ζ)) :=
          mul_le_mul_of_nonneg_left (gradedGrid_rhs_three_le hT hι0 hι1 hγ hn3 hnN) hC_v_nn
      _ ≤ C_v * (max K₂ K₃ * (N : ℝ) ^ (-ζ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_right K₂ K₃) (Real.rpow_nonneg hN_pos.le _))
            hC_v_nn
      _ = C_v * max K₂ K₃ * (N : ℝ) ^ (-ζ) := by ring

end Papers.arxiv_2508_19965
