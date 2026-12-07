module

/- Source paper attribution (adapted work):
Title: Network-Driven Global Stability Analysis: SVIRS Epidemic Model
Authors: Madhab Barman, Nachiketa Mishra
Source: arXiv:2503.17529 (v1), https://arxiv.org/abs/2503.17529, DOI: 10.1142/S0218339025500093
Copyright: Copyright (c) 2025 Madhab Barman, Nachiketa Mishra
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2503_17529.Equilibria

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PaperLib.Analysis.ODE.LyapunovComparison
import Papers.arxiv_2503_17529.GreenIdentity

/-!
# Endemic Equilibrium Global Asymptotic Stability ($\eta = 0$, $\mathcal{R}_0 > 1$)

This module formalizes Theorem 2.2(b) (`main.tex:339-344`) of Barman and Mishra
(`arXiv:2503.17529v1`) together with its connected-graph single-source seeding extension and
concrete parameter-regime verification for Section 3 (Figures 6 and 7, `main.tex:560-585`):

1. **Goh–Volterra scalar function and $C^1$ global coercivity**: defines
   `Papers.arxiv_2503_17529.gohVolterraTerm` $\Phi(u, u_*) = u - u_* - u_* \ln(u / u_*)$,
   proves nonnegativity, strict coercivity away from $u_*$, sublevel compactness bounds, and
   constructs a globally $C^1$ extension `smoothGohVolterraTerm` on $\mathbb{R}$ matching $\Phi$ on
   sublevel sets.
2. **Endemic Lyapunov functional $L_*(t)$ and AM–GM dissipation**: formalizes $L_*(t)$ from
   Eq. (2.9) (`main.tex:451`), the time-derivative identity, the three-case decomposition
   (`p S_* = ξ V_*`, `p S_* > ξ V_*`, `p S_* < ξ V_*`) of $g(S, V)$ via two-term and three-term
   AM–GM inequalities, and exact characterization of the zero-dissipation locus
   $\{g(S, V) = 0\} = \{(S_*, V_*)\}$.
3. **Theorem 2.2(b)**: proves Lyapunov stability and global attractivity of the unique endemic
   equilibrium $\mathbf{E} = (S_*, V_*, I_*, R_*)$ when $\eta = 0$ and $\mathcal{R}_0 > 1$
   (`Papers.arxiv_2503_17529.endemic_globallyAsymptoticallyStable_of_eta_zero`) via
   `ODE.tendsto_of_lasalle`, as well as global convergence on connected graphs from any nonnegative
   initial state with at least one infected node
   (`Papers.arxiv_2503_17529.endemic_tendsto_of_connected_of_exists_I_pos`).
4. **Section 3 numerical parameter regimes**: verifies the exact Figure 6 ($\mathcal{R}_0 < 1$,
   $\beta N < \mu + \gamma$) and Figure 7 ($\eta = 0$, $\mathcal{R}_0 > 1$) parameter sets
   (`Papers.arxiv_2503_17529.fig5Params`, `Papers.arxiv_2503_17529.fig6Params`).

## Main declarations

- `Papers.arxiv_2503_17529.gohVolterraTerm`, `Papers.arxiv_2503_17529.endemicLyapunov`,
  `Papers.arxiv_2503_17529.endemicReactionDissip`.
- `Papers.arxiv_2503_17529.endemicReactionDissip_nonneg`,
  `Papers.arxiv_2503_17529.endemicReactionDissip_eq_zero_iff`,
  `Papers.arxiv_2503_17529.endemicLyapunov_hasDerivAt`.
- `Papers.arxiv_2503_17529.endemic_globallyAsymptoticallyStable_of_eta_zero`,
  `Papers.arxiv_2503_17529.endemic_tendsto_of_connected_of_exists_I_pos`.
- `Papers.arxiv_2503_17529.fig5Params`, `Papers.arxiv_2503_17529.fig6Params`,
  `Papers.arxiv_2503_17529.fig5Params_beta_N_lt`,
  `Papers.arxiv_2503_17529.fig6Params_R0_gt_one`.

## Source correspondence

- `main.tex` (Section 2, Theorem 2.2(b) and Eqs. (2.9)–(2.12), `main.tex:438-511`; and Section 3
  Figures 6–7, `main.tex:560-585`).

## Formalization Notes

See `README.md#formalization-notes` for the implicit `0 < μ` standing assumption used in the
endemic stability theorems; no further adjustments are needed for Theorem 2.2(b).
-/

public section

open Filter Set Topology WeightedGraph

namespace Papers.arxiv_2503_17529

/-! ### 1. Goh–Volterra Scalar Function and AM–GM Inequalities -/

section GohVolterraScalar

/-- Scalar Goh–Volterra function `Φ(u, ustar) = u - ustar - ustar * log (u / ustar)`. -/
@[expose] noncomputable def gohVolterraTerm (u ustar : ℝ) : ℝ :=
  u - ustar - ustar * Real.log (u / ustar)

lemma gohVolterraTerm_def (u ustar : ℝ) :
    gohVolterraTerm u ustar = u - ustar - ustar * Real.log (u / ustar) := rfl

@[simp]
lemma gohVolterraTerm_self (ustar : ℝ) : gohVolterraTerm ustar ustar = 0 := by
  by_cases h : ustar = 0
  · simp [gohVolterraTerm_def, h]
  · simp [gohVolterraTerm_def, div_self h]

/-- Nonnegativity `0 ≤ gohVolterraTerm u ustar` for `u > 0` and `ustar > 0`. -/
theorem gohVolterraTerm_nonneg {u ustar : ℝ} (hu : 0 < u) (hustar : 0 < ustar) :
    0 ≤ gohVolterraTerm u ustar := by
  rw [gohVolterraTerm_def]
  have hlog : Real.log (u / ustar) ≤ u / ustar - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hu hustar)
  have hmul : ustar * Real.log (u / ustar) ≤ ustar * (u / ustar - 1) :=
    mul_le_mul_of_nonneg_left hlog hustar.le
  have hid : ustar * (u / ustar - 1) = u - ustar := by field_simp [hustar.ne']
  linarith

/-- Strict positivity `0 < gohVolterraTerm u ustar` for `u > 0`, `ustar > 0`, `u ≠ ustar`. -/
theorem gohVolterraTerm_pos_of_ne {u ustar : ℝ} (hu : 0 < u) (hustar : 0 < ustar)
    (hne : u ≠ ustar) : 0 < gohVolterraTerm u ustar := by
  rw [gohVolterraTerm_def]
  have hdiv_ne : u / ustar ≠ 1 := by
    intro h
    exact hne ((div_eq_one_iff_eq hustar.ne').mp h)
  have hlog : Real.log (u / ustar) < u / ustar - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hu hustar) hdiv_ne
  have hmul : ustar * Real.log (u / ustar) < ustar * (u / ustar - 1) :=
    mul_lt_mul_of_pos_left hlog hustar
  have hid : ustar * (u / ustar - 1) = u - ustar := by field_simp [hustar.ne']
  linarith

/-- Derivative `d/du gohVolterraTerm u ustar = 1 - ustar / u` for `u > 0`. -/
theorem hasDerivAt_gohVolterraTerm {u ustar : ℝ} (hu : 0 < u) :
    HasDerivAt (fun s ↦ gohVolterraTerm s ustar) (1 - ustar / u) u := by
  by_cases hustar : ustar = 0
  · subst hustar
    simpa [gohVolterraTerm_def] using (hasDerivAt_id u).sub_const (0 : ℝ)
  · have hdiv : HasDerivAt (fun s ↦ s / ustar) (1 / ustar) u := (hasDerivAt_id u).div_const ustar
    have hlog : HasDerivAt (fun s ↦ Real.log (s / ustar)) ((1 / ustar) / (u / ustar)) u :=
      hdiv.log (div_ne_zero hu.ne' hustar)
    have hsub := ((hasDerivAt_id u).sub_const ustar).sub (hlog.const_mul ustar)
    exact hsub.congr_deriv (by field_simp [hu.ne', hustar])

/-- Monotonicity of `gohVolterraTerm · ustar` on `[ustar, ∞)`. -/
private lemma gohVolterraTerm_monotoneOn {ustar : ℝ} (hustar : 0 < ustar) :
    MonotoneOn (fun s ↦ gohVolterraTerm s ustar) (Ici ustar) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici ustar)
  · intro s hs
    exact (hasDerivAt_gohVolterraTerm (hustar.trans_le hs)).continuousAt.continuousWithinAt
  · intro s hs
    exact (hasDerivAt_gohVolterraTerm
      (hustar.trans_le (interior_subset hs))).hasDerivWithinAt
  · intro s hs
    have hs_pos : 0 < s := hustar.trans_le (interior_subset hs)
    have hle : ustar / s ≤ 1 := (div_le_one hs_pos).mpr (interior_subset hs)
    linarith

/-- Antitonicity of `gohVolterraTerm · ustar` on `(0, ustar]`. -/
private lemma gohVolterraTerm_antitoneOn (ustar : ℝ) :
    AntitoneOn (fun s ↦ gohVolterraTerm s ustar) (Ioc 0 ustar) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 ustar)
  · intro s hs
    exact (hasDerivAt_gohVolterraTerm hs.1).continuousAt.continuousWithinAt
  · intro s hs
    exact (hasDerivAt_gohVolterraTerm (interior_subset hs).1).hasDerivWithinAt
  · intro s hs
    have hs_pos : 0 < s := (interior_subset hs).1
    have hge : 1 ≤ ustar / s := (one_le_div hs_pos).mpr (interior_subset hs).2
    linarith

/-- Coercive lower bound away from `ustar`: for `0 < ε < ustar`, any `u > 0` with `|u - ustar| ≥ ε`
satisfies `gohVolterraTerm u ustar ≥ c > 0`. -/
theorem exists_gohVolterraTerm_ge_of_abs_sub_ge {ustar ε : ℝ} (hustar : 0 < ustar)
    (hε : 0 < ε) (hε_lt : ε < ustar) :
    ∃ c > 0, ∀ u : ℝ, 0 < u → ε ≤ |u - ustar| → c ≤ gohVolterraTerm u ustar := by
  have h1 : 0 < gohVolterraTerm (ustar - ε) ustar :=
    gohVolterraTerm_pos_of_ne (by linarith) hustar (by linarith)
  have h2 : 0 < gohVolterraTerm (ustar + ε) ustar :=
    gohVolterraTerm_pos_of_ne (by linarith) hustar (by linarith)
  refine ⟨min (gohVolterraTerm (ustar - ε) ustar) (gohVolterraTerm (ustar + ε) ustar),
    lt_min h1 h2, fun u hu habs ↦ ?_⟩
  rcases le_total u ustar with hle | hge
  · have hu_le : u ≤ ustar - ε := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at habs; linarith
    have hm := gohVolterraTerm_antitoneOn ustar ⟨hu, hle⟩ ⟨by linarith, by linarith⟩ hu_le
    exact (min_le_left _ _).trans hm
  · have hu_ge : ustar + ε ≤ u := by
      rw [abs_of_nonneg (sub_nonneg.mpr hge)] at habs; linarith
    have hm := gohVolterraTerm_monotoneOn hustar (show ustar ≤ ustar + ε by linarith) hge hu_ge
    exact (min_le_right _ _).trans hm

/-- Sublevel enclosure: for `0 < ustar` and `0 ≤ C`, any `u > 0` with `gohVolterraTerm u ustar ≤ C`
satisfies `umin ≤ u ≤ umax` for explicit `0 < umin < ustar < umax` with
`C < gohVolterraTerm umin ustar`. -/
theorem exists_gohVolterraTerm_sublevel_bounds {ustar C : ℝ} (hustar : 0 < ustar) (hC : 0 ≤ C) :
    ∃ umin umax : ℝ, 0 < umin ∧ umin < ustar ∧ ustar < umax ∧
      C < gohVolterraTerm umin ustar ∧
      ∀ u : ℝ, 0 < u → gohVolterraTerm u ustar ≤ C → umin ≤ u ∧ u ≤ umax := by
  set umin : ℝ := ustar * Real.exp (-((C + ustar + 1) / ustar))
  have humin_pos : 0 < umin := mul_pos hustar (Real.exp_pos _)
  have humin_lt : umin < ustar := by
    have hexp_lt : Real.exp (-((C + ustar + 1) / ustar)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    nlinarith
  have humin_gt : C < gohVolterraTerm umin ustar := by
    rw [gohVolterraTerm_def]
    have hdiv : umin / ustar = Real.exp (-((C + ustar + 1) / ustar)) := by
      dsimp [umin]; field_simp [hustar.ne']
    rw [hdiv, Real.log_exp]
    have hmul : ustar * -((C + ustar + 1) / ustar) = -(C + ustar + 1) := by
      field_simp [hustar.ne']
    linarith
  set M : ℝ := (C + 3 * ustar) / ustar + 2
  have hM_pos : 0 < M := by positivity
  have hM_gt : 1 < M := by
    have : 0 < (C + 3 * ustar) / ustar := by positivity
    linarith
  set umax : ℝ := ustar * M ^ 2
  have humax_gt : ustar < umax := by
    have hM2 : 1 < M ^ 2 := by nlinarith
    nlinarith
  refine ⟨umin, umax, humin_pos, humin_lt, humax_gt, humin_gt, fun u hu hle ↦ ⟨?_, ?_⟩⟩
  · by_contra hlt
    push Not at hlt
    have hdiv : u / ustar < Real.exp (-((C + ustar + 1) / ustar)) := by
      rw [div_lt_iff₀ hustar]; linarith
    have hlog := Real.log_lt_log (div_pos hu hustar) hdiv
    rw [Real.log_exp] at hlog
    have hmul : ustar * Real.log (u / ustar) < -(C + ustar + 1) := by
      have := mul_lt_mul_of_pos_left hlog hustar
      have heq : ustar * -((C + ustar + 1) / ustar) = -(C + ustar + 1) := by
        field_simp [hustar.ne']
      linarith
    rw [gohVolterraTerm_def] at hle
    linarith
  · by_contra hgt
    push Not at hgt
    have ht_gt : M ^ 2 < u / ustar := by
      rw [lt_div_iff₀ hustar]; linarith
    have ht_pos : 0 < u / ustar := div_pos hu hustar
    have hsqrt_gt : M < Real.sqrt (u / ustar) := by
      rw [← Real.sqrt_sq hM_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg M) ht_gt
    have hlog_sqrt : Real.log (Real.sqrt (u / ustar)) ≤ Real.sqrt (u / ustar) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)
    have hlog_eq : Real.log (u / ustar) = 2 * Real.log (Real.sqrt (u / ustar)) := by
      have hsq : Real.sqrt (u / ustar) ^ 2 = u / ustar := Real.sq_sqrt ht_pos.le
      conv_lhs => rw [← hsq, Real.log_pow]
      ring
    have hquad : M * Real.sqrt (u / ustar) ≤ u / ustar := by
      calc M * Real.sqrt (u / ustar) ≤ Real.sqrt (u / ustar) * Real.sqrt (u / ustar) :=
            mul_le_mul_of_nonneg_right hsqrt_gt.le (Real.sqrt_nonneg _)
        _ = u / ustar := Real.mul_self_sqrt ht_pos.le
    have hM_mul : ustar * M = C + 3 * ustar + 2 * ustar := by
      dsimp [M]; field_simp [hustar.ne']
    have hphi_ge : C < gohVolterraTerm u ustar := by
      rw [gohVolterraTerm_def, hlog_eq]
      have h1 : ustar * (2 * Real.log (Real.sqrt (u / ustar))) ≤
          2 * ustar * (Real.sqrt (u / ustar) - 1) := by nlinarith
      have h2 : u ≥ ustar * M * Real.sqrt (u / ustar) := by
        have := mul_le_mul_of_nonneg_left hquad hustar.le
        have heq : ustar * (u / ustar) = u := by field_simp [hustar.ne']
        linarith
      have h3 : (C + 3 * ustar) * Real.sqrt (u / ustar) ≥ C + 3 * ustar := by
        nlinarith [show (1 : ℝ) < Real.sqrt (u / ustar) by linarith]
      nlinarith [hM_mul]
    linarith

/-- Globally $C^1$ quadratic-glued extension of `gohVolterraTerm · ustar` across `u = δ₀ > 0`. -/
@[expose] noncomputable def smoothGohVolterraTerm (ustar δ₀ u : ℝ) : ℝ :=
  if δ₀ ≤ u then gohVolterraTerm u ustar
  else gohVolterraTerm δ₀ ustar + (1 - ustar / δ₀) * (u - δ₀) +
    (ustar / (2 * δ₀ ^ 2)) * (u - δ₀) ^ 2

/-- Derivative of `smoothGohVolterraTerm ustar δ₀`. -/
@[expose] noncomputable def smoothGohVolterraDeriv (ustar δ₀ u : ℝ) : ℝ :=
  if δ₀ ≤ u then 1 - ustar / u
  else 1 - ustar / δ₀ + (ustar / δ₀ ^ 2) * (u - δ₀)

/-- `smoothGohVolterraTerm ustar δ₀` is differentiable everywhere on `ℝ` for `0 < δ₀`. -/
theorem hasDerivAt_smoothGohVolterraTerm {ustar δ₀ : ℝ} (hδ₀ : 0 < δ₀) (u : ℝ) :
    HasDerivAt (smoothGohVolterraTerm ustar δ₀) (smoothGohVolterraDeriv ustar δ₀ u) u := by
  let q : ℝ → ℝ := fun s ↦
    gohVolterraTerm δ₀ ustar + (1 - ustar / δ₀) * (s - δ₀) +
      (ustar / (2 * δ₀ ^ 2)) * (s - δ₀) ^ 2
  have hq_deriv : ∀ s : ℝ,
      HasDerivAt q (1 - ustar / δ₀ + (ustar / δ₀ ^ 2) * (s - δ₀)) s := by
    intro s
    have h1 : HasDerivAt (fun r ↦ (1 - ustar / δ₀) * (r - δ₀)) ((1 - ustar / δ₀) * 1) s :=
      ((hasDerivAt_id s).sub_const δ₀).const_mul (1 - ustar / δ₀)
    have h2 : HasDerivAt (fun r ↦ (ustar / (2 * δ₀ ^ 2)) * (r - δ₀) ^ 2)
        ((ustar / (2 * δ₀ ^ 2)) * ((2 : ℕ) * (s - δ₀) ^ (2 - 1) * 1)) s :=
      (((hasDerivAt_id s).sub_const δ₀).pow 2).const_mul (ustar / (2 * δ₀ ^ 2))
    exact (((hasDerivAt_const s (gohVolterraTerm δ₀ ustar)).add h1).add h2).congr_deriv
      (by norm_num; field_simp [hδ₀.ne'])
  rcases lt_trichotomy u δ₀ with hlt | heq | hgt
  · have h_ev : smoothGohVolterraTerm ustar δ₀ =ᶠ[𝓝 u] q := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      simp [smoothGohVolterraTerm, q, not_le.mpr hs]
    have hd : smoothGohVolterraDeriv ustar δ₀ u =
        1 - ustar / δ₀ + (ustar / δ₀ ^ 2) * (u - δ₀) := by
      simp [smoothGohVolterraDeriv, not_le.mpr hlt]
    rw [hd]
    exact (hq_deriv u).congr_of_eventuallyEq h_ev
  · rw [heq]
    have hd_eq : smoothGohVolterraDeriv ustar δ₀ δ₀ = 1 - ustar / δ₀ := by
      simp [smoothGohVolterraDeriv]
    rw [hd_eq, hasDerivAt_iff_tendsto_slope]
    have hleft : Tendsto (slope (smoothGohVolterraTerm ustar δ₀) δ₀) (𝓝[<] δ₀)
        (𝓝 (1 - ustar / δ₀)) := by
      have hq0 := (hasDerivAt_iff_tendsto_slope.mp (hq_deriv δ₀)).mono_left
        (nhdsWithin_mono δ₀ (s := Iio δ₀) (t := {δ₀}ᶜ) (fun _ hs ↦ hs.ne))
      have h_eq : slope (smoothGohVolterraTerm ustar δ₀) δ₀ =ᶠ[𝓝[<] δ₀] slope q δ₀ := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < δ₀)
        simp [slope, smoothGohVolterraTerm, q, not_le.mpr hs]
      have hlim : 1 - ustar / δ₀ + ustar / δ₀ ^ 2 * (δ₀ - δ₀) = 1 - ustar / δ₀ := by ring
      rw [hlim] at hq0
      exact hq0.congr' h_eq.symm
    have hright : Tendsto (slope (smoothGohVolterraTerm ustar δ₀) δ₀) (𝓝[>] δ₀)
        (𝓝 (1 - ustar / δ₀)) := by
      have hg0 := (hasDerivAt_iff_tendsto_slope.mp
        (hasDerivAt_gohVolterraTerm (ustar := ustar) hδ₀)).mono_left
        (nhdsWithin_mono δ₀ (s := Ioi δ₀) (t := {δ₀}ᶜ) (fun _ hs ↦ hs.ne'))
      have h_eq : slope (smoothGohVolterraTerm ustar δ₀) δ₀ =ᶠ[𝓝[>] δ₀]
          slope (fun s ↦ gohVolterraTerm s ustar) δ₀ := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : δ₀ < s)
        simp [slope, smoothGohVolterraTerm, hs.le]
      exact hg0.congr' h_eq.symm
    have hunion := hleft.sup hright
    rwa [← nhdsWithin_union, Iio_union_Ioi] at hunion
  · have h_ev : smoothGohVolterraTerm ustar δ₀ =ᶠ[𝓝 u] (fun s ↦ gohVolterraTerm s ustar) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      simp [smoothGohVolterraTerm, hs.le]
    have hd : smoothGohVolterraDeriv ustar δ₀ u = 1 - ustar / u := by
      simp [smoothGohVolterraDeriv, hgt.le]
    rw [hd]
    exact (hasDerivAt_gohVolterraTerm (hδ₀.trans hgt)).congr_of_eventuallyEq h_ev

/-- Nonnegativity of `smoothGohVolterraTerm ustar δ₀ u` for all `u : ℝ` when `0 < δ₀ ≤ ustar`. -/
theorem smoothGohVolterraTerm_nonneg {ustar δ₀ : ℝ} (hustar : 0 < ustar)
    (hδ₀ : 0 < δ₀) (hδ₀_le : δ₀ ≤ ustar) (u : ℝ) :
    0 ≤ smoothGohVolterraTerm ustar δ₀ u := by
  rw [smoothGohVolterraTerm]
  split_ifs with hu
  · exact gohVolterraTerm_nonneg (hδ₀.trans_le hu) hustar
  · push Not at hu
    have hbase : 0 ≤ gohVolterraTerm δ₀ ustar := gohVolterraTerm_nonneg hδ₀ hustar
    have h1 : 1 ≤ ustar / δ₀ := (one_le_div hδ₀).mpr hδ₀_le
    have h2 : 0 ≤ (1 - ustar / δ₀) * (u - δ₀) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have h3 : 0 ≤ (ustar / (2 * δ₀ ^ 2)) * (u - δ₀) ^ 2 := by positivity
    linarith

/-- For `0 < δ₀ < umin ≤ ustar`, `smoothGohVolterraTerm ustar δ₀ u ≤ C` forces `umin ≤ u`. -/
theorem le_of_smoothGohVolterraTerm_le {ustar umin δ₀ C : ℝ} (hustar : 0 < ustar)
    (hδ₀ : 0 < δ₀) (hδ₀_lt : δ₀ < umin) (humin_le : umin ≤ ustar)
    (humin_gt : C < gohVolterraTerm umin ustar) {u : ℝ}
    (hle : smoothGohVolterraTerm ustar δ₀ u ≤ C) :
    umin ≤ u := by
  have hδ₀_ge : gohVolterraTerm umin ustar ≤ gohVolterraTerm δ₀ ustar :=
    gohVolterraTerm_antitoneOn ustar ⟨hδ₀, hδ₀_lt.le.trans humin_le⟩ ⟨hδ₀.trans hδ₀_lt, humin_le⟩
      hδ₀_lt.le
  rcases le_or_gt δ₀ u with hu | hu
  · simp only [smoothGohVolterraTerm, hu, ↓reduceIte] at hle
    by_contra hlt
    push Not at hlt
    have hm := gohVolterraTerm_antitoneOn ustar ⟨hδ₀.trans_le hu, hlt.le.trans humin_le⟩
      ⟨hδ₀.trans hδ₀_lt, humin_le⟩ hlt.le
    linarith
  · exfalso
    simp only [smoothGohVolterraTerm, not_le.mpr hu, ↓reduceIte] at hle
    have h1 : 1 ≤ ustar / δ₀ := (one_le_div hδ₀).mpr (hδ₀_lt.le.trans humin_le)
    have h2 : 0 ≤ (1 - ustar / δ₀) * (u - δ₀) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have h3 : 0 ≤ (ustar / (2 * δ₀ ^ 2)) * (u - δ₀) ^ 2 := by positivity
    linarith

end GohVolterraScalar

/-! ### 2. Endemic Lyapunov Functional and Three-Case AM–GM Dissipation -/

section EndemicLyapunov

private lemma am_gm_two_pos {x : ℝ} (hx : 0 < x) :
    0 ≤ x⁻¹ + x - 2 ∧ (x⁻¹ + x - 2 = 0 ↔ x = 1) := by
  have hid : x⁻¹ + x - 2 = (x - 1) ^ 2 / x := by field_simp [hx.ne']; ring
  rw [hid]
  refine ⟨div_nonneg (sq_nonneg _) hx.le, ⟨fun h0 ↦ ?_, fun h1 ↦ by simp [h1]⟩⟩
  have hsq : (x - 1) ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right hx.ne'
  linarith [sq_eq_zero_iff.mp hsq]

private lemma am_gm_three_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a * b * c = 1) :
    0 ≤ a + b + c - 3 ∧ (a + b + c - 3 = 0 ↔ a = 1 ∧ b = 1 ∧ c = 1) := by
  have hla := Real.log_le_sub_one_of_pos ha
  have hlb := Real.log_le_sub_one_of_pos hb
  have hlc := Real.log_le_sub_one_of_pos hc
  have hlog_sum : Real.log a + Real.log b + Real.log c = 0 := by
    rw [← Real.log_mul ha.ne' hb.ne', ← Real.log_mul (mul_pos ha hb).ne' hc.ne', habc,
      Real.log_one]
  refine ⟨by linarith, ⟨fun h0 ↦ ?_, ?_⟩⟩
  · have ha1 : a = 1 := by
      by_contra hne
      have := Real.log_lt_sub_one_of_pos ha hne
      linarith
    have hb1 : b = 1 := by
      by_contra hne
      have := Real.log_lt_sub_one_of_pos hb hne
      linarith
    have hc1 : c = 1 := by
      by_contra hne
      have := Real.log_lt_sub_one_of_pos hc hne
      linarith
    exact ⟨ha1, hb1, hc1⟩
  · rintro ⟨rfl, rfl, rfl⟩; norm_num

/-- Endemic Goh–Volterra Lyapunov functional `L_*(S, V, I)` from Eq. (2.9) (`main.tex:451`) of
`arXiv:2503.17529v1`. -/
@[expose] noncomputable def endemicLyapunov {V : Type*} [Fintype V]
    (Sstar Vstar Istar : ℝ) (S V_ I : V → ℝ) : ℝ :=
  ∑ x : V, (gohVolterraTerm (S x) Sstar + gohVolterraTerm (V_ x) Vstar +
    gohVolterraTerm (I x) Istar)

lemma endemicLyapunov_def {V : Type*} [Fintype V]
    (Sstar Vstar Istar : ℝ) (S V_ I : V → ℝ) :
    endemicLyapunov Sstar Vstar Istar S V_ I =
      ∑ x : V, (gohVolterraTerm (S x) Sstar + gohVolterraTerm (V_ x) Vstar +
        gohVolterraTerm (I x) Istar) := rfl

/-- Globally continuous `C¹` extension of `endemicLyapunov` onto `(V → ℝ) × (V → ℝ) × (V → ℝ)`
for use with LaSalle's invariance principle. -/
@[expose] noncomputable def smoothEndemicLyapunov {V : Type*} [Fintype V]
    (Sstar Vstar Istar δS δV δI : ℝ) (y : (V → ℝ) × (V → ℝ) × (V → ℝ)) : ℝ :=
  ∑ x : V, (smoothGohVolterraTerm Sstar δS (y.1 x) +
    smoothGohVolterraTerm Vstar δV (y.2.1 x) +
    smoothGohVolterraTerm Istar δI (y.2.2 x))

/-- Local reaction dissipation `-g(s, v)` from Eq. (2.12) (`main.tex:478-485`). -/
@[expose] noncomputable def endemicReactionDissip (P : Params) (Sstar Vstar s v : ℝ) : ℝ :=
  P.μ * (1 - P.r) * P.N * (Sstar / s + s / Sstar - 2) +
  P.μ * P.r * P.N * (Vstar / v + v / Vstar - 2) -
  P.ξ * Vstar * (v / Vstar - s / Sstar) * (1 - Sstar / s) -
  P.p * Sstar * (s / Sstar - v / Vstar) * (1 - Vstar / v)

lemma endemicReactionDissip_def (P : Params) (Sstar Vstar s v : ℝ) :
    endemicReactionDissip P Sstar Vstar s v =
      P.μ * (1 - P.r) * P.N * (Sstar / s + s / Sstar - 2) +
      P.μ * P.r * P.N * (Vstar / v + v / Vstar - 2) -
      P.ξ * Vstar * (v / Vstar - s / Sstar) * (1 - Sstar / s) -
      P.p * Sstar * (s / Sstar - v / Vstar) * (1 - Vstar / v) := rfl

/-- Algebraic reaction identity Eq. (2.11) (`main.tex:460-464`) when `\eta = 0`. -/
theorem endemic_node_reaction_eq {P : Params} (hη : P.η = 0)
    {Sstar Vstar Istar Rstar s v i : ℝ}
    (hE : IsUniformEndemicEq P Sstar Vstar Istar Rstar)
    (hs : s ≠ 0) (hv : v ≠ 0) (hi : i ≠ 0) :
    (1 - Sstar / s) * (P.μ * (1 - P.r) * P.N - (P.μ + P.p) * s - P.β * s * i + P.ξ * v) +
    (1 - Vstar / v) * (P.μ * P.r * P.N + P.p * s - P.β * P.σ * v * i - (P.μ + P.ξ) * v) +
    (1 - Istar / i) * (P.β * s * i + P.β * P.σ * v * i - (P.μ + P.γ) * i) =
    -endemicReactionDissip P Sstar Vstar s v := by
  obtain ⟨hS_pos, hV_pos, _, _, h1, h2, h3, _⟩ := hE
  have h1' : P.μ * (1 - P.r) * P.N = (P.μ + P.p) * Sstar + P.β * Sstar * Istar - P.ξ * Vstar := by
    rw [hη] at h1; linarith
  have h2' : P.μ * P.r * P.N =
      -P.p * Sstar + P.β * P.σ * Vstar * Istar + (P.μ + P.ξ) * Vstar := by linarith
  have h3' : P.μ + P.γ = P.β * Sstar + P.β * P.σ * Vstar := by linarith
  rw [endemicReactionDissip_def, h1', h2', h3']
  field_simp [hs, hv, hi, hS_pos.ne', hV_pos.ne']
  ring

private lemma endemicReactionDissip_case_lt {P : Params} {Sstar Vstar Istar s v : ℝ}
    (hs : s ≠ 0) (hv : v ≠ 0) (hS : Sstar ≠ 0) (hV : Vstar ≠ 0)
    (h2 : P.μ * P.r * P.N =
      (P.μ + P.σ * P.β * Istar) * Vstar - P.p * Sstar + P.ξ * Vstar) :
    endemicReactionDissip P Sstar Vstar s v =
      P.μ * (1 - P.r) * P.N * ((s / Sstar)⁻¹ + s / Sstar - 2) +
      (P.μ + P.σ * P.β * Istar) * Vstar * ((v / Vstar)⁻¹ + v / Vstar - 2) +
      (P.ξ * Vstar - P.p * Sstar) *
        (s / Sstar + (v / Vstar)⁻¹ + (v * Sstar) / (Vstar * s) - 3) +
      P.p * Sstar * (((v * Sstar) / (Vstar * s))⁻¹ + (v * Sstar) / (Vstar * s) - 2) := by
  rw [endemicReactionDissip_def, h2]
  simp only [inv_div]
  field_simp [hs, hv, hS, hV]
  ring

private lemma endemicReactionDissip_case_eq {P : Params} {Sstar Vstar s v : ℝ}
    (hs : s ≠ 0) (hv : v ≠ 0) (hS : Sstar ≠ 0) (hV : Vstar ≠ 0)
    (heq : P.p * Sstar = P.ξ * Vstar) :
    endemicReactionDissip P Sstar Vstar s v =
      P.μ * (1 - P.r) * P.N * ((s / Sstar)⁻¹ + s / Sstar - 2) +
      P.μ * P.r * P.N * ((v / Vstar)⁻¹ + v / Vstar - 2) +
      P.ξ * Vstar * (((Vstar * s) / (v * Sstar))⁻¹ + (Vstar * s) / (v * Sstar) - 2) := by
  rw [endemicReactionDissip_def, ← heq]
  simp only [inv_div]
  field_simp [hs, hv, hS, hV]
  ring

private lemma endemicReactionDissip_case_gt {P : Params} {Sstar Vstar Istar s v : ℝ}
    (hs : s ≠ 0) (hv : v ≠ 0) (hS : Sstar ≠ 0) (hV : Vstar ≠ 0)
    (h1 : P.μ * (1 - P.r) * P.N =
      (P.μ + P.β * Istar) * Sstar + P.p * Sstar - P.ξ * Vstar) :
    endemicReactionDissip P Sstar Vstar s v =
      P.μ * P.r * P.N * ((v / Vstar)⁻¹ + v / Vstar - 2) +
      (P.μ + P.β * Istar) * Sstar * ((s / Sstar)⁻¹ + s / Sstar - 2) +
      (P.p * Sstar - P.ξ * Vstar) *
        (v / Vstar + (s / Sstar)⁻¹ + (Vstar * s) / (v * Sstar) - 3) +
      P.ξ * Vstar * (((Vstar * s) / (v * Sstar))⁻¹ + (Vstar * s) / (v * Sstar) - 2) := by
  rw [endemicReactionDissip_def, h1]
  simp only [inv_div]
  field_simp [hs, hv, hS, hV]
  ring

/-- **Nonnegativity and exact zero-locus characterization of `endemicReactionDissip`** via the
three-case AM–GM decomposition (`p S_* = ξ V_*`, `p S_* > ξ V_*`, `p S_* < ξ V_*`). -/
theorem endemicReactionDissip_nonneg_and_eq_zero_iff {P : Params} (hμ : 0 < P.μ) (hη : P.η = 0)
    {Sstar Vstar Istar Rstar s v : ℝ}
    (hE : IsUniformEndemicEq P Sstar Vstar Istar Rstar)
    (hs : 0 < s) (hv : 0 < v) :
    0 ≤ endemicReactionDissip P Sstar Vstar s v ∧
    (endemicReactionDissip P Sstar Vstar s v = 0 ↔ s = Sstar ∧ v = Vstar) := by
  obtain ⟨hS_pos, hV_pos, hI_pos, _, h1, h2, _, _⟩ := hE
  have h1' : P.μ * (1 - P.r) * P.N = (P.μ + P.β * Istar) * Sstar + P.p * Sstar - P.ξ * Vstar := by
    rw [hη] at h1; linarith
  have h2' : P.μ * P.r * P.N =
      (P.μ + P.σ * P.β * Istar) * Vstar - P.p * Sstar + P.ξ * Vstar := by linarith
  have hxS : 0 < s / Sstar := div_pos hs hS_pos
  have hxV : 0 < v / Vstar := div_pos hv hV_pos
  obtain ⟨h2S_nn, h2S_eq⟩ := am_gm_two_pos hxS
  obtain ⟨h2V_nn, h2V_eq⟩ := am_gm_two_pos hxV
  have hc1_pos : 0 < P.μ * (1 - P.r) * P.N :=
    mul_pos (mul_pos hμ P.one_sub_r_pos) P.N_pos
  have hc2_pos : 0 < P.μ * P.r * P.N :=
    mul_pos (mul_pos hμ P.r_pos) P.N_pos
  have hxS_eq_one : s / Sstar = 1 ↔ s = Sstar := div_eq_one_iff_eq hS_pos.ne'
  have hxV_eq_one : v / Vstar = 1 ↔ v = Vstar := div_eq_one_iff_eq hV_pos.ne'
  rcases lt_trichotomy (P.p * Sstar) (P.ξ * Vstar) with hlt | heq | hgt
  · -- Case 3: `p S_* < ξ V_*`
    have hrSV : 0 < (v * Sstar) / (Vstar * s) :=
      div_pos (mul_pos hv hS_pos) (mul_pos hV_pos hs)
    have hprod3 : (s / Sstar) * (v / Vstar)⁻¹ * ((v * Sstar) / (Vstar * s)) = 1 := by
      field_simp [hs.ne', hv.ne', hS_pos.ne', hV_pos.ne']
    obtain ⟨h3_nn, _⟩ := am_gm_three_pos hxS (inv_pos.mpr hxV) hrSV hprod3
    obtain ⟨h2R_nn, _⟩ := am_gm_two_pos hrSV
    have hcoeffV : 0 < (P.μ + P.σ * P.β * Istar) * Vstar := by
      have : 0 ≤ P.σ * P.β * Istar :=
        mul_nonneg (mul_nonneg P.σ_nonneg P.β_nonneg) hI_pos.le
      nlinarith
    have hcoeff3 : 0 < P.ξ * Vstar - P.p * Sstar := sub_pos.mpr hlt
    have hcoeffP : 0 ≤ P.p * Sstar := mul_nonneg P.p_nonneg hS_pos.le
    rw [endemicReactionDissip_case_lt hs.ne' hv.ne' hS_pos.ne' hV_pos.ne' h2']
    have ht1_nn : 0 ≤ P.μ * (1 - P.r) * P.N * ((s / Sstar)⁻¹ + s / Sstar - 2) :=
      mul_nonneg hc1_pos.le h2S_nn
    have ht2_nn : 0 ≤ (P.μ + P.σ * P.β * Istar) * Vstar * ((v / Vstar)⁻¹ + v / Vstar - 2) :=
      mul_nonneg hcoeffV.le h2V_nn
    have ht3_nn : 0 ≤ (P.ξ * Vstar - P.p * Sstar) *
        (s / Sstar + (v / Vstar)⁻¹ + (v * Sstar) / (Vstar * s) - 3) :=
      mul_nonneg hcoeff3.le h3_nn
    have ht4_nn :
        0 ≤ P.p * Sstar * (((v * Sstar) / (Vstar * s))⁻¹ + (v * Sstar) / (Vstar * s) - 2) :=
      mul_nonneg hcoeffP h2R_nn
    refine ⟨by linarith only [ht1_nn, ht2_nn, ht3_nn, ht4_nn], ⟨fun h0 ↦ ?_, ?_⟩⟩
    · have ht1 : P.μ * (1 - P.r) * P.N * ((s / Sstar)⁻¹ + s / Sstar - 2) = 0 := by
        linarith only [h0, ht1_nn, ht2_nn, ht3_nn, ht4_nn]
      have ht2 : (P.μ + P.σ * P.β * Istar) * Vstar * ((v / Vstar)⁻¹ + v / Vstar - 2) = 0 := by
        linarith only [h0, ht1_nn, ht2_nn, ht3_nn, ht4_nn]
      exact ⟨hxS_eq_one.mp (h2S_eq.mp ((mul_eq_zero.mp ht1).resolve_left hc1_pos.ne')),
             hxV_eq_one.mp (h2V_eq.mp ((mul_eq_zero.mp ht2).resolve_left hcoeffV.ne'))⟩
    · rintro ⟨rfl, rfl⟩
      have hr1 : (v * s) / (v * s) = 1 := div_self (mul_pos hv hs).ne'
      simp [hxS_eq_one.mpr rfl, hxV_eq_one.mpr rfl, hr1]
      norm_num
  · -- Case 1: `p S_* = ξ V_*`
    have hrVS : 0 < (Vstar * s) / (v * Sstar) :=
      div_pos (mul_pos hV_pos hs) (mul_pos hv hS_pos)
    obtain ⟨h2R_nn, _⟩ := am_gm_two_pos hrVS
    have hcoeffξ : 0 ≤ P.ξ * Vstar := mul_nonneg P.ξ_nonneg hV_pos.le
    rw [endemicReactionDissip_case_eq hs.ne' hv.ne' hS_pos.ne' hV_pos.ne' heq]
    have ht1_nn : 0 ≤ P.μ * (1 - P.r) * P.N * ((s / Sstar)⁻¹ + s / Sstar - 2) :=
      mul_nonneg hc1_pos.le h2S_nn
    have ht2_nn : 0 ≤ P.μ * P.r * P.N * ((v / Vstar)⁻¹ + v / Vstar - 2) :=
      mul_nonneg hc2_pos.le h2V_nn
    have ht3_nn :
        0 ≤ P.ξ * Vstar * (((Vstar * s) / (v * Sstar))⁻¹ + (Vstar * s) / (v * Sstar) - 2) :=
      mul_nonneg hcoeffξ h2R_nn
    refine ⟨by linarith only [ht1_nn, ht2_nn, ht3_nn], ⟨fun h0 ↦ ?_, ?_⟩⟩
    · have ht1 : P.μ * (1 - P.r) * P.N * ((s / Sstar)⁻¹ + s / Sstar - 2) = 0 := by
        linarith only [h0, ht1_nn, ht2_nn, ht3_nn]
      have ht2 : P.μ * P.r * P.N * ((v / Vstar)⁻¹ + v / Vstar - 2) = 0 := by
        linarith only [h0, ht1_nn, ht2_nn, ht3_nn]
      exact ⟨hxS_eq_one.mp (h2S_eq.mp ((mul_eq_zero.mp ht1).resolve_left hc1_pos.ne')),
             hxV_eq_one.mp (h2V_eq.mp ((mul_eq_zero.mp ht2).resolve_left hc2_pos.ne'))⟩
    · rintro ⟨rfl, rfl⟩
      have hr1 : (v * s) / (v * s) = 1 := div_self (mul_pos hv hs).ne'
      simp [hxS_eq_one.mpr rfl, hxV_eq_one.mpr rfl, hr1]
      norm_num
  · -- Case 2: `p S_* > ξ V_*`
    have hrVS : 0 < (Vstar * s) / (v * Sstar) :=
      div_pos (mul_pos hV_pos hs) (mul_pos hv hS_pos)
    have hprod3 : (v / Vstar) * (s / Sstar)⁻¹ * ((Vstar * s) / (v * Sstar)) = 1 := by
      field_simp [hs.ne', hv.ne', hS_pos.ne', hV_pos.ne']
    obtain ⟨h3_nn, _⟩ := am_gm_three_pos hxV (inv_pos.mpr hxS) hrVS hprod3
    obtain ⟨h2R_nn, _⟩ := am_gm_two_pos hrVS
    have hcoeffS : 0 < (P.μ + P.β * Istar) * Sstar := by
      have : 0 ≤ P.β * Istar := mul_nonneg P.β_nonneg hI_pos.le
      nlinarith
    have hcoeff3 : 0 < P.p * Sstar - P.ξ * Vstar := sub_pos.mpr hgt
    have hcoeffξ : 0 ≤ P.ξ * Vstar := mul_nonneg P.ξ_nonneg hV_pos.le
    rw [endemicReactionDissip_case_gt hs.ne' hv.ne' hS_pos.ne' hV_pos.ne' h1']
    have ht1_nn : 0 ≤ P.μ * P.r * P.N * ((v / Vstar)⁻¹ + v / Vstar - 2) :=
      mul_nonneg hc2_pos.le h2V_nn
    have ht2_nn : 0 ≤ (P.μ + P.β * Istar) * Sstar * ((s / Sstar)⁻¹ + s / Sstar - 2) :=
      mul_nonneg hcoeffS.le h2S_nn
    have ht3_nn : 0 ≤ (P.p * Sstar - P.ξ * Vstar) *
        (v / Vstar + (s / Sstar)⁻¹ + (Vstar * s) / (v * Sstar) - 3) :=
      mul_nonneg hcoeff3.le h3_nn
    have ht4_nn :
        0 ≤ P.ξ * Vstar * (((Vstar * s) / (v * Sstar))⁻¹ + (Vstar * s) / (v * Sstar) - 2) :=
      mul_nonneg hcoeffξ h2R_nn
    refine ⟨by linarith only [ht1_nn, ht2_nn, ht3_nn, ht4_nn], ⟨fun h0 ↦ ?_, ?_⟩⟩
    · have ht1 : P.μ * P.r * P.N * ((v / Vstar)⁻¹ + v / Vstar - 2) = 0 := by
        linarith only [h0, ht1_nn, ht2_nn, ht3_nn, ht4_nn]
      have ht2 : (P.μ + P.β * Istar) * Sstar * ((s / Sstar)⁻¹ + s / Sstar - 2) = 0 := by
        linarith only [h0, ht1_nn, ht2_nn, ht3_nn, ht4_nn]
      exact ⟨hxS_eq_one.mp (h2S_eq.mp ((mul_eq_zero.mp ht2).resolve_left hcoeffS.ne')),
             hxV_eq_one.mp (h2V_eq.mp ((mul_eq_zero.mp ht1).resolve_left hc2_pos.ne'))⟩
    · rintro ⟨rfl, rfl⟩
      have hr1 : (v * s) / (v * s) = 1 := div_self (mul_pos hv hs).ne'
      simp [hxS_eq_one.mpr rfl, hxV_eq_one.mpr rfl, hr1]
      norm_num

/-- Nonnegativity of `endemicReactionDissip`. -/
theorem endemicReactionDissip_nonneg {P : Params} (hμ : 0 < P.μ) (hη : P.η = 0)
    {Sstar Vstar Istar Rstar s v : ℝ}
    (hE : IsUniformEndemicEq P Sstar Vstar Istar Rstar) (hs : 0 < s) (hv : 0 < v) :
    0 ≤ endemicReactionDissip P Sstar Vstar s v :=
  (endemicReactionDissip_nonneg_and_eq_zero_iff hμ hη hE hs hv).1

/-- Zero-dissipation characterization: `endemicReactionDissip P Sstar Vstar s v = 0` iff
`(s, v) = (Sstar, Vstar)`. -/
theorem endemicReactionDissip_eq_zero_iff {P : Params} (hμ : 0 < P.μ) (hη : P.η = 0)
    {Sstar Vstar Istar Rstar s v : ℝ}
    (hE : IsUniformEndemicEq P Sstar Vstar Istar Rstar) (hs : 0 < s) (hv : 0 < v) :
    endemicReactionDissip P Sstar Vstar s v = 0 ↔ s = Sstar ∧ v = Vstar :=
  (endemicReactionDissip_nonneg_and_eq_zero_iff hμ hη hE hs hv).2

/-- Time derivative of `endemicLyapunov` along a strictly positive reduced solution when
`\eta = 0` (Eqs. (2.10)–(2.11), `main.tex:454-464`). -/
theorem endemicLyapunov_hasDerivAt {V : Type*} [Fintype V] {P : Params} (hη : P.η = 0)
    {w : V → V → ℝ} {Sstar Vstar Istar Rstar : ℝ}
    (hE : IsUniformEndemicEq P Sstar Vstar Istar Rstar)
    {S V_ I : V → ℝ → ℝ} (hred : IsReducedSolution P w S V_ I)
    {t : ℝ} (ht : 0 ≤ t) (hSt : ∀ x : V, 0 < S x t) (hVt : ∀ x : V, 0 < V_ x t)
    (hIt : ∀ x : V, 0 < I x t) :
    HasDerivAt (fun r ↦ endemicLyapunov Sstar Vstar Istar (fun x ↦ S x r)
        (fun x ↦ V_ x r) (fun x ↦ I x r))
      ((∑ x : V, P.ε * (1 - Sstar / S x t) * graphLaplacian w (fun y ↦ S y t) x) +
       (∑ x : V, P.ε * (1 - Vstar / V_ x t) * graphLaplacian w (fun y ↦ V_ y t) x) +
       (∑ x : V, P.ε * (1 - Istar / I x t) * graphLaplacian w (fun y ↦ I y t) x) -
       ∑ x : V, endemicReactionDissip P Sstar Vstar (S x t) (V_ x t)) t := by
  have hsum : HasDerivAt (fun r ↦ endemicLyapunov Sstar Vstar Istar (fun x ↦ S x r)
        (fun x ↦ V_ x r) (fun x ↦ I x r))
      (∑ x : V, ((1 - Sstar / S x t) *
          reducedRhsS P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x +
        (1 - Vstar / V_ x t) * rhsV P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x +
        (1 - Istar / I x t) * rhsI P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x)) t := by
    simp only [endemicLyapunov]
    refine HasDerivAt.fun_sum fun x _ ↦ ?_
    obtain ⟨hS, hV, hI⟩ := hred t ht x
    exact (((hasDerivAt_gohVolterraTerm (hSt x)).comp t hS).add
      ((hasDerivAt_gohVolterraTerm (hVt x)).comp t hV)).add
      ((hasDerivAt_gohVolterraTerm (hIt x)).comp t hI)
  convert hsum using 1
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hreac := endemic_node_reaction_eq hη hE (hSt x).ne' (hVt x).ne' (hIt x).ne'
  rw [reducedRhsS_def, rhsV_def, rhsI_def, hη]
  linarith

/-- Nonpositivity of the time derivative of `endemicLyapunov` along any strictly positive reduced
solution when `\eta = 0`. -/
theorem endemicLyapunov_deriv_le_neg_dissip {V : Type*} [Fintype V] {P : Params} (hη : P.η = 0)
    {w : V → V → ℝ} (hw : IsGraphWeight w) {Sstar Vstar Istar Rstar : ℝ}
    (hE : IsUniformEndemicEq P Sstar Vstar Istar Rstar)
    {S V_ I : V → ℝ → ℝ} (hred : IsReducedSolution P w S V_ I)
    {t : ℝ} (ht : 0 ≤ t) (hSt : ∀ x : V, 0 < S x t) (hVt : ∀ x : V, 0 < V_ x t)
    (hIt : ∀ x : V, 0 < I x t) :
    ∃ d : ℝ,
      HasDerivAt (fun r ↦ endemicLyapunov Sstar Vstar Istar (fun x ↦ S x r)
        (fun x ↦ V_ x r) (fun x ↦ I x r)) d t ∧
      d ≤ -∑ x : V, endemicReactionDissip P Sstar Vstar (S x t) (V_ x t) := by
  obtain ⟨hS_pos, hV_pos, hI_pos, _⟩ := id hE
  refine ⟨_, endemicLyapunov_hasDerivAt hη hE hred ht hSt hVt hIt, ?_⟩
  have h1 := sum_one_sub_div_mul_graphLaplacian_nonpos hw hS_pos.le P.ε_nonneg hSt
  have h2 := sum_one_sub_div_mul_graphLaplacian_nonpos hw hV_pos.le P.ε_nonneg hVt
  have h3 := sum_one_sub_div_mul_graphLaplacian_nonpos hw hI_pos.le P.ε_nonneg hIt
  linarith

end EndemicLyapunov

/-! ### 3. Theorem 2.2(b): Global Asymptotic Stability of the Endemic Equilibrium -/

section EndemicStability

variable {V : Type*} [Fintype V]

/-- **Theorem 2.2(b)** (`main.tex:342`): when `\mu > 0`, `\eta = 0`, and
`\mathbf{E} = (S_*, V_*, I_*, R_*)` is a uniform endemic equilibrium (which exists uniquely
whenever `\mathcal{R}_0 > 1`), `\mathbf{E}` is both Lyapunov stable in the positive feasible
region and globally attractive: every solution `(S, V, I, R)` with `S(x, 0), V(x, 0), I(x, 0) > 0`,
`R(x, 0) ≥ 0`, and `S(x, 0) + V(x, 0) + I(x, 0) + R(x, 0) = N` converges to `(S_*, V_*, I_*, R_*)`
at every node `x ∈ V` as `t → +∞`. -/
theorem endemic_globallyAsymptoticallyStable_of_eta_zero {P : Params} (hμ : 0 < P.μ)
    (hη : P.η = 0) {w : V → V → ℝ} (hw : IsGraphWeight w)
    {Sstar Vstar Istar Rstar : ℝ} (hE : IsUniformEndemicEq P Sstar Vstar Istar Rstar) :
    -- (i) Uniform Lyapunov stability of E in the positive feasible region
    (∀ ε > 0, ∃ δ > 0, ∀ S V_ I R : V → ℝ → ℝ,
      IsFullSolution P w S V_ I R →
      (∀ x, 0 < S x 0 ∧ 0 < V_ x 0 ∧ 0 < I x 0 ∧ 0 ≤ R x 0) →
      (∀ x, S x 0 + V_ x 0 + I x 0 + R x 0 = P.N) →
      (∀ x, |S x 0 - Sstar| < δ ∧ |V_ x 0 - Vstar| < δ ∧ |I x 0 - Istar| < δ) →
      ∀ t ≥ 0, ∀ x : V,
        |S x t - Sstar| < ε ∧ |V_ x t - Vstar| < ε ∧ |I x t - Istar| < ε ∧
          |R x t - Rstar| < 3 * ε) ∧
    -- (ii) Global attractivity of E for strictly positive feasible initial data
    (∀ S V_ I R : V → ℝ → ℝ,
      IsFullSolution P w S V_ I R →
      (∀ x, 0 < S x 0 ∧ 0 < V_ x 0 ∧ 0 < I x 0 ∧ 0 ≤ R x 0) →
      (∀ x, S x 0 + V_ x 0 + I x 0 + R x 0 = P.N) →
      ∀ x : V,
        Tendsto (S x) atTop (𝓝 Sstar) ∧
        Tendsto (V_ x) atTop (𝓝 Vstar) ∧
        Tendsto (I x) atTop (𝓝 Istar) ∧
        Tendsto (R x) atTop (𝓝 Rstar)) := by
  obtain ⟨hS_pos, hV_pos, hI_pos, _⟩ := id hE
  have hsumE : Sstar + Vstar + Istar + Rstar = P.N := IsUniformEndemicEq.sum_eq_N hμ hE
  have hbeta_pos : 0 < P.β := by
    by_contra h
    have hβ0 : P.β = 0 := le_antisymm (not_lt.mp h) P.β_nonneg
    obtain ⟨_, _, _, _, _, _, h3, _⟩ := id hE
    simp [hβ0] at h3
    linarith [P.γ_nonneg]
  constructor
  · intro ε hε
    by_cases hV_empty : IsEmpty V
    · exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ _ _ x ↦ (hV_empty.false x).elim⟩
    · rw [not_isEmpty_iff] at hV_empty
      have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
      set ε' : ℝ := min ε (min (Sstar / 2) (min (Vstar / 2) (Istar / 2)))
      have hε' : 0 < ε' := lt_min hε (lt_min (half_pos hS_pos)
        (lt_min (half_pos hV_pos) (half_pos hI_pos)))
      have hε'_le : ε' ≤ ε := min_le_left _ _
      obtain ⟨cS, hcS, hcoercS⟩ := exists_gohVolterraTerm_ge_of_abs_sub_ge hS_pos hε'
        (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hS_pos))
      obtain ⟨cV, hcV, hcoercV⟩ := exists_gohVolterraTerm_ge_of_abs_sub_ge hV_pos hε'
        (lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          (half_lt_self hV_pos))
      obtain ⟨cI, hcI, hcoercI⟩ := exists_gohVolterraTerm_ge_of_abs_sub_ge hI_pos hε'
        (lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          (half_lt_self hI_pos))
      set B : ℝ := min cS (min cV cI)
      have hB : 0 < B := lt_min hcS (lt_min hcV hcI)
      have hcont_at : ∀ ustar : ℝ, 0 < ustar →
          ∃ δ > 0, ∀ u : ℝ, |u - ustar| < δ → gohVolterraTerm u ustar < B / (3 * Fintype.card V) :=
        fun ustar hustar ↦ by
          have hc := (hasDerivAt_gohVolterraTerm (ustar := ustar) hustar).continuousAt
          rw [Metric.continuousAt_iff] at hc
          obtain ⟨δ, hδ, hmap⟩ := hc (B / (3 * Fintype.card V)) (by positivity)
          refine ⟨δ, hδ, fun u hu ↦ ?_⟩
          have hm := hmap (by simpa [Real.dist_eq] using hu)
          rw [Real.dist_eq, gohVolterraTerm_self, sub_zero] at hm
          exact lt_of_abs_lt hm
      obtain ⟨δS, hδS, hmapS⟩ := hcont_at Sstar hS_pos
      obtain ⟨δV, hδV, hmapV⟩ := hcont_at Vstar hV_pos
      obtain ⟨δI, hδI, hmapI⟩ := hcont_at Istar hI_pos
      set δ : ℝ := min δS (min δV δI)
      have hδ : 0 < δ := lt_min hδS (lt_min hδV hδI)
      refine ⟨δ, hδ, fun S V_ I R hsol h0 hinit hclose t ht x ↦ ?_⟩
      have hred := isReducedSolution_of_isFullSolution hw hsol hinit
      have hpos := strictPos_of_isReducedSolution hw hred
        (fun y ↦ (h0 y).1) (fun y ↦ (h0 y).2.1) (fun y ↦ (h0 y).2.2.1)
        (fun y ↦ by linarith [hinit y, (h0 y).2.2.2])
      let L : ℝ → ℝ := fun s ↦
        endemicLyapunov Sstar Vstar Istar (fun y ↦ S y s) (fun y ↦ V_ y s) (fun y ↦ I y s)
      have hderiv := fun s (hs : 0 ≤ s) ↦ endemicLyapunov_deriv_le_neg_dissip hη hw hE hred hs
        (fun y ↦ (hpos s hs y).1) (fun y ↦ (hpos s hs y).2.1) (fun y ↦ (hpos s hs y).2.2)
      choose L' hLd hLle using hderiv
      have hL_cont : ContinuousOn L (Ici 0) := fun s hs ↦
        (hLd s hs).continuousAt.continuousWithinAt
      have hLt_le_L0 : L t ≤ L 0 := by
        have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
          (V := L) (V' := fun s ↦ if hs : 0 ≤ s then L' s hs else 0) (a := 0) (lam := 0)
          hL_cont
          (fun s hs ↦ by
            have hs0 : 0 ≤ s := mem_Ici.mp hs
            convert (hLd s hs0).hasDerivWithinAt (s := Ici s) using 1
            simp [hs0])
          (fun s hs ↦ by
            have hs0 : 0 ≤ s := mem_Ici.mp hs
            simp only [hs0, ↓reduceDIte]
            have hdiss_nn : 0 ≤ ∑ y : V,
                endemicReactionDissip P Sstar Vstar (S y s) (V_ y s) :=
              Finset.sum_nonneg fun y _ ↦ endemicReactionDissip_nonneg hμ hη hE
                (hpos s hs0 y).1 (hpos s hs0 y).2.1
            linarith [hLle s hs0])
          ht
        simpa using hgr
      have hL0_lt : L 0 < B := by
        have hnode0 : ∀ y : V, gohVolterraTerm (S y 0) Sstar +
            gohVolterraTerm (V_ y 0) Vstar + gohVolterraTerm (I y 0) Istar <
            B / Fintype.card V := fun y ↦ by
          obtain ⟨hc1, hc2, hc3⟩ := hclose y
          have hs1 := hmapS (S y 0) (hc1.trans_le (min_le_left _ _))
          have hs2 := hmapV (V_ y 0) (hc2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
          have hs3 := hmapI (I y 0) (hc3.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
          linarith [show B / (3 * Fintype.card V) + B / (3 * Fintype.card V) +
              B / (3 * Fintype.card V) = B / Fintype.card V by ring]
        calc L 0 < ∑ _y : V, (B / Fintype.card V) :=
              Finset.sum_lt_sum (fun y _ ↦ (hnode0 y).le)
                ⟨hV_empty.some, Finset.mem_univ _, hnode0 hV_empty.some⟩
          _ = B := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne']
      have hLt_lt : L t < B := hLt_le_L0.trans_lt hL0_lt
      have hterm_nn : ∀ y : V, 0 ≤ gohVolterraTerm (S y t) Sstar +
          gohVolterraTerm (V_ y t) Vstar + gohVolterraTerm (I y t) Istar := fun y ↦ by
        have := gohVolterraTerm_nonneg (hpos t ht y).1 hS_pos
        have := gohVolterraTerm_nonneg (hpos t ht y).2.1 hV_pos
        have := gohVolterraTerm_nonneg (hpos t ht y).2.2 hI_pos
        linarith
      have hx_le := Finset.single_le_sum (fun y _ ↦ hterm_nn y) (Finset.mem_univ x)
      have h1 := gohVolterraTerm_nonneg (hpos t ht x).1 hS_pos
      have h2 := gohVolterraTerm_nonneg (hpos t ht x).2.1 hV_pos
      have h3 := gohVolterraTerm_nonneg (hpos t ht x).2.2 hI_pos
      have hS_abs : |S x t - Sstar| < ε := by
        by_contra hnot; push Not at hnot
        have hge := hcoercS (S x t) (hpos t ht x).1 (hε'_le.trans hnot)
        have hleB : B ≤ cS := min_le_left _ _
        change ∑ y : V, _ < B at hLt_lt
        linarith
      have hV_abs : |V_ x t - Vstar| < ε := by
        by_contra hnot; push Not at hnot
        have hge := hcoercV (V_ x t) (hpos t ht x).2.1 (hε'_le.trans hnot)
        have hleB : B ≤ cV := (min_le_right _ _).trans (min_le_left _ _)
        change ∑ y : V, _ < B at hLt_lt
        linarith
      have hI_abs : |I x t - Istar| < ε := by
        by_contra hnot; push Not at hnot
        have hge := hcoercI (I x t) (hpos t ht x).2.2 (hε'_le.trans hnot)
        have hleB : B ≤ cI := (min_le_right _ _).trans (min_le_right _ _)
        change ∑ y : V, _ < B at hLt_lt
        linarith
      have hR_abs : |R x t - Rstar| < 3 * ε := by
        have htot := totalPop_eq_const hw hsol hinit t ht x
        have hReq : R x t - Rstar = -(S x t - Sstar) - (V_ x t - Vstar) - (I x t - Istar) := by
          linarith
        rw [hReq]
        calc |-(S x t - Sstar) - (V_ x t - Vstar) - (I x t - Istar)|
          _ ≤ |-(S x t - Sstar) - (V_ x t - Vstar)| + |I x t - Istar| := abs_sub _ _
          _ ≤ |-(S x t - Sstar)| + |V_ x t - Vstar| + |I x t - Istar| := by
              gcongr; exact abs_sub _ _
          _ = |S x t - Sstar| + |V_ x t - Vstar| + |I x t - Istar| := by rw [abs_neg]
          _ < ε + ε + ε := by linarith
          _ = 3 * ε := by ring
      exact ⟨hS_abs, hV_abs, hI_abs, hR_abs⟩
  · intro S V_ I R hsol h0 hinit
    have hred := isReducedSolution_of_isFullSolution hw hsol hinit
    have hpos := strictPos_of_isReducedSolution hw hred
      (fun y ↦ (h0 y).1) (fun y ↦ (h0 y).2.1) (fun y ↦ (h0 y).2.2.1)
      (fun y ↦ by linarith [hinit y, (h0 y).2.2.2])
    let x : ℝ → (V → ℝ) × (V → ℝ) × (V → ℝ) := fun t ↦
      (fun v ↦ S v t, fun v ↦ V_ v t, fun v ↦ I v t)
    let f : (V → ℝ) × (V → ℝ) × (V → ℝ) → (V → ℝ) × (V → ℝ) × (V → ℝ) := fun y ↦
      (reducedRhsS P w y.1 y.2.1 y.2.2, rhsV P w y.1 y.2.1 y.2.2, rhsI P w y.1 y.2.1 y.2.2)
    have hf_cont : Continuous f := by
      refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
      · refine continuous_pi fun v ↦ ?_
        simp only [reducedRhsS_def, graphLaplacian_apply]
        fun_prop
      · refine continuous_pi fun v ↦ ?_
        simp only [rhsV_def, graphLaplacian_apply]
        fun_prop
      · refine continuous_pi fun v ↦ ?_
        simp only [rhsI_def, graphLaplacian_apply]
        fun_prop
    have hx_deriv : ∀ t ≥ 0, HasDerivAt x (f (x t)) t := fun t ht ↦ by
      refine (hasDerivAt_pi.mpr fun v ↦ (hred t ht v).1).prodMk
        ((hasDerivAt_pi.mpr fun v ↦ (hred t ht v).2.1).prodMk
          (hasDerivAt_pi.mpr fun v ↦ (hred t ht v).2.2))
    set C₀ : ℝ :=
      endemicLyapunov Sstar Vstar Istar (fun v ↦ S v 0) (fun v ↦ V_ v 0) (fun v ↦ I v 0)
    have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun v _ ↦ by
      have := gohVolterraTerm_nonneg (h0 v).1 hS_pos
      have := gohVolterraTerm_nonneg (h0 v).2.1 hV_pos
      have := gohVolterraTerm_nonneg (h0 v).2.2.1 hI_pos
      linarith
    obtain ⟨Smin, Smax, hSmin_pos, hSmin_lt, _, hSmin_gt, hS_sub⟩ :=
      exists_gohVolterraTerm_sublevel_bounds hS_pos (by linarith : 0 ≤ C₀ + 1)
    obtain ⟨Vmin, Vmax, hVmin_pos, hVmin_lt, _, hVmin_gt, hV_sub⟩ :=
      exists_gohVolterraTerm_sublevel_bounds hV_pos (by linarith : 0 ≤ C₀ + 1)
    obtain ⟨Imin, Imax, hImin_pos, hImin_lt, _, hImin_gt, hI_sub⟩ :=
      exists_gohVolterraTerm_sublevel_bounds hI_pos (by linarith : 0 ≤ C₀ + 1)
    set δS : ℝ := Smin / 2
    set δV : ℝ := Vmin / 2
    set δI : ℝ := Imin / 2
    have hδS : 0 < δS := half_pos hSmin_pos
    have hδV : 0 < δV := half_pos hVmin_pos
    have hδI : 0 < δI := half_pos hImin_pos
    have hδS_lt : δS < Smin := half_lt_self hSmin_pos
    have hδV_lt : δV < Vmin := half_lt_self hVmin_pos
    have hδI_lt : δI < Imin := half_lt_self hImin_pos
    let V_lyap : (V → ℝ) × (V → ℝ) × (V → ℝ) → ℝ :=
      smoothEndemicLyapunov Sstar Vstar Istar δS δV δI
    let W_dissip : (V → ℝ) × (V → ℝ) × (V → ℝ) → ℝ := fun y ↦
      ∑ v : V, endemicReactionDissip P Sstar Vstar (max (y.1 v) δS) (max (y.2.1 v) δV)
    have hsum_cont : ∀ (g : V → ((V → ℝ) × (V → ℝ) × (V → ℝ)) → ℝ),
        (∀ v : V, Continuous (g v)) → Continuous fun y ↦ ∑ v : V, g v y := by
      intro g hg
      classical
      refine Finset.univ.induction_on continuous_const fun v s hv ih ↦ ?_
      simp only [Finset.sum_insert hv]
      exact (hg v).add ih
    have hV_cont : Continuous V_lyap := by
      refine hsum_cont _ fun v ↦ ?_
      have hc1 : Continuous (smoothGohVolterraTerm Sstar δS) :=
        continuous_iff_continuousAt.mpr fun u ↦
          (hasDerivAt_smoothGohVolterraTerm (ustar := Sstar) hδS u).continuousAt
      have hc2 : Continuous (smoothGohVolterraTerm Vstar δV) :=
        continuous_iff_continuousAt.mpr fun u ↦
          (hasDerivAt_smoothGohVolterraTerm (ustar := Vstar) hδV u).continuousAt
      have hc3 : Continuous (smoothGohVolterraTerm Istar δI) :=
        continuous_iff_continuousAt.mpr fun u ↦
          (hasDerivAt_smoothGohVolterraTerm (ustar := Istar) hδI u).continuousAt
      have hp3 : Continuous (fun y : (V → ℝ) × (V → ℝ) × (V → ℝ) ↦ y.2.2 v) := by fun_prop
      exact ((hc1.comp ((continuous_apply v).comp continuous_fst)).add
        (hc2.comp ((continuous_apply v).comp (continuous_fst.comp continuous_snd)))).add
        (hc3.comp hp3)
    have hW_cont : Continuous W_dissip := by
      refine hsum_cont _ fun v ↦ ?_
      have hmaxS : Continuous (fun y : (V → ℝ) × (V → ℝ) × (V → ℝ) ↦ max (y.1 v) δS) :=
        ((continuous_apply v).comp continuous_fst).max continuous_const
      have hmaxV : Continuous (fun y : (V → ℝ) × (V → ℝ) × (V → ℝ) ↦ max (y.2.1 v) δV) :=
        ((continuous_apply v).comp (continuous_fst.comp continuous_snd)).max continuous_const
      have hneS : ∀ y : (V → ℝ) × (V → ℝ) × (V → ℝ), max (y.1 v) δS ≠ 0 :=
        fun y ↦ (hδS.trans_le (le_max_right _ _)).ne'
      have hneV : ∀ y : (V → ℝ) × (V → ℝ) × (V → ℝ), max (y.2.1 v) δV ≠ 0 :=
        fun y ↦ (hδV.trans_le (le_max_right _ _)).ne'
      simp only [endemicReactionDissip_def]
      fun_prop (disch := assumption)
    have hW_nn : ∀ y : (V → ℝ) × (V → ℝ) × (V → ℝ), 0 ≤ W_dissip y := fun y ↦
      Finset.sum_nonneg fun v _ ↦ endemicReactionDissip_nonneg hμ hη hE
        (hδS.trans_le (le_max_right _ _)) (hδV.trans_le (le_max_right _ _))
    have hsub_props : ∀ y : (V → ℝ) × (V → ℝ) × (V → ℝ), V_lyap y ≤ C₀ + 1 →
        (∀ v : V, Smin ≤ y.1 v ∧ y.1 v ≤ Smax ∧ Vmin ≤ y.2.1 v ∧ y.2.1 v ≤ Vmax ∧
          Imin ≤ y.2.2 v ∧ y.2.2 v ≤ Imax) ∧
        V_lyap y = endemicLyapunov Sstar Vstar Istar y.1 y.2.1 y.2.2 := fun y hy ↦ by
      have hterm_nn : ∀ v : V, 0 ≤ smoothGohVolterraTerm Sstar δS (y.1 v) +
          smoothGohVolterraTerm Vstar δV (y.2.1 v) +
          smoothGohVolterraTerm Istar δI (y.2.2 v) := fun v ↦ by
        have := smoothGohVolterraTerm_nonneg hS_pos hδS (hδS_lt.le.trans hSmin_lt.le) (y.1 v)
        have := smoothGohVolterraTerm_nonneg hV_pos hδV (hδV_lt.le.trans hVmin_lt.le) (y.2.1 v)
        have := smoothGohVolterraTerm_nonneg hI_pos hδI (hδI_lt.le.trans hImin_lt.le) (y.2.2 v)
        linarith
      have hbounds : ∀ v : V, Smin ≤ y.1 v ∧ y.1 v ≤ Smax ∧ Vmin ≤ y.2.1 v ∧ y.2.1 v ≤ Vmax ∧
          Imin ≤ y.2.2 v ∧ y.2.2 v ≤ Imax := fun v ↦ by
        have hv_le := (Finset.single_le_sum (fun u _ ↦ hterm_nn u) (Finset.mem_univ v)).trans hy
        have h1 := smoothGohVolterraTerm_nonneg hS_pos hδS (hδS_lt.le.trans hSmin_lt.le) (y.1 v)
        have h2 := smoothGohVolterraTerm_nonneg hV_pos hδV (hδV_lt.le.trans hVmin_lt.le) (y.2.1 v)
        have h3 := smoothGohVolterraTerm_nonneg hI_pos hδI (hδI_lt.le.trans hImin_lt.le) (y.2.2 v)
        have hSlo := le_of_smoothGohVolterraTerm_le hS_pos hδS hδS_lt hSmin_lt.le hSmin_gt
          (by linarith)
        have hVlo := le_of_smoothGohVolterraTerm_le hV_pos hδV hδV_lt hVmin_lt.le hVmin_gt
          (by linarith)
        have hIlo := le_of_smoothGohVolterraTerm_le hI_pos hδI hδI_lt hImin_lt.le hImin_gt
          (by linarith)
        have hS_eq : smoothGohVolterraTerm Sstar δS (y.1 v) = gohVolterraTerm (y.1 v) Sstar := by
          simp [smoothGohVolterraTerm, hδS_lt.le.trans hSlo]
        have hV_eq :
            smoothGohVolterraTerm Vstar δV (y.2.1 v) = gohVolterraTerm (y.2.1 v) Vstar := by
          simp [smoothGohVolterraTerm, hδV_lt.le.trans hVlo]
        have hI_eq :
            smoothGohVolterraTerm Istar δI (y.2.2 v) = gohVolterraTerm (y.2.2 v) Istar := by
          simp [smoothGohVolterraTerm, hδI_lt.le.trans hIlo]
        exact ⟨hSlo, (hS_sub (y.1 v) (hSmin_pos.trans_le hSlo) (by linarith)).2,
               hVlo, (hV_sub (y.2.1 v) (hVmin_pos.trans_le hVlo) (by linarith)).2,
               hIlo, (hI_sub (y.2.2 v) (hImin_pos.trans_le hIlo) (by linarith)).2⟩
      refine ⟨hbounds, Finset.sum_congr rfl fun v _ ↦ ?_⟩
      obtain ⟨hSlo, _, hVlo, _, hIlo, _⟩ := hbounds v
      simp only [smoothGohVolterraTerm, hδS_lt.le.trans hSlo, hδV_lt.le.trans hVlo,
        hδI_lt.le.trans hIlo, ↓reduceIte]
    have hnode_le : ∀ (S' V' I' : V → ℝ) (v : V),
        (∀ u : V, 0 < S' u ∧ 0 < V' u ∧ 0 < I' u) →
        endemicLyapunov Sstar Vstar Istar S' V' I' ≤ C₀ + 1 →
        gohVolterraTerm (S' v) Sstar ≤ C₀ + 1 ∧
        gohVolterraTerm (V' v) Vstar ≤ C₀ + 1 ∧
        gohVolterraTerm (I' v) Istar ≤ C₀ + 1 := fun S' V' I' v hp hle ↦ by
      have h1 := gohVolterraTerm_nonneg (hp v).1 hS_pos
      have h2 := gohVolterraTerm_nonneg (hp v).2.1 hV_pos
      have h3 := gohVolterraTerm_nonneg (hp v).2.2 hI_pos
      have hsum : gohVolterraTerm (S' v) Sstar + gohVolterraTerm (V' v) Vstar +
          gohVolterraTerm (I' v) Istar ≤ endemicLyapunov Sstar Vstar Istar S' V' I' :=
        Finset.single_le_sum (f := fun u : V ↦ gohVolterraTerm (S' u) Sstar +
          gohVolterraTerm (V' u) Vstar + gohVolterraTerm (I' u) Istar) (fun u _ ↦ by
          have := gohVolterraTerm_nonneg (hp u).1 hS_pos
          have := gohVolterraTerm_nonneg (hp u).2.1 hV_pos
          have := gohVolterraTerm_nonneg (hp u).2.2 hI_pos
          linarith) (Finset.mem_univ v)
      exact ⟨by linarith, by linarith, by linarith⟩
    have hx0_eq : V_lyap (x 0) = C₀ := by
      dsimp only [V_lyap, smoothEndemicLyapunov, endemicLyapunov, x]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hb0 := hnode_le (fun u ↦ S u 0) (fun u ↦ V_ u 0) (fun u ↦ I u 0) v
        (fun u ↦ ⟨(h0 u).1, (h0 u).2.1, (h0 u).2.2.1⟩) (by dsimp [C₀]; linarith)
      have hSlo := (hS_sub (S v 0) (h0 v).1 hb0.1).1
      have hVlo := (hV_sub (V_ v 0) (h0 v).2.1 hb0.2.1).1
      have hIlo := (hI_sub (I v 0) (h0 v).2.2.1 hb0.2.2).1
      simp only [smoothGohVolterraTerm, hδS_lt.le.trans hSlo, hδV_lt.le.trans hVlo,
        hδI_lt.le.trans hIlo, ↓reduceIte]
    have hbdd : Bornology.IsBounded {y : (V → ℝ) × (V → ℝ) × (V → ℝ) |
        V_lyap y ≤ V_lyap (x 0)} := by
      rw [isBounded_iff_forall_norm_le]
      have hmax_nn : 0 ≤ max (max Smax Vmax) Imax := by
        have hSmax_pos : 0 < Smax :=
          hS_pos.trans_le (hS_sub Sstar hS_pos (by simp; linarith)).2
        exact le_trans hSmax_pos.le ((le_max_left _ _).trans (le_max_left _ _))
      refine ⟨max (max Smax Vmax) Imax, fun y hy ↦ ?_⟩
      obtain ⟨hb, _⟩ := hsub_props y (hy.trans (by linarith [hx0_eq]))
      simp only [Prod.norm_def, max_le_iff]
      refine ⟨pi_norm_le_iff_of_nonneg hmax_nn |>.mpr fun v ↦ ?_,
              pi_norm_le_iff_of_nonneg hmax_nn |>.mpr fun v ↦ ?_,
              pi_norm_le_iff_of_nonneg hmax_nn |>.mpr fun v ↦ ?_⟩
      · obtain ⟨hlo, hhi, _⟩ := hb v
        rw [Real.norm_eq_abs, abs_of_pos (hSmin_pos.trans_le hlo)]
        exact hhi.trans ((le_max_left _ _).trans (le_max_left _ _))
      · obtain ⟨_, _, hlo, hhi, _⟩ := hb v
        rw [Real.norm_eq_abs, abs_of_pos (hVmin_pos.trans_le hlo)]
        exact hhi.trans ((le_max_right _ _).trans (le_max_left _ _))
      · obtain ⟨_, _, _, _, hlo, hhi⟩ := hb v
        rw [Real.norm_eq_abs, abs_of_pos (hImin_pos.trans_le hlo)]
        exact hhi.trans (le_max_right _ _)
    have hL_raw := fun t (ht : 0 ≤ t) ↦ endemicLyapunov_deriv_le_neg_dissip hη hw hE hred ht
      (fun v ↦ (hpos t ht v).1) (fun v ↦ (hpos t ht v).2.1) (fun v ↦ (hpos t ht v).2.2)
    choose vd hvd_d hvd_le using hL_raw
    let L_raw : ℝ → ℝ := fun t ↦
      endemicLyapunov Sstar Vstar Istar (fun v ↦ S v t) (fun v ↦ V_ v t) (fun v ↦ I v t)
    have hL_raw_anti : AntitoneOn L_raw (Ici 0) := fun a ha _ _ hab ↦ by
      have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
        (V := L_raw) (V' := fun s ↦ if hs : 0 ≤ s then vd s hs else 0) (a := a) (lam := 0)
        (fun s hs ↦ (hvd_d s (ha.trans hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ by
          have hs0 : 0 ≤ s := ha.trans (mem_Ici.mp hs)
          convert (hvd_d s hs0).hasDerivWithinAt (s := Ici s) using 1
          simp [hs0])
        (fun s hs ↦ by
          have hs0 : 0 ≤ s := ha.trans (mem_Ici.mp hs)
          simp only [hs0, ↓reduceDIte]
          have hdiss_nn : 0 ≤ ∑ v : V,
              endemicReactionDissip P Sstar Vstar (S v s) (V_ v s) :=
            Finset.sum_nonneg fun v _ ↦ endemicReactionDissip_nonneg hμ hη hE
              (hpos s hs0 v).1 (hpos s hs0 v).2.1
          linarith [hvd_le s hs0])
        hab
      simpa using hgr
    have hVx_eq_raw : ∀ t ≥ 0, V_lyap (x t) = L_raw t := fun t ht ↦ by
      have hle : L_raw t ≤ C₀ + 1 :=
        (hL_raw_anti le_rfl ht ht).trans (by dsimp [L_raw, C₀]; linarith)
      dsimp only [V_lyap, smoothEndemicLyapunov, L_raw, endemicLyapunov, x]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hbt := hnode_le (fun u ↦ S u t) (fun u ↦ V_ u t) (fun u ↦ I u t) v
        (hpos t ht) hle
      have hSlo := (hS_sub (S v t) (hpos t ht v).1 hbt.1).1
      have hVlo := (hV_sub (V_ v t) (hpos t ht v).2.1 hbt.2.1).1
      have hIlo := (hI_sub (I v t) (hpos t ht v).2.2 hbt.2.2).1
      simp only [smoothGohVolterraTerm, hδS_lt.le.trans hSlo, hδV_lt.le.trans hVlo,
        hδI_lt.le.trans hIlo, ↓reduceIte]
    have hVd : ∀ t ≥ 0, HasDerivWithinAt (V_lyap ∘ x)
        (if ht : 0 ≤ t then vd t ht else 0) (Ici t) t := fun t ht ↦ by
      have hd := (hvd_d t ht).hasDerivWithinAt (s := Ici t)
      have heq : (V_lyap ∘ x) =ᶠ[𝓝[Ici t] t] L_raw := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
        exact hVx_eq_raw s (ht.trans hs)
      convert hd.congr_of_eventuallyEq heq (hVx_eq_raw t ht) using 1
      simp [ht]
    have hVd_le : ∀ t ≥ 0, (if ht : 0 ≤ t then vd t ht else 0) ≤ -W_dissip (x t) := fun t ht ↦ by
      simp only [ht, ↓reduceDIte]
      have hle : V_lyap (x t) ≤ C₀ + 1 := by
        rw [hVx_eq_raw t ht]
        exact (hL_raw_anti le_rfl ht ht).trans (by dsimp [L_raw, C₀]; linarith)
      obtain ⟨hb, _⟩ := hsub_props (x t) hle
      have hWeq : W_dissip (x t) =
          ∑ v : V, endemicReactionDissip P Sstar Vstar (S v t) (V_ v t) := by
        dsimp only [W_dissip, x]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        obtain ⟨hSlo, _, hVlo, _⟩ := hb v
        dsimp only [x] at hSlo hVlo
        simp only [max_eq_left (hδS_lt.le.trans hSlo), max_eq_left (hδV_lt.le.trans hVlo)]
      rw [hWeq]
      exact hvd_le t ht
    have hinv : ∀ z : ℝ → (V → ℝ) × (V → ℝ) × (V → ℝ),
        (∀ t ≥ 0, HasDerivAt z (f (z t)) t) →
        (∀ t ≥ 0, z t ∈ {y | V_lyap y ≤ V_lyap (x 0) ∧ W_dissip y = 0}) →
        ∀ t ≥ 0, z t = (fun _ ↦ Sstar, fun _ ↦ Vstar, fun _ ↦ Istar) := by
      intro z hz_deriv hz_in t ht
      have hSV_const : ∀ s ≥ 0, ∀ v : V, (z s).1 v = Sstar ∧ (z s).2.1 v = Vstar := fun s hs v ↦ by
        obtain ⟨hVle, hWeq0⟩ := hz_in s hs
        obtain ⟨hb, _⟩ := hsub_props (z s) (hVle.trans (by linarith [hx0_eq]))
        have hW_rewrite : W_dissip (z s) =
            ∑ u : V, endemicReactionDissip P Sstar Vstar ((z s).1 u) ((z s).2.1 u) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          obtain ⟨hSlo, _, hVlo, _⟩ := hb u
          simp [max_eq_left (hδS_lt.le.trans hSlo), max_eq_left (hδV_lt.le.trans hVlo)]
        rw [hW_rewrite] at hWeq0
        have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
          endemicReactionDissip_nonneg hμ hη hE (hSmin_pos.trans_le (hb u).1)
            (hVmin_pos.trans_le (hb u).2.2.1)).mp hWeq0 v (Finset.mem_univ v)
        exact (endemicReactionDissip_eq_zero_iff hμ hη hE (hSmin_pos.trans_le (hb v).1)
          (hVmin_pos.trans_le (hb v).2.2.1)).mp hv0
      ext v
      · exact (hSV_const t ht v).1
      · exact (hSV_const t ht v).2
      · have hI_pos_time : ∀ s > 0, (z s).2.2 v = Istar := fun s hs ↦ by
          have hd1 : HasDerivAt (fun r ↦ (z r).1 v)
              (reducedRhsS P w (z s).1 (z s).2.1 (z s).2.2 v) s :=
            (hasDerivAt_pi.mp ((ContinuousLinearMap.fst ℝ (V → ℝ)
              ((V → ℝ) × (V → ℝ))).hasFDerivAt.comp_hasDerivAt s (hz_deriv s hs.le))) v
          have hd0 : HasDerivAt (fun r ↦ (z r).1 v) 0 s := by
            have hev : (fun r ↦ (z r).1 v) =ᶠ[𝓝 s] (fun _ ↦ Sstar) := by
              filter_upwards [Ioi_mem_nhds hs] with r hr
              exact (hSV_const r hr.le v).1
            exact (hasDerivAt_const s Sstar).congr_of_eventuallyEq hev
          have hr0 : reducedRhsS P w (z s).1 (z s).2.1 (z s).2.2 v = 0 := hd1.unique hd0
          have hSf : (z s).1 = fun _ ↦ Sstar :=
            funext fun u ↦ (hSV_const s hs.le u).1
          have hVf : (z s).2.1 = fun _ ↦ Vstar :=
            funext fun u ↦ (hSV_const s hs.le u).2
          rw [hSf, hVf, reducedRhsS_def, graphLaplacian_const, Pi.zero_apply, mul_zero,
            zero_add, hη, zero_mul, add_zero] at hr0
          obtain ⟨_, _, _, _, h1, _, _, _⟩ := id hE
          rw [hη, zero_mul, add_zero] at h1
          have hd2 : P.β * Sstar * (Istar - (z s).2.2 v) = 0 := by linarith
          have := (mul_eq_zero.mp hd2).resolve_left (mul_pos hbeta_pos hS_pos).ne'
          linarith
        rcases ht.eq_or_lt with rfl | htp
        · have hcont_I : ContinuousAt (fun s ↦ (z s).2.2 v) 0 :=
            ContinuousAt.comp
              (g := fun y : (V → ℝ) × (V → ℝ) × (V → ℝ) ↦ y.2.2 v)
              (((continuous_apply v).comp (continuous_snd.comp continuous_snd)).continuousAt)
              (hz_deriv 0 le_rfl).continuousAt
          have hlim1 : Tendsto (fun s ↦ (z s).2.2 v) (𝓝[>] (0 : ℝ)) (𝓝 ((z 0).2.2 v)) :=
            hcont_I.tendsto.mono_left nhdsWithin_le_nhds
          have hlim2 : Tendsto (fun s ↦ (z s).2.2 v) (𝓝[>] (0 : ℝ)) (𝓝 Istar) :=
            tendsto_const_nhds.congr' (by
              filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
              exact (hI_pos_time s hs).symm)
          exact tendsto_nhds_unique hlim1 hlim2
        · exact hI_pos_time t htp
    have hx_lim := ODE.tendsto_of_lasalle_of_isBounded hf_cont hx_deriv hV_cont hbdd
      hW_cont hW_nn hVd hVd_le hinv
    intro v
    have hS_lim : Tendsto (S v) atTop (𝓝 Sstar) :=
      ((continuous_apply v).comp continuous_fst).continuousAt.tendsto.comp hx_lim
    have hV_lim : Tendsto (V_ v) atTop (𝓝 Vstar) :=
      ((continuous_apply v).comp (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp
        hx_lim
    have hI_lim : Tendsto (I v) atTop (𝓝 Istar) :=
      ((continuous_apply v).comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp
        hx_lim
    have hR_lim : Tendsto (R v) atTop (𝓝 Rstar) := by
      have hev : ∀ᶠ t in atTop, R v t = P.N - S v t - V_ v t - I v t := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        linarith [totalPop_eq_const hw hsol hinit t ht v]
      have hlim : Tendsto (fun t ↦ P.N - S v t - V_ v t - I v t) atTop
          (𝓝 (P.N - Sstar - Vstar - Istar)) :=
        ((tendsto_const_nhds.sub hS_lim).sub hV_lim).sub hI_lim
      rw [show P.N - Sstar - Vstar - Istar = Rstar by linarith] at hlim
      exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
    exact ⟨hS_lim, hV_lim, hI_lim, hR_lim⟩

/-- **Connected-graph single-source seeding extension of Theorem 2.2(b)**: on a connected finite
weighted graph (`(supportGraph w hw).Connected`), any nonnegative initial state summing to `N`
with at least one initially infected vertex (`∃ x₀, 0 < I x₀ 0`) becomes strictly positive in
`(S, V, I)` for all `t > 0` and converges globally to the unique endemic equilibrium
`\mathbf{E} = (S_*, V_*, I_*, R_*)` when `\eta = 0` and `\mathcal{R}_0 > 1`. -/
theorem endemic_tendsto_of_connected_of_exists_I_pos {P : Params} (hμ : 0 < P.μ)
    (hη : P.η = 0) {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected)
    {Sstar Vstar Istar Rstar : ℝ} (hE : IsUniformEndemicEq P Sstar Vstar Istar Rstar)
    {S V_ I R : V → ℝ → ℝ} (hsol : IsFullSolution P w S V_ I R)
    (h0 : ∀ x, 0 ≤ S x 0 ∧ 0 ≤ V_ x 0 ∧ 0 ≤ I x 0 ∧ 0 ≤ R x 0)
    (hinit : ∀ x, S x 0 + V_ x 0 + I x 0 + R x 0 = P.N)
    (hI_seed : ∃ x₀ : V, 0 < I x₀ 0) :
    ∀ x : V,
      Tendsto (S x) atTop (𝓝 Sstar) ∧
      Tendsto (V_ x) atTop (𝓝 Vstar) ∧
      Tendsto (I x) atTop (𝓝 Istar) ∧
      Tendsto (R x) atTop (𝓝 Rstar) := by
  have hred := isReducedSolution_of_isFullSolution hw hsol hinit
  have hnn := nonneg_of_isFullSolution hw hsol
    (fun y ↦ (h0 y).1) (fun y ↦ (h0 y).2.1) (fun y ↦ (h0 y).2.2.1) (fun y ↦ (h0 y).2.2.2)
  have hbd := le_totalPop_of_isFullSolution hw hsol
    (fun y ↦ (h0 y).1) (fun y ↦ (h0 y).2.1) (fun y ↦ (h0 y).2.2.1) (fun y ↦ (h0 y).2.2.2) hinit
  -- Helper 1: if `u ≥ 0` solves `u'(x, s) ≥ ε Δ u(x, s) - C u(x, s) + c₀` with `c₀ > 0`,
  -- then `u(x, t) > 0` for every `t > 0` and every `x : V`.
  have hpos_of_inflow : ∀ {u : V → ℝ → ℝ} {C c₀ : ℝ}, 0 < c₀ →
      (∀ t ≥ 0, ∀ x : V, ∃ d : ℝ, HasDerivAt (u x) d t ∧
        P.ε * graphLaplacian w (fun y ↦ u y t) x - C * u x t + c₀ ≤ d) →
      (∀ t ≥ 0, ∀ x : V, 0 ≤ u x t) → ∀ x : V, ∀ t > 0, 0 < u x t := by
    intro u C c₀ hc₀ hderiv hunn x t ht
    set deg : ℝ := ∑ y : V, w x y
    set K : ℝ := C + P.ε * deg
    have hderiv_ge : ∀ s ≥ 0, ∃ d : ℝ, HasDerivAt (u x) d s ∧ -K * u x s + c₀ ≤ d := by
      intro s hs
      obtain ⟨d, hd, hle⟩ := hderiv s hs x
      refine ⟨d, hd, ?_⟩
      have hlap_ge : -deg * u x s ≤ graphLaplacian w (fun y ↦ u y s) x := by
        rw [graphLaplacian_apply]
        have hterm : ∑ y : V, w x y * (u y s - u x s) =
            (∑ y : V, w x y * u y s) - deg * u x s := by
          dsimp [deg]
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [hterm]
        have hpos_sum : 0 ≤ ∑ y : V, w x y * u y s :=
          Finset.sum_nonneg fun y _ ↦ mul_nonneg (hw.nonneg x y) (hunn s hs y)
        linarith
      have := mul_le_mul_of_nonneg_left hlap_ge P.ε_nonneg
      dsimp [K]
      linarith
    let g : ℝ → ℝ := fun s ↦ Real.exp (K * s) * u x s
    have hg_mono : StrictMonoOn g (Ici 0) := by
      have hcont : ContinuousOn g (Ici 0) := fun s hs ↦ by
        obtain ⟨_, hd, _⟩ := hderiv_ge s hs
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
          hd.continuousAt).continuousWithinAt
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hcont (f' := fun s ↦
        Real.exp (K * s) * (deriv (u x) s + K * u x s)) ?_ ?_
      · intro s hs
        obtain ⟨d, hd, _⟩ := hderiv_ge s (interior_subset hs)
        rw [hd.deriv]
        have hexp : HasDerivAt (fun r ↦ Real.exp (K * r)) (Real.exp (K * s) * K) s := by
          simpa using ((hasDerivAt_id s).const_mul K).exp
        have hmul := hexp.mul hd
        exact (by convert hmul using 1; ring :
          HasDerivAt g (Real.exp (K * s) * (d + K * u x s)) s).hasDerivWithinAt
      · intro s hs
        obtain ⟨d, hd, hle⟩ := hderiv_ge s (interior_subset hs)
        rw [hd.deriv]
        exact mul_pos (Real.exp_pos _) (by linarith)
    have hgt : g 0 < g t := hg_mono le_rfl ht.le ht
    have hg0 : 0 ≤ g 0 := by simpa [g] using hunn 0 le_rfl x
    exact pos_of_mul_pos_right (hg0.trans_lt hgt) (Real.exp_pos _).le
  have hS1_pos : ∀ x : V, 0 < S x 1 := fun x ↦
    hpos_of_inflow (C := P.μ + P.p + P.β * P.N)
      (c₀ := P.μ * (1 - P.r) * P.N)
      (mul_pos (mul_pos hμ P.one_sub_r_pos) P.N_pos)
      (fun t ht y ↦ by
        obtain ⟨hS, _, _⟩ := hred t ht y
        obtain ⟨hSnn, hVnn, hInn, _⟩ := hnn t ht y
        obtain ⟨_, _, hIN, _⟩ := hbd t ht y
        refine ⟨_, hS, ?_⟩
        rw [reducedRhsS_def, hη, zero_mul, add_zero]
        have h1 : 0 ≤ P.ξ * V_ y t := mul_nonneg P.ξ_nonneg hVnn
        have h2 : P.β * S y t * I y t ≤ P.β * P.N * S y t := by
          have := mul_le_mul_of_nonneg_left hIN (mul_nonneg P.β_nonneg hSnn)
          linarith
        linarith)
      (fun t ht y ↦ (hnn t ht y).1) x 1 zero_lt_one
  have hV1_pos : ∀ x : V, 0 < V_ x 1 := fun x ↦
    hpos_of_inflow (C := P.μ + P.ξ + P.β * P.σ * P.N)
      (c₀ := P.μ * P.r * P.N)
      (mul_pos (mul_pos hμ P.r_pos) P.N_pos)
      (fun t ht y ↦ by
        obtain ⟨_, hV, _⟩ := hred t ht y
        obtain ⟨hSnn, hVnn, hInn, _⟩ := hnn t ht y
        obtain ⟨_, _, hIN, _⟩ := hbd t ht y
        refine ⟨_, hV, ?_⟩
        rw [rhsV_def]
        have h1 : 0 ≤ P.p * S y t := mul_nonneg P.p_nonneg hSnn
        have h2 : P.β * P.σ * V_ y t * I y t ≤ P.β * P.σ * P.N * V_ y t := by
          have := mul_le_mul_of_nonneg_left hIN
            (mul_nonneg (mul_nonneg P.β_nonneg P.σ_nonneg) hVnn)
          linarith
        linarith)
      (fun t ht y ↦ (hnn t ht y).2.1) x 1 zero_lt_one
  -- Helper 2: `I(x, t) > 0` for all `t > 0` and all `x : V` by walk induction from `x₀`.
  obtain ⟨x₀, hx₀_pos⟩ := hI_seed
  have hI_x₀_pos : ∀ t > 0, 0 < I x₀ t := by
    set deg₀ : ℝ := ∑ y : V, w x₀ y
    set K₀ : ℝ := (P.μ + P.γ) + P.ε * deg₀
    let g₀ : ℝ → ℝ := fun s ↦ Real.exp (K₀ * s) * I x₀ s
    have hg₀_mono : MonotoneOn g₀ (Ici 0) := by
      have hcont : ContinuousOn g₀ (Ici 0) := fun s hs ↦ by
        obtain ⟨_, _, hI⟩ := hred s hs x₀
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
          hI.continuousAt).continuousWithinAt
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont (f' := fun s ↦
        Real.exp (K₀ * s) *
          (rhsI P w (fun y ↦ S y s) (fun y ↦ V_ y s) (fun y ↦ I y s) x₀ + K₀ * I x₀ s)) ?_ ?_
      · intro s hs
        obtain ⟨_, _, hI⟩ := hred s (interior_subset hs) x₀
        have hexp : HasDerivAt (fun r ↦ Real.exp (K₀ * r)) (Real.exp (K₀ * s) * K₀) s := by
          simpa using ((hasDerivAt_id s).const_mul K₀).exp
        exact (by convert hexp.mul hI using 1; ring :
          HasDerivAt g₀ (Real.exp (K₀ * s) *
            (rhsI P w (fun y ↦ S y s) (fun y ↦ V_ y s) (fun y ↦ I y s) x₀ + K₀ * I x₀ s))
            s).hasDerivWithinAt
      · intro s hs
        have hs0 : 0 ≤ s := interior_subset hs
        obtain ⟨hSnn, hVnn, hInn, _⟩ := hnn s hs0 x₀
        have hlap_ge : -deg₀ * I x₀ s ≤ graphLaplacian w (fun y ↦ I y s) x₀ := by
          rw [graphLaplacian_apply]
          have hterm : ∑ y : V, w x₀ y * (I y s - I x₀ s) =
              (∑ y : V, w x₀ y * I y s) - deg₀ * I x₀ s := by
            dsimp [deg₀]
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          rw [hterm]
          have hpos_sum : 0 ≤ ∑ y : V, w x₀ y * I y s :=
            Finset.sum_nonneg fun y _ ↦ mul_nonneg (hw.nonneg x₀ y) (hnn s hs0 y).2.2.1
          linarith
        have h1 : 0 ≤ P.β * S x₀ s * I x₀ s := mul_nonneg (mul_nonneg P.β_nonneg hSnn) hInn
        have h2 : 0 ≤ P.β * P.σ * V_ x₀ s * I x₀ s :=
          mul_nonneg (mul_nonneg (mul_nonneg P.β_nonneg P.σ_nonneg) hVnn) hInn
        have h3 := mul_le_mul_of_nonneg_left hlap_ge P.ε_nonneg
        rw [graphLaplacian_apply] at h3
        rw [rhsI_def]
        dsimp [K₀]
        exact mul_nonneg (Real.exp_pos _).le (by linarith)
    intro t ht
    have hge : g₀ 0 ≤ g₀ t := hg₀_mono le_rfl ht.le ht.le
    have hg0 : 0 < g₀ 0 := by simpa [g₀] using hx₀_pos
    exact pos_of_mul_pos_right (hg0.trans_le hge) (Real.exp_pos _).le
  have hI_adj_step : ∀ {a b : V}, (supportGraph w hw).Adj a b →
      (∀ t > 0, 0 < I a t) → ∀ t > 0, 0 < I b t := by
    intro a b hadj ha_pos t ht
    rcases (hnn t ht.le b).2.2.1.eq_or_lt with hb0 | hb_pos
    · exfalso
      obtain ⟨_, _, hI⟩ := hred t ht.le b
      set d := rhsI P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) b
      have hd_le : d ≤ 0 := by
        have hslope : Tendsto (slope (I b) t) (𝓝[<] t) (𝓝 d) :=
          (hasDerivAt_iff_tendsto_slope.mp hI).mono_left
            (nhdsWithin_mono t (fun _ (hs : _ < t) ↦ hs.ne))
        refine le_of_tendsto hslope ?_
        filter_upwards [Ioo_mem_nhdsLT ht] with s hs
        rw [slope_def_field, ← hb0, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (hnn s hs.1.le b).2.2.1 (sub_nonpos.mpr hs.2.le)
      have hd_ge : 0 ≤ d := by
        have hslope : Tendsto (slope (I b) t) (𝓝[>] t) (𝓝 d) :=
          (hasDerivAt_iff_tendsto_slope.mp hI).mono_left
            (nhdsWithin_mono t (fun _ (hs : t < _) ↦ hs.ne'))
        refine ge_of_tendsto hslope ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
        rw [slope_def_field, ← hb0, sub_zero]
        exact div_nonneg (hnn s (ht.le.trans hs.le) b).2.2.1 (sub_nonneg.mpr hs.le)
      have hw_ba : 0 < w b a := by
        rw [hw.symm b a]
        exact (supportGraph_adj w hw a b).mp hadj
      have hd_pos : 0 < d := by
        dsimp [d]
        rw [rhsI_def, graphLaplacian_apply]
        simp only [← hb0, mul_zero, add_zero, sub_zero]
        have hterm_pos : 0 < w b a * I a t := mul_pos hw_ba (ha_pos t ht)
        have hsum_pos : 0 < ∑ y : V, w b y * I y t :=
          Finset.sum_pos' (fun y _ ↦ mul_nonneg (hw.nonneg b y) (hnn t ht.le y).2.2.1)
            ⟨a, Finset.mem_univ a, hterm_pos⟩
        exact mul_pos P.ε_pos hsum_pos
      linarith
    · exact hb_pos
  have hI1_pos : ∀ x : V, 0 < I x 1 := fun x ↦ by
    obtain ⟨p⟩ := hconn x₀ x
    have hwalk : ∀ {u v : V}, (supportGraph w hw).Walk u v →
        (∀ t > 0, 0 < I u t) → ∀ t > 0, 0 < I v t := by
      intro u v q
      induction q with
      | nil => exact fun hu ↦ hu
      | @cons a b c hadj _ ih =>
          exact fun ha ↦ ih (hI_adj_step hadj ha)
    exact hwalk p hI_x₀_pos 1 zero_lt_one
  -- Time-shift by `1` to apply Theorem 2.2(b) on strictly positive feasible initial data.
  let S₁ : V → ℝ → ℝ := fun x s ↦ S x (s + 1)
  let V₁ : V → ℝ → ℝ := fun x s ↦ V_ x (s + 1)
  let I₁ : V → ℝ → ℝ := fun x s ↦ I x (s + 1)
  let R₁ : V → ℝ → ℝ := fun x s ↦ R x (s + 1)
  have hsol₁ : IsFullSolution P w S₁ V₁ I₁ R₁ := fun s hs x ↦ by
    obtain ⟨hS, hV, hI, hR⟩ := hsol (s + 1) (by linarith) x
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ((hS.comp s ((hasDerivAt_id s).add_const (1 : ℝ))).congr_deriv (by ring) :
        HasDerivAt (S x ∘ fun r ↦ r + 1) _ s)
    · exact ((hV.comp s ((hasDerivAt_id s).add_const (1 : ℝ))).congr_deriv (by ring) :
        HasDerivAt (V_ x ∘ fun r ↦ r + 1) _ s)
    · exact ((hI.comp s ((hasDerivAt_id s).add_const (1 : ℝ))).congr_deriv (by ring) :
        HasDerivAt (I x ∘ fun r ↦ r + 1) _ s)
    · exact ((hR.comp s ((hasDerivAt_id s).add_const (1 : ℝ))).congr_deriv (by ring) :
        HasDerivAt (R x ∘ fun r ↦ r + 1) _ s)
  have hpos₁ : ∀ x : V, 0 < S₁ x 0 ∧ 0 < V₁ x 0 ∧ 0 < I₁ x 0 ∧ 0 ≤ R₁ x 0 := fun x ↦ by
    dsimp [S₁, V₁, I₁, R₁]; simp only [zero_add]
    exact ⟨hS1_pos x, hV1_pos x, hI1_pos x, (hnn 1 zero_le_one x).2.2.2⟩
  have hinit₁ : ∀ x : V, S₁ x 0 + V₁ x 0 + I₁ x 0 + R₁ x 0 = P.N := fun x ↦ by
    dsimp [S₁, V₁, I₁, R₁]; simp only [zero_add]
    exact totalPop_eq_const hw hsol hinit 1 zero_le_one x
  have hlim₁ := (endemic_globallyAsymptoticallyStable_of_eta_zero hμ hη hw hE).2
    S₁ V₁ I₁ R₁ hsol₁ hpos₁ hinit₁
  have hshift : Tendsto (fun t : ℝ ↦ t - 1) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  intro x
  obtain ⟨hS1, hV1, hI1, hR1⟩ := hlim₁ x
  have hcompS : Tendsto (fun t : ℝ ↦ S x ((t - 1) + 1)) atTop (𝓝 Sstar) := hS1.comp hshift
  have hcompV : Tendsto (fun t : ℝ ↦ V_ x ((t - 1) + 1)) atTop (𝓝 Vstar) := hV1.comp hshift
  have hcompI : Tendsto (fun t : ℝ ↦ I x ((t - 1) + 1)) atTop (𝓝 Istar) := hI1.comp hshift
  have hcompR : Tendsto (fun t : ℝ ↦ R x ((t - 1) + 1)) atTop (𝓝 Rstar) := hR1.comp hshift
  simp only [sub_add_cancel] at hcompS hcompV hcompI hcompR
  exact ⟨hcompS, hcompV, hcompI, hcompR⟩

end EndemicStability

/-! ### 4. Section 3 Numerical Parameter Regime Verification (Figures 6 and 7) -/

section NumericalRegimes

/-- Parameter set from Section 3, Figure 6 (`main.tex:560-572`, named `fig5Params`):
`N = 10000`, `r = 0.01`, `μ = 0.001`, `p = 0.002`, `β = 0.095 / N`, `ξ = 0.02`, `η = 0.03`,
`σ = 0.01`, `γ = 0.11`, `ε = 0.05`. -/
@[expose] noncomputable def fig5Params : Params where
  N := 10000
  r := 1 / 100
  μ := 1 / 1000
  p := 2 / 1000
  β := (95 / 1000) / 10000
  ξ := 2 / 100
  η := 3 / 100
  σ := 1 / 100
  γ := 11 / 100
  ε := 5 / 100
  N_pos := by norm_num
  r_pos := by norm_num
  r_lt_one := by norm_num
  μ_nonneg := by norm_num
  p_nonneg := by norm_num
  p_le_one := by norm_num
  β_nonneg := by norm_num
  ξ_nonneg := by norm_num
  η_nonneg := by norm_num
  σ_nonneg := by norm_num
  σ_le_one := by norm_num
  γ_nonneg := by norm_num
  ε_pos := by norm_num
  ε_le_one := by norm_num

/-- Figure 6 parameters (`fig5Params`) satisfy `0 < μ`, `\mathcal{R}_0 < 1`, and
`\beta N < \mu + \gamma`, placing Figure 6 in the globally asymptotically stable disease-free
regime even with `\eta = 0.03 > 0`. -/
theorem fig5Params_beta_N_lt :
    0 < fig5Params.μ ∧ basicReproNum fig5Params < 1 ∧
      fig5Params.β * fig5Params.N < fig5Params.μ + fig5Params.γ := by
  refine ⟨by dsimp [fig5Params]; norm_num, ?_, ?_⟩
  · rw [basicReproNum_eq]; dsimp [fig5Params]; norm_num
  · dsimp [fig5Params]; norm_num

/-- Parameter set from Section 3, Figure 7 (`main.tex:573-585`, named `fig6Params`):
`N = 10000`, `r = 0.01`, `μ = 0.001`, `p = 0.002`, `β = 0.65 / N`, `ξ = 0.02`, `η = 0`,
`σ = 0.01`, `γ = 0.11`, `ε = 0.05`. -/
@[expose] noncomputable def fig6Params : Params where
  N := 10000
  r := 1 / 100
  μ := 1 / 1000
  p := 2 / 1000
  β := (65 / 100) / 10000
  ξ := 2 / 100
  η := 0
  σ := 1 / 100
  γ := 11 / 100
  ε := 5 / 100
  N_pos := by norm_num
  r_pos := by norm_num
  r_lt_one := by norm_num
  μ_nonneg := by norm_num
  p_nonneg := by norm_num
  p_le_one := by norm_num
  β_nonneg := by norm_num
  ξ_nonneg := by norm_num
  η_nonneg := by norm_num
  σ_nonneg := by norm_num
  σ_le_one := by norm_num
  γ_nonneg := by norm_num
  ε_pos := by norm_num
  ε_le_one := by norm_num

/-- Figure 7 (`fig6Params`) has `0 < μ`, `\eta = 0`, and `5 < \mathcal{R}_0 < 6` (`≈ 5.35`),
placing it in the globally asymptotically stable endemic regime of Theorem 2.2(b). -/
theorem fig6Params_R0_gt_one :
    0 < fig6Params.μ ∧ fig6Params.η = 0 ∧
      1 < basicReproNum fig6Params ∧ 5 < basicReproNum fig6Params ∧
      basicReproNum fig6Params < 6 := by
  refine ⟨by dsimp [fig6Params]; norm_num, by dsimp [fig6Params], ?_⟩
  rw [basicReproNum_eq]
  dsimp [fig6Params]
  norm_num

end NumericalRegimes

end Papers.arxiv_2503_17529
