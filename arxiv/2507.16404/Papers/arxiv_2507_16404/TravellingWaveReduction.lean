module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Anglada Lloveras, M. Aguareles, E.
   Barrabés, "Analysis of travelling wave equations in sorption processes", arXiv:2507.16404
   (v3), https://arxiv.org/abs/2507.16404. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16404.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Travelling-Wave Reduction, Rankine–Hugoniot Velocity, and Second-Order ODE

Formalization of the travelling-wave reduction in Section 3 (`\label{sec:trav}`, lines 336–414)
and the dimensional wave-speed bound of Section 5 (line 650) of J. Anglada Lloveras,
M. Aguareles, and E. Barrabés, *Analysis of travelling-wave equations in sorption processes*
(`arXiv:2507.16404v3`):

1. **Travelling-wave ansatz (`\eqref{eq:TW}`, `\eqref{eq:F}`, `\eqref{eq:G}`)**: similarity
   coordinate `η = x - x_f - v * (t - t_f)` and verification that every solution `(F, G)` of the
   coupled ODE system produces a global solution `(c, q)` of the non-dimensional PDE system.
2. **Asymptotic equilibrium relations and Rankine–Hugoniot speed (`\eqref{eq:TW_BC}`,
   `\eqref{eq:F0Finf}`, `\eqref{eq:vF0Finf}`, `\eqref{eq:G_inf}`, `\label{eq:v}`)**: derivation of
   the upstream/downstream isotherm relations and the wave speed `v = (F₀ - F_inf) /
   (G₀ - G_inf + Da * (F₀ - F_inf))`, specializing to `v = 1 / (q_e + Da)` when `(F₀, G₀) =
   (1, q_e)` and `(F_inf, G_inf) = (0, 0)`, together with `v_dim = u_in * Da / (q_e + Da) < u_in`.
3. **Elimination of `G` and reduction to the second-order ODE (`\eqref{eq:GF}`,
   `\eqref{eq:ODE2n}`, `\eqref{eq:fullODE}`)**: conservation law along `\eqref{eq:F}` yielding
   `G(η) = q_e * F(η) - Pe⁻¹ * (q_e + Da) * F'(η)`, exact equivalence with the second-order ODE
   `\eqref{eq:ODE2n}`, and verification that `F ≡ 0` and `F ≡ 1` are constant equilibria.

## Main declarations

* `Papers.«arxiv-2507.16404».similarityVar`, `Papers.«arxiv-2507.16404».IsTravellingWaveSystemSol`,
  `Papers.«arxiv-2507.16404».isNonDimPDESol_of_isTravellingWaveSol`
* `Papers.«arxiv-2507.16404».HasTravellingWaveAsymptotics`,
  `Papers.«arxiv-2507.16404».asymptotic_equilibrium_relations`,
  `Papers.«arxiv-2507.16404».downstream_clean_iff_fresh`,
  `Papers.«arxiv-2507.16404».travellingWaveSpeed_general`,
  `Papers.«arxiv-2507.16404».travellingWaveSpeed`,
  `Papers.«arxiv-2507.16404».dimensionalWaveSpeed_lt_u_in`
* `Papers.«arxiv-2507.16404».coupledProfileG`,
  `Papers.«arxiv-2507.16404».eq_coupledProfileG_of_isTravellingWaveSystemSol`,
  `Papers.«arxiv-2507.16404».IsSecondOrderTravellingWaveSol`,
  `Papers.«arxiv-2507.16404».isTravellingWaveSystemSol_iff_isSecondOrderTravellingWaveSol`,
  `Papers.«arxiv-2507.16404».isSecondOrderTravellingWaveSol_const_zero`,
  `Papers.«arxiv-2507.16404».isSecondOrderTravellingWaveSol_const_one`

## Source correspondence

- `main.tex` (`arXiv:2507.16404v3`), `\label{sec:trav}`,
  `\label{eq:TW}`, `\label{eq:F}`, `\label{eq:G}`, `\label{eq:TW_BC}`, `\label{eq:F0Finf}`,
  `\label{eq:vF0Finf}`, `\label{eq:G_inf}`, `\label{eq:v}`, `\label{eq:GF}`,
  `\label{eq:fullODE}`, `\label{eq:ODE2n}`, `\label{eq:BC_F}`, and line 650.
-/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2507_16404

/-! ### 1. Similarity Variable and Coupled Travelling-Wave System -/

section CoupledSystem

/-- Travelling-wave similarity coordinate `η = x - x_f - v * (t - t_f)` (line 345). -/
def similarityVar (x_f t_f v x t : ℝ) : ℝ :=
  x - x_f - v * (t - t_f)

/-- Classical solution predicate for the coupled travelling-wave ODE system
`\eqref{eq:F}`–`\eqref{eq:G}` on `ℝ`:
`(1 - v * Da) * F' = Pe⁻¹ * F'' + v * G'` and
`-v * G' = α * F ^ m * (1 - G) ^ n - (1 - α) * G ^ n`. -/
def IsTravellingWaveSystemSol (Da PeInv α v : ℝ) (m n : ℕ) (F G : ℝ → ℝ) : Prop :=
  ∀ η : ℝ,
    HasDerivAt F (deriv F η) η ∧
    HasDerivAt (deriv F) (deriv (deriv F) η) η ∧
    HasDerivAt G (deriv G η) η ∧
    (1 - v * Da) * deriv F η = PeInv * deriv (deriv F) η + v * deriv G η ∧
    -v * deriv G η = α * F η ^ m * (1 - G η) ^ n - (1 - α) * G η ^ n

/-- Every classical solution `(F, G)` of the coupled travelling-wave ODE system
`\eqref{eq:TW}` defines a solution `c(x, t) = F(η)`, `q(x, t) = G(η)` of the non-dimensional
column PDE system `\eqref{eq:c_dim}`–`\eqref{eq:q_dim}` on any spatial interval `(0, L_hat)`. -/
theorem isNonDimPDESol_of_isTravellingWaveSol {Da PeInv α v x_f t_f L_hat : ℝ}
    {m n : ℕ} {F G : ℝ → ℝ} (hTW : IsTravellingWaveSystemSol Da PeInv α v m n F G) :
    IsNonDimPDESol Da PeInv α L_hat m n
      (fun x t ↦ F (similarityVar x_f t_f v x t))
      (fun x t ↦ G (similarityVar x_f t_f v x t)) := by
  intro x _ t _
  set η := similarityVar x_f t_f v x t
  obtain ⟨hF1, hF2, hG1, heq1, heq2⟩ := hTW η
  have hη_t : HasDerivAt (fun s ↦ similarityVar x_f t_f v x s) (-v) t := by
    have h1 := (((hasDerivAt_id t).sub_const t_f).const_mul v).const_sub (x - x_f)
    simpa [similarityVar] using h1
  have hη_x : ∀ y : ℝ, HasDerivAt (fun z ↦ similarityVar x_f t_f v z t) 1 y := by
    intro y
    have h1 := ((hasDerivAt_id y).sub_const x_f).sub_const (v * (t - t_f))
    simpa [similarityVar] using h1
  have hct : HasDerivAt (fun s ↦ F (similarityVar x_f t_f v x s)) (-v * deriv F η) t := by
    simpa [Function.comp_def, mul_comm] using hF1.comp t hη_t
  have hqt : HasDerivAt (fun s ↦ G (similarityVar x_f t_f v x s)) (-v * deriv G η) t := by
    simpa [Function.comp_def, mul_comm] using hG1.comp t hη_t
  have hcx_all : ∀ y : ℝ, HasDerivAt (fun z ↦ F (similarityVar x_f t_f v z t))
      (deriv F (similarityVar x_f t_f v y t)) y := by
    intro y
    simpa [Function.comp_def] using (hTW (similarityVar x_f t_f v y t)).1.comp y (hη_x y)
  have hcx := hcx_all x
  have hcxx : HasDerivAt (fun y ↦ deriv (fun z ↦ F (similarityVar x_f t_f v z t)) y)
      (deriv (deriv F) η) x := by
    have hfn : (fun y ↦ deriv (fun z ↦ F (similarityVar x_f t_f v z t)) y) =
        fun y ↦ deriv F (similarityVar x_f t_f v y t) :=
      funext fun y ↦ (hcx_all y).deriv
    rw [hfn]
    simpa [Function.comp_def] using hF2.comp x (hη_x x)
  refine ⟨hct.deriv ▸ hct, hcx.deriv ▸ hcx, hcxx.deriv ▸ hcxx, hqt.deriv ▸ hqt, ?_, ?_⟩
  · rw [hct.deriv, hcx.deriv, hcxx.deriv, hqt.deriv]
    calc Da * (-v * deriv F η) + deriv F η
        = (1 - v * Da) * deriv F η := by ring
      _ = PeInv * deriv (deriv F) η + v * deriv G η := heq1
      _ = PeInv * deriv (deriv F) η - (-v * deriv G η) := by ring
  · rw [hqt.deriv]
    exact heq2

end CoupledSystem

/-! ### 2. Asymptotic Equilibria and Rankine–Hugoniot Front Velocity -/

section AsymptoticsAndSpeed

/-- Asymptotic boundary conditions `\eqref{eq:TW_BC}` at `η → ±∞`. -/
def HasTravellingWaveAsymptotics (F G : ℝ → ℝ) (F₀ G₀ F_inf G_inf : ℝ) : Prop :=
  Tendsto F atBot (𝓝 F₀) ∧
  Tendsto G atBot (𝓝 G₀) ∧
  Tendsto F atTop (𝓝 F_inf) ∧
  Tendsto G atTop (𝓝 G_inf) ∧
  Tendsto (deriv F) atBot (𝓝 0) ∧
  Tendsto (deriv F) atTop (𝓝 0)

private theorem eq_of_hasDerivAt_zero {H : ℝ → ℝ} (hH : ∀ η : ℝ, HasDerivAt H 0 η)
    (η₁ η₂ : ℝ) : H η₁ = H η₂ := by
  have hlt : ∀ a b : ℝ, a < b → H a = H b := by
    intro a b hab
    obtain ⟨ξ, _, hs⟩ := exists_deriv_eq_slope H hab
      (fun x _ ↦ (hH x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hH x).differentiableAt.differentiableWithinAt)
    rw [(hH ξ).deriv, eq_comm, div_eq_zero_iff] at hs
    rcases hs with hsub | hsub <;> linarith
  rcases lt_trichotomy η₁ η₂ with h | rfl | h
  · exact hlt η₁ η₂ h
  · rfl
  · exact (hlt η₂ η₁ h).symm

/-- Conservation invariant `(1 - v * Da) * F η - PeInv * deriv F η - v * G η` along any
solution of `\eqref{eq:F}`: it is identically constant on `ℝ`. -/
theorem travellingWaveInvariant_const {Da PeInv α v : ℝ} {m n : ℕ} {F G : ℝ → ℝ}
    (hTW : IsTravellingWaveSystemSol Da PeInv α v m n F G) (η₁ η₂ : ℝ) :
    (1 - v * Da) * F η₁ - PeInv * deriv F η₁ - v * G η₁ =
      (1 - v * Da) * F η₂ - PeInv * deriv F η₂ - v * G η₂ := by
  let H : ℝ → ℝ := fun η ↦ (1 - v * Da) * F η - PeInv * deriv F η - v * G η
  have hH : ∀ η : ℝ, HasDerivAt H 0 η := by
    intro η
    obtain ⟨hF1, hF2, hG1, heq1, _⟩ := hTW η
    have hd := ((hF1.const_mul (1 - v * Da)).sub (hF2.const_mul PeInv)).sub (hG1.const_mul v)
    convert hd using 1
    linarith
  exact eq_of_hasDerivAt_zero hH η₁ η₂

/-- When `v ≠ 0` and `(F, G)` converges at `±∞`, equation `\eqref{eq:G}` forces `G'(η) → 0`
as `η → ±∞`. -/
theorem tendsto_deriv_G_of_isTravellingWaveSystemSol {Da PeInv α v F₀ G₀ F_inf G_inf : ℝ}
    (hv : v ≠ 0) (m n : ℕ) {F G : ℝ → ℝ}
    (hTW : IsTravellingWaveSystemSol Da PeInv α v m n F G)
    (hBC : HasTravellingWaveAsymptotics F G F₀ G₀ F_inf G_inf) :
    Tendsto (deriv G) atBot (𝓝 0) ∧ Tendsto (deriv G) atTop (𝓝 0) := by
  obtain ⟨hF_bot, hG_bot, hF_top, hG_top, _, _⟩ := hBC
  have hG'_eq : deriv G = fun η ↦
      (-v)⁻¹ * (α * F η ^ m * (1 - G η) ^ n - (1 - α) * G η ^ n) := by
    ext η
    have heq := (hTW η).2.2.2.2
    rw [← heq, inv_mul_cancel_left₀ (neg_ne_zero.mpr hv)]
  have hrhs_bot : Tendsto
      (fun η ↦ α * F η ^ m * (1 - G η) ^ n - (1 - α) * G η ^ n) atBot
      (𝓝 (α * F₀ ^ m * (1 - G₀) ^ n - (1 - α) * G₀ ^ n)) :=
    ((tendsto_const_nhds.mul (hF_bot.pow m)).mul
      ((tendsto_const_nhds.sub hG_bot).pow n)).sub (tendsto_const_nhds.mul (hG_bot.pow n))
  have hrhs_top : Tendsto
      (fun η ↦ α * F η ^ m * (1 - G η) ^ n - (1 - α) * G η ^ n) atTop
      (𝓝 (α * F_inf ^ m * (1 - G_inf) ^ n - (1 - α) * G_inf ^ n)) :=
    ((tendsto_const_nhds.mul (hF_top.pow m)).mul
      ((tendsto_const_nhds.sub hG_top).pow n)).sub (tendsto_const_nhds.mul (hG_top.pow n))
  have hex_bot : ∃ L, Tendsto (deriv G) atBot (𝓝 L) :=
    ⟨_, by rw [hG'_eq]; exact tendsto_const_nhds.mul hrhs_bot⟩
  have hex_top : ∃ L, Tendsto (deriv G) atTop (𝓝 L) :=
    ⟨_, by rw [hG'_eq]; exact tendsto_const_nhds.mul hrhs_top⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨L, hL⟩ := hex_bot
    suffices L = 0 from this ▸ hL
    by_contra hL0
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hdiff : Tendsto (fun n : ℕ ↦ G (-(n : ℝ)) - G (-((n : ℝ) + 1))) atTop (𝓝 (G₀ - G₀)) :=
      (hG_bot.comp (tendsto_neg_atTop_atBot.comp hnat)).sub
        (hG_bot.comp (tendsto_neg_atTop_atBot.comp (hnat.atTop_add tendsto_const_nhds)))
    rw [sub_self] at hdiff
    have hmvt : ∀ k : ℕ, ∃ ξ ∈ Ioo (-((k : ℝ) + 1)) (-(k : ℝ)),
        deriv G ξ = G (-(k : ℝ)) - G (-((k : ℝ) + 1)) := by
      intro k
      obtain ⟨ξ, hξ, hs⟩ := exists_deriv_eq_slope G (by linarith : -((k : ℝ) + 1) < -(k : ℝ))
        (fun x _ ↦ (hTW x).2.2.1.continuousAt.continuousWithinAt)
        (fun x _ ↦ (hTW x).2.2.1.differentiableAt.differentiableWithinAt)
      refine ⟨ξ, hξ, ?_⟩
      have hden : -(k : ℝ) - -((k : ℝ) + 1) = 1 := by ring
      rw [hden, div_one] at hs
      exact hs
    choose ξ hξ_mem hξ_eq using hmvt
    have hξ_bot : Tendsto ξ atTop atBot :=
      tendsto_atBot_mono (fun k ↦ (hξ_mem k).2.le) (tendsto_neg_atTop_atBot.comp hnat)
    have hL_lim : Tendsto (fun k ↦ deriv G (ξ k)) atTop (𝓝 L) := hL.comp hξ_bot
    have h0_lim : Tendsto (fun k ↦ deriv G (ξ k)) atTop (𝓝 0) :=
      hdiff.congr fun k ↦ (hξ_eq k).symm
    exact hL0 (tendsto_nhds_unique hL_lim h0_lim)
  · obtain ⟨L, hL⟩ := hex_top
    suffices L = 0 from this ▸ hL
    by_contra hL0
    have hdiff : Tendsto (fun k : ℕ ↦ G ((k : ℝ) + 1) - G (k : ℝ)) atTop (𝓝 (G_inf - G_inf)) :=
      (hG_top.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub
        (hG_top.comp tendsto_natCast_atTop_atTop)
    rw [sub_self] at hdiff
    have hmvt : ∀ k : ℕ, ∃ ξ ∈ Ioo (k : ℝ) ((k : ℝ) + 1),
        deriv G ξ = G ((k : ℝ) + 1) - G (k : ℝ) := by
      intro k
      obtain ⟨ξ, hξ, hs⟩ := exists_deriv_eq_slope G (by linarith : (k : ℝ) < (k : ℝ) + 1)
        (fun x _ ↦ (hTW x).2.2.1.continuousAt.continuousWithinAt)
        (fun x _ ↦ (hTW x).2.2.1.differentiableAt.differentiableWithinAt)
      refine ⟨ξ, hξ, ?_⟩
      have hden : (k : ℝ) + 1 - (k : ℝ) = 1 := by ring
      rw [hden, div_one] at hs
      exact hs
    choose ξ hξ_mem hξ_eq using hmvt
    have hξ_top : Tendsto ξ atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hξ_mem k).1.le) tendsto_natCast_atTop_atTop
    have hL_lim : Tendsto (fun k ↦ deriv G (ξ k)) atTop (𝓝 L) := hL.comp hξ_top
    have h0_lim : Tendsto (fun k ↦ deriv G (ξ k)) atTop (𝓝 0) :=
      hdiff.congr fun k ↦ (hξ_eq k).symm
    exact hL0 (tendsto_nhds_unique hL_lim h0_lim)

/-- Asymptotic equilibrium isotherm relations `\eqref{eq:F0Finf}` at `η → ±∞`. -/
theorem asymptotic_equilibrium_relations {Da PeInv α v F₀ G₀ F_inf G_inf : ℝ}
    (hα1 : 1 - α ≠ 0) (hv : v ≠ 0) (hG₀ : 1 - G₀ ≠ 0) (hGinf : 1 - G_inf ≠ 0)
    (m n : ℕ) {F G : ℝ → ℝ}
    (hTW : IsTravellingWaveSystemSol Da PeInv α v m n F G)
    (hBC : HasTravellingWaveAsymptotics F G F₀ G₀ F_inf G_inf) :
    α / (1 - α) * F₀ ^ m = (G₀ / (1 - G₀)) ^ n ∧
    α / (1 - α) * F_inf ^ m = (G_inf / (1 - G_inf)) ^ n := by
  obtain ⟨hG'_bot, hG'_top⟩ := tendsto_deriv_G_of_isTravellingWaveSystemSol hv m n hTW hBC
  obtain ⟨hF_bot, hG_bot, hF_top, hG_top, _, _⟩ := hBC
  have hrel : ∀ (F_lim G_lim : ℝ) (l : Filter ℝ), l.NeBot →
      Tendsto F l (𝓝 F_lim) → Tendsto G l (𝓝 G_lim) → Tendsto (deriv G) l (𝓝 0) →
      1 - G_lim ≠ 0 →
      α / (1 - α) * F_lim ^ m = (G_lim / (1 - G_lim)) ^ n := by
    intro F_lim G_lim l _ hFl hGl hG'l hG1
    have hlhs : Tendsto (fun η ↦ -v * deriv G η) l (𝓝 0) := by
      simpa using hG'l.const_mul (-v)
    have hlhs_rhs : Tendsto (fun η ↦ α * F η ^ m * (1 - G η) ^ n - (1 - α) * G η ^ n) l (𝓝 0) :=
      hlhs.congr fun η ↦ (hTW η).2.2.2.2
    have hrhs : Tendsto
        (fun η ↦ α * F η ^ m * (1 - G η) ^ n - (1 - α) * G η ^ n) l
        (𝓝 (α * F_lim ^ m * (1 - G_lim) ^ n - (1 - α) * G_lim ^ n)) :=
      ((tendsto_const_nhds.mul (hFl.pow m)).mul
        ((tendsto_const_nhds.sub hGl).pow n)).sub (tendsto_const_nhds.mul (hGl.pow n))
    have heq_lim : α * F_lim ^ m * (1 - G_lim) ^ n - (1 - α) * G_lim ^ n = 0 :=
      (tendsto_nhds_unique
        (f := fun η ↦ α * F η ^ m * (1 - G η) ^ n - (1 - α) * G η ^ n) (l := l) hrhs hlhs_rhs)
    rw [div_pow, div_mul_eq_mul_div,
      div_eq_div_iff hα1 (pow_ne_zero n hG1)]
    linarith
  exact ⟨hrel F₀ G₀ atBot atBot_neBot hF_bot hG_bot hG'_bot hG₀,
    hrel F_inf G_inf atTop atTop_neBot hF_top hG_top hG'_top hGinf⟩

/-- Downstream clean-fluid/fresh-adsorbent equivalence (line 378): under the coupled
travelling-wave ODE `\eqref{eq:TW}` and asymptotic limits `\eqref{eq:TW_BC}` with `α ∈ (0, 1)`,
`v ≠ 0`, `1 - G_inf ≠ 0`, and `1 ≤ m`, `1 ≤ n`, the fluid is clean downstream (`F_inf = 0`) if
and only if the adsorbent is fresh downstream (`G_inf = 0`). -/
theorem downstream_clean_iff_fresh {Da PeInv α v F₀ G₀ F_inf G_inf : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hv : v ≠ 0) (hG₀ : 1 - G₀ ≠ 0) (hGinf : 1 - G_inf ≠ 0)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {F G : ℝ → ℝ}
    (hTW : IsTravellingWaveSystemSol Da PeInv α v m n F G)
    (hBC : HasTravellingWaveAsymptotics F G F₀ G₀ F_inf G_inf) :
    F_inf = 0 ↔ G_inf = 0 := by
  have hrel :=
    (asymptotic_equilibrium_relations (sub_ne_zero.mpr hα1.ne') hv hG₀ hGinf m n hTW hBC).2
  have hfac : α / (1 - α) ≠ 0 := div_ne_zero hα0.ne' (sub_ne_zero.mpr hα1.ne')
  constructor
  · intro hF0
    rw [hF0, zero_pow (by omega : m ≠ 0), mul_zero] at hrel
    by_contra hG0
    exact pow_ne_zero n (div_ne_zero hG0 hGinf) hrel.symm
  · intro hG0
    rw [hG0, zero_div, zero_pow (by omega : n ≠ 0)] at hrel
    by_contra hF0
    exact mul_ne_zero hfac (pow_ne_zero m hF0) hrel

/-- Rankine–Hugoniot travelling-wave velocity `\eqref{eq:vF0Finf}` obtained by evaluating the
conservation invariant `(1 - v * Da) * F - PeInv * F' - v * G` at `η → ±∞`. -/
theorem travellingWaveSpeed_general {Da PeInv α v F₀ G₀ F_inf G_inf : ℝ}
    (hden : G₀ - G_inf + Da * (F₀ - F_inf) ≠ 0) (m n : ℕ) {F G : ℝ → ℝ}
    (hTW : IsTravellingWaveSystemSol Da PeInv α v m n F G)
    (hBC : HasTravellingWaveAsymptotics F G F₀ G₀ F_inf G_inf) :
    v = (F₀ - F_inf) / (G₀ - G_inf + Da * (F₀ - F_inf)) := by
  obtain ⟨hF_bot, hG_bot, hF_top, hG_top, hF'_bot, hF'_top⟩ := hBC
  let c₀ : ℝ := (1 - v * Da) * F 0 - PeInv * deriv F 0 - v * G 0
  have hconst : ∀ η : ℝ, (1 - v * Da) * F η - PeInv * deriv F η - v * G η = c₀ :=
    fun η ↦ travellingWaveInvariant_const hTW η 0
  have hbot : Tendsto (fun η ↦ (1 - v * Da) * F η - PeInv * deriv F η - v * G η)
      atBot (𝓝 ((1 - v * Da) * F₀ - PeInv * 0 - v * G₀)) :=
    ((hF_bot.const_mul (1 - v * Da)).sub (hF'_bot.const_mul PeInv)).sub (hG_bot.const_mul v)
  have htop : Tendsto (fun η ↦ (1 - v * Da) * F η - PeInv * deriv F η - v * G η)
      atTop (𝓝 ((1 - v * Da) * F_inf - PeInv * 0 - v * G_inf)) :=
    ((hF_top.const_mul (1 - v * Da)).sub (hF'_top.const_mul PeInv)).sub (hG_top.const_mul v)
  have hc₀_bot : (1 - v * Da) * F₀ - PeInv * 0 - v * G₀ = c₀ :=
    tendsto_nhds_unique hbot (tendsto_const_nhds.congr fun η ↦ (hconst η).symm)
  have hc₀_top : (1 - v * Da) * F_inf - PeInv * 0 - v * G_inf = c₀ :=
    tendsto_nhds_unique htop (tendsto_const_nhds.congr fun η ↦ (hconst η).symm)
  rw [eq_div_iff hden]
  linarith

/-- Non-dimensional travelling-wave front velocity `\eqref{eq:v}` for upstream state `(1, q_e)`
and clean downstream state `(0, 0)`: `v = 1 / (q_e + Da)`. -/
noncomputable def travellingWaveSpeed (q_e Da : ℝ) : ℝ :=
  1 / (q_e + Da)

theorem travellingWaveSpeed_def (q_e Da : ℝ) :
    travellingWaveSpeed q_e Da = 1 / (q_e + Da) :=
  rfl

theorem travellingWaveSpeed_pos {q_e Da : ℝ} (hq : 0 < q_e) (hDa : 0 < Da) :
    0 < travellingWaveSpeed q_e Da := by
  unfold travellingWaveSpeed
  positivity

/-- Specialization of `\eqref{eq:F0Finf}` and `\eqref{eq:vF0Finf}` to `(F₀, G₀) = (1, q_e)`
and `(F_inf, G_inf) = (0, 0)` yields `\eqref{eq:G_inf}` and `\eqref{eq:v}`
(`v = 1 / (q_e + Da)`). -/
theorem physical_bc_isotherm_and_speed {Da PeInv α v q_e : ℝ}
    (hα1 : 1 - α ≠ 0) (hv : v ≠ 0) (hq1 : 1 - q_e ≠ 0) (hqDa : q_e + Da ≠ 0)
    (m n : ℕ) {F G : ℝ → ℝ}
    (hTW : IsTravellingWaveSystemSol Da PeInv α v m n F G)
    (hBC : HasTravellingWaveAsymptotics F G 1 q_e 0 0) :
    nonDimSipsRelation α q_e n ∧ v = travellingWaveSpeed q_e Da := by
  have h10 : (1 : ℝ) - 0 ≠ 0 := by norm_num
  have heq := asymptotic_equilibrium_relations hα1 hv hq1 h10 m n hTW hBC
  have hden : q_e - 0 + Da * (1 - 0) ≠ 0 := by
    convert hqDa using 1
    ring
  have hv_eq := travellingWaveSpeed_general hden m n hTW hBC
  refine ⟨?_, ?_⟩
  · rw [nonDimSipsRelation_iff]
    simpa [one_pow] using heq.1
  · rw [travellingWaveSpeed_def]
    convert hv_eq using 2 <;> ring

/-- Dimensional wave speed `v_dim = (ℒ / τ) * v = u_in * Da / (q_e + Da)` is strictly slower than
the interstitial fluid velocity `u_in` whenever `u_in > 0`, `q_e > 0`, and `Da > 0` (line 650). -/
theorem dimensionalWaveSpeed_lt_u_in {u_in q_e Da : ℝ} (hu : 0 < u_in) (hq : 0 < q_e)
    (hDa : 0 < Da) :
    u_in * Da * travellingWaveSpeed q_e Da < u_in := by
  unfold travellingWaveSpeed
  have hden : 0 < q_e + Da := by linarith
  calc u_in * Da * (1 / (q_e + Da))
      = u_in * (Da / (q_e + Da)) := by ring
    _ < u_in * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr (by linarith)) hu
    _ = u_in := mul_one _

end AsymptoticsAndSpeed

/-! ### 3. Elimination of `G` and Equivalence with the Second-Order ODE -/

section SecondOrderODE

/-- Algebraic relation `\eqref{eq:GF}` expressing the adsorbed-fraction profile `G` in terms of
`F` and `F'`: `G(η) = q_e * F(η) - Pe⁻¹ * (q_e + Da) * F'(η)`. -/
noncomputable def coupledProfileG (q_e Da PeInv : ℝ) (F : ℝ → ℝ) (η : ℝ) : ℝ :=
  q_e * F η - PeInv * (q_e + Da) * deriv F η

@[simp]
theorem coupledProfileG_apply (q_e Da PeInv : ℝ) (F : ℝ → ℝ) (η : ℝ) :
    coupledProfileG q_e Da PeInv F η = q_e * F η - PeInv * (q_e + Da) * deriv F η :=
  rfl

/-- Along any solution `(F, G)` of `\eqref{eq:TW}` with `v = 1 / (q_e + Da)` and clean
downstream limits `F(+∞) = G(+∞) = F'(+∞) = 0`, `G` is given identically by `\eqref{eq:GF}`. -/
theorem eq_coupledProfileG_of_isTravellingWaveSystemSol {Da PeInv α q_e : ℝ}
    (hqDa : q_e + Da ≠ 0) (m n : ℕ) {F G : ℝ → ℝ}
    (hTW : IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F G)
    (hF_top : Tendsto F atTop (𝓝 0)) (hG_top : Tendsto G atTop (𝓝 0))
    (hF'_top : Tendsto (deriv F) atTop (𝓝 0)) :
    G = coupledProfileG q_e Da PeInv F := by
  set v := travellingWaveSpeed q_e Da
  let c₀ : ℝ := (1 - v * Da) * F 0 - PeInv * deriv F 0 - v * G 0
  have hconst : ∀ η : ℝ, (1 - v * Da) * F η - PeInv * deriv F η - v * G η = c₀ :=
    fun η ↦ travellingWaveInvariant_const hTW η 0
  have htop : Tendsto (fun η ↦ (1 - v * Da) * F η - PeInv * deriv F η - v * G η)
      atTop (𝓝 ((1 - v * Da) * 0 - PeInv * 0 - v * 0)) :=
    ((hF_top.const_mul (1 - v * Da)).sub (hF'_top.const_mul PeInv)).sub (hG_top.const_mul v)
  have hc₀ : c₀ = 0 := by
    have h0 := tendsto_nhds_unique htop (tendsto_const_nhds.congr fun η ↦ (hconst η).symm)
    linarith
  ext η
  have hη : (1 - v * Da) * F η - PeInv * deriv F η - v * G η = 0 := (hconst η).trans hc₀
  unfold coupledProfileG
  have hv_def : v = 1 / (q_e + Da) := rfl
  have h1v : 1 - v * Da = q_e / (q_e + Da) := by
    rw [hv_def]; field_simp [hqDa]; ring
  rw [h1v, hv_def] at hη
  have hscaled : (q_e + Da) *
      (q_e / (q_e + Da) * F η - PeInv * deriv F η - 1 / (q_e + Da) * G η) = (q_e + Da) * 0 :=
    congr_arg (fun z ↦ (q_e + Da) * z) hη
  have hsimpl : q_e * F η - PeInv * (q_e + Da) * deriv F η - G η = 0 := by
    calc q_e * F η - PeInv * (q_e + Da) * deriv F η - G η
        = (q_e + Da) * (q_e / (q_e + Da) * F η - PeInv * deriv F η - 1 / (q_e + Da) * G η) := by
          field_simp [hqDa]
      _ = (q_e + Da) * 0 := hscaled
      _ = 0 := mul_zero _
  linarith

/-- Classical solution predicate for the second-order travelling-wave ODE `\eqref{eq:ODE2n}`:
`Pe⁻¹ * F'' = (q_e / (q_e + Da)) * F' + α * F ^ m * (1 - q_e * F + Pe⁻¹ * (q_e + Da) * F') ^ n
  - (1 - α) * (q_e * F - Pe⁻¹ * (q_e + Da) * F') ^ n`. -/
def IsSecondOrderTravellingWaveSol (Da PeInv α q_e : ℝ) (m n : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ η : ℝ,
    HasDerivAt F (deriv F η) η ∧
    HasDerivAt (deriv F) (deriv (deriv F) η) η ∧
    PeInv * deriv (deriv F) η =
      (q_e / (q_e + Da)) * deriv F η +
        α * F η ^ m * (1 - q_e * F η + PeInv * (q_e + Da) * deriv F η) ^ n -
        (1 - α) * (q_e * F η - PeInv * (q_e + Da) * deriv F η) ^ n

/-- Exact equivalence between the coupled system `\eqref{eq:TW}` with `G` given by
`\eqref{eq:GF}` and the second-order ODE `\eqref{eq:ODE2n}` (`q_e + Da ≠ 0`). -/
theorem isTravellingWaveSystemSol_iff_isSecondOrderTravellingWaveSol
    {Da PeInv α q_e : ℝ} (hqDa : q_e + Da ≠ 0) (m n : ℕ) (F : ℝ → ℝ) :
    IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F
      (coupledProfileG q_e Da PeInv F) ↔
    IsSecondOrderTravellingWaveSol Da PeInv α q_e m n F := by
  set v := travellingWaveSpeed q_e Da
  have hv_def : v = 1 / (q_e + Da) := rfl
  have h1v : 1 - v * Da = q_e / (q_e + Da) := by
    rw [hv_def]; field_simp [hqDa]; ring
  constructor
  · intro hTW η
    obtain ⟨hF1, hF2, hG1, heq1, heq2⟩ := hTW η
    refine ⟨hF1, hF2, ?_⟩
    have hG_deriv : deriv (coupledProfileG q_e Da PeInv F) η =
        q_e * deriv F η - PeInv * (q_e + Da) * deriv (deriv F) η := by
      have hd := (hF1.const_mul q_e).sub (hF2.const_mul (PeInv * (q_e + Da)))
      exact hd.deriv
    rw [hG_deriv, hv_def] at heq2
    unfold coupledProfileG at heq2
    have h1G : 1 - (q_e * F η - PeInv * (q_e + Da) * deriv F η) =
        1 - q_e * F η + PeInv * (q_e + Da) * deriv F η := by ring
    rw [h1G] at heq2
    have hscaled : (q_e + Da) * (-(1 / (q_e + Da)) *
        (q_e * deriv F η - PeInv * (q_e + Da) * deriv (deriv F) η)) =
        (q_e + Da) * (α * F η ^ m * (1 - q_e * F η + PeInv * (q_e + Da) * deriv F η) ^ n -
          (1 - α) * (q_e * F η - PeInv * (q_e + Da) * deriv F η) ^ n) :=
      congr_arg (fun z ↦ (q_e + Da) * z) heq2
    have hlhs : (q_e + Da) * (-(1 / (q_e + Da)) *
        (q_e * deriv F η - PeInv * (q_e + Da) * deriv (deriv F) η)) =
        PeInv * (q_e + Da) * deriv (deriv F) η - q_e * deriv F η := by
      field_simp [hqDa]
      ring
    rw [hlhs] at hscaled
    have hdiv : PeInv * deriv (deriv F) η - (q_e / (q_e + Da)) * deriv F η =
        α * F η ^ m * (1 - q_e * F η + PeInv * (q_e + Da) * deriv F η) ^ n -
          (1 - α) * (q_e * F η - PeInv * (q_e + Da) * deriv F η) ^ n := by
      apply mul_left_cancel₀ hqDa
      calc (q_e + Da) * (PeInv * deriv (deriv F) η - (q_e / (q_e + Da)) * deriv F η)
          = PeInv * (q_e + Da) * deriv (deriv F) η - q_e * deriv F η := by
            field_simp [hqDa]
        _ = (q_e + Da) * (α * F η ^ m * (1 - q_e * F η + PeInv * (q_e + Da) * deriv F η) ^ n -
              (1 - α) * (q_e * F η - PeInv * (q_e + Da) * deriv F η) ^ n) := hscaled
    linarith
  · intro hODE η
    obtain ⟨hF1, hF2, heq⟩ := hODE η
    have hG1 : HasDerivAt (coupledProfileG q_e Da PeInv F)
        (q_e * deriv F η - PeInv * (q_e + Da) * deriv (deriv F) η) η :=
      (hF1.const_mul q_e).sub (hF2.const_mul (PeInv * (q_e + Da)))
    refine ⟨hF1, hF2, hG1.deriv ▸ hG1, ?_, ?_⟩
    · rw [hG1.deriv, h1v, hv_def]
      field_simp [hqDa]
      ring
    · rw [hG1.deriv, hv_def]
      unfold coupledProfileG
      have h1G : 1 - q_e * F η + PeInv * (q_e + Da) * deriv F η =
          1 - (q_e * F η - PeInv * (q_e + Da) * deriv F η) := by ring
      rw [h1G] at heq
      have hlhs : -(1 / (q_e + Da)) * (q_e * deriv F η - PeInv * (q_e + Da) * deriv (deriv F) η) =
          PeInv * deriv (deriv F) η - (q_e / (q_e + Da)) * deriv F η := by
        field_simp [hqDa]
        ring
      rw [hlhs]
      linarith

/-- The clean state `F ≡ 0` is an equilibrium solution of `\eqref{eq:ODE2n}` whenever
`1 ≤ m` and `1 ≤ n`. -/
theorem isSecondOrderTravellingWaveSol_const_zero (Da PeInv α q_e : ℝ)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsSecondOrderTravellingWaveSol Da PeInv α q_e m n (fun _ ↦ 0) := by
  intro η
  have hd0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by ext x; simp
  refine ⟨by simpa using hasDerivAt_const η (0 : ℝ),
    by rw [hd0]; simpa using hasDerivAt_const η (0 : ℝ), ?_⟩
  rw [hd0]
  simp [zero_pow (by omega : m ≠ 0), zero_pow (by omega : n ≠ 0)]

/-- The saturated state `F ≡ 1` is an equilibrium solution of `\eqref{eq:ODE2n}` whenever
the non-dimensional Sips isotherm relation `\eqref{eq:G_inf}` holds (`α ≠ 1`, `q_e ≠ 1`). -/
theorem isSecondOrderTravellingWaveSol_const_one {Da PeInv α q_e : ℝ}
    (hα1 : 1 - α ≠ 0) (hq1 : 1 - q_e ≠ 0) (m n : ℕ)
    (hsips : nonDimSipsRelation α q_e n) :
    IsSecondOrderTravellingWaveSol Da PeInv α q_e m n (fun _ ↦ 1) := by
  intro η
  have hd0 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by ext x; simp
  refine ⟨by simpa using hasDerivAt_const η (1 : ℝ),
    by rw [hd0]; simpa using hasDerivAt_const η (0 : ℝ), ?_⟩
  rw [hd0]
  rw [nonDimSipsRelation_iff] at hsips
  rw [div_pow, div_eq_div_iff hα1 (pow_ne_zero n hq1)] at hsips
  simp only [deriv_const, mul_zero, add_zero, sub_zero, one_pow, mul_one]
  linarith

end SecondOrderODE

end Papers.arxiv_2507_16404
