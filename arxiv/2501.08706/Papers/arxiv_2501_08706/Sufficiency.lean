module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bayon, P. Fortuny Ayuso, P. J.
   Garcia-Nieto, J. M. Grau, M. M. Ruiz, "Optimal control of counter-terrorism tactics",
   arXiv:2501.08706, https://arxiv.org/abs/2501.08706, DOI:
   https://doi.org/10.1016/j.amc.2018.11.022. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.ArrowSufficiency
public import Papers.arxiv_2501_08706.NumericalEquilibria
public import Papers.arxiv_2501_08706.SwitchingPoint

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Arrow Sufficiency, Infinite-Horizon Transversality, and Local Convexity of `H⁰`

Formalization of Section 3.1 (trajectory-level switching point reduction, L275--282), Section 6
(`(PONT)` and finite-horizon Arrow sufficiency, L1002--1070), Section 6.1 (infinite-horizon Arrow
sufficiency and positivity-transversality erratum, L1072--1102), and Section 6.2 (derived
Hamiltonians `H⁰`, first/second state derivatives `H⁰_x`, `H⁰_{xx}`, local convexity criterion,
and `baseCase` witnesses near the quadratic steady state, L1120--1224) of
Bayón--Fortuny Ayuso--García-Nieto--Grau--Ruiz, *"Optimal Control of Counter-Terrorism Tactics"*
(`arXiv:2501.08706`).

## Main declarations

- `Papers.arxiv_2501_08706.optimal_fire_zero_of_le_switchingPoint`,
  `Papers.arxiv_2501_08706.optimal_fire_zero_of_le_switchingPoint_quad`,
  `Papers.arxiv_2501_08706.trajectory_fire_zero_of_le_switchingPoint`,
  `Papers.arxiv_2501_08706.trajectory_fire_zero_of_le_switchingPoint_quad`,
  `Papers.arxiv_2501_08706.trajectory_fire_zero_of_le_switchingPoint_finiteHorizon`,
  `Papers.arxiv_2501_08706.trajectory_fire_zero_of_le_switchingPoint_quad_finiteHorizon`:
  pointwise and trajectory-level reduction `v* = 0` below or at `x^S`.
- `Papers.arxiv_2501_08706.convexOn_hasFDerivAt_of_le_hasFDerivAt`,
  `Papers.arxiv_2501_08706.arrow_theorem_finiteHorizon_freeEndpoint`,
  `Papers.arxiv_2501_08706.arrow_theorem_finiteHorizon_timeVarying`,
  `Papers.arxiv_2501_08706.arrow_theorem_finiteHorizon_global_euclidean`,
  `Papers.arxiv_2501_08706.arrow_theorem_finiteHorizon_local`:
  convex-envelope Fréchet differentiability and finite-horizon Arrow sufficiency theorems.
- `Papers.arxiv_2501_08706.erratum_sec61_positivity_transversality`,
  `Papers.arxiv_2501_08706.arrow_infiniteHorizon_repaired`,
  `Papers.arxiv_2501_08706.counterTerror_linear_local_arrow_optimality`,
  `Papers.arxiv_2501_08706.counterTerror_quad_local_arrow_optimality`:
  Section 6.1 positivity-transversality erratum, repaired infinite-horizon Arrow sufficiency, and
  counter-terrorism local optimality.
- `Papers.arxiv_2501_08706.linearDerivedH`, `Papers.arxiv_2501_08706.quadDerivedH`,
  `Papers.arxiv_2501_08706.hasDerivAt_quadDerivedH_above`,
  `Papers.arxiv_2501_08706.hasDerivAt_linearDerivedH_above`,
  `Papers.arxiv_2501_08706.hasDerivAt_quadDerivedH_below`,
  `Papers.arxiv_2501_08706.hasDerivAt_linearDerivedH_below`,
  `Papers.arxiv_2501_08706.quadDerivedHXX`, `Papers.arxiv_2501_08706.linearDerivedHXX`,
  `Papers.arxiv_2501_08706.hasDerivAt_quadDerivedH_deriv_above`,
  `Papers.arxiv_2501_08706.hasDerivAt_linearDerivedH_deriv_above`,
  `Papers.arxiv_2501_08706.convexOn_minimizedHamiltonian_quadCost_of_deriv2_nonneg`,
  `Papers.arxiv_2501_08706.counterTerror_quad_local_optimality_of_deriv2_nonneg`,
  `Papers.arxiv_2501_08706.baseCase_quadDerivedHXX_pos_on_Icc`,
  `Papers.arxiv_2501_08706.baseCase_quadDerivedHXX_pos_steadyState_costate`,
  `Papers.arxiv_2501_08706.baseCase_quadSteadyState_local_optimal`,
  `Papers.arxiv_2501_08706.baseCase_linearDerivedHXX_neg_at_one`:
  derived Hamiltonians, envelope derivatives, convexity criterion, and `baseCase` witnesses.

## Source correspondence

- `20181002-terror-pfa-LUIS.tex` (Section 3.1 L275--282;
  Section 5.1 L567--582; Section 6 L1002--1102; Section 6.2 L1120--1224).

## Formalization Notes

- Section 6.1 (L1086--1095) states that under Arrow's convexity condition and PMP,
  `lim_{t → ∞} λ*(t) x(t) ≥ 0` for all admissible `x` implies optimality of `(x*, u*)`.
  As witnessed by `erratum_sec61_positivity_transversality` (via
  `Dynamics.sharpness_infiniteHorizon_positivity_transversality_fails`), even for compact convex
  `U = [0, 1]`, `C²` smooth `f(x, u) = x - u` and `F(x, u) = x + u²`, `r = 2`, global convexity
  of `H⁰`, `λ*(t) → 0`, `lim_{t → ∞} λ*(t) x*(t) = 0`, and `lim_{t → ∞} λ*(t) x(t) ≥ 0` for all
  admissible `x`, `u ≡ 1/2` achieves `7/8 < 1`. Repaired sufficiency
  (`arrow_infiniteHorizon_repaired`) requires `∀ ε > 0, ∃ᶠ T in atTop, -ε ≤ ⟪λ*(T), x*(T) - x(T)⟫`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2501_08706

open Dynamics

/-! ### Section 3.1 & 5.1: Trajectory-level switching point reduction -/

section SwitchingReduction

/-- Pointwise Hamiltonian minimization over `controlSet` at `0 < x ≤ switchingPoint p` forces
`(u, v) = (optWater p t x lam, 0)` for `linearHamiltonian`. -/
theorem optimal_fire_zero_of_le_switchingPoint (p : CounterTerrorParams)
    (hp : p.StrictAdmissible) (t : ℝ) {x lam u v : ℝ} (hlam : 0 ≤ lam) (hx : 0 < x)
    (hxS : x ≤ switchingPoint p) (huv : (u, v) ∈ controlSet)
    (hmin : IsMinOn (fun w : ℝ × ℝ ↦ linearHamiltonian p t x w.1 w.2 lam) controlSet (u, v)) :
    u = optWater p t x lam ∧ v = 0 := by
  obtain ⟨hadm, _, _, _, _⟩ := (CounterTerrorParams.strictAdmissible_iff p).mp hp
  obtain ⟨_, hρ, hk, _, _, _, hβ, _, hγ, _, _⟩ := (CounterTerrorParams.admissible_iff p).mp hadm
  obtain ⟨hopt_mem, _⟩ := isMinOn_linearHamiltonian_controlSet p t hβ.le hγ hρ hk.le hlam hx
  have huv_eq : (u, v) = (optWater p t x lam, optFirePos p t x lam) := by
    by_contra hne
    have hlt := linearHamiltonian_lt_of_ne p t hβ.le hγ hρ hk.le hlam hx huv hne
    have hle : linearHamiltonian p t x u v lam ≤
        linearHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam := hmin hopt_mem
    linarith
  exact ⟨congrArg Prod.fst huv_eq,
    (congrArg Prod.snd huv_eq).trans (optFirePos_eq_zero_of_le_switchingPoint p hp t hlam hx hxS)⟩

/-- Pointwise Hamiltonian minimization over `controlSet` at `0 < x ≤ switchingPoint p` forces
`(u, v) = (optWater p t x lam, 0)` for `quadHamiltonian`. -/
theorem optimal_fire_zero_of_le_switchingPoint_quad (p : CounterTerrorParams)
    (hp : p.StrictAdmissible) (t : ℝ) {x lam u v : ℝ} (hlam : 0 ≤ lam) (hx : 0 < x)
    (hxS : x ≤ switchingPoint p) (huv : (u, v) ∈ controlSet)
    (hmin : IsMinOn (fun w : ℝ × ℝ ↦ quadHamiltonian p t x w.1 w.2 lam) controlSet (u, v)) :
    u = optWater p t x lam ∧ v = 0 := by
  obtain ⟨hadm, _, _, _, _⟩ := (CounterTerrorParams.strictAdmissible_iff p).mp hp
  obtain ⟨_, hρ, hk, _, _, _, hβ, _, hγ, _, _⟩ := (CounterTerrorParams.admissible_iff p).mp hadm
  obtain ⟨hopt_mem, _⟩ := isMinOn_quadHamiltonian_controlSet p t hβ.le hγ hρ hk.le hlam hx
  have huv_eq : (u, v) = (optWater p t x lam, optFirePos p t x lam) := by
    by_contra hne
    have hlt := quadHamiltonian_lt_of_ne p t hβ.le hγ hρ hk.le hlam hx huv hne
    have hle : quadHamiltonian p t x u v lam ≤
        quadHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam := hmin hopt_mem
    linarith
  exact ⟨congrArg Prod.fst huv_eq,
    (congrArg Prod.snd huv_eq).trans (optFirePos_eq_zero_of_le_switchingPoint p hp t hlam hx hxS)⟩

/-- Infinite-horizon trajectory switching reduction (`linearCost`): `(uv_star t).2 = 0` when
`0 < x_star t ≤ switchingPoint p` and `0 ≤ lam t`. -/
theorem trajectory_fire_zero_of_le_switchingPoint (p : CounterTerrorParams)
    (hp : p.StrictAdmissible) {a x₀ : ℝ} {x_star : ℝ → ℝ} {uv_star : ℝ → ℝ × ℝ} {lam : ℝ → ℝ}
    (hadm : Dynamics.IsInfiniteHorizonProcess (vecFlow p) (linearCost p) controlSet
      a x₀ x_star uv_star)
    {t : ℝ} (ht : a ≤ t) (hlam : 0 ≤ lam t) (hx : 0 < x_star t)
    (hxS : x_star t ≤ switchingPoint p)
    (hmin : IsMinOn (fun w : ℝ × ℝ ↦
      Dynamics.pontryaginHamiltonian (vecFlow p) (linearCost p) t (x_star t) (lam t) w)
      controlSet (uv_star t)) : (uv_star t).2 = 0 :=
  (optimal_fire_zero_of_le_switchingPoint p hp t hlam hx hxS
    (((Dynamics.isPiecewiseAdmissibleProcess_iff).mp (hadm t ht)).2.2.1 t ⟨ht, le_rfl⟩)
    fun w hw ↦ by simpa only [pontryaginHamiltonian_linearCost_eq] using hmin hw).2

/-- Infinite-horizon trajectory switching reduction (`quadCost`): `(uv_star t).2 = 0` when
`0 < x_star t ≤ switchingPoint p` and `0 ≤ lam t`. -/
theorem trajectory_fire_zero_of_le_switchingPoint_quad (p : CounterTerrorParams)
    (hp : p.StrictAdmissible) {a x₀ : ℝ} {x_star : ℝ → ℝ} {uv_star : ℝ → ℝ × ℝ} {lam : ℝ → ℝ}
    (hadm : Dynamics.IsInfiniteHorizonProcess (vecFlow p) (quadCost p) controlSet
      a x₀ x_star uv_star)
    {t : ℝ} (ht : a ≤ t) (hlam : 0 ≤ lam t) (hx : 0 < x_star t)
    (hxS : x_star t ≤ switchingPoint p)
    (hmin : IsMinOn (fun w : ℝ × ℝ ↦
      Dynamics.pontryaginHamiltonian (vecFlow p) (quadCost p) t (x_star t) (lam t) w)
      controlSet (uv_star t)) : (uv_star t).2 = 0 :=
  (optimal_fire_zero_of_le_switchingPoint_quad p hp t hlam hx hxS
    (((Dynamics.isPiecewiseAdmissibleProcess_iff).mp (hadm t ht)).2.2.1 t ⟨ht, le_rfl⟩)
    fun w hw ↦ by simpa only [pontryaginHamiltonian_quadCost_eq] using hmin hw).2

/-- Finite-horizon trajectory switching reduction (`linearCost`): `(uv_star t).2 = 0` for
`t ∈ [a, b]` with `0 < x_star t ≤ switchingPoint p` and `0 ≤ lam t`. -/
theorem trajectory_fire_zero_of_le_switchingPoint_finiteHorizon (p : CounterTerrorParams)
    (hp : p.StrictAdmissible) {a b x₀ : ℝ} {x_star : ℝ → ℝ} {uv_star : ℝ → ℝ × ℝ} {lam : ℝ → ℝ}
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess (vecFlow p) (linearCost p) controlSet
      a b x₀ x_star uv_star)
    {t : ℝ} (ht : t ∈ Icc a b) (hlam : 0 ≤ lam t) (hx : 0 < x_star t)
    (hxS : x_star t ≤ switchingPoint p)
    (hmin : IsMinOn (fun w : ℝ × ℝ ↦
      Dynamics.pontryaginHamiltonian (vecFlow p) (linearCost p) t (x_star t) (lam t) w)
      controlSet (uv_star t)) : (uv_star t).2 = 0 :=
  (optimal_fire_zero_of_le_switchingPoint p hp t hlam hx hxS
    (((Dynamics.isPiecewiseAdmissibleProcess_iff).mp hadm).2.2.1 t ht)
    fun w hw ↦ by simpa only [pontryaginHamiltonian_linearCost_eq] using hmin hw).2

/-- Finite-horizon trajectory switching reduction (`quadCost`): `(uv_star t).2 = 0` for
`t ∈ [a, b]` with `0 < x_star t ≤ switchingPoint p` and `0 ≤ lam t`. -/
theorem trajectory_fire_zero_of_le_switchingPoint_quad_finiteHorizon (p : CounterTerrorParams)
    (hp : p.StrictAdmissible) {a b x₀ : ℝ} {x_star : ℝ → ℝ} {uv_star : ℝ → ℝ × ℝ} {lam : ℝ → ℝ}
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess (vecFlow p) (quadCost p) controlSet
      a b x₀ x_star uv_star)
    {t : ℝ} (ht : t ∈ Icc a b) (hlam : 0 ≤ lam t) (hx : 0 < x_star t)
    (hxS : x_star t ≤ switchingPoint p)
    (hmin : IsMinOn (fun w : ℝ × ℝ ↦
      Dynamics.pontryaginHamiltonian (vecFlow p) (quadCost p) t (x_star t) (lam t) w)
      controlSet (uv_star t)) : (uv_star t).2 = 0 :=
  (optimal_fire_zero_of_le_switchingPoint_quad p hp t hlam hx hxS
    (((Dynamics.isPiecewiseAdmissibleProcess_iff).mp hadm).2.2.1 t ht)
    fun w hw ↦ by simpa only [pontryaginHamiltonian_quadCost_eq] using hmin hw).2

end SwitchingReduction

/-! ### Section 6: Convex-envelope differentiability and finite-horizon Arrow's Theorem -/

section FiniteHorizonArrow

/-- **Convex-envelope Fréchet differentiability lemma.** If `φ : E → ℝ` is convex on `S`,
`x₀ ∈ interior S`, `φ ≤ ψ` on `S`, `φ x₀ = ψ x₀`, and `HasFDerivAt ψ Λ x₀`, then
`HasFDerivAt φ Λ x₀`. -/
theorem convexOn_hasFDerivAt_of_le_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {φ ψ : E → ℝ} (hφ : ConvexOn ℝ S φ)
    {x₀ : E} (hx₀ : x₀ ∈ interior S) (hle : ∀ y ∈ S, φ y ≤ ψ y) (heq : φ x₀ = ψ x₀)
    {Λ : E →L[ℝ] ℝ} (hψ : HasFDerivAt ψ Λ x₀) : HasFDerivAt φ Λ x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hψ ⊢
  intro c hc
  have hS_nhds : S ∈ 𝓝 x₀ := mem_interior_iff_mem_nhds.mp hx₀
  have hadd : ∀ᶠ w in 𝓝 (0 : E), x₀ + w ∈ S :=
    ((continuous_const_add x₀).continuousAt (x := (0 : E))).tendsto.eventually_mem
      (by simpa only [add_zero] using hS_nhds)
  have hsub : ∀ᶠ w in 𝓝 (0 : E), x₀ - w ∈ S :=
    ((continuous_const.sub continuous_id).continuousAt (x := (0 : E))).tendsto.eventually_mem
      (by simpa only [Pi.sub_apply, id_eq, sub_zero] using hS_nhds)
  have hψ_pos := hψ hc
  have hψ_neg : ∀ᶠ w in 𝓝 (0 : E), ‖ψ (x₀ - w) - ψ x₀ - Λ (-w)‖ ≤ c * ‖w‖ := by
    have hneg : Tendsto (fun w : E ↦ -w) (𝓝 0) (𝓝 0) := by
      simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : E))).tendsto
    simpa only [sub_eq_add_neg, norm_neg] using hneg.eventually hψ_pos
  filter_upwards [hadd, hsub, hψ_pos, hψ_neg] with w hw_add hw_sub hpos hneg
  have hmid : (1 / 2 : ℝ) • (x₀ + w) + (1 / 2 : ℝ) • (x₀ - w) = x₀ := by module
  have hconv := hφ.2 hw_add hw_sub (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid, smul_eq_mul, smul_eq_mul] at hconv
  have hup : φ (x₀ + w) - φ x₀ - Λ w ≤ ‖ψ (x₀ + w) - ψ x₀ - Λ w‖ := by
    have h1 := hle (x₀ + w) hw_add
    have h2 : ψ (x₀ + w) - ψ x₀ - Λ w ≤ ‖ψ (x₀ + w) - ψ x₀ - Λ w‖ := by
      rw [Real.norm_eq_abs]; exact le_abs_self _
    linarith
  have hlo : -‖ψ (x₀ - w) - ψ x₀ - Λ (-w)‖ ≤ φ (x₀ + w) - φ x₀ - Λ w := by
    have h1 := hle (x₀ - w) hw_sub
    have hΛ : Λ (-w) = -Λ w := map_neg Λ w
    have h2 : -‖ψ (x₀ - w) - ψ x₀ - Λ (-w)‖ ≤ -(ψ (x₀ - w) - ψ x₀ - Λ (-w)) := by
      rw [Real.norm_eq_abs]; exact neg_le_neg (le_abs_self _)
    linarith
  rw [Real.norm_eq_abs, abs_le]; exact ⟨(neg_le_neg hneg).trans hlo, hup.trans hpos⟩

private lemma minimizedHamiltonian_adj_subgradient
    {H U_type : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℝ → H → U_type → H} {L : ℝ → H → U_type → ℝ} {Ω : Set U_type}
    {t : ℝ} {S : Set H} {x_star p p' : H} {u_star : U_type}
    (hu_mem : u_star ∈ Ω) (hx_star_int : x_star ∈ interior S)
    (hmin : ∀ u ∈ Ω, Dynamics.pontryaginHamiltonian f L t x_star p u_star ≤
      Dynamics.pontryaginHamiltonian f L t x_star p u)
    (hH_grad : HasFDerivAt
      (fun y ↦ Dynamics.pontryaginHamiltonian f L t y p u_star) (innerSL ℝ (-p')) x_star)
    (hbdd : ∀ y ∈ S, BddBelow ((fun u ↦ Dynamics.pontryaginHamiltonian f L t y p u) '' Ω))
    (hconv : ConvexOn ℝ S (fun y ↦ Dynamics.minimizedHamiltonian f L Ω t y p)) :
    ∀ y ∈ S, -inner ℝ p' (y - x_star) ≤
      Dynamics.minimizedHamiltonian f L Ω t y p -
        Dynamics.minimizedHamiltonian f L Ω t x_star p := by
  have hgrad := convexOn_hasFDerivAt_of_le_hasFDerivAt hconv hx_star_int
    (fun y hy ↦ Dynamics.minimizedHamiltonian_le (hbdd y hy) hu_mem)
    (Dynamics.eq_minimizedHamiltonian_of_isMinOn hu_mem (fun u hu ↦ hmin u hu)) hH_grad
  intro y hy
  simpa only [inner_neg_left] using
    ConvexOn.hasFDerivAt_inner_sub_le hconv (interior_subset hx_star_int) hy hgrad

/-- **Section 6 Finite-Horizon Arrow's Theorem (free right endpoint).** -/
theorem arrow_theorem_finiteHorizon_freeEndpoint
    {H U_type : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℝ → H → U_type → H} {L : ℝ → H → U_type → ℝ} {Φ : H → ℝ} {Ω : Set U_type}
    {a b : ℝ} (hab : a ≤ b) {x₀ : H} {S : Set H} {x_star : ℝ → H} {u_star : ℝ → U_type}
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess f L Ω a b x₀ x_star u_star)
    (hx_star_S : ∀ t ∈ Ioo a b, x_star t ∈ interior S)
    {p p' : ℝ → H} {F_p : Finset ℝ} (hp_cont : ContinuousOn p (Icc a b))
    (hp'_int : IntervalIntegrable p' volume a b)
    (hp_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t ∈ Ioo a b, ∀ u ∈ Ω, Dynamics.pontryaginHamiltonian f L t (x_star t) (p t)
      (u_star t) ≤ Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hH_grad : ∀ t ∈ Ioo a b, HasFDerivAt
      (fun y ↦ Dynamics.pontryaginHamiltonian f L t y (p t) (u_star t)) (innerSL ℝ (-p' t))
      (x_star t))
    (hbdd : ∀ t ∈ Ioo a b, ∀ y ∈ S,
      BddBelow ((fun u ↦ Dynamics.pontryaginHamiltonian f L t y (p t) u) '' Ω))
    (hconv : ∀ t ∈ Ioo a b, ConvexOn ℝ S (fun y ↦ Dynamics.minimizedHamiltonian f L Ω t y (p t)))
    (hΦ_conv : ConvexOn ℝ univ Φ) (hΦ_grad : HasFDerivAt Φ (innerSL ℝ (p b)) (x_star b))
    {x : ℝ → H} {u : ℝ → U_type}
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess f L Ω a b x₀ x u)
    (hx_S : ∀ t ∈ Ioo a b, x t ∈ S) :
    Dynamics.bolzaCost L Φ a b x_star u_star ≤ Dynamics.bolzaCost L Φ a b x u :=
  Dynamics.bolzaCost_le_of_arrow_free_endpoint hab hadm_star
    (fun t ht ↦ interior_subset (hx_star_S t ht)) hp_cont hp'_int hp_deriv hmin hbdd
    (fun t ht ↦ minimizedHamiltonian_adj_subgradient
      (((Dynamics.isPiecewiseAdmissibleProcess_iff).mp hadm_star).2.2.1 t
        (Ioo_subset_Icc_self ht))
      (hx_star_S t ht) (hmin t ht) (hH_grad t ht) (hbdd t ht) (hconv t ht))
    (fun _ ↦ ConvexOn.hasFDerivAt_inner_sub_le hΦ_conv (mem_univ _) (mem_univ _) hΦ_grad)
    hadm hx_S

/-- **Section 6 Finite-Horizon Arrow's Theorem with time-varying control sets
`U : ℝ → Set U_type`.** Matching `(1010)` and `(1049)` with `u t ∈ U t` on `[a, b]`. -/
theorem arrow_theorem_finiteHorizon_timeVarying
    {H U_type : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℝ → H → U_type → H} {L : ℝ → H → U_type → ℝ} {Φ : H → ℝ} {U : ℝ → Set U_type}
    {a b : ℝ} (hab : a ≤ b) {x₀ : H} {S : Set H} {x_star : ℝ → H} {u_star : ℝ → U_type}
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess f L univ a b x₀ x_star u_star)
    (hu_star_mem : ∀ t ∈ Icc a b, u_star t ∈ U t)
    (hx_star_S : ∀ t ∈ Ioo a b, x_star t ∈ interior S)
    {p p' : ℝ → H} {F_p : Finset ℝ} (hp_cont : ContinuousOn p (Icc a b))
    (hp'_int : IntervalIntegrable p' volume a b)
    (hp_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t ∈ Ioo a b, ∀ u ∈ U t, Dynamics.pontryaginHamiltonian f L t (x_star t) (p t)
      (u_star t) ≤ Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hH_grad : ∀ t ∈ Ioo a b, HasFDerivAt
      (fun y ↦ Dynamics.pontryaginHamiltonian f L t y (p t) (u_star t)) (innerSL ℝ (-p' t))
      (x_star t))
    (hbdd : ∀ t ∈ Ioo a b, ∀ y ∈ S,
      BddBelow ((fun u ↦ Dynamics.pontryaginHamiltonian f L t y (p t) u) '' U t))
    (hconv : ∀ t ∈ Ioo a b,
      ConvexOn ℝ S (fun y ↦ Dynamics.minimizedHamiltonian f L (U t) t y (p t)))
    (hΦ_conv : ConvexOn ℝ univ Φ) (hΦ_grad : HasFDerivAt Φ (innerSL ℝ (p b)) (x_star b))
    {x : ℝ → H} {u : ℝ → U_type}
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess f L univ a b x₀ x u)
    (hu_mem : ∀ t ∈ Icc a b, u t ∈ U t) (hx_S : ∀ t ∈ Ioo a b, x t ∈ S) :
    Dynamics.bolzaCost L Φ a b x_star u_star ≤ Dynamics.bolzaCost L Φ a b x u := by
  classical
  obtain ⟨hx_star_a, hx_star_cont, -, hf_star_int, hL_star_int, F_star, hdx_star⟩ :=
    (Dynamics.isPiecewiseAdmissibleProcess_iff).mp hadm_star
  obtain ⟨hx_a, hx_cont, -, hf_int, hL_int, F_x, hdx⟩ :=
    (Dynamics.isPiecewiseAdmissibleProcess_iff).mp hadm
  let F : Finset ℝ := F_x ∪ F_star ∪ F_p
  have hx_sub_cont : ContinuousOn (fun s ↦ x s - x_star s) (Icc a b) := hx_cont.sub hx_star_cont
  have hdx_sub : ∀ t ∈ Ioo a b \ (F : Set ℝ),
      HasDerivAt (fun s ↦ x s - x_star s) (f t (x t) (u t) - f t (x_star t) (u_star t)) t :=
    fun t ht ↦ (hdx t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr
        (Finset.mem_union_left F_p (Finset.mem_union_left F_star h)))⟩).sub
      (hdx_star t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr
        (Finset.mem_union_left F_p (Finset.mem_union_right F_x h)))⟩)
  have hdp_F : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt p (p' t) t := fun t ht ↦
    hp_deriv t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right _ h))⟩
  have hibp := intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset
    hab hx_sub_cont hp_cont (hf_int.sub hf_star_int) hp'_int hdx_sub hdp_F
  rw [hx_a, hx_star_a, sub_self, inner_zero_right, sub_zero] at hibp
  have hint_rhs := intervalIntegral.intervalIntegrable_inner_add_of_continuousOn
    hab hx_sub_cont hp_cont (hf_int.sub hf_star_int) hp'_int
  have hrun_le : -inner ℝ (p b) (x b - x_star b) ≤
      (∫ t in a..b, L t (x t) (u t)) - ∫ t in a..b, L t (x_star t) (u_star t) := by
    rw [← intervalIntegral.integral_sub hL_int hL_star_int, ← hibp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hab hint_rhs.neg
      (hL_int.sub hL_star_int) fun t ht_Ioo ↦ ?_
    have hut := hu_mem t (Ioo_subset_Icc_self ht_Ioo)
    have hustar := hu_star_mem t (Ioo_subset_Icc_self ht_Ioo)
    have hmin_eq := Dynamics.eq_minimizedHamiltonian_of_isMinOn hustar
      (fun v hv ↦ hmin t ht_Ioo v hv)
    have hmin_le := Dynamics.minimizedHamiltonian_le (hbdd t ht_Ioo (x t) (hx_S t ht_Ioo)) hut
    have hadj_t := minimizedHamiltonian_adj_subgradient hustar (hx_star_S t ht_Ioo)
      (hmin t ht_Ioo) (hH_grad t ht_Ioo) (hbdd t ht_Ioo) (hconv t ht_Ioo) (x t) (hx_S t ht_Ioo)
    rw [hmin_eq] at hadj_t
    have hH_le : -inner ℝ (p' t) (x t - x_star t) ≤
        Dynamics.pontryaginHamiltonian f L t (x t) (p t) (u t) -
          Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) := by linarith
    simp only [Dynamics.pontryaginHamiltonian_apply] at hH_le
    linarith [inner_sub_right (𝕜 := ℝ) (p t) (f t (x t) (u t)) (f t (x_star t) (u_star t))]
  have hΦ := ConvexOn.hasFDerivAt_inner_sub_le hΦ_conv (mem_univ (x_star b)) (mem_univ (x b))
    hΦ_grad
  simp only [Dynamics.bolzaCost_apply]; linarith

/-- **Section 6 Global Finite-Horizon Arrow's Theorem in `EuclideanSpace ℝ (Fin n)`.** -/
theorem arrow_theorem_finiteHorizon_global_euclidean
    {n : ℕ} {U_type : Type*}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → U_type → EuclideanSpace ℝ (Fin n)}
    {L : ℝ → EuclideanSpace ℝ (Fin n) → U_type → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set U_type} {a b : ℝ} (hab : a ≤ b)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x_star : ℝ → EuclideanSpace ℝ (Fin n)} {u_star : ℝ → U_type}
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess f L Ω a b x₀ x_star u_star)
    {p p' : ℝ → EuclideanSpace ℝ (Fin n)} {F_p : Finset ℝ}
    (hp_cont : ContinuousOn p (Icc a b)) (hp'_int : IntervalIntegrable p' volume a b)
    (hp_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t ∈ Ioo a b, ∀ u ∈ Ω, Dynamics.pontryaginHamiltonian f L t (x_star t) (p t)
      (u_star t) ≤ Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hH_grad : ∀ t ∈ Ioo a b, HasFDerivAt
      (fun y ↦ Dynamics.pontryaginHamiltonian f L t y (p t) (u_star t)) (innerSL ℝ (-p' t))
      (x_star t))
    (hbdd : ∀ t ∈ Ioo a b, ∀ y : EuclideanSpace ℝ (Fin n),
      BddBelow ((fun u ↦ Dynamics.pontryaginHamiltonian f L t y (p t) u) '' Ω))
    (hconv : ∀ t ∈ Ioo a b,
      ConvexOn ℝ univ (fun y ↦ Dynamics.minimizedHamiltonian f L Ω t y (p t)))
    (hΦ_conv : ConvexOn ℝ univ Φ) (hΦ_grad : HasFDerivAt Φ (innerSL ℝ (p b)) (x_star b))
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → U_type}
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess f L Ω a b x₀ x u) :
    Dynamics.bolzaCost L Φ a b x_star u_star ≤ Dynamics.bolzaCost L Φ a b x u :=
  arrow_theorem_finiteHorizon_freeEndpoint hab hadm_star (fun _ _ ↦ by simp) hp_cont hp'_int
    hp_deriv hmin hH_grad (fun t ht y _ ↦ hbdd t ht y) hconv hΦ_conv hΦ_grad hadm
    (fun _ _ ↦ mem_univ _)

/-- **Section 6 Local Finite-Horizon Arrow's Theorem on an open convex ball.** -/
theorem arrow_theorem_finiteHorizon_local
    {H U_type : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℝ → H → U_type → H} {L : ℝ → H → U_type → ℝ} {Φ : H → ℝ} {Ω : Set U_type}
    {a b : ℝ} (hab : a ≤ b) {x₀ c : H} {r : ℝ} {x_star : ℝ → H} {u_star : ℝ → U_type}
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess f L Ω a b x₀ x_star u_star)
    (hx_star_ball : ∀ t ∈ Icc a b, x_star t ∈ Metric.ball c r)
    {p p' : ℝ → H} {F_p : Finset ℝ} (hp_cont : ContinuousOn p (Icc a b))
    (hp'_int : IntervalIntegrable p' volume a b)
    (hp_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t ∈ Ioo a b, ∀ u ∈ Ω, Dynamics.pontryaginHamiltonian f L t (x_star t) (p t)
      (u_star t) ≤ Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hH_grad : ∀ t ∈ Ioo a b, HasFDerivAt
      (fun y ↦ Dynamics.pontryaginHamiltonian f L t y (p t) (u_star t)) (innerSL ℝ (-p' t))
      (x_star t))
    (hbdd : ∀ t ∈ Ioo a b, ∀ y ∈ Metric.ball c r,
      BddBelow ((fun u ↦ Dynamics.pontryaginHamiltonian f L t y (p t) u) '' Ω))
    (hconv : ∀ t ∈ Ioo a b,
      ConvexOn ℝ (Metric.ball c r) (fun y ↦ Dynamics.minimizedHamiltonian f L Ω t y (p t)))
    (hΦ_conv : ConvexOn ℝ (Metric.ball c r) Φ)
    (hΦ_grad : HasFDerivAt Φ (innerSL ℝ (p b)) (x_star b))
    {x : ℝ → H} {u : ℝ → U_type}
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess f L Ω a b x₀ x u)
    (hx_ball : ∀ t ∈ Icc a b, x t ∈ Metric.ball c r) :
    Dynamics.bolzaCost L Φ a b x_star u_star ≤ Dynamics.bolzaCost L Φ a b x u := by
  have hadj : ∀ t ∈ Ioo a b, ∀ y ∈ Metric.ball c r, -inner ℝ (p' t) (y - x_star t) ≤
      Dynamics.minimizedHamiltonian f L Ω t y (p t) -
        Dynamics.minimizedHamiltonian f L Ω t (x_star t) (p t) :=
    fun t ht ↦ minimizedHamiltonian_adj_subgradient
      (((Dynamics.isPiecewiseAdmissibleProcess_iff).mp hadm_star).2.2.1 t
        (Ioo_subset_Icc_self ht))
      (by rw [Metric.isOpen_ball.interior_eq]; exact hx_star_ball t (Ioo_subset_Icc_self ht))
      (hmin t ht) (hH_grad t ht) (hbdd t ht) (hconv t ht)
  have hrun := Dynamics.intervalIntegral_sub_ge_inner_of_arrow hab hadm_star
    (fun t ht ↦ hx_star_ball t (Ioo_subset_Icc_self ht)) hp_cont hp'_int hp_deriv hmin hbdd hadj
    hadm (fun t ht ↦ hx_ball t (Ioo_subset_Icc_self ht))
  rw [← neg_sub (x b), inner_neg_right] at hrun
  have hΦ := ConvexOn.hasFDerivAt_inner_sub_le hΦ_conv
    (hx_star_ball b ⟨hab, le_rfl⟩) (hx_ball b ⟨hab, le_rfl⟩) hΦ_grad
  simp only [Dynamics.bolzaCost_apply]; linarith

end FiniteHorizonArrow

/-! ### Section 6.1: Infinite-horizon conditions, erratum, and counter-terrorism sufficiency -/

section InfiniteHorizonArrow

/-- **Section 6.1 Positivity-Transversality Erratum.** In the autonomous discounted setting
(`r = 2`, `x₀ = 1`, compact convex `Ω = [0, 1]`, `C²` smooth `f(x, u) = x - u`,
`F(x, u) = x + u²`), `(x_star ≡ 1, u_star ≡ 1)` with `p(t) = e^{-2 t} + e^{-t}` satisfies PMP,
global convexity of `H⁰`, `p(t) → 0`, `p(t) x_star(t) → 0`, and `lim_{T → ∞} p(T) x(T) ≥ 0` for
every admissible `(x, u)`, yet `u_comp ≡ 1/2` achieves cost `7 / 8 < 1`. -/
theorem erratum_sec61_positivity_transversality :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ x u ↦ x - u
    let L : ℝ → ℝ → ℝ → ℝ := fun t x u ↦ (x + u ^ 2) * Real.exp (-2 * t)
    let Ω : Set ℝ := Icc 0 1
    let x_star : ℝ → ℝ := fun _ ↦ 1
    let u_star : ℝ → ℝ := fun _ ↦ 1
    let p : ℝ → ℝ := fun t ↦ Real.exp (-2 * t) + Real.exp (-t)
    let x_comp : ℝ → ℝ := fun t ↦ (1 + Real.exp t) / 2
    let u_comp : ℝ → ℝ := fun _ ↦ 1 / 2
    IsCompact Ω ∧ Convex ℝ Ω ∧
      ContDiff ℝ 2 (fun xu : ℝ × ℝ ↦ xu.1 - xu.2) ∧
      ContDiff ℝ 2 (fun xu : ℝ × ℝ ↦ xu.1 + xu.2 ^ 2) ∧
      Dynamics.IsInfiniteHorizonProcess f L Ω 0 1 x_star u_star ∧
      (∀ t ≥ 0, HasDerivAt p (-Real.exp (-2 * t) - p t) t) ∧
      (∀ t ≥ 0, ∀ u ∈ Ω, Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
        Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) u) ∧
      (∀ t ≥ 0, ConvexOn ℝ univ (fun y ↦ Dynamics.minimizedHamiltonian f L Ω t y (p t))) ∧
      Tendsto p atTop (𝓝 0) ∧ Tendsto (fun T ↦ p T * x_star T) atTop (𝓝 0) ∧
      (∀ x u : ℝ → ℝ, Dynamics.IsInfiniteHorizonProcess f L Ω 0 1 x u →
        ∃ M : ℝ, 0 ≤ M ∧ Tendsto (fun T ↦ p T * x T) atTop (𝓝 M)) ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, L t (x_star t) (u_star t)) atTop (𝓝 (1 : ℝ)) ∧
      Dynamics.IsInfiniteHorizonProcess f L Ω 0 1 x_comp u_comp ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, L t (x_comp t) (u_comp t)) atTop (𝓝 (7 / 8 : ℝ)) ∧
      (7 / 8 : ℝ) < 1 := by
  dsimp only
  obtain ⟨hadm_star, hp_d, hmin, hconv, hp0, hpos_tr, hJ_star, hadm_c, hJ_c, hlt⟩ :=
    Dynamics.sharpness_infiniteHorizon_positivity_transversality_fails
  have hp_xstar_zero : Tendsto (fun T ↦ (Real.exp (-2 * T) + Real.exp (-T)) * (1 : ℝ)) atTop
      (𝓝 0) := by simpa only [mul_one] using hp0
  exact ⟨isCompact_Icc, convex_Icc 0 1, contDiff_fst.sub contDiff_snd,
    contDiff_fst.add (contDiff_snd.pow 2), hadm_star, hp_d, hmin, hconv, hp0,
    hp_xstar_zero, hpos_tr, hJ_star, hadm_c, hJ_c, hlt⟩

/-- **Repaired Section 6.1 infinite-horizon Arrow sufficiency** under frequent `-ε` transversality
`-ε ≤ inner ℝ (p T) (x_star T - x T)`, without assumed differentiability of `H⁰`. -/
theorem arrow_infiniteHorizon_repaired
    {H U_type : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℝ → H → U_type → H} {L : ℝ → H → U_type → ℝ} {Ω : Set U_type}
    {a : ℝ} {x₀ : H} {S : Set H} {x_star : ℝ → H} {u_star : ℝ → U_type}
    (hadm_star : Dynamics.IsInfiniteHorizonProcess f L Ω a x₀ x_star u_star)
    (hx_star_S : ∀ t > a, x_star t ∈ interior S)
    {p p' : ℝ → H} {F_p : ℝ → Finset ℝ}
    (hp_cont : ∀ T : ℝ, a ≤ T → ContinuousOn p (Icc a T))
    (hp'_int : ∀ T : ℝ, a ≤ T → IntervalIntegrable p' volume a T)
    (hp_deriv : ∀ T : ℝ, a ≤ T → ∀ t ∈ Ioo a T \ (F_p T : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t > a, ∀ u ∈ Ω, Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
      Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hH_grad : ∀ t > a, HasFDerivAt
      (fun y ↦ Dynamics.pontryaginHamiltonian f L t y (p t) (u_star t)) (innerSL ℝ (-p' t))
      (x_star t))
    (hbdd : ∀ t > a, ∀ y ∈ S,
      BddBelow ((fun u ↦ Dynamics.pontryaginHamiltonian f L t y (p t) u) '' Ω))
    (hconv : ∀ t > a, ConvexOn ℝ S (fun y ↦ Dynamics.minimizedHamiltonian f L Ω t y (p t)))
    {x : ℝ → H} {u : ℝ → U_type}
    (hadm : Dynamics.IsInfiniteHorizonProcess f L Ω a x₀ x u) (hx_S : ∀ t > a, x t ∈ S)
    {J_star J : ℝ}
    (hJ_star : Tendsto (fun T ↦ ∫ t in a..T, L t (x_star t) (u_star t)) atTop (𝓝 J_star))
    (hJ : Tendsto (fun T ↦ ∫ t in a..T, L t (x t) (u t)) atTop (𝓝 J))
    (htrans : ∀ ε > 0, ∃ᶠ T in atTop, -ε ≤ inner ℝ (p T) (x_star T - x T)) :
    J_star ≤ J :=
  Dynamics.improperIntegral_le_of_arrow_frequently hadm_star
    (fun t ht ↦ interior_subset (hx_star_S t ht)) hp_cont hp'_int hp_deriv hmin hbdd
    (fun t ht ↦ minimizedHamiltonian_adj_subgradient
      (((Dynamics.isPiecewiseAdmissibleProcess_iff).mp (hadm_star t ht.le)).2.2.1 t
        ⟨ht.le, le_rfl⟩)
      (hx_star_S t ht) (hmin t ht) (hH_grad t ht) (hbdd t ht) (hconv t ht))
    hadm hx_S hJ_star hJ htrans

private lemma hasFDerivAt_of_hasDerivAt_real {φ : ℝ → ℝ} {c x : ℝ} (h : HasDerivAt φ c x) :
    HasFDerivAt φ (innerSL ℝ c) x :=
  h.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun y ↦ by simp [smul_eq_mul, mul_comm])

private lemma frequently_neg_le_mul_of_tendsto_zero {p Δ : ℝ → ℝ} {B : ℝ}
    (hp_zero : Tendsto p atTop (𝓝 0)) (hΔ_bdd : ∀ᶠ T in atTop, |Δ T| ≤ B) :
    ∀ ε > 0, ∃ᶠ T in atTop, -ε ≤ inner ℝ (p T) (Δ T) := by
  intro ε hε
  obtain ⟨B', hB'0, hB'⟩ : ∃ B' : ℝ, 0 < B' ∧ B ≤ B' := ⟨max 1 B, by positivity, le_max_right 1 B⟩
  have hp_ev : ∀ᶠ T in atTop, |p T| < ε / B' := eventually_atTop.mpr (by
    simpa only [Real.dist_eq, sub_zero] using
      (Metric.tendsto_atTop.mp hp_zero) (ε / B') (div_pos hε hB'0))
  refine (hp_ev.and hΔ_bdd).frequently.mono fun T ⟨hpT, hΔT⟩ ↦ ?_
  have h1 : |p T * Δ T| ≤ |p T| * B' := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΔT.trans hB') (abs_nonneg _)
  have h2 : |p T| * B' < ε := by
    calc |p T| * B' < (ε / B') * B' := (mul_lt_mul_iff_left₀ hB'0).mpr hpT
      _ = ε := div_mul_cancel₀ ε hB'0.ne'
  have h3 := neg_le_abs (p T * Δ T)
  rw [Real.inner_apply, mul_comm]; linarith

/-- **Local Arrow sufficiency for the linear-cost counter-terrorism problem.** -/
theorem counterTerror_linear_local_arrow_optimality
    (p : CounterTerrorParams) (hp : p.Admissible)
    {S : Set ℝ} (hS_open : IsOpen S) (hS_sub : S ⊆ Ioi 0)
    {x₀ : ℝ} {x_star : ℝ → ℝ} {uv_star : ℝ → ℝ × ℝ}
    (hadm_star : Dynamics.IsInfiniteHorizonProcess (vecFlow p) (linearCost p) controlSet
      0 x₀ x_star uv_star) (hx_star_S : ∀ t > 0, x_star t ∈ S)
    {lam : ℝ → ℝ} {F_lam : ℝ → Finset ℝ}
    (hlam_cont : ∀ T : ℝ, 0 ≤ T → ContinuousOn lam (Icc 0 T))
    (hlam_nonneg : ∀ t > 0, 0 ≤ lam t)
    (hlam'_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable
      (fun t ↦ -(p.c * Real.exp (-p.r * t) +
        lam t * flowDerivX p (x_star t) (uv_star t).1 (uv_star t).2)) volume 0 T)
    (hlam_deriv : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Ioo 0 T \ (F_lam T : Set ℝ),
      HasDerivAt lam (-(p.c * Real.exp (-p.r * t) +
        lam t * flowDerivX p (x_star t) (uv_star t).1 (uv_star t).2)) t)
    (hmin : ∀ t > 0, ∀ uv ∈ controlSet,
      linearHamiltonian p t (x_star t) (uv_star t).1 (uv_star t).2 (lam t) ≤
        linearHamiltonian p t (x_star t) uv.1 uv.2 (lam t))
    (hconv : ∀ t > 0, ConvexOn ℝ S
      (fun y ↦ Dynamics.minimizedHamiltonian (vecFlow p) (linearCost p) controlSet t y (lam t)))
    {x : ℝ → ℝ} {uv : ℝ → ℝ × ℝ}
    (hadm : Dynamics.IsInfiniteHorizonProcess (vecFlow p) (linearCost p) controlSet 0 x₀ x uv)
    (hx_S : ∀ t > 0, x t ∈ S) {J_star J B : ℝ}
    (hJ_star : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, linearCost p t (x_star t) (uv_star t))
      atTop (𝓝 J_star))
    (hJ : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, linearCost p t (x t) (uv t)) atTop (𝓝 J))
    (hlam_zero : Tendsto lam atTop (𝓝 0))
    (hx_bdd : ∀ᶠ T in atTop, |x_star T - x T| ≤ B) : J_star ≤ J := by
  obtain ⟨_, hρ, hk, _, _, _, hβ, _, hγ, _, _⟩ := (CounterTerrorParams.admissible_iff p).mp hp
  refine arrow_infiniteHorizon_repaired (S := S) hadm_star
    (fun t ht ↦ by rw [hS_open.interior_eq]; exact hx_star_S t ht)
    hlam_cont hlam'_int hlam_deriv
    (fun t ht w hw ↦ by simpa only [pontryaginHamiltonian_linearCost_eq] using hmin t ht w hw)
    (fun t ht ↦ ?_)
    (fun t ht y hy ↦ bddBelow_pontryaginHamiltonian_linearCost_image p t hβ.le hγ hρ hk.le
      (hlam_nonneg t ht) (hS_sub hy))
    hconv hadm hx_S hJ_star hJ (frequently_neg_le_mul_of_tendsto_zero hlam_zero hx_bdd)
  have hderiv := hasDerivAt_linearHamiltonian_x p t (hS_sub (hx_star_S t ht))
    (uv_star t).1 (uv_star t).2 (lam t)
  have heq : (fun y ↦ Dynamics.pontryaginHamiltonian (vecFlow p) (linearCost p) t y
      (lam t) (uv_star t)) =
      fun y ↦ linearHamiltonian p t y (uv_star t).1 (uv_star t).2 (lam t) :=
    funext fun y ↦ pontryaginHamiltonian_linearCost_eq p t y (lam t) (uv_star t)
  rw [heq]; simpa only [neg_neg] using hasFDerivAt_of_hasDerivAt_real hderiv

/-- **Local Arrow sufficiency for the Section 6.2 quadratic-cost counter-terrorism problem.** -/
theorem counterTerror_quad_local_arrow_optimality
    (p : CounterTerrorParams) (hp : p.Admissible)
    {S : Set ℝ} (hS_open : IsOpen S) (hS_sub : S ⊆ Ioi 0)
    {x₀ : ℝ} {x_star : ℝ → ℝ} {uv_star : ℝ → ℝ × ℝ}
    (hadm_star : Dynamics.IsInfiniteHorizonProcess (vecFlow p) (quadCost p) controlSet
      0 x₀ x_star uv_star) (hx_star_S : ∀ t > 0, x_star t ∈ S)
    {lam : ℝ → ℝ} {F_lam : ℝ → Finset ℝ}
    (hlam_cont : ∀ T : ℝ, 0 ≤ T → ContinuousOn lam (Icc 0 T))
    (hlam_nonneg : ∀ t > 0, 0 ≤ lam t)
    (hlam'_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable
      (fun t ↦ -(2 * p.c * x_star t * Real.exp (-p.r * t) +
        lam t * flowDerivX p (x_star t) (uv_star t).1 (uv_star t).2)) volume 0 T)
    (hlam_deriv : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Ioo 0 T \ (F_lam T : Set ℝ),
      HasDerivAt lam (-(2 * p.c * x_star t * Real.exp (-p.r * t) +
        lam t * flowDerivX p (x_star t) (uv_star t).1 (uv_star t).2)) t)
    (hmin : ∀ t > 0, ∀ uv ∈ controlSet,
      quadHamiltonian p t (x_star t) (uv_star t).1 (uv_star t).2 (lam t) ≤
        quadHamiltonian p t (x_star t) uv.1 uv.2 (lam t))
    (hconv : ∀ t > 0, ConvexOn ℝ S
      (fun y ↦ Dynamics.minimizedHamiltonian (vecFlow p) (quadCost p) controlSet t y (lam t)))
    {x : ℝ → ℝ} {uv : ℝ → ℝ × ℝ}
    (hadm : Dynamics.IsInfiniteHorizonProcess (vecFlow p) (quadCost p) controlSet 0 x₀ x uv)
    (hx_S : ∀ t > 0, x t ∈ S) {J_star J B : ℝ}
    (hJ_star : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, quadCost p t (x_star t) (uv_star t))
      atTop (𝓝 J_star))
    (hJ : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, quadCost p t (x t) (uv t)) atTop (𝓝 J))
    (hlam_zero : Tendsto lam atTop (𝓝 0))
    (hx_bdd : ∀ᶠ T in atTop, |x_star T - x T| ≤ B) : J_star ≤ J := by
  obtain ⟨_, hρ, hk, _, _, _, hβ, _, hγ, _, _⟩ := (CounterTerrorParams.admissible_iff p).mp hp
  refine arrow_infiniteHorizon_repaired (S := S) hadm_star
    (fun t ht ↦ by rw [hS_open.interior_eq]; exact hx_star_S t ht)
    hlam_cont hlam'_int hlam_deriv
    (fun t ht w hw ↦ by simpa only [pontryaginHamiltonian_quadCost_eq] using hmin t ht w hw)
    (fun t ht ↦ ?_)
    (fun t ht y hy ↦ bddBelow_pontryaginHamiltonian_quadCost_image p t hβ.le hγ hρ hk.le
      (hlam_nonneg t ht) (hS_sub hy))
    hconv hadm hx_S hJ_star hJ (frequently_neg_le_mul_of_tendsto_zero hlam_zero hx_bdd)
  have hderiv := hasDerivAt_quadHamiltonian_x p t (hS_sub (hx_star_S t ht))
    (uv_star t).1 (uv_star t).2 (lam t)
  have heq : (fun y ↦ Dynamics.pontryaginHamiltonian (vecFlow p) (quadCost p) t y
      (lam t) (uv_star t)) =
      fun y ↦ quadHamiltonian p t y (uv_star t).1 (uv_star t).2 (lam t) :=
    funext fun y ↦ pontryaginHamiltonian_quadCost_eq p t y (lam t) (uv_star t)
  rw [heq]; simpa only [neg_neg] using hasFDerivAt_of_hasDerivAt_real hderiv

end InfiniteHorizonArrow

/-! ### Section 6.2: Derived Hamiltonians `H⁰`, derivatives `H⁰_x` and `H⁰_{xx}`, and witnesses -/

section DerivedHamiltonian

/-- Derived (minimized) Pontryagin Hamiltonian `H⁰(t, x, λ)` for the linear-cost problem. -/
@[expose] noncomputable def linearDerivedH (p : CounterTerrorParams) (t x lam : ℝ) : ℝ :=
  linearHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam

lemma linearDerivedH_def (p : CounterTerrorParams) : linearDerivedH p = fun t x lam ↦
    linearHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam := rfl

@[simp, grind =]
lemma linearDerivedH_apply (p : CounterTerrorParams) (t x lam : ℝ) : linearDerivedH p t x lam =
    linearHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam := rfl

/-- Equivalence of `linearDerivedH` with `Dynamics.minimizedHamiltonian`. -/
theorem linearDerivedH_eq_minimizedHamiltonian (p : CounterTerrorParams) (hp : p.Admissible)
    (t : ℝ) {x lam : ℝ} (hlam : 0 ≤ lam) (hx : 0 < x) :
    linearDerivedH p t x lam =
      Dynamics.minimizedHamiltonian (vecFlow p) (linearCost p) controlSet t x lam := by
  obtain ⟨_, hρ, hk, _, _, _, hβ, _, hγ, _, _⟩ := (CounterTerrorParams.admissible_iff p).mp hp
  rw [linearDerivedH_apply, minimizedHamiltonian_linearCost_eq p t hβ.le hγ hρ hk.le hlam hx]

/-- Derived (minimized) Pontryagin Hamiltonian `H⁰(t, x, λ)` for the Section 6.2 quadratic-cost
problem (`L1192--1200`). -/
@[expose] noncomputable def quadDerivedH (p : CounterTerrorParams) (t x lam : ℝ) : ℝ :=
  quadHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam

lemma quadDerivedH_def (p : CounterTerrorParams) : quadDerivedH p = fun t x lam ↦
    quadHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam := rfl

@[simp, grind =]
lemma quadDerivedH_apply (p : CounterTerrorParams) (t x lam : ℝ) : quadDerivedH p t x lam =
    quadHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam := rfl

/-- Equivalence of `quadDerivedH` with `Dynamics.minimizedHamiltonian`. -/
theorem quadDerivedH_eq_minimizedHamiltonian (p : CounterTerrorParams) (hp : p.Admissible)
    (t : ℝ) {x lam : ℝ} (hlam : 0 ≤ lam) (hx : 0 < x) :
    quadDerivedH p t x lam =
      Dynamics.minimizedHamiltonian (vecFlow p) (quadCost p) controlSet t x lam := by
  obtain ⟨_, hρ, hk, _, _, _, hβ, _, hγ, _, _⟩ := (CounterTerrorParams.admissible_iff p).mp hp
  rw [quadDerivedH_apply, minimizedHamiltonian_quadCost_eq p t hβ.le hγ hρ hk.le hlam hx]

/-- Closed-form second state derivative `H⁰_{xx}` for `quadCost` above `switchingPoint p`. -/
@[expose] noncomputable def quadDerivedHXX (p : CounterTerrorParams) (t x lam : ℝ) : ℝ :=
  let u := optWater p t x lam; let v := optFire p t x lam
  let hxu := -(p.β * lam * p.θ * x ^ (p.θ - 1) / (1 + u))
  let huu := 2 * Real.exp (-p.r * t) + p.β * lam * x ^ p.θ / (1 + u) ^ 2
  let hxv := lam * (p.ρ * p.k * p.α * x ^ (p.α - 1) - p.γ / (1 + v))
  let hvv := 2 * Real.exp (-p.r * t) + lam * p.γ * x / (1 + v) ^ 2
  2 * p.c * Real.exp (-p.r * t) + lam * flowDerivXX p x u v - hxu ^ 2 / huu - hxv ^ 2 / hvv

lemma quadDerivedHXX_def (p : CounterTerrorParams) : quadDerivedHXX p = fun t x lam ↦
    let u := optWater p t x lam; let v := optFire p t x lam
    let hxu := -(p.β * lam * p.θ * x ^ (p.θ - 1) / (1 + u))
    let huu := 2 * Real.exp (-p.r * t) + p.β * lam * x ^ p.θ / (1 + u) ^ 2
    let hxv := lam * (p.ρ * p.k * p.α * x ^ (p.α - 1) - p.γ / (1 + v))
    let hvv := 2 * Real.exp (-p.r * t) + lam * p.γ * x / (1 + v) ^ 2
    2 * p.c * Real.exp (-p.r * t) + lam * flowDerivXX p x u v - hxu ^ 2 / huu - hxv ^ 2 / hvv := rfl

@[simp, grind =]
lemma quadDerivedHXX_apply (p : CounterTerrorParams) (t x lam : ℝ) :
    quadDerivedHXX p t x lam = 2 * p.c * Real.exp (-p.r * t) +
      lam * flowDerivXX p x (optWater p t x lam) (optFire p t x lam) -
      (-(p.β * lam * p.θ * x ^ (p.θ - 1) / (1 + optWater p t x lam))) ^ 2 /
        (2 * Real.exp (-p.r * t) + p.β * lam * x ^ p.θ / (1 + optWater p t x lam) ^ 2) -
      (lam * (p.ρ * p.k * p.α * x ^ (p.α - 1) - p.γ / (1 + optFire p t x lam))) ^ 2 /
        (2 * Real.exp (-p.r * t) + lam * p.γ * x / (1 + optFire p t x lam) ^ 2) := rfl

/-- Closed-form second state derivative `H⁰_{xx}` for `linearCost` above `switchingPoint p`. -/
@[expose] noncomputable def linearDerivedHXX (p : CounterTerrorParams) (t x lam : ℝ) : ℝ :=
  let u := optWater p t x lam; let v := optFire p t x lam
  let hxu := -(p.β * lam * p.θ * x ^ (p.θ - 1) / (1 + u))
  let huu := 2 * Real.exp (-p.r * t) + p.β * lam * x ^ p.θ / (1 + u) ^ 2
  let hxv := lam * (p.ρ * p.k * p.α * x ^ (p.α - 1) - p.γ / (1 + v))
  let hvv := 2 * Real.exp (-p.r * t) + lam * p.γ * x / (1 + v) ^ 2
  lam * flowDerivXX p x u v - hxu ^ 2 / huu - hxv ^ 2 / hvv

lemma linearDerivedHXX_def (p : CounterTerrorParams) : linearDerivedHXX p = fun t x lam ↦
    let u := optWater p t x lam; let v := optFire p t x lam
    let hxu := -(p.β * lam * p.θ * x ^ (p.θ - 1) / (1 + u))
    let huu := 2 * Real.exp (-p.r * t) + p.β * lam * x ^ p.θ / (1 + u) ^ 2
    let hxv := lam * (p.ρ * p.k * p.α * x ^ (p.α - 1) - p.γ / (1 + v))
    let hvv := 2 * Real.exp (-p.r * t) + lam * p.γ * x / (1 + v) ^ 2
    lam * flowDerivXX p x u v - hxu ^ 2 / huu - hxv ^ 2 / hvv := rfl

@[simp, grind =]
lemma linearDerivedHXX_apply (p : CounterTerrorParams) (t x lam : ℝ) :
    linearDerivedHXX p t x lam =
      lam * flowDerivXX p x (optWater p t x lam) (optFire p t x lam) -
      (-(p.β * lam * p.θ * x ^ (p.θ - 1) / (1 + optWater p t x lam))) ^ 2 /
        (2 * Real.exp (-p.r * t) + p.β * lam * x ^ p.θ / (1 + optWater p t x lam) ^ 2) -
      (lam * (p.ρ * p.k * p.α * x ^ (p.α - 1) - p.γ / (1 + optFire p t x lam))) ^ 2 /
        (2 * Real.exp (-p.r * t) + lam * p.γ * x / (1 + optFire p t x lam) ^ 2) := rfl

private lemma linearDerivedH_eq_quadDerivedH_sub (p : CounterTerrorParams) (t x lam : ℝ) :
    linearDerivedH p t x lam =
      quadDerivedH p t x lam - (p.c * x ^ 2 - p.c * x) * Real.exp (-p.r * t) := by
  simp only [linearDerivedH_apply, quadDerivedH_apply, linearHamiltonian_apply,
    quadHamiltonian_apply]; ring

private lemma hasDerivAt_quad_sub_linear (p : CounterTerrorParams) (t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (p.c * y ^ 2 - p.c * y) * Real.exp (-p.r * t))
      ((2 * p.c * x - p.c) * Real.exp (-p.r * t)) x :=
  (((((hasDerivAt_id' x).pow 2).const_mul p.c).sub ((hasDerivAt_id' x).const_mul p.c)).mul_const
    (Real.exp (-p.r * t))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv
    (by ring)

private lemma optFirePos_eq_optFire_of_switchingPoint_lt (p : CounterTerrorParams)
    (hp : p.StrictAdmissible) (t : ℝ) {x lam : ℝ} (hlam : 0 < lam)
    (hxS : switchingPoint p < x) : optFirePos p t x lam = optFire p t x lam := by
  obtain ⟨hadm, hρ, hα, _, _⟩ := (CounterTerrorParams.strictAdmissible_iff p).mp hp
  obtain ⟨_, _, hk, _, _, _, _, _, hγ, _, _⟩ := (CounterTerrorParams.admissible_iff p).mp hadm
  have hx : 0 < x := (switchingPoint_pos p hρ hk hγ).trans hxS
  have hnot : ¬ p.γ * x ≤ p.ρ * p.k * x ^ p.α := by
    rw [le_switchingPoint_iff p hρ hk hγ hα hx]; exact not_le_of_gt hxS
  rw [optFirePos_apply, max_eq_right
    ((optFire_pos_iff p t hlam hx hk.le hρ.le).mpr (lt_of_not_ge hnot)).le]

private lemma exp_neg_mul_exp_rt (r t : ℝ) : Real.exp (-r * t) * Real.exp (r * t) = 1 := by
  rw [← Real.exp_add, show -r * t + r * t = 0 by ring, Real.exp_zero]

private lemma hasDerivAt_optWater (p : CounterTerrorParams) (t : ℝ) {x lam : ℝ}
    (hβ : 0 ≤ p.β) (hlam : 0 ≤ lam) (hx : 0 < x) :
    HasDerivAt (fun y ↦ optWater p t y lam)
      (-(-(p.β * lam * p.θ * x ^ (p.θ - 1) / (1 + optWater p t x lam))) /
        (2 * Real.exp (-p.r * t) + p.β * lam * x ^ p.θ / (1 + optWater p t x lam) ^ 2)) x := by
  set u := optWater p t x lam
  set g : ℝ → ℝ := fun y ↦ 2 * p.β * lam * Real.exp (p.r * t) * y ^ p.θ + 1
  have hxθ : 0 < x ^ p.θ := Real.rpow_pos_of_pos hx _
  have hexp_pos : 0 < Real.exp (p.r * t) := Real.exp_pos _
  have hg_pos : 0 < g x := by
    have ht : 0 ≤ 2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ := by positivity
    dsimp [g]; linarith
  have hg_d := ((Real.hasDerivAt_rpow_const (p := p.θ) (Or.inl hx.ne')).const_mul
    (2 * p.β * lam * Real.exp (p.r * t))).add_const 1
  refine ((((hg_d.sqrt hg_pos.ne').sub_const 1).div_const 2).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp [optWater_apply])).congr_deriv ?_
  have hs_eq : Real.sqrt (g x) = 2 * u + 1 := by simp only [u, g, optWater_apply]; ring
  have hu_nn : 0 ≤ u := optWater_nonneg p t hβ hx.le hlam
  have h1u : 0 < 1 + u := by linarith
  have hs_pos : 0 < 2 * u + 1 := by linarith
  have hstat : 2 * u * Real.exp (-p.r * t) - p.β * lam * x ^ p.θ / (1 + u) = 0 :=
    (hasDerivAt_linearHamiltonian_u_eq_zero_iff p t hβ hlam hx (by linarith)).mpr rfl
  have hE := exp_neg_mul_exp_rt p.r t
  set huu := 2 * Real.exp (-p.r * t) + p.β * lam * x ^ p.θ / (1 + u) ^ 2
  have hhuu_pos : 0 < huu := by
    have hexp_n : 0 < Real.exp (-p.r * t) := Real.exp_pos _
    have hn : 0 ≤ p.β * lam * x ^ p.θ / (1 + u) ^ 2 := by positivity
    dsimp [huu]; linarith
  have hhuu_eq : huu * (1 + u) = 2 * (2 * u + 1) * Real.exp (-p.r * t) := by
    have hdiv : p.β * lam * x ^ p.θ / (1 + u) ^ 2 * (1 + u) =
        p.β * lam * x ^ p.θ / (1 + u) := by field_simp [h1u.ne']
    have h1 : huu * (1 + u) * Real.exp (p.r * t) = 2 * (2 * u + 1) := by
      calc huu * (1 + u) * Real.exp (p.r * t)
          = 2 * (1 + u) * (Real.exp (-p.r * t) * Real.exp (p.r * t)) +
              (p.β * lam * x ^ p.θ / (1 + u) ^ 2 * (1 + u)) * Real.exp (p.r * t) := by
                dsimp [huu]; ring
        _ = 2 * (1 + u) * 1 + (2 * u * Real.exp (-p.r * t)) * Real.exp (p.r * t) := by
              rw [hE, hdiv, sub_eq_zero.mp hstat]
        _ = 2 * (2 * u + 1) := by rw [mul_assoc (2 * u), hE]; ring
    calc huu * (1 + u) = (huu * (1 + u) * Real.exp (p.r * t)) * Real.exp (-p.r * t) := by
          rw [mul_assoc (huu * (1 + u)), mul_comm (Real.exp (p.r * t)), hE, mul_one]
      _ = 2 * (2 * u + 1) * Real.exp (-p.r * t) := by rw [h1]
  rw [hs_eq]; refine eq_div_of_mul_eq hhuu_pos.ne' ?_
  calc 2 * p.β * lam * Real.exp (p.r * t) * (p.θ * x ^ (p.θ - 1)) / (2 * (2 * u + 1)) / 2 * huu
      = p.β * lam * p.θ * x ^ (p.θ - 1) * Real.exp (p.r * t) * (huu * (1 + u)) /
          (2 * (2 * u + 1) * (1 + u)) := by field_simp [hs_pos.ne', h1u.ne']
    _ = p.β * lam * p.θ * x ^ (p.θ - 1) * Real.exp (p.r * t) *
          (2 * (2 * u + 1) * Real.exp (-p.r * t)) / (2 * (2 * u + 1) * (1 + u)) := by
          rw [hhuu_eq]
    _ = p.β * lam * p.θ * x ^ (p.θ - 1) * (Real.exp (-p.r * t) * Real.exp (p.r * t)) /
          (1 + u) := by field_simp [hs_pos.ne', h1u.ne']
    _ = -(-(p.β * lam * p.θ * x ^ (p.θ - 1) / (1 + u))) := by rw [hE]; ring

private lemma hasDerivAt_optFire (p : CounterTerrorParams) (t : ℝ) {x lam : ℝ}
    (hγ : 0 < p.γ) (hlam : 0 < lam) (hx : 0 < x) :
    HasDerivAt (fun y ↦ optFire p t y lam)
      (-(lam * (p.ρ * p.k * p.α * x ^ (p.α - 1) - p.γ / (1 + optFire p t x lam))) /
        (2 * Real.exp (-p.r * t) + lam * p.γ * x / (1 + optFire p t x lam) ^ 2)) x := by
  set v := optFire p t x lam
  set A : ℝ → ℝ := fun y ↦ p.k * lam * p.ρ * Real.exp (p.r * t) * y ^ p.α
  set C : ℝ → ℝ := fun y ↦ p.γ * lam * y * Real.exp (p.r * t)
  set rad : ℝ → ℝ := fun y ↦ (A y - 2) ^ 2 + 8 * C y
  have hexp_pos : 0 < Real.exp (p.r * t) := Real.exp_pos _
  have hrad_pos : 0 < rad x := by
    have hC : 0 < C x := by dsimp [C]; positivity
    dsimp [rad]; linarith [sq_nonneg (A x - 2)]
  set A' : ℝ := p.k * lam * p.ρ * Real.exp (p.r * t) * (p.α * x ^ (p.α - 1))
  set C' : ℝ := p.γ * lam * Real.exp (p.r * t)
  have hA_d : HasDerivAt A A' x :=
    (Real.hasDerivAt_rpow_const (p := p.α) (Or.inl hx.ne')).const_mul _
  have hC_d : HasDerivAt C C' x :=
    (((hasDerivAt_id' x).const_mul (p.γ * lam)).mul_const (Real.exp (p.r * t))).congr_deriv
      (by dsimp [C']; ring)
  have hrad_d : HasDerivAt rad (2 * (A x - 2) * A' + 8 * C') x :=
    (((hA_d.sub_const 2).pow 2).congr_deriv (by ring)).add (hC_d.const_mul 8)
  refine (((((hrad_d.sqrt hrad_pos.ne').sub hA_d).sub_const 2).div_const 4).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by
      simp only [Pi.sub_apply, rad, A, C, optFire_apply]; ring_nf)).congr_deriv ?_
  have hs_eq : Real.sqrt (rad x) = 4 * v + A x + 2 := by
    simp only [v, rad, A, C, optFire_apply]; ring_nf
  have hs_pos : 0 < 4 * v + A x + 2 := hs_eq ▸ Real.sqrt_pos.mpr hrad_pos
  have hv_gt : -1 < v := neg_one_lt_optFire p t hlam hγ hx
  have h1v : 0 < 1 + v := by linarith
  have hE := exp_neg_mul_exp_rt p.r t
  have hstat : 2 * v * Real.exp (-p.r * t) +
      lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v)) = 0 :=
    (hasDerivAt_linearHamiltonian_v_eq_zero_iff p t hγ hlam hx hv_gt).mpr rfl
  set hvv := 2 * Real.exp (-p.r * t) + lam * p.γ * x / (1 + v) ^ 2
  have hhvv_pos : 0 < hvv := by
    have hexp_n : 0 < Real.exp (-p.r * t) := Real.exp_pos _
    have hn : 0 ≤ lam * p.γ * x / (1 + v) ^ 2 := by positivity
    dsimp [hvv]; linarith
  have hhvv_eq' : hvv * (1 + v) = (4 * v + A x + 2) * Real.exp (-p.r * t) := by
    have hdiv : lam * p.γ * x / (1 + v) ^ 2 * (1 + v) = lam * (p.γ * x / (1 + v)) := by
      field_simp [h1v.ne']
    have hsub : lam * (p.γ * x / (1 + v)) =
        2 * v * Real.exp (-p.r * t) + lam * p.k * p.ρ * x ^ p.α := by linarith
    have h1 : hvv * (1 + v) * Real.exp (p.r * t) = 4 * v + A x + 2 := by
      calc hvv * (1 + v) * Real.exp (p.r * t)
          = 2 * (1 + v) * (Real.exp (-p.r * t) * Real.exp (p.r * t)) +
              (lam * p.γ * x / (1 + v) ^ 2 * (1 + v)) * Real.exp (p.r * t) := by
                dsimp [hvv]; ring
        _ = 2 * (1 + v) * 1 +
              (2 * v * Real.exp (-p.r * t) + lam * p.k * p.ρ * x ^ p.α) * Real.exp (p.r * t) := by
              rw [hE, hdiv, hsub]
        _ = 4 * v + A x + 2 := by dsimp [A]; rw [add_mul, mul_assoc (2 * v), hE]; ring
    calc hvv * (1 + v) = (hvv * (1 + v) * Real.exp (p.r * t)) * Real.exp (-p.r * t) := by
          rw [mul_assoc (hvv * (1 + v)), mul_comm (Real.exp (p.r * t)), hE, mul_one]
      _ = (4 * v + A x + 2) * Real.exp (-p.r * t) := by rw [h1]
  rw [hs_eq, show ((2 * (A x - 2) * A' + 8 * C') / (2 * (4 * v + A x + 2)) - A') / 4 =
      (C' - (1 + v) * A') / (4 * v + A x + 2) by field_simp [hs_pos.ne']; ring]
  refine eq_div_of_mul_eq hhvv_pos.ne' ?_
  calc (C' - (1 + v) * A') / (4 * v + A x + 2) * hvv
      = (C' - (1 + v) * A') * (hvv * (1 + v)) / ((4 * v + A x + 2) * (1 + v)) := by
          field_simp [hs_pos.ne', h1v.ne']
    _ = (C' - (1 + v) * A') * ((4 * v + A x + 2) * Real.exp (-p.r * t)) /
          ((4 * v + A x + 2) * (1 + v)) := by rw [hhvv_eq']
    _ = C' * Real.exp (-p.r * t) / (1 + v) - A' * Real.exp (-p.r * t) := by
          rw [show (C' - (1 + v) * A') * ((4 * v + A x + 2) * Real.exp (-p.r * t)) =
              (4 * v + A x + 2) * ((C' - (1 + v) * A') * Real.exp (-p.r * t)) by ring,
            show (4 * v + A x + 2) * (1 + v) = (4 * v + A x + 2) * (1 + v) by rfl,
            mul_div_mul_left _ _ hs_pos.ne']
          field_simp [h1v.ne']
    _ = -(lam * (p.ρ * p.k * p.α * x ^ (p.α - 1) - p.γ / (1 + v))) := by
          dsimp [A', C']
          rw [show p.γ * lam * Real.exp (p.r * t) * Real.exp (-p.r * t) =
              p.γ * lam * (Real.exp (-p.r * t) * Real.exp (p.r * t)) by ring,
            show p.k * lam * p.ρ * Real.exp (p.r * t) * (p.α * x ^ (p.α - 1)) *
              Real.exp (-p.r * t) = p.k * lam * p.ρ * (p.α * x ^ (p.α - 1)) *
              (Real.exp (-p.r * t) * Real.exp (p.r * t)) by ring, hE]
          ring

private lemma hasDerivAt_flow_comp (p : CounterTerrorParams) {x : ℝ} (hx : 0 < x)
    {u v : ℝ → ℝ} {u' v' : ℝ} (hu_gt : -1 < u x) (hv_gt : -1 < v x)
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun y ↦ flow p y (u y) (v y))
      (flowDerivX p x (u x) (v x) - (p.β * x ^ p.θ / (1 + u x)) * u' +
        (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v x)) * v') x := by
  have h1u : 1 + u x ≠ 0 := by linarith
  have h1v : 1 + v x ≠ 0 := by linarith
  have hin := (((hv.const_mul p.ρ).const_add 1).mul_const p.k).mul
    (Real.hasDerivAt_rpow_const (p := p.α) (Or.inl hx.ne'))
  have ho1 : HasDerivAt (fun y ↦ p.μ * y) p.μ x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul p.μ
  have ho2 := (((hu.const_add 1).log h1u).const_mul p.β).mul
    (Real.hasDerivAt_rpow_const (p := p.θ) (Or.inl hx.ne'))
  have ho3 := (((hv.const_add 1).log h1v).const_mul p.γ).mul (hasDerivAt_id' x)
  refine (((((hin.const_add p.τ).sub ho1).sub ho2).sub ho3).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by
      simp only [Pi.sub_apply, Pi.mul_apply, flow_apply])).congr_deriv
    (by simp only [flowDerivX_apply]; field_simp [h1u, h1v]; ring)

private lemma hasDerivAt_quadHamiltonian_comp (p : CounterTerrorParams) (t : ℝ) {x lam : ℝ}
    (hx : 0 < x) {u v : ℝ → ℝ} {u' v' : ℝ} (hu_gt : -1 < u x) (hv_gt : -1 < v x)
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun y ↦ quadHamiltonian p t y (u y) (v y) lam)
      ((2 * p.c * x * Real.exp (-p.r * t) + lam * flowDerivX p x (u x) (v x)) +
        (2 * u x * Real.exp (-p.r * t) - p.β * lam * x ^ p.θ / (1 + u x)) * u' +
        (2 * v x * Real.exp (-p.r * t) +
          lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v x))) * v') x := by
  have hsq_x : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x :=
    ((hasDerivAt_id' x).pow 2).congr_deriv (by ring)
  have hsq_u : HasDerivAt (fun y : ℝ ↦ (u y) ^ 2) (2 * u x * u') x :=
    ((hu.pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hsq_v : HasDerivAt (fun y : ℝ ↦ (v y) ^ 2) (2 * v x * v') x :=
    ((hv.pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hcost := (((hsq_x.const_mul p.c).add hsq_u).add hsq_v).mul_const (Real.exp (-p.r * t))
  have hfl := (hasDerivAt_flow_comp p hx hu_gt hv_gt hu hv).const_mul lam
  refine ((hcost.add hfl).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv
    (by ring)
  simp only [Pi.add_apply, quadHamiltonian_apply]

/-- **First state derivative `H⁰_x` of `quadDerivedH` strictly above `switchingPoint p`.** -/
theorem hasDerivAt_quadDerivedH_above (p : CounterTerrorParams) (hp : p.StrictAdmissible)
    (t : ℝ) {x lam : ℝ} (hlam : 0 < lam) (hxS : switchingPoint p < x) :
    HasDerivAt (fun y ↦ quadDerivedH p t y lam)
      (2 * p.c * x * Real.exp (-p.r * t) +
        lam * flowDerivX p x (optWater p t x lam) (optFirePos p t x lam)) x := by
  obtain ⟨hadm, hρ, _, _, _⟩ := (CounterTerrorParams.strictAdmissible_iff p).mp hp
  obtain ⟨_, _, hk, _, _, _, hβ, _, hγ, _, _⟩ := (CounterTerrorParams.admissible_iff p).mp hadm
  have hx : 0 < x := (switchingPoint_pos p hρ hk hγ).trans hxS
  have hu_gt : -1 < optWater p t x lam := neg_one_lt_optWater p t hβ.le hx.le hlam.le
  have hv_gt : -1 < optFire p t x lam := neg_one_lt_optFire p t hlam hγ hx
  have hcomp := hasDerivAt_quadHamiltonian_comp p t (lam := lam) hx hu_gt hv_gt
    (hasDerivAt_optWater p t hβ.le hlam.le hx) (hasDerivAt_optFire p t hγ hlam hx)
  have hHu : 2 * optWater p t x lam * Real.exp (-p.r * t) -
      p.β * lam * x ^ p.θ / (1 + optWater p t x lam) = 0 :=
    (hasDerivAt_linearHamiltonian_u_eq_zero_iff p t hβ.le hlam.le hx hu_gt).mpr rfl
  have hHv : 2 * optFire p t x lam * Real.exp (-p.r * t) +
      lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + optFire p t x lam)) = 0 :=
    (hasDerivAt_linearHamiltonian_v_eq_zero_iff p t hγ hlam hx hv_gt).mpr rfl
  have hev : (fun y ↦ quadHamiltonian p t y (optWater p t y lam) (optFire p t y lam) lam) =ᶠ[𝓝 x]
      fun y ↦ quadDerivedH p t y lam := by
    filter_upwards [Ioi_mem_nhds hxS] with y hy
    rw [quadDerivedH_apply, optFirePos_eq_optFire_of_switchingPoint_lt p hp t hlam hy]
  refine (hcomp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [hHu, hHv, optFirePos_eq_optFire_of_switchingPoint_lt p hp t hlam hxS]; ring

/-- **First state derivative `H⁰_x` of `linearDerivedH` strictly above `switchingPoint p`.** -/
theorem hasDerivAt_linearDerivedH_above (p : CounterTerrorParams) (hp : p.StrictAdmissible)
    (t : ℝ) {x lam : ℝ} (hlam : 0 < lam) (hxS : switchingPoint p < x) :
    HasDerivAt (fun y ↦ linearDerivedH p t y lam)
      (p.c * Real.exp (-p.r * t) +
        lam * flowDerivX p x (optWater p t x lam) (optFirePos p t x lam)) x := by
  have hsub :=
    (hasDerivAt_quadDerivedH_above p hp t hlam hxS).sub (hasDerivAt_quad_sub_linear p t x)
  refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv (by ring)
  simp only [Pi.sub_apply]; exact linearDerivedH_eq_quadDerivedH_sub p t y lam

/-- **First state derivative `H⁰_x` of `quadDerivedH` strictly below `switchingPoint p`.** -/
theorem hasDerivAt_quadDerivedH_below (p : CounterTerrorParams) (hp : p.StrictAdmissible)
    (t : ℝ) {x lam : ℝ} (hlam : 0 ≤ lam) (hx : 0 < x) (hxS : x < switchingPoint p) :
    HasDerivAt (fun y ↦ quadDerivedH p t y lam)
      (2 * p.c * x * Real.exp (-p.r * t) +
        lam * flowDerivX p x (optWater p t x lam) (optFirePos p t x lam)) x := by
  obtain ⟨hadm, _, _, _, _⟩ := (CounterTerrorParams.strictAdmissible_iff p).mp hp
  obtain ⟨_, _, _, _, _, _, hβ, _, _, _, _⟩ := (CounterTerrorParams.admissible_iff p).mp hadm
  have hu_gt : -1 < optWater p t x lam := neg_one_lt_optWater p t hβ.le hx.le hlam
  have hcomp := hasDerivAt_quadHamiltonian_comp p t (lam := lam) hx hu_gt (by norm_num)
    (hasDerivAt_optWater p t hβ.le hlam hx) (hasDerivAt_const x (0 : ℝ))
  have hHu : 2 * optWater p t x lam * Real.exp (-p.r * t) -
      p.β * lam * x ^ p.θ / (1 + optWater p t x lam) = 0 :=
    (hasDerivAt_linearHamiltonian_u_eq_zero_iff p t hβ.le hlam hx hu_gt).mpr rfl
  have hev : (fun y ↦ quadHamiltonian p t y (optWater p t y lam) 0 lam) =ᶠ[𝓝 x]
      fun y ↦ quadDerivedH p t y lam := by
    filter_upwards [Ioo_mem_nhds hx hxS] with y hy
    rw [quadDerivedH_apply, optFirePos_eq_zero_of_le_switchingPoint p hp t hlam hy.1 hy.2.le]
  refine (hcomp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [hHu, optFirePos_eq_zero_of_le_switchingPoint p hp t hlam hx hxS.le]; ring

/-- **First state derivative `H⁰_x` of `linearDerivedH` strictly below `switchingPoint p`.** -/
theorem hasDerivAt_linearDerivedH_below (p : CounterTerrorParams) (hp : p.StrictAdmissible)
    (t : ℝ) {x lam : ℝ} (hlam : 0 ≤ lam) (hx : 0 < x) (hxS : x < switchingPoint p) :
    HasDerivAt (fun y ↦ linearDerivedH p t y lam)
      (p.c * Real.exp (-p.r * t) +
        lam * flowDerivX p x (optWater p t x lam) (optFirePos p t x lam)) x := by
  have hsub := (hasDerivAt_quadDerivedH_below p hp t hlam hx hxS).sub
    (hasDerivAt_quad_sub_linear p t x)
  refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv (by ring)
  simp only [Pi.sub_apply]; exact linearDerivedH_eq_quadDerivedH_sub p t y lam

private lemma hasDerivAt_flowDerivX_comp (p : CounterTerrorParams) {x : ℝ} (hx : 0 < x)
    {u v : ℝ → ℝ} {u' v' : ℝ} (hu_gt : -1 < u x) (hv_gt : -1 < v x)
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun y ↦ flowDerivX p y (u y) (v y))
      (flowDerivXX p x (u x) (v x) - (p.β * p.θ * x ^ (p.θ - 1) / (1 + u x)) * u' +
        (p.ρ * p.k * p.α * x ^ (p.α - 1) - p.γ / (1 + v x)) * v') x := by
  have h1u : 1 + u x ≠ 0 := by linarith
  have h1v : 1 + v x ≠ 0 := by linarith
  have ht1 := ((((hv.const_mul p.ρ).const_add 1).mul_const p.k).mul_const p.α).mul
    (Real.hasDerivAt_rpow_const (p := p.α - 1) (Or.inl hx.ne'))
  have ht2 := ((((hu.const_add 1).log h1u).const_mul p.β).mul_const p.θ).mul
    (Real.hasDerivAt_rpow_const (p := p.θ - 1) (Or.inl hx.ne'))
  have ht3 := ((hv.const_add 1).log h1v).const_mul p.γ
  refine ((((ht1.sub_const p.μ).sub ht2).sub ht3).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · simp only [Pi.sub_apply, Pi.mul_apply, flowDerivX_apply]
  · simp only [flowDerivXX_apply]
    rw [show p.α - 1 - 1 = p.α - 2 by ring, show p.θ - 1 - 1 = p.θ - 2 by ring]
    field_simp [h1u, h1v]; ring

/-- **Exact second state derivative `H⁰_{xx}` above `switchingPoint p` (`quadCost`).** -/
theorem hasDerivAt_quadDerivedH_deriv_above (p : CounterTerrorParams)
    (hp : p.StrictAdmissible) (t : ℝ) {x lam : ℝ} (hlam : 0 < lam)
    (hxS : switchingPoint p < x) :
    HasDerivAt
      (fun y ↦ 2 * p.c * y * Real.exp (-p.r * t) +
        lam * flowDerivX p y (optWater p t y lam) (optFire p t y lam))
      (quadDerivedHXX p t x lam) x := by
  obtain ⟨hadm, hρ, _, _, _⟩ := (CounterTerrorParams.strictAdmissible_iff p).mp hp
  obtain ⟨_, _, hk, _, _, _, hβ, _, hγ, _, _⟩ := (CounterTerrorParams.admissible_iff p).mp hadm
  have hx : 0 < x := (switchingPoint_pos p hρ hk hγ).trans hxS
  have hu_gt : -1 < optWater p t x lam := neg_one_lt_optWater p t hβ.le hx.le hlam.le
  have hv_gt : -1 < optFire p t x lam := neg_one_lt_optFire p t hlam hγ hx
  have hu_d := hasDerivAt_optWater p t hβ.le hlam.le hx
  have hv_d := hasDerivAt_optFire p t hγ hlam hx
  have hfl := (hasDerivAt_flowDerivX_comp p hx hu_gt hv_gt hu_d hv_d).const_mul lam
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * p.c * y * Real.exp (-p.r * t))
      (2 * p.c * Real.exp (-p.r * t)) x :=
    (((hasDerivAt_id' x).const_mul (2 * p.c)).mul_const (Real.exp (-p.r * t))).congr_deriv (by ring)
  refine ((hlin.add hfl).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [quadDerivedHXX_apply]; ring

/-- **Exact second state derivative `H⁰_{xx}` above `switchingPoint p` (`linearCost`).** -/
theorem hasDerivAt_linearDerivedH_deriv_above (p : CounterTerrorParams)
    (hp : p.StrictAdmissible) (t : ℝ) {x lam : ℝ} (hlam : 0 < lam)
    (hxS : switchingPoint p < x) :
    HasDerivAt
      (fun y ↦ p.c * Real.exp (-p.r * t) +
        lam * flowDerivX p y (optWater p t y lam) (optFire p t y lam))
      (linearDerivedHXX p t x lam) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * p.c * y * Real.exp (-p.r * t))
      (2 * p.c * Real.exp (-p.r * t)) x :=
    (((hasDerivAt_id' x).const_mul (2 * p.c)).mul_const (Real.exp (-p.r * t))).congr_deriv (by ring)
  have htot := ((hasDerivAt_quadDerivedH_deriv_above p hp t hlam hxS).sub hlin).const_add
    (p.c * Real.exp (-p.r * t))
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · simp only [Pi.sub_apply]; ring
  · simp only [quadDerivedHXX_apply, linearDerivedHXX_apply]; ring

/-- **Second-derivative local convexity criterion for `minimizedHamiltonian` (`quadCost`).** -/
theorem convexOn_minimizedHamiltonian_quadCost_of_deriv2_nonneg
    (p : CounterTerrorParams) (hp : p.StrictAdmissible) (t : ℝ) {a b lam : ℝ}
    (haS : switchingPoint p < a) (hlam : 0 < lam)
    (hHxx : ∀ x ∈ Ioo a b, 0 ≤ quadDerivedHXX p t x lam) :
    ConvexOn ℝ (Ioo a b)
      (fun x ↦ Dynamics.minimizedHamiltonian (vecFlow p) (quadCost p) controlSet t x lam) := by
  obtain ⟨hadm, hρ, _, _, _⟩ := (CounterTerrorParams.strictAdmissible_iff p).mp hp
  obtain ⟨_, _, hk, _, _, _, _, _, hγ, _, _⟩ := (CounterTerrorParams.admissible_iff p).mp hadm
  have hS_pos : 0 < switchingPoint p := switchingPoint_pos p hρ hk hγ
  have hderiv1 : ∀ x ∈ Ioo a b, HasDerivAt (fun y ↦ quadDerivedH p t y lam)
      (2 * p.c * x * Real.exp (-p.r * t) +
        lam * flowDerivX p x (optWater p t x lam) (optFire p t x lam)) x := fun x hx ↦ by
    have hxS := haS.trans hx.1
    simpa only [optFirePos_eq_optFire_of_switchingPoint_lt p hp t hlam hxS] using
      hasDerivAt_quadDerivedH_above p hp t hlam hxS
  have hderiv2 : ∀ x ∈ Ioo a b, HasDerivAt (deriv (fun y ↦ quadDerivedH p t y lam))
      (quadDerivedHXX p t x lam) x := fun x hx ↦ by
    have hev : deriv (fun y ↦ quadDerivedH p t y lam) =ᶠ[𝓝 x]
        fun y ↦ 2 * p.c * y * Real.exp (-p.r * t) +
          lam * flowDerivX p y (optWater p t y lam) (optFire p t y lam) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy; exact (hderiv1 y hy).deriv
    exact (hasDerivAt_quadDerivedH_deriv_above p hp t hlam (haS.trans hx.1)).congr_of_eventuallyEq
      hev
  have hconv_q : ConvexOn ℝ (Ioo a b) (fun x ↦ quadDerivedH p t x lam) := by
    refine convexOn_of_deriv2_nonneg (convex_Ioo a b)
      (fun x hx ↦ (hderiv1 x hx).continuousAt.continuousWithinAt) ?_ ?_ ?_
    · rw [isOpen_Ioo.interior_eq]
      exact fun x hx ↦ (hderiv1 x hx).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioo.interior_eq]
      exact fun x hx ↦ (hderiv2 x hx).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioo.interior_eq]; intro x hx
      rw [Function.iterate_succ_apply, Function.iterate_one, (hderiv2 x hx).deriv]; exact hHxx x hx
  have heq_on : ∀ x ∈ Ioo a b,
      Dynamics.minimizedHamiltonian (vecFlow p) (quadCost p) controlSet t x lam =
        quadDerivedH p t x lam := fun x hx ↦
    (quadDerivedH_eq_minimizedHamiltonian p hadm t hlam.le ((hS_pos.trans haS).trans hx.1)).symm
  refine ⟨convex_Ioo a b, fun x hx y hy c d hc hd hcd ↦ ?_⟩
  dsimp only
  rw [heq_on x hx, heq_on y hy, heq_on (c • x + d • y) (convex_Ioo a b hx hy hc hd hcd)]
  exact hconv_q.2 hx hy hc hd hcd

/-- **Local Arrow optimality for Section 6.2 `quadCost` from `H⁰_{xx} ≥ 0`.** -/
theorem counterTerror_quad_local_optimality_of_deriv2_nonneg
    (p : CounterTerrorParams) (hp : p.StrictAdmissible) {a b : ℝ} (haS : switchingPoint p < a)
    {x₀ : ℝ} {x_star : ℝ → ℝ} {uv_star : ℝ → ℝ × ℝ}
    (hadm_star : Dynamics.IsInfiniteHorizonProcess (vecFlow p) (quadCost p) controlSet
      0 x₀ x_star uv_star) (hx_star_mem : ∀ t > 0, x_star t ∈ Ioo a b)
    {lam : ℝ → ℝ} {F_lam : ℝ → Finset ℝ}
    (hlam_cont : ∀ T : ℝ, 0 ≤ T → ContinuousOn lam (Icc 0 T))
    (hlam_pos : ∀ t > 0, 0 < lam t)
    (hlam'_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable
      (fun t ↦ -(2 * p.c * x_star t * Real.exp (-p.r * t) +
        lam t * flowDerivX p (x_star t) (uv_star t).1 (uv_star t).2)) volume 0 T)
    (hlam_deriv : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Ioo 0 T \ (F_lam T : Set ℝ),
      HasDerivAt lam (-(2 * p.c * x_star t * Real.exp (-p.r * t) +
        lam t * flowDerivX p (x_star t) (uv_star t).1 (uv_star t).2)) t)
    (hmin : ∀ t > 0, ∀ uv ∈ controlSet,
      quadHamiltonian p t (x_star t) (uv_star t).1 (uv_star t).2 (lam t) ≤
        quadHamiltonian p t (x_star t) uv.1 uv.2 (lam t))
    (hHxx : ∀ t > 0, ∀ x ∈ Ioo a b, 0 ≤ quadDerivedHXX p t x (lam t))
    (hlam_zero : Tendsto lam atTop (𝓝 0))
    {x : ℝ → ℝ} {uv : ℝ → ℝ × ℝ}
    (hadm : Dynamics.IsInfiniteHorizonProcess (vecFlow p) (quadCost p) controlSet 0 x₀ x uv)
    (hx_mem : ∀ t > 0, x t ∈ Ioo a b) {J_star J : ℝ}
    (hJ_star : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, quadCost p t (x_star t) (uv_star t))
      atTop (𝓝 J_star))
    (hJ : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, quadCost p t (x t) (uv t)) atTop (𝓝 J)) :
    J_star ≤ J := by
  obtain ⟨hadm_p, hρ, _, _, _⟩ := (CounterTerrorParams.strictAdmissible_iff p).mp hp
  obtain ⟨_, _, hk, _, _, _, _, _, hγ, _, _⟩ := (CounterTerrorParams.admissible_iff p).mp hadm_p
  have ha_pos : 0 < a := (switchingPoint_pos p hρ hk hγ).trans haS
  have hx_bdd : ∀ᶠ T in atTop, |x_star T - x T| ≤ b - a := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [abs_le]; constructor <;> linarith [(hx_star_mem T hT).1, (hx_star_mem T hT).2,
      (hx_mem T hT).1, (hx_mem T hT).2]
  exact counterTerror_quad_local_arrow_optimality p hadm_p isOpen_Ioo
    (fun _ hy ↦ ha_pos.trans hy.1) hadm_star hx_star_mem hlam_cont
    (fun t ht ↦ (hlam_pos t ht).le) hlam'_int hlam_deriv hmin
    (fun t ht ↦ convexOn_minimizedHamiltonian_quadCost_of_deriv2_nonneg p hp t haS
      (hlam_pos t ht) (hHxx t ht))
    hadm hx_mem hJ_star hJ hlam_zero hx_bdd

private lemma suffBaseCase_ρ_eq : baseCase.ρ = 1 := rfl
private lemma suffBaseCase_k_eq : baseCase.k = 1 / 20 := rfl
private lemma suffBaseCase_α_eq : baseCase.α = 3 / 4 := rfl
private lemma suffBaseCase_β_eq : baseCase.β = 1 / 100 := rfl
private lemma suffBaseCase_θ_eq : baseCase.θ = 1 / 10 := rfl
private lemma suffBaseCase_γ_eq : baseCase.γ = 1 / 10 := rfl
private lemma suffBaseCase_c_eq : baseCase.c = 1 := rfl
private lemma suffBaseCase_r_eq : baseCase.r = 1 / 20 := rfl

/-- Discounted scaling of `optWater`, `optFire`, and `quadDerivedHXX` along an exponential
costate `m * exp (-p.r * t)`. -/
theorem quadDerivedHXX_discounted (p : CounterTerrorParams) {t x m : ℝ} :
    optWater p t x (m * Real.exp (-p.r * t)) = optWater p 0 x m ∧
      optFire p t x (m * Real.exp (-p.r * t)) = optFire p 0 x m ∧
      quadDerivedHXX p t x (m * Real.exp (-p.r * t)) =
        Real.exp (-p.r * t) * quadDerivedHXX p 0 x m := by
  have hE := exp_neg_mul_exp_rt p.r t
  have hE_pos : 0 < Real.exp (-p.r * t) := Real.exp_pos _
  have hu : optWater p t x (m * Real.exp (-p.r * t)) = optWater p 0 x m := by
    rw [optWater_apply, optWater_apply, mul_zero, Real.exp_zero, mul_one]
    have hmul : 2 * p.β * (m * Real.exp (-p.r * t)) * Real.exp (p.r * t) * x ^ p.θ + 1 =
        2 * p.β * m * x ^ p.θ + 1 := by
      calc 2 * p.β * (m * Real.exp (-p.r * t)) * Real.exp (p.r * t) * x ^ p.θ + 1
          = 2 * p.β * m * (Real.exp (-p.r * t) * Real.exp (p.r * t)) * x ^ p.θ + 1 := by ring
        _ = 2 * p.β * m * x ^ p.θ + 1 := by rw [hE, mul_one]
    rw [hmul]
  have hv : optFire p t x (m * Real.exp (-p.r * t)) = optFire p 0 x m := by
    rw [optFire_apply, optFire_apply, mul_zero, Real.exp_zero, mul_one]
    have hA : p.k * (m * Real.exp (-p.r * t)) * p.ρ * Real.exp (p.r * t) * x ^ p.α =
        p.k * m * p.ρ * x ^ p.α := by
      calc p.k * (m * Real.exp (-p.r * t)) * p.ρ * Real.exp (p.r * t) * x ^ p.α
          = p.k * m * p.ρ * (Real.exp (-p.r * t) * Real.exp (p.r * t)) * x ^ p.α := by ring
        _ = p.k * m * p.ρ * x ^ p.α := by rw [hE, mul_one]
    have hC : 8 * p.γ * (m * Real.exp (-p.r * t)) * x * Real.exp (p.r * t) =
        8 * p.γ * m * x * 1 := by
      calc 8 * p.γ * (m * Real.exp (-p.r * t)) * x * Real.exp (p.r * t)
          = 8 * p.γ * m * x * (Real.exp (-p.r * t) * Real.exp (p.r * t)) := by ring
        _ = 8 * p.γ * m * x * 1 := by rw [hE]
    rw [hA, hC]
  refine ⟨hu, hv, ?_⟩
  rw [quadDerivedHXX_apply, quadDerivedHXX_apply, hu, hv, show -p.r * 0 = 0 by ring, Real.exp_zero,
    mul_one]
  set E := Real.exp (-p.r * t)
  set u0 := optWater p 0 x m; set v0 := optFire p 0 x m
  have h1 : (-(p.β * (m * E) * p.θ * x ^ (p.θ - 1) / (1 + u0))) ^ 2 /
      (2 * E + p.β * (m * E) * x ^ p.θ / (1 + u0) ^ 2) =
      E * ((-(p.β * m * p.θ * x ^ (p.θ - 1) / (1 + u0))) ^ 2 /
        (2 + p.β * m * x ^ p.θ / (1 + u0) ^ 2)) := by
    by_cases hden : 2 + p.β * m * x ^ p.θ / (1 + u0) ^ 2 = 0
    · have heq : 2 * E + p.β * (m * E) * x ^ p.θ / (1 + u0) ^ 2 =
          E * (2 + p.β * m * x ^ p.θ / (1 + u0) ^ 2) := by ring
      rw [heq, hden, mul_zero, div_zero, div_zero, mul_zero]
    · field_simp [hE_pos.ne', hden]
  have h2 : (m * E * (p.ρ * p.k * p.α * x ^ (p.α - 1) - p.γ / (1 + v0))) ^ 2 /
      (2 * E + m * E * p.γ * x / (1 + v0) ^ 2) =
      E * ((m * (p.ρ * p.k * p.α * x ^ (p.α - 1) - p.γ / (1 + v0))) ^ 2 /
        (2 + m * p.γ * x / (1 + v0) ^ 2)) := by
    by_cases hden : 2 + m * p.γ * x / (1 + v0) ^ 2 = 0
    · have heq : 2 * E + m * E * p.γ * x / (1 + v0) ^ 2 =
          E * (2 + m * p.γ * x / (1 + v0) ^ 2) := by ring
      rw [heq, hden, mul_zero, div_zero, div_zero, mul_zero]
    · field_simp [hE_pos.ne', hden]
  rw [h1, h2]; ring

/-- Uniform positivity of `quadDerivedHXX` and local convexity of `minimizedHamiltonian` on
`[1/2, 4/5]` for every `m ∈ [0, 22]` and discounted costate `m * exp (-baseCase.r * t)` at all
times `t : ℝ`. -/
theorem baseCase_quadDerivedHXX_pos_on_Icc_of_le {m : ℝ} (hm0 : 0 ≤ m) (hm22 : m ≤ 22) (t : ℝ) :
    (∀ x ∈ Icc (1 / 2 : ℝ) (4 / 5),
      0 < quadDerivedHXX baseCase t x (m * Real.exp (-baseCase.r * t))) ∧
      (0 < m → ConvexOn ℝ (Ioo (1 / 2) (4 / 5))
        (fun x ↦ Dynamics.minimizedHamiltonian (vecFlow baseCase) (quadCost baseCase) controlSet
          t x (m * Real.exp (-baseCase.r * t)))) := by
  have hpos0 : ∀ x ∈ Icc (1 / 2 : ℝ) (4 / 5), 0 < quadDerivedHXX baseCase 0 x m := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hx_le1 : x ≤ 1 := by linarith [hx.2]
    set u := optWater baseCase 0 x m; set v := optFire baseCase 0 x m
    have hu_nn : 0 ≤ u := optWater_nonneg baseCase 0 (by rw [suffBaseCase_β_eq]; norm_num)
      hx_pos.le hm0
    have hv_nn : 0 ≤ v := by
      dsimp only [v]
      rcases eq_or_lt_of_le hm0 with rfl | hm_pos
      · rw [optFire_lam_zero]
      · have hxS : switchingPoint baseCase < x := by
          rw [baseCase_switchingPoint_eq]; linarith [hx.1]
        have hnot : ¬ baseCase.γ * x ≤ baseCase.ρ * baseCase.k * x ^ baseCase.α := by
          rw [le_switchingPoint_iff baseCase (by rw [suffBaseCase_ρ_eq]; norm_num)
            (by rw [suffBaseCase_k_eq]; norm_num) (by rw [suffBaseCase_γ_eq]; norm_num)
            (by rw [suffBaseCase_α_eq]; norm_num) hx_pos]
          exact not_le_of_gt hxS
        exact ((optFire_pos_iff baseCase 0 hm_pos hx_pos (by rw [suffBaseCase_k_eq]; norm_num)
          (by rw [suffBaseCase_ρ_eq]; norm_num)).mpr (lt_of_not_ge hnot)).le
    have hx34_ge : (1 / 2 : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
      have h1 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 / 4 : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by norm_num)
          (by norm_num) (by norm_num : (3 / 4 : ℝ) ≤ 1)
      exact h1.trans (Real.rpow_le_rpow (by norm_num) hx.1 (by norm_num))
    have hv_lt : v < 1 / 2 := by
      dsimp only [v]
      rw [optFire_apply, suffBaseCase_k_eq, suffBaseCase_ρ_eq, suffBaseCase_r_eq,
        suffBaseCase_α_eq, suffBaseCase_γ_eq, mul_zero, Real.exp_zero, mul_one]
      set A : ℝ := (1 / 20 : ℝ) * m * 1 * x ^ (3 / 4 : ℝ)
      have hA_ge : m / 40 ≤ A := by dsimp [A]; nlinarith
      have hA_nn : 0 ≤ A := by dsimp [A]; positivity
      have hsqrt : Real.sqrt ((A - 2) ^ 2 + 8 * (1 / 10 : ℝ) * m * x * 1) < A + 4 := by
        rw [Real.sqrt_lt' (by linarith)]; nlinarith [hx.2]
      linarith
    have hx_14_ge : 1 ≤ x ^ (-(1 / 4 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx_pos hx_le1 (by norm_num)
    have hx_14_le : x ^ (-(1 / 4 : ℝ)) < 5 / 4 := by
      have h1 : x ^ (-(1 / 4 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1 (by norm_num)
      have h2 : (1 / 2 : ℝ) ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num)]; norm_num
      have h3 : (2 : ℝ) ^ (1 / 4 : ℝ) < 5 / 4 := lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]; norm_num)
      linarith
    have hx_54_le : x ^ (-(5 / 4 : ℝ)) ≤ 5 / 2 := by
      rw [show -(5 / 4 : ℝ) = (-1 : ℝ) + -(1 / 4 : ℝ) by norm_num, Real.rpow_add hx_pos,
        Real.rpow_neg_one]
      have hxinv : x⁻¹ ≤ 2 := by rw [inv_le_comm₀ hx_pos (by norm_num)]; linarith [hx.1]
      nlinarith [Real.rpow_pos_of_pos hx_pos (-(1 / 4 : ℝ)), inv_pos.mpr hx_pos]
    have hx_910_le : x ^ (-(9 / 10 : ℝ)) ≤ 2 := by
      have h1 : x ^ (-(9 / 10 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(9 / 10 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1 (by norm_num)
      have h2 : (1 / 2 : ℝ) ^ (-(9 / 10 : ℝ)) = (2 : ℝ) ^ (9 / 10 : ℝ) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num)]; norm_num
      have h3 : (2 : ℝ) ^ (9 / 10 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at h3; linarith
    rw [quadDerivedHXX_apply, flowDerivXX_apply, suffBaseCase_c_eq, suffBaseCase_r_eq,
      suffBaseCase_ρ_eq, suffBaseCase_k_eq, suffBaseCase_α_eq, suffBaseCase_β_eq,
      suffBaseCase_θ_eq, suffBaseCase_γ_eq, show -(1 / 20 : ℝ) * 0 = 0 by ring, Real.exp_zero,
      show (3 / 4 : ℝ) - 2 = -(5 / 4 : ℝ) by norm_num,
      show (1 / 10 : ℝ) - 2 = -(19 / 10 : ℝ) by norm_num,
      show (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) by norm_num,
      show (1 / 10 : ℝ) - 1 = -(9 / 10 : ℝ) by norm_num]
    have hwater_nn : 0 ≤ m * (-(1 / 100 : ℝ) * Real.log (1 + u) * (1 / 10) * ((1 / 10) - 1) *
        x ^ (-(19 / 10 : ℝ))) := by
      have hlog_nn : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
      have hpow_nn : 0 ≤ x ^ (-(19 / 10 : ℝ)) := Real.rpow_nonneg hx_pos.le _
      rw [show m * (-(1 / 100 : ℝ) * Real.log (1 + u) * (1 / 10) * ((1 / 10) - 1) *
        x ^ (-(19 / 10 : ℝ))) = (9 / 10000 : ℝ) * m * Real.log (1 + u) * x ^ (-(19 / 10 : ℝ))
        by ring]; positivity
    have hfire_bd : -(99 / 128 : ℝ) ≤
        m * ((1 + 1 * v) * (1 / 20) * (3 / 4) * ((3 / 4) - 1) * x ^ (-(5 / 4 : ℝ))) := by
      have hx_nn : 0 ≤ x ^ (-(5 / 4 : ℝ)) := Real.rpow_nonneg hx_pos.le _
      have hmul_le : m * (1 + v) ≤ 33 := by nlinarith
      nlinarith
    have hxu_bd : (-(1 / 100 * m * (1 / 10) * x ^ (-(9 / 10 : ℝ)) / (1 + u))) ^ 2 /
        (2 * 1 + 1 / 100 * m * x ^ (1 / 10 : ℝ) / (1 + u) ^ 2) ≤ (11 / 250 : ℝ) ^ 2 / 2 := by
      have hx910_nn : 0 ≤ x ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg hx_pos.le _
      have hx10_nn : 0 ≤ x ^ (1 / 10 : ℝ) := Real.rpow_nonneg hx_pos.le _
      have hnum_le : |-(1 / 100 * m * (1 / 10) * x ^ (-(9 / 10 : ℝ)) / (1 + u))| ≤ 11 / 250 := by
        have hpv : 0 ≤ 1 / 100 * m * (1 / 10) * x ^ (-(9 / 10 : ℝ)) / (1 + u) := by positivity
        rw [abs_neg, abs_of_nonneg hpv, div_le_iff₀ (by linarith)]; nlinarith
      have hsq_le : (-(1 / 100 * m * (1 / 10) * x ^ (-(9 / 10 : ℝ)) / (1 + u))) ^ 2 ≤
          (11 / 250 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hnum_le 2
      have hden_ge : 2 ≤ 2 * 1 + 1 / 100 * m * x ^ (1 / 10 : ℝ) / (1 + u) ^ 2 := by
        have hn : 0 ≤ 1 / 100 * m * x ^ (1 / 10 : ℝ) / (1 + u) ^ 2 := by positivity
        linarith
      exact div_le_div₀ (by positivity) hsq_le (by norm_num) hden_ge
    have hxv_bd : (m * (1 * (1 / 20) * (3 / 4) * x ^ (-(1 / 4 : ℝ)) - (1 / 10) / (1 + v))) ^ 2 /
        (2 * 1 + m * (1 / 10) * x / (1 + v) ^ 2) ≤ (11 / 8 : ℝ) ^ 2 / 2 := by
      have h2_ge : (1 / 15 : ℝ) ≤ (1 / 10 : ℝ) / (1 + v) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have h2_le : (1 / 10 : ℝ) / (1 + v) ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hdiff_abs : |1 * (1 / 20) * (3 / 4) * x ^ (-(1 / 4 : ℝ)) -
          (1 / 10) / (1 + v)| ≤ 1 / 16 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hnum_le : |m * (1 * (1 / 20) * (3 / 4) * x ^ (-(1 / 4 : ℝ)) -
          (1 / 10) / (1 + v))| ≤ 11 / 8 := by
        rw [abs_mul, abs_of_nonneg hm0]; nlinarith [abs_nonneg (1 * (1 / 20) * (3 / 4) *
          x ^ (-(1 / 4 : ℝ)) - (1 / 10) / (1 + v))]
      have hsq_le : (m * (1 * (1 / 20) * (3 / 4) * x ^ (-(1 / 4 : ℝ)) -
          (1 / 10) / (1 + v))) ^ 2 ≤ (11 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hnum_le 2
      have hden_ge : 2 ≤ 2 * 1 + m * (1 / 10) * x / (1 + v) ^ 2 := by
        have hn : 0 ≤ m * (1 / 10) * x / (1 + v) ^ 2 := by positivity
        linarith
      exact div_le_div₀ (by positivity) hsq_le (by norm_num) hden_ge
    dsimp only [u, v] at hwater_nn hfire_bd hxu_bd hxv_bd
    have hsplit : m * ((1 + 1 * v) * (1 / 20) * (3 / 4) * ((3 / 4) - 1) * x ^ (-(5 / 4 : ℝ)) -
        1 / 100 * Real.log (1 + u) * (1 / 10) * ((1 / 10) - 1) * x ^ (-(19 / 10 : ℝ))) =
        m * ((1 + 1 * v) * (1 / 20) * (3 / 4) * ((3 / 4) - 1) * x ^ (-(5 / 4 : ℝ))) +
        m * (-(1 / 100 : ℝ) * Real.log (1 + u) * (1 / 10) * ((1 / 10) - 1) *
          x ^ (-(19 / 10 : ℝ))) := by ring
    dsimp only [u, v] at hsplit; linarith
  have hpos_t : ∀ x ∈ Icc (1 / 2 : ℝ) (4 / 5),
      0 < quadDerivedHXX baseCase t x (m * Real.exp (-baseCase.r * t)) := fun x hx ↦ by
    rw [(quadDerivedHXX_discounted baseCase).2.2]
    exact mul_pos (Real.exp_pos _) (hpos0 x hx)
  refine ⟨hpos_t, fun hm_pos ↦ convexOn_minimizedHamiltonian_quadCost_of_deriv2_nonneg baseCase
    baseCase_strictAdmissible t (by rw [baseCase_switchingPoint_eq]; norm_num)
    (mul_pos hm_pos (Real.exp_pos _)) fun x hx ↦ (hpos_t x (Ioo_subset_Icc_self hx)).le⟩

/-- **Concrete Section 6.2 `baseCase` local convexity witness (`t = 0`, `λ = 18`).** On
`[1/2, 4/5]` (surrounding the quadratic high-value steady state `x_s ≈ 0.605`),
`0 < quadDerivedHXX baseCase 0 x 18` holds everywhere, and hence
`x ↦ Dynamics.minimizedHamiltonian (vecFlow baseCase) (quadCost baseCase) controlSet 0 x 18` is
convex on `(1/2, 4/5)`. -/
theorem baseCase_quadDerivedHXX_pos_on_Icc :
    (∀ x ∈ Icc (1 / 2 : ℝ) (4 / 5), 0 < quadDerivedHXX baseCase 0 x 18) ∧
      ConvexOn ℝ (Ioo (1 / 2) (4 / 5))
        (fun x ↦ Dynamics.minimizedHamiltonian (vecFlow baseCase) (quadCost baseCase) controlSet
          0 x 18) := by
  have h := baseCase_quadDerivedHXX_pos_on_Icc_of_le (m := 18) (by norm_num) (by norm_num) 0
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  exact ⟨h.1, h.2 (by norm_num)⟩

/-- **Section 6.2 exact steady-state costate verification for `baseCase` (`L1202--1205`).**
Plugging the exact implicit steady-state costate `λ_s(t) = m_s * exp (-baseCase.r * t)` from
`exists_highSteadyState_quad_baseCase_spec` into `quadDerivedHXX` yields `H⁰_{xx}(t, x, λ_s(t)) > 0`
for every `t : ℝ` and `x ∈ [1/2, 4/5]`, and local convexity of the minimized Hamiltonian on
`(1/2, 4/5)` for all `t : ℝ`. -/
theorem baseCase_quadDerivedHXX_pos_steadyState_costate :
    ∃ x_s ∈ Ioo (1 / 2 : ℝ) (4 / 5), ∃ u_s v_s m_s : ℝ,
      0 < u_s ∧ 0 < v_s ∧ 0 < m_s ∧ m_s < 22 ∧
      u_s = optWater baseCase 0 x_s m_s ∧ v_s = optFire baseCase 0 x_s m_s ∧
      1 + v_s < fireBranchThreshold baseCase x_s ∧
      u_s = waterFeedback baseCase v_s x_s ∧ v_s = fireFeedback baseCase u_s x_s ∧
      flow baseCase x_s u_s v_s = 0 ∧ quadWaterEvolution baseCase v_s x_s = 0 ∧
      quadFireEvolution baseCase u_s x_s = 0 ∧
      2 * baseCase.c * x_s = m_s * (baseCase.r - flowDerivX baseCase x_s u_s v_s) ∧
      (∀ t : ℝ, ∀ x ∈ Icc (1 / 2 : ℝ) (4 / 5),
        0 < quadDerivedHXX baseCase t x (m_s * Real.exp (-baseCase.r * t))) ∧
      (∀ t : ℝ, ConvexOn ℝ (Ioo (1 / 2) (4 / 5))
        (fun x ↦ Dynamics.minimizedHamiltonian (vecFlow baseCase) (quadCost baseCase) controlSet
          t x (m_s * Real.exp (-baseCase.r * t)))) := by
  obtain ⟨x_s, hx_mem, u_s, v_s, m_s, _, hu_pos, hv_pos, hm_pos, hm_lt, hu_eq, hv_eq, hflow, hW,
    hF, hcost, _⟩ := exists_highSteadyState_quad_baseCase_spec
  have hx_sub : x_s ∈ Ioo (1 / 2 : ℝ) (4 / 5) :=
    ⟨lt_trans (by norm_num) hx_mem.1, lt_trans hx_mem.2 (by norm_num)⟩
  have hchar := steadyState_characterization_quad baseCase baseCase_strictAdmissible.admissible
    (by rw [suffBaseCase_ρ_eq]; norm_num) (lt_trans (by norm_num) hx_sub.1) hu_pos.le hv_pos
    hm_pos hu_eq hv_eq hflow hcost
  refine ⟨x_s, hx_sub, u_s, v_s, m_s, hu_pos, hv_pos, hm_pos, hm_lt, hu_eq, hv_eq, hchar.1,
    hchar.2.1, hchar.2.2.1, hflow, hW, hF, hcost,
    fun t ↦ (baseCase_quadDerivedHXX_pos_on_Icc_of_le hm_pos.le hm_lt.le t).1,
    fun t ↦ (baseCase_quadDerivedHXX_pos_on_Icc_of_le hm_pos.le hm_lt.le t).2 hm_pos⟩

/-- **Local Arrow optimality of the Section 6.2 `baseCase` quadratic steady state.**
Every competing infinite-horizon admissible process starting from `x_s` whose trajectory remains
in `(1/2, 4/5)` has discounted quadratic cost at least the steady-state cost
`(baseCase.c * x_s ^ 2 + u_s ^ 2 + v_s ^ 2) / baseCase.r`. -/
theorem baseCase_quadSteadyState_local_optimal :
    ∃ x_s ∈ Ioo (1 / 2 : ℝ) (4 / 5), ∃ u_s v_s m_s : ℝ,
      0 < u_s ∧ 0 < v_s ∧ 0 < m_s ∧ m_s < 22 ∧
      u_s = optWater baseCase 0 x_s m_s ∧ v_s = optFire baseCase 0 x_s m_s ∧
      1 + v_s < fireBranchThreshold baseCase x_s ∧
      u_s = waterFeedback baseCase v_s x_s ∧ v_s = fireFeedback baseCase u_s x_s ∧
      flow baseCase x_s u_s v_s = 0 ∧ quadWaterEvolution baseCase v_s x_s = 0 ∧
      quadFireEvolution baseCase u_s x_s = 0 ∧
      2 * baseCase.c * x_s = m_s * (baseCase.r - flowDerivX baseCase x_s u_s v_s) ∧
      (∀ t : ℝ, ∀ x ∈ Icc (1 / 2 : ℝ) (4 / 5),
        0 < quadDerivedHXX baseCase t x (m_s * Real.exp (-baseCase.r * t))) ∧
      (∀ (x : ℝ → ℝ) (uv : ℝ → ℝ × ℝ) (J : ℝ),
        Dynamics.IsInfiniteHorizonProcess (vecFlow baseCase) (quadCost baseCase) controlSet
          0 x_s x uv →
        (∀ t > 0, x t ∈ Ioo (1 / 2 : ℝ) (4 / 5)) →
        Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, quadCost baseCase t (x t) (uv t)) atTop (𝓝 J) →
        (baseCase.c * x_s ^ 2 + u_s ^ 2 + v_s ^ 2) / baseCase.r ≤ J) := by
  obtain ⟨x_s, hx_mem, u_s, v_s, m_s, _, hu_pos, hv_pos, hm_pos, hm_lt, hu_eq, hv_eq, hflow, hW,
    hF, hcost, _⟩ := exists_highSteadyState_quad_baseCase_spec
  have hx_sub : x_s ∈ Ioo (1 / 2 : ℝ) (4 / 5) :=
    ⟨lt_trans (by norm_num) hx_mem.1, lt_trans hx_mem.2 (by norm_num)⟩
  have hchar := steadyState_characterization_quad baseCase baseCase_strictAdmissible.admissible
    (by rw [suffBaseCase_ρ_eq]; norm_num) (lt_trans (by norm_num) hx_sub.1) hu_pos.le hv_pos
    hm_pos hu_eq hv_eq hflow hcost
  have hpos_t := fun t ↦ (baseCase_quadDerivedHXX_pos_on_Icc_of_le hm_pos.le hm_lt.le t).1
  refine ⟨x_s, hx_sub, u_s, v_s, m_s, hu_pos, hv_pos, hm_pos, hm_lt, hu_eq, hv_eq, hchar.1,
    hchar.2.1, hchar.2.2.1, hflow, hW, hF, hcost, hpos_t, fun x uv J hadm hx_Ioo hJ ↦ ?_⟩
  have hr_pos : 0 < baseCase.r := by rw [suffBaseCase_r_eq]; norm_num
  have hexp_zero : Tendsto (fun t : ℝ ↦ Real.exp (-baseCase.r * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_neg_atBot_iff.mpr
      (tendsto_id.const_mul_atTop hr_pos)).congr fun t ↦ by simp [neg_mul])
  let lam : ℝ → ℝ := fun t ↦ m_s * Real.exp (-baseCase.r * t)
  have hadm_star : Dynamics.IsInfiniteHorizonProcess (vecFlow baseCase) (quadCost baseCase)
      controlSet 0 x_s (fun _ ↦ x_s) (fun _ ↦ (u_s, v_s)) := fun T _ ↦
    ⟨rfl, continuousOn_const, fun _ _ ↦ ⟨hu_pos.le, hv_pos.le⟩,
      by simp only [vecFlow_apply, hflow]; exact intervalIntegrable_const,
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
        (baseCase.c * x_s ^ 2 + u_s ^ 2 + v_s ^ 2)).intervalIntegrable 0 T,
      ⟨∅, fun t _ ↦ by simpa only [vecFlow_apply, hflow] using hasDerivAt_const t x_s⟩⟩
  have hlam_cont : ∀ T : ℝ, 0 ≤ T → ContinuousOn lam (Icc 0 T) := fun _ _ ↦
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul m_s).continuousOn
  have hlam'_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable
      (fun t ↦ -(2 * baseCase.c * x_s * Real.exp (-baseCase.r * t) +
        lam t * flowDerivX baseCase x_s u_s v_s)) volume 0 T := fun T _ ↦
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
      (2 * baseCase.c * x_s)).add (((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).const_mul m_s).mul_const
      (flowDerivX baseCase x_s u_s v_s))).neg.intervalIntegrable 0 T
  have hlam_deriv : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Ioo 0 T \ ((∅ : Finset ℝ) : Set ℝ),
      HasDerivAt lam (-(2 * baseCase.c * x_s * Real.exp (-baseCase.r * t) +
        lam t * flowDerivX baseCase x_s u_s v_s)) t := fun _ _ t _ ↦ by
    have hd : HasDerivAt (fun s ↦ -baseCase.r * s) (-baseCase.r) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-baseCase.r)
    refine (hd.exp.const_mul m_s).congr_deriv ?_; dsimp only [lam]; rw [hcost]; ring
  have hmin : ∀ t > 0, ∀ uv' ∈ controlSet, quadHamiltonian baseCase t x_s u_s v_s (lam t) ≤
      quadHamiltonian baseCase t x_s uv'.1 uv'.2 (lam t) := fun t _ uv' huv' ↦ by
    have hsc := quadDerivedHXX_discounted baseCase (t := t) (x := x_s) (m := m_s)
    have hopt := (isMinOn_quadHamiltonian_controlSet baseCase t (x := x_s) (lam := lam t)
      (by rw [suffBaseCase_β_eq]; norm_num) (by rw [suffBaseCase_γ_eq]; norm_num)
      (by rw [suffBaseCase_ρ_eq]; norm_num) (by rw [suffBaseCase_k_eq]; norm_num)
      (mul_pos hm_pos (Real.exp_pos _)).le (by linarith [hx_sub.1])).2 huv'
    rwa [mem_ofPred_eq, hsc.1, ← hu_eq, optFirePos_apply, hsc.2.1, ← hv_eq,
      max_eq_right hv_pos.le] at hopt
  have hJ_star : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, quadCost baseCase t x_s (u_s, v_s)) atTop
      (𝓝 ((baseCase.c * x_s ^ 2 + u_s ^ 2 + v_s ^ 2) / baseCase.r)) := by
    set C_s := baseCase.c * x_s ^ 2 + u_s ^ 2 + v_s ^ 2
    have hexp_eq : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, quadCost baseCase t x_s (u_s, v_s) =
        C_s / baseCase.r - (C_s / baseCase.r) * Real.exp (-baseCase.r * T) := fun T ↦ by
      have hint : IntervalIntegrable (fun t ↦ C_s * Real.exp (-baseCase.r * t)) volume 0 T :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
          C_s).intervalIntegrable 0 T
      have hderiv : ∀ t ∈ uIcc 0 T, HasDerivAt (fun s ↦ -(C_s / baseCase.r) * Real.exp
          (-baseCase.r * s)) (C_s * Real.exp (-baseCase.r * t)) t := fun t _ ↦ by
        have hd : HasDerivAt (fun s ↦ -baseCase.r * s) (-baseCase.r) t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-baseCase.r)
        refine (hd.exp.const_mul (-(C_s / baseCase.r))).congr_deriv ?_; field_simp [hr_pos.ne']
      simp only [quadCost_apply]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
        show -baseCase.r * 0 = 0 by ring, Real.exp_zero, mul_one]; ring
    simp_rw [hexp_eq]; simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp_zero)
  exact counterTerror_quad_local_optimality_of_deriv2_nonneg baseCase baseCase_strictAdmissible
    (by rw [baseCase_switchingPoint_eq]; norm_num) hadm_star (fun _ _ ↦ hx_sub) hlam_cont
    (fun _ _ ↦ mul_pos hm_pos (Real.exp_pos _)) hlam'_int hlam_deriv hmin
    (fun t _ x hx ↦ (hpos_t t x (Ioo_subset_Icc_self hx)).le)
    (by simpa only [mul_zero] using tendsto_const_nhds.mul hexp_zero) hadm hx_Ioo hJ_star hJ

/-- **Concrete Section 6.2 linear-cost failure witness (`t = 0`, `x = 1`, `λ = 15`).** -/
theorem baseCase_linearDerivedHXX_neg_at_one : linearDerivedHXX baseCase 0 1 15 < 0 := by
  set u := optWater baseCase 0 1 15; set v := optFire baseCase 0 1 15
  have hu_lt : u < 1 / 10 := by
    dsimp only [u]; rw [optWater_apply, suffBaseCase_β_eq, suffBaseCase_r_eq, suffBaseCase_θ_eq,
      mul_zero, Real.exp_zero, Real.one_rpow]
    linarith [show Real.sqrt (2 * (1 / 100) * 15 * 1 * 1 + 1) < 6 / 5 by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num]
  have hv_nn : 0 ≤ v := by
    dsimp only [v]; rw [optFire_nonneg_iff baseCase 0 (by norm_num) zero_lt_one
      (by rw [suffBaseCase_k_eq]; norm_num) (by rw [suffBaseCase_ρ_eq]; norm_num),
      suffBaseCase_ρ_eq, suffBaseCase_k_eq, suffBaseCase_γ_eq, Real.one_rpow]; norm_num
  have hu_nn : 0 ≤ u := optWater_nonneg baseCase 0 (by rw [suffBaseCase_β_eq]; norm_num)
    zero_le_one (by norm_num)
  have hlog_le : Real.log (1 + u) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
  rw [linearDerivedHXX_apply, flowDerivXX_apply, suffBaseCase_r_eq, suffBaseCase_ρ_eq,
    suffBaseCase_k_eq, suffBaseCase_α_eq, suffBaseCase_β_eq, suffBaseCase_θ_eq, suffBaseCase_γ_eq,
    show -(1 / 20 : ℝ) * 0 = 0 by ring, Real.exp_zero, Real.one_rpow, Real.one_rpow,
    Real.one_rpow, Real.one_rpow]
  have hterm1 : 0 ≤ (-(1 / 100 * 15 * (1 / 10) * 1 / (1 + u))) ^ 2 /
      (2 * 1 + 1 / 100 * 15 * 1 / (1 + u) ^ 2) := by positivity
  have hterm2 : 0 ≤ (15 * (1 * (1 / 20) * (3 / 4) * 1 - (1 / 10) / (1 + v))) ^ 2 /
      (2 * 1 + 15 * (1 / 10) * 1 / (1 + v) ^ 2) := by positivity
  dsimp only [u, v] at hu_lt hv_nn hu_nn hlog_le hterm1 hterm2; nlinarith

end DerivedHamiltonian
attribute [nolint defsWithUnderscore] linearDerivedH quadDerivedH quadDerivedHXX linearDerivedHXX
end Papers.arxiv_2501_08706
