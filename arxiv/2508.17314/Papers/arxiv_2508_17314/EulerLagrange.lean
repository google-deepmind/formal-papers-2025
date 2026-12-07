module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López,
   "Extension of a problem of Euler in Lorentz-Minkowski plane", arXiv:2508.17314
   (arXiv:2508.17314v1), https://arxiv.org/abs/2508.17314,
   DOI: https://doi.org/10.1016/j.exmath.2026.125811. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction
public import Papers.arxiv_2508_17314.ConstantCurvature

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Variational Euler--Lagrange Characterization of Graph Curves

Variational derivation of the Euler--Lagrange equation for spacelike and timelike graphs
$x \mapsto (x, y(x))$ in the Lorentz--Minkowski plane $\mathbb{L}^2$ via
`TauCeti.lagrangianAction` and Hamilton's principle `TauCeti.isActionStationary_iff_eulerLagrange`
for `arXiv:2508.17314v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_17314.spacelikeGraphLagrangian`,
  `Papers.arxiv_2508_17314.lorentzAlphaEnergy_graph_eq_lagrangianAction`,
  `Papers.arxiv_2508_17314.isSpacelikeC1On_and_lorentzAlphaEnergy_eq_lagrangianAction`
- `Papers.arxiv_2508_17314.isActionStationary_spacelikeGraphLagrangian_iff`,
  `Papers.arxiv_2508_17314.isActionStationary_spacelikeGraphLagrangian_posLorentzCone_iff`,
  `Papers.arxiv_2508_17314.isActionStationary_spacelikeGraphLagrangian_negLorentzCone_iff`,
  `Papers.arxiv_2508_17314.counterexample_spacelikeGraph_negLorentzCone`
- `Papers.arxiv_2508_17314.timelikeGraphLagrangian`,
  `Papers.arxiv_2508_17314.isTimelikeCurveOn_graph`,
  `Papers.arxiv_2508_17314.lorentzUnitNormal_timelikeGraph`,
  `Papers.arxiv_2508_17314.lorentzCurvature_timelikeGraph_eq_neg_deriv`,
  `Papers.arxiv_2508_17314.isActionStationary_timelikeGraphLagrangian_iff`,
  `Papers.arxiv_2508_17314.isActionStationary_timelikeGraphLagrangian_negLorentzCone_iff`,
  `Papers.arxiv_2508_17314.isActionStationary_timelikeGraphLagrangian_posLorentzCone_iff`

## Source correspondence

- `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`):
  Section 1 (`\label{Eu1}`, lines 63--96) and Section 2 (`\label{ee}`,
  lines 114--146).

## Formalization Notes

In Section 1 (`\label{ss}`, line 79) and Section 2 (`\label{eq0}`, lines 126--133, and
lines 143--145 of `arXiv:2508.17314v1`), the Euler--Lagrange equation for
$E_\alpha[\gamma] = \int_a^b |\langle \gamma, \gamma\rangle|^{\alpha/2} \sqrt{1 - y'^2}\,dx$ along
a spacelike graph in $\mathcal{C}^-$ has the opposite sign in $\alpha$: critical points satisfy
$\kappa = -\alpha \langle N, \gamma\rangle / \langle \gamma, \gamma\rangle =
\alpha \langle N, \gamma\rangle / |\langle \gamma, \gamma\rangle|$, i.e. `IsAlphaStationaryOn (-α)`
rather than `IsAlphaStationaryOn α`
(`isActionStationary_spacelikeGraphLagrangian_negLorentzCone_iff` and
`counterexample_spacelikeGraph_negLorentzCone`). Analogously, for timelike graphs with
integrand $|x^2 - y^2|^{\alpha/2} \sqrt{y'^2 - 1}$, stationarity yields
$\kappa = \alpha \langle N, \gamma\rangle / \langle \gamma, \gamma\rangle$
(`isActionStationary_timelikeGraphLagrangian_iff`).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_17314

open ContinuousLinearMap Filter Function MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Spacelike Graph Lagrangian and Action Identity -/

section SpacelikeGraphAction

/-- Graph Lagrangian $J_\alpha(x, y, v) = |x^2 - y^2|^{\alpha/2} \sqrt{1 - v^2}$ for spacelike
graphs $x \mapsto (x, y(x))$ in $\mathbb{L}^2$. -/
def spacelikeGraphLagrangian (α : ℝ) : ℝ → ℝ × ℝ → ℝ :=
  fun x yv ↦ |x ^ 2 - yv.1 ^ 2| ^ (α / 2) * Real.sqrt (1 - yv.2 ^ 2)

theorem spacelikeGraphLagrangian_def (α : ℝ) :
    spacelikeGraphLagrangian α =
      fun x yv ↦ |x ^ 2 - yv.1 ^ 2| ^ (α / 2) * Real.sqrt (1 - yv.2 ^ 2) := by rfl

@[simp, grind =] theorem spacelikeGraphLagrangian_apply (α x : ℝ) (yv : ℝ × ℝ) :
    spacelikeGraphLagrangian α x yv =
      |x ^ 2 - yv.1 ^ 2| ^ (α / 2) * Real.sqrt (1 - yv.2 ^ 2) := by rfl

/-- On $\mathcal{C}^+$, `spacelikeGraphLagrangian` simplifies to
$(x^2 - y^2)^{\alpha/2} \sqrt{1 - v^2}$. -/
theorem spacelikeGraphLagrangian_of_mem_posLorentzCone (α x y v : ℝ)
    (h : (x, y) ∈ posLorentzCone) :
    spacelikeGraphLagrangian α x (y, v) =
      (x ^ 2 - y ^ 2) ^ (α / 2) * Real.sqrt (1 - v ^ 2) := by
  have hpos : 0 < x ^ 2 - y ^ 2 := by simpa [mem_posLorentzCone_iff] using h
  rw [spacelikeGraphLagrangian_apply, abs_of_pos hpos]

/-- On $\mathcal{C}^-$, `spacelikeGraphLagrangian` simplifies to
$(y^2 - x^2)^{\alpha/2} \sqrt{1 - v^2}$. -/
theorem spacelikeGraphLagrangian_of_mem_negLorentzCone (α x y v : ℝ)
    (h : (x, y) ∈ negLorentzCone) :
    spacelikeGraphLagrangian α x (y, v) =
      (y ^ 2 - x ^ 2) ^ (α / 2) * Real.sqrt (1 - v ^ 2) := by
  have hneg : x ^ 2 - y ^ 2 < 0 := by simpa [mem_negLorentzCone_iff] using h
  rw [spacelikeGraphLagrangian_apply, abs_of_neg hneg, neg_sub]

/-- For $a \le b$ and $y$ of class $C^1$ on $[a, b]$, the Lorentzian $\alpha$-energy of the graph
$x \mapsto (x, y(x))$ coincides with `TauCeti.lagrangianAction (spacelikeGraphLagrangian α) y a b`.
-/
theorem lorentzAlphaEnergy_graph_eq_lagrangianAction (α : ℝ) {a b : ℝ} {y : ℝ → ℝ}
    (hab : a ≤ b) (hy : ContDiffOn ℝ 1 y (Icc a b)) :
    lorentzAlphaEnergy α a b (fun x ↦ (x, y x)) =
      TauCeti.lagrangianAction (spacelikeGraphLagrangian α) y a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [TauCeti.lagrangianAction_same]
  · rw [lorentzAlphaEnergy_def, TauCeti.lagrangianAction_def]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ t, t ∈ Ioc a b → t ∈ Ioo a b := by
      filter_upwards [(Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b)).mem_iff] with t ht htIoc
      exact ht.mpr htIoc
    filter_upwards [hae] with t ht ht_uIoc
    rw [uIoc_of_le hab] at ht_uIoc
    have ht_Ioo := ht ht_uIoc
    have hnhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht_Ioo.1 ht_Ioo.2
    have hdy : DifferentiableAt ℝ y t := (hy.differentiableOn one_ne_zero).differentiableAt hnhds
    have hdγ : HasDerivAt (fun x ↦ (x, y x)) (1, deriv y t) t :=
      (hasDerivAt_id' t).prodMk hdy.hasDerivAt
    rw [derivWithin_of_mem_nhds hnhds, hdγ.deriv, lorentzAlphaEnergyDensity_apply,
      spacelikeGraphLagrangian_apply, lorentzPlaneQuad_apply]
    simp

/-- For $a < b$ and $y$ of class $C^1$ on an open neighborhood `U` of $[a, b]$ with
$y'(x)^2 < 1$ on $[a, b]$, the graph $x \mapsto (x, y(x))$ satisfies `IsSpacelikeC1On` and its
$\alpha$-energy equals `TauCeti.lagrangianAction`. -/
theorem isSpacelikeC1On_and_lorentzAlphaEnergy_eq_lagrangianAction (α : ℝ) {a b : ℝ} {U : Set ℝ}
    {y : ℝ → ℝ} (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hy : ContDiffOn ℝ 1 y U)
    (hslope : ∀ x ∈ Icc a b, deriv y x ^ 2 < 1) :
    IsSpacelikeC1On a b (fun x ↦ (x, y x)) ∧
      lorentzAlphaEnergy α a b (fun x ↦ (x, y x)) =
        TauCeti.lagrangianAction (spacelikeGraphLagrangian α) y a b := by
  have hy_Icc : ContDiffOn ℝ 1 y (Icc a b) := hy.mono hsub
  refine ⟨isSpacelikeC1On_iff.mpr ⟨contDiffOn_id.prodMk hy_Icc, fun x hx ↦ ?_⟩,
    lorentzAlphaEnergy_graph_eq_lagrangianAction α hab.le hy_Icc⟩
  have hdy : DifferentiableAt ℝ y x :=
    (hy.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hsub hx))
  have hdγ : DifferentiableAt ℝ (fun u ↦ (u, y u)) x := differentiableAt_id.prodMk hdy
  rw [hdγ.derivWithin (uniqueDiffOn_Icc hab x hx),
    ((hasDerivAt_id' x).prodMk hdy.hasDerivAt).deriv, lorentzPlaneQuad_apply]
  linarith [hslope x hx]

end SpacelikeGraphAction

/-! ### 2. Unified Graph Euler--Lagrange Calculus -/

section UnifiedGraphCalculus

private def signedGraphLagrangian (α σ : ℝ) : ℝ → ℝ × ℝ → ℝ :=
  fun x yv ↦ |x ^ 2 - yv.1 ^ 2| ^ (α / 2) * Real.sqrt (σ * (1 - yv.2 ^ 2))

private theorem contDiffAt_abs_of_ne_zero {w : ℝ} (hw : w ≠ 0) :
    ContDiffAt ℝ 2 abs w := by
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · exact contDiffAt_id.neg.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hneg) fun u hu ↦ abs_of_neg hu)
  · exact contDiffAt_id.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hpos) fun u hu ↦ abs_of_pos hu)

private theorem contDiffAt_uncurry_signedGraphLagrangian {α σ t y₀ v₀ : ℝ}
    (hq : t ^ 2 - y₀ ^ 2 ≠ 0) (hv : 0 < σ * (1 - v₀ ^ 2)) :
    ContDiffAt ℝ 2 (uncurry (signedGraphLagrangian α σ)) (t, (y₀, v₀)) := by
  let z₀ : ℝ × ℝ × ℝ := (t, (y₀, v₀))
  have hpoly1 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ z.1 ^ 2 - z.2.1 ^ 2) z₀ :=
    (contDiffAt_fst.pow 2).sub (contDiffAt_snd.fst.pow 2)
  have habs : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ |z.1 ^ 2 - z.2.1 ^ 2|) z₀ :=
    ContDiffAt.comp (g := abs) z₀ (contDiffAt_abs_of_ne_zero hq) hpoly1
  have hrpow : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ |z.1 ^ 2 - z.2.1 ^ 2| ^ (α / 2)) z₀ :=
    habs.rpow_const_of_ne (abs_ne_zero.mpr hq)
  have hpoly2 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ σ * (1 - z.2.2 ^ 2)) z₀ :=
    contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_snd.snd.pow 2))
  have hsqrt : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ Real.sqrt (σ * (1 - z.2.2 ^ 2))) z₀ := by
    have heq : (fun z : ℝ × ℝ × ℝ ↦ Real.sqrt (σ * (1 - z.2.2 ^ 2))) =
        fun z ↦ (σ * (1 - z.2.2 ^ 2)) ^ ((1 : ℝ) / 2) :=
      funext fun z ↦ Real.sqrt_eq_rpow _
    rw [heq]; exact hpoly2.rpow_const_of_ne hv.ne'
  exact hrpow.mul hsqrt

private theorem hasDerivAt_abs_rpow_comp (α : ℝ) {g : ℝ → ℝ} {g' t : ℝ}
    (hg : HasDerivAt g g' t) (hgt : g t ≠ 0) :
    HasDerivAt (fun s ↦ |g s| ^ (α / 2)) (|g t| ^ (α / 2) * (α * g' / (2 * g t))) t := by
  have habs_pos : 0 < |g t| := abs_pos.mpr hgt
  have hrpow : |g t| ^ (α / 2 - 1) = |g t| ^ (α / 2) / |g t| :=
    Real.rpow_sub habs_pos (α / 2) 1 ▸ by rw [Real.rpow_one]
  rcases lt_or_gt_of_ne hgt with hneg | hpos
  · have hev : (fun s ↦ |g s|) =ᶠ[𝓝 t] fun s ↦ -g s := by
      filter_upwards [hg.continuousAt.tendsto.eventually (isOpen_Iio.mem_nhds hneg)] with s hs
      exact abs_of_neg hs
    refine ((hev.hasDerivAt_iff.mpr hg.neg).rpow_const (Or.inl habs_pos.ne')).congr_deriv ?_
    rw [hrpow, abs_of_neg hneg]; field_simp [hgt]
  · have hev : (fun s ↦ |g s|) =ᶠ[𝓝 t] g := by
      filter_upwards [hg.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds hpos)] with s hs
      exact abs_of_pos hs
    refine ((hev.hasDerivAt_iff.mpr hg).rpow_const (Or.inl habs_pos.ne')).congr_deriv ?_
    rw [hrpow, abs_of_pos hpos]; field_simp [hgt]

private theorem fderiv_signedGraphLagrangian_pos (α σ x y₀ v₀ : ℝ) (hq : x ^ 2 - y₀ ^ 2 ≠ 0) :
    fderiv ℝ (fun u ↦ signedGraphLagrangian α σ x (u, v₀)) y₀ =
      (|x ^ 2 - y₀ ^ 2| ^ (α / 2) * (-α * y₀ / (x ^ 2 - y₀ ^ 2)) *
        Real.sqrt (σ * (1 - v₀ ^ 2))) • ContinuousLinearMap.id ℝ ℝ := by
  have hg : HasDerivAt (fun u ↦ x ^ 2 - u ^ 2) (-(2 * y₀)) y₀ :=
    ((hasDerivAt_const y₀ (x ^ 2)).sub ((hasDerivAt_id' y₀).pow 2)).congr_deriv (by simp)
  have hd : HasDerivAt (fun u ↦ signedGraphLagrangian α σ x (u, v₀))
      (|x ^ 2 - y₀ ^ 2| ^ (α / 2) * (-α * y₀ / (x ^ 2 - y₀ ^ 2)) *
        Real.sqrt (σ * (1 - v₀ ^ 2))) y₀ :=
    ((hasDerivAt_abs_rpow_comp α hg hq).mul_const
      (Real.sqrt (σ * (1 - v₀ ^ 2)))).congr_deriv (by field_simp [hq])
  exact hd.hasFDerivAt.fderiv.trans (ContinuousLinearMap.ext fun v ↦ by simp [mul_comm])

private theorem fderiv_signedGraphLagrangian_vel (α σ x y₀ v₀ : ℝ) (hv : 0 < σ * (1 - v₀ ^ 2)) :
    fderiv ℝ (fun u ↦ signedGraphLagrangian α σ x (y₀, u)) v₀ =
      (|x ^ 2 - y₀ ^ 2| ^ (α / 2) * (-σ * v₀ / Real.sqrt (σ * (1 - v₀ ^ 2)))) •
        ContinuousLinearMap.id ℝ ℝ := by
  have hsub : HasDerivAt (fun u ↦ σ * (1 - u ^ 2)) (-2 * σ * v₀) v₀ :=
    (((hasDerivAt_const v₀ (1 : ℝ)).sub ((hasDerivAt_id' v₀).pow 2)).const_mul σ).congr_deriv
      (by simp; ring)
  have hsqrt_ne : Real.sqrt (σ * (1 - v₀ ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hd : HasDerivAt (fun u ↦ signedGraphLagrangian α σ x (y₀, u))
      (|x ^ 2 - y₀ ^ 2| ^ (α / 2) * (-σ * v₀ / Real.sqrt (σ * (1 - v₀ ^ 2)))) v₀ :=
    ((hsub.sqrt hv.ne').const_mul (|x ^ 2 - y₀ ^ 2| ^ (α / 2))).congr_deriv
      (by field_simp [hsqrt_ne])
  exact hd.hasFDerivAt.fderiv.trans (ContinuousLinearMap.ext fun v ↦ by simp [mul_comm])

private theorem hasDerivAt_graph_momentum_factor {U : Set ℝ} {y : ℝ → ℝ} {σ t : ℝ}
    (hU : IsOpen U) (hy : ContDiffOn ℝ 2 y U) (hσ : σ ^ 2 = 1)
    (hslope : ∀ x ∈ U, 0 < σ * (1 - deriv y x ^ 2)) (ht : t ∈ U) :
    HasDerivAt (fun s ↦ -σ * deriv y s / Real.sqrt (σ * (1 - deriv y s ^ 2)))
      (-lorentzCurvature (fun u ↦ (u, y u)) t) t := by
  have hpos := hslope t ht
  have hsqrt_pos := Real.sqrt_pos.mpr hpos
  have hσ_ne : σ ≠ 0 := fun h0 ↦ by rw [h0] at hσ; norm_num at hσ
  have h1_ne : 1 - deriv y t ^ 2 ≠ 0 :=
    fun h0 ↦ lt_irrefl (0 : ℝ) (by rw [h0, mul_zero] at hpos; exact hpos)
  have hdy' := (differentiableAt_deriv_of_contDiffOn_two hU hy ht).hasDerivAt
  have hsub : HasDerivAt (fun s ↦ σ * (1 - deriv y s ^ 2))
      (-2 * σ * deriv y t * deriv (deriv y) t) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub (hdy'.pow 2)).const_mul σ).congr_deriv (by simp; ring)
  have hnum : HasDerivAt (fun s ↦ -σ * deriv y s) (-σ * deriv (deriv y) t) t :=
    hdy'.const_mul (-σ)
  refine (hnum.div (hsub.sqrt hpos.ne') hsqrt_pos.ne').congr_deriv ?_
  have hd_ev : deriv (fun u ↦ (u, y u)) =ᶠ[𝓝 t] fun u ↦ (1, deriv y u) := by
    filter_upwards [hU.mem_nhds ht] with u hu
    exact ((hasDerivAt_id' u).prodMk
      (differentiableAt_of_contDiffOn_two hU hy hu).hasDerivAt).deriv
  have hdd : deriv (deriv (fun u ↦ (u, y u))) t = (0, deriv (deriv y) t) :=
    (hd_ev.hasDerivAt_iff.mpr ((hasDerivAt_const t (1 : ℝ)).prodMk hdy')).deriv
  have hd_t : deriv (fun u ↦ (u, y u)) t = (1, deriv y t) :=
    ((hasDerivAt_id' t).prodMk (differentiableAt_of_contDiffOn_two hU hy ht).hasDerivAt).deriv
  have habs_q : |lorentzPlaneQuad (deriv (fun u ↦ (u, y u)) t)| = σ * (1 - deriv y t ^ 2) := by
    rw [hd_t, lorentzPlaneQuad_apply]
    rcases sq_eq_one_iff.mp hσ with rfl | rfl
    · rw [one_mul] at hpos ⊢; rw [one_pow, abs_of_pos hpos]
    · have hneg : (1 : ℝ) ^ 2 - deriv y t ^ 2 < 0 := by linarith
      rw [abs_of_neg hneg]; ring
  have hrpow : (σ * (1 - deriv y t ^ 2)) ^ ((3 : ℝ) / 2) =
      (σ * (1 - deriv y t ^ 2)) * Real.sqrt (σ * (1 - deriv y t ^ 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hpos.le (by norm_num)]; norm_num
  rw [lorentzCurvature_eq_det, habs_q, hd_t, hdd, hrpow]
  simp only
  field_simp [hpos.ne', hsqrt_pos.ne', hσ_ne, h1_ne]
  rw [Real.sq_sqrt hpos.le]
  rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> ring

private theorem lorentzPlaneBilin_unitNormal_graph_signed {U : Set ℝ} {y : ℝ → ℝ} {σ t : ℝ}
    (hU : IsOpen U) (hy : ContDiffOn ℝ 2 y U) (hσ : σ ^ 2 = 1)
    (hslope : ∀ x ∈ U, 0 < σ * (1 - deriv y x ^ 2)) (ht : t ∈ U) :
    lorentzPlaneBilin (lorentzUnitNormal (fun u ↦ (u, y u)) t) (t, y t) =
      (t * deriv y t - y t) / Real.sqrt (σ * (1 - deriv y t ^ 2)) := by
  have hpos := hslope t ht
  have hd_t : deriv (fun u ↦ (u, y u)) t = (1, deriv y t) :=
    ((hasDerivAt_id' t).prodMk (differentiableAt_of_contDiffOn_two hU hy ht).hasDerivAt).deriv
  have habs_q : |lorentzPlaneQuad (deriv (fun u ↦ (u, y u)) t)| = σ * (1 - deriv y t ^ 2) := by
    rw [hd_t, lorentzPlaneQuad_apply]
    rcases sq_eq_one_iff.mp hσ with rfl | rfl
    · rw [one_mul] at hpos ⊢; rw [one_pow, abs_of_pos hpos]
    · have hneg : (1 : ℝ) ^ 2 - deriv y t ^ 2 < 0 := by linarith
      rw [abs_of_neg hneg]; ring
  rw [lorentzUnitNormal_apply, lorentzUnitTangent_apply, lorentzSpeed_apply, habs_q, hd_t]
  simp only [coneSymmetry_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, lorentzPlaneBilin_apply]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']

private theorem isActionStationary_signedGraphLagrangian_iff (α : ℝ) {σ a b : ℝ} {U : Set ℝ}
    {y : ℝ → ℝ} (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hy : ContDiffOn ℝ 2 y U)
    (hσ : σ ^ 2 = 1) (hslope : ∀ x ∈ U, 0 < σ * (1 - deriv y x ^ 2))
    (hcone : ∀ x ∈ U, (x, y x) ∉ lightlikeCone) :
    TauCeti.IsActionStationary 2 (signedGraphLagrangian α σ) y a b ↔
      ∀ x ∈ Ioo a b, lorentzCurvature (fun u ↦ (u, y u)) x =
        -σ * α * lorentzPlaneBilin (lorentzUnitNormal (fun u ↦ (u, y u)) x) (x, y x) /
          lorentzPlaneQuad (x, y x) := by
  have hy_at : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 y t := fun t ht ↦ by
    rw [uIcc_of_le hab.le] at ht; exact hy.contDiffAt (hU.mem_nhds (hsub ht))
  have hL_at : ∀ t ∈ uIcc a b,
      ContDiffAt ℝ 2 (uncurry (signedGraphLagrangian α σ)) (t, (y t, deriv y t)) := fun t ht ↦ by
    rw [uIcc_of_le hab.le] at ht
    have htU := hsub ht
    have hq_ne : t ^ 2 - y t ^ 2 ≠ 0 := by
      simpa [mem_lightlikeCone_iff, lorentzPlaneQuad_apply] using hcone t htU
    exact contDiffAt_uncurry_signedGraphLagrangian hq_ne (hslope t htU)
  rw [TauCeti.isActionStationary_iff_eulerLagrange le_rfl (by simp) hy_at hL_at, uIoo_of_le hab.le]
  refine forall₂_congr fun t ht ↦ ?_
  have htU : t ∈ U := hsub (Ioo_subset_Icc_self ht)
  have hpos := hslope t htU
  have hsqrt_pos := Real.sqrt_pos.mpr hpos
  have hq_ne : t ^ 2 - y t ^ 2 ≠ 0 := by
    simpa [mem_lightlikeCone_iff, lorentzPlaneQuad_apply] using hcone t htU
  have hrpow_pos : 0 < |t ^ 2 - y t ^ 2| ^ (α / 2) := Real.rpow_pos_of_pos (abs_pos.mpr hq_ne) _
  have hdy := (differentiableAt_of_contDiffOn_two hU hy htU).hasDerivAt
  have hq_deriv : HasDerivAt (fun s ↦ s ^ 2 - y s ^ 2) (2 * (t - y t * deriv y t)) t :=
    (((hasDerivAt_id' t).pow 2).sub (hdy.pow 2)).congr_deriv (by simp; ring)
  have hrpow_deriv : HasDerivAt (fun s ↦ |s ^ 2 - y s ^ 2| ^ (α / 2))
      (|t ^ 2 - y t ^ 2| ^ (α / 2) * (α * (t - y t * deriv y t) / (t ^ 2 - y t ^ 2))) t :=
    (hasDerivAt_abs_rpow_comp α hq_deriv hq_ne).congr_deriv (by field_simp [hq_ne])
  have hw_deriv := hasDerivAt_graph_momentum_factor hU hy hσ hslope htU
  set P : ℝ → ℝ := fun s ↦ |s ^ 2 - y s ^ 2| ^ (α / 2) *
    (-σ * deriv y s / Real.sqrt (σ * (1 - deriv y s ^ 2)))
  set P' : ℝ :=
    (|t ^ 2 - y t ^ 2| ^ (α / 2) * (α * (t - y t * deriv y t) / (t ^ 2 - y t ^ 2))) *
      (-σ * deriv y t / Real.sqrt (σ * (1 - deriv y t ^ 2))) +
    |t ^ 2 - y t ^ 2| ^ (α / 2) * (-lorentzCurvature (fun u ↦ (u, y u)) t)
  have hP_deriv : HasDerivAt P P' t := hrpow_deriv.mul hw_deriv
  have hmom_ev :
      (fun s ↦ fderiv ℝ (fun u ↦ signedGraphLagrangian α σ s (y s, u)) (deriv y s)) =ᶠ[𝓝 t]
        fun s ↦ P s • ContinuousLinearMap.id ℝ ℝ := by
    filter_upwards [hU.mem_nhds htU] with s hs
    exact fderiv_signedGraphLagrangian_vel α σ s (y s) (deriv y s) (hslope s hs)
  have hmom_deriv : HasDerivAt
      (fun s ↦ fderiv ℝ (fun u ↦ signedGraphLagrangian α σ s (y s, u)) (deriv y s))
      (P' • ContinuousLinearMap.id ℝ ℝ) t :=
    hmom_ev.hasDerivAt_iff.mpr (hP_deriv.smul_const (ContinuousLinearMap.id ℝ ℝ))
  set F : ℝ := |t ^ 2 - y t ^ 2| ^ (α / 2) * (-α * y t / (t ^ 2 - y t ^ 2)) *
    Real.sqrt (σ * (1 - deriv y t ^ 2))
  have hforce : fderiv ℝ (fun u ↦ signedGraphLagrangian α σ t (u, deriv y t)) (y t) =
      F • ContinuousLinearMap.id ℝ ℝ :=
    fderiv_signedGraphLagrangian_pos α σ t (y t) (deriv y t) hq_ne
  have hclm_iff : HasDerivAt
      (fun s ↦ fderiv ℝ (fun u ↦ signedGraphLagrangian α σ s (y s, u)) (deriv y s))
      (F • ContinuousLinearMap.id ℝ ℝ) t ↔ P' = F := by
    refine ⟨fun h ↦ ?_, fun hEq ↦ hEq ▸ hmom_deriv⟩
    have heq := hmom_deriv.unique h
    simpa using congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) heq
  rw [hforce, hclm_iff]
  have hbilin := lorentzPlaneBilin_unitNormal_graph_signed hU hy hσ hslope htU
  have hdiff_eq : P' - F = |t ^ 2 - y t ^ 2| ^ (α / 2) *
      (-lorentzCurvature (fun u ↦ (u, y u)) t -
        σ * α * lorentzPlaneBilin (lorentzUnitNormal (fun u ↦ (u, y u)) t) (t, y t) /
          (t ^ 2 - y t ^ 2)) := by
    dsimp only [P', F]
    rw [hbilin]
    field_simp [hq_ne, hsqrt_pos.ne']
    rw [Real.sq_sqrt hpos.le]
    ring
  have hquad_t : lorentzPlaneQuad (t, y t) = t ^ 2 - y t ^ 2 := lorentzPlaneQuad_apply (t, y t)
  rw [hquad_t, ← sub_eq_zero, hdiff_eq, mul_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (by linear_combination -h)⟩
  have h2 := h.resolve_left hrpow_pos.ne'
  linear_combination -h2

end UnifiedGraphCalculus

/-! ### 3. Spacelike Euler--Lagrange Theorem and $\mathcal{C}^-$ Sign Counterexample -/

section SpacelikeEulerLagrange

private theorem spacelikeGraphLagrangian_eq_signed (α : ℝ) :
    spacelikeGraphLagrangian α = signedGraphLagrangian α 1 := by
  ext x yv; simp [signedGraphLagrangian]

/-- Uniform Euler--Lagrange characterization for `spacelikeGraphLagrangian α` on any open
neighborhood `U` of $[a, b]$ avoiding the lightlike cone $\mathcal{C}$. -/
theorem isActionStationary_spacelikeGraphLagrangian_iff (α : ℝ) {a b : ℝ} {U : Set ℝ} {y : ℝ → ℝ}
    (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hy : ContDiffOn ℝ 2 y U)
    (hslope : ∀ x ∈ U, deriv y x ^ 2 < 1) (hcone : ∀ x ∈ U, (x, y x) ∉ lightlikeCone) :
    TauCeti.IsActionStationary 2 (spacelikeGraphLagrangian α) y a b ↔
      ∀ x ∈ Ioo a b, lorentzCurvature (fun u ↦ (u, y u)) x =
        -α * lorentzPlaneBilin (lorentzUnitNormal (fun u ↦ (u, y u)) x) (x, y x) /
          lorentzPlaneQuad (x, y x) := by
  rw [spacelikeGraphLagrangian_eq_signed]
  simpa using isActionStationary_signedGraphLagrangian_iff (σ := 1) α hab hU hsub hy (by norm_num)
    (fun x hx ↦ by linarith [hslope x hx]) hcone

/-- For a $C^2$ spacelike graph in $\mathcal{C}^+$, action stationarity for
`spacelikeGraphLagrangian α` on $[a, b]$ is equivalent to `IsAlphaStationaryOn α` on $(a, b)$. -/
theorem isActionStationary_spacelikeGraphLagrangian_posLorentzCone_iff (α : ℝ) {a b : ℝ}
    {U : Set ℝ} {y : ℝ → ℝ} (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hy : ContDiffOn ℝ 2 y U) (hslope : ∀ x ∈ U, deriv y x ^ 2 < 1)
    (hcone : ∀ x ∈ U, (x, y x) ∈ posLorentzCone) :
    TauCeti.IsActionStationary 2 (spacelikeGraphLagrangian α) y a b ↔
      IsAlphaStationaryOn α (Ioo a b) (fun x ↦ (x, y x)) := by
  have hIoo_sub : Ioo a b ⊆ U := Ioo_subset_Icc_self.trans hsub
  have hnd : IsNonDegenerateCurveOn (Ioo a b) (fun x ↦ (x, y x)) :=
    isNonDegenerateCurveOn_iff.mpr (Or.inl (isSpacelikeCurveOn_graph isOpen_Ioo
      (hy.mono hIoo_sub) fun x hx ↦ hslope x (hIoo_sub hx)))
  have hnot_null : ∀ x ∈ Ioo a b, (x, y x) ∉ lightlikeCone :=
    fun x hx ↦ notMem_lightlikeCone_of_mem_posLorentzCone (hcone x (hIoo_sub hx))
  rw [isActionStationary_spacelikeGraphLagrangian_iff α hab hU hsub hy hslope
    (fun x hx ↦ notMem_lightlikeCone_of_mem_posLorentzCone (hcone x hx)), isAlphaStationaryOn_iff]
  refine ⟨fun hEL ↦ ⟨hnd, hnot_null, fun x hx ↦ ?_⟩, fun ⟨_, _, heq⟩ x hx ↦ ?_⟩
  · rw [isAlphaStationaryEqAt_iff, abs_lorentzPlaneQuad_of_mem_posLorentzCone
      (hcone x (hIoo_sub hx))]
    exact hEL x hx
  · have h := isAlphaStationaryEqAt_iff.mp (heq x hx)
    rwa [abs_lorentzPlaneQuad_of_mem_posLorentzCone (hcone x (hIoo_sub hx))] at h

/-- Repaired Euler--Lagrange theorem in $\mathcal{C}^-$: for a $C^2$ spacelike graph in
$\mathcal{C}^-$, action stationarity for `spacelikeGraphLagrangian α` on $[a, b]$ is equivalent to
`IsAlphaStationaryOn (-α)` on $(a, b)$. -/
theorem isActionStationary_spacelikeGraphLagrangian_negLorentzCone_iff (α : ℝ) {a b : ℝ}
    {U : Set ℝ} {y : ℝ → ℝ} (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hy : ContDiffOn ℝ 2 y U) (hslope : ∀ x ∈ U, deriv y x ^ 2 < 1)
    (hcone : ∀ x ∈ U, (x, y x) ∈ negLorentzCone) :
    TauCeti.IsActionStationary 2 (spacelikeGraphLagrangian α) y a b ↔
      IsAlphaStationaryOn (-α) (Ioo a b) (fun x ↦ (x, y x)) := by
  have hIoo_sub : Ioo a b ⊆ U := Ioo_subset_Icc_self.trans hsub
  have hnd : IsNonDegenerateCurveOn (Ioo a b) (fun x ↦ (x, y x)) :=
    isNonDegenerateCurveOn_iff.mpr (Or.inl (isSpacelikeCurveOn_graph isOpen_Ioo
      (hy.mono hIoo_sub) fun x hx ↦ hslope x (hIoo_sub hx)))
  have hnot_null : ∀ x ∈ Ioo a b, (x, y x) ∉ lightlikeCone :=
    fun x hx ↦ notMem_lightlikeCone_of_mem_negLorentzCone (hcone x (hIoo_sub hx))
  rw [isActionStationary_spacelikeGraphLagrangian_iff α hab hU hsub hy hslope
    (fun x hx ↦ notMem_lightlikeCone_of_mem_negLorentzCone (hcone x hx)), isAlphaStationaryOn_iff]
  refine ⟨fun hEL ↦ ⟨hnd, hnot_null, fun x hx ↦ ?_⟩, fun ⟨_, _, heq⟩ x hx ↦ ?_⟩
  · rw [isAlphaStationaryEqAt_iff, abs_lorentzPlaneQuad_of_mem_negLorentzCone
      (hcone x (hIoo_sub hx)), neg_neg, div_neg, ← neg_div]
    simpa [neg_mul] using hEL x hx
  · have h := isAlphaStationaryEqAt_iff.mp (heq x hx)
    rw [abs_lorentzPlaneQuad_of_mem_negLorentzCone (hcone x (hIoo_sub hx)), neg_neg, div_neg] at h
    linear_combination h

/-- Genuine-carrier counterexample in $\mathcal{C}^-$: the unit hyperbolic circle graph
$y(x) = \sqrt{1 + x^2}$ on $[-1, 1]$ is a $C^2$ spacelike graph in $\mathcal{C}^-$ satisfying
`IsAlphaStationaryOn 1 (Ioo (-1) 1)`, yet it is not action-stationary for
`spacelikeGraphLagrangian 1` (and is instead action-stationary for `spacelikeGraphLagrangian (-1)`).
-/
theorem counterexample_spacelikeGraph_negLorentzCone :
    let y : ℝ → ℝ := fun x ↦ Real.sqrt (1 + x ^ 2)
    let γ : ℝ → ℝ × ℝ := fun x ↦ (x, y x)
    ContDiffOn ℝ 2 y univ ∧ (∀ x : ℝ, deriv y x ^ 2 < 1) ∧ MapsTo γ univ negLorentzCone ∧
      IsAlphaStationaryOn 1 (Ioo (-1) 1) γ ∧
      ¬ TauCeti.IsActionStationary 2 (spacelikeGraphLagrangian 1) y (-1) 1 ∧
      TauCeti.IsActionStationary 2 (spacelikeGraphLagrangian (-1)) y (-1) 1 := by
  intro y γ
  have h1x_pos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x ↦ by positivity
  have hy_c2 : ContDiffOn ℝ 2 y univ := fun x _ ↦ by
    have heq : y = fun u ↦ (1 + u ^ 2) ^ ((1 : ℝ) / 2) := funext fun u ↦ Real.sqrt_eq_rpow _
    rw [heq]
    exact ((contDiffAt_const.add (contDiffAt_id.pow 2)).rpow_const_of_ne
      (h1x_pos x).ne').contDiffWithinAt
  have hdy : ∀ x : ℝ, deriv y x = x / Real.sqrt (1 + x ^ 2) := fun x ↦ by
    have hd : HasDerivAt (fun u ↦ 1 + u ^ 2) (2 * x) x :=
      ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id' x).pow 2)).congr_deriv (by simp)
    exact (hd.sqrt (h1x_pos x).ne').congr_deriv (by
      field_simp [(Real.sqrt_pos.mpr (h1x_pos x)).ne']) |>.deriv
  have hslope : ∀ x : ℝ, deriv y x ^ 2 < 1 := fun x ↦ by
    rw [hdy x, div_pow, Real.sq_sqrt (h1x_pos x).le, div_lt_one (h1x_pos x)]; linarith
  have hcone : MapsTo γ univ negLorentzCone := fun x _ ↦ by
    rw [mem_negLorentzCone_iff, lorentzPlaneQuad_apply]
    dsimp only [γ, y]; rw [Real.sq_sqrt (h1x_pos x).le]; norm_num
  have hcurv : ∀ x : ℝ, lorentzCurvature γ x = 1 := fun x ↦ by
    rw [lorentzCurvature_graph_eq_deriv isOpen_univ hy_c2 (fun u _ ↦ hslope u) (mem_univ x)]
    have hsimp : (fun u ↦ deriv y u / Real.sqrt (1 - deriv y u ^ 2)) = fun u ↦ u :=
      funext fun u ↦ by
        have hpos_u := h1x_pos u
        have h1_sub : 1 - deriv y u ^ 2 = (1 + u ^ 2)⁻¹ := by
          rw [hdy u, div_pow, Real.sq_sqrt hpos_u.le]; field_simp [hpos_u.ne']; ring
        rw [h1_sub, Real.sqrt_inv, hdy u]; field_simp [(Real.sqrt_pos.mpr hpos_u).ne']
    rw [hsimp, deriv_id'']
  have hbilin : ∀ x : ℝ, lorentzPlaneBilin (lorentzUnitNormal γ x) (γ x) = -1 := fun x ↦ by
    have hpos_x := h1x_pos x
    have h1_sub : 1 - deriv y x ^ 2 = (1 + x ^ 2)⁻¹ := by
      rw [hdy x, div_pow, Real.sq_sqrt hpos_x.le]; field_simp [hpos_x.ne']; ring
    rw [lorentzUnitNormal_graph isOpen_univ hy_c2 (fun u _ ↦ hslope u) (mem_univ x), h1_sub,
      Real.sqrt_inv, inv_inv, hdy x]
    dsimp only [γ, y]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, lorentzPlaneBilin_apply]
    field_simp [(Real.sqrt_pos.mpr hpos_x).ne']
    rw [Real.sq_sqrt hpos_x.le]; ring
  have hquad : ∀ x : ℝ, |lorentzPlaneQuad (γ x)| = 1 := fun x ↦ by
    dsimp only [γ, y]; rw [lorentzPlaneQuad_apply, Real.sq_sqrt (h1x_pos x).le]; norm_num
  have hstat1 : IsAlphaStationaryOn 1 (Ioo (-1) 1) γ :=
    isAlphaStationaryOn_iff.mpr
      ⟨isNonDegenerateCurveOn_iff.mpr (Or.inl (isSpacelikeCurveOn_graph isOpen_Ioo
          (hy_c2.mono (subset_univ _)) fun x _ ↦ hslope x)),
        fun x _ ↦ notMem_lightlikeCone_of_mem_negLorentzCone (hcone (mem_univ x)),
        fun x _ ↦ isAlphaStationaryEqAt_iff.mpr (by rw [hcurv x, hbilin x, hquad x]; norm_num)⟩
  have hiff := fun α ↦ isActionStationary_spacelikeGraphLagrangian_negLorentzCone_iff α
    (by norm_num : (-1 : ℝ) < 1) isOpen_univ (subset_univ _) hy_c2 (fun x _ ↦ hslope x)
    (fun x hx ↦ hcone hx)
  have hnot_act1 : ¬ TauCeti.IsActionStationary 2 (spacelikeGraphLagrangian 1) y (-1) 1 := by
    intro hact
    have hstat_neg1 := (hiff 1).mp hact
    have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
    have heq0 := isAlphaStationaryEqAt_iff.mp ((isAlphaStationaryOn_iff.mp hstat_neg1).2.2 0 h0)
    rw [hcurv 0, hbilin 0, hquad 0] at heq0; norm_num at heq0
  have hact_neg1 : TauCeti.IsActionStationary 2 (spacelikeGraphLagrangian (-1)) y (-1) 1 := by
    rw [hiff (-1), neg_neg]; exact hstat1
  exact ⟨hy_c2, hslope, hcone, hstat1, hnot_act1, hact_neg1⟩

end SpacelikeEulerLagrange

/-! ### 4. Timelike Graph Lagrangian and Euler--Lagrange Equivalence -/

section TimelikeEulerLagrange

/-- Graph Lagrangian $J_\alpha^{\mathrm{tl}}(x, y, v) = |x^2 - y^2|^{\alpha/2} \sqrt{v^2 - 1}$ for
timelike graphs $x \mapsto (x, y(x))$ with $v^2 > 1$ in $\mathbb{L}^2$. -/
def timelikeGraphLagrangian (α : ℝ) : ℝ → ℝ × ℝ → ℝ :=
  fun x yv ↦ |x ^ 2 - yv.1 ^ 2| ^ (α / 2) * Real.sqrt (yv.2 ^ 2 - 1)

theorem timelikeGraphLagrangian_def (α : ℝ) :
    timelikeGraphLagrangian α =
      fun x yv ↦ |x ^ 2 - yv.1 ^ 2| ^ (α / 2) * Real.sqrt (yv.2 ^ 2 - 1) := by rfl

@[simp, grind =] theorem timelikeGraphLagrangian_apply (α x : ℝ) (yv : ℝ × ℝ) :
    timelikeGraphLagrangian α x yv =
      |x ^ 2 - yv.1 ^ 2| ^ (α / 2) * Real.sqrt (yv.2 ^ 2 - 1) := by rfl

private theorem timelikeGraphLagrangian_eq_signed (α : ℝ) :
    timelikeGraphLagrangian α = signedGraphLagrangian α (-1) := by
  ext x yv; simp [signedGraphLagrangian]

/-- Timelike graph criterion for $x \mapsto (x, y(x))$ when $1 < y'(x)^2$ on open `I`. -/
theorem isTimelikeCurveOn_graph {I : Set ℝ} {y : ℝ → ℝ} (hI : IsOpen I)
    (hy : ContDiffOn ℝ 2 y I) (hslope : ∀ x ∈ I, 1 < deriv y x ^ 2) :
    IsTimelikeCurveOn I (fun x ↦ (x, y x)) := by
  refine isTimelikeCurveOn_iff.mpr ⟨contDiffOn_id.prodMk hy, fun x hx ↦ ?_⟩
  rw [((hasDerivAt_id' x).prodMk
    (differentiableAt_of_contDiffOn_two hI hy hx).hasDerivAt).deriv, lorentzPlaneQuad_apply]
  linarith [hslope x hx]

/-- Unit normal formula $N(x) = (y'(x)^2 - 1)^{-1/2} (y'(x), 1)$ along a timelike graph. -/
theorem lorentzUnitNormal_timelikeGraph {I : Set ℝ} {y : ℝ → ℝ} (hI : IsOpen I)
    (hy : ContDiffOn ℝ 2 y I) (hslope : ∀ x ∈ I, 1 < deriv y x ^ 2) {x : ℝ} (hx : x ∈ I) :
    lorentzUnitNormal (fun u ↦ (u, y u)) x =
      (Real.sqrt (deriv y x ^ 2 - 1))⁻¹ • (deriv y x, 1) := by
  have hneg : (1 : ℝ) ^ 2 - deriv y x ^ 2 < 0 := by linarith [hslope x hx]
  rw [lorentzUnitNormal_apply, lorentzUnitTangent_apply, lorentzSpeed_apply,
    ((hasDerivAt_id' x).prodMk (differentiableAt_of_contDiffOn_two hI hy hx).hasDerivAt).deriv,
    lorentzPlaneQuad_apply, abs_of_neg hneg]
  have h1 : -((1 : ℝ) ^ 2 - deriv y x ^ 2) = deriv y x ^ 2 - 1 := by ring
  rw [h1]; ext <;> simp

/-- Divergence-form curvature identity $\kappa(x) = -(y' / \sqrt{y'^2 - 1})'(x)$ along a timelike
graph $x \mapsto (x, y(x))$. -/
theorem lorentzCurvature_timelikeGraph_eq_neg_deriv {I : Set ℝ} {y : ℝ → ℝ} (hI : IsOpen I)
    (hy : ContDiffOn ℝ 2 y I) (hslope : ∀ x ∈ I, 1 < deriv y x ^ 2) {x : ℝ} (hx : x ∈ I) :
    lorentzCurvature (fun u ↦ (u, y u)) x =
      -deriv (fun u ↦ deriv y u / Real.sqrt (deriv y u ^ 2 - 1)) x := by
  have hd := hasDerivAt_graph_momentum_factor (σ := -1) hI hy (by norm_num)
    (fun u hu ↦ by linarith [hslope u hu]) hx
  have hfun : (fun s ↦ -(-1 : ℝ) * deriv y s / Real.sqrt ((-1 : ℝ) * (1 - deriv y s ^ 2))) =
      fun s ↦ deriv y s / Real.sqrt (deriv y s ^ 2 - 1) := by
    ext s; ring_nf
  rw [hfun] at hd; linarith [hd.deriv]

/-- Uniform Euler--Lagrange characterization for `timelikeGraphLagrangian α` on any open
neighborhood `U` of $[a, b]$ avoiding the lightlike cone $\mathcal{C}$. -/
theorem isActionStationary_timelikeGraphLagrangian_iff (α : ℝ) {a b : ℝ} {U : Set ℝ} {y : ℝ → ℝ}
    (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hy : ContDiffOn ℝ 2 y U)
    (hslope : ∀ x ∈ U, 1 < deriv y x ^ 2) (hcone : ∀ x ∈ U, (x, y x) ∉ lightlikeCone) :
    TauCeti.IsActionStationary 2 (timelikeGraphLagrangian α) y a b ↔
      ∀ x ∈ Ioo a b, lorentzCurvature (fun u ↦ (u, y u)) x =
        α * lorentzPlaneBilin (lorentzUnitNormal (fun u ↦ (u, y u)) x) (x, y x) /
          lorentzPlaneQuad (x, y x) := by
  rw [timelikeGraphLagrangian_eq_signed]
  simpa using isActionStationary_signedGraphLagrangian_iff (σ := -1) α hab hU hsub hy (by norm_num)
    (fun x hx ↦ by linarith [hslope x hx]) hcone

/-- For a $C^2$ timelike graph in $\mathcal{C}^-$, action stationarity for
`timelikeGraphLagrangian α` on $[a, b]$ is equivalent to `IsAlphaStationaryOn α` on $(a, b)$. -/
theorem isActionStationary_timelikeGraphLagrangian_negLorentzCone_iff (α : ℝ) {a b : ℝ}
    {U : Set ℝ} {y : ℝ → ℝ} (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hy : ContDiffOn ℝ 2 y U) (hslope : ∀ x ∈ U, 1 < deriv y x ^ 2)
    (hcone : ∀ x ∈ U, (x, y x) ∈ negLorentzCone) :
    TauCeti.IsActionStationary 2 (timelikeGraphLagrangian α) y a b ↔
      IsAlphaStationaryOn α (Ioo a b) (fun x ↦ (x, y x)) := by
  have hIoo_sub : Ioo a b ⊆ U := Ioo_subset_Icc_self.trans hsub
  have hnd : IsNonDegenerateCurveOn (Ioo a b) (fun x ↦ (x, y x)) :=
    isNonDegenerateCurveOn_iff.mpr (Or.inr (isTimelikeCurveOn_graph isOpen_Ioo
      (hy.mono hIoo_sub) fun x hx ↦ hslope x (hIoo_sub hx)))
  have hnot_null : ∀ x ∈ Ioo a b, (x, y x) ∉ lightlikeCone :=
    fun x hx ↦ notMem_lightlikeCone_of_mem_negLorentzCone (hcone x (hIoo_sub hx))
  rw [isActionStationary_timelikeGraphLagrangian_iff α hab hU hsub hy hslope
    (fun x hx ↦ notMem_lightlikeCone_of_mem_negLorentzCone (hcone x hx)), isAlphaStationaryOn_iff]
  refine ⟨fun hEL ↦ ⟨hnd, hnot_null, fun x hx ↦ ?_⟩, fun ⟨_, _, heq⟩ x hx ↦ ?_⟩
  · rw [isAlphaStationaryEqAt_iff, abs_lorentzPlaneQuad_of_mem_negLorentzCone
      (hcone x (hIoo_sub hx)), div_neg, ← neg_div]
    simpa [neg_mul] using hEL x hx
  · have h := isAlphaStationaryEqAt_iff.mp (heq x hx)
    rw [abs_lorentzPlaneQuad_of_mem_negLorentzCone (hcone x (hIoo_sub hx)), div_neg] at h
    linear_combination h

/-- For a $C^2$ timelike graph in $\mathcal{C}^+$, action stationarity for
`timelikeGraphLagrangian α` on $[a, b]$ is equivalent to `IsAlphaStationaryOn (-α)` on $(a, b)$. -/
theorem isActionStationary_timelikeGraphLagrangian_posLorentzCone_iff (α : ℝ) {a b : ℝ}
    {U : Set ℝ} {y : ℝ → ℝ} (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hy : ContDiffOn ℝ 2 y U) (hslope : ∀ x ∈ U, 1 < deriv y x ^ 2)
    (hcone : ∀ x ∈ U, (x, y x) ∈ posLorentzCone) :
    TauCeti.IsActionStationary 2 (timelikeGraphLagrangian α) y a b ↔
      IsAlphaStationaryOn (-α) (Ioo a b) (fun x ↦ (x, y x)) := by
  have hIoo_sub : Ioo a b ⊆ U := Ioo_subset_Icc_self.trans hsub
  have hnd : IsNonDegenerateCurveOn (Ioo a b) (fun x ↦ (x, y x)) :=
    isNonDegenerateCurveOn_iff.mpr (Or.inr (isTimelikeCurveOn_graph isOpen_Ioo
      (hy.mono hIoo_sub) fun x hx ↦ hslope x (hIoo_sub hx)))
  have hnot_null : ∀ x ∈ Ioo a b, (x, y x) ∉ lightlikeCone :=
    fun x hx ↦ notMem_lightlikeCone_of_mem_posLorentzCone (hcone x (hIoo_sub hx))
  rw [isActionStationary_timelikeGraphLagrangian_iff α hab hU hsub hy hslope
    (fun x hx ↦ notMem_lightlikeCone_of_mem_posLorentzCone (hcone x hx)), isAlphaStationaryOn_iff]
  refine ⟨fun hEL ↦ ⟨hnd, hnot_null, fun x hx ↦ ?_⟩, fun ⟨_, _, heq⟩ x hx ↦ ?_⟩
  · rw [isAlphaStationaryEqAt_iff, abs_lorentzPlaneQuad_of_mem_posLorentzCone
      (hcone x (hIoo_sub hx)), neg_neg]
    exact hEL x hx
  · have h := isAlphaStationaryEqAt_iff.mp (heq x hx)
    rwa [abs_lorentzPlaneQuad_of_mem_posLorentzCone (hcone x (hIoo_sub hx)), neg_neg] at h

end TimelikeEulerLagrange

end Papers.arxiv_2508_17314
end
