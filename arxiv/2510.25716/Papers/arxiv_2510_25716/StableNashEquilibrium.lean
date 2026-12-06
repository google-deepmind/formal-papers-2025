module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Vater, Katherine Rossella Foglia,
   Vittorio Colao, Alfio Borzì, "A Low-Rank Symplectic Gradient Adjustment Method for Computing
   Nash Equilibria", arXiv:2510.25716 (v1), https://arxiv.org/abs/2510.25716v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25716.NashEquilibrium
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Game Hessian Decomposition and Stable Nash Equilibria

This module formalizes the smooth optimality criteria, game Hessian decomposition, and stable
Nash equilibrium characterization in Vater, Foglia, Colao, and Borzì, *A Low-Rank Symplectic
Gradient Adjustment Method for Computing Nash Equilibria* (`arXiv:2510.25716v1`, Section 2):

* Partial gradients (`partialGradX`, `partialGradY`) and game gradient (`gameGradient`).
* Interior first- and second-order necessary conditions
  (`gameGradient_eq_zero_of_isTwoPlayerNashEquilibriumOn`,
  `gameGradient_eq_zero_of_isLocalTwoPlayerNashEquilibrium`,
  `ownHessianX_posSemidef`, `ownHessianY_posSemidef`).
* Interior second-order sufficiency (`isLocalTwoPlayerNashEquilibrium_of_strict_secondOrder`).
* Game Hessian `gameHessian` and its symmetric/antisymmetric splitting `gameHessianSymm` +
  `gameHessianSkew`, with isolation from Hessian invertibility
  (`isIsolatedLocalTwoPlayerNashEquilibrium_of_isUnit_gameHessian`).
* Stable Nash equilibria (`IsStableNashEquilibrium`), characterization via
  `(gameHessianSymm f g w).PosSemidef`, invertibility from strict quadratic
  positivity (`isUnit_of_dotProduct_mulVec_pos`), and zero-sum stability
  (`isStableNashEquilibrium_of_zeroSum`).

## Source correspondence

* Equations `(equiGradNE)`, `(eq:DefGameGradient)`, `(equiHess1NE)` (`main.tex:610-632`):
  `partialGradX`, `partialGradY`, `gameGradient`,
  `gameGradient_eq_zero_of_isTwoPlayerNashEquilibriumOn`,
  `gameGradient_eq_zero_of_isLocalTwoPlayerNashEquilibrium`,
  `ownHessianX_posSemidef`, `ownHessianY_posSemidef`,
  `isLocalTwoPlayerNashEquilibrium_of_strict_secondOrder`.
* Equation `(eq:DefGameHessian)` and Hessian splitting (`main.tex:634-650`): `gameHessian`,
  `gameHessianSymm`, `gameHessianSkew`, `gameHessian_eq_add`, `skew_quadForm_eq_zero`,
  `quadForm_gameHessian_eq_symm`,
  `isIsolatedLocalTwoPlayerNashEquilibrium_of_isUnit_gameHessian`.
* `DefSNEpoint` (`main.tex:656-659`): `IsStableNashEquilibrium`,
  `isStableNashEquilibrium_iff_symm_posSemidef`.
* Zero-sum stability lemma (`main.tex:731-754`): `isStableNashEquilibrium_of_zeroSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_25716

open Filter Topology
open scoped InnerProductSpace Matrix

section LocalAndStableNE

/-- Partial gradient `∂_x f(x, y)` in Euclidean coordinates `ℝ^m`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def partialGradX {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
    (fderiv ℝ (fun x ↦ f (x, w.2)) w.1)

theorem partialGradX_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    partialGradX f w =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
        (fderiv ℝ (fun x ↦ f (x, w.2)) w.1) :=
  rfl

@[simp]
theorem inner_partialGradX_eq {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    ⟪partialGradX f w, u⟫_ℝ = fderiv ℝ (fun x ↦ f (x, w.2)) w.1 u :=
  InnerProductSpace.toDual_symm_apply

/-- Partial gradient `∂_y g(x, y)` in Euclidean coordinates `ℝ^n`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def partialGradY {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (fderiv ℝ (fun y ↦ g (w.1, y)) w.2)

theorem partialGradY_def {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    partialGradY g w =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (fun y ↦ g (w.1, y)) w.2) :=
  rfl

@[simp]
theorem inner_partialGradY_eq {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪partialGradY g w, v⟫_ℝ = fderiv ℝ (fun y ↦ g (w.1, y)) w.2 v :=
  InnerProductSpace.toDual_symm_apply

/-- The game gradient `F(x, y) = (∂_x f(x, y), ∂_y g(x, y))` on
`EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def gameGradient {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  (partialGradX f w, partialGradY g w)

theorem gameGradient_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    gameGradient f g w = (partialGradX f w, partialGradY g w) :=
  rfl

@[simp]
theorem gameGradient_fst {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    (gameGradient f g w).1 = partialGradX f w :=
  rfl

@[simp]
theorem gameGradient_snd {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    (gameGradient f g w).2 = partialGradY g w :=
  rfl

/-- Interior first-order necessary equilibrium condition: at an interior Nash equilibrium
`wStar ∈ interior (X ×ˢ Y)` of differentiable objectives `f, g`, `gameGradient f g wStar = 0`. -/
theorem gameGradient_eq_zero_of_isTwoPlayerNashEquilibriumOn {m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {wStar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hne : IsTwoPlayerNashEquilibriumOn X Y f g wStar)
    (hint : wStar ∈ interior (X ×ˢ Y))
    (hf : DifferentiableAt ℝ (fun x ↦ f (x, wStar.2)) wStar.1)
    (hg : DifferentiableAt ℝ (fun y ↦ g (wStar.1, y)) wStar.2) :
    gameGradient f g wStar = 0 := by
  rcases hne with ⟨-, -, hminX, hminY⟩
  rw [interior_prod_eq, Set.mem_prod] at hint
  have hlocX : IsLocalMin (fun x ↦ f (x, wStar.2)) wStar.1 :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hint.1) fun x hx ↦ hminX x hx
  have hlocY : IsLocalMin (fun y ↦ g (wStar.1, y)) wStar.2 :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hint.2) fun y hy ↦ hminY y hy
  have hdx : fderiv ℝ (fun x ↦ f (x, wStar.2)) wStar.1 = 0 :=
    hlocX.hasFDerivAt_eq_zero hf.hasFDerivAt
  have hdy : fderiv ℝ (fun y ↦ g (wStar.1, y)) wStar.2 = 0 :=
    hlocY.hasFDerivAt_eq_zero hg.hasFDerivAt
  refine Prod.ext ?_ ?_
  · refine ext_inner_right ℝ fun u ↦ ?_
    simp [inner_partialGradX_eq, hdx]
  · refine ext_inner_right ℝ fun v ↦ ?_
    simp [inner_partialGradY_eq, hdy]

/-- Interior first-order necessary equilibrium condition for local Nash equilibria: if
`wStar ∈ interior (X ×ˢ Y)` is a local two-player Nash equilibrium,
then `gameGradient f g wStar = 0`. -/
theorem gameGradient_eq_zero_of_isLocalTwoPlayerNashEquilibrium {m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {wStar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hne : IsLocalTwoPlayerNashEquilibrium X Y f g wStar)
    (hint : wStar ∈ interior (X ×ˢ Y))
    (hf : DifferentiableAt ℝ (fun x ↦ f (x, wStar.2)) wStar.1)
    (hg : DifferentiableAt ℝ (fun y ↦ g (wStar.1, y)) wStar.2) :
    gameGradient f g wStar = 0 := by
  rcases hne with ⟨U, hU, V, hV, ⟨-, -, hminX, hminY⟩⟩
  rw [interior_prod_eq, Set.mem_prod] at hint
  have hlocX : IsLocalMin (fun x ↦ f (x, wStar.2)) wStar.1 :=
    Filter.eventually_of_mem
      (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hint.1) hU) fun x hx ↦ hminX x hx
  have hlocY : IsLocalMin (fun y ↦ g (wStar.1, y)) wStar.2 :=
    Filter.eventually_of_mem
      (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hint.2) hV) fun y hy ↦ hminY y hy
  have hdx : fderiv ℝ (fun x ↦ f (x, wStar.2)) wStar.1 = 0 :=
    hlocX.hasFDerivAt_eq_zero hf.hasFDerivAt
  have hdy : fderiv ℝ (fun y ↦ g (wStar.1, y)) wStar.2 = 0 :=
    hlocY.hasFDerivAt_eq_zero hg.hasFDerivAt
  refine Prod.ext ?_ ?_
  · refine ext_inner_right ℝ fun u ↦ ?_
    simp [inner_partialGradX_eq, hdx]
  · refine ext_inner_right ℝ fun v ↦ ?_
    simp [inner_partialGradY_eq, hdy]

/-- Second-order necessary condition along any direction `u` for a `C²` local minimizer. -/
private lemma fderiv2_self_nonneg_of_isLocalMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ x₀) (hmin : IsLocalMin φ x₀) (u : E) :
    0 ≤ fderiv ℝ (fderiv ℝ φ) x₀ u u := by
  let γ : ℝ → ℝ := fun t ↦ φ (x₀ + t • u)
  let dγ : ℝ → ℝ := fun t ↦ fderiv ℝ φ (x₀ + t • u) u
  have hline : ContDiffAt ℝ 2 (fun t : ℝ ↦ x₀ + t • u) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hdγ_eq : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt γ (dγ t) t := by
    have hdiff_ev : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ φ (x₀ + t • u) := by
      have h1 : ∀ᶠ z in nhds x₀, DifferentiableAt ℝ φ z :=
        (hφ.eventually (by decide)).mono fun z hz ↦ hz.differentiableAt (by decide)
      exact hline.continuousAt.tendsto.eventually (by simpa using h1)
    refine hdiff_ev.mono fun t ht ↦ ?_
    have hline_t : HasDerivAt (fun s : ℝ ↦ x₀ + s • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add x₀
    exact ht.hasFDerivAt.comp_hasDerivAt t hline_t
  have hdγ_deriv : HasDerivAt dγ (fderiv ℝ (fderiv ℝ φ) x₀ u u) 0 := by
    have h1 : HasFDerivAt (fun z ↦ fderiv ℝ φ z u)
        ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ φ) x₀)) x₀ := by
      have hdf : DifferentiableAt ℝ (fderiv ℝ φ) x₀ :=
        (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      exact (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x₀ hdf.hasFDerivAt
    have hline0 : HasDerivAt (fun s : ℝ ↦ x₀ + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x₀
    have h1' : HasFDerivAt (fun z ↦ fderiv ℝ φ z u)
        ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ φ) x₀))
        (x₀ + (0 : ℝ) • u) := by
      simpa using h1
    exact h1'.comp_hasDerivAt (0 : ℝ) hline0
  have hmin' : ∀ᶠ y in nhds x₀, φ x₀ ≤ φ y := hmin
  have hdγ0 : dγ 0 = 0 := by
    have h0 : HasDerivAt γ (dγ 0) 0 := hdγ_eq.self_of_nhds
    have hmin_γ : IsLocalMin γ 0 :=
      (hline.continuousAt.tendsto.eventually (by simpa using hmin')).mono fun t ht ↦ by
        simpa [γ] using ht
    exact h0.deriv.symm.trans hmin_γ.deriv_eq_zero
  by_contra hneg
  push Not at hneg
  have hlim_neg : ∀ᶠ c in nhdsWithin (0 : ℝ) {0}ᶜ, (dγ c - dγ 0) / c < 0 := by
    have h1 := (hdγ_deriv.tendsto_slope_zero).eventually (Iio_mem_nhds hneg)
    refine h1.mono fun c hc ↦ ?_
    simpa [zero_add, smul_eq_mul, inv_mul_eq_div] using hc
  have hγ_min_ev : ∀ᶠ t in nhds (0 : ℝ), γ 0 ≤ γ t :=
    (hline.continuousAt.tendsto.eventually (by simpa using hmin')).mono fun t ht ↦ by
      simpa [γ] using ht
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlim_neg
  rw [Metric.eventually_nhds_iff] at hdγ_eq hγ_min_ev
  obtain ⟨δ₁, hδ₁, h1⟩ := hlim_neg
  obtain ⟨δ₂, hδ₂, h2⟩ := hdγ_eq
  obtain ⟨δ₃, hδ₃, h3⟩ := hγ_min_ev
  let t := min (min δ₁ δ₂) δ₃ / 2
  have ht_pos : 0 < t := by positivity
  have ht_δ₂ : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt γ (dγ s) s := by
    intro s hs
    refine h2 ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    have hm1 : t ≤ min δ₁ δ₂ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hm2 : min δ₁ δ₂ / 2 ≤ δ₂ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith [hs.2]
  have hcont_Icc : ContinuousOn γ (Set.Icc 0 t) :=
    fun s hs ↦ (ht_δ₂ s hs).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := _root_.exists_hasDerivAt_eq_slope γ dγ ht_pos hcont_Icc
    (fun s hs ↦ ht_δ₂ s ⟨hs.1.le, hs.2.le⟩)
  have hγt_ge : γ 0 ≤ γ t := by
    refine h3 ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    have hm : t ≤ δ₃ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  have hdc_nonneg : 0 ≤ dγ c := by
    rw [hc_eq]
    exact div_nonneg (sub_nonneg.mpr hγt_ge) (sub_nonneg.mpr ht_pos.le)
  have hc_dist : dist c 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
    have hm1 : t ≤ min δ₁ δ₂ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hm2 : min δ₁ δ₂ / 2 ≤ δ₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith [hc_mem.2]
  have hdc_lt : (dγ c - dγ 0) / c < 0 := h1 hc_dist hc_mem.1.ne'
  rw [hdγ0, sub_zero] at hdc_lt
  have hdiv_nonneg : 0 ≤ dγ c / c := div_nonneg hdc_nonneg hc_mem.1.le
  linarith

/-- Second-order sufficient condition for a local minimizer in a finite-dimensional normed space:
if `φ` is `C²` at `x₀`, `fderiv ℝ φ x₀ = 0`, and `∀ u ≠ 0, 0 < fderiv ℝ (fderiv ℝ φ) x₀ u u`,
then `IsLocalMin φ x₀`. -/
private lemma isLocalMin_of_fderiv_zero_fderiv2_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 2 φ x₀) (hgrad : fderiv ℝ φ x₀ = 0)
    (hpos : ∀ u ≠ 0, 0 < fderiv ℝ (fderiv ℝ φ) x₀ u u) :
    IsLocalMin φ x₀ := by
  by_cases htriv : Subsingleton E
  · refine Filter.eventually_of_mem Filter.univ_mem fun x _ ↦ ?_
    rw [Subsingleton.elim x x₀]
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp htriv
    let S : Set E := Metric.sphere (0 : E) 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    have hq_cont : Continuous (fun u : E ↦ fderiv ℝ (fderiv ℝ φ) x₀ u u) :=
      (fderiv ℝ (fderiv ℝ φ) x₀).continuous₂.comp (continuous_id.prodMk continuous_id)
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := hS_comp.exists_isMinOn hS_ne hq_cont.continuousOn
    set c : ℝ := fderiv ℝ (fderiv ℝ φ) x₀ u₀ u₀
    have hc_pos : 0 < c := hpos u₀ fun hu0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right, hu0, norm_zero] at hu₀S
      linarith
    have hquad_lb : ∀ u : E, c * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x₀ u u := by
      intro u
      by_cases hu : u = 0
      · simp [hu]
      · have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu
        set w : E := (‖u‖⁻¹) • u
        have hwS : w ∈ S := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hu_norm), inv_mul_cancel₀ hu_norm.ne']
        have hmin : c ≤ fderiv ℝ (fderiv ℝ φ) x₀ w w := hu₀_min hwS
        have hscal : fderiv ℝ (fderiv ℝ φ) x₀ w w =
            (‖u‖⁻¹) ^ 2 * fderiv ℝ (fderiv ℝ φ) x₀ u u := by
          simp only [w, map_smul, smul_apply, smul_eq_mul]
          ring
        rw [hscal] at hmin
        have hsq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_norm
        have hmul := mul_le_mul_of_nonneg_left hmin hsq.le
        have hsimp : ‖u‖ ^ 2 * ((‖u‖⁻¹) ^ 2 * fderiv ℝ (fderiv ℝ φ) x₀ u u) =
            fderiv ℝ (fderiv ℝ φ) x₀ u u := by
          field_simp [hu_norm.ne']
        linarith
    have hd2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ φ)) x₀ :=
      ((hφ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
    have hdiff_ev : ∀ᶠ z in nhds x₀, DifferentiableAt ℝ φ z ∧
        DifferentiableAt ℝ (fderiv ℝ φ) z := by
      have h1 : ∀ᶠ z in nhds x₀, ContDiffAt ℝ 2 φ z := hφ.eventually (by norm_num)
      refine h1.mono fun z hz ↦ ⟨hz.differentiableAt (by norm_num),
        (hz.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)⟩
    have hnorm_ev : ∀ᶠ z in nhds x₀,
        ‖fderiv ℝ (fderiv ℝ φ) z - fderiv ℝ (fderiv ℝ φ) x₀‖ < c / 2 := by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hd2_cont (c / 2) (by positivity)
    rw [Metric.eventually_nhds_iff] at hdiff_ev hnorm_ev
    obtain ⟨δ₁, hδ₁, hdiff_ball⟩ := hdiff_ev
    obtain ⟨δ₂, hδ₂, hnorm_ball⟩ := hnorm_ev
    set δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    set h : E := x - x₀
    let γ : ℝ → E := fun t ↦ x₀ + t • h
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball x₀ δ := fun t ht ↦ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      calc t * ‖x - x₀‖ ≤ 1 * ‖x - x₀‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ = dist x x₀ := by rw [one_mul, dist_eq_norm]
        _ < δ := hx
    let ψ : ℝ → ℝ := fun t ↦ fderiv ℝ φ (γ t) h
    let dψ : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ φ) (γ t) h h
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ h t := fun t ↦ by
      simpa [γ] using ((hasDerivAt_id t).smul_const h).const_add x₀
    have h_deriv_φ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ φ (γ s)) (ψ t) t := by
      intro t ht
      have h1 := hdiff_ball (lt_of_lt_of_le (hγ_mem t ht) (min_le_left _ _))
      exact h1.1.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have h_deriv_ψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (dψ t) t := by
      intro t ht
      have h1 := hdiff_ball (lt_of_lt_of_le (hγ_mem t ht) (min_le_left _ _))
      have h2 : HasFDerivAt (fun z ↦ fderiv ℝ φ z h)
          ((ContinuousLinearMap.apply ℝ ℝ h).comp (fderiv ℝ (fderiv ℝ φ) (γ t))) (γ t) :=
        (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp (γ t) h1.2.hasFDerivAt
      exact h2.comp_hasDerivAt t (hγ_deriv t)
    have hdψ_nonneg : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ dψ ξ := by
      intro ξ hξ
      have hnorm_lt : ‖fderiv ℝ (fderiv ℝ φ) (γ ξ) - fderiv ℝ (fderiv ℝ φ) x₀‖ < c / 2 :=
        hnorm_ball (lt_of_lt_of_le (hγ_mem ξ hξ) (min_le_right _ _))
      have hdiff_lb : |dψ ξ - fderiv ℝ (fderiv ℝ φ) x₀ h h| ≤ (c / 2) * ‖h‖ ^ 2 := by
        have h1 : dψ ξ - fderiv ℝ (fderiv ℝ φ) x₀ h h =
            ((fderiv ℝ (fderiv ℝ φ) (γ ξ) - fderiv ℝ (fderiv ℝ φ) x₀) h) h := rfl
        rw [h1, ← Real.norm_eq_abs]
        calc ‖((fderiv ℝ (fderiv ℝ φ) (γ ξ) - fderiv ℝ (fderiv ℝ φ) x₀) h) h‖
            ≤ ‖(fderiv ℝ (fderiv ℝ φ) (γ ξ) - fderiv ℝ (fderiv ℝ φ) x₀) h‖ * ‖h‖ :=
              ((fderiv ℝ (fderiv ℝ φ) (γ ξ) - fderiv ℝ (fderiv ℝ φ) x₀) h).le_opNorm h
          _ ≤ (‖fderiv ℝ (fderiv ℝ φ) (γ ξ) - fderiv ℝ (fderiv ℝ φ) x₀‖ * ‖h‖) * ‖h‖ := by
              gcongr
              exact (fderiv ℝ (fderiv ℝ φ) (γ ξ) - fderiv ℝ (fderiv ℝ φ) x₀).le_opNorm h
          _ ≤ (c / 2 * ‖h‖) * ‖h‖ := by gcongr
          _ = (c / 2) * ‖h‖ ^ 2 := by ring
      have hq := hquad_lb h
      have h2 := (abs_le.mp hdiff_lb).1
      have hch : 0 ≤ c * ‖h‖ ^ 2 := mul_nonneg hc_pos.le (sq_nonneg _)
      linarith
    have hψ_mono : MonotoneOn ψ (Set.Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun s hs ↦ (h_deriv_ψ s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        exact (h_deriv_ψ s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hs
        rw [(h_deriv_ψ s ⟨hs.1.le, hs.2.le⟩).deriv]
        exact hdψ_nonneg s ⟨hs.1.le, hs.2.le⟩
    have hψ_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ t := by
      intro t ht
      have hψ0 : ψ 0 = 0 := by simp [ψ, γ, hgrad]
      rw [← hψ0]
      exact hψ_mono (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
    have hφ_mono : MonotoneOn (fun s ↦ φ (γ s)) (Set.Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun s hs ↦ (h_deriv_φ s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        exact (h_deriv_φ s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hs
        rw [(h_deriv_φ s ⟨hs.1.le, hs.2.le⟩).deriv]
        exact hψ_nonneg s ⟨hs.1.le, hs.2.le⟩
    have hle := hφ_mono (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
    simpa [γ, h] using hle

/-- Interior second-order necessary condition `(equiHess1NE)` for player 1: at an interior
Nash equilibrium `wStar ∈ interior (X ×ˢ Y)`, `∂²_{xx} f(wStar) ⪰ 0`. -/
theorem ownHessianX_posSemidef {m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {wStar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hne : IsTwoPlayerNashEquilibriumOn X Y f g wStar)
    (hint : wStar ∈ interior (X ×ˢ Y))
    (hf : ContDiffAt ℝ 2 (fun x ↦ f (x, wStar.2)) wStar.1)
    (u : EuclideanSpace ℝ (Fin m)) :
    0 ≤ fderiv ℝ (fderiv ℝ (fun x ↦ f (x, wStar.2))) wStar.1 u u := by
  rcases hne with ⟨-, -, hminX, -⟩
  rw [interior_prod_eq, Set.mem_prod] at hint
  have hlocX : IsLocalMin (fun x ↦ f (x, wStar.2)) wStar.1 :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hint.1) fun x hx ↦ hminX x hx
  exact fderiv2_self_nonneg_of_isLocalMin hf hlocX u

/-- Interior second-order necessary condition `(equiHess1NE)` for player 2: at an interior
Nash equilibrium `wStar ∈ interior (X ×ˢ Y)`, `∂²_{yy} g(wStar) ⪰ 0`. -/
theorem ownHessianY_posSemidef {m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {wStar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hne : IsTwoPlayerNashEquilibriumOn X Y f g wStar)
    (hint : wStar ∈ interior (X ×ˢ Y))
    (hg : ContDiffAt ℝ 2 (fun y ↦ g (wStar.1, y)) wStar.2)
    (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fderiv ℝ (fderiv ℝ (fun y ↦ g (wStar.1, y))) wStar.2 v v := by
  rcases hne with ⟨-, -, -, hminY⟩
  rw [interior_prod_eq, Set.mem_prod] at hint
  have hlocY : IsLocalMin (fun y ↦ g (wStar.1, y)) wStar.2 :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hint.2) fun y hy ↦ hminY y hy
  exact fderiv2_self_nonneg_of_isLocalMin hg hlocY v

/-- **Second-order sufficient condition for local Nash equilibrium (`main.tex:630-632`)**:
at an interior stationary point `wStar ∈ interior (X ×ˢ Y)` (`F(wStar) = 0`), if `f(·, y_*)`
and `g(x_*, ·)` are `C²` and strictly convex along every nonzero direction in their Hessians,
then `wStar` is a local two-player Nash equilibrium. -/
theorem isLocalTwoPlayerNashEquilibrium_of_strict_secondOrder {m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {wStar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hwStar : wStar ∈ interior (X ×ˢ Y))
    (hf_cd : ContDiffAt ℝ 2 (fun x ↦ f (x, wStar.2)) wStar.1)
    (hg_cd : ContDiffAt ℝ 2 (fun y ↦ g (wStar.1, y)) wStar.2)
    (hgrad : gameGradient f g wStar = 0)
    (hposX : ∀ u ≠ 0, 0 < fderiv ℝ (fderiv ℝ (fun x ↦ f (x, wStar.2))) wStar.1 u u)
    (hposY : ∀ v ≠ 0, 0 < fderiv ℝ (fderiv ℝ (fun y ↦ g (wStar.1, y))) wStar.2 v v) :
    IsLocalTwoPlayerNashEquilibrium X Y f g wStar := by
  have hdx0 : fderiv ℝ (fun x ↦ f (x, wStar.2)) wStar.1 = 0 := by
    ext u
    have h1 : partialGradX f wStar = 0 := congrArg Prod.fst hgrad
    have h2 : ⟪partialGradX f wStar, u⟫_ℝ = 0 := by simp [h1]
    rwa [inner_partialGradX_eq] at h2
  have hdy0 : fderiv ℝ (fun y ↦ g (wStar.1, y)) wStar.2 = 0 := by
    ext v
    have h1 : partialGradY g wStar = 0 := congrArg Prod.snd hgrad
    have h2 : ⟪partialGradY g wStar, v⟫_ℝ = 0 := by simp [h1]
    rwa [inner_partialGradY_eq] at h2
  have hminX : {x | f (wStar.1, wStar.2) ≤ f (x, wStar.2)} ∈ nhds wStar.1 :=
    isLocalMin_of_fderiv_zero_fderiv2_pos hf_cd hdx0 hposX
  have hminY : {y | g (wStar.1, wStar.2) ≤ g (wStar.1, y)} ∈ nhds wStar.2 :=
    isLocalMin_of_fderiv_zero_fderiv2_pos hg_cd hdy0 hposY
  rw [interior_prod_eq, Set.mem_prod] at hwStar
  refine ⟨{x | f (wStar.1, wStar.2) ≤ f (x, wStar.2)}, hminX,
    {y | g (wStar.1, wStar.2) ≤ g (wStar.1, y)}, hminY, ?_⟩
  refine ⟨⟨interior_subset hwStar.1, show f (wStar.1, wStar.2) ≤ f (wStar.1, wStar.2) from le_rfl⟩,
    ⟨interior_subset hwStar.2, show g (wStar.1, wStar.2) ≤ g (wStar.1, wStar.2) from le_rfl⟩,
    fun x hx ↦ hx.2, fun y hy ↦ hy.2⟩

/-- The game Hessian `H(w) = DF(w)` represented as a matrix on `(Fin m) ⊕ (Fin n)`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def gameHessian {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.of fun i j ↦
    let ej : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
      Sum.elim (fun j₁ ↦ (EuclideanSpace.single j₁ 1, 0))
        (fun j₂ ↦ (0, EuclideanSpace.single j₂ 1)) j
    let dF := fderiv ℝ (gameGradient f g) w ej
    Sum.elim (fun i₁ ↦ dF.1.ofLp i₁) (fun i₂ ↦ dF.2.ofLp i₂) i

theorem gameHessian_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    gameHessian f g w = Matrix.of fun i j ↦
      let ej : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
        Sum.elim (fun j₁ ↦ (EuclideanSpace.single j₁ 1, 0))
          (fun j₂ ↦ (0, EuclideanSpace.single j₂ 1)) j
      let dF := fderiv ℝ (gameGradient f g) w ej
      Sum.elim (fun i₁ ↦ dF.1.ofLp i₁) (fun i₂ ↦ dF.2.ofLp i₂) i :=
  rfl

@[simp]
theorem gameHessian_apply {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    (i j : Fin m ⊕ Fin n) :
    gameHessian f g w i j =
      let ej : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
        Sum.elim (fun j₁ ↦ (EuclideanSpace.single j₁ 1, 0))
          (fun j₂ ↦ (0, EuclideanSpace.single j₂ 1)) j
      let dF := fderiv ℝ (gameGradient f g) w ej
      Sum.elim (fun i₁ ↦ dF.1.ofLp i₁) (fun i₂ ↦ dF.2.ofLp i₂) i :=
  rfl

/-- Symmetric part `S(w) = (1/2) (H(w) + H(w)ᵀ)` of the game Hessian. -/
@[nolint defsWithUnderscore, expose]
noncomputable def gameHessianSymm {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  (1 / 2 : ℝ) • (gameHessian f g w + (gameHessian f g w)ᵀ)

theorem gameHessianSymm_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    gameHessianSymm f g w = (1 / 2 : ℝ) • (gameHessian f g w + (gameHessian f g w)ᵀ) :=
  rfl

@[simp]
theorem gameHessianSymm_apply {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    (i j : Fin m ⊕ Fin n) :
    gameHessianSymm f g w i j = (1 / 2 : ℝ) * (gameHessian f g w i j + gameHessian f g w j i) :=
  rfl

/-- Antisymmetric part `A(w) = (1/2) (H(w) - H(w)ᵀ)` of the game Hessian. -/
@[nolint defsWithUnderscore, expose]
noncomputable def gameHessianSkew {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  (1 / 2 : ℝ) • (gameHessian f g w - (gameHessian f g w)ᵀ)

theorem gameHessianSkew_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    gameHessianSkew f g w = (1 / 2 : ℝ) • (gameHessian f g w - (gameHessian f g w)ᵀ) :=
  rfl

@[simp]
theorem gameHessianSkew_apply {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    (i j : Fin m ⊕ Fin n) :
    gameHessianSkew f g w i j = (1 / 2 : ℝ) * (gameHessian f g w i j - gameHessian f g w j i) :=
  rfl

theorem gameHessian_eq_add {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    gameHessian f g w = gameHessianSymm f g w + gameHessianSkew f g w := by
  ext i j
  simp only [Matrix.add_apply, gameHessianSymm_apply, gameHessianSkew_apply]
  ring

theorem gameHessianSymm_transpose {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    (gameHessianSymm f g w)ᵀ = gameHessianSymm f g w := by
  ext i j
  simp only [Matrix.transpose_apply, gameHessianSymm_apply]
  ring

theorem gameHessianSkew_transpose {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    (gameHessianSkew f g w)ᵀ = -gameHessianSkew f g w := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, gameHessianSkew_apply]
  ring

/-- The quadratic form of a skew-symmetric real matrix vanishes identically. -/
theorem skew_quadForm_eq_zero {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : Aᵀ = -A)
    (z : ι → ℝ) : dotProduct z (A.mulVec z) = 0 := by
  have h1 : dotProduct z (A.mulVec z) = dotProduct z (Aᵀ.mulVec z) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [hA, Matrix.neg_mulVec, dotProduct_neg] at h1
  linarith

/-- The quadratic form of the game Hessian coincides with that of its symmetric part. -/
theorem quadForm_gameHessian_eq_symm {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (z : Fin m ⊕ Fin n → ℝ) :
    dotProduct z ((gameHessian f g w).mulVec z) =
      dotProduct z ((gameHessianSymm f g w).mulVec z) := by
  rw [gameHessian_eq_add, Matrix.add_mulVec, dotProduct_add,
    skew_quadForm_eq_zero (gameHessianSkew_transpose f g w) z, add_zero]

/-- **Strict quadratic positivity implies invertibility (`main.tex:3241-3243`)**: if
`0 < dotProduct z (H.mulVec z)` for every `z ≠ 0`, then `H` is invertible (`IsUnit H`). -/
theorem isUnit_of_dotProduct_mulVec_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hpos : ∀ z : ι → ℝ, z ≠ 0 → 0 < dotProduct z (H.mulVec z)) :
    IsUnit H := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨z, hz0, hHz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hlt := hpos z hz0
  rw [hHz, dotProduct_zero] at hlt
  exact lt_irrefl 0 hlt

/-- **Isolation from invertible Jacobian (`main.tex:649-650`)**: if `F` is `C¹` near an interior
local Nash equilibrium `wStar` with `gameHessian f g wStar` invertible (`IsUnit`), then `wStar` is
an isolated local two-player Nash equilibrium. -/
theorem isIsolatedLocalTwoPlayerNashEquilibrium_of_isUnit_gameHessian {m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {wStar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hloc : IsLocalTwoPlayerNashEquilibrium X Y f g wStar)
    (hint : wStar ∈ interior (X ×ˢ Y))
    (hF_cd : ContDiffAt ℝ 1 (gameGradient f g) wStar)
    (hinv : IsUnit (gameHessian f g wStar))
    (hf_diff : ∀ᶠ w in nhds wStar, DifferentiableAt ℝ (fun x ↦ f (x, w.2)) w.1)
    (hg_diff : ∀ᶠ w in nhds wStar, DifferentiableAt ℝ (fun y ↦ g (w.1, y)) w.2) :
    IsIsolatedLocalTwoPlayerNashEquilibrium X Y f g wStar := by
  refine ⟨hloc, ?_⟩
  let E := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let F := gameGradient f g
  have hF_strict : HasStrictFDerivAt F (fderiv ℝ F wStar) wStar :=
    hF_cd.hasStrictFDerivAt (hF_cd.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hinj : Function.Injective (fderiv ℝ F wStar) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let z : Fin m ⊕ Fin n → ℝ := Sum.elim v.1.ofLp v.2.ofLp
    have hv_sum : v = ∑ j : Fin m ⊕ Fin n, z j •
        Sum.elim (fun j₁ ↦ (EuclideanSpace.single j₁ (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))))
          (fun j₂ ↦ ((0 : EuclideanSpace ℝ (Fin m)), EuclideanSpace.single j₂ (1 : ℝ))) j := by
      refine Prod.ext ?_ ?_
      · ext i
        simp [z, Fintype.sum_sum_type, Prod.fst_sum, EuclideanSpace.single, Pi.single_apply,
          Finset.sum_apply]
      · ext j
        simp [z, Fintype.sum_sum_type, Prod.snd_sum, EuclideanSpace.single, Pi.single_apply,
          Finset.sum_apply]
    have hmul0 : (gameHessian f g wStar).mulVec z = 0 := by
      ext i
      have hcoord : Sum.elim (fun i₁ ↦ (fderiv ℝ F wStar v).1.ofLp i₁)
          (fun i₂ ↦ (fderiv ℝ F wStar v).2.ofLp i₂) i = 0 := by
        cases i <;> simp [hv]
      rw [Pi.zero_apply, ← hcoord]
      conv_rhs => rw [hv_sum, map_sum]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, gameHessian_apply,
        Sum.elim_inl, Sum.elim_inr]
      cases i with
      | inl i₁ =>
        simp only [Sum.elim_inl, Prod.fst_sum, Prod.fst_add, PiLp.add_apply]
        have h_ofLp_sum : ∀ (α : Type) (s : Finset α)
            (g : α → EuclideanSpace ℝ (Fin m)),
            (∑ c ∈ s, g c).ofLp = ∑ c ∈ s, (g c).ofLp := fun α s g ↦
          map_sum (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)) g s
        rw [h_ofLp_sum (Fin m) Finset.univ _, h_ofLp_sum (Fin n) Finset.univ _]
        simp only [Finset.sum_apply]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [map_smul]
          simp [F, mul_comm]
        · refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [map_smul]
          simp [F, mul_comm]
      | inr i₂ =>
        simp only [Sum.elim_inr, Prod.snd_sum, Prod.snd_add, PiLp.add_apply]
        have h_ofLp_sum : ∀ (α : Type) (s : Finset α)
            (g : α → EuclideanSpace ℝ (Fin n)),
            (∑ c ∈ s, g c).ofLp = ∑ c ∈ s, (g c).ofLp := fun α s g ↦
          map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) g s
        rw [h_ofLp_sum (Fin m) Finset.univ _, h_ofLp_sum (Fin n) Finset.univ _]
        simp only [Finset.sum_apply]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [map_smul]
          simp [F, mul_comm]
        · refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [map_smul]
          simp [F, mul_comm]
    have hdet_u : IsUnit (gameHessian f g wStar).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hinv
    have hz0 : z = 0 := by
      calc z = (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ).mulVec z :=
              (Matrix.one_mulVec z).symm
        _ = ((gameHessian f g wStar)⁻¹ * gameHessian f g wStar).mulVec z := by
              rw [Matrix.nonsing_inv_mul _ hdet_u]
        _ = (gameHessian f g wStar)⁻¹.mulVec ((gameHessian f g wStar).mulVec z) := by
              rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
    refine Prod.ext ?_ ?_
    · ext i; exact congrFun hz0 (Sum.inl i)
    · ext j; exact congrFun hz0 (Sum.inr j)
  have hbi : Function.Bijective (fderiv ℝ F wStar).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let DF_lin : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ F wStar).toLinearMap hbi).toContinuousLinearEquiv
  have hDF_coe : (DF_lin : E →L[ℝ] E) = fderiv ℝ F wStar :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  have hF_equiv : HasStrictFDerivAt F (DF_lin : E →L[ℝ] E) wStar := by
    rwa [hDF_coe]
  let H_homeo := hF_equiv.toOpenPartialHomeomorph F
  have hwStar_src : wStar ∈ H_homeo.source := hF_equiv.mem_toOpenPartialHomeomorph_source
  let D : Set E := {w | DifferentiableAt ℝ (fun x ↦ f (x, w.2)) w.1} ∩
    {w | DifferentiableAt ℝ (fun y ↦ g (w.1, y)) w.2}
  have hD_mem : D ∈ nhds wStar := Filter.inter_mem hf_diff hg_diff
  have hFwStar : F wStar = 0 :=
    gameGradient_eq_zero_of_isLocalTwoPlayerNashEquilibrium hloc hint
      hf_diff.self_of_nhds hg_diff.self_of_nhds
  have hW_mem : (interior (X ×ˢ Y) ∩ H_homeo.source) ∩ D ∈ nhds wStar :=
    Filter.inter_mem
      (Filter.inter_mem (isOpen_interior.mem_nhds hint)
        (H_homeo.open_source.mem_nhds hwStar_src))
      hD_mem
  refine ⟨(interior (X ×ˢ Y) ∩ H_homeo.source) ∩ D, hW_mem, fun w hw hloc_w ↦ ?_⟩
  have hw_grad0 : F w = 0 :=
    gameGradient_eq_zero_of_isLocalTwoPlayerNashEquilibrium hloc_w hw.1.1 hw.2.1 hw.2.2
  have hFw_eq : H_homeo w = H_homeo wStar := by
    simp [H_homeo, hF_equiv.toOpenPartialHomeomorph_coe, hw_grad0, hFwStar]
  exact H_homeo.injOn hw.1.2 hwStar_src hFw_eq

/-- A Nash equilibrium `wStar ∈ X ×ˢ Y` is *stable* (SNE) if the game Hessian `H(wStar)` is
invertible (`IsUnit (gameHessian f g wStar)`) and positive semidefinite in the quadratic-form
sense (`∀ z, 0 ≤ dotProduct z ((gameHessian f g wStar).mulVec z)`). -/
@[nolint defsWithUnderscore, expose]
def IsStableNashEquilibrium {m n : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin m))) (Y : Set (EuclideanSpace ℝ (Fin n)))
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (wStar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) : Prop :=
  IsTwoPlayerNashEquilibriumOn X Y f g wStar ∧
    IsUnit (gameHessian f g wStar) ∧
    ∀ z : Fin m ⊕ Fin n → ℝ, 0 ≤ dotProduct z ((gameHessian f g wStar).mulVec z)

theorem isStableNashEquilibrium_def {m n : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin m))) (Y : Set (EuclideanSpace ℝ (Fin n)))
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (wStar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    IsStableNashEquilibrium X Y f g wStar =
      (IsTwoPlayerNashEquilibriumOn X Y f g wStar ∧
        IsUnit (gameHessian f g wStar) ∧
        ∀ z : Fin m ⊕ Fin n → ℝ, 0 ≤ dotProduct z ((gameHessian f g wStar).mulVec z)) :=
  rfl

@[simp]
theorem isStableNashEquilibrium_iff {m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {wStar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)} :
    IsStableNashEquilibrium X Y f g wStar ↔
      IsTwoPlayerNashEquilibriumOn X Y f g wStar ∧
        IsUnit (gameHessian f g wStar) ∧
        ∀ z : Fin m ⊕ Fin n → ℝ, 0 ≤ dotProduct z ((gameHessian f g wStar).mulVec z) :=
  Iff.rfl

/-- Characterization of quadratic-form positive semidefiniteness via
`(gameHessianSymm f g w).PosSemidef`. -/
theorem isStableNashEquilibrium_iff_symm_posSemidef {m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {wStar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)} :
    IsStableNashEquilibrium X Y f g wStar ↔
      IsTwoPlayerNashEquilibriumOn X Y f g wStar ∧
        IsUnit (gameHessian f g wStar) ∧
        (gameHessianSymm f g wStar).PosSemidef := by
  simp only [IsStableNashEquilibrium, quadForm_gameHessian_eq_symm,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hsymm : (gameHessianSymm f g wStar).IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      gameHessianSymm_transpose f g wStar
  exact ⟨fun h ↦ ⟨hsymm, h⟩, fun h ↦ h.2⟩

/-- Coordinate formula for `partialGradX` when `f` is differentiable at `u`. -/
theorem partialGradX_ofLp {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f u) (i : Fin m) :
    (partialGradX f u).ofLp i = fderiv ℝ f u (EuclideanSpace.single i 1, 0) := by
  have h1 : (partialGradX f u).ofLp i =
      ⟪EuclideanSpace.single i (1 : ℝ), partialGradX f u⟫_ℝ := by
    rw [EuclideanSpace.inner_single_left]; simp
  rw [h1, real_inner_comm, inner_partialGradX_eq]
  have hcomp : (fun x ↦ f (x, u.2)) = f ∘ (fun x ↦ (x, u.2)) := rfl
  rw [hcomp, fderiv_comp u.1 hf (differentiableAt_id.prodMk (differentiableAt_const u.2))]
  exact DFunLike.congr_arg (fderiv ℝ f u)
    (DFunLike.congr_fun
      ((hasFDerivAt_id (𝕜 := ℝ) u.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) u.2 u.1)).fderiv
      (EuclideanSpace.single i 1))

/-- Coordinate formula for `partialGradY` when `g` is differentiable at `u`. -/
theorem partialGradY_ofLp {m n : ℕ}
    {g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g u) (j : Fin n) :
    (partialGradY g u).ofLp j = fderiv ℝ g u (0, EuclideanSpace.single j 1) := by
  have h1 : (partialGradY g u).ofLp j =
      ⟪EuclideanSpace.single j (1 : ℝ), partialGradY g u⟫_ℝ := by
    rw [EuclideanSpace.inner_single_left]; simp
  rw [h1, real_inner_comm, inner_partialGradY_eq]
  have hcomp : (fun y ↦ g (u.1, y)) = g ∘ (fun y ↦ (u.1, y)) := rfl
  rw [hcomp, fderiv_comp u.2 hg ((differentiableAt_const u.1).prodMk differentiableAt_id)]
  exact DFunLike.congr_arg (fderiv ℝ g u)
    (DFunLike.congr_fun
      ((hasFDerivAt_const (𝕜 := ℝ) u.1 u.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) u.2)).fderiv
      (EuclideanSpace.single j 1))

/-- Matrix entries of `gameHessian f g w` as second Fréchet derivatives when `f, g` are `C²`
at `w`. -/
theorem gameHessian_apply_of_contDiffAt {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w) (i j : Fin m ⊕ Fin n) :
    gameHessian f g w i j =
      let ej : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
        Sum.elim (fun j₁ ↦ (EuclideanSpace.single j₁ 1, 0))
          (fun j₂ ↦ (0, EuclideanSpace.single j₂ 1)) j
      Sum.elim (fun i₁ ↦ fderiv ℝ (fderiv ℝ f) w ej (EuclideanSpace.single i₁ 1, 0))
        (fun i₂ ↦ fderiv ℝ (fderiv ℝ g) w ej (0, EuclideanSpace.single i₂ 1)) i := by
  let ej : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    Sum.elim (fun j₁ ↦ (EuclideanSpace.single j₁ 1, 0))
      (fun j₂ ↦ (0, EuclideanSpace.single j₂ 1)) j
  have hf_ev : ∀ᶠ u in nhds w, DifferentiableAt ℝ f u :=
    (hf.eventually (by decide)).mono fun u hu ↦ hu.differentiableAt (by decide)
  have hg_ev : ∀ᶠ u in nhds w, DifferentiableAt ℝ g u :=
    (hg.eventually (by decide)).mono fun u hu ↦ hu.differentiableAt (by decide)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) w :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) w :=
    (hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hdiff_F : DifferentiableAt ℝ (gameGradient f g) w := by
    refine DifferentiableAt.prodMk ?_ ?_
    · rw [differentiableAt_piLp]
      intro i₁
      have hev : (fun u ↦ (partialGradX f u).ofLp i₁) =ᶠ[nhds w]
          (fun u ↦ fderiv ℝ f u (EuclideanSpace.single i₁ 1, 0)) :=
        hf_ev.mono fun u hu ↦ partialGradX_ofLp hu i₁
      have happ : DifferentiableAt ℝ
          (fun L : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ ↦
            L (EuclideanSpace.single i₁ 1, 0)) (fderiv ℝ f w) :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i₁ 1, 0)).differentiableAt
      exact (happ.comp w hdf).congr_of_eventuallyEq hev
    · rw [differentiableAt_piLp]
      intro i₂
      have hev : (fun u ↦ (partialGradY g u).ofLp i₂) =ᶠ[nhds w]
          (fun u ↦ fderiv ℝ g u (0, EuclideanSpace.single i₂ 1)) :=
        hg_ev.mono fun u hu ↦ partialGradY_ofLp hu i₂
      have happ : DifferentiableAt ℝ
          (fun L : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ ↦
            L (0, EuclideanSpace.single i₂ 1)) (fderiv ℝ g w) :=
        (ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single i₂ 1)).differentiableAt
      exact (happ.comp w hdg).congr_of_eventuallyEq hev
  have hd_fst : ∀ i₁ : Fin m,
      (fderiv ℝ (gameGradient f g) w ej).1.ofLp i₁ =
        fderiv ℝ (fderiv ℝ f) w ej (EuclideanSpace.single i₁ 1, 0) := by
    intro i₁
    have hcomp1 : HasFDerivAt (fun u ↦ (partialGradX f u).ofLp i₁)
        ((PiLp.proj 2 (fun _ : Fin m ↦ ℝ) i₁).comp
          ((ContinuousLinearMap.fst ℝ
            (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))).comp
            (fderiv ℝ (gameGradient f g) w))) w := by
      have h' : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) ↦ x.ofLp i₁)
          (PiLp.proj 2 (fun _ : Fin m ↦ ℝ) i₁) (gameGradient f g w).1 :=
        PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin m ↦ ℝ)
          (gameGradient f g w).1 i₁
      exact h'.comp w (hasFDerivAt_fst.comp w hdiff_F.hasFDerivAt)
    have ha : HasFDerivAt
        (fun L : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ ↦
          L (EuclideanSpace.single i₁ 1, 0))
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i₁ 1, 0)) (fderiv ℝ f w) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i₁ 1, 0)).hasFDerivAt
    have hcomp2 : HasFDerivAt (fun u ↦ fderiv ℝ f u (EuclideanSpace.single i₁ 1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i₁ 1, 0)).comp
          (fderiv ℝ (fderiv ℝ f) w)) w :=
      ha.comp w hdf.hasFDerivAt
    have hev : (fun u ↦ fderiv ℝ f u (EuclideanSpace.single i₁ 1, 0)) =ᶠ[nhds w]
        (fun u ↦ (partialGradX f u).ofLp i₁) :=
      hf_ev.mono fun u hu ↦ (partialGradX_ofLp hu i₁).symm
    exact congrArg (fun L ↦ L ej) ((hcomp1.congr_of_eventuallyEq hev).unique hcomp2)
  have hd_snd : ∀ i₂ : Fin n,
      (fderiv ℝ (gameGradient f g) w ej).2.ofLp i₂ =
        fderiv ℝ (fderiv ℝ g) w ej (0, EuclideanSpace.single i₂ 1) := by
    intro i₂
    have hcomp1 : HasFDerivAt (fun u ↦ (partialGradY g u).ofLp i₂)
        ((PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i₂).comp
          ((ContinuousLinearMap.snd ℝ
            (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))).comp
            (fderiv ℝ (gameGradient f g) w))) w := by
      have h' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i₂)
          (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i₂) (gameGradient f g w).2 :=
        PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin n ↦ ℝ)
          (gameGradient f g w).2 i₂
      exact h'.comp w (hasFDerivAt_snd.comp w hdiff_F.hasFDerivAt)
    have ha : HasFDerivAt
        (fun L : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ ↦
          L (0, EuclideanSpace.single i₂ 1))
        (ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single i₂ 1)) (fderiv ℝ g w) :=
      (ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single i₂ 1)).hasFDerivAt
    have hcomp2 : HasFDerivAt (fun u ↦ fderiv ℝ g u (0, EuclideanSpace.single i₂ 1))
        ((ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single i₂ 1)).comp
          (fderiv ℝ (fderiv ℝ g) w)) w :=
      ha.comp w hdg.hasFDerivAt
    have hev : (fun u ↦ fderiv ℝ g u (0, EuclideanSpace.single i₂ 1)) =ᶠ[nhds w]
        (fun u ↦ (partialGradY g u).ofLp i₂) :=
      hg_ev.mono fun u hu ↦ (partialGradY_ofLp hu i₂).symm
    exact congrArg (fun L ↦ L ej) ((hcomp1.congr_of_eventuallyEq hev).unique hcomp2)
  simp only [gameHessian, Matrix.of_apply]
  cases i with
  | inl i₁ => exact hd_fst i₁
  | inr i₂ => exact hd_snd i₂

/-- In a zero-sum game (`g = -f`), `gameHessian f (-f) w` has antisymmetric off-diagonal blocks
when `f` is `C²`, so its symmetric part is block-diagonal with diagonal blocks
`∂²_{xx} f(w)` and `-∂²_{yy} f(w)`. -/
theorem gameHessianSymm_zeroSum_eq_fromBlocks {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w) :
    gameHessianSymm f (-f) w =
      Matrix.fromBlocks
        ((gameHessian f (-f) w).toBlocks₁₁) 0
        0 ((gameHessian f (-f) w).toBlocks₂₂) := by
  have hsymm_f := hf.isSymmSndFDerivAt (by simp)
  have hneg_fderiv : ∀ u, fderiv ℝ (-f) u = -fderiv ℝ f u := fun _ ↦ fderiv_neg
  have hneg_fderiv2 : fderiv ℝ (fderiv ℝ (fun x ↦ -f x)) w = -fderiv ℝ (fderiv ℝ f) w := by
    have h1 : fderiv ℝ (fun x ↦ -f x) = -fderiv ℝ f := funext hneg_fderiv
    rw [h1, fderiv_neg]
  ext i j
  cases i with
  | inl i₁ =>
    cases j with
    | inl j₁ =>
      simp only [gameHessianSymm_apply, Matrix.fromBlocks_apply₁₁, Matrix.toBlocks₁₁,
        Matrix.of_apply]
      change (1 / 2 : ℝ) *
          (gameHessian f (fun x ↦ -f x) w (Sum.inl i₁) (Sum.inl j₁) +
            gameHessian f (fun x ↦ -f x) w (Sum.inl j₁) (Sum.inl i₁)) =
        gameHessian f (fun x ↦ -f x) w (Sum.inl i₁) (Sum.inl j₁)
      rw [gameHessian_apply_of_contDiffAt hf hf.neg (Sum.inl i₁) (Sum.inl j₁),
        gameHessian_apply_of_contDiffAt hf hf.neg (Sum.inl j₁) (Sum.inl i₁)]
      simp only [Sum.elim_inl]
      rw [hsymm_f.eq]
      ring
    | inr j₂ =>
      simp only [gameHessianSymm_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      change (1 / 2 : ℝ) *
          (gameHessian f (fun x ↦ -f x) w (Sum.inl i₁) (Sum.inr j₂) +
            gameHessian f (fun x ↦ -f x) w (Sum.inr j₂) (Sum.inl i₁)) = 0
      rw [gameHessian_apply_of_contDiffAt hf hf.neg (Sum.inl i₁) (Sum.inr j₂),
        gameHessian_apply_of_contDiffAt hf hf.neg (Sum.inr j₂) (Sum.inl i₁)]
      simp only [Sum.elim_inl, Sum.elim_inr, hneg_fderiv2, neg_apply]
      rw [hsymm_f.eq]
      ring
  | inr i₂ =>
    cases j with
    | inl j₁ =>
      simp only [gameHessianSymm_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      change (1 / 2 : ℝ) *
          (gameHessian f (fun x ↦ -f x) w (Sum.inr i₂) (Sum.inl j₁) +
            gameHessian f (fun x ↦ -f x) w (Sum.inl j₁) (Sum.inr i₂)) = 0
      rw [gameHessian_apply_of_contDiffAt hf hf.neg (Sum.inr i₂) (Sum.inl j₁),
        gameHessian_apply_of_contDiffAt hf hf.neg (Sum.inl j₁) (Sum.inr i₂)]
      simp only [Sum.elim_inl, Sum.elim_inr, hneg_fderiv2, neg_apply]
      rw [hsymm_f.eq]
      ring
    | inr j₂ =>
      simp only [gameHessianSymm_apply, Matrix.fromBlocks_apply₂₂, Matrix.toBlocks₂₂,
        Matrix.of_apply]
      change (1 / 2 : ℝ) *
          (gameHessian f (fun x ↦ -f x) w (Sum.inr i₂) (Sum.inr j₂) +
            gameHessian f (fun x ↦ -f x) w (Sum.inr j₂) (Sum.inr i₂)) =
        gameHessian f (fun x ↦ -f x) w (Sum.inr i₂) (Sum.inr j₂)
      rw [gameHessian_apply_of_contDiffAt hf hf.neg (Sum.inr i₂) (Sum.inr j₂),
        gameHessian_apply_of_contDiffAt hf hf.neg (Sum.inr j₂) (Sum.inr i₂)]
      simp only [Sum.elim_inr, hneg_fderiv2, neg_apply]
      rw [hsymm_f.eq]
      ring

theorem fderiv2_prod_left {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {φ : E₁ × E₂ → ℝ} {w : E₁ × E₂} (hφ : ContDiffAt ℝ 2 φ w) (u : E₁) :
    fderiv ℝ (fderiv ℝ (fun x ↦ φ (x, w.2))) w.1 u u = fderiv ℝ (fderiv ℝ φ) w (u, 0) (u, 0) := by
  have hφx : ContDiffAt ℝ 2 (fun x ↦ φ (x, w.2)) w.1 :=
    hφ.comp w.1 (contDiffAt_id.prodMk contDiffAt_const)
  have h1 : ∀ᶠ x in nhds w.1,
      fderiv ℝ (fun x' ↦ φ (x', w.2)) x u = fderiv ℝ φ (x, w.2) (u, 0) := by
    have hφ_ev : ∀ᶠ p in nhds w, DifferentiableAt ℝ φ p :=
      (hφ.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
    refine (((contDiffAt_id (𝕜 := ℝ) (E := E₁) (n := (2 : WithTop ℕ∞))).prodMk
      contDiffAt_const).continuousAt.tendsto.eventually hφ_ev).mono fun x hx ↦ ?_
    have hcomp : (fun x' ↦ φ (x', w.2)) = φ ∘ (fun x' ↦ (x', w.2)) := rfl
    rw [hcomp, fderiv_comp x hx (differentiableAt_id.prodMk (differentiableAt_const w.2))]
    exact DFunLike.congr_arg (fderiv ℝ φ (x, w.2))
      (DFunLike.congr_fun
        ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) w.2 x)).fderiv u)
  have hdφ : DifferentiableAt ℝ (fderiv ℝ φ) w :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have ha2 : HasFDerivAt (fun L : (E₁ × E₂) →L[ℝ] ℝ ↦ L (u, 0))
      (ContinuousLinearMap.apply ℝ ℝ (u, 0)) (fderiv ℝ φ w) :=
    (ContinuousLinearMap.apply ℝ ℝ (u, 0)).hasFDerivAt
  have hinl : HasFDerivAt (fun x : E₁ ↦ (x, w.2)) (ContinuousLinearMap.inl ℝ E₁ E₂) w.1 :=
    (hasFDerivAt_id (𝕜 := ℝ) w.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) w.2 w.1)
  have h2 : HasFDerivAt (fun x ↦ fderiv ℝ φ (x, w.2) (u, 0))
      ((ContinuousLinearMap.apply ℝ ℝ (u, 0)).comp
        ((fderiv ℝ (fderiv ℝ φ) w).comp (ContinuousLinearMap.inl ℝ E₁ E₂))) w.1 := by
    convert ha2.comp w.1 (hdφ.hasFDerivAt.comp w.1 hinl) using 1
    ext; rfl
  have hdφx : DifferentiableAt ℝ (fderiv ℝ (fun x' ↦ φ (x', w.2))) w.1 :=
    (hφx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have ha3 : HasFDerivAt (fun L : E₁ →L[ℝ] ℝ ↦ L u)
      (ContinuousLinearMap.apply ℝ ℝ u) (fderiv ℝ (fun x' ↦ φ (x', w.2)) w.1) :=
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt
  have h3 : HasFDerivAt (fun x ↦ fderiv ℝ (fun x' ↦ φ (x', w.2)) x u)
      ((ContinuousLinearMap.apply ℝ ℝ u).comp
        (fderiv ℝ (fderiv ℝ (fun x' ↦ φ (x', w.2))) w.1)) w.1 :=
    ha3.comp w.1 hdφx.hasFDerivAt
  simpa using (congrArg (fun L ↦ L u) ((h2.congr_of_eventuallyEq h1).unique h3).symm)

theorem fderiv2_prod_right {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {φ : E₁ × E₂ → ℝ} {w : E₁ × E₂} (hφ : ContDiffAt ℝ 2 φ w) (v : E₂) :
    fderiv ℝ (fderiv ℝ (fun y ↦ φ (w.1, y))) w.2 v v = fderiv ℝ (fderiv ℝ φ) w (0, v) (0, v) := by
  have hφy : ContDiffAt ℝ 2 (fun y ↦ φ (w.1, y)) w.2 :=
    hφ.comp w.2 (contDiffAt_const.prodMk contDiffAt_id)
  have h1 : ∀ᶠ y in nhds w.2,
      fderiv ℝ (fun y' ↦ φ (w.1, y')) y v = fderiv ℝ φ (w.1, y) (0, v) := by
    have hφ_ev : ∀ᶠ p in nhds w, DifferentiableAt ℝ φ p :=
      (hφ.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
    refine (((contDiffAt_const (n := (2 : WithTop ℕ∞))).prodMk
      (contDiffAt_id (𝕜 := ℝ) (E := E₂))).continuousAt.tendsto.eventually hφ_ev).mono
      fun y hy ↦ ?_
    have hcomp : (fun y' ↦ φ (w.1, y')) = φ ∘ (fun y' ↦ (w.1, y')) := rfl
    rw [hcomp, fderiv_comp y hy ((differentiableAt_const w.1).prodMk differentiableAt_id)]
    exact DFunLike.congr_arg (fderiv ℝ φ (w.1, y))
      (DFunLike.congr_fun
        ((hasFDerivAt_const (𝕜 := ℝ) w.1 y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)).fderiv v)
  have hdφ : DifferentiableAt ℝ (fderiv ℝ φ) w :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have ha2 : HasFDerivAt (fun L : (E₁ × E₂) →L[ℝ] ℝ ↦ L (0, v))
      (ContinuousLinearMap.apply ℝ ℝ (0, v)) (fderiv ℝ φ w) :=
    (ContinuousLinearMap.apply ℝ ℝ (0, v)).hasFDerivAt
  have hinr : HasFDerivAt (fun y : E₂ ↦ (w.1, y)) (ContinuousLinearMap.inr ℝ E₁ E₂) w.2 :=
    (hasFDerivAt_const (𝕜 := ℝ) w.1 w.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) w.2)
  have h2 : HasFDerivAt (fun y ↦ fderiv ℝ φ (w.1, y) (0, v))
      ((ContinuousLinearMap.apply ℝ ℝ (0, v)).comp
        ((fderiv ℝ (fderiv ℝ φ) w).comp (ContinuousLinearMap.inr ℝ E₁ E₂))) w.2 := by
    convert ha2.comp w.2 (hdφ.hasFDerivAt.comp w.2 hinr) using 1
    ext; rfl
  have hdφy : DifferentiableAt ℝ (fderiv ℝ (fun y' ↦ φ (w.1, y'))) w.2 :=
    (hφy.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have ha3 : HasFDerivAt (fun L : E₂ →L[ℝ] ℝ ↦ L v)
      (ContinuousLinearMap.apply ℝ ℝ v) (fderiv ℝ (fun y' ↦ φ (w.1, y')) w.2) :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt
  have h3 : HasFDerivAt (fun y ↦ fderiv ℝ (fun y' ↦ φ (w.1, y')) y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp
        (fderiv ℝ (fderiv ℝ (fun y' ↦ φ (w.1, y'))) w.2)) w.2 :=
    ha3.comp w.2 hdφy.hasFDerivAt
  simpa using (congrArg (fun L ↦ L v) ((h2.congr_of_eventuallyEq h1).unique h3).symm)

/-- **Zero-sum stability lemma (`main.tex:731-754`)**: if `wStar = (xStar, yStar)` is an
interior Nash equilibrium of a `C²` zero-sum game (`g = -f`) and the game Hessian `H(wStar)` is
invertible, then `wStar` is a stable Nash equilibrium (`IsStableNashEquilibrium`). -/
theorem isStableNashEquilibrium_of_zeroSum {m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {wStar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hne : IsTwoPlayerNashEquilibriumOn X Y f (-f) wStar)
    (hint : wStar ∈ interior (X ×ˢ Y))
    (hf : ContDiffAt ℝ 2 f wStar)
    (hinv : IsUnit (gameHessian f (-f) wStar)) :
    IsStableNashEquilibrium X Y f (-f) wStar := by
  refine ⟨hne, hinv, fun z ↦ ?_⟩
  rw [quadForm_gameHessian_eq_symm, gameHessianSymm_zeroSum_eq_fromBlocks hf]
  rcases hne with ⟨-, -, hminX, hminY⟩
  rw [interior_prod_eq, Set.mem_prod] at hint
  have hlocX : IsLocalMin (fun x ↦ f (x, wStar.2)) wStar.1 :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hint.1) fun x hx ↦ hminX x hx
  have hlocY : IsLocalMin (fun y ↦ (-f) (wStar.1, y)) wStar.2 :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hint.2) fun y hy ↦ hminY y hy
  let ux : EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i ↦ z (Sum.inl i))
  let uy : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ z (Sum.inr j))
  have hfx_cd : ContDiffAt ℝ 2 (fun x ↦ f (x, wStar.2)) wStar.1 :=
    hf.comp wStar.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hgy_cd : ContDiffAt ℝ 2 (fun y ↦ (-f) (wStar.1, y)) wStar.2 :=
    hf.neg.comp wStar.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hqx : 0 ≤ fderiv ℝ (fderiv ℝ (fun x ↦ f (x, wStar.2))) wStar.1 ux ux :=
    fderiv2_self_nonneg_of_isLocalMin hfx_cd hlocX ux
  have hqy : 0 ≤ fderiv ℝ (fderiv ℝ (fun y ↦ (-f) (wStar.1, y))) wStar.2 uy uy :=
    fderiv2_self_nonneg_of_isLocalMin hgy_cd hlocY uy
  have hux_sum : (ux, (0 : EuclideanSpace ℝ (Fin n))) =
      ∑ i : Fin m, z (Sum.inl i) •
        (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) := by
    refine Prod.ext ?_ ?_
    · ext k
      simp [ux, Prod.fst_sum, EuclideanSpace.single, Pi.single_apply, Finset.sum_apply]
    · simp [Prod.snd_sum]
  have huy_sum : ((0 : EuclideanSpace ℝ (Fin m)), uy) =
      ∑ j : Fin n, z (Sum.inr j) •
        ((0 : EuclideanSpace ℝ (Fin m)), EuclideanSpace.single j (1 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · ext k
      simp [uy, Prod.snd_sum, EuclideanSpace.single, Pi.single_apply, Finset.sum_apply]
  have hbx : dotProduct (fun i ↦ z (Sum.inl i))
      ((gameHessian f (-f) wStar).toBlocks₁₁.mulVec (fun i ↦ z (Sum.inl i))) =
      fderiv ℝ (fderiv ℝ (fun x ↦ f (x, wStar.2))) wStar.1 ux ux := by
    rw [fderiv2_prod_left hf ux, hux_sum]
    change ∑ i : Fin m, z (Sum.inl i) *
        ∑ j : Fin m, gameHessian f (fun x ↦ -f x) wStar (Sum.inl i) (Sum.inl j) *
          z (Sum.inl j) = _
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul]
    simp_rw [gameHessian_apply_of_contDiffAt hf hf.neg (Sum.inl _) (Sum.inl _), Sum.elim_inl]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hby : dotProduct (fun j ↦ z (Sum.inr j))
      ((gameHessian f (-f) wStar).toBlocks₂₂.mulVec (fun j ↦ z (Sum.inr j))) =
      fderiv ℝ (fderiv ℝ (fun y ↦ (-f) (wStar.1, y))) wStar.2 uy uy := by
    have hcomp : fderiv ℝ (fderiv ℝ (fun y ↦ (-f) (wStar.1, y))) wStar.2 uy uy =
        fderiv ℝ (fderiv ℝ (fun x ↦ -f x)) wStar (0, uy) (0, uy) :=
      fderiv2_prod_right (φ := fun x ↦ -f x) hf.neg uy
    rw [hcomp, huy_sum]
    change ∑ i : Fin n, z (Sum.inr i) *
        ∑ j : Fin n, gameHessian f (fun x ↦ -f x) wStar (Sum.inr i) (Sum.inr j) *
          z (Sum.inr j) = _
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul]
    simp_rw [gameHessian_apply_of_contDiffAt hf hf.neg (Sum.inr _) (Sum.inr _), Sum.elim_inr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsplit : dotProduct z
      ((Matrix.fromBlocks (gameHessian f (-f) wStar).toBlocks₁₁ 0 0
        (gameHessian f (-f) wStar).toBlocks₂₂).mulVec z) =
      dotProduct (fun i ↦ z (Sum.inl i))
        ((gameHessian f (-f) wStar).toBlocks₁₁.mulVec (fun i ↦ z (Sum.inl i))) +
      dotProduct (fun j ↦ z (Sum.inr j))
        ((gameHessian f (-f) wStar).toBlocks₂₂.mulVec (fun j ↦ z (Sum.inr j))) := by
    simp only [dotProduct, Fintype.sum_sum_type, Matrix.mulVec, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [hsplit, hbx, hby]
  linarith

end LocalAndStableNE

end Papers.arxiv_2510_25716
