module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woocheol Choi, Piljae Jang, "Adaptive
   Consensus with Exponential Decay", arXiv:2506.07203 (v1), https://arxiv.org/abs/2506.07203v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FilippovSignum
public import PaperLib.Analysis.ODE.Krasovskii
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Krasovskii Differential Inclusions, Global Existence, and AC Lyapunov Comparison

This module develops the Krasovskii regularization calculus, local and global differential
inclusion existence theorems, the classical global Peano existence corollary, and inhomogeneous
absolutely continuous Lyapunov comparison lemmas under standard Lean axioms for
Woocheol Choi and Piljae Jang, *Adaptive Consensus with Exponential Decay* (`arXiv:2506.07203v1`).

## Main declarations

- `Papers.arxiv_2506_07203.krasovskiiReg`: Krasovskii regularization
  $\mathcal{K}[f](x) = \bigcap_{\nu > 0} \overline{\mathrm{co}}\, f(B(x, \nu))$, together with
  closedness, convexity, local congruence, closed-convex set bounds, norm and coordinate-box
  bounds, continuity singleton collapse, continuous-perturbation invariance, canonical bridge
  `krasovskiiReg_eq_krasovskiiRegularization` to `ODE.krasovskiiRegularization`, and Marchaud
  regularity (`isMarchaudMap_krasovskiiReg_of_locallyBounded`).
- `Papers.arxiv_2506_07203.krasovskiiReg_affine_subset`,
  `Papers.arxiv_2506_07203.krasovskiiReg_affine_of_continuousAt_of_bounded`: exact decomposition
  of $\mathcal{K}[y \mapsto g_0(y) + G_1(y)(h(y))](x)$ for continuous $g_0, G_1$ and locally
  bounded finite-dimensional $h$.
- `Papers.arxiv_2506_07203.IsKrasovskiiSolOn`,
  `Papers.arxiv_2506_07203.absolutelyContinuousOnInterval_iff_isAbsolutelyContinuousOn`,
  `Papers.arxiv_2506_07203.exists_local_isKrasovskiiSolOn_of_locallyBounded`: autonomous
  Krasovskii solutions, finite-dimensional Bochner-integral equivalence for
  `AbsolutelyContinuousOnInterval`, and local Krasovskii existence.
- `Papers.arxiv_2506_07203.IsNonautKrasovskiiSolOn`,
  `Papers.arxiv_2506_07203.IsNonautKrasovskiiSolFrom`,
  `Papers.arxiv_2506_07203.exists_global_diffInclusion_of_marchaud_linearGrowth`,
  `Papers.arxiv_2506_07203.exists_isNonautKrasovskiiSolFrom_affine_bounded`,
  `Papers.arxiv_2506_07203.exists_global_classical_sol_of_continuous_linearGrowth`:
  non-autonomous Krasovskii solutions, global existence under linear growth for autonomous
  Marchaud inclusions and affine-discontinuous non-autonomous systems, and global classical $C^1$
  trajectory existence.
- `Papers.arxiv_2506_07203.ac_duhamel_of_ae_deriv_le`,
  `Papers.arxiv_2506_07203.ac_exp_decay_add_const_of_ae_deriv_le`,
  `Papers.arxiv_2506_07203.ac_exp_decay_le_of_ae_deriv_le`,
  `Papers.arxiv_2506_07203.ac_exp_decay_lt_of_ae_deriv_le`,
  `Papers.arxiv_2506_07203.hasDerivAt_quadForm`,
  `Papers.arxiv_2506_07203.ac_quadForm_and_ae_deriv`,
  `Papers.arxiv_2506_07203.ac_dotProduct_self_and_ae_deriv`: Duhamel and constant-forcing
  exponential decay along absolutely continuous Lyapunov functions and symmetric quadratic chain
  rules.

## Source correspondence

- Section 4, Equations (4.1)–(4.2) and local existence discussion (`AdCL_v7.tex`, lines 354–365):
  `krasovskiiReg`, `IsKrasovskiiSolOn`, `exists_local_isKrasovskiiSolOn_of_locallyBounded`.
- Section 4, Equations (4.3)–(4.6) (`AdCL_v7.tex`, lines 383–400):
  `krasovskiiReg_affine_of_continuousAt_of_bounded`, `krasovskiiReg_pi_subset_Icc`,
  `IsNonautKrasovskiiSolFrom`, `exists_isNonautKrasovskiiSolFrom_affine_bounded`.
- Section 3, Equations (3.1)–(3.2) (`AdCL_v7.tex`, lines 208–241):
  `exists_global_classical_sol_of_continuous_linearGrowth`, `hasDerivAt_quadForm`.
- Section 4, Equations (4.7)–(4.19) (`AdCL_v7.tex`, lines 401–491):
  `ac_quadForm_and_ae_deriv`, `ac_duhamel_of_ae_deriv_le`,
  `ac_exp_decay_add_const_of_ae_deriv_le`, `ac_exp_decay_le_of_ae_deriv_le`,
  `ac_exp_decay_lt_of_ae_deriv_le`.

## Formalization notes

None in this module (local Krasovskii existence holds for every locally bounded map without
requiring a separate measurability hypothesis because the Krasovskii regularization takes convex
closures over open balls).
-/

@[expose] public section

namespace Papers.arxiv_2506_07203

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped Matrix NNReal Topology Pointwise

/-! ## 1. Krasovskii Regularization Operator and Calculus -/

section KrasovskiiRegularization

section Basic

variable {E F : Type*} [PseudoMetricSpace E] [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]

/-- The Krasovskii regularization $\mathcal{K}[f](x) = \bigcap_{\nu > 0} \overline{\mathrm{co}}\,
f(B(x, \nu))$ of a map `f : E → F` at `x : E`. -/
def krasovskiiReg (f : E → F) (x : E) : Set F :=
  ⋂ ν ∈ Set.Ioi (0 : ℝ), closure (convexHull ℝ (f '' Metric.ball x ν))

/-- Definitional unfolding of `krasovskiiReg`. -/
theorem krasovskiiReg_def (f : E → F) (x : E) :
    krasovskiiReg f x = ⋂ ν ∈ Set.Ioi (0 : ℝ), closure (convexHull ℝ (f '' Metric.ball x ν)) :=
  rfl

/-- Membership characterization for `krasovskiiReg`. -/
@[simp, grind =]
theorem mem_krasovskiiReg_iff {f : E → F} {x : E} {w : F} :
    w ∈ krasovskiiReg f x ↔
      ∀ ν > (0 : ℝ), w ∈ closure (convexHull ℝ (f '' Metric.ball x ν)) := by
  simp [krasovskiiReg]

/-- The point value `f x` always belongs to `krasovskiiReg f x`. -/
theorem self_mem_krasovskiiReg (f : E → F) (x : E) : f x ∈ krasovskiiReg f x :=
  mem_krasovskiiReg_iff.mpr fun _ hν ↦
    subset_closure (subset_convexHull ℝ _ ⟨x, Metric.mem_ball_self hν, rfl⟩)

/-- Every Krasovskii regularization value `krasovskiiReg f x` is nonempty. -/
theorem nonempty_krasovskiiReg (f : E → F) (x : E) : (krasovskiiReg f x).Nonempty :=
  ⟨f x, self_mem_krasovskiiReg f x⟩

/-- Every Krasovskii regularization value `krasovskiiReg f x` is closed. -/
theorem isClosed_krasovskiiReg (f : E → F) (x : E) : IsClosed (krasovskiiReg f x) :=
  isClosed_biInter fun _ _ ↦ isClosed_closure

/-- Every Krasovskii regularization value `krasovskiiReg f x` is convex when addition and real
scalar multiplication on `F` are continuous. -/
theorem convex_krasovskiiReg [ContinuousAdd F] [ContinuousConstSMul ℝ F] (f : E → F) (x : E) :
    Convex ℝ (krasovskiiReg f x) := by
  intro u hu v hv a b ha hb hab
  rw [mem_krasovskiiReg_iff] at hu hv ⊢
  intro ν hν
  have hf_cont : Continuous (fun p : F × F ↦ a • p.1 + b • p.2) :=
    (continuous_fst.const_smul a).add (continuous_snd.const_smul b)
  exact map_mem_closure₂ (f := fun x' y' ↦ a • x' + b • y') hf_cont (hu ν hν) (hv ν hν)
    fun _ hx' _ hy' ↦ convex_convexHull ℝ _ hx' hy' ha hb hab

/-- Local congruence: if `f` and `g` agree on a neighborhood of `x`, then their Krasovskii
regularizations at `x` coincide. -/
theorem krasovskiiReg_congr_nhds {f g : E → F} {x : E} (hfg : f =ᶠ[𝓝 x] g) :
    krasovskiiReg f x = krasovskiiReg g x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hfg
  have hsub : ∀ {p q : E → F}, (∀ y ∈ Metric.ball x δ, p y = q y) →
      krasovskiiReg p x ⊆ krasovskiiReg q x := fun {p q} hpq w hw ↦ by
    rw [mem_krasovskiiReg_iff] at hw ⊢
    intro ν hν
    have hmin : 0 < min ν δ := lt_min hν hδ
    have himg : p '' Metric.ball x (min ν δ) ⊆ q '' Metric.ball x ν := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hpq y (Metric.ball_subset_ball (min_le_right ν δ) hy)]
      exact ⟨y, Metric.ball_subset_ball (min_le_left ν δ) hy, rfl⟩
    exact closure_mono (convexHull_mono himg) (hw (min ν δ) hmin)
  exact Subset.antisymm (hsub hball) (hsub fun y hy ↦ (hball y hy).symm)

/-- Closed-convex localization: if `C` is closed and convex and `f y ∈ C` on some open ball around
`x`, then `krasovskiiReg f x ⊆ C`. -/
theorem krasovskiiReg_subset_of_closed_convex {f : E → F} {x : E} {C : Set F}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hf : ∃ ν > 0, ∀ y ∈ Metric.ball x ν, f y ∈ C) :
    krasovskiiReg f x ⊆ C := by
  obtain ⟨ν, hν, hfC⟩ := hf
  intro w hw
  have himg : f '' Metric.ball x ν ⊆ C := by rintro _ ⟨y, hy, rfl⟩; exact hfC y hy
  exact closure_minimal (convexHull_min himg hC_conv) hC_closed (mem_krasovskiiReg_iff.mp hw ν hν)

/-- Product-projection invariance: the Krasovskii regularization of `(y₁, y₂) ↦ h₀ y₁` at
`p = (x₁, x₂)` equals `krasovskiiReg h₀ p.1`. -/
theorem krasovskiiReg_fst {E₂ : Type*} [PseudoMetricSpace E₂] (h₀ : E → F) (p : E × E₂) :
    krasovskiiReg (fun q : E × E₂ ↦ h₀ q.1) p = krasovskiiReg h₀ p.1 := by
  ext w
  simp only [mem_krasovskiiReg_iff]
  refine forall₂_congr fun ν hν ↦ ?_
  have himg : (fun q : E × E₂ ↦ h₀ q.1) '' Metric.ball p ν = h₀ '' Metric.ball p.1 ν := by
    ext u
    simp only [mem_image, Prod.exists, Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨fun ⟨a, _, ⟨ha, _⟩, hu⟩ ↦ ⟨a, ha, hu⟩,
      fun ⟨a, ha, hu⟩ ↦ ⟨a, p.2, ⟨ha, by simpa using hν⟩, hu⟩⟩
  rw [himg]

/-- Product-projection invariance in the second factor: the Krasovskii regularization of
`(y₁, y₂) ↦ h₀ y₂` at `p = (x₁, x₂)` equals `krasovskiiReg h₀ p.2`. -/
theorem krasovskiiReg_snd {E₁ : Type*} [PseudoMetricSpace E₁] (h₀ : E → F) (p : E₁ × E) :
    krasovskiiReg (fun q : E₁ × E ↦ h₀ q.2) p = krasovskiiReg h₀ p.2 := by
  ext w
  simp only [mem_krasovskiiReg_iff]
  refine forall₂_congr fun ν hν ↦ ?_
  have himg : (fun q : E₁ × E ↦ h₀ q.2) '' Metric.ball p ν = h₀ '' Metric.ball p.2 ν := by
    ext u
    simp only [mem_image, Prod.exists, Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨fun ⟨_, b, ⟨_, hb⟩, hu⟩ ↦ ⟨b, hb, hu⟩,
      fun ⟨b, hb, hu⟩ ↦ ⟨p.1, b, ⟨by simpa using hν, hb⟩, hu⟩⟩
  rw [himg]

end Basic

section BoundsAndContinuity

variable {E : Type*} [PseudoMetricSpace E]

/-- Norm bound for Krasovskii regularization: if `‖f y‖ ≤ M` on some open ball around `x`, then
`‖w‖ ≤ M` for every `w ∈ krasovskiiReg f x`. -/
theorem norm_le_of_mem_krasovskiiReg {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} {M : ℝ} (hf : ∃ ν > 0, ∀ y ∈ Metric.ball x ν, ‖f y‖ ≤ M)
    {w : F} (hw : w ∈ krasovskiiReg f x) : ‖w‖ ≤ M := by
  obtain ⟨ν, hν, hM⟩ := hf
  have hmem : w ∈ Metric.closedBall (0 : F) M :=
    krasovskiiReg_subset_of_closed_convex Metric.isClosed_closedBall (convex_closedBall 0 M)
      ⟨ν, hν, fun y hy ↦ by simpa [mem_closedBall_zero_iff] using hM y hy⟩ hw
  simpa [mem_closedBall_zero_iff] using hmem

/-- Coordinatewise interval box bound on `ι → ℝ`: if `f y i ∈ [a i, b i]` for all `y` and `i`, then
every `w ∈ krasovskiiReg f x` satisfies `w i ∈ [a i, b i]` for all `i`. -/
theorem krasovskiiReg_pi_subset_Icc {ι : Type*} {f : E → ι → ℝ} {a b : ι → ℝ}
    (hf : ∀ y : E, ∀ i : ι, f y i ∈ Set.Icc (a i) (b i)) (x : E) :
    ∀ w ∈ krasovskiiReg f x, ∀ i : ι, w i ∈ Set.Icc (a i) (b i) := by
  let C : Set (ι → ℝ) := {w | ∀ i : ι, w i ∈ Set.Icc (a i) (b i)}
  have hC_closed : IsClosed C := by
    have heq : C = ⋂ i : ι, (fun w : ι → ℝ ↦ w i) ⁻¹' Set.Icc (a i) (b i) := by
      ext w; simp [C]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_apply i)
  have hC_conv : Convex ℝ C := fun u hu v hv α β hα hβ hαβ i ↦
    convex_Icc (a i) (b i) (hu i) (hv i) hα hβ hαβ
  intro w hw i
  exact krasovskiiReg_subset_of_closed_convex hC_closed hC_conv
    ⟨1, zero_lt_one, fun y _ j ↦ hf y j⟩ hw i

/-- Coordinatewise interval box bound on `EuclideanSpace ℝ ι`. -/
theorem krasovskiiReg_euclidean_subset_Icc {ι : Type*}
    {f : E → EuclideanSpace ℝ ι} {a b : ι → ℝ}
    (hf : ∀ y : E, ∀ i : ι, f y i ∈ Set.Icc (a i) (b i)) (x : E) :
    ∀ w ∈ krasovskiiReg f x, ∀ i : ι, w i ∈ Set.Icc (a i) (b i) := by
  let C : Set (EuclideanSpace ℝ ι) := {w | ∀ i : ι, w i ∈ Set.Icc (a i) (b i)}
  have hC_closed : IsClosed C := by
    have heq : C = ⋂ i : ι, (fun w : EuclideanSpace ℝ ι ↦ w i) ⁻¹' Set.Icc (a i) (b i) := by
      ext w; simp [C]
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)
  have hC_conv : Convex ℝ C := fun u hu v hv α β hα hβ hαβ i ↦
    convex_Icc (a i) (b i) (hu i) (hv i) hα hβ hαβ
  intro w hw i
  exact krasovskiiReg_subset_of_closed_convex hC_closed hC_conv
    ⟨1, zero_lt_one, fun y _ j ↦ hf y j⟩ hw i

/-- Singleton collapse at continuity points: on a real normed space `F`, if `f : E → F` is
continuous at `x`, then `krasovskiiReg f x = {f x}`. -/
theorem krasovskiiReg_eq_singleton_of_continuousAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {x : E} (hf : ContinuousAt f x) :
    krasovskiiReg f x = {f x} := by
  refine Subset.antisymm (fun w hw ↦ mem_singleton_iff.mpr ?_)
    (singleton_subset_iff.mpr (self_mem_krasovskiiReg f x))
  rw [← dist_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
  rw [zero_add]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf ε hε
  have hmem : w ∈ Metric.closedBall (f x) ε :=
    krasovskiiReg_subset_of_closed_convex Metric.isClosed_closedBall (convex_closedBall (f x) ε)
      ⟨δ, hδ, fun y hy ↦ Metric.ball_subset_closedBall (hball (mem_ball.mp hy))⟩ hw
  exact mem_closedBall.mp hmem

/-- Helper: adding a perturbation `e` that is continuous at `x` with `e x = 0` is absorbed into
`krasovskiiReg`. -/
private lemma krasovskiiReg_subset_of_continuousAt_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {e q : E → F} {x : E} (he : ContinuousAt e x) (he0 : e x = 0) :
    krasovskiiReg (fun y ↦ e y + q y) x ⊆ krasovskiiReg q x := by
  intro w hw
  rw [mem_krasovskiiReg_iff] at hw ⊢
  intro ν hν
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, he_ball⟩ := Metric.continuousAt_iff.mp he (ε / 3) (by positivity)
  set δ : ℝ := min ν δ₀
  have hδ : 0 < δ := lt_min hν hδ₀
  obtain ⟨z, hz, hwz⟩ := Metric.mem_closure_iff.mp (hw δ hδ) (ε / 3) (by positivity)
  let C₁ : Set F := Metric.closedBall (0 : F) (ε / 3)
  let C₂ : Set F := convexHull ℝ (q '' Metric.ball x δ)
  have hconv : Convex ℝ (C₁ + C₂) := (convex_closedBall 0 (ε / 3)).add (convex_convexHull ℝ _)
  have himg : (fun y ↦ e y + q y) '' Metric.ball x δ ⊆ C₁ + C₂ := by
    rintro _ ⟨y, hy, rfl⟩
    have hyδ₀ : dist y x < δ₀ := (mem_ball.mp hy).trans_le (min_le_right ν δ₀)
    have hey : e y ∈ C₁ := by
      have hlt := he_ball hyδ₀
      rw [he0] at hlt
      exact Metric.ball_subset_closedBall hlt
    exact Set.add_mem_add hey (subset_convexHull ℝ _ ⟨y, hy, rfl⟩)
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Set.mem_add.mp (convexHull_min himg hconv hz)
  have hu₂_ν : u₂ ∈ convexHull ℝ (q '' Metric.ball x ν) :=
    convexHull_mono (image_mono (Metric.ball_subset_ball (min_le_left ν δ₀))) hu₂
  refine ⟨u₂, hu₂_ν, ?_⟩
  have hu₁_norm : ‖u₁‖ ≤ ε / 3 := by simpa [C₁, mem_closedBall_zero_iff] using hu₁
  have hzu₂ : dist (u₁ + u₂) u₂ = ‖u₁‖ := by simp [dist_eq_norm]
  calc dist w u₂ ≤ dist w (u₁ + u₂) + dist (u₁ + u₂) u₂ := dist_triangle w (u₁ + u₂) u₂
    _ = dist w (u₁ + u₂) + ‖u₁‖ := by rw [hzu₂]
    _ < ε / 3 + ε / 3 := add_lt_add_of_lt_of_le hwz hu₁_norm
    _ < ε := by linarith

/-- Helper: adding a continuous perturbation `e` vanishing at `x` leaves `krasovskiiReg` unchanged.
-/
private lemma krasovskiiReg_add_eq_of_continuousAt_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {e q : E → F} {x : E} (he : ContinuousAt e x) (he0 : e x = 0) :
    krasovskiiReg (fun y ↦ e y + q y) x = krasovskiiReg q x := by
  refine Subset.antisymm (krasovskiiReg_subset_of_continuousAt_zero he he0) ?_
  have hneg : ContinuousAt (fun y ↦ -e y) x := he.neg
  have hneg0 : (-e x) = 0 := by simp [he0]
  have hsub := krasovskiiReg_subset_of_continuousAt_zero (q := fun y ↦ e y + q y) hneg hneg0
  simpa only [neg_add_cancel_left] using hsub

/-- Continuous translation rule: if `p : E → F` is continuous at `x`, then
`krasovskiiReg (fun y ↦ p y + q y) x = (fun w ↦ p x + w) '' krasovskiiReg q x`. -/
theorem krasovskiiReg_add_of_continuousAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p q : E → F} {x : E} (hp : ContinuousAt p x) :
    krasovskiiReg (fun y ↦ p y + q y) x = (fun w ↦ p x + w) '' krasovskiiReg q x := by
  have he : ContinuousAt (fun y ↦ p y - p x) x := hp.sub continuousAt_const
  have he0 : p x - p x = 0 := sub_self (p x)
  have hrewrite : (fun y ↦ p y + q y) = fun y ↦ (p y - p x) + (p x + q y) := by
    ext y; abel
  rw [hrewrite, krasovskiiReg_add_eq_of_continuousAt_zero he he0]
  let T : F ≃ᵃ[ℝ] F := AffineEquiv.constVAdd ℝ F (p x)
  let Th : F ≃ₜ F := Homeomorph.addLeft (p x)
  have hcl : ∀ ν : ℝ, closure (convexHull ℝ ((fun y ↦ p x + q y) '' Metric.ball x ν)) =
      Th '' closure (convexHull ℝ (q '' Metric.ball x ν)) := fun ν ↦ by
    have himg : (fun y ↦ p x + q y) '' Metric.ball x ν = Th '' (q '' Metric.ball x ν) := by
      rw [← Set.image_comp]; rfl
    have hch : convexHull ℝ (Th '' (q '' Metric.ball x ν)) =
        Th '' convexHull ℝ (q '' Metric.ball x ν) :=
      ((T : F →ᵃ[ℝ] F).image_convexHull (q '' Metric.ball x ν)).symm
    rw [himg, hch, ← Th.image_closure]
  ext z
  simp only [mem_krasovskiiReg_iff, mem_image]
  constructor
  · intro hz
    refine ⟨z - p x, fun ν hν ↦ ?_, add_sub_cancel (p x) z⟩
    obtain ⟨w, hw, hTw⟩ := (hcl ν ▸ hz ν hν)
    have hw_eq : w = z - p x := by dsimp only [Th] at hTw; exact eq_sub_of_add_eq' hTw
    rwa [← hw_eq]
  · rintro ⟨w, hw, rfl⟩ ν hν
    rw [hcl ν]
    exact ⟨w, hw ν hν, rfl⟩

end BoundsAndContinuity

section AffineDecomposition

variable {E W F : Type*} [PseudoMetricSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous linear postcomposition inclusion `L '' krasovskiiReg h x ⊆ krasovskiiReg (L ∘ h) x`
on arbitrary real normed spaces. -/
theorem image_clm_subset_krasovskiiReg (L : W →L[ℝ] F) (h : E → W) (x : E) :
    L '' krasovskiiReg h x ⊆ krasovskiiReg (fun y ↦ L (h y)) x := by
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_krasovskiiReg_iff] at hv ⊢
  intro ν hν
  have h1 : L v ∈ closure (L '' convexHull ℝ (h '' Metric.ball x ν)) :=
    image_closure_subset_closure_image L.continuous ⟨v, hv ν hν, rfl⟩
  have h2 := L.toLinearMap.image_convexHull (h '' Metric.ball x ν)
  simp only [ContinuousLinearMap.coe_coe, Set.image_image] at h2
  rwa [← h2]

/-- Helper: if `G₁` is continuous at `x` and `h` is locally bounded near `x`, then
`y ↦ (G₁ y - G₁ x) (h y)` is continuous at `x` and vanishes at `x`. -/
private lemma continuousAt_sub_clm_apply_of_bounded {G₁ : E → W →L[ℝ] F} {h : E → W} {x : E}
    (hG₁ : ContinuousAt G₁ x)
    (hbdd : ∃ r > 0, ∃ M : ℝ, ∀ y ∈ Metric.ball x r, ‖h y‖ ≤ M) :
    ContinuousAt (fun y ↦ (G₁ y - G₁ x) (h y)) x := by
  obtain ⟨r, hr, M, hM⟩ := hbdd
  let M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by positivity
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hG_ball⟩ := Metric.continuousAt_iff.mp hG₁ (ε / (2 * M')) (by positivity)
  refine ⟨min r δ₁, lt_min hr hδ₁, fun {y} hy ↦ ?_⟩
  simp only [sub_self, zero_apply, dist_zero_right]
  have hy_r : y ∈ Metric.ball x r := mem_ball.mpr (hy.trans_le (min_le_left r δ₁))
  have hy_δ : dist y x < δ₁ := hy.trans_le (min_le_right r δ₁)
  have hG_lt : ‖G₁ y - G₁ x‖ < ε / (2 * M') := by simpa [dist_eq_norm] using hG_ball hy_δ
  have hh_le : ‖h y‖ ≤ M' := (hM y hy_r).trans ((le_max_left M 0).trans (by dsimp [M']; linarith))
  calc ‖(G₁ y - G₁ x) (h y)‖
      ≤ ‖G₁ y - G₁ x‖ * ‖h y‖ := (G₁ y - G₁ x).le_opNorm (h y)
    _ ≤ ‖G₁ y - G₁ x‖ * M' := mul_le_mul_of_nonneg_left hh_le (norm_nonneg _)
    _ < (ε / (2 * M')) * M' := mul_lt_mul_of_pos_right hG_lt hM'_pos
    _ = ε / 2 := by field_simp [hM'_pos.ne']
    _ < ε := half_lt_self hε

/-- Helper: reduce `krasovskiiReg (fun y ↦ g₀ y + G₁ y (h y)) x` to its frozen-coefficient
translation `(g₀ x + ·) '' krasovskiiReg (G₁ x ∘ h) x`. -/
private lemma krasovskiiReg_affine_eq_image {g₀ : E → F} {G₁ : E → W →L[ℝ] F} {h : E → W}
    {x : E} (hg₀ : ContinuousAt g₀ x) (hG₁ : ContinuousAt G₁ x)
    (hbdd : ∃ r > 0, ∃ M : ℝ, ∀ y ∈ Metric.ball x r, ‖h y‖ ≤ M) :
    krasovskiiReg (fun y ↦ g₀ y + G₁ y (h y)) x =
      (fun w ↦ g₀ x + w) '' krasovskiiReg (fun y ↦ G₁ x (h y)) x := by
  let e : E → F := fun y ↦ (g₀ y - g₀ x) + (G₁ y - G₁ x) (h y)
  have he_cont : ContinuousAt e x :=
    (hg₀.sub continuousAt_const).add (continuousAt_sub_clm_apply_of_bounded hG₁ hbdd)
  have hrewrite : (fun y ↦ g₀ y + G₁ y (h y)) = fun y ↦ e y + (g₀ x + G₁ x (h y)) := by
    ext y; simp [e]; abel
  rw [hrewrite, krasovskiiReg_add_eq_of_continuousAt_zero he_cont (by simp [e]),
    krasovskiiReg_add_of_continuousAt (p := fun _ ↦ g₀ x) continuousAt_const]

/-- Reverse inclusion for affine Krasovskii decomposition (holds without finite-dimensionality):
if `g₀` and `G₁` are continuous at `x` and `h` is bounded near `x`, then
`{z | ∃ v ∈ krasovskiiReg h x, z = g₀ x + G₁ x v} ⊆ krasovskiiReg (fun y ↦ g₀ y + G₁ y (h y)) x`.
-/
theorem affine_subset_krasovskiiReg {g₀ : E → F} {G₁ : E → W →L[ℝ] F} {h : E → W} {x : E}
    (hg₀ : ContinuousAt g₀ x) (hG₁ : ContinuousAt G₁ x)
    (hbdd : ∃ r > 0, ∃ M : ℝ, ∀ y ∈ Metric.ball x r, ‖h y‖ ≤ M) :
    {z : F | ∃ v ∈ krasovskiiReg h x, z = g₀ x + G₁ x v} ⊆
      krasovskiiReg (fun y ↦ g₀ y + G₁ y (h y)) x := by
  rw [krasovskiiReg_affine_eq_image hg₀ hG₁ hbdd]
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨G₁ x v, image_clm_subset_krasovskiiReg (G₁ x) h x ⟨v, hv, rfl⟩, rfl⟩

/-- Forward inclusion for affine Krasovskii decomposition on finite-dimensional `W`: if `g₀` and
`G₁` are continuous at `x` and `h : E → W` is bounded near `x`, then every element of
`krasovskiiReg (fun y ↦ g₀ y + G₁ y (h y)) x` has the form `g₀ x + G₁ x v` for some
`v ∈ krasovskiiReg h x`. -/
theorem krasovskiiReg_affine_subset [FiniteDimensional ℝ W]
    {g₀ : E → F} {G₁ : E → W →L[ℝ] F} {h : E → W} {x : E}
    (hg₀ : ContinuousAt g₀ x) (hG₁ : ContinuousAt G₁ x)
    (hbdd : ∃ r > 0, ∃ M : ℝ, ∀ y ∈ Metric.ball x r, ‖h y‖ ≤ M) :
    krasovskiiReg (fun y ↦ g₀ y + G₁ y (h y)) x ⊆
      {z : F | ∃ v ∈ krasovskiiReg h x, z = g₀ x + G₁ x v} := by
  rw [krasovskiiReg_affine_eq_image hg₀ hG₁ hbdd]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨r, hr, M, hM⟩ := hbdd
  let ν : ℕ → ℝ := fun k ↦ r / ((k : ℝ) + 2)
  have hν_pos : ∀ k, 0 < ν k := fun k ↦ div_pos hr (by positivity)
  have hν_lt_r : ∀ k, ν k < r := fun k ↦
    div_lt_self hr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let K : ℕ → Set W := fun k ↦ closure (convexHull ℝ (h '' Metric.ball x (ν k)))
  have hK_sub_ball : ∀ k, K k ⊆ Metric.closedBall (0 : W) M := fun k ↦ by
    refine closure_minimal (convexHull_min ?_ (convex_closedBall 0 M)) Metric.isClosed_closedBall
    rintro _ ⟨y, hy, rfl⟩
    simpa [mem_closedBall_zero_iff] using hM y (Metric.ball_subset_ball (hν_lt_r k).le hy)
  have hK_comp : ∀ k, IsCompact (K k) := fun k ↦
    (isCompact_closedBall (0 : W) M).of_isClosed_subset isClosed_closure (hK_sub_ball k)
  have hK_conv : ∀ k, Convex ℝ (K k) := fun k ↦ (convex_convexHull ℝ _).closure
  have hw_in_img : ∀ k, ∃ v ∈ K k, G₁ x v = w := fun k ↦ by
    have himg_closed : IsClosed ((G₁ x) '' K k) := ((hK_comp k).image (G₁ x).continuous).isClosed
    have himg_conv : Convex ℝ ((G₁ x) '' K k) := (hK_conv k).linear_image (G₁ x).toLinearMap
    exact krasovskiiReg_subset_of_closed_convex himg_closed himg_conv
      ⟨ν k, hν_pos k, fun y hy ↦ ⟨h y, subset_closure (subset_convexHull ℝ _ ⟨y, hy, rfl⟩), rfl⟩⟩ hw
  choose v hv_mem hv_eq using hw_in_img
  obtain ⟨v₀, _, φ, hφ, hv_lim⟩ :=
    (isCompact_closedBall (0 : W) M).tendsto_subseq fun k ↦ hK_sub_ball k (hv_mem k)
  have hν_lim : Tendsto (fun k ↦ ν (φ k)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
    simpa only [ν, div_eq_mul_inv, mul_zero] using hinv.const_mul r
  have hv₀_mem : v₀ ∈ krasovskiiReg h x := by
    rw [mem_krasovskiiReg_iff]
    intro η hη
    refine isClosed_closure.mem_of_tendsto hv_lim ?_
    filter_upwards [hν_lim.eventually (gt_mem_nhds hη)] with k hk
    exact closure_mono (convexHull_mono (image_mono (Metric.ball_subset_ball hk.le))) (hv_mem (φ k))
  have hv₀_eq : G₁ x v₀ = w := by
    have hlim1 : Tendsto (fun k ↦ G₁ x (v (φ k))) atTop (𝓝 (G₁ x v₀)) :=
      (G₁ x).continuous.continuousAt.tendsto.comp hv_lim
    have hlim2 : Tendsto (fun k ↦ G₁ x (v (φ k))) atTop (𝓝 w) := by
      simpa only [hv_eq] using tendsto_const_nhds
    exact tendsto_nhds_unique hlim1 hlim2
  exact ⟨v₀, hv₀_mem, by rw [hv₀_eq]⟩

/-- **Affine continuous-multiplier decomposition of Krasovskii regularization.**
On a finite-dimensional real normed space `W`, if `g₀ : E → F` and `G₁ : E → W →L[ℝ] F` are
continuous at `x` and `h : E → W` is bounded on some open ball around `x`, then
`krasovskiiReg (fun y ↦ g₀ y + G₁ y (h y)) x = {z | ∃ v ∈ krasovskiiReg h x, z = g₀ x + G₁ x v}`.
-/
theorem krasovskiiReg_affine_of_continuousAt_of_bounded [FiniteDimensional ℝ W]
    {g₀ : E → F} {G₁ : E → W →L[ℝ] F} {h : E → W} {x : E}
    (hg₀ : ContinuousAt g₀ x) (hG₁ : ContinuousAt G₁ x)
    (hbdd : ∃ r > 0, ∃ M : ℝ, ∀ y ∈ Metric.ball x r, ‖h y‖ ≤ M) :
    krasovskiiReg (fun y ↦ g₀ y + G₁ y (h y)) x =
      {z : F | ∃ v ∈ krasovskiiReg h x, z = g₀ x + G₁ x v} :=
  Subset.antisymm (krasovskiiReg_affine_subset hg₀ hG₁ hbdd)
    (affine_subset_krasovskiiReg hg₀ hG₁ hbdd)

end AffineDecomposition

section MarchaudRegularity

/-- Sequential closed-graph property for `krasovskiiReg` between arbitrary metric/normed spaces: if
`xs n → x`, `ws n → w`, and `ws n ∈ krasovskiiReg f (xs n)` for all `n`, then
`w ∈ krasovskiiReg f x`. -/
theorem mem_krasovskiiReg_of_tendsto {E F : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {xs : ℕ → E} {ws : ℕ → F}
    {x : E} {w : F} (hx : Tendsto xs atTop (𝓝 x)) (hw : Tendsto ws atTop (𝓝 w))
    (hmem : ∀ n, ws n ∈ krasovskiiReg f (xs n)) : w ∈ krasovskiiReg f x := by
  rw [mem_krasovskiiReg_iff]
  intro ν hν
  refine isClosed_closure.mem_of_tendsto hw ?_
  filter_upwards [hx.eventually (Metric.ball_mem_nhds x (half_pos hν))] with n hn
  have hball_sub : Metric.ball (xs n) (ν / 2) ⊆ Metric.ball x ν := fun z hz ↦ by
    have hn' : dist (xs n) x < ν / 2 := mem_ball.mp hn
    have hz' : dist z (xs n) < ν / 2 := mem_ball.mp hz
    exact mem_ball.mpr (by linarith [dist_triangle z (xs n) x])
  exact closure_mono (convexHull_mono (image_mono hball_sub))
    (mem_krasovskiiReg_iff.mp (hmem n) (ν / 2) (half_pos hν))

/-- Closed-graph property of `krasovskiiReg` between arbitrary real normed spaces: the set
`{(x, w) : E × F | w ∈ krasovskiiReg f x}` is closed in `E × F`. -/
theorem isClosed_graph_krasovskiiReg {E F : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) :
    IsClosed {p : E × F | p.2 ∈ krasovskiiReg f p.1} := by
  rw [← isSeqClosed_iff_isClosed]
  intro p q hp hlim
  exact mem_krasovskiiReg_of_tendsto (continuous_fst.continuousAt.tendsto.comp hlim)
    (continuous_snd.continuousAt.tendsto.comp hlim) hp

/-- Identification of `krasovskiiReg` for an endomorphism `f : E → E` with the canonical
set-valued regularization `ODE.krasovskiiRegularization (fun y ↦ {f y}) Set.univ`. -/
theorem krasovskiiReg_eq_krasovskiiRegularization {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → E) (x : E) :
    krasovskiiReg f x = ODE.krasovskiiRegularization (fun y ↦ {f y}) Set.univ x := by
  ext w
  simp only [mem_krasovskiiReg_iff, ODE.mem_krasovskiiRegularization_iff]
  refine forall₂_congr fun ν _ ↦ ?_
  have himg : (⋃ y ∈ Metric.ball x ν ∩ Set.univ, ({f y} : Set E)) = f '' Metric.ball x ν := by
    ext z
    simp [eq_comm]
  rw [himg]

/-- Every Krasovskii regularization `krasovskiiReg f : E → Set E` on a real normed space has a
closed graph. -/
theorem hasClosedGraphSetValued_krasovskiiReg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → E) : ODE.HasClosedGraphSetValued (krasovskiiReg f) :=
  isClosed_graph_krasovskiiReg f

/-- **Marchaud regularity of Krasovskii regularization.**
For any locally bounded map `f : E → E` on a real normed space `E`, `krasovskiiReg f` is a
Marchaud set-valued map (`ODE.IsMarchaudMap`). -/
theorem isMarchaudMap_krasovskiiReg_of_locallyBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E}
    (hf : ∀ x : E, ∃ r > 0, ∃ M : ℝ, ∀ y ∈ Metric.ball x r, ‖f y‖ ≤ M) :
    ODE.IsMarchaudMap (krasovskiiReg f) := by
  rw [ODE.isMarchaudMap_iff]
  refine ⟨nonempty_krasovskiiReg f, convex_krasovskiiReg f,
    hasClosedGraphSetValued_krasovskiiReg f, ?_⟩
  rw [ODE.isLocallyBoundedSetValued_iff]
  intro x
  obtain ⟨r, hr, M, hM⟩ := hf x
  refine ⟨Metric.ball x (r / 2), Metric.ball_mem_nhds x (half_pos hr), M, fun y hy v hv ↦ ?_⟩
  refine norm_le_of_mem_krasovskiiReg ⟨r / 2, half_pos hr, fun z hz ↦ hM z ?_⟩ hv
  have hy' : dist y x < r / 2 := mem_ball.mp hy
  have hz' : dist z y < r / 2 := mem_ball.mp hz
  exact mem_ball.mpr (by linarith [dist_triangle z y x])

end MarchaudRegularity

end KrasovskiiRegularization

/-! ## 2. Autonomous Krasovskii Solutions, AC Bridge, and Local Existence -/

section LocalKrasovskiiExistence

/-- Autonomous Krasovskii solution of $\dot{x}(t) = f(x(t))$ on `[t₀, t₀ + a]`: `a > 0`, `x` is
absolutely continuous on `[t₀, t₀ + a]`, and `deriv x t ∈ krasovskiiReg f (x t)` almost everywhere
on `[t₀, t₀ + a]`. -/
def IsKrasovskiiSolOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (t₀ a : ℝ) (x : ℝ → E) : Prop :=
  0 < a ∧ AbsolutelyContinuousOnInterval x t₀ (t₀ + a) ∧
    ∀ᵐ t ∂volume.restrict (Set.Icc t₀ (t₀ + a)), deriv x t ∈ krasovskiiReg f (x t)

/-- Definitional unfolding of `IsKrasovskiiSolOn`. -/
theorem isKrasovskiiSolOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (t₀ a : ℝ) (x : ℝ → E) :
    IsKrasovskiiSolOn f t₀ a x =
      (0 < a ∧ AbsolutelyContinuousOnInterval x t₀ (t₀ + a) ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc t₀ (t₀ + a)), deriv x t ∈ krasovskiiReg f (x t)) :=
  rfl

/-- Characterization of `IsKrasovskiiSolOn`. -/
@[simp, grind =]
theorem isKrasovskiiSolOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {t₀ a : ℝ} {x : ℝ → E} :
    IsKrasovskiiSolOn f t₀ a x ↔
      0 < a ∧ AbsolutelyContinuousOnInterval x t₀ (t₀ + a) ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc t₀ (t₀ + a)), deriv x t ∈ krasovskiiReg f (x t) :=
  Iff.rfl

/-- Helper: every Bochner-integral AC curve on `[a, b]` (`a ≤ b`) satisfies
`AbsolutelyContinuousOnInterval`. -/
private lemma isAbsolutelyContinuousOn_imp_acOnInterval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hx : ODE.IsAbsolutelyContinuousOn x a b) : AbsolutelyContinuousOnInterval x a b := by
  obtain ⟨v, hv, hrep⟩ := hx
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ x a) a b :=
    (LipschitzWith.const (x a)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hI : AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in a..t, v s) a b :=
    hv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  exact (hc.add hI).congr fun t ht ↦ (hrep t (uIcc_of_le hab ▸ ht)).symm

/-- **Finite-dimensional AC–Bochner equivalence.**
On a finite-dimensional real normed space `E`, `AbsolutelyContinuousOnInterval x a b` (`a ≤ b`) is
equivalent to the Bochner-integral characterization `ODE.IsAbsolutelyContinuousOn x a b`. -/
theorem absolutelyContinuousOnInterval_iff_isAbsolutelyContinuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {x : ℝ → E} {a b : ℝ} (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval x a b ↔ ODE.IsAbsolutelyContinuousOn x a b := by
  refine ⟨fun hx ↦ ⟨deriv x, hx.intervalIntegrable_deriv_of_finiteDimensional, fun t ht ↦ ?_⟩,
    isAbsolutelyContinuousOn_imp_acOnInterval hab⟩
  have hsub : Set.uIcc a t ⊆ Set.uIcc a b :=
    Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab])
  have hftc := (hx.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
  rw [hftc, add_sub_cancel]

/-- Helper: equivalence between `ODE.IsNonautDiffInclusionSolOn` and
`AbsolutelyContinuousOnInterval` with a.e. `deriv` membership on `[a, b]` (`a ≤ b`). -/
private lemma isNonautDiffInclusionSolOn_iff_ac_ae_deriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℝ → E → Set E} {a b : ℝ} (hab : a ≤ b) {z : ℝ → E} :
    ODE.IsNonautDiffInclusionSolOn F a b z ↔
      AbsolutelyContinuousOnInterval z a b ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc a b), deriv z t ∈ F t (z t) := by
  constructor
  · intro hz
    exact ⟨isAbsolutelyContinuousOn_imp_acOnInterval hab hz.isAbsolutelyContinuousOn,
      (hz.ae_hasDerivAt_mem hab).mono fun _ ht ↦ ht.2⟩
  · rintro ⟨hac, hae⟩
    refine ⟨deriv z, hac.intervalIntegrable_deriv_of_finiteDimensional, fun t ht ↦ ?_, hae⟩
    have hsub : Set.uIcc a t ⊆ Set.uIcc a b :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab])
    rw [(hac.mono hsub).integral_deriv_eq_sub_of_finiteDimensional, add_sub_cancel]

/-- **Local Krasovskii existence theorem.**
On a finite-dimensional real normed space `E`, if `f : E → E` is locally bounded, then for every
initial time `t₀ : ℝ` and initial state `x₀ : E`, there exist `a > 0` and `x : ℝ → E` such that
`x t₀ = x₀` and `IsKrasovskiiSolOn f t₀ a x`. -/
theorem exists_local_isKrasovskiiSolOn_of_locallyBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → E}
    (hf : ∀ x : E, ∃ r > 0, ∃ M : ℝ, ∀ y ∈ Metric.ball x r, ‖f y‖ ≤ M)
    (t₀ : ℝ) (x₀ : E) :
    ∃ a > 0, ∃ x : ℝ → E, x t₀ = x₀ ∧ IsKrasovskiiSolOn f t₀ a x := by
  classical
  obtain ⟨r₀, hr₀, M₀, hM₀⟩ := hf x₀
  set r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  let fCut : E → E := fun y ↦ if y ∈ Metric.ball x₀ r₀ then f y else 0
  have hfCut_bdd : ∀ y : E, ‖fCut y‖ ≤ M := fun y ↦ by
    dsimp only [fCut]
    split_ifs with hy
    · exact (hM₀ y hy).trans (le_max_left M₀ 0)
    · simp [hM_nonneg]
  have hK_marchaud : ODE.IsMarchaudMap (krasovskiiReg fCut) :=
    isMarchaudMap_krasovskiiReg_of_locallyBounded fun x ↦
      ⟨1, zero_lt_one, M, fun y _ ↦ hfCut_bdd y⟩
  have hK_bdd : ∀ z : E, ∀ w ∈ krasovskiiReg fCut z, ‖w‖ ≤ M := fun z w hw ↦
    norm_le_of_mem_krasovskiiReg ⟨1, zero_lt_one, fun y _ ↦ hfCut_bdd y⟩ hw
  set a : ℝ := r / (M + 1)
  have ha : 0 < a := div_pos hr (by positivity)
  obtain ⟨x, hx0, hsol_raw⟩ := ODE.exists_isNonautDiffInclusionSolOn_affine_marchaud
    (0 : E →L[ℝ] E) hK_marchaud hM_nonneg hK_bdd (lt_add_of_pos_right t₀ ha)
    (g := fun _ ↦ 0) aestronglyMeasurable_const le_rfl (Eventually.of_forall fun _ ↦ by simp) x₀
  have hsol_cut : ODE.IsNonautDiffInclusionSolOn
      (fun _ z ↦ krasovskiiReg fCut z) t₀ (t₀ + a) x := by
    refine hsol_raw.mono_field fun _ _ z ↦ ?_
    rintro _ ⟨w, hw, rfl⟩
    simpa using hw
  obtain ⟨v, hv, hrep, hae_cut⟩ := hsol_cut
  let Mnn : ℝ≥0 := ⟨M, hM_nonneg⟩
  have hlip : LipschitzOnWith Mnn x (Set.Icc t₀ (t₀ + a)) :=
    ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep
      (hae_cut.mono fun t ht ↦ hK_bdd (x t) (v t) ht)
  have hx_in_ball : ∀ t ∈ Set.Icc t₀ (t₀ + a), x t ∈ Metric.ball x₀ r := fun t ht ↦ by
    have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hlip) t ht t₀
      (left_mem_Icc.mpr (by linarith))
    rw [hx0, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hdist
    have hta : t - t₀ ≤ a := by linarith [ht.2]
    have hMa : M * a < r := by
      have hpos : 0 < M + 1 := by positivity
      calc M * (r / (M + 1)) < (M + 1) * (r / (M + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) ha
        _ = r := by field_simp [hpos.ne']
    exact mem_ball.mpr (hdist.trans_lt ((mul_le_mul_of_nonneg_left hta hM_nonneg).trans_lt hMa))
  have hsol_f : ODE.IsNonautDiffInclusionSolOn (fun _ z ↦ krasovskiiReg f z) t₀ (t₀ + a) x := by
    refine ⟨v, hv, hrep, ?_⟩
    filter_upwards [hae_cut, ae_restrict_mem measurableSet_Icc] with t ht htmem
    have hxt : x t ∈ Metric.ball x₀ r := hx_in_ball t htmem
    have hnhds : fCut =ᶠ[𝓝 (x t)] f := by
      have hr_sub : Metric.ball x₀ r ⊆ Metric.ball x₀ r₀ :=
        Metric.ball_subset_ball (by dsimp [r]; linarith)
      filter_upwards [isOpen_ball.mem_nhds (hr_sub hxt)] with y hy
      exact ite_eq_left hy
    rwa [krasovskiiReg_congr_nhds hnhds] at ht
  obtain ⟨hac, hae_f⟩ :=
    (isNonautDiffInclusionSolOn_iff_ac_ae_deriv (by linarith : t₀ ≤ t₀ + a)).mp hsol_f
  exact ⟨a, ha, x, hx0, ha, hac, hae_f⟩

end LocalKrasovskiiExistence

/-! ## 3. Non-Autonomous Krasovskii Solutions, Global Existence, and Classical $C^1$ Corollary -/

section GlobalExistence

section NonautKrasovskiiDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite-horizon Krasovskii solution of the non-autonomous system $\dot{z}(t) = F(t, z(t))$ on
`[t₀, T]`. -/
def IsNonautKrasovskiiSolOn (F : ℝ → E → E) (t₀ T : ℝ) (z : ℝ → E) : Prop :=
  t₀ ≤ T ∧ AbsolutelyContinuousOnInterval z t₀ T ∧
    ∀ᵐ t ∂volume.restrict (Set.Icc t₀ T), deriv z t ∈ krasovskiiReg (F t) (z t)

/-- Definitional unfolding of `IsNonautKrasovskiiSolOn`. -/
theorem isNonautKrasovskiiSolOn_def (F : ℝ → E → E) (t₀ T : ℝ) (z : ℝ → E) :
    IsNonautKrasovskiiSolOn F t₀ T z =
      (t₀ ≤ T ∧ AbsolutelyContinuousOnInterval z t₀ T ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc t₀ T), deriv z t ∈ krasovskiiReg (F t) (z t)) :=
  rfl

/-- Characterization of `IsNonautKrasovskiiSolOn`. -/
@[simp, grind =]
theorem isNonautKrasovskiiSolOn_iff {F : ℝ → E → E} {t₀ T : ℝ} {z : ℝ → E} :
    IsNonautKrasovskiiSolOn F t₀ T z ↔
      t₀ ≤ T ∧ AbsolutelyContinuousOnInterval z t₀ T ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc t₀ T), deriv z t ∈ krasovskiiReg (F t) (z t) :=
  Iff.rfl

/-- Global forward Krasovskii solution of $\dot{z}(t) = F(t, z(t))$ on `[t₀, ∞)`. -/
def IsNonautKrasovskiiSolFrom (F : ℝ → E → E) (t₀ : ℝ) (z : ℝ → E) : Prop :=
  ∀ T > t₀, IsNonautKrasovskiiSolOn F t₀ T z

/-- Definitional unfolding of `IsNonautKrasovskiiSolFrom`. -/
theorem isNonautKrasovskiiSolFrom_def (F : ℝ → E → E) (t₀ : ℝ) (z : ℝ → E) :
    IsNonautKrasovskiiSolFrom F t₀ z = (∀ T > t₀, IsNonautKrasovskiiSolOn F t₀ T z) :=
  rfl

/-- Characterization of `IsNonautKrasovskiiSolFrom`. -/
@[simp, grind =]
theorem isNonautKrasovskiiSolFrom_iff {F : ℝ → E → E} {t₀ : ℝ} {z : ℝ → E} :
    IsNonautKrasovskiiSolFrom F t₀ z ↔ ∀ T > t₀, IsNonautKrasovskiiSolOn F t₀ T z :=
  Iff.rfl

/-- Restricting a finite-horizon non-autonomous Krasovskii solution to a subinterval `[a, b]`. -/
theorem IsNonautKrasovskiiSolOn.mono {F : ℝ → E → E} {t₀ T a b : ℝ} {z : ℝ → E}
    (hz : IsNonautKrasovskiiSolOn F t₀ T z) (ha : t₀ ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    IsNonautKrasovskiiSolOn F a b z := by
  obtain ⟨ht₀T, hac, hae⟩ := hz
  have hsub : Set.Icc a b ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc ha hb
  refine ⟨hab, hac.mono (by rw [uIcc_of_le hab, uIcc_of_le ht₀T]; exact hsub),
    ae_restrict_of_ae_restrict_of_subset hsub hae⟩

/-- Every global non-autonomous Krasovskii solution from `t₀` solves the inclusion on `[t₀, T]`
for every `T ≥ t₀` (including `T = t₀`). -/
theorem IsNonautKrasovskiiSolFrom.solOn_of_le {F : ℝ → E → E} {t₀ T : ℝ} {z : ℝ → E}
    (hz : IsNonautKrasovskiiSolFrom F t₀ z) (hT : t₀ ≤ T) :
    IsNonautKrasovskiiSolOn F t₀ T z :=
  (hz (T + 1) (by linarith)).mono le_rfl hT (by linarith)

/-- Every global non-autonomous Krasovskii solution from `t₀` is continuous on `[t₀, ∞)`. -/
theorem IsNonautKrasovskiiSolFrom.continuousOn {F : ℝ → E → E} {t₀ : ℝ} {z : ℝ → E}
    (hz : IsNonautKrasovskiiSolFrom F t₀ z) : ContinuousOn z (Set.Ici t₀) := by
  intro t ht
  have hT : t₀ ≤ t + 1 := by linarith [mem_Ici.mp ht]
  have hcont : ContinuousOn z (Set.Icc t₀ (t + 1)) := by
    simpa only [uIcc_of_le hT] using (hz (t + 1) (by linarith [mem_Ici.mp ht])).2.1.continuousOn
  exact (hcont t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Set.Iio (t + 1), isOpen_Iio, by change t < t + 1; linarith, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩)

/-- Almost-everywhere `HasDerivAt` and Krasovskii membership for finite-horizon solutions on
finite-dimensional spaces. -/
theorem IsNonautKrasovskiiSolOn.ae_hasDerivAt_mem [FiniteDimensional ℝ E]
    {F : ℝ → E → E} {t₀ T : ℝ} {z : ℝ → E} (hz : IsNonautKrasovskiiSolOn F t₀ T z) :
    ∀ᵐ t ∂volume.restrict (Set.Icc t₀ T),
      HasDerivAt z (deriv z t) t ∧ deriv z t ∈ krasovskiiReg (F t) (z t) := by
  obtain ⟨ht₀T, hac, hae⟩ := hz
  have hsol : ODE.IsNonautDiffInclusionSolOn (fun t x ↦ krasovskiiReg (F t) x) t₀ T z :=
    (isNonautDiffInclusionSolOn_iff_ac_ae_deriv ht₀T).mpr ⟨hac, hae⟩
  exact hsol.ae_hasDerivAt_mem ht₀T

/-- Almost-everywhere `HasDerivAt` and Krasovskii membership for global solutions on
finite-dimensional spaces. -/
theorem IsNonautKrasovskiiSolFrom.ae_hasDerivAt_mem [FiniteDimensional ℝ E]
    {F : ℝ → E → E} {t₀ T : ℝ} {z : ℝ → E}
    (hz : IsNonautKrasovskiiSolFrom F t₀ z) (hT : t₀ ≤ T) :
    ∀ᵐ t ∂volume.restrict (Set.Icc t₀ T),
      HasDerivAt z (deriv z t) t ∧ deriv z t ∈ krasovskiiReg (F t) (z t) :=
  (hz.solOn_of_le hT).ae_hasDerivAt_mem

/-- Equivalence between `IsNonautKrasovskiiSolFrom` and `ODE.IsNonautDiffInclusionSolFrom` on
finite-dimensional spaces. -/
theorem isNonautKrasovskiiSolFrom_iff_diffInclusion [FiniteDimensional ℝ E]
    {F : ℝ → E → E} {t₀ : ℝ} {z : ℝ → E} :
    IsNonautKrasovskiiSolFrom F t₀ z ↔
      ODE.IsNonautDiffInclusionSolFrom (fun t x ↦ krasovskiiReg (F t) x) t₀ z := by
  constructor
  · intro hz
    exact ⟨hz.continuousOn, fun T hT ↦
      (isNonautDiffInclusionSolOn_iff_ac_ae_deriv hT.le).mpr ⟨(hz T hT).2.1, (hz T hT).2.2⟩⟩
  · rintro ⟨_, hsol⟩ T hT
    obtain ⟨hac, hae⟩ := (isNonautDiffInclusionSolOn_iff_ac_ae_deriv hT.le).mp (hsol T hT)
    exact ⟨hT.le, hac, hae⟩

end NonautKrasovskiiDefs

section MarchaudLinearGrowth

/-- Helper: unit-interval gluing from `[t₀ + k, t₀ + k + 1]` to a global forward differential
inclusion solution on `[t₀, ∞)`. -/
private lemma exists_isNonautDiffInclusionSolFrom_of_unit_step
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → Set E} {t₀ : ℝ} (z₀ : E)
    (hex_unit : ∀ (k : ℕ) (y : E), ∃ σ : ℝ → E,
      σ (t₀ + k) = y ∧ ODE.IsNonautDiffInclusionSolOn F (t₀ + k) (t₀ + (k + 1 : ℕ)) σ) :
    ∃ z : ℝ → E, z t₀ = z₀ ∧ ODE.IsNonautDiffInclusionSolFrom F t₀ z := by
  classical
  let step : ℕ → (E × (ℝ → E)) := Nat.rec (z₀, (hex_unit 0 z₀).choose) fun k p ↦
    let yNext := p.2 (t₀ + (k + 1 : ℕ))
    (yNext, (hex_unit (k + 1) yNext).choose)
  let σ (k : ℕ) : ℝ → E := (step k).2
  have hσ_sol (k : ℕ) : ODE.IsNonautDiffInclusionSolOn F (t₀ + k) (t₀ + (k + 1 : ℕ)) (σ k) := by
    cases k with
    | zero => exact (hex_unit 0 z₀).choose_spec.2
    | succ k => exact (hex_unit (k + 1) _).choose_spec.2
  have hσ_init_zero : σ 0 t₀ = z₀ := by
    change (hex_unit 0 z₀).choose t₀ = z₀
    simpa only [Nat.cast_zero, add_zero] using (hex_unit 0 z₀).choose_spec.1
  have hσ_match (k : ℕ) : σ (k + 1) (t₀ + (k + 1 : ℕ)) = σ k (t₀ + (k + 1 : ℕ)) :=
    (hex_unit (k + 1) ((step k).2 (t₀ + (k + 1 : ℕ)))).choose_spec.1
  let z : ℝ → E := fun t ↦ if t ≤ t₀ then z₀ else σ ⌊t - t₀⌋₊ t
  have hz_t₀ : z t₀ = z₀ := ite_eq_left le_rfl
  have hz_nat : ∀ k : ℕ, z (t₀ + (k + 1 : ℕ)) = σ (k + 1) (t₀ + (k + 1 : ℕ)) := fun k ↦ by
    have hgt : t₀ < t₀ + (k + 1 : ℕ) := by push_cast; linarith
    dsimp only [z]; rw [ite_eq_right (not_le_of_gt hgt), add_sub_cancel_left, Nat.floor_natCast]
  have hz_on_cell : ∀ (k : ℕ) {t : ℝ}, t ∈ Set.Icc (t₀ + k) (t₀ + (k + 1 : ℕ)) → z t = σ k t := by
    intro k t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt1
    · cases k with
      | zero => simp [z, hσ_init_zero]
      | succ k => exact hz_nat k
    · have hgt : t₀ < t := lt_of_le_of_lt (by linarith) hlt1
      rcases eq_or_lt_of_le ht.2 with rfl | hlt2
      · rw [hz_nat k, hσ_match k]
      · have hfl : ⌊t - t₀⌋₊ = k := (Nat.floor_eq_iff (sub_nonneg.mpr hgt.le)).mpr
          ⟨by linarith, by push_cast at hlt2; linarith⟩
        dsimp only [z]; rw [ite_eq_right (not_le_of_gt hgt), hfl]
  have hz_N : ∀ N : ℕ, 0 < N → ODE.IsNonautDiffInclusionSolOn F t₀ (t₀ + N) z := by
    intro N hN
    induction N with
    | zero => exact absurd hN (lt_irrefl 0)
    | succ N ih =>
      cases N with
      | zero =>
        obtain ⟨v, hv, hrep, hae⟩ := hσ_sol 0
        simp only [Nat.cast_zero, add_zero, zero_add, Nat.cast_one] at hv hrep hae ⊢
        refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
        · rw [hz_on_cell 0 (by simpa using ht), hz_t₀, ← hσ_init_zero]; exact hrep t ht
        · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
          rwa [hz_on_cell 0 (by simpa using htmem)]
      | succ N =>
        have hprev := ih (Nat.succ_pos N)
        have hnext : ODE.IsNonautDiffInclusionSolOn F (t₀ + (N + 1 : ℕ)) (t₀ + (N + 2 : ℕ)) z := by
          obtain ⟨v, hv, hrep, hae⟩ := hσ_sol (N + 1)
          refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
          · rw [hz_on_cell (N + 1) ht,
              hz_on_cell (N + 1) (left_mem_Icc.mpr (by push_cast; linarith))]
            exact hrep t ht
          · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
            rwa [hz_on_cell (N + 1) htmem]
        simpa only [ite_self] using hprev.concat (by linarith) (by push_cast; linarith) hnext rfl
  have hsol_all : ∀ T > t₀, ODE.IsNonautDiffInclusionSolOn F t₀ T z := fun T hT ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (T - t₀)
    have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hN; linarith
    exact (hz_N N hNpos).mono le_rfl hT.le (by linarith)
  have hcont : ContinuousOn z (Set.Ici t₀) := fun t ht ↦
    ((hsol_all (t + 1) (by linarith [mem_Ici.mp ht])).isAbsolutelyContinuousOn.continuousOn
      (by linarith [mem_Ici.mp ht]) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Set.Iio (t + 1), isOpen_Iio, by change t < t + 1; linarith,
          fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩)
  exact ⟨z, hz_t₀, hcont, hsol_all⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Finite-horizon existence for autonomous Marchaud inclusions with linear growth.**
Given `a < b`, a Marchaud map `H : E → Set E` on finite-dimensional `E` satisfying
`‖w‖ ≤ C₁ * ‖z‖ + C₂` (`0 ≤ C₁`, `0 ≤ C₂`), and `y₀ : E`, there exists `σ : ℝ → E` with
`σ a = y₀` solving $\dot{\sigma}(t) \in H(\sigma(t))$ on `[a, b]`. -/
theorem exists_diffInclusion_on_of_marchaud_linearGrowth {H : E → Set E}
    (hH : ODE.IsMarchaudMap H) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hgrowth : ∀ z : E, ∀ w ∈ H z, ‖w‖ ≤ C₁ * ‖z‖ + C₂)
    {a b : ℝ} (hab : a < b) (y₀ : E) :
    ∃ σ : ℝ → E, σ a = y₀ ∧ ODE.IsNonautDiffInclusionSolOn (fun _ x ↦ H x) a b σ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set Rmax : ℝ := (‖y₀‖ + C₂ * (b - a) + 1) * Real.exp (C₁ * (b - a))
  have hRmax_pos : 0 < Rmax := by positivity
  let clamp : E → E := fun y ↦ (Rmax / max Rmax ‖y‖) • y
  have hden_pos : ∀ y : E, 0 < max Rmax ‖y‖ := fun y ↦ lt_of_lt_of_le hRmax_pos (le_max_left _ _)
  have hclamp_cont : Continuous clamp :=
    (continuous_const.div (continuous_const.max continuous_norm)
      fun y ↦ (hden_pos y).ne').smul continuous_id
  have hclamp_eq : ∀ {y : E}, ‖y‖ ≤ Rmax → clamp y = y := fun {y} hy ↦ by
    dsimp only [clamp]
    rw [max_eq_left hy, div_self hRmax_pos.ne', one_smul]
  have hclamp_norm_le_Rmax : ∀ y : E, ‖clamp y‖ ≤ Rmax := fun y ↦ by
    dsimp only [clamp]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hRmax_pos.le (hden_pos y).le)]
    calc (Rmax / max Rmax ‖y‖) * ‖y‖
        ≤ (Rmax / max Rmax ‖y‖) * max Rmax ‖y‖ :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hRmax_pos.le (hden_pos y).le)
      _ = Rmax := div_mul_cancel₀ Rmax (hden_pos y).ne'
  have hclamp_norm_le_self : ∀ y : E, ‖clamp y‖ ≤ ‖y‖ := fun y ↦ by
    dsimp only [clamp]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hRmax_pos.le (hden_pos y).le)]
    have hdiv_le : Rmax / max Rmax ‖y‖ ≤ 1 :=
      (div_le_one (hden_pos y)).mpr (le_max_left Rmax ‖y‖)
    exact (mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg y)).trans_eq (one_mul ‖y‖)
  let Hc : E → Set E := fun y ↦ H (clamp y)
  have hHc_bdd : ∀ y : E, ∀ w ∈ Hc y, ‖w‖ ≤ C₁ * Rmax + C₂ := fun y w hw ↦ by
    linarith [hgrowth (clamp y) w hw, mul_le_mul_of_nonneg_left (hclamp_norm_le_Rmax y) hC₁]
  have hHc_marchaud : ODE.IsMarchaudMap Hc := by
    rw [ODE.isMarchaudMap_iff]
    refine ⟨fun y ↦ hH.nonempty (clamp y), fun y ↦ hH.convex (clamp y), ?_, ?_⟩
    · rw [ODE.hasClosedGraphSetValued_iff]
      exact hH.hasClosedGraph.preimage ((hclamp_cont.comp continuous_fst).prodMk continuous_snd)
    · rw [ODE.isLocallyBoundedSetValued_iff]
      exact fun _ ↦ ⟨univ, univ_mem, C₁ * Rmax + C₂, fun y _ w hw ↦ hHc_bdd y w hw⟩
  obtain ⟨σ, hσa, hsol_raw⟩ := ODE.exists_isNonautDiffInclusionSolOn_affine_marchaud
    (0 : E →L[ℝ] E) hHc_marchaud (by positivity : 0 ≤ C₁ * Rmax + C₂) hHc_bdd hab
    (g := fun _ ↦ 0) aestronglyMeasurable_const le_rfl (Eventually.of_forall fun _ ↦ by simp) y₀
  have hsol_c : ODE.IsNonautDiffInclusionSolOn (fun _ y ↦ Hc y) a b σ := by
    refine hsol_raw.mono_field fun _ _ y ↦ ?_
    rintro _ ⟨w, hw, rfl⟩
    simpa using hw
  obtain ⟨v, hv, hrep, hae⟩ := hsol_c
  have hσ_cont : ContinuousOn σ (Set.Icc a b) :=
    ODE.IsAbsolutelyContinuousOn.continuousOn hab.le ⟨v, hv, hrep⟩
  have hv_le : ∀ᵐ s ∂volume.restrict (Set.Icc a b), ‖v s‖ ≤ C₁ * ‖σ s‖ + C₂ := by
    filter_upwards [hae] with s hs
    linarith [hgrowth (clamp (σ s)) (v s) hs,
      mul_le_mul_of_nonneg_left (hclamp_norm_le_self (σ s)) hC₁]
  have hint_ineq : ∀ t ∈ Set.Icc a b,
      ‖σ t‖ ≤ (‖y₀‖ + C₂ * (b - a)) + ∫ s in a..t, C₁ * ‖σ s‖ := by
    intro t ht
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
    have hsub_u : Set.uIcc a t ⊆ Set.uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact hsub
    have hv_at : IntervalIntegrable (fun s ↦ ‖v s‖) volume a t := (hv.mono_set hsub_u).norm
    have hlin_cont : ContinuousOn (fun s ↦ C₁ * ‖σ s‖) (Set.Icc a t) :=
      continuousOn_const.mul (hσ_cont.norm.mono hsub)
    have hlin_int : IntervalIntegrable (fun s ↦ C₁ * ‖σ s‖) volume a t :=
      (uIcc_of_le ht.1 ▸ hlin_cont).intervalIntegrable
    have hrhs_int : IntervalIntegrable (fun s ↦ C₁ * ‖σ s‖ + C₂) volume a t :=
      hlin_int.add intervalIntegrable_const
    have hmono : ∫ s in a..t, ‖v s‖ ≤ ∫ s in a..t, (C₁ * ‖σ s‖ + C₂) :=
      intervalIntegral.integral_mono_ae_restrict ht.1 hv_at hrhs_int
        (ae_restrict_of_ae_restrict_of_subset hsub hv_le)
    rw [intervalIntegral.integral_add hlin_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hta : (t - a) * C₂ ≤ C₂ * (b - a) := by nlinarith [ht.1, ht.2]
    have hnorm_rep : ‖σ t‖ ≤ ‖y₀‖ + ∫ s in a..t, ‖v s‖ := by
      rw [hrep t ht, hσa]
      linarith [norm_add_le y₀ (∫ s in a..t, v s),
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := v) ht.1]
    linarith
  have hσ_le_Rmax : ∀ t ∈ Set.Icc a b, ‖σ t‖ ≤ Rmax := by
    intro t ht
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hσ_cont.norm
      (integrableOn_const (C := C₁) (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hC₁) hint_ineq t ht
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm _ C₁] at hgr
    have hexp_le : Real.exp (C₁ * (t - a)) ≤ Real.exp (C₁ * (b - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hC₁)
    have hbase_nn : 0 ≤ ‖y₀‖ + C₂ * (b - a) := by positivity
    calc ‖σ t‖ ≤ (‖y₀‖ + C₂ * (b - a)) * Real.exp (C₁ * (t - a)) := hgr
      _ ≤ (‖y₀‖ + C₂ * (b - a)) * Real.exp (C₁ * (b - a)) :=
          mul_le_mul_of_nonneg_left hexp_le hbase_nn
      _ ≤ Rmax := by dsimp only [Rmax]; nlinarith [Real.exp_pos (C₁ * (b - a))]
  refine ⟨σ, hσa, v, hv, hrep, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
  dsimp only [Hc] at ht
  rwa [hclamp_eq (hσ_le_Rmax t htmem)] at ht

/-- **Global existence for autonomous Marchaud inclusions with linear growth.**
Given a Marchaud map `H : E → Set E` on finite-dimensional `E` satisfying
`‖w‖ ≤ C₁ * ‖z‖ + C₂` (`0 ≤ C₁`, `0 ≤ C₂`), for every `t₀ : ℝ` and `z₀ : E`, there exists a
global forward solution `z : ℝ → E` with `z t₀ = z₀` of $\dot{z}(t) \in H(z(t))$ on `[t₀, ∞)`. -/
theorem exists_global_diffInclusion_of_marchaud_linearGrowth {H : E → Set E}
    (hH : ODE.IsMarchaudMap H) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hgrowth : ∀ z : E, ∀ w ∈ H z, ‖w‖ ≤ C₁ * ‖z‖ + C₂)
    (t₀ : ℝ) (z₀ : E) :
    ∃ z : ℝ → E, z t₀ = z₀ ∧ ODE.IsNonautDiffInclusionSolFrom (fun _ x ↦ H x) t₀ z :=
  exists_isNonautDiffInclusionSolFrom_of_unit_step z₀ fun k y ↦
    exists_diffInclusion_on_of_marchaud_linearGrowth hH hC₁ hC₂ hgrowth (by push_cast; linarith) y

end MarchaudLinearGrowth

section AffineNonautKrasovskiiExistence

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Helper: time-augmented set-valued vector field on `ℝ × E` for a clamped time map `tc`. -/
private def augSetValued (g₀ : ℝ × E → E) (G₁ : ℝ × E → W →L[ℝ] E) (h : E → W) (tc : ℝ → ℝ)
    (p : ℝ × E) : Set (ℝ × E) :=
  {q : ℝ × E | q.1 = 1 ∧ ∃ v ∈ krasovskiiReg h p.2, q.2 = g₀ (tc p.1, p.2) + G₁ (tc p.1, p.2) v}

/-- Helper: Marchaud regularity and linear growth of `augSetValued` on `ℝ × E`. -/
private lemma isMarchaudMap_aug_affine_bounded
    {g₀ : ℝ × E → E} (hg₀ : Continuous g₀)
    {G₁ : ℝ × E → W →L[ℝ] E} (hG₁ : Continuous G₁)
    {h : E → W} {Mh : ℝ} (hMh : ∀ z : E, ‖h z‖ ≤ Mh)
    {tc : ℝ → ℝ} (htc_cont : Continuous tc)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hlin : ∀ τ : ℝ, ∀ z : E, ‖g₀ (tc τ, z)‖ + ‖G₁ (tc τ, z)‖ * Mh ≤ C₁ * ‖z‖ + C₂) :
    ODE.IsMarchaudMap (augSetValued g₀ G₁ h tc) ∧
      ∀ p : ℝ × E, ∀ q ∈ augSetValued g₀ G₁ h tc p, ‖q‖ ≤ C₁ * ‖p‖ + (C₂ + 1) := by
  have hv_norm : ∀ z : E, ∀ v ∈ krasovskiiReg h z, ‖v‖ ≤ Mh := fun z v hv ↦
    norm_le_of_mem_krasovskiiReg ⟨1, zero_lt_one, fun y _ ↦ hMh y⟩ hv
  have hH_growth : ∀ p : ℝ × E, ∀ q ∈ augSetValued g₀ G₁ h tc p, ‖q‖ ≤ C₁ * ‖p‖ + (C₂ + 1) := by
    rintro ⟨τ, z⟩ ⟨q₁, q₂⟩ ⟨hq₁_eq, v, hv, hq₂_eq⟩
    dsimp only at hq₁_eq hq₂_eq
    subst hq₁_eq hq₂_eq
    have hq₂ : ‖g₀ (tc τ, z) + G₁ (tc τ, z) v‖ ≤ C₁ * ‖(τ, z)‖ + C₂ := by
      have h1 := norm_add_le (g₀ (tc τ, z)) (G₁ (tc τ, z) v)
      have h2 := (G₁ (tc τ, z)).le_opNorm v
      have h3 := mul_le_mul_of_nonneg_left (hv_norm z v hv) (norm_nonneg (G₁ (tc τ, z)))
      have h4 := hlin τ z
      have h5 := mul_le_mul_of_nonneg_left (norm_snd_le (τ, z)) hC₁
      linarith
    rw [Prod.norm_def, norm_one]
    exact max_le (by linarith [norm_nonneg (τ, z), mul_nonneg hC₁ (norm_nonneg (τ, z))])
      (by linarith)
  refine ⟨?_, hH_growth⟩
  rw [ODE.isMarchaudMap_iff]
  refine ⟨fun p ↦ ⟨(1, g₀ (tc p.1, p.2) + G₁ (tc p.1, p.2) (h p.2)), rfl,
    h p.2, self_mem_krasovskiiReg h p.2, rfl⟩, ?_, ?_, ?_⟩
  · rintro ⟨τ, z⟩ ⟨_, q₁⟩ ⟨hq₁_fst, v₁, hv₁, hq₁_snd⟩ ⟨_, q₂⟩ ⟨hq₂_fst, v₂, hv₂, hq₂_snd⟩
      α β hα hβ hαβ
    dsimp only at hq₁_fst hq₂_fst hq₁_snd hq₂_snd
    subst hq₁_fst hq₂_fst hq₁_snd hq₂_snd
    refine ⟨by change α * 1 + β * 1 = 1; linarith,
      α • v₁ + β • v₂, convex_krasovskiiReg h z hv₁ hv₂ hα hβ hαβ, ?_⟩
    change α • (g₀ (tc τ, z) + G₁ (tc τ, z) v₁) + β • (g₀ (tc τ, z) + G₁ (tc τ, z) v₂) =
      g₀ (tc τ, z) + G₁ (tc τ, z) (α • v₁ + β • v₂)
    calc α • (g₀ (tc τ, z) + G₁ (tc τ, z) v₁) + β • (g₀ (tc τ, z) + G₁ (tc τ, z) v₂)
        = (α + β) • g₀ (tc τ, z) + G₁ (tc τ, z) (α • v₁ + β • v₂) := by
          rw [add_smul, smul_add, smul_add, map_add, map_smul, map_smul]; abel
      _ = g₀ (tc τ, z) + G₁ (tc τ, z) (α • v₁ + β • v₂) := by rw [hαβ, one_smul]
  · rw [ODE.hasClosedGraphSetValued_iff, ← isSeqClosed_iff_isClosed]
    intro r s hr hlim
    have hp_lim : Tendsto (fun n ↦ (r n).1) atTop (𝓝 s.1) :=
      continuous_fst.continuousAt.tendsto.comp hlim
    have hq_lim : Tendsto (fun n ↦ (r n).2) atTop (𝓝 s.2) :=
      continuous_snd.continuousAt.tendsto.comp hlim
    have hq1_lim : Tendsto (fun n ↦ (r n).2.1) atTop (𝓝 s.2.1) :=
      continuous_fst.continuousAt.tendsto.comp hq_lim
    have hq1 : s.2.1 = 1 := tendsto_nhds_unique hq1_lim
      (by simpa only [show ∀ n, (r n).2.1 = 1 from fun n ↦ (hr n).1] using tendsto_const_nhds)
    choose v hv_mem hv_eq using fun n ↦ (hr n).2
    obtain ⟨v₀, _, φ, hφ, hv_lim⟩ := (isCompact_closedBall (0 : W) Mh).tendsto_subseq fun n ↦ by
      simpa [mem_closedBall_zero_iff] using hv_norm _ _ (hv_mem n)
    have hp2_sub : Tendsto (fun k ↦ (r (φ k)).1.2) atTop (𝓝 s.1.2) :=
      (continuous_snd.continuousAt.tendsto.comp hp_lim).comp hφ.tendsto_atTop
    have hv₀_mem : v₀ ∈ krasovskiiReg h s.1.2 :=
      mem_krasovskiiReg_of_tendsto hp2_sub hv_lim fun k ↦ hv_mem (φ k)
    let ptc : ℕ → ℝ × E := fun k ↦ (tc (r (φ k)).1.1, (r (φ k)).1.2)
    have hptc_lim : Tendsto ptc atTop (𝓝 (tc s.1.1, s.1.2)) :=
      ((htc_cont.continuousAt.tendsto.comp
        ((continuous_fst.continuousAt.tendsto.comp hp_lim).comp hφ.tendsto_atTop)).prodMk_nhds
        hp2_sub)
    have hg₀_lim : Tendsto (fun k ↦ g₀ (ptc k)) atTop (𝓝 (g₀ (tc s.1.1, s.1.2))) :=
      hg₀.continuousAt.tendsto.comp hptc_lim
    have hG₁_lim : Tendsto (fun k ↦ G₁ (ptc k)) atTop (𝓝 (G₁ (tc s.1.1, s.1.2))) :=
      hG₁.continuousAt.tendsto.comp hptc_lim
    let p₀ : ℝ × E := (tc s.1.1, s.1.2)
    have hdiff_lim : Tendsto (fun k ↦ (G₁ (ptc k) - G₁ p₀) (v (φ k))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k ↦ ((G₁ (ptc k) - G₁ p₀).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((hv_norm _ _ (hv_mem (φ k))).trans (le_max_left Mh 0))
          (norm_nonneg _)))
        (by simpa only [zero_mul] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hG₁_lim).mul_const (max Mh 0))
    have hLv_lim : Tendsto (fun k ↦ G₁ p₀ (v (φ k))) atTop (𝓝 (G₁ p₀ v₀)) :=
      (G₁ p₀).continuous.continuousAt.tendsto.comp hv_lim
    have hGv_lim : Tendsto (fun k ↦ G₁ (ptc k) (v (φ k))) atTop (𝓝 (G₁ p₀ v₀)) := by
      simpa only [zero_add, sub_apply, sub_add_cancel] using hdiff_lim.add hLv_lim
    have hq2_sub : Tendsto (fun k ↦ (r (φ k)).2.2) atTop (𝓝 s.2.2) :=
      (continuous_snd.continuousAt.tendsto.comp hq_lim).comp hφ.tendsto_atTop
    have hq2 : s.2.2 = g₀ (tc s.1.1, s.1.2) + G₁ (tc s.1.1, s.1.2) v₀ :=
      tendsto_nhds_unique hq2_sub
        (by simpa only [ptc, Function.comp_def, ← hv_eq] using hg₀_lim.add hGv_lim)
    exact ⟨hq1, v₀, hv₀_mem, hq2⟩
  · rw [ODE.isLocallyBoundedSetValued_iff]
    intro p
    refine ⟨Metric.ball p 1, Metric.ball_mem_nhds p zero_lt_one,
      C₁ * (‖p‖ + 1) + (C₂ + 1), fun p' hp' q hq ↦ ?_⟩
    have hp'_norm : ‖p'‖ ≤ ‖p‖ + 1 := by
      have h1 := mem_ball.mp hp'; rw [dist_eq_norm] at h1
      linarith [norm_sub_norm_le p' p]
    linarith [hH_growth p' q hq, mul_le_mul_of_nonneg_left hp'_norm hC₁]

/-- **Global non-autonomous Krasovskii existence for affine-bounded discontinuous systems.**
Suppose `g₀ : ℝ × E → E` and `G₁ : ℝ × E → W →L[ℝ] E` are continuous, `h : E → W` is globally
bounded (`‖h z‖ ≤ Mh`), and `‖g₀ (t, z)‖ + ‖G₁ (t, z)‖ * Mh` grows at most linearly in `‖z‖` on
each compact time interval `[t₀, T]`. Then for every `z₀ : E`, there exists `z : ℝ → E` with
`z t₀ = z₀` solving $\dot{z}(t) \in \mathcal{K}[x \mapsto g_0(t, x) + G_1(t, x)(h(x))](z(t))$
globally on `[t₀, ∞)`. -/
theorem exists_isNonautKrasovskiiSolFrom_affine_bounded [FiniteDimensional ℝ E]
    {g₀ : ℝ × E → E} (hg₀ : Continuous g₀)
    {G₁ : ℝ × E → W →L[ℝ] E} (hG₁ : Continuous G₁)
    {h : E → W} {Mh : ℝ} (hMh : ∀ z : E, ‖h z‖ ≤ Mh) {t₀ : ℝ}
    (hgrowth : ∀ T > t₀, ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc t₀ T, ∀ z : E, ‖g₀ (t, z)‖ + ‖G₁ (t, z)‖ * Mh ≤ C₁ * ‖z‖ + C₂)
    (z₀ : E) :
    ∃ z : ℝ → E, z t₀ = z₀ ∧
      IsNonautKrasovskiiSolFrom (fun t x ↦ g₀ (t, x) + G₁ (t, x) (h x)) t₀ z := by
  let F : ℝ → E → E := fun t x ↦ g₀ (t, x) + G₁ (t, x) (h x)
  suffices hex : ∃ z : ℝ → E, z t₀ = z₀ ∧
      ODE.IsNonautDiffInclusionSolFrom (fun t x ↦ krasovskiiReg (F t) x) t₀ z by
    obtain ⟨z, hz0, hsol⟩ := hex
    exact ⟨z, hz0, isNonautKrasovskiiSolFrom_iff_diffInclusion.mpr hsol⟩
  refine exists_isNonautDiffInclusionSolFrom_of_unit_step z₀ fun k y ↦ ?_
  set a : ℝ := t₀ + k
  set b : ℝ := t₀ + (k + 1 : ℕ)
  have hab : a < b := by dsimp [a, b]; push_cast; linarith
  have ht₀_b : t₀ < b := by dsimp [b]; push_cast; linarith
  obtain ⟨C₁, hC₁, C₂, hC₂, hlin⟩ := hgrowth b ht₀_b
  let tc : ℝ → ℝ := fun τ ↦ max a (min b τ)
  have htc_cont : Continuous tc := continuous_const.max (continuous_const.min continuous_id)
  have htc_mem : ∀ τ : ℝ, tc τ ∈ Set.Icc t₀ b := fun τ ↦
    ⟨(by dsimp [a]; linarith : t₀ ≤ a).trans (le_max_left a _),
      max_le hab.le (min_le_left b τ)⟩
  have htc_eq : ∀ {τ : ℝ}, τ ∈ Set.Icc a b → tc τ = τ := fun {τ} hτ ↦ by
    dsimp only [tc]; rw [min_eq_right hτ.2, max_eq_right hτ.1]
  obtain ⟨hH_marchaud, hH_growth⟩ := isMarchaudMap_aug_affine_bounded hg₀ hG₁ hMh htc_cont
    hC₁ hC₂ fun τ z ↦ hlin (tc τ) (htc_mem τ) z
  obtain ⟨γ_aug, hγa, w, hw, hrep, hae⟩ := exists_diffInclusion_on_of_marchaud_linearGrowth
    hH_marchaud hC₁ (by positivity : 0 ≤ C₂ + 1) hH_growth hab (a, y)
  let L₁ : ℝ × E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ E
  let L₂ : ℝ × E →L[ℝ] E := ContinuousLinearMap.snd ℝ ℝ E
  have hw₂ : IntervalIntegrable (fun s ↦ (w s).2) volume a b := by
    rw [intervalIntegrable_iff] at hw ⊢; exact L₂.integrable_comp hw
  have hτ_eq : ∀ t ∈ Set.Icc a b, (γ_aug t).1 = t := by
    intro t ht
    have hsub : Set.uIcc a t ⊆ Set.uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact Set.Icc_subset_Icc_right ht.2
    have h1 := congrArg L₁ (hrep t ht)
    rw [map_add, ← L₁.intervalIntegral_comp_comm (hw.mono_set hsub), hγa] at h1
    change (γ_aug t).1 = a + ∫ s in a..t, (w s).1 at h1
    have hcongr : ∫ s in a..t, (w s).1 = ∫ _s in a..t, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hsmem
      rw [uIoc_of_le ht.1] at hsmem
      exact (hs ⟨hsmem.1.le, hsmem.2.trans ht.2⟩).1
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
    linarith
  let σ : ℝ → E := fun t ↦ (γ_aug t).2
  have hσa : σ a = y := by simp [σ, hγa]
  have hσ_rep : ∀ t ∈ Set.Icc a b, σ t = σ a + ∫ s in a..t, (w s).2 := by
    intro t ht
    have hsub : Set.uIcc a t ⊆ Set.uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact Set.Icc_subset_Icc_right ht.2
    have h2 := congrArg L₂ (hrep t ht)
    rw [map_add, ← L₂.intervalIntegral_comp_comm (hw.mono_set hsub)] at h2
    exact h2
  refine ⟨σ, hσa, fun s ↦ (w s).2, hw₂, hσ_rep, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
  obtain ⟨_, v, hv, hwt⟩ := ht
  rw [hτ_eq t htmem, htc_eq htmem] at hwt
  have hg₀_at : ContinuousAt (fun x : E ↦ g₀ (t, x)) (σ t) :=
    (hg₀.comp (continuous_const.prodMk continuous_id)).continuousAt
  have hG₁_at : ContinuousAt (fun x : E ↦ G₁ (t, x)) (σ t) :=
    (hG₁.comp (continuous_const.prodMk continuous_id)).continuousAt
  have haff := krasovskiiReg_affine_of_continuousAt_of_bounded hg₀_at hG₁_at
    ⟨1, zero_lt_one, Mh, fun x _ ↦ hMh x⟩
  change (w t).2 ∈ krasovskiiReg (fun x ↦ g₀ (t, x) + G₁ (t, x) (h x)) (σ t)
  rw [haff]
  exact ⟨v, hv, hwt⟩

end AffineNonautKrasovskiiExistence

section ClassicalPeanoCorollary

/-- **Global classical $C^1$ existence theorem under linear growth.**
On a finite-dimensional real normed space `E`, if `f : ℝ → E → E` is jointly continuous
(`Continuous (Function.uncurry f)`) and grows at most linearly on compact forward time intervals,
then for every `t₀ : ℝ` and `z₀ : E`, there exists a globally continuous trajectory `z : ℝ → E`
with `z t₀ = z₀` such that `HasDerivAt z (f t (z t)) t` (and hence
`HasDerivWithinAt z (f t (z t)) (Set.Ici t₀) t`) holds at **every** `t ≥ t₀`. -/
theorem exists_global_classical_sol_of_continuous_linearGrowth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} (hf : Continuous (Function.uncurry f)) {t₀ : ℝ}
    (hgrowth : ∀ T > t₀, ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc t₀ T, ∀ z : E, ‖f t z‖ ≤ C₁ * ‖z‖ + C₂)
    (z₀ : E) :
    ∃ z : ℝ → E, z t₀ = z₀ ∧ Continuous z ∧
      (∀ t ≥ t₀, HasDerivAt z (f t (z t)) t) ∧
      (∀ t ≥ t₀, HasDerivWithinAt z (f t (z t)) (Set.Ici t₀) t) := by
  let g₀ : ℝ × E → E := fun p ↦ f (max t₀ p.1) p.2
  have hg₀ : Continuous g₀ := by
    have hmap : Continuous (fun p : ℝ × E ↦ (max t₀ p.1, p.2)) :=
      (continuous_const.max continuous_fst).prodMk continuous_snd
    exact hf.comp hmap
  obtain ⟨z_raw, hz_raw0, hsol_raw⟩ := exists_isNonautKrasovskiiSolFrom_affine_bounded
    (W := ℝ) hg₀ (G₁ := fun _ ↦ 0) continuous_const (h := fun _ ↦ 0) (Mh := 0)
    (fun _ ↦ by simp) (fun T hT ↦ by
      obtain ⟨C₁, hC₁, C₂, hC₂, hlin⟩ := hgrowth T hT
      refine ⟨C₁, hC₁, C₂, hC₂, fun t ht z ↦ ?_⟩
      simpa [g₀, max_eq_right ht.1] using hlin t ht z) z₀
  let z : ℝ → E := fun t ↦ if t ≤ t₀ then z₀ + (t - t₀) • f t₀ z₀ else z_raw t
  have hz_t₀ : z t₀ = z₀ := by simp [z]
  have hz_ge : ∀ t ≥ t₀, z t = z_raw t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [z, hz_raw0]
    · exact ite_eq_right (not_le_of_gt hlt)
  have hz_le : ∀ t ≤ t₀, z t = z₀ + (t - t₀) • f t₀ z₀ := fun t ht ↦ ite_eq_left ht
  have hz_cont : Continuous z := by
    refine continuousOn_univ.mp ?_
    have huniv : (Set.univ : Set ℝ) = Set.Iic t₀ ∪ Set.Ici t₀ :=
      (Iic_union_Ici).symm
    rw [huniv]
    have h1 : ContinuousOn (fun t ↦ z₀ + (t - t₀) • f t₀ z₀) (Set.Iic t₀) :=
      (continuous_const.add ((continuous_id.sub continuous_const).smul
        continuous_const)).continuousOn
    exact ContinuousOn.union_of_isClosed (h1.congr fun t ht ↦ hz_le t ht)
      (hsol_raw.continuousOn.congr fun t ht ↦ hz_ge t ht) isClosed_Iic isClosed_Ici
  have hfz_cont : Continuous (fun s ↦ f s (z s)) :=
    hf.comp (continuous_id.prodMk hz_cont)
  have hz_rep : ∀ {T : ℝ}, t₀ < T → ∀ u ∈ Set.Icc t₀ T,
      z u = z₀ + ∫ s in t₀..u, f s (z s) := by
    intro T hT u hu
    obtain ⟨_, hac, hae⟩ := hsol_raw T hT
    have hsub : Set.uIcc t₀ u ⊆ Set.uIcc t₀ T :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le])
    have hftc := (hac.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
    have hae_eq : ∀ᵐ s ∂volume.restrict (Set.Icc t₀ T), deriv z_raw s = f s (z s) := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hsmem
      have hft_cont : ContinuousAt (fun x ↦ g₀ (s, x)) (z_raw s) :=
        (hg₀.comp (continuous_const.prodMk continuous_id)).continuousAt
      have hreg : krasovskiiReg (fun x ↦ g₀ (s, x) + (0 : ℝ →L[ℝ] E) 0) (z_raw s) =
          {g₀ (s, z_raw s)} := by
        simpa using krasovskiiReg_eq_singleton_of_continuousAt hft_cont
      rw [hreg, mem_singleton_iff] at hs
      rw [hs, show g₀ (s, z_raw s) = f s (z s) by
        simp [g₀, max_eq_right hsmem.1, hz_ge s hsmem.1]]
    have hcongr : ∫ s in t₀..u, deriv z_raw s = ∫ s in t₀..u, f s (z s) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_eq] with s hs hsmem
      rw [uIoc_of_le hu.1] at hsmem
      exact hs ⟨hsmem.1.le, hsmem.2.trans hu.2⟩
    rw [hz_ge u hu.1, ← hz_raw0, ← sub_eq_iff_eq_add', ← hftc, hcongr]
  have hd_all : ∀ t ≥ t₀, HasDerivAt z (f t (z t)) t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · have hd_left : HasDerivWithinAt z (f t₀ (z t₀)) (Set.Iic t₀) t₀ := by
        have hlin : HasDerivAt (fun u : ℝ ↦ z₀ + (u - t₀) • f t₀ z₀) (f t₀ z₀) t₀ := by
          simpa using (((hasDerivAt_id t₀).sub_const t₀).smul_const (f t₀ z₀)).const_add z₀
        rw [hz_t₀]
        exact hlin.hasDerivWithinAt.congr (fun u hu ↦ hz_le u hu) (by simp [hz_t₀])
      have hd_right : HasDerivWithinAt z (f t₀ (z t₀)) (Set.Ici t₀) t₀ := by
        have hI : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, f s (z s)) (f t₀ (z t₀))
            (Set.Ici t₀) t₀ :=
          intervalIntegral.integral_hasDerivWithinAt_right (hfz_cont.intervalIntegrable t₀ t₀)
            (hfz_cont.stronglyMeasurableAtFilter volume (𝓝[>] t₀))
            hfz_cont.continuousAt.continuousWithinAt
        have hI' : HasDerivWithinAt (fun u ↦ z₀ + ∫ s in t₀..u, f s (z s))
            (f t₀ (z t₀)) (Set.Ici t₀) t₀ := by
          simpa using hI.const_add z₀
        have hev : z =ᶠ[𝓝[≥] t₀] fun u ↦ z₀ + ∫ s in t₀..u, f s (z s) := by
          filter_upwards [Icc_mem_nhdsGE (by linarith : t₀ < t₀ + 1)] with u hu
          exact hz_rep (by linarith : t₀ < t₀ + 1) u hu
        exact hI'.congr_of_eventuallyEq hev (by simp [hz_t₀])
      exact hasDerivWithinAt_univ.mp
        (Iic_union_Ici (a := t₀) ▸ hd_left.union hd_right)
    · have hI : HasDerivAt (fun u ↦ z₀ + ∫ s in t₀..u, f s (z s)) (f t (z t)) t := by
        simpa using (intervalIntegral.integral_hasDerivAt_right
          (hfz_cont.intervalIntegrable t₀ t)
          (hfz_cont.stronglyMeasurableAtFilter volume (𝓝 t))
          hfz_cont.continuousAt).const_add z₀
      have hev : z =ᶠ[𝓝 t] fun u ↦ z₀ + ∫ s in t₀..u, f s (z s) := by
        filter_upwards [Ioo_mem_nhds hlt (by linarith : t < t + 1)] with u hu
        exact hz_rep (by linarith : t₀ < t + 1) u (Ioo_subset_Icc_self hu)
      exact hI.congr_of_eventuallyEq hev
  exact ⟨z, hz_t₀, hz_cont, hd_all, fun t ht ↦ (hd_all t ht).hasDerivWithinAt⟩

end ClassicalPeanoCorollary

end GlobalExistence

/-! ## 4. Inhomogeneous AC Exponential Decay and Quadratic AC Chain Rules -/

section ACLyapunovComparison

/-- **Duhamel comparison along an absolutely continuous scalar function.**
If `W : ℝ → ℝ` is absolutely continuous on `[t₀, T]` (`t₀ ≤ T`) and
`deriv W s ≤ -μ * W s + g s` almost everywhere on `[t₀, T]` for an interval-integrable `g`, then
`W T ≤ Real.exp (-μ * (T - t₀)) * W t₀ + ∫ s in t₀..T, Real.exp (-μ * (T - s)) * g s`. -/
theorem ac_duhamel_of_ae_deriv_le {W g : ℝ → ℝ} {t₀ T μ : ℝ}
    (ht₀T : t₀ ≤ T) (hW : AbsolutelyContinuousOnInterval W t₀ T)
    (hg : IntervalIntegrable g volume t₀ T)
    (hderiv : ∀ᵐ s ∂volume.restrict (Set.Icc t₀ T), deriv W s ≤ -μ * W s + g s) :
    W T ≤ Real.exp (-μ * (T - t₀)) * W t₀ + ∫ s in t₀..T, Real.exp (-μ * (T - s)) * g s := by
  let e : ℝ → ℝ := fun s ↦ Real.exp (μ * (s - t₀))
  have he_cont : Continuous e :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have he_ac : AbsolutelyContinuousOnInterval e t₀ T :=
    (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).comp_of_contDiffAt
      (φ := e) fun _ _ ↦
        (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt
  have hΦ_ac : AbsolutelyContinuousOnInterval (fun s ↦ e s * W s) t₀ T := he_ac.mul hW
  have hdiff_W : ∀ᵐ s ∂volume.restrict (Set.Icc t₀ T), HasDerivAt W (deriv W s) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hW.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with s hs hsmem
    exact (hs (uIcc_of_le ht₀T ▸ hsmem)).hasDerivAt
  have hd_le : ∀ᵐ s ∂volume.restrict (Set.Icc t₀ T),
      deriv (fun u ↦ e u * W u) s ≤ e s * g s := by
    filter_upwards [hdiff_W, hderiv] with s hWs hle
    have hes : HasDerivAt e (μ * e s) s := by
      have h1 : HasDerivAt (fun u ↦ μ * (u - t₀)) μ s := by
        simpa using ((hasDerivAt_id s).sub_const t₀).const_mul μ
      simpa [e, mul_comm] using h1.exp
    have hprod : HasDerivAt (fun u ↦ e u * W u) (e s * (deriv W s + μ * W s)) s :=
      (hes.mul hWs).congr_deriv (by ring)
    rw [hprod.deriv]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
  have heg_int : IntervalIntegrable (fun s ↦ e s * g s) volume t₀ T :=
    hg.continuousOn_mul he_cont.continuousOn
  have hint_le : e T * W T - e t₀ * W t₀ ≤ ∫ s in t₀..T, e s * g s := by
    rw [← hΦ_ac.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_ae_restrict ht₀T hΦ_ac.intervalIntegrable_deriv
      heg_int hd_le
  have he0 : e t₀ = 1 := by simp [e]
  rw [he0, one_mul] at hint_le
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith : e T * W T ≤ W t₀ + ∫ s in t₀..T, e s * g s)
    (Real.exp_nonneg (-μ * (T - t₀)))
  have hlhs : Real.exp (-μ * (T - t₀)) * (e T * W T) = W T := by
    simp only [e, ← mul_assoc, ← Real.exp_add]
    rw [show -μ * (T - t₀) + μ * (T - t₀) = 0 by ring, Real.exp_zero, one_mul]
  rw [hlhs, mul_add, ← intervalIntegral.integral_const_mul] at hmul
  refine hmul.trans_eq (congrArg (Real.exp (-μ * (T - t₀)) * W t₀ + ·) ?_)
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [e, ← mul_assoc, ← Real.exp_add]
  congr 1; congr 1; ring

/-- **Inhomogeneous AC exponential decay with constant forcing.**
If `W : ℝ → ℝ` is absolutely continuous on `[t₀, T]` (`t₀ ≤ T`), `0 < μ`, and
`deriv W s ≤ -μ * W s + B` almost everywhere on `[t₀, T]`, then
`W T ≤ Real.exp (-μ * (T - t₀)) * W t₀ + (B / μ) * (1 - Real.exp (-μ * (T - t₀)))`. -/
theorem ac_exp_decay_add_const_of_ae_deriv_le {W : ℝ → ℝ} {t₀ T μ B : ℝ}
    (ht₀T : t₀ ≤ T) (hμ : 0 < μ) (hW : AbsolutelyContinuousOnInterval W t₀ T)
    (hderiv : ∀ᵐ s ∂volume.restrict (Set.Icc t₀ T), deriv W s ≤ -μ * W s + B) :
    W T ≤ Real.exp (-μ * (T - t₀)) * W t₀ + (B / μ) * (1 - Real.exp (-μ * (T - t₀))) := by
  let f : ℝ → ℝ := fun s ↦ W s - B / μ
  have hf_ac : ODE.IsAbsolutelyContinuousOn f t₀ T :=
    (absolutelyContinuousOnInterval_iff_isAbsolutelyContinuousOn ht₀T).mp
      (hW.sub (LipschitzWith.const (B / μ)).lipschitzOnWith.absolutelyContinuousOnInterval)
  have hf_deriv : ∀ᵐ s ∂volume.restrict (Set.Icc t₀ T), deriv f s ≤ -μ * f s := by
    filter_upwards [hderiv] with s hs
    have hd : deriv f s = deriv W s := deriv_sub_const (B / μ)
    have halg : -μ * (W s - B / μ) = -μ * W s + B := by field_simp [hμ.ne']; ring
    dsimp only [f] at hd ⊢
    linarith
  have hdec := ODE.le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le ht₀T hf_ac hf_deriv
  dsimp only [f] at hdec
  linarith

/-- Nonnegative-forcing corollary of `ac_exp_decay_add_const_of_ae_deriv_le`: when `0 ≤ B`,
`W T ≤ Real.exp (-μ * (T - t₀)) * W t₀ + B / μ`. -/
theorem ac_exp_decay_le_of_ae_deriv_le {W : ℝ → ℝ} {t₀ T μ B : ℝ}
    (ht₀T : t₀ ≤ T) (hμ : 0 < μ) (hB : 0 ≤ B)
    (hW : AbsolutelyContinuousOnInterval W t₀ T)
    (hderiv : ∀ᵐ s ∂volume.restrict (Set.Icc t₀ T), deriv W s ≤ -μ * W s + B) :
    W T ≤ Real.exp (-μ * (T - t₀)) * W t₀ + B / μ := by
  have h1 := ac_exp_decay_add_const_of_ae_deriv_le ht₀T hμ hW hderiv
  have h2 : 0 ≤ (B / μ) * Real.exp (-μ * (T - t₀)) :=
    mul_nonneg (div_nonneg hB hμ.le) (Real.exp_nonneg _)
  linarith

/-- Positive-forcing strict asymptotic error bound: when `0 < B`,
`W T < Real.exp (-μ * (T - t₀)) * W t₀ + B / μ`. -/
theorem ac_exp_decay_lt_of_ae_deriv_le {W : ℝ → ℝ} {t₀ T μ B : ℝ}
    (ht₀T : t₀ ≤ T) (hμ : 0 < μ) (hB : 0 < B)
    (hW : AbsolutelyContinuousOnInterval W t₀ T)
    (hderiv : ∀ᵐ s ∂volume.restrict (Set.Icc t₀ T), deriv W s ≤ -μ * W s + B) :
    W T < Real.exp (-μ * (T - t₀)) * W t₀ + B / μ := by
  have h1 := ac_exp_decay_add_const_of_ae_deriv_le ht₀T hμ hW hderiv
  have h2 : 0 < (B / μ) * Real.exp (-μ * (T - t₀)) :=
    mul_pos (div_pos hB hμ) (Real.exp_pos _)
  linarith

/-- **Pointwise symmetric quadratic form chain rule** on `ι → ℝ`. -/
theorem hasDerivAt_quadForm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {z : ℝ → ι → ℝ} {v : ι → ℝ} {t : ℝ} (hz : HasDerivAt z v t) :
    HasDerivAt (fun s ↦ z s ⬝ᵥ (M *ᵥ z s)) (2 * (z t ⬝ᵥ (M *ᵥ v))) t := by
  have hdi : ∀ i : ι, HasDerivAt (fun s ↦ z s i) (v i) t := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hz
  have hsum := HasDerivAt.sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.sum (u := Finset.univ) fun j _ ↦ ((hdi i).mul (hdi j)).const_mul (M i j)
  have hval : (∑ i : ι, ∑ j : ι, M i j * (v i * z t j + z t i * v j)) =
      2 * (z t ⬝ᵥ (M *ᵥ v)) := by
    have hsplit : (∑ i : ι, ∑ j : ι, M i j * (v i * z t j + z t i * v j)) =
        (∑ i : ι, ∑ j : ι, M i j * (v i * z t j)) +
          ∑ i : ι, ∑ j : ι, M i j * (z t i * v j) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hfirst : (∑ i : ι, ∑ j : ι, M i j * (v i * z t j)) =
        ∑ j : ι, ∑ i : ι, M j i * (z t j * v i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : M j i = M i j := congrFun (congrFun hM i) j
      rw [hij]; ring
    have hrhs : z t ⬝ᵥ (M *ᵥ v) = ∑ i : ι, ∑ j : ι, M i j * (z t i * v j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hfirst, ← hrhs, two_mul]
  refine (hsum.congr_deriv hval).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  simp only [Finset.sum_apply, Pi.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Symmetric quadratic form AC regularity and almost-everywhere derivative.**
Along any `AbsolutelyContinuousOnInterval` curve `z : ℝ → (ι → ℝ)` (`t₀ ≤ T`) and symmetric
matrix `M : Matrix ι ι ℝ`, `s ↦ z s ⬝ᵥ (M *ᵥ z s)` is absolutely continuous on `[t₀, T]` and its
derivative equals `2 * (z t ⬝ᵥ (M *ᵥ deriv z t))` almost everywhere on `[t₀, T]`. -/
theorem ac_quadForm_and_ae_deriv {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {z : ℝ → ι → ℝ} {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (hz : AbsolutelyContinuousOnInterval z t₀ T) :
    AbsolutelyContinuousOnInterval (fun t ↦ z t ⬝ᵥ (M *ᵥ z t)) t₀ T ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc t₀ T),
        deriv (fun s ↦ z s ⬝ᵥ (M *ᵥ z s)) t = 2 * (z t ⬝ᵥ (M *ᵥ deriv z t)) := by
  let φ : (ι → ℝ) → ℝ := fun v ↦ ∑ i : ι, ∑ j : ι, M i j * (v i * v j)
  have hφ_cd : ContDiff ℝ 1 φ :=
    ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      contDiff_const.mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).contDiff.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).contDiff)
  have hfun : (φ ∘ z) = fun t ↦ z t ⬝ᵥ (M *ᵥ z t) := by
    ext t
    simp only [Function.comp_apply, φ, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ z t ⬝ᵥ (M *ᵥ z t)) t₀ T :=
    hfun ▸ hz.comp_of_contDiffAt fun _ _ ↦ hφ_cd.contDiffAt
  refine ⟨hac, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hz.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht htmem
  exact (hasDerivAt_quadForm hM (ht (uIcc_of_le ht₀T ▸ htmem)).hasDerivAt).deriv

/-- **Half-squared dot-product AC regularity and almost-everywhere derivative** on `ι → ℝ`. -/
theorem ac_dotProduct_self_and_ae_deriv {ι : Type*} [Fintype ι]
    {z : ℝ → ι → ℝ} {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (hz : AbsolutelyContinuousOnInterval z t₀ T) :
    AbsolutelyContinuousOnInterval (fun t ↦ (1 / 2 : ℝ) * (z t ⬝ᵥ z t)) t₀ T ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc t₀ T),
        deriv (fun s ↦ (1 / 2 : ℝ) * (z s ⬝ᵥ z s)) t = z t ⬝ᵥ deriv z t := by
  classical
  obtain ⟨hac1, hae1⟩ := ac_quadForm_and_ae_deriv (M := (1 : Matrix ι ι ℝ))
    Matrix.isSymm_one ht₀T hz
  simp only [Matrix.one_mulVec] at hac1 hae1
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ (1 / 2 : ℝ) * (z t ⬝ᵥ z t)) t₀ T :=
    ((LipschitzWith.const (1 / 2 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval).mul hac1
  refine ⟨hac, ?_⟩
  filter_upwards [hae1] with t ht
  rw [deriv_const_mul_field (1 / 2 : ℝ), ht]
  ring

end ACLyapunovComparison

end Papers.arxiv_2506_07203
