/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ilnura Usmanova and Kfir Yehuda Levy, "Safe Primal-Dual Optimization with a Single Smooth
Constraint", arXiv:2505.09349v1, https://arxiv.org/abs/2505.09349. Original paper copyright
(c) 2025 Ilnura Usmanova and Kfir Yehuda Levy, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Optimization.FirstOrder.Smoothness

import PaperLib.Optimization.Convex.WeightedInverse
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for Safe Primal-Dual Optimization with a Single Smooth Constraint

Core problem formulation, Lagrangian, dual function, regularity predicates (`HasLipschitzOn`,
`HasSlaterPoint`, `HasExtendedMFCQ`), optimality criteria (`IsApproxFeasibleSol`, `IsApproxKKT`),
Hilbert-space existence and uniqueness of minimizers for strongly convex potentials on closed convex
domains (without finite-dimensionality restrictions), and the canonical primal minimizer branch
`primalOpt`.

## Main declarations

* `Papers.arxiv_2505_09349.feasibleSet`, `Papers.arxiv_2505_09349.lagrangian`,
  `Papers.arxiv_2505_09349.dualFun`: feasible region `{x | g x ≤ 0}`, scalar-multiplier
  Lagrangian `f x + lam * g x`, and dual function `⨅ x, lagrangian f g x lam`, with bridges to
  `TauCeti.ineqFeasibleSet` and `TauCeti.ineqLagrangian`.
* `Papers.arxiv_2505_09349.HasLipschitzOn`, `Papers.arxiv_2505_09349.HasSlaterPoint`,
  `Papers.arxiv_2505_09349.HasExtendedMFCQ`: Lipschitz constraint continuity on a subset,
  quantitative Slater strict feasibility, and the extended Mangasarian–Fromovitz regularity
  condition near the constraint boundary.
* `Papers.arxiv_2505_09349.IsApproxFeasibleSol`, `Papers.arxiv_2505_09349.IsApproxKKT`:
  approximate primal feasibility-suboptimality and `(ε_p, ε_c)`-approximate KKT stationarity.
* `Papers.arxiv_2505_09349.existsUnique_isMinOn_of_strongConvexOn_of_closed_convex`,
  `Papers.arxiv_2505_09349.existsUnique_isMinOn_univ_of_strongConvexOn`: existence and
  uniqueness of global minimizers for continuous strongly convex functions on closed convex sets
  and on the whole Hilbert space.
* `Papers.arxiv_2505_09349.primalOpt`: canonical primal Lagrangian minimizer `x_λ` and its
  minimality and dual-attainment API.

## Source correspondence

From `Ilnura Usmanova and Kfir Yehuda Levy, Safe Primal-Dual Optimization with a Single Smooth`
`Constraint, arXiv:2505.09349v1`:

* Section 2, Problem ($\mathcal{P}$):
  `Papers.arxiv_2505_09349.feasibleSet`, `Papers.arxiv_2505_09349.lagrangian`.
* Assumption 1: `TauCeti.HasLipschitzGrad`,
  `Papers.arxiv_2505_09349.HasLipschitzOn`.
* Assumption 2, Assumption 3: `Papers.arxiv_2505_09349.HasSlaterPoint`.
* Optimality criteria (equations `KKT.1`–`KKT.3`):
  `Papers.arxiv_2505_09349.IsApproxFeasibleSol`, `Papers.arxiv_2505_09349.IsApproxKKT`.
* Section 3 (Preliminaries — Duality): `Papers.arxiv_2505_09349.dualFun`,
  `Papers.arxiv_2505_09349.primalOpt`.
* Assumption 16: `Papers.arxiv_2505_09349.HasExtendedMFCQ`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2505_09349

/-! ### Feasible set, Lagrangian, and dual function -/

section ProblemDefs

variable {E : Type*}

/-- The inequality-constrained feasible set `{x : E | g x ≤ 0}` for a single constraint `g`. -/
@[expose]
def feasibleSet (g : E → ℝ) : Set E := {x : E | g x ≤ 0}

/-- Definitional formula for `Papers.arxiv_2505_09349.feasibleSet`. -/
theorem feasibleSet_def (g : E → ℝ) : feasibleSet g = {x : E | g x ≤ 0} := rfl

/-- Membership characterization for `Papers.arxiv_2505_09349.feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {g : E → ℝ} {x : E} : x ∈ feasibleSet g ↔ g x ≤ 0 := Iff.rfl

/-- Bridge to `TauCeti.ineqFeasibleSet` with singleton constraint index `Unit`. -/
theorem feasibleSet_eq_ineqFeasibleSet (g : E → ℝ) :
    feasibleSet g = TauCeti.ineqFeasibleSet univ (fun _ : Unit ↦ g) := by
  ext x
  simp [feasibleSet_def]

/-- The single-constraint Lagrangian `L(x, λ) = f x + λ * g x`. -/
@[expose]
def lagrangian (f g : E → ℝ) (x : E) (lam : ℝ) : ℝ := f x + lam * g x

/-- Definitional formula for `Papers.arxiv_2505_09349.lagrangian`. -/
theorem lagrangian_def (f g : E → ℝ) (x : E) (lam : ℝ) :
    lagrangian f g x lam = f x + lam * g x := rfl

/-- Evaluation simplification for `Papers.arxiv_2505_09349.lagrangian`. -/
@[simp, grind =]
theorem lagrangian_apply (f g : E → ℝ) (x : E) (lam : ℝ) :
    lagrangian f g x lam = f x + lam * g x := rfl

/-- Bridge to `TauCeti.ineqLagrangian` with singleton constraint index `Unit`. -/
theorem lagrangian_eq_ineqLagrangian (f g : E → ℝ) (x : E) (lam : ℝ) :
    lagrangian f g x lam = TauCeti.ineqLagrangian f (fun _ : Unit ↦ g) x (fun _ ↦ lam) := by
  simp [TauCeti.ineqLagrangian_def]

/-- At `lam = 0`, the Lagrangian reduces to the objective `f x`. -/
theorem lagrangian_zero (f g : E → ℝ) (x : E) : lagrangian f g x 0 = f x := by
  simp

/-- The Lagrange dual function `d(λ) = inf_{x ∈ E} L(x, λ)`. -/
@[expose]
def dualFun (f g : E → ℝ) (lam : ℝ) : ℝ := ⨅ x : E, lagrangian f g x lam

/-- Definitional formula for `Papers.arxiv_2505_09349.dualFun`. -/
theorem dualFun_def (f g : E → ℝ) (lam : ℝ) :
    dualFun f g lam = ⨅ x : E, lagrangian f g x lam := rfl

/-- If `lagrangian f g · lam` is bounded below, every `x` bounds `dualFun f g lam` from above. -/
theorem dualFun_le {f g : E → ℝ} {lam : ℝ}
    (hbdd : BddBelow (range fun x : E ↦ lagrangian f g x lam)) (x : E) :
    dualFun f g lam ≤ lagrangian f g x lam :=
  ciInf_le hbdd x

/-- Whenever `xStar` globally minimizes `lagrangian f g · lam`, `dualFun f g lam` equals
`lagrangian f g xStar lam`. -/
theorem dualFun_eq_of_isMinOn {f g : E → ℝ} {lam : ℝ} {xStar : E}
    (hmin : IsMinOn (fun x ↦ lagrangian f g x lam) univ xStar) :
    dualFun f g lam = lagrangian f g xStar lam :=
  TauCeti.iInf_eq_of_isMinOn hmin

end ProblemDefs

section LipschitzOnDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- `L`-Lipschitz continuity of `g : E → ℝ` restricted to a subset `S : Set E`. -/
@[expose]
def HasLipschitzOn (L : ℝ) (g : E → ℝ) (S : Set E) : Prop :=
  0 ≤ L ∧ ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ L * ‖x - y‖

/-- Definitional unfolding of `Papers.arxiv_2505_09349.HasLipschitzOn`. -/
theorem hasLipschitzOn_def (L : ℝ) (g : E → ℝ) (S : Set E) :
    HasLipschitzOn L g S = (0 ≤ L ∧ ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ L * ‖x - y‖) := rfl

/-- Characterization of `Papers.arxiv_2505_09349.HasLipschitzOn`. -/
@[simp, grind =]
theorem hasLipschitzOn_iff {L : ℝ} {g : E → ℝ} {S : Set E} :
    HasLipschitzOn L g S ↔ 0 ≤ L ∧ ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ L * ‖x - y‖ := Iff.rfl

/-- Restricting `HasLipschitzOn` to a subset `S' ⊆ S`. -/
theorem HasLipschitzOn.subset {L : ℝ} {g : E → ℝ} {S S' : Set E} (hg : HasLipschitzOn L g S)
    (hsub : S' ⊆ S) : HasLipschitzOn L g S' :=
  ⟨hg.1, fun x hx y hy ↦ hg.2 x (hsub hx) y (hsub hy)⟩

/-- Global `LipschitzWith` implies `HasLipschitzOn` on any set `S`. -/
theorem hasLipschitzOn_of_lipschitzWith {L : NNReal} {g : E → ℝ} (hg : LipschitzWith L g)
    (S : Set E) : HasLipschitzOn (L : ℝ) g S := by
  refine ⟨L.coe_nonneg, fun x _ y _ ↦ ?_⟩
  simpa [Real.dist_eq, dist_eq_norm] using hg.dist_le_mul x y

end LipschitzOnDefs

section FeasibleTopology

variable {E : Type*}

/-- Topological closedness of `feasibleSet g` when `g` is continuous. -/
theorem isClosed_feasibleSet [TopologicalSpace E] {g : E → ℝ} (hg : Continuous g) :
    IsClosed (feasibleSet g) := by
  change IsClosed {x : E | g x ≤ 0}
  exact isClosed_le hg continuous_const

/-- Completeness of `feasibleSet g` in a complete space when `g` is continuous. -/
theorem isComplete_feasibleSet [UniformSpace E] [CompleteSpace E] {g : E → ℝ}
    (hg : Continuous g) : IsComplete (feasibleSet g) :=
  (isClosed_feasibleSet hg).isComplete

end FeasibleTopology

section CalculusAndConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convexity of `feasibleSet g` when `g` is convex on `Set.univ`. -/
theorem convex_feasibleSet {g : E → ℝ} (hg : ConvexOn ℝ univ g) : Convex ℝ (feasibleSet g) := by
  rw [feasibleSet_eq_ineqFeasibleSet]
  exact TauCeti.convex_ineqFeasibleSet convex_univ fun _ ↦ hg

/-- Fréchet derivative of `x ↦ lagrangian f g x lam` from Fréchet derivatives of `f` and `g`. -/
theorem hasFDerivAt_lagrangian {f g : E → ℝ} {gf gg : E → E} {x : E} {lam : ℝ}
    (hf : HasFDerivAt f (innerSL ℝ (gf x)) x) (hg : HasFDerivAt g (innerSL ℝ (gg x)) x) :
    HasFDerivAt (fun y ↦ lagrangian f g y lam) (innerSL ℝ (gf x + lam • gg x)) x := by
  have hd : HasFDerivAt (fun y ↦ f y + lam * g y)
      (innerSL ℝ (gf x) + lam • innerSL ℝ (gg x)) x :=
    hf.add (hg.const_smul lam)
  have heq : innerSL ℝ (gf x) + lam • innerSL ℝ (gg x) = innerSL ℝ (gf x + lam • gg x) := by
    ext v
    simp
  rw [heq] at hd
  exact hd

/-- Smoothness of `x ↦ lagrangian f g x lam` with Lipschitz constant `M_f + lam * M_g` for
`0 ≤ lam`. -/
theorem hasLipschitzGrad_lagrangian {M_f M_g lam : ℝ} {f g : E → ℝ} {gf gg : E → E}
    (hlam : 0 ≤ lam) (hf : TauCeti.HasLipschitzGrad M_f f gf)
    (hg : TauCeti.HasLipschitzGrad M_g g gg) :
    TauCeti.HasLipschitzGrad (M_f + lam * M_g) (fun y ↦ lagrangian f g y lam)
      (fun y ↦ gf y + lam • gg y) := by
  refine ⟨add_nonneg hf.nonneg (mul_nonneg hlam hg.nonneg),
    fun x ↦ hasFDerivAt_lagrangian (hf.hasFDerivAt x) (hg.hasFDerivAt x), fun x y ↦ ?_⟩
  have hsplit : (gf x + lam • gg x) - (gf y + lam • gg y) =
      (gf x - gf y) + lam • (gg x - gg y) := by
    rw [smul_sub]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hlam]
  have h1 := hf.lipschitz x y
  have h2 := mul_le_mul_of_nonneg_left (hg.lipschitz x y) hlam
  nlinarith

/-- Strong convexity of `x ↦ lagrangian f g x lam` with modulus `μ_f + lam * μ_g` when `f` is
`μ_f`-strongly convex, `g` is `μ_g`-strongly convex (in particular convex for `μ_g = 0`), and
`0 ≤ lam`. -/
theorem strongConvexOn_lagrangian {μ_f μ_g lam : ℝ} {f g : E → ℝ}
    (hlam : 0 ≤ lam) (hf : StrongConvexOn univ μ_f f) (hg : StrongConvexOn univ μ_g g) :
    StrongConvexOn univ (μ_f + lam * μ_g) (fun y ↦ lagrangian f g y lam) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hf2 := hf.2 hx hy ha hb hab
  have hg2 := hg.2 hx hy ha hb hab
  simp only [smul_eq_mul, lagrangian_apply] at hf2 hg2 ⊢
  have hmul := mul_le_mul_of_nonneg_left hg2 hlam
  linarith

/-- Convexity of `x ↦ lagrangian f g x lam` when `f` and `g` are convex and `0 ≤ lam`. -/
theorem convexOn_lagrangian {lam : ℝ} {f g : E → ℝ} (hlam : 0 ≤ lam) (hf : ConvexOn ℝ univ f)
    (hg : ConvexOn ℝ univ g) : ConvexOn ℝ univ (fun y ↦ lagrangian f g y lam) := by
  simpa using strongConvexOn_lagrangian hlam (strongConvexOn_zero.2 hf)
    (strongConvexOn_zero.2 hg)

/-- Global gradient bound `∀ x, ‖gg x‖ ≤ L` on a `C^1` function implies `HasLipschitzOn L g univ`.
-/
theorem hasLipschitzOn_univ_of_bounded_grad {L : ℝ} {g : E → ℝ} {gg : E → E}
    (hL : 0 ≤ L) (hd : ∀ x, HasFDerivAt g (innerSL ℝ (gg x)) x) (hbdd : ∀ x, ‖gg x‖ ≤ L) :
    HasLipschitzOn L g univ := by
  refine ⟨hL, fun x _ y _ ↦ ?_⟩
  have hlip := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hd z).hasFDerivWithinAt)
    (fun z _ ↦ by simpa [innerSL_apply_norm] using hbdd z) (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using hlip

end CalculusAndConvexity

/-! ### Slater condition, extended MFCQ, and optimality criteria -/

section SlaterAndOptimality

variable {E : Type*}

/-- Strict feasibility point `xHat` with slackness margin `0 < β` and `g xHat ≤ -β`. -/
@[expose]
def HasSlaterPoint (g : E → ℝ) (xHat : E) (β : ℝ) : Prop := 0 < β ∧ g xHat ≤ -β

/-- Definitional unfolding of `Papers.arxiv_2505_09349.HasSlaterPoint`. -/
theorem hasSlaterPoint_def (g : E → ℝ) (xHat : E) (β : ℝ) :
    HasSlaterPoint g xHat β = (0 < β ∧ g xHat ≤ -β) := rfl

/-- Characterization of `Papers.arxiv_2505_09349.HasSlaterPoint`. -/
@[simp, grind =]
theorem hasSlaterPoint_iff {g : E → ℝ} {xHat : E} {β : ℝ} :
    HasSlaterPoint g xHat β ↔ 0 < β ∧ g xHat ≤ -β := Iff.rfl

/-- Any Slater point `xHat` lies in `feasibleSet g`. -/
theorem HasSlaterPoint.mem_feasibleSet {g : E → ℝ} {xHat : E} {β : ℝ}
    (hs : HasSlaterPoint g xHat β) : xHat ∈ feasibleSet g :=
  mem_feasibleSet_iff.2 (by linarith [hs.1, hs.2])

/-- A quantitative Slater point implies `TauCeti.HasSlaterCondition univ (fun _ : Unit ↦ g)`. -/
theorem HasSlaterPoint.hasSlaterCondition {g : E → ℝ} {xHat : E} {β : ℝ}
    (hs : HasSlaterPoint g xHat β) : TauCeti.HasSlaterCondition univ (fun _ : Unit ↦ g) :=
  TauCeti.hasSlaterCondition_iff.2 ⟨xHat, mem_univ xHat, fun _ ↦ by linarith [hs.1, hs.2]⟩

/-- An `ε`-approximate feasible solution relative to constrained optimum `xStar`. -/
@[expose]
def IsApproxFeasibleSol (f g : E → ℝ) (xStar x : E) (ε : ℝ) : Prop :=
  f x - f xStar ≤ ε ∧ g x ≤ 0

/-- Definitional unfolding of `Papers.arxiv_2505_09349.IsApproxFeasibleSol`. -/
theorem isApproxFeasibleSol_def (f g : E → ℝ) (xStar x : E) (ε : ℝ) :
    IsApproxFeasibleSol f g xStar x ε = (f x - f xStar ≤ ε ∧ g x ≤ 0) := rfl

/-- Characterization of `Papers.arxiv_2505_09349.IsApproxFeasibleSol`. -/
@[simp, grind =]
theorem isApproxFeasibleSol_iff {f g : E → ℝ} {xStar x : E} {ε : ℝ} :
    IsApproxFeasibleSol f g xStar x ε ↔ f x - f xStar ≤ ε ∧ g x ≤ 0 := Iff.rfl

end SlaterAndOptimality

section MFCQAndKKT

variable {E : Type*} [NormedAddCommGroup E]

/-- Extended Mangasarian–Fromovitz constraint qualification (MFCQ) in the boundary band
`{x ∈ feasibleSet g | -θ ≤ g x}`: gradient norm of `g` is uniformly lower bounded by `l > 0`. -/
@[expose]
def HasExtendedMFCQ (g : E → ℝ) (gg : E → E) (θ l : ℝ) : Prop :=
  0 < θ ∧ 0 < l ∧ ∀ x : E, g x ≤ 0 → -θ ≤ g x → l ≤ ‖gg x‖

/-- Definitional unfolding of `Papers.arxiv_2505_09349.HasExtendedMFCQ`. -/
theorem hasExtendedMFCQ_def (g : E → ℝ) (gg : E → E) (θ l : ℝ) :
    HasExtendedMFCQ g gg θ l =
      (0 < θ ∧ 0 < l ∧ ∀ x : E, g x ≤ 0 → -θ ≤ g x → l ≤ ‖gg x‖) := rfl

/-- Characterization of `Papers.arxiv_2505_09349.HasExtendedMFCQ`. -/
@[simp, grind =]
theorem hasExtendedMFCQ_iff {g : E → ℝ} {gg : E → E} {θ l : ℝ} :
    HasExtendedMFCQ g gg θ l ↔ 0 < θ ∧ 0 < l ∧ ∀ x : E, g x ≤ 0 → -θ ≤ g x → l ≤ ‖gg x‖ :=
  Iff.rfl

/-- `(ε_p, ε_c)`-approximate KKT point `(x, lam)` with gradients `gf` and `gg`: stationarity
`‖gf x + lam • gg x‖ ≤ ε_p`, complementary slackness `-g x * lam ≤ ε_c`, dual nonnegativity
`0 ≤ lam`, and primal feasibility `g x ≤ 0`. -/
@[expose]
def IsApproxKKT [SMul ℝ E] (gf gg : E → E) (g : E → ℝ) (x : E) (lam ε_p ε_c : ℝ) : Prop :=
  ‖gf x + lam • gg x‖ ≤ ε_p ∧ -g x * lam ≤ ε_c ∧ 0 ≤ lam ∧ 0 ≤ -g x

/-- Definitional unfolding of `Papers.arxiv_2505_09349.IsApproxKKT`. -/
theorem isApproxKKT_def [SMul ℝ E] (gf gg : E → E) (g : E → ℝ) (x : E) (lam ε_p ε_c : ℝ) :
    IsApproxKKT gf gg g x lam ε_p ε_c =
      (‖gf x + lam • gg x‖ ≤ ε_p ∧ -g x * lam ≤ ε_c ∧ 0 ≤ lam ∧ 0 ≤ -g x) := rfl

/-- Characterization of `Papers.arxiv_2505_09349.IsApproxKKT`. -/
@[simp, grind =]
theorem isApproxKKT_iff [SMul ℝ E] {gf gg : E → E} {g : E → ℝ} {x : E} {lam ε_p ε_c : ℝ} :
    IsApproxKKT gf gg g x lam ε_p ε_c ↔
      ‖gf x + lam • gg x‖ ≤ ε_p ∧ -g x * lam ≤ ε_c ∧ 0 ≤ lam ∧ 0 ≤ -g x := Iff.rfl

/-- Lagrangian gradient norm bound extracted from `IsApproxKKT`. -/
theorem IsApproxKKT.grad_norm_le [SMul ℝ E] {gf gg : E → E} {g : E → ℝ} {x : E}
    {lam ε_p ε_c : ℝ} (h : IsApproxKKT gf gg g x lam ε_p ε_c) : ‖gf x + lam • gg x‖ ≤ ε_p :=
  h.1

/-- Approximate complementarity bound `-g x * lam ≤ ε_c` extracted from `IsApproxKKT`. -/
theorem IsApproxKKT.compl_le [SMul ℝ E] {gf gg : E → E} {g : E → ℝ} {x : E}
    {lam ε_p ε_c : ℝ} (h : IsApproxKKT gf gg g x lam ε_p ε_c) : -g x * lam ≤ ε_c :=
  h.2.1

/-- Dual nonnegativity `0 ≤ lam` extracted from `IsApproxKKT`. -/
theorem IsApproxKKT.lam_nonneg [SMul ℝ E] {gf gg : E → E} {g : E → ℝ} {x : E}
    {lam ε_p ε_c : ℝ} (h : IsApproxKKT gf gg g x lam ε_p ε_c) : 0 ≤ lam :=
  h.2.2.1

/-- Primal feasibility `g x ≤ 0` extracted from `IsApproxKKT`. -/
theorem IsApproxKKT.feasible [SMul ℝ E] {gf gg : E → E} {g : E → ℝ} {x : E}
    {lam ε_p ε_c : ℝ} (h : IsApproxKKT gf gg g x lam ε_p ε_c) : g x ≤ 0 := by
  linarith [h.2.2.2]

end MFCQAndKKT

/-! ### Hilbert-space strongly convex minimizer existence and uniqueness -/

section MinimizerExistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma convexOn_sub_half_norm_sub_sq {S : Set E} {μ : ℝ} {φ : E → ℝ} (z₀ : E)
    (hφ : StrongConvexOn S μ φ) :
    ConvexOn ℝ S (fun y ↦ φ y - μ / 2 * ‖y - z₀‖ ^ 2) := by
  have hshift : ConvexOn ℝ S (fun y ↦ φ y - μ / 2 * ‖y‖ ^ 2) := strongConvexOn_iff_convex.1 hφ
  have haff : ConvexOn ℝ S (fun y : E ↦ μ * ⟪y, z₀⟫ - μ / 2 * ‖z₀‖ ^ 2) := by
    refine ⟨hφ.1, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]
    have hconst : μ / 2 * ‖z₀‖ ^ 2 = a * (μ / 2 * ‖z₀‖ ^ 2) + b * (μ / 2 * ‖z₀‖ ^ 2) := by
      rw [← add_mul, hab, one_mul]
    linarith
  refine (hshift.add haff).congr fun y _ ↦ ?_
  simp only [Pi.add_apply, norm_sub_sq_real]
  ring

private lemma bddBelow_image_of_strongConvexOn_of_continuousWithinAt {S : Set E} {μ : ℝ} {φ : E → ℝ}
    {z₀ : E} (hz₀ : z₀ ∈ S) (hμ : 0 < μ) (hφ : StrongConvexOn S μ φ)
    (hcont : ContinuousWithinAt φ S z₀) : BddBelow (φ '' S) := by
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousWithinAt_iff.1 hcont 1 zero_lt_one
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hδ_lt : δ < δ₀ := half_lt_self hδ₀
  have hloc : ∀ w ∈ S, ‖w - z₀‖ ≤ δ → φ z₀ - 1 ≤ φ w := fun w hwS hw ↦ by
    have hlt := hball hwS (by rw [dist_eq_norm]; linarith)
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  let h : E → ℝ := fun y ↦ φ y - μ / 2 * ‖y - z₀‖ ^ 2
  have hh : ConvexOn ℝ S h := convexOn_sub_half_norm_sub_sq z₀ hφ
  let C₁ : ℝ := 1 + μ / 2 * δ ^ 2
  let C : ℝ := C₁ / δ
  have hC₁ : 0 ≤ C₁ := by positivity
  have hlow : ∀ y ∈ S, φ z₀ - C₁ - C * ‖y - z₀‖ ≤ h y := fun y hyS ↦ by
    by_cases hy : ‖y - z₀‖ ≤ δ
    · have h1 := hloc y hyS hy
      have hsq : μ / 2 * ‖y - z₀‖ ^ 2 ≤ μ / 2 * δ ^ 2 := by
        gcongr
      have hCn : 0 ≤ C * ‖y - z₀‖ := by positivity
      change φ z₀ - (1 + μ / 2 * δ ^ 2) - C * ‖y - z₀‖ ≤ φ y - μ / 2 * ‖y - z₀‖ ^ 2
      linarith
    · push Not at hy
      have hny : 0 < ‖y - z₀‖ := hδ.trans hy
      let t : ℝ := δ / ‖y - z₀‖
      have ht_pos : 0 < t := div_pos hδ hny
      have ht_lt : t < 1 := (div_lt_one hny).2 hy
      let w : E := (1 - t) • z₀ + t • y
      have hwS : w ∈ S := hφ.1 hz₀ hyS (sub_pos.2 ht_lt).le ht_pos.le (sub_add_cancel 1 t)
      have hw_diff : w - z₀ = t • (y - z₀) := by
        dsimp only [w]
        module
      have hw_norm : ‖w - z₀‖ = δ := by
        rw [hw_diff, norm_smul, Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ hny.ne']
      have hw_loc := hloc w hwS hw_norm.le
      have hconv := hh.2 hz₀ hyS (sub_pos.2 ht_lt).le ht_pos.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hconv
      change h w ≤ (1 - t) * h z₀ + t * h y at hconv
      have hz₀_h : h z₀ = φ z₀ := by simp [h]
      have hw_h : φ z₀ - C₁ ≤ h w := by
        change φ z₀ - (1 + μ / 2 * δ ^ 2) ≤ φ w - μ / 2 * ‖w - z₀‖ ^ 2
        rw [hw_norm]
        linarith
      rw [show (1 - t) * h z₀ + t * h y = h z₀ - t * (h z₀ - h y) by ring, hz₀_h] at hconv
      have ht_mul : t * (φ z₀ - h y) ≤ C₁ := by linarith
      have hmul : φ z₀ - h y ≤ C * ‖y - z₀‖ := by
        have h1 : φ z₀ - h y ≤ C₁ / t := (le_div_iff₀' ht_pos).2 ht_mul
        have hCt : C₁ / t = C * ‖y - z₀‖ := by
          dsimp only [C, t]
          field_simp [hδ.ne', hny.ne']
        linarith
      linarith
  refine ⟨φ z₀ - C₁ - C ^ 2 / (2 * μ), ?_⟩
  rintro _ ⟨y, hyS, rfl⟩
  have hsq_nn : 0 ≤ μ / 2 * (‖y - z₀‖ - C / μ) ^ 2 := by positivity
  have hcomp : μ / 2 * ‖y - z₀‖ ^ 2 - C * ‖y - z₀‖ + C ^ 2 / (2 * μ) =
      μ / 2 * (‖y - z₀‖ - C / μ) ^ 2 := by
    field_simp [hμ.ne']
    ring
  have hy_low := hlow y hyS
  dsimp only [h] at hy_low
  linarith

/-- **Hilbert-space unique minimizer for continuous strongly convex functions on closed convex
sets**: without assuming finite-dimensionality, if `S` is nonempty, closed, and convex in a
complete real inner product space `E`, `0 < μ`, `StrongConvexOn S μ φ`, and `ContinuousOn φ S`,
then `φ` attains a unique global minimum on `S`. -/
theorem existsUnique_isMinOn_of_strongConvexOn_of_closed_convex [CompleteSpace E]
    {S : Set E} {μ : ℝ} {φ : E → ℝ} (hSne : S.Nonempty) (hScl : IsClosed S) (hSconv : Convex ℝ S)
    (hμ : 0 < μ) (hφ : StrongConvexOn S μ φ) (hcont : ContinuousOn φ S) :
    ∃! xStar ∈ S, IsMinOn φ S xStar := by
  obtain ⟨z₀, hz₀⟩ := hSne
  have hbdd : BddBelow (φ '' S) :=
    bddBelow_image_of_strongConvexOn_of_continuousWithinAt hz₀ hμ hφ (hcont z₀ hz₀)
  let m : ℝ := sInf (φ '' S)
  have hex : ∀ n : ℕ, ∃ x ∈ S, φ x < m + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : m < m + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right m Nat.one_div_pos_of_nat
    obtain ⟨_, ⟨x, hxS, rfl⟩, hx⟩ := exists_lt_of_csInf_lt ⟨φ z₀, mem_image_of_mem φ hz₀⟩ hlt
    exact ⟨x, hxS, hx⟩
  choose x hxS hxlt using hex
  have hm_le : ∀ y ∈ S, m ≤ φ y := fun y hyS ↦ csInf_le hbdd (mem_image_of_mem φ hyS)
  have hmid_ineq : ∀ i j : ℕ, μ / 8 * ‖x i - x j‖ ^ 2 ≤
      (1 / ((i : ℝ) + 1) + 1 / ((j : ℝ) + 1)) / 2 := fun i j ↦ by
    let mid : E := (1 / 2 : ℝ) • x i + (1 / 2 : ℝ) • x j
    have hmidS : mid ∈ S := hSconv (hxS i) (hxS j) (by norm_num) (by norm_num) (by norm_num)
    have hconv := hφ.2 (hxS i) (hxS j) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    have hm1 := hm_le mid hmidS
    have hi := hxlt i
    have hj := hxlt j
    change φ mid ≤ 1 / 2 * φ (x i) + 1 / 2 * φ (x j) -
        1 / 2 * (1 / 2) * (μ / 2 * ‖x i - x j‖ ^ 2) at hconv
    linarith
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (mul_pos (div_pos hμ (by norm_num : (0 : ℝ) < 8))
      (sq_pos_of_pos hε))
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have hi' : (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    have hj' : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    have hsq := hmid_ineq i j
    have hlt_sq : ‖x i - x j‖ ^ 2 < ε ^ 2 := by
      nlinarith
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt_sq
  obtain ⟨xStar, hx_tendsto⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxStarS : xStar ∈ S := hScl.mem_of_tendsto hx_tendsto (Eventually.of_forall hxS)
  have hφ_tendsto : Tendsto (fun n ↦ φ (x n)) atTop (𝓝 (φ xStar)) :=
    (hcont xStar hxStarS).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hx_tendsto, Eventually.of_forall hxS⟩)
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ m + 1 / ((n : ℝ) + 1)) atTop (𝓝 (m + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ_le_m : φ xStar ≤ m := by
    have hle := le_of_tendsto_of_tendsto' hφ_tendsto hinv_tendsto (fun n ↦ (hxlt n).le)
    simpa only [add_zero] using hle
  have hφ_eq_m : φ xStar = m := le_antisymm hφ_le_m (hm_le xStar hxStarS)
  have hmin : IsMinOn φ S xStar := fun y hyS ↦ by
    rw [hφ_eq_m]
    exact hm_le y hyS
  refine ⟨xStar, ⟨hxStarS, hmin⟩, fun y ⟨hyS, hymin⟩ ↦ ?_⟩
  by_contra hne
  let mid : E := (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y
  have hmidS : mid ∈ S := hSconv hxStarS hyS (by norm_num) (by norm_num) (by norm_num)
  have hconv := hφ.2 hxStarS hyS (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have h1 : φ xStar ≤ φ mid := hmin hmidS
  have h2 : φ y ≤ φ xStar := hymin hxStarS
  have h3 : φ xStar ≤ φ y := hmin hyS
  have hpos : 0 < ‖xStar - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.2 (Ne.symm hne))
  change φ mid ≤ 1 / 2 * φ xStar + 1 / 2 * φ y -
      1 / 2 * (1 / 2) * (μ / 2 * ‖xStar - y‖ ^ 2) at hconv
  nlinarith

/-- **Hilbert-space global unique minimizer**: on any complete real inner product space `E`, every
continuous `μ`-strongly convex function (`0 < μ`) admits a unique global minimizer. -/
theorem existsUnique_isMinOn_univ_of_strongConvexOn [CompleteSpace E] {μ : ℝ} {φ : E → ℝ}
    (hμ : 0 < μ) (hφ : StrongConvexOn univ μ φ) (hcont : Continuous φ) :
    ∃! xStar : E, IsMinOn φ univ xStar := by
  obtain ⟨xStar, ⟨_, hmin⟩, huniq⟩ := existsUnique_isMinOn_of_strongConvexOn_of_closed_convex
    univ_nonempty isClosed_univ convex_univ hμ hφ hcont.continuousOn
  exact ⟨xStar, hmin, fun y hy ↦ huniq y ⟨mem_univ y, hy⟩⟩

end MinimizerExistence

/-! ### Canonical Lagrangian primal minimizer `primalOpt` -/

section PrimalOptDef

variable {E : Type*} [Nonempty E]

/-- Canonical primal Lagrangian minimizer `x_λ = arg min_{x ∈ E} L(x, λ)`. -/
@[expose]
def primalOpt (f g : E → ℝ) (lam : ℝ) : E :=
  Classical.epsilon (fun x : E ↦ IsMinOn (fun z ↦ lagrangian f g z lam) univ x)

/-- Definitional formula for `Papers.arxiv_2505_09349.primalOpt`. -/
theorem primalOpt_def (f g : E → ℝ) (lam : ℝ) :
    primalOpt f g lam =
      Classical.epsilon (fun x : E ↦ IsMinOn (fun z ↦ lagrangian f g z lam) univ x) := rfl

end PrimalOptDef

section PrimalOpt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- When `lagrangian f g · lam` is `μ`-strongly convex (`0 < μ`) and continuous, `primalOpt f g lam`
is its unique global minimizer. -/
theorem isMinOn_primalOpt {μ lam : ℝ} {f g : E → ℝ} (hμ : 0 < μ)
    (hconv : StrongConvexOn univ μ (fun z ↦ lagrangian f g z lam))
    (hcont : Continuous (fun z ↦ lagrangian f g z lam)) :
    IsMinOn (fun z ↦ lagrangian f g z lam) univ (primalOpt f g lam) := by
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_isMinOn_univ_of_strongConvexOn hμ hconv hcont
  simpa [primalOpt_def] using Classical.epsilon_spec (p := fun x ↦
    IsMinOn (fun z ↦ lagrangian f g z lam) univ x) ⟨xStar, hxStar⟩

/-- Any global minimizer of a `μ`-strongly convex Lagrangian (`0 < μ`) equals
`primalOpt f g lam`. -/
theorem primalOpt_eq_of_isMinOn {μ lam : ℝ} {f g : E → ℝ} (hμ : 0 < μ)
    (hconv : StrongConvexOn univ μ (fun z ↦ lagrangian f g z lam))
    (hcont : Continuous (fun z ↦ lagrangian f g z lam)) {x : E}
    (hx : IsMinOn (fun z ↦ lagrangian f g z lam) univ x) :
    primalOpt f g lam = x := by
  obtain ⟨xStar, _, huniq⟩ := existsUnique_isMinOn_univ_of_strongConvexOn hμ hconv hcont
  have h1 := huniq (primalOpt f g lam) (isMinOn_primalOpt hμ hconv hcont)
  have h2 := huniq x hx
  exact h1.trans h2.symm

/-- Dual evaluation formula `dualFun f g lam = lagrangian f g (primalOpt f g lam) lam`. -/
theorem dualFun_eq_lagrangian_primalOpt {μ lam : ℝ} {f g : E → ℝ} (hμ : 0 < μ)
    (hconv : StrongConvexOn univ μ (fun z ↦ lagrangian f g z lam))
    (hcont : Continuous (fun z ↦ lagrangian f g z lam)) :
    dualFun f g lam = lagrangian f g (primalOpt f g lam) lam :=
  dualFun_eq_of_isMinOn (isMinOn_primalOpt hμ hconv hcont)

/-- First-order gradient vanishing `gf (primalOpt f g lam) + lam • gg (primalOpt f g lam) = 0`
at the Lagrangian minimizer. -/
theorem grad_lagrangian_primalOpt_eq_zero {μ lam : ℝ} {f g : E → ℝ} {gf gg : E → E}
    (hμ : 0 < μ) (hconv : StrongConvexOn univ μ (fun z ↦ lagrangian f g z lam))
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (gf z)) z)
    (hg : ∀ z, HasFDerivAt g (innerSL ℝ (gg z)) z) :
    gf (primalOpt f g lam) + lam • gg (primalOpt f g lam) = 0 := by
  have hgrad : ∀ z, HasGradientAt (fun y ↦ lagrangian f g y lam) (gf z + lam • gg z) z :=
    fun z ↦ PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.2
      (hasFDerivAt_lagrangian (hf z) (hg z))
  have hcont : Continuous (fun z ↦ lagrangian f g z lam) :=
    continuous_iff_continuousAt.2 fun z ↦ (hgrad z).continuousAt
  exact (PaperLib.Optimization.FirstOrder.isMinOn_iff_gradient_eq_zero_of_convexOn
    (hconv.convexOn fun _ ↦ by positivity) hgrad
    (primalOpt f g lam)).1 (isMinOn_primalOpt hμ hconv hcont)

/-- Strong-convexity quadratic error bound `(μ / 2) * ‖x - primalOpt f g lam‖ ^ 2 ≤
lagrangian f g x lam - lagrangian f g (primalOpt f g lam) lam`. -/
theorem half_mul_norm_sub_primalOpt_sq_le {μ lam : ℝ} {f g : E → ℝ}
    (hμ : 0 < μ) (hconv : StrongConvexOn univ μ (fun z ↦ lagrangian f g z lam))
    (hcont : Continuous (fun z ↦ lagrangian f g z lam)) (x : E) :
    μ / 2 * ‖x - primalOpt f g lam‖ ^ 2 ≤
      lagrangian f g x lam - lagrangian f g (primalOpt f g lam) lam :=
  hconv.half_mul_norm_sub_sq_le_of_isMin (isMinOn_primalOpt hμ hconv hcont) x

end PrimalOpt

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Non-vacuity check on `EuclideanSpace ℝ (Fin 2)` (`f(x) = ‖x - x₀‖^2`,
`g(x) = x₀² + 4 x₁² - 4` shifted by center `b = (0, 1)`): verifies `feasibleSet`, `HasSlaterPoint`,
and `lagrangian` simultaneously. -/
theorem defs_planar_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x - WithLp.toLp 2 ![0, (5 : ℝ)]‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + (2 * x 1 - 1) ^ 2 - 4
    let xInit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1 / 2]
    xInit ∈ feasibleSet g ∧ HasSlaterPoint g xInit 4 ∧
      (∀ lam : ℝ, 0 ≤ lam → lagrangian f g xInit lam = 81 / 4 - 4 * lam) := by
  intro f g xInit
  have hx0 : xInit 0 = 0 := rfl
  have hx1 : xInit 1 = 1 / 2 := rfl
  have hg : g xInit = -4 := by
    simp only [g, hx0, hx1]
    norm_num
  have hnorm : ‖xInit - WithLp.toLp 2 ![0, (5 : ℝ)]‖ ^ 2 = 81 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, xInit]
    norm_num
  refine ⟨mem_feasibleSet_iff.2 (by linarith), ⟨by norm_num, by linarith⟩, fun lam _ ↦ ?_⟩
  rw [lagrangian_apply]
  dsimp only [f]
  rw [hnorm, hg]
  ring

end Witness

end Papers.arxiv_2505_09349

end
