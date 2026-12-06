module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Rajoriya, Prateek Priyaranjan
   Pradhan, Ketan Rajawat, "Hinge-Proximal Stochastic Gradient Methods for Convex Optimization
   with Functional Constraints", arXiv:2512.13017, https://arxiv.org/abs/2512.13017. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Foundations for Hinge-Proximal Stochastic Gradient Methods

Core definitions, proximal three-point inequality, basic convex/smooth inequalities, finite i.i.d.
product probability spaces, and an explicit counterexample to the expected extended cocoercivity
assumption under aggregate-only strong convexity for Rajoriya, Pradhan, and Rajawat,
*Hinge-Proximal Stochastic Gradient Methods for Convex Optimization with Functional Constraints*
(`arXiv:2512.13017`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_13017.hinge`, `Papers.arxiv_2512_13017.convexOn_hinge_comp`,
  `Papers.arxiv_2512_13017.continuous_hinge`: the positive-part (hinge) function `[v]_+` and its
  order, subadditivity, homogeneity, convexity, and continuity API.
* `Papers.arxiv_2512_13017.constraintFeasibleSet`, `Papers.arxiv_2512_13017.feasibleSet`,
  `Papers.arxiv_2512_13017.feasibleSet_eq_ineqFeasibleSet`,
  `Papers.arxiv_2512_13017.convex_feasibleSet`,
  `Papers.arxiv_2512_13017.isClosed_feasibleSet`: individual and joint constraint feasible sets
  bridged to `TauCeti.ineqFeasibleSet`.
* `Papers.arxiv_2512_13017.penaltyComponent`, `Papers.arxiv_2512_13017.penaltyAvg`,
  `Papers.arxiv_2512_13017.penalizedObj`, `Papers.arxiv_2512_13017.linearizedConstraint`,
  `Papers.arxiv_2512_13017.linearizedPenalty`, `Papers.arxiv_2512_13017.hingeProxStep`:
  exact hinge-penalty functionals, linearized constraint/penalty surrogates, and the hinge-proximal
  update via `TauCeti.proximalMap`, together with properness, epigraph convexity, lower
  semicontinuity, and quadratic smoothness upper bounds.
* `Papers.arxiv_2512_13017.hingeProx_three_point_ineq`: per-iteration hinge-proximal three-point
  inequality.
* `Papers.arxiv_2512_13017.inner_le_young`, `Papers.arxiv_2512_13017.norm_add_sq_le_young`,
  `Papers.arxiv_2512_13017.norm_add_sq_le_two_mul`,
  `Papers.arxiv_2512_13017.norm_finset_sum_sq_le`,
  `Papers.arxiv_2512_13017.extended_cocoercivity`,
  `Papers.arxiv_2512_13017.aggregate_strongConvex_smooth_interpolation`,
  `Papers.arxiv_2512_13017.not_expected_extended_cocoercivity_of_aggregate_strongConvexOn`:
  Young's inequalities, extended cocoercivity, aggregate strong-convexity plus component smoothness
  interpolation, and a concrete counterexample showing aggregate strong convexity does not imply
  expected extended cocoercivity.
* `Papers.arxiv_2512_13017.pmf_prod_apply_toReal`,
  `Papers.arxiv_2512_13017.sum_pmf_prod_toReal`,
  `Papers.arxiv_2512_13017.uniformFintype_fin_apply_toReal`,
  `Papers.arxiv_2512_13017.measure_pi_toMeasure_eq_sum_dirac`,
  `Papers.arxiv_2512_13017.integral_pi_toMeasure_eq_sum`,
  `Papers.arxiv_2512_13017.integral_pi_toMeasure_zero`,
  `Papers.arxiv_2512_13017.integral_pi_toMeasure_succ`,
  `Papers.arxiv_2512_13017.integral_pi_toMeasure_init`,
  `Papers.arxiv_2512_13017.integral_pi_toMeasure_last`,
  `Papers.arxiv_2512_13017.integral_pi_toMeasure_mono`,
  `Papers.arxiv_2512_13017.integral_pi_toMeasure_const_mul`,
  `Papers.arxiv_2512_13017.integral_pi_toMeasure_add`,
  `Papers.arxiv_2512_13017.integral_pi_toMeasure_sub`,
  `Papers.arxiv_2512_13017.integral_pi_toMeasure_prefix`,
  `Papers.arxiv_2512_13017.pmf_sum_norm_sub_mean_sq_le`,
  `Papers.arxiv_2512_13017.pmf_grad_variance_split`: real-weight and Fubini helpers for
  `PMF.prod` and `PMF.uniformFintype`, finite i.i.d. product measure (`MeasureTheory.Measure.pi`)
  calculus, and stochastic gradient variance splitting.

## Source correspondence

Read against `arxiv15.tex` (`arXiv:2512.13017`):

* Section 1.3 (`Notations and Organization`, lines 302–308): `Papers.arxiv_2512_13017.hinge`.
* Section 2 (`\eqref{penalty1}`, lines 314–327): `Papers.arxiv_2512_13017.constraintFeasibleSet`,
  `Papers.arxiv_2512_13017.feasibleSet`, `Papers.arxiv_2512_13017.penaltyComponent`,
  `Papers.arxiv_2512_13017.penaltyAvg`, `Papers.arxiv_2512_13017.penalizedObj`.
* Section 3 (`\eqref{xupdate-sgd}`, lines 393–397):
  `Papers.arxiv_2512_13017.linearizedConstraint`, `Papers.arxiv_2512_13017.linearizedPenalty`,
  `Papers.arxiv_2512_13017.hingeProxStep`.
* `\label{lem0}` / `\eqref{eqlem0}` (lines 417–437):
  `Papers.arxiv_2512_13017.hingeProx_three_point_ineq`.
* Appendix B `\label{basic}`:
  - `\eqref{young}`: `Papers.arxiv_2512_13017.inner_le_young`.
  - `\eqref{young2}`: `Papers.arxiv_2512_13017.norm_add_sq_le_young`,
    `Papers.arxiv_2512_13017.norm_add_sq_le_two_mul`,
    `Papers.arxiv_2512_13017.norm_finset_sum_sq_le`.
  - `\eqref{xcoco}`: `Papers.arxiv_2512_13017.extended_cocoercivity`,
    `Papers.arxiv_2512_13017.aggregate_strongConvex_smooth_interpolation`.
  - `\eqref{fvar}`: `Papers.arxiv_2512_13017.pmf_grad_variance_split`.

## Formalization notes

* Appendix B (`\eqref{xcoco}`, lines 988–992) states extended cocoercivity for individual
  components `f_i` using strong convexity of `f_i`, whereas Assumption `\ref{sc}` (line 353)
  only assumes strong convexity of the aggregate objective `f`. As witnessed by
  `Papers.arxiv_2512_13017.not_expected_extended_cocoercivity_of_aggregate_strongConvexOn`, even
  the averaged form of `\eqref{xcoco}` fails under aggregate-only strong convexity; we supply both
  the componentwise bound (`extended_cocoercivity`) and the sound aggregate interpolation
  (`aggregate_strongConvex_smooth_interpolation`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2512_13017

/-! ### Section 1: Hinge Function and Constraint Feasible Sets -/

section Hinge

/-- The hinge (positive-part) function `[v]_+ := max 0 v` on `ℝ`. -/
def hinge (v : ℝ) : ℝ := max 0 v

/-- Defining formula for `hinge`. -/
theorem hinge_def (v : ℝ) : hinge v = max 0 v := rfl

/-- The hinge function is always nonnegative. -/
@[simp]
theorem hinge_nonneg (v : ℝ) : 0 ≤ hinge v := le_max_left 0 v

/-- Every real number is bounded above by its hinge value. -/
theorem le_hinge (v : ℝ) : v ≤ hinge v := le_max_right 0 v

/-- The hinge of `0` is `0`. -/
theorem hinge_zero : hinge 0 = 0 := max_self 0

/-- On nonpositive inputs, `hinge v = 0`. -/
@[simp, grind =]
theorem hinge_of_nonpos {v : ℝ} (hv : v ≤ 0) : hinge v = 0 := max_eq_left hv

/-- On nonnegative inputs, `hinge v = v`. -/
@[simp, grind =]
theorem hinge_of_nonneg {v : ℝ} (hv : 0 ≤ v) : hinge v = v := max_eq_right hv

/-- `hinge` is monotone on `ℝ`. -/
theorem hinge_mono {u v : ℝ} (h : u ≤ v) : hinge u ≤ hinge v := max_le_max_left 0 h

/-- `hinge` is subadditive: `hinge (u + v) ≤ hinge u + hinge v`. -/
theorem hinge_add_le (u v : ℝ) : hinge (u + v) ≤ hinge u + hinge v :=
  max_le (add_nonneg (hinge_nonneg u) (hinge_nonneg v)) (add_le_add (le_hinge u) (le_hinge v))

/-- Adding a nonnegative number `c` inside `hinge` increases the value by at most `c`. -/
theorem hinge_add_nonneg_le (u : ℝ) {c : ℝ} (hc : 0 ≤ c) : hinge (u + c) ≤ hinge u + c := by
  have h := hinge_add_le u c
  rwa [hinge_of_nonneg hc] at h

/-- Positive homogeneity of `hinge`: for `0 ≤ c`, `hinge (c * v) = c * hinge v`. -/
theorem hinge_mul_nonneg {c : ℝ} (hc : 0 ≤ c) (v : ℝ) : hinge (c * v) = c * hinge v := by
  rw [hinge_def, hinge_def, mul_max_of_nonneg 0 v hc, mul_zero]

/-- Composition of `hinge` with a convex real-valued function is convex. -/
theorem convexOn_hinge_comp {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E}
    {φ : E → ℝ} (hφ : ConvexOn ℝ s φ) : ConvexOn ℝ s (fun x ↦ hinge (φ x)) := by
  refine ⟨hφ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hcomb : φ (a • x + b • y) ≤ a * φ x + b * φ y := by
    simpa only [smul_eq_mul] using hφ.2 hx hy ha hb hab
  refine (hinge_mono hcomb).trans ((hinge_add_le _ _).trans ?_)
  rw [hinge_mul_nonneg ha, hinge_mul_nonneg hb]

/-- `hinge` is continuous on `ℝ`. -/
theorem continuous_hinge : Continuous hinge := continuous_const.max continuous_id

end Hinge

section FeasibleSets

/-- The feasible set `{x | g j x ≤ 0}` of the `j`-th inequality constraint. -/
def constraintFeasibleSet {H : Type*} {m : ℕ} (g : Fin m → H → ℝ) (j : Fin m) : Set H :=
  {x | g j x ≤ 0}

/-- Defining set-comprehension for `constraintFeasibleSet`. -/
theorem constraintFeasibleSet_def {H : Type*} {m : ℕ} (g : Fin m → H → ℝ) (j : Fin m) :
    constraintFeasibleSet g j = {x | g j x ≤ 0} := rfl

/-- Membership characterization for `constraintFeasibleSet`. -/
@[simp, grind =]
theorem mem_constraintFeasibleSet_iff {H : Type*} {m : ℕ} {g : Fin m → H → ℝ} {j : Fin m}
    {x : H} : x ∈ constraintFeasibleSet g j ↔ g j x ≤ 0 := Iff.rfl

/-- The joint feasible set `⋂ j, constraintFeasibleSet g j` for all `m` constraints. -/
def feasibleSet {H : Type*} {m : ℕ} (g : Fin m → H → ℝ) : Set H :=
  ⋂ j : Fin m, constraintFeasibleSet g j

/-- Defining intersection formula for `feasibleSet`. -/
theorem feasibleSet_def {H : Type*} {m : ℕ} (g : Fin m → H → ℝ) :
    feasibleSet g = ⋂ j : Fin m, constraintFeasibleSet g j := rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {H : Type*} {m : ℕ} {g : Fin m → H → ℝ} {x : H} :
    x ∈ feasibleSet g ↔ ∀ j : Fin m, g j x ≤ 0 := by
  simp [feasibleSet_def]

/-- `feasibleSet g` coincides with `TauCeti.ineqFeasibleSet Set.univ g`. -/
theorem feasibleSet_eq_ineqFeasibleSet {H : Type*} {m : ℕ} (g : Fin m → H → ℝ) :
    feasibleSet g = TauCeti.ineqFeasibleSet univ g := by
  ext x
  simp

/-- Each individual constraint feasible set `{x | g j x ≤ 0}` is convex when `g j` is convex. -/
theorem convex_constraintFeasibleSet {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    {g : Fin m → H → ℝ} {j : Fin m} (hg : ConvexOn ℝ univ (g j)) :
    Convex ℝ (constraintFeasibleSet g j) := by
  intro x hx y hy a b ha hb hab
  rw [mem_constraintFeasibleSet_iff] at hx hy ⊢
  have h := hg.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h
  nlinarith

/-- Each individual constraint feasible set `{x | g j x ≤ 0}` is closed when `g j` is continuous. -/
theorem isClosed_constraintFeasibleSet {H : Type*} [TopologicalSpace H] {m : ℕ}
    {g : Fin m → H → ℝ} {j : Fin m} (hg : Continuous (g j)) :
    IsClosed (constraintFeasibleSet g j) :=
  isClosed_le hg continuous_const

/-- The joint feasible set `feasibleSet g` is convex when all constraints `g j` are convex. -/
theorem convex_feasibleSet {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    {g : Fin m → H → ℝ} (hg : ∀ j : Fin m, ConvexOn ℝ univ (g j)) :
    Convex ℝ (feasibleSet g) := by
  rw [feasibleSet_eq_ineqFeasibleSet]
  exact TauCeti.convex_ineqFeasibleSet convex_univ hg

/-- The joint feasible set `feasibleSet g` is closed when all constraints `g j` are continuous. -/
theorem isClosed_feasibleSet {H : Type*} [TopologicalSpace H] {m : ℕ}
    {g : Fin m → H → ℝ} (hg : ∀ j : Fin m, Continuous (g j)) :
    IsClosed (feasibleSet g) := by
  rw [feasibleSet_def]
  exact isClosed_iInter fun j ↦ isClosed_constraintFeasibleSet (hg j)

end FeasibleSets

/-! ### Section 2: Exact-Penalty Functionals, Linearized Surrogates, and Hinge-Proximal Step -/

section PenaltyDefs

variable {H : Type*} {m : ℕ}

/-- The `j`-th nonsmooth exact-penalty component `φ_j(x) := h(x) + γ [g_j(x)]_+` in `EReal`. -/
def penaltyComponent (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (j : Fin m) (x : H) : EReal :=
  h x + ((γ * hinge (g j x) : ℝ) : EReal)

/-- Defining formula for `penaltyComponent`. -/
theorem penaltyComponent_def (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (j : Fin m) (x : H) :
    penaltyComponent h γ g j x = h x + ((γ * hinge (g j x) : ℝ) : EReal) := rfl

/-- The averaged nonsmooth exact penalty `φ(x) := h(x) + (γ / m) ∑_j [g_j(x)]_+` in `EReal`. -/
def penaltyAvg (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (x : H) : EReal :=
  h x + (((γ / (m : ℝ)) * ∑ j : Fin m, hinge (g j x) : ℝ) : EReal)

/-- Defining formula for `penaltyAvg`. -/
theorem penaltyAvg_def (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (x : H) :
    penaltyAvg h γ g x = h x + (((γ / (m : ℝ)) * ∑ j : Fin m, hinge (g j x) : ℝ) : EReal) := rfl

/-- The full exact-penalty objective `F(x) := f(x) + φ(x)` in `EReal`. -/
def penalizedObj (f : H → ℝ) (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (x : H) : EReal :=
  (f x : EReal) + penaltyAvg h γ g x

/-- Defining formula for `penalizedObj`. -/
theorem penalizedObj_def (f : H → ℝ) (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (x : H) :
    penalizedObj f h γ g x = (f x : EReal) + penaltyAvg h γ g x := rfl

/-- `penaltyComponent` never takes `⊥` when `h x ≠ ⊥`. -/
theorem penaltyComponent_ne_bot {h : H → EReal} {γ : ℝ} {g : Fin m → H → ℝ} {j : Fin m} {x : H}
    (hx : h x ≠ ⊥) : penaltyComponent h γ g j x ≠ ⊥ := by
  rw [penaltyComponent_def]
  intro hbot
  exact (EReal.add_eq_bot_iff.1 hbot).elim hx (EReal.coe_ne_bot _)

/-- `penaltyComponent h γ g j x ≠ ⊤` iff `h x ≠ ⊤`. -/
@[simp, grind =]
theorem penaltyComponent_ne_top_iff {h : H → EReal} {γ : ℝ} {g : Fin m → H → ℝ} {j : Fin m}
    {x : H} : penaltyComponent h γ g j x ≠ ⊤ ↔ h x ≠ ⊤ := by
  rw [penaltyComponent_def]
  constructor
  · intro hne htop
    exact hne (by rw [htop, EReal.top_add_coe])
  · intro hne
    exact EReal.add_ne_top hne (EReal.coe_ne_top _)

/-- Real value of `penaltyComponent` at any point where `h` is finite. -/
theorem penaltyComponent_toReal {h : H → EReal} {γ : ℝ} {g : Fin m → H → ℝ} {j : Fin m} {x : H}
    (htop : h x ≠ ⊤) (hbot : h x ≠ ⊥) :
    (penaltyComponent h γ g j x).toReal = (h x).toReal + γ * hinge (g j x) := by
  rw [penaltyComponent_def, ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe,
    EReal.toReal_coe]

/-- On the `j`-th feasible set `g j x ≤ 0`, `penaltyComponent` reduces to `h x`. -/
theorem penaltyComponent_eq_of_le_zero {h : H → EReal} {γ : ℝ} {g : Fin m → H → ℝ} {j : Fin m}
    {x : H} (hx : g j x ≤ 0) : penaltyComponent h γ g j x = h x := by
  rw [penaltyComponent_def, hinge_of_nonpos hx, mul_zero, EReal.coe_zero, add_zero]

/-- `penaltyAvg` never takes `⊥` when `h x ≠ ⊥`. -/
theorem penaltyAvg_ne_bot {h : H → EReal} {γ : ℝ} {g : Fin m → H → ℝ} {x : H} (hx : h x ≠ ⊥) :
    penaltyAvg h γ g x ≠ ⊥ := by
  rw [penaltyAvg_def]
  intro hbot
  exact (EReal.add_eq_bot_iff.1 hbot).elim hx (EReal.coe_ne_bot _)

/-- `penaltyAvg h γ g x ≠ ⊤` iff `h x ≠ ⊤`. -/
@[simp, grind =]
theorem penaltyAvg_ne_top_iff {h : H → EReal} {γ : ℝ} {g : Fin m → H → ℝ} {x : H} :
    penaltyAvg h γ g x ≠ ⊤ ↔ h x ≠ ⊤ := by
  rw [penaltyAvg_def]
  constructor
  · intro hne htop
    exact hne (by rw [htop, EReal.top_add_coe])
  · intro hne
    exact EReal.add_ne_top hne (EReal.coe_ne_top _)

/-- Real value of `penaltyAvg` at any point where `h` is finite. -/
theorem penaltyAvg_toReal {h : H → EReal} {γ : ℝ} {g : Fin m → H → ℝ} {x : H}
    (htop : h x ≠ ⊤) (hbot : h x ≠ ⊥) :
    (penaltyAvg h γ g x).toReal = (h x).toReal + (γ / (m : ℝ)) * ∑ j : Fin m, hinge (g j x) := by
  rw [penaltyAvg_def, ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe,
    EReal.toReal_coe]

/-- On `feasibleSet g`, `penaltyAvg` reduces to `h x`. -/
theorem penaltyAvg_eq_of_mem_feasibleSet {h : H → EReal} {γ : ℝ} {g : Fin m → H → ℝ} {x : H}
    (hx : x ∈ feasibleSet g) : penaltyAvg h γ g x = h x := by
  rw [mem_feasibleSet_iff] at hx
  have hsum : ∑ j : Fin m, hinge (g j x) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hinge_of_nonpos (hx j)
  rw [penaltyAvg_def, hsum, mul_zero, EReal.coe_zero, add_zero]

/-- On `feasibleSet g`, `penalizedObj` reduces to `(f x : EReal) + h x`. -/
theorem penalizedObj_eq_of_mem_feasibleSet {f : H → ℝ} {h : H → EReal} {γ : ℝ}
    {g : Fin m → H → ℝ} {x : H} (hx : x ∈ feasibleSet g) :
    penalizedObj f h γ g x = (f x : EReal) + h x := by
  rw [penalizedObj_def, penaltyAvg_eq_of_mem_feasibleSet hx]

/-- `penalizedObj` never takes `⊥` when `h x ≠ ⊥`. -/
theorem penalizedObj_ne_bot {f : H → ℝ} {h : H → EReal} {γ : ℝ} {g : Fin m → H → ℝ} {x : H}
    (hx : h x ≠ ⊥) : penalizedObj f h γ g x ≠ ⊥ := by
  rw [penalizedObj_def]
  intro hbot
  exact (EReal.add_eq_bot_iff.1 hbot).elim (EReal.coe_ne_bot _) (penaltyAvg_ne_bot hx)

/-- `penalizedObj f h γ g x ≠ ⊤` iff `h x ≠ ⊤`. -/
@[simp, grind =]
theorem penalizedObj_ne_top_iff {f : H → ℝ} {h : H → EReal} {γ : ℝ} {g : Fin m → H → ℝ} {x : H} :
    penalizedObj f h γ g x ≠ ⊤ ↔ h x ≠ ⊤ := by
  rw [penalizedObj_def]
  constructor
  · intro hne htop
    have havg : penaltyAvg h γ g x = ⊤ := by
      rw [penaltyAvg_def, htop, EReal.top_add_coe]
    exact hne (by rw [havg, EReal.coe_add_top])
  · intro hne
    exact EReal.add_ne_top (EReal.coe_ne_top _) (penaltyAvg_ne_top_iff.2 hne)

/-- If `h` is proper, then `penaltyComponent h γ g j` is proper. -/
theorem isProper_penaltyComponent {h : H → EReal} (hh : TauCeti.IsProper h) (γ : ℝ)
    (g : Fin m → H → ℝ) (j : Fin m) : TauCeti.IsProper (penaltyComponent h γ g j) := by
  refine TauCeti.isProper_iff.2 ⟨fun x ↦ penaltyComponent_ne_bot (hh.ne_bot x), ?_⟩
  obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
  exact ⟨x₀, penaltyComponent_ne_top_iff.2 hx₀⟩

end PenaltyDefs

private lemma le_coe_sub_of_add_coe_le {z : EReal} {r s : ℝ} (h : z + (r : EReal) ≤ (s : EReal)) :
    z ≤ ((s - r : ℝ) : EReal) := by
  rcases eq_or_ne z ⊥ with rfl | hbot
  · exact bot_le
  · have htop : z ≠ ⊤ := fun hz ↦ by
      rw [hz, EReal.top_add_coe] at h
      exact EReal.coe_ne_top s (top_le_iff.1 h)
    rw [← EReal.coe_toReal htop hbot] at h ⊢
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.2 (by linarith)

private lemma convex_epigraph_add_coe {H : Type*} [AddCommMonoid H] [Module ℝ H] {h : H → EReal}
    {ψ : H → ℝ} (hh : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hψ : ConvexOn ℝ univ ψ) :
    Convex ℝ {p : H × ℝ | h p.1 + (ψ p.1 : EReal) ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp hq ⊢
  have hp_sub : (p.1, p.2 - ψ p.1) ∈ {r : H × ℝ | h r.1 ≤ r.2} :=
    le_coe_sub_of_add_coe_le hp
  have hq_sub : (q.1, q.2 - ψ q.1) ∈ {r : H × ℝ | h r.1 ≤ r.2} :=
    le_coe_sub_of_add_coe_le hq
  have hcomb : h (a • p.1 + b • q.1) ≤ ((a * (p.2 - ψ p.1) + b * (q.2 - ψ q.1) : ℝ) : EReal) := by
    simpa only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using
      hh hp_sub hq_sub ha hb hab
  have hψ_comb : ψ (a • p.1 + b • q.1) ≤ a * ψ p.1 + b * ψ q.1 := by
    simpa only [smul_eq_mul] using hψ.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
  have hreal : a * (p.2 - ψ p.1) + b * (q.2 - ψ q.1) + ψ (a • p.1 + b • q.1) ≤
      a * p.2 + b * q.2 := by linarith
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
  exact (add_le_add hcomb (le_refl (ψ (a • p.1 + b • q.1) : EReal))).trans
    (by
      rw [← EReal.coe_add]
      exact EReal.coe_le_coe_iff.2 (by linarith))

private lemma lowerSemicontinuous_add_coe {H : Type*} [TopologicalSpace H] {h : H → EReal}
    {ψ : H → ℝ} (hh : LowerSemicontinuous h) (hbot : ∀ x, h x ≠ ⊥) (hψ : Continuous ψ) :
    LowerSemicontinuous (fun x ↦ h x + (ψ x : EReal)) := by
  intro x y hy
  obtain ⟨r, hyr, hrlt⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  dsimp only at hrlt
  have hrlt' : ((r - ψ x : ℝ) : EReal) < h x := by
    rcases eq_or_ne (h x) ⊤ with htop | htop
    · rw [htop]; exact EReal.coe_lt_top _
    · rw [← EReal.coe_toReal htop (hbot x), ← EReal.coe_add, EReal.coe_lt_coe_iff] at hrlt
      rw [← EReal.coe_toReal htop (hbot x), EReal.coe_lt_coe_iff]; linarith
  obtain ⟨s, hs1, hs2⟩ := EReal.lt_iff_exists_real_btwn.1 hrlt'
  have hs1' : r - ψ x < s := EReal.coe_lt_coe_iff.1 hs1
  have hU : ∀ᶠ z in 𝓝 x, (s : EReal) < h z := hh x s hs2
  have hV : ∀ᶠ z in 𝓝 x, r - s < ψ z :=
    (hψ.continuousAt.tendsto.eventually (Ioi_mem_nhds (by linarith : r - s < ψ x)))
  filter_upwards [hU, hV] with z hzU hzV
  refine hyr.trans_le ?_
  have hadd : ((s + (r - s) : ℝ) : EReal) ≤ h z + (ψ z : EReal) := by
    rw [EReal.coe_add]
    exact add_le_add hzU.le (EReal.coe_le_coe_iff.2 hzV.le)
  simpa only [add_sub_cancel] using hadd

section PenaltyRegularity

variable {H : Type*} {m : ℕ}

/-- When `h` has convex real epigraph, `0 ≤ γ`, and `g j` is convex on `Set.univ`,
`penaltyComponent h γ g j` has convex real epigraph. -/
theorem convex_epigraph_penaltyComponent [AddCommMonoid H] [Module ℝ H] {h : H → EReal} {γ : ℝ}
    {g : Fin m → H → ℝ} {j : Fin m} (hh : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hγ : 0 ≤ γ)
    (hg : ConvexOn ℝ univ (g j)) :
    Convex ℝ {p : H × ℝ | penaltyComponent h γ g j p.1 ≤ p.2} := by
  have hψ : ConvexOn ℝ univ (fun x ↦ γ * hinge (g j x)) :=
    (convexOn_hinge_comp hg).smul hγ
  have heq : {p : H × ℝ | penaltyComponent h γ g j p.1 ≤ p.2} =
      {p : H × ℝ | h p.1 + ((γ * hinge (g j p.1) : ℝ) : EReal) ≤ p.2} := by
    ext p
    simp [penaltyComponent_def]
  rw [heq]
  exact convex_epigraph_add_coe hh hψ

/-- When `h` is lower semicontinuous and never `⊥`, and `g j` is continuous,
`penaltyComponent h γ g j` is lower semicontinuous. -/
theorem lowerSemicontinuous_penaltyComponent [TopologicalSpace H] {h : H → EReal} {γ : ℝ}
    {g : Fin m → H → ℝ} {j : Fin m} (hh : LowerSemicontinuous h) (hbot : ∀ x, h x ≠ ⊥)
    (hg : Continuous (g j)) : LowerSemicontinuous (penaltyComponent h γ g j) := by
  have hψ : Continuous (fun x ↦ γ * hinge (g j x)) :=
    continuous_const.mul (continuous_hinge.comp hg)
  have heq : penaltyComponent h γ g j = fun x ↦ h x + ((γ * hinge (g j x) : ℝ) : EReal) :=
    funext (penaltyComponent_def h γ g j)
  rw [heq]
  exact lowerSemicontinuous_add_coe hh hbot hψ

end PenaltyRegularity

section LinearizedPenalty

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}

/-- Linearization of the `j`-th constraint `g_j` at base point `x`, evaluated at `u`:
`g̃_j(u, x) := g_j(x) + ⟪∇g_j(x), u - x⟫_ℝ`. -/
def linearizedConstraint (g : Fin m → H → ℝ) (dg : Fin m → H → H) (j : Fin m) (u x : H) : ℝ :=
  g j x + ⟪dg j x, u - x⟫_ℝ

/-- Defining formula for `linearizedConstraint`. -/
theorem linearizedConstraint_def (g : Fin m → H → ℝ) (dg : Fin m → H → H) (j : Fin m)
    (u x : H) : linearizedConstraint g dg j u x = g j x + ⟪dg j x, u - x⟫_ℝ := rfl

/-- Evaluating `linearizedConstraint` at the base point recovers `g j x`. -/
@[simp, grind =]
theorem linearizedConstraint_self (g : Fin m → H → ℝ) (dg : Fin m → H → H) (j : Fin m) (x : H) :
    linearizedConstraint g dg j x x = g j x := by
  simp [linearizedConstraint_def]

/-- The partially linearized hinge penalty
`φ̃_j(u, x) := h(u) + γ [g̃_j(u, x)]_+` in `EReal` (in `u` for fixed base point `x`). -/
def linearizedPenalty (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (j : Fin m) (x u : H) : EReal :=
  h u + ((γ * hinge (linearizedConstraint g dg j u x) : ℝ) : EReal)

/-- Defining formula for `linearizedPenalty`. -/
theorem linearizedPenalty_def (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (j : Fin m) (x u : H) :
    linearizedPenalty h γ g dg j x u =
      h u + ((γ * hinge (linearizedConstraint g dg j u x) : ℝ) : EReal) := rfl

/-- At `u = x`, `linearizedPenalty` agrees with `penaltyComponent`. -/
@[simp, grind =]
theorem linearizedPenalty_self (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (j : Fin m) (x : H) : linearizedPenalty h γ g dg j x x = penaltyComponent h γ g j x := by
  simp [linearizedPenalty_def, penaltyComponent_def]

/-- The hinge-proximal update `prox_{η φ̃_j(·, x)}(z)` via `TauCeti.proximalMap`. -/
def hingeProxStep (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (j : Fin m) (η : ℝ≥0) (x z : H) : H :=
  TauCeti.proximalMap (linearizedPenalty h γ g dg j x) η z

/-- Defining formula for `hingeProxStep`. -/
theorem hingeProxStep_def (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (j : Fin m) (η : ℝ≥0) (x z : H) :
    hingeProxStep h γ g dg j η x z =
      TauCeti.proximalMap (linearizedPenalty h γ g dg j x) η z := rfl

/-- `linearizedPenalty` never takes `⊥` when `h u ≠ ⊥`. -/
theorem linearizedPenalty_ne_bot {h : H → EReal} {γ : ℝ} {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    {j : Fin m} {x u : H} (hu : h u ≠ ⊥) : linearizedPenalty h γ g dg j x u ≠ ⊥ := by
  rw [linearizedPenalty_def]
  intro hbot
  exact (EReal.add_eq_bot_iff.1 hbot).elim hu (EReal.coe_ne_bot _)

/-- `linearizedPenalty h γ g dg j x u ≠ ⊤` iff `h u ≠ ⊤`. -/
@[simp, grind =]
theorem linearizedPenalty_ne_top_iff {h : H → EReal} {γ : ℝ} {g : Fin m → H → ℝ}
    {dg : Fin m → H → H} {j : Fin m} {x u : H} :
    linearizedPenalty h γ g dg j x u ≠ ⊤ ↔ h u ≠ ⊤ := by
  rw [linearizedPenalty_def]
  constructor
  · intro hne htop
    exact hne (by rw [htop, EReal.top_add_coe])
  · intro hne
    exact EReal.add_ne_top hne (EReal.coe_ne_top _)

/-- Real value of `linearizedPenalty` at any point where `h` is finite. -/
theorem linearizedPenalty_toReal {h : H → EReal} {γ : ℝ} {g : Fin m → H → ℝ}
    {dg : Fin m → H → H} {j : Fin m} {x u : H} (htop : h u ≠ ⊤) (hbot : h u ≠ ⊥) :
    (linearizedPenalty h γ g dg j x u).toReal =
      (h u).toReal + γ * hinge (linearizedConstraint g dg j u x) := by
  rw [linearizedPenalty_def, ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe,
    EReal.toReal_coe]

/-- If `h` is proper, then `u ↦ linearizedPenalty h γ g dg j x u` is proper. -/
theorem isProper_linearizedPenalty {h : H → EReal} (hh : TauCeti.IsProper h) (γ : ℝ)
    (g : Fin m → H → ℝ) (dg : Fin m → H → H) (j : Fin m) (x : H) :
    TauCeti.IsProper (linearizedPenalty h γ g dg j x) := by
  refine TauCeti.isProper_iff.2 ⟨fun u ↦ linearizedPenalty_ne_bot (hh.ne_bot u), ?_⟩
  obtain ⟨u₀, hu₀⟩ := hh.exists_ne_top
  exact ⟨u₀, linearizedPenalty_ne_top_iff.2 hu₀⟩

/-- The affine map `u ↦ linearizedConstraint g dg j u x` is convex on `Set.univ`. -/
theorem convexOn_linearizedConstraint (g : Fin m → H → ℝ) (dg : Fin m → H → H) (j : Fin m)
    (x : H) : ConvexOn ℝ univ (fun u ↦ linearizedConstraint g dg j u x) := by
  refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
  have hsub : a • u + b • v - x = a • (u - x) + b • (v - x) := by
    calc a • u + b • v - x = a • u + b • v - (a + b) • x := by rw [hab, one_smul]
      _ = a • (u - x) + b • (v - x) := by rw [add_smul, smul_sub, smul_sub]; abel
  simp only [linearizedConstraint_def, hsub, inner_add_right, real_inner_smul_right, smul_eq_mul]
  have h1 : g j x = (a + b) * g j x := by rw [hab, one_mul]
  linarith

/-- If `h` has convex real epigraph and `0 ≤ γ`, then `u ↦ linearizedPenalty h γ g dg j x u` has
convex real epigraph. -/
theorem convex_epigraph_linearizedPenalty {h : H → EReal} {γ : ℝ} (g : Fin m → H → ℝ)
    (dg : Fin m → H → H) (j : Fin m) (x : H)
    (hh : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hγ : 0 ≤ γ) :
    Convex ℝ {p : H × ℝ | linearizedPenalty h γ g dg j x p.1 ≤ p.2} := by
  have hψ : ConvexOn ℝ univ (fun u ↦ γ * hinge (linearizedConstraint g dg j u x)) :=
    (convexOn_hinge_comp (convexOn_linearizedConstraint g dg j x)).smul hγ
  have heq : {p : H × ℝ | linearizedPenalty h γ g dg j x p.1 ≤ p.2} =
      {p : H × ℝ |
        h p.1 + ((γ * hinge (linearizedConstraint g dg j p.1 x) : ℝ) : EReal) ≤ p.2} := by
    ext p
    simp [linearizedPenalty_def]
  rw [heq]
  exact convex_epigraph_add_coe hh hψ

/-- If `h` is lower semicontinuous and never `⊥`, then `u ↦ linearizedPenalty h γ g dg j x u` is
lower semicontinuous. -/
theorem lowerSemicontinuous_linearizedPenalty {h : H → EReal} (γ : ℝ) (g : Fin m → H → ℝ)
    (dg : Fin m → H → H) (j : Fin m) (x : H)
    (hh : LowerSemicontinuous h) (hbot : ∀ u, h u ≠ ⊥) :
    LowerSemicontinuous (linearizedPenalty h γ g dg j x) := by
  have hlin : Continuous (fun u ↦ linearizedConstraint g dg j u x) :=
    continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))
  have hψ : Continuous (fun u ↦ γ * hinge (linearizedConstraint g dg j u x)) :=
    continuous_const.mul (continuous_hinge.comp hlin)
  have heq : linearizedPenalty h γ g dg j x =
      fun u ↦ h u + ((γ * hinge (linearizedConstraint g dg j u x) : ℝ) : EReal) :=
    funext (linearizedPenalty_def h γ g dg j x)
  rw [heq]
  exact lowerSemicontinuous_add_coe hh hbot hψ

/-- First-order convexity lower bound: `g̃_j(u, x) ≤ g_j(u)` when `g_j` is convex and has
gradient `dg j x` at `x`. -/
theorem linearizedConstraint_le_of_convexOn {g : Fin m → H → ℝ} {dg : Fin m → H → H} {j : Fin m}
    (hg : ConvexOn ℝ univ (g j)) {x : H} (hd : HasFDerivAt (g j) (innerSL ℝ (dg j x)) x)
    (u : H) : linearizedConstraint g dg j u x ≤ g j u := by
  simpa only [linearizedConstraint_def] using hg.add_inner_le_of_hasFDerivAt hd u

/-- Quadratic smoothness upper bound through the hinge:
`[g_j(u)]_+ ≤ [g̃_j(u, x)]_+ + (Lg / 2) * ‖u - x‖ ^ 2` when `g_j` is `Lg`-smooth. -/
theorem hinge_le_hinge_linearizedConstraint_add {Lg : ℝ} {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    {j : Fin m} (hsmooth : TauCeti.HasLipschitzGrad Lg (g j) (dg j)) (u x : H) :
    hinge (g j u) ≤ hinge (linearizedConstraint g dg j u x) + Lg / 2 * ‖u - x‖ ^ 2 := by
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x u
  have hnonneg : 0 ≤ Lg / 2 * ‖u - x‖ ^ 2 :=
    mul_nonneg (div_nonneg hsmooth.nonneg (by norm_num)) (sq_nonneg _)
  exact (hinge_mono hdesc).trans (hinge_add_nonneg_le _ hnonneg)

/-- For convex differentiable `g_j` and `0 ≤ γ`, the linearized penalty majorizes from below:
`φ̃_j(u, x) ≤ φ_j(u)`. -/
theorem linearizedPenalty_le_penaltyComponent {h : H → EReal} {γ : ℝ} {g : Fin m → H → ℝ}
    {dg : Fin m → H → H} {j : Fin m} (hγ : 0 ≤ γ) (hg : ConvexOn ℝ univ (g j))
    {x : H} (hd : HasFDerivAt (g j) (innerSL ℝ (dg j x)) x) (u : H) :
    linearizedPenalty h γ g dg j x u ≤ penaltyComponent h γ g j u := by
  rw [linearizedPenalty_def, penaltyComponent_def]
  exact add_le_add_right (EReal.coe_le_coe_iff.2
    (mul_le_mul_of_nonneg_left (hinge_mono (linearizedConstraint_le_of_convexOn hg hd u)) hγ)) _

/-- For `Lg`-smooth `g_j` and `0 ≤ γ`, the exact penalty exceeds the linearized penalty by at most
`γ * (Lg / 2) * ‖u - x‖ ^ 2`. -/
theorem penaltyComponent_le_linearizedPenalty_add {h : H → EReal} {γ Lg : ℝ}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {j : Fin m} (hγ : 0 ≤ γ)
    (hsmooth : TauCeti.HasLipschitzGrad Lg (g j) (dg j)) (u x : H) :
    penaltyComponent h γ g j u ≤
      linearizedPenalty h γ g dg j x u + ((γ * (Lg / 2) * ‖u - x‖ ^ 2 : ℝ) : EReal) := by
  rw [penaltyComponent_def, linearizedPenalty_def, add_assoc, ← EReal.coe_add]
  refine add_le_add_right (EReal.coe_le_coe_iff.2 ?_) _
  have h := mul_le_mul_of_nonneg_left (hinge_le_hinge_linearizedConstraint_add hsmooth u x) hγ
  linarith

/-- On a Hilbert space `H`, `hingeProxStep` lies in the Moreau–Yosida resolvent of the linearized
penalty functional. -/
theorem hingeProxStep_mem_moreauYosidaResolvent [CompleteSpace H] {h : H → EReal} {γ : ℝ}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {j : Fin m} {η : ℝ≥0}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hγ : 0 ≤ γ) (hη : 0 < η) (x z : H) :
    hingeProxStep h γ g dg j η x z ∈
      TauCeti.moreauYosidaResolvent (linearizedPenalty h γ g dg j x) η z := by
  rw [hingeProxStep_def]
  exact TauCeti.proximalMap_mem_moreauYosidaResolvent
    (isProper_linearizedPenalty hh_prop γ g dg j x)
    (convex_epigraph_linearizedPenalty g dg j x hh_conv hγ)
    (lowerSemicontinuous_linearizedPenalty γ g dg j x hh_lsc hh_prop.ne_bot) hη z

/-- On a Hilbert space `H`, `h` is finite (not `⊤`) at `hingeProxStep h γ g dg j η x z`. -/
theorem h_hingeProxStep_ne_top [CompleteSpace H] {h : H → EReal} {γ : ℝ}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {j : Fin m} {η : ℝ≥0}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hγ : 0 ≤ γ) (hη : 0 < η) (x z : H) :
    h (hingeProxStep h γ g dg j η x z) ≠ ⊤ := by
  have htop := TauCeti.apply_proximalMap_ne_top
    (isProper_linearizedPenalty hh_prop γ g dg j x)
    (convex_epigraph_linearizedPenalty g dg j x hh_conv hγ)
    (lowerSemicontinuous_linearizedPenalty γ g dg j x hh_lsc hh_prop.ne_bot) hη z
  rw [← hingeProxStep_def, linearizedPenalty_ne_top_iff] at htop
  exact htop

/-- On a Hilbert space `H`, `penaltyComponent h γ g j` is finite (not `⊤`) at
`hingeProxStep h γ g dg j η x z`. -/
theorem penaltyComponent_hingeProxStep_ne_top [CompleteSpace H] {h : H → EReal} {γ : ℝ}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {j : Fin m} {η : ℝ≥0}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hγ : 0 ≤ γ) (hη : 0 < η) (x z : H) :
    penaltyComponent h γ g j (hingeProxStep h γ g dg j η x z) ≠ ⊤ :=
  penaltyComponent_ne_top_iff.2 (h_hingeProxStep_ne_top hh_prop hh_conv hh_lsc hγ hη x z)

/-! ### Section 3: Hinge-Proximal Three-Point Inequality -/

/-- **Hinge-proximal three-point inequality:** on a real Hilbert space `H`, for a proper, closed,
convex regularizer `h`, nonnegative penalty `γ`, positive step `η`, convex `Lg`-smooth constraint
`g j` with gradient `dg j`, reference point `xRef` in the effective domain of `h`, and
`w = hingeProxStep h γ g dg j η x z`:
`‖w - xRef‖ ^ 2 ≤ ‖x - xRef‖ ^ 2 - (1 - η * γ * Lg) * ‖w - x‖ ^ 2 + 2 * ⟪x - z, xRef - w⟫_ℝ +
  2 * η * ((penaltyComponent h γ g j xRef).toReal - (penaltyComponent h γ g j w).toReal)`. -/
theorem hingeProx_three_point_ineq [CompleteSpace H] {h : H → EReal} {γ Lg : ℝ}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {j : Fin m} {η : ℝ≥0}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hg_conv : ConvexOn ℝ univ (g j)) (hg_smooth : TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {xRef : H} (hxRef : h xRef ≠ ⊤) (x z : H) :
    let w := hingeProxStep h γ g dg j η x z
    ‖w - xRef‖ ^ 2 ≤
      ‖x - xRef‖ ^ 2 - (1 - (η : ℝ) * γ * Lg) * ‖w - x‖ ^ 2 +
        2 * ⟪x - z, xRef - w⟫_ℝ +
        2 * (η : ℝ) *
          ((penaltyComponent h γ g j xRef).toReal - (penaltyComponent h γ g j w).toReal) := by
  intro w
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hprop := isProper_linearizedPenalty hh_prop γ g dg j x
  have hconv := convex_epigraph_linearizedPenalty g dg j x hh_conv hγ
  have hmem := hingeProxStep_mem_moreauYosidaResolvent (m := m) (g := g) (dg := dg) (j := j)
    hh_prop hh_conv hh_lsc hγ hη x z
  have hprox := TauCeti.apply_add_add_le_apply_add_of_mem_moreauYosidaResolvent
    hprop hconv hη hmem xRef
  have hw_top : h w ≠ ⊤ := h_hingeProxStep_ne_top hh_prop hh_conv hh_lsc hγ hη x z
  have hw_bot : h w ≠ ⊥ := hh_prop.ne_bot w
  have hxRef_bot : h xRef ≠ ⊥ := hh_prop.ne_bot xRef
  have hlin_w_top : linearizedPenalty h γ g dg j x w ≠ ⊤ :=
    linearizedPenalty_ne_top_iff.2 hw_top
  have hlin_xRef_top : linearizedPenalty h γ g dg j x xRef ≠ ⊤ :=
    linearizedPenalty_ne_top_iff.2 hxRef
  rw [← EReal.coe_toReal hlin_w_top (hprop.ne_bot w),
    ← EReal.coe_toReal hlin_xRef_top (hprop.ne_bot xRef),
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hprox
  have hmul : 2 * (η : ℝ) * (linearizedPenalty h γ g dg j x w).toReal +
      ‖z - w‖ ^ 2 + ‖xRef - w‖ ^ 2 ≤
      2 * (η : ℝ) * (linearizedPenalty h γ g dg j x xRef).toReal + ‖z - xRef‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hprox (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ))
    have hne : (2 : ℝ) * (η : ℝ) ≠ 0 := by positivity
    have hsimp1 : 2 * (η : ℝ) * ((linearizedPenalty h γ g dg j x w).toReal +
        ‖z - w‖ ^ 2 / (2 * (η : ℝ)) + ‖xRef - w‖ ^ 2 / (2 * (η : ℝ))) =
        2 * (η : ℝ) * (linearizedPenalty h γ g dg j x w).toReal +
          ‖z - w‖ ^ 2 + ‖xRef - w‖ ^ 2 := by field_simp [hne]
    have hsimp2 : 2 * (η : ℝ) * ((linearizedPenalty h γ g dg j x xRef).toReal +
        ‖z - xRef‖ ^ 2 / (2 * (η : ℝ))) =
        2 * (η : ℝ) * (linearizedPenalty h γ g dg j x xRef).toReal + ‖z - xRef‖ ^ 2 := by
      field_simp [hne]
    linarith
  have hnorm_zw : ‖z - w‖ ^ 2 = ‖w - x‖ ^ 2 + 2 * ⟪w - x, x - z⟫_ℝ + ‖x - z‖ ^ 2 := by
    rw [norm_sub_rev z w, show w - z = (w - x) + (x - z) by abel, norm_add_sq_real]
  have hnorm_zx : ‖z - xRef‖ ^ 2 = ‖x - xRef‖ ^ 2 + 2 * ⟪xRef - x, x - z⟫_ℝ + ‖x - z‖ ^ 2 := by
    rw [norm_sub_rev z xRef, show xRef - z = (xRef - x) + (x - z) by abel, norm_add_sq_real,
      norm_sub_rev xRef x]
  have hinner_diff : ⟪xRef - x, x - z⟫_ℝ - ⟪w - x, x - z⟫_ℝ = ⟪x - z, xRef - w⟫_ℝ := by
    rw [← inner_sub_left, show (xRef - x) - (w - x) = xRef - w by abel, real_inner_comm]
  have hlin_xRef_le : (linearizedPenalty h γ g dg j x xRef).toReal ≤
      (penaltyComponent h γ g j xRef).toReal := by
    rw [linearizedPenalty_toReal hxRef hxRef_bot, penaltyComponent_toReal hxRef hxRef_bot]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (hinge_mono (linearizedConstraint_le_of_convexOn hg_conv (hg_smooth.hasFDerivAt x) xRef))
      hγ) _
  have hpen_w_le : (penaltyComponent h γ g j w).toReal ≤
      (linearizedPenalty h γ g dg j x w).toReal + γ * (Lg / 2) * ‖w - x‖ ^ 2 := by
    rw [penaltyComponent_toReal hw_top hw_bot, linearizedPenalty_toReal hw_top hw_bot]
    have hsm := mul_le_mul_of_nonneg_left
      (hinge_le_hinge_linearizedConstraint_add hg_smooth w x) hγ
    linarith
  rw [norm_sub_rev xRef w] at hmul
  nlinarith

end LinearizedPenalty

/-! ### Section 4: Basic Inequalities, Extended Cocoercivity, and Counterexample -/

section BasicInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weighted Young inequality for inner products: for `0 < ε`,
`⟪u, v⟫_ℝ ≤ (ε / 2) * ‖u‖ ^ 2 + (1 / (2 * ε)) * ‖v‖ ^ 2`. -/
theorem inner_le_young (u v : H) {ε : ℝ} (hε : 0 < ε) :
    ⟪u, v⟫_ℝ ≤ ε / 2 * ‖u‖ ^ 2 + 1 / (2 * ε) * ‖v‖ ^ 2 := by
  have hsq : 0 ≤ ‖ε • u - v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hε.le, real_inner_smul_left, mul_pow] at hsq
  have hmul : 2 * ε * ⟪u, v⟫_ℝ ≤ ε ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 := by linarith
  have h2ε : 0 < 2 * ε := by positivity
  have hdiv := div_le_div_of_nonneg_right hmul h2ε.le
  have hne : ε ≠ 0 := hε.ne'
  have hlhs : 2 * ε * ⟪u, v⟫_ℝ / (2 * ε) = ⟪u, v⟫_ℝ := by field_simp [hne]
  have hrhs : (ε ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2) / (2 * ε) =
      ε / 2 * ‖u‖ ^ 2 + 1 / (2 * ε) * ‖v‖ ^ 2 := by field_simp [hne]
  linarith

/-- Weighted Young inequality for squared norms: for `0 < ε`,
`‖u + v‖ ^ 2 ≤ (1 + 1 / ε) * ‖u‖ ^ 2 + (1 + ε) * ‖v‖ ^ 2`. -/
theorem norm_add_sq_le_young (u v : H) {ε : ℝ} (hε : 0 < ε) :
    ‖u + v‖ ^ 2 ≤ (1 + 1 / ε) * ‖u‖ ^ 2 + (1 + ε) * ‖v‖ ^ 2 := by
  have hy := inner_le_young v u hε
  rw [norm_add_sq_real, real_inner_comm]
  have hne : ε ≠ 0 := hε.ne'
  have h1 : 2 * (ε / 2 * ‖v‖ ^ 2 + 1 / (2 * ε) * ‖u‖ ^ 2) =
      ε * ‖v‖ ^ 2 + 1 / ε * ‖u‖ ^ 2 := by field_simp [hne]
  linarith

/-- Symmetric Young inequality for squared norms: `‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2`. -/
theorem norm_add_sq_le_two_mul (u v : H) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hy := norm_add_sq_le_young u v zero_lt_one
  norm_num at hy
  exact hy

omit [InnerProductSpace ℝ H] in
/-- Cauchy–Schwarz bound for the squared norm of a finite sum:
`‖∑ i ∈ s, v i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖v i‖ ^ 2`. -/
theorem norm_finset_sum_sq_le {ι : Type*} (s : Finset ι) (v : ι → H) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, v i‖ ≤ ∑ i ∈ s, ‖v i‖ := norm_sum_le s v
  have h2 : (∑ i ∈ s, ‖v i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖v i‖)
    simpa [Finset.sum_const, nsmul_eq_mul] using hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- **Extended cocoercivity** for a `μ`-strongly convex and `L`-smooth function:
`(μ * L) / (μ + L) * ‖x - y‖ ^ 2 + 1 / (μ + L) * ‖df x - df y‖ ^ 2 ≤ ⟪df x - df y, x - y⟫_ℝ`. -/
theorem extended_cocoercivity {μ L : ℝ} {f : H → ℝ} {df : H → H}
    (hμ : 0 < μ) (hL : 0 < L) (hstrong : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f df) (x y : H) :
    (μ * L) / (μ + L) * ‖x - y‖ ^ 2 + 1 / (μ + L) * ‖df x - df y‖ ^ 2 ≤
      ⟪df x - df y, x - y⟫_ℝ :=
  TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad hμ hL hstrong hsmooth x y

/-- **Aggregate strong-convexity and componentwise smoothness interpolation:** if `p : PMF ι` is a
probability distribution on a finite type `ι`, each `f i` is convex and `Lf`-smooth with gradient
`df i`, and the expected objective `x ↦ ∑ i, (p i).toReal * f i x` is `μ`-strongly convex on
`Set.univ`, then for any `θ ∈ [0, 1]` and `x, y : H`,
`θ * μ * ‖x - y‖ ^ 2 + ((1 - θ) / Lf) * ∑ i, (p i).toReal * ‖df i x - df i y‖ ^ 2 ≤
  ∑ i, (p i).toReal * ⟪df i x - df i y, x - y⟫_ℝ`. -/
theorem aggregate_strongConvex_smooth_interpolation {ι : Type*} [Fintype ι] (p : PMF ι)
    {μ Lf : ℝ} {f : ι → H → ℝ} {df : ι → H → H}
    (hLf : 0 < Lf) (hf_conv : ∀ i, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hstrong : StrongConvexOn univ μ (fun z ↦ ∑ i : ι, (p i).toReal * f i z))
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (x y : H) :
    θ * μ * ‖x - y‖ ^ 2 + ((1 - θ) / Lf) * ∑ i : ι, (p i).toReal * ‖df i x - df i y‖ ^ 2 ≤
      ∑ i : ι, (p i).toReal * ⟪df i x - df i y, x - y⟫_ℝ := by
  have hderiv : ∀ z : H,
      HasFDerivAt (fun u ↦ ∑ i : ι, (p i).toReal * f i u)
        (innerSL ℝ (∑ i : ι, (p i).toReal • df i z)) z := fun z ↦ by
    have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      ((hf_smooth i).hasFDerivAt z).const_mul (p i).toReal
    refine hsum.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, sum_inner, real_inner_smul_left]
  have hmono : μ * ‖x - y‖ ^ 2 ≤ ∑ i : ι, (p i).toReal * ⟪df i x - df i y, x - y⟫_ℝ := by
    have h := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hstrong hderiv x y
    have hrew : ⟪∑ i : ι, (p i).toReal • df i x - ∑ i : ι, (p i).toReal • df i y, x - y⟫_ℝ =
        ∑ i : ι, (p i).toReal * ⟪df i x - df i y, x - y⟫_ℝ := by
      rw [← Finset.sum_sub_distrib, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← smul_sub, real_inner_smul_left]
    linarith
  have hcoco : (1 / Lf) * ∑ i : ι, (p i).toReal * ‖df i x - df i y‖ ^ 2 ≤
      ∑ i : ι, (p i).toReal * ⟪df i x - df i y, x - y⟫_ℝ := by
    have hsum : ∑ i : ι, (p i).toReal * ‖df i x - df i y‖ ^ 2 ≤
        Lf * ∑ i : ι, (p i).toReal * ⟪df i x - df i y, x - y⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hLf (hf_conv i)
        (hf_smooth i).hasFDerivAt (hf_smooth i).apply_le_add_inner_add_div_norm_sq x y
      have hmul := mul_le_mul_of_nonneg_left hbh (ENNReal.toReal_nonneg : 0 ≤ (p i).toReal)
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.2 hLf.le)
    rwa [← mul_assoc, one_div_mul_cancel hLf.ne', one_mul] at hdiv
  have h1 := mul_le_mul_of_nonneg_left hmono hθ.1
  have h2 := mul_le_mul_of_nonneg_left hcoco (sub_nonneg.2 hθ.2)
  calc θ * μ * ‖x - y‖ ^ 2 +
        ((1 - θ) / Lf) * ∑ i : ι, (p i).toReal * ‖df i x - df i y‖ ^ 2
      = θ * (μ * ‖x - y‖ ^ 2) +
          (1 - θ) * ((1 / Lf) * ∑ i : ι, (p i).toReal * ‖df i x - df i y‖ ^ 2) := by
        ring
    _ ≤ θ * ∑ i : ι, (p i).toReal * ⟪df i x - df i y, x - y⟫_ℝ +
          (1 - θ) * ∑ i : ι, (p i).toReal * ⟪df i x - df i y, x - y⟫_ℝ := add_le_add h1 h2
    _ = ∑ i : ι, (p i).toReal * ⟪df i x - df i y, x - y⟫_ℝ := by ring

/-- **Counterexample to expected extended cocoercivity under aggregate-only strong convexity:**
for `f 0 x = x ^ 2` and `f 1 x = 0` on `ℝ`, both components are convex and `2`-smooth and their
uniform average `TauCeti.finiteSumObj f` is `1`-strongly convex on `Set.univ`, yet the averaged
extended cocoercivity inequality with `μ = 1, L = 2` fails strictly at `x = 1, y = 0`. -/
theorem not_expected_extended_cocoercivity_of_aggregate_strongConvexOn :
    ∃ (f : Fin 2 → ℝ → ℝ) (df : Fin 2 → ℝ → ℝ),
      (∀ i, ConvexOn ℝ univ (f i)) ∧
      (∀ i, TauCeti.HasLipschitzGrad 2 (f i) (df i)) ∧
      StrongConvexOn univ 1 (TauCeti.finiteSumObj f) ∧
      (2 : ℝ)⁻¹ * ∑ i : Fin 2, ⟪df i 1 - df i 0, (1 : ℝ) - 0⟫_ℝ <
        (1 * 2) / (1 + 2) * ‖(1 : ℝ) - 0‖ ^ 2 +
          1 / (1 + 2) * ((2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖df i 1 - df i 0‖ ^ 2) := by
  let f : Fin 2 → ℝ → ℝ := fun i x ↦ if i.val = 0 then x ^ 2 else 0
  let df : Fin 2 → ℝ → ℝ := fun i x ↦ if i.val = 0 then 2 * x else 0
  refine ⟨f, df, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · have hsc : StrongConvexOn univ (2 : ℝ) (fun x : ℝ ↦ (2 : ℝ) / 2 * ‖x‖ ^ 2) :=
        TauCeti.strongConvexOn_half_mul_norm_sq (E := ℝ) 2
      have hconv0 : ConvexOn ℝ univ (fun x : ℝ ↦ (2 : ℝ) / 2 * ‖x‖ ^ 2) :=
        strongConvexOn_zero.1 (hsc.mono (by norm_num))
      simpa [f, Real.norm_eq_abs, sq_abs] using hconv0
    · simpa [f] using convexOn_const (0 : ℝ) convex_univ
  · intro i
    fin_cases i
    · refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
      · have hsq : HasFDerivAt (fun z : ℝ ↦ z ^ 2) (innerSL ℝ (2 * x)) x := by
          have h0 := ((TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)).hasFDerivAt x).const_mul 2
          have heq : (fun z : ℝ ↦ 2 * (‖z‖ ^ 2 / 2)) = (fun z : ℝ ↦ z ^ 2) := by
            ext z
            simp [Real.norm_eq_abs]
            ring
          rw [heq] at h0
          refine h0.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
          simp [mul_comm]
        simpa [f, df] using hsq
      · simp only [df, ↓reduceIte, Real.norm_eq_abs]
        rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    · refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
      · have hd : HasFDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (0 : ℝ →L[ℝ] ℝ) x := hasFDerivAt_const 0 x
        refine hd.congr_fderiv ?_
        exact ContinuousLinearMap.ext_ring (by simp [df])
      · simp [df]
  · have havg : TauCeti.finiteSumObj f = fun x : ℝ ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2 := by
      ext x
      simp [TauCeti.finiteSumObj_def, f, Real.norm_eq_abs, sq_abs]
    rw [havg]
    exact TauCeti.strongConvexOn_half_mul_norm_sq (E := ℝ) 1
  · norm_num [f, df, Fin.sum_univ_two]

end BasicInequalities

/-! ### Section 5: Product PMFs, Finite i.i.d. Product Measures, and Variance Bounds -/

section ProductPMF

/-- Real weight of `p.prod q` at `(a, b)` equals `(p a).toReal * (q b).toReal`. -/
theorem pmf_prod_apply_toReal {α β : Type*} (p : PMF α) (q : PMF β) (ab : α × β) :
    (p.prod q ab).toReal = (p ab.1).toReal * (q ab.2).toReal := by
  rw [PMF.prod_apply, ENNReal.toReal_mul]

/-- Fubini summation identity for `PMF.prod` on finite types. -/
theorem sum_pmf_prod_toReal {α β : Type*} [Fintype α] [Fintype β] {E : Type*}
    [AddCommMonoid E] [Module ℝ E] (p : PMF α) (q : PMF β) (φ : α × β → E) :
    ∑ ab : α × β, (p.prod q ab).toReal • φ ab =
      ∑ a : α, (p a).toReal • ∑ b : β, (q b).toReal • φ (a, b) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [pmf_prod_apply_toReal, mul_smul]

/-- Real weight of `PMF.uniformFintype (Fin k)` at any `j : Fin k` is `(k : ℝ)⁻¹`. -/
theorem uniformFintype_fin_apply_toReal {k : ℕ} [Nonempty (Fin k)] (j : Fin k) :
    (PMF.uniformFintype (Fin k) j).toReal = (k : ℝ)⁻¹ := by
  rw [PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]

end ProductPMF

section ProductMeasureHelpers

private lemma prod_pmf_ne_top {α : Type*} (p : PMF α) {T : ℕ} (ω : Fin T → α) :
    (∏ t : Fin T, p (ω t)) ≠ ∞ :=
  ENNReal.prod_ne_top fun t _ ↦ p.apply_ne_top (ω t)

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Finite i.i.d. product measure `Measure.pi (fun _ : Fin T ↦ p.toMeasure)` expressed explicitly
as a finite weighted sum of Dirac masses over realizations `ω : Fin T → α`. -/
theorem measure_pi_toMeasure_eq_sum_dirac {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) (T : ℕ) :
    Measure.pi (fun _ : Fin T ↦ p.toMeasure) =
      ∑ ω : Fin T → α, (∏ t : Fin T, p (ω t)) • Measure.dirac ω := by
  classical
  refine Measure.ext_of_singleton fun ω₀ ↦ ?_
  rw [Measure.pi_singleton, finset_sum_measure_apply]
  have hsing (a : α) : p.toMeasure {a} = p a :=
    PMF.toMeasure_apply_singleton p a MeasurableSet.of_discrete
  simp_rw [hsing, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ω₀]
  · rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_mem rfl,
      Pi.one_apply, mul_one]
  · intro ω _ hne
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hne, mul_zero]
  · simp

/-- Real product weights of `p : PMF α` on `Fin T → α` sum to `1`. -/
theorem sum_prod_pmf_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) (T : ℕ) :
    ∑ ω : Fin T → α, ∏ t : Fin T, (p (ω t)).toReal = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin T) (a : α) ↦ (p a).toReal)]
  simp only [PMF.sum_toReal_eq_one, Finset.prod_const_one]

/-- Bochner integral against `Measure.pi (fun _ : Fin T ↦ p.toMeasure)` equals the finite weighted
sum over all `T`-step realizations `ω : Fin T → α`. -/
theorem integral_pi_toMeasure_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : PMF α) (T : ℕ) (φ : (Fin T → α) → E) :
    ∫ ω, φ ω ∂Measure.pi (fun _ : Fin T ↦ p.toMeasure) =
      ∑ ω : Fin T → α, (∏ t : Fin T, (p (ω t)).toReal) • φ ω := by
  rw [measure_pi_toMeasure_eq_sum_dirac, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_prod]
  · intro ω _
    exact (integrable_dirac (by simp)).smul_measure (prod_pmf_ne_top p ω)

/-- At horizon `T = 0`, integrating against `Measure.pi (fun _ : Fin 0 ↦ p.toMeasure)` evaluates at
the unique empty tape. -/
theorem integral_pi_toMeasure_zero {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : PMF α) (φ : (Fin 0 → α) → E) :
    ∫ ω, φ ω ∂Measure.pi (fun _ : Fin 0 ↦ p.toMeasure) = φ Fin.elim0 := by
  have := Fintype.ofFinite α
  rw [integral_pi_toMeasure_eq_sum]
  have huniq : (Finset.univ : Finset (Fin 0 → α)) = {Fin.elim0} := by
    ext ω
    rw [Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim ω Fin.elim0, fun _ ↦ Finset.mem_univ _⟩
  rw [huniq]
  simp

/-- Tower / Fubini decomposition of `Measure.pi (fun _ : Fin (T + 1) ↦ p.toMeasure)` into prefix
`ω : Fin T → α` and last coordinate `a : α` combined via `Fin.snoc`. -/
theorem integral_pi_toMeasure_succ {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : PMF α) (T : ℕ) (φ : (Fin (T + 1) → α) → E) :
    ∫ ω, φ ω ∂Measure.pi (fun _ : Fin (T + 1) ↦ p.toMeasure) =
      ∫ ω, (∑ a : α, (p a).toReal • φ (Fin.snoc (α := fun _ ↦ α) ω a))
        ∂Measure.pi (fun _ : Fin T ↦ p.toMeasure) := by
  let e : (Fin T → α) × α ≃ (Fin (T + 1) → α) :=
    { toFun := fun q ↦ Fin.snoc (α := fun _ ↦ α) q.1 q.2
      invFun := fun ω ↦ (Fin.init ω, ω (Fin.last T))
      left_inv := fun ⟨ω₀, a⟩ ↦ by
        ext t
        · simp [Fin.init, Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      right_inv := fun ω ↦ by
        ext t
        exact Fin.lastCases (by simp [Fin.snoc_last])
          (fun s ↦ by simp [Fin.init, Fin.snoc_castSucc]) t }
  rw [integral_pi_toMeasure_eq_sum, integral_pi_toMeasure_eq_sum]
  rw [← Fintype.sum_equiv e (fun q ↦ (∏ t : Fin (T + 1), (p (e q t)).toReal) • φ (e q))
    (fun ω ↦ (∏ t : Fin (T + 1), (p (ω t)).toReal) • φ ω) (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω₀ _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hfac : (∏ t : Fin (T + 1), (p (Fin.snoc (α := fun _ ↦ α) ω₀ a t)).toReal) =
      (∏ t : Fin T, (p (ω₀ t)).toReal) * (p a).toReal := by
    rw [Fin.prod_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  simp only [e, Equiv.coe_fn_mk, hfac, mul_smul]

/-- Marginal invariance: integrating a function of `Fin.init ω` under `Measure.pi` on `T + 1`
equals its integral on `T`. -/
theorem integral_pi_toMeasure_init {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : PMF α) (T : ℕ) (φ : (Fin T → α) → E) :
    ∫ ω, φ (Fin.init ω) ∂Measure.pi (fun _ : Fin (T + 1) ↦ p.toMeasure) =
      ∫ ω, φ ω ∂Measure.pi (fun _ : Fin T ↦ p.toMeasure) := by
  have := Fintype.ofFinite α
  rw [integral_pi_toMeasure_succ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hinit : ∀ a : α, Fin.init (Fin.snoc (α := fun _ ↦ α) ω a) = ω := fun a ↦ by
    ext t
    simp [Fin.init, Fin.snoc_castSucc]
  simp_rw [hinit, ← Finset.sum_smul, PMF.sum_toReal_eq_one, one_smul]

/-- Marginal law of the last coordinate under `Measure.pi (fun _ : Fin (T + 1) ↦ p.toMeasure)`. -/
theorem integral_pi_toMeasure_last {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : PMF α) (T : ℕ) (φ : α → E) :
    ∫ ω, φ (ω (Fin.last T)) ∂Measure.pi (fun _ : Fin (T + 1) ↦ p.toMeasure) =
      ∑ a : α, (p a).toReal • φ a := by
  rw [integral_pi_toMeasure_succ]
  simp_rw [Fin.snoc_last]
  rw [integral_pi_toMeasure_eq_sum, ← Finset.sum_smul, sum_prod_pmf_toReal_eq_one, one_smul]

/-- Monotonicity of integration against `Measure.pi (fun _ : Fin T ↦ p.toMeasure)`. -/
theorem integral_pi_toMeasure_mono {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) (T : ℕ) {φ ψ : (Fin T → α) → ℝ}
    (hle : ∀ ω, φ ω ≤ ψ ω) :
    ∫ ω, φ ω ∂Measure.pi (fun _ : Fin T ↦ p.toMeasure) ≤
      ∫ ω, ψ ω ∂Measure.pi (fun _ : Fin T ↦ p.toMeasure) := by
  have := Fintype.ofFinite α
  rw [integral_pi_toMeasure_eq_sum, integral_pi_toMeasure_eq_sum]
  exact Finset.sum_le_sum fun ω _ ↦ by
    simpa only [smul_eq_mul] using
      mul_le_mul_of_nonneg_left (hle ω) (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- Scalar multiplication pulls out of integration against `Measure.pi`. -/
theorem integral_pi_toMeasure_const_mul {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) (T : ℕ) (c : ℝ) (φ : (Fin T → α) → ℝ) :
    ∫ ω, c * φ ω ∂Measure.pi (fun _ : Fin T ↦ p.toMeasure) =
      c * ∫ ω, φ ω ∂Measure.pi (fun _ : Fin T ↦ p.toMeasure) := by
  have := Fintype.ofFinite α
  rw [integral_pi_toMeasure_eq_sum, integral_pi_toMeasure_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [smul_eq_mul]; ring

/-- Addition distributes over integration against `Measure.pi`. -/
theorem integral_pi_toMeasure_add {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) (T : ℕ) (φ ψ : (Fin T → α) → ℝ) :
    ∫ ω, (φ ω + ψ ω) ∂Measure.pi (fun _ : Fin T ↦ p.toMeasure) =
      (∫ ω, φ ω ∂Measure.pi (fun _ : Fin T ↦ p.toMeasure)) +
        (∫ ω, ψ ω ∂Measure.pi (fun _ : Fin T ↦ p.toMeasure)) := by
  have := Fintype.ofFinite α
  rw [integral_pi_toMeasure_eq_sum, integral_pi_toMeasure_eq_sum, integral_pi_toMeasure_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [smul_eq_mul]; ring

/-- Subtraction distributes over integration against `Measure.pi`. -/
theorem integral_pi_toMeasure_sub {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) (T : ℕ) (φ ψ : (Fin T → α) → ℝ) :
    ∫ ω, (φ ω - ψ ω) ∂Measure.pi (fun _ : Fin T ↦ p.toMeasure) =
      (∫ ω, φ ω ∂Measure.pi (fun _ : Fin T ↦ p.toMeasure)) -
        (∫ ω, ψ ω ∂Measure.pi (fun _ : Fin T ↦ p.toMeasure)) := by
  have := Fintype.ofFinite α
  rw [integral_pi_toMeasure_eq_sum, integral_pi_toMeasure_eq_sum, integral_pi_toMeasure_eq_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [smul_eq_mul]; ring

/-- Prefix marginal invariance under `Measure.pi`: integrating a `k`-step functional along a
`N`-step tape (`k ≤ N`) equals its integral under the `k`-step product measure. -/
theorem integral_pi_toMeasure_prefix {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : PMF α) (k N : ℕ) (hk : k ≤ N) (φ : (Fin k → α) → E) :
    ∫ ω : Fin N → α, φ (fun s : Fin k ↦ ω ⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩)
        ∂Measure.pi (fun _ : Fin N ↦ p.toMeasure) =
      ∫ ω : Fin k → α, φ ω ∂Measure.pi (fun _ : Fin k ↦ p.toMeasure) := by
  induction N with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; rfl
  | succ N ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · have hkN : k ≤ N := Nat.lt_succ_iff.1 hlt
      have hinit := integral_pi_toMeasure_init p N
        (fun ω : Fin N → α ↦ φ (fun s : Fin k ↦ ω ⟨s.1, Nat.lt_of_lt_of_le s.2 hkN⟩))
      simpa only [Fin.init, Fin.castSucc_mk] using hinit.trans (ih hkN)

end ProductMeasureHelpers

section VarianceHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Variance is bounded by the second moment for any finite-support PMF:
`∑ i, (p i).toReal * ‖v i - ∑ k, (p k).toReal • v k‖ ^ 2 ≤ ∑ i, (p i).toReal * ‖v i‖ ^ 2`. -/
theorem pmf_sum_norm_sub_mean_sq_le {ι : Type*} [Fintype ι] (p : PMF ι) (v : ι → H) :
    ∑ i : ι, (p i).toReal * ‖v i - ∑ k : ι, (p k).toReal • v k‖ ^ 2 ≤
      ∑ i : ι, (p i).toReal * ‖v i‖ ^ 2 := by
  set μv : H := ∑ k : ι, (p k).toReal • v k
  have hp1 : ∑ i : ι, (p i).toReal = 1 := PMF.sum_toReal_eq_one p
  have hexpand : ∑ i : ι, (p i).toReal * ‖v i - μv‖ ^ 2 =
      (∑ i : ι, (p i).toReal * ‖v i‖ ^ 2) - ‖μv‖ ^ 2 := by
    have hterm : ∀ i : ι, (p i).toReal * ‖v i - μv‖ ^ 2 =
        (p i).toReal * ‖v i‖ ^ 2 - 2 * ⟪(p i).toReal • v i, μv⟫_ℝ +
          (p i).toReal * ‖μv‖ ^ 2 := fun i ↦ by
      rw [norm_sub_sq_real, real_inner_smul_left]
      ring
    have hinner : ∑ i : ι, ⟪(p i).toReal • v i, μv⟫_ℝ = ‖μv‖ ^ 2 := by
      rw [← sum_inner]
      exact real_inner_self_eq_norm_sq μv
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hinner, hp1, one_mul]
    ring
  linarith [sq_nonneg ‖μv‖]

/-- Stochastic gradient variance split (`\eqref{fvar}`):
`∑ i, (p i).toReal * ‖df i x - dfAvg‖ ^ 2 ≤
  2 * ∑ i, (p i).toReal * ‖df i x - df i xStar‖ ^ 2 +
    2 * ∑ i, (p i).toReal * ‖df i xStar - dfAvg‖ ^ 2`. -/
theorem pmf_grad_variance_split {ι : Type*} [Fintype ι] (p : PMF ι)
    (df : ι → H → H) (dfAvg : H) (x xStar : H) :
    ∑ i : ι, (p i).toReal * ‖df i x - dfAvg‖ ^ 2 ≤
      2 * (∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2) +
        2 * (∑ i : ι, (p i).toReal * ‖df i xStar - dfAvg‖ ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsplit : df i x - dfAvg = (df i x - df i xStar) + (df i xStar - dfAvg) := by abel
  have hy := norm_add_sq_le_two_mul (df i x - df i xStar) (df i xStar - dfAvg)
  rw [← hsplit] at hy
  have hmul := mul_le_mul_of_nonneg_left hy (ENNReal.toReal_nonneg : 0 ≤ (p i).toReal)
  linarith

end VarianceHelpers

end Papers.arxiv_2512_13017
