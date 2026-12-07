module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khanh-Hung Giang-Tran, Nam Ho-Nguyen, Fatma
   Kılınç-Karzan, Lingqing Shen, "Convergence, Duality and Well-Posedness in Convex Bilevel
   Optimization", arXiv:2509.18304, https://arxiv.org/abs/2509.18304. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Bilevel.SimpleBilevel
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Data.EReal.Operations
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Foundations of Convex Bilevel Optimization

Core definitions and elementary properties for simple convex bilevel optimization problems
$$\min_{x \in X_g} f(x), \quad \text{where } X_g := \arg\min_{z \in X} g(z),$$
on a finite-dimensional Euclidean space `E`, following `arXiv:2509.18304v2` (`main.tex`).

## Main declarations

- `Papers.arxiv_2509_18304.lowerOptVal`, `Papers.arxiv_2509_18304.lowerOptSet`:
  optimal value $g^*$ and solution set $X_g$ of the lower-level problem.
- `Papers.arxiv_2509_18304.bilevelOptVal`, `Papers.arxiv_2509_18304.bilevelOptSet`:
  optimal value $f^*$ and solution set $X^*$ of the convex bilevel problem.
- `Papers.arxiv_2509_18304.IsBilevelSolvable`: standing solvability and convexity assumption.
- `Papers.arxiv_2509_18304.IsWeakAsymptoticSeq`,
  `Papers.arxiv_2509_18304.IsStrongAsymptoticSeq`,
  `Papers.arxiv_2509_18304.IsSolutionConvergentSeq`: asymptotic objective and iterate
  convergence guarantees.
- `Papers.arxiv_2509_18304.lagrangeDualFn`, `Papers.arxiv_2509_18304.lagrangeDualVal`,
  `Papers.arxiv_2509_18304.HasStrongDuality`: value-function Lagrangian dual $q(\lambda)$,
  dual optimal value $d^*$, weak duality $d^* \le f^*$, and strong duality.
- `Papers.arxiv_2509_18304.HasProximityCondition`,
  `Papers.arxiv_2509_18304.HasCompactOptimalSet`: regularity conditions for strong duality and
  iterate convergence.
- `Papers.arxiv_2509_18304.IsLPWellPosed`,
  `Papers.arxiv_2509_18304.IsGeneralizedLPWellPosed`,
  `Papers.arxiv_2509_18304.IsStrongGeneralizedLPWellPosed`: Levitin-Polyak well-posedness
  notions.

## Source correspondence

Anchored to `main.tex` (`arXiv:2509.18304v2`):

- `\label{eq:convex-problem}`, `\label{eq:convex-bilevel}`: `lowerOptVal`, `lowerOptSet`,
  `bilevelOptVal`, `bilevelOptSet`.
- `\label{ass:basic}`: `IsBilevelSolvable`.
- `\label{eq:weak-asymptotic}`, `\label{eq:strong-solution}`:
  `IsWeakAsymptoticSeq`, `IsStrongAsymptoticSeq`, `IsSolutionConvergentSeq`.
- `\label{eq:lagrange-dual}`, `\label{def:strong-duality}`: `lagrangeDualFn`, `lagrangeDualVal`,
  `HasStrongDuality`, `lagrangeDualVal_le_bilevelOptVal`.
- `\label{cond:dist-g}`, `\label{cond:compact}`: `HasProximityCondition`, `HasCompactOptimalSet`.
- `\label{def:Levitin-Polyak-wellposed}`: `IsLPWellPosed`, `IsGeneralizedLPWellPosed`,
  `IsStrongGeneralizedLPWellPosed`.

## Formalization notes

See `Papers/arxiv_2509_18304/README.md` (`## Formalization Notes`) for boundary-regularity notes
on `\label{prop:dist-g-strong-duality}` and `\label{prop:compact-equivalence}`.
-/

public section

namespace Papers.arxiv_2509_18304

open Filter Topology

section SetDefinitions

variable {E : Type*}

/-- Optimal value $g^* := \inf_{x \in X} g(x)$ of the lower-level optimization problem. -/
noncomputable def lowerOptVal (X : Set E) (g : E → ℝ) : ℝ :=
  sInf (g '' X)

lemma lowerOptVal_def (X : Set E) (g : E → ℝ) :
    lowerOptVal X g = sInf (g '' X) := by
  unfold lowerOptVal; rfl

/-- Optimal solution set $X_g := \{x \in X : g(x) = g^*\}$ of the lower-level problem. -/
def lowerOptSet (X : Set E) (g : E → ℝ) : Set E :=
  {x ∈ X | g x = lowerOptVal X g}

lemma lowerOptSet_def (X : Set E) (g : E → ℝ) :
    lowerOptSet X g = {x ∈ X | g x = lowerOptVal X g} := by
  unfold lowerOptSet; rfl

@[simp]
lemma mem_lowerOptSet_iff {X : Set E} {g : E → ℝ} {x : E} :
    x ∈ lowerOptSet X g ↔ x ∈ X ∧ g x = lowerOptVal X g := by
  rw [lowerOptSet_def]; rfl

/-- Optimal value $f^* := \inf_{x \in X_g} f(x)$ of the convex bilevel optimization problem. -/
noncomputable def bilevelOptVal (X : Set E) (f g : E → ℝ) : ℝ :=
  sInf (f '' lowerOptSet X g)

lemma bilevelOptVal_def (X : Set E) (f g : E → ℝ) :
    bilevelOptVal X f g = sInf (f '' lowerOptSet X g) := by
  unfold bilevelOptVal; rfl

/-- Optimal solution set $X^* := \{x \in X_g : f(x) = f^*\}$ of the convex bilevel problem. -/
def bilevelOptSet (X : Set E) (f g : E → ℝ) : Set E :=
  {x ∈ lowerOptSet X g | f x = bilevelOptVal X f g}

lemma bilevelOptSet_def (X : Set E) (f g : E → ℝ) :
    bilevelOptSet X f g = {x ∈ lowerOptSet X g | f x = bilevelOptVal X f g} := by
  unfold bilevelOptSet; rfl

@[simp]
lemma mem_bilevelOptSet_iff {X : Set E} {f g : E → ℝ} {x : E} :
    x ∈ bilevelOptSet X f g ↔ x ∈ lowerOptSet X g ∧ f x = bilevelOptVal X f g := by
  rw [bilevelOptSet_def]; rfl

lemma lowerOptSet_subset {X : Set E} {g : E → ℝ} :
    lowerOptSet X g ⊆ X :=
  fun _ hx ↦ (mem_lowerOptSet_iff.mp hx).1

lemma bilevelOptSet_subset_lowerOptSet {X : Set E} {f g : E → ℝ} :
    bilevelOptSet X f g ⊆ lowerOptSet X g :=
  fun _ hx ↦ (mem_bilevelOptSet_iff.mp hx).1

lemma bilevelOptSet_subset {X : Set E} {f g : E → ℝ} :
    bilevelOptSet X f g ⊆ X :=
  bilevelOptSet_subset_lowerOptSet.trans lowerOptSet_subset

lemma lowerOptVal_le {X : Set E} {g : E → ℝ} (hbdd : BddBelow (g '' X)) {x : E} (hx : x ∈ X) :
    lowerOptVal X g ≤ g x :=
  csInf_le hbdd ⟨x, hx, rfl⟩

lemma bilevelOptVal_le {X : Set E} {f g : E → ℝ} (hbdd : BddBelow (f '' lowerOptSet X g))
    {x : E} (hx : x ∈ lowerOptSet X g) :
    bilevelOptVal X f g ≤ f x :=
  csInf_le hbdd ⟨x, hx, rfl⟩

lemma g_eq_lowerOptVal_of_mem_bilevelOptSet {X : Set E} {f g : E → ℝ} {x : E}
    (hx : x ∈ bilevelOptSet X f g) :
    g x = lowerOptVal X g :=
  (mem_lowerOptSet_iff.mp (mem_bilevelOptSet_iff.mp hx).1).2

lemma f_eq_bilevelOptVal_of_mem_bilevelOptSet {X : Set E} {f g : E → ℝ} {x : E}
    (hx : x ∈ bilevelOptSet X f g) :
    f x = bilevelOptVal X f g :=
  (mem_bilevelOptSet_iff.mp hx).2

/-- When `g` is bounded below on `X`, `lowerOptSet X g` coincides with the canonical PaperLib
lower-level optimal solution set `Optimization.lowerLevelArgminSet X g`. -/
lemma lowerOptSet_eq_lowerLevelArgminSet {X : Set E} {g : E → ℝ} (hbdd : BddBelow (g '' X)) :
    lowerOptSet X g = Optimization.lowerLevelArgminSet X g := by
  ext x
  simp only [mem_lowerOptSet_iff, Optimization.mem_lowerLevelArgminSet_iff, isMinOn_iff]
  refine ⟨fun ⟨hxX, hgx⟩ ↦ ⟨hxX, fun y hyX ↦ hgx ▸ lowerOptVal_le hbdd hyX⟩,
    fun ⟨hxX, hmin⟩ ↦ ⟨hxX, le_antisymm ?_ (lowerOptVal_le hbdd hxX)⟩⟩
  rw [lowerOptVal_def]
  exact le_csInf ⟨g x, x, hxX, rfl⟩ (by rintro _ ⟨y, hyX, rfl⟩; exact hmin y hyX)

/-- When `g` is bounded below on `X` and `f` is bounded below on `lowerOptSet X g`,
`bilevelOptSet X f g` coincides with the canonical PaperLib simple bilevel solution set
`Optimization.simpleBilevelSolSet X f g`. -/
lemma bilevelOptSet_eq_simpleBilevelSolSet {X : Set E} {f g : E → ℝ}
    (hbdd_g : BddBelow (g '' X)) (hbdd_f : BddBelow (f '' lowerOptSet X g)) :
    bilevelOptSet X f g = Optimization.simpleBilevelSolSet X f g := by
  ext x
  simp only [mem_bilevelOptSet_iff, Optimization.mem_simpleBilevelSolSet_iff, isMinOn_iff]
  rw [← lowerOptSet_eq_lowerLevelArgminSet hbdd_g]
  refine ⟨fun ⟨hx_low, hfx⟩ ↦ ⟨hx_low, fun y hy_low ↦ hfx ▸ bilevelOptVal_le hbdd_f hy_low⟩,
    fun ⟨hx_low, hmin⟩ ↦ ⟨hx_low, le_antisymm ?_ (bilevelOptVal_le hbdd_f hx_low)⟩⟩
  rw [bilevelOptVal_def]
  exact le_csInf ⟨f x, x, hx_low, rfl⟩ (by rintro _ ⟨y, hy_low, rfl⟩; exact hmin y hy_low)

/-- Weak asymptotic guarantee:
`x t ∈ X` for all `t`, $\limsup_{t \to \infty} f(x_t) \le f^*$, and
$\lim_{t \to \infty} g(x_t) = g^*$. Extended reals `EReal` are used for `limsup` so sequences
with $f(x_t) \to -\infty$ are handled without totalization artifacts. -/
def IsWeakAsymptoticSeq (X : Set E) (f g : E → ℝ) (x : ℕ → E) : Prop :=
  (∀ t, x t ∈ X) ∧
    Filter.limsup (fun t ↦ (f (x t) : EReal)) atTop ≤ (bilevelOptVal X f g : EReal) ∧
    Filter.Tendsto (fun t ↦ g (x t)) atTop (nhds (lowerOptVal X g))

lemma isWeakAsymptoticSeq_def (X : Set E) (f g : E → ℝ) (x : ℕ → E) :
    IsWeakAsymptoticSeq X f g x ↔
      (∀ t, x t ∈ X) ∧
        Filter.limsup (fun t ↦ (f (x t) : EReal)) atTop ≤ (bilevelOptVal X f g : EReal) ∧
        Filter.Tendsto (fun t ↦ g (x t)) atTop (nhds (lowerOptVal X g)) := by
  unfold IsWeakAsymptoticSeq; rfl

/-- Strong asymptotic objective convergence:
`x t ∈ X` for all `t`, $\lim_{t \to \infty} f(x_t) = f^*$, and
$\lim_{t \to \infty} g(x_t) = g^*$. -/
def IsStrongAsymptoticSeq (X : Set E) (f g : E → ℝ) (x : ℕ → E) : Prop :=
  (∀ t, x t ∈ X) ∧
    Filter.Tendsto (fun t ↦ f (x t)) atTop (nhds (bilevelOptVal X f g)) ∧
    Filter.Tendsto (fun t ↦ g (x t)) atTop (nhds (lowerOptVal X g))

lemma isStrongAsymptoticSeq_def (X : Set E) (f g : E → ℝ) (x : ℕ → E) :
    IsStrongAsymptoticSeq X f g x ↔
      (∀ t, x t ∈ X) ∧
        Filter.Tendsto (fun t ↦ f (x t)) atTop (nhds (bilevelOptVal X f g)) ∧
        Filter.Tendsto (fun t ↦ g (x t)) atTop (nhds (lowerOptVal X g)) := by
  unfold IsStrongAsymptoticSeq; rfl

lemma isWeakAsymptoticSeq_of_isStrongAsymptoticSeq {X : Set E} {f g : E → ℝ} {x : ℕ → E}
    (hx : IsStrongAsymptoticSeq X f g x) :
    IsWeakAsymptoticSeq X f g x := by
  rcases (isStrongAsymptoticSeq_def X f g x).mp hx with ⟨hxX, hfx, hgx⟩
  refine (isWeakAsymptoticSeq_def X f g x).mpr ⟨hxX, ?_, hgx⟩
  have hlim : Filter.Tendsto (fun t ↦ (f (x t) : EReal)) atTop
      (nhds (bilevelOptVal X f g : EReal)) :=
    EReal.tendsto_coe.mpr hfx
  exact le_of_eq hlim.limsup_eq

/-- Value-function constraint set equivalence:
when $g$ is bounded below on $X$, $\{x \in X : g(x) \le g^*\} = X_g$. -/
lemma lowerOptSet_eq_sublevel {X : Set E} {g : E → ℝ} (hbdd : BddBelow (g '' X)) :
    {x ∈ X | g x ≤ lowerOptVal X g} = lowerOptSet X g := by
  ext x
  simp only [Set.mem_sep_iff, mem_lowerOptSet_iff]
  exact ⟨fun ⟨hxX, hle⟩ ↦ ⟨hxX, le_antisymm hle (lowerOptVal_le hbdd hxX)⟩,
    fun ⟨hxX, heq⟩ ↦ ⟨hxX, le_of_eq heq⟩⟩

/-- Algorithmic suboptimality rates imply weak asymptotic
convergence: if $x_t \in X$, $f(x_t) \le f^* + r_{f,t}$, and
$g(x_t) \le g^* + r_{g,t}$ with $r_{f,t}, r_{g,t} \to 0$, then `IsWeakAsymptoticSeq X f g x`. -/
lemma isWeakAsymptoticSeq_of_suboptimality_rates {X : Set E} {f g : E → ℝ}
    (hbdd : BddBelow (g '' X)) {x : ℕ → E} {rf rg : ℕ → ℝ}
    (hxX : ∀ t, x t ∈ X)
    (hf_rate : ∀ t, f (x t) ≤ bilevelOptVal X f g + rf t)
    (hg_rate : ∀ t, g (x t) ≤ lowerOptVal X g + rg t)
    (hrf : Filter.Tendsto rf atTop (nhds 0))
    (hrg : Filter.Tendsto rg atTop (nhds 0)) :
    IsWeakAsymptoticSeq X f g x := by
  refine (isWeakAsymptoticSeq_def X f g x).mpr ⟨hxX, ?_, ?_⟩
  · have hlim : Filter.Tendsto (fun t ↦ ((bilevelOptVal X f g + rf t : ℝ) : EReal)) atTop
        (nhds (bilevelOptVal X f g : EReal)) :=
      EReal.tendsto_coe.mpr (by simpa only [add_zero] using tendsto_const_nhds.add hrf)
    have hle : Filter.limsup (fun t ↦ (f (x t) : EReal)) atTop ≤
        Filter.limsup (fun t ↦ ((bilevelOptVal X f g + rf t : ℝ) : EReal)) atTop :=
      Filter.limsup_le_limsup
        (Filter.Eventually.of_forall fun t ↦ EReal.coe_le_coe_iff.mpr (hf_rate t))
    exact hle.trans_eq hlim.limsup_eq
  · have hg_ub : Filter.Tendsto (fun t ↦ lowerOptVal X g + rg t) atTop
        (nhds (lowerOptVal X g)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hrg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_ub
      (fun t ↦ lowerOptVal_le hbdd (hxX t)) hg_rate

/-- Value-function Lagrangian dual function:
$q(\lambda) := \inf_{x \in X} \{ f(x) + \lambda(g(x) - g^*) \} \in \mathrm{EReal}$. -/
noncomputable def lagrangeDualFn (X : Set E) (f g : E → ℝ) (lam : ℝ) : EReal :=
  sInf ((fun x ↦ ((f x + lam * (g x - lowerOptVal X g) : ℝ) : EReal)) '' X)

lemma lagrangeDualFn_def (X : Set E) (f g : E → ℝ) (lam : ℝ) :
    lagrangeDualFn X f g lam =
      sInf ((fun x ↦ ((f x + lam * (g x - lowerOptVal X g) : ℝ) : EReal)) '' X) := by
  unfold lagrangeDualFn; rfl

/-- Optimal value $d^* := \sup_{\lambda \ge 0} q(\lambda) \in \mathrm{EReal}$ of the Lagrangian
dual. -/
noncomputable def lagrangeDualVal (X : Set E) (f g : E → ℝ) : EReal :=
  sSup (lagrangeDualFn X f g '' Set.Ici 0)

lemma lagrangeDualVal_def (X : Set E) (f g : E → ℝ) :
    lagrangeDualVal X f g = sSup (lagrangeDualFn X f g '' Set.Ici 0) := by
  unfold lagrangeDualVal; rfl

/-- Strong duality holds when $d^* = f^*$. -/
def HasStrongDuality (X : Set E) (f g : E → ℝ) : Prop :=
  lagrangeDualVal X f g = (bilevelOptVal X f g : EReal)

lemma hasStrongDuality_def (X : Set E) (f g : E → ℝ) :
    HasStrongDuality X f g ↔ lagrangeDualVal X f g = (bilevelOptVal X f g : EReal) := by
  unfold HasStrongDuality; rfl

lemma lagrangeDualFn_le_eval {X : Set E} {f g : E → ℝ} (lam : ℝ) {x : E} (hx : x ∈ X) :
    lagrangeDualFn X f g lam ≤ ((f x + lam * (g x - lowerOptVal X g) : ℝ) : EReal) := by
  rw [lagrangeDualFn_def]
  exact sInf_le ⟨x, hx, rfl⟩

lemma lagrangeDualFn_monotoneOn {X : Set E} {f g : E → ℝ} (hbdd : BddBelow (g '' X)) :
    MonotoneOn (lagrangeDualFn X f g) (Set.Ici 0) := by
  intro lam₁ _ lam₂ _ hle
  rw [lagrangeDualFn_def]
  refine le_sInf ?_
  rintro _ ⟨x, hx, rfl⟩
  refine (lagrangeDualFn_le_eval lam₁ hx).trans ?_
  dsimp only
  rw [EReal.coe_le_coe_iff]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr (lowerOptVal_le hbdd hx))) (f x)

/-- Because `q(λ)` is non-decreasing on `[0, ∞)`, its limit as `λ → ∞` equals the dual
optimal value `d^* = \sup_{\lambda \ge 0} q(\lambda)`. -/
lemma tendsto_lagrangeDualFn_atTop {X : Set E} {f g : E → ℝ} (hbdd : BddBelow (g '' X)) :
    Filter.Tendsto (lagrangeDualFn X f g) atTop (nhds (lagrangeDualVal X f g)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · rw [lagrangeDualVal_def, lt_sSup_iff] at ha
    rcases ha with ⟨_, ⟨lam₀, hlam₀, rfl⟩, hlt⟩
    filter_upwards [Filter.eventually_ge_atTop lam₀] with lam hlam
    exact lt_of_lt_of_le hlt (lagrangeDualFn_monotoneOn hbdd hlam₀ (hlam₀.trans hlam) hlam)
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lam hlam
    exact lt_of_le_of_lt (by rw [lagrangeDualVal_def]; exact le_sSup ⟨lam, hlam, rfl⟩) ha

end SetDefinitions

section MetricAndTopologicalDefinitions

variable {E : Type*} [PseudoMetricSpace E]

/-- Convergence of iterates to the bilevel optimal solution set:
`x t ∈ X` for all `t` and $\lim_{t \to \infty} \mathrm{Dist}(x_t, X^*) = 0$. -/
def IsSolutionConvergentSeq (X : Set E) (f g : E → ℝ) (x : ℕ → E) : Prop :=
  (∀ t, x t ∈ X) ∧
    Filter.Tendsto (fun t ↦ Metric.infDist (x t) (bilevelOptSet X f g)) atTop (nhds 0)

lemma isSolutionConvergentSeq_def (X : Set E) (f g : E → ℝ) (x : ℕ → E) :
    IsSolutionConvergentSeq X f g x ↔
      (∀ t, x t ∈ X) ∧
        Filter.Tendsto (fun t ↦ Metric.infDist (x t) (bilevelOptSet X f g)) atTop (nhds 0) := by
  unfold IsSolutionConvergentSeq; rfl

/-- Lower-level proximity condition: every minimizing sequence
$\{x_t\} \subset X$ for $g$ converges in distance to $X_g$. -/
def HasProximityCondition (X : Set E) (g : E → ℝ) : Prop :=
  ∀ x : ℕ → E, (∀ t, x t ∈ X) →
    Filter.Tendsto (fun t ↦ g (x t)) atTop (nhds (lowerOptVal X g)) →
    Filter.Tendsto (fun t ↦ Metric.infDist (x t) (lowerOptSet X g)) atTop (nhds 0)

lemma hasProximityCondition_def (X : Set E) (g : E → ℝ) :
    HasProximityCondition X g ↔
      ∀ x : ℕ → E, (∀ t, x t ∈ X) →
        Filter.Tendsto (fun t ↦ g (x t)) atTop (nhds (lowerOptVal X g)) →
        Filter.Tendsto (fun t ↦ Metric.infDist (x t) (lowerOptSet X g)) atTop (nhds 0) := by
  unfold HasProximityCondition; rfl

/-- Compactness condition: the bilevel optimal solution set $X^*$ is
compact. -/
def HasCompactOptimalSet (X : Set E) (f g : E → ℝ) : Prop :=
  IsCompact (bilevelOptSet X f g)

lemma hasCompactOptimalSet_def (X : Set E) (f g : E → ℝ) :
    HasCompactOptimalSet X f g ↔ IsCompact (bilevelOptSet X f g) := by
  unfold HasCompactOptimalSet; rfl

/-- Levitin-Polyak (LP) well-posedness: any sequence
$\{x_t\} \subset X$ with $\mathrm{Dist}(x_t, X_g) \to 0$ and $f(x_t) \to f^*$ admits a
subsequence converging to some $\bar{x} \in X^*$. -/
def IsLPWellPosed (X : Set E) (f g : E → ℝ) : Prop :=
  ∀ x : ℕ → E, (∀ t, x t ∈ X) →
    Filter.Tendsto (fun t ↦ Metric.infDist (x t) (lowerOptSet X g)) atTop (nhds 0) →
    Filter.Tendsto (fun t ↦ f (x t)) atTop (nhds (bilevelOptVal X f g)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xBar ∈ bilevelOptSet X f g,
      Filter.Tendsto (x ∘ φ) atTop (nhds xBar)

lemma isLPWellPosed_def (X : Set E) (f g : E → ℝ) :
    IsLPWellPosed X f g ↔
      ∀ x : ℕ → E, (∀ t, x t ∈ X) →
        Filter.Tendsto (fun t ↦ Metric.infDist (x t) (lowerOptSet X g)) atTop (nhds 0) →
        Filter.Tendsto (fun t ↦ f (x t)) atTop (nhds (bilevelOptVal X f g)) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xBar ∈ bilevelOptSet X f g,
          Filter.Tendsto (x ∘ φ) atTop (nhds xBar) := by
  unfold IsLPWellPosed; rfl

/-- Generalized Levitin-Polyak well-posedness: any
sequence satisfying `IsStrongAsymptoticSeq` admits a subsequence converging to some
$\bar{x} \in X^*$. -/
def IsGeneralizedLPWellPosed (X : Set E) (f g : E → ℝ) : Prop :=
  ∀ x : ℕ → E, IsStrongAsymptoticSeq X f g x →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xBar ∈ bilevelOptSet X f g,
      Filter.Tendsto (x ∘ φ) atTop (nhds xBar)

lemma isGeneralizedLPWellPosed_def (X : Set E) (f g : E → ℝ) :
    IsGeneralizedLPWellPosed X f g ↔
      ∀ x : ℕ → E, IsStrongAsymptoticSeq X f g x →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xBar ∈ bilevelOptSet X f g,
          Filter.Tendsto (x ∘ φ) atTop (nhds xBar) := by
  unfold IsGeneralizedLPWellPosed; rfl

/-- Strong generalized Levitin-Polyak well-posedness:
any sequence satisfying `IsWeakAsymptoticSeq` admits a subsequence converging to some
$\bar{x} \in X^*$. -/
def IsStrongGeneralizedLPWellPosed (X : Set E) (f g : E → ℝ) : Prop :=
  ∀ x : ℕ → E, IsWeakAsymptoticSeq X f g x →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xBar ∈ bilevelOptSet X f g,
      Filter.Tendsto (x ∘ φ) atTop (nhds xBar)

lemma isStrongGeneralizedLPWellPosed_def (X : Set E) (f g : E → ℝ) :
    IsStrongGeneralizedLPWellPosed X f g ↔
      ∀ x : ℕ → E, IsWeakAsymptoticSeq X f g x →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xBar ∈ bilevelOptSet X f g,
          Filter.Tendsto (x ∘ φ) atTop (nhds xBar) := by
  unfold IsStrongGeneralizedLPWellPosed; rfl

lemma isGeneralizedLPWellPosed_of_isStrongGeneralizedLPWellPosed {X : Set E} {f g : E → ℝ}
    (h : IsStrongGeneralizedLPWellPosed X f g) :
    IsGeneralizedLPWellPosed X f g :=
  fun x hx ↦ h x (isWeakAsymptoticSeq_of_isStrongAsymptoticSeq hx)

end MetricAndTopologicalDefinitions

section EuclideanSolvability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Standing convexity and solvability assumption on `(X, f, g)`:
`X` is closed and convex, `f` and `g` are convex on `X`, and both the lower-level problem
and the bilevel problem have nonempty, closed optimal solution sets with finite optimal values. -/
structure IsBilevelSolvable (X : Set E) (f g : E → ℝ) : Prop where
  isClosed_X : IsClosed X
  convex_X : Convex ℝ X
  convexOn_f : ConvexOn ℝ X f
  convexOn_g : ConvexOn ℝ X g
  bddBelow_g : BddBelow (g '' X)
  nonempty_lowerOptSet : (lowerOptSet X g).Nonempty
  isClosed_lowerOptSet : IsClosed (lowerOptSet X g)
  bddBelow_f : BddBelow (f '' lowerOptSet X g)
  nonempty_bilevelOptSet : (bilevelOptSet X f g).Nonempty
  isClosed_bilevelOptSet : IsClosed (bilevelOptSet X f g)

lemma IsBilevelSolvable.nonempty_X {X : Set E} {f g : E → ℝ} (h : IsBilevelSolvable X f g) :
    X.Nonempty :=
  h.nonempty_lowerOptSet.mono lowerOptSet_subset

lemma lagrangeDualFn_le_bilevelOptVal {X : Set E} {f g : E → ℝ} (h : IsBilevelSolvable X f g)
    (lam : ℝ) :
    lagrangeDualFn X f g lam ≤ (bilevelOptVal X f g : EReal) := by
  rcases h.nonempty_bilevelOptSet with ⟨xStar, hxStar⟩
  have hle := lagrangeDualFn_le_eval (f := f) (g := g) lam (bilevelOptSet_subset hxStar)
  rw [g_eq_lowerOptVal_of_mem_bilevelOptSet hxStar, f_eq_bilevelOptVal_of_mem_bilevelOptSet hxStar,
    sub_self, mul_zero, add_zero] at hle
  exact hle

/-- Weak duality: $d^* \le f^*$. -/
lemma lagrangeDualVal_le_bilevelOptVal {X : Set E} {f g : E → ℝ} (h : IsBilevelSolvable X f g) :
    lagrangeDualVal X f g ≤ (bilevelOptVal X f g : EReal) := by
  rw [lagrangeDualVal_def]
  refine sSup_le ?_
  rintro _ ⟨lam, _, rfl⟩
  exact lagrangeDualFn_le_bilevelOptVal h lam

lemma lagrangeDualVal_eq_bilevelOptVal_iff {X : Set E} {f g : E → ℝ}
    (h : IsBilevelSolvable X f g) :
    HasStrongDuality X f g ↔ (bilevelOptVal X f g : EReal) ≤ lagrangeDualVal X f g := by
  rw [hasStrongDuality_def]
  exact ⟨fun hs ↦ ge_of_eq hs, fun hge ↦ le_antisymm (lagrangeDualVal_le_bilevelOptVal h) hge⟩

end EuclideanSolvability

end Papers.arxiv_2509_18304
