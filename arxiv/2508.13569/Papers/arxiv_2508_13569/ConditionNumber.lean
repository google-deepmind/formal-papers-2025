module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, "Revisiting the Geometrically
   Decaying Step Size: Linear Convergence for Smooth or Non-Smooth Functions", arXiv:2508.13569,
   https://arxiv.org/abs/2508.13569. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Positive Condition Number and Optimality Characterization

Foundational definitions, optimality characterization, geometric properties of minimizers, and
quasar-convexity predicates for `arXiv:2508.13569` (Section 2).

## Main declarations

- `Papers.arxiv_2508_13569.minimizers`: global minimizer set $\mathcal{X}^*$ of `f : E → ℝ`.
- `Papers.arxiv_2508_13569.sublevelDistSet`: distance sublevel set
  $S = \{x \mid \mathrm{dist}(x, \mathcal{X}^*) \le \mathrm{dist}(x_0, \mathcal{X}^*)\}$.
- `Papers.arxiv_2508_13569.clarkeConditionNumber`: extended-real Clarke condition number
  $\bar{\mu}$ of `f` relative to `x₀`.
- `Papers.arxiv_2508_13569.RawPositiveConditionNumber`,
  `Papers.arxiv_2508_13569.HasPositiveConditionNumber`: literal and zero-excluded positive
  condition number assumptions.
- `Papers.arxiv_2508_13569.IsQuasarConvexWith`: $\gamma$-quasar convexity relative to Clarke
  generalized gradients.
- `Papers.arxiv_2508_13569.clarkeConditionNumber_le_one`,
  `Papers.arxiv_2508_13569.exists_clarkeConditionNumber_eq_coe_of_notMem`: Cauchy–Schwarz upper
  bound $\bar{\mu} \le 1$ and finiteness $\bar{\mu} \in (0, 1]$ away from $\mathcal{X}^*$.
- `Papers.arxiv_2508_13569.mem_minimizers_iff_zero_mem_clarkeGradSubdiff`: first-order Clarke
  optimality equivalence on $S$.
- `Papers.arxiv_2508_13569.isClosed_minimizers_of_locallyLipschitzOn`,
  `Papers.arxiv_2508_13569.convex_minimizers_of_hasPositiveConditionNumber`:
  closedness and convexity of $\mathcal{X}^*$.
- `Papers.arxiv_2508_13569.rawPositiveConditionNumber_not_imp_zero_notMem`: counterexample
  showing eq. `\label{condnum}` alone allows $0 \in \partial^\circ f(x)$ at a non-minimizer.

## Source correspondence

- `revisit.tex` (`arXiv:2508.13569v3`):
  - Section 1 & Section 2: `minimizers`,
    `sublevelDistSet`, `clarkeConditionNumber`, `RawPositiveConditionNumber`,
    `HasPositiveConditionNumber`.
  - Section 2, Remark 1: `clarkeConditionNumber_le_one`,
    `clarkeConditionNumber_le_one_of_notMem`,
    `exists_clarkeConditionNumber_eq_coe_of_notMem`,
    `HasPositiveConditionNumber.nonempty_clarkeGradSubdiff`.
  - Section 2, Lemma 1 & Remark 2:
    `mem_minimizers_iff_zero_mem_clarkeGradSubdiff`,
    `zero_notMem_clarkeGradSubdiff_of_mem_sdiff`,
    `mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber`,
    `clarkeConditionNumber_eq_sInf_all_of_hasPositiveConditionNumber`.
  - Section 2, Lemma 3: `IsQuasarConvexWith`.

## Formalization notes

- In `revisit.tex:135-142, 147, 156-158` (`arXiv:2508.13569v3`, Section 2, eq. `\label{condnum}`
  and Remark 2), defining $\bar{\mu}$ as an infimum over $u \in \partial^\circ f(x) \setminus \{0\}$
  alone does not exclude $0 \in \partial^\circ f(x)$ at a non-minimizer
  $x \in S \setminus \mathcal{X}^*$ (e.g., when $\partial^\circ f(x) = \{0\}$).
  `HasPositiveConditionNumber` includes `(minimizers f).Nonempty` and
  $(0 : E) \notin \partial^\circ f(x)$ on $S \setminus \mathcal{X}^*$ explicitly, and
  `rawPositiveConditionNumber_not_imp_zero_notMem` exhibits a smooth counterexample to the literal
  implication.
-/

@[expose] public section

namespace Papers.arxiv_2508_13569

open Filter Set
open scoped Topology RealInnerProductSpace

section MinimizersDef

variable {E : Type*}

/-- Global minimizer set $\mathcal{X}^* = \{x \in E \mid \forall y \in E,\, f(x) \le f(y)\}$
of `f : E → ℝ`. -/
def minimizers (f : E → ℝ) : Set E := {x | IsMinOn f Set.univ x}

/-- Definitional unfolding of `minimizers`. -/
theorem minimizers_def (f : E → ℝ) : minimizers f = {x | IsMinOn f Set.univ x} := rfl

/-- Membership characterization for `minimizers`. -/
@[simp, grind =] theorem mem_minimizers_iff {f : E → ℝ} {x : E} :
    x ∈ minimizers f ↔ ∀ y : E, f x ≤ f y := by
  simp [minimizers_def, IsMinOn, IsMinFilter]

end MinimizersDef

section SublevelDistDef

variable {E : Type*} [PseudoMetricSpace E]

/-- Distance sublevel set
$S = \{x \in E \mid \mathrm{dist}(x, \mathcal{X}^*) \le \mathrm{dist}(x_0, \mathcal{X}^*)\}$
determined by `f : E → ℝ` and initial point `x₀ : E`. -/
noncomputable def sublevelDistSet (f : E → ℝ) (x₀ : E) : Set E :=
  {x | Metric.infDist x (minimizers f) ≤ Metric.infDist x₀ (minimizers f)}

/-- Definitional unfolding of `sublevelDistSet`. -/
theorem sublevelDistSet_def (f : E → ℝ) (x₀ : E) :
    sublevelDistSet f x₀ =
      {x | Metric.infDist x (minimizers f) ≤ Metric.infDist x₀ (minimizers f)} := rfl

/-- Membership characterization for `sublevelDistSet`. -/
@[simp, grind =] theorem mem_sublevelDistSet_iff {f : E → ℝ} {x₀ x : E} :
    x ∈ sublevelDistSet f x₀ ↔
      Metric.infDist x (minimizers f) ≤ Metric.infDist x₀ (minimizers f) := Iff.rfl

/-- The initial point `x₀` always belongs to `sublevelDistSet f x₀`. -/
theorem self_mem_sublevelDistSet (f : E → ℝ) (x₀ : E) :
    x₀ ∈ sublevelDistSet f x₀ :=
  le_rfl (a := Metric.infDist x₀ (minimizers f))

/-- Every global minimizer of `f` belongs to `sublevelDistSet f x₀`. -/
theorem minimizers_subset_sublevelDistSet (f : E → ℝ) (x₀ : E) :
    minimizers f ⊆ sublevelDistSet f x₀ := fun x hx ↦ by
  rw [mem_sublevelDistSet_iff, Metric.infDist_zero_of_mem hx]
  exact Metric.infDist_nonneg

end SublevelDistDef

section CoreDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extended-real Clarke condition number $\bar{\mu}$ of `f : E → ℝ` at `x₀ : E`:
$\inf_{x^* \in \mathcal{X}^*,\, x \in S \setminus \mathcal{X}^*,\,
u \in \partial^\circ f(x) \setminus \{0\}}
\frac{\langle u, x - x^* \rangle}{\|u\|\|x - x^*\|}$. -/
noncomputable def clarkeConditionNumber (f : E → ℝ) (x₀ : E) : EReal :=
  sInf {z : EReal | ∃ xStar ∈ minimizers f, ∃ x ∈ sublevelDistSet f x₀ \ minimizers f,
    ∃ u ∈ VariationalAnalysis.clarkeGradSubdiff f x, u ≠ 0 ∧
      z = ((⟪u, x - xStar⟫ / (‖u‖ * ‖x - xStar‖) : ℝ) : EReal)}

/-- Definitional unfolding of `clarkeConditionNumber`. -/
theorem clarkeConditionNumber_def (f : E → ℝ) (x₀ : E) :
    clarkeConditionNumber f x₀ =
      sInf {z : EReal | ∃ xStar ∈ minimizers f, ∃ x ∈ sublevelDistSet f x₀ \ minimizers f,
        ∃ u ∈ VariationalAnalysis.clarkeGradSubdiff f x, u ≠ 0 ∧
          z = ((⟪u, x - xStar⟫ / (‖u‖ * ‖x - xStar‖) : ℝ) : EReal)} := rfl

/-- Real lower-bound characterization for `clarkeConditionNumber`. -/
theorem coe_le_clarkeConditionNumber_iff {f : E → ℝ} {x₀ : E} {r : ℝ} :
    (r : EReal) ≤ clarkeConditionNumber f x₀ ↔
      ∀ xStar ∈ minimizers f, ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
        ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff f x, u ≠ 0 →
          r ≤ ⟪u, x - xStar⟫ / (‖u‖ * ‖x - xStar‖) := by
  rw [clarkeConditionNumber_def, le_sInf_iff]
  constructor
  · intro h xStar hxStar x hx u hu hu0
    exact EReal.coe_le_coe_iff.1 (h _ ⟨xStar, hxStar, x, hx, u, hu, hu0, rfl⟩)
  · rintro h z ⟨xStar, hxStar, x, hx, u, hu, hu0, rfl⟩
    exact EReal.coe_le_coe_iff.2 (h xStar hxStar x hx u hu hu0)

/-- Positivity of `clarkeConditionNumber` is equivalent to existence of a positive real
lower bound `μ > 0`. -/
theorem lt_clarkeConditionNumber_iff_exists {f : E → ℝ} {x₀ : E} :
    0 < clarkeConditionNumber f x₀ ↔
      ∃ μ : ℝ, 0 < μ ∧ (μ : EReal) ≤ clarkeConditionNumber f x₀ := by
  constructor
  · intro h
    cases hval : clarkeConditionNumber f x₀ with
    | bot => rw [hval] at h; exact absurd h (not_lt_of_gt (EReal.bot_lt_coe 0))
    | top => exact ⟨1, zero_lt_one, le_top⟩
    | coe μ =>
      rw [hval, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at h
      exact ⟨μ, h, le_rfl⟩
  · rintro ⟨μ, hμ, hle⟩
    exact lt_of_lt_of_le (by exact_mod_cast hμ) hle

/-- Literal positive condition number predicate (without excluding `0` from
$\partial^\circ f(x)$ on $S \setminus \mathcal{X}^*$). -/
def RawPositiveConditionNumber (f : E → ℝ) (x₀ : E) : Prop :=
  (∀ x ∈ sublevelDistSet f x₀, VariationalAnalysis.IsLocallyLipschitzAt f x) ∧
    0 < clarkeConditionNumber f x₀

/-- Definitional unfolding of `RawPositiveConditionNumber`. -/
theorem rawPositiveConditionNumber_def (f : E → ℝ) (x₀ : E) :
    RawPositiveConditionNumber f x₀ =
      ((∀ x ∈ sublevelDistSet f x₀, VariationalAnalysis.IsLocallyLipschitzAt f x) ∧
        0 < clarkeConditionNumber f x₀) := rfl

/-- Repaired positive condition number predicate: `minimizers f` is nonempty, `f` is locally
Lipschitz on `sublevelDistSet f x₀`, `0` is not a Clarke generalized gradient at any
`x ∈ sublevelDistSet f x₀ \ minimizers f`, and `0 < clarkeConditionNumber f x₀`. -/
def HasPositiveConditionNumber (f : E → ℝ) (x₀ : E) : Prop :=
  (minimizers f).Nonempty ∧
    (∀ x ∈ sublevelDistSet f x₀, VariationalAnalysis.IsLocallyLipschitzAt f x) ∧
    (∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      (0 : E) ∉ VariationalAnalysis.clarkeGradSubdiff f x) ∧
    0 < clarkeConditionNumber f x₀

/-- Definitional unfolding of `HasPositiveConditionNumber`. -/
theorem hasPositiveConditionNumber_def (f : E → ℝ) (x₀ : E) :
    HasPositiveConditionNumber f x₀ =
      ((minimizers f).Nonempty ∧
        (∀ x ∈ sublevelDistSet f x₀, VariationalAnalysis.IsLocallyLipschitzAt f x) ∧
        (∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
          (0 : E) ∉ VariationalAnalysis.clarkeGradSubdiff f x) ∧
        0 < clarkeConditionNumber f x₀) := rfl

/-- Under `HasPositiveConditionNumber f x₀`, `minimizers f` is nonempty. -/
theorem HasPositiveConditionNumber.nonempty_minimizers {f : E → ℝ} {x₀ : E}
    (h : HasPositiveConditionNumber f x₀) : (minimizers f).Nonempty :=
  h.1

/-- Under `HasPositiveConditionNumber f x₀`, `f` is locally Lipschitz at every point of
`sublevelDistSet f x₀`. -/
theorem HasPositiveConditionNumber.locallyLipschitzOn {f : E → ℝ} {x₀ : E}
    (h : HasPositiveConditionNumber f x₀) :
    ∀ x ∈ sublevelDistSet f x₀, VariationalAnalysis.IsLocallyLipschitzAt f x :=
  h.2.1

/-- Under `HasPositiveConditionNumber f x₀`, `0` does not belong to `clarkeGradSubdiff f x`
for any `x ∈ sublevelDistSet f x₀ \ minimizers f`. -/
theorem HasPositiveConditionNumber.zero_notMem {f : E → ℝ} {x₀ : E}
    (h : HasPositiveConditionNumber f x₀) :
    ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      (0 : E) ∉ VariationalAnalysis.clarkeGradSubdiff f x :=
  h.2.2.1

/-- Under `HasPositiveConditionNumber f x₀`, `0 < clarkeConditionNumber f x₀`. -/
theorem HasPositiveConditionNumber.pos {f : E → ℝ} {x₀ : E}
    (h : HasPositiveConditionNumber f x₀) : 0 < clarkeConditionNumber f x₀ :=
  h.2.2.2

/-- Every `HasPositiveConditionNumber` function satisfies `RawPositiveConditionNumber`. -/
theorem HasPositiveConditionNumber.raw {f : E → ℝ} {x₀ : E}
    (h : HasPositiveConditionNumber f x₀) : RawPositiveConditionNumber f x₀ :=
  ⟨h.locallyLipschitzOn, h.pos⟩

/-- Under `HasPositiveConditionNumber f x₀` in a Hilbert space, `clarkeGradSubdiff f x` is
nonempty for every `x ∈ sublevelDistSet f x₀`. -/
theorem HasPositiveConditionNumber.nonempty_clarkeGradSubdiff [CompleteSpace E]
    {f : E → ℝ} {x₀ x : E} (hpos : HasPositiveConditionNumber f x₀)
    (hx : x ∈ sublevelDistSet f x₀) :
    (VariationalAnalysis.clarkeGradSubdiff f x).Nonempty :=
  (hpos.locallyLipschitzOn x hx).nonempty_clarkeGradSubdiff

/-- `clarkeGradSubdiff f x` is closed for every `x ∈ sublevelDistSet f x₀`. -/
theorem HasPositiveConditionNumber.isClosed_clarkeGradSubdiff {f : E → ℝ} {x₀ x : E}
    (_hpos : HasPositiveConditionNumber f x₀) (_hx : x ∈ sublevelDistSet f x₀) :
    IsClosed (VariationalAnalysis.clarkeGradSubdiff f x) :=
  VariationalAnalysis.isClosed_clarkeGradSubdiff f x

/-- `clarkeGradSubdiff f x` is convex for every `x ∈ sublevelDistSet f x₀`. -/
theorem HasPositiveConditionNumber.convex_clarkeGradSubdiff {f : E → ℝ} {x₀ x : E}
    (_hpos : HasPositiveConditionNumber f x₀) (_hx : x ∈ sublevelDistSet f x₀) :
    Convex ℝ (VariationalAnalysis.clarkeGradSubdiff f x) :=
  VariationalAnalysis.convex_clarkeGradSubdiff f x

/-- Pointwise inner-product lower bound implied by `(r : EReal) ≤ clarkeConditionNumber f x₀`
and `HasPositiveConditionNumber f x₀`. -/
theorem HasPositiveConditionNumber.mul_norm_le_inner {f : E → ℝ} {x₀ : E}
    (hpos : HasPositiveConditionNumber f x₀) {r : ℝ}
    (hr : (r : EReal) ≤ clarkeConditionNumber f x₀) {xStar x u : E}
    (hxStar : xStar ∈ minimizers f) (hx : x ∈ sublevelDistSet f x₀ \ minimizers f)
    (hu : u ∈ VariationalAnalysis.clarkeGradSubdiff f x) :
    r * (‖u‖ * ‖x - xStar‖) ≤ ⟪u, x - xStar⟫ := by
  have hu0 : u ≠ 0 := fun h0 ↦ hpos.zero_notMem x hx (h0 ▸ hu)
  have hxx : x - xStar ≠ 0 := sub_ne_zero.2 fun hEq ↦ hx.2 (hEq ▸ hxStar)
  have hden : 0 < ‖u‖ * ‖x - xStar‖ := mul_pos (norm_pos_iff.2 hu0) (norm_pos_iff.2 hxx)
  have hdiv : r ≤ ⟪u, x - xStar⟫ / (‖u‖ * ‖x - xStar‖) :=
    coe_le_clarkeConditionNumber_iff.1 hr xStar hxStar x hx u hu hu0
  exact (le_div_iff₀ hden).1 hdiv

/-- Strict positivity of `⟪u, x - xStar⟫` for `xStar ∈ minimizers f`,
`x ∈ sublevelDistSet f x₀ \ minimizers f`, and `u ∈ clarkeGradSubdiff f x` under
`HasPositiveConditionNumber`. -/
theorem HasPositiveConditionNumber.inner_pos {f : E → ℝ} {x₀ : E}
    (hpos : HasPositiveConditionNumber f x₀) {xStar x u : E}
    (hxStar : xStar ∈ minimizers f) (hx : x ∈ sublevelDistSet f x₀ \ minimizers f)
    (hu : u ∈ VariationalAnalysis.clarkeGradSubdiff f x) :
    0 < ⟪u, x - xStar⟫ := by
  obtain ⟨μ, hμ, hle⟩ := lt_clarkeConditionNumber_iff_exists.1 hpos.pos
  have hu0 : u ≠ 0 := fun h0 ↦ hpos.zero_notMem x hx (h0 ▸ hu)
  have hxx : x - xStar ≠ 0 := sub_ne_zero.2 fun hEq ↦ hx.2 (hEq ▸ hxStar)
  have hmul : 0 < μ * (‖u‖ * ‖x - xStar‖) :=
    mul_pos hμ (mul_pos (norm_pos_iff.2 hu0) (norm_pos_iff.2 hxx))
  exact hmul.trans_le (hpos.mul_norm_le_inner hle hxStar hx hu)

/-- `γ`-quasar convexity of `f : E → ℝ` with respect to `xStar : E` over `S : Set E` using Clarke
generalized gradients: `γ ∈ (0, 1]` and `f xStar ≥ f x + (1 / γ) * ⟪u, xStar - x⟫` for all
`x ∈ S` and `u ∈ clarkeGradSubdiff f x`. -/
def IsQuasarConvexWith (γ : ℝ) (f : E → ℝ) (xStar : E) (S : Set E) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧ ∀ x ∈ S, ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff f x,
    f x + (1 / γ) * ⟪u, xStar - x⟫ ≤ f xStar

/-- Definitional unfolding of `IsQuasarConvexWith`. -/
theorem isQuasarConvexWith_def (γ : ℝ) (f : E → ℝ) (xStar : E) (S : Set E) :
    IsQuasarConvexWith γ f xStar S =
      (0 < γ ∧ γ ≤ 1 ∧ ∀ x ∈ S, ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff f x,
        f x + (1 / γ) * ⟪u, xStar - x⟫ ≤ f xStar) := rfl

/-- Logical characterization of `IsQuasarConvexWith`. -/
@[simp, grind =] theorem isQuasarConvexWith_iff {γ : ℝ} {f : E → ℝ} {xStar : E} {S : Set E} :
    IsQuasarConvexWith γ f xStar S ↔
      0 < γ ∧ γ ≤ 1 ∧ ∀ x ∈ S, ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff f x,
        f x + (1 / γ) * ⟪u, xStar - x⟫ ≤ f xStar := Iff.rfl

end CoreDefinitions

section RemarksAndOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lower bound `-1 ≤ clarkeConditionNumber f x₀` by Cauchy–Schwarz. -/
theorem neg_one_le_clarkeConditionNumber (f : E → ℝ) (x₀ : E) :
    ((-1 : ℝ) : EReal) ≤ clarkeConditionNumber f x₀ := by
  rw [coe_le_clarkeConditionNumber_iff]
  intro xStar hxStar x hx u _ hu0
  have hxx : x - xStar ≠ 0 := sub_ne_zero.2 fun hEq ↦ hx.2 (hEq ▸ hxStar)
  have hden : 0 < ‖u‖ * ‖x - xStar‖ := mul_pos (norm_pos_iff.2 hu0) (norm_pos_iff.2 hxx)
  rw [le_div_iff₀ hden, neg_one_mul]
  exact neg_le_of_abs_le (abs_real_inner_le_norm u (x - xStar))

/-- `clarkeConditionNumber f x₀` never equals `⊥`. -/
theorem clarkeConditionNumber_ne_bot (f : E → ℝ) (x₀ : E) :
    clarkeConditionNumber f x₀ ≠ ⊥ := by
  intro hbot
  have h := neg_one_le_clarkeConditionNumber f x₀
  rw [hbot] at h
  exact absurd h (not_le_of_gt (EReal.bot_lt_coe (-1)))

/-- **Cauchy–Schwarz upper bound on the condition number**: whenever `minimizers f` is nonempty
and some `x ∈ sublevelDistSet f x₀ \ minimizers f` admits a nonzero Clarke generalized gradient,
`clarkeConditionNumber f x₀ ≤ 1`. -/
theorem clarkeConditionNumber_le_one {f : E → ℝ} {x₀ : E}
    (hxStar : (minimizers f).Nonempty)
    (hx : ∃ x ∈ sublevelDistSet f x₀ \ minimizers f,
      ∃ u ∈ VariationalAnalysis.clarkeGradSubdiff f x, u ≠ 0) :
    clarkeConditionNumber f x₀ ≤ (1 : ℝ) := by
  obtain ⟨xStar, hxStar⟩ := hxStar
  obtain ⟨x, hx, u, hu, hu0⟩ := hx
  rw [clarkeConditionNumber_def]
  refine sInf_le_of_le ⟨xStar, hxStar, x, hx, u, hu, hu0, rfl⟩ ?_
  rw [EReal.coe_le_coe_iff]
  have hxx : x - xStar ≠ 0 := sub_ne_zero.2 fun hEq ↦ hx.2 (hEq ▸ hxStar)
  have hden : 0 < ‖u‖ * ‖x - xStar‖ := mul_pos (norm_pos_iff.2 hu0) (norm_pos_iff.2 hxx)
  exact (div_le_one hden).2 (real_inner_le_norm u (x - xStar))

/-- In a Hilbert space, if `HasPositiveConditionNumber f x₀` and `x₀ ∉ minimizers f`, then
`clarkeConditionNumber f x₀ ≤ 1`. -/
theorem clarkeConditionNumber_le_one_of_notMem [CompleteSpace E] {f : E → ℝ} {x₀ : E}
    (hpos : HasPositiveConditionNumber f x₀) (hx₀ : x₀ ∉ minimizers f) :
    clarkeConditionNumber f x₀ ≤ (1 : ℝ) := by
  have hx₀_mem : x₀ ∈ sublevelDistSet f x₀ \ minimizers f := ⟨self_mem_sublevelDistSet f x₀, hx₀⟩
  obtain ⟨u, hu⟩ := hpos.nonempty_clarkeGradSubdiff hx₀_mem.1
  exact clarkeConditionNumber_le_one hpos.nonempty_minimizers
    ⟨x₀, hx₀_mem, u, hu, fun h0 ↦ hpos.zero_notMem x₀ hx₀_mem (h0 ▸ hu)⟩

/-- In a Hilbert space, if `HasPositiveConditionNumber f x₀` and `x₀ ∉ minimizers f`, then
`clarkeConditionNumber f x₀` is a finite real number in `(0, 1]`. -/
theorem exists_clarkeConditionNumber_eq_coe_of_notMem [CompleteSpace E] {f : E → ℝ} {x₀ : E}
    (hpos : HasPositiveConditionNumber f x₀) (hx₀ : x₀ ∉ minimizers f) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ clarkeConditionNumber f x₀ = (μ : EReal) := by
  have hle1 : clarkeConditionNumber f x₀ ≤ (1 : ℝ) :=
    clarkeConditionNumber_le_one_of_notMem hpos hx₀
  have hpos_val : 0 < clarkeConditionNumber f x₀ := hpos.pos
  cases hval : clarkeConditionNumber f x₀ with
  | bot =>
    rw [hval] at hpos_val
    exact absurd hpos_val (not_lt_of_gt (EReal.bot_lt_coe 0))
  | top =>
    rw [hval] at hle1
    exact absurd hle1 (not_le_of_gt (EReal.coe_lt_top 1))
  | coe μ =>
    rw [hval, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hpos_val
    rw [hval, EReal.coe_le_coe_iff] at hle1
    exact ⟨μ, hpos_val, hle1, rfl⟩

/-- **First-order Clarke optimality equivalence**: if `minimizers f` is nonempty and
`⟪u, x - xStar⟫ > 0` for all `xStar ∈ minimizers f`, `x ∈ sublevelDistSet f x₀ \ minimizers f`,
and `u ∈ clarkeGradSubdiff f x`, then for any `s ∈ sublevelDistSet f x₀`, `s ∈ minimizers f`
if and only if `0 ∈ clarkeGradSubdiff f s`. -/
theorem mem_minimizers_iff_zero_mem_clarkeGradSubdiff {f : E → ℝ} {x₀ s : E}
    (hne : (minimizers f).Nonempty)
    (hinner : ∀ xStar ∈ minimizers f, ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff f x, 0 < ⟪u, x - xStar⟫)
    (hs : s ∈ sublevelDistSet f x₀) :
    s ∈ minimizers f ↔ (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f s := by
  constructor
  · intro hmin
    have hloc : IsLocalMin f s := by
      rw [mem_minimizers_iff] at hmin
      exact Filter.Eventually.of_forall hmin
    exact VariationalAnalysis.zero_mem_clarkeGradSubdiff_of_isLocalMin hloc
  · intro h0
    by_contra hs_not
    obtain ⟨xStar, hxStar⟩ := hne
    have hlt := hinner xStar hxStar s ⟨hs, hs_not⟩ 0 h0
    rw [inner_zero_left] at hlt
    exact lt_irrefl 0 hlt

/-- Under `HasPositiveConditionNumber f x₀`, `0 ∉ clarkeGradSubdiff f x` for all
`x ∈ sublevelDistSet f x₀ \ minimizers f`. -/
theorem zero_notMem_clarkeGradSubdiff_of_mem_sdiff {f : E → ℝ} {x₀ x : E}
    (hpos : HasPositiveConditionNumber f x₀) (hx : x ∈ sublevelDistSet f x₀ \ minimizers f) :
    (0 : E) ∉ VariationalAnalysis.clarkeGradSubdiff f x :=
  hpos.zero_notMem x hx

/-- Under `HasPositiveConditionNumber f x₀`, a point `s ∈ sublevelDistSet f x₀` is a global
minimizer iff `0 ∈ clarkeGradSubdiff f s`. -/
theorem mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber {f : E → ℝ} {x₀ s : E}
    (hpos : HasPositiveConditionNumber f x₀) (hs : s ∈ sublevelDistSet f x₀) :
    s ∈ minimizers f ↔ (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f s :=
  mem_minimizers_iff_zero_mem_clarkeGradSubdiff hpos.nonempty_minimizers
    (fun _ hxStar _ hx _ hu ↦ hpos.inner_pos hxStar hx hu) hs

/-- Under `HasPositiveConditionNumber f x₀`, replacing $u \in \partial^\circ f(x) \setminus \{0\}$
with $u \in \partial^\circ f(x)$ in eq. `\label{condnum}` yields the identical infimum. -/
theorem clarkeConditionNumber_eq_sInf_all_of_hasPositiveConditionNumber {f : E → ℝ} {x₀ : E}
    (hpos : HasPositiveConditionNumber f x₀) :
    clarkeConditionNumber f x₀ =
      sInf {z : EReal | ∃ xStar ∈ minimizers f, ∃ x ∈ sublevelDistSet f x₀ \ minimizers f,
        ∃ u ∈ VariationalAnalysis.clarkeGradSubdiff f x,
          z = ((⟪u, x - xStar⟫ / (‖u‖ * ‖x - xStar‖) : ℝ) : EReal)} := by
  rw [clarkeConditionNumber_def]
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨xStar, hxStar, x, hx, u, hu, _, rfl⟩
    exact ⟨xStar, hxStar, x, hx, u, hu, rfl⟩
  · rintro ⟨xStar, hxStar, x, hx, u, hu, rfl⟩
    exact ⟨xStar, hxStar, x, hx, u, hu, fun h0 ↦ hpos.zero_notMem x hx (h0 ▸ hu), rfl⟩

end RemarksAndOptimality

section MinimizerGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- If `f : E → ℝ` is locally Lipschitz on `sublevelDistSet f x₀`, then `minimizers f` is closed
in `E`. -/
theorem isClosed_minimizers_of_locallyLipschitzOn {f : E → ℝ} {x₀ : E}
    (hlip : ∀ x ∈ sublevelDistSet f x₀, VariationalAnalysis.IsLocallyLipschitzAt f x) :
    IsClosed (minimizers f) := by
  rcases Set.eq_empty_or_nonempty (minimizers f) with hemp | ⟨xStar, hxStar⟩
  · rw [hemp]; exact isClosed_empty
  · rw [← isSeqClosed_iff_isClosed]
    intro y z hy hlim
    have hz_mem : z ∈ sublevelDistSet f x₀ := by
      rw [mem_sublevelDistSet_iff]
      have hdist0 : Metric.infDist z (minimizers f) = 0 := by
        refine le_antisymm ?_ Metric.infDist_nonneg
        have htend : Tendsto (fun k ↦ dist z (y k)) atTop (𝓝 0) := by
          simpa [dist_self] using (tendsto_const_nhds (x := z)).dist hlim
        exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
          (Eventually.of_forall fun k ↦ Metric.infDist_le_dist_of_mem (hy k))
      rw [hdist0]
      exact Metric.infDist_nonneg
    have hcont : ContinuousAt f z := (hlip z hz_mem).continuousAt
    rw [mem_minimizers_iff]
    intro w
    have hfy : ∀ k, f (y k) ≤ f w := fun k ↦ (mem_minimizers_iff.1 (hy k)) w
    exact le_of_tendsto (hcont.tendsto.comp hlim) (Eventually.of_forall hfy)

/-- Under `HasPositiveConditionNumber f x₀` in a Hilbert space with `x₀ ∉ minimizers f`,
`minimizers f` is convex. -/
theorem convex_minimizers_of_hasPositiveConditionNumber [CompleteSpace E] {f : E → ℝ} {x₀ : E}
    (hpos : HasPositiveConditionNumber f x₀) (hx₀ : x₀ ∉ minimizers f) :
    Convex ℝ (minimizers f) := by
  intro a ha b hb t₁ t₂ ht₁ ht₂ hsum
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · rw [zero_add] at hsum; subst hsum; simpa using hb
  rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
  · rw [add_zero] at hsum; subst hsum; simpa using ha
  have ht₂_lt : t₂ < 1 := by linarith
  have hcomb_eq : t₁ • a + t₂ • b = (1 - t₂) • a + t₂ • b := by
    rw [show t₁ = 1 - t₂ by linarith]
  rw [hcomb_eq]
  by_contra hnot
  have hab : a ≠ b := fun hEq ↦ hnot (by subst hEq; simpa [← add_smul] using ha)
  have hba_pos : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  have hclosed : IsClosed (minimizers f) :=
    isClosed_minimizers_of_locallyLipschitzOn hpos.locallyLipschitzOn
  have hR₀_pos : 0 < Metric.infDist x₀ (minimizers f) :=
    (hclosed.notMem_iff_infDist_pos ⟨a, ha⟩).1 hx₀
  let U : Set ℝ := {s ∈ Set.Ioo (0 : ℝ) 1 | (1 - s) • a + s • b ∉ minimizers f}
  have hU_ne : U.Nonempty := ⟨t₂, ⟨ht₂_pos, ht₂_lt⟩, hnot⟩
  have hU_bdd : BddBelow U := ⟨0, fun _ hs ↦ hs.1.1.le⟩
  set s₀ : ℝ := sInf U
  have hs₀_nonneg : 0 ≤ s₀ := le_csInf hU_ne fun _ hs ↦ hs.1.1.le
  have hs₀_le : s₀ ≤ t₂ := csInf_le hU_bdd ⟨⟨ht₂_pos, ht₂_lt⟩, hnot⟩
  have hs₀_lt : s₀ < 1 := hs₀_le.trans_lt ht₂_lt
  set w₀ : E := (1 - s₀) • a + s₀ • b
  have hw₀_mem : w₀ ∈ minimizers f := by
    rcases eq_or_lt_of_le hs₀_nonneg with hs₀_zero | hs₀_pos
    · simpa [w₀, ← hs₀_zero] using ha
    · have hmem_seq : ∃ N : ℕ, ∀ k ≥ N,
          (1 - (s₀ - 1 / ((k : ℝ) + 1))) • a + (s₀ - 1 / ((k : ℝ) + 1)) • b ∈ minimizers f := by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hs₀_pos
        refine ⟨N, fun k hk ↦ ?_⟩
        have hle_kn : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
        have hlt1 : (1 : ℝ) / ((k : ℝ) + 1) < s₀ :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hle_kn) hN
        have hsk_pos : 0 < s₀ - 1 / ((k : ℝ) + 1) := sub_pos.2 hlt1
        have hsk_lt1 : s₀ - 1 / ((k : ℝ) + 1) < 1 := by
          linarith [hs₀_lt, show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
        by_contra hnot_mem
        have hle_s₀ : s₀ ≤ s₀ - 1 / ((k : ℝ) + 1) :=
          csInf_le hU_bdd ⟨⟨hsk_pos, hsk_lt1⟩, hnot_mem⟩
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      obtain ⟨N, hN⟩ := hmem_seq
      have htend : Tendsto (fun k : ℕ ↦
          (1 - (s₀ - 1 / ((k : ℝ) + 1))) • a + (s₀ - 1 / ((k : ℝ) + 1)) • b) atTop (𝓝 w₀) := by
        have h1 : Tendsto (fun k : ℕ ↦ s₀ - 1 / ((k : ℝ) + 1)) atTop (𝓝 s₀) := by
          simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact ((tendsto_const_nhds.sub h1).smul_const a).add (h1.smul_const b)
      exact hclosed.mem_of_tendsto htend (eventually_atTop.2 ⟨N, hN⟩)
  set δ : ℝ := min (1 - s₀) (Metric.infDist x₀ (minimizers f) / ‖b - a‖)
  have hδ_pos : 0 < δ := lt_min (sub_pos.2 hs₀_lt) (div_pos hR₀_pos hba_pos)
  obtain ⟨s₁, hs₁_mem, hs₁_lt⟩ := exists_lt_of_csInf_lt hU_ne (lt_add_of_pos_right s₀ hδ_pos)
  set z₁ : E := (1 - s₁) • a + s₁ • b
  have hz₁_not : z₁ ∉ minimizers f := hs₁_mem.2
  have hz₁_sub : z₁ ∈ sublevelDistSet f x₀ := by
    rw [mem_sublevelDistSet_iff]
    have hdiff : z₁ - w₀ = (s₁ - s₀) • (b - a) := by simp only [z₁, w₀]; module
    have hle1 : Metric.infDist z₁ (minimizers f) ≤ dist z₁ w₀ :=
      Metric.infDist_le_dist_of_mem hw₀_mem
    have hs₁_sub : 0 ≤ s₁ - s₀ := sub_nonneg.2 (csInf_le hU_bdd hs₁_mem)
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hs₁_sub] at hle1
    have hle2 : (s₁ - s₀) * ‖b - a‖ ≤ Metric.infDist x₀ (minimizers f) := by
      have h1 : s₁ - s₀ ≤ Metric.infDist x₀ (minimizers f) / ‖b - a‖ :=
        (le_of_lt (sub_lt_iff_lt_add'.2 hs₁_lt)).trans (min_le_right _ _)
      exact (le_div_iff₀ hba_pos).1 h1
    exact hle1.trans hle2
  obtain ⟨u, hu⟩ := hpos.nonempty_clarkeGradSubdiff hz₁_sub
  have hua := hpos.inner_pos ha ⟨hz₁_sub, hz₁_not⟩ hu
  have hub := hpos.inner_pos hb ⟨hz₁_sub, hz₁_not⟩ hu
  have hza : z₁ - a = s₁ • (b - a) := by simp only [z₁]; module
  have hzb : z₁ - b = -(1 - s₁) • (b - a) := by simp only [z₁]; module
  rw [hza, real_inner_smul_right] at hua
  rw [hzb, real_inner_smul_right] at hub
  have h1s₁ : 0 < 1 - s₁ := sub_pos.2 hs₁_mem.1.2
  have hba_inner_pos : 0 < ⟪u, b - a⟫ := pos_of_mul_pos_right hua hs₁_mem.1.1.le
  have hba_inner_neg : 0 < (1 - s₁) * ⟪u, b - a⟫ := mul_pos h1s₁ hba_inner_pos
  linarith

end MinimizerGeometry

section Counterexamples

/-- **Counterexample to Remark 2 / eq. `\label{condnum}` without excluding zero subgradients**:
for the smooth polynomial $f(x) = \frac{1}{4} x^4 - \frac{4}{3} x^3 + 2 x^2$ on $\mathbb{R}$ and
initial point $x_0 = 3$, the unique global minimizer is $x^* = 0$, $S = [-3, 3]$, and
`RawPositiveConditionNumber f 3` holds (with $\bar{\mu} = 1 > 0$), yet at $x = 2 \in S \setminus
\mathcal{X}^*$ we have $\partial^\circ f(2) = \{f'(2)\} = \{0\}$, so
`0 ∈ VariationalAnalysis.clarkeGradSubdiff f 2` and `¬ HasPositiveConditionNumber f 3`. -/
theorem rawPositiveConditionNumber_not_imp_zero_notMem :
    ∃ (f : ℝ → ℝ) (x₀ : ℝ),
      (minimizers f).Nonempty ∧
      x₀ ∉ minimizers f ∧
      RawPositiveConditionNumber f x₀ ∧
      clarkeConditionNumber f x₀ = (1 : ℝ) ∧
      (∃ x ∈ sublevelDistSet f x₀ \ minimizers f,
        (0 : ℝ) ∈ VariationalAnalysis.clarkeGradSubdiff f x) ∧
      ¬ HasPositiveConditionNumber f x₀ := by
  let f : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * x ^ 4 - (4 / 3 : ℝ) * x ^ 3 + 2 * x ^ 2
  let g : ℝ → ℝ := fun x ↦ x * (x - 2) ^ 2
  have hmin_eq : minimizers f = {0} := by
    ext x
    rw [mem_minimizers_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have h0 : f x ≤ f 0 := hx 0
      have hf0 : f 0 = 0 := by simp [f]
      have hident : f x = (1 / 12 : ℝ) * x ^ 2 * (3 * (x - 8 / 3) ^ 2 + 8 / 3) := by
        dsimp [f]; ring
      rw [hf0, hident] at h0
      have hsq : x ^ 2 ≤ 0 := by nlinarith [sq_nonneg x, sq_nonneg (x - 8 / 3)]
      exact sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg x))
    · rintro rfl y
      have hf0 : f 0 = 0 := by simp [f]
      have hident : f y = (1 / 12 : ℝ) * y ^ 2 * (3 * (y - 8 / 3) ^ 2 + 8 / 3) := by
        dsimp [f]; ring
      rw [hf0, hident]
      positivity
  have hstrict : ∀ x : ℝ, HasStrictDerivAt f (g x) x := by
    intro x
    have hid := hasStrictDerivAt_id x
    have hd := (((hid.fun_pow 4).const_mul (1 / 4 : ℝ)).fun_sub
      ((hid.fun_pow 3).const_mul (4 / 3 : ℝ))).fun_add
      ((hid.fun_pow 2).const_mul (2 : ℝ))
    exact hd.congr_deriv (by simp only [id_eq, g]; ring)
  have hsubdiff : ∀ x : ℝ, VariationalAnalysis.clarkeGradSubdiff f x = {g x} := by
    intro x
    have hs : HasStrictFDerivAt f (innerSL ℝ (g x)) x := by
      convert (hstrict x).hasStrictFDerivAt using 1
      ext
      simp [innerSL_apply_apply]
    exact hs.clarkeGradSubdiff_eq_singleton
  have hlip : ∀ x : ℝ, VariationalAnalysis.IsLocallyLipschitzAt f x := by
    intro x
    obtain ⟨K, U, hU, hK⟩ := (hstrict x).hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨U, hU, hK⟩⟩
  have hmu : ((1 : ℝ) : EReal) ≤ clarkeConditionNumber f 3 := by
    rw [coe_le_clarkeConditionNumber_iff]
    intro xStar hxStar x hx u hu hu0
    rw [hmin_eq, Set.mem_singleton_iff] at hxStar
    subst hxStar
    have hx0 : x ≠ 0 := fun h0 ↦ hx.2 (by rw [hmin_eq, Set.mem_singleton_iff]; exact h0)
    rw [hsubdiff x, Set.mem_singleton_iff] at hu
    subst hu
    have hgx_ne : x * (x - 2) ^ 2 ≠ 0 := hu0
    have hsq_pos : 0 < (x - 2) ^ 2 := by
      have hne : x - 2 ≠ 0 := fun h2 ↦ hgx_ne (by rw [h2]; simp)
      exact sq_pos_of_ne_zero hne
    have hinner : ⟪g x, x - 0⟫ = ‖g x‖ * ‖x - 0‖ := by
      have hsqx : x * x = |x| * |x| := by rw [← sq, ← sq, sq_abs]
      calc ⟪g x, x - 0⟫ = (x * x) * (x - 2) ^ 2 := by
            simp only [g, sub_zero, RCLike.inner_apply, conj_trivial]
            ring
        _ = (|x| * |x|) * (x - 2) ^ 2 := by rw [hsqx]
        _ = ‖g x‖ * ‖x - 0‖ := by
            simp only [g, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos hsq_pos]
            ring
    rw [hinner, sub_zero, div_self]
    exact (mul_pos (norm_pos_iff.2 hu0) (norm_pos_iff.2 hx0)).ne'
  have hne : (minimizers f).Nonempty := ⟨0, by rw [hmin_eq]; rfl⟩
  have h3_not : (3 : ℝ) ∉ minimizers f := by rw [hmin_eq, Set.mem_singleton_iff]; norm_num
  have hmu_le : clarkeConditionNumber f 3 ≤ (1 : ℝ) :=
    clarkeConditionNumber_le_one hne ⟨3, ⟨self_mem_sublevelDistSet f 3, h3_not⟩, g 3,
      by rw [hsubdiff 3]; rfl, by norm_num [g]⟩
  have hmu_eq : clarkeConditionNumber f 3 = (1 : ℝ) := le_antisymm hmu_le hmu
  have hraw : RawPositiveConditionNumber f 3 :=
    ⟨fun x _ ↦ hlip x, lt_of_lt_of_le (by exact_mod_cast zero_lt_one) hmu⟩
  have h2_mem : (2 : ℝ) ∈ sublevelDistSet f 3 \ minimizers f := by
    refine ⟨?_, ?_⟩
    · rw [mem_sublevelDistSet_iff, hmin_eq, Metric.infDist_singleton, Metric.infDist_singleton,
        Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      norm_num
    · rw [hmin_eq, Set.mem_singleton_iff]
      norm_num
  have h0_mem : (0 : ℝ) ∈ VariationalAnalysis.clarkeGradSubdiff f 2 := by
    rw [hsubdiff 2, Set.mem_singleton_iff]
    norm_num [g]
  exact ⟨f, 3, hne, h3_not, hraw, hmu_eq, ⟨2, h2_mem, h0_mem⟩,
    fun hpos ↦ hpos.zero_notMem 2 h2_mem h0_mem⟩

end Counterexamples

end Papers.arxiv_2508_13569
