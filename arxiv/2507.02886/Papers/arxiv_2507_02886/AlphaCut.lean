module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Kim Nhung Dang, Benedikt Peterseim,
   Milan Lopuhaä-Zwakenberg, Mariëlle Stoelinga, "Fuzzy Fault Trees: the Fast and the Formal",
   arXiv:2507.02886 (v2), https://arxiv.org/abs/2507.02886v2, DOI:
   https://doi.org/10.1007/978-3-032-05792-1_14. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2507_02886.FuzzyNumber

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Alpha-Cuts, Regular Fuzzy Numbers, and Zadeh Extensions via Alpha-Cuts

This module formalizes Section 6.1 and Appendix A.1 of *Fuzzy Fault Trees: the Fast and the Formal*
(`arXiv:2507.02886v2`) under standard Lean axioms:

1. **$\alpha$-cuts and trapezoidal/triangular/interval cut formulas**:
   `FuzzyElem.alphaCut` (defined directly via `FuzzySet.LFuzzySet.weakCut`), extensionality across
   positive $\alpha$-cuts (`FuzzyElem.ext_alphaCut`), and closed-form $\alpha$-cuts for trapezoidal
   (`trap_alphaCut`), triangular (`tri_alphaCut`), and interval (`intervalFuzzy_alphaCut`) fuzzy
   numbers.
2. **Regular fuzzy numbers and endpoint functions**:
   `FuzzyElem.IsRegular`, `RegularFuzzyNumber`, `FuzzyElem.IsNonnegative` (bridged to
   `FuzzySet.IsPositiveFuzzySet`), `FuzzyElem.IsSupportedIn`, closed superlevel sets and upper
   semicontinuity of regular fuzzy numbers (`FuzzyElem.IsRegular.isClosed_alphaCut`,
   `FuzzyElem.IsRegular.upperSemicontinuous`), regularity of `trap`/`tri`/`intervalFuzzy`/`crisp`,
   non-regularity of `gauss` (`not_isRegular_gauss`), and endpoint projections
    `FuzzyElem.leftEndpoint`, `FuzzyElem.rightEndpoint`, `FuzzyElem.leftEndpointIn`, and
    `FuzzyElem.rightEndpointIn`.
3. **Zadeh's extension principle on $\alpha$-cuts and boundary counterexamples**:
   compactness-and-upper-semicontinuity image identity for positive $\alpha$-cuts
   (`zadehExt_alphaCut_eq_image`, `zadehExtFin_alphaCut_eq_image`,
   `zadehExt_real_alphaCut_eq_image`), surjectivity characterization at $\alpha = 0$
   (`zadehExt_alphaCut_zero_eq_image_iff_surjective`), monotone and antitone endpoint interval
   formulas (`zadehExt_alphaCut_eq_Icc_of_monotone`, `zadehExt_alphaCut_eq_Icc_of_antitone`,
   `zadehExt_alphaCut_eq_uIcc`), and non-degenerate counterexamples at $\alpha = 0$
   (`zadehExt_alphaCut_zero_counterexample`) and for monotonically non-increasing maps such as
   $x \mapsto 1 - x$ (`zadehExt_alphaCut_antitone_Icc_counterexample`).

## Main declarations

- `Papers.arxiv_2507_02886.FuzzyElem.alphaCut`,
  `Papers.arxiv_2507_02886.FuzzyElem.ext_alphaCut`,
  `Papers.arxiv_2507_02886.trap_alphaCut`,
  `Papers.arxiv_2507_02886.FuzzyElem.IsRegular`,
  `Papers.arxiv_2507_02886.RegularFuzzyNumber`,
  `Papers.arxiv_2507_02886.FuzzyElem.IsNonnegative`,
  `Papers.arxiv_2507_02886.not_isRegular_gauss`
- `Papers.arxiv_2507_02886.FuzzyElem.leftEndpoint`,
  `Papers.arxiv_2507_02886.FuzzyElem.rightEndpoint`,
  `Papers.arxiv_2507_02886.FuzzyElem.leftEndpointIn`,
  `Papers.arxiv_2507_02886.FuzzyElem.rightEndpointIn`
- `Papers.arxiv_2507_02886.zadehExt_alphaCut_eq_image`,
  `Papers.arxiv_2507_02886.zadehExt_alphaCut_eq_Icc_of_monotone`,
  `Papers.arxiv_2507_02886.zadehExt_alphaCut_eq_Icc_of_antitone`,
  `Papers.arxiv_2507_02886.zadehExt_alphaCut_eq_uIcc`,
  `Papers.arxiv_2507_02886.zadehExt_alphaCut_zero_counterexample`,
  `Papers.arxiv_2507_02886.zadehExt_alphaCut_antitone_Icc_counterexample`

## Source correspondence

- `sections/calculation.tex`: `\label{def:alpha_cut}`, `\label{eq:alpha_cut}`
  (`FuzzyElem.alphaCut`); `\label{eq:alpha-cuts-of-triangular}` (`trap_alphaCut`, `tri_alphaCut`,
  `intervalFuzzy_alphaCut`); `\label{def:fuzzy-number}` and lines 149–155 (`FuzzyElem.IsRegular`,
  `RegularFuzzyNumber`, `FuzzyElem.IsNonnegative`, `isRegular_trap`, `isRegular_tri`,
  `isRegular_intervalFuzzy`, `not_isRegular_gauss`, `FuzzyElem.leftEndpoint`,
  `FuzzyElem.rightEndpoint`);
  `\label{lemma:zadeh-extension-via-alpha-cuts}` and `sections/appendix.tex`
  `\label{sec:proof-of-lemma-on-zadeh-extensions}` (`FuzzyElem.IsRegular.upperSemicontinuous`,
  `zadehExt_alphaCut_eq_image`, `zadehExtFin_alphaCut_eq_image`,
  `zadehExt_alphaCut_eq_Icc_of_monotone`, `zadehExt_alphaCut_eq_Icc_of_antitone`,
  `zadehExt_alphaCut_eq_uIcc`).

## Formalization Notes

In `sections/calculation.tex`, `\label{lemma:zadeh-extension-via-alpha-cuts}`
(`arXiv:2507.02886v2`):
1. Item 1 quantifies over $\alpha \in [0, 1]$ rather than $\alpha \in (0, 1]$. At $\alpha = 0$,
   $\widetilde{f}(\vec{\mathsf{x}})^{(0)} = \mathbb{R}$ whereas
   $f[\mathsf{x}_1^{(0)} \times \dots \times \mathsf{x}_n^{(0)}] = f[I^n]$, so equality holds at
   $\alpha = 0$ if and only if $f$ is surjective (`zadehExt_alphaCut_zero_eq_image_iff_surjective`
   and `zadehExt_alphaCut_zero_counterexample`). For $\alpha \in (0, 1]$, Item 1 holds as stated
   (`zadehExt_alphaCut_eq_image`).
2. Item 2 writes the ordered interval
   $[f(\vec{\mathsf{x}}^{(\alpha, l)}), f(\vec{\mathsf{x}}^{(\alpha, r)})]$ simultaneously for
   monotonically non-decreasing and monotonically non-increasing $f$ (and line 189 applies it to
   $x \mapsto 1 - x$). When $f$ is monotonically non-increasing and strict on a non-degenerate
   interval, the endpoints reverse to
   $[f(\vec{\mathsf{x}}^{(\alpha, r)}), f(\vec{\mathsf{x}}^{(\alpha, l)})]$
   (`zadehExt_alphaCut_eq_Icc_of_antitone`, `zadehExt_alphaCut_eq_uIcc`, and
   `zadehExt_alphaCut_antitone_Icc_counterexample`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2507_02886

/-! ### 1. Alpha-cuts and closed-form intervals -/

/-- The $\alpha$-cut $\mathsf{x}^{(\alpha)} = \{a \in X \mid \mathsf{x}[a] \ge \alpha\}$ of a fuzzy
element `x : FuzzyElem X` at level `α ∈ [0, 1]`, defined via `FuzzySet.LFuzzySet.weakCut`. -/
def FuzzyElem.alphaCut {X : Type*} (x : FuzzyElem X) (α : unitInterval) : Set X :=
  x.weakCut α

/-- Compatibility of `FuzzyElem.alphaCut` with `FuzzySet.LFuzzySet.weakCut`. -/
theorem FuzzyElem.alphaCut_eq_weakCut {X : Type*} (x : FuzzyElem X) (α : unitInterval) :
    x.alphaCut α = x.weakCut α := by rfl

theorem FuzzyElem.alphaCut_def {X : Type*} (x : FuzzyElem X) (α : unitInterval) :
    x.alphaCut α = {a : X | α ≤ x a} :=
  x.weakCut_def α

@[simp, grind =]
theorem FuzzyElem.mem_alphaCut_iff {X : Type*} {x : FuzzyElem X} {α : unitInterval} {a : X} :
    a ∈ x.alphaCut α ↔ α ≤ x a :=
  FuzzySet.LFuzzySet.mem_weakCut_iff

@[simp]
theorem FuzzyElem.alphaCut_zero {X : Type*} (x : FuzzyElem X) : x.alphaCut 0 = Set.univ :=
  x.weakCut_bot

/-- `FuzzyElem.alphaCut` is antitone in the threshold level `α`. -/
theorem FuzzyElem.alphaCut_antitone {X : Type*} (x : FuzzyElem X) : Antitone x.alphaCut :=
  x.weakCut_antitone

/-- Two fuzzy elements are equal if all of their positive-level $\alpha$-cuts (`0 < α`) agree. -/
theorem FuzzyElem.ext_alphaCut {X : Type*} {x y : FuzzyElem X}
    (h : ∀ α : unitInterval, 0 < α → x.alphaCut α = y.alphaCut α) : x = y := by
  refine FuzzyElem.ext fun a ↦ ?_
  have hle : ∀ {u v : FuzzyElem X},
      (∀ α : unitInterval, 0 < α → u.alphaCut α = v.alphaCut α) → u a ≤ v a := by
    intro u v huv
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u a)) with hu0 | hupos
    · exact hu0 ▸ unitInterval.nonneg'
    · have hmem : a ∈ u.alphaCut (u a) := FuzzyElem.mem_alphaCut_iff.mpr le_rfl
      rwa [huv (u a) hupos, FuzzyElem.mem_alphaCut_iff] at hmem
  exact le_antisymm (hle h) (hle fun α hα ↦ (h α hα).symm)

/-- Explicit closed-interval formula for the $\alpha$-cut of a trapezoidal fuzzy number at `0 < α`:
$$\mathsf{trap}_{a,b,c,d}^{(\alpha)} = [(b - a)\alpha + a,\; d - (d - c)\alpha].$$ -/
theorem trap_alphaCut (a b c d : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {α : unitInterval} (hα : 0 < α) :
    (trap a b c d hab hbc hcd).alphaCut α =
      Set.Icc ((b - a) * (α : ℝ) + a) (d - (d - c) * (α : ℝ)) := by
  have hα_pos : (0 : ℝ) < α := hα
  have hα_le : (α : ℝ) ≤ 1 := α.2.2
  ext x; rw [FuzzyElem.mem_alphaCut_iff, ← Subtype.coe_le_coe, coe_trap_eq, Set.mem_Icc]
  split_ifs with h₁ h₂ h₃
  · exact ⟨fun _ ↦ ⟨by nlinarith [h₁.1], by nlinarith [h₁.2]⟩, fun _ ↦ hα_le⟩
  · rw [le_div_iff₀ (by linarith [h₂.1, h₂.2])]
    exact ⟨fun _ ↦ ⟨by nlinarith, by nlinarith [h₂.2]⟩, fun hIcc ↦ by nlinarith [hIcc.1]⟩
  · rw [le_div_iff₀ (by linarith [h₃.1, h₃.2])]
    exact ⟨fun _ ↦ ⟨by nlinarith [h₃.1], by nlinarith⟩, fun hIcc ↦ by nlinarith [hIcc.2]⟩
  · refine ⟨fun hle ↦ by linarith, fun ⟨hl, hr⟩ ↦ False.elim ?_⟩
    rcases lt_or_ge x b with hxb | hbx
    · have hxa : x ≤ a := le_of_not_gt fun hax ↦ h₂ ⟨hax, hxb⟩
      rcases eq_or_lt_of_le hab with rfl | hab_lt <;> nlinarith
    · have hcx : c < x := lt_of_not_ge fun hxc ↦ h₁ ⟨hbx, hxc⟩
      have hdx : d ≤ x := le_of_not_gt fun hxd ↦ h₃ ⟨hcx, hxd⟩
      rcases eq_or_lt_of_le hcd with rfl | hcd_lt <;> nlinarith

/-- Closed-interval formula for the $\alpha$-cut of a triangular fuzzy number at `0 < α`. -/
theorem tri_alphaCut (a b d : ℝ) (hab : a ≤ b) (hbd : b ≤ d) {α : unitInterval} (hα : 0 < α) :
    (tri a b d hab hbd).alphaCut α =
      Set.Icc ((b - a) * (α : ℝ) + a) (d - (d - b) * (α : ℝ)) := by
  rw [tri_def]; exact trap_alphaCut a b b d hab le_rfl hbd hα

/-- Every positive $\alpha$-cut of `intervalFuzzy a b hab` equals `Set.Icc a b`. -/
theorem intervalFuzzy_alphaCut (a b : ℝ) (hab : a ≤ b) {α : unitInterval} (hα : 0 < α) :
    (intervalFuzzy a b hab).alphaCut α = Set.Icc a b := by
  rw [intervalFuzzy_def]; simpa using trap_alphaCut a a b b le_rfl hab le_rfl hα

/-! ### 2. Regular fuzzy numbers, upper semicontinuity, and endpoints -/

/-- A fuzzy number `x` is regular if every positive-level $\alpha$-cut (`0 < α`) is a nonempty
compact interval `[l, r]` (`l ≤ r`) and `{t : ℝ | x t ≠ 0}` is bounded. -/
def FuzzyElem.IsRegular (x : FuzzyNumber) : Prop :=
  (∀ α : unitInterval, 0 < α → ∃ l r : ℝ, l ≤ r ∧ x.alphaCut α = Set.Icc l r) ∧
    Bornology.IsBounded {t : ℝ | x t ≠ 0}

lemma FuzzyElem.isRegular_def (x : FuzzyNumber) :
    x.IsRegular =
      ((∀ α : unitInterval, 0 < α → ∃ l r : ℝ, l ≤ r ∧ x.alphaCut α = Set.Icc l r) ∧
        Bornology.IsBounded {t : ℝ | x t ≠ 0}) := by rfl

@[simp, grind =]
theorem FuzzyElem.isRegular_iff {x : FuzzyNumber} :
    x.IsRegular ↔
      (∀ α : unitInterval, 0 < α → ∃ l r : ℝ, l ≤ r ∧ x.alphaCut α = Set.Icc l r) ∧
        Bornology.IsBounded {t : ℝ | x t ≠ 0} := by rw [FuzzyElem.isRegular_def]

/-- The type $\mathbb{F}$ of regular fuzzy numbers. -/
abbrev RegularFuzzyNumber : Type := {x : FuzzyNumber // x.IsRegular}

/-- Every positive $\alpha$-cut of a regular fuzzy number is closed in `ℝ`. -/
theorem FuzzyElem.IsRegular.isClosed_alphaCut {x : FuzzyNumber} (hx : x.IsRegular)
    {α : unitInterval} (hα : 0 < α) : IsClosed (x.alphaCut α) := by
  obtain ⟨l, r, _, hEq⟩ := hx.1 α hα
  exact hEq ▸ isClosed_Icc

/-- Every regular fuzzy number is upper semicontinuous (`UpperSemicontinuous`) as a map into
`unitInterval`. -/
theorem FuzzyElem.IsRegular.upperSemicontinuous {x : FuzzyNumber} (hx : x.IsRegular) :
    UpperSemicontinuous x := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro α
  have hpre : ⇑x ⁻¹' Set.Ici α = x.alphaCut α := (x.alphaCut_def α).symm
  rw [hpre]
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := α)) with rfl | hα
  · rw [FuzzyElem.alphaCut_zero]; exact isClosed_univ
  · exact hx.isClosed_alphaCut hα

/-- Every regular fuzzy number is normal (`IsNormalFuzzySet`), attaining membership degree `1`. -/
theorem FuzzyElem.IsRegular.isNormalFuzzySet {x : FuzzyNumber} (hx : x.IsRegular) :
    IsNormalFuzzySet ⇑x := by
  rw [isNormalFuzzySet_iff]
  obtain ⟨l, r, hlr, hEq⟩ := hx.1 1 zero_lt_one
  have hl : 1 ≤ x l := FuzzyElem.mem_alphaCut_iff.mp (hEq ▸ Set.left_mem_Icc.mpr hlr)
  exact ⟨l, le_antisymm unitInterval.le_one' hl⟩

/-- A fuzzy number is nonnegative if its membership function vanishes on `(-∞, 0)`. -/
def FuzzyElem.IsNonnegative (x : FuzzyNumber) : Prop := ∀ t : ℝ, t < 0 → x t = 0

lemma FuzzyElem.isNonnegative_def (x : FuzzyNumber) :
    x.IsNonnegative = ∀ t : ℝ, t < 0 → x t = 0 := by rfl

@[simp, grind =]
theorem FuzzyElem.isNonnegative_iff {x : FuzzyNumber} :
    x.IsNonnegative ↔ ∀ t : ℝ, t < 0 → x t = 0 := by rw [FuzzyElem.isNonnegative_def]

/-- Bridge to `FuzzySet.IsPositiveFuzzySet` (`PaperLib.Logic.ManyValued.FuzzySet`):
`x.IsNonnegative` holds iff `t ↦ (x t : ℝ)` satisfies `FuzzySet.IsPositiveFuzzySet` on `Set.univ`.
-/
theorem FuzzyElem.isNonnegative_iff_isPositiveFuzzySet {x : FuzzyNumber} :
    x.IsNonnegative ↔ FuzzySet.IsPositiveFuzzySet (fun t ↦ (x t : ℝ)) Set.univ := by
  rw [FuzzyElem.isNonnegative_iff, FuzzySet.isPositiveFuzzySet_iff]
  refine ⟨fun h z _ hz ↦ ?_, fun h t ht ↦ Subtype.ext (h t trivial ht)⟩
  exact congrArg Subtype.val (h z hz)

/-- A fuzzy number is supported in `I ⊆ ℝ` if its membership function vanishes outside `I`. -/
def FuzzyElem.IsSupportedIn (x : FuzzyNumber) (I : Set ℝ) : Prop := ∀ t : ℝ, t ∉ I → x t = 0

lemma FuzzyElem.isSupportedIn_def (x : FuzzyNumber) (I : Set ℝ) :
    x.IsSupportedIn I = ∀ t : ℝ, t ∉ I → x t = 0 := by rfl

@[simp, grind =]
theorem FuzzyElem.isSupportedIn_iff {x : FuzzyNumber} {I : Set ℝ} :
    x.IsSupportedIn I ↔ ∀ t : ℝ, t ∉ I → x t = 0 := by rw [FuzzyElem.isSupportedIn_def]

theorem FuzzyElem.isNonnegative_iff_isSupportedIn_Ici {x : FuzzyNumber} :
    x.IsNonnegative ↔ x.IsSupportedIn (Set.Ici 0) := by
  simp [FuzzyElem.isNonnegative_iff, FuzzyElem.isSupportedIn_iff]

theorem FuzzyElem.IsSupportedIn.mono {x : FuzzyNumber} {I J : Set ℝ}
    (hx : x.IsSupportedIn I) (hIJ : I ⊆ J) : x.IsSupportedIn J :=
  fun t ht ↦ hx t fun htI ↦ ht (hIJ htI)

theorem FuzzyElem.alphaCut_subset_of_isSupportedIn {x : FuzzyNumber} {I : Set ℝ}
    (hsupp : x.IsSupportedIn I) {α : unitInterval} (hα : 0 < α) :
    x.alphaCut α ⊆ I := fun t ht ↦ by
  rw [FuzzyElem.mem_alphaCut_iff] at ht; by_contra htI
  exact not_le_of_gt hα (hsupp t htI ▸ ht)

/-- Every trapezoidal fuzzy number `trap a b c d` is supported in `[a, d]`. -/
theorem isSupportedIn_trap (a b c d : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (trap a b c d hab hbc hcd).IsSupportedIn (Set.Icc a d) := fun t ht ↦ by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with hta | hdt
  · exact trap_apply_of_lt_left hab hbc hcd hta
  · exact trap_apply_of_gt_right hab hbc hcd hdt

/-- Every triangular fuzzy number `tri a b d` is supported in `[a, d]`. -/
theorem isSupportedIn_tri (a b d : ℝ) (hab : a ≤ b) (hbd : b ≤ d) :
    (tri a b d hab hbd).IsSupportedIn (Set.Icc a d) := by
  rw [tri_def]; exact isSupportedIn_trap a b b d hab le_rfl hbd

/-- Every interval fuzzy number `intervalFuzzy a b` is supported in `[a, b]`. -/
theorem isSupportedIn_intervalFuzzy (a b : ℝ) (hab : a ≤ b) :
    (intervalFuzzy a b hab).IsSupportedIn (Set.Icc a b) := by
  rw [intervalFuzzy_def]; exact isSupportedIn_trap a a b b le_rfl hab le_rfl

/-- Every trapezoidal fuzzy number is regular. -/
theorem isRegular_trap (a b c d : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (trap a b c d hab hbc hcd).IsRegular := by
  refine ⟨fun α hα ↦ ⟨(b - a) * (α : ℝ) + a, d - (d - c) * (α : ℝ), by nlinarith [α.2.1, α.2.2],
    trap_alphaCut a b c d hab hbc hcd hα⟩, (Metric.isBounded_Icc a d).subset fun t ht ↦ ?_⟩
  by_contra htIcc; exact ht (isSupportedIn_trap a b c d hab hbc hcd t htIcc)

/-- Every triangular fuzzy number is regular. -/
theorem isRegular_tri (a b d : ℝ) (hab : a ≤ b) (hbd : b ≤ d) : (tri a b d hab hbd).IsRegular := by
  rw [tri_def]; exact isRegular_trap a b b d hab le_rfl hbd

/-- Every interval fuzzy number is regular. -/
theorem isRegular_intervalFuzzy (a b : ℝ) (hab : a ≤ b) : (intervalFuzzy a b hab).IsRegular := by
  rw [intervalFuzzy_def]; exact isRegular_trap a a b b le_rfl hab le_rfl

/-- `FuzzyElem.crisp c` coincides with the degenerate interval fuzzy number `intervalFuzzy c c`. -/
theorem crisp_eq_intervalFuzzy (c : ℝ) : FuzzyElem.crisp c = intervalFuzzy c c le_rfl := by
  classical
  refine FuzzyElem.ext fun t ↦ Subtype.ext ?_
  rw [coe_intervalFuzzy, FuzzyElem.crisp_apply_eq_ite]
  by_cases h : t = c
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun heq ↦ (h heq).elim),
      ite_eq_right_iff.mpr (fun hIcc : t ∈ Set.Icc c c ↦ (h (le_antisymm hIcc.2 hIcc.1)).elim)]
    rfl

/-- Every crisp real fuzzy number `FuzzyElem.crisp c` is regular. -/
theorem isRegular_crisp (c : ℝ) : (FuzzyElem.crisp c).IsRegular := by
  rw [crisp_eq_intervalFuzzy c]; exact isRegular_intervalFuzzy c c le_rfl

/-- Gaussian fuzzy numbers `gauss m d hd` (`0 < d`) are not regular because their membership degree
is strictly positive across all of `ℝ` (unbounded support). -/
theorem not_isRegular_gauss (m d : ℝ) (hd : 0 < d) : ¬ (gauss m d hd).IsRegular := by
  rintro ⟨_, hbdd⟩; rw [Metric.isBounded_iff_subset_closedBall m] at hbdd; obtain ⟨R, hR⟩ := hbdd
  obtain ⟨n, hn⟩ := exists_nat_gt (max R 0 / d)
  have ht_ne : gauss m d hd (m + n * d) ≠ 0 := by
    rw [← unitInterval.coe_ne_zero, coe_gauss]; exact Real.exp_ne_zero _
  have ht_ball : dist (m + n * d) m ≤ R := hR ht_ne
  rw [Real.dist_eq, add_sub_cancel_left,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hd.le)] at ht_ball
  have hgt : max R 0 < n * d := (div_lt_iff₀ hd).mp hn
  linarith [le_max_left R 0]

/-- Left endpoint $\mathsf{x}^{(\alpha, l)} = \inf \mathsf{x}^{(\alpha)}$ of the $\alpha$-cut of a
fuzzy number `x`. -/
noncomputable def FuzzyElem.leftEndpoint (x : FuzzyNumber) (α : unitInterval) : ℝ :=
  sInf (x.alphaCut α)

theorem FuzzyElem.leftEndpoint_def (x : FuzzyNumber) (α : unitInterval) :
    x.leftEndpoint α = sInf (x.alphaCut α) := by rfl

/-- Right endpoint $\mathsf{x}^{(\alpha, r)} = \sup \mathsf{x}^{(\alpha)}$ of the $\alpha$-cut of a
fuzzy number `x`. -/
noncomputable def FuzzyElem.rightEndpoint (x : FuzzyNumber) (α : unitInterval) : ℝ :=
  sSup (x.alphaCut α)

theorem FuzzyElem.rightEndpoint_def (x : FuzzyNumber) (α : unitInterval) :
    x.rightEndpoint α = sSup (x.alphaCut α) := by rfl

/-- Whenever `x.alphaCut α = Set.Icc l r` with `l ≤ r`, `l` and `r` equal `x.leftEndpoint α` and
`x.rightEndpoint α`. -/
theorem FuzzyElem.eq_endpoints_of_alphaCut_eq_Icc {x : FuzzyNumber} {α : unitInterval} {l r : ℝ}
    (hlr : l ≤ r) (hEq : x.alphaCut α = Set.Icc l r) :
    l = x.leftEndpoint α ∧ r = x.rightEndpoint α := by
  rw [FuzzyElem.leftEndpoint_def, FuzzyElem.rightEndpoint_def, hEq, csInf_Icc hlr, csSup_Icc hlr]
  exact ⟨rfl, rfl⟩

theorem FuzzyElem.IsRegular.leftEndpoint_le_rightEndpoint {x : FuzzyNumber} (hx : x.IsRegular)
    {α : unitInterval} (hα : 0 < α) : x.leftEndpoint α ≤ x.rightEndpoint α := by
  obtain ⟨l, r, hlr, hEq⟩ := hx.1 α hα
  obtain ⟨rfl, rfl⟩ := FuzzyElem.eq_endpoints_of_alphaCut_eq_Icc hlr hEq; exact hlr

/-- Canonical endpoint interval representation
$\mathsf{x}^{(\alpha)} = [\mathsf{x}^{(\alpha, l)}, \mathsf{x}^{(\alpha, r)}]$ of a regular fuzzy
number at `0 < α`. -/
theorem FuzzyElem.IsRegular.alphaCut_eq_Icc {x : FuzzyNumber} (hx : x.IsRegular)
    {α : unitInterval} (hα : 0 < α) :
    x.alphaCut α = Set.Icc (x.leftEndpoint α) (x.rightEndpoint α) := by
  obtain ⟨l, r, hlr, hEq⟩ := hx.1 α hα
  obtain ⟨rfl, rfl⟩ := FuzzyElem.eq_endpoints_of_alphaCut_eq_Icc hlr hEq; exact hEq

theorem FuzzyElem.IsRegular.leftEndpoint_mem_alphaCut {x : FuzzyNumber} (hx : x.IsRegular)
    {α : unitInterval} (hα : 0 < α) : x.leftEndpoint α ∈ x.alphaCut α := by
  rw [hx.alphaCut_eq_Icc hα]; exact ⟨le_rfl, hx.leftEndpoint_le_rightEndpoint hα⟩

theorem FuzzyElem.IsRegular.rightEndpoint_mem_alphaCut {x : FuzzyNumber} (hx : x.IsRegular)
    {α : unitInterval} (hα : 0 < α) : x.rightEndpoint α ∈ x.alphaCut α := by
  rw [hx.alphaCut_eq_Icc hα]; exact ⟨hx.leftEndpoint_le_rightEndpoint hα, le_rfl⟩

theorem FuzzyElem.IsRegular.endpoints_mem_of_isSupportedIn {x : FuzzyNumber} {I : Set ℝ}
    (hx : x.IsRegular) (hsupp : x.IsSupportedIn I) {α : unitInterval} (hα : 0 < α) :
    x.leftEndpoint α ∈ I ∧ x.rightEndpoint α ∈ I :=
  ⟨FuzzyElem.alphaCut_subset_of_isSupportedIn hsupp hα (hx.leftEndpoint_mem_alphaCut hα),
    FuzzyElem.alphaCut_subset_of_isSupportedIn hsupp hα (hx.rightEndpoint_mem_alphaCut hα)⟩

/-- Left endpoint of the $\alpha$-cut of a regular `I`-supported fuzzy number as an element of `I`.
-/
noncomputable def FuzzyElem.leftEndpointIn {x : FuzzyNumber} {I : Set ℝ}
    (hx : x.IsRegular) (hsupp : x.IsSupportedIn I) {α : unitInterval} (hα : 0 < α) : I :=
  ⟨x.leftEndpoint α, (hx.endpoints_mem_of_isSupportedIn hsupp hα).1⟩

/-- Right endpoint of the $\alpha$-cut of a regular `I`-supported fuzzy number as an element of `I`.
-/
noncomputable def FuzzyElem.rightEndpointIn {x : FuzzyNumber} {I : Set ℝ}
    (hx : x.IsRegular) (hsupp : x.IsSupportedIn I) {α : unitInterval} (hα : 0 < α) : I :=
  ⟨x.rightEndpoint α, (hx.endpoints_mem_of_isSupportedIn hsupp hα).2⟩

@[simp, grind =]
theorem FuzzyElem.coe_leftEndpointIn {x : FuzzyNumber} {I : Set ℝ}
    (hx : x.IsRegular) (hsupp : x.IsSupportedIn I) {α : unitInterval} (hα : 0 < α) :
    ((x.leftEndpointIn hx hsupp hα : I) : ℝ) = x.leftEndpoint α := by rfl

@[simp, grind =]
theorem FuzzyElem.coe_rightEndpointIn {x : FuzzyNumber} {I : Set ℝ}
    (hx : x.IsRegular) (hsupp : x.IsSupportedIn I) {α : unitInterval} (hα : 0 < α) :
    ((x.rightEndpointIn hx hsupp hα : I) : ℝ) = x.rightEndpoint α := by rfl

/-! ### 3. Zadeh extensions via alpha-cuts and boundary counterexamples -/

/-- When each fuzzy number `x i` is supported in `I ⊆ ℝ`, `zadehExt g x` coincides with the Zadeh
extension of the restriction of `g` to `ι → I`. -/
theorem zadehExt_eq_restrictSet_of_isSupportedIn {ι : Type*} {I : Set ℝ} {x : ι → FuzzyNumber}
    (hsupp : ∀ i, (x i).IsSupportedIn I) (g : (ι → ℝ) → ℝ) :
    zadehExt g x =
      zadehExt (fun v : ι → I ↦ g (fun i ↦ (v i : ℝ))) (fun i ↦ (x i).restrictSet I) := by
  refine FuzzyElem.ext fun y ↦ ?_; simp only [zadehExt_apply, FuzzyElem.restrictSet_apply]
  refine le_antisymm ?_ (iSup₂_le fun v hv ↦ le_iSup₂_of_le (fun i ↦ (v i : ℝ)) hv le_rfl)
  refine iSup₂_le fun w hw ↦ ?_
  by_cases hall : ∀ i, w i ∈ I
  · exact le_iSup₂_of_le (fun i ↦ ⟨w i, hall i⟩) hw le_rfl
  · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    refine (iInf_le (fun i ↦ x i (w i)) i₀).trans ?_
    rw [hsupp i₀ (w i₀) hi₀]; exact unitInterval.nonneg'

/-- **Alpha-cut image theorem for Zadeh extensions** (`0 < α`): for a closed subset `I ⊆ ℝ` (in
particular any closed interval), regular fuzzy numbers `x : ι → FuzzyNumber` over a finite index
type `ι`, a continuous map `f : (ι → I) → ℝ`, and `0 < α`,
$$\widetilde{f}(\vec{\mathsf{x}})^{(\alpha)} =
  f\left[\prod_{i \in \iota} (\mathsf{x}_i^{(\alpha)} \cap I)\right].$$ -/
theorem zadehExt_alphaCut_eq_image {ι : Type*} [Finite ι] {I : Set ℝ} (hI : IsClosed I)
    {x : ι → FuzzyNumber} (hreg : ∀ i, (x i).IsRegular)
    {f : (ι → I) → ℝ} (hf : Continuous f) {α : unitInterval} (hα : 0 < α) :
    (zadehExt f (fun i ↦ (x i).restrictSet I)).alphaCut α =
      f '' {v : ι → I | ∀ i, (v i : ℝ) ∈ (x i).alphaCut α} := by
  ext y; constructor
  · intro hy; rw [FuzzyElem.mem_alphaCut_iff, zadehExt_apply] at hy
    rcases isEmpty_or_nonempty ι with _ | _
    · let v₀ : ι → I := isEmptyElim
      have hfv₀ : f v₀ = y := by
        by_contra hne
        have hbot : (⨆ (v : ι → I) (_ : f v = y), ⨅ i, (x i).restrictSet I (v i)) = 0 := by
          change _ = (⊥ : unitInterval); rw [iSup_eq_bot]; intro v; rw [iSup_eq_bot]; intro hv
          exact (hne (Subsingleton.elim v₀ v ▸ hv)).elim
        exact absurd (hbot ▸ hy) (not_le_of_gt hα)
      exact ⟨v₀, fun i ↦ isEmptyElim i, hfv₀⟩
    · have hα_pos : (0 : ℝ) < α := hα
      let α_half : unitInterval := ⟨(α : ℝ) / 2, by linarith [α.2.1], by linarith [α.2.2]⟩
      have hα_half : 0 < α_half := by change (0 : ℝ) < (α : ℝ) / 2; linarith
      let β : ℕ → unitInterval := fun k ↦
        ⟨(1 - 1 / ((k : ℝ) + 2)) * (α : ℝ), by
          have hinv := one_div_le_one_div_of_le (by norm_num)
            (by linarith [Nat.cast_nonneg (α := ℝ) k] : (2 : ℝ) ≤ (k : ℝ) + 2)
          nlinarith [α.2.1], by
          have hinv : 0 < 1 / ((k : ℝ) + 2) := by positivity
          nlinarith [α.2.1, α.2.2]⟩
      have hβ_lt : ∀ k, β k < α := fun k ↦ by
        change (1 - 1 / ((k : ℝ) + 2)) * (α : ℝ) < (α : ℝ)
        have hinv : 0 < 1 / ((k : ℝ) + 2) := by positivity
        linarith [mul_pos hinv hα_pos]
      have hβ_half : ∀ k, α_half ≤ β k := fun k ↦ by
        change (α : ℝ) / 2 ≤ (1 - 1 / ((k : ℝ) + 2)) * (α : ℝ)
        have hinv := one_div_le_one_div_of_le (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) k] : (2 : ℝ) ≤ (k : ℝ) + 2)
        nlinarith [α.2.1]
      have hβ_mono : Monotone β := fun m n hmn ↦ by
        change (1 - 1 / ((m : ℝ) + 2)) * (α : ℝ) ≤ (1 - 1 / ((n : ℝ) + 2)) * (α : ℝ)
        have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 2)
          (by linarith [(Nat.cast_le (α := ℝ)).mpr hmn] : (m : ℝ) + 2 ≤ (n : ℝ) + 2)
        nlinarith [α.2.1]
      have hex : ∀ k : ℕ, ∃ v : ι → I, f v = y ∧ ∀ i, β k ≤ x i (v i : ℝ) := fun k ↦ by
        have hlt := (hβ_lt k).trans_le hy; rw [lt_iSup_iff] at hlt; obtain ⟨v, hv⟩ := hlt
        rw [lt_iSup_iff] at hv; obtain ⟨hfv, hinf⟩ := hv
        refine ⟨v, hfv, fun i ↦ ?_⟩
        have hi := hinf.le.trans (iInf_le (fun j ↦ (x j).restrictSet I (v j)) i)
        rwa [FuzzyElem.restrictSet_apply] at hi
      choose v hv_eq hv_ge using hex
      let K : Set (ι → I) := Set.pi Set.univ fun i ↦ Subtype.val ⁻¹' ((x i).alphaCut α_half)
      have hK_compact : IsCompact K := isCompact_univ_pi fun i ↦ by
        rw [Subtype.isCompact_iff, Set.image_preimage_eq_inter_range, Subtype.range_coe]
        obtain ⟨l, r, _, hEq⟩ := (hreg i).1 α_half hα_half; exact hEq ▸ isCompact_Icc.inter_right hI
      obtain ⟨v_star, _, φ, hφ, htend⟩ :=
        hK_compact.tendsto_subseq fun k i _ ↦ FuzzyElem.mem_alphaCut_iff.mpr
          ((hβ_half k).trans (hv_ge k i))
      have hfv_star : f v_star = y := tendsto_nhds_unique ((hf.tendsto v_star).comp htend)
        ((funext fun k ↦ hv_eq (φ k) : (f ∘ v ∘ φ) = fun _ ↦ y) ▸ tendsto_const_nhds)
      refine ⟨v_star, fun i ↦ ?_, hfv_star⟩
      have hβ_le_star : ∀ m : ℕ, β m ≤ x i (v_star i : ℝ) := fun m ↦ by
        have hclosed := (hreg i).isClosed_alphaCut (hα_half.trans_le (hβ_half m))
        have hproj_cont : Continuous (fun w : ι → I ↦ (w i : ℝ)) :=
          continuous_subtype_val.comp (continuous_apply i)
        have hcoord : Filter.Tendsto (fun k ↦ (v (φ k) i : ℝ)) Filter.atTop
            (nhds (v_star i : ℝ)) := (hproj_cont.tendsto v_star).comp htend
        have hev : ∀ᶠ k in Filter.atTop, (v (φ k) i : ℝ) ∈ (x i).alphaCut (β m) :=
          Filter.eventually_atTop.mpr ⟨m, fun k hmk ↦ FuzzyElem.mem_alphaCut_iff.mpr
            ((hβ_mono (hmk.trans (hφ.id_le k))).trans (hv_ge (φ k) i))⟩
        exact FuzzyElem.mem_alphaCut_iff.mp (hclosed.mem_of_tendsto hcoord hev)
      rw [FuzzyElem.mem_alphaCut_iff, ← Subtype.coe_le_coe]
      by_contra hlt; push Not at hlt
      let δ : ℝ := (α : ℝ) - (x i (v_star i : ℝ) : ℝ)
      have hδ_pos : 0 < δ := sub_pos.mpr hlt
      obtain ⟨m, hm⟩ := exists_nat_gt ((α : ℝ) / δ)
      have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hdiv : (α : ℝ) / ((m : ℝ) + 2) < δ := by
        rw [div_lt_iff₀ hm_pos]
        have := (div_lt_iff₀ hδ_pos).mp (by linarith : (α : ℝ) / δ < (m : ℝ) + 2); linarith
      have hbm : ((β m : unitInterval) : ℝ) ≤ (x i (v_star i : ℝ) : ℝ) := hβ_le_star m
      change (1 - 1 / ((m : ℝ) + 2)) * (α : ℝ) ≤ (x i (v_star i : ℝ) : ℝ) at hbm
      have hcalc : (1 - 1 / ((m : ℝ) + 2)) * (α : ℝ) = (α : ℝ) - (α : ℝ) / ((m : ℝ) + 2) := by
        ring
      linarith
  · rintro ⟨v, hv, rfl⟩; rw [FuzzyElem.mem_alphaCut_iff, zadehExt_apply]
    refine le_iSup₂_of_le v rfl (le_iInf fun i ↦ ?_)
    rw [FuzzyElem.restrictSet_apply]
    exact FuzzyElem.mem_alphaCut_iff.mp (hv i)

/-- `Fin n`-indexed specialization of `zadehExt_alphaCut_eq_image` (with $\mathsf{x}_i^{(\alpha)}
\subseteq I$ automatically when `(x i).IsSupportedIn I`). -/
theorem zadehExtFin_alphaCut_eq_image {n : ℕ} {I : Set ℝ} (hI : IsClosed I)
    {x : Fin n → FuzzyNumber} (hreg : ∀ i, (x i).IsRegular)
    {f : (Fin n → I) → ℝ} (hf : Continuous f) {α : unitInterval} (hα : 0 < α) :
    (zadehExtFin f (fun i ↦ (x i).restrictSet I)).alphaCut α =
      f '' {v : Fin n → I | ∀ i, (v i : ℝ) ∈ (x i).alphaCut α} := by
  rw [zadehExtFin_eq_zadehExt]; exact zadehExt_alphaCut_eq_image hI hreg hf hα

/-- Ambient `ℝ`-domain form of `zadehExt_alphaCut_eq_image` for `g : (ι → ℝ) → ℝ` continuous on
`ι → I` with `x i` supported in `I`. -/
theorem zadehExt_real_alphaCut_eq_image {ι : Type*} [Finite ι] {I : Set ℝ} (hI : IsClosed I)
    {x : ι → FuzzyNumber} (hreg : ∀ i, (x i).IsRegular) (hsupp : ∀ i, (x i).IsSupportedIn I)
    {g : (ι → ℝ) → ℝ} (hg : Continuous (fun v : ι → I ↦ g (fun i ↦ (v i : ℝ))))
    {α : unitInterval} (hα : 0 < α) :
    (zadehExt g x).alphaCut α = g '' {w : ι → ℝ | ∀ i, w i ∈ (x i).alphaCut α} := by
  rw [zadehExt_eq_restrictSet_of_isSupportedIn hsupp g, zadehExt_alphaCut_eq_image hI hreg hg hα]
  ext y
  exact ⟨fun ⟨v, hv, hvy⟩ ↦ ⟨fun i ↦ (v i : ℝ), hv, hvy⟩, fun ⟨w, hw, hwy⟩ ↦
    ⟨fun i ↦ ⟨w i, FuzzyElem.alphaCut_subset_of_isSupportedIn (hsupp i) hα (hw i)⟩, hw, hwy⟩⟩

/-- At $\alpha = 0$, the $\alpha$-cut image identity holds if and only if `f : (ι → I) → ℝ` is
surjective onto `ℝ`. -/
theorem zadehExt_alphaCut_zero_eq_image_iff_surjective {ι : Type*} {I : Set ℝ}
    (x : ι → FuzzyNumber) (f : (ι → I) → ℝ) :
    (zadehExt f (fun i ↦ (x i).restrictSet I)).alphaCut 0 =
      f '' {v : ι → I | ∀ i, (v i : ℝ) ∈ (x i).alphaCut 0} ↔ Function.Surjective f := by
  have huniv : {v : ι → I | ∀ i, (v i : ℝ) ∈ (x i).alphaCut 0} = Set.univ :=
    Set.eq_univ_of_forall fun v i ↦ by simp
  rw [FuzzyElem.alphaCut_zero, huniv, Set.image_univ, eq_comm, Set.range_eq_univ]

/-- Non-degenerate counterexample at $\alpha = 0$: on the closed interval $I = [0, 1]$ with two
non-degenerate regular triangular fuzzy probabilities $\triangle_{0.2, 0.5, 0.8}$ and the
continuous monotone product map $f(v_0, v_1) = v_0 v_1$, all standing hypotheses hold, yet
$\widetilde{f}(\vec{\mathsf{x}})^{(0)} = \mathbb{R} \ne [0, 1] = f[\mathsf{x}_0^{(0)} \times
\mathsf{x}_1^{(0)}]$. -/
theorem zadehExt_alphaCut_zero_counterexample :
    let I : Set ℝ := Set.Icc 0 1
    let x : Fin 2 → FuzzyNumber := fun _ ↦ tri (1 / 5) (1 / 2) (4 / 5) (by norm_num) (by norm_num)
    let f : (Fin 2 → I) → ℝ := fun v ↦ (v 0 : ℝ) * (v 1 : ℝ)
    IsClosed I ∧ (∀ i, (x i).IsRegular) ∧ (∀ i, (x i).IsSupportedIn I) ∧
      Continuous f ∧ Monotone f ∧
      (zadehExt f (fun i ↦ (x i).restrictSet I)).alphaCut 0 = Set.univ ∧
      f '' {v : Fin 2 → I | ∀ i, (v i : ℝ) ∈ (x i).alphaCut 0} = Set.Icc 0 1 ∧
      (zadehExt f (fun i ↦ (x i).restrictSet I)).alphaCut 0 ≠
        f '' {v : Fin 2 → I | ∀ i, (v i : ℝ) ∈ (x i).alphaCut 0} := by
  dsimp only
  have hsupp : ∀ _ : Fin 2,
      (tri (1 / 5) (1 / 2) (4 / 5) (by norm_num) (by norm_num)).IsSupportedIn (Set.Icc 0 1) :=
    fun _ ↦ (isSupportedIn_tri (1 / 5) (1 / 2) (4 / 5) (by norm_num) (by norm_num)).mono
      (J := Set.Icc 0 1) (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have himg : (fun v : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (v 0 : ℝ) * (v 1 : ℝ)) ''
      {v : Fin 2 → Set.Icc (0 : ℝ) 1 |
        ∀ i, (v i : ℝ) ∈ (tri (1 / 5) (1 / 2) (4 / 5) (by norm_num) (by norm_num)).alphaCut 0} =
      Set.Icc 0 1 := by
    ext y; constructor
    · rintro ⟨v, _, rfl⟩
      exact ⟨mul_nonneg (v 0).2.1 (v 1).2.1,
        by nlinarith [(v 0).2.1, (v 0).2.2, (v 1).2.1, (v 1).2.2]⟩
    · intro hy
      refine ⟨![⟨y, hy⟩, ⟨1, zero_le_one, le_rfl⟩], fun _ ↦ by simp, ?_⟩
      simp
  have hf_cont : Continuous (fun v : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (v 0 : ℝ) * (v 1 : ℝ)) :=
    (continuous_subtype_val.comp (continuous_apply 0)).mul
      (continuous_subtype_val.comp (continuous_apply 1))
  have hf_mono : Monotone (fun v : Fin 2 → Set.Icc (0 : ℝ) 1 ↦ (v 0 : ℝ) * (v 1 : ℝ)) :=
    fun u v huv ↦ mul_le_mul (huv 0) (huv 1) (u 1).2.1 (v 0).2.1
  refine ⟨isClosed_Icc, fun _ ↦ isRegular_tri _ _ _ _ _, hsupp, hf_cont, hf_mono,
    FuzzyElem.alphaCut_zero _, himg, ?_⟩
  rw [FuzzyElem.alphaCut_zero, himg]; intro hEq
  have h2 : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := hEq ▸ Set.mem_univ (2 : ℝ); norm_num at h2

private noncomputable def alphaCutEndpointPath {ι : Type*} {I : Set ℝ} {x : ι → FuzzyNumber}
    (hreg : ∀ i, (x i).IsRegular) (hsupp : ∀ i, (x i).IsSupportedIn I)
    {α : unitInterval} (hα : 0 < α) (s : ℝ) : ι → I :=
  let t : unitInterval := Set.projIcc 0 1 zero_le_one s
  fun i ↦ ⟨(1 - (t : ℝ)) * (x i).leftEndpoint α + (t : ℝ) * (x i).rightEndpoint α, by
    have hlr := (hreg i).leftEndpoint_le_rightEndpoint hα
    have hmem : (1 - (t : ℝ)) * (x i).leftEndpoint α + (t : ℝ) * (x i).rightEndpoint α ∈
        (x i).alphaCut α := by
      rw [(hreg i).alphaCut_eq_Icc hα, Set.mem_Icc]
      exact ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
    exact FuzzyElem.alphaCut_subset_of_isSupportedIn (hsupp i) hα hmem⟩

private theorem continuous_alphaCutEndpointPath {ι : Type*} {I : Set ℝ} {x : ι → FuzzyNumber}
    (hreg : ∀ i, (x i).IsRegular) (hsupp : ∀ i, (x i).IsSupportedIn I)
    {α : unitInterval} (hα : 0 < α) : Continuous (alphaCutEndpointPath hreg hsupp hα) := by
  unfold alphaCutEndpointPath
  refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
  have hproj : Continuous (fun s : ℝ ↦ (Set.projIcc 0 1 zero_le_one s : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  fun_prop

private theorem alphaCutEndpointPath_mem {ι : Type*} {I : Set ℝ} {x : ι → FuzzyNumber}
    (hreg : ∀ i, (x i).IsRegular) (hsupp : ∀ i, (x i).IsSupportedIn I)
    {α : unitInterval} (hα : 0 < α) (s : ℝ) (i : ι) :
    (alphaCutEndpointPath hreg hsupp hα s i : ℝ) ∈ (x i).alphaCut α := by
  change (1 - (Set.projIcc 0 1 zero_le_one s : ℝ)) * (x i).leftEndpoint α +
      (Set.projIcc 0 1 zero_le_one s : ℝ) * (x i).rightEndpoint α ∈ (x i).alphaCut α
  let t : unitInterval := Set.projIcc 0 1 zero_le_one s
  have hlr := (hreg i).leftEndpoint_le_rightEndpoint hα
  rw [(hreg i).alphaCut_eq_Icc hα, Set.mem_Icc]
  exact ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩

private theorem alphaCut_mem_between_endpoints {ι : Type*} {I : Set ℝ} {x : ι → FuzzyNumber}
    (hreg : ∀ i, (x i).IsRegular) (hsupp : ∀ i, (x i).IsSupportedIn I)
    {α : unitInterval} (hα : 0 < α) {v : ι → I}
    (hv : ∀ i, (v i : ℝ) ∈ (x i).alphaCut α) :
    (fun i ↦ (x i).leftEndpointIn (hreg i) (hsupp i) hα) ≤ v ∧
      v ≤ fun i ↦ (x i).rightEndpointIn (hreg i) (hsupp i) hα :=
  ⟨fun i ↦ by
      have hvi := hv i; rw [(hreg i).alphaCut_eq_Icc hα] at hvi
      rw [← Subtype.coe_le_coe, FuzzyElem.coe_leftEndpointIn]; exact hvi.1,
    fun i ↦ by
      have hvi := hv i; rw [(hreg i).alphaCut_eq_Icc hα] at hvi
      rw [← Subtype.coe_le_coe, FuzzyElem.coe_rightEndpointIn]; exact hvi.2⟩

/-- **Endpoint $\alpha$-cut interval formula for continuous monotonically non-decreasing `f`**:
for `0 < α`, $\widetilde{f}(\vec{\mathsf{x}})^{(\alpha)} =
[f(\vec{\mathsf{x}}^{(\alpha, l)}), f(\vec{\mathsf{x}}^{(\alpha, r)})]$. -/
theorem zadehExt_alphaCut_eq_Icc_of_monotone {ι : Type*} [Finite ι] {I : Set ℝ} (hI : IsClosed I)
    {x : ι → FuzzyNumber} (hreg : ∀ i, (x i).IsRegular) (hsupp : ∀ i, (x i).IsSupportedIn I)
    {f : (ι → I) → ℝ} (hf : Continuous f) (hmono : Monotone f)
    {α : unitInterval} (hα : 0 < α) :
    (zadehExt f (fun i ↦ (x i).restrictSet I)).alphaCut α =
      Set.Icc (f fun i ↦ (x i).leftEndpointIn (hreg i) (hsupp i) hα)
        (f fun i ↦ (x i).rightEndpointIn (hreg i) (hsupp i) hα) := by
  rw [zadehExt_alphaCut_eq_image hI hreg hf hα]; refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    have hb := alphaCut_mem_between_endpoints hreg hsupp hα hv
    exact ⟨hmono hb.1, hmono hb.2⟩
  · intro y hy
    have hivt := intermediate_value_Icc zero_le_one
      (hf.comp (continuous_alphaCutEndpointPath hreg hsupp hα)).continuousOn
    have h0 : alphaCutEndpointPath hreg hsupp hα 0 =
        fun i ↦ (x i).leftEndpointIn (hreg i) (hsupp i) hα := by
      ext i; simp [alphaCutEndpointPath]
    have h1 : alphaCutEndpointPath hreg hsupp hα 1 =
        fun i ↦ (x i).rightEndpointIn (hreg i) (hsupp i) hα := by
      ext i; simp [alphaCutEndpointPath]
    rw [Function.comp_apply, Function.comp_apply, h0, h1] at hivt
    obtain ⟨s, _, rfl⟩ := hivt hy
    exact ⟨alphaCutEndpointPath hreg hsupp hα s, alphaCutEndpointPath_mem hreg hsupp hα s, rfl⟩

/-- `Fin n`-indexed specialization of `zadehExt_alphaCut_eq_Icc_of_monotone`. -/
theorem zadehExtFin_alphaCut_eq_Icc_of_monotone {n : ℕ} {I : Set ℝ} (hI : IsClosed I)
    {x : Fin n → FuzzyNumber} (hreg : ∀ i, (x i).IsRegular) (hsupp : ∀ i, (x i).IsSupportedIn I)
    {f : (Fin n → I) → ℝ} (hf : Continuous f) (hmono : Monotone f)
    {α : unitInterval} (hα : 0 < α) :
    (zadehExtFin f (fun i ↦ (x i).restrictSet I)).alphaCut α =
      Set.Icc (f fun i ↦ (x i).leftEndpointIn (hreg i) (hsupp i) hα)
        (f fun i ↦ (x i).rightEndpointIn (hreg i) (hsupp i) hα) := by
  rw [zadehExtFin_eq_zadehExt]; exact zadehExt_alphaCut_eq_Icc_of_monotone hI hreg hsupp hf hmono hα

/-- **Endpoint $\alpha$-cut interval formula for continuous monotonically non-increasing
(`Antitone`) `f`**: for `0 < α`, the endpoints reverse to
$\widetilde{f}(\vec{\mathsf{x}})^{(\alpha)} =
[f(\vec{\mathsf{x}}^{(\alpha, r)}), f(\vec{\mathsf{x}}^{(\alpha, l)})]$. -/
theorem zadehExt_alphaCut_eq_Icc_of_antitone {ι : Type*} [Finite ι] {I : Set ℝ} (hI : IsClosed I)
    {x : ι → FuzzyNumber} (hreg : ∀ i, (x i).IsRegular) (hsupp : ∀ i, (x i).IsSupportedIn I)
    {f : (ι → I) → ℝ} (hf : Continuous f) (hanti : Antitone f)
    {α : unitInterval} (hα : 0 < α) :
    (zadehExt f (fun i ↦ (x i).restrictSet I)).alphaCut α =
      Set.Icc (f fun i ↦ (x i).rightEndpointIn (hreg i) (hsupp i) hα)
        (f fun i ↦ (x i).leftEndpointIn (hreg i) (hsupp i) hα) := by
  rw [zadehExt_alphaCut_eq_image hI hreg hf hα]; refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    have hb := alphaCut_mem_between_endpoints hreg hsupp hα hv
    exact ⟨hanti hb.2, hanti hb.1⟩
  · intro y hy
    have hivt := intermediate_value_Icc' zero_le_one
      (hf.comp (continuous_alphaCutEndpointPath hreg hsupp hα)).continuousOn
    have h0 : alphaCutEndpointPath hreg hsupp hα 0 =
        fun i ↦ (x i).leftEndpointIn (hreg i) (hsupp i) hα := by
      ext i; simp [alphaCutEndpointPath]
    have h1 : alphaCutEndpointPath hreg hsupp hα 1 =
        fun i ↦ (x i).rightEndpointIn (hreg i) (hsupp i) hα := by
      ext i; simp [alphaCutEndpointPath]
    rw [Function.comp_apply, Function.comp_apply, h0, h1] at hivt
    obtain ⟨s, _, rfl⟩ := hivt hy
    exact ⟨alphaCutEndpointPath hreg hsupp hα s, alphaCutEndpointPath_mem hreg hsupp hα s, rfl⟩

/-- `Fin n`-indexed specialization of `zadehExt_alphaCut_eq_Icc_of_antitone`. -/
theorem zadehExtFin_alphaCut_eq_Icc_of_antitone {n : ℕ} {I : Set ℝ} (hI : IsClosed I)
    {x : Fin n → FuzzyNumber} (hreg : ∀ i, (x i).IsRegular) (hsupp : ∀ i, (x i).IsSupportedIn I)
    {f : (Fin n → I) → ℝ} (hf : Continuous f) (hanti : Antitone f)
    {α : unitInterval} (hα : 0 < α) :
    (zadehExtFin f (fun i ↦ (x i).restrictSet I)).alphaCut α =
      Set.Icc (f fun i ↦ (x i).rightEndpointIn (hreg i) (hsupp i) hα)
        (f fun i ↦ (x i).leftEndpointIn (hreg i) (hsupp i) hα) := by
  rw [zadehExtFin_eq_zadehExt]; exact zadehExt_alphaCut_eq_Icc_of_antitone hI hreg hsupp hf hanti hα

/-- Uniform unordered-interval (`Set.uIcc`) endpoint formula holding simultaneously whenever `f` is
either `Monotone` or `Antitone`. -/
theorem zadehExt_alphaCut_eq_uIcc {ι : Type*} [Finite ι] {I : Set ℝ} (hI : IsClosed I)
    {x : ι → FuzzyNumber} (hreg : ∀ i, (x i).IsRegular) (hsupp : ∀ i, (x i).IsSupportedIn I)
    {f : (ι → I) → ℝ} (hf : Continuous f) (hm : Monotone f ∨ Antitone f)
    {α : unitInterval} (hα : 0 < α) :
    (zadehExt f (fun i ↦ (x i).restrictSet I)).alphaCut α =
      Set.uIcc (f fun i ↦ (x i).leftEndpointIn (hreg i) (hsupp i) hα)
        (f fun i ↦ (x i).rightEndpointIn (hreg i) (hsupp i) hα) := by
  have hlr : (fun i ↦ (x i).leftEndpointIn (hreg i) (hsupp i) hα) ≤
      fun i ↦ (x i).rightEndpointIn (hreg i) (hsupp i) hα := fun i ↦ by
    rw [← Subtype.coe_le_coe, FuzzyElem.coe_leftEndpointIn, FuzzyElem.coe_rightEndpointIn]
    exact (hreg i).leftEndpoint_le_rightEndpoint hα
  rcases hm with hmono | hanti
  · rw [zadehExt_alphaCut_eq_Icc_of_monotone hI hreg hsupp hf hmono hα, Set.uIcc_of_le (hmono hlr)]
  · rw [zadehExt_alphaCut_eq_Icc_of_antitone hI hreg hsupp hf hanti hα, Set.uIcc_of_ge (hanti hlr)]

/-- Non-degenerate counterexample for monotonically non-increasing `f` with unreversed `Set.Icc`
endpoints: on $I = [0, 1]$ with the non-degenerate regular triangular fuzzy probability
$\mathsf{x} = \triangle_{0.2, 0.5, 0.8}$ and the probability complement $f(v) = 1 - v_0$ at interior
level $\alpha = 1 / 2 \in (0, 1)$, $\mathsf{x}^{(1/2)} = [7/20, 13/20]$ and
$\widetilde{f}(\mathsf{x})^{(1/2)} = [7/20, 13/20]$, whereas the unreversed interval
$[f(7/20), f(13/20)] = [13/20, 7/20]$ is empty. -/
theorem zadehExt_alphaCut_antitone_Icc_counterexample :
    let I : Set ℝ := Set.Icc 0 1
    let x : Fin 1 → FuzzyNumber := fun _ ↦ tri (1 / 5) (1 / 2) (4 / 5) (by norm_num) (by norm_num)
    let f : (Fin 1 → I) → ℝ := fun v ↦ 1 - (v 0 : ℝ)
    let α : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hα : (0 : unitInterval) < α := by change (0 : ℝ) < 1 / 2; norm_num
    have hreg : ∀ i, (x i).IsRegular :=
      fun _ ↦ isRegular_tri (1 / 5) (1 / 2) (4 / 5) (by norm_num) (by norm_num)
    have hsupp : ∀ i, (x i).IsSupportedIn I :=
      fun _ ↦ (isSupportedIn_tri (1 / 5) (1 / 2) (4 / 5) (by norm_num) (by norm_num)).mono
        (J := Set.Icc 0 1) (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    let x_l : Fin 1 → I := fun i ↦ (x i).leftEndpointIn (hreg i) (hsupp i) hα
    let x_r : Fin 1 → I := fun i ↦ (x i).rightEndpointIn (hreg i) (hsupp i) hα
    IsClosed I ∧ Continuous f ∧ Antitone f ∧
      (zadehExt f (fun i ↦ (x i).restrictSet I)).alphaCut α = Set.Icc (7 / 20 : ℝ) (13 / 20) ∧
      Set.Icc (f x_l) (f x_r) = ∅ ∧
      (zadehExt f (fun i ↦ (x i).restrictSet I)).alphaCut α ≠ Set.Icc (f x_l) (f x_r) := by
  dsimp only
  let I : Set ℝ := Set.Icc 0 1
  let x : Fin 1 → FuzzyNumber := fun _ ↦ tri (1 / 5) (1 / 2) (4 / 5) (by norm_num) (by norm_num)
  let f : (Fin 1 → I) → ℝ := fun v ↦ 1 - (v 0 : ℝ)
  let α : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hα : (0 : unitInterval) < α := by change (0 : ℝ) < 1 / 2; norm_num
  have hreg : ∀ i, (x i).IsRegular :=
    fun _ ↦ isRegular_tri (1 / 5) (1 / 2) (4 / 5) (by norm_num) (by norm_num)
  have hsupp : ∀ i, (x i).IsSupportedIn I :=
    fun _ ↦ (isSupportedIn_tri (1 / 5) (1 / 2) (4 / 5) (by norm_num) (by norm_num)).mono
      (J := Set.Icc 0 1) (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hf_cont : Continuous f :=
    continuous_const.sub (continuous_subtype_val.comp (continuous_apply 0))
  have hf_anti : Antitone f := fun u v huv ↦ sub_le_sub_left (Subtype.coe_le_coe.mpr (huv 0)) 1
  have hcut0 : (x 0).alphaCut α = Set.Icc (7 / 20 : ℝ) (13 / 20) := by
    have h := tri_alphaCut (1 / 5) (1 / 2) (4 / 5) (by norm_num) (by norm_num) hα
    convert h using 1; congr 1 <;> norm_num [α]
  obtain ⟨hl0, hr0⟩ := FuzzyElem.eq_endpoints_of_alphaCut_eq_Icc (by norm_num) hcut0
  have hactual : (zadehExt f (fun i ↦ (x i).restrictSet I)).alphaCut α =
      Set.Icc (7 / 20 : ℝ) (13 / 20) := by
    rw [zadehExt_alphaCut_eq_Icc_of_antitone isClosed_Icc hreg hsupp hf_cont hf_anti hα]
    have hfr : f (fun i ↦ (x i).rightEndpointIn (hreg i) (hsupp i) hα) = 7 / 20 := by
      change 1 - (((x 0).rightEndpointIn (hreg 0) (hsupp 0) hα : I) : ℝ) = 7 / 20
      rw [FuzzyElem.coe_rightEndpointIn]; linarith
    have hfl : f (fun i ↦ (x i).leftEndpointIn (hreg i) (hsupp i) hα) = 13 / 20 := by
      change 1 - (((x 0).leftEndpointIn (hreg 0) (hsupp 0) hα : I) : ℝ) = 13 / 20
      rw [FuzzyElem.coe_leftEndpointIn]; linarith
    rw [hfr, hfl]
  have hempty : Set.Icc (f fun i ↦ (x i).leftEndpointIn (hreg i) (hsupp i) hα)
      (f fun i ↦ (x i).rightEndpointIn (hreg i) (hsupp i) hα) = ∅ := by
    refine Set.Icc_eq_empty_of_lt ?_
    change 1 - (((x 0).rightEndpointIn (hreg 0) (hsupp 0) hα : I) : ℝ) <
      1 - (((x 0).leftEndpointIn (hreg 0) (hsupp 0) hα : I) : ℝ)
    rw [FuzzyElem.coe_rightEndpointIn, FuzzyElem.coe_leftEndpointIn]; linarith
  refine ⟨isClosed_Icc, hf_cont, hf_anti, hactual, hempty, ?_⟩
  rw [hactual, hempty]; intro hEq
  have hmem : (7 / 20 : ℝ) ∈ (∅ : Set ℝ) :=
    hEq ▸ (⟨le_rfl, by norm_num⟩ : (7 / 20 : ℝ) ∈ Set.Icc _ _)
  exact hmem

end Papers.arxiv_2507_02886
