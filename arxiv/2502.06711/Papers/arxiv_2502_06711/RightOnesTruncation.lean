module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, "Operator
   $\ell^\infty \to \ell^\infty$ norm of products of random matrices", arXiv:2502.06711v2,
   https://arxiv.org/abs/2502.06711v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2502_06711.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2502_06711.ProductSplitting

/-!
# Truncation, Sup-Norm Helpers, and Tail Fourth-Moment Bounds for Weighted Row Sums

This module collects the row-supremum norm API, analytic Taylor inequalities for `exp` and `log`,
threshold truncation definitions `truncFn`, `tailFn`, `truncB`, `tailB`, `barB`, `centTailB`, and
the fourth-moment estimate for centered truncated tails used in Step 1 of `\label{p.A1}`.

All results are proved in Lean under standard Lean axioms.

## Main declarations

* `rowSupNorm`: supremum of `|u i|` over `i : Fin m`, with `rowSupNorm_def`, `le_rowSupNorm`,
  `rowSupNorm_le_iff`, `exists_abs_eq_rowSupNorm`, `continuous_rowSupNorm`,
  `abs_rowSupNorm_sub_le`, and `rowSupNorm_mul_nonneg`.
* `truncFn`, `tailFn`, `truncB`, `tailB`, `barB`, `centTailB`: threshold-$n^{1/4}$ truncation and
  centered-tail decompositions for random arrays.
* `sub_barB_eq_centTailB`: decomposition `B i j ω - barB μ B n i j ω = centTailB μ B n i j ω`.
* `centTailB_row_fourth_moment_le`: fourth-moment upper bound for weighted row sums of
  `centTailB` in terms of `M₄ = ∫ ω, (B 0 0 ω) ^ 4 ∂μ` and `∑ j, (a j) ^ 4`.

## Source correspondence

Supports Step 1 of `\label{p.A1}` in `\label{s.P1}` of Jean-Christophe Mourrat, *Operator
$\ell^\infty \to \ell^\infty$ norm of products of random matrices* (`arXiv:2502.06711`),
`matrix_norms.tex` lines 1490--1538.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2502_06711

/-! ### 1. Analytic, Row-Supremum, and Moment Helpers -/

section AnalyticHelpers

/-- Quadratic Taylor remainder bound `|exp x - (1 + x + x^2 / 2)| ≤ |x|^3` for `|x| ≤ 1`. -/
lemma abs_exp_sub_quad_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 := by
  have hb := Real.exp_bound hx (n := 3) (by decide)
  have hsum : (∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ)) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  refine hb.trans ?_
  have hfrac : ((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ)) ≤ 1 := by
    norm_num [Nat.factorial]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg x) 3) hfrac

/-- Quadratic remainder bound `|log (1 + u) - u| ≤ 2 * u^2` for `u ≥ -1 / 2`. -/
lemma abs_log_one_add_sub_le {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hpos : 0 < 1 + u := by linarith
  rw [abs_le]
  constructor
  · have hlow := Real.one_sub_inv_le_log_of_pos hpos
    have hdiff : u - 2 * u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
      rw [le_sub_iff_add_le, ← sub_nonneg]
      have h1 : 1 - (u - 2 * u ^ 2 + (1 + u)⁻¹) = u ^ 2 * (1 + 2 * u) / (1 + u) := by
        field_simp [hpos.ne']
        ring
      rw [h1]
      exact div_nonneg (mul_nonneg (sq_nonneg u) (by linarith)) hpos.le
    linarith
  · have hup := Real.log_le_sub_one_of_pos hpos
    nlinarith [sq_nonneg u]

/-- Fourth-power triangle estimate `(u - v)^4 ≤ 8 * (u^4 + v^4)`. -/
lemma sub_fourth_pow_le (u v : ℝ) : (u - v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
  have h1 : (u - v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u + v)]
  have h2 : (u ^ 2 + v ^ 2) ^ 2 ≤ 2 * (u ^ 4 + v ^ 4) := by nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
  calc (u - v) ^ 4 = ((u - v) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (u ^ 2 + v ^ 2)) ^ 2 := sq_le_sq' (by nlinarith [sq_nonneg u, sq_nonneg v]) h1
    _ = 4 * (u ^ 2 + v ^ 2) ^ 2 := by ring
    _ ≤ 4 * (2 * (u ^ 4 + v ^ 4)) := by linarith
    _ = 8 * (u ^ 4 + v ^ 4) := by ring

/-- Elementary comparison `|x|^3 ≤ 1 + x^4` for all real `x`. -/
lemma abs_cube_le_one_add_fourth (x : ℝ) : |x| ^ 3 ≤ 1 + x ^ 4 := by
  rcases le_or_gt |x| 1 with hx | hx
  · have h3 : |x| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    have h4 : 0 ≤ x ^ 4 := by positivity
    linarith
  · have h34 : |x| ^ 3 ≤ |x| ^ 4 := by
      calc |x| ^ 3 = |x| ^ 3 * 1 := (mul_one _).symm
        _ ≤ |x| ^ 3 * |x| := mul_le_mul_of_nonneg_left hx.le (pow_nonneg (abs_nonneg x) 3)
        _ = |x| ^ 4 := by ring
    have h4 : |x| ^ 4 = x ^ 4 := by
      calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
        _ = (x ^ 2) ^ 2 := by rw [sq_abs]
        _ = x ^ 4 := by ring
    linarith

/-- Lower bound `n ≤ ∑ j, (a j)^4` whenever `∑ j : Fin n, (a j)^2 = n`. -/
lemma natCast_le_sum_fourth_of_sum_sq {n : ℕ} {a : Fin n → ℝ}
    (ha : ∑ j : Fin n, (a j) ^ 2 = (n : ℝ)) :
    (n : ℝ) ≤ ∑ j : Fin n, (a j) ^ 4 := by
  have hnn : 0 ≤ ∑ j : Fin n, ((a j) ^ 2 - 1) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexp : (∑ j : Fin n, ((a j) ^ 2 - 1) ^ 2) =
      (∑ j : Fin n, (a j) ^ 4) - 2 * (∑ j : Fin n, (a j) ^ 2) + (n : ℝ) := by
    have h1 : ∀ j : Fin n, ((a j) ^ 2 - 1) ^ 2 = ((a j) ^ 4 - 2 * (a j) ^ 2) + 1 :=
      fun j ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith

/-- Supremum norm `max_{i : Fin m} |u i|` of a finite real vector `u : Fin m → ℝ`. -/
def rowSupNorm {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin m)).sup fun i ↦ ‖u i‖₊ : ℝ≥0) : ℝ)

theorem rowSupNorm_def {m : ℕ} (u : Fin m → ℝ) :
    rowSupNorm u = (((Finset.univ : Finset (Fin m)).sup fun i ↦ ‖u i‖₊ : ℝ≥0) : ℝ) := by
  rfl

/-- Every coordinate magnitude `|u i|` is at most `rowSupNorm u`. -/
lemma le_rowSupNorm {m : ℕ} (u : Fin m → ℝ) (i : Fin m) :
    |u i| ≤ rowSupNorm u := by
  rw [rowSupNorm_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k : Fin m ↦ ‖u k‖₊) (Finset.mem_univ i))

/-- Nonnegative characterization of `rowSupNorm u ≤ b`. -/
lemma rowSupNorm_le_iff {m : ℕ} {u : Fin m → ℝ} {b : ℝ} (hb : 0 ≤ b) :
    rowSupNorm u ≤ b ↔ ∀ i : Fin m, |u i| ≤ b := by
  lift b to ℝ≥0 using hb
  rw [rowSupNorm_def, NNReal.coe_le_coe, Finset.sup_le_iff]
  simp [← NNReal.coe_le_coe]

/-- `rowSupNorm u` is nonnegative. -/
lemma rowSupNorm_nonneg {m : ℕ} (u : Fin m → ℝ) : 0 ≤ rowSupNorm u := by
  rw [rowSupNorm_def]
  exact NNReal.coe_nonneg _

/-- Scaling `u` by a nonnegative scalar `c ≥ 0` scales `rowSupNorm u` by `c`. -/
lemma rowSupNorm_mul_nonneg {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (u : Fin m → ℝ) :
    rowSupNorm (fun i ↦ c * u i) = c * rowSupNorm u := by
  refine le_antisymm ?_ ?_
  · rw [rowSupNorm_le_iff (mul_nonneg hc (rowSupNorm_nonneg u))]
    intro i
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (le_rowSupNorm u i) hc
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simpa using rowSupNorm_nonneg (fun i ↦ (0 : ℝ) * u i)
    · rw [← le_div_iff₀' hc_pos, rowSupNorm_le_iff (div_nonneg (rowSupNorm_nonneg _) hc)]
      intro i
      rw [le_div_iff₀' hc_pos]
      calc c * |u i| = |c| * |u i| := by rw [abs_of_nonneg hc]
        _ = |c * u i| := (abs_mul c (u i)).symm
        _ ≤ rowSupNorm (fun k ↦ c * u k) := le_rowSupNorm (fun k ↦ c * u k) i

/-- For `1 ≤ m`, `rowSupNorm v` is attained at some index `i : Fin m`. -/
lemma exists_abs_eq_rowSupNorm {m : ℕ} (hm : 1 ≤ m) (v : Fin m → ℝ) :
    ∃ i : Fin m, |v i| = rowSupNorm v := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun k : Fin m ↦ ‖v k‖₊)
  refine ⟨i, ?_⟩
  rw [rowSupNorm_def, ← Finset.sup'_eq_sup hne, hi, coe_nnNorm, Real.norm_eq_abs]

/-- For `1 ≤ m`, `rowSupNorm v` equals `Finset.univ.sup' hne (fun i ↦ |v i|)`. -/
lemma rowSupNorm_eq_sup' {m : ℕ} (hm : 1 ≤ m) (v : Fin m → ℝ) :
    rowSupNorm v =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun i ↦ |v i|) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  refine le_antisymm ?_ (Finset.sup'_le hne _ fun i _ ↦ le_rowSupNorm v i)
  have hnn : 0 ≤ Finset.univ.sup' hne (fun i ↦ |v i|) :=
    (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |v i|) (Finset.mem_univ ⟨0, hm⟩))
  rw [rowSupNorm_le_iff hnn]
  exact fun i ↦ Finset.le_sup' (fun i ↦ |v i|) (Finset.mem_univ i)

/-- Continuity of `rowSupNorm : (Fin m → ℝ) → ℝ`. -/
lemma continuous_rowSupNorm (m : ℕ) : Continuous (rowSupNorm (m := m)) := by
  have heq : (rowSupNorm (m := m)) =
      fun u ↦ (((Finset.univ : Finset (Fin m)).sup fun i ↦ ‖u i‖₊ : ℝ≥0) : ℝ) :=
    funext rowSupNorm_def
  rw [heq]
  refine NNReal.continuous_coe.comp ?_
  suffices ∀ s : Finset (Fin m),
      Continuous (fun u : Fin m → ℝ ↦ s.sup fun i ↦ ‖u i‖₊) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i₀ t _ ih =>
    simp_rw [Finset.sup_insert]
    exact ((continuous_apply i₀).nnNorm).sup ih

/-- Finite union bound for `Measure.real` over a `Finset`. -/
lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (E : ι → Set Ω) :
    μ.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, μ.real (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ t hi₀ ih =>
    have hunion : (⋃ i ∈ insert i₀ t, E i) = E i₀ ∪ ⋃ i ∈ t, E i := by ext; simp
    rw [hunion, Finset.sum_insert hi₀]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

/-- Reverse triangle inequality for `rowSupNorm`. -/
lemma abs_rowSupNorm_sub_le {m : ℕ} (u v : Fin m → ℝ) :
    |rowSupNorm u - rowSupNorm v| ≤ rowSupNorm (fun i ↦ u i - v i) := by
  have hnn_v : 0 ≤ rowSupNorm v := rowSupNorm_nonneg v
  have hnn_u : 0 ≤ rowSupNorm u := rowSupNorm_nonneg u
  have hnn_d : 0 ≤ rowSupNorm (fun i ↦ u i - v i) := rowSupNorm_nonneg _
  have huv : rowSupNorm u ≤ rowSupNorm v + rowSupNorm (fun i ↦ u i - v i) := by
    rw [rowSupNorm_le_iff (add_nonneg hnn_v hnn_d)]
    intro i
    calc |u i| = |v i + (u i - v i)| := by ring_nf
      _ ≤ |v i| + |u i - v i| := abs_add_le _ _
      _ ≤ rowSupNorm v + rowSupNorm (fun k ↦ u k - v k) :=
        add_le_add (le_rowSupNorm v i) (le_rowSupNorm (fun k ↦ u k - v k) i)
  have hvu : rowSupNorm v ≤ rowSupNorm u + rowSupNorm (fun i ↦ u i - v i) := by
    rw [rowSupNorm_le_iff (add_nonneg hnn_u hnn_d)]
    intro i
    calc |v i| = |u i - (u i - v i)| := by ring_nf
      _ ≤ |u i| + |u i - v i| := abs_sub _ _
      _ ≤ rowSupNorm u + rowSupNorm (fun k ↦ u k - v k) :=
        add_le_add (le_rowSupNorm u i) (le_rowSupNorm (fun k ↦ u k - v k) i)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Truncation `x 1_{|x| ≤ c}` at threshold `c`. -/
def truncFn (c x : ℝ) : ℝ :=
  if |x| ≤ c then x else 0

theorem truncFn_def (c x : ℝ) : truncFn c x = if |x| ≤ c then x else 0 := by rfl

/-- Tail `x - truncFn c x` outside `[-c, c]`. -/
def tailFn (c x : ℝ) : ℝ :=
  x - truncFn c x

theorem tailFn_def (c x : ℝ) : tailFn c x = x - truncFn c x := by rfl

/-- Measurability of `truncFn c`. -/
lemma measurable_truncFn (c : ℝ) : Measurable (truncFn c) := by
  have heq : truncFn c = fun x ↦ if |x| ≤ c then x else 0 := funext (truncFn_def c)
  rw [heq]
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_id measurable_const

/-- Measurability of `tailFn c`. -/
lemma measurable_tailFn (c : ℝ) : Measurable (tailFn c) := by
  have heq : tailFn c = fun x ↦ x - truncFn c x := funext (tailFn_def c)
  rw [heq]
  exact measurable_id.sub (measurable_truncFn c)

/-- Uniform bound `|truncFn c x| ≤ c` for `0 ≤ c`. -/
lemma abs_truncFn_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : |truncFn c x| ≤ c := by
  rw [truncFn_def]
  split_ifs with h
  · exact h
  · simpa using hc

/-- Pointwise bound `|truncFn c x| ≤ |x|`. -/
lemma abs_truncFn_le_abs (c x : ℝ) : |truncFn c x| ≤ |x| := by
  rw [truncFn_def]
  split_ifs <;> simp

/-- Orthogonality identity `truncFn c x * tailFn c x = 0`. -/
lemma truncFn_mul_tailFn (c x : ℝ) : truncFn c x * tailFn c x = 0 := by
  rw [tailFn_def, truncFn_def]
  split_ifs <;> ring

/-- Pythagorean identity `x^2 = (truncFn c x)^2 + (tailFn c x)^2`. -/
lemma sq_eq_sq_truncFn_add_sq_tailFn (c x : ℝ) :
    x ^ 2 = (truncFn c x) ^ 2 + (tailFn c x) ^ 2 := by
  have hx : x = truncFn c x + tailFn c x := by rw [tailFn_def]; ring
  calc x ^ 2 = (truncFn c x + tailFn c x) ^ 2 := by rw [← hx]
    _ = (truncFn c x) ^ 2 + (tailFn c x) ^ 2 + 2 * (truncFn c x * tailFn c x) := by ring
    _ = (truncFn c x) ^ 2 + (tailFn c x) ^ 2 := by rw [truncFn_mul_tailFn, mul_zero, add_zero]

/-- Fourth-power domination `(tailFn c x)^4 ≤ x^4`. -/
lemma tailFn_fourth_le (c x : ℝ) : (tailFn c x) ^ 4 ≤ x ^ 4 := by
  rw [tailFn_def, truncFn_def]
  split_ifs
  · rw [sub_self, zero_pow (by decide : 4 ≠ 0)]; positivity
  · rw [sub_zero]

/-- Chebyshev-type pointwise bound `(tailFn c x)^2 ≤ x^4 / c^2` for `0 < c`. -/
lemma tailFn_sq_le_div {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (tailFn c x) ^ 2 ≤ x ^ 4 / c ^ 2 := by
  rw [tailFn_def, truncFn_def]
  split_ifs with h
  · rw [sub_self, zero_pow two_ne_zero]
    positivity
  · push Not at h
    rw [sub_zero, le_div_iff₀ (sq_pos_of_pos hc)]
    have hc2 : c ^ 2 ≤ x ^ 2 := by
      calc c ^ 2 ≤ |x| ^ 2 := sq_le_sq' (by linarith) h.le
        _ = x ^ 2 := sq_abs x
    nlinarith [sq_nonneg x]

/-- Integrability of powers `1..4` of an `L^4` random variable on a probability space. -/
lemma integrable_pow_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ) :
    Integrable X μ ∧ Integrable (fun ω ↦ (X ω) ^ 2) μ ∧
      Integrable (fun ω ↦ (X ω) ^ 3) μ ∧ Integrable (fun ω ↦ (X ω) ^ 4) μ := by
  have h1 : MemLp X 1 μ := hX.mono_exponent (by norm_num)
  have h2 : MemLp X 2 μ := hX.mono_exponent (by norm_num)
  have h3 : MemLp X 3 μ := hX.mono_exponent (by norm_num)
  refine ⟨memLp_one_iff_integrable.mp h1, h2.integrable_sq, ?_, ?_⟩
  · have hn3 := h3.integrable_norm_pow (by decide : 3 ≠ 0)
    exact hn3.mono' (hX.aestronglyMeasurable.pow 3)
      (ae_of_all _ fun ω ↦ by simp [norm_pow])
  · have hn4 := hX.integrable_norm_pow (by decide : 4 ≠ 0)
    exact hn4.mono' (hX.aestronglyMeasurable.pow 4)
      (ae_of_all _ fun ω ↦ by simp [norm_pow])

/-- Exact second moment and fourth-moment inequality for sums of independent centered `L^4`
random variables. -/
lemma integral_sq_and_fourth_sum_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (hindep : iIndepFun X μ) (hL4 : ∀ j, MemLp (X j) 4 μ)
    (hmean : ∀ j, ∫ ω, X j ω ∂μ = 0) (s : Finset ι) :
    (∫ ω, (∑ j ∈ s, X j ω) ^ 2 ∂μ = ∑ j ∈ s, ∫ ω, (X j ω) ^ 2 ∂μ) ∧
      ∫ ω, (∑ j ∈ s, X j ω) ^ 4 ∂μ ≤
        (∑ j ∈ s, ∫ ω, (X j ω) ^ 4 ∂μ) + 6 * (∑ j ∈ s, ∫ ω, (X j ω) ^ 2 ∂μ) ^ 2 := by
  classical
  have hmeas : ∀ j, AEMeasurable (X j) μ := fun j ↦ (hL4 j).aemeasurable
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert i s hi ih =>
    let S : Ω → ℝ := fun ω ↦ ∑ j ∈ s, X j ω
    have hS_L4 : MemLp S 4 μ := memLp_finsetSum s fun j _ ↦ hL4 j
    obtain ⟨hXi1, hXi2, hXi3, hXi4⟩ := integrable_pow_of_memLp_four (hL4 i)
    obtain ⟨hS1, hS2, hS3, hS4⟩ := integrable_pow_of_memLp_four hS_L4
    have hS_mean : ∫ ω, S ω ∂μ = 0 := by
      dsimp only [S]
      rw [integral_finsetSum s fun j _ ↦ (integrable_pow_of_memLp_four (hL4 j)).1]
      exact Finset.sum_eq_zero fun j _ ↦ hmean j
    have hS_eq : (∑ j ∈ s, X j) = S := by ext ω; simp [S]
    have hind : IndepFun (X i) S μ :=
      hS_eq ▸ (hindep.indepFun_finsetSum_of_notMem₀ hmeas hi).symm
    have hind22 : IndepFun (fun ω ↦ (X i ω) ^ 2) (fun ω ↦ (S ω) ^ 2) μ :=
      hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have hind13 : IndepFun (X i) (fun ω ↦ (S ω) ^ 3) μ :=
      hind.comp measurable_id (measurable_id.pow_const 3)
    have hind31 : IndepFun (fun ω ↦ (X i ω) ^ 3) S μ :=
      hind.comp (measurable_id.pow_const 3) measurable_id
    have hmul11 : Integrable (fun ω ↦ X i ω * S ω) μ := IndepFun.integrable_mul hind hXi1 hS1
    have hmul22 : Integrable (fun ω ↦ (X i ω) ^ 2 * (S ω) ^ 2) μ :=
      IndepFun.integrable_mul hind22 hXi2 hS2
    have hmul13 : Integrable (fun ω ↦ X i ω * (S ω) ^ 3) μ :=
      IndepFun.integrable_mul hind13 hXi1 hS3
    have hmul31 : Integrable (fun ω ↦ (X i ω) ^ 3 * S ω) μ :=
      IndepFun.integrable_mul hind31 hXi3 hS1
    have hint11 : ∫ ω, X i ω * S ω ∂μ = 0 := by
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind
        hXi1.aestronglyMeasurable hS1.aestronglyMeasurable, hmean i, zero_mul]
    have hint13 : ∫ ω, X i ω * (S ω) ^ 3 ∂μ = 0 := by
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind13
        hXi1.aestronglyMeasurable hS3.aestronglyMeasurable, hmean i, zero_mul]
    have hint31 : ∫ ω, (X i ω) ^ 3 * S ω ∂μ = 0 := by
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind31
        hXi3.aestronglyMeasurable hS1.aestronglyMeasurable, hS_mean, mul_zero]
    have hint22 : ∫ ω, (X i ω) ^ 2 * (S ω) ^ 2 ∂μ =
        (∫ ω, (X i ω) ^ 2 ∂μ) * ∫ ω, (S ω) ^ 2 ∂μ :=
      IndepFun.integral_fun_mul_eq_mul_integral hind22
        hXi2.aestronglyMeasurable hS2.aestronglyMeasurable
    have h2_int : Integrable (fun ω ↦ (X i ω) ^ 2 + (S ω) ^ 2) μ := hXi2.add hS2
    have hmul11_2 : Integrable (fun ω ↦ 2 * (X i ω * S ω)) μ := hmul11.const_mul 2
    have h4_int : Integrable (fun ω ↦ (X i ω) ^ 4 + (S ω) ^ 4) μ := hXi4.add hS4
    have hmul22_6 : Integrable (fun ω ↦ 6 * ((X i ω) ^ 2 * (S ω) ^ 2)) μ := hmul22.const_mul 6
    have h422_int : Integrable
        (fun ω ↦ ((X i ω) ^ 4 + (S ω) ^ 4) + 6 * ((X i ω) ^ 2 * (S ω) ^ 2)) μ :=
      h4_int.add hmul22_6
    have hmul13_4 : Integrable (fun ω ↦ 4 * (X i ω * (S ω) ^ 3)) μ := hmul13.const_mul 4
    have hmul31_4 : Integrable (fun ω ↦ 4 * ((X i ω) ^ 3 * S ω)) μ := hmul31.const_mul 4
    have h1331_int : Integrable
        (fun ω ↦ 4 * (X i ω * (S ω) ^ 3) + 4 * ((X i ω) ^ 3 * S ω)) μ :=
      hmul13_4.add hmul31_4
    constructor
    · have hsq_eq : (fun ω ↦ (∑ j ∈ insert i s, X j ω) ^ 2) =
          fun ω ↦ ((X i ω) ^ 2 + (S ω) ^ 2) + 2 * (X i ω * S ω) := by
        ext ω; rw [Finset.sum_insert hi]; dsimp only [S]; ring
      rw [hsq_eq, integral_add h2_int hmul11_2, integral_add hXi2 hS2,
        integral_const_mul, hint11, mul_zero, add_zero, ih.1, Finset.sum_insert hi]
    · have h4_eq : (fun ω ↦ (∑ j ∈ insert i s, X j ω) ^ 4) =
          fun ω ↦ (((X i ω) ^ 4 + (S ω) ^ 4) + 6 * ((X i ω) ^ 2 * (S ω) ^ 2)) +
            (4 * (X i ω * (S ω) ^ 3) + 4 * ((X i ω) ^ 3 * S ω)) := by
        ext ω; rw [Finset.sum_insert hi]; dsimp only [S]; ring
      rw [h4_eq, integral_add h422_int h1331_int,
        integral_add h4_int hmul22_6, integral_add hXi4 hS4,
        integral_add hmul13_4 hmul31_4,
        integral_const_mul, integral_const_mul, integral_const_mul,
        hint13, hint31, hint22, mul_zero, add_zero, add_zero, ih.1]
      have hXi2_nn : 0 ≤ ∫ ω, (X i ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hS2_nn : 0 ≤ ∑ j ∈ s, ∫ ω, (X j ω) ^ 2 ∂μ :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      nlinarith [ih.2, sq_nonneg (∫ ω, (X i ω) ^ 2 ∂μ), mul_nonneg hXi2_nn hS2_nn]

end AnalyticHelpers

/-! ### 2. Truncated Array Definitions and Tail Fourth-Moment Bound -/

section TruncationDefinitions

/-- Truncation `B i j ω * 1_{|B i j ω| ≤ n^{1/4}}` of random array entry `B i j`. -/
def truncB {Ω : Type*} (B : ℕ → ℕ → Ω → ℝ) (n i j : ℕ) (ω : Ω) : ℝ :=
  truncFn ((n : ℝ) ^ ((1 : ℝ) / 4)) (B i j ω)

theorem truncB_def {Ω : Type*} (B : ℕ → ℕ → Ω → ℝ) (n i j : ℕ) (ω : Ω) :
    truncB B n i j ω = truncFn ((n : ℝ) ^ ((1 : ℝ) / 4)) (B i j ω) := by
  rfl

/-- Untruncated tail `B i j ω - truncB B n i j ω` of random array entry `B i j`. -/
def tailB {Ω : Type*} (B : ℕ → ℕ → Ω → ℝ) (n i j : ℕ) (ω : Ω) : ℝ :=
  tailFn ((n : ℝ) ^ ((1 : ℝ) / 4)) (B i j ω)

theorem tailB_def {Ω : Type*} (B : ℕ → ℕ → Ω → ℝ) (n i j : ℕ) (ω : Ω) :
    tailB B n i j ω = tailFn ((n : ℝ) ^ ((1 : ℝ) / 4)) (B i j ω) := by
  rfl

/-- Centered truncated array entry `truncB B n i j ω - ∫ ω', truncB B n 0 0 ω' ∂μ`. -/
def barB {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (B : ℕ → ℕ → Ω → ℝ)
    (n i j : ℕ) (ω : Ω) : ℝ :=
  truncB B n i j ω - ∫ ω', truncB B n 0 0 ω' ∂μ

theorem barB_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (B : ℕ → ℕ → Ω → ℝ)
    (n i j : ℕ) (ω : Ω) :
    barB μ B n i j ω = truncB B n i j ω - ∫ ω', truncB B n 0 0 ω' ∂μ := by
  rfl

/-- Centered tail entry `tailB B n i j ω - ∫ ω', tailB B n 0 0 ω' ∂μ`. -/
def centTailB {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (B : ℕ → ℕ → Ω → ℝ)
    (n i j : ℕ) (ω : Ω) : ℝ :=
  tailB B n i j ω - ∫ ω', tailB B n 0 0 ω' ∂μ

theorem centTailB_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (B : ℕ → ℕ → Ω → ℝ)
    (n i j : ℕ) (ω : Ω) :
    centTailB μ B n i j ω = tailB B n i j ω - ∫ ω', tailB B n 0 0 ω' ∂μ := by
  rfl

/-- Pointwise decomposition `truncB B n i j ω + tailB B n i j ω = B i j ω`. -/
lemma truncB_add_tailB {Ω : Type*} (B : ℕ → ℕ → Ω → ℝ) (n i j : ℕ) (ω : Ω) :
    truncB B n i j ω + tailB B n i j ω = B i j ω := by
  rw [truncB_def, tailB_def, tailFn_def]
  ring

/-- Centered truncation-tail decomposition `B i j ω - barB μ B n i j ω = centTailB μ B n i j ω`. -/
lemma sub_barB_eq_centTailB {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℕ → ℕ → Ω → ℝ} (hB0 : Integrable (B 0 0) μ) (hmean : ∫ ω, B 0 0 ω ∂μ = 0)
    (n i j : ℕ) (ω : Ω) :
    B i j ω - barB μ B n i j ω = centTailB μ B n i j ω := by
  have htr_int : Integrable (truncB B n 0 0) μ :=
    hB0.norm.mono' ((measurable_truncFn _).comp_aemeasurable hB0.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω' ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, truncB_def]
        exact abs_truncFn_le_abs _ _)
  have htl_int : Integrable (tailB B n 0 0) μ := by
    have heq : tailB B n 0 0 = fun ω' ↦ B 0 0 ω' - truncB B n 0 0 ω' :=
      funext fun ω' ↦ by rw [tailB_def, truncB_def, tailFn_def]
    exact heq ▸ hB0.sub htr_int
  have hsum_int : ∫ ω', truncB B n 0 0 ω' ∂μ + ∫ ω', tailB B n 0 0 ω' ∂μ = 0 := by
    rw [← integral_add htr_int htl_int]
    have heq : (fun ω' ↦ truncB B n 0 0 ω' + tailB B n 0 0 ω') = B 0 0 :=
      funext (truncB_add_tailB B n 0 0)
    rw [heq, hmean]
  have hbij := truncB_add_tailB B n i j ω
  rw [barB_def, centTailB_def]
  linarith

/-- Fourth-moment bound for weighted row sums of centered tail entries `centTailB`. -/
lemma centTailB_row_fourth_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (Function.uncurry B) μ)
    (hiid : ∀ i j, IdentDistrib (B i j) (B 0 0) μ μ)
    (hmom4 : MemLp (B 0 0) 4 μ) {n : ℕ} (hn : 1 ≤ n) (i : ℕ)
    {a : Fin n → ℝ} (ha_sq : ∑ j : Fin n, (a j) ^ 2 = (n : ℝ)) :
    let M₄ := ∫ ω, (B 0 0 ω) ^ 4 ∂μ
    Integrable (fun ω ↦ (∑ j : Fin n, a j * centTailB μ B n i j.1 ω) ^ 4) μ ∧
      ∫ ω, (∑ j : Fin n, a j * centTailB μ B n i j.1 ω) ^ 4 ∂μ ≤
        (16 * M₄ + 6 * M₄ ^ 2) * ∑ j : Fin n, (a j) ^ 4 := by
  intro M₄
  obtain ⟨hB1, _, _, hB4⟩ := integrable_pow_of_memLp_four hmom4
  set c : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hn_pos _
  have hc_sq : c ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 2) := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hnhalf_sq : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  let μ_tl : ℝ := ∫ ω', tailB B n 0 0 ω' ∂μ
  let g : ℝ → ℝ := fun x ↦ tailFn c x - μ_tl
  have hg_meas : Measurable g := (measurable_tailFn c).sub measurable_const
  have htl0_Lp : MemLp (tailB B n 0 0) 4 μ := by
    refine hmom4.norm.mono' ((measurable_tailFn c).comp_aemeasurable
      hmom4.aemeasurable).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [tailB_def, tailFn_def, truncFn_def]
    split_ifs <;> simp
  have hctl0_Lp : MemLp (centTailB μ B n 0 0) 4 μ := htl0_Lp.sub (memLp_const μ_tl)
  obtain ⟨htl1, htl2, _, htl4⟩ := integrable_pow_of_memLp_four htl0_Lp
  have htl4_le : ∫ ω, (tailB B n 0 0 ω) ^ 4 ∂μ ≤ M₄ :=
    integral_mono htl4 hB4 fun ω ↦ tailFn_fourth_le c (B 0 0 ω)
  have htl2_le : ∫ ω, (tailB B n 0 0 ω) ^ 2 ∂μ ≤ M₄ / (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 := integral_mono htl2 (hB4.div_const (c ^ 2)) fun ω ↦
      tailFn_sq_le_div hc_pos (B 0 0 ω)
    rwa [integral_div, hc_sq] at h1
  have hμ_tl_fourth : μ_tl ^ 4 ≤ M₄ := by
    have hjen := rpow_integral_le_integral_rpow (μ := μ) (p := 4) (by norm_num)
      (ae_of_all _ fun ω ↦ norm_nonneg (tailB B n 0 0 ω)) htl1.norm
      (htl4.congr (ae_of_all _ fun ω ↦ by
        dsimp only
        rw [Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc (tailB B n 0 0 ω) ^ 4 = ((tailB B n 0 0 ω) ^ 2) ^ 2 := by ring
          _ = (|tailB B n 0 0 ω| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |tailB B n 0 0 ω| ^ 4 := by ring))
    have habs : |μ_tl| ≤ ∫ ω, ‖tailB B n 0 0 ω‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (tailB B n 0 0)
    have hpow4 : μ_tl ^ 4 ≤ (∫ ω, ‖tailB B n 0 0 ω‖ ∂μ) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc μ_tl ^ 4 = (μ_tl ^ 2) ^ 2 := by ring
        _ = (|μ_tl| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |μ_tl| ^ 4 := by ring
        _ ≤ (∫ ω, ‖tailB B n 0 0 ω‖ ∂μ) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
    refine hpow4.trans (hjen.trans ?_)
    refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).le.trans htl4_le
    rw [Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc |tailB B n 0 0 ω| ^ 4 = (|tailB B n 0 0 ω| ^ 2) ^ 2 := by ring
      _ = ((tailB B n 0 0 ω) ^ 2) ^ 2 := by rw [sq_abs]
      _ = (tailB B n 0 0 ω) ^ 4 := by ring
  obtain ⟨_, _, _, hctl4_int⟩ := integrable_pow_of_memLp_four hctl0_Lp
  have hctl4_le : ∫ ω, (centTailB μ B n 0 0 ω) ^ 4 ∂μ ≤ 16 * M₄ := by
    have hdom : Integrable (fun ω ↦ 8 * ((tailB B n 0 0 ω) ^ 4 + μ_tl ^ 4)) μ :=
      (htl4.add (integrable_const _)).const_mul 8
    have h1 := integral_mono hctl4_int hdom fun ω ↦ sub_fourth_pow_le (tailB B n 0 0 ω) μ_tl
    rw [integral_const_mul, integral_add htl4 (integrable_const _), integral_const,
      probReal_univ, one_smul] at h1
    linarith
  have hctl2_le : ∫ ω, (centTailB μ B n 0 0 ω) ^ 2 ∂μ ≤ M₄ / (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hexp : (fun ω ↦ (centTailB μ B n 0 0 ω) ^ 2) =
        fun ω ↦ ((tailB B n 0 0 ω) ^ 2 - (2 * μ_tl) * tailB B n 0 0 ω) + μ_tl ^ 2 := by
      ext ω; rw [centTailB_def]; dsimp only [μ_tl]; ring
    have hmul_int : Integrable (fun ω ↦ (2 * μ_tl) * tailB B n 0 0 ω) μ :=
      htl1.const_mul (2 * μ_tl)
    have hsub_int : Integrable (fun ω ↦ (tailB B n 0 0 ω) ^ 2 - (2 * μ_tl) * tailB B n 0 0 ω) μ :=
      htl2.sub hmul_int
    have hsub : ∫ ω, (centTailB μ B n 0 0 ω) ^ 2 ∂μ =
        ∫ ω, (tailB B n 0 0 ω) ^ 2 ∂μ - μ_tl ^ 2 := by
      rw [hexp, integral_add hsub_int (integrable_const _),
        integral_sub htl2 hmul_int, integral_const_mul, integral_const,
        probReal_univ, one_smul]
      dsimp only [μ_tl]; ring
    nlinarith [sq_nonneg μ_tl]
  let X : Fin n → Ω → ℝ := fun j ω ↦ a j * centTailB μ B n i j.1 ω
  have hrow_indep : iIndepFun (fun j : Fin n ↦ B i j.1) μ :=
    hindep.precomp (g := fun j : Fin n ↦ (i, j.1)) fun j₁ j₂ h ↦
      Fin.ext (Prod.mk.inj h).2
  have hX_indep : iIndepFun X μ :=
    hrow_indep.comp (fun j x ↦ a j * g x) fun j ↦ measurable_const.mul hg_meas
  have hctl_id : ∀ j : Fin n, IdentDistrib (centTailB μ B n i j.1) (centTailB μ B n 0 0) μ μ :=
    fun j ↦ (hiid i j.1).comp hg_meas
  have hX_L4 : ∀ j : Fin n, MemLp (X j) 4 μ :=
    fun j ↦ ((hctl_id j).symm.memLp_snd hctl0_Lp).const_mul (a j)
  have hctl0_mean : ∫ ω, centTailB μ B n 0 0 ω ∂μ = 0 := by
    simp_rw [centTailB_def]
    rw [integral_sub htl1 (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hX_mean : ∀ j : Fin n, ∫ ω, X j ω ∂μ = 0 := fun j ↦ by
    dsimp only [X]
    rw [integral_const_mul, (hctl_id j).integral_eq, hctl0_mean, mul_zero]
  have hsum_L4 : MemLp (fun ω ↦ ∑ j : Fin n, X j ω) 4 μ :=
    memLp_finsetSum Finset.univ fun j _ ↦ hX_L4 j
  refine ⟨(integrable_pow_of_memLp_four hsum_L4).2.2.2, ?_⟩
  have hmom := (integral_sq_and_fourth_sum_of_iIndepFun hX_indep hX_L4 hX_mean Finset.univ).2
  have hX4_sum : (∑ j : Fin n, ∫ ω, (X j ω) ^ 4 ∂μ) =
      (∑ j : Fin n, (a j) ^ 4) * ∫ ω, (centTailB μ B n 0 0 ω) ^ 4 ∂μ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (fun ω ↦ (X j ω) ^ 4) = fun ω ↦ (a j) ^ 4 * (centTailB μ B n i j.1 ω) ^ 4 := by
      ext ω; dsimp only [X]; ring
    rw [heq, integral_const_mul]
    exact congrArg ((a j) ^ 4 * ·) ((hctl_id j).comp (measurable_id.pow_const 4)).integral_eq
  have hX2_sum : (∑ j : Fin n, ∫ ω, (X j ω) ^ 2 ∂μ) =
      (n : ℝ) * ∫ ω, (centTailB μ B n 0 0 ω) ^ 2 ∂μ := by
    rw [← ha_sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (fun ω ↦ (X j ω) ^ 2) = fun ω ↦ (a j) ^ 2 * (centTailB μ B n i j.1 ω) ^ 2 := by
      ext ω; dsimp only [X]; ring
    rw [heq, integral_const_mul]
    exact congrArg ((a j) ^ 2 * ·) ((hctl_id j).comp (measurable_id.pow_const 2)).integral_eq
  have hn_le_a4 : (n : ℝ) ≤ ∑ j : Fin n, (a j) ^ 4 := natCast_le_sum_fourth_of_sum_sq ha_sq
  have ha4_nn : 0 ≤ ∑ j : Fin n, (a j) ^ 4 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsq_term : ((n : ℝ) * ∫ ω, (centTailB μ B n 0 0 ω) ^ 2 ∂μ) ^ 2 ≤
      M₄ ^ 2 * ∑ j : Fin n, (a j) ^ 4 := by
    have hprod_nn : 0 ≤ (n : ℝ) * ∫ ω, (centTailB μ B n 0 0 ω) ^ 2 ∂μ :=
      mul_nonneg hn_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)
    have hnhalf_div : (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have hne : (n : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      rw [div_eq_iff hne, ← sq, hnhalf_sq]
    have hprod_le : (n : ℝ) * ∫ ω, (centTailB μ B n 0 0 ω) ^ 2 ∂μ ≤
        (n : ℝ) ^ ((1 : ℝ) / 2) * M₄ := by
      calc (n : ℝ) * ∫ ω, (centTailB μ B n 0 0 ω) ^ 2 ∂μ
          ≤ (n : ℝ) * (M₄ / (n : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hctl2_le hn_pos.le
        _ = ((n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 2)) * M₄ := by ring
        _ = (n : ℝ) ^ ((1 : ℝ) / 2) * M₄ := by rw [hnhalf_div]
    calc ((n : ℝ) * ∫ ω, (centTailB μ B n 0 0 ω) ^ 2 ∂μ) ^ 2
        ≤ ((n : ℝ) ^ ((1 : ℝ) / 2) * M₄) ^ 2 := pow_le_pow_left₀ hprod_nn hprod_le 2
      _ = ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 * M₄ ^ 2 := by ring
      _ = (n : ℝ) * M₄ ^ 2 := by rw [hnhalf_sq]
      _ ≤ M₄ ^ 2 * ∑ j : Fin n, (a j) ^ 4 := by nlinarith [sq_nonneg M₄]
  rw [hX4_sum, hX2_sum] at hmom
  calc ∫ ω, (∑ j : Fin n, X j ω) ^ 4 ∂μ
      ≤ (∑ j : Fin n, (a j) ^ 4) * ∫ ω, (centTailB μ B n 0 0 ω) ^ 4 ∂μ +
          6 * ((n : ℝ) * ∫ ω, (centTailB μ B n 0 0 ω) ^ 2 ∂μ) ^ 2 := hmom
    _ ≤ (∑ j : Fin n, (a j) ^ 4) * (16 * M₄) + 6 * (M₄ ^ 2 * ∑ j : Fin n, (a j) ^ 4) :=
        add_le_add (mul_le_mul_of_nonneg_left hctl4_le ha4_nn) (by linarith)
    _ = (16 * M₄ + 6 * M₄ ^ 2) * ∑ j : Fin n, (a j) ^ 4 := by ring

/-- Uniform bound `|barB μ B n i j ω| ≤ 2 * n^{1/4}` for centered truncated entries. -/
lemma abs_barB_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℕ → ℕ → Ω → ℝ} (hB0 : AEMeasurable (B 0 0) μ)
    (n i j : ℕ) (ω : Ω) :
    |barB μ B n i j ω| ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  set c : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
  have hc_nn : 0 ≤ c := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have htr_ae : AEMeasurable (truncB B n 0 0) μ :=
    (measurable_truncFn c).comp_aemeasurable hB0
  have htr_int : Integrable (truncB B n 0 0) μ :=
    Integrable.of_mem_Icc (-c) c htr_ae (ae_of_all _ fun ω' ↦ abs_le.mp (abs_truncFn_le hc_nn _))
  have hmean_bdd : |∫ ω', truncB B n 0 0 ω' ∂μ| ≤ c := by
    calc |∫ ω', truncB B n 0 0 ω' ∂μ|
        ≤ ∫ ω', ‖truncB B n 0 0 ω'‖ ∂μ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (truncB B n 0 0)
      _ ≤ ∫ _, c ∂μ := integral_mono htr_int.norm (integrable_const c) fun ω' ↦ by
          rw [Real.norm_eq_abs]; exact abs_truncFn_le hc_nn _
      _ = c := by rw [integral_const, probReal_univ, one_smul]
  rw [barB_def]
  calc |truncB B n i j ω - ∫ ω', truncB B n 0 0 ω' ∂μ|
      ≤ |truncB B n i j ω| + |∫ ω', truncB B n 0 0 ω' ∂μ| := abs_sub _ _
    _ ≤ c + c := add_le_add (abs_truncFn_le hc_nn _) hmean_bdd
    _ = 2 * c := by ring

end TruncationDefinitions

end Papers.arxiv_2502_06711
