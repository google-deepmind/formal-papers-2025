module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming Li, Ao-Li Zhu, "Coefficient estimates
   for the class of q-starlike functions", arXiv:2508.03223 (v2),
   https://arxiv.org/abs/2508.03223v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03223.Defs

import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Carathéodory–Schwarz Representation, Omitted-Value Obstruction, and $q$-Starlike Witnesses

This module develops the Cayley–Schwarz representation for $S_\zeta^*(\alpha)$, the omitted-value
obstruction on $S_q^*$, and explicit analytic $q$-Pochhammer inhabitants of $S_q^*$ on
`Metric.ball (0 : ℂ) 1` for `arXiv:2508.03223v2` (*Coefficient estimates for the $q$-starlike
class*, Ming Li and Ao-Li Zhu) under standard Lean axioms:

1. **Cayley–Schwarz representation**: `zetaSchwarzMap`, membership in `Complex.IsSchwarzMap`,
   and the denominator-cleared functional identity
   $z D_\zeta f(z) - f(z) = \omega(z)\bigl(z D_\zeta f(z) + (1 - 2\alpha)f(z)\bigr)$.
2. **Omitted-value obstruction on $S_q^*$**: the $q$-shift relation on $S_q^*$ forcing
   $\omega(z) \ne q / (2 - q)$ throughout `Metric.ball (0 : ℂ) 1`, and the resulting quantitative
   Lindelöf bound $\lVert \omega'(0) \rVert \le \frac{2 c (-\log c)}{1 - c^2} < 1$
   ($c = q / (2 - q)$).
3. **Non-degenerate infinite-product inhabitants of $S_q^*$**: `qKoebeFun` and
   `qOddStarlikeFun`, providing analytic inhabitants of $S_q^*$ on the full unit disc with
   $a_2 = 2 / (2 - q) \ne 0$ and with $a_2 = 0$, $a_3 = 2 / ((2 - q)(1 + q)) \ne 0$,
   respectively.

## Main declarations

- `Papers.arxiv_2508_03223.zetaSchwarzMap`,
  `Papers.arxiv_2508_03223.IsZetaStarlikeOfOrder.isSchwarzMap_zetaSchwarzMap`,
  `Papers.arxiv_2508_03223.IsZetaStarlikeOfOrder.zetaLogDerivNormalized_sub_div_eq`,
  `Papers.arxiv_2508_03223.IsZetaStarlikeOfOrder.mul_zetaDeriv_sub_eq_zetaSchwarzMap_mul`.
- `Papers.arxiv_2508_03223.IsQStarlike.zetaSchwarzMap_ne_q_div_two_sub`,
  `Papers.arxiv_2508_03223.IsQStarlike.norm_deriv_zetaSchwarzMap_zero_le`,
  `Papers.arxiv_2508_03223.IsQStarlike.norm_deriv_zetaSchwarzMap_zero_lt_one`.
- `Papers.arxiv_2508_03223.qKoebeFun`, `Papers.arxiv_2508_03223.isQStarlike_qKoebeFun`,
  `Papers.arxiv_2508_03223.taylorCoeffZero_qKoebeFun_two`,
  `Papers.arxiv_2508_03223.qOddStarlikeFun`,
  `Papers.arxiv_2508_03223.isQStarlike_qOddStarlikeFun`,
  `Papers.arxiv_2508_03223.taylorCoeffZero_qOddStarlikeFun_two`,
  `Papers.arxiv_2508_03223.taylorCoeffZero_qOddStarlikeFun_three`.

## Source correspondence

In `q_starlike_functions0809.tex` (`arXiv:2508.03223v2`):

- Section 3, Equation (13) (`\label{fw}`, lines 237–241) and Section 5, Equations (29)–(30)
  (`\label{B}`, lines 596–605): `zetaSchwarzMap`,
  `IsZetaStarlikeOfOrder.zetaLogDerivNormalized_sub_div_eq`,
  `IsZetaStarlikeOfOrder.mul_zetaDeriv_sub_eq_zetaSchwarzMap_mul`,
  `IsQStarlike.one_sub_zetaSchwarzMap_mul_dslope_eq`,
  `IsQStarlike.zetaSchwarzMap_ne_q_div_two_sub`,
  `IsQStarlike.norm_deriv_zetaSchwarzMap_zero_le`,
  `IsQStarlike.norm_deriv_zetaSchwarzMap_zero_lt_one`.
- Analytic $q$-Pochhammer inhabitants on `Metric.ball (0 : ℂ) 1` (cf. Section 3, lines 277–295):
  `qKoebeFun`, `isQStarlike_qKoebeFun`, `qOddStarlikeFun`, `isQStarlike_qOddStarlikeFun`.

## Formalization notes

See `Papers/arxiv_2508_03223/README.md` (`## Formalization Notes`) for how
`IsQStarlike.norm_deriv_zetaSchwarzMap_zero_lt_one` establishes strict inequality (`<`) for the
bounds of Section 3, Section 4, and Corollary 5.4 throughout $S_q^*$ on `Metric.ball (0 : ℂ) 1`.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2508_03223

/-! ### 1. Carathéodory–Schwarz Representation and Omitted-Value Obstruction on $S_q^*$ -/

section SchwarzAndOmittedValue

/-- The Cayley–Schwarz contraction
`cayleySchwarzMap (fun z ↦ (zetaLogDerivNormalized ζ f z - α) / (1 - α))`
associated to `f` in `IsZetaStarlikeOfOrder ζ α`. -/
noncomputable def zetaSchwarzMap (ζ : ℂ) (α : ℝ) (f : ℂ → ℂ) : ℂ → ℂ :=
  cayleySchwarzMap (fun z ↦ (zetaLogDerivNormalized ζ f z - (α : ℂ)) / ((1 - α : ℝ) : ℂ))

/-- Function-level unfolding of `zetaSchwarzMap`. -/
theorem zetaSchwarzMap_def (ζ : ℂ) (α : ℝ) (f : ℂ → ℂ) :
    zetaSchwarzMap ζ α f =
      cayleySchwarzMap (fun z ↦ (zetaLogDerivNormalized ζ f z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)) := by
  rw [zetaSchwarzMap]

/-- Pointwise evaluation formula for `zetaSchwarzMap`. -/
@[simp, grind =]
theorem zetaSchwarzMap_apply (ζ : ℂ) (α : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    zetaSchwarzMap ζ α f z =
      cayleySchwarzMap
        (fun w ↦ (zetaLogDerivNormalized ζ f w - (α : ℂ)) / ((1 - α : ℝ) : ℂ)) z := by
  rw [zetaSchwarzMap]

/-- For `‖ζ‖ ≤ 1` and `hf : IsZetaStarlikeOfOrder ζ α f`, the rescaled $\zeta$-logarithmic
derivative `z ↦ (zetaLogDerivNormalized ζ f z - α) / (1 - α)` belongs to
`Complex.IsNormalizedCaratheodory`. -/
theorem IsZetaStarlikeOfOrder.isNormalizedCaratheodory {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {α : ℝ}
    {f : ℂ → ℂ} (hf : IsZetaStarlikeOfOrder ζ α f) :
    IsNormalizedCaratheodory
      (fun z ↦ (zetaLogDerivNormalized ζ f z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr (hf.lt_one hζ)
  have hdiff := differentiableOn_zetaLogDerivNormalized hζ
    hf.isNormalizedAnalytic.differentiableOn (fun z hz ↦ hf.dslope_ne_zero hz)
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  refine ⟨⟨(hdiff.sub (differentiableOn_const _)).div_const _, fun z hz ↦ ?_⟩, ?_⟩
  · rw [div_ofReal_re, sub_re, ofReal_re]
    exact div_nonneg (sub_nonneg.mpr (hf.re_zetaLogDerivNormalized_gt hz).le) h1α.le
  · simp only [zetaLogDerivNormalized_zero hζ hf.isNormalizedAnalytic, ofReal_sub, ofReal_one]
    exact div_self (by exact_mod_cast h1α.ne')

/-- Carathéodory characterization of `IsZetaStarlikeOfOrder` for `‖ζ‖ ≤ 1` and `α < 1`. -/
theorem isZetaStarlikeOfOrder_iff_isNormalizedCaratheodory {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {α : ℝ}
    (hα : α < 1) {f : ℂ → ℂ} :
    IsZetaStarlikeOfOrder ζ α f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        IsNormalizedCaratheodory
          (fun z ↦ (zetaLogDerivNormalized ζ f z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)) := by
  refine ⟨fun hf ↦ ⟨hf.isNormalizedAnalytic, fun z hz ↦ hf.dslope_ne_zero hz,
    hf.isNormalizedCaratheodory hζ⟩,
    fun ⟨hf1, hne, hcar⟩ ↦ ?_⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  rw [isZetaStarlikeOfOrder_iff]
  refine ⟨hf1, hne, fun z hz ↦ ?_⟩
  have hpos := hcar.re_pos hz
  rw [div_ofReal_re, sub_re, ofReal_re, div_pos_iff_of_pos_right h1α] at hpos
  linarith

/-- For `‖ζ‖ ≤ 1` and `hf : IsZetaStarlikeOfOrder ζ α f`, `zetaSchwarzMap ζ α f` belongs to
`Complex.IsSchwarzMap`. -/
theorem IsZetaStarlikeOfOrder.isSchwarzMap_zetaSchwarzMap {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {α : ℝ}
    {f : ℂ → ℂ} (hf : IsZetaStarlikeOfOrder ζ α f) :
    IsSchwarzMap (zetaSchwarzMap ζ α f) := by
  obtain ⟨hdiff, h0, hnorm, _⟩ := (hf.isNormalizedCaratheodory hζ).cayleySchwarzMap_spec
  exact isSchwarzMap_iff.mpr
    ⟨hdiff, fun z hz ↦ mem_ball_zero_iff.mpr ((hnorm z hz).trans_lt (mem_ball_zero_iff.mp hz)), h0⟩

/-- Cayley–Schwarz representation of `zetaLogDerivNormalized` on `Metric.ball (0 : ℂ) 1` for
`‖ζ‖ ≤ 1` and `hf : IsZetaStarlikeOfOrder ζ α f`. -/
theorem IsZetaStarlikeOfOrder.zetaLogDerivNormalized_sub_div_eq {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {α : ℝ}
    {f : ℂ → ℂ} (hf : IsZetaStarlikeOfOrder ζ α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (zetaLogDerivNormalized ζ f z - (α : ℂ)) / ((1 - α : ℝ) : ℂ) =
      (1 + zetaSchwarzMap ζ α f z) / (1 - zetaSchwarzMap ζ α f z) :=
  (hf.isNormalizedCaratheodory hζ).cayleySchwarzMap_spec.2.2.2 z hz

/-- Denominator-cleared Schwarz functional identity
`z * zetaDeriv ζ f z - f z = ω z * (z * zetaDeriv ζ f z + (1 - 2 * α) * f z)` on
`Metric.ball (0 : ℂ) 1` for `‖ζ‖ ≤ 1` and `hf : IsZetaStarlikeOfOrder ζ α f`. -/
theorem IsZetaStarlikeOfOrder.mul_zetaDeriv_sub_eq_zetaSchwarzMap_mul {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1)
    {α : ℝ} {f : ℂ → ℂ} (hf : IsZetaStarlikeOfOrder ζ α f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * zetaDeriv ζ f z - f z =
      zetaSchwarzMap ζ α f z * (z * zetaDeriv ζ f z + ((1 - 2 * α : ℝ) : ℂ) * f z) := by
  let ω := zetaSchwarzMap ζ α f
  have hω : IsSchwarzMap ω := hf.isSchwarzMap_zetaSchwarzMap hζ
  have h1ω : 1 - ω z ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
  have h1α : ((1 - α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr (hf.lt_one hζ)).ne'
  have hd_ne : dslope f 0 z ≠ 0 := hf.dslope_ne_zero hz
  have hcay := hf.zetaLogDerivNormalized_sub_div_eq hζ hz
  change (zetaLogDerivNormalized ζ f z - (α : ℂ)) / ((1 - α : ℝ) : ℂ) =
    (1 + ω z) / (1 - ω z) at hcay
  rw [zetaLogDerivNormalized_def] at hcay
  have hclear : (zetaDeriv ζ f z - (α : ℂ) * dslope f 0 z) * (1 - ω z) =
      ((1 - α : ℝ) : ℂ) * dslope f 0 z * (1 + ω z) := by
    field_simp [h1α, h1ω, hd_ne] at hcay
    linear_combination hcay
  push_cast at hclear ⊢
  rw [hf.isNormalizedAnalytic.eq_mul_dslope z]
  linear_combination z * hclear

/-- Power-series expansion of `z ↦ z * zetaDeriv ζ f z - f z` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_mul_zetaDeriv_sub {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (QAnalogue.qInt ζ n - 1) * taylorCoeffZero f n * z ^ n)
      (z * zetaDeriv ζ f z - f z) :=
  ((hasSum_mul_zetaDeriv hζ hf hz).sub (hasSum_taylorCoeffZero_mul_pow hf hz)).congr_fun
    fun _ ↦ by ring

/-- Power-series expansion of `z ↦ z * zetaDeriv ζ f z + (1 - 2 * α) * f z` on
`Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_mul_zetaDeriv_add {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (α : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
        (QAnalogue.qInt ζ n + ((1 - 2 * α : ℝ) : ℂ)) * taylorCoeffZero f n * z ^ n)
      (z * zetaDeriv ζ f z + ((1 - 2 * α : ℝ) : ℂ) * f z) :=
  ((hasSum_mul_zetaDeriv hζ hf hz).add
    ((hasSum_taylorCoeffZero_mul_pow hf hz).mul_left ((1 - 2 * α : ℝ) : ℂ))).congr_fun
      fun _ ↦ by ring

/-- **Difference-quotient $q$-shift relation on $S_q^*$.** For `q ∈ Set.Ioo 0 1` and
`hf : IsQStarlike q f` with `ω := zetaSchwarzMap (q : ℂ) 0 f`, every `z ∈ Metric.ball (0 : ℂ) 1`
satisfies `(1 - ω z) * q * dslope f 0 (q * z) = (q - (2 - q) * ω z) * dslope f 0 z`. -/
theorem IsQStarlike.one_sub_zetaSchwarzMap_mul_dslope_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : IsQStarlike q f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - zetaSchwarzMap (q : ℂ) 0 f z) * (q : ℂ) * dslope f 0 ((q : ℂ) * z) =
      ((q : ℂ) - ((2 - q : ℝ) : ℂ) * zetaSchwarzMap (q : ℂ) 0 f z) * dslope f 0 z := by
  set ω := zetaSchwarzMap (q : ℂ) 0 f
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg hq.1.le]
    exact hq.2.le
  have hq_ne : (q : ℂ) ≠ 1 := fun h ↦ hq.2.ne (ofReal_inj.mp h)
  have hω : IsSchwarzMap ω := hf.isZetaStarlikeOfOrder.isSchwarzMap_zetaSchwarzMap hq_norm
  have h1ω : 1 - ω z ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
  have hd_ne : dslope f 0 z ≠ 0 := hf.dslope_ne_zero hz
  have hcay := hf.isZetaStarlikeOfOrder.zetaLogDerivNormalized_sub_div_eq hq_norm hz
  change (zetaLogDerivNormalized (q : ℂ) f z - ((0 : ℝ) : ℂ)) / ((1 - 0 : ℝ) : ℂ) =
    (1 + ω z) / (1 - ω z) at hcay
  simp only [ofReal_zero, sub_zero, ofReal_one, div_one] at hcay
  rw [zetaLogDerivNormalized_def, div_eq_div_iff hd_ne h1ω] at hcay
  have hrel1 : (1 - ω z) * zetaDeriv (q : ℂ) f z = (1 + ω z) * dslope f 0 z := by
    linear_combination hcay
  have hrel2 : (1 - (q : ℂ)) * zetaDeriv (q : ℂ) f z =
      dslope f 0 z - (q : ℂ) * dslope f 0 ((q : ℂ) * z) := by
    by_cases hz0 : z = 0
    · subst hz0
      rw [zetaDeriv_zero hq_norm hf.isNormalizedAnalytic.differentiableOn,
        hf.isNormalizedAnalytic.deriv_zero, mul_zero, hf.isNormalizedAnalytic.dslope_zero]
      ring
    · rw [zetaDeriv_eq_qDeriv hq_norm hq_ne hf.isNormalizedAnalytic.differentiableOn hz,
        QCalculus.qDeriv_of_ne_zero hz0, hf.isNormalizedAnalytic.eq_mul_dslope z,
        hf.isNormalizedAnalytic.eq_mul_dslope ((q : ℂ) * z)]
      have h1q : 1 - (q : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq_ne)
      field_simp [h1q, hz0]
  push_cast
  linear_combination (1 - ω z) * hrel2 - (1 - (q : ℂ)) * hrel1

/-- **Omitted-value obstruction on $S_q^*$.** For `q ∈ Set.Ioo 0 1` and `hf : IsQStarlike q f`,
the associated Schwarz map `zetaSchwarzMap (q : ℂ) 0 f` omits `q / (2 - q)` throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem IsQStarlike.zetaSchwarzMap_ne_q_div_two_sub {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : IsQStarlike q f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    zetaSchwarzMap (q : ℂ) 0 f z ≠ ((q / (2 - q) : ℝ) : ℂ) := by
  intro heq
  have hshift := hf.one_sub_zetaSchwarzMap_mul_dslope_eq hq hz
  have h2q : 2 - q ≠ 0 := by linarith [hq.2]
  have hrhs : ((q : ℂ) - ((2 - q : ℝ) : ℂ) * ((q / (2 - q) : ℝ) : ℂ)) = 0 := by
    rw [← ofReal_mul, mul_div_cancel₀ _ h2q, sub_self]
  rw [heq, hrhs, zero_mul] at hshift
  have h1c : (1 : ℂ) - ((q / (2 - q) : ℝ) : ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]
    have hlt : q / (2 - q) < 1 := (div_lt_one (by linarith [hq.2])).mpr (by linarith [hq.2])
    exact sub_ne_zero.mpr hlt.ne'
  have hqz : (q : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hq.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg z) hq.2.le).trans_lt (mem_ball_zero_iff.mp hz)
  exact mul_ne_zero (mul_ne_zero h1c (ofReal_ne_zero.mpr hq.1.ne'))
    (hf.dslope_ne_zero hqz) hshift

/-- Strict elementary inequality $\frac{2 c (-\log c)}{1 - c^2} < 1$ for every $c \in (0, 1)$. -/
theorem two_mul_neg_log_div_one_sub_sq_lt_one {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    2 * c * (-Real.log c) / (1 - c ^ 2) < 1 := by
  have hc0 : 0 < c := hc.1
  have hc1 : c < 1 := hc.2
  have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
  rw [div_lt_one h1c2]
  let h : ℝ → ℝ := fun x ↦ 1 - x ^ 2 + 2 * x * Real.log x
  have hh_deriv : ∀ x ∈ Set.Ioo c 1, HasDerivAt h (2 * (1 - x + Real.log x)) x := fun x hx ↦ by
    have hx0 : 0 < x := hc0.trans hx.1
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (0 - 2 * x ^ 1) x :=
      (hasDerivAt_const x 1).sub (hasDerivAt_pow 2 x)
    have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.log t)
        (2 * Real.log x + 2 * x * x⁻¹) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      exact hlin.mul (Real.hasDerivAt_log hx0.ne')
    refine (hd1.add hd2).congr_deriv ?_
    rw [mul_assoc 2 x x⁻¹, mul_inv_cancel₀ hx0.ne']
    ring
  have hh_cont : ContinuousOn h (Set.Icc c 1) := by
    refine ContinuousOn.add (continuousOn_const.sub (continuousOn_pow 2))
      ((continuousOn_const.mul continuousOn_id).mul ?_)
    exact Real.continuousOn_log.mono fun x hx ↦ (hc0.trans_le hx.1).ne'
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope h
    (fun x ↦ 2 * (1 - x + Real.log x)) hc1 hh_cont hh_deriv
  have hlog_ξ : Real.log ξ < ξ - 1 := Real.log_lt_sub_one_of_pos (hc0.trans hξ.1) hξ.2.ne
  have hh1 : h 1 = 0 := by simp [h]
  rw [hh1, zero_sub, neg_div, eq_neg_iff_add_eq_zero] at hslope
  have hdiv_pos : 0 < h c / (1 - c) := by linarith
  have hhc_pos : 0 < h c := (div_pos_iff_of_pos_right (sub_pos.mpr hc1)).mp hdiv_pos
  dsimp only [h] at hhc_pos
  linarith

/-- **Lindelöf omitted-value derivative bound for Schwarz maps.** Every Schwarz map `ω` omitting a
value `c ∈ Metric.ball (0 : ℂ) 1 \ {0}` satisfies
`‖deriv ω 0‖ ≤ 2 * ‖c‖ * (-Real.log ‖c‖) / (1 - ‖c‖ ^ 2)`. -/
theorem norm_deriv_zero_le_of_ne {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {c : ℂ}
    (hc0 : c ≠ 0) (hc1 : ‖c‖ < 1) (homit : ∀ z ∈ Metric.ball (0 : ℂ) 1, ω z ≠ c) :
    ‖deriv ω 0‖ ≤ 2 * ‖c‖ * (-Real.log ‖c‖) / (1 - ‖c‖ ^ 2) := by
  let φ : ℂ → ℂ := fun w ↦ (w - c) / (1 - starRingEnd ℂ c * w)
  let g : ℂ → ℂ := φ ∘ ω
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hc1).comp
      hω.differentiableOn hω.mapsTo
  have hg_maps : MapsTo g (Metric.ball 0 1) (Metric.ball 0 1) :=
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hc1).comp hω.mapsTo
  have hg_ne : (0 : ℂ) ∉ g '' Metric.ball (0 : ℂ) 1 := by
    rintro ⟨z, hz, hgz⟩
    have hωz_lt : ‖ω z‖ < 1 := mem_ball_zero_iff.mp (hω.mapsTo hz)
    have hden_lt : ‖starRingEnd ℂ c * ω z‖ < 1 := by
      rw [norm_mul, norm_conj]
      nlinarith [norm_nonneg c, norm_nonneg (ω z)]
    have hden_ne : 1 - starRingEnd ℂ c * ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one hden_lt).ne_zero
    dsimp only [g, φ, Function.comp_apply] at hgz
    rw [div_eq_zero_iff] at hgz
    exact homit z hz (sub_eq_zero.mp (hgz.resolve_right hden_ne))
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
    have : ContractibleSpace (Metric.ball (0 : ℂ) 1) := Metric.contractibleSpace_ball one_pos
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hL_diff, hL_eq⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hg_diff hg_ne
  have hcar : IsCaratheodoryOnDisc (-L) := by
    refine isCaratheodoryOnDisc_iff.mpr ⟨hL_diff.neg, fun z hz ↦ ?_⟩
    have hexp_lt : Real.exp (L z).re < 1 := by
      rw [← norm_exp]
      have heq : exp (L z) = g z := hL_eq hz
      rw [heq]
      exact mem_ball_zero_iff.mp (hg_maps hz)
    have hre_lt : (L z).re < 0 := by
      rwa [← Real.exp_zero, Real.exp_lt_exp] at hexp_lt
    simp only [Pi.neg_apply, neg_re]
    linarith
  have hg0 : g 0 = -c := by simp [g, φ, hω.map_zero]
  have hL0_re : ((-L) 0).re = -Real.log ‖c‖ := by
    have hexp0 : Real.exp (L 0).re = ‖c‖ := by
      rw [← norm_exp]
      have heq0 : exp (L 0) = g 0 := hL_eq h0_mem
      rw [heq0, hg0, norm_neg]
    simp only [Pi.neg_apply, neg_re, ← hexp0, Real.log_exp]
  have hcar_bd := hcar.norm_deriv_le_two_mul_re_div_one_sub_norm_sq h0_mem
  rw [hL0_re, norm_zero, sq, mul_zero, sub_zero, div_one, deriv.neg, norm_neg] at hcar_bd
  have hdL0 : deriv L 0 = deriv g 0 / g 0 := by
    rw [TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hL_diff hL_eq h0_mem,
      logDeriv_apply]
  have hdφ0 : HasDerivAt φ (((1 - ‖c‖ ^ 2 : ℝ) : ℂ)) 0 := by
    refine (TauCeti.hasDerivAt_unitDiscMoebiusFormula c 0 (by simp)).congr_deriv ?_
    rw [conj_mul', ofReal_sub, ofReal_one, ofReal_pow, mul_zero, sub_zero, one_pow, div_one]
  have hdg0 : deriv g 0 = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * deriv ω 0 := by
    have hω0 : HasDerivAt ω (deriv ω 0) 0 :=
      (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hdφ0' : HasDerivAt φ (((1 - ‖c‖ ^ 2 : ℝ) : ℂ)) (ω 0) := by rwa [hω.map_zero]
    exact (hdφ0'.comp 0 hω0).deriv
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have h1c2_pos : 0 < 1 - ‖c‖ ^ 2 := by nlinarith
  rw [hdL0, hdg0, hg0, norm_div, norm_mul, norm_neg, norm_real,
    Real.norm_of_nonneg h1c2_pos.le, div_le_iff₀ hc_pos] at hcar_bd
  rw [le_div_iff₀ h1c2_pos]
  linarith

/-- Quantitative upper bound on `‖deriv (zetaSchwarzMap (q : ℂ) 0 f) 0‖` for `q ∈ Set.Ioo 0 1` and
`hf : IsQStarlike q f`. -/
theorem IsQStarlike.norm_deriv_zetaSchwarzMap_zero_le {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    ‖deriv (zetaSchwarzMap (q : ℂ) 0 f) 0‖ ≤
      2 * (q / (2 - q)) * (-Real.log (q / (2 - q))) / (1 - (q / (2 - q)) ^ 2) := by
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg hq.1.le]
    exact hq.2.le
  have hc_pos : 0 < q / (2 - q) := div_pos hq.1 (by linarith [hq.2])
  have hc_lt : q / (2 - q) < 1 := (div_lt_one (by linarith [hq.2])).mpr (by linarith [hq.2])
  have hc_norm : ‖((q / (2 - q) : ℝ) : ℂ)‖ = q / (2 - q) := by
    rw [norm_real, Real.norm_of_nonneg hc_pos.le]
  have hbd := norm_deriv_zero_le_of_ne
    (hf.isZetaStarlikeOfOrder.isSchwarzMap_zetaSchwarzMap hq_norm)
    (ofReal_ne_zero.mpr hc_pos.ne') (by rwa [hc_norm])
    (fun _ hz ↦ hf.zetaSchwarzMap_ne_q_div_two_sub hq hz)
  rwa [hc_norm] at hbd

/-- For `q ∈ Set.Ioo 0 1`, the omitted-value bound
`2 * (q / (2 - q)) * (-Real.log (q / (2 - q))) / (1 - (q / (2 - q)) ^ 2)` is strictly less than
`1`. -/
theorem two_mul_q_div_two_sub_neg_log_div_lt_one {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    2 * (q / (2 - q)) * (-Real.log (q / (2 - q))) / (1 - (q / (2 - q)) ^ 2) < 1 :=
  two_mul_neg_log_div_one_sub_sq_lt_one
    ⟨div_pos hq.1 (by linarith [hq.2]),
      (div_lt_one (by linarith [hq.2])).mpr (by linarith [hq.2])⟩

/-- **Strict first-coefficient obstruction on $S_q^*$.** For `q ∈ Set.Ioo 0 1` and
`hf : IsQStarlike q f`, the Schwarz contraction `ω := zetaSchwarzMap (q : ℂ) 0 f` satisfies
`‖deriv ω 0‖ < 1` (ruling out `ω = id` on `Metric.ball (0 : ℂ) 1`). -/
theorem IsQStarlike.norm_deriv_zetaSchwarzMap_zero_lt_one {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    ‖deriv (zetaSchwarzMap (q : ℂ) 0 f) 0‖ < 1 :=
  (hf.norm_deriv_zetaSchwarzMap_zero_le hq).trans_lt
    (two_mul_q_div_two_sub_neg_log_div_lt_one hq)

end SchwarzAndOmittedValue

/-! ### 2. Non-Degenerate Infinite-Product Inhabitants in $S_q^*$ -/

section InfiniteProductInhabitants

private lemma qStarlike_schwarz_coeff_rec {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) (k : ℕ) (hω : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      zetaSchwarzMap (q : ℂ) 0 f z = ((q / (2 - q) : ℝ) : ℂ) * z ^ k) (n : ℕ) :
    (QAnalogue.qInt (q : ℂ) (n + k) - 1) * taylorCoeffZero f (n + k) =
      ((q / (2 - q) : ℝ) : ℂ) * (QAnalogue.qInt (q : ℂ) n + 1) * taylorCoeffZero f n := by
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg hq.1.le]; exact hq.2.le
  set c : ℂ := ((q / (2 - q) : ℝ) : ℂ)
  let seqR : ℕ → ℂ := fun m ↦ if k ≤ m then
    c * (QAnalogue.qInt (q : ℂ) (m - k) + 1) * taylorCoeffZero f (m - k) else 0
  have hsumL : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ (QAnalogue.qInt (q : ℂ) m - 1) *
      taylorCoeffZero f m * z ^ m) (z * zetaDeriv (q : ℂ) f z - f z) :=
    fun _ hz ↦ hasSum_mul_zetaDeriv_sub hq_norm hf.isNormalizedAnalytic.differentiableOn hz
  have hsumR : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ seqR m * z ^ m)
      (z * zetaDeriv (q : ℂ) f z - f z) := fun z hz ↦ by
    have hfunc := hf.isZetaStarlikeOfOrder.mul_zetaDeriv_sub_eq_zetaSchwarzMap_mul hq_norm hz
    rw [hω z hz] at hfunc
    change z * zetaDeriv (q : ℂ) f z - f z = c * z ^ k * (z * zetaDeriv (q : ℂ) f z +
      ((1 - 2 * 0 : ℝ) : ℂ) * f z) at hfunc
    have hadd : HasSum (fun m : ℕ ↦ seqR (m + k) * z ^ (m + k)) (c * z ^ k *
        (z * zetaDeriv (q : ℂ) f z + ((1 - 2 * 0 : ℝ) : ℂ) * f z)) :=
      ((hasSum_mul_zetaDeriv_add hq_norm 0 hf.isNormalizedAnalytic.differentiableOn hz).mul_left
        (c * z ^ k)).congr_fun fun m ↦ by
          dsimp only [seqR]
          rw [ite_eq_left (Nat.le_add_left k m), Nat.add_sub_cancel]
          simp only [mul_zero, sub_zero, ofReal_one]; rw [pow_add]; ring
    rw [← hfunc] at hadd
    refine (hasSum_nat_add_iff' (f := fun m ↦ seqR m * z ^ m) k).mp ?_
    have hzero : ∑ i ∈ Finset.range k, seqR i * z ^ i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      dsimp only [seqR]
      rw [ite_eq_right (not_le.mpr (Finset.mem_range.mp hi)), zero_mul]
    rwa [hzero, sub_zero]
  have heq := (taylorCoeffZero_eq_of_hasSum_on_ball hsumL (n + k)).symm.trans
    (taylorCoeffZero_eq_of_hasSum_on_ball hsumR (n + k))
  dsimp only [seqR] at heq
  rwa [ite_eq_left (Nat.le_add_left k n), Nat.add_sub_cancel] at heq

private lemma isQStarlike_and_logDeriv_of_qShift {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {g φ : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 1)
    (hg_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0)
    (hφ_maps : MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) (hφ0 : φ 0 = 0)
    (hshift : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      g ((q : ℂ) * z) * (1 - ((q / (2 - q) : ℝ) : ℂ) * φ z) = g z * (1 - φ z)) :
    IsQStarlike q (fun z ↦ z * g z) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      zetaLogDerivNormalized (q : ℂ) (fun w ↦ w * g w) z =
        (1 + ((q / (2 - q) : ℝ) : ℂ) * φ z) / (1 - ((q / (2 - q) : ℝ) : ℂ) * φ z) := by
  let f : ℂ → ℂ := fun z ↦ z * g z
  set c : ℝ := q / (2 - q)
  have hc_pos : 0 < c := div_pos hq.1 (by linarith [hq.2])
  have hc_lt : c < 1 := (div_lt_one (by linarith [hq.2])).mpr (by linarith [hq.2])
  have h2q : 2 - q ≠ 0 := by linarith [hq.2]
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg hq.1.le]; exact hq.2.le
  have hq_ne : (q : ℂ) ≠ 1 := fun h ↦ hq.2.ne (ofReal_inj.mp h)
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_d0 : HasDerivAt f 1 0 :=
    ((hasDerivAt_id' (0 : ℂ)).fun_mul
      ((hg.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt)).congr_deriv
      (by rw [hg0]; ring)
  have hf_norm : IsNormalizedAnalytic f :=
    isNormalizedAnalytic_iff.mpr ⟨differentiableOn_id.mul hg, by simp [f], hf_d0.deriv⟩
  have hd_eq : ∀ z : ℂ, dslope f 0 z = g z := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hf_norm.dslope_zero, hg0]
    · rw [hf_norm.dslope_eq_div hz0]; dsimp only [f]; exact mul_div_cancel_left₀ (g z) hz0
  have hcφ_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, (c : ℂ) * φ z ∈ Metric.ball (0 : ℂ) 1 :=
    fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hc_pos.le]
      exact (mul_le_of_le_one_left (norm_nonneg (φ z)) hc_lt.le).trans_lt
        (mem_ball_zero_iff.mp (hφ_maps hz))
  have hlog : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      zetaLogDerivNormalized (q : ℂ) f z = (1 + (c : ℂ) * φ z) / (1 - (c : ℂ) * φ z) :=
    fun z hz ↦ by
      have h1cφ : 1 - (c : ℂ) * φ z ≠ 0 :=
        (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hcφ_mem z hz))).ne_zero
      by_cases hz0 : z = 0
      · subst hz0; rw [zetaLogDerivNormalized_zero hq_norm hf_norm, hφ0]; simp
      · rw [zetaLogDerivNormalized_def, zetaDeriv_eq_qDeriv hq_norm hq_ne hf_norm.differentiableOn
          hz, QCalculus.qDeriv_of_ne_zero hz0, hd_eq z]
        have hs := hshift z hz
        change g ((q : ℂ) * z) * (1 - (c : ℂ) * φ z) = g z * (1 - φ z) at hs
        have h1q : 1 - (q : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq_ne)
        dsimp only [f]
        rw [div_div, div_eq_div_iff (mul_ne_zero (mul_ne_zero h1q hz0) (hg_ne z hz)) h1cφ]
        have hc_eq : (c : ℂ) = (q : ℂ) / (2 - (q : ℂ)) := by
          dsimp only [c]; rw [ofReal_div, ofReal_sub, ofReal_ofNat]
        have hq2' : (2 : ℂ) - (q : ℂ) ≠ 0 := by
          rw [← ofReal_ofNat, ← ofReal_sub, ofReal_ne_zero]; exact h2q
        have hden2 : (2 : ℂ) - (q : ℂ) - (q : ℂ) * φ z ≠ 0 := by
          intro h0
          apply h1cφ
          rw [hc_eq]
          field_simp [hq2']
          rw [h0, mul_zero]
        have hs1 : z * g z - (q : ℂ) * z * g ((q : ℂ) * z) =
            (1 - (q : ℂ)) * z * g z * ((1 + (c : ℂ) * φ z) / (1 - (c : ℂ) * φ z)) := by
          have hs_div : g ((q : ℂ) * z) = g z * (1 - φ z) / (1 - (c : ℂ) * φ z) :=
            eq_div_of_mul_eq h1cφ hs
          rw [hs_div, hc_eq]
          field_simp [h1cφ, hq2', hden2]
          ring
        have hLHS := congrArg (fun t ↦ t * (1 - (c : ℂ) * φ z)) hs1
        rw [mul_assoc ((1 - (q : ℂ)) * z * g z), div_mul_cancel₀ _ h1cφ] at hLHS
        exact hLHS.trans (mul_comm _ _)
  rw [isQStarlike_iff, isZetaStarlikeOfOrder_iff]
  refine ⟨⟨hf_norm, fun z hz ↦ by rw [hd_eq z]; exact hg_ne z hz, fun z hz ↦ ?_⟩, hlog⟩
  rw [hlog z hz, ← cayleyCaratheodoryKernel_apply]
  exact isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos (hcφ_mem z hz)

/-- Analytic $q$-Pochhammer inhabitant
$f_q(z) = \frac{z (\frac{q}{2 - q} z; q)_\infty}{(z; q)_\infty}$ of $S_q^*$ on
`Metric.ball (0 : ℂ) 1`. -/
noncomputable def qKoebeFun (q : ℝ) (z : ℂ) : ℂ :=
  z * TauCeti.qPochhammerInf (((q / (2 - q) : ℝ) : ℂ) * z) (q : ℂ) /
    TauCeti.qPochhammerInf z (q : ℂ)

/-- Function-level unfolding of `qKoebeFun`. -/
theorem qKoebeFun_def (q : ℝ) :
    qKoebeFun q = fun z ↦ z * TauCeti.qPochhammerInf (((q / (2 - q) : ℝ) : ℂ) * z) (q : ℂ) /
      TauCeti.qPochhammerInf z (q : ℂ) := by ext z; rw [qKoebeFun]

/-- Pointwise evaluation formula for `qKoebeFun`. -/
@[simp, grind =] theorem qKoebeFun_apply (q : ℝ) (z : ℂ) :
    qKoebeFun q z = z * TauCeti.qPochhammerInf (((q / (2 - q) : ℝ) : ℂ) * z) (q : ℂ) /
      TauCeti.qPochhammerInf z (q : ℂ) := by rw [qKoebeFun]

private lemma qKoebeFun_props {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsQStarlike q (qKoebeFun q) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      zetaLogDerivNormalized (q : ℂ) (qKoebeFun q) z =
        (1 + ((q / (2 - q) : ℝ) : ℂ) * z) / (1 - ((q / (2 - q) : ℝ) : ℂ) * z) := by
  set c : ℝ := q / (2 - q)
  have hc_pos : 0 < c := div_pos hq.1 (by linarith [hq.2])
  have hc_lt : c < 1 := (div_lt_one (by linarith [hq.2])).mpr (by linarith [hq.2])
  have hq_lt : ‖(q : ℂ)‖ < 1 := by rw [norm_real, Real.norm_of_nonneg hq.1.le]; exact hq.2
  let g : ℂ → ℂ := fun z ↦
    TauCeti.qPochhammerInf ((c : ℂ) * z) (q : ℂ) / TauCeti.qPochhammerInf z (q : ℂ)
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, TauCeti.qPochhammerInf z (q : ℂ) ≠ 0 :=
    fun _ hz ↦ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_lt (mem_ball_zero_iff.mp hz)
  have hnum_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, TauCeti.qPochhammerInf ((c : ℂ) * z) (q : ℂ) ≠ 0 :=
    fun z hz ↦ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_lt <| by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hc_pos.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) hc_lt.le).trans_lt (mem_ball_zero_iff.mp hz)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (((TauCeti.differentiable_qPochhammerInf_left hq_lt).comp
      ((differentiable_const _).mul differentiable_id)).differentiableOn).div
      (TauCeti.differentiable_qPochhammerInf_left hq_lt).differentiableOn hden_ne
  have hfeq : qKoebeFun q = fun z ↦ z * g z := funext fun z ↦ by
    rw [qKoebeFun_apply]; dsimp only [g]; rw [mul_div_assoc]
  rw [hfeq]
  refine isQStarlike_and_logDeriv_of_qShift hq hg_diff (by simp [g])
    (fun z hz ↦ div_ne_zero (hnum_ne z hz) (hden_ne z hz)) (mapsTo_id _) rfl fun z hz ↦ ?_
  change TauCeti.qPochhammerInf ((c : ℂ) * ((q : ℂ) * z)) (q : ℂ) /
      TauCeti.qPochhammerInf ((q : ℂ) * z) (q : ℂ) * (1 - (c : ℂ) * z) =
    TauCeti.qPochhammerInf ((c : ℂ) * z) (q : ℂ) / TauCeti.qPochhammerInf z (q : ℂ) * (1 - z)
  have hs1 := TauCeti.qPochhammerInf_eq_mul_shift hq_lt ((c : ℂ) * z)
  have hs2 := TauCeti.qPochhammerInf_eq_mul_shift hq_lt z
  rw [show (c : ℂ) * z * (q : ℂ) = (c : ℂ) * ((q : ℂ) * z) by ring] at hs1
  rw [mul_comm z (q : ℂ)] at hs2
  have hd1 : TauCeti.qPochhammerInf z (q : ℂ) ≠ 0 := hden_ne z hz
  have hd2 : TauCeti.qPochhammerInf ((q : ℂ) * z) (q : ℂ) ≠ 0 := hden_ne ((q : ℂ) * z) <| by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hq_lt.le).trans_lt (mem_ball_zero_iff.mp hz)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hd2 hd1, hs1, hs2]; ring

/-- For `q ∈ Set.Ioo 0 1`, `qKoebeFun q` belongs to `IsQStarlike q`. -/
theorem isQStarlike_qKoebeFun {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsQStarlike q (qKoebeFun q) := (qKoebeFun_props hq).1

/-- Closed form of `zetaLogDerivNormalized` for `qKoebeFun q` on `Metric.ball (0 : ℂ) 1`. -/
theorem zetaLogDerivNormalized_qKoebeFun {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : zetaLogDerivNormalized (q : ℂ) (qKoebeFun q) z =
      (1 + ((q / (2 - q) : ℝ) : ℂ) * z) / (1 - ((q / (2 - q) : ℝ) : ℂ) * z) :=
  (qKoebeFun_props hq).2 z hz

/-- On `Metric.ball (0 : ℂ) 1`, `zetaSchwarzMap (q : ℂ) 0 (qKoebeFun q) z` equals
`((q / (2 - q) : ℝ) : ℂ) * z`. -/
theorem zetaSchwarzMap_qKoebeFun {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    zetaSchwarzMap (q : ℂ) 0 (qKoebeFun q) z = ((q / (2 - q) : ℝ) : ℂ) * z := by
  have hc_pos : 0 < q / (2 - q) := div_pos hq.1 (by linarith [hq.2])
  have hc_lt : q / (2 - q) < 1 := (div_lt_one (by linarith [hq.2])).mpr (by linarith [hq.2])
  have h1cz : 1 - ((q / (2 - q) : ℝ) : ℂ) * z ≠ 0 := by
    refine (isUnit_one_sub_of_norm_lt_one ?_).ne_zero
    rw [norm_mul, norm_real, Real.norm_of_nonneg hc_pos.le]
    exact (mul_le_of_le_one_left (norm_nonneg z) hc_lt.le).trans_lt (mem_ball_zero_iff.mp hz)
  rw [zetaSchwarzMap_apply, cayleySchwarzMap_apply]
  simp only [ofReal_zero, sub_zero, ofReal_one, div_one, zetaLogDerivNormalized_qKoebeFun hq hz]
  field_simp [h1cz]; ring

/-- Second Taylor coefficient of `qKoebeFun q` for `q ∈ Set.Ioo 0 1`:
`taylorCoeffZero (qKoebeFun q) 2 = 2 / (2 - q)`. -/
theorem taylorCoeffZero_qKoebeFun_two {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    taylorCoeffZero (qKoebeFun q) 2 = ((2 / (2 - q) : ℝ) : ℂ) := by
  have hqs := isQStarlike_qKoebeFun hq
  have hrec := qStarlike_schwarz_coeff_rec hq hqs 1
    (fun _ hz ↦ by simpa only [pow_one] using zetaSchwarzMap_qKoebeFun hq hz) 1
  have hq2 : QAnalogue.qInt (q : ℂ) 2 - 1 = (q : ℂ) := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one, add_sub_cancel_left]
  rw [show 1 + 1 = 2 from rfl, hq2, QAnalogue.qInt_one_right, taylorCoeffZero_one,
    hqs.isNormalizedAnalytic.deriv_zero, mul_one] at hrec
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr hq.1.ne')
  rw [hrec]; push_cast; field_simp [show 2 - q ≠ 0 by linarith [hq.2]]; ring

/-- For `q ∈ Set.Ioo 0 1`, `taylorCoeffZero (qKoebeFun q) 2 ≠ 0`. -/
theorem taylorCoeffZero_qKoebeFun_two_ne_zero {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    taylorCoeffZero (qKoebeFun q) 2 ≠ 0 := by
  rw [taylorCoeffZero_qKoebeFun_two hq, ofReal_ne_zero]
  exact div_ne_zero two_ne_zero (by linarith [hq.2])

/-- Odd analytic $q$-Pochhammer inhabitant
$g_q(z) = \frac{z (\frac{q}{2 - q} z^2; q^2)_\infty}{(z^2; q^2)_\infty}$ of $S_q^*$ on
`Metric.ball (0 : ℂ) 1`. -/
noncomputable def qOddStarlikeFun (q : ℝ) (z : ℂ) : ℂ :=
  z * TauCeti.qPochhammerInf (((q / (2 - q) : ℝ) : ℂ) * z ^ 2) ((q : ℂ) ^ 2) /
    TauCeti.qPochhammerInf (z ^ 2) ((q : ℂ) ^ 2)

/-- Function-level unfolding of `qOddStarlikeFun`. -/
theorem qOddStarlikeFun_def (q : ℝ) :
    qOddStarlikeFun q = fun z ↦
      z * TauCeti.qPochhammerInf (((q / (2 - q) : ℝ) : ℂ) * z ^ 2) ((q : ℂ) ^ 2) /
        TauCeti.qPochhammerInf (z ^ 2) ((q : ℂ) ^ 2) := by ext z; rw [qOddStarlikeFun]

/-- Pointwise evaluation formula for `qOddStarlikeFun`. -/
@[simp, grind =] theorem qOddStarlikeFun_apply (q : ℝ) (z : ℂ) :
    qOddStarlikeFun q z =
      z * TauCeti.qPochhammerInf (((q / (2 - q) : ℝ) : ℂ) * z ^ 2) ((q : ℂ) ^ 2) /
        TauCeti.qPochhammerInf (z ^ 2) ((q : ℂ) ^ 2) := by rw [qOddStarlikeFun]

private lemma qOddStarlikeFun_props {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsQStarlike q (qOddStarlikeFun q) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      zetaLogDerivNormalized (q : ℂ) (qOddStarlikeFun q) z =
        (1 + ((q / (2 - q) : ℝ) : ℂ) * z ^ 2) / (1 - ((q / (2 - q) : ℝ) : ℂ) * z ^ 2) := by
  set c : ℝ := q / (2 - q)
  have hc_pos : 0 < c := div_pos hq.1 (by linarith [hq.2])
  have hc_lt : c < 1 := (div_lt_one (by linarith [hq.2])).mpr (by linarith [hq.2])
  have hq2_lt : ‖(q : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, norm_real, Real.norm_of_nonneg hq.1.le]; nlinarith [hq.1, hq.2]
  have hsq_maps : MapsTo (fun z : ℂ ↦ z ^ 2) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_pow]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
  let g : ℂ → ℂ := fun z ↦
    TauCeti.qPochhammerInf ((c : ℂ) * z ^ 2) ((q : ℂ) ^ 2) /
      TauCeti.qPochhammerInf (z ^ 2) ((q : ℂ) ^ 2)
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, TauCeti.qPochhammerInf (z ^ 2) ((q : ℂ) ^ 2) ≠ 0 :=
    fun z hz ↦ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2_lt
      (mem_ball_zero_iff.mp (hsq_maps hz))
  have hnum_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      TauCeti.qPochhammerInf ((c : ℂ) * z ^ 2) ((q : ℂ) ^ 2) ≠ 0 := fun z hz ↦
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2_lt <| by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hc_pos.le]
      exact (mul_le_of_le_one_left (norm_nonneg (z ^ 2)) hc_lt.le).trans_lt
        (mem_ball_zero_iff.mp (hsq_maps hz))
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (((TauCeti.differentiable_qPochhammerInf_left hq2_lt).comp
      ((differentiable_const _).mul (differentiable_pow 2))).differentiableOn).div
      (((TauCeti.differentiable_qPochhammerInf_left hq2_lt).comp
        (differentiable_pow 2)).differentiableOn) hden_ne
  have hfeq : qOddStarlikeFun q = fun z ↦ z * g z := funext fun z ↦ by
    rw [qOddStarlikeFun_apply]; dsimp only [g]; rw [mul_div_assoc]
  rw [hfeq]
  refine isQStarlike_and_logDeriv_of_qShift hq hg_diff (by simp [g])
    (fun z hz ↦ div_ne_zero (hnum_ne z hz) (hden_ne z hz)) hsq_maps (by norm_num) fun z hz ↦ ?_
  change TauCeti.qPochhammerInf ((c : ℂ) * ((q : ℂ) * z) ^ 2) ((q : ℂ) ^ 2) /
      TauCeti.qPochhammerInf (((q : ℂ) * z) ^ 2) ((q : ℂ) ^ 2) * (1 - (c : ℂ) * z ^ 2) =
    TauCeti.qPochhammerInf ((c : ℂ) * z ^ 2) ((q : ℂ) ^ 2) /
      TauCeti.qPochhammerInf (z ^ 2) ((q : ℂ) ^ 2) * (1 - z ^ 2)
  have hs1 := TauCeti.qPochhammerInf_eq_mul_shift hq2_lt ((c : ℂ) * z ^ 2)
  have hs2 := TauCeti.qPochhammerInf_eq_mul_shift hq2_lt (z ^ 2)
  rw [show (c : ℂ) * z ^ 2 * (q : ℂ) ^ 2 = (c : ℂ) * ((q : ℂ) * z) ^ 2 by ring] at hs1
  rw [show z ^ 2 * (q : ℂ) ^ 2 = ((q : ℂ) * z) ^ 2 by ring] at hs2
  have hd1 : TauCeti.qPochhammerInf (z ^ 2) ((q : ℂ) ^ 2) ≠ 0 := hden_ne z hz
  have hd2 : TauCeti.qPochhammerInf (((q : ℂ) * z) ^ 2) ((q : ℂ) ^ 2) ≠ 0 :=
    hden_ne ((q : ℂ) * z) <| by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hq.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) hq.2.le).trans_lt (mem_ball_zero_iff.mp hz)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hd2 hd1, hs1, hs2]; ring

/-- For `q ∈ Set.Ioo 0 1`, `qOddStarlikeFun q` belongs to `IsQStarlike q`. -/
theorem isQStarlike_qOddStarlikeFun {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsQStarlike q (qOddStarlikeFun q) := (qOddStarlikeFun_props hq).1

/-- Closed form of `zetaLogDerivNormalized` for `qOddStarlikeFun q` on `Metric.ball (0 : ℂ) 1`. -/
theorem zetaLogDerivNormalized_qOddStarlikeFun {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : zetaLogDerivNormalized (q : ℂ) (qOddStarlikeFun q) z =
      (1 + ((q / (2 - q) : ℝ) : ℂ) * z ^ 2) / (1 - ((q / (2 - q) : ℝ) : ℂ) * z ^ 2) :=
  (qOddStarlikeFun_props hq).2 z hz

/-- On `Metric.ball (0 : ℂ) 1`, `zetaSchwarzMap (q : ℂ) 0 (qOddStarlikeFun q) z` equals
`((q / (2 - q) : ℝ) : ℂ) * z ^ 2`. -/
theorem zetaSchwarzMap_qOddStarlikeFun {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    zetaSchwarzMap (q : ℂ) 0 (qOddStarlikeFun q) z = ((q / (2 - q) : ℝ) : ℂ) * z ^ 2 := by
  have hc_pos : 0 < q / (2 - q) := div_pos hq.1 (by linarith [hq.2])
  have hc_lt : q / (2 - q) < 1 := (div_lt_one (by linarith [hq.2])).mpr (by linarith [hq.2])
  have h1cz2 : 1 - ((q / (2 - q) : ℝ) : ℂ) * z ^ 2 ≠ 0 := by
    refine (isUnit_one_sub_of_norm_lt_one ?_).ne_zero
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hc_pos.le]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    exact (mul_le_of_le_one_left (sq_nonneg ‖z‖) hc_lt.le).trans_lt hz2
  rw [zetaSchwarzMap_apply, cayleySchwarzMap_apply]
  simp only [ofReal_zero, sub_zero, ofReal_one, div_one,
    zetaLogDerivNormalized_qOddStarlikeFun hq hz]
  field_simp [h1cz2]; ring

/-- Vanishing second Taylor coefficient of `qOddStarlikeFun q` for `q ∈ Set.Ioo 0 1`. -/
@[simp] theorem taylorCoeffZero_qOddStarlikeFun_two {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    taylorCoeffZero (qOddStarlikeFun q) 2 = 0 := by
  have hqs := isQStarlike_qOddStarlikeFun hq
  have hrec := qStarlike_schwarz_coeff_rec hq hqs 2
    (fun _ hz ↦ zetaSchwarzMap_qOddStarlikeFun hq hz) 0
  have hq2 : QAnalogue.qInt (q : ℂ) 2 - 1 = (q : ℂ) := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one, add_sub_cancel_left]
  rw [zero_add, hq2, taylorCoeffZero_zero, hqs.isNormalizedAnalytic.map_zero, mul_zero] at hrec
  exact mul_eq_zero.mp hrec |>.resolve_left (ofReal_ne_zero.mpr hq.1.ne')

/-- Third Taylor coefficient of `qOddStarlikeFun q` for `q ∈ Set.Ioo 0 1`:
`taylorCoeffZero (qOddStarlikeFun q) 3 = 2 / ((2 - q) * (1 + q))`. -/
theorem taylorCoeffZero_qOddStarlikeFun_three {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    taylorCoeffZero (qOddStarlikeFun q) 3 = ((2 / ((2 - q) * (1 + q)) : ℝ) : ℂ) := by
  have hqs := isQStarlike_qOddStarlikeFun hq
  have hrec := qStarlike_schwarz_coeff_rec hq hqs 2
    (fun _ hz ↦ zetaSchwarzMap_qOddStarlikeFun hq hz) 1
  have hq3 : QAnalogue.qInt (q : ℂ) 3 - 1 = (q : ℂ) * (1 + (q : ℂ)) := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]; ring
  rw [show 1 + 2 = 3 from rfl, hq3, QAnalogue.qInt_one_right, taylorCoeffZero_one,
    hqs.isNormalizedAnalytic.deriv_zero, mul_one] at hrec
  have h1q : 1 + (q : ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_add, ofReal_ne_zero]; linarith [hq.1]
  apply mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.mpr hq.1.ne') h1q)
  rw [hrec]; push_cast
  field_simp [show 2 - q ≠ 0 by linarith [hq.2], show 1 + q ≠ 0 by linarith [hq.1]]; ring

/-- For `q ∈ Set.Ioo 0 1`, `taylorCoeffZero (qOddStarlikeFun q) 3 ≠ 0`. -/
theorem taylorCoeffZero_qOddStarlikeFun_three_ne_zero {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    taylorCoeffZero (qOddStarlikeFun q) 3 ≠ 0 := by
  rw [taylorCoeffZero_qOddStarlikeFun_three hq, ofReal_ne_zero]
  exact div_ne_zero two_ne_zero (mul_ne_zero (by linarith [hq.2]) (by linarith [hq.1]))

end InfiniteProductInhabitants

end Papers.arxiv_2508_03223
