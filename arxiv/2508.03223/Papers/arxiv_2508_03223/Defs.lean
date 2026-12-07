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

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.UnivalentFunctions.Starlike

/-!
# The $\zeta$-Difference Operator and $\zeta$-Starlike Function Classes

This module formalizes Section 1 of `arXiv:2508.03223v2` (*Coefficient estimates for the
$q$-starlike class*, Ming Li and Ao-Li Zhu) under standard Lean axioms:

1. **Ruscheweyh convolution derivative identity**: representation of `deriv f` on
   `Metric.ball (0 : ℂ) 1` via Hadamard convolution with the Koebe kernel `w ↦ w / (1 - w) ^ 2`.
2. **Piejko–Sokół–Trąbka-Więcław kernel and $\zeta$-difference operator $D_\zeta$**:
   `zetaStarlikeKernel`, `zetaDeriv`, $q$-integer Taylor expansions on the unit disc, exact
   agreement with Jackson's $q$-derivative `QCalculus.qDeriv` for `‖ζ‖ ≤ 1`, `ζ ≠ 1`,
   specialization to `deriv` at `ζ = 1`, and the left-hand limit `q → 1⁻`.
3. **Classes $S_\zeta^*(\alpha)$, $S_q^*$, and $PS_q^*$**: `zetaLogDerivNormalized`,
   `IsZetaStarlikeOfOrder`, `IsQStarlike`, and the Ismail–Merkes–Styer class
   `IsGeneralizedQStarlike`, together with classical `ζ = 1` equivalence, inclusion
   $PS_q^* \subseteq S_q^*$ for $q \in (0, 1)$, and rotational/radial scaling invariance.

## Main declarations

- `Papers.arxiv_2508_03223.dslope_hadamardProd_koebe_eq_deriv`,
  `Papers.arxiv_2508_03223.deriv_eq_div_hadamardProd_koebe`.
- `Papers.arxiv_2508_03223.zetaStarlikeKernel`, `Papers.arxiv_2508_03223.zetaDeriv`,
  `Papers.arxiv_2508_03223.zetaDeriv_eq_qDeriv`,
  `Papers.arxiv_2508_03223.zetaDeriv_one_eq_deriv`,
  `Papers.arxiv_2508_03223.tendsto_qDeriv_nhdsWithin_one`,
  `Papers.arxiv_2508_03223.tendsto_zetaDeriv_nhdsWithin_one`.
- `Papers.arxiv_2508_03223.zetaLogDerivNormalized`,
  `Papers.arxiv_2508_03223.IsZetaStarlikeOfOrder`, `Papers.arxiv_2508_03223.IsQStarlike`,
  `Papers.arxiv_2508_03223.IsGeneralizedQStarlike`,
  `Papers.arxiv_2508_03223.isGeneralizedQStarlike_iff_norm_sub_le`,
  `Papers.arxiv_2508_03223.IsGeneralizedQStarlike.isQStarlike`.

## Source correspondence

In `q_starlike_functions0809.tex` (`arXiv:2508.03223v2`):

- Section 1, Equation (1): `Complex.IsNormalizedAnalytic`.
- Section 1, Equation (2) (lines 59–67): `hadamardProd_koebe_eq_mul_deriv`,
  `dslope_hadamardProd_koebe_eq_deriv`, `deriv_eq_div_hadamardProd_koebe`.
- Section 1, Equation (3) and Jackson $q$-derivative limit (lines 68–89):
  `zetaStarlikeKernel`, `zetaDeriv`, `mul_zetaDeriv_eq_hadamardProd`,
  `zetaDeriv_eq_div_hadamardProd`, `zetaDeriv_eq_qDeriv`, `zetaDeriv_one_eq_deriv`,
  `tendsto_qDeriv_nhdsWithin_one`, `tendsto_zetaDeriv_nhdsWithin_one`.
- Section 1, Definition 1.1 and Equation (4) (`\label{def}`, lines 74–95): `zetaLogDerivNormalized`,
  `IsZetaStarlikeOfOrder`, `isZetaStarlikeOfOrder_iff_mul_div_re_gt`,
  `isZetaStarlikeOfOrder_one_iff`, `IsQStarlike`, `isQStarlike_iff_re_qDeriv_pos`,
  `IsGeneralizedQStarlike`, `isGeneralizedQStarlike_iff_norm_sub_le`,
  `IsGeneralizedQStarlike.isQStarlike`.

## Formalization notes

None.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2508_03223

/-! ### 1. Ruscheweyh Convolution Derivative Identity -/

section RuscheweyhDeriv

private lemma ruscheweyhKernel_two_eq :
    ruscheweyhKernel 2 = fun w : ℂ ↦ w / (1 - w) ^ 2 := by
  ext w
  rw [ruscheweyhKernel_apply, ofReal_ofNat, cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
    cpow_natCast, div_eq_mul_inv]

/-- Hadamard convolution of a holomorphic function `f` on `Metric.ball (0 : ℂ) 1` with the Koebe
kernel `w ↦ w / (1 - w) ^ 2` equals `z * deriv f z` throughout `Metric.ball (0 : ℂ) 1`. -/
theorem hadamardProd_koebe_eq_mul_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hadamardProd f (fun w ↦ w / (1 - w) ^ 2) z = z * deriv f z := by
  rw [← ruscheweyhKernel_two_eq, hadamardProd_comm, ← ruscheweyhOp_apply]
  exact ruscheweyhOp_two_eqOn hf hz

/-- Difference-quotient form of the Ruscheweyh convolution derivative identity on
`Metric.ball (0 : ℂ) 1`: `dslope (hadamardProd f (fun w ↦ w / (1 - w) ^ 2)) 0 z = deriv f z`. -/
theorem dslope_hadamardProd_koebe_eq_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (hadamardProd f (fun w ↦ w / (1 - w) ^ 2)) 0 z = deriv f z := by
  set H : ℂ → ℂ := hadamardProd f (fun w ↦ w / (1 - w) ^ 2)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hHeq : EqOn H (fun w ↦ w * deriv f w) (Metric.ball 0 1) :=
    fun _ hw ↦ hadamardProd_koebe_eq_mul_deriv hf hw
  by_cases hz0 : z = 0
  · subst hz0
    have hd : HasDerivAt (fun w : ℂ ↦ w * deriv f w)
        (1 * deriv f 0 + 0 * deriv (deriv f) 0) 0 :=
      (hasDerivAt_id' 0).fun_mul
        (((hf.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt)
    rw [dslope_same, (hHeq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq, hd.deriv]
    ring
  · rw [dslope_of_ne _ hz0, slope_def_field, hHeq hz, hHeq h0]
    dsimp only
    rw [zero_mul, sub_zero, sub_zero, mul_div_cancel_left₀ _ hz0]

/-- Away from the origin on `Metric.ball (0 : ℂ) 1`, the complex derivative of a holomorphic
function `f` equals `hadamardProd f (fun w ↦ w / (1 - w) ^ 2) z / z`. -/
theorem deriv_eq_div_hadamardProd_koebe {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) :
    deriv f z = hadamardProd f (fun w ↦ w / (1 - w) ^ 2) z / z := by
  rw [hadamardProd_koebe_eq_mul_deriv hf hz, mul_div_cancel_left₀ _ hz0]

end RuscheweyhDeriv

/-! ### 2. Piejko–Sokół–Trąbka-Więcław Kernel and the $\zeta$-Difference Operator -/

section ZetaDeriv

/-- The Piejko–Sokół–Trąbka-Więcław convolution kernel
$K_\zeta(z) = \frac{z}{(1 - \zeta z)(1 - z)}$ generating the $\zeta$-difference operator. -/
noncomputable def zetaStarlikeKernel (ζ z : ℂ) : ℂ := z / ((1 - ζ * z) * (1 - z))

/-- Function-level unfolding of `zetaStarlikeKernel`. -/
theorem zetaStarlikeKernel_def (ζ : ℂ) :
    zetaStarlikeKernel ζ = fun z ↦ z / ((1 - ζ * z) * (1 - z)) := by ext z; rw [zetaStarlikeKernel]

/-- Pointwise evaluation formula for `zetaStarlikeKernel`. -/
@[simp, grind =] theorem zetaStarlikeKernel_apply (ζ z : ℂ) :
    zetaStarlikeKernel ζ z = z / ((1 - ζ * z) * (1 - z)) := by rw [zetaStarlikeKernel]

/-- `zetaStarlikeKernel ζ` vanishes at the origin. -/
theorem zetaStarlikeKernel_zero (ζ : ℂ) : zetaStarlikeKernel ζ 0 = 0 := by simp

private lemma one_sub_mul_ne_zero_of_mem_ball {ζ z : ℂ} (hζ : ‖ζ‖ ≤ 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - ζ * z ≠ 0 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlt : ‖ζ * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hζ).trans_lt hz1
  exact (isUnit_one_sub_of_norm_lt_one hlt).ne_zero

/-- For `‖ζ‖ ≤ 1`, `zetaStarlikeKernel ζ` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_zetaStarlikeKernel {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    DifferentiableOn ℂ (zetaStarlikeKernel ζ) (Metric.ball 0 1) := by
  rw [zetaStarlikeKernel_def]
  refine differentiableOn_id.div
    (((differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const ζ).mul differentiableOn_id)).mul
      ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id)) fun z hz ↦ ?_
  exact mul_ne_zero (one_sub_mul_ne_zero_of_mem_ball hζ hz)
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero

/-- Convergent $q$-integer power series expansion
$\sum_{n = 0}^\infty [n]_\zeta z^n = \frac{z}{(1 - \zeta z)(1 - z)}$ on `Metric.ball (0 : ℂ) 1`
when `‖ζ‖ ≤ 1`. -/
theorem hasSum_zetaStarlikeKernel {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ QAnalogue.qInt ζ n * z ^ n) (zetaStarlikeKernel ζ z) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hz1).ne_zero
  by_cases hζ1 : ζ = 1
  · subst hζ1
    rw [zetaStarlikeKernel_apply, one_mul, ← sq]
    simpa [QAnalogue.qInt_one_left] using hasSum_coe_mul_geometric_of_norm_lt_one hz1
  · have hζz1 : ‖ζ * z‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg z) hζ).trans_lt hz1
    have h1ζz : 1 - ζ * z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hζz1).ne_zero
    have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ1)
    have hdiff := ((hasSum_geometric_of_norm_lt_one hz1).sub
      (hasSum_geometric_of_norm_lt_one hζz1)).mul_left (1 - ζ)⁻¹
    have hval : (1 - ζ)⁻¹ * ((1 - z)⁻¹ - (1 - ζ * z)⁻¹) = zetaStarlikeKernel ζ z := by
      rw [zetaStarlikeKernel_apply]
      field_simp [h1ζ, h1z, h1ζz]
      ring
    rw [hval] at hdiff
    refine hdiff.congr_fun fun n ↦ ?_
    rw [QCalculus.qInt_eq_one_sub_pow_div hζ1 n, mul_pow]
    field_simp [h1ζ]

/-- For `‖ζ‖ ≤ 1`, the `n`-th Taylor coefficient at `0` of `zetaStarlikeKernel ζ` is the
$q$-integer `QAnalogue.qInt ζ n`. -/
@[simp]
theorem taylorCoeffZero_zetaStarlikeKernel {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (n : ℕ) :
    taylorCoeffZero (zetaStarlikeKernel ζ) n = QAnalogue.qInt ζ n :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_zetaStarlikeKernel hζ hz) n

/-- For `‖ζ‖ ≤ 1`, `zetaStarlikeKernel ζ` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_zetaStarlikeKernel {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    IsNormalizedAnalytic (zetaStarlikeKernel ζ) := by
  refine isNormalizedAnalytic_iff.mpr
    ⟨differentiableOn_zetaStarlikeKernel hζ, zetaStarlikeKernel_zero ζ, ?_⟩
  simpa only [taylorCoeffZero_one, QAnalogue.qInt_one_right] using
    taylorCoeffZero_zetaStarlikeKernel hζ 1

/-- The Piejko–Sokół–Trąbka-Więcław $\zeta$-difference operator
$D_\zeta f(z) = \mathrm{dslope}(f \odot K_\zeta, 0)(z)$, extending $\frac{1}{z}(f * K_\zeta)(z)$
holomorphically across $z = 0$. -/
noncomputable def zetaDeriv (ζ : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  dslope (hadamardProd f (zetaStarlikeKernel ζ)) 0 z

/-- Pointwise unfolding of `zetaDeriv`. -/
theorem zetaDeriv_def (ζ : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    zetaDeriv ζ f z = dslope (hadamardProd f (zetaStarlikeKernel ζ)) 0 z := by rw [zetaDeriv]

private lemma hadamardProd_zetaStarlikeKernel_zero (ζ : ℂ) (f : ℂ → ℂ) :
    hadamardProd f (zetaStarlikeKernel ζ) 0 = 0 := by
  rw [hadamardProd_apply]
  refine ((hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℂ)) 0).congr_fun fun n ↦ ?_).tsum_eq
  cases n <;> simp [taylorCoeffZero_zero]

/-- Unconditional product identity `z * zetaDeriv ζ f z = hadamardProd f (zetaStarlikeKernel ζ) z`.
-/
theorem mul_zetaDeriv_eq_hadamardProd (ζ : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    z * zetaDeriv ζ f z = hadamardProd f (zetaStarlikeKernel ζ) z := by
  have h := sub_smul_dslope (hadamardProd f (zetaStarlikeKernel ζ)) 0 z
  rwa [sub_zero, smul_eq_mul, hadamardProd_zetaStarlikeKernel_zero, sub_zero] at h

/-- Away from `0`, `zetaDeriv ζ f z = hadamardProd f (zetaStarlikeKernel ζ) z / z`. -/
theorem zetaDeriv_eq_div_hadamardProd (ζ : ℂ) (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    zetaDeriv ζ f z = hadamardProd f (zetaStarlikeKernel ζ) z / z := by
  rw [← mul_zetaDeriv_eq_hadamardProd, mul_div_cancel_left₀ _ hz]

/-- For `‖ζ‖ ≤ 1` and `f` holomorphic on `Metric.ball (0 : ℂ) 1`, `zetaDeriv ζ f` is complex
differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_zetaDeriv {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (zetaDeriv ζ f) (Metric.ball 0 1) :=
  (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
    (differentiableOn_hadamardProd hf (differentiableOn_zetaStarlikeKernel hζ))

/-- At the origin, `zetaDeriv ζ f 0 = deriv f 0` whenever `‖ζ‖ ≤ 1` and `f` is holomorphic on
`Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem zetaDeriv_zero {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    zetaDeriv ζ f 0 = deriv f 0 := by
  have hc := taylorCoeffZero_hadamardProd hf (differentiableOn_zetaStarlikeKernel hζ) 1
  rw [taylorCoeffZero_one, taylorCoeffZero_one, taylorCoeffZero_zetaStarlikeKernel hζ 1,
    QAnalogue.qInt_one_right, mul_one] at hc
  rw [zetaDeriv_def, dslope_same, hc]

/-- Power-series expansion $z D_\zeta f(z) = \sum_{n = 0}^\infty [n]_\zeta a_n z^n$ on
`Metric.ball (0 : ℂ) 1` for `‖ζ‖ ≤ 1` and holomorphic `f`. -/
theorem hasSum_mul_zetaDeriv {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ QAnalogue.qInt ζ n * taylorCoeffZero f n * z ^ n)
      (z * zetaDeriv ζ f z) := by
  rw [mul_zetaDeriv_eq_hadamardProd]
  refine (hasSum_hadamardProd hf (differentiableOn_zetaStarlikeKernel hζ) hz).congr_fun fun n ↦ ?_
  rw [taylorCoeffZero_zetaStarlikeKernel hζ n, mul_comm (taylorCoeffZero f n)]

/-- The `n`-th Taylor coefficient at `0` of `z ↦ z * zetaDeriv ζ f z` equals
`QAnalogue.qInt ζ n * taylorCoeffZero f n`. -/
@[simp]
theorem taylorCoeffZero_mul_zetaDeriv {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ z * zetaDeriv ζ f z) n =
      QAnalogue.qInt ζ n * taylorCoeffZero f n :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_mul_zetaDeriv hζ hf hz) n

/-- Power-series expansion $D_\zeta f(z) = \sum_{n = 0}^\infty [n + 1]_\zeta a_{n + 1} z^n$ on
`Metric.ball (0 : ℂ) 1` for `‖ζ‖ ≤ 1` and holomorphic `f`. -/
theorem hasSum_zetaDeriv {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ QAnalogue.qInt ζ (n + 1) * taylorCoeffZero f (n + 1) * z ^ n)
      (zetaDeriv ζ f z) := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [zetaDeriv_zero hζ hf]
    refine (hasSum_ite_eq (0 : ℕ) (deriv f 0)).congr_fun fun n ↦ ?_
    cases n with
    | zero => simp [taylorCoeffZero_one]
    | succ n => simp
  · have hm := hasSum_mul_zetaDeriv hζ hf hz
    rw [← hasSum_nat_add_iff' 1] at hm
    simp only [Finset.sum_range_one, QAnalogue.qInt_zero, zero_mul, sub_zero] at hm
    have hm' := hm.mul_left z⁻¹
    rw [inv_mul_cancel_left₀ hz0] at hm'
    refine hm'.congr_fun fun n ↦ ?_
    rw [pow_succ']
    field_simp [hz0]

/-- The `n`-th Taylor coefficient at `0` of `zetaDeriv ζ f` equals
`QAnalogue.qInt ζ (n + 1) * taylorCoeffZero f (n + 1)`. -/
@[simp]
theorem taylorCoeffZero_zetaDeriv {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (zetaDeriv ζ f) n =
      QAnalogue.qInt ζ (n + 1) * taylorCoeffZero f (n + 1) :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_zetaDeriv hζ hf hz) n

/-- **Jackson $q$-derivative bridge.** When `‖ζ‖ ≤ 1` and `ζ ≠ 1`, the convolution operator
`zetaDeriv ζ f` agrees with `QCalculus.qDeriv ζ f` throughout `Metric.ball (0 : ℂ) 1` for
every holomorphic `f`. -/
theorem zetaDeriv_eq_qDeriv {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (hζ1 : ζ ≠ 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    zetaDeriv ζ f z = QCalculus.qDeriv ζ f z := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [zetaDeriv_zero hζ hf, QCalculus.qDeriv_zero]
  · have hζz : ζ * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg z) hζ).trans_lt (mem_ball_zero_iff.mp hz)
    have hsub := (hasSum_taylorCoeffZero_mul_pow hf hz).sub
      (hasSum_taylorCoeffZero_mul_pow hf hζz)
    have hmul := (hasSum_mul_zetaDeriv hζ hf hz).mul_left (1 - ζ)
    have heq : (1 - ζ) * (z * zetaDeriv ζ f z) = f z - f (ζ * z) :=
      hmul.unique <| hsub.congr_fun fun n ↦ by
        rw [mul_pow, show (1 - ζ) * (QAnalogue.qInt ζ n * taylorCoeffZero f n * z ^ n) =
          ((1 - ζ) * QAnalogue.qInt ζ n) * taylorCoeffZero f n * z ^ n by ring,
          QAnalogue.one_sub_mul_qInt]
        ring
    have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ1)
    rw [QCalculus.qDeriv_of_ne_zero hz0, ← heq]
    field_simp [h1ζ, hz0]

/-- At `ζ = 1`, `zetaDeriv 1 f` coincides with the complex derivative `deriv f` throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem zetaDeriv_one_eq_deriv {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    zetaDeriv 1 f z = deriv f z := by
  have hker : zetaStarlikeKernel 1 = fun w : ℂ ↦ w / (1 - w) ^ 2 := by
    ext w
    rw [zetaStarlikeKernel_apply, one_mul, ← sq]
  rw [zetaDeriv_def, hker]
  exact dslope_hadamardProd_koebe_eq_deriv hf hz

/-- Classical left-hand limit $\lim_{q \to 1^-} D_q f(z) = f'(z)$ on `Metric.ball (0 : ℂ) 1`. -/
theorem tendsto_qDeriv_nhdsWithin_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Tendsto (fun q : ℝ ↦ QCalculus.qDeriv (q : ℂ) f z) (𝓝[<] (1 : ℝ)) (𝓝 (deriv f z)) := by
  by_cases hz0 : z = 0
  · subst hz0
    simpa only [QCalculus.qDeriv_zero] using tendsto_const_nhds
  · have hfd : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have harg : Tendsto (fun q : ℝ ↦ (q : ℂ) * z) (𝓝[<] (1 : ℝ)) (𝓝[≠] z) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun q hq ↦ ?_⟩
      · simpa only [ofReal_one, one_mul] using
          (continuous_ofReal.tendsto (1 : ℝ)).mul_const z |>.mono_left nhdsWithin_le_nhds
      · rw [mem_compl_singleton_iff]
        intro heq
        have hq1 : (q : ℂ) = 1 := mul_right_cancel₀ hz0 (heq.trans (one_mul z).symm)
        exact (mem_Iio.mp hq).ne (ofReal_inj.mp hq1)
    refine (hfd.tendsto_slope.comp harg).congr fun q ↦ ?_
    rw [Function.comp_apply, slope_def_field, QCalculus.qDeriv_of_ne_zero hz0,
      show (1 - (q : ℂ)) * z = -(q * z - z) by ring,
      show f z - f ((q : ℂ) * z) = -(f ((q : ℂ) * z) - f z) by ring, neg_div_neg_eq]

/-- Classical left-hand limit $\lim_{q \to 1^-} D_q f(z) = f'(z)$ for `zetaDeriv` on
`Metric.ball (0 : ℂ) 1`. -/
theorem tendsto_zetaDeriv_nhdsWithin_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Tendsto (fun q : ℝ ↦ zetaDeriv (q : ℂ) f z) (𝓝[<] (1 : ℝ)) (𝓝 (deriv f z)) := by
  refine (tendsto_qDeriv_nhdsWithin_one hf hz).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg hq.1.le]
    exact hq.2.le
  have hq_ne : (q : ℂ) ≠ 1 := fun h ↦ hq.2.ne (ofReal_inj.mp h)
  exact (zetaDeriv_eq_qDeriv hq_norm hq_ne hf hz).symm

end ZetaDeriv

/-! ### 3. Classes $S_\zeta^*(\alpha)$, $S_q^*$, and $PS_q^*$ -/

section StarlikeClasses

/-- Normalized $\zeta$-logarithmic derivative
$\frac{D_\zeta f(z)}{\mathrm{dslope}(f, 0)(z)}$, extending $\frac{z D_\zeta f(z)}{f(z)}$
holomorphically to $z = 0$. -/
noncomputable def zetaLogDerivNormalized (ζ : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  zetaDeriv ζ f z / dslope f 0 z

/-- Pointwise unfolding of `zetaLogDerivNormalized`. -/
theorem zetaLogDerivNormalized_def (ζ : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    zetaLogDerivNormalized ζ f z = zetaDeriv ζ f z / dslope f 0 z := by
  rw [zetaLogDerivNormalized]

/-- For `‖ζ‖ ≤ 1` and `IsNormalizedAnalytic f`, `zetaLogDerivNormalized ζ f 0 = 1`. -/
theorem zetaLogDerivNormalized_zero {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    zetaLogDerivNormalized ζ f 0 = 1 := by
  rw [zetaLogDerivNormalized_def, zetaDeriv_zero hζ hf.differentiableOn, hf.deriv_zero,
    hf.dslope_zero, div_one]

/-- Away from `0`, `zetaLogDerivNormalized ζ f z = z * zetaDeriv ζ f z / f z` whenever `f 0 = 0`.
-/
theorem zetaLogDerivNormalized_eq_mul_zetaDeriv_div (ζ : ℂ) {f : ℂ → ℂ} (hf0 : f 0 = 0)
    {z : ℂ} (hz : z ≠ 0) :
    zetaLogDerivNormalized ζ f z = z * zetaDeriv ζ f z / f z := by
  rw [zetaLogDerivNormalized_def, dslope_of_ne _ hz, slope_def_field, hf0, sub_zero, sub_zero,
    div_div_eq_mul_div, mul_comm]

/-- Away from `0` on `Metric.ball (0 : ℂ) 1`, when `‖ζ‖ ≤ 1` and `ζ ≠ 1`,
`zetaLogDerivNormalized ζ f z = z * QCalculus.qDeriv ζ f z / f z` for holomorphic `f` with
`f 0 = 0`. -/
theorem zetaLogDerivNormalized_eq_mul_qDeriv_div {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (hζ1 : ζ ≠ 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    zetaLogDerivNormalized ζ f z = z * QCalculus.qDeriv ζ f z / f z := by
  rw [zetaLogDerivNormalized_eq_mul_zetaDeriv_div ζ hf0 hz0, zetaDeriv_eq_qDeriv hζ hζ1 hf hz]

/-- At `ζ = 1`, `zetaLogDerivNormalized 1 f` agrees with `Complex.logDerivNormalized f` wherever
`IsNormalizedAnalytic f` and `dslope f 0 z ≠ 0` on `Metric.ball (0 : ℂ) 1`. -/
theorem zetaLogDerivNormalized_one_eq_logDerivNormalized {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hd : dslope f 0 z ≠ 0) :
    zetaLogDerivNormalized 1 f z = logDerivNormalized f z := by
  rw [zetaLogDerivNormalized_def, zetaDeriv_one_eq_deriv hf.differentiableOn hz,
    hf.logDerivNormalized_eq_deriv_div_dslope hz hd]

/-- `zetaLogDerivNormalized ζ f` is complex differentiable on `Metric.ball (0 : ℂ) 1` when
`‖ζ‖ ≤ 1`, `f` is holomorphic on `Metric.ball (0 : ℂ) 1`, and `dslope f 0` is nonvanishing on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_zetaLogDerivNormalized {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) :
    DifferentiableOn ℂ (zetaLogDerivNormalized ζ f) (Metric.ball 0 1) :=
  (differentiableOn_zetaDeriv hζ hf).div
    ((differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf) hne

/-- The Piejko–Sokół–Trąbka-Więcław class $S_\zeta^*(\alpha)$ of $\zeta$-starlike functions of
order $\alpha$ on `Metric.ball (0 : ℂ) 1`. -/
def IsZetaStarlikeOfOrder (ζ : ℂ) (α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (zetaLogDerivNormalized ζ f z).re

/-- Explicit unfolding of `IsZetaStarlikeOfOrder`. -/
theorem isZetaStarlikeOfOrder_def {ζ : ℂ} {α : ℝ} {f : ℂ → ℂ} :
    IsZetaStarlikeOfOrder ζ α f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (zetaLogDerivNormalized ζ f z).re := by
  rw [IsZetaStarlikeOfOrder]

/-- Simp characterization of `IsZetaStarlikeOfOrder`. -/
@[simp, grind =]
theorem isZetaStarlikeOfOrder_iff {ζ : ℂ} {α : ℝ} {f : ℂ → ℂ} :
    IsZetaStarlikeOfOrder ζ α f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (zetaLogDerivNormalized ζ f z).re := by
  rw [IsZetaStarlikeOfOrder]

/-- Every function in `IsZetaStarlikeOfOrder ζ α` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsZetaStarlikeOfOrder.isNormalizedAnalytic {ζ : ℂ} {α : ℝ} {f : ℂ → ℂ}
    (hf : IsZetaStarlikeOfOrder ζ α f) : IsNormalizedAnalytic f := hf.1

/-- Every function in `IsZetaStarlikeOfOrder ζ α` has nonvanishing `dslope f 0` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsZetaStarlikeOfOrder.dslope_ne_zero {ζ : ℂ} {α : ℝ} {f : ℂ → ℂ}
    (hf : IsZetaStarlikeOfOrder ζ α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f 0 z ≠ 0 := hf.2.1 z hz

/-- Pointwise real-part bound `α < (zetaLogDerivNormalized ζ f z).re` on `Metric.ball (0 : ℂ) 1`
for `f ∈ IsZetaStarlikeOfOrder ζ α`. -/
theorem IsZetaStarlikeOfOrder.re_zetaLogDerivNormalized_gt {ζ : ℂ} {α : ℝ} {f : ℂ → ℂ}
    (hf : IsZetaStarlikeOfOrder ζ α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    α < (zetaLogDerivNormalized ζ f z).re := hf.2.2 z hz

/-- Every function in `IsZetaStarlikeOfOrder ζ α` is nonvanishing on
`Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem IsZetaStarlikeOfOrder.ne_zero_of_ne_zero {ζ : ℂ} {α : ℝ} {f : ℂ → ℂ}
    (hf : IsZetaStarlikeOfOrder ζ α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    f z ≠ 0 := by
  rw [hf.isNormalizedAnalytic.eq_mul_dslope z]
  exact mul_ne_zero hz0 (hf.dslope_ne_zero hz)

/-- For `‖ζ‖ ≤ 1`, membership in `IsZetaStarlikeOfOrder ζ α` forces `α < 1` via evaluation at `0`.
-/
theorem IsZetaStarlikeOfOrder.lt_one {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {α : ℝ} {f : ℂ → ℂ}
    (hf : IsZetaStarlikeOfOrder ζ α f) : α < 1 := by
  simpa [zetaLogDerivNormalized_zero hζ hf.isNormalizedAnalytic] using
    hf.re_zetaLogDerivNormalized_gt (mem_ball_self one_pos)

private lemma eqOn_dslope_ball {f₁ f₂ : ℂ → ℂ} (heq : EqOn f₁ f₂ (Metric.ball 0 1)) :
    EqOn (dslope f₁ 0) (dslope f₂ 0) (Metric.ball 0 1) := fun z hz ↦ by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, dslope_same, (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq]
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, heq hz, heq h0]

private lemma zetaDeriv_congr_nhds (ζ : ℂ) {f₁ f₂ : ℂ → ℂ} (hev : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂) :
    zetaDeriv ζ f₁ = zetaDeriv ζ f₂ := by
  have hhad : hadamardProd f₁ (zetaStarlikeKernel ζ) = hadamardProd f₂ (zetaStarlikeKernel ζ) := by
    ext w
    simp only [hadamardProd_apply, taylorCoeffZero_def f₁, taylorCoeffZero_def f₂,
      hev.iteratedDeriv_eq]
  ext z
  rw [zetaDeriv_def, zetaDeriv_def, hhad]

/-- Membership in `IsZetaStarlikeOfOrder ζ α` is preserved by agreement on `Metric.ball (0 : ℂ) 1`.
-/
theorem IsZetaStarlikeOfOrder.congr {ζ : ℂ} {α : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsZetaStarlikeOfOrder ζ α f₁) (heq : EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsZetaStarlikeOfOrder ζ α f₂ := by
  have hd := eqOn_dslope_ball heq
  have hzd := zetaDeriv_congr_nhds ζ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds
    (mem_ball_self one_pos)))
  refine ⟨hf.isNormalizedAnalytic.congr heq, fun z hz ↦ hd hz ▸ hf.dslope_ne_zero hz,
    fun z hz ↦ ?_⟩
  rw [zetaLogDerivNormalized_def, ← hzd, ← hd hz, ← zetaLogDerivNormalized_def]
  exact hf.re_zetaLogDerivNormalized_gt hz

/-- When `0 ≤ α`, the condition `dslope f 0 z ≠ 0` in `IsZetaStarlikeOfOrder` is automatic from
`α < (zetaLogDerivNormalized ζ f z).re`. -/
theorem isZetaStarlikeOfOrder_iff_of_nonneg {ζ : ℂ} {α : ℝ} (hα : 0 ≤ α) {f : ℂ → ℂ} :
    IsZetaStarlikeOfOrder ζ α f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (zetaLogDerivNormalized ζ f z).re := by
  refine ⟨fun hf ↦ ⟨hf.1, hf.2.2⟩, fun ⟨hf, hgt⟩ ↦ ⟨hf, fun z hz hd0 ↦ ?_, hgt⟩⟩
  have hlt := hgt z hz
  rw [zetaLogDerivNormalized_def, hd0, div_zero, zero_re] at hlt
  linarith

/-- Punctured-disc characterization of `IsZetaStarlikeOfOrder` for `‖ζ‖ ≤ 1` and
`α ∈ Set.Ico 0 1`: `f` belongs to $S_\zeta^*(\alpha)$ if and only if `IsNormalizedAnalytic f` and
`α < (z * zetaDeriv ζ f z / f z).re` for every nonzero `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isZetaStarlikeOfOrder_iff_mul_div_re_gt {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} :
    IsZetaStarlikeOfOrder ζ α f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → α < (z * zetaDeriv ζ f z / f z).re := by
  rw [isZetaStarlikeOfOrder_iff_of_nonneg hα.1]
  refine ⟨fun ⟨hf, hgt⟩ ↦ ⟨hf, fun z hz hz0 ↦ ?_⟩, fun ⟨hf, hgt⟩ ↦ ⟨hf, fun z hz ↦ ?_⟩⟩
  · rw [← zetaLogDerivNormalized_eq_mul_zetaDeriv_div ζ hf.map_zero hz0]
    exact hgt z hz
  · by_cases hz0 : z = 0
    · subst hz0
      rw [zetaLogDerivNormalized_zero hζ hf, one_re]
      exact hα.2
    · rw [zetaLogDerivNormalized_eq_mul_zetaDeriv_div ζ hf.map_zero hz0]
      exact hgt z hz hz0

/-- At `ζ = 1`, `IsZetaStarlikeOfOrder 1 α` coincides with the classical starlike class
`Complex.IsStarlikeOfOrder α`. -/
theorem isZetaStarlikeOfOrder_one_iff {α : ℝ} {f : ℂ → ℂ} :
    IsZetaStarlikeOfOrder 1 α f ↔ IsStarlikeOfOrder α f := by
  rw [isZetaStarlikeOfOrder_iff, isStarlikeOfOrder_iff, isNormalizedHolomorphicOn_ball_iff]
  refine and_congr_right fun hf ↦ and_congr_right fun hne ↦ forall₂_congr fun z hz ↦ ?_
  rw [zetaLogDerivNormalized_one_eq_logDerivNormalized hf hz (hne z hz)]

/-- For `‖ζ‖ ≤ 1` and `α < 1`, the identity map belongs to `IsZetaStarlikeOfOrder ζ α`. -/
theorem isZetaStarlikeOfOrder_id {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {α : ℝ} (hα : α < 1) :
    IsZetaStarlikeOfOrder ζ α id := by
  have hd : ∀ z : ℂ, dslope (id : ℂ → ℂ) 0 z = 1 := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; simp [dslope_same]
    · rw [dslope_of_ne _ hz, slope_def_field]; simp [div_self hz]
  have hid_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (if n = 1 then (1 : ℂ) else 0) * w ^ n) (id w) := fun w _ ↦
    (hasSum_ite_eq (1 : ℕ) w).congr_fun fun n ↦ by split_ifs with h <;> simp [h]
  have hzd : ∀ z ∈ Metric.ball (0 : ℂ) 1, zetaDeriv ζ id z = 1 := fun z hz ↦ by
    refine (hasSum_zetaDeriv hζ differentiableOn_id hz).unique ?_
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n ↦ ?_
    rw [taylorCoeffZero_eq_of_hasSum_on_ball hid_sum (n + 1)]
    cases n <;> simp
  refine ⟨isNormalizedAnalytic_id, fun z _ ↦ by rw [hd z]; exact one_ne_zero, fun z hz ↦ ?_⟩
  rw [zetaLogDerivNormalized_def, hzd z hz, hd z, div_one, one_re]
  exact hα

/-- The $q$-starlike class $S_q^* = S_q^*(0)$ on `Metric.ball (0 : ℂ) 1`. -/
def IsQStarlike (q : ℝ) (f : ℂ → ℂ) : Prop :=
  IsZetaStarlikeOfOrder (q : ℂ) 0 f

/-- Explicit unfolding of `IsQStarlike`. -/
theorem isQStarlike_def {q : ℝ} {f : ℂ → ℂ} :
    IsQStarlike q f ↔ IsZetaStarlikeOfOrder (q : ℂ) 0 f := by
  rw [IsQStarlike]

/-- Simp characterization of `IsQStarlike`. -/
@[simp, grind =]
theorem isQStarlike_iff {q : ℝ} {f : ℂ → ℂ} :
    IsQStarlike q f ↔ IsZetaStarlikeOfOrder (q : ℂ) 0 f := by
  rw [IsQStarlike]

/-- Every `q`-starlike function belongs to `IsZetaStarlikeOfOrder (q : ℂ) 0`. -/
theorem IsQStarlike.isZetaStarlikeOfOrder {q : ℝ} {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    IsZetaStarlikeOfOrder (q : ℂ) 0 f := isQStarlike_iff.mp hf

/-- Every `q`-starlike function belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsQStarlike.isNormalizedAnalytic {q : ℝ} {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    IsNormalizedAnalytic f := hf.isZetaStarlikeOfOrder.isNormalizedAnalytic

/-- Every `q`-starlike function has nonvanishing `dslope f 0` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsQStarlike.dslope_ne_zero {q : ℝ} {f : ℂ → ℂ} (hf : IsQStarlike q f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 :=
  hf.isZetaStarlikeOfOrder.dslope_ne_zero hz

/-- For `q ∈ Set.Ioo 0 1`, `IsQStarlike q f` holds if and only if `IsNormalizedAnalytic f` and
`0 < (z * QCalculus.qDeriv (q : ℂ) f z / f z).re` for every nonzero `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isQStarlike_iff_re_qDeriv_pos {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ} :
    IsQStarlike q f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
          0 < (z * QCalculus.qDeriv (q : ℂ) f z / f z).re := by
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg hq.1.le]
    exact hq.2.le
  have hq_ne : (q : ℂ) ≠ 1 := fun h ↦ hq.2.ne (ofReal_inj.mp h)
  rw [isQStarlike_iff,
    isZetaStarlikeOfOrder_iff_mul_div_re_gt hq_norm ⟨le_rfl, zero_lt_one⟩]
  refine and_congr_right fun hf ↦ forall₂_congr fun z hz ↦ forall_congr' fun _ ↦ ?_
  rw [zetaDeriv_eq_qDeriv hq_norm hq_ne hf.differentiableOn hz]

/-- The Ismail–Merkes–Styer generalized $q$-starlike class $PS_q^*$ on `Metric.ball (0 : ℂ) 1`,
characterized by $\left|\frac{z D_q f(z)}{f(z)} - \frac{1}{1 - q}\right| \le \frac{1}{1 - q}$. -/
def IsGeneralizedQStarlike (q : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖zetaLogDerivNormalized (q : ℂ) f z - ((1 / (1 - q) : ℝ) : ℂ)‖ ≤ 1 / (1 - q)

/-- Explicit unfolding of `IsGeneralizedQStarlike`. -/
theorem isGeneralizedQStarlike_def {q : ℝ} {f : ℂ → ℂ} :
    IsGeneralizedQStarlike q f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ‖zetaLogDerivNormalized (q : ℂ) f z - ((1 / (1 - q) : ℝ) : ℂ)‖ ≤ 1 / (1 - q) := by
  rw [IsGeneralizedQStarlike]

/-- Simp characterization of `IsGeneralizedQStarlike`. -/
@[simp, grind =]
theorem isGeneralizedQStarlike_iff {q : ℝ} {f : ℂ → ℂ} :
    IsGeneralizedQStarlike q f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ‖zetaLogDerivNormalized (q : ℂ) f z - ((1 / (1 - q) : ℝ) : ℂ)‖ ≤ 1 / (1 - q) := by
  rw [IsGeneralizedQStarlike]

/-- Punctured-disc Jackson $q$-derivative characterization of `IsGeneralizedQStarlike` for
`q ∈ Set.Ioo 0 1`: `f` belongs to $PS_q^*$ if and only if `IsNormalizedAnalytic f`, `f` is
nonvanishing on `Metric.ball (0 : ℂ) 1 \ {0}`, and
`‖z * QCalculus.qDeriv (q : ℂ) f z / f z - 1 / (1 - q)‖ ≤ 1 / (1 - q)` for every nonzero
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isGeneralizedQStarlike_iff_norm_sub_le {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ} :
    IsGeneralizedQStarlike q f ↔
      IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
          ‖z * QCalculus.qDeriv (q : ℂ) f z / f z - ((1 / (1 - q) : ℝ) : ℂ)‖ ≤
            1 / (1 - q) := by
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg hq.1.le]
    exact hq.2.le
  have hq_ne : (q : ℂ) ≠ 1 := fun h ↦ hq.2.ne (ofReal_inj.mp h)
  rw [isGeneralizedQStarlike_iff]
  refine ⟨fun ⟨hf, hd, hbd⟩ ↦ ⟨hf, fun z hz hz0 ↦ ?_, fun z hz hz0 ↦ ?_⟩,
    fun ⟨hf, hne, hbd⟩ ↦ ⟨hf, fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩
  · rw [hf.eq_mul_dslope z]
    exact mul_ne_zero hz0 (hd z hz)
  · rw [← zetaLogDerivNormalized_eq_mul_qDeriv_div hq_norm hq_ne hf.differentiableOn hf.map_zero
      hz hz0]
    exact hbd z hz
  · by_cases hz0 : z = 0
    · subst hz0
      rw [hf.dslope_zero]
      exact one_ne_zero
    · intro hd0
      apply hne z hz hz0
      rw [hf.eq_mul_dslope z, hd0, mul_zero]
  · by_cases hz0 : z = 0
    · subst hz0
      rw [zetaLogDerivNormalized_zero hq_norm hf]
      have h1q : 0 < 1 - q := sub_pos.mpr hq.2
      have hsub_eq : (1 : ℂ) - ((1 / (1 - q) : ℝ) : ℂ) = ((-q / (1 - q) : ℝ) : ℂ) := by
        rw [← ofReal_one, ← ofReal_sub]
        congr 1
        field_simp [h1q.ne']
        ring
      rw [hsub_eq, norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hq.1, abs_of_pos h1q]
      exact div_le_div_of_nonneg_right hq.2.le h1q.le
    · rw [zetaLogDerivNormalized_eq_mul_qDeriv_div hq_norm hq_ne hf.differentiableOn hf.map_zero
        hz hz0]
      exact hbd z hz hz0

/-- **Inclusion $PS_q^* \subseteq S_q^*$.** For `q ∈ Set.Ioo 0 1`, every generalized $q$-starlike
function in `IsGeneralizedQStarlike q` belongs to `IsQStarlike q`. -/
theorem IsGeneralizedQStarlike.isQStarlike {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsGeneralizedQStarlike q f) : IsQStarlike q f := by
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg hq.1.le]
    exact hq.2.le
  have hcar : IsNormalizedCaratheodory (zetaLogDerivNormalized (q : ℂ) f) := by
    rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
    refine ⟨⟨differentiableOn_zetaLogDerivNormalized hq_norm hf.1.differentiableOn hf.2.1,
      fun z hz ↦ ?_⟩, zetaLogDerivNormalized_zero hq_norm hf.1⟩
    set R : ℝ := 1 / (1 - q)
    have hbd : ‖(R : ℂ) - zetaLogDerivNormalized (q : ℂ) f z‖ ≤ R := by
      rw [norm_sub_rev]
      exact hf.2.2 z hz
    have hre : R - (zetaLogDerivNormalized (q : ℂ) f z).re ≤
        ‖(R : ℂ) - zetaLogDerivNormalized (q : ℂ) f z‖ := by
      simpa only [sub_re, ofReal_re] using re_le_norm ((R : ℂ) - zetaLogDerivNormalized (q : ℂ) f z)
    linarith
  exact ⟨hf.1, hf.2.1, fun _ hz ↦ hcar.re_pos hz⟩

/-- For `q ∈ Set.Ioo 0 1`, the identity map belongs to `IsGeneralizedQStarlike q`. -/
theorem isGeneralizedQStarlike_id {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsGeneralizedQStarlike q id := by
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg hq.1.le]
    exact hq.2.le
  have hid := isZetaStarlikeOfOrder_id hq_norm zero_lt_one
  refine ⟨hid.1, hid.2.1, fun z hz ↦ ?_⟩
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hlog : zetaLogDerivNormalized (q : ℂ) id z = 1 := by
    by_cases hz0 : z = 0
    · subst hz0; exact zetaLogDerivNormalized_zero hq_norm isNormalizedAnalytic_id
    · have hq1 : (q : ℂ) ≠ 1 := fun h ↦ hq.2.ne (ofReal_inj.mp h)
      rw [zetaLogDerivNormalized_eq_mul_qDeriv_div hq_norm hq1 differentiableOn_id rfl hz hz0,
        QCalculus.qDeriv_id hq1, mul_one, id_eq, div_self hz0]
  have hsub_eq : (1 : ℂ) - ((1 / (1 - q) : ℝ) : ℂ) = ((-q / (1 - q) : ℝ) : ℂ) := by
    rw [← ofReal_one, ← ofReal_sub]
    congr 1
    field_simp [h1q.ne']
    ring
  rw [hlog, hsub_eq, norm_real, Real.norm_eq_abs,
    abs_div, abs_neg, abs_of_pos hq.1, abs_of_pos h1q]
  exact div_le_div_of_nonneg_right hq.2.le h1q.le

/-- Rotational and radial scaling invariance of `IsZetaStarlikeOfOrder`: if `‖ζ‖ ≤ 1`,
`u ≠ 0`, `‖u‖ ≤ 1`, and `IsZetaStarlikeOfOrder ζ α f`, then `z ↦ f (u * z) / u` also belongs to
`IsZetaStarlikeOfOrder ζ α`. -/
theorem IsZetaStarlikeOfOrder.comp_mul_div {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {α : ℝ} {f : ℂ → ℂ}
    (hf : IsZetaStarlikeOfOrder ζ α f) {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ ≤ 1) :
    IsZetaStarlikeOfOrder ζ α (fun z ↦ f (u * z) / u) := by
  let g : ℂ → ℂ := fun z ↦ f (u * z) / u
  have hmaps : MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hu1).trans_lt (mem_ball_zero_iff.mp hz)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (hf.1.differentiableOn.comp ((differentiableOn_const u).mul differentiableOn_id)
      hmaps).div_const u
  have hg0 : g 0 = 0 := by simp [g, hf.1.map_zero]
  have hg_d0 : HasDerivAt g 1 0 := by
    have hfd : HasDerivAt f 1 (u * 0) := by
      simpa [hf.1.deriv_zero] using
        (hf.1.differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hcomp := (hfd.comp 0 ((hasDerivAt_id' (0 : ℂ)).const_mul u)).div_const u
    exact hcomp.congr_deriv (by field_simp [hu0])
  have hg_norm : IsNormalizedAnalytic g :=
    isNormalizedAnalytic_iff.mpr ⟨hg_diff, hg0, hg_d0.deriv⟩
  have hd_eq : ∀ z : ℂ, dslope g 0 z = dslope f 0 (u * z) := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hg_norm.dslope_zero, mul_zero, hf.1.dslope_zero]
    · rw [hg_norm.dslope_eq_div hz0, hf.1.dslope_eq_div (mul_ne_zero hu0 hz0)]
      dsimp only [g]
      rw [div_div, mul_comm u z]
  have hg_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (u⁻¹ * u ^ n * taylorCoeffZero f n) * w ^ n) (g w) := fun w hw ↦ by
    have hm := (hasSum_taylorCoeffZero_mul_pow hf.1.differentiableOn (hmaps hw)).mul_left u⁻¹
    rw [show u⁻¹ * f (u * w) = g w by dsimp only [g]; rw [div_eq_inv_mul]] at hm
    refine hm.congr_fun fun n ↦ ?_
    rw [mul_pow]; ring
  have hzd_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, zetaDeriv ζ g z = zetaDeriv ζ f (u * z) :=
    fun z hz ↦ (hasSum_zetaDeriv hζ hg_diff hz).unique <|
      (hasSum_zetaDeriv hζ hf.1.differentiableOn (hmaps hz)).congr_fun fun n ↦ by
        rw [taylorCoeffZero_eq_of_hasSum_on_ball hg_sum (n + 1), pow_succ',
          inv_mul_cancel_left₀ hu0, mul_pow]
        ring
  refine ⟨hg_norm, fun z hz ↦ by rw [hd_eq z]; exact hf.dslope_ne_zero (hmaps hz), fun z hz ↦ ?_⟩
  rw [zetaLogDerivNormalized_def, hzd_eq z hz, hd_eq z, ← zetaLogDerivNormalized_def]
  exact hf.re_zetaLogDerivNormalized_gt (hmaps hz)

/-- Rotational and radial scaling invariance of `IsQStarlike` for `q ∈ Set.Ioo 0 1`. -/
theorem IsQStarlike.comp_mul_div {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ ≤ 1) :
    IsQStarlike q (fun z ↦ f (u * z) / u) := by
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg hq.1.le]
    exact hq.2.le
  exact IsZetaStarlikeOfOrder.comp_mul_div hq_norm hf hu0 hu1

end StarlikeClasses

end Papers.arxiv_2508_03223
