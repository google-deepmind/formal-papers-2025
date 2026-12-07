module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zepeng Wang and Juan Peypouquet, "Fast convex optimization via inertial systems with
asymptotically vanishing viscosity and Hessian-driven damping", arXiv:2506.21730v2 (2025-07-17),
https://arxiv.org/abs/2506.21730. Original paper copyright (c) 2025 Zepeng Wang and Juan
Peypouquet, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements, definitions, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2506_21730.ProximalAlgorithmsDefs
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Optimization.FirstOrder.StrongSmooth
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Accelerated Proximal-Gradient Convergence Rates under Polyak–Łojasiewicz (§4.2)

Formalization of Section 4.2 (Theorem 4.4, Eq. (4.4), and boundary-stepsize analysis at
`s = 1 / L`) of Zepeng Wang and Juan Peypouquet, *Fast convex optimization via inertial systems with
asymptotically vanishing viscosity and Hessian-driven damping* (`arXiv:2506.21730v2`, `2025-07-17`),
verified under standard Lean axioms.

For a real Hilbert space `H`, a convex `L`-smooth function `f : H → ℝ` (`0 < L`), and a proper,
convex, lower semicontinuous extended-real regularizer `g : H → EReal` such that `F = f + g`
satisfies the subdifferential Polyak–Łojasiewicz inequality `IsSubdiffPolyakLojasiewicz μ FStar`,
this module establishes:

* The turning-point index `apmPLTurnIndex α μ L s` and its characterization via `IsGreatest` as the
  largest integer root bound of `μ s (1 - s L) (K - 1)^2 - 2 α (K - 1) - α^2 ≤ 0` for
  `0 < s < 1 / L`;
* Two-regime convergence bounds (`apm_suboptimality_le_of_isSubdiffPL` and
  `apm_suboptimality_succ_le_of_isSubdiffPL`) combining initial linear decay for `k ≤ K` with
  `O(1 / k ^ (2 * α))` polynomial decay for `k > K`;
* Asymptotic `o(1 / k ^ (2 * α))` suboptimality decay (`apm_suboptimality_isLittleO_of_isSubdiffPL`)
  via discrete energy summability;
* A boundary-stepsize counterexample (`erratum_apmPL_no_largest_int_at_inv_L`) showing that at
  `s = 1 / L` no largest integer `K` satisfies the quadratic turning-point inequality.

## Main declarations

* `Papers.arxiv_2506_21730.apmPLTurnIndex`, `Papers.arxiv_2506_21730.apmPLTurnIndex_def`,
  `Papers.arxiv_2506_21730.one_le_apmPLTurnIndex`,
  `Papers.arxiv_2506_21730.isGreatest_apmPLTurnIndex`: turning-point index separating the initial
  linear regime and asymptotic polynomial regime, together with its maximal-integer property.
* `Papers.arxiv_2506_21730.apm_suboptimality_le_of_isSubdiffPL`,
  `Papers.arxiv_2506_21730.apm_suboptimality_succ_le_of_isSubdiffPL`: two-regime suboptimality
  bounds for `y_k` and `y_{k + 1}` when `0 < s < 1 / L`.
* `Papers.arxiv_2506_21730.apm_suboptimality_isLittleO_of_isSubdiffPL`: asymptotic
  `o(1 / k ^ (2 * α))` suboptimality rate (Eq. (4.4)).
* `Papers.arxiv_2506_21730.erratum_apmPL_no_largest_int_at_inv_L`: counterexample showing that the
  turning-point characterization fails at the boundary stepsize `s = 1 / L`.

## Source correspondence

Read against `main.tex` (`arXiv:2506.21730v2`, `2025-07-17`,
Section 4.2, lines 735–774):

* Turning index `K` and two-regime / `o(1 / k ^ (2 * α))` convergence (Theorem 4.4,
  Eq. (4.4), lines 738–774): `Papers.arxiv_2506_21730.apmPLTurnIndex`,
  `Papers.arxiv_2506_21730.isGreatest_apmPLTurnIndex`,
  `Papers.arxiv_2506_21730.apm_suboptimality_le_of_isSubdiffPL`,
  `Papers.arxiv_2506_21730.apm_suboptimality_succ_le_of_isSubdiffPL`,
  `Papers.arxiv_2506_21730.apm_suboptimality_isLittleO_of_isSubdiffPL`.
* Boundary stepsize `s = 1 / L` (lines 740, 749, 769–773):
  `Papers.arxiv_2506_21730.erratum_apmPL_no_largest_int_at_inv_L`.

## Formalization notes

* **Boundary stepsize `s = 1 / L` in Theorem 4.4 (`main.tex:740,749,769-773`):**
  Line 740 states Theorem 4.4 for `0 < s ≤ 1 / L`, while line 749 defines `K` as the largest
  integer satisfying `μ s (1 - s L) (K - 1)^2 - 2 α (K - 1) - α^2 ≤ 0` and lines 769–773 divide by
  `μ s (1 - s L)`. At `s = 1 / L`, the quadratic term vanishes and `-2 α (K - 1) - α^2 ≤ 0` holds
  for every `K ≥ 1`, so no largest integer `K` exists. The theorems require `0 < s < 1 / L`, and
  `Papers.arxiv_2506_21730.erratum_apmPL_no_largest_int_at_inv_L` witnesses the failure at
  `s = 1 / L`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21730

open Filter Set Topology
open scoped Asymptotics NNReal RealInnerProductSpace

/-! ### Two-regime and `o(1 / k ^ (2 * α))` convergence under Polyak–Łojasiewicz and boundary
counterexample -/

section PolyakLojasiewiczRates

/-- Turning-point index
`K = 1 + ⌊α (1 + √(1 + μ s (1 - s L))) / (μ s (1 - s L))⌋₊` separating the initial linear phase
and asymptotic polynomial phase of `(APM)` under the subdifferential Polyak–Łojasiewicz
condition. -/
def apmPLTurnIndex (α μ L : ℝ) (s : ℝ≥0) : ℕ :=
  1 + Nat.floor (α * (1 + Real.sqrt (1 + μ * (s : ℝ) * (1 - (s : ℝ) * L))) /
    (μ * (s : ℝ) * (1 - (s : ℝ) * L)))

/-- Defining formula for `Papers.arxiv_2506_21730.apmPLTurnIndex`. -/
theorem apmPLTurnIndex_def (α μ L : ℝ) (s : ℝ≥0) :
    apmPLTurnIndex α μ L s =
      1 + Nat.floor (α * (1 + Real.sqrt (1 + μ * (s : ℝ) * (1 - (s : ℝ) * L))) /
        (μ * (s : ℝ) * (1 - (s : ℝ) * L))) := by
  unfold apmPLTurnIndex
  rfl

@[simp, grind =]
theorem apmPLTurnIndex_zero_alpha (μ L : ℝ) (s : ℝ≥0) :
    apmPLTurnIndex 0 μ L s = 1 := by simp [apmPLTurnIndex_def]

@[simp, grind =]
theorem apmPLTurnIndex_zero_mu (α L : ℝ) (s : ℝ≥0) :
    apmPLTurnIndex α 0 L s = 1 := by simp [apmPLTurnIndex_def]

@[simp, grind =]
theorem apmPLTurnIndex_zero_step (α μ L : ℝ) : apmPLTurnIndex α μ L 0 = 1 := by
  simp [apmPLTurnIndex_def]

/-- The turning-point index `apmPLTurnIndex α μ L s` is always at least `1`. -/
theorem one_le_apmPLTurnIndex (α μ L : ℝ) (s : ℝ≥0) : 1 ≤ apmPLTurnIndex α μ L s :=
  Nat.le_add_right 1 _

private lemma pl_quad_nonpos_of_nonneg_le {α c t : ℝ} (hα : 0 < α) (hc : 0 < c) (ht0 : 0 ≤ t)
    (htr : t ≤ α * (1 + Real.sqrt (1 + c)) / c) :
    c * t ^ 2 - 2 * α * t - α ^ 2 ≤ 0 := by
  have hcr : c * (α * (1 + Real.sqrt (1 + c)) / c) = α * (1 + Real.sqrt (1 + c)) :=
    mul_div_cancel₀ _ hc.ne'
  have hct_le : c * t - α ≤ α * Real.sqrt (1 + c) := by
    linarith [mul_le_mul_of_nonneg_left htr hc.le]
  have hct_ge : -(α * Real.sqrt (1 + c)) ≤ c * t - α := by
    have h1 : 1 ≤ Real.sqrt (1 + c) := Real.one_le_sqrt.2 (by linarith)
    nlinarith [mul_nonneg hc.le ht0]
  have hsq : (c * t - α) ^ 2 ≤ α ^ 2 * (1 + c) := by
    have hrt : (α * Real.sqrt (1 + c)) ^ 2 = α ^ 2 * (1 + c) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  exact nonpos_of_mul_nonpos_right (by nlinarith) hc

/-- When `0 < α`, `0 < μ`, `0 < L`, `0 < s`, and `s < 1 / L`, `(apmPLTurnIndex α μ L s : ℤ)` is the
largest integer `K` satisfying `μ s (1 - s L) (K - 1)^2 - 2 α (K - 1) - α^2 ≤ 0`. -/
theorem isGreatest_apmPLTurnIndex {α μ L : ℝ} {s : ℝ≥0} (hα : 0 < α) (hμ : 0 < μ) (hL : 0 < L)
    (hs : 0 < (s : ℝ)) (hsL : (s : ℝ) < 1 / L) :
    IsGreatest {K : ℤ |
      μ * (s : ℝ) * (1 - (s : ℝ) * L) * ((K : ℝ) - 1) ^ 2 -
        2 * α * ((K : ℝ) - 1) - α ^ 2 ≤ 0} (apmPLTurnIndex α μ L s : ℤ) := by
  have hsL_mul : (s : ℝ) * L < 1 := (lt_div_iff₀ hL).1 hsL
  set c := μ * (s : ℝ) * (1 - (s : ℝ) * L)
  have hc : 0 < c := mul_pos (mul_pos hμ hs) (sub_pos.2 hsL_mul)
  set r := α * (1 + Real.sqrt (1 + c)) / c
  refine ⟨?_, fun K hK ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, apmPLTurnIndex_def, Nat.cast_add, Nat.cast_one, Int.cast_add,
      Int.cast_one, Int.cast_natCast, add_sub_cancel_left]
    exact pl_quad_nonpos_of_nonneg_le hα hc (Nat.cast_nonneg _) (Nat.floor_le (by positivity))
  · simp only [Set.mem_ofPred_eq] at hK
    set t := (K : ℝ) - 1
    have hcq : (c * t - α) ^ 2 ≤ (α * Real.sqrt (1 + c)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le hK]
    have hct_le : c * t - α ≤ α * Real.sqrt (1 + c) := by
      by_contra hgt; push Not at hgt
      have hpos : 0 < α * Real.sqrt (1 + c) := by positivity
      nlinarith
    have hcr : c * r = α * (1 + Real.sqrt (1 + c)) := mul_div_cancel₀ _ hc.ne'
    have htr : t ≤ r := le_of_mul_le_mul_left (by linarith) hc
    by_contra hlt; push Not at hlt
    have hK_ge : (apmPLTurnIndex α μ L s : ℤ) + 1 ≤ K := Int.add_one_le_iff.2 hlt
    have h1 : (((apmPLTurnIndex α μ L s : ℤ) + 1 : ℤ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one, apmPLTurnIndex_def, Nat.cast_add,
      Nat.cast_one] at h1
    linarith [Nat.lt_floor_add_one r]

private lemma rpow_two_mul_le_mul_one_add_div_sq {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    (t + 1 + α) ^ (2 * α) ≤ (t + α) ^ (2 * α) * (1 + α / t) ^ 2 := by
  have htα : 0 < t + α := add_pos ht hα
  have ht_ne : t ≠ 0 := ht.ne'
  have htα_ne : t + α ≠ 0 := htα.ne'
  have h1 : (t + 1 + α) / (t + α) ≤ Real.exp (1 / (t + α)) := by
    rw [show (t + 1 + α) / (t + α) = 1 / (t + α) + 1 by field_simp; ring]
    exact Real.add_one_le_exp (1 / (t + α))
  have h1_pow : ((t + 1 + α) / (t + α)) ^ α ≤ Real.exp (α / (t + α)) := by
    have hrp := Real.rpow_le_rpow (by positivity) h1 hα.le
    rwa [← Real.exp_mul, one_div_mul_eq_div] at hrp
  have h2 : Real.exp (α / (t + α)) ≤ 1 + α / t := by
    have hexp := Real.add_one_le_exp (-(α / (t + α)))
    rw [show -(α / (t + α)) + 1 = t / (t + α) by field_simp; ring, Real.exp_neg] at hexp
    have hmul1 := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (α / (t + α))).le
    rw [mul_inv_cancel₀ (Real.exp_pos (α / (t + α))).ne'] at hmul1
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 (by positivity : 0 ≤ (t + α) / t)
    rwa [mul_assoc, div_mul_div_cancel₀ htα_ne, div_self ht_ne, mul_one, one_mul,
      show (t + α) / t = 1 + α / t by field_simp] at hmul2
  have hsq : ((t + 1 + α) / (t + α)) ^ (2 * α) ≤ (1 + α / t) ^ 2 := by
    have hp := pow_le_pow_left₀ (by positivity) (h1_pow.trans h2) 2
    rwa [← Real.rpow_natCast (_ ^ α) 2, ← Real.rpow_mul (by positivity),
      show α * ((2 : ℕ) : ℝ) = 2 * α by push_cast; ring] at hp
  have hprod := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (t + α) ^ (2 * α))
  rwa [← Real.mul_rpow htα.le (by positivity), mul_div_cancel₀ _ htα_ne] at hprod

private lemma real_half_sq_props :
    let f : ℝ → ℝ := fun z ↦ (1 / 2) * z ^ 2
    StrongConvexOn Set.univ 1 f ∧ ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad 1 f (gradient f) ∧ gradient f = id := by
  intro f
  have hf_eq : f = fun z : ℝ ↦ ‖z‖ ^ 2 / 2 := by ext z; rw [Real.norm_eq_abs, sq_abs]; ring
  have hsm_id : TauCeti.HasLipschitzGrad 1 f id := hf_eq ▸ TauCeti.hasLipschitzGrad_half_norm_sq
  have hgrad : gradient f = id := by
    ext z
    rw [(hsm_id.hasFDerivAt z).hasGradientAt.gradient,
      (InnerProductSpace.toDual ℝ ℝ).symm_apply_eq]
    ext; simp
  have hf_sc : StrongConvexOn Set.univ 1 f := by
    rw [strongConvexOn_iff_convex, show (fun z : ℝ ↦ f z - 1 / 2 * ‖z‖ ^ 2) = 0 by
      ext z; simp [f, Real.norm_eq_abs, sq_abs]]
    exact convexOn_const 0 convex_univ
  exact ⟨hf_sc, strongConvexOn_zero.1 (hf_sc.mono zero_le_one), hgrad.symm ▸ hsm_id, hgrad⟩

section HilbertPLRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma apmEnergy_step_of_isSubdiffPL {α μ L FStar : ℝ} {s : ℝ≥0} {f : H → ℝ}
    {g : H → EReal} {x y : ℕ → H} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hPL : IsSubdiffPolyakLojasiewicz μ FStar (TauCeti.erealCompositeObj f g))
    (hα : 0 < α) (hs : 0 < s) (hsL : (s : ℝ) ≤ 1 / L) (hseq : IsAPMSeq α s f g x y)
    (hy1 : g (y 1) ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    apmEnergy s FStar f g x y (k + 1) - apmEnergy s FStar f g x y k ≤
      -(α / (k : ℝ)) * (1 + α / (2 * (k : ℝ))) * ‖x (k + 1) - y (k + 1)‖ ^ 2 -
        μ * (s : ℝ) ^ 2 * (1 - (s : ℝ) * L) *
          (TauCeti.compositeObj f g (y (k + 1)) - FStar) := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hsL_mul : (s : ℝ) * L ≤ 1 := (le_div_iff₀ hL).1 hsL
  have hyk_top : g (y k) ≠ ⊤ := apply_apm_y_ne_top hseq hg_prop hg_conv hg_lsc hs hy1 hk
  have hdesc := compositeObj_sub_smul_gradMapping_le_of_convexOn hf_conv hf_sm hg_prop hg_conv
    hg_lsc hs (x k) hyk_top
  rw [← hseq.y_succ hk] at hdesc
  have hs_desc := mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.2 (by linarith : TauCeti.compositeObj f g (y (k + 1)) ≤
      TauCeti.compositeObj f g (y k) +
        (⟪TauCeti.gradMapping (gradient f) g s (x k), x k - y k⟫ -
          (s : ℝ) * (2 - (s : ℝ) * L) / 2 *
            ‖TauCeti.gradMapping (gradient f) g s (x k)‖ ^ 2))) hs'.le
  have hpl_step := two_mul_compositeObj_sub_le_norm_gradMapping_sq hf_conv hf_sm hL hg_prop
    hg_conv hg_lsc hPL hs hsL (x k)
  rw [← hseq.y_succ hk] at hpl_step
  have hs_pl := mul_le_mul_of_nonneg_left hpl_step
    (mul_nonneg (by positivity : 0 ≤ (s : ℝ) ^ 2 / 2) (sub_nonneg.2 hsL_mul))
  linarith [apmEnergy_succ_sub_eq (FStar := FStar) hα hseq hk]

private lemma apmEnergy_le_two_regime_of_isSubdiffPL {α μ L FStar : ℝ} {s : ℝ≥0} {f : H → ℝ}
    {g : H → EReal} {x y : ℕ → H} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hPL : IsSubdiffPolyakLojasiewicz μ FStar (TauCeti.erealCompositeObj f g))
    (hα : 0 < α) (hs : 0 < s) (hsL : (s : ℝ) < 1 / L) (hseq : IsAPMSeq α s f g x y)
    (hxy1 : x 1 = y 1) (hy1 : g (y 1) ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    apmEnergy s FStar f g x y k ≤
      (s : ℝ) *
        (if k ≤ apmPLTurnIndex α μ L s then
          (TauCeti.compositeObj f g (y 1) - FStar) /
            (1 + μ * (s : ℝ) * (1 - (s : ℝ) * L)) ^ (k - 1)
        else
          (TauCeti.compositeObj f g (y 1) - FStar) /
            (1 + μ * (s : ℝ) * (1 - (s : ℝ) * L)) ^ (apmPLTurnIndex α μ L s - 1) *
            (((apmPLTurnIndex α μ L s : ℝ) + α) / ((k : ℝ) + α)) ^ (2 * α)) := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hsL_mul : (s : ℝ) * L < 1 := (lt_div_iff₀ hL).1 hsL
  set c := μ * (s : ℝ) * (1 - (s : ℝ) * L)
  have hc : 0 < c := mul_pos (mul_pos hPL.pos hs') (sub_pos.2 hsL_mul)
  have h1c : 0 < 1 + c := by linarith
  set K := apmPLTurnIndex α μ L s
  have hK1 : 1 ≤ K := one_le_apmPLTurnIndex α μ L s
  have hgreat := isGreatest_apmPLTurnIndex hα hPL.pos hL hs' hsL
  have hE1 : apmEnergy s FStar f g x y 1 = (s : ℝ) * (TauCeti.compositeObj f g (y 1) - FStar) :=
    apmEnergy_of_eq s FStar f g hxy1
  have hlin_phase : ∀ m : ℕ, 1 ≤ m → m ≤ K →
      apmEnergy s FStar f g x y m ≤ apmEnergy s FStar f g x y 1 / (1 + c) ^ (m - 1) := by
    intro m hm1 hmK
    induction m, hm1 using Nat.le_induction with
    | base => simp
    | succ j hj1 ih =>
      have hj_pos : (0 : ℝ) < j :=
        Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hj1))
      have hstep := apmEnergy_step_of_isSubdiffPL hf_conv hf_sm hL hg_prop hg_conv hg_lsc hPL
        hα hs hsL.le hseq hy1 hj1
      have hj_fl : j ≤ Nat.floor (α * (1 + Real.sqrt (1 + c)) / c) := by
        have hmK' : j + 1 ≤ 1 + Nat.floor (α * (1 + Real.sqrt (1 + c)) / c) := hmK
        omega
      have hquad_j := pl_quad_nonpos_of_nonneg_le hα hc hj_pos.le
        ((Nat.cast_le.2 hj_fl).trans (Nat.floor_le (by positivity)))
      have hc_le_a : c / 2 ≤ (α / (j : ℝ)) * (1 + α / (2 * (j : ℝ))) := by
        have hj_ne : (j : ℝ) ≠ 0 := hj_pos.ne'
        rw [show (α / (j : ℝ)) * (1 + α / (2 * (j : ℝ))) =
          (2 * α * (j : ℝ) + α ^ 2) / (2 * (j : ℝ) ^ 2) by field_simp]
        rw [le_div_iff₀ (by positivity)]; linarith
      have hEj1 : (1 + c) * apmEnergy s FStar f g x y (j + 1) ≤ apmEnergy s FStar f g x y j := by
        rw [apmEnergy_def s FStar f g x y (j + 1)] at hstep ⊢
        have hkn := mul_le_mul_of_nonneg_right hc_le_a (sq_nonneg ‖x (j + 1) - y (j + 1)‖)
        have hdist : (1 + c) * (1 / 2 * ‖x (j + 1) - y (j + 1)‖ ^ 2 +
            (s : ℝ) * (TauCeti.compositeObj f g (y (j + 1)) - FStar)) =
            1 / 2 * ‖x (j + 1) - y (j + 1)‖ ^ 2 +
              (s : ℝ) * (TauCeti.compositeObj f g (y (j + 1)) - FStar) +
              (c / 2) * ‖x (j + 1) - y (j + 1)‖ ^ 2 +
              μ * (s : ℝ) ^ 2 * (1 - (s : ℝ) * L) *
                (TauCeti.compositeObj f g (y (j + 1)) - FStar) := by dsimp only [c]; ring
        linarith
      exact ((le_div_iff₀ h1c).2 (by linarith)).trans <|
        (div_le_div_of_nonneg_right (ih (Nat.le_of_succ_le hmK)) h1c.le).trans_eq <| by
          rw [div_div, ← pow_succ, show j - 1 + 1 = j by omega]; rfl
  by_cases hkK : k ≤ K
  · simp only [hkK, ↓reduceIte, ← mul_div_assoc, ← hE1]
    exact hlin_phase k hk hkK
  · simp only [hkK, ↓reduceIte]
    have hKk : K ≤ k := Nat.le_of_not_ge hkK
    have hpoly : ∀ m : ℕ, K ≤ m →
        ((m : ℝ) + α) ^ (2 * α) * apmEnergy s FStar f g x y m ≤
          ((K : ℝ) + α) ^ (2 * α) * apmEnergy s FStar f g x y K := by
      intro m hmK
      induction m, hmK using Nat.le_induction with
      | base => exact le_rfl
      | succ j hjK ih =>
        have hj1 : 1 ≤ j := hK1.trans hjK
        have hj_pos : (0 : ℝ) < j :=
          Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hj1))
        have hstep := apmEnergy_step_of_isSubdiffPL hf_conv hf_sm hL hg_prop hg_conv hg_lsc hPL
          hα hs hsL.le hseq hy1 hj1
        have hnot_mem : ((j + 1 : ℕ) : ℤ) ∉ {K' : ℤ |
            c * ((K' : ℝ) - 1) ^ 2 - 2 * α * ((K' : ℝ) - 1) - α ^ 2 ≤ 0} := fun hmem ↦ by
          have hle_K := hgreat.2 hmem; omega
        simp only [Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast,
          Int.cast_one, add_sub_cancel_right, not_le] at hnot_mem
        have ha_lt_c : (2 * α / (j : ℝ)) * (1 + α / (2 * (j : ℝ))) ≤ c := by
          have hj_ne : (j : ℝ) ≠ 0 := hj_pos.ne'
          rw [show (2 * α / (j : ℝ)) * (1 + α / (2 * (j : ℝ))) =
            (2 * α * (j : ℝ) + α ^ 2) / (j : ℝ) ^ 2 by field_simp]
          rw [div_le_iff₀ (sq_pos_of_pos hj_pos)]; linarith
        have hfy_nn : 0 ≤ TauCeti.compositeObj f g (y (j + 1)) - FStar :=
          sub_nonneg.2 (hPL.le_compositeObj hg_prop
            (apply_apm_y_ne_top hseq hg_prop hg_conv hg_lsc hs hy1 (by omega)))
        have hEj1_nn : 0 ≤ apmEnergy s FStar f g x y (j + 1) := by rw [apmEnergy_def]; positivity
        have hsq_step : (1 + α / (j : ℝ)) ^ 2 * apmEnergy s FStar f g x y (j + 1) ≤
            apmEnergy s FStar f g x y j := by
          rw [apmEnergy_def s FStar f g x y (j + 1)] at hstep ⊢
          have hj_ne : (j : ℝ) ≠ 0 := hj_pos.ne'
          have hfy_mul := mul_le_mul_of_nonneg_right ha_lt_c (mul_nonneg hs'.le hfy_nn)
          have hdist : (1 + α / (j : ℝ)) ^ 2 * (1 / 2 * ‖x (j + 1) - y (j + 1)‖ ^ 2 +
              (s : ℝ) * (TauCeti.compositeObj f g (y (j + 1)) - FStar)) =
              1 / 2 * ‖x (j + 1) - y (j + 1)‖ ^ 2 +
                (s : ℝ) * (TauCeti.compositeObj f g (y (j + 1)) - FStar) +
                (α / (j : ℝ)) * (1 + α / (2 * (j : ℝ))) * ‖x (j + 1) - y (j + 1)‖ ^ 2 +
                (2 * α / (j : ℝ)) * (1 + α / (2 * (j : ℝ))) *
                  ((s : ℝ) * (TauCeti.compositeObj f g (y (j + 1)) - FStar)) := by field_simp; ring
          have hcs : c * ((s : ℝ) * (TauCeti.compositeObj f g (y (j + 1)) - FStar)) =
              μ * (s : ℝ) ^ 2 * (1 - (s : ℝ) * L) *
                (TauCeti.compositeObj f g (y (j + 1)) - FStar) := by dsimp only [c]; ring
          linarith
        have hrp :=
          mul_le_mul_of_nonneg_right (rpow_two_mul_le_mul_one_add_div_sq hj_pos hα) hEj1_nn
        rw [show (j : ℝ) + 1 + α = ((j + 1 : ℕ) : ℝ) + α by push_cast; ring, mul_assoc] at hrp
        exact hrp.trans ((mul_le_mul_of_nonneg_left hsq_step (by positivity)).trans ih)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hK1))
    have hkα_pos : 0 < ((k : ℝ) + α) ^ (2 * α) := Real.rpow_pos_of_pos (add_pos hk_pos hα) _
    have hdiv_poly : apmEnergy s FStar f g x y k ≤
        apmEnergy s FStar f g x y K * (((K : ℝ) + α) / ((k : ℝ) + α)) ^ (2 * α) := by
      rw [Real.div_rpow (add_pos hK_pos hα).le (add_pos hk_pos hα).le, mul_div_assoc',
        le_div_iff₀ hkα_pos]
      linarith [hpoly k hKk]
    calc apmEnergy s FStar f g x y k
        ≤ (apmEnergy s FStar f g x y 1 / (1 + c) ^ (K - 1)) *
            (((K : ℝ) + α) / ((k : ℝ) + α)) ^ (2 * α) :=
          hdiv_poly.trans (mul_le_mul_of_nonneg_right (hlin_phase K hK1 le_rfl) (by positivity))
      _ = (s : ℝ) * ((TauCeti.compositeObj f g (y 1) - FStar) / (1 + c) ^ (K - 1) *
            (((K : ℝ) + α) / ((k : ℝ) + α)) ^ (2 * α)) := by rw [hE1]; ring

/-- Two-regime suboptimality rate for `y_k` under convexity of `f + g` and
`IsSubdiffPolyakLojasiewicz μ FStar` (`0 < α`, `0 < s < 1 / L`, `x_1 = y_1`, `g (y_1) ≠ ⊤`,
`k ≥ 1`). -/
theorem apm_suboptimality_le_of_isSubdiffPL {α μ L FStar : ℝ} {s : ℝ≥0} {f : H → ℝ}
    {g : H → EReal} {x y : ℕ → H} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hPL : IsSubdiffPolyakLojasiewicz μ FStar (TauCeti.erealCompositeObj f g))
    (hα : 0 < α) (hs : 0 < (s : ℝ)) (hsL : (s : ℝ) < 1 / L) (hseq : IsAPMSeq α s f g x y)
    (hxy1 : x 1 = y 1) (hy1 : g (y 1) ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj f g (y k) - FStar ≤
      if k ≤ apmPLTurnIndex α μ L s then
        (TauCeti.compositeObj f g (y 1) - FStar) /
          (1 + μ * (s : ℝ) * (1 - (s : ℝ) * L)) ^ (k - 1)
      else
        (TauCeti.compositeObj f g (y 1) - FStar) /
          (1 + μ * (s : ℝ) * (1 - (s : ℝ) * L)) ^ (apmPLTurnIndex α μ L s - 1) *
          (((apmPLTurnIndex α μ L s : ℝ) + α) / ((k : ℝ) + α)) ^ (2 * α) := by
  have hs_nn : 0 < s := NNReal.coe_pos.1 hs
  have hEk := apmEnergy_le_two_regime_of_isSubdiffPL hf_conv hf_sm hL hg_prop hg_conv hg_lsc hPL
    hα hs_nn hsL hseq hxy1 hy1 hk
  have hlow : (s : ℝ) * (TauCeti.compositeObj f g (y k) - FStar) ≤ apmEnergy s FStar f g x y k := by
    rw [apmEnergy_def]; linarith [sq_nonneg ‖x k - y k‖]
  exact le_of_mul_le_mul_left (hlow.trans hEk) hs

/-- Two-regime suboptimality rate for `y_{k + 1}` under convexity of `f + g` and
`IsSubdiffPolyakLojasiewicz μ FStar` (`0 < α`, `0 < s < 1 / L`, `x_1 = y_1`, `g (y_1) ≠ ⊤`,
`k ≥ 1`). -/
theorem apm_suboptimality_succ_le_of_isSubdiffPL {α μ L FStar : ℝ} {s : ℝ≥0} {f : H → ℝ}
    {g : H → EReal} {x y : ℕ → H} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hPL : IsSubdiffPolyakLojasiewicz μ FStar (TauCeti.erealCompositeObj f g))
    (hα : 0 < α) (hs : 0 < (s : ℝ)) (hsL : (s : ℝ) < 1 / L) (hseq : IsAPMSeq α s f g x y)
    (hxy1 : x 1 = y 1) (hy1 : g (y 1) ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj f g (y (k + 1)) - FStar ≤
      if k ≤ apmPLTurnIndex α μ L s then
        (TauCeti.compositeObj f g (y 1) - FStar) /
          (1 + μ * (s : ℝ) * (1 - (s : ℝ) * L)) ^ (k - 1)
      else
        (TauCeti.compositeObj f g (y 1) - FStar) /
          (1 + μ * (s : ℝ) * (1 - (s : ℝ) * L)) ^ (apmPLTurnIndex α μ L s - 1) *
          (((apmPLTurnIndex α μ L s : ℝ) + α) / ((k : ℝ) + α)) ^ (2 * α) := by
  have hs_nn : 0 < s := NNReal.coe_pos.1 hs
  have hsL_mul : (s : ℝ) * L < 1 := (lt_div_iff₀ hL).1 hsL
  have hEk := apmEnergy_le_two_regime_of_isSubdiffPL hf_conv hf_sm hL hg_prop hg_conv hg_lsc hPL
    hα hs_nn hsL hseq hxy1 hy1 hk
  have hstep := apmEnergy_step_of_isSubdiffPL hf_conv hf_sm hL hg_prop hg_conv hg_lsc hPL
    hα hs_nn hsL.le hseq hy1 hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))
  have hfy_nn : 0 ≤ TauCeti.compositeObj f g (y (k + 1)) - FStar :=
    sub_nonneg.2 (hPL.le_compositeObj hg_prop
      (apply_apm_y_ne_top hseq hg_prop hg_conv hg_lsc hs_nn hy1 (by omega)))
  have hdrop1 : 0 ≤ (α / (k : ℝ)) * (1 + α / (2 * (k : ℝ))) * ‖x (k + 1) - y (k + 1)‖ ^ 2 := by
    positivity
  have hdrop2 : 0 ≤ μ * (s : ℝ) ^ 2 * (1 - (s : ℝ) * L) *
      (TauCeti.compositeObj f g (y (k + 1)) - FStar) :=
    mul_nonneg (mul_nonneg (mul_nonneg hPL.pos.le (sq_nonneg _)) (sub_nonneg.2 hsL_mul.le)) hfy_nn
  have hlow : (s : ℝ) * (TauCeti.compositeObj f g (y (k + 1)) - FStar) ≤
      apmEnergy s FStar f g x y k := by
    rw [apmEnergy_def s FStar f g x y (k + 1)] at hstep
    linarith [sq_nonneg ‖x (k + 1) - y (k + 1)‖]
  exact le_of_mul_le_mul_left (hlow.trans hEk) hs

/-- Asymptotic `o(1 / k ^ (2 * α))` suboptimality decay of `(APM)` under convexity of `f + g` and
`IsSubdiffPolyakLojasiewicz μ FStar` (`0 < α`, `0 < s < 1 / L`, `g (y_1) ≠ ⊤`). -/
theorem apm_suboptimality_isLittleO_of_isSubdiffPL {α μ L FStar : ℝ} {s : ℝ≥0} {f : H → ℝ}
    {g : H → EReal} {x y : ℕ → H} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hPL : IsSubdiffPolyakLojasiewicz μ FStar (TauCeti.erealCompositeObj f g))
    (hα : 0 < α) (hs : 0 < (s : ℝ)) (hsL : (s : ℝ) < 1 / L) (hseq : IsAPMSeq α s f g x y)
    (hy1 : g (y 1) ≠ ⊤) :
    (fun k : ℕ ↦ TauCeti.compositeObj f g (y (k + 1)) - FStar) =o[Filter.atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ (2 * α)) := by
  have hs_nn : 0 < s := NNReal.coe_pos.1 hs
  have hsL_mul : (s : ℝ) * L < 1 := (lt_div_iff₀ hL).1 hsL
  set c := μ * (s : ℝ) * (1 - (s : ℝ) * L)
  have hc : 0 < c := mul_pos (mul_pos hPL.pos hs) (sub_pos.2 hsL_mul)
  set sc2 := (s : ℝ) * c / 2
  have hsc2 : 0 < sc2 := by positivity
  set N : ℕ := 1 + Nat.ceil (4 * α * (1 + α) / c)
  have hN1 : 1 ≤ N := Nat.le_add_right 1 _
  let M : ℕ → ℝ := fun k ↦ ((k : ℝ) + α) ^ (2 * α) * apmEnergy s FStar f g x y k
  let δ : ℕ → ℝ := fun k ↦
    sc2 * ((k : ℝ) + α) ^ (2 * α) * (TauCeti.compositeObj f g (y (k + 1)) - FStar)
  have hfy_nn_of : ∀ m ≥ 1, 0 ≤ TauCeti.compositeObj f g (y m) - FStar := fun m hm ↦
    sub_nonneg.2 (hPL.le_compositeObj hg_prop
      (apply_apm_y_ne_top hseq hg_prop hg_conv hg_lsc hs_nn hy1 hm))
  have hM_nn : ∀ k ≥ 1, 0 ≤ M k := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))
    have hfy := hfy_nn_of k hk
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (by rw [apmEnergy_def]; positivity)
  have hδ_nn : ∀ j : ℕ, 0 ≤ δ (N + j) := fun j ↦ by
    have hfy := hfy_nn_of (N + j + 1) (by omega)
    dsimp only [δ]; positivity
  have htele_step : ∀ k ≥ N, δ k ≤ M k - M (k + 1) := fun k hkN ↦ by
    have hk1 : 1 ≤ k := hN1.trans hkN
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk1))
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hk_ceil : 4 * α * (1 + α) / c ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
    have ha_le : (2 * α / (k : ℝ)) * (1 + α / (2 * (k : ℝ))) ≤ c / 2 := by
      have h1 : 1 + α / (2 * (k : ℝ)) ≤ 1 + α := by
        linarith [div_le_div_of_nonneg_left hα.le two_pos (by linarith : (2 : ℝ) ≤ 2 * k)]
      have h2 : (2 * α / (k : ℝ)) * (1 + α / (2 * (k : ℝ))) ≤ 2 * α * (1 + α) / (k : ℝ) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hk_pos.le
      exact h2.trans ((div_le_iff₀ hk_pos).2 (by linarith [(div_le_iff₀ hc).1 hk_ceil]))
    have hstep := apmEnergy_step_of_isSubdiffPL hf_conv hf_sm hL hg_prop hg_conv hg_lsc hPL
      hα hs_nn hsL.le hseq hy1 hk1
    have hfy_nn := hfy_nn_of (k + 1) (by omega)
    have hEk1_nn : 0 ≤ apmEnergy s FStar f g x y (k + 1) := by rw [apmEnergy_def]; positivity
    have henergy_ineq : (1 + α / (k : ℝ)) ^ 2 * apmEnergy s FStar f g x y (k + 1) -
        apmEnergy s FStar f g x y k +
        sc2 * (TauCeti.compositeObj f g (y (k + 1)) - FStar) ≤ 0 := by
      rw [apmEnergy_def s FStar f g x y (k + 1)] at hstep ⊢
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hfy_mul := mul_le_mul_of_nonneg_right ha_le (mul_nonneg hs.le hfy_nn)
      have hdist : (1 + α / (k : ℝ)) ^ 2 * (1 / 2 * ‖x (k + 1) - y (k + 1)‖ ^ 2 +
          (s : ℝ) * (TauCeti.compositeObj f g (y (k + 1)) - FStar)) =
          1 / 2 * ‖x (k + 1) - y (k + 1)‖ ^ 2 +
            (s : ℝ) * (TauCeti.compositeObj f g (y (k + 1)) - FStar) +
            (α / (k : ℝ)) * (1 + α / (2 * (k : ℝ))) * ‖x (k + 1) - y (k + 1)‖ ^ 2 +
            (2 * α / (k : ℝ)) * (1 + α / (2 * (k : ℝ))) *
              ((s : ℝ) * (TauCeti.compositeObj f g (y (k + 1)) - FStar)) := by field_simp; ring
      have hsc_eq : (c / 2) * ((s : ℝ) * (TauCeti.compositeObj f g (y (k + 1)) - FStar)) +
          sc2 * (TauCeti.compositeObj f g (y (k + 1)) - FStar) =
          μ * (s : ℝ) ^ 2 * (1 - (s : ℝ) * L) *
            (TauCeti.compositeObj f g (y (k + 1)) - FStar) := by dsimp only [c, sc2]; ring
      linarith
    have hM_succ : M (k + 1) ≤ ((k : ℝ) + α) ^ (2 * α) *
        ((1 + α / (k : ℝ)) ^ 2 * apmEnergy s FStar f g x y (k + 1)) := by
      dsimp only [M]
      rw [show ((k + 1 : ℕ) : ℝ) + α = (k : ℝ) + 1 + α by push_cast; ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (rpow_two_mul_le_mul_one_add_div_sq hk_pos hα) hEk1_nn
    have hmul_ineq := mul_nonpos_of_nonneg_of_nonpos
      (Real.rpow_nonneg (add_pos hk_pos hα).le (2 * α)) henergy_ineq
    dsimp only [M, δ] at hM_succ ⊢; nlinarith
  have hsum_le : ∀ m : ℕ, ∑ j ∈ Finset.range m, δ (N + j) ≤ M N := fun m ↦ by
    have htel : ∑ j ∈ Finset.range m, δ (N + j) ≤ M N - M (N + m) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, show N + (m + 1) = (N + m) + 1 by omega]
        linarith [htele_step (N + m) (Nat.le_add_right N m)]
    linarith [hM_nn (N + m) (by omega)]
  have htend_δ : Tendsto δ atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat N]
    simpa only [add_comm _ N] using (summable_of_sum_range_le hδ_nn hsum_le).tendsto_atTop_zero
  have htend_kα : Tendsto (fun k : ℕ ↦
      ((k : ℝ) + α) ^ (2 * α) * (TauCeti.compositeObj f g (y (k + 1)) - FStar)) atTop (𝓝 0) := by
    have hmul := htend_δ.const_mul sc2⁻¹
    rw [mul_zero] at hmul
    exact hmul.congr fun k ↦ by dsimp only [δ]; rw [mul_assoc, inv_mul_cancel_left₀ hsc2.ne']
  have htend_k : Tendsto (fun k : ℕ ↦
      (k : ℝ) ^ (2 * α) * (TauCeti.compositeObj f g (y (k + 1)) - FStar)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_kα ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k _
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (hfy_nn_of (k + 1) (by omega))
    · filter_upwards [eventually_ge_atTop 1] with k _
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Nat.cast_nonneg k) (by linarith) (by positivity))
        (hfy_nn_of (k + 1) (by omega))
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine htend_k.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k _
    rw [one_div, div_inv_eq_mul, mul_comm]
  · filter_upwards [eventually_ge_atTop 1] with k hk hzero
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))
    exact absurd hzero (one_div_ne_zero (Real.rpow_pos_of_pos hk_pos _).ne')

/-- Boundary-stepsize counterexample at `s = 1 / L`: on `H = ℝ` with `f(z) = (1 / 2) * z ^ 2`,
`g = 0`, `L = 1`, `μ = 1`, `α = 1`, and `s = 1` (`(s : ℝ) = 1 / L`), all convex composite
Polyak–Łojasiewicz hypotheses hold (`f` is convex and `1`-smooth, `g` is proper, convex, and lower
semicontinuous, `0` is a global minimizer, and `f + g` satisfies `IsSubdiffPolyakLojasiewicz 1 0`),
yet no largest integer `K` satisfies `μ s (1 - s L) (K - 1)^2 - 2 α (K - 1) - α^2 ≤ 0`. -/
theorem erratum_apmPL_no_largest_int_at_inv_L :
    let f : ℝ → ℝ := fun z ↦ (1 / 2) * z ^ 2
    let g : ℝ → EReal := 0
    let L : ℝ := 1
    let μ : ℝ := 1
    let α : ℝ := 1
    let s : ℝ≥0 := 1
    ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f (gradient f) ∧
      TauCeti.IsProper g ∧ Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
      (∀ z : ℝ, TauCeti.erealCompositeObj f g 0 ≤ TauCeti.erealCompositeObj f g z) ∧
      IsSubdiffPolyakLojasiewicz μ 0 (TauCeti.erealCompositeObj f g) ∧
      ¬ ∃ K : ℤ, IsGreatest {K : ℤ |
        μ * (s : ℝ) * (1 - (s : ℝ) * L) * ((K : ℝ) - 1) ^ 2 -
          2 * α * ((K : ℝ) - 1) - α ^ 2 ≤ 0} K := by
  intro f g L μ α s
  obtain ⟨hf_sc, hf_conv, hf_sm, _⟩ := real_half_sq_props
  have hg_prop : TauCeti.IsProper g := TauCeti.isProper_coe (0 : ℝ → ℝ)
  have hg_conv : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} := fun p hp q hq a b ha hb _ ↦ by
    simp only [Set.mem_ofPred_eq, g, Pi.zero_apply, EReal.coe_nonneg] at hp hq ⊢
    exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  have hg_lsc : LowerSemicontinuous g := continuous_const.lowerSemicontinuous
  have hmin : ∀ z : ℝ, TauCeti.erealCompositeObj f g 0 ≤ TauCeti.erealCompositeObj f g z := by
    intro z
    simp only [g, TauCeti.erealCompositeObj_zero_right, f, mul_zero, zero_pow two_ne_zero,
      EReal.coe_le_coe_iff]
    positivity
  have hPL : IsSubdiffPolyakLojasiewicz 1 0 (TauCeti.erealCompositeObj f g) :=
    isSubdiffPolyakLojasiewicz_erealCompositeObj_of_strongConvexOn (xStar := 0) hf_sc one_pos
      hg_prop hg_conv hmin (by simp [g, f])
  refine ⟨hf_conv, hf_sm, hg_prop, hg_conv, hg_lsc, hmin, hPL, ?_⟩
  rintro ⟨K, _, hmax⟩
  set K' : ℤ := max K 1 + 1
  have hmem : K' ∈ {K : ℤ |
      μ * (s : ℝ) * (1 - (s : ℝ) * L) * ((K : ℝ) - 1) ^ 2 -
        2 * α * ((K : ℝ) - 1) - α ^ 2 ≤ 0} := by
    simp only [Set.mem_ofPred_eq, μ, L, α, s, NNReal.coe_one]
    have hK' : (2 : ℝ) ≤ (K' : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ K')
    linarith
  have hle := hmax hmem
  omega

end HilbertPLRates

end PolyakLojasiewiczRates

end Papers.arxiv_2506_21730
