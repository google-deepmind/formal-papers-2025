module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Fuchs, "The Fejér-Dirichlet Lift:
   Entire Functions and $ζ$-Factorization Identities", arXiv:2509.12297 (v1),
   https://arxiv.org/abs/2509.12297v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12297.FDLift
public import Papers.arxiv_2509_12297.FejerKernelBounds

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The Two-Variable Fejér--Dirichlet Lift and Spectral Differentiation (Track 2)

Formalizes the two-variable Fejér--Dirichlet lift $\mathcal{T}(z, s)$ and its renormalized
extension $\mathcal{T}^{\mathrm{ren}}(z, s)$ from Section 3.5 (`sec:dynamic-method`) and
Appendix C (`app:fdlift-proofs`) of `arXiv:2509.12297v1` (`fejer_kernel_lift.tex`).

## Main declarations

* `twoVarLift`, `differentiable_twoVarLift_left`, `differentiableOn_twoVarLift_right`,
  `hasDerivAt_twoVarLift_right`, `twoVarLift_natCast`, `LSeries_twoVarLift`: definition, entireness
  in $z$, holomorphy and termwise derivative on $\Re s > 1$, $\sigma_{-s}(n)$ evaluation, and
  $\zeta(u)\zeta(u + s)$ factorization.
* `renormalizedTwoVarLift`, `differentiable_renormalizedTwoVarLift_left`,
  `differentiableOn_renormalizedTwoVarLift_right`, `hasDerivAt_renormalizedTwoVarLift_zero`,
  `differentiable_deriv_renormalizedTwoVarLift_zero`, `renormalizedTwoVarLift_natCast`,
  `deriv_renormalizedTwoVarLift_natCast_zero`, `LSeries_renormalizedTwoVarLift`,
  `LSeries_deriv_renormalizedTwoVarLift_zero`, `LSeries_sigma_zero_mul_vonMangoldt`:
  formalization of `prop:spectral-diff`.

## Source correspondence (`arXiv:2509.12297v1`)

* Section 3.5 (`sec:dynamic-method`, `prop:spectral-diff`) and Appendix C (`app:fdlift-proofs`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_12297

open Complex Real Finset Filter ArithmeticFunction
open scoped Topology LSeries.notation ArithmeticFunction.sigma ArithmeticFunction.zeta

/-! ### The Two-Variable Lift $\mathcal{T}(z, s)$ (Section 3.5 Track 2) -/

/-- The two-variable Fejér--Dirichlet lift
$\mathcal{T}(z, s) = \sum_{i=1}^{\infty} i^{-s} \phi_i(z) =
\sum_{i=1}^{\infty} F(z, i) / i^{s+2}$. -/
@[expose] noncomputable def twoVarLift (z s : ℂ) : ℂ :=
  ∑' i : ℕ, if i = 0 then 0 else ((i : ℂ) ^ (-s)) * fejerTerm z i

/-- Definitional unfolding of `twoVarLift`. -/
theorem twoVarLift_def (z s : ℂ) :
    twoVarLift z s = ∑' i : ℕ, if i = 0 then 0 else ((i : ℂ) ^ (-s)) * fejerTerm z i := rfl

/-- Identification of `twoVarLift · s` with `fdLift` at weights $i \mapsto i^{-s}$ (`0` at `0`). -/
theorem twoVarLift_eq_fdLift (z s : ℂ) :
    twoVarLift z s = fdLift (fun i : ℕ ↦ if i = 0 then 0 else (i : ℂ) ^ (-s)) z := by
  rw [twoVarLift_def, fdLift_def]
  refine tsum_congr fun i ↦ ?_
  split_ifs with hi <;> simp [hi]

private lemma twoVarLift_fn_eq_fdLift (s : ℂ) :
    (fun z ↦ twoVarLift z s) =
      fdLift (fun i : ℕ ↦ if i = 0 then 0 else (i : ℂ) ^ (-s)) :=
  funext fun z ↦ twoVarLift_eq_fdLift z s

/-- Shifted norm summability of the two-variable lift weights $i \mapsto i^{-s}$ for
$\Re s > 1$. -/
theorem summable_norm_twoVarLift_weight_succ {s : ℂ} (hs : 1 < s.re) :
    Summable (fun i : ℕ ↦
      ‖(fun j : ℕ ↦ if j = 0 then (0 : ℂ) else (j : ℂ) ^ (-s)) (i + 1)‖) := by
  have hp : Summable (fun i : ℕ ↦ (((i + 1 : ℕ) : ℝ) ^ s.re)⁻¹) :=
    ((Real.summable_one_div_nat_rpow.mpr hs).comp_injective Nat.succ_injective).congr
      fun i ↦ by dsimp; rw [one_div]
  refine hp.congr fun i ↦ ?_
  have hi : i + 1 ≠ 0 := Nat.succ_ne_zero i
  dsimp only
  rw [ite_eq_right hi, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos i), neg_re,
    Real.rpow_neg (Nat.cast_nonneg _)]

/-- Vertical-strip bound for `twoVarLift` when $\Re s > 1$. -/
theorem norm_twoVarLift_le {s : ℂ} (hs : 1 < s.re) (z : ℂ) :
    ‖twoVarLift z s‖ ≤
      (∑' i : ℕ, (((i + 1 : ℕ) : ℝ) ^ s.re)⁻¹) * Real.cosh (2 * π * |z.im|) := by
  rw [twoVarLift_eq_fdLift]
  have h := norm_fdLift_le (a := fun i : ℕ ↦ if i = 0 then 0 else (i : ℂ) ^ (-s))
    (summable_norm_twoVarLift_weight_succ hs) z
  refine h.trans_eq ?_
  congr 1
  refine tsum_congr fun i ↦ ?_
  have hi : i + 1 ≠ 0 := Nat.succ_ne_zero i
  rw [ite_eq_right hi, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos i), neg_re,
    Real.rpow_neg (Nat.cast_nonneg _)]

/-- Entireness of $z \mapsto \mathcal{T}(z, s)$ for fixed $s$ with $\Re s > 1$. -/
theorem differentiable_twoVarLift_left {s : ℂ} (hs : 1 < s.re) :
    Differentiable ℂ (fun z ↦ twoVarLift z s) := by
  rw [twoVarLift_fn_eq_fdLift]
  exact differentiable_fdLift (a := fun i : ℕ ↦ if i = 0 then 0 else (i : ℂ) ^ (-s))
    (summable_norm_twoVarLift_weight_succ hs)

/-- Order $\le 1$ in $z$ for `twoVarLift · s` when $\Re s > 1$. -/
theorem orderLE_twoVarLift_left {s : ℂ} (hs : 1 < s.re) :
    TauCeti.OrderLE (fun z ↦ twoVarLift z s) 1 := by
  rw [twoVarLift_fn_eq_fdLift]
  exact orderLE_fdLift (a := fun i : ℕ ↦ if i = 0 then 0 else (i : ℂ) ^ (-s))
    (summable_norm_twoVarLift_weight_succ hs)

/-- Exponential type $\le 2\pi$ in $z$ for `twoVarLift · s` when $\Re s > 1$. -/
theorem isExponentialType1_twoVarLift_left {s : ℂ} (hs : 1 < s.re) :
    Complex.IsExponentialType1 (fun z ↦ twoVarLift z s) := by
  rw [twoVarLift_fn_eq_fdLift]
  exact isExponentialType1_fdLift (a := fun i : ℕ ↦ if i = 0 then 0 else (i : ℂ) ^ (-s))
    (summable_norm_twoVarLift_weight_succ hs)

private lemma hasDerivAt_tsum_mul_cpow_neg {c : ℕ → ℂ} {r : ℝ} {u : ℕ → ℝ} (hu : Summable u)
    (hle : ∀ (i : ℕ) (w : ℂ), r < w.re →
      ‖if i = 0 then (0 : ℂ) else c i * (i : ℂ) ^ (-w)‖ ≤ u i)
    {s : ℂ} (hs : r < s.re) :
    HasDerivAt (fun w : ℂ ↦ ∑' i : ℕ, if i = 0 then 0 else c i * (i : ℂ) ^ (-w))
      (-(∑' i : ℕ, if i = 0 then 0 else c i * (i : ℂ) ^ (-s) * (Real.log (i : ℝ) : ℂ))) s := by
  let U : Set ℂ := {w : ℂ | r < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let F : ℕ → ℂ → ℂ := fun i w ↦ if i = 0 then 0 else c i * (i : ℂ) ^ (-w)
  have hF_diff : ∀ i : ℕ, DifferentiableOn ℂ (F i) U := fun i ↦ by
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [F, ↓reduceIte]; exact differentiableOn_const 0
    · have hfn : F i = fun w ↦ c i * (i : ℂ) ^ (-w) := by ext w; simp [F, hi]
      rw [hfn]
      exact ((differentiable_const _).mul
        (differentiable_id.neg.const_cpow (.inl (Nat.cast_ne_zero.mpr hi)))).differentiableOn
  have H := Complex.hasSum_deriv_of_summable_norm hu hF_diff hU (fun i w hw ↦ hle i w hw) hs
  have hdiff : DifferentiableAt ℂ (fun w ↦ ∑' i : ℕ, F i w) s :=
    (Complex.differentiableOn_tsum_of_summable_norm hu hF_diff hU
      (fun i w hw ↦ hle i w hw)).differentiableAt (hU.mem_nhds hs)
  have hterm : ∀ i : ℕ, deriv (F i) s =
      -(if i = 0 then (0 : ℂ) else c i * (i : ℂ) ^ (-s) * (Real.log (i : ℝ) : ℂ)) := fun i ↦ by
    rcases eq_or_ne i 0 with rfl | hi
    · simp [F]
    · have hfn : F i = fun w ↦ c i * (i : ℂ) ^ (-w) := by ext w; simp [F, hi]
      have hd := ((hasDerivAt_neg' s).const_cpow (.inl (Nat.cast_ne_zero.mpr hi))).const_mul (c i)
      have hlog : Complex.log (i : ℂ) = (Real.log (i : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg i)]
      rw [hfn, hd.deriv, ite_eq_right hi, hlog]
      ring
  have hval : deriv (fun w ↦ ∑' i : ℕ, F i w) s =
      -(∑' i : ℕ, if i = 0 then 0 else c i * (i : ℂ) ^ (-s) * (Real.log (i : ℝ) : ℂ)) := by
    rw [← H.tsum_eq, ← tsum_neg]
    exact tsum_congr hterm
  exact hval ▸ hdiff.hasDerivAt

/-- Termwise differentiation of $s \mapsto \mathcal{T}(z, s)$ on $\Re s > 1$. -/
theorem hasDerivAt_twoVarLift_right (z : ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (twoVarLift z)
      (-(∑' i : ℕ, if i = 0 then 0 else ((i : ℂ) ^ (-s)) * (Real.log (i : ℝ) : ℂ) *
        fejerTerm z i)) s := by
  let r : ℝ := (1 + s.re) / 2
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hsr : r < s.re := by dsimp [r]; linarith
  have hu : Summable (fun i : ℕ ↦ (1 / (i : ℝ) ^ r) * Real.cosh (2 * π * |z.im|)) :=
    (Real.summable_one_div_nat_rpow.mpr hr1).mul_right _
  have hle : ∀ (i : ℕ) (w : ℂ), r < w.re →
      ‖if i = 0 then (0 : ℂ) else fejerTerm z i * (i : ℂ) ^ (-w)‖ ≤
        (1 / (i : ℝ) ^ r) * Real.cosh (2 * π * |z.im|) := fun i w hw ↦ by
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [↓reduceIte, norm_zero]; positivity
    · have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
      have hpow : (i : ℝ) ^ r ≤ (i : ℝ) ^ w.re :=
        Real.rpow_le_rpow_of_exponent_le hi1 (le_of_lt hw)
      have hnorm : ‖(i : ℂ) ^ (-w)‖ ≤ 1 / (i : ℝ) ^ r := by
        rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hi), neg_re,
          Real.rpow_neg (Nat.cast_nonneg _), one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) r) hpow
      rw [ite_eq_right hi, norm_mul, mul_comm (1 / (i : ℝ) ^ r)]
      exact mul_le_mul (norm_fejerTerm_le z i) hnorm (norm_nonneg _) (Real.cosh_pos _).le
  have hd := hasDerivAt_tsum_mul_cpow_neg hu hle hsr
  have hfn : (fun w : ℂ ↦ ∑' i : ℕ, if i = 0 then 0 else fejerTerm z i * (i : ℂ) ^ (-w)) =
      twoVarLift z :=
    funext fun w ↦ tsum_congr fun i ↦ by split_ifs <;> simp [mul_comm]
  have hder : (∑' i : ℕ, if i = 0 then 0 else
        fejerTerm z i * (i : ℂ) ^ (-s) * (Real.log (i : ℝ) : ℂ)) =
      ∑' i : ℕ, if i = 0 then 0 else
        ((i : ℂ) ^ (-s)) * (Real.log (i : ℝ) : ℂ) * fejerTerm z i :=
    tsum_congr fun i ↦ by split_ifs <;> simp [mul_assoc, mul_comm]
  rwa [hfn, hder] at hd

/-- Holomorphy of $s \mapsto \mathcal{T}(z, s)$ on $\{s \in \mathbb{C} \mid \Re s > 1\}$ for any
fixed $z \in \mathbb{C}$. -/
theorem differentiableOn_twoVarLift_right (z : ℂ) :
    DifferentiableOn ℂ (twoVarLift z) {s : ℂ | 1 < s.re} :=
  fun _ hs ↦ (hasDerivAt_twoVarLift_right z hs).differentiableAt.differentiableWithinAt

/-- Integer anchor for `twoVarLift` at nonzero integers:
$\mathcal{T}(n, s) = \sum_{d \mid |n|} d^{-s}$ (valid for all $s \in \mathbb{C}$ because the sum
truncates finitely). -/
theorem twoVarLift_intCast_of_ne_zero {n : ℤ} (hn : n ≠ 0) (s : ℂ) :
    twoVarLift (n : ℂ) s = ∑ d ∈ n.natAbs.divisors, (d : ℂ) ^ (-s) := by
  rw [twoVarLift_eq_fdLift, fdLift_intCast_of_ne_zero _ hn]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  simp [hd0]

/-- Local anchor for `twoVarLift` at positive integers $n \ge 1$:
$\mathcal{T}(n, s) = \sum_{d \mid n} d^{-s} = \sigma_{-s}(n)$ (valid for all $s \in \mathbb{C}$). -/
theorem twoVarLift_natCast {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    twoVarLift (n : ℂ) s = ∑ d ∈ n.divisors, (d : ℂ) ^ (-s) := by
  have h := twoVarLift_intCast_of_ne_zero (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn)) s
  simpa [Int.natAbs_natCast] using h

private lemma LSeriesSummable_cpow_neg {s u : ℂ} (hus : 1 < (u + s).re) :
    LSeriesSummable (fun i : ℕ ↦ if i = 0 then (0 : ℂ) else (i : ℂ) ^ (-s)) u ∧
      LSeries (fun i : ℕ ↦ if i = 0 then (0 : ℂ) else (i : ℂ) ^ (-s)) u =
        riemannZeta (u + s) := by
  let a : ℕ → ℂ := fun i ↦ if i = 0 then 0 else (i : ℂ) ^ (-s)
  have hterm : ∀ i : ℕ, LSeries.term a u i = 1 / (i : ℂ) ^ (u + s) := fun i ↦ by
    rcases eq_or_ne i 0 with rfl | hi
    · simp [Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hus)]
    · rw [LSeries.term_of_ne_zero hi]
      simp only [a, hi, ↓reduceIte]
      rw [Complex.cpow_neg, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hi)]
      ring
  have hsum : Summable (fun i : ℕ ↦ 1 / (i : ℂ) ^ (u + s)) :=
    Complex.summable_one_div_nat_cpow.mpr hus
  exact ⟨hsum.congr fun i ↦ (hterm i).symm,
    by rw [LSeries, tsum_congr hterm, ← zeta_eq_tsum_one_div_nat_cpow hus]⟩

/-- Spectral $\zeta$-factorization for the two-variable lift (Section 3.5 Track 2):
$\sum_{n \ge 1} \mathcal{T}(n, s)\,n^{-u} = \zeta(u)\,\zeta(u + s)$ whenever $\Re u > 1$ and
$\Re(u + s) > 1$. -/
theorem LSeries_twoVarLift {u s : ℂ} (hu : 1 < u.re) (hus : 1 < (u + s).re) :
    LSeries (fun n ↦ twoVarLift (n : ℂ) s) u = riemannZeta u * riemannZeta (u + s) := by
  obtain ⟨ha_sum, ha_val⟩ := LSeriesSummable_cpow_neg hus
  have hcongr : LSeries (fun n ↦ twoVarLift (n : ℂ) s) u =
      LSeries (fun n ↦ fdLift (fun i : ℕ ↦ if i = 0 then 0 else (i : ℂ) ^ (-s)) (n : ℂ)) u :=
    LSeries_congr (fun {n} _ ↦ twoVarLift_eq_fdLift (n : ℂ) s) u
  rw [hcongr, LSeries_fdLift_natCast hu ha_sum, ha_val]

/-! ### The Renormalized Two-Variable Lift $\mathcal{T}^{\mathrm{ren}}(z, s)$ (`prop:spectral-diff`)
-/

/-- The renormalized two-variable lift (`prop:spectral-diff`):
$\mathcal{T}^{\mathrm{ren}}(z, s) =
\sum_{i \ge 1} (\phi_i(z) - \phi_\infty(z))\, i^{-s} + \phi_\infty(z)\,\zeta(s + 2)$. -/
@[expose] noncomputable def renormalizedTwoVarLift (z s : ℂ) : ℂ :=
  (∑' i : ℕ, if i = 0 then 0 else (fejerTerm z i - fejerInf z) * (i : ℂ) ^ (-s)) +
    fejerInf z * riemannZeta (s + 2)

/-- Definitional unfolding of `renormalizedTwoVarLift`. -/
theorem renormalizedTwoVarLift_def (z s : ℂ) :
    renormalizedTwoVarLift z s =
      (∑' i : ℕ, if i = 0 then 0 else (fejerTerm z i - fejerInf z) * (i : ℂ) ^ (-s)) +
        fejerInf z * riemannZeta (s + 2) := rfl

private noncomputable def renDiffConst (R : ℝ) : ℝ :=
  Real.cosh (2 * π * R) * (Real.exp (π * R) + 1) ^ 2 * (π * R) ^ 2

private lemma renDiffConst_nonneg (R : ℝ) : 0 ≤ renDiffConst R := by unfold renDiffConst; positivity

private lemma summable_one_div_nat_rpow_add_two {r : ℝ} (hr : -1 < r) :
    Summable (fun i : ℕ ↦ 1 / (i : ℝ) ^ (r + 2)) :=
  Real.summable_one_div_nat_rpow.mpr (by linarith)

private lemma norm_renTerm_le {R r : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R)
    {s : ℂ} (hs : r ≤ s.re) (hr : -1 < r) (i : ℕ) :
    ‖if i = 0 then (0 : ℂ) else (fejerTerm z i - fejerInf z) * (i : ℂ) ^ (-s)‖ ≤
      renDiffConst R * (1 / (i : ℝ) ^ (r + 2)) := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp [Real.zero_rpow (by linarith : r + 2 ≠ 0)]
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi
    have hiR : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi1
    have hdiff := norm_fejerTerm_sub_fejerInf_le hR hz hi1
    have hpow : (i : ℝ) ^ (-s.re) ≤ (i : ℝ) ^ (-r) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hi1) (by linarith)
    have hcpow : ‖(i : ℂ) ^ (-s)‖ = (i : ℝ) ^ (-s.re) := by
      rw [Complex.norm_natCast_cpow_of_pos hi1, neg_re]
    have h2 : ((i : ℝ) ^ 2)⁻¹ = (i : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_two, Real.rpow_neg hiR.le]
    have hcomb : (1 / (i : ℝ) ^ 2) * (i : ℝ) ^ (-r) = 1 / (i : ℝ) ^ (r + 2) := by
      rw [one_div, h2, ← Real.rpow_add hiR, one_div, ← Real.rpow_neg hiR.le]; ring_nf
    rw [ite_eq_right hi, norm_mul, hcpow]
    calc ‖fejerTerm z i - fejerInf z‖ * (i : ℝ) ^ (-s.re)
      _ ≤ (renDiffConst R / (i : ℝ) ^ 2) * (i : ℝ) ^ (-r) :=
          mul_le_mul hdiff hpow (Real.rpow_nonneg hiR.le _)
            (div_nonneg (renDiffConst_nonneg R) (sq_nonneg _))
      _ = renDiffConst R * ((1 / (i : ℝ) ^ 2) * (i : ℝ) ^ (-r)) := by ring
      _ = renDiffConst R * (1 / (i : ℝ) ^ (r + 2)) := by rw [hcomb]

private lemma summable_real_log_div_sq :
    Summable (fun i : ℕ ↦ Real.log (i : ℝ) / (i : ℝ) ^ 2) := by
  have hab : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < ((2 : ℂ).re : EReal) := by
    rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast (by norm_num : (1 : ℝ) < (2 : ℂ).re)
  refine (LSeriesSummable_logMul_of_lt_re hab).norm.congr fun i ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi
    have hi_nonneg : 0 ≤ Real.log (i : ℝ) := Real.log_nonneg (by exact_mod_cast hi_pos)
    have hden : ‖(i : ℂ) ^ (2 : ℂ)‖ = (i : ℝ) ^ 2 := by
      rw [Complex.norm_natCast_cpow_of_pos hi_pos]; simp
    rw [LSeries.term_of_ne_zero hi, LSeries.logMul, Pi.one_apply, mul_one, norm_div, hden,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg i),
      Complex.norm_real, Real.norm_of_nonneg hi_nonneg]

private lemma norm_renDerivZeroTerm_le {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) (i : ℕ) :
    ‖if i = 0 then (0 : ℂ) else (fejerTerm z i - fejerInf z) * (Real.log (i : ℝ) : ℂ)‖ ≤
      renDiffConst R * (Real.log (i : ℝ) / (i : ℝ) ^ 2) := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi
    have hdiff : ‖fejerTerm z i - fejerInf z‖ ≤ renDiffConst R / (i : ℝ) ^ 2 :=
      norm_fejerTerm_sub_fejerInf_le hR hz hi1
    have hlog : 0 ≤ Real.log (i : ℝ) := Real.log_nonneg (by exact_mod_cast hi1)
    rw [ite_eq_right hi, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog]
    calc ‖fejerTerm z i - fejerInf z‖ * Real.log (i : ℝ)
      _ ≤ (renDiffConst R / (i : ℝ) ^ 2) * Real.log (i : ℝ) := by gcongr
      _ = renDiffConst R * (Real.log (i : ℝ) / (i : ℝ) ^ 2) := by ring

private lemma differentiable_tsum_renDiff_mul {c : ℕ → ℂ} {u : ℕ → ℝ} (hu : Summable u)
    (hu0 : 0 ≤ u 0) (hc : ∀ {i : ℕ}, 1 ≤ i → ‖c i‖ / (i : ℝ) ^ 2 ≤ u i) :
    Differentiable ℂ
      (fun z ↦ ∑' i : ℕ, if i = 0 then 0 else (fejerTerm z i - fejerInf z) * c i) := by
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let U : Set ℂ := Metric.ball 0 R
  have hU : IsOpen U := Metric.isOpen_ball
  have hz₀U : z₀ ∈ U := by simp only [U, Metric.mem_ball, dist_zero_right, R]; linarith
  have hdiff_on : DifferentiableOn ℂ (fun z ↦
      ∑' i : ℕ, if i = 0 then 0 else (fejerTerm z i - fejerInf z) * c i) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (hu.mul_left (renDiffConst R))
      (fun i w _ ↦ ?_) hU (fun i w hw ↦ ?_)
    · by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]; exact differentiableWithinAt_const _
      · have hfn : (fun z : ℂ ↦ if i = 0 then 0 else (fejerTerm z i - fejerInf z) * c i) =
            fun z : ℂ ↦ (fejerTerm z i - fejerInf z) * c i := by ext z; simp [hi]
        rw [hfn]
        exact (((differentiable_fejerTerm i).sub differentiable_fejerInf).mul_const
          (c i) w).differentiableWithinAt
    · rcases eq_or_ne i 0 with rfl | hi
      · simp only [↓reduceIte, norm_zero]
        exact mul_nonneg (renDiffConst_nonneg R) hu0
      · rw [Metric.mem_ball, dist_zero_right] at hw
        have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi
        have hdiff : ‖fejerTerm w i - fejerInf w‖ ≤ renDiffConst R / (i : ℝ) ^ 2 :=
          norm_fejerTerm_sub_fejerInf_le hR hw.le hi1
        rw [ite_eq_right hi, norm_mul]
        calc ‖fejerTerm w i - fejerInf w‖ * ‖c i‖
          _ ≤ (renDiffConst R / (i : ℝ) ^ 2) * ‖c i‖ := by gcongr
          _ = renDiffConst R * (‖c i‖ / (i : ℝ) ^ 2) := by ring
          _ ≤ renDiffConst R * u i :=
              mul_le_mul_of_nonneg_left (hc hi1) (renDiffConst_nonneg R)
  exact hdiff_on.differentiableAt (hU.mem_nhds hz₀U)

/-- Absolute summability of the renormalized series in `renormalizedTwoVarLift z s` for
$\Re s > -1$. -/
theorem summable_norm_renormalizedTwoVarLift_term (z : ℂ) {s : ℂ} (hs : -1 < s.re) :
    Summable (fun i : ℕ ↦
      ‖if i = 0 then (0 : ℂ) else (fejerTerm z i - fejerInf z) * (i : ℂ) ^ (-s)‖) :=
  ((summable_one_div_nat_rpow_add_two hs).mul_left (renDiffConst ‖z‖)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (norm_renTerm_le (norm_nonneg z) le_rfl le_rfl hs)

/-- Entireness of $z \mapsto \mathcal{T}^{\mathrm{ren}}(z, s)$ for fixed $s$ with $\Re s > -1$
(`prop:spectral-diff` (1a)). -/
theorem differentiable_renormalizedTwoVarLift_left {s : ℂ} (hs : -1 < s.re) :
    Differentiable ℂ (fun z ↦ renormalizedTwoVarLift z s) := by
  have hu0 : 0 ≤ 1 / ((0 : ℕ) : ℝ) ^ (s.re + 2) := by positivity
  have hsum_diff : Differentiable ℂ (fun z ↦
      ∑' i : ℕ, if i = 0 then 0 else (fejerTerm z i - fejerInf z) * (i : ℂ) ^ (-s)) := by
    refine differentiable_tsum_renDiff_mul (summable_one_div_nat_rpow_add_two hs) hu0 ?_
    intro i hi
    have hiR : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
    have h2 : ((i : ℝ) ^ 2)⁻¹ = (i : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_two, Real.rpow_neg hiR.le]
    rw [Complex.norm_natCast_cpow_of_pos hi, neg_re, div_eq_mul_inv, h2, ← Real.rpow_add hiR,
      one_div, ← Real.rpow_neg hiR.le]
    ring_nf
    exact le_rfl
  have heq : (fun z ↦ renormalizedTwoVarLift z s) = fun z ↦
      (∑' i : ℕ, if i = 0 then 0 else (fejerTerm z i - fejerInf z) * (i : ℂ) ^ (-s)) +
        fejerInf z * riemannZeta (s + 2) :=
    funext fun z ↦ renormalizedTwoVarLift_def z s
  rw [heq]
  exact hsum_diff.fun_add (differentiable_fejerInf.mul_const (riemannZeta (s + 2)))

/-- Absolute summability of the derivative series at $s = 0$:
$\sum_{i \ge 1} |(\phi_i(z) - \phi_\infty(z)) \log i| < \infty$. -/
theorem summable_norm_renormalizedTwoVarLift_deriv_zero_term (z : ℂ) :
    Summable (fun i : ℕ ↦
      ‖if i = 0 then (0 : ℂ) else (fejerTerm z i - fejerInf z) * (Real.log (i : ℝ) : ℂ)‖) :=
  (summable_real_log_div_sq.mul_left (renDiffConst ‖z‖)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (norm_renDerivZeroTerm_le (norm_nonneg z) le_rfl)

/-- Local uniform convergence on closed disks $|z| \le R$ of the partial sums of the $s = 0$
derivative series (`prop:spectral-diff` (2)). -/
theorem tendstoUniformlyOn_renormalizedTwoVarLift_deriv_zero_closedBall
    {R : ℝ} (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun t : Finset ℕ ↦ fun z : ℂ ↦
        ∑ i ∈ t, if i = 0 then 0 else (fejerTerm z i - fejerInf z) * (Real.log (i : ℝ) : ℂ))
      (fun z : ℂ ↦
        ∑' i : ℕ, if i = 0 then 0 else (fejerTerm z i - fejerInf z) * (Real.log (i : ℝ) : ℂ))
      atTop (Metric.closedBall 0 R) :=
  tendstoUniformlyOn_tsum (summable_real_log_div_sq.mul_left (renDiffConst R))
    fun i z hz ↦ norm_renDerivZeroTerm_le hR (by simpa [dist_zero_right] using hz) i

/-- Termwise $s$-derivative of $\mathcal{T}^{\mathrm{ren}}(z, s)$ at any $s$ with $\Re s > -1$. -/
theorem hasDerivAt_renormalizedTwoVarLift_right (z : ℂ) {s : ℂ} (hs : -1 < s.re) :
    HasDerivAt (renormalizedTwoVarLift z)
      (-(∑' i : ℕ, if i = 0 then 0 else
        (fejerTerm z i - fejerInf z) * (i : ℂ) ^ (-s) * (Real.log (i : ℝ) : ℂ)) +
        fejerInf z * deriv riemannZeta (s + 2)) s := by
  let r : ℝ := (-1 + s.re) / 2
  have hr1 : -1 < r := by dsimp [r]; linarith
  have hsr : r < s.re := by dsimp [r]; linarith
  have hu : Summable (fun i : ℕ ↦ renDiffConst ‖z‖ * (1 / (i : ℝ) ^ (r + 2))) :=
    (summable_one_div_nat_rpow_add_two hr1).mul_left _
  have hS_hd := hasDerivAt_tsum_mul_cpow_neg hu
    (fun i w hw ↦ norm_renTerm_le (norm_nonneg z) le_rfl (le_of_lt hw) hr1 i) hsr
  have hs2 : s + 2 ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [add_re, re_ofNat, one_re] at hre
    linarith
  have hzeta_hd : HasDerivAt (fun w ↦ fejerInf z * riemannZeta (w + 2))
      (fejerInf z * deriv riemannZeta (s + 2)) s := by
    have hcomp : HasDerivAt (fun w : ℂ ↦ riemannZeta (w + 2)) (deriv riemannZeta (s + 2) * 1) s :=
      (differentiableAt_riemannZeta hs2).hasDerivAt.comp s ((hasDerivAt_id s).add_const 2)
    simpa only [mul_one] using hcomp.const_mul (fejerInf z)
  have heq : renormalizedTwoVarLift z = fun w ↦
      (∑' i : ℕ, if i = 0 then 0 else (fejerTerm z i - fejerInf z) * (i : ℂ) ^ (-w)) +
        fejerInf z * riemannZeta (w + 2) :=
    funext (renormalizedTwoVarLift_def z)
  rw [heq]
  exact hS_hd.add hzeta_hd

/-- Holomorphy of $s \mapsto \mathcal{T}^{\mathrm{ren}}(z, s)$ on
$\{s \in \mathbb{C} \mid \Re s > -1\}$ for any fixed $z \in \mathbb{C}$ (`prop:spectral-diff`
(1b)). -/
theorem differentiableOn_renormalizedTwoVarLift_right (z : ℂ) :
    DifferentiableOn ℂ (renormalizedTwoVarLift z) {s : ℂ | -1 < s.re} :=
  fun _ hs ↦ (hasDerivAt_renormalizedTwoVarLift_right z hs).differentiableAt.differentiableWithinAt

/-- Spectral differentiation at $s = 0$ (`prop:spectral-diff` (2)):
$\partial_s \mathcal{T}^{\mathrm{ren}}(z, s)\big|_{s=0} =
-\sum_{i \ge 1} (\phi_i(z) - \phi_\infty(z))\,\log i + \phi_\infty(z)\,\zeta'(2)$. -/
theorem hasDerivAt_renormalizedTwoVarLift_zero (z : ℂ) :
    HasDerivAt (renormalizedTwoVarLift z)
      (-(∑' i : ℕ, if i = 0 then 0 else
        (fejerTerm z i - fejerInf z) * (Real.log (i : ℝ) : ℂ)) +
        fejerInf z * deriv riemannZeta 2) 0 := by
  simpa using hasDerivAt_renormalizedTwoVarLift_right z (s := 0) (by norm_num)

/-- Explicit `deriv` formula for `renormalizedTwoVarLift z` at $s = 0$ (`prop:spectral-diff` (2)).
-/
theorem deriv_renormalizedTwoVarLift_zero (z : ℂ) :
    deriv (renormalizedTwoVarLift z) 0 =
      -(∑' i : ℕ, if i = 0 then 0 else
        (fejerTerm z i - fejerInf z) * (Real.log (i : ℝ) : ℂ)) +
        fejerInf z * deriv riemannZeta 2 :=
  (hasDerivAt_renormalizedTwoVarLift_zero z).deriv

/-- Entireness in $z$ of the $s = 0$ derivative
$z \mapsto -\sum_{i \ge 1} (\phi_i(z) - \phi_\infty(z))\,\log i + \phi_\infty(z)\,\zeta'(2)$
(`prop:spectral-diff` (2)). -/
theorem differentiable_deriv_renormalizedTwoVarLift_zero :
    Differentiable ℂ (fun z ↦
      -(∑' i : ℕ, if i = 0 then 0 else
        (fejerTerm z i - fejerInf z) * (Real.log (i : ℝ) : ℂ)) +
        fejerInf z * deriv riemannZeta 2) := by
  have hsum_diff : Differentiable ℂ (fun z ↦
      ∑' i : ℕ, if i = 0 then 0 else
        (fejerTerm z i - fejerInf z) * (Real.log (i : ℝ) : ℂ)) := by
    refine differentiable_tsum_renDiff_mul summable_real_log_div_sq (by simp) ?_
    intro i hi
    have hlog : 0 ≤ Real.log (i : ℝ) := Real.log_nonneg (by exact_mod_cast hi)
    rw [Complex.norm_real, Real.norm_of_nonneg hlog]
  exact hsum_diff.neg.fun_add (differentiable_fejerInf.mul_const (deriv riemannZeta 2))

/-- Entireness in $z$ of $z \mapsto \partial_s \mathcal{T}^{\mathrm{ren}}(z, s)\big|_{s=0}$. -/
theorem differentiable_deriv_renormalizedTwoVarLift_zero' :
    Differentiable ℂ (fun z ↦ deriv (renormalizedTwoVarLift z) 0) := by
  have heq : (fun z ↦ deriv (renormalizedTwoVarLift z) 0) = fun z ↦
      -(∑' i : ℕ, if i = 0 then 0 else
        (fejerTerm z i - fejerInf z) * (Real.log (i : ℝ) : ℂ)) +
        fejerInf z * deriv riemannZeta 2 :=
    funext deriv_renormalizedTwoVarLift_zero
  rw [heq]
  exact differentiable_deriv_renormalizedTwoVarLift_zero

/-- Integer anchor for `renormalizedTwoVarLift` at nonzero integers:
$\mathcal{T}^{\mathrm{ren}}(n, s) = \sum_{d \mid |n|} d^{-s}$ (valid for all $s \in \mathbb{C}$). -/
theorem renormalizedTwoVarLift_intCast_of_ne_zero {n : ℤ} (hn : n ≠ 0) (s : ℂ) :
    renormalizedTwoVarLift (n : ℂ) s = ∑ d ∈ n.natAbs.divisors, (d : ℂ) ^ (-s) := by
  have hinf : fejerInf (n : ℂ) = 0 := fejerInf_intCast hn
  rw [renormalizedTwoVarLift_def, hinf, zero_mul, add_zero]
  have hcongr : (fun i : ℕ ↦
        if i = 0 then (0 : ℂ) else (fejerTerm (n : ℂ) i - 0) * (i : ℂ) ^ (-s)) =
      fun i : ℕ ↦ if i = 0 then 0 else ((i : ℂ) ^ (-s)) * fejerTerm (n : ℂ) i := by
    ext i
    split_ifs <;> simp [mul_comm]
  rw [hcongr, ← twoVarLift_def, twoVarLift_intCast_of_ne_zero hn s]

/-- Local anchor for `renormalizedTwoVarLift` at positive integers $n \ge 1$ (`prop:spectral-diff`
(3)): $\mathcal{T}^{\mathrm{ren}}(n, s) = \sum_{d \mid n} d^{-s} = \sigma_{-s}(n)$ (valid for all
$s \in \mathbb{C}$). -/
theorem renormalizedTwoVarLift_natCast {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    renormalizedTwoVarLift (n : ℂ) s = ∑ d ∈ n.divisors, (d : ℂ) ^ (-s) := by
  have h := renormalizedTwoVarLift_intCast_of_ne_zero
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn)) s
  simpa [Int.natAbs_natCast] using h

/-- Derivative at $s = 0$ evaluated at positive integers $n \ge 1$ (`prop:spectral-diff` (3)):
$\partial_s \mathcal{T}^{\mathrm{ren}}(n, s)\big|_{s=0} = -\sum_{d \mid n} \log d$. -/
theorem deriv_renormalizedTwoVarLift_natCast_zero {n : ℕ} (hn : 1 ≤ n) :
    deriv (renormalizedTwoVarLift (n : ℂ)) 0 = -∑ d ∈ n.divisors, (Real.log (d : ℝ) : ℂ) := by
  have hfn : renormalizedTwoVarLift (n : ℂ) = fun s ↦ ∑ d ∈ n.divisors, (d : ℂ) ^ (-s) :=
    funext (renormalizedTwoVarLift_natCast hn)
  rw [hfn]
  have hterm : ∀ d ∈ n.divisors,
      HasDerivAt (fun s : ℂ ↦ (d : ℂ) ^ (-s)) (-(Real.log (d : ℝ) : ℂ)) 0 := by
    intro d hd
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    have hpow := (hasDerivAt_neg' (0 : ℂ)).const_cpow (.inl (Nat.cast_ne_zero.mpr hd0))
    simpa [Complex.ofReal_log (Nat.cast_nonneg d)] using hpow
  have hsum : HasDerivAt (fun s : ℂ ↦ ∑ d ∈ n.divisors, (d : ℂ) ^ (-s))
      (∑ d ∈ n.divisors, -(Real.log (d : ℝ) : ℂ)) 0 :=
    HasDerivAt.fun_sum hterm
  rw [hsum.deriv, Finset.sum_neg_distrib]

/-- Arithmetic identification of the $s = 0$ derivative at $n \ge 1$ (`prop:spectral-diff` (3)):
$\partial_s \mathcal{T}^{\mathrm{ren}}(n, s)\big|_{s=0} = -(\tau * \Lambda)(n)$ where
$\tau = \sigma_0$. -/
theorem deriv_renormalizedTwoVarLift_natCast_zero_eq_sigma_mul_vonMangoldt
    {n : ℕ} (hn : 1 ≤ n) :
    deriv (renormalizedTwoVarLift (n : ℂ)) 0 = -(((σ 0 * Λ) n : ℝ) : ℂ) := by
  rw [deriv_renormalizedTwoVarLift_natCast_zero hn]
  have hdiv : (∑ d ∈ n.divisors, (Real.log (d : ℝ) : ℂ)) =
      ((∑ d ∈ n.divisors, Real.log (d : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hdiv, sum_divisors_log_eq_sigma_zero_mul_vonMangoldt hn]
  have hconv : ((σ 0 * Λ) n : ℝ) = ∑ x ∈ n.divisorsAntidiagonal, ((σ 0 x.1 : ℝ) * Λ x.2) := by
    rw [ArithmeticFunction.mul_apply]
    simp
  rw [hconv]

/-- Spectral factorization for the renormalized two-variable lift (`prop:spectral-diff` (4)):
$\sum_{n \ge 1} \mathcal{T}^{\mathrm{ren}}(n, s)\,n^{-u} = \zeta(u)\,\zeta(u + s)$ whenever
$\Re u > 1$ and $\Re(u + s) > 1$. -/
theorem LSeries_renormalizedTwoVarLift {u s : ℂ} (hu : 1 < u.re) (hus : 1 < (u + s).re) :
    LSeries (fun n ↦ renormalizedTwoVarLift (n : ℂ) s) u =
      riemannZeta u * riemannZeta (u + s) := by
  have hcongr : LSeries (fun n ↦ renormalizedTwoVarLift (n : ℂ) s) u =
      LSeries (fun n ↦ twoVarLift (n : ℂ) s) u := by
    refine LSeries_congr (fun {n} hn ↦ ?_) u
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    rw [renormalizedTwoVarLift_natCast hn1 s, twoVarLift_natCast hn1 s]
  rw [hcongr, LSeries_twoVarLift hu hus]

private lemma LSeries_neg_eq (f : ℕ → ℂ) (u : ℂ) :
    LSeries (fun n ↦ -f n) u = -LSeries f u := by
  rw [LSeries, LSeries, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [LSeries.term_of_ne_zero hn, neg_div]

private lemma LSeries_logMul_one_eq_neg_deriv_riemannZeta {u : ℂ} (hu : 1 < u.re) :
    LSeriesSummable (LSeries.logMul 1) u ∧
      LSeries (LSeries.logMul 1) u = -deriv riemannZeta u := by
  have hab : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < (u.re : EReal) := by
    rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast hu
  refine ⟨LSeriesSummable_logMul_of_lt_re hab, ?_⟩
  have hev : (LSeries 1 : ℂ → ℂ) =ᶠ[𝓝 u] riemannZeta := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hu] with w hw
    exact LSeries_one_eq_riemannZeta hw
  have hderiv : deriv (LSeries 1) u = deriv riemannZeta u := hev.deriv_eq
  rw [LSeries_deriv hab] at hderiv
  linear_combination -hderiv

/-- Spectral differentiation identity (`prop:spectral-diff` (4)):
$\sum_{n \ge 1} \partial_s \mathcal{T}^{\mathrm{ren}}(n, s)\big|_{s=0}\,n^{-u} =
\zeta(u)\,\zeta'(u)$ for $\Re u > 1$. -/
theorem LSeries_deriv_renormalizedTwoVarLift_zero {u : ℂ} (hu : 1 < u.re) :
    LSeries (fun n ↦ deriv (renormalizedTwoVarLift (n : ℂ)) 0) u =
      riemannZeta u * deriv riemannZeta u := by
  obtain ⟨hlog_sum, hlog_val⟩ := LSeries_logMul_one_eq_neg_deriv_riemannZeta hu
  have h1_sum : LSeriesSummable 1 u := LSeriesSummable_one_iff.mpr hu
  have hconv_id : ∀ {n : ℕ}, n ≠ 0 →
      deriv (renormalizedTwoVarLift (n : ℂ)) 0 = -((LSeries.logMul 1 ⍟ 1) n) := by
    intro n hn
    rw [deriv_renormalizedTwoVarLift_natCast_zero (Nat.pos_of_ne_zero hn), LSeries.convolution_def]
    dsimp only
    rw [Nat.sum_divisorsAntidiagonal (f := fun d e ↦ LSeries.logMul 1 d * (1 : ℕ → ℂ) e)]
    congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp [LSeries.logMul, Complex.ofReal_log (Nat.cast_nonneg d)]
  rw [LSeries_congr hconv_id u, LSeries_neg_eq, LSeries_convolution' hlog_sum h1_sum, hlog_val,
    LSeries_one_eq_riemannZeta hu]
  ring

/-- Negative divisor-log spectral identity (`prop:spectral-diff` (4)):
$\sum_{n \ge 1} \bigl(-\sum_{d \mid n} \log d\bigr)\,n^{-u} = \zeta(u)\,\zeta'(u)$ for
$\Re u > 1$. -/
theorem LSeries_neg_sum_divisors_log {u : ℂ} (hu : 1 < u.re) :
    LSeries (fun n ↦ -∑ d ∈ n.divisors, (Real.log (d : ℝ) : ℂ)) u =
      riemannZeta u * deriv riemannZeta u := by
  have hcongr : LSeries (fun n ↦ -∑ d ∈ n.divisors, (Real.log (d : ℝ) : ℂ)) u =
      LSeries (fun n ↦ deriv (renormalizedTwoVarLift (n : ℂ)) 0) u :=
    LSeries_congr (fun {n} hn ↦ (deriv_renormalizedTwoVarLift_natCast_zero
      (Nat.pos_of_ne_zero hn)).symm) u
  rw [hcongr, LSeries_deriv_renormalizedTwoVarLift_zero hu]

/-- Convolution spectral identity (`prop:spectral-diff` (4)):
$\sum_{n \ge 1} (\tau * \Lambda)(n)\,n^{-u} = -\zeta(u)\,\zeta'(u)$ for $\Re u > 1$, where
$\tau = \sigma_0$. -/
theorem LSeries_sigma_zero_mul_vonMangoldt {u : ℂ} (hu : 1 < u.re) :
    LSeries (fun n ↦ (((σ 0 * Λ) n : ℝ) : ℂ)) u = -(riemannZeta u * deriv riemannZeta u) := by
  have hcongr : LSeries (fun n ↦ (((σ 0 * Λ) n : ℝ) : ℂ)) u =
      LSeries (fun n ↦ -deriv (renormalizedTwoVarLift (n : ℂ)) 0) u := by
    refine LSeries_congr (fun {n} hn ↦ ?_) u
    rw [deriv_renormalizedTwoVarLift_natCast_zero_eq_sigma_mul_vonMangoldt (Nat.pos_of_ne_zero hn),
      neg_neg]
  rw [hcongr, LSeries_neg_eq, LSeries_deriv_renormalizedTwoVarLift_zero hu]

end Papers.arxiv_2509_12297
