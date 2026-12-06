module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lloyd N. Trefethen,
   "Rational Approximation", arXiv:2501.00902, https://arxiv.org/abs/2501.00902.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0);
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.RationalMinimax.Superexponential
public import PaperLib.Analysis.Complex.RationalMinimax.BranchPoint
public import PaperLib.Analysis.Complex.RationalMinimax.ConformalRate
public import PaperLib.Analysis.Complex.RationalMinimax.NewmanAbs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Contour.Residue.Quotient

/-!
# Convergence Regimes and Figures 1–5 of Trefethen's "Rational Approximation"

This module formalizes the five approximation-rate regimes and the corresponding concrete
unit-disk and unit-interval theorems illustrated in Figures 1–5 of Lloyd N. Trefethen's
*Rational Approximation* (arXiv:2501.00902):

1. **Regime I (Entire functions & Figure 1, $f(z) = \exp(z)$ on $\overline{B(0, 1)}$)**:
   `Papers.arxiv_2501_00902.entire_poly_and_rat_superexpDecay`,
   `Papers.arxiv_2501_00902.polyBestError_closedBall_exp_le_factorial`,
   and `Papers.arxiv_2501_00902.fig1_exp_unitDisk`.
2. **Regime II (Meromorphic functions & Figure 2, $f(z) = \tan(z^2)$ on $\overline{B(0, 1)}$)**:
   `Papers.arxiv_2501_00902.meromorphic_conformal_vs_superexp` and
   `Papers.arxiv_2501_00902.fig2_tan_sq_unitDisk`.
3. **Regime III (Essential singularities & Figure 3, $f(z) = \exp(\tan(z^2))$ on
   $\overline{B(0, 1)}$)**: `Papers.arxiv_2501_00902.fig3_exp_tan_sq_unitDisk`.
4. **Regime IV (Branch points & Figure 4, $f(z) = \sqrt{(3/2 - z)((3/2)i - z)}$ on
   $\overline{B(0, 1)}$)**: `Papers.arxiv_2501_00902.fig4_two_branch_points_unitDisk`.
5. **Regime V (Boundary singularity & Figure 5, $f(z) = |z|$ on $[-1, 1]$)**:
   `Papers.arxiv_2501_00902.fig5_norm_unitInterval_separation`.

## Main declarations

* `Papers.arxiv_2501_00902.entire_poly_and_rat_superexpDecay`
* `Papers.arxiv_2501_00902.polyBestError_closedBall_exp_le_factorial`
* `Papers.arxiv_2501_00902.fig1_exp_unitDisk`
* `Papers.arxiv_2501_00902.meromorphic_conformal_vs_superexp`
* `Papers.arxiv_2501_00902.fig2_tan_sq_unitDisk`
* `Papers.arxiv_2501_00902.fig3_exp_tan_sq_unitDisk`
* `Papers.arxiv_2501_00902.fig4_two_branch_points_unitDisk`
* `Papers.arxiv_2501_00902.fig5_norm_unitInterval_separation`

## Source correspondence

Corresponds to `p.tex` (arXiv:2501.00902, lines 46–138):

* Lines 46–57 & Figure 1 (`\caption{Entire function, $f(z) = \exp(z)$}`):
  `Papers.arxiv_2501_00902.entire_poly_and_rat_superexpDecay`,
  `Papers.arxiv_2501_00902.polyBestError_closedBall_exp_le_factorial`,
  `Papers.arxiv_2501_00902.fig1_exp_unitDisk`.
* Lines 75–90 & Figure 2 (`\caption{Meromorphic function, $f(z) = \tan(z^2)$}`):
  `Papers.arxiv_2501_00902.meromorphic_conformal_vs_superexp`,
  `Papers.arxiv_2501_00902.fig2_tan_sq_unitDisk`.
* Lines 92–104 & Figure 3 (`\caption{Function with essential singularities,
  $f(z) = \exp(\tan(z^2))$}`): `Papers.arxiv_2501_00902.fig3_exp_tan_sq_unitDisk`.
* Lines 105–122 & Figure 4 (`\caption{Function with branch points,
  $f(z) = \sqrt{(1.5-z)(1.5\, i-z)}$}`):
  `Papers.arxiv_2501_00902.fig4_two_branch_points_unitDisk`.
* Lines 123–138 & Figure 5 (`\caption{Function with singularity on the approximation domain,
  $f(z) = |z|$ on $[-1,1]$}`): `Papers.arxiv_2501_00902.fig5_norm_unitInterval_separation`.

## Formalization Notes

None.
-/

public section

open Complex Filter Metric Polynomial Set Topology

namespace Papers.arxiv_2501_00902

/-! ### 1. Regime I & Figure 1: Entire Functions and $f(z) = \exp(z)$ -/

section RegimeI

/-- **Regime I (entire functions)**: on any compact set `K ⊆ ℂ`, an entire function `f` has
superexponentially decaying minimax polynomial and type-$(n, n)$ rational approximation errors. -/
theorem entire_poly_and_rat_superexpDecay {K : Set ℂ} {f : ℂ → ℂ}
    (hK : IsCompact K) (hf : Differentiable ℂ f) :
    IsSuperexpDecay (fun n ↦ polyBestError K n f) ∧
      IsSuperexpDecay (fun n ↦ ratBestError K n f) :=
  ⟨polyBestError_isSuperexpDecay_of_differentiable hK hf,
    ratBestError_isSuperexpDecay_of_differentiable hK hf⟩

/-- Explicit Taylor-polynomial error bound for `Complex.exp` on the closed unit disk:
`polyBestError (closedBall (0 : ℂ) 1) n Complex.exp ≤ 2 / ((n + 1).factorial : ℝ)`. -/
theorem polyBestError_closedBall_exp_le_factorial :
    ∀ n : ℕ, polyBestError (closedBall (0 : ℂ) 1) n Complex.exp ≤ 2 / ((n + 1).factorial : ℝ) := by
  intro n
  let p : ℂ[X] := ∑ m ∈ Finset.range (n + 1), C (((m.factorial : ℝ)⁻¹ : ℂ)) * X ^ m
  have hp_deg : p.natDegree ≤ n := by
    refine (natDegree_sum_le (Finset.range (n + 1)) _).trans (Finset.sup_le fun m hm ↦ ?_)
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le m).trans hmn)
  have hp_eval : ∀ z : ℂ, p.eval z = ∑ m ∈ Finset.range (n + 1), z ^ m / (m.factorial : ℂ) := by
    intro z
    dsimp [p]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X,
      div_eq_mul_inv, mul_comm]
  have hbound : supNormOn (closedBall (0 : ℂ) 1) (fun z ↦ Complex.exp z - p.eval z) ≤
      2 / ((n + 1).factorial : ℝ) := by
    refine supNormOn_le (fun z hz ↦ ?_) (by positivity)
    have hzn : ‖z‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hz
    have hexp := Complex.exp_bound hzn (Nat.succ_pos n)
    rw [← hp_eval z] at hexp
    have hpow1 : ‖z‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hzn
    have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hcoeff : ((n + 1).succ : ℝ) * (((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹ ≤
        2 / ((n + 1).factorial : ℝ) := by
      have hsucc_le : ((n + 1).succ : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      rw [mul_inv, ← mul_assoc, mul_comm (((n + 1).succ : ℝ)) _, mul_assoc, div_eq_mul_inv,
        mul_comm (2 : ℝ) _]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hfac_pos.le)
      exact (mul_le_mul_of_nonneg_right hsucc_le (inv_nonneg.mpr hn1_pos.le)).trans_eq
        (by rw [mul_assoc, mul_inv_cancel₀ hn1_pos.ne', mul_one])
    calc
      ‖Complex.exp z - p.eval z‖
          ≤ ‖z‖ ^ (n + 1) * (((n + 1).succ : ℝ) * (((n + 1).factorial : ℝ) *
              ((n + 1 : ℕ) : ℝ))⁻¹) := hexp
      _ ≤ 1 * (((n + 1).succ : ℝ) * (((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_right hpow1 (by positivity)
      _ ≤ 2 / ((n + 1).factorial : ℝ) := by simpa using hcoeff
  exact (polyBestError_le_of_poly p hp_deg).trans hbound

/-- For the entire function `f(z) = exp(z)` on `closedBall 0 1`, both minimax polynomial and
type-`(n, n)` rational approximation errors decay superexponentially, with explicit factorial
polynomial upper bound `2 / (n + 1)!`. -/
theorem fig1_exp_unitDisk :
    IsSuperexpDecay (fun n ↦ polyBestError (closedBall 0 1) n Complex.exp) ∧
      IsSuperexpDecay (fun n ↦ ratBestError (closedBall 0 1) n Complex.exp) ∧
      ∀ n, polyBestError (closedBall 0 1) n Complex.exp ≤ 2 / ((n + 1).factorial : ℝ) := by
  have h12 := entire_poly_and_rat_superexpDecay (isCompact_closedBall (0 : ℂ) 1)
    Complex.differentiable_exp
  exact ⟨h12.1, h12.2, polyBestError_closedBall_exp_le_factorial⟩

end RegimeI

/-! ### 2. Regime II & Figure 2: Meromorphic Functions and $f(z) = \tan(z^2)$ -/

section RegimeII

/-- **Regime II (meromorphic functions)**: on the closure of a Jordan domain `D`, a function `f`
analytic on an open neighborhood `U` of `closure D` and meromorphic on `(closure D)ᶜ` with a pole in
`(closure D)ᶜ` exhibits superexponential rational convergence while polynomial convergence has exact
conformal exponential rate `ρ > 1`. -/
theorem meromorphic_conformal_vs_superexp {D U : Set ℂ} {f : ℂ → ℂ}
    (hD : TauCeti.IsJordanDomain D) (hU : IsOpen U) (hDU : closure D ⊆ U)
    (hfU : AnalyticOnNhd ℂ f U) (hf_mero : MeromorphicOn f (closure D)ᶜ)
    (hpole : ∃ p ∈ (closure D)ᶜ, meromorphicOrderAt f p < 0) :
    let ρ := sInf { t : ℝ | ∃ p ∈ (closure D)ᶜ, meromorphicOrderAt f p < 0 ∧
      t = ‖exteriorConformalMap D p‖ }
    IsSuperexpDecay (fun n ↦ ratBestError (closure D) n f) ∧
    1 < ρ ∧
    (∀ r, 1 < r → r < ρ → ∃ M > (0 : ℝ), ∀ n : ℕ,
      polyBestError (closure D) n f ≤ M * r ^ (-(n : ℤ))) ∧
    (∀ R, ρ < R → ¬ ∃ M > (0 : ℝ), ∀ n : ℕ,
      polyBestError (closure D) n f ≤ M * R ^ (-(n : ℤ))) := by
  have hrat := ratBestError_isSuperexpDecay_of_meromorphicOn hD.isCompact_closure hU hDU hfU hf_mero
  have hpoly := polyBestError_conformal_rate_of_meromorphicOn hD hU hDU hfU hf_mero hpole
  exact ⟨hrat, hpoly⟩

private lemma one_lt_sqrt_pi_div_two : (1 : ℝ) < Real.sqrt (Real.pi / 2) :=
  (Real.lt_sqrt zero_le_one).mpr (by linarith [Real.pi_gt_three])

private lemma norm_ge_sqrt_pi_div_two_of_cos_sq_eq_zero {p : ℂ} (hp : Complex.cos (p ^ 2) = 0) :
    Real.sqrt (Real.pi / 2) ≤ ‖p‖ := by
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hp
  have hnorm_sq : ‖p‖ ^ 2 = |(2 * (k : ℝ) + 1)| * (Real.pi / 2) := by
    have h1 : p ^ 2 = (((2 * (k : ℝ) + 1) * (Real.pi / 2) : ℝ) : ℂ) := by
      push_cast
      rw [hk]
      ring
    rw [← norm_pow, h1, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (div_pos Real.pi_pos two_pos)]
  have hodd_ne : (2 * k + 1 : ℤ) ≠ 0 := by omega
  have hodd_ge_one : (1 : ℝ) ≤ |(2 * (k : ℝ) + 1)| := by
    have h1 : (1 : ℤ) ≤ |2 * k + 1| := Int.one_le_abs hodd_ne
    exact_mod_cast h1
  have hpi_le : Real.pi / 2 ≤ ‖p‖ ^ 2 := by
    rw [hnorm_sq]
    nlinarith [Real.pi_pos]
  calc
    Real.sqrt (Real.pi / 2) ≤ Real.sqrt (‖p‖ ^ 2) := Real.sqrt_le_sqrt hpi_le
    _ = ‖p‖ := Real.sqrt_sq (norm_nonneg p)

private lemma analyticAt_tan_sq_of_cos_ne_zero {z : ℂ} (hz : Complex.cos (z ^ 2) ≠ 0) :
    AnalyticAt ℂ (fun w ↦ Complex.tan (w ^ 2)) z := by
  have heq : (fun w : ℂ ↦ Complex.tan (w ^ 2)) =
      fun w ↦ Complex.sin (w ^ 2) / Complex.cos (w ^ 2) :=
    funext fun w ↦ Complex.tan_eq_sin_div_cos (x := w ^ 2)
  rw [heq]
  exact (analyticAt_sin.comp (analyticAt_id.pow 2)).div
    (analyticAt_cos.comp (analyticAt_id.pow 2)) hz

private lemma fig2_tan_sq_pole_order :
    let r₀ : ℝ := Real.sqrt (Real.pi / 2)
    meromorphicOrderAt (fun z : ℂ ↦ Complex.tan (z ^ 2)) (r₀ : ℂ) = (-1 : ℤ) := by
  intro r₀
  let p₀ : ℂ := (r₀ : ℂ)
  have hr₀_gt : 1 < r₀ := one_lt_sqrt_pi_div_two
  have hp₀_sq : p₀ ^ 2 = ((Real.pi / 2 : ℝ) : ℂ) := by
    dsimp [p₀, r₀]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  have heq : (fun w : ℂ ↦ Complex.tan (w ^ 2)) =
      fun w ↦ Complex.sin (w ^ 2) / Complex.cos (w ^ 2) :=
    funext fun w ↦ Complex.tan_eq_sin_div_cos (x := w ^ 2)
  rw [heq]
  have hsin_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.sin (w ^ 2)) p₀ :=
    analyticAt_sin.comp (analyticAt_id.pow 2)
  have hcos_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.cos (w ^ 2)) p₀ :=
    analyticAt_cos.comp (analyticAt_id.pow 2)
  have hsin_ne : Complex.sin (p₀ ^ 2) ≠ 0 := by
    rw [hp₀_sq, ← Complex.ofReal_sin, Real.sin_pi_div_two]
    norm_num
  have hcos_zero : Complex.cos (p₀ ^ 2) = 0 := by
    rw [hp₀_sq, ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hcos_deriv : HasDerivAt (fun w : ℂ ↦ Complex.cos (w ^ 2))
      (-Complex.sin (p₀ ^ 2) * (2 * p₀)) p₀ := by
    have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * p₀) p₀ := by
      simpa using hasDerivAt_pow 2 p₀
    exact (Complex.hasDerivAt_cos (p₀ ^ 2)).comp p₀ hsq
  have hcos_deriv_ne : deriv (fun w : ℂ ↦ Complex.cos (w ^ 2)) p₀ ≠ 0 := by
    rw [hcos_deriv.deriv, hp₀_sq, ← Complex.ofReal_sin, Real.sin_pi_div_two]
    have hp₀_ne : p₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hr₀_gt).ne'
    simp [hp₀_ne]
  exact TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one hsin_an hsin_ne hcos_an hcos_zero
    hcos_deriv_ne

private lemma fig2_tan_sq_sInf :
    let D : Set ℂ := ball (0 : ℂ) 1
    let f : ℂ → ℂ := fun z ↦ Complex.tan (z ^ 2)
    sInf { t : ℝ | ∃ p ∈ (closure D)ᶜ, meromorphicOrderAt f p < 0 ∧
      t = ‖exteriorConformalMap D p‖ } = Real.sqrt (Real.pi / 2) := by
  intro D f
  let r₀ : ℝ := Real.sqrt (Real.pi / 2)
  have hr₀_gt : 1 < r₀ := one_lt_sqrt_pi_div_two
  have hcl : closure D = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  let p₀ : ℂ := (r₀ : ℂ)
  have hp₀_mem : p₀ ∈ (closure D)ᶜ := by
    rw [hcl, mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact not_le_of_gt hr₀_gt
  have hp₀_ord_lt : meromorphicOrderAt f p₀ < 0 := by
    change meromorphicOrderAt (fun z : ℂ ↦ Complex.tan (z ^ 2)) (r₀ : ℂ) < 0
    rw [fig2_tan_sq_pole_order]
    exact WithTop.coe_lt_zero.mpr (by omega)
  have hφ_norm : ∀ p ∈ (closure D)ᶜ, ‖exteriorConformalMap D p‖ = ‖p‖ := fun p hp ↦ by
    have hpD : p ∈ Dᶜ := compl_subset_compl.mpr subset_closure hp
    rw [exteriorConformalMap_ball (c := (0 : ℂ)) one_pos hpD]
    simp
  have hr₀_mem : r₀ ∈ { t : ℝ | ∃ p ∈ (closure D)ᶜ, meromorphicOrderAt f p < 0 ∧
      t = ‖exteriorConformalMap D p‖ } :=
    ⟨p₀, hp₀_mem, hp₀_ord_lt, by
      rw [hφ_norm p₀ hp₀_mem]
      simp [p₀, r₀, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]⟩
  refine le_antisymm (csInf_le ⟨0, fun _ ⟨_, _, _, ht⟩ ↦ ht ▸ norm_nonneg _⟩ hr₀_mem) ?_
  refine le_csInf ⟨r₀, hr₀_mem⟩ ?_
  rintro t ⟨p, hp, hord, ht⟩
  have hcos0 : Complex.cos (p ^ 2) = 0 := by
    by_contra hne
    exact not_le_of_gt hord (analyticAt_tan_sq_of_cos_ne_zero hne).meromorphicOrderAt_nonneg
  rw [ht, hφ_norm p hp]
  exact norm_ge_sqrt_pi_div_two_of_cos_sq_eq_zero hcos0

/-- For the meromorphic function `f(z) = tan(z^2)` on `closedBall 0 1`, type-`(n, n)` rational
approximation converges superexponentially, whereas polynomial approximation converges
exponentially at exact rate `√(π / 2)`. -/
theorem fig2_tan_sq_unitDisk :
    let f : ℂ → ℂ := fun z ↦ Complex.tan (z ^ 2)
    IsSuperexpDecay (fun n ↦ ratBestError (closedBall 0 1) n f) ∧
    (∀ r, 1 < r → r < Real.sqrt (Real.pi / 2) → ∃ M > (0 : ℝ), ∀ n,
      polyBestError (closedBall 0 1) n f ≤ M * r ^ (-(n : ℤ))) ∧
    (∀ R, Real.sqrt (Real.pi / 2) < R → ¬ ∃ M > (0 : ℝ), ∀ n,
      polyBestError (closedBall 0 1) n f ≤ M * R ^ (-(n : ℤ))) := by
  intro f
  let D : Set ℂ := ball (0 : ℂ) 1
  let r₀ : ℝ := Real.sqrt (Real.pi / 2)
  have hr₀_gt : 1 < r₀ := one_lt_sqrt_pi_div_two
  have hD : TauCeti.IsJordanDomain D := TauCeti.isJordanDomain_ball 0 one_pos
  have hcl : closure D = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  have hDU : closure D ⊆ ball (0 : ℂ) r₀ := hcl ▸ closedBall_subset_ball hr₀_gt
  have hfU : AnalyticOnNhd ℂ f (ball (0 : ℂ) r₀) := fun z hz ↦ by
    apply analyticAt_tan_sq_of_cos_ne_zero
    intro h0
    have hle := norm_ge_sqrt_pi_div_two_of_cos_sq_eq_zero h0
    rw [mem_ball_zero_iff] at hz
    linarith
  have hf_mero : MeromorphicOn f (closure D)ᶜ := fun z _ ↦ by
    have heq : f = fun w ↦ Complex.sin (w ^ 2) / Complex.cos (w ^ 2) :=
      funext fun w ↦ Complex.tan_eq_sin_div_cos (x := w ^ 2)
    rw [heq]
    exact (analyticAt_sin.comp (analyticAt_id.pow 2)).meromorphicAt.fun_div
      (analyticAt_cos.comp (analyticAt_id.pow 2)).meromorphicAt
  let p₀ : ℂ := (r₀ : ℂ)
  have hp₀_mem : p₀ ∈ (closure D)ᶜ := by
    rw [hcl, mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact not_le_of_gt hr₀_gt
  have hp₀_ord_lt : meromorphicOrderAt f p₀ < 0 := by
    change meromorphicOrderAt (fun z : ℂ ↦ Complex.tan (z ^ 2)) (r₀ : ℂ) < 0
    rw [fig2_tan_sq_pole_order]
    exact WithTop.coe_lt_zero.mpr (by omega)
  have hpole : ∃ p ∈ (closure D)ᶜ, meromorphicOrderAt f p < 0 := ⟨p₀, hp₀_mem, hp₀_ord_lt⟩
  have hres := meromorphic_conformal_vs_superexp hD isOpen_ball hDU hfU hf_mero hpole
  have hρ_eq : sInf { t : ℝ | ∃ p ∈ (closure D)ᶜ, meromorphicOrderAt f p < 0 ∧
      t = ‖exteriorConformalMap D p‖ } = r₀ := fig2_tan_sq_sInf
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hres.1
    rwa [hcl] at h1
  · intro r hr1 hrr₀
    have h2 := hres.2.2.1 r hr1 (by rw [hρ_eq]; exact hrr₀)
    rwa [hcl] at h2
  · intro R hR
    have h3 := hres.2.2.2 R (by rw [hρ_eq]; exact hR)
    rwa [hcl] at h3

end RegimeII

/-! ### 3. Regime III & Figure 3: Essential Singularities and $f(z) = \exp(\tan(z^2))$ -/

section RegimeIII

private lemma cos_sq_zero_set_finite_inter (R : ℝ) :
    ({z : ℂ | Complex.cos (z ^ 2) = 0} ∩ closedBall (0 : ℂ) R).Finite := by
  let M : ℕ := Nat.ceil ((max R 0) ^ 2)
  let F : Finset ℂ := (Finset.Icc (-(M : ℤ)) M).biUnion fun k ↦
    {((2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2) ^ (1 / 2 : ℂ),
     -(((2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2) ^ (1 / 2 : ℂ))}
  refine F.finite_toSet.subset ?_
  rintro z ⟨hz_cos, hz_cb⟩
  rw [mem_closedBall_zero_iff] at hz_cb
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hz_cos
  have hnorm_sq : ‖z‖ ^ 2 = |(2 * (k : ℝ) + 1)| * (Real.pi / 2) := by
    have h1 : z ^ 2 = (((2 * (k : ℝ) + 1) * (Real.pi / 2) : ℝ) : ℂ) := by
      push_cast; rw [hk]; ring
    rw [← norm_pow, h1, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (div_pos Real.pi_pos two_pos)]
  have hk_abs : |(2 * (k : ℝ) + 1)| ≤ (max R 0) ^ 2 := by
    have hpi_gt : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hnorm_le : ‖z‖ ^ 2 ≤ (max R 0) ^ 2 := by
      have hzm : ‖z‖ ≤ max R 0 := hz_cb.trans (le_max_left R 0)
      exact pow_le_pow_left₀ (norm_nonneg z) hzm 2
    nlinarith [abs_nonneg (2 * (k : ℝ) + 1)]
  have hk_le_M : |k| ≤ (M : ℤ) := by
    have h1 : |(2 * (k : ℝ) + 1)| ≤ (M : ℝ) := hk_abs.trans (Nat.le_ceil _)
    have hk_int : |2 * k + 1| ≤ (M : ℤ) := by exact_mod_cast h1
    have hbd := abs_le.mp hk_int
    apply abs_le.mpr
    constructor <;> omega
  have hk_mem : k ∈ Finset.Icc (-(M : ℤ)) M := Finset.mem_Icc.mpr (abs_le.mp hk_le_M)
  let w : ℂ := ((2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2) ^ (1 / 2 : ℂ)
  have hw_sq : w ^ 2 = z ^ 2 := by
    have hhalf : (1 / 2 : ℂ) = (2⁻¹ : ℂ) := one_div 2
    dsimp [w]
    rw [hhalf, cpow_ofNat_inv_pow _ 2, ← hk]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw_sq with hzw | hzw
  · exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨k, hk_mem, by
      simp [w, hzw.symm]⟩)
  · have hzw' : z = -w := by rw [hzw, neg_neg]
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨k, hk_mem, by
      simp [w, hzw']⟩)

private lemma exists_isolated_ball_cos_sq (a : ℂ) :
    ∃ ρ > (0 : ℝ), ball a ρ \ {a} ⊆ {z : ℂ | Complex.cos (z ^ 2) = 0}ᶜ := by
  let S : Set ℂ := {z : ℂ | Complex.cos (z ^ 2) = 0}
  let T : Finset ℂ := (cos_sq_zero_set_finite_inter (‖a‖ + 1)).toFinset.erase a
  let U : Finset ℂ := insert (a + 1) T
  let ρ : ℝ := U.inf' (Finset.insert_nonempty _ _) (fun b ↦ ‖b - a‖)
  have hρ_pos : 0 < ρ := by
    rw [Finset.lt_inf'_iff]
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hbT
    · simp
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hbT))
  have hρ_le_one : ρ ≤ 1 :=
    (Finset.inf'_le (fun b ↦ ‖b - a‖) (Finset.mem_insert_self _ _)).trans_eq (by simp)
  refine ⟨ρ, hρ_pos, fun z hz hzS ↦ ?_⟩
  have hz_ball : ‖z - a‖ < ρ := mem_ball_iff_norm.mp hz.1
  have hz_cb : z ∈ closedBall (0 : ℂ) (‖a‖ + 1) := by
    rw [mem_closedBall_zero_iff]
    calc
      ‖z‖ = ‖a + (z - a)‖ := by ring_nf
      _ ≤ ‖a‖ + ‖z - a‖ := norm_add_le _ _
      _ ≤ ‖a‖ + 1 := by linarith
  have hzT : z ∈ T := Finset.mem_erase.mpr
    ⟨hz.2, (Set.Finite.mem_toFinset _).mpr ⟨hzS, hz_cb⟩⟩
  have hle : ρ ≤ ‖z - a‖ := Finset.inf'_le (fun b ↦ ‖b - a‖) (Finset.mem_insert_of_mem hzT)
  exact not_lt_of_ge hle hz_ball

private lemma isConnected_punctured_ball (a : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsConnected (ball a ρ \ {a}) := by
  let g : ℝ × ℝ → ℂ := fun p ↦ a + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)
  have himg : g '' (Ioo (0 : ℝ) ρ ×ˢ (univ : Set ℝ)) = ball a ρ \ {a} := by
    ext z
    simp only [mem_image, mem_prod, mem_Ioo, mem_univ, and_true, Set.mem_sdiff]
    constructor
    · rintro ⟨⟨r, θ⟩, ⟨hr0, hrρ⟩, rfl⟩
      have hnorm : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      refine ⟨?_, ?_⟩
      · rw [mem_ball_iff_norm, add_sub_cancel_left, hnorm]
        exact hrρ
      · intro h0
        have hmul0 : (r : ℂ) * Complex.exp ((θ : ℂ) * I) = 0 := by simpa [g] using h0
        have hnorm0 := congrArg norm hmul0
        rw [hnorm, norm_zero] at hnorm0
        linarith
    · rintro ⟨hzρ, hza⟩
      rw [mem_ball_iff_norm] at hzρ
      rw [mem_singleton_iff] at hza
      refine ⟨(‖z - a‖, Complex.arg (z - a)),
        ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hza), hzρ⟩, ?_⟩
      dsimp only [g]
      rw [Complex.norm_mul_exp_arg_mul_I (z - a), add_sub_cancel]
  rw [← himg]
  have hIoo : IsConnected (Ioo (0 : ℝ) ρ) :=
    ⟨⟨ρ / 2, half_pos hρ, half_lt_self hρ⟩, (convex_Ioo 0 ρ).isPreconnected⟩
  exact (hIoo.prod isConnected_univ).image g (by fun_prop : Continuous g).continuousOn

private lemma isPreconnected_sdiff_of_exists_isolated {Ω S : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hiso : ∀ a : ℂ, ∃ ρ > (0 : ℝ), ball a ρ \ {a} ⊆ Sᶜ) :
    IsPreconnected (Ω \ S) := by
  intro U V hUo hVo hUV hU hV
  by_contra h_empty
  have h_not_both : ∀ z ∈ Ω \ S, ¬ (z ∈ U ∧ z ∈ V) := fun z hz hUVz ↦ h_empty ⟨z, hz, hUVz⟩
  let U' : Set ℂ := U ∪ {a ∈ Ω ∩ S | ∃ ρ > (0 : ℝ), ball a ρ ⊆ Ω ∧ ball a ρ \ {a} ⊆ U}
  let V' : Set ℂ := V ∪ {a ∈ Ω ∩ S | ∃ ρ > (0 : ℝ), ball a ρ ⊆ Ω ∧ ball a ρ \ {a} ⊆ V}
  have open_ext : ∀ (W : Set ℂ), IsOpen W →
      IsOpen (W ∪ {a ∈ Ω ∩ S | ∃ ρ > (0 : ℝ), ball a ρ ⊆ Ω ∧ ball a ρ \ {a} ⊆ W}) := by
    intro W hWo
    rw [Metric.isOpen_iff]
    rintro x (hxW | ⟨hxOS, ρ, hρ, hρΩ, hρW⟩)
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWo x hxW
      exact ⟨ε, hε, hball.trans subset_union_left⟩
    · refine ⟨ρ, hρ, fun y hy ↦ (eq_or_ne y x).elim (fun h ↦ h ▸ Or.inr ⟨hxOS, ρ, hρ, hρΩ, hρW⟩)
        fun hne ↦ Or.inl (hρW ⟨hy, hne⟩)⟩
  have hΩ_sub : Ω ⊆ U' ∪ V' := fun a ha ↦ by
    by_cases haS : a ∈ S
    · obtain ⟨ρ₁, hρ₁, hballΩ⟩ := Metric.isOpen_iff.mp hΩo a ha
      obtain ⟨ρ₂, hρ₂, hballSc⟩ := hiso a
      let ρ : ℝ := min ρ₁ ρ₂
      have hρ_pos : 0 < ρ := lt_min hρ₁ hρ₂
      have hpunc_Ω : ball a ρ ⊆ Ω := (ball_subset_ball (min_le_left _ _)).trans hballΩ
      have hpunc_sub : ball a ρ \ {a} ⊆ Ω \ S := fun z hz ↦
        ⟨hpunc_Ω hz.1, hballSc ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩⟩
      by_cases hhitU : ((ball a ρ \ {a}) ∩ U).Nonempty
      · have hnotV : ¬ ((ball a ρ \ {a}) ∩ V).Nonempty := fun hhitV ↦ by
          obtain ⟨z, hzp, hzUV⟩ := (isConnected_punctured_ball a hρ_pos).isPreconnected U V hUo hVo
            (hpunc_sub.trans hUV) hhitU hhitV
          exact h_not_both z (hpunc_sub hzp) hzUV
        exact Or.inl (Or.inr ⟨⟨ha, haS⟩, ρ, hρ_pos, hpunc_Ω, fun z hz ↦
          (hUV (hpunc_sub hz)).elim id fun hzV ↦ False.elim (hnotV ⟨z, hz, hzV⟩)⟩)
      · exact Or.inr (Or.inr ⟨⟨ha, haS⟩, ρ, hρ_pos, hpunc_Ω, fun z hz ↦
          (hUV (hpunc_sub hz)).elim (fun hzU ↦ False.elim (hhitU ⟨z, hz, hzU⟩)) id⟩)
    · exact (hUV ⟨ha, haS⟩).elim (fun h ↦ Or.inl (Or.inl h)) (fun h ↦ Or.inr (Or.inl h))
  obtain ⟨a, haΩ, haU', haV'⟩ := hΩc U' V' (open_ext U hUo) (open_ext V hVo) hΩ_sub
    (let ⟨x, hx, hxU⟩ := hU; ⟨x, hx.1, Or.inl hxU⟩)
    (let ⟨x, hx, hxV⟩ := hV; ⟨x, hx.1, Or.inl hxV⟩)
  have ex_punc : ∀ (W : Set ℂ), IsOpen W →
      a ∈ W ∪ {a ∈ Ω ∩ S | ∃ ρ > (0 : ℝ), ball a ρ ⊆ Ω ∧ ball a ρ \ {a} ⊆ W} →
      ∃ ρ > (0 : ℝ), ball a ρ ⊆ Ω ∧ ball a ρ \ {a} ⊆ W := by
    intro W hWo haW
    rcases haW with hW | ⟨_, ρ, hρ, hρΩ, hρW⟩
    · obtain ⟨ρ₁, hρ₁, hballΩ⟩ := Metric.isOpen_iff.mp hΩo a haΩ
      obtain ⟨ρ₂, hρ₂, hballW⟩ := Metric.isOpen_iff.mp hWo a hW
      exact ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, (ball_subset_ball (min_le_left _ _)).trans hballΩ,
        fun _ hz ↦ hballW (ball_subset_ball (min_le_right _ _) hz.1)⟩
    · exact ⟨ρ, hρ, hρΩ, hρW⟩
  obtain ⟨ρ₁, hρ₁, hballΩ, hballU⟩ := ex_punc U hUo haU'
  obtain ⟨ρ₂, hρ₂, _, hballV⟩ := ex_punc V hVo haV'
  obtain ⟨ρ₃, hρ₃, hballSc⟩ := hiso a
  let r : ℝ := min ρ₁ (min ρ₂ ρ₃)
  have hr : 0 < r := lt_min hρ₁ (lt_min hρ₂ hρ₃)
  let w : ℂ := a + ((r / 2 : ℝ) : ℂ)
  have hw_norm : ‖w - a‖ = r / 2 := by
    rw [show w - a = ((r / 2 : ℝ) : ℂ) by dsimp [w]; ring, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hr).le]
  have hw_ne : w ≠ a := fun h0 ↦ by rw [h0, sub_self, norm_zero] at hw_norm; linarith
  have hw_r : w ∈ ball a r := by rw [mem_ball_iff_norm, hw_norm]; linarith
  exact h_not_both w
    ⟨hballΩ (ball_subset_ball (min_le_left _ _) hw_r),
      hballSc ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hw_r, hw_ne⟩⟩
    ⟨hballU ⟨ball_subset_ball (min_le_left _ _) hw_r, hw_ne⟩,
      hballV ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hw_r, hw_ne⟩⟩

/-- For `f(z) = exp(tan(z^2))` on `closedBall 0 1`, despite essential singularities outside the
disk, type-`(n, n)` rational approximation still converges superexponentially, while polynomial
approximation converges exponentially at exact rate `√(π / 2)`. -/
theorem fig3_exp_tan_sq_unitDisk :
    let f : ℂ → ℂ := fun z ↦ Complex.exp (Complex.tan (z ^ 2))
    IsSuperexpDecay (fun n ↦ ratBestError (closedBall 0 1) n f) ∧
    (∀ r, 1 < r → r < Real.sqrt (Real.pi / 2) → ∃ M > (0 : ℝ), ∀ n,
      polyBestError (closedBall 0 1) n f ≤ M * r ^ (-(n : ℤ))) ∧
    (∀ R, Real.sqrt (Real.pi / 2) < R → ¬ ∃ M > (0 : ℝ), ∀ n,
      polyBestError (closedBall 0 1) n f ≤ M * R ^ (-(n : ℤ))) := by
  intro f
  let S : Set ℂ := {z : ℂ | Complex.cos (z ^ 2) = 0}
  let r₀ : ℝ := Real.sqrt (Real.pi / 2)
  have hr₀_gt : 1 < r₀ := one_lt_sqrt_pi_div_two
  have hS_fin : ∀ R : ℝ, (S ∩ closedBall (0 : ℂ) R).Finite := cos_sq_zero_set_finite_inter
  have hS_disj : Disjoint S (closedBall (0 : ℂ) 1) := by
    rw [disjoint_left]
    intro z hzS hz_cb
    rw [mem_closedBall_zero_iff] at hz_cb
    linarith [norm_ge_sqrt_pi_div_two_of_cos_sq_eq_zero hzS]
  have hfS : AnalyticOnNhd ℂ f Sᶜ := fun z hz ↦ (analyticAt_tan_sq_of_cos_ne_zero hz).cexp
  have hball_sub : ball (0 : ℂ) r₀ ⊆ Sᶜ := fun z hz hzS ↦ by
    rw [mem_ball_zero_iff] at hz
    linarith [norm_ge_sqrt_pi_div_two_of_cos_sq_eq_zero hzS]
  have hfU : AnalyticOnNhd ℂ f (ball (0 : ℂ) r₀) := hfS.mono hball_sub
  have hrat : IsSuperexpDecay (fun n ↦ ratBestError (closedBall 0 1) n f) :=
    ratBestError_isSuperexpDecay_of_discrete_singularities (isCompact_closedBall 0 1)
      isOpen_ball (closedBall_subset_ball hr₀_gt) hS_fin hS_disj hfU hfS
  let D : Set ℂ := ball (0 : ℂ) 1
  have hD : TauCeti.IsJordanDomain D := TauCeti.isJordanDomain_ball 0 one_pos
  have hcl : closure D = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  have hpoly_ub : ∀ r, 1 < r → r < r₀ → ∃ M > (0 : ℝ), ∀ n,
      polyBestError (closedBall 0 1) n f ≤ M * r ^ (-(n : ℤ)) := fun r hr1 hrr₀ ↦ by
    have hf_jld : AnalyticOnNhd ℂ f (jordanLevelDomain D r₀) := by
      rwa [jordanLevelDomain_ball one_pos hr₀_gt, one_mul]
    simpa [hcl] using polyBestError_le_geometric_of_jordanLevel hD hr₀_gt hf_jld r hr1 hrr₀
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro a ha
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := exists_isolated_ball_cos_sq a
    refine ⟨ρ, hρ_pos, fun z hz ↦ ?_⟩
    rcases eq_or_ne z a with rfl | hza
    · exact ha
    · exact hρ_sub ⟨hz, hza⟩
  have hpoly_lb : ∀ R, r₀ < R → ¬ ∃ M > (0 : ℝ), ∀ n,
      polyBestError (closedBall 0 1) n f ≤ M * R ^ (-(n : ℤ)) := by
    let z₀ : ℂ := (r₀ : ℂ)
    have hz₀_mem : z₀ ∈ (closure D)ᶜ := by
      rw [hcl, mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact not_le_of_gt hr₀_gt
    have hz₀_S : z₀ ∈ S := by
      change Complex.cos (z₀ ^ 2) = 0
      rw [show z₀ ^ 2 = ((Real.pi / 2 : ℝ) : ℂ) by
        dsimp [z₀, r₀]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)],
        ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
    have hφ_z₀ : ‖exteriorConformalMap D z₀‖ = r₀ := by
      rw [exteriorConformalMap_ball (c := (0 : ℂ)) one_pos
        (compl_subset_compl.mpr subset_closure hz₀_mem)]
      simp [z₀, r₀, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hf_cont : ContinuousOn f (closure D) :=
      hfU.continuousOn.mono (hcl ▸ closedBall_subset_ball hr₀_gt)
    have hno : ∀ (Ω : Set ℂ), IsOpen Ω → IsConnected Ω → D ⊆ Ω → z₀ ∈ Ω →
        ¬ ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g Ω ∧ EqOn g f D := by
      rintro Ω hΩo hΩc hDΩ hz₀Ω ⟨g, hg_an, hg_eq⟩
      have hpre : IsPreconnected (Ω \ S) :=
        isPreconnected_sdiff_of_exists_isolated hΩo hΩc.isPreconnected exists_isolated_ball_cos_sq
      have h0_mem : (0 : ℂ) ∈ Ω \ S := by
        refine ⟨hDΩ (mem_ball_self one_pos), fun h0S ↦ ?_⟩
        have h0_cb : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
        exact disjoint_left.mp hS_disj h0S h0_cb
      have heq_on : EqOn g f (Ω \ S) :=
        (hg_an.mono sdiff_subset).eqOn_of_preconnected_of_eventuallyEq
          (hfS.mono fun _ h ↦ h.2) hpre h0_mem
          (Filter.eventually_of_mem
            ((isOpen_ball.inter hS_closed.isOpen_compl).mem_nhds
              ⟨mem_ball_self one_pos, h0_mem.2⟩)
            fun w hw ↦ hg_eq hw.1)
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hΩo z₀ hz₀Ω
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := exists_isolated_ball_cos_sq z₀
      have hev_eq : ∀ᶠ x : ℝ in 𝓝[<] r₀, ‖g (x : ℂ)‖ = Real.exp (Real.tan (x ^ 2)) := by
        have hlt_mem : Set.Ioo (r₀ - min δ ρ) r₀ ∈ 𝓝[<] r₀ :=
          Ioo_mem_nhdsLT (sub_lt_self r₀ (lt_min hδ_pos hρ_pos))
        filter_upwards [self_mem_nhdsWithin, hlt_mem] with x hx_lt hx_Ioo
        have hx_ne : (x : ℂ) ≠ z₀ := Complex.ofReal_inj.ne.mpr (ne_of_lt hx_lt)
        have hx_dist : dist (x : ℂ) z₀ < min δ ρ := by
          rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_neg (sub_neg.mpr hx_Ioo.2)]
          linarith [hx_Ioo.1]
        have hx_mem : (x : ℂ) ∈ Ω \ S :=
          ⟨hδ_ball (mem_ball.mpr (hx_dist.trans_le (min_le_left _ _))),
            hρ_sub ⟨mem_ball.mpr (hx_dist.trans_le (min_le_right _ _)), hx_ne⟩⟩
        rw [heq_on hx_mem]
        change ‖Complex.exp (Complex.tan ((x : ℂ) ^ 2))‖ = Real.exp (Real.tan (x ^ 2))
        rw [← Complex.ofReal_pow, ← Complex.ofReal_tan, ← Complex.ofReal_exp,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have htend_atTop : Tendsto (fun x : ℝ ↦ ‖g (x : ℂ)‖) (𝓝[<] r₀) atTop := by
        have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[<] r₀) (𝓝[<] (Real.pi / 2)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hlim : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝 r₀) (𝓝 (r₀ ^ 2)) :=
              (continuous_pow 2).tendsto r₀
            rw [show r₀ ^ 2 = Real.pi / 2 from Real.sq_sqrt (by positivity)] at hlim
            exact hlim.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < r₀)] with x hx
            change x ^ 2 < Real.pi / 2
            have hsq_lt : x ^ 2 < r₀ ^ 2 := sq_lt_sq' (by linarith [hx.1]) hx.2
            rwa [Real.sq_sqrt (by positivity)] at hsq_lt
        exact (Real.tendsto_exp_atTop.comp (Real.tendsto_tan_pi_div_two.comp hsq)).congr'
          (hev_eq.mono fun _ h ↦ h.symm)
      have htend_nhds : Tendsto (fun x : ℝ ↦ ‖g (x : ℂ)‖) (𝓝[<] r₀) (𝓝 ‖g z₀‖) :=
        ((hg_an z₀ hz₀Ω).continuousAt.norm.comp_of_eq
          Complex.continuous_ofReal.continuousAt rfl).tendsto.mono_left nhdsWithin_le_nhds
      exact not_tendsto_nhds_of_tendsto_atTop htend_atTop _ htend_nhds
    intro R hR
    rw [← hcl]
    exact not_polyBestError_decay_faster_than_pole hD hz₀_mem hf_cont hno R (hφ_z₀ ▸ hR)
  exact ⟨hrat, hpoly_ub, hpoly_lb⟩

end RegimeIII

/-! ### 4. Regime IV & Figure 4: Two Branch Points and $f(z) = \sqrt{(1.5 - z)(1.5 i - z)}$ -/

section RegimeIV

private lemma norm_le_one_sub_three_halves_sq_props {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    let w₁ : ℂ := 3 / 2 - z
    let w₂ : ℂ := 3 / 2 + I * z
    0 < w₁.re ∧ |w₁.im| < w₁.re ∧ 0 < w₂.re ∧ |w₂.im| < w₂.re ∧
      0 < ((3 / 2 - z) * ((3 / 2 : ℂ) * I - z)).im := by
  intro w₁ w₂
  rw [mem_closedBall_zero_iff] at hz
  have hnormSq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h1 := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, ← sq, ← sq] at h1
    nlinarith [norm_nonneg z]
  have hw₁_re_eq : w₁.re = 3 / 2 - z.re := by change (3 / 2 : ℂ).re - z.re = _; norm_num
  have hw₁_im_eq : w₁.im = -z.im := by change (3 / 2 : ℂ).im - z.im = _; norm_num
  have hw₂_re_eq : w₂.re = 3 / 2 - z.im := by
    change (3 / 2 : ℂ).re + (I * z).re = _; rw [Complex.I_mul_re]; norm_num; ring
  have hw₂_im_eq : w₂.im = z.re := by
    change (3 / 2 : ℂ).im + (I * z).im = _; rw [Complex.I_mul_im]; norm_num
  have hw₁_re : 0 < w₁.re := by
    have hz_re : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
    rw [hw₁_re_eq]; linarith
  have hw₁_abs : |w₁.im| < w₁.re := by
    rw [← sq_lt_sq₀ (abs_nonneg _) hw₁_re.le, sq_abs, hw₁_re_eq, hw₁_im_eq]
    nlinarith [sq_nonneg (z.re - 3 / 4)]
  have hw₂_re : 0 < w₂.re := by
    have hz_im : z.im ≤ 1 := (Complex.im_le_norm z).trans hz
    rw [hw₂_re_eq]; linarith
  have hw₂_abs : |w₂.im| < w₂.re := by
    rw [← sq_lt_sq₀ (abs_nonneg _) hw₂_re.le, sq_abs, hw₂_re_eq, hw₂_im_eq]
    nlinarith [sq_nonneg (z.im - 3 / 4)]
  have him_pos : 0 < ((3 / 2 - z) * ((3 / 2 : ℂ) * I - z)).im := by
    have hfac : (3 / 2 - z) * ((3 / 2 : ℂ) * I - z) = I * (w₁ * w₂) := by
      dsimp [w₁, w₂]; ring_nf; rw [I_sq]; ring
    rw [hfac, Complex.I_mul_im, Complex.mul_re]
    have hmul_abs : |w₁.im * w₂.im| < w₁.re * w₂.re := by
      rw [abs_mul]; exact mul_lt_mul'' hw₁_abs hw₂_abs (abs_nonneg _) (abs_nonneg _)
    linarith [le_abs_self (w₁.im * w₂.im)]
  exact ⟨hw₁_re, hw₁_abs, hw₂_re, hw₂_abs, him_pos⟩

private lemma two_branch_factor_eq_on_closedBall :
    EqOn (fun z : ℂ ↦ ((3 / 2 - z) * ((3 / 2 : ℂ) * I - z)) ^ (1 / 2 : ℂ))
      (fun z : ℂ ↦ (3 / 2 - z) ^ (1 / 2 : ℂ) * ((3 / 2 : ℂ) * I - z) ^ (1 / 2 : ℂ))
      (closedBall (0 : ℂ) 1) := by
  intro z hz
  obtain ⟨hw₁_re, hw₁_abs, hw₂_re, hw₂_abs, him_pos⟩ := norm_le_one_sub_three_halves_sq_props hz
  have hhalf : (1 / 2 : ℂ) = (2⁻¹ : ℂ) := one_div 2
  have hsqrt_re : ∀ w ∈ slitPlane, 0 < (w ^ (1 / 2 : ℂ)).re := fun w hw ↦ by
    have h := (Complex.sqrt_re_pos_iff w).mpr hw
    change 0 < (w ^ (2⁻¹ : ℂ)).re at h; rwa [hhalf]
  have hsq_re_im : ∀ c : ℂ, (c ^ 2).re = c.re ^ 2 - c.im ^ 2 ∧ (c ^ 2).im = 2 * c.re * c.im :=
    fun c ↦ ⟨by simp [sq, Complex.mul_re], by simp [sq, Complex.mul_im]; ring⟩
  let lhs : ℂ := ((3 / 2 - z) * ((3 / 2 : ℂ) * I - z)) ^ (1 / 2 : ℂ)
  let a : ℂ := (3 / 2 - z) ^ (1 / 2 : ℂ)
  let b : ℂ := ((3 / 2 : ℂ) * I - z) ^ (1 / 2 : ℂ)
  have him2 : 0 < ((3 / 2 : ℂ) * I - z).im := by
    have : ((3 / 2 : ℂ) * I - z).im = (3 / 2 + I * z).re := by simp; ring
    linarith
  have hlhs_re : 0 < lhs.re := hsqrt_re _ (mem_slitPlane_iff.mpr (Or.inr him_pos.ne'))
  have ha_sq : a ^ 2 = 3 / 2 - z := by dsimp [a]; rw [hhalf]; exact cpow_ofNat_inv_pow _ 2
  have hb_sq : b ^ 2 = (3 / 2 : ℂ) * I - z := by dsimp [b]; rw [hhalf]; exact cpow_ofNat_inv_pow _ 2
  have ha_re : 0 < a.re := hsqrt_re _ (mem_slitPlane_iff.mpr (Or.inl hw₁_re))
  have hb_re : 0 < b.re := hsqrt_re _ (mem_slitPlane_iff.mpr (Or.inr him2.ne'))
  obtain ⟨ha_re_eq, ha_im_eq⟩ := hsq_re_im a
  obtain ⟨hb_re_eq, hb_im_eq⟩ := hsq_re_im b
  rw [ha_sq] at ha_re_eq ha_im_eq
  rw [hb_sq] at hb_re_eq hb_im_eq
  have hb_im : 0 < b.im := by nlinarith
  have ha_abs_lt : 2 * a.re * |a.im| < a.re ^ 2 - a.im ^ 2 := by
    rw [← ha_re_eq, mul_assoc, ← abs_of_pos ha_re, ← abs_two, ← abs_mul, ← abs_mul,
      ← mul_assoc, ← ha_im_eq]
    exact hw₁_abs
  have ha_im_lt : |a.im| < a.re := by
    have hsq_lt : a.im ^ 2 < a.re ^ 2 := by
      have hpos : 0 ≤ 2 * a.re * |a.im| := by positivity
      linarith
    rwa [← sq_lt_sq₀ (abs_nonneg _) ha_re.le, sq_abs]
  have hb_im_lt : b.im ^ 2 - b.re ^ 2 < 2 * b.re * b.im := by
    have hre_neg : -((3 / 2 : ℂ) * I - z).re = (3 / 2 + I * z).im := by simp
    have h1 : |((3 / 2 : ℂ) * I - z).re| < ((3 / 2 : ℂ) * I - z).im := by
      have him2' : ((3 / 2 : ℂ) * I - z).im = (3 / 2 + I * z).re := by simp; ring
      rw [← abs_neg, hre_neg, him2']; exact hw₂_abs
    linarith [(neg_le_abs _).trans_lt h1]
  have hab_re : 0 < (a * b).re := by
    rw [Complex.mul_re]
    by_cases hai : a.im ≤ 0
    · nlinarith
    · push Not at hai; rw [abs_of_pos hai] at ha_abs_lt ha_im_lt
      by_cases hbi : b.im ≤ b.re
      · nlinarith
      · push Not at hbi
        have h1 : 2 * a.im ^ 2 < (a.re - a.im) ^ 2 := by linarith
        have h2 : (b.im - b.re) ^ 2 < 2 * b.re ^ 2 := by linarith
        have h3 : (a.im * (b.im - b.re)) ^ 2 < (b.re * (a.re - a.im)) ^ 2 := by
          nlinarith [sq_nonneg (a.im * (b.im - b.re)), sq_nonneg (b.re * (a.re - a.im))]
        have h4 := lt_of_pow_lt_pow_left₀ 2 (by positivity) h3
        linarith
  have hsq_eq : lhs ^ 2 = (a * b) ^ 2 := by
    dsimp [lhs]; rw [hhalf, cpow_ofNat_inv_pow _ 2, mul_pow, ha_sq, hb_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | heq
  · exact heq
  · have hre_neg : lhs.re = -(a * b).re := by rw [heq, neg_re]
    linarith

private noncomputable def fig4Center (j : ℕ) : ℂ :=
  (1 / 2 : ℂ) * exp ((Real.pi / 4 : ℝ) * I) ^ j

private noncomputable def fig4W (k : Fin 10) : ℂ :=
  if k = 0 then 0 else (3 / 2 : ℂ) - fig4Center (k.val - 1)

private noncomputable def fig4Delta (k : Fin 10) : ℝ :=
  if k = 0 then 1 else 1 / 20

private noncomputable def fig4Mid (k : Fin 10) : ℝ :=
  if k = 0 then 11 / 8 else 9 / 20

private noncomputable def fig4Disk (k : Fin 10) : ℝ :=
  if k = 0 then 23 / 16 else 19 / 40

private noncomputable def fig4Sqrt (k : Fin 10) (z : ℂ) : ℂ :=
  if k = 0 then (3 / 2 - z) ^ (1 / 2 : ℂ)
  else (Real.sqrt 2 : ℂ)⁻¹ * exp ((Real.pi / 8 : ℝ) * I) ^ (k.val - 1) *
    ((3 / 2 - z) / fig4Center (k.val - 1)) ^ (1 / 2 : ℂ)

private noncomputable def fig4Branch (k : Fin 10) (z : ℂ) : ℂ :=
  fig4Sqrt k z * ((3 / 2 : ℂ) * I - z) ^ (1 / 2 : ℂ)

private lemma norm_fig4Center (j : ℕ) : ‖fig4Center j‖ = 1 / 2 := by
  dsimp [fig4Center]
  rw [norm_mul, norm_pow, norm_exp_ofReal_mul_I, one_pow, mul_one,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]

private lemma fig4Center_ne_zero (j : ℕ) : fig4Center j ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_fig4Center]; norm_num)

private lemma fig4_radii (k : Fin 10) :
    0 < fig4Delta k ∧ fig4Delta k < fig4Mid k ∧ fig4Mid k < fig4Disk k := by
  by_cases hk : k = 0 <;> simp [fig4Delta, fig4Mid, fig4Disk, hk] <;> norm_num

private lemma fig4_slit_second {k : Fin 10} {z : ℂ} (hz : z ∈ ball (fig4W k) (fig4Disk k)) :
    ((3 / 2 : ℂ) * I - z) ∈ slitPlane := by
  refine mem_slitPlane_iff.mpr (Or.inr ?_)
  have him_lt : z.im < 3 / 2 := by
    by_cases hk : k = 0
    · have hz1 : ‖z‖ < 23 / 16 := by simpa [fig4W, fig4Disk, hk, mem_ball_zero_iff] using hz
      exact (Complex.im_le_norm z).trans_lt (hz1.trans (by norm_num))
    · rw [mem_ball_iff_norm] at hz
      have hz1 : ‖z - ((3 / 2 : ℂ) - fig4Center (k.val - 1))‖ < 19 / 40 := by
        simpa [fig4W, fig4Disk, hk] using hz
      have htri : ‖z - 3 / 2‖ < 39 / 40 := by
        have hadd : z - 3 / 2 = (z - ((3 / 2 : ℂ) - fig4Center (k.val - 1))) -
            fig4Center (k.val - 1) := by ring
        rw [hadd]
        have hle := norm_sub_le (z - ((3 / 2 : ℂ) - fig4Center (k.val - 1)))
          (fig4Center (k.val - 1))
        rw [norm_fig4Center] at hle
        linarith
      have him2 : z.im = (z - 3 / 2).im := by simp
      rw [him2]
      exact (Complex.im_le_norm _).trans_lt (htri.trans (by norm_num))
  have him_pos : 0 < ((3 / 2 : ℂ) * I - z).im := by simp; linarith
  exact him_pos.ne'

private lemma fig4_slit_first (k : Fin 10) {z : ℂ} (hz : z ∈ ball (fig4W k) (fig4Disk k)) :
    (k = 0 → (3 / 2 - z) ∈ slitPlane) ∧
    (k ≠ 0 → (3 / 2 - z) / fig4Center (k.val - 1) ∈ slitPlane) := by
  constructor
  · intro hk
    rw [mem_ball_iff_norm] at hz
    have hz' : ‖z‖ < 23 / 16 := by simpa [fig4W, fig4Disk, hk] using hz
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have hre : z.re ≤ ‖z‖ := re_le_norm z
    have h32 : ((3 / 2 : ℂ) - z).re = 3 / 2 - z.re := by simp
    linarith
  · intro hk
    rw [mem_ball_iff_norm] at hz
    have hz' : ‖(3 / 2 - z) - fig4Center (k.val - 1)‖ < 19 / 40 := by
      have h : ‖z - ((3 / 2 : ℂ) - fig4Center (k.val - 1))‖ < 19 / 40 := by
        simpa [fig4W, fig4Disk, hk] using hz
      rwa [show z - ((3 / 2 : ℂ) - fig4Center (k.val - 1)) =
          -((3 / 2 - z) - fig4Center (k.val - 1)) by ring, norm_neg] at h
    have hlt_norm : ‖(3 / 2 - z) - fig4Center (k.val - 1)‖ < ‖fig4Center (k.val - 1)‖ := by
      rw [norm_fig4Center]; linarith
    have hdiv_eq : (3 / 2 - z) / fig4Center (k.val - 1) =
        1 + ((3 / 2 - z) - fig4Center (k.val - 1)) / fig4Center (k.val - 1) := by
      field_simp [fig4Center_ne_zero (k.val - 1)]
      ring
    rw [hdiv_eq]
    exact TauCeti.one_add_div_mem_slitPlane hlt_norm

private lemma fig4Sqrt_diff (k : Fin 10) :
    DifferentiableOn ℂ (fig4Sqrt k) (ball (fig4W k) (fig4Disk k)) := by
  by_cases hk : k = 0
  · exact ((differentiableOn_const (3 / 2 : ℂ) |>.sub differentiableOn_id).cpow_const
      (c := (1 / 2 : ℂ)) fun z hz ↦ (fig4_slit_first k hz).1 hk).congr
      fun z _ ↦ by simp [fig4Sqrt, hk]
  · have hfc : DifferentiableOn ℂ
        (fun z : ℂ ↦ (Real.sqrt 2 : ℂ)⁻¹ * exp ((Real.pi / 8 : ℝ) * I) ^ (k.val - 1) *
          ((3 / 2 - z) / fig4Center (k.val - 1)) ^ (1 / 2 : ℂ))
        (ball (fig4W k) (fig4Disk k)) :=
      (((differentiableOn_const (3 / 2 : ℂ) |>.sub differentiableOn_id).div_const
        (fig4Center (k.val - 1))).cpow_const (c := (1 / 2 : ℂ)) fun z hz ↦
        (fig4_slit_first k hz).2 hk).const_mul _
    exact hfc.congr fun z _ ↦ by simp [fig4Sqrt, hk]

private lemma fig4Branch_diff (k : Fin 10) :
    DifferentiableOn ℂ (fig4Branch k) (ball (fig4W k) (fig4Disk k)) :=
  (fig4Sqrt_diff k).mul
    ((differentiableOn_const ((3 / 2 : ℂ) * I) |>.sub differentiableOn_id).cpow_const
      (c := (1 / 2 : ℂ)) fun _ hz ↦ fig4_slit_second hz)

private lemma fig4_step_sub (k : Fin 9) :
    closedBall (fig4W k.succ) (fig4Delta k.succ) ⊆
      ball (fig4W k.castSucc) (fig4Mid k.castSucc) := by
  intro z hz
  rw [mem_closedBall_iff_norm] at hz
  rw [mem_ball_iff_norm]
  by_cases hk : k = 0
  · have hk1 : k.succ ≠ 0 := Fin.succ_ne_zero k
    have hk0 : k.castSucc = 0 := by simp [hk]
    have hc0 : fig4Center (k.succ.val - 1) = 1 / 2 := by simp [hk, fig4Center]
    have hz1 : ‖z - 1‖ ≤ 1 / 20 := by
      have h := hz
      simp only [fig4W, fig4Delta, hk1, ↓reduceIte, hc0] at h
      rwa [show (3 / 2 : ℂ) - 1 / 2 = 1 by norm_num] at h
    simp only [fig4W, fig4Mid, hk0, ↓reduceIte, sub_zero]
    have htri : ‖z‖ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (z - 1) 1
    rw [norm_one] at htri
    linarith
  · have hsucc_ne : k.succ ≠ 0 := Fin.succ_ne_zero k
    have hcast_ne : k.castSucc ≠ 0 := fun heq ↦
      hk (Fin.ext (by simpa using congrArg Fin.val heq))
    have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk)
    have hz_succ : ‖z - ((3 / 2 : ℂ) - fig4Center k.val)‖ ≤ 1 / 20 := by
      simpa [fig4W, fig4Delta, hsucc_ne] using hz
    have hω_norm : ‖exp ((Real.pi / 4 : ℝ) * I) - 1‖ < 4 / 5 := by
      have hω_rect : exp ((Real.pi / 4 : ℝ) * I) =
          (Real.sqrt 2 / 2 : ℝ) + (Real.sqrt 2 / 2 : ℝ) * I := by
        rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hsq_lt : ‖exp ((Real.pi / 4 : ℝ) * I) - 1‖ ^ 2 < (4 / 5 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, hω_rect]
        simp only [Complex.normSq_apply, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero,
          ofReal_im, I_im, sub_zero, add_zero, one_re, sub_im, add_im, mul_im, mul_one, zero_add,
          one_im]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        have hsqrt_gt : (141 / 100 : ℝ) < Real.sqrt 2 := by
          rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two]
          norm_num
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq_lt
    have hstep_k : ‖fig4Center k.val - fig4Center (k.val - 1)‖ < 2 / 5 := by
      have hfac : fig4Center k.val - fig4Center (k.val - 1) =
          fig4Center (k.val - 1) * (exp ((Real.pi / 4 : ℝ) * I) - 1) := by
        dsimp [fig4Center]
        conv_lhs => lhs; rw [show k.val = (k.val - 1) + 1 by omega, pow_succ]
        ring
      rw [hfac, norm_mul, norm_fig4Center]
      linarith
    simp only [fig4W, fig4Mid, hcast_ne, ↓reduceIte, Fin.val_castSucc]
    have htri : ‖z - ((3 / 2 : ℂ) - fig4Center (k.val - 1))‖ ≤
        ‖z - ((3 / 2 : ℂ) - fig4Center k.val)‖ +
          ‖fig4Center k.val - fig4Center (k.val - 1)‖ := by
      rw [show z - ((3 / 2 : ℂ) - fig4Center (k.val - 1)) =
        (z - ((3 / 2 : ℂ) - fig4Center k.val)) - (fig4Center k.val - fig4Center (k.val - 1)) by
        ring]
      exact norm_sub_le _ _
    linarith

private lemma fig4Sqrt_sq (k : Fin 10) (z : ℂ) : fig4Sqrt k z ^ 2 = 3 / 2 - z := by
  have hhalf : (1 / 2 : ℂ) = (2⁻¹ : ℂ) := one_div 2
  by_cases hk : k = 0
  · simp [fig4Sqrt, hk, hhalf, cpow_ofNat_inv_pow]
  · dsimp [fig4Sqrt]
    rw [ite_eq_right hk, mul_pow, mul_pow, hhalf, cpow_ofNat_inv_pow _ 2]
    have hsq2 : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = (1 / 2 : ℂ) := by
      rw [inv_pow, ← ofReal_pow, Real.sq_sqrt zero_le_two]
      norm_num
    have hζ_sq : exp ((Real.pi / 8 : ℝ) * I) ^ 2 = exp ((Real.pi / 4 : ℝ) * I) := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    have hpow_swap : (exp ((Real.pi / 8 : ℝ) * I) ^ (k.val - 1)) ^ 2 =
        exp ((Real.pi / 4 : ℝ) * I) ^ (k.val - 1) := by
      rw [← pow_mul, mul_comm (k.val - 1) 2, pow_mul, hζ_sq]
    have hω_ne : exp ((Real.pi / 4 : ℝ) * I) ^ (k.val - 1) ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
    rw [hsq2, hpow_swap]
    dsimp [fig4Center]
    field_simp [hω_ne]

private lemma eqOn_of_sq_eq_on_closedBall {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall c r)) (hg : ContinuousOn g (closedBall c r))
    (hsq : ∀ z ∈ closedBall c r, f z ^ 2 = g z ^ 2 ∧ g z ≠ 0) (hc : f c = g c) :
    EqOn f g (closedBall c r) := by
  let h : ℂ → ℂ := fun z ↦ f z / g z
  have hh : ContinuousOn h (closedBall c r) := hf.div hg fun z hz ↦ (hsq z hz).2
  have hT : IsPreconnected (h '' closedBall c r) :=
    (convex_closedBall c r).isPreconnected.image h hh
  have hsq1 : ∀ z ∈ closedBall c r, h z = 1 ∨ h z = -1 := fun z hz ↦ by
    have h2 : h z ^ 2 = 1 := by
      dsimp [h]
      rw [div_pow, (hsq z hz).1, div_self (pow_ne_zero 2 (hsq z hz).2)]
    exact sq_eq_one_iff.mp h2
  have hsub : h '' closedBall c r ⊆ ball (1 : ℂ) 1 ∪ ball (-1 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hsq1 z hz with h1 | h1 <;> rw [h1]
    · exact Or.inl (mem_ball_self one_pos)
    · exact Or.inr (mem_ball_self one_pos)
  have hdisj : Disjoint (ball (1 : ℂ) 1) (ball (-1 : ℂ) 1) := by
    rw [disjoint_left]
    intro x hx1 hx2
    rw [mem_ball, dist_eq_norm] at hx1 hx2
    have htri : ‖(1 : ℂ) - (-1 : ℂ)‖ ≤ ‖x - 1‖ + ‖x - (-1 : ℂ)‖ := by
      rw [add_comm]
      simpa using norm_sub_le (x - (-1 : ℂ)) (x - 1)
    have hnorm2 : ‖(1 : ℂ) - (-1 : ℂ)‖ = 2 := by
      rw [show (1 : ℂ) - (-1 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    linarith
  have hne : ((h '' closedBall c r) ∩ ball (1 : ℂ) 1).Nonempty := by
    refine ⟨1, ⟨c, mem_closedBall_self hr, ?_⟩, mem_ball_self one_pos⟩
    dsimp [h]
    rw [hc, div_self (hsq c (mem_closedBall_self hr)).2]
  have hball1 : h '' closedBall c r ⊆ ball (1 : ℂ) 1 :=
    hT.subset_left_of_subset_union isOpen_ball isOpen_ball hdisj hsub hne
  intro z hz
  have hz_ball : h z ∈ ball (1 : ℂ) 1 := hball1 ⟨z, hz, rfl⟩
  rcases hsq1 z hz with h1 | hm1
  · exact (div_eq_one_iff_eq (hsq z hz).2).mp h1
  · rw [hm1, mem_ball, dist_eq_norm] at hz_ball
    have hnorm2 : ‖(-1 : ℂ) - 1‖ = 2 := by
      rw [show (-1 : ℂ) - 1 = ((-2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    linarith

private lemma fig4_step_eq (k : Fin 9) :
    EqOn (fig4Branch k.succ) (fig4Branch k.castSucc)
      (closedBall (fig4W k.succ) (fig4Delta k.succ)) := by
  intro z hz
  have hsqrt_eq : fig4Sqrt k.succ z = fig4Sqrt k.castSucc z := by
    let ζ : ℂ := exp ((Real.pi / 8 : ℝ) * I)
    let ω : ℂ := exp ((Real.pi / 4 : ℝ) * I)
    have hω_half : ω ^ (1 / 2 : ℂ) = ζ := by
      rw [cpow_def_of_ne_zero (exp_ne_zero _)]
      have hlog : log ω = ((Real.pi / 4 : ℝ) * I) := by
        dsimp [ω]
        refine log_exp ?_ ?_ <;>
          · simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
            linarith [Real.pi_pos]
      rw [hlog]
      dsimp [ζ]
      congr 1; push_cast; ring
    have hcb_sub_succ : closedBall (fig4W k.succ) (fig4Delta k.succ) ⊆
        ball (fig4W k.succ) (fig4Disk k.succ) :=
      closedBall_subset_ball ((fig4_radii k.succ).2.1.trans (fig4_radii k.succ).2.2)
    have hcb_sub_cast : closedBall (fig4W k.succ) (fig4Delta k.succ) ⊆
        ball (fig4W k.castSucc) (fig4Disk k.castSucc) :=
      (fig4_step_sub k).trans (ball_subset_ball (fig4_radii k.castSucc).2.2.le)
    have hsq_on : ∀ w ∈ closedBall (fig4W k.succ) (fig4Delta k.succ),
        fig4Sqrt k.succ w ^ 2 = fig4Sqrt k.castSucc w ^ 2 ∧ fig4Sqrt k.castSucc w ≠ 0 := by
      intro w hw
      have h32_ne : 3 / 2 - w ≠ 0 := by
        have hmem := hcb_sub_succ hw
        by_cases hk1 : k.succ = 0
        · exact slitPlane_ne_zero ((fig4_slit_first k.succ hmem).1 hk1)
        · exact (div_ne_zero_iff.mp (slitPlane_ne_zero ((fig4_slit_first k.succ hmem).2 hk1))).1
      have hg_ne : fig4Sqrt k.castSucc w ≠ 0 := fun h0 ↦ by
        have h2 := fig4Sqrt_sq k.castSucc w
        rw [h0, zero_pow two_ne_zero] at h2
        exact h32_ne h2.symm
      exact ⟨(fig4Sqrt_sq k.succ w).trans (fig4Sqrt_sq k.castSucc w).symm, hg_ne⟩
    have hcenter : fig4Sqrt k.succ (fig4W k.succ) = fig4Sqrt k.castSucc (fig4W k.succ) := by
      by_cases hk : k = 0
      · have hsucc_ne : k.succ ≠ 0 := Fin.succ_ne_zero k
        have hcast_eq : k.castSucc = 0 := by simp [hk]
        have hsucc_sub : k.succ.val - 1 = 0 := by simp [hk]
        have hw_val : fig4W k.succ = 1 := by
          simp only [fig4W, hsucc_ne, ↓reduceIte, hsucc_sub, fig4Center, pow_zero, mul_one]
          norm_num
        have h_half_sq : (1 / 2 : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ := by
          have h1 : ((1 / 2 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) =
              (((1 / 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := (ofReal_cpow (by norm_num) _).symm
          have h2 : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
          rw [h2, ofReal_inv] at h1
          simpa using h1
        rw [hw_val]
        simp only [fig4Sqrt, hsucc_ne, hcast_eq, ↓reduceIte, hsucc_sub, pow_zero, mul_one,
          show (3 / 2 : ℂ) - 1 = (1 / 2 : ℂ) by norm_num,
          show fig4Center 0 = (1 / 2 : ℂ) by simp [fig4Center],
          div_self (by norm_num : (1 / 2 : ℂ) ≠ 0), one_cpow, mul_one, h_half_sq]
      · have hsucc_ne : k.succ ≠ 0 := Fin.succ_ne_zero k
        have hcast_ne : k.castSucc ≠ 0 := fun heq ↦
          hk (Fin.ext (by simpa using congrArg Fin.val heq))
        have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk)
        have hw_val : fig4W k.succ = (3 / 2 : ℂ) - fig4Center k.val := by simp [fig4W, hsucc_ne]
        have h32_sub : (3 / 2 : ℂ) - fig4W k.succ = fig4Center k.val := by rw [hw_val]; ring
        have hk_sub : (k.val - 1) + 1 = k.val := by omega
        have hdiv_c : fig4Center k.val / fig4Center (k.val - 1) = ω := by
          dsimp [fig4Center, ω]
          conv_lhs => lhs; rw [← hk_sub, pow_succ]
          field_simp
        dsimp [fig4Sqrt]
        rw [ite_eq_right hcast_ne, h32_sub, div_self (fig4Center_ne_zero k.val), one_cpow,
          mul_one, hdiv_c]
        change (Real.sqrt 2 : ℂ)⁻¹ * ζ ^ k.val =
          (Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (k.val - 1) * (ω ^ (1 / 2 : ℂ))
        rw [hω_half]
        conv_lhs => rw [← hk_sub, pow_succ]
        rw [mul_assoc]
    exact eqOn_of_sq_eq_on_closedBall (fig4_radii k.succ).1.le
      ((fig4Sqrt_diff k.succ).continuousOn.mono hcb_sub_succ)
      ((fig4Sqrt_diff k.castSucc).continuousOn.mono hcb_sub_cast) hsq_on hcenter hz
  simp only [fig4Branch, hsqrt_eq]

private lemma pade_shift_approx (w₀ : ℂ)
    (hw₀ : ∀ z ∈ closedBall (0 : ℂ) 1, w₀ - z ∈ slitPlane) :
    ∃ (C₀ : ℝ) (q M_s : ℝ), 0 < C₀ ∧ 0 ≤ q ∧ q < 1 ∧ 0 ≤ M_s ∧
      ∀ m : ℕ, ∃ P Q : ℂ[X], P.natDegree ≤ m ∧ Q.natDegree ≤ m ∧ Q ≠ 0 ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, Q.eval z ≠ 0) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          ‖(w₀ - z) ^ (1 / 2 : ℂ)‖ ≤ M_s ∧
          ‖(w₀ - z) ^ (1 / 2 : ℂ) - P.eval z / Q.eval z‖ ≤ C₀ * q ^ (2 * m)) := by
  have hK : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hKne : (closedBall (0 : ℂ) 1).Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have hhalf : (1 / 2 : ℂ) = (2⁻¹ : ℂ) := one_div 2
  let s : ℂ → ℂ := fun z ↦ (w₀ - z) ^ (1 / 2 : ℂ)
  let φ : ℂ → ℂ := fun z ↦ (1 - s z) / (1 + s z)
  have hs_re : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < (s z).re := fun z hz ↦ by
    have hpos := (Complex.sqrt_re_pos_iff (w₀ - z)).mpr (hw₀ z hz)
    change 0 < ((w₀ - z) ^ (2⁻¹ : ℂ)).re at hpos
    dsimp [s]; rwa [hhalf]
  have hs_sq : ∀ z, s z ^ 2 = w₀ - z := fun z ↦ by
    dsimp [s]; rw [hhalf]; exact cpow_ofNat_inv_pow _ 2
  have h1s_ne : ∀ z ∈ closedBall (0 : ℂ) 1, 1 + s z ≠ 0 := fun z hz h0 ↦ by
    have hre : (1 + s z).re = 0 := by rw [h0, zero_re]
    rw [add_re, one_re] at hre
    linarith [hs_re z hz]
  have hs_cont : ContinuousOn s (closedBall (0 : ℂ) 1) :=
    (continuousOn_const.sub continuousOn_id).cpow_const hw₀
  have hφ_cont : ContinuousOn φ (closedBall (0 : ℂ) 1) :=
    (continuousOn_const.sub hs_cont).div (continuousOn_const.add hs_cont) h1s_ne
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hK.exists_isMaxOn hKne hφ_cont.norm
  let q : ℝ := ‖φ z₀‖
  have hq_nonneg : 0 ≤ q := norm_nonneg _
  have hq_lt : q < 1 := by
    dsimp [q, φ]
    have h1s_pos : 0 < ‖1 + s z₀‖ := norm_pos_iff.mpr (h1s_ne z₀ hz₀_mem)
    rw [norm_div, div_lt_one h1s_pos, ← sq_lt_sq₀ (norm_nonneg _) h1s_pos.le,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, sub_re, add_re, sub_im, add_im, one_re, one_im, zero_sub,
      zero_add]
    linarith [hs_re z₀ hz₀_mem]
  let M_s : ℝ := supNormOn (closedBall (0 : ℂ) 1) s
  have hM_s_nn : 0 ≤ M_s := supNormOn_nonneg _ _
  let C₀ : ℝ := max (2 * M_s / (1 - q)) 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨C₀, q, M_s, hC₀_pos, hq_nonneg, hq_lt, hM_s_nn, fun m ↦ ?_⟩
  let P : ℂ[X] := (sqrtPadeNum m).comp (C w₀ - X)
  let Q : ℂ[X] := (sqrtPadeDen m).comp (C w₀ - X)
  have hlin_deg : (C w₀ - X : ℂ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le (C w₀) X).trans (by simp)
  have hP_deg : P.natDegree ≤ m :=
    natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hlin_deg).trans (by
      rw [mul_one]; exact natDegree_sqrtPadeNum_le m))
  have hQ_deg : Q.natDegree ≤ m :=
    natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hlin_deg).trans (by
      rw [mul_one]; exact natDegree_sqrtPadeDen_le m))
  have hP_eval : ∀ z, P.eval z = (sqrtPadeNum m).eval (w₀ - z) := fun z ↦ by
    simp [P, eval_comp]
  have hQ_eval : ∀ z, Q.eval z = (sqrtPadeDen m).eval (w₀ - z) := fun z ↦ by
    simp [Q, eval_comp]
  have hQK : ∀ z ∈ closedBall (0 : ℂ) 1, Q.eval z ≠ 0 := fun z hz ↦ by
    rw [hQ_eval, ← hs_sq z]
    exact eval_sqrtPadeDen_sq_ne_zero_of_re_pos m (hs_re z hz)
  have hQ0 : Q ≠ 0 := fun h0 ↦
    hQK 0 (mem_closedBall_self zero_le_one) (by rw [h0, eval_zero])
  refine ⟨P, Q, hP_deg, hQ_deg, hQ0, hQK, fun z hz ↦ ?_⟩
  have hs_le : ‖s z‖ ≤ M_s := norm_le_supNormOn hK hs_cont hz
  refine ⟨hs_le, ?_⟩
  have hdiff : s z - P.eval z / Q.eval z =
      2 * s z * (φ z) ^ (2 * m) / (1 + (φ z) ^ (2 * m)) := by
    rw [hP_eval, hQ_eval, ← hs_sq z]
    exact sub_sqrtPade_eq_of_re_pos m (hs_re z hz)
  rw [hdiff, norm_div]
  have hφ_le : ‖φ z‖ ≤ q := hz₀_max hz
  have hpow_le : ‖(φ z) ^ (2 * m)‖ ≤ q ^ (2 * m) := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hφ_le (2 * m)
  have hden_lb : 1 - q ≤ ‖1 + (φ z) ^ (2 * m)‖ := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [mul_zero, pow_zero]
      have htwo : ‖(2 : ℂ)‖ = 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
        norm_num
      rw [show (1 : ℂ) + 1 = (2 : ℂ) by norm_num, htwo]
      linarith
    · have hpow_q : ‖(φ z) ^ (2 * m)‖ ≤ q :=
        hpow_le.trans (pow_le_of_le_one hq_nonneg hq_lt.le (by omega))
      have htri : (1 : ℝ) ≤ ‖1 + (φ z) ^ (2 * m)‖ + ‖(φ z) ^ (2 * m)‖ := by
        calc
          (1 : ℝ) = ‖(1 + (φ z) ^ (2 * m)) - (φ z) ^ (2 * m)‖ := by
            rw [add_sub_cancel_right, norm_one]
          _ ≤ ‖1 + (φ z) ^ (2 * m)‖ + ‖(φ z) ^ (2 * m)‖ := norm_sub_le _ _
      linarith
  have hnum_le : ‖2 * s z * (φ z) ^ (2 * m)‖ ≤ 2 * M_s * q ^ (2 * m) := by
    rw [norm_mul, norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    calc
      2 * ‖s z‖ * ‖(φ z) ^ (2 * m)‖ ≤ 2 * M_s * ‖(φ z) ^ (2 * m)‖ := by gcongr
      _ ≤ 2 * M_s * q ^ (2 * m) :=
          mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (by norm_num) hM_s_nn)
  have hnum_nn : 0 ≤ 2 * M_s * q ^ (2 * m) :=
    mul_nonneg (mul_nonneg (by norm_num) hM_s_nn) (pow_nonneg hq_nonneg _)
  calc
    ‖2 * s z * (φ z) ^ (2 * m)‖ / ‖1 + (φ z) ^ (2 * m)‖
        ≤ (2 * M_s * q ^ (2 * m)) / (1 - q) :=
      div_le_div₀ hnum_nn hnum_le (sub_pos.mpr hq_lt) hden_lb
    _ = (2 * M_s / (1 - q)) * q ^ (2 * m) := by ring
    _ ≤ C₀ * q ^ (2 * m) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq_nonneg _)

private lemma fig4_rat_non_superexp_and_lb :
    let f : ℂ → ℂ := fun z ↦ ((3 / 2 - z) * ((3 / 2 : ℂ) * I - z)) ^ (1 / 2 : ℂ)
    ¬ IsSuperexpDecay (fun n ↦ ratBestError (closedBall 0 1) n f) ∧
    (∃ c_lb > (0 : ℝ), ∃ R₀ > (1 : ℝ), ∀ n : ℕ,
      c_lb * R₀ ^ (-(n : ℤ)) ≤ ratBestError (closedBall 0 1) n f) := by
  intro f
  have hK_compact : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hf_eq_g : EqOn f (fun z ↦ (3 / 2 - z) ^ (1 / 2 : ℂ) * ((3 / 2 : ℂ) * I - z) ^ (1 / 2 : ℂ))
      (closedBall (0 : ℂ) 1) := two_branch_factor_eq_on_closedBall
  have hD0K : closedBall (fig4W 0) (fig4Delta 0) ⊆ closedBall (0 : ℂ) 1 := by
    simp [fig4W, fig4Delta]
  have hf_eq_br0 : EqOn f (fig4Branch 0) (closedBall (0 : ℂ) 1) := fun z hz ↦ by
    change f z = fig4Sqrt 0 z * ((3 / 2 : ℂ) * I - z) ^ (1 / 2 : ℂ)
    have h0 : fig4Sqrt 0 z = (3 / 2 - z) ^ (1 / 2 : ℂ) := by simp only [fig4Sqrt, ↓reduceIte]
    rw [h0]
    exact hf_eq_g hz
  have hK_ball0 : closedBall (0 : ℂ) 1 ⊆ ball (fig4W 0) (fig4Disk 0) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz
    simp only [fig4W, fig4Disk, ↓reduceIte, mem_ball_zero_iff]
    linarith
  have hfK_cont : ContinuousOn f (closedBall (0 : ℂ) 1) :=
    ((fig4Branch_diff 0).continuousOn.mono hK_ball0).congr hf_eq_br0
  have hfK_bdd : BddAbove ((fun z ↦ ‖f z‖) '' closedBall (0 : ℂ) 1) :=
    (hK_compact.image_of_continuousOn hfK_cont.norm).bddAbove
  let ζ : ℂ := exp ((Real.pi / 8 : ℝ) * I)
  let ω : ℂ := exp ((Real.pi / 4 : ℝ) * I)
  have hζ_8 : ζ ^ 8 = -1 := by
    dsimp [ζ]; rw [← exp_nat_mul]
    calc exp ((8 : ℂ) * (↑(Real.pi / 8) * I)) = exp (Real.pi * I) := by congr 1; push_cast; ring
      _ = -1 := exp_pi_mul_I
  have hω_8 : ω ^ 8 = 1 := by
    have hζ_sq : ζ ^ 2 = ω := by dsimp [ζ, ω]; rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [← hζ_sq, ← pow_mul, show 2 * 8 = 8 * 2 by rfl, pow_mul, hζ_8]
    norm_num
  have hc8 : fig4Center 8 = 1 / 2 := by
    dsimp [fig4Center]; change (1 / 2 : ℂ) * ω ^ 8 = 1 / 2; rw [hω_8, mul_one]
  have hz_star_sub : closedBall (1 : ℂ) (1 / 20) ⊆
      ball (fig4W 0) (fig4Mid 0) ∩ ball (fig4W (Fin.last 9)) (fig4Mid (Fin.last 9)) := by
    intro z hz
    rw [mem_closedBall_iff_norm] at hz
    have hw9 : fig4W (Fin.last 9) = 1 := by dsimp [fig4W]; rw [hc8]; norm_num
    have hrm9 : fig4Mid (Fin.last 9) = 9 / 20 := by simp [fig4Mid]
    refine ⟨?_, ?_⟩
    · simp only [fig4W, fig4Mid, ↓reduceIte, mem_ball_zero_iff]
      have htri : ‖z‖ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (z - 1) 1
      rw [norm_one] at htri; linarith
    · rw [hw9, hrm9, mem_ball_iff_norm]; linarith
  have hz_star_ne : fig4Branch 0 1 ≠ fig4Branch (Fin.last 9) 1 := by
    have h_half_sq : (1 / 2 : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ := by
      have h1 : ((1 / 2 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) =
          (((1 / 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := (ofReal_cpow (by norm_num) _).symm
      have h2 : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
      rw [h2, ofReal_inv] at h1; simpa using h1
    have h0 : fig4Sqrt 0 1 = (Real.sqrt 2 : ℂ)⁻¹ := by
      simp only [fig4Sqrt, ↓reduceIte, show (3 / 2 : ℂ) - 1 = (1 / 2 : ℂ) by norm_num, h_half_sq]
    have h9 : fig4Sqrt (Fin.last 9) 1 = -(Real.sqrt 2 : ℂ)⁻¹ := by
      dsimp [fig4Sqrt]
      rw [hc8, show (3 / 2 : ℂ) - 1 = (1 / 2 : ℂ) by norm_num,
        div_self (by norm_num : (1 / 2 : ℂ) ≠ 0), one_cpow, mul_one]
      change (Real.sqrt 2 : ℂ)⁻¹ * ζ ^ 8 = -(Real.sqrt 2 : ℂ)⁻¹
      rw [hζ_8]; ring
    have hfac_ne : ((3 / 2 : ℂ) * I - 1) ^ (1 / 2 : ℂ) ≠ 0 := by
      intro hzero
      have hsq : (((3 / 2 : ℂ) * I - 1) ^ (1 / 2 : ℂ)) ^ 2 = (3 / 2 : ℂ) * I - 1 := by
        rw [show (1 / 2 : ℂ) = (2⁻¹ : ℂ) from one_div 2]; exact cpow_ofNat_inv_pow _ 2
      rw [hzero, zero_pow two_ne_zero] at hsq
      have hre : ((3 / 2 : ℂ) * I - 1).re = 0 := by rw [← hsq, zero_re]
      simp at hre
    intro heq
    have hsq_eq : fig4Sqrt 0 1 = fig4Sqrt (Fin.last 9) 1 := mul_right_cancel₀ hfac_ne heq
    rw [h0, h9] at hsq_eq
    have h_zero : (Real.sqrt 2 : ℂ)⁻¹ = 0 := by
      apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
      linear_combination hsq_eq
    exact (inv_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne')) h_zero
  refine ⟨?_, ratBestError_ge_geom_of_branch_chain fig4W fig4Delta fig4Mid fig4Disk fig4Branch
    fig4_radii fig4Branch_diff fig4_step_sub fig4_step_eq hK_compact hD0K hf_eq_br0 hfK_bdd
    (by norm_num) hz_star_sub hz_star_ne⟩
  rw [isSuperexpDecay_iff]
  exact not_superexp_ratBestError_of_branch_chain fig4W fig4Delta fig4Mid fig4Disk fig4Branch
    fig4_radii fig4Branch_diff fig4_step_sub fig4_step_eq hK_compact hD0K hf_eq_br0 hfK_bdd
    (by norm_num) hz_star_sub hz_star_ne

private lemma fig4_rat_upper :
    let f : ℂ → ℂ := fun z ↦ ((3 / 2 - z) * ((3 / 2 : ℂ) * I - z)) ^ (1 / 2 : ℂ)
    ∃ C_rat > (0 : ℝ), ∃ q_rat ∈ Ioo (0 : ℝ) 1, ∀ n : ℕ,
      ratBestError (closedBall 0 1) n f ≤ C_rat * q_rat ^ n := by
  intro f
  have hslit1 : ∀ z ∈ closedBall (0 : ℂ) 1, 3 / 2 - z ∈ slitPlane := fun z hz ↦
    mem_slitPlane_iff.mpr (Or.inl (norm_le_one_sub_three_halves_sq_props hz).1)
  have hslit2 : ∀ z ∈ closedBall (0 : ℂ) 1, (3 / 2 : ℂ) * I - z ∈ slitPlane := fun z hz ↦ by
    refine mem_slitPlane_iff.mpr (Or.inr ?_)
    have hre := (norm_le_one_sub_three_halves_sq_props hz).2.2.1
    have him : ((3 / 2 : ℂ) * I - z).im = (3 / 2 + I * z).re := by simp; ring
    linarith
  obtain ⟨C₁, q₁, M₁, hC₁, hq₁_nn, hq₁_lt, hM₁_nn, hpade1⟩ := pade_shift_approx (3 / 2 : ℂ) hslit1
  obtain ⟨C₂, q₂, M₂, hC₂, hq₂_nn, hq₂_lt, hM₂_nn, hpade2⟩ :=
    pade_shift_approx ((3 / 2 : ℂ) * I) hslit2
  let q_rat : ℝ := max (max q₁ q₂) (1 / 2)
  have hq_mem : q_rat ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt (max_lt hq₁_lt hq₂_lt) (by norm_num)⟩
  let C_base : ℝ := C₁ * (M₂ + C₂) + M₁ * C₂
  have hC_base_pos : 0 < C_base := add_pos_of_pos_of_nonneg
    (mul_pos hC₁ (add_pos_of_nonneg_of_pos hM₂_nn hC₂)) (mul_nonneg hM₁_nn hC₂.le)
  let C_rat : ℝ := C_base * q_rat⁻¹
  refine ⟨C_rat, mul_pos hC_base_pos (inv_pos.mpr hq_mem.1), q_rat, hq_mem, fun n ↦ ?_⟩
  let m : ℕ := n / 2
  obtain ⟨P₁, Q₁, hP₁_deg, hQ₁_deg, hQ₁_ne, hQ₁_K, hbd₁⟩ := hpade1 m
  obtain ⟨P₂, Q₂, hP₂_deg, hQ₂_deg, hQ₂_ne, hQ₂_K, hbd₂⟩ := hpade2 m
  let P : ℂ[X] := P₁ * P₂
  let Q : ℂ[X] := Q₁ * Q₂
  have hP_deg : P.natDegree ≤ n :=
    natDegree_mul_le.trans ((add_le_add hP₁_deg hP₂_deg).trans (by dsimp [m]; omega))
  have hQ_deg : Q.natDegree ≤ n :=
    natDegree_mul_le.trans ((add_le_add hQ₁_deg hQ₂_deg).trans (by dsimp [m]; omega))
  have hQ_ne : Q ≠ 0 := mul_ne_zero hQ₁_ne hQ₂_ne
  have hQK : ∀ z ∈ closedBall (0 : ℂ) 1, Q.eval z ≠ 0 := fun z hz ↦ by
    rw [eval_mul]
    exact mul_ne_zero (hQ₁_K z hz) (hQ₂_K z hz)
  refine (ratBestError_le_of_rat P Q hP_deg hQ_deg hQ_ne hQK).trans ?_
  refine supNormOn_le (fun z hz ↦ ?_) (mul_nonneg (mul_pos hC_base_pos (inv_pos.mpr hq_mem.1)).le
    (pow_nonneg hq_mem.1.le n))
  have hfg : ((3 / 2 - z) * ((3 / 2 : ℂ) * I - z)) ^ (1 / 2 : ℂ) =
      (3 / 2 - z) ^ (1 / 2 : ℂ) * ((3 / 2 : ℂ) * I - z) ^ (1 / 2 : ℂ) :=
    two_branch_factor_eq_on_closedBall hz
  dsimp only [f]
  rw [hfg]
  let s₁ : ℂ := (3 / 2 - z) ^ (1 / 2 : ℂ)
  let s₂ : ℂ := ((3 / 2 : ℂ) * I - z) ^ (1 / 2 : ℂ)
  let r₁ : ℂ := P₁.eval z / Q₁.eval z
  let r₂ : ℂ := P₂.eval z / Q₂.eval z
  have hP_eval : P.eval z / Q.eval z = r₁ * r₂ := by
    dsimp [P, Q, r₁, r₂]; rw [eval_mul, eval_mul]; ring
  have hr₂_norm : ‖r₂‖ ≤ M₂ + C₂ := by
    have htri : ‖r₂‖ ≤ ‖s₂‖ + ‖s₂ - r₂‖ := by
      simpa [sub_eq_add_neg] using norm_sub_le s₂ (s₂ - r₂)
    have hq₂_pow : q₂ ^ (2 * m) ≤ 1 := pow_le_one₀ hq₂_nn hq₂_lt.le
    calc ‖r₂‖ ≤ M₂ + C₂ * q₂ ^ (2 * m) := htri.trans (add_le_add (hbd₂ z hz).1 (hbd₂ z hz).2)
      _ ≤ M₂ + C₂ * 1 := by gcongr
      _ = M₂ + C₂ := by ring
  have hq₁_le : q₁ ^ (2 * m) ≤ q_rat ^ (2 * m) :=
    pow_le_pow_left₀ hq₁_nn ((le_max_left q₁ q₂).trans (le_max_left _ _)) (2 * m)
  have hq₂_le : q₂ ^ (2 * m) ≤ q_rat ^ (2 * m) :=
    pow_le_pow_left₀ hq₂_nn ((le_max_right q₁ q₂).trans (le_max_left _ _)) (2 * m)
  have hq_pow_step : q_rat ^ (2 * m) ≤ q_rat⁻¹ * q_rat ^ n := by
    have h1 : q_rat ^ (2 * m + 1) ≤ q_rat ^ n :=
      pow_le_pow_of_le_one hq_mem.1.le hq_mem.2.le (by dsimp [m]; omega)
    calc q_rat ^ (2 * m) = q_rat⁻¹ * q_rat ^ (2 * m + 1) := by
          rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hq_mem.1.ne', one_mul]
      _ ≤ q_rat⁻¹ * q_rat ^ n := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hq_mem.1).le
  rw [hP_eval]
  change ‖s₁ * s₂ - r₁ * r₂‖ ≤ C_rat * q_rat ^ n
  rw [show s₁ * s₂ - r₁ * r₂ = (s₁ - r₁) * r₂ + s₁ * (s₂ - r₂) by ring]
  calc
    ‖(s₁ - r₁) * r₂ + s₁ * (s₂ - r₂)‖ ≤ ‖s₁ - r₁‖ * ‖r₂‖ + ‖s₁‖ * ‖s₂ - r₂‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ (C₁ * q₁ ^ (2 * m)) * (M₂ + C₂) + M₁ * (C₂ * q₂ ^ (2 * m)) :=
      add_le_add (mul_le_mul (hbd₁ z hz).2 hr₂_norm (norm_nonneg _) (by positivity))
        (mul_le_mul (hbd₁ z hz).1 (hbd₂ z hz).2 (norm_nonneg _) hM₁_nn)
    _ ≤ (C₁ * q_rat ^ (2 * m)) * (M₂ + C₂) + M₁ * (C₂ * q_rat ^ (2 * m)) := by gcongr
    _ = C_base * q_rat ^ (2 * m) := by dsimp [C_base]; ring
    _ ≤ C_base * (q_rat⁻¹ * q_rat ^ n) := mul_le_mul_of_nonneg_left hq_pow_step hC_base_pos.le
    _ = C_rat * q_rat ^ n := by dsimp [C_rat]; ring

private lemma fig4_poly_rate :
    let f : ℂ → ℂ := fun z ↦ ((3 / 2 - z) * ((3 / 2 : ℂ) * I - z)) ^ (1 / 2 : ℂ)
    (∀ r, 1 < r → r < 3 / 2 → ∃ M > (0 : ℝ), ∀ n : ℕ,
      polyBestError (closedBall 0 1) n f ≤ M * r ^ (-(n : ℤ))) ∧
    (∀ R, 3 / 2 < R → ¬ ∃ M > (0 : ℝ), ∀ n : ℕ,
      polyBestError (closedBall 0 1) n f ≤ M * R ^ (-(n : ℤ))) := by
  intro f
  let g : ℂ → ℂ := fun z ↦ (3 / 2 - z) ^ (1 / 2 : ℂ) * ((3 / 2 : ℂ) * I - z) ^ (1 / 2 : ℂ)
  have hf_eq_g : EqOn f g (closedBall (0 : ℂ) 1) := two_branch_factor_eq_on_closedBall
  let D : Set ℂ := ball (0 : ℂ) 1
  have hD : TauCeti.IsJordanDomain D := TauCeti.isJordanDomain_ball 0 one_pos
  have hcl : closure D = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) (3 / 2)) := by
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) (3 / 2)) := by
      refine DifferentiableOn.mul ?_ ?_
      · refine (differentiableOn_const (3 / 2 : ℂ) |>.sub differentiableOn_id).cpow_const
          (c := (1 / 2 : ℂ)) fun z hz ↦ mem_slitPlane_iff.mpr (Or.inl ?_)
        rw [mem_ball_zero_iff] at hz
        have hre : z.re ≤ ‖z‖ := re_le_norm z
        simp; linarith
      · refine (differentiableOn_const ((3 / 2 : ℂ) * I) |>.sub differentiableOn_id).cpow_const
          (c := (1 / 2 : ℂ)) fun z hz ↦ mem_slitPlane_iff.mpr (Or.inr ?_)
        rw [mem_ball_zero_iff] at hz
        have him : z.im ≤ ‖z‖ := im_le_norm z
        have him_pos : 0 < ((3 / 2 : ℂ) * I - z).im := by simp; linarith
        exact him_pos.ne'
    exact hg_diff.analyticOnNhd isOpen_ball
  have hf_cont : ContinuousOn f (closedBall (0 : ℂ) 1) :=
    (hg_an.continuousOn.mono (closedBall_subset_ball (by norm_num : (1 : ℝ) < 3 / 2))).congr hf_eq_g
  refine ⟨fun r hr1 hr32 ↦ ?_, fun R hR ↦ ?_⟩
  · have hg_jld : AnalyticOnNhd ℂ g (jordanLevelDomain D (3 / 2)) := by
      rwa [jordanLevelDomain_ball one_pos (by norm_num), one_mul]
    obtain ⟨M, hM, hdec⟩ :=
      polyBestError_le_geometric_of_jordanLevel hD (by norm_num) hg_jld r hr1 hr32
    refine ⟨M, hM, fun n ↦ ?_⟩
    rw [polyBestError_congr hf_eq_g, ← hcl]
    exact hdec n
  · let z₀ : ℂ := (3 / 2 : ℂ)
    have hz₀_mem : z₀ ∈ (closure D)ᶜ := by
      rw [hcl, mem_compl_iff, mem_closedBall_zero_iff]
      norm_num [z₀]
    have hφ_z₀ : ‖exteriorConformalMap D z₀‖ = 3 / 2 := by
      rw [exteriorConformalMap_ball (c := (0 : ℂ)) one_pos
        (compl_subset_compl.mpr subset_closure hz₀_mem)]
      norm_num [z₀]
    have hno : ∀ (Ω : Set ℂ), IsOpen Ω → IsConnected Ω → D ⊆ Ω → z₀ ∈ Ω →
        ¬ ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G Ω ∧ EqOn G f D := by
      rintro Ω hΩo hΩc hDΩ hz₀Ω ⟨G, hG_an, hG_eq⟩
      obtain ⟨p, hp⟩ := hD.nonempty
      let rhs : ℂ → ℂ := fun z ↦ (3 / 2 - z) * ((3 / 2 : ℂ) * I - z)
      have hrhs_an : AnalyticOnNhd ℂ rhs Ω := fun z _ ↦
        (analyticAt_const.sub analyticAt_id).mul (analyticAt_const.sub analyticAt_id)
      have hsq_G : EqOn (fun z ↦ G z ^ 2) rhs Ω :=
        (hG_an.fun_pow 2).eqOn_of_preconnected_of_eventuallyEq hrhs_an hΩc.isPreconnected
          (hDΩ hp) (Filter.eventually_of_mem (hD.isOpen.mem_nhds hp) fun w hw ↦ by
            dsimp only [rhs]; rw [hG_eq hw]; dsimp only [f]
            rw [show (1 / 2 : ℂ) = (2⁻¹ : ℂ) from one_div 2]; exact cpow_ofNat_inv_pow _ 2)
      have hG0 : G z₀ = 0 := by
        have h0 := hsq_G hz₀Ω
        simp only [rhs, z₀, sub_self, zero_mul, sq_eq_zero_iff] at h0
        exact h0
      have hd_lhs : HasDerivAt (fun z ↦ G z ^ 2) (2 * G z₀ * deriv G z₀) z₀ := by
        simpa [mul_comm] using HasDerivAt.fun_pow (hG_an z₀ hz₀Ω).differentiableAt.hasDerivAt 2
      have hd_rhs : HasDerivAt rhs (-((3 / 2 : ℂ) * I - z₀)) z₀ := by
        have h1 : HasDerivAt (fun z : ℂ ↦ 3 / 2 - z) (-1) z₀ := by
          simpa using (hasDerivAt_id z₀).const_sub (3 / 2 : ℂ)
        have h2 : HasDerivAt (fun z : ℂ ↦ (3 / 2 : ℂ) * I - z) (-1) z₀ := by
          simpa using (hasDerivAt_id z₀).const_sub ((3 / 2 : ℂ) * I)
        convert h1.mul h2 using 1
        simp [z₀]
      have hcontr := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq
        (Filter.mem_of_superset (hΩo.mem_nhds hz₀Ω) hsq_G))
      rw [hG0, mul_zero, zero_mul] at hcontr
      have hre : (-((3 / 2 : ℂ) * I - z₀)).re = 0 := by rw [← hcontr, zero_re]
      simp [z₀] at hre
    have hnot := not_polyBestError_decay_faster_than_pole hD hz₀_mem (hcl ▸ hf_cont) hno R
      (hφ_z₀ ▸ hR)
    rwa [hcl] at hnot

/-- For `f(z) = √((3/2 - z)((3/2)i - z))` on `closedBall 0 1`, branch points outside the disk
force type-`(n, n)` rational approximation to slow down from superexponential to exponential
convergence (with separate existential exponential lower and upper bounds `c_lb * R₀ ^ (-n)` and
`C_rat * q_rat ^ n`, `1 < R₀`, `0 < q_rat < 1`), while polynomial approximation converges
exponentially at exact rate `3/2`. -/
theorem fig4_two_branch_points_unitDisk :
    let f : ℂ → ℂ := fun z ↦ ((3 / 2 - z) * ((3 / 2 : ℂ) * I - z)) ^ (1 / 2 : ℂ)
    ¬ IsSuperexpDecay (fun n ↦ ratBestError (closedBall 0 1) n f) ∧
    (∃ c_lb > (0 : ℝ), ∃ R₀ > (1 : ℝ), ∀ n : ℕ,
      c_lb * R₀ ^ (-(n : ℤ)) ≤ ratBestError (closedBall 0 1) n f) ∧
    (∃ C_rat > (0 : ℝ), ∃ q_rat ∈ Ioo (0 : ℝ) 1, ∀ n : ℕ,
      ratBestError (closedBall 0 1) n f ≤ C_rat * q_rat ^ n) ∧
    (∀ r, 1 < r → r < 3 / 2 → ∃ M > (0 : ℝ), ∀ n : ℕ,
      polyBestError (closedBall 0 1) n f ≤ M * r ^ (-(n : ℤ))) ∧
    (∀ R, 3 / 2 < R → ¬ ∃ M > (0 : ℝ), ∀ n : ℕ,
      polyBestError (closedBall 0 1) n f ≤ M * R ^ (-(n : ℤ))) :=
  ⟨fig4_rat_non_superexp_and_lb.1, fig4_rat_non_superexp_and_lb.2, fig4_rat_upper,
    fig4_poly_rate.1, fig4_poly_rate.2⟩

end RegimeIV

/-! ### 5. Regime V & Figure 5: Boundary Singularity and $f(z) = |z|$ on $[-1, 1]$ -/

section RegimeV

/-- For `f(z) = ‖z‖` on `[-1, 1]`, Newman's root-exponential rational convergence rate
`O(c^(-√n))` sharply separates type-`(n, n)` rational minimax approximation from the algebraic
`Θ(1/n)` polynomial rate, ruling out any exponential polynomial convergence `O(R^(-n))`
(`R > 1`). -/
theorem fig5_norm_unitInterval_separation :
    let f : ℂ → ℂ := fun z ↦ (‖z‖ : ℂ)
    (∃ C₀ > (0 : ℝ), ∃ c > (1 : ℝ), ∀ n ≥ 1,
      ratBestError unitIntervalComplex n f ≤ C₀ * c ^ (-Real.sqrt n)) ∧
    (∃ c₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ n : ℕ,
      c₁ / ((n : ℝ) + 1) ≤ polyBestError unitIntervalComplex n f ∧
      polyBestError unitIntervalComplex n f ≤ C₂ / ((n : ℝ) + 1)) ∧
    ¬ ∃ R > (1 : ℝ), ∃ M > (0 : ℝ), ∀ n : ℕ,
      polyBestError unitIntervalComplex n f ≤ M * R ^ (-(n : ℤ)) := by
  intro f
  have hrat : ∃ C₀ > (0 : ℝ), ∃ c > (1 : ℝ), ∀ n ≥ 1,
      ratBestError unitIntervalComplex n f ≤ C₀ * c ^ (-Real.sqrt n) := by
    rw [unitIntervalComplex_def]
    exact ratBestError_norm_Icc_le_rootExp
  have heq : EqOn f (fun z : ℂ ↦ (↑|z.re| : ℂ)) unitIntervalComplex := by
    intro z hz
    rw [mem_unitIntervalComplex] at hz
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (hz.2.trans (ofReal_im z.re).symm)
    conv_lhs => rw [hz_eq]
    simp [f, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨c₁, hc₁_pos, hpoly_ge⟩ := polyBestError_abs_Icc_ge_inv
  obtain ⟨C₂, hC₂_pos, hpoly_le⟩ := polyBestError_abs_Icc_le_inv
  have hpoly : ∃ c₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ n : ℕ,
      c₁ / ((n : ℝ) + 1) ≤ polyBestError unitIntervalComplex n f ∧
      polyBestError unitIntervalComplex n f ≤ C₂ / ((n : ℝ) + 1) := by
    refine ⟨c₁, hc₁_pos, C₂, hC₂_pos, fun n ↦ ?_⟩
    rw [polyBestError_congr heq, unitIntervalComplex_def]
    exact ⟨hpoly_ge n, hpoly_le n⟩
  have hnot_geom : ¬ ∃ R > (1 : ℝ), ∃ M > (0 : ℝ), ∀ n : ℕ,
      polyBestError unitIntervalComplex n f ≤ M * R ^ (-(n : ℤ)) := by
    rintro ⟨R, hR, M, hM, hdec⟩
    have hR_pos : 0 < R := zero_lt_one.trans hR
    have hR_inv_nn : 0 ≤ R⁻¹ := inv_nonneg.mpr hR_pos.le
    have hR_inv_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
    have htend1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (R⁻¹) ^ n) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hR_inv_nn hR_inv_lt
    have htend2 : Tendsto (fun n : ℕ ↦ (R⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hR_inv_nn hR_inv_lt
    have htend : Tendsto (fun n : ℕ ↦ M * (((n : ℝ) + 1) * (R⁻¹) ^ n)) atTop (𝓝 0) := by
      have hsum := htend1.add htend2
      rw [add_zero] at hsum
      have hmul := hsum.const_mul M
      rw [mul_zero] at hmul
      refine hmul.congr fun n ↦ by ring
    have hbound : ∀ n : ℕ, c₁ ≤ M * (((n : ℝ) + 1) * (R⁻¹) ^ n) := fun n ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hge_n : c₁ / ((n : ℝ) + 1) ≤ polyBestError unitIntervalComplex n f := by
        rw [polyBestError_congr heq, unitIntervalComplex_def]
        exact hpoly_ge n
      have hle := hge_n.trans (hdec n)
      have hmul := (div_le_iff₀ hn_pos).mp hle
      refine hmul.trans_eq ?_
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      ring
    have hc₁_le : c₁ ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hbound)
    linarith
  exact ⟨hrat, hpoly, hnot_geom⟩

end RegimeV

end Papers.arxiv_2501_00902
