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

public import Papers.arxiv_2509_12297.FejerKernel
public import TauCeti.Analysis.Complex.GrowthOrder
public import TauCeti.Analysis.Complex.FiniteOrder
public import PaperLib.Analysis.FockSpace.ExponentialType
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues

/-!
# The General Fejér--Dirichlet Lift (FD-Lift)

This module formalizes the general Fejér--Dirichlet lift operator $\mathcal{T}_a(z)$ from
Section 3 of `arXiv:2509.12297v1` (`fejer_kernel_lift.tex`),
together with the divisor--log identity (`lem:divlog`) and the two Euler-factor examples from
Section 5.4 (`a(n) = n^{-2}` and `a(n) = \chi_4(n) n^{-2}`).

## Main declarations

* `Papers.arxiv_2509_12297.fdLift`: $\mathcal{T}_a(z) = \sum_{i \ge 1} a(i) \phi_i(z)$.
* `Papers.arxiv_2509_12297.norm_fdLift_le`,
  `Papers.arxiv_2509_12297.differentiable_fdLift`,
  `Papers.arxiv_2509_12297.orderLE_fdLift`,
  `Papers.arxiv_2509_12297.isExponentialType1_fdLift`: strip bound, entireness, order $\le 1$,
  and exponential type $\le 2\pi$ (`lem:growth-type` and Corollary).
* `Papers.arxiv_2509_12297.fdLift_natCast_of_pos`,
  `Papers.arxiv_2509_12297.LSeries_fdLift_natCast`: local divisor-sum anchor and spectral
  $\zeta$-factorization (`thm:fd-lift-core`).
* `Papers.arxiv_2509_12297.fdLift_linear`,
  `Papers.arxiv_2509_12297.convolution_moebius_fdLift`,
  `Papers.arxiv_2509_12297.neg_logDeriv_zeta_mul_LSeries`,
  `Papers.arxiv_2509_12297.fejerTerm_intCast_mul`: linearity, Möbius inversion, logarithmic
  derivative identity, and divisor-lattice algebra (Section 3.2).
* `Papers.arxiv_2509_12297.sum_divisors_log_eq_sigma_zero_mul_vonMangoldt`: `lem:divlog`.
* Section 5.4 Examples 1 and 2 (`weightInvSq`, `weightChi4InvSq`, Euler factorizations, tables,
  and special values $A(1) = \zeta(3)$ and $A(1) = L(3, \chi_4) = \pi^3 / 32$).

## Source correspondence (`arXiv:2509.12297v1`)

* Section 3 (`sec:fd-lift-main`): Definition of $\mathcal{T}_a$, `lem:growth-type`, Corollary,
  `thm:fd-lift-core`, and Section 3.2 algebraic properties.
* Section 3.5 (`lem:divlog`): Divisor--log identity $\sum_{d \mid n} \log d = (\tau * \Lambda)(n)$.
* Section 5.4: Examples 1 ($n^{-2}$) and 2 ($\chi_4(n) n^{-2}$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_12297

open Complex Real Finset Filter ArithmeticFunction
open scoped Topology LSeries.notation ArithmeticFunction.sigma ArithmeticFunction.zeta
open scoped ArithmeticFunction.Moebius

/-! ### Definition, Summability, and Growth Estimates (`lem:growth-type`) -/

/-- The general Fejér--Dirichlet lift
$\mathcal{T}_a(z) = \sum_{i=1}^{\infty} a(i)\, F(z,i) / i^2$.
Since `fejerTerm z 0 = 0`, index `0` drops automatically. -/
@[expose] noncomputable def fdLift (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' i : ℕ, a i * fejerTerm z i

/-- Definitional unfolding of `fdLift`. -/
theorem fdLift_def (a : ℕ → ℂ) (z : ℂ) :
    fdLift a z = ∑' i : ℕ, a i * fejerTerm z i := rfl

/-- `fdLift` agrees with the shifted sum starting at `i = 1`. -/
theorem fdLift_eq_tsum_succ (a : ℕ → ℂ) (z : ℂ) :
    fdLift a z = ∑' i : ℕ, a (i + 1) * fejerTerm z (i + 1) := by
  rw [fdLift_def]
  by_cases hs : Summable (fun i : ℕ ↦ a i * fejerTerm z i)
  · rw [hs.tsum_eq_zero_add]
    simp
  · have hs1 : ¬ Summable (fun i : ℕ ↦ a (i + 1) * fejerTerm z (i + 1)) := fun h ↦
      hs ((summable_nat_add_iff 1 (f := fun i : ℕ ↦ a i * fejerTerm z i)).mp h)
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs1]

/-- Shifted norm summability from `i ≥ 1` is equivalent to summability over all `i : ℕ`. -/
theorem summable_norm_iff_succ (a : ℕ → ℂ) :
    Summable (fun i : ℕ ↦ ‖a (i + 1)‖) ↔ Summable (fun i : ℕ ↦ ‖a i‖) :=
  summable_nat_add_iff (f := fun i : ℕ ↦ ‖a i‖) 1

/-- Termwise absolute summability of `fdLift a z` when $\sum_{i \ge 1} |a(i)| < \infty$. -/
theorem summable_fdLift_term {a : ℕ → ℂ} (ha : Summable (fun i : ℕ ↦ ‖a (i + 1)‖))
    (z : ℂ) : Summable (fun i : ℕ ↦ a i * fejerTerm z i) := by
  have ha0 : Summable (fun i : ℕ ↦ ‖a i‖) := (summable_norm_iff_succ a).mp ha
  refine .of_norm_bounded (g := fun i : ℕ ↦ ‖a i‖ * Real.cosh (2 * π * |z.im|))
    (ha0.mul_right _) fun i ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_fejerTerm_le z i) (norm_nonneg _)

/-- Vertical-strip bound (`lem:growth-type`):
$|\mathcal{T}_a(x + \mathrm{i}y)| \le \bigl(\sum_{i \ge 1} |a(i)|\bigr)\cosh(2\pi |y|)$. -/
theorem norm_fdLift_le {a : ℕ → ℂ} (ha : Summable (fun i : ℕ ↦ ‖a (i + 1)‖)) (z : ℂ) :
    ‖fdLift a z‖ ≤ (∑' i : ℕ, ‖a (i + 1)‖) * Real.cosh (2 * π * |z.im|) := by
  rw [fdLift_eq_tsum_succ, ← tsum_mul_right]
  have hterm : Summable (fun i : ℕ ↦ ‖a (i + 1) * fejerTerm z (i + 1)‖) :=
    ((summable_fdLift_term ha z).comp_injective Nat.succ_injective).norm
  refine (norm_tsum_le_tsum_norm hterm).trans (hterm.tsum_le_tsum (fun i ↦ ?_) (ha.mul_right _))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_fejerTerm_le z (i + 1)) (norm_nonneg _)

private lemma cosh_le_exp_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.cosh u ≤ Real.exp u := by
  rw [Real.cosh_eq]
  have hneg : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Exponential strip bound:
$|\mathcal{T}_a(x + \mathrm{i}y)| \le \bigl(\sum_{i \ge 1} |a(i)|\bigr) e^{2\pi |y|}$. -/
theorem norm_fdLift_le_exp_im {a : ℕ → ℂ} (ha : Summable (fun i : ℕ ↦ ‖a (i + 1)‖))
    (z : ℂ) :
    ‖fdLift a z‖ ≤ (∑' i : ℕ, ‖a (i + 1)‖) * Real.exp (2 * π * |z.im|) := by
  refine (norm_fdLift_le ha z).trans ?_
  have htsum : 0 ≤ ∑' i : ℕ, ‖a (i + 1)‖ := tsum_nonneg fun _ ↦ norm_nonneg _
  exact mul_le_mul_of_nonneg_left (cosh_le_exp_of_nonneg (by positivity)) htsum

/-- Radial exponential bound:
$|\mathcal{T}_a(z)| \le \bigl(\sum_{i \ge 1} |a(i)|\bigr) e^{2\pi |z|}$. -/
theorem norm_fdLift_le_exp_norm {a : ℕ → ℂ} (ha : Summable (fun i : ℕ ↦ ‖a (i + 1)‖))
    (z : ℂ) :
    ‖fdLift a z‖ ≤ (∑' i : ℕ, ‖a (i + 1)‖) * Real.exp (2 * π * ‖z‖) := by
  refine (norm_fdLift_le_exp_im ha z).trans ?_
  have htsum : 0 ≤ ∑' i : ℕ, ‖a (i + 1)‖ := tsum_nonneg fun _ ↦ norm_nonneg _
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) htsum
  exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (by positivity)

/-- Entireness of $\mathcal{T}_a$ when $\sum_{i \ge 1} |a(i)| < \infty$. -/
theorem differentiable_fdLift {a : ℕ → ℂ} (ha : Summable (fun i : ℕ ↦ ‖a (i + 1)‖)) :
    Differentiable ℂ (fdLift a) := by
  intro z
  let R : ℝ := ‖z‖ + 1
  have hR_nonneg : 0 ≤ R := by dsimp [R]; positivity
  let U : Set ℂ := Metric.ball 0 R
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := by
    simp only [U, Metric.mem_ball, dist_zero_right, R]
    linarith
  have ha0 : Summable (fun i : ℕ ↦ ‖a i‖) := (summable_norm_iff_succ a).mp ha
  have hu : Summable (fun i : ℕ ↦ ‖a i‖ * Real.cosh (2 * π * R)) := ha0.mul_right _
  have hdiff_on : DifferentiableOn ℂ (fdLift a) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun i w _ ↦ ?_) hU_open
      (fun i w hw ↦ ?_)
    · exact (((differentiable_const (a i)).mul
        (differentiable_fejerTerm i)) w).differentiableWithinAt
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_fejerTerm_le w i).trans ?_) (norm_nonneg _)
      have hwR : |w.im| ≤ R := (Complex.abs_im_le_norm w).trans (by
        rw [Metric.mem_ball, dist_zero_right] at hw
        exact hw.le)
      rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _)),
        abs_of_nonneg (mul_nonneg (by positivity) hR_nonneg)]
      exact mul_le_mul_of_nonneg_left hwR (by positivity)
  exact hdiff_on.differentiableAt (hU_open.mem_nhds hzU)

/-- Corollary of `lem:growth-type`: $\mathcal{T}_a$ has order at most $1$ in the sense of
`TauCeti.OrderLE`. -/
theorem orderLE_fdLift {a : ℕ → ℂ} (ha : Summable (fun i : ℕ ↦ ‖a (i + 1)‖)) :
    TauCeti.OrderLE (fdLift a) 1 := by
  rw [TauCeti.orderLE_def]
  let C : ℝ := (∑' i : ℕ, ‖a (i + 1)‖) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑' i : ℕ, ‖a (i + 1)‖ := tsum_nonneg fun _ ↦ norm_nonneg _
    linarith
  intro A' hA'
  refine Asymptotics.IsBigO.of_bound C ?_
  have h_ev : ∀ᶠ s : ℂ in Bornology.cobounded ℂ, 2 * π * ‖s‖ ≤ ‖s‖ ^ A' := by
    have hpow : Tendsto (fun r : ℝ ↦ r ^ (A' - 1)) atTop atTop :=
      tendsto_rpow_atTop (sub_pos.mpr hA')
    have hcomp :=
      (hpow.comp (tendsto_norm_cobounded_atTop (E := ℂ))).eventually_ge_atTop (2 * π)
    have h1 := (tendsto_norm_cobounded_atTop (E := ℂ)).eventually_ge_atTop 1
    filter_upwards [hcomp, h1] with s hs_pow hs_one
    have hsplit : ‖s‖ ^ A' = ‖s‖ ^ (A' - 1) * ‖s‖ := by
      have hpos : 0 < ‖s‖ := lt_of_lt_of_le zero_lt_one hs_one
      rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hs_pow (norm_nonneg s)
  filter_upwards [h_ev] with s hs
  have hnorm : ‖fdLift a s‖ ≤ C * Real.exp (2 * π * ‖s‖) := by
    refine (norm_fdLift_le_exp_norm ha s).trans ?_
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.exp_pos _).le
  have hexp : Real.exp (2 * π * ‖s‖) ≤ Real.exp (‖s‖ ^ A') := Real.exp_le_exp.mpr hs
  have hnorm_rhs : ‖Real.exp (‖s‖ ^ A')‖ = Real.exp (‖s‖ ^ A') :=
    Real.norm_of_nonneg (Real.exp_pos _).le
  rw [hnorm_rhs]
  exact hnorm.trans (mul_le_mul_of_nonneg_left hexp hC_pos.le)

/-- `fdLift a` has finite order. -/
theorem isFiniteOrder_fdLift {a : ℕ → ℂ} (ha : Summable (fun i : ℕ ↦ ‖a (i + 1)‖)) :
    TauCeti.IsFiniteOrder (fdLift a) :=
  (orderLE_fdLift ha).isFiniteOrder

/-- `fdLift a` is an entire function of exponential type (at most $2\pi$). -/
theorem isExponentialType1_fdLift {a : ℕ → ℂ} (ha : Summable (fun i : ℕ ↦ ‖a (i + 1)‖)) :
    Complex.IsExponentialType1 (fdLift a) := by
  rw [Complex.isExponentialType1_def]
  refine ⟨differentiable_fdLift ha, (∑' i : ℕ, ‖a (i + 1)‖) + 1, ?_, 2 * π, by positivity,
    fun z ↦ ?_⟩
  · have : 0 ≤ ∑' i : ℕ, ‖a (i + 1)‖ := tsum_nonneg fun _ ↦ norm_nonneg _
    linarith
  · exact (norm_fdLift_le_exp_norm ha z).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-- Explicit strip and radial exponential bounds with positive constant (`lem:growth-type`
Corollary). -/
theorem exists_fdLift_strip_radial_bounds {a : ℕ → ℂ}
    (ha : Summable (fun i : ℕ ↦ ‖a (i + 1)‖)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ z : ℂ, ‖fdLift a z‖ ≤ C * Real.exp (2 * π * |z.im|)) ∧
      (∀ z : ℂ, ‖fdLift a z‖ ≤ C * Real.exp (2 * π * ‖z‖)) := by
  refine ⟨(∑' i : ℕ, ‖a (i + 1)‖) + 1, ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · have : 0 ≤ ∑' i : ℕ, ‖a (i + 1)‖ := tsum_nonneg fun _ ↦ norm_nonneg _
    linarith
  · exact (norm_fdLift_le_exp_im ha z).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · exact (norm_fdLift_le_exp_norm ha z).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-! ### Local Anchor and Spectral Factorization (`thm:fd-lift-core`) -/

/-- Local integer anchor (`thm:fd-lift-core` (1)) for nonzero integers:
$\mathcal{T}_a(n) = \sum_{d \mid |n|} a(d)$ for every $n \in \mathbb{Z} \setminus \{0\}$
(no summability of $a$ required because the series truncates finitely). -/
theorem fdLift_intCast_of_ne_zero (a : ℕ → ℂ) {n : ℤ} (hn : n ≠ 0) :
    fdLift a (n : ℂ) = ∑ d ∈ n.natAbs.divisors, a d := by
  rw [fdLift_def]
  have hcongr : (fun i : ℕ ↦ a i * fejerTerm (n : ℂ) i) =
      fun i : ℕ ↦ if i ∈ n.natAbs.divisors then a i else 0 := by
    ext i
    rw [fejerTerm_intCast]
    by_cases hi : i ∈ n.natAbs.divisors
    · rw [Nat.mem_divisors] at hi
      have hdvd : (i : ℤ) ∣ n := Int.natCast_dvd.mpr hi.1
      have hi0 : i ≠ 0 := by
        rintro rfl
        simp only [zero_dvd_iff] at hi
        exact hn (Int.natAbs_eq_zero.mp hi.1)
      simp [hi0, hdvd, Nat.mem_divisors.mpr hi]
    · have hnot : ¬ (i ≠ 0 ∧ (i : ℤ) ∣ n) := fun ⟨hi0, hdvd⟩ ↦ hi (Nat.mem_divisors.mpr
        ⟨Int.natCast_dvd.mp hdvd, Int.natAbs_ne_zero.mpr hn⟩)
      simp [hnot, hi]
  rw [hcongr, tsum_eq_sum (s := n.natAbs.divisors) (fun i hi ↦ by simp [hi])]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]

/-- Local anchor (`thm:fd-lift-core` (1)) for $n \in \mathbb{N}$ with $n \ge 1$:
$\mathcal{T}_a(n) = \sum_{d \mid n} a(d)$. -/
theorem fdLift_natCast_of_pos (a : ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    fdLift a (n : ℂ) = ∑ d ∈ n.divisors, a d := by
  have h := fdLift_intCast_of_ne_zero a (Int.natCast_ne_zero.mpr hn.ne')
  simpa [Int.natAbs_natCast] using h

/-- Local anchor (`thm:fd-lift-core` (1)) written as Dirichlet convolution `(a ⍟ 1) n`
for $n \ge 1$. -/
theorem fdLift_natCast_eq_convolution (a : ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    fdLift a (n : ℂ) = (a ⍟ 1) n := by
  rw [fdLift_natCast_of_pos a hn, LSeries.convolution_def]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal (f := fun d e ↦ a d * (1 : ℕ → ℂ) e)]
  simp only [Pi.one_apply, mul_one]

/-- Spectral factorization (`thm:fd-lift-core` (2)):
$\sum_{n \ge 1} \mathcal{T}_a(n) n^{-s} = \zeta(s) A(s)$ whenever $\Re s > 1$ and $A(s)$ converges
absolutely. -/
theorem LSeries_fdLift_natCast {a : ℕ → ℂ} {s : ℂ} (hs : 1 < s.re)
    (ha : LSeriesSummable a s) :
    LSeries (fun n ↦ fdLift a (n : ℂ)) s = riemannZeta s * LSeries a s := by
  have hcongr : LSeries (fun n ↦ fdLift a (n : ℂ)) s = LSeries (a ⍟ 1) s :=
    LSeries_congr (fun {n} hn ↦ fdLift_natCast_eq_convolution a (Nat.pos_of_ne_zero hn)) s
  rw [hcongr, LSeries_convolution' ha (LSeriesSummable_one_iff.mpr hs),
    LSeries_one_eq_riemannZeta hs, mul_comm]

/-- Spectral factorization (`thm:fd-lift-core` (2)) stated in terms of the abscissa of absolute
convergence `abscissaOfAbsConv a < s.re` and `1 < s.re`. -/
theorem LSeries_fdLift_natCast_of_abscissa {a : ℕ → ℂ} {s : ℂ}
    (hs1 : 1 < s.re) (hsa : LSeries.abscissaOfAbsConv a < s.re) :
    LSeries (fun n ↦ fdLift a (n : ℂ)) s = riemannZeta s * LSeries a s :=
  LSeries_fdLift_natCast hs1 (LSeriesSummable_of_abscissaOfAbsConv_lt_re hsa)

/-! ### Functional and Algebraic Properties (Section 3.2) -/

/-- Linearity of `fdLift`: $\mathcal{T}_{c_1 a_1 + c_2 a_2}(z) = c_1 \mathcal{T}_{a_1}(z) +
c_2 \mathcal{T}_{a_2}(z)$. -/
theorem fdLift_linear {a₁ a₂ : ℕ → ℂ} (h₁ : Summable (fun i : ℕ ↦ ‖a₁ (i + 1)‖))
    (h₂ : Summable (fun i : ℕ ↦ ‖a₂ (i + 1)‖)) (c₁ c₂ z : ℂ) :
    fdLift (fun i ↦ c₁ * a₁ i + c₂ * a₂ i) z = c₁ * fdLift a₁ z + c₂ * fdLift a₂ z := by
  have hs₁ := (summable_fdLift_term h₁ z).const_smul c₁
  have hs₂ := (summable_fdLift_term h₂ z).const_smul c₂
  rw [fdLift_def, fdLift_def, fdLift_def, ← tsum_mul_left, ← tsum_mul_left]
  change ∑' i : ℕ, (c₁ * a₁ i + c₂ * a₂ i) * fejerTerm z i =
    (∑' i : ℕ, c₁ • (a₁ i * fejerTerm z i)) + ∑' i : ℕ, c₂ • (a₂ i * fejerTerm z i)
  rw [← hs₁.tsum_add hs₂]
  refine tsum_congr fun i ↦ ?_
  simp only [smul_eq_mul]
  ring

/-- Additivity of `fdLift`. -/
theorem fdLift_add {a₁ a₂ : ℕ → ℂ} (h₁ : Summable (fun i : ℕ ↦ ‖a₁ (i + 1)‖))
    (h₂ : Summable (fun i : ℕ ↦ ‖a₂ (i + 1)‖)) (z : ℂ) :
    fdLift (fun i ↦ a₁ i + a₂ i) z = fdLift a₁ z + fdLift a₂ z := by
  have h := fdLift_linear h₁ h₂ 1 1 z
  simp only [one_mul] at h
  exact h

/-- Scalar multiplication of `fdLift`. -/
theorem fdLift_const_mul {a : ℕ → ℂ} (h : Summable (fun i : ℕ ↦ ‖a (i + 1)‖)) (c z : ℂ) :
    fdLift (fun i ↦ c * a i) z = c * fdLift a z := by
  have hs := summable_fdLift_term h z
  rw [fdLift_def, fdLift_def, ← hs.tsum_mul_left c]
  refine tsum_congr fun i ↦ ?_
  ring

/-- Möbius inversion at integers (Section 3.2): $(\mu * \mathcal{T}_a)(n) = a(n)$ for $n \ge 1$. -/
theorem convolution_moebius_fdLift (a : ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    ((fun k : ℕ ↦ (μ k : ℂ)) ⍟ (fun k : ℕ ↦ fdLift a (k : ℂ))) n = a n := by
  let g : ArithmeticFunction ℂ := _root_.toArithmeticFunction a
  have hlift : _root_.toArithmeticFunction (fun k : ℕ ↦ fdLift a (k : ℂ)) = g * ζ := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp only [_root_.toArithmeticFunction, ArithmeticFunction.coe_mk, hk, ↓reduceIte,
        ArithmeticFunction.coe_mul_zeta_apply]
      rw [fdLift_natCast_of_pos a (Nat.pos_of_ne_zero hk)]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      simp [g, _root_.toArithmeticFunction, hd0]
  have hmu : _root_.toArithmeticFunction (fun k : ℕ ↦ (μ k : ℂ)) = (μ : ArithmeticFunction ℂ) := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [_root_.toArithmeticFunction, hk]
  rw [LSeries.convolution, hmu, hlift, mul_left_comm, ArithmeticFunction.coe_moebius_mul_coe_zeta,
    mul_one]
  simp [g, _root_.toArithmeticFunction, hn.ne']

/-- Spectral Möbius inversion: $L(\mathcal{T}_a, s) / \zeta(s) = A(s)$ on $\Re s > 1$ when
$A(s)$ converges absolutely. -/
theorem LSeries_fdLift_div_riemannZeta {a : ℕ → ℂ} {s : ℂ} (hs : 1 < s.re)
    (ha : LSeriesSummable a s) :
    LSeries (fun n ↦ fdLift a (n : ℂ)) s / riemannZeta s = LSeries a s := by
  rw [LSeries_fdLift_natCast hs ha, mul_div_cancel_left₀ _ (riemannZeta_ne_zero_of_one_lt_re hs)]

/-- Logarithmic derivative identity (Section 3.2): if $M(s) = \zeta(s) A(s)$, $\Re s > 1$,
$\sigma_{\mathrm{abs}}(a) < \Re s$, and $A(s) \ne 0$, then
$-M'(s)/M(s) = -\zeta'(s)/\zeta(s) - A'(s)/A(s)$. -/
theorem neg_logDeriv_zeta_mul_LSeries {a : ℕ → ℂ} {s : ℂ} (hs1 : 1 < s.re)
    (hsa : LSeries.abscissaOfAbsConv a < s.re) (hAs : LSeries a s ≠ 0) :
    -logDeriv (fun u ↦ riemannZeta u * LSeries a u) s =
      -logDeriv riemannZeta s - logDeriv (LSeries a) s := by
  have hs_ne1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hs1
    exact lt_irrefl 1 hs1
  have hzeta_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs1
  have hzeta_diff : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs_ne1
  have ha_diff : DifferentiableAt ℂ (LSeries a) s := (LSeries_hasDerivAt hsa).differentiableAt
  change -logDeriv (riemannZeta * LSeries a) s = _
  rw [logDeriv_mul s hzeta_ne hAs hzeta_diff ha_diff]
  ring

/-- Divisor lattice algebra (Section 3.2):
$\phi_i(n)\,\phi_j(n) = \phi_{\mathrm{lcm}(i,j)}(n)$ for all $n \in \mathbb{Z}$ and $i, j \ge 1$. -/
theorem fejerTerm_intCast_mul (n : ℤ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    fejerTerm (n : ℂ) i * fejerTerm (n : ℂ) j = fejerTerm (n : ℂ) (Nat.lcm i j) := by
  have hi0 : i ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  have hlcm0 : Nat.lcm i j ≠ 0 := Nat.lcm_ne_zero hi0 hj0
  rw [fejerTerm_intCast, fejerTerm_intCast, fejerTerm_intCast]
  have hdvd : ((Nat.lcm i j : ℕ) : ℤ) ∣ n ↔ (i : ℤ) ∣ n ∧ (j : ℤ) ∣ n := by
    rw [← Int.natAbs_dvd_natAbs]
    simp [Int.natCast_dvd, Nat.lcm_dvd_iff]
  by_cases hid : (i : ℤ) ∣ n <;> by_cases hjd : (j : ℤ) ∣ n <;>
    simp [hi0, hj0, hlcm0, hdvd, hid, hjd]

/-! ### Divisor--Log Identity (`lem:divlog`) -/

/-- The divisor--log identity (`lem:divlog`):
$\sum_{d \mid n} \log d = (\tau * \Lambda)(n)$ for every $n \ge 1$, where $\tau = \sigma_0$. -/
theorem sum_divisors_log_eq_sigma_zero_mul_vonMangoldt {n : ℕ} (_hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, Real.log (d : ℝ) =
      ∑ x ∈ n.divisorsAntidiagonal, ((σ 0 x.1 : ℝ) * Λ x.2) := by
  have htau : (ζ : ArithmeticFunction ℝ) * ζ = ↑(σ 0) := by
    ext m
    rw [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.sigma_zero_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [hd0]
  have hconv : ((σ 0 : ArithmeticFunction ℝ) * Λ) n =
      ((ζ : ArithmeticFunction ℝ) * ArithmeticFunction.log) n := by
    rw [← htau, mul_assoc, ArithmeticFunction.zeta_mul_vonMangoldt]
  have h_lhs : ((ζ : ArithmeticFunction ℝ) * ArithmeticFunction.log) n =
      ∑ d ∈ n.divisors, Real.log (d : ℝ) := by
    rw [ArithmeticFunction.coe_zeta_mul_apply]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp [ArithmeticFunction.log_apply]
  have h_rhs : ((σ 0 : ArithmeticFunction ℝ) * Λ) n =
      ∑ x ∈ n.divisorsAntidiagonal, ((σ 0 x.1 : ℝ) * Λ x.2) := by
    rw [ArithmeticFunction.mul_apply]
    simp
  rw [← h_rhs, hconv, h_lhs]

/-! ### Section 5.4 Examples: Euler-Factor Design and Sample Numerics -/

/-- Weight sequence $a_1(n) = n^{-2}$ for Example 1 (`a_1(0) = 0`). -/
@[expose] noncomputable def weightInvSq (n : ℕ) : ℂ :=
  if n = 0 then 0 else ((n : ℂ) ^ 2)⁻¹

/-- Weight sequence $a_2(n) = \chi_4(n) n^{-2}$ for Example 2 (`a_2(0) = 0`). -/
@[expose] noncomputable def weightChi4InvSq (n : ℕ) : ℂ :=
  if n = 0 then 0 else (ZMod.χ₄ n : ℂ) / (n : ℂ) ^ 2

private noncomputable def weightInvSqAF : ArithmeticFunction ℂ :=
  ⟨weightInvSq, by simp [weightInvSq]⟩

private noncomputable def weightChi4InvSqAF : ArithmeticFunction ℂ :=
  ⟨weightChi4InvSq, by simp [weightChi4InvSq]⟩

private lemma isMultiplicative_weightInvSqAF : weightInvSqAF.IsMultiplicative := by
  refine ⟨by simp [weightInvSqAF, weightInvSq], fun {a b} _ ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp [weightInvSqAF, weightInvSq]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [weightInvSqAF, weightInvSq]
  have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [weightInvSqAF, ArithmeticFunction.coe_mk, weightInvSq, hab0, ha, hb, ↓reduceIte,
    Nat.cast_mul]
  ring

private lemma isMultiplicative_weightChi4InvSqAF : weightChi4InvSqAF.IsMultiplicative := by
  refine ⟨by simp [weightChi4InvSqAF, weightChi4InvSq], fun {a b} _ ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp [weightChi4InvSqAF, weightChi4InvSq]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [weightChi4InvSqAF, weightChi4InvSq]
  have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [weightChi4InvSqAF, ArithmeticFunction.coe_mk, weightChi4InvSq, hab0, ha, hb,
    ↓reduceIte, Nat.cast_mul, map_mul, Int.cast_mul]
  ring

/-- The primitive character mod 4 lifted to a complex `DirichletCharacter ℂ 4`. -/
@[expose] noncomputable def chi4Complex : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

@[simp] theorem chi4Complex_natCast (n : ℕ) : chi4Complex n = (ZMod.χ₄ n : ℂ) := rfl

theorem chi4Complex_ne_one : chi4Complex ≠ 1 := by
  intro h
  have h3 := congrFun (congrArg DFunLike.coe h) (3 : ZMod 4)
  change (ZMod.χ₄ (3 : ZMod 4) : ℂ) = (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) at h3
  have h1 : (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) = 1 :=
    MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))
  have hval : ZMod.χ₄ (3 : ZMod 4) = -1 := rfl
  norm_num [hval, h1] at h3

theorem summable_norm_weightInvSq_succ :
    Summable (fun i : ℕ ↦ ‖weightInvSq (i + 1)‖) := by
  have hp : Summable (fun i : ℕ ↦ (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num)).comp_injective Nat.succ_injective
  refine hp.congr fun i ↦ ?_
  simp only [weightInvSq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    norm_inv, norm_pow, Complex.norm_natCast]

private lemma norm_chi4_natCast_le_one (n : ℕ) : ‖(ZMod.χ₄ n : ℂ)‖ ≤ 1 := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

theorem summable_norm_weightChi4InvSq_succ :
    Summable (fun i : ℕ ↦ ‖weightChi4InvSq (i + 1)‖) := by
  refine summable_norm_weightInvSq_succ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
  have hden_nn : 0 ≤ (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  simp only [weightChi4InvSq, weightInvSq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte, div_eq_mul_inv, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  exact mul_le_of_le_one_left hden_nn (norm_chi4_natCast_le_one (i + 1))

/-- Example 1 integer evaluation: $\mathcal{T}_{n^{-2}}(n) = \sigma_{-2}(n) = \sigma_2(n) / n^2$. -/
theorem fdLift_weightInvSq_natCast {n : ℕ} (hn : 0 < n) :
    fdLift weightInvSq (n : ℂ) = ((σ 2 n : ℝ) : ℂ) / (n : ℂ) ^ 2 := by
  rw [fdLift_natCast_of_pos weightInvSq hn]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [ArithmeticFunction.sigma_eq_sum_div]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hnd : ((n / d : ℕ) : ℂ) = (n : ℂ) / (d : ℂ) := by
    rw [Nat.cast_div hd_dvd (Nat.cast_ne_zero.mpr hd0)]
  simp only [weightInvSq, hd0, ↓reduceIte, hnd]
  field_simp [hn0, Nat.cast_ne_zero.mpr hd0]

/-- Example 1 Euler product factorization at $n \ge 1$. -/
theorem fdLift_weightInvSq_eulerProduct {n : ℕ} (hn : 0 < n) :
    fdLift weightInvSq (n : ℂ) = ∏ p ∈ n.primeFactors,
      (1 - (p : ℂ) ^ (-2 * ((n.factorization p : ℤ) + 1))) / (1 - (p : ℂ) ^ (-2 : ℤ)) := by
  rw [fdLift_natCast_of_pos weightInvSq hn]
  have hzf := (ArithmeticFunction.isMultiplicative_zeta.natCast.mul
    isMultiplicative_weightInvSqAF).multiplicative_factorization _ hn.ne'
  have hlhs : ((ζ : ArithmeticFunction ℂ) * weightInvSqAF) n =
      ∑ d ∈ n.divisors, weightInvSq d := by
    rw [ArithmeticFunction.coe_zeta_mul_apply]
    rfl
  rw [← hlhs, hzf, Finsupp.prod, n.support_factorization]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
  let r : ℂ := ((p : ℂ) ^ 2)⁻¹
  have hr1 : r ≠ 1 := by
    intro hr
    have hnorm := congrArg norm hr
    simp only [r, norm_inv, norm_pow, Complex.norm_natCast, norm_one] at hnorm
    have hsq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have hinv : ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    linarith
  rw [ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hpp]
  have hgeom : ∑ i ∈ Finset.range (n.factorization p + 1), weightInvSqAF (p ^ i) =
      ∑ i ∈ Finset.range (n.factorization p + 1), r ^ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpi : p ^ i ≠ 0 := pow_ne_zero i hpp.ne_zero
    simp only [weightInvSqAF, ArithmeticFunction.coe_mk, weightInvSq, hpi, ↓reduceIte, r,
      Nat.cast_pow, inv_pow]
    congr 1
    ring
  rw [hgeom, geom_sum_eq hr1]
  have h1 : 1 - r = 1 - (p : ℂ) ^ (-2 : ℤ) := by simp [r, zpow_neg]
  have hk : r ^ (n.factorization p + 1) = (p : ℂ) ^ (-2 * ((n.factorization p : ℤ) + 1)) := by
    have hexp : (-2 : ℤ) * ((n.factorization p : ℤ) + 1) =
        -((2 * (n.factorization p + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, zpow_neg, zpow_natCast, pow_mul]
    simp [r, inv_pow]
  rw [← h1, ← hk]
  have hden : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.symm
  have hr_sub : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  field_simp [hden, hr_sub]
  ring

/-- Example 1 spectral identity: $A_1(s) = \zeta(s + 2)$ for $\Re s > -1$, and
$\sum_{n \ge 1} \mathcal{T}_{n^{-2}}(n) n^{-s} = \zeta(s) \zeta(s + 2)$ for $\Re s > 1$. -/
theorem LSeries_weightInvSq {s : ℂ} (hs : -1 < s.re) :
    LSeries weightInvSq s = riemannZeta (s + 2) := by
  have hs2 : 1 < (s + 2).re := by simp; linarith
  rw [zeta_eq_tsum_one_div_nat_cpow hs2, LSeries_def₀ (by simp [weightInvSq])]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [weightInvSq, Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs2)]
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [weightInvSq, hn, ↓reduceIte, one_div]
    rw [Complex.cpow_add _ _ hn0, Complex.cpow_ofNat]
    ring

theorem LSeries_fdLift_weightInvSq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ fdLift weightInvSq (n : ℂ)) s = riemannZeta s * riemannZeta (s + 2) := by
  have hsum : LSeriesSummable weightInvSq s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn ↦ ?_) hs
    simp only [weightInvSq, hn, ↓reduceIte, norm_inv, norm_pow, Complex.norm_natCast]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      nlinarith
    exact inv_le_one_of_one_le₀ hn1
  rw [LSeries_fdLift_natCast hs hsum, LSeries_weightInvSq (by linarith)]

/-- Example 1 special value $A_1(1) = \zeta(3)$. -/
theorem LSeries_weightInvSq_one : LSeries weightInvSq 1 = riemannZeta 3 := by
  simpa [show (1 : ℂ) + 2 = 3 by norm_num] using LSeries_weightInvSq (s := 1) (by norm_num)

/-- Example 1 prime-power table (`p^k ∈ {2, 4, 3, 9, 5, 25}`). -/
theorem fdLift_weightInvSq_table :
    fdLift weightInvSq 2 = 5 / 4 ∧
      fdLift weightInvSq 4 = 21 / 16 ∧
      fdLift weightInvSq 3 = 10 / 9 ∧
      fdLift weightInvSq 9 = 91 / 81 ∧
      fdLift weightInvSq 5 = 26 / 25 ∧
      fdLift weightInvSq 25 = 651 / 625 := by
  have h2 : fdLift weightInvSq ((2 : ℕ) : ℂ) = _ :=
    fdLift_natCast_of_pos weightInvSq (by norm_num)
  have h4 : fdLift weightInvSq ((4 : ℕ) : ℂ) = _ :=
    fdLift_natCast_of_pos weightInvSq (by norm_num)
  have h3 : fdLift weightInvSq ((3 : ℕ) : ℂ) = _ :=
    fdLift_natCast_of_pos weightInvSq (by norm_num)
  have h9 : fdLift weightInvSq ((9 : ℕ) : ℂ) = _ :=
    fdLift_natCast_of_pos weightInvSq (by norm_num)
  have h5 : fdLift weightInvSq ((5 : ℕ) : ℂ) = _ :=
    fdLift_natCast_of_pos weightInvSq (by norm_num)
  have h25 : fdLift weightInvSq ((25 : ℕ) : ℂ) = _ :=
    fdLift_natCast_of_pos weightInvSq (by norm_num)
  norm_num only [Nat.cast_ofNat] at h2 h4 h3 h9 h5 h25
  rw [h2, h4, h3, h9, h5, h25]
  norm_num [weightInvSq, show Nat.divisors 2 = {1, 2} by decide,
    show Nat.divisors 4 = {1, 2, 4} by decide,
    show Nat.divisors 3 = {1, 3} by decide,
    show Nat.divisors 9 = {1, 3, 9} by decide,
    show Nat.divisors 5 = {1, 5} by decide,
    show Nat.divisors 25 = {1, 5, 25} by decide]

/-- Example 2 integer evaluation:
$\mathcal{T}_{\chi_4(n)n^{-2}}(n) = \sum_{d \mid n} \chi_4(d) d^{-2}$. -/
theorem fdLift_weightChi4InvSq_natCast {n : ℕ} (hn : 0 < n) :
    fdLift weightChi4InvSq (n : ℂ) =
      ∑ d ∈ n.divisors, (ZMod.χ₄ d : ℂ) / (d : ℂ) ^ 2 := by
  rw [fdLift_natCast_of_pos weightChi4InvSq hn]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  simp [weightChi4InvSq, hd0]

/-- Example 2 Euler factorization over odd prime factors (`p = 2` contributes `1`). -/
theorem fdLift_weightChi4InvSq_eulerProduct {n : ℕ} (hn : 0 < n) :
    fdLift weightChi4InvSq (n : ℂ) =
      ∏ p ∈ n.primeFactors with p ≠ 2,
        (1 - ((ZMod.χ₄ p : ℂ) / (p : ℂ) ^ 2) ^ (n.factorization p + 1)) /
          (1 - (ZMod.χ₄ p : ℂ) / (p : ℂ) ^ 2) := by
  rw [fdLift_natCast_of_pos weightChi4InvSq hn]
  have hzf := (ArithmeticFunction.isMultiplicative_zeta.natCast.mul
    isMultiplicative_weightChi4InvSqAF).multiplicative_factorization _ hn.ne'
  have hlhs : ((ζ : ArithmeticFunction ℂ) * weightChi4InvSqAF) n =
      ∑ d ∈ n.divisors, weightChi4InvSq d := by
    rw [ArithmeticFunction.coe_zeta_mul_apply]
    rfl
  rw [← hlhs, hzf, Finsupp.prod, n.support_factorization]
  have hprod : ∏ p ∈ n.primeFactors,
        ((ζ : ArithmeticFunction ℂ) * weightChi4InvSqAF) (p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors with p ≠ 2,
        ((ζ : ArithmeticFunction ℂ) * weightChi4InvSqAF) (p ^ n.factorization p) := by
    rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p ↦ p ≠ 2)]
    suffices h2 : ∏ p ∈ n.primeFactors with ¬ p ≠ 2,
        ((ζ : ArithmeticFunction ℂ) * weightChi4InvSqAF) (p ^ n.factorization p) = 1 by
      rw [h2, mul_one]
    refine Finset.prod_eq_one fun p hp ↦ ?_
    simp only [Finset.mem_filter, not_not] at hp
    rcases hp with ⟨_, rfl⟩
    rw [ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow Nat.prime_two,
      Finset.sum_range_succ']
    have hsum0 : ∑ i ∈ Finset.range (n.factorization 2),
        weightChi4InvSqAF (2 ^ (i + 1)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h2ne : 2 ^ (i + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      have hχ2 : ZMod.χ₄ (2 ^ (i + 1) : ℕ) = 0 := by
        rw [ZMod.χ₄_nat_eq_if_mod_four]
        simp [pow_succ']
      simp only [weightChi4InvSqAF, ArithmeticFunction.coe_mk, weightChi4InvSq, h2ne, ↓reduceIte,
        hχ2, Int.cast_zero, zero_div]
    rw [hsum0, zero_add]
    simp [weightChi4InvSqAF, weightChi4InvSq]
  rw [hprod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp.1
  have hr_ne : (ZMod.χ₄ p : ℂ) / (p : ℂ) ^ 2 ≠ 1 := by
    intro hr
    have hnorm := congrArg norm hr
    rw [norm_div, norm_pow, Complex.norm_natCast, norm_one] at hnorm
    have hχ : ‖(ZMod.χ₄ p : ℂ)‖ ≤ 1 := norm_chi4_natCast_le_one p
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hsq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have hlt : ‖(ZMod.χ₄ p : ℂ)‖ / (p : ℝ) ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  rw [ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hpp]
  have hsum : ∑ i ∈ Finset.range (n.factorization p + 1), weightChi4InvSqAF (p ^ i) =
      ∑ i ∈ Finset.range (n.factorization p + 1),
        ((ZMod.χ₄ p : ℂ) / (p : ℂ) ^ 2) ^ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpi : p ^ i ≠ 0 := pow_ne_zero i hpp.ne_zero
    simp only [weightChi4InvSqAF, ArithmeticFunction.coe_mk, weightChi4InvSq, hpi, ↓reduceIte,
      Nat.cast_pow, map_pow, Int.cast_pow, div_pow]
    congr 1
    ring
  rw [hsum, geom_sum_eq hr_ne]
  have hden : 1 - (ZMod.χ₄ p : ℂ) / (p : ℂ) ^ 2 ≠ 0 := sub_ne_zero.mpr hr_ne.symm
  have hnum : (ZMod.χ₄ p : ℂ) / (p : ℂ) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr_ne
  field_simp [hden, hnum]
  ring

/-- Example 2 2-adic vanishing:
$\mathcal{T}_{\chi_4(n)n^{-2}}(2^k m) = \mathcal{T}_{\chi_4(n)n^{-2}}(m)$ for odd $m$. -/
theorem fdLift_weightChi4InvSq_two_pow_mul (k : ℕ) {m : ℕ} (hm : Odd m) :
    fdLift weightChi4InvSq (((2 ^ k * m : ℕ) : ℂ)) = fdLift weightChi4InvSq (m : ℂ) := by
  have hm_pos : 0 < m := hm.pos
  have h2m_pos : 0 < 2 ^ k * m := mul_pos (pow_pos zero_lt_two k) hm_pos
  rw [fdLift_weightChi4InvSq_eulerProduct h2m_pos, fdLift_weightChi4InvSq_eulerProduct hm_pos]
  have hpf : (2 ^ k * m).primeFactors.filter (fun p ↦ p ≠ 2) =
      m.primeFactors.filter (fun p ↦ p ≠ 2) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨⟨hp, hpdvd, _⟩, hp2⟩
      have hpcop : Nat.Coprime p (2 ^ k) :=
        (hp.coprime_iff_not_dvd.mpr fun (hp2d : p ∣ 2) ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp
          Nat.prime_two).mp hp2d)).pow_right k
      exact ⟨⟨hp, hpcop.dvd_of_dvd_mul_left hpdvd, hm_pos.ne'⟩, hp2⟩
    · rintro ⟨⟨hp, hpdvd, _⟩, hp2⟩
      exact ⟨⟨hp, hpdvd.trans (dvd_mul_left m (2 ^ k)), h2m_pos.ne'⟩, hp2⟩
  refine Finset.prod_congr hpf fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  have hfac : (2 ^ k * m).factorization p = m.factorization p := by
    rw [Nat.factorization_mul (pow_ne_zero k two_ne_zero) hm_pos.ne', Finsupp.coe_add,
      Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply,
      ite_eq_right (fun h ↦ hp.2 h.symm), mul_zero, zero_add]
  rw [hfac]

/-- Example 2 spectral identity: $A_2(s) = L(s + 2, \chi_4)$ for $\Re s > -1$ and
$\sum_{n \ge 1} \mathcal{T}_{\chi_4(n)n^{-2}}(n) n^{-s} = \zeta(s) L(s + 2, \chi_4)$ for
$\Re s > 1$. -/
theorem LSeries_weightChi4InvSq {s : ℂ} (hs : -1 < s.re) :
    LSeries weightChi4InvSq s = chi4Complex.LFunction (s + 2) := by
  have hs2 : 1 < (s + 2).re := by simp; linarith
  have h0 : chi4Complex (0 : ZMod 4) = 0 := by simp [chi4Complex]
  have h0' : (fun n : ℕ ↦ chi4Complex n) 0 = 0 := by simp [h0]
  rw [DirichletCharacter.LFunction_eq_LSeries chi4Complex hs2,
    LSeries_def₀ (by simp [weightChi4InvSq]), LSeries_def₀ h0']
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [weightChi4InvSq, h0]
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [weightChi4InvSq, hn, ↓reduceIte, chi4Complex_natCast]
    rw [Complex.cpow_add _ _ hn0, Complex.cpow_ofNat]
    ring

theorem LSeries_fdLift_weightChi4InvSq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ fdLift weightChi4InvSq (n : ℂ)) s =
      riemannZeta s * chi4Complex.LFunction (s + 2) := by
  have hsum : LSeriesSummable weightChi4InvSq s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn ↦ ?_) hs
    simp only [weightChi4InvSq, hn, ↓reduceIte, norm_div, norm_pow, Complex.norm_natCast]
    have hχ : ‖(ZMod.χ₄ n : ℂ)‖ ≤ 1 := norm_chi4_natCast_le_one n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      nlinarith
    exact div_le_one_of_le₀ (hχ.trans hn1) (by positivity)
  rw [LSeries_fdLift_natCast hs hsum, LSeries_weightChi4InvSq (by linarith)]

private lemma chi4_cast_eq_sin_pi_div_two (n : ℕ) :
    (ZMod.χ₄ n : ℝ) = Real.sin (π * (n : ℝ) / 2) := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have h2 : n % 2 = 0 := by omega
    simp only [h2, ↓reduceIte, Int.cast_zero]
    obtain ⟨k, rfl⟩ : 2 ∣ n := Nat.dvd_of_mod_eq_zero h2
    rw [show π * ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) * π by push_cast; ring,
      Real.sin_nat_mul_pi]
  · have h2 : n % 2 ≠ 0 := by omega
    simp only [h2, h, ↓reduceIte, Int.cast_one]
    have hk : ∃ k : ℕ, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    rcases hk with ⟨k, rfl⟩
    rw [show π * ((4 * k + 1 : ℕ) : ℝ) / 2 = π / 2 + (k : ℝ) * (2 * π) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  · have h2 : n % 2 = 0 := by omega
    simp only [h2, ↓reduceIte, Int.cast_zero]
    obtain ⟨k, rfl⟩ : 2 ∣ n := Nat.dvd_of_mod_eq_zero h2
    rw [show π * ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) * π by push_cast; ring,
      Real.sin_nat_mul_pi]
  · have h2 : n % 2 ≠ 0 := by omega
    have h4 : n % 4 ≠ 1 := by omega
    simp only [h2, h4, ↓reduceIte, Int.cast_neg, Int.cast_one]
    have hk : ∃ k : ℕ, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    rcases hk with ⟨k, rfl⟩
    rw [show π * ((4 * k + 3 : ℕ) : ℝ) / 2 = (3 * π / 2) + (k : ℝ) * (2 * π) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi,
      show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]

/-- Example 2 special value $A_2(1) = L(3, \chi_4) = \pi^3 / 32$. -/
theorem LSeries_weightChi4InvSq_one :
    LSeries weightChi4InvSq 1 = chi4Complex.LFunction 3 ∧
      LSeries weightChi4InvSq 1 = ((π ^ 3 / 32 : ℝ) : ℂ) := by
  have h1 : LSeries weightChi4InvSq 1 = chi4Complex.LFunction 3 := by
    simpa [show (1 : ℂ) + 2 = 3 by norm_num] using LSeries_weightChi4InvSq (s := 1) (by norm_num)
  refine ⟨h1, ?_⟩
  have h0 : chi4Complex (0 : ZMod 4) = 0 := by simp [chi4Complex]
  have h0' : (fun n : ℕ ↦ chi4Complex n) 0 = 0 := by simp [h0]
  rw [h1, DirichletCharacter.LFunction_eq_LSeries chi4Complex (by norm_num), LSeries_def₀ h0']
  have hsum : HasSum (fun n : ℕ ↦ ((ZMod.χ₄ n : ℂ) / (n : ℂ) ^ 3))
      ((π ^ 3 / 32 : ℝ) : ℂ) := by
    have hreal : HasSum (fun n : ℕ ↦ (ZMod.χ₄ n : ℝ) / (n : ℝ) ^ 3) (π ^ 3 / 32) := by
      refine hasSum_L_function_mod_four_eval_three.congr_fun fun n ↦ ?_
      rw [chi4_cast_eq_sin_pi_div_two, one_div, inv_mul_eq_div]
    exact (Complex.ofRealCLM.hasSum hreal).congr_fun fun n ↦ by simp
  rw [hsum.tsum_eq.symm]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [h0]
  · simp [div_eq_mul_inv]

/-- Example 2 comparative table for odd $n \in \{1, 3, 5, 7, 9, 11\}$. -/
theorem fdLift_weightChi4InvSq_table :
    fdLift weightChi4InvSq 1 = 1 ∧
      fdLift weightChi4InvSq 3 = 8 / 9 ∧
      fdLift weightChi4InvSq 5 = 26 / 25 ∧
      fdLift weightChi4InvSq 7 = 48 / 49 ∧
      fdLift weightChi4InvSq 9 = 73 / 81 ∧
      fdLift weightChi4InvSq 11 = 120 / 121 := by
  have h1 := fdLift_natCast_of_pos weightChi4InvSq (n := 1) (by norm_num)
  have h3 := fdLift_natCast_of_pos weightChi4InvSq (n := 3) (by norm_num)
  have h5 := fdLift_natCast_of_pos weightChi4InvSq (n := 5) (by norm_num)
  have h7 := fdLift_natCast_of_pos weightChi4InvSq (n := 7) (by norm_num)
  have h9 := fdLift_natCast_of_pos weightChi4InvSq (n := 9) (by norm_num)
  have h11 := fdLift_natCast_of_pos weightChi4InvSq (n := 11) (by norm_num)
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at h1 h3 h5 h7 h9 h11
  rw [h1, h3, h5, h7, h9, h11]
  have hv1 : (ZMod.χ₄ (1 : ℕ) : ℂ) = 1 := by
    rw [ZMod.χ₄_nat_one_mod_four (by norm_num)]; norm_num
  have hv3 : (ZMod.χ₄ (3 : ℕ) : ℂ) = -1 := by
    rw [ZMod.χ₄_nat_three_mod_four (by norm_num)]; norm_num
  have hv5 : (ZMod.χ₄ (5 : ℕ) : ℂ) = 1 := by
    rw [ZMod.χ₄_nat_one_mod_four (by norm_num)]; norm_num
  have hv7 : (ZMod.χ₄ (7 : ℕ) : ℂ) = -1 := by
    rw [ZMod.χ₄_nat_three_mod_four (by norm_num)]; norm_num
  have hv9 : (ZMod.χ₄ (9 : ℕ) : ℂ) = 1 := by
    rw [ZMod.χ₄_nat_one_mod_four (by norm_num)]; norm_num
  have hv11 : (ZMod.χ₄ (11 : ℕ) : ℂ) = -1 := by
    rw [ZMod.χ₄_nat_three_mod_four (by norm_num)]; norm_num
  norm_num [weightChi4InvSq,
    show Nat.divisors 1 = {1} by decide,
    show Nat.divisors 3 = {1, 3} by decide,
    show Nat.divisors 5 = {1, 5} by decide,
    show Nat.divisors 7 = {1, 7} by decide,
    show Nat.divisors 9 = {1, 3, 9} by decide,
    show Nat.divisors 11 = {1, 11} by decide,
    hv1, hv3, hv5, hv7, hv9, hv11]

end Papers.arxiv_2509_12297
