module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique de Amo, José Juan Quesada-Molina,
   Manuel Úbeda-Flores, "Total positivity and dependence of order statistics", arXiv:2501.08939,
   https://arxiv.org/abs/2501.08939, DOI: https://doi.org/10.3934/math.20231570. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.HasLaw
public import PaperLib.Statistics.Dependence.OrderStatistics
public import PaperLib.Statistics.Survival.MonotoneHazard

import Mathlib.Probability.Distributions.Exponential
import Papers.arxiv_2501_08939.OrderStatPLRDAndCIS

/-!
# Order Statistics and Spacings under DFR Distributions (Section 4)

Formalization of Propositions 11 and 14 of de Amo, Quesada-Molina, and Úbeda-Flores (2023),
*Total positivity and dependence of order statistics* (`arXiv:2501.08939v1`, Section 4):

1. **Regularized Incomplete Beta Tail Polynomial (`betaTailPoly`)**:
   - `Papers.arxiv_2501_08939.betaTailPoly`: the incomplete Beta cumulative distribution
     function $I_r(b + 1, a + 1) = \frac{(a + b + 1)!}{a!\,b!} \int_0^r u^b (1 - u)^a \, du$
     in closed polynomial form.
   - `Papers.arxiv_2501_08939.monotoneOn_betaTailPoly`,
     `Papers.arxiv_2501_08939.betaTailPoly_zero`, `Papers.arxiv_2501_08939.betaTailPoly_one`:
     monotonicity on $[0, 1]$ and endpoint normalization $I_0 = 0$, $I_1 = 1$.
2. **PRD of Order-Statistic Differences under DFR (Proposition 11)**:
   - `Papers.arxiv_2501_08939.orderStatDiff_isPosRegressionDep_of_isDFR`: for an i.i.d. sample
     of size $d \ge 2$ from a DFR distribution supported on $[0, \infty)$ with Lebesgue density
     $f$, and any $0 \le i < j < d$, $\mathrm{PRD}(X_{(j)} - X_{(i)} \mid X_{(i)})$.
   - `Papers.arxiv_2501_08939.orderStatDiff_isPosRegressionDep_of_isDFR_on_Ici`: general
     lower-bounded support version for any $a \in \mathbb{R}$ with $\mu((-\infty, a)) = 0$ and
     DFR residual-survival monotonicity on $[a, \infty)$.
3. **CIS of Order-Statistic Spacings under DFR (Proposition 14)**:
   - `Papers.arxiv_2501_08939.orderStatSpacing`: the order-statistic spacings $D_0 = X_{(0)}$
     and $D_k = X_{(k)} - X_{(k - 1)}$ for $1 \le k < d$.
   - `Papers.arxiv_2501_08939.orderStatSpacing_isCondIncInSeq_of_isDFR`: when the parent
     distribution is DFR and supported on $[0, \infty)$, the spacings $D_0, \dots, D_{d-1}$ are
     conditionally increasing in sequence ($\mathrm{CIS}$).
   - `Papers.arxiv_2501_08939.orderStatSpacing_isCondIncInSeq_of_isDFR_on_Ici`: general
     lower-bounded support version for any $a \in \mathbb{R}$ with $\mu((-\infty, a)) = 0$ and
     DFR residual-survival monotonicity on $[a, \infty)$.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace Papers.arxiv_2501_08939

/-! ### 1. Regularized Incomplete Beta Tail Polynomial -/

section BetaTail

/-- Closed-form polynomial expression for the regularized incomplete Beta function
$I_r(b + 1, a + 1) = \frac{(a + b + 1)!}{a!\,b!} \int_0^r (1 - u)^a u^b \, du$. -/
@[expose] noncomputable def betaTailPoly (a b : ℕ) (r : ℝ) : ℝ :=
  (((a + b + 1).factorial / (a.factorial * b.factorial) : ℕ) : ℝ) *
    ∑ k ∈ Finset.range (a + 1),
      ((-1 : ℝ) ^ k * (a.choose k : ℝ) / ((b + k + 1 : ℕ) : ℝ)) * r ^ (b + k + 1)

/-- `betaTailPoly a b 0 = 0`. -/
@[simp]
theorem betaTailPoly_zero (a b : ℕ) : betaTailPoly a b 0 = 0 := by
  simp [betaTailPoly]

/-- Derivative of `betaTailPoly a b` at any `u : ℝ`. -/
theorem hasDerivAt_betaTailPoly (a b : ℕ) (u : ℝ) :
    HasDerivAt (betaTailPoly a b)
      ((((a + b + 1).factorial / (a.factorial * b.factorial) : ℕ) : ℝ) *
        (1 - u) ^ a * u ^ b) u := by
  have hterm : ∀ k ∈ Finset.range (a + 1),
      HasDerivAt (fun x : ℝ ↦
        ((-1 : ℝ) ^ k * (a.choose k : ℝ) / ((b + k + 1 : ℕ) : ℝ)) * x ^ (b + k + 1))
        ((-1 : ℝ) ^ k * (a.choose k : ℝ) * u ^ (b + k)) u := by
    intro k _
    have hpow := (hasDerivAt_pow (b + k + 1) u).const_mul
      ((-1 : ℝ) ^ k * (a.choose k : ℝ) / ((b + k + 1 : ℕ) : ℝ))
    have hne : ((b + k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    convert hpow using 1
    simp only [Nat.add_sub_cancel]; field_simp [hne]
  have hsum := (HasDerivAt.sum hterm).const_mul
    (((a + b + 1).factorial / (a.factorial * b.factorial) : ℕ) : ℝ)
  have hderiv_eq :
      (((a + b + 1).factorial / (a.factorial * b.factorial) : ℕ) : ℝ) * (1 - u) ^ a * u ^ b =
      (((a + b + 1).factorial / (a.factorial * b.factorial) : ℕ) : ℝ) *
        ∑ k ∈ Finset.range (a + 1), (-1 : ℝ) ^ k * (a.choose k : ℝ) * u ^ (b + k) := by
    have hbinom : (1 - u) ^ a =
        ∑ k ∈ Finset.range (a + 1), (-1 : ℝ) ^ k * (a.choose k : ℝ) * u ^ k := by
      rw [sub_eq_neg_add, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
    rw [hbinom]
    induction Finset.range (a + 1) using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk, mul_add, add_mul, ih, pow_add]; ring
  rw [hderiv_eq]
  convert hsum using 1
  ext y
  simp [betaTailPoly, Finset.sum_apply]

/-- `betaTailPoly a b` is monotone on `[0, 1]`. -/
theorem monotoneOn_betaTailPoly (a b : ℕ) :
    MonotoneOn (betaTailPoly a b) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) ?_ ?_ ?_
  · exact fun u _ ↦ (hasDerivAt_betaTailPoly a b u).continuousAt.continuousWithinAt
  · exact fun u _ ↦ (hasDerivAt_betaTailPoly a b u).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Icc] at hu; rw [(hasDerivAt_betaTailPoly a b u).deriv]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (sub_nonneg.mpr hu.2.le) a)) (pow_nonneg hu.1.le b)

/-- Normalization `betaTailPoly a b 1 = 1` for all `a, b : ℕ`. -/
@[simp]
theorem betaTailPoly_one (a b : ℕ) : betaTailPoly a b 1 = 1 := by
  have hftc :
      ∫ u in (0 : ℝ)..1,
        (((a + b + 1).factorial / (a.factorial * b.factorial) : ℕ) : ℝ) * (1 - u) ^ a * u ^ b =
        betaTailPoly a b 1 := by
    have hcont : Continuous fun u : ℝ ↦
        (((a + b + 1).factorial / (a.factorial * b.factorial) : ℕ) : ℝ) * (1 - u) ^ a * u ^ b := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hasDerivAt_betaTailPoly a b u)
      (hcont.intervalIntegrable 0 1), betaTailPoly_zero, sub_zero]
  rw [← hftc]
  suffices h_ind : ∀ (a b : ℕ),
      ∫ u in (0 : ℝ)..1,
        (((a + b + 1).factorial / (a.factorial * b.factorial) : ℕ) : ℝ) *
          (1 - u) ^ a * u ^ b = 1 from
    h_ind a b
  intro a
  induction a with
  | zero =>
    intro b
    have hconst :
        (((0 + b + 1).factorial / ((0 : ℕ).factorial * b.factorial) : ℕ) : ℝ) =
          ((b + 1 : ℕ) : ℝ) := by
      simp only [zero_add, Nat.factorial_zero, one_mul, Nat.factorial_succ,
        Nat.mul_div_cancel _ (Nat.factorial_pos b)]
    simp_rw [hconst, pow_zero, mul_one]
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero b),
      one_pow, sub_zero]
    have hne : (b : ℝ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
    push_cast; field_simp [hne]
  | succ a ih =>
    intro b
    have hne (n : ℕ) : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hb1 : ((b + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
    have hu : ∀ u ∈ ([[0, 1]] : Set ℝ),
        HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (a + 1)) (-((a + 1 : ℕ) : ℝ) * (1 - u) ^ a) u :=
      fun u _ ↦ by
        convert ((hasDerivAt_id u).const_sub (1 : ℝ)).pow (a + 1) using 1
        · funext t; simp [pow_succ']
        · simp only [id_eq, Nat.add_sub_cancel]; ring
    have hv : ∀ u ∈ ([[0, 1]] : Set ℝ),
        HasDerivAt (fun t : ℝ ↦ t ^ (b + 1) / ((b + 1 : ℕ) : ℝ)) (u ^ b) u := fun u _ ↦ by
      convert (hasDerivAt_pow (b + 1) u).div_const ((b + 1 : ℕ) : ℝ) using 1
      simp only [Nat.add_sub_cancel]; field_simp [hb1]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero a), zero_mul, zero_div, sub_zero,
      zero_pow (Nat.succ_ne_zero b), mul_zero] at hibp
    have hstep : ∫ u in (0 : ℝ)..1, (1 - u) ^ (a + 1) * u ^ b =
        (((a + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) *
          ∫ u in (0 : ℝ)..1, (1 - u) ^ a * u ^ (b + 1) := by
      have h1 : ∫ u in (0 : ℝ)..1, (-((a + 1 : ℕ) : ℝ) * (1 - u) ^ a) *
            (u ^ (b + 1) / ((b + 1 : ℕ) : ℝ)) =
          -(((a + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) *
            ∫ u in (0 : ℝ)..1, (1 - u) ^ a * u ^ (b + 1) := by
        simp_rw [show ∀ u : ℝ, (-((a + 1 : ℕ) : ℝ) * (1 - u) ^ a) *
            (u ^ (b + 1) / ((b + 1 : ℕ) : ℝ)) =
            (-(((a + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ))) * ((1 - u) ^ a * u ^ (b + 1)) from
            fun u ↦ by ring, intervalIntegral.integral_const_mul]
      linarith
    have hdvd1 : (a + 1).factorial * b.factorial ∣ (a + 1 + b + 1).factorial :=
      (Nat.factorial_mul_factorial_dvd_factorial_add (a + 1) b).trans
        (Nat.factorial_dvd_factorial (by omega))
    have hdvd2 : a.factorial * (b + 1).factorial ∣ (a + (b + 1) + 1).factorial :=
      (Nat.factorial_mul_factorial_dvd_factorial_add a (b + 1)).trans
        (Nat.factorial_dvd_factorial (by omega))
    have hcoeff :
        (((a + 1 + b + 1).factorial / ((a + 1).factorial * b.factorial) : ℕ) : ℝ) *
            (((a + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) =
          (((a + (b + 1) + 1).factorial / (a.factorial * (b + 1).factorial) : ℕ) : ℝ) := by
      rw [Nat.cast_div hdvd1 (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _)
          (Nat.factorial_ne_zero _))),
        Nat.cast_div hdvd2 (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _)
          (Nat.factorial_ne_zero _))),
        show a + 1 + b + 1 = a + (b + 1) + 1 by omega, Nat.factorial_succ a, Nat.factorial_succ b,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      field_simp [hne a, hne b, Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a), hb1]
    have hih := ih (b + 1)
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul] at hih ⊢
    rw [hstep, ← mul_assoc, hcoeff, hih]

end BetaTail
/-! ### 2. Proposition 11: PRD of Order-Statistic Differences under DFR -/

section OrderStatDiffPRD

/-- Conditional density of $X_{(j)} - X_{(i)}$ given $X_{(i)} = x$ for $i < j < d$ when
$S_\mu(x) > 0$. -/
private noncomputable def diffCondDens (d i j : ℕ) (μ : Measure ℝ) (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if 0 ≤ y then
    let a := j - i - 1
    let b := d - j - 1
    (((a + b + 1).factorial / (a.factorial * b.factorial) : ℕ) : ℝ) *
      (1 - survivalFun μ (x + y) / survivalFun μ x) ^ a *
      (survivalFun μ (x + y) / survivalFun μ x) ^ b * (f (x + y) / survivalFun μ x)
  else 0

private lemma diffCondDens_nonneg {d i j : ℕ} {μ : Measure ℝ} {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ f t)
    (x y : ℝ) : 0 ≤ diffCondDens d i j μ f x y := by
  dsimp [diffCondDens]
  split_ifs with hy
  · refine mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg ?_ _))
      (pow_nonneg (div_nonneg (survivalFun_nonneg μ _) (survivalFun_nonneg μ _)) _))
      (div_nonneg (hf_nn _) (survivalFun_nonneg μ _))
    rcases (survivalFun_nonneg μ x).eq_or_lt with hx0 | hx_pos
    · simp [← hx0]
    · exact sub_nonneg.mpr (div_le_one_of_le₀
        (antitone_survivalFun μ (le_add_of_nonneg_right hy)) hx_pos.le)
  · exact le_rfl

private lemma measurable_diffCondDens (d i j : ℕ) (μ : Measure ℝ) {f : ℝ → ℝ} (hfm : Measurable f) :
    Measurable fun p : ℝ × ℝ ↦ diffCondDens d i j μ f p.1 p.2 := by
  unfold diffCondDens
  refine Measurable.ite (measurableSet_le measurable_const measurable_snd) ?_ measurable_const
  have hadd : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2 := measurable_fst.add measurable_snd
  have hsurv : Measurable (survivalFun μ) := measurable_survivalFun μ
  exact (((measurable_const.mul
    ((measurable_const.sub ((hsurv.comp hadd).div (hsurv.comp measurable_fst))).pow_const _)).mul
    (((hsurv.comp hadd).div (hsurv.comp measurable_fst)).pow_const _)).mul
    ((hfm.comp hadd).div (hsurv.comp measurable_fst)))

private lemma setLIntegral_Ici_diffCondDens {d i j : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hfm : Measurable f) (hf_nn : ∀ t, 0 ≤ f t)
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    {x y₀ : ℝ} (hx : 0 < survivalFun μ x) (hy₀ : 0 ≤ y₀) :
    ∫⁻ y in Set.Ici y₀, ENNReal.ofReal (diffCondDens d i j μ f x y) ∂volume =
      ENNReal.ofReal (betaTailPoly (j - i - 1) (d - j - 1)
        (survivalFun μ (x + y₀) / survivalFun μ x)) := by
  set a := j - i - 1
  set b := d - j - 1
  set C : ℝ := (((a + b + 1).factorial / (a.factorial * b.factorial) : ℕ) : ℝ)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hmp : MeasurePreserving (fun y : ℝ ↦ x + y) volume volume :=
    measurePreserving_add_left volume x
  have hpre : (fun y : ℝ ↦ x + y) ⁻¹' Set.Ici (x + y₀) = Set.Ici y₀ := by
    ext y; simp
  have h_term : ∀ k : ℕ,
      ∫⁻ y in Set.Ici y₀,
        ENNReal.ofReal ((survivalFun μ (x + y) / survivalFun μ x) ^ (b + k) *
          (f (x + y) / survivalFun μ x)) ∂volume =
      ENNReal.ofReal ((survivalFun μ (x + y₀) / survivalFun μ x) ^ (b + k + 1) /
        ((b + k + 1 : ℕ) : ℝ)) := by
    intro k
    have hpow_pos : 0 < survivalFun μ x ^ (b + k + 1) := pow_pos hx (b + k + 1)
    have hbk_pos : (0 : ℝ) < ((b + k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hrew : ∀ y : ℝ,
        ENNReal.ofReal ((survivalFun μ (x + y) / survivalFun μ x) ^ (b + k) *
          (f (x + y) / survivalFun μ x)) =
        (ENNReal.ofReal (((b + k + 1 : ℕ) : ℝ) * survivalFun μ x ^ (b + k + 1)))⁻¹ *
          ENNReal.ofReal (((b + k + 1 : ℕ) : ℝ) * survivalFun μ (x + y) ^ (b + k) * f (x + y)) := by
      intro y
      have hdiv :
          (survivalFun μ (x + y) / survivalFun μ x) ^ (b + k) * (f (x + y) / survivalFun μ x) =
          (((b + k + 1 : ℕ) : ℝ) * survivalFun μ (x + y) ^ (b + k) * f (x + y)) /
            (((b + k + 1 : ℕ) : ℝ) * survivalFun μ x ^ (b + k + 1)) := by
        rw [div_pow, pow_succ]; field_simp [hx.ne', hbk_pos.ne']
      rw [hdiv, ENNReal.ofReal_div_of_pos (mul_pos hbk_pos hpow_pos), div_eq_mul_inv, mul_comm]
    have htail_meas : Measurable fun s : ℝ ↦
        ENNReal.ofReal (((b + k + 1 : ℕ) : ℝ) * survivalFun μ s ^ (b + k) * f s) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_const.mul ((measurable_survivalFun μ).pow_const (b + k))).mul hfm)
    have htail_shift_meas : Measurable fun y : ℝ ↦ ENNReal.ofReal
        (((b + k + 1 : ℕ) : ℝ) * survivalFun μ (x + y) ^ (b + k) * f (x + y)) :=
      htail_meas.comp (measurable_const.add measurable_id)
    simp_rw [hrew]; rw [lintegral_const_mul _ htail_shift_meas,
      ← hpre, ← setLIntegral_map measurableSet_Ici htail_meas hmp.measurable,
      hmp.map_eq, setLIntegral_Ici_survivalFun_pow_mul_density hfm hf_nn hμ (b + k) (x + y₀),
      mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (mul_pos hbk_pos hpow_pos)]
    congr 1; rw [div_pow]
    field_simp [hx.ne', hbk_pos.ne']
  have h_term_int : ∀ k : ℕ,
      IntegrableOn (fun y : ℝ ↦
        (survivalFun μ (x + y) / survivalFun μ x) ^ (b + k) * (f (x + y) / survivalFun μ x))
        (Set.Ici y₀) volume := by
    intro k
    have hs_meas : Measurable fun y : ℝ ↦ survivalFun μ (x + y) / survivalFun μ x :=
      ((measurable_survivalFun μ).comp (measurable_const.add measurable_id)).div_const _
    have hf_meas : Measurable fun y : ℝ ↦ f (x + y) / survivalFun μ x :=
      (hfm.comp (measurable_const.add measurable_id)).div_const _
    refine ⟨((hs_meas.pow_const _).mul hf_meas).aestronglyMeasurable, ?_⟩
    have hnn : ∀ y : ℝ, 0 ≤
        (survivalFun μ (x + y) / survivalFun μ x) ^ (b + k) * (f (x + y) / survivalFun μ x) :=
      fun y ↦ mul_nonneg (pow_nonneg (div_nonneg (survivalFun_nonneg μ _) hx.le) _)
        (div_nonneg (hf_nn _) hx.le)
    have hnorm : ∀ y : ℝ,
        ‖(survivalFun μ (x + y) / survivalFun μ x) ^ (b + k) *
          (f (x + y) / survivalFun μ x)‖ₑ =
        ENNReal.ofReal ((survivalFun μ (x + y) / survivalFun μ x) ^ (b + k) *
          (f (x + y) / survivalFun μ x)) :=
      fun y ↦ Real.eNorm_of_nonneg (hnn y)
    rw [HasFiniteIntegral]; simp_rw [hnorm]
    rw [h_term k]
    exact ENNReal.ofReal_lt_top
  have h_term_bochner : ∀ k : ℕ,
      ∫ y in Set.Ici y₀,
        (survivalFun μ (x + y) / survivalFun μ x) ^ (b + k) * (f (x + y) / survivalFun μ x) =
      (survivalFun μ (x + y₀) / survivalFun μ x) ^ (b + k + 1) / ((b + k + 1 : ℕ) : ℝ) := by
    intro k
    have hnn : ∀ y : ℝ, 0 ≤
        (survivalFun μ (x + y) / survivalFun μ x) ^ (b + k) * (f (x + y) / survivalFun μ x) :=
      fun y ↦ mul_nonneg (pow_nonneg (div_nonneg (survivalFun_nonneg μ _) hx.le) _)
        (div_nonneg (hf_nn _) hx.le)
    have h1 := ofReal_integral_eq_lintegral_ofReal (h_term_int k)
      (Filter.Eventually.of_forall hnn)
    rw [h_term k] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) (div_nonneg
      (pow_nonneg (div_nonneg (survivalFun_nonneg μ _) hx.le) _) (Nat.cast_nonneg _))).mp h1
  have h_expand : ∀ y ∈ Set.Ici y₀,
      diffCondDens d i j μ f x y =
        C * ∑ k ∈ Finset.range (a + 1),
          ((-1 : ℝ) ^ k * (a.choose k : ℝ)) *
            ((survivalFun μ (x + y) / survivalFun μ x) ^ (b + k) *
              (f (x + y) / survivalFun μ x)) := by
    intro y hy
    have hy0 : 0 ≤ y := hy₀.trans hy
    dsimp [diffCondDens, C, a, b]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy0 h)]
    set u := survivalFun μ (x + y) / survivalFun μ x
    have hbinom : (1 - u) ^ (j - i - 1) =
        ∑ k ∈ Finset.range (j - i - 1 + 1), (-1 : ℝ) ^ k * ((j - i - 1).choose k : ℝ) * u ^ k := by
      rw [sub_eq_neg_add, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
    rw [hbinom, mul_assoc, mul_assoc, Finset.sum_mul]
    refine congr_arg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    simp only [div_eq_mul_inv, pow_add]; ring
  have hsum_int : ∀ s : Finset ℕ, IntegrableOn (fun y : ℝ ↦ ∑ k ∈ s,
      ((-1 : ℝ) ^ k * (a.choose k : ℝ)) *
        ((survivalFun μ (x + y) / survivalFun μ x) ^ (b + k) * (f (x + y) / survivalFun μ x)))
      (Set.Ici y₀) volume := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact integrable_zero ℝ ℝ _
    | insert k s hk ih => simp_rw [Finset.sum_insert hk]; exact ((h_term_int k).const_mul _).add ih
  have hsum_bochner : ∀ s : Finset ℕ, ∫ y in Set.Ici y₀, ∑ k ∈ s,
      ((-1 : ℝ) ^ k * (a.choose k : ℝ)) *
        ((survivalFun μ (x + y) / survivalFun μ x) ^ (b + k) * (f (x + y) / survivalFun μ x)) =
      ∑ k ∈ s, ((-1 : ℝ) ^ k * (a.choose k : ℝ)) *
        ((survivalFun μ (x + y₀) / survivalFun μ x) ^ (b + k + 1) / ((b + k + 1 : ℕ) : ℝ)) :=
    fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, integral_zero]
      | insert k s hk ih =>
        simp_rw [Finset.sum_insert hk]
        rw [integral_add ((h_term_int k).const_mul _) (hsum_int s), integral_const_mul,
          h_term_bochner k, ih]
  have hint_all : IntegrableOn (diffCondDens d i j μ f x) (Set.Ici y₀) volume :=
    IntegrableOn.congr_fun ((hsum_int (Finset.range (a + 1))).const_mul C)
      (fun y hy ↦ (h_expand y hy).symm) measurableSet_Ici
  rw [← ofReal_integral_eq_lintegral_ofReal hint_all
    (Filter.Eventually.of_forall (diffCondDens_nonneg hf_nn x))]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Ici h_expand, integral_const_mul,
    hsum_bochner (Finset.range (a + 1))]
  dsimp [betaTailPoly, C, a, b]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma orderStatPairDensity_shift_eq {d : ℕ} {i j : Fin d} (hij : i < j)
    {μ : Measure ℝ} (f : ℝ → ℝ) {x : ℝ}
    (hsurv_pos : 0 < survivalFun μ x) (y : ℝ) :
    orderStatPairDensity d i j μ f x (x + y) =
      (((d.factorial /
          ((i : ℕ).factorial *
            (((j : ℕ) - (i : ℕ) - 1) + (d - (j : ℕ) - 1) + 1).factorial) : ℕ) : ℝ) *
        cdf μ x ^ (i : ℕ) *
        survivalFun μ x ^ (((j : ℕ) - (i : ℕ) - 1) + (d - (j : ℕ) - 1) + 1) * f x) *
      diffCondDens d i j μ f x y := by
  by_cases hy : 0 ≤ y
  · have hxy : x ≤ x + y := le_add_of_nonneg_right hy
    rw [orderStatPairDensity_of_le hij j.isLt hxy]; dsimp [diffCondDens]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
    have hdvd1 : (i : ℕ).factorial * ((j : ℕ) - (i : ℕ) - 1).factorial *
        (d - (j : ℕ) - 1).factorial ∣ d.factorial := by
      have h1 := Nat.factorial_mul_factorial_dvd_factorial_add (i : ℕ) ((j : ℕ) - (i : ℕ) - 1)
      have h2 := Nat.factorial_mul_factorial_dvd_factorial_add
        ((i : ℕ) + ((j : ℕ) - (i : ℕ) - 1)) (d - (j : ℕ) - 1)
      have h3 : (i : ℕ) + ((j : ℕ) - (i : ℕ) - 1) + (d - (j : ℕ) - 1) ≤ d := by
        have := j.isLt; omega
      exact (Nat.mul_dvd_mul_right h1 _).trans (h2.trans (Nat.factorial_dvd_factorial h3))
    have hdvd2 : (i : ℕ).factorial *
        (((j : ℕ) - (i : ℕ) - 1) + (d - (j : ℕ) - 1) + 1).factorial ∣ d.factorial := by
      have h1 := Nat.factorial_mul_factorial_dvd_factorial_add (i : ℕ)
        (((j : ℕ) - (i : ℕ) - 1) + (d - (j : ℕ) - 1) + 1)
      have h2 : (i : ℕ) + (((j : ℕ) - (i : ℕ) - 1) + (d - (j : ℕ) - 1) + 1) ≤ d := by
        have := j.isLt; omega
      exact h1.trans (Nat.factorial_dvd_factorial h2)
    have hdvd3 : ((j : ℕ) - (i : ℕ) - 1).factorial * (d - (j : ℕ) - 1).factorial ∣
        (((j : ℕ) - (i : ℕ) - 1) + (d - (j : ℕ) - 1) + 1).factorial :=
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans
        (Nat.factorial_dvd_factorial (by omega))
    have hfact :
        ((d.factorial / ((i : ℕ).factorial * ((j : ℕ) - (i : ℕ) - 1).factorial *
            (d - (j : ℕ) - 1).factorial) : ℕ) : ℝ) =
        ((d.factorial / ((i : ℕ).factorial *
            (((j : ℕ) - (i : ℕ) - 1) + (d - (j : ℕ) - 1) + 1).factorial) : ℕ) : ℝ) *
          (((((j : ℕ) - (i : ℕ) - 1) + (d - (j : ℕ) - 1) + 1).factorial /
            (((j : ℕ) - (i : ℕ) - 1).factorial * (d - (j : ℕ) - 1).factorial) : ℕ) : ℝ) := by
      rw [Nat.cast_div hdvd1 (Nat.cast_ne_zero.mpr
            (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
              (Nat.factorial_ne_zero _))),
        Nat.cast_div hdvd2 (Nat.cast_ne_zero.mpr
            (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))),
        Nat.cast_div hdvd3 (Nat.cast_ne_zero.mpr
            (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))),
        Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      have hne (n : ℕ) : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hne (i : ℕ), hne ((j : ℕ) - (i : ℕ) - 1), hne (d - (j : ℕ) - 1),
        hne (((j : ℕ) - (i : ℕ) - 1) + (d - (j : ℕ) - 1) + 1)]
    have hsurv_ne : 1 - cdf μ x ≠ 0 := by
      have h := hsurv_pos.ne'
      rwa [survivalFun_def] at h
    have hcdf_sub : cdf μ (x + y) - cdf μ x =
        survivalFun μ x * (1 - survivalFun μ (x + y) / survivalFun μ x) := by
      rw [survivalFun_def, survivalFun_def]
      field_simp [hsurv_ne]
      ring
    have hpow_split :
        survivalFun μ x ^ (((j : ℕ) - (i : ℕ) - 1) + (d - (j : ℕ) - 1) + 1) =
        survivalFun μ x ^ ((j : ℕ) - (i : ℕ) - 1) *
          survivalFun μ x ^ (d - (j : ℕ) - 1) * survivalFun μ x := by
      rw [pow_succ, pow_add]
    rw [hfact, hcdf_sub, mul_pow, div_pow, hpow_split]
    field_simp [hsurv_pos.ne']
  · have hgt : x + y < x := by linarith
    rw [orderStatPairDensity_of_gt hgt]
    dsimp [diffCondDens]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy), mul_zero]

/-- **Proposition 11 (`arXiv:2501.08939v1`, Section 4)**: for an i.i.d. sample of size $d \ge 2$
from a decreasing failure rate ($\mathrm{DFR}$) probability distribution $\mu$ supported on
$[0, \infty)$ with Lebesgue density $f$, the spacing $X_{(j)} - X_{(i)}$ is positively regression
dependent in $X_{(i)}$ ($\mathrm{PRD}(X_{(j)} - X_{(i)} \mid X_{(i)})$) for every $0 \le i < j < d$.
-/
theorem orderStatDiff_isPosRegressionDep_of_isDFR {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [IsDFR μ]
    {f : ℝ → ℝ} (hfm : Measurable f) (hf_nn : ∀ t, 0 ≤ f t)
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (h0 : μ (Set.Iio 0) = 0)
    {X : Fin d → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P)
    {i j : Fin d} (hij : i < j) :
    IsPosRegressionDep (fun ω ↦ orderStatVec X ω j - orderStatVec X ω i)
      (fun ω ↦ orderStatVec X ω i) P := by
  have : NullSingletonClass μ := ⟨fun x ↦ by
    rw [hμ, withDensity_apply _ (measurableSet_singleton x), setLIntegral_measure_zero _ _
      (measure_singleton x)]⟩
  have hsurv0 : survivalFun μ 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  have hsurv_pos : ∀ t : ℝ, 0 < survivalFun μ t :=
    survivalFun_pos_of_isDFR (by rw [hsurv0]; exact zero_lt_one)
  let a : ℕ := (j : ℕ) - (i : ℕ) - 1
  let b : ℕ := d - (j : ℕ) - 1
  let κFun : ℝ → Measure ℝ := fun x ↦
    if 0 ≤ x then
      volume.withDensity fun y ↦ ENNReal.ofReal (diffCondDens d i j μ f x y)
    else
      Measure.dirac 0
  have hκ_meas : Measurable κFun := by
    refine Measurable.ite (measurableSet_le measurable_const measurable_id) ?_ measurable_const
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have heq : (fun x : ℝ ↦
        (volume.withDensity fun y ↦ ENNReal.ofReal (diffCondDens d i j μ f x y)) S) =
        fun x : ℝ ↦
          ∫⁻ y, S.indicator (fun y ↦ ENNReal.ofReal (diffCondDens d i j μ f x y)) y ∂volume := by
      ext x; rw [withDensity_apply _ hS, lintegral_indicator hS]
    rw [heq]
    exact ((ENNReal.measurable_ofReal.comp (measurable_diffCondDens d i j μ hfm)).indicator
      (hS.preimage measurable_snd)).lintegral_prod_right'
  let κ : Kernel ℝ ℝ := ⟨κFun, hκ_meas⟩
  have htot : ∀ x : ℝ, ∫⁻ y, ENNReal.ofReal (diffCondDens d i j μ f x y) ∂volume = 1 := by
    intro x
    have hsupp : ∫⁻ y, ENNReal.ofReal (diffCondDens d i j μ f x y) ∂volume =
        ∫⁻ y in Set.Ici 0, ENNReal.ofReal (diffCondDens d i j μ f x y) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ici]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ Set.Ici 0
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]; simp only [Set.mem_Ici] at hy; simp [diffCondDens, hy]
    rw [hsupp, setLIntegral_Ici_diffCondDens hfm hf_nn hμ (hsurv_pos x) le_rfl,
      add_zero, div_self (hsurv_pos x).ne', betaTailPoly_one, ENNReal.ofReal_one]
  have hmarkov : IsMarkovKernel κ := ⟨fun x ↦ by
    dsimp [κ, κFun]; split_ifs with hx
    · exact ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, htot x]⟩
    · infer_instance⟩
  let singleDens : ℝ → ℝ := fun x ↦
    ((d.factorial / ((i : ℕ).factorial * (a + b + 1).factorial) : ℕ) : ℝ) *
      cdf μ x ^ (i : ℕ) * survivalFun μ x ^ (a + b + 1) * f x
  have hsingle_nn : ∀ x, 0 ≤ singleDens x := fun x ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (cdf_nonneg μ x) _)) (pow_nonneg (survivalFun_nonneg μ x) _)) (hf_nn x)
  have hsingle_meas : Measurable singleDens := by
    unfold singleDens
    exact (((measurable_const.mul ((monotone_cdf μ).measurable.pow_const _)).mul
      ((measurable_survivalFun μ).pow_const _)).mul hfm)
  have hfactor_dens : ∀ (x y : ℝ), 0 ≤ x →
      orderStatPairDensity d i j μ f x (x + y) = singleDens x * diffCondDens d i j μ f x y :=
    fun x y _ ↦ orderStatPairDensity_shift_eq hij f (hsurv_pos x) y
  have hX_meas : AEMeasurable (fun ω k ↦ X k ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hlaw k).aemeasurable
  have hXi_meas : AEMeasurable (fun ω ↦ orderStatVec X ω i) P :=
    (TauCeti.measurable_orderStatistic i).comp_aemeasurable hX_meas
  have hXj_meas : AEMeasurable (fun ω ↦ orderStatVec X ω j) P :=
    (TauCeti.measurable_orderStatistic j).comp_aemeasurable hX_meas
  have hpair_law : P.map (fun ω ↦ (orderStatVec X ω i, orderStatVec X ω j)) =
      (volume.prod volume).withDensity fun p : ℝ × ℝ ↦
        ENNReal.ofReal (orderStatPairDensity d i j μ f p.1 p.2) := by
    simp_rw [orderStatVec_apply]
    exact map_orderStatVec_pair_eq_withDensity hij j.isLt hfm hf_nn hμ hindep hlaw
  let shearEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    { toFun := fun p ↦ (p.1, p.2 - p.1)
      invFun := fun p ↦ (p.1, p.1 + p.2)
      left_inv := fun ⟨x, z⟩ ↦ by ext <;> simp
      right_inv := fun ⟨x, y⟩ ↦ by ext <;> simp
      measurable_toFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
      measurable_invFun := measurable_fst.prodMk (measurable_fst.add measurable_snd) }
  have hmp_shear : MeasurePreserving shearEquiv (volume.prod volume) (volume.prod volume) := by
    refine ⟨shearEquiv.measurable, (Measure.prod_eq fun A B hA hB ↦ ?_).symm⟩
    rw [Measure.map_apply shearEquiv.measurable (hA.prod hB),
      Measure.prod_apply (shearEquiv.measurable (hA.prod hB)),
      mul_comm, ← lintegral_indicator_const hA (volume B)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxA : x ∈ A
    · rw [Set.indicator_of_mem hxA]
      have hslice : Prod.mk x ⁻¹' (shearEquiv ⁻¹' (A ×ˢ B)) = (fun z : ℝ ↦ -x + z) ⁻¹' B := by
        ext z; simp [shearEquiv, hxA, sub_eq_neg_add]
      rw [hslice, ← Measure.map_apply (measurable_const_add (-x)) hB,
        (measurePreserving_add_left volume (-x)).map_eq]
    · rw [Set.indicator_of_notMem hxA, show Prod.mk x ⁻¹' (shearEquiv ⁻¹' (A ×ˢ B)) = ∅ by
        ext z; simp [shearEquiv, hxA], measure_empty]
  have hpair_shear_meas : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (orderStatPairDensity d i j μ f p.1 (p.1 + p.2)) :=
    ((measurable_orderStatPairDensity μ hfm).comp
      (measurable_fst.prodMk (measurable_fst.add measurable_snd))).ennreal_ofReal
  have hdiff_law : P.map (fun ω ↦ (orderStatVec X ω i, orderStatVec X ω j - orderStatVec X ω i)) =
      (volume.prod volume).withDensity fun p : ℝ × ℝ ↦
        ENNReal.ofReal (orderStatPairDensity d i j μ f p.1 (p.1 + p.2)) := by
    have hcomp : (fun ω ↦ (orderStatVec X ω i, orderStatVec X ω j - orderStatVec X ω i)) =
        shearEquiv ∘ (fun ω ↦ (orderStatVec X ω i, orderStatVec X ω j)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable shearEquiv.measurable.aemeasurable
      (hXi_meas.prodMk hXj_meas), hpair_law]
    ext S hS
    rw [Measure.map_apply shearEquiv.measurable hS,
      withDensity_apply _ (shearEquiv.measurable hS), withDensity_apply _ hS]
    conv_lhs =>
      rw [← hmp_shear.symm.map_eq,
        setLIntegral_map (shearEquiv.measurable hS)
          ((measurable_orderStatPairDensity μ hfm).ennreal_ofReal) shearEquiv.symm.measurable]
    rw [show shearEquiv.symm ⁻¹' (shearEquiv ⁻¹' S) = S by ext p; simp]; rfl
  have hf_ae_Iio : ∀ᵐ x ∂volume, x < 0 → f x = 0 := by
    have hIio0 : ∫⁻ x in Set.Iio 0, ENNReal.ofReal (f x) ∂volume = 0 := by
      rw [hμ, withDensity_apply _ measurableSet_Iio] at h0; exact h0
    filter_upwards [(setLIntegral_eq_zero_iff measurableSet_Iio hfm.ennreal_ofReal).mp hIio0]
      with x hx hlt
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm (hx hlt).le zero_le)) (hf_nn x)
  have hXi_law : P.map (fun ω ↦ orderStatVec X ω i) =
      volume.withDensity fun x ↦ ENNReal.ofReal (singleDens x) := by
    have hpair_meas :
        AEMeasurable (fun ω ↦ (orderStatVec X ω i, orderStatVec X ω j - orderStatVec X ω i)) P :=
      hXi_meas.prodMk (hXj_meas.sub hXi_meas)
    have hfst : (fun ω ↦ orderStatVec X ω i) =
        Prod.fst ∘ (fun ω ↦ (orderStatVec X ω i, orderStatVec X ω j - orderStatVec X ω i)) := rfl
    rw [hfst, ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair_meas,
      hdiff_law]
    ext A hA
    rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
      withDensity_apply _ hA, ← lintegral_indicator (measurable_fst hA),
      lintegral_prod _ (hpair_shear_meas.indicator (measurable_fst hA)).aemeasurable,
      ← lintegral_indicator hA]
    refine lintegral_congr_ae ?_
    filter_upwards [hf_ae_Iio] with x hfx0
    by_cases hxA : x ∈ A
    · rw [Set.indicator_of_mem hxA]
      by_cases hx0 : 0 ≤ x
      · have hrew (y : ℝ) : (Prod.fst ⁻¹' A).indicator
            (fun p : ℝ × ℝ ↦ ENNReal.ofReal (orderStatPairDensity d i j μ f p.1 (p.1 + p.2)))
            (x, y) = ENNReal.ofReal (singleDens x) * ENNReal.ofReal (diffCondDens d i j μ f x y) :=
          by rw [Set.indicator_of_mem (show (x, y) ∈ Prod.fst ⁻¹' A from hxA),
              hfactor_dens x y hx0, ENNReal.ofReal_mul (hsingle_nn x)]
        simp_rw [hrew]
        have hdiff_y_meas : Measurable fun y : ℝ ↦ ENNReal.ofReal (diffCondDens d i j μ f x y) :=
          ((measurable_diffCondDens d i j μ hfm).comp
            (measurable_const.prodMk measurable_id)).ennreal_ofReal
        rw [lintegral_const_mul _ hdiff_y_meas, htot x, mul_one]
      · have hfx : f x = 0 := hfx0 (not_le.mp hx0)
        have hzero (y : ℝ) : (Prod.fst ⁻¹' A).indicator
            (fun p : ℝ × ℝ ↦ ENNReal.ofReal (orderStatPairDensity d i j μ f p.1 (p.1 + p.2)))
            (x, y) = 0 := by
          rw [Set.indicator_of_mem (show (x, y) ∈ Prod.fst ⁻¹' A from hxA),
            orderStatPairDensity_def]
          split_ifs <;> simp [hfx]
        simp_rw [hzero, lintegral_zero]
        dsimp [singleDens]; rw [hfx, mul_zero, ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem hxA]
      simp_rw [show ∀ y : ℝ, (Prod.fst ⁻¹' A).indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (orderStatPairDensity d i j μ f p.1 (p.1 + p.2)))
          (x, y) = 0 from fun y ↦ Set.indicator_of_notMem (show (x, y) ∉ Prod.fst ⁻¹' A from hxA) _,
        lintegral_zero]
  have hfin_diff : IsFiniteMeasure ((volume.prod volume).withDensity fun p : ℝ × ℝ ↦
      ENNReal.ofReal (orderStatPairDensity d i j μ f p.1 (p.1 + p.2))) :=
    hdiff_law ▸ Measure.isFiniteMeasure_map _ _
  have hcond : HasCondDistrib (fun ω ↦ orderStatVec X ω j - orderStatVec X ω i)
      (fun ω ↦ orderStatVec X ω i) κ P := by
    refine ⟨hXi_meas.prodMk (hXj_meas.sub hXi_meas), ?_⟩
    rw [hXi_law, hdiff_law]
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.compProd_apply_prod hA hB, withDensity_apply _ (hA.prod hB),
      setLIntegral_withDensity_eq_setLIntegral_mul _
        hsingle_meas.ennreal_ofReal (Kernel.measurable_coe κ hB) hA,
      ← lintegral_indicator (hA.prod hB),
      lintegral_prod _ (hpair_shear_meas.indicator (hA.prod hB)).aemeasurable,
      ← lintegral_indicator hA]
    refine lintegral_congr_ae ?_
    filter_upwards [hf_ae_Iio] with x hfx0
    by_cases hxA : x ∈ A
    · rw [Set.indicator_of_mem hxA, Pi.mul_apply]
      by_cases hx0 : 0 ≤ x
      · dsimp [κ, κFun]
        have hdiff_y_meas : Measurable fun y : ℝ ↦ ENNReal.ofReal (diffCondDens d i j μ f x y) :=
          ((measurable_diffCondDens d i j μ hfm).comp
            (measurable_const.prodMk measurable_id)).ennreal_ofReal
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx0 h), withDensity_apply _ hB,
          ← lintegral_const_mul _ hdiff_y_meas, ← lintegral_indicator hB]
        refine lintegral_congr fun y ↦ ?_
        by_cases hyB : y ∈ B
        · rw [Set.indicator_of_mem hyB, Set.indicator_of_mem (Set.mem_prod.mpr ⟨hxA, hyB⟩),
            ← ENNReal.ofReal_mul (hsingle_nn x), hfactor_dens x y hx0]
        · rw [Set.indicator_of_notMem hyB,
            Set.indicator_of_notMem (fun h ↦ hyB (Set.mem_prod.mp h).2)]
      · have hfx : f x = 0 := hfx0 (not_le.mp hx0)
        dsimp [singleDens]; rw [hfx, mul_zero, ENNReal.ofReal_zero, zero_mul]; symm
        have hzero (y : ℝ) : (A ×ˢ B).indicator (fun p : ℝ × ℝ ↦
            ENNReal.ofReal (orderStatPairDensity d i j μ f p.1 (p.1 + p.2))) (x, y) = 0 := by
          by_cases hyB : y ∈ B
          · rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hxA, hyB⟩), orderStatPairDensity_def]
            split_ifs <;> simp [hfx]
          · rw [Set.indicator_of_notMem (fun h ↦ hyB (Set.mem_prod.mp h).2)]
        simp_rw [hzero, lintegral_zero]
    · rw [Set.indicator_of_notMem hxA]
      simp_rw [show ∀ y : ℝ, (A ×ˢ B).indicator (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (orderStatPairDensity d i j μ f p.1 (p.1 + p.2))) (x, y) = 0 from
          fun y ↦ Set.indicator_of_notMem (fun h ↦ hxA (Set.mem_prod.mp h).1) _, lintegral_zero]
  have hmem (z y : ℝ) (hy : 0 ≤ y) : survivalFun μ (z + y) / survivalFun μ z ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (survivalFun_nonneg μ _) (hsurv_pos z).le,
     div_le_one_of_le₀ (antitone_survivalFun μ (le_add_of_nonneg_right hy)) (hsurv_pos z).le⟩
  have hbeta_nn (z y : ℝ) (hy : 0 ≤ y) :
      0 ≤ betaTailPoly a b (survivalFun μ (z + y) / survivalFun μ z) := by
    simpa only [betaTailPoly_zero] using
      monotoneOn_betaTailPoly a b ⟨le_rfl, zero_le_one⟩ (hmem z y hy) (hmem z y hy).1
  have h_eval : ∀ (x y : ℝ), 0 ≤ y →
      (κ x).real (Set.Ioi y) =
        if 0 ≤ x then betaTailPoly a b (survivalFun μ (x + y) / survivalFun μ x) else 0 := by
    intro x y hy; dsimp [κ, κFun]; split_ifs with hx
    · rw [measureReal_def, withDensity_apply _ measurableSet_Ioi,
        setLIntegral_congr Ioi_ae_eq_Ici,
        setLIntegral_Ici_diffCondDens hfm hf_nn hμ (hsurv_pos x) hy,
        ENNReal.toReal_ofReal (hbeta_nn x y hy)]
    · rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi,
        Set.indicator_of_notMem (not_lt.mpr hy), ENNReal.toReal_zero]
  have hdfr_div := ((isDFR_iff_monotoneOn_div (by rw [hsurv0]; exact zero_lt_one)).mp ‹IsDFR μ›).2
  refine ⟨κ, hmarkov, hcond, fun y hy x x' hxx' ↦ ?_⟩
  dsimp only; rw [h_eval x y hy, h_eval x' y hy]
  split_ifs with hx hx' hx'
  · exact monotoneOn_betaTailPoly a b (hmem x y hy) (hmem x' y hy) (hdfr_div hy hx hx' hxx')
  · exact absurd (hx.trans hxx') hx'
  · exact hbeta_nn x' y hy
  · exact le_rfl

end OrderStatDiffPRD
/-! ### 3. Proposition 14: CIS of Order-Statistic Spacings under DFR -/

section OrderStatSpacingsCIS

/-- **Order-statistic spacings (`arXiv:2501.08939v1`, Section 4)**:
$D_0 = X_{(0)}$ and $D_k = X_{(k)} - X_{(k - 1)}$ for $1 \le k < d$. -/
@[expose] noncomputable def orderStatSpacing {Ω : Type*} {d : ℕ} (X : Fin d → Ω → ℝ)
    (k : Fin d) (ω : Ω) : ℝ :=
  if hk : (k : ℕ) = 0 then
    orderStatVec X ω k
  else
    orderStatVec X ω k - orderStatVec X ω ⟨(k : ℕ) - 1, by omega⟩

private lemma fin_filter_le_zero {r : ℕ} (hr : 0 < r) :
    Finset.univ.filter (fun j : Fin r ↦ j ≤ ⟨0, hr⟩) = {⟨0, hr⟩} := by
  ext j; simp [Fin.ext_iff, Fin.le_iff_val_le_val]

private lemma fin_filter_le_split {r : ℕ} (k : Fin r) (hk : (k : ℕ) ≠ 0) :
    Finset.univ.filter (fun j : Fin r ↦ j ≤ k) =
      insert k (Finset.univ.filter (fun j : Fin r ↦ j ≤ ⟨(k : ℕ) - 1, by omega⟩)) ∧
    k ∉ Finset.univ.filter (fun j : Fin r ↦ j ≤ ⟨(k : ℕ) - 1, by omega⟩) :=
  ⟨by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff]; omega,
   by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]; omega⟩

/-- Prefix-sum measurable equivalence `w ↦ (w 0, w 0 + w 1, ..., ∑ j ≤ k, w j)` on `Fin r → ℝ`. -/
private def partialSumEquiv (r : ℕ) : (Fin r → ℝ) ≃ᵐ (Fin r → ℝ) where
  toFun w k := ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j ≤ k), w j
  invFun y k := if hk : (k : ℕ) = 0 then y k else y k - y ⟨(k : ℕ) - 1, by omega⟩
  left_inv w := by
    ext k; dsimp only; split_ifs with hk
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk, fin_filter_le_zero]; simp
    · obtain ⟨hsplit, hk_not⟩ := fin_filter_le_split k hk
      rw [hsplit, Finset.sum_insert hk_not, add_sub_cancel_right]
  right_inv y := by
    ext k; obtain ⟨m, hm⟩ : ∃ m, (k : ℕ) = m := ⟨k, rfl⟩
    induction m generalizing k with
    | zero =>
      dsimp only; rw [show k = ⟨0, by omega⟩ from Fin.ext hm, fin_filter_le_zero]; simp
    | succ m ih =>
      have hk_ne : (k : ℕ) ≠ 0 := by omega
      obtain ⟨hsplit, hk_not⟩ := fin_filter_le_split k hk_ne
      dsimp only; rw [hsplit, Finset.sum_insert hk_not]
      have hih := ih ⟨(k : ℕ) - 1, by omega⟩ (by dsimp; omega)
      dsimp only at hih
      rw [hih, dite_eq_right fun h ↦ absurd h hk_ne]; ring
  measurable_toFun := measurable_pi_iff.mpr fun k ↦
    Finset.measurable_sum (Finset.univ.filter (fun j : Fin r ↦ j ≤ k)) fun j _ ↦
      measurable_pi_apply j
  measurable_invFun := measurable_pi_iff.mpr fun k ↦ by
    dsimp only [MeasurableEquiv.symm, Equiv.symm, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    split_ifs
    · exact measurable_pi_apply k
    · exact (measurable_pi_apply k).sub (measurable_pi_apply _)

private lemma measurePreserving_partialSumEquiv (r : ℕ) :
    MeasurePreserving (partialSumEquiv r)
      (Measure.pi fun _ : Fin r ↦ volume) (Measure.pi fun _ : Fin r ↦ volume) := by
  induction r with
  | zero =>
    refine ⟨(partialSumEquiv 0).measurable, ?_⟩
    ext S hS
    rw [Measure.map_apply (partialSumEquiv 0).measurable hS]
    have hpre : partialSumEquiv 0 ⁻¹' S = S := by
      ext w; have hw : partialSumEquiv 0 w = w := Subsingleton.elim _ _
      simp only [mem_preimage, hw]
    rw [hpre]
  | succ r ih =>
    let volPiR : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ volume
    let volPiR1 : Measure (Fin (r + 1) → ℝ) := Measure.pi fun _ : Fin (r + 1) ↦ volume
    let eR : (Fin (r + 1) → ℝ) ≃ᵐ ℝ × (Fin r → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) (Fin.last r)
    let splitR : (Fin (r + 1) → ℝ) ≃ᵐ (Fin r → ℝ) × ℝ :=
      eR.trans MeasurableEquiv.prodComm
    have hmp_split : MeasurePreserving splitR volPiR1 (volPiR.prod volume) :=
      Measure.measurePreserving_swap.comp
        (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ volume) (Fin.last r))
    let lastVal : (Fin r → ℝ) → ℝ := fun y ↦
      if hr : r = 0 then 0 else y ⟨r - 1, Nat.sub_lt (Nat.pos_of_ne_zero hr) Nat.zero_lt_one⟩
    have hlast_meas : Measurable lastVal := by
      dsimp [lastVal]
      split_ifs
      · exact measurable_const
      · exact measurable_pi_apply _
    let addLast : (Fin r → ℝ) × ℝ ≃ᵐ (Fin r → ℝ) × ℝ :=
      { toFun := fun p ↦ (p.1, lastVal p.1 + p.2)
        invFun := fun p ↦ (p.1, p.2 - lastVal p.1)
        left_inv := fun ⟨y, t⟩ ↦ by ext <;> simp
        right_inv := fun ⟨y, t⟩ ↦ by ext <;> simp
        measurable_toFun :=
          measurable_fst.prodMk ((hlast_meas.comp measurable_fst).add measurable_snd)
        measurable_invFun :=
          measurable_fst.prodMk (measurable_snd.sub (hlast_meas.comp measurable_fst)) }
    have hsigma_volPiR : SigmaFinite volPiR := by dsimp [volPiR]; infer_instance
    have hmp_add : MeasurePreserving addLast (volPiR.prod (volume : Measure ℝ))
        (volPiR.prod (volume : Measure ℝ)) := by
      refine ⟨addLast.measurable, (Measure.prod_eq fun A B hA hB ↦ ?_).symm⟩
      rw [Measure.map_apply addLast.measurable (hA.prod hB),
        Measure.prod_apply (addLast.measurable (hA.prod hB)),
        mul_comm, ← lintegral_indicator_const hA (volume B)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hyA : y ∈ A
      · rw [Set.indicator_of_mem hyA,
          show Prod.mk y ⁻¹' (addLast ⁻¹' (A ×ˢ B)) = (fun t : ℝ ↦ lastVal y + t) ⁻¹' B by
            ext t; simp [addLast, hyA],
          ← Measure.map_apply (measurable_const_add _) hB,
          (measurePreserving_add_left volume _).map_eq]
      · rw [Set.indicator_of_notMem hyA,
          show Prod.mk y ⁻¹' (addLast ⁻¹' (A ×ˢ B)) = ∅ by ext t; simp [addLast, hyA],
          measure_empty]
    have hlast_psum (u : Fin r → ℝ) : lastVal (partialSumEquiv r u) = ∑ i : Fin r, u i := by
      dsimp [lastVal]; split_ifs with hr
      · subst hr; simp
      · dsimp [partialSumEquiv]
        rw [show Finset.univ.filter (fun j : Fin r ↦
            j ≤ ⟨r - 1, Nat.sub_lt (Nat.pos_of_ne_zero hr) Nat.zero_lt_one⟩) = Finset.univ by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
            Fin.le_iff_val_le_val]; omega]
    have hdecomp : (partialSumEquiv (r + 1) : (Fin (r + 1) → ℝ) → (Fin (r + 1) → ℝ)) =
        splitR.symm ∘ addLast ∘
          ((partialSumEquiv r).prodCongr (MeasurableEquiv.refl ℝ)) ∘ splitR := by
      ext w k
      have hsplit_w : splitR w = (Fin.init w, w (Fin.last r)) := Prod.ext
        (by ext j; simp [splitR, eR, Fin.init]; rfl) (by simp [splitR, eR]; rfl)
      have hsymm_val (y' : Fin r → ℝ) (t : ℝ) : splitR.symm (y', t) = Fin.snoc y' t := by
        ext m; refine Fin.lastCases ?_ (fun j ↦ ?_) m <;> (simp [splitR, eR]; rfl)
      change partialSumEquiv (r + 1) w k =
        splitR.symm (addLast (((partialSumEquiv r).prodCongr (MeasurableEquiv.refl ℝ))
          (splitR w))) k
      rw [hsplit_w, show ((partialSumEquiv r).prodCongr (MeasurableEquiv.refl ℝ))
        (Fin.init w, w (Fin.last r)) = (partialSumEquiv r (Fin.init w), w (Fin.last r)) from rfl]
      dsimp only [addLast, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [hsymm_val]
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · rw [Fin.snoc_last, hlast_psum]; dsimp [partialSumEquiv]
        rw [show Finset.univ.filter (fun j : Fin (r + 1) ↦ j ≤ Fin.last r) = Finset.univ by
          ext j; simp [Fin.le_last], Fin.sum_univ_castSucc]; rfl
      · simp only [Fin.snoc_castSucc]; dsimp [partialSumEquiv]
        rw [Finset.sum_filter, Fin.sum_univ_castSucc,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.not_le.mpr (Fin.castSucc_lt_last j)),
          add_zero, Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.init]
    rw [hdecomp]
    exact hmp_split.symm.comp (hmp_add.comp ((ih.prod (MeasurePreserving.id volume)).comp
      hmp_split))

private lemma partialSumEquiv_last_eq_sum {r : ℕ} (hr0 : 0 < r) (w : Fin r → ℝ) :
    partialSumEquiv r w ⟨r - 1, Nat.sub_lt hr0 Nat.zero_lt_one⟩ = ∑ j : Fin r, w j := by
  dsimp [partialSumEquiv]
  rw [show Finset.univ.filter (fun j : Fin r ↦
      j ≤ ⟨r - 1, Nat.sub_lt hr0 Nat.zero_lt_one⟩) = Finset.univ by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      Fin.le_iff_val_le_val]; omega]

private lemma partialSumEquiv_snoc {r : ℕ} (_hr0 : 0 < r) (w : Fin r → ℝ) (t : ℝ) :
    partialSumEquiv (r + 1) (Fin.snoc w t) =
      Fin.snoc (partialSumEquiv r w) ((∑ j : Fin r, w j) + t) := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · simp only [Fin.snoc_last]; dsimp [partialSumEquiv]
    rw [show Finset.univ.filter (fun j : Fin (r + 1) ↦ j ≤ Fin.last r) = Finset.univ by
      ext j; simp [Fin.le_last], Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  · intro j; dsimp [partialSumEquiv]; rw [Finset.sum_filter, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.not_le.mpr (Fin.castSucc_lt_last j)),
      add_zero, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.le_iff_val_le_val, Fin.val_castSucc]

private lemma partialSumEquiv_prefix_orderStatSpacing {Ω : Type*} {d r : ℕ} (hrd : r ≤ d)
    (X : Fin d → Ω → ℝ) (ω : Ω) :
    partialSumEquiv r (fun j : Fin r ↦ orderStatSpacing X ⟨j, lt_of_lt_of_le j.isLt hrd⟩ ω) =
      fun k : Fin r ↦ orderStatVec X ω ⟨k, lt_of_lt_of_le k.isLt hrd⟩ := by
  ext k
  obtain ⟨m, hm⟩ : ∃ m, (k : ℕ) = m := ⟨k, rfl⟩
  induction m generalizing k with
  | zero =>
    rw [show k = ⟨0, by omega⟩ from Fin.ext hm]; dsimp [partialSumEquiv]
    rw [fin_filter_le_zero, Finset.sum_singleton]; simp [orderStatSpacing]
  | succ m ih =>
    have hk_ne : (k : ℕ) ≠ 0 := by omega
    obtain ⟨hsplit, hk_not⟩ := fin_filter_le_split k hk_ne
    dsimp [partialSumEquiv]; rw [hsplit, Finset.sum_insert hk_not]
    have hih := ih ⟨(k : ℕ) - 1, by omega⟩ (by dsimp; omega)
    dsimp [partialSumEquiv] at hih
    rw [hih]; dsimp [orderStatSpacing]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne]; ring

private lemma map_prefix_orderStatSpacing_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    (hr0 : 0 < r) (hrd : r ≤ d) {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hfm : Measurable f) (hf_nn : ∀ t, 0 ≤ f t)
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    {X : Fin d → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P) :
    P.map (fun ω (j : Fin r) ↦ orderStatSpacing X ⟨j, lt_of_lt_of_le j.isLt hrd⟩ ω) =
      (Measure.pi fun _ : Fin r ↦ volume).withDensity fun w ↦
        ENNReal.ofReal (orderStatInitDensity d r μ f (partialSumEquiv r w)) := by
  have hX_meas : AEMeasurable (fun ω k ↦ X k ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hlaw k).aemeasurable
  let prefixX : Ω → Fin r → ℝ := fun ω (j : Fin r) ↦
    orderStatVec X ω ⟨j, lt_of_lt_of_le j.isLt hrd⟩
  have hcomp : (fun ω (j : Fin r) ↦ orderStatSpacing X ⟨j, lt_of_lt_of_le j.isLt hrd⟩ ω) =
      (partialSumEquiv r).symm ∘ prefixX := by
    funext ω; apply (partialSumEquiv r).injective
    change partialSumEquiv r _ = partialSumEquiv r ((partialSumEquiv r).symm (prefixX ω))
    rw [(partialSumEquiv r).apply_symm_apply]
    exact partialSumEquiv_prefix_orderStatSpacing hrd X ω
  have hprefix_eq : prefixX = fun ω (j : Fin r) ↦
      TauCeti.orderStatistic ⟨j, lt_of_lt_of_le j.isLt hrd⟩ (fun l ↦ X l ω) := by
    ext ω j; exact orderStatVec_apply _ _ _
  have hlaw_X : P.map prefixX = (Measure.pi fun _ : Fin r ↦ volume).withDensity
      fun z ↦ ENNReal.ofReal (orderStatInitDensity d r μ f z) := by
    rw [hprefix_eq]; exact map_orderStatVec_init_eq_withDensity hr0 hrd hfm hf_nn hμ hindep hlaw
  have hprefixX_meas : AEMeasurable prefixX P := by
    rw [hprefix_eq]
    exact aemeasurable_pi_iff.mpr fun j ↦
      (TauCeti.measurable_orderStatistic _).comp_aemeasurable hX_meas
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
    (partialSumEquiv r).symm.measurable.aemeasurable hprefixX_meas, hlaw_X]
  ext S hS
  rw [Measure.map_apply (partialSumEquiv r).symm.measurable hS,
    withDensity_apply _ ((partialSumEquiv r).symm.measurable hS), withDensity_apply _ hS]
  have hinit_meas : Measurable fun z : Fin r → ℝ ↦
      ENNReal.ofReal (orderStatInitDensity d r μ f z) :=
    ENNReal.measurable_ofReal.comp (measurable_orderStatInitDensity (d := d) μ hfm)
  conv_lhs =>
    rw [← (measurePreserving_partialSumEquiv r).map_eq,
      setLIntegral_map ((partialSumEquiv r).symm.measurable hS) hinit_meas
        (partialSumEquiv r).measurable]
  rw [show partialSumEquiv r ⁻¹' ((partialSumEquiv r).symm ⁻¹' S) = S by ext w; simp]

/-- **Proposition 14 (`arXiv:2501.08939v1`, Section 4)**: for an i.i.d. sample of size $d$
from a decreasing failure rate ($\mathrm{DFR}$) probability distribution $\mu$ supported on
$[0, \infty)$ with Lebesgue density $f$, the order-statistic spacings $D_0 = X_{(0)}$ and
$D_k = X_{(k)} - X_{(k - 1)}$ ($1 \le k < d$) are conditionally increasing in sequence
($\mathrm{CIS}$). -/
theorem orderStatSpacing_isCondIncInSeq_of_isDFR {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [IsDFR μ]
    {f : ℝ → ℝ} (hfm : Measurable f) (hf_nn : ∀ t, 0 ≤ f t)
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (h0 : μ (Set.Iio 0) = 0)
    {X : Fin d → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P) :
    IsCondIncInSeq (fun k ω ↦ orderStatSpacing X k ω) P := by
  have : NullSingletonClass μ := ⟨fun x ↦ by
    rw [hμ, withDensity_apply _ (measurableSet_singleton x), setLIntegral_measure_zero _ _
      (measure_singleton x)]⟩
  have hsurv0 : survivalFun μ 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  have hsurv_pos : ∀ t : ℝ, 0 < survivalFun μ t :=
    survivalFun_pos_of_isDFR (by rw [hsurv0]; exact zero_lt_one)
  have hf_ae_Iio : ∀ᵐ x ∂volume, x < 0 → f x = 0 := by
    have hIio0 : ∫⁻ x in Set.Iio 0, ENNReal.ofReal (f x) ∂volume = 0 := by
      rw [← withDensity_apply _ measurableSet_Iio, ← hμ, h0]
    filter_upwards [(setLIntegral_eq_zero_iff measurableSet_Iio hfm.ennreal_ofReal).mp hIio0]
      with x hx hlt
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm (hx hlt).le zero_le)) (hf_nn x)
  intro i hi
  let r : ℕ := i
  have hr0 : 0 < r := hi
  have hrd : r < d := i.isLt
  let m : ℕ := d - r - 1
  have hdm : d - r = m + 1 := by dsimp [m]; omega
  let lastIdx : Fin r := ⟨r - 1, Nat.sub_lt hr0 Nat.zero_lt_one⟩
  let sumW : (Fin r → ℝ) → ℝ := fun w ↦ ∑ j : Fin r, w j
  have hsumW_meas : Measurable sumW :=
    Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  let condDens : (Fin r → ℝ) → ℝ → ℝ := fun w t ↦
    if 0 ≤ t then
      ((m + 1 : ℕ) : ℝ) * (survivalFun μ (sumW w + t) / survivalFun μ (sumW w)) ^ m *
        (f (sumW w + t) / survivalFun μ (sumW w))
    else 0
  have hcondDens_nn : ∀ w t, 0 ≤ condDens w t := by
    intro w t; dsimp [condDens]; split_ifs
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (div_nonneg (survivalFun_nonneg μ _) (survivalFun_nonneg μ _)) _))
        (div_nonneg (hf_nn _) (survivalFun_nonneg μ _))
    · exact le_rfl
  have hcondDens_meas : Measurable fun p : (Fin r → ℝ) × ℝ ↦ condDens p.1 p.2 := by
    unfold condDens
    refine Measurable.ite (measurableSet_le measurable_const measurable_snd) ?_ measurable_const
    have hsum_fst : Measurable fun p : (Fin r → ℝ) × ℝ ↦ sumW p.1 := hsumW_meas.comp measurable_fst
    exact ((measurable_const.mul
      ((((measurable_survivalFun μ).comp (hsum_fst.add measurable_snd)).div
        ((measurable_survivalFun μ).comp hsum_fst)).pow_const m)).mul
      ((hfm.comp (hsum_fst.add measurable_snd)).div
        ((measurable_survivalFun μ).comp hsum_fst)))
  let κFun : (Fin r → ℝ) → Measure ℝ := fun w ↦
    if 0 ≤ sumW w then
      volume.withDensity fun t ↦ ENNReal.ofReal (condDens w t)
    else
      Measure.dirac 0
  have hκ_meas : Measurable κFun := by
    refine Measurable.ite (measurableSet_le measurable_const hsumW_meas) ?_ measurable_const
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have heq : (fun w : Fin r → ℝ ↦
        (volume.withDensity fun t ↦ ENNReal.ofReal (condDens w t)) S) =
        fun w : Fin r → ℝ ↦
          ∫⁻ t, S.indicator (fun t ↦ ENNReal.ofReal (condDens w t)) t ∂volume := by
      ext w; rw [withDensity_apply _ hS, lintegral_indicator hS]
    rw [heq]
    exact ((ENNReal.measurable_ofReal.comp hcondDens_meas).indicator
      (hS.preimage measurable_snd)).lintegral_prod_right'
  let κ : Kernel (Fin r → ℝ) ℝ := ⟨κFun, hκ_meas⟩
  have h_tail_lintegral : ∀ (w : Fin r → ℝ) (u : ℝ), 0 ≤ u →
      ∫⁻ t in Set.Ici u, ENNReal.ofReal (condDens w t) ∂volume =
        ENNReal.ofReal ((survivalFun μ (sumW w + u) / survivalFun μ (sumW w)) ^ (m + 1)) := by
    intro w u hu
    let c := sumW w
    have hc : 0 < survivalFun μ c := hsurv_pos c
    have hpow_pos : 0 < survivalFun μ c ^ (m + 1) := pow_pos hc (m + 1)
    have hmp := measurePreserving_add_left volume c
    have hrewrite : ∀ t ∈ Set.Ici u,
        ENNReal.ofReal (condDens w t) =
          (ENNReal.ofReal (survivalFun μ c ^ (m + 1)))⁻¹ *
            ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * survivalFun μ (c + t) ^ m * f (c + t)) := by
      intro t ht
      have ht0 : 0 ≤ t := hu.trans ht
      dsimp [condDens, c]; rw [ite_eq_left ht0]
      have hdiv_eq :
          ((m + 1 : ℕ) : ℝ) * (survivalFun μ (sumW w + t) / survivalFun μ (sumW w)) ^ m *
            (f (sumW w + t) / survivalFun μ (sumW w)) =
          (((m + 1 : ℕ) : ℝ) * survivalFun μ (sumW w + t) ^ m * f (sumW w + t)) /
            survivalFun μ (sumW w) ^ (m + 1) := by
        rw [div_pow, pow_succ]; field_simp [hc.ne']
      rw [hdiv_eq, ENNReal.ofReal_div_of_pos hpow_pos, div_eq_mul_inv, mul_comm]
    have hpre : (fun t ↦ c + t) ⁻¹' Set.Ici (c + u) = Set.Ici u := by ext t; simp
    have htail_meas : Measurable fun s : ℝ ↦
        ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * survivalFun μ s ^ m * f s) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_const.mul ((measurable_survivalFun μ).pow_const m)).mul hfm)
    rw [setLIntegral_congr_fun measurableSet_Ici hrewrite,
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpow_pos).ne'),
      ← hpre, ← setLIntegral_map measurableSet_Ici htail_meas hmp.measurable,
      hmp.map_eq, setLIntegral_Ici_survivalFun_pow_mul_density hfm hf_nn hμ m (c + u),
      mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hpow_pos, div_pow]
  have hmarkov : IsMarkovKernel κ := ⟨fun w ↦ by
    dsimp [κ, κFun]; split_ifs with hw
    · refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hsupp : ∫⁻ t, ENNReal.ofReal (condDens w t) ∂volume =
          ∫⁻ t in Set.Ici 0, ENNReal.ofReal (condDens w t) ∂volume := by
        rw [← lintegral_indicator measurableSet_Ici]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ Set.Ici 0
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht]; simp only [Set.mem_Ici] at ht; simp [condDens, ht]
      rw [hsupp, h_tail_lintegral w 0 le_rfl, add_zero, div_self (hsurv_pos _).ne', one_pow,
        ENNReal.ofReal_one]
    · infer_instance⟩
  let prefixD : Ω → Fin r → ℝ := fun ω (j : Fin r) ↦
    orderStatSpacing X ⟨j, lt_trans j.isLt hrd⟩ ω
  let spacingDi : Ω → ℝ := fun ω ↦ orderStatSpacing X i ω
  have hX_meas : AEMeasurable (fun ω k ↦ X k ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hlaw k).aemeasurable
  have hspacing_meas : ∀ k : Fin d, AEMeasurable (orderStatSpacing X k) P := fun k ↦ by
    unfold orderStatSpacing; simp_rw [orderStatVec_apply]; split_ifs
    · exact (TauCeti.measurable_orderStatistic k).comp_aemeasurable hX_meas
    · exact ((TauCeti.measurable_orderStatistic k).comp_aemeasurable hX_meas).sub
        ((TauCeti.measurable_orderStatistic _).comp_aemeasurable hX_meas)
  have hprefix_meas : AEMeasurable prefixD P := aemeasurable_pi_iff.mpr fun j ↦ hspacing_meas _
  have hDi_meas : AEMeasurable spacingDi P := hspacing_meas i
  let volPiR : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ volume
  let volPiR1 : Measure (Fin (r + 1) → ℝ) := Measure.pi fun _ : Fin (r + 1) ↦ volume
  have hmp_r : MeasurePreserving (partialSumEquiv r) volPiR volPiR :=
    measurePreserving_partialSumEquiv r
  have hinit_psum_r_meas : Measurable fun w : Fin r → ℝ ↦
      ENNReal.ofReal (orderStatInitDensity d r μ f (partialSumEquiv r w)) :=
    (ENNReal.measurable_ofReal.comp (measurable_orderStatInitDensity (d := d) μ hfm)).comp
      (partialSumEquiv r).measurable
  have hinit_psum_r1_meas : Measurable fun w : Fin (r + 1) → ℝ ↦
      ENNReal.ofReal (orderStatInitDensity d (r + 1) μ f (partialSumEquiv (r + 1) w)) :=
    (ENNReal.measurable_ofReal.comp (measurable_orderStatInitDensity (d := d) μ hfm)).comp
      (partialSumEquiv (r + 1)).measurable
  have hlaw_prefix : P.map prefixD = volPiR.withDensity fun w ↦
      ENNReal.ofReal (orderStatInitDensity d r μ f (partialSumEquiv r w)) :=
    map_prefix_orderStatSpacing_eq_withDensity hr0 hrd.le hfm hf_nn hμ hindep hlaw
  have hlaw_pair : P.map (fun ω ↦ (prefixD ω, spacingDi ω)) =
      (volPiR.prod volume).withDensity fun p : (Fin r → ℝ) × ℝ ↦
        ENNReal.ofReal (orderStatInitDensity d (r + 1) μ f
          (partialSumEquiv (r + 1) (Fin.snoc p.1 p.2))) := by
    let prefixD1 : Ω → Fin (r + 1) → ℝ := fun ω (k : Fin (r + 1)) ↦
      orderStatSpacing X
        ⟨k, Nat.succ_le_of_lt (lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt hrd))⟩ ω
    have hlaw_D1 : P.map prefixD1 = volPiR1.withDensity fun w ↦
        ENNReal.ofReal (orderStatInitDensity d (r + 1) μ f (partialSumEquiv (r + 1) w)) :=
      map_prefix_orderStatSpacing_eq_withDensity (Nat.succ_pos r) (Nat.succ_le_of_lt hrd)
        hfm hf_nn hμ hindep hlaw
    let eR : (Fin (r + 1) → ℝ) ≃ᵐ ℝ × (Fin r → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) (Fin.last r)
    let snocEquiv : (Fin r → ℝ) × ℝ ≃ᵐ (Fin (r + 1) → ℝ) :=
      MeasurableEquiv.prodComm.trans eR.symm
    have hmp_snoc : MeasurePreserving snocEquiv (volPiR.prod volume) volPiR1 := by
      dsimp only [volPiR, volPiR1, snocEquiv, eR]
      exact (Measure.measurePreserving_swap).trans
        (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ volume) (Fin.last r)).symm
    have hsnoc_val : ∀ (w : Fin r → ℝ) (t : ℝ), snocEquiv (w, t) = Fin.snoc w t := by
      intro w t; ext k
      refine Fin.lastCases ?_ ?_ k
      · simp [snocEquiv, eR]; rfl
      · intro j; simp [snocEquiv, eR]; rfl
    have hcomp_pair : (fun ω ↦ (prefixD ω, spacingDi ω)) = snocEquiv.symm ∘ prefixD1 := by
      funext ω
      apply snocEquiv.injective
      change snocEquiv (prefixD ω, spacingDi ω) = snocEquiv (snocEquiv.symm (prefixD1 ω))
      rw [snocEquiv.apply_symm_apply, hsnoc_val]
      ext k; refine Fin.lastCases ?_ ?_ k
      · simp only [Fin.snoc_last, prefixD1, spacingDi]; congr 1
      · intro j; simp only [Fin.snoc_castSucc, prefixD, prefixD1]; congr 1
    rw [hcomp_pair, ← AEMeasurable.map_map_of_aemeasurable snocEquiv.symm.measurable.aemeasurable
      (aemeasurable_pi_iff.mpr fun k ↦ hspacing_meas _), hlaw_D1]
    ext S hS
    rw [Measure.map_apply snocEquiv.symm.measurable hS,
      withDensity_apply _ (snocEquiv.symm.measurable hS), withDensity_apply _ hS]
    conv_lhs =>
      rw [← hmp_snoc.map_eq,
        setLIntegral_map (snocEquiv.symm.measurable hS) hinit_psum_r1_meas snocEquiv.measurable]
    have hpre' : snocEquiv ⁻¹' (snocEquiv.symm ⁻¹' S) = S := by ext p; simp
    rw [hpre']; refine setLIntegral_congr_fun hS fun p _ ↦ ?_; rw [hsnoc_val]
  have hae_neg_sum : ∀ᵐ w ∂volPiR, sumW w < 0 →
      (Monotone (partialSumEquiv r w) → f (partialSumEquiv r w ⟨0, hr0⟩) = 0) ∧
      orderStatInitDensity d r μ f (partialSumEquiv r w) = 0 := by
    have hqmp0 : QuasiMeasurePreserving (fun y : Fin r → ℝ ↦ y ⟨0, hr0⟩) volPiR volume :=
      Measure.quasiMeasurePreserving_eval (fun _ : Fin r ↦ volume) ⟨0, hr0⟩
    have hae0 := (hqmp0.comp hmp_r.quasiMeasurePreserving).ae hf_ae_Iio
    filter_upwards [hae0] with w hw0 hsum_neg
    by_cases hm : Monotone (partialSumEquiv r w)
    · have hw_neg : ∃ j : Fin r, w j < 0 := by
        by_contra hall
        push Not at hall
        linarith [Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦ hall j]
      obtain ⟨j, hj⟩ := hw_neg
      by_cases hj0 : (j : ℕ) = 0
      · rw [show j = ⟨0, hr0⟩ from Fin.ext hj0] at hj
        have hlt0 : partialSumEquiv r w ⟨0, hr0⟩ < 0 := by
          dsimp [partialSumEquiv]; rwa [fin_filter_le_zero, Finset.sum_singleton]
        have hfz0 := hw0 hlt0; refine ⟨fun _ ↦ hfz0, ?_⟩
        rw [orderStatInitDensity_of_monotone hr0 hrd.le hm,
          Finset.prod_eq_zero (Finset.mem_univ ⟨0, hr0⟩) hfz0, mul_zero]
      · exfalso
        have hle := hm (show (⟨(j : ℕ) - 1, by omega⟩ : Fin r) ≤ j by simp [Fin.le_iff_val_le_val])
        obtain ⟨hsplit, hj_not⟩ := fin_filter_le_split j hj0
        dsimp [partialSumEquiv] at hle; rw [hsplit, Finset.sum_insert hj_not] at hle; linarith
    · exact ⟨fun hm' ↦ absurd hm' hm, orderStatInitDensity_of_not_monotone hm⟩
  have hsnoc_meas : Measurable fun p : (Fin r → ℝ) × ℝ ↦ (Fin.snoc p.1 p.2 : Fin (r + 1) → ℝ) :=
    measurable_pi_iff.mpr fun k ↦ Fin.lastCases
      (by simpa [Fin.snoc_last] using measurable_snd)
      (fun j ↦ by simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst)
      k
  have hinit_snoc_r1_meas : Measurable fun p : (Fin r → ℝ) × ℝ ↦
      ENNReal.ofReal (orderStatInitDensity d (r + 1) μ f
        (partialSumEquiv (r + 1) (Fin.snoc p.1 p.2))) :=
    hinit_psum_r1_meas.comp hsnoc_meas
  have hfin_pair : IsFiniteMeasure ((volPiR.prod volume).withDensity fun p : (Fin r → ℝ) × ℝ ↦
      ENNReal.ofReal (orderStatInitDensity d (r + 1) μ f
        (partialSumEquiv (r + 1) (Fin.snoc p.1 p.2)))) :=
    hlaw_pair ▸ Measure.isFiniteMeasure_map _ _
  have hcond : HasCondDistrib spacingDi prefixD κ P := by
    refine ⟨hprefix_meas.prodMk hDi_meas, ?_⟩
    rw [hlaw_prefix, hlaw_pair]
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.compProd_apply_prod hA hB, withDensity_apply _ (hA.prod hB),
      setLIntegral_withDensity_eq_setLIntegral_mul _ hinit_psum_r_meas
        (Kernel.measurable_coe κ hB) hA,
      ← lintegral_indicator (hA.prod hB),
      lintegral_prod _ (hinit_snoc_r1_meas.indicator (hA.prod hB)).aemeasurable,
      ← lintegral_indicator hA]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_neg_sum] with w hw_neg_zero
    by_cases hwA : w ∈ A
    · rw [Set.indicator_of_mem hwA, Pi.mul_apply]
      by_cases hw0 : 0 ≤ sumW w
      · dsimp [κ, κFun]
        have hcond_t_meas : Measurable fun t : ℝ ↦ ENNReal.ofReal (condDens w t) :=
          (hcondDens_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw0 h), withDensity_apply _ hB,
          ← lintegral_const_mul _ hcond_t_meas, ← lintegral_indicator hB]
        refine lintegral_congr fun t ↦ ?_
        by_cases htB : t ∈ B
        · rw [Set.indicator_of_mem htB, Set.indicator_of_mem (Set.mem_prod.mpr ⟨hwA, htB⟩),
            ← ENNReal.ofReal_mul (orderStatInitDensity_nonneg μ hf_nn _),
            partialSumEquiv_snoc hr0]
          congr 1
          by_cases hmw : Monotone (partialSumEquiv r w)
          · by_cases ht0 : 0 ≤ t
            · have hm_snoc : Monotone (Fin.snoc (partialSumEquiv r w) (sumW w + t)) := by
                refine Fin.monotone_iff_le_succ.mpr fun k : Fin r ↦ ?_
                by_cases hk : (k : ℕ) + 1 = r
                · have hks : k.succ = Fin.last r := Fin.ext hk
                  have hk_eq : k = ⟨r - 1, Nat.sub_lt hr0 Nat.zero_lt_one⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hks, Fin.snoc_last, Fin.snoc_castSucc, hk_eq, partialSumEquiv_last_eq_sum hr0]
                  linarith
                · have hk_succ : k.succ = (⟨(k : ℕ) + 1, by omega⟩ : Fin r).castSucc := rfl
                  have h1 : Fin.snoc (α := fun _ ↦ ℝ) (partialSumEquiv r w) (sumW w + t)
                      k.castSucc = partialSumEquiv r w k := Fin.snoc_castSucc _ _ _
                  have h2 : Fin.snoc (α := fun _ ↦ ℝ) (partialSumEquiv r w) (sumW w + t)
                      (⟨(k : ℕ) + 1, by omega⟩ : Fin r).castSucc =
                      partialSumEquiv r w ⟨(k : ℕ) + 1, by omega⟩ := Fin.snoc_castSucc _ _ _
                  rw [h1, hk_succ, h2]; exact hmw (Fin.le_iff_val_le_val.mpr (Nat.le_succ _))
              have hlast_snoc : Fin.snoc (α := fun _ ↦ ℝ) (partialSumEquiv r w) (sumW w + t)
                  (Fin.last r) = sumW w + t := Fin.snoc_last _ _
              rw [orderStatInitDensity_of_monotone hr0 hrd.le hmw,
                orderStatInitDensity_of_monotone (Nat.succ_pos r) (Nat.succ_le_of_lt hrd) hm_snoc,
                Fin.prod_univ_succAbove _ (Fin.last r), hlast_snoc]
              simp only [Fin.succAbove_last, Fin.snoc_castSucc, partialSumEquiv_last_eq_sum hr0]
              dsimp [condDens, sumW]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht0 h)]
              have hsnoc_r : Fin.snoc (α := fun _ ↦ ℝ) (partialSumEquiv r w) (∑ j, w j + t)
                  ⟨r, Nat.lt_succ_self r⟩ = ∑ j, w j + t := Fin.snoc_last _ _
              rw [hsnoc_r]
              have hd1 : d - (r + 1) = m := by dsimp [m]; omega
              have hfact_div : ((d.factorial / (d - r).factorial : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) =
                  ((d.factorial / (d - (r + 1)).factorial : ℕ) : ℝ) := by
                have hne (n : ℕ) : (n.factorial : ℝ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
                rw [Nat.cast_div (Nat.factorial_dvd_factorial (by omega)) (hne _),
                  Nat.cast_div (Nat.factorial_dvd_factorial (by omega)) (hne _),
                  hdm, hd1, Nat.factorial_succ, Nat.cast_mul]
                have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
                field_simp [hm_ne, hne m]
              symm
              calc ((d.factorial / (d - r).factorial : ℕ) : ℝ) *
                      survivalFun μ (∑ j, w j) ^ (d - r) *
                      (∏ k : Fin r, f (partialSumEquiv r w k)) * (((m + 1 : ℕ) : ℝ) *
                        (survivalFun μ ((∑ j, w j) + t) / survivalFun μ (∑ j, w j)) ^ m *
                        (f ((∑ j, w j) + t) / survivalFun μ (∑ j, w j)))
                  = (((d.factorial / (d - r).factorial : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) *
                      survivalFun μ ((∑ j, w j) + t) ^ m *
                      (f ((∑ j, w j) + t) * ∏ k : Fin r, f (partialSumEquiv r w k)) := by
                    rw [hdm, div_pow, pow_succ]
                    field_simp [(hsurv_pos (∑ j, w j)).ne']
                _ = ((d.factorial / (d - (r + 1)).factorial : ℕ) : ℝ) *
                      survivalFun μ ((∑ j, w j) + t) ^ (d - (r + 1)) *
                      (f ((∑ j, w j) + t) * ∏ k : Fin r, f (partialSumEquiv r w k)) := by
                    rw [hfact_div, hd1]
            · have hnm_snoc : ¬ Monotone (Fin.snoc (partialSumEquiv r w) (sumW w + t)) := by
                intro hm
                have hle := hm (Fin.le_last (Fin.castSucc lastIdx))
                simp only [Fin.snoc_castSucc, Fin.snoc_last, lastIdx,
                  partialSumEquiv_last_eq_sum hr0] at hle
                linarith
              dsimp [condDens]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht0), mul_zero,
                orderStatInitDensity_of_not_monotone hnm_snoc]
          · have hnm_snoc : ¬ Monotone (Fin.snoc (partialSumEquiv r w) (sumW w + t)) := by
              intro hm; exact hmw fun a b hab ↦ by
                simpa using hm (Fin.castSucc_le_castSucc_iff.mpr hab)
            rw [orderStatInitDensity_of_not_monotone hmw, zero_mul,
              orderStatInitDensity_of_not_monotone hnm_snoc]
        · rw [Set.indicator_of_notMem htB,
            Set.indicator_of_notMem (fun h ↦ htB (Set.mem_prod.mp h).2)]
      · obtain ⟨hf0_of_mono, hinit0⟩ := hw_neg_zero (not_le.mp hw0)
        rw [hinit0, ENNReal.ofReal_zero, zero_mul]; symm
        have hzero : ∀ t : ℝ, (A ×ˢ B).indicator (fun p : (Fin r → ℝ) × ℝ ↦
            ENNReal.ofReal (orderStatInitDensity d (r + 1) μ f
              (partialSumEquiv (r + 1) (Fin.snoc p.1 p.2)))) (w, t) = 0 := by
          intro t
          by_cases htB : t ∈ B
          · rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hwA, htB⟩), partialSumEquiv_snoc hr0]
            have hzero_snoc : orderStatInitDensity d (r + 1) μ f
                (Fin.snoc (partialSumEquiv r w) (sumW w + t)) = 0 := by
              by_cases hm : Monotone (Fin.snoc (partialSumEquiv r w) (sumW w + t))
              · have hmw : Monotone (partialSumEquiv r w) := fun a b hab ↦ by
                  simpa using hm (Fin.castSucc_le_castSucc_iff.mpr hab)
                rw [orderStatInitDensity_of_monotone (Nat.succ_pos r)
                  (Nat.succ_le_of_lt hrd) hm, Fin.prod_univ_succ]
                change _ * (f (Fin.snoc (α := fun _ ↦ ℝ) (partialSumEquiv r w) (sumW w + t)
                  (⟨0, hr0⟩ : Fin r).castSucc) * _) = 0
                rw [Fin.snoc_castSucc, hf0_of_mono hmw]; ring
              · exact orderStatInitDensity_of_not_monotone hm
            rw [hzero_snoc, ENNReal.ofReal_zero]
          · rw [Set.indicator_of_notMem (fun h ↦ htB (Set.mem_prod.mp h).2)]
        simp_rw [hzero, lintegral_zero]
    · rw [Set.indicator_of_notMem hwA]
      trans ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂volume
      · exact lintegral_congr fun t ↦ Set.indicator_of_notMem (fun h ↦ hwA (Set.mem_prod.mp h).1) _
      · exact lintegral_zero
  have h_eval_nonneg : ∀ (w : Fin r → ℝ) (t : ℝ), 0 ≤ t → (κ w).real (Set.Ioi t) =
      if 0 ≤ sumW w then
        (survivalFun μ (sumW w + t) / survivalFun μ (sumW w)) ^ (m + 1) else 0 := by
    intro w t ht; dsimp [κ, κFun]; split_ifs with hw
    · rw [measureReal_def, withDensity_apply _ measurableSet_Ioi, setLIntegral_congr Ioi_ae_eq_Ici,
        h_tail_lintegral w t ht, ENNReal.toReal_ofReal (pow_nonneg
          (div_nonneg (survivalFun_nonneg μ _) (hsurv_pos _).le) _)]
    · rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi,
        Set.indicator_of_notMem (not_lt.mpr ht), ENNReal.toReal_zero]
  have h_eval_neg : ∀ (w : Fin r → ℝ) (t : ℝ), t < 0 → (κ w).real (Set.Ioi t) = 1 := by
    intro w t ht; dsimp [κ, κFun]; split_ifs with hw
    · rw [measureReal_def, withDensity_apply _ measurableSet_Ioi]
      have hsupp : ∫⁻ s in Set.Ioi t, ENNReal.ofReal (condDens w s) ∂volume =
          ∫⁻ s in Set.Ici 0, ENNReal.ofReal (condDens w s) ∂volume := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ici]
        refine lintegral_congr fun s ↦ ?_; by_cases hs : 0 ≤ s
        · rw [Set.indicator_of_mem (ht.trans_le hs), Set.indicator_of_mem hs]
        · conv_rhs => rw [Set.indicator_of_notMem hs]
          simp [condDens, hs]
      rw [hsupp, h_tail_lintegral w 0 le_rfl, add_zero, div_self (hsurv_pos _).ne', one_pow,
        ENNReal.ofReal_one, ENNReal.toReal_one]
    · rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi,
        Set.indicator_of_mem ht, Pi.one_apply, ENNReal.toReal_one]
  have hdfr_div := ((isDFR_iff_monotoneOn_div (by rw [hsurv0]; exact zero_lt_one)).mp ‹IsDFR μ›).2
  refine ⟨κ, hmarkov, hcond, fun t w w' hww' ↦ ?_⟩
  dsimp only; by_cases ht : 0 ≤ t
  · rw [h_eval_nonneg w t ht, h_eval_nonneg w' t ht]
    have hsum_le : sumW w ≤ sumW w' := Finset.sum_le_sum fun j _ ↦ hww' j
    split_ifs with hw hw' hw'
    · exact pow_le_pow_left₀ (div_nonneg (survivalFun_nonneg μ _) (hsurv_pos _).le)
        (hdfr_div ht hw hw' hsum_le) (m + 1)
    · exact absurd (hw.trans hsum_le) hw'
    · exact pow_nonneg (div_nonneg (survivalFun_nonneg μ _) (hsurv_pos _).le) _
    · exact le_rfl
  · rw [h_eval_neg w t (not_le.mp ht), h_eval_neg w' t (not_le.mp ht)]

private lemma hasCondDistrib_comap_equiv {Ω β β' γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace β'] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → β} {Y : Ω → γ}
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) (e : β ≃ᵐ β')
    {κ : Kernel β' γ} [IsMarkovKernel κ] (hcond : HasCondDistrib Y (e ∘ Z) κ P) :
    HasCondDistrib Y Z (κ.comap e e.measurable) P := by
  refine ⟨hZ.prodMk hY, ?_⟩
  let F : β' × γ ≃ᵐ β × γ := e.symm.prodCongr (MeasurableEquiv.refl γ)
  have hcomp : (fun ω ↦ (Z ω, Y ω)) = F ∘ (fun ω ↦ ((e ∘ Z) ω, Y ω)) := by
    funext ω; exact Prod.ext (e.symm_apply_apply (Z ω)).symm rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable F.measurable.aemeasurable
    ((e.measurable.comp_aemeasurable hZ).prodMk hY), hcond.map_eq]
  ext S hS
  rw [Measure.map_apply F.measurable hS, Measure.compProd_apply (F.measurable hS),
    Measure.compProd_apply hS, ← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hZ,
    lintegral_map (Kernel.measurable_kernel_prodMk_left (F.measurable hS)) e.measurable]
  refine lintegral_congr fun b ↦ ?_
  rw [Kernel.comap_apply]; congr 1; ext y
  have hF : F (e b, y) = (b, y) := Prod.ext (e.symm_apply_apply b) rfl
  simp [hF]

private lemma shift_dfr_setup {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hfm : Measurable f)
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    {a : ℝ} (ha : μ (Set.Iio a) = 0)
    (hdfr : ∀ ⦃s t δ : ℝ⦄, a ≤ s → s ≤ t → 0 ≤ δ →
      survivalFun μ (s + δ) * survivalFun μ t ≤ survivalFun μ (t + δ) * survivalFun μ s) :
    let μ' : Measure ℝ := μ.map (· - a)
    IsProbabilityMeasure μ' ∧ IsDFR μ' ∧
      μ' = volume.withDensity (fun t ↦ ENNReal.ofReal (f (t + a))) ∧ μ' (Set.Iio 0) = 0 := by
  let μ' : Measure ℝ := μ.map (· - a)
  have hprob : IsProbabilityMeasure μ' :=
    ⟨by rw [Measure.map_apply (measurable_sub_const a) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hsurv (t : ℝ) : survivalFun μ' t = survivalFun μ (t + a) := by
    rw [survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi, measureReal_def,
      measureReal_def, Measure.map_apply (measurable_sub_const a) measurableSet_Ioi]
    congr 2; ext x; simp
  have hdfr' : IsDFR μ' := isDFR_iff.mpr fun s t δ hs hst hδ ↦ by
    simp only [hsurv, add_right_comm s δ a, add_right_comm t δ a]
    exact hdfr (by linarith) (by linarith) hδ
  have hdens : μ' = volume.withDensity fun t ↦ ENNReal.ofReal (f (t + a)) := by
    ext S hS
    rw [Measure.map_apply (measurable_sub_const a) hS, hμ,
      withDensity_apply _ (measurable_sub_const a hS), withDensity_apply _ hS]
    have hmp := measurePreserving_add_right volume a
    conv_lhs =>
      rw [← hmp.map_eq, setLIntegral_map (measurable_sub_const a hS) hfm.ennreal_ofReal
        hmp.measurable]
    rw [show (· + a) ⁻¹' ((· - a) ⁻¹' S) = S by ext t; simp]
  have h0 : μ' (Set.Iio 0) = 0 := by
    rw [Measure.map_apply (measurable_sub_const a) measurableSet_Iio]
    simpa [Set.preimage, Set.Iio, sub_neg] using ha
  exact ⟨hprob, hdfr', hdens, h0⟩

/-- **Proposition 11 (`arXiv:2501.08939v1`, Section 4, arbitrary lower support bound
$a \in \mathbb{R}$)**: for an i.i.d. sample of size $d \ge 2$ from a probability distribution
$\mu$ supported on $[a, \infty)$ with Lebesgue density $f$ satisfying the DFR inequality on
$[a, \infty)$, $\mathrm{PRD}(X_{(j)} - X_{(i)} \mid X_{(i)})$ holds for every $0 \le i < j < d$. -/
theorem orderStatDiff_isPosRegressionDep_of_isDFR_on_Ici {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hfm : Measurable f) (hf_nn : ∀ t, 0 ≤ f t)
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    {a : ℝ} (ha : μ (Set.Iio a) = 0)
    (hdfr : ∀ ⦃s t δ : ℝ⦄, a ≤ s → s ≤ t → 0 ≤ δ →
      survivalFun μ (s + δ) * survivalFun μ t ≤ survivalFun μ (t + δ) * survivalFun μ s)
    {X : Fin d → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P)
    {i j : Fin d} (hij : i < j) :
    IsPosRegressionDep (fun ω ↦ orderStatVec X ω j - orderStatVec X ω i)
      (fun ω ↦ orderStatVec X ω i) P := by
  obtain ⟨hprob', hdfr', hdens', h0'⟩ := shift_dfr_setup hfm hμ ha hdfr
  let X' : Fin d → Ω → ℝ := fun k ↦ (· - a) ∘ X k
  have hX'_law (k : Fin d) : HasLaw (X' k) (μ.map (· - a)) P :=
    ⟨(measurable_sub_const a).comp_aemeasurable (hlaw k).aemeasurable, by
      change Measure.map ((· - a) ∘ X k) P = _
      rw [← AEMeasurable.map_map_of_aemeasurable (measurable_sub_const a).aemeasurable
        (hlaw k).aemeasurable, (hlaw k).map_eq]⟩
  have hos (ω : Ω) (k : Fin d) : orderStatVec X' ω k = orderStatVec X ω k - a := by
    simpa [orderStatVec_apply, X', Function.comp_def] using
      TauCeti.orderStatistic_comp_of_monotone (· - a) (fun _ _ h ↦ sub_le_sub_right h a) k
        (fun m ↦ X m ω)
  obtain ⟨κ, hmk, hcond, hmono⟩ :=
    orderStatDiff_isPosRegressionDep_of_isDFR (X := X') (hfm.comp (measurable_add_const a))
      (fun t ↦ hf_nn (t + a)) hdens' h0'
      (hindep.comp (fun _ ↦ (· - a)) (fun _ ↦ measurable_sub_const a)) hX'_law hij
  rw [show (fun ω ↦ orderStatVec X' ω j - orderStatVec X' ω i) =
      (fun ω ↦ orderStatVec X ω j - orderStatVec X ω i) by funext ω; rw [hos, hos]; ring,
    show (fun ω ↦ orderStatVec X' ω i) =
      (MeasurableEquiv.subRight a) ∘ (fun ω ↦ orderStatVec X ω i) by
      funext ω; exact hos ω i] at hcond
  have hX_meas : AEMeasurable (fun ω k ↦ X k ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hlaw k).aemeasurable
  have hXi_meas := (TauCeti.measurable_orderStatistic i).comp_aemeasurable hX_meas
  have hXj_meas := (TauCeti.measurable_orderStatistic j).comp_aemeasurable hX_meas
  exact ⟨κ.comap (MeasurableEquiv.subRight a) (MeasurableEquiv.subRight a).measurable,
    inferInstance, hasCondDistrib_comap_equiv hXi_meas (hXj_meas.sub hXi_meas) _ hcond,
    fun y hy x x' hxx' ↦ hmono y hy (sub_le_sub_right hxx' a)⟩

/-- **Proposition 14 (`arXiv:2501.08939v1`, Section 4, arbitrary lower support bound
$a \in \mathbb{R}$)**: for an i.i.d. sample of size $d$ from a probability distribution $\mu$
supported on $[a, \infty)$ with Lebesgue density $f$ satisfying the DFR inequality on
$[a, \infty)$, the order-statistic spacings $D_0 = X_{(0)}$ and $D_k = X_{(k)} - X_{(k - 1)}$
($1 \le k < d$) are $\mathrm{CIS}$. -/
theorem orderStatSpacing_isCondIncInSeq_of_isDFR_on_Ici {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hfm : Measurable f) (hf_nn : ∀ t, 0 ≤ f t)
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    {a : ℝ} (ha : μ (Set.Iio a) = 0)
    (hdfr : ∀ ⦃s t δ : ℝ⦄, a ≤ s → s ≤ t → 0 ≤ δ →
      survivalFun μ (s + δ) * survivalFun μ t ≤ survivalFun μ (t + δ) * survivalFun μ s)
    {X : Fin d → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P) :
    IsCondIncInSeq (fun k ω ↦ orderStatSpacing X k ω) P := by
  obtain ⟨hprob', hdfr', hdens', h0'⟩ := shift_dfr_setup hfm hμ ha hdfr
  let X' : Fin d → Ω → ℝ := fun k ↦ (· - a) ∘ X k
  have hX'_law (k : Fin d) : HasLaw (X' k) (μ.map (· - a)) P :=
    ⟨(measurable_sub_const a).comp_aemeasurable (hlaw k).aemeasurable, by
      change Measure.map ((· - a) ∘ X k) P = _
      rw [← AEMeasurable.map_map_of_aemeasurable (measurable_sub_const a).aemeasurable
        (hlaw k).aemeasurable, (hlaw k).map_eq]⟩
  have hos (ω : Ω) (k : Fin d) : orderStatVec X' ω k = orderStatVec X ω k - a := by
    simpa [orderStatVec_apply, X', Function.comp_def] using
      TauCeti.orderStatistic_comp_of_monotone (· - a) (fun _ _ h ↦ sub_le_sub_right h a) k
        (fun m ↦ X m ω)
  have hsp (k : Fin d) (ω : Ω) : orderStatSpacing X' k ω =
      if (k : ℕ) = 0 then orderStatSpacing X k ω - a else orderStatSpacing X k ω := by
    unfold orderStatSpacing
    split_ifs with hk
    · exact hos ω k
    · rw [hos, hos]; ring
  have hcis := orderStatSpacing_isCondIncInSeq_of_isDFR (X := X')
    (hfm.comp (measurable_add_const a)) (fun t ↦ hf_nn (t + a)) hdens' h0'
    (hindep.comp (fun _ ↦ (· - a)) (fun _ ↦ measurable_sub_const a)) hX'_law
  have hX_meas : AEMeasurable (fun ω k ↦ X k ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hlaw k).aemeasurable
  have hsp_meas (k : Fin d) : AEMeasurable (orderStatSpacing X k) P := by
    unfold orderStatSpacing; simp_rw [orderStatVec_apply]; split_ifs
    · exact (TauCeti.measurable_orderStatistic k).comp_aemeasurable hX_meas
    · exact ((TauCeti.measurable_orderStatistic k).comp_aemeasurable hX_meas).sub
        ((TauCeti.measurable_orderStatistic _).comp_aemeasurable hX_meas)
  intro i hi
  obtain ⟨κ, hmk, hcond, hmono⟩ := hcis i hi
  let e : (Fin i → ℝ) ≃ᵐ (Fin i → ℝ) :=
    { toFun := fun z j ↦ if (j : ℕ) = 0 then z j - a else z j
      invFun := fun z j ↦ if (j : ℕ) = 0 then z j + a else z j
      left_inv := fun z ↦ by ext j; dsimp; split_ifs <;> ring
      right_inv := fun z ↦ by ext j; dsimp; split_ifs <;> ring
      measurable_toFun := measurable_pi_iff.mpr fun j ↦ by
        dsimp only [Equiv.coe_fn_mk]
        split_ifs
        · exact (measurable_pi_apply j : Measurable fun z : Fin i → ℝ ↦ z j).sub_const a
        · exact measurable_pi_apply j
      measurable_invFun := measurable_pi_iff.mpr fun j ↦ by
        dsimp only [Equiv.symm, Equiv.coe_fn_mk]
        split_ifs
        · exact (measurable_pi_apply j : Measurable fun z : Fin i → ℝ ↦ z j).add_const a
        · exact measurable_pi_apply j }
  have he_mono : Monotone e := fun z z' hzz' j ↦ by
    dsimp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    split_ifs
    · exact sub_le_sub_right (hzz' j) a
    · exact hzz' j
  dsimp only at hcond
  rw [show (fun ω ↦ orderStatSpacing X' i ω) = (fun ω ↦ orderStatSpacing X i ω) by
      funext ω; rw [hsp, ite_eq_right_iff.mpr (fun h ↦ absurd h hi.ne')],
    show (fun ω (j : Fin i) ↦ orderStatSpacing X' ⟨j, lt_trans j.isLt i.isLt⟩ ω) =
      e ∘ (fun ω (j : Fin i) ↦ orderStatSpacing X ⟨j, lt_trans j.isLt i.isLt⟩ ω) by
      funext ω j; exact hsp ⟨j, lt_trans j.isLt i.isLt⟩ ω] at hcond
  exact ⟨κ.comap e e.measurable, inferInstance,
    hasCondDistrib_comap_equiv (aemeasurable_pi_iff.mpr fun j ↦ hsp_meas _) (hsp_meas i) e hcond,
    fun t z z' hzz' ↦ hmono t (he_mono hzz')⟩

private theorem witness_orderStatSpacings_expMeasure :
    let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ expMeasure 1
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun k ω ↦ ω k
    IsPosRegressionDep (fun ω ↦ orderStatVec X ω 1 - orderStatVec X ω 0)
        (fun ω ↦ orderStatVec X ω 0) P ∧
      IsCondIncInSeq (fun k ω ↦ orderStatSpacing X k ω) P := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsDFR (expMeasure 1) := isDFR_expMeasure one_pos
  have hμ : expMeasure 1 = volume.withDensity fun t ↦ ENNReal.ofReal (exponentialPDFReal 1 t) := rfl
  have h0 : (expMeasure 1) (Set.Iio 0) = 0 := by
    rw [hμ, withDensity_apply _ measurableSet_Iio]; exact lintegral_exponentialPDF_of_nonpos le_rfl
  exact ⟨orderStatDiff_isPosRegressionDep_of_isDFR_on_Ici (a := 0) (measurable_exponentialPDFReal 1)
      (exponentialPDFReal_nonneg one_pos) hμ h0 (fun s t δ hs hst hδ ↦
        IsDFR.survivalFun_mul_le hs hst hδ) (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
      (fun k ↦ ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval _ k).map_eq⟩)
      (i := 0) (j := 1) (by decide),
    orderStatSpacing_isCondIncInSeq_of_isDFR_on_Ici (a := 0) (measurable_exponentialPDFReal 1)
      (exponentialPDFReal_nonneg one_pos) hμ h0 (fun s t δ hs hst hδ ↦
        IsDFR.survivalFun_mul_le hs hst hδ) (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
      (fun k ↦ ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval _ k).map_eq⟩)⟩

end OrderStatSpacingsCIS
end Papers.arxiv_2501_08939
