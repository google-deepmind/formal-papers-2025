module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Cinque, Enzo Orsingher,
   "Interacting point processes", arXiv:2510.12531, https://arxiv.org/abs/2510.12531, DOI:
   https://doi.org/10.1007/s10959-026-01502-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2510_12531.BirthDeathMigration

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Independence.InfinitePi

/-!
# Difference of Two Independent Birth-Death Processes (Section 3.2)

Formalizes Section 3.2 (`CinqueOrsingher_InteractingPointProcesses_03.tex`, lines 773–801) of
Cinque and Orsingher (*Interacting point processes*, `arXiv:2510.12531v1`) under standard Lean
axioms:
- the homogeneous 1D linear birth-death probability mass formula `(3.39)` (`birthDeathProb`,
  `birthDeathPMF`, `birthDeathLaw`), including its critical limit $\lambda = \mu$, initial
  condition $p_k(0) = \delta_{k, 1}$, zero-$\eta$ embedding into `IsBirthDeathMigrationProcess`,
  and verification of the 1D forward birth-death ODE system for $k = 0$ and $k \ge 1$;
- the exact difference probabilities `(3.40)` for two independent birth-death processes
  $N_1(t) - N_2(t)$ at $k > 0$, $k < 0$, and $k = 0$
  (`prob_sub_eq_of_indep_birthDeath_pos`, `prob_sub_eq_of_indep_birthDeath_neg`,
  `prob_sub_eq_of_indep_birthDeath_zero`), the geometric-series derivation from `PMF` convolution,
  and the symmetric reduction $\lambda_1 = \lambda_2 = \lambda$, $\mu_1 = \mu_2 = \mu$
  (`prob_sub_eq_of_indep_birthDeath_symm`);
- concrete product-space witness realizing a pair of independent 1D linear birth-death processes
  jointly as a zero-migration `IsBirthDeathMigrationProcess`
  (`exists_indep_birthDeath_bdmProcess`).

## Source correspondence

- Equation `(3.39)`, lines 776–783.
- Equation `(3.40)` and unnumbered `k < 0`,
  `k = 0`, and symmetric $\lambda_1 = \lambda_2, \mu_1 = \mu_2$ formulas, lines 785–800.

## Formalization Notes

- Equation `(3.39)` (line 779): in the paper's convention $0 \notin \mathbb{N}$ (`k \in \mathbb{N}`
  for $k \ge 1$); `birthDeathProb` dispatches $k = 0$ vs. $k \ge 1$ on `ℕ = {0, 1, 2, ...}` and
  assumes $\lambda \ne \mu$ for the rational exponential form (falling back to the critical
  $\lambda = \mu$ law `t^...` when $\lambda = \mu$).
- Equation `(3.40)` (lines 792, 795, 798–800): divides by $\mu_1, \mu_2$ in
  $\frac{\lambda_i}{\mu_i} P\{N_i(t) = 0\}$, which requires $\mu_1 > 0, \mu_2 > 0$ (and $\mu > 0$
  in the symmetric form); `prob_sub_eq_of_indep_birthDeath_*` states the division-by-$\mu$ forms
  under $0 < \mu_1, \mu_2$ alongside unconditional geometric-ratio forms using
  `birthDeathRatio`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

/-! ### 1. Marginal Law of a 1D Linear Birth-Death Process `(3.39)` -/

/-- Geometric decay ratio $q(t) = \frac{\lambda (1 - e^{-(\lambda - \mu) t})}{\lambda - \mu
e^{-(\lambda - \mu) t}}$ (or $\frac{\lambda t}{1 + \lambda t}$ when $\lambda = \mu$) for a 1D
linear birth-death process starting at $1$. -/
def birthDeathRatio (lam mu t : ℝ) : ℝ :=
  if lam = mu then lam * t / (1 + lam * t)
  else lam * (1 - Real.exp (-(lam - mu) * t)) / (lam - mu * Real.exp (-(lam - mu) * t))

/-- Definitional unfolding of `birthDeathRatio`. -/
lemma birthDeathRatio_def (lam mu t : ℝ) :
    birthDeathRatio lam mu t =
      if lam = mu then lam * t / (1 + lam * t)
      else lam * (1 - Real.exp (-(lam - mu) * t)) / (lam - mu * Real.exp (-(lam - mu) * t)) :=
  by rfl

/-- Marginal probability mass `(3.39)` of a homogeneous 1D linear birth-death process starting at
$N(0) = 1$ with birth rate `lam ≥ 0` and death rate `mu ≥ 0`, extended continuously to the critical
branch `lam = mu`. -/
def birthDeathProb (lam mu t : ℝ) (k : ℕ) : ℝ :=
  if lam = mu then
    if k = 0 then lam * t / (1 + lam * t)
    else (lam * t) ^ (k - 1) / (1 + lam * t) ^ (k + 1)
  else
    if k = 0 then
      mu * (1 - Real.exp (-(lam - mu) * t)) / (lam - mu * Real.exp (-(lam - mu) * t))
    else
      Real.exp (-(lam - mu) * t) * (lam - mu) ^ 2 *
          (lam * (1 - Real.exp (-(lam - mu) * t))) ^ (k - 1) /
        (lam - mu * Real.exp (-(lam - mu) * t)) ^ (k + 1)

/-- Definitional unfolding of `birthDeathProb`. -/
lemma birthDeathProb_def (lam mu t : ℝ) (k : ℕ) :
    birthDeathProb lam mu t k =
      if lam = mu then
        if k = 0 then lam * t / (1 + lam * t)
        else (lam * t) ^ (k - 1) / (1 + lam * t) ^ (k + 1)
      else
        if k = 0 then
          mu * (1 - Real.exp (-(lam - mu) * t)) / (lam - mu * Real.exp (-(lam - mu) * t))
        else
          Real.exp (-(lam - mu) * t) * (lam - mu) ^ 2 *
              (lam * (1 - Real.exp (-(lam - mu) * t))) ^ (k - 1) /
            (lam - mu * Real.exp (-(lam - mu) * t)) ^ (k + 1) := by rfl

section BirthDeathMarginalHelpers

private lemma bd_denom_ne_zero {lam mu t : ℝ} (hle : lam ≠ mu) (ht : 0 ≤ t)
    (hmu : 0 ≤ mu) :
    lam - mu * Real.exp (-(lam - mu) * t) ≠ 0 := by
  rcases lt_or_gt_of_ne hle with hlt | hgt
  · have hexp : 1 ≤ Real.exp (-(lam - mu) * t) := Real.one_le_exp (by nlinarith)
    have hmul : mu ≤ mu * Real.exp (-(lam - mu) * t) := le_mul_of_one_le_right hmu hexp
    linarith
  · have hexp : Real.exp (-(lam - mu) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hmul : mu * Real.exp (-(lam - mu) * t) ≤ mu := mul_le_of_le_one_right hmu hexp
    linarith

private lemma bd_ratio_bounds {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    0 ≤ birthDeathRatio lam mu t ∧ birthDeathRatio lam mu t < 1 := by
  rw [birthDeathRatio_def]
  by_cases hlm : lam = mu
  · simp only [hlm, ↓reduceIte]
    have hden : 0 < 1 + mu * t := by nlinarith
    exact ⟨div_nonneg (mul_nonneg hmu ht) hden.le, (div_lt_one hden).mpr (by linarith)⟩
  · simp only [hlm, ↓reduceIte]
    rcases lt_or_gt_of_ne hlm with hlt | hgt
    · have hexp : 1 ≤ Real.exp (-(lam - mu) * t) := Real.one_le_exp (by nlinarith)
      have hden : lam - mu * Real.exp (-(lam - mu) * t) < 0 := by
        have hmul : mu ≤ mu * Real.exp (-(lam - mu) * t) := le_mul_of_one_le_right hmu hexp
        linarith
      have hnum : lam * (1 - Real.exp (-(lam - mu) * t)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlam (by linarith)
      have hdiff : lam * (1 - Real.exp (-(lam - mu) * t)) >
          lam - mu * Real.exp (-(lam - mu) * t) := by
        have h1 : 0 < (mu - lam) * Real.exp (-(lam - mu) * t) :=
          mul_pos (sub_pos.mpr hlt) (Real.exp_pos _)
        linarith
      exact ⟨div_nonneg_of_nonpos hnum hden.le, (div_lt_one_of_neg hden).mpr hdiff⟩
    · have hexp : Real.exp (-(lam - mu) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hden : 0 < lam - mu * Real.exp (-(lam - mu) * t) := by
        have hmul : mu * Real.exp (-(lam - mu) * t) ≤ mu := mul_le_of_le_one_right hmu hexp
        linarith
      have hnum : 0 ≤ lam * (1 - Real.exp (-(lam - mu) * t)) :=
        mul_nonneg hlam (by linarith)
      have hdiff : lam * (1 - Real.exp (-(lam - mu) * t)) <
          lam - mu * Real.exp (-(lam - mu) * t) := by
        have h1 : 0 < (lam - mu) * Real.exp (-(lam - mu) * t) :=
          mul_pos (sub_pos.mpr hgt) (Real.exp_pos _)
        linarith
      exact ⟨div_nonneg hnum hden.le, (div_lt_one hden).mpr hdiff⟩

lemma birthDeathProb_nonneg {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t)
    (k : ℕ) : 0 ≤ birthDeathProb lam mu t k := by
  rw [birthDeathProb_def]
  by_cases hlm : lam = mu
  · simp only [hlm, ↓reduceIte]
    have hden : 0 ≤ 1 + mu * t := by nlinarith
    split_ifs
    · exact div_nonneg (mul_nonneg hmu ht) hden
    · exact div_nonneg (pow_nonneg (mul_nonneg hmu ht) _) (pow_nonneg hden _)
  · simp only [hlm, ↓reduceIte]
    rcases lt_or_gt_of_ne hlm with hlt | hgt
    · have hexp : 1 ≤ Real.exp (-(lam - mu) * t) := Real.one_le_exp (by nlinarith)
      have hden : lam - mu * Real.exp (-(lam - mu) * t) < 0 := by
        have hmul : mu ≤ mu * Real.exp (-(lam - mu) * t) := le_mul_of_one_le_right hmu hexp
        linarith
      split_ifs with hk
      · exact div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hmu (by linarith)) hden.le
      · have hpow_sgn :
            0 ≤ (lam * (1 - Real.exp (-(lam - mu) * t))) ^ (k - 1) /
              (lam - mu * Real.exp (-(lam - mu) * t)) ^ (k + 1) := by
          have hk1 : k + 1 = (k - 1) + 2 := by omega
          have ha : lam * (1 - Real.exp (-(lam - mu) * t)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hlam (by linarith)
          rw [hk1, pow_add _ (k - 1) 2,
            show (lam * (1 - Real.exp (-(lam - mu) * t))) ^ (k - 1) /
                ((lam - mu * Real.exp (-(lam - mu) * t)) ^ (k - 1) *
                  (lam - mu * Real.exp (-(lam - mu) * t)) ^ 2) =
              ((lam * (1 - Real.exp (-(lam - mu) * t))) /
                (lam - mu * Real.exp (-(lam - mu) * t))) ^ (k - 1) *
                ((lam - mu * Real.exp (-(lam - mu) * t)) ^ 2)⁻¹ by
              rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv, ← mul_assoc]]
          exact mul_nonneg (pow_nonneg (div_nonneg_of_nonpos ha hden.le) _)
            (inv_nonneg.mpr (sq_nonneg _))
        rw [mul_div_assoc]
        exact mul_nonneg (by positivity) hpow_sgn
    · have hexp : Real.exp (-(lam - mu) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hden : 0 ≤ lam - mu * Real.exp (-(lam - mu) * t) := by
        have hmul : mu * Real.exp (-(lam - mu) * t) ≤ mu := mul_le_of_le_one_right hmu hexp
        linarith
      split_ifs
      · exact div_nonneg (mul_nonneg hmu (by linarith)) hden
      · exact div_nonneg (mul_nonneg (by positivity)
          (pow_nonneg (mul_nonneg hlam (by linarith)) _)) (pow_nonneg hden _)

lemma birthDeathProb_succ_eq_ratio {lam mu t : ℝ} (hmu : 0 ≤ mu) (ht : 0 ≤ t)
    (k : ℕ) :
    birthDeathProb lam mu t (k + 1) =
      birthDeathProb lam mu t 1 * birthDeathRatio lam mu t ^ k := by
  rw [birthDeathProb_def, birthDeathProb_def, birthDeathRatio_def]
  by_cases hlm : lam = mu
  · simp only [hlm, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_div]
    rw [show k + 1 + 1 = k + 2 by omega, div_pow, pow_add, pow_two]
    have hden : 1 + mu * t ≠ 0 := by nlinarith
    field_simp [hden]
  · simp only [hlm, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hden := bd_denom_ne_zero hlm ht hmu
    rw [show (1 + 1 : ℕ) = 2 by rfl, show k + 1 + 1 = k + 2 by omega, div_pow, pow_add]
    generalize Real.exp (-(lam - mu) * t) = E at hden ⊢
    have hden' : lam - E * mu ≠ 0 := by rwa [mul_comm]
    field_simp [hden, hden']

lemma hasSum_birthDeathProb {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    HasSum (birthDeathProb lam mu t) 1 := by
  obtain ⟨hr0, hr1⟩ := bd_ratio_bounds hlam hmu ht
  have hgeom : HasSum (fun k : ℕ ↦ birthDeathProb lam mu t 1 * birthDeathRatio lam mu t ^ k)
      (birthDeathProb lam mu t 1 / (1 - birthDeathRatio lam mu t)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hr0 hr1).mul_left (birthDeathProb lam mu t 1)
  have hgeom' : HasSum (fun k : ℕ ↦ birthDeathProb lam mu t (k + 1))
      (birthDeathProb lam mu t 1 / (1 - birthDeathRatio lam mu t)) :=
    hgeom.congr_fun fun k ↦ by rw [birthDeathProb_succ_eq_ratio hmu ht k]
  have hsum : HasSum (birthDeathProb lam mu t)
      (birthDeathProb lam mu t 0 +
        birthDeathProb lam mu t 1 / (1 - birthDeathRatio lam mu t)) :=
    (hasSum_nat_add_iff' 1).mp (by simpa [Finset.sum_range_one] using hgeom')
  suffices h1 : birthDeathProb lam mu t 0 +
      birthDeathProb lam mu t 1 / (1 - birthDeathRatio lam mu t) = 1 by
    rwa [h1] at hsum
  rw [birthDeathProb_def, birthDeathProb_def, birthDeathRatio_def]
  by_cases hlm : lam = mu
  · simp only [hlm, ↓reduceIte, one_ne_zero, Nat.sub_self, pow_zero, one_div]
    have hden : 1 + mu * t ≠ 0 := by nlinarith
    field_simp [hden]; ring
  · simp only [hlm, ↓reduceIte, one_ne_zero, Nat.sub_self, pow_zero, mul_one]
    have hden := bd_denom_ne_zero hlm ht hmu
    have hexp_ne : Real.exp (-(lam - mu) * t) ≠ 0 := Real.exp_ne_zero _
    set E := Real.exp (-(lam - mu) * t)
    have hden' : lam - E * mu ≠ 0 := by rwa [mul_comm]
    have h11 : (1 + 1 : ℕ) = 2 := by rfl
    rw [h11]
    have hid : 1 - lam * (1 - E) / (lam - mu * E) = (lam - mu) * E / (lam - mu * E) := by
      rw [one_sub_div hden]; ring
    have hne : 1 - lam * (1 - E) / (lam - mu * E) ≠ 0 := by
      rw [hid]
      exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hlm) hexp_ne) hden
    rw [hid]
    have h1 : (lam - mu) * E / (lam - mu * E) ≠ 0 := by rwa [← hid]
    field_simp [hden, hden', h1]
    ring

end BirthDeathMarginalHelpers

/-- The `PMF ℕ` induced by `(3.39)` for `lam ≥ 0`, `mu ≥ 0`, `t ≥ 0`. -/
def birthDeathPMF {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (birthDeathProb lam mu t k), by
    have hsum : HasSum (fun k ↦ (birthDeathProb lam mu t k).toNNReal) (1 : ℝ≥0) := by
      refine (NNReal.hasSum_coe).mp ?_
      simpa [NNReal.coe_one, Real.coe_toNNReal _ (birthDeathProb_nonneg hlam hmu ht _)] using
        hasSum_birthDeathProb hlam hmu ht
    simpa [ENNReal.ofReal] using ENNReal.hasSum_coe.mpr hsum⟩

/-- Pointwise evaluation of `birthDeathPMF` as a real number. -/
lemma birthDeathPMF_toReal {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t) (k : ℕ) :
    (birthDeathPMF hlam hmu ht k).toReal = birthDeathProb lam mu t k := by
  change (ENNReal.ofReal (birthDeathProb lam mu t k)).toReal = _
  exact ENNReal.toReal_ofReal (birthDeathProb_nonneg hlam hmu ht k)

/-- Discrete probability measure on `ℕ` induced by `birthDeathPMF` (`(3.39)`). -/
def birthDeathLaw {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t) : Measure ℕ :=
  (birthDeathPMF hlam hmu ht).toMeasure

/-- `birthDeathLaw` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_birthDeathLaw {lam mu t : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    IsProbabilityMeasure (birthDeathLaw hlam hmu ht) := by
  rw [birthDeathLaw]; infer_instance

/-- Real singleton measure of `{k}` under `birthDeathLaw`. -/
@[simp]
theorem birthDeathLaw_real_singleton {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t)
    (k : ℕ) : (birthDeathLaw hlam hmu ht).real {k} = birthDeathProb lam mu t k := by
  rw [birthDeathLaw, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
    birthDeathPMF_toReal]

/-- Initial condition at $t = 0$: $p_k(0) = \delta_{k, 1}$. -/
@[simp]
theorem birthDeathProb_zero (lam mu : ℝ) (k : ℕ) :
    birthDeathProb lam mu 0 k = if k = 1 then 1 else 0 := by
  rw [birthDeathProb_def]
  by_cases hlm : lam = mu
  · simp only [hlm, ↓reduceIte]; rcases k with _ | _ | k <;> simp
  · simp only [hlm, ↓reduceIte]
    rcases k with _ | _ | k
    · simp
    · simp only [one_ne_zero, ↓reduceIte, mul_zero, Real.exp_zero, sub_self,
        Nat.sub_self, pow_zero, mul_one, zero_add]
      rw [show (1 + 1 : ℕ) = 2 by rfl, one_mul, div_self (pow_ne_zero 2 (sub_ne_zero.mpr hlm))]
    · simp

/-- Forward differential equation `(3.39)` for a homogeneous 1D linear birth-death process on
`t ≥ 0` (at both `k = 0` and `k ≥ 1`). -/
theorem hasDerivWithinAt_birthDeathProb {lam mu : ℝ} (hmu : 0 ≤ mu)
    (hle : lam ≠ mu) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    HasDerivWithinAt (fun τ ↦ birthDeathProb lam mu τ k)
      ((if k = 0 then 0 else ((k - 1 : ℕ) : ℝ) * lam * birthDeathProb lam mu t (k - 1)) -
        (k : ℝ) * (lam + mu) * birthDeathProb lam mu t k +
        ((k + 1 : ℕ) : ℝ) * mu * birthDeathProb lam mu t (k + 1)) (Ici 0) t := by
  have hfn : ∀ {m : ℕ}, (fun τ ↦ birthDeathProb lam mu τ m) = fun τ ↦
      if m = 0 then mu * (1 - Real.exp (-(lam - mu) * τ)) / (lam - mu * Real.exp (-(lam - mu) * τ))
      else Real.exp (-(lam - mu) * τ) * (lam - mu) ^ 2 *
          (lam * (1 - Real.exp (-(lam - mu) * τ))) ^ (m - 1) /
        (lam - mu * Real.exp (-(lam - mu) * τ)) ^ (m + 1) := fun {m} ↦ by
    ext τ; rw [birthDeathProb_def]; exact ite_eq_right_iff.mpr fun h ↦ (hle h).elim
  have hden := bd_denom_ne_zero hle ht hmu
  have hexp_d : HasDerivAt (fun τ ↦ Real.exp (-(lam - mu) * τ))
      (-(lam - mu) * Real.exp (-(lam - mu) * t)) t :=
    ((Real.hasDerivAt_exp (-(lam - mu) * t)).comp t
      ((hasDerivAt_id t).const_mul (-(lam - mu)))).congr_deriv (by ring)
  have h1_d : HasDerivAt (fun τ ↦ 1 - Real.exp (-(lam - mu) * τ))
      ((lam - mu) * Real.exp (-(lam - mu) * t)) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub hexp_d).congr_deriv (by ring)
  have hden_d : HasDerivAt (fun τ ↦ lam - mu * Real.exp (-(lam - mu) * τ))
      (mu * (lam - mu) * Real.exp (-(lam - mu) * t)) t :=
    ((hasDerivAt_const t lam).sub (hexp_d.const_mul mu)).congr_deriv (by ring)
  rcases k with _ | k
  · rw [hfn]
    have hd := (h1_d.const_mul mu).div hden_d hden
    refine hd.hasDerivWithinAt.congr_deriv ?_
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add, Nat.cast_one, one_mul,
      birthDeathProb_def, hle, ↓reduceIte, one_ne_zero, Nat.sub_self, pow_zero, mul_one]
    rw [show (1 + 1 : ℕ) = 2 by rfl]
    set X := Real.exp (-(lam - mu) * t)
    have hden' : lam - mu * X ≠ 0 := hden
    have hden'' : lam - X * mu ≠ 0 := by rwa [mul_comm]
    field_simp [hden', hden'']
    ring
  · rw [hfn]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hnum_d : HasDerivAt
        (fun τ ↦ Real.exp (-(lam - mu) * τ) * (lam - mu) ^ 2 *
          (lam * (1 - Real.exp (-(lam - mu) * τ))) ^ k)
        ((-(lam - mu) * Real.exp (-(lam - mu) * t) * (lam - mu) ^ 2) *
            (lam * (1 - Real.exp (-(lam - mu) * t))) ^ k +
          (Real.exp (-(lam - mu) * t) * (lam - mu) ^ 2) *
            ((k : ℝ) * (lam * (1 - Real.exp (-(lam - mu) * t))) ^ (k - 1) *
              (lam * ((lam - mu) * Real.exp (-(lam - mu) * t))))) t :=
      ((hexp_d.mul_const ((lam - mu) ^ 2)).mul
        ((h1_d.const_mul lam).pow k))
    have hd := hnum_d.div (hden_d.pow (k + 2)) (pow_ne_zero _ hden)
    refine hd.hasDerivWithinAt.congr_deriv ?_
    rcases k with _ | k
    · simp only [pow_zero, Nat.cast_zero, zero_mul, mul_one, mul_zero, add_zero,
        Nat.cast_one, one_mul, zero_add, birthDeathProb_def, hle, ↓reduceIte,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.sub_self, Nat.add_sub_cancel,
        Pi.pow_apply]
      rw [show (0 + 2 : ℕ) = 2 by rfl, show (2 + 1 : ℕ) = 3 by rfl,
        show (2 - 1 : ℕ) = 1 by rfl, pow_one]
      push_cast
      set X := Real.exp (-(lam - mu) * t)
      have hden' : lam - mu * X ≠ 0 := hden
      have hden'' : lam - X * mu ≠ 0 := by rwa [mul_comm]
      field_simp [hden', hden'']
      ring
    · simp only [birthDeathProb_def, hle, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply]
      generalize Real.exp (-(lam - mu) * t) = E at hden ⊢
      set D := lam - mu * E
      set A := lam * (1 - E)
      have hdenD : D ≠ 0 := hden
      have hD_pow : D ^ (k + 1) ≠ 0 := pow_ne_zero _ hdenD
      simp only [show k + 1 + 1 = k + 2 by omega, show k + 2 + 1 = k + 3 by omega,
        show k + 3 - 1 = k + 2 by omega, show k + 3 + 1 = k + 4 by omega]
      push_cast
      have hA1 : A ^ (k + 1) = A ^ k * A := by ring
      have hA2 : A ^ (k + 2) = A ^ k * A ^ 2 := by ring
      have hD2 : D ^ (k + 2) = D ^ (k + 1) * D := by ring
      have hD3 : D ^ (k + 3) = D ^ (k + 1) * D ^ 2 := by ring
      have hD4 : D ^ (k + 4) = D ^ (k + 1) * D ^ 3 := by ring
      rw [hA2, hA1, hD4, hD3, hD2]
      have hD_sq : (D ^ (k + 1) * D ^ 2) ^ 2 = (D ^ (k + 1)) ^ 2 * D ^ 4 := by ring
      rw [hD_sq]
      have hid : -((lam - mu) * E * (lam - mu) ^ 2 * A * D) +
          E * (lam - mu) ^ 2 * (k + 1 : ℝ) * (lam * ((lam - mu) * E)) * D -
          E * (lam - mu) ^ 2 * A * (k + 3 : ℝ) * (mu * (lam - mu) * E) =
          (k + 1 : ℝ) * lam * (E * (lam - mu) ^ 2 * D ^ 2) -
          (k + 2 : ℝ) * (lam + mu) * (E * (lam - mu) ^ 2 * A * D) +
          (k + 3 : ℝ) * mu * (E * (lam - mu) ^ 2 * A ^ 2) := by
        simp only [D, A]; ring
      have hL :
          ((-(lam - mu) * E * (lam - mu) ^ 2 * (A ^ k * A) +
            E * (lam - mu) ^ 2 * ((k + 1 : ℝ) * A ^ k * (lam * ((lam - mu) * E)))) *
              (D ^ (k + 1) * D ^ 2) -
            E * (lam - mu) ^ 2 * (A ^ k * A) *
              ((k + 1 + 2 : ℝ) * (D ^ (k + 1) * D) * (mu * (lam - mu) * E))) /
            ((D ^ (k + 1)) ^ 2 * D ^ 4) =
          (A ^ k * D ^ (k + 1) * D *
            (-((lam - mu) * E * (lam - mu) ^ 2 * A * D) +
              E * (lam - mu) ^ 2 * (k + 1 : ℝ) * (lam * ((lam - mu) * E)) * D -
              E * (lam - mu) ^ 2 * A * (k + 3 : ℝ) * (mu * (lam - mu) * E))) /
            ((D ^ (k + 1)) ^ 2 * D ^ 4) := by
        congr 1; ring
      have hR :
          ((k + 1 : ℝ) * lam * (E * (lam - mu) ^ 2 * A ^ k / (D ^ (k + 1) * D)) -
            (k + 1 + 1 : ℝ) * (lam + mu) *
              (E * (lam - mu) ^ 2 * (A ^ k * A) / (D ^ (k + 1) * D ^ 2)) +
            (k + 1 + 1 + 1 : ℝ) * mu *
              (E * (lam - mu) ^ 2 * (A ^ k * A ^ 2) / (D ^ (k + 1) * D ^ 3))) =
          (A ^ k * D ^ (k + 1) * D *
            ((k + 1 : ℝ) * lam * (E * (lam - mu) ^ 2 * D ^ 2) -
              (k + 2 : ℝ) * (lam + mu) * (E * (lam - mu) ^ 2 * A * D) +
              (k + 3 : ℝ) * mu * (E * (lam - mu) ^ 2 * A ^ 2))) /
            ((D ^ (k + 1)) ^ 2 * D ^ 4) := by
        field_simp [hdenD, hD_pow]; ring
      rw [hL, hR, hid]

/-! ### 2. Difference of Two Independent Birth-Death Processes `(3.40)` -/

section DifferenceFormula

private lemma mul_ratio_lt_one {lam₁ mu₁ lam₂ mu₂ t : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hmu₁ : 0 ≤ mu₁) (hlam₂ : 0 ≤ lam₂) (hmu₂ : 0 ≤ mu₂) (ht : 0 ≤ t) :
    birthDeathRatio lam₁ mu₁ t * birthDeathRatio lam₂ mu₂ t < 1 := by
  obtain ⟨hr10, hr11⟩ := bd_ratio_bounds hlam₁ hmu₁ ht
  obtain ⟨hr20, hr21⟩ := bd_ratio_bounds hlam₂ hmu₂ ht
  nlinarith

private lemma prob_zero_ratio {lam mu t : ℝ} (hmu : 0 < mu) (hle : lam ≠ mu) (ht : 0 ≤ t) :
    (lam / mu) * birthDeathProb lam mu t 0 = birthDeathRatio lam mu t := by
  rw [birthDeathProb_def, birthDeathRatio_def]
  simp only [hle, ↓reduceIte]
  have hden := bd_denom_ne_zero hle ht hmu.le
  field_simp [hmu.ne', hden]

/-- Convolution formula for the positive values $k \ge 1$ of the difference $N_1(t) - N_2(t)$ of
two independent 1D linear birth-death processes (`(3.40)` in unconditional `birthDeathRatio`
form). -/
theorem prob_sub_eq_of_indep_birthDeath_pos_ratio
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N₁ N₂ : ℝ → Ω → ℕ} {lam₁ mu₁ lam₂ mu₂ t : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hmu₁ : 0 ≤ mu₁) (hlam₂ : 0 ≤ lam₂) (hmu₂ : 0 ≤ mu₂) (ht : 0 ≤ t)
    (hm1 : Measurable (N₁ t)) (hm2 : Measurable (N₂ t)) (hind : IndepFun (N₁ t) (N₂ t) P)
    (hL1 : HasLaw (N₁ t) (birthDeathLaw hlam₁ hmu₁ ht) P)
    (hL2 : HasLaw (N₂ t) (birthDeathLaw hlam₂ hmu₂ ht) P) {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | (N₁ t ω : ℤ) - (N₂ t ω : ℤ) = (k : ℤ)} =
      birthDeathProb lam₁ mu₁ t k *
        (birthDeathProb lam₂ mu₂ t 0 +
          birthDeathRatio lam₁ mu₁ t * birthDeathProb lam₂ mu₂ t 1 /
            (1 - birthDeathRatio lam₁ mu₁ t * birthDeathRatio lam₂ mu₂ t)) := by
  have hsum_bd : HasSum (fun n : ℕ ↦ P.real {ω | N₁ t ω = n + k ∧ N₂ t ω = n})
      (P.real {ω | (N₁ t ω : ℤ) - (N₂ t ω : ℤ) = (k : ℤ)}) := by
    let S : ℕ → Set Ω := fun n ↦ {ω | N₁ t ω = n + k ∧ N₂ t ω = n}
    have hmS : ∀ n, MeasurableSet (S n) := fun n ↦
      (hm1 (measurableSet_singleton _)).inter (hm2 (measurableSet_singleton _))
    have hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j) := fun i j hij ↦
      Set.disjoint_left.mpr fun ω hi hj ↦ hij (hi.2.symm.trans hj.2)
    have hunion : {ω | (N₁ t ω : ℤ) - (N₂ t ω : ℤ) = (k : ℤ)} = ⋃ n, S n := by
      ext ω; simp only [Set.mem_ofPred_eq, mem_iUnion, S]; constructor <;> intro h
      · exact ⟨N₂ t ω, by omega, rfl⟩
      · rcases h with ⟨n, hn1, hn2⟩; omega
    rw [hunion]
    have hmeas_sum : ∑' n : ℕ, P (S n) = P (⋃ n, S n) :=
      (measure_iUnion (μ := P) hdisj hmS).symm
    have hne_top : ∑' n : ℕ, P (S n) ≠ ∞ := by
      rw [hmeas_sum]; exact measure_ne_top P _
    have hreal := ENNReal.hasSum_toReal hne_top
    have htsum : ∑' n : ℕ, (P (S n)).toReal = (P (⋃ n, S n)).toReal := by
      rw [← ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top P _), hmeas_sum]
    rw [htsum] at hreal
    simpa [measureReal_def] using hreal
  have hterm : ∀ n : ℕ,
      birthDeathProb lam₁ mu₁ t (n + k) * birthDeathProb lam₂ mu₂ t n =
        P.real {ω | N₁ t ω = n + k ∧ N₂ t ω = n} := fun n ↦ by
    have hind_set : P (N₁ t ⁻¹' {n + k} ∩ N₂ t ⁻¹' {n}) =
        P (N₁ t ⁻¹' {n + k}) * P (N₂ t ⁻¹' {n}) :=
      hind.measure_inter_preimage_eq_mul {n + k} {n}
        (measurableSet_singleton (n + k)) (measurableSet_singleton n)
    have hind_real : P.real (N₁ t ⁻¹' {n + k} ∩ N₂ t ⁻¹' {n}) =
        P.real (N₁ t ⁻¹' {n + k}) * P.real (N₂ t ⁻¹' {n}) := by
      rw [measureReal_def, hind_set, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hp1 : P.real (N₁ t ⁻¹' {n + k}) = birthDeathProb lam₁ mu₁ t (n + k) := by
      rw [measureReal_def, ← Measure.map_apply hm1 (measurableSet_singleton _), hL1.map_eq,
        ← measureReal_def, birthDeathLaw_real_singleton]
    have hp2 : P.real (N₂ t ⁻¹' {n}) = birthDeathProb lam₂ mu₂ t n := by
      rw [measureReal_def, ← Measure.map_apply hm2 (measurableSet_singleton _), hL2.map_eq,
        ← measureReal_def, birthDeathLaw_real_singleton]
    change birthDeathProb lam₁ mu₁ t (n + k) * birthDeathProb lam₂ mu₂ t n =
      P.real (N₁ t ⁻¹' {n + k} ∩ N₂ t ⁻¹' {n})
    rw [hind_real, hp1, hp2]
  have hsum1 : HasSum (fun n : ℕ ↦ birthDeathProb lam₁ mu₁ t (n + k) * birthDeathProb lam₂ mu₂ t n)
      (P.real {ω | (N₁ t ω : ℤ) - (N₂ t ω : ℤ) = (k : ℤ)}) :=
    hsum_bd.congr_fun hterm
  have hsum_tail := (hasSum_nat_add_iff' 1).mpr hsum1
  have htail_eq : (fun h : ℕ ↦
        birthDeathProb lam₁ mu₁ t (h + 1 + k) * birthDeathProb lam₂ mu₂ t (h + 1)) =
      fun h : ℕ ↦ (birthDeathProb lam₁ mu₁ t k * birthDeathRatio lam₁ mu₁ t *
          birthDeathProb lam₂ mu₂ t 1) *
        (birthDeathRatio lam₁ mu₁ t * birthDeathRatio lam₂ mu₂ t) ^ h := by
    ext h
    have hpk : birthDeathProb lam₁ mu₁ t (h + 1 + k) =
        birthDeathProb lam₁ mu₁ t k * birthDeathRatio lam₁ mu₁ t ^ (h + 1) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [show h + 1 + (k' + 1) = (h + 1 + k') + 1 by omega,
        birthDeathProb_succ_eq_ratio hmu₁ ht (h + 1 + k'),
        birthDeathProb_succ_eq_ratio hmu₁ ht k', pow_add, mul_assoc]
      ring
    rw [hpk, birthDeathProb_succ_eq_ratio hmu₂ ht h, pow_succ', mul_pow]
    ring
  obtain ⟨hr10, _⟩ := bd_ratio_bounds hlam₁ hmu₁ ht
  obtain ⟨hr20, _⟩ := bd_ratio_bounds hlam₂ hmu₂ ht
  have hrprod_lt := mul_ratio_lt_one hlam₁ hmu₁ hlam₂ hmu₂ ht
  have hgeom : HasSum (fun h : ℕ ↦
        (birthDeathProb lam₁ mu₁ t k * birthDeathRatio lam₁ mu₁ t *
          birthDeathProb lam₂ mu₂ t 1) *
        (birthDeathRatio lam₁ mu₁ t * birthDeathRatio lam₂ mu₂ t) ^ h)
      (birthDeathProb lam₁ mu₁ t k * birthDeathRatio lam₁ mu₁ t *
          birthDeathProb lam₂ mu₂ t 1 /
        (1 - birthDeathRatio lam₁ mu₁ t * birthDeathRatio lam₂ mu₂ t)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one (mul_nonneg hr10 hr20) hrprod_lt).mul_left _
  have heq_sums :
      ∑' h : ℕ, birthDeathProb lam₁ mu₁ t (h + 1 + k) * birthDeathProb lam₂ mu₂ t (h + 1) =
      birthDeathProb lam₁ mu₁ t k * birthDeathRatio lam₁ mu₁ t * birthDeathProb lam₂ mu₂ t 1 /
        (1 - birthDeathRatio lam₁ mu₁ t * birthDeathRatio lam₂ mu₂ t) := by
    rw [htail_eq]; exact hgeom.tsum_eq
  have htot := hsum_tail.tsum_eq
  simp only [Finset.sum_range_one, zero_add] at htot
  rw [heq_sums] at htot
  linarith [show birthDeathProb lam₁ mu₁ t k *
      (birthDeathProb lam₂ mu₂ t 0 +
        birthDeathRatio lam₁ mu₁ t * birthDeathProb lam₂ mu₂ t 1 /
          (1 - birthDeathRatio lam₁ mu₁ t * birthDeathRatio lam₂ mu₂ t)) =
      birthDeathProb lam₁ mu₁ t k * birthDeathProb lam₂ mu₂ t 0 +
        birthDeathProb lam₁ mu₁ t k * birthDeathRatio lam₁ mu₁ t * birthDeathProb lam₂ mu₂ t 1 /
          (1 - birthDeathRatio lam₁ mu₁ t * birthDeathRatio lam₂ mu₂ t) by ring]

/-- **Equation `(3.40)`** for $k \ge 1$: when $\mu_1, \mu_2 > 0$ and $\lambda_i \ne \mu_i$, the
difference probability of two independent 1D linear birth-death processes satisfies the exact
formula in terms of $\frac{\lambda_i}{\mu_i} P\{N_i(t) = 0\}$. -/
theorem prob_sub_eq_of_indep_birthDeath_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N₁ N₂ : ℝ → Ω → ℕ} {lam₁ mu₁ lam₂ mu₂ t : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hmu₁ : 0 < mu₁) (hlam₂ : 0 ≤ lam₂) (hmu₂ : 0 < mu₂)
    (hle₁ : lam₁ ≠ mu₁) (hle₂ : lam₂ ≠ mu₂) (ht : 0 ≤ t)
    (hm1 : Measurable (N₁ t)) (hm2 : Measurable (N₂ t)) (hind : IndepFun (N₁ t) (N₂ t) P)
    (hL1 : HasLaw (N₁ t) (birthDeathLaw hlam₁ hmu₁.le ht) P)
    (hL2 : HasLaw (N₂ t) (birthDeathLaw hlam₂ hmu₂.le ht) P) {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | (N₁ t ω : ℤ) - (N₂ t ω : ℤ) = (k : ℤ)} =
      birthDeathProb lam₁ mu₁ t k *
        (birthDeathProb lam₂ mu₂ t 0 +
          (lam₁ / mu₁) * birthDeathProb lam₁ mu₁ t 0 * birthDeathProb lam₂ mu₂ t 1 /
            (1 - ((lam₁ / mu₁) * birthDeathProb lam₁ mu₁ t 0) *
              ((lam₂ / mu₂) * birthDeathProb lam₂ mu₂ t 0))) := by
  have hr := prob_sub_eq_of_indep_birthDeath_pos_ratio hlam₁ hmu₁.le hlam₂ hmu₂.le ht
    hm1 hm2 hind hL1 hL2 hk
  rwa [prob_zero_ratio hmu₁ hle₁ ht, prob_zero_ratio hmu₂ hle₂ ht]

/-- **Symmetric negative-$k$ formula (`k < 0`, lines 793–794)**: exchanging indices
$1 \leftrightarrow 2$ yields $P\{N_1(t) - N_2(t) = -k\}$ for $k \ge 1$. -/
theorem prob_sub_eq_of_indep_birthDeath_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N₁ N₂ : ℝ → Ω → ℕ} {lam₁ mu₁ lam₂ mu₂ t : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hmu₁ : 0 < mu₁) (hlam₂ : 0 ≤ lam₂) (hmu₂ : 0 < mu₂)
    (hle₁ : lam₁ ≠ mu₁) (hle₂ : lam₂ ≠ mu₂) (ht : 0 ≤ t)
    (hm1 : Measurable (N₁ t)) (hm2 : Measurable (N₂ t)) (hind : IndepFun (N₁ t) (N₂ t) P)
    (hL1 : HasLaw (N₁ t) (birthDeathLaw hlam₁ hmu₁.le ht) P)
    (hL2 : HasLaw (N₂ t) (birthDeathLaw hlam₂ hmu₂.le ht) P) {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | (N₁ t ω : ℤ) - (N₂ t ω : ℤ) = -(k : ℤ)} =
      birthDeathProb lam₂ mu₂ t k *
        (birthDeathProb lam₁ mu₁ t 0 +
          (lam₂ / mu₂) * birthDeathProb lam₂ mu₂ t 0 * birthDeathProb lam₁ mu₁ t 1 /
            (1 - ((lam₂ / mu₂) * birthDeathProb lam₂ mu₂ t 0) *
              ((lam₁ / mu₁) * birthDeathProb lam₁ mu₁ t 0))) := by
  have hset : {ω | (N₁ t ω : ℤ) - (N₂ t ω : ℤ) = -(k : ℤ)} =
      {ω | (N₂ t ω : ℤ) - (N₁ t ω : ℤ) = (k : ℤ)} := by
    ext ω; simp only [Set.mem_ofPred_eq]; omega
  rw [hset]
  exact prob_sub_eq_of_indep_birthDeath_pos hlam₂ hmu₂ hlam₁ hmu₁ hle₂ hle₁ ht
    hm2 hm1 hind.symm hL2 hL1 hk

/-- **Zero-difference formula (line 795)** in unconditional ratio form:
$P\{N_1(t) - N_2(t) = 0\} = p^{(1)}_0(t) p^{(2)}_0(t) +
\frac{p^{(1)}_1(t) p^{(2)}_1(t)}{1 - q_1(t) q_2(t)}$. -/
theorem prob_sub_eq_of_indep_birthDeath_zero_ratio
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N₁ N₂ : ℝ → Ω → ℕ} {lam₁ mu₁ lam₂ mu₂ t : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hmu₁ : 0 ≤ mu₁) (hlam₂ : 0 ≤ lam₂) (hmu₂ : 0 ≤ mu₂) (ht : 0 ≤ t)
    (hm1 : Measurable (N₁ t)) (hm2 : Measurable (N₂ t)) (hind : IndepFun (N₁ t) (N₂ t) P)
    (hL1 : HasLaw (N₁ t) (birthDeathLaw hlam₁ hmu₁ ht) P)
    (hL2 : HasLaw (N₂ t) (birthDeathLaw hlam₂ hmu₂ ht) P) :
    P.real {ω | (N₁ t ω : ℤ) - (N₂ t ω : ℤ) = 0} =
      birthDeathProb lam₁ mu₁ t 0 * birthDeathProb lam₂ mu₂ t 0 +
        birthDeathProb lam₁ mu₁ t 1 * birthDeathProb lam₂ mu₂ t 1 /
          (1 - birthDeathRatio lam₁ mu₁ t * birthDeathRatio lam₂ mu₂ t) := by
  have hsum_bd : HasSum (fun n : ℕ ↦ P.real {ω | N₁ t ω = n ∧ N₂ t ω = n})
      (P.real {ω | (N₁ t ω : ℤ) - (N₂ t ω : ℤ) = 0}) := by
    let S : ℕ → Set Ω := fun n ↦ {ω | N₁ t ω = n ∧ N₂ t ω = n}
    have hmS : ∀ n, MeasurableSet (S n) := fun n ↦
      (hm1 (measurableSet_singleton _)).inter (hm2 (measurableSet_singleton _))
    have hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j) := fun i j hij ↦
      Set.disjoint_left.mpr fun ω hi hj ↦ hij (hi.2.symm.trans hj.2)
    have hunion : {ω | (N₁ t ω : ℤ) - (N₂ t ω : ℤ) = 0} = ⋃ n, S n := by
      ext ω; simp only [Set.mem_ofPred_eq, mem_iUnion, S]; constructor <;> intro h
      · exact ⟨N₂ t ω, by omega, rfl⟩
      · rcases h with ⟨n, hn1, hn2⟩; omega
    rw [hunion]
    have hmeas_sum : ∑' n : ℕ, P (S n) = P (⋃ n, S n) :=
      (measure_iUnion (μ := P) hdisj hmS).symm
    have hne_top : ∑' n : ℕ, P (S n) ≠ ∞ := by
      rw [hmeas_sum]; exact measure_ne_top P _
    have hreal := ENNReal.hasSum_toReal hne_top
    have htsum : ∑' n : ℕ, (P (S n)).toReal = (P (⋃ n, S n)).toReal := by
      rw [← ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top P _), hmeas_sum]
    rw [htsum] at hreal
    simpa [measureReal_def] using hreal
  have hterm : ∀ n : ℕ,
      birthDeathProb lam₁ mu₁ t n * birthDeathProb lam₂ mu₂ t n =
        P.real {ω | N₁ t ω = n ∧ N₂ t ω = n} := fun n ↦ by
    have hind_set : P (N₁ t ⁻¹' {n} ∩ N₂ t ⁻¹' {n}) =
        P (N₁ t ⁻¹' {n}) * P (N₂ t ⁻¹' {n}) :=
      hind.measure_inter_preimage_eq_mul {n} {n}
        (measurableSet_singleton n) (measurableSet_singleton n)
    have hind_real : P.real (N₁ t ⁻¹' {n} ∩ N₂ t ⁻¹' {n}) =
        P.real (N₁ t ⁻¹' {n}) * P.real (N₂ t ⁻¹' {n}) := by
      rw [measureReal_def, hind_set, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hp1 : P.real (N₁ t ⁻¹' {n}) = birthDeathProb lam₁ mu₁ t n := by
      rw [measureReal_def, ← Measure.map_apply hm1 (measurableSet_singleton _), hL1.map_eq,
        ← measureReal_def, birthDeathLaw_real_singleton]
    have hp2 : P.real (N₂ t ⁻¹' {n}) = birthDeathProb lam₂ mu₂ t n := by
      rw [measureReal_def, ← Measure.map_apply hm2 (measurableSet_singleton _), hL2.map_eq,
        ← measureReal_def, birthDeathLaw_real_singleton]
    change birthDeathProb lam₁ mu₁ t n * birthDeathProb lam₂ mu₂ t n =
      P.real (N₁ t ⁻¹' {n} ∩ N₂ t ⁻¹' {n})
    rw [hind_real, hp1, hp2]
  have hsum1 : HasSum (fun n : ℕ ↦ birthDeathProb lam₁ mu₁ t n * birthDeathProb lam₂ mu₂ t n)
      (P.real {ω | (N₁ t ω : ℤ) - (N₂ t ω : ℤ) = 0}) :=
    hsum_bd.congr_fun hterm
  have hsum_tail := (hasSum_nat_add_iff' 1).mpr hsum1
  have htail_eq : (fun h : ℕ ↦
        birthDeathProb lam₁ mu₁ t (h + 1) * birthDeathProb lam₂ mu₂ t (h + 1)) =
      fun h : ℕ ↦ (birthDeathProb lam₁ mu₁ t 1 * birthDeathProb lam₂ mu₂ t 1) *
        (birthDeathRatio lam₁ mu₁ t * birthDeathRatio lam₂ mu₂ t) ^ h := by
    ext h
    rw [birthDeathProb_succ_eq_ratio hmu₁ ht h,
      birthDeathProb_succ_eq_ratio hmu₂ ht h, mul_pow]
    ring
  obtain ⟨hr10, _⟩ := bd_ratio_bounds hlam₁ hmu₁ ht
  obtain ⟨hr20, _⟩ := bd_ratio_bounds hlam₂ hmu₂ ht
  have hrprod_lt := mul_ratio_lt_one hlam₁ hmu₁ hlam₂ hmu₂ ht
  have hgeom : HasSum (fun h : ℕ ↦
        (birthDeathProb lam₁ mu₁ t 1 * birthDeathProb lam₂ mu₂ t 1) *
          (birthDeathRatio lam₁ mu₁ t * birthDeathRatio lam₂ mu₂ t) ^ h)
      (birthDeathProb lam₁ mu₁ t 1 * birthDeathProb lam₂ mu₂ t 1 /
        (1 - birthDeathRatio lam₁ mu₁ t * birthDeathRatio lam₂ mu₂ t)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one (mul_nonneg hr10 hr20) hrprod_lt).mul_left _
  have heq_sums : ∑' h : ℕ, birthDeathProb lam₁ mu₁ t (h + 1) * birthDeathProb lam₂ mu₂ t (h + 1) =
      birthDeathProb lam₁ mu₁ t 1 * birthDeathProb lam₂ mu₂ t 1 /
        (1 - birthDeathRatio lam₁ mu₁ t * birthDeathRatio lam₂ mu₂ t) := by
    rw [htail_eq]; exact hgeom.tsum_eq
  have htot := hsum_tail.tsum_eq
  simp only [Finset.sum_range_one] at htot
  linarith

/-- **Zero-difference formula (line 795)** when $\mu_1, \mu_2 > 0$ and $\lambda_i \ne \mu_i$. -/
theorem prob_sub_eq_of_indep_birthDeath_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N₁ N₂ : ℝ → Ω → ℕ} {lam₁ mu₁ lam₂ mu₂ t : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hmu₁ : 0 < mu₁) (hlam₂ : 0 ≤ lam₂) (hmu₂ : 0 < mu₂)
    (hle₁ : lam₁ ≠ mu₁) (hle₂ : lam₂ ≠ mu₂) (ht : 0 ≤ t)
    (hm1 : Measurable (N₁ t)) (hm2 : Measurable (N₂ t)) (hind : IndepFun (N₁ t) (N₂ t) P)
    (hL1 : HasLaw (N₁ t) (birthDeathLaw hlam₁ hmu₁.le ht) P)
    (hL2 : HasLaw (N₂ t) (birthDeathLaw hlam₂ hmu₂.le ht) P) :
    P.real {ω | (N₁ t ω : ℤ) - (N₂ t ω : ℤ) = 0} =
      birthDeathProb lam₁ mu₁ t 0 * birthDeathProb lam₂ mu₂ t 0 +
        birthDeathProb lam₁ mu₁ t 1 * birthDeathProb lam₂ mu₂ t 1 /
          (1 - ((lam₁ / mu₁) * birthDeathProb lam₁ mu₁ t 0) *
            ((lam₂ / mu₂) * birthDeathProb lam₂ mu₂ t 0)) := by
  have hz := prob_sub_eq_of_indep_birthDeath_zero_ratio hlam₁ hmu₁.le hlam₂ hmu₂.le ht
    hm1 hm2 hind hL1 hL2
  rwa [prob_zero_ratio hmu₁ hle₁ ht, prob_zero_ratio hmu₂ hle₂ ht]

/-- **Symmetric reduction (lines 798–800)**: when $\lambda_1 = \lambda_2 = \lambda \ge 0$,
$\mu_1 = \mu_2 = \mu > 0$, and $\lambda \ne \mu$, for every $k \in \mathbb{Z} \setminus \{0\}$
and $t \ge 0$,
$P\{N_1(t) - N_2(t) = k\} = p_{|k|}(t) \frac{(\lambda + \mu) p_0(t)}{\mu + \lambda p_0(t)}$. -/
theorem prob_sub_eq_of_indep_birthDeath_symm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N₁ N₂ : ℝ → Ω → ℕ} {lam mu t : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hle : lam ≠ mu) (ht : 0 ≤ t)
    (hm1 : Measurable (N₁ t)) (hm2 : Measurable (N₂ t)) (hind : IndepFun (N₁ t) (N₂ t) P)
    (hL1 : HasLaw (N₁ t) (birthDeathLaw hlam hmu.le ht) P)
    (hL2 : HasLaw (N₂ t) (birthDeathLaw hlam hmu.le ht) P) {k : ℤ} (hk : k ≠ 0) :
    P.real {ω | (N₁ t ω : ℤ) - (N₂ t ω : ℤ) = k} =
      birthDeathProb lam mu t k.natAbs *
        ((lam + mu) * birthDeathProb lam mu t 0 / (mu + lam * birthDeathProb lam mu t 0)) := by
  have hk_abs : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
  have hp0_nn : 0 ≤ birthDeathProb lam mu t 0 := birthDeathProb_nonneg hlam hmu.le ht 0
  have hden_pos : 0 < mu + lam * birthDeathProb lam mu t 0 := by nlinarith
  obtain ⟨hr0, hr1⟩ := bd_ratio_bounds hlam hmu.le ht
  have hr_eq : (lam / mu) * birthDeathProb lam mu t 0 = birthDeathRatio lam mu t :=
    prob_zero_ratio hmu hle ht
  have halg : birthDeathProb lam mu t 0 +
      (lam / mu) * birthDeathProb lam mu t 0 * birthDeathProb lam mu t 1 /
        (1 - ((lam / mu) * birthDeathProb lam mu t 0) *
          ((lam / mu) * birthDeathProb lam mu t 0)) =
      (lam + mu) * birthDeathProb lam mu t 0 / (mu + lam * birthDeathProb lam mu t 0) := by
    have hden := bd_denom_ne_zero hle ht hmu.le
    have hq_sub : 1 - birthDeathRatio lam mu t * birthDeathRatio lam mu t ≠ 0 := by nlinarith
    have hp0_eq : birthDeathProb lam mu t 0 =
        mu * (1 - Real.exp (-(lam - mu) * t)) /
          (lam - mu * Real.exp (-(lam - mu) * t)) := by
      rw [birthDeathProb_def]; simp only [hle, ↓reduceIte]
    have hp1_eq : birthDeathProb lam mu t 1 =
        Real.exp (-(lam - mu) * t) * (lam - mu) ^ 2 /
          (lam - mu * Real.exp (-(lam - mu) * t)) ^ 2 := by
      rw [birthDeathProb_def]; simp only [hle, ↓reduceIte, one_ne_zero, Nat.sub_self, pow_zero,
        mul_one]
    have hq_eq : birthDeathRatio lam mu t =
        lam * (1 - Real.exp (-(lam - mu) * t)) /
          (lam - mu * Real.exp (-(lam - mu) * t)) := by
      rw [birthDeathRatio_def]; simp only [hle, ↓reduceIte]
    rw [hr_eq]
    set p0 := birthDeathProb lam mu t 0
    set p1 := birthDeathProb lam mu t 1
    set q := birthDeathRatio lam mu t
    have hid : p0 * (1 - q ^ 2) + q * p1 =
        (lam + mu) * p0 / (mu + lam * p0) * (1 - q ^ 2) := by
      have hid1 : (p0 * (1 - q ^ 2) + q * p1) * (mu + lam * p0) =
          (lam + mu) * p0 * (1 - q ^ 2) := by
        simp only [p0, p1, q, hp0_eq, hp1_eq, hq_eq]
        set X := Real.exp (-(lam - mu) * t)
        have hden' : lam - mu * X ≠ 0 := hden
        have hden'' : lam - X * mu ≠ 0 := by rwa [mul_comm]
        field_simp [hden', hden'']
        ring
      have hdm : mu + lam * p0 ≠ 0 := hden_pos.ne'
      have hdm' : mu + p0 * lam ≠ 0 := by rwa [mul_comm]
      field_simp [hdm, hdm']
      linarith [hid1]
    have h1q : 1 - q * q ≠ 0 := hq_sub
    have h1q2 : 1 - q ^ 2 ≠ 0 := by simpa [sq] using h1q
    refine mul_right_cancel₀ h1q2 ?_
    calc
      (p0 + q * p1 / (1 - q * q)) * (1 - q ^ 2) = p0 * (1 - q ^ 2) + q * p1 := by
        have hsq : 1 - q ^ 2 = 1 - q * q := by ring
        rw [hsq]
        field_simp [h1q]
      _ = (lam + mu) * p0 / (mu + lam * p0) * (1 - q ^ 2) := hid
  rcases Int.lt_or_gt_of_ne hk with hk_neg | hk_pos
  · have hk_eq : k = -((k.natAbs : ℤ)) := by omega
    rw [hk_eq, Int.natAbs_neg, Int.natAbs_natCast]
    exact (prob_sub_eq_of_indep_birthDeath_neg hlam hmu hlam hmu hle hle ht hm1 hm2 hind hL1 hL2
      hk_abs).trans (by rw [halg])
  · have hk_eq : k = (k.natAbs : ℤ) := by omega
    rw [hk_eq, Int.natAbs_natCast]
    exact (prob_sub_eq_of_indep_birthDeath_pos hlam hmu hlam hmu hle hle ht hm1 hm2 hind hL1 hL2
      hk_abs).trans (by rw [halg])

/-! ### 3. Concrete Joint Witness Realizing Independent Birth-Death Marginals -/

private lemma birthDeathLaw_zero_eq_dirac {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    birthDeathLaw hlam hmu le_rfl = Measure.dirac 1 := by
  let hpure : PMF ℕ := ⟨fun k ↦ if k = 1 then 1 else 0, by
    simpa [tsum_ite_eq] using hasSum_ite_eq (1 : ℕ) (1 : ℝ≥0∞)⟩
  have hpmf : birthDeathPMF hlam hmu le_rfl = hpure := by
    ext k
    have h1 : (birthDeathPMF hlam hmu le_rfl k).toReal = (hpure k).toReal := by
      rw [birthDeathPMF_toReal, birthDeathProb_zero]
      change (if k = 1 then (1 : ℝ) else 0) = (if k = 1 then (1 : ℝ≥0∞) else 0).toReal
      split_ifs with h <;> simp
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp h1
  rw [birthDeathLaw, hpmf]
  ext A hA
  rw [PMF.toMeasure_apply hpure hA, Measure.dirac_apply' _ hA]
  have heq : A.indicator hpure = fun a ↦ if a = 1 then A.indicator (1 : ℕ → ℝ≥0∞) 1 else 0 := by
    ext a
    have hval : hpure a = if a = 1 then 1 else 0 := rfl
    by_cases ha : a = 1
    · subst ha; simp [Set.indicator, hval]
    · simp [Set.indicator, hval, ha]
  rw [heq, tsum_ite_eq]

/-- Concrete product-space witness realizing two independent homogeneous 1D linear birth-death
processes `(N₁, N₂)` (with marginals `birthDeathLaw` at every `t ≥ 0` and independent `N₁ t`,
`N₂ t`) as an `IsBirthDeathMigrationProcess` starting at `(1, 1)` with vanishing migration rates
`eta₁ = eta₂ = 0`. -/
theorem exists_indep_birthDeath_bdmProcess
    {lam₁ mu₁ lam₂ mu₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hmu₁ : 0 ≤ mu₁) (hlam₂ : 0 ≤ lam₂) (hmu₂ : 0 ≤ mu₂)
    (hle₁ : lam₁ ≠ mu₁) (hle₂ : lam₂ ≠ mu₂) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℕ),
      IsBirthDeathMigrationProcess P N₁ N₂ 1 1
        (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      (∀ ⦃t : ℝ⦄ (ht : 0 ≤ t),
        HasLaw (N₁ t) (birthDeathLaw hlam₁ hmu₁ ht) P ∧
        HasLaw (N₂ t) (birthDeathLaw hlam₂ hmu₂ ht) P ∧
        IndepFun (N₁ t) (N₂ t) P) := by
  let S : ℝ → Measure (ℕ × ℕ) := fun t ↦
    if ht : 0 ≤ t then (birthDeathLaw hlam₁ hmu₁ ht).prod (birthDeathLaw hlam₂ hmu₂ ht)
    else Measure.dirac (1, 1)
  have hprobS : ∀ t : ℝ, IsProbabilityMeasure (S t) := fun t ↦ by
    dsimp [S]; split_ifs <;> infer_instance
  let P : Measure (ℝ → ℕ × ℕ) := Measure.infinitePi S
  have hprobP : IsProbabilityMeasure P := inferInstance
  let N₁ : ℝ → (ℝ → ℕ × ℕ) → ℕ := fun t ω ↦ (ω t).1
  let N₂ : ℝ → (ℝ → ℕ × ℕ) → ℕ := fun t ω ↦ (ω t).2
  have hm₁ : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N₁ t) := fun t _ ↦
    measurable_fst.comp (measurable_pi_apply t)
  have hm₂ : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N₂ t) := fun t _ ↦
    measurable_snd.comp (measurable_pi_apply t)
  have heval : ∀ t : ℝ, MeasurePreserving (fun ω : ℝ → ℕ × ℕ ↦ ω t) P (S t) := fun t ↦
    measurePreserving_eval_infinitePi S t
  have hS0 : S 0 = Measure.dirac (1, 1) := by
    dsimp [S]; simp only [le_rfl, ↓reduceDIte, birthDeathLaw_zero_eq_dirac hlam₁ hmu₁,
      birthDeathLaw_zero_eq_dirac hlam₂ hmu₂, Measure.dirac_prod_dirac]
  have hzero : ∀ᵐ ω ∂P, N₁ 0 ω = 1 ∧ N₂ 0 ω = 1 := by
    have hm0 : MeasurableSet {ω : ℝ → ℕ × ℕ | N₁ 0 ω = 1 ∧ N₂ 0 ω = 1} :=
      (measurableSet_eq_fun (hm₁ le_rfl) measurable_const).inter
        (measurableSet_eq_fun (hm₂ le_rfl) measurable_const)
    have hp0 : P {ω | N₁ 0 ω = 1 ∧ N₂ 0 ω = 1} = 1 := by
      have hpre : ({ω : ℝ → ℕ × ℕ | N₁ 0 ω = 1 ∧ N₂ 0 ω = 1} : Set (ℝ → ℕ × ℕ)) =
          (fun ω : ℝ → ℕ × ℕ ↦ ω 0) ⁻¹' {(1, 1)} := by
        ext ω; simp [N₁, N₂, Prod.ext_iff]
      rw [hpre, (heval 0).measure_preimage (MeasurableSet.singleton _).nullMeasurableSet, hS0,
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl, Pi.one_apply]
    have hcomp : {ω : ℝ → ℕ × ℕ | ¬(N₁ 0 ω = 1 ∧ N₂ 0 ω = 1)} =
        ({ω : ℝ → ℕ × ℕ | N₁ 0 ω = 1 ∧ N₂ 0 ω = 1})ᶜ := rfl
    exact ae_iff.mpr (by rw [hcomp, measure_compl hm0 (measure_ne_top P _), hp0, measure_univ,
      tsub_self])
  have hmarginals : ∀ ⦃t : ℝ⦄ (ht : 0 ≤ t),
      HasLaw (N₁ t) (birthDeathLaw hlam₁ hmu₁ ht) P ∧
      HasLaw (N₂ t) (birthDeathLaw hlam₂ hmu₂ ht) P ∧
      IndepFun (N₁ t) (N₂ t) P := fun t ht ↦ by
    have hmap : P.map (fun ω ↦ (N₁ t ω, N₂ t ω)) =
        (birthDeathLaw hlam₁ hmu₁ ht).prod (birthDeathLaw hlam₂ hmu₂ ht) := by
      have h0 : P.map (fun ω ↦ ω t) = S t := (heval t).map_eq
      simpa [N₁, N₂, S, ht] using h0
    have hl1 : HasLaw (N₁ t) (birthDeathLaw hlam₁ hmu₁ ht) P := by
      refine ⟨(hm₁ ht).aemeasurable, ?_⟩
      have hfst : (P.map (fun ω ↦ (N₁ t ω, N₂ t ω))).map Prod.fst = P.map (N₁ t) := by
        rw [Measure.map_map measurable_fst ((hm₁ ht).prodMk (hm₂ ht))]; rfl
      rw [← hfst, hmap]; exact Measure.fst_prod
    have hl2 : HasLaw (N₂ t) (birthDeathLaw hlam₂ hmu₂ ht) P := by
      refine ⟨(hm₂ ht).aemeasurable, ?_⟩
      have hsnd : (P.map (fun ω ↦ (N₁ t ω, N₂ t ω))).map Prod.snd = P.map (N₂ t) := by
        rw [Measure.map_map measurable_snd ((hm₁ ht).prodMk (hm₂ ht))]; rfl
      rw [← hsnd, hmap]; exact Measure.snd_prod
    have hind : IndepFun (N₁ t) (N₂ t) P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map (hm₁ ht).aemeasurable (hm₂ ht).aemeasurable,
        hmap, hl1.map_eq, hl2.map_eq]
    exact ⟨hl1, hl2, hind⟩
  have hprob_eq : ∀ (h k : ℕ) ⦃τ : ℝ⦄ (hτ : 0 ≤ τ),
      P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k} =
        birthDeathProb lam₁ mu₁ τ h * birthDeathProb lam₂ mu₂ τ k := fun h k τ hτ ↦ by
    obtain ⟨hl1, hl2, hind⟩ := hmarginals hτ
    have hind_set : P (N₁ τ ⁻¹' {h} ∩ N₂ τ ⁻¹' {k}) =
        P (N₁ τ ⁻¹' {h}) * P (N₂ τ ⁻¹' {k}) :=
      hind.measure_inter_preimage_eq_mul {h} {k}
        (measurableSet_singleton h) (measurableSet_singleton k)
    have hind_real : P.real (N₁ τ ⁻¹' {h} ∩ N₂ τ ⁻¹' {k}) =
        P.real (N₁ τ ⁻¹' {h}) * P.real (N₂ τ ⁻¹' {k}) := by
      rw [measureReal_def, hind_set, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hp1 : P.real (N₁ τ ⁻¹' {h}) = birthDeathProb lam₁ mu₁ τ h := by
      rw [measureReal_def, ← Measure.map_apply (hm₁ hτ) (measurableSet_singleton _), hl1.map_eq,
        ← measureReal_def, birthDeathLaw_real_singleton]
    have hp2 : P.real (N₂ τ ⁻¹' {k}) = birthDeathProb lam₂ mu₂ τ k := by
      rw [measureReal_def, ← Measure.map_apply (hm₂ hτ) (measurableSet_singleton _), hl2.map_eq,
        ← measureReal_def, birthDeathLaw_real_singleton]
    change P.real (N₁ τ ⁻¹' {h} ∩ N₂ τ ⁻¹' {k}) =
      birthDeathProb lam₁ mu₁ τ h * birthDeathProb lam₂ mu₂ τ k
    rw [hind_real, hp1, hp2]
  have hode : ∀ (h k : ℕ) ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt (fun τ ↦ P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k})
        (bdmStateRHS (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
          (fun _ ↦ 0) (fun _ ↦ 0) (fun τ h' k' ↦ P.real {ω | N₁ τ ω = h' ∧ N₂ τ ω = k'})
          t h k) (Ici 0) t := fun h k t ht ↦ by
    have hd1 := hasDerivWithinAt_birthDeathProb hmu₁ hle₁ ht h
    have hd2 := hasDerivWithinAt_birthDeathProb hmu₂ hle₂ ht k
    have heq_on : Set.EqOn (fun τ ↦ P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k})
        (fun τ ↦ birthDeathProb lam₁ mu₁ τ h * birthDeathProb lam₂ mu₂ τ k) (Ici 0) :=
      fun τ hτ ↦ hprob_eq h k hτ
    refine ((hd1.mul hd2).congr_of_eventuallyEq_of_mem
      heq_on.eventuallyEq_nhdsWithin ht).congr_deriv ?_
    rw [bdmStateRHS_def, hprob_eq h k ht, hprob_eq (h - 1) k ht, hprob_eq h (k - 1) ht,
      hprob_eq (h + 1) k ht, hprob_eq h (k + 1) ht, hprob_eq (h + 1) (k - 1) ht,
      hprob_eq (h - 1) (k + 1) ht]
    rcases h with _ | h <;> rcases k with _ | k <;>
    · simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.cast_zero,
        zero_mul, mul_zero, zero_add, add_zero, sub_zero, Nat.add_sub_cancel, Nat.cast_add,
        Nat.cast_one]
      ring
  exact ⟨ℝ → ℕ × ℕ, inferInstance, P, N₁, N₂,
    (isBirthDeathMigrationProcess_iff P N₁ N₂ 1 1 (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ 0) (fun _ ↦ 0)).mpr
      ⟨hprobP, fun t ht ↦ ⟨hm₁ ht, hm₂ ht⟩, hzero, hode⟩,
    hmarginals⟩

end DifferenceFormula

end Papers.arxiv_2510_12531
