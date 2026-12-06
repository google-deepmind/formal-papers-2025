module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "A Fresh Look at Bivariate
   Binomial Distributions", arXiv:2512.04132, https://arxiv.org/abs/2512.04132, DOI:
   https://doi.org/10.46298/entics.17042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2512_04132.Defs
public import Papers.arxiv_2512_04132.BivBinomialDefs
public import Papers.arxiv_2512_04132.BivariateBinomial
public import Papers.arxiv_2512_04132.Moments

import Mathlib.Data.Fintype.BigOperators
import Mathlib.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Expectation Maximisation for Bivariate Binomial Mixtures

Formalization of Section 6 (`\label{EMSec}`, Equation (19) `\label{MixtureEqn}`, and Figure 3
`\label{ProgramFig}`) of Bart Jacobs, *A Fresh Look at Bivariate Binomial Distributions*
(`arXiv:2512.04132`), under standard Lean axioms.

## Main declarations

- `pmfKL`, `pmfKL_nonneg`, `klDiv_toMeasure_eq_ofReal_pmfKL`, `pmfKL_eq_zero_iff`: finite
  Kullback–Leibler divergence on `PMF` bridged to `InformationTheory.discreteKLDiv` and
  `InformationTheory.klDiv`.
- `jeffreyUpdate`, `doubleDagger`, `mul_doubleDagger_eq`, `bind_doubleDagger_eq`: channel-based
  E-step (Jeffrey's update rule `c†_ω_* τ`) and M-step double dagger `(c†_ω)†_τ`.
- `pmfKL_bind_le_of_doubleDagger_kl`, `pmfKL_bind_jeffreyUpdate_le`: general KL-divergence
  surrogate bound and monotonic descent of Jeffrey's update rule.
- `bivBinomialEMChan`, `bivBinomialEMStep`, `recoverTwoCoinWeights_neg_witness`,
  `bivBinomialEMStep_fixedPoint`: the `BivariateBinomialEM` iteration from Figure 3, domain guard
  counterexample for `recoverTwoCoin`, and general exact fixed-point theorem for `1 ≤ K`.
- `emMixWeights`, `emTwoCoinZero`, `emTwoCoinOne`, `emTwoCoinFamily`, `emTrueChannel`,
  `emTrueMixture`, `not_isNonEntwined_emTwoCoinOne`, `emTrueMixture_ne_zero`,
  `emTrueMixture_fixedPoint`: the concrete `K = 15` mixture `(1/3)·bvbn[15](γ₀) +
  (2/3)·bvbn[15](γ₁)` from Equation (19), non-entanglement check, full-support proof, and exact EM
  fixed point.

## Source correspondence

- `bivariate-binomial.tex` (`arXiv:2512.04132`):
  - `\label{MixtureEqn}`: `emMixWeights`, `emTwoCoinZero`, `emTwoCoinOne`, `emTrueChannel`,
    `emTrueMixture`, `toReal_emTrueMixture_apply`.
  - `\label{ProgramFig}`: `jeffreyUpdate`, `doubleDagger`, `bivBinomialEMChan`,
    `bivBinomialEMStep`, `bivBinomialEMStep_fixedPoint`, `emTrueMixture_fixedPoint`.
  - KL-divergence objective `D_KL(Flrn(ψ), c_*(ω))`: `pmfKL`, `klDiv_toMeasure_eq_ofReal_pmfKL`,
    `pmfKL_bind_le_of_doubleDagger_kl`, `pmfKL_bind_jeffreyUpdate_le`.

## Formalization Notes

None in the definitions and results formalized in this module; the nonnegativity guard in
`bivBinomialEMChan` reflects the domain restriction of `recoverTwoCoin` noted in Erratum 2
(witnessed by `recoverTwoCoinWeights_neg_witness`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_04132

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Kullback–Leibler divergence on finite `PMF`s -/

/-- Discrete Kullback–Leibler divergence `D_KL(p ‖ q)` for probability mass functions on a finite
type `Y`, defined via `InformationTheory.discreteKLDiv`. -/
noncomputable def pmfKL {Y : Type*} [Fintype Y] (p q : PMF Y) : ℝ :=
  InformationTheory.discreteKLDiv (fun y ↦ (p y).toReal) (fun y ↦ (q y).toReal)

/-- Definitional equation for `pmfKL`. -/
lemma pmfKL_def {Y : Type*} [Fintype Y] (p q : PMF Y) :
    pmfKL p q = InformationTheory.discreteKLDiv (fun y ↦ (p y).toReal) (fun y ↦ (q y).toReal) := by
  rfl

/-- `pmfKL p p = 0`. -/
@[simp]
lemma pmfKL_self {Y : Type*} [Fintype Y] (p : PMF Y) : pmfKL p p = 0 :=
  InformationTheory.discreteKLDiv_self _

/-- Finite-sum formula for `pmfKL`. -/
lemma pmfKL_eq_sum {Y : Type*} [Fintype Y] (p q : PMF Y) :
    pmfKL p q = ∑ y : Y, (p y).toReal * Real.log ((p y).toReal / (q y).toReal) :=
  InformationTheory.discreteKLDiv_eq_sum _ _

/-- Gibbs' inequality for `pmfKL` when `supp(p) ⊆ supp(q)`. -/
theorem pmfKL_nonneg {Y : Type*} [Fintype Y] {p q : PMF Y}
    (hsupp : ∀ y : Y, q y = 0 → p y = 0) : 0 ≤ pmfKL p q := by
  refine InformationTheory.discreteKLDiv_nonneg
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    p.sum_toReal_eq_one q.sum_toReal_eq_one fun y hy ↦ ?_
  have hq0 : q y = 0 := (ENNReal.toReal_eq_zero_iff (q y)).mp hy |>.resolve_right (q.apply_ne_top y)
  simp [hsupp y hq0]

/-- Measure bridge: under full support of `q`, Mathlib's `InformationTheory.klDiv p.toMeasure
q.toMeasure` equals `ENNReal.ofReal (pmfKL p q)`. -/
theorem klDiv_toMeasure_eq_ofReal_pmfKL {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (p q : PMF Y) (hq : ∀ y : Y, q y ≠ 0) :
    InformationTheory.klDiv p.toMeasure q.toMeasure = ENNReal.ofReal (pmfKL p q) := by
  have hν : ∀ y : Y, q.toMeasure {y} ≠ 0 := fun y ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
    exact hq y
  have hreal : ∀ (r : PMF Y) (y : Y), r.toMeasure.real {y} = (r y).toReal := fun r y ↦ by
    rw [MeasureTheory.measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν, pmfKL_eq_sum]
  have hp1 : p.toMeasure.real Set.univ = 1 := by simp
  have hq1 : q.toMeasure.real Set.univ = 1 := by simp
  simp_rw [hreal]
  rw [hp1, hq1, add_sub_cancel_right]

/-- Under full support of `q`, `pmfKL p q = 0 ↔ p = q`. -/
theorem pmfKL_eq_zero_iff {Y : Type*} [Fintype Y] {p q : PMF Y} (hq : ∀ y : Y, q y ≠ 0) :
    pmfKL p q = 0 ↔ p = q := by
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have hnn : 0 ≤ pmfKL p q := pmfKL_nonneg fun y hy ↦ absurd hy (hq y)
  constructor
  · intro h0
    have hkl : InformationTheory.klDiv p.toMeasure q.toMeasure = 0 := by
      rw [klDiv_toMeasure_eq_ofReal_pmfKL p q hq, h0, ENNReal.ofReal_zero]
    exact PMF.toMeasure_injective ((InformationTheory.klDiv_eq_zero_iff).mp hkl)
  · rintro rfl
    exact pmfKL_self p

/-! ### Channel-based EM: Jeffrey update and double dagger -/

/-- E-step of channel-based EM via Jeffrey's update rule: `new_dist = (c†_ω)_*(τ)`. -/
noncomputable def jeffreyUpdate {X Y : Type*} (c : X → PMF Y) (ω : PMF X) (τ : PMF Y)
    (hsupp : ∀ y : Y, (ω.bind c) y ≠ 0) : PMF X :=
  τ.bind (pmfDagger c ω hsupp)

/-- Definitional equation for `jeffreyUpdate`. -/
lemma jeffreyUpdate_def {X Y : Type*} (c : X → PMF Y) (ω : PMF X) (τ : PMF Y)
    (hsupp : ∀ y : Y, (ω.bind c) y ≠ 0) :
    jeffreyUpdate c ω τ hsupp = τ.bind (pmfDagger c ω hsupp) := by rfl

/-- Pointwise `ℝ≥0∞` evaluation of `jeffreyUpdate`. -/
@[simp]
lemma jeffreyUpdate_apply {X Y : Type*} (c : X → PMF Y) (ω : PMF X) (τ : PMF Y)
    (hsupp : ∀ y : Y, (ω.bind c) y ≠ 0) (x : X) :
    jeffreyUpdate c ω τ hsupp x = ∑' y : Y, τ y * (ω x * c x y / (ω.bind c) y) := by
  rw [jeffreyUpdate_def, PMF.bind_apply]
  refine tsum_congr fun y ↦ ?_
  rw [pmfDagger_apply]

/-- Real-valued finite-sum evaluation of `jeffreyUpdate`. -/
lemma toReal_jeffreyUpdate_apply {X Y : Type*} [Fintype Y] (c : X → PMF Y) (ω : PMF X)
    (τ : PMF Y) (hsupp : ∀ y : Y, (ω.bind c) y ≠ 0) (x : X) :
    (jeffreyUpdate c ω τ hsupp x).toReal =
      ∑ y : Y, (τ y).toReal * ((ω x).toReal * (c x y).toReal / ((ω.bind c) y).toReal) := by
  have hne : ∀ y : Y, τ y * (ω x * c x y / (ω.bind c) y) ≠ ∞ := fun y ↦ by
    rw [← pmfDagger_apply c ω hsupp y x]
    exact ENNReal.mul_ne_top (τ.apply_ne_top y) ((pmfDagger c ω hsupp y).apply_ne_top x)
  rw [jeffreyUpdate_apply, tsum_fintype, ENNReal.toReal_sum (fun y _ ↦ hne y)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_mul]

/-- If `ω x = 0`, then `jeffreyUpdate c ω τ hsupp x = 0`. -/
lemma jeffreyUpdate_eq_zero_of_eq_zero {X Y : Type*} (c : X → PMF Y) (ω : PMF X) (τ : PMF Y)
    (hsupp : ∀ y : Y, (ω.bind c) y ≠ 0) {x : X} (hx : ω x = 0) :
    jeffreyUpdate c ω τ hsupp x = 0 := by
  simp [jeffreyUpdate_apply, hx]

/-- If the data distribution `τ` already equals the model prediction `ω.bind c`, then Jeffrey's
update fixes `ω`. -/
theorem jeffreyUpdate_self_bind {X Y : Type*} (c : X → PMF Y) (ω : PMF X)
    (hsupp : ∀ y : Y, (ω.bind c) y ≠ 0) :
    jeffreyUpdate c ω (ω.bind c) hsupp = ω := by
  ext x
  rw [jeffreyUpdate_apply]
  have hterm : ∀ y : Y, (ω.bind c) y * (ω x * c x y / (ω.bind c) y) = ω x * c x y := fun y ↦ by
    rw [mul_comm ((ω.bind c) y), ENNReal.div_mul_cancel (hsupp y) ((ω.bind c).apply_ne_top y)]
  simp_rw [hterm, ENNReal.tsum_mul_left, (c x).tsum_coe, mul_one]

/-- M-step double dagger `(c†_ω)†_τ : X → PMF Y` reversing `c†_ω` with respect to `τ`. -/
noncomputable def doubleDagger {X Y : Type*} (c : X → PMF Y) (ω : PMF X) (τ : PMF Y)
    (hsupp : ∀ y : Y, (ω.bind c) y ≠ 0)
    (hnew : ∀ x : X, jeffreyUpdate c ω τ hsupp x ≠ 0) : X → PMF Y :=
  pmfDagger (pmfDagger c ω hsupp) τ hnew

/-- Definitional equation for `doubleDagger`. -/
lemma doubleDagger_def {X Y : Type*} (c : X → PMF Y) (ω : PMF X) (τ : PMF Y)
    (hsupp : ∀ y : Y, (ω.bind c) y ≠ 0)
    (hnew : ∀ x : X, jeffreyUpdate c ω τ hsupp x ≠ 0) :
    doubleDagger c ω τ hsupp hnew =
      pmfDagger (pmfDagger c ω hsupp) τ (by simpa [jeffreyUpdate_def] using hnew) := by rfl

/-- Pointwise `ℝ≥0∞` Bayes formula for `doubleDagger`. -/
@[simp]
lemma doubleDagger_apply {X Y : Type*} (c : X → PMF Y) (ω : PMF X) (τ : PMF Y)
    (hsupp : ∀ y : Y, (ω.bind c) y ≠ 0)
    (hnew : ∀ x : X, jeffreyUpdate c ω τ hsupp x ≠ 0) (x : X) (y : Y) :
    doubleDagger c ω τ hsupp hnew x y =
      τ y * pmfDagger c ω hsupp y x / jeffreyUpdate c ω τ hsupp x := by
  rw [doubleDagger_def, pmfDagger_apply, jeffreyUpdate_def]

/-- Exact Bayes joint-distribution reversal identity:
`new_dist(x) * double_dagger(x)(y) = τ(y) * dagger(y)(x)`. -/
theorem mul_doubleDagger_eq {X Y : Type*} (c : X → PMF Y) (ω : PMF X) (τ : PMF Y)
    (hsupp : ∀ y : Y, (ω.bind c) y ≠ 0)
    (hnew : ∀ x : X, jeffreyUpdate c ω τ hsupp x ≠ 0) (x : X) (y : Y) :
    jeffreyUpdate c ω τ hsupp x * doubleDagger c ω τ hsupp hnew x y =
      τ y * pmfDagger c ω hsupp y x := by
  rw [doubleDagger_apply, mul_comm (jeffreyUpdate c ω τ hsupp x),
    ENNReal.div_mul_cancel (hnew x) ((jeffreyUpdate c ω τ hsupp).apply_ne_top x)]

/-- Pushing `jeffreyUpdate` through the unconstrained `doubleDagger` reconstructs the data
distribution `τ` exactly in one step. -/
theorem bind_doubleDagger_eq {X Y : Type*} (c : X → PMF Y) (ω : PMF X) (τ : PMF Y)
    (hsupp : ∀ y : Y, (ω.bind c) y ≠ 0)
    (hnew : ∀ x : X, jeffreyUpdate c ω τ hsupp x ≠ 0) :
    (jeffreyUpdate c ω τ hsupp).bind (doubleDagger c ω τ hsupp hnew) = τ := by
  ext y
  rw [PMF.bind_apply]
  simp_rw [mul_doubleDagger_eq, ENNReal.tsum_mul_left, (pmfDagger c ω hsupp y).tsum_coe, mul_one]

/-- If `τ = ω.bind c`, then the double dagger recovers the channel `c` on every `x` with
`ω x ≠ 0`. -/
theorem doubleDagger_self_bind {X Y : Type*} (c : X → PMF Y) (ω : PMF X)
    (hsupp : ∀ y : Y, (ω.bind c) y ≠ 0)
    (hnew : ∀ x : X, jeffreyUpdate c ω (ω.bind c) hsupp x ≠ 0) (x : X) :
    doubleDagger c ω (ω.bind c) hsupp hnew x = c x := by
  have hx : ω x ≠ 0 := by
    have hn := hnew x
    rw [jeffreyUpdate_self_bind] at hn
    exact hn
  ext y
  rw [doubleDagger_apply, jeffreyUpdate_self_bind, pmfDagger_apply, mul_comm ((ω.bind c) y),
    ENNReal.div_mul_cancel (hsupp y) ((ω.bind c).apply_ne_top y),
    mul_comm (ω x) (c x y), mul_div_assoc, ENNReal.div_self hx (ω.apply_ne_top x), mul_one]

/-! ### KL-divergence surrogate decomposition and Jeffrey monotonicity -/

private lemma toReal_bind_apply {X Y : Type*} [Fintype X] (ω : PMF X) (c : X → PMF Y) (y : Y) :
    ((ω.bind c) y).toReal = ∑ x : X, (ω x).toReal * (c x y).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (ω.apply_ne_top x) ((c x).apply_ne_top y))]
  refine Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul

private lemma toReal_pos_of_ne_zero {a : ℝ≥0∞} (h0 : a ≠ 0) (ht : a ≠ ∞) : 0 < a.toReal :=
  ENNReal.toReal_pos h0 ht

private lemma em_fiber_kl_ineq {X Y : Type*} [Fintype X]
    (c c' : X → PMF Y) (ω : PMF X) (τ : PMF Y)
    (hsupp : ∀ y : Y, (ω.bind c) y ≠ 0)
    (hnew : ∀ x : X, jeffreyUpdate c ω τ hsupp x ≠ 0)
    (hc' : ∀ x : X, ∀ y : Y, τ y ≠ 0 → ω x * c x y ≠ 0 → c' x y ≠ 0)
    (y : Y) (hy : τ y ≠ 0) :
    let ω' := jeffreyUpdate c ω τ hsupp
    let dd := doubleDagger c ω τ hsupp hnew
    0 ≤ ∑ x : X, (pmfDagger c ω hsupp y x).toReal *
      (Real.log ((ω x).toReal / (ω' x).toReal) +
        (Real.log ((dd x y).toReal / (c' x y).toReal) -
          Real.log ((dd x y).toReal / (c x y).toReal)) +
        Real.log (((ω'.bind c') y).toReal / ((ω.bind c) y).toReal)) := by
  intro ω' dd
  have hpred_pos : 0 < ((ω.bind c) y).toReal :=
    toReal_pos_of_ne_zero (hsupp y) ((ω.bind c).apply_ne_top y)
  have hpred'_pos : 0 < ((ω'.bind c') y).toReal := by
    have hsum : (ω.bind c) y ≠ 0 := hsupp y
    rw [PMF.bind_apply, tsum_fintype] at hsum
    obtain ⟨x₀, -, hx₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hc'x₀ : c' x₀ y ≠ 0 := hc' x₀ y hy hx₀
    have hmul : ω' x₀ * c' x₀ y ≠ 0 := mul_ne_zero (hnew x₀) hc'x₀
    have hle : ω' x₀ * c' x₀ y ≤ (ω'.bind c') y := by
      rw [PMF.bind_apply, tsum_fintype]
      exact Finset.single_le_sum (f := fun x ↦ ω' x * c' x y) (fun _ _ ↦ zero_le)
        (Finset.mem_univ x₀)
    have hne : (ω'.bind c') y ≠ 0 := fun h0 ↦ hmul (le_antisymm (h0 ▸ hle) zero_le)
    exact toReal_pos_of_ne_zero hne ((ω'.bind c').apply_ne_top y)
  let p : X → ℝ := fun x ↦ (pmfDagger c ω hsupp y x).toReal
  let q : X → ℝ := fun x ↦ (ω' x).toReal * (c' x y).toReal / ((ω'.bind c') y).toReal
  have hp0 : ∀ x, 0 ≤ p x := fun _ ↦ ENNReal.toReal_nonneg
  have hq0 : ∀ x, 0 ≤ q x := fun _ ↦
    div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hp1 : ∑ x : X, p x = 1 := (pmfDagger c ω hsupp y).sum_toReal_eq_one
  have hq1 : ∑ x : X, q x = 1 := by
    simp only [q, ← Finset.sum_div, ← toReal_bind_apply]
    exact div_self hpred'_pos.ne'
  have hpq : ∀ x : X, q x = 0 → p x = 0 := by
    intro x hqx
    have hprod : (ω' x).toReal * (c' x y).toReal = 0 := by
      have hdiv := (div_eq_zero_iff.mp hqx).resolve_right hpred'_pos.ne'
      exact hdiv
    rcases mul_eq_zero.mp hprod with hω' | hc'0
    · have hω'0 : ω' x = 0 := (ENNReal.toReal_eq_zero_iff _).mp hω' |>.resolve_right
        (ω'.apply_ne_top x)
      exact absurd hω'0 (hnew x)
    · have hc'0' : c' x y = 0 := (ENNReal.toReal_eq_zero_iff _).mp hc'0 |>.resolve_right
        ((c' x).apply_ne_top y)
      have h0 : ω x * c x y = 0 := by
        by_contra hne
        exact absurd hc'0' (hc' x y hy hne)
      dsimp [p]
      rw [pmfDagger_apply, h0]
      simp
  have hkl := InformationTheory.discreteKLDiv_nonneg hp0 hq0 hp1 hq1 hpq
  rw [InformationTheory.discreteKLDiv_eq_sum] at hkl
  refine hkl.trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
  by_cases hpx : p x = 0
  · rw [hpx, zero_mul]
    have hdg0 : (pmfDagger c ω hsupp y x).toReal = 0 := hpx
    rw [hdg0, zero_mul]
  · have hdg_ne : pmfDagger c ω hsupp y x ≠ 0 := by
      intro h0
      exact hpx (by simp only [p, h0, ENNReal.toReal_zero])
    have hprod_ne : ω x * c x y ≠ 0 := by
      intro h0
      exact hdg_ne (by rw [pmfDagger_apply, h0]; simp)
    have hωx_pos : 0 < (ω x).toReal :=
      toReal_pos_of_ne_zero (left_ne_zero_of_mul hprod_ne) (ω.apply_ne_top x)
    have hcx_pos : 0 < (c x y).toReal :=
      toReal_pos_of_ne_zero (right_ne_zero_of_mul hprod_ne) ((c x).apply_ne_top y)
    have hω'x_pos : 0 < (ω' x).toReal :=
      toReal_pos_of_ne_zero (hnew x) (ω'.apply_ne_top x)
    have hc'x_pos : 0 < (c' x y).toReal :=
      toReal_pos_of_ne_zero (hc' x y hy hprod_ne) ((c' x).apply_ne_top y)
    have hdd_pos : 0 < (dd x y).toReal := by
      have hne : dd x y ≠ 0 := by
        rw [doubleDagger_apply]
        exact ENNReal.div_ne_zero.mpr ⟨mul_ne_zero hy hdg_ne, ω'.apply_ne_top x⟩
      exact toReal_pos_of_ne_zero hne ((dd x).apply_ne_top y)
    have hratio : p x / q x =
        ((ω x).toReal / (ω' x).toReal) * ((c x y).toReal / (c' x y).toReal) *
          (((ω'.bind c') y).toReal / ((ω.bind c) y).toReal) := by
      simp only [p, q, pmfDagger_apply, ENNReal.toReal_div, ENNReal.toReal_mul]
      field_simp
    have hlog1 : Real.log (p x / q x) = Real.log ((ω x).toReal / (ω' x).toReal) +
        Real.log ((c x y).toReal / (c' x y).toReal) +
        Real.log (((ω'.bind c') y).toReal / ((ω.bind c) y).toReal) := by
      rw [hratio, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    have hlog2 : Real.log ((c x y).toReal / (c' x y).toReal) =
        Real.log ((dd x y).toReal / (c' x y).toReal) -
          Real.log ((dd x y).toReal / (c x y).toReal) := by
      have hdiv : (c x y).toReal / (c' x y).toReal =
          ((dd x y).toReal / (c' x y).toReal) / ((dd x y).toReal / (c x y).toReal) := by
        field_simp
      rw [hdiv, Real.log_div (by positivity) (by positivity)]
    rw [hlog1, hlog2]

/-- General EM surrogate KL-divergence bound: comparing any updated channel `c'` alongside Jeffrey's
update `ω' = (c†_ω)_*(τ)` against the double dagger `dd = (c†_ω)†_τ` gives
`KL(τ, ω' ≫= c') + KL(ω', ω) + ∑ x, ω'(x) KL(dd x, c x) ≤ KL(τ, ω ≫= c) + ∑ x, ω'(x) KL(dd x,
c' x)`. In particular, any M-step `c'` not increasing expected KL divergence to `dd` decreases
`KL(τ, ω ≫= c)`. -/
theorem pmfKL_bind_le_of_doubleDagger_kl {X Y : Type*} [Fintype X] [Fintype Y]
    (c c' : X → PMF Y) (ω : PMF X) (τ : PMF Y)
    (hsupp : ∀ y : Y, (ω.bind c) y ≠ 0)
    (hnew : ∀ x : X, jeffreyUpdate c ω τ hsupp x ≠ 0)
    (hc' : ∀ x : X, ∀ y : Y, τ y ≠ 0 → ω x * c x y ≠ 0 → c' x y ≠ 0) :
    let ω' := jeffreyUpdate c ω τ hsupp
    let dd := doubleDagger c ω τ hsupp hnew
    pmfKL τ (ω'.bind c') + pmfKL ω' ω +
        ∑ x : X, (ω' x).toReal * pmfKL (dd x) (c x) ≤
      pmfKL τ (ω.bind c) + ∑ x : X, (ω' x).toReal * pmfKL (dd x) (c' x) := by
  intro ω' dd
  have hsum : 0 ≤ ∑ y : Y, (τ y).toReal *
      ∑ x : X, (pmfDagger c ω hsupp y x).toReal *
        (Real.log ((ω x).toReal / (ω' x).toReal) +
          (Real.log ((dd x y).toReal / (c' x y).toReal) -
            Real.log ((dd x y).toReal / (c x y).toReal)) +
          Real.log (((ω'.bind c') y).toReal / ((ω.bind c) y).toReal)) := by
    refine Finset.sum_nonneg fun y _ ↦ ?_
    by_cases hy : τ y = 0
    · simp [hy]
    · exact mul_nonneg ENNReal.toReal_nonneg (em_fiber_kl_ineq c c' ω τ hsupp hnew hc' y hy)
  have hjoint : ∀ x : X, ∀ y : Y,
      (τ y).toReal * (pmfDagger c ω hsupp y x).toReal = (ω' x).toReal * (dd x y).toReal :=
    fun x y ↦ by
      have hm := mul_doubleDagger_eq c ω τ hsupp hnew x y
      have := congrArg ENNReal.toReal hm
      simpa only [ENNReal.toReal_mul] using this.symm
  have hterm1 : ∑ y : Y, ∑ x : X, (τ y).toReal * (pmfDagger c ω hsupp y x).toReal *
      Real.log ((ω x).toReal / (ω' x).toReal) = -pmfKL ω' ω := by
    simp_rw [hjoint]
    rw [Finset.sum_comm]
    have hsum_dd : ∀ x : X, ∑ y : Y, (dd x y).toReal = 1 := fun x ↦ (dd x).sum_toReal_eq_one
    have hfin : ∑ x : X, (ω' x).toReal * Real.log ((ω x).toReal / (ω' x).toReal) = -pmfKL ω' ω := by
      rw [pmfKL_eq_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_neg, ← Real.log_inv, inv_div]
    rw [← hfin]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_dd x, mul_one]
  have hterm2 : ∑ y : Y, ∑ x : X, (τ y).toReal * (pmfDagger c ω hsupp y x).toReal *
      Real.log ((dd x y).toReal / (c' x y).toReal) =
      ∑ x : X, (ω' x).toReal * pmfKL (dd x) (c' x) := by
    simp_rw [hjoint]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, pmfKL_eq_sum]
  have hterm3 : ∑ y : Y, ∑ x : X, (τ y).toReal * (pmfDagger c ω hsupp y x).toReal *
      Real.log ((dd x y).toReal / (c x y).toReal) =
      ∑ x : X, (ω' x).toReal * pmfKL (dd x) (c x) := by
    simp_rw [hjoint]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, pmfKL_eq_sum]
  have hterm4 : ∑ y : Y, ∑ x : X, (τ y).toReal * (pmfDagger c ω hsupp y x).toReal *
      Real.log (((ω'.bind c') y).toReal / ((ω.bind c) y).toReal) =
      pmfKL τ (ω.bind c) - pmfKL τ (ω'.bind c') := by
    have h1 : ∀ y : Y, ∑ x : X, (τ y).toReal * (pmfDagger c ω hsupp y x).toReal *
        Real.log (((ω'.bind c') y).toReal / ((ω.bind c) y).toReal) =
        (τ y).toReal * Real.log (((ω'.bind c') y).toReal / ((ω.bind c) y).toReal) := fun y ↦ by
      rw [← Finset.sum_mul, ← Finset.mul_sum, (pmfDagger c ω hsupp y).sum_toReal_eq_one, mul_one]
    rw [Finset.sum_congr rfl fun y _ ↦ h1 y, pmfKL_eq_sum, pmfKL_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : τ y = 0
    · simp [hy]
    · have hpred_pos : 0 < ((ω.bind c) y).toReal :=
        toReal_pos_of_ne_zero (hsupp y) ((ω.bind c).apply_ne_top y)
      have hpred'_pos : 0 < ((ω'.bind c') y).toReal := by
        have hsum : (ω.bind c) y ≠ 0 := hsupp y
        rw [PMF.bind_apply, tsum_fintype] at hsum
        obtain ⟨x₀, -, hx₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
        have hc'x₀ : c' x₀ y ≠ 0 := hc' x₀ y hy hx₀
        have hmul : ω' x₀ * c' x₀ y ≠ 0 := mul_ne_zero (hnew x₀) hc'x₀
        have hle : ω' x₀ * c' x₀ y ≤ (ω'.bind c') y := by
          rw [PMF.bind_apply, tsum_fintype]
          exact Finset.single_le_sum (f := fun x ↦ ω' x * c' x y) (fun _ _ ↦ zero_le)
            (Finset.mem_univ x₀)
        have hne : (ω'.bind c') y ≠ 0 := fun h0 ↦ hmul (le_antisymm (h0 ▸ hle) zero_le)
        exact toReal_pos_of_ne_zero hne ((ω'.bind c').apply_ne_top y)
      have hτ_pos : 0 < (τ y).toReal := toReal_pos_of_ne_zero hy (τ.apply_ne_top y)
      have hdiv : ((ω'.bind c') y).toReal / ((ω.bind c) y).toReal =
          ((τ y).toReal / ((ω.bind c) y).toReal) / ((τ y).toReal / ((ω'.bind c') y).toReal) := by
        field_simp
      rw [hdiv, Real.log_div (div_pos hτ_pos hpred_pos).ne' (div_pos hτ_pos hpred'_pos).ne']
      ring
  have hexp : ∑ y : Y, (τ y).toReal *
      ∑ x : X, (pmfDagger c ω hsupp y x).toReal *
        (Real.log ((ω x).toReal / (ω' x).toReal) +
          (Real.log ((dd x y).toReal / (c' x y).toReal) -
            Real.log ((dd x y).toReal / (c x y).toReal)) +
          Real.log (((ω'.bind c') y).toReal / ((ω.bind c) y).toReal)) =
      -pmfKL ω' ω + (∑ x : X, (ω' x).toReal * pmfKL (dd x) (c' x) -
        ∑ x : X, (ω' x).toReal * pmfKL (dd x) (c x)) +
        (pmfKL τ (ω.bind c) - pmfKL τ (ω'.bind c')) := by
    have hsplit : ∀ y : Y, (τ y).toReal *
        ∑ x : X, (pmfDagger c ω hsupp y x).toReal *
          (Real.log ((ω x).toReal / (ω' x).toReal) +
            (Real.log ((dd x y).toReal / (c' x y).toReal) -
              Real.log ((dd x y).toReal / (c x y).toReal)) +
            Real.log (((ω'.bind c') y).toReal / ((ω.bind c) y).toReal)) =
        (∑ x : X, (τ y).toReal * (pmfDagger c ω hsupp y x).toReal *
          Real.log ((ω x).toReal / (ω' x).toReal)) +
        ((∑ x : X, (τ y).toReal * (pmfDagger c ω hsupp y x).toReal *
          Real.log ((dd x y).toReal / (c' x y).toReal)) -
         (∑ x : X, (τ y).toReal * (pmfDagger c ω hsupp y x).toReal *
          Real.log ((dd x y).toReal / (c x y).toReal))) +
        (∑ x : X, (τ y).toReal * (pmfDagger c ω hsupp y x).toReal *
          Real.log (((ω'.bind c') y).toReal / ((ω.bind c) y).toReal)) := fun y ↦ by
      rw [Finset.mul_sum]
      simp_rw [mul_add, mul_sub]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp_rw [← mul_assoc]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, hterm1, hterm2, hterm3, hterm4]
  rw [hexp] at hsum
  linarith

/-- Monotonic KL-divergence descent for Jeffrey's update (holding the channel `c` fixed):
`KL(τ, ω' ≫= c) + KL(ω', ω) ≤ KL(τ, ω ≫= c)` when `ω' = (c†_ω)_*(τ)`. -/
theorem pmfKL_bind_jeffreyUpdate_le {X Y : Type*} [Fintype X] [Fintype Y]
    (c : X → PMF Y) (ω : PMF X) (τ : PMF Y)
    (hsupp : ∀ y : Y, (ω.bind c) y ≠ 0)
    (hnew : ∀ x : X, jeffreyUpdate c ω τ hsupp x ≠ 0) :
    pmfKL τ ((jeffreyUpdate c ω τ hsupp).bind c) + pmfKL (jeffreyUpdate c ω τ hsupp) ω ≤
      pmfKL τ (ω.bind c) := by
  have h := pmfKL_bind_le_of_doubleDagger_kl c c ω τ hsupp hnew
    (fun _ _ _ hmul ↦ right_ne_zero_of_mul hmul)
  linarith

/-! ### Bivariate binomial EM iteration (`ProgramFig`) and exact fixed-point theorem -/

/-- Updated channel `new_chan(x) = bvbn[K](recover(double_dagger(x)))` of the bivariate binomial
EM iteration, guarded by nonnegativity of the recovered two-coin weights. -/
noncomputable def bivBinomialEMChan (K : ℕ) {X : Type*}
    (c : X → PMF (Fin (K + 1) × Fin (K + 1))) (ω : PMF X)
    (τ : PMF (Fin (K + 1) × Fin (K + 1)))
    (hsupp : ∀ y : Fin (K + 1) × Fin (K + 1), (ω.bind c) y ≠ 0)
    (hnew : ∀ x : X, jeffreyUpdate c ω τ hsupp x ≠ 0)
    (hnn : ∀ x : X, ∀ b : Fin 2 × Fin 2,
      0 ≤ recoverTwoCoinWeights K (doubleDagger c ω τ hsupp hnew x) b) :
    X → PMF (Fin (K + 1) × Fin (K + 1)) :=
  fun x ↦ bivBinomialPMF K (recoverTwoCoin K (doubleDagger c ω τ hsupp hnew x) (hnn x))

/-- Definitional equation for `bivBinomialEMChan`. -/
lemma bivBinomialEMChan_def (K : ℕ) {X : Type*}
    (c : X → PMF (Fin (K + 1) × Fin (K + 1))) (ω : PMF X)
    (τ : PMF (Fin (K + 1) × Fin (K + 1)))
    (hsupp : ∀ y : Fin (K + 1) × Fin (K + 1), (ω.bind c) y ≠ 0)
    (hnew : ∀ x : X, jeffreyUpdate c ω τ hsupp x ≠ 0)
    (hnn : ∀ x : X, ∀ b : Fin 2 × Fin 2,
      0 ≤ recoverTwoCoinWeights K (doubleDagger c ω τ hsupp hnew x) b) :
    bivBinomialEMChan K c ω τ hsupp hnew hnn =
      fun x ↦ bivBinomialPMF K (recoverTwoCoin K (doubleDagger c ω τ hsupp hnew x) (hnn x)) := by
  rfl

/-- One full E-step and M-step iteration of the bivariate binomial EM algorithm. -/
noncomputable def bivBinomialEMStep (K : ℕ) {X : Type*}
    (ω : PMF X) (c : X → PMF (Fin (K + 1) × Fin (K + 1)))
    (τ : PMF (Fin (K + 1) × Fin (K + 1)))
    (hsupp : ∀ y : Fin (K + 1) × Fin (K + 1), (ω.bind c) y ≠ 0)
    (hnew : ∀ x : X, jeffreyUpdate c ω τ hsupp x ≠ 0)
    (hnn : ∀ x : X, ∀ b : Fin 2 × Fin 2,
      0 ≤ recoverTwoCoinWeights K (doubleDagger c ω τ hsupp hnew x) b) :
    PMF X × (X → PMF (Fin (K + 1) × Fin (K + 1))) :=
  (jeffreyUpdate c ω τ hsupp, bivBinomialEMChan K c ω τ hsupp hnew hnn)

/-- Definitional equation for `bivBinomialEMStep`. -/
lemma bivBinomialEMStep_def (K : ℕ) {X : Type*}
    (ω : PMF X) (c : X → PMF (Fin (K + 1) × Fin (K + 1)))
    (τ : PMF (Fin (K + 1) × Fin (K + 1)))
    (hsupp : ∀ y : Fin (K + 1) × Fin (K + 1), (ω.bind c) y ≠ 0)
    (hnew : ∀ x : X, jeffreyUpdate c ω τ hsupp x ≠ 0)
    (hnn : ∀ x : X, ∀ b : Fin 2 × Fin 2,
      0 ≤ recoverTwoCoinWeights K (doubleDagger c ω τ hsupp hnew x) b) :
    bivBinomialEMStep K ω c τ hsupp hnew hnn =
      (jeffreyUpdate c ω τ hsupp, bivBinomialEMChan K c ω τ hsupp hnew hnn) := by
  rfl

/-- Domain-guard witness for `recoverTwoCoin`: on a non-bivariate-binomial mixture distribution
`σ = (1/2)|0,0⟩ + (1/2)|2,2⟩` for `K = 2`, the repaired recovery formula produces a negative
weight `recoverTwoCoinWeights 2 σ (1, 0) = -1/4 < 0`, showing why `hnn` is genuinely needed in
`bivBinomialEMChan` off the bivariate binomial locus. -/
theorem recoverTwoCoinWeights_neg_witness :
    let σ : PMF (Fin 3 × Fin 3) :=
      PMF.ofFintype (fun p : Fin 3 × Fin 3 ↦
        if p = (0, 0) ∨ p = (2, 2) then ENNReal.ofReal (1 / 2) else 0) (by
        rw [Fintype.sum_prod_type]
        simp only [Fin.sum_univ_three, Fin.isValue, Prod.mk.injEq, Fin.reduceEq, and_self,
          and_false, false_and, or_self, ↓reduceIte, or_true, true_or, add_zero]
        rw [zero_add, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num)
    recoverTwoCoinWeights 2 σ (1, 0) = -(1 : ℝ) / 4 := by
  intro σ
  have hval : ∀ p : Fin 3 × Fin 3,
      (σ p).toReal = if p = (0, 0) ∨ p = (2, 2) then (1 / 2 : ℝ) else 0 := fun p ↦ by
    change (if p = (0, 0) ∨ p = (2, 2) then ENNReal.ofReal (1 / 2) else 0).toReal = _
    split_ifs
    · exact ENNReal.toReal_ofReal (by norm_num)
    · exact ENNReal.toReal_zero
  have hv0 : validity σ (projFin 2 0) = 1 := by
    rw [validity_eq_sum, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, projFin_zero, Fin.isValue]
    simp_rw [hval]
    norm_num
  have hv1 : validity σ (projFin 2 1) = 1 := by
    rw [validity_eq_sum, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, projFin_one, Fin.isValue]
    simp_rw [hval]
    norm_num
  have hv01 : validity σ (fun p ↦ projFin 2 0 p * projFin 2 1 p) = 2 := by
    rw [validity_eq_sum, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, projFin_zero, projFin_one, Fin.isValue]
    simp_rw [hval]
    norm_num
  rw [recoverTwoCoinWeights_one_zero_eq, recoverTwoCoinWeights_one_one, pmfCov_def, hv0, hv1, hv01]
  norm_num

/-- General exact fixed-point theorem for `BivariateBinomialEM`: for `1 ≤ K`, any full-support
mixture `ω : PMF X`, and any family of two-coin distributions `γ : X → PMF (Fin 2 × Fin 2)` whose
mixture `σ := ω.bind (fun x ↦ bivBinomialPMF K (γ x))` has full support, `(ω, fun x ↦
bivBinomialPMF K (γ x))` is an exact fixed point of `bivBinomialEMStep K` on `σ`, with
`pmfKL σ (ω.bind c) = 0`. -/
theorem bivBinomialEMStep_fixedPoint {K : ℕ} (hK : 1 ≤ K) {X : Type*}
    (ω : PMF X) (γ : X → PMF (Fin 2 × Fin 2))
    (c : X → PMF (Fin (K + 1) × Fin (K + 1)) := fun x ↦ bivBinomialPMF K (γ x))
    (hc : c = fun x ↦ bivBinomialPMF K (γ x))
    (hω : ∀ x : X, ω x ≠ 0)
    (hsupp : ∀ y : Fin (K + 1) × Fin (K + 1), (ω.bind c) y ≠ 0) :
    let σ := ω.bind c
    ∃ (hnew : ∀ x : X, jeffreyUpdate c ω σ hsupp x ≠ 0)
      (hnn : ∀ x : X, ∀ b : Fin 2 × Fin 2,
        0 ≤ recoverTwoCoinWeights K (doubleDagger c ω σ hsupp hnew x) b),
      bivBinomialEMStep K ω c σ hsupp hnew hnn = (ω, c) ∧ pmfKL σ (ω.bind c) = 0 := by
  intro σ
  have hnew : ∀ x : X, jeffreyUpdate c ω σ hsupp x ≠ 0 := fun x ↦ by
    rw [jeffreyUpdate_self_bind]
    exact hω x
  have hdd : ∀ x : X, doubleDagger c ω σ hsupp hnew x = c x :=
    fun x ↦ doubleDagger_self_bind c ω hsupp hnew x
  have hnn : ∀ x : X, ∀ b : Fin 2 × Fin 2,
      0 ≤ recoverTwoCoinWeights K (doubleDagger c ω σ hsupp hnew x) b := fun x b ↦ by
    rw [hdd x, hc]
    exact recoverTwoCoinWeights_bivBinomialPMF_nonneg hK (γ x) b
  refine ⟨hnew, hnn, ?_, pmfKL_self _⟩
  rw [bivBinomialEMStep_def, jeffreyUpdate_self_bind]
  refine Prod.ext rfl ?_
  funext x
  rw [bivBinomialEMChan_def]
  dsimp only
  have hrec : recoverTwoCoin K (doubleDagger c ω σ hsupp hnew x) (hnn x) = γ x := by
    ext b
    rw [recoverTwoCoin_apply, hdd x, hc, recoverTwoCoinWeights_bivBinomialPMF hK (γ x) b,
      ENNReal.ofReal_toReal ((γ x).apply_ne_top b)]
  rw [hrec, hc]

/-! ### Section 6 concrete mixture (`MixtureEqn`) and certified EM fixed point -/

/-- Two-component mixture weights `(1/3)|0⟩ + (2/3)|1⟩` on `Fin 2`. -/
noncomputable def emMixWeights : PMF (Fin 2) :=
  PMF.ofFintype (fun i : Fin 2 ↦ if i = 0 then ENNReal.ofReal (1 / 3) else ENNReal.ofReal (2 / 3))
    (by
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)

/-- Definitional evaluation for `emMixWeights`. -/
lemma emMixWeights_def (i : Fin 2) :
    emMixWeights i = if i = 0 then ENNReal.ofReal (1 / 3) else ENNReal.ofReal (2 / 3) := by rfl

/-- Evaluation of `emMixWeights` at `0`. -/
@[simp]
lemma emMixWeights_zero : emMixWeights 0 = ENNReal.ofReal (1 / 3) := by rfl

/-- Evaluation of `emMixWeights` at `1`. -/
@[simp]
lemma emMixWeights_one : emMixWeights 1 = ENNReal.ofReal (2 / 3) := by
  simp [emMixWeights_def]

/-- `emMixWeights` has full support on `Fin 2`. -/
lemma emMixWeights_ne_zero (i : Fin 2) : emMixWeights i ≠ 0 := by
  fin_cases i <;> simp [emMixWeights_def]

/-- First two-coin component `γ₀ = (3/8)|0,0⟩ + (5/12)|0,1⟩ + (1/12)|1,0⟩ + (1/8)|1,1⟩` of the
concrete mixture. -/
noncomputable def emTwoCoinZero : PMF (Fin 2 × Fin 2) := exTwoCoin

/-- Definitional equation for `emTwoCoinZero`. -/
lemma emTwoCoinZero_def : emTwoCoinZero = exTwoCoin := by rfl

/-- `emTwoCoinZero` has full support on `Fin 2 × Fin 2`. -/
lemma emTwoCoinZero_ne_zero (b : Fin 2 × Fin 2) : emTwoCoinZero b ≠ 0 := by
  rcases b with ⟨a, c⟩
  fin_cases a <;> fin_cases c <;> simp [emTwoCoinZero_def]

/-- Second two-coin component `γ₁ = (1/10)|0,0⟩ + (1/10)|0,1⟩ + (1/5)|1,0⟩ + (3/5)|1,1⟩` of
the concrete mixture. -/
noncomputable def emTwoCoinOne : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype
    (fun b : Fin 2 × Fin 2 ↦
      if b = (0, 0) then ENNReal.ofReal (1 / 10)
      else if b = (0, 1) then ENNReal.ofReal (1 / 10)
      else if b = (1, 0) then ENNReal.ofReal (1 / 5)
      else ENNReal.ofReal (3 / 5))
    (by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.isValue, Prod.mk.injEq, zero_ne_one, and_false, ↓reduceIte,
        and_self, one_ne_zero, and_true]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)

/-- Definitional evaluation for `emTwoCoinOne`. -/
lemma emTwoCoinOne_def (b : Fin 2 × Fin 2) :
    emTwoCoinOne b =
      if b = (0, 0) then ENNReal.ofReal (1 / 10)
      else if b = (0, 1) then ENNReal.ofReal (1 / 10)
      else if b = (1, 0) then ENNReal.ofReal (1 / 5)
      else ENNReal.ofReal (3 / 5) := by rfl

/-- Evaluation of `emTwoCoinOne` at `(0, 0)`. -/
@[simp] lemma emTwoCoinOne_zero_zero : emTwoCoinOne (0, 0) = ENNReal.ofReal (1 / 10) := by
  simp [emTwoCoinOne_def]

/-- Evaluation of `emTwoCoinOne` at `(0, 1)`. -/
@[simp] lemma emTwoCoinOne_zero_one : emTwoCoinOne (0, 1) = ENNReal.ofReal (1 / 10) := by
  simp [emTwoCoinOne_def]

/-- Evaluation of `emTwoCoinOne` at `(1, 0)`. -/
@[simp] lemma emTwoCoinOne_one_zero : emTwoCoinOne (1, 0) = ENNReal.ofReal (1 / 5) := by
  simp [emTwoCoinOne_def]

/-- Evaluation of `emTwoCoinOne` at `(1, 1)`. -/
@[simp] lemma emTwoCoinOne_one_one : emTwoCoinOne (1, 1) = ENNReal.ofReal (3 / 5) := by
  simp [emTwoCoinOne_def]

/-- Real probabilities of `emTwoCoinOne` on all four outcomes. -/
lemma toReal_emTwoCoinOne :
    (emTwoCoinOne (0, 0)).toReal = 1 / 10 ∧ (emTwoCoinOne (0, 1)).toReal = 1 / 10 ∧
      (emTwoCoinOne (1, 0)).toReal = 1 / 5 ∧ (emTwoCoinOne (1, 1)).toReal = 3 / 5 := by
  rw [emTwoCoinOne_zero_zero, emTwoCoinOne_zero_one, emTwoCoinOne_one_zero, emTwoCoinOne_one_one,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The second two-coin distribution `emTwoCoinOne` is entwined. -/
theorem not_isNonEntwined_emTwoCoinOne : ¬ IsNonEntwined emTwoCoinOne := by
  rw [isNonEntwined_fin2_iff]
  rcases toReal_emTwoCoinOne with ⟨h00, h01, h10, h11⟩
  rw [h00, h01, h10, h11]
  norm_num

/-- Two-component family `[emTwoCoinZero, emTwoCoinOne]` indexed by `Fin 2`. -/
noncomputable def emTwoCoinFamily : Fin 2 → PMF (Fin 2 × Fin 2) :=
  fun i ↦ if i = 0 then emTwoCoinZero else emTwoCoinOne

/-- Definitional evaluation for `emTwoCoinFamily`. -/
lemma emTwoCoinFamily_def (i : Fin 2) :
    emTwoCoinFamily i = if i = 0 then emTwoCoinZero else emTwoCoinOne := by rfl

/-- Evaluation of `emTwoCoinFamily` at `0`. -/
@[simp] lemma emTwoCoinFamily_zero : emTwoCoinFamily 0 = emTwoCoinZero := by rfl

/-- Evaluation of `emTwoCoinFamily` at `1`. -/
@[simp] lemma emTwoCoinFamily_one : emTwoCoinFamily 1 = emTwoCoinOne := by
  simp [emTwoCoinFamily_def]

/-- Two-component `15`-trial bivariate binomial channel `i ↦ bvbn[15](γ_i)`. -/
noncomputable def emTrueChannel : Fin 2 → PMF (Fin 16 × Fin 16) :=
  fun i ↦ bivBinomialPMF 15 (emTwoCoinFamily i)

/-- Definitional equation for `emTrueChannel`. -/
lemma emTrueChannel_def (i : Fin 2) :
    emTrueChannel i = bivBinomialPMF 15 (emTwoCoinFamily i) := by rfl

/-- Concrete two-component `15`-trial bivariate binomial mixture
`σ = (1/3) · bvbn[15](γ₀) + (2/3) · bvbn[15](γ₁)`. -/
noncomputable def emTrueMixture : PMF (Fin 16 × Fin 16) :=
  emMixWeights.bind emTrueChannel

/-- Definitional equation for `emTrueMixture`. -/
lemma emTrueMixture_def : emTrueMixture = emMixWeights.bind emTrueChannel := by rfl

/-- Real probability formula
`(emTrueMixture n).toReal = (1/3) · bvbn[15](γ₀)(n) + (2/3) · bvbn[15](γ₁)(n)`. -/
theorem toReal_emTrueMixture_apply (n : Fin 16 × Fin 16) :
    (emTrueMixture n).toReal =
      (1 / 3 : ℝ) * (bivBinomialPMF 15 emTwoCoinZero n).toReal +
        (2 / 3 : ℝ) * (bivBinomialPMF 15 emTwoCoinOne n).toReal := by
  rw [emTrueMixture_def, toReal_bind_apply, Fin.sum_univ_two, emMixWeights_zero,
    emMixWeights_one, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  simp [emTrueChannel_def]

private lemma bivBinomialPMF_ne_zero_of_full_support (K : ℕ) {γ : PMF (Fin 2 × Fin 2)}
    (hγ : ∀ b : Fin 2 × Fin 2, γ b ≠ 0) (n : Fin (K + 1) × Fin (K + 1)) :
    bivBinomialPMF K γ n ≠ 0 := by
  let k : Fin 2 × Fin 2 → ℕ
    | (0, 0) => K - max n.1.1 n.2.1
    | (0, 1) => n.2.1 - min n.1.1 n.2.1
    | (1, 0) => n.1.1 - min n.1.1 n.2.1
    | (1, 1) => min n.1.1 n.2.1
  let φ : Multiset (Fin 2 × Fin 2) := (multisetEquivFun (Fin 2 × Fin 2)).symm k
  have hn1 : n.1.1 ≤ K := Nat.lt_succ_iff.mp n.1.2
  have hn2 : n.2.1 ≤ K := Nat.lt_succ_iff.mp n.2.2
  have hcard : φ.card = K := by
    rw [card_multisetEquivFun_symm, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, k, Fin.isValue]
    omega
  have hheads : marginalHeads φ = (n.1.1, n.2.1) := by
    rw [marginalHeads_eq_counts]
    simp only [φ, count_multisetEquivFun_symm]
    dsimp [k]
    ext <;> dsimp <;> omega
  have hmem : φ ∈ (multisetCardFinset (Fin 2 × Fin 2) K).filter
      (fun ψ ↦ marginalHeads ψ = (n.1.1, n.2.1)) :=
    Finset.mem_filter.mpr ⟨mem_multisetCardFinset.mpr hcard, hheads⟩
  have hcoeff_ne : (multisetCoeff φ : ℝ≥0∞) ≠ 0 := by
    have hmul := prod_factorial_mul_multisetCoeff φ
    have hne0 : multisetCoeff φ ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hmul
      exact (Nat.factorial_pos _).ne' hmul.symm
    exact Nat.cast_ne_zero.mpr hne0
  have hprod_ne : (∏ x : Fin 2 × Fin 2, γ x ^ φ.count x) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ ↦ pow_ne_zero _ (hγ x)
  have hterm_ne : multinomialPMF K γ φ ≠ 0 := by
    rw [multinomialPMF_apply, ite_eq_left hcard]
    exact mul_ne_zero hcoeff_ne hprod_ne
  rw [bivBinomialPMF_apply]
  have hle : multinomialPMF K γ φ ≤
      ∑ ψ ∈ (multisetCardFinset (Fin 2 × Fin 2) K).filter
        (fun ψ ↦ marginalHeads ψ = (n.1.1, n.2.1)), multinomialPMF K γ ψ :=
    Finset.single_le_sum (f := fun ψ ↦ multinomialPMF K γ ψ) (fun _ _ ↦ zero_le) hmem
  exact fun h0 ↦ hterm_ne (le_antisymm (h0 ▸ hle) zero_le)

/-- `emTrueMixture` has full support on `Fin 16 × Fin 16`. -/
theorem emTrueMixture_ne_zero (n : Fin 16 × Fin 16) : emTrueMixture n ≠ 0 := by
  have hb0 : bivBinomialPMF 15 emTwoCoinZero n ≠ 0 :=
    bivBinomialPMF_ne_zero_of_full_support 15 emTwoCoinZero_ne_zero n
  have hle : emMixWeights 0 * emTrueChannel 0 n ≤ emTrueMixture n := by
    rw [emTrueMixture_def, PMF.bind_apply, tsum_fintype]
    exact Finset.single_le_sum (f := fun i : Fin 2 ↦ emMixWeights i * emTrueChannel i n)
      (fun _ _ ↦ zero_le) (Finset.mem_univ (0 : Fin 2))
  have hterm : emMixWeights 0 * emTrueChannel 0 n ≠ 0 :=
    mul_ne_zero (emMixWeights_ne_zero 0) (by simpa [emTrueChannel_def] using hb0)
  exact fun h0 ↦ hterm (le_antisymm (h0 ▸ hle) zero_le)

/-- Full support of `emMixWeights.bind emTrueChannel` on `Fin 16 × Fin 16`. -/
lemma emMixWeights_bind_emTrueChannel_ne_zero (n : Fin 16 × Fin 16) :
    (emMixWeights.bind emTrueChannel) n ≠ 0 := by
  simpa [emTrueMixture_def] using emTrueMixture_ne_zero n

/-- Concrete certified EM fixed-point theorem: `(emMixWeights, emTrueChannel)` is an exact
fixed point of `bivBinomialEMStep 15` on `emTrueMixture`, attaining global minimum KL divergence
`0`. -/
theorem emTrueMixture_fixedPoint :
    ∃ (hnew : ∀ x : Fin 2, jeffreyUpdate emTrueChannel emMixWeights emTrueMixture
        emMixWeights_bind_emTrueChannel_ne_zero x ≠ 0)
      (hnn : ∀ x : Fin 2, ∀ b : Fin 2 × Fin 2,
        0 ≤ recoverTwoCoinWeights 15
          (doubleDagger emTrueChannel emMixWeights emTrueMixture
            emMixWeights_bind_emTrueChannel_ne_zero hnew x) b),
      bivBinomialEMStep 15 emMixWeights emTrueChannel emTrueMixture
          emMixWeights_bind_emTrueChannel_ne_zero hnew hnn = (emMixWeights, emTrueChannel) ∧
        pmfKL emTrueMixture (emMixWeights.bind emTrueChannel) = 0 := by
  rw [emTrueMixture_def]
  exact bivBinomialEMStep_fixedPoint (by omega : 1 ≤ 15) emMixWeights emTwoCoinFamily emTrueChannel
    rfl emMixWeights_ne_zero emMixWeights_bind_emTrueChannel_ne_zero

end Papers.arxiv_2512_04132
