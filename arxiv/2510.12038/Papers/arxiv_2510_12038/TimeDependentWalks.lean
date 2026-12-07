module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok
   Lam, "Feynman Formula for Discrete-time Quantum Walks", arXiv:2510.12038 (v2),
   https://arxiv.org/abs/2510.12038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12038.GeneralCoin
public import Papers.arxiv_2510_12038.InhomPoissonLimit
public import Papers.arxiv_2510_12038.SiteAngleWalks

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Time-Dependent Quantum Walks: Discrete-Time Feynman Formulae

This file formalizes the discrete-time Feynman formulae of Section 5.3 of `arXiv:2510.12038v2` for
time-inhomogeneous quantum walks on `ℓ²(ℤ × ℤˣ, ℂ)` (the hyperbolic scaling limit of Section 5.3.1
is formalized in `Papers.«arxiv-2510.12038».TimeDependentScaling`).

## Main declarations

* `Papers.«arxiv-2510.12038».timeInhomGeneralCoin`,
  `Papers.«arxiv-2510.12038».timeInhomGeneralQuantumWalk`,
  `Papers.«arxiv-2510.12038».timeInhomGeneralQuantumWalk_eq_tsum_fin`,
  `Papers.«arxiv-2510.12038».feynman_formula_timeInhom_generalCoin`,
  `Papers.«arxiv-2510.12038».exists_timeInhom_poisson_process`,
  `Papers.«arxiv-2510.12038».feynman_formula_timeInhom_generalCoin_forward_ne`: Section 5.3.1
  time-dependent general coin walk, Feynman series, reversed-index Poisson formula, canonical
  realization, and `n = 2` forward-index counterexample.
* `Papers.«arxiv-2510.12038».timeInhomSiteAngleCoin`,
  `Papers.«arxiv-2510.12038».timeInhomSiteAngleQuantumWalk`,
  `Papers.«arxiv-2510.12038».timeInhomSiteAngleQuantumWalk_eq_tsum_fin`,
  `Papers.«arxiv-2510.12038».IsTimeSiteAnglePoissonProcess`,
  `Papers.«arxiv-2510.12038».feynman_formula_timeInhom_siteAngleCoin`,
  `Papers.«arxiv-2510.12038».exists_timeSiteAngle_poisson_process`,
  `Papers.«arxiv-2510.12038».feynman_formula_timeInhom_siteAngleCoin_forward_ne`: Section 5.3.2
  time- and site-dependent rotation walk, conditional Poisson cylinder law, Feynman formula,
  canonical `Measure.infinitePi` realization, and `n = 2` forward-index counterexample.

## Source correspondence

Formalizes the discrete-time theorems in Section 5.3 (`\subsection{Time-dependent coins}`) of
`arXiv:2510.12038v2`:
* Section 5.3.1, Theorem (`Section5.tex` lines 217–232).
* Section 5.3.2, Theorem (`Section5.tex` lines 248–266).

## Formalization notes

1. In `Section5.tex` lines 226–228 and 257–261, `ψ_n = W_n ⋯ W_1 ψ_0` reverses step indices,
   requiring `n - 1 - j` (`n + 1 - j` in 1-based indexing) rather than `j`
   (`feynman_formula_timeInhom_generalCoin_forward_ne`,
   `feynman_formula_timeInhom_siteAngleCoin_forward_ne`).
2. In `Section5.tex` lines 222 and 253, Poisson laws require `θ : ℕ → ℝ≥0` and `Θ : ℕ → ℤ → ℝ≥0`.
-/

public section

open scoped NNReal ENNReal
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2510_12038

/-! ### Section 5.3.1 Theorem: Time-dependent, site-homogeneous general coins -/

/-- Time-dependent, site-homogeneous general `2 × 2` unitary coin
`exp(i φ_m) Z_{β_m} exp(i θ_m σ₁) Z_{α_m}` bundled in `Matrix.unitaryGroup ℤˣ ℂ`. -/
noncomputable def timeInhomGeneralCoin (φ : ℕ → ℝ) {β α : ℕ → ℂ} (hβ : ∀ m, ‖β m‖ = 1)
    (hα : ∀ m, ‖α m‖ = 1) (θ : ℕ → ℝ) : ℕ → ℤ → Matrix.unitaryGroup ℤˣ ℂ :=
  fun m _ ↦ generalCoinUnitary (φ m) (hβ m) (hα m) (θ m)

theorem timeInhomGeneralCoin_def (φ : ℕ → ℝ) {β α : ℕ → ℂ} (hβ : ∀ m, ‖β m‖ = 1)
    (hα : ∀ m, ‖α m‖ = 1) (θ : ℕ → ℝ) :
    timeInhomGeneralCoin φ hβ hα θ =
      fun m _ ↦ generalCoinUnitary (φ m) (hβ m) (hα m) (θ m) := by rfl

@[simp]
theorem timeInhomGeneralCoin_coe (φ : ℕ → ℝ) {β α : ℕ → ℂ} (hβ : ∀ m, ‖β m‖ = 1)
    (hα : ∀ m, ‖α m‖ = 1) (θ : ℕ → ℝ) (m : ℕ) (x : ℤ) :
    ((timeInhomGeneralCoin φ hβ hα θ m x : Matrix.unitaryGroup ℤˣ ℂ) : Matrix ℤˣ ℤˣ ℂ) =
      generalCoin (φ m) (β m) (α m) (θ m) := by
  rw [timeInhomGeneralCoin_def, generalCoinUnitary_coe]

/-- The `n`-step discrete-time quantum walk with time-dependent general unitary coins
`timeInhomGeneralCoin φ hβ hα θ`. -/
noncomputable def timeInhomGeneralQuantumWalk (φ : ℕ → ℝ) {β α : ℕ → ℂ} (hβ : ∀ m, ‖β m‖ = 1)
    (hα : ∀ m, ‖α m‖ = 1) (θ : ℕ → ℝ) (ψ₀ : StateSpace) (n : ℕ) : StateSpace :=
  timeInhomQuantumWalk (timeInhomGeneralCoin φ hβ hα θ) ψ₀ n

theorem timeInhomGeneralQuantumWalk_def (φ : ℕ → ℝ) {β α : ℕ → ℂ} (hβ : ∀ m, ‖β m‖ = 1)
    (hα : ∀ m, ‖α m‖ = 1) (θ : ℕ → ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    timeInhomGeneralQuantumWalk φ hβ hα θ ψ₀ n =
      timeInhomQuantumWalk (timeInhomGeneralCoin φ hβ hα θ) ψ₀ n := by rfl

@[simp]
theorem timeInhomGeneralQuantumWalk_zero (φ : ℕ → ℝ) {β α : ℕ → ℂ} (hβ : ∀ m, ‖β m‖ = 1)
    (hα : ∀ m, ‖α m‖ = 1) (θ : ℕ → ℝ) (ψ₀ : StateSpace) :
    timeInhomGeneralQuantumWalk φ hβ hα θ ψ₀ 0 = ψ₀ := by
  rw [timeInhomGeneralQuantumWalk_def, timeInhomQuantumWalk_zero]

@[simp]
theorem timeInhomGeneralQuantumWalk_succ (φ : ℕ → ℝ) {β α : ℕ → ℂ} (hβ : ∀ m, ‖β m‖ = 1)
    (hα : ∀ m, ‖α m‖ = 1) (θ : ℕ → ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    timeInhomGeneralQuantumWalk φ hβ hα θ ψ₀ (n + 1) =
      walkOp (timeInhomGeneralCoin φ hβ hα θ n)
        (timeInhomGeneralQuantumWalk φ hβ hα θ ψ₀ n) := by
  rw [timeInhomGeneralQuantumWalk_def, timeInhomQuantumWalk_succ]; rfl

@[simp]
theorem norm_timeInhomGeneralQuantumWalk (φ : ℕ → ℝ) {β α : ℕ → ℂ} (hβ : ∀ m, ‖β m‖ = 1)
    (hα : ∀ m, ‖α m‖ = 1) (θ : ℕ → ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    ‖timeInhomGeneralQuantumWalk φ hβ hα θ ψ₀ n‖ = ‖ψ₀‖ :=
  norm_timeInhomQuantumWalk (timeInhomGeneralCoin φ hβ hα θ) ψ₀ n

private lemma memℓp_chiralityTwist {a : ℂ} (ha : ‖a‖ = 1) (ψ : StateSpace) :
    Memℓp (fun p : ℤ × ℤˣ ↦ a ^ (p.2 : ℤ) * ψ p) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine (summable_norm_sq_state ψ).congr fun p ↦ ?_
  rw [norm_mul, norm_zpow, ha, one_zpow, one_mul]

private noncomputable def chiralityTwist {a : ℂ} (ha : ‖a‖ = 1) (ψ : StateSpace) : StateSpace :=
  ⟨fun p ↦ a ^ (p.2 : ℤ) * ψ p, memℓp_chiralityTwist ha ψ⟩

private lemma walkOp_timeInhomGeneralCoin_apply (φ : ℕ → ℝ) {β α : ℕ → ℂ} (hβ : ∀ m, ‖β m‖ = 1)
    (hα : ∀ m, ‖α m‖ = 1) (θ : ℕ → ℝ) (m : ℕ) (ψ : StateSpace) (x : ℤ) (z : ℤˣ) :
    walkOp (timeInhomGeneralCoin φ hβ hα θ m) ψ (x, z) =
      Complex.exp (Complex.I * (φ m : ℂ)) * (β m) ^ (z : ℤ) *
        rotWalkOp (θ m) (chiralityTwist (hα m) ψ) (x, z) := by
  rw [walkOp_apply, rotWalkOp_def, homWalkOp_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by simp [chiralityTwist, mul_assoc]

private lemma summable_norm_timeInhomGeneralTerm {β α : ℕ → ℂ} (hβ : ∀ m, ‖β m‖ = 1)
    (hα : ∀ m, ‖α m‖ = 1) (θ : ℕ → ℝ) (ψ₀ : StateSpace) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    Summable fun k : Fin n → ℕ ↦
      ‖(∏ j : Fin n,
          ((Complex.I * θ (n - 1 - j.1) : ℂ) ^ k j / (Nat.factorial (k j) : ℂ)) *
            (β (n - 1 - j.1)) ^ (pathZ z (extendFinTuple k) j.1 : ℤ) *
            (α (n - 1 - j.1)) ^ (pathZ z (extendFinTuple k) (j.1 + 1) : ℤ)) *
        ψ₀ (pathXFin x z k, pathZFin z k)‖ := by
  let M : ℝ := ∑ r ∈ Finset.range n, |θ r|
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_expSeries_prod M n).mul_left ‖ψ₀‖)
  rw [norm_mul, norm_prod, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  have hprod : (∏ j : Fin n, ‖((Complex.I * θ (n - 1 - j.1) : ℂ) ^ k j /
      (Nat.factorial (k j) : ℂ)) * (β (n - 1 - j.1)) ^ (pathZ z (extendFinTuple k) j.1 : ℤ) *
      (α (n - 1 - j.1)) ^ (pathZ z (extendFinTuple k) (j.1 + 1) : ℤ)‖) ≤
      ∏ j : Fin n, (M ^ k j / (Nat.factorial (k j) : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    simp_rw [norm_mul, norm_zpow, hα _, hβ _, one_zpow, mul_one]
    rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast]
    have hθ_le : |θ (n - 1 - j.1)| ≤ M := Finset.single_le_sum
      (fun (_ : ℕ) _ ↦ (abs_nonneg _ : (0 : ℝ) ≤ _)) (Finset.mem_range.mpr (by omega))
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hθ_le (k j))
      (Nat.cast_nonneg _)
  exact (mul_le_mul hprod (norm_apply_le_norm_state ψ₀ _) (norm_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ by positivity)).trans_eq (mul_comm _ _)

/-- `n`-step Feynman-path series expansion for `timeInhomGeneralQuantumWalk` with reversed coin
indices `n - 1 - j`. -/
theorem timeInhomGeneralQuantumWalk_eq_tsum_fin (φ : ℕ → ℝ) {β α : ℕ → ℂ} (hβ : ∀ m, ‖β m‖ = 1)
    (hα : ∀ m, ‖α m‖ = 1) (θ : ℕ → ℝ) (ψ₀ : StateSpace) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    timeInhomGeneralQuantumWalk φ hβ hα θ ψ₀ n (x, z) =
      Complex.exp (Complex.I * ∑ j ∈ Finset.range n, (φ j : ℂ)) *
        ∑' k : Fin n → ℕ,
          (∏ j : Fin n,
            ((Complex.I * θ (n - 1 - j.1) : ℂ) ^ k j / (Nat.factorial (k j) : ℂ)) *
              (β (n - 1 - j.1)) ^ (pathZ z (extendFinTuple k) j.1 : ℤ) *
              (α (n - 1 - j.1)) ^ (pathZ z (extendFinTuple k) (j.1 + 1) : ℤ)) *
            ψ₀ (pathXFin x z k, pathZFin z k) := by
  induction n generalizing x z with
  | zero => rw [timeInhomGeneralQuantumWalk_zero, tsum_fintype]; simp
  | succ n ih =>
    rw [timeInhomGeneralQuantumWalk_succ, walkOp_timeInhomGeneralCoin_apply,
      rotWalkOp_apply_eq_tsum]
    simp_rw [show ∀ (k₀ : ℕ), chiralityTwist (hα n)
      (timeInhomGeneralQuantumWalk φ hβ hα θ ψ₀ n) (x - (z : ℤ), (-1 : ℤˣ) ^ k₀ * z) =
      (α n) ^ (((-1 : ℤˣ) ^ k₀ * z : ℤˣ) : ℤ) *
        timeInhomGeneralQuantumWalk φ hβ hα θ ψ₀ n (x - (z : ℤ), (-1 : ℤˣ) ^ k₀ * z)
      from fun _ ↦ rfl, ih]
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) := Fin.consEquiv fun _ ↦ ℕ
    let term : (m : ℕ) → ℤ → ℤˣ → (Fin m → ℕ) → ℂ := fun m x' z' k ↦
      (∏ j : Fin m,
        ((Complex.I * θ (m - 1 - j.1) : ℂ) ^ k j / (Nat.factorial (k j) : ℂ)) *
          (β (m - 1 - j.1)) ^ (pathZ z' (extendFinTuple k) j.1 : ℤ) *
          (α (m - 1 - j.1)) ^ (pathZ z' (extendFinTuple k) (j.1 + 1) : ℤ)) *
        ψ₀ (pathXFin x' z' k, pathZFin z' k)
    have hsum' : Summable fun p : ℕ × (Fin n → ℕ) ↦ term (n + 1) x z (e p) :=
      e.summable_iff.mpr (summable_norm_timeInhomGeneralTerm hβ hα θ ψ₀ (n + 1) x z).of_norm
    have hstep (k₀ : ℕ) (k : Fin n → ℕ) :
        (((Complex.I * θ n : ℂ) ^ k₀ / (Nat.factorial k₀ : ℂ)) *
          (β n) ^ (z : ℤ) * (α n) ^ (((-1 : ℤˣ) ^ k₀ * z : ℤˣ) : ℤ)) *
          term n (x - (z : ℤ)) ((-1 : ℤˣ) ^ k₀ * z) k = term (n + 1) x z (e (k₀, k)) := by
      have he : e (k₀, k) = Fin.cons k₀ k := rfl
      dsimp only [term]
      rw [he, pathXFin_cons, pathZFin_cons, Fin.prod_univ_succ]
      have hz0 : pathZ z (extendFinTuple (Fin.cons k₀ k)) 0 = z := pathZ_zero _ _
      have hz1 : pathZ z (extendFinTuple (Fin.cons k₀ k)) 1 = (-1 : ℤˣ) ^ k₀ * z := by
        simpa using pathZ_extendFinTuple_cons z k₀ k 0
      have hprod_eq :
          (∏ j : Fin n,
            ((Complex.I * θ (n - 1 - j.1) : ℂ) ^ k j / (Nat.factorial (k j) : ℂ)) *
              (β (n - 1 - j.1)) ^ (pathZ ((-1 : ℤˣ) ^ k₀ * z) (extendFinTuple k) j.1 : ℤ) *
              (α (n - 1 - j.1)) ^
                (pathZ ((-1 : ℤˣ) ^ k₀ * z) (extendFinTuple k) (j.1 + 1) : ℤ)) =
          ∏ j : Fin n,
            ((Complex.I * θ (n + 1 - 1 - (j.succ : Fin (n + 1)).1) : ℂ) ^
                (Fin.cons (α := fun _ ↦ ℕ) k₀ k j.succ) /
                (Nat.factorial (Fin.cons (α := fun _ ↦ ℕ) k₀ k j.succ) : ℂ)) *
              (β (n + 1 - 1 - (j.succ : Fin (n + 1)).1)) ^
                (pathZ z (extendFinTuple (Fin.cons k₀ k)) (j.succ : Fin (n + 1)).1 : ℤ) *
              (α (n + 1 - 1 - (j.succ : Fin (n + 1)).1)) ^
                (pathZ z (extendFinTuple (Fin.cons k₀ k))
                  ((j.succ : Fin (n + 1)).1 + 1) : ℤ) :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [Fin.val_succ, show n + 1 - 1 - (j.1 + 1) = n - 1 - j.1 by omega,
            pathZ_extendFinTuple_cons z k₀ k j.1, pathZ_extendFinTuple_cons z k₀ k (j.1 + 1),
            Fin.cons_succ (α := fun _ ↦ ℕ)]
      rw [← hprod_eq]
      simp only [Fin.val_zero, zero_add, Nat.add_sub_cancel, Nat.sub_zero, Fin.cons_zero]
        at hz0 hz1 ⊢
      rw [hz0, hz1]; ring
    have hexp_sum :
        Complex.exp (Complex.I * (φ n : ℂ)) *
          Complex.exp (Complex.I * ∑ j ∈ Finset.range n, (φ j : ℂ)) =
        Complex.exp (Complex.I * ∑ j ∈ Finset.range (n + 1), (φ j : ℂ)) := by
      rw [← Complex.exp_add, Finset.sum_range_succ]; congr 1; ring
    have hpull (k₀ : ℕ) :
        (β n) ^ (z : ℤ) * (((Complex.I * θ n : ℂ) ^ k₀ / (Nat.factorial k₀ : ℂ)) *
          ((α n) ^ (((-1 : ℤˣ) ^ k₀ * z : ℤˣ) : ℤ) *
            (Complex.exp (Complex.I * ∑ j ∈ Finset.range n, (φ j : ℂ)) *
              ∑' k : Fin n → ℕ, term n (x - (z : ℤ)) ((-1 : ℤˣ) ^ k₀ * z) k))) =
        Complex.exp (Complex.I * ∑ j ∈ Finset.range n, (φ j : ℂ)) *
          ((((Complex.I * θ n : ℂ) ^ k₀ / (Nat.factorial k₀ : ℂ)) * (β n) ^ (z : ℤ) *
            (α n) ^ (((-1 : ℤˣ) ^ k₀ * z : ℤˣ) : ℤ)) *
            ∑' k : Fin n → ℕ, term n (x - (z : ℤ)) ((-1 : ℤˣ) ^ k₀ * z) k) := by ring
    rw [mul_assoc, ← tsum_mul_left, show (∑' k₀ : ℕ, _) =
      ∑' k₀ : ℕ, Complex.exp (Complex.I * ∑ j ∈ Finset.range n, (φ j : ℂ)) *
        ((((Complex.I * θ n : ℂ) ^ k₀ / (Nat.factorial k₀ : ℂ)) * (β n) ^ (z : ℤ) *
          (α n) ^ (((-1 : ℤˣ) ^ k₀ * z : ℤˣ) : ℤ)) *
          ∑' k : Fin n → ℕ, term n (x - (z : ℤ)) ((-1 : ℤˣ) ^ k₀ * z) k) from
      tsum_congr fun k₀ ↦ by simpa only [term] using hpull k₀,
      tsum_mul_left, ← mul_assoc, hexp_sum]
    congr 1
    rw [← e.tsum_eq, hsum'.tsum_prod' fun k₀ ↦
      ((summable_norm_timeInhomGeneralTerm hβ hα θ ψ₀ n (x - (z : ℤ))
        ((-1 : ℤˣ) ^ k₀ * z)).of_norm.mul_left _).congr (hstep k₀)]
    exact tsum_congr fun k₀ ↦ by rw [← tsum_mul_left]; exact tsum_congr (hstep k₀)

/-- Feynman formula for the time-dependent, site-homogeneous general unitary coin walk:
independent Poisson increments `N j ~ Poi(θ (n - 1 - j))` for `j < n`. -/
theorem feynman_formula_timeInhom_generalCoin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (φ : ℕ → ℝ) {β α : ℕ → ℂ} (hβ : ∀ m, ‖β m‖ = 1)
    (hα : ∀ m, ‖α m‖ = 1) (θ : ℕ → ℝ≥0) (n : ℕ) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun (fun j : Fin n ↦ N j.1) P)
    (hLaw : ∀ j : Fin n, HasLaw (N j.1) (poissonMeasure (θ (n - 1 - j.1))) P)
    (ψ₀ : StateSpace) (x : ℤ) (z : ℤˣ) :
    timeInhomGeneralQuantumWalk φ hβ hα (fun m ↦ (θ m : ℝ)) ψ₀ n (x, z) =
      Complex.exp (Complex.I * ∑ j ∈ Finset.range n, (φ j : ℂ) +
          ∑ j ∈ Finset.range n, ((θ j : ℝ) : ℂ)) *
        ∫ ω, Complex.I ^ (maState N n ω).val *
          (∏ j ∈ Finset.range n, (α (n - 1 - j)) ^ (maDir N z (j + 1) ω : ℤ)) *
          (∏ j ∈ Finset.range n, (β (n - 1 - j)) ^ (maDir N z j ω : ℤ)) *
          ψ₀ (maPos N x z n ω, maDir N z n ω) ∂P := by
  let G : (Fin n → ℕ) → ℂ := fun k ↦
    Complex.I ^ (∑ j : Fin n, k j) *
      (∏ j : Fin n, (α (n - 1 - j.1)) ^ (pathZ z (extendFinTuple k) (j.1 + 1) : ℤ)) *
      (∏ j : Fin n, (β (n - 1 - j.1)) ^ (pathZ z (extendFinTuple k) j.1 : ℤ)) *
      ψ₀ (pathXFin x z k, pathZFin z k)
  let tupleMap : Ω → (Fin n → ℕ) := fun ω j ↦ N j.1 ω
  have hcomp (ω : Ω) :
      Complex.I ^ (maState N n ω).val *
        (∏ j ∈ Finset.range n, (α (n - 1 - j)) ^ (maDir N z (j + 1) ω : ℤ)) *
        (∏ j ∈ Finset.range n, (β (n - 1 - j)) ^ (maDir N z j ω : ℤ)) *
        ψ₀ (maPos N x z n ω, maDir N z n ω) = G (tupleMap ω) := by
    dsimp only [G, tupleMap]
    have hsum : ∑ j ∈ Finset.range n, N j ω = ∑ j : Fin n, N j.1 ω :=
      (Fin.sum_univ_eq_sum_range (fun j ↦ N j ω) n).symm
    rw [maState_def, hsum, complex_I_pow_zmod4,
      maDir_eq_neg_one_pow_sum, hsum, ← pathZFin_def,
      maPos_eq_pathX_extendFinTuple N x z le_rfl ω, pathX_extendFinTuple_eq_pathXFin,
      ← Fin.prod_univ_eq_prod_range (fun j ↦ (α (n - 1 - j)) ^ (maDir N z (j + 1) ω : ℤ)),
      ← Fin.prod_univ_eq_prod_range (fun j ↦ (β (n - 1 - j)) ^ (maDir N z j ω : ℤ))]
    congr 2
    · congr 1; exact Finset.prod_congr rfl fun j _ ↦ by
        rw [maDir_eq_pathZ_extendFinTuple N z (Nat.succ_le_of_lt j.2) ω]
    · exact Finset.prod_congr rfl fun j _ ↦ by
        rw [maDir_eq_pathZ_extendFinTuple N z (le_of_lt j.2) ω]
  have hlaw : HasLaw tupleMap (Measure.pi fun j : Fin n ↦ poissonMeasure (θ (n - 1 - j.1))) P :=
    hInd.hasLaw_pi hLaw
  have hint_G : Integrable G (Measure.pi fun j : Fin n ↦ poissonMeasure (θ (n - 1 - j.1))) := by
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable ‖ψ₀‖
      (Eventually.of_forall fun k ↦ ?_)
    have hna : ‖∏ j : Fin n, (α (n - 1 - j.1)) ^
        (pathZ z (extendFinTuple k) (j.1 + 1) : ℤ)‖ = 1 := by
      rw [norm_prod]; exact Finset.prod_eq_one fun j _ ↦ by rw [norm_zpow, hα _, one_zpow]
    have hnb : ‖∏ j : Fin n, (β (n - 1 - j.1)) ^
        (pathZ z (extendFinTuple k) j.1 : ℤ)‖ = 1 := by
      rw [norm_prod]; exact Finset.prod_eq_one fun j _ ↦ by rw [norm_zpow, hβ _, one_zpow]
    simp only [G, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, hna, hnb, mul_one]
    exact norm_apply_le_norm_state ψ₀ _
  have hcomp' :
      (fun ω ↦ Complex.I ^ (maState N n ω).val *
        (∏ j ∈ Finset.range n, (α (n - 1 - j)) ^ (maDir N z (j + 1) ω : ℤ)) *
        (∏ j ∈ Finset.range n, (β (n - 1 - j)) ^ (maDir N z j ω : ℤ)) *
        ψ₀ (maPos N x z n ω, maDir N z n ω)) = G ∘ tupleMap := funext hcomp
  rw [hcomp', hlaw.integral_comp hint_G.aestronglyMeasurable, integral_countable hint_G,
    Complex.exp_add, mul_assoc, ← tsum_mul_left, timeInhomGeneralQuantumWalk_eq_tsum_fin]
  congr 1; refine tsum_congr fun k ↦ ?_
  have hmeas : (Measure.pi fun j : Fin n ↦ poissonMeasure (θ (n - 1 - j.1))).real {k} =
      ∏ j : Fin n, (Real.exp (-(θ (n - 1 - j.1) : ℝ)) *
        (θ (n - 1 - j.1) : ℝ) ^ k j / (Nat.factorial (k j) : ℝ)) := by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← measureReal_def, poissonMeasure_real_singleton]
  have hsum_neg : (-(∑ j : Fin n, ((θ (n - 1 - j.1) : ℝ) : ℂ))) =
      -(∑ j ∈ Finset.range n, ((θ j : ℝ) : ℂ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((θ (n - 1 - j) : ℝ) : ℂ)) n,
      Finset.sum_range_reflect (fun j ↦ ((θ j : ℝ) : ℂ)) n]
  have hprod_exp :
      ((∏ j : Fin n, (Real.exp (-(θ (n - 1 - j.1) : ℝ)) *
          (θ (n - 1 - j.1) : ℝ) ^ k j / (Nat.factorial (k j) : ℝ)) : ℝ) : ℂ) =
        Complex.exp (-(∑ j ∈ Finset.range n, ((θ j : ℝ) : ℂ))) *
          ∏ j : Fin n, (((θ (n - 1 - j.1) : ℝ) : ℂ) ^ k j / (Nat.factorial (k j) : ℂ)) := by
    push_cast; simp_rw [mul_div_assoc]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, Finset.sum_neg_distrib, hsum_neg]
  have hcancel : Complex.exp (∑ j ∈ Finset.range n, ((θ j : ℝ) : ℂ)) *
      Complex.exp (-(∑ j ∈ Finset.range n, ((θ j : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [Complex.real_smul, hmeas, hprod_exp]
  simp_rw [mul_pow, mul_div_assoc, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  dsimp only [G]
  have hgoal_eq :
      (Complex.I ^ (∑ j : Fin n, k j) *
          (∏ j : Fin n,
            ((θ (n - 1 - j.1) : ℝ) : ℂ) ^ k j / (Nat.factorial (k j) : ℂ))) *
        (∏ j : Fin n, (β (n - 1 - j.1)) ^ (pathZ z (extendFinTuple k) j.1 : ℤ)) *
        (∏ j : Fin n, (α (n - 1 - j.1)) ^ (pathZ z (extendFinTuple k) (j.1 + 1) : ℤ)) *
        ψ₀ (pathXFin x z k, pathZFin z k) =
      Complex.exp (∑ j ∈ Finset.range n, ((θ j : ℝ) : ℂ)) *
        ((Complex.exp (-(∑ j ∈ Finset.range n, ((θ j : ℝ) : ℂ))) *
            ∏ j : Fin n,
              ((θ (n - 1 - j.1) : ℝ) : ℂ) ^ k j / (Nat.factorial (k j) : ℂ)) *
          (Complex.I ^ (∑ j : Fin n, k j) *
            (∏ j : Fin n, (α (n - 1 - j.1)) ^ (pathZ z (extendFinTuple k) (j.1 + 1) : ℤ)) *
            (∏ j : Fin n, (β (n - 1 - j.1)) ^ (pathZ z (extendFinTuple k) j.1 : ℤ)) *
            ψ₀ (pathXFin x z k, pathZFin z k))) := by
    calc
      (Complex.I ^ (∑ j : Fin n, k j) *
            (∏ j : Fin n,
              ((θ (n - 1 - j.1) : ℝ) : ℂ) ^ k j / (Nat.factorial (k j) : ℂ))) *
          (∏ j : Fin n, (β (n - 1 - j.1)) ^ (pathZ z (extendFinTuple k) j.1 : ℤ)) *
          (∏ j : Fin n, (α (n - 1 - j.1)) ^ (pathZ z (extendFinTuple k) (j.1 + 1) : ℤ)) *
          ψ₀ (pathXFin x z k, pathZFin z k)
        = (Complex.exp (∑ j ∈ Finset.range n, ((θ j : ℝ) : ℂ)) *
              Complex.exp (-(∑ j ∈ Finset.range n, ((θ j : ℝ) : ℂ)))) *
            ((Complex.I ^ (∑ j : Fin n, k j) *
                (∏ j : Fin n,
                  ((θ (n - 1 - j.1) : ℝ) : ℂ) ^ k j / (Nat.factorial (k j) : ℂ))) *
              (∏ j : Fin n, (β (n - 1 - j.1)) ^ (pathZ z (extendFinTuple k) j.1 : ℤ)) *
              (∏ j : Fin n, (α (n - 1 - j.1)) ^ (pathZ z (extendFinTuple k) (j.1 + 1) : ℤ)) *
              ψ₀ (pathXFin x z k, pathZFin z k)) := by rw [hcancel, one_mul]
      _ = Complex.exp (∑ j ∈ Finset.range n, ((θ j : ℝ) : ℂ)) *
            ((Complex.exp (-(∑ j ∈ Finset.range n, ((θ j : ℝ) : ℂ))) *
                ∏ j : Fin n,
                  ((θ (n - 1 - j.1) : ℝ) : ℂ) ^ k j / (Nat.factorial (k j) : ℂ)) *
              (Complex.I ^ (∑ j : Fin n, k j) *
                (∏ j : Fin n, (α (n - 1 - j.1)) ^ (pathZ z (extendFinTuple k) (j.1 + 1) : ℤ)) *
                (∏ j : Fin n, (β (n - 1 - j.1)) ^ (pathZ z (extendFinTuple k) j.1 : ℤ)) *
                ψ₀ (pathXFin x z k, pathZFin z k))) := by ring
  exact hgoal_eq

/-- Non-vacuity realization: for any rate profile `θ : ℕ → ℝ≥0`, `Measure.infinitePi` carries a
sequence of independent `N j ~ Poi(θ j)` random variables. -/
theorem exists_timeInhom_poisson_process (θ : ℕ → ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : ℕ → Ω → ℕ), iIndepFun N P ∧ ∀ j, HasLaw (N j) (poissonMeasure (θ j)) P := by
  refine ⟨ℕ → ℕ, inferInstance, Measure.infinitePi (fun j : ℕ ↦ poissonMeasure (θ j)),
    inferInstance, fun j ω ↦ ω j, ?_,
    fun j ↦ (measurePreserving_eval_infinitePi (fun j : ℕ ↦ poissonMeasure (θ j)) j).hasLaw⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), Measure.map_id']
  exact congr_arg Measure.infinitePi <| funext fun j ↦
    (measurePreserving_eval_infinitePi (fun j : ℕ ↦ poissonMeasure (θ j)) j).map_eq.symm

private lemma two_step_rot_basisVec (a : ℕ → ℝ) :
    timeInhomQuantumWalk (fun m _ ↦ rotationCoinUnitary (a m)) (basisVec 0 1) 2 (0, -1) =
      Complex.I * (Real.sin (a 1) : ℂ) * (Real.cos (a 0) : ℂ) := by
  have h1 : ∀ y w, timeInhomQuantumWalk (fun m _ ↦ rotationCoinUnitary (a m))
      (basisVec 0 1) 1 (y, w) =
      (Real.cos (a 0) : ℂ) * basisVec 0 1 (y - (w : ℤ), w) +
        Complex.I * (Real.sin (a 0) : ℂ) * basisVec 0 1 (y - (w : ℤ), -w) := fun y w ↦ by
    rw [timeInhomQuantumWalk_succ, timeInhomQuantumWalk_zero, walkOp_apply, sum_unitsInt]
    rcases unitsInt_cases w with rfl | rfl <;> simp [rotationCoin_apply]
  rw [timeInhomQuantumWalk_succ, walkOp_apply, sum_unitsInt, h1, h1]
  simp [rotationCoin_apply]

/-- Concrete `n = 2` counterexample showing forward time-indexing `N_j ~ Poi(θ_j)` disagrees with
`timeInhomGeneralQuantumWalk` (`θ 0 = π / 4`, `θ 1 = π / 2`, `φ = 0`, `α = β = 1`). -/
theorem feynman_formula_timeInhom_generalCoin_forward_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (N : ℕ → Ω → ℕ) :
    let θ : ℕ → ℝ≥0 := fun m ↦ if m = 0 then ⟨Real.pi / 4, by positivity⟩
      else ⟨Real.pi / 2, by positivity⟩
    iIndepFun (fun j : Fin 2 ↦ N j.1) P →
    (∀ j : Fin 2, HasLaw (N j.1) (poissonMeasure (θ j.1)) P) →
    timeInhomGeneralQuantumWalk (fun _ ↦ 0) (fun _ ↦ (norm_one : ‖(1 : ℂ)‖ = 1))
        (fun _ ↦ (norm_one : ‖(1 : ℂ)‖ = 1)) (fun m ↦ (θ m : ℝ)) (basisVec 0 1) 2 (0, -1) ≠
      Complex.exp (Complex.I * ∑ _j ∈ Finset.range 2, (0 : ℂ) +
          ∑ j ∈ Finset.range 2, ((θ j : ℝ) : ℂ)) *
        ∫ ω, Complex.I ^ (maState N 2 ω).val *
          (∏ j ∈ Finset.range 2, (1 : ℂ) ^ (maDir N (-1) (j + 1) ω : ℤ)) *
          (∏ j ∈ Finset.range 2, (1 : ℂ) ^ (maDir N (-1) j ω : ℤ)) *
          basisVec 0 1 (maPos N 0 (-1) 2 ω, maDir N (-1) 2 ω) ∂P := by
  intro θ hInd hLaw
  let θ_rev : ℕ → ℝ≥0 := fun m ↦ θ (1 - m)
  have hLaw_rev : ∀ j : Fin 2, HasLaw (N j.1) (poissonMeasure (θ_rev (2 - 1 - j.1))) P := fun j ↦ by
    have hij : 1 - (2 - 1 - j.1) = j.1 := by omega
    simpa only [θ_rev, hij] using hLaw j
  have hfeyn := feynman_formula_timeInhom_generalCoin (fun _ ↦ 0)
    (fun _ ↦ (norm_one : ‖(1 : ℂ)‖ = 1)) (fun _ ↦ (norm_one : ‖(1 : ℂ)‖ = 1))
    θ_rev 2 N hInd hLaw_rev (basisVec 0 1) 0 (-1)
  simp only [Complex.ofReal_zero] at hfeyn
  have hsum_eq : ∑ j ∈ Finset.range 2, ((θ_rev j : ℝ) : ℂ) =
      ∑ j ∈ Finset.range 2, ((θ j : ℝ) : ℂ) := by
    simp [θ_rev, Finset.sum_range_succ, add_comm]
  have hwalk_eq : ∀ (a : ℕ → ℝ),
      timeInhomGeneralQuantumWalk (fun _ ↦ 0) (fun _ ↦ (norm_one : ‖(1 : ℂ)‖ = 1))
        (fun _ ↦ (norm_one : ‖(1 : ℂ)‖ = 1)) a (basisVec 0 1) 2 (0, -1) =
      timeInhomQuantumWalk (fun m _ ↦ rotationCoinUnitary (a m)) (basisVec 0 1) 2 (0, -1) := by
    intro a
    have hcoin : timeInhomGeneralCoin (fun _ ↦ 0) (fun _ ↦ (norm_one : ‖(1 : ℂ)‖ = 1))
        (fun _ ↦ (norm_one : ‖(1 : ℂ)‖ = 1)) a = fun m _ ↦ rotationCoinUnitary (a m) := by
      ext m x z w; simp [timeInhomGeneralCoin_coe]
    rw [timeInhomGeneralQuantumWalk_def, hcoin]
  rw [← hsum_eq, ← hfeyn, hwalk_eq, hwalk_eq, two_step_rot_basisVec, two_step_rot_basisVec]
  have h0 : (θ 0 : ℝ) = Real.pi / 4 := rfl
  have h1 : (θ 1 : ℝ) = Real.pi / 2 := rfl
  rw [h0, h1, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.cos_pi_div_two]
  simp

/-! ### Section 5.3.2 Theorem: Time-dependent, site-inhomogeneous coins -/

/-- Time- and site-dependent rotation coin `exp(i Θ_m(x) σ₁)` bundled in
`Matrix.unitaryGroup ℤˣ ℂ`. -/
noncomputable def timeInhomSiteAngleCoin (Θ : ℕ → ℤ → ℝ) :
    ℕ → ℤ → Matrix.unitaryGroup ℤˣ ℂ :=
  fun m x ↦ siteAngleCoin (Θ m) x

theorem timeInhomSiteAngleCoin_def (Θ : ℕ → ℤ → ℝ) :
    timeInhomSiteAngleCoin Θ = fun m x ↦ siteAngleCoin (Θ m) x := by rfl

@[simp]
theorem timeInhomSiteAngleCoin_coe (Θ : ℕ → ℤ → ℝ) (m : ℕ) (x : ℤ) :
    ((timeInhomSiteAngleCoin Θ m x : Matrix.unitaryGroup ℤˣ ℂ) : Matrix ℤˣ ℤˣ ℂ) =
      rotationCoin (Θ m x) := by
  rw [timeInhomSiteAngleCoin_def, siteAngleCoin_coe]

/-- The `n`-step discrete-time quantum walk with time- and site-dependent rotation coin
`timeInhomSiteAngleCoin Θ`. -/
noncomputable def timeInhomSiteAngleQuantumWalk (Θ : ℕ → ℤ → ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    StateSpace :=
  timeInhomQuantumWalk (timeInhomSiteAngleCoin Θ) ψ₀ n

theorem timeInhomSiteAngleQuantumWalk_def (Θ : ℕ → ℤ → ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    timeInhomSiteAngleQuantumWalk Θ ψ₀ n =
      timeInhomQuantumWalk (timeInhomSiteAngleCoin Θ) ψ₀ n := by rfl

@[simp]
theorem timeInhomSiteAngleQuantumWalk_zero (Θ : ℕ → ℤ → ℝ) (ψ₀ : StateSpace) :
    timeInhomSiteAngleQuantumWalk Θ ψ₀ 0 = ψ₀ := by
  rw [timeInhomSiteAngleQuantumWalk_def, timeInhomQuantumWalk_zero]

@[simp]
theorem timeInhomSiteAngleQuantumWalk_succ (Θ : ℕ → ℤ → ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    timeInhomSiteAngleQuantumWalk Θ ψ₀ (n + 1) =
      walkOp (timeInhomSiteAngleCoin Θ n) (timeInhomSiteAngleQuantumWalk Θ ψ₀ n) := by
  rw [timeInhomSiteAngleQuantumWalk_def, timeInhomQuantumWalk_succ]; rfl

@[simp]
theorem norm_timeInhomSiteAngleQuantumWalk (Θ : ℕ → ℤ → ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    ‖timeInhomSiteAngleQuantumWalk Θ ψ₀ n‖ = ‖ψ₀‖ :=
  norm_timeInhomQuantumWalk (timeInhomSiteAngleCoin Θ) ψ₀ n

private lemma walkOp_timeInhomSiteAngleCoin_apply (Θ : ℕ → ℤ → ℝ) (m : ℕ) (ψ : StateSpace)
    (x : ℤ) (z : ℤˣ) :
    walkOp (timeInhomSiteAngleCoin Θ m) ψ (x, z) = rotWalkOp (Θ m (x - (z : ℤ))) ψ (x, z) := by
  rw [walkOp_apply, rotWalkOp_def, homWalkOp_apply, timeInhomSiteAngleCoin_coe,
    rotationCoinUnitary_coe]

private lemma summable_norm_timeInhomSiteAngleTerm (Θ : ℕ → ℤ → ℝ) (ψ₀ : StateSpace)
    (n : ℕ) (x : ℤ) (z : ℤˣ) :
    Summable fun k : Fin n → ℕ ↦
      ‖(∏ j : Fin n,
          ((Complex.I * Θ (n - 1 - j.1) (pathX x z (extendFinTuple k) (j.1 + 1)) : ℂ) ^ k j /
            (Nat.factorial (k j) : ℂ))) *
        ψ₀ (pathXFin x z k, pathZFin z k)‖ := by
  let M : ℝ := ∑ m ∈ Finset.range n, ∑ y ∈ Finset.Icc (x - (n : ℤ)) (x + (n : ℤ)), |Θ m y|
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_expSeries_prod M n).mul_left ‖ψ₀‖)
  rw [norm_mul, norm_prod, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  have hprod : (∏ j : Fin n, ‖(Complex.I * Θ (n - 1 - j.1)
      (pathX x z (extendFinTuple k) (j.1 + 1)) : ℂ) ^ k j / (Nat.factorial (k j) : ℂ)‖) ≤
      ∏ j : Fin n, (M ^ k j / (Nat.factorial (k j) : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast]
    have habs := abs_pathX_sub_le x z (extendFinTuple k) (j.1 + 1)
    have hle_n : ((j.1 + 1 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.succ_le_of_lt j.2
    rw [abs_sub_le_iff] at habs
    have hΘ_le : |Θ (n - 1 - j.1) (pathX x z (extendFinTuple k) (j.1 + 1))| ≤ M :=
      (Finset.single_le_sum (fun (_ : ℤ) _ ↦ (abs_nonneg _ : (0 : ℝ) ≤ _))
        (Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩)).trans
        (Finset.single_le_sum
          (fun (_ : ℕ) _ ↦ Finset.sum_nonneg fun _ _ ↦ (abs_nonneg _ : (0 : ℝ) ≤ _))
          (Finset.mem_range.mpr (by omega)))
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hΘ_le (k j))
      (Nat.cast_nonneg _)
  exact (mul_le_mul hprod (norm_apply_le_norm_state ψ₀ _) (norm_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ by positivity)).trans_eq (mul_comm _ _)

/-- `n`-step Feynman-path series expansion for `timeInhomSiteAngleQuantumWalk` with reversed time
index `n - 1 - j`. -/
theorem timeInhomSiteAngleQuantumWalk_eq_tsum_fin (Θ : ℕ → ℤ → ℝ) (ψ₀ : StateSpace)
    (n : ℕ) (x : ℤ) (z : ℤˣ) :
    timeInhomSiteAngleQuantumWalk Θ ψ₀ n (x, z) =
      ∑' k : Fin n → ℕ,
        (∏ j : Fin n,
          ((Complex.I * Θ (n - 1 - j.1) (pathX x z (extendFinTuple k) (j.1 + 1)) : ℂ) ^ k j /
            (Nat.factorial (k j) : ℂ))) *
          ψ₀ (pathXFin x z k, pathZFin z k) := by
  induction n generalizing x z with
  | zero => rw [timeInhomSiteAngleQuantumWalk_zero, tsum_fintype]; simp
  | succ n ih =>
    rw [timeInhomSiteAngleQuantumWalk_succ, walkOp_timeInhomSiteAngleCoin_apply,
      rotWalkOp_apply_eq_tsum]
    simp_rw [ih]
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) := Fin.consEquiv fun _ ↦ ℕ
    let term : (m : ℕ) → ℤ → ℤˣ → (Fin m → ℕ) → ℂ := fun m x' z' k ↦
      (∏ j : Fin m,
        ((Complex.I * Θ (m - 1 - j.1) (pathX x' z' (extendFinTuple k) (j.1 + 1)) : ℂ) ^ k j /
          (Nat.factorial (k j) : ℂ))) * ψ₀ (pathXFin x' z' k, pathZFin z' k)
    have hsum' : Summable fun p : ℕ × (Fin n → ℕ) ↦ term (n + 1) x z (e p) :=
      e.summable_iff.mpr (summable_norm_timeInhomSiteAngleTerm Θ ψ₀ (n + 1) x z).of_norm
    have hstep (k₀ : ℕ) (k : Fin n → ℕ) :
        ((Complex.I * Θ n (x - (z : ℤ)) : ℂ) ^ k₀ / (Nat.factorial k₀ : ℂ)) *
          term n (x - (z : ℤ)) ((-1 : ℤˣ) ^ k₀ * z) k = term (n + 1) x z (e (k₀, k)) := by
      have he : e (k₀, k) = Fin.cons k₀ k := rfl
      dsimp only [term]
      rw [he, pathXFin_cons, pathZFin_cons, Fin.prod_univ_succ]
      have h0 : pathX x z (extendFinTuple (Fin.cons k₀ k)) ((0 : Fin (n + 1)).1 + 1) =
          x - (z : ℤ) := by
        rw [Fin.val_zero, zero_add, pathX_succ, pathX_zero, pathZ_zero]
      have hprod_eq :
          (∏ j : Fin n,
            ((Complex.I * Θ (n - 1 - j.1) (pathX (x - (z : ℤ)) ((-1 : ℤˣ) ^ k₀ * z)
              (extendFinTuple k) (j.1 + 1)) : ℂ) ^ k j / (Nat.factorial (k j) : ℂ))) =
          ∏ j : Fin n,
            ((Complex.I * Θ (n + 1 - 1 - (j.succ : Fin (n + 1)).1)
              (pathX x z (extendFinTuple (Fin.cons k₀ k)) ((j.succ : Fin (n + 1)).1 + 1)) : ℂ) ^
                (Fin.cons (α := fun _ ↦ ℕ) k₀ k j.succ) /
              (Nat.factorial (Fin.cons (α := fun _ ↦ ℕ) k₀ k j.succ) : ℂ)) :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [Fin.val_succ, show n + 1 - 1 - (j.1 + 1) = n - 1 - j.1 by omega,
            pathX_extendFinTuple_cons x z k₀ k (j.1 + 1), Fin.cons_succ (α := fun _ ↦ ℕ)]
      rw [← hprod_eq, h0]; simp only [Fin.cons_zero, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
      ring
    rw [← e.tsum_eq, hsum'.tsum_prod' fun k₀ ↦
      ((summable_norm_timeInhomSiteAngleTerm Θ ψ₀ n (x - (z : ℤ))
        ((-1 : ℤˣ) ^ k₀ * z)).of_norm.mul_left _).congr (hstep k₀)]
    refine tsum_congr fun k₀ ↦ ?_
    rw [← tsum_mul_left]
    exact tsum_congr (hstep k₀)

/-- Conditional Poisson process law for the `n`-step time- and site-dependent angle model starting
at `(x, z)`: for each `m < n`, `N m` conditioned on `(N 0 = k 0, ..., N (m - 1) = k (m - 1))`
has Poisson law with parameter `Θ (n - 1 - m) (X_{m + 1})`. -/
structure IsTimeSiteAnglePoissonProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Θ : ℕ → ℤ → ℝ≥0) (n : ℕ) (x : ℤ) (z : ℤˣ) (N : ℕ → Ω → ℕ) : Prop where
  /-- Total mass `1` on `(Ω, P)`. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Coordinate measurability of each count `N j`. -/
  measurable_eval : ∀ j, Measurable (N j)
  /-- Conditional cylinder law `N_m | (N_0, ..., N_{m-1}) = k ~ Poi(Θ_{n-1-m}(X_{m+1}))`. -/
  measureReal_cylinder_succ : ∀ (m : ℕ), m < n → ∀ (k : Fin m → ℕ) (r : ℕ),
    P.real {ω | (∀ j : Fin m, N j.1 ω = k j) ∧ N m ω = r} =
      P.real {ω | ∀ j : Fin m, N j.1 ω = k j} *
        (poissonMeasure (Θ (n - 1 - m) (pathX x z (extendFinTuple k) (m + 1)))).real {r}

/-- Joint finite-dimensional probability mass function of `(N 0, ..., N (m - 1))` for `m ≤ n`
under `IsTimeSiteAnglePoissonProcess`. -/
theorem IsTimeSiteAnglePoissonProcess.measureReal_cylinder {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Θ : ℕ → ℤ → ℝ≥0} {n : ℕ} {x : ℤ} {z : ℤˣ} {N : ℕ → Ω → ℕ}
    (hN : IsTimeSiteAnglePoissonProcess P Θ n x z N) {m : ℕ} (hm : m ≤ n) (k : Fin m → ℕ) :
    P.real {ω | ∀ j : Fin m, N j.1 ω = k j} =
      ∏ j : Fin m, (poissonMeasure (Θ (n - 1 - j.1)
        (pathX x z (extendFinTuple k) (j.1 + 1)))).real {k j} := by
  have _ := hN.isProbabilityMeasure
  induction m with
  | zero =>
    have huniv : {ω : Ω | ∀ j : Fin 0, N j.1 ω = k j} = Set.univ := by ext ω; simp
    rw [huniv, probReal_univ]; simp
  | succ m ih =>
    let k_init : Fin m → ℕ := fun j ↦ k j.castSucc
    have hset : {ω : Ω | ∀ j : Fin (m + 1), N j.1 ω = k j} =
        {ω : Ω | (∀ j : Fin m, N j.1 ω = k_init j) ∧ N m ω = k (Fin.last m)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ', Fin.val_castSucc, Fin.val_last, k_init]
    have hpath_eq (r : ℕ) (hr : r ≤ m + 1) :
        pathX x z (extendFinTuple k_init) r = pathX x z (extendFinTuple k) r := by
      simp only [pathX_def]
      refine congrArg (x - ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
      have hjm : j < m + 1 := lt_of_lt_of_le (Finset.mem_range.mp hj) hr
      simp only [pathZ_def]
      refine congrArg (fun s : ℕ ↦ ((-1 : ℤˣ) ^ s * z : ℤ)) (Finset.sum_congr rfl fun i hi ↦ ?_)
      have him : i < m := lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.le_of_lt_succ hjm)
      rw [extendFinTuple_lt k_init him, extendFinTuple_lt k (Nat.lt_succ_of_lt him)]; rfl
    rw [hset, hN.measureReal_cylinder_succ m hm k_init (k (Fin.last m)), ih (Nat.le_of_lt hm),
      Fin.prod_univ_castSucc, hpath_eq (m + 1) le_rfl]
    refine congrArg (· * _) (Finset.prod_congr rfl fun j _ ↦ ?_)
    rw [hpath_eq (j.1 + 1) (Nat.le_succ_of_le (Nat.succ_le_of_lt j.2))]; rfl

/-- Feynman formula for the time- and site-dependent rotation walk with reversed time index
`Θ (n - 1 - j) (X_{j + 1})`. -/
theorem feynman_formula_timeInhom_siteAngleCoin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Θ : ℕ → ℤ → ℝ≥0) {n : ℕ} {x : ℤ} {z : ℤˣ} {N : ℕ → Ω → ℕ}
    (hN : IsTimeSiteAnglePoissonProcess P Θ n x z N) (ψ₀ : StateSpace) :
    timeInhomSiteAngleQuantumWalk (fun m y ↦ (Θ m y : ℝ)) ψ₀ n (x, z) =
      ∫ ω, Complex.I ^ (maState N n ω).val *
        (Real.exp (∑ j ∈ Finset.range n,
          (Θ (n - 1 - j) (maPos N x z (j + 1) ω) : ℝ)) : ℂ) *
        ψ₀ (maPos N x z n ω, maDir N z n ω) ∂P := by
  have _ := hN.isProbabilityMeasure
  let G : (Fin n → ℕ) → ℂ := fun k ↦
    Complex.I ^ (∑ j : Fin n, k j) *
      (Real.exp (∑ j : Fin n,
        (Θ (n - 1 - j.1) (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ)) : ℂ) *
      ψ₀ (pathXFin x z k, pathZFin z k)
  let tupleMap : Ω → (Fin n → ℕ) := fun ω j ↦ N j.1 ω
  have htuple_m : Measurable tupleMap := measurable_pi_iff.mpr fun j ↦ hN.measurable_eval j.1
  have hcomp (ω : Ω) :
      Complex.I ^ (maState N n ω).val *
        (Real.exp (∑ j ∈ Finset.range n,
          (Θ (n - 1 - j) (maPos N x z (j + 1) ω) : ℝ)) : ℂ) *
        ψ₀ (maPos N x z n ω, maDir N z n ω) = G (tupleMap ω) := by
    dsimp only [G, tupleMap]
    have hsum : ∑ j ∈ Finset.range n, N j ω = ∑ j : Fin n, N j.1 ω :=
      (Fin.sum_univ_eq_sum_range (fun j ↦ N j ω) n).symm
    have hI : Complex.I ^ (maState N n ω).val = Complex.I ^ (∑ j : Fin n, N j.1 ω) := by
      rw [maState_def, hsum, complex_I_pow_zmod4]
    have hdir : maDir N z n ω = pathZFin z (fun j : Fin n ↦ N j.1 ω) := by
      rw [maDir_eq_neg_one_pow_sum, hsum, pathZFin_def]
    have hpos : maPos N x z n ω = pathXFin x z (fun j : Fin n ↦ N j.1 ω) := by
      rw [maPos_eq_pathX_extendFinTuple N x z le_rfl ω, pathX_extendFinTuple_eq_pathXFin]
    have hexp : ∑ j ∈ Finset.range n, (Θ (n - 1 - j) (maPos N x z (j + 1) ω) : ℝ) =
        ∑ j : Fin n, (Θ (n - 1 - j.1)
          (pathX x z (extendFinTuple (fun i : Fin n ↦ N i.1 ω)) (j.1 + 1)) : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [maPos_eq_pathX_extendFinTuple N x z (Nat.succ_le_of_lt j.2) ω]
    rw [hI, hexp, hpos, hdir]
  let μ : Measure (Fin n → ℕ) := P.map tupleMap
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff htuple_m.aemeasurable).mpr hN.isProbabilityMeasure
  let M : ℝ := ∑ m ∈ Finset.range n, ∑ y ∈ Finset.Icc (x - (n : ℤ)) (x + (n : ℤ)), (Θ m y : ℝ)
  have hG_bdd (k : Fin n → ℕ) : ‖G k‖ ≤ Real.exp ((n : ℝ) * M) * ‖ψ₀‖ := by
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hsum_le : ∑ j : Fin n, (Θ (n - 1 - j.1)
        (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ) ≤ (n : ℝ) * M := by
      calc ∑ j : Fin n, (Θ (n - 1 - j.1) (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ)
          ≤ ∑ _ : Fin n, M := Finset.sum_le_sum fun j _ ↦ by
            have habs := abs_pathX_sub_le x z (extendFinTuple k) (j.1 + 1)
            have hle_n : ((j.1 + 1 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.succ_le_of_lt j.2
            rw [abs_sub_le_iff] at habs
            exact (Finset.single_le_sum (fun y _ ↦ (Θ _ y).coe_nonneg)
              (Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩)).trans
              (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)
                (Finset.mem_range.mpr (by omega)))
        _ = (n : ℝ) * M := by simp
    exact mul_le_mul (Real.exp_le_exp.mpr hsum_le) (norm_apply_le_norm_state ψ₀ _)
      (norm_nonneg _) (Real.exp_pos _).le
  have hint_G : Integrable G μ :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (Real.exp ((n : ℝ) * M) * ‖ψ₀‖)
      (Eventually.of_forall hG_bdd)
  rw [integral_congr_ae (Eventually.of_forall hcomp),
    ← integral_map htuple_m.aemeasurable hint_G.aestronglyMeasurable,
    integral_countable hint_G, timeInhomSiteAngleQuantumWalk_eq_tsum_fin]
  refine tsum_congr fun k ↦ ?_
  have hμ_sing : μ.real {k} =
      ∏ j : Fin n,
        (Real.exp (-(Θ (n - 1 - j.1) (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ)) *
          (Θ (n - 1 - j.1) (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ) ^ k j /
          (Nat.factorial (k j) : ℝ)) := by
    have hpre : tupleMap ⁻¹' {k} = {ω | ∀ j : Fin n, N j.1 ω = k j} := by
      ext ω; simp [tupleMap, funext_iff]
    rw [map_measureReal_apply htuple_m (measurableSet_singleton k), hpre,
      hN.measureReal_cylinder le_rfl k]
    exact Finset.prod_congr rfl fun j _ ↦ poissonMeasure_real_singleton _ _
  let A : ℝ := ∏ j : Fin n,
    (Real.exp (-(Θ (n - 1 - j.1) (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ)) *
      (Θ (n - 1 - j.1) (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ) ^ k j /
      (Nat.factorial (k j) : ℝ))
  let B : ℝ := Real.exp (∑ j : Fin n,
    (Θ (n - 1 - j.1) (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ))
  have hcancel :
      (∏ j : Fin n, Real.exp (-(Θ (n - 1 - j.1)
          (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ))) * B = 1 := by
    rw [← Real.exp_sum, ← Real.exp_add, ← Finset.sum_add_distrib]; simp
  have hC : (A : ℂ) * (B : ℂ) = ∏ j : Fin n, (((Θ (n - 1 - j.1)
      (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ) : ℂ) ^ k j / (Nat.factorial (k j) : ℂ)) := by
    rw [← Complex.ofReal_mul]
    have hprod_split : A * B = ∏ j : Fin n, ((Θ (n - 1 - j.1)
        (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ) ^ k j / (Nat.factorial (k j) : ℝ)) := by
      dsimp only [A]
      simp_rw [mul_div_assoc]; rw [Finset.prod_mul_distrib, mul_right_comm, hcancel, one_mul]
    rw [hprod_split]; push_cast; rfl
  rw [Complex.real_smul, hμ_sing]
  dsimp only [G]
  change _ = (A : ℂ) * (Complex.I ^ (∑ j : Fin n, k j) * (B : ℂ) * _)
  rw [show (A : ℂ) * (Complex.I ^ (∑ j : Fin n, k j) * (B : ℂ) *
      ψ₀ (pathXFin x z k, pathZFin z k)) =
    Complex.I ^ (∑ j : Fin n, k j) * ((A : ℂ) * (B : ℂ)) *
      ψ₀ (pathXFin x z k, pathZFin z k) by ring, hC]
  simp_rw [mul_pow, mul_div_assoc, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private def timeSiteTuple (x : ℤ) (z : ℤˣ) : ∀ m : ℕ, (((ℕ × ℤ) → ℕ) → (Fin m → ℕ))
  | 0, _ => Fin.elim0
  | m + 1, ω =>
    let prev := timeSiteTuple x z m ω
    Fin.snoc prev (ω (m, pathX x z (extendFinTuple prev) (m + 1)))

private def timeSiteSample (x : ℤ) (z : ℤˣ) (m : ℕ) (ω : (ℕ × ℤ) → ℕ) : ℕ :=
  ω (m, pathX x z (extendFinTuple (timeSiteTuple x z m ω)) (m + 1))

private lemma timeSiteTuple_eq_sample (x : ℤ) (z : ℤˣ) :
    ∀ (m : ℕ) (ω : (ℕ × ℤ) → ℕ),
      timeSiteTuple x z m ω = fun j : Fin m ↦ timeSiteSample x z j.1 ω
  | 0, _ => funext fun j ↦ Fin.elim0 j
  | m + 1, ω => funext fun j ↦ by
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [timeSiteTuple, timeSiteSample]
      · simp [timeSiteTuple, timeSiteTuple_eq_sample x z m ω]

private lemma timeSiteTuple_congr_cone (x : ℤ) (z : ℤˣ) :
    ∀ (m : ℕ) {ω₁ ω₂ : (ℕ × ℤ) → ℕ},
      (∀ q ∈ (Finset.range m) ×ˢ (Finset.Icc (x - (m : ℤ)) (x + (m : ℤ))), ω₁ q = ω₂ q) →
      timeSiteTuple x z m ω₁ = timeSiteTuple x z m ω₂
  | 0, _, _, _ => funext fun j ↦ Fin.elim0 j
  | m + 1, ω₁, ω₂, hq => by
      have hprev : timeSiteTuple x z m ω₁ = timeSiteTuple x z m ω₂ :=
        timeSiteTuple_congr_cone x z m fun q hmem ↦ hq q <| by
          rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
          rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt h1),
            Finset.mem_Icc.mpr ⟨by push_cast; omega, by push_cast; omega⟩⟩
      simp only [timeSiteTuple, hprev]; congr 1
      refine hq _ (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self m), ?_⟩)
      have habs := abs_pathX_sub_le x z (extendFinTuple (timeSiteTuple x z m ω₂)) (m + 1)
      rw [abs_sub_le_iff] at habs; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- For every time- and site-dependent angle profile `Θ : ℕ → ℤ → ℝ≥0`, horizon `n`, and initial
pair `(x, z)`, there exists a probability space `(Ω, P)` and sequence `N : ℕ → Ω → ℕ` satisfying
`IsTimeSiteAnglePoissonProcess P Θ n x z N`. -/
theorem exists_timeSiteAngle_poisson_process (Θ : ℕ → ℤ → ℝ≥0) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : ℕ → Ω → ℕ),
      IsTimeSiteAnglePoissonProcess P Θ n x z N := by
  classical
  let μ : ℕ × ℤ → Measure ℕ := fun q ↦ poissonMeasure (Θ (n - 1 - q.1) q.2)
  let P : Measure ((ℕ × ℤ) → ℕ) := Measure.infinitePi μ
  let N : ℕ → ((ℕ × ℤ) → ℕ) → ℕ := timeSiteSample x z
  have hcone_factor (m : ℕ) :
      let S : Finset (ℕ × ℤ) := (Finset.range m) ×ˢ (Finset.Icc (x - (m : ℤ)) (x + (m : ℤ)))
      ∃ g : (S → ℕ) → (Fin m → ℕ),
        ∀ ω : (ℕ × ℤ) → ℕ, (fun j : Fin m ↦ N j.1 ω) = g (fun q : S ↦ ω q.1) := by
    intro S
    refine ⟨fun u ↦ timeSiteTuple x z m (fun q ↦ if h : q ∈ S then u ⟨q, h⟩ else 0), fun ω ↦ ?_⟩
    rw [← timeSiteTuple_eq_sample x z m ω]
    exact timeSiteTuple_congr_cone x z m fun q hq ↦
      (dite_eq_left_iff.mpr fun hne ↦ False.elim (hne hq)).symm
  have hN_meas (m : ℕ) : Measurable (N m) := by
    let S : Finset (ℕ × ℤ) :=
      (Finset.range (m + 1)) ×ˢ (Finset.Icc (x - ((m + 1 : ℕ) : ℤ)) (x + ((m + 1 : ℕ) : ℤ)))
    obtain ⟨g, hg⟩ := hcone_factor (m + 1)
    have heq : N m = (fun u : S → ℕ ↦ g u ⟨m, Nat.lt_succ_self m⟩) ∘
        (fun (ω : (ℕ × ℤ) → ℕ) (q : S) ↦ ω q.1) :=
      funext fun ω ↦ congrFun (hg ω) ⟨m, Nat.lt_succ_self m⟩
    rw [heq]
    exact Measurable.of_discrete.comp (measurable_pi_iff.mpr fun q ↦ measurable_pi_apply q.1)
  refine ⟨(ℕ × ℤ) → ℕ, inferInstance, P, N, inferInstance, hN_meas, fun m _ k r ↦ ?_⟩
  let S : Finset (ℕ × ℤ) := (Finset.range m) ×ˢ (Finset.Icc (x - (m : ℤ)) (x + (m : ℤ)))
  let qk : ℕ × ℤ := (m, pathX x z (extendFinTuple k) (m + 1))
  obtain ⟨g, hg⟩ := hcone_factor m
  let resS : ((ℕ × ℤ) → ℕ) → (S → ℕ) := fun ω q ↦ ω q.1
  have hdisj : Disjoint S {qk} := Finset.disjoint_singleton_right.mpr fun hmem ↦
    Nat.lt_irrefl m (Finset.mem_range.mp (Finset.mem_product.mp hmem).1)
  have hind_coord : iIndepFun (fun (q : ℕ × ℤ) (ω : (ℕ × ℤ) → ℕ) ↦ ω q) P :=
    iIndepFun_infinitePi (P := μ) fun _ ↦ measurable_id
  have hind_ST : IndepFun resS (fun ω : (ℕ × ℤ) → ℕ ↦ ω qk) P :=
    (hind_coord.indepFun_finset S {qk} hdisj (fun q ↦ measurable_pi_apply q)).comp
      measurable_id (measurable_pi_apply (⟨qk, Finset.mem_singleton_self qk⟩ : ({qk} : Finset _)))
  have hind_tuple : IndepFun (fun ω (j : Fin m) ↦ N j.1 ω) (fun ω : (ℕ × ℤ) → ℕ ↦ ω qk) P := by
    rw [show (fun ω (j : Fin m) ↦ N j.1 ω) = g ∘ resS from funext hg]
    exact hind_ST.comp Measurable.of_discrete measurable_id
  have hset_inter :
      {ω : (ℕ × ℤ) → ℕ | (∀ j : Fin m, N j.1 ω = k j) ∧ N m ω = r} =
        ((fun ω (j : Fin m) ↦ N j.1 ω) ⁻¹' {k}) ∩ ((fun ω : (ℕ × ℤ) → ℕ ↦ ω qk) ⁻¹' {r}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      funext_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
    · have hk_eq : timeSiteTuple x z m ω = k :=
        (timeSiteTuple_eq_sample x z m ω).trans (funext h1)
      dsimp only [N, timeSiteSample] at h2; rwa [hk_eq] at h2
    · have hk_eq : timeSiteTuple x z m ω = k :=
        (timeSiteTuple_eq_sample x z m ω).trans (funext h1)
      dsimp only [N, timeSiteSample]; rwa [hk_eq]
  have hset_left :
      {ω : (ℕ × ℤ) → ℕ | ∀ j : Fin m, N j.1 ω = k j} =
        (fun ω (j : Fin m) ↦ N j.1 ω) ⁻¹' {k} := by
    ext ω; simp [funext_iff]
  have hlaw_qk : HasLaw (fun ω : (ℕ × ℤ) → ℕ ↦ ω qk)
      (poissonMeasure (Θ (n - 1 - m) (pathX x z (extendFinTuple k) (m + 1)))) P :=
    (measurePreserving_eval_infinitePi μ qk).hasLaw
  have hright : P.real ((fun ω : (ℕ × ℤ) → ℕ ↦ ω qk) ⁻¹' {r}) =
      (poissonMeasure (Θ (n - 1 - m) (pathX x z (extendFinTuple k) (m + 1)))).real {r} := by
    have heq := hlaw_qk.measureReal_eq (p := fun c ↦ c = r) MeasurableSet.of_discrete
    have hset_r : ({c : ℕ | c = r} : Set ℕ) = {r} := by ext c; simp
    rwa [hset_r] at heq
  rw [hset_inter, hset_left, measureReal_def,
    hind_tuple.measure_inter_preimage_eq_mul {k} {r} (measurableSet_singleton k)
      (measurableSet_singleton r),
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hright]

/-- Concrete `n = 2` counterexample showing forward time-indexing `Θ j (X_{j + 1})` disagrees with
`timeInhomSiteAngleQuantumWalk` (`Section5.tex` lines 257–262). -/
theorem feynman_formula_timeInhom_siteAngleCoin_forward_ne :
    let Θ : ℕ → ℤ → ℝ≥0 := fun m _ ↦ if m = 0 then ⟨Real.pi / 4, by positivity⟩
      else ⟨Real.pi / 2, by positivity⟩
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : ℕ → Ω → ℕ),
      IsTimeSiteAnglePoissonProcess P (fun m y ↦ Θ (1 - m) y) 2 0 (-1) N ∧
      timeInhomSiteAngleQuantumWalk (fun m y ↦ (Θ m y : ℝ)) (basisVec 0 1) 2 (0, -1) ≠
        ∫ ω, Complex.I ^ (maState N 2 ω).val *
          (Real.exp (∑ j ∈ Finset.range 2, (Θ j (maPos N 0 (-1) (j + 1) ω) : ℝ)) : ℂ) *
          basisVec 0 1 (maPos N 0 (-1) 2 ω, maDir N (-1) 2 ω) ∂P := by
  intro Θ
  let Θ_rev : ℕ → ℤ → ℝ≥0 := fun m y ↦ Θ (1 - m) y
  obtain ⟨Ω, _, P, N, hN⟩ := exists_timeSiteAngle_poisson_process Θ_rev 2 0 (-1)
  refine ⟨Ω, inferInstance, P, N, hN, ?_⟩
  have heq_sum (ω : Ω) :
      ∑ j ∈ Finset.range 2, (Θ j (maPos N 0 (-1) (j + 1) ω) : ℝ) =
        ∑ j ∈ Finset.range 2, (Θ_rev (2 - 1 - j) (maPos N 0 (-1) (j + 1) ω) : ℝ) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj2 : j < 2 := Finset.mem_range.mp hj
      have hij : 1 - (2 - 1 - j) = j := by omega
      simp [Θ_rev, hij]
  simp_rw [heq_sum]
  rw [← feynman_formula_timeInhom_siteAngleCoin Θ_rev hN (basisVec 0 1)]
  have hwalk_eq : ∀ (Ψ : ℕ → ℤ → ℝ), (∀ m x y, Ψ m x = Ψ m y) →
      timeInhomSiteAngleQuantumWalk Ψ (basisVec 0 1) 2 (0, -1) =
        timeInhomQuantumWalk (fun m _ ↦ rotationCoinUnitary (Ψ m 0)) (basisVec 0 1) 2 (0, -1) := by
    intro Ψ hΨ
    have hcoin : timeInhomSiteAngleCoin Ψ = fun m _ ↦ rotationCoinUnitary (Ψ m 0) := by
      ext m x z w; simp [hΨ m x 0]
    rw [timeInhomSiteAngleQuantumWalk_def, hcoin]
  rw [hwalk_eq _ (fun _ _ _ ↦ rfl), hwalk_eq _ (fun _ _ _ ↦ rfl),
    two_step_rot_basisVec, two_step_rot_basisVec]
  have h0 : (Θ 0 0 : ℝ) = Real.pi / 4 := rfl
  have h1 : (Θ 1 0 : ℝ) = Real.pi / 2 := rfl
  rw [h0, h1, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.cos_pi_div_two]
  simp

end Papers.arxiv_2510_12038
