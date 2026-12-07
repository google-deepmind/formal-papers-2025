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

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2510_12038.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.HasLawExists

/-!
# Feynman-Path Series, Markov Additive Model, and the Feynman Formula

This file formalizes the Feynman-path series expansion with Poisson-like coefficients for the
one-dimensional homogeneous rotation quantum walk, the four-state Markov additive model
`(S_n, Z_n, X_n)` driven by i.i.d. `Poisson(θ)` increments, the Feynman formula expressing the
`n`-step quantum walk amplitude as a scaled expectation, and the canonical infinite-product
probability space realizing i.i.d. Poisson increments.

## Main declarations

* `Papers.«arxiv-2510.12038».pathZ`, `Papers.«arxiv-2510.12038».pathX`,
  `Papers.«arxiv-2510.12038».pathZFin`, `Papers.«arxiv-2510.12038».pathXFin`: deterministic
  backward chirality and position recurrences along flip-count sequences.
* `Papers.«arxiv-2510.12038».rotWalkOp_apply_eq_tsum`,
  `Papers.«arxiv-2510.12038».rotQuantumWalk_eq_tsum_fin`,
  `Papers.«arxiv-2510.12038».rotQuantumWalk_eq_tsum_fin_sep`: one-step and `n`-step Feynman-path
  series expansions.
* `Papers.«arxiv-2510.12038».maState`, `Papers.«arxiv-2510.12038».maAdditive`,
  `Papers.«arxiv-2510.12038».maDir`, `Papers.«arxiv-2510.12038».maPos`: the Markov additive model
  `(S_n, T_n, Z_n, X_n)`.
* `Papers.«arxiv-2510.12038».integrable_feynmanIntegrand`,
  `Papers.«arxiv-2510.12038».feynman_formula`,
  `Papers.«arxiv-2510.12038».feynman_formula_maAdditive`: integrability and Feynman formula for
  the homogeneous rotation quantum walk.
* `Papers.«arxiv-2510.12038».exists_iid_poisson_process`: canonical non-vacuity witness on
  `Measure.infinitePi`.

## Source correspondence

Formalizes Section 2.3 and equation `(3.4)` of `arXiv:2510.12038v2`:
* Section 2.3, Lemma (`\label{lemma: Poisson-like_coefficients}`,
  `\label{eqns: Poisson-like_coefficients}`, `\label{eqns: one-step-proof}`, lines 233–259):
  `rotWalkOp_apply_eq_tsum`, `rotQuantumWalk_eq_tsum_fin`.
* Section 2.3, Remark (`\label{eqns: Poisson-like-new}`, lines 264–271):
  `rotQuantumWalk_eq_tsum_fin_sep`.
* Section 2.3, Definition (`\label{defn: MA Model}`, lines 274–283):
  `maState`, `maAdditive`, `maDir`, `maPos`.
* Section 2.3, Theorem (`\label{thm: Feynman_Formula}`, `\label{eqns: Feynman Formula}`,
  lines 286–306): `feynman_formula`, `exists_iid_poisson_process`.
* Section 3.1 (`\label{eqns: Feynman_Formula_Tn}`, line 69): `feynman_formula_maAdditive`.
-/

public section

open scoped NNReal ENNReal Nat
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2510_12038

/-! ### Feynman-path representation -/

/-- Chirality along a Feynman path determined by flip counts `k : ℕ → ℕ`:
`z_m = (-1)^(∑_{j < m} k_j) * z`. -/
def pathZ (z : ℤˣ) (k : ℕ → ℕ) (m : ℕ) : ℤˣ :=
  (-1 : ℤˣ) ^ (∑ j ∈ Finset.range m, k j) * z

/-- Position along a Feynman path determined by flip counts `k : ℕ → ℕ`:
`x_m = x - ∑_{j < m} z_j`. -/
def pathX (x : ℤ) (z : ℤˣ) (k : ℕ → ℕ) (m : ℕ) : ℤ :=
  x - ∑ j ∈ Finset.range m, (pathZ z k j : ℤ)

theorem pathZ_def (z : ℤˣ) (k : ℕ → ℕ) (m : ℕ) :
    pathZ z k m = (-1 : ℤˣ) ^ (∑ j ∈ Finset.range m, k j) * z := by rfl

theorem pathX_def (x : ℤ) (z : ℤˣ) (k : ℕ → ℕ) (m : ℕ) :
    pathX x z k m = x - ∑ j ∈ Finset.range m, (pathZ z k j : ℤ) := by rfl

@[simp]
theorem pathZ_zero (z : ℤˣ) (k : ℕ → ℕ) : pathZ z k 0 = z := by simp [pathZ]

/-- One-step recurrence for `pathZ`. -/
theorem pathZ_succ (z : ℤˣ) (k : ℕ → ℕ) (m : ℕ) :
    pathZ z k (m + 1) = (-1 : ℤˣ) ^ (k m) * pathZ z k m := by
  simp only [pathZ, Finset.sum_range_succ, pow_add]; ac_rfl

@[simp]
theorem pathX_zero (x : ℤ) (z : ℤˣ) (k : ℕ → ℕ) : pathX x z k 0 = x := by simp [pathX]

/-- One-step recurrence for `pathX`. -/
theorem pathX_succ (x : ℤ) (z : ℤˣ) (k : ℕ → ℕ) (m : ℕ) :
    pathX x z k (m + 1) = pathX x z k m - (pathZ z k m : ℤ) := by
  simp [pathX, Finset.sum_range_succ]; omega

/-- Final chirality along an `n`-step Feynman path indexed by `k : Fin n → ℕ`. -/
def pathZFin {n : ℕ} (z : ℤˣ) (k : Fin n → ℕ) : ℤˣ :=
  (-1 : ℤˣ) ^ (∑ j : Fin n, k j) * z

/-- Final position along an `n`-step Feynman path indexed by `k : Fin n → ℕ`. -/
def pathXFin {n : ℕ} (x : ℤ) (z : ℤˣ) (k : Fin n → ℕ) : ℤ :=
  x - ∑ m : Fin n, ((-1 : ℤˣ) ^ (∑ j ∈ Finset.univ.filter (· < m), k j) * z : ℤ)

theorem pathZFin_def {n : ℕ} (z : ℤˣ) (k : Fin n → ℕ) :
    pathZFin z k = (-1 : ℤˣ) ^ (∑ j : Fin n, k j) * z := by rfl

theorem pathXFin_def {n : ℕ} (x : ℤ) (z : ℤˣ) (k : Fin n → ℕ) :
    pathXFin x z k =
      x - ∑ m : Fin n, ((-1 : ℤˣ) ^ (∑ j ∈ Finset.univ.filter (· < m), k j) * z : ℤ) := by rfl

@[simp]
theorem pathZFin_zero (z : ℤˣ) (k : Fin 0 → ℕ) : pathZFin z k = z := by simp [pathZFin]

@[simp]
theorem pathXFin_zero (x : ℤ) (z : ℤˣ) (k : Fin 0 → ℕ) : pathXFin x z k = x := by simp [pathXFin]

/-- Prepending `k₀` to `k : Fin n → ℕ` updates the initial chirality in `pathZFin` to
`(-1) ^ k₀ * z`. -/
theorem pathZFin_cons {n : ℕ} (z : ℤˣ) (k₀ : ℕ) (k : Fin n → ℕ) :
    pathZFin z (Fin.cons k₀ k) = pathZFin ((-1 : ℤˣ) ^ k₀ * z) k := by
  simp only [pathZFin, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, pow_add]; ac_rfl

/-- Prepending `k₀` to `k : Fin n → ℕ` updates `(x, z)` in `pathXFin` to
`(x - z, (-1) ^ k₀ * z)`. -/
theorem pathXFin_cons {n : ℕ} (x : ℤ) (z : ℤˣ) (k₀ : ℕ) (k : Fin n → ℕ) :
    pathXFin x z (Fin.cons k₀ k) = pathXFin (x - (z : ℤ)) ((-1 : ℤˣ) ^ k₀ * z) k := by
  simp only [pathXFin, Fin.sum_univ_succ]
  have h0 : Finset.univ.filter (· < (0 : Fin (n + 1))) = ∅ := by ext j; simp
  have hsucc : ∀ m : Fin n,
      ∑ j ∈ Finset.univ.filter (· < m.succ), Fin.cons k₀ k j =
        k₀ + ∑ j ∈ Finset.univ.filter (· < m), k j := by
    intro m
    have hsplit :
        Finset.univ.filter (· < m.succ) =
          insert (0 : Fin (n + 1)) ((Finset.univ.filter (· < m)).map (Fin.succEmb n)) := by
      ext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp
      · simp [Fin.succ_lt_succ_iff]
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_map]
    simp
  simp only [h0, Finset.sum_empty, pow_zero, one_mul]
  have hsum :
      ∑ m : Fin n,
        ((-1 : ℤ) ^ (∑ j ∈ Finset.univ.filter (· < m.succ), Fin.cons k₀ k j) * (z : ℤ)) =
      ∑ m : Fin n,
        ((-1 : ℤ) ^ (∑ j ∈ Finset.univ.filter (· < m), k j) * (((-1 : ℤˣ) ^ k₀ * z : ℤˣ) : ℤ)) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [hsucc m, pow_add, Units.val_mul, neg_one_pow_unitsInt]; ring
  simp only [Units.val_neg, Units.val_one] at hsum ⊢
  rw [hsum]; ring

/-- One-step Feynman series representation of the homogeneous rotation walk operator. -/
theorem rotWalkOp_apply_eq_tsum (θ : ℝ) (ψ : StateSpace) (x : ℤ) (z : ℤˣ) :
    rotWalkOp θ ψ (x, z) =
      ∑' k : ℕ, ((Complex.I * θ : ℂ) ^ k / (k ! : ℂ)) * ψ (x - (z : ℤ), (-1 : ℤˣ) ^ k * z) := by
  have heven :
      HasSum (fun m : ℕ ↦
          ((Complex.I * θ : ℂ) ^ (2 * m) / ((2 * m)! : ℂ)) *
            ψ (x - (z : ℤ), (-1 : ℤˣ) ^ (2 * m) * z))
        ((Real.cos θ : ℂ) * ψ (x - (z : ℤ), z)) := by
    rw [Complex.ofReal_cos]
    convert (Complex.hasSum_cos (θ : ℂ)).mul_right (ψ (x - (z : ℤ), z)) using 1
    ext m
    have hp : (-1 : ℤˣ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rw [hp, one_mul, mul_pow, pow_mul, Complex.I_sq]
  have hodd :
      HasSum (fun m : ℕ ↦
          ((Complex.I * θ : ℂ) ^ (2 * m + 1) / ((2 * m + 1)! : ℂ)) *
            ψ (x - (z : ℤ), (-1 : ℤˣ) ^ (2 * m + 1) * z))
        (Complex.I * (Real.sin θ : ℂ) * ψ (x - (z : ℤ), -z)) := by
    rw [Complex.ofReal_sin]
    convert ((Complex.hasSum_sin (θ : ℂ)).mul_left Complex.I).mul_right
      (ψ (x - (z : ℤ), -z)) using 1
    ext m
    have hp : (-1 : ℤˣ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hp, neg_one_mul, pow_succ, mul_pow, pow_mul, Complex.I_sq]; ring
  rw [rotWalkOp_apply, (HasSum.even_add_odd heven hodd).tsum_eq]

/-- Summability of the `n`-fold product of exponential-series weights over `Fin n → ℕ`. -/
theorem summable_expSeries_prod (r : ℝ) (n : ℕ) :
    Summable fun k : Fin n → ℕ ↦ ∏ j : Fin n, (|r| ^ k j / ((k j)! : ℝ)) := by
  have h1d : Summable fun m : ℕ ↦ |r| ^ m / (m ! : ℝ) :=
    (NormedSpace.expSeries_div_hasSum_exp |r|).summable
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) := Fin.consEquiv fun _ ↦ ℕ
    rw [← e.summable_iff]
    have hmul :
        Summable fun p : ℕ × (Fin n → ℕ) ↦
          (|r| ^ p.1 / (p.1 ! : ℝ)) * (∏ j : Fin n, (|r| ^ p.2 j / ((p.2 j)! : ℝ))) :=
      h1d.mul_of_nonneg ih (fun _ ↦ by positivity)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    refine hmul.congr fun p ↦ ?_
    simp only [Function.comp_apply, show e p = Fin.cons p.1 p.2 from rfl,
      Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- Summability of the norms of the terms in the `n`-step Feynman-path series. -/
theorem summable_norm_feynmanTerm (θ : ℝ) (ψ₀ : StateSpace) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    Summable fun k : Fin n → ℕ ↦
      ‖((Complex.I * θ : ℂ) ^ (∑ j : Fin n, k j) / (∏ j : Fin n, ((k j)! : ℂ))) *
        ψ₀ (pathXFin x z k, pathZFin z k)‖ := by
  have hbound :
      ∀ k : Fin n → ℕ,
        ‖((Complex.I * θ : ℂ) ^ (∑ j : Fin n, k j) / (∏ j : Fin n, ((k j)! : ℂ))) *
          ψ₀ (pathXFin x z k, pathZFin z k)‖ ≤
        ‖ψ₀‖ * ∏ j : Fin n, (|θ| ^ k j / ((k j)! : ℝ)) := by
    intro k
    rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    simp_rw [Complex.norm_natCast]
    have hle := norm_apply_le_norm_state ψ₀ (pathXFin x z k, pathZFin z k)
    have hprod_nn : 0 ≤ ∏ j : Fin n, (|θ| ^ k j / ((k j)! : ℝ)) :=
      Finset.prod_nonneg fun j _ ↦ by positivity
    nlinarith
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
    ((summable_expSeries_prod θ n).mul_left ‖ψ₀‖)

/-- Feynman-path series expansion of the `n`-step homogeneous rotation quantum walk. -/
theorem rotQuantumWalk_eq_tsum_fin (θ : ℝ) (ψ₀ : StateSpace) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    rotQuantumWalk θ ψ₀ n (x, z) =
      ∑' k : Fin n → ℕ,
        ((Complex.I * θ : ℂ) ^ (∑ j : Fin n, k j) / (∏ j : Fin n, ((k j)! : ℂ))) *
          ψ₀ (pathXFin x z k, pathZFin z k) := by
  induction n generalizing x z with
  | zero =>
    rw [rotQuantumWalk_zero, tsum_fintype]; simp
  | succ n ih =>
    rw [rotQuantumWalk_succ, rotWalkOp_apply_eq_tsum]
    simp_rw [ih]
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) := Fin.consEquiv fun _ ↦ ℕ
    have hsum' :
        Summable fun p : ℕ × (Fin n → ℕ) ↦
          ((Complex.I * θ : ℂ) ^ (∑ j : Fin (n + 1), e p j) /
            (∏ j : Fin (n + 1), ((e p j)! : ℂ))) *
            ψ₀ (pathXFin x z (e p), pathZFin z (e p)) :=
      e.summable_iff.mpr (summable_norm_feynmanTerm θ ψ₀ (n + 1) x z).of_norm
    have hstep : ∀ k₀ k,
        ((Complex.I * θ : ℂ) ^ k₀ / (k₀ ! : ℂ)) *
          (((Complex.I * θ : ℂ) ^ (∑ j : Fin n, k j) / (∏ j : Fin n, ((k j)! : ℂ))) *
            ψ₀ (pathXFin (x - (z : ℤ)) ((-1 : ℤˣ) ^ k₀ * z) k,
              pathZFin ((-1 : ℤˣ) ^ k₀ * z) k)) =
        ((Complex.I * θ : ℂ) ^ (∑ j : Fin (n + 1), e (k₀, k) j) /
          (∏ j : Fin (n + 1), ((e (k₀, k) j)! : ℂ))) *
          ψ₀ (pathXFin x z (e (k₀, k)), pathZFin z (e (k₀, k))) := by
      intro k₀ k
      have he : e (k₀, k) = Fin.cons k₀ k := rfl
      rw [he, pathXFin_cons, pathZFin_cons, Fin.sum_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, pow_add]; ring
    rw [← e.tsum_eq, hsum'.tsum_prod' fun k₀ ↦
      (((summable_norm_feynmanTerm θ ψ₀ n (x - (z : ℤ)) ((-1 : ℤˣ) ^ k₀ * z)).of_norm).mul_left
        ((Complex.I * θ : ℂ) ^ k₀ / (k₀ ! : ℂ))).congr (hstep k₀)]
    refine tsum_congr fun k₀ ↦ ?_
    rw [← tsum_mul_left]
    exact tsum_congr (hstep k₀)

/-- Factored Poisson-like form of the `n`-step Feynman-path series separating `i^(∑ k_j)` from
`∏_j θ^(k_j) / (k_j)!`. -/
theorem rotQuantumWalk_eq_tsum_fin_sep (θ : ℝ) (ψ₀ : StateSpace) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    rotQuantumWalk θ ψ₀ n (x, z) =
      ∑' k : Fin n → ℕ,
        Complex.I ^ (∑ j : Fin n, k j) *
          (∏ j : Fin n, (((θ : ℂ) ^ k j) / ((k j)! : ℂ))) *
            ψ₀ (pathXFin x z k, pathZFin z k) := by
  rw [rotQuantumWalk_eq_tsum_fin]
  refine tsum_congr fun k ↦ ?_
  rw [mul_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  ring

/-! ### Markov additive model and the Feynman formula -/

/-- The `ZMod 4`-valued Markov chain `S_n = ∑_{j < n} N_j (mod 4)`. -/
def maState {Ω : Type*} (N : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ZMod 4 :=
  ((∑ j ∈ Finset.range n, N j ω : ℕ) : ZMod 4)

/-- The additive functional `T_n = ∑_{j < n} (-1)^(S_j)` of the Markov additive model. -/
def maAdditive {Ω : Type*} (N : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℤ :=
  ∑ j ∈ Finset.range n, (-1 : ℤ) ^ (maState N j ω).val

/-- The chirality process `Z_n = (-1)^(S_n) * z` in the Markov additive model. -/
def maDir {Ω : Type*} (N : ℕ → Ω → ℕ) (z : ℤˣ) (n : ℕ) (ω : Ω) : ℤˣ :=
  (-1 : ℤˣ) ^ (maState N n ω).val * z

/-- The position process `X_n = x - ∑_{j < n} Z_j` in the Markov additive model. -/
def maPos {Ω : Type*} (N : ℕ → Ω → ℕ) (x : ℤ) (z : ℤˣ) (n : ℕ) (ω : Ω) : ℤ :=
  x - ∑ j ∈ Finset.range n, (maDir N z j ω : ℤ)

theorem maState_def {Ω : Type*} (N : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    maState N n ω = ((∑ j ∈ Finset.range n, N j ω : ℕ) : ZMod 4) := by rfl

theorem maAdditive_def {Ω : Type*} (N : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    maAdditive N n ω = ∑ j ∈ Finset.range n, (-1 : ℤ) ^ (maState N j ω).val := by rfl

theorem maDir_def {Ω : Type*} (N : ℕ → Ω → ℕ) (z : ℤˣ) (n : ℕ) (ω : Ω) :
    maDir N z n ω = (-1 : ℤˣ) ^ (maState N n ω).val * z := by rfl

theorem maPos_def {Ω : Type*} (N : ℕ → Ω → ℕ) (x : ℤ) (z : ℤˣ) (n : ℕ) (ω : Ω) :
    maPos N x z n ω = x - ∑ j ∈ Finset.range n, (maDir N z j ω : ℤ) := by rfl

@[simp]
theorem maState_zero {Ω : Type*} (N : ℕ → Ω → ℕ) (ω : Ω) : maState N 0 ω = 0 := by simp [maState]

/-- One-step recurrence for `maState`. -/
theorem maState_succ {Ω : Type*} (N : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    maState N (n + 1) ω = maState N n ω + (N n ω : ZMod 4) := by
  simp [maState, Finset.sum_range_succ]

@[simp]
theorem maAdditive_zero {Ω : Type*} (N : ℕ → Ω → ℕ) (ω : Ω) : maAdditive N 0 ω = 0 := by
  simp [maAdditive]

/-- One-step recurrence for `maAdditive`. -/
theorem maAdditive_succ {Ω : Type*} (N : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    maAdditive N (n + 1) ω = maAdditive N n ω + (-1 : ℤ) ^ (maState N n ω).val := by
  simp [maAdditive, Finset.sum_range_succ]

@[simp]
theorem maDir_zero {Ω : Type*} (N : ℕ → Ω → ℕ) (z : ℤˣ) (ω : Ω) : maDir N z 0 ω = z := by
  simp [maDir]

@[simp]
theorem maPos_zero {Ω : Type*} (N : ℕ → Ω → ℕ) (x : ℤ) (z : ℤˣ) (ω : Ω) :
    maPos N x z 0 ω = x := by simp [maPos]

/-- One-step recurrence for `maPos`. -/
theorem maPos_succ {Ω : Type*} (N : ℕ → Ω → ℕ) (x : ℤ) (z : ℤˣ) (n : ℕ) (ω : Ω) :
    maPos N x z (n + 1) ω = maPos N x z n ω - (maDir N z n ω : ℤ) := by
  simp [maPos, Finset.sum_range_succ]; omega

/-- The position process satisfies `X_n = x - z * T_n`. -/
theorem maPos_eq_sub_mul_maAdditive {Ω : Type*} (N : ℕ → Ω → ℕ) (x : ℤ) (z : ℤˣ) (n : ℕ)
    (ω : Ω) : maPos N x z n ω = x - (z : ℤ) * maAdditive N n ω := by
  simp only [maPos, maDir, maAdditive, Finset.mul_sum]
  exact congr_arg (x - ·) <| Finset.sum_congr rfl fun j _ ↦ by
    rw [Units.val_mul, neg_one_pow_unitsInt, mul_comm]

/-- Period-4 reduction of powers of `Complex.I` modulo `4`. -/
theorem complex_I_pow_zmod4 (m : ℕ) : Complex.I ^ ((m : ZMod 4).val) = Complex.I ^ m := by
  rw [ZMod.val_natCast]; conv_rhs => rw [← Nat.div_add_mod m 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

/-- Period-4 reduction of powers of `(-1 : ℤˣ)` modulo `4`. -/
theorem neg_one_unitsInt_pow_zmod4 (m : ℕ) :
    (-1 : ℤˣ) ^ ((m : ZMod 4).val) = (-1 : ℤˣ) ^ m := by
  rw [ZMod.val_natCast]; conv_rhs => rw [← Nat.div_add_mod m 4]
  have h4 : (-1 : ℤˣ) ^ 4 = 1 := by decide
  rw [pow_add, pow_mul, h4, one_pow, one_mul]

/-- `Complex.I ^ (S_n)` equals `Complex.I ^ (∑_{j < n} N_j)`. -/
theorem complex_I_pow_maState {Ω : Type*} (N : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    Complex.I ^ (maState N n ω).val = Complex.I ^ (∑ j ∈ Finset.range n, N j ω) :=
  complex_I_pow_zmod4 _

/-- `Z_n` equals `(-1)^(∑_{j < n} N_j) * z`. -/
theorem maDir_eq_neg_one_pow_sum {Ω : Type*} (N : ℕ → Ω → ℕ) (z : ℤˣ) (n : ℕ) (ω : Ω) :
    maDir N z n ω = (-1 : ℤˣ) ^ (∑ j ∈ Finset.range n, N j ω) * z := by
  rw [maDir_def, maState_def, neg_one_unitsInt_pow_zmod4]

/-- One-step recurrence for `maDir`. -/
theorem maDir_succ {Ω : Type*} (N : ℕ → Ω → ℕ) (z : ℤˣ) (n : ℕ) (ω : Ω) :
    maDir N z (n + 1) ω = (-1 : ℤˣ) ^ (N n ω) * maDir N z n ω := by
  rw [maDir_eq_neg_one_pow_sum, maDir_eq_neg_one_pow_sum, Finset.sum_range_succ, pow_add]
  ac_rfl

private def feynmanFinIntegrand (ψ₀ : StateSpace) (n : ℕ) (x : ℤ) (z : ℤˣ) (k : Fin n → ℕ) : ℂ :=
  Complex.I ^ (∑ j : Fin n, k j) * ψ₀ (pathXFin x z k, pathZFin z k)

private lemma feynman_integrand_eq_comp {Ω : Type*} (N : ℕ → Ω → ℕ) (ψ₀ : StateSpace)
    (n : ℕ) (x : ℤ) (z : ℤˣ) (ω : Ω) :
    Complex.I ^ (maState N n ω).val * ψ₀ (maPos N x z n ω, maDir N z n ω) =
      feynmanFinIntegrand ψ₀ n x z (fun j : Fin n ↦ N j.1 ω) := by
  have hsum : ∑ j ∈ Finset.range n, N j ω = ∑ j : Fin n, N j.1 ω :=
    (Fin.sum_univ_eq_sum_range (fun j ↦ N j ω) n).symm
  have hI : Complex.I ^ (maState N n ω).val = Complex.I ^ (∑ j : Fin n, N j.1 ω) := by
    rw [maState, hsum, complex_I_pow_zmod4]
  have hdir : maDir N z n ω = pathZFin z (fun j : Fin n ↦ N j.1 ω) := by
    rw [maDir, maState, hsum, neg_one_unitsInt_pow_zmod4, pathZFin]
  have hpos : maPos N x z n ω = pathXFin x z (fun j : Fin n ↦ N j.1 ω) := by
    simp only [maPos, pathXFin]; congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (maDir N z j ω : ℤ)) n]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [maDir, maState, neg_one_unitsInt_pow_zmod4]
    have hsum_m : ∑ j ∈ Finset.range m.1, N j ω = ∑ j ∈ Finset.univ.filter (· < m), N j.1 ω := by
      have hfilt :
          Finset.univ.filter (· < m) =
            (Finset.range m.1).attach.map
              ⟨fun i ↦ ⟨i.1, lt_trans (Finset.mem_range.mp i.2) m.2⟩,
                fun _ _ hab ↦ by ext; exact congr_arg Fin.val hab⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists]
        exact ⟨fun hj ↦ ⟨j.1, Finset.mem_range.mpr hj, Fin.ext rfl⟩,
          fun ⟨_, ha, h⟩ ↦ h ▸ Finset.mem_range.mp ha⟩
      rw [hfilt, Finset.sum_map]
      exact (Finset.sum_attach (Finset.range m.1) (fun j ↦ N j ω)).symm
    rw [hsum_m, Units.val_mul, neg_one_pow_unitsInt, Units.val_neg, Units.val_one]
  rw [feynmanFinIntegrand, hI, hdir, hpos]

private lemma hasLaw_fin_tuple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : ℝ≥0) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun N P) (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P) (n : ℕ) :
    HasLaw (fun ω (j : Fin n) ↦ N j.1 ω)
      (Measure.pi fun _ : Fin n ↦ poissonMeasure θ) P :=
  (hInd.precomp Fin.val_injective).hasLaw_pi (fun j ↦ hLaw j.1)

private lemma integrable_feynmanFinIntegrand (θ : ℝ≥0) (ψ₀ : StateSpace)
    (n : ℕ) (x : ℤ) (z : ℤˣ) :
    Integrable (feynmanFinIntegrand ψ₀ n x z) (Measure.pi fun _ : Fin n ↦ poissonMeasure θ) := by
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable ‖ψ₀‖ ?_
  filter_upwards with k
  rw [feynmanFinIntegrand, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  exact norm_apply_le_norm_state ψ₀ _

/-- The Feynman integrand `i^(S_n) ψ₀(X_n, Z_n)` is Bochner-integrable under `P`. -/
theorem integrable_feynmanIntegrand {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : ℝ≥0) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun N P) (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P)
    (ψ₀ : StateSpace) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    Integrable
      (fun ω ↦ Complex.I ^ (maState N n ω).val * ψ₀ (maPos N x z n ω, maDir N z n ω)) P := by
  have hcomp :
      (fun ω ↦ Complex.I ^ (maState N n ω).val * ψ₀ (maPos N x z n ω, maDir N z n ω)) =
      (feynmanFinIntegrand ψ₀ n x z) ∘ (fun ω (j : Fin n) ↦ N j.1 ω) :=
    funext (feynman_integrand_eq_comp N ψ₀ n x z)
  rw [hcomp]
  exact (hasLaw_fin_tuple θ N hInd hLaw n).integrable_comp
    (integrable_feynmanFinIntegrand θ ψ₀ n x z)

/-- Feynman formula for the one-dimensional homogeneous rotation quantum walk with parameter
`θ : ℝ≥0`. -/
theorem feynman_formula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : ℝ≥0) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun N P) (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P)
    (ψ₀ : StateSpace) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    rotQuantumWalk (θ : ℝ) ψ₀ n (x, z) =
      Complex.exp ((n : ℂ) * (θ : ℝ)) *
        ∫ ω, Complex.I ^ (maState N n ω).val * ψ₀ (maPos N x z n ω, maDir N z n ω) ∂P := by
  have hcomp :
      (fun ω ↦ Complex.I ^ (maState N n ω).val * ψ₀ (maPos N x z n ω, maDir N z n ω)) =
      (feynmanFinIntegrand ψ₀ n x z) ∘ (fun ω (j : Fin n) ↦ N j.1 ω) :=
    funext (feynman_integrand_eq_comp N ψ₀ n x z)
  rw [hcomp]
  have hlaw := hasLaw_fin_tuple θ N hInd hLaw n
  have hint_pi := integrable_feynmanFinIntegrand θ ψ₀ n x z
  rw [hlaw.integral_comp hint_pi.aestronglyMeasurable, integral_countable hint_pi,
    ← tsum_mul_left, rotQuantumWalk_eq_tsum_fin]
  refine tsum_congr fun k ↦ ?_
  have hmeas :
      (Measure.pi fun _ : Fin n ↦ poissonMeasure θ).real {k} =
        ∏ j : Fin n, (Real.exp (-(θ : ℝ)) * (θ : ℝ) ^ (k j) / ((k j)! : ℝ)) := by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← measureReal_def, poissonMeasure_real_singleton]
  rw [Complex.real_smul, hmeas, feynmanFinIntegrand]
  have hprod_exp :
      ((∏ j : Fin n, (Real.exp (-(θ : ℝ)) * (θ : ℝ) ^ (k j) / ((k j)! : ℝ)) : ℝ) : ℂ) =
        Complex.exp (-((n : ℂ) * (θ : ℝ))) *
          (((θ : ℝ) : ℂ) ^ (∑ j : Fin n, k j) / (∏ j : Fin n, ((k j)! : ℂ))) := by
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Complex.exp_nat_mul, Finset.prod_pow_eq_pow_sum]
    ring_nf
  have hexp : Complex.exp ((n : ℂ) * (θ : ℝ)) * Complex.exp (-((n : ℂ) * (θ : ℝ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [hprod_exp, mul_pow]
  set E₁ : ℂ := Complex.exp ((n : ℂ) * (θ : ℝ))
  set E₂ : ℂ := Complex.exp (-((n : ℂ) * (θ : ℝ)))
  set S : ℕ := ∑ j : Fin n, k j
  set D : ℂ := ∏ j : Fin n, ((k j)! : ℂ)
  set Ψ : ℂ := ψ₀ (pathXFin x z k, pathZFin z k)
  calc
    (Complex.I ^ S * ((θ : ℝ) : ℂ) ^ S) / D * Ψ
      = (E₁ * E₂) * (((Complex.I ^ S * ((θ : ℝ) : ℂ) ^ S) / D) * Ψ) := by rw [hexp, one_mul]
    _ = E₁ * ((E₂ * (((θ : ℝ) : ℂ) ^ S / D)) * (Complex.I ^ S * Ψ)) := by ring

/-- Feynman formula expressed directly in terms of `(S_n, T_n) = (maState N n, maAdditive N n)`. -/
theorem feynman_formula_maAdditive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : ℝ≥0) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun N P) (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P)
    (ψ₀ : StateSpace) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    rotQuantumWalk (θ : ℝ) ψ₀ n (x, z) =
      Complex.exp ((n : ℂ) * (θ : ℝ)) *
        ∫ ω, Complex.I ^ (maState N n ω).val *
          ψ₀ (x - (z : ℤ) * maAdditive N n ω, (-1 : ℤˣ) ^ (maState N n ω).val * z) ∂P := by
  rw [feynman_formula θ N hInd hLaw ψ₀ n x z]
  congr 1
  exact integral_congr_ae <| Filter.Eventually.of_forall fun ω ↦ by
    dsimp only
    rw [maPos_eq_sub_mul_maAdditive, maDir_def]

/-- For every rate `θ : ℝ≥0`, the infinite product probability space `Measure.infinitePi` carries
a sequence of i.i.d. `Poisson(θ)` random variables. -/
theorem exists_iid_poisson_process (θ : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : ℕ → Ω → ℕ),
      iIndepFun N P ∧ ∀ j, HasLaw (N j) (poissonMeasure θ) P := by
  refine ⟨ℕ → ℕ, inferInstance, Measure.infinitePi (fun _ : ℕ ↦ poissonMeasure θ),
    inferInstance, fun j ω ↦ ω j, ?_,
    fun j ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ poissonMeasure θ) j).hasLaw⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), Measure.map_id']
  exact congr_arg Measure.infinitePi <| funext fun j ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ poissonMeasure θ) j).map_eq.symm

end Papers.arxiv_2510_12038
