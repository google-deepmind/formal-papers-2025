module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel A. Rodríguez, Piergiulio Tempesta,
   "A new discretization of the Euler equation via the finite operator theory", arXiv:2507.05040
   (v1), https://arxiv.org/abs/2507.05040. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.UmbralAlgebra
public import Papers.arxiv_2507_05040.BinomialIdentities
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Forward Discrete Derivative and Lattice Calculus (Section 3)

This module formalizes Section 3 (`\label{sec3}`) of Rodríguez and Tempesta (`arXiv:2507.05040v1`)
on the uniform lattice `x_n = n h`:

1. Uniform lattice points `latticePoint`, discretized sequences `discretize`, and evaluation of the
   step-`h` falling factorial polynomials `(x)_k = fallingStepPoly h k` on the lattice
   (eq. `\label{pol}`).
2. Newton-Gregory expansion `latticeFromZeta` (eq. `\label{un}`) and inverse coefficients
   `zetaCoeff` (eq. `\label{zeta}`), proved mutually equivalent via `binomial_inversion_iff`,
   together with truncation of formal basic-polynomial series via `truncUmbral`.
3. Forward discrete derivatives `seqFwdDiff` and `seqFwdDiffTwo`, their Newton-Gregory expansions
   (eqs. `\label{firstder}` and `\label{secondder}`), and the coefficient shift formulas.
4. Lattice Rota `*`-product `latticeRotaMul`, its agreement with `UmbralAlgebra.rotaMul`, the
   restored Leibniz rule on sequences (`\label{der}`), and explicit formulas for `p_1 *_Δ Δ u`
   and `p_2 *_Δ Δ² u` used in deriving the discrete Euler equation.

## Main declarations

- `latticePoint`, `discretize`: uniform lattice `x_n = n h` and function sampling `u_n = u(n h)`.
- `eval_latticePoint_fallingStepPoly`, `eval_latticePoint_fallingStepPoly_factorial`:
  eq. `\label{pol}`.
- `latticeFromZeta`, `zetaCoeff`, `newtonGregory_inversion_iff`: eqs. `\label{un}` and
  `\label{zeta}` and their mutual inversion.
- `seqFwdDiff`, `seqFwdDiffTwo`, `seqFwdDiff_eq_sum_zeta`, `seqFwdDiffTwo_eq_sum_zeta`:
  discrete derivatives eqs. `\label{firstder}` and `\label{secondder}`.
- `latticeRotaMul`, `seqFwdDiff_latticeRotaMul`: lattice `*`-product and Leibniz rule
  (`\label{der}`).

## Source correspondence

- Section 3 (`\label{sec3}`), eqs. (7)–(10), `\label{pol}`, `\label{FPE}`, `\label{un}`,
  `\label{zeta}`, (15), `\label{firstder}`, `\label{secondder}`, and `\label{der}` on the lattice
  in `OCNMP_RT_finale_submitted_21_jan_2024.tex` (`arXiv:2507.05040v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_05040

open Polynomial Polynomial.Rota

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

section LatticeAndStepPolys

/-- Uniform lattice point `x_n = n h` in `ℝ`. -/
def latticePoint (h : ℝ) (n : ℕ) : ℝ := (n : ℝ) * h

theorem latticePoint_def (h : ℝ) (n : ℕ) : latticePoint h n = (n : ℝ) * h := by
  rfl

/-- Discretization `u_n := u(n h)` of a real-valued function on the uniform lattice. -/
def discretize (u : ℝ → ℝ) (h : ℝ) (n : ℕ) : ℝ := u (latticePoint h n)

theorem discretize_def (u : ℝ → ℝ) (h : ℝ) (n : ℕ) :
    discretize u h n = u (latticePoint h n) := by
  rfl

/-- General lattice evaluation of `fallingStepPoly h k` at `x_n = n h`:
`(n h)_k = h^k * n.descFactorial k` for all `n, k : ℕ`. -/
theorem eval_latticePoint_fallingStepPoly (h : ℝ) (n k : ℕ) :
    (fallingStepPoly h k).eval (latticePoint h n) =
      h ^ k * ((Nat.descFactorial n k : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fallingStepPoly_succ, Polynomial.eval_mul, ih, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, latticePoint_def]
    rcases lt_trichotomy n k with hlt | rfl | hgt
    · have h0 : Nat.descFactorial n k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      have h1 : Nat.descFactorial n (k + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_lt hlt)
      simp [h0]
    · have h1 : Nat.descFactorial n (n + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_self n)
      simp
    · have hsub : (n : ℝ) * h - (k : ℝ) * h = ((n - k : ℕ) : ℝ) * h := by
        rw [Nat.cast_sub hgt.le]
        ring
      rw [hsub, Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
      ring

/-- Zeroes of the basic polynomials `(x)_k` at lattice points `x_i = i h` for `i < k`. -/
theorem eval_latticePoint_fallingStepPoly_eq_zero (h : ℝ) {i k : ℕ} (hik : i < k) :
    (fallingStepPoly h k).eval (latticePoint h i) = 0 := by
  rw [eval_latticePoint_fallingStepPoly, Nat.descFactorial_eq_zero_iff_lt.mpr hik]
  simp

/-- Eq. `\label{pol}`: for `n ≥ k`, `(n h)_k = n! h^k / (n - k)!`. -/
theorem eval_latticePoint_fallingStepPoly_factorial (h : ℝ) {n k : ℕ} (hkn : k ≤ n) :
    (fallingStepPoly h k).eval (latticePoint h n) =
      (n.factorial : ℝ) * h ^ k / ((n - k).factorial : ℝ) := by
  rw [eval_latticePoint_fallingStepPoly]
  have hfac : ((Nat.descFactorial n k : ℕ) : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
    have hnat : Nat.descFactorial n k * (n - k).factorial = n.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      have hc := Nat.choose_mul_factorial_mul_factorial hkn
      linarith
    exact_mod_cast hnat
  have hne : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff hne]
  calc
    h ^ k * ((Nat.descFactorial n k : ℕ) : ℝ) * ((n - k).factorial : ℝ)
        = (((Nat.descFactorial n k : ℕ) : ℝ) * ((n - k).factorial : ℝ)) * h ^ k := by ring
    _ = (n.factorial : ℝ) * h ^ k := by rw [hfac]

end LatticeAndStepPolys

section NewtonGregory

/-- Finite Newton-Gregory lattice evaluation formula (eq. `\label{un}`):
`u_n = \sum_{k=0}^n \frac{n! h^k}{(n-k)!} \zeta_k`. -/
def latticeFromZeta (h : ℝ) (ζ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.factorial : ℝ) * h ^ k / ((n - k).factorial : ℝ) * ζ k

theorem latticeFromZeta_def (h : ℝ) (ζ : ℕ → ℝ) (n : ℕ) :
    latticeFromZeta h ζ n =
      ∑ k ∈ Finset.range (n + 1), (n.factorial : ℝ) * h ^ k / ((n - k).factorial : ℝ) * ζ k := by
  rfl

/-- Inverse Newton-Gregory coefficients (eq. `\label{zeta}`):
`\zeta_k = h^{-k} \sum_{j=0}^k \frac{(-1)^{k-j}}{j!(k-j)!} u_j`. -/
def zetaCoeff (h : ℝ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  (h ^ k)⁻¹ * ∑ j ∈ Finset.range (k + 1),
    ((-1 : ℝ) ^ (k - j) / ((j.factorial : ℝ) * ((k - j).factorial : ℝ))) * u j

theorem zetaCoeff_def (h : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    zetaCoeff h u k = (h ^ k)⁻¹ * ∑ j ∈ Finset.range (k + 1),
      ((-1 : ℝ) ^ (k - j) / ((j.factorial : ℝ) * ((k - j).factorial : ℝ))) * u j := by
  rfl

/-- Agreement between eq. `\label{un}` and the truncated basic-polynomial expansion on the
lattice. -/
theorem latticeFromZeta_eq_eval_fallingStepPoly (h : ℝ) (ζ : ℕ → ℝ) (n : ℕ) :
    latticeFromZeta h ζ n =
      ∑ k ∈ Finset.range (n + 1), ζ k * (fallingStepPoly h k).eval (latticePoint h n) := by
  rw [latticeFromZeta_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [eval_latticePoint_fallingStepPoly_factorial h hkn]
  ring

/-- Truncation of a formal basic-polynomial series `\sum_{k=0}^\infty \zeta_k (x)_k` at any
cutoff `N > n` equals `latticeFromZeta h ζ n` at lattice point `x_n = n h`. -/
theorem eval_latticePoint_truncUmbral {h : ℝ} (hh : h ≠ 0) (f : PowerSeries ℝ)
    {n N : ℕ} (hn : n < N) :
    (truncUmbral hh (isDeltaOperator_fwdDiffOp hh) N f).eval (latticePoint h n) =
      latticeFromZeta h (fun k ↦ PowerSeries.coeff k f) n := by
  rw [truncUmbral_apply]
  have heval : (∑ k ∈ Finset.range N,
        PowerSeries.coeff k f • basicPoly hh (isDeltaOperator_fwdDiffOp hh) k).eval
        (latticePoint h n) =
      ∑ k ∈ Finset.range N,
        PowerSeries.coeff k f * (fallingStepPoly h k).eval (latticePoint h n) := by
    rw [eval_finset_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Polynomial.eval_smul, basicPoly_fwdDiffOp hh k]
  rw [heval, latticeFromZeta_eq_eval_fallingStepPoly]
  rw [← Finset.sum_subset (Finset.range_mono hn)]
  intro k _ hnot
  have hnk : n < k := by
    by_contra hle
    exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_lt hle)))
  rw [eval_latticePoint_fallingStepPoly_eq_zero h hnk, mul_zero]

private lemma choose_eq_factorial_div (n k : ℕ) (hkn : k ≤ n) :
    (Nat.choose n k : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  have hnat : Nat.choose n k * (k.factorial * (n - k).factorial) = n.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial hkn
    linarith
  have hne : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [eq_div_iff hne]
  exact_mod_cast hnat

/-- Mutual equivalence between the Newton-Gregory lattice expansion (eq. `\label{un}`) and its
coefficient inversion formula (eq. `\label{zeta}`) for `h ≠ 0`. -/
theorem newtonGregory_inversion_iff {h : ℝ} (hh : h ≠ 0) (u ζ : ℕ → ℝ) :
    (∀ n, u n = latticeFromZeta h ζ n) ↔ (∀ k, ζ k = zetaCoeff h u k) := by
  let w : ℕ → ℝ := fun k ↦ (k.factorial : ℝ) * h ^ k * ζ k
  have hu_rw : ∀ n, latticeFromZeta h ζ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * w k := by
    intro n
    rw [latticeFromZeta_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [choose_eq_factorial_div n k hkn]
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnk0 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    dsimp only [w]
    field_simp
  have hw_rw : ∀ k, (ζ k = zetaCoeff h u k) ↔
      (w k = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * u j) := by
    intro k
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow : h ^ k ≠ 0 := pow_ne_zero k hh
    have hsum_eq : ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * u j =
        (k.factorial : ℝ) * (h ^ k * zetaCoeff h u k) := by
      rw [zetaCoeff_def, ← mul_assoc (h ^ k), mul_inv_cancel₀ hpow, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [choose_eq_factorial_div k j hjk]
      have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hkj0 : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    rw [hsum_eq]
    constructor
    · intro hζ
      dsimp only [w]
      rw [hζ]
      ring
    · intro hw
      dsimp only [w] at hw
      apply mul_left_cancel₀ hk0
      apply mul_left_cancel₀ hpow
      calc
        h ^ k * ((k.factorial : ℝ) * ζ k) = (k.factorial : ℝ) * h ^ k * ζ k := by ring
        _ = (k.factorial : ℝ) * (h ^ k * zetaCoeff h u k) := hw
        _ = h ^ k * ((k.factorial : ℝ) * zetaCoeff h u k) := by ring
  have hinv := binomial_inversion_iff u w
  constructor
  · intro hu k
    have hu' : ∀ n, u n = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * w k :=
      fun n ↦ (hu n).trans (hu_rw n)
    exact (hw_rw k).mpr (hinv.mp hu' k)
  · intro hζ n
    have hw' : ∀ k, w k = ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * u j :=
      fun k ↦ (hw_rw k).mp (hζ k)
    exact (hinv.mpr hw' n).trans (hu_rw n).symm

/-- Reconstructing any sequence `u` from its Newton-Gregory coefficients `zetaCoeff h u`. -/
theorem latticeFromZeta_zetaCoeff {h : ℝ} (hh : h ≠ 0) (u : ℕ → ℝ) (n : ℕ) :
    latticeFromZeta h (zetaCoeff h u) n = u n :=
  ((newtonGregory_inversion_iff hh u (zetaCoeff h u)).mpr (fun _ ↦ rfl) n).symm

/-- Extracting Newton-Gregory coefficients from `latticeFromZeta h ζ` recovers `ζ`. -/
theorem zetaCoeff_latticeFromZeta {h : ℝ} (hh : h ≠ 0) (ζ : ℕ → ℝ) (k : ℕ) :
    zetaCoeff h (latticeFromZeta h ζ) k = ζ k :=
  ((newtonGregory_inversion_iff hh (latticeFromZeta h ζ) ζ).mp (fun _ ↦ rfl) k).symm

end NewtonGregory

section DiscreteDerivatives

/-- First forward discrete derivative on lattice sequences: `Δ u_n = (u_{n+1} - u_n) / h`. -/
def seqFwdDiff (h : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (u (n + 1) - u n) / h

theorem seqFwdDiff_def (h : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    seqFwdDiff h u n = (u (n + 1) - u n) / h := by
  rfl

/-- Second forward discrete derivative on lattice sequences:
`Δ² u_n = (u_{n+2} - 2 u_{n+1} + u_n) / h^2`. -/
def seqFwdDiffTwo (h : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (u (n + 2) - 2 * u (n + 1) + u n) / h ^ 2

theorem seqFwdDiffTwo_def (h : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    seqFwdDiffTwo h u n = (u (n + 2) - 2 * u (n + 1) + u n) / h ^ 2 := by
  rfl

/-- Iterating `seqFwdDiff h` twice gives `seqFwdDiffTwo h`. -/
theorem seqFwdDiff_seqFwdDiff (h : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    seqFwdDiff h (seqFwdDiff h u) n = seqFwdDiffTwo h u n := by
  rw [seqFwdDiff_def, seqFwdDiff_def, seqFwdDiff_def, seqFwdDiffTwo_def]
  ring

/-- Polynomial evaluation identity: `eval (latticePoint h n) (fwdDiffOp h P)` equals
`(P.eval (latticePoint h (n + 1)) - P.eval (latticePoint h n)) / h`. -/
theorem eval_latticePoint_fwdDiffOp (h : ℝ) (P : ℝ[X]) (n : ℕ) :
    (fwdDiffOp h P).eval (latticePoint h n) =
      (P.eval (latticePoint h (n + 1)) - P.eval (latticePoint h n)) / h := by
  rw [fwdDiffOp_apply, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_sub, shiftOp_eval,
    latticePoint_def, latticePoint_def]
  have hpt : (n : ℝ) * h + h = ((n + 1 : ℕ) : ℝ) * h := by
    push_cast
    ring
  rw [hpt, div_eq_inv_mul]

/-- Evaluating the polynomial truncation of `PowerSeries.mk (zetaCoeff h u)` at `n + 1` gives
`seqFwdDiff h u n` under `fwdDiffOp h`. -/
theorem eval_latticePoint_fwdDiffOp_truncUmbral {h : ℝ} (hh : h ≠ 0) (u : ℕ → ℝ)
    {n N : ℕ} (hn : n + 1 < N) :
    (fwdDiffOp h (truncUmbral hh (isDeltaOperator_fwdDiffOp hh) N
        (PowerSeries.mk (zetaCoeff h u)))).eval (latticePoint h n) =
      seqFwdDiff h u n := by
  rw [eval_latticePoint_fwdDiffOp, eval_latticePoint_truncUmbral hh _ hn,
    eval_latticePoint_truncUmbral hh _ (Nat.lt_of_succ_lt hn), seqFwdDiff_def]
  simp only [PowerSeries.coeff_mk, latticeFromZeta_zetaCoeff hh]

/-- Newton-Gregory coefficients of `seqFwdDiff h u` satisfy `\zeta'_j = (j + 1) \zeta_{j+1}`. -/
theorem zetaCoeff_seqFwdDiff {h : ℝ} (hh : h ≠ 0) (u : ℕ → ℝ) (j : ℕ) :
    zetaCoeff h (seqFwdDiff h u) j = ((j + 1 : ℕ) : ℝ) * zetaCoeff h u (j + 1) := by
  have hder : ∀ n, seqFwdDiff h u n =
      latticeFromZeta h (fun k ↦ ((k + 1 : ℕ) : ℝ) * zetaCoeff h u (k + 1)) n := by
    intro n
    let F : PowerSeries ℝ := PowerSeries.mk (zetaCoeff h u)
    have h1 := eval_latticePoint_fwdDiffOp_truncUmbral hh u (n := n) (N := n + 2) (by omega)
    have h2 : fwdDiffOp h (truncUmbral hh (isDeltaOperator_fwdDiffOp hh) (n + 2) F) =
        truncUmbral hh (isDeltaOperator_fwdDiffOp hh) (n + 1) (PowerSeries.derivative F) :=
      truncUmbral_derivative hh (isDeltaOperator_fwdDiffOp hh) (n + 1) F
    have h3 : (truncUmbral hh (isDeltaOperator_fwdDiffOp hh) (n + 1)
          (PowerSeries.derivative F)).eval (latticePoint h n) =
        latticeFromZeta h (fun k ↦ PowerSeries.coeff k (PowerSeries.derivative F)) n :=
      eval_latticePoint_truncUmbral hh (PowerSeries.derivative F) (Nat.lt_succ_self n)
    have hcoeff : ∀ k, PowerSeries.coeff k (PowerSeries.derivative F) =
        ((k + 1 : ℕ) : ℝ) * zetaCoeff h u (k + 1) := by
      intro k
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
      push_cast
      ring
    rw [← h1, h2, h3]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [hcoeff k]
  exact ((newtonGregory_inversion_iff hh (seqFwdDiff h u)
    (fun k ↦ ((k + 1 : ℕ) : ℝ) * zetaCoeff h u (k + 1))).mp hder j).symm

/-- Newton-Gregory coefficients of `seqFwdDiffTwo h u` satisfy
`\zeta''_j = (j + 2)(j + 1) \zeta_{j+2}`. -/
theorem zetaCoeff_seqFwdDiffTwo {h : ℝ} (hh : h ≠ 0) (u : ℕ → ℝ) (j : ℕ) :
    zetaCoeff h (seqFwdDiffTwo h u) j =
      ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * zetaCoeff h u (j + 2) := by
  rw [← funext (seqFwdDiff_seqFwdDiff h u), zetaCoeff_seqFwdDiff hh, zetaCoeff_seqFwdDiff hh]
  ring

/-- Eq. `\label{firstder}`: first discrete derivative in the basic polynomial basis,
`\Delta u_n = \sum_{j=0}^{n+1} j \zeta_j p_{j-1}(nh)`. -/
theorem seqFwdDiff_eq_sum_zeta {h : ℝ} (hh : h ≠ 0) (u : ℕ → ℝ) (n : ℕ) :
    seqFwdDiff h u n = ∑ j ∈ Finset.range (n + 2),
      (j : ℝ) * zetaCoeff h u j * (fallingStepPoly h (j - 1)).eval (latticePoint h n) := by
  symm
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have hinv := latticeFromZeta_zetaCoeff hh (seqFwdDiff h u) n
  rw [← hinv, latticeFromZeta_eq_eval_fallingStepPoly]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zetaCoeff_seqFwdDiff hh u j, Nat.add_sub_cancel]

/-- Eq. `\label{secondder}`: second discrete derivative in the basic polynomial basis,
`\Delta^2 u_n = \sum_{j=0}^{n+2} j(j-1) \zeta_j p_{j-2}(nh)`. -/
theorem seqFwdDiffTwo_eq_sum_zeta {h : ℝ} (hh : h ≠ 0) (u : ℕ → ℝ) (n : ℕ) :
    seqFwdDiffTwo h u n = ∑ j ∈ Finset.range (n + 3),
      (j : ℝ) * ((j : ℝ) - 1) * zetaCoeff h u j *
        (fallingStepPoly h (j - 2)).eval (latticePoint h n) := by
  symm
  rw [Finset.sum_range_succ']
  have h0 : ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) * zetaCoeff h u 0 *
      (fallingStepPoly h (0 - 2)).eval (latticePoint h n) = 0 := by simp
  rw [h0, add_zero, Finset.sum_range_succ']
  have h1 : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) * zetaCoeff h u 1 *
      (fallingStepPoly h (1 - 2)).eval (latticePoint h n) = 0 := by simp
  rw [h1, add_zero]
  have hinv := latticeFromZeta_zetaCoeff hh (seqFwdDiffTwo h u) n
  rw [← hinv, latticeFromZeta_eq_eval_fallingStepPoly]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zetaCoeff_seqFwdDiffTwo hh u j]
  have hj2 : j + 2 - 2 = j := Nat.add_sub_cancel j 2
  rw [hj2]
  have hcast : ((j + 2 : ℕ) : ℝ) - 1 = ((j + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcast]

end DiscreteDerivatives

section LatticeRotaAlgebra

/-- Lattice Rota `*`-product `(u * v)_n` obtained by multiplying the Newton-Gregory power series
of `u` and `v` and evaluating at `x_n = n h`. -/
def latticeRotaMul (h : ℝ) (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  latticeFromZeta h
    (fun r ↦ PowerSeries.coeff r (PowerSeries.mk (zetaCoeff h u) * PowerSeries.mk (zetaCoeff h v)))
    n

theorem latticeRotaMul_def (h : ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    latticeRotaMul h u v n = latticeFromZeta h (fun r ↦ PowerSeries.coeff r
      (PowerSeries.mk (zetaCoeff h u) * PowerSeries.mk (zetaCoeff h v))) n := by
  rfl

private lemma eval_umbralEquiv_fwdDiffOp {h : ℝ} (hh : h ≠ 0) (P : ℝ[X]) (n : ℕ) :
    (umbralEquiv hh (isDeltaOperator_fwdDiffOp hh) P).eval (latticePoint h n) =
      ∑ r ∈ Finset.range (n + 1),
        P.coeff r * (fallingStepPoly h r).eval (latticePoint h n) := by
  let N := max n P.natDegree
  have hP : P = ∑ r ∈ Finset.range (N + 1), P.coeff r • X ^ r := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right n P.natDegree)))]
    · have hs := Polynomial.as_sum_range_C_mul_X_pow P
      conv_lhs => rw [hs]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Polynomial.smul_eq_C_mul]
    · intro r _ hnot
      have hgt : P.natDegree < r := by
        by_contra hle
        exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_lt hle)))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_smul]
  conv_lhs => rw [hP]
  rw [map_sum, eval_finset_sum]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left n P.natDegree)))]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, umbralEquiv_X_pow, Polynomial.eval_smul, smul_eq_mul, basicPoly_fwdDiffOp hh r]
  · intro r _ hnot
    have hgt : n < r := by
      by_contra hle
      exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_lt hle)))
    rw [map_smul, umbralEquiv_X_pow, Polynomial.eval_smul, smul_eq_mul, basicPoly_fwdDiffOp hh r,
      eval_latticePoint_fallingStepPoly_eq_zero h hgt, mul_zero]

/-- Agreement between `latticeRotaMul` and `UmbralAlgebra.rotaMul` evaluated at `x_n = n h`. -/
theorem latticeRotaMul_eq_eval_rotaMul {h : ℝ} (hh : h ≠ 0) (u v : ℕ → ℝ) (n : ℕ) :
    latticeRotaMul h u v n =
      (rotaMul hh (isDeltaOperator_fwdDiffOp hh)
        (truncUmbral hh (isDeltaOperator_fwdDiffOp hh) (n + 1) (PowerSeries.mk (zetaCoeff h u)))
        (truncUmbral hh (isDeltaOperator_fwdDiffOp hh) (n + 1)
          (PowerSeries.mk (zetaCoeff h v)))).eval (latticePoint h n) := by
  let hQ := isDeltaOperator_fwdDiffOp hh
  let F : PowerSeries ℝ := PowerSeries.mk (zetaCoeff h u)
  let G : PowerSeries ℝ := PowerSeries.mk (zetaCoeff h v)
  have hrota : rotaMul hh hQ (truncUmbral hh hQ (n + 1) F) (truncUmbral hh hQ (n + 1) G) =
      umbralEquiv hh hQ (PowerSeries.trunc (n + 1) F * PowerSeries.trunc (n + 1) G) := by
    simp [rotaMul_def, truncUmbral_def]
  rw [hrota, eval_umbralEquiv_fwdDiffOp hh, latticeRotaMul_def,
    latticeFromZeta_eq_eval_fallingStepPoly]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hc : (PowerSeries.trunc (n + 1) F * PowerSeries.trunc (n + 1) G).coeff r =
      PowerSeries.coeff r (F * G) := by
    rw [Polynomial.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hadd : x.1 + x.2 = r := Finset.mem_antidiagonal.mp hx
    have hx1 : x.1 < n + 1 := by omega
    have hx2 : x.2 < n + 1 := by omega
    have ht1 : (PowerSeries.trunc (n + 1) F).coeff x.1 = PowerSeries.coeff x.1 F := by
      rw [PowerSeries.coeff_trunc]
      simp [hx1]
    have ht2 : (PowerSeries.trunc (n + 1) G).coeff x.2 = PowerSeries.coeff x.2 G := by
      rw [PowerSeries.coeff_trunc]
      simp [hx2]
    rw [ht1, ht2]
  rw [hc]

/-- Newton-Gregory coefficients of `latticeRotaMul h u v` equal the Cauchy product of the
Newton-Gregory coefficients of `u` and `v`. -/
theorem zetaCoeff_latticeRotaMul {h : ℝ} (hh : h ≠ 0) (u v : ℕ → ℝ) (r : ℕ) :
    zetaCoeff h (latticeRotaMul h u v) r =
      PowerSeries.coeff r (PowerSeries.mk (zetaCoeff h u) * PowerSeries.mk (zetaCoeff h v)) :=
  zetaCoeff_latticeFromZeta hh _ r

/-- Commutativity of the lattice `*`-product. -/
theorem latticeRotaMul_comm (h : ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    latticeRotaMul h u v n = latticeRotaMul h v u n := by
  simp [latticeRotaMul_def, mul_comm]

/-- Associativity of the lattice `*`-product for `h ≠ 0`. -/
theorem latticeRotaMul_assoc {h : ℝ} (hh : h ≠ 0) (u v w : ℕ → ℝ) (n : ℕ) :
    latticeRotaMul h (latticeRotaMul h u v) w n =
      latticeRotaMul h u (latticeRotaMul h v w) n := by
  have hz1 : PowerSeries.mk (zetaCoeff h (latticeRotaMul h u v)) =
      PowerSeries.mk (zetaCoeff h u) * PowerSeries.mk (zetaCoeff h v) := by
    ext r
    simp [zetaCoeff_latticeRotaMul hh]
  have hz2 : PowerSeries.mk (zetaCoeff h (latticeRotaMul h v w)) =
      PowerSeries.mk (zetaCoeff h v) * PowerSeries.mk (zetaCoeff h w) := by
    ext r
    simp [zetaCoeff_latticeRotaMul hh]
  simp only [latticeRotaMul_def, hz1, hz2, mul_assoc]

/-- Leibniz rule on the uniform lattice (eq. `\label{der}`):
`Δ (u *_Δ v)_n = (Δ u *_Δ v)_n + (u *_Δ Δ v)_n`. -/
theorem seqFwdDiff_latticeRotaMul {h : ℝ} (hh : h ≠ 0) (u v : ℕ → ℝ) (n : ℕ) :
    seqFwdDiff h (latticeRotaMul h u v) n =
      latticeRotaMul h (seqFwdDiff h u) v n + latticeRotaMul h u (seqFwdDiff h v) n := by
  let F : PowerSeries ℝ := PowerSeries.mk (zetaCoeff h u)
  let G : PowerSeries ℝ := PowerSeries.mk (zetaCoeff h v)
  have hF' : PowerSeries.mk (zetaCoeff h (seqFwdDiff h u)) = PowerSeries.derivative F := by
    ext k
    rw [PowerSeries.coeff_mk, zetaCoeff_seqFwdDiff hh, PowerSeries.coeff_derivative,
      PowerSeries.coeff_mk]
    push_cast
    ring
  have hG' : PowerSeries.mk (zetaCoeff h (seqFwdDiff h v)) = PowerSeries.derivative G := by
    ext k
    rw [PowerSeries.coeff_mk, zetaCoeff_seqFwdDiff hh, PowerSeries.coeff_derivative,
      PowerSeries.coeff_mk]
    push_cast
    ring
  have hder : ∀ m, seqFwdDiff h (latticeRotaMul h u v) m =
      latticeFromZeta h (fun r ↦ PowerSeries.coeff r (PowerSeries.derivative (F * G))) m := by
    intro m
    rw [← latticeFromZeta_zetaCoeff hh (seqFwdDiff h (latticeRotaMul h u v)) m]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [zetaCoeff_seqFwdDiff hh, zetaCoeff_latticeRotaMul hh]
    have hcoeff : PowerSeries.coeff r (PowerSeries.derivative (F * G)) =
        ((r + 1 : ℕ) : ℝ) * PowerSeries.coeff (r + 1) (F * G) := by
      rw [PowerSeries.coeff_derivative]
      push_cast
      ring
    dsimp only
    rw [hcoeff]
  have hleib : PowerSeries.derivative (F * G) =
      PowerSeries.derivative F * G + F * PowerSeries.derivative G := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm G, add_comm]
  rw [hder n, hleib]
  simp only [latticeRotaMul_def, hF', hG', latticeFromZeta_def, map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Newton-Gregory coefficients of `(p_d(n h))_{n ∈ ℕ}` are the standard basis vector `δ_{k,d}`. -/
theorem zetaCoeff_eval_fallingStepPoly {h : ℝ} (hh : h ≠ 0) (d k : ℕ) :
    zetaCoeff h (fun n ↦ (fallingStepPoly h d).eval (latticePoint h n)) k =
      if k = d then 1 else 0 := by
  have hval : ∀ n, (fallingStepPoly h d).eval (latticePoint h n) =
      latticeFromZeta h (fun r ↦ if r = d then 1 else 0) n := by
    intro n
    rw [latticeFromZeta_eq_eval_fallingStepPoly]
    by_cases hdn : d ≤ n
    · simp [hdn, Finset.sum_ite_eq']
    · have hnd : n < d := Nat.lt_of_not_ge hdn
      rw [eval_latticePoint_fallingStepPoly_eq_zero h hnd]
      symm
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hrd : r ≠ d := by omega
      simp [hrd]
  exact ((newtonGregory_inversion_iff hh _ (fun r ↦ if r = d then 1 else 0)).mp hval k).symm

/-- Lattice Rota product `p_1 *_Δ Δ u` evaluated at `x_n = n h`. -/
theorem latticeRotaMul_fallingStepOne_seqFwdDiff {h : ℝ} (hh : h ≠ 0) (u : ℕ → ℝ) (n : ℕ) :
    latticeRotaMul h (fun m ↦ (fallingStepPoly h 1).eval (latticePoint h m)) (seqFwdDiff h u) n =
      ∑ k ∈ Finset.range (n + 1),
        (k : ℝ) * zetaCoeff h u k * (fallingStepPoly h k).eval (latticePoint h n) := by
  rw [latticeRotaMul_def, latticeFromZeta_eq_eval_fallingStepPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp1 : PowerSeries.mk (zetaCoeff h
        (fun m ↦ (fallingStepPoly h 1).eval (latticePoint h m))) =
      (PowerSeries.X : PowerSeries ℝ) := by
    ext r
    rw [PowerSeries.coeff_mk, zetaCoeff_eval_fallingStepPoly hh 1 r, PowerSeries.coeff_X]
  have hdu : PowerSeries.mk (zetaCoeff h (seqFwdDiff h u)) =
      PowerSeries.derivative (PowerSeries.mk (zetaCoeff h u)) := by
    ext r
    rw [PowerSeries.coeff_mk, zetaCoeff_seqFwdDiff hh, PowerSeries.coeff_derivative,
      PowerSeries.coeff_mk]
    push_cast
    ring
  rw [hp1, hdu]
  congr 1
  rcases k with _ | k
  · simp [PowerSeries.coeff_zero_X_mul]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
    push_cast
    ring

/-- Lattice Rota product `p_2 *_Δ Δ² u` evaluated at `x_n = n h`. -/
theorem latticeRotaMul_fallingStepTwo_seqFwdDiffTwo {h : ℝ} (hh : h ≠ 0) (u : ℕ → ℝ) (n : ℕ) :
    latticeRotaMul h (fun m ↦ (fallingStepPoly h 2).eval (latticePoint h m))
        (seqFwdDiffTwo h u) n =
      ∑ k ∈ Finset.range (n + 1),
        (k : ℝ) * ((k : ℝ) - 1) * zetaCoeff h u k *
          (fallingStepPoly h k).eval (latticePoint h n) := by
  rw [latticeRotaMul_def, latticeFromZeta_eq_eval_fallingStepPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp2 : PowerSeries.mk (zetaCoeff h
      (fun m ↦ (fallingStepPoly h 2).eval (latticePoint h m))) =
      (PowerSeries.X : PowerSeries ℝ) ^ 2 := by
    ext r
    rw [PowerSeries.coeff_mk, zetaCoeff_eval_fallingStepPoly hh 2 r, PowerSeries.coeff_X_pow]
  have hd2u : PowerSeries.mk (zetaCoeff h (seqFwdDiffTwo h u)) =
      PowerSeries.derivative (PowerSeries.derivative (PowerSeries.mk (zetaCoeff h u))) := by
    ext r
    rw [PowerSeries.coeff_mk, zetaCoeff_seqFwdDiffTwo hh, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
    push_cast
    ring
  rw [hp2, hd2u, pow_two, mul_assoc]
  congr 1
  rcases k with _ | _ | k
  · simp [PowerSeries.coeff_zero_X_mul]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
    ring
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
    push_cast
    ring

end LatticeRotaAlgebra

end Papers.arxiv_2507_05040

end
