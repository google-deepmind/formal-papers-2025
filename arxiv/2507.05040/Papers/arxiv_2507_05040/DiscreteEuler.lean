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

public import Papers.arxiv_2507_05040.LatticeCalculus
public import Papers.arxiv_2507_05040.BinomialIdentities
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Derivation and Continuous Limit of the Discrete Euler Equation (Sections 4.1–4.2)

This module formalizes Sections 4.1 and 4.2 of Rodríguez and Tempesta (`arXiv:2507.05040v1`):

1. Continuous homogeneous Euler differential equation `\label{hom}` and indicial polynomial
   `\label{indicial}`.
2. Full step-by-step Rota-algebra derivation from `\label{lin}` through eqs. (23)–(26),
   `\label{main}`, the matrix coefficients `c_{n,j}` (eqs. (28)–(32)), and eq. (33) to
   Definition `\label{DE}` (the three-point discrete Euler equation `IsDiscreteEulerSol`).
3. Continuous limit `h → 0, n h → x`: rewriting eq. `\label{DE}` via backward first and
   second difference quotients (eq. (35)) and proving convergence to the continuous Euler
   differential operator for any `C²` function near `x ≠ 0`.

## Main declarations

- `IsContinuousEulerSol`, `indicial`: continuous Euler ODE (`\label{hom}`) and indicial
  polynomial (`\label{indicial}`).
- `rotaEulerExpr`, `discreteEulerMatrixCoeff`, `discreteEulerLHS`, `IsDiscreteEulerSol`:
  Rota-algebra Euler expression (`\label{lin}`), reduction matrix (`\label{main}`), and discrete
  Euler equation (Definition `\label{DE}`).
- `rotaEulerExpr_eq_discreteEulerLHS`, `isDiscreteEulerSol_iff_rotaEulerExpr`: full derivation
  equivalence across `\label{lin}`–`\label{DE}`.
- `discreteEuler_continuous_limit`: continuous limit `h → 0, n h → x` recovering `\label{hom}`.

## Source correspondence

- Section 4 (`\label{sec4}`), Sections 4.1–4.2, eqs. `\label{hom}`, `\label{lin}`, (23)–(26),
  `\label{indicial}`, `\label{main}`, (28)–(33), Definition `\label{DE}`, and eqs. (35)–(36)
  in `OCNMP_RT_finale_submitted_21_jan_2024.tex` (`arXiv:2507.05040v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_05040

open Polynomial Polynomial.Rota Filter Topology
open scoped ContDiff

section Derivation

/-- Continuous homogeneous Euler ODE (`\label{hom}`):
`x^2 u''(x) + a x u'(x) + b u(x) = 0` for all `x ∈ S`. -/
def IsContinuousEulerSol (a b : ℝ) (u : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, x ^ 2 * deriv (deriv u) x + a * x * deriv u x + b * u x = 0

theorem isContinuousEulerSol_def (a b : ℝ) (u : ℝ → ℝ) (S : Set ℝ) :
    IsContinuousEulerSol a b u S ↔
      ∀ x ∈ S, x ^ 2 * deriv (deriv u) x + a * x * deriv u x + b * u x = 0 := by
  rfl

/-- Indicial polynomial `\Lambda_x = x(x - 1) + a x + b` (`\label{indicial}`). -/
def indicial (a b x : ℝ) : ℝ :=
  x * (x - 1) + a * x + b

theorem indicial_def (a b x : ℝ) :
    indicial a b x = x * (x - 1) + a * x + b := by
  rfl

/-- Rota-algebra discretization of the Euler operator evaluated at `x_n = n h` (eq. `\label{lin}`):
`(p_2 *_Δ Δ² u)_n + a (p_1 *_Δ Δ u)_n + b u_n`. -/
def rotaEulerExpr (h a b : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  latticeRotaMul h (fun m ↦ (fallingStepPoly h 2).eval (latticePoint h m)) (seqFwdDiffTwo h u) n +
    a * latticeRotaMul h (fun m ↦ (fallingStepPoly h 1).eval (latticePoint h m))
      (seqFwdDiff h u) n +
    b * u n

theorem rotaEulerExpr_def (h a b : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    rotaEulerExpr h a b u n =
      latticeRotaMul h (fun m ↦ (fallingStepPoly h 2).eval (latticePoint h m))
          (seqFwdDiffTwo h u) n +
        a * latticeRotaMul h (fun m ↦ (fallingStepPoly h 1).eval (latticePoint h m))
          (seqFwdDiff h u) n +
        b * u n := by
  rfl

/-- Eq. (23): writing `rotaEulerExpr` in factorial-fraction form (with vanishing negative-factorial
terms per footnote 1). -/
theorem rotaEulerExpr_eq_factorial_sum {h : ℝ} (hh : h ≠ 0) (a b : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    rotaEulerExpr h a b u n =
      ∑ k ∈ Finset.range (n + 1),
        ((if 2 ≤ k then ((k - 2).factorial : ℝ)⁻¹ else 0) +
          a * (if 1 ≤ k then ((k - 1).factorial : ℝ)⁻¹ else 0) +
          b * (k.factorial : ℝ)⁻¹) *
          (k.factorial : ℝ) * zetaCoeff h u k * (fallingStepPoly h k).eval (latticePoint h n) := by
  rw [rotaEulerExpr_def, latticeRotaMul_fallingStepTwo_seqFwdDiffTwo hh,
    latticeRotaMul_fallingStepOne_seqFwdDiff hh]
  have hu : u n = ∑ k ∈ Finset.range (n + 1),
      zetaCoeff h u k * (fallingStepPoly h k).eval (latticePoint h n) := by
    rw [← latticeFromZeta_eq_eval_fallingStepPoly, latticeFromZeta_zetaCoeff hh]
  conv_lhs =>
    rw [hu, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rcases k with _ | _ | k
  · simp
  · simp
    ring
  · have h2 : 2 ≤ k + 2 := by omega
    have h1 : 1 ≤ k + 2 := by omega
    have hk1 : ((k + 2 - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk2 : ((k + 2 - 2).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : (k + 2).factorial = (k + 2) * (k + 1) * k.factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
    have hf1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    simp only [h2, h1, ite_true]
    have hsub1 : k + 2 - 1 = k + 1 := by omega
    have hsub2 : k + 2 - 2 = k := by omega
    rw [hsub1, hsub2, hf2, hf1]
    push_cast
    field_simp
    ring

/-- Eq. (24): indicial-polynomial expansion `\sum_{k=0}^n \Lambda_k \zeta_k p_k(n h)`. -/
theorem rotaEulerExpr_eq_indicial_sum {h : ℝ} (hh : h ≠ 0) (a b : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    rotaEulerExpr h a b u n =
      ∑ k ∈ Finset.range (n + 1),
        indicial a b k * zetaCoeff h u k * (fallingStepPoly h k).eval (latticePoint h n) := by
  rw [rotaEulerExpr_def, latticeRotaMul_fallingStepTwo_seqFwdDiffTwo hh,
    latticeRotaMul_fallingStepOne_seqFwdDiff hh]
  have hu : u n = ∑ k ∈ Finset.range (n + 1),
      zetaCoeff h u k * (fallingStepPoly h k).eval (latticePoint h n) := by
    rw [← latticeFromZeta_eq_eval_fallingStepPoly, latticeFromZeta_zetaCoeff hh]
  conv_lhs =>
    rw [hu, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [indicial_def]
  ring

private lemma choose_mul_choose_eq_factorial (n k j : ℕ) (hk : k ≤ n) (hj : j ≤ k) :
    (Nat.choose n k : ℝ) * (Nat.choose k j : ℝ) =
      (n.factorial : ℝ) /
        ((j.factorial : ℝ) * ((k - j).factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  have h1 : Nat.choose n k * (k.factorial * (n - k).factorial) = n.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial hk
    linarith
  have h2 : Nat.choose k j * (j.factorial * (k - j).factorial) = k.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial hj
    linarith
  have hne : (j.factorial : ℝ) * ((k - j).factorial : ℝ) * ((n - k).factorial : ℝ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff hne]
  have hnat : Nat.choose n k * Nat.choose k j *
      (j.factorial * (k - j).factorial * (n - k).factorial) = n.factorial := by
    calc
      Nat.choose n k * Nat.choose k j * (j.factorial * (k - j).factorial * (n - k).factorial)
          = Nat.choose n k * ((Nat.choose k j * (j.factorial * (k - j).factorial)) *
              (n - k).factorial) := by ring
      _ = Nat.choose n k * (k.factorial * (n - k).factorial) := by rw [h2]
      _ = n.factorial := h1
  exact_mod_cast hnat

/-- Eq. (25): substituting eqs. `\label{pol}` and `\label{zeta}` cancels `h` and yields the
double binomial sum `\sum_{k=0}^n \sum_{j=0}^k (-1)^{k-j} \Lambda_k \binom{n}{k} \binom{k}{j} u_j`.
-/
theorem rotaEulerExpr_eq_double_sum_choose {h : ℝ} (hh : h ≠ 0) (a b : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    rotaEulerExpr h a b u n =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * indicial a b k * (Nat.choose n k : ℝ) * (Nat.choose k j : ℝ) *
          u j := by
  rw [rotaEulerExpr_eq_indicial_sum hh]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [zetaCoeff_def, eval_latticePoint_fallingStepPoly_factorial h hkn]
  have hpow : h ^ k ≠ 0 := pow_ne_zero k hh
  have hfactor : indicial a b k * ((h ^ k)⁻¹ * ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ (k - j) / ((j.factorial : ℝ) * ((k - j).factorial : ℝ))) * u j) *
        ((n.factorial : ℝ) * h ^ k / ((n - k).factorial : ℝ)) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * indicial a b k *
          ((n.factorial : ℝ) / ((j.factorial : ℝ) * ((k - j).factorial : ℝ) *
            ((n - k).factorial : ℝ))) * u j := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne1 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  rw [hfactor]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← choose_mul_choose_eq_factorial n k j hkn hjk]
  ring

/-- Eq. (26): interchanging the order of summation in eq. (25). -/
theorem rotaEulerExpr_eq_swapped_sum {h : ℝ} (hh : h ≠ 0) (a b : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    rotaEulerExpr h a b u n =
      ∑ j ∈ Finset.range (n + 1),
        (∑ k ∈ Finset.Icc j n,
          (-1 : ℝ) ^ (k - j) * indicial a b k *
            (Nat.choose n k : ℝ) * (Nat.choose k j : ℝ)) * u j := by
  rw [rotaEulerExpr_eq_double_sum_choose hh]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro ⟨k, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    exact ⟨by omega, ⟨by omega, by omega⟩⟩
  · intro ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ heq
    cases heq
    rfl
  · intro ⟨j, k⟩ hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
    refine ⟨⟨k, j⟩, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · intro ⟨k, j⟩ _
    rfl

/-- Matrix coefficients `c_{nj} = \sum_{k=0}^{n-j} (-1)^k \binom{n-j}{k} \Lambda_{k+j}`
of eq. `\label{main}` (eq. (28)). -/
def discreteEulerMatrixCoeff (a b : ℝ) (n j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n - j + 1),
    (-1 : ℝ) ^ k * (Nat.choose (n - j) k : ℝ) * indicial a b (k + j)

theorem discreteEulerMatrixCoeff_def (a b : ℝ) (n j : ℕ) :
    discreteEulerMatrixCoeff a b n j =
      ∑ k ∈ Finset.range (n - j + 1),
        (-1 : ℝ) ^ k * (Nat.choose (n - j) k : ℝ) * indicial a b (k + j) := by
  rfl

/-- Agreement between eq. (28) indexed from `0` to `n - j` and the shifted sum from `j` to `n`. -/
theorem discreteEulerMatrixCoeff_eq_Icc (a b : ℝ) {n j : ℕ} (hjn : j ≤ n) :
    discreteEulerMatrixCoeff a b n j =
      ∑ k ∈ Finset.Icc j n,
        (-1 : ℝ) ^ (k - j) * (Nat.choose (n - j) (k - j) : ℝ) * indicial a b k := by
  rw [discreteEulerMatrixCoeff_def]
  symm
  refine Finset.sum_nbij (fun k ↦ k - j) ?_ ?_ ?_ ?_
  · intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 : j ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
    have h2 : j ≤ k₂ := (Finset.mem_Icc.mp hk₂).1
    dsimp only at heq
    omega
  · intro m hm
    have hm' : m ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    refine ⟨m + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    dsimp only
    omega
  · intro k hk
    have hjk : j ≤ k := (Finset.mem_Icc.mp hk).1
    have hadd : ((k - j : ℕ) : ℝ) + (j : ℝ) = (k : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hjk
    rw [hadd]

/-- Eq. `\label{main}`: `rotaEulerExpr h a b u n = \sum_{j=0}^n \binom{n}{j} c_{nj} u_j`. -/
theorem rotaEulerExpr_eq_main {h : ℝ} (hh : h ≠ 0) (a b : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    rotaEulerExpr h a b u n =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℝ) * discreteEulerMatrixCoeff a b n j * u j := by
  rw [rotaEulerExpr_eq_swapped_sum hh]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [discreteEulerMatrixCoeff_eq_Icc a b hjn, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hjk : j ≤ k := (Finset.mem_Icc.mp hk).1
  have hc : (Nat.choose n k : ℝ) * (Nat.choose k j : ℝ) =
      (Nat.choose n j : ℝ) * (Nat.choose (n - j) (k - j) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := n) hjk
  calc
    (-1 : ℝ) ^ (k - j) * indicial a b k * (Nat.choose n k : ℝ) * (Nat.choose k j : ℝ) * u j
        = (-1 : ℝ) ^ (k - j) * indicial a b k *
            ((Nat.choose n k : ℝ) * (Nat.choose k j : ℝ)) * u j := by ring
    _ = (-1 : ℝ) ^ (k - j) * indicial a b k *
          ((Nat.choose n j : ℝ) * (Nat.choose (n - j) (k - j) : ℝ)) * u j := by rw [hc]
    _ = (Nat.choose n j : ℝ) *
          ((-1 : ℝ) ^ (k - j) * (Nat.choose (n - j) (k - j) : ℝ) * indicial a b k) * u j := by
          ring

/-- Eqs. (29)–(31): closed Kronecker-delta evaluation of `c_{nj}` for `j ≤ n` via Appendix
alternating binomial moment identities. -/
theorem discreteEulerMatrixCoeff_eq_kronecker (a b : ℝ) {n j : ℕ} :
    discreteEulerMatrixCoeff a b n j =
      (if n - j = 2 then 2 else 0) -
        (if n - j = 1 then a + 2 * (j : ℝ) else 0) +
        (if n - j = 0 then (j : ℝ) ^ 2 + (a - 1) * (j : ℝ) + b else 0) := by
  rw [discreteEulerMatrixCoeff_def]
  have hdecomp : ∀ k ∈ Finset.range (n - j + 1),
      (-1 : ℝ) ^ k * (Nat.choose (n - j) k : ℝ) * indicial a b (k + j) =
        (-1 : ℝ) ^ k * (Nat.choose (n - j) k : ℝ) * (k : ℝ) ^ 2 +
          (a + 2 * (j : ℝ) - 1) * ((-1 : ℝ) ^ k * (Nat.choose (n - j) k : ℝ) * (k : ℝ)) +
          ((j : ℝ) ^ 2 + (a - 1) * (j : ℝ) + b) *
            ((-1 : ℝ) ^ k * (Nat.choose (n - j) k : ℝ)) := by
    intro k _
    rw [indicial_def]
    ring
  rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, alternatingBinomialSquare_fwd_eq,
    alternatingBinomialLinear_fwd_eq_kronecker, alternatingBinomial_fwd_eq_kronecker]
  rcases h : n - j with _ | _ | _ | m <;> simp
  ring

/-- Eqs. (32): the three nonzero coefficients `c_{n,n-2}`, `c_{n,n-1}`, and `c_{n,n}`. -/
theorem discreteEulerMatrixCoeff_sub_two (a b : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    discreteEulerMatrixCoeff a b n (n - 2) = 2 := by
  rw [discreteEulerMatrixCoeff_eq_kronecker]
  have h2 : n - (n - 2) = 2 := by omega
  simp [h2]

theorem discreteEulerMatrixCoeff_sub_one (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    discreteEulerMatrixCoeff a b n (n - 1) = -(a + 2 * ((n - 1 : ℕ) : ℝ)) := by
  rw [discreteEulerMatrixCoeff_eq_kronecker]
  have h1 : n - (n - 1) = 1 := by omega
  simp [h1]

theorem discreteEulerMatrixCoeff_self (a b : ℝ) (n : ℕ) :
    discreteEulerMatrixCoeff a b n n = (n : ℝ) ^ 2 + (a - 1) * (n : ℝ) + b := by
  rw [discreteEulerMatrixCoeff_eq_kronecker]
  simp

theorem discreteEulerMatrixCoeff_eq_zero_of_two_lt (a b : ℝ) {n j : ℕ} (hj : j + 2 < n) :
    discreteEulerMatrixCoeff a b n j = 0 := by
  rw [discreteEulerMatrixCoeff_eq_kronecker]
  have h2 : n - j ≠ 2 := by omega
  have h1 : n - j ≠ 1 := by omega
  have h0 : n - j ≠ 0 := by omega
  simp [h2, h1, h0]

/-- Three-point discrete Euler difference expression (eq. `\label{DE}`):
`(n^2 + (a - 1)n + b) u_n - n(a + 2n - 2) u_{n-1} + n(n - 1) u_{n-2}`. -/
def discreteEulerLHS (a b : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) ^ 2 + (a - 1) * (n : ℝ) + b) * u n -
    (n : ℝ) * (a + 2 * (n : ℝ) - 2) * u (n - 1) +
    (n : ℝ) * ((n : ℝ) - 1) * u (n - 2)

theorem discreteEulerLHS_def (a b : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    discreteEulerLHS a b u n =
      ((n : ℝ) ^ 2 + (a - 1) * (n : ℝ) + b) * u n -
        (n : ℝ) * (a + 2 * (n : ℝ) - 2) * u (n - 1) +
        (n : ℝ) * ((n : ℝ) - 1) * u (n - 2) := by
  rfl

/-- Definition (`\label{DE}`): a sequence `u : ℕ → ℝ` satisfies the discrete Euler equation if
`discreteEulerLHS a b u n = 0` for all `n : ℕ`. -/
def IsDiscreteEulerSol (a b : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, discreteEulerLHS a b u n = 0

theorem isDiscreteEulerSol_def (a b : ℝ) (u : ℕ → ℝ) :
    IsDiscreteEulerSol a b u ↔ ∀ n : ℕ, discreteEulerLHS a b u n = 0 := by
  rfl

/-- Collapsing eq. `\label{main}` to the three-point difference operator (eq. (33) and
`\label{DE}`). -/
theorem rotaEulerExpr_eq_discreteEulerLHS {h : ℝ} (hh : h ≠ 0) (a b : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    rotaEulerExpr h a b u n = discreteEulerLHS a b u n := by
  rw [rotaEulerExpr_eq_main hh]
  rcases n with _ | _ | m
  · simp [discreteEulerLHS_def, discreteEulerMatrixCoeff_self]
  · have h10 : discreteEulerMatrixCoeff a b 1 0 = -a := by
      simpa using discreteEulerMatrixCoeff_sub_one a b (n := 1) le_rfl
    simp [Finset.sum_range_succ, discreteEulerLHS_def, h10, discreteEulerMatrixCoeff_self]
    ring
  · have hsplit : ∑ j ∈ Finset.range (m + 3),
          (Nat.choose (m + 2) j : ℝ) * discreteEulerMatrixCoeff a b (m + 2) j * u j =
        (Nat.choose (m + 2) m : ℝ) * discreteEulerMatrixCoeff a b (m + 2) m * u m +
          (Nat.choose (m + 2) (m + 1) : ℝ) *
            discreteEulerMatrixCoeff a b (m + 2) (m + 1) * u (m + 1) +
          (Nat.choose (m + 2) (m + 2) : ℝ) *
            discreteEulerMatrixCoeff a b (m + 2) (m + 2) * u (m + 2) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have hlow : ∑ j ∈ Finset.range m,
          (Nat.choose (m + 2) j : ℝ) * discreteEulerMatrixCoeff a b (m + 2) j * u j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjm : j < m := Finset.mem_range.mp hj
        rw [discreteEulerMatrixCoeff_eq_zero_of_two_lt a b (by omega), mul_zero, zero_mul]
      rw [hlow, zero_add]
    rw [hsplit]
    have h2 : discreteEulerMatrixCoeff a b (m + 2) m = 2 := by
      simpa using discreteEulerMatrixCoeff_sub_two a b (n := m + 2) (by omega)
    have h1 : discreteEulerMatrixCoeff a b (m + 2) (m + 1) = -(a + 2 * ((m + 1 : ℕ) : ℝ)) := by
      simpa using discreteEulerMatrixCoeff_sub_one a b (n := m + 2) (by omega)
    have h0 := discreteEulerMatrixCoeff_self a b (m + 2)
    rw [h2, h1, h0]
    have hc2 : (Nat.choose (m + 2) m : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2 := by
      have hnat : Nat.choose (m + 2) m * 2 = (m + 2) * (m + 1) := by
        have hsub2 : m + 2 - m = 2 := by omega
        rw [← Nat.choose_symm (by omega : m ≤ m + 2), hsub2, Nat.choose_two_right]
        have hdiv : 2 ∣ (m + 2) * (m + 1) := by
          have he : Even ((m + 1) * (m + 2)) := Nat.even_mul_succ_self (m + 1)
          rw [mul_comm] at he
          exact he.two_dvd
        have hsub : m + 2 - 1 = m + 1 := by omega
        rw [hsub, Nat.div_mul_cancel hdiv]
      rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
      exact_mod_cast hnat
    have hc1 : (Nat.choose (m + 2) (m + 1) : ℝ) = ((m + 2 : ℕ) : ℝ) := by
      have hnat : Nat.choose (m + 2) (m + 1) = m + 2 := by
        have hsub1 : m + 2 - (m + 1) = 1 := by omega
        rw [← Nat.choose_symm (by omega : m + 1 ≤ m + 2), hsub1, Nat.choose_one_right]
      exact_mod_cast hnat
    have hc0 : (Nat.choose (m + 2) (m + 2) : ℝ) = 1 := by simp
    rw [hc2, hc1, hc0, discreteEulerLHS_def]
    have hs1 : m + 2 - 1 = m + 1 := by omega
    have hs2 : m + 2 - 2 = m := by omega
    rw [hs1, hs2]
    push_cast
    ring

/-- Equivalence between the Rota-algebra Euler equation (`\label{lin}`) and the discrete Euler
difference equation (`\label{DE}`). -/
theorem isDiscreteEulerSol_iff_rotaEulerExpr {h : ℝ} (hh : h ≠ 0) (a b : ℝ) (u : ℕ → ℝ) :
    IsDiscreteEulerSol a b u ↔ ∀ n : ℕ, rotaEulerExpr h a b u n = 0 := by
  simp only [isDiscreteEulerSol_def, rotaEulerExpr_eq_discreteEulerLHS hh]

end Derivation

section ContinuousLimit

/-- Algebraic rewrite (eq. (35)) of the discrete Euler equation for `n ≥ 2` and `h ≠ 0` in terms
of backward first and second difference quotients. -/
theorem discreteEulerLHS_eq_diffQuotients {h : ℝ} (hh : h ≠ 0) (a b : ℝ) (u : ℕ → ℝ)
    {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * ((n : ℝ) - 1) * h ^ 2 * ((u n - 2 * u (n - 1) + u (n - 2)) / h ^ 2) +
        a * ((n : ℝ) * h) * ((u n - u (n - 1)) / h) +
        b * u n =
      discreteEulerLHS a b u n := by
  have h1 : n - 2 + 1 = n - 1 := by omega
  have h2 : n - 2 + 2 = n := by omega
  rw [discreteEulerLHS_def]
  field_simp
  ring

private lemma contDiffAt_two_ball {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 2 u x) :
    ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ContDiffAt ℝ 2 u y :=
  Metric.eventually_nhds_iff.mp (hu.eventually (by decide : (2 : ℕ∞ω) ≠ ∞))

private lemma first_diff_quotient_tendsto {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 2 u x)
    {h : ℕ → ℝ} {N : ℕ → ℕ} (hh_pos : ∀ k, 0 < h k)
    (hh_tend : Tendsto h atTop (𝓝 0))
    (hx_tend : Tendsto (fun k ↦ (N k : ℝ) * h k) atTop (𝓝 x))
    (hN_two : ∀ᶠ k in atTop, 2 ≤ N k) :
    Tendsto (fun k ↦ (u ((N k : ℝ) * h k) - u (((N k - 1 : ℕ) : ℝ) * h k)) / h k)
      atTop (𝓝 (deriv u x)) := by
  obtain ⟨δ, hδ_pos, hball⟩ := contDiffAt_two_ball hu
  have hcont_du : ContinuousAt (deriv u) x :=
    (hu.derivWithin (m := 1) (by decide : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt
  have hev_close : ∀ᶠ k in atTop,
      |(N k : ℝ) * h k - x| < δ / 2 ∧ h k < δ / 4 := by
    have h1 : ∀ᶠ k in atTop, dist ((N k : ℝ) * h k) x < δ / 2 :=
      hx_tend.eventually (Metric.ball_mem_nhds x (half_pos hδ_pos))
    have h2 : ∀ᶠ k in atTop, h k < δ / 4 :=
      hh_tend.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [h1, h2] with k hk1 hk2
    exact ⟨by simpa [Real.dist_eq] using hk1, hk2⟩
  have hev_eq : ∀ᶠ k in atTop, ∃ c ∈ Set.Icc ((N k : ℝ) * h k - h k) ((N k : ℝ) * h k),
      (u ((N k : ℝ) * h k) - u (((N k - 1 : ℕ) : ℝ) * h k)) / h k = deriv u c := by
    filter_upwards [hN_two, hev_close] with k hkN ⟨hk_dist, hk_h⟩
    have hsub : ((N k - 1 : ℕ) : ℝ) * h k = (N k : ℝ) * h k - h k := by
      rw [Nat.cast_sub (by omega : 1 ≤ N k)]
      simp only [Nat.cast_one]
      ring
    rw [hsub]
    have hlt : (N k : ℝ) * h k - h k < (N k : ℝ) * h k := sub_lt_self _ (hh_pos k)
    have hsub_ball : ∀ y ∈ Set.Icc ((N k : ℝ) * h k - h k) ((N k : ℝ) * h k),
        y ∈ Metric.ball x δ := by
      intro y hy
      rw [Metric.mem_ball, Real.dist_eq]
      have hy1 : (N k : ℝ) * h k - h k ≤ y := hy.1
      have hy2 : y ≤ (N k : ℝ) * h k := hy.2
      rw [abs_lt] at hk_dist ⊢
      have hkp := hh_pos k
      constructor <;> linarith
    have hcontOn : ContinuousOn u (Set.Icc ((N k : ℝ) * h k - h k) ((N k : ℝ) * h k)) := by
      intro y hy
      exact (hball y (hsub_ball y hy)).continuousAt.continuousWithinAt
    have hderiv : ∀ y ∈ Set.Ioo ((N k : ℝ) * h k - h k) ((N k : ℝ) * h k),
        HasDerivAt u (deriv u y) y := by
      intro y hy
      have hy_ball := hsub_ball y (Set.Ioo_subset_Icc_self hy)
      exact ((hball y hy_ball).differentiableAt (by decide : (2 : ℕ∞ω) ≠ 0)).hasDerivAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope u (deriv u) hlt hcontOn hderiv
    refine ⟨c, Set.Ioo_subset_Icc_self hc_mem, ?_⟩
    have hden : (N k : ℝ) * h k - ((N k : ℝ) * h k - h k) = h k := by ring
    rw [hden] at hc_eq
    exact hc_eq.symm
  classical
  let cseq : ℕ → ℝ := fun k ↦
    if hk : ∃ c ∈ Set.Icc ((N k : ℝ) * h k - h k) ((N k : ℝ) * h k),
        (u ((N k : ℝ) * h k) - u (((N k - 1 : ℕ) : ℝ) * h k)) / h k = deriv u c
    then Classical.choose hk else (N k : ℝ) * h k
  have hc_tend : Tendsto cseq atTop (𝓝 x) := by
    have hlow : Tendsto (fun k ↦ (N k : ℝ) * h k - h k) atTop (𝓝 x) := by
      simpa using hx_tend.sub hh_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hx_tend ?_ ?_
    · filter_upwards [hev_eq] with k hk
      simp only [cseq, hk, ↓reduceDIte]
      exact (Classical.choose_spec hk).1.1
    · filter_upwards [hev_eq] with k hk
      simp only [cseq, hk, ↓reduceDIte]
      exact (Classical.choose_spec hk).1.2
  have hderiv_tend : Tendsto (fun k ↦ deriv u (cseq k)) atTop (𝓝 (deriv u x)) :=
    hcont_du.tendsto.comp hc_tend
  refine hderiv_tend.congr' ?_
  filter_upwards [hev_eq] with k hk
  simp only [cseq, hk, ↓reduceDIte]
  exact (Classical.choose_spec hk).2.symm

private lemma second_diff_quotient_tendsto {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 2 u x)
    {h : ℕ → ℝ} {N : ℕ → ℕ} (hh_pos : ∀ k, 0 < h k)
    (hh_tend : Tendsto h atTop (𝓝 0))
    (hx_tend : Tendsto (fun k ↦ (N k : ℝ) * h k) atTop (𝓝 x))
    (hN_two : ∀ᶠ k in atTop, 2 ≤ N k) :
    Tendsto (fun k ↦ (u ((N k : ℝ) * h k) - 2 * u (((N k - 1 : ℕ) : ℝ) * h k) +
        u (((N k - 2 : ℕ) : ℝ) * h k)) / (h k) ^ 2)
      atTop (𝓝 (deriv (deriv u) x)) := by
  obtain ⟨δ, hδ_pos, hball⟩ := contDiffAt_two_ball hu
  have hcont_d2u : ContinuousAt (deriv (deriv u)) x :=
    ((hu.derivWithin (m := 1) (by decide : (1 : ℕ∞ω) + 1 ≤ 2)).derivWithin
      (m := 0) (by decide : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt
  have hev_close : ∀ᶠ k in atTop,
      |(N k : ℝ) * h k - x| < δ / 3 ∧ h k < δ / 6 := by
    have h1 : ∀ᶠ k in atTop, dist ((N k : ℝ) * h k) x < δ / 3 :=
      hx_tend.eventually (Metric.ball_mem_nhds x (by linarith))
    have h2 : ∀ᶠ k in atTop, h k < δ / 6 :=
      hh_tend.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [h1, h2] with k hk1 hk2
    exact ⟨by simpa [Real.dist_eq] using hk1, hk2⟩
  have hev_eq : ∀ᶠ k in atTop, ∃ η ∈ Set.Icc ((N k : ℝ) * h k - 2 * h k) ((N k : ℝ) * h k),
      (u ((N k : ℝ) * h k) - 2 * u (((N k - 1 : ℕ) : ℝ) * h k) +
        u (((N k - 2 : ℕ) : ℝ) * h k)) / (h k) ^ 2 = deriv (deriv u) η := by
    filter_upwards [hN_two, hev_close] with k hkN ⟨hk_dist, hk_h⟩
    have hs1 : ((N k - 1 : ℕ) : ℝ) * h k = (N k : ℝ) * h k - h k := by
      rw [Nat.cast_sub (by omega : 1 ≤ N k)]
      simp only [Nat.cast_one]
      ring
    have hs2 : ((N k - 2 : ℕ) : ℝ) * h k = (N k : ℝ) * h k - 2 * h k := by
      rw [Nat.cast_sub (by omega : 2 ≤ N k)]
      simp only [Nat.cast_ofNat]
      ring
    rw [hs1, hs2]
    have hsub_ball : ∀ y ∈ Set.Icc ((N k : ℝ) * h k - 2 * h k) ((N k : ℝ) * h k),
        y ∈ Metric.ball x δ := by
      intro y hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      rw [abs_lt] at hk_dist
      have hkp := hh_pos k
      constructor <;> linarith [hy.1, hy.2]
    let g : ℝ → ℝ := fun t ↦ u t - u (t - h k)
    let g' : ℝ → ℝ := fun t ↦ deriv u t - deriv u (t - h k)
    have hg_cont : ContinuousOn g (Set.Icc ((N k : ℝ) * h k - h k) ((N k : ℝ) * h k)) := by
      intro y hy
      have hy_ball := hsub_ball y ⟨by linarith [hy.1, hh_pos k], hy.2⟩
      have hyh_ball := hsub_ball (y - h k) ⟨by linarith [hy.1], by linarith [hy.2, hh_pos k]⟩
      have hc1 : ContinuousWithinAt u (Set.Icc ((N k : ℝ) * h k - h k) ((N k : ℝ) * h k)) y :=
        (hball y hy_ball).continuousAt.continuousWithinAt
      have hc_sub : ContinuousAt (fun t : ℝ ↦ t - h k) y :=
        continuousAt_id.sub continuousAt_const
      have hc2 : ContinuousWithinAt (fun t ↦ u (t - h k))
          (Set.Icc ((N k : ℝ) * h k - h k) ((N k : ℝ) * h k)) y :=
        ((hball (y - h k) hyh_ball).continuousAt.comp (f := fun t : ℝ ↦ t - h k)
          hc_sub).continuousWithinAt
      exact hc1.sub hc2
    have hg_deriv : ∀ y ∈ Set.Ioo ((N k : ℝ) * h k - h k) ((N k : ℝ) * h k),
        HasDerivAt g (g' y) y := by
      intro y hy
      have hy_ball := hsub_ball y ⟨by linarith [hy.1, hh_pos k], hy.2.le⟩
      have hyh_ball := hsub_ball (y - h k) ⟨by linarith [hy.1], by linarith [hy.2, hh_pos k]⟩
      have hd1 : HasDerivAt u (deriv u y) y :=
        ((hball y hy_ball).differentiableAt (by decide : (2 : ℕ∞ω) ≠ 0)).hasDerivAt
      have hd2 : HasDerivAt (fun t ↦ u (t - h k)) (deriv u (y - h k)) y := by
        have hd_sub : HasDerivAt (fun t : ℝ ↦ t - h k) 1 y := (hasDerivAt_id y).sub_const (h k)
        have hcomp : HasDerivAt (fun t ↦ u (t - h k)) (deriv u (y - h k) * 1) y :=
          (((hball (y - h k) hyh_ball).differentiableAt
            (by decide : (2 : ℕ∞ω) ≠ 0)).hasDerivAt).comp y hd_sub
        simpa only [mul_one] using hcomp
      exact hd1.sub hd2
    have hlt1 : (N k : ℝ) * h k - h k < (N k : ℝ) * h k := sub_lt_self _ (hh_pos k)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt1 hg_cont hg_deriv
    have hlt2 : ξ - h k < ξ := sub_lt_self _ (hh_pos k)
    have hdu_cont : ContinuousOn (deriv u) (Set.Icc (ξ - h k) ξ) := by
      intro y hy
      have hy_ball := hsub_ball y ⟨by linarith [hy.1, hξ_mem.1], by linarith [hy.2, hξ_mem.2]⟩
      exact ((hball y hy_ball).derivWithin (m := 1)
        (by decide : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt.continuousWithinAt
    have hdu_deriv : ∀ y ∈ Set.Ioo (ξ - h k) ξ, HasDerivAt (deriv u) (deriv (deriv u) y) y := by
      intro y hy
      have hy_ball := hsub_ball y ⟨by linarith [hy.1, hξ_mem.1], by linarith [hy.2, hξ_mem.2]⟩
      exact (((hball y hy_ball).derivWithin (m := 1)
        (by decide : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
          (by decide : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
    obtain ⟨η, hη_mem, hη_eq⟩ := exists_hasDerivAt_eq_slope (deriv u) (deriv (deriv u))
      hlt2 hdu_cont hdu_deriv
    refine ⟨η, ⟨by linarith [hη_mem.1, hξ_mem.1], by linarith [hη_mem.2, hξ_mem.2]⟩, ?_⟩
    have hden1 : (N k : ℝ) * h k - ((N k : ℝ) * h k - h k) = h k := by ring
    have hden2 : ξ - (ξ - h k) = h k := by ring
    have hg_diff : g ((N k : ℝ) * h k) - g ((N k : ℝ) * h k - h k) =
        u ((N k : ℝ) * h k) - 2 * u ((N k : ℝ) * h k - h k) +
          u ((N k : ℝ) * h k - 2 * h k) := by
      simp only [g]
      have h2sub : (N k : ℝ) * h k - h k - h k = (N k : ℝ) * h k - 2 * h k := by ring
      rw [h2sub]
      ring
    rw [hden1, hg_diff] at hξ_eq
    rw [hden2] at hη_eq
    have hkp : h k ≠ 0 := (hh_pos k).ne'
    calc
      (u ((N k : ℝ) * h k) - 2 * u ((N k : ℝ) * h k - h k) +
            u ((N k : ℝ) * h k - 2 * h k)) / (h k) ^ 2
          = ((u ((N k : ℝ) * h k) - 2 * u ((N k : ℝ) * h k - h k) +
              u ((N k : ℝ) * h k - 2 * h k)) / h k) / h k := by
              rw [div_div, sq]
      _ = g' ξ / h k := by rw [← hξ_eq]
      _ = (deriv u ξ - deriv u (ξ - h k)) / h k := rfl
      _ = deriv (deriv u) η := hη_eq.symm
  classical
  let ηseq : ℕ → ℝ := fun k ↦
    if hk : ∃ η ∈ Set.Icc ((N k : ℝ) * h k - 2 * h k) ((N k : ℝ) * h k),
        (u ((N k : ℝ) * h k) - 2 * u (((N k - 1 : ℕ) : ℝ) * h k) +
          u (((N k - 2 : ℕ) : ℝ) * h k)) / (h k) ^ 2 = deriv (deriv u) η
    then Classical.choose hk else (N k : ℝ) * h k
  have hη_tend : Tendsto ηseq atTop (𝓝 x) := by
    have hlow : Tendsto (fun k ↦ (N k : ℝ) * h k - 2 * h k) atTop (𝓝 x) := by
      simpa using hx_tend.sub (tendsto_const_nhds.mul hh_tend)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hx_tend ?_ ?_
    · filter_upwards [hev_eq] with k hk
      simp only [ηseq, hk, ↓reduceDIte]
      exact (Classical.choose_spec hk).1.1
    · filter_upwards [hev_eq] with k hk
      simp only [ηseq, hk, ↓reduceDIte]
      exact (Classical.choose_spec hk).1.2
  have hd2_tend : Tendsto (fun k ↦ deriv (deriv u) (ηseq k)) atTop (𝓝 (deriv (deriv u) x)) :=
    hcont_d2u.tendsto.comp hη_tend
  refine hd2_tend.congr' ?_
  filter_upwards [hev_eq] with k hk
  simp only [ηseq, hk, ↓reduceDIte]
  exact (Classical.choose_spec hk).2.symm

/-- Continuous limit (Section 4.2, eq. (36)): if `u` is `C²` at `x ≠ 0`, `h k > 0` with `h k → 0`,
and `N k * h k → x`, then the discrete Euler operator applied to `u(n * h k)` at `N k` converges to
`x^2 u''(x) + a x u'(x) + b u(x)`. -/
theorem discreteEuler_continuous_limit {a b x : ℝ} (hx : x ≠ 0) {u : ℝ → ℝ}
    (hu : ContDiffAt ℝ 2 u x) {h : ℕ → ℝ} {N : ℕ → ℕ}
    (hh_pos : ∀ k, 0 < h k) (hh_tend : Tendsto h atTop (𝓝 0))
    (hx_tend : Tendsto (fun k ↦ (N k : ℝ) * h k) atTop (𝓝 x)) :
    Tendsto (fun k ↦ discreteEulerLHS a b (fun n ↦ u ((n : ℝ) * h k)) (N k))
      atTop (𝓝 (x ^ 2 * deriv (deriv u) x + a * x * deriv u x + b * u x)) := by
  have hN_two : ∀ᶠ k in atTop, 2 ≤ N k := by
    have hxb : ∀ᶠ k in atTop, |x| / 2 < |(N k : ℝ) * h k| :=
      (hx_tend.abs).eventually (Ioi_mem_nhds (half_lt_self (abs_pos.mpr hx)))
    have hhb : ∀ᶠ k in atTop, h k < |x| / 4 :=
      hh_tend.eventually (Iio_mem_nhds (div_pos (abs_pos.mpr hx) (by norm_num)))
    filter_upwards [hxb, hhb] with k hxk hhk
    have hkp := hh_pos k
    have hnonneg : 0 ≤ (N k : ℝ) * h k := mul_nonneg (Nat.cast_nonneg _) hkp.le
    rw [abs_of_nonneg hnonneg] at hxk
    by_contra hlt
    have hle1 : N k ≤ 1 := by omega
    have hN1 : (N k : ℝ) ≤ 1 := by exact_mod_cast hle1
    have hmul : (N k : ℝ) * h k ≤ 1 * h k := mul_le_mul_of_nonneg_right hN1 hkp.le
    linarith [abs_pos.mpr hx]
  have h1 := first_diff_quotient_tendsto hu hh_pos hh_tend hx_tend hN_two
  have h2 := second_diff_quotient_tendsto hu hh_pos hh_tend hx_tend hN_two
  have hu_tend : Tendsto (fun k ↦ u ((N k : ℝ) * h k)) atTop (𝓝 (u x)) :=
    (hu.continuousAt).tendsto.comp hx_tend
  have hcoef2 : Tendsto (fun k ↦ (N k : ℝ) * ((N k : ℝ) - 1) * (h k) ^ 2) atTop (𝓝 (x ^ 2)) := by
    have hrew : (fun k ↦ (N k : ℝ) * ((N k : ℝ) - 1) * (h k) ^ 2) =
        (fun k ↦ ((N k : ℝ) * h k) * ((N k : ℝ) * h k - h k)) := by
      ext k
      ring
    rw [hrew]
    have hlim := hx_tend.mul (hx_tend.sub hh_tend)
    simpa [sub_zero, sq] using hlim
  have htot := ((hcoef2.mul h2).add (((tendsto_const_nhds (x := a)).mul hx_tend).mul h1)).add
    ((tendsto_const_nhds (x := b)).mul hu_tend)
  refine htot.congr' ?_
  filter_upwards [hN_two] with k hkN
  exact discreteEulerLHS_eq_diffQuotients (hh_pos k).ne' a b (fun n ↦ u ((n : ℝ) * h k)) hkN

/-- Corollary of the continuous limit: if a `C²` function satisfies the discrete Euler equation at
a sequence of uniform grids `x_{N_k} = N_k h_k → x` (`x ≠ 0`, `h_k → 0`), then it solves the
continuous Euler ODE at `x`. -/
theorem continuousEuler_of_discreteEuler_tendsto {a b x : ℝ} (hx : x ≠ 0) {u : ℝ → ℝ}
    (hu : ContDiffAt ℝ 2 u x) {h : ℕ → ℝ} {N : ℕ → ℕ}
    (hh_pos : ∀ k, 0 < h k) (hh_tend : Tendsto h atTop (𝓝 0))
    (hx_tend : Tendsto (fun k ↦ (N k : ℝ) * h k) atTop (𝓝 x))
    (hsol : ∀ᶠ k in atTop, discreteEulerLHS a b (fun n ↦ u ((n : ℝ) * h k)) (N k) = 0) :
    x ^ 2 * deriv (deriv u) x + a * x * deriv u x + b * u x = 0 := by
  have hlim := discreteEuler_continuous_limit (a := a) (b := b) hx hu hh_pos hh_tend hx_tend
  have h0 : Tendsto (fun k ↦ discreteEulerLHS a b (fun n ↦ u ((n : ℝ) * h k)) (N k))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hsol.mono fun _ hk ↦ hk.symm)
  exact tendsto_nhds_unique hlim h0

end ContinuousLimit

end Papers.arxiv_2507_05040

end
