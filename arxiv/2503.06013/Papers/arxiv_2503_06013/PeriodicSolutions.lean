module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "Solutions to an
   autonomous discrete KdV equation via Painlevé-type ordinary difference equations",
   arXiv:2503.06013 (v4), https://arxiv.org/abs/2503.06013v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06013.Equations
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Periodic Solutions to the Autonomous Discrete KdV Equation

This module formalizes Section 2.2 of Nobutaka Nakazono's paper (`arXiv:2503.06013v4`),
constructing exact periodic solutions $u_{l+k,m+1} = u_{l,m}$ ($k \in \mathbb{Z}_{\geq 2}$) to the
autonomous discrete KdV equation `isAutonomousDKdV ε` from higher-order discrete Painlevé-type
ordinary difference equations of $A_7^{(1)}$-surface type ($k = 2h$) and $A_6^{(1)}$-surface
type ($k = 2h + 1$). All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `periodicSolutionA7`: the $2h$-periodic ansatz $u_{l,m}$ of $A_7^{(1)}$-surface type.
- `periodicSolutionA7_periodic`: proof that `periodicSolutionA7 h X` satisfies
  $u_{l+2h,m+1} = u_{l,m}$.
- `IsHigherOrderA7ODE`: the higher-order $A_7^{(1)}$-surface type ordinary difference equation.
- `theorem_PRsolutions_i`: solutions of `IsHigherOrderA7ODE` yield solutions of
  `isAutonomousDKdV ε`.
- `periodicSolutionA6`: the $(2h+1)$-periodic ansatz $u_{l,m}$ of $A_6^{(1)}$-surface type.
- `periodicSolutionA6_periodic`: proof that `periodicSolutionA6 h X Y` satisfies
  $u_{l+2h+1,m+1} = u_{l,m}$.
- `IsHigherOrderA6System`: the higher-order $A_6^{(1)}$-surface type system of ordinary
  difference equations.
- `higherOrderA6_eliminated`: elimination of $X_n$ from `IsHigherOrderA6System` into a single
  higher-order equation for $Y_n$.
- `theorem_PRsolutions_ii`: solutions of `IsHigherOrderA6System` yield solutions of
  `isAutonomousDKdV ε`.
- `theorem_PRsolutions_i_nonvacuous`, `theorem_PRsolutions_ii_nonvacuous`: concrete complex
  witnesses confirming joint satisfiability of the hypotheses of Theorem 2.3 (i) and (ii).

## Source correspondence

- `\label{theorem:PRsolutions}` (i), `\label{eqn:A7_higher}`:
  `periodicSolutionA7`, `periodicSolutionA7_periodic`, `IsHigherOrderA7ODE`,
  `theorem_PRsolutions_i`, `theorem_PRsolutions_i_nonvacuous`
- `\label{theorem:PRsolutions}` (ii), `\label{eqn:A6_higher_3}`:
  `periodicSolutionA6`, `periodicSolutionA6_periodic`, `IsHigherOrderA6System`,
  `higherOrderA6_eliminated`, `theorem_PRsolutions_ii`, `theorem_PRsolutions_ii_nonvacuous`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_06013

section Helpers

private theorem finset_prod_ne_zero {ι : Type*} (s : Finset ι)
    {f : ι → ℂ} (hf : ∀ x ∈ s, f x ≠ 0) :
    (∏ x ∈ s, f x) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_ne_zero (hf a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private theorem prod_range_succ_shift (Z : ℤ → ℂ) (a : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    (∏ k ∈ Finset.range N, Z (a + (k : ℤ) + 1)) =
      (∏ k ∈ Finset.range (N - 1), Z (a + (k : ℤ) + 1)) * Z (a + (N : ℤ)) := by
  have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  conv_lhs => rw [hN1, Finset.prod_range_succ]
  congr 2
  omega

private theorem prod_range_succ_shift_N (Z : ℤ → ℂ) (a : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    (∏ k ∈ Finset.range N, Z (a + (k : ℤ) + (N : ℤ))) =
      (∏ k ∈ Finset.range (N - 1), Z (a + (N : ℤ) + (k : ℤ) + 1)) * Z (a + (N : ℤ)) := by
  have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  conv_lhs => rw [hN1, Finset.prod_range_succ']
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 1
    omega
  · congr 1
    omega

private theorem prod_range_zero_shift (Z : ℤ → ℂ) (a : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    (∏ k ∈ Finset.range N, Z (a + (k : ℤ))) =
      (∏ k ∈ Finset.range (N - 1), Z (a + (k : ℤ) + 1)) * Z a := by
  have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  conv_lhs => rw [hN1, Finset.prod_range_succ']
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 1
    push_cast
    ring
  · congr 1
    ring

private theorem prod_range_top_shift (Z : ℤ → ℂ) (a : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    (∏ k ∈ Finset.range N, Z (a + (N : ℤ) + 1 + (k : ℤ))) =
      (∏ k ∈ Finset.range (N - 1), Z (a + (N : ℤ) + (k : ℤ) + 1)) *
        Z (a + 2 * (N : ℤ)) := by
  have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  conv_lhs => rw [hN1, Finset.prod_range_succ]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 1
    omega
  · congr 1
    omega

private theorem isAutonomousDKdV_of_higherOrderODE {N : ℕ} (hN : 2 ≤ N)
    {ε : ℂ} {γ Z : ℤ → ℂ} (hZ : ∀ n : ℤ, Z n ≠ 0)
    (hγ : ∀ n : ℤ, γ (n + (N : ℤ)) = ε * γ n)
    (hZeq : ∀ n : ℤ,
      Z (n + (N : ℤ)) * Z n =
        -(1 / ∏ k ∈ Finset.range (N - 1), Z (n + (k : ℤ) + 1)) *
          ((1 / ∏ k ∈ Finset.range (N - 1), Z (n + (k : ℤ) + 1)) + γ n)) :
    isAutonomousDKdV ε
      (fun l m ↦ Complex.I / ∏ k ∈ Finset.range N, Z (l - (N : ℤ) * m + (k : ℤ))) := by
  rw [isAutonomousDKdV_iff]
  intro l m
  set a : ℤ := l - (N : ℤ) * (m + 1)
  have hidx1 : ∀ k : ℕ, (l + 1) - (N : ℤ) * (m + 1) + (k : ℤ) = a + (k : ℤ) + 1 := by
    intro k
    dsimp [a]
    ring
  have hidx2 : ∀ k : ℕ, l - (N : ℤ) * m + (k : ℤ) = a + (k : ℤ) + (N : ℤ) := by
    intro k
    dsimp [a]
    ring
  have hidx3 : ∀ k : ℕ, l - (N : ℤ) * (m + 1) + (k : ℤ) = a + (k : ℤ) := fun _ ↦ rfl
  have hidx4 : ∀ k : ℕ, (l + 1) - (N : ℤ) * m + (k : ℤ) = a + (N : ℤ) + 1 + (k : ℤ) := by
    intro k
    dsimp [a]
    ring
  have hprod1 :
      (∏ k ∈ Finset.range N, Z ((l + 1) - (N : ℤ) * (m + 1) + (k : ℤ))) =
        ∏ k ∈ Finset.range N, Z (a + (k : ℤ) + 1) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [hidx1]
  have hprod2 :
      (∏ k ∈ Finset.range N, Z (l - (N : ℤ) * m + (k : ℤ))) =
        ∏ k ∈ Finset.range N, Z (a + (k : ℤ) + (N : ℤ)) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [hidx2]
  have hprod3 :
      (∏ k ∈ Finset.range N, Z (l - (N : ℤ) * (m + 1) + (k : ℤ))) =
        ∏ k ∈ Finset.range N, Z (a + (k : ℤ)) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [hidx3]
  have hprod4 :
      (∏ k ∈ Finset.range N, Z ((l + 1) - (N : ℤ) * m + (k : ℤ))) =
        ∏ k ∈ Finset.range N, Z (a + (N : ℤ) + 1 + (k : ℤ)) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [hidx4]
  rw [hprod1, hprod2, hprod3, hprod4]
  rw [prod_range_succ_shift Z a hN, prod_range_succ_shift_N Z a hN,
    prod_range_zero_shift Z a hN, prod_range_top_shift Z a hN]
  set P1 : ℂ := ∏ k ∈ Finset.range (N - 1), Z (a + (k : ℤ) + 1)
  set P2 : ℂ := ∏ k ∈ Finset.range (N - 1), Z (a + (N : ℤ) + (k : ℤ) + 1)
  have hP1 : P1 ≠ 0 := finset_prod_ne_zero _ fun k _ ↦ hZ _
  have hP2 : P2 ≠ 0 := finset_prod_ne_zero _ fun k _ ↦ hZ _
  have hZa : Z a ≠ 0 := hZ a
  have hZaN : Z (a + (N : ℤ)) ≠ 0 := hZ (a + (N : ℤ))
  have hZa2N : Z (a + 2 * (N : ℤ)) ≠ 0 := hZ (a + 2 * (N : ℤ))
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hode1 : P1 ^ 2 * Z (a + (N : ℤ)) * Z a = -(1 + γ a * P1) := by
    have h1 := hZeq a
    change Z (a + (N : ℤ)) * Z a = -(1 / P1) * (1 / P1 + γ a) at h1
    rw [mul_assoc (P1 ^ 2), h1]
    field_simp [hP1]
  have hode2 : P2 ^ 2 * Z (a + 2 * (N : ℤ)) * Z (a + (N : ℤ)) = -(1 + ε * γ a * P2) := by
    have h2 := hZeq (a + (N : ℤ))
    have ha2 : a + (N : ℤ) + (N : ℤ) = a + 2 * (N : ℤ) := by ring
    rw [ha2, hγ a] at h2
    change Z (a + 2 * (N : ℤ)) * Z (a + (N : ℤ)) = -(1 / P2) * (1 / P2 + ε * γ a) at h2
    rw [mul_assoc (P2 ^ 2), h2]
    field_simp [hP2]
  field_simp [hP1, hP2, hZa, hZaN, hZa2N, hI]
  rw [hI2]
  linear_combination -(ε * P2 * hode1 - P1 * hode2)

private theorem prod_odd_X_eq_prod_Y {X Y : ℤ → ℂ}
    (hXY : ∀ m : ℤ, Y (m + 1) * Y m = X m) (n : ℤ) (h : ℕ) :
    (∏ k ∈ Finset.range h, X (n + 2 * (k : ℤ) + 1)) =
      ∏ j ∈ Finset.range (2 * h), Y (n + (j : ℤ) + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have h2 : 2 * (h + 1) = (2 * h + 1) + 1 := by omega
    rw [Finset.prod_range_succ, ih, h2, Finset.prod_range_succ, Finset.prod_range_succ]
    have hstep : X (n + 2 * (h : ℤ) + 1) = Y (n + 2 * (h : ℤ) + 2) * Y (n + 2 * (h : ℤ) + 1) := by
      have := hXY (n + 2 * (h : ℤ) + 1)
      have idx : n + 2 * (h : ℤ) + 1 + 1 = n + 2 * (h : ℤ) + 2 := by ring
      rw [idx] at this
      exact this.symm
    have idx1 : n + ((2 * h : ℕ) : ℤ) + 1 = n + 2 * (h : ℤ) + 1 := by
      push_cast
      ring
    have idx2 : n + ((2 * h + 1 : ℕ) : ℤ) + 1 = n + 2 * (h : ℤ) + 2 := by
      push_cast
      ring
    rw [hstep, idx1, idx2]
    ring

private theorem prod_even_X_eq_prod_Y {X Y : ℤ → ℂ}
    (hXY : ∀ m : ℤ, Y (m + 1) * Y m = X m) (n : ℤ) {h : ℕ} (hh : 1 ≤ h) :
    (∏ k ∈ Finset.range (h - 1), X (n + 2 * (k : ℤ) + 2)) =
      ∏ j ∈ Finset.range (2 * h - 2), Y (n + (j : ℤ) + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, h = m + 1 := ⟨h - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1 + 1) - 2 = ((2 * (m + 1) - 2) + 1) + 1 := by omega
    rw [Finset.prod_range_succ, ih (by omega), h2, Finset.prod_range_succ, Finset.prod_range_succ]
    have hstep :
        X (n + 2 * (m : ℤ) + 2) = Y (n + 2 * (m : ℤ) + 3) * Y (n + 2 * (m : ℤ) + 2) := by
      have := hXY (n + 2 * (m : ℤ) + 2)
      have idx : n + 2 * (m : ℤ) + 2 + 1 = n + 2 * (m : ℤ) + 3 := by ring
      rw [idx] at this
      exact this.symm
    have idx1 : n + ((2 * (m + 1) - 2 : ℕ) : ℤ) + 2 = n + 2 * (m : ℤ) + 2 := by
      omega
    have idx2 : n + (((2 * (m + 1) - 2) + 1 : ℕ) : ℤ) + 2 = n + 2 * (m : ℤ) + 3 := by
      omega
    rw [hstep, idx1, idx2]
    ring

end Helpers

section PeriodicSolutions

/-- The $2h$-periodic ansatz
$u_{l,m} = \mathrm{i} / \prod_{k=0}^{2h-1} X_{l - 2hm + k}$
associated with the higher-order $A_7^{(1)}$-surface type ordinary difference equation. -/
@[expose] noncomputable def periodicSolutionA7 (h : ℕ) (X : ℤ → ℂ) (l m : ℤ) : ℂ :=
  Complex.I / ∏ k ∈ Finset.range (2 * h), X (l - 2 * (h : ℤ) * m + (k : ℤ))

/-- Unfolding lemma for `periodicSolutionA7`. -/
theorem periodicSolutionA7_def (h : ℕ) (X : ℤ → ℂ) :
    periodicSolutionA7 h X =
      fun l m ↦ Complex.I / ∏ k ∈ Finset.range (2 * h), X (l - 2 * (h : ℤ) * m + (k : ℤ)) :=
  rfl

/-- Application lemma for `periodicSolutionA7`. -/
@[simp] theorem periodicSolutionA7_apply (h : ℕ) (X : ℤ → ℂ) (l m : ℤ) :
    periodicSolutionA7 h X l m =
      Complex.I / ∏ k ∈ Finset.range (2 * h), X (l - 2 * (h : ℤ) * m + (k : ℤ)) :=
  rfl

/-- `periodicSolutionA7 h X` satisfies the periodicity condition $u_{l+2h,m+1} = u_{l,m}$. -/
theorem periodicSolutionA7_periodic (h : ℕ) (X : ℤ → ℂ) (l m : ℤ) :
    periodicSolutionA7 h X (l + 2 * (h : ℤ)) (m + 1) = periodicSolutionA7 h X l m := by
  simp only [periodicSolutionA7_apply]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  congr 1
  ring

/-- The higher-order $A_7^{(1)}$-surface type ordinary difference equation
$X_{n+2h} X_n = -\left(\prod_{k=1}^{2h-1} X_{n+k}\right)^{-1}
\left(\left(\prod_{k=1}^{2h-1} X_{n+k}\right)^{-1} + \gamma_n\right)$
with parameter evolution $\gamma_{n+2h} = \varepsilon \gamma_n$. -/
def IsHigherOrderA7ODE (h : ℕ) (ε : ℂ) (γ X : ℤ → ℂ) : Prop :=
  (∀ n : ℤ, γ (n + 2 * (h : ℤ)) = ε * γ n) ∧
    ∀ n : ℤ,
      X (n + 2 * (h : ℤ)) * X n =
        -(1 / ∏ k ∈ Finset.range (2 * h - 1), X (n + (k : ℤ) + 1)) *
          ((1 / ∏ k ∈ Finset.range (2 * h - 1), X (n + (k : ℤ) + 1)) + γ n)

/-- Unfolding lemma for `IsHigherOrderA7ODE`. -/
theorem isHigherOrderA7ODE_iff (h : ℕ) (ε : ℂ) (γ X : ℤ → ℂ) :
    IsHigherOrderA7ODE h ε γ X ↔
      (∀ n : ℤ, γ (n + 2 * (h : ℤ)) = ε * γ n) ∧
        ∀ n : ℤ,
          X (n + 2 * (h : ℤ)) * X n =
            -(1 / ∏ k ∈ Finset.range (2 * h - 1), X (n + (k : ℤ) + 1)) *
              ((1 / ∏ k ∈ Finset.range (2 * h - 1), X (n + (k : ℤ) + 1)) + γ n) :=
  Iff.rfl

/-- **Theorem 2.3 (i)**: For $h \ge 1$ and a nowhere-vanishing solution $X_n$ of
`IsHigherOrderA7ODE h ε γ X`, the $2h$-periodic lattice function `periodicSolutionA7 h X` solves
the autonomous discrete KdV equation `isAutonomousDKdV ε`. -/
theorem theorem_PRsolutions_i {h : ℕ} (hh : 1 ≤ h) {ε : ℂ} {γ X : ℤ → ℂ}
    (hX : ∀ n : ℤ, X n ≠ 0) (hode : IsHigherOrderA7ODE h ε γ X) :
    isAutonomousDKdV ε (periodicSolutionA7 h X) := by
  have hcast : ∀ n : ℤ, n + ((2 * h : ℕ) : ℤ) = n + 2 * (h : ℤ) := fun n ↦ by
    push_cast
    ring
  have hγ : ∀ n : ℤ, γ (n + ((2 * h : ℕ) : ℤ)) = ε * γ n := fun n ↦ by
    rw [hcast]
    exact hode.1 n
  have hXeq : ∀ n : ℤ,
      X (n + ((2 * h : ℕ) : ℤ)) * X n =
        -(1 / ∏ k ∈ Finset.range (2 * h - 1), X (n + (k : ℤ) + 1)) *
          ((1 / ∏ k ∈ Finset.range (2 * h - 1), X (n + (k : ℤ) + 1)) + γ n) := fun n ↦ by
    rw [hcast]
    exact hode.2 n
  have hbase := isAutonomousDKdV_of_higherOrderODE (N := 2 * h) (by omega) hX hγ hXeq
  rw [isAutonomousDKdV_iff] at hbase ⊢
  intro l m
  have hlm := hbase l m
  simp only [periodicSolutionA7_apply]
  have hidx : ∀ l' m' (k : ℕ),
      l' - ((2 * h : ℕ) : ℤ) * m' + (k : ℤ) = l' - 2 * (h : ℤ) * m' + (k : ℤ) := by
    intro l' m' k
    push_cast
    ring
  have hcongr : ∀ l' m',
      (∏ k ∈ Finset.range (2 * h), X (l' - ((2 * h : ℕ) : ℤ) * m' + (k : ℤ))) =
        ∏ k ∈ Finset.range (2 * h), X (l' - 2 * (h : ℤ) * m' + (k : ℤ)) := fun l' m' ↦
    Finset.prod_congr rfl fun k _ ↦ by rw [hidx]
  simpa only [hcongr] using hlm

/-- The $(2h+1)$-periodic ansatz
$u_{l,m} = \mathrm{i} / \left(\left(\prod_{k=1}^{h} X_{l-(2h+1)m+2k-1}\right) Y_{l-(2h+1)m}\right)$
associated with the higher-order $A_6^{(1)}$-surface type system. -/
@[expose] noncomputable def periodicSolutionA6 (h : ℕ) (X Y : ℤ → ℂ) (l m : ℤ) : ℂ :=
  Complex.I /
    ((∏ k ∈ Finset.range h, X (l - (2 * (h : ℤ) + 1) * m + 2 * (k : ℤ) + 1)) *
      Y (l - (2 * (h : ℤ) + 1) * m))

/-- Unfolding lemma for `periodicSolutionA6`. -/
theorem periodicSolutionA6_def (h : ℕ) (X Y : ℤ → ℂ) :
    periodicSolutionA6 h X Y =
      fun l m ↦
        Complex.I /
          ((∏ k ∈ Finset.range h, X (l - (2 * (h : ℤ) + 1) * m + 2 * (k : ℤ) + 1)) *
            Y (l - (2 * (h : ℤ) + 1) * m)) :=
  rfl

/-- Application lemma for `periodicSolutionA6`. -/
@[simp] theorem periodicSolutionA6_apply (h : ℕ) (X Y : ℤ → ℂ) (l m : ℤ) :
    periodicSolutionA6 h X Y l m =
      Complex.I /
        ((∏ k ∈ Finset.range h, X (l - (2 * (h : ℤ) + 1) * m + 2 * (k : ℤ) + 1)) *
          Y (l - (2 * (h : ℤ) + 1) * m)) :=
  rfl

/-- `periodicSolutionA6 h X Y` satisfies the periodicity condition $u_{l+2h+1,m+1} = u_{l,m}$. -/
theorem periodicSolutionA6_periodic (h : ℕ) (X Y : ℤ → ℂ) (l m : ℤ) :
    periodicSolutionA6 h X Y (l + 2 * (h : ℤ) + 1) (m + 1) = periodicSolutionA6 h X Y l m := by
  simp only [periodicSolutionA6_apply]
  have hshift : (l + 2 * (h : ℤ) + 1) - (2 * (h : ℤ) + 1) * (m + 1) =
      l - (2 * (h : ℤ) + 1) * m := by
    ring
  rw [hshift]

/-- The higher-order $A_6^{(1)}$-surface type system of ordinary difference equations
$Y_{n+1} Y_n = X_n$,
$X_{n+2h} X_n = -\left(\prod_{k=1}^{h-1} X_{n+2k}\right)^{-1}
\left(\left(\prod_{k=0}^{h-1} X_{n+2k+1}\right)^{-1} + \gamma_n\right)$,
with parameter evolution $\gamma_{n+2h+1} = \varepsilon \gamma_n$. -/
def IsHigherOrderA6System (h : ℕ) (ε : ℂ) (γ X Y : ℤ → ℂ) : Prop :=
  (∀ n : ℤ, Y (n + 1) * Y n = X n) ∧
    (∀ n : ℤ,
      X (n + 2 * (h : ℤ)) * X n =
        -(1 / ∏ k ∈ Finset.range (h - 1), X (n + 2 * (k : ℤ) + 2)) *
          ((1 / ∏ k ∈ Finset.range h, X (n + 2 * (k : ℤ) + 1)) + γ n)) ∧
    ∀ n : ℤ, γ (n + 2 * (h : ℤ) + 1) = ε * γ n

/-- Unfolding lemma for `IsHigherOrderA6System`. -/
theorem isHigherOrderA6System_iff (h : ℕ) (ε : ℂ) (γ X Y : ℤ → ℂ) :
    IsHigherOrderA6System h ε γ X Y ↔
      (∀ n : ℤ, Y (n + 1) * Y n = X n) ∧
        (∀ n : ℤ,
          X (n + 2 * (h : ℤ)) * X n =
            -(1 / ∏ k ∈ Finset.range (h - 1), X (n + 2 * (k : ℤ) + 2)) *
              ((1 / ∏ k ∈ Finset.range h, X (n + 2 * (k : ℤ) + 1)) + γ n)) ∧
        ∀ n : ℤ, γ (n + 2 * (h : ℤ) + 1) = ε * γ n :=
  Iff.rfl

/-- Eliminating $X_n$ from `IsHigherOrderA6System` yields the single higher-order ordinary
difference equation
$Y_{n+2h+1} Y_n = -\left(\prod_{k=1}^{2h} Y_{n+k}\right)^{-1}
\left(\left(\prod_{k=1}^{2h} Y_{n+k}\right)^{-1} + \gamma_n\right)$. -/
theorem higherOrderA6_eliminated {h : ℕ} (hh : 1 ≤ h) {ε : ℂ} {γ X Y : ℤ → ℂ}
    (hY : ∀ n : ℤ, Y n ≠ 0) (hsys : IsHigherOrderA6System h ε γ X Y) (n : ℤ) :
    Y (n + 2 * (h : ℤ) + 1) * Y n =
      -(1 / ∏ k ∈ Finset.range (2 * h), Y (n + (k : ℤ) + 1)) *
        ((1 / ∏ k ∈ Finset.range (2 * h), Y (n + (k : ℤ) + 1)) + γ n) := by
  obtain ⟨hXY, hXeq, _⟩ := hsys
  have hrel := hXeq n
  have hX_lhs1 : X (n + 2 * (h : ℤ)) = Y (n + 2 * (h : ℤ) + 1) * Y (n + 2 * (h : ℤ)) :=
    (hXY (n + 2 * (h : ℤ))).symm
  have hX_lhs2 : X n = Y (n + 1) * Y n := (hXY n).symm
  rw [hX_lhs1, hX_lhs2, prod_even_X_eq_prod_Y hXY n hh, prod_odd_X_eq_prod_Y hXY n h] at hrel
  set P : ℂ := ∏ k ∈ Finset.range (2 * h), Y (n + (k : ℤ) + 1)
  set Q : ℂ := ∏ j ∈ Finset.range (2 * h - 2), Y (n + (j : ℤ) + 2)
  have hP_factor : P = Q * Y (n + 2 * (h : ℤ)) * Y (n + 1) := by
    dsimp [P, Q]
    have hsplit1 : 2 * h = (2 * h - 1) + 1 := by omega
    have hsplit2 : 2 * h - 1 = (2 * h - 2) + 1 := by omega
    conv_lhs => rw [hsplit1, Finset.prod_range_succ', hsplit2, Finset.prod_range_succ]
    have hshift :
        (∏ k ∈ Finset.range (2 * h - 2), Y (n + ((k + 1 : ℕ) : ℤ) + 1)) =
          ∏ j ∈ Finset.range (2 * h - 2), Y (n + (j : ℤ) + 2) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      congr 1
      push_cast
      ring
    have htop : n + (((2 * h - 2) + 1 : ℕ) : ℤ) + 1 = n + 2 * (h : ℤ) := by
      omega
    have hbot : n + ((0 : ℕ) : ℤ) + 1 = n + 1 := by simp
    rw [hshift, htop, hbot]
  have hP : P ≠ 0 := finset_prod_ne_zero _ fun k _ ↦ hY _
  have hQ : Q ≠ 0 := finset_prod_ne_zero _ fun j _ ↦ hY _
  have hY1 : Y (n + 1) ≠ 0 := hY (n + 1)
  have hY2h : Y (n + 2 * (h : ℤ)) ≠ 0 := hY (n + 2 * (h : ℤ))
  change (Y (n + 2 * (h : ℤ) + 1) * Y (n + 2 * (h : ℤ))) * (Y (n + 1) * Y n) =
    -(1 / Q) * (1 / P + γ n) at hrel
  rw [hP_factor] at hrel ⊢
  field_simp [hQ, hY1, hY2h] at hrel ⊢
  linear_combination hrel

/-- **Theorem 2.3 (ii)**: For $h \ge 1$ and a solution $(X_n, Y_n)$ of
`IsHigherOrderA6System h ε γ X Y` with $Y_n$ nowhere-vanishing, the $(2h+1)$-periodic lattice
function `periodicSolutionA6 h X Y` solves the autonomous discrete KdV equation
`isAutonomousDKdV ε`. -/
theorem theorem_PRsolutions_ii {h : ℕ} (hh : 1 ≤ h) {ε : ℂ} {γ X Y : ℤ → ℂ}
    (hY : ∀ n : ℤ, Y n ≠ 0) (hsys : IsHigherOrderA6System h ε γ X Y) :
    isAutonomousDKdV ε (periodicSolutionA6 h X Y) := by
  have hcast : ∀ n : ℤ, n + ((2 * h + 1 : ℕ) : ℤ) = n + 2 * (h : ℤ) + 1 := fun n ↦ by
    push_cast
    ring
  have hγ : ∀ n : ℤ, γ (n + ((2 * h + 1 : ℕ) : ℤ)) = ε * γ n := fun n ↦ by
    rw [hcast]
    exact hsys.2.2 n
  have hYeq : ∀ n : ℤ,
      Y (n + ((2 * h + 1 : ℕ) : ℤ)) * Y n =
        -(1 / ∏ k ∈ Finset.range ((2 * h + 1) - 1), Y (n + (k : ℤ) + 1)) *
          ((1 / ∏ k ∈ Finset.range ((2 * h + 1) - 1), Y (n + (k : ℤ) + 1)) + γ n) := fun n ↦ by
    rw [hcast]
    simpa only [Nat.add_sub_cancel] using higherOrderA6_eliminated hh hY hsys n
  have hbase := isAutonomousDKdV_of_higherOrderODE (N := 2 * h + 1) (by omega) hY hγ hYeq
  have hsol_eq : ∀ l m : ℤ,
      periodicSolutionA6 h X Y l m =
        Complex.I /
          ∏ k ∈ Finset.range (2 * h + 1), Y (l - ((2 * h + 1 : ℕ) : ℤ) * m + (k : ℤ)) := by
    intro l m
    simp only [periodicSolutionA6_apply]
    congr 1
    set n : ℤ := l - (2 * (h : ℤ) + 1) * m
    have hn_cast : l - ((2 * h + 1 : ℕ) : ℤ) * m = n := by
      dsimp [n]
    rw [hn_cast, prod_odd_X_eq_prod_Y hsys.1 n h, Finset.prod_range_succ']
    congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      congr 1
      push_cast
      ring
    · simp
  rw [isAutonomousDKdV_iff] at hbase ⊢
  intro l m
  rw [hsol_eq, hsol_eq, hsol_eq, hsol_eq]
  exact hbase l m

/-- Alternating sign function taking value $1$ when $n \bmod 2k < k$ and $-1$ otherwise. -/
@[expose] noncomputable def altSign (k : ℤ) (n : ℤ) : ℂ :=
  if n % (2 * k) < k then 1 else -1

/-- Unfolding lemma for `altSign`. -/
theorem altSign_def (k : ℤ) : altSign k = fun n ↦ if n % (2 * k) < k then 1 else -1 := rfl

/-- Application lemma for `altSign`. -/
@[simp] theorem altSign_apply (k n : ℤ) :
    altSign k n = if n % (2 * k) < k then 1 else -1 := rfl

private theorem altSign_sq {k : ℤ} (n : ℤ) : altSign k n ^ 2 = 1 := by
  dsimp [altSign]; split_ifs <;> norm_num

private theorem altSign_ne_zero {k : ℤ} (n : ℤ) : altSign k n ≠ 0 := by
  dsimp [altSign]; split_ifs <;> norm_num

private theorem altSign_shift {k : ℤ} (hk : 0 < k) (n : ℤ) :
    altSign k (n + k) = -altSign k n := by
  have h2k : 0 < 2 * k := by omega
  have hr_nonneg : 0 ≤ n % (2 * k) := Int.emod_nonneg n (by omega)
  have hr_lt : n % (2 * k) < 2 * k := Int.emod_lt_of_pos n h2k
  have hkmod : k % (2 * k) = k := Int.emod_eq_of_lt hk.le (by omega)
  have hmod : (n + k) % (2 * k) = (n % (2 * k) + k) % (2 * k) := by
    rw [Int.add_emod, hkmod]
  dsimp [altSign]
  by_cases h : n % (2 * k) < k
  · have hnk : (n + k) % (2 * k) = n % (2 * k) + k := by
      rw [hmod, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hnk]
    simp only [show ¬(n % (2 * k) + k < k) by omega, h, ↓reduceIte]
  · have hsub_eq : n % (2 * k) + k = (n % (2 * k) - k) + 1 * (2 * k) := by ring
    have hnk : (n + k) % (2 * k) = n % (2 * k) - k := by
      rw [hmod, hsub_eq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hnk]
    simp only [show n % (2 * k) - k < k by omega, h, ↓reduceIte]
    norm_num

/-- Concrete non-vacuity witness over $\mathbb{C}$ for `theorem_PRsolutions_i` with $h = 2$,
$\varepsilon = -1$, non-constant $X_n = 2 \cdot \mathrm{alt}_4(n)$, and
$\gamma_n = \frac{255}{8} \mathrm{alt}_4(n+1) \mathrm{alt}_4(n+2) \mathrm{alt}_4(n+3)$. -/
theorem theorem_PRsolutions_i_nonvacuous :
    let X : ℤ → ℂ := fun n ↦ 2 * altSign 4 n
    let γ : ℤ → ℂ := fun n ↦
      (255 / 8 : ℂ) * (altSign 4 (n + 1) * altSign 4 (n + 2) * altSign 4 (n + 3))
    IsHigherOrderA7ODE 2 (-1 : ℂ) γ X ∧
      isAutonomousDKdV (-1 : ℂ) (periodicSolutionA7 2 X) ∧
      periodicSolutionA7 2 X 0 0 ≠ periodicSolutionA7 2 X 1 0 := by
  intro X γ
  have hsh : ∀ m : ℤ, altSign 4 (m + 4) = -altSign 4 m := altSign_shift (by norm_num)
  have hX_ne : ∀ n : ℤ, X n ≠ 0 :=
    fun n ↦ mul_ne_zero (by norm_num) (altSign_ne_zero n)
  have hode : IsHigherOrderA7ODE 2 (-1 : ℂ) γ X := by
    rw [isHigherOrderA7ODE_iff]
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · dsimp only [γ]
      rw [show n + 2 * ((2 : ℕ) : ℤ) + 1 = (n + 1) + 4 by ring,
        show n + 2 * ((2 : ℕ) : ℤ) + 2 = (n + 2) + 4 by ring,
        show n + 2 * ((2 : ℕ) : ℤ) + 3 = (n + 3) + 4 by ring,
        hsh (n + 1), hsh (n + 2), hsh (n + 3)]
      ring
    · have hprod : (∏ k ∈ Finset.range (2 * 2 - 1), X (n + (k : ℤ) + 1)) =
          8 * (altSign 4 (n + 1) * altSign 4 (n + 2) * altSign 4 (n + 3)) := by
        rw [show 2 * 2 - 1 = 3 by rfl, Finset.prod_range_succ, Finset.prod_range_succ,
          Finset.prod_range_succ, Finset.prod_range_zero]
        dsimp only [X]
        rw [show n + ((0 : ℕ) : ℤ) + 1 = n + 1 by ring,
          show n + ((1 : ℕ) : ℤ) + 1 = n + 2 by norm_num; ring,
          show n + ((2 : ℕ) : ℤ) + 1 = n + 3 by norm_num; ring]
        ring
      rw [hprod]
      set s : ℂ := altSign 4 (n + 1) * altSign 4 (n + 2) * altSign 4 (n + 3)
      have hs_sq : s ^ 2 = 1 := by
        dsimp only [s]
        rw [mul_pow, mul_pow, altSign_sq, altSign_sq, altSign_sq]; norm_num
      have hs_ne : s ≠ 0 :=
        mul_ne_zero (mul_ne_zero (altSign_ne_zero _) (altSign_ne_zero _)) (altSign_ne_zero _)
      dsimp only [γ]
      rw [show n + 2 * ((2 : ℕ) : ℤ) = n + 4 by ring]
      have hlhs : X (n + 4) * X n = -4 := by
        dsimp only [X]; rw [hsh n]
        calc (2 * -altSign 4 n) * (2 * altSign 4 n) = -4 * altSign 4 n ^ 2 := by ring
          _ = -4 := by rw [altSign_sq]; ring
      have hrhs : -(1 / (8 * s)) * (1 / (8 * s) + (255 / 8 : ℂ) * s) = -4 := by
        calc -(1 / (8 * s)) * (1 / (8 * s) + (255 / 8 : ℂ) * s)
            = -(1 + 255 * s ^ 2) / (64 * s ^ 2) := by field_simp [hs_ne]; ring
          _ = -4 := by rw [hs_sq]; norm_num
      rw [hlhs, hrhs]
  have hnc : periodicSolutionA7 2 X 0 0 ≠ periodicSolutionA7 2 X 1 0 := by
    simp only [periodicSolutionA7_apply, Nat.cast_ofNat, mul_zero, sub_zero]
    rw [show 2 * 2 = 4 by rfl]
    conv_lhs =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    conv_rhs =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    simp only [X, altSign_apply]
    norm_num
    intro h
    have hz : (Complex.I : ℂ) = 0 := by linear_combination 8 * h
    exact Complex.I_ne_zero hz
  exact ⟨hode, theorem_PRsolutions_i (by decide) hX_ne hode, hnc⟩

/-- Concrete non-vacuity witness over $\mathbb{C}$ for `theorem_PRsolutions_ii` with $h = 2$,
$\varepsilon = 1$, non-constant $Y_n = 2 \cdot \mathrm{alt}_5(n)$,
$X_n = 4 \cdot \mathrm{alt}_5(n+1) \mathrm{alt}_5(n)$, and
$\gamma_n = \frac{1023}{16} \prod_{k=1}^{4} \mathrm{alt}_5(n+k)$. -/
theorem theorem_PRsolutions_ii_nonvacuous :
    let Y : ℤ → ℂ := fun n ↦ 2 * altSign 5 n
    let X : ℤ → ℂ := fun n ↦ 4 * altSign 5 (n + 1) * altSign 5 n
    let γ : ℤ → ℂ := fun n ↦
      (1023 / 16 : ℂ) * (altSign 5 (n + 1) * altSign 5 (n + 2) *
        altSign 5 (n + 3) * altSign 5 (n + 4))
    IsHigherOrderA6System 2 (1 : ℂ) γ X Y ∧
      isAutonomousDKdV (1 : ℂ) (periodicSolutionA6 2 X Y) ∧
      periodicSolutionA6 2 X Y 0 0 ≠ periodicSolutionA6 2 X Y 1 0 := by
  intro Y X γ
  have hsh : ∀ m : ℤ, altSign 5 (m + 5) = -altSign 5 m := altSign_shift (by norm_num)
  have hY_ne : ∀ n : ℤ, Y n ≠ 0 :=
    fun n ↦ mul_ne_zero (by norm_num) (altSign_ne_zero n)
  have hsys : IsHigherOrderA6System 2 (1 : ℂ) γ X Y := by
    rw [isHigherOrderA6System_iff]
    refine ⟨fun n ↦ by dsimp only [Y, X]; ring, fun n ↦ ?_, fun n ↦ ?_⟩
    · have hQ : (∏ k ∈ Finset.range (2 - 1), X (n + 2 * (k : ℤ) + 2)) =
          4 * altSign 5 (n + 3) * altSign 5 (n + 2) := by
        rw [show 2 - 1 = 1 by rfl, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
        dsimp only [X]
        rw [show n + 2 * ((0 : ℕ) : ℤ) + 2 + 1 = n + 3 by norm_num; ring,
          show n + 2 * ((0 : ℕ) : ℤ) + 2 = n + 2 by norm_num]
      have hR : (∏ k ∈ Finset.range 2, X (n + 2 * (k : ℤ) + 1)) =
          16 * (altSign 5 (n + 1) * altSign 5 (n + 2) * altSign 5 (n + 3) * altSign 5 (n + 4)) := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
        dsimp only [X]
        rw [show n + 2 * ((0 : ℕ) : ℤ) + 1 + 1 = n + 2 by norm_num; ring,
          show n + 2 * ((0 : ℕ) : ℤ) + 1 = n + 1 by norm_num,
          show n + 2 * ((1 : ℕ) : ℤ) + 1 + 1 = n + 4 by norm_num; ring,
          show n + 2 * ((1 : ℕ) : ℤ) + 1 = n + 3 by norm_num; ring]
        ring
      rw [hQ, hR]
      set a0 := altSign 5 n
      set a1 := altSign 5 (n + 1)
      set a2 := altSign 5 (n + 2)
      set a3 := altSign 5 (n + 3)
      set a4 := altSign 5 (n + 4)
      have h1_ne : a1 ≠ 0 := altSign_ne_zero _
      have h2_ne : a2 ≠ 0 := altSign_ne_zero _
      have h3_ne : a3 ≠ 0 := altSign_ne_zero _
      have h4_ne : a4 ≠ 0 := altSign_ne_zero _
      have hlhs : X (n + 4) * X n = -16 * a1 * a4 := by
        dsimp only [X]
        rw [show n + 4 + 1 = n + 5 by ring, hsh n]
        calc (4 * -a0 * a4) * (4 * a1 * a0) = -16 * a1 * a4 * a0 ^ 2 := by ring
          _ = -16 * a1 * a4 := by rw [altSign_sq]; ring
      dsimp only [γ]
      rw [show n + 2 * ((2 : ℕ) : ℤ) = n + 4 by ring, hlhs]
      have hden : (64 : ℂ) * a1 * a2 ^ 2 * a3 ^ 2 * a4 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1_ne)
          (pow_ne_zero 2 h2_ne)) (pow_ne_zero 2 h3_ne)) h4_ne
      calc -16 * a1 * a4
          = -(1 + 1023 * a1 ^ 2 * a2 ^ 2 * a3 ^ 2 * a4 ^ 2) /
              (64 * a1 * a2 ^ 2 * a3 ^ 2 * a4) := by
            rw [eq_div_iff hden, altSign_sq, altSign_sq, altSign_sq, altSign_sq]
            have h1sq : a1 ^ 2 = 1 := altSign_sq _
            have h4sq : a4 ^ 2 = 1 := altSign_sq _
            calc (-16 * a1 * a4) * (64 * a1 * 1 * 1 * a4)
                = -1024 * a1 ^ 2 * a4 ^ 2 := by ring
              _ = -(1 + 1023 * 1 * 1 * 1 * 1) := by rw [h1sq, h4sq]; norm_num
        _ = -(1 / (4 * a3 * a2)) * (1 / (16 * (a1 * a2 * a3 * a4)) +
              (1023 / 16 : ℂ) * (a1 * a2 * a3 * a4)) := by
            field_simp [h1_ne, h2_ne, h3_ne, h4_ne]; ring
    · dsimp only [γ]
      rw [show n + 2 * ((2 : ℕ) : ℤ) + 1 + 1 = (n + 1) + 5 by ring,
        show n + 2 * ((2 : ℕ) : ℤ) + 1 + 2 = (n + 2) + 5 by ring,
        show n + 2 * ((2 : ℕ) : ℤ) + 1 + 3 = (n + 3) + 5 by ring,
        show n + 2 * ((2 : ℕ) : ℤ) + 1 + 4 = (n + 4) + 5 by ring,
        hsh (n + 1), hsh (n + 2), hsh (n + 3), hsh (n + 4)]
      ring
  have hnc : periodicSolutionA6 2 X Y 0 0 ≠ periodicSolutionA6 2 X Y 1 0 := by
    simp only [periodicSolutionA6_apply, Nat.cast_ofNat, mul_zero, sub_zero]
    conv_lhs =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    conv_rhs =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    simp only [X, Y, altSign_apply]
    norm_num
    intro h
    have hz : (Complex.I : ℂ) = 0 := by linear_combination 16 * h
    exact Complex.I_ne_zero hz
  exact ⟨hsys, theorem_PRsolutions_ii (by decide) hY_ne hsys, hnc⟩

end PeriodicSolutions

end Papers.arxiv_2503_06013
