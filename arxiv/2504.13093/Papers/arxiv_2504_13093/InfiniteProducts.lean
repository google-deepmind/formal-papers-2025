module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Lazar, "A lattice point counting
   approach for the study of the number of self-avoiding walks on $\mathbb{Z}^{d}$",
   arXiv:2504.13093v2, https://arxiv.org/abs/2504.13093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselProduct
public import PaperLib.Analysis.SpecialFunctions.Sinc
public import PaperLib.Combinatorics.Grid.SelfAvoidingWalk
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Infinite Product Expansions and Automaton Self-Avoiding Walk Lower Bounds

This module formalizes the infinite product expansions for $\mathrm{sinc}(2\pi x)$ and
$J_1(x) / x$ together with a $7$-state finite-state automaton Perron–Frobenius lower bound
$15^m \le c_{3m}(2)$ on $\mathbb{Z}^2$ and the resulting exponential decay of
$(3\pi / 4)^{3m} / c_{3m}(2)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_13093.sinc_two_pi_mul_hasProd`,
  `Papers.arxiv_2504_13093.sinc_two_pi_mul_eq_tprod`,
  `Papers.arxiv_2504_13093.sinc_two_pi_mul_eq_tprod_pnat`: Euler's infinite product expansion
  $\mathrm{sinc}(2\pi x) = \prod_{m \ge 1} (1 - 4x^2 / m^2)$ in `HasProd`, `ℕ`-indexed `tprod`,
  and `ℕ+`-indexed `tprod` forms.
* `Papers.arxiv_2504_13093.besselJ_one_div_eq_half_besselJNormalized`,
  `Papers.arxiv_2504_13093.besselJ_one_div_hasProd`,
  `Papers.arxiv_2504_13093.besselJ_one_div_eq_tprod`: Hadamard's infinite product expansion
  $J_1(x) / x = \frac{1}{2} \prod_{m \ge 1} (1 - x^2 / j_m^2)$ for $x \ne 0$.
* `Papers.arxiv_2504_13093.fifteen_pow_le_sawCount_two`: exponential lower bound
  $15^m \le c_{3m}(2)$ proved via an injective $7$-state finite-state automaton into
  self-avoiding walks on $\mathbb{Z}^2$ with Perron–Frobenius weights $(6, 6, 5, 4, 4, 3, 1)$.
* `Papers.arxiv_2504_13093.three_pi_div_four_cubed_lt_fifteen`,
  `Papers.arxiv_2504_13093.ratio_three_pi_div_four_pow_div_sawCount_tendsto_zero`: strict
  comparison $(3\pi / 4)^3 < 15$ and exponential decay $(3\pi / 4)^{3m} / c_{3m}(2) \to 0$.

## Source correspondence

* `main.tex` (`arXiv:2504.13093v2`):
  - Section 4.1: `sinc_two_pi_mul_hasProd`,
    `sinc_two_pi_mul_eq_tprod`, `sinc_two_pi_mul_eq_tprod_pnat`.
  - Section 4.1: `besselJ_one_div_eq_half_besselJNormalized`,
    `besselJ_one_div_hasProd`, `besselJ_one_div_eq_tprod`.
  - Section 1 and Section 4.3: `fifteen_pow_le_sawCount_two`,
    `three_pi_div_four_cubed_lt_fifteen`, `ratio_three_pi_div_four_pow_div_sawCount_tendsto_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_13093

open Filter
open scoped Topology

/-! ### 1. Infinite product expansions for `sinc (2 * π * x)` and `J₁(x) / x` -/

private lemma hasProd_re_of_ofReal {β : Type*} {f : β → ℝ} {z : ℂ}
    (h : HasProd (fun b ↦ (f b : ℂ)) z) : HasProd f z.re := by
  have hre := (Complex.reCLM.continuous.tendsto z).comp h
  refine hre.congr fun s ↦ ?_
  simp only [Function.comp_apply, Complex.reCLM_apply]
  have hprod : ∏ b ∈ s, (f b : ℂ) = ((∏ b ∈ s, f b : ℝ) : ℂ) := by push_cast; rfl
  rw [hprod, Complex.ofReal_re]

/-- Euler's infinite product expansion for `Real.sinc (2 * Real.pi * x)` in `HasProd` form. -/
theorem sinc_two_pi_mul_hasProd (x : ℝ) :
    HasProd (fun m : ℕ ↦ 1 - 4 * x ^ 2 / ((m : ℝ) + 1) ^ 2) (Real.sinc (2 * Real.pi * x)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h2x : (2 * x : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hx)
    have hprod : HasProd (fun m : ℕ ↦ 1 + sineTerm (2 * x : ℂ) m)
        (Complex.sin (Real.pi * (2 * x : ℂ)) / (Real.pi * (2 * x : ℂ))) := by
      rw [← euler_sineTerm_tprod h2x]
      exact (multipliable_sineTerm (2 * x : ℂ)).hasProd
    have hterm : (fun m : ℕ ↦ 1 + sineTerm (2 * x : ℂ) m) =
        fun m : ℕ ↦ ((1 - 4 * x ^ 2 / ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
      ext m
      simp only [sineTerm]
      push_cast
      ring
    have hval : Complex.sin (Real.pi * (2 * x : ℂ)) / (Real.pi * (2 * x : ℂ)) =
        ((Real.sinc (2 * Real.pi * x) : ℝ) : ℂ) := by
      have harg : (Real.pi : ℂ) * (2 * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) := by
        push_cast; ring
      have hne : 2 * Real.pi * x ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx
      rw [harg, ← Complex.ofReal_sin, ← Complex.ofReal_div, Real.sinc_of_ne_zero hne]
    rw [hterm, hval] at hprod
    simpa using hasProd_re_of_ofReal hprod

/-- Euler's infinite product expansion for `Real.sinc (2 * Real.pi * x)` indexed over `ℕ`. -/
theorem sinc_two_pi_mul_eq_tprod (x : ℝ) :
    Real.sinc (2 * Real.pi * x) = ∏' m : ℕ, (1 - 4 * x ^ 2 / ((m : ℝ) + 1) ^ 2) :=
  (sinc_two_pi_mul_hasProd x).tprod_eq.symm

/-- Euler's infinite product expansion for `Real.sinc (2 * Real.pi * x)` indexed over `ℕ+`. -/
theorem sinc_two_pi_mul_eq_tprod_pnat (x : ℝ) :
    Real.sinc (2 * Real.pi * x) = ∏' m : ℕ+, (1 - 4 * x ^ 2 / (m : ℝ) ^ 2) := by
  rw [sinc_two_pi_mul_eq_tprod,
    tprod_pnat_eq_tprod_succ (f := fun m : ℕ ↦ 1 - 4 * x ^ 2 / (m : ℝ) ^ 2)]
  refine tprod_congr fun m ↦ ?_
  push_cast
  rfl

/-- Normalization identity `J₁(x) / x = (1 / 2) * Real.besselJNormalized 1 (x ^ 2)` for
`x ≠ 0`. -/
theorem besselJ_one_div_eq_half_besselJNormalized (x : ℝ) (hx : x ≠ 0) :
    Real.besselJ 1 x / x = (1 / 2) * Real.besselJNormalized 1 (x ^ 2) := by
  have h1 : (-1 : ℝ) < 1 := by norm_num
  rw [Real.besselJ_eq_rpow_mul_besselJNormalized h1 x, Real.rpow_one]
  have hG : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [hG]
  field_simp [hx]

/-- Hadamard's infinite product expansion for `2 * (J₁(x) / x)` in `HasProd` form for `x ≠ 0`. -/
theorem besselJ_one_div_hasProd (x : ℝ) (hx : x ≠ 0) :
    HasProd (fun m : ℕ ↦ 1 - x ^ 2 / (Real.besselJOrderZero 1 (m + 1)) ^ 2)
      (2 * (Real.besselJ 1 x / x)) := by
  have h1 : (-1 : ℝ) < 1 := by norm_num
  have hprod := Complex.hasProd_besselJNormalized h1 ((x ^ 2 : ℝ) : ℂ)
  have hterm :
      (fun m : ℕ ↦ 1 - ((x ^ 2 : ℝ) : ℂ) / ((Real.besselJOrderZero 1 (m + 1) : ℂ) ^ 2)) =
        fun m : ℕ ↦ ((1 - x ^ 2 / (Real.besselJOrderZero 1 (m + 1)) ^ 2 : ℝ) : ℂ) := by
    ext m
    push_cast
    rfl
  rw [hterm] at hprod
  have hre := hasProd_re_of_ofReal hprod
  have hnorm_eq : (Complex.besselJNormalized ((1 : ℝ) : ℂ) ((x ^ 2 : ℝ) : ℂ)).re =
      2 * (Real.besselJ 1 x / x) := by
    rw [← Real.besselJNormalized_eq_re 1 (x ^ 2), besselJ_one_div_eq_half_besselJNormalized x hx]
    ring
  rwa [hnorm_eq] at hre

/-- Hadamard's infinite product expansion for `J₁(x) / x` for `x ≠ 0`. -/
theorem besselJ_one_div_eq_tprod (x : ℝ) (hx : x ≠ 0) :
    Real.besselJ 1 x / x =
      (1 / 2) * ∏' m : ℕ, (1 - x ^ 2 / (Real.besselJOrderZero 1 (m + 1)) ^ 2) := by
  rw [(besselJ_one_div_hasProd x hx).tprod_eq]
  ring

/-! ### 2. 7-state finite-state automaton lower bound and exponential decay -/

private inductive AutoState : Type
  | fresh0
  | fresh1
  | sameF
  | sameT
  | opp
  | backF
  | backT
  deriving DecidableEq

private def autoStateEquivFin7 : AutoState ≃ Fin 7 where
  toFun
    | .fresh0 => 0 | .fresh1 => 1 | .sameF => 2 | .sameT => 3
    | .opp => 4 | .backF => 5 | .backT => 6
  invFun
    | ⟨0, _⟩ => .fresh0 | ⟨1, _⟩ => .fresh1 | ⟨2, _⟩ => .sameF | ⟨3, _⟩ => .sameT
    | ⟨4, _⟩ => .opp | ⟨5, _⟩ => .backF | ⟨6, _⟩ => .backT
  left_inv q := by cases q <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance instFintypeAutoState : Fintype AutoState :=
  Fintype.ofEquiv (Fin 7) autoStateEquivFin7.symm

private def autoWeight : AutoState → ℕ
  | .fresh0 | .fresh1 => 6 | .sameF => 5 | .sameT | .opp => 4 | .backF => 3 | .backT => 1

private def autoDeg : AutoState → ℕ
  | .fresh0 | .fresh1 | .sameF => 3 | .sameT | .opp | .backF => 2 | .backT => 1

private def autoNextState (q : AutoState) (e : Fin (autoDeg q)) : AutoState :=
  match q with
  | .fresh0 => match e.val with | 0 => .fresh0 | _ => .sameF
  | .fresh1 => match e.val with | 0 => .fresh0 | 1 => .sameF | _ => .opp
  | .sameF => match e.val with | 0 => .fresh1 | 1 => .sameF | _ => .backT
  | .sameT => match e.val with | 0 => .fresh1 | _ => .sameF
  | .opp => match e.val with | 0 => .fresh1 | _ => .opp
  | .backF => match e.val with | 0 => .backF | _ => .sameT
  | .backT => .backF

private def autoNextSign (q : AutoState) (e : Fin (autoDeg q)) (s : Bool) : Bool :=
  match q with
  | .fresh0 => match e.val with | 2 => !s | _ => s
  | .opp => match e.val with | 0 => !s | _ => s
  | _ => s

private def autoStepDir (q : AutoState) (e : Fin (autoDeg q)) (s : Bool) : Fin 2 × Bool :=
  match q with
  | .fresh0 => match e.val with | 0 => (0, true) | 1 => (1, s) | _ => (1, !s)
  | .fresh1 => match e.val with | 0 => (0, true) | 1 => (1, s) | _ => (1, !s)
  | .sameF => match e.val with | 0 => (0, true) | 1 => (1, s) | _ => (0, false)
  | .sameT => match e.val with | 0 => (0, true) | _ => (1, s)
  | .opp => match e.val with | 0 => (0, true) | _ => (1, !s)
  | .backF => match e.val with | 0 => (1, s) | _ => (0, true)
  | .backT => (1, s)

private lemma autoStepDir_injective (q : AutoState) (s : Bool) :
    Function.Injective (fun e : Fin (autoDeg q) ↦ autoStepDir q e s) := by
  cases q <;> intro e₁ e₂ h <;> fin_cases e₁ <;> fin_cases e₂ <;> cases s <;>
    simp_all [autoStepDir]

private inductive AutoWalk : AutoState → ℕ → Type
  | nil (q : AutoState) : AutoWalk q 0
  | cons {q : AutoState} {n : ℕ} (e : Fin (autoDeg q))
      (rest : AutoWalk (autoNextState q e) n) : AutoWalk q (n + 1)

private def autoWalkEnd : {q : AutoState} → {n : ℕ} → AutoWalk q n → AutoState
  | q, 0, .nil _ => q
  | _, _ + 1, .cons _ rest => autoWalkEnd rest

private def autoWalkSteps : (q : AutoState) → Bool → (n : ℕ) → AutoWalk q n →
    (Fin n → Fin 2 × Bool)
  | _, _, 0, .nil _ => fun i ↦ Fin.elim0 i
  | q, s, n + 1, .cons e rest => fun i ↦
      Fin.cases (autoStepDir q e s)
        (autoWalkSteps (autoNextState q e) (autoNextSign q e s) n rest) i

private lemma autoWalkSteps_injective (q : AutoState) (s : Bool) (n : ℕ) :
    Function.Injective (autoWalkSteps q s n) := by
  induction n generalizing q s with
  | zero =>
    intro p₁ p₂ _
    cases p₁; cases p₂; rfl
  | succ m ih =>
    intro p₁ p₂ h
    cases p₁ with
    | cons e₁ r₁ =>
      cases p₂ with
      | cons e₂ r₂ =>
        have h0 : autoStepDir q e₁ s = autoStepDir q e₂ s := by
          simpa [autoWalkSteps] using congrFun h 0
        have he : e₁ = e₂ := autoStepDir_injective q s h0
        subst he
        have hrest : autoWalkSteps (autoNextState q e₁) (autoNextSign q e₁ s) m r₁ =
            autoWalkSteps (autoNextState q e₁) (autoNextSign q e₁ s) m r₂ := by
          funext i
          simpa [autoWalkSteps] using congrFun h i.succ
        rw [ih _ _ hrest]

private def autoWalkZeroEquiv (q : AutoState) : AutoWalk q 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .nil q
  left_inv p := by cases p; rfl
  right_inv _ := rfl

private def autoWalkSuccEquiv (q : AutoState) (n : ℕ) :
    AutoWalk q (n + 1) ≃ Σ e : Fin (autoDeg q), AutoWalk (autoNextState q e) n where
  toFun
    | .cons e rest => ⟨e, rest⟩
  invFun p := .cons p.1 p.2
  left_inv p := by cases p; rfl
  right_inv _ := rfl

private instance instFintypeAutoWalk (q : AutoState) (n : ℕ) : Fintype (AutoWalk q n) := by
  induction n generalizing q with
  | zero => exact Fintype.ofEquiv Unit (autoWalkZeroEquiv q).symm
  | succ m ih =>
    exact Fintype.ofEquiv (Σ e : Fin (autoDeg q), AutoWalk (autoNextState q e) m)
      (autoWalkSuccEquiv q m).symm

private abbrev AutoTriple (q : AutoState) : Type :=
  Σ (e₁ : Fin (autoDeg q)) (e₂ : Fin (autoDeg (autoNextState q e₁))),
    Fin (autoDeg (autoNextState (autoNextState q e₁) e₂))

private def autoTripleEnd (q : AutoState) (t : AutoTriple q) : AutoState :=
  autoNextState (autoNextState (autoNextState q t.1) t.2.1) t.2.2

private def autoWalkThreeMulSuccEquiv (q : AutoState) (m : ℕ) :
    AutoWalk q (3 * (m + 1)) ≃ Σ t : AutoTriple q, AutoWalk (autoTripleEnd q t) (3 * m) where
  toFun
    | .cons e₁ (.cons e₂ (.cons e₃ rest)) => ⟨⟨e₁, e₂, e₃⟩, rest⟩
  invFun p := .cons p.1.1 (.cons p.1.2.1 (.cons p.1.2.2 p.2))
  left_inv p := by
    cases p with
    | cons e₁ r₁ =>
      cases r₁ with
      | cons e₂ r₂ =>
        cases r₂ with
        | cons e₃ rest => rfl
  right_inv _ := rfl

private lemma autoTriple_weight_ineq :
    ∀ q : AutoState, 15 * autoWeight q ≤ ∑ t : AutoTriple q, autoWeight (autoTripleEnd q t) := by
  decide

private lemma autoWeight_le_six : ∀ q : AutoState, autoWeight q ≤ 6 := by
  decide

private lemma sum_autoWalkEnd_weight_ge (m : ℕ) (q : AutoState) :
    15 ^ m * autoWeight q ≤ ∑ p : AutoWalk q (3 * m), autoWeight (autoWalkEnd p) := by
  induction m generalizing q with
  | zero =>
    rw [Fintype.sum_equiv (autoWalkZeroEquiv q) _ (fun _ ↦ autoWeight q) (fun p ↦ by cases p; rfl)]
    simp
  | succ k ih =>
    have heq : ∀ p : AutoWalk q (3 * (k + 1)),
        autoWeight (autoWalkEnd p) =
          autoWeight (autoWalkEnd (autoWalkThreeMulSuccEquiv q k p).2) := by
      intro p
      cases p with
      | cons e₁ r₁ =>
        cases r₁ with
        | cons e₂ r₂ =>
          cases r₂ with
          | cons e₃ rest => rfl
    rw [Fintype.sum_equiv (autoWalkThreeMulSuccEquiv q k) _
      (fun x ↦ autoWeight (autoWalkEnd x.2)) heq, Fintype.sum_sigma]
    have h1 : ∑ t : AutoTriple q, 15 ^ k * autoWeight (autoTripleEnd q t) ≤
        ∑ t : AutoTriple q, ∑ rest : AutoWalk (autoTripleEnd q t) (3 * k),
          autoWeight (autoWalkEnd rest) :=
      Finset.sum_le_sum fun t _ ↦ ih (autoTripleEnd q t)
    have h2 : 15 ^ (k + 1) * autoWeight q ≤
        ∑ t : AutoTriple q, 15 ^ k * autoWeight (autoTripleEnd q t) := by
      rw [← Finset.mul_sum, pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left (15 ^ k) (autoTriple_weight_ineq q)
    exact h2.trans h1

private lemma fifteen_pow_le_card_autoWalk (m : ℕ) :
    15 ^ m ≤ Fintype.card (AutoWalk .fresh0 (3 * m)) := by
  have h1 := sum_autoWalkEnd_weight_ge m .fresh0
  have h2 : ∑ p : AutoWalk .fresh0 (3 * m), autoWeight (autoWalkEnd p) ≤
      ∑ _p : AutoWalk .fresh0 (3 * m), 6 :=
    Finset.sum_le_sum fun p _ ↦ autoWeight_le_six (autoWalkEnd p)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  have h3 : 15 ^ m * 6 ≤ Fintype.card (AutoWalk .fresh0 (3 * m)) * 6 := h1.trans h2
  exact Nat.le_of_mul_le_mul_right h3 (by decide)

private def boolSgn (s : Bool) : ℤ := if s then 1 else -1

private def ValidConfig (q : AutoState) (s : Bool) (x y M y₀ : ℤ)
    (V : Finset (ℤ × ℤ)) : Prop :=
  let σ := boolSgn s
  (match q with
    | .backF | .backT => x = M - 1
    | _ => x = M) ∧
  (match q with
    | .fresh0 | .fresh1 => y = y₀
    | .opp => (-σ) * y₀ < (-σ) * y
    | _ => σ * y₀ < σ * y) ∧
  (∀ p ∈ V, p.1 ≤ M ∧
    match q with
    | .fresh0 => p.1 ≠ M ∧ (p.1 = M - 1 → p.2 = y₀)
    | .fresh1 => p.1 ≠ M ∧ (p.1 = M - 1 → σ * p.2 ≤ σ * y₀)
    | .sameF => (p.1 = M → σ * y₀ ≤ σ * p.2 ∧ σ * p.2 < σ * y) ∧
        (p.1 = M - 1 → σ * p.2 < σ * y)
    | .sameT => (p.1 = M → σ * y₀ ≤ σ * p.2 ∧ σ * p.2 < σ * y) ∧
        (p.1 = M - 1 → σ * p.2 ≤ σ * y)
    | .opp => (p.1 = M → (-σ) * y₀ ≤ (-σ) * p.2 ∧ (-σ) * p.2 < (-σ) * y) ∧
        (p.1 = M - 1 → σ * p.2 ≤ σ * y₀)
    | .backF => (p.1 = M → σ * y₀ ≤ σ * p.2 ∧ σ * p.2 < σ * y) ∧
        (p.1 = M - 1 → σ * p.2 < σ * y)
    | .backT => (p.1 = M → σ * y₀ ≤ σ * p.2 ∧ σ * p.2 ≤ σ * y) ∧
        (p.1 = M - 1 → σ * p.2 < σ * y))

private lemma validConfig_not_mem {q : AutoState} {s : Bool} {x y M y₀ : ℤ}
    {V : Finset (ℤ × ℤ)} (h : ValidConfig q s x y M y₀ V) : (x, y) ∉ V := by
  intro hmem
  rcases h with ⟨hx, hy, hp⟩
  obtain ⟨_, hq⟩ := hp (x, y) hmem
  cases q <;> cases s <;> simp [boolSgn] at hx hy hq ⊢ <;> omega

private def stepCoord (d : Fin 2 × Bool) (x y : ℤ) : ℤ × ℤ :=
  match d with
  | (⟨0, _⟩, true) => (x + 1, y)
  | (⟨0, _⟩, false) => (x - 1, y)
  | (⟨1, _⟩, true) => (x, y + 1)
  | (⟨1, _⟩, false) => (x, y - 1)

private def nextMaxX (q : AutoState) (e : Fin (autoDeg q)) (M : ℤ) : ℤ :=
  match q, e.val with
  | .fresh0, 0 => M + 1
  | .fresh1, 0 => M + 1
  | .sameF, 0 => M + 1
  | .sameT, 0 => M + 1
  | .opp, 0 => M + 1
  | _, _ => M

private def nextEntryY (q : AutoState) (e : Fin (autoDeg q)) (y y₀ : ℤ) : ℤ :=
  match q, e.val with
  | .fresh0, 0 => y
  | .fresh1, 0 => y
  | .sameF, 0 => y
  | .sameT, 0 => y
  | .opp, 0 => y
  | _, _ => y₀

private lemma validConfig_step {q : AutoState} {s : Bool} {x y M y₀ : ℤ}
    {V : Finset (ℤ × ℤ)} (h : ValidConfig q s x y M y₀ V) (e : Fin (autoDeg q)) :
    let xy' := stepCoord (autoStepDir q e s) x y
    ValidConfig (autoNextState q e) (autoNextSign q e s) xy'.1 xy'.2
      (nextMaxX q e M) (nextEntryY q e y y₀) (insert (x, y) V) := by
  rcases h with ⟨hx, hy, hp⟩
  refine ⟨?_, ?_, ?_⟩
  · cases q <;> fin_cases e <;> cases s <;>
      simp [autoStepDir, stepCoord, autoNextState, nextMaxX] at hx ⊢ <;> omega
  · cases q <;> fin_cases e <;> cases s <;>
      simp [autoStepDir, stepCoord, autoNextState, autoNextSign, nextEntryY, boolSgn] at hy ⊢ <;>
      omega
  · intro p hp'
    rcases Finset.mem_insert.mp hp' with rfl | hpV
    · cases q <;> fin_cases e <;> cases s <;>
        simp [autoStepDir, stepCoord, autoNextState, autoNextSign, nextMaxX, nextEntryY,
          boolSgn] at hx hy ⊢ <;> omega
    · obtain ⟨hpM, hq⟩ := hp p hpV
      cases q <;> fin_cases e <;> cases s <;>
        simp [autoStepDir, stepCoord, autoNextState, autoNextSign, nextMaxX, nextEntryY,
          boolSgn] at hx hy hpM hq ⊢ <;> omega

private def walkSitesFrom : (q : AutoState) → Bool → (n : ℕ) → AutoWalk q n → ℤ × ℤ →
    Fin (n + 1) → ℤ × ℤ
  | _, _, 0, .nil _, xy => fun _ ↦ xy
  | q, s, n + 1, .cons e rest, xy => fun k ↦
      Fin.cases xy (walkSitesFrom (autoNextState q e) (autoNextSign q e s) n rest
        (stepCoord (autoStepDir q e s) xy.1 xy.2)) k

private lemma walkSitesFrom_injective_and_disjoint {q : AutoState} {s : Bool} {n : ℕ}
    (p : AutoWalk q n) {x y M y₀ : ℤ} {V : Finset (ℤ × ℤ)}
    (h : ValidConfig q s x y M y₀ V) :
    Function.Injective (walkSitesFrom q s n p (x, y)) ∧
      ∀ k : Fin (n + 1), walkSitesFrom q s n p (x, y) k ∉ V := by
  induction n generalizing q s x y M y₀ V with
  | zero =>
    cases p
    refine ⟨fun j k _ ↦ Fin.ext (by omega), fun _ ↦ validConfig_not_mem h⟩
  | succ m ih =>
    cases p with
    | cons e rest =>
      have h0 : (x, y) ∉ V := validConfig_not_mem h
      obtain ⟨hinj, hdisj⟩ := ih rest (validConfig_step h e)
      refine ⟨?_, ?_⟩
      · intro j k hjk
        induction j using Fin.cases with
        | zero =>
          induction k using Fin.cases with
          | zero => rfl
          | succ k' =>
            have hmem := hdisj k'
            change (x, y) = walkSitesFrom (autoNextState q e) (autoNextSign q e s) m rest
              (stepCoord (autoStepDir q e s) x y) k' at hjk
            exact absurd (hjk ▸ Finset.mem_insert_self (x, y) V) hmem
        | succ j' =>
          induction k using Fin.cases with
          | zero =>
            have hmem := hdisj j'
            change walkSitesFrom (autoNextState q e) (autoNextSign q e s) m rest
              (stepCoord (autoStepDir q e s) x y) j' = (x, y) at hjk
            exact absurd (hjk.symm ▸ Finset.mem_insert_self (x, y) V) hmem
          | succ k' =>
            simp only [walkSitesFrom, Fin.cases_succ] at hjk
            exact congrArg Fin.succ (hinj hjk)
      · intro k
        induction k using Fin.cases with
        | zero => exact h0
        | succ k' =>
          have hmem := hdisj k'
          simp only [walkSitesFrom, Fin.cases_succ]
          exact fun hV ↦ hmem (Finset.mem_insert_of_mem hV)

private lemma signedWalkFun_finCases_succ {d n : ℕ} (v : Fin d × Bool)
    (s : Fin n → Fin d × Bool) (k : Fin (n + 1)) (a : Fin d) :
    Combinatorics.signedWalkFun (Fin.cases v s) k.succ a =
      Combinatorics.signedBasis d v a + Combinatorics.signedWalkFun s k a := by
  induction k using Fin.induction with
  | zero =>
    have h := Combinatorics.signedWalkFun_succ_sub (Fin.cases v s) 0 a
    rw [show (0 : Fin (n + 1)).castSucc = 0 from rfl, Combinatorics.signedWalkFun_zero,
      Pi.zero_apply, sub_zero, Fin.cases_zero] at h
    rw [h, Combinatorics.signedWalkFun_zero, Pi.zero_apply, add_zero]
  | succ i ih =>
    have h := Combinatorics.signedWalkFun_succ_sub (Fin.cases v s) i.succ a
    have hcs : (i.succ : Fin (n + 1)).castSucc = (i.castSucc : Fin (n + 1)).succ := Fin.ext rfl
    rw [hcs, Fin.cases_succ, ih] at h
    have hs := Combinatorics.signedWalkFun_succ_sub s i a
    omega

private lemma signedWalkFun_eq_walkSitesFrom (q : AutoState) (s : Bool) (n : ℕ)
    (p : AutoWalk q n) (x y : ℤ) (k : Fin (n + 1)) :
    (x + Combinatorics.signedWalkFun (autoWalkSteps q s n p) k 0,
     y + Combinatorics.signedWalkFun (autoWalkSteps q s n p) k 1) =
      walkSitesFrom q s n p (x, y) k := by
  induction n generalizing q s x y with
  | zero =>
    cases p
    rw [Fin.eq_zero k, Combinatorics.signedWalkFun_zero]
    simp [walkSitesFrom]
  | succ m ih =>
    cases p with
    | cons e rest =>
      induction k using Fin.cases with
      | zero =>
        rw [Combinatorics.signedWalkFun_zero]
        simp [walkSitesFrom]
      | succ k' =>
        have ih' := ih (autoNextState q e) (autoNextSign q e s) rest
          (stepCoord (autoStepDir q e s) x y).1 (stepCoord (autoStepDir q e s) x y).2 k'
        have hs0 := signedWalkFun_finCases_succ (autoStepDir q e s)
          (autoWalkSteps (autoNextState q e) (autoNextSign q e s) m rest) k' 0
        have hs1 := signedWalkFun_finCases_succ (autoStepDir q e s)
          (autoWalkSteps (autoNextState q e) (autoNextSign q e s) m rest) k' 1
        have hstep1 : x + Combinatorics.signedBasis 2 (autoStepDir q e s) 0 =
            (stepCoord (autoStepDir q e s) x y).1 := by
          rcases autoStepDir q e s with ⟨a, b⟩
          fin_cases a <;> cases b <;>
            simp [stepCoord, Combinatorics.signedBasis_apply]; omega
        have hstep2 : y + Combinatorics.signedBasis 2 (autoStepDir q e s) 1 =
            (stepCoord (autoStepDir q e s) x y).2 := by
          rcases autoStepDir q e s with ⟨a, b⟩
          fin_cases a <;> cases b <;>
            simp [stepCoord, Combinatorics.signedBasis_apply]; omega
        simp only [autoWalkSteps, walkSitesFrom, Fin.cases_succ]
        rw [hs0, hs1, ← add_assoc, ← add_assoc, hstep1, hstep2]
        exact ih'

private lemma autoWalk_signedWalkFun_injective (n : ℕ) (p : AutoWalk .fresh0 n) :
    Function.Injective (Combinatorics.signedWalkFun (autoWalkSteps .fresh0 true n p)) := by
  have hinit : ValidConfig .fresh0 true 0 0 0 0 ∅ := by simp [ValidConfig]
  have hinj := (walkSitesFrom_injective_and_disjoint p hinit).1
  intro j k hjk
  apply hinj
  rw [← signedWalkFun_eq_walkSitesFrom .fresh0 true n p 0 0 j,
    ← signedWalkFun_eq_walkSitesFrom .fresh0 true n p 0 0 k, hjk]

private def autoWalkToSAW (n : ℕ) (p : AutoWalk .fresh0 n) :
    Combinatorics.SelfAvoidingWalk 2 n where
  toFun := Combinatorics.signedWalkFun (autoWalkSteps .fresh0 true n p)
  start_eq := Combinatorics.signedWalkFun_zero _
  step_unit := Combinatorics.signedWalkFun_step_sq_sum _
  injective := autoWalk_signedWalkFun_injective n p

private lemma autoWalkToSAW_injective (n : ℕ) : Function.Injective (autoWalkToSAW n) := by
  intro p₁ p₂ h
  apply autoWalkSteps_injective .fresh0 true n
  funext i
  apply Combinatorics.signedBasis_injective 2
  funext a
  rw [← Combinatorics.signedWalkFun_succ_sub (autoWalkSteps .fresh0 true n p₁) i a,
    ← Combinatorics.signedWalkFun_succ_sub (autoWalkSteps .fresh0 true n p₂) i a]
  exact congrArg₂ (· - ·)
    (congrFun (DFunLike.congr_fun h i.succ) a)
    (congrFun (DFunLike.congr_fun h i.castSucc) a)

/-- Exponential lower bound `15 ^ m ≤ c_{3m}(2)` on the number of `(3 * m)`-step
self-avoiding walks on `ℤ²`, proved via the injective `7`-state finite-state automaton
`autoWalkToSAW (3 * m)` with Perron–Frobenius weights `(6, 6, 5, 4, 4, 3, 1)`. -/
theorem fifteen_pow_le_sawCount_two (m : ℕ) :
    15 ^ m ≤ Combinatorics.sawCount 2 (3 * m) := by
  rw [Combinatorics.sawCount_def]
  exact (fifteen_pow_le_card_autoWalk m).trans
    (Fintype.card_le_of_injective (autoWalkToSAW (3 * m)) (autoWalkToSAW_injective (3 * m)))

/-- Strict comparison `(3 * Real.pi / 4) ^ 3 < 15`. -/
theorem three_pi_div_four_cubed_lt_fifteen : (3 * Real.pi / 4) ^ 3 < 15 := by
  calc (3 * Real.pi / 4) ^ 3
      < (3 * (3.15 : ℝ) / 4) ^ 3 := by gcongr; exact Real.pi_lt_d2
    _ < 15 := by norm_num

/-- Exponential decay `(3 * Real.pi / 4) ^ (3 * m) / c_{3m}(2) → 0` as `m → ∞`. -/
theorem ratio_three_pi_div_four_pow_div_sawCount_tendsto_zero :
    Filter.Tendsto
      (fun m : ℕ ↦ (3 * Real.pi / 4) ^ (3 * m) / (Combinatorics.sawCount 2 (3 * m) : ℝ))
      Filter.atTop (nhds 0) := by
  set r : ℝ := (3 * Real.pi / 4) ^ 3 / 15
  have hr0 : 0 ≤ r := by positivity [Real.pi_pos]
  have hr1 : r < 1 :=
    (div_lt_one (by norm_num : (0 : ℝ) < 15)).mpr three_pi_div_four_cubed_lt_fifteen
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    (fun m ↦ by positivity [Real.pi_pos]) (fun m ↦ ?_)
  calc (3 * Real.pi / 4) ^ (3 * m) / (Combinatorics.sawCount 2 (3 * m) : ℝ)
      ≤ (3 * Real.pi / 4) ^ (3 * m) / (15 : ℝ) ^ m := by
          gcongr
          exact_mod_cast fifteen_pow_le_sawCount_two m
    _ = r ^ m := by
          dsimp [r]
          rw [pow_mul, ← div_pow]

end Papers.arxiv_2504_13093
