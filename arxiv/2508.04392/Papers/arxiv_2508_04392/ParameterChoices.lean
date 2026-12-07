module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lunji Song, Zilan Cheng, Juan Diego
   Toscano, Li-Lian Wang, "Explicit Construction of Approximate Kolmogorov Superpositions with
   C2 Smoothness", arXiv:2508.04392, https://arxiv.org/abs/2508.04392. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2508_04392.AdmissibleWeights

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Explicit Parameter Choices and Small-Step Asymptotics

Formalization of the explicit optimal parameter choices `nuStar`, `tailSumStar`, and `lambdaStar`,
their admissibility and closed-form formula (Theorem 3.1), and their non-asymptotic bounds and
small-`h` asymptotics (Corollary 3.1) from Section 3.2 of *Explicit Construction of Approximate
Kolmogorov Superpositions with C2 Smoothness* (`arXiv:2508.04392v2`).

## Main declarations

* `nuStar`, `tailSumStar`, `lambdaStar`: optimal gap-jump parameter `ν*`, tail-sum sequence `S*`,
  and weight vector `λ*`.
* `lambdaStar_mem_admissibleLambdaSet`, `lambdaStar_closed_form`: admissibility `λ* ∈ 𝔸_h(ν*)`
  and closed-form expression (Theorem 3.1).
* `h_sub_nuStar_eq`, `pow_div_one_add_lt_h_sub_nuStar`, `h_sub_nuStar_lt_pow_div_one_add`: exact
  polynomial relation and two-sided rational bounds on `h - ν*`.
* `nuStar_isBigO`, `lambdaStar_isBigO_init`, `lambdaStar_isBigO_last`: `Asymptotics.IsBigO`
  expansions as `h → 0+` (Corollary 3.1).

## Source correspondence

* Eq. (3.30), Eq. (3.31): `nuStar`, `nuStar_pos`, `nuStar_lt_h`, `nuStar_quad_eq`,
  `nuStar_ratio_eq`.
* Theorem 3.1 (`Hypercube-Sep`, Eqs. (3.32)–(3.34)): `tailSumStar`,
  `lambdaStar`, `lambdaStar_mem_admissibleLambdaSet`, `lambdaStar_closed_form`.
* Corollary 3.1 (`lamda-small`, Eqs. (3.36)–(3.37)): `nuStar_isBigO`,
  `lambdaStar_isBigO_init`, `lambdaStar_isBigO_last`.

## Formalization Notes

None for the algebraic and asymptotic claims of Theorem 3.1 and Corollary 3.1.
-/

public section

namespace Papers.arxiv_2508_04392

open Asymptotics Filter Finset Set

/-! ### Optimal parameter selection and closed-form formula -/

/-- Optimal gap-jump parameter `ν*` chosen as the positive root balancing `qLower` and `qUpper`. -/
@[nolint defsWithUnderscore]
noncomputable def nuStar (d : ℕ) (h : ℝ) : ℝ :=
  -(1 - h) / 2 +
    ((1 - h) / 2) * Real.sqrt (1 + 4 * h / (1 - h) ^ 2 * (1 - (h / (h + 1)) ^ (d - 1)))

/-- Definitional equality for `nuStar`. -/
theorem nuStar_def :
    nuStar = fun d h ↦
      -(1 - h) / 2 +
        ((1 - h) / 2) *
          Real.sqrt (1 + 4 * h / (1 - h) ^ 2 * (1 - (h / (h + 1)) ^ (d - 1))) := by rfl

/-- Evaluation of `nuStar`. -/
@[simp]
theorem nuStar_apply (d : ℕ) (h : ℝ) :
    nuStar d h =
      -(1 - h) / 2 +
        ((1 - h) / 2) *
          Real.sqrt (1 + 4 * h / (1 - h) ^ 2 * (1 - (h / (h + 1)) ^ (d - 1))) := by rfl

private theorem nuStar_disc_gt_one {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    1 < 1 + 4 * h / (1 - h) ^ 2 * (1 - (h / (h + 1)) ^ (d - 1)) := by
  have hq0 : 0 < h / (h + 1) := div_pos hh0 (by linarith)
  have hq1 : h / (h + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hpow : (h / (h + 1)) ^ (d - 1) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hterm : 0 < 4 * h / (1 - h) ^ 2 * (1 - (h / (h + 1)) ^ (d - 1)) :=
    mul_pos (by positivity) (by linarith)
  linarith

/-- Positivity of `nuStar` for `2 ≤ d` and `0 < h < 1`. -/
theorem nuStar_pos {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    0 < nuStar d h := by
  have hD := nuStar_disc_gt_one hd hh0 hh1
  have hsqrt : 1 < Real.sqrt (1 + 4 * h / (1 - h) ^ 2 * (1 - (h / (h + 1)) ^ (d - 1))) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 4 * h / (1 - h) ^ 2 * (1 - (h / (h + 1)) ^ (d - 1))) :=
        Real.sqrt_lt_sqrt zero_le_one hD
  have hcoeff : 0 < (1 - h) / 2 := by linarith
  rw [nuStar_apply]
  nlinarith

/-- Quadratic equation satisfied by `nuStar`. -/
theorem nuStar_quad_eq {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    (nuStar d h) ^ 2 + (1 - h) * nuStar d h - h + h * (h / (h + 1)) ^ (d - 1) = 0 := by
  have hD : 0 ≤ 1 + 4 * h / (1 - h) ^ 2 * (1 - (h / (h + 1)) ^ (d - 1)) :=
    (zero_lt_one.trans (nuStar_disc_gt_one hd hh0 hh1)).le
  have hsq :
      (Real.sqrt (1 + 4 * h / (1 - h) ^ 2 * (1 - (h / (h + 1)) ^ (d - 1)))) ^ 2 =
        1 + 4 * h / (1 - h) ^ 2 * (1 - (h / (h + 1)) ^ (d - 1)) := Real.sq_sqrt hD
  have h1mh : 1 - h ≠ 0 := by linarith
  rw [nuStar_apply]
  calc
    (-(1 - h) / 2 +
          (1 - h) / 2 * Real.sqrt (1 + 4 * h / (1 - h) ^ 2 * (1 - (h / (h + 1)) ^ (d - 1)))) ^ 2 +
        (1 - h) *
          (-(1 - h) / 2 +
            (1 - h) / 2 * Real.sqrt (1 + 4 * h / (1 - h) ^ 2 * (1 - (h / (h + 1)) ^ (d - 1)))) -
        h + h * (h / (h + 1)) ^ (d - 1)
      = ((1 - h) / 2) ^ 2 *
          (Real.sqrt (1 + 4 * h / (1 - h) ^ 2 * (1 - (h / (h + 1)) ^ (d - 1)))) ^ 2 -
          ((1 - h) / 2) ^ 2 - h + h * (h / (h + 1)) ^ (d - 1) := by ring
    _ = ((1 - h) / 2) ^ 2 * (1 + 4 * h / (1 - h) ^ 2 * (1 - (h / (h + 1)) ^ (d - 1))) -
          ((1 - h) / 2) ^ 2 - h + h * (h / (h + 1)) ^ (d - 1) := by rw [hsq]
    _ = 0 := by field_simp; ring

/-- Upper bound `nuStar d h < h` for `2 ≤ d` and `0 < h < 1`. -/
theorem nuStar_lt_h {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    nuStar d h < h := by
  by_contra hle
  push Not at hle
  have hquad := nuStar_quad_eq hd hh0 hh1
  have hpos_pow : 0 < h * (h / (h + 1)) ^ (d - 1) := by positivity
  have h1mh : 0 < 1 - h := by linarith
  nlinarith

/-- Ratio equation defining `nuStar`. -/
theorem nuStar_ratio_eq {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    (1 - (h / (h + 1)) ^ (d - 1)) / (nuStar d h + 1 - h) = nuStar d h / h := by
  have hζ : nuStar d h + 1 - h ≠ 0 := by
    have := nuStar_pos hd hh0 hh1
    linarith
  rw [div_eq_div_iff hζ hh0.ne']
  linarith [nuStar_quad_eq hd hh0 hh1]

/-- Lower bound at `p = 1` satisfies `qLower d h (nuStar d h) 1 < 1`. -/
theorem qLower_one_lt_one {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    qLower d h (nuStar d h) 1 < 1 := by
  have hν0 := nuStar_pos hd hh0 hh1
  have hνh := nuStar_lt_h hd hh0 hh1
  have hν1 : 0 < nuStar d h + 1 := by linarith
  have hζ : 0 < nuStar d h + 1 - h := by linarith
  have hq0 : 0 < h / (h + 1) := div_pos hh0 (by linarith)
  have hq_lt : h / (h + 1) < h / (nuStar d h + 1) := by
    rw [div_lt_div_iff₀ (by linarith) hν1]
    nlinarith
  have hpow_lt : (h / (h + 1)) ^ (d - 1) < (h / (nuStar d h + 1)) ^ (d - 1) :=
    pow_lt_pow_left₀ hq_lt hq0.le (by omega)
  have hQ2_lt : qLower d h (nuStar d h) 2 < nuStar d h / h := by
    rw [qLower_apply, show d - 2 + 1 = d - 1 by omega, ← nuStar_ratio_eq hd hh0 hh1]
    exact div_lt_div_of_pos_right (by linarith) hζ
  rw [qLower_rec (by omega) hν1.ne' hζ.ne']
  have hpos : 0 < h / (nuStar d h + 1) := div_pos hh0 hν1
  have hmul : (h / (nuStar d h + 1)) * qLower d h (nuStar d h) 2 + 1 / (nuStar d h + 1) <
      (h / (nuStar d h + 1)) * (nuStar d h / h) + 1 / (nuStar d h + 1) := by nlinarith
  have hrhs : (h / (nuStar d h + 1)) * (nuStar d h / h) + 1 / (nuStar d h + 1) = 1 := by field_simp
  linarith

/-- Optimal 1-indexed tail-sum sequence (`S*_1 = 1`, `S*_0 = 0` unused). -/
@[nolint defsWithUnderscore]
noncomputable def tailSumStar (d : ℕ) (h : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | p + 2 =>
    let ν := nuStar d h
    (qLower d h ν (p + 2) + ((ν + 1) / h) * tailSumStar d h (p + 1) - 1 / h) / 2

/-- Definitional equality for `tailSumStar`. -/
theorem tailSumStar_def :
    tailSumStar = fun d h p ↦
      match p with
      | 0 => 0
      | 1 => 1
      | k + 2 =>
        let ν := nuStar d h
        (qLower d h ν (k + 2) + ((ν + 1) / h) * tailSumStar d h (k + 1) - 1 / h) / 2 := by
  funext d h p
  rcases p with _ | _ | _ <;> rfl

/-- Evaluation of `tailSumStar` at `0` (unused dummy index). -/
@[simp]
theorem tailSumStar_zero (d : ℕ) (h : ℝ) : tailSumStar d h 0 = 0 := by rfl

/-- Evaluation of `tailSumStar` at `1`. -/
@[simp]
theorem tailSumStar_one (d : ℕ) (h : ℝ) : tailSumStar d h 1 = 1 := by rfl

/-- Recurrence step of `tailSumStar` for `1 ≤ p`. -/
theorem tailSumStar_succ (d : ℕ) (h : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    tailSumStar d h (p + 1) =
      (qLower d h (nuStar d h) (p + 1) +
        ((nuStar d h + 1) / h) * tailSumStar d h p - 1 / h) / 2 := by
  rcases Nat.exists_eq_add_of_le' hp with ⟨k, rfl⟩
  rfl

/-- Optimal weight vector `λ*` defined by successive differences of `tailSumStar`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaStar (d : ℕ) (h : ℝ) (p : Fin d) : ℝ :=
  if (p : ℕ) + 1 < d then tailSumStar d h (p.1 + 1) - tailSumStar d h (p.1 + 2)
  else tailSumStar d h d

/-- Definitional equality for `lambdaStar`. -/
theorem lambdaStar_def :
    lambdaStar = fun d h (p : Fin d) ↦
      if (p : ℕ) + 1 < d then tailSumStar d h (p.1 + 1) - tailSumStar d h (p.1 + 2)
      else tailSumStar d h d := by rfl

/-- Evaluation of `lambdaStar` at coordinate `p`. -/
@[simp]
theorem lambdaStar_apply (d : ℕ) (h : ℝ) (p : Fin d) :
    lambdaStar d h p =
      if (p : ℕ) + 1 < d then tailSumStar d h (p.1 + 1) - tailSumStar d h (p.1 + 2)
      else tailSumStar d h d := by rfl

/-- Excess `S*_p - Q*_p` grows geometrically as `((ν* + 1) / (2h))^(p - 1) (1 - Q*_1)`. -/
theorem tailSumStar_sub_qLower {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    {p : ℕ} (hp1 : 1 ≤ p) (hpd : p ≤ d) :
    tailSumStar d h p - qLower d h (nuStar d h) p =
      ((nuStar d h + 1) / (2 * h)) ^ (p - 1) * (1 - qLower d h (nuStar d h) 1) := by
  have hν0 := nuStar_pos hd hh0 hh1
  have hν1 : nuStar d h + 1 ≠ 0 := by linarith
  have hζ : nuStar d h + 1 - h ≠ 0 := by linarith
  induction p with
  | zero => omega
  | succ p ih =>
    rcases eq_or_lt_of_le hp1 with h1 | h1
    · have hp0 : p = 0 := by omega
      subst hp0
      simp
    · have hih := ih (by omega) (by omega)
      have hrec_q : qLower d h (nuStar d h) (p + 1) =
          ((nuStar d h + 1) / h) * qLower d h (nuStar d h) p - 1 / h := by
        have hq := qLower_rec (d := d) (p := p) (h := h) (ν := nuStar d h) (by omega) hν1 hζ
        field_simp at hq ⊢
        linarith
      rw [tailSumStar_succ d h (by omega),
        show (qLower d h (nuStar d h) (p + 1) +
            ((nuStar d h + 1) / h) * tailSumStar d h p - 1 / h) / 2 -
          qLower d h (nuStar d h) (p + 1) =
          ((nuStar d h + 1) / (2 * h)) * (tailSumStar d h p - qLower d h (nuStar d h) p) by
            rw [hrec_q]; ring,
        hih, show p + 1 - 1 = (p - 1) + 1 by omega, pow_succ']
      ring

private theorem tailSum_lambdaStar {d : ℕ} (hd : 0 < d) (h : ℝ) (p : Fin d) :
    tailSum d (lambdaStar d h) p = tailSumStar d h (p.1 + 1) := by
  have hind : ∀ k : ℕ, ∀ q : Fin d, d - 1 - q.1 = k →
      tailSum d (lambdaStar d h) q = tailSumStar d h (q.1 + 1) := by
    intro k
    induction k with
    | zero =>
      intro q hq
      have hlt := q.isLt
      have hqeq : q = ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      rw [hqeq, tailSum_last hd, lambdaStar_apply, ite_eq_right_iff.mpr (by dsimp; omega)]
      exact congrArg (tailSumStar d h) (by dsimp; omega)
    | succ k ih =>
      intro q hq
      have hqlt : q.1 + 1 < d := by omega
      have hnext := ih ⟨q.1 + 1, hqlt⟩ (by dsimp; omega)
      have hsub := tailSum_sub_succ (lambdaStar d h) hqlt
      rw [lambdaStar_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd hqlt hn)] at hsub
      have h1 : tailSum d (lambdaStar d h) q =
          tailSumStar d h (q.1 + 1) - tailSumStar d h (q.1 + 2) +
            tailSum d (lambdaStar d h) ⟨q.1 + 1, hqlt⟩ := by linarith
      rw [h1, hnext]
      simp [add_assoc]
  exact hind (d - 1 - p.1) p rfl

/-- The optimal weights `lambdaStar d h` sum to `1`. -/
theorem sum_lambdaStar_eq_one {d : ℕ} (hd : 2 ≤ d) (h : ℝ) :
    ∑ p : Fin d, lambdaStar d h p = 1 := by
  rw [← tailSum_zero (by omega), tailSum_lambdaStar (by omega)]
  simp

/-- Admissibility of `lambdaStar d h` under `nuStar d h`. -/
theorem lambdaStar_mem_admissibleLambdaSet {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < 1) :
    lambdaStar d h ∈ admissibleLambdaSet d h (nuStar d h) := by
  have hν0 := nuStar_pos hd hh0 hh1
  have hνh := nuStar_lt_h hd hh0 hh1
  have hν1 : 0 < nuStar d h + 1 := by linarith
  have hζ : nuStar d h + 1 - h ≠ 0 := by linarith
  rw [admissibleLambdaSet_iff_tailSum hd hν0 hνh]
  have hq1 := qLower_one_lt_one hd hh0 hh1
  have hgt : ∀ p : ℕ, 1 ≤ p → p ≤ d →
      qLower d h (nuStar d h) p < tailSumStar d h p := by
    intro p hp1 hpd
    have hdiff := tailSumStar_sub_qLower hd hh0 hh1 hp1 hpd
    have hpow : 0 < ((nuStar d h + 1) / (2 * h)) ^ (p - 1) := by positivity
    nlinarith
  refine ⟨by rw [tailSum_lambdaStar (by omega)]; simp, fun p hp ↦ ?_, ?_⟩
  · rw [tailSum_lambdaStar (by omega), tailSum_lambdaStar (by omega)]
    dsimp only
    have hS_gt := hgt (p.1 + 1) (by omega) (by omega)
    have hq_rec : qLower d h (nuStar d h) (p.1 + 2) =
        ((nuStar d h + 1) / h) * qLower d h (nuStar d h) (p.1 + 1) - 1 / h := by
      have hq := qLower_rec (d := d) (p := p.1 + 1) (h := h) (ν := nuStar d h)
        (by omega) hν1.ne' hζ
      field_simp at hq ⊢
      linarith
    have hpos_coeff : 0 < (nuStar d h + 1) / h := div_pos hν1 hh0
    have hmul := mul_lt_mul_of_pos_left hS_gt hpos_coeff
    have hlt_step : tailSumStar d h (p.1 + 2) <
        ((nuStar d h + 1) / h) * tailSumStar d h (p.1 + 1) - 1 / h := by
      rw [tailSumStar_succ d h (by omega)]
      linarith
    rw [div_mul_eq_mul_div, ← add_div, div_lt_iff₀ hν1]
    rw [div_mul_eq_mul_div, ← sub_div, lt_div_iff₀ hh0] at hlt_step
    linarith
  · rw [tailSum_lambdaStar (by omega)]
    have hS_last := hgt d (by omega) le_rfl
    have hq_last := qLower_last (d := d) (h := h) (ν := nuStar d h) hν1.ne' hζ
    rw [show d - 1 + 1 = d by omega]
    linarith

/-- Positivity of every component of `lambdaStar d h`. -/
theorem lambdaStar_pos {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (p : Fin d) :
    0 < lambdaStar d h p :=
  ((isSepCondition_iff d h (nuStar d h) (lambdaStar d h)).mp
    ((mem_admissibleLambdaSet_iff d h (nuStar d h) (lambdaStar d h)).mp
      (lambdaStar_mem_admissibleLambdaSet hd hh0 hh1)).1).1 p

private theorem one_sub_qLower_one {d : ℕ} (hd : 1 ≤ d) {h ν : ℝ} (hζ : ν + 1 - h ≠ 0) :
    1 - qLower d h ν 1 = (ν - h + (h / (ν + 1)) ^ d) / (ν + 1 - h) := by
  rw [qLower_apply, show d - 1 + 1 = d by omega]
  field_simp
  ring

private theorem qLower_sub_succ {d : ℕ} {h ν : ℝ} (hν1 : ν + 1 ≠ 0) (hζ : ν + 1 - h ≠ 0)
    {p : ℕ} (hp : p + 1 < d) :
    qLower d h ν (p + 1) - qLower d h ν (p + 2) = h ^ (d - 1 - p) / (ν + 1) ^ (d - p) := by
  rw [qLower_apply, qLower_apply, show d - (p + 1) + 1 = (d - 1 - p) + 1 by omega,
    show d - (p + 2) + 1 = d - 1 - p by omega, show d - p = (d - 1 - p) + 1 by omega,
    pow_succ, pow_succ, div_pow]
  field_simp
  ring

/-- Closed-form expression for the optimal weights `lambdaStar d h`. -/
theorem lambdaStar_closed_form {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (p : Fin d) :
    lambdaStar d h p =
      h ^ (d - 1 - p.1) / (nuStar d h + 1) ^ (d - p.1) +
        (if (p : ℕ) + 1 < d then (2 * h - nuStar d h - 1) / (2 * h) else 1) *
          ((nuStar d h - h + (h / (nuStar d h + 1)) ^ d) / (nuStar d h + 1 - h)) *
          ((nuStar d h + 1) / (2 * h)) ^ p.1 := by
  have hν0 := nuStar_pos hd hh0 hh1
  have hν1 : nuStar d h + 1 ≠ 0 := by linarith
  have hζ : nuStar d h + 1 - h ≠ 0 := by linarith
  have h1q := one_sub_qLower_one (by omega : 1 ≤ d) hζ
  have hplt_d := p.isLt
  rw [lambdaStar_apply]
  split_ifs with hp
  · have hsub := qLower_sub_succ hν1 hζ hp
    have hd1 := tailSumStar_sub_qLower hd hh0 hh1 (p := p.1 + 1) (by omega) (by omega)
    have hd2 := tailSumStar_sub_qLower hd hh0 hh1 (p := p.1 + 2) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hd1
    rw [show p.1 + 2 - 1 = p.1 + 1 by omega] at hd2
    have heq : tailSumStar d h (p.1 + 1) - tailSumStar d h (p.1 + 2) =
        (qLower d h (nuStar d h) (p.1 + 1) - qLower d h (nuStar d h) (p.1 + 2)) +
          ((tailSumStar d h (p.1 + 1) - qLower d h (nuStar d h) (p.1 + 1)) -
            (tailSumStar d h (p.1 + 2) - qLower d h (nuStar d h) (p.1 + 2))) := by ring
    rw [heq, hsub, hd1, hd2, h1q, pow_succ]
    field_simp
    ring
  · have hd_last := tailSumStar_sub_qLower hd hh0 hh1 (p := d) (by omega) le_rfl
    have hq_last := qLower_last (d := d) (h := h) (ν := nuStar d h) hν1 hζ
    have hpeq : p.1 = d - 1 := by omega
    rw [show d - 1 - p.1 = 0 by omega, show d - p.1 = 1 by omega, hpeq, pow_zero, pow_one,
      ← hq_last, ← h1q]
    linarith

/-! ### Non-asymptotic bounds and small-`h` asymptotics -/

/-- Exact polynomial identity linking `h - nuStar d h` and `h ^ d`. -/
theorem h_sub_nuStar_eq {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    (1 + h) ^ (d - 1) * (h - nuStar d h) * (1 + nuStar d h) = h ^ d := by
  have hq := nuStar_quad_eq hd hh0 hh1
  have h1h : 1 + h ≠ 0 := by linarith
  have hpow : (1 + h) ^ (d - 1) * (h * (h / (h + 1)) ^ (d - 1)) = h ^ d := by
    conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    rw [div_pow, show h + 1 = 1 + h by ring]
    field_simp
  have hid : (1 + h) ^ (d - 1) * (h - nuStar d h) * (1 + nuStar d h) =
      (1 + h) ^ (d - 1) * (h * (h / (h + 1)) ^ (d - 1)) -
        (1 + h) ^ (d - 1) *
          ((nuStar d h) ^ 2 + (1 - h) * nuStar d h - h + h * (h / (h + 1)) ^ (d - 1)) := by
    ring
  rw [hid, hq, mul_zero, sub_zero, hpow]

/-- Lower bound `h ^ d / (1 + h) ^ d < h - nuStar d h` for `2 ≤ d` and `0 < h < 1`. -/
theorem pow_div_one_add_lt_h_sub_nuStar {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    h ^ d / (1 + h) ^ d < h - nuStar d h := by
  have hν0 := nuStar_pos hd hh0 hh1
  have hνh := nuStar_lt_h hd hh0 hh1
  have hid := h_sub_nuStar_eq hd hh0 hh1
  rw [div_lt_iff₀ (by positivity)]
  have hd1 : (1 + h) ^ d = (1 + h) ^ (d - 1) * (1 + h) := by
    rw [← pow_succ, show d - 1 + 1 = d by omega]
  rw [← hid, hd1]
  have hcoeff_pos : 0 < (1 + h) ^ (d - 1) * (h - nuStar d h) :=
    mul_pos (by positivity) (by linarith)
  nlinarith

/-- Upper bound `h - nuStar d h < h ^ d / (1 + h) ^ (d - 1)` for `2 ≤ d` and `0 < h < 1`. -/
theorem h_sub_nuStar_lt_pow_div_one_add {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    h - nuStar d h < h ^ d / (1 + h) ^ (d - 1) := by
  have hν0 := nuStar_pos hd hh0 hh1
  have hνh := nuStar_lt_h hd hh0 hh1
  have hid := h_sub_nuStar_eq hd hh0 hh1
  rw [lt_div_iff₀ (by positivity), ← hid]
  have hcoeff_pos : 0 < (1 + h) ^ (d - 1) * (h - nuStar d h) :=
    mul_pos (by positivity) (by linarith)
  nlinarith

private theorem pow_sub_one_le_of_le_two {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) (n : ℕ) :
    x ^ n - 1 ≤ (n : ℝ) * 2 ^ n * (x - 1) := by
  rw [← geom_sum_mul x n]
  have hsum : ∑ i ∈ Finset.range n, x ^ i ≤ (n : ℝ) * 2 ^ n := by
    calc
      ∑ i ∈ Finset.range n, x ^ i ≤ ∑ _i ∈ Finset.range n, (2 : ℝ) ^ n := by
        apply Finset.sum_le_sum
        intro i hi
        exact (pow_le_pow_left₀ (by linarith) hx2 i).trans
          (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hi).le)
      _ = (n : ℝ) * 2 ^ n := by simp
  nlinarith

private theorem eventually_Ioo_nhdsWithin_zero {r : ℝ} (hr : 0 < r) :
    ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < h ∧ h < r :=
  eventually_mem_nhdsWithin.and
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hr))

/-- Asymptotic expansion `nuStar d h = h - h ^ d + O(h ^ (d + 1))` as `h → 0+`. -/
theorem nuStar_isBigO {d : ℕ} (hd : 2 ≤ d) :
    (fun h ↦ nuStar d h - (h - h ^ d)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ (d + 1)) := by
  rw [isBigO_iff]
  refine ⟨(d : ℝ) * 2 ^ d, (eventually_Ioo_nhdsWithin_zero one_pos).mono fun h ⟨hh0, hh1⟩ ↦ ?_⟩
  have hν0 := nuStar_pos hd hh0 hh1
  have hνh := nuStar_lt_h hd hh0 hh1
  have hid := h_sub_nuStar_eq hd hh0 hh1
  have hden_gt : 1 < (1 + h) ^ (d - 1) * (1 + nuStar d h) := by
    have h1 : (1 : ℝ) ≤ (1 + h) ^ (d - 1) := one_le_pow₀ (by linarith)
    nlinarith
  have hden_lt : (1 + h) ^ (d - 1) * (1 + nuStar d h) < (1 + h) ^ d := by
    have hpow_d : (1 + h) ^ d = (1 + h) ^ (d - 1) * (1 + h) := by
      rw [← pow_succ, show d - 1 + 1 = d by omega]
    rw [hpow_d]
    have hpow_pos : 0 < (1 + h) ^ (d - 1) := by positivity
    nlinarith
  have heq : nuStar d h - (h - h ^ d) =
      h ^ d * (((1 + h) ^ (d - 1) * (1 + nuStar d h) - 1) /
        ((1 + h) ^ (d - 1) * (1 + nuStar d h))) := by
    have hden_ne : (1 + h) ^ (d - 1) * (1 + nuStar d h) ≠ 0 := by linarith
    have heps : h - nuStar d h = h ^ d / ((1 + h) ^ (d - 1) * (1 + nuStar d h)) := by
      field_simp
      linarith
    rw [show nuStar d h - (h - h ^ d) = h ^ d - (h - nuStar d h) by ring, heps]
    field_simp
  have hnonneg : 0 ≤ nuStar d h - (h - h ^ d) := by
    rw [heq]
    exact mul_nonneg (by positivity) (div_nonneg (by linarith) (by linarith))
  have hpow_bound : (1 + h) ^ d - 1 ≤ (d : ℝ) * 2 ^ d * h := by
    simpa using pow_sub_one_le_of_le_two (x := 1 + h) (by linarith) (by linarith) d
  have hdiv_bound :
      ((1 + h) ^ (d - 1) * (1 + nuStar d h) - 1) /
        ((1 + h) ^ (d - 1) * (1 + nuStar d h)) ≤ (d : ℝ) * 2 ^ d * h :=
    (div_le_self (by linarith) hden_gt.le).trans (by linarith)
  have hbound : nuStar d h - (h - h ^ d) ≤ (d : ℝ) * 2 ^ d * h ^ (d + 1) := by
    rw [heq, pow_succ]
    have hpow_nn : 0 ≤ h ^ d := by positivity
    nlinarith
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  exact hbound

private theorem abs_nuStar_sub_h_add_pow_le {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < 1) :
    |nuStar d h - h + (h / (nuStar d h + 1)) ^ d| ≤ (d : ℝ) * 2 ^ d * h ^ (d + 1) := by
  have hν0 := nuStar_pos hd hh0 hh1
  have hνh := nuStar_lt_h hd hh0 hh1
  have hid := h_sub_nuStar_eq hd hh0 hh1
  have hden_ne : (1 + h) ^ (d - 1) * (nuStar d h + 1) ≠ 0 := by positivity
  have hν1_ne : nuStar d h + 1 ≠ 0 := by linarith
  have heps : h - nuStar d h = h ^ d / ((1 + h) ^ (d - 1) * (nuStar d h + 1)) := by
    field_simp
    linarith
  have hpow_v : (nuStar d h + 1) ^ d = (nuStar d h + 1) ^ (d - 1) * (nuStar d h + 1) := by
    rw [← pow_succ, show d - 1 + 1 = d by omega]
  have heq : nuStar d h - h + (h / (nuStar d h + 1)) ^ d =
      h ^ d * ((1 + h) ^ (d - 1) - (nuStar d h + 1) ^ (d - 1)) /
        ((nuStar d h + 1) ^ d * (1 + h) ^ (d - 1)) := by
    rw [show nuStar d h - h + (h / (nuStar d h + 1)) ^ d =
        (h / (nuStar d h + 1)) ^ d - (h - nuStar d h) by ring, heps, div_pow, hpow_v]
    field_simp
  have hle_pow : (nuStar d h + 1) ^ (d - 1) ≤ (1 + h) ^ (d - 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) (d - 1)
  have hge_pow : 1 ≤ (nuStar d h + 1) ^ (d - 1) := one_le_pow₀ (by linarith)
  have hden_ge : 1 ≤ (nuStar d h + 1) ^ d * (1 + h) ^ (d - 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  have hpow_bd : (1 + h) ^ (d - 1) - 1 ≤ (d : ℝ) * 2 ^ d * h := by
    have h1 := pow_sub_one_le_of_le_two (x := 1 + h) (by linarith) (by linarith) (d - 1)
    have hmul : ((d - 1 : ℕ) : ℝ) * 2 ^ (d - 1) ≤ (d : ℝ) * 2 ^ d :=
      mul_le_mul (by exact_mod_cast Nat.sub_le d 1)
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1)) (by positivity) (by positivity)
    nlinarith
  have hnonneg : 0 ≤ nuStar d h - h + (h / (nuStar d h + 1)) ^ d := by
    rw [heq]
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  rw [abs_of_nonneg hnonneg, heq]
  have hnum_bd : h ^ d * ((1 + h) ^ (d - 1) - (nuStar d h + 1) ^ (d - 1)) ≤
      (d : ℝ) * 2 ^ d * h ^ (d + 1) := by
    have hpow_nn : 0 ≤ h ^ d := by positivity
    rw [pow_succ]
    nlinarith
  exact (div_le_self (mul_nonneg (by positivity) (by linarith)) hden_ge).trans hnum_bd

/-- Asymptotic expansion `lambdaStar d h p = h ^ (d - 1 - p) + O(h ^ (d - p))` for `p + 1 < d`. -/
theorem lambdaStar_isBigO_init {d : ℕ} (hd : 2 ≤ d) (p : Fin d) (hp : p.1 + 1 < d) :
    (fun h ↦ lambdaStar d h p - h ^ (d - 1 - p.1)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun h ↦ h ^ (d - p.1)) := by
  rw [isBigO_iff]
  refine ⟨2 * ((d : ℝ) * 2 ^ d),
    (eventually_Ioo_nhdsWithin_zero (by norm_num : (0 : ℝ) < 1 / 2)).mono fun h ⟨hh0, hhhalf⟩ ↦ ?_⟩
  have hh1 : h < 1 := by linarith
  have hν0 := nuStar_pos hd hh0 hh1
  have hνh := nuStar_lt_h hd hh0 hh1
  have hcf := lambdaStar_closed_form hd hh0 hh1 p
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hp hn)] at hcf
  rw [hcf]
  set ν := nuStar d h
  have hterm1 : |h ^ (d - 1 - p.1) / (ν + 1) ^ (d - p.1) - h ^ (d - 1 - p.1)| ≤
      (d : ℝ) * 2 ^ d * h ^ (d - p.1) := by
    have hν_ge : 1 ≤ (ν + 1) ^ (d - p.1) := one_le_pow₀ (by linarith)
    have h1 := pow_sub_one_le_of_le_two (x := ν + 1) (by linarith) (by linarith) (d - p.1)
    have hmul : ((d - p.1 : ℕ) : ℝ) * 2 ^ (d - p.1) ≤ (d : ℝ) * 2 ^ d :=
      mul_le_mul (by exact_mod_cast Nat.sub_le d p.1)
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le d p.1)) (by positivity) (by positivity)
    have hpow_bd : (ν + 1) ^ (d - p.1) - 1 ≤ (d : ℝ) * 2 ^ d * h := by
      calc (ν + 1) ^ (d - p.1) - 1
          ≤ ((d - p.1 : ℕ) : ℝ) * 2 ^ (d - p.1) * ν := by simpa using h1
        _ ≤ ((d : ℝ) * 2 ^ d) * h :=
          mul_le_mul hmul hνh.le hν0.le (by positivity)
        _ = (d : ℝ) * 2 ^ d * h := by ring
    have heq : h ^ (d - 1 - p.1) / (ν + 1) ^ (d - p.1) - h ^ (d - 1 - p.1) =
        -(h ^ (d - 1 - p.1) * ((ν + 1) ^ (d - p.1) - 1) / (ν + 1) ^ (d - p.1)) := by
      field_simp
      ring
    have hnum_nn : 0 ≤ h ^ (d - 1 - p.1) * ((ν + 1) ^ (d - p.1) - 1) :=
      mul_nonneg (by positivity) (by linarith)
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg hnum_nn (by positivity))]
    exact (div_le_self hnum_nn hν_ge).trans
      ((mul_le_mul_of_nonneg_left hpow_bd (by positivity)).trans
        (le_of_eq (by rw [show d - p.1 = (d - 1 - p.1) + 1 by omega, pow_succ]; ring)))
  have hterm2 :
      |(2 * h - ν - 1) / (2 * h) * ((ν - h + (h / (ν + 1)) ^ d) / (ν + 1 - h)) *
          ((ν + 1) / (2 * h)) ^ p.1| ≤ (d : ℝ) * 2 ^ d * h ^ (d - p.1) := by
    have hmid_le : |(ν - h + (h / (ν + 1)) ^ d) / (ν + 1 - h)| ≤
        2 * ((d : ℝ) * 2 ^ d * h ^ (d + 1)) := by
      have hζ : 1 / 2 < ν + 1 - h := by linarith
      rw [abs_div, abs_of_pos (a := ν + 1 - h) (by linarith)]
      have h1 := div_le_div₀ (by positivity) (abs_nuStar_sub_h_add_pow_le hd hh0 hh1)
        (by norm_num) hζ.le
      linarith
    have hchi_le : |(2 * h - ν - 1) / (2 * h)| ≤ 1 / (2 * h) := by
      rw [abs_div, abs_of_pos (a := 2 * h) (by positivity)]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)
    have hpow_le : |((ν + 1) / (2 * h)) ^ p.1| ≤ 1 / h ^ p.1 := by
      rw [abs_of_nonneg (by positivity),
        show ((ν + 1) / (2 * h)) ^ p.1 = ((ν + 1) / 2) ^ p.1 / h ^ p.1 by
          rw [← div_pow]; congr 1; ring]
      exact div_le_div_of_nonneg_right (pow_le_one₀ (by linarith) (by linarith)) (by positivity)
    have hprod := mul_le_mul (mul_le_mul hchi_le hmid_le (abs_nonneg _) (by positivity))
      hpow_le (abs_nonneg _) (by positivity)
    have hcancel : (1 / (2 * h)) * (2 * ((d : ℝ) * 2 ^ d * h ^ (d + 1))) * (1 / h ^ p.1) =
        (d : ℝ) * 2 ^ d * h ^ (d - p.1) := by
      rw [show d + 1 = (d - p.1) + (p.1 + 1) by omega, pow_add, pow_succ']
      field_simp
    rw [abs_mul, abs_mul]
    exact hprod.trans hcancel.le
  have htri := abs_add_le
    (h ^ (d - 1 - p.1) / (ν + 1) ^ (d - p.1) - h ^ (d - 1 - p.1))
    ((2 * h - ν - 1) / (2 * h) * ((ν - h + (h / (ν + 1)) ^ d) / (ν + 1 - h)) *
      ((ν + 1) / (2 * h)) ^ p.1)
  have hrearr :
      h ^ (d - 1 - p.1) / (ν + 1) ^ (d - p.1) +
        (2 * h - ν - 1) / (2 * h) * ((ν - h + (h / (ν + 1)) ^ d) / (ν + 1 - h)) *
          ((ν + 1) / (2 * h)) ^ p.1 - h ^ (d - 1 - p.1) =
        (h ^ (d - 1 - p.1) / (ν + 1) ^ (d - p.1) - h ^ (d - 1 - p.1)) +
          (2 * h - ν - 1) / (2 * h) * ((ν - h + (h / (ν + 1)) ^ d) / (ν + 1 - h)) *
            ((ν + 1) / (2 * h)) ^ p.1 := by ring
  rw [Real.norm_eq_abs, hrearr, Real.norm_of_nonneg (by positivity)]
  linarith

/-- Asymptotic expansion `lambdaStar d h ⟨d - 1, _⟩ = (1 - h) + O(h ^ 2)` as `h → 0+`. -/
theorem lambdaStar_isBigO_last {d : ℕ} (hd : 2 ≤ d) :
    (fun h ↦ lambdaStar d h ⟨d - 1, by omega⟩ - (1 - h)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun h ↦ h ^ 2) := by
  rw [isBigO_iff]
  refine ⟨2 + 2 * ((d : ℝ) * 2 ^ d),
    (eventually_Ioo_nhdsWithin_zero (by norm_num : (0 : ℝ) < 1 / 2)).mono fun h ⟨hh0, hhhalf⟩ ↦ ?_⟩
  have hh1 : h < 1 := by linarith
  have hν0 := nuStar_pos hd hh0 hh1
  have hνh := nuStar_lt_h hd hh0 hh1
  have hcf := lambdaStar_closed_form hd hh0 hh1 ⟨d - 1, by omega⟩
  have hnot : ¬ (d - 1 + 1 < d) := by omega
  simp only [hnot, ↓reduceIte, Nat.sub_self, pow_zero, one_mul] at hcf
  rw [show d - (d - 1) = 1 by omega, pow_one, one_div] at hcf
  rw [hcf]
  set ν := nuStar d h
  have hterm1 : |(ν + 1)⁻¹ - (1 - h)| ≤ 2 * h ^ 2 := by
    have heq : (ν + 1)⁻¹ - (1 - h) = ((h - ν) + h * ν) / (ν + 1) := by
      have hν1_ne : ν + 1 ≠ 0 := by linarith
      field_simp
      ring
    have heps_lt : h - ν < h ^ 2 := by
      have hbd := h_sub_nuStar_lt_pow_div_one_add hd hh0 hh1
      have hpow_d : h ^ d ≤ h ^ 2 := pow_le_pow_of_le_one hh0.le hh1.le hd
      have hdiv : h ^ d / (1 + h) ^ (d - 1) ≤ h ^ d :=
        div_le_self (by positivity) (one_le_pow₀ (by linarith))
      linarith
    have hprod_lt : h * ν < h ^ 2 := by nlinarith
    rw [heq, abs_of_nonneg (div_nonneg (by positivity) (by linarith))]
    have h1 : ((h - ν) + h * ν) / (ν + 1) ≤ (h - ν) + h * ν :=
      div_le_self (by positivity) (by linarith)
    linarith
  have hterm2 : |((ν - h + (h / (ν + 1)) ^ d) / (ν + 1 - h)) *
      ((ν + 1) / (2 * h)) ^ (d - 1)| ≤ 2 * ((d : ℝ) * 2 ^ d) * h ^ 2 := by
    have hmid_le : |(ν - h + (h / (ν + 1)) ^ d) / (ν + 1 - h)| ≤
        2 * ((d : ℝ) * 2 ^ d * h ^ (d + 1)) := by
      have hζ : 1 / 2 < ν + 1 - h := by linarith
      rw [abs_div, abs_of_pos (a := ν + 1 - h) (by linarith)]
      have h1 := div_le_div₀ (by positivity) (abs_nuStar_sub_h_add_pow_le hd hh0 hh1)
        (by norm_num) hζ.le
      linarith
    have hpow_le : |((ν + 1) / (2 * h)) ^ (d - 1)| ≤ 1 / h ^ (d - 1) := by
      rw [abs_of_nonneg (by positivity),
        show ((ν + 1) / (2 * h)) ^ (d - 1) = ((ν + 1) / 2) ^ (d - 1) / h ^ (d - 1) by
          rw [← div_pow]; congr 1; ring]
      exact div_le_div_of_nonneg_right (pow_le_one₀ (by linarith) (by linarith)) (by positivity)
    have hprod := mul_le_mul hmid_le hpow_le (abs_nonneg _) (by positivity)
    have hcancel : (2 * ((d : ℝ) * 2 ^ d * h ^ (d + 1))) * (1 / h ^ (d - 1)) =
        2 * ((d : ℝ) * 2 ^ d) * h ^ 2 := by
      rw [show d + 1 = 2 + (d - 1) by omega, pow_add]
      field_simp
    rw [abs_mul]
    exact hprod.trans hcancel.le
  have htri := abs_add_le
    ((ν + 1)⁻¹ - (1 - h))
    (((ν - h + (h / (ν + 1)) ^ d) / (ν + 1 - h)) * ((ν + 1) / (2 * h)) ^ (d - 1))
  have hrearr :
      (ν + 1)⁻¹ + (ν - h + (h / (ν + 1)) ^ d) / (ν + 1 - h) * ((ν + 1) / (2 * h)) ^ (d - 1) -
          (1 - h) =
        ((ν + 1)⁻¹ - (1 - h)) +
          ((ν - h + (h / (ν + 1)) ^ d) / (ν + 1 - h)) * ((ν + 1) / (2 * h)) ^ (d - 1) := by ring
  rw [Real.norm_eq_abs, hrearr, Real.norm_of_nonneg (by positivity)]
  linarith

end Papers.arxiv_2508_04392

end
