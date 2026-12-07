module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hanyang Peng, Shuang Qin, Yue Yu, Fangqing Jiang, Hui Wang, and Zhouchen Lin, "Simple Convergence
Proof of Adam From a Sign-like Descent Perspective", arXiv:2507.05966 (v1),
https://arxiv.org/abs/2507.05966. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Deterministic Analytic and Algebraic Lemmas for Sign-Descent Adam (`arXiv:2507.05966v1`)

Deterministic supporting inequalities for the sign-like descent convergence analysis of Adam in
Hanyang Peng, Shuang Qin, Yue Yu, Fangqing Jiang, Hui Wang, and Zhouchen Lin, *Simple Convergence
Proof of Adam From a Sign-like Descent Perspective* (`arXiv:2507.05966v1`):

- **Gradient-norm average-square vs. squared-average ratio**
  (`Papers.arxiv_2507_05966.gradNorm_sq_avg_div_avg_sq_le`,
  `Papers.arxiv_2507_05966.gradNorm_sq_avg_div_avg_sq_const_le`): integral comparison bounds
  showing that polynomial gradient decay `‖∇F(x_t)‖ ≈ (t + 1) ^ (-α)` (`0 ≤ α < 1 / 2`, `T ≥ 8`)
  yields a dimension-free and horizon-free ratio bound
  `(c₂ / c₁) ^ 2 * (2 * (1 - α) ^ 2 / (1 - 2 * α))`.
- **Local descent under generalized `(L₀, L₁, q)`-smoothness**
  (`Papers.arxiv_2507_05966.descent_ineq_of_grad_lip_at`): fundamental-theorem segment
  integration yielding the quadratic upper bound at any point `x` where `∇F` is locally Lipschitz
  with modulus `L₀ + L₁ * ‖∇F(x)‖ ^ q`.
- **Uniform bound on Adam's sign-descent step magnitude**
  (`Papers.arxiv_2507_05966.ema_abs_div_sqrt_add_eps_le`,
  `Papers.arxiv_2507_05966.one_le_adamRatioFormula`,
  `Papers.arxiv_2507_05966.adamRatioFormula_eq_one_iff`,
  `Papers.arxiv_2507_05966.adamRatioFormula_le_sqrt_div`): Cauchy–Schwarz and geometric-series
  bound `|m_t| / (√v_t + ε) ≤ (1 - β₁) / (√(1 - β₂) * √(1 - β₁ ^ 2 / β₂))` for `β₁ ^ 2 < β₂`,
  together with its `1` lower bound (with equality iff `β₁ = β₂`) and `√((1 - β₁) / (1 - β₂))`
  upper bound when `β₁ ≤ β₂`.
- **Sign-difference Lipschitz and expectation bounds**
  (`Papers.arxiv_2507_05966.abs_mul_sign_sub_sign_le`,
  `Papers.arxiv_2507_05966.mul_sign_sub_sign_le`,
  `Papers.arxiv_2507_05966.integral_abs_sign_sub_sign_le`): pointwise and Bochner-integral
  bounds controlling `|Real.sign z - Real.sign c|` via `2 * |z - c| / |c|`.
- **Two-term fractional-power step-size inequality and tightness**
  (`Papers.arxiv_2507_05966.two_term_rpow_le_one`,
  `Papers.arxiv_2507_05966.two_term_rpow_tightness`,
  `Papers.arxiv_2507_05966.not_two_term_rpow_tightness_unrepaired`): threshold sufficiency
  `a / x ^ α + b / x ^ β ≤ 1` for `x ≥ (a + b ^ (α / β)) ^ (1 / α)` (`0 < α < β`), the repaired
  two-sided tightness sandwich up to `2 ^ (1 / α)`, and a counterexample to the unrepaired bound.

## Main declarations

- `Papers.arxiv_2507_05966.gradNorm_sq_avg_div_avg_sq_le`
- `Papers.arxiv_2507_05966.gradNorm_sq_avg_div_avg_sq_const_le`
- `Papers.arxiv_2507_05966.descent_ineq_of_grad_lip_at`
- `Papers.arxiv_2507_05966.ema_abs_div_sqrt_add_eps_le`
- `Papers.arxiv_2507_05966.one_le_adamRatioFormula`
- `Papers.arxiv_2507_05966.adamRatioFormula_eq_one_iff`
- `Papers.arxiv_2507_05966.adamRatioFormula_le_sqrt_div`
- `Papers.arxiv_2507_05966.abs_mul_sign_sub_sign_le`
- `Papers.arxiv_2507_05966.mul_sign_sub_sign_le`
- `Papers.arxiv_2507_05966.integral_abs_sign_sub_sign_le`
- `Papers.arxiv_2507_05966.two_term_rpow_le_one`
- `Papers.arxiv_2507_05966.two_term_rpow_tightness`
- `Papers.arxiv_2507_05966.not_two_term_rpow_tightness_unrepaired`
- `Papers.arxiv_2507_05966.gradNorm_sq_avg_div_avg_sq_witness`
- `Papers.arxiv_2507_05966.descent_ineq_of_grad_lip_at_witness`
- `Papers.arxiv_2507_05966.ema_abs_div_sqrt_add_eps_witness`
- `Papers.arxiv_2507_05966.integral_abs_sign_sub_sign_witness`
- `Papers.arxiv_2507_05966.two_term_rpow_witness`

## Source correspondence

Anchored to compiled sections of `Adam_simple_proof.tex`
(`arXiv:2507.05966v1`):
- **Section 2.3, Proposition 2.1** (lines 353–359) & **Appendix B.1** (lines 679–714):
  `gradNorm_sq_avg_div_avg_sq_le`, `gradNorm_sq_avg_div_avg_sq_const_le`.
- **Appendix B.2, Lemma B.1** (lines 720–739):
  `descent_ineq_of_grad_lip_at`.
- **Appendix B.2, Lemma B.2** (lines 741–786):
  `ema_abs_div_sqrt_add_eps_le`, `one_le_adamRatioFormula`, `adamRatioFormula_eq_one_iff`,
  `adamRatioFormula_le_sqrt_div`.
- **Appendix B.2, Lemma B.3** (lines 788–804):
  `abs_mul_sign_sub_sign_le`, `mul_sign_sub_sign_le`, `integral_abs_sign_sub_sign_le`.
- **Appendix B.2, Lemma B.4** (lines 806–830):
  `two_term_rpow_le_one`, `two_term_rpow_tightness`, `not_two_term_rpow_tightness_unrepaired`.

## Formalization Notes

- **Lemma B.4 (`arXiv:2507.05966v1`, Appendix B.2, line 807)**:
  The tightness claim states `(a + b^{α/β})^{1/α} / 2 ≤ max(a, b^{α/β}) ≤ (a + b^{α/β})^{1/α}`,
  omitting the outer exponent `1 / α` on `max(a, b^{α/β})` and dividing by `2` instead of
  `2^{1/α}` (refuted at `a = b = 1`, `α = 1 / 2`, `β = 1` in
  `not_two_term_rpow_tightness_unrepaired`). The repaired two-sided sandwich
  `(a + b^{α/β})^{1/α} / 2^{1/α} ≤ max(a^{1/α}, b^{1/β}) ≤ (a + b^{α/β})^{1/α}` holds for all
  `a, b > 0` and `0 < α < β` (`two_term_rpow_tightness`).

## Implementation notes

- **Proposition 2.1 (`arXiv:2507.05966v1`, Appendix B.1, Eqs. (24)–(25), lines 694, 704–707)**:
  Splitting off the `t = 0` term `(0 + 1)^{-2α} = 1` in the numerator and integrating on
  `[1, T + 1]` in the denominator recovers the exact constant `2(1 - α)^2 / (1 - 2α)` for `T ≥ 8`
  and `0 ≤ α < 1 / 2`.
- **Lemma B.3 (`arXiv:2507.05966v1`, Appendix B.2, Eq. (34) at line 791 and line 799)**:
  Division by `|C|` includes the nonzero guard `C ≠ 0` and measurability hypothesis
  `AEStronglyMeasurable Z μ`, and under `Real.sign 0 = 0` the expectation step in line 799 holds
  as `≤ 2 P[Sign(Z) ≠ Sign(C)]`, yielding the stated bound.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2507_05966

/-! ### Proposition 2.1: Gradient-norm average-square vs. squared-average ratio -/

section PolynomialDecayRatio

private lemma rpow_neg_antitoneOn {p : ℝ} (hp : 0 ≤ p) :
    AntitoneOn (fun s : ℝ ↦ s ^ (-p)) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  exact Real.rpow_le_rpow_of_nonpos hx0 hxy (neg_nonpos.mpr hp)

private lemma sum_rpow_neg_two_mul_le {α : ℝ} {T : ℕ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2)
    (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, ((t : ℝ) + 1) ^ (-2 * α) ≤ (T : ℝ) ^ (1 - 2 * α) / (1 - 2 * α) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hT)
  have hanti : AntitoneOn (fun s : ℝ ↦ s ^ (-2 * α)) (Set.Icc (1 : ℝ) (1 + m)) := by
    simpa [neg_mul] using (rpow_neg_antitoneOn (by linarith)).mono Set.Icc_subset_Ici_self
  have hint := AntitoneOn.sum_le_integral hanti
  have hsplit : ∑ t ∈ Finset.range (m + 1), ((t : ℝ) + 1) ^ (-2 * α) =
      (∑ k ∈ Finset.range m, ((1 : ℝ) + ↑(k + 1)) ^ (-2 * α)) + 1 := by
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_add, Real.one_rpow]
    refine congrArg (· + 1) (Finset.sum_congr rfl fun k _ ↦ ?_)
    push_cast
    ring_nf
  have hcast : (1 : ℝ) + (m : ℝ) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  have hrpow : ∫ s in (1 : ℝ)..((m + 1 : ℕ) : ℝ), s ^ (-2 * α) =
      (((m + 1 : ℕ) : ℝ) ^ (1 - 2 * α) - 1) / (1 - 2 * α) := by
    rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow]
    ring_nf
  have hden : 0 < 1 - 2 * α := by linarith
  have hle : (((m + 1 : ℕ) : ℝ) ^ (1 - 2 * α) - 1) / (1 - 2 * α) + 1 ≤
      ((m + 1 : ℕ) : ℝ) ^ (1 - 2 * α) / (1 - 2 * α) := by
    rw [div_add_one hden.ne']
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  rw [hcast] at hint
  linarith

private lemma rpow_one_sub_ge_div_sqrt_two {α : ℝ} {T : ℕ} (hα1 : α < 1 / 2) (hT : 8 ≤ T) :
    (T : ℝ) ^ (1 - α) / Real.sqrt 2 ≤ ((T : ℝ) + 1) ^ (1 - α) - 1 := by
  have hT8 : (8 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by linarith
  set p : ℝ := 1 - α
  have hp_half : 1 / 2 ≤ p := by linarith
  have h1 : (1 + 1 / (T : ℝ)) ^ (1 / 2 : ℝ) ≤ (1 + 1 / (T : ℝ)) ^ p :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [div_pos one_pos hTpos]) hp_half
  have h2 : (T : ℝ) ^ (-p) ≤ (T : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hsqrt_core : 1 / Real.sqrt 2 ≤
      (1 + 1 / (T : ℝ)) ^ (1 / 2 : ℝ) - (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hsT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
    have h4a : 4 * Real.sqrt ((T : ℝ) / 2) ≤ (T : ℝ) := by
      have hsq : (4 * Real.sqrt ((T : ℝ) / 2)) ^ 2 ≤ (T : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        nlinarith
      exact le_of_sq_le_sq hsq hTpos.le
    have hadd : Real.sqrt ((T : ℝ) / 2) + 1 ≤ Real.sqrt ((T : ℝ) + 1) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hsq : (Real.sqrt ((T : ℝ) / 2)) ^ 2 = (T : ℝ) / 2 := Real.sq_sqrt (by linarith)
      nlinarith
    have hid1 : Real.sqrt (T : ℝ) * (1 + 1 / (T : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt ((T : ℝ) + 1) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hTpos.le]
      congr 1
      field_simp [hTpos.ne']
    have hid2 : Real.sqrt (T : ℝ) * (T : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.rpow_neg hTpos.le, ← Real.sqrt_eq_rpow]
      exact mul_inv_cancel₀ hsT.ne'
    have hid3 : Real.sqrt (T : ℝ) * (1 / Real.sqrt 2) = Real.sqrt ((T : ℝ) / 2) := by
      rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul hTpos.le, div_eq_mul_inv]
    rw [← mul_le_mul_iff_right₀ hsT, mul_sub, hid1, hid2, hid3]
    linarith
  have hdiff : 1 / Real.sqrt 2 ≤ (1 + 1 / (T : ℝ)) ^ p - (T : ℝ) ^ (-p) := by linarith
  have hTp : 0 < (T : ℝ) ^ p := Real.rpow_pos_of_pos hTpos p
  have hmul := mul_le_mul_of_nonneg_left hdiff hTp.le
  have hL : (T : ℝ) ^ p * (1 / Real.sqrt 2) = (T : ℝ) ^ p / Real.sqrt 2 := by ring
  have hR : (T : ℝ) ^ p * ((1 + 1 / (T : ℝ)) ^ p - (T : ℝ) ^ (-p)) = ((T : ℝ) + 1) ^ p - 1 := by
    rw [mul_sub, ← Real.mul_rpow hTpos.le (by positivity), ← Real.rpow_add hTpos, add_neg_cancel,
      Real.rpow_zero]
    congr 1
    congr 1
    field_simp [hTpos.ne']
  rwa [hL, hR] at hmul

private lemma div_sqrt_two_mul_le_sum_rpow_neg {α : ℝ} {T : ℕ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2)
    (hT : 8 ≤ T) :
    (T : ℝ) ^ (1 - α) / (Real.sqrt 2 * (1 - α)) ≤
      ∑ t ∈ Finset.range T, ((t : ℝ) + 1) ^ (-α) := by
  have hanti : AntitoneOn (fun s : ℝ ↦ s ^ (-α)) (Set.Icc (1 : ℝ) (1 + T)) :=
    (rpow_neg_antitoneOn hα0).mono Set.Icc_subset_Ici_self
  have hint := AntitoneOn.integral_le_sum hanti
  have hcast : (1 : ℝ) + (T : ℝ) = (T : ℝ) + 1 := add_comm 1 (T : ℝ)
  have hrpow : ∫ s in (1 : ℝ)..((T : ℝ) + 1), s ^ (-α) =
      (((T : ℝ) + 1) ^ (1 - α) - 1) / (1 - α) := by
    rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow]
    ring_nf
  have hsum_eq : ∑ t ∈ Finset.range T, ((1 : ℝ) + (t : ℝ)) ^ (-α) =
      ∑ t ∈ Finset.range T, ((t : ℝ) + 1) ^ (-α) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [add_comm 1 (t : ℝ)]
  have hden : 0 < 1 - α := by linarith
  have hnum := rpow_one_sub_ge_div_sqrt_two hα1 hT
  have hdiv : (T : ℝ) ^ (1 - α) / (Real.sqrt 2 * (1 - α)) ≤
      (((T : ℝ) + 1) ^ (1 - α) - 1) / (1 - α) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hnum hden.le
  rw [hcast, hrpow, hsum_eq] at hint
  exact hdiv.trans hint

/-- **Proposition 2.1** (two-sided polynomial decay envelope): if `‖∇F(x_t)‖` lies between
`c₁ * (t + 1) ^ (-α)` and `c₂ * (t + 1) ^ (-α)` for `t < T` with `0 ≤ α < 1 / 2`, `0 < c₁ ≤ c₂`,
and `8 ≤ T`, then the average squared gradient norm divided by the square of the average gradient
norm is at most `(c₂ / c₁) ^ 2 * (2 * (1 - α) ^ 2 / (1 - 2 * α))`. -/
theorem gradNorm_sq_avg_div_avg_sq_le {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {α c₁ c₂ : ℝ} {T : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hT : 8 ≤ T) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hx : ∀ t < T, c₁ * ((t : ℝ) + 1) ^ (-α) ≤ ‖gradient F (x t)‖ ∧
      ‖gradient F (x t)‖ ≤ c₂ * ((t : ℝ) + 1) ^ (-α)) :
    ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖gradient F (x t)‖ ^ 2) /
      ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖gradient F (x t)‖) ^ 2 ≤
      (c₂ / c₁) ^ 2 * (2 * (1 - α) ^ 2 / (1 - 2 * α)) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  set S₂ : ℝ := ∑ t ∈ Finset.range T, ((t : ℝ) + 1) ^ (-2 * α)
  set S₁ : ℝ := ∑ t ∈ Finset.range T, ((t : ℝ) + 1) ^ (-α)
  have hnum_le : ∑ t ∈ Finset.range T, ‖gradient F (x t)‖ ^ 2 ≤ c₂ ^ 2 * S₂ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht' := (hx t (Finset.mem_range.mp ht)).2
    have hsq : ‖gradient F (x t)‖ ^ 2 ≤ (c₂ * ((t : ℝ) + 1) ^ (-α)) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (gradient F (x t))]) ht'
    have hrp : (((t : ℝ) + 1) ^ (-α)) ^ 2 = ((t : ℝ) + 1) ^ (-2 * α) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
      ring_nf
    calc
      ‖gradient F (x t)‖ ^ 2 ≤ (c₂ * ((t : ℝ) + 1) ^ (-α)) ^ 2 := hsq
      _ = c₂ ^ 2 * (((t : ℝ) + 1) ^ (-α)) ^ 2 := by ring
      _ = c₂ ^ 2 * ((t : ℝ) + 1) ^ (-2 * α) := by rw [hrp]
  have hden_ge : c₁ * S₁ ≤ ∑ t ∈ Finset.range T, ‖gradient F (x t)‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht ↦ (hx t (Finset.mem_range.mp ht)).1
  have hS₂_le : S₂ ≤ (T : ℝ) ^ (1 - 2 * α) / (1 - 2 * α) :=
    sum_rpow_neg_two_mul_le hα0 hα1 (by omega)
  set L : ℝ := (T : ℝ) ^ (1 - α) / (Real.sqrt 2 * (1 - α))
  have hL_pos : 0 < L :=
    div_pos (Real.rpow_pos_of_pos hTpos _) (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (by linarith))
  have hL_le : L ≤ S₁ := div_sqrt_two_mul_le_sum_rpow_neg hα0 hα1 hT
  have hc₁L_pos : 0 < c₁ * L := mul_pos hc₁ hL_pos
  have hc₁L_le : c₁ * L ≤ ∑ t ∈ Finset.range T, ‖gradient F (x t)‖ :=
    (mul_le_mul_of_nonneg_left hL_le hc₁.le).trans hden_ge
  have havg_eq :
      ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖gradient F (x t)‖ ^ 2) /
        ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖gradient F (x t)‖) ^ 2 =
      ((T : ℝ) * ∑ t ∈ Finset.range T, ‖gradient F (x t)‖ ^ 2) /
        (∑ t ∈ Finset.range T, ‖gradient F (x t)‖) ^ 2 := by
    field_simp [hTpos.ne']
  have hratio_le :
      ((T : ℝ) * ∑ t ∈ Finset.range T, ‖gradient F (x t)‖ ^ 2) /
        (∑ t ∈ Finset.range T, ‖gradient F (x t)‖) ^ 2 ≤
      ((T : ℝ) * (c₂ ^ 2 * ((T : ℝ) ^ (1 - 2 * α) / (1 - 2 * α)))) / (c₁ * L) ^ 2 := by
    have hnum_nonneg : 0 ≤ (T : ℝ) * ∑ t ∈ Finset.range T, ‖gradient F (x t)‖ ^ 2 :=
      mul_nonneg hTpos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hnum_tot :
        (T : ℝ) * ∑ t ∈ Finset.range T, ‖gradient F (x t)‖ ^ 2 ≤
          (T : ℝ) * (c₂ ^ 2 * ((T : ℝ) ^ (1 - 2 * α) / (1 - 2 * α))) :=
      mul_le_mul_of_nonneg_left
        (hnum_le.trans (mul_le_mul_of_nonneg_left hS₂_le (sq_nonneg c₂))) hTpos.le
    have hden_sq : (c₁ * L) ^ 2 ≤ (∑ t ∈ Finset.range T, ‖gradient F (x t)‖) ^ 2 :=
      sq_le_sq' (by linarith) hc₁L_le
    exact div_le_div₀ (hnum_nonneg.trans hnum_tot) hnum_tot (sq_pos_of_pos hc₁L_pos) hden_sq
  have hid :
      ((T : ℝ) * (c₂ ^ 2 * ((T : ℝ) ^ (1 - 2 * α) / (1 - 2 * α)))) / (c₁ * L) ^ 2 =
        (c₂ / c₁) ^ 2 * (2 * (1 - α) ^ 2 / (1 - 2 * α)) := by
    have hL_sq : L ^ 2 = (T : ℝ) ^ (2 - 2 * α) / (2 * (1 - α) ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, ← Real.rpow_two,
        ← Real.rpow_mul hTpos.le]
      ring_nf
    have hTpow : (T : ℝ) * (T : ℝ) ^ (1 - 2 * α) = (T : ℝ) ^ (2 - 2 * α) := by
      nth_rw 1 [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hTpos]
      ring_nf
    have hTpow_ne : (T : ℝ) ^ (2 - 2 * α) ≠ 0 := (Real.rpow_pos_of_pos hTpos _).ne'
    have h12α : 1 - 2 * α ≠ 0 := by linarith
    have h1α : 1 - α ≠ 0 := by linarith
    rw [mul_pow, hL_sq]
    calc
      ((T : ℝ) * (c₂ ^ 2 * ((T : ℝ) ^ (1 - 2 * α) / (1 - 2 * α)))) /
          (c₁ ^ 2 * ((T : ℝ) ^ (2 - 2 * α) / (2 * (1 - α) ^ 2)))
        = (c₂ ^ 2 * (((T : ℝ) * (T : ℝ) ^ (1 - 2 * α)) / (1 - 2 * α))) /
            (c₁ ^ 2 * ((T : ℝ) ^ (2 - 2 * α) / (2 * (1 - α) ^ 2))) := by ring
      _ = (c₂ ^ 2 * ((T : ℝ) ^ (2 - 2 * α) / (1 - 2 * α))) /
            (c₁ ^ 2 * ((T : ℝ) ^ (2 - 2 * α) / (2 * (1 - α) ^ 2))) := by rw [hTpow]
      _ = (c₂ / c₁) ^ 2 * (2 * (1 - α) ^ 2 / (1 - 2 * α)) := by
          field_simp [hc₁.ne', hTpow_ne, h12α, h1α]
  linarith [havg_eq, hratio_le, hid]

/-- **Proposition 2.1** (exact polynomial decay specialization `c₁ = c₂ = c`): if
`‖∇F(x_t)‖ = c * (t + 1) ^ (-α)` for `t < T` with `0 ≤ α < 1 / 2`, `0 < c`, and `8 ≤ T`, then
the average squared gradient norm divided by the square of the average gradient norm is at most
`2 * (1 - α) ^ 2 / (1 - 2 * α)`. -/
theorem gradNorm_sq_avg_div_avg_sq_const_le {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {α c : ℝ} {T : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hT : 8 ≤ T) (hc : 0 < c)
    (hx : ∀ t < T, ‖gradient F (x t)‖ = c * ((t : ℝ) + 1) ^ (-α)) :
    ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖gradient F (x t)‖ ^ 2) /
      ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖gradient F (x t)‖) ^ 2 ≤
      2 * (1 - α) ^ 2 / (1 - 2 * α) := by
  have h := gradNorm_sq_avg_div_avg_sq_le hα0 hα1 hT hc le_rfl
    (fun t ht ↦ ⟨(hx t ht).ge, (hx t ht).le⟩)
  simpa [div_self hc.ne'] using h

end PolynomialDecayRatio

/-! ### Lemma B.1: Local quadratic descent under `(L₀, L₁, q)`-smoothness -/

section SmoothDescent

/-- **Lemma B.1**: if `F : EuclideanSpace ℝ (Fin d) → ℝ` is
differentiable with continuous gradient and satisfies the local `(L₀, L₁, q)`-Lipschitz gradient
bound `‖∇F(y) - ∇F(x)‖ ≤ (L₀ + L₁ * ‖∇F(x)‖ ^ q) * ‖x - y‖` at `x`, then for every `y`,
`F y ≤ F x + ⟪∇F(x), y - x⟫_ℝ + ((L₀ + L₁ * ‖∇F(x)‖ ^ q) / 2) * ‖y - x‖ ^ 2`. -/
theorem descent_ineq_of_grad_lip_at {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Differentiable ℝ F) (hgF : Continuous (gradient F))
    {L₀ L₁ q : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hq : 0 ≤ q)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hlip : ∀ y, ‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖ ^ q) * ‖x - y‖) :
    F y ≤ F x + ⟪gradient F x, y - x⟫_ℝ + ((L₀ + L₁ * ‖gradient F x‖ ^ q) / 2) * ‖y - x‖ ^ 2 := by
  let M : ℝ := L₀ + L₁ * ‖gradient F x‖ ^ q
  have hq_nonneg : 0 ≤ ‖gradient F x‖ ^ q := by
    rcases eq_or_lt_of_le hq with rfl | hq'
    · simp
    · rcases (norm_nonneg (gradient F x)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hq'.ne']
      · exact (Real.rpow_pos_of_pos hpos q).le
  have hM : 0 ≤ M := add_nonneg hL₀ (mul_nonneg hL₁ hq_nonneg)
  let ψ : ℝ → ℝ := fun t ↦ F (x + t • (y - x)) - t * ⟪gradient F x, y - x⟫_ℝ
  let ψ' : ℝ → ℝ := fun t ↦ ⟪gradient F (x + t • (y - x)) - gradient F x, y - x⟫_ℝ
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hgrad : HasFDerivAt F (innerSL ℝ (gradient F (x + t • (y - x)))) (x + t • (y - x)) :=
      (hF (x + t • (y - x))).hasFDerivAt.hasGradientAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ F (x + s • (y - x)))
        ⟪gradient F (x + t • (y - x)), y - x⟫_ℝ t := by
      simpa [Function.comp_def] using hgrad.comp_hasDerivAt t hline
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient F x, y - x⟫_ℝ)
        ⟪gradient F x, y - x⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradient F x, y - x⟫_ℝ
    simpa [ψ, ψ', inner_sub_left] using hcomp.fun_sub hlin
  have hcont : Continuous ψ' := by
    have hline_cont : Continuous (fun t : ℝ ↦ x + t • (y - x)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact ((hgF.comp hline_cont).sub continuous_const).inner continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, ψ' t = ψ 1 - ψ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ' t ≤ t * (M * ‖y - x‖ ^ 2) := fun t ht ↦ by
    have hcs := real_inner_le_norm (gradient F (x + t • (y - x)) - gradient F x) (y - x)
    have hhl := hlip (x + t • (y - x))
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at hhl
    calc
      ψ' t ≤ ‖gradient F (x + t • (y - x)) - gradient F x‖ * ‖y - x‖ := hcs
      _ ≤ (M * (t * ‖y - x‖)) * ‖y - x‖ := mul_le_mul_of_nonneg_right hhl (norm_nonneg _)
      _ = t * (M * ‖y - x‖ ^ 2) := by ring
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ t * (M * ‖y - x‖ ^ 2)) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  have hmono : ∫ t in (0 : ℝ)..1, ψ' t ≤ ∫ t in (0 : ℝ)..1, t * (M * ‖y - x‖ ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1) hint_rhs hbound
  have hrhs_eval : ∫ t in (0 : ℝ)..1, t * (M * ‖y - x‖ ^ 2) = (M / 2) * ‖y - x‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  have hlhs_eval : ψ 1 - ψ 0 = F y - F x - ⟪gradient F x, y - x⟫_ℝ := by
    simp only [ψ, one_smul, add_sub_cancel, one_mul, zero_smul, add_zero, zero_mul, sub_zero]
    ring
  linarith [hftc, hmono, hrhs_eval, hlhs_eval, hM]

end SmoothDescent

/-! ### Lemma B.2: Uniform bound on Adam's sign-descent step magnitude -/

section AdamRatioBound

private lemma sum_rpow_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ (n - 1 - k) ≤ 1 / (1 - r) := by
  rw [Finset.sum_range_reflect (fun k ↦ r ^ k) n, geom_sum_eq hr1.ne n]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  rw [show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
    field_simp [sub_ne_zero.mpr hr1.ne, sub_ne_zero.mpr hr1.ne']; ring]
  exact div_le_div_of_nonneg_right (by linarith) h1r.le

/-- **Lemma B.2 (1)**: for `0 ≤ β₁`, `0 < β₂ < 1`, `β₁ ^ 2 < β₂`, and `0 ≤ ε`,
the ratio of the un-bias-corrected first-moment EMA magnitude to `√v + ε` is bounded above by
`(1 - β₁) / (√(1 - β₂) * √(1 - β₁ ^ 2 / β₂))`. -/
theorem ema_abs_div_sqrt_add_eps_le {β₁ β₂ ε : ℝ} {n : ℕ} {g : ℕ → ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hβ : β₁ ^ 2 < β₂) (hε : 0 ≤ ε) :
    |(1 - β₁) * ∑ k ∈ Finset.range n, β₁ ^ (n - 1 - k) * g k| /
      (Real.sqrt ((1 - β₂) * ∑ k ∈ Finset.range n, β₂ ^ (n - 1 - k) * (g k) ^ 2) + ε) ≤
      (1 - β₁) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂)) := by
  have h1β₁ : 0 < 1 - β₁ := by nlinarith
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hr0 : 0 ≤ β₁ ^ 2 / β₂ := div_nonneg (sq_nonneg β₁) hβ₂0.le
  have hr1 : β₁ ^ 2 / β₂ < 1 := (div_lt_one hβ₂0).mpr hβ
  have h1r : 0 < 1 - β₁ ^ 2 / β₂ := sub_pos.mpr hr1
  set R : ℝ := (1 - β₁) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂))
  have hR_nonneg : 0 ≤ R :=
    div_nonneg h1β₁.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  set m : ℝ := (1 - β₁) * ∑ k ∈ Finset.range n, β₁ ^ (n - 1 - k) * g k
  set v : ℝ := (1 - β₂) * ∑ k ∈ Finset.range n, β₂ ^ (n - 1 - k) * (g k) ^ 2
  have hv_nonneg : 0 ≤ v :=
    mul_nonneg h1β₂.le (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (pow_nonneg hβ₂0.le _) (sq_nonneg _))
  have hcs : (∑ k ∈ Finset.range n, β₁ ^ (n - 1 - k) * g k) ^ 2 ≤
      (∑ k ∈ Finset.range n, (β₁ ^ 2 / β₂) ^ (n - 1 - k)) *
        (∑ k ∈ Finset.range n, β₂ ^ (n - 1 - k) * (g k) ^ 2) := by
    have hsβ₂ : Real.sqrt β₂ ≠ 0 := (Real.sqrt_pos.mpr hβ₂0).ne'
    have hterm : ∑ k ∈ Finset.range n, β₁ ^ (n - 1 - k) * g k =
        ∑ k ∈ Finset.range n,
          (β₁ ^ (n - 1 - k) / (Real.sqrt β₂) ^ (n - 1 - k)) *
            ((Real.sqrt β₂) ^ (n - 1 - k) * g k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpne : (Real.sqrt β₂) ^ (n - 1 - k) ≠ 0 := pow_ne_zero _ hsβ₂
      field_simp [hpne]
    rw [hterm]
    refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
      (fun k ↦ β₁ ^ (n - 1 - k) / (Real.sqrt β₂) ^ (n - 1 - k))
      (fun k ↦ (Real.sqrt β₂) ^ (n - 1 - k) * g k)).trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm (n - 1 - k) 2, pow_mul, pow_mul,
        Real.sq_sqrt hβ₂0.le, ← div_pow]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, ← pow_mul, mul_comm (n - 1 - k) 2, pow_mul, Real.sq_sqrt hβ₂0.le]
  have hm_sq : m ^ 2 ≤ R ^ 2 * v := by
    have hgeom := sum_rpow_geom_le hr0 hr1 n
    have hsum_v_nonneg : 0 ≤ ∑ k ∈ Finset.range n, β₂ ^ (n - 1 - k) * (g k) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hβ₂0.le _) (sq_nonneg _)
    have hcs' : (∑ k ∈ Finset.range n, β₁ ^ (n - 1 - k) * g k) ^ 2 ≤
        (1 / (1 - β₁ ^ 2 / β₂)) * (v / (1 - β₂)) := by
      have hv_eq : ∑ k ∈ Finset.range n, β₂ ^ (n - 1 - k) * (g k) ^ 2 = v / (1 - β₂) := by
        dsimp [v]; field_simp [h1β₂.ne']
      rw [← hv_eq]
      exact hcs.trans (mul_le_mul_of_nonneg_right hgeom hsum_v_nonneg)
    have hR_sq : R ^ 2 = (1 - β₁) ^ 2 / ((1 - β₂) * (1 - β₁ ^ 2 / β₂)) := by
      dsimp [R]
      rw [div_pow, mul_pow, Real.sq_sqrt h1β₂.le, Real.sq_sqrt h1r.le]
    calc
      m ^ 2 = (1 - β₁) ^ 2 * (∑ k ∈ Finset.range n, β₁ ^ (n - 1 - k) * g k) ^ 2 := by
        dsimp [m]; ring
      _ ≤ (1 - β₁) ^ 2 * ((1 / (1 - β₁ ^ 2 / β₂)) * (v / (1 - β₂))) :=
        mul_le_mul_of_nonneg_left hcs' (sq_nonneg _)
      _ = R ^ 2 * v := by
        rw [hR_sq]
        field_simp [h1β₂.ne', h1r.ne']
  have hm_abs : |m| ≤ R * (Real.sqrt v + ε) := by
    calc
      |m| = Real.sqrt (m ^ 2) := (Real.sqrt_sq_eq_abs m).symm
      _ ≤ Real.sqrt (R ^ 2 * v) := Real.sqrt_le_sqrt hm_sq
      _ = R * Real.sqrt v := by rw [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR_nonneg]
      _ ≤ R * (Real.sqrt v + ε) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε) hR_nonneg
  exact div_le_of_le_mul₀ (add_nonneg (Real.sqrt_nonneg v) hε) hR_nonneg hm_abs

/-- **Lemma B.2 (2a)**: for `0 ≤ β₁`, `0 < β₂ < 1`, and `β₁ ^ 2 < β₂`,
the upper-bound formula `(1 - β₁) / (√(1 - β₂) * √(1 - β₁ ^ 2 / β₂))` is at least `1`. -/
theorem one_le_adamRatioFormula {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hβ : β₁ ^ 2 < β₂) :
    1 ≤ (1 - β₁) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂)) := by
  have h1β₁ : 0 < 1 - β₁ := by nlinarith
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have h1r : 0 < 1 - β₁ ^ 2 / β₂ := sub_pos.mpr ((div_lt_one hβ₂0).mpr hβ)
  have hden_pos : 0 < Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂) :=
    mul_pos (Real.sqrt_pos.mpr h1β₂) (Real.sqrt_pos.mpr h1r)
  rw [one_le_div hden_pos]
  have hsq : (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂)) ^ 2 ≤ (1 - β₁) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1β₂.le, Real.sq_sqrt h1r.le]
    have hdiff : 0 ≤ (1 - β₁) ^ 2 - (1 - β₂) * (1 - β₁ ^ 2 / β₂) := by
      have hid : β₂ * ((1 - β₁) ^ 2 - (1 - β₂) * (1 - β₁ ^ 2 / β₂)) = (β₂ - β₁) ^ 2 := by
        field_simp [hβ₂0.ne']
        ring
      exact nonneg_of_mul_nonneg_right (hid ▸ sq_nonneg (β₂ - β₁)) hβ₂0
    linarith
  exact le_of_sq_le_sq hsq h1β₁.le

/-- For `0 ≤ β₁`, `0 < β₂ < 1`, and `β₁ ^ 2 < β₂`, the Adam ratio upper-bound formula
`(1 - β₁) / (√(1 - β₂) * √(1 - β₁ ^ 2 / β₂))` equals `1` if and only if `β₁ = β₂`. -/
theorem adamRatioFormula_eq_one_iff {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hβ : β₁ ^ 2 < β₂) :
    (1 - β₁) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂)) = 1 ↔ β₁ = β₂ := by
  have h1β₁ : 0 < 1 - β₁ := by nlinarith
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have h1r : 0 < 1 - β₁ ^ 2 / β₂ := sub_pos.mpr ((div_lt_one hβ₂0).mpr hβ)
  have hden_pos : 0 < Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂) :=
    mul_pos (Real.sqrt_pos.mpr h1β₂) (Real.sqrt_pos.mpr h1r)
  rw [div_eq_one_iff_eq hden_pos.ne']
  constructor
  · intro heq
    have hsq : (1 - β₁) ^ 2 = (1 - β₂) * (1 - β₁ ^ 2 / β₂) := by
      have h1 := congrArg (fun t : ℝ ↦ t ^ 2) heq
      simpa only [mul_pow, Real.sq_sqrt h1β₂.le, Real.sq_sqrt h1r.le] using h1
    have hid : β₂ * ((1 - β₁) ^ 2 - (1 - β₂) * (1 - β₁ ^ 2 / β₂)) = (β₂ - β₁) ^ 2 := by
      field_simp [hβ₂0.ne']
      ring
    have h0 : (β₂ - β₁) ^ 2 = 0 := by rw [← hid, hsq, sub_self, mul_zero]
    linarith [sq_eq_zero_iff.mp h0]
  · rintro rfl
    rw [sq, mul_div_cancel_right₀ _ hβ₂0.ne', Real.mul_self_sqrt h1β₂.le]

/-- **Lemma B.2 (2b)**: when `β₁ ≤ β₂` in addition to `0 ≤ β₁`, `0 < β₂ < 1`,
and `β₁ ^ 2 < β₂`, `(1 - β₁) / (√(1 - β₂) * √(1 - β₁ ^ 2 / β₂)) ≤ √((1 - β₁) / (1 - β₂))`. -/
theorem adamRatioFormula_le_sqrt_div {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hβ : β₁ ^ 2 < β₂) (hβ₁₂ : β₁ ≤ β₂) :
    (1 - β₁) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂)) ≤
      Real.sqrt ((1 - β₁) / (1 - β₂)) := by
  have h1β₁ : 0 < 1 - β₁ := by nlinarith
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have h1r : 0 < 1 - β₁ ^ 2 / β₂ := sub_pos.mpr ((div_lt_one hβ₂0).mpr hβ)
  have hr_le : β₁ ^ 2 / β₂ ≤ β₁ := by
    rw [div_le_iff₀ hβ₂0, sq]
    exact mul_le_mul_of_nonneg_left hβ₁₂ hβ₁
  have hsqrt_le : Real.sqrt (1 - β₁) ≤ Real.sqrt (1 - β₁ ^ 2 / β₂) :=
    Real.sqrt_le_sqrt (by linarith)
  have hs1 : 0 < Real.sqrt (1 - β₁) := Real.sqrt_pos.mpr h1β₁
  have hs2 : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr h1β₂
  have hden_pos : 0 < Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂) :=
    mul_pos hs2 (Real.sqrt_pos.mpr h1r)
  have hstep :
      (1 - β₁) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂)) ≤
        (1 - β₁) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁)) := by
    rw [div_le_div_iff₀ hden_pos (mul_pos hs2 hs1)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le hs2.le) h1β₁.le
  calc
    (1 - β₁) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂))
      ≤ (1 - β₁) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁)) := hstep
    _ = Real.sqrt (1 - β₁) / Real.sqrt (1 - β₂) := by
        rw [div_mul_eq_div_div_swap, Real.div_sqrt]
    _ = Real.sqrt ((1 - β₁) / (1 - β₂)) := (Real.sqrt_div h1β₁.le (1 - β₂)).symm

end AdamRatioBound

/-! ### Lemma B.3: Sign-difference Lipschitz and expectation bounds -/

section SignDifferenceBounds

/-- **Lemma B.3 (pointwise magnitude form)**:
`|c| * |Real.sign z - Real.sign c| ≤ 2 * |z - c|` for all `z, c : ℝ`. -/
theorem abs_mul_sign_sub_sign_le (z c : ℝ) :
    |c| * |Real.sign z - Real.sign c| ≤ 2 * |z - c| := by
  rcases lt_trichotomy c 0 with hc | rfl | hc <;>
    rcases lt_trichotomy z 0 with hz | rfl | hz
  · simp [Real.sign_of_neg hz, Real.sign_of_neg hc, abs_nonneg]
  · simp only [Real.sign_zero, Real.sign_of_neg hc, abs_of_neg hc, zero_sub, abs_neg]
    norm_num
    linarith
  · have hzc : 0 < z - c := by linarith
    rw [Real.sign_of_pos hz, Real.sign_of_neg hc, abs_of_neg hc, abs_of_pos hzc]
    norm_num
    linarith
  · simp
  · simp
  · simp
  · have hzc : z - c < 0 := by linarith
    rw [Real.sign_of_neg hz, Real.sign_of_pos hc, abs_of_pos hc, abs_of_neg hzc]
    norm_num
    linarith
  · simp only [Real.sign_zero, Real.sign_of_pos hc, abs_of_pos hc, zero_sub, abs_neg]
    norm_num
    linarith
  · simp [Real.sign_of_pos hz, Real.sign_of_pos hc, abs_nonneg]

/-- **Lemma B.3 (pointwise inner-product form)**:
`c * (Real.sign c - Real.sign z) ≤ 2 * |z - c|` for all `z, c : ℝ`. -/
theorem mul_sign_sub_sign_le (z c : ℝ) :
    c * (Real.sign c - Real.sign z) ≤ 2 * |z - c| := by
  calc
    c * (Real.sign c - Real.sign z) ≤ |c * (Real.sign c - Real.sign z)| := le_abs_self _
    _ = |c| * |Real.sign z - Real.sign c| := by rw [abs_mul, abs_sub_comm]
    _ ≤ 2 * |z - c| := abs_mul_sign_sub_sign_le z c

/-- **Lemma B.3 (expectation bound)**: for any `C ≠ 0` and any measurable/AE-strongly-measurable
random variable `Z : Ω → ℝ` with `Integrable (fun ω ↦ |Z ω - C|) μ`,
`∫ ω, |Real.sign (Z ω) - Real.sign C| ∂μ ≤ 2 * (∫ ω, |Z ω - C| ∂μ) / |C|`. -/
theorem integral_abs_sign_sub_sign_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} {C : ℝ} (hC : C ≠ 0) (hZm : AEStronglyMeasurable Z μ)
    (hZ : Integrable (fun ω ↦ |Z ω - C|) μ) :
    ∫ ω, |Real.sign (Z ω) - Real.sign C| ∂μ ≤ 2 * (∫ ω, |Z ω - C| ∂μ) / |C| := by
  have hCpos : 0 < |C| := abs_pos.mpr hC
  have hsign : Measurable Real.sign := by
    have h : Real.sign = fun x : ℝ ↦ if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0 := by
      ext x
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · simp [Real.sign_of_neg hlt, hlt.not_gt, hlt]
      · simp
      · simp [Real.sign_of_pos hgt, hgt]
    rw [h]
    exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hmeas : AEStronglyMeasurable (fun ω ↦ |Real.sign (Z ω) - Real.sign C|) μ :=
    ((hsign.comp_aemeasurable hZm.aemeasurable).sub_const (Real.sign C)).norm.aestronglyMeasurable
  have hpt : ∀ ω, |Real.sign (Z ω) - Real.sign C| ≤ (2 / |C|) * |Z ω - C| := fun ω ↦ by
    rw [div_mul_eq_mul_div, le_div_iff₀ hCpos, mul_comm _ |C|]
    exact abs_mul_sign_sub_sign_le (Z ω) C
  have hf : Integrable (fun ω ↦ |Real.sign (Z ω) - Real.sign C|) μ := by
    refine (hZ.const_mul (2 / |C|)).mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact hpt ω
  have hmono : ∫ ω, |Real.sign (Z ω) - Real.sign C| ∂μ ≤ ∫ ω, (2 / |C|) * |Z ω - C| ∂μ :=
    integral_mono hf (hZ.const_mul (2 / |C|)) hpt
  rwa [integral_const_mul, div_mul_eq_mul_div] at hmono

end SignDifferenceBounds

/-! ### Lemma B.4: Two-term fractional-power step-size inequality and tightness -/

section TwoTermRpow

/-- **Lemma B.4 (sufficiency)**: for `0 ≤ a`, `0 ≤ b`, `0 < α < β`, and `0 < x`,
if `(a + b ^ (α / β)) ^ (1 / α) ≤ x`, then `a / x ^ α + b / x ^ β ≤ 1`. -/
theorem two_term_rpow_le_one {a b α β x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 < α)
    (hαβ : α < β) (hx0 : 0 < x) (hx : (a + b ^ (α / β)) ^ (1 / α) ≤ x) :
    a / x ^ α + b / x ^ β ≤ 1 := by
  have hβ : 0 < β := hα.trans hαβ
  have hB0 : 0 ≤ b ^ (α / β) := Real.rpow_nonneg hb _
  have hxα_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
  have hsum : a + b ^ (α / β) ≤ x ^ α := by
    calc
      a + b ^ (α / β) = ((a + b ^ (α / β)) ^ (1 / α)) ^ α := by
        rw [← Real.rpow_mul (add_nonneg ha hB0), one_div_mul_cancel hα.ne', Real.rpow_one]
      _ ≤ x ^ α := Real.rpow_le_rpow (Real.rpow_nonneg (add_nonneg ha hB0) _) hx hα.le
  have hBx : b ^ (α / β) ≤ x ^ α := (le_add_of_nonneg_left ha).trans hsum
  set γ : ℝ := β / α
  have hγ1 : 1 < γ := (one_lt_div hα).mpr hαβ
  have hγ_ne : 1 + (γ - 1) ≠ 0 := by linarith
  have hb_eq : b = b ^ (α / β) * (b ^ (α / β)) ^ (γ - 1) := by
    have h1 : b = (b ^ (α / β)) ^ γ := by
      rw [← Real.rpow_mul hb]
      have hexp : (α / β) * γ = 1 := by dsimp [γ]; field_simp [hα.ne', hβ.ne']
      rw [hexp, Real.rpow_one]
    have h2 : (b ^ (α / β)) ^ γ = b ^ (α / β) * (b ^ (α / β)) ^ (γ - 1) := by
      simpa [add_sub_cancel] using Real.rpow_one_add' hB0 hγ_ne
    exact h1.trans h2
  have hxβ_eq : x ^ β = x ^ α * (x ^ α) ^ (γ - 1) := by
    have h1 : x ^ β = (x ^ α) ^ γ := by
      rw [← Real.rpow_mul hx0.le]
      have hexp : α * γ = β := by dsimp [γ]; field_simp [hα.ne']
      rw [hexp]
    have h2 : (x ^ α) ^ γ = x ^ α * (x ^ α) ^ (γ - 1) := by
      simpa [add_sub_cancel] using Real.rpow_one_add' hxα_pos.le hγ_ne
    exact h1.trans h2
  have hpow_le : (b ^ (α / β)) ^ (γ - 1) ≤ (x ^ α) ^ (γ - 1) :=
    Real.rpow_le_rpow hB0 hBx (by linarith)
  have hsecond : b / x ^ β ≤ b ^ (α / β) / x ^ α := by
    have hpow_pos : 0 < (x ^ α) ^ (γ - 1) := Real.rpow_pos_of_pos hxα_pos _
    conv_lhs => rw [hb_eq, hxβ_eq]
    calc
      (b ^ (α / β) * (b ^ (α / β)) ^ (γ - 1)) / (x ^ α * (x ^ α) ^ (γ - 1))
        ≤ (b ^ (α / β) * (x ^ α) ^ (γ - 1)) / (x ^ α * (x ^ α) ^ (γ - 1)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hB0)
            (mul_pos hxα_pos hpow_pos).le
      _ = b ^ (α / β) / x ^ α := mul_div_mul_right _ _ hpow_pos.ne'
  calc
    a / x ^ α + b / x ^ β ≤ a / x ^ α + b ^ (α / β) / x ^ α := add_le_add_right hsecond _
    _ = (a + b ^ (α / β)) / x ^ α := (add_div _ _ _).symm
    _ ≤ x ^ α / x ^ α := div_le_div_of_nonneg_right hsum hxα_pos.le
    _ = 1 := div_self hxα_pos.ne'

/-- **Lemma B.4 (repaired tightness)**: for `0 < a`, `0 < b`, and `0 < α < β`,
`(a + b ^ (α / β)) ^ (1 / α) / 2 ^ (1 / α) ≤ max (a ^ (1 / α)) (b ^ (1 / β))` and
`max (a ^ (1 / α)) (b ^ (1 / β)) ≤ (a + b ^ (α / β)) ^ (1 / α)`. -/
theorem two_term_rpow_tightness {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α)
    (hαβ : α < β) :
    (a + b ^ (α / β)) ^ (1 / α) / 2 ^ (1 / α) ≤ max (a ^ (1 / α)) (b ^ (1 / β)) ∧
      max (a ^ (1 / α)) (b ^ (1 / β)) ≤ (a + b ^ (α / β)) ^ (1 / α) := by
  have hβ : 0 < β := hα.trans hαβ
  have h1α : 0 ≤ 1 / α := one_div_nonneg.mpr hα.le
  have hB0 : 0 ≤ b ^ (α / β) := Real.rpow_nonneg hb.le _
  have hB_rpow : (b ^ (α / β)) ^ (1 / α) = b ^ (1 / β) := by
    rw [← Real.rpow_mul hb.le]
    congr 1
    field_simp [hα.ne', hβ.ne']
  refine ⟨?_, max_le ?_ ?_⟩
  · set m : ℝ := max a (b ^ (α / β))
    have hm0 : 0 ≤ m := le_max_of_le_left ha.le
    have hsum : a + b ^ (α / β) ≤ 2 * m := by
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    have hrpow : (a + b ^ (α / β)) ^ (1 / α) ≤ 2 ^ (1 / α) * m ^ (1 / α) := by
      rw [← Real.mul_rpow zero_le_two hm0]
      exact Real.rpow_le_rpow (add_nonneg ha.le hB0) hsum h1α
    have hm_le : m ^ (1 / α) ≤ max (a ^ (1 / α)) (b ^ (1 / β)) := by
      dsimp [m]
      rcases le_total a (b ^ (α / β)) with hab | hba
      · rw [max_eq_right hab, hB_rpow]
        exact le_max_right _ _
      · rw [max_eq_left hba]
        exact le_max_left _ _
    have h2pos : 0 < (2 : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos zero_lt_two _
    rw [div_le_iff₀' h2pos]
    exact hrpow.trans (mul_le_mul_of_nonneg_left hm_le h2pos.le)
  · exact Real.rpow_le_rpow ha.le (le_add_of_nonneg_right hB0) h1α
  · rw [← hB_rpow]
    exact Real.rpow_le_rpow hB0 (le_add_of_nonneg_left ha.le) h1α

/-- Counterexample showing why Lemma B.4 (line 807 of `arXiv:2507.05966v1`)
requires dividing by `2 ^ (1 / α)` and raising the maximum to `1 / α`: for `a = 1`, `b = 1`,
`α = 1 / 2`, and `β = 1`, `(a + b ^ (α / β)) ^ (1 / α) / 2 = 2 > 1 = max a (b ^ (α / β))`. -/
theorem not_two_term_rpow_tightness_unrepaired :
    ∃ a b α β : ℝ, 0 < a ∧ 0 < b ∧ 0 < α ∧ α < β ∧
      max a (b ^ (α / β)) < (a + b ^ (α / β)) ^ (1 / α) / 2 := by
  refine ⟨1, 1, 1 / 2, 1, one_pos, one_pos, by norm_num, by norm_num, ?_⟩
  norm_num

end TwoTermRpow


/-! ### Concrete non-vacuity witnesses -/

section NonVacuityWitnesses

private lemma half_norm_sq_gradient {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    gradient (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) z = z := by
  have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2)
      (innerSL ℝ z + innerSL ℝ z) z := by
    simpa [two_smul] using (hasFDerivAt_id z).norm_sq
  have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
      ((1 / 2 : ℝ) • (innerSL ℝ z + innerSL ℝ z)) z := h1.const_smul (1 / 2 : ℝ)
  have h3 : (1 / 2 : ℝ) • (innerSL ℝ z + innerSL ℝ z) = innerSL ℝ z := by
    ext v
    simp
    ring
  rw [h3] at h2
  exact HasGradientAt.gradient h2

/-- Non-vacuity witness for Proposition 2.1 (`gradNorm_sq_avg_div_avg_sq_const_le`) on
`EuclideanSpace ℝ (Fin 2)` with `F(z) = (1 / 2) * ‖z‖ ^ 2`, `α = 1 / 4`, `c = 1`, `T = 8`, and
iterates `x_t = (t + 1) ^ (-1 / 4) • e₀`. -/
theorem gradNorm_sq_avg_div_avg_sq_witness :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ ((t : ℝ) + 1) ^ (-(1 / 4 : ℝ)) • EuclideanSpace.single 0 (1 : ℝ)
    ((1 / (8 : ℝ)) * ∑ t ∈ Finset.range 8, ‖gradient F (x t)‖ ^ 2) /
      ((1 / (8 : ℝ)) * ∑ t ∈ Finset.range 8, ‖gradient F (x t)‖) ^ 2 ≤ 9 / 4 := by
  intro F x
  have hx : ∀ t < 8, ‖gradient F (x t)‖ = 1 * ((t : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
    intro t _
    dsimp [F, x]
    rw [half_norm_sq_gradient, norm_smul, PiLp.norm_single, Real.norm_of_nonneg
      (Real.rpow_nonneg (by positivity) _)]
    simp
  have h := gradNorm_sq_avg_div_avg_sq_const_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2) le_rfl one_pos hx
  norm_num at h ⊢
  exact h

/-- Non-vacuity witness for Lemma B.1 (`descent_ineq_of_grad_lip_at`) on
`EuclideanSpace ℝ (Fin 2)` with `F(z) = (1 / 2) * ‖z‖ ^ 2` and `(L₀, L₁, q) = (1, 1, 1)`. -/
theorem descent_ineq_of_grad_lip_at_witness (x y : EuclideanSpace ℝ (Fin 2)) :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    F y ≤ F x + ⟪gradient F x, y - x⟫_ℝ +
      ((1 + 1 * ‖gradient F x‖ ^ (1 : ℝ)) / 2) * ‖y - x‖ ^ 2 := by
  intro F
  have hF : Differentiable ℝ F := fun z ↦
    ((differentiableAt_id.norm_sq ℝ).const_mul (1 / 2 : ℝ))
  have hgF : Continuous (gradient F) := by
    have heq : gradient F = id := funext half_norm_sq_gradient
    rw [heq]
    exact continuous_id
  refine descent_ineq_of_grad_lip_at hF hgF zero_le_one zero_le_one zero_le_one (fun z ↦ ?_)
  rw [half_norm_sq_gradient, half_norm_sq_gradient, Real.rpow_one, one_mul, norm_sub_rev z x]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg x])

/-- Non-vacuity witness for Lemma B.2 (`ema_abs_div_sqrt_add_eps_le`) under standard Adam
hyperparameters `(β₁, β₂, ε) = (9 / 10, 999 / 1000, 1 / 10 ^ 8)`. -/
theorem ema_abs_div_sqrt_add_eps_witness (n : ℕ) (g : ℕ → ℝ) :
    |(1 - (9 / 10 : ℝ)) * ∑ k ∈ Finset.range n, (9 / 10 : ℝ) ^ (n - 1 - k) * g k| /
      (Real.sqrt ((1 - (999 / 1000 : ℝ)) *
        ∑ k ∈ Finset.range n, (999 / 1000 : ℝ) ^ (n - 1 - k) * (g k) ^ 2) + 1 / 10 ^ 8) ≤
      (1 - (9 / 10 : ℝ)) /
        (Real.sqrt (1 - (999 / 1000 : ℝ)) * Real.sqrt (1 - (9 / 10 : ℝ) ^ 2 / (999 / 1000))) :=
  ema_abs_div_sqrt_add_eps_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity witness for Lemma B.3 (`integral_abs_sign_sub_sign_le`) on `MeasureSpace ℝ`
with Dirac probability measure `Measure.dirac (1 : ℝ)` and `C = 1`. -/
theorem integral_abs_sign_sub_sign_witness (Z : ℝ → ℝ) :
    ∫ ω, |Real.sign (Z ω) - Real.sign (1 : ℝ)| ∂(Measure.dirac (1 : ℝ)) ≤
      2 * (∫ ω, |Z ω - 1| ∂(Measure.dirac (1 : ℝ))) / |(1 : ℝ)| := by
  have hZm : AEStronglyMeasurable Z (Measure.dirac (1 : ℝ)) := by
    refine (aestronglyMeasurable_const (b := Z 1)).congr ?_
    have h1 : ∀ᵐ x ∂(Measure.dirac (1 : ℝ)), x = 1 := by
      rw [ae_iff, show {a : ℝ | ¬a = 1} = ({1} : Set ℝ)ᶜ from rfl,
        Measure.dirac_apply' _ (measurableSet_singleton 1).compl]
      simp
    filter_upwards [h1] with x hx
    rw [hx]
  exact integral_abs_sign_sub_sign_le one_ne_zero hZm (integrable_dirac (by norm_num))

/-- Non-vacuity witness for Lemma B.4 (`two_term_rpow_le_one` and `two_term_rpow_tightness`)
at `(a, b, α, β, x) = (1, 1, 1 / 2, 1, 4)`. -/
theorem two_term_rpow_witness :
    (1 : ℝ) / (4 : ℝ) ^ (1 / 2 : ℝ) + 1 / (4 : ℝ) ^ (1 : ℝ) ≤ 1 ∧
      (1 + (1 : ℝ) ^ ((1 / 2 : ℝ) / 1)) ^ (1 / (1 / 2 : ℝ)) / 2 ^ (1 / (1 / 2 : ℝ)) ≤
        max ((1 : ℝ) ^ (1 / (1 / 2 : ℝ))) ((1 : ℝ) ^ (1 / 1 : ℝ)) := by
  refine ⟨two_term_rpow_le_one zero_le_one zero_le_one (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), ?_⟩
  exact (two_term_rpow_tightness one_pos one_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).1

end NonVacuityWitnesses

end Papers.arxiv_2507_05966
