module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruhan Habib, "Simple Quantum Algorithm for
   Approximate $k$-Mismatch Problem", arXiv:2510.02399 (v1), https://arxiv.org/abs/2510.02399.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02399.QuantumCounting
public import Papers.arxiv_2510_02399.ReversibleGadgets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Bounded Hamming Distance Decider (Section 5.2, Theorem `thm:epsilon_k_distance`)

This module formalizes Algorithm 4 (`ApproxBoundedHammingDecider`; `main.tex:688-704`) and
Theorem `thm:epsilon_k_distance` (`main.tex:671-802`) of `arXiv:2510.02399` unconditionally
under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2510_02399.betaParam`, `alphaParam`, `countParam`: counting parameters
  $\beta = \sqrt{1 + 3\epsilon/2} - \sqrt{1 + \epsilon}$, $\alpha = 6\pi/\beta$, and
  $M = \lceil \alpha \sqrt{N / k} \rceil$ (`main.tex:715-719`).
- `Papers.arxiv_2510_02399.thresholdCheckCircuit`: $O(p)$-gate reversible comparator testing
  `countEstimate N (2^p) y < (1 + ε/2) * k` using symmetry and monotonicity of `sin²`.
- `Papers.arxiv_2510_02399.approxDeciderCore`: reusable counting-plus-threshold decider
  parameterized by a controlled mismatch phase oracle (shared with Algorithm 5).
- `Papers.arxiv_2510_02399.approxHammingDeciderCircuit`: Algorithm 4
  (`ApproxBoundedHammingDecider`) using coherent XOR oracles for `X` and `Y`.

## Main results

- `Papers.arxiv_2510_02399.betaParam_sq_add`: $\beta^2 + 2\beta\sqrt{1+\epsilon} = \epsilon/2$.
- `Papers.arxiv_2510_02399.inv_betaParam_le`: $\beta^{-1} \le 6\epsilon^{-1}$ for
  $\epsilon \in (0, 1]$.
- `Papers.arxiv_2510_02399.approxBoundedHammingDecider`: Theorem `thm:epsilon_k_distance`
  (`main.tex:671-684`), achieving error probability `< 1/10` (success `≥ 9/10`),
  `O(ε⁻¹ √(m/k))` oracle queries to `X` and `Y`, and `Õ(ε⁻¹ √(m/k))` circuit size.
-/

public section

namespace Papers.arxiv_2510_02399

open Cslib Cslib.Quantum Cslib.Circuits.Boolean Finset Real

/-! ### Algebraic parameter analysis (`main.tex:718-799`) -/

/-- The parameter `β = √(1 + 3ε/2) - √(1 + ε)` (`main.tex:718`). -/
noncomputable def betaParam (ε : ℝ) : ℝ :=
  Real.sqrt (1 + 3 * ε / 2) - Real.sqrt (1 + ε)

/-- The parameter `α = 6π / β` (`main.tex:719`). -/
noncomputable def alphaParam (ε : ℝ) : ℝ :=
  6 * π / betaParam ε

/-- Counting precision `M = ⌈α √(N / k)⌉` where `N = nextPow2 m` (`main.tex:715, 719`). -/
noncomputable def countParam (m k : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (alphaParam ε * Real.sqrt ((nextPow2 m : ℝ) / (k : ℝ)))

/-- For `ε > 0`, `betaParam ε > 0`. -/
theorem betaParam_pos {ε : ℝ} (hε : 0 < ε) : 0 < betaParam ε := by
  unfold betaParam
  have hlt : 1 + ε < 1 + 3 * ε / 2 := by linarith
  have hsq := Real.sqrt_lt_sqrt (by linarith) hlt
  linarith

/-- Exact algebraic identity `β² + 2β√(1 + ε) = ε / 2` (`main.tex:722`). -/
theorem betaParam_sq_add {ε : ℝ} (hε : 0 < ε) :
    betaParam ε ^ 2 + 2 * betaParam ε * Real.sqrt (1 + ε) = ε / 2 := by
  unfold betaParam
  have h1 : Real.sqrt (1 + 3 * ε / 2) ^ 2 = 1 + 3 * ε / 2 := Real.sq_sqrt (by linarith)
  have h2 : Real.sqrt (1 + ε) ^ 2 = 1 + ε := Real.sq_sqrt (by linarith)
  nlinarith

/-- Upper bound `β⁻¹ ≤ 6 ε⁻¹` for `ε ∈ (0, 1]` (`main.tex:778-798`). -/
theorem inv_betaParam_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (betaParam ε)⁻¹ ≤ 6 * ε⁻¹ := by
  have hβpos : 0 < betaParam ε := betaParam_pos hε0
  have hprod :
      (Real.sqrt (1 + 3 * ε / 2) + Real.sqrt (1 + ε)) * betaParam ε = ε / 2 := by
    unfold betaParam
    have h1 : Real.sqrt (1 + 3 * ε / 2) ^ 2 = 1 + 3 * ε / 2 := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt (1 + ε) ^ 2 = 1 + ε := Real.sq_sqrt (by linarith)
    nlinarith
  have hsum_le : Real.sqrt (1 + 3 * ε / 2) + Real.sqrt (1 + ε) ≤ 3 := by
    have h1 : Real.sqrt (1 + 3 * ε / 2) ≤ Real.sqrt (5 / 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (1 + ε) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt (by linarith)
    have hsq5 : Real.sqrt 5 ≤ 9 / 4 := by
      have : (Real.sqrt 5) ^ 2 ≤ (9 / 4 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 5]
    have h3 : Real.sqrt (5 / 2) + Real.sqrt 2 ≤ 3 := by
      have hsq : (Real.sqrt (5 / 2) + Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
        have ha : Real.sqrt (5 / 2) ^ 2 = 5 / 2 := Real.sq_sqrt (by norm_num)
        have hb : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hab : Real.sqrt (5 / 2) * Real.sqrt 2 = Real.sqrt 5 := by
          rw [← Real.sqrt_mul (by norm_num)]; norm_num
        nlinarith [ha, hb, hab, hsq5]
      nlinarith [Real.sqrt_nonneg (5 / 2), Real.sqrt_nonneg 2]
    linarith
  have hε6 : ε / 6 ≤ betaParam ε := by nlinarith
  rw [inv_le_iff_one_le_mul₀' hβpos]
  have : 6 * ε⁻¹ * (ε / 6) = 1 := by field_simp [hε0.ne']
  nlinarith [mul_le_mul_of_nonneg_left hε6 (by positivity : (0 : ℝ) ≤ 6 * ε⁻¹)]

/-- For `1 ≤ k` and `0 < ε`, `1 ≤ countParam m k ε`. -/
theorem one_le_countParam {m k : ℕ} {ε : ℝ} (hk : 1 ≤ k) (hε0 : 0 < ε) :
    1 ≤ countParam m k ε := by
  unfold countParam alphaParam
  have hβ := betaParam_pos hε0
  have hpi := Real.pi_pos
  have hN := nextPow2_pos m
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'

/-- Upper bound on `countParam m k ε` (`main.tex:770-776`):
`M ≤ 1 + 36π√2 · ε⁻¹ √(m/k)` for `1 ≤ m`, `1 ≤ k`, `ε ∈ (0, 1]`. -/
theorem countParam_le {m k : ℕ} {ε : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (countParam m k ε : ℝ) ≤
      1 + 36 * π * Real.sqrt 2 * ε⁻¹ * Real.sqrt ((m : ℝ) / (k : ℝ)) := by
  unfold countParam alphaParam
  have hβpos : 0 < betaParam ε := betaParam_pos hε0
  have hpi : 0 < π := Real.pi_pos
  have hceil : (Nat.ceil (6 * π / betaParam ε * Real.sqrt ((nextPow2 m : ℝ) / (k : ℝ))) : ℝ) ≤
      6 * π / betaParam ε * Real.sqrt ((nextPow2 m : ℝ) / (k : ℝ)) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hN2m : (nextPow2 m : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast nextPow2_le_two_mul hm
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsq : Real.sqrt ((nextPow2 m : ℝ) / (k : ℝ)) ≤
      Real.sqrt 2 * Real.sqrt ((m : ℝ) / (k : ℝ)) := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hN2m hkpos.le
  have hinv := inv_betaParam_le hε0 hε1
  have hdiv : 6 * π / betaParam ε ≤ 36 * π * ε⁻¹ := by
    rw [div_eq_mul_inv]
    calc 6 * π * (betaParam ε)⁻¹ ≤ 6 * π * (6 * ε⁻¹) := by gcongr
      _ = 36 * π * ε⁻¹ := by ring
  calc (Nat.ceil _ : ℝ)
      ≤ 6 * π / betaParam ε * Real.sqrt ((nextPow2 m : ℝ) / (k : ℝ)) + 1 := hceil
    _ ≤ (36 * π * ε⁻¹) * (Real.sqrt 2 * Real.sqrt ((m : ℝ) / (k : ℝ))) + 1 := by
        have h1 := mul_le_mul hdiv hsq (Real.sqrt_nonneg _) (by positivity)
        linarith
    _ = 1 + 36 * π * Real.sqrt 2 * ε⁻¹ * Real.sqrt ((m : ℝ) / (k : ℝ)) := by ring

/-- When `t ≤ k` and `t'` satisfies the `k_count = 6` counting error bound with
`M' ≥ countParam m k ε`, we have strictly `t' < (1 + ε / 2) * k` (`main.tex:736-746`). -/
theorem est_lt_threshold_of_le_k {m k M' t : ℕ} {ε t' : ℝ}
    (hk : 1 ≤ k) (hε : 0 < ε) (hM' : (countParam m k ε : ℝ) ≤ M')
    (ht : t ≤ k)
    (herr : |t' - (t : ℝ)| ≤
      2 * π * 6 * Real.sqrt ((t : ℝ) * ((nextPow2 m : ℝ) - (t : ℝ))) / (M' : ℝ) +
        π ^ 2 * 6 ^ 2 * (nextPow2 m : ℝ) / (M' : ℝ) ^ 2) :
    t' < (1 + ε / 2) * (k : ℝ) := by
  set N := nextPow2 m
  set β := betaParam ε
  set α := alphaParam ε
  have hβ : 0 < β := betaParam_pos hε
  have hpi : 0 < π := Real.pi_pos
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (nextPow2_pos m)
  have hα : 0 < α := div_pos (by positivity) hβ
  have hM_lb : α * Real.sqrt ((N : ℝ) / (k : ℝ)) ≤ M' :=
    (Nat.le_ceil _).trans hM'
  have hMpos : (0 : ℝ) < M' := lt_of_lt_of_le (by positivity) hM_lb
  have hsq_le : Real.sqrt ((t : ℝ) * ((N : ℝ) - (t : ℝ))) ≤ Real.sqrt ((t : ℝ) * (N : ℝ)) :=
    Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) t])
  have hterm1 :
      12 * π * Real.sqrt ((t : ℝ) * (N : ℝ)) / (M' : ℝ) ≤
        2 * β * Real.sqrt ((k : ℝ) * (t : ℝ)) := by
    have h1 : 12 * π * Real.sqrt ((t : ℝ) * (N : ℝ)) / (M' : ℝ) ≤
        12 * π * Real.sqrt ((t : ℝ) * (N : ℝ)) / (α * Real.sqrt ((N : ℝ) / (k : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hM_lb
    refine h1.trans_eq ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg t), Real.sqrt_div hNpos.le, Real.sqrt_mul hkpos.le]
    have hαeq : α = 6 * π / β := rfl
    rw [hαeq]
    have hsqN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    have hsqk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkpos).ne'
    field_simp [hβ.ne', hpi.ne', hsqN, hsqk]
    ring
  have hterm2 : 36 * π ^ 2 * (N : ℝ) / (M' : ℝ) ^ 2 ≤ β ^ 2 * (k : ℝ) := by
    have hM2 : α ^ 2 * ((N : ℝ) / (k : ℝ)) ≤ (M' : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hM_lb 2
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have h1 : 36 * π ^ 2 * (N : ℝ) / (M' : ℝ) ^ 2 ≤
        36 * π ^ 2 * (N : ℝ) / (α ^ 2 * ((N : ℝ) / (k : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hM2
    refine h1.trans_eq ?_
    have hαeq : α = 6 * π / β := rfl
    rw [hαeq]
    field_simp [hβ.ne', hpi.ne', hNpos.ne', hkpos.ne']
    ring
  have ht_r : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast ht
  have hsqkt : Real.sqrt ((k : ℝ) * (t : ℝ)) ≤ (k : ℝ) := by
    calc Real.sqrt ((k : ℝ) * (t : ℝ)) ≤ Real.sqrt ((k : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = k := Real.sqrt_sq hkpos.le
  have hsq1e : (1 : ℝ) < Real.sqrt (1 + ε) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + ε) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hupper : t' ≤ (t : ℝ) +
      12 * π * Real.sqrt ((t : ℝ) * (N : ℝ)) / (M' : ℝ) +
        36 * π ^ 2 * (N : ℝ) / (M' : ℝ) ^ 2 := by
    have hab := (abs_le.mp herr).2
    have h1 : 2 * π * 6 * Real.sqrt ((t : ℝ) * ((N : ℝ) - (t : ℝ))) / (M' : ℝ) ≤
        12 * π * Real.sqrt ((t : ℝ) * (N : ℝ)) / (M' : ℝ) := by
      rw [show 2 * π * 6 = 12 * π by ring]
      gcongr
    have h2 : π ^ 2 * 6 ^ 2 * (N : ℝ) / (M' : ℝ) ^ 2 = 36 * π ^ 2 * (N : ℝ) / (M' : ℝ) ^ 2 := by
      ring
    linarith
  have hβid := betaParam_sq_add hε
  have hbk_pos : 0 < 2 * β * (k : ℝ) := by positivity
  have hstrict : 2 * β * (k : ℝ) < 2 * β * Real.sqrt (1 + ε) * (k : ℝ) := by nlinarith
  nlinarith

/-- When `(1 + ε) * k < t` and `t'` satisfies the `k_count = 6` counting error bound with
`M' ≥ countParam m k ε`, we have strictly `(1 + ε / 2) * k < t'` (`main.tex:748-761`). -/
theorem threshold_lt_est_of_gt {m k M' t : ℕ} {ε t' : ℝ}
    (hk : 1 ≤ k) (hε : 0 < ε) (hM' : (countParam m k ε : ℝ) ≤ M')
    (ht : (1 + ε) * (k : ℝ) < (t : ℝ))
    (herr : |t' - (t : ℝ)| ≤
      2 * π * 6 * Real.sqrt ((t : ℝ) * ((nextPow2 m : ℝ) - (t : ℝ))) / (M' : ℝ) +
        π ^ 2 * 6 ^ 2 * (nextPow2 m : ℝ) / (M' : ℝ) ^ 2) :
    (1 + ε / 2) * (k : ℝ) < t' := by
  set N := nextPow2 m
  set β := betaParam ε
  set α := alphaParam ε
  have hβ : 0 < β := betaParam_pos hε
  have hpi : 0 < π := Real.pi_pos
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (nextPow2_pos m)
  have hα : 0 < α := div_pos (by positivity) hβ
  have hM_lb : α * Real.sqrt ((N : ℝ) / (k : ℝ)) ≤ M' := (Nat.le_ceil _).trans hM'
  have hMpos : (0 : ℝ) < M' := lt_of_lt_of_le (by positivity) hM_lb
  have hsq_le : Real.sqrt ((t : ℝ) * ((N : ℝ) - (t : ℝ))) ≤ Real.sqrt ((t : ℝ) * (N : ℝ)) :=
    Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) t])
  have hterm1 :
      12 * π * Real.sqrt ((t : ℝ) * (N : ℝ)) / (M' : ℝ) ≤
        2 * β * Real.sqrt ((k : ℝ) * (t : ℝ)) := by
    have h1 : 12 * π * Real.sqrt ((t : ℝ) * (N : ℝ)) / (M' : ℝ) ≤
        12 * π * Real.sqrt ((t : ℝ) * (N : ℝ)) / (α * Real.sqrt ((N : ℝ) / (k : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hM_lb
    refine h1.trans_eq ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg t), Real.sqrt_div hNpos.le, Real.sqrt_mul hkpos.le]
    have hαeq : α = 6 * π / β := rfl
    rw [hαeq]
    have hsqN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    have hsqk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkpos).ne'
    field_simp [hβ.ne', hpi.ne', hsqN, hsqk]
    ring
  have hterm2 : 36 * π ^ 2 * (N : ℝ) / (M' : ℝ) ^ 2 ≤ β ^ 2 * (k : ℝ) := by
    have hM2 : α ^ 2 * ((N : ℝ) / (k : ℝ)) ≤ (M' : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hM_lb 2
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have h1 : 36 * π ^ 2 * (N : ℝ) / (M' : ℝ) ^ 2 ≤
        36 * π ^ 2 * (N : ℝ) / (α ^ 2 * ((N : ℝ) / (k : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hM2
    refine h1.trans_eq ?_
    have hαeq : α = 6 * π / β := rfl
    rw [hαeq]
    field_simp [hβ.ne', hpi.ne', hNpos.ne', hkpos.ne']
    ring
  have hlower : (t : ℝ) -
      (2 * β * Real.sqrt ((k : ℝ) * (t : ℝ)) + β ^ 2 * (k : ℝ)) ≤ t' := by
    have hab := (abs_le.mp herr).1
    have h1 : 2 * π * 6 * Real.sqrt ((t : ℝ) * ((N : ℝ) - (t : ℝ))) / (M' : ℝ) ≤
        12 * π * Real.sqrt ((t : ℝ) * (N : ℝ)) / (M' : ℝ) := by
      rw [show 2 * π * 6 = 12 * π by ring]; gcongr
    have h2 : π ^ 2 * 6 ^ 2 * (N : ℝ) / (M' : ℝ) ^ 2 = 36 * π ^ 2 * (N : ℝ) / (M' : ℝ) ^ 2 := by
      ring
    linarith
  -- Monotonicity of `u ↦ u² - 2 β u` for `u > √(1 + ε) > β`
  set u := Real.sqrt ((t : ℝ) / (k : ℝ))
  set u₀ := Real.sqrt (1 + ε)
  have hu_gt : u₀ < u := Real.sqrt_lt_sqrt (by linarith) ((lt_div_iff₀ hkpos).mpr ht)
  have hu2 : u ^ 2 = (t : ℝ) / (k : ℝ) := Real.sq_sqrt (by positivity)
  have hu02 : u₀ ^ 2 = 1 + ε := Real.sq_sqrt (by linarith)
  have hβ_lt : β < u₀ := by
    have hsq1 : Real.sqrt (1 + 3 * ε / 2) < 2 * Real.sqrt (1 + ε) := by
      have : (1 + 3 * ε / 2 : ℝ) < (2 * Real.sqrt (1 + ε)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
      have hsq' := Real.sqrt_lt_sqrt (by linarith) this
      rwa [Real.sqrt_sq (by positivity)] at hsq'
    unfold β betaParam at *; linarith
  have hquad : u₀ ^ 2 - 2 * β * u₀ < u ^ 2 - 2 * β * u := by
    have hdiff : (u ^ 2 - 2 * β * u) - (u₀ ^ 2 - 2 * β * u₀) = (u - u₀) * (u + u₀ - 2 * β) := by
      ring
    have hpos1 : 0 < u - u₀ := by linarith
    have hpos2 : 0 < u + u₀ - 2 * β := by linarith
    nlinarith
  have hsq_kt : Real.sqrt ((k : ℝ) * (t : ℝ)) = (k : ℝ) * u := by
    rw [show u = Real.sqrt ((t : ℝ) / (k : ℝ)) from rfl, Real.sqrt_mul hkpos.le,
      Real.sqrt_div (Nat.cast_nonneg t)]
    field_simp [(Real.sqrt_pos.mpr hkpos).ne']
    rw [Real.sq_sqrt hkpos.le]; ring
  have ht_eq : (t : ℝ) = (k : ℝ) * u ^ 2 := by rw [hu2]; field_simp [hkpos.ne']
  have hβid := betaParam_sq_add hε
  nlinarith

/-! ### Exact reversible threshold test `countEstimate N (2^p) y < (1 + ε/2) * k` -/

/-- Monotonicity and symmetry characterization of `{y < 2^p | countEstimate N (2^p) y < thresh}`:
it is either all of `Fin (2^p)` or `{y | y < a ∨ 2^p - a < y}` for a single cutoff `a ≤ 2^p / 2`. -/
theorem countEstimate_lt_iff_interval (N p : ℕ) (hN : 0 < N) (thresh : ℝ) :
    (∀ y : Fin (2 ^ p), countEstimate N (2 ^ p) y < thresh) ∨
    ∃ a : ℕ, a ≤ 2 ^ p / 2 ∧
      ∀ y : Fin (2 ^ p),
        countEstimate N (2 ^ p) y < thresh ↔
          (y : ℕ) < a ∨ (0 < a ∧ 2 ^ p - a < (y : ℕ)) := by
  set M' := 2 ^ p
  have hM' : 0 < M' := Nat.pow_pos (by decide)
  have hM'r : (0 : ℝ) < M' := Nat.cast_pos.mpr hM'
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- Monotonicity of `countEstimate N M'` on `[0, M'/2]`
  have hmono : ∀ {y₁ y₂ : ℕ}, y₁ ≤ y₂ → y₂ ≤ M' / 2 →
      countEstimate N M' y₁ ≤ countEstimate N M' y₂ := by
    intro y₁ y₂ h12 h2
    simp only [countEstimate_eq_sin_sq]
    have hle1 : 0 ≤ π * (y₁ : ℝ) / M' := by positivity
    have hle2 : π * (y₂ : ℝ) / M' ≤ π / 2 := by
      rw [div_le_div_iff₀ hM'r (by norm_num)]
      have hy2 : 2 * (y₂ : ℝ) ≤ M' := by exact_mod_cast (by omega : 2 * y₂ ≤ M')
      nlinarith [Real.pi_pos]
    have harg : π * (y₁ : ℝ) / M' ≤ π * (y₂ : ℝ) / M' := by gcongr
    have hsin_nn : 0 ≤ Real.sin (π * (y₁ : ℝ) / M') :=
      Real.sin_nonneg_of_nonneg_of_le_pi hle1 (harg.trans (hle2.trans (by linarith [Real.pi_pos])))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hsin_nn
        (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hle1]) hle2 harg) 2)
      hNpos.le
  -- Symmetry `countEstimate N M' (M' - y) = countEstimate N M' y`
  have hsymm (y : ℕ) (hy : y ≤ M') : countEstimate N M' (M' - y) = countEstimate N M' y := by
    simp only [countEstimate_eq_sin_sq]
    congr 2
    have harg : π * ((M' - y : ℕ) : ℝ) / M' = π - π * (y : ℝ) / M' := by
      rw [Nat.cast_sub hy]; field_simp [hM'r.ne']
    rw [harg, Real.sin_pi_sub]
  by_cases hall : countEstimate N M' (M' / 2) < thresh
  · left
    intro y
    rcases le_or_gt (y : ℕ) (M' / 2) with hle | hgt
    · exact (hmono hle le_rfl).trans_lt hall
    · rw [← hsymm y y.isLt.le]
      exact (hmono (by omega : M' - y ≤ M' / 2) le_rfl).trans_lt hall
  · right
    classical
    let S := (range (M' / 2 + 1)).filter fun y ↦ countEstimate N M' y < thresh
    let a := S.card
    have hS_eq : S = range a := by
      -- Since `countEstimate` is monotone on `[0, M'/2]`,
      -- `S` is downward-closed inside `range (M'/2 + 1)`
      have hdown : ∀ {u v : ℕ}, u ≤ v → v ∈ S → u ∈ S := by
        intro u v huv hv
        have hv' := mem_filter.mp hv
        refine mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hv'.1; omega), ?_⟩
        exact (hmono huv (by have := mem_range.mp hv'.1; omega)).trans_lt hv'.2
      have hsub : ∀ u ∈ S, u < a := by
        intro u hu
        have hinc : range (u + 1) ⊆ S := fun w hw ↦ hdown (Nat.lt_succ_iff.mp (mem_range.mp hw)) hu
        have hc := card_le_card hinc
        rw [card_range] at hc
        omega
      refine eq_of_subset_of_card_le (fun u hu ↦ mem_range.mpr (hsub u hu)) ?_
      rw [card_range]
    have ha_le : a ≤ M' / 2 := by
      have hnot : M' / 2 ∉ S := by simp [S, hall]
      rw [hS_eq, mem_range] at hnot
      omega
    refine ⟨a, ha_le, fun y ↦ ?_⟩
    have hlow (z : ℕ) (hz : z ≤ M' / 2) : countEstimate N M' z < thresh ↔ z < a := by
      have hmem : z ∈ S ↔ z < a := by rw [hS_eq, mem_range]
      simpa [S, show z < M' / 2 + 1 by omega] using hmem
    rcases le_or_gt (y : ℕ) (M' / 2) with hle | hgt
    · rw [hlow y hle]
      constructor
      · exact Or.inl
      · rintro (h | ⟨ha0, hhi⟩)
        · exact h
        · omega
    · rw [← hsymm y y.isLt.le, hlow (M' - y) (by omega)]
      constructor
      · intro h; right; exact ⟨by omega, by omega⟩
      · rintro (h | ⟨ha0, hhi⟩) <;> omega

/-- Ancilla width required by `thresholdCheckCircuit p`:
`p` scratch bits + `(leCircuit p).size + 1` comparator ancillas + `2` indicator bits. -/
@[expose] def threshAncWidth (p : ℕ) : ℕ :=
  p + ((leCircuit p).size + 1) + 2

/-- Expanded sum formula for `threshAncWidth`. -/
theorem threshAncWidth_eq_add (p : ℕ) :
    threshAncWidth p = p + ((leCircuit p).size + 1) + 2 := rfl

private theorem ne_trans {α β γ : Type*} {e : α ↪ β} {f : β ↪ γ} {x : γ} {i : α}
    (h : x ≠ f (e i)) : x ≠ (e.trans f) i := h

/-- Elementary reversible circuit on `(regK : Fin p, outBit, anc)` XORing
`decide (countEstimate N (2^p) (equivFin p (x ∘ regK)) < thresh)` into `outBit`, using
at most `64 * p + 25` elementary gates. -/
noncomputable def thresholdCheckCircuit {p W : ℕ} (N : ℕ) (thresh : ℝ)
    (regK : Fin p ↪ Fin W) (outBit : Fin W) (anc : Fin (threshAncWidth p) ↪ Fin W)
    (hKA : ∀ i j, regK i ≠ anc j) (hOA : ∀ j, outBit ≠ anc j) : Circuit W :=
  if hN : N = 0 then
    if 0 < thresh then [placeNot outBit] else []
  else
    let spec := countEstimate_lt_iff_interval N p (Nat.pos_of_ne_zero hN) thresh
    by
      classical
      exact if hAll : ∀ y : Fin (2 ^ p), countEstimate N (2 ^ p) y < thresh then
        [placeNot outBit]
      else
        let a := Classical.choose (spec.resolve_left hAll)
        if ha0 : a = 0 then []
        else
          let eConst : Fin p ↪ Fin W :=
            (blockEmb 0 (by unfold threshAncWidth; omega)).trans anc
          let eCmpAnc : Fin ((leCircuit p).size + 1) ↪ Fin W :=
            (blockEmb p (by unfold threshAncWidth; omega)).trans anc
          let b1 : Fin W := anc ⟨p + ((leCircuit p).size + 1), by unfold threshAncWidth; omega⟩
          let b2 : Fin W := anc ⟨p + ((leCircuit p).size + 1) + 1, by unfold threshAncWidth; omega⟩
          have hIC (i j : Fin p) : regK i ≠ eConst j := ne_trans (hKA i _)
          have hIA (i : Fin p) (j : Fin ((leCircuit p).size + 1)) : regK i ≠ eCmpAnc j :=
            ne_trans (hKA i _)
          have hCA (i : Fin p) (j : Fin ((leCircuit p).size + 1)) : eConst i ≠ eCmpAnc j := by
            intro h; have := congrArg Fin.val (anc.injective h)
            dsimp only [eConst, eCmpAnc, Function.Embedding.trans_apply, blockEmb_apply_val] at this
            omega
          have hIb1 (i : Fin p) : regK i ≠ b1 := hKA i _
          have hCb1 (i : Fin p) : eConst i ≠ b1 := by
            intro h; have := congrArg Fin.val (anc.injective h)
            dsimp only [eConst, b1, Function.Embedding.trans_apply, blockEmb_apply_val] at this
            omega
          have hb1A (j : Fin ((leCircuit p).size + 1)) : b1 ≠ eCmpAnc j := by
            intro h; have := congrArg Fin.val (anc.injective h)
            dsimp only [b1, eCmpAnc, Function.Embedding.trans_apply, blockEmb_apply_val] at this
            omega
          have hIb2 (i : Fin p) : regK i ≠ b2 := hKA i _
          have hCb2 (i : Fin p) : eConst i ≠ b2 := by
            intro h; have := congrArg Fin.val (anc.injective h)
            dsimp only [eConst, b2, Function.Embedding.trans_apply, blockEmb_apply_val] at this
            omega
          have hb2A (j : Fin ((leCircuit p).size + 1)) : b2 ≠ eCmpAnc j := by
            intro h; have := congrArg Fin.val (anc.injective h)
            dsimp only [b2, eCmpAnc, Function.Embedding.trans_apply, blockEmb_apply_val] at this
            omega
          have hb12 : b1 ≠ b2 := by
            intro h; have := congrArg Fin.val (anc.injective h)
            dsimp only [b1, b2] at this; omega
          have hb1O : b1 ≠ outBit := (hOA _).symm
          have hb2O : b2 ≠ outBit := (hOA _).symm
          -- Compute `b1 := (y < a)` and `b2 := (y < 2^p - a + 1)`.
          -- We want `y < a ∨ 2^p - a < y`, which is `b1 ∨ ¬b2 = ¬(¬b1 ∧ b2)`!
          let c1 := ltConstCircuit a regK eConst b1 eCmpAnc hIC hIb1 hCb1 hIA hCA hb1A
          let c2 := ltConstCircuit (2 ^ p - a + 1) regK eConst b2 eCmpAnc hIC hIb2 hCb2 hIA hCA hb2A
          c1 ++ c2 ++
            [placeNot b1, placeToffoli hb12 hb1O hb2O, placeNot b1, placeNot outBit] ++
            c2 ++ c1

/-- Gate count bound for `thresholdCheckCircuit`: at most `128 * p + 32` elementary gates. -/
theorem length_thresholdCheckCircuit_le {p W : ℕ} (N : ℕ) (thresh : ℝ)
    (regK : Fin p ↪ Fin W) (outBit : Fin W) (anc : Fin (threshAncWidth p) ↪ Fin W)
    (hKA : ∀ i j, regK i ≠ anc j) (hOA : ∀ j, outBit ≠ anc j) :
    (thresholdCheckCircuit N thresh regK outBit anc hKA hOA).length ≤ 128 * p + 32 := by
  classical
  unfold thresholdCheckCircuit
  split_ifs
  · simp
  · simp
  · simp
  · dsimp only []
    split_ifs with ha0
    · simp
    · simp only [List.length_append, List.length_cons, List.length_nil]
      refine (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add_right
            (Nat.add_le_add
              (length_ltConstCircuit_le _ _ _ _ _ _ _ _ _ _ _)
              (length_ltConstCircuit_le _ _ _ _ _ _ _ _ _ _ _)) _)
          (length_ltConstCircuit_le _ _ _ _ _ _ _ _ _ _ _))
        (length_ltConstCircuit_le _ _ _ _ _ _ _ _ _ _ _)).trans ?_
      omega

/-- Every gate in `thresholdCheckCircuit` belongs to `ElementaryGateSet`. -/
theorem isOver_thresholdCheckCircuit {p W : ℕ} (N : ℕ) (thresh : ℝ)
    (regK : Fin p ↪ Fin W) (outBit : Fin W) (anc : Fin (threshAncWidth p) ↪ Fin W)
    (hKA : ∀ i j, regK i ≠ anc j) (hOA : ∀ j, outBit ≠ anc j) :
    (thresholdCheckCircuit N thresh regK outBit anc hKA hOA).IsOver ElementaryGateSet := by
  classical
  unfold thresholdCheckCircuit
  split_ifs
  · intro g hg; simp only [List.mem_singleton] at hg; rw [hg]; exact IsElementaryGate.not
  · intro _ hg; simp at hg
  · intro g hg; simp only [List.mem_singleton] at hg; rw [hg]; exact IsElementaryGate.not
  · dsimp only []
    split_ifs
    · intro _ hg; simp at hg
    · rw [isOver_append, isOver_append, isOver_append, isOver_append]
      refine ⟨⟨⟨⟨isOver_ltConstCircuit _ _ _ _ _ _ _ _ _ _ _,
        isOver_ltConstCircuit _ _ _ _ _ _ _ _ _ _ _⟩, ?_⟩,
        isOver_ltConstCircuit _ _ _ _ _ _ _ _ _ _ _⟩,
        isOver_ltConstCircuit _ _ _ _ _ _ _ _ _ _ _⟩
      intro g hg
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact IsElementaryGate.not
      · exact IsElementaryGate.toffoli
      · exact IsElementaryGate.not
      · exact IsElementaryGate.not

/-- Exact ket action of `thresholdCheckCircuit`: XORs
`decide (countEstimate N (2^p) (equivFin p (x ∘ regK)) < thresh)` into `outBit`, restoring all
ancillas `anc` to `false`. -/
theorem eval_thresholdCheckCircuit_ket {p W : ℕ} (N : ℕ) (thresh : ℝ)
    (regK : Fin p ↪ Fin W) (outBit : Fin W) (anc : Fin (threshAncWidth p) ↪ Fin W)
    (hKO : ∀ i, regK i ≠ outBit) (hKA : ∀ i j, regK i ≠ anc j)
    (hOA : ∀ j, outBit ≠ anc j) {x : Fin W → Bool} (hanc : ∀ j, x (anc j) = false) :
    Circuit.eval (thresholdCheckCircuit N thresh regK outBit anc hKA hOA) (ket x) =
      ket (Function.update x outBit
        (x outBit ^^
          decide (countEstimate N (2 ^ p) (BitString.equivFin p (x ∘ regK)) < thresh))) := by
  classical
  unfold thresholdCheckCircuit
  split_ifs with hN hpos hAll
  · subst hN
    simp [countEstimate_eq_sin_sq, hpos, eval_placeNot_ket]
  · subst hN
    simp [countEstimate_eq_sin_sq, hpos]
  · simp [hAll, eval_placeNot_ket]
  · dsimp only []
    split_ifs with ha0
    · have hspec := Classical.choose_spec
        ((countEstimate_lt_iff_interval N p (Nat.pos_of_ne_zero hN) thresh).resolve_left hAll)
      have hiff := hspec.2 (BitString.equivFin p (x ∘ regK))
      simp only [ha0, Nat.not_lt_zero, lt_self_iff_false, false_and, or_false, iff_false] at hiff
      simp [hiff]
    · set a := Classical.choose
        ((countEstimate_lt_iff_interval N p (Nat.pos_of_ne_zero hN) thresh).resolve_left hAll)
      have hspec := Classical.choose_spec
        ((countEstimate_lt_iff_interval N p (Nat.pos_of_ne_zero hN) thresh).resolve_left hAll)
      let eConst : Fin p ↪ Fin W := (blockEmb 0 (by unfold threshAncWidth; omega)).trans anc
      let eCmpAnc : Fin ((leCircuit p).size + 1) ↪ Fin W :=
        (blockEmb p (by unfold threshAncWidth; omega)).trans anc
      let b1 : Fin W := anc ⟨p + ((leCircuit p).size + 1), by unfold threshAncWidth; omega⟩
      let b2 : Fin W := anc ⟨p + ((leCircuit p).size + 1) + 1, by unfold threshAncWidth; omega⟩
      have hCb1 (i : Fin p) : eConst i ≠ b1 := by
        intro h; have := congrArg Fin.val (anc.injective h)
        dsimp only [eConst, b1, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega
      have hCb2 (i : Fin p) : eConst i ≠ b2 := by
        intro h; have := congrArg Fin.val (anc.injective h)
        dsimp only [eConst, b2, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega
      have hb1A (j : Fin ((leCircuit p).size + 1)) : b1 ≠ eCmpAnc j := by
        intro h; have := congrArg Fin.val (anc.injective h)
        dsimp only [b1, eCmpAnc, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega
      have hb2A (j : Fin ((leCircuit p).size + 1)) : b2 ≠ eCmpAnc j := by
        intro h; have := congrArg Fin.val (anc.injective h)
        dsimp only [b2, eCmpAnc, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega
      have hb12 : b1 ≠ b2 := by
        intro h; have := congrArg Fin.val (anc.injective h)
        dsimp only [b1, b2] at this; omega
      have hb1O : b1 ≠ outBit := (hOA _).symm
      have hb2O : b2 ≠ outBit := (hOA _).symm
      set v1 : Bool := decide ((BitString.equivFin p (x ∘ regK) : ℕ) < a)
      set v2 : Bool := decide ((BitString.equivFin p (x ∘ regK) : ℕ) < 2 ^ p - a + 1)
      have hcomp_upd (z : Fin W → Bool) (w0 : Fin W) (hw : ∀ i, regK i ≠ w0) (val : Bool) :
          Function.update z w0 val ∘ regK = z ∘ regK := by
        ext i; simp [Function.update_of_ne (hw i)]
      -- Trace all 5 stages explicitly
      rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append]
      rw [show (ltConstCircuit a regK ((blockEmb 0 _).trans anc)
          (anc ⟨p + ((leCircuit p).size + 1), _⟩) ((blockEmb p _).trans anc)
          _ _ _ _ _ _).eval (ket x) =
          ket (Function.update x b1 (x b1 ^^ v1)) from
        eval_ltConstCircuit_ket a regK eConst b1 eCmpAnc _ _ _ _ _ _
          (fun i ↦ hanc _) (fun i ↦ hanc _)]
      simp only [b1, hanc _, Bool.false_xor]
      rw [show (ltConstCircuit (2 ^ p - a + 1) regK ((blockEmb 0 _).trans anc)
          (anc ⟨p + ((leCircuit p).size + 1) + 1, _⟩) ((blockEmb p _).trans anc)
          _ _ _ _ _ _).eval (ket (Function.update x b1 v1)) =
          ket (Function.update (Function.update x b1 v1) b2
            (Function.update x b1 v1 b2 ^^
              decide ((BitString.equivFin p (Function.update x b1 v1 ∘ regK) : ℕ) <
                2 ^ p - a + 1))) from
        eval_ltConstCircuit_ket (2 ^ p - a + 1) regK eConst b2 eCmpAnc _ _ _ _ _ _
          (fun i ↦ by rw [Function.update_of_ne (hCb1 i)]; exact hanc _)
          (fun i ↦ by rw [Function.update_of_ne (hb1A i).symm]; exact hanc _),
        Function.update_of_ne hb12.symm, hanc _, Bool.false_xor,
        hcomp_upd x b1 (fun i ↦ hKA i _) v1]
      -- Simplify the 4-gate middle block
      have hmid_val :
          (!(x outBit ^^ (!v1 && v2))) =
          (x outBit ^^
            decide (countEstimate N (2 ^ p) (BitString.equivFin p (x ∘ regK)) < thresh)) := by
        have hiff := hspec.2 (BitString.equivFin p (x ∘ regK))
        have hha : 0 < a := Nat.pos_of_ne_zero ha0
        have heqv : (countEstimate N (2 ^ p) (BitString.equivFin p (x ∘ regK)) < thresh) ↔
            ((BitString.equivFin p (x ∘ regK) : ℕ) < a ∨
              ¬((BitString.equivFin p (x ∘ regK) : ℕ) < 2 ^ p - a + 1)) := by
          rw [hiff]
          have hlt2 : (BitString.equivFin p (x ∘ regK) : ℕ) < 2 ^ p := (BitString.equivFin p _).isLt
          omega
        rw [decide_eq_decide.mpr heqv]
        change (!(x outBit ^^ (!v1 && v2))) = (x outBit ^^ (v1 || !v2))
        cases x outBit <;> cases v1 <;> cases v2 <;> rfl
      let xMid := Function.update (Function.update (Function.update x b1 v1) b2 v2) outBit
        (x outBit ^^ decide (countEstimate N (2 ^ p) (BitString.equivFin p (x ∘ regK)) < thresh))
      have hmid_eq :
          Circuit.eval [placeNot b1, placeToffoli hb12 hb1O hb2O, placeNot b1, placeNot outBit]
            (ket (Function.update (Function.update x b1 v1) b2 v2)) = ket xMid := by
        simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeNot_ket, eval_placeToffoli_ket]
        congr 1; ext j
        by_cases hjo : j = outBit
        · subst hjo
          simp only [xMid, Function.update_self, Function.update_of_ne hb1O.symm,
            Function.update_of_ne hb2O.symm, Function.update_of_ne hb12,
            Function.update_of_ne hb12.symm]
          exact hmid_val
        · rw [Function.update_of_ne hjo]
          by_cases hjb1 : j = b1
          · subst hjb1
            simp [xMid, Function.update_of_ne hb1O, Function.update_of_ne hb12,
              Function.update_of_ne hb12.symm]
          · rw [Function.update_of_ne hjb1, Function.update_of_ne hjo, Function.update_of_ne hjb1]
            simp [xMid, Function.update_of_ne hjo]
      rw [hmid_eq]
      have hxMid_const (i : Fin p) : xMid (eConst i) = false := by
        dsimp only [xMid]
        rw [Function.update_of_ne (ne_trans (hOA _)).symm, Function.update_of_ne (hCb2 i),
          Function.update_of_ne (hCb1 i)]
        exact hanc _
      have hxMid_anc (i : Fin ((leCircuit p).size + 1)) : xMid (eCmpAnc i) = false := by
        dsimp only [xMid]
        rw [Function.update_of_ne (ne_trans (hOA _)).symm, Function.update_of_ne (hb2A i).symm,
          Function.update_of_ne (hb1A i).symm]
        exact hanc _
      have hxMid_comp : xMid ∘ regK = x ∘ regK := by
        ext i; dsimp only [Function.comp_apply, xMid]
        rw [Function.update_of_ne (hKO i), Function.update_of_ne (hKA i _),
          Function.update_of_ne (hKA i _)]
      rw [show (ltConstCircuit (2 ^ p - a + 1) regK ((blockEmb 0 _).trans anc)
          (anc ⟨p + ((leCircuit p).size + 1) + 1, _⟩) ((blockEmb p _).trans anc)
          _ _ _ _ _ _).eval (ket xMid) =
          ket (Function.update xMid b2 (xMid b2 ^^
            decide ((BitString.equivFin p (xMid ∘ regK) : ℕ) < 2 ^ p - a + 1))) from
        eval_ltConstCircuit_ket (2 ^ p - a + 1) regK eConst b2 eCmpAnc _ _ _ _ _ _
          hxMid_const hxMid_anc, hxMid_comp]
      have hxMid2_const (i : Fin p) :
          Function.update xMid b2 (xMid b2 ^^ v2) (eConst i) = false := by
        rw [Function.update_of_ne (hCb2 i)]; exact hxMid_const i
      have hxMid2_anc (i : Fin ((leCircuit p).size + 1)) :
          Function.update xMid b2 (xMid b2 ^^ v2) (eCmpAnc i) = false := by
        rw [Function.update_of_ne (hb2A i).symm]; exact hxMid_anc i
      have hxMid2_comp : Function.update xMid b2 (xMid b2 ^^ v2) ∘ regK = x ∘ regK := by
        rw [hcomp_upd _ b2 (fun i ↦ hKA i _), hxMid_comp]
      rw [show (ltConstCircuit a regK ((blockEmb 0 _).trans anc)
          (anc ⟨p + ((leCircuit p).size + 1), _⟩) ((blockEmb p _).trans anc)
          _ _ _ _ _ _).eval (ket (Function.update xMid b2 (xMid b2 ^^ v2))) =
          ket (Function.update (Function.update xMid b2 (xMid b2 ^^ v2)) b1
            (Function.update xMid b2 (xMid b2 ^^ v2) b1 ^^
              decide ((BitString.equivFin p
                (Function.update xMid b2 (xMid b2 ^^ v2) ∘ regK) : ℕ) < a))) from
        eval_ltConstCircuit_ket a regK eConst b1 eCmpAnc _ _ _ _ _ _
          hxMid2_const hxMid2_anc, hxMid2_comp]
      congr 1; ext j
      by_cases hjb1 : j = b1
      · subst hjb1
        rw [Function.update_self, Function.update_of_ne hb12, Function.update_of_ne hb1O]
        dsimp only [xMid]
        rw [Function.update_of_ne hb1O, Function.update_of_ne hb12, Function.update_self,
          show decide ((BitString.equivFin p (x ∘ regK) : ℕ) < a) = v1 from rfl, Bool.xor_self]
        exact (hanc _).symm
      · rw [Function.update_of_ne hjb1]
        by_cases hjb2 : j = b2
        · subst hjb2
          rw [Function.update_self, Function.update_of_ne hb2O]
          dsimp only [xMid]
          rw [Function.update_of_ne hb2O, Function.update_self, Bool.xor_self]
          exact (hanc _).symm
        · rw [Function.update_of_ne hjb2]
          by_cases hjo : j = outBit
          · subst hjo; simp [xMid]
          · simp [xMid, Function.update_of_ne hjo, Function.update_of_ne hjb2,
              Function.update_of_ne hjb1]

/-! ### Reusable counting-plus-threshold decider core (`approxDeciderCore`) -/

/-- Phase-register width for `ApproxBoundedHammingDecider(m, k, ε)`. -/
@[expose] noncomputable def deciderPhaseBits (m k : ℕ) (ε : ℝ) : ℕ :=
  nextPow2Exp (countParam m k ε)

/-- Total qubit width of `approxDeciderCore` (`1` output bit + `countWidth` + `threshAncWidth`). -/
@[expose] noncomputable def deciderCoreWidth (m k ancF : ℕ) (ε : ℝ) : ℕ :=
  1 + countWidth (deciderPhaseBits m k ε) (nextPow2Exp m) ancF +
    threshAncWidth (deciderPhaseBits m k ε)

/-- Expanded sum formula for `deciderCoreWidth`. -/
theorem deciderCoreWidth_eq_add (m k ancF : ℕ) (ε : ℝ) :
    deciderCoreWidth m k ancF ε =
      1 + countWidth (deciderPhaseBits m k ε) (nextPow2Exp m) ancF +
        threshAncWidth (deciderPhaseBits m k ε) := rfl

/-- Output bit of `approxDeciderCore` (wire `0`). -/
@[expose] def deciderCoreOutBit (m k ancF : ℕ) (ε : ℝ) : Fin (deciderCoreWidth m k ancF ε) :=
  ⟨0, by unfold deciderCoreWidth; omega⟩

/-- The wire index of `deciderCoreOutBit` is `0`. -/
theorem deciderCoreOutBit_val (m k ancF : ℕ) (ε : ℝ) :
    (deciderCoreOutBit m k ancF ε).val = 0 := rfl

/-- Reusable decider core: if `m ≤ k`, returns `[placeNot outBit]`; otherwise runs
`countCircuit ctrlSfAt` followed by `thresholdCheckCircuit` testing
`countEstimate (nextPow2 m) (2^p) y < (1 + ε/2) * k` onto wire `0`. -/
noncomputable def approxDeciderCore (m k ancF : ℕ) (ε : ℝ)
    (ctrlSfAt : Fin (deciderPhaseBits m k ε) →
      Circuit (countWidth (deciderPhaseBits m k ε) (nextPow2Exp m) ancF)) :
    Circuit (deciderCoreWidth m k ancF ε) :=
  if m ≤ k then [placeNot (deciderCoreOutBit m k ancF ε)]
  else
    let p := deciderPhaseBits m k ε
    let nIdx := nextPow2Exp m
    let W := deciderCoreWidth m k ancF ε
    let eCnt : Fin (countWidth p nIdx ancF) ↪ Fin W :=
      blockEmb 1 (by dsimp only [p, nIdx, W]; unfold deciderCoreWidth; omega)
    let eThreshAnc : Fin (threshAncWidth p) ↪ Fin W :=
      blockEmb (1 + countWidth p nIdx ancF)
        (by dsimp only [p, nIdx, W]; unfold deciderCoreWidth; omega)
    let regK : Fin p ↪ Fin W := (trialRegK p nIdx ancF).trans eCnt
    (countCircuit ctrlSfAt).mapWires eCnt ++
      thresholdCheckCircuit (nextPow2 m) ((1 + ε / 2) * (k : ℝ)) regK
        (deciderCoreOutBit m k ancF ε) eThreshAnc
        (fun i j h ↦ by
          have hi : i.val < countWidth p nIdx ancF := by
            rw [countWidth_eq_trialWidth, trialWidth_eq_add]; omega
          have := congrArg Fin.val h
          simp [regK, eCnt, eThreshAnc] at this; omega)
        (fun j h ↦ by
          have := congrArg Fin.val h
          simp [deciderCoreOutBit, eThreshAnc] at this; omega)

/-- Accuracy theorem for `approxDeciderCore`:
if `f` has `t = |f⁻¹(1)| ≤ m`, then `approxDeciderCore` outputs `true` with probability `≥ 9/10`
when `t ≤ k`, and outputs `false` with probability `≥ 9/10` when `(1 + ε) * k < t`. -/
theorem approxDeciderCore_spec {m k ancF : ℕ} {ε : ℝ} (hk : 1 ≤ k) (hε : 0 < ε)
    (f : (Fin (nextPow2Exp m) → Bool) → Bool)
    (ht_le_m : (goodSet f).card ≤ m)
    (ctrlSfAt : Fin (deciderPhaseBits m k ε) →
      Circuit (countWidth (deciderPhaseBits m k ε) (nextPow2Exp m) ancF))
    (hSf : ∀ (r : Fin (deciderPhaseBits m k ε))
        (j : Fin (deciderPhaseBits m k ε) → Bool) (z : Fin (nextPow2Exp m) → Bool),
      Circuit.eval (ctrlSfAt r)
        (ket (glue (trialRegA (deciderPhaseBits m k ε) (nextPow2Exp m) ancF) z
          (glue (trialRegK (deciderPhaseBits m k ε) (nextPow2Exp m) ancF) j
            (zeroBits (countWidth (deciderPhaseBits m k ε) (nextPow2Exp m) ancF))))) =
      (if j r && f z then (-1 : ℂ) else 1) •
        ket (glue (trialRegA (deciderPhaseBits m k ε) (nextPow2Exp m) ancF) z
          (glue (trialRegK (deciderPhaseBits m k ε) (nextPow2Exp m) ancF) j
            (zeroBits (countWidth (deciderPhaseBits m k ε) (nextPow2Exp m) ancF))))) :
    let C := approxDeciderCore m k ancF ε ctrlSfAt
    let W := deciderCoreWidth m k ancF ε
    let t := (goodSet f).card
    (t ≤ k →
      9 / 10 ≤ measureProb (Circuit.run C (zeroBits W))
        (univ.filter fun w ↦ w (deciderCoreOutBit m k ancF ε) = true)) ∧
    ((1 + ε) * (k : ℝ) < (t : ℝ) →
      9 / 10 ≤ measureProb (Circuit.run C (zeroBits W))
        (univ.filter fun w ↦ w (deciderCoreOutBit m k ancF ε) = false)) := by
  intro C W t
  by_cases hmk : m ≤ k
  · have hC : C = [placeNot (deciderCoreOutBit m k ancF ε)] := by
      simp [C, approxDeciderCore, hmk]
    refine ⟨fun _ ↦ ?_, fun hgt ↦ ?_⟩
    · rw [hC, Circuit.run, Circuit.eval_cons, Circuit.eval_nil, eval_placeNot_ket, measureProb_ket]
      simp; norm_num
    · exfalso
      have ht1 : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast ht_le_m.trans hmk
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      nlinarith
  · let p := deciderPhaseBits m k ε
    let nIdx := nextPow2Exp m
    let eCnt : Fin (countWidth p nIdx ancF) ↪ Fin W :=
      blockEmb 1 (by dsimp only [p, nIdx, W]; unfold deciderCoreWidth; omega)
    let eThreshAnc : Fin (threshAncWidth p) ↪ Fin W :=
      blockEmb (1 + countWidth p nIdx ancF)
        (by dsimp only [p, nIdx, W]; unfold deciderCoreWidth; omega)
    let regK : Fin p ↪ Fin W := (trialRegK p nIdx ancF).trans eCnt
    let cntC := countCircuit ctrlSfAt
    let thC := thresholdCheckCircuit (nextPow2 m) ((1 + ε / 2) * (k : ℝ)) regK
      (deciderCoreOutBit m k ancF ε) eThreshAnc
      (fun i j h ↦ by
        have hi : i.val < countWidth p nIdx ancF := by
          rw [countWidth_eq_trialWidth, trialWidth_eq_add]; omega
        have := congrArg Fin.val h
        simp [regK, eCnt, eThreshAnc] at this; omega)
      (fun j h ↦ by
        have := congrArg Fin.val h
        simp [deciderCoreOutBit, eThreshAnc] at this; omega)
    have hC : C = cntC.mapWires eCnt ++ thC := by
      unfold C approxDeciderCore
      simp only [hmk, ↓reduceIte]; rfl
    have hrun : Circuit.run C (zeroBits W) =
        Circuit.eval thC (embedKet eCnt (zeroBits W)
          (Circuit.run cntC (zeroBits (countWidth p nIdx ancF)))) := by
      rw [hC, Circuit.run, Circuit.eval_append, eval_mapWires_ket]
      rfl
    -- Transfer probabilities from `cntC` through `thC` using `measureProb_map_sum_orthonormal`
    have horth : Orthonormal ℂ (fun z : Fin (countWidth p nIdx ancF) → Bool ↦
        ket (glue eCnt z (zeroBits W))) := by
      rw [orthonormal_iff_ite]; intro z₁ z₂
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        sum_eq_single (glue eCnt z₁ (zeroBits W))]
      · simp only [Pi.star_apply, ket_apply, ↓reduceIte, star_one, mul_one]
        by_cases h : z₁ = z₂
        · subst h; simp
        · have hne : glue eCnt z₁ (zeroBits W) ≠ glue eCnt z₂ (zeroBits W) := fun hg ↦
            h (by rw [← glue_comp eCnt z₁ (zeroBits W), ← glue_comp eCnt z₂ (zeroBits W), hg])
          simp [h, hne]
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (mem_univ _) h
    have hKO_regK : ∀ i : Fin p, regK i ≠ deciderCoreOutBit m k ancF ε := fun i h ↦ by
      have := congrArg Fin.val h; simp [regK, eCnt, deciderCoreOutBit] at this
    have hth_prob (b : Bool) :
        measureProb (Circuit.run C (zeroBits W))
          (univ.filter fun w ↦ w (deciderCoreOutBit m k ancF ε) = b) =
        measureProb (Circuit.run cntC (zeroBits (countWidth p nIdx ancF)))
          (univ.filter fun z ↦
            decide (countEstimate (nextPow2 m) (2 ^ p)
              (BitString.equivFin p (z ∘ trialRegK p nIdx ancF)) < (1 + ε / 2) * (k : ℝ)) = b) := by
      rw [hrun, embedKet_eq_sum]
      change measureProb ((Circuit.eval thC).toLinearIsometry _) _ = _
      have hbranch (z : Fin (countWidth p nIdx ancF) → Bool) :
          measureProb ((Circuit.eval thC).toLinearIsometry (ket (glue eCnt z (zeroBits W))))
            (univ.filter fun w ↦ w (deciderCoreOutBit m k ancF ε) = b) =
          if decide (countEstimate (nextPow2 m) (2 ^ p)
              (BitString.equivFin p (z ∘ trialRegK p nIdx ancF)) < (1 + ε / 2) * (k : ℝ)) = b
          then 1 else 0 := by
        have hanc : ∀ j, glue eCnt z (zeroBits W) (eThreshAnc j) = false := fun j ↦
          glue_of_not eCnt z (zeroBits W) fun i h ↦ by
            have := congrArg Fin.val h; simp [eCnt, eThreshAnc] at this; omega
        have hout0 : glue eCnt z (zeroBits W) (deciderCoreOutBit m k ancF ε) = false :=
          glue_of_not eCnt z (zeroBits W) fun i h ↦ by
            have := congrArg Fin.val h; simp [eCnt, deciderCoreOutBit] at this
        have hcomp : glue eCnt z (zeroBits W) ∘ regK = z ∘ trialRegK p nIdx ancF := by
          ext i; exact glue_apply_emb eCnt z (zeroBits W) (trialRegK p nIdx ancF i)
        simp only [thC, LinearIsometryEquiv.coe_toLinearIsometry,
          eval_thresholdCheckCircuit_ket _ _ _ _ _ hKO_regK _ _ hanc, hout0, Bool.false_xor, hcomp,
          measureProb_ket, mem_filter, mem_univ, true_and, Function.update_self]
      rw [measureProb_map_sum_orthonormal (Circuit.eval thC).toLinearIsometry horth
        (fun z ↦ (Circuit.run cntC (zeroBits (countWidth p nIdx ancF))).ofLp z)
        (univ.filter fun w ↦ w (deciderCoreOutBit m k ancF ε) = b)
        (fun z ↦ decide (countEstimate (nextPow2 m) (2 ^ p)
          (BitString.equivFin p (z ∘ trialRegK p nIdx ancF)) < (1 + ε / 2) * (k : ℝ)) = b)]
      · rfl
      · intro z hz; rw [hbranch z]; simp [hz]
      · intro z hz; rw [hbranch z]; simp [hz]
    -- Apply `measureProb_countCircuit_good` with `k_count = 6` (`1 - 1/(2*(6-1)) = 9/10`)
    have hcnt6 := measureProb_countCircuit_good (k := 6) (by decide) f ctrlSfAt hSf
    dsimp only at hcnt6
    have h910 : (1 - 1 / (2 * (((6 : ℕ) : ℝ) - 1)) : ℝ) = 9 / 10 := by norm_num
    rw [h910] at hcnt6
    have hM' : (countParam m k ε : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by
      exact_mod_cast le_nextPow2 (countParam m k ε)
    have hcast_err (z : Fin (countWidth p nIdx ancF) → Bool)
        (hz : |countEstimate (2 ^ nIdx) (2 ^ p)
            (BitString.equivFin p (z ∘ trialRegK p nIdx ancF)) - (t : ℝ)| ≤
          2 * π * ((6 : ℕ) : ℝ) * Real.sqrt ((t : ℝ) * (((2 ^ nIdx : ℕ) : ℝ) - (t : ℝ))) /
            ((2 ^ p : ℕ) : ℝ) +
          π ^ 2 * ((6 : ℕ) : ℝ) ^ 2 * ((2 ^ nIdx : ℕ) : ℝ) / ((2 ^ p : ℕ) : ℝ) ^ 2) :
        |countEstimate (nextPow2 m) (2 ^ p)
            (BitString.equivFin p (z ∘ trialRegK p nIdx ancF)) - (t : ℝ)| ≤
          2 * π * 6 * Real.sqrt ((t : ℝ) * ((nextPow2 m : ℝ) - (t : ℝ))) / ((2 ^ p : ℕ) : ℝ) +
            π ^ 2 * 6 ^ 2 * (nextPow2 m : ℝ) / ((2 ^ p : ℕ) : ℝ) ^ 2 := by
      simpa only [nextPow2_eq_two_pow, nIdx, Nat.cast_ofNat] using hz
    refine ⟨fun htle ↦ ?_, fun htgt ↦ ?_⟩
    · rw [hth_prob true]
      refine hcnt6.le.trans (measureProb_mono _ fun z hz ↦ ?_)
      simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq] at hz ⊢
      exact est_lt_threshold_of_le_k (m := m) (M' := 2 ^ p) hk hε hM' htle (hcast_err z hz)
    · rw [hth_prob false]
      refine hcnt6.le.trans (measureProb_mono _ fun z hz ↦ ?_)
      simp only [mem_filter, mem_univ, true_and, decide_eq_false_iff_not, not_lt] at hz ⊢
      exact (threshold_lt_est_of_gt (m := m) (M' := 2 ^ p) hk hε hM' htgt (hcast_err z hz)).le

/-! ### Algorithm 4 (`ApproxBoundedHammingDecider`) and Theorem `thm:epsilon_k_distance` -/

/-- Ancilla count for the mismatch phase oracle `i < m ∧ X[i] ≠ Y[i]`:
`nIdx` scratch + `(leCircuit nIdx).size + 1` comparator ancillas + `1` bit (`i < m`) +
`wAlph` bits (`X[i]`) + `wAlph` bits (`Y[i]`) + `wAlph` neq ancillas +
`1` bit (`X ≠ Y`) + `1` bit (`res`). -/
@[expose] def mismatchAncWidth (nIdx wAlph : ℕ) : ℕ :=
  nIdx + ((leCircuit nIdx).size + 1) + 1 + wAlph + wAlph + wAlph + 1 + 1

private noncomputable def mismatchComputeOps {p nIdx wAlph : ℕ} (m : ℕ)
    (X' Y' : BitString nIdx → BitString wAlph) :
    List (QueryOp (countWidth p nIdx (mismatchAncWidth nIdx wAlph)) Bool) :=
  let ancF := mismatchAncWidth nIdx wAlph
  let W := countWidth p nIdx ancF
  let regX : Fin nIdx ↪ Fin W := trialRegA p nIdx ancF
  let anc : Fin ancF ↪ Fin W := trialRegAncChi p nIdx ancF
  let eConst : Fin nIdx ↪ Fin W := (blockEmb 0 (by unfold ancF mismatchAncWidth; omega)).trans anc
  let eCmpA : Fin ((leCircuit nIdx).size + 1) ↪ Fin W :=
    (blockEmb nIdx (by unfold ancF mismatchAncWidth; omega)).trans anc
  let bLt : Fin W :=
    anc ⟨nIdx + ((leCircuit nIdx).size + 1), by unfold ancF mismatchAncWidth; omega⟩
  let eA : Fin wAlph ↪ Fin W :=
    (blockEmb (nIdx + ((leCircuit nIdx).size + 1) + 1)
      (by unfold ancF mismatchAncWidth; omega)).trans anc
  let eB : Fin wAlph ↪ Fin W :=
    (blockEmb (nIdx + ((leCircuit nIdx).size + 1) + 1 + wAlph)
      (by unfold ancF mismatchAncWidth; omega)).trans anc
  let eNeqA : Fin wAlph ↪ Fin W :=
    (blockEmb (nIdx + ((leCircuit nIdx).size + 1) + 1 + wAlph + wAlph)
      (by unfold ancF mismatchAncWidth; omega)).trans anc
  let bNeq : Fin W :=
    anc ⟨nIdx + ((leCircuit nIdx).size + 1) + 1 + wAlph + wAlph + wAlph,
      by unfold ancF mismatchAncWidth; omega⟩
  let bRes : Fin W :=
    anc ⟨nIdx + ((leCircuit nIdx).size + 1) + 1 + wAlph + wAlph + wAlph + 1,
      by unfold ancF mismatchAncWidth; omega⟩
  have hXA (i : Fin nIdx) (j : Fin ancF) : regX i ≠ anc j := by
    intro h; have := congrArg Fin.val h; simp [W, regX, anc] at this; omega
  QueryOp.ofElemCircuit (ltConstCircuit m regX eConst bLt eCmpA
    (fun i j ↦ ne_trans (hXA i _)) (fun i ↦ hXA i _)
    (fun i h ↦ by
      have := congrArg Fin.val (anc.injective h)
      dsimp only [eConst, bLt, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega)
    (fun i j ↦ ne_trans (hXA i _))
    (fun i j h ↦ by
      have := congrArg Fin.val (anc.injective h)
      dsimp only [eConst, eCmpA, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega)
    (fun j h ↦ by
      have := congrArg Fin.val (anc.injective h)
      dsimp only [bLt, eCmpA, Function.Embedding.trans_apply, blockEmb_apply_val] at this
      omega)) ++
  [.call false [xorQuery X' (appendEmb regX eA (fun i j ↦ ne_trans (hXA i _)))],
   .call true [xorQuery Y' (appendEmb regX eB (fun i j ↦ ne_trans (hXA i _)))]] ++
  QueryOp.ofElemCircuit (neqCircuit eA eB eNeqA bNeq
    (fun i j h ↦ by
      have := congrArg Fin.val (anc.injective h)
      dsimp only [eA, eB, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega)
    (fun i h ↦ by
      have := congrArg Fin.val (anc.injective h)
      dsimp only [eB, bNeq, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega)
    (fun i h ↦ by
      have := congrArg Fin.val (anc.injective h)
      dsimp only [eNeqA, bNeq, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega)
    (fun i j h ↦ by
      have := congrArg Fin.val (anc.injective h)
      dsimp only [eB, eNeqA, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega)) ++
  QueryOp.ofElemCircuit [placeToffoli (a := bLt) (b := bNeq) (c := bRes)
    (fun h ↦ by have := congrArg Fin.val (anc.injective h); dsimp only [bLt, bNeq] at this; omega)
    (fun h ↦ by have := congrArg Fin.val (anc.injective h); dsimp only [bLt, bRes] at this; omega)
    (fun h ↦ by have := congrArg Fin.val (anc.injective h); dsimp only [bNeq, bRes] at this; omega)]

/-- Compute-stage circuit for `mismatchCtrlOracle`: computes `bRes := (i < m ∧ X'[i] ≠ Y'[i])`
into the final ancilla bit of `trialRegAncChi p nIdx (mismatchAncWidth nIdx wAlph)`. -/
private noncomputable def mismatchCompute {p nIdx wAlph : ℕ} (m : ℕ)
    (X' Y' : BitString nIdx → BitString wAlph) :
    Circuit (countWidth p nIdx (mismatchAncWidth nIdx wAlph)) :=
  QueryOp.toCircuit (mismatchComputeOps (p := p) m X' Y')

/-- Controlled mismatch phase oracle `ctrl-S_F` for `F(i) := (i < m ∧ X'[i] ≠ Y'[i])`, built from
2 coherent XOR queries to `X'`, 2 coherent XOR queries to `Y'`, and `O(nIdx + wAlph)` elementary
gates. -/
noncomputable def mismatchCtrlOracle {p nIdx wAlph : ℕ} (m : ℕ)
    (X' Y' : BitString nIdx → BitString wAlph) (r : Fin p) :
    Circuit (countWidth p nIdx (mismatchAncWidth nIdx wAlph)) :=
  let ancF := mismatchAncWidth nIdx wAlph
  let W := countWidth p nIdx ancF
  let ctrl : Fin W := trialRegK p nIdx ancF r
  let anc : Fin ancF ↪ Fin W := trialRegAncChi p nIdx ancF
  let bRes : Fin W :=
    anc ⟨nIdx + ((leCircuit nIdx).size + 1) + 1 + wAlph + wAlph + wAlph + 1,
      by unfold ancF mismatchAncWidth; omega⟩
  mismatchCompute (p := p) m X' Y' ++
    [placeCtrlZ (a := ctrl) (b := bRes) (by
      intro h; have := congrArg Fin.val h
      simp [W, ctrl, bRes, anc] at this; omega)] ++
    circuitInv (mismatchCompute (p := p) m X' Y')

/-- Gate count of `mismatchCtrlOracle` is independent of the control wire `r`. -/
private theorem length_mismatchCtrlOracle_eq {p nIdx wAlph : ℕ} (m : ℕ)
    (X' Y' : BitString nIdx → BitString wAlph) (r₁ r₂ : Fin p) :
    (mismatchCtrlOracle m X' Y' r₁).length = (mismatchCtrlOracle m X' Y' r₂).length := by
  unfold mismatchCtrlOracle
  simp only [List.length_append, List.length_cons, List.length_nil, length_circuitInv]

/-- Gate count bound for one call to `mismatchCtrlOracle`: at most `64 * nIdx + 12 * wAlph + 25`. -/
theorem length_mismatchCtrlOracle_le {p nIdx wAlph : ℕ} (m : ℕ)
    (X' Y' : BitString nIdx → BitString wAlph) (r : Fin p) :
    (mismatchCtrlOracle m X' Y' r).length ≤ 64 * nIdx + 12 * wAlph + 25 := by
  have hcomp : (mismatchCompute (p := p) m X' Y').length ≤ 32 * nIdx + 6 * wAlph + 12 := by
    unfold mismatchCompute mismatchComputeOps
    simp only [QueryOp.toCircuit_append, QueryOp.toCircuit_ofElemCircuit,
      QueryOp.toCircuit_cons_call, QueryOp.toCircuit_nil, List.append_nil,
      List.length_append, List.length_cons, List.length_nil]
    rw [length_neqCircuit]
    refine (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (length_ltConstCircuit_le m _ _ _ _ _ _ _ _ _ _) _) _) _).trans ?_
    omega
  unfold mismatchCtrlOracle
  simp only [List.length_append, List.length_cons, List.length_nil, length_circuitInv]
  omega

/-- Exact ket action of `mismatchCtrlOracle m X' Y' r`: multiplies by
`(-1)^{k r ∧ ((equivFin z : ℕ) < m ∧ X' z ≠ Y' z)}` and restores all ancillas to `false`. -/
theorem eval_mismatchCtrlOracle_ket {p nIdx wAlph : ℕ} (m : ℕ)
    (X' Y' : BitString nIdx → BitString wAlph) (r : Fin p)
    (k : Fin p → Bool) (z : Fin nIdx → Bool) :
    let ancF := mismatchAncWidth nIdx wAlph
    let W := countWidth p nIdx ancF
    let x := glue (trialRegA p nIdx ancF) z (glue (trialRegK p nIdx ancF) k (zeroBits W))
    Circuit.eval (mismatchCtrlOracle m X' Y' r) (ket x) =
      (if k r && (decide ((BitString.equivFin nIdx z : ℕ) < m) && decide (X' z ≠ Y' z))
        then (-1 : ℂ) else 1) • ket x := by
  intro ancF W x
  let regX : Fin nIdx ↪ Fin W := trialRegA p nIdx ancF
  let anc : Fin ancF ↪ Fin W := trialRegAncChi p nIdx ancF
  let eConst : Fin nIdx ↪ Fin W := (blockEmb 0 (by unfold ancF mismatchAncWidth; omega)).trans anc
  let eCmpA : Fin ((leCircuit nIdx).size + 1) ↪ Fin W :=
    (blockEmb nIdx (by unfold ancF mismatchAncWidth; omega)).trans anc
  let bLt : Fin W :=
    anc ⟨nIdx + ((leCircuit nIdx).size + 1), by unfold ancF mismatchAncWidth; omega⟩
  let eA : Fin wAlph ↪ Fin W :=
    (blockEmb (nIdx + ((leCircuit nIdx).size + 1) + 1)
      (by unfold ancF mismatchAncWidth; omega)).trans anc
  let eB : Fin wAlph ↪ Fin W :=
    (blockEmb (nIdx + ((leCircuit nIdx).size + 1) + 1 + wAlph)
      (by unfold ancF mismatchAncWidth; omega)).trans anc
  let eNeqA : Fin wAlph ↪ Fin W :=
    (blockEmb (nIdx + ((leCircuit nIdx).size + 1) + 1 + wAlph + wAlph)
      (by unfold ancF mismatchAncWidth; omega)).trans anc
  let bNeq : Fin W :=
    anc ⟨nIdx + ((leCircuit nIdx).size + 1) + 1 + wAlph + wAlph + wAlph,
      by unfold ancF mismatchAncWidth; omega⟩
  let bRes : Fin W :=
    anc ⟨nIdx + ((leCircuit nIdx).size + 1) + 1 + wAlph + wAlph + wAlph + 1,
      by unfold ancF mismatchAncWidth; omega⟩
  have hx_anc (j : Fin ancF) : x (anc j) = false := by
    rw [show x = glue regX z (glue (trialRegK p nIdx ancF) k (zeroBits W)) from rfl,
      glue_of_not regX _ _ (fun i h ↦ by
        have := congrArg Fin.val h; simp [W, regX, anc] at this; omega),
      glue_of_not (trialRegK p nIdx ancF) _ _ (fun i h ↦ by
        have := congrArg Fin.val h; simp [W, anc] at this; omega)]
    rfl
  have hx_ctrl : x (trialRegK p nIdx ancF r) = k r := by
    rw [show x = glue regX z (glue (trialRegK p nIdx ancF) k (zeroBits W)) from rfl,
      glue_of_not regX _ _ (fun i h ↦ by
        have := congrArg Fin.val h; simp [W, regX] at this; omega),
      glue_apply_emb]
  have hx_X : x ∘ regX = z := glue_comp regX z _
  -- Helper for `xorQuery H (appendEmb regX dst _)` on a basis state `y` with `y ∘ dst = 0`
  have hxor_eval (H : BitString nIdx → BitString wAlph) (dst : Fin wAlph ↪ Fin W)
      (hXd : ∀ i j, regX i ≠ dst j) (y : Fin W → Bool) (hdst0 : ∀ i, y (dst i) = false) :
      (xorQuery H (appendEmb regX dst hXd)).eval (ket y) =
        ket (glue dst (H (y ∘ regX)) y) := by
    set eQ := appendEmb regX dst hXd
    have hq := xorQuery_eval_ket H eQ (queryRegisters eQ y).1 (queryRegisters eQ y).2.1
      (queryRegisters eQ y).2.2
    rw [Equiv.symm_apply_apply] at hq
    rw [hq]; congr 1; ext q
    by_cases hqd : ∃ j : Fin wAlph, dst j = q
    · obtain ⟨j, rfl⟩ := hqd
      have heq : dst j = eQ (Fin.natAdd nIdx j) := (appendEmb_natAdd ..).symm
      rw [glue_apply_emb dst]
      conv_lhs => rw [heq]
      rw [queryRegisters_symm_response]
      simp only [queryRegisters_apply, Pi.add_apply]
      have h1 : eQ (Fin.natAdd nIdx j) = dst j := heq.symm
      have h2 : (fun i ↦ y (eQ (Fin.castAdd wAlph i))) = y ∘ regX := by
        ext i; simp only [Function.comp_apply, show eQ (Fin.castAdd wAlph i) = regX i from
          appendEmb_castAdd ..]
      rw [h1, hdst0 j, h2]
      exact Bool.false_xor _
    · rw [glue_of_not dst _ _ (forall_not_of_not_exists hqd)]
      by_cases hqx : ∃ i : Fin nIdx, regX i = q
      · obtain ⟨i, rfl⟩ := hqx
        have heq : regX i = eQ (Fin.castAdd wAlph i) := (appendEmb_castAdd ..).symm
        conv_lhs => rw [heq]
        rw [queryRegisters_symm_query]
        simp only [queryRegisters_apply, ← heq]
      · have hnot : ¬∃ l : Fin (nIdx + wAlph), eQ l = q := by
          rintro ⟨l, hl⟩
          revert hl
          refine Fin.addCases
            (fun i hl ↦ hqx ⟨i, by rw [show eQ (Fin.castAdd wAlph i) = regX i from
              appendEmb_castAdd ..] at hl; exact hl⟩)
            (fun j hl ↦ hqd ⟨j, by rw [show eQ (Fin.natAdd nIdx j) = dst j from
              appendEmb_natAdd ..] at hl; exact hl⟩) l
        rw [queryRegisters_symm_workspace _ _ _ _ q hnot]
        simp [queryRegisters_apply]
  unfold mismatchCtrlOracle
  -- Evaluate `mismatchCompute` on `ket x`
  have hcomp_ket :
      ∃ y : Fin W → Bool,
        Circuit.eval (mismatchCompute (p := p) m X' Y') (ket x) = ket y ∧
        y (trialRegK p nIdx ancF r) = k r ∧
        y bRes = (decide ((BitString.equivFin nIdx z : ℕ) < m) && decide (X' z ≠ Y' z)) := by
    unfold mismatchCompute mismatchComputeOps
    simp only [QueryOp.toCircuit_append, QueryOp.toCircuit_ofElemCircuit,
      QueryOp.toCircuit_cons_call, QueryOp.toCircuit_nil, List.append_nil,
      Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
    rw [eval_ltConstCircuit_ket m regX eConst bLt eCmpA _ _ _ _ _ _ (fun _ ↦ hx_anc _)
      (fun _ ↦ hx_anc _), hx_X, hx_anc, Bool.false_xor]
    let x1 := Function.update x bLt (decide ((BitString.equivFin nIdx z : ℕ) < m))
    have hx1_X : x1 ∘ regX = z := by
      ext i; dsimp only [Function.comp_apply, x1]
      rw [Function.update_of_ne (by
        intro h; have := congrArg Fin.val h
        simp [W, regX, bLt, anc] at this; omega)]
      exact congrFun hx_X i
    have hx1_A (j : Fin wAlph) : x1 (eA j) = false := by
      dsimp only [x1]
      rw [Function.update_of_ne (by
        intro h; have := congrArg Fin.val (anc.injective h)
        dsimp only [eA, bLt, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega)]
      exact hx_anc _
    rw [hxor_eval X' eA _ x1 hx1_A, hx1_X]
    let x2 := glue eA (X' z) x1
    have hx2_X : x2 ∘ regX = z := by
      ext i; dsimp only [Function.comp_apply, x2]
      rw [glue_of_not eA _ _ (fun j h ↦ by
        have := congrArg Fin.val h
        simp [W, eA, regX, anc] at this; omega)]
      exact congrFun hx1_X i
    have hx2_B (j : Fin wAlph) : x2 (eB j) = false := by
      dsimp only [x2, x1]
      rw [glue_of_not eA _ _ (fun i h ↦ by
        have := congrArg Fin.val (anc.injective h)
        dsimp only [eA, eB, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [eB, bLt, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega)]
      exact hx_anc _
    rw [hxor_eval Y' eB _ x2 hx2_B, hx2_X]
    let x3 := glue eB (Y' z) x2
    have hx3_neqA (j : Fin wAlph) : x3 (eNeqA j) = false := by
      dsimp only [x3, x2, x1]
      rw [glue_of_not eB _ _ (fun i h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eB, eNeqA, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eA _ _ (fun i h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eA, eNeqA, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [eNeqA, bLt, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega)]
      exact hx_anc _
    have hx3_A : x3 ∘ eA = X' z := by
      ext i; dsimp only [Function.comp_apply, x3, x2]
      rw [glue_of_not eB _ _ (fun j h ↦ by
        have := congrArg Fin.val (anc.injective h)
        dsimp only [eB, eA, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega),
        glue_apply_emb eA]
    have hx3_B : x3 ∘ eB = Y' z := glue_comp eB _ _
    have hx3_bNeq : x3 bNeq = false := by
      dsimp only [x3, x2, x1]
      rw [glue_of_not eB _ _ (fun i h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eB, bNeq, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega),
        glue_of_not eA _ _ (fun i h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eA, bNeq, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [bNeq, bLt] at this; omega)]
      exact hx_anc _
    rw [eval_neqCircuit_ket eA eB eNeqA bNeq _ (fun i h ↦ by
        have := congrArg Fin.val (anc.injective h)
        dsimp only [eA, bNeq, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega)
      _ _ _ hx3_neqA, hx3_A, hx3_B, hx3_bNeq, Bool.false_xor, eval_placeToffoli_ket]
    refine ⟨_, rfl, ?_, ?_⟩
    · dsimp only [x3, x2, x1]
      rw [Function.update_of_ne (by
          intro h; have := congrArg Fin.val h
          simp at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val h
          simp [W, bNeq, anc] at this; omega),
        glue_of_not eB _ _ (fun i h ↦ by
          have := congrArg Fin.val h
          simp [W, eB, anc] at this; omega),
        glue_of_not eA _ _ (fun i h ↦ by
          have := congrArg Fin.val h
          simp [W, eA, anc] at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val h
          simp [W, bLt, anc] at this; omega)]
      exact hx_ctrl
    · have hbRes0 : x3 bRes = false := by
        dsimp only [x3, x2, x1]
        rw [glue_of_not eB _ _ (fun i h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eB, bRes, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eA _ _ (fun i h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eA, bRes, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          Function.update_of_ne (by
            intro h; have := congrArg Fin.val (anc.injective h)
            dsimp only [bRes, bLt] at this; omega)]
        exact hx_anc _
      have hbLt_val : x3 bLt = decide ((BitString.equivFin nIdx z : ℕ) < m) := by
        dsimp only [x3, x2]
        rw [glue_of_not eB _ _ (fun i h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eB, bLt, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eA _ _ (fun i h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eA, bLt, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega)]
        simp [x1]
      rw [Function.update_self, Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [bRes, bNeq] at this; omega),
        hbRes0, Bool.false_xor, Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [bLt, bNeq] at this; omega),
        hbLt_val, Function.update_self]
  obtain ⟨y, hy, hyctrl, hyres⟩ := hcomp_ket
  rw [Circuit.eval_append, Circuit.eval_append, hy, Circuit.eval_cons, Circuit.eval_nil,
    eval_placeCtrlZ_ket, hyctrl, hyres, map_smul, ← hy, eval_circuitInv,
    LinearIsometryEquiv.symm_apply_apply]

/-- **Algorithm 4 (`ApproxBoundedHammingDecider`, `main.tex:688-704`)**:
explicit gate-level quantum circuit deciding approximate bounded Hamming distance between
oracle-accessed `m`-character strings `X', Y' : BitString (nextPow2Exp m) → BitString wAlph`. -/
noncomputable def approxHammingDeciderCircuit {wAlph : ℕ} (m k : ℕ) (ε : ℝ)
    (X' Y' : BitString (nextPow2Exp m) → BitString wAlph) :
    Circuit (deciderCoreWidth m k (mismatchAncWidth (nextPow2Exp m) wAlph) ε) :=
  approxDeciderCore m k (mismatchAncWidth (nextPow2Exp m) wAlph) ε
    (mismatchCtrlOracle m X' Y')

private noncomputable def mismatchCtrlOracleOps {p nIdx wAlph : ℕ} (m : ℕ)
    (X' Y' : BitString nIdx → BitString wAlph) (r : Fin p) :
    List (QueryOp (countWidth p nIdx (mismatchAncWidth nIdx wAlph)) Bool) :=
  let ancF := mismatchAncWidth nIdx wAlph
  let W := countWidth p nIdx ancF
  let ctrl : Fin W := trialRegK p nIdx ancF r
  let anc : Fin ancF ↪ Fin W := trialRegAncChi p nIdx ancF
  let bRes : Fin W :=
    anc ⟨nIdx + ((leCircuit nIdx).size + 1) + 1 + wAlph + wAlph + wAlph + 1,
      by unfold ancF mismatchAncWidth; omega⟩
  mismatchComputeOps (p := p) m X' Y' ++
    [.elem (placeCtrlZ (a := ctrl) (b := bRes) (fun h ↦ by
      have := congrArg Fin.val h; simp [W, ctrl, bRes, anc] at this; omega))] ++
    QueryOp.invOp id (mismatchComputeOps (p := p) m X' Y')

/-- **Theorem `thm:epsilon_k_distance` (`main.tex:671-684`)**:
Given oracle access (`xorQuery`) to two equal-length strings `X, Y : List Σ` of length `m`
(encoded over alphabet width `wAlph` via `enc : Σ ↪ BitString wAlph`), an integer threshold `k > 0`,
and `ε ∈ (0, 1]`, `approxHammingDeciderCircuit` outputs YES (`true`) with probability `≥ 9/10`
when `δ_H(X, Y) ≤ k`, outputs NO (`false`) with probability `≥ 9/10` when `δ_H(X, Y) > (1 + ε)k`,
and has total circuit size `Õ(ε⁻¹ √(m / k))` (explicitly bounded in elementary gates +
`O(ε⁻¹ √(m / k))` oracle queries to `X` and `Y`). -/
theorem approxBoundedHammingDecider {α : Type*} [DecidableEq α] {wAlph m k : ℕ} {ε : ℝ}
    (enc : α ↪ BitString wAlph) (X Y : List α)
    (hX : X.length = m) (hY : Y.length = m) (hk : 1 ≤ k)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let nIdx := nextPow2Exp m
    let X' : BitString nIdx → BitString wAlph := fun z ↦
      if h : (BitString.equivFin nIdx z : ℕ) < m then enc (X[BitString.equivFin nIdx z]'(by omega))
      else zeroBits wAlph
    let Y' : BitString nIdx → BitString wAlph := fun z ↦
      if h : (BitString.equivFin nIdx z : ℕ) < m then enc (Y[BitString.equivFin nIdx z]'(by omega))
      else zeroBits wAlph
    let C := approxHammingDeciderCircuit m k ε X' Y'
    let W := deciderCoreWidth m k (mismatchAncWidth nIdx wAlph) ε
    let p := deciderPhaseBits m k ε
    -- (1) If `δ_H(X, Y) ≤ k`, outputs YES (`true`) with probability `≥ 9/10`
    (hammingDistance X Y ≤ k →
      9 / 10 ≤ measureProb (Circuit.run C (zeroBits W))
        (univ.filter fun w ↦ w (deciderCoreOutBit m k (mismatchAncWidth nIdx wAlph) ε) = true)) ∧
    -- (2) If `δ_H(X, Y) > (1 + ε)k`, outputs NO (`false`) with probability `≥ 9/10`
    (¬IsRMismatch X Y ((1 + ε) * (k : ℝ)) →
      9 / 10 ≤ measureProb (Circuit.run C (zeroBits W))
        (univ.filter fun w ↦ w (deciderCoreOutBit m k (mismatchAncWidth nIdx wAlph) ε) = false)) ∧
    -- (3) Circuit size bound `Õ(ε⁻¹ √(m / k))`
    ((C.length : ℝ) ≤
      (2 + 72 * π * Real.sqrt 2 * ε⁻¹ * Real.sqrt ((m : ℝ) / (k : ℝ))) *
        (70 * (nIdx : ℝ) + 12 * (wAlph : ℝ) + 27) +
      (p : ℝ) ^ 2 + 130 * (p : ℝ) + (nIdx : ℝ) + 35) ∧
    -- (4) Formal query decomposition over `ElementaryGateSet` (`false` = `X'`, `true` = `Y'`)
    (∃ ops : List (QueryOp W Bool),
      QueryOp.toCircuit ops = C ∧
      QueryOp.AllElemOver ElementaryGateSet ops ∧
      QueryOp.AllCallsSat
        (fun tag sub ↦ if tag then IsXorQueryCall Y' sub else IsXorQueryCall X' sub) ops ∧
      ((QueryOp.callCount false ops + QueryOp.callCount true ops : ℕ) : ℝ) ≤
        4 * (2 + 72 * π * Real.sqrt 2 * ε⁻¹ * Real.sqrt ((m : ℝ) / (k : ℝ)))) := by
  intro nIdx X' Y' C W p
  let f : BitString nIdx → Bool := fun z ↦
    decide ((BitString.equivFin nIdx z : ℕ) < m) && decide (X' z ≠ Y' z)
  have hcard_eq :
      (goodSet f).card =
        hammingDist (fun i : Fin X.length ↦ X[i])
          (fun i : Fin X.length ↦ Y[i.cast (hX.trans hY.symm)]) := by
    rw [hammingDist]
    refine Finset.card_bij
      (fun z hz ↦ ⟨(BitString.equivFin nIdx z : ℕ), by
        have hf := (mem_filter.mp hz).2
        have hlt : (BitString.equivFin nIdx z : ℕ) < m := by
          simpa [f] using (Bool.and_eq_true_iff.mp hf).1
        omega⟩)
      (fun z hz ↦ ?_) (fun z₁ _ z₂ _ h ↦ ?_) (fun i hi ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and] at hz ⊢
      have hf : f z = true := (mem_filter.mp hz).2
      have h1 : (BitString.equivFin nIdx z : ℕ) < m := by
        simpa [f] using (Bool.and_eq_true_iff.mp hf).1
      have h2 : X' z ≠ Y' z := by simpa [f] using (Bool.and_eq_true_iff.mp hf).2
      intro heq; apply h2; simp only [X', Y', h1, ↓reduceDIte]; exact congrArg enc heq
    · have hval := congrArg Fin.val h; exact (BitString.equivFin nIdx).injective (Fin.ext hval)
    · have hi_lt : i.val < m := by omega
      have hi_N : i.val < 2 ^ nIdx := lt_of_lt_of_le hi_lt (le_nextPow2 m)
      let z := (BitString.equivFin nIdx).symm ⟨i.val, hi_N⟩
      refine ⟨z, mem_filter.mpr ⟨mem_univ z, ?_⟩, Fin.ext (by simp [z])⟩
      have hne := (mem_filter.mp hi).2
      simp only [f, z, Equiv.apply_symm_apply, hi_lt, decide_true, Bool.true_and,
        decide_eq_true_eq, X', Y', ↓reduceDIte]
      exact fun heq ↦ hne (enc.injective heq)
  have ht_le_m : (goodSet f).card ≤ m := by
    rw [hcard_eq]; exact hammingDist_le_card_fintype.trans (by simp [hX])
  have hspec := approxDeciderCore_spec hk hε0 f ht_le_m (mismatchCtrlOracle m X' Y')
    (fun r j z ↦ eval_mismatchCtrlOracle_ket m X' Y' r j z)
  have h2p_bound (hm : 1 ≤ m) :
      (2 ^ p : ℝ) ≤ 2 + 72 * π * Real.sqrt 2 * ε⁻¹ * Real.sqrt ((m : ℝ) / (k : ℝ)) := by
    have h1 : (2 ^ p : ℝ) ≤ 2 * (countParam m k ε : ℝ) := by
      exact_mod_cast nextPow2_le_two_mul (one_le_countParam hk hε0)
    linarith [countParam_le hm hk hε0 hε1]
  refine ⟨fun hle ↦ ?_, fun hgt ↦ ?_, ?_, ?_⟩
  · refine hspec.1 ?_
    rw [hammingDistance_of_length_eq (hX.trans hY.symm)] at hle
    have hnat : hammingDist (fun i : Fin X.length ↦ X[i])
        (fun i : Fin X.length ↦ Y[i.cast (hX.trans hY.symm)]) ≤ k := by exact_mod_cast hle
    rwa [hcard_eq]
  · refine hspec.2 ?_
    rw [isRMismatch_iff_of_length_eq (hX.trans hY.symm), not_le] at hgt
    rwa [hcard_eq]
  · by_cases hmk : m ≤ k
    · have hlen1 : C.length = 1 := by simp [C, approxHammingDeciderCircuit, approxDeciderCore, hmk]
      have hfac_nn : 0 ≤ (72 * π * Real.sqrt 2 * ε⁻¹ * Real.sqrt ((m : ℝ) / (k : ℝ))) *
          (70 * (nIdx : ℝ) + 12 * (wAlph : ℝ) + 27) := by positivity
      have hn_nn : (0 : ℝ) ≤ nIdx := Nat.cast_nonneg _
      have hw_nn : (0 : ℝ) ≤ wAlph := Nat.cast_nonneg _
      have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      rw [hlen1]; push_cast; nlinarith [sq_nonneg (p : ℝ)]
    · have hm : 1 ≤ m := by omega
      have hC_nat : C.length ≤
          2 ^ p * (70 * nIdx + 12 * wAlph + 27) + p ^ 2 + 130 * p + nIdx + 32 := by
        unfold C approxHammingDeciderCircuit approxDeciderCore
        simp only [hmk, ↓reduceIte]
        rw [List.length_append, length_mapWires]
        have hcnt_len : (countCircuit (mismatchCtrlOracle (p := p) m X' Y')).length ≤
            p + nIdx + (2 ^ p - 1) * (70 * nIdx + 12 * wAlph + 27) + (p ^ 2 + p) := by
          by_cases hp0 : p = 0
          · have hlen := length_countCircuit_le (mismatchCtrlOracle (p := p) m X' Y') (sF := 0)
              (fun r ↦ absurd r.isLt (by omega))
            simp only [hp0, pow_zero, Nat.sub_self, zero_mul] at hlen ⊢; omega
          · let r0 : Fin p := ⟨0, Nat.pos_of_ne_zero hp0⟩
            have hlen := length_countCircuit_le (mismatchCtrlOracle (p := p) m X' Y')
              (sF := (mismatchCtrlOracle (p := p) m X' Y' r0).length)
              (fun r ↦ length_mismatchCtrlOracle_eq m X' Y' r r0)
            have hmco := length_mismatchCtrlOracle_le m X' Y' r0
            refine hlen.trans ?_
            have hadd : (mismatchCtrlOracle (p := p) m X' Y' r0).length + 6 * nIdx + 2 ≤
                70 * nIdx + 12 * wAlph + 27 := by omega
            gcongr
        refine (Nat.add_le_add hcnt_len
          (length_thresholdCheckCircuit_le (nextPow2 m) ((1 + ε / 2) * (k : ℝ))
            _ _ _ _ _)).trans ?_
        have hsub : 2 ^ p - 1 ≤ 2 ^ p := Nat.sub_le _ _
        have hmul : (2 ^ p - 1) * (70 * nIdx + 12 * wAlph + 27) ≤
            2 ^ p * (70 * nIdx + 12 * wAlph + 27) := Nat.mul_le_mul_right _ hsub
        omega
      have htot_r : (C.length : ℝ) ≤
          (2 ^ p : ℝ) * (70 * (nIdx : ℝ) + 12 * (wAlph : ℝ) + 27) +
            (p : ℝ) ^ 2 + 130 * (p : ℝ) + (nIdx : ℝ) + 32 := by exact_mod_cast hC_nat
      have hfac_nn : (0 : ℝ) ≤ 70 * (nIdx : ℝ) + 12 * (wAlph : ℝ) + 27 := by positivity
      nlinarith [htot_r, h2p_bound hm, hfac_nn]
  · by_cases hmk : m ≤ k
    · refine ⟨QueryOp.ofElemCircuit C, QueryOp.toCircuit_ofElemCircuit C, ?_,
        QueryOp.allCallsSat_ofElemCircuit _ _, ?_⟩
      · exact QueryOp.allElemOver_ofElemCircuit (fun g hg ↦ by
          simp only [C, approxHammingDeciderCircuit, approxDeciderCore, hmk, ↓reduceIte,
            List.mem_singleton] at hg
          rw [hg]; exact IsElementaryGate.not)
      · simp only [QueryOp.callCount_ofElemCircuit, add_zero, Nat.cast_zero]
        positivity
    · let eCnt : Fin (countWidth p nIdx (mismatchAncWidth nIdx wAlph)) ↪ Fin W :=
        blockEmb 1 (by dsimp only [p, nIdx, W]; unfold deciderCoreWidth; omega)
      let eThreshAnc : Fin (threshAncWidth p) ↪ Fin W :=
        blockEmb (1 + countWidth p nIdx (mismatchAncWidth nIdx wAlph))
          (by dsimp only [p, nIdx, W]; unfold deciderCoreWidth; omega)
      let regK : Fin p ↪ Fin W := (trialRegK p nIdx (mismatchAncWidth nIdx wAlph)).trans eCnt
      let thC := thresholdCheckCircuit (nextPow2 m) ((1 + ε / 2) * (k : ℝ)) regK
        (deciderCoreOutBit m k (mismatchAncWidth nIdx wAlph) ε) eThreshAnc
        (fun i j h ↦ by
          have hi : i.val < countWidth p nIdx (mismatchAncWidth nIdx wAlph) := by
            rw [countWidth_eq_trialWidth, trialWidth_eq_add]; omega
          have := congrArg Fin.val h; simp [regK, eCnt, eThreshAnc] at this; omega)
        (fun j h ↦ by
          have := congrArg Fin.val h; simp [deciderCoreOutBit, eThreshAnc] at this; omega)
      let cntOps := qsearchTrialOps (QueryOp.ofElemCircuit (uniformCircuit nIdx)) id
        (mismatchCtrlOracleOps (p := p) m X' Y')
      let ops : List (QueryOp W Bool) := QueryOp.mapWires eCnt
        (cntOps ++ QueryOp.ofElemCircuit ((invQftCircuit p).mapWires (trialRegK p nIdx _))) ++
        QueryOp.ofElemCircuit thC
      refine ⟨ops, ?_, ?_, ?_, ?_⟩
      · have hor : ∀ r, QueryOp.toCircuit (mismatchCtrlOracleOps (p := p) m X' Y' r) =
            mismatchCtrlOracle (p := p) m X' Y' r := fun r ↦ by
          simp [mismatchCtrlOracleOps, mismatchCtrlOracle, mismatchCompute]
        simp only [ops, cntOps, C, approxHammingDeciderCircuit, approxDeciderCore, hmk, ↓reduceIte,
          QueryOp.toCircuit_append, QueryOp.toCircuit_mapWires, QueryOp.toCircuit_ofElemCircuit,
          countCircuit_eq_append,
          toCircuit_qsearchTrialOps (QueryOp.toCircuit_ofElemCircuit _) id hor]
        rfl
      · have hcompE :
            QueryOp.AllElemOver ElementaryGateSet (mismatchComputeOps (p := p) m X' Y') := by
          simp only [mismatchComputeOps, QueryOp.allElemOver_append,
            QueryOp.allElemOver_cons_call, QueryOp.allElemOver_nil]
          exact ⟨⟨⟨QueryOp.allElemOver_ofElemCircuit
              (isOver_ltConstCircuit _ _ _ _ _ _ _ _ _ _ _), trivial⟩,
              QueryOp.allElemOver_ofElemCircuit (isOver_neqCircuit _ _ _ _ _ _ _ _)⟩,
            QueryOp.allElemOver_ofElemCircuit (fun g hg ↦ by
              simp only [List.mem_singleton] at hg; rw [hg]; exact IsElementaryGate.toffoli)⟩
        have horE : ∀ r, QueryOp.AllElemOver ElementaryGateSet
            (mismatchCtrlOracleOps (p := p) m X' Y' r) := fun r ↦ by
          simp only [mismatchCtrlOracleOps, QueryOp.allElemOver_append,
            QueryOp.allElemOver_cons_elem, QueryOp.allElemOver_nil]
          exact ⟨⟨hcompE, IsElementaryGate.ctrlZ, trivial⟩,
            QueryOp.allElemOver_invOp mem_elementaryGateSet_inv id hcompE⟩
        simp only [ops, cntOps, QueryOp.allElemOver_append]
        exact ⟨QueryOp.allElemOver_mapWires _ (QueryOp.allElemOver_append.mpr
          ⟨allElemOver_qsearchTrialOps
            (QueryOp.allElemOver_ofElemCircuit (isOver_uniformCircuit nIdx)) id horE,
            QueryOp.allElemOver_ofElemCircuit (isOver_mapWires (isOver_invQftCircuit p))⟩),
          QueryOp.allElemOver_ofElemCircuit (isOver_thresholdCheckCircuit _ _ _ _ _ _ _)⟩
      · have hcompC : QueryOp.AllCallsSat (fun tag sub ↦
            if tag then IsXorQueryCall Y' sub else IsXorQueryCall X' sub)
            (mismatchComputeOps (p := p) m X' Y') := by
          simp only [mismatchComputeOps, QueryOp.allCallsSat_append,
            QueryOp.allCallsSat_cons_call, QueryOp.allCallsSat_nil]
          exact ⟨⟨⟨QueryOp.allCallsSat_ofElemCircuit _ _,
              isXorQueryCall_singleton X' _, isXorQueryCall_singleton Y' _, trivial⟩,
              QueryOp.allCallsSat_ofElemCircuit _ _⟩, QueryOp.allCallsSat_ofElemCircuit _ _⟩
        have horC : ∀ r, QueryOp.AllCallsSat (fun tag sub ↦
            if tag then IsXorQueryCall Y' sub else IsXorQueryCall X' sub)
            (mismatchCtrlOracleOps (p := p) m X' Y' r) := fun r ↦ by
          simp only [mismatchCtrlOracleOps, QueryOp.allCallsSat_append,
            QueryOp.allCallsSat_cons_elem, QueryOp.allCallsSat_nil]
          exact ⟨⟨hcompC, trivial⟩, QueryOp.allCallsSat_invOp (fun tag sub h ↦ by
            cases tag <;> exact isXorQueryCall_circuitInv h) hcompC⟩
        simp only [ops, cntOps, QueryOp.allCallsSat_append]
        exact ⟨QueryOp.allCallsSat_mapWires _ (fun tag sub h ↦ by
            cases tag <;> exact isXorQueryCall_mapWires eCnt h)
          (QueryOp.allCallsSat_append.mpr ⟨allCallsSat_qsearchTrialOps (P_A := fun _ _ ↦ False) id
            (fun _ _ h ↦ h.elim) (fun _ _ h ↦ h.elim)
            (QueryOp.allCallsSat_ofElemCircuit _ _) horC,
            QueryOp.allCallsSat_ofElemCircuit _ _⟩),
          QueryOp.allCallsSat_ofElemCircuit _ _⟩
      · have hcall (b : Bool) : QueryOp.callCount b ops = 2 * (2 ^ p - 1) := by
          rw [QueryOp.callCount_eq_callCountPred]
          simp only [ops, cntOps, QueryOp.callCountPred_append,
            QueryOp.callCountPred_mapWires, QueryOp.callCountPred_ofElemCircuit]
          rw [callCountPred_qsearchTrialOps (fun t ↦ decide (t = b))
            (QueryOp.ofElemCircuit (uniformCircuit nIdx)) id _ (sChi := 2) (fun r ↦ by
              simp only [mismatchCtrlOracleOps, mismatchComputeOps, QueryOp.callCountPred_append,
                QueryOp.callCountPred_ofElemCircuit, QueryOp.callCountPred_invOp, id_eq,
                QueryOp.callCountPred_cons_call, QueryOp.callCountPred_cons_elem,
                QueryOp.callCountPred_nil]
              cases b <;> norm_num)]
          simp [QueryOp.callCountPred_ofElemCircuit]; omega
        rw [hcall false, hcall true]
        have hsub_le : ((2 * (2 ^ p - 1) + 2 * (2 ^ p - 1) : ℕ) : ℝ) ≤ 4 * (2 ^ p : ℝ) := by
          have h1 : 2 * (2 ^ p - 1) + 2 * (2 ^ p - 1) ≤ 4 * 2 ^ p := by omega
          exact_mod_cast h1
        linarith [h2p_bound (by omega)]

end Papers.arxiv_2510_02399
