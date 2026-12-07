module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaewook J. Suh, Shiqian Ma, "An Adaptive
   and Parameter-Free Nesterov's Accelerated Gradient Method for Convex Optimization",
   arXiv:2505.11670, https://arxiv.org/abs/2505.11670v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import Papers.arxiv_2505_11670.Smoothness
import Papers.arxiv_2505_11670.AdaNAGWeights
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Simple AdaNAG Algorithm and Convergence Analysis

Formalizes Appendix B.2 (`appendix/appendix_sec4_adanag_additional.tex:14-85`) of Suh and Ma
(`arXiv:2505.11670v1`) on real inner product spaces, replacing `TauCeti.nesterovWeight` with
the rational Chambolle–Dossal weight `TauCeti.chambolleDossalWeight 2 k = (k + 2) / 2`.

## Algebraic Notes on `Alg:AdaNAG-S` and `thm:main_simple`

1. The display of `alg:AdaNAG-S` (`appendix_sec4:28-58`) contains three typographical errors
   relative to its defining parameter formulas (`θ_k = (k + 2) / 2`, `α_0 = 60 / 127`,
   `α_k = (1 - 2 / (k + 4)) / 2` for `k ≥ 1` plugged into `Alg:AdaNAG`):
   - `y_1 = x_0 - s_0 ∇f(x_k)` prints `x_k` instead of `x_0`;
   - `z_1 = z_0 - s_0 (60 / 127) ∇f(x_0)` drops the factor `θ_2 = 2` (should be `120 / 127`);
   - the step-size coefficients at `k ≥ 1` print `k ↦ k - 2` shifted rational expressions
     (`k(k+3)/((k+1)(k+2))` instead of `(k+2)(k+5)/((k+3)(k+4))` and similarly for the
     curvature term).
   We formalize the formula-consistent `Alg:AdaNAG-S` induced by `θ_k = (k + 2) / 2` and `α_k`.
2. Just as in `Alg:AdaNAG`, the `k = 1 → k = 2` step-size update introduces the tight bottleneck
   `C₁ = α₁² α₂ / (α₂ + α₁²) = 9 / 127 < 5 / 59 = α₂² α₃ / (α₃ + α₂²) = C₂`.
   Consequently, `s_k ≥ (C₁ / α_k) * S_k` holds for all `k ≥ 1`, and the printed suboptimality
   factor `24` in `thm:main_simple` can be exceeded at `k = 150` on a `1`-smooth convex function
   on `ℝ` (`adaNAGSimple_main_simple_counterexample_subopt`). Incorporating the sharp `k = 0`
   Lyapunov descent slack `(15 / 508) s_0² ‖∇f(x_0)‖²` preserves the paper's exact initial energy
   `R = ‖x_0 - x_*‖² + 0.15 (1 / L_0) (1 / L_0 - 2 / L) ‖∇f(x_0)‖²` with repaired universal
   constants `28.5` for suboptimality and `2407` for the minimum squared gradient norm (plus
   exact `24` at `k = 0, 1` and whenever `s_2 ≥ (5 / 59 / α_2) S_2`).

All theorems are proved under standard Lean axioms.
-/

public section

noncomputable section

open Asymptotics Filter Finset Metric Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2505_11670

section WeightsAndConstants

/-- Simple AdaNAG weight sequence `θ_k = (k + 2) / 2`, equal to `TauCeti.chambolleDossalWeight 2`.
-/
def thetaSimple (k : ℕ) : ℝ := TauCeti.chambolleDossalWeight 2 k

/-- Definitional unfolding of `thetaSimple`. -/
theorem thetaSimple_def (k : ℕ) : thetaSimple k = TauCeti.chambolleDossalWeight 2 k := by rfl

/-- Closed-form formula `thetaSimple k = ((k : ℝ) + 2) / 2`. -/
theorem thetaSimple_eq (k : ℕ) : thetaSimple k = ((k : ℝ) + 2) / 2 :=
  TauCeti.chambolleDossalWeight_def 2 k

/-- `thetaSimple 0 = 1`. -/
@[simp] theorem thetaSimple_zero : thetaSimple 0 = 1 :=
  TauCeti.chambolleDossalWeight_zero_of_ne_zero (by norm_num)

/-- Recurrence `thetaSimple (k + 1) = thetaSimple k + 1 / 2`. -/
theorem thetaSimple_succ (k : ℕ) : thetaSimple (k + 1) = thetaSimple k + 1 / 2 := by
  rw [thetaSimple_eq, thetaSimple_eq]; push_cast; ring

/-- `0 < thetaSimple k` for all `k`. -/
theorem thetaSimple_pos (k : ℕ) : 0 < thetaSimple k :=
  TauCeti.chambolleDossalWeight_pos (by norm_num) k

/-- `1 ≤ thetaSimple k` for all `k`. -/
theorem one_le_thetaSimple (k : ℕ) : 1 ≤ thetaSimple k :=
  TauCeti.one_le_chambolleDossalWeight (by norm_num) k

/-- `thetaSimple` is strictly increasing. -/
theorem thetaSimple_strictMono : StrictMono thetaSimple :=
  TauCeti.chambolleDossalWeight_strictMono (by norm_num)

/-- `1 < thetaSimple k` for all `k ≥ 1`. -/
theorem one_lt_thetaSimple_of_pos {k : ℕ} (hk : 1 ≤ k) : 1 < thetaSimple k :=
  thetaSimple_zero ▸ thetaSimple_strictMono hk

/-- Quadratic inequality `thetaSimple (k + 1) * (thetaSimple (k + 1) - 1) ≤ thetaSimple k ^ 2`
(`eq:theta_motivation`). -/
theorem thetaSimple_mul_sub_one_le (k : ℕ) :
    thetaSimple (k + 1) * (thetaSimple (k + 1) - 1) ≤ thetaSimple k ^ 2 := by
  rw [thetaSimple_eq, thetaSimple_eq]; push_cast; nlinarith

/-- Explicit factorization `thetaSimple (k + 3) * (thetaSimple (k + 3) - 1) = (k + 3)(k + 5) / 4`.
-/
theorem thetaSimple_mul_sub_one_succ (k : ℕ) :
    thetaSimple (k + 3) * (thetaSimple (k + 3) - 1) = ((k : ℝ) + 3) * ((k : ℝ) + 5) / 4 := by
  rw [thetaSimple_eq]; push_cast; ring

/-- `alphaSimpleTilde0 = (1 - 1 / thetaSimple 2) / 2 = 1 / 4`. -/
def alphaSimpleTilde0 : ℝ := 1 / 4

/-- Definitional unfolding of `alphaSimpleTilde0`. -/
theorem alphaSimpleTilde0_def : alphaSimpleTilde0 = 1 / 4 := by rfl

/-- Matching formula `alphaSimpleTilde0 = (1 - 1 / thetaSimple 2) / 2`. -/
theorem alphaSimpleTilde0_eq : alphaSimpleTilde0 = (1 - 1 / thetaSimple 2) / 2 := by
  rw [alphaSimpleTilde0_def, thetaSimple_eq]; norm_num

/-- Simple AdaNAG step-ratio weights `α_0 = 60 / 127` and
`α_{k+1} = (k + 3) / (2 * (k + 5)) = (1 - 1 / thetaSimple (k + 3)) / 2`. -/
def alphaSimple : ℕ → ℝ
  | 0 => 60 / 127
  | k + 1 => ((k : ℝ) + 3) / (2 * ((k : ℝ) + 5))

/-- At `k = 0`, `alphaSimple 0 = 60 / 127`. -/
@[simp] theorem alphaSimple_zero : alphaSimple 0 = 60 / 127 := by rfl

/-- At `k + 1`, `alphaSimple (k + 1) = ((k : ℝ) + 3) / (2 * ((k : ℝ) + 5))`. -/
@[simp] theorem alphaSimple_succ (k : ℕ) :
    alphaSimple (k + 1) = ((k : ℝ) + 3) / (2 * ((k : ℝ) + 5)) := by rfl

/-- Definitional unfolding of `alphaSimple`. -/
theorem alphaSimple_def (k : ℕ) :
    alphaSimple k = Nat.casesOn k (60 / 127) fun m ↦ ((m : ℝ) + 3) / (2 * ((m : ℝ) + 5)) := by
  cases k <;> rfl

/-- Equivalent theta formula `alphaSimple (k + 1) = (1 - 1 / thetaSimple (k + 3)) / 2`. -/
theorem alphaSimple_succ_eq (k : ℕ) :
    alphaSimple (k + 1) = (1 - 1 / thetaSimple (k + 3)) / 2 := by
  rw [alphaSimple_succ, thetaSimple_eq]; push_cast
  have h : (k : ℝ) + 5 ≠ 0 := by positivity
  field_simp [h]; ring

/-- Formula verification for `α_0` matching `eq:theta`. -/
theorem alphaSimple_zero_formula :
    alphaSimple 0 = (2 * thetaSimple 2 / (thetaSimple 2 - 1)) *
      (1 / alphaSimple 3 + 1 / alphaSimple 2 ^ 2 - 1 / alphaSimple 1)⁻¹ := by
  rw [alphaSimple_zero, alphaSimple_succ, alphaSimple_succ, alphaSimple_succ, thetaSimple_eq]
  norm_num

/-- Positivity `0 < alphaSimple k` for all `k`. -/
theorem alphaSimple_pos (k : ℕ) : 0 < alphaSimple k := by
  cases k with
  | zero => rw [alphaSimple_zero]; norm_num
  | succ m => rw [alphaSimple_succ]; positivity

/-- Upper bound `alphaSimple k < 1 / 2` for all `k`. -/
theorem alphaSimple_lt_half (k : ℕ) : alphaSimple k < 1 / 2 := by
  cases k with
  | zero => rw [alphaSimple_zero]; norm_num
  | succ m => rw [alphaSimple_succ, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- Monotonicity `alphaSimple m ≤ alphaSimple n` for `1 ≤ m ≤ n`. -/
theorem alphaSimple_mono_of_pos {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    alphaSimple m ≤ alphaSimple n := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hle : (m' : ℝ) ≤ (n' : ℝ) := by exact_mod_cast (show m' ≤ n' by omega)
  rw [alphaSimple_succ, alphaSimple_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Product `alphaSimple 0 * thetaSimple 2 = 120 / 127`. -/
theorem alphaSimple_zero_mul_thetaSimple_two :
    alphaSimple 0 * thetaSimple 2 = 120 / 127 := by
  rw [alphaSimple_zero, thetaSimple_eq]; norm_num

/-- Product `alphaSimple (k + 1) * thetaSimple (k + 3) = ((k : ℝ) + 3) / 4`. -/
theorem alphaSimple_succ_mul_thetaSimple (k : ℕ) :
    alphaSimple (k + 1) * thetaSimple (k + 3) = ((k : ℝ) + 3) / 4 := by
  rw [alphaSimple_succ, thetaSimple_eq]; push_cast
  have h : (k : ℝ) + 5 ≠ 0 := by positivity
  field_simp [h]; ring

/-- Lyapunov weight `A_k = α_{k+1} θ_{k+3} (θ_{k+3} - 1)` for Simple AdaNAG. -/
def adaNAGSimpleA (k : ℕ) : ℝ :=
  alphaSimple (k + 1) * thetaSimple (k + 3) * (thetaSimple (k + 3) - 1)

/-- Definitional unfolding of `adaNAGSimpleA`. -/
theorem adaNAGSimpleA_def (k : ℕ) :
    adaNAGSimpleA k =
      alphaSimple (k + 1) * thetaSimple (k + 3) * (thetaSimple (k + 3) - 1) := by rfl

/-- Closed form `adaNAGSimpleA k = ((k : ℝ) + 3) ^ 2 / 8`. -/
theorem adaNAGSimpleA_eq (k : ℕ) : adaNAGSimpleA k = ((k : ℝ) + 3) ^ 2 / 8 := by
  rw [adaNAGSimpleA_def, alphaSimple_succ_mul_thetaSimple, thetaSimple_eq]; push_cast; ring

/-- Positivity `0 < adaNAGSimpleA k`. -/
theorem adaNAGSimpleA_pos (k : ℕ) : 0 < adaNAGSimpleA k := by
  rw [adaNAGSimpleA_eq]; positivity

/-- Lyapunov weight `B_k` for Simple AdaNAG. -/
def adaNAGSimpleB : ℕ → ℝ
  | 0 => alphaSimpleTilde0 * alphaSimple 0 * thetaSimple 2 ^ 2
  | k + 1 => alphaSimple (k + 1) ^ 2 * thetaSimple (k + 3) ^ 2

/-- At `k = 0`, `adaNAGSimpleB 0 = alphaSimpleTilde0 * alphaSimple 0 * thetaSimple 2 ^ 2`. -/
@[simp] theorem adaNAGSimpleB_zero :
    adaNAGSimpleB 0 = alphaSimpleTilde0 * alphaSimple 0 * thetaSimple 2 ^ 2 := by rfl

/-- At `k + 1`, `adaNAGSimpleB (k + 1) = alphaSimple (k + 1) ^ 2 * thetaSimple (k + 3) ^ 2`. -/
@[simp] theorem adaNAGSimpleB_succ (k : ℕ) :
    adaNAGSimpleB (k + 1) = alphaSimple (k + 1) ^ 2 * thetaSimple (k + 3) ^ 2 := by rfl

/-- Definitional unfolding of `adaNAGSimpleB`. -/
theorem adaNAGSimpleB_def (k : ℕ) :
    adaNAGSimpleB k = Nat.casesOn k (alphaSimpleTilde0 * alphaSimple 0 * thetaSimple 2 ^ 2)
      fun m ↦ alphaSimple (m + 1) ^ 2 * thetaSimple (m + 3) ^ 2 := by
  cases k <;> rfl

/-- Exact value `adaNAGSimpleB 0 = 60 / 127`. -/
theorem adaNAGSimpleB_zero_eq : adaNAGSimpleB 0 = 60 / 127 := by
  rw [adaNAGSimpleB_zero, alphaSimpleTilde0_def, alphaSimple_zero, thetaSimple_eq]; norm_num

/-- Closed form `adaNAGSimpleB (k + 1) = ((k : ℝ) + 3) ^ 2 / 16`. -/
theorem adaNAGSimpleB_succ_eq (k : ℕ) : adaNAGSimpleB (k + 1) = ((k : ℝ) + 3) ^ 2 / 16 := by
  rw [adaNAGSimpleB_succ, ← mul_pow, alphaSimple_succ_mul_thetaSimple]; ring

/-- Positivity `0 < adaNAGSimpleB k`. -/
theorem adaNAGSimpleB_pos (k : ℕ) : 0 < adaNAGSimpleB k := by
  cases k with
  | zero => rw [adaNAGSimpleB_zero_eq]; norm_num
  | succ m => rw [adaNAGSimpleB_succ_eq]; positivity

/-- Key identity `ρ_k = (B_{k+1} + α_{k+1}² θ_{k+3}²) / A_k = 1` for all `k ≥ 0`. -/
theorem adaNAGSimple_rho_eq_one (k : ℕ) :
    (adaNAGSimpleB (k + 1) + alphaSimple (k + 1) ^ 2 * thetaSimple (k + 3) ^ 2) /
      adaNAGSimpleA k = 1 := by
  rw [adaNAGSimpleB_succ_eq, adaNAGSimpleA_eq, ← mul_pow, alphaSimple_succ_mul_thetaSimple]
  have h : ((k : ℝ) + 3) ^ 2 ≠ 0 := by positivity
  field_simp [h]; ring

/-- Unrelaxed step-size constant `C₂ = 5 / 59 = α₂² α₃ / (α₃ + α₂²)` for Simple AdaNAG. -/
def adaNAGSimpleConst : ℝ := 5 / 59

/-- Definitional unfolding of `adaNAGSimpleConst`. -/
theorem adaNAGSimpleConst_def : adaNAGSimpleConst = 5 / 59 := by rfl

/-- Formula identity `adaNAGSimpleConst = α₂² α₃ / (α₃ + α₂²)`. -/
theorem adaNAGSimpleConst_eq :
    adaNAGSimpleConst = alphaSimple 2 ^ 2 * alphaSimple 3 / (alphaSimple 3 + alphaSimple 2 ^ 2) :=
  by rw [adaNAGSimpleConst_def, alphaSimple_succ, alphaSimple_succ]; norm_num

/-- Tight step-size constant `C₁ = 9 / 127 = α₁² α₂ / (α₂ + α₁²)` governing all `k ≥ 1`. -/
def adaNAGSimpleConstTight : ℝ := 9 / 127

/-- Definitional unfolding of `adaNAGSimpleConstTight`. -/
theorem adaNAGSimpleConstTight_def : adaNAGSimpleConstTight = 9 / 127 := by rfl

/-- Formula identity `adaNAGSimpleConstTight = α₁² α₂ / (α₂ + α₁²)`. -/
theorem adaNAGSimpleConstTight_eq :
    adaNAGSimpleConstTight =
      alphaSimple 1 ^ 2 * alphaSimple 2 / (alphaSimple 2 + alphaSimple 1 ^ 2) := by
  rw [adaNAGSimpleConstTight_def, alphaSimple_succ, alphaSimple_succ]; norm_num

/-- Initial step ratio `r₀ = 635 / 1888` from `thm:main_simple`. -/
def adaNAGSimpleR0 : ℝ := 635 / 1888

/-- Definitional unfolding of `adaNAGSimpleR0`. -/
theorem adaNAGSimpleR0_def : adaNAGSimpleR0 = 635 / 1888 := by rfl

/-- First-step shrinking ratio `(α₀ / α₁) * (θ₂ / (θ₃ (θ₃ - 1))) = 320 / 381`. -/
theorem adaNAGSimple_step0_ratio_eq :
    (alphaSimple 0 / alphaSimple 1) * (thetaSimple 2 / (thetaSimple 3 * (thetaSimple 3 - 1))) =
      320 / 381 := by
  rw [alphaSimple_zero, alphaSimple_succ, thetaSimple_eq, thetaSimple_eq]; norm_num

/-- First-step curvature constant `adaNAGSimpleConst / α₁ = 50 / 177`. -/
theorem adaNAGSimple_step0_const_eq : adaNAGSimpleConst / alphaSimple 1 = 50 / 177 := by
  rw [adaNAGSimpleConst_def, alphaSimple_succ]; norm_num

/-- Exact matching identity `(320 / 381) * (635 / 1888) = 50 / 177`. -/
theorem adaNAGSimple_step0_match : (320 / 381 : ℝ) * adaNAGSimpleR0 = 50 / 177 := by
  rw [adaNAGSimpleR0_def]; norm_num

/-- Step-coefficient lower bound for `k ≥ 2`:
`5 / 59 ≤ α_k² α_{k+1} / (α_{k+1} + α_k²)`. -/
theorem adaNAGSimple_step_coeff_ge {k : ℕ} (hk : 2 ≤ k) :
    adaNAGSimpleConst ≤
      alphaSimple k ^ 2 * alphaSimple (k + 1) / (alphaSimple (k + 1) + alphaSimple k ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [adaNAGSimpleConst_def, show m + 2 = (m + 1) + 1 by omega, alphaSimple_succ,
    alphaSimple_succ]
  push_cast
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (m : ℝ) + 1 + 5 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 1 + 1 + 5 ≠ 0 := by positivity
  refine (le_div_iff₀ (by positivity)).mpr ?_
  field_simp [h1, h2]
  nlinarith [sq_nonneg (m : ℝ), mul_nonneg hm (sq_nonneg (m : ℝ))]

/-- Step-coefficient lower bound for all `k ≥ 1`:
`9 / 127 ≤ α_k² α_{k+1} / (α_{k+1} + α_k²)`. -/
theorem adaNAGSimple_step_coeff_ge_tight {k : ℕ} (hk : 1 ≤ k) :
    adaNAGSimpleConstTight ≤
      alphaSimple k ^ 2 * alphaSimple (k + 1) / (alphaSimple (k + 1) + alphaSimple k ^ 2) := by
  by_cases h2 : 2 ≤ k
  · exact (show adaNAGSimpleConstTight ≤ adaNAGSimpleConst by
      rw [adaNAGSimpleConstTight_def, adaNAGSimpleConst_def]; norm_num).trans
      (adaNAGSimple_step_coeff_ge h2)
  · have hk1 : k = 1 := by omega
    subst hk1; exact adaNAGSimpleConstTight_eq.le

/-- Generalized step inequality (a) ratio bound:
`α_{k+1} / α_{k+2} ≤ (A_k + α_{k+1} θ_{k+3}) / A_{k+1}`. -/
theorem adaNAGSimple_alpha_ratio_le_A_ratio (k : ℕ) :
    alphaSimple (k + 1) / alphaSimple (k + 2) ≤
      (adaNAGSimpleA k + alphaSimple (k + 1) * thetaSimple (k + 3)) / adaNAGSimpleA (k + 1) := by
  have hid : adaNAGSimpleA k + alphaSimple (k + 1) * thetaSimple (k + 3) =
      alphaSimple (k + 1) * thetaSimple (k + 3) ^ 2 := by rw [adaNAGSimpleA_def]; ring
  rw [hid, adaNAGSimpleA_def, mul_assoc (alphaSimple (k + 2))]
  have ha1 := alphaSimple_pos (k + 1); have ha2 := alphaSimple_pos (k + 2)
  have hth_pos : 0 < thetaSimple (k + 4) * (thetaSimple (k + 4) - 1) := by
    rw [thetaSimple_mul_sub_one_succ (k + 1)]; positivity
  rw [div_le_div_iff₀ ha2 (mul_pos ha2 hth_pos)]
  nlinarith [thetaSimple_mul_sub_one_le (k + 3), mul_pos ha1 ha2]

/-- Generalized step inequality (c) coefficient bound for `k = 0`:
`50 / 177 ≤ (A_0 / B_0 + 1)⁻¹`. -/
theorem adaNAGSimple_step_coeff_zero_le :
    (50 / 177 : ℝ) ≤ (adaNAGSimpleA 0 / adaNAGSimpleB 0 + 1)⁻¹ := by
  rw [adaNAGSimpleA_eq, adaNAGSimpleB_zero_eq]; norm_num

/-- Generalized step inequality (c) coefficient bound for `k ≥ 1`:
`α_{k+1}² / (α_{k+2} + α_{k+1}²) ≤ (A_{k+1} / B_{k+1} + 1)⁻¹`. -/
theorem adaNAGSimple_step_coeff_le_of_succ (k : ℕ) :
    alphaSimple (k + 1) ^ 2 / (alphaSimple (k + 2) + alphaSimple (k + 1) ^ 2) ≤
      (adaNAGSimpleA (k + 1) / adaNAGSimpleB (k + 1) + 1)⁻¹ := by
  have hB := adaNAGSimpleB_pos (k + 1); have hA := adaNAGSimpleA_pos (k + 1)
  have ha1 := alphaSimple_pos (k + 1); have ha2 := alphaSimple_pos (k + 2)
  have hth_le := thetaSimple_mul_sub_one_le (k + 3)
  have hAB : adaNAGSimpleA (k + 1) / adaNAGSimpleB (k + 1) ≤
      alphaSimple (k + 2) / alphaSimple (k + 1) ^ 2 := by
    rw [adaNAGSimpleA_def, mul_assoc (alphaSimple (k + 2)), adaNAGSimpleB_succ,
      div_le_div_iff₀ (mul_pos (sq_pos_of_pos ha1) (sq_pos_of_pos (thetaSimple_pos (k + 3))))
        (sq_pos_of_pos ha1)]
    have hmul := mul_le_mul_of_nonneg_left hth_le (mul_pos ha2 (sq_pos_of_pos ha1)).le
    linarith
  have heq : alphaSimple (k + 1) ^ 2 / (alphaSimple (k + 2) + alphaSimple (k + 1) ^ 2) =
      (alphaSimple (k + 2) / alphaSimple (k + 1) ^ 2 + 1)⁻¹ := by
    have hsum : alphaSimple (k + 2) + alphaSimple (k + 1) ^ 2 ≠ 0 := by positivity
    field_simp [ha1.ne', hsum]
  rw [heq]; exact inv_anti₀ (by positivity) (by linarith)

/-- Partial sum lower bound `k (k² + 10k + 33) / 12 ≤ ∑ i ∈ Icc 1 k, θ_{i+3} (θ_{i+3} - 1)`. -/
theorem poly_le_sum_Icc_thetaSimple_mul_sub_one (k : ℕ) :
    (k : ℝ) * ((k : ℝ) ^ 2 + 10 * (k : ℝ) + 33) / 12 ≤
      ∑ i ∈ Finset.Icc 1 k, thetaSimple (i + 3) * (thetaSimple (i + 3) - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), thetaSimple_mul_sub_one_succ]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    push_cast; nlinarith

end WeightsAndConstants

section Algorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Iterate state `(x_k, z_k, s_k)` for Simple AdaNAG (`alg:AdaNAG-S`). -/
structure AdaNAGSimpleState (E : Type*) where
  /-- Primary iterate `x_k`. -/
  x : E
  /-- Auxiliary iterate `z_k`. -/
  z : E
  /-- Adaptive step size `s_k`. -/
  s : ℝ

/-- Single iteration of formula-consistent Simple AdaNAG (`alg:AdaNAG-S`) from state `st` at step
index `k`. -/
def adaNAGSimpleStep (f : E → ℝ) (g : E → E) (k : ℕ) (st : AdaNAGSimpleState E) :
    AdaNAGSimpleState E :=
  let y := st.x - st.s • g st.x
  let zNext := st.z - (st.s * alphaSimple k * thetaSimple (k + 2)) • g st.x
  let xNext := (1 - 1 / thetaSimple (k + 3)) • y + (1 / thetaSimple (k + 3)) • zNext
  let LNext := stepLipEst f g st.x xNext
  let sNext :=
    match k with
    | 0 => adaMinInv ((320 / 381 : ℝ) * st.s) (50 / 177) LNext
    | m + 1 => adaMinInv
        ((alphaSimple (m + 1) / alphaSimple (m + 2)) * st.s)
        (alphaSimple (m + 1) ^ 2 / (alphaSimple (m + 2) + alphaSimple (m + 1) ^ 2)) LNext
  ⟨xNext, zNext, sNext⟩

/-- Iterate sequence `k ↦ (x_k, z_k, s_k)` generated by Simple AdaNAG (`alg:AdaNAG-S`). -/
def adaNAGSimpleIter (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) : ℕ → AdaNAGSimpleState E
  | 0 => ⟨x₀, x₀, s₀⟩
  | k + 1 => adaNAGSimpleStep f g k (adaNAGSimpleIter f g x₀ s₀ k)

/-- Primary iterate `x_k` of Simple AdaNAG. -/
def adaNAGSimpleX (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (k : ℕ) : E :=
  (adaNAGSimpleIter f g x₀ s₀ k).x

/-- Auxiliary iterate `z_k` of Simple AdaNAG. -/
def adaNAGSimpleZ (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (k : ℕ) : E :=
  (adaNAGSimpleIter f g x₀ s₀ k).z

/-- Adaptive step size `s_k` of Simple AdaNAG. -/
def adaNAGSimpleS (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (k : ℕ) : ℝ :=
  (adaNAGSimpleIter f g x₀ s₀ k).s

/-- Intermediate gradient step `y_{k+1} = x_k - s_k • g (x_k)` of Simple AdaNAG. -/
def adaNAGSimpleY (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (k : ℕ) : E :=
  adaNAGSimpleX f g x₀ s₀ k - adaNAGSimpleS f g x₀ s₀ k • g (adaNAGSimpleX f g x₀ s₀ k)

/-- Curvature estimate `L_{k+1} = stepLipEst f g (x_k) (x_{k+1})` of Simple AdaNAG. -/
def adaNAGSimpleL (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (k : ℕ) : ℝ :=
  stepLipEst f g (adaNAGSimpleX f g x₀ s₀ k) (adaNAGSimpleX f g x₀ s₀ (k + 1))

/-- Definitional unfolding of `adaNAGSimpleX`. -/
theorem adaNAGSimpleX_def (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (k : ℕ) :
    adaNAGSimpleX f g x₀ s₀ k = (adaNAGSimpleIter f g x₀ s₀ k).x := by rfl

/-- Definitional unfolding of `adaNAGSimpleZ`. -/
theorem adaNAGSimpleZ_def (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (k : ℕ) :
    adaNAGSimpleZ f g x₀ s₀ k = (adaNAGSimpleIter f g x₀ s₀ k).z := by rfl

/-- Definitional unfolding of `adaNAGSimpleS`. -/
theorem adaNAGSimpleS_def (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (k : ℕ) :
    adaNAGSimpleS f g x₀ s₀ k = (adaNAGSimpleIter f g x₀ s₀ k).s := by rfl

/-- Definitional unfolding of `adaNAGSimpleY`. -/
theorem adaNAGSimpleY_def (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (k : ℕ) :
    adaNAGSimpleY f g x₀ s₀ k =
      adaNAGSimpleX f g x₀ s₀ k - adaNAGSimpleS f g x₀ s₀ k • g (adaNAGSimpleX f g x₀ s₀ k) :=
  by rfl

/-- Definitional unfolding of `adaNAGSimpleL`. -/
theorem adaNAGSimpleL_def (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (k : ℕ) :
    adaNAGSimpleL f g x₀ s₀ k =
      stepLipEst f g (adaNAGSimpleX f g x₀ s₀ k) (adaNAGSimpleX f g x₀ s₀ (k + 1)) := by rfl

/-- Initial primary iterate `adaNAGSimpleX ... 0 = x₀`. -/
@[simp] theorem adaNAGSimpleX_zero (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) :
    adaNAGSimpleX f g x₀ s₀ 0 = x₀ := by rfl

/-- Initial auxiliary iterate `adaNAGSimpleZ ... 0 = x₀`. -/
@[simp] theorem adaNAGSimpleZ_zero (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) :
    adaNAGSimpleZ f g x₀ s₀ 0 = x₀ := by rfl

/-- Initial step size `adaNAGSimpleS ... 0 = s₀`. -/
@[simp] theorem adaNAGSimpleS_zero (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) :
    adaNAGSimpleS f g x₀ s₀ 0 = s₀ := by rfl

/-- Recurrence for `z_{k+1}` in Simple AdaNAG. -/
theorem adaNAGSimpleZ_succ (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (k : ℕ) :
    adaNAGSimpleZ f g x₀ s₀ (k + 1) = adaNAGSimpleZ f g x₀ s₀ k -
      (adaNAGSimpleS f g x₀ s₀ k * alphaSimple k * thetaSimple (k + 2)) •
        g (adaNAGSimpleX f g x₀ s₀ k) := by rfl

/-- Recurrence for `x_{k+1}` in Simple AdaNAG. -/
theorem adaNAGSimpleX_succ (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (k : ℕ) :
    adaNAGSimpleX f g x₀ s₀ (k + 1) =
      (1 - 1 / thetaSimple (k + 3)) • adaNAGSimpleY f g x₀ s₀ k +
        (1 / thetaSimple (k + 3)) • adaNAGSimpleZ f g x₀ s₀ (k + 1) := by rfl

/-- First adaptive step size `s₁` in Simple AdaNAG. -/
theorem adaNAGSimpleS_one (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) :
    adaNAGSimpleS f g x₀ s₀ 1 =
      adaMinInv ((320 / 381 : ℝ) * s₀) (50 / 177) (adaNAGSimpleL f g x₀ s₀ 0) := by rfl

/-- Adaptive step size `s_{k+2}` (`k ≥ 0`) in Simple AdaNAG. -/
theorem adaNAGSimpleS_succ_succ (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (k : ℕ) :
    adaNAGSimpleS f g x₀ s₀ (k + 2) = adaMinInv
      ((alphaSimple (k + 1) / alphaSimple (k + 2)) * adaNAGSimpleS f g x₀ s₀ (k + 1))
      (alphaSimple (k + 1) ^ 2 / (alphaSimple (k + 2) + alphaSimple (k + 1) ^ 2))
      (adaNAGSimpleL f g x₀ s₀ (k + 1)) := by rfl

/-- Algebraic identity `x_{k+1} - z_{k+1} = -(θ_{k+3} - 1) • (x_{k+1} - x_k + s_k • g x_k)`. -/
theorem adaNAGSimpleX_sub_adaNAGSimpleZ_succ (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (k : ℕ) :
    adaNAGSimpleX f g x₀ s₀ (k + 1) - adaNAGSimpleZ f g x₀ s₀ (k + 1) =
      -((thetaSimple (k + 3) - 1) •
        (adaNAGSimpleX f g x₀ s₀ (k + 1) - adaNAGSimpleX f g x₀ s₀ k +
          adaNAGSimpleS f g x₀ s₀ k • g (adaNAGSimpleX f g x₀ s₀ k))) := by
  set th := thetaSimple (k + 3)
  have hth : th ≠ 0 := (thetaSimple_pos (k + 3)).ne'
  have hx := adaNAGSimpleX_succ f g x₀ s₀ k
  have h3 : (th - 1) • (adaNAGSimpleY f g x₀ s₀ k - adaNAGSimpleX f g x₀ s₀ (k + 1)) =
      adaNAGSimpleX f g x₀ s₀ (k + 1) - adaNAGSimpleZ f g x₀ s₀ (k + 1) := by
    rw [show adaNAGSimpleY f g x₀ s₀ k - adaNAGSimpleX f g x₀ s₀ (k + 1) =
        (1 / th) • (adaNAGSimpleY f g x₀ s₀ k - adaNAGSimpleZ f g x₀ s₀ (k + 1)) by
          rw [hx]; module,
      show adaNAGSimpleX f g x₀ s₀ (k + 1) - adaNAGSimpleZ f g x₀ s₀ (k + 1) =
        (1 - 1 / th) • (adaNAGSimpleY f g x₀ s₀ k - adaNAGSimpleZ f g x₀ s₀ (k + 1)) by
          rw [hx]; module,
      smul_smul]; congr 1; field_simp [hth]
  have hy : adaNAGSimpleY f g x₀ s₀ k - adaNAGSimpleX f g x₀ s₀ (k + 1) =
      -(adaNAGSimpleX f g x₀ s₀ (k + 1) - adaNAGSimpleX f g x₀ s₀ k +
        adaNAGSimpleS f g x₀ s₀ k • g (adaNAGSimpleX f g x₀ s₀ k)) := by
    rw [adaNAGSimpleY_def]; module
  rw [← h3, hy, smul_neg]

/-- Nonnegativity `0 ≤ adaNAGSimpleL f g x₀ s₀ k`. -/
theorem adaNAGSimpleL_nonneg {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) (x₀ : E) (s₀ : ℝ) (k : ℕ) : 0 ≤ adaNAGSimpleL f g x₀ s₀ k :=
  stepLipEst_nonneg hconv hf.hasFDerivAt _ _

/-- Positivity `0 < adaNAGSimpleS f g x₀ s₀ k` for all `k` when `0 < s₀`. -/
theorem adaNAGSimpleS_pos {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) (x₀ : E) {s₀ : ℝ} (hs₀ : 0 < s₀) (k : ℕ) :
    0 < adaNAGSimpleS f g x₀ s₀ k := by
  induction k with
  | zero => simpa using hs₀
  | succ m _ =>
    cases m with
    | zero =>
      rw [adaNAGSimpleS_one]
      exact adaMinInv_pos (by positivity) (by norm_num) (adaNAGSimpleL_nonneg hconv hf x₀ s₀ 0)
    | succ n =>
      rw [adaNAGSimpleS_succ_succ]
      have := alphaSimple_pos (n + 1); have := alphaSimple_pos (n + 2)
      exact adaMinInv_pos (by positivity) (by positivity)
        (adaNAGSimpleL_nonneg hconv hf x₀ s₀ (n + 1))

/-- Step-size monotonicity `s_{k+1} ≤ s_k` for all `k ≥ 0`. -/
theorem adaNAGSimpleS_succ_le {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) (x₀ : E) {s₀ : ℝ} (hs₀ : 0 < s₀) (k : ℕ) :
    adaNAGSimpleS f g x₀ s₀ (k + 1) ≤ adaNAGSimpleS f g x₀ s₀ k := by
  cases k with
  | zero =>
    rw [adaNAGSimpleS_one, adaNAGSimpleS_zero]
    exact (adaMinInv_le_left _ _ _).trans (by linarith)
  | succ m =>
    rw [adaNAGSimpleS_succ_succ]
    refine (adaMinInv_le_left _ _ _).trans ?_
    have hrat : alphaSimple (m + 1) / alphaSimple (m + 2) ≤ 1 :=
      (div_le_one (alphaSimple_pos (m + 2))).mpr (alphaSimple_mono_of_pos (by omega) (by omega))
    simpa using mul_le_mul_of_nonneg_right hrat (adaNAGSimpleS_pos hconv hf x₀ hs₀ (m + 1)).le

/-- Antitonicity `Antitone (adaNAGSimpleS f g x₀ s₀)`. -/
theorem adaNAGSimpleS_antitone {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) (x₀ : E) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    Antitone (adaNAGSimpleS f g x₀ s₀) :=
  antitone_nat_of_succ_le (adaNAGSimpleS_succ_le hconv hf x₀ hs₀)

/-- Curvature sequence `j ↦ if j = 0 then L₀ else L_j` for Simple AdaNAG. -/
def adaNAGSimpleLSeq (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ L₀ : ℝ) : ℕ → ℝ
  | 0 => L₀
  | k + 1 => adaNAGSimpleL f g x₀ s₀ k

/-- Running minimum `S_k = min { 1 / L₀, 1 / L₁, ..., 1 / L_k }` for Simple AdaNAG. -/
def adaNAGSimpleBigS (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ L₀ : ℝ) (k : ℕ) : ℝ :=
  recInvMin (adaNAGSimpleLSeq f g x₀ s₀ L₀) k

/-- Definitional unfolding of `adaNAGSimpleBigS`. -/
theorem adaNAGSimpleBigS_def (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ L₀ : ℝ) (k : ℕ) :
    adaNAGSimpleBigS f g x₀ s₀ L₀ k = recInvMin (adaNAGSimpleLSeq f g x₀ s₀ L₀) k := by rfl

/-- At `k = 0`, `adaNAGSimpleBigS ... 0 = L₀⁻¹`. -/
@[simp] theorem adaNAGSimpleBigS_zero (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ L₀ : ℝ) :
    adaNAGSimpleBigS f g x₀ s₀ L₀ 0 = L₀⁻¹ := by
  rw [adaNAGSimpleBigS_def, recInvMin_zero]; rfl

/-- Recurrence `adaNAGSimpleBigS ... (k + 1) = adaMinInv (adaNAGSimpleBigS ... k) 1 L_{k+1}`. -/
theorem adaNAGSimpleBigS_succ (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ L₀ : ℝ) (k : ℕ) :
    adaNAGSimpleBigS f g x₀ s₀ L₀ (k + 1) =
      adaMinInv (adaNAGSimpleBigS f g x₀ s₀ L₀ k) 1 (adaNAGSimpleL f g x₀ s₀ k) := by
  rw [adaNAGSimpleBigS_def, adaNAGSimpleBigS_def, recInvMin_succ]; rfl

/-- Positivity `0 < S_k` when `0 < L₀`. -/
theorem adaNAGSimpleBigS_pos {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) (x₀ : E) (s₀ : ℝ) {L₀ : ℝ} (hL₀ : 0 < L₀) (k : ℕ) :
    0 < adaNAGSimpleBigS f g x₀ s₀ L₀ k :=
  recInvMin_pos hL₀ k fun j _ ↦ match j with
    | 0 => hL₀.le
    | m + 1 => adaNAGSimpleL_nonneg hconv hf x₀ s₀ m

/-- Global `L`-smooth lower bound `1 / L ≤ S_k` when `0 < L₀ ≤ L`. -/
theorem one_div_le_adaNAGSimpleBigS_of_hasLipschitzGrad {f : E → ℝ} {g : E → E} {L : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hL : 0 < L) (x₀ : E) (s₀ : ℝ) {L₀ : ℝ} (hL₀ : 0 < L₀) (hL₀_le : L₀ ≤ L) (k : ℕ) :
    1 / L ≤ adaNAGSimpleBigS f g x₀ s₀ L₀ k :=
  one_div_le_recInvMin hL₀ hL k
    (fun j _ ↦ match j with
      | 0 => hL₀.le
      | m + 1 =>
          adaNAGSimpleL_nonneg hconv (IsLocallySmooth.of_hasLipschitzGrad hsmooth) x₀ s₀ m)
    (fun j _ ↦ match j with
      | 0 => hL₀_le
      | _ + 1 => stepLipEst_le_of_hasLipschitzGrad hL hconv hsmooth _ _)

end Algorithm

section Lyapunov

variable {E : Type*} [NormedAddCommGroup E]

/-- Initial Lyapunov value `V_{-1}` for Simple AdaNAG. -/
def adaNAGSimpleVM1 (g : E → E) (x₀ : E) (s₀ : ℝ) (xStar : E) : ℝ :=
  (1 / 2) * ‖x₀ - xStar‖ ^ 2 +
    (1 / 2) * s₀ ^ 2 * (alphaSimpleTilde0 + alphaSimple 0) * alphaSimple 0 *
      thetaSimple 2 ^ 2 * ‖g x₀‖ ^ 2

/-- Definitional unfolding of `adaNAGSimpleVM1`. -/
theorem adaNAGSimpleVM1_def (g : E → E) (x₀ : E) (s₀ : ℝ) (xStar : E) :
    adaNAGSimpleVM1 g x₀ s₀ xStar =
      (1 / 2) * ‖x₀ - xStar‖ ^ 2 +
        (1 / 2) * s₀ ^ 2 * (alphaSimpleTilde0 + alphaSimple 0) * alphaSimple 0 *
          thetaSimple 2 ^ 2 * ‖g x₀‖ ^ 2 := by rfl

end Lyapunov

section LyapunovAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lyapunov function `V_k` for Simple AdaNAG. -/
def adaNAGSimpleV (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (xStar : E) (k : ℕ) : ℝ :=
  adaNAGSimpleS f g x₀ s₀ (k + 1) * adaNAGSimpleA k * (f (adaNAGSimpleX f g x₀ s₀ k) - f xStar) +
    (1 / 2) * adaNAGSimpleS f g x₀ s₀ k ^ 2 * adaNAGSimpleB k *
      ‖g (adaNAGSimpleX f g x₀ s₀ k)‖ ^ 2 +
    (1 / 2) * ‖adaNAGSimpleZ f g x₀ s₀ (k + 1) - xStar‖ ^ 2

/-- Definitional unfolding of `adaNAGSimpleV`. -/
theorem adaNAGSimpleV_def (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (xStar : E) (k : ℕ) :
    adaNAGSimpleV f g x₀ s₀ xStar k =
      adaNAGSimpleS f g x₀ s₀ (k + 1) * adaNAGSimpleA k *
          (f (adaNAGSimpleX f g x₀ s₀ k) - f xStar) +
        (1 / 2) * adaNAGSimpleS f g x₀ s₀ k ^ 2 * adaNAGSimpleB k *
          ‖g (adaNAGSimpleX f g x₀ s₀ k)‖ ^ 2 +
        (1 / 2) * ‖adaNAGSimpleZ f g x₀ s₀ (k + 1) - xStar‖ ^ 2 := by rfl

/-- Nonnegativity `0 ≤ adaNAGSimpleV ... k`. -/
theorem adaNAGSimpleV_nonneg {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) (x₀ : E) {xStar : E} (hmin : IsMinOn f univ xStar)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (k : ℕ) : 0 ≤ adaNAGSimpleV f g x₀ s₀ xStar k := by
  rw [adaNAGSimpleV_def]
  have hs := adaNAGSimpleS_pos hconv hf x₀ hs₀ (k + 1)
  have hA := adaNAGSimpleA_pos k; have hB := adaNAGSimpleB_pos k
  have hfmin : 0 ≤ f (adaNAGSimpleX f g x₀ s₀ k) - f xStar := sub_nonneg.mpr (hmin (mem_univ _))
  positivity

/-- Quadratic form `Q_k` for Simple AdaNAG. -/
def adaNAGSimpleQuadQ (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (k : ℕ) : ℝ :=
  -(adaNAGSimpleS f g x₀ s₀ (k + 1) * adaNAGSimpleA k / (2 * adaNAGSimpleL f g x₀ s₀ k)) *
    ((1 - ((adaNAGSimpleB (k + 1) + alphaSimple (k + 1) ^ 2 * thetaSimple (k + 3) ^ 2) /
          adaNAGSimpleA k) *
        adaNAGSimpleS f g x₀ s₀ (k + 1) * adaNAGSimpleL f g x₀ s₀ k) *
        ‖g (adaNAGSimpleX f g x₀ s₀ (k + 1))‖ ^ 2 -
      2 * (1 - adaNAGSimpleS f g x₀ s₀ k * adaNAGSimpleL f g x₀ s₀ k) *
        ⟪g (adaNAGSimpleX f g x₀ s₀ (k + 1)), g (adaNAGSimpleX f g x₀ s₀ k)⟫_ℝ +
      (1 + (adaNAGSimpleB k / adaNAGSimpleA k) *
        (adaNAGSimpleS f g x₀ s₀ k ^ 2 / adaNAGSimpleS f g x₀ s₀ (k + 1)) *
        adaNAGSimpleL f g x₀ s₀ k) *
        ‖g (adaNAGSimpleX f g x₀ s₀ k)‖ ^ 2)

/-- Definitional unfolding of `adaNAGSimpleQuadQ`. -/
theorem adaNAGSimpleQuadQ_def (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (k : ℕ) :
    adaNAGSimpleQuadQ f g x₀ s₀ k =
      -(adaNAGSimpleS f g x₀ s₀ (k + 1) * adaNAGSimpleA k / (2 * adaNAGSimpleL f g x₀ s₀ k)) *
        ((1 - ((adaNAGSimpleB (k + 1) + alphaSimple (k + 1) ^ 2 * thetaSimple (k + 3) ^ 2) /
              adaNAGSimpleA k) *
            adaNAGSimpleS f g x₀ s₀ (k + 1) * adaNAGSimpleL f g x₀ s₀ k) *
            ‖g (adaNAGSimpleX f g x₀ s₀ (k + 1))‖ ^ 2 -
          2 * (1 - adaNAGSimpleS f g x₀ s₀ k * adaNAGSimpleL f g x₀ s₀ k) *
            ⟪g (adaNAGSimpleX f g x₀ s₀ (k + 1)), g (adaNAGSimpleX f g x₀ s₀ k)⟫_ℝ +
          (1 + (adaNAGSimpleB k / adaNAGSimpleA k) *
            (adaNAGSimpleS f g x₀ s₀ k ^ 2 / adaNAGSimpleS f g x₀ s₀ (k + 1)) *
            adaNAGSimpleL f g x₀ s₀ k) *
            ‖g (adaNAGSimpleX f g x₀ s₀ k)‖ ^ 2) := by rfl

private theorem adaNAGSimple_stepsize_ineq_c {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) (x₀ : E) (s₀ : ℝ) {k : ℕ} (hL : adaNAGSimpleL f g x₀ s₀ k ≠ 0) :
    adaNAGSimpleS f g x₀ s₀ (k + 1) ≤
      (adaNAGSimpleA k / adaNAGSimpleB k + 1)⁻¹ / adaNAGSimpleL f g x₀ s₀ k := by
  have hL_pos : 0 < adaNAGSimpleL f g x₀ s₀ k :=
    lt_of_le_of_ne (adaNAGSimpleL_nonneg hconv hf x₀ s₀ k) (Ne.symm hL)
  cases k with
  | zero =>
    rw [adaNAGSimpleS_one]
    exact (adaMinInv_le_div hL).trans
      (div_le_div_of_nonneg_right adaNAGSimple_step_coeff_zero_le hL_pos.le)
  | succ m =>
    rw [adaNAGSimpleS_succ_succ]
    exact (adaMinInv_le_div hL).trans
      (div_le_div_of_nonneg_right (adaNAGSimple_step_coeff_le_of_succ m) hL_pos.le)

private theorem adaNAGSimple_lyapunov_diff_base (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ)
    (xStar : E) (k : ℕ) :
    adaNAGSimpleV f g x₀ s₀ xStar (k + 1) - adaNAGSimpleV f g x₀ s₀ xStar k =
      (adaNAGSimpleS f g x₀ s₀ (k + 1) *
          (adaNAGSimpleA k + alphaSimple (k + 1) * thetaSimple (k + 3)) -
        adaNAGSimpleS f g x₀ s₀ (k + 2) * adaNAGSimpleA (k + 1)) *
        (f xStar - f (adaNAGSimpleX f g x₀ s₀ (k + 1))) +
      adaNAGSimpleS f g x₀ s₀ (k + 1) * alphaSimple (k + 1) * thetaSimple (k + 3) *
        (f (adaNAGSimpleX f g x₀ s₀ (k + 1)) - f xStar -
          ⟪g (adaNAGSimpleX f g x₀ s₀ (k + 1)),
            adaNAGSimpleX f g x₀ s₀ (k + 1) - xStar⟫_ℝ) +
      adaNAGSimpleS f g x₀ s₀ (k + 1) * adaNAGSimpleA k *
        (f (adaNAGSimpleX f g x₀ s₀ (k + 1)) - f (adaNAGSimpleX f g x₀ s₀ k) +
          ⟪g (adaNAGSimpleX f g x₀ s₀ (k + 1)),
            adaNAGSimpleX f g x₀ s₀ k - adaNAGSimpleX f g x₀ s₀ (k + 1)⟫_ℝ) +
      ((1 / 2) * adaNAGSimpleS f g x₀ s₀ (k + 1) ^ 2 *
          (adaNAGSimpleB (k + 1) + alphaSimple (k + 1) ^ 2 * thetaSimple (k + 3) ^ 2) *
          ‖g (adaNAGSimpleX f g x₀ s₀ (k + 1))‖ ^ 2 -
        (1 / 2) * adaNAGSimpleS f g x₀ s₀ k ^ 2 * adaNAGSimpleB k *
          ‖g (adaNAGSimpleX f g x₀ s₀ k)‖ ^ 2 -
        adaNAGSimpleS f g x₀ s₀ k * adaNAGSimpleS f g x₀ s₀ (k + 1) * adaNAGSimpleA k *
          ⟪g (adaNAGSimpleX f g x₀ s₀ (k + 1)), g (adaNAGSimpleX f g x₀ s₀ k)⟫_ℝ) := by
  set xk := adaNAGSimpleX f g x₀ s₀ k; set xkp1 := adaNAGSimpleX f g x₀ s₀ (k + 1)
  set zk1 := adaNAGSimpleZ f g x₀ s₀ (k + 1); set sk := adaNAGSimpleS f g x₀ s₀ k
  set sk1 := adaNAGSimpleS f g x₀ s₀ (k + 1); set sk2 := adaNAGSimpleS f g x₀ s₀ (k + 2)
  set a := alphaSimple (k + 1); set th := thetaSimple (k + 3)
  set Ak := adaNAGSimpleA k; set Ak1 := adaNAGSimpleA (k + 1)
  set Bk := adaNAGSimpleB k; set Bk1 := adaNAGSimpleB (k + 1)
  have hz_diff : (1 / 2 : ℝ) * ‖adaNAGSimpleZ f g x₀ s₀ (k + 2) - xStar‖ ^ 2 -
      (1 / 2 : ℝ) * ‖zk1 - xStar‖ ^ 2 =
      -(sk1 * a * th) * ⟪g xkp1, zk1 - xStar⟫_ℝ +
        (1 / 2 : ℝ) * sk1 ^ 2 * a ^ 2 * th ^ 2 * ‖g xkp1‖ ^ 2 := by
    have hz : adaNAGSimpleZ f g x₀ s₀ (k + 2) - xStar =
        (zk1 - xStar) - (sk1 * a * th) • g xkp1 := by rw [adaNAGSimpleZ_succ]; abel
    rw [hz, norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm (zk1 - xStar) (g xkp1),
      Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hinner_split : ⟪g xkp1, zk1 - xStar⟫_ℝ =
      ⟪g xkp1, xkp1 - xStar⟫_ℝ - ⟪g xkp1, xkp1 - zk1⟫_ℝ := by
    rw [show zk1 - xStar = (xkp1 - xStar) - (xkp1 - zk1) by abel, inner_sub_right]
  have hxz : ⟪g xkp1, xkp1 - zk1⟫_ℝ =
      -(th - 1) * (⟪g xkp1, xkp1 - xk⟫_ℝ + sk * ⟪g xkp1, g xk⟫_ℝ) := by
    rw [adaNAGSimpleX_sub_adaNAGSimpleZ_succ f g x₀ s₀ k, inner_neg_right, inner_smul_right,
      inner_add_right, inner_smul_right]; ring
  have hstep : sk1 * a * th * ⟪g xkp1, xkp1 - zk1⟫_ℝ =
      sk1 * Ak * ⟪g xkp1, xk - xkp1⟫_ℝ - sk * sk1 * Ak * ⟪g xkp1, g xk⟫_ℝ := by
    have hAk_eq : a * th * (th - 1) = Ak := by rfl
    rw [hxz, show ⟪g xkp1, xk - xkp1⟫_ℝ = -⟪g xkp1, xkp1 - xk⟫_ℝ by
      rw [← neg_sub xkp1 xk, inner_neg_right], ← hAk_eq]
    ring
  have hz_eq : (1 / 2 : ℝ) * ‖adaNAGSimpleZ f g x₀ s₀ (k + 2) - xStar‖ ^ 2 =
      (1 / 2 : ℝ) * ‖zk1 - xStar‖ ^ 2 - (sk1 * a * th) * ⟪g xkp1, xkp1 - xStar⟫_ℝ +
        sk1 * Ak * ⟪g xkp1, xk - xkp1⟫_ℝ - sk * sk1 * Ak * ⟪g xkp1, g xk⟫_ℝ +
        (1 / 2 : ℝ) * sk1 ^ 2 * a ^ 2 * th ^ 2 * ‖g xkp1‖ ^ 2 := by
    rw [hinner_split] at hz_diff; linarith [hz_diff, hstep]
  rw [adaNAGSimpleV_def, adaNAGSimpleV_def]
  change (sk2 * Ak1 * (f xkp1 - f xStar) + (1 / 2 : ℝ) * sk1 ^ 2 * Bk1 * ‖g xkp1‖ ^ 2 +
      (1 / 2 : ℝ) * ‖adaNAGSimpleZ f g x₀ s₀ (k + 2) - xStar‖ ^ 2) -
      (sk1 * Ak * (f xk - f xStar) + (1 / 2 : ℝ) * sk ^ 2 * Bk * ‖g xk‖ ^ 2 +
      (1 / 2 : ℝ) * ‖zk1 - xStar‖ ^ 2) = _
  rw [hz_eq]; ring

private theorem adaNAGSimple_lyapunov_first_three_nonpos {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hf : IsLocallySmooth f g) (x₀ : E) {xStar : E}
    (hmin : IsMinOn f univ xStar) {s₀ : ℝ} (hs₀ : 0 < s₀) (k : ℕ) :
    (adaNAGSimpleS f g x₀ s₀ (k + 1) *
        (adaNAGSimpleA k + alphaSimple (k + 1) * thetaSimple (k + 3)) -
      adaNAGSimpleS f g x₀ s₀ (k + 2) * adaNAGSimpleA (k + 1)) *
      (f xStar - f (adaNAGSimpleX f g x₀ s₀ (k + 1))) ≤ 0 ∧
    adaNAGSimpleS f g x₀ s₀ (k + 1) * alphaSimple (k + 1) * thetaSimple (k + 3) *
      (f (adaNAGSimpleX f g x₀ s₀ (k + 1)) - f xStar -
        ⟪g (adaNAGSimpleX f g x₀ s₀ (k + 1)),
          adaNAGSimpleX f g x₀ s₀ (k + 1) - xStar⟫_ℝ) ≤ 0 := by
  have hs1 := adaNAGSimpleS_pos hconv hf x₀ hs₀ (k + 1)
  have hA1 := adaNAGSimpleA_pos (k + 1)
  refine ⟨?_, ?_⟩
  · have hs2 : adaNAGSimpleS f g x₀ s₀ (k + 2) ≤
        ((adaNAGSimpleA k + alphaSimple (k + 1) * thetaSimple (k + 3)) /
          adaNAGSimpleA (k + 1)) * adaNAGSimpleS f g x₀ s₀ (k + 1) := by
      rw [adaNAGSimpleS_succ_succ]
      exact (adaMinInv_le_left _ _ _).trans
        (mul_le_mul_of_nonneg_right (adaNAGSimple_alpha_ratio_le_A_ratio k) hs1.le)
    have hmul : adaNAGSimpleS f g x₀ s₀ (k + 2) * adaNAGSimpleA (k + 1) ≤
        adaNAGSimpleS f g x₀ s₀ (k + 1) *
          (adaNAGSimpleA k + alphaSimple (k + 1) * thetaSimple (k + 3)) :=
      (mul_le_mul_of_nonneg_right hs2 hA1.le).trans_eq (by field_simp [hA1.ne'])
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hmul)
      (sub_nonpos.mpr (hmin (mem_univ _)))
  · have htan := hconv.add_inner_le_of_hasFDerivAt
      (hf.hasFDerivAt (adaNAGSimpleX f g x₀ s₀ (k + 1))) xStar
    rw [show xStar - adaNAGSimpleX f g x₀ s₀ (k + 1) =
      -(adaNAGSimpleX f g x₀ s₀ (k + 1) - xStar) by abel, inner_neg_right] at htan
    have := alphaSimple_pos (k + 1); have := thetaSimple_pos (k + 3)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

private theorem adaNAGSimple_lyapunov_diff_le_quadQ {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hf : IsLocallySmooth f g) (x₀ : E) {xStar : E}
    (hmin : IsMinOn f univ xStar) {s₀ : ℝ} (hs₀ : 0 < s₀) {k : ℕ}
    (hL : adaNAGSimpleL f g x₀ s₀ k ≠ 0) :
    adaNAGSimpleV f g x₀ s₀ xStar (k + 1) - adaNAGSimpleV f g x₀ s₀ xStar k ≤
      adaNAGSimpleQuadQ f g x₀ s₀ k := by
  have hs1 := adaNAGSimpleS_pos hconv hf x₀ hs₀ (k + 1)
  have hA := adaNAGSimpleA_pos k
  obtain ⟨hterm1, hterm2⟩ := adaNAGSimple_lyapunov_first_three_nonpos hconv hf x₀ hmin hs₀ k
  have hne : g (adaNAGSimpleX f g x₀ s₀ k) ≠ g (adaNAGSimpleX f g x₀ s₀ (k + 1)) :=
    fun heq ↦ hL ((stepLipEst_eq_zero_iff hconv hf _ _).mpr heq)
  have hterm3 : adaNAGSimpleS f g x₀ s₀ (k + 1) * adaNAGSimpleA k *
      (f (adaNAGSimpleX f g x₀ s₀ (k + 1)) - f (adaNAGSimpleX f g x₀ s₀ k) +
        ⟪g (adaNAGSimpleX f g x₀ s₀ (k + 1)),
          adaNAGSimpleX f g x₀ s₀ k - adaNAGSimpleX f g x₀ s₀ (k + 1)⟫_ℝ +
        (1 / (2 * adaNAGSimpleL f g x₀ s₀ k)) *
          ‖g (adaNAGSimpleX f g x₀ s₀ k) - g (adaNAGSimpleX f g x₀ s₀ (k + 1))‖ ^ 2) = 0 := by
    rw [one_div_mul_eq_div, adaNAGSimpleL_def, (stepLipEst_spec_of_grad_ne hconv hf hne).2.2,
      mul_zero]
  have hnorm : ‖g (adaNAGSimpleX f g x₀ s₀ k) - g (adaNAGSimpleX f g x₀ s₀ (k + 1))‖ ^ 2 =
      ‖g (adaNAGSimpleX f g x₀ s₀ k)‖ ^ 2 -
        2 * ⟪g (adaNAGSimpleX f g x₀ s₀ (k + 1)), g (adaNAGSimpleX f g x₀ s₀ k)⟫_ℝ +
        ‖g (adaNAGSimpleX f g x₀ s₀ (k + 1))‖ ^ 2 := by rw [norm_sub_sq_real, real_inner_comm]
  have hbase := adaNAGSimple_lyapunov_diff_base f g x₀ s₀ xStar k
  have hquad_eq : adaNAGSimpleS f g x₀ s₀ (k + 1) * adaNAGSimpleA k *
      (1 / (2 * adaNAGSimpleL f g x₀ s₀ k)) *
        ‖g (adaNAGSimpleX f g x₀ s₀ k) - g (adaNAGSimpleX f g x₀ s₀ (k + 1))‖ ^ 2 +
      adaNAGSimpleQuadQ f g x₀ s₀ k =
      ((1 / 2) * adaNAGSimpleS f g x₀ s₀ (k + 1) ^ 2 *
          (adaNAGSimpleB (k + 1) + alphaSimple (k + 1) ^ 2 * thetaSimple (k + 3) ^ 2) *
          ‖g (adaNAGSimpleX f g x₀ s₀ (k + 1))‖ ^ 2 -
        (1 / 2) * adaNAGSimpleS f g x₀ s₀ k ^ 2 * adaNAGSimpleB k *
          ‖g (adaNAGSimpleX f g x₀ s₀ k)‖ ^ 2 -
        adaNAGSimpleS f g x₀ s₀ k * adaNAGSimpleS f g x₀ s₀ (k + 1) * adaNAGSimpleA k *
          ⟪g (adaNAGSimpleX f g x₀ s₀ (k + 1)), g (adaNAGSimpleX f g x₀ s₀ k)⟫_ℝ) := by
    rw [adaNAGSimpleQuadQ_def, hnorm]; field_simp [hL, hs1.ne', hA.ne']; ring
  linarith

private theorem adaNAGSimple_quadQ_le {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) (x₀ : E) {s₀ : ℝ} (hs₀ : 0 < s₀) {k : ℕ}
    (hL : adaNAGSimpleL f g x₀ s₀ k ≠ 0) :
    adaNAGSimpleQuadQ f g x₀ s₀ k ≤
      if adaNAGSimpleS f g x₀ s₀ k * adaNAGSimpleL f g x₀ s₀ k ≤ 1 then
        -(1 / 2) * adaNAGSimpleS f g x₀ s₀ k ^ 2 * adaNAGSimpleB k *
          ‖g (adaNAGSimpleX f g x₀ s₀ k)‖ ^ 2
      else
        -(1 / 2) * (adaNAGSimpleS f g x₀ s₀ (k + 1) / adaNAGSimpleL f g x₀ s₀ k) *
          adaNAGSimpleA k * ‖g (adaNAGSimpleX f g x₀ s₀ k)‖ ^ 2 := by
  set sk := adaNAGSimpleS f g x₀ s₀ k; set sk1 := adaNAGSimpleS f g x₀ s₀ (k + 1)
  set Lk1 := adaNAGSimpleL f g x₀ s₀ k; set Ak := adaNAGSimpleA k; set Bk := adaNAGSimpleB k
  set gk := g (adaNAGSimpleX f g x₀ s₀ k); set gkp1 := g (adaNAGSimpleX f g x₀ s₀ (k + 1))
  have hsk_pos := adaNAGSimpleS_pos hconv hf x₀ hs₀ k
  have hsk1_pos := adaNAGSimpleS_pos hconv hf x₀ hs₀ (k + 1)
  have hLk1_pos : 0 < Lk1 := lt_of_le_of_ne (adaNAGSimpleL_nonneg hconv hf x₀ s₀ k) (Ne.symm hL)
  have hAk_pos := adaNAGSimpleA_pos k; have hBk_pos := adaNAGSimpleB_pos k
  have hpre_pos : 0 < sk1 * Ak / (2 * Lk1) := by positivity
  have hsl_le : sk1 * Lk1 ≤ (Ak / Bk + 1)⁻¹ :=
    (le_div_iff₀ hLk1_pos).mp (adaNAGSimple_stepsize_ineq_c hconv hf x₀ s₀ hL)
  have hinv_lt_one : (Ak / Bk + 1)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by have := div_pos hAk_pos hBk_pos; linarith)
  set a : ℝ := 1 - sk1 * Lk1; set b : ℝ := 1 - sk * Lk1
  set c : ℝ := (Bk / Ak) * (sk ^ 2 / sk1) * Lk1
  have ha_pos : 0 < a := by linarith
  have hQ_eq : adaNAGSimpleQuadQ f g x₀ s₀ k = -(sk1 * Ak / (2 * Lk1)) *
      (a * ‖gkp1‖ ^ 2 - 2 * b * ⟪gkp1, gk⟫_ℝ + (1 + c) * ‖gk‖ ^ 2) := by
    rw [adaNAGSimpleQuadQ_def, adaNAGSimple_rho_eq_one k, one_mul]
  have hAk0 : Ak ≠ 0 := hAk_pos.ne'
  have hBk0 : Bk ≠ 0 := hBk_pos.ne'
  have hsk10 : sk1 ≠ 0 := hsk1_pos.ne'
  have hLk10 : Lk1 ≠ 0 := hLk1_pos.ne'
  split_ifs with hcase
  · have hsub_eq : adaNAGSimpleQuadQ f g x₀ s₀ k - (-(1 / 2) * sk ^ 2 * Bk * ‖gk‖ ^ 2) =
        -(sk1 * Ak / (2 * Lk1)) * (a * ‖gkp1‖ ^ 2 - 2 * b * ⟪gkp1, gk⟫_ℝ + ‖gk‖ ^ 2) := by
      rw [hQ_eq]
      have hid1 : (sk1 * Ak / (2 * Lk1)) * (c * ‖gk‖ ^ 2) = (1 / 2) * sk ^ 2 * Bk * ‖gk‖ ^ 2 := by
        dsimp [c]
        calc
          (sk1 * Ak / (2 * Lk1)) * ((Bk / Ak) * (sk ^ 2 / sk1) * Lk1 * ‖gk‖ ^ 2)
              = (sk1 / sk1) * (Ak / Ak) * (Lk1 / Lk1) * ((1 / 2) * sk ^ 2 * Bk * ‖gk‖ ^ 2) := by
                ring
          _ = (1 / 2) * sk ^ 2 * Bk * ‖gk‖ ^ 2 := by
                rw [div_self hsk1_pos.ne', div_self hAk_pos.ne', div_self hLk1_pos.ne', one_mul,
                  one_mul, one_mul]
      linarith [hid1]
    have hsk_le := adaNAGSimpleS_succ_le hconv hf x₀ hs₀ k
    have hbsq_le_a : b ^ 2 ≤ a := by
      have : 0 ≤ b := sub_nonneg.mpr hcase
      have : b ≤ a := by dsimp [a, b]; nlinarith
      have : b ≤ 1 := by dsimp [b]; nlinarith
      nlinarith
    have hnorm_id : ‖b • gkp1 - gk‖ ^ 2 =
        b ^ 2 * ‖gkp1‖ ^ 2 - 2 * b * ⟪gkp1, gk⟫_ℝ + ‖gk‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, inner_smul_left, Real.norm_eq_abs, mul_pow, sq_abs]
      simp only [starRingEnd_apply, star_trivial]; ring
    have hquad_nn : 0 ≤ a * ‖gkp1‖ ^ 2 - 2 * b * ⟪gkp1, gk⟫_ℝ + ‖gk‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hbsq_le_a (sq_nonneg ‖gkp1‖),
        sq_nonneg ‖b • gkp1 - gk‖, hnorm_id]
    linarith [mul_nonneg hpre_pos.le hquad_nn, hsub_eq]
  · have hcase' : 1 ≤ sk * Lk1 := le_of_not_ge hcase
    have hsub_eq : adaNAGSimpleQuadQ f g x₀ s₀ k - (-(1 / 2) * (sk1 / Lk1) * Ak * ‖gk‖ ^ 2) =
        -(sk1 * Ak / (2 * Lk1)) * (a * ‖gkp1‖ ^ 2 - 2 * b * ⟪gkp1, gk⟫_ℝ + c * ‖gk‖ ^ 2) := by
      rw [hQ_eq]; field_simp [hLk1_pos.ne']; ring
    have hinv_ge : Ak / Bk + 1 ≤ 1 / (sk1 * Lk1) := by
      refine (le_div_iff₀ (mul_pos hsk1_pos hLk1_pos)).mpr ?_
      have hmul := mul_le_mul_of_nonneg_left hsl_le (by positivity : 0 ≤ Ak / Bk + 1)
      rwa [mul_inv_cancel₀ (by positivity : Ak / Bk + 1 ≠ 0)] at hmul
    have hac_ge : b ^ 2 ≤ a * c := by
      have hac_id : a * c = (Bk / Ak) * (1 / (sk1 * Lk1) - 1) * (sk * Lk1) ^ 2 := by
        dsimp [a, c]
        calc
          (1 - sk1 * Lk1) * ((Bk / Ak) * (sk ^ 2 / sk1) * Lk1)
              = (1 / (sk1 * Lk1) - 1) * (sk1 * Lk1) * ((Bk / Ak) * (sk ^ 2 / sk1) * Lk1) := by
                have hsl0 : sk1 * Lk1 ≠ 0 := mul_ne_zero hsk10 hLk10
                field_simp [hsl0]
          _ = (sk1 / sk1) * ((Bk / Ak) * (1 / (sk1 * Lk1) - 1) * (sk * Lk1) ^ 2) := by ring
          _ = (Bk / Ak) * (1 / (sk1 * Lk1) - 1) * (sk * Lk1) ^ 2 := by
                rw [div_self hsk1_pos.ne', one_mul]
      have h2 := mul_le_mul_of_nonneg_left (show Ak / Bk ≤ 1 / (sk1 * Lk1) - 1 by linarith)
        (div_nonneg hBk_pos.le hAk_pos.le)
      have hBkAk : (Bk / Ak) * (Ak / Bk) = 1 := by
        calc
          (Bk / Ak) * (Ak / Bk) = (Bk / Bk) * (Ak / Ak) := by ring
          _ = 1 := by rw [div_self hBk_pos.ne', div_self hAk_pos.ne', one_mul]
      rw [hBkAk] at h2
      have hmid := le_mul_of_one_le_left (sq_nonneg (sk * Lk1)) h2
      have hb_le_sq : b ^ 2 ≤ (sk * Lk1) ^ 2 := by dsimp [b]; nlinarith
      linarith
    have hnorm_id : ‖a • gkp1 - b • gk‖ ^ 2 =
        a * (a * ‖gkp1‖ ^ 2 - 2 * b * ⟪gkp1, gk⟫_ℝ + (b ^ 2 / a) * ‖gk‖ ^ 2) := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
      simp only [starRingEnd_apply, star_trivial]; field_simp [ha_pos.ne']
    have hquad_base : 0 ≤ a * ‖gkp1‖ ^ 2 - 2 * b * ⟪gkp1, gk⟫_ℝ + (b ^ 2 / a) * ‖gk‖ ^ 2 := by
      nlinarith [sq_nonneg ‖a • gkp1 - b • gk‖]
    have hba_le_c : b ^ 2 / a ≤ c := (div_le_iff₀ ha_pos).mpr (by linarith)
    have hquad_nn : 0 ≤ a * ‖gkp1‖ ^ 2 - 2 * b * ⟪gkp1, gk⟫_ℝ + c * ‖gk‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hba_le_c (sq_nonneg ‖gk‖)]
    linarith [mul_nonneg hpre_pos.le hquad_nn, hsub_eq]

/-- Lyapunov decrease for Simple AdaNAG at every step `k ≥ 0`. -/
theorem adaNAGSimple_lyapunov_analysis {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) (x₀ : E) {xStar : E} (hmin : IsMinOn f univ xStar)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (k : ℕ) :
    adaNAGSimpleV f g x₀ s₀ xStar (k + 1) - adaNAGSimpleV f g x₀ s₀ xStar k ≤
      -(1 / 2) *
        (if adaNAGSimpleL f g x₀ s₀ k = 0 then adaNAGSimpleS f g x₀ s₀ k ^ 2 * adaNAGSimpleB k
        else min (adaNAGSimpleS f g x₀ s₀ k ^ 2 * adaNAGSimpleB k)
          ((adaNAGSimpleS f g x₀ s₀ (k + 1) / adaNAGSimpleL f g x₀ s₀ k) * adaNAGSimpleA k)) *
        ‖g (adaNAGSimpleX f g x₀ s₀ k)‖ ^ 2 := by
  by_cases hL : adaNAGSimpleL f g x₀ s₀ k = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hL h]
    have hs1 := adaNAGSimpleS_pos hconv hf x₀ hs₀ (k + 1)
    have hA := adaNAGSimpleA_pos k
    have hgrad := (stepLipEst_eq_zero_iff hconv hf _ _).mp hL
    obtain ⟨hterm1, hterm2⟩ := adaNAGSimple_lyapunov_first_three_nonpos hconv hf x₀ hmin hs₀ k
    have hterm3 : adaNAGSimpleS f g x₀ s₀ (k + 1) * adaNAGSimpleA k *
        (f (adaNAGSimpleX f g x₀ s₀ (k + 1)) - f (adaNAGSimpleX f g x₀ s₀ k) +
          ⟪g (adaNAGSimpleX f g x₀ s₀ (k + 1)),
            adaNAGSimpleX f g x₀ s₀ k - adaNAGSimpleX f g x₀ s₀ (k + 1)⟫_ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (bregmanDenom_def f g _ _ ▸ bregmanDenom_nonpos hconv hf.hasFDerivAt _ _)
    have hbase := adaNAGSimple_lyapunov_diff_base f g x₀ s₀ xStar k
    have hquad_le : (1 / 2) * adaNAGSimpleS f g x₀ s₀ (k + 1) ^ 2 *
          (adaNAGSimpleB (k + 1) + alphaSimple (k + 1) ^ 2 * thetaSimple (k + 3) ^ 2) *
          ‖g (adaNAGSimpleX f g x₀ s₀ (k + 1))‖ ^ 2 -
        (1 / 2) * adaNAGSimpleS f g x₀ s₀ k ^ 2 * adaNAGSimpleB k *
          ‖g (adaNAGSimpleX f g x₀ s₀ k)‖ ^ 2 -
        adaNAGSimpleS f g x₀ s₀ k * adaNAGSimpleS f g x₀ s₀ (k + 1) * adaNAGSimpleA k *
          ⟪g (adaNAGSimpleX f g x₀ s₀ (k + 1)), g (adaNAGSimpleX f g x₀ s₀ k)⟫_ℝ ≤
        -(1 / 2) * (adaNAGSimpleS f g x₀ s₀ k ^ 2 * adaNAGSimpleB k) *
          ‖g (adaNAGSimpleX f g x₀ s₀ k)‖ ^ 2 := by
      have hrho := (div_eq_one_iff_eq hA.ne').mp (adaNAGSimple_rho_eq_one k)
      have hs_le := adaNAGSimpleS_succ_le hconv hf x₀ hs₀ k
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show (1 / 2 : ℝ) * adaNAGSimpleS f g x₀ s₀ (k + 1) ^ 2 ≤
          adaNAGSimpleS f g x₀ s₀ k * adaNAGSimpleS f g x₀ s₀ (k + 1) by nlinarith) hA.le)
        (sq_nonneg ‖g (adaNAGSimpleX f g x₀ s₀ k)‖)
      rw [← hgrad, real_inner_self_eq_norm_sq, hrho]; linarith
    linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hL]
    have h1 := adaNAGSimple_lyapunov_diff_le_quadQ hconv hf x₀ hmin hs₀ hL
    have h2 := adaNAGSimple_quadQ_le hconv hf x₀ hs₀ hL
    have hmin_le : (if adaNAGSimpleS f g x₀ s₀ k * adaNAGSimpleL f g x₀ s₀ k ≤ 1 then
        -(1 / 2) * adaNAGSimpleS f g x₀ s₀ k ^ 2 * adaNAGSimpleB k *
          ‖g (adaNAGSimpleX f g x₀ s₀ k)‖ ^ 2
      else -(1 / 2) * (adaNAGSimpleS f g x₀ s₀ (k + 1) / adaNAGSimpleL f g x₀ s₀ k) *
          adaNAGSimpleA k * ‖g (adaNAGSimpleX f g x₀ s₀ k)‖ ^ 2) ≤
        -(1 / 2) * min (adaNAGSimpleS f g x₀ s₀ k ^ 2 * adaNAGSimpleB k)
          ((adaNAGSimpleS f g x₀ s₀ (k + 1) / adaNAGSimpleL f g x₀ s₀ k) * adaNAGSimpleA k) *
          ‖g (adaNAGSimpleX f g x₀ s₀ k)‖ ^ 2 := by
      split_ifs <;> nlinarith [min_le_left (adaNAGSimpleS f g x₀ s₀ k ^ 2 * adaNAGSimpleB k)
        ((adaNAGSimpleS f g x₀ s₀ (k + 1) / adaNAGSimpleL f g x₀ s₀ k) * adaNAGSimpleA k),
        min_le_right (adaNAGSimpleS f g x₀ s₀ k ^ 2 * adaNAGSimpleB k)
          ((adaNAGSimpleS f g x₀ s₀ (k + 1) / adaNAGSimpleL f g x₀ s₀ k) * adaNAGSimpleA k),
        sq_nonneg ‖g (adaNAGSimpleX f g x₀ s₀ k)‖]
    linarith

/-- Antitonicity `Antitone (adaNAGSimpleV f g x₀ s₀ xStar)`. -/
theorem adaNAGSimple_lyapunov_antitone {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) (x₀ : E) {xStar : E} (hmin : IsMinOn f univ xStar)
    {s₀ : ℝ} (hs₀ : 0 < s₀) : Antitone (adaNAGSimpleV f g x₀ s₀ xStar) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have h := adaNAGSimple_lyapunov_analysis hconv hf x₀ hmin hs₀ k
  have hsk := adaNAGSimpleS_pos hconv hf x₀ hs₀ k
  have hsk1 := adaNAGSimpleS_pos hconv hf x₀ hs₀ (k + 1)
  have hA := adaNAGSimpleA_pos k; have hB := adaNAGSimpleB_pos k
  have hL_nn := adaNAGSimpleL_nonneg hconv hf x₀ s₀ k
  have hcoeff_nn : 0 ≤ if adaNAGSimpleL f g x₀ s₀ k = 0 then
      adaNAGSimpleS f g x₀ s₀ k ^ 2 * adaNAGSimpleB k
    else min (adaNAGSimpleS f g x₀ s₀ k ^ 2 * adaNAGSimpleB k)
      ((adaNAGSimpleS f g x₀ s₀ (k + 1) / adaNAGSimpleL f g x₀ s₀ k) * adaNAGSimpleA k) := by
    split_ifs with h0
    · positivity
    · have := lt_of_le_of_ne hL_nn (Ne.symm h0); exact le_min (by positivity) (by positivity)
  nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hcoeff_nn)
    (sq_nonneg ‖g (adaNAGSimpleX f g x₀ s₀ k)‖)]

private theorem grad_eq_zero_of_isMin {f : E → ℝ} {g : E → E}
    (hf : IsLocallySmooth f g) {xStar : E} (hmin : IsMinOn f univ xStar) : g xStar = 0 := by
  let φ : ℝ → ℝ := fun t ↦ f (xStar + t • g xStar)
  have hloc : IsLocalMin φ 0 :=
    Filter.Eventually.of_forall fun t ↦ by simpa [φ] using hmin (mem_univ (xStar + t • g xStar))
  have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • g xStar) (g xStar) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (g xStar)).const_add xStar
  have hd : HasDerivAt φ (‖g xStar‖ ^ 2) 0 := by
    have hf0 : HasFDerivAt f (innerSL ℝ (g xStar)) (xStar + (0 : ℝ) • g xStar) := by
      simpa only [zero_smul, add_zero] using hf.hasFDerivAt xStar
    simpa [φ, Function.comp_def, real_inner_self_eq_norm_sq] using hf0.comp_hasDerivAt 0 hpath
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hloc.hasDerivAt_eq_zero hd))

/-- Initial-step Lyapunov bound `V_0 ≤ V_{-1} - (s₀ α₀ θ₂ / (2 L)) ‖g x₀‖²`. -/
theorem adaNAGSimple_lyapunov_k0 {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) {x₀ xStar : E} (hmin : IsMinOn f univ xStar) {s₀ L : ℝ}
    (hs₀ : 0 < s₀) (hL : 0 < L)
    (hlip : ∀ u ∈ closedBall xStar (3 * ‖x₀ - xStar‖), ∀ v ∈ closedBall xStar (3 * ‖x₀ - xStar‖),
      ‖g u - g v‖ ≤ L * ‖u - v‖) :
    adaNAGSimpleV f g x₀ s₀ xStar 0 ≤
      adaNAGSimpleVM1 g x₀ s₀ xStar -
        (s₀ * alphaSimple 0 * thetaSimple 2 / (2 * L)) * ‖g x₀‖ ^ 2 := by
  have hz1 : adaNAGSimpleZ f g x₀ s₀ 1 - xStar =
      (x₀ - xStar) - (s₀ * alphaSimple 0 * thetaSimple 2) • g x₀ := by
    rw [adaNAGSimpleZ_succ, adaNAGSimpleZ_zero, adaNAGSimpleX_zero, adaNAGSimpleS_zero]; abel
  have hz_diff : (1 / 2 : ℝ) * ‖adaNAGSimpleZ f g x₀ s₀ 1 - xStar‖ ^ 2 -
      (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 =
      -(s₀ * alphaSimple 0 * thetaSimple 2) * ⟪g x₀, x₀ - xStar⟫_ℝ +
        (1 / 2 : ℝ) * s₀ ^ 2 * alphaSimple 0 ^ 2 * thetaSimple 2 ^ 2 * ‖g x₀‖ ^ 2 := by
    rw [hz1, norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm (x₀ - xStar) (g x₀),
      Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hV_diff : adaNAGSimpleV f g x₀ s₀ xStar 0 - adaNAGSimpleVM1 g x₀ s₀ xStar =
      (s₀ * alphaSimple 0 * thetaSimple 2 - adaNAGSimpleS f g x₀ s₀ 1 * adaNAGSimpleA 0) *
        (f xStar - f x₀) +
        s₀ * alphaSimple 0 * thetaSimple 2 * (f x₀ - f xStar - ⟪g x₀, x₀ - xStar⟫_ℝ) := by
    rw [adaNAGSimpleV_def, adaNAGSimpleVM1_def, adaNAGSimpleX_zero, adaNAGSimpleS_zero,
      adaNAGSimpleB_zero]; linarith [hz_diff]
  have hs1_le : adaNAGSimpleS f g x₀ s₀ 1 * adaNAGSimpleA 0 ≤
      s₀ * alphaSimple 0 * thetaSimple 2 := by
    have h1 : adaNAGSimpleS f g x₀ s₀ 1 ≤ (320 / 381 : ℝ) * s₀ := by
      rw [adaNAGSimpleS_one]; exact adaMinInv_le_left _ _ _
    have hid : ((320 / 381 : ℝ) * s₀) * adaNAGSimpleA 0 = s₀ * alphaSimple 0 * thetaSimple 2 := by
      rw [adaNAGSimpleA_eq, alphaSimple_zero, thetaSimple_eq]; norm_num; ring
    linarith [mul_le_mul_of_nonneg_right h1 (adaNAGSimpleA_pos 0).le]
  have hterm1 : (s₀ * alphaSimple 0 * thetaSimple 2 -
      adaNAGSimpleS f g x₀ s₀ 1 * adaNAGSimpleA 0) * (f xStar - f x₀) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs1_le) (sub_nonpos.mpr (hmin (mem_univ x₀)))
  have hloc := local_smoothness_closedBall hconv hf.hasFDerivAt hL hlip
    (mem_closedBall_self (norm_nonneg (x₀ - xStar))) (mem_closedBall_iff_norm.mpr le_rfl)
  rw [grad_eq_zero_of_isMin hf hmin, zero_sub, norm_neg,
    show xStar - x₀ = -(x₀ - xStar) by abel, inner_neg_right] at hloc
  have hcoeff_pos := mul_pos (mul_pos hs₀ (alphaSimple_pos 0)) (thetaSimple_pos 2)
  have hmul := mul_le_mul_of_nonneg_left
    (show f x₀ - f xStar - ⟪g x₀, x₀ - xStar⟫_ℝ ≤ -(1 / (2 * L)) * ‖g x₀‖ ^ 2 by linarith)
    hcoeff_pos.le
  linarith [show s₀ * alphaSimple 0 * thetaSimple 2 * (-(1 / (2 * L)) * ‖g x₀‖ ^ 2) =
    -(s₀ * alphaSimple 0 * thetaSimple 2 / (2 * L)) * ‖g x₀‖ ^ 2 by ring]

/-- Sharp `k = 0 → 1` Lyapunov descent: `V_1 - V_0 ≤ -(1 / 2) * (15 / 508) * s₀² ‖g x₀‖²`,
using the strict slack between `50 / 177` and `(A_0 / B_0 + 1)⁻¹ = 160 / 541`. -/
theorem adaNAGSimple_lyapunov_zero_to_one {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) (x₀ : E) {xStar : E} (hmin : IsMinOn f univ xStar)
    {s₀ : ℝ} (hs₀ : 0 < s₀) :
    adaNAGSimpleV f g x₀ s₀ xStar 1 - adaNAGSimpleV f g x₀ s₀ xStar 0 ≤
      -(1 / 2) * (15 / 508) * s₀ ^ 2 * ‖g x₀‖ ^ 2 := by
  by_cases hL : adaNAGSimpleL f g x₀ s₀ 0 = 0
  · have h := adaNAGSimple_lyapunov_analysis hconv hf x₀ hmin hs₀ 0
    rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hL h0, adaNAGSimpleS_zero, adaNAGSimpleX_zero,
      adaNAGSimpleB_zero_eq] at h
    nlinarith [sq_nonneg s₀, sq_nonneg ‖g x₀‖]
  · have hVQ := adaNAGSimple_lyapunov_diff_le_quadQ hconv hf x₀ hmin hs₀ hL
    by_cases hcase : s₀ * adaNAGSimpleL f g x₀ s₀ 0 ≤ 1
    · have hQ := adaNAGSimple_quadQ_le hconv hf x₀ hs₀ hL
      rw [adaNAGSimpleS_zero, adaNAGSimpleX_zero, adaNAGSimpleB_zero_eq,
        ite_eq_left_iff.mpr fun h0 ↦ absurd hcase h0] at hQ
      nlinarith [sq_nonneg s₀, sq_nonneg ‖g x₀‖]
    · have hx : 1 ≤ s₀ * adaNAGSimpleL f g x₀ s₀ 0 := le_of_not_ge hcase
      set L1 := adaNAGSimpleL f g x₀ s₀ 0
      set s1 := adaNAGSimpleS f g x₀ s₀ 1
      set u : ℝ := s1 * L1; set x : ℝ := s₀ * L1
      set g0 := g x₀; set g1 := g (adaNAGSimpleX f g x₀ s₀ 1)
      have hL1_pos : 0 < L1 := lt_of_le_of_ne (adaNAGSimpleL_nonneg hconv hf x₀ s₀ 0) (Ne.symm hL)
      have hs1_pos : 0 < s1 := adaNAGSimpleS_pos hconv hf x₀ hs₀ 1
      have hu_pos : 0 < u := mul_pos hs1_pos hL1_pos
      have hu_le : u ≤ 50 / 177 := by
        dsimp [u, s1, L1]; rw [adaNAGSimpleS_one]; exact adaMinInv_mul_le hL1_pos
      have h1u_pos : 0 < 1 - u := by linarith
      have hA0 : adaNAGSimpleA 0 = 9 / 8 := by rw [adaNAGSimpleA_eq]; norm_num
      have hB0 : adaNAGSimpleB 0 = 60 / 127 := adaNAGSimpleB_zero_eq
      have hQ_eq : adaNAGSimpleQuadQ f g x₀ s₀ 0 = -(s1 * (9 / 8) / (2 * L1)) *
          ((1 - u) * ‖g1‖ ^ 2 - 2 * (1 - x) * ⟪g1, g0⟫_ℝ +
            (1 + ((60 / 127) / (9 / 8)) * (s₀ ^ 2 / s1) * L1) * ‖g0‖ ^ 2) := by
        rw [adaNAGSimpleQuadQ_def, adaNAGSimple_rho_eq_one 0, one_mul, adaNAGSimpleS_zero,
          adaNAGSimpleX_zero, hA0, hB0]
      have hnorm_id : ‖(1 - u) • g1 - (1 - x) • g0‖ ^ 2 =
          (1 - u) * ((1 - u) * ‖g1‖ ^ 2 - 2 * (1 - x) * ⟪g1, g0⟫_ℝ +
            ((1 - x) ^ 2 / (1 - u)) * ‖g0‖ ^ 2) := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
        simp only [starRingEnd_apply, star_trivial]; field_simp [h1u_pos.ne']
      have hquad_nn : 0 ≤ (1 - u) * ‖g1‖ ^ 2 - 2 * (1 - x) * ⟪g1, g0⟫_ℝ +
          ((1 - x) ^ 2 / (1 - u)) * ‖g0‖ ^ 2 := by
        nlinarith [sq_nonneg ‖(1 - u) • g1 - (1 - x) • g0‖]
      have hcoeff_ge : (1 - x) ^ 2 / (1 - u) ≤
          1 + ((60 / 127) / (9 / 8)) * (s₀ ^ 2 / s1) * L1 -
            ((15 / 508) / (9 / 8)) * (s₀ ^ 2 / s1) * L1 := by
        rw [div_le_iff₀ h1u_pos]
        have hrew : (1 + ((60 / 127) / (9 / 8)) * (s₀ ^ 2 / s1) * L1 -
            ((15 / 508) / (9 / 8)) * (s₀ ^ 2 / s1) * L1) * (1 - u) - (1 - x) ^ 2 =
            (((225 / 508) * (1 - u) - (9 / 8) * u) * x ^ 2 + (9 / 8) * u * (2 * x - u)) /
              ((9 / 8) * u) := by
          dsimp [u, x]; field_simp [hs1_pos.ne', hL1_pos.ne']; ring
        have hnum_nn : 0 ≤ ((225 / 508) * (1 - u) - (9 / 8) * u) * x ^ 2 +
            (9 / 8) * u * (2 * x - u) := by
          have h1 : 0 ≤ (225 / 508 : ℝ) * (1 - u) - (9 / 8) * u := by linarith
          have h2 : 0 ≤ (9 / 8 : ℝ) * u * (2 * x - u) := by nlinarith
          nlinarith [sq_nonneg x]
        have hden_pos : (0 : ℝ) < (9 / 8) * u := by positivity
        linarith [div_nonneg hnum_nn hden_pos.le]
      have hQ_le : adaNAGSimpleQuadQ f g x₀ s₀ 0 ≤ -(1 / 2) * (15 / 508) * s₀ ^ 2 * ‖g0‖ ^ 2 := by
        have hpre_pos : 0 < s1 * (9 / 8) / (2 * L1) := by positivity
        have hid : -(s1 * (9 / 8) / (2 * L1)) *
            (((15 / 508) / (9 / 8)) * (s₀ ^ 2 / s1) * L1 * ‖g0‖ ^ 2) =
            -(1 / 2) * (15 / 508) * s₀ ^ 2 * ‖g0‖ ^ 2 := by
          field_simp [hs1_pos.ne', hL1_pos.ne']
        have hrem : 0 ≤ (1 - u) * ‖g1‖ ^ 2 - 2 * (1 - x) * ⟪g1, g0⟫_ℝ +
            (1 + ((60 / 127) / (9 / 8)) * (s₀ ^ 2 / s1) * L1 -
              ((15 / 508) / (9 / 8)) * (s₀ ^ 2 / s1) * L1) * ‖g0‖ ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_right hcoeff_ge (sq_nonneg ‖g0‖)]
        have hsplit : adaNAGSimpleQuadQ f g x₀ s₀ 0 -
            (-(1 / 2) * (15 / 508) * s₀ ^ 2 * ‖g0‖ ^ 2) =
            -(s1 * (9 / 8) / (2 * L1)) *
              ((1 - u) * ‖g1‖ ^ 2 - 2 * (1 - x) * ⟪g1, g0⟫_ℝ +
                (1 + ((60 / 127) / (9 / 8)) * (s₀ ^ 2 / s1) * L1 -
                  ((15 / 508) / (9 / 8)) * (s₀ ^ 2 / s1) * L1) * ‖g0‖ ^ 2) := by
          rw [hQ_eq, ← hid]; ring
        nlinarith [mul_nonneg hpre_pos.le hrem]
      linarith

/-- Combined tight `k = 1` Lyapunov bound:
`V_1 ≤ V_{-1} - (s₀ α₀ θ₂ / (2 L)) ‖g x₀‖² - (1 / 2) * (15 / 508) * s₀² ‖g x₀‖²`. -/
theorem adaNAGSimple_lyapunov_one_le {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) {x₀ xStar : E} (hmin : IsMinOn f univ xStar) {s₀ L : ℝ}
    (hs₀ : 0 < s₀) (hL : 0 < L)
    (hlip : ∀ u ∈ closedBall xStar (3 * ‖x₀ - xStar‖), ∀ v ∈ closedBall xStar (3 * ‖x₀ - xStar‖),
      ‖g u - g v‖ ≤ L * ‖u - v‖) :
    adaNAGSimpleV f g x₀ s₀ xStar 1 ≤
      adaNAGSimpleVM1 g x₀ s₀ xStar -
        (s₀ * alphaSimple 0 * thetaSimple 2 / (2 * L)) * ‖g x₀‖ ^ 2 -
        (1 / 2) * (15 / 508) * s₀ ^ 2 * ‖g x₀‖ ^ 2 := by
  linarith [adaNAGSimple_lyapunov_k0 hconv hf hmin hs₀ hL hlip,
    adaNAGSimple_lyapunov_zero_to_one hconv hf x₀ hmin hs₀]

end LyapunovAnalysis

section StepsizeBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-step lower bound `s₁ ≥ (5 / 59 / α₁) * S₁` whenever `s₀ ≥ (635 / 1888) / L₀`. -/
theorem adaNAGSimpleS_one_ge_const (f : E → ℝ) (g : E → E) (x₀ : E) {s₀ L₀ : ℝ}
    (_hL₀ : 0 < L₀) (hs₀ : adaNAGSimpleR0 / L₀ ≤ s₀) :
    (adaNAGSimpleConst / alphaSimple 1) * adaNAGSimpleBigS f g x₀ s₀ L₀ 1 ≤
      adaNAGSimpleS f g x₀ s₀ 1 := by
  rw [adaNAGSimpleS_one, adaNAGSimpleBigS_succ, adaNAGSimpleBigS_zero,
    adaNAGSimple_step0_const_eq]
  refine le_adaMinInv_of_le ?_ (fun hne ↦ ?_)
  · have hS1 : adaMinInv L₀⁻¹ 1 (adaNAGSimpleL f g x₀ s₀ 0) ≤ L₀⁻¹ := adaMinInv_le_left _ _ _
    have hid : (50 / 177 : ℝ) * L₀⁻¹ = (320 / 381 : ℝ) * (adaNAGSimpleR0 / L₀) := by
      rw [adaNAGSimpleR0_def]; ring
    exact ((mul_le_mul_of_nonneg_left hS1 (by norm_num)).trans_eq hid).trans
      (mul_le_mul_of_nonneg_left hs₀ (by norm_num))
  · have hdiv := adaMinInv_le_div (opt₁ := L₀⁻¹) (c := (1 : ℝ)) hne
    linarith [mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 50 / 177),
      show (50 / 177 : ℝ) * (1 / adaNAGSimpleL f g x₀ s₀ 0) =
        (50 / 177) / adaNAGSimpleL f g x₀ s₀ 0 by ring]

private theorem adaNAGSimple_stepsize_ind_step {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hf : IsLocallySmooth f g) (x₀ : E) {s₀ L₀ C : ℝ}
    (hC : 0 < C) {m : ℕ}
    (hC_le : C ≤ alphaSimple (m + 1) ^ 2 * alphaSimple (m + 2) /
      (alphaSimple (m + 2) + alphaSimple (m + 1) ^ 2))
    (ih : (C / alphaSimple (m + 1)) * adaNAGSimpleBigS f g x₀ s₀ L₀ (m + 1) ≤
      adaNAGSimpleS f g x₀ s₀ (m + 1)) :
    (C / alphaSimple (m + 2)) * adaNAGSimpleBigS f g x₀ s₀ L₀ (m + 2) ≤
      adaNAGSimpleS f g x₀ s₀ (m + 2) := by
  rw [adaNAGSimpleS_succ_succ]
  have ha1 := alphaSimple_pos (m + 1); have ha2 := alphaSimple_pos (m + 2)
  have hc_pos : 0 < C / alphaSimple (m + 2) := div_pos hC ha2
  refine le_adaMinInv_of_le ?_ (fun hne ↦ ?_)
  · have hS_le : adaNAGSimpleBigS f g x₀ s₀ L₀ (m + 2) ≤
        adaNAGSimpleBigS f g x₀ s₀ L₀ (m + 1) := by
      rw [adaNAGSimpleBigS_succ]; exact adaMinInv_le_left _ _ _
    have heq : (C / alphaSimple (m + 2)) * adaNAGSimpleBigS f g x₀ s₀ L₀ (m + 1) =
        (alphaSimple (m + 1) / alphaSimple (m + 2)) *
          ((C / alphaSimple (m + 1)) * adaNAGSimpleBigS f g x₀ s₀ L₀ (m + 1)) := by
      field_simp [ha1.ne', ha2.ne']
    exact (mul_le_mul_of_nonneg_left hS_le hc_pos.le).trans
      (heq ▸ mul_le_mul_of_nonneg_left ih (div_nonneg ha1.le ha2.le))
  · have hS_div : adaNAGSimpleBigS f g x₀ s₀ L₀ (m + 2) ≤ 1 / adaNAGSimpleL f g x₀ s₀ (m + 1) :=
      by rw [adaNAGSimpleBigS_succ]; exact adaMinInv_le_div hne
    have hL_pos := lt_of_le_of_ne (adaNAGSimpleL_nonneg hconv hf x₀ s₀ (m + 1)) (Ne.symm hne)
    have hcoeff : C / alphaSimple (m + 2) ≤
        alphaSimple (m + 1) ^ 2 / (alphaSimple (m + 2) + alphaSimple (m + 1) ^ 2) := by
      have hden : alphaSimple (m + 2) + alphaSimple (m + 1) ^ 2 ≠ 0 := by positivity
      have hid : (alphaSimple (m + 1) ^ 2 * alphaSimple (m + 2) /
          (alphaSimple (m + 2) + alphaSimple (m + 1) ^ 2)) / alphaSimple (m + 2) =
          alphaSimple (m + 1) ^ 2 / (alphaSimple (m + 2) + alphaSimple (m + 1) ^ 2) := by
        field_simp [ha2.ne', hden]
      linarith [div_le_div_of_nonneg_right hC_le ha2.le]
    have h1 := mul_le_mul_of_nonneg_left hS_div hc_pos.le
    have h2 := div_le_div_of_nonneg_right hcoeff hL_pos.le
    linarith [show (C / alphaSimple (m + 2)) * (1 / adaNAGSimpleL f g x₀ s₀ (m + 1)) =
      (C / alphaSimple (m + 2)) / adaNAGSimpleL f g x₀ s₀ (m + 1) by ring]

/-- Universal step-size lower bound for all `k ≥ 1`:
`s_k ≥ (9 / 127 / α_k) * S_k` whenever `s₀ ≥ (635 / 1888) / L₀`. -/
theorem adaNAGSimple_stepsize_lowerbound_all {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) (x₀ : E) {s₀ L₀ : ℝ} (hL₀ : 0 < L₀)
    (hs₀ : adaNAGSimpleR0 / L₀ ≤ s₀) {k : ℕ} (hk : 1 ≤ k) :
    (adaNAGSimpleConstTight / alphaSimple k) * adaNAGSimpleBigS f g x₀ s₀ L₀ k ≤
      adaNAGSimpleS f g x₀ s₀ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hc : adaNAGSimpleConstTight / alphaSimple 1 ≤ adaNAGSimpleConst / alphaSimple 1 := by
      rw [adaNAGSimpleConstTight_def, adaNAGSimpleConst_def, alphaSimple_succ]; norm_num
    exact (mul_le_mul_of_nonneg_right hc (adaNAGSimpleBigS_pos hconv hf x₀ s₀ hL₀ 1).le).trans
      (adaNAGSimpleS_one_ge_const f g x₀ hL₀ hs₀)
  | succ m hm ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact adaNAGSimple_stepsize_ind_step hconv hf x₀
      (by rw [adaNAGSimpleConstTight_def]; norm_num)
      (adaNAGSimple_step_coeff_ge_tight (by omega)) ih

/-- Conditional preservation of the unrelaxed constant `5 / 59` for all `k ≥ 2` whenever it holds
at `k = 2`. -/
theorem adaNAGSimple_stepsize_lowerbound_ge_two {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hf : IsLocallySmooth f g) (x₀ : E) {s₀ L₀ : ℝ}
    (h2 : (adaNAGSimpleConst / alphaSimple 2) * adaNAGSimpleBigS f g x₀ s₀ L₀ 2 ≤
      adaNAGSimpleS f g x₀ s₀ 2) {k : ℕ} (hk : 2 ≤ k) :
    (adaNAGSimpleConst / alphaSimple k) * adaNAGSimpleBigS f g x₀ s₀ L₀ k ≤
      adaNAGSimpleS f g x₀ s₀ k := by
  induction k, hk using Nat.le_induction with
  | base => exact h2
  | succ m hm ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact adaNAGSimple_stepsize_ind_step hconv hf x₀
      (by rw [adaNAGSimpleConst_def]; norm_num)
      (adaNAGSimple_step_coeff_ge (by omega)) ih

/-- Global `L`-smooth step-size lower bound `s_k ≥ (9 / 127 / α_k) * (1 / L)` for all `k ≥ 1`. -/
theorem adaNAGSimple_stepsize_lowerbound_L_smooth {f : E → ℝ} {g : E → E} {L : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    {x₀ x₀Tilde : E} (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde)
    {s₀ : ℝ} (hs₀ : adaNAGSimpleR0 / initialGuessL0 g x₀ x₀Tilde ≤ s₀) {k : ℕ} (hk : 1 ≤ k) :
    (adaNAGSimpleConstTight / alphaSimple k) * (1 / L) ≤ adaNAGSimpleS f g x₀ s₀ k :=
  (mul_le_mul_of_nonneg_left
    (one_div_le_adaNAGSimpleBigS_of_hasLipschitzGrad hconv hsmooth hL x₀ s₀ hL₀
      (initialGuessL0_le_of_hasLipschitzGrad hsmooth x₀ x₀Tilde) k)
    (div_nonneg (by rw [adaNAGSimpleConstTight_def]; norm_num) (alphaSimple_pos k).le)).trans
    (adaNAGSimple_stepsize_lowerbound_all hconv (IsLocallySmooth.of_hasLipschitzGrad hsmooth)
      x₀ hL₀ hs₀ hk)

end StepsizeBounds

end Papers.arxiv_2505_11670
