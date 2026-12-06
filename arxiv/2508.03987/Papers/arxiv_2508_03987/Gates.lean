module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Kuklinski, Benjamin Rempfer, Kevin
   Obenland, Justin Elenewski, "A simpler Gaussian state-preparation", arXiv:2508.03987,
   https://arxiv.org/abs/2508.03987. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Approximation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2508_03987.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rotation Gates, Controlled Decompositions, and Repeat-Until-Success Properties

Matrix characterizations, asymptotic limits, spectral-norm error bounds, Figure 2 controlled and
doubly-controlled rotation circuit decompositions, T-gate synthesis cost identities, and
state-preparation measurement / repeat-until-success (RUS) properties from
`arXiv:2508.03987` (Sections 2.1 and 2.2, Equations 1–4, 12, Figure 2).

## Main results

* `Papers.arxiv_2508_03987.aGate_apply`, `aGate_eq_ry_arccos`, `aGate_arccos_ne_matrix_neg`:
  exact matrix entries for `A_m` (Equation 2), equality with `R_y(2 arccos(...))` when
  `0 ≤ α^(2^m)`, and counterexample at `m = 0, α = -1/2` when `α < 0`.
* `Papers.arxiv_2508_03987.bGate_apply`, `zGate_apply`, `cbGate_apply`: exact matrix entries
  for `B_m` (Equation 3), `Z_m` (Equation 4), and `CB_m` (Equation 12).
* `Papers.arxiv_2508_03987.aGate_tendsto_xh`, `bGate_tendsto_one`,
  `aGate_tendsto_one_atTop`, `bGate_tendsto_ryPi_atTop`, `bGate_ket_false_tendsto_ket_true`:
  limiting behaviors as `α → 1` and `m → ∞` (Section 2.2, `main.tex:103`).
* `Papers.arxiv_2508_03987.norm_aGateOfRatio_sub_one_le`, `norm_aGate_sub_xh`,
  `norm_bGate_sub_one`: exact Euclidean/operator-norm distances for `A_m` and `B_m`.
* `Papers.arxiv_2508_03987.controlledRyCircuit_matrix`, `controlledRyCircuit_approx_error`,
  `doublyControlledCircuit_eval_clean`: Figure 2 decompositions of controlled and doubly-controlled
  rotations and the `ε/2 + ε/2 = ε` synthesis error bound (`main.tex:88, 112`).
* `Papers.arxiv_2508_03987.IsStatePreparation.success_prob`, `rus_expected_tDepth`:
  measurement success probability `|γ|²` and expected RUS T-depth `T / |γ|²` (Section 2.1).
-/

public section

namespace Papers.arxiv_2508_03987

open Cslib.Quantum Finset Filter
open scoped Topology Matrix.Norms.L2Operator

/-! ### Exact Matrix Entries for `A_m`, `B_m`, `Z_m`, and `CB_m` (Equations 2–4, 12) -/

/-- Matrix entries of `aGateOfRatio r`:
`(1 / √(1 + r²)) [[1, -r], [r, 1]]`. -/
theorem aGateOfRatio_apply (r : ℝ) (y x : Fin 1 → Bool) :
    (aGateOfRatio r : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      (((Real.sqrt (1 + r ^ 2))⁻¹ : ℝ) : ℂ) *
        (if y 0 = x 0 then 1 else if y 0 then (r : ℂ) else -(r : ℂ)) := by
  rw [aGateOfRatio_eq_ry, ryGate_apply]
  have hhalf : 2 * Real.arctan r / 2 = Real.arctan r := by ring
  rw [hhalf, Real.cos_arctan, Real.sin_arctan]
  split_ifs with h1 h2
  · simp [one_div]
  · simp [div_eq_mul_inv, mul_comm]
  · simp [div_eq_mul_inv, mul_comm]

/-- Matrix entries of `aGate α m` (Equation 2 RHS, `main.tex:95`):
`(1 / √(1 + α^(2^(m+1)))) [[1, -α^(2^m)], [α^(2^m), 1]]`. -/
theorem aGate_apply (α : ℝ) (m : ℕ) (y x : Fin 1 → Bool) :
    (aGate α m : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      (((Real.sqrt (1 + α ^ (2 ^ (m + 1))))⁻¹ : ℝ) : ℂ) *
        (if y 0 = x 0 then 1 else if y 0 then ((α ^ (2 ^ m) : ℝ) : ℂ) else -((α ^ (2 ^ m) : ℝ) : ℂ))
          := by
  have hsq : (α ^ (2 ^ m)) ^ 2 = α ^ (2 ^ (m + 1)) := by
    rw [← pow_mul, mul_comm (2 ^ m) 2, ← pow_succ']
  rw [aGate_eq_ofRatio, aGateOfRatio_apply, hsq]

/-- Matrix entries of `aGateReal α s` for `0 < α` and real `s : ℝ`:
`(1 / √(1 + α^(2^(s+1)))) [[1, -α^(2^s)], [α^(2^s), 1]]`. -/
theorem aGateReal_apply {α : ℝ} (hα : 0 < α) (s : ℝ) (y x : Fin 1 → Bool) :
    (aGateReal α s : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      (((Real.sqrt (1 + α ^ ((2 : ℝ) ^ (s + 1))))⁻¹ : ℝ) : ℂ) *
        (if y 0 = x 0 then 1
         else if y 0 then ((α ^ ((2 : ℝ) ^ s) : ℝ) : ℂ)
         else -((α ^ ((2 : ℝ) ^ s) : ℝ) : ℂ)) := by
  have hsq : (α ^ ((2 : ℝ) ^ s)) ^ 2 = α ^ ((2 : ℝ) ^ (s + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le, Nat.cast_ofNat,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [aGateReal_eq_ofRatio, aGateOfRatio_apply, hsq]

/-- Equivalence with the `arccos` angle formula of Equation 2 (`main.tex:95`):
`A_m = R_y(2 arccos(1 / √(1 + α^(2^(m+1)))))` whenever `0 ≤ α^(2^m)` (in particular for all
`0 ≤ α`, or for any real `α` when `1 ≤ m`). -/
theorem aGate_eq_ry_arccos {α : ℝ} {m : ℕ} (hnonneg : 0 ≤ α ^ (2 ^ m)) :
    aGate α m = ryGate (2 * Real.arccos ((Real.sqrt (1 + α ^ (2 ^ (m + 1))))⁻¹)) := by
  have hsq : (α ^ (2 ^ m)) ^ 2 = α ^ (2 ^ (m + 1)) := by
    rw [← pow_mul, mul_comm (2 ^ m) 2, ← pow_succ']
  have hangle : Real.arccos ((Real.sqrt (1 + α ^ (2 ^ (m + 1))))⁻¹) =
      Real.arctan (α ^ (2 ^ m)) := by
    refine Real.arccos_eq_of_eq_cos ?_ ?_ ?_
    · exact Real.arctan_nonneg.mpr hnonneg
    · exact le_trans (le_of_lt (Real.arctan_lt_pi_div_two _)) (by linarith [Real.pi_pos])
    · rw [Real.cos_arctan, one_div, hsq]
  rw [aGate_eq_ofRatio, aGateOfRatio_eq_ry, hangle]

/-- Equation 2 holds for all `0 ≤ α` and every `m : ℕ`. -/
theorem aGate_eq_ry_arccos_of_nonneg {α : ℝ} (hα : 0 ≤ α) (m : ℕ) :
    aGate α m = ryGate (2 * Real.arccos ((Real.sqrt (1 + α ^ (2 ^ (m + 1))))⁻¹)) :=
  aGate_eq_ry_arccos (pow_nonneg hα _)

/-- Equation 2 holds for every real `α` whenever `1 ≤ m` (since `2^m` is even). -/
theorem aGate_eq_ry_arccos_of_pos (α : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    aGate α m = ryGate (2 * Real.arccos ((Real.sqrt (1 + α ^ (2 ^ (m + 1))))⁻¹)) := by
  apply aGate_eq_ry_arccos
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ, pow_mul]
  exact sq_nonneg _

/-- Counterexample for Equation 2 (`main.tex:95`) under the stated hypothesis `|α| < 1` at
`m = 0` and `α = -1/2`: the `arccos` form gives a positive `(1, 0)` entry `+(1/2)/√(5/4)`, whereas
the explicit matrix has `(1, 0)` entry `-(1/2)/√(5/4)`. -/
theorem aGate_arccos_ne_matrix_neg :
    |(-1 / 2 : ℝ)| < 1 ∧
      ryGate (2 * Real.arccos ((Real.sqrt (1 + (-1 / 2 : ℝ) ^ (2 ^ 1)))⁻¹)) ≠
        aGate (-1 / 2 : ℝ) 0 := by
  refine ⟨by norm_num, fun h ↦ ?_⟩
  have hentry := congrFun (congrFun (congrArg Subtype.val h) (fun _ ↦ true)) (fun _ ↦ false)
  rw [ryGate_apply, aGate_apply] at hentry
  simp only [Bool.true_eq_false, ↓reduceIte, pow_zero, pow_one] at hentry
  have hhalf : 2 * Real.arccos ((Real.sqrt (1 + (-1 / 2 : ℝ) ^ 2))⁻¹) / 2 =
      Real.arccos ((Real.sqrt (1 + (-1 / 2 : ℝ) ^ 2))⁻¹) := by ring
  rw [hhalf, Real.sin_arccos] at hentry
  have hre := congrArg Complex.re hentry
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  have hpos : 0 ≤ Real.sqrt (1 - ((Real.sqrt (1 + (-1 / 2 : ℝ) ^ 2))⁻¹) ^ 2) :=
    Real.sqrt_nonneg _
  have hneg : (Real.sqrt (1 + (-1 / 2 : ℝ) ^ (2 ^ 1)))⁻¹ * (-1 / 2 : ℝ) < 0 := by
    have hs : 0 < Real.sqrt (1 + (-1 / 2 : ℝ) ^ (2 ^ 1)) :=
      Real.sqrt_pos.mpr (by norm_num)
    have hinv : 0 < (Real.sqrt (1 + (-1 / 2 : ℝ) ^ (2 ^ 1)))⁻¹ := inv_pos.mpr hs
    linarith
  linarith

/-- Matrix entries of `bGateOfCos c` for `|c| ≤ 1`:
`[[c, -√(1 - c²)], [√(1 - c²), c]]`. -/
theorem bGateOfCos_apply {c : ℝ} (hc : |c| ≤ 1) (y x : Fin 1 → Bool) :
    (bGateOfCos c : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (c : ℂ)
      else if y 0 then (Real.sqrt (1 - c ^ 2) : ℂ)
      else -(Real.sqrt (1 - c ^ 2) : ℂ) := by
  rw [bGateOfCos_eq_ry, ryGate_apply]
  have hhalf : 2 * Real.arccos c / 2 = Real.arccos c := by ring
  rw [hhalf, Real.cos_arccos (neg_le_of_abs_le hc) (le_of_abs_le hc), Real.sin_arccos]

/-- Matrix entries of `bGate α m` for `|α| ≤ 1` (Equation 3, `main.tex:99`):
`[[α^(2^m), -√(1 - α^(2^(m+1)))], [√(1 - α^(2^(m+1))), α^(2^m)]]`. -/
theorem bGate_apply {α : ℝ} (hα : |α| ≤ 1) (m : ℕ) (y x : Fin 1 → Bool) :
    (bGate α m : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then ((α ^ (2 ^ m) : ℝ) : ℂ)
      else if y 0 then (Real.sqrt (1 - α ^ (2 ^ (m + 1))) : ℂ)
      else -(Real.sqrt (1 - α ^ (2 ^ (m + 1))) : ℂ) := by
  have hc : |α ^ (2 ^ m)| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg α) hα
  have hsq : (α ^ (2 ^ m)) ^ 2 = α ^ (2 ^ (m + 1)) := by
    rw [← pow_mul, mul_comm (2 ^ m) 2, ← pow_succ']
  rw [bGate_eq_ofCos, bGateOfCos_apply hc, hsq]

/-- Matrix entries of `zGate α m` (Equation 4, `main.tex:106`): `diag(1, e^{i α 2^m})`. -/
theorem zGate_apply (α : ℝ) (m : ℕ) (y x : Fin 1 → Bool) :
    (zGate α m : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if y 0 then Complex.exp (Complex.I * ((α * (2 ^ m : ℕ) : ℝ) : ℂ)) else 1
      else 0 := by
  rw [zGate_eq_phase, phaseGate_apply]

/-- Matrix entries of `cbGate α m` for `|α| ≤ 1` (Equation 12, `main.tex:207`):
target on wire `0`, control on wire `1`. -/
theorem cbGate_apply {α : ℝ} (hα : |α| ≤ 1) (m : ℕ) (y x : Fin 2 → Bool) :
    (cbGate α m : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 1 = x 1 then
        if x 1 then
          if y 0 = x 0 then ((α ^ (2 ^ m) : ℝ) : ℂ)
          else if y 0 then (Real.sqrt (1 - α ^ (2 ^ (m + 1))) : ℂ)
          else -(Real.sqrt (1 - α ^ (2 ^ (m + 1))) : ℂ)
        else if y 0 = x 0 then 1 else 0
      else 0 := by
  rw [cbGate_eq_controlled, targetFirstControlled_apply, bGate_apply hα]

/-! ### Asymptotic Limits and Norm Distances (Section 2.2, `main.tex:103`) -/

/-- The gate product `X H` equals `R_y(π / 2) = (1/√2) [[1, -1], [1, 1]]`. -/
theorem not_mul_hadamard_eq_ry_pi_div_two :
    Gate.not * Gate.hadamard = ryGate (Real.pi / 2) := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, ryGate_apply]
  have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
      (∑ z : Fin 1 → Bool, f z) = f (fun _ ↦ true) + f (fun _ ↦ false) := by
    intro f
    let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
    rw [← Fintype.sum_equiv e (fun b ↦ f (fun _ ↦ b)) f (fun _ ↦ rfl), Fintype.sum_bool]
  rw [hsum]
  have hnot : ∀ a b : Fin 1 → Bool,
      (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
        if a 0 = !b 0 then 1 else 0 := by
    intro a b
    dsimp only [Gate.not, Gate.ofInvolutive]
    rw [Gate.ofPerm_apply]
    have heq : (a = fun _ ↦ !b 0) ↔ a 0 = !b 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
    exact if_congr heq rfl rfl
  rw [hnot, hnot, Gate.hadamard_apply, Gate.hadamard_apply]
  have hq : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  rw [hq, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hrt : (Real.sqrt 2 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [h2]
    exact Real.sq_sqrt (by norm_num)
  rw [hrt]
  cases hy : y 0 <;> cases hx : x 0 <;> simp

/-- As `α → 1`, `A_m` converges entrywise to `X H` (`main.tex:103`). -/
theorem aGate_tendsto_xh (m : ℕ) (y x : Fin 1 → Bool) :
    Tendsto (fun α : ℝ ↦ (aGate α m : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x)
      (𝓝 1) (𝓝 ((Gate.not * Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x)) := by
  have htarget : (Gate.not * Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      (aGate 1 m : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x := by
    rw [← Submonoid.coe_mul, not_mul_hadamard_eq_ry_pi_div_two]
    have ha1 : aGate 1 m = ryGate (Real.pi / 2) := by
      rw [aGate_eq_ofRatio, aGateOfRatio_eq_ry, one_pow, Real.arctan_one]
      congr 1; ring
    rw [ha1]
  rw [htarget]
  have hcont : Continuous (fun α : ℝ ↦
      (aGate α m : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x) := by
    simp_rw [aGate_apply]
    have hpow1 : Continuous (fun α : ℝ ↦ α ^ (2 ^ (m + 1))) := continuous_pow _
    have hpow2 : Continuous (fun α : ℝ ↦ α ^ (2 ^ m)) := continuous_pow _
    have hpos : ∀ α : ℝ, Real.sqrt (1 + α ^ (2 ^ (m + 1))) ≠ 0 := by
      intro α
      refine ne_of_gt (Real.sqrt_pos.mpr ?_)
      have hsq : 0 ≤ α ^ (2 ^ (m + 1)) := by
        rw [pow_succ, pow_mul]; exact sq_nonneg _
      linarith
    have hinv : Continuous (fun α : ℝ ↦ (((Real.sqrt (1 + α ^ (2 ^ (m + 1))))⁻¹ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((Real.continuous_sqrt.comp (continuous_const.add hpow1)).inv₀ hpos)
    split_ifs
    · exact hinv.mul continuous_const
    · exact hinv.mul (Complex.continuous_ofReal.comp hpow2)
    · exact hinv.mul (Complex.continuous_ofReal.comp hpow2).neg
  exact hcont.continuousAt

/-- As `α → 1` within `[-1, 1]`, `B_m` converges entrywise to the identity gate `I`
(`main.tex:103`). -/
theorem bGate_tendsto_one (m : ℕ) (y x : Fin 1 → Bool) :
    Tendsto (fun α : ℝ ↦ (bGate α m : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x)
      (𝓝[Set.Icc (-1 : ℝ) 1] 1) (𝓝 ((1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x)) := by
  have htarget : (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      (bGate 1 m : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x := by
    rw [bGate_apply (by norm_num : |(1 : ℝ)| ≤ 1), Matrix.one_apply]
    have hyx : (y = x) ↔ (y 0 = x 0) :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
    rw [if_congr hyx rfl rfl]
    simp
  rw [htarget]
  have hcont : Continuous (fun α : ℝ ↦
      (bGate α m : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x) := by
    simp_rw [bGate_eq_ofCos, bGateOfCos_eq_ry, ryGate_apply]
    have harg : Continuous (fun α : ℝ ↦ 2 * Real.arccos (α ^ (2 ^ m)) / 2) :=
      (continuous_const.mul (Real.continuous_arccos.comp (continuous_pow _))).div_const 2
    split_ifs
    · exact Complex.continuous_ofReal.comp (Real.continuous_cos.comp harg)
    · exact Complex.continuous_ofReal.comp (Real.continuous_sin.comp harg)
    · exact (Complex.continuous_ofReal.comp (Real.continuous_sin.comp harg)).neg
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- For `|α| < 1`, `α^(2^m) → 0` as `m → ∞`. -/
private theorem pow_two_pow_tendsto_zero {α : ℝ} (hα : |α| < 1) :
    Tendsto (fun m : ℕ ↦ α ^ (2 ^ m)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ ↦ α ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hα
  have hmono : Tendsto (fun m : ℕ ↦ 2 ^ m) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.lt_two_pow_self.le) tendsto_id
  exact hbase.comp hmono

/-- As `m → ∞` for `|α| < 1`, `A_m` converges entrywise to the identity gate `I`
(`main.tex:103`). -/
theorem aGate_tendsto_one_atTop {α : ℝ} (hα : |α| < 1) (y x : Fin 1 → Bool) :
    Tendsto (fun m : ℕ ↦ (aGate α m : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x)
      atTop (𝓝 ((1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x)) := by
  have h0 : (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      (aGateOfRatio 0 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x := by
    rw [aGateOfRatio_apply, Matrix.one_apply]
    have hyx : (y = x) ↔ (y 0 = x 0) :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
    rw [if_congr hyx rfl rfl]
    simp
  rw [h0]
  have hcont : Continuous (fun r : ℝ ↦
      (aGateOfRatio r : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x) := by
    simp_rw [aGateOfRatio_apply]
    have hpos : ∀ r : ℝ, Real.sqrt (1 + r ^ 2) ≠ 0 :=
      fun r ↦ ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hinv : Continuous (fun r : ℝ ↦ (((Real.sqrt (1 + r ^ 2))⁻¹ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).inv₀ hpos)
    split_ifs
    · exact hinv.mul continuous_const
    · exact hinv.mul Complex.continuous_ofReal
    · exact hinv.mul Complex.continuous_ofReal.neg
  simp_rw [aGate_eq_ofRatio]
  exact (hcont.continuousAt.tendsto).comp (pow_two_pow_tendsto_zero hα)

/-- As `m → ∞` for `|α| < 1`, `B_m` converges entrywise to `R_y(π) = [[0, -1], [1, 0]]`, whose
action on `|0⟩` agrees with `X |0⟩ = |1⟩` (`main.tex:103`). -/
theorem bGate_tendsto_ryPi_atTop {α : ℝ} (hα : |α| < 1) (y x : Fin 1 → Bool) :
    Tendsto (fun m : ℕ ↦ (bGate α m : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x)
      atTop (𝓝 ((ryGate Real.pi : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x)) := by
  have hpi : ryGate Real.pi = bGateOfCos 0 := by
    rw [bGateOfCos_eq_ry, Real.arccos_zero]
    congr 1; ring
  rw [hpi]
  have hcont : Continuous (fun c : ℝ ↦
      (bGateOfCos c : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x) := by
    simp_rw [bGateOfCos_eq_ry, ryGate_apply]
    have harg : Continuous (fun c : ℝ ↦ 2 * Real.arccos c / 2) :=
      (continuous_const.mul Real.continuous_arccos).div_const 2
    split_ifs
    · exact Complex.continuous_ofReal.comp (Real.continuous_cos.comp harg)
    · exact Complex.continuous_ofReal.comp (Real.continuous_sin.comp harg)
    · exact (Complex.continuous_ofReal.comp (Real.continuous_sin.comp harg)).neg
  simp_rw [bGate_eq_ofCos]
  exact (hcont.continuousAt.tendsto).comp (pow_two_pow_tendsto_zero hα)

/-- On the ancilla initial state `|0⟩`, `B_m |0⟩ → |1⟩ = X |0⟩` as `m → ∞` for `|α| < 1`. -/
theorem bGate_ket_false_tendsto_ket_true {α : ℝ} (hα : |α| < 1) (y : Fin 1 → Bool) :
    Tendsto (fun m : ℕ ↦ (unitaryEquiv (bGate α m) (ket (fun _ ↦ false))).ofLp y)
      atTop (𝓝 ((ket (fun _ : Fin 1 ↦ true)).ofLp y)) := by
  have hcol : ∀ m, (unitaryEquiv (bGate α m) (ket (fun _ ↦ false))).ofLp y =
      (bGate α m : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y (fun _ ↦ false) := by
    intro m
    rw [unitaryEquiv_apply, Matrix.mulVec]
    simp only [dotProduct, ket_apply]
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ false)]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (mem_univ _) h
  simp_rw [hcol]
  have hket : (ket (fun _ : Fin 1 ↦ true)).ofLp y =
      (ryGate Real.pi : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y (fun _ ↦ false) := by
    rw [ket_apply, ryGate_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hy : (y = fun _ ↦ true) ↔ y 0 = true :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
    rw [if_congr hy rfl rfl]
    cases y 0 <;> simp
  rw [hket]
  exact bGate_tendsto_ryPi_atTop hα y (fun _ ↦ false)

/-- Exact Euclidean norm of `(R_y(θ) - R_y(φ)) ψ` for any `1`-qubit state `ψ`:
`‖R_y(θ) ψ - R_y(φ) ψ‖ = √(2 (1 - cos((θ - φ) / 2))) · ‖ψ‖`. -/
theorem norm_ryGate_sub_ryGate (θ φ : ℝ) (ψ : Qubits 1) :
    ‖unitaryEquiv (ryGate θ) ψ - unitaryEquiv (ryGate φ) ψ‖ =
      Real.sqrt (2 * (1 - Real.cos ((θ - φ) / 2))) * ‖ψ‖ := by
  have hrhs_nonneg : 0 ≤ Real.sqrt (2 * (1 - Real.cos ((θ - φ) / 2))) * ‖ψ‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hsq : ‖unitaryEquiv (ryGate θ) ψ - unitaryEquiv (ryGate φ) ψ‖ ^ 2 =
      (Real.sqrt (2 * (1 - Real.cos ((θ - φ) / 2))) * ‖ψ‖) ^ 2 := by
    have hcos_le : Real.cos ((θ - φ) / 2) ≤ 1 := Real.cos_le_one _
    rw [mul_pow, Real.sq_sqrt (by linarith), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsum : ∀ f : (Fin 1 → Bool) → ℝ,
        (∑ z : Fin 1 → Bool, f z) = f (fun _ ↦ true) + f (fun _ ↦ false) := by
      intro f
      let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
      rw [← Fintype.sum_equiv e (fun b ↦ f (fun _ ↦ b)) f (fun _ ↦ rfl), Fintype.sum_bool]
    have hsumC : ∀ f : (Fin 1 → Bool) → ℂ,
        (∑ z : Fin 1 → Bool, f z) = f (fun _ ↦ true) + f (fun _ ↦ false) := by
      intro f
      let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
      rw [← Fintype.sum_equiv e (fun b ↦ f (fun _ ↦ b)) f (fun _ ↦ rfl), Fintype.sum_bool]
    rw [hsum, hsum]
    set c : ℝ := Real.cos (θ / 2) - Real.cos (φ / 2)
    set s : ℝ := Real.sin (θ / 2) - Real.sin (φ / 2)
    set u : ℂ := ψ.ofLp (fun _ ↦ false)
    set v : ℂ := ψ.ofLp (fun _ ↦ true)
    have hpt0 : (unitaryEquiv (ryGate θ) ψ - unitaryEquiv (ryGate φ) ψ).ofLp (fun _ ↦ false) =
        (c : ℂ) * u - (s : ℂ) * v := by
      simp only [PiLp.sub_apply, unitaryEquiv_apply, Matrix.mulVec, dotProduct, hsumC,
        ryGate_apply, Bool.false_eq_true, ↓reduceIte, c, s, u, v, Complex.ofReal_sub]
      ring
    have hpt1 : (unitaryEquiv (ryGate θ) ψ - unitaryEquiv (ryGate φ) ψ).ofLp (fun _ ↦ true) =
        (s : ℂ) * u + (c : ℂ) * v := by
      simp only [PiLp.sub_apply, unitaryEquiv_apply, Matrix.mulVec, dotProduct, hsumC,
        ryGate_apply, Bool.true_eq_false, ↓reduceIte, c, s, u, v, Complex.ofReal_sub]
      ring
    rw [hpt0, hpt1]
    have hnorm_id : ‖(s : ℂ) * u + (c : ℂ) * v‖ ^ 2 + ‖(c : ℂ) * u - (s : ℂ) * v‖ ^ 2 =
        (c ^ 2 + s ^ 2) * (‖v‖ ^ 2 + ‖u‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [hnorm_id]
    have hcs : c ^ 2 + s ^ 2 = 2 * (1 - Real.cos ((θ - φ) / 2)) := by
      have hsub : (θ - φ) / 2 = θ / 2 - φ / 2 := by ring
      rw [hsub, Real.cos_sub]
      have h1 := Real.cos_sq_add_sin_sq (θ / 2)
      have h2 := Real.cos_sq_add_sin_sq (φ / 2)
      dsimp only [c, s]
      nlinarith
    rw [hcs]
  nlinarith [norm_nonneg (unitaryEquiv (ryGate θ) ψ - unitaryEquiv (ryGate φ) ψ)]

/-- Spectral/Euclidean distance from `aGateOfRatio r` to the identity gate is bounded by `|r|`
(justifying the truncation criterion in Section 4.2, `main.tex:255`). -/
theorem norm_aGateOfRatio_sub_one_le (r : ℝ) (ψ : Qubits 1) :
    ‖unitaryEquiv (aGateOfRatio r) ψ - ψ‖ ≤ |r| * ‖ψ‖ := by
  have hid : unitaryEquiv (ryGate 0) ψ = ψ := by
    have hry0 : ryGate 0 = 1 := by
      apply Subtype.ext; ext y x
      rw [ryGate_apply, Submonoid.coe_one, Matrix.one_apply]
      have hyx : (y = x) ↔ (y 0 = x 0) :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
      rw [if_congr hyx rfl rfl]
      simp
    rw [hry0, unitaryEquiv_one]
  have hsub : unitaryEquiv (aGateOfRatio r) ψ - ψ =
      unitaryEquiv (ryGate (2 * Real.arctan r)) ψ - unitaryEquiv (ryGate 0) ψ := by
    rw [aGateOfRatio_eq_ry, hid]
  rw [hsub, norm_ryGate_sub_ryGate]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg ψ)
  have hhalf : (2 * Real.arctan r - 0) / 2 = Real.arctan r := by ring
  rw [hhalf, Real.cos_arctan]
  have hs : 1 ≤ Real.sqrt (1 + r ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + r ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hs_pos : 0 < Real.sqrt (1 + r ^ 2) := by linarith
  have hrad : 2 * (1 - 1 / Real.sqrt (1 + r ^ 2)) ≤ r ^ 2 := by
    set s : ℝ := Real.sqrt (1 + r ^ 2)
    have hsq : s ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
    have hmul : 2 * (s - 1) ≤ r ^ 2 * s := by
      have hfactor : r ^ 2 = (s - 1) * (s + 1) := by nlinarith
      have hprod : 2 ≤ (s + 1) * s := by nlinarith
      nlinarith
    rw [one_div]
    have hmul2 : 2 * (1 - s⁻¹) * s = 2 * (s - 1) := by
      field_simp [hs_pos.ne']
    nlinarith
  calc Real.sqrt (2 * (1 - 1 / Real.sqrt (1 + r ^ 2)))
      ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hrad
    _ = |r| := Real.sqrt_sq_eq_abs r

/-- Exact Euclidean distance between `A_m` and `X H` (`main.tex:295`, `‖A_1 - X H‖ = δ`). -/
theorem norm_aGate_sub_xh (α : ℝ) (m : ℕ) (ψ : Qubits 1) :
    ‖unitaryEquiv (aGate α m) ψ - unitaryEquiv (Gate.not * Gate.hadamard) ψ‖ =
      Real.sqrt (2 - Real.sqrt 2 * (1 + α ^ (2 ^ m)) / Real.sqrt (1 + α ^ (2 ^ (m + 1)))) *
        ‖ψ‖ := by
  rw [not_mul_hadamard_eq_ry_pi_div_two, aGate_eq_ofRatio, aGateOfRatio_eq_ry,
    norm_ryGate_sub_ryGate]
  congr 2
  have hsub : (2 * Real.arctan (α ^ (2 ^ m)) - Real.pi / 2) / 2 =
      Real.arctan (α ^ (2 ^ m)) - Real.pi / 4 := by ring
  rw [hsub, Real.cos_sub, Real.cos_arctan, Real.sin_arctan, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have hsq : (α ^ (2 ^ m)) ^ 2 = α ^ (2 ^ (m + 1)) := by
    rw [← pow_mul, mul_comm (2 ^ m) 2, ← pow_succ']
  rw [hsq]
  ring

/-- Exact Euclidean distance between `B_m` and the identity gate for `|α| ≤ 1`:
`‖B_m ψ - ψ‖ = √(2 (1 - α^(2^m))) · ‖ψ‖`. -/
theorem norm_bGate_sub_one {α : ℝ} (hα : |α| ≤ 1) (m : ℕ) (ψ : Qubits 1) :
    ‖unitaryEquiv (bGate α m) ψ - ψ‖ = Real.sqrt (2 * (1 - α ^ (2 ^ m))) * ‖ψ‖ := by
  have hid : unitaryEquiv (ryGate 0) ψ = ψ := by
    have hry0 : ryGate 0 = 1 := by
      apply Subtype.ext; ext y x
      rw [ryGate_apply, Submonoid.coe_one, Matrix.one_apply]
      have hyx : (y = x) ↔ (y 0 = x 0) :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
      rw [if_congr hyx rfl rfl]
      simp
    rw [hry0, unitaryEquiv_one]
  have hsub : unitaryEquiv (bGate α m) ψ - ψ =
      unitaryEquiv (ryGate (2 * Real.arccos (α ^ (2 ^ m)))) ψ - unitaryEquiv (ryGate 0) ψ := by
    rw [bGate_eq_ofCos, bGateOfCos_eq_ry, hid]
  rw [hsub, norm_ryGate_sub_ryGate]
  have hc : |α ^ (2 ^ m)| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg α) hα
  have hhalf : (2 * Real.arccos (α ^ (2 ^ m)) - 0) / 2 = Real.arccos (α ^ (2 ^ m)) := by ring
  rw [hhalf, Real.cos_arccos (neg_le_of_abs_le hc) (le_of_abs_le hc)]

/-! ### Figure 2 Decompositions of Controlled and Doubly-Controlled Rotations (`main.tex:88,
  112`) -/

/-- Helper wire embedding for placing a 1-qubit gate on wire `w : Fin n`. -/
def wire1 {n : ℕ} (w : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ w, fun a b _ ↦ Subsingleton.elim a b⟩

@[simp]
theorem wire1_apply {n : ℕ} (w : Fin n) (i : Fin 1) : wire1 w i = w := by rfl

/-- Helper wire embedding for placing a 2-qubit gate on distinct wires `w₀, w₁ : Fin n`. -/
def wire2 {n : ℕ} (w₀ w₁ : Fin n) (h : w₀ ≠ w₁) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then w₀ else w₁, fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab h
    · exact absurd hab.symm h
    · rfl⟩

@[simp]
theorem wire2_zero {n : ℕ} (w₀ w₁ : Fin n) (h : w₀ ≠ w₁) : wire2 w₀ w₁ h 0 = w₀ := by rfl

@[simp]
theorem wire2_one {n : ℕ} (w₀ w₁ : Fin n) (h : w₀ ≠ w₁) : wire2 w₀ w₁ h 1 = w₁ := by rfl

/-- Helper wire embedding for placing a 3-qubit gate on pairwise distinct wires `w₀, w₁, w₂`. -/
def wire3 {n : ℕ} (w₀ w₁ w₂ : Fin n) (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h12 : w₁ ≠ w₂) :
    Fin 3 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then w₀ else if i = 1 then w₁ else w₂, fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp at hab
    · rfl
    · exact absurd hab h01
    · exact absurd hab h02
    · exact absurd hab.symm h01
    · rfl
    · exact absurd hab h12
    · exact absurd hab.symm h02
    · exact absurd hab.symm h12
    · rfl⟩

@[simp]
theorem wire3_zero {n : ℕ} (w₀ w₁ w₂ : Fin n) (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h12 : w₁ ≠ w₂) :
    wire3 w₀ w₁ w₂ h01 h02 h12 0 = w₀ := by rfl

@[simp]
theorem wire3_one {n : ℕ} (w₀ w₁ w₂ : Fin n) (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h12 : w₁ ≠ w₂) :
    wire3 w₀ w₁ w₂ h01 h02 h12 1 = w₁ := by rfl

@[simp]
theorem wire3_two {n : ℕ} (w₀ w₁ w₂ : Fin n) (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h12 : w₁ ≠ w₂) :
    wire3 w₀ w₁ w₂ h01 h02 h12 2 = w₂ := by rfl

/-- Sum over `Fin 1 → Bool` splits into `true` and `false`. -/
private theorem sum_fin1_bool (f : (Fin 1 → Bool) → ℂ) :
    (∑ z : Fin 1 → Bool, f z) = f (fun _ ↦ true) + f (fun _ ↦ false) := by
  let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  rw [← Fintype.sum_equiv e (fun b ↦ f (fun _ ↦ b)) f (fun _ ↦ rfl), Fintype.sum_bool]

/-- Matrix entries of `Gate.not`. -/
private theorem gate_not_apply (a b : Fin 1 → Bool) :
    (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
      if a 0 = !b 0 then 1 else 0 := by
  dsimp only [Gate.not, Gate.ofInvolutive]
  rw [Gate.ofPerm_apply]
  have heq : (a = fun _ ↦ !b 0) ↔ a 0 = !b 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  exact if_congr heq rfl rfl

/-- General 2-qubit CNOT-conjugated circuit `[V₁, CNOT, V₂, CNOT]` with control on wire `0` and
target on wire `1` (Figure 2 Top pattern, `main.tex:88, 112`). -/
noncomputable def cnotConjCircuit (V₁ V₂ : Gate 1) : Circuit 2 :=
  [ ⟨1, V₁, wire1 1⟩,
    ⟨2, Gate.cnot, wire2 0 1 (by decide)⟩,
    ⟨1, V₂, wire1 1⟩,
    ⟨2, Gate.cnot, wire2 0 1 (by decide)⟩ ]

/-- Helper: single-qubit gate evaluation on wire `1` of a 2-qubit state. -/
private theorem eval_wire1_one (V : Gate 1) (ψ : Qubits 2) (z : Fin 2 → Bool) :
    ((⟨1, V, wire1 1⟩ : PlacedGate 2).eval ψ).ofLp z =
      (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ z 1) (fun _ ↦ false) *
        ψ.ofLp (Function.update z 1 false) +
      (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ z 1) (fun _ ↦ true) *
        ψ.ofLp (Function.update z 1 true) := by
  rw [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  let eqv : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun w ↦ (w 0, w 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun w ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv eqv
    (fun w ↦ ((⟨1, V, wire1 1⟩ : PlacedGate 2).matrix :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) z w * ψ.ofLp w)
    (fun p ↦ ((⟨1, V, wire1 1⟩ : PlacedGate 2).matrix :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) z (eqv.symm p) *
      ψ.ofLp (eqv.symm p))
    (fun w ↦ by rw [eqv.symm_apply_apply])]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (z 0)]
  · rw [Fintype.sum_bool, add_comm]
    have hupd : ∀ b : Bool, eqv.symm (z 0, b) = Function.update z 1 b := fun b ↦ by
      ext i; fin_cases i <;> simp [eqv, Function.update]
    rw [hupd false, hupd true]
    have hmat : ∀ b : Bool,
        ((⟨1, V, wire1 1⟩ : PlacedGate 2).matrix :
            Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) z
          (Function.update z 1 b) =
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ z 1) (fun _ ↦ b) := by
      intro b
      rw [PlacedGate.matrix_apply]
      have hcond : ∀ j : Fin 2, (¬∃ i : Fin 1, wire1 1 i = j) →
          z j = Function.update z 1 b j := by
        intro j hj
        fin_cases j
        · simp [Function.update]
        · exfalso; exact hj ⟨0, rfl⟩
      simp only [eq_true hcond, ↓reduceIte]
      congr 1
    rw [hmat false, hmat true]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hzero : ((⟨1, V, wire1 1⟩ : PlacedGate 2).matrix :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) z (eqv.symm (a, b)) = 0 := by
      rw [PlacedGate.matrix_apply]
      have hnc : ¬∀ j : Fin 2, (¬∃ i : Fin 1, wire1 1 i = j) →
          z j = eqv.symm (a, b) j := by
        push Not
        refine ⟨0, ?_, ?_⟩
        · intro i; rw [wire1_apply]; decide
        · simp [eqv, Ne.symm ha]
      simp only [eq_false hnc, ↓reduceIte]
    rw [hzero, zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- Helper: CNOT evaluation with control on wire `0` and target on wire `1`. -/
private theorem eval_cnot_01 (ψ : Qubits 2) (z : Fin 2 → Bool) :
    ((⟨2, Gate.cnot, wire2 0 1 (by decide)⟩ : PlacedGate 2).eval ψ).ofLp z =
      ψ.ofLp (Function.update z 1 (z 1 ^^ z 0)) := by
  have hinv : Function.Involutive (fun w : Fin 2 → Bool ↦ Function.update w 1 (w 1 ^^ w 0)) :=
    fun w ↦ by funext i; fin_cases i <;> simp [Function.update]
  refine PlacedGate.eval_apply_of_involutive _ hinv ?_ ψ z
  intro w
  dsimp only [Gate.cnot, Gate.ofInvolutive]
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  ext i
  fin_cases i
  · change (splitEquiv (wire2 0 1 (by decide))).symm _ (wire2 0 1 (by decide) 0) = _
    rw [splitEquiv_symm_apply_wire]
    dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk]
    simp [Function.update]
  · change (splitEquiv (wire2 0 1 (by decide))).symm _ (wire2 0 1 (by decide) 1) = _
    rw [splitEquiv_symm_apply_wire]
    dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk]
    simp [Function.update]

/-- Exact matrix entries of `cnotConjCircuit V₁ V₂`: applies `V₂ * V₁` when control is `false` and
`X * V₂ * X * V₁` when control is `true`. -/
theorem cnotConjCircuit_matrix (V₁ V₂ : Gate 1) (y x : Fin 2 → Bool) :
    (Circuit.matrix (cnotConjCircuit V₁ V₂) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if x 0 then
          ((Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
            (V₂ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
            (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
            (V₁ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
            (fun _ ↦ y 1) (fun _ ↦ x 1)
        else
          ((V₂ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
            (V₁ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
            (fun _ ↦ y 1) (fun _ ↦ x 1)
      else 0 := by
  have hcol : (Circuit.matrix (cnotConjCircuit V₁ V₂) :
      Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      ((cnotConjCircuit V₁ V₂).eval (ket x)).ofLp y := by
    rw [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
    · simp [ket_apply]
    · intro z _ hzx; simp [ket_apply, hzx]
    · intro h; exact absurd (mem_univ x) h
  rw [hcol]
  simp only [cnotConjCircuit, Circuit.eval_cons, Circuit.eval_nil, eval_cnot_01, eval_wire1_one]
  have hupd_eq : ∀ (w : Fin 2 → Bool) (b : Bool),
      (Function.update w 1 b = x) ↔ (w 0 = x 0 ∧ b = x 1) := by
    intro w b
    simp only [funext_iff, Fin.forall_fin_two, Fin.isValue, Function.update]
    simp
  simp only [ket_apply, hupd_eq, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;> cases hy1 : y 1 <;> cases hx1 : x 1 <;>
    simp only [Matrix.mul_apply, sum_fin1_bool, gate_not_apply, Bool.false_eq_true,
      Bool.true_eq_false, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      ↓reduceIte, and_true, and_false, mul_one, mul_zero, zero_mul, add_zero, zero_add] <;>
    ring

/-- General controlled-gate criterion for Figure 2 (Top): if `V₂ * V₁ = 1` and
`X * V₂ * X * V₁ = U`, then `cnotConjCircuit V₁ V₂` equals `Gate.controlled U`. -/
theorem cnotConjCircuit_eq_controlled (U V₁ V₂ : Gate 1)
    (h0 : (V₂ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * V₁ = 1)
    (h1 : (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * V₂ * Gate.not * V₁ = U) :
    Circuit.matrix (cnotConjCircuit V₁ V₂) = Gate.controlled U := by
  apply Subtype.ext
  ext y x
  rw [cnotConjCircuit_matrix, Gate.controlled_apply]
  by_cases hy0 : y 0 = x 0
  · simp only [hy0, ↓reduceIte]
    cases hx0 : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0' := congrFun (congrFun h0 (fun _ ↦ y 1)) (fun _ ↦ x 1)
      rw [Matrix.one_apply] at h0'
      simp only [funext_iff, Fin.forall_fin_one, Fin.isValue] at h0'
      rw [h0']
    · simp only [↓reduceIte]
      exact congrFun (congrFun h1 _) _
  · simp only [hy0, ↓reduceIte]

/-- Single-qubit SU(2) rotation matrix `R_{n̂}(θ) = cos(θ/2) I - i sin(θ/2) (n_x X + n_y Y + n_z Z)`
for a Bloch-sphere axis `(nx, ny, nz)`. -/
noncomputable def su2AxisMatrix (nx ny nz θ : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun y x ↦
    if y 0 = x 0 then
      if y 0 then (Real.cos (θ / 2) : ℂ) + Complex.I * (nz * Real.sin (θ / 2) : ℝ)
      else (Real.cos (θ / 2) : ℂ) - Complex.I * (nz * Real.sin (θ / 2) : ℝ)
    else if y 0 then ((ny : ℂ) - Complex.I * (nx : ℂ)) * (Real.sin (θ / 2) : ℂ)
    else -(((ny : ℂ) + Complex.I * (nx : ℂ)) * (Real.sin (θ / 2) : ℂ))

theorem su2AxisMatrix_mem_unitaryGroup {nx ny nz : ℝ} (haxis : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1)
    (θ : ℝ) : su2AxisMatrix nx ny nz θ ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply, sum_fin1_bool]
  simp only [Matrix.star_apply, su2AxisMatrix, Matrix.of_apply]
  have htrig : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (θ / 2)
  have htrigC : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast htrig
  have haxisC : (nx : ℂ) ^ 2 + (ny : ℂ) ^ 2 + (nz : ℂ) ^ 2 = 1 := by
    exact_mod_cast haxis
  have hI2 : Complex.I ^ 2 + 1 = 0 := by norm_num [Complex.I_sq]
  have hyx : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  rw [if_congr hyx rfl rfl]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Complex.star_def,
      map_add, map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul]
  · linear_combination htrigC + (Real.sin (θ / 2) : ℂ) ^ 2 * haxisC -
      ((nx : ℂ) ^ 2 + (nz : ℂ) ^ 2) * (Real.sin (θ / 2) : ℂ) ^ 2 * hI2
  · ring
  · ring
  · linear_combination htrigC + (Real.sin (θ / 2) : ℂ) ^ 2 * haxisC -
      ((nx : ℂ) ^ 2 + (nz : ℂ) ^ 2) * (Real.sin (θ / 2) : ℂ) ^ 2 * hI2

/-- Single-qubit rotation gate `R_{n̂}(θ) : Gate 1` about unit axis `(nx, ny, nz)`. -/
noncomputable def su2AxisGate (nx ny nz : ℝ) (haxis : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1)
    (θ : ℝ) : Gate 1 :=
  ⟨su2AxisMatrix nx ny nz θ, su2AxisMatrix_mem_unitaryGroup haxis θ⟩

theorem su2AxisGate_apply (nx ny nz : ℝ) (haxis : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1)
    (θ : ℝ) (y x : Fin 1 → Bool) :
    (su2AxisGate nx ny nz haxis θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if y 0 then (Real.cos (θ / 2) : ℂ) + Complex.I * (nz * Real.sin (θ / 2) : ℝ)
        else (Real.cos (θ / 2) : ℂ) - Complex.I * (nz * Real.sin (θ / 2) : ℝ)
      else if y 0 then ((ny : ℂ) - Complex.I * (nx : ℂ)) * (Real.sin (θ / 2) : ℂ)
      else -(((ny : ℂ) + Complex.I * (nx : ℂ)) * (Real.sin (θ / 2) : ℂ)) := by rfl

/-- `su2AxisGate 0 1 0 _ θ` coincides with `ryGate θ`. -/
theorem su2AxisGate_y_eq_ryGate (θ : ℝ) :
    su2AxisGate 0 1 0 (by norm_num) θ = ryGate θ := by
  apply Subtype.ext; ext y x
  rw [su2AxisGate_apply, ryGate_apply]
  cases y 0 <;> cases x 0 <;> simp

/-- `su2AxisGate 1 0 0 _ θ` is the Pauli-`X` rotation gate `R_x(θ)`. -/
noncomputable def rxGate (θ : ℝ) : Gate 1 :=
  su2AxisGate 1 0 0 (by norm_num) θ

/-- `su2AxisGate 0 0 1 _ θ` is the symmetric Pauli-`Z` rotation gate
`R_z(θ) = diag(e^{-i θ / 2}, e^{i θ / 2})`. -/
noncomputable def symRzGate (θ : ℝ) : Gate 1 :=
  su2AxisGate 0 0 1 (by norm_num) θ

/-- Group multiplication law for rotations about the same unit axis:
`R_{n̂}(φ₁) * R_{n̂}(φ₂) = R_{n̂}(φ₁ + φ₂)`. -/
theorem su2AxisGate_mul (nx ny nz : ℝ) (haxis : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1) (φ₁ φ₂ : ℝ) :
    (su2AxisGate nx ny nz haxis φ₁ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (su2AxisGate nx ny nz haxis φ₂ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (su2AxisGate nx ny nz haxis (φ₁ + φ₂) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext y x
  rw [Matrix.mul_apply, sum_fin1_bool]
  simp only [su2AxisGate_apply]
  have hcos : (Real.cos ((φ₁ + φ₂) / 2) : ℂ) =
      (Real.cos (φ₁ / 2) : ℂ) * (Real.cos (φ₂ / 2) : ℂ) -
        (Real.sin (φ₁ / 2) : ℂ) * (Real.sin (φ₂ / 2) : ℂ) := by
    have := Real.cos_add (φ₁ / 2) (φ₂ / 2)
    have hadd : φ₁ / 2 + φ₂ / 2 = (φ₁ + φ₂) / 2 := by ring
    rw [hadd] at this
    exact_mod_cast this
  have hsin : (Real.sin ((φ₁ + φ₂) / 2) : ℂ) =
      (Real.sin (φ₁ / 2) : ℂ) * (Real.cos (φ₂ / 2) : ℂ) +
        (Real.cos (φ₁ / 2) : ℂ) * (Real.sin (φ₂ / 2) : ℂ) := by
    have := Real.sin_add (φ₁ / 2) (φ₂ / 2)
    have hadd : φ₁ / 2 + φ₂ / 2 = (φ₁ + φ₂) / 2 := by ring
    rw [hadd] at this
    exact_mod_cast this
  have haxisC : (nx : ℂ) ^ 2 + (ny : ℂ) ^ 2 + (nz : ℂ) ^ 2 = 1 := by exact_mod_cast haxis
  have hI2 : Complex.I ^ 2 + 1 = 0 := by norm_num [Complex.I_sq]
  cases y 0 <;> cases x 0 <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    Complex.ofReal_mul, hcos, hsin]
  · linear_combination -((Real.sin (φ₁ / 2) : ℂ) * (Real.sin (φ₂ / 2) : ℂ)) * haxisC +
      ((nx : ℂ) ^ 2 + (nz : ℂ) ^ 2) * (Real.sin (φ₁ / 2) : ℂ) * (Real.sin (φ₂ / 2) : ℂ) * hI2
  · ring
  · ring
  · linear_combination -((Real.sin (φ₁ / 2) : ℂ) * (Real.sin (φ₂ / 2) : ℂ)) * haxisC +
      ((nx : ℂ) ^ 2 + (nz : ℂ) ^ 2) * (Real.sin (φ₁ / 2) : ℂ) * (Real.sin (φ₂ / 2) : ℂ) * hI2

/-- `su2AxisGate nx ny nz h 0 = 1`. -/
theorem su2AxisGate_zero (nx ny nz : ℝ) (haxis : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1) :
    (su2AxisGate nx ny nz haxis 0 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 := by
  ext y x
  rw [su2AxisGate_apply, Matrix.one_apply]
  have heq : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  rw [if_congr heq rfl rfl]
  cases y 0 <;> cases x 0 <;> simp

/-- Pauli-`X` conjugation of any rotation in the `YZ`-plane (`n_x = 0`) reverses the rotation
angle: `X R_{(0, n_y, n_z)}(-φ) X = R_{(0, n_y, n_z)}(φ)`. -/
theorem not_mul_yzAxis_mul_not (ny nz : ℝ) (haxis : (0 : ℝ) ^ 2 + ny ^ 2 + nz ^ 2 = 1) (φ : ℝ) :
    (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (su2AxisGate 0 ny nz haxis (-φ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      Gate.not =
      (su2AxisGate 0 ny nz haxis φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext y x
  have hneg : (-φ) / 2 = -(φ / 2) := by ring
  cases hy0 : y 0 <;> cases hx0 : x 0 <;>
    simp [Matrix.mul_apply, sum_fin1_bool, gate_not_apply, su2AxisGate_apply, hy0, hx0, hneg,
      Real.cos_neg, Real.sin_neg, sub_eq_add_neg]

/-- Exact Figure 2 (Top) decomposition for ANY rotation axis `(0, ny, nz)` in the `YZ`-plane
(covering both `R_y(θ)` and symmetric `R_z(θ)`): `cnotConjCircuit (R(θ/2)) (R(-θ/2))` implements
`Gate.controlled (R(θ))` (`main.tex:88, 112`). -/
theorem controlledYzCircuit_matrix (ny nz : ℝ) (haxis : (0 : ℝ) ^ 2 + ny ^ 2 + nz ^ 2 = 1)
    (θ : ℝ) :
    Circuit.matrix (cnotConjCircuit (su2AxisGate 0 ny nz haxis (θ / 2))
      (su2AxisGate 0 ny nz haxis (-(θ / 2)))) =
      Gate.controlled (su2AxisGate 0 ny nz haxis θ) := by
  refine cnotConjCircuit_eq_controlled _ _ _ ?_ ?_
  · rw [su2AxisGate_mul, neg_add_cancel, su2AxisGate_zero]
  · rw [not_mul_yzAxis_mul_not, su2AxisGate_mul]
    congr 1
    ring_nf

/-- Figure 2 (Top) decomposition of a controlled `R_y(θ)` gate (control on wire `0`, target on
wire `1`) into two single-qubit rotations `R_y(θ/2)`, `R_y(-θ/2)` and two CNOT gates
(`main.tex:88, 112`). -/
noncomputable def controlledRyCircuit (θ : ℝ) : Circuit 2 :=
  [ ⟨1, ryGate (θ / 2), wire1 1⟩,
    ⟨2, Gate.cnot, wire2 0 1 (by decide)⟩,
    ⟨1, ryGate (-(θ / 2)), wire1 1⟩,
    ⟨2, Gate.cnot, wire2 0 1 (by decide)⟩ ]

/-- Exact unitary identity for Figure 2 (Top): `controlledRyCircuit θ` implements
`Gate.controlled (ryGate θ)`. -/
theorem controlledRyCircuit_matrix (θ : ℝ) :
    Circuit.matrix (controlledRyCircuit θ) = Gate.controlled (ryGate θ) := by
  have h := controlledYzCircuit_matrix 1 0 (by norm_num) θ
  simpa [controlledRyCircuit, cnotConjCircuit, su2AxisGate_y_eq_ryGate] using h

/-- Exact Figure 2 (Top) decomposition specialized to symmetric `Z`-rotation `symRzGate θ`. -/
theorem controlledSymRzCircuit_matrix (θ : ℝ) :
    Circuit.matrix (cnotConjCircuit (symRzGate (θ / 2)) (symRzGate (-(θ / 2)))) =
      Gate.controlled (symRzGate θ) :=
  controlledYzCircuit_matrix 0 1 (by norm_num) θ

/-- Counterexample / impossibility for the literal "arbitrary axis `α`" phrasing of Figure 2
(Top) (`main.tex:112`): Pauli-`X` commutes with `rxGate`, so `X * rxGate φ₂ * X = rxGate φ₂`, and
NO choice of two `R_x`-rotations `φ₁, φ₂` in the two-CNOT pattern `cnotConjCircuit` can implement
`Gate.controlled (rxGate π)`. -/
theorem controlledRx_cnotConj_impossible (φ₁ φ₂ : ℝ) :
    Circuit.matrix (cnotConjCircuit (rxGate φ₁) (rxGate φ₂)) ≠
      Gate.controlled (rxGate Real.pi) := by
  have hcomm : (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (rxGate φ₂ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * Gate.not =
      (rxGate φ₂ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    ext y x
    cases hy0 : y 0 <;> cases hx0 : x 0 <;>
      simp [Matrix.mul_apply, sum_fin1_bool, gate_not_apply, rxGate, su2AxisGate_apply, hy0, hx0]
  intro heq
  have h00 := congrFun (congrFun (congrArg Subtype.val heq) (fun _ ↦ false)) (fun _ ↦ false)
  have h11 := congrFun (congrFun (congrArg Subtype.val heq) (fun i ↦ i = 0)) (fun i ↦ i = 0)
  rw [cnotConjCircuit_matrix, Gate.controlled_apply] at h00 h11
  simp only [↓reduceIte, Bool.false_eq_true] at h00 h11
  rw [hcomm] at h11
  have hdiag : ((rxGate φ₂ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (rxGate φ₁ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
      (fun _ ↦ false) (fun _ ↦ false) =
      (rxGate Real.pi : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ false) (fun _ ↦ false) := by
    simpa [← h00] using h11
  have h00' : ((rxGate φ₂ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (rxGate φ₁ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
      (fun _ ↦ false) (fun _ ↦ false) = 1 := h00
  rw [h00'] at hdiag
  simp only [rxGate, su2AxisGate_apply, ↓reduceIte, Bool.false_eq_true, zero_mul,
    Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero, sub_zero] at hdiag
  exact one_ne_zero hdiag

/-- Approximate controlled `R_y(θ)` circuit obtained by replacing the two single-qubit rotations
with approximations `V₁, V₂ : Gate 1`. -/
noncomputable def approxControlledRyCircuit (V₁ V₂ : Gate 1) : Circuit 2 :=
  [ ⟨1, V₁, wire1 1⟩,
    ⟨2, Gate.cnot, wire2 0 1 (by decide)⟩,
    ⟨1, V₂, wire1 1⟩,
    ⟨2, Gate.cnot, wire2 0 1 (by decide)⟩ ]

/-- General Figure 2 error-allocation bound (`main.tex:88`) for any `YZ`-plane rotation axis
`(0, ny, nz)`: approximating each of the two single-qubit rotations to operator-norm accuracy
`ε / 2` yields an approximation of `Gate.controlled (su2AxisGate 0 ny nz haxis θ)` to accuracy
`ε`. -/
theorem controlledYzCircuit_approx_error (ny nz : ℝ) (haxis : (0 : ℝ) ^ 2 + ny ^ 2 + nz ^ 2 = 1)
    (θ ε : ℝ) (V₁ V₂ : Gate 1)
    (h1 : ‖((⟨1, V₁, wire1 1⟩ : PlacedGate 2).matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) -
        ((⟨1, su2AxisGate 0 ny nz haxis (θ / 2), wire1 1⟩ : PlacedGate 2).matrix :
          Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)‖ ≤ ε / 2)
    (h2 : ‖((⟨1, V₂, wire1 1⟩ : PlacedGate 2).matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) -
        ((⟨1, su2AxisGate 0 ny nz haxis (-(θ / 2)), wire1 1⟩ : PlacedGate 2).matrix :
          Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)‖ ≤ ε / 2) :
    ‖(Circuit.matrix (cnotConjCircuit V₁ V₂) :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) -
      (Gate.controlled (su2AxisGate 0 ny nz haxis θ) :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)‖ ≤ ε := by
  rw [← controlledYzCircuit_matrix ny nz haxis θ]
  have hle := Circuit.norm_matrix_sub_matrix_le
    (cnotConjCircuit V₁ V₂)
    (cnotConjCircuit (su2AxisGate 0 ny nz haxis (θ / 2))
      (su2AxisGate 0 ny nz haxis (-(θ / 2)))) rfl
  refine hle.trans ?_
  simp only [cnotConjCircuit, List.zipWith_cons_cons,
    List.zipWith_nil_left, List.sum_cons, List.sum_nil, sub_self, norm_zero, add_zero, zero_add]
  linarith

/-- Figure 2 error-allocation bound (`main.tex:88`): approximating each of the two single-qubit
rotations in the controlled-rotation decomposition to operator-norm accuracy `ε / 2` yields an
approximation of `Gate.controlled (ryGate θ)` to accuracy `ε`. -/
theorem controlledRyCircuit_approx_error (θ ε : ℝ) (V₁ V₂ : Gate 1)
    (h1 : ‖((⟨1, V₁, wire1 1⟩ : PlacedGate 2).matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) -
        ((⟨1, ryGate (θ / 2), wire1 1⟩ : PlacedGate 2).matrix :
          Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)‖ ≤ ε / 2)
    (h2 : ‖((⟨1, V₂, wire1 1⟩ : PlacedGate 2).matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) -
        ((⟨1, ryGate (-(θ / 2)), wire1 1⟩ : PlacedGate 2).matrix :
          Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)‖ ≤ ε / 2) :
    ‖(Circuit.matrix (approxControlledRyCircuit V₁ V₂) :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) -
      (Gate.controlled (ryGate θ) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)‖ ≤ ε := by
  rw [← controlledRyCircuit_matrix θ]
  have hle := Circuit.norm_matrix_sub_matrix_le
    (approxControlledRyCircuit V₁ V₂) (controlledRyCircuit θ) rfl
  refine hle.trans ?_
  simp only [approxControlledRyCircuit, controlledRyCircuit, List.zipWith_cons_cons,
    List.zipWith_nil_left, List.sum_cons, List.sum_nil, sub_self, norm_zero, add_zero, zero_add]
  linarith

/-- Figure 2 (Bottom) decomposition of a doubly-controlled gate `CCV` into two Toffoli gates and
one controlled-`V` gate using one clean ancilla on wire `0`, controls on wires `1, 2`, and target
on wire `3` (`main.tex:88, 112`). -/
noncomputable def doublyControlledCircuit (V : Gate 1) : Circuit 4 :=
  [ ⟨3, Gate.toffoli, wire3 1 2 0 (by decide) (by decide) (by decide)⟩,
    ⟨2, Gate.controlled V, wire2 0 3 (by decide)⟩,
    ⟨3, Gate.toffoli, wire3 1 2 0 (by decide) (by decide) (by decide)⟩ ]

/-- Exact unitary action of Figure 2 (Bottom): when clean ancilla wire `0` starts in `|0⟩`,
`doublyControlledCircuit V` returns wire `0` to `|0⟩` and applies `doublyControlled V` to wires
`1, 2, 3`. -/
theorem doublyControlledCircuit_eval_clean (V : Gate 1) (x : Fin 3 → Bool) (y : Fin 4 → Bool) :
    ((doublyControlledCircuit V).eval (ket (Fin.cons false x))).ofLp y =
      if y 0 = false then
        (doublyControlled V : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) (Fin.tail y) x
      else 0 := by
  simp only [doublyControlledCircuit, Circuit.eval_cons, Circuit.eval_nil]
  have htof : ∀ (ψ : Qubits 4) (z : Fin 4 → Bool),
      ((⟨3, Gate.toffoli, wire3 1 2 0 (by decide) (by decide) (by decide)⟩ : PlacedGate 4).eval
        ψ).ofLp z = ψ.ofLp (Function.update z 0 (z 0 ^^ (z 1 && z 2))) := by
    intro ψ z
    have hinv : Function.Involutive
        (fun w : Fin 4 → Bool ↦ Function.update w 0 (w 0 ^^ (w 1 && w 2))) :=
      fun w ↦ by funext i; fin_cases i <;> simp [Function.update]
    refine PlacedGate.eval_apply_of_involutive _ hinv ?_ ψ z
    intro w
    dsimp only [Gate.toffoli, Gate.ofInvolutive]
    rw [PlacedGate.eval_ofPerm_ket]
    congr 1
    ext i
    fin_cases i
    · change (splitEquiv (wire3 1 2 0 (by decide) (by decide) (by decide))).symm _
        (wire3 1 2 0 (by decide) (by decide) (by decide) 2) = _
      rw [splitEquiv_symm_apply_wire]
      dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk]
      simp [Function.update]
    · change (splitEquiv (wire3 1 2 0 (by decide) (by decide) (by decide))).symm _
        (wire3 1 2 0 (by decide) (by decide) (by decide) 0) = _
      rw [splitEquiv_symm_apply_wire]
      dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk]
      simp [Function.update]
    · change (splitEquiv (wire3 1 2 0 (by decide) (by decide) (by decide))).symm _
        (wire3 1 2 0 (by decide) (by decide) (by decide) 1) = _
      rw [splitEquiv_symm_apply_wire]
      dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk]
      simp [Function.update]
    · rw [splitEquiv_symm_apply_of_not]
      · simp [splitEquiv, Function.update]
      · rintro ⟨j, hj⟩; fin_cases j <;> simp at hj
  have htof_ket : ((⟨3, Gate.toffoli, wire3 1 2 0 (by decide) (by decide) (by decide)⟩ :
      PlacedGate 4).eval (ket (Fin.cons false x))) =
      ket (Fin.cons (x 0 && x 1) x) := by
    ext z
    rw [htof, ket_apply, ket_apply]
    have hiff : (Function.update z 0 (z 0 ^^ (z 1 && z 2)) = Fin.cons false x) ↔
        (z = Fin.cons (x 0 && x 1) x) := by
      constructor
      · intro h
        have h0 : (z 0 ^^ (z 1 && z 2)) = false := by
          simpa [Function.update] using congrFun h 0
        have h1 : z 1 = x 0 := by simpa [Function.update] using congrFun h 1
        have h2 : z 2 = x 1 := by
          have := congrFun h 2
          simp only [Function.update, (by decide : (2 : Fin 4) ≠ 0), ↓reduceDIte] at this
          exact this
        have h3 : z 3 = x 2 := by
          have := congrFun h 3
          simp only [Function.update, (by decide : (3 : Fin 4) ≠ 0), ↓reduceDIte] at this
          exact this
        ext i
        fin_cases i
        · change z 0 = (x 0 && x 1)
          rw [h1, h2] at h0
          cases hz : z 0 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp_all
        · exact h1
        · exact h2
        · exact h3
      · intro h
        subst h
        ext i
        fin_cases i
        · change ((x 0 && x 1) ^^ (x 0 && x 1)) = false
          cases x 0 <;> cases x 1 <;> rfl
        · change x 0 = x 0; rfl
        · change x 1 = x 1; rfl
        · change x 2 = x 2; rfl
    exact if_congr hiff rfl rfl
  rw [htof, htof_ket, PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, Gate.controlled_apply,
    doublyControlled_apply]
  set z : Fin 4 → Bool := Function.update y 0 (y 0 ^^ (y 1 && y 2))
  have hz0 : z 0 = (y 0 ^^ (y 1 && y 2)) := by simp [z]
  have hz1 : z 1 = y 1 := by simp [z]
  have hz2 : z 2 = y 2 := by simp [z]
  have hz3 : z 3 = y 3 := by simp [z]
  have hc0 : (Fin.cons (x 0 && x 1) x : Fin 4 → Bool) 0 = (x 0 && x 1) := rfl
  have hc1 : (Fin.cons (x 0 && x 1) x : Fin 4 → Bool) 1 = x 0 := rfl
  have hc2 : (Fin.cons (x 0 && x 1) x : Fin 4 → Bool) 2 = x 1 := rfl
  have hc3 : (Fin.cons (x 0 && x 1) x : Fin 4 → Bool) 3 = x 2 := rfl
  have ht0 : Fin.tail y 0 = y 1 := rfl
  have ht1 : Fin.tail y 1 = y 2 := rfl
  have ht2 : Fin.tail y 2 = y 3 := rfl
  have hoff : (∀ j : Fin 4, (¬∃ i : Fin 2, wire2 0 3 (by decide) i = j) →
      z j = (Fin.cons (x 0 && x 1) x : Fin 4 → Bool) j) ↔ (y 1 = x 0 ∧ y 2 = x 1) := by
    constructor
    · intro h
      have h1 := h 1 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      have h2 := h 2 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      rw [hz1, hc1] at h1
      rw [hz2, hc2] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩ j hj
      fin_cases j
      · exfalso; exact hj ⟨0, rfl⟩
      · change z 1 = (Fin.cons (x 0 && x 1) x : Fin 4 → Bool) 1
        rw [hz1, hc1]; exact h1
      · change z 2 = (Fin.cons (x 0 && x 1) x : Fin 4 → Bool) 2
        rw [hz2, hc2]; exact h2
      · exfalso; exact hj ⟨1, rfl⟩
  rw [if_congr hoff rfl rfl]
  simp only [Function.comp_apply, wire2_zero, wire2_one, hz0, hz3, hc0, hc3, ht0, ht1, ht2]
  by_cases h12 : y 1 = x 0 ∧ y 2 = x 1
  · rcases h12 with ⟨h1, h2⟩
    simp only [h1, h2, and_self, ↓reduceIte]
    cases hy0 : y 0 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp
  · simp only [h12, ↓reduceIte]
    split_ifs <;> rfl

/-! ### T-gate Synthesis Cost Identities (Section 2.2 `main.tex:88` and Section 5 `main.tex:293`) -/

/-- Bocharov–Roetteler–Svore single-qubit rotation T-count formula (`main.tex:88`):
`T₁(ε) = 1.15 log₂(1/ε) + 9.2`. -/
noncomputable def singleRotTCost (ε : ℝ) : ℝ :=
  (115 / 100 : ℝ) * Real.logb 2 (1 / ε) + (92 / 10 : ℝ)

/-- Controlled-rotation T-count from two single-qubit rotations at error `ε / 2` (`main.tex:88`):
`2 (1.15 log₂(2/ε) + 9.2) = 2.3 log₂(1/ε) + 20.7`. -/
theorem controlledRotTCost_eq {ε : ℝ} (hε : 0 < ε) :
    2 * singleRotTCost (ε / 2) = (23 / 10 : ℝ) * Real.logb 2 (1 / ε) + (207 / 10 : ℝ) := by
  unfold singleRotTCost
  have hdiv : 1 / (ε / 2) = 2 * (1 / ε) := by field_simp [hε.ne']
  rw [hdiv, Real.logb_mul (by norm_num) (one_div_ne_zero hε.ne'),
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

/-- Doubly-controlled rotation T-count adding 4 T-gates for the Toffoli pair (`main.tex:88`):
`2 T₁(ε / 2) + 4 = 2.3 log₂(1/ε) + 24.7`. -/
theorem doublyControlledRotTCost_eq {ε : ℝ} (hε : 0 < ε) :
    2 * singleRotTCost (ε / 2) + 4 = (23 / 10 : ℝ) * Real.logb 2 (1 / ε) + (247 / 10 : ℝ) := by
  rw [controlledRotTCost_eq hε]
  ring

/-- Doubly-controlled rotation T-count evaluated at accuracy `2 δ` (`main.tex:293`):
`2.3 log₂(1 / (2 δ)) + 24.7 = 2.3 log₂(1 / δ) + 22.4`. -/
theorem doublyControlledRotTCost_two_delta {δ : ℝ} (hδ : 0 < δ) :
    (23 / 10 : ℝ) * Real.logb 2 (1 / (2 * δ)) + (247 / 10 : ℝ) =
      (23 / 10 : ℝ) * Real.logb 2 (1 / δ) + (224 / 10 : ℝ) := by
  have hdiv : 1 / (2 * δ) = (1 / δ) / 2 := by field_simp [hδ.ne']
  rw [hdiv, Real.logb_div (one_div_ne_zero hδ.ne') (by norm_num),
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

/-! ### Measurement Success Probability and Repeat-Until-Success (Section 2.1, `main.tex:75-77`) -/

/-- Under `IsStatePreparation C γ ψ`, measuring the clean ancilla register yields `|0⟩^{⊗a_c}`
with probability `1`. -/
theorem IsStatePreparation.clean_prob_one {a_c a_p n : ℕ} {C : Circuit (a_p + n + a_c)}
    {γ : ℂ} {ψ : Qubits n} (h : IsStatePreparation C γ ψ) :
    measureProb (C.run (fun _ ↦ false)) (univ.filter fun y ↦ cleanBits y = fun _ ↦ false) = 1 := by
  rcases h.destruct with ⟨_, _, g, _, _, hamp⟩
  have hcompl : measureProb (C.run (fun _ ↦ false))
      (univ.filter fun y ↦ cleanBits y = fun _ ↦ false)ᶜ = 0 := by
    rw [measureProb]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    simp only [mem_compl, mem_filter, mem_univ, true_and] at hy
    have h0 : (C.run (fun _ ↦ false)).ofLp y = 0 := by
      rw [hamp y]
      simp only [eq_false hy, ↓reduceIte]
    simp [h0]
  have htot := measureProb_compl (C.run (fun _ ↦ false))
    (univ.filter fun y ↦ cleanBits y = fun _ ↦ false)
  rw [Circuit.norm_run, one_pow, hcompl] at htot
  linarith

/-- Under `IsStatePreparation C γ ψ`, the probability of measuring the persistent ancilla register
in `|0⟩^{⊗a_p}` is `|γ|²` (Section 2.1, `main.tex:77`). -/
theorem IsStatePreparation.success_prob {a_c a_p n : ℕ} {C : Circuit (a_p + n + a_c)}
    {γ : ℂ} {ψ : Qubits n} (h : IsStatePreparation C γ ψ) :
    measureProb (C.run (fun _ ↦ false)) (univ.filter fun y ↦ persBits y = fun _ ↦ false) =
      ‖γ‖ ^ 2 := by
  rcases h.destruct with ⟨hψ, _, g, hg_orth, _, hamp⟩
  rw [measureProb]
  have hsum : (∑ y ∈ univ.filter (fun y ↦ persBits y = fun _ ↦ false),
      ‖(C.run (fun _ ↦ false)).ofLp y‖ ^ 2) =
      ∑ d : Fin n → Bool, ‖γ * ψ.ofLp d‖ ^ 2 := by
    rw [Finset.sum_filter]
    rw [Fintype.sum_equiv (registerEquiv a_c a_p n)
      (fun y ↦ if persBits y = fun _ ↦ false then ‖(C.run (fun _ ↦ false)).ofLp y‖ ^ 2 else 0)
      (fun t ↦ if t.2.1 = fun _ ↦ false then
        ‖(C.run (fun _ ↦ false)).ofLp (joinRegister t.1 t.2.1 t.2.2)‖ ^ 2 else 0)
      (fun y ↦ by
        simp only [registerEquiv_apply]
        have hy := (registerEquiv a_c a_p n).symm_apply_apply y
        simp only [registerEquiv_apply, registerEquiv_symm_apply] at hy
        rw [hy])]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (fun _ : Fin a_c ↦ false)]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single (fun _ : Fin a_p ↦ false)]
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp only [↓reduceIte]
        rw [hamp]
        simp only [cleanBits_joinRegister, persBits_joinRegister, dataBits_joinRegister,
          persDataBits_joinRegister, ↓reduceIte]
        have hg0 : g.ofLp (joinPersData (fun _ ↦ false) d) = 0 :=
          hg_orth _ (fun i ↦ by rw [joinPersData_castAdd])
        rw [hg0, mul_zero, add_zero]
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (mem_univ _) h
    · intro c _ hc
      refine Finset.sum_eq_zero fun pd _ ↦ ?_
      split_ifs
      · rw [hamp]; simp [hc]
      · rfl
    · intro h; exact absurd (mem_univ _) h
  rw [hsum]
  have hψ_sq : ∑ d : Fin n → Bool, ‖ψ.ofLp d‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  calc ∑ d : Fin n → Bool, ‖γ * ψ.ofLp d‖ ^ 2
      = ∑ d : Fin n → Bool, ‖γ‖ ^ 2 * ‖ψ.ofLp d‖ ^ 2 :=
        Finset.sum_congr rfl fun d _ ↦ by rw [norm_mul, mul_pow]
    _ = ‖γ‖ ^ 2 * ∑ d : Fin n → Bool, ‖ψ.ofLp d‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = ‖γ‖ ^ 2 := by rw [hψ_sq, mul_one]

/-- Under `IsStatePreparation C γ ψ`, the unnormalized post-selected data state conditioned on
measuring `|0⟩` on all clean and persistent ancillas equals `γ • ψ`. -/
theorem IsStatePreparation.postselect_data {a_c a_p n : ℕ} {C : Circuit (a_p + n + a_c)}
    {γ : ℂ} {ψ : Qubits n} (h : IsStatePreparation C γ ψ) (d : Fin n → Bool) :
    (C.run (fun _ ↦ false)).ofLp (joinRegister (fun _ ↦ false) (fun _ ↦ false) d) =
      γ * ψ.ofLp d := by
  rcases h.destruct with ⟨_, _, g, hg_orth, _, hamp⟩
  rw [hamp]
  simp only [cleanBits_joinRegister, persBits_joinRegister, dataBits_joinRegister,
    persDataBits_joinRegister, ↓reduceIte]
  have hg0 : g.ofLp (joinPersData (fun _ ↦ false) d) = 0 :=
    hg_orth _ (fun i ↦ by rw [joinPersData_castAdd])
  rw [hg0, mul_zero, add_zero]

/-- Expected number of Repeat-Until-Success (RUS) trials for geometric success probability
`p ∈ (0, 1]` equals `1 / p` (Section 2.1, `main.tex:77`). -/
theorem rus_expected_trials {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (1 - p) ^ k * p) (1 / p) := by
  have hr_norm : ‖(1 - p : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hgeom := hasSum_geometric_of_norm_lt_one hr_norm
  have hmul := hasSum_coe_mul_geometric_of_norm_lt_one hr_norm
  have hsum := hmul.add hgeom
  have hscaled := hsum.mul_right p
  have hfun : (fun k : ℕ ↦ ((k : ℝ) * (1 - p) ^ k + (1 - p) ^ k) * p) =
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (1 - p) ^ k * p) := by
    ext k
    push_cast
    ring
  rw [hfun] at hscaled
  have hval : ((1 - p) / (1 - (1 - p)) ^ 2 + (1 - (1 - p))⁻¹) * p = 1 / p := by
    field_simp [hp0.ne']
    ring
  rwa [hval] at hscaled

/-- Expected T-depth of Repeat-Until-Success (RUS) for a circuit of T-depth `T` and success
probability `p = |γ|² ∈ (0, 1]` equals `T / p` (Section 2.1, `main.tex:77`). -/
theorem rus_expected_tDepth {T p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * T * (1 - p) ^ k * p) (T / p) := by
  have h := (rus_expected_trials hp0 hp1).mul_left T
  have hfun : (fun k : ℕ ↦ T * (((k + 1 : ℕ) : ℝ) * (1 - p) ^ k * p)) =
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * T * (1 - p) ^ k * p) := by
    ext k; ring
  have hval : T * (1 / p) = T / p := by ring
  rwa [hfun, hval] at h

attribute [nolint defsWithUnderscore] wire1 wire2 wire3 cnotConjCircuit su2AxisMatrix su2AxisGate
  rxGate symRzGate controlledRyCircuit approxControlledRyCircuit doublyControlledCircuit
  singleRotTCost

end Papers.arxiv_2508_03987
