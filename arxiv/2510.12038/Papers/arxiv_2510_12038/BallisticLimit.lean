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

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import Papers.arxiv_2510_12038.BallisticAsymptotics

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Density

/-!
# Ballistic Weak Limits for Homogeneous Rotation Quantum Walks

This file completes Section 3.3.2 (Theorem 3.7) of `arXiv:2510.12038v2` unconditionally under
standard Lean axioms. Starting from the `B`-branch integral asymptotics of Lemma 3.6, it
establishes the reflected `-⌈a n⌉` limits, equations `(3.25)–(3.30)`, CDF and weak convergence of
`Ξ_n / n` to the Konno measure `konnoMeasure θ R L`, and verified errata counterexamples.

## Main declarations

* `Papers.«arxiv-2510.12038».blochInitState`,
  `Papers.«arxiv-2510.12038».xiLaw_blochInitState_real_Ioc_eq_intervalIntegral`: localized Bloch
  initial state `R e_{0, 1} + L e_{0, -1}` and equation `(3.15)` CDF decomposition.
* `Papers.«arxiv-2510.12038».tendsto_integral_sum_basisVec_pos`,
  `Papers.«arxiv-2510.12038».tendsto_integral_sum_basisVec_neg`,
  `Papers.«arxiv-2510.12038».tendsto_integral_sum_basisVec_cross`: equations `(3.28)–(3.30)`.
* `Papers.«arxiv-2510.12038».konnoMeasure`,
  `Papers.«arxiv-2510.12038».isProbabilityMeasure_konnoMeasure`,
  `Papers.«arxiv-2510.12038».tendsto_xiLaw_blochInitState_Ioc`,
  `Papers.«arxiv-2510.12038».tendstoInDistribution_ballistic_rotation`,
  `Papers.«arxiv-2510.12038».tendstoInDistribution_ballistic_rotation_hasLaw`: **Theorem 3.7**
  ballistic weak limit on `ℝ`.
* `Papers.«arxiv-2510.12038».xiLaw_blochInitState_floor_cross_ne`,
  `Papers.«arxiv-2510.12038».ceil_neg_one_half_ne_neg_ceil`,
  `Papers.«arxiv-2510.12038».integral_sum_basisVec_cross_omit_tan_ne`,
  `Papers.«arxiv-2510.12038».not_tendstoInDistribution_konnoMeasure_pi`: source discrepancies and
  degenerate-angle counterexamples.

## Source correspondence

Formalizes Section 3.3.2 of `arXiv:2510.12038v2`:
* Section 3.3.2 (`\label{eqns: decomposing_cdf}`, `\label{eqns: sum_simplifty_0}`,
  `\label{eqns: sum_simplifty_1}`, `\label{eqns: sum_simplifty_cross}`,
  `\label{eqns: quantum_sum_limit_0}`, `\label{eqns: quantum_sum_limit_1}`,
  `\label{eqns: quantum_sum_limit_cross}`, Theorem 3.7 `\label{thm: ballistic_limit_for_rotation}`,
  `Section3.tex` lines 255–341).
-/

public section

open scoped NNReal ENNReal ComplexConjugate BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.arxiv_2510_12038

/-! ### Localized Bloch initial state and `(3.15)` CDF decomposition -/

/-- Localized Bloch initial state `R e_{0, 1} + L e_{0, -1}` in `StateSpace`. -/
noncomputable def blochInitState (R L : ℂ) : StateSpace :=
  R • basisVec 0 1 + L • basisVec 0 (-1)

theorem blochInitState_def (R L : ℂ) :
    blochInitState R L = R • basisVec 0 1 + L • basisVec 0 (-1) := by rfl

@[simp]
theorem blochInitState_apply (R L : ℂ) (x : ℤ) (z : ℤˣ) :
    blochInitState R L (x, z) = if x = 0 then (if z = 1 then R else L) else 0 := by
  simp only [blochInitState, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, basisVec_apply, Prod.mk.injEq]
  by_cases hx : x = 0
  · subst hx
    rcases unitsInt_cases z with rfl | rfl
    · simp [(by decide : (1 : ℤˣ) ≠ -1)]
    · simp [(by decide : (-1 : ℤˣ) ≠ 1)]
  · simp [hx]

/-- Squared `ℓ²` norm of `blochInitState R L`. -/
theorem norm_sq_blochInitState (R L : ℂ) : ‖blochInitState R L‖ ^ 2 = ‖R‖ ^ 2 + ‖L‖ ^ 2 := by
  rw [norm_sq_eq_tsum_state]
  have hsupp : ∀ p : ℤ × ℤˣ, p ∉ ({(0, (1 : ℤˣ)), (0, (-1 : ℤˣ))} : Finset (ℤ × ℤˣ)) →
      ‖blochInitState R L p‖ ^ 2 = 0 := by
    rintro ⟨x, z⟩ hp
    have hx : x ≠ 0 := by
      rintro rfl; rcases unitsInt_cases z with rfl | rfl <;> simp at hp
    simp [blochInitState_apply, hx]
  rw [tsum_eq_sum hsupp, Finset.sum_pair (by decide)]
  simp [(by decide : (-1 : ℤˣ) ≠ 1)]

/-- When `‖R‖² + ‖L‖² = 1`, `blochInitState R L` has unit `ℓ²` norm. -/
theorem norm_blochInitState {R L : ℂ} (hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1) :
    ‖blochInitState R L‖ = 1 := by
  have hsq : ‖blochInitState R L‖ ^ 2 = 1 := by rw [norm_sq_blochInitState, hRL]
  have hnn : 0 ≤ ‖blochInitState R L‖ := norm_nonneg _
  nlinarith

private lemma rotQuantumWalk_linear_bloch (θ : ℝ) (R L : ℂ) (ψ₁ ψ₂ : StateSpace) (n : ℕ) :
    rotQuantumWalk θ (R • ψ₁ + L • ψ₂) n =
      R • rotQuantumWalk θ ψ₁ n + L • rotQuantumWalk θ ψ₂ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rotQuantumWalk_succ, ih, map_add, map_smul, map_smul, ← rotQuantumWalk_succ,
      ← rotQuantumWalk_succ]

/-- Linear superposition formula for `rotQuantumWalk θ (blochInitState R L)`. -/
theorem rotQuantumWalk_blochInitState (θ : ℝ) (R L : ℂ) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    rotQuantumWalk θ (blochInitState R L) n (x, z) =
      R * rotQuantumWalk θ (basisVec 0 1) n (x, z) +
        L * rotQuantumWalk θ (basisVec 0 (-1)) n (x, z) := by
  rw [blochInitState_def, rotQuantumWalk_linear_bloch, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma norm_sq_complex_add (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (u * conj v).re := by
  have hre : ((u + v) * conj (u + v)).re =
      (u * conj u).re + (v * conj v).re + 2 * (u * conj v).re := by
    have hconj : conj (u * conj v) = conj u * v := by simp
    have him : (u * conj v + v * conj u).re = 2 * (u * conj v).re := by
      rw [Complex.add_re, show v * conj u = conj (u * conj v) by simp [mul_comm],
        Complex.conj_re]
      ring
    calc
      ((u + v) * conj (u + v)).re
        = (u * conj u + v * conj v + (u * conj v + v * conj u)).re := by
            rw [map_add]; congr 1; ring
      _ = (u * conj u).re + (v * conj v).re + (u * conj v + v * conj u).re := by simp
      _ = (u * conj u).re + (v * conj v).re + 2 * (u * conj v).re := by rw [him]
  have hsq : ∀ w : ℂ, (w * conj w).re = ‖w‖ ^ 2 := fun w ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simpa only [hsq] using hre

/-- **Equation `(3.15)`** (`\label{eqns: decomposing_cdf}`): exact decomposition of the rescaled
interval probability for `blochInitState R L` in terms of `rotQuantumWalk θ (basisVec 0 (±1))`. -/
theorem xiLaw_blochInitState_real_Ioc_eq_intervalIntegral (θ : ℝ) {R L : ℂ}
    (hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1) {n : ℕ} (hn : 1 ≤ n) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    (xiLaw θ (blochInitState R L) (norm_blochInitState hRL) n).real
        {x : ℤ | (n : ℝ) * y₁ < (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) * y₂} =
      (n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
        ∑ z : ℤˣ,
          (‖R‖ ^ 2 * ‖rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z)‖ ^ 2 +
            ‖L‖ ^ 2 * ‖rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)‖ ^ 2 +
            2 * (R * conj L * (rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z) *
              conj (rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)))).re) := by
  rw [xiLaw_real_Ioc_eq_intervalIntegral θ (blochInitState R L) (norm_blochInitState hRL) hn hy]
  congr 1
  refine intervalIntegral.integral_congr fun a _ ↦ ?_
  have hpt : ∀ z : ℤˣ,
      ‖rotQuantumWalk θ (blochInitState R L) n (⌈a * (n : ℝ)⌉, z)‖ ^ 2 =
        ‖R‖ ^ 2 * ‖rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z)‖ ^ 2 +
          ‖L‖ ^ 2 * ‖rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)‖ ^ 2 +
          2 * (R * conj L * (rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z) *
            conj (rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)))).re := fun z ↦ by
    rw [rotQuantumWalk_blochInitState, norm_sq_complex_add, norm_mul, norm_mul, mul_pow, mul_pow,
      map_mul]
    congr 2; ring_nf
  rw [sum_unitsInt, hpt 1, hpt (-1)]

private lemma rotQuantumWalk_basisVec_one_step (θ : ℝ) (ξ : ℤˣ) (x : ℤ) (z : ℤˣ) :
    rotQuantumWalk θ (basisVec 0 ξ) 1 (x, z) =
      if x = (z : ℤ) then (if z = ξ then (Real.cos θ : ℂ) else Complex.I * Real.sin θ) else 0 := by
  rw [rotQuantumWalk_succ, rotQuantumWalk_zero, rotWalkOp_apply, basisVec_apply, basisVec_apply]
  rcases unitsInt_cases z with rfl | rfl <;> rcases unitsInt_cases ξ with rfl | rfl <;>
    by_cases hx : x = 1 <;> by_cases hxm : x = -1 <;> simp_all <;> omega

/-- Erratum counterexample for `Section3.tex` line 266 (`(3.15)`): using `\lfloor a n \rfloor`
instead of `\lceil a n \rceil` in the cross term of `(3.15)` gives `1/2 ≠ 0` at `n = 1`,
`θ = π / 4`, `R = 1 / √2`, `L = i / √2`, `(y₁, y₂) = (0, 1)`. -/
theorem xiLaw_blochInitState_floor_cross_ne :
    let θ : ℝ := Real.pi / 4
    let R : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let L : ℂ := Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)
    have hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1 := by
      dsimp only [R, L]
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div,
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    (xiLaw θ (blochInitState R L) (norm_blochInitState hRL) 1).real
        {x : ℤ | ((1 : ℕ) : ℝ) * 0 < (x : ℝ) ∧ (x : ℝ) ≤ ((1 : ℕ) : ℝ) * 1} ≠
      ((1 : ℕ) : ℝ) * ∫ a in ((⌊((1 : ℕ) : ℝ) * 0⌋ : ℝ) / (1 : ℝ))..
          ((⌊((1 : ℕ) : ℝ) * 1⌋ : ℝ) / (1 : ℝ)),
        ∑ z : ℤˣ,
          (‖R‖ ^ 2 * ‖rotQuantumWalk θ (basisVec 0 1) 1 (⌈a * (1 : ℝ)⌉, z)‖ ^ 2 +
            ‖L‖ ^ 2 * ‖rotQuantumWalk θ (basisVec 0 (-1)) 1 (⌈a * (1 : ℝ)⌉, z)‖ ^ 2 +
            2 * (R * conj L * (rotQuantumWalk θ (basisVec 0 1) 1 (⌊a * (1 : ℝ)⌋, z) *
              conj (rotQuantumWalk θ (basisVec 0 (-1)) 1 (⌊a * (1 : ℝ)⌋, z)))).re) := by
  intro θ R L hRL
  have hL_norm : ‖L‖ ^ 2 = 1 / 2 := by
    dsimp only [L]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div,
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hR_norm : ‖R‖ ^ 2 = 1 / 2 := by
    dsimp only [R]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hlhs_zero :
      (xiLaw θ (blochInitState R L) (norm_blochInitState hRL) 1).real
        {x : ℤ | ((1 : ℕ) : ℝ) * 0 < (x : ℝ) ∧ (x : ℝ) ≤ ((1 : ℕ) : ℝ) * 1} = 0 := by
    rw [xiLaw_real_Ioc_eq_sum]
    have hIoc : Finset.Ioc ⌊((1 : ℕ) : ℝ) * 0⌋ ⌊((1 : ℕ) : ℝ) * 1⌋ = {1} := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton, Nat.cast_one, mul_zero,
        Int.floor_zero, mul_one, Int.floor_one]; omega
    rw [hIoc, Finset.sum_singleton, rotQuantumWalk_blochInitState, rotQuantumWalk_blochInitState,
      rotQuantumWalk_basisVec_one_step, rotQuantumWalk_basisVec_one_step,
      rotQuantumWalk_basisVec_one_step, rotQuantumWalk_basisVec_one_step]
    have hpi : Real.cos θ = Real.sqrt 2 / 2 ∧ Real.sin θ = Real.sqrt 2 / 2 :=
      ⟨Real.cos_pi_div_four, Real.sin_pi_div_four⟩
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
    have h1 : R * (Real.cos θ : ℂ) + L * (Complex.I * (Real.sin θ : ℂ)) = 0 := by
      dsimp only [R, L]
      rw [hpi.1, hpi.2, Complex.ofReal_div, Complex.ofReal_div]
      push_cast
      field_simp [hne0]
      rw [Complex.I_sq]; ring
    simp only [Units.val_one, Units.val_neg, ↓reduceIte, show (1 : ℤ) ≠ -1 by decide,
      show (1 : ℤˣ) ≠ -1 by decide, mul_zero, add_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    change ‖R * (Real.cos θ : ℂ) + L * (Complex.I * (Real.sin θ : ℂ))‖ ^ 2 = 0
    rw [h1, norm_zero, zero_pow (by norm_num)]
  have hrhs_half :
      ((1 : ℕ) : ℝ) * ∫ a in ((⌊((1 : ℕ) : ℝ) * 0⌋ : ℝ) / (1 : ℝ))..
          ((⌊((1 : ℕ) : ℝ) * 1⌋ : ℝ) / (1 : ℝ)),
        ∑ z : ℤˣ,
          (‖R‖ ^ 2 * ‖rotQuantumWalk θ (basisVec 0 1) 1 (⌈a * (1 : ℝ)⌉, z)‖ ^ 2 +
            ‖L‖ ^ 2 * ‖rotQuantumWalk θ (basisVec 0 (-1)) 1 (⌈a * (1 : ℝ)⌉, z)‖ ^ 2 +
            2 * (R * conj L * (rotQuantumWalk θ (basisVec 0 1) 1 (⌊a * (1 : ℝ)⌋, z) *
              conj (rotQuantumWalk θ (basisVec 0 (-1)) 1 (⌊a * (1 : ℝ)⌋, z)))).re) = 1 / 2 := by
    simp only [Nat.cast_one, mul_zero, Int.floor_zero, Int.cast_zero, mul_one,
      Int.floor_one, Int.cast_one, div_one, one_mul]
    have hae : ∀ᵐ a ∂(volume : Measure ℝ), a ∈ Set.Ioc (0 : ℝ) 1 →
        (∑ z : ℤˣ,
          (‖R‖ ^ 2 * ‖rotQuantumWalk θ (basisVec 0 1) 1 (⌈a⌉, z)‖ ^ 2 +
            ‖L‖ ^ 2 * ‖rotQuantumWalk θ (basisVec 0 (-1)) 1 (⌈a⌉, z)‖ ^ 2 +
            2 * (R * conj L * (rotQuantumWalk θ (basisVec 0 1) 1 (⌊a⌋, z) *
              conj (rotQuantumWalk θ (basisVec 0 (-1)) 1 (⌊a⌋, z)))).re)) = 1 / 2 := by
      have hne1 : ∀ᵐ a ∂(volume : Measure ℝ), a ≠ 1 := by rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hne1] with a ha1 haIoc
      have hceil : ⌈a⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by simp [haIoc.1], by simp [haIoc.2]⟩
      have hfloor : ⌊a⌋ = 0 := Int.floor_eq_iff.mpr
        ⟨by simp [haIoc.1.le], by simp [lt_of_le_of_ne haIoc.2 ha1]⟩
      rw [hceil, hfloor, sum_unitsInt]
      simp only [rotQuantumWalk_basisVec_one_step, Units.val_one, Units.val_neg, ↓reduceIte,
        show (1 : ℤ) ≠ -1 by decide, show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ -1 by decide,
        show (1 : ℤˣ) ≠ -1 by decide, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, zero_mul, add_zero, Complex.zero_re]
      rw [hR_norm, hL_norm]
      have hc2 : ‖(Real.cos θ : ℂ)‖ ^ 2 = 1 / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simp only [θ, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hs2 : ‖Complex.I * (Real.sin θ : ℂ)‖ ^ 2 = 1 / 2 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simp only [θ, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [hc2, hs2]; norm_num
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_ae measurableSet_Ioc hae, setIntegral_const]
    norm_num
  rw [hlhs_zero, hrhs_half]; norm_num

/-! ### Exact `B`-branch identities `(3.25)–(3.27)` and `(3.28)–(3.30)` -/

/-- **Equation `(3.25)`** (`\label{eqns: sum_simplifty_0}`): exact expansion of
`∑_{z = ±1} |ψ_n^+(x, z)|²` via `spectralIntegralB`. -/
theorem sum_norm_sq_rotQuantumWalk_basisVec_pos (θ : ℝ) (n : ℕ) (x : ℤ) :
    ∑ z : ℤˣ, ‖rotQuantumWalk θ (basisVec 0 1) n (x, z)‖ ^ 2 =
      4 * (Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 x j‖ ^ 2 +
        Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 1 (-x) j‖ ^ 2) := by
  have hexp_norm : ‖Complex.exp ((n : ℂ) * (θ : ℂ))‖ ^ 2 = Real.exp (2 * (n : ℝ) * θ) := by
    rw [show (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hnorm2 : ‖(2 : ℂ)‖ ^ 2 = (4 : ℝ) := by norm_num
  rw [sum_unitsInt, rotQuantumWalk_basisVec_eq_spectralIntegralB θ 1 n x 1,
    rotQuantumWalk_basisVec_eq_spectralIntegralB θ 1 n x (-1)]
  simp only [↓reduceIte, show (-1 : ℤˣ) ≠ 1 by decide, Units.val_one, Units.val_neg, mul_one,
    mul_neg, norm_mul, mul_pow, Complex.norm_I, hnorm2, hexp_norm]
  ring

/-- **Equation `(3.26)`** (`\label{eqns: sum_simplifty_1}`): exact expansion of
`∑_{z = ±1} |ψ_n^-(x, z)|²` via `spectralIntegralB`. -/
theorem sum_norm_sq_rotQuantumWalk_basisVec_neg (θ : ℝ) (n : ℕ) (x : ℤ) :
    ∑ z : ℤˣ, ‖rotQuantumWalk θ (basisVec 0 (-1)) n (x, z)‖ ^ 2 =
      4 * (Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 (-x) j‖ ^ 2 +
        Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 1 x j‖ ^ 2) := by
  have hexp_norm : ‖Complex.exp ((n : ℂ) * (θ : ℂ))‖ ^ 2 = Real.exp (2 * (n : ℝ) * θ) := by
    rw [show (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hnorm2 : ‖(2 : ℂ)‖ ^ 2 = (4 : ℝ) := by norm_num
  rw [sum_unitsInt, rotQuantumWalk_basisVec_eq_spectralIntegralB θ (-1) n x 1,
    rotQuantumWalk_basisVec_eq_spectralIntegralB θ (-1) n x (-1)]
  simp only [↓reduceIte, show (1 : ℤˣ) ≠ -1 by decide, Units.val_one, Units.val_neg, mul_one,
    mul_neg, norm_mul, mul_pow, Complex.norm_I, hnorm2, hexp_norm]
  ring

/-- **Equation `(3.27)`** (`\label{eqns: sum_simplifty_cross}`): exact expansion of
`∑_{z = ±1} ψ_n^+(x, z) conj(ψ_n^-(x, z))` via `spectralIntegralB`. -/
theorem sum_rotQuantumWalk_basisVec_cross (θ : ℝ) (n : ℕ) (x : ℤ) :
    ∑ z : ℤˣ, rotQuantumWalk θ (basisVec 0 1) n (x, z) *
        conj (rotQuantumWalk θ (basisVec 0 (-1)) n (x, z)) =
      4 * Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
        (-Complex.I * ((∑ j : Fin 2, spectralIntegralB θ n 0 x j) *
            conj (∑ j : Fin 2, spectralIntegralB θ n 1 x j)) +
          Complex.I * ((∑ j : Fin 2, spectralIntegralB θ n 1 (-x) j) *
            conj (∑ j : Fin 2, spectralIntegralB θ n 0 (-x) j))) := by
  have hcexp : conj (Complex.exp ((n : ℂ) * (θ : ℂ))) = Complex.exp ((n : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_conj]; simp
  have hexp2 : Complex.exp ((n : ℂ) * (θ : ℂ)) * Complex.exp ((n : ℂ) * (θ : ℂ)) =
      Complex.exp (2 * (n : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [sum_unitsInt, rotQuantumWalk_basisVec_eq_spectralIntegralB θ 1 n x 1,
    rotQuantumWalk_basisVec_eq_spectralIntegralB θ (-1) n x 1,
    rotQuantumWalk_basisVec_eq_spectralIntegralB θ 1 n x (-1),
    rotQuantumWalk_basisVec_eq_spectralIntegralB θ (-1) n x (-1)]
  simp only [↓reduceIte, show (1 : ℤˣ) ≠ -1 by decide, show (-1 : ℤˣ) ≠ 1 by decide,
    Units.val_one, Units.val_neg, mul_one, mul_neg, map_mul, map_ofNat, Complex.conj_I, hcexp]
  linear_combination (4 * (-Complex.I * ((∑ j : Fin 2, spectralIntegralB θ n 0 x j) *
    conj (∑ j : Fin 2, spectralIntegralB θ n 1 x j)) +
    Complex.I * ((∑ j : Fin 2, spectralIntegralB θ n 1 (-x) j) *
      conj (∑ j : Fin 2, spectralIntegralB θ n 0 (-x) j)))) * hexp2

/-- Concrete counterexample distinguishing `\lceil -a n \rceil` (`Section3.tex:307,310`) from
`-\lceil a n \rceil` (`Section3.tex:314`) at `a = 1 / 2`, `n = 1`. -/
theorem ceil_neg_one_half_ne_neg_ceil :
    ⌈(-(1 / 2 : ℝ)) * ((1 : ℕ) : ℝ)⌉ ≠ -⌈(1 / 2 : ℝ) * ((1 : ℕ) : ℝ)⌉ := by
  norm_num

private lemma konnoDensity_neg (θ y : ℝ) : konnoDensity θ (-y) = konnoDensity θ y := by
  simp only [konnoDensity_def, abs_neg, neg_sq]

private lemma integral_konnoDensity_mul_neg {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ y : ℝ, f (-y) * konnoDensity θ y = ∫ y : ℝ, f y * konnoDensity θ y := by
  rw [integral_konnoDensity_mul_continuousOn hcos hsin
      (g := fun y ↦ f (-y)) (hf.comp continuous_neg).continuousOn,
    integral_konnoDensity_mul_continuousOn hcos hsin (g := f) hf.continuousOn]
  congr 1
  have hneg : ∀ k : ℝ, dispersionSlope θ (-k) = -dispersionSlope θ k := fun k ↦ by
    simp only [dispersionSlope_def, Real.sin_neg, Real.cos_neg]; ring
  have hcomp := intervalIntegral.integral_comp_neg (fun k ↦ f (dispersionSlope θ k))
    (a := -(Real.pi / 2)) (b := Real.pi / 2)
  simp only [neg_neg] at hcomp
  rw [← hcomp]
  exact intervalIntegral.integral_congr fun k _ ↦ by rw [hneg]

private lemma sum_Icc_neg_eq {E : Type*} [AddCommMonoid E] (n : ℕ) (f : ℤ → E) :
    ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), f (-x) = ∑ y ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), f y := by
  refine Finset.sum_bij (fun x _ ↦ -x) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    exact ⟨by omega, by omega⟩
  · intro x₁ _ x₂ _ h; omega
  · intro y hy
    rw [Finset.mem_Icc] at hy
    exact ⟨-y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
  · intro _ _; rfl

private lemma tendsto_integral_spectralIntegralB_zero_neg {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {y₁ y₂ : ℝ} (hy : y₁ < y₂) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
        Real.exp (2 * (n : ℝ) * θ) *
          ‖∑ j : Fin 2, spectralIntegralB θ n 0 (-⌈a * (n : ℝ)⌉) j‖ ^ 2)
      atTop (𝓝 ((1 / 8 : ℝ) * ∫ a in y₁..y₂, (1 - a) ^ 2 * konnoDensity θ a)) := by
  let w : ℕ → ℤ → ℝ := fun n x ↦
    Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 (-x) j‖ ^ 2
  let φ : ℝ → ℝ := fun a ↦ (1 / 8 : ℝ) * ((1 - a) ^ 2 * konnoDensity θ a)
  have hφ_int : Integrable φ volume := by
    have heq : φ = fun a ↦ ((1 / 8 : ℝ) * (1 - a) ^ 2) * konnoDensity θ a := funext fun a ↦ by ring
    rw [heq]
    exact integrable_konnoDensity_mul_continuousOn hcos hsin
      (by fun_prop : Continuous _).continuousOn
  have hcont_c : ∀ {g : ℝ → ℝ}, Continuous g →
      Tendsto (fun n : ℕ ↦ ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g ((x : ℝ) / (n : ℝ)) * w n x)
        atTop (𝓝 (∫ y : ℝ, g y * φ y)) := fun {g} hg ↦ by
    have hlhs : ∀ n : ℕ,
        ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g ((x : ℝ) / (n : ℝ)) * w n x =
        ∑ y ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g (-((y : ℝ) / (n : ℝ))) *
          (Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 y j‖ ^ 2) :=
      fun n ↦ by
        have h := sum_Icc_neg_eq n (fun x ↦ g (-((x : ℝ) / (n : ℝ))) *
          (Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 x j‖ ^ 2))
        rw [← h]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [w, neg_div]
    have hrhs : (1 / 8 : ℝ) * ∫ y : ℝ, g (-y) * ((1 + y) ^ 2 * konnoDensity θ y) =
        ∫ y : ℝ, g y * φ y := by
      have hcomp := integral_konnoDensity_mul_neg hcos hsin
        (f := fun u : ℝ ↦ g u * (1 - u) ^ 2) (hg.mul (by fun_prop))
      have heq1 : (fun y : ℝ ↦ g (-y) * ((1 + y) ^ 2 * konnoDensity θ y)) =
          fun y : ℝ ↦ (g (-y) * (1 - (-y)) ^ 2) * konnoDensity θ y := funext fun y ↦ by ring
      have heq2 : (fun y : ℝ ↦ (1 / 8 : ℝ) * (g y * (1 - y) ^ 2 * konnoDensity θ y)) =
          fun y : ℝ ↦ g y * φ y := funext fun y ↦ by dsimp only [φ]; ring
      rw [heq1, hcomp, ← integral_const_mul, heq2]
    have hbase := tendsto_sum_continuous_spectralIntegralB_zero hcos hsin (hg.comp continuous_neg)
    dsimp only [Function.comp_def] at hbase
    simpa only [hlhs, hrhs] using hbase
  have hsum_t := tendsto_sum_Ioc_of_continuous_dominated hφ_int hφ_int
    (w := fun n x ↦ (w n x : ℂ)) (dom := w)
    (fun n x hx ↦ by
      have h := congr_arg (fun z : ℂ ↦ ‖z‖ ^ 2) (exp_mul_sum_spectralIntegralB_zero θ n (-x))
      have hx' : (n : ℤ) < |-x| := by simpa only [abs_neg] using hx
      rw [rotQuantumWalk_basisVec_eq_zero_of_abs_gt θ 1 n (-x) 1 hx', mul_zero, norm_zero,
        zero_pow (by norm_num)] at h
      simp only [norm_mul, mul_pow, Complex.norm_exp, Complex.mul_re, Complex.natCast_re,
        Complex.ofReal_re, Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero,
        ← Real.exp_nat_mul] at h
      rw [show (2 : ℕ) * ((n : ℝ) * θ) = 2 * (n : ℝ) * θ by push_cast; ring] at h
      dsimp only [w]; rw [h, Complex.ofReal_zero])
    (fun n x ↦ by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)])
    (fun {g} hg ↦ by
      have hof := (Complex.continuous_ofReal.tendsto _).comp (hcont_c hg)
      dsimp only [Function.comp_def] at hof
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using hof)
    (fun {g} hg ↦ hcont_c hg) hy
  have hreal := (Complex.continuous_re.tendsto _).comp hsum_t
  simp only [Function.comp_def, Complex.re_sum, Complex.ofReal_re] at hreal
  have hpull : ∫ a in y₁..y₂, φ a =
      (1 / 8 : ℝ) * ∫ a in y₁..y₂, (1 - a) ^ 2 * konnoDensity θ a := by
    dsimp only [φ]; rw [intervalIntegral.integral_const_mul]
  rw [hpull] at hreal
  refine hreal.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hk : ⌊(n : ℝ) * y₁⌋ ≤ ⌊(n : ℝ) * y₂⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left hy.le (Nat.cast_nonneg n))
  have h := sum_Ioc_eq_mul_intervalIntegral_ceil (w n) hn hk
  rwa [smul_eq_mul] at h

private lemma tendsto_integral_spectralIntegralB_one_neg {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {y₁ y₂ : ℝ} (hy : y₁ < y₂) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
        Real.exp (2 * (n : ℝ) * θ) *
          ‖∑ j : Fin 2, spectralIntegralB θ n 1 (-⌈a * (n : ℝ)⌉) j‖ ^ 2)
      atTop (𝓝 ((1 / 8 : ℝ) * ∫ a in y₁..y₂, (1 - a ^ 2) * konnoDensity θ a)) := by
  let w : ℕ → ℤ → ℝ := fun n x ↦
    Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 1 (-x) j‖ ^ 2
  let φ : ℝ → ℝ := fun a ↦ (1 / 8 : ℝ) * ((1 - a ^ 2) * konnoDensity θ a)
  have hφ_int : Integrable φ volume := by
    have heq : φ = fun a ↦ ((1 / 8 : ℝ) * (1 - a ^ 2)) * konnoDensity θ a := funext fun a ↦ by ring
    rw [heq]
    exact integrable_konnoDensity_mul_continuousOn hcos hsin
      (by fun_prop : Continuous _).continuousOn
  have hcont_c : ∀ {g : ℝ → ℝ}, Continuous g →
      Tendsto (fun n : ℕ ↦ ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g ((x : ℝ) / (n : ℝ)) * w n x)
        atTop (𝓝 (∫ y : ℝ, g y * φ y)) := fun {g} hg ↦ by
    have hlhs : ∀ n : ℕ,
        ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g ((x : ℝ) / (n : ℝ)) * w n x =
        ∑ y ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g (-((y : ℝ) / (n : ℝ))) *
          (Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 1 y j‖ ^ 2) :=
      fun n ↦ by
        have h := sum_Icc_neg_eq n (fun x ↦ g (-((x : ℝ) / (n : ℝ))) *
          (Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 1 x j‖ ^ 2))
        rw [← h]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [w, neg_div]
    have hrhs : (1 / 8 : ℝ) * ∫ y : ℝ, g (-y) * ((1 - y ^ 2) * konnoDensity θ y) =
        ∫ y : ℝ, g y * φ y := by
      have hcomp := integral_konnoDensity_mul_neg hcos hsin
        (f := fun u : ℝ ↦ g u * (1 - u ^ 2)) (hg.mul (by fun_prop))
      have heq1 : (fun y : ℝ ↦ g (-y) * ((1 - y ^ 2) * konnoDensity θ y)) =
          fun y : ℝ ↦ (g (-y) * (1 - (-y) ^ 2)) * konnoDensity θ y := funext fun y ↦ by ring
      have heq2 : (fun y : ℝ ↦ (1 / 8 : ℝ) * (g y * (1 - y ^ 2) * konnoDensity θ y)) =
          fun y : ℝ ↦ g y * φ y := funext fun y ↦ by dsimp only [φ]; ring
      rw [heq1, hcomp, ← integral_const_mul, heq2]
    have hbase := tendsto_sum_continuous_spectralIntegralB_one hcos hsin (hg.comp continuous_neg)
    dsimp only [Function.comp_def] at hbase
    simpa only [hlhs, hrhs] using hbase
  have hsum_t := tendsto_sum_Ioc_of_continuous_dominated hφ_int hφ_int
    (w := fun n x ↦ (w n x : ℂ)) (dom := w)
    (fun n x hx ↦ by
      have h := congr_arg (fun z : ℂ ↦ ‖z‖ ^ 2) (exp_mul_sum_spectralIntegralB_one θ n (-x))
      have hx' : (n : ℤ) < |-x| := by simpa only [abs_neg] using hx
      rw [rotQuantumWalk_basisVec_eq_zero_of_abs_gt θ (-1) n (-x) 1 hx', mul_zero, norm_zero,
        zero_pow (by norm_num)] at h
      simp only [norm_mul, mul_pow, Complex.norm_exp, Complex.mul_re, Complex.natCast_re,
        Complex.ofReal_re, Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero,
        ← Real.exp_nat_mul] at h
      rw [show (2 : ℕ) * ((n : ℝ) * θ) = 2 * (n : ℝ) * θ by push_cast; ring] at h
      dsimp only [w]; rw [h, Complex.ofReal_zero])
    (fun n x ↦ by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)])
    (fun {g} hg ↦ by
      have hof := (Complex.continuous_ofReal.tendsto _).comp (hcont_c hg)
      dsimp only [Function.comp_def] at hof
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using hof)
    (fun {g} hg ↦ hcont_c hg) hy
  have hreal := (Complex.continuous_re.tendsto _).comp hsum_t
  simp only [Function.comp_def, Complex.re_sum, Complex.ofReal_re] at hreal
  have hpull : ∫ a in y₁..y₂, φ a =
      (1 / 8 : ℝ) * ∫ a in y₁..y₂, (1 - a ^ 2) * konnoDensity θ a := by
    dsimp only [φ]; rw [intervalIntegral.integral_const_mul]
  rw [hpull] at hreal
  refine hreal.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hk : ⌊(n : ℝ) * y₁⌋ ≤ ⌊(n : ℝ) * y₂⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left hy.le (Nat.cast_nonneg n))
  have h := sum_Ioc_eq_mul_intervalIntegral_ceil (w n) hn hk
  rwa [smul_eq_mul] at h

private lemma tendsto_integral_spectralIntegralB_cross_neg {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {y₁ y₂ : ℝ} (hy : y₁ < y₂) :
    Tendsto (fun n : ℕ ↦
      (n : ℂ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
        Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
          (∑ j : Fin 2, spectralIntegralB θ n 1 (-⌈a * (n : ℝ)⌉) j) *
          conj (∑ j : Fin 2, spectralIntegralB θ n 0 (-⌈a * (n : ℝ)⌉) j))
      atTop
      (𝓝 ((((1 / 8 : ℝ) *
        ∫ a in y₁..y₂, (-a) * (1 - a) * Real.tan θ * konnoDensity θ a : ℝ) : ℂ))) := by
  let w : ℕ → ℤ → ℂ := fun n x ↦
    Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
      (∑ j : Fin 2, spectralIntegralB θ n 1 (-x) j) *
      conj (∑ j : Fin 2, spectralIntegralB θ n 0 (-x) j)
  let dom : ℕ → ℤ → ℝ := fun n x ↦
    Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 (-x) j‖ ^ 2 +
      Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 1 (-x) j‖ ^ 2
  let φ : ℝ → ℝ := fun a ↦ (1 / 8 : ℝ) * ((-a) * (1 - a) * Real.tan θ * konnoDensity θ a)
  let φdom : ℝ → ℝ := fun a ↦
    (1 / 8 : ℝ) * ((1 - a) ^ 2 * konnoDensity θ a) + (1 / 8 : ℝ) * ((1 - a ^ 2) * konnoDensity θ a)
  have hφ_int : Integrable φ volume := by
    have heq : φ = fun a ↦ ((1 / 8 : ℝ) * ((-a) * (1 - a) * Real.tan θ)) * konnoDensity θ a := by
      ext a; dsimp only [φ]; ring
    rw [heq]
    exact integrable_konnoDensity_mul_continuousOn hcos hsin
      (by fun_prop : Continuous _).continuousOn
  have hφdom_int : Integrable φdom volume := by
    have heq : φdom = fun a ↦ ((1 / 8 : ℝ) * ((1 - a) ^ 2 + (1 - a ^ 2))) * konnoDensity θ a := by
      ext a; dsimp only [φdom]; ring
    rw [heq]
    exact integrable_konnoDensity_mul_continuousOn hcos hsin
      (by fun_prop : Continuous _).continuousOn
  have hsum_t := tendsto_sum_Ioc_of_continuous_dominated (w := w) (dom := dom) hφ_int hφdom_int
    (fun n x hx ↦ by
      have h0 := exp_mul_sum_spectralIntegralB_zero θ n (-x)
      have hx' : (n : ℤ) < |-x| := by simpa only [abs_neg] using hx
      rw [rotQuantumWalk_basisVec_eq_zero_of_abs_gt θ 1 n (-x) 1 hx', mul_zero] at h0
      have h2 : Complex.exp (2 * (n : ℂ) * (θ : ℂ)) =
          Complex.exp ((n : ℂ) * (θ : ℂ)) * Complex.exp ((n : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hconj0 : conj (∑ j : Fin 2, spectralIntegralB θ n 0 (-x) j) *
          Complex.exp ((n : ℂ) * (θ : ℂ)) = 0 := by
        have hc := congr_arg conj h0
        have hexc : conj (Complex.exp ((n : ℂ) * (θ : ℂ))) = Complex.exp ((n : ℂ) * (θ : ℂ)) := by
          rw [← Complex.exp_conj]
          simp only [map_mul, Complex.conj_natCast, Complex.conj_ofReal]
        rw [map_mul, hexc, map_zero, mul_comm] at hc
        exact hc
      dsimp only [w]
      calc
        Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
            (∑ j : Fin 2, spectralIntegralB θ n 1 (-x) j) *
            conj (∑ j : Fin 2, spectralIntegralB θ n 0 (-x) j)
          = Complex.exp ((n : ℂ) * (θ : ℂ)) * (∑ j : Fin 2, spectralIntegralB θ n 1 (-x) j) *
              (conj (∑ j : Fin 2, spectralIntegralB θ n 0 (-x) j) *
                Complex.exp ((n : ℂ) * (θ : ℂ))) := by rw [h2]; ring
        _ = 0 := by rw [hconj0, mul_zero])
    (fun n x ↦ by
      have hexp_n : ‖Complex.exp (2 * (n : ℂ) * (θ : ℂ))‖ = Real.exp (2 * (n : ℝ) * θ) := by
        rw [show (2 * (n : ℂ) * (θ : ℂ)) = ((2 * (n : ℝ) * θ : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_exp_ofReal]
      dsimp only [w, dom]
      rw [norm_mul, norm_mul, Complex.norm_conj, hexp_n]
      have ham : ‖∑ j : Fin 2, spectralIntegralB θ n 1 (-x) j‖ *
          ‖∑ j : Fin 2, spectralIntegralB θ n 0 (-x) j‖ ≤
          ‖∑ j : Fin 2, spectralIntegralB θ n 0 (-x) j‖ ^ 2 +
            ‖∑ j : Fin 2, spectralIntegralB θ n 1 (-x) j‖ ^ 2 := by
        nlinarith [sq_nonneg (‖∑ j : Fin 2, spectralIntegralB θ n 0 (-x) j‖ -
          ‖∑ j : Fin 2, spectralIntegralB θ n 1 (-x) j‖)]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ham (Real.exp_pos _).le |>.trans_eq (by ring))
    (fun {g} hg ↦ by
      have hconj_t := (Complex.continuous_conj.tendsto _).comp
        (tendsto_sum_continuous_spectralIntegralB_cross hcos hsin (hg.comp continuous_neg))
      have hlhs : ∀ n : ℕ,
          conj (∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (g (-((x : ℝ) / (n : ℝ))) : ℂ) *
            (Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
              (∑ j : Fin 2, spectralIntegralB θ n 0 x j) *
              conj (∑ j : Fin 2, spectralIntegralB θ n 1 x j))) =
          ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (g ((x : ℝ) / (n : ℝ)) : ℂ) * w n x := fun n ↦ by
        have h := sum_Icc_neg_eq n (fun x ↦ (g (-((x : ℝ) / (n : ℝ))) : ℂ) *
          (Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
            conj (∑ j : Fin 2, spectralIntegralB θ n 0 x j) *
            (∑ j : Fin 2, spectralIntegralB θ n 1 x j)))
        have hcexp : conj (Complex.exp (2 * (n : ℂ) * (θ : ℂ))) =
            Complex.exp (2 * (n : ℂ) * (θ : ℂ)) := by
          rw [← Complex.exp_conj]
          simp only [map_mul, map_ofNat, Complex.conj_natCast, Complex.conj_ofReal]
        rw [map_sum]
        calc
          ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
              conj ((g (-((x : ℝ) / (n : ℝ))) : ℂ) *
                (Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
                  (∑ j : Fin 2, spectralIntegralB θ n 0 x j) *
                  conj (∑ j : Fin 2, spectralIntegralB θ n 1 x j)))
            = ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
                (g (-((x : ℝ) / (n : ℝ))) : ℂ) *
                  (Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
                    conj (∑ j : Fin 2, spectralIntegralB θ n 0 x j) *
                    (∑ j : Fin 2, spectralIntegralB θ n 1 x j)) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, hcexp]
          _ = ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (g ((x : ℝ) / (n : ℝ)) : ℂ) * w n x := by
              rw [← h]; refine Finset.sum_congr rfl fun x _ ↦ ?_
              dsimp only [w]; simp only [Int.cast_neg, neg_div, neg_neg]; ring
      have hrhs : conj ((((1 / 8 : ℝ) *
          ∫ y : ℝ, g (-y) * (y * (1 + y) * Real.tan θ * konnoDensity θ y) : ℝ) : ℂ)) =
          ((∫ y : ℝ, g y * φ y : ℝ) : ℂ) := by
        rw [Complex.conj_ofReal]
        congr 1
        have hcomp := integral_konnoDensity_mul_neg hcos hsin
          (f := fun u : ℝ ↦ g u * ((-u) * (1 - u) * Real.tan θ)) (hg.mul (by fun_prop))
        have heq1 : (fun y : ℝ ↦ g (-y) * (y * (1 + y) * Real.tan θ * konnoDensity θ y)) =
            fun y : ℝ ↦ (g (-y) * (-(-y) * (1 - (-y)) * Real.tan θ)) * konnoDensity θ y :=
          funext fun y ↦ by ring
        have heq2 : (fun y : ℝ ↦
              (1 / 8 : ℝ) * (g y * (-y * (1 - y) * Real.tan θ) * konnoDensity θ y)) =
            fun y : ℝ ↦ g y * φ y := funext fun y ↦ by dsimp only [φ]; ring
        rw [heq1, hcomp, ← integral_const_mul, heq2]
      dsimp only [Function.comp_def] at hconj_t
      simpa only [Function.comp_def, hlhs, hrhs] using hconj_t)
    (fun {g} hg ↦ by
      have hc := tendsto_sum_continuous_spectralIntegralB_zero hcos hsin (hg.comp continuous_neg)
      have hc1 := tendsto_sum_continuous_spectralIntegralB_one hcos hsin (hg.comp continuous_neg)
      have hadd := hc.add hc1
      have hlhs : ∀ n : ℕ,
          (∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g (-((x : ℝ) / (n : ℝ))) *
            (Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 x j‖ ^ 2)) +
          (∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g (-((x : ℝ) / (n : ℝ))) *
            (Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 1 x j‖ ^ 2)) =
          ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g ((x : ℝ) / (n : ℝ)) * dom n x := fun n ↦ by
        rw [← Finset.sum_add_distrib]
        have h := sum_Icc_neg_eq n (fun x ↦ g (-((x : ℝ) / (n : ℝ))) *
          (Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 x j‖ ^ 2 +
            Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 1 x j‖ ^ 2))
        have heq1 : (∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (g (-((x : ℝ) / (n : ℝ))) *
              (Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 x j‖ ^ 2) +
            g (-((x : ℝ) / (n : ℝ))) *
              (Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 1 x j‖ ^ 2))) =
          ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g (-((x : ℝ) / (n : ℝ))) *
            (Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 x j‖ ^ 2 +
              Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 1 x j‖ ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [heq1, ← h]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [dom, neg_div]
      have hrhs : (1 / 8 : ℝ) * (∫ y : ℝ, g (-y) * ((1 + y) ^ 2 * konnoDensity θ y)) +
          (1 / 8 : ℝ) * (∫ y : ℝ, g (-y) * ((1 - y ^ 2) * konnoDensity θ y)) =
          ∫ y : ℝ, g y * φdom y := by
        have hcomp0 := integral_konnoDensity_mul_neg hcos hsin
          (f := fun u : ℝ ↦ g u * (1 - u) ^ 2) (hg.mul (by fun_prop))
        have hcomp1 := integral_konnoDensity_mul_neg hcos hsin
          (f := fun u : ℝ ↦ g u * (1 - u ^ 2)) (hg.mul (by fun_prop))
        have hi0 : Integrable (fun y : ℝ ↦ g y * (1 - y) ^ 2 * konnoDensity θ y) volume :=
          integrable_konnoDensity_mul_continuousOn hcos hsin (hg.mul (by fun_prop)).continuousOn
        have hi1 : Integrable (fun y : ℝ ↦ g y * (1 - y ^ 2) * konnoDensity θ y) volume :=
          integrable_konnoDensity_mul_continuousOn hcos hsin (hg.mul (by fun_prop)).continuousOn
        have hrew0 : ∫ y : ℝ, g (-y) * ((1 + y) ^ 2 * konnoDensity θ y) =
            ∫ y : ℝ, g y * (1 - y) ^ 2 * konnoDensity θ y := by
          have heq : (fun y : ℝ ↦ g (-y) * ((1 + y) ^ 2 * konnoDensity θ y)) =
              fun y : ℝ ↦ (g (-y) * (1 - (-y)) ^ 2) * konnoDensity θ y := funext fun y ↦ by ring
          rw [heq, hcomp0]
        have hrew1 : ∫ y : ℝ, g (-y) * ((1 - y ^ 2) * konnoDensity θ y) =
            ∫ y : ℝ, g y * (1 - y ^ 2) * konnoDensity θ y := by
          have heq : (fun y : ℝ ↦ g (-y) * ((1 - y ^ 2) * konnoDensity θ y)) =
              fun y : ℝ ↦ (g (-y) * (1 - (-y) ^ 2)) * konnoDensity θ y := funext fun y ↦ by ring
          rw [heq, hcomp1]
        rw [hrew0, hrew1, ← integral_const_mul, ← integral_const_mul,
          ← integral_add (hi0.const_mul _) (hi1.const_mul _)]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only [φdom]; ring
      dsimp only [Function.comp_def] at hadd
      simpa only [Function.comp_def, hlhs, hrhs] using hadd) hy
  have hpull : ∫ a in y₁..y₂, φ a =
      (1 / 8 : ℝ) * ∫ a in y₁..y₂, (-a) * (1 - a) * Real.tan θ * konnoDensity θ a := by
    dsimp only [φ]; rw [intervalIntegral.integral_const_mul]
  rw [hpull] at hsum_t
  refine hsum_t.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hk : ⌊(n : ℝ) * y₁⌋ ≤ ⌊(n : ℝ) * y₂⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left hy.le (Nat.cast_nonneg n))
  have h := sum_Ioc_eq_mul_intervalIntegral_ceil (w n) hn hk
  rwa [Complex.real_smul] at h

/-- **Equation `(3.28)`** (`\label{eqns: quantum_sum_limit_0}`): limit of the `+1`-started
basis probability mass on `(y₁, y₂]`. -/
theorem tendsto_integral_sum_basisVec_pos {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {y₁ y₂ : ℝ} (hy : y₁ < y₂) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
        ∑ z : ℤˣ, ‖rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z)‖ ^ 2)
      atTop (𝓝 (∫ a in y₁..y₂, (1 + a) * konnoDensity θ a)) := by
  have h0 := tendsto_integral_spectralIntegralB_zero hcos hsin hy
  have h1 := tendsto_integral_spectralIntegralB_one_neg hcos hsin hy
  have hcomb := (h0.add h1).const_mul (4 : ℝ)
  have hev : ∀ᶠ n : ℕ in atTop,
      4 * (((n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
          Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 ⌈a * (n : ℝ)⌉ j‖ ^ 2) +
        ((n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
          Real.exp (2 * (n : ℝ) * θ) *
            ‖∑ j : Fin 2, spectralIntegralB θ n 1 (-⌈a * (n : ℝ)⌉) j‖ ^ 2)) =
      (n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
        ∑ z : ℤˣ, ‖rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z)‖ ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hk : ⌊(n : ℝ) * y₁⌋ ≤ ⌊(n : ℝ) * y₂⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_left hy.le (Nat.cast_nonneg n))
    have hi0 := intervalIntegrable_ceil_mul
      (fun x ↦ Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 x j‖ ^ 2)
      hn hk
    have hi1 := intervalIntegrable_ceil_mul
      (fun x ↦ Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 1 (-x) j‖ ^ 2)
      hn hk
    simp_rw [sum_norm_sq_rotQuantumWalk_basisVec_pos]
    calc
      4 * (((n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
            Real.exp (2 * (n : ℝ) * θ) *
              ‖∑ j : Fin 2, spectralIntegralB θ n 0 ⌈a * (n : ℝ)⌉ j‖ ^ 2) +
          ((n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
            Real.exp (2 * (n : ℝ) * θ) *
              ‖∑ j : Fin 2, spectralIntegralB θ n 1 (-⌈a * (n : ℝ)⌉) j‖ ^ 2))
        = (n : ℝ) * (4 * ((∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..
                ((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
              Real.exp (2 * (n : ℝ) * θ) *
                ‖∑ j : Fin 2, spectralIntegralB θ n 0 ⌈a * (n : ℝ)⌉ j‖ ^ 2) +
            (∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
              Real.exp (2 * (n : ℝ) * θ) *
                ‖∑ j : Fin 2, spectralIntegralB θ n 1 (-⌈a * (n : ℝ)⌉) j‖ ^ 2))) := by ring
      _ = (n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
            4 * (Real.exp (2 * (n : ℝ) * θ) *
                ‖∑ j : Fin 2, spectralIntegralB θ n 0 ⌈a * (n : ℝ)⌉ j‖ ^ 2 +
              Real.exp (2 * (n : ℝ) * θ) *
                ‖∑ j : Fin 2, spectralIntegralB θ n 1 (-⌈a * (n : ℝ)⌉) j‖ ^ 2) := by
          rw [← intervalIntegral.integral_add hi0 hi1, ← intervalIntegral.integral_const_mul]
  have hlim : 4 * ((1 / 8 : ℝ) * (∫ a in y₁..y₂, (1 + a) ^ 2 * konnoDensity θ a) +
      (1 / 8 : ℝ) * (∫ a in y₁..y₂, (1 - a ^ 2) * konnoDensity θ a)) =
      ∫ a in y₁..y₂, (1 + a) * konnoDensity θ a := by
    have hi0 : IntervalIntegrable (fun a ↦ (1 + a) ^ 2 * konnoDensity θ a) volume y₁ y₂ :=
      (integrable_konnoDensity_mul_continuousOn hcos hsin
        (g := fun a ↦ (1 + a) ^ 2) (by fun_prop : Continuous _).continuousOn).intervalIntegrable
    have hi1 : IntervalIntegrable (fun a ↦ (1 - a ^ 2) * konnoDensity θ a) volume y₁ y₂ :=
      (integrable_konnoDensity_mul_continuousOn hcos hsin
        (g := fun a ↦ 1 - a ^ 2) (by fun_prop : Continuous _).continuousOn).intervalIntegrable
    calc
      4 * ((1 / 8 : ℝ) * (∫ a in y₁..y₂, (1 + a) ^ 2 * konnoDensity θ a) +
          (1 / 8 : ℝ) * (∫ a in y₁..y₂, (1 - a ^ 2) * konnoDensity θ a))
        = (1 / 2 : ℝ) * ((∫ a in y₁..y₂, (1 + a) ^ 2 * konnoDensity θ a) +
            ∫ a in y₁..y₂, (1 - a ^ 2) * konnoDensity θ a) := by ring
      _ = (1 / 2 : ℝ) * ∫ a in y₁..y₂,
            ((1 + a) ^ 2 * konnoDensity θ a + (1 - a ^ 2) * konnoDensity θ a) := by
          rw [intervalIntegral.integral_add hi0 hi1]
      _ = ∫ a in y₁..y₂,
            (1 / 2 : ℝ) * ((1 + a) ^ 2 * konnoDensity θ a + (1 - a ^ 2) * konnoDensity θ a) := by
          rw [intervalIntegral.integral_const_mul]
      _ = ∫ a in y₁..y₂, (1 + a) * konnoDensity θ a := by
          refine intervalIntegral.integral_congr fun a _ ↦ ?_; ring
  rw [show 4 * (1 / 8 * (∫ a in y₁..y₂, (1 + a) ^ 2 * konnoDensity θ a) +
      1 / 8 * (∫ a in y₁..y₂, (1 - a ^ 2) * konnoDensity θ a)) =
      4 * ((1 / 8 : ℝ) * (∫ a in y₁..y₂, (1 + a) ^ 2 * konnoDensity θ a) +
        (1 / 8 : ℝ) * (∫ a in y₁..y₂, (1 - a ^ 2) * konnoDensity θ a)) by ring, hlim] at hcomb
  exact hcomb.congr' hev

/-- **Equation `(3.29)`** (`\label{eqns: quantum_sum_limit_1}`): limit of the `-1`-started
basis probability mass on `(y₁, y₂]`. -/
theorem tendsto_integral_sum_basisVec_neg {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {y₁ y₂ : ℝ} (hy : y₁ < y₂) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
        ∑ z : ℤˣ, ‖rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)‖ ^ 2)
      atTop (𝓝 (∫ a in y₁..y₂, (1 - a) * konnoDensity θ a)) := by
  have h0 := tendsto_integral_spectralIntegralB_zero_neg hcos hsin hy
  have h1 := tendsto_integral_spectralIntegralB_one hcos hsin hy
  have hcomb := (h0.add h1).const_mul (4 : ℝ)
  have hev : ∀ᶠ n : ℕ in atTop,
      4 * (((n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
          Real.exp (2 * (n : ℝ) * θ) *
            ‖∑ j : Fin 2, spectralIntegralB θ n 0 (-⌈a * (n : ℝ)⌉) j‖ ^ 2) +
        ((n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
          Real.exp (2 * (n : ℝ) * θ) *
            ‖∑ j : Fin 2, spectralIntegralB θ n 1 ⌈a * (n : ℝ)⌉ j‖ ^ 2)) =
      (n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
        ∑ z : ℤˣ, ‖rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)‖ ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hk : ⌊(n : ℝ) * y₁⌋ ≤ ⌊(n : ℝ) * y₂⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_left hy.le (Nat.cast_nonneg n))
    have hi0 := intervalIntegrable_ceil_mul
      (fun x ↦ Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 0 (-x) j‖ ^ 2)
      hn hk
    have hi1 := intervalIntegrable_ceil_mul
      (fun x ↦ Real.exp (2 * (n : ℝ) * θ) * ‖∑ j : Fin 2, spectralIntegralB θ n 1 x j‖ ^ 2)
      hn hk
    simp_rw [sum_norm_sq_rotQuantumWalk_basisVec_neg]
    calc
      4 * (((n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
            Real.exp (2 * (n : ℝ) * θ) *
              ‖∑ j : Fin 2, spectralIntegralB θ n 0 (-⌈a * (n : ℝ)⌉) j‖ ^ 2) +
          ((n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
            Real.exp (2 * (n : ℝ) * θ) *
              ‖∑ j : Fin 2, spectralIntegralB θ n 1 ⌈a * (n : ℝ)⌉ j‖ ^ 2))
        = (n : ℝ) * (4 * ((∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..
                ((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
              Real.exp (2 * (n : ℝ) * θ) *
                ‖∑ j : Fin 2, spectralIntegralB θ n 0 (-⌈a * (n : ℝ)⌉) j‖ ^ 2) +
            (∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
              Real.exp (2 * (n : ℝ) * θ) *
                ‖∑ j : Fin 2, spectralIntegralB θ n 1 ⌈a * (n : ℝ)⌉ j‖ ^ 2))) := by ring
      _ = (n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
            4 * (Real.exp (2 * (n : ℝ) * θ) *
                ‖∑ j : Fin 2, spectralIntegralB θ n 0 (-⌈a * (n : ℝ)⌉) j‖ ^ 2 +
              Real.exp (2 * (n : ℝ) * θ) *
                ‖∑ j : Fin 2, spectralIntegralB θ n 1 ⌈a * (n : ℝ)⌉ j‖ ^ 2) := by
          rw [← intervalIntegral.integral_add hi0 hi1, ← intervalIntegral.integral_const_mul]
  have hlim : 4 * ((1 / 8 : ℝ) * (∫ a in y₁..y₂, (1 - a) ^ 2 * konnoDensity θ a) +
      (1 / 8 : ℝ) * (∫ a in y₁..y₂, (1 - a ^ 2) * konnoDensity θ a)) =
      ∫ a in y₁..y₂, (1 - a) * konnoDensity θ a := by
    have hi0 : IntervalIntegrable (fun a ↦ (1 - a) ^ 2 * konnoDensity θ a) volume y₁ y₂ :=
      (integrable_konnoDensity_mul_continuousOn hcos hsin
        (g := fun a ↦ (1 - a) ^ 2) (by fun_prop : Continuous _).continuousOn).intervalIntegrable
    have hi1 : IntervalIntegrable (fun a ↦ (1 - a ^ 2) * konnoDensity θ a) volume y₁ y₂ :=
      (integrable_konnoDensity_mul_continuousOn hcos hsin
        (g := fun a ↦ 1 - a ^ 2) (by fun_prop : Continuous _).continuousOn).intervalIntegrable
    calc
      4 * ((1 / 8 : ℝ) * (∫ a in y₁..y₂, (1 - a) ^ 2 * konnoDensity θ a) +
          (1 / 8 : ℝ) * (∫ a in y₁..y₂, (1 - a ^ 2) * konnoDensity θ a))
        = (1 / 2 : ℝ) * ((∫ a in y₁..y₂, (1 - a) ^ 2 * konnoDensity θ a) +
            ∫ a in y₁..y₂, (1 - a ^ 2) * konnoDensity θ a) := by ring
      _ = (1 / 2 : ℝ) * ∫ a in y₁..y₂,
            ((1 - a) ^ 2 * konnoDensity θ a + (1 - a ^ 2) * konnoDensity θ a) := by
          rw [intervalIntegral.integral_add hi0 hi1]
      _ = ∫ a in y₁..y₂,
            (1 / 2 : ℝ) * ((1 - a) ^ 2 * konnoDensity θ a + (1 - a ^ 2) * konnoDensity θ a) := by
          rw [intervalIntegral.integral_const_mul]
      _ = ∫ a in y₁..y₂, (1 - a) * konnoDensity θ a := by
          refine intervalIntegral.integral_congr fun a _ ↦ ?_; ring
  rw [show 4 * (1 / 8 * (∫ a in y₁..y₂, (1 - a) ^ 2 * konnoDensity θ a) +
      1 / 8 * (∫ a in y₁..y₂, (1 - a ^ 2) * konnoDensity θ a)) =
      4 * ((1 / 8 : ℝ) * (∫ a in y₁..y₂, (1 - a) ^ 2 * konnoDensity θ a) +
        (1 / 8 : ℝ) * (∫ a in y₁..y₂, (1 - a ^ 2) * konnoDensity θ a)) by ring, hlim] at hcomb
  exact hcomb.congr' hev

/-- **Equation `(3.30)`** (`\label{eqns: quantum_sum_limit_cross}`), restoring the missing factor
`tan θ` in `Section3.tex:326`: the cross-amplitude integral converges to
`-i ∫_{y₁}^{y₂} a tan θ f_K(a; θ) da`. -/
theorem tendsto_integral_sum_basisVec_cross {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {y₁ y₂ : ℝ} (hy : y₁ < y₂) :
    Tendsto (fun n : ℕ ↦
      (n : ℂ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
        ∑ z : ℤˣ, rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z) *
          conj (rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)))
      atTop (𝓝 (-Complex.I * ((∫ a in y₁..y₂, a * Real.tan θ * konnoDensity θ a : ℝ) : ℂ))) := by
  have hc := tendsto_integral_spectralIntegralB_cross hcos hsin hy
  have hcn := tendsto_integral_spectralIntegralB_cross_neg hcos hsin hy
  have hcomb := (((hc.const_mul (-Complex.I)).add (hcn.const_mul Complex.I)).const_mul (4 : ℂ))
  have hev : ∀ᶠ n : ℕ in atTop,
      4 * (-Complex.I * ((n : ℂ) *
          ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
            Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
              (∑ j : Fin 2, spectralIntegralB θ n 0 ⌈a * (n : ℝ)⌉ j) *
              conj (∑ j : Fin 2, spectralIntegralB θ n 1 ⌈a * (n : ℝ)⌉ j)) +
        Complex.I * ((n : ℂ) *
          ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
            Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
              (∑ j : Fin 2, spectralIntegralB θ n 1 (-⌈a * (n : ℝ)⌉) j) *
              conj (∑ j : Fin 2, spectralIntegralB θ n 0 (-⌈a * (n : ℝ)⌉) j))) =
      (n : ℂ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
        ∑ z : ℤˣ, rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z) *
          conj (rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hk : ⌊(n : ℝ) * y₁⌋ ≤ ⌊(n : ℝ) * y₂⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_left hy.le (Nat.cast_nonneg n))
    have hi0 := intervalIntegrable_ceil_mul (fun x ↦ Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
      (∑ j : Fin 2, spectralIntegralB θ n 0 x j) *
      conj (∑ j : Fin 2, spectralIntegralB θ n 1 x j)) hn hk
    have hi1 := intervalIntegrable_ceil_mul (fun x ↦ Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
      (∑ j : Fin 2, spectralIntegralB θ n 1 (-x) j) *
      conj (∑ j : Fin 2, spectralIntegralB θ n 0 (-x) j)) hn hk
    simp_rw [sum_rotQuantumWalk_basisVec_cross]
    have hexp_eq : ∀ a : ℝ,
        4 * Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
          (-Complex.I * ((∑ j : Fin 2, spectralIntegralB θ n 0 ⌈a * (n : ℝ)⌉ j) *
            conj (∑ j : Fin 2, spectralIntegralB θ n 1 ⌈a * (n : ℝ)⌉ j)) +
          Complex.I * ((∑ j : Fin 2, spectralIntegralB θ n 1 (-⌈a * (n : ℝ)⌉) j) *
            conj (∑ j : Fin 2, spectralIntegralB θ n 0 (-⌈a * (n : ℝ)⌉) j))) =
        4 * (-Complex.I * (Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
            (∑ j : Fin 2, spectralIntegralB θ n 0 ⌈a * (n : ℝ)⌉ j) *
            conj (∑ j : Fin 2, spectralIntegralB θ n 1 ⌈a * (n : ℝ)⌉ j)) +
          Complex.I * (Complex.exp (2 * (n : ℂ) * (θ : ℂ)) *
            (∑ j : Fin 2, spectralIntegralB θ n 1 (-⌈a * (n : ℝ)⌉) j) *
            conj (∑ j : Fin 2, spectralIntegralB θ n 0 (-⌈a * (n : ℝ)⌉) j))) := fun a ↦ by
      ring
    simp_rw [hexp_eq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hi0.const_mul _) (hi1.const_mul _),
      intervalIntegral.integral_const_mul]
    ring
  have hlim : 4 * (-Complex.I * (((1 / 8 : ℝ) *
        ∫ a in y₁..y₂, a * (1 + a) * Real.tan θ * konnoDensity θ a : ℝ) : ℂ) +
      Complex.I * (((1 / 8 : ℝ) *
        ∫ a in y₁..y₂, (-a) * (1 - a) * Real.tan θ * konnoDensity θ a : ℝ) : ℂ)) =
      -Complex.I * ((∫ a in y₁..y₂, a * Real.tan θ * konnoDensity θ a : ℝ) : ℂ) := by
    have hi0 : IntervalIntegrable (fun a ↦ a * (1 + a) * Real.tan θ * konnoDensity θ a)
        volume y₁ y₂ :=
      (integrable_konnoDensity_mul_continuousOn hcos hsin
        (g := fun a ↦ a * (1 + a) * Real.tan θ)
        (by fun_prop : Continuous _).continuousOn).intervalIntegrable
    have hi1 : IntervalIntegrable (fun a ↦ (-a) * (1 - a) * Real.tan θ * konnoDensity θ a)
        volume y₁ y₂ :=
      (integrable_konnoDensity_mul_continuousOn hcos hsin
        (g := fun a ↦ (-a) * (1 - a) * Real.tan θ)
        (by fun_prop : Continuous _).continuousOn).intervalIntegrable
    have hreal : (1 / 2 : ℝ) * ((∫ a in y₁..y₂, a * (1 + a) * Real.tan θ * konnoDensity θ a) -
        ∫ a in y₁..y₂, (-a) * (1 - a) * Real.tan θ * konnoDensity θ a) =
        ∫ a in y₁..y₂, a * Real.tan θ * konnoDensity θ a := by
      calc
        (1 / 2 : ℝ) * ((∫ a in y₁..y₂, a * (1 + a) * Real.tan θ * konnoDensity θ a) -
            ∫ a in y₁..y₂, (-a) * (1 - a) * Real.tan θ * konnoDensity θ a)
          = (1 / 2 : ℝ) * ∫ a in y₁..y₂,
              (a * (1 + a) * Real.tan θ * konnoDensity θ a -
                (-a) * (1 - a) * Real.tan θ * konnoDensity θ a) := by
              rw [intervalIntegral.integral_sub hi0 hi1]
        _ = ∫ a in y₁..y₂, (1 / 2 : ℝ) *
              (a * (1 + a) * Real.tan θ * konnoDensity θ a -
                (-a) * (1 - a) * Real.tan θ * konnoDensity θ a) := by
              rw [intervalIntegral.integral_const_mul]
        _ = ∫ a in y₁..y₂, a * Real.tan θ * konnoDensity θ a := by
              refine intervalIntegral.integral_congr fun a _ ↦ ?_; ring
    rw [← hreal]
    push_cast
    ring
  rw [hlim] at hcomb
  exact hcomb.congr' hev

/-- Erratum counterexample for `Section3.tex` line 326 (`(3.30)`): omitting `tan θ` gives an
unequal value at `θ = π / 3`, `y₁ = 0`, `y₂ = 1 / 4`. -/
theorem integral_sum_basisVec_cross_omit_tan_ne :
    -Complex.I * ((∫ a in (0 : ℝ)..(1 / 4 : ℝ),
        a * Real.tan (Real.pi / 3) * konnoDensity (Real.pi / 3) a : ℝ) : ℂ) ≠
      -Complex.I * ((∫ a in (0 : ℝ)..(1 / 4 : ℝ),
        a * konnoDensity (Real.pi / 3) a : ℝ) : ℂ) := by
  have hcos : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hsin : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have htan : Real.tan (Real.pi / 3) = Real.sqrt 3 := Real.tan_pi_div_three
  have hcos_ne : Real.cos (Real.pi / 3) ≠ 0 := by rw [hcos]; norm_num
  have hsin_ne : Real.sin (Real.pi / 3) ≠ 0 := by rw [hsin]; positivity
  have hint : IntegrableOn (fun a ↦ a * konnoDensity (Real.pi / 3) a) (Set.Ioc 0 (1 / 4)) volume :=
    (integrable_konnoDensity_mul_continuousOn hcos_ne hsin_ne
      (g := fun a ↦ a) (by fun_prop : Continuous _).continuousOn).integrableOn
  have hpos_int : 0 < ∫ a in (0 : ℝ)..(1 / 4 : ℝ), a * konnoDensity (Real.pi / 3) a := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4),
      setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Set.Ioo (1 / 8 : ℝ) (1 / 4 : ℝ) ⊆
          Function.support (fun a ↦ a * konnoDensity (Real.pi / 3) a) ∩ Set.Ioc 0 (1 / 4) := by
        intro a ha
        have ha0 : 0 < a := by linarith [ha.1]
        have ha_abs : |a| < |Real.cos (Real.pi / 3)| := by
          rw [hcos, abs_of_pos ha0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [ha.2]
        have h1 : 0 < 1 - a ^ 2 := by
          have : a ^ 2 < (1 / 4 : ℝ) ^ 2 := sq_lt_sq' (by linarith [ha.1]) ha.2
          linarith
        have hsq : 0 < Real.cos (Real.pi / 3) ^ 2 - a ^ 2 := by
          rw [hcos]; nlinarith [ha.1, ha.2]
        have hk_pos : 0 < konnoDensity (Real.pi / 3) a := by
          simp only [konnoDensity_def, ha_abs, ↓reduceIte]
          exact div_pos (abs_pos.mpr hsin_ne)
            (mul_pos (mul_pos Real.pi_pos h1) (Real.sqrt_pos.mpr hsq))
        exact ⟨Function.mem_support.mpr (mul_pos ha0 hk_pos).ne', ⟨ha0, ha.2.le⟩⟩
      have hm : 0 < (volume : Measure ℝ) (Set.Ioo (1 / 8 : ℝ) (1 / 4 : ℝ)) := by
        rw [Real.volume_Ioo]; simp; norm_num
      exact hm.trans_le (measure_mono hsub)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      exact mul_nonneg ha.1.le (konnoDensity_nonneg _ _)
    · exact hint
  have hmul : ∫ a in (0 : ℝ)..(1 / 4 : ℝ),
      a * Real.tan (Real.pi / 3) * konnoDensity (Real.pi / 3) a =
      Real.tan (Real.pi / 3) * ∫ a in (0 : ℝ)..(1 / 4 : ℝ), a * konnoDensity (Real.pi / 3) a := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun a _ ↦ ?_; ring
  intro h
  have h1 := congr_arg (fun z : ℂ ↦ Complex.I * z) h
  simp only [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul] at h1
  have h2 := Complex.ofReal_injective h1
  rw [hmul, htan] at h2
  have hsq : Real.sqrt 3 = 1 := by
    nlinarith [hpos_int, h2]
  have h3 := congr_arg (· ^ 2) hsq
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_pow] at h3
  norm_num at h3

/-! ### Limiting Konno probability measure and Theorem 3.7 -/

/-- Limiting Konno probability measure on `ℝ` with density `konnoDensity θ y * konnoWeight θ R L y`.
-/
noncomputable def konnoMeasure (θ : ℝ) (R L : ℂ) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (konnoDensity θ y * konnoWeight θ R L y))

theorem konnoMeasure_def (θ : ℝ) (R L : ℂ) :
    konnoMeasure θ R L =
      volume.withDensity (fun y ↦ ENNReal.ofReal (konnoDensity θ y * konnoWeight θ R L y)) := by
  rfl

/-- `konnoMeasure θ R L` has no singleton atoms for every `(θ, R, L)`. -/
theorem nullSingletonClass_konnoMeasure (θ : ℝ) (R L : ℂ) :
    NullSingletonClass (konnoMeasure θ R L) :=
  ⟨fun x ↦ withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩

/-- Whenever `cos θ ≠ 0`, `sin θ ≠ 0`, and `‖R‖² + ‖L‖² = 1`, `konnoMeasure θ R L` is a
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_konnoMeasure {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0)
    {R L : ℂ} (hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1) :
    IsProbabilityMeasure (konnoMeasure θ R L) := by
  refine ⟨?_⟩
  have hint := integrable_konnoDensity_mul_konnoWeight hcos hsin R L
  have hnn := konnoDensity_mul_konnoWeight_nonneg hcos hRL
  have h1 := integral_konnoDensity_mul_konnoWeight_eq_one hcos hsin R L
  rw [konnoMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn), h1, ENNReal.ofReal_one]

/-- Real measure of `(y₁, y₂]` under `konnoMeasure θ R L` for `y₁ ≤ y₂`. -/
theorem konnoMeasure_real_Ioc {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0)
    {R L : ℂ} (hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    (konnoMeasure θ R L).real (Set.Ioc y₁ y₂) =
      ∫ y in y₁..y₂, konnoDensity θ y * konnoWeight θ R L y := by
  have hint : IntegrableOn (fun y ↦ konnoDensity θ y * konnoWeight θ R L y) (Set.Ioc y₁ y₂)
      volume := (integrable_konnoDensity_mul_konnoWeight hcos hsin R L).integrableOn
  have hnn : ∀ᵐ y ∂(volume.restrict (Set.Ioc y₁ y₂)),
      0 ≤ konnoDensity θ y * konnoWeight θ R L y :=
    Eventually.of_forall (konnoDensity_mul_konnoWeight_nonneg hcos hRL)
  have hint_nonneg : 0 ≤ ∫ y in Set.Ioc y₁ y₂, konnoDensity θ y * konnoWeight θ R L y :=
    setIntegral_nonneg measurableSet_Ioc fun y _ ↦ konnoDensity_mul_konnoWeight_nonneg hcos hRL y
  rw [konnoMeasure_def, measureReal_def, withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.toReal_ofReal hint_nonneg,
    ← intervalIntegral.integral_of_le hy]

private lemma measurable_konno_density_mul_weight {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) (R L : ℂ) :
    AEMeasurable (fun y : ℝ ↦ konnoDensity θ y * konnoWeight θ R L y) volume :=
  (integrable_konnoDensity_mul_konnoWeight hcos hsin R L).aemeasurable

/-- Every interval `(y₁, y₂]` (`y₁ < y₂`) of the rescaled walk position `Ξ_n / n` converges to the
weighted Konno integral over `y₁..y₂` (equations `(3.31)–(3.34)`). -/
theorem tendsto_xiLaw_blochInitState_Ioc {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0)
    {R L : ℂ} (hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1) {y₁ y₂ : ℝ} (hy : y₁ < y₂) :
    Tendsto (fun n : ℕ ↦
      (xiLaw θ (blochInitState R L) (norm_blochInitState hRL) n).real
        {x : ℤ | (n : ℝ) * y₁ < (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) * y₂})
      atTop (𝓝 ((konnoMeasure θ R L).real (Set.Ioc y₁ y₂))) := by
  have hp := (tendsto_integral_sum_basisVec_pos hcos hsin hy).const_mul (‖R‖ ^ 2)
  have hm := (tendsto_integral_sum_basisVec_neg hcos hsin hy).const_mul (‖L‖ ^ 2)
  have hc := tendsto_integral_sum_basisVec_cross hcos hsin hy
  have hcr := ((Complex.continuous_re.tendsto _).comp (hc.const_mul (R * conj L))).const_mul (2 : ℝ)
  have hcomb := (hp.add hm).add hcr
  have hev : ∀ᶠ n : ℕ in atTop,
      (‖R‖ ^ 2 * ((n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..
          ((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
        ∑ z : ℤˣ, ‖rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z)‖ ^ 2) +
      ‖L‖ ^ 2 * ((n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..
          ((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
        ∑ z : ℤˣ, ‖rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)‖ ^ 2)) +
      2 * (R * conj L * ((n : ℂ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..
          ((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
        ∑ z : ℤˣ, rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z) *
          conj (rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)))).re =
      (xiLaw θ (blochInitState R L) (norm_blochInitState hRL) n).real
        {x : ℤ | (n : ℝ) * y₁ < (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) * y₂} := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hk : ⌊(n : ℝ) * y₁⌋ ≤ ⌊(n : ℝ) * y₂⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_left hy.le (Nat.cast_nonneg n))
    rw [xiLaw_blochInitState_real_Ioc_eq_intervalIntegral θ hRL hn hy.le]
    have hi_pos := intervalIntegrable_ceil_mul
      (fun x ↦ ∑ z : ℤˣ, ‖rotQuantumWalk θ (basisVec 0 1) n (x, z)‖ ^ 2) hn hk
    have hi_neg := intervalIntegrable_ceil_mul
      (fun x ↦ ∑ z : ℤˣ, ‖rotQuantumWalk θ (basisVec 0 (-1)) n (x, z)‖ ^ 2) hn hk
    have hi_cross := intervalIntegrable_ceil_mul
      (fun x ↦ ∑ z : ℤˣ, rotQuantumWalk θ (basisVec 0 1) n (x, z) *
        conj (rotQuantumWalk θ (basisVec 0 (-1)) n (x, z))) hn hk
    have hre_pull :
        (R * conj L * ((n : ℂ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..
            ((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
          ∑ z : ℤˣ, rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z) *
            conj (rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)))).re =
        (n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
          ∑ z : ℤˣ, (R * conj L * (rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z) *
            conj (rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)))).re := by
      have hi_c : IntervalIntegrable (fun a ↦ R * conj L * ∑ z : ℤˣ,
          rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z) *
            conj (rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z))) volume
          ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ)) ((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)) :=
        hi_cross.const_mul (R * conj L)
      have hcomm := Complex.reCLM.intervalIntegral_comp_comm hi_c
      have hn_re : R * conj L * ((n : ℂ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..
          ((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
          ∑ z : ℤˣ, rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z) *
            conj (rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z))) =
          ((n : ℝ) : ℂ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..
            ((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
          R * conj L * ∑ z : ℤˣ, rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z) *
            conj (rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)) := by
        rw [intervalIntegral.integral_const_mul (R * conj L), Complex.ofReal_natCast]; ring
      rw [hn_re, Complex.re_ofReal_mul]
      congr 1
      change Complex.reCLM (∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..
          ((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
          R * conj L * ∑ z : ℤˣ, rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z) *
            conj (rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z))) = _
      rw [← hcomm]
      refine intervalIntegral.integral_congr fun a _ ↦ ?_
      rw [Complex.reCLM_apply, Finset.mul_sum, Complex.re_sum]
    rw [hre_pull]
    have hip0 := hi_pos.const_mul (‖R‖ ^ 2)
    have him0 := hi_neg.const_mul (‖L‖ ^ 2)
    have hic0 := (intervalIntegrable_ceil_mul (fun x ↦ ∑ z : ℤˣ,
      (R * conj L * (rotQuantumWalk θ (basisVec 0 1) n (x, z) *
        conj (rotQuantumWalk θ (basisVec 0 (-1)) n (x, z)))).re) hn hk).const_mul (2 : ℝ)
    calc
      (‖R‖ ^ 2 * ((n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..
            ((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
          ∑ z : ℤˣ, ‖rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z)‖ ^ 2) +
        ‖L‖ ^ 2 * ((n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..
            ((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
          ∑ z : ℤˣ, ‖rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)‖ ^ 2)) +
        2 * ((n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
          ∑ z : ℤˣ, (R * conj L * (rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z) *
            conj (rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)))).re)
        = (n : ℝ) * ((∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
              ‖R‖ ^ 2 * ∑ z : ℤˣ, ‖rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z)‖ ^ 2) +
            (∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
              ‖L‖ ^ 2 * ∑ z : ℤˣ, ‖rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)‖ ^ 2) +
            (∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
              2 * ∑ z : ℤˣ, (R * conj L * (rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z) *
                conj (rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)))).re)) := by
          simp only [intervalIntegral.integral_const_mul]; ring
      _ = (n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
            (‖R‖ ^ 2 * ∑ z : ℤˣ, ‖rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z)‖ ^ 2 +
              ‖L‖ ^ 2 * ∑ z : ℤˣ, ‖rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)‖ ^ 2 +
              2 * ∑ z : ℤˣ, (R * conj L * (rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z) *
                conj (rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)))).re) := by
          rw [← intervalIntegral.integral_add hip0 him0,
            ← intervalIntegral.integral_add (hip0.add him0) hic0]
      _ = (n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
            ∑ z : ℤˣ,
              (‖R‖ ^ 2 * ‖rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z)‖ ^ 2 +
                ‖L‖ ^ 2 * ‖rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)‖ ^ 2 +
                2 * (R * conj L * (rotQuantumWalk θ (basisVec 0 1) n (⌈a * (n : ℝ)⌉, z) *
                  conj (rotQuantumWalk θ (basisVec 0 (-1)) n (⌈a * (n : ℝ)⌉, z)))).re) := by
          congr 1; refine intervalIntegral.integral_congr fun a _ ↦ ?_
          simp only [sum_unitsInt]; ring
  have hlim : (‖R‖ ^ 2 * (∫ a in y₁..y₂, (1 + a) * konnoDensity θ a) +
      ‖L‖ ^ 2 * (∫ a in y₁..y₂, (1 - a) * konnoDensity θ a)) +
      2 * (R * conj L * (-Complex.I *
        ((∫ a in y₁..y₂, a * Real.tan θ * konnoDensity θ a : ℝ) : ℂ))).re =
      (konnoMeasure θ R L).real (Set.Ioc y₁ y₂) := by
    rw [konnoMeasure_real_Ioc hcos hsin hRL hy.le]
    have hi1 : IntervalIntegrable (fun a ↦ (1 + a) * konnoDensity θ a) volume y₁ y₂ :=
      (integrable_konnoDensity_mul_continuousOn hcos hsin
        (g := fun a ↦ 1 + a) (by fun_prop : Continuous _).continuousOn).intervalIntegrable
    have hi2 : IntervalIntegrable (fun a ↦ (1 - a) * konnoDensity θ a) volume y₁ y₂ :=
      (integrable_konnoDensity_mul_continuousOn hcos hsin
        (g := fun a ↦ 1 - a) (by fun_prop : Continuous _).continuousOn).intervalIntegrable
    have hi3 : IntervalIntegrable (fun a ↦ a * Real.tan θ * konnoDensity θ a) volume y₁ y₂ :=
      (integrable_konnoDensity_mul_continuousOn hcos hsin
        (g := fun a ↦ a * Real.tan θ)
        (by fun_prop : Continuous _).continuousOn).intervalIntegrable
    have hre_cross : (R * conj L * (-Complex.I *
        ((∫ a in y₁..y₂, a * Real.tan θ * konnoDensity θ a : ℝ) : ℂ))).re =
        (R * conj L).im * ∫ a in y₁..y₂, a * Real.tan θ * konnoDensity θ a := by
      have heq : R * conj L * (-Complex.I *
          ((∫ a in y₁..y₂, a * Real.tan θ * konnoDensity θ a : ℝ) : ℂ)) =
          (-Complex.I * (R * conj L)) *
            ((∫ a in y₁..y₂, a * Real.tan θ * konnoDensity θ a : ℝ) : ℂ) := by ring
      rw [heq, Complex.re_mul_ofReal, neg_mul, Complex.neg_re, Complex.I_mul_re]; ring
    rw [hre_cross]
    calc
      (‖R‖ ^ 2 * (∫ a in y₁..y₂, (1 + a) * konnoDensity θ a) +
          ‖L‖ ^ 2 * (∫ a in y₁..y₂, (1 - a) * konnoDensity θ a)) +
          2 * ((R * conj L).im * ∫ a in y₁..y₂, a * Real.tan θ * konnoDensity θ a)
        = (∫ a in y₁..y₂, ‖R‖ ^ 2 * ((1 + a) * konnoDensity θ a)) +
            (∫ a in y₁..y₂, ‖L‖ ^ 2 * ((1 - a) * konnoDensity θ a)) +
            ∫ a in y₁..y₂, (2 * (R * conj L).im) * (a * Real.tan θ * konnoDensity θ a) := by
          simp_rw [intervalIntegral.integral_const_mul]; ring
      _ = ∫ a in y₁..y₂,
            (‖R‖ ^ 2 * ((1 + a) * konnoDensity θ a) + ‖L‖ ^ 2 * ((1 - a) * konnoDensity θ a) +
              (2 * (R * conj L).im) * (a * Real.tan θ * konnoDensity θ a)) := by
          rw [← intervalIntegral.integral_add (hi1.const_mul (‖R‖ ^ 2)) (hi2.const_mul (‖L‖ ^ 2)),
            ← intervalIntegral.integral_add
              ((hi1.const_mul (‖R‖ ^ 2)).add (hi2.const_mul (‖L‖ ^ 2)))
              (hi3.const_mul (2 * (R * conj L).im))]
      _ = ∫ a in y₁..y₂, konnoDensity θ a * konnoWeight θ R L a := by
          refine intervalIntegral.integral_congr fun a _ ↦ ?_
          rw [konnoWeight_def]
          linear_combination konnoDensity θ a * hRL
  rw [show ((‖R‖ ^ 2 * (∫ a in y₁..y₂, (1 + a) * konnoDensity θ a)) +
        ‖L‖ ^ 2 * (∫ a in y₁..y₂, (1 - a) * konnoDensity θ a)) +
      2 * (R * conj L * (-Complex.I *
        ((∫ a in y₁..y₂, a * Real.tan θ * konnoDensity θ a : ℝ) : ℂ))).re =
      (‖R‖ ^ 2 * (∫ a in y₁..y₂, (1 + a) * konnoDensity θ a) +
        ‖L‖ ^ 2 * (∫ a in y₁..y₂, (1 - a) * konnoDensity θ a)) +
      2 * (R * conj L * (-Complex.I *
        ((∫ a in y₁..y₂, a * Real.tan θ * konnoDensity θ a : ℝ) : ℂ))).re by ring,
    hlim] at hcomb
  exact hcomb.congr' hev

private lemma konnoMeasure_Iic_neg_two (θ : ℝ) (R L : ℂ) {y₁ : ℝ} (hy₁ : y₁ ≤ -2) :
    konnoMeasure θ R L (Set.Iic y₁) = 0 := by
  rw [konnoMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine setLIntegral_eq_zero measurableSet_Iic fun y hy ↦ ?_
  have habs : |Real.cos θ| ≤ |y| := by
    have hy_neg : y ≤ -2 := hy.trans hy₁
    have hy_abs : 2 ≤ |y| := by rw [abs_of_nonpos (by linarith)]; linarith
    exact (Real.abs_cos_le_one θ).trans (by linarith)
  simp [konnoDensity_eq_zero_of_le_abs habs]

/-- Pointwise CDF convergence `cdf ((xiLaw ...).map (· / n)) y → cdf (konnoMeasure θ R L) y`
for all `y : ℝ`. -/
theorem tendsto_cdf_xiLaw_blochInitState {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0)
    {R L : ℂ} (hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1) (y : ℝ) :
    Tendsto (fun n : ℕ ↦
      cdf ((xiLaw θ (blochInitState R L) (norm_blochInitState hRL) n).map
        (fun x : ℤ ↦ (x : ℝ) / (n : ℝ))) y)
      atTop (𝓝 (cdf (konnoMeasure θ R L) y)) := by
  let y₁ : ℝ := min (-2) (y - 1)
  have hy₁_lt : y₁ < y := min_lt_of_right_lt (sub_one_lt y)
  have hy₁_le : y₁ ≤ -2 := min_le_left _ _
  have _ : IsProbabilityMeasure (konnoMeasure θ R L) :=
    isProbabilityMeasure_konnoMeasure hcos hsin hRL
  have hlim := tendsto_xiLaw_blochInitState_Ioc hcos hsin hRL hy₁_lt
  have hdisj : Disjoint (Set.Iic y₁) (Set.Ioc y₁ y) :=
    Set.disjoint_left.mpr fun z (h1 : z ≤ y₁) (h2 : z ∈ Set.Ioc y₁ y) ↦ not_lt_of_ge h1 h2.1
  have hrhs : (cdf (konnoMeasure θ R L) y : ℝ) = (konnoMeasure θ R L).real (Set.Ioc y₁ y) := by
    rw [cdf_eq_real, show Set.Iic y = Set.Iic y₁ ∪ Set.Ioc y₁ y from
        (Set.Iic_union_Ioc_eq_Iic hy₁_lt.le).symm,
      measureReal_union hdisj measurableSet_Ioc,
      show (konnoMeasure θ R L).real (Set.Iic y₁) = 0 by
        simp [measureReal_def, konnoMeasure_Iic_neg_two θ R L hy₁_le],
      zero_add]
  rw [hrhs]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let μn := (xiLaw θ (blochInitState R L) (norm_blochInitState hRL) n).map
    (fun x : ℤ ↦ (x : ℝ) / (n : ℝ))
  have hm : Measurable (fun x : ℤ ↦ (x : ℝ) / (n : ℝ)) := Measurable.of_discrete
  have _ : IsProbabilityMeasure μn :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hIic0 : μn (Set.Iic y₁) = 0 := by
    rw [Measure.map_apply hm measurableSet_Iic]
    have hpre : (fun x : ℤ ↦ (x : ℝ) / (n : ℝ)) ⁻¹' Set.Iic y₁ =
        {x : ℤ | (x : ℝ) ≤ (n : ℝ) * y₁} := by
      ext x; simp [div_le_iff₀ hn_pos, mul_comm y₁]
    rw [hpre]
    have hcnt : {x : ℤ | (x : ℝ) ≤ (n : ℝ) * y₁} =
        ⋃ x : ℤ, if (x : ℝ) ≤ (n : ℝ) * y₁ then {x} else ∅ := by
      ext x; simp
    rw [hcnt]
    refine measure_iUnion_null fun x ↦ ?_
    split_ifs with hx
    · have hxn : (x : ℝ) ≤ -2 * (n : ℝ) := hx.trans (by nlinarith [hy₁_le, hn_pos])
      have hcast : ((-(n : ℤ) : ℤ) : ℝ) = -(n : ℝ) := by push_cast; rfl
      have hx_lt : x < -(n : ℤ) := by
        exact_mod_cast hcast ▸ (by linarith : (x : ℝ) < -(n : ℝ))
      have hneg_lt : (n : ℤ) < -x := by omega
      have hx_abs : (n : ℤ) < |x| := hneg_lt.trans_le (neg_le_abs x)
      have hr1 : rotQuantumWalk θ (blochInitState R L) n (x, 1) = 0 := by
        rw [rotQuantumWalk_blochInitState,
          rotQuantumWalk_basisVec_eq_zero_of_abs_gt θ 1 n x 1 hx_abs,
          rotQuantumWalk_basisVec_eq_zero_of_abs_gt θ (-1) n x 1 hx_abs]; simp
      have hr2 : rotQuantumWalk θ (blochInitState R L) n (x, -1) = 0 := by
        rw [rotQuantumWalk_blochInitState,
          rotQuantumWalk_basisVec_eq_zero_of_abs_gt θ 1 n x (-1) hx_abs,
          rotQuantumWalk_basisVec_eq_zero_of_abs_gt θ (-1) n x (-1) hx_abs]; simp
      have hreal : (xiLaw θ (blochInitState R L) (norm_blochInitState hRL) n).real {x} = 0 := by
        rw [xiLaw_real_singleton, hr1, hr2]; simp
      have hfin := measure_ne_top (xiLaw θ (blochInitState R L) (norm_blochInitState hRL) n) {x}
      exact ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right hfin
    · exact measure_empty
  have hIoc_eq : (xiLaw θ (blochInitState R L) (norm_blochInitState hRL) n).real
      {x : ℤ | (n : ℝ) * y₁ < (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) * y} = μn.real (Set.Ioc y₁ y) := by
    rw [map_measureReal_apply hm measurableSet_Ioc]
    congr 1; ext x
    simp [lt_div_iff₀ hn_pos, div_le_iff₀ hn_pos, mul_comm _ (n : ℝ)]
  rw [hIoc_eq, cdf_eq_real, show Set.Iic y = Set.Iic y₁ ∪ Set.Ioc y₁ y from
      (Set.Iic_union_Ioc_eq_Iic hy₁_lt.le).symm,
    measureReal_union hdisj measurableSet_Ioc,
    show μn.real (Set.Iic y₁) = 0 by simp [measureReal_def, hIic0], zero_add]

/-- **Theorem 3.7** (`\label{thm: ballistic_limit_for_rotation}`): for `cos θ ≠ 0`, `sin θ ≠ 0`,
and `‖R‖² + ‖L‖² = 1`, the rescaled quantum walk position `Ξ_n / n` converges in distribution
to `konnoMeasure θ R L`. -/
theorem tendstoInDistribution_ballistic_rotation {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {R L : ℂ} (hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1) :
    let _ : IsProbabilityMeasure (konnoMeasure θ R L) :=
      isProbabilityMeasure_konnoMeasure hcos hsin hRL
    TendstoInDistribution (fun n : ℕ ↦ fun x : ℤ ↦ (x : ℝ) / (n : ℝ)) atTop (id : ℝ → ℝ)
      (xiLaw θ (blochInitState R L) (norm_blochInitState hRL)) (konnoMeasure θ R L) := by
  have _ : IsProbabilityMeasure (konnoMeasure θ R L) :=
    isProbabilityMeasure_konnoMeasure hcos hsin hRL
  refine MeasureTheory.TendstoInDistribution.of_tendsto_cdf
    (fun _ ↦ Measurable.of_discrete.aemeasurable) measurable_id.aemeasurable fun y ↦ ?_
  simpa only [Measure.map_id] using tendsto_cdf_xiLaw_blochInitState hcos hsin hRL y

/-- Bounded continuous test-function convergence equivalent to Theorem 3.7 (`g : ℝ →ᵇ ℝ` / `ℂ`).
-/
theorem tendsto_integral_xiLaw_blochInitState {𝕜 : Type*} [RCLike 𝕜] {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) {R L : ℂ} (hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1)
    (g : ℝ →ᵇ 𝕜) :
    Tendsto (fun n : ℕ ↦
      ∫ x : ℤ, g ((x : ℝ) / (n : ℝ)) ∂xiLaw θ (blochInitState R L) (norm_blochInitState hRL) n)
      atTop (𝓝 (∫ y : ℝ, g y ∂konnoMeasure θ R L)) := by
  have _ : IsProbabilityMeasure (konnoMeasure θ R L) :=
    isProbabilityMeasure_konnoMeasure hcos hsin hRL
  have htd := tendstoInDistribution_ballistic_rotation hcos hsin hRL
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto 𝕜
    (fun _ ↦ Measurable.of_discrete.aemeasurable) measurable_id.aemeasurable).mp htd g

/-- **Theorem 3.7**, arbitrary `HasLaw` random-variable formulation: any sequence `Ξ n ~ xiLaw ...`
satisfies `Ξ_n / n ⇒ Z` for any `Z ~ konnoMeasure θ R L`. -/
theorem tendstoInDistribution_ballistic_rotation_hasLaw {Ω : ℕ → Type*} {Ω' : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0)
    {R L : ℂ} (hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1) {Ξ : ∀ n, Ω n → ℤ}
    (hΞ : ∀ n, HasLaw (Ξ n) (xiLaw θ (blochInitState R L) (norm_blochInitState hRL) n) (P n))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (konnoMeasure θ R L) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (Ξ n ω : ℝ) / (n : ℝ)) atTop Z P P' := by
  have _ : IsProbabilityMeasure (konnoMeasure θ R L) :=
    isProbabilityMeasure_konnoMeasure hcos hsin hRL
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun (n : ℕ) ↦ (Measurable.of_discrete (f := fun x : ℤ ↦ (x : ℝ) / (n : ℝ))).comp_aemeasurable
      (hΞ n).aemeasurable) hZ.aemeasurable).mpr fun g ↦ ?_
  have hlhs : ∀ n : ℕ, (∫ ω, g ((Ξ n ω : ℝ) / (n : ℝ)) ∂P n) =
      ∫ x : ℤ, g ((x : ℝ) / (n : ℝ)) ∂xiLaw θ (blochInitState R L) (norm_blochInitState hRL) n :=
    fun n ↦ by
      have hcont : Continuous (fun x : ℤ ↦ g ((x : ℝ) / (n : ℝ))) :=
        continuous_of_discreteTopology
      exact (hΞ n).integral_comp hcont.aestronglyMeasurable
  have hrhs : (∫ ω, g (Z ω) ∂P') = ∫ y : ℝ, g y ∂konnoMeasure θ R L :=
    hZ.integral_comp g.continuous.aestronglyMeasurable
  rw [hrhs]
  exact (tendsto_integral_xiLaw_blochInitState hcos hsin hRL g).congr fun n ↦ (hlhs n).symm

/-- Degenerate-angle counterexample: at `θ = π` (`sin π = 0`), `rotQuantumWalk π` translates
`basisVec 0 1` deterministically to `(n, 1)`, so `Ξ_n / n` concentrates at `1` (`1 ≠ 0` on
`(1/2, 3/2]`) while `konnoMeasure π = 0`. -/
theorem not_tendstoInDistribution_konnoMeasure_pi :
    ¬ Tendsto (fun n : ℕ ↦
        (xiLaw Real.pi (blochInitState 1 0) (norm_blochInitState (by norm_num)) n).real
          {x : ℤ | (n : ℝ) * (1 / 2 : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) * (3 / 2 : ℝ)})
      atTop (𝓝 ((konnoMeasure Real.pi 1 0).real (Set.Ioc (1 / 2 : ℝ) (3 / 2 : ℝ)))) := by
  have hkonno : konnoMeasure Real.pi 1 0 = 0 := by
    rw [konnoMeasure_def]
    simp [konnoDensity_def, Real.sin_pi]
  have hwalk : ∀ n : ℕ, rotQuantumWalk Real.pi (blochInitState 1 0) n =
      ((-1 : ℂ) ^ n) • basisVec (n : ℤ) 1 := fun n ↦ by
    induction n with
    | zero =>
      ext ⟨x, z⟩
      simp only [rotQuantumWalk_zero, blochInitState_apply, pow_zero, one_smul, Nat.cast_zero,
        basisVec_apply, Prod.mk.injEq]
      by_cases hx : x = 0 <;> rcases unitsInt_cases z with rfl | rfl <;>
        simp [hx, (by decide : (-1 : ℤˣ) ≠ 1)]
    | succ n ih =>
      rw [rotQuantumWalk_succ, ih, map_smul]
      have hnat : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
      ext ⟨x, z⟩
      rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        rotWalkOp_apply, Real.cos_pi, Real.sin_pi, basisVec_apply, basisVec_apply, basisVec_apply]
      rcases unitsInt_cases z with rfl | rfl
      · by_cases hx : x = ((n + 1 : ℕ) : ℤ)
        · subst hx; simp [hnat, pow_succ]
        · have hx' : x ≠ (n : ℤ) + 1 := by omega
          have hx1 : x - 1 ≠ (n : ℤ) := by omega
          simp [hx', hx1]
      · simp [(by decide : (-1 : ℤˣ) ≠ 1)]
  have hev : ∀ᶠ n : ℕ in atTop,
      (xiLaw Real.pi (blochInitState 1 0) (norm_blochInitState (by norm_num)) n).real
        {x : ℤ | (n : ℝ) * (1 / 2 : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) * (3 / 2 : ℝ)} = 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [xiLaw_real_Ioc_eq_sum]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hmem : (n : ℤ) ∈ Finset.Ioc ⌊(n : ℝ) * (1 / 2 : ℝ)⌋ ⌊(n : ℝ) * (3 / 2 : ℝ)⌋ := by
      rw [Finset.mem_Ioc, Int.floor_lt, Int.le_floor]
      push_cast
      exact ⟨by linarith, by linarith⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have hself : ‖rotQuantumWalk Real.pi (blochInitState 1 0) n ((n : ℤ), 1)‖ ^ 2 +
        ‖rotQuantumWalk Real.pi (blochInitState 1 0) n ((n : ℤ), -1)‖ ^ 2 = 1 := by
      simp [hwalk n, show (-1 : ℤˣ) ≠ 1 by decide]
    have hrest : ∑ x ∈ (Finset.Ioc ⌊(n : ℝ) * (1 / 2 : ℝ)⌋ ⌊(n : ℝ) * (3 / 2 : ℝ)⌋).erase (n : ℤ),
        (‖rotQuantumWalk Real.pi (blochInitState 1 0) n (x, 1)‖ ^ 2 +
          ‖rotQuantumWalk Real.pi (blochInitState 1 0) n (x, -1)‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hne : x ≠ (n : ℤ) := (Finset.mem_erase.mp hx).1
        simp [hwalk n, hne]
    rw [hself, hrest, add_zero]
  rw [hkonno]
  simp only [FunLike.coe_zero, Pi.zero_apply, measureReal_def, ENNReal.toReal_zero]
  intro hlim
  have h1 := hlim.congr' hev
  rw [tendsto_const_nhds_iff] at h1
  norm_num at h1

end Papers.arxiv_2510_12038
