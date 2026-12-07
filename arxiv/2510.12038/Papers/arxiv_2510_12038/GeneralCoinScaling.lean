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

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2510_12038.GeneralCoin
public import Papers.arxiv_2510_12038.TelegraphConservation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Hyperbolic Scaling Limit and Dirac PDE System for General Unitary Coins

This file formalizes the continuous-time hyperbolic scaling limit of homogeneous one-dimensional
quantum walks driven by general `2 × 2` unitary coins `exp(i ε η) Z_{e^{i ε B}} exp(i ε λ σ₁)
Z_{e^{i ε A}}`: the continuous-time Feynman expectation `generalQuantumScalingSol`, its spatial
gauge reduction via `twistC0` to `quantumScalingSol`, law-independence across càdlàg Poisson
realizations, the Markov semigroup shift identity, pointwise convergence of the rescaled discrete
walk as `ε → 0⁺`, the coupled Dirac-type quantum transport PDE system with drift/potential phases
`A + B` and `η`, and `L²` norm conservation, all proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.12038».twistC0`: unitary spatial phase twist `u ↦ exp(-i c u) g(u)` on
  `C₀(ℝ, ℂ)` preserving pointwise norms, `ℓ²` lattice-sampling summability, and `C¹` regularity.
* `Papers.«arxiv-2510.12038».generalQuantumScalingSol`,
  `Papers.«arxiv-2510.12038».generalQuantumScalingSol_eq_quantumScalingSol_twistC0`,
  `Papers.«arxiv-2510.12038».generalQuantumScalingSol_eq_of_isCadlagPoissonProcess`,
  `Papers.«arxiv-2510.12038».generalQuantumScalingSol_add`: continuous-time Feynman formula for
  general coins, gauge intertwining with `quantumScalingSol`, law-independence, and semigroup
  shift identity.
* `Papers.«arxiv-2510.12038».tendsto_generalCoin_scaling_limit`: hyperbolic scaling limit as
  `ε → 0⁺` for arbitrary phase parameters `η, B, A : ℝ` and rate `0 < lam`.
* `Papers.«arxiv-2510.12038».hasDerivAt_generalQuantumScalingSol_space`,
  `Papers.«arxiv-2510.12038».hasDerivAt_generalQuantumScalingSol_time`,
  `Papers.«arxiv-2510.12038».hasDerivAt_generalQuantumScalingSol_time_pos`,
  `Papers.«arxiv-2510.12038».hasDerivAt_generalQuantumScalingSol_time_neg`: classical coupled PDE
  system for `C¹` initial profiles.
* `Papers.«arxiv-2510.12038».integral_norm_sq_sum_generalQuantumScalingSol`,
  `Papers.«arxiv-2510.12038».generalQuantumScalingSol_conservation_law`: `L²` norm conservation.

## Source correspondence

Formalizes Theorem 5.4 and Remark 5.5 in Section 5.1 of `arXiv:2510.12038v2`:
* Section 5.1, Theorem (`\label{eqns: general_coin_pde}`, `Section5.tex`, lines 90–115):
  `generalQuantumScalingSol`, `generalQuantumScalingSol_zero`, `generalQuantumScalingSol_add`,
  `tendsto_generalCoin_scaling_limit`, `hasDerivAt_generalQuantumScalingSol_space`,
  `hasDerivAt_generalQuantumScalingSol_time_pos`, `hasDerivAt_generalQuantumScalingSol_time_neg`.
* Section 5.1, Remark (`Section5.tex`, lines 117–119):
  `twistC0`, `generalQuantumScalingSol_eq_quantumScalingSol_twistC0`,
  `generalQuantumScalingSol_zero_params`, `integral_norm_sq_sum_generalQuantumScalingSol`,
  `generalQuantumScalingSol_conservation_law`.

-/

public section

open scoped NNReal ENNReal Nat Topology ZeroAtInfty
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2510_12038

/-! ### Unitary spatial gauge twist on `C₀(ℝ, ℂ)` -/

/-- Unitary spatial phase twist `(twistC0 c g) u = exp(-i c u) g(u)` on `C₀(ℝ, ℂ)`. -/
noncomputable def twistC0 (c : ℝ) (g : C₀(ℝ, ℂ)) : C₀(ℝ, ℂ) where
  toFun u := Complex.exp (-Complex.I * (c : ℂ) * (u : ℂ)) * g u
  continuous_toFun := by fun_prop
  zero_at_infty' := by
    have hnorm : ∀ u : ℝ, ‖Complex.exp (-Complex.I * (c : ℂ) * (u : ℂ)) * g u‖ = ‖g u‖ :=
      fun u ↦ by
        rw [norm_mul, show -Complex.I * (c : ℂ) * (u : ℂ) = Complex.I * ((-c * u : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
      (tendsto_zero_iff_norm_tendsto_zero.mp (ZeroAtInftyContinuousMapClass.zero_at_infty g)).congr
        fun u ↦ (hnorm u).symm

theorem twistC0_def (c : ℝ) (g : C₀(ℝ, ℂ)) :
    (twistC0 c g : ℝ → ℂ) = fun u : ℝ ↦ Complex.exp (-Complex.I * (c : ℂ) * (u : ℂ)) * g u := by
  rfl

@[simp]
theorem twistC0_apply (c : ℝ) (g : C₀(ℝ, ℂ)) (u : ℝ) :
    twistC0 c g u = Complex.exp (-Complex.I * (c : ℂ) * (u : ℂ)) * g u := by rfl

/-- `twistC0 c g` preserves the pointwise norm of `g` everywhere on `ℝ`. -/
theorem norm_twistC0_apply (c : ℝ) (g : C₀(ℝ, ℂ)) (u : ℝ) :
    ‖twistC0 c g u‖ = ‖g u‖ := by
  rw [twistC0_apply, norm_mul,
    show -Complex.I * (c : ℂ) * (u : ℂ) = Complex.I * ((-c * u : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, one_mul]

/-- `twistC0` preserves `ℓ²(ℤ × ℤˣ)` summability of rescaled lattice samplings. -/
theorem memℓp_rescaledInitFun_twistC0 (c : ℝ) {f : ℤˣ → C₀(ℝ, ℂ)} {ε : ℝ}
    (hf : Memℓp (rescaledInitFun f ε) 2) :
    Memℓp (rescaledInitFun (fun w ↦ twistC0 c (f w)) ε) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hf ⊢
  exact hf.congr fun p ↦ by rw [rescaledInitFun_def, rescaledInitFun_def, norm_twistC0_apply]

/-- `twistC0 c` preserves `C¹` regularity on `ℝ`. -/
theorem contDiff_twistC0 (c : ℝ) {g : C₀(ℝ, ℂ)} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (twistC0 c g) := by
  change ContDiff ℝ 1 (fun u : ℝ ↦ Complex.exp (-Complex.I * (c : ℂ) * (u : ℂ)) * g u)
  have hexp : ContDiff ℝ 1 (fun u : ℝ ↦ Complex.exp (-Complex.I * (c : ℂ) * (u : ℂ))) := by
    have hlin : ContDiff ℝ 1 (fun u : ℝ ↦ (-Complex.I * (c : ℂ)) * (u : ℂ)) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    simpa only [Function.comp_def, mul_assoc] using Complex.contDiff_exp.comp hlin
  exact hexp.mul hg

/-! ### Continuous-time Feynman expectation, gauge reduction, and semigroup shift -/

/-- Continuous-time Feynman expectation for general unitary coins:
`ψ(t, y, z, η, B, A, λ) = exp(i t η + t λ) 𝔼[i^{N_t} exp(i (A + B) z T_t) f(y - z T_t, Z_t)]`. -/
noncomputable def generalQuantumScalingSol {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℝ≥0 → Ω → ℕ) (η B A : ℝ) (lam : ℝ≥0) (f : ℤˣ → C₀(ℝ, ℂ))
    (t : ℝ≥0) (y : ℝ) (z : ℤˣ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * (η : ℂ) + (t : ℂ) * (lam : ℂ)) *
    ∫ ω, Complex.I ^ (N t ω) *
      Complex.exp (Complex.I * ((A + B : ℝ) : ℂ) * ((z : ℤ) : ℂ) * (telegraphProcess N t ω : ℂ)) *
      f (maDirContinuous N z t ω) (telegraphPos N y z t ω) ∂P

theorem generalQuantumScalingSol_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℝ≥0 → Ω → ℕ) (η B A : ℝ) (lam : ℝ≥0) (f : ℤˣ → C₀(ℝ, ℂ))
    (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    generalQuantumScalingSol P N η B A lam f t y z =
      Complex.exp (Complex.I * (t : ℂ) * (η : ℂ) + (t : ℂ) * (lam : ℂ)) *
        ∫ ω, Complex.I ^ (N t ω) *
          Complex.exp (Complex.I * ((A + B : ℝ) : ℂ) * ((z : ℤ) : ℂ) *
            (telegraphProcess N t ω : ℂ)) *
          f (maDirContinuous N z t ω) (telegraphPos N y z t ω) ∂P := by
  rfl

private lemma generalIntegrand_eq_twistC0 {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (B A : ℝ)
    (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) (ω : Ω) :
    Complex.I ^ (N t ω) *
        Complex.exp (Complex.I * ((A + B : ℝ) : ℂ) * ((z : ℤ) : ℂ) *
          (telegraphProcess N t ω : ℂ)) *
        f (maDirContinuous N z t ω) (telegraphPos N y z t ω) =
      Complex.exp (Complex.I * ((A + B : ℝ) : ℂ) * (y : ℂ)) *
        (Complex.I ^ (N t ω) *
          twistC0 (A + B) (f (maDirContinuous N z t ω)) (telegraphPos N y z t ω)) := by
  rw [twistC0_apply]
  have hexp : Complex.exp (Complex.I * ((A + B : ℝ) : ℂ) * ((z : ℤ) : ℂ) *
        (telegraphProcess N t ω : ℂ)) =
      Complex.exp (Complex.I * ((A + B : ℝ) : ℂ) * (y : ℂ)) *
        Complex.exp (-Complex.I * ((A + B : ℝ) : ℂ) * (telegraphPos N y z t ω : ℂ)) := by
    rw [← Complex.exp_add, telegraphPos_def]
    congr 1; push_cast; ring
  rw [hexp]; ring

/-- Exact continuous-time gauge reduction relating `generalQuantumScalingSol` to
`quantumScalingSol` applied to the phase-twisted profile `w ↦ twistC0 (A + B) (f w)`. -/
theorem generalQuantumScalingSol_eq_quantumScalingSol_twistC0 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) (η B A : ℝ) (lam : ℝ≥0) (f : ℤˣ → C₀(ℝ, ℂ))
    (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    generalQuantumScalingSol P N η B A lam f t y z =
      Complex.exp (Complex.I * (t : ℂ) * (η : ℂ) + Complex.I * ((A + B : ℝ) : ℂ) * (y : ℂ)) *
        quantumScalingSol P N lam (fun w ↦ twistC0 (A + B) (f w)) t y z := by
  rw [generalQuantumScalingSol_def, quantumScalingSol_def]
  simp_rw [generalIntegrand_eq_twistC0 N B A f t y z, integral_const_mul]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2; ring

/-- Initial condition `ψ(0, y, z, η, B, A, λ) = f z y` for `generalQuantumScalingSol`. -/
@[simp]
theorem generalQuantumScalingSol_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ} (h0 : ∀ ω, N 0 ω = 0)
    (η B A : ℝ) (lam : ℝ≥0) (f : ℤˣ → C₀(ℝ, ℂ)) (y : ℝ) (z : ℤˣ) :
    generalQuantumScalingSol P N η B A lam f 0 y z = f z y := by
  rw [generalQuantumScalingSol_eq_quantumScalingSol_twistC0, quantumScalingSol_zero P h0,
    twistC0_apply, ← mul_assoc, ← Complex.exp_add]
  have hzero : Complex.I * (0 : ℂ) * (η : ℂ) + Complex.I * ((A + B : ℝ) : ℂ) * (y : ℂ) +
      -Complex.I * ((A + B : ℝ) : ℂ) * (y : ℂ) = 0 := by ring
  rw [NNReal.coe_zero, Complex.ofReal_zero, hzero, Complex.exp_zero, one_mul]

/-- Specializing `(η, B, A) = (0, 0, 0)` recovers `quantumScalingSol`. -/
@[simp]
theorem generalQuantumScalingSol_zero_params {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℝ≥0 → Ω → ℕ) (lam : ℝ≥0) (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    generalQuantumScalingSol P N 0 0 0 lam f t y z = quantumScalingSol P N lam f t y z := by
  simp [generalQuantumScalingSol_def, quantumScalingSol_def]

/-- Bochner integrability of the Feynman integrand in `generalQuantumScalingSol`. -/
theorem integrable_generalQuantumScalingIntegrand {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (B A : ℝ) (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    Integrable (fun ω ↦ Complex.I ^ (N t ω) *
      Complex.exp (Complex.I * ((A + B : ℝ) : ℂ) * ((z : ℤ) : ℂ) * (telegraphProcess N t ω : ℂ)) *
      f (maDirContinuous N z t ω) (telegraphPos N y z t ω)) P := by
  simp_rw [generalIntegrand_eq_twistC0 N B A f t y z]
  exact (integrable_quantumScalingIntegrand hN (fun w ↦ twistC0 (A + B) (f w)) t y z).const_mul _

/-- Law-independence of `generalQuantumScalingSol` across any two càdlàg rate-`lam` Poisson
processes. -/
theorem generalQuantumScalingSol_eq_of_isCadlagPoissonProcess
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {N₁ : ℝ≥0 → Ω₁ → ℕ} {N₂ : ℝ≥0 → Ω₂ → ℕ} {lam : ℝ≥0}
    (hN₁ : IsCadlagPoissonProcess P₁ N₁ lam) (hN₂ : IsCadlagPoissonProcess P₂ N₂ lam)
    (η B A : ℝ) (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    generalQuantumScalingSol P₁ N₁ η B A lam f t y z =
      generalQuantumScalingSol P₂ N₂ η B A lam f t y z := by
  rw [generalQuantumScalingSol_eq_quantumScalingSol_twistC0,
    generalQuantumScalingSol_eq_quantumScalingSol_twistC0,
    quantumScalingSol_eq_of_isCadlagPoissonProcess hN₁ hN₂]

/-- Continuous-time Markov semigroup shift identity for `generalQuantumScalingSol`:
`ψ(t + h, y, z) = exp(h λ + i h η) 𝔼[i^{N_h} exp(i (A + B) z T_h) ψ(t, y - z T_h, Z_h)]`. -/
theorem generalQuantumScalingSol_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (η B A : ℝ) (f : ℤˣ → C₀(ℝ, ℂ)) (t h : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    generalQuantumScalingSol P N η B A lam f (t + h) y z =
      Complex.exp ((h : ℂ) * (lam : ℂ) + Complex.I * (h : ℂ) * (η : ℂ)) *
        ∫ ω, Complex.I ^ (N h ω) *
          Complex.exp (Complex.I * ((A + B : ℝ) : ℂ) * ((z : ℤ) : ℂ) *
            (telegraphProcess N h ω : ℂ)) *
          generalQuantumScalingSol P N η B A lam f t (telegraphPos N y z h ω)
            (maDirContinuous N z h ω) ∂P := by
  let fT : ℤˣ → C₀(ℝ, ℂ) := fun w ↦ twistC0 (A + B) (f w)
  rw [generalQuantumScalingSol_eq_quantumScalingSol_twistC0,
    quantumScalingSol_add hN fT t h y z]
  have hpoint : ∀ ω : Ω,
      Complex.I ^ (N h ω) *
        Complex.exp (Complex.I * ((A + B : ℝ) : ℂ) * ((z : ℤ) : ℂ) *
          (telegraphProcess N h ω : ℂ)) *
        generalQuantumScalingSol P N η B A lam f t (telegraphPos N y z h ω)
          (maDirContinuous N z h ω) =
      Complex.exp (Complex.I * (t : ℂ) * (η : ℂ) + Complex.I * ((A + B : ℝ) : ℂ) * (y : ℂ)) *
        (Complex.I ^ (N h ω) *
          quantumScalingSol P N lam fT t (telegraphPos N y z h ω)
            (maDirContinuous N z h ω)) := fun ω ↦ by
    rw [generalQuantumScalingSol_eq_quantumScalingSol_twistC0]
    have hexp : Complex.exp (Complex.I * ((A + B : ℝ) : ℂ) * ((z : ℤ) : ℂ) *
          (telegraphProcess N h ω : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * (η : ℂ) +
          Complex.I * ((A + B : ℝ) : ℂ) * (telegraphPos N y z h ω : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ) * (η : ℂ) +
          Complex.I * ((A + B : ℝ) : ℂ) * (y : ℂ)) := by
      rw [← Complex.exp_add, telegraphPos_def]
      congr 1; push_cast; ring
    calc Complex.I ^ (N h ω) *
          Complex.exp (Complex.I * ((A + B : ℝ) : ℂ) * ((z : ℤ) : ℂ) *
            (telegraphProcess N h ω : ℂ)) *
          (Complex.exp (Complex.I * (t : ℂ) * (η : ℂ) +
              Complex.I * ((A + B : ℝ) : ℂ) * (telegraphPos N y z h ω : ℂ)) *
            quantumScalingSol P N lam fT t (telegraphPos N y z h ω) (maDirContinuous N z h ω))
      _ = (Complex.exp (Complex.I * ((A + B : ℝ) : ℂ) * ((z : ℤ) : ℂ) *
              (telegraphProcess N h ω : ℂ)) *
            Complex.exp (Complex.I * (t : ℂ) * (η : ℂ) +
              Complex.I * ((A + B : ℝ) : ℂ) * (telegraphPos N y z h ω : ℂ))) *
          (Complex.I ^ (N h ω) *
            quantumScalingSol P N lam fT t (telegraphPos N y z h ω)
              (maDirContinuous N z h ω)) := by ring
      _ = _ := by rw [hexp]
  simp_rw [hpoint, integral_const_mul]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2; push_cast; ring

/-! ### Hyperbolic scaling limit for general unitary coins -/

private lemma complex_exp_zpow (w : ℂ) (m : ℤ) :
    (Complex.exp w) ^ m = Complex.exp ((m : ℂ) * w) := by
  cases m with
  | ofNat k => simp [Complex.exp_nat_mul]
  | negSucc k =>
    rw [zpow_negSucc, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1; push_cast; ring

private lemma rotQuantumWalk_linear (θ : ℝ) (c₁ c₂ : ℂ) (ψ₁ ψ₂ : StateSpace) (n : ℕ) :
    rotQuantumWalk θ (c₁ • ψ₁ + c₂ • ψ₂) n =
      c₁ • rotQuantumWalk θ ψ₁ n + c₂ • rotQuantumWalk θ ψ₂ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rotQuantumWalk_succ, ih, map_add, map_smul, map_smul, ← rotQuantumWalk_succ,
      ← rotQuantumWalk_succ]

private noncomputable def projChiralityC0 (w₀ : ℤˣ) (g : ℤˣ → C₀(ℝ, ℂ)) : ℤˣ → C₀(ℝ, ℂ) :=
  fun w ↦ if w = w₀ then g w₀ else 0

private lemma memℓp_rescaledInitFun_projChiralityC0 (w₀ : ℤˣ) {g : ℤˣ → C₀(ℝ, ℂ)} {ε : ℝ}
    (hg : Memℓp (rescaledInitFun g ε) 2) :
    Memℓp (rescaledInitFun (projChiralityC0 w₀ g) ε) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hg ⊢
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hg ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun p ↦ ?_) hg
  rw [rescaledInitFun_def, rescaledInitFun_def]
  dsimp only [projChiralityC0]
  split_ifs with hw
  · subst hw; exact le_rfl
  · simp

private lemma tendsto_natFloor_div_mul {t : ℝ≥0} :
    Tendsto (fun ε : ℝ ↦ (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε) (𝓝[>] 0) (𝓝 (t : ℝ)) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε_pos, hε_lt⟩
  have hle : (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε ≤ (t : ℝ) :=
    (le_div_iff₀ hε_pos).mp (Nat.floor_le (div_nonneg (NNReal.coe_nonneg t) hε_pos.le))
  have hgt : (t : ℝ) - ε < (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε := by
    have hm := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((t : ℝ) / ε)) hε_pos
    rw [add_mul, div_mul_cancel₀ _ hε_pos.ne', one_mul] at hm; linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_intFloor_div_mul (y : ℝ) :
    Tendsto (fun ε : ℝ ↦ (⌊y / ε⌋ : ℝ) * ε) (𝓝[>] 0) (𝓝 y) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε_pos, hε_lt⟩
  have hle : (⌊y / ε⌋ : ℝ) * ε ≤ y :=
    (le_div_iff₀ hε_pos).mp (Int.floor_le (y / ε))
  have hgt : y - ε < (⌊y / ε⌋ : ℝ) * ε := by
    have hm := mul_lt_mul_of_pos_right (Int.sub_one_lt_floor (y / ε)) hε_pos
    rw [sub_mul, div_mul_cancel₀ _ hε_pos.ne', one_mul] at hm; linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Hyperbolic scaling limit for general unitary coins: as `ε → 0⁺`, the rescaled `⌊t / ε⌋₊`-step
state of `generalQuantumWalk (ε * η) _ _ (ε * lam)` evaluated at `(⌊y / ε⌋, z)` converges pointwise
to `generalQuantumScalingSol P N η B A lam f t y z`. -/
theorem tendsto_generalCoin_scaling_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hlam : 0 < lam) (hN : IsCadlagPoissonProcess P N lam)
    (η B A : ℝ) (f : ℤˣ → C₀(ℝ, ℂ))
    (hf : ∀ ε, 0 < ε → Memℓp (rescaledInitFun f ε) 2)
    (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then
        generalQuantumWalk (ε * η) (Complex.norm_exp_I_mul_ofReal (ε * B))
          (Complex.norm_exp_I_mul_ofReal (ε * A)) (ε * (lam : ℝ))
          (rescaledInitState f ε (hf ε hε)) ⌊(t : ℝ) / ε⌋₊ (⌊y / ε⌋, z) else 0)
      (𝓝[>] 0) (𝓝 (generalQuantumScalingSol P N η B A lam f t y z)) := by
  have _ := hN.isProbabilityMeasure
  let fT : ℤˣ → C₀(ℝ, ℂ) := fun w ↦ twistC0 (A + B) (f w)
  let f₁ : ℤˣ → C₀(ℝ, ℂ) := projChiralityC0 1 fT
  let f₂ : ℤˣ → C₀(ℝ, ℂ) := projChiralityC0 (-1) fT
  have hfT_ℓ2 : ∀ ε, 0 < ε → Memℓp (rescaledInitFun fT ε) 2 :=
    fun ε hε ↦ memℓp_rescaledInitFun_twistC0 (A + B) (hf ε hε)
  have hf₁_ℓ2 : ∀ ε, 0 < ε → Memℓp (rescaledInitFun f₁ ε) 2 :=
    fun ε hε ↦ memℓp_rescaledInitFun_projChiralityC0 1 (hfT_ℓ2 ε hε)
  have hf₂_ℓ2 : ∀ ε, 0 < ε → Memℓp (rescaledInitFun f₂ ε) 2 :=
    fun ε hε ↦ memℓp_rescaledInitFun_projChiralityC0 (-1) (hfT_ℓ2 ε hε)
  let W₁ : ℝ → ℂ := fun ε ↦ if hε : 0 < ε then
    rotQuantumWalk (ε * (lam : ℝ)) (rescaledInitState f₁ ε (hf₁_ℓ2 ε hε))
      ⌊(t : ℝ) / ε⌋₊ (⌊y / ε⌋, z) else 0
  let W₂ : ℝ → ℂ := fun ε ↦ if hε : 0 < ε then
    rotQuantumWalk (ε * (lam : ℝ)) (rescaledInitState f₂ ε (hf₂_ℓ2 ε hε))
      ⌊(t : ℝ) / ε⌋₊ (⌊y / ε⌋, z) else 0
  have hdecomp : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (if hε : 0 < ε then
        generalQuantumWalk (ε * η) (Complex.norm_exp_I_mul_ofReal (ε * B))
          (Complex.norm_exp_I_mul_ofReal (ε * A)) (ε * (lam : ℝ))
          (rescaledInitState f ε (hf ε hε)) ⌊(t : ℝ) / ε⌋₊ (⌊y / ε⌋, z) else 0) =
      Complex.exp (Complex.I * (((⌊(t : ℝ) / ε⌋₊ : ℝ) * ε * η : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((A + B) * ((⌊y / ε⌋ : ℝ) * ε) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((-((z : ℤ) : ℝ) * (ε * A) : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((ε * A : ℝ) : ℂ)) * W₁ ε +
          Complex.exp (Complex.I * ((-(ε * A) : ℝ) : ℂ)) * W₂ ε) := by
    filter_upwards [@self_mem_nhdsWithin _ _ (0 : ℝ) (Ioi 0)] with ε hε_mem
    have hε : 0 < ε := mem_Ioi.mp hε_mem
    simp only [hε, ↓reduceDIte, W₁, W₂]
    let β : ℂ := Complex.exp (Complex.I * ((ε * B : ℝ) : ℂ))
    let α : ℂ := Complex.exp (Complex.I * ((ε * A : ℝ) : ℂ))
    have hβ : ‖β‖ = 1 := Complex.norm_exp_I_mul_ofReal (ε * B)
    have hα : ‖α‖ = 1 := Complex.norm_exp_I_mul_ofReal (ε * A)
    rw [generalQuantumWalk_eq_rotQuantumWalk_gaugeTwist]
    have hab : α * β = Complex.exp (Complex.I * ((ε * (A + B) : ℝ) : ℂ)) := by
      dsimp only [α, β]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hg_eq : gaugeTwistState hβ hα (rescaledInitState f ε (hf ε hε)) =
        α • rescaledInitState f₁ ε (hf₁_ℓ2 ε hε) +
          α⁻¹ • rescaledInitState f₂ ε (hf₂_ℓ2 ε hε) := by
      ext ⟨k, w⟩
      simp only [gaugeTwistState_apply, rescaledInitState_apply, lp.coeFn_add, lp.coeFn_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, f₁, f₂, projChiralityC0, fT]
      have hk : (α * β) ^ (-k) =
          Complex.exp (-Complex.I * ((A + B : ℝ) : ℂ) * ((ε * (k : ℝ) : ℝ) : ℂ)) := by
        rw [hab, complex_exp_zpow]; congr 1; push_cast; ring
      rw [hk]
      rcases unitsInt_cases w with rfl | rfl
      · simp only [Units.val_one, zpow_one, ↓reduceIte,
          show (1 : ℤˣ) ≠ -1 by decide, zero_apply, twistC0_apply]
        ring
      · simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one,
          show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, zero_apply, twistC0_apply]
        ring
    rw [hg_eq, rotQuantumWalk_linear]
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : Complex.exp (Complex.I * (⌊(t : ℝ) / ε⌋₊ : ℂ) * ((ε * η : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((⌊(t : ℝ) / ε⌋₊ : ℝ) * ε * η : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    have h2 : (α * β) ^ ⌊y / ε⌋ =
        Complex.exp (Complex.I * (((A + B) * ((⌊y / ε⌋ : ℝ) * ε) : ℝ) : ℂ)) := by
      rw [hab, complex_exp_zpow]; congr 1; push_cast; ring
    have h3 : α ^ (-(z : ℤ)) =
        Complex.exp (Complex.I * ((-((z : ℤ) : ℝ) * (ε * A) : ℝ) : ℂ)) := by
      dsimp only [α]; rw [complex_exp_zpow]; congr 1; push_cast; ring
    have h4 : α⁻¹ = Complex.exp (Complex.I * ((-(ε * A) : ℝ) : ℂ)) := by
      dsimp only [α]; rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [h1, h2, h3, h4]
  refine Tendsto.congr' (hdecomp.mono fun _ h ↦ h.symm) ?_
  have hc_exp : ∀ {g : ℝ → ℝ} {L : ℝ}, Tendsto g (𝓝[>] 0) (𝓝 L) →
      Tendsto (fun ε : ℝ ↦ Complex.exp (Complex.I * ((g ε : ℝ) : ℂ))) (𝓝[>] 0)
        (𝓝 (Complex.exp (Complex.I * (L : ℂ)))) := fun {g} {L} hg ↦ by
    have hc : Continuous (fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ))) := by fun_prop
    exact (hc.tendsto L).comp hg
  have hp₁ := hc_exp ((tendsto_natFloor_div_mul (t := t)).mul_const η)
  have hp₂ := hc_exp (tendsto_const_nhds.mul (tendsto_intFloor_div_mul y) (a := A + B))
  have hp₃ : Tendsto (fun ε : ℝ ↦
      Complex.exp (Complex.I * ((-((z : ℤ) : ℝ) * (ε * A) : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun ε : ℝ ↦ -((z : ℤ) : ℝ) * (ε * A)) := by fun_prop
    simpa using hc_exp ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  have ha₁ : Tendsto (fun ε : ℝ ↦ Complex.exp (Complex.I * ((ε * A : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun ε : ℝ ↦ ε * A) := by fun_prop
    simpa using hc_exp ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  have ha₂ : Tendsto (fun ε : ℝ ↦ Complex.exp (Complex.I * ((-(ε * A) : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun ε : ℝ ↦ -(ε * A)) := by fun_prop
    simpa using hc_exp ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hW₁ : Tendsto W₁ (𝓝[>] 0) (𝓝 (quantumScalingSol P N lam f₁ t y z)) :=
    tendsto_quantum_scaling_limit hlam hN f₁ hf₁_ℓ2 t y z
  have hW₂ : Tendsto W₂ (𝓝[>] 0) (𝓝 (quantumScalingSol P N lam f₂ t y z)) :=
    tendsto_quantum_scaling_limit hlam hN f₂ hf₂_ℓ2 t y z
  have htot := (((hp₁.mul hp₂).mul hp₃).mul ((ha₁.mul hW₁).add (ha₂.mul hW₂)))
  refine htot.congr' (Eventually.of_forall fun _ ↦ rfl) |>.trans ?_
  have hsum_q : quantumScalingSol P N lam f₁ t y z + quantumScalingSol P N lam f₂ t y z =
      quantumScalingSol P N lam fT t y z := by
    simp only [quantumScalingSol_def, ← mul_add]
    congr 1
    rw [← integral_add (integrable_quantumScalingIntegrand hN f₁ t y z)
      (integrable_quantumScalingIntegrand hN f₂ t y z)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [f₁, f₂, projChiralityC0]
    rcases unitsInt_cases (maDirContinuous N z t ω) with hw | hw <;> rw [hw] <;>
      simp [(by decide : (-1 : ℤˣ) ≠ 1)]
  have hlim_eq : Complex.exp (Complex.I * (((t : ℝ) * η : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (((A + B) * y : ℝ) : ℂ)) * 1 *
      (1 * quantumScalingSol P N lam f₁ t y z + 1 * quantumScalingSol P N lam f₂ t y z) =
      generalQuantumScalingSol P N η B A lam f t y z := by
    rw [one_mul, one_mul, mul_one, hsum_q, generalQuantumScalingSol_eq_quantumScalingSol_twistC0,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hlim_eq]

/-! ### Coupled Dirac-type PDE system and `L²` conservation for general coins -/

private lemma hasDerivAt_exp_affine (c₀ c₁ x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (c₀ : ℂ) + Complex.I * (c₁ : ℂ) * (s : ℂ)))
      (Complex.I * (c₁ : ℂ) *
        Complex.exp (Complex.I * (c₀ : ℂ) + Complex.I * (c₁ : ℂ) * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (c₀ : ℂ) + Complex.I * (c₁ : ℂ) * (s : ℂ))
      (0 + Complex.I * (c₁ : ℂ) * Complex.ofRealCLM 1) x :=
    (hasDerivAt_const x _).add ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul _)
  refine ((Complex.hasDerivAt_exp _).comp x hlin).congr_deriv ?_
  simp [mul_comm]

/-- Spatial partial derivative of `generalQuantumScalingSol` for `C¹` initial profiles `f`. -/
theorem hasDerivAt_generalQuantumScalingSol_space {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (η B A : ℝ) {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z))
    (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    HasDerivAt (fun u : ℝ ↦ generalQuantumScalingSol P N η B A lam f t u z)
      (Complex.I * ((A + B : ℝ) : ℂ) * generalQuantumScalingSol P N η B A lam f t y z +
        Complex.exp (Complex.I * (t : ℂ) * (η : ℂ) + Complex.I * ((A + B : ℝ) : ℂ) * (y : ℂ)) *
          deriv (fun u : ℝ ↦
            quantumScalingSol P N lam (fun w ↦ twistC0 (A + B) (f w)) t u z) y) y := by
  have hfT : ∀ w, ContDiff ℝ 1 (twistC0 (A + B) (f w)) := fun w ↦ contDiff_twistC0 (A + B) (hf w)
  have hsp := hasDerivAt_quantumScalingSol_space hN hfT t y z
  have hsp' : HasDerivAt
      (fun u : ℝ ↦ quantumScalingSol P N lam (fun w ↦ twistC0 (A + B) (f w)) t u z)
      (deriv (fun u : ℝ ↦ quantumScalingSol P N lam (fun w ↦ twistC0 (A + B) (f w)) t u z) y) y :=
    by rw [hsp.deriv]; exact hsp
  have hexp : HasDerivAt
      (fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (η : ℂ) +
        Complex.I * ((A + B : ℝ) : ℂ) * (u : ℂ)))
      (Complex.I * ((A + B : ℝ) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (η : ℂ) +
          Complex.I * ((A + B : ℝ) : ℂ) * (y : ℂ))) y := by
    simpa [mul_assoc] using hasDerivAt_exp_affine ((t : ℝ) * η) (A + B) y
  refine ((hexp.mul hsp').congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
  · exact generalQuantumScalingSol_eq_quantumScalingSol_twistC0 P N η B A lam f t u z
  · rw [generalQuantumScalingSol_eq_quantumScalingSol_twistC0]; ring

/-- Unified classical time partial derivative of `generalQuantumScalingSol` for `0 < t` and `C¹`
profiles `f`:
`∂_t ψ(t, y, z) = -z ∂_y ψ(t, y, z) + i λ ψ(t, y, -z) + z i (A + B) ψ(t, y, z) + i η ψ(t, y, z)`.
-/
theorem hasDerivAt_generalQuantumScalingSol_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (η B A : ℝ) {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z))
    {t : ℝ≥0} (ht : 0 < t) (y : ℝ) (z : ℤˣ) :
    HasDerivAt (fun τ : ℝ ↦ generalQuantumScalingSol P N η B A lam f τ.toNNReal y z)
      (-((z : ℤ) : ℂ) * deriv (fun u : ℝ ↦ generalQuantumScalingSol P N η B A lam f t u z) y +
        Complex.I * (lam : ℂ) * generalQuantumScalingSol P N η B A lam f t y (-z) +
        ((z : ℤ) : ℂ) * Complex.I * ((A + B : ℝ) : ℂ) *
          generalQuantumScalingSol P N η B A lam f t y z +
        Complex.I * (η : ℂ) * generalQuantumScalingSol P N η B A lam f t y z) (t : ℝ) := by
  have ht_r : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hfT : ∀ w, ContDiff ℝ 1 (twistC0 (A + B) (f w)) := fun w ↦ contDiff_twistC0 (A + B) (hf w)
  have hqt := hasDerivAt_quantumScalingSol_time hN hfT ht y z
  have hsp := (hasDerivAt_generalQuantumScalingSol_space hN η B A hf t y z).deriv
  have hexp : HasDerivAt
      (fun τ : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ) * (η : ℂ) +
        Complex.I * ((A + B : ℝ) : ℂ) * (y : ℂ)))
      (Complex.I * (η : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (η : ℂ) +
          Complex.I * ((A + B : ℝ) : ℂ) * (y : ℂ))) (t : ℝ) := by
    have hd := hasDerivAt_exp_affine ((A + B) * y) η (t : ℝ)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
    · congr 1; push_cast; ring
    · congr 2; push_cast; ring
  refine ((hexp.mul hqt).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht_r] with τ hτ
    have hτ_nn : ((τ.toNNReal : ℝ≥0) : ℂ) = (τ : ℂ) := by
      rw [Real.coe_toNNReal _ (mem_Ioi.mp hτ).le]
    change generalQuantumScalingSol P N η B A lam f τ.toNNReal y z = _
    rw [generalQuantumScalingSol_eq_quantumScalingSol_twistC0, hτ_nn]
    rfl
  · rw [Real.toNNReal_coe, hsp,
      generalQuantumScalingSol_eq_quantumScalingSol_twistC0 P N η B A lam f t y z,
      generalQuantumScalingSol_eq_quantumScalingSol_twistC0 P N η B A lam f t y (-z)]
    ring

/-- First equation of the general-coin quantum transport PDE system (`z = 1`, `0 < t`):
`∂_t ψ_+ = -∂_y ψ_+ + i λ ψ_- + i (A + B) ψ_+ + i η ψ_+`. -/
theorem hasDerivAt_generalQuantumScalingSol_time_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (η B A : ℝ) {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z))
    {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ generalQuantumScalingSol P N η B A lam f τ.toNNReal y 1)
      (-deriv (fun u : ℝ ↦ generalQuantumScalingSol P N η B A lam f t u 1) y +
        Complex.I * (lam : ℂ) * generalQuantumScalingSol P N η B A lam f t y (-1) +
        Complex.I * ((A + B : ℝ) : ℂ) * generalQuantumScalingSol P N η B A lam f t y 1 +
        Complex.I * (η : ℂ) * generalQuantumScalingSol P N η B A lam f t y 1) (t : ℝ) := by
  simpa using hasDerivAt_generalQuantumScalingSol_time hN η B A hf ht y 1

/-- Second equation of the general-coin quantum transport PDE system (`z = -1`, `0 < t`):
`∂_t ψ_- = ∂_y ψ_- + i λ ψ_+ - i (A + B) ψ_- + i η ψ_-`. -/
theorem hasDerivAt_generalQuantumScalingSol_time_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (η B A : ℝ) {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z))
    {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ generalQuantumScalingSol P N η B A lam f τ.toNNReal y (-1))
      (deriv (fun u : ℝ ↦ generalQuantumScalingSol P N η B A lam f t u (-1)) y +
        Complex.I * (lam : ℂ) * generalQuantumScalingSol P N η B A lam f t y 1 -
        Complex.I * ((A + B : ℝ) : ℂ) * generalQuantumScalingSol P N η B A lam f t y (-1) +
        Complex.I * (η : ℂ) * generalQuantumScalingSol P N η B A lam f t y (-1)) (t : ℝ) := by
  refine (hasDerivAt_generalQuantumScalingSol_time hN η B A hf ht y (-1)).congr_deriv ?_
  simp; ring

private lemma norm_generalQuantumScalingSol_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℝ≥0 → Ω → ℕ) (η B A : ℝ) (lam : ℝ≥0) (f : ℤˣ → C₀(ℝ, ℂ))
    (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    ‖generalQuantumScalingSol P N η B A lam f t y z‖ =
      ‖quantumScalingSol P N lam (fun w ↦ twistC0 (A + B) (f w)) t y z‖ := by
  rw [generalQuantumScalingSol_eq_quantumScalingSol_twistC0, norm_mul,
    show Complex.I * (t : ℂ) * (η : ℂ) + Complex.I * ((A + B : ℝ) : ℂ) * (y : ℂ) =
      Complex.I * (((t : ℝ) * η + (A + B) * y : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, one_mul]

/-- Exact `L²` norm preservation for `generalQuantumScalingSol` for any square-integrable
`f : ℤˣ → C₀(ℝ, ℂ)`. -/
theorem integral_norm_sq_sum_generalQuantumScalingSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (η B A : ℝ) (f : ℤˣ → C₀(ℝ, ℂ))
    (hf_int : Integrable (fun y : ℝ ↦ ‖f 1 y‖ ^ 2 + ‖f (-1) y‖ ^ 2) volume) (t : ℝ≥0) :
    ∫ y : ℝ, (‖generalQuantumScalingSol P N η B A lam f t y 1‖ ^ 2 +
        ‖generalQuantumScalingSol P N η B A lam f t y (-1)‖ ^ 2) =
      ∫ y : ℝ, (‖f 1 y‖ ^ 2 + ‖f (-1) y‖ ^ 2) := by
  have hfT_int : Integrable (fun y : ℝ ↦
      ‖twistC0 (A + B) (f 1) y‖ ^ 2 + ‖twistC0 (A + B) (f (-1)) y‖ ^ 2) volume :=
    hf_int.congr (Eventually.of_forall fun y ↦ by
      dsimp only; rw [norm_twistC0_apply, norm_twistC0_apply])
  simp_rw [norm_generalQuantumScalingSol_eq]
  rw [integral_norm_sq_sum_quantumScalingSol hN (fun w ↦ twistC0 (A + B) (f w)) hfT_int t]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only; rw [norm_twistC0_apply, norm_twistC0_apply])

/-- Unit probability conservation law for `generalQuantumScalingSol`. -/
theorem generalQuantumScalingSol_conservation_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (η B A : ℝ) (f : ℤˣ → C₀(ℝ, ℂ))
    (hf_norm : ∫ y : ℝ, (‖f 1 y‖ ^ 2 + ‖f (-1) y‖ ^ 2) = 1) (t : ℝ≥0) :
    ∫ y : ℝ, (‖generalQuantumScalingSol P N η B A lam f t y 1‖ ^ 2 +
        ‖generalQuantumScalingSol P N η B A lam f t y (-1)‖ ^ 2) = 1 := by
  have hf_int : Integrable (fun y : ℝ ↦ ‖f 1 y‖ ^ 2 + ‖f (-1) y‖ ^ 2) volume := by
    by_contra hni; rw [integral_undef hni] at hf_norm; norm_num at hf_norm
  rw [integral_norm_sq_sum_generalQuantumScalingSol hN η B A f hf_int t, hf_norm]

end Papers.arxiv_2510_12038
