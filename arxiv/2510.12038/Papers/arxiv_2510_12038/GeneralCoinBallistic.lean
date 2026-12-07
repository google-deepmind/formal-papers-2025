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

public import Papers.arxiv_2510_12038.BallisticLimit
public import Papers.arxiv_2510_12038.GeneralCoin

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Ballistic Weak Limits for General Unitary Coins

This file formalizes the ballistic weak limit for homogeneous quantum walks with general `2 × 2`
unitary coins `exp(i ϕ) Z_β exp(i θ σ₁) Z_α` (`‖β‖ = ‖α‖ = 1`), covering Section 5.1 Corollary
and Remark of `arXiv:2510.12038v2` under standard Lean axioms, together with the verified erratum
counterexample for the stray `a` in `Section5.tex` line 67.

## Main declarations

* `Papers.«arxiv-2510.12038».generalXiLaw`: position marginal law on `ℤ` for `generalQuantumWalk`.
* `Papers.«arxiv-2510.12038».norm_sq_generalQuantumWalk_basisVec_eq`,
  `Papers.«arxiv-2510.12038».generalQuantumWalk_basisVec_cross_eq`: basis-amplitude modulus
  invariance and `α²` cross-term identity (`Section5.tex` lines 73–74).
* `Papers.«arxiv-2510.12038».generalXiLaw_blochInitState_eq`,
  `Papers.«arxiv-2510.12038».generalXiLaw_eq_indep_phi_beta`: exact gauge identity relating
  `generalXiLaw` on `blochInitState R L` to `xiLaw` on `blochInitState (α ^ 2 * R) L`, proving
  invariance under `ϕ` and `β`.
* `Papers.«arxiv-2510.12038».tendsto_generalXiLaw_Ioc`,
  `Papers.«arxiv-2510.12038».tendstoInDistribution_ballistic_generalCoin`,
  `Papers.«arxiv-2510.12038».tendstoInDistribution_ballistic_generalCoin_hasLaw`: ballistic weak
  convergence `Ξ_n / n ⇒ Z` to `konnoMeasure θ (α ^ 2 * R) L`.
* `Papers.«arxiv-2510.12038».integral_generalCoin_cor52_literal_ne_one`: erratum counterexample
  showing the literal density formula in `Section5.tex` line 67 does not integrate to `1`.

## Source correspondence

Formalizes Section 5.1 Corollary & Remark (`Section5.tex` lines 59–85) of `arXiv:2510.12038v2`.
-/

public section

open scoped NNReal ENNReal ComplexConjugate BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.arxiv_2510_12038

/-! ### Position marginal law for general unitary coins -/

/-- Position marginal law `Ξ_n` on `ℤ` at step `n` of `generalQuantumWalk ϕ hβ hα θ` starting
from a unit-norm state `ψ₀`. -/
noncomputable def generalXiLaw (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (θ : ℝ)
    (ψ₀ : StateSpace) (hψ₀ : ‖ψ₀‖ = 1) (n : ℕ) : Measure ℤ :=
  (posPMF (generalQuantumWalk ϕ hβ hα θ ψ₀ n) (by simp [hψ₀])).toMeasure

theorem generalXiLaw_def (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (θ : ℝ)
    (ψ₀ : StateSpace) (hψ₀ : ‖ψ₀‖ = 1) (n : ℕ) :
    generalXiLaw ϕ hβ hα θ ψ₀ hψ₀ n =
      (posPMF (generalQuantumWalk ϕ hβ hα θ ψ₀ n) (by simp [hψ₀])).toMeasure := by rfl

/-- For every step `n`, `generalXiLaw ϕ hβ hα θ ψ₀ hψ₀ n` is a probability measure on `ℤ`. -/
instance instIsProbabilityMeasureGeneralXiLaw (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1)
    (θ : ℝ) (ψ₀ : StateSpace) (hψ₀ : ‖ψ₀‖ = 1) (n : ℕ) :
    IsProbabilityMeasure (generalXiLaw ϕ hβ hα θ ψ₀ hψ₀ n) := by
  rw [generalXiLaw_def]; infer_instance

/-- At site `x : ℤ`, `generalXiLaw` assigns real probability
`‖generalQuantumWalk ϕ hβ hα θ ψ₀ n (x, 1)‖ ^ 2 + ‖generalQuantumWalk ϕ hβ hα θ ψ₀ n (x, -1)‖ ^ 2`.
-/
@[simp]
theorem generalXiLaw_real_singleton (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (θ : ℝ)
    (ψ₀ : StateSpace) (hψ₀ : ‖ψ₀‖ = 1) (n : ℕ) (x : ℤ) :
    (generalXiLaw ϕ hβ hα θ ψ₀ hψ₀ n).real {x} =
      ‖generalQuantumWalk ϕ hβ hα θ ψ₀ n (x, 1)‖ ^ 2 +
        ‖generalQuantumWalk ϕ hβ hα θ ψ₀ n (x, -1)‖ ^ 2 := by
  rw [generalXiLaw_def, posPMF_toMeasure_real_singleton]

/-- Rescaled interval probability `(generalXiLaw ...).real {x | n * y₁ < x ≤ n * y₂}` as a discrete
sum over `Finset.Ioc ⌊n * y₁⌋ ⌊n * y₂⌋`. -/
theorem generalXiLaw_real_Ioc_eq_sum (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (θ : ℝ)
    (ψ₀ : StateSpace) (hψ₀ : ‖ψ₀‖ = 1) (n : ℕ) (y₁ y₂ : ℝ) :
    (generalXiLaw ϕ hβ hα θ ψ₀ hψ₀ n).real
        {x : ℤ | (n : ℝ) * y₁ < (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) * y₂} =
      ∑ x ∈ Finset.Ioc ⌊(n : ℝ) * y₁⌋ ⌊(n : ℝ) * y₂⌋,
        (‖generalQuantumWalk ϕ hβ hα θ ψ₀ n (x, 1)‖ ^ 2 +
          ‖generalQuantumWalk ϕ hβ hα θ ψ₀ n (x, -1)‖ ^ 2) := by
  rw [generalXiLaw_def, posPMF_toMeasure_real_Ioc_eq_sum]

/-- Rescaled interval probability `(generalXiLaw ...).real {x | n * y₁ < x ≤ n * y₂}` expressed
as `(n : ℝ)` times the step-function interval integral over `[⌊n * y₁⌋ / n, ⌊n * y₂⌋ / n]`. -/
theorem generalXiLaw_real_Ioc_eq_intervalIntegral (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1)
    (hα : ‖α‖ = 1) (θ : ℝ) (ψ₀ : StateSpace) (hψ₀ : ‖ψ₀‖ = 1) {n : ℕ} (hn : 1 ≤ n)
    {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    (generalXiLaw ϕ hβ hα θ ψ₀ hψ₀ n).real
        {x : ℤ | (n : ℝ) * y₁ < (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) * y₂} =
      (n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
        (‖generalQuantumWalk ϕ hβ hα θ ψ₀ n (⌈a * (n : ℝ)⌉, 1)‖ ^ 2 +
          ‖generalQuantumWalk ϕ hβ hα θ ψ₀ n (⌈a * (n : ℝ)⌉, -1)‖ ^ 2) := by
  rw [generalXiLaw_real_Ioc_eq_sum, sum_posPMF_Ioc_eq_intervalIntegral _ hn hy]

/-! ### Basis phase relations, gauge reduction on `blochInitState`, and Remark 5.3 -/

private lemma complex_mul_conj_eq_one {u : ℂ} (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]

private lemma norm_exp_I_mul_nat_mul_ofReal (n : ℕ) (ϕ : ℝ) :
    ‖Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ))‖ = 1 := by
  rw [show Complex.I * (n : ℂ) * (ϕ : ℂ) = (((n : ℝ) * ϕ : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I ((n : ℝ) * ϕ)

/-- Modulus-squared invariance for basis-started general-coin walks (`Section5.tex` line 73):
`|ψ_n^{ξ; ϕ; β, α; θ}(x, z)|² = |ψ_n^{ξ; θ}(x, z)|²`. -/
theorem norm_sq_generalQuantumWalk_basisVec_eq (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1)
    (θ : ℝ) (ξ : ℤˣ) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    ‖generalQuantumWalk ϕ hβ hα θ (basisVec 0 ξ) n (x, z)‖ ^ 2 =
      ‖rotQuantumWalk θ (basisVec 0 ξ) n (x, z)‖ ^ 2 := by
  rw [generalQuantumWalk_basisVec_eq, norm_mul, norm_mul, norm_mul,
    norm_exp_I_mul_nat_mul_ofReal, one_mul, norm_zpow, norm_mul, hα, hβ, mul_one, one_zpow,
    one_mul, norm_zpow, hα, one_zpow, one_mul]

/-- Cross-amplitude identity for basis-started general-coin walks (`Section5.tex` line 74):
`ψ_n^{+; ϕ; β, α; θ}(x, z) conj(ψ_n^{-; ϕ; β, α; θ}(x, z)) =
  α² ψ_n^{+; θ}(x, z) conj(ψ_n^{-; θ}(x, z))`. -/
theorem generalQuantumWalk_basisVec_cross_eq (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1)
    (θ : ℝ) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    generalQuantumWalk ϕ hβ hα θ (basisVec 0 1) n (x, z) *
        conj (generalQuantumWalk ϕ hβ hα θ (basisVec 0 (-1)) n (x, z)) =
      α ^ 2 * (rotQuantumWalk θ (basisVec 0 1) n (x, z) *
        conj (rotQuantumWalk θ (basisVec 0 (-1)) n (x, z))) := by
  have ha0 : α ≠ 0 := by intro h; simp [h] at hα
  have hce : Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)) *
      conj (Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ))) = 1 :=
    complex_mul_conj_eq_one (norm_exp_I_mul_nat_mul_ofReal n ϕ)
  have hcab : (α * β) ^ x * conj ((α * β) ^ x) = 1 := by
    refine complex_mul_conj_eq_one ?_
    rw [norm_zpow, norm_mul, hα, hβ, mul_one, one_zpow]
  have hca : conj α = α⁻¹ := eq_inv_of_mul_eq_one_right (complex_mul_conj_eq_one hα)
  have ha_pow : α ^ ((1 : ℤ) - (z : ℤ)) * conj (α ^ ((-1 : ℤ) - (z : ℤ))) = α ^ 2 := by
    rw [map_zpow₀, hca, inv_zpow, ← zpow_neg, ← zpow_add₀ ha0]
    have hexp : ((1 : ℤ) - (z : ℤ)) + -((-1 : ℤ) - (z : ℤ)) = (2 : ℤ) := by ring
    rw [hexp, zpow_two, ← sq]
  rw [generalQuantumWalk_basisVec_eq, generalQuantumWalk_basisVec_eq]
  simp only [Units.val_one, Units.val_neg, map_mul]
  calc
    (Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)) * (α * β) ^ x * α ^ ((1 : ℤ) - (z : ℤ)) *
        rotQuantumWalk θ (basisVec 0 1) n (x, z)) *
      (conj (Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ))) * conj ((α * β) ^ x) *
        conj (α ^ ((-1 : ℤ) - (z : ℤ))) *
        conj (rotQuantumWalk θ (basisVec 0 (-1)) n (x, z)))
      = (Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)) *
            conj (Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)))) *
          ((α * β) ^ x * conj ((α * β) ^ x)) *
          (α ^ ((1 : ℤ) - (z : ℤ)) * conj (α ^ ((-1 : ℤ) - (z : ℤ)))) *
          (rotQuantumWalk θ (basisVec 0 1) n (x, z) *
            conj (rotQuantumWalk θ (basisVec 0 (-1)) n (x, z))) := by ring
    _ = α ^ 2 * (rotQuantumWalk θ (basisVec 0 1) n (x, z) *
          conj (rotQuantumWalk θ (basisVec 0 (-1)) n (x, z))) := by
        rw [hce, hcab, ha_pow, one_mul, one_mul]

private lemma generalQuantumWalk_linear_bloch (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1)
    (θ : ℝ) (R L : ℂ) (ψ₁ ψ₂ : StateSpace) (n : ℕ) :
    generalQuantumWalk ϕ hβ hα θ (R • ψ₁ + L • ψ₂) n =
      R • generalQuantumWalk ϕ hβ hα θ ψ₁ n + L • generalQuantumWalk ϕ hβ hα θ ψ₂ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [generalQuantumWalk_succ, ih, map_add, map_smul, map_smul, ← generalQuantumWalk_succ,
      ← generalQuantumWalk_succ]

/-- Linear superposition formula for `generalQuantumWalk ϕ hβ hα θ (blochInitState R L)`. -/
theorem generalQuantumWalk_blochInitState (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1)
    (θ : ℝ) (R L : ℂ) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    generalQuantumWalk ϕ hβ hα θ (blochInitState R L) n (x, z) =
      R * generalQuantumWalk ϕ hβ hα θ (basisVec 0 1) n (x, z) +
        L * generalQuantumWalk ϕ hβ hα θ (basisVec 0 (-1)) n (x, z) := by
  rw [blochInitState_def, generalQuantumWalk_linear_bloch, lp.coeFn_add, lp.coeFn_smul,
    lp.coeFn_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma norm_sq_mul_sq_add {α R L : ℂ} (hα : ‖α‖ = 1) (hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1) :
    ‖α ^ 2 * R‖ ^ 2 + ‖L‖ ^ 2 = 1 := by
  rw [norm_mul, norm_pow, hα, one_pow, one_mul, hRL]

private lemma norm_generalQuantumWalk_blochInitState_eq (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1)
    (hα : ‖α‖ = 1) (θ : ℝ) (R L : ℂ) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    ‖generalQuantumWalk ϕ hβ hα θ (blochInitState R L) n (x, z)‖ =
      ‖rotQuantumWalk θ (blochInitState (α ^ 2 * R) L) n (x, z)‖ := by
  have ha0 : α ≠ 0 := by intro h; simp [h] at hα
  rw [generalQuantumWalk_blochInitState, rotQuantumWalk_blochInitState,
    generalQuantumWalk_basisVec_eq ϕ hβ hα θ 1 n x z,
    generalQuantumWalk_basisVec_eq ϕ hβ hα θ (-1) n x z]
  have ha_split : α ^ (((1 : ℤˣ) : ℤ) - (z : ℤ)) =
      α ^ 2 * α ^ (((-1 : ℤˣ) : ℤ) - (z : ℤ)) := by
    simp only [Units.val_one, Units.val_neg]
    rw [← zpow_ofNat α 2, ← zpow_add₀ ha0]
    congr 1; ring
  have hexp_eq :
      R * (Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)) * (α * β) ^ x *
          α ^ (((1 : ℤˣ) : ℤ) - (z : ℤ)) * rotQuantumWalk θ (basisVec 0 1) n (x, z)) +
        L * (Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)) * (α * β) ^ x *
          α ^ (((-1 : ℤˣ) : ℤ) - (z : ℤ)) * rotQuantumWalk θ (basisVec 0 (-1)) n (x, z)) =
      (Complex.exp (Complex.I * (n : ℂ) * (ϕ : ℂ)) * (α * β) ^ x *
          α ^ (((-1 : ℤˣ) : ℤ) - (z : ℤ))) *
        ((α ^ 2 * R) * rotQuantumWalk θ (basisVec 0 1) n (x, z) +
          L * rotQuantumWalk θ (basisVec 0 (-1)) n (x, z)) := by
    rw [ha_split]; ring
  rw [hexp_eq, norm_mul, norm_mul, norm_mul, norm_exp_I_mul_nat_mul_ofReal, one_mul,
    norm_zpow, norm_mul, hα, hβ, mul_one, one_zpow, one_mul, norm_zpow, hα, one_zpow, one_mul]

/-- Exact measure equality identifying `generalXiLaw` on `blochInitState R L` with `xiLaw` on
`blochInitState (α ^ 2 * R) L`. -/
theorem generalXiLaw_blochInitState_eq (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1)
    (θ : ℝ) {R L : ℂ} (hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1) (n : ℕ) :
    generalXiLaw ϕ hβ hα θ (blochInitState R L) (norm_blochInitState hRL) n =
      xiLaw θ (blochInitState (α ^ 2 * R) L)
        (norm_blochInitState (by rw [norm_mul, norm_pow, hα, one_pow, one_mul, hRL])) n := by
  rw [generalXiLaw_def, xiLaw_def]
  congr 1
  ext x
  simp only [posPMF_apply, norm_generalQuantumWalk_blochInitState_eq]

/-- **Remark 5.3**: for a localized Bloch initial state `blochInitState R L`, the finite-step
position law `generalXiLaw` is completely independent of `ϕ` and `β`. -/
theorem generalXiLaw_eq_indep_phi_beta (ϕ₁ ϕ₂ : ℝ) {β₁ β₂ α : ℂ}
    (hβ₁ : ‖β₁‖ = 1) (hβ₂ : ‖β₂‖ = 1) (hα : ‖α‖ = 1) (θ : ℝ) {R L : ℂ}
    (hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1) (n : ℕ) :
    generalXiLaw ϕ₁ hβ₁ hα θ (blochInitState R L) (norm_blochInitState hRL) n =
      generalXiLaw ϕ₂ hβ₂ hα θ (blochInitState R L) (norm_blochInitState hRL) n := by
  rw [generalXiLaw_blochInitState_eq ϕ₁ hβ₁ hα θ hRL n,
    generalXiLaw_blochInitState_eq ϕ₂ hβ₂ hα θ hRL n]

/-- Expanding `konnoWeight θ (α ^ 2 * R) L a` into `1 + a * (‖R‖² - ‖L‖² + 2 tan θ Im(α² R L̄))`.
-/
theorem konnoWeight_mul_sq_left {α : ℂ} (hα : ‖α‖ = 1) (θ : ℝ) (R L : ℂ) (a : ℝ) :
    konnoWeight θ (α ^ 2 * R) L a =
      1 + a * (‖R‖ ^ 2 - ‖L‖ ^ 2 + 2 * Real.tan θ * (α ^ 2 * R * conj L).im) := by
  rw [konnoWeight_def, norm_mul, norm_pow, hα, one_pow, one_mul]
  ring_nf

/-! ### Corollary 5.2: ballistic weak limit for general unitary coins -/

/-- Rescaled interval probability limit for general unitary coins (`Section5.tex` line 78):
`lim_{n → ∞} P(n y₁ < Ξ_n ≤ n y₂) =`
`∫_{y₁}^{y₂} f_K(a; θ) {1 + a (|R|² - |L|² + 2 tan θ Im(α² R L̄))} da`. -/
theorem tendsto_generalXiLaw_Ioc (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1)
    {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) {R L : ℂ}
    (hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1) {y₁ y₂ : ℝ} (hy : y₁ < y₂) :
    Tendsto (fun n : ℕ ↦
      (generalXiLaw ϕ hβ hα θ (blochInitState R L) (norm_blochInitState hRL) n).real
        {x : ℤ | (n : ℝ) * y₁ < (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) * y₂})
      atTop
      (𝓝 (∫ a in y₁..y₂,
        konnoDensity θ a *
          (1 + a * (‖R‖ ^ 2 - ‖L‖ ^ 2 + 2 * Real.tan θ * (α ^ 2 * R * conj L).im)))) := by
  have hlim := tendsto_xiLaw_blochInitState_Ioc hcos hsin (norm_sq_mul_sq_add hα hRL) hy
  rw [konnoMeasure_real_Ioc hcos hsin (norm_sq_mul_sq_add hα hRL) hy.le] at hlim
  have heq_int : (∫ a in y₁..y₂, konnoDensity θ a * konnoWeight θ (α ^ 2 * R) L a) =
      ∫ a in y₁..y₂, konnoDensity θ a *
        (1 + a * (‖R‖ ^ 2 - ‖L‖ ^ 2 + 2 * Real.tan θ * (α ^ 2 * R * conj L).im)) :=
    intervalIntegral.integral_congr fun a _ ↦ by rw [konnoWeight_mul_sq_left hα]
  rw [heq_int] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [generalXiLaw_blochInitState_eq ϕ hβ hα θ hRL n]

/-- Pointwise CDF convergence for general unitary coins (`Ξ_n / n → konnoMeasure θ (α ^ 2 * R) L`).
-/
theorem tendsto_cdf_generalXiLaw (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1)
    {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) {R L : ℂ}
    (hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1) (y : ℝ) :
    Tendsto (fun n : ℕ ↦
      cdf ((generalXiLaw ϕ hβ hα θ (blochInitState R L) (norm_blochInitState hRL) n).map
        (fun x : ℤ ↦ (x : ℝ) / (n : ℝ))) y)
      atTop (𝓝 (cdf (konnoMeasure θ (α ^ 2 * R) L) y)) := by
  have hlim := tendsto_cdf_xiLaw_blochInitState hcos hsin (norm_sq_mul_sq_add hα hRL) y
  refine hlim.congr fun n ↦ ?_
  rw [generalXiLaw_blochInitState_eq ϕ hβ hα θ hRL n]

/-- **Section 5.1 Corollary**: for `cos θ ≠ 0`, `sin θ ≠ 0`, `‖β‖ = ‖α‖ = 1`, and
`‖R‖² + ‖L‖² = 1`, the rescaled position `Ξ_n / n` of the general-coin quantum walk converges in
distribution to `konnoMeasure θ (α ^ 2 * R) L`, whose density is
`f_K(a; θ) (1 + a (‖R‖² - ‖L‖² + 2 tan θ Im(α² R conj L)))` and does not depend on `ϕ` or `β`. -/
theorem tendstoInDistribution_ballistic_generalCoin (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1)
    (hα : ‖α‖ = 1) {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) {R L : ℂ}
    (hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1) :
    let _ : IsProbabilityMeasure (konnoMeasure θ (α ^ 2 * R) L) :=
      isProbabilityMeasure_konnoMeasure hcos hsin
        (by rw [norm_mul, norm_pow, hα, one_pow, one_mul, hRL])
    TendstoInDistribution (fun n : ℕ ↦ fun x : ℤ ↦ (x : ℝ) / (n : ℝ)) atTop (id : ℝ → ℝ)
      (generalXiLaw ϕ hβ hα θ (blochInitState R L) (norm_blochInitState hRL))
      (konnoMeasure θ (α ^ 2 * R) L) := by
  have _ : IsProbabilityMeasure (konnoMeasure θ (α ^ 2 * R) L) :=
    isProbabilityMeasure_konnoMeasure hcos hsin (norm_sq_mul_sq_add hα hRL)
  refine MeasureTheory.TendstoInDistribution.of_tendsto_cdf
    (fun _ ↦ Measurable.of_discrete.aemeasurable) measurable_id.aemeasurable fun y ↦ ?_
  simpa only [Measure.map_id] using tendsto_cdf_generalXiLaw ϕ hβ hα hcos hsin hRL y

/-- Bounded continuous test-function convergence equivalent to the Section 5.1 Corollary. -/
theorem tendsto_integral_generalXiLaw {𝕜 : Type*} [RCLike 𝕜] (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1)
    (hα : ‖α‖ = 1) {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) {R L : ℂ}
    (hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1) (g : ℝ →ᵇ 𝕜) :
    Tendsto (fun n : ℕ ↦
      ∫ x : ℤ, g ((x : ℝ) / (n : ℝ))
        ∂generalXiLaw ϕ hβ hα θ (blochInitState R L) (norm_blochInitState hRL) n)
      atTop (𝓝 (∫ y : ℝ, g y ∂konnoMeasure θ (α ^ 2 * R) L)) := by
  have _ : IsProbabilityMeasure (konnoMeasure θ (α ^ 2 * R) L) :=
    isProbabilityMeasure_konnoMeasure hcos hsin (norm_sq_mul_sq_add hα hRL)
  have htd := tendstoInDistribution_ballistic_generalCoin ϕ hβ hα hcos hsin hRL
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto 𝕜
    (fun _ ↦ Measurable.of_discrete.aemeasurable) measurable_id.aemeasurable).mp htd g

/-- **Section 5.1 Corollary**, arbitrary `HasLaw` random-variable formulation: any sequence
`Ξ n ~ generalXiLaw ϕ hβ hα θ (blochInitState R L) ... n` satisfies `Ξ_n / n ⇒ Z` for any
`Z ~ konnoMeasure θ (α ^ 2 * R) L`. -/
theorem tendstoInDistribution_ballistic_generalCoin_hasLaw {Ω : ℕ → Type*} {Ω' : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1)
    {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0)
    {R L : ℂ} (hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1) {Ξ : ∀ n, Ω n → ℤ}
    (hΞ : ∀ n, HasLaw (Ξ n)
      (generalXiLaw ϕ hβ hα θ (blochInitState R L) (norm_blochInitState hRL) n) (P n))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (konnoMeasure θ (α ^ 2 * R) L) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (Ξ n ω : ℝ) / (n : ℝ)) atTop Z P P' := by
  have hΞ' : ∀ n, HasLaw (Ξ n)
      (xiLaw θ (blochInitState (α ^ 2 * R) L)
        (norm_blochInitState (norm_sq_mul_sq_add hα hRL)) n) (P n) := fun n ↦ by
    simpa only [generalXiLaw_blochInitState_eq ϕ hβ hα θ hRL n] using hΞ n
  exact tendstoInDistribution_ballistic_rotation_hasLaw hcos hsin
    (norm_sq_mul_sq_add hα hRL) hΞ' hZ

/-! ### Source erratum counterexample (`Section5.tex` line 67) -/

/-- Erratum counterexample for `Section5.tex` line 67: the literal integrand with a stray factor
`a` inside `[|R|² - |L|² + 2 tan θ Im(α² R L̄) a]` reduces at `θ = π / 4`, `α = 1`, `R = 1 / √2`,
`L = -i / √2` to `konnoDensity (π / 4) a * (1 + a²)`, whose total integral over `ℝ` is strictly
greater than `1`. -/
theorem integral_generalCoin_cor52_literal_ne_one :
    let θ : ℝ := Real.pi / 4
    let α : ℂ := 1
    let R : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let L : ℂ := -Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)
    (∫ a : ℝ, konnoDensity θ a *
      (1 + a * (‖R‖ ^ 2 - ‖L‖ ^ 2 + 2 * Real.tan θ * (α ^ 2 * R * conj L).im * a))) ≠ 1 := by
  intro θ α R L
  have hcos : Real.cos θ = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin θ = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hcos_ne : Real.cos θ ≠ 0 := by rw [hcos]; positivity
  have hsin_ne : Real.sin θ ≠ 0 := by rw [hsin]; positivity
  have htan : Real.tan θ = 1 := Real.tan_pi_div_four
  have hRL_diff : ‖R‖ ^ 2 - ‖L‖ ^ 2 = 0 := by
    dsimp only [R, L]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; ring
  have him : (α ^ 2 * R * conj L).im = 1 / 2 := by
    dsimp only [α, R, L]
    have hmul : (1 : ℂ) ^ 2 * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        conj (-Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
        Complex.I * (((1 / Real.sqrt 2 : ℝ) ^ 2 : ℝ) : ℂ) := by
      simp only [one_pow, one_mul, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
      push_cast; ring
    rw [hmul, Complex.I_mul_im, Complex.ofReal_re, one_div, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hfn : (fun a : ℝ ↦ konnoDensity θ a *
      (1 + a * (‖R‖ ^ 2 - ‖L‖ ^ 2 + 2 * Real.tan θ * (α ^ 2 * R * conj L).im * a))) =
      fun a : ℝ ↦ konnoDensity θ a + a ^ 2 * konnoDensity θ a := by
    ext a
    rw [hRL_diff, htan, him]
    ring
  rw [hfn]
  have hint0 : Integrable (konnoDensity θ) volume := integrable_konnoDensity hcos_ne hsin_ne
  have hint2 : Integrable (fun a : ℝ ↦ a ^ 2 * konnoDensity θ a) volume :=
    integrable_konnoDensity_mul_continuousOn hcos_ne hsin_ne
      (g := fun a : ℝ ↦ a ^ 2) (by fun_prop : Continuous _).continuousOn
  rw [integral_add hint0 hint2, integral_konnoDensity_eq_one hcos_ne hsin_ne]
  have hpos2 : 0 < ∫ a : ℝ, a ^ 2 * konnoDensity θ a := by
    have hsplit : ∫ a : ℝ, a ^ 2 * konnoDensity θ a =
        (∫ a in Set.Iic (0 : ℝ), a ^ 2 * konnoDensity θ a) +
          ∫ a in Set.Ioi (0 : ℝ), a ^ 2 * konnoDensity θ a := by
      simpa using (integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint2).symm
    have hnonneg : 0 ≤ ∫ a in Set.Iic (0 : ℝ), a ^ 2 * konnoDensity θ a :=
      setIntegral_nonneg measurableSet_Iic fun a _ ↦
        mul_nonneg (sq_nonneg a) (konnoDensity_nonneg θ a)
    have hpos_oi : 0 < ∫ a in Set.Ioi (0 : ℝ), a ^ 2 * konnoDensity θ a := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have hsub : Set.Ioo (1 / 4 : ℝ) (1 / 2 : ℝ) ⊆
            Function.support (fun a ↦ a ^ 2 * konnoDensity θ a) ∩ Set.Ioi 0 := by
          intro a ha
          have ha0 : 0 < a := by linarith [ha.1]
          have hrt2 : 1 < Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
          have ha_abs : |a| < |Real.cos θ| := by
            rw [hcos, abs_of_pos ha0, abs_of_pos (by positivity)]
            linarith [ha.2, hrt2]
          have h1 : 0 < 1 - a ^ 2 := by
            have : a ^ 2 < (1 / 2 : ℝ) ^ 2 := sq_lt_sq' (by linarith [ha.1]) ha.2
            linarith
          have hsq : 0 < Real.cos θ ^ 2 - a ^ 2 := by
            rw [hcos, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            have : a ^ 2 < (1 / 2 : ℝ) ^ 2 := sq_lt_sq' (by linarith [ha.1]) ha.2
            linarith
          have hk_pos : 0 < konnoDensity θ a := by
            simp only [konnoDensity_def, ha_abs, ↓reduceIte]
            exact div_pos (abs_pos.mpr hsin_ne)
              (mul_pos (mul_pos Real.pi_pos h1) (Real.sqrt_pos.mpr hsq))
          exact ⟨Function.mem_support.mpr (mul_pos (sq_pos_of_pos ha0) hk_pos).ne', ha0⟩
        have hm : 0 < (volume : Measure ℝ) (Set.Ioo (1 / 4 : ℝ) (1 / 2 : ℝ)) := by
          rw [Real.volume_Ioo]; simp; norm_num
        exact hm.trans_le (measure_mono hsub)
      · filter_upwards with a
        exact mul_nonneg (sq_nonneg a) (konnoDensity_nonneg θ a)
      · exact hint2.integrableOn
    linarith
  linarith

end Papers.arxiv_2510_12038
