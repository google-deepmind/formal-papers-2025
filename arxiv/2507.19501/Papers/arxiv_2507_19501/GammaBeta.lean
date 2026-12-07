module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Juan Carlos Cortés, "On the
   dual valued generalized hypergeometric function and its special cases", arXiv:2507.19501
   (v1), https://arxiv.org/abs/2507.19501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19501.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Dual-Valued Gamma and Beta Functions

This module formalizes Sections 4 and 5 (`Dual valued gamma function` and `Dual valued beta
function`) of Dwivedi and Cortés, *On the dual valued generalized hypergeometric function and its
special cases* (`arXiv:2507.19501v1`).

## Main declarations

* `Papers.«arxiv-2507.19501».dualGamma`: the dual-valued Gamma function
  `Γ_d(a₁ + ε a₂) = Γ(a₁) + ε a₂ Γ'(a₁)`.
* `Papers.«arxiv-2507.19501».dualGamma_eq_integral`: Euler integral representation on `0 < a.fst`.
* `Papers.«arxiv-2507.19501».dualGamma_nat_add_one`: positive-integer evaluation in terms of
  factorials, harmonic sums, and `Real.eulerMascheroniConstant`.
* `Papers.«arxiv-2507.19501».dualGamma_add_one`, `Papers.«arxiv-2507.19501».dualGamma_add_nat`:
  recurrence and rising-factorial functional equations for `dualGamma`.
* `Papers.«arxiv-2507.19501».dualAscPochhammer_nat_add_inr`,
  `Papers.«arxiv-2507.19501».dualAscPochhammer_add`,
  `Papers.«arxiv-2507.19501».dualGamma_sub_nat_mul_inv`,
  `Papers.«arxiv-2507.19501».dualAscPochhammer_sub`,
  `Papers.«arxiv-2507.19501».dualAscPochhammer_neg`,
  `Papers.«arxiv-2507.19501».dualDiv_ascPochhammer_half_add_one`: the six dual shifted-factorial
  identities.
* `Papers.«arxiv-2507.19501».integral_one_sub_pow_mul_rpowDual` and
  `Papers.«arxiv-2507.19501».tendsto_dualGammaSeq_dualGamma`: Beta polynomial integral and
  Euler limit formula for `dualGamma`.
* `Papers.«arxiv-2507.19501».dualBeta`: the dual-valued Beta function
  `β_d(a, c) = Γ_d(a) Γ_d(c) / Γ_d(a + c)`.
* `Papers.«arxiv-2507.19501».dualBeta_eq_partial_deriv` and
  `Papers.«arxiv-2507.19501».dualBeta_eq_integral`: partial-derivative expansion and Euler Beta
  integral representation.
* `Papers.«arxiv-2507.19501».dualBeta_add_one_right`,
  `Papers.«arxiv-2507.19501».dualBeta_mul_dualBeta_assoc`,
  `Papers.«arxiv-2507.19501».dualBeta_mul_three`: functional relations for `dualBeta`.

## Source correspondence

* Section 4 (`Dual valued gamma function`, `arXiv:2507.19501v1`):
  - Eqs. (4.1)–(4.5): `dualGamma`,
    `dualGamma_fst_eq_integral`, `dualGamma_snd_eq_integral`, `dualGamma_eq_integral`.
  - Positive-integer evaluations: `dualGamma_nat_add_one`, `dualGamma_nat_add_one_harmonic`,
    `dualGamma_one_add`, `dualGamma_two_add`, `dualGamma_three_add`.
  - Eqs. (4.6)–(4.11):
    `dualGamma_add_one`, `dualGamma_add_nat`, `dualGamma_add_nat_mul_inv`,
    `dualAscPochhammer_fst`, `dualAscPochhammer_snd`, `dualAscPochhammer_add_comm`, and items 1–6.
  - Eqs. (4.12)–(4.15) & Theorem 4.1 (Eq. (4.16)):
    `integral_one_sub_pow_mul_rpowDual`, `tendsto_dualGammaSeq_dualGamma`.
* Section 5 (`Dual valued beta function`, `arXiv:2507.19501v1`):
  - Eqs. (5.1)–(5.4): `dualBeta`, `dualBeta_eq_partial_deriv`,
    `dualBeta_eq_integral`.
  - Theorem 5.1 (items 1–3): `dualBeta_add_one_right`, `dualBeta_mul_dualBeta_assoc`,
    `dualBeta_mul_three`.
-/

public section

namespace Papers.arxiv_2507_19501

open Filter Finset MeasureTheory Polynomial Real Set TrivSqZeroExt
open scoped DualNumber Nat Topology

/-! ### 1. Definition and Integral Representation of `dualGamma` -/

/-- The dual-valued Gamma function `Γ_d(a₁ + ε a₂) = Γ(a₁) + ε a₂ Γ'(a₁)` for
`a₁ ∉ {0, -1, -2, …}`. -/
@[expose] noncomputable def dualGamma (a : DualNumber ℝ) : DualNumber ℝ :=
  inl (Real.Gamma a.fst) + inr (a.snd * deriv Real.Gamma a.fst)

theorem dualGamma_eq_dualLift (a : DualNumber ℝ) : dualGamma a = dualLift Real.Gamma a := rfl

@[simp]
theorem dualGamma_fst (a : DualNumber ℝ) : (dualGamma a).fst = Real.Gamma a.fst := by
  simp [dualGamma]

@[simp]
theorem dualGamma_snd (a : DualNumber ℝ) : (dualGamma a).snd = a.snd * deriv Real.Gamma a.fst := by
  simp [dualGamma]

/-- Non-vanishing of the real part `(dualGamma a).fst` when `a.fst ∉ {0, -1, -2, …}`. -/
theorem dualGamma_fst_ne_zero {a : DualNumber ℝ} (ha : ∀ j : ℕ, a.fst ≠ -(j : ℝ)) :
    (dualGamma a).fst ≠ 0 := by
  rw [dualGamma_fst]
  exact Real.Gamma_ne_zero ha

/-- Non-vanishing of `dualGamma a` when `a.fst ∉ {0, -1, -2, …}`. -/
theorem dualGamma_ne_zero {a : DualNumber ℝ} (ha : ∀ j : ℕ, a.fst ≠ -(j : ℝ)) :
    dualGamma a ≠ 0 := fun h ↦ dualGamma_fst_ne_zero ha (congrArg fst h)

/-- Real-part Euler integral representation of `dualGamma a` for `0 < a.fst`. -/
theorem dualGamma_fst_eq_integral {a : DualNumber ℝ} (ha : 0 < a.fst) :
    (dualGamma a).fst = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (a.fst - 1) := by
  rw [dualGamma_fst, Real.Gamma_eq_integral ha]

/-- Dual-part Euler integral representation of `dualGamma a` for `0 < a.fst`. -/
theorem dualGamma_snd_eq_integral {a : DualNumber ℝ} (ha : 0 < a.fst) :
    (dualGamma a).snd =
      a.snd * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (a.fst - 1) * Real.log t := by
  rw [dualGamma_snd, (Real.hasDerivAt_Gamma_of_pos ha).deriv]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

/-- Combined integral representation of `dualGamma a` for `0 < a.fst`. -/
theorem dualGamma_eq_integral {a : DualNumber ℝ} (ha : 0 < a.fst) :
    dualGamma a =
      inl (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (a.fst - 1)) +
        inr (a.snd * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (a.fst - 1) * Real.log t) := by
  ext <;> simp [dualGamma_fst_eq_integral ha, dualGamma_snd_eq_integral ha]

/-! ### 2. Positive-Integer Evaluations -/

private lemma harmonic_cast_eq_sum_Icc (k : ℕ) :
    (harmonic k : ℝ) = ∑ m ∈ Finset.Icc 1 k, (m : ℝ)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_Icc_succ_top (Nat.succ_pos k)]
    push_cast; rfl

/-- Evaluation of `dualGamma` at `(k + 1) + ε b` for `k : ℕ` in terms of `harmonic k` and
`Real.eulerMascheroniConstant`. -/
theorem dualGamma_nat_add_one_harmonic (k : ℕ) (b : ℝ) :
    dualGamma (inl (k + 1 : ℝ) + inr b) =
      inl (k ! : ℝ) * (1 + inr (b * (-Real.eulerMascheroniConstant + (harmonic k : ℝ)))) := by
  ext
  · simp [Real.Gamma_nat_eq_factorial]
  · simp [Real.deriv_Gamma_nat]; ring

/-- Evaluation of `dualGamma` at `(k + 1) + ε b` for `k : ℕ` using `∑ m ∈ Icc 1 k, (m : ℝ)⁻¹`. -/
theorem dualGamma_nat_add_one (k : ℕ) (b : ℝ) :
    dualGamma (inl (k + 1 : ℝ) + inr b) =
      inl (k ! : ℝ) *
        (1 + inr (b * (-Real.eulerMascheroniConstant + ∑ m ∈ Finset.Icc 1 k, (m : ℝ)⁻¹))) := by
  rw [dualGamma_nat_add_one_harmonic, harmonic_cast_eq_sum_Icc]

/-- Evaluation at `1 + ε b`: `Γ_d(1 + ε b) = 1 - ε b γ`. -/
theorem dualGamma_one_add (b : ℝ) :
    dualGamma (1 + inr b) = 1 - inr (b * Real.eulerMascheroniConstant) := by
  have h1 : deriv Real.Gamma 1 = -Real.eulerMascheroniConstant := by
    simpa using Real.deriv_Gamma_nat 0
  ext <;> simp [Real.Gamma_one, h1]

/-- Evaluation at `2 + ε b`: `Γ_d(2 + ε b) = 1 + ε b (-γ + 1)`. -/
theorem dualGamma_two_add (b : ℝ) :
    dualGamma (2 + inr b) = 1 + inr (b * (-Real.eulerMascheroniConstant + 1)) := by
  have h := dualGamma_nat_add_one_harmonic 1 b
  have h2 : inl ((1 : ℕ) + 1 : ℝ) = (2 : DualNumber ℝ) :=
    TrivSqZeroExt.ext (by norm_num : ((1 : ℕ) + 1 : ℝ) = 2) rfl
  rw [h2] at h; simpa using h

/-- Evaluation at `3 + ε b`: `Γ_d(3 + ε b) = 2! (1 + ε b (-γ + 1 + 1 / 2))`. -/
theorem dualGamma_three_add (b : ℝ) :
    dualGamma (3 + inr b) =
      inl 2 * (1 + inr (b * (-Real.eulerMascheroniConstant + 1 + 2⁻¹))) := by
  have h := dualGamma_nat_add_one_harmonic 2 b
  have h3 : inl ((2 : ℕ) + 1 : ℝ) = (3 : DualNumber ℝ) :=
    TrivSqZeroExt.ext (by norm_num : ((2 : ℕ) + 1 : ℝ) = 3) rfl
  have hh2 : (harmonic 2 : ℝ) = 1 + 2⁻¹ := by
    norm_num [harmonic, Finset.sum_range_succ]
  rw [h3, hh2] at h; simpa [Nat.factorial_two, add_assoc] using h

/-! ### 3. Functional Equations and Dual Shifted Factorials -/

private lemma not_continuousAt_real_Gamma_neg_nat (m : ℕ) :
    ¬ ContinuousAt Real.Gamma (-(m : ℝ)) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, neg_zero]; intro hcont
    have h1 : Tendsto (fun t : ℝ ↦ t * Real.Gamma t) (𝓝[≠] 0) (𝓝 0) := by
      have hm : ContinuousAt (fun t : ℝ ↦ t * Real.Gamma t) 0 :=
        continuous_id.continuousAt.mul hcont
      have hc0 : ContinuousWithinAt (fun t : ℝ ↦ t * Real.Gamma t) {0}ᶜ 0 := hm.continuousWithinAt
      simpa [ContinuousWithinAt, nhdsWithin] using hc0
    have h2 : Tendsto (fun t : ℝ ↦ t * Real.Gamma t) (𝓝[≠] 0) (𝓝 1) := by
      have hd := (Real.differentiableAt_Gamma (s := 1) fun k h ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) k]).continuousAt
      have hd' : ContinuousAt Real.Gamma (0 + (1 : ℝ)) := by simpa using hd
      have hadd : ContinuousAt (fun t : ℝ ↦ t + (1 : ℝ)) 0 :=
        continuousAt_id.add continuousAt_const
      have hc : ContinuousAt (fun t : ℝ ↦ Real.Gamma (t + 1)) 0 :=
        ContinuousAt.comp (f := fun t : ℝ ↦ t + 1) hd' hadd
      have hc' : ContinuousWithinAt (fun t : ℝ ↦ Real.Gamma (t + 1)) {0}ᶜ 0 :=
        hc.continuousWithinAt
      have hc1 : Tendsto (fun t : ℝ ↦ Real.Gamma (t + 1)) (𝓝[≠] 0) (𝓝 1) := by
        simpa [ContinuousWithinAt, nhdsWithin] using hc'
      refine hc1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using Real.Gamma_add_one ht
    exact zero_ne_one (tendsto_nhds_unique h1 h2)
  | succ m ih =>
    intro hcont; apply ih
    have heq : (fun t : ℝ ↦ Real.Gamma (t - 1 + 1)) =ᶠ[𝓝 (-(m : ℝ))] Real.Gamma :=
      Filter.Eventually.of_forall fun t ↦ by simp only [sub_add_cancel]
    have hsub_cont : ContinuousAt (fun t : ℝ ↦ t - (1 : ℝ)) (-(m : ℝ)) :=
      continuousAt_id.sub continuousAt_const
    have hshift : ContinuousAt (fun t : ℝ ↦ Real.Gamma (t - 1)) (-(m : ℝ)) := by
      have hpt : -(m : ℝ) - (1 : ℝ) = -((m + 1 : ℕ) : ℝ) := by push_cast; ring
      have hc1 : ContinuousAt Real.Gamma (-(m : ℝ) - 1) := hpt ▸ hcont
      exact ContinuousAt.comp (f := fun t : ℝ ↦ t - 1) hc1 hsub_cont
    have hne : -(m : ℝ) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hnhds : {t : ℝ | t - 1 ≠ 0} ∈ 𝓝 (-(m : ℝ)) :=
      hsub_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hne)
    exact ((hsub_cont.mul hshift).congr
      (Filter.eventually_of_mem hnhds fun _ ht ↦ (Real.Gamma_add_one ht).symm)).congr heq

private lemma deriv_real_Gamma_add_one {x : ℝ} (hx : x ≠ 0) :
    deriv Real.Gamma (x + 1) = Real.Gamma x + x * deriv Real.Gamma x := by
  by_cases hneg : ∃ m : ℕ, x = -(m : ℝ)
  · obtain ⟨m, rfl⟩ := hneg
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by simpa using hx)
    have hsub : -(m : ℝ) + 1 = -((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hm1]; push_cast; ring
    rw [hsub, Real.Gamma_neg_nat_eq_zero,
      deriv_zero_of_not_differentiableAt
        (mt DifferentiableAt.continuousAt (not_continuousAt_real_Gamma_neg_nat (m - 1))),
      deriv_zero_of_not_differentiableAt
        (mt DifferentiableAt.continuousAt (not_continuousAt_real_Gamma_neg_nat m)),
      zero_add, mul_zero]
  · push Not at hneg
    have hev : (fun y : ℝ ↦ Real.Gamma (y + 1)) =ᶠ[𝓝 x] fun y : ℝ ↦ y * Real.Gamma y :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun _ hy ↦ Real.Gamma_add_one hy
    have hmul : HasDerivAt (fun y : ℝ ↦ y * Real.Gamma y)
        (1 * Real.Gamma x + x * deriv Real.Gamma x) x :=
      (hasDerivAt_id x).mul (Real.differentiableAt_Gamma hneg).hasDerivAt
    rw [← deriv_comp_add_const, hev.deriv_eq, hmul.deriv, one_mul]

/-- Fundamental functional equation `Γ_d(a + 1) = a * Γ_d(a)` when `a.fst ≠ 0`. -/
theorem dualGamma_add_one {a : DualNumber ℝ} (ha : a.fst ≠ 0) :
    dualGamma (a + 1) = a * dualGamma a := by
  ext
  · simp [Real.Gamma_add_one ha]
  · simp only [dualGamma_snd, dual_fst_add, fst_one, dual_snd_add, snd_one, add_zero,
      deriv_real_Gamma_add_one ha, dual_snd_mul, dualGamma_fst]; ring

/-- Iterated functional equation `Γ_d(a + k) = (a)_k * Γ_d(a)` for `k : ℕ`. -/
theorem dualGamma_add_nat {a : DualNumber ℝ} (ha : ∀ j : ℕ, a.fst ≠ -(j : ℝ)) (k : ℕ) :
    dualGamma (a + k) = (ascPochhammer (DualNumber ℝ) k).eval a * dualGamma a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hak : (a + (k : DualNumber ℝ)).fst ≠ 0 := by
      simp only [dual_fst_add, fst_natCast]; exact fun h ↦ ha k (by linarith)
    rw [Nat.cast_succ, ← add_assoc, dualGamma_add_one hak, ih, ascPochhammer_succ_eval]; ring

/-- Quotient form `Γ_d(a + k) * (Γ_d(a))⁻¹ = (a)_k`. -/
theorem dualGamma_add_nat_mul_inv {a : DualNumber ℝ} (ha : ∀ j : ℕ, a.fst ≠ -(j : ℝ)) (k : ℕ) :
    dualGamma (a + k) * (dualGamma a)⁻¹ = (ascPochhammer (DualNumber ℝ) k).eval a := by
  rw [dualGamma_add_nat ha k, mul_assoc, mul_inv_of_fst_ne_zero (dualGamma_fst_ne_zero ha), mul_one]

/-- Real part of the dual shifted factorial `(a)_k`. -/
@[simp]
theorem dualAscPochhammer_fst (k : ℕ) (a : DualNumber ℝ) :
    ((ascPochhammer (DualNumber ℝ) k).eval a).fst = (ascPochhammer ℝ k).eval a.fst := by
  induction k with | zero => simp | succ k ih => simp [ascPochhammer_succ_eval, ih]

/-- Dual part of the dual shifted factorial `(a)_k`. -/
@[simp]
theorem dualAscPochhammer_snd (k : ℕ) (a : DualNumber ℝ) :
    ((ascPochhammer (DualNumber ℝ) k).eval a).snd =
      a.snd * deriv (fun t ↦ (ascPochhammer ℝ k).eval t) a.fst := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (fun t : ℝ ↦ (ascPochhammer ℝ (k + 1)).eval t) =
        fun t : ℝ ↦ (ascPochhammer ℝ k).eval t * (t + (k : ℝ)) :=
      funext fun t ↦ ascPochhammer_succ_eval k t
    have hd2 : HasDerivAt (fun t : ℝ ↦ t + (k : ℝ)) 1 a.fst := by
      simpa using (hasDerivAt_id a.fst).add_const (k : ℝ)
    rw [ascPochhammer_succ_eval, dual_snd_mul, dualAscPochhammer_fst, ih, hstep,
      deriv_fun_mul (ascPochhammer ℝ k).differentiableAt hd2.differentiableAt, hd2.deriv]
    simp only [dual_fst_add, fst_natCast, dual_snd_add, snd_natCast, add_zero, mul_one]; ring

/-- Taylor-lift representation `(a)_k = dualLift (fun t ↦ (t)_k) a`. -/
theorem dualAscPochhammer_eq_dualLift (k : ℕ) (a : DualNumber ℝ) :
    (ascPochhammer (DualNumber ℝ) k).eval a =
      dualLift (fun t ↦ (ascPochhammer ℝ k).eval t) a := by
  ext <;> simp [dualLift_def]

private lemma ascPochhammer_real_nat_eq_factorial_div {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (ascPochhammer ℝ k).eval (m : ℝ) = (((m + k - 1)! / (m - 1)! : ℕ) : ℝ) := by
  have hfac := factorial_mul_ascPochhammer ℝ (m - 1) k
  have hm_eq : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by rw [Nat.cast_sub hm]; push_cast; ring
  have hmk_eq : m - 1 + k = m + k - 1 := by omega
  rw [hm_eq, hmk_eq] at hfac
  have hdvd : (m - 1)! ∣ (m + k - 1)! := by
    rw [← hmk_eq]; exact Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_comm]
  exact hfac

private lemma deriv_ascPochhammer_real_pos {x : ℝ} (hx : 0 < x) (k : ℕ) :
    deriv (fun t ↦ (ascPochhammer ℝ k).eval t) x =
      (ascPochhammer ℝ k).eval x * ∑ j ∈ Finset.range k, (x + j)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (fun t : ℝ ↦ (ascPochhammer ℝ (k + 1)).eval t) =
        fun t : ℝ ↦ (ascPochhammer ℝ k).eval t * (t + (k : ℝ)) :=
      funext fun t ↦ ascPochhammer_succ_eval k t
    have hd2 : HasDerivAt (fun t : ℝ ↦ t + (k : ℝ)) 1 x := by
      simpa using (hasDerivAt_id x).add_const (k : ℝ)
    have hxk : x + (k : ℝ) ≠ 0 := by positivity
    rw [hstep, deriv_fun_mul (ascPochhammer ℝ k).differentiableAt hd2.differentiableAt,
      hd2.deriv, ih, ascPochhammer_succ_eval, Finset.sum_range_succ, mul_one]
    field_simp [hxk]

/-- Shifted-factorial identity (1): evaluation at `m + ε b` for a positive integer `m ≥ 1`. -/
theorem dualAscPochhammer_nat_add_inr {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (b : ℝ) :
    (ascPochhammer (DualNumber ℝ) k).eval (inl (m : ℝ) + inr b) =
      inl (((m + k - 1)! / (m - 1)! : ℕ) : ℝ) +
        inr (b * deriv (fun t ↦ (ascPochhammer ℝ k).eval t) m) := by
  ext <;> simp [ascPochhammer_real_nat_eq_factorial_div hm k]

/-- Explicit harmonic-sum form of shifted-factorial identity (1) at `m + ε b` (`m ≥ 1`). -/
theorem dualAscPochhammer_nat_add_inr_harmonic {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (b : ℝ) :
    (ascPochhammer (DualNumber ℝ) k).eval (inl (m : ℝ) + inr b) =
      inl (((m + k - 1)! / (m - 1)! : ℕ) : ℝ) *
        (1 + inr (b * ∑ j ∈ Finset.range k, ((m + j : ℝ)⁻¹))) := by
  rw [dualAscPochhammer_nat_add_inr hm k b, deriv_ascPochhammer_real_pos (Nat.cast_pos.mpr hm) k,
    ascPochhammer_real_nat_eq_factorial_div hm k]
  ext <;> simp; ring

/-- Shifted-factorial identity (2): `(a)_{m + k} = (a)_m * (a + m)_k`. -/
theorem dualAscPochhammer_add (a : DualNumber ℝ) (m k : ℕ) :
    (ascPochhammer (DualNumber ℝ) (m + k)).eval a =
      (ascPochhammer (DualNumber ℝ) m).eval a *
        (ascPochhammer (DualNumber ℝ) k).eval (a + m) := by
  have h := congrArg (Polynomial.eval a) (ascPochhammer_mul (DualNumber ℝ) m k)
  simpa [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_natCast] using h.symm

/-- Symmetric form of shifted-factorial identity (2):
`(a)_m * (a + m)_k = (a)_k * (a + k)_m`. -/
theorem dualAscPochhammer_add_comm (a : DualNumber ℝ) (m k : ℕ) :
    (ascPochhammer (DualNumber ℝ) m).eval a * (ascPochhammer (DualNumber ℝ) k).eval (a + m) =
      (ascPochhammer (DualNumber ℝ) k).eval a * (ascPochhammer (DualNumber ℝ) m).eval (a + k) := by
  rw [← dualAscPochhammer_add, add_comm m k, dualAscPochhammer_add]

private lemma ascPochhammer_eval_sub_natCast {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    (ascPochhammer R k).eval (x - k) = (-1) ^ k * (ascPochhammer R k).eval (1 - x) := by
  have h1 := ascPochhammer_eval_neg_eq_descPochhammer (R := R) ((k : R) - x) k
  rw [neg_sub] at h1; rw [h1, descPochhammer_eval_eq_ascPochhammer]; congr 2; ring

private lemma neg_one_pow_sq {R : Type*} [CommRing R] (k : ℕ) :
    (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- Shifted-factorial identity (3) (negative index):
`Γ_d(a - k) * (Γ_d(a))⁻¹ = (-1)^k * ((1 - a)_k)⁻¹`. -/
theorem dualGamma_sub_nat_mul_inv {a : DualNumber ℝ} (ha : ∀ j : ℕ, a.fst ≠ -(j : ℝ))
    {k : ℕ} (hk : ∀ j < k, a.fst - (j + 1 : ℕ) ≠ 0) :
    dualGamma (a - k) * (dualGamma a)⁻¹ =
      (-1 : DualNumber ℝ) ^ k * ((ascPochhammer (DualNumber ℝ) k).eval (1 - a))⁻¹ := by
  have hak : ∀ j : ℕ, (a - (k : DualNumber ℝ)).fst ≠ -(j : ℝ) := by
    intro j hj; simp only [dual_fst_sub, fst_natCast] at hj
    by_cases hjk : j < k
    · apply hk (k - j - 1) (by omega)
      have hcast : ((k - j - 1 + 1 : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by
        rw [show k - j - 1 + 1 = k - j by omega, Nat.cast_sub hjk.le]
      linarith
    · push Not at hjk; apply ha (j - k); rw [Nat.cast_sub hjk]; linarith
  have hrec := dualGamma_add_nat hak k
  rw [sub_add_cancel, ascPochhammer_eval_sub_natCast] at hrec
  have hden_ne : ((ascPochhammer (DualNumber ℝ) k).eval (1 - a)).fst ≠ 0 := by
    rw [dualAscPochhammer_fst, ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, hjk, hj⟩; apply hk j hjk
    simp only [dual_fst_sub, fst_one] at hj; push_cast; linarith
  let P := (ascPochhammer (DualNumber ℝ) k).eval (1 - a)
  calc
    dualGamma (a - k) * (dualGamma a)⁻¹
        = ((-1 : DualNumber ℝ) ^ k * (-1 : DualNumber ℝ) ^ k) * (P⁻¹ * P) *
            dualGamma (a - k) * (dualGamma a)⁻¹ := by
          rw [neg_one_pow_sq, inv_mul_of_fst_ne_zero hden_ne, mul_one, one_mul]
    _ = (-1 : DualNumber ℝ) ^ k * P⁻¹ *
          (((-1 : DualNumber ℝ) ^ k * P * dualGamma (a - k)) * (dualGamma a)⁻¹) := by ring
    _ = (-1 : DualNumber ℝ) ^ k * P⁻¹ := by
          rw [← hrec, mul_inv_of_fst_ne_zero (dualGamma_fst_ne_zero ha), mul_one]

/-- Shifted-factorial identity (4):
`(a)_{n - k} = (-1)^k * (a)_n * ((1 - a - n)_k)⁻¹` for `k ≤ n`. -/
theorem dualAscPochhammer_sub {a : DualNumber ℝ} {k n : ℕ} (hkn : k ≤ n)
    (hden : ((ascPochhammer (DualNumber ℝ) k).eval (1 - a - n)).fst ≠ 0) :
    (ascPochhammer (DualNumber ℝ) (n - k)).eval a =
      (-1 : DualNumber ℝ) ^ k * (ascPochhammer (DualNumber ℝ) n).eval a *
        ((ascPochhammer (DualNumber ℝ) k).eval (1 - a - n))⁻¹ := by
  have hn := dualAscPochhammer_add a (n - k) k
  rw [Nat.sub_add_cancel hkn, show a + ((n - k : ℕ) : DualNumber ℝ) = (a + n) - k by
      rw [Nat.cast_sub hkn]; ring,
    ascPochhammer_eval_sub_natCast, show 1 - (a + (n : DualNumber ℝ)) = 1 - a - n by ring] at hn
  let P := (ascPochhammer (DualNumber ℝ) k).eval (1 - a - n)
  calc
    (ascPochhammer (DualNumber ℝ) (n - k)).eval a
        = (ascPochhammer (DualNumber ℝ) (n - k)).eval a *
            ((-1 : DualNumber ℝ) ^ k * (-1 : DualNumber ℝ) ^ k) * (P * P⁻¹) := by
          rw [neg_one_pow_sq, mul_inv_of_fst_ne_zero hden, mul_one, mul_one]
    _ = (-1 : DualNumber ℝ) ^ k *
          ((ascPochhammer (DualNumber ℝ) (n - k)).eval a * ((-1 : DualNumber ℝ) ^ k * P)) *
          P⁻¹ := by ring
    _ = (-1 : DualNumber ℝ) ^ k * (ascPochhammer (DualNumber ℝ) n).eval a * P⁻¹ := by rw [← hn]

/-- Shifted-factorial identity (5): `(-a)_k = (-1)^k * (1 + a - k)_k`. -/
theorem dualAscPochhammer_neg (a : DualNumber ℝ) (k : ℕ) :
    (ascPochhammer (DualNumber ℝ) k).eval (-a) =
      (-1 : DualNumber ℝ) ^ k * (ascPochhammer (DualNumber ℝ) k).eval (1 + a - k) := by
  have h := ascPochhammer_eval_sub_natCast (1 + a) k
  rw [show 1 - (1 + a) = -a by ring] at h
  calc
    (ascPochhammer (DualNumber ℝ) k).eval (-a)
        = ((-1 : DualNumber ℝ) ^ k * (-1 : DualNumber ℝ) ^ k) *
            (ascPochhammer (DualNumber ℝ) k).eval (-a) := by rw [neg_one_pow_sq, one_mul]
    _ = (-1 : DualNumber ℝ) ^ k * ((-1 : DualNumber ℝ) ^ k *
          (ascPochhammer (DualNumber ℝ) k).eval (-a)) := by ring
    _ = (-1 : DualNumber ℝ) ^ k * (ascPochhammer (DualNumber ℝ) k).eval (1 + a - k) := by rw [← h]

/-- Shifted-factorial identity (6): `(a / 2 + 1)_k / (a / 2)_k = (a + 2k) / a`. -/
theorem dualDiv_ascPochhammer_half_add_one {a : DualNumber ℝ} (ha : a.fst ≠ 0) (k : ℕ)
    (hk : ((ascPochhammer (DualNumber ℝ) k).eval (a * inl ((2 : ℝ)⁻¹))).fst ≠ 0) :
    dualDiv ((ascPochhammer (DualNumber ℝ) k).eval (a * inl ((2 : ℝ)⁻¹) + 1))
        ((ascPochhammer (DualNumber ℝ) k).eval (a * inl ((2 : ℝ)⁻¹))) =
      dualDiv (a + 2 * (k : DualNumber ℝ)) a := by
  have h2 : (inl (2 : ℝ) : DualNumber ℝ) * inl ((2 : ℝ)⁻¹) = 1 := by
    rw [← inl_mul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), inl_one]
  have htwo : (2 : DualNumber ℝ) = inl 2 := TrivSqZeroExt.ext rfl rfl
  let P := (ascPochhammer (DualNumber ℝ) k).eval (a * inl ((2 : ℝ)⁻¹))
  let Q := (ascPochhammer (DualNumber ℝ) k).eval (a * inl ((2 : ℝ)⁻¹) + 1)
  have hcross : a * Q = P * (a + 2 * (k : DualNumber ℝ)) := by
    calc
      a * Q = (inl (2 : ℝ) * inl ((2 : ℝ)⁻¹)) * a * Q := by rw [h2, one_mul]
      _ = inl (2 : ℝ) * (a * inl ((2 : ℝ)⁻¹) * Q) := by ring
      _ = inl (2 : ℝ) * (P * (a * inl ((2 : ℝ)⁻¹) + (k : DualNumber ℝ))) := by
            rw [ascPochhammer_eval_succ]
      _ = P * ((inl (2 : ℝ) * inl ((2 : ℝ)⁻¹)) * a + inl (2 : ℝ) * (k : DualNumber ℝ)) := by ring
      _ = P * (a + 2 * (k : DualNumber ℝ)) := by rw [h2, one_mul, htwo]
  change dualDiv Q P = dualDiv (a + 2 * (k : DualNumber ℝ)) a
  rw [dualDiv_def, dualDiv_def]
  calc
    Q * P⁻¹ = (a⁻¹ * a) * Q * P⁻¹ := by rw [inv_mul_of_fst_ne_zero ha, one_mul]
    _ = a⁻¹ * (a * Q) * P⁻¹ := by ring
    _ = a⁻¹ * (P * (a + 2 * (k : DualNumber ℝ))) * P⁻¹ := by rw [hcross]
    _ = (P * P⁻¹) * ((a + 2 * (k : DualNumber ℝ)) * a⁻¹) := by ring
    _ = (a + 2 * (k : DualNumber ℝ)) * a⁻¹ := by rw [mul_inv_of_fst_ne_zero hk, one_mul]

/-! ### 4. Beta Polynomial Integral and Euler Limit Theorem (Theorem 4.1) -/

private lemma hasDerivAt_integral_beta_left {x₀ y : ℝ} (hx₀ : 0 < x₀) (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ t ^ (x₀ - 1) * (1 - t) ^ (y - 1) * Real.log t) (Set.Ioo 0 1) ∧
      HasDerivAt (fun x : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (x - 1) * (1 - t) ^ (y - 1))
        (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (x₀ - 1) * (1 - t) ^ (y - 1) * Real.log t) x₀ := by
  let s := Set.Ioo (x₀ / 2) (x₀ + 1)
  let F : ℝ → ℝ → ℝ := fun x t ↦ t ^ (x - 1) * (1 - t) ^ (y - 1)
  let F' : ℝ → ℝ → ℝ := fun x t ↦ t ^ (x - 1) * (1 - t) ^ (y - 1) * Real.log t
  let bound : ℝ → ℝ := fun t ↦ (4 / x₀) * (t ^ (x₀ / 4 - 1) * (1 - t) ^ (y - 1))
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := s) (bound := bound)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun x ↦ (by fun_prop : Measurable (F x)).aestronglyMeasurable)
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hx₀, hy⟩)
    (by fun_prop : Measurable (F' x₀)).aestronglyMeasurable ?_
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by positivity, hy⟩).const_mul (4 / x₀)) ?_
  · rw [ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun t ht x hx ↦ ?_
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hlog_bound : |Real.log t| ≤ (4 / x₀) * t ^ (-(x₀ / 4)) := by
      rw [abs_of_neg (Real.log_neg ht0 ht1)]
      have h1 := Real.neg_rpow_div_le_log ht0.le (show 0 < x₀ / 4 by positivity)
      rw [neg_div] at h1
      calc
        -Real.log t ≤ t ^ (-(x₀ / 4)) / (x₀ / 4) := by linarith
        _ = (4 / x₀) * t ^ (-(x₀ / 4)) := by field_simp [hx₀.ne']
    have hrpow_le : t ^ (x - 1) ≤ t ^ (x₀ / 2 - 1) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by linarith [hx.1])
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _),
      abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr ht1).le _)]
    calc
      t ^ (x - 1) * (1 - t) ^ (y - 1) * |Real.log t|
          ≤ t ^ (x₀ / 2 - 1) * (1 - t) ^ (y - 1) * ((4 / x₀) * t ^ (-(x₀ / 4))) := by gcongr
      _ = (4 / x₀) * ((t ^ (x₀ / 2 - 1) * t ^ (-(x₀ / 4))) * (1 - t) ^ (y - 1)) := by ring
      _ = (4 / x₀) * (t ^ (x₀ / 4 - 1) * (1 - t) ^ (y - 1)) := by
            rw [← Real.rpow_add ht0]; congr 3; ring
  · rw [ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun t ht x _ ↦ ?_
    have hd := (((hasDerivAt_id x).sub_const 1).const_rpow ht.1).mul_const ((1 - t) ^ (y - 1))
    refine hd.congr_deriv ?_; dsimp only [F', id_eq]; ring

private lemma beta_eval_nat_add_one_right {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u) ^ k * u ^ (x - 1) =
      (k ! : ℝ) / (ascPochhammer ℝ (k + 1)).eval x := by
  have hk1 : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hne : ∀ j : ℕ, x ≠ -(j : ℝ) := fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpoch := Real.Gamma_add_nat_div_Gamma_eq (n := k + 1) x hne
  have hΓ : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  have hP : (ascPochhammer ℝ (k + 1)).eval x ≠ 0 := (ascPochhammer_pos (k + 1) x hx).ne'
  have hcomm : (∫ u in Set.Ioo (0 : ℝ) 1, (1 - u) ^ k * u ^ (x - 1)) =
      ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (x - 1) * (1 - u) ^ (((k + 1 : ℕ) : ℝ) - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  rw [hcomm, Real.betaIntegral_eq_gamma_div hx hk1,
    show x + ((k + 1 : ℕ) : ℝ) = x + (k + 1 : ℕ) by rfl, (div_eq_iff hΓ).mp hpoch]
  push_cast
  rw [Real.Gamma_nat_eq_factorial k]
  field_simp [hΓ, hP]

/-- Beta polynomial integral (Eq. (4.12)): for `0 < a.fst`,
`∫₀¹ (1 - u)^k u^{a - 1} du = k! * ((a)_{k + 1})⁻¹`. -/
theorem integral_one_sub_pow_mul_rpowDual {a : DualNumber ℝ} (ha : 0 < a.fst) (k : ℕ) :
    inl (∫ u in Set.Ioo (0 : ℝ) 1, ((1 - u) ^ k • rpowDual u (a - 1)).fst) +
      inr (∫ u in Set.Ioo (0 : ℝ) 1, ((1 - u) ^ k • rpowDual u (a - 1)).snd) =
      inl (k ! : ℝ) * ((ascPochhammer (DualNumber ℝ) (k + 1)).eval a)⁻¹ := by
  have hk1 : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hP : (ascPochhammer ℝ (k + 1)).eval a.fst ≠ 0 :=
    (ascPochhammer_pos (k + 1) a.fst ha).ne'
  have hderiv_beta := (hasDerivAt_integral_beta_left ha hk1).2
  have hev : (fun x : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
        t ^ (x - 1) * (1 - t) ^ (((k + 1 : ℕ) : ℝ) - 1)) =ᶠ[𝓝 a.fst]
      fun x : ℝ ↦ (k ! : ℝ) * ((ascPochhammer ℝ (k + 1)).eval x)⁻¹ := by
    filter_upwards [Ioi_mem_nhds ha] with x hx
    have h1 := beta_eval_nat_add_one_right hx k
    rw [div_eq_mul_inv] at h1; rw [← h1]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  have hd_rhs : HasDerivAt (fun x : ℝ ↦ (k ! : ℝ) * ((ascPochhammer ℝ (k + 1)).eval x)⁻¹)
      ((k ! : ℝ) * (-deriv (fun x ↦ (ascPochhammer ℝ (k + 1)).eval x) a.fst /
        ((ascPochhammer ℝ (k + 1)).eval a.fst) ^ 2)) a.fst :=
    ((ascPochhammer ℝ (k + 1)).differentiableAt.hasDerivAt.inv hP).const_mul (k ! : ℝ)
  have hderiv_eq := (hderiv_beta.congr_of_eventuallyEq hev.symm).unique hd_rhs
  have hfst_eq : (∫ u in Set.Ioo (0 : ℝ) 1, ((1 - u) ^ k • rpowDual u (a - 1)).fst) =
      ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u) ^ k * u ^ (a.fst - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
    simp
  ext
  · simp only [fst_add, fst_inl, fst_inr, add_zero, hfst_eq, dual_fst_mul, dual_fst_inv,
      dualAscPochhammer_fst, ← div_eq_mul_inv]
    exact beta_eval_nat_add_one_right ha k
  · simp only [snd_add, snd_inl, snd_inr, zero_add, dual_snd_mul, fst_inl, snd_inl, zero_mul,
      add_zero, dual_fst_inv, dual_snd_inv, dualAscPochhammer_fst, dualAscPochhammer_snd]
    have hsnd_eq : (∫ u in Set.Ioo (0 : ℝ) 1, ((1 - u) ^ k • rpowDual u (a - 1)).snd) =
        a.snd * ∫ t in Set.Ioo (0 : ℝ) 1,
          t ^ (a.fst - 1) * (1 - t) ^ (((k + 1 : ℕ) : ℝ) - 1) * Real.log t := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      change (1 - u) ^ k * (rpowDual u (a - 1)).snd = _
      simp only [rpowDual_snd, dual_fst_sub, fst_one, dual_snd_sub, snd_one, sub_zero,
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast]
      ring
    rw [hsnd_eq, hderiv_eq]; field_simp [hP]

private lemma ascPochhammer_eq_prod_range (R : Type*) [CommRing R] (n : ℕ) (x : R) :
    (ascPochhammer R n).eval x = ∏ j ∈ Finset.range n, (x + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]

private lemma deriv_GammaSeq_eq_integral_of_pos {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    deriv (fun s : ℝ ↦ Real.GammaSeq s k) x =
      ∫ t in Set.Ioo (0 : ℝ) (k : ℝ), (1 - t / k) ^ k * t ^ (x - 1) * Real.log t := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hP_ne : (ascPochhammer ℝ (k + 1)).eval x ≠ 0 := (ascPochhammer_pos (k + 1) x hx).ne'
  have hseq_eq : (fun s : ℝ ↦ Real.GammaSeq s k) =
      fun s : ℝ ↦ (k : ℝ) ^ s * ((k ! : ℝ) * ((ascPochhammer ℝ (k + 1)).eval s)⁻¹) :=
    funext fun s ↦ by rw [Real.GammaSeq, ascPochhammer_eq_prod_range, div_eq_mul_inv]; ring
  have hd1 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) ^ s) (Real.log k * 1 * (k : ℝ) ^ x) x :=
    (hasDerivAt_id x).const_rpow hk_pos
  have hd2 : HasDerivAt (fun s : ℝ ↦ (k ! : ℝ) * ((ascPochhammer ℝ (k + 1)).eval s)⁻¹)
      ((k ! : ℝ) * (-deriv (fun s ↦ (ascPochhammer ℝ (k + 1)).eval s) x /
        ((ascPochhammer ℝ (k + 1)).eval x) ^ 2)) x :=
    ((ascPochhammer ℝ (k + 1)).differentiableAt.hasDerivAt.inv hP_ne).const_mul (k ! : ℝ)
  have hdual := integral_one_sub_pow_mul_rpowDual (a := inl x + inr 1) (by simpa using hx) k
  have hdual_fst : ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u) ^ k * u ^ (x - 1) =
      (k ! : ℝ) / (ascPochhammer ℝ (k + 1)).eval x := beta_eval_nat_add_one_right hx k
  have hdual_snd : ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u) ^ k * u ^ (x - 1) * Real.log u =
      (k ! : ℝ) * (-deriv (fun s ↦ (ascPochhammer ℝ (k + 1)).eval s) x /
        ((ascPochhammer ℝ (k + 1)).eval x) ^ 2) := by
    have hs := congrArg snd hdual
    have hs' : (∫ u in Set.Ioo (0 : ℝ) 1, ((1 - u) ^ k • rpowDual u (inl x + inr 1 - 1)).snd) =
        ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u) ^ k * u ^ (x - 1) * Real.log u := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      change (1 - u) ^ k * (rpowDual u (inl x + inr 1 - 1)).snd = _
      simp only [rpowDual_snd, dual_fst_sub, fst_add, fst_inl, fst_inr, add_zero, fst_one,
        dual_snd_sub, snd_add, snd_inl, snd_inr, zero_add, snd_one, sub_zero]; ring
    simp only [snd_add, snd_inl, snd_inr, zero_add, hs', dual_snd_mul, fst_inl, snd_inl,
      zero_mul, add_zero, dual_fst_inv, dual_snd_inv, dualAscPochhammer_fst,
      dualAscPochhammer_snd, fst_add, fst_inl, fst_inr] at hs
    rw [hs]; ring
  rw [hseq_eq, (hd1.fun_mul hd2).deriv, ← div_eq_mul_inv, ← hdual_fst, ← hdual_snd]
  have hscale : (∫ t in Set.Ioo (0 : ℝ) (k : ℝ), (1 - t / k) ^ k * t ^ (x - 1) * Real.log t) =
      (k : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
        (1 - (k * u) / k) ^ k * (k * u) ^ (x - 1) * Real.log (k * u) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ (1 - t / k) ^ k * t ^ (x - 1) * Real.log t) hk_ne (a := 0) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hk_pos.le,
      integral_Ioc_eq_integral_Ioo] at hcomp
    calc
      (∫ t in Set.Ioo (0 : ℝ) (k : ℝ), (1 - t / k) ^ k * t ^ (x - 1) * Real.log t)
          = (k : ℝ) * ((k : ℝ)⁻¹ *
              ∫ t in Set.Ioo (0 : ℝ) (k : ℝ), (1 - t / k) ^ k * t ^ (x - 1) * Real.log t) := by
            field_simp [hk_ne]
      _ = _ := by rw [hcomp]
  have hint1 : IntegrableOn (fun u : ℝ ↦ (Real.log k * 1 * (k : ℝ) ^ x) *
      ((1 - u) ^ k * u ^ (x - 1))) (Set.Ioo 0 1) :=
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hx, hk1_pos⟩).congr_fun
      (fun u _ ↦ by
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast, mul_comm])
      measurableSet_Ioo).const_mul _
  have hint2 : IntegrableOn (fun u : ℝ ↦ (k : ℝ) ^ x *
      ((1 - u) ^ k * u ^ (x - 1) * Real.log u)) (Set.Ioo 0 1) :=
    (((hasDerivAt_integral_beta_left hx hk1_pos).1).congr_fun
      (fun u _ ↦ by
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast]; ring)
      measurableSet_Ioo).const_mul _
  rw [hscale, ← integral_const_mul (r := Real.log k * 1 * (k : ℝ) ^ x),
    ← integral_const_mul (r := (k : ℝ) ^ x), ← integral_add hint1 hint2,
    ← integral_const_mul (r := (k : ℝ))]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [mul_div_cancel_left₀ _ hk_ne, Real.mul_rpow hk_pos.le hu.1.le, Real.log_mul hk_ne hu.1.ne',
    Real.rpow_sub_one hk_ne x]
  field_simp [hk_ne]

private lemma integrableOn_gamma_deriv_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ t ^ (x - 1) * (Real.log t * Real.exp (-t))) (Set.Ioi 0) := by
  have h01 : IntegrableOn (fun t : ℝ ↦ t ^ (x - 1) * (Real.log t * Real.exp (-t)))
      (Set.Ioo 0 1) := by
    refine (hasDerivAt_integral_beta_left hx zero_lt_one).1.norm.mono' (by fun_prop) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _),
      abs_of_pos (Real.exp_pos _), show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero, mul_one,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
    calc
      t ^ (x - 1) * (|Real.log t| * Real.exp (-t))
          ≤ t ^ (x - 1) * (|Real.log t| * 1) := by
            gcongr; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0.le)
      _ = t ^ (x - 1) * |Real.log t| := by ring
  have h1inf : IntegrableOn (fun t : ℝ ↦ t ^ (x - 1) * (Real.log t * Real.exp (-t)))
      (Set.Ioi 1) := by
    refine ((integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : (-1 : ℝ) < x)
      zero_lt_one zero_lt_one).mono_set (Ioi_subset_Ioi zero_le_one)).mono' (by fun_prop) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    have ht1 : 1 < t := mem_Ioi.mp ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _),
      abs_of_nonneg (Real.log_nonneg ht1.le), abs_of_pos (Real.exp_pos _), Real.rpow_one]
    have hlog : Real.log t ≤ t := Real.log_le_self ht0.le
    have hpow : t ^ (x - 1) * t = t ^ x := by rw [← Real.rpow_add_one ht0.ne']; ring_nf
    calc
      t ^ (x - 1) * (Real.log t * Real.exp (-t)) ≤ t ^ (x - 1) * (t * Real.exp (-t)) := by gcongr
      _ = t ^ x * Real.exp (-1 * t) := by rw [← mul_assoc, hpow, neg_one_mul]
  rw [← Ioo_union_Ici_eq_Ioi zero_lt_one]
  exact integrableOn_union.mpr
    ⟨h01, by rwa [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]⟩

private lemma tendsto_deriv_GammaSeq_of_pos {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k : ℕ ↦ deriv (fun s : ℝ ↦ Real.GammaSeq s k) x) atTop
      (𝓝 (deriv Real.Gamma x)) := by
  rw [(Real.hasDerivAt_Gamma_of_pos hx).deriv]
  let f : ℕ → ℝ → ℝ := fun k ↦ Set.indicator (Set.Ioo (0 : ℝ) (k : ℝ))
    fun t : ℝ ↦ (1 - t / k) ^ k * t ^ (x - 1) * Real.log t
  have h_eq : ∀ᶠ k : ℕ in atTop,
      deriv (fun s : ℝ ↦ Real.GammaSeq s k) x = ∫ t in Set.Ioi (0 : ℝ), f k t := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [deriv_GammaSeq_eq_integral_of_pos hx hk,
      MeasureTheory.integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset Set.Ioo_subset_Ioi_self]
  refine Tendsto.congr' (h_eq.mono fun _ h ↦ h.symm) ?_
  have hf_meas : ∀ k : ℕ, AEStronglyMeasurable (f k) (volume.restrict (Set.Ioi 0)) := fun k ↦
    ((by fun_prop : Measurable (fun t : ℝ ↦ (1 - t / k) ^ k * t ^ (x - 1) * Real.log t)).indicator
      measurableSet_Ioo).aestronglyMeasurable
  refine tendsto_integral_of_dominated_convergence
    (fun t : ℝ ↦ ‖t ^ (x - 1) * (Real.log t * Real.exp (-t))‖) hf_meas
    (integrableOn_gamma_deriv_Ioi hx).norm ?_ ?_
  · intro k
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    have ht0 : 0 < t := mem_Ioi.mp ht
    dsimp only [f]
    rcases lt_or_ge t (k : ℝ) with htk | htk
    · rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨ht0, htk⟩), Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ((div_le_one (by linarith)).mpr htk.le)) _),
        Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp := Real.one_sub_div_pow_le_exp_neg htk.le
      calc
        (1 - t / k) ^ k * |t ^ (x - 1)| * |Real.log t|
            ≤ Real.exp (-t) * |t ^ (x - 1)| * |Real.log t| := by gcongr
        _ = |t ^ (x - 1)| * (|Real.log t| * Real.exp (-t)) := by ring
    · rw [Set.indicator_of_notMem (fun h ↦ not_lt.mpr htk (Set.mem_Ioo.mp h).2), norm_zero]
      exact norm_nonneg _
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hev : ∀ᶠ k : ℕ in atTop, f k t = (1 - t / k) ^ k * (t ^ (x - 1) * Real.log t) := by
      filter_upwards [eventually_gt_atTop ⌈t⌉₊] with k hk
      dsimp only [f]
      rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨ht0, lt_of_le_of_lt (Nat.le_ceil t)
        (Nat.cast_lt.mpr hk)⟩)]; ring
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    have hlim : Tendsto (fun k : ℕ ↦ (1 - t / k) ^ k) atTop (𝓝 (Real.exp (-t))) := by
      convert Real.tendsto_one_add_div_pow_exp (-t) using 2 with k
      rw [neg_div, sub_eq_add_neg]
    convert hlim.mul_const (t ^ (x - 1) * Real.log t) using 2; ring

private lemma real_GammaSeq_add_one_left (s : ℝ) {k : ℕ} (hk : k ≠ 0) :
    Real.GammaSeq (s + 1) k / s = (k : ℝ) / ((k : ℝ) + 1 + s) * Real.GammaSeq s k := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  conv_lhs => rw [Real.GammaSeq, Finset.prod_range_succ, div_div]
  conv_rhs =>
    rw [Real.GammaSeq, Finset.prod_range_succ', Nat.cast_zero, add_zero, div_mul_div_comm,
      ← mul_assoc, ← mul_assoc, mul_comm _ (Finset.prod _ _)]
  congr 3
  · rw [Real.rpow_add_one hk_ne, mul_comm]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_; push_cast; ring
  · ring

private lemma tendsto_deriv_GammaSeq {x : ℝ} (hx : ∀ j : ℕ, x ≠ -(j : ℝ)) :
    Tendsto (fun k : ℕ ↦ deriv (fun s : ℝ ↦ Real.GammaSeq s k) x) atTop
      (𝓝 (deriv Real.Gamma x)) := by
  suffices ∀ (m : ℕ) (x : ℝ), -(m : ℝ) < x → (∀ j : ℕ, x ≠ -(j : ℝ)) →
      Tendsto (fun k : ℕ ↦ deriv (fun s : ℝ ↦ Real.GammaSeq s k) x) atTop
        (𝓝 (deriv Real.Gamma x)) from
    this (⌊-x⌋₊ + 1) x
      (by rw [Nat.cast_add, Nat.cast_one, neg_lt]; exact Nat.lt_floor_add_one (-x)) hx
  intro m
  induction m with
  | zero =>
    intro x hpos _; rw [Nat.cast_zero, neg_zero] at hpos; exact tendsto_deriv_GammaSeq_of_pos hpos
  | succ m ih =>
    intro x hm hx
    have hx0 : x ≠ 0 := by simpa using hx 0
    have hih := ih (x + 1) (by push_cast at hm; linarith) fun j h ↦
      hx (j + 1) (by push_cast; linarith)
    rw [deriv_real_Gamma_add_one hx0] at hih
    have hrel : ∀ᶠ k : ℕ in atTop,
        deriv (fun s : ℝ ↦ Real.GammaSeq s k) (x + 1) =
          ((k : ℝ) * ((k : ℝ) + 1) / ((k : ℝ) + 1 + x) ^ 2) * Real.GammaSeq x k +
            (x * (k : ℝ) / ((k : ℝ) + 1 + x)) * deriv (fun s : ℝ ↦ Real.GammaSeq s k) x := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (|x| + 2)] with k hk
      have hk_pos : (0 : ℝ) < k := by linarith [abs_nonneg x]
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hden_ne : (k : ℝ) + 1 + x ≠ 0 := by linarith [neg_abs_le x]
      have hd_seq : DifferentiableAt ℝ (fun s : ℝ ↦ Real.GammaSeq s k) x := by
        have hd1 : DifferentiableAt ℝ (fun s : ℝ ↦ (k : ℝ) ^ s * (k ! : ℝ)) x :=
          (((hasDerivAt_id x).const_rpow hk_pos).differentiableAt).mul_const (k ! : ℝ)
        have hd2 : ∀ n : ℕ, DifferentiableAt ℝ (fun s : ℝ ↦ ∏ j ∈ Finset.range n, (s + j)) x :=
          fun n ↦ by
            induction n with
            | zero => simp
            | succ n ihn =>
              have hprod_eq : (fun s : ℝ ↦ ∏ j ∈ Finset.range (n + 1), (s + j)) =
                  fun s : ℝ ↦ (∏ j ∈ Finset.range n, (s + j)) * (s + n) :=
                funext fun s ↦ Finset.prod_range_succ _ n
              rw [hprod_eq]
              exact ihn.mul (differentiableAt_id.add_const (n : ℝ))
        refine hd1.div (hd2 (k + 1)) ?_
        rw [Finset.prod_ne_zero_iff]; exact fun j _ h0 ↦ hx j (by linarith)
      have hev : (fun s : ℝ ↦ Real.GammaSeq (s + 1) k) =ᶠ[𝓝 x]
          fun s : ℝ ↦ (s * (k : ℝ) / ((k : ℝ) + 1 + s)) * Real.GammaSeq s k := by
        have hopen : IsOpen {s : ℝ | s ≠ 0 ∧ (k : ℝ) + 1 + s ≠ 0} :=
          isOpen_ne.inter (isOpen_ne.preimage (continuous_const.add continuous_id))
        filter_upwards [hopen.mem_nhds ⟨hx0, hden_ne⟩] with s ⟨hs0, _⟩
        rw [← div_mul_cancel₀ (Real.GammaSeq (s + 1) k) hs0,
          real_GammaSeq_add_one_left s (Nat.cast_ne_zero.mp hk_ne)]; ring
      have hd_rat : HasDerivAt (fun s : ℝ ↦ s * (k : ℝ) / ((k : ℝ) + 1 + s))
          ((k : ℝ) * ((k : ℝ) + 1) / ((k : ℝ) + 1 + x) ^ 2) x := by
        have hd_num : HasDerivAt (fun s : ℝ ↦ s * (k : ℝ)) (k : ℝ) x := by
          simpa using (hasDerivAt_id x).mul_const (k : ℝ)
        have hd_den : HasDerivAt (fun s : ℝ ↦ (k : ℝ) + 1 + s) 1 x := by
          simpa using (hasDerivAt_id x).const_add ((k : ℝ) + 1)
        refine (hd_num.div hd_den hden_ne).congr_deriv ?_; field_simp [hden_ne]; ring
      rw [← deriv_comp_add_const, hev.deriv_eq,
        deriv_fun_mul hd_rat.differentiableAt hd_seq, hd_rat.deriv]
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1 + x)) atTop (𝓝 1) := by
      simpa [add_assoc] using tendsto_natCast_div_add_atTop (1 + x)
    have hcoeff1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) + 1) / ((k : ℝ) + 1 + x) ^ 2)
        atTop (𝓝 1) := by
      have h2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 1 + x)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1 + x)) atTop (𝓝 0) := by
          simpa [add_assoc] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 1 + x)))
        exact (by simpa using h1.add hinv : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1 + x) +
          (1 : ℝ) / ((k : ℝ) + 1 + x)) atTop (𝓝 1)).congr fun k ↦ by rw [← add_div]
      exact (by simpa using h1.mul h2 : Tendsto (fun k : ℕ ↦
        ((k : ℝ) / ((k : ℝ) + 1 + x)) * (((k : ℝ) + 1) / ((k : ℝ) + 1 + x))) atTop (𝓝 1)).congr
        fun k ↦ by field_simp
    have hcoeff2 : Tendsto (fun k : ℕ ↦ x * (k : ℝ) / ((k : ℝ) + 1 + x)) atTop (𝓝 x) :=
      (by simpa using tendsto_const_nhds.mul h1 : Tendsto (fun k : ℕ ↦
        x * ((k : ℝ) / ((k : ℝ) + 1 + x))) atTop (𝓝 x)).congr fun k ↦ by ring
    have hsub := (hih.congr' hrel).sub
      (by simpa using hcoeff1.mul (Real.GammaSeq_tendsto_Gamma x) : Tendsto (fun k : ℕ ↦
        ((k : ℝ) * ((k : ℝ) + 1) / ((k : ℝ) + 1 + x) ^ 2) * Real.GammaSeq x k)
        atTop (𝓝 (Real.Gamma x)))
    simp only [add_sub_cancel_left] at hsub
    have hdiv : Tendsto (fun k : ℕ ↦
        ((x * (k : ℝ) / ((k : ℝ) + 1 + x)) * deriv (fun s : ℝ ↦ Real.GammaSeq s k) x) /
          (x * (k : ℝ) / ((k : ℝ) + 1 + x))) atTop (𝓝 (deriv Real.Gamma x)) := by
      have hd := hsub.div hcoeff2 hx0; rwa [mul_div_cancel_left₀ _ hx0] at hd
    refine hdiv.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (|x| + 2)] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := by linarith [abs_nonneg x]
    have hden_ne : (k : ℝ) + 1 + x ≠ 0 := by linarith [neg_abs_le x]
    field_simp [hx0, hk_ne, hden_ne]

/-- Theorem 4.1 (eq. (4.16)): Euler's limiting formula for `dualGamma a`,
`lim_{k → ∞} (k - 1)! * k^a / (a)_k = Γ_d(a)`, proved componentwise for all
`a.fst ∉ {0, -1, -2, …}`. -/
theorem tendsto_dualGammaSeq_dualGamma {a : DualNumber ℝ} (ha : ∀ j : ℕ, a.fst ≠ -(j : ℝ)) :
    Tendsto
      (fun k : ℕ ↦
        ((inl ((k - 1)! : ℝ) * rpowDual k a) * ((ascPochhammer (DualNumber ℝ) k).eval a)⁻¹).fst)
      atTop (𝓝 (dualGamma a).fst) ∧
    Tendsto
      (fun k : ℕ ↦
        ((inl ((k - 1)! : ℝ) * rpowDual k a) * ((ascPochhammer (DualNumber ℝ) k).eval a)⁻¹).snd)
      atTop (𝓝 (dualGamma a).snd) := by
  have heq : ∀ᶠ k : ℕ in atTop,
      (inl ((k - 1)! : ℝ) * rpowDual k a) * ((ascPochhammer (DualNumber ℝ) k).eval a)⁻¹ =
        dualLift (fun s : ℝ ↦ Real.GammaSeq s k) a *
          ((a + (k : DualNumber ℝ)) * inl ((k : ℝ)⁻¹)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := hn_pos.ne'
    have hP_real : (ascPochhammer ℝ (n + 2)).eval a.fst ≠ 0 := by
      rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩; exact ha j (by linarith)
    have hseq : dualLift (fun s : ℝ ↦ Real.GammaSeq s (n + 1)) a =
        (inl ((n + 1)! : ℝ) * rpowDual (n + 1 : ℕ) a) *
          ((ascPochhammer (DualNumber ℝ) (n + 2)).eval a)⁻¹ := by
      have hfn : (fun s : ℝ ↦ Real.GammaSeq s (n + 1)) =
          fun s : ℝ ↦ ((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ) ^ s *
            ((ascPochhammer ℝ (n + 2)).eval s)⁻¹ :=
        funext fun s ↦ by rw [Real.GammaSeq, ascPochhammer_eq_prod_range, div_eq_mul_inv]; ring
      have hd_num : HasDerivAt (fun s : ℝ ↦ ((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ) ^ s)
          (((n + 1)! : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) * 1 *
            ((n + 1 : ℕ) : ℝ) ^ a.fst)) a.fst :=
        ((hasDerivAt_id a.fst).const_rpow hn_pos).const_mul ((n + 1)! : ℝ)
      have hd_den : HasDerivAt (fun s : ℝ ↦ ((ascPochhammer ℝ (n + 2)).eval s)⁻¹)
          (-deriv (fun s ↦ (ascPochhammer ℝ (n + 2)).eval s) a.fst /
            ((ascPochhammer ℝ (n + 2)).eval a.fst) ^ 2) a.fst :=
        (ascPochhammer ℝ (n + 2)).differentiableAt.hasDerivAt.inv hP_real
      ext
      · simp only [dualLift_fst, hfn, dual_fst_mul, fst_inl, rpowDual_fst, dual_fst_inv,
          dualAscPochhammer_fst, ← div_eq_mul_inv]
      · simp only [dualLift_snd, hfn, (hd_num.fun_mul hd_den).deriv, dual_snd_mul, dual_fst_mul,
          fst_inl, snd_inl, rpowDual_fst, rpowDual_snd, zero_mul, add_zero, dual_fst_inv,
          dual_snd_inv, dualAscPochhammer_fst, dualAscPochhammer_snd]; field_simp [hP_real]; ring
    have hpoch2 : (ascPochhammer (DualNumber ℝ) (n + 2)).eval a =
        ((ascPochhammer (DualNumber ℝ) n).eval a * (a + (n : DualNumber ℝ))) *
          (a + ((n + 1 : ℕ) : DualNumber ℝ)) := by
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hfac : (inl (((n + 1)! : ℕ) : ℝ) : DualNumber ℝ) =
        inl ((n + 1 : ℕ) : ℝ) * inl ((n ! : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, inl_mul]
    have hcancel : (inl ((n + 1 : ℕ) : ℝ) : DualNumber ℝ) * inl (((n + 1 : ℕ) : ℝ)⁻¹) = 1 := by
      rw [← inl_mul, mul_inv_cancel₀ hn_ne, inl_one]
    have hinv_a : (a + ((n + 1 : ℕ) : DualNumber ℝ))⁻¹ *
        (a + ((n + 1 : ℕ) : DualNumber ℝ)) = 1 := by
      refine inv_mul_of_fst_ne_zero ?_
      simp only [dual_fst_add, fst_natCast]; exact fun h0 ↦ ha (n + 1) (by linarith)
    rw [hseq, show n.succ - 1 = n by rfl, Nat.succ_eq_add_one, hpoch2, ascPochhammer_succ_eval,
      dual_mul_inv, dual_mul_inv, dual_mul_inv, hfac]
    calc
      inl ((n ! : ℕ) : ℝ) * rpowDual ((n + 1 : ℕ) : ℝ) a *
          (((ascPochhammer (DualNumber ℝ) n).eval a)⁻¹ * (a + (n : DualNumber ℝ))⁻¹)
          = (inl ((n + 1 : ℕ) : ℝ) * inl (((n + 1 : ℕ) : ℝ)⁻¹)) *
              ((a + ((n + 1 : ℕ) : DualNumber ℝ))⁻¹ *
                (a + ((n + 1 : ℕ) : DualNumber ℝ))) *
              ((inl ((n ! : ℕ) : ℝ) * rpowDual ((n + 1 : ℕ) : ℝ) a) *
                (((ascPochhammer (DualNumber ℝ) n).eval a)⁻¹ * (a + (n : DualNumber ℝ))⁻¹)) := by
            rw [hcancel, hinv_a, one_mul, one_mul]
      _ = inl ((n + 1 : ℕ) : ℝ) * inl ((n ! : ℕ) : ℝ) * rpowDual ((n + 1 : ℕ) : ℝ) a *
            (((ascPochhammer (DualNumber ℝ) n).eval a)⁻¹ * (a + (n : DualNumber ℝ))⁻¹ *
              (a + ((n + 1 : ℕ) : DualNumber ℝ))⁻¹) *
            ((a + ((n + 1 : ℕ) : DualNumber ℝ)) * inl (((n + 1 : ℕ) : ℝ)⁻¹)) := by
          ring
  have hdiv1 : Tendsto (fun k : ℕ ↦ (a.fst + (k : ℝ)) * (k : ℝ)⁻¹) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ a.fst * (k : ℝ)⁻¹ + 1) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using
        ((tendsto_const_nhds (x := a.fst)).div_atTop tendsto_natCast_atTop_atTop).add
          tendsto_const_nhds
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
    rw [add_mul, mul_inv_cancel₀ hk0]
  have h1 : Tendsto (fun k : ℕ ↦ (dualLift (fun s : ℝ ↦ Real.GammaSeq s k) a *
      ((a + (k : DualNumber ℝ)) * inl ((k : ℝ)⁻¹))).fst) atTop (𝓝 (dualGamma a).fst) := by
    have ht : Tendsto (fun k : ℕ ↦ Real.GammaSeq a.fst k * ((a.fst + k) * (k : ℝ)⁻¹))
        atTop (𝓝 (dualGamma a).fst) := by
      simpa [dualGamma_fst] using (Real.GammaSeq_tendsto_Gamma a.fst).mul hdiv1
    exact ht.congr fun k ↦ by simp [dualLift_fst]
  have h2 : Tendsto (fun k : ℕ ↦ (dualLift (fun s : ℝ ↦ Real.GammaSeq s k) a *
      ((a + (k : DualNumber ℝ)) * inl ((k : ℝ)⁻¹))).snd) atTop (𝓝 (dualGamma a).snd) := by
    have hinv : Tendsto (fun k : ℕ ↦ a.snd * (k : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := a.snd)).div_atTop tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun k : ℕ ↦ Real.GammaSeq a.fst k * (a.snd * (k : ℝ)⁻¹) +
        a.snd * deriv (fun s : ℝ ↦ Real.GammaSeq s k) a.fst * ((a.fst + k) * (k : ℝ)⁻¹))
        atTop (𝓝 (dualGamma a).snd) := by
      simpa [dualGamma_snd] using
        ((Real.GammaSeq_tendsto_Gamma a.fst).mul hinv).add
          (((tendsto_const_nhds (x := a.snd)).mul (tendsto_deriv_GammaSeq ha)).mul hdiv1)
    refine Tendsto.congr (fun k ↦ ?_) ht
    simp only [dualLift_fst, dualLift_snd, dual_snd_mul, dual_fst_mul, dual_fst_add, fst_natCast,
      dual_snd_add, snd_natCast, add_zero, fst_inl, snd_inl, mul_zero]; ring
  exact ⟨h1.congr' (heq.mono fun _ h ↦ congrArg fst h.symm),
    h2.congr' (heq.mono fun _ h ↦ congrArg snd h.symm)⟩

/-! ### 5. Dual-Valued Beta Function and Functional Relations (Section 5) -/

/-- The dual-valued Beta function `β_d(a, c) = Γ_d(a) * Γ_d(c) / Γ_d(a + c)`. -/
@[expose] noncomputable def dualBeta (a c : DualNumber ℝ) : DualNumber ℝ :=
  dualDiv (dualGamma a * dualGamma c) (dualGamma (a + c))

@[simp]
theorem dualBeta_fst (a c : DualNumber ℝ) :
    (dualBeta a c).fst = Real.Gamma a.fst * Real.Gamma c.fst / Real.Gamma (a.fst + c.fst) := by
  simp [dualBeta]

@[simp]
theorem dualBeta_snd (a c : DualNumber ℝ) :
    (dualBeta a c).snd =
      ((a.snd * deriv Real.Gamma a.fst * Real.Gamma c.fst +
          Real.Gamma a.fst * (c.snd * deriv Real.Gamma c.fst)) * Real.Gamma (a.fst + c.fst) -
        Real.Gamma a.fst * Real.Gamma c.fst *
          ((a.snd + c.snd) * deriv Real.Gamma (a.fst + c.fst))) /
        Real.Gamma (a.fst + c.fst) ^ 2 := by
  simp only [dualBeta, dual_snd_div, dual_snd_mul, dualGamma_fst, dualGamma_snd, dual_fst_mul,
    dual_fst_add, dual_snd_add]; ring

/-- Symmetry `β_d(a, c) = β_d(c, a)`. -/
theorem dualBeta_comm (a c : DualNumber ℝ) : dualBeta a c = dualBeta c a := by
  simp only [dualBeta, mul_comm (dualGamma a), add_comm a c]

/-- Partial-derivative expansion of `dualBeta` (eq. (5.3)):
`β_d(a, c) = β(a₁, c₁) + ε (a₂ ∂₁β(a₁, c₁) + c₂ ∂₂β(a₁, c₁))`. -/
theorem dualBeta_eq_partial_deriv {a c : DualNumber ℝ}
    (ha : ∀ j : ℕ, a.fst ≠ -(j : ℝ)) (hc : ∀ j : ℕ, c.fst ≠ -(j : ℝ))
    (hac : ∀ j : ℕ, a.fst + c.fst ≠ -(j : ℝ)) :
    dualBeta a c =
      inl (ProbabilityTheory.beta a.fst c.fst) +
        inr (a.snd * deriv (fun x ↦ ProbabilityTheory.beta x c.fst) a.fst +
          c.snd * deriv (fun y ↦ ProbabilityTheory.beta a.fst y) c.fst) := by
  have hΓac : Real.Gamma (a.fst + c.fst) ≠ 0 := Real.Gamma_ne_zero hac
  have hda : HasDerivAt (fun x : ℝ ↦ ProbabilityTheory.beta x c.fst)
      ((deriv Real.Gamma a.fst * Real.Gamma c.fst * Real.Gamma (a.fst + c.fst) -
        Real.Gamma a.fst * Real.Gamma c.fst * deriv Real.Gamma (a.fst + c.fst)) /
        Real.Gamma (a.fst + c.fst) ^ 2) a.fst := by
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.Gamma x * Real.Gamma c.fst)
        (deriv Real.Gamma a.fst * Real.Gamma c.fst) a.fst :=
      (Real.differentiableAt_Gamma ha).hasDerivAt.mul_const _
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.Gamma (x + c.fst))
        (deriv Real.Gamma (a.fst + c.fst)) a.fst := by
      rw [← Function.comp_def Real.Gamma]
      simpa using ((Real.differentiableAt_Gamma hac).hasDerivAt.comp a.fst
        ((hasDerivAt_id a.fst).add_const c.fst))
    exact hd1.div hd2 hΓac
  have hdc : HasDerivAt (fun y : ℝ ↦ ProbabilityTheory.beta a.fst y)
      ((Real.Gamma a.fst * deriv Real.Gamma c.fst * Real.Gamma (a.fst + c.fst) -
        Real.Gamma a.fst * Real.Gamma c.fst * deriv Real.Gamma (a.fst + c.fst)) /
        Real.Gamma (a.fst + c.fst) ^ 2) c.fst := by
    have hd1 : HasDerivAt (fun y : ℝ ↦ Real.Gamma a.fst * Real.Gamma y)
        (Real.Gamma a.fst * deriv Real.Gamma c.fst) c.fst :=
      (Real.differentiableAt_Gamma hc).hasDerivAt.const_mul _
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.Gamma (a.fst + y))
        (deriv Real.Gamma (a.fst + c.fst)) c.fst := by
      rw [← Function.comp_def Real.Gamma]
      simpa using ((Real.differentiableAt_Gamma hac).hasDerivAt.comp c.fst
        ((hasDerivAt_id c.fst).const_add a.fst))
    exact hd1.div hd2 hΓac
  ext
  · simp [ProbabilityTheory.beta]
  · simp only [dualBeta_snd, snd_add, snd_inl, snd_inr, zero_add, hda.deriv, hdc.deriv]
    field_simp [hΓac]; ring

private lemma hasDerivAt_integral_beta_right {x y₀ : ℝ} (hx : 0 < x) (hy₀ : 0 < y₀) :
    IntegrableOn (fun t : ℝ ↦ t ^ (x - 1) * (1 - t) ^ (y₀ - 1) * Real.log (1 - t)) (Set.Ioo 0 1) ∧
      HasDerivAt (fun y : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (x - 1) * (1 - t) ^ (y - 1))
        (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (x - 1) * (1 - t) ^ (y₀ - 1) * Real.log (1 - t)) y₀ := by
  obtain ⟨hint, hd⟩ := hasDerivAt_integral_beta_left hy₀ hx
  have hsym_int : ∀ y : ℝ,
      (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (x - 1) * (1 - t) ^ (y - 1)) =
        ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (y - 1) * (1 - t) ^ (x - 1) := by
    intro y
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
    have h := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ t ^ (y - 1) * (1 - t) ^ (x - 1)) (1 : ℝ) (a := 0) (b := 1)
    rw [sub_zero, sub_self] at h
    exact (intervalIntegral.integral_congr fun t _ ↦ by
      simp only [sub_sub_cancel, mul_comm]).symm.trans h
  have hsym_log : (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (y₀ - 1) * (1 - t) ^ (x - 1) * Real.log t) =
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (x - 1) * (1 - t) ^ (y₀ - 1) * Real.log (1 - t) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
    have h := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ t ^ (y₀ - 1) * (1 - t) ^ (x - 1) * Real.log t) (1 : ℝ) (a := 0) (b := 1)
    rw [sub_zero, sub_self] at h
    exact h.symm.trans (intervalIntegral.integral_congr fun t _ ↦ by
      simp only [sub_sub_cancel]; ring)
  have hint' : IntegrableOn (fun t : ℝ ↦ t ^ (x - 1) * (1 - t) ^ (y₀ - 1) * Real.log (1 - t))
      (Set.Ioo 0 1) := by
    have hI :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (a := 0) (b := 1) zero_le_one).mpr hint
    have hI' := (hI.comp_sub_left 1).symm
    rw [sub_self, sub_zero] at hI'
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le
      (a := 0) (b := 1) zero_le_one).mp hI').congr_fun
      (fun t _ ↦ by simp only [sub_sub_cancel]; ring) measurableSet_Ioo
  exact ⟨hint', (hd.congr_of_eventuallyEq (funext fun y ↦ hsym_int y).eventuallyEq).congr_deriv
    hsym_log⟩

/-- Euler integral representation of `dualBeta` (eq. (5.2)): for `0 < a.fst` and `0 < c.fst`,
`β_d(a, c) = ∫₀¹ t^{a - 1} (1 - t)^{c - 1} dt`. -/
theorem dualBeta_eq_integral {a c : DualNumber ℝ} (ha : 0 < a.fst) (hc : 0 < c.fst) :
    dualBeta a c =
      inl (∫ t in Set.Ioo (0 : ℝ) 1, (rpowDual t (a - 1) * rpowDual (1 - t) (c - 1)).fst) +
        inr (∫ t in Set.Ioo (0 : ℝ) 1, (rpowDual t (a - 1) * rpowDual (1 - t) (c - 1)).snd) := by
  have ha_ne : ∀ j : ℕ, a.fst ≠ -(j : ℝ) := fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hc_ne : ∀ j : ℕ, c.fst ≠ -(j : ℝ) := fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hac_ne : ∀ j : ℕ, a.fst + c.fst ≠ -(j : ℝ) := fun j _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [dualBeta_eq_partial_deriv ha_ne hc_ne hac_ne]
  have hda := (hasDerivAt_integral_beta_left ha hc).2
  have hdc := (hasDerivAt_integral_beta_right ha hc).2
  have hev_a :
      (fun x : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (x - 1) * (1 - t) ^ (c.fst - 1)) =ᶠ[𝓝 a.fst]
        fun x : ℝ ↦ ProbabilityTheory.beta x c.fst := by
    filter_upwards [Ioi_mem_nhds ha] with x hx
    rw [Real.betaIntegral_eq_gamma_div hx hc, ProbabilityTheory.beta]
  have hev_c :
      (fun y : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a.fst - 1) * (1 - t) ^ (y - 1)) =ᶠ[𝓝 c.fst]
        fun y : ℝ ↦ ProbabilityTheory.beta a.fst y := by
    filter_upwards [Ioi_mem_nhds hc] with y hy
    rw [Real.betaIntegral_eq_gamma_div ha hy, ProbabilityTheory.beta]
  have hint_a := ((hasDerivAt_integral_beta_left ha hc).1).const_mul a.snd
  have hint_c := ((hasDerivAt_integral_beta_right ha hc).1).const_mul c.snd
  ext
  · simp only [fst_add, fst_inl, fst_inr, add_zero, dual_fst_mul, rpowDual_fst, dual_fst_sub,
      fst_one, ProbabilityTheory.beta]
    exact (Real.betaIntegral_eq_gamma_div ha hc).symm
  · simp only [snd_add, snd_inl, snd_inr, zero_add]
    rw [(hda.congr_of_eventuallyEq hev_a.symm).deriv,
      (hdc.congr_of_eventuallyEq hev_c.symm).deriv,
      ← integral_const_mul (r := a.snd), ← integral_const_mul (r := c.snd),
      ← integral_add hint_a hint_c]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    simp only [dual_snd_mul, rpowDual_fst, rpowDual_snd, dual_fst_sub, dual_snd_sub, fst_one,
      snd_one, sub_zero]; ring

/-- Theorem 5.1 (1): `β_d(a, c + 1) = (c / a) β_d(a + 1, c) = (c / (a + c)) β_d(a, c)`. -/
theorem dualBeta_add_one_right {a c : DualNumber ℝ}
    (ha : ∀ j : ℕ, a.fst ≠ -(j : ℝ)) (hc : ∀ j : ℕ, c.fst ≠ -(j : ℝ))
    (hac : ∀ j : ℕ, a.fst + c.fst ≠ -(j : ℝ)) :
    dualBeta a (c + 1) = dualDiv c a * dualBeta (a + 1) c ∧
      dualBeta a (c + 1) = dualDiv c (a + c) * dualBeta a c := by
  have ha0 : a.fst ≠ 0 := by simpa using ha 0
  have hc0 : c.fst ≠ 0 := by simpa using hc 0
  have hac0 : (a + c).fst ≠ 0 := by simpa using hac 0
  have h1 : dualBeta a (c + 1) = dualDiv c (a + c) * dualBeta a c := by
    simp only [dualBeta, dualDiv_def, show a + (c + 1) = (a + c) + 1 by ring,
      dualGamma_add_one hc0, dualGamma_add_one hac0, dual_mul_inv]; ring
  have h2 : dualBeta (a + 1) c = dualDiv a (a + c) * dualBeta a c := by
    simp only [dualBeta, dualDiv_def, show a + 1 + c = (a + c) + 1 by ring,
      dualGamma_add_one ha0, dualGamma_add_one hac0, dual_mul_inv]; ring
  refine ⟨?_, h1⟩
  rw [h1, h2, dualDiv_def, dualDiv_def]
  calc
    c * (a + c)⁻¹ * dualBeta a c
        = c * (a⁻¹ * a) * (a + c)⁻¹ * dualBeta a c := by
          rw [inv_mul_of_fst_ne_zero ha0, mul_one]
    _ = c * a⁻¹ * (a * (a + c)⁻¹ * dualBeta a c) := by ring

/-- Theorem 5.1 (2):
`β_d(a, c) β_d(a + c, e) = β_d(c, e) β_d(c + e, a) = β_d(e, a) β_d(a + e, c)`. -/
theorem dualBeta_mul_dualBeta_assoc {a c e : DualNumber ℝ}
    (hac : ∀ j : ℕ, a.fst + c.fst ≠ -(j : ℝ))
    (hce : ∀ j : ℕ, c.fst + e.fst ≠ -(j : ℝ))
    (hae : ∀ j : ℕ, a.fst + e.fst ≠ -(j : ℝ)) :
    dualBeta a c * dualBeta (a + c) e = dualBeta c e * dualBeta (c + e) a ∧
      dualBeta a c * dualBeta (a + c) e = dualBeta e a * dualBeta (a + e) c := by
  have hac' : (dualGamma (a + c)).fst ≠ 0 := dualGamma_fst_ne_zero fun j ↦ by simpa using hac j
  have hce' : (dualGamma (c + e)).fst ≠ 0 := dualGamma_fst_ne_zero fun j ↦ by simpa using hce j
  have hae' : (dualGamma (a + e)).fst ≠ 0 := dualGamma_fst_ne_zero fun j ↦ by simpa using hae j
  have h1 : dualBeta a c * dualBeta (a + c) e =
      dualGamma a * dualGamma c * dualGamma e * (dualGamma (a + c + e))⁻¹ := by
    rw [dualBeta, dualBeta, dualDiv_def, dualDiv_def]
    calc
      dualGamma a * dualGamma c * (dualGamma (a + c))⁻¹ *
          (dualGamma (a + c) * dualGamma e * (dualGamma (a + c + e))⁻¹)
          = dualGamma a * dualGamma c * ((dualGamma (a + c))⁻¹ * dualGamma (a + c)) *
              dualGamma e * (dualGamma (a + c + e))⁻¹ := by ring
      _ = dualGamma a * dualGamma c * dualGamma e * (dualGamma (a + c + e))⁻¹ := by
          rw [inv_mul_of_fst_ne_zero hac', mul_one]
  have h2 : dualBeta c e * dualBeta (c + e) a =
      dualGamma a * dualGamma c * dualGamma e * (dualGamma (a + c + e))⁻¹ := by
    rw [dualBeta, dualBeta, dualDiv_def, dualDiv_def, show c + e + a = a + c + e by ring]
    calc
      dualGamma c * dualGamma e * (dualGamma (c + e))⁻¹ *
          (dualGamma (c + e) * dualGamma a * (dualGamma (a + c + e))⁻¹)
          = dualGamma a * dualGamma c * dualGamma e *
              ((dualGamma (c + e))⁻¹ * dualGamma (c + e)) * (dualGamma (a + c + e))⁻¹ := by ring
      _ = dualGamma a * dualGamma c * dualGamma e * (dualGamma (a + c + e))⁻¹ := by
          rw [inv_mul_of_fst_ne_zero hce', mul_one]
  have h3 : dualBeta e a * dualBeta (a + e) c =
      dualGamma a * dualGamma c * dualGamma e * (dualGamma (a + c + e))⁻¹ := by
    rw [dualBeta, dualBeta, dualDiv_def, dualDiv_def, show a + e + c = a + c + e by ring]
    calc
      dualGamma e * dualGamma a * (dualGamma (e + a))⁻¹ *
          (dualGamma (a + e) * dualGamma c * (dualGamma (a + c + e))⁻¹)
          = dualGamma a * dualGamma c * dualGamma e *
              ((dualGamma (a + e))⁻¹ * dualGamma (a + e)) * (dualGamma (a + c + e))⁻¹ := by
            rw [add_comm e a]; ring
      _ = dualGamma a * dualGamma c * dualGamma e * (dualGamma (a + c + e))⁻¹ := by
          rw [inv_mul_of_fst_ne_zero hae', mul_one]
  exact ⟨h1.trans h2.symm, h1.trans h3.symm⟩

/-- Theorem 5.1 (3):
`β_d(a, c) β_d(a + c, e) β_d(a + c + e, g) = Γ_d(a) Γ_d(c) Γ_d(e) Γ_d(g) / Γ_d(a + c + e + g)`. -/
theorem dualBeta_mul_three {a c e g : DualNumber ℝ}
    (hac : ∀ j : ℕ, a.fst + c.fst ≠ -(j : ℝ))
    (hace : ∀ j : ℕ, a.fst + c.fst + e.fst ≠ -(j : ℝ)) :
    dualBeta a c * dualBeta (a + c) e * dualBeta (a + c + e) g =
      dualDiv (dualGamma a * dualGamma c * dualGamma e * dualGamma g)
        (dualGamma (a + c + e + g)) := by
  have hac' : (dualGamma (a + c)).fst ≠ 0 := dualGamma_fst_ne_zero fun j ↦ by simpa using hac j
  have hace' : (dualGamma (a + c + e)).fst ≠ 0 :=
    dualGamma_fst_ne_zero fun j ↦ by simpa using hace j
  rw [dualBeta, dualBeta, dualBeta, dualDiv_def, dualDiv_def, dualDiv_def, dualDiv_def]
  calc
    dualGamma a * dualGamma c * (dualGamma (a + c))⁻¹ *
        (dualGamma (a + c) * dualGamma e * (dualGamma (a + c + e))⁻¹) *
        (dualGamma (a + c + e) * dualGamma g * (dualGamma (a + c + e + g))⁻¹)
        = dualGamma a * dualGamma c * ((dualGamma (a + c))⁻¹ * dualGamma (a + c)) *
            dualGamma e * ((dualGamma (a + c + e))⁻¹ * dualGamma (a + c + e)) *
            dualGamma g * (dualGamma (a + c + e + g))⁻¹ := by ring
    _ = dualGamma a * dualGamma c * dualGamma e * dualGamma g *
          (dualGamma (a + c + e + g))⁻¹ := by
        rw [inv_mul_of_fst_ne_zero hac', inv_mul_of_fst_ne_zero hace', mul_one, mul_one]

end Papers.arxiv_2507_19501
