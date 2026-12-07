module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Creech, Alia Hamieh, Simran Khunger,
   Kaneenika Sinha, Jakob Streipel, Kin Ming Tsang, "Explicit zero-free regions for automorphic
   $L$-functions", arXiv:2509.20873, https://arxiv.org/abs/2509.20873. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LFunctions.StechkinDigamma
public import PaperLib.NumberTheory.ModularForms.SymmetricPowerPillar
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.ModularForms.LFunction.Basic

import Mathlib.Analysis.Calculus.LogDeriv
import TauCeti.NumberTheory.LSeries.Twist
import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.AtkinLehner

/-!
# Auxiliary Automorphic $L$-Functions, Logarithmic Derivatives, and Trigonometric Positivity

Foundational definitions, logarithmic-derivative Dirichlet series identities (including reality
of symmetric-power coefficients `im_symmPowerLogDerivCoeff_eq_zero_of_χ_eq_one`), Stechkin
differences, ramified prime sums, and trigonometric positivity inequalities from Sections 2, 4,
5, and 7 of Creech, Hamieh, Khunger, Sinha, Streipel, and Tsang, *Explicit zero-free regions
for automorphic $L$-functions* (`arXiv:2509.20873v1`). Unconditional modular-form base-case
identities use standard Lean axioms, while higher symmetric-power Dirichlet and analytic
properties invoke the `PaperLib` Deligne and Newton–Thorne pillars.
-/

public section

namespace Papers.arxiv_2509_20873

open Complex ComplexConjugate Filter PaperLib.LSeries Topology TauCeti.LFunctions

/-! ### 1. Auxiliary $L$-Functions and Global Bridge to `ModularForm.L` -/

/-- The auxiliary $L$-functions $L_{(m)}(s, f)$ for $0 \le m \le 4$ attached to a Hecke newform
`f : HeckeRing.GL2.Newform N k` (defaulting to `0` for $m \ge 5$). -/
noncomputable def auxLFunction {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) : ℕ → ℂ → ℂ
  | 0, s => riemannZeta s
  | 1, s => lFunction (f.symmPowerLData 1) s
  | 2, s => DirichletCharacter.LFunctionTrivChar N s * lFunction (f.symmPowerLData 2) s
  | 3, s => lFunction (f.symmPowerLData 3) s * (lFunction (f.symmPowerLData 1) s) ^ 2 *
      ∏ p ∈ N.primeFactors, (1 - f.symmPowerCoeff 1 p * (p : ℂ) ^ (-s)) ^ 2
  | 4, s => (DirichletCharacter.LFunctionTrivChar N s) ^ 2 *
      (lFunction (f.symmPowerLData 2) s) ^ 3 * lFunction (f.symmPowerLData 4) s *
      ∏ p ∈ N.primeFactors, (1 - (f.symmPowerCoeff 1 p) ^ 2 * (p : ℂ) ^ (-s)) ^ 3
  | _ + 5, _ => 0

/-- Definitional expansion of `auxLFunction`. -/
theorem auxLFunction_def {N : ℕ} [NeZero N] {k : ℤ} (f : HeckeRing.GL2.Newform N k) :
    auxLFunction f = fun m s ↦ match m with
      | 0 => riemannZeta s
      | 1 => lFunction (f.symmPowerLData 1) s
      | 2 => DirichletCharacter.LFunctionTrivChar N s * lFunction (f.symmPowerLData 2) s
      | 3 => lFunction (f.symmPowerLData 3) s * (lFunction (f.symmPowerLData 1) s) ^ 2 *
          ∏ p ∈ N.primeFactors, (1 - f.symmPowerCoeff 1 p * (p : ℂ) ^ (-s)) ^ 2
      | 4 => (DirichletCharacter.LFunctionTrivChar N s) ^ 2 *
          (lFunction (f.symmPowerLData 2) s) ^ 3 * lFunction (f.symmPowerLData 4) s *
          ∏ p ∈ N.primeFactors, (1 - (f.symmPowerCoeff 1 p) ^ 2 * (p : ℂ) ^ (-s)) ^ 3
      | _ + 5 => 0 := by
  ext m s; rcases m with _ | _ | _ | _ | _ | m <;> rfl

/-- At $m = 0$, $L_{(0)}(s, f) = \zeta(s)$. -/
@[simp] theorem auxLFunction_zero {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (s : ℂ) : auxLFunction f 0 s = riemannZeta s := by rfl

/-- At $m = 1$, $L_{(1)}(s, f) = L(s, f)$. -/
@[simp] theorem auxLFunction_one {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (s : ℂ) :
    auxLFunction f 1 s = lFunction (f.symmPowerLData 1) s := by rfl

/-- At $m = 2$, $L_{(2)}(s, f) = L(s, \chi_0) L(s, \mathrm{Sym}^2 f)$. -/
@[simp] theorem auxLFunction_two {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (s : ℂ) :
    auxLFunction f 2 s =
      DirichletCharacter.LFunctionTrivChar N s * lFunction (f.symmPowerLData 2) s := by rfl

/-- At $m = 3$, $L_{(3)}(s, f)$ equals $L(s, \mathrm{Sym}^3 f) L(s, f)^2$ times the squared
bad-prime Euler factor. -/
@[simp] theorem auxLFunction_three {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (s : ℂ) :
    auxLFunction f 3 s =
      lFunction (f.symmPowerLData 3) s * (lFunction (f.symmPowerLData 1) s) ^ 2 *
        ∏ p ∈ N.primeFactors, (1 - f.symmPowerCoeff 1 p * (p : ℂ) ^ (-s)) ^ 2 := by rfl

/-- At $m = 4$, $L_{(4)}(s, f)$ equals $L(s, \chi_0)^2 L(s, \mathrm{Sym}^2 f)^3
L(s, \mathrm{Sym}^4 f)$ times the cubed bad-prime Euler factor. -/
@[simp] theorem auxLFunction_four {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (s : ℂ) :
    auxLFunction f 4 s =
      (DirichletCharacter.LFunctionTrivChar N s) ^ 2 *
        (lFunction (f.symmPowerLData 2) s) ^ 3 * lFunction (f.symmPowerLData 4) s *
        ∏ p ∈ N.primeFactors, (1 - (f.symmPowerCoeff 1 p) ^ 2 * (p : ℂ) ^ (-s)) ^ 3 := by rfl

/-- For $m \ge 5$, `auxLFunction f (m + 5) s = 0`. -/
@[simp] theorem auxLFunction_add_five {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (m : ℕ) (s : ℂ) : auxLFunction f (m + 5) s = 0 := by rfl

private lemma two_le_of_pos_even {k : ℤ} (hk : 0 < k) (hkeven : Even k) : 2 ≤ k := by
  obtain ⟨r, rfl⟩ := hkeven; omega

open UpperHalfPlane in
/-- Global analytic identification between `PaperLib.LSeries.lFunction (f.symmPowerLData 1) s` and
`ModularForm.L hk f.toCuspForm (s + (k - 1) / 2)` on all of `ℂ`. -/
theorem symmPowerLData_one_lFunction_eq_modularForm_L {N : ℕ} [NeZero N] {k : ℤ}
    (hk : 0 < k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) (s : ℂ) :
    lFunction (f.symmPowerLData 1) s =
      ModularForm.L hk f.toCuspForm (s + ((k : ℂ) - 1) / 2) := by
  have han₁ := Complex.analyticOnNhd_univ_iff_differentiable.mpr
    (f.differentiable_symmPowerLData_one_lFunction hk hχ)
  have han₂ := Complex.analyticOnNhd_univ_iff_differentiable.mpr
    ((CuspForm.differentiable_L hk f.toCuspForm).comp
      (differentiable_id.add_const (((k : ℂ) - 1) / 2)))
  have hev : lFunction (f.symmPowerLData 1) =ᶠ[𝓝 (2 : ℂ)]
      fun z ↦ ModularForm.L hk f.toCuspForm (z + ((k : ℂ) - 1) / 2) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (3 : ℝ) / 2 < (2 : ℂ).re)] with z hz
    change (3 : ℝ) / 2 < z.re at hz
    have hL1 : lFunction (f.symmPowerLData 1) z = LSeries (f.symmPowerCoeff 1) z := by
      simpa only [HeckeRing.GL2.Newform.symmPowerLData_coeff] using
        HasDirichletAgreement.lFunction_eq_LSeries
          (f.symmPowerLData_one_hasDirichletAgreement hk hχ)
          (f.symmPowerLData_one_hasMeromorphicContinuation hk hχ) (by linarith) (by simp)
          (f.symmPowerLData_gammaFactor_ne_zero_of_re_pos hk 1 (by linarith))
    have hc : f.symmPowerCoeff 1 = fun n ↦
        (qExpansion 1 f.toCuspForm).coeff n * (n : ℂ) ^ (-(((k : ℂ) - 1) / 2)) := by
      ext n; rw [f.symmPowerCoeff_one_eq_unitary n, Complex.cpow_neg, div_eq_mul_inv]; congr 2
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]; push_cast; rfl
    have hre : (k : ℝ) / 2 + 1 < (z + ((k : ℂ) - 1) / 2).re := by
      simp only [add_re, div_ofNat_re, sub_re, intCast_re, one_re]; linarith
    rw [hL1, hc, TauCeti.LSeries.LSeries_mul_natCast_cpow_neg]
    simpa [CongruenceSubgroup.strictWidthInfty_Gamma1] using
      CuspForm.LSeries_qExpansion_coeff_eq hk f.toCuspForm hre
  exact han₁.eqOn_of_preconnected_of_eventuallyEq han₂ isPreconnected_univ
    (Set.mem_univ (2 : ℂ)) hev (Set.mem_univ s)

/-- Every newform `f` of positive even weight `k` and level `N` satisfies `4 ≤ k * N`. -/
theorem four_le_weight_mul_level {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k) (hkeven : Even k)
    (f : HeckeRing.GL2.Newform N k) : (4 : ℝ) ≤ (k : ℝ) * (N : ℝ) := by
  have hN1 : 1 ≤ N := NeZero.one_le
  by_cases h1 : N = 1
  · subst h1; have hk12 : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast f.twelve_le_weight
    norm_num; linarith
  · have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast two_le_of_pos_even hk hkeven
    nlinarith

/-! ### 2. Self-Duality of `symmPowerLogDerivCoeff` and Bad-Prime Unitary Eigenvalues -/

/-- For `f.χ = 1`, `f.symmPowerLogDerivCoeff m n` is invariant under complex conjugation. -/
theorem conj_symmPowerLogDerivCoeff_of_χ_eq_one {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) (m n : ℕ) :
    starRingEnd ℂ (f.symmPowerLogDerivCoeff m n) = f.symmPowerLogDerivCoeff m n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, l, hp, hl, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
    obtain ⟨hsum, hprod⟩ := (f.unitarySatakeParameters_eq_pair_iff hp.ne_zero).mp hpair
    have hsd := f.isSelfDual_of_χ_eq_one hχ
    have hpair_conj : f.unitarySatakeParameters p = {conj α, conj β} := by
      rw [f.unitarySatakeParameters_eq_pair_iff hp.ne_zero]
      refine ⟨by rw [← map_add, hsum, map_div₀,
        (f.isSelfDual_iff_forall_conj_coeff_eq.mp hsd) p, Complex.conj_ofReal], ?_⟩
      rw [← map_mul, hprod]
      by_cases hpN : p.Coprime N
      · rw [f.dirichletLift_apply_of_coprime hpN, hχ, MonoidHom.one_apply,
          Units.val_one, map_one]
      · rw [f.dirichletLift_apply_eq_zero p hpN, map_zero]
    conv_lhs => rw [f.symmPowerLogDerivCoeff_of_eq_pair m hp hl hpair, map_sum]
    conv_rhs => rw [f.symmPowerLogDerivCoeff_of_eq_pair m hp hl hpair_conj]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  · rw [f.symmPowerLogDerivCoeff_eq_zero_of_not_isPrimePow m hn, map_zero]

/-- For `f.χ = 1`, `f.symmPowerLogDerivCoeff m n` has zero imaginary part. -/
theorem im_symmPowerLogDerivCoeff_eq_zero_of_χ_eq_one {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) (m n : ℕ) :
    (f.symmPowerLogDerivCoeff m n).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_symmPowerLogDerivCoeff_of_χ_eq_one f hχ m n)

/-- At prime `p ∣ N` (`Squarefree N`), `f.symmPowerCoeff 1 p` is `±(√p)⁻¹` when `f.χ = 1`. -/
theorem symmPowerCoeff_one_prime_eq_or_neg_of_dvd {N : ℕ} [NeZero N] (hN : Squarefree N)
    {k : ℤ} (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {p : ℕ} (hp : p.Prime)
    (hpN : p ∣ N) :
    f.symmPowerCoeff 1 p = ((Real.sqrt p : ℝ) : ℂ)⁻¹ ∨
      f.symmPowerCoeff 1 p = -((Real.sqrt p : ℝ) : ℂ)⁻¹ := by
  have hpsq : ¬ p ^ 2 ∣ N := fun hdvd ↦
    hp.ne_one (Nat.isUnit_iff.mp (hN p (by simpa [sq] using hdvd)))
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpow : (Real.sqrt p) ^ (k - 2) / (p : ℝ) ^ (((k : ℝ) - 1) / 2) = (Real.sqrt p)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_sub hp_pos, show (1 : ℝ) / 2 * ((k - 2 : ℤ) : ℝ) - ((k : ℝ) - 1) / 2 =
        -((1 : ℝ) / 2) by push_cast; ring, Real.rpow_neg hp_pos.le]
  have hcast : (((Real.sqrt p : ℝ) : ℂ) ^ (k - 2)) /
      (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) = ((Real.sqrt p : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_zpow, ← Complex.ofReal_div, hpow, Complex.ofReal_inv]
  rw [f.symmPowerCoeff_one_eq_unitary p,
    f.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul hχ hp hpN hpsq]
  rcases f.atkinLehnerSign_eq_one_or_neg_one hχ (.of_not_sq_dvd hp hpN hpsq) with hε | hε
  · right; rw [hε, one_mul, neg_div, hcast]
  · left; rw [hε, neg_one_mul, neg_neg, hcast]

/-- At prime `p ∣ N` (`Squarefree N`), `(f.symmPowerCoeff 1 p) ^ 2 = p⁻¹` when `f.χ = 1`. -/
theorem symmPowerCoeff_one_prime_sq_of_dvd {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) :
    (f.symmPowerCoeff 1 p) ^ 2 = ((p : ℂ))⁻¹ := by
  have hsq : (((Real.sqrt p : ℝ) : ℂ)⁻¹) ^ 2 = ((p : ℂ))⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  rcases symmPowerCoeff_one_prime_eq_or_neg_of_dvd hN f hχ hp hpN with h | h <;> simp [h, hsq]

/-- At prime `p ∣ N` (`Squarefree N`), `‖f.symmPowerCoeff 1 p‖ = (√p)⁻¹` when `f.χ = 1`. -/
theorem norm_symmPowerCoeff_one_prime_of_dvd {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) :
    ‖f.symmPowerCoeff 1 p‖ = (Real.sqrt p)⁻¹ := by
  have hnorm : ‖((Real.sqrt p : ℝ) : ℂ)⁻¹‖ = (Real.sqrt p)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg p)]
  rcases symmPowerCoeff_one_prime_eq_or_neg_of_dvd hN f hχ hp hpN with h | h <;> simp [h, hnorm]

/-! ### 3. Logarithmic Derivatives of $L_{(m)}(s, f)$ -/

/-- The $m$-th power Satake coefficient $\Lambda_{f, m}(n) = \Lambda_f(n)^m$. -/
noncomputable def auxLogDerivCoeff {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (m n : ℕ) : ℂ := (f.symmPowerLogDerivCoeff 1 n) ^ m

/-- Definitional expansion of `auxLogDerivCoeff`. -/
theorem auxLogDerivCoeff_def {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (m : ℕ) :
    auxLogDerivCoeff f m = fun n ↦ (f.symmPowerLogDerivCoeff 1 n) ^ m := by rfl

/-- Pointwise evaluation of `auxLogDerivCoeff`. -/
@[simp] theorem auxLogDerivCoeff_apply {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (m n : ℕ) :
    auxLogDerivCoeff f m n = (f.symmPowerLogDerivCoeff 1 n) ^ m := by rfl

private lemma norm_symmPowerLogDerivCoeff_one_le_two {N : ℕ} [NeZero N] {k : ℤ} (hk : 2 ≤ k)
    (f : HeckeRing.GL2.Newform N k) (n : ℕ) : ‖f.symmPowerLogDerivCoeff 1 n‖ ≤ 2 := by
  by_cases hp : IsPrimePow n
  · obtain ⟨p, l, hpp, hl, rfl⟩ := (isPrimePow_nat_iff n).mp hp
    obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
    have hα : ‖α‖ ≤ 1 :=
      f.norm_mem_unitarySatakeParameters_le_one_of_two_le hk hpp (by rw [hpair]; simp)
    have hβ : ‖β‖ ≤ 1 :=
      f.norm_mem_unitarySatakeParameters_le_one_of_two_le hk hpp (by rw [hpair]; simp)
    rw [f.symmPowerLogDerivCoeff_of_eq_pair 1 hpp hl hpair, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.sub_zero, one_mul, zero_mul, pow_zero, mul_one, Nat.sub_self]
    exact (norm_add_le _ _).trans (by
      linarith [(norm_pow_le α l).trans (pow_le_one₀ (norm_nonneg α) hα),
        (norm_pow_le β l).trans (pow_le_one₀ (norm_nonneg β) hβ)])
  · rw [f.symmPowerLogDerivCoeff_eq_zero_of_not_isPrimePow 1 hp, norm_zero]; norm_num

/-- Absolute convergence of $\sum_{n \ge 1} \Lambda(n) \Lambda_{f, m}(n) n^{-s}$ (`1 < s.re`). -/
theorem LSeriesSummable_vonMangoldt_mul_auxLogDerivCoeff {N : ℕ} [NeZero N] {k : ℤ}
    (hk : 2 ≤ k) (f : HeckeRing.GL2.Newform N k) (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable
      (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) * auxLogDerivCoeff f m n) s := by
  have hvm := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm.mul_right ((2 : ℝ) ^ m)
  refine .of_norm (hvm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right_iff.mpr fun h ↦ (hn h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hn h).elim, norm_mul, auxLogDerivCoeff_apply, norm_pow,
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_symmPowerLogDerivCoeff_one_le_two hk f n) m)
    (norm_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg n) s.re)

private lemma logDeriv_congr_nhds {g₁ g₂ : ℂ → ℂ} {s : ℂ} (h : g₁ =ᶠ[𝓝 s] g₂) :
    logDeriv g₁ s = logDeriv g₂ s := by
  rw [logDeriv_apply, logDeriv_apply, h.deriv_eq, h.eq_of_nhds]

private lemma differentiableAt_finset_prod_apply {ι : Type*} (t : Finset ι) (g : ι → ℂ → ℂ)
    {s : ℂ} (hd : ∀ i ∈ t, DifferentiableAt ℂ (g i) s) :
    DifferentiableAt ℂ (fun z ↦ ∏ i ∈ t, g i z) s := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.forall_mem_cons] at hd
    exact (show (fun z ↦ ∏ i ∈ Finset.cons a t ha, g i z) = fun z ↦ g a z * ∏ i ∈ t, g i z by
      ext z; exact Finset.prod_cons ha) ▸ hd.1.mul (ih hd.2)

private lemma hasDerivAt_one_sub_mul_cpow_neg {p : ℕ} (hp : p.Prime) (c s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ 1 - c * (p : ℂ) ^ (-z))
      (c * (Real.log p : ℂ) * (p : ℂ) ^ (-s)) s := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hlog : Complex.log (p : ℂ) = (Real.log p : ℂ) := by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast, Complex.ofReal_log (Nat.cast_nonneg p)]
  have heq : (fun z : ℂ ↦ 1 - c * (p : ℂ) ^ (-z)) =
      fun z : ℂ ↦ 1 - c * Complex.exp (-(Real.log p : ℂ) * z) := by
    ext z; rw [Complex.cpow_def_of_ne_zero hp0, hlog]; ring_nf
  rw [heq]
  have hd : HasDerivAt (fun z : ℂ ↦ -(Real.log p : ℂ) * z) (-(Real.log p : ℂ)) s := by
    simpa using (hasDerivAt_id s).const_mul (-(Real.log p : ℂ))
  refine ((hasDerivAt_const s (1 : ℂ)).sub ((hd.cexp).const_mul c)).congr_deriv ?_
  rw [Complex.cpow_def_of_ne_zero hp0, hlog]; ring_nf

private lemma norm_mul_natCast_cpow_neg_lt_one {p : ℕ} (hp : p.Prime) {c : ℂ} (hc : ‖c‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : ‖c * (p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
  exact (mul_le_of_le_one_left (by positivity) hc).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith))

private lemma one_sub_mul_cpow_neg_ne_zero {p : ℕ} (hp : p.Prime) {c : ℂ} (hc : ‖c‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : 1 - c * (p : ℂ) ^ (-s) ≠ 0 := fun h0 ↦ by
  have h1 : ‖c * (p : ℂ) ^ (-s)‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
  linarith [norm_mul_natCast_cpow_neg_lt_one hp hc hs]

private lemma badPrime_logDeriv_term_inv {p : ℕ} (hp : p.Prime) {c : ℂ} (hc_ne : c ≠ 0)
    (hc_le : ‖c‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    c * (Real.log p : ℂ) * (p : ℂ) ^ (-s) / (1 - c * (p : ℂ) ^ (-s)) =
      (Real.log p : ℂ) / ((p : ℂ) ^ s * c⁻¹ - 1) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hprod : (c * (p : ℂ) ^ (-s)) * ((p : ℂ) ^ s * c⁻¹) = 1 := by
    calc (c * (p : ℂ) ^ (-s)) * ((p : ℂ) ^ s * c⁻¹)
        = (c * c⁻¹) * ((p : ℂ) ^ (-s) * (p : ℂ) ^ s) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hc_ne, ← Complex.cpow_add _ _ hp0, neg_add_cancel,
          Complex.cpow_zero, one_mul]
  have hne1 := one_sub_mul_cpow_neg_ne_zero hp hc_le hs
  have hne2 : (p : ℂ) ^ s * c⁻¹ - 1 ≠ 0 := fun h0 ↦ hne1 (by
    rw [sub_eq_zero.mp h0, mul_one] at hprod; rw [hprod, sub_self])
  rw [div_eq_div_iff hne1 hne2]; linear_combination (Real.log p : ℂ) * hprod

private noncomputable def badPrimeSeriesCoeff (p : ℕ) (c : ℂ) (n : ℕ) : ℂ :=
  if n.primeFactors = {p} then c ^ (n.factorization p) else 0

private lemma hasSum_badPrimeSeriesCoeff {p : ℕ} (hp : p.Prime) {c : ℂ} (hc_ne : c ≠ 0)
    (hc : ‖c‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) *
        badPrimeSeriesCoeff p c n) s)
      ((Real.log p : ℂ) / ((p : ℂ) ^ s * c⁻¹ - 1)) := by
  rw [← badPrime_logDeriv_term_inv hp hc_ne hc hs]
  let w : ℂ := c * (p : ℂ) ^ (-s)
  have hgeom : HasSum (fun k : ℕ ↦ (Real.log p : ℂ) * (w * w ^ k))
      (c * (Real.log p : ℂ) * (p : ℂ) ^ (-s) / (1 - c * (p : ℂ) ^ (-s))) := by
    have hg := ((hasSum_geometric_of_norm_lt_one
      (norm_mul_natCast_cpow_neg_lt_one hp hc hs)).mul_left w).mul_left (Real.log p : ℂ)
    have hlim : (Real.log p : ℂ) * (w * (1 - w)⁻¹) =
        c * (Real.log p : ℂ) * (p : ℂ) ^ (-s) / (1 - c * (p : ℂ) ^ (-s)) := by dsimp [w]; ring
    exact hlim ▸ hg
  have hinj : Function.Injective (fun k : ℕ ↦ p ^ (k + 1)) := fun a b hab ↦
    Nat.succ_injective (Nat.pow_right_injective hp.two_le hab)
  rw [← hinj.hasSum_iff]
  · refine hgeom.congr_fun fun k ↦ ?_
    dsimp only [Function.comp_apply]
    have hpf : (p ^ (k + 1)).primeFactors = {p} := by
      rw [Nat.primeFactors_pow p (Nat.succ_ne_zero k), hp.primeFactors]
    have hfac : (p ^ (k + 1)).factorization p = k + 1 := by
      rw [hp.factorization_pow, Finsupp.single_eq_same]
    rw [TauCeti.LSeries.term_pow p hp.ne_zero (k + 1)]
    dsimp only [badPrimeSeriesCoeff, w]
    rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
      ArithmeticFunction.vonMangoldt_apply_prime hp,
      ite_eq_left_iff.mpr fun h ↦ (h hpf).elim, hfac]
    ring
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0; · simp
    rw [LSeries.term_of_ne_zero hn0]
    by_cases hpf : n.primeFactors = {p}
    · exfalso; apply hn
      have hprod := Nat.prod_factorization_pow_eq_self hn0
      rw [Finsupp.prod_of_support_subset _ (s := {p})
        (by rw [Nat.support_factorization, hpf]) _ (fun _ _ ↦ pow_zero _),
        Finset.prod_singleton] at hprod
      rcases eq_or_ne (n.factorization p) 0 with h0 | hpos
      · rw [h0, pow_zero] at hprod; subst hprod; simp at hpf
      · exact ⟨n.factorization p - 1, by dsimp; rw [Nat.sub_add_cancel (by omega)]; exact hprod⟩
    · simp [badPrimeSeriesCoeff, hpf]

/-- On `1 < s.re`, `lFunction (f.symmPowerLData m)` and `LSeries (f.symmPowerCoeff m)` have the
same logarithmic derivative for `1 ≤ m`. -/
theorem logDeriv_symmPowerLData_lFunction_eq_LSeries {N : ℕ} [NeZero N] (hN : Squarefree N)
    {k : ℤ} (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) :
    logDeriv (lFunction (f.symmPowerLData m)) s =
      logDeriv (LSeries (f.symmPowerCoeff m)) s := by
  refine logDeriv_congr_nhds ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
  exact f.symmPowerLData_lFunction_eq_LSeries hN (two_le_of_pos_even hk hkeven) hkeven hχ hm hz

/-- Unconditional specialization at `m = 1`: on `1 < s.re`, `lFunction (f.symmPowerLData 1)`
and `LSeries (f.symmPowerCoeff 1)` have the same logarithmic derivative. -/
theorem logDeriv_symmPowerLData_one_lFunction_eq_LSeries {N : ℕ} [NeZero N] {k : ℤ}
    (hk : 0 < k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {s : ℂ} (hs : 1 < s.re) :
    logDeriv (lFunction (f.symmPowerLData 1)) s =
      logDeriv (LSeries (f.symmPowerCoeff 1)) s := by
  refine logDeriv_congr_nhds ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
  simpa only [HeckeRing.GL2.Newform.symmPowerLData_coeff] using
    HasDirichletAgreement.lFunction_eq_LSeries
      (f.symmPowerLData_one_hasDirichletAgreement hk hχ)
      (f.symmPowerLData_one_hasMeromorphicContinuation hk hχ) hz (by simp)
      (f.symmPowerLData_gammaFactor_ne_zero_of_re_pos hk 1 (by linarith))

/-- Explicit decomposition of `-logDeriv (DirichletCharacter.LFunctionTrivChar N) s` on
`1 < s.re` into `-logDeriv riemannZeta s` minus the finite ramified prime sum. -/
theorem neg_logDeriv_LFunctionTrivChar_eq {N : ℕ} [NeZero N] {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (DirichletCharacter.LFunctionTrivChar N) s =
      -logDeriv riemannZeta s -
        ∑ p ∈ N.primeFactors, (Real.log p : ℂ) / ((p : ℂ) ^ s - 1) := by
  let g : ℕ → ℂ → ℂ := fun p z ↦ 1 - (1 : ℂ) * (p : ℂ) ^ (-z)
  let P : ℂ → ℂ := fun z ↦ ∏ p ∈ N.primeFactors, g p z
  have hev : DirichletCharacter.LFunctionTrivChar N =ᶠ[𝓝 s] fun z ↦ P z * riemannZeta z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    have hz1 : z ≠ 1 := by rintro rfl; norm_num at hz
    simpa only [P, g, one_mul] using DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz1
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hne : ∀ p ∈ N.primeFactors, g p s ≠ 0 := fun p hp ↦
    one_sub_mul_cpow_neg_ne_zero (Nat.prime_of_mem_primeFactors hp) (by simp) hs
  have hdiff : ∀ p ∈ N.primeFactors, DifferentiableAt ℂ (g p) s := fun p hp ↦
    (hasDerivAt_one_sub_mul_cpow_neg (Nat.prime_of_mem_primeFactors hp) 1 s).differentiableAt
  rw [logDeriv_congr_nhds hev, logDeriv_fun_mul s (Finset.prod_ne_zero_iff.mpr hne)
      (riemannZeta_ne_zero_of_one_lt_re hs) (differentiableAt_finset_prod_apply _ g hdiff)
      (differentiableAt_riemannZeta hs1), logDeriv_fun_prod hne hdiff]
  have hsum : ∑ p ∈ N.primeFactors, logDeriv (g p) s =
      ∑ p ∈ N.primeFactors, (Real.log p : ℂ) / ((p : ℂ) ^ s - 1) :=
    Finset.sum_congr rfl fun p hp ↦ by
      have hpp := Nat.prime_of_mem_primeFactors hp
      rw [logDeriv_apply, (hasDerivAt_one_sub_mul_cpow_neg hpp 1 s).deriv,
        badPrime_logDeriv_term_inv hpp one_ne_zero (by simp) hs, inv_one, mul_one]
  rw [hsum]; ring

private lemma LFunctionTrivChar_ne_zero_and_diff {N : ℕ} [NeZero N] {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunctionTrivChar N s ≠ 0 ∧
      DifferentiableAt ℂ (DirichletCharacter.LFunctionTrivChar N) s := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  refine ⟨?_, ?_⟩
  · rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
      simpa using one_sub_mul_cpow_neg_ne_zero
        (Nat.prime_of_mem_primeFactors hp) (c := 1) (by simp) hs)
      (riemannZeta_ne_zero_of_one_lt_re hs)
  · refine ((differentiableAt_finset_prod_apply N.primeFactors
      (fun p (z : ℂ) ↦ 1 - (1 : ℂ) * (p : ℂ) ^ (-z)) fun p hp ↦
        (hasDerivAt_one_sub_mul_cpow_neg
          (Nat.prime_of_mem_primeFactors hp) 1 s).differentiableAt).mul
      (differentiableAt_riemannZeta hs1)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    have hz1 : z ≠ 1 := by rintro rfl; norm_num at hz
    simp only [Pi.mul_apply, one_mul,
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz1]

private lemma symmPowerLData_lFunction_ne_zero_of_one_lt_re {N : ℕ} [NeZero N]
    (hN : Squarefree N) {k : ℤ} (hk : 0 < k) (hkeven : Even k)
    (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) (m : ℕ) (hm : 1 ≤ m) {s : ℂ}
    (hs : 1 < s.re) : lFunction (f.symmPowerLData m) s ≠ 0 := by
  have hk2 := two_le_of_pos_even hk hkeven
  rw [f.symmPowerLData_lFunction_eq_LSeries hN hk2 hkeven hχ hm hs]
  exact f.LSeries_symmPowerCoeff_ne_zero_of_two_le hk2 m hs

private lemma bad_symmPowerCoeff_ne_and_norm {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {p : ℕ} (hp : p ∈ N.primeFactors) :
    f.symmPowerCoeff 1 p ≠ 0 ∧ ‖f.symmPowerCoeff 1 p‖ ≤ 1 ∧
      (f.symmPowerCoeff 1 p) ^ 2 ≠ 0 ∧ ‖(f.symmPowerCoeff 1 p) ^ 2‖ ≤ 1 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hsq := symmPowerCoeff_one_prime_sq_of_dvd hN f hχ hpp (Nat.dvd_of_mem_primeFactors hp)
  have hc2_ne : (f.symmPowerCoeff 1 p) ^ 2 ≠ 0 := by
    rw [hsq]; exact inv_ne_zero (Nat.cast_ne_zero.mpr hpp.ne_zero)
  have hc_le : ‖f.symmPowerCoeff 1 p‖ ≤ 1 := by
    rw [norm_symmPowerCoeff_one_prime_of_dvd hN f hχ hpp (Nat.dvd_of_mem_primeFactors hp)]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hpp.pos))
  have hc2_le : ‖(f.symmPowerCoeff 1 p) ^ 2‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc_le
  exact ⟨fun h0 ↦ hc2_ne (by simp [h0]), hc_le, hc2_ne, hc2_le⟩

/-- Explicit factorization of `-logDeriv (auxLFunction f 2) s` on `1 < s.re`. -/
theorem neg_logDeriv_auxLFunction_two {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (auxLFunction f 2) s =
      -logDeriv (DirichletCharacter.LFunctionTrivChar N) s -
        logDeriv (lFunction (f.symmPowerLData 2)) s := by
  obtain ⟨hχ_ne, hχ_diff⟩ := LFunctionTrivChar_ne_zero_and_diff (N := N) hs
  have hf2 : auxLFunction f 2 =
      fun z ↦ DirichletCharacter.LFunctionTrivChar N z * lFunction (f.symmPowerLData 2) z := rfl
  rw [hf2, logDeriv_fun_mul s hχ_ne
    (symmPowerLData_lFunction_ne_zero_of_one_lt_re hN hk hkeven f hχ 2 (by norm_num) hs) hχ_diff
    (f.differentiable_symmPowerLData_lFunction hN (two_le_of_pos_even hk hkeven)
      hkeven hχ (m := 2) (by norm_num) s)]; ring

/-- Explicit factorization of `-logDeriv (auxLFunction f 3) s` on `1 < s.re`. -/
theorem neg_logDeriv_auxLFunction_three {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (auxLFunction f 3) s =
      -2 * logDeriv (lFunction (f.symmPowerLData 1)) s -
        logDeriv (lFunction (f.symmPowerLData 3)) s -
        ∑ p ∈ N.primeFactors,
          2 * (Real.log p : ℂ) / ((p : ℂ) ^ s * (f.symmPowerCoeff 1 p)⁻¹ - 1) := by
  have hk2 := two_le_of_pos_even hk hkeven
  have hL3_ne :=
    symmPowerLData_lFunction_ne_zero_of_one_lt_re hN hk hkeven f hχ 3 (by norm_num) hs
  have hL1_ne := symmPowerLData_lFunction_ne_zero_of_one_lt_re hN hk hkeven f hχ 1 le_rfl hs
  have hL3_diff :=
    f.differentiable_symmPowerLData_lFunction hN hk2 hkeven hχ (m := 3) (by norm_num) s
  have hL1_diff := f.differentiable_symmPowerLData_one_lFunction hk hχ s
  let A : ℂ → ℂ := fun z ↦
    lFunction (f.symmPowerLData 3) z * (lFunction (f.symmPowerLData 1) z) ^ 2
  let g : ℕ → ℂ → ℂ := fun p z ↦ (1 - f.symmPowerCoeff 1 p * (p : ℂ) ^ (-z)) ^ 2
  let P : ℂ → ℂ := fun z ↦ ∏ p ∈ N.primeFactors, g p z
  have hg_ne : ∀ p ∈ N.primeFactors, g p s ≠ 0 := fun p hp ↦ pow_ne_zero 2
    (one_sub_mul_cpow_neg_ne_zero (Nat.prime_of_mem_primeFactors hp)
      (bad_symmPowerCoeff_ne_and_norm hN f hχ hp).2.1 hs)
  have hg_diff : ∀ p ∈ N.primeFactors, DifferentiableAt ℂ (g p) s := fun p hp ↦
    ((hasDerivAt_one_sub_mul_cpow_neg
      (Nat.prime_of_mem_primeFactors hp) _ s).differentiableAt).pow 2
  have hA_ne : A s ≠ 0 := mul_ne_zero hL3_ne (pow_ne_zero 2 hL1_ne)
  have hf3 : auxLFunction f 3 = fun z ↦ A z * P z := rfl
  rw [hf3, logDeriv_fun_mul (f := A) (g := P) s hA_ne (Finset.prod_ne_zero_iff.mpr hg_ne)
      (hL3_diff.mul (hL1_diff.pow 2)) (differentiableAt_finset_prod_apply _ g hg_diff),
    logDeriv_fun_mul (f := lFunction (f.symmPowerLData 3))
      (g := fun z ↦ (lFunction (f.symmPowerLData 1) z) ^ 2) s hL3_ne (pow_ne_zero 2 hL1_ne)
      hL3_diff (hL1_diff.pow 2),
    logDeriv_fun_pow hL1_diff 2, logDeriv_fun_prod hg_ne hg_diff]
  have hsum : ∑ p ∈ N.primeFactors, logDeriv (g p) s =
      ∑ p ∈ N.primeFactors,
        2 * (Real.log p : ℂ) / ((p : ℂ) ^ s * (f.symmPowerCoeff 1 p)⁻¹ - 1) :=
    Finset.sum_congr rfl fun p hp ↦ by
      have hpp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨hc_ne, hc_le, -, -⟩ := bad_symmPowerCoeff_ne_and_norm hN f hχ hp
      dsimp only [g]
      rw [logDeriv_fun_pow (hasDerivAt_one_sub_mul_cpow_neg hpp _ s).differentiableAt 2,
        logDeriv_apply, (hasDerivAt_one_sub_mul_cpow_neg hpp _ s).deriv,
        badPrime_logDeriv_term_inv hpp hc_ne hc_le hs, mul_div_assoc']; norm_num
  rw [hsum]; push_cast; ring

/-- Explicit factorization of `-logDeriv (auxLFunction f 4) s` on `1 < s.re`. -/
theorem neg_logDeriv_auxLFunction_four {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (auxLFunction f 4) s =
      -2 * logDeriv (DirichletCharacter.LFunctionTrivChar N) s -
        3 * logDeriv (lFunction (f.symmPowerLData 2)) s -
        logDeriv (lFunction (f.symmPowerLData 4)) s -
        ∑ p ∈ N.primeFactors, 3 * (Real.log p : ℂ) / ((p : ℂ) ^ (s + 1) - 1) := by
  have hk2 := two_le_of_pos_even hk hkeven
  obtain ⟨hχ_ne, hχ_diff⟩ := LFunctionTrivChar_ne_zero_and_diff (N := N) hs
  have hL2_ne :=
    symmPowerLData_lFunction_ne_zero_of_one_lt_re hN hk hkeven f hχ 2 (by norm_num) hs
  have hL2_diff :=
    f.differentiable_symmPowerLData_lFunction hN hk2 hkeven hχ (m := 2) (by norm_num) s
  have hL4_ne :=
    symmPowerLData_lFunction_ne_zero_of_one_lt_re hN hk hkeven f hχ 4 (by norm_num) hs
  have hL4_diff :=
    f.differentiable_symmPowerLData_lFunction hN hk2 hkeven hχ (m := 4) (by norm_num) s
  let A₁ : ℂ → ℂ := fun z ↦
    (DirichletCharacter.LFunctionTrivChar N z) ^ 2 * (lFunction (f.symmPowerLData 2) z) ^ 3
  let A₂ : ℂ → ℂ := fun z ↦ A₁ z * lFunction (f.symmPowerLData 4) z
  let g : ℕ → ℂ → ℂ := fun p z ↦ (1 - (f.symmPowerCoeff 1 p) ^ 2 * (p : ℂ) ^ (-z)) ^ 3
  let P : ℂ → ℂ := fun z ↦ ∏ p ∈ N.primeFactors, g p z
  have hg_ne : ∀ p ∈ N.primeFactors, g p s ≠ 0 := fun p hp ↦ pow_ne_zero 3
    (one_sub_mul_cpow_neg_ne_zero (Nat.prime_of_mem_primeFactors hp)
      (bad_symmPowerCoeff_ne_and_norm hN f hχ hp).2.2.2 hs)
  have hg_diff : ∀ p ∈ N.primeFactors, DifferentiableAt ℂ (g p) s := fun p hp ↦
    ((hasDerivAt_one_sub_mul_cpow_neg
      (Nat.prime_of_mem_primeFactors hp) _ s).differentiableAt).pow 3
  have hA₁_ne : A₁ s ≠ 0 := mul_ne_zero (pow_ne_zero 2 hχ_ne) (pow_ne_zero 3 hL2_ne)
  have hA₁_diff : DifferentiableAt ℂ A₁ s := (hχ_diff.pow 2).mul (hL2_diff.pow 3)
  have hA₂_ne : A₂ s ≠ 0 := mul_ne_zero hA₁_ne hL4_ne
  have hf4 : auxLFunction f 4 = fun z ↦ A₂ z * P z := rfl
  rw [hf4, logDeriv_fun_mul (f := A₂) (g := P) s hA₂_ne (Finset.prod_ne_zero_iff.mpr hg_ne)
      (hA₁_diff.mul hL4_diff) (differentiableAt_finset_prod_apply _ g hg_diff),
    logDeriv_fun_mul (f := A₁) (g := lFunction (f.symmPowerLData 4)) s hA₁_ne hL4_ne
      hA₁_diff hL4_diff,
    logDeriv_fun_mul (f := fun z ↦ (DirichletCharacter.LFunctionTrivChar N z) ^ 2)
      (g := fun z ↦ (lFunction (f.symmPowerLData 2) z) ^ 3) s
      (pow_ne_zero 2 hχ_ne) (pow_ne_zero 3 hL2_ne) (hχ_diff.pow 2) (hL2_diff.pow 3),
    logDeriv_fun_pow hχ_diff 2, logDeriv_fun_pow hL2_diff 3, logDeriv_fun_prod hg_ne hg_diff]
  have hsum : ∑ p ∈ N.primeFactors, logDeriv (g p) s =
      ∑ p ∈ N.primeFactors, 3 * (Real.log p : ℂ) / ((p : ℂ) ^ (s + 1) - 1) :=
    Finset.sum_congr rfl fun p hp ↦ by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
      obtain ⟨-, -, hc2_ne, hc2_le⟩ := bad_symmPowerCoeff_ne_and_norm hN f hχ hp
      have hpow_p : (p : ℂ) ^ s * ((f.symmPowerCoeff 1 p) ^ 2)⁻¹ = (p : ℂ) ^ (s + 1) := by
        rw [symmPowerCoeff_one_prime_sq_of_dvd hN f hχ hpp (Nat.dvd_of_mem_primeFactors hp),
          inv_inv, Complex.cpow_add _ _ hp0, Complex.cpow_one]
      dsimp only [g]
      rw [logDeriv_fun_pow (hasDerivAt_one_sub_mul_cpow_neg hpp _ s).differentiableAt 3,
        logDeriv_apply, (hasDerivAt_one_sub_mul_cpow_neg hpp _ s).deriv,
        badPrime_logDeriv_term_inv hpp hc2_ne hc2_le hs, hpow_p, mul_div_assoc']; norm_num
  rw [hsum]; push_cast; ring

private lemma hasSum_badPrime_sum {N : ℕ} (c : ℕ → ℂ)
    (hc : ∀ p ∈ N.primeFactors, c p ≠ 0 ∧ ‖c p‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) *
        ∑ p ∈ N.primeFactors, badPrimeSeriesCoeff p (c p) n) s)
      (∑ p ∈ N.primeFactors, (Real.log p : ℂ) / ((p : ℂ) ^ s * (c p)⁻¹ - 1)) := by
  refine (hasSum_sum fun p hp ↦ hasSum_badPrimeSeriesCoeff
    (Nat.prime_of_mem_primeFactors hp) (hc p hp).1 (hc p hp).2 hs).congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn; · simp
  simp only [LSeries.term_of_ne_zero hn, Finset.mul_sum, Finset.sum_div]

private lemma hasSum_term_add {a b : ℕ → ℂ} {s A B : ℂ}
    (ha : HasSum (LSeries.term a s) A) (hb : HasSum (LSeries.term b s) B) :
    HasSum (LSeries.term (fun n ↦ a n + b n) s) (A + B) :=
  (ha.add hb).congr_fun fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [LSeries.term_of_ne_zero hn, add_div]

private lemma hasSum_term_sub {a b : ℕ → ℂ} {s A B : ℂ}
    (ha : HasSum (LSeries.term a s) A) (hb : HasSum (LSeries.term b s) B) :
    HasSum (LSeries.term (fun n ↦ a n - b n) s) (A - B) :=
  (ha.sub hb).congr_fun fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [LSeries.term_of_ne_zero hn, sub_div]

private lemma hasSum_term_const_mul (c : ℂ) {a : ℕ → ℂ} {s A : ℂ}
    (ha : HasSum (LSeries.term a s) A) :
    HasSum (LSeries.term (fun n ↦ c * a n) s) (c * A) :=
  (ha.mul_left c).congr_fun fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [LSeries.term_of_ne_zero hn, mul_div_assoc]

private lemma hasSum_term_congr {a b : ℕ → ℂ} {s A : ℂ}
    (hb : HasSum (LSeries.term b s) A) (h : ∀ n, a n = b n) :
    HasSum (LSeries.term a s) A := by
  rw [show a = b from funext h]; exact hb

private lemma hasSum_neg_logDeriv_LFunctionTrivChar {N : ℕ} [NeZero N] {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) *
        (1 - ∑ p ∈ N.primeFactors, badPrimeSeriesCoeff p 1 n)) s)
      (-logDeriv (DirichletCharacter.LFunctionTrivChar N) s) := by
  have hzeta : HasSum (LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s)
      (-logDeriv riemannZeta s) := by
    rw [logDeriv_apply, ← neg_div,
      ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
    exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).hasSum
  have hbad := hasSum_badPrime_sum (N := N) (fun _ ↦ 1) (fun _ _ ↦ ⟨one_ne_zero, by simp⟩) hs
  simp only [inv_one, mul_one] at hbad
  rw [neg_logDeriv_LFunctionTrivChar_eq hs]
  exact hasSum_term_congr (hasSum_term_sub hzeta hbad) fun n ↦ by ring

private lemma sum_badPrimeSeriesCoeff_prime_pow {N : ℕ} [NeZero N] (c : ℕ → ℂ) {p l : ℕ}
    (hp : p.Prime) (hl : 1 ≤ l) :
    ∑ q ∈ N.primeFactors, badPrimeSeriesCoeff q (c q) (p ^ l) =
      if p.Coprime N then 0 else (c p) ^ l := by
  have hl0 : l ≠ 0 := by omega
  have hpf : (p ^ l).primeFactors = {p} := by rw [Nat.primeFactors_pow p hl0, hp.primeFactors]
  have hfac : (p ^ l).factorization p = l := by
    rw [hp.factorization_pow, Finsupp.single_eq_same]
  split_ifs with hpN
  · refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hne : ({p} : Finset ℕ) ≠ {q} := fun heq ↦ by
      have hpq := Finset.singleton_injective heq; subst hpq
      exact (hp.dvd_iff_not_coprime.mp (Nat.dvd_of_mem_primeFactors hq)) hpN
    simp [badPrimeSeriesCoeff, hpf, hne]
  · rw [Finset.sum_eq_single p]
    · dsimp only [badPrimeSeriesCoeff]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hpf).elim, hfac]
    · intro q _ hqp
      have hne : ({p} : Finset ℕ) ≠ {q} := fun heq ↦ hqp.symm (Finset.singleton_injective heq)
      simp [badPrimeSeriesCoeff, hpf, hne]
    · exact fun hnot ↦ (hnot (Nat.mem_primeFactors.mpr
        ⟨hp, hp.dvd_iff_not_coprime.mpr hpN, NeZero.ne N⟩)).elim

private lemma hasSum_neg_logDeriv_symmPowerLData {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    (m : ℕ) (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) *
        f.symmPowerLogDerivCoeff m n) s)
      (-logDeriv (lFunction (f.symmPowerLData m)) s) := by
  have hk2 := two_le_of_pos_even hk hkeven
  rw [logDeriv_symmPowerLData_lFunction_eq_LSeries hN hk hkeven f hχ hm hs,
    f.neg_logDeriv_LSeries_symmPowerCoeff_eq_of_two_le hk2 m hs]
  exact hasSum_term_congr
    (f.LSeriesSummable_symmPowerLogDerivCoeff_mul_vonMangoldt_of_two_le hk2 m hs).hasSum
    fun n ↦ mul_comm _ _

/-- Lemma 2.1: logarithmic-derivative Dirichlet series identity for the
auxiliary $L$-functions ($0 \le m \le 4$): on `1 < s.re`, `-logDeriv (auxLFunction f m) s` equals
$\sum_{n \ge 1} \Lambda(n) \Lambda_f(n)^m n^{-s}$. -/
theorem neg_logDeriv_auxLFunction_eq_LSeries {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {m : ℕ} (hm : m ≤ 4) {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (auxLFunction f m) s =
      LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) * auxLogDerivCoeff f m n) s := by
  suffices h : HasSum (LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) *
      auxLogDerivCoeff f m n) s) (-logDeriv (auxLFunction f m) s) from h.tsum_eq.symm
  have hsat_good : ∀ {p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) {α β : ℂ},
      f.unitarySatakeParameters p = {α, β} → ∀ l : ℕ, α ^ l * β ^ l = 1 := by
    intro p hp hpN α β hpair l
    obtain ⟨-, hprod⟩ := (f.unitarySatakeParameters_eq_pair_iff hp.ne_zero).mp hpair
    rw [← mul_pow, hprod, f.dirichletLift_apply_of_coprime hpN, hχ, MonoidHom.one_apply,
      Units.val_one, one_pow]
  have hsat_bad : ∀ {p : ℕ}, ¬ p.Coprime N →
      f.unitarySatakeParameters p = {f.symmPowerCoeff 1 p, 0} := fun {p} hp ↦ by
    rw [f.unitarySatakeParameters_of_not_coprime hp, f.symmPowerCoeff_one_eq_unitary p]
  have hsym_eval : ∀ (r : ℕ) {p l : ℕ} (hp : p.Prime) (hl : 1 ≤ l) {α β : ℂ},
      f.unitarySatakeParameters p = {α, β} →
      f.symmPowerLogDerivCoeff r (p ^ l) =
        ∑ j ∈ Finset.range (r + 1), (α ^ l) ^ (r - j) * (β ^ l) ^ j := by
    intro r p l hp hl α β hpair
    rw [f.symmPowerLogDerivCoeff_of_eq_pair r hp hl hpair]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, ← pow_mul, mul_comm l, mul_comm l]
  interval_cases m
  · have hf0 : auxLFunction f 0 = riemannZeta := rfl
    rw [hf0, logDeriv_apply, ← neg_div,
      ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
    exact hasSum_term_congr (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).hasSum
      fun n ↦ by simp
  · have hf1 : auxLFunction f 1 = lFunction (f.symmPowerLData 1) := rfl
    rw [hf1]
    exact hasSum_term_congr (hasSum_neg_logDeriv_symmPowerLData hN hk hkeven f hχ 1 le_rfl hs)
      fun n ↦ by simp
  · rw [neg_logDeriv_auxLFunction_two hN hk hkeven f hχ hs, sub_eq_add_neg]
    refine hasSum_term_congr (hasSum_term_add (hasSum_neg_logDeriv_LFunctionTrivChar (N := N) hs)
      (hasSum_neg_logDeriv_symmPowerLData hN hk hkeven f hχ 2 (by norm_num) hs)) fun n ↦ ?_
    by_cases hp : IsPrimePow n
    · obtain ⟨p, l, hpp, hl, rfl⟩ := (isPrimePow_nat_iff n).mp hp
      rw [sum_badPrimeSeriesCoeff_prime_pow (fun _ ↦ 1) hpp hl]
      split_ifs with hpN
      · obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
        have hAB := hsat_good hpp hpN hpair l
        rw [auxLogDerivCoeff_apply, hsym_eval 2 hpp hl hpair, hsym_eval 1 hpp hl hpair]
        generalize α ^ l = A, β ^ l = B at hAB ⊢
        simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
        linear_combination (ArithmeticFunction.vonMangoldt (p ^ l) : ℂ) * hAB
      · simp only [auxLogDerivCoeff_apply, hsym_eval 2 hpp hl (hsat_bad hpN),
          hsym_eval 1 hpp hl (hsat_bad hpN), Finset.sum_range_succ, Finset.range_one,
          Finset.sum_singleton, one_pow, zero_pow (by omega : l ≠ 0)]; ring
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]; simp
  · have h3_eq : -logDeriv (auxLFunction f 3) s =
        ((2 : ℂ) * (-logDeriv (lFunction (f.symmPowerLData 1)) s) +
          (-logDeriv (lFunction (f.symmPowerLData 3)) s)) -
          (2 : ℂ) * ∑ p ∈ N.primeFactors,
            (Real.log p : ℂ) / ((p : ℂ) ^ s * (f.symmPowerCoeff 1 p)⁻¹ - 1) := by
      rw [neg_logDeriv_auxLFunction_three hN hk hkeven f hχ hs, Finset.mul_sum,
        Finset.sum_congr rfl fun _ _ ↦ mul_div_assoc' _ _ _]; ring
    rw [h3_eq]
    have hbad3 := hasSum_badPrime_sum (N := N) (f.symmPowerCoeff 1) (fun p hp ↦
      ⟨(bad_symmPowerCoeff_ne_and_norm hN f hχ hp).1,
        (bad_symmPowerCoeff_ne_and_norm hN f hχ hp).2.1⟩) hs
    refine hasSum_term_congr (hasSum_term_sub (hasSum_term_add (hasSum_term_const_mul 2
      (hasSum_neg_logDeriv_symmPowerLData hN hk hkeven f hχ 1 le_rfl hs))
      (hasSum_neg_logDeriv_symmPowerLData hN hk hkeven f hχ 3 (by norm_num) hs))
      (hasSum_term_const_mul 2 hbad3)) fun n ↦ ?_
    by_cases hp : IsPrimePow n
    · obtain ⟨p, l, hpp, hl, rfl⟩ := (isPrimePow_nat_iff n).mp hp
      rw [sum_badPrimeSeriesCoeff_prime_pow (f.symmPowerCoeff 1) hpp hl]
      split_ifs with hpN
      · obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
        have hAB := hsat_good hpp hpN hpair l
        rw [auxLogDerivCoeff_apply, hsym_eval 3 hpp hl hpair, hsym_eval 1 hpp hl hpair]
        generalize α ^ l = A, β ^ l = B at hAB ⊢
        simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
        linear_combination 2 * (ArithmeticFunction.vonMangoldt (p ^ l) : ℂ) * (A + B) * hAB
      · simp only [auxLogDerivCoeff_apply, hsym_eval 3 hpp hl (hsat_bad hpN),
          hsym_eval 1 hpp hl (hsat_bad hpN), Finset.sum_range_succ, Finset.range_one,
          Finset.sum_singleton, zero_pow (by omega : l ≠ 0)]; ring
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]; simp
  · have h4_eq : -logDeriv (auxLFunction f 4) s =
        (((2 : ℂ) * (-logDeriv (DirichletCharacter.LFunctionTrivChar N) s) +
          (3 : ℂ) * (-logDeriv (lFunction (f.symmPowerLData 2)) s)) +
          (-logDeriv (lFunction (f.symmPowerLData 4)) s)) -
          (3 : ℂ) * ∑ p ∈ N.primeFactors, (Real.log p : ℂ) / ((p : ℂ) ^ (s + 1) - 1) := by
      rw [neg_logDeriv_auxLFunction_four hN hk hkeven f hχ hs, Finset.mul_sum,
        Finset.sum_congr rfl fun _ _ ↦ mul_div_assoc' _ _ _]; ring
    rw [h4_eq]
    have hbad4 : HasSum (LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) *
        ∑ p ∈ N.primeFactors, badPrimeSeriesCoeff p ((f.symmPowerCoeff 1 p) ^ 2) n) s)
        (∑ p ∈ N.primeFactors, (Real.log p : ℂ) / ((p : ℂ) ^ (s + 1) - 1)) := by
      have hb := hasSum_badPrime_sum (N := N) (fun p ↦ (f.symmPowerCoeff 1 p) ^ 2) (fun p hp ↦
        ⟨(bad_symmPowerCoeff_ne_and_norm hN f hχ hp).2.2.1,
          (bad_symmPowerCoeff_ne_and_norm hN f hχ hp).2.2.2⟩) hs
      have hsum_eq : (∑ p ∈ N.primeFactors,
          (Real.log p : ℂ) / ((p : ℂ) ^ s * ((f.symmPowerCoeff 1 p) ^ 2)⁻¹ - 1)) =
          ∑ p ∈ N.primeFactors, (Real.log p : ℂ) / ((p : ℂ) ^ (s + 1) - 1) :=
        Finset.sum_congr rfl fun p hp ↦ by
          have hpp := Nat.prime_of_mem_primeFactors hp
          rw [symmPowerCoeff_one_prime_sq_of_dvd hN f hχ hpp
            (Nat.dvd_of_mem_primeFactors hp), inv_inv,
            Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hpp.ne_zero), Complex.cpow_one]
      exact hsum_eq ▸ hb
    refine hasSum_term_congr (hasSum_term_sub (hasSum_term_add (hasSum_term_add
      (hasSum_term_const_mul 2 (hasSum_neg_logDeriv_LFunctionTrivChar (N := N) hs))
      (hasSum_term_const_mul 3
        (hasSum_neg_logDeriv_symmPowerLData hN hk hkeven f hχ 2 (by norm_num) hs)))
      (hasSum_neg_logDeriv_symmPowerLData hN hk hkeven f hχ 4 (by norm_num) hs))
      (hasSum_term_const_mul 3 hbad4)) fun n ↦ ?_
    by_cases hp : IsPrimePow n
    · obtain ⟨p, l, hpp, hl, rfl⟩ := (isPrimePow_nat_iff n).mp hp
      rw [sum_badPrimeSeriesCoeff_prime_pow (fun _ ↦ 1) hpp hl,
        sum_badPrimeSeriesCoeff_prime_pow (fun q ↦ (f.symmPowerCoeff 1 q) ^ 2) hpp hl]
      split_ifs with hpN
      · obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
        have hAB := hsat_good hpp hpN hpair l
        rw [auxLogDerivCoeff_apply, hsym_eval 4 hpp hl hpair, hsym_eval 2 hpp hl hpair,
          hsym_eval 1 hpp hl hpair]
        generalize α ^ l = A, β ^ l = B at hAB ⊢
        simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
        linear_combination (ArithmeticFunction.vonMangoldt (p ^ l) : ℂ) *
          (2 + 5 * A * B + 3 * A ^ 2 + 3 * B ^ 2) * hAB
      · simp only [auxLogDerivCoeff_apply, hsym_eval 4 hpp hl (hsat_bad hpN),
          hsym_eval 2 hpp hl (hsat_bad hpN), hsym_eval 1 hpp hl (hsat_bad hpN),
          Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, one_pow,
          zero_pow (by omega : l ≠ 0)]; ring
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]; simp

/-! ### 4. Stechkin Differences $j_{f, n}(\sigma, t)$ and Ramified Prime Sums -/

/-- The Stechkin difference $j_{f, n}(\sigma, t)$ of `auxLFunction f n`. -/
noncomputable def stechkinDiff {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (n : ℕ) (σ t : ℝ) : ℝ :=
  ((1 / Real.sqrt 5 : ℂ) *
      logDeriv (auxLFunction f n) ((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I) -
    logDeriv (auxLFunction f n) ((σ : ℂ) + (t : ℂ) * Complex.I)).re

/-- Definitional expansion of `stechkinDiff`. -/
theorem stechkinDiff_def {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (n : ℕ) :
    stechkinDiff f n = fun (σ t : ℝ) ↦
      ((1 / Real.sqrt 5 : ℂ) *
          logDeriv (auxLFunction f n) ((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I) -
        logDeriv (auxLFunction f n) ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by rfl

/-- Pointwise evaluation of `stechkinDiff`. -/
@[simp] theorem stechkinDiff_apply {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (n : ℕ) (σ t : ℝ) :
    stechkinDiff f n σ t =
      ((1 / Real.sqrt 5 : ℂ) *
          logDeriv (auxLFunction f n) ((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I) -
        logDeriv (auxLFunction f n) ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by rfl

/-- Rewrite `stechkinDiff f n σ t` via `-(logDeriv (auxLFunction f n) ·).re` at `σ + i t` and
`σ₁ + i t`. -/
theorem stechkinDiff_eq_neg_re_sub {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (n : ℕ) (σ t : ℝ) :
    stechkinDiff f n σ t =
      -(logDeriv (auxLFunction f n) ((σ : ℂ) + (t : ℂ) * Complex.I)).re -
        (1 / Real.sqrt 5) *
          (-(logDeriv (auxLFunction f n)
            ((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I)).re) := by
  rw [stechkinDiff_apply, sub_re, ← Complex.ofReal_one, ← Complex.ofReal_div,
    Complex.re_ofReal_mul]; ring

private lemma re_term_vonMangoldt_mul_auxLogDerivCoeff {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) (n : ℕ) (σ t : ℝ) (r : ℕ) :
    (LSeries.term (fun r ↦ (ArithmeticFunction.vonMangoldt r : ℂ) * auxLogDerivCoeff f n r)
        ((σ : ℂ) + (t : ℂ) * Complex.I) r).re =
      ArithmeticFunction.vonMangoldt r * (1 / (r : ℝ) ^ σ) *
        (f.symmPowerLogDerivCoeff 1 r).re ^ n * Real.cos (t * Real.log r) := by
  rcases eq_or_ne r 0 with rfl | hr; · simp
  have hc_real : f.symmPowerLogDerivCoeff 1 r = ((f.symmPowerLogDerivCoeff 1 r).re : ℂ) :=
    Complex.ext rfl (by simpa using im_symmPowerLogDerivCoeff_eq_zero_of_χ_eq_one f hχ 1 r)
  have hexp_arg : (Real.log r : ℂ) * -((σ : ℂ) + (t : ℂ) * Complex.I) =
      ((Real.log r * (-σ) : ℝ) : ℂ) + ((-(t * Real.log r) : ℝ) : ℂ) * Complex.I := by
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring
  have hpow : ((r : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹ =
      (((r : ℝ) ^ (-σ) : ℝ) : ℂ) *
        Complex.exp (((-(t * Real.log r) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hr),
      show (r : ℂ) = ((r : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_log (Nat.cast_nonneg r),
      hexp_arg, Complex.exp_add, ← Complex.ofReal_exp,
      ← Real.rpow_def_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr))]
  conv_lhs =>
    rw [LSeries.term_of_ne_zero hr, auxLogDerivCoeff_apply, hc_real, ← Complex.ofReal_pow,
      div_eq_mul_inv, hpow]
  have hreal : (ArithmeticFunction.vonMangoldt r : ℂ) *
      (((f.symmPowerLogDerivCoeff 1 r).re ^ n : ℝ) : ℂ) * (((r : ℝ) ^ (-σ) : ℝ) : ℂ) =
      ((ArithmeticFunction.vonMangoldt r * (f.symmPowerLogDerivCoeff 1 r).re ^ n *
        (r : ℝ) ^ (-σ) : ℝ) : ℂ) := by push_cast; rfl
  rw [← mul_assoc, hreal, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
    Real.rpow_neg (Nat.cast_nonneg r), one_div]; ring

private lemma hasSum_stechkinDiff_term {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {n : ℕ} (hn : n ≤ 4) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    HasSum (fun r : ℕ ↦
        ArithmeticFunction.vonMangoldt r *
          (1 / (r : ℝ) ^ σ - 1 / (Real.sqrt 5 * (r : ℝ) ^ Real.stechkinSigma₁ σ)) *
          (f.symmPowerLogDerivCoeff 1 r).re ^ n * Real.cos (t * Real.log r))
      (stechkinDiff f n σ t) := by
  have hk2 := two_le_of_pos_even hk hkeven
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  let s₁ : ℂ := (Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * Complex.I
  have hs_re : 1 < s.re := by simp [s, hσ]
  have hs₁_re : 1 < s₁.re := by simp [s₁, hσ.trans (Real.lt_stechkinSigma₁ σ)]
  have hpoint : ∀ z : ℂ, 1 < z.re → HasSum (fun r : ℕ ↦
      (LSeries.term (fun r ↦ (ArithmeticFunction.vonMangoldt r : ℂ) * auxLogDerivCoeff f n r)
        z r).re) (-(logDeriv (auxLFunction f n) z).re) := fun z hz ↦ by
    have heq :=
      congrArg Complex.re (neg_logDeriv_auxLFunction_eq_LSeries hN hk hkeven f hχ hn hz)
    rw [neg_re] at heq; rw [heq]
    exact Complex.reCLM.hasSum
      (LSeriesSummable_vonMangoldt_mul_auxLogDerivCoeff hk2 f n hz).hasSum
  rw [stechkinDiff_eq_neg_re_sub]
  refine ((hpoint s hs_re).sub
    ((hpoint s₁ hs₁_re).mul_left (1 / Real.sqrt 5))).congr_fun fun r ↦ ?_
  dsimp only [s, s₁]
  rw [re_term_vonMangoldt_mul_auxLogDerivCoeff f hχ n σ t r,
    re_term_vonMangoldt_mul_auxLogDerivCoeff f hχ n (Real.stechkinSigma₁ σ) t r]; ring

/-- Real Dirichlet-series expansion of `stechkinDiff f n σ t` on `1 < σ` for `n ≤ 4`. -/
theorem stechkinDiff_eq_tsum {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {n : ℕ} (hn : n ≤ 4) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    stechkinDiff f n σ t =
      ∑' r : ℕ,
        ArithmeticFunction.vonMangoldt r *
          (1 / (r : ℝ) ^ σ - 1 / (Real.sqrt 5 * (r : ℝ) ^ Real.stechkinSigma₁ σ)) *
          (f.symmPowerLogDerivCoeff 1 r).re ^ n * Real.cos (t * Real.log r) :=
  (hasSum_stechkinDiff_term hN hk hkeven f hχ hn hσ t).tsum_eq.symm

/-- The ramified prime sum $s(N)$. -/
noncomputable def ramifiedSumS (N : ℕ) (σ : ℝ) : ℝ :=
  ∑ p ∈ N.primeFactors, Real.log p *
    (1 / ((p : ℝ) ^ σ - 1) - 1 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1)))

/-- Definitional expansion of `ramifiedSumS`. -/
theorem ramifiedSumS_def (N : ℕ) :
    ramifiedSumS N = fun σ ↦ ∑ p ∈ N.primeFactors, Real.log p *
      (1 / ((p : ℝ) ^ σ - 1) -
        1 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1))) := by rfl

/-- Pointwise evaluation of `ramifiedSumS`. -/
@[simp] theorem ramifiedSumS_apply (N : ℕ) (σ : ℝ) :
    ramifiedSumS N σ = ∑ p ∈ N.primeFactors, Real.log p *
      (1 / ((p : ℝ) ^ σ - 1) -
        1 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1))) := by rfl

/-- The ramified prime sum $T(N, 1)$. -/
noncomputable def ramifiedSumT1 (N : ℕ) (σ : ℝ) : ℝ :=
  ∑ p ∈ N.primeFactors, Real.log p *
    (1 / ((p : ℝ) ^ σ - 1) + 1 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1)))

/-- Definitional expansion of `ramifiedSumT1`. -/
theorem ramifiedSumT1_def (N : ℕ) :
    ramifiedSumT1 N = fun σ ↦ ∑ p ∈ N.primeFactors, Real.log p *
      (1 / ((p : ℝ) ^ σ - 1) +
        1 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1))) := by rfl

/-- Pointwise evaluation of `ramifiedSumT1`. -/
@[simp] theorem ramifiedSumT1_apply (N : ℕ) (σ : ℝ) :
    ramifiedSumT1 N σ = ∑ p ∈ N.primeFactors, Real.log p *
      (1 / ((p : ℝ) ^ σ - 1) +
        1 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1))) := by rfl

/-- The ramified prime sum $R(N)$. -/
noncomputable def ramifiedSumR (N : ℕ) (σ : ℝ) : ℝ :=
  ∑ p ∈ N.primeFactors, 2 * Real.log p *
    (1 / ((p : ℝ) ^ (σ + 1 / 2) - 1) +
      1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1 / 2) - 1)))

/-- Definitional expansion of `ramifiedSumR`. -/
theorem ramifiedSumR_def (N : ℕ) :
    ramifiedSumR N = fun σ ↦ ∑ p ∈ N.primeFactors, 2 * Real.log p *
      (1 / ((p : ℝ) ^ (σ + 1 / 2) - 1) +
        1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1 / 2) - 1))) := by rfl

/-- Pointwise evaluation of `ramifiedSumR`. -/
@[simp] theorem ramifiedSumR_apply (N : ℕ) (σ : ℝ) :
    ramifiedSumR N σ = ∑ p ∈ N.primeFactors, 2 * Real.log p *
      (1 / ((p : ℝ) ^ (σ + 1 / 2) - 1) +
        1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1 / 2) - 1))) := by rfl

/-- The ramified prime sum $s_1(N)$. -/
noncomputable def ramifiedSumS1 (N : ℕ) (σ : ℝ) : ℝ :=
  ∑ p ∈ N.primeFactors, 3 * Real.log p *
    (1 / ((p : ℝ) ^ (σ + 1) - 1) -
      1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1)))

/-- Definitional expansion of `ramifiedSumS1`. -/
theorem ramifiedSumS1_def (N : ℕ) :
    ramifiedSumS1 N = fun σ ↦ ∑ p ∈ N.primeFactors, 3 * Real.log p *
      (1 / ((p : ℝ) ^ (σ + 1) - 1) -
        1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1))) := by rfl

/-- Pointwise evaluation of `ramifiedSumS1`. -/
@[simp] theorem ramifiedSumS1_apply (N : ℕ) (σ : ℝ) :
    ramifiedSumS1 N σ = ∑ p ∈ N.primeFactors, 3 * Real.log p *
      (1 / ((p : ℝ) ^ (σ + 1) - 1) -
        1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1))) := by rfl

/-- The ramified prime sum $R(N, 1)$. -/
noncomputable def ramifiedSumR1 (N : ℕ) (σ : ℝ) : ℝ :=
  ∑ p ∈ N.primeFactors, 3 * Real.log p *
    (1 / ((p : ℝ) ^ (σ + 1) - 1) +
      1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1)))

/-- Definitional expansion of `ramifiedSumR1`. -/
theorem ramifiedSumR1_def (N : ℕ) :
    ramifiedSumR1 N = fun σ ↦ ∑ p ∈ N.primeFactors, 3 * Real.log p *
      (1 / ((p : ℝ) ^ (σ + 1) - 1) +
        1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1))) := by rfl

/-- Pointwise evaluation of `ramifiedSumR1`. -/
@[simp] theorem ramifiedSumR1_apply (N : ℕ) (σ : ℝ) :
    ramifiedSumR1 N σ = ∑ p ∈ N.primeFactors, 3 * Real.log p *
      (1 / ((p : ℝ) ^ (σ + 1) - 1) +
        1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1))) := by rfl

private lemma ramifiedSumS_term_pos {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 < σ) :
    0 < Real.log p *
      (1 / ((p : ℝ) ^ σ - 1) - 1 / (Real.sqrt 5 * ((p : ℝ) ^ Real.stechkinSigma₁ σ - 1))) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpσ : 1 < (p : ℝ) ^ σ := Real.one_lt_rpow hp1 (by linarith)
  have hpσ_lt := Real.rpow_lt_rpow_of_exponent_lt hp1 (Real.lt_stechkinSigma₁ σ)
  have hsqrt5 : (1 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  exact mul_pos (Real.log_pos hp1)
    (sub_pos.mpr (one_div_lt_one_div_of_lt (sub_pos.mpr hpσ) (by nlinarith)))

/-- For `1 < σ` and any `N : ℕ`, `0 ≤ ramifiedSumS N σ`. -/
theorem ramifiedSumS_nonneg (N : ℕ) {σ : ℝ} (hσ : 1 < σ) : 0 ≤ ramifiedSumS N σ := by
  rw [ramifiedSumS_apply]
  exact Finset.sum_nonneg fun p hp ↦
    (ramifiedSumS_term_pos (Nat.prime_of_mem_primeFactors hp) hσ).le

/-- For `2 ≤ N` and `1 < σ`, `0 < ramifiedSumS N σ`. -/
theorem ramifiedSumS_pos {N : ℕ} (hN : 2 ≤ N) {σ : ℝ} (hσ : 1 < σ) : 0 < ramifiedSumS N σ := by
  rw [ramifiedSumS_apply]
  obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
  exact Finset.sum_pos (fun q hq ↦ ramifiedSumS_term_pos (Nat.prime_of_mem_primeFactors hq) hσ)
    ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩⟩

/-! ### 5. Quartic and Quadratic Trigonometric Positivity -/

/-- Cosine expansion coefficients $a_0, \dots, a_4$ of
$P(\theta) = \gamma (a + \cos \theta)^2 (b + \cos \theta)^2$ (`0` for $m \ge 5$). -/
noncomputable def quarticTrigCoeff (γ a b : ℝ) : ℕ → ℝ
  | 0 => (γ / 2) * (3 / 4 + 4 * a * b + b ^ 2 + a ^ 2 * (1 + 2 * b ^ 2))
  | 1 => (γ / 2) * (a + b) * (3 + 4 * a * b)
  | 2 => (γ / 2) * (1 + a ^ 2 + 4 * a * b + b ^ 2)
  | 3 => (γ / 2) * (a + b)
  | 4 => γ / 8
  | _ + 5 => 0

/-- Definitional expansion of `quarticTrigCoeff`. -/
theorem quarticTrigCoeff_def (γ a b : ℝ) :
    quarticTrigCoeff γ a b = fun m ↦ match m with
      | 0 => (γ / 2) * (3 / 4 + 4 * a * b + b ^ 2 + a ^ 2 * (1 + 2 * b ^ 2))
      | 1 => (γ / 2) * (a + b) * (3 + 4 * a * b)
      | 2 => (γ / 2) * (1 + a ^ 2 + 4 * a * b + b ^ 2)
      | 3 => (γ / 2) * (a + b)
      | 4 => γ / 8
      | _ + 5 => 0 := by
  ext m; rcases m with _ | _ | _ | _ | _ | m <;> rfl

/-- Evaluation of `quarticTrigCoeff` at $m = 0$. -/
@[simp] theorem quarticTrigCoeff_zero (γ a b : ℝ) :
    quarticTrigCoeff γ a b 0 =
      (γ / 2) * (3 / 4 + 4 * a * b + b ^ 2 + a ^ 2 * (1 + 2 * b ^ 2)) := by rfl

/-- Evaluation of `quarticTrigCoeff` at $m = 1$. -/
@[simp] theorem quarticTrigCoeff_one (γ a b : ℝ) :
    quarticTrigCoeff γ a b 1 = (γ / 2) * (a + b) * (3 + 4 * a * b) := by rfl

/-- Evaluation of `quarticTrigCoeff` at $m = 2$. -/
@[simp] theorem quarticTrigCoeff_two (γ a b : ℝ) :
    quarticTrigCoeff γ a b 2 = (γ / 2) * (1 + a ^ 2 + 4 * a * b + b ^ 2) := by rfl

/-- Evaluation of `quarticTrigCoeff` at $m = 3$. -/
@[simp] theorem quarticTrigCoeff_three (γ a b : ℝ) :
    quarticTrigCoeff γ a b 3 = (γ / 2) * (a + b) := by rfl

/-- Evaluation of `quarticTrigCoeff` at $m = 4$. -/
@[simp] theorem quarticTrigCoeff_four (γ a b : ℝ) :
    quarticTrigCoeff γ a b 4 = γ / 8 := by rfl

/-- For $m \ge 5$, `quarticTrigCoeff γ a b (m + 5) = 0`. -/
@[simp] theorem quarticTrigCoeff_add_five (γ a b : ℝ) (m : ℕ) :
    quarticTrigCoeff γ a b (m + 5) = 0 := by rfl

private lemma cos_four_mul (θ : ℝ) :
    Real.cos (4 * θ) = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := by
  rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.cos_two_mul]; ring

/-- Trigonometric expansion $\sum_{m = 0}^4 a_m \cos(m \theta) = \gamma (a + \cos \theta)^2
(b + \cos \theta)^2$. -/
theorem quarticTrigCoeff_sum_cos (γ a b θ : ℝ) :
    ∑ m ∈ Finset.range 5, quarticTrigCoeff γ a b m * Real.cos ((m : ℝ) * θ) =
      γ * (a + Real.cos θ) ^ 2 * (b + Real.cos θ) ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, quarticTrigCoeff_zero,
    quarticTrigCoeff_one, quarticTrigCoeff_two, quarticTrigCoeff_three, quarticTrigCoeff_four,
    Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Nat.cast_one, one_mul, Nat.cast_ofNat,
    Real.cos_two_mul, Real.cos_three_mul, cos_four_mul]; ring

private lemma stechkinWeight_nonneg (σ : ℝ) (r : ℕ) :
    0 ≤ ArithmeticFunction.vonMangoldt r *
      (1 / (r : ℝ) ^ σ - 1 / (Real.sqrt 5 * (r : ℝ) ^ Real.stechkinSigma₁ σ)) := by
  rcases eq_or_ne r 0 with rfl | hr0; · simp
  refine mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sub_nonneg.mpr ?_)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
  have hrσ_pos : 0 < (r : ℝ) ^ σ := Real.rpow_pos_of_pos (by linarith) σ
  have hr_le := Real.rpow_le_rpow_of_exponent_le hr1 (Real.lt_stechkinSigma₁ σ).le
  have hsqrt5 : (1 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  exact one_div_le_one_div_of_le hrσ_pos (by nlinarith)

/-- Quartic trigonometric positivity: for any `1 < σ` and `t, a, b : ℝ`, the twisted quartic
linear combination of Stechkin differences $j_{f, n}(\sigma, m t)$ is nonnegative. -/
theorem quartic_positivity {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ} (hk : 0 < k)
    (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {σ : ℝ} (hσ : 1 < σ)
    (t a b : ℝ) :
    let a₁ := quarticTrigCoeff 8 a b 1
    let a₂ := quarticTrigCoeff 8 a b 2
    let a₃ := quarticTrigCoeff 8 a b 3
    0 ≤ 8 * a ^ 2 * b ^ 2 * stechkinDiff f 0 σ 0 +
      (a₂ - 4) * stechkinDiff f 2 σ 0 + 3 * stechkinDiff f 4 σ 0 +
      (a₁ - 3 * a₃) * stechkinDiff f 1 σ t + 3 * a₃ * stechkinDiff f 3 σ t +
      (a₂ - 4) * stechkinDiff f 2 σ (2 * t) + 4 * stechkinDiff f 4 σ (2 * t) +
      a₃ * stechkinDiff f 3 σ (3 * t) + stechkinDiff f 4 σ (4 * t) := by
  intro a₁ a₂ a₃
  have hS := fun (n : ℕ) (hn : n ≤ 4) (u : ℝ) ↦
    hasSum_stechkinDiff_term hN hk hkeven f hχ hn hσ u
  have hcomb := (((((((((hS 0 (by norm_num) 0).mul_left (8 * a ^ 2 * b ^ 2)).add
    ((hS 2 (by norm_num) 0).mul_left (a₂ - 4))).add ((hS 4 (by norm_num) 0).mul_left 3)).add
    ((hS 1 (by norm_num) t).mul_left (a₁ - 3 * a₃))).add
    ((hS 3 (by norm_num) t).mul_left (3 * a₃))).add
    ((hS 2 (by norm_num) (2 * t)).mul_left (a₂ - 4))).add
    ((hS 4 (by norm_num) (2 * t)).mul_left 4)).add
    ((hS 3 (by norm_num) (3 * t)).mul_left a₃)).add (hS 4 (by norm_num) (4 * t))
  rw [← hcomb.tsum_eq]
  refine tsum_nonneg fun r ↦ ?_
  set w : ℝ := ArithmeticFunction.vonMangoldt r *
    (1 / (r : ℝ) ^ σ - 1 / (Real.sqrt 5 * (r : ℝ) ^ Real.stechkinSigma₁ σ))
  set lam : ℝ := (f.symmPowerLogDerivCoeff 1 r).re
  suffices h : 0 ≤ w * (8 * (a + lam * Real.cos (t * Real.log r)) ^ 2 *
      (b + lam * Real.cos (t * Real.log r)) ^ 2) by
    convert h using 1; dsimp only [a₁, a₂, a₃]
    rw [quarticTrigCoeff_one, quarticTrigCoeff_two, quarticTrigCoeff_three, zero_mul,
      Real.cos_zero, show 2 * t * Real.log r = 2 * (t * Real.log r) by ring,
      show 3 * t * Real.log r = 3 * (t * Real.log r) by ring,
      show 4 * t * Real.log r = 4 * (t * Real.log r) by ring,
      Real.cos_two_mul, Real.cos_three_mul, cos_four_mul]; ring
  exact mul_nonneg (stechkinWeight_nonneg σ r) (by positivity)

/-- Weighted quadratic positivity at $t = 0$: for any `1 < σ` and `u : ℝ`,
$0 \le u^2 j(\sigma, 0) + 2 u j_f(\sigma, 0) + j_{f, 2}(\sigma, 0)$. -/
theorem quadratic_positivity_weighted {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {σ : ℝ} (hσ : 1 < σ) (u : ℝ) :
    0 ≤ u ^ 2 * stechkinDiff f 0 σ 0 + 2 * u * stechkinDiff f 1 σ 0 +
      stechkinDiff f 2 σ 0 := by
  have h0 := (hasSum_stechkinDiff_term hN hk hkeven f hχ (by norm_num : 0 ≤ 4) hσ 0).mul_left
    (u ^ 2)
  have h1 := (hasSum_stechkinDiff_term hN hk hkeven f hχ (by norm_num : 1 ≤ 4) hσ 0).mul_left
    (2 * u)
  have h2 := hasSum_stechkinDiff_term hN hk hkeven f hχ (by norm_num : 2 ≤ 4) hσ 0
  rw [← ((h0.add h1).add h2).tsum_eq]
  refine tsum_nonneg fun r ↦ ?_
  set w : ℝ := ArithmeticFunction.vonMangoldt r *
    (1 / (r : ℝ) ^ σ - 1 / (Real.sqrt 5 * (r : ℝ) ^ Real.stechkinSigma₁ σ))
  set lam : ℝ := (f.symmPowerLogDerivCoeff 1 r).re
  suffices h : 0 ≤ w * (u + lam) ^ 2 by
    convert h using 1; rw [zero_mul, Real.cos_zero]; ring
  exact mul_nonneg (stechkinWeight_nonneg σ r) (sq_nonneg _)

/-- Quadratic positivity at $t = 0$: for any `1 < σ`,
$0 \le j(\sigma, 0) + 2 j_f(\sigma, 0) + j_{f, 2}(\sigma, 0)$. -/
theorem quadratic_positivity {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ} (hk : 0 < k)
    (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ stechkinDiff f 0 σ 0 + 2 * stechkinDiff f 1 σ 0 + stechkinDiff f 2 σ 0 := by
  simpa using quadratic_positivity_weighted hN hk hkeven f hχ hσ 1

end Papers.arxiv_2509_20873
