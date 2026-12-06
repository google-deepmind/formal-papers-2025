module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Boris Zilber (B. Zilber), "Dirac - von Neumann axioms in the setting of Continuous
Model Theory", arXiv:2511.01900, https://arxiv.org/abs/2511.01900. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2511_01900.DiracCalculus
public import Papers.arxiv_2511_01900.GaussSummation
public import Papers.arxiv_2511_01900.Ultraproduct

import Mathlib.Topology.Separation.Hausdorff

/-!
# Global and Local Gaussian Quantifiers (`arXiv:2511.01900`)

Formalizes the global discrete Gaussian sum vs. continuous Fresnel integral comparison, the
plane-wave Kronecker delta comparison, constant-predicate norm identities, local and global
pseudo-finite quantifiers, and equality of global and local quantifiers on `d`-dense subsets for
split Gaussian predicates in Sections 5.4–5.6 of Boris Zilber, *Dirac - von Neumann axioms in the
setting of Continuous Model Theory* (`afterDaxioms.tex`, lines
882–919, `arXiv:2511.01900`) under standard Lean axioms, together with a joint non-vacuity
instantiation and a counterexample on the global quantifier normalization prefactor.

## Source correspondence and errata

* Section 5.4 (`\label{gl}`, lines 882–898):
  `tendsto_globalGaussianSum_eq_fresnel_limit`, `tendsto_globalGaussianSum_Ico_eq_fresnel_limit`,
  `planeWavePeriodSum_Ioc_eq_kronecker`, `planeWavePeriodSum_Ico_eq_kronecker`,
  `constantGaussianSum_Ioc_eq`, `constantGaussianSum_Ico_eq`, `discFullQuantifier_const_one`.
* Sections 5.5–5.6 (`\label{local}`, lines 724–732, 900–919):
  `discLatticeGaussian`, `localWindowVal`, `localQuantifierVal`, `globalPeriodSumIoc`,
  `globalPeriodSumIco`, `globalQuantifierVal`, `globalQuantifierIcoVal`, `gaussianFresnelVal`,
  `globalQuantifier_eq_localQuantifier_on_dDense`,
  `globalQuantifier_eq_localQuantifier_evenSqFactorialSeq`,
  `exists_highlyDivisible_dDense_global_eq_local`.
* Errata: line 904 writes `(1 / √n) ∑ ψ(k)` for `E^glob_k ψ(k)`, whereas `\label{local}` (line
  724) and `\label{gla}` (line 889) weight sums by `dx = √(2π / n)`; using `1 / √n` omits `√(2π)`
  in `\label{Thm2}` (`unscaled_globalSum_ne_localQuantifier`).
-/

public section

namespace Papers.arxiv_2511_01900

open Complex Finset Filter MeasureTheory
open scoped ComplexConjugate Topology

/-! ### 1. Global Discrete Gaussian Sum vs. Continuous Fresnel Integral -/

private lemma latticeStep_eq_sqrt_two_pi_mul_inv (n : ℕ) :
    (latticeStep n : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (n : ℝ) : ℂ)⁻¹ := by
  rw [latticeStep_def, Real.sqrt_div Real.two_pi_pos.le, Complex.ofReal_div, div_eq_mul_inv]

private lemma sqrt_two_pi_mul_sqrt_div_eq {A D : ℕ} {a : ℚ} (hA : 0 < A) (hD : 0 < D)
    (ha : a = (A : ℚ) / D) :
    (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt ((D : ℝ) / A) : ℂ) =
      (Real.sqrt (2 * Real.pi / (a : ℝ)) : ℂ) := by
  have haR : (a : ℝ) = (A : ℝ) / D := by rw [ha]; push_cast; rfl
  have hAR : (A : ℝ) ≠ 0 := mod_cast hA.ne'; have hDR : (D : ℝ) ≠ 0 := mod_cast hD.ne'
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul Real.two_pi_pos.le, haR]; congr 2; field_simp

private lemma continuous_realLinearForm {r : ℕ} (bCoeff : Fin r → ℚ) :
    Continuous (realLinearForm bCoeff) := by rw [realLinearForm_def]; fun_prop

private lemma continuous_realQuadForm {r : ℕ} (cMat : Fin r → Fin r → ℚ) :
    Continuous (realQuadForm cMat) := by rw [realQuadForm_def]; fun_prop

private lemma continuous_contGaussianPred_uncurry {r : ℕ} (η : ℂ) (a : ℚ) (bCoeff : Fin r → ℚ)
    (cMat : Fin r → Fin r → ℚ) :
    Continuous
      (fun z : Fin (r + 1) → ℝ ↦ contGaussianPred η a bCoeff cMat (z 0) (Fin.tail z)) := by
  have htail : Continuous (fun z : Fin (r + 1) → ℝ ↦ Fin.tail z) :=
    continuous_pi fun i ↦ continuous_apply i.succ
  have hlin := (continuous_realLinearForm bCoeff).comp htail
  have hquad := (continuous_realQuadForm cMat).comp htail
  simp_rw [contGaussianPred_apply]; fun_prop

private lemma tendsto_ratLinearForm_mul_latticeStep {r : ℕ} {l : Filter ℕ} {nSeq : ℕ → ℕ}
    (bCoeff : Fin r → ℚ) {pSeq : (j : ℕ) → Fin r → ℤ} {y : Fin r → ℝ}
    (hy : Tendsto (fun j i ↦ latticeStep (nSeq j) * (pSeq j i : ℝ)) l (𝓝 y)) :
    Tendsto (fun j ↦ (latticeStep (nSeq j) : ℂ) * ((ratLinearForm bCoeff (pSeq j) : ℚ) : ℂ))
      l (𝓝 (realLinearForm bCoeff y : ℂ)) := by
  refine ((Complex.continuous_ofReal.tendsto _).comp
    (((continuous_realLinearForm bCoeff).tendsto y).comp hy)).congr fun j ↦ ?_
  simp only [Function.comp_apply, realLinearForm_apply, ratLinearForm_apply]
  push_cast; rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring

private lemma tendsto_ratQuadForm_mul_latticeStep_sq {r : ℕ} {l : Filter ℕ} {nSeq : ℕ → ℕ}
    (cMat : Fin r → Fin r → ℚ) {pSeq : (j : ℕ) → Fin r → ℤ} {y : Fin r → ℝ}
    (hy : Tendsto (fun j i ↦ latticeStep (nSeq j) * (pSeq j i : ℝ)) l (𝓝 y)) :
    Tendsto (fun j ↦ Complex.exp (-Real.pi * Complex.I *
      ((ratQuadForm cMat (pSeq j) : ℚ) : ℂ) / (nSeq j : ℂ)))
      l (𝓝 (Complex.exp (-Complex.I * (realQuadForm cMat y : ℂ) / 2))) := by
  have hcont : Continuous (fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) / 2)) :=
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).div_const 2)
  refine ((hcont.tendsto _).comp (((continuous_realQuadForm cMat).tendsto y).comp hy)).congr
    fun j ↦ ?_
  rcases Nat.eq_zero_or_pos (nSeq j) with hj0 | hj_pos
  · simp [hj0, latticeStep_def]
  · have hnC : (nSeq j : ℂ) ≠ 0 := mod_cast hj_pos.ne'
    have hsq : (latticeStep (nSeq j) : ℂ) ^ 2 = 2 * Real.pi / (nSeq j : ℂ) :=
      mod_cast latticeStep_sq (n := nSeq j)
    dsimp only [Function.comp_apply]; congr 1
    have hsum : ((realQuadForm cMat (fun i ↦ latticeStep (nSeq j) * (pSeq j i : ℝ)) : ℝ) : ℂ) =
        (latticeStep (nSeq j) : ℂ) ^ 2 * ((ratQuadForm cMat (pSeq j) : ℚ) : ℂ) := by
      rw [realQuadForm_apply, ratQuadForm_apply]; push_cast; rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [mul_sum]; exact sum_congr rfl fun m _ ↦ by ring
    rw [hsum, hsq]; field_simp

private lemma eventually_period_dvd_eq {𝒟 : Filter ℕ} {nSeq : ℕ → ℕ}
    (hdiv : IsHighlyDivisible 𝒟 nSeq) (htend : Tendsto nSeq 𝒟 atTop)
    {A D : ℕ} (hA : 0 < A) (hD : 0 < D) :
    ∀ᶠ j in 𝒟, 0 < (D * nSeq j) / (2 * A) ∧
      D * nSeq j = 2 * A * ((D * nSeq j) / (2 * A)) ∧
      ((D * nSeq j : ℕ) : ℤ) / (2 * (A : ℤ)) = (((D * nSeq j) / (2 * A) : ℕ) : ℤ) := by
  have h2A : 0 < 2 * A := Nat.mul_pos two_pos hA
  filter_upwards [isHighlyDivisible_iff.mp hdiv (2 * A) h2A,
    htend.eventually (eventually_ge_atTop (2 * A))] with j h2A_dvd hge
  have hdvd : 2 * A ∣ D * nSeq j := dvd_mul_of_dvd_right h2A_dvd D
  exact ⟨Nat.div_pos (hge.trans (Nat.le_mul_of_pos_left (nSeq j) hD)) h2A,
    (Nat.mul_div_cancel' hdvd).symm, by
      rw [show (2 * (A : ℤ)) = ((2 * A : ℕ) : ℤ) by push_cast; rfl, ← Int.natCast_ediv]⟩

/-- Along a highly divisible sequence `(𝒟, nSeq)` with `nSeq → ∞`, on the `d`-dense divisibility
locus `{j | A ∣ ∑ i, dCoeff i * pSeq j i} ∈ 𝒟` with bounded physical limit `y`, the `dx`-weighted
single-period discrete Gaussian sum over `Finset.Ico` and the improper Fresnel Gaussian integral
both converge to `(√(2π / a)) exp(-π i / 4) exp(i b(y)^2 / (2 a))`. -/
theorem tendsto_globalGaussianSum_Ico_eq_fresnel_limit {r : ℕ} (𝒟 : Ultrafilter ℕ)
    {nSeq : ℕ → ℕ} (hdiv : IsHighlyDivisible (𝒟 : Filter ℕ) nSeq)
    (htend : Tendsto nSeq (𝒟 : Filter ℕ) atTop) {A D : ℕ} (hA : 0 < A) (hD : 0 < D)
    {a : ℚ} (ha : a = (A : ℚ) / D) (dCoeff : Fin r → ℤ) {bCoeff : Fin r → ℚ}
    (hb : ∀ i, bCoeff i = (dCoeff i : ℚ) / D) {pSeq : (j : ℕ) → Fin r → ℤ}
    (hp_dvd : { j : ℕ | (A : ℤ) ∣ ∑ i, dCoeff i * pSeq j i } ∈ (𝒟 : Filter ℕ))
    {y : Fin r → ℝ}
    (hy : Tendsto (fun j i ↦ latticeStep (nSeq j) * (pSeq j i : ℝ)) (𝒟 : Filter ℕ) (𝓝 y)) :
    Tendsto
      (fun j ↦ (latticeStep (nSeq j) : ℂ) *
        ∑ k ∈ Finset.Ico (-(((D * nSeq j : ℕ) : ℤ) / (2 * (A : ℤ))))
            (((D * nSeq j : ℕ) : ℤ) / (2 * (A : ℤ))),
          Complex.exp (-Real.pi * Complex.I *
            ((a : ℂ) * (k : ℂ) ^ 2 + 2 * (k : ℂ) * ((ratLinearForm bCoeff (pSeq j) : ℚ) : ℂ)) /
            (nSeq j : ℂ)))
      (𝒟 : Filter ℕ)
      (𝓝 ((Real.sqrt (2 * Real.pi / (a : ℝ)) : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) *
        Complex.exp (Complex.I * (realLinearForm bCoeff y : ℂ) ^ 2 / (2 * (a : ℂ))))) ∧
    Tendsto
      (fun R : ℝ ↦ ∫ x in (-R)..R,
        Complex.exp (-Complex.I *
          ((a : ℂ) * (x : ℂ) ^ 2 + 2 * (x : ℂ) * (realLinearForm bCoeff y : ℂ)) / 2))
      atTop
      (𝓝 ((Real.sqrt (2 * Real.pi / (a : ℝ)) : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) *
        Complex.exp (Complex.I * (realLinearForm bCoeff y : ℂ) ^ 2 / (2 * (a : ℂ))))) := by
  have haR_pos : 0 < (a : ℝ) := by
    rw [ha]; push_cast; exact div_pos (Nat.cast_pos.mpr hA) (Nat.cast_pos.mpr hD)
  refine ⟨?_, tendsto_fresnelGaussian_neg_half haR_pos (realLinearForm bCoeff y)⟩
  have hlin := tendsto_ratLinearForm_mul_latticeStep bCoeff hy
  have hexp_cont : Continuous (fun z : ℂ ↦
      (Real.sqrt (2 * Real.pi / (a : ℝ)) : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) *
        Complex.exp (Complex.I * z ^ 2 / (2 * (a : ℂ)))) := by fun_prop
  refine ((hexp_cont.tendsto _).comp hlin).congr' ?_
  filter_upwards [eventually_period_dvd_eq hdiv htend hA hD, hp_dvd,
    htend.eventually (eventually_gt_atTop 0)] with j ⟨hM_pos, hn_eq, hZ⟩ hj_dvd hn_pos
  dsimp only [Function.comp_apply]; symm
  let B : ℤ := ∑ i, dCoeff i * pSeq j i
  have hb_eq : ((ratLinearForm bCoeff (pSeq j) : ℚ) : ℂ) = (((B : ℝ) / D) : ℂ) := by
    rw [ratLinearForm_apply]; simp_rw [hb]; dsimp only [B]; push_cast
    rw [sum_div]; exact sum_congr rfl fun i _ ↦ by ring
  have ha_eq : (a : ℂ) = (((A : ℝ) / D) : ℂ) := by rw [ha]; push_cast; rfl
  have hB_dvd : (A : ℤ) ∣ B := hj_dvd
  rw [hZ, latticeStep_eq_sqrt_two_pi_mul_inv, mul_assoc]
  simp_rw [ha_eq, hb_eq]
  rw [singlePeriodGaussSum_Ico_eq_of_dvd hA hD hM_pos hn_eq hB_dvd,
    ← mul_assoc, ← mul_assoc, sqrt_two_pi_mul_sqrt_div_eq hA hD ha]
  have hnC : (nSeq j : ℂ) ≠ 0 := mod_cast hn_pos.ne'
  have hAC : (A : ℂ) ≠ 0 := mod_cast hA.ne'; have hDC : (D : ℂ) ≠ 0 := mod_cast hD.ne'
  have hsq : (latticeStep (nSeq j) : ℂ) ^ 2 = 2 * Real.pi / (nSeq j : ℂ) :=
    mod_cast latticeStep_sq (n := nSeq j)
  congr 2; rw [← latticeStep_eq_sqrt_two_pi_mul_inv, mul_pow, hsq]; field_simp

/-- Along a highly divisible sequence `(𝒟, nSeq)` with `nSeq → ∞`, on the `d`-dense divisibility
locus `{j | A ∣ ∑ i, dCoeff i * pSeq j i} ∈ 𝒟` with bounded physical limit `y`, the `dx`-weighted
single-period discrete Gaussian sum over `Finset.Ioc` and the improper Fresnel Gaussian integral
both converge to `(√(2π / a)) exp(-π i / 4) exp(i b(y)^2 / (2 a))`. -/
theorem tendsto_globalGaussianSum_eq_fresnel_limit {r : ℕ} (𝒟 : Ultrafilter ℕ)
    {nSeq : ℕ → ℕ} (hdiv : IsHighlyDivisible (𝒟 : Filter ℕ) nSeq)
    (htend : Tendsto nSeq (𝒟 : Filter ℕ) atTop) {A D : ℕ} (hA : 0 < A) (hD : 0 < D)
    {a : ℚ} (ha : a = (A : ℚ) / D) (dCoeff : Fin r → ℤ) {bCoeff : Fin r → ℚ}
    (hb : ∀ i, bCoeff i = (dCoeff i : ℚ) / D) {pSeq : (j : ℕ) → Fin r → ℤ}
    (hp_dvd : { j : ℕ | (A : ℤ) ∣ ∑ i, dCoeff i * pSeq j i } ∈ (𝒟 : Filter ℕ))
    {y : Fin r → ℝ}
    (hy : Tendsto (fun j i ↦ latticeStep (nSeq j) * (pSeq j i : ℝ)) (𝒟 : Filter ℕ) (𝓝 y)) :
    Tendsto
      (fun j ↦ (latticeStep (nSeq j) : ℂ) *
        ∑ k ∈ Finset.Ioc (-(((D * nSeq j : ℕ) : ℤ) / (2 * (A : ℤ))))
            (((D * nSeq j : ℕ) : ℤ) / (2 * (A : ℤ))),
          Complex.exp (-Real.pi * Complex.I *
            ((a : ℂ) * (k : ℂ) ^ 2 + 2 * (k : ℂ) * ((ratLinearForm bCoeff (pSeq j) : ℚ) : ℂ)) /
            (nSeq j : ℂ)))
      (𝒟 : Filter ℕ)
      (𝓝 ((Real.sqrt (2 * Real.pi / (a : ℝ)) : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) *
        Complex.exp (Complex.I * (realLinearForm bCoeff y : ℂ) ^ 2 / (2 * (a : ℂ))))) ∧
    Tendsto
      (fun R : ℝ ↦ ∫ x in (-R)..R,
        Complex.exp (-Complex.I *
          ((a : ℂ) * (x : ℂ) ^ 2 + 2 * (x : ℂ) * (realLinearForm bCoeff y : ℂ)) / 2))
      atTop
      (𝓝 ((Real.sqrt (2 * Real.pi / (a : ℝ)) : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) *
        Complex.exp (Complex.I * (realLinearForm bCoeff y : ℂ) ^ 2 / (2 * (a : ℂ))))) := by
  obtain ⟨hIco, hfres⟩ := tendsto_globalGaussianSum_Ico_eq_fresnel_limit 𝒟 hdiv htend hA hD ha
    dCoeff hb hp_dvd hy
  refine ⟨hIco.congr' ?_, hfres⟩
  filter_upwards [eventually_period_dvd_eq hdiv htend hA hD, hp_dvd] with
    j ⟨hM_pos, hn_eq, hZ⟩ hj_dvd
  let B : ℤ := ∑ i, dCoeff i * pSeq j i
  have hb_eq : ((ratLinearForm bCoeff (pSeq j) : ℚ) : ℂ) = (((B : ℝ) / D) : ℂ) := by
    rw [ratLinearForm_apply]; simp_rw [hb]; dsimp only [B]; push_cast
    rw [sum_div]; exact sum_congr rfl fun i _ ↦ by ring
  have ha_eq : (a : ℂ) = (((A : ℝ) / D) : ℂ) := by rw [ha]; push_cast; rfl
  have hB_dvd : (A : ℤ) ∣ B := hj_dvd
  rw [hZ, latticeStep_eq_sqrt_two_pi_mul_inv, mul_assoc, mul_assoc]; simp_rw [ha_eq, hb_eq]
  rw [singlePeriodGaussSum_Ico_eq_of_dvd hA hD hM_pos hn_eq hB_dvd,
    singlePeriodGaussSum_Ioc_eq_of_dvd hA hD hM_pos hn_eq hB_dvd]

/-! ### 2. Plane-Wave Kronecker Delta and Constant-Predicate Norm Identities -/

/-- Plane-wave single-period sum over `Finset.Ico (-M) M` (`a = 0`, period `b = B / D > 0`)
equals `b⁻¹ * √n` at `p = 0` and `0` for `0 < |p| < 2 * M`. -/
theorem planeWavePeriodSum_Ico_eq_kronecker {B D n M : ℕ} (hB : 0 < B) (hD : 0 < D)
    (hM : 0 < M) (hn_eq : D * n = 2 * B * M) {p : ℤ} (hp : |p| < 2 * (M : ℤ)) :
    (Real.sqrt (n : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (((B : ℝ) / D) : ℂ) * (p : ℂ) /
        (n : ℂ)) =
    if p = 0 then (((D : ℝ) / B) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) else 0 := by
  have hp' : |-p| < 2 * (M : ℤ) := by rwa [abs_neg]
  have hlin := linearPeriodSum_eq_delta hB hD hM hn_eq hp'; simp only [neg_eq_zero] at hlin
  exact (congrArg ((Real.sqrt (n : ℝ) : ℂ)⁻¹ * ·)
    (sum_congr rfl fun k _ ↦ by congr 1; push_cast; ring)).trans hlin

/-- Plane-wave single-period sum over `Finset.Ioc (-M) M` (`a = 0`, period `b = B / D > 0`)
equals `b⁻¹ * √n` at `p = 0` and `0` for `0 < |p| < 2 * M`. -/
theorem planeWavePeriodSum_Ioc_eq_kronecker {B D n M : ℕ} (hB : 0 < B) (hD : 0 < D)
    (hM : 0 < M) (hn_eq : D * n = 2 * B * M) {p : ℤ} (hp : |p| < 2 * (M : ℤ)) :
    (Real.sqrt (n : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.Ioc (-(M : ℤ)) (M : ℤ),
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (((B : ℝ) / D) : ℂ) * (p : ℂ) /
        (n : ℂ)) =
    if p = 0 then (((D : ℝ) / B) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) else 0 := by
  have hp' : |-p| < 2 * (M : ℤ) := by rwa [abs_neg]
  have hlin := linearPeriodSum_Ioc_eq_delta hB hD hM hn_eq hp'; simp only [neg_eq_zero] at hlin
  exact (congrArg ((Real.sqrt (n : ℝ) : ℂ)⁻¹ * ·)
    (sum_congr rfl fun k _ ↦ by congr 1; push_cast; ring)).trans hlin

/-- Constant-predicate (`a = 0, b = 0`) discrete Gaussian sum over `Finset.Ico (-M) M`. -/
theorem constantGaussianSum_Ico_eq (n M : ℕ) :
    (latticeStep n : ℂ) * (∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
      discGaussianPred (r := 0) 1 0 Fin.elim0 Fin.elim0 n k Fin.elim0) =
      (2 * (M : ℂ)) * (latticeStep n : ℂ) := by
  have hterm : ∀ k : ℤ, discGaussianPred (r := 0) 1 0 Fin.elim0 Fin.elim0 n k Fin.elim0 = 1 :=
    fun k ↦ by simp [discGaussianPred_apply, ratQuadForm_apply, ratLinearForm_apply]
  simp_rw [hterm]; rw [Finset.sum_const, Int.card_Ico,
    show ((M : ℤ) - -(M : ℤ)).toNat = 2 * M by omega, nsmul_eq_mul, mul_one]; push_cast; ring

/-- Constant-predicate (`a = 0, b = 0`) discrete Gaussian sum over `Finset.Ioc (-M) M`. -/
theorem constantGaussianSum_Ioc_eq (n M : ℕ) :
    (latticeStep n : ℂ) * (∑ k ∈ Finset.Ioc (-(M : ℤ)) (M : ℤ),
      discGaussianPred (r := 0) 1 0 Fin.elim0 Fin.elim0 n k Fin.elim0) =
      (2 * (M : ℂ)) * (latticeStep n : ℂ) := by
  have hterm : ∀ k : ℤ, discGaussianPred (r := 0) 1 0 Fin.elim0 Fin.elim0 n k Fin.elim0 = 1 :=
    fun k ↦ by simp [discGaussianPred_apply, ratQuadForm_apply, ratLinearForm_apply]
  simp_rw [hterm]; rw [Finset.sum_const, Int.card_Ioc,
    show ((M : ℤ) - -(M : ℤ)).toNat = 2 * M by omega, nsmul_eq_mul, mul_one]; push_cast; ring

/-- Full-lattice discrete quantifier of the unit constant predicate equals `√(2 * π * n)`. -/
theorem discFullQuantifier_const_one (n : ℕ) :
    discFullQuantifier 0 n (fun _ ↦ (1 : ℂ)) Fin.elim0 =
      (Real.sqrt (2 * Real.pi * (n : ℝ)) : ℂ) := by
  rw [discFullQuantifier_apply, Finset.sum_const, Finset.card_univ, card_finiteLattice,
    nsmul_eq_mul, mul_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [latticeStep_def]
  · have hreal : latticeStep n * (n : ℝ) = Real.sqrt (2 * Real.pi * (n : ℝ)) := by
      have hsq : (latticeStep n * (n : ℝ)) ^ 2 = 2 * Real.pi * (n : ℝ) := by
        have hnR : (n : ℝ) ≠ 0 := mod_cast hn.ne'; rw [mul_pow, latticeStep_sq]; field_simp
      rw [← hsq, Real.sqrt_sq (mul_nonneg (latticeStep_nonneg n) (Nat.cast_nonneg n))]
    exact (by push_cast; rfl : (latticeStep n : ℂ) * (n : ℂ) =
      ((latticeStep n * (n : ℝ) : ℝ) : ℂ)).trans (by rw [hreal])

/-! ### 3. Local and Global Pseudo-Finite Quantifiers and Main Equality on `d`-Dense Subsets -/

/-- Evaluation of `discGaussianPred` on `Fin (r + 1) → FiniteLattice n`. -/
noncomputable def discLatticeGaussian {r : ℕ} (η : ℂ) (a : ℚ) (bCoeff : Fin r → ℚ)
    (cMat : Fin r → Fin r → ℚ) (n : ℕ) (q : Fin (r + 1) → FiniteLattice n) : ℂ :=
  discGaussianPred η a bCoeff cMat n (q 0).val (fun i ↦ (q i.succ).val)
/-- Unapplied defining equation for `discLatticeGaussian`. -/
theorem discLatticeGaussian_def {r : ℕ} (η : ℂ) (a : ℚ) (bCoeff : Fin r → ℚ)
    (cMat : Fin r → Fin r → ℚ) (n : ℕ) : discLatticeGaussian η a bCoeff cMat n =
      fun q ↦ discGaussianPred η a bCoeff cMat n (q 0).val (fun i ↦ (q i.succ).val) := by rfl
/-- Pointwise evaluation formula for `discLatticeGaussian`. -/
@[simp, grind =] theorem discLatticeGaussian_apply {r : ℕ} (η : ℂ) (a : ℚ) (bCoeff : Fin r → ℚ)
    (cMat : Fin r → Fin r → ℚ) (n : ℕ) (q : Fin (r + 1) → FiniteLattice n) :
    discLatticeGaussian η a bCoeff cMat n q =
      discGaussianPred η a bCoeff cMat n (q 0).val (fun i ↦ (q i.succ).val) := by rfl

/-- Ultrafilter standard-part evaluation of the bounded-window discrete quantifier on `[-m, m]`
along `(𝒟, nSeq)` for a family of discrete predicates `ψ` on `FiniteLattice (nSeq j)`. -/
noncomputable def localWindowVal {r : ℕ} (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) [∀ j, NeZero (nSeq j)]
    (m : ℕ) (ψ : (j : ℕ) → (Fin (r + 1) → FiniteLattice (nSeq j)) → ℂ)
    (u : (j : ℕ) → Fin r → ZMod (nSeq j)) : ℂ :=
  (𝒟 : Filter ℕ).limUnder fun j ↦ discWindowQuantifier r (nSeq j) (-(m : ℝ)) (m : ℝ) (ψ j)
    (fun i ↦ (finiteLatticeEquivZMod (nSeq j)).symm (u j i))
/-- Unapplied defining equation for `localWindowVal`. -/
theorem localWindowVal_def {r : ℕ} (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) [∀ j, NeZero (nSeq j)]
    (m : ℕ) (ψ : (j : ℕ) → (Fin (r + 1) → FiniteLattice (nSeq j)) → ℂ) :
    localWindowVal 𝒟 nSeq m ψ = fun u ↦ (𝒟 : Filter ℕ).limUnder fun j ↦
      discWindowQuantifier r (nSeq j) (-(m : ℝ)) (m : ℝ) (ψ j)
        (fun i ↦ (finiteLatticeEquivZMod (nSeq j)).symm (u j i)) := by rfl
/-- Pointwise evaluation formula for `localWindowVal`. -/
@[simp, grind =] theorem localWindowVal_apply {r : ℕ} (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ)
    [∀ j, NeZero (nSeq j)] (m : ℕ) (ψ : (j : ℕ) → (Fin (r + 1) → FiniteLattice (nSeq j)) → ℂ)
    (u : (j : ℕ) → Fin r → ZMod (nSeq j)) :
    localWindowVal 𝒟 nSeq m ψ u = (𝒟 : Filter ℕ).limUnder fun j ↦
      discWindowQuantifier r (nSeq j) (-(m : ℝ)) (m : ℝ) (ψ j)
        (fun i ↦ (finiteLatticeEquivZMod (nSeq j)).symm (u j i)) := by rfl

/-- Local quantifier evaluation along `(𝒟, nSeq)` as the `m → ∞` limit of `localWindowVal`. -/
noncomputable def localQuantifierVal {r : ℕ} (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ)
    [∀ j, NeZero (nSeq j)] (ψ : (j : ℕ) → (Fin (r + 1) → FiniteLattice (nSeq j)) → ℂ)
    (u : (j : ℕ) → Fin r → ZMod (nSeq j)) : ℂ :=
  atTop.limUnder fun m : ℕ ↦ localWindowVal 𝒟 nSeq m ψ u
/-- Unapplied defining equation for `localQuantifierVal`. -/
theorem localQuantifierVal_def {r : ℕ} (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) [∀ j, NeZero (nSeq j)]
    (ψ : (j : ℕ) → (Fin (r + 1) → FiniteLattice (nSeq j)) → ℂ) :
    localQuantifierVal 𝒟 nSeq ψ =
      fun u ↦ atTop.limUnder fun m : ℕ ↦ localWindowVal 𝒟 nSeq m ψ u := by rfl
/-- Pointwise evaluation formula for `localQuantifierVal`. -/
@[simp, grind =] theorem localQuantifierVal_apply {r : ℕ} (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ)
    [∀ j, NeZero (nSeq j)] (ψ : (j : ℕ) → (Fin (r + 1) → FiniteLattice (nSeq j)) → ℂ)
    (u : (j : ℕ) → Fin r → ZMod (nSeq j)) :
    localQuantifierVal 𝒟 nSeq ψ u =
      atTop.limUnder fun m : ℕ ↦ localWindowVal 𝒟 nSeq m ψ u := by rfl

/-- Single-period `dx`-weighted discrete sum over `Finset.Ioc` for rational period `P = A / D`. -/
noncomputable def globalPeriodSumIoc (n A D : ℕ) (f : ℤ → ℂ) : ℂ :=
  (latticeStep n : ℂ) * ∑ k ∈ Finset.Ioc (-(((D * n : ℕ) : ℤ) / (2 * (A : ℤ))))
    (((D * n : ℕ) : ℤ) / (2 * (A : ℤ))), f k
/-- Unapplied defining equation for `globalPeriodSumIoc`. -/
theorem globalPeriodSumIoc_def (n A D : ℕ) : globalPeriodSumIoc n A D = fun f ↦
    (latticeStep n : ℂ) * ∑ k ∈ Finset.Ioc (-(((D * n : ℕ) : ℤ) / (2 * (A : ℤ))))
      (((D * n : ℕ) : ℤ) / (2 * (A : ℤ))), f k := by rfl
/-- Pointwise evaluation formula for `globalPeriodSumIoc`. -/
@[simp, grind =] theorem globalPeriodSumIoc_apply (n A D : ℕ) (f : ℤ → ℂ) :
    globalPeriodSumIoc n A D f = (latticeStep n : ℂ) *
      ∑ k ∈ Finset.Ioc (-(((D * n : ℕ) : ℤ) / (2 * (A : ℤ))))
          (((D * n : ℕ) : ℤ) / (2 * (A : ℤ))), f k := by rfl

/-- Single-period `dx`-weighted discrete sum over `Finset.Ico` for rational period `P = A / D`. -/
noncomputable def globalPeriodSumIco (n A D : ℕ) (f : ℤ → ℂ) : ℂ :=
  (latticeStep n : ℂ) * ∑ k ∈ Finset.Ico (-(((D * n : ℕ) : ℤ) / (2 * (A : ℤ))))
    (((D * n : ℕ) : ℤ) / (2 * (A : ℤ))), f k
/-- Unapplied defining equation for `globalPeriodSumIco`. -/
theorem globalPeriodSumIco_def (n A D : ℕ) : globalPeriodSumIco n A D = fun f ↦
    (latticeStep n : ℂ) * ∑ k ∈ Finset.Ico (-(((D * n : ℕ) : ℤ) / (2 * (A : ℤ))))
      (((D * n : ℕ) : ℤ) / (2 * (A : ℤ))), f k := by rfl
/-- Pointwise evaluation formula for `globalPeriodSumIco`. -/
@[simp, grind =] theorem globalPeriodSumIco_apply (n A D : ℕ) (f : ℤ → ℂ) :
    globalPeriodSumIco n A D f = (latticeStep n : ℂ) *
      ∑ k ∈ Finset.Ico (-(((D * n : ℕ) : ℤ) / (2 * (A : ℤ))))
          (((D * n : ℕ) : ℤ) / (2 * (A : ℤ))), f k := by rfl

/-- Global quantifier evaluation along `(𝒟, nSeq)` over the `Finset.Ioc` period interval for
period `P = A / D`, weighted by `latticeStep (nSeq j)`. -/
noncomputable def globalQuantifierVal {r : ℕ} (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) (A D : ℕ)
    (ψ : (j : ℕ) → ℤ → (Fin r → ℤ) → ℂ) (u : (j : ℕ) → Fin r → ZMod (nSeq j)) : ℂ :=
  (𝒟 : Filter ℕ).limUnder fun j ↦ globalPeriodSumIoc (nSeq j) A D
    (fun k ↦ ψ j k (fun i ↦ zmodToCenteredInt (nSeq j) (u j i)))
/-- Unapplied defining equation for `globalQuantifierVal`. -/
theorem globalQuantifierVal_def {r : ℕ} (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) (A D : ℕ)
    (ψ : (j : ℕ) → ℤ → (Fin r → ℤ) → ℂ) : globalQuantifierVal 𝒟 nSeq A D ψ = fun u ↦
      (𝒟 : Filter ℕ).limUnder fun j ↦ globalPeriodSumIoc (nSeq j) A D
        (fun k ↦ ψ j k (fun i ↦ zmodToCenteredInt (nSeq j) (u j i))) := by rfl
/-- Pointwise evaluation formula for `globalQuantifierVal`. -/
@[simp, grind =] theorem globalQuantifierVal_apply {r : ℕ} (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ)
    (A D : ℕ) (ψ : (j : ℕ) → ℤ → (Fin r → ℤ) → ℂ) (u : (j : ℕ) → Fin r → ZMod (nSeq j)) :
    globalQuantifierVal 𝒟 nSeq A D ψ u = (𝒟 : Filter ℕ).limUnder fun j ↦
      globalPeriodSumIoc (nSeq j) A D
        (fun k ↦ ψ j k (fun i ↦ zmodToCenteredInt (nSeq j) (u j i))) := by rfl

/-- Global quantifier evaluation along `(𝒟, nSeq)` over the `Finset.Ico` period interval for
period `P = A / D`, weighted by `latticeStep (nSeq j)`. -/
noncomputable def globalQuantifierIcoVal {r : ℕ} (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) (A D : ℕ)
    (ψ : (j : ℕ) → ℤ → (Fin r → ℤ) → ℂ) (u : (j : ℕ) → Fin r → ZMod (nSeq j)) : ℂ :=
  (𝒟 : Filter ℕ).limUnder fun j ↦ globalPeriodSumIco (nSeq j) A D
    (fun k ↦ ψ j k (fun i ↦ zmodToCenteredInt (nSeq j) (u j i)))
/-- Unapplied defining equation for `globalQuantifierIcoVal`. -/
theorem globalQuantifierIcoVal_def {r : ℕ} (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) (A D : ℕ)
    (ψ : (j : ℕ) → ℤ → (Fin r → ℤ) → ℂ) : globalQuantifierIcoVal 𝒟 nSeq A D ψ = fun u ↦
      (𝒟 : Filter ℕ).limUnder fun j ↦ globalPeriodSumIco (nSeq j) A D
        (fun k ↦ ψ j k (fun i ↦ zmodToCenteredInt (nSeq j) (u j i))) := by rfl
/-- Pointwise evaluation formula for `globalQuantifierIcoVal`. -/
@[simp, grind =] theorem globalQuantifierIcoVal_apply {r : ℕ} (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ)
    (A D : ℕ) (ψ : (j : ℕ) → ℤ → (Fin r → ℤ) → ℂ) (u : (j : ℕ) → Fin r → ZMod (nSeq j)) :
    globalQuantifierIcoVal 𝒟 nSeq A D ψ u = (𝒟 : Filter ℕ).limUnder fun j ↦
      globalPeriodSumIco (nSeq j) A D
        (fun k ↦ ψ j k (fun i ↦ zmodToCenteredInt (nSeq j) (u j i))) := by rfl

/-- Continuous Fresnel limit value of a split Gaussian predicate integrated over `x ∈ ℝ`. -/
noncomputable def gaussianFresnelVal {r : ℕ} (η : ℂ) (a : ℚ) (bCoeff : Fin r → ℚ)
    (cMat : Fin r → Fin r → ℚ) (y : Fin r → ℝ) : ℂ :=
  η * Complex.exp (-Complex.I * (realQuadForm cMat y : ℂ) / 2) *
    (Real.sqrt (2 * Real.pi / (a : ℝ)) : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) *
    Complex.exp (Complex.I * (realLinearForm bCoeff y : ℂ) ^ 2 / (2 * (a : ℂ)))
/-- Unapplied defining equation for `gaussianFresnelVal`. -/
theorem gaussianFresnelVal_def {r : ℕ} (η : ℂ) (a : ℚ) (bCoeff : Fin r → ℚ)
    (cMat : Fin r → Fin r → ℚ) : gaussianFresnelVal η a bCoeff cMat = fun y ↦
      η * Complex.exp (-Complex.I * (realQuadForm cMat y : ℂ) / 2) *
        (Real.sqrt (2 * Real.pi / (a : ℝ)) : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) *
        Complex.exp (Complex.I * (realLinearForm bCoeff y : ℂ) ^ 2 / (2 * (a : ℂ))) := by rfl
/-- Pointwise evaluation formula for `gaussianFresnelVal`. -/
@[simp, grind =] theorem gaussianFresnelVal_apply {r : ℕ} (η : ℂ) (a : ℚ) (bCoeff : Fin r → ℚ)
    (cMat : Fin r → Fin r → ℚ) (y : Fin r → ℝ) : gaussianFresnelVal η a bCoeff cMat y =
      η * Complex.exp (-Complex.I * (realQuadForm cMat y : ℂ) / 2) *
        (Real.sqrt (2 * Real.pi / (a : ℝ)) : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) *
        Complex.exp (Complex.I * (realLinearForm bCoeff y : ℂ) ^ 2 / (2 * (a : ℂ))) := by rfl

/-- Equality of global and local quantifiers on the `d`-dense divisibility locus `quadDivLocus`
for any split Gaussian predicate with rational parameters along an ultrafilter `𝒟` and highly
divisible nonzero lattice-size sequence `nSeq`. -/
theorem globalQuantifier_eq_localQuantifier_on_dDense {r : ℕ} (𝒟 : Ultrafilter ℕ)
    {nSeq : ℕ → ℕ} [∀ j, NeZero (nSeq j)] (hdiv : IsHighlyDivisible (𝒟 : Filter ℕ) nSeq)
    (η : ℂ) {A D : ℕ} (hA : 0 < A) (hD : 0 < D) {a : ℚ} (ha : a = (A : ℚ) / D)
    (dCoeff : Fin r → ℤ) {bCoeff : Fin r → ℚ} (hb : ∀ i, bCoeff i = (dCoeff i : ℚ) / D)
    (cMat : Fin r → Fin r → ℚ) {u : (j : ℕ) → Fin r → ZMod (nSeq j)}
    (hu : Quotient.mk (ultraZModSetoid 𝒟 nSeq r) u ∈ quadDivLocus 𝒟 nSeq A dCoeff)
    {y : Fin r → ℝ}
    (hy : Tendsto (fun j i ↦ latticeStep (nSeq j) * (zmodToCenteredInt (nSeq j) (u j i) : ℝ))
      (𝒟 : Filter ℕ) (𝓝 y)) :
    (∀ m : ℕ, Tendsto
      (fun j ↦ discWindowQuantifier r (nSeq j) (-(m : ℝ)) (m : ℝ)
        (discLatticeGaussian η a bCoeff cMat (nSeq j))
        (fun i ↦ (finiteLatticeEquivZMod (nSeq j)).symm (u j i)))
      (𝒟 : Filter ℕ)
      (𝓝 (∫ x in (-(m : ℝ))..(m : ℝ), contGaussianPred η a bCoeff cMat x y))) ∧
    Tendsto
      (fun m : ℕ ↦ localWindowVal 𝒟 nSeq m
        (fun j ↦ discLatticeGaussian η a bCoeff cMat (nSeq j)) u)
      atTop (𝓝 (gaussianFresnelVal η a bCoeff cMat y)) ∧
    Tendsto
      (fun j ↦ globalPeriodSumIoc (nSeq j) A D
        (fun k ↦ discGaussianPred η a bCoeff cMat (nSeq j) k
          (fun i ↦ zmodToCenteredInt (nSeq j) (u j i))))
      (𝒟 : Filter ℕ) (𝓝 (gaussianFresnelVal η a bCoeff cMat y)) ∧
    Tendsto
      (fun j ↦ globalPeriodSumIco (nSeq j) A D
        (fun k ↦ discGaussianPred η a bCoeff cMat (nSeq j) k
          (fun i ↦ zmodToCenteredInt (nSeq j) (u j i))))
      (𝒟 : Filter ℕ) (𝓝 (gaussianFresnelVal η a bCoeff cMat y)) ∧
    globalQuantifierVal 𝒟 nSeq A D (fun j ↦ discGaussianPred η a bCoeff cMat (nSeq j)) u =
      localQuantifierVal 𝒟 nSeq (fun j ↦ discLatticeGaussian η a bCoeff cMat (nSeq j)) u ∧
    globalQuantifierIcoVal 𝒟 nSeq A D (fun j ↦ discGaussianPred η a bCoeff cMat (nSeq j)) u =
      localQuantifierVal 𝒟 nSeq (fun j ↦ discLatticeGaussian η a bCoeff cMat (nSeq j)) u := by
  have htend : Tendsto nSeq (𝒟 : Filter ℕ) atTop :=
    hdiv.tendsto_atTop_of_eventually_pos (Filter.Eventually.of_forall fun j ↦ NeZero.pos (nSeq j))
  let Φ : (Fin (r + 1) → ℝ) → ℂ := fun z ↦ contGaussianPred η a bCoeff cMat (z 0) (Fin.tail z)
  have hΦ_cont : Continuous Φ := continuous_contGaussianPred_uncurry η a bCoeff cMat
  have hy_lat : Tendsto
      (fun j i ↦ latticeCoord (nSeq j) ((finiteLatticeEquivZMod (nSeq j)).symm (u j i)))
      (𝒟 : Filter ℕ) (𝓝 y) := hy.congr fun j ↦ funext fun i ↦ by
    rw [latticeCoord_def, zmodToCenteredInt_eq_of_neZero]
  have hloc_m : ∀ m : ℕ, Tendsto
      (fun j ↦ discWindowQuantifier r (nSeq j) (-(m : ℝ)) (m : ℝ)
        (discLatticeGaussian η a bCoeff cMat (nSeq j))
        (fun i ↦ (finiteLatticeEquivZMod (nSeq j)).symm (u j i)))
      (𝒟 : Filter ℕ)
      (𝓝 (∫ x in (-(m : ℝ))..(m : ℝ), contGaussianPred η a bCoeff cMat x y)) := fun m ↦ by
    have hm : -(m : ℝ) ≤ (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcont_w := ((continuous_contWindowQuantifier r hm hΦ_cont).tendsto y).comp hy_lat
    have hint_eq : contWindowQuantifier r (-(m : ℝ)) (m : ℝ) Φ y =
        ∫ x in (-(m : ℝ))..(m : ℝ), contGaussianPred η a bCoeff cMat x y := by
      rw [contWindowQuantifier_eq_intervalIntegral r hm]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        dsimp only [Φ]; rw [Fin.cons_zero, Fin.tail_cons]
    rw [← hint_eq, Metric.tendsto_nhds]; intro ε hε; let R : ℝ := ∑ i, |y i| + 1
    have hbdd : ∀ᶠ j in (𝒟 : Filter ℕ), ∀ i : Fin r,
        |latticeCoord (nSeq j) ((finiteLatticeEquivZMod (nSeq j)).symm (u j i))| ≤ R := by
      rw [Filter.eventually_all]; intro i
      filter_upwards [Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp hy_lat i) 1 zero_lt_one] with
        j hji
      rw [Real.dist_eq, abs_lt] at hji
      have hy_le := Finset.single_le_sum (fun l _ ↦ abs_nonneg (y l)) (Finset.mem_univ i)
      exact abs_le.mpr ⟨by dsimp [R]; linarith [neg_abs_le (y i)],
        by dsimp [R]; linarith [le_abs_self (y i)]⟩
    filter_upwards [htend.eventually
        (tendsto_discWindowQuantifier_uniform r hm hΦ_cont (R := R) (half_pos hε)),
      Metric.tendsto_nhds.mp hcont_w (ε / 2) (half_pos hε), hbdd] with j hunif hcw hjR
    let pLat : Fin r → FiniteLattice (nSeq j) :=
      fun i ↦ (finiteLatticeEquivZMod (nSeq j)).symm (u j i)
    have hdisc_eq : discWindowQuantifier r (nSeq j) (-(m : ℝ)) (m : ℝ)
        (discLatticeGaussian η a bCoeff cMat (nSeq j)) pLat =
        discWindowQuantifier r (nSeq j) (-(m : ℝ)) (m : ℝ)
          (fun q ↦ Φ (fun i ↦ latticeCoord (nSeq j) (q i))) pLat := by
      rw [discWindowQuantifier_apply, discWindowQuantifier_apply]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [discLatticeGaussian_apply, discGaussianPred_eq_contGaussianPred η a bCoeff cMat
        (NeZero.pos (nSeq j))]; rfl
    have h1 := hdisc_eq ▸ hunif pLat hjR
    dsimp only [Function.comp_apply] at hcw; rw [Complex.dist_eq] at hcw ⊢
    exact (norm_sub_le_norm_sub_add_norm_sub _
      (contWindowQuantifier r (-(m : ℝ)) (m : ℝ) Φ (fun i ↦ latticeCoord (nSeq j) (pLat i)))
      _).trans_lt (by linarith)
  have haR_pos : 0 < (a : ℝ) := by
    rw [ha]; push_cast; exact div_pos (Nat.cast_pos.mpr hA) (Nat.cast_pos.mpr hD)
  have hfres_R := (tendsto_fresnelGaussian_neg_half haR_pos (realLinearForm bCoeff y)).const_mul
    (η * Complex.exp (-Complex.I * (realQuadForm cMat y : ℂ) / 2))
  simp only [Complex.ofReal_ratCast] at hfres_R
  have hfres_val : η * Complex.exp (-Complex.I * (realQuadForm cMat y : ℂ) / 2) *
      ((Real.sqrt (2 * Real.pi / (a : ℝ)) : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) *
        Complex.exp (Complex.I * (realLinearForm bCoeff y : ℂ) ^ 2 / (2 * (a : ℂ)))) =
      gaussianFresnelVal η a bCoeff cMat y := by rw [gaussianFresnelVal_apply]; ring
  rw [hfres_val] at hfres_R
  have hfres_nat : Tendsto
      (fun m : ℕ ↦ ∫ x in (-(m : ℝ))..(m : ℝ), contGaussianPred η a bCoeff cMat x y)
      atTop (𝓝 (gaussianFresnelVal η a bCoeff cMat y)) :=
    (hfres_R.comp tendsto_natCast_atTop_atTop).congr fun m ↦ by
      dsimp only [Function.comp_apply]; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ (contGaussianPred_apply _ _ _ _ _ _).symm
  have hloc_lim : Tendsto
      (fun m : ℕ ↦ localWindowVal 𝒟 nSeq m
        (fun j ↦ discLatticeGaussian η a bCoeff cMat (nSeq j)) u)
      atTop (𝓝 (gaussianFresnelVal η a bCoeff cMat y)) :=
    hfres_nat.congr fun m ↦ by rw [localWindowVal_apply, (hloc_m m).limUnder_eq]
  have hp_dvd := mk_mem_quadDivLocus_iff.mp hu
  obtain ⟨hglob_core_Ioc, _⟩ := tendsto_globalGaussianSum_eq_fresnel_limit 𝒟 hdiv htend hA hD ha
    dCoeff hb hp_dvd hy
  obtain ⟨hglob_core_Ico, _⟩ := tendsto_globalGaussianSum_Ico_eq_fresnel_limit 𝒟 hdiv htend hA hD
    ha dCoeff hb hp_dvd hy
  have hquad_lim := (tendsto_ratQuadForm_mul_latticeStep_sq cMat hy).const_mul η
  have hglob_Ioc : Tendsto
      (fun j ↦ globalPeriodSumIoc (nSeq j) A D
        (fun k ↦ discGaussianPred η a bCoeff cMat (nSeq j) k
          (fun i ↦ zmodToCenteredInt (nSeq j) (u j i))))
      (𝒟 : Filter ℕ) (𝓝 (gaussianFresnelVal η a bCoeff cMat y)) :=
    (hfres_val ▸ hquad_lim.mul hglob_core_Ioc).congr fun j ↦ by
      rw [globalPeriodSumIoc_apply]; simp_rw [discGaussianPred_apply, ← Finset.mul_sum]; ring
  have hglob_Ico : Tendsto
      (fun j ↦ globalPeriodSumIco (nSeq j) A D
        (fun k ↦ discGaussianPred η a bCoeff cMat (nSeq j) k
          (fun i ↦ zmodToCenteredInt (nSeq j) (u j i))))
      (𝒟 : Filter ℕ) (𝓝 (gaussianFresnelVal η a bCoeff cMat y)) :=
    (hfres_val ▸ hquad_lim.mul hglob_core_Ico).congr fun j ↦ by
      rw [globalPeriodSumIco_apply]; simp_rw [discGaussianPred_apply, ← Finset.mul_sum]; ring
  exact ⟨hloc_m, hloc_lim, hglob_Ioc, hglob_Ico,
    by rw [globalQuantifierVal_apply, localQuantifierVal_apply, hglob_Ioc.limUnder_eq,
        hloc_lim.limUnder_eq],
    by rw [globalQuantifierIcoVal_apply, localQuantifierVal_apply, hglob_Ico.limUnder_eq,
        hloc_lim.limUnder_eq]⟩

/-- Specialization of `globalQuantifier_eq_localQuantifier_on_dDense` to `evenSqFactorialSeq`
along any nonprincipal ultrafilter `(𝒟 : Filter ℕ) ≤ Filter.cofinite`. -/
theorem globalQuantifier_eq_localQuantifier_evenSqFactorialSeq {r : ℕ} (𝒟 : Ultrafilter ℕ)
    (h𝒟 : (𝒟 : Filter ℕ) ≤ Filter.cofinite) (η : ℂ) {A D : ℕ} (hA : 0 < A) (hD : 0 < D)
    {a : ℚ} (ha : a = (A : ℚ) / D) (dCoeff : Fin r → ℤ) {bCoeff : Fin r → ℚ}
    (hb : ∀ i, bCoeff i = (dCoeff i : ℚ) / D) (cMat : Fin r → Fin r → ℚ)
    {u : (j : ℕ) → Fin r → ZMod (evenSqFactorialSeq j)}
    (hu : Quotient.mk (ultraZModSetoid 𝒟 evenSqFactorialSeq r) u ∈
      quadDivLocus 𝒟 evenSqFactorialSeq A dCoeff)
    {y : Fin r → ℝ}
    (hy : Tendsto (fun j i ↦ latticeStep (evenSqFactorialSeq j) *
      (zmodToCenteredInt (evenSqFactorialSeq j) (u j i) : ℝ)) (𝒟 : Filter ℕ) (𝓝 y)) :
    globalQuantifierVal 𝒟 evenSqFactorialSeq A D
      (fun j ↦ discGaussianPred η a bCoeff cMat (evenSqFactorialSeq j)) u =
      localQuantifierVal 𝒟 evenSqFactorialSeq
        (fun j ↦ discLatticeGaussian η a bCoeff cMat (evenSqFactorialSeq j)) u :=
  (globalQuantifier_eq_localQuantifier_on_dDense 𝒟 (isHighlyDivisible_evenSqFactorialSeq h𝒟)
    η hA hD ha dCoeff hb cMat hu hy).2.2.2.2.1

/-! ### 4. Joint Non-Vacuity Instantiation and Normalization Counterexample -/

/-- Joint non-vacuity instantiation on `Filter.hyperfilter ℕ` and `evenSqFactorialSeq` for the
positive-definite split Gaussian quadratic form `Q(x, y) = 2 * x ^ 2 + 2 * x * y + y ^ 2` and any
target standard-part coordinate `y : Fin 1 → ℝ`, producing a witness in the `d`-dense locus
`quadDivLocus` whose global and local quantifiers coincide at a nonzero value. -/
theorem exists_highlyDivisible_dDense_global_eq_local (y : Fin 1 → ℝ) :
    let 𝒟 : Ultrafilter ℕ := Filter.hyperfilter ℕ
    (𝒟 : Filter ℕ) ≤ Filter.cofinite ∧
    IsHighlyDivisible (𝒟 : Filter ℕ) evenSqFactorialSeq ∧
    IsDDense (quadDivLocus 𝒟 evenSqFactorialSeq 2 (fun _ : Fin 1 ↦ 1)) ∧
    ∃ u : (j : ℕ) → Fin 1 → ZMod (evenSqFactorialSeq j),
      Quotient.mk (ultraZModSetoid 𝒟 evenSqFactorialSeq 1) u ∈
        quadDivLocus 𝒟 evenSqFactorialSeq 2 (fun _ : Fin 1 ↦ 1) ∧
      Tendsto (fun j i ↦ latticeStep (evenSqFactorialSeq j) *
        (zmodToCenteredInt (evenSqFactorialSeq j) (u j i) : ℝ)) (𝒟 : Filter ℕ) (𝓝 y) ∧
      globalQuantifierVal 𝒟 evenSqFactorialSeq 2 1
        (fun j ↦ discGaussianPred 1 2 (fun _ ↦ 1) (fun _ _ ↦ 1) (evenSqFactorialSeq j)) u =
        localQuantifierVal 𝒟 evenSqFactorialSeq
          (fun j ↦ discLatticeGaussian 1 2 (fun _ ↦ 1) (fun _ _ ↦ 1) (evenSqFactorialSeq j)) u ∧
      globalQuantifierVal 𝒟 evenSqFactorialSeq 2 1
        (fun j ↦ discGaussianPred 1 2 (fun _ ↦ 1) (fun _ _ ↦ 1) (evenSqFactorialSeq j)) u =
        gaussianFresnelVal 1 2 (fun _ ↦ 1) (fun _ _ ↦ 1) y ∧
      gaussianFresnelVal 1 2 (fun _ ↦ 1) (fun _ _ ↦ 1) y ≠ 0 := by
  let 𝒟 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have h𝒟 : (𝒟 : Filter ℕ) ≤ Filter.cofinite := Filter.hyperfilter_le_cofinite
  have hdiv : IsHighlyDivisible (𝒟 : Filter ℕ) evenSqFactorialSeq :=
    isHighlyDivisible_evenSqFactorialSeq h𝒟
  have htend : Tendsto evenSqFactorialSeq (𝒟 : Filter ℕ) atTop :=
    hdiv.tendsto_atTop_of_eventually_pos (Filter.Eventually.of_forall evenSqFactorialSeq_pos)
  have hdDense : IsDDense (quadDivLocus 𝒟 evenSqFactorialSeq 2 (fun _ : Fin 1 ↦ 1)) :=
    isDDense_quadDivLocus two_pos (fun _ ↦ 1) (isHighlyDivisible_iff.mp hdiv 2 two_pos)
  obtain ⟨u, hu_mem, hy_tend⟩ := exists_mem_dDense_tendsto_latticeCoord 𝒟 htend hdDense y
  have hmain := globalQuantifier_eq_localQuantifier_on_dDense 𝒟 hdiv 1 two_pos one_pos
    (a := 2) (by norm_num) (fun _ : Fin 1 ↦ 1) (bCoeff := fun _ ↦ 1) (fun _ ↦ by norm_num)
    (fun _ _ ↦ 1) hu_mem hy_tend
  have hval_eq : globalQuantifierVal 𝒟 evenSqFactorialSeq 2 1
      (fun j ↦ discGaussianPred 1 2 (fun _ : Fin 1 ↦ 1) (fun _ _ ↦ 1) (evenSqFactorialSeq j)) u =
      gaussianFresnelVal 1 2 (fun _ : Fin 1 ↦ 1) (fun _ _ ↦ 1) y := by
    rw [globalQuantifierVal_apply, hmain.2.2.1.limUnder_eq]
  have hne : gaussianFresnelVal 1 2 (fun _ : Fin 1 ↦ 1) (fun _ _ ↦ 1) y ≠ 0 := by
    rw [gaussianFresnelVal_apply, one_mul]
    have hsqrt : (Real.sqrt (2 * Real.pi / ((2 : ℚ) : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by push_cast; positivity)).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hsqrt)
      (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  exact ⟨h𝒟, hdiv, hdDense, u, hu_mem, hy_tend, hmain.2.2.2.2.1, hval_eq, hne⟩

/-- Counterexample demonstrating that weighting the single-period global Gaussian sum by `1 / √n`
instead of `dx = √(2π / n)` omits the factor `√(2π)`: for `ψ(k) = exp(-π i k^2 / n)` (`η = 1`,
`a = 1`, `b = 0`, `c = 0`), the `1 / √n`-weighted period sum converges along `(𝒟, nSeq)` to
`exp(-π i / 4)`, which differs from the local quantifier `√(2π) * exp(-π i / 4)`. -/
theorem unscaled_globalSum_ne_localQuantifier (𝒟 : Ultrafilter ℕ)
    {nSeq : ℕ → ℕ} [∀ j, NeZero (nSeq j)] (hdiv : IsHighlyDivisible (𝒟 : Filter ℕ) nSeq) :
    Tendsto
      (fun j ↦ (Real.sqrt (nSeq j : ℝ) : ℂ)⁻¹ *
        ∑ k ∈ Finset.Ioc (-((nSeq j : ℤ) / 2)) ((nSeq j : ℤ) / 2),
          discGaussianPred (r := 0) 1 1 Fin.elim0 Fin.elim0 (nSeq j) k Fin.elim0)
      (𝒟 : Filter ℕ) (𝓝 (Complex.exp (-Real.pi * Complex.I / 4))) ∧
    localQuantifierVal 𝒟 nSeq
      (fun j ↦ discLatticeGaussian (r := 0) 1 1 Fin.elim0 Fin.elim0 (nSeq j))
      (fun _ ↦ Fin.elim0) =
      (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) ∧
    Complex.exp (-Real.pi * Complex.I / 4) ≠
      localQuantifierVal 𝒟 nSeq
        (fun j ↦ discLatticeGaussian (r := 0) 1 1 Fin.elim0 Fin.elim0 (nSeq j))
        (fun _ ↦ Fin.elim0) := by
  have htend : Tendsto nSeq (𝒟 : Filter ℕ) atTop :=
    hdiv.tendsto_atTop_of_eventually_pos (Filter.Eventually.of_forall fun j ↦ NeZero.pos (nSeq j))
  have hunscaled : Tendsto
      (fun j ↦ (Real.sqrt (nSeq j : ℝ) : ℂ)⁻¹ *
        ∑ k ∈ Finset.Ioc (-((nSeq j : ℤ) / 2)) ((nSeq j : ℤ) / 2),
          discGaussianPred (r := 0) 1 1 Fin.elim0 Fin.elim0 (nSeq j) k Fin.elim0)
      (𝒟 : Filter ℕ) (𝓝 (Complex.exp (-Real.pi * Complex.I / 4))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_period_dvd_eq hdiv htend one_pos one_pos] with
      j ⟨hM_pos, hn_eq, _⟩
    have hsum := singlePeriodGaussSum_Ioc_eq_of_dvd one_pos one_pos hM_pos hn_eq
      (dvd_zero (1 : ℤ))
    simp only [one_mul, mul_one, Nat.cast_one, Int.cast_zero, Complex.ofReal_zero, div_one,
      zero_div, zero_pow two_ne_zero, mul_zero, Complex.exp_zero, Real.sqrt_one,
      Complex.ofReal_one] at hsum
    have hdiv2 : (nSeq j : ℤ) / 2 = ((nSeq j / 2 : ℕ) : ℤ) :=
      (Int.natCast_ediv (nSeq j) 2).symm
    rw [hdiv2]; symm
    refine (congrArg ((Real.sqrt (nSeq j : ℝ) : ℂ)⁻¹ * ·)
      (Finset.sum_congr rfl fun k _ ↦ ?_)).trans hsum
    simp [discGaussianPred_apply, ratQuadForm_apply, ratLinearForm_apply]
  have hu_mem : Quotient.mk (ultraZModSetoid 𝒟 nSeq 0) (fun _ ↦ Fin.elim0) ∈
      quadDivLocus 𝒟 nSeq 1 Fin.elim0 :=
    mk_mem_quadDivLocus_iff.mpr (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hy_tend : Tendsto
      (fun j (i : Fin 0) ↦
        latticeStep (nSeq j) * (zmodToCenteredInt (nSeq j) ((fun _ ↦ Fin.elim0) j i) : ℝ))
      (𝒟 : Filter ℕ) (𝓝 Fin.elim0) := tendsto_pi_nhds.mpr fun i ↦ Fin.elim0 i
  have hmain := globalQuantifier_eq_localQuantifier_on_dDense 𝒟 hdiv 1 one_pos one_pos
    (a := 1) (by norm_num) Fin.elim0 (bCoeff := Fin.elim0) (fun i ↦ Fin.elim0 i)
    Fin.elim0 hu_mem hy_tend
  have hloc_eq : localQuantifierVal 𝒟 nSeq
      (fun j ↦ discLatticeGaussian (r := 0) 1 1 Fin.elim0 Fin.elim0 (nSeq j))
      (fun _ ↦ Fin.elim0) =
      (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) := by
    rw [localQuantifierVal_apply, hmain.2.1.limUnder_eq, gaussianFresnelVal_apply]
    simp [realQuadForm_apply, realLinearForm_apply]
  refine ⟨hunscaled, hloc_eq, fun heq ↦ ?_⟩
  rw [hloc_eq] at heq
  have hmul : (1 : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) =
      (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) := by
    simpa only [one_mul] using heq
  have hsq := congrArg (· ^ 2)
    (Complex.ofReal_inj.mp (mul_right_cancel₀ (Complex.exp_ne_zero _) hmul).symm)
  rw [Real.sq_sqrt Real.two_pi_pos.le, one_pow] at hsq; linarith [Real.two_le_pi]

/-- When `a = 0`, `η ≠ 0`, and `b(y) = 0` (for example `y = 0`), the continuous Gaussian integral
underlying `localQuantifierVal` in Theorem 2 (`\label{Thm2}`, `afterDaxioms.tex`, line 913) fails
to converge, so positive definiteness (`a > 0`) is necessary. -/
theorem not_tendsto_contGaussianPred_zero_a {r : ℕ} {η : ℂ} (hη : η ≠ 0) (bCoeff : Fin r → ℚ)
    (cMat : Fin r → Fin r → ℚ) :
    ¬ ∃ L : ℂ, Tendsto
      (fun R : ℝ ↦ ∫ x in (-R)..R, contGaussianPred η 0 bCoeff cMat x 0) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  let c : ℂ := η * Complex.exp (-Complex.I * (realQuadForm cMat 0 : ℂ) / 2)
  have hc : c ≠ 0 := mul_ne_zero hη (Complex.exp_ne_zero _)
  have hconst : ∀ x : ℝ, contGaussianPred η 0 bCoeff cMat x 0 = c := fun x ↦ by
    simp [contGaussianPred_apply, realLinearForm_apply, c]
  have h1 : Tendsto (fun R : ℝ ↦ ∫ _x in (-R)..R, (1 : ℂ)) atTop (𝓝 (c⁻¹ * L)) := by
    have hmul := hL.const_mul c⁻¹
    refine hmul.congr fun R ↦ ?_
    simp_rw [hconst, ← intervalIntegral.integral_const_mul, inv_mul_cancel₀ hc]
  exact not_tendsto_symmIntervalIntegral_one ⟨c⁻¹ * L, h1⟩

end Papers.arxiv_2511_01900
