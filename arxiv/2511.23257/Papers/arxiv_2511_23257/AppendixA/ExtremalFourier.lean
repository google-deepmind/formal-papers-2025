module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2511_23257.AppendixA.Compression

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Appendix A: Spectrum of `muOp` and Extremal Fourier Transforms (`arXiv:2511.23257v1`)

Formalization of the complete operator spectrum of `muOp` on `L²([0, 1])` together with the entire
shifted Fourier transforms `h^±(s)` and `k^±(y)` of the extremal eigenfunctions `f^±` and `g^±`
and the exact determination of all their complex zeros in Appendix A of Alain Connes and
Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the Spectral Action*
(`arXiv:2511.23257v1`, `Araki-final-oct25.tex`, lines 1677–1694).

## Main declarations

- **Full operator spectrum of `muOp`**: `spectrum_muOp_eq`, `spectrum_muOp_re_bounds`.
- **Shifted Fourier transforms of extremal eigenfunctions**: `fourierShifted`,
  `fourierShifted_def`, `differentiable_fourierShifted`, `hPlus`, `hMinus`, `kPlus`, `kMinus`,
  `differentiable_hPlus`, `differentiable_hMinus`, `differentiable_kPlus`,
  `differentiable_kMinus`.
- **Closed forms and exact real zero sets**: `hPlus_eq_of_ne`, `hMinus_eq_of_ne`,
  `kPlus_eq_of_ne`, `kMinus_eq_of_ne`, `hPlus_eq_zero_iff`, `hMinus_eq_zero_iff`,
  `kPlus_eq_zero_iff`, `kMinus_eq_zero_iff`.

## Source correspondence

Coverage of `Araki-final-oct25.tex`, Appendix A (
lines 1677–1694):
- Complete spectrum `{0} ∪ {8 / (4 - (2k + 1)^2) | k ∈ ℤ}` (`Fact A.4`, `lines 1677–1683`):
  `spectrum_muOp_eq`, `spectrum_muOp_re_bounds`.
- Fourier transforms `h^±`, `k^±` and real zeros (`Proposition A.5 (i)`–`(iv)`, `lines 1684–1694`):
  `fourierShifted`, `hPlus`, `hMinus`, `kPlus`, `kMinus`, `differentiable_hPlus`,
  `differentiable_hMinus`, `differentiable_kPlus`, `differentiable_kMinus`, `hPlus_eq_of_ne`,
  `hMinus_eq_of_ne`, `kPlus_eq_of_ne`, `kMinus_eq_of_ne`, `hPlus_eq_zero_iff`,
  `hMinus_eq_zero_iff`, `kPlus_eq_zero_iff`, `kMinus_eq_zero_iff`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2511_23257.AppendixA

/-! ### Full operator spectrum of `muOp` -/

private abbrev UnitL2 := Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))

private def diagLpOp (w : ℤ → ℂ) (hw : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, ‖w k‖ ≤ C) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  let C := hw.choose
  have hC0 : 0 ≤ C := hw.choose_spec.1
  have hCb : ∀ k : ℤ, ‖w k‖ ≤ C := hw.choose_spec.2
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ w k * x k, memℓp_gen (by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
          (((lp.memℓp x).summable (by norm_num)).mul_left (C ^ (2 : ℝ)))
        rw [ENNReal.toReal_ofNat, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hCb k) (by norm_num)) (by positivity))⟩
      map_add' := fun x y ↦ by
        ext k; change w k * (x k + y k) = w k * x k + w k * y k; ring
      map_smul' := fun c x ↦ by
        ext k; change w k * (c * x k) = c * (w k * x k); ring }
    C fun x ↦ by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by norm_num
      let y : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨fun k ↦ w k * x k, memℓp_gen (by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
          (((lp.memℓp x).summable (by norm_num)).mul_left (C ^ (2 : ℝ)))
        rw [ENNReal.toReal_ofNat, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hCb k) (by norm_num)) (by positivity))⟩
      change ‖y‖ ≤ C * ‖x‖
      rw [← Real.rpow_le_rpow_iff (norm_nonneg y) (mul_nonneg hC0 (norm_nonneg x))
          (by norm_num : (0 : ℝ) < 2),
        Real.mul_rpow hC0 (norm_nonneg x), h2, lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp,
        ← h2, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k ↦ ?_)
        ((lp.memℓp y).summable hp) (((lp.memℓp x).summable hp).mul_left _)
      change ‖w k * x k‖ ^ (2 : ℝ≥0∞).toReal ≤ C ^ (2 : ℝ) * ‖x k‖ ^ (2 : ℝ≥0∞).toReal
      rw [ENNReal.toReal_ofNat, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) (hCb k) (by norm_num)) (by positivity)

private lemma diagLpOp_single (w : ℤ → ℂ) (hw : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, ‖w k‖ ≤ C) (k : ℤ) :
    diagLpOp w hw (lp.single 2 k (1 : ℂ)) = w k • lp.single 2 k (1 : ℂ) := by
  ext j
  change w j * (lp.single (E := fun _ : ℤ ↦ ℂ) 2 k (1 : ℂ)) j =
    w k * (lp.single (E := fun _ : ℤ ↦ ℂ) 2 k (1 : ℂ)) j
  rw [lp.single_apply, Pi.single_apply]
  split_ifs with h <;> simp [h]

private def diagAntiOp (w : ℤ → ℂ) (hw : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, ‖w k‖ ≤ C) :
    UnitL2 →L[ℂ] UnitL2 :=
  (antiPeriodicBasis.repr.symm.toContinuousLinearEquiv : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] UnitL2).comp
    ((diagLpOp w hw).comp
      (antiPeriodicBasis.repr.toContinuousLinearEquiv : UnitL2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2))

private lemma diagAntiOp_apply (w : ℤ → ℂ) (hw : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, ‖w k‖ ≤ C) (k : ℤ) :
    diagAntiOp w hw (antiPeriodicBasis k) = w k • antiPeriodicBasis k := by
  change antiPeriodicBasis.repr.symm
      (diagLpOp w hw (antiPeriodicBasis.repr (antiPeriodicBasis k))) = w k • antiPeriodicBasis k
  rw [antiPeriodicBasis.repr_self, diagLpOp_single, map_smul,
    ← antiPeriodicBasis.repr_self, antiPeriodicBasis.repr.symm_apply_apply]

/-- Complete characterization of the spectrum of `muOp`:
`{0} ∪ {8 / (4 - (2k + 1)^2) | k ∈ ℤ}`. -/
theorem spectrum_muOp_eq :
    spectrum ℂ muOp = insert (0 : ℂ) (Set.range fun k : ℤ ↦ (muEig k : ℂ)) := by
  ext z; constructor
  · intro hz
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_range, not_or, not_exists] at hnot
    rcases hnot with ⟨hz0, hzne⟩
    have hzne' : ∀ k : ℤ, z ≠ (muEig k : ℂ) := fun k ↦ Ne.symm (hzne k)
    have hnorm_pos : 0 < ‖z‖ / 2 := half_pos (norm_pos_iff.mpr hz0)
    obtain ⟨K, hK⟩ := exists_nat_gt (Real.sqrt (8 / (‖z‖ / 2) + 4))
    have hK_bound : ∀ k : ℤ, K ≤ k.natAbs → |muEig k| ≤ ‖z‖ / 2 := by
      intro k hk
      have hsq : 8 / (‖z‖ / 2) < (2 * (k : ℝ) + 1) ^ 2 - 4 := by
        have hK2 : (K : ℝ) ^ 2 > 8 / (‖z‖ / 2) + 4 := by
          have : 0 ≤ Real.sqrt (8 / (‖z‖ / 2) + 4) := Real.sqrt_nonneg _
          calc (K : ℝ) ^ 2 > (Real.sqrt (8 / (‖z‖ / 2) + 4)) ^ 2 := by nlinarith
            _ = 8 / (‖z‖ / 2) + 4 := Real.sq_sqrt (by positivity)
        have h2k : (K : ℝ) ≤ |2 * (k : ℝ) + 1| := by
          have : (K : ℤ) ≤ 2 * k + 1 ∨ (K : ℤ) ≤ -(2 * k + 1) := by
            by_cases hk0 : 0 ≤ k
            · left; omega
            · right; omega
          rcases this with h | h
          · exact le_trans (by exact_mod_cast h) (le_abs_self _)
          · exact le_trans (by exact_mod_cast h) (neg_le_abs _)
        calc 8 / (‖z‖ / 2) < (K : ℝ) ^ 2 - 4 := by linarith
          _ ≤ |2 * (k : ℝ) + 1| ^ 2 - 4 := by nlinarith [abs_nonneg (2 * (k : ℝ) + 1)]
          _ = (2 * (k : ℝ) + 1) ^ 2 - 4 := by rw [sq_abs]
      have hneg : 4 - (2 * (k : ℝ) + 1) ^ 2 < 0 := by
        have : 0 < 8 / (‖z‖ / 2) := div_pos (by norm_num) hnorm_pos
        linarith
      rw [muEig_def, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_neg hneg,
        show -(4 - (2 * (k : ℝ) + 1) ^ 2) = (2 * (k : ℝ) + 1) ^ 2 - 4 by ring,
        div_le_iff₀ (by linarith)]
      rw [div_lt_iff₀ hnorm_pos] at hsq; linarith
    let s : Finset ℤ := Finset.Icc (-(K : ℤ)) K
    have hsne : s.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let m0 : ℝ := s.inf' hsne fun k ↦ ‖z - (muEig k : ℂ)‖
    have hm0 : 0 < m0 := (Finset.lt_inf'_iff hsne).mpr fun k _ ↦
      norm_pos_iff.mpr (sub_ne_zero.mpr (hzne' k))
    let δ : ℝ := min (‖z‖ / 2) m0
    have hδ : 0 < δ := lt_min hnorm_pos hm0
    let w : ℤ → ℂ := fun k ↦ (z - (muEig k : ℂ))⁻¹
    have hw : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, ‖w k‖ ≤ C := by
      refine ⟨δ⁻¹, (inv_pos.mpr hδ).le, fun k ↦ ?_⟩
      change ‖(z - (muEig k : ℂ))⁻¹‖ ≤ δ⁻¹
      rw [norm_inv, inv_le_inv₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hzne' k))) hδ]
      by_cases hk : k ∈ s
      · exact (min_le_right _ _).trans (Finset.inf'_le _ hk)
      · have hle : K ≤ k.natAbs := by
          simp only [s, Finset.mem_Icc, not_and, not_le] at hk; omega
        have h1 : ‖z‖ / 2 ≤ ‖z - (muEig k : ℂ)‖ := by
          have := norm_sub_norm_le z (muEig k : ℂ)
          rw [Complex.norm_real, Real.norm_eq_abs] at this
          linarith [hK_bound k hle]
        exact (min_le_left _ _).trans h1
    let R := diagAntiOp w hw
    have hmul : ∀ T : UnitL2 →L[ℂ] UnitL2,
        (∀ k : ℤ, T (antiPeriodicBasis k) = antiPeriodicBasis k) → T = 1 := by
      intro T hT; refine ContinuousLinearMap.ext fun f ↦ ?_
      have hf := (antiPeriodicBasis.hasSum_repr f).mapL T
      simp_rw [map_smul, hT] at hf
      exact hf.unique (antiPeriodicBasis.hasSum_repr f)
    have h1 : (algebraMap ℂ (UnitL2 →L[ℂ] UnitL2) z - muOp) * R = 1 := hmul _ fun k ↦ by
      change (z • (1 : UnitL2 →L[ℂ] UnitL2) - muOp) (R (antiPeriodicBasis k)) = antiPeriodicBasis k
      rw [diagAntiOp_apply, map_smul, sub_apply, smul_apply, one_apply_eq_self,
        coe_antiPeriodicBasis, muOp_antiPeriodicModeLp, ← coe_antiPeriodicBasis, ← sub_smul,
        smul_smul]
      dsimp only [w]
      rw [inv_mul_cancel₀ (sub_ne_zero.mpr (hzne' k)), one_smul]
    have h2 : R * (algebraMap ℂ (UnitL2 →L[ℂ] UnitL2) z - muOp) = 1 := hmul _ fun k ↦ by
      change R ((z • (1 : UnitL2 →L[ℂ] UnitL2) - muOp) (antiPeriodicBasis k)) = antiPeriodicBasis k
      rw [sub_apply, smul_apply, one_apply_eq_self, coe_antiPeriodicBasis, muOp_antiPeriodicModeLp,
        ← coe_antiPeriodicBasis, ← sub_smul, map_smul, diagAntiOp_apply, smul_smul]
      dsimp only [w]
      rw [mul_inv_cancel₀ (sub_ne_zero.mpr (hzne' k)), one_smul]
    exact hz (spectrum.mem_resolventSet_iff.mp ⟨⟨algebraMap ℂ _ z - muOp, R, h1, h2⟩, rfl⟩)
  · rintro (rfl | ⟨k, rfl⟩)
    · rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff]
      rintro ⟨u, hu⟩
      let T : UnitL2 →L[ℂ] UnitL2 := ↑u⁻¹
      obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (Real.sqrt (8 * ‖T‖ + 4))
      have hlt : 8 * ‖T‖ < (2 * (k : ℝ) + 1) ^ 2 - 4 := by
        have hk2 : 8 * ‖T‖ + 4 < (k : ℝ) ^ 2 := by
          have : 0 ≤ Real.sqrt (8 * ‖T‖ + 4) := Real.sqrt_nonneg _
          calc 8 * ‖T‖ + 4 = (Real.sqrt (8 * ‖T‖ + 4)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
            _ < (k : ℝ) ^ 2 := by nlinarith
        have h2k : (k : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hid : T (muOp (antiPeriodicBasis k)) = antiPeriodicBasis k := by
        change ((↑u⁻¹ : UnitL2 →L[ℂ] UnitL2) * muOp) (antiPeriodicBasis k) = antiPeriodicBasis k
        rw [← hu, u.inv_mul]; rfl
      rw [coe_antiPeriodicBasis, muOp_antiPeriodicModeLp, ← coe_antiPeriodicBasis,
        map_smul] at hid
      have hnorm : (1 : ℝ) = |muEig k| * ‖T (antiPeriodicBasis k)‖ := by
        have := congrArg norm hid
        rw [antiPeriodicBasis.orthonormal.1 k, norm_smul, Complex.norm_real,
          Real.norm_eq_abs] at this
        exact this.symm
      have hle : |muEig k| * ‖T (antiPeriodicBasis k)‖ ≤ |muEig k| * ‖T‖ := by
        have hTo := ContinuousLinearMap.le_opNorm T (antiPeriodicBasis k)
        rw [antiPeriodicBasis.orthonormal.1 k, mul_one] at hTo
        exact mul_le_mul_of_nonneg_left hTo (abs_nonneg _)
      have hneg : 4 - (2 * ((k : ℤ) : ℝ) + 1) ^ 2 < 0 := by
        have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (norm_nonneg T); push_cast; linarith
      rw [muEig_def, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_neg hneg,
        show -(4 - (2 * ((k : ℤ) : ℝ) + 1) ^ 2) = (2 * (k : ℝ) + 1) ^ 2 - 4 by
          push_cast; ring] at hnorm hle
      have hdiv_lt : 8 / ((2 * (k : ℝ) + 1) ^ 2 - 4) * ‖T‖ < 1 := by
        have hpos_den : 0 < (2 * (k : ℝ) + 1) ^ 2 - 4 := by
          linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (norm_nonneg T)]
        rw [div_mul_eq_mul_div, div_lt_one hpos_den]
        exact hlt
      linarith
    · change (muEig k : ℂ) ∈ spectrum ℂ muOp
      rw [spectrum.mem_iff]
      rintro ⟨u, hu⟩
      have h0 : (algebraMap ℂ (UnitL2 →L[ℂ] UnitL2) (muEig k : ℂ) - muOp) (antiPeriodicBasis k) =
          0 := by
        change ((muEig k : ℂ) • (1 : UnitL2 →L[ℂ] UnitL2) - muOp) (antiPeriodicBasis k) = 0
        rw [sub_apply, smul_apply, one_apply_eq_self, coe_antiPeriodicBasis,
          muOp_antiPeriodicModeLp, ← coe_antiPeriodicBasis, sub_self]
      have h1 : antiPeriodicBasis k = 0 := by
        calc antiPeriodicBasis k =
            ((↑u⁻¹ : UnitL2 →L[ℂ] UnitL2) * ↑u) (antiPeriodicBasis k) := by rw [u.inv_mul]; rfl
          _ = (↑u⁻¹ : UnitL2 →L[ℂ] UnitL2)
                ((algebraMap ℂ (UnitL2 →L[ℂ] UnitL2) (muEig k : ℂ) - muOp)
                  (antiPeriodicBasis k)) := by rw [← hu]; rfl
          _ = 0 := by rw [h0, map_zero]
      have h2 := congrArg norm h1
      rw [antiPeriodicBasis.orthonormal.1 k, norm_zero] at h2
      norm_num at h2

/-- Every element of `spectrum ℂ muOp` has real part in `[-8 / 5, 8 / 3]`. -/
theorem spectrum_muOp_re_bounds {z : ℂ} (hz : z ∈ spectrum ℂ muOp) :
    -(8 / 5 : ℝ) ≤ z.re ∧ z.re ≤ 8 / 3 := by
  rw [spectrum_muOp_eq] at hz
  rcases hz with rfl | ⟨k, rfl⟩
  · norm_num
  · simpa using ⟨min_le_muEig k, muEig_le_max k⟩

/-! ### Shifted Fourier transforms of extremal eigenfunctions and their zeros -/

/-- Shifted Fourier transform `f̂(s) = ∫_{-1/2}^{1/2} f(x + 1/2) exp(-i s x) dx`. -/
@[expose] def fourierShifted (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x in (-1 / 2 : ℝ)..(1 / 2), f (x + 1 / 2) * Complex.exp (-Complex.I * s * x)

/-- Definitional formula for `fourierShifted`. -/
theorem fourierShifted_def (f : ℝ → ℂ) (s : ℂ) :
    fourierShifted f s =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2), f (x + 1 / 2) * Complex.exp (-Complex.I * s * x) := rfl

/-- Fourier transform `h^+(s)` of `f^+(x + 1/2)`. -/
@[expose] def hPlus (s : ℂ) : ℂ := fourierShifted (fun x ↦ (fPlusFun x : ℂ)) s
/-- Definitional formula for `hPlus`. -/
theorem hPlus_def (s : ℂ) : hPlus s = fourierShifted (fun x ↦ (fPlusFun x : ℂ)) s := rfl

/-- Fourier transform `h^-(s)` of `f^-(x + 1/2)`. -/
@[expose] def hMinus (s : ℂ) : ℂ := fourierShifted (fun x ↦ (fMinusFun x : ℂ)) s
/-- Definitional formula for `hMinus`. -/
theorem hMinus_def (s : ℂ) : hMinus s = fourierShifted (fun x ↦ (fMinusFun x : ℂ)) s := rfl

/-- Fourier transform `k^+(y)` of `g^+(x + 1/2)`. -/
@[expose] def kPlus (y : ℂ) : ℂ := fourierShifted (fun x ↦ (gPlusFun x : ℂ)) y
/-- Definitional formula for `kPlus`. -/
theorem kPlus_def (y : ℂ) : kPlus y = fourierShifted (fun x ↦ (gPlusFun x : ℂ)) y := rfl

/-- Fourier transform `k^-(y)` of `g^-(x + 1/2)`. -/
@[expose] def kMinus (y : ℂ) : ℂ := fourierShifted (fun x ↦ (gMinusFun x : ℂ)) y
/-- Definitional formula for `kMinus`. -/
theorem kMinus_def (y : ℂ) : kMinus y = fourierShifted (fun x ↦ (gMinusFun x : ℂ)) y := rfl

/-- For continuous `f`, `fourierShifted f` is an entire function (`Differentiable ℂ`). -/
theorem differentiable_fourierShifted {f : ℝ → ℂ} (hf : Continuous f) :
    Differentiable ℂ (fourierShifted f) := by
  intro s₀
  have hf_shift : Continuous fun x : ℝ ↦ f (x + 1 / 2) := hf.comp (by fun_prop)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
    hf_shift.continuousOn
  let F : ℂ → ℝ → ℂ := fun s x ↦ f (x + 1 / 2) * Complex.exp (-Complex.I * s * x)
  let F' : ℂ → ℝ → ℂ := fun s x ↦
    (-Complex.I * x) * f (x + 1 / 2) * Complex.exp (-Complex.I * s * x)
  have hmeas : ∀ᶠ s in 𝓝 s₀,
      AEStronglyMeasurable (F s) (volume.restrict (Set.uIoc (-1 / 2) (1 / 2))) :=
    Filter.Eventually.of_forall fun s ↦ (hf_shift.mul
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-Complex.I * s * x))).aestronglyMeasurable
  have hint : IntervalIntegrable (F s₀) volume (-1 / 2) (1 / 2) :=
    (hf_shift.mul (by fun_prop)).intervalIntegrable _ _
  have hmeas' : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.uIoc (-1 / 2) (1 / 2))) :=
    ((by fun_prop : Continuous fun x : ℝ ↦ (-Complex.I * (x : ℂ)) * f (x + 1 / 2)).mul
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-Complex.I * s₀ * x))).aestronglyMeasurable
  let B : ℝ := max M 0 * Real.exp (‖s₀‖ + 1)
  have hbound : ∀ᵐ x ∂volume, x ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2) →
      ∀ s ∈ Metric.ball s₀ 1, ‖F' s x‖ ≤ B := by
    refine Filter.Eventually.of_forall fun x hx s hs ↦ ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have hx1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hf_bd : ‖f (x + 1 / 2)‖ ≤ max M 0 :=
      (hM x ⟨hx.1.le, hx.2⟩).trans (le_max_left _ _)
    have hs_bd : ‖s‖ ≤ ‖s₀‖ + 1 := by
      have := norm_sub_norm_le s s₀; rw [Metric.mem_ball, dist_eq_norm] at hs; linarith
    have hexp_bd : ‖Complex.exp (-Complex.I * s * x)‖ ≤ Real.exp (‖s₀‖ + 1) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      calc (-Complex.I * s * x).re ≤ ‖-Complex.I * s * x‖ := Complex.re_le_norm _
        _ = ‖s‖ * |x| := by simp [Real.norm_eq_abs]
        _ ≤ (‖s₀‖ + 1) * 1 := by gcongr
        _ = ‖s₀‖ + 1 := mul_one _
    calc ‖F' s x‖ = |x| * ‖f (x + 1 / 2)‖ * ‖Complex.exp (-Complex.I * s * x)‖ := by simp [F']
      _ ≤ 1 * max M 0 * Real.exp (‖s₀‖ + 1) := by gcongr
      _ = B := by ring
  have hdiff : ∀ᵐ x ∂volume, x ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2) →
      ∀ s ∈ Metric.ball s₀ 1, HasDerivAt (fun u ↦ F u x) (F' s x) s := by
    refine Filter.Eventually.of_forall fun x _ s _ ↦ ?_
    have hd : HasDerivAt (fun u : ℂ ↦ -Complex.I * u * x) (-Complex.I * x) s := by
      simpa using ((hasDerivAt_id s).const_mul (-Complex.I)).mul_const (x : ℂ)
    simpa only [F, F'] using (hd.cexp.const_mul (f (x + 1 / 2))).congr_deriv (by ring)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ one_pos) hmeas hint hmeas' hbound intervalIntegrable_const
    hdiff).2.differentiableAt

/-- `h^+` is entire. -/
theorem differentiable_hPlus : Differentiable ℂ hPlus :=
  differentiable_fourierShifted (f := fun x ↦ (fPlusFun x : ℂ))
    (by simp only [fPlusFun_def]; fun_prop)

/-- `h^-` is entire. -/
theorem differentiable_hMinus : Differentiable ℂ hMinus :=
  differentiable_fourierShifted (f := fun x ↦ (fMinusFun x : ℂ))
    (by simp only [fMinusFun_def]; fun_prop)

/-- `k^+` is entire. -/
theorem differentiable_kPlus : Differentiable ℂ kPlus :=
  differentiable_fourierShifted (f := fun x ↦ (gPlusFun x : ℂ))
    (by simp only [gPlusFun_def]; fun_prop)

/-- `k^-` is entire. -/
theorem differentiable_kMinus : Differentiable ℂ kMinus :=
  differentiable_fourierShifted (f := fun x ↦ (gMinusFun x : ℂ))
    (by simp only [gMinusFun_def]; fun_prop)

private lemma integral_half_exp_sub (ω : ℝ) (s : ℂ) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2), Complex.exp ((Complex.I * ω - Complex.I * s) * x) =
      if s = ω then 1 else 2 * Complex.sin (((ω : ℂ) - s) / 2) / ((ω : ℂ) - s) := by
  by_cases hs : s = ω
  · subst hs; simp; norm_num
  · have hne : (ω : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
    have hc : Complex.I * ω - Complex.I * s ≠ 0 := by
      rw [show Complex.I * ω - Complex.I * s = Complex.I * ((ω : ℂ) - s) by ring]
      exact mul_ne_zero Complex.I_ne_zero hne
    simp only [hs, ↓reduceIte]
    rw [integral_exp_mul_complex hc, Complex.sin]
    simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
    have e1 : (Complex.I * ω - Complex.I * s) * (1 / 2 : ℂ) =
        (((ω : ℂ) - s) / 2) * Complex.I := by ring
    have e2 : (Complex.I * ω - Complex.I * s) * (-1 / 2 : ℂ) =
        -(((ω : ℂ) - s) / 2) * Complex.I := by ring
    rw [e1, e2]; field_simp; rw [Complex.I_sq]; ring

private lemma integral_cos_mul_exp_sub (ω : ℝ) (s : ℂ) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2), (Real.cos (ω * x) : ℂ) * Complex.exp (-Complex.I * s * x) =
      (1 / 2 : ℂ) *
        ((if s = ω then 1 else 2 * Complex.sin (((ω : ℂ) - s) / 2) / ((ω : ℂ) - s)) +
          (if s = (-ω : ℝ) then 1
            else 2 * Complex.sin ((((-ω : ℝ) : ℂ) - s) / 2) / (((-ω : ℝ) : ℂ) - s))) := by
  have hrew : (fun x : ℝ ↦ (Real.cos (ω * x) : ℂ) * Complex.exp (-Complex.I * s * x)) =
      fun x : ℝ ↦ (1 / 2 : ℂ) * (Complex.exp ((Complex.I * ω - Complex.I * s) * x) +
        Complex.exp ((Complex.I * (-ω : ℝ) - Complex.I * s) * x)) := by
    ext x
    rw [ofReal_cos_eq_exp]
    have h1 : Complex.exp (Complex.I * (ω * x : ℝ)) * Complex.exp (-Complex.I * s * x) =
        Complex.exp ((Complex.I * ω - Complex.I * s) * x) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (-Complex.I * (ω * x : ℝ)) * Complex.exp (-Complex.I * s * x) =
        Complex.exp ((Complex.I * (-ω : ℝ) - Complex.I * s) * x) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [add_div, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, h1, h2]; ring
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_half_exp_sub ω s, integral_half_exp_sub (-ω) s]

private lemma integral_sin_mul_exp_sub (ω : ℝ) (s : ℂ) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2), (Real.sin (ω * x) : ℂ) * Complex.exp (-Complex.I * s * x) =
      (1 / (2 * Complex.I)) *
        ((if s = ω then 1 else 2 * Complex.sin (((ω : ℂ) - s) / 2) / ((ω : ℂ) - s)) -
          (if s = (-ω : ℝ) then 1
            else 2 * Complex.sin ((((-ω : ℝ) : ℂ) - s) / 2) / (((-ω : ℝ) : ℂ) - s))) := by
  have hrew : (fun x : ℝ ↦ (Real.sin (ω * x) : ℂ) * Complex.exp (-Complex.I * s * x)) =
      fun x : ℝ ↦ (1 / (2 * Complex.I)) * (Complex.exp ((Complex.I * ω - Complex.I * s) * x) -
        Complex.exp ((Complex.I * (-ω : ℝ) - Complex.I * s) * x)) := by
    ext x
    rw [ofReal_sin_eq_exp]
    have h1 : Complex.exp (Complex.I * (ω * x : ℝ)) * Complex.exp (-Complex.I * s * x) =
        Complex.exp ((Complex.I * ω - Complex.I * s) * x) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (-Complex.I * (ω * x : ℝ)) * Complex.exp (-Complex.I * s * x) =
        Complex.exp ((Complex.I * (-ω : ℝ) - Complex.I * s) * x) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [sub_div, sub_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, h1, h2]; ring
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_half_exp_sub ω s, integral_half_exp_sub (-ω) s]

private lemma integral_cos_at_pm {ω : ℝ} (hω : ω ≠ 0) (hsin : Complex.sin (ω : ℂ) = 0)
    {s : ℂ} (hs : s = ω ∨ s = -ω) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2), (Real.cos (ω * x) : ℂ) * Complex.exp (-Complex.I * s * x) =
      1 / 2 := by
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  rw [integral_cos_mul_exp_sub, Complex.ofReal_neg]
  rcases hs with rfl | rfl
  · have hne : (ω : ℂ) ≠ -(ω : ℂ) := fun h ↦ hωC (by linear_combination h / 2)
    simp only [↓reduceIte, hne, show (-(ω : ℂ) - ω) / 2 = -(ω : ℂ) by ring, Complex.sin_neg, hsin]
    norm_num
  · have hne : -(ω : ℂ) ≠ (ω : ℂ) := fun h ↦ hωC (by linear_combination -h / 2)
    simp only [↓reduceIte, hne, show ((ω : ℂ) - -ω) / 2 = (ω : ℂ) by ring, hsin]
    norm_num

private lemma integral_sin_at_pm_ne_zero {ω : ℝ} (hω : ω ≠ 0) (hsin : Complex.sin (ω : ℂ) = 0)
    {s : ℂ} (hs : s = ω ∨ s = -ω) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2), (Real.sin (ω * x) : ℂ) * Complex.exp (-Complex.I * s * x) ≠
      0 := by
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [integral_sin_mul_exp_sub, Complex.ofReal_neg]
  rcases hs with rfl | rfl
  · have hne : (ω : ℂ) ≠ -(ω : ℂ) := fun h ↦ hωC (by linear_combination h / 2)
    simp only [↓reduceIte, hne, show (-(ω : ℂ) - ω) / 2 = -(ω : ℂ) by ring, Complex.sin_neg, hsin,
      neg_zero, mul_zero, zero_div, sub_zero, mul_one]
    exact div_ne_zero one_ne_zero h2i
  · have hne : -(ω : ℂ) ≠ (ω : ℂ) := fun h ↦ hωC (by linear_combination -h / 2)
    simp only [↓reduceIte, hne, show ((ω : ℂ) - -ω) / 2 = (ω : ℂ) by ring, hsin, mul_zero,
      zero_div, zero_sub, mul_neg, mul_one]
    exact neg_ne_zero.mpr (div_ne_zero one_ne_zero h2i)

private lemma hPlus_eq_integral_cos (s : ℂ) :
    hPlus s = ∫ x in (-1 / 2 : ℝ)..(1 / 2),
      (Real.cos (Real.pi * x) : ℂ) * Complex.exp (-Complex.I * s * x) := by
  rw [hPlus_def, fourierShifted_def]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [fPlusFun_def, show Real.pi * (x + 1 / 2) = Real.pi * x + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two]

private lemma hMinus_eq_neg_integral_sin (s : ℂ) :
    hMinus s = -∫ x in (-1 / 2 : ℝ)..(1 / 2),
      (Real.sin (Real.pi * x) : ℂ) * Complex.exp (-Complex.I * s * x) := by
  rw [hMinus_def, fourierShifted_def, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [fMinusFun_def, show Real.pi * (x + 1 / 2) = Real.pi * x + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two, Complex.ofReal_neg, neg_mul]

private lemma kPlus_eq_neg_integral_cos (y : ℂ) :
    kPlus y = -∫ x in (-1 / 2 : ℝ)..(1 / 2),
      (Real.cos ((3 * Real.pi) * x) : ℂ) * Complex.exp (-Complex.I * y * x) := by
  rw [kPlus_def, fourierShifted_def, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [gPlusFun_def,
    show 3 * Real.pi * (x + 1 / 2) = (3 * Real.pi * x + Real.pi) + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two, Real.cos_add_pi, Complex.ofReal_neg, neg_mul]

private lemma kMinus_eq_integral_sin (y : ℂ) :
    kMinus y = ∫ x in (-1 / 2 : ℝ)..(1 / 2),
      (Real.sin ((3 * Real.pi) * x) : ℂ) * Complex.exp (-Complex.I * y * x) := by
  rw [kMinus_def, fourierShifted_def]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [gMinusFun_def,
    show 3 * Real.pi * (x + 1 / 2) = (3 * Real.pi * x + Real.pi) + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two, Real.sin_add_pi, neg_neg]

/-- Closed form `h^+(s) = 2π cos(s / 2) / (π^2 - s^2)` for `s ≠ ±π`. -/
theorem hPlus_eq_of_ne {s : ℂ} (hs1 : s ≠ Real.pi) (hs2 : s ≠ -Real.pi) :
    hPlus s = 2 * Real.pi * Complex.cos (s / 2) / (Real.pi ^ 2 - s ^ 2) := by
  have hs2'' : s ≠ ((-Real.pi : ℝ) : ℂ) := by simpa using hs2
  rw [hPlus_eq_integral_cos, integral_cos_mul_exp_sub]
  simp only [hs1, hs2'', ↓reduceIte]
  have hs1' : (Real.pi : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hs2' : (Real.pi : ℂ) + s ≠ 0 := fun h ↦ hs2 (eq_neg_of_add_eq_zero_right h)
  have hsin1 : Complex.sin (((Real.pi : ℂ) - s) / 2) = Complex.cos (s / 2) := by
    rw [show ((Real.pi : ℂ) - s) / 2 = Real.pi / 2 - s / 2 by ring, Complex.sin_pi_div_two_sub]
  have hsin2 : Complex.sin ((((-Real.pi : ℝ) : ℂ) - s) / 2) = -Complex.cos (s / 2) := by
    rw [Complex.ofReal_neg, show (-(Real.pi : ℂ) - s) / 2 = -(Real.pi / 2 - (-s / 2)) by ring,
      Complex.sin_neg, Complex.sin_pi_div_two_sub, neg_div, Complex.cos_neg]
  have hsq : (Real.pi : ℂ) ^ 2 - s ^ 2 ≠ 0 := by
    rw [show (Real.pi : ℂ) ^ 2 - s ^ 2 = ((Real.pi : ℂ) - s) * (Real.pi + s) by ring]
    exact mul_ne_zero hs1' hs2'
  rw [hsin1, hsin2, Complex.ofReal_neg]
  field_simp; ring

/-- Closed form `h^-(s) = 2 i s cos(s / 2) / (π^2 - s^2)` for `s ≠ ±π`. -/
theorem hMinus_eq_of_ne {s : ℂ} (hs1 : s ≠ Real.pi) (hs2 : s ≠ -Real.pi) :
    hMinus s = 2 * Complex.I * s * Complex.cos (s / 2) / (Real.pi ^ 2 - s ^ 2) := by
  have hs2'' : s ≠ ((-Real.pi : ℝ) : ℂ) := by simpa using hs2
  rw [hMinus_eq_neg_integral_sin, integral_sin_mul_exp_sub]
  simp only [hs1, hs2'', ↓reduceIte]
  have hs1' : (Real.pi : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hs2' : (Real.pi : ℂ) + s ≠ 0 := fun h ↦ hs2 (eq_neg_of_add_eq_zero_right h)
  have hsin1 : Complex.sin (((Real.pi : ℂ) - s) / 2) = Complex.cos (s / 2) := by
    rw [show ((Real.pi : ℂ) - s) / 2 = Real.pi / 2 - s / 2 by ring, Complex.sin_pi_div_two_sub]
  have hsin2 : Complex.sin ((((-Real.pi : ℝ) : ℂ) - s) / 2) = -Complex.cos (s / 2) := by
    rw [Complex.ofReal_neg, show (-(Real.pi : ℂ) - s) / 2 = -(Real.pi / 2 - (-s / 2)) by ring,
      Complex.sin_neg, Complex.sin_pi_div_two_sub, neg_div, Complex.cos_neg]
  have hsq : (Real.pi : ℂ) ^ 2 - s ^ 2 ≠ 0 := by
    rw [show (Real.pi : ℂ) ^ 2 - s ^ 2 = ((Real.pi : ℂ) - s) * (Real.pi + s) by ring]
    exact mul_ne_zero hs1' hs2'
  rw [hsin1, hsin2, Complex.ofReal_neg]
  field_simp; rw [Complex.I_sq]; ring

/-- Closed form `k^+(y) = 6π cos(y / 2) / (9π^2 - y^2)` for `y ≠ ±3π`. -/
theorem kPlus_eq_of_ne {y : ℂ} (hy1 : y ≠ 3 * Real.pi) (hy2 : y ≠ -(3 * Real.pi)) :
    kPlus y = 6 * Real.pi * Complex.cos (y / 2) / (9 * Real.pi ^ 2 - y ^ 2) := by
  have hy1'' : y ≠ ((3 * Real.pi : ℝ) : ℂ) := by simpa using hy1
  have hy2'' : y ≠ ((-(3 * Real.pi) : ℝ) : ℂ) := by simpa using hy2
  rw [kPlus_eq_neg_integral_cos, integral_cos_mul_exp_sub]
  simp only [hy1'', hy2'', ↓reduceIte]
  have hy1' : 3 * (Real.pi : ℂ) - y ≠ 0 := sub_ne_zero.mpr (by simpa using hy1.symm)
  have hy2' : 3 * (Real.pi : ℂ) + y ≠ 0 := fun h ↦ hy2 (eq_neg_of_add_eq_zero_right h)
  have hsin1 : Complex.sin (((3 * Real.pi : ℝ) - y) / 2) = -Complex.cos (y / 2) := by
    rw [show (((3 * Real.pi : ℝ) : ℂ) - y) / 2 = (Real.pi / 2 - y / 2) + Real.pi by
        push_cast; ring,
      Complex.sin_add_pi, Complex.sin_pi_div_two_sub]
  have hsin2 : Complex.sin (((-(3 * Real.pi) : ℝ) - y) / 2) = Complex.cos (y / 2) := by
    rw [show (((-(3 * Real.pi) : ℝ) : ℂ) - y) / 2 = -((Real.pi / 2 - (-y / 2)) + Real.pi) by
        push_cast; ring,
      Complex.sin_neg, Complex.sin_add_pi, Complex.sin_pi_div_two_sub, neg_div, Complex.cos_neg,
      neg_neg]
  rw [hsin1, hsin2, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
    show 9 * (Real.pi : ℂ) ^ 2 - y ^ 2 = (3 * (Real.pi : ℂ) - y) * (3 * Real.pi + y) by ring]
  field_simp; ring

/-- Closed form `k^-(y) = -2 i y cos(y / 2) / (y^2 - 9π^2)` for `y ≠ ±3π`. -/
theorem kMinus_eq_of_ne {y : ℂ} (hy1 : y ≠ 3 * Real.pi) (hy2 : y ≠ -(3 * Real.pi)) :
    kMinus y = -2 * Complex.I * y * Complex.cos (y / 2) / (y ^ 2 - 9 * Real.pi ^ 2) := by
  have hy1'' : y ≠ ((3 * Real.pi : ℝ) : ℂ) := by simpa using hy1
  have hy2'' : y ≠ ((-(3 * Real.pi) : ℝ) : ℂ) := by simpa using hy2
  rw [kMinus_eq_integral_sin, integral_sin_mul_exp_sub]
  simp only [hy1'', hy2'', ↓reduceIte]
  have hy1' : 3 * (Real.pi : ℂ) - y ≠ 0 := sub_ne_zero.mpr (by simpa using hy1.symm)
  have hy2' : 3 * (Real.pi : ℂ) + y ≠ 0 := fun h ↦ hy2 (eq_neg_of_add_eq_zero_right h)
  have hsin1 : Complex.sin (((3 * Real.pi : ℝ) - y) / 2) = -Complex.cos (y / 2) := by
    rw [show (((3 * Real.pi : ℝ) : ℂ) - y) / 2 = (Real.pi / 2 - y / 2) + Real.pi by
        push_cast; ring,
      Complex.sin_add_pi, Complex.sin_pi_div_two_sub]
  have hsin2 : Complex.sin (((-(3 * Real.pi) : ℝ) - y) / 2) = Complex.cos (y / 2) := by
    rw [show (((-(3 * Real.pi) : ℝ) : ℂ) - y) / 2 = -((Real.pi / 2 - (-y / 2)) + Real.pi) by
        push_cast; ring,
      Complex.sin_neg, Complex.sin_add_pi, Complex.sin_pi_div_two_sub, neg_div, Complex.cos_neg,
      neg_neg]
  rw [hsin1, hsin2, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
    show y ^ 2 - 9 * (Real.pi : ℂ) ^ 2 = -(3 * (Real.pi : ℂ) - y) * (3 * Real.pi + y) by ring]
  field_simp; rw [Complex.I_sq]; ring

private lemma sin_three_pi : Complex.sin ((3 * Real.pi : ℝ) : ℂ) = 0 := by
  rw [show ((3 * Real.pi : ℝ) : ℂ) = ((3 : ℤ) : ℂ) * Real.pi by push_cast; ring,
    Complex.sin_int_mul_pi]

private lemma odd_int_mul_pi_eq {k m : ℤ}
    (h : ((2 * k + 1 : ℤ) : ℂ) * Real.pi = (m : ℂ) * Real.pi) : 2 * k + 1 = m := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact_mod_cast mul_right_cancel₀ hpi h

/-- Exact zeros of `h^+`: `{(2k + 1)π | k ∈ ℤ} \ {±π}`. -/
theorem hPlus_eq_zero_iff (s : ℂ) :
    hPlus s = 0 ↔ ∃ k : ℤ, k ≠ 0 ∧ k ≠ -1 ∧ s = ((2 * k + 1 : ℤ) : ℂ) * Real.pi := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hs : s = Real.pi ∨ s = -Real.pi
  · refine ⟨fun h ↦ ?_, ?_⟩
    · rw [hPlus_eq_integral_cos,
        integral_cos_at_pm Real.pi_ne_zero Complex.sin_pi hs] at h
      norm_num at h
    · rintro ⟨k, hk0, hk1, rfl⟩
      rcases hs with h1 | h2
      · have := odd_int_mul_pi_eq (k := k) (m := 1) (by push_cast at h1 ⊢; linear_combination h1)
        omega
      · have := odd_int_mul_pi_eq (k := k) (m := -1) (by push_cast at h2 ⊢; linear_combination h2)
        omega
  · push Not at hs
    rcases hs with ⟨hs1, hs2⟩
    rw [hPlus_eq_of_ne hs1 hs2, div_eq_zero_iff]
    have hden : (Real.pi : ℂ) ^ 2 - s ^ 2 ≠ 0 := by
      rw [show (Real.pi : ℂ) ^ 2 - s ^ 2 = ((Real.pi : ℂ) - s) * (Real.pi + s) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hs1))
        (fun h ↦ hs2 (eq_neg_of_add_eq_zero_right h))
    rw [or_iff_left hden, mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero hpi),
      Complex.cos_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      have hs_eq : s = ((2 * k + 1 : ℤ) : ℂ) * Real.pi := by
        push_cast; linear_combination 2 * hk
      refine ⟨k, ?_, ?_, hs_eq⟩
      · rintro rfl; exact hs1 (by simpa using hs_eq)
      · rintro rfl; exact hs2 (by simpa using hs_eq)
    · rintro ⟨k, _, _, rfl⟩
      exact ⟨k, by push_cast; ring⟩

/-- Exact zeros of `h^-`: `{0} ∪ {(2k + 1)π | k ∈ ℤ} \ {±π}`. -/
theorem hMinus_eq_zero_iff (s : ℂ) :
    hMinus s = 0 ↔ s = 0 ∨ ∃ k : ℤ, k ≠ 0 ∧ k ≠ -1 ∧ s = ((2 * k + 1 : ℤ) : ℂ) * Real.pi := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hs : s = Real.pi ∨ s = -Real.pi
  · refine ⟨fun h ↦ ?_, ?_⟩
    · rw [hMinus_eq_neg_integral_sin, neg_eq_zero] at h
      exact absurd h (integral_sin_at_pm_ne_zero Real.pi_ne_zero Complex.sin_pi hs)
    · rintro (rfl | ⟨k, _, _, rfl⟩)
      · rcases hs with h1 | h2
        · exact absurd h1.symm hpi
        · exact absurd h2.symm (neg_ne_zero.mpr hpi)
      · rcases hs with h1 | h2
        · have := odd_int_mul_pi_eq (k := k) (m := 1) (by push_cast at h1 ⊢; linear_combination h1)
          omega
        · have := odd_int_mul_pi_eq (k := k) (m := -1) (by push_cast at h2 ⊢; linear_combination h2)
          omega
  · push Not at hs
    rcases hs with ⟨hs1, hs2⟩
    rw [hMinus_eq_of_ne hs1 hs2, div_eq_zero_iff]
    have hden : (Real.pi : ℂ) ^ 2 - s ^ 2 ≠ 0 := by
      rw [show (Real.pi : ℂ) ^ 2 - s ^ 2 = ((Real.pi : ℂ) - s) * (Real.pi + s) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hs1))
        (fun h ↦ hs2 (eq_neg_of_add_eq_zero_right h))
    have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    rw [or_iff_left hden, mul_assoc, mul_eq_zero, or_iff_right h2i, mul_eq_zero,
      Complex.cos_eq_zero_iff]
    constructor
    · rintro (rfl | ⟨k, hk⟩)
      · exact Or.inl rfl
      · right
        have hs_eq : s = ((2 * k + 1 : ℤ) : ℂ) * Real.pi := by
          push_cast; linear_combination 2 * hk
        refine ⟨k, ?_, ?_, hs_eq⟩
        · rintro rfl; exact hs1 (by simpa using hs_eq)
        · rintro rfl; exact hs2 (by simpa using hs_eq)
    · rintro (rfl | ⟨k, _, _, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨k, by push_cast; ring⟩

/-- Exact zeros of `k^+`: `{(2k + 1)π | k ∈ ℤ} \ {±3π}`. -/
theorem kPlus_eq_zero_iff (y : ℂ) :
    kPlus y = 0 ↔ ∃ k : ℤ, k ≠ 1 ∧ k ≠ -2 ∧ y = ((2 * k + 1 : ℤ) : ℂ) * Real.pi := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h3pi : (3 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  by_cases hy : y = 3 * Real.pi ∨ y = -(3 * Real.pi)
  · have hy' : y = ((3 * Real.pi : ℝ) : ℂ) ∨ y = -((3 * Real.pi : ℝ) : ℂ) := by simpa using hy
    refine ⟨fun h ↦ ?_, ?_⟩
    · rw [kPlus_eq_neg_integral_cos,
        integral_cos_at_pm h3pi sin_three_pi hy'] at h
      norm_num at h
    · rintro ⟨k, hk1, hk2, rfl⟩
      rcases hy with h1 | h2
      · have := odd_int_mul_pi_eq (k := k) (m := 3) (by push_cast at h1 ⊢; linear_combination h1)
        omega
      · have := odd_int_mul_pi_eq (k := k) (m := -3) (by push_cast at h2 ⊢; linear_combination h2)
        omega
  · push Not at hy
    rcases hy with ⟨hy1, hy2⟩
    rw [kPlus_eq_of_ne hy1 hy2, div_eq_zero_iff]
    have hden : 9 * (Real.pi : ℂ) ^ 2 - y ^ 2 ≠ 0 := by
      rw [show 9 * (Real.pi : ℂ) ^ 2 - y ^ 2 = (3 * (Real.pi : ℂ) - y) * (3 * Real.pi + y) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hy1))
        (fun h ↦ hy2 (eq_neg_of_add_eq_zero_right h))
    rw [or_iff_left hden, mul_eq_zero, or_iff_right (mul_ne_zero (by norm_num) hpi),
      Complex.cos_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      have hy_eq : y = ((2 * k + 1 : ℤ) : ℂ) * Real.pi := by
        push_cast; linear_combination 2 * hk
      refine ⟨k, ?_, ?_, hy_eq⟩
      · rintro rfl; exact hy1 (by rw [hy_eq]; push_cast; ring)
      · rintro rfl; exact hy2 (by rw [hy_eq]; push_cast; ring)
    · rintro ⟨k, _, _, rfl⟩
      exact ⟨k, by push_cast; ring⟩

/-- Exact zeros of `k^-`: `{0} ∪ {(2k + 1)π | k ∈ ℤ} \ {±3π}`. -/
theorem kMinus_eq_zero_iff (y : ℂ) :
    kMinus y = 0 ↔ y = 0 ∨ ∃ k : ℤ, k ≠ 1 ∧ k ≠ -2 ∧ y = ((2 * k + 1 : ℤ) : ℂ) * Real.pi := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h3pi : (3 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  by_cases hy : y = 3 * Real.pi ∨ y = -(3 * Real.pi)
  · have hy' : y = ((3 * Real.pi : ℝ) : ℂ) ∨ y = -((3 * Real.pi : ℝ) : ℂ) := by simpa using hy
    refine ⟨fun h ↦ ?_, ?_⟩
    · rw [kMinus_eq_integral_sin] at h
      exact absurd h (integral_sin_at_pm_ne_zero h3pi sin_three_pi hy')
    · rintro (rfl | ⟨k, _, _, rfl⟩)
      · rcases hy with h1 | h2
        · exact absurd h1.symm (mul_ne_zero (by norm_num) hpi)
        · exact absurd h2.symm (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hpi))
      · rcases hy with h1 | h2
        · have := odd_int_mul_pi_eq (k := k) (m := 3) (by push_cast at h1 ⊢; linear_combination h1)
          omega
        · have := odd_int_mul_pi_eq (k := k) (m := -3) (by push_cast at h2 ⊢; linear_combination h2)
          omega
  · push Not at hy
    rcases hy with ⟨hy1, hy2⟩
    rw [kMinus_eq_of_ne hy1 hy2, div_eq_zero_iff]
    have hden : y ^ 2 - 9 * (Real.pi : ℂ) ^ 2 ≠ 0 := by
      rw [show y ^ 2 - 9 * (Real.pi : ℂ) ^ 2 = -(3 * (Real.pi : ℂ) - y) * (3 * Real.pi + y) by ring]
      exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hy1)))
        (fun h ↦ hy2 (eq_neg_of_add_eq_zero_right h))
    have hn2i : (-2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    rw [or_iff_left hden, mul_assoc, mul_eq_zero, or_iff_right hn2i, mul_eq_zero,
      Complex.cos_eq_zero_iff]
    constructor
    · rintro (rfl | ⟨k, hk⟩)
      · exact Or.inl rfl
      · right
        have hy_eq : y = ((2 * k + 1 : ℤ) : ℂ) * Real.pi := by
          push_cast; linear_combination 2 * hk
        refine ⟨k, ?_, ?_, hy_eq⟩
        · rintro rfl; exact hy1 (by rw [hy_eq]; push_cast; ring)
        · rintro rfl; exact hy2 (by rw [hy_eq]; push_cast; ring)
    · rintro (rfl | ⟨k, _, _, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨k, by push_cast; ring⟩

end Papers.arxiv_2511_23257.AppendixA
end
