module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Bobrovnikov, Madison Jones,
   Shriya Prasanna, Josiah Smith, Alexei Rybkin, Efim Pelinovsky, "Reconstruction of the
   non-linear wave at a buoy from shoreline data and applications to the tsunami inverse problem
   for piece-wise sloping bathymetry", arXiv:2510.14177, https://arxiv.org/abs/2510.14177.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14177.CarrierGreenspan
public import Papers.arxiv_2510_14177.FourierBesselShoreline
import Papers.arxiv_2510_14177.HodographSystem
import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


/-!
# Forward Hodograph Wave IBVP Classical Solution Verification

This module establishes joint $C^2$ two-variable regularity of $(\varphi, \psi)$ and completes
the classical solution verification for the forward Carrier–Greenspan hodograph wave
initial-boundary value problem on $(0, \sigma_L) \times \mathbb{R}$ for
`arXiv:2510.14177v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_14177.contDiffOn_hodographPhi_two`,
  `Papers.arxiv_2510_14177.contDiffOn_hodographPsi_two`: joint $C^2$ two-variable regularity of
  the forward hodograph series $(\varphi, \psi)$ on $(0, \sigma_L) \times \mathbb{R}$.
* `Papers.arxiv_2510_14177.solvesHodographWaveEqOn_hodographPsi`,
  `Papers.arxiv_2510_14177.hasDerivAt_hodographPsi_snd_zero`,
  `Papers.arxiv_2510_14177.deriv_hodographPsi_snd_zero`,
  `Papers.arxiv_2510_14177.hodographPsi_solves_forward_IBVP`: complete $C^2$ classical solution
  verification for the forward hodograph wave IBVP.

## Source correspondence

* `arXiv:2510.14177v2`, Section 2 (`\label{linearsys}`, `main.tex:195-267`).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real ContDiff

namespace Papers.arxiv_2510_14177


/-! ### 1. Two-Variable $C^2$ Series Regularity & Modal $C^4$ Bounds -/

private lemma contDiff_tsum_prod {A B : ℕ → ℝ → ℝ} {α₀ α₁ α₂ β₀ β₁ β₂ : ℕ → ℝ}
    (hA : ∀ k, ContDiff ℝ 2 (A k)) (hB : ∀ k, ContDiff ℝ 2 (B k))
    (hA0 : ∀ k x, |A k x| ≤ α₀ k) (hA1 : ∀ k x, |deriv (A k) x| ≤ α₁ k)
    (hA2 : ∀ k x, |iteratedDeriv 2 (A k) x| ≤ α₂ k)
    (hB0 : ∀ k y, |B k y| ≤ β₀ k) (hB1 : ∀ k y, |deriv (B k) y| ≤ β₁ k)
    (hB2 : ∀ k y, |iteratedDeriv 2 (B k) y| ≤ β₂ k)
    (h00 : Summable fun k ↦ α₀ k * β₀ k)
    (h10 : Summable fun k ↦ α₁ k * β₀ k) (h01 : Summable fun k ↦ α₀ k * β₁ k)
    (h20 : Summable fun k ↦ α₂ k * β₀ k) (h11 : Summable fun k ↦ α₁ k * β₁ k)
    (h02 : Summable fun k ↦ α₀ k * β₂ k) :
    ContDiff ℝ 2 fun p : ℝ × ℝ ↦ ∑' k : ℕ, A k p.1 * B k p.2 := by
  let v : ℕ → ℕ → ℝ := fun m k ↦
    match m with
    | 0 => α₀ k * β₀ k
    | 1 => α₁ k * β₀ k + α₀ k * β₁ k
    | _ => α₂ k * β₀ k + 2 * (α₁ k * β₁ k) + α₀ k * β₂ k
  refine contDiff_tsum (v := v)
    (fun k ↦ ((hA k).comp contDiff_fst).mul ((hB k).comp contDiff_snd))
    (fun m hm ↦ ?_) (fun m k p hm ↦ ?_)
  · have hm2 : m ≤ 2 := by exact_mod_cast hm
    interval_cases m
    · exact h00
    · exact h10.add h01
    · exact (h20.add (h11.mul_left 2)).add h02
  · have hm2 : m ≤ 2 := by exact_mod_cast hm
    have hα₀ : ∀ k, 0 ≤ α₀ k := fun k ↦ (abs_nonneg _).trans (hA0 k 0)
    have hα₁ : ∀ k, 0 ≤ α₁ k := fun k ↦ (abs_nonneg _).trans (hA1 k 0)
    have hα₂ : ∀ k, 0 ≤ α₂ k := fun k ↦ (abs_nonneg _).trans (hA2 k 0)
    have hβ₀ : ∀ k, 0 ≤ β₀ k := fun k ↦ (abs_nonneg _).trans (hB0 k 0)
    have hβ₁ : ∀ k, 0 ≤ β₁ k := fun k ↦ (abs_nonneg _).trans (hB1 k 0)
    have hβ₂ : ∀ k, 0 ≤ β₂ k := fun k ↦ (abs_nonneg _).trans (hB2 k 0)
    let f : ℝ × ℝ → ℝ := fun q ↦ A k q.1 * B k q.2
    let df : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun q ↦
      (deriv (A k) q.1 * B k q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (A k q.1 * deriv (B k) q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hdf : ∀ q : ℝ × ℝ, HasFDerivAt f (df q) q := fun q ↦ by
      have ha : HasFDerivAt (fun r : ℝ × ℝ ↦ A k r.1)
          (deriv (A k) q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
        (((ContDiff.differentiable (hA k) (by norm_num)) q.1).hasDerivAt.hasFDerivAt.comp q
          hasFDerivAt_fst).congr_fderiv
          (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp [smul_eq_mul, mul_comm])
      have hb : HasFDerivAt (fun r : ℝ × ℝ ↦ B k r.2)
          (deriv (B k) q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
        (((ContDiff.differentiable (hB k) (by norm_num)) q.2).hasDerivAt.hasFDerivAt.comp q
          hasFDerivAt_snd).congr_fderiv
          (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp [smul_eq_mul, mul_comm])
      refine (ha.mul hb).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
      simp [df]; ring
    interval_cases m
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hA0 k p.1) (hB0 k p.2) (abs_nonneg _) (hα₀ k)
    · rw [norm_iteratedFDeriv_one, (hdf p).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _
        (add_nonneg (mul_nonneg (hα₁ k) (hβ₀ k)) (mul_nonneg (hα₀ k) (hβ₁ k))) fun w ↦ ?_
      have hw1 : |w.1| ≤ ‖w‖ := by simp [Prod.norm_def]
      have hw2 : |w.2| ≤ ‖w‖ := by simp [Prod.norm_def]
      simp only [df, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Real.norm_eq_abs]
      calc |deriv (A k) p.1 * B k p.2 * w.1 + A k p.1 * deriv (B k) p.2 * w.2|
          ≤ |deriv (A k) p.1 * B k p.2 * w.1| + |A k p.1 * deriv (B k) p.2 * w.2| := abs_add_le _ _
        _ = |deriv (A k) p.1| * |B k p.2| * |w.1| + |A k p.1| * |deriv (B k) p.2| * |w.2| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul]
        _ ≤ (α₁ k * β₀ k) * ‖w‖ + (α₀ k * β₁ k) * ‖w‖ :=
            add_le_add
              (mul_le_mul (mul_le_mul (hA1 k p.1) (hB0 k p.2) (abs_nonneg _) (hα₁ k))
                hw1 (abs_nonneg _) (mul_nonneg (hα₁ k) (hβ₀ k)))
              (mul_le_mul (mul_le_mul (hA0 k p.1) (hB1 k p.2) (abs_nonneg _) (hα₀ k))
                hw2 (abs_nonneg _) (mul_nonneg (hα₀ k) (hβ₁ k)))
        _ = (α₁ k * β₀ k + α₀ k * β₁ k) * ‖w‖ := by ring
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      have hf_eq : fderiv ℝ f = df := funext fun q ↦ (hdf q).fderiv
      rw [hf_eq]
      have hd_a1 : HasFDerivAt (fun q : ℝ × ℝ ↦ deriv (A k) q.1)
          (iteratedDeriv 2 (A k) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        have hdiff : DifferentiableAt ℝ (deriv (A k)) p.1 := by
          simpa [iteratedDeriv_one] using
            ContDiff.differentiable_iteratedDeriv 1 (hA k) (by norm_num) p.1
        have h2 : deriv (deriv (A k)) p.1 = iteratedDeriv 2 (A k) p.1 := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        refine (hdiff.hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
        simp [h2, smul_eq_mul, mul_comm]
      have hd_b1 : HasFDerivAt (fun q : ℝ × ℝ ↦ deriv (B k) q.2)
          (iteratedDeriv 2 (B k) p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        have hdiff : DifferentiableAt ℝ (deriv (B k)) p.2 := by
          simpa [iteratedDeriv_one] using
            ContDiff.differentiable_iteratedDeriv 1 (hB k) (by norm_num) p.2
        have h2 : deriv (deriv (B k)) p.2 = iteratedDeriv 2 (B k) p.2 := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        refine (hdiff.hasDerivAt.hasFDerivAt.comp p hasFDerivAt_snd).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
        simp [h2, smul_eq_mul, mul_comm]
      have hd_a0 : HasFDerivAt (fun q : ℝ × ℝ ↦ A k q.1)
          (deriv (A k) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        (((ContDiff.differentiable (hA k) (by norm_num)) p.1).hasDerivAt.hasFDerivAt.comp p
          hasFDerivAt_fst).congr_fderiv
          (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp [smul_eq_mul, mul_comm])
      have hd_b0 : HasFDerivAt (fun q : ℝ × ℝ ↦ B k q.2)
          (deriv (B k) p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        (((ContDiff.differentiable (hB k) (by norm_num)) p.2).hasDerivAt.hasFDerivAt.comp p
          hasFDerivAt_snd).congr_fderiv
          (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp [smul_eq_mul, mul_comm])
      have hd2f : HasFDerivAt df _ p :=
        (HasFDerivAt.smul_const (hd_a1.mul hd_b0) (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
          (HasFDerivAt.smul_const (hd_a0.mul hd_b1) (ContinuousLinearMap.snd ℝ ℝ ℝ))
      rw [hd2f.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by
        exact add_nonneg (add_nonneg (mul_nonneg (hα₂ k) (hβ₀ k))
          (mul_nonneg zero_le_two (mul_nonneg (hα₁ k) (hβ₁ k))))
          (mul_nonneg (hα₀ k) (hβ₂ k))) fun u ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by
        exact mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (hα₂ k) (hβ₀ k))
          (mul_nonneg zero_le_two (mul_nonneg (hα₁ k) (hβ₁ k))))
          (mul_nonneg (hα₀ k) (hβ₂ k))) (norm_nonneg u)) fun w ↦ ?_
      have hu1 : |u.1| ≤ ‖u‖ := by simp [Prod.norm_def]
      have hu2 : |u.2| ≤ ‖u‖ := by simp [Prod.norm_def]
      have hw1 : |w.1| ≤ ‖w‖ := by simp [Prod.norm_def]
      have hw2 : |w.2| ≤ ‖w‖ := by simp [Prod.norm_def]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, Real.norm_eq_abs]
      have hexp :
          (deriv (A k) p.1 * (deriv (B k) p.2 * u.2) +
              B k p.2 * (iteratedDeriv 2 (A k) p.1 * u.1)) * w.1 +
            (A k p.1 * (iteratedDeriv 2 (B k) p.2 * u.2) +
              deriv (B k) p.2 * (deriv (A k) p.1 * u.1)) * w.2 =
          (iteratedDeriv 2 (A k) p.1 * B k p.2) * (u.1 * w.1) +
            (deriv (A k) p.1 * deriv (B k) p.2) * (u.2 * w.1 + u.1 * w.2) +
            (A k p.1 * iteratedDeriv 2 (B k) p.2) * (u.2 * w.2) := by ring
      rw [hexp]
      have hterm1 : |(iteratedDeriv 2 (A k) p.1 * B k p.2) * (u.1 * w.1)| ≤
          (α₂ k * β₀ k) * ‖u‖ * ‖w‖ := by
        rw [abs_mul, abs_mul, abs_mul]
        calc |iteratedDeriv 2 (A k) p.1| * |B k p.2| * (|u.1| * |w.1|)
            ≤ (α₂ k * β₀ k) * (‖u‖ * ‖w‖) :=
              mul_le_mul (mul_le_mul (hA2 k p.1) (hB0 k p.2) (abs_nonneg _) (hα₂ k))
                (mul_le_mul hu1 hw1 (abs_nonneg _) (norm_nonneg _))
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (hα₂ k) (hβ₀ k))
          _ = (α₂ k * β₀ k) * ‖u‖ * ‖w‖ := by ring
      have hterm2 : |(deriv (A k) p.1 * deriv (B k) p.2) * (u.2 * w.1 + u.1 * w.2)| ≤
          2 * (α₁ k * β₁ k) * ‖u‖ * ‖w‖ := by
        rw [abs_mul, abs_mul]
        have huw : |u.2 * w.1 + u.1 * w.2| ≤ 2 * (‖u‖ * ‖w‖) := by
          calc |u.2 * w.1 + u.1 * w.2|
              ≤ |u.2 * w.1| + |u.1 * w.2| := abs_add_le _ _
            _ = |u.2| * |w.1| + |u.1| * |w.2| := by rw [abs_mul, abs_mul]
            _ ≤ ‖u‖ * ‖w‖ + ‖u‖ * ‖w‖ := add_le_add
                (mul_le_mul hu2 hw1 (abs_nonneg _) (norm_nonneg _))
                (mul_le_mul hu1 hw2 (abs_nonneg _) (norm_nonneg _))
            _ = 2 * (‖u‖ * ‖w‖) := by ring
        calc |deriv (A k) p.1| * |deriv (B k) p.2| * |u.2 * w.1 + u.1 * w.2|
            ≤ (α₁ k * β₁ k) * (2 * (‖u‖ * ‖w‖)) :=
              mul_le_mul (mul_le_mul (hA1 k p.1) (hB1 k p.2) (abs_nonneg _) (hα₁ k))
                huw (abs_nonneg _) (mul_nonneg (hα₁ k) (hβ₁ k))
          _ = 2 * (α₁ k * β₁ k) * ‖u‖ * ‖w‖ := by ring
      have hterm3 : |(A k p.1 * iteratedDeriv 2 (B k) p.2) * (u.2 * w.2)| ≤
          (α₀ k * β₂ k) * ‖u‖ * ‖w‖ := by
        rw [abs_mul, abs_mul, abs_mul]
        calc |A k p.1| * |iteratedDeriv 2 (B k) p.2| * (|u.2| * |w.2|)
            ≤ (α₀ k * β₂ k) * (‖u‖ * ‖w‖) :=
              mul_le_mul (mul_le_mul (hA0 k p.1) (hB2 k p.2) (abs_nonneg _) (hα₀ k))
                (mul_le_mul hu2 hw2 (abs_nonneg _) (norm_nonneg _))
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (hα₀ k) (hβ₂ k))
          _ = (α₀ k * β₂ k) * ‖u‖ * ‖w‖ := by ring
      calc |(iteratedDeriv 2 (A k) p.1 * B k p.2) * (u.1 * w.1) +
              (deriv (A k) p.1 * deriv (B k) p.2) * (u.2 * w.1 + u.1 * w.2) +
              (A k p.1 * iteratedDeriv 2 (B k) p.2) * (u.2 * w.2)|
          ≤ |(iteratedDeriv 2 (A k) p.1 * B k p.2) * (u.1 * w.1) +
              (deriv (A k) p.1 * deriv (B k) p.2) * (u.2 * w.1 + u.1 * w.2)| +
              |(A k p.1 * iteratedDeriv 2 (B k) p.2) * (u.2 * w.2)| := abs_add_le _ _
        _ ≤ |(iteratedDeriv 2 (A k) p.1 * B k p.2) * (u.1 * w.1)| +
              |(deriv (A k) p.1 * deriv (B k) p.2) * (u.2 * w.1 + u.1 * w.2)| +
              |(A k p.1 * iteratedDeriv 2 (B k) p.2) * (u.2 * w.2)| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (α₂ k * β₀ k) * ‖u‖ * ‖w‖ + 2 * (α₁ k * β₁ k) * ‖u‖ * ‖w‖ +
              (α₀ k * β₂ k) * ‖u‖ * ‖w‖ :=
            add_le_add (add_le_add hterm1 hterm2) hterm3
        _ = (α₂ k * β₀ k + 2 * (α₁ k * β₁ k) + α₀ k * β₂ k) * ‖u‖ * ‖w‖ := by ring

private def smoothChart1D (a b x : ℝ) : ℝ :=
  (a + b) / 2 + ((b - a) / 2) * (x / Real.sqrt (1 + x ^ 2))

private lemma smoothChart1D_props {a b : ℝ} (hab : a < b) :
    ContDiff ℝ ∞ (smoothChart1D a b) ∧
      smoothChart1D a b 0 = (a + b) / 2 ∧
      HasDerivAt (smoothChart1D a b) ((b - a) / 2) 0 ∧
      (∀ x : ℝ, smoothChart1D a b x ∈ Ioo a b) ∧
      (∀ x : ℝ, |deriv (smoothChart1D a b) x| ≤ (b - a) / 2) ∧
      (∀ x : ℝ, |iteratedDeriv 2 (smoothChart1D a b) x| ≤ 3 * ((b - a) / 2)) := by
  let w : ℝ → ℝ := fun x ↦ Real.sqrt (1 + x ^ 2)
  have hw_ge : ∀ x : ℝ, 1 ≤ w x := fun x ↦ Real.one_le_sqrt.mpr (by linarith [sq_nonneg x])
  have hw_pos : ∀ x : ℝ, 0 < w x := fun x ↦ zero_lt_one.trans_le (hw_ge x)
  have hw_sq : ∀ x : ℝ, (w x) ^ 2 = 1 + x ^ 2 := fun x ↦ Real.sq_sqrt (by linarith [sq_nonneg x])
  have hw_c : ContDiff ℝ ∞ w := contDiff_iff_contDiffAt.mpr fun x ↦
    (Real.contDiffAt_sqrt (by positivity : 1 + x ^ 2 ≠ 0)).comp x
      ((contDiff_const.add (contDiff_id.pow 2)).contDiffAt)
  have hw_d : ∀ x : ℝ, HasDerivAt w (x / w x) x := fun x ↦ by
    refine (((hasDerivAt_pow 2 x).const_add 1).sqrt (by positivity)).congr_deriv ?_
    dsimp only [w]; field_simp [(hw_pos x).ne']; ring
  let s : ℝ → ℝ := fun x ↦ x / w x
  have hs_c : ContDiff ℝ ∞ s := ContDiff.div contDiff_id hw_c (fun x ↦ (hw_pos x).ne')
  have hs_d : ∀ x : ℝ, HasDerivAt s (((1 + x ^ 2) * w x)⁻¹) x := fun x ↦ by
    refine ((hasDerivAt_id' x).div (hw_d x) (hw_pos x).ne').congr_deriv ?_
    have hsq := hw_sq x; field_simp [(hw_pos x).ne']; nlinarith
  have hs_d2 : ∀ x : ℝ, HasDerivAt (deriv s) (-3 * x * ((1 + x ^ 2) ^ 2 * w x)⁻¹) x := fun x ↦ by
    rw [funext fun y ↦ (hs_d y).deriv]
    let u : ℝ → ℝ := fun y ↦ (1 + y ^ 2) * w y
    have hu_d : HasDerivAt u (3 * x * w x) x := by
      have hd1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).const_add 1
      refine (hd1.mul (hw_d x)).congr_deriv ?_
      have hsq := hw_sq x; field_simp [(hw_pos x).ne']; rw [hsq]; ring
    refine (hu_d.inv (by positivity)).congr_deriv ?_
    dsimp only [u]; field_simp [(hw_pos x).ne']
  refine ⟨contDiff_const.add (contDiff_const.mul hs_c), by simp [smoothChart1D], ?_, ?_, ?_, ?_⟩
  · have hd0 : HasDerivAt (smoothChart1D a b) ((b - a) / 2 * ((1 + 0 ^ 2) * w 0)⁻¹) 0 :=
      ((hs_d 0).const_mul ((b - a) / 2)).const_add ((a + b) / 2)
    simpa [w] using hd0
  · intro x
    have hlt : |x| < w x := lt_of_pow_lt_pow_left₀ 2 (hw_pos x).le (by rw [sq_abs, hw_sq]; linarith)
    have hs_lt : |s x| < 1 := by
      dsimp only [s]; rw [abs_div, abs_of_pos (hw_pos x), div_lt_one (hw_pos x)]; exact hlt
    rw [abs_lt] at hs_lt
    dsimp only [smoothChart1D]
    change (a + b) / 2 + ((b - a) / 2) * s x ∈ Ioo a b
    constructor <;> nlinarith [hs_lt.1, hs_lt.2]
  · intro x
    have hd : deriv (smoothChart1D a b) x = ((b - a) / 2) * (((1 + x ^ 2) * w x)⁻¹) := by
      change deriv (fun y ↦ (a + b) / 2 + ((b - a) / 2) * s y) x = _
      exact (((hs_d x).const_mul ((b - a) / 2)).const_add ((a + b) / 2)).deriv
    rw [hd, abs_mul, abs_of_pos (by linarith), abs_of_pos (by positivity)]
    have hinv1 : ((1 + x ^ 2) * w x)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x, hw_ge x])
    nlinarith [sub_pos.mpr hab]
  · intro x
    have hd1 : deriv (smoothChart1D a b) = fun y ↦ ((b - a) / 2) * deriv s y := by
      ext y
      change deriv (fun z ↦ (a + b) / 2 + ((b - a) / 2) * s z) y = _
      rw [(((hs_d y).const_mul ((b - a) / 2)).const_add ((a + b) / 2)).deriv, (hs_d y).deriv]
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1,
      (((hs_d2 x).const_mul ((b - a) / 2)).deriv), abs_mul, abs_of_pos (by linarith),
      abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by positivity : 0 < ((1 + x ^ 2) ^ 2 * w x)⁻¹)]
    have hge : |x| ≤ (1 + x ^ 2) ^ 2 * w x := by
      have hx1 : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x]
      have hsq1 : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 2 := by nlinarith [sq_nonneg x]
      nlinarith [hw_ge x]
    have hprod_le : |x| * ((1 + x ^ 2) ^ 2 * w x)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hge
    nlinarith [sub_pos.mpr hab]

private lemma abs_iteratedDeriv_two_comp_le {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) (hg : ContDiff ℝ ∞ g) (hmem : ∀ x : ℝ,
      g x ∈ Ioo a b) (x : ℝ) :
    |iteratedDeriv 2 (f ∘ g) x| ≤
      |iteratedDeriv 2 f (g x)| * |deriv g x| ^ 2 + |deriv f (g x)| * |iteratedDeriv 2 g x| := by
  have hd2 : DifferentiableAt ℝ (deriv f) (g x) :=
    ((ContDiffOn.deriv_of_isOpen hf isOpen_Ioo (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds (hmem x))
  have hd_eq : deriv (f ∘ g) = fun z ↦ deriv f (g z) * deriv g z := by
    ext z
    have hdz : DifferentiableAt ℝ f (g z) :=
      (ContDiffOn.differentiableOn hf two_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds (hmem z))
    exact deriv_comp z hdz ((ContDiff.differentiable hg (by norm_num)) z)
  have hd_g2 : HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
    have hdiff : DifferentiableAt ℝ (deriv g) x := by
      simpa [iteratedDeriv_one] using
        ContDiff.differentiable_iteratedDeriv 1
          (ContDiff.of_le hg (by norm_num : (2 : ℕ∞) ≤ ∞)) (by norm_num) x
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hdiff.hasDerivAt
  have hd_f2 : HasDerivAt (fun z ↦ deriv f (g z)) (iteratedDeriv 2 f (g x) * deriv g x) x := by
    have h2 : deriv (deriv f) (g x) = iteratedDeriv 2 f (g x) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa [Function.comp_def, h2] using
      hd2.hasDerivAt.comp x ((ContDiff.differentiable hg (by norm_num)) x).hasDerivAt
  have hd_prod : HasDerivAt (fun z ↦ deriv f (g z) * deriv g z)
      (iteratedDeriv 2 f (g x) * deriv g x * deriv g x +
        deriv f (g x) * iteratedDeriv 2 g x) x :=
    hd_f2.mul hd_g2
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd_eq, hd_prod.deriv]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, mul_assoc, ← sq]
  · rw [abs_mul]

private lemma contDiffAt_tsum_prod_on_rect {A B : ℕ → ℝ → ℝ} {α₀ α₁ α₂ β₀ β₁ β₂ : ℕ → ℝ}
    {σ₀ τ₀ a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂)
    (hmid₁ : (a₁ + b₁) / 2 = σ₀) (hmid₂ : (a₂ + b₂) / 2 = τ₀)
    (hA : ∀ k, ContDiffOn ℝ 2 (A k) (Ioo a₁ b₁))
    (hB : ∀ k, ContDiffOn ℝ 2 (B k) (Ioo a₂ b₂))
    (hA0 : ∀ k, ∀ σ ∈ Ioo a₁ b₁, |A k σ| ≤ α₀ k)
    (hA1 : ∀ k, ∀ σ ∈ Ioo a₁ b₁, |deriv (A k) σ| ≤ α₁ k)
    (hA2 : ∀ k, ∀ σ ∈ Ioo a₁ b₁, |iteratedDeriv 2 (A k) σ| ≤ α₂ k)
    (hB0 : ∀ k, ∀ τ ∈ Ioo a₂ b₂, |B k τ| ≤ β₀ k)
    (hB1 : ∀ k, ∀ τ ∈ Ioo a₂ b₂, |deriv (B k) τ| ≤ β₁ k)
    (hB2 : ∀ k, ∀ τ ∈ Ioo a₂ b₂, |iteratedDeriv 2 (B k) τ| ≤ β₂ k)
    (h00 : Summable fun k ↦ α₀ k * β₀ k)
    (h10 : Summable fun k ↦ α₁ k * β₀ k) (h01 : Summable fun k ↦ α₀ k * β₁ k)
    (h20 : Summable fun k ↦ α₂ k * β₀ k) (h11 : Summable fun k ↦ α₁ k * β₁ k)
    (h02 : Summable fun k ↦ α₀ k * β₂ k) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ ∑' k : ℕ, A k p.1 * B k p.2) (σ₀, τ₀) := by
  obtain ⟨hc1, h0_1, hd1, hmem1, hb1_1, hb2_1⟩ := smoothChart1D_props ha₁
  obtain ⟨hc2, h0_2, hd2, hmem2, hb1_2, hb2_2⟩ := smoothChart1D_props ha₂
  let χ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (smoothChart1D a₁ b₁ p.1, smoothChart1D a₂ b₂ p.2)
  have hχ_c : ContDiff ℝ ∞ χ := (hc1.comp contDiff_fst).prodMk (hc2.comp contDiff_snd)
  have hχ_c2 : ContDiff ℝ 2 χ := ContDiff.of_le hχ_c (by norm_num : (2 : ℕ∞) ≤ ∞)
  have hχ0 : χ (0, 0) = (σ₀, τ₀) := Prod.ext (h0_1.trans hmid₁) (h0_2.trans hmid₂)
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun v ↦ (((b₁ - a₁) / 2) * v.1, ((b₂ - a₂) / 2) * v.2)
      invFun := fun v ↦ (v.1 / ((b₁ - a₁) / 2), v.2 / ((b₂ - a₂) / 2))
      left_inv := fun ⟨v₁, v₂⟩ ↦ by ext <;> field_simp [(sub_pos.mpr ha₁).ne',
        (sub_pos.mpr ha₂).ne']
      right_inv := fun ⟨v₁, v₂⟩ ↦ by ext <;> field_simp [(sub_pos.mpr ha₁).ne',
        (sub_pos.mpr ha₂).ne']
      map_add' := fun x y ↦ by ext <;> simp [mul_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ext <;> dsimp <;> ring
      continuous_toFun :=
        (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
      continuous_invFun := (continuous_fst.div_const _).prodMk (continuous_snd.div_const _) }
  have hf : HasFDerivAt χ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ smoothChart1D a₁ b₁ p.1)
        (((b₁ - a₁) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      (hd1.hasFDerivAt.comp (0, 0)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp [smul_eq_mul, mul_comm])
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ smoothChart1D a₂ b₂ p.2)
        (((b₂ - a₂) / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      (hd2.hasFDerivAt.comp (0, 0)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp [smul_eq_mul, mul_comm])
    refine (h1.prodMk h2).congr_fderiv ?_
    ext <;> simp [L]
  have hstrict : HasStrictFDerivAt χ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) :=
    hχ_c2.contDiffAt.hasStrictFDerivAt hf (by norm_num)
  have hinv_c : ContDiffAt ℝ 2 (hχ_c2.contDiffAt.localInverse hf (by norm_num)) (σ₀, τ₀) := by
    rw [← hχ0]; exact hχ_c2.contDiffAt.to_localInverse hf (by norm_num)
  have hinv_eq : ∀ᶠ q in 𝓝 (σ₀, τ₀),
      χ (hχ_c2.contDiffAt.localInverse hf (by norm_num) q) = q := by
    rw [← hχ0]; exact hstrict.eventually_right_inverse
  set D₁ := (b₁ - a₁) / 2
  set E₁ := 3 * D₁
  set D₂ := (b₂ - a₂) / 2
  set E₂ := 3 * D₂
  have hD₁ : 0 ≤ D₁ := by dsimp [D₁]; linarith
  have hE₁ : 0 ≤ E₁ := by dsimp [E₁]; linarith
  have hD₂ : 0 ≤ D₂ := by dsimp [D₂]; linarith
  have hE₂ : 0 ≤ E₂ := by dsimp [E₂]; linarith
  have hcomp_c : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
      ∑' k : ℕ, (A k ∘ smoothChart1D a₁ b₁) p.1 * (B k ∘ smoothChart1D a₂ b₂) p.2) := by
    refine contDiff_tsum_prod
      (α₀ := α₀) (α₁ := fun k ↦ D₁ * α₁ k) (α₂ := fun k ↦ α₂ k * D₁ ^ 2 + α₁ k * E₁)
      (β₀ := β₀) (β₁ := fun k ↦ D₂ * β₁ k) (β₂ := fun k ↦ β₂ k * D₂ ^ 2 + β₁ k * E₂)
      (fun k ↦ contDiffOn_univ.mp
        ((hA k).comp (ContDiff.of_le hc1 (by norm_num)).contDiffOn (fun x _ ↦ hmem1 x)))
      (fun k ↦ contDiffOn_univ.mp
        ((hB k).comp (ContDiff.of_le hc2 (by norm_num)).contDiffOn (fun y _ ↦ hmem2 y)))
      (fun k x ↦ hA0 k _ (hmem1 x))
      (fun k x ↦ by
        have hdA : DifferentiableAt ℝ (A k) (smoothChart1D a₁ b₁ x) :=
          (ContDiffOn.differentiableOn (hA k) two_ne_zero).differentiableAt
            (isOpen_Ioo.mem_nhds (hmem1 x))
        rw [deriv_comp x hdA ((ContDiff.differentiable hc1 (by norm_num)) x),
          abs_mul, mul_comm]
        exact mul_le_mul (hb1_1 x) (hA1 k _ (hmem1 x)) (abs_nonneg _) hD₁)
      (fun k x ↦ (abs_iteratedDeriv_two_comp_le (hA k) hc1 hmem1 x).trans (add_le_add
        (mul_le_mul (hA2 k _ (hmem1 x)) (pow_le_pow_left₀ (abs_nonneg _) (hb1_1 x) 2)
          (sq_nonneg _) ((abs_nonneg _).trans (hA2 k _ (hmem1 x))))
        (mul_le_mul (hA1 k _ (hmem1 x)) (hb2_1 x) (abs_nonneg _)
          ((abs_nonneg _).trans (hA1 k _ (hmem1 x))))))
      (fun k y ↦ hB0 k _ (hmem2 y))
      (fun k y ↦ by
        have hdB : DifferentiableAt ℝ (B k) (smoothChart1D a₂ b₂ y) :=
          (ContDiffOn.differentiableOn (hB k) two_ne_zero).differentiableAt
            (isOpen_Ioo.mem_nhds (hmem2 y))
        rw [deriv_comp y hdB ((ContDiff.differentiable hc2 (by norm_num)) y),
          abs_mul, mul_comm]
        exact mul_le_mul (hb1_2 y) (hB1 k _ (hmem2 y)) (abs_nonneg _) hD₂)
      (fun k y ↦ (abs_iteratedDeriv_two_comp_le (hB k) hc2 hmem2 y).trans (add_le_add
        (mul_le_mul (hB2 k _ (hmem2 y)) (pow_le_pow_left₀ (abs_nonneg _) (hb1_2 y) 2)
          (sq_nonneg _) ((abs_nonneg _).trans (hB2 k _ (hmem2 y))))
        (mul_le_mul (hB1 k _ (hmem2 y)) (hb2_2 y) (abs_nonneg _)
          ((abs_nonneg _).trans (hB1 k _ (hmem2 y))))))
      h00 ((h10.mul_left D₁).congr fun k ↦ by ring) ((h01.mul_left D₂).congr fun k ↦ by ring)
      (((h20.mul_left (D₁ ^ 2)).add (h10.mul_left E₁)).congr fun k ↦ by ring)
      ((h11.mul_left (D₁ * D₂)).congr fun k ↦ by ring)
      (((h02.mul_left (D₂ ^ 2)).add (h01.mul_left E₂)).congr fun k ↦ by ring)
  refine ((hcomp_c.contDiffAt).comp (σ₀, τ₀) hinv_c).congr_of_eventuallyEq ?_
  filter_upwards [hinv_eq] with q hq
  have hq1 : smoothChart1D a₁ b₁ (hχ_c2.contDiffAt.localInverse hf (by norm_num) q).1 = q.1 :=
    congrArg Prod.fst hq
  have hq2 : smoothChart1D a₂ b₂ (hχ_c2.contDiffAt.localInverse hf (by norm_num) q).2 = q.2 :=
    congrArg Prod.snd hq
  simp_rw [Function.comp_apply, hq1, hq2]

private lemma iteratedDeriv_comp_nat_ibvp (j k : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv j (iteratedDeriv k f) = iteratedDeriv (j + k) f := by
  induction j with
  | zero => simp
  | succ j ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

private lemma contDiff_iteratedDeriv_ibvp {m k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((m + k : ℕ) : ℕ∞ω) f) :
    ContDiff ℝ (m : ℕ∞ω) (iteratedDeriv k f) := by
  rw [contDiff_nat_iff_iteratedDeriv] at hf ⊢
  exact ⟨fun j hj ↦ by rw [iteratedDeriv_comp_nat_ibvp]; exact hf.1 (j + k) (by omega),
    fun j hj ↦ by rw [iteratedDeriv_comp_nat_ibvp]; exact hf.2 (j + k) (by omega)⟩

private lemma contDiff_add_two_of_iteratedDeriv_ibvp {n : ℕ} {f : ℝ → ℝ}
    (hc2 : ContDiff ℝ 2 f) (hd2 : ContDiff ℝ (n : ℕ∞ω) (iteratedDeriv 2 f)) :
    ContDiff ℝ ((n + 2 : ℕ) : ℕ∞ω) f := by
  rw [contDiff_nat_iff_iteratedDeriv] at hd2 ⊢
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · by_cases hm2 : m < 2
    · interval_cases m
      · simpa [iteratedDeriv_zero] using ContDiff.continuous hc2
      · simpa [iteratedDeriv_one] using ContDiff.continuous_deriv hc2 (by norm_num)
    · have heq : iteratedDeriv m f = iteratedDeriv (m - 2) (iteratedDeriv 2 f) := by
        rw [iteratedDeriv_comp_nat_ibvp, show m - 2 + 2 = m by omega]
      rw [heq]; exact hd2.1 (m - 2) (by omega)
  · by_cases hm2 : m < 2
    · interval_cases m
      · simpa [iteratedDeriv_zero] using ContDiff.differentiable hc2 (by norm_num)
      · simpa only [iteratedDeriv_one] using
          ContDiff.differentiable_iteratedDeriv 1 hc2 (by norm_num)
    · have heq : iteratedDeriv m f = iteratedDeriv (m - 2) (iteratedDeriv 2 f) := by
        rw [iteratedDeriv_comp_nat_ibvp, show m - 2 + 2 = m by omega]
      rw [heq]; exact hd2.2 (m - 2) (by omega)

private lemma contDiff_modalCoeff_four {σ_L : ℝ} (hσL : 0 < σ_L) {ψ_b : ℝ → ℝ}
    (hψ : ContDiff ℝ 4 ψ_b) (k : ℕ) : ContDiff ℝ 4 (modalCoeff σ_L ψ_b k) := by
  have hc2 : ContDiff ℝ 2 (modalCoeff σ_L ψ_b k) :=
    contDiff_modalCoeff hσL (ContDiff.of_le hψ (by norm_num)) k
  have hode_fn : iteratedDeriv 2 (modalCoeff σ_L ψ_b k) =
      fun t ↦ shorelineWeight k * iteratedDeriv 2 ψ_b t -
        shorelineFreq σ_L k * modalCoeff σ_L ψ_b k t :=
    funext fun t ↦ by
      have h := modalCoeff_solves_ode_shorelineWeight hσL (ContDiff.of_le hψ (by norm_num)) k t
      linarith
  have hψ2_c2 : ContDiff ℝ 2 (iteratedDeriv 2 ψ_b) :=
    contDiff_iteratedDeriv_ibvp (m := 2) (k := 2) hψ
  have hd2_c2 : ContDiff ℝ 2 (iteratedDeriv 2 (modalCoeff σ_L ψ_b k)) := by
    rw [hode_fn]
    exact (contDiff_const.mul hψ2_c2).sub (contDiff_const.mul hc2)
  exact contDiff_add_two_of_iteratedDeriv_ibvp (n := 2) hc2 hd2_c2

private lemma radial_besselJ_rect_bounds {σ_L a b : ℝ} (hσL : 0 < σ_L) (ha : 0 < a) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ k : ℕ,
      ContDiffOn ℝ 2 (fun σ ↦ Real.besselJ 0 (besselRoot k * Real.sqrt (σ / σ_L))) (Ioo a b) ∧
      ContDiffOn ℝ 2 (fun σ ↦ Real.besselJ 1 (besselRoot k * Real.sqrt (σ / σ_L))) (Ioo a b) ∧
      (∀ σ ∈ Ioo a b, |Real.besselJ 0 (besselRoot k * Real.sqrt (σ / σ_L))| ≤ 1) ∧
      (∀ σ ∈ Ioo a b, |Real.besselJ 1 (besselRoot k * Real.sqrt (σ / σ_L))| ≤ 1) ∧
      (∀ σ ∈ Ioo a b,
        |deriv (fun z ↦ Real.besselJ 0 (besselRoot k * Real.sqrt (z / σ_L))) σ| ≤
          C₁ * besselRoot k) ∧
      (∀ σ ∈ Ioo a b,
        |deriv (fun z ↦ Real.besselJ 1 (besselRoot k * Real.sqrt (z / σ_L))) σ| ≤
          C₁ * besselRoot k) ∧
      (∀ σ ∈ Ioo a b,
        |iteratedDeriv 2 (fun z ↦ Real.besselJ 0 (besselRoot k * Real.sqrt (z / σ_L))) σ| ≤
          C₂ * (besselRoot k) ^ 2) ∧
      (∀ σ ∈ Ioo a b,
        |iteratedDeriv 2 (fun z ↦ Real.besselJ 1 (besselRoot k * Real.sqrt (z / σ_L))) σ| ≤
          C₂ * (besselRoot k) ^ 2) := by
  have hcont0 : ContDiff ℝ ∞ (Real.besselJ 0) := by simpa using Real.contDiff_besselJ_int 0
  have hcont1 : ContDiff ℝ ∞ (Real.besselJ 1) := by simpa using Real.contDiff_besselJ_int 1
  have hsqrt_c : ContDiffOn ℝ ∞ (fun σ : ℝ ↦ Real.sqrt (σ / σ_L)) (Ioo a b) := fun σ hσ ↦
    ((Real.contDiffAt_sqrt (div_pos (ha.trans hσ.1) hσL).ne').comp σ
      ((contDiff_id.div_const σ_L).contDiffAt)).contDiffWithinAt
  set r₀ : ℝ := Real.sqrt (a / σ_L)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (div_pos ha hσL)
  set z₀ : ℝ := besselRoot 0 * r₀
  have hz₀_pos : 0 < z₀ := mul_pos (besselRoot_pos 0) hr₀_pos
  set M_j2 : ℝ := 2 + 3 / z₀
  have hM_j2_pos : 0 < M_j2 := by positivity
  set D₁ : ℝ := 1 / (2 * σ_L * r₀)
  set D₂ : ℝ := 1 / (4 * σ_L ^ 2 * r₀ ^ 3)
  have hD₁ : 0 ≤ D₁ := by positivity
  have hD₂ : 0 ≤ D₂ := by positivity
  have hroot_min : ∀ k : ℕ, besselRoot 0 ≤ besselRoot k := fun k ↦
    strictMono_besselRoot.monotone (Nat.zero_le k)
  have hJ1_d1 : ∀ z : ℝ, 0 < z →
      HasDerivAt (Real.besselJ 1) (Real.besselJ 0 z - Real.besselJ 1 z / z) z := fun z hz ↦ by
    have hmul := Real.hasDerivAt_mul_besselJ_one z
    have hdiff1 : DifferentiableAt ℝ (Real.besselJ 1) z :=
      (ContDiff.differentiable hcont1 (by norm_num)) z
    have hrel := ((hasDerivAt_id' z).mul hdiff1.hasDerivAt).unique hmul
    refine hdiff1.hasDerivAt.congr_deriv ?_
    field_simp [hz.ne'] at hrel ⊢; linarith
  have hJ1_b1 : ∀ z : ℝ, 0 < z → |deriv (Real.besselJ 1) z| ≤ 2 := fun z hz ↦ by
    rw [(hJ1_d1 z hz).deriv]
    have h0 : |Real.besselJ 0 z| ≤ 1 := by simpa using Real.abs_besselJ_int_le_one 0 z
    have hb : |Real.besselJ 1 z / z| ≤ 1 := by
      have hle := Real.abs_besselJ_le_div_Gamma (by norm_num : (-1 / 2 : ℝ) < 1) hz
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one, Real.rpow_one] at hle
      rw [abs_div, abs_of_pos hz, div_le_one hz]; linarith
    exact (abs_sub _ _).trans (by linarith)
  have hJ1_b2 : ∀ z : ℝ, z₀ ≤ z → |iteratedDeriv 2 (Real.besselJ 1) z| ≤ M_j2 := fun z hz ↦ by
    have hz_pos : 0 < z := hz₀_pos.trans_le hz
    have hev : deriv (Real.besselJ 1) =ᶠ[𝓝 z] fun t ↦ Real.besselJ 0 t - Real.besselJ 1 t / t := by
      filter_upwards [Ioi_mem_nhds hz_pos] with t ht; exact (hJ1_d1 t ht).deriv
    have hd_q : HasDerivAt (fun t ↦ Real.besselJ 1 t / t)
        ((deriv (Real.besselJ 1) z * z - Real.besselJ 1 z) / z ^ 2) z := by
      show HasDerivAt (fun t ↦ Real.besselJ 1 t / t) _ z
      exact (((ContDiff.differentiable hcont1 (by norm_num)) z).hasDerivAt.div
        (hasDerivAt_id' z) hz_pos.ne').congr_deriv (by ring)
    have hd_diff : HasDerivAt (fun t ↦ Real.besselJ 0 t - Real.besselJ 1 t / t)
        (-Real.besselJ 1 z - (deriv (Real.besselJ 1) z * z - Real.besselJ 1 z) / z ^ 2) z :=
      (Real.hasDerivAt_besselJ_zero z).sub hd_q
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd_diff.deriv]
    have hrew : -Real.besselJ 1 z - (deriv (Real.besselJ 1) z * z - Real.besselJ 1 z) / z ^ 2 =
        -Real.besselJ 1 z - (deriv (Real.besselJ 1) z - Real.besselJ 1 z / z) / z := by
      field_simp [hz_pos.ne']
    rw [hrew]
    have h1 : |-Real.besselJ 1 z| ≤ 1 := by
      simpa [abs_neg] using Real.abs_besselJ_int_le_one 1 z
    have hdiv_z : |Real.besselJ 1 z / z| ≤ 1 := by
      rw [abs_div, abs_of_pos hz_pos, div_le_one hz_pos]
      have hle := Real.abs_besselJ_le_div_Gamma (by norm_num : (-1 / 2 : ℝ) < 1) hz_pos
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one, Real.rpow_one] at hle
      linarith
    have h2_bd : |(deriv (Real.besselJ 1) z - Real.besselJ 1 z / z) / z| ≤ 3 / z₀ := by
      rw [abs_div, abs_of_pos hz_pos]
      calc |deriv (Real.besselJ 1) z - Real.besselJ 1 z / z| / z
          ≤ (2 + 1) / z₀ := div_le_div₀ (by positivity)
            ((abs_sub _ _).trans (add_le_add (hJ1_b1 z hz_pos) hdiv_z)) hz₀_pos hz
        _ = 3 / z₀ := by ring
    calc |-Real.besselJ 1 z - (deriv (Real.besselJ 1) z - Real.besselJ 1 z / z) / z|
        ≤ |-Real.besselJ 1 z| + |(deriv (Real.besselJ 1) z - Real.besselJ 1 z / z) / z| :=
          abs_sub _ _
      _ ≤ 1 + 3 / z₀ := add_le_add h1 h2_bd
      _ ≤ M_j2 := by dsimp [M_j2]; linarith
  have hr0 := besselRoot_pos 0
  refine ⟨2 * D₁, M_j2 * D₁ ^ 2 + 2 * D₂ / besselRoot 0, by positivity, by positivity, fun k ↦ ?_⟩
  have hrk := besselRoot_pos k
  refine ⟨ContDiffOn.of_le ((hcont0.comp (contDiff_const.mul contDiff_id)).comp_contDiffOn hsqrt_c)
      (by norm_num),
    ContDiffOn.of_le ((hcont1.comp (contDiff_const.mul contDiff_id)).comp_contDiffOn hsqrt_c)
      (by norm_num),
    fun σ _ ↦ by simpa using Real.abs_besselJ_int_le_one 0 (besselRoot k * Real.sqrt (σ / σ_L)),
    fun σ _ ↦ by simpa using Real.abs_besselJ_int_le_one 1 (besselRoot k * Real.sqrt (σ / σ_L)),
    fun σ hσ ↦ ?_, fun σ hσ ↦ ?_, fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
  · have hq_pos : 0 < σ / σ_L := div_pos (ha.trans hσ.1) hσL
    have hsq_ne : Real.sqrt (σ / σ_L) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hlo : r₀ ≤ Real.sqrt (σ / σ_L) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hσ.1.le hσL.le)
    have hd : deriv (fun z ↦ Real.besselJ 0 (besselRoot k * Real.sqrt (z / σ_L))) σ =
        -(besselRoot k * Real.besselJ 1 (besselRoot k * Real.sqrt (σ / σ_L))) /
          (2 * σ_L * Real.sqrt (σ / σ_L)) := by
      have harg : HasDerivAt (fun z ↦ besselRoot k * Real.sqrt (z / σ_L))
          (besselRoot k * (1 / (2 * Real.sqrt (σ / σ_L)) * (1 / σ_L))) σ :=
        (((Real.hasDerivAt_sqrt hq_pos.ne').comp σ
          ((hasDerivAt_id' σ).div_const σ_L)).const_mul (besselRoot k)).congr_deriv
          (by simp [one_div])
      refine ((Real.hasDerivAt_besselJ_zero _).comp σ harg).deriv.trans ?_
      field_simp [hσL.ne', hsq_ne]
    have h1 : |Real.besselJ 1 (besselRoot k * Real.sqrt (σ / σ_L))| ≤ 1 := by
      simpa using Real.abs_besselJ_int_le_one 1 (besselRoot k * Real.sqrt (σ / σ_L))
    have hinv : 1 / (2 * σ_L * Real.sqrt (σ / σ_L)) ≤ D₁ :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlo (by positivity))
    rw [hd, abs_div, abs_neg, abs_mul, abs_of_pos hrk,
      abs_of_pos (by positivity : 0 < 2 * σ_L * Real.sqrt (σ / σ_L)), div_eq_mul_inv, ← one_div]
    calc besselRoot k * |Real.besselJ 1 (besselRoot k * Real.sqrt (σ / σ_L))| *
          (1 / (2 * σ_L * Real.sqrt (σ / σ_L)))
        ≤ (besselRoot k * 1) * D₁ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hrk.le) hinv (by positivity) (by positivity)
      _ ≤ 2 * D₁ * besselRoot k := by nlinarith
  · have hq_pos : 0 < σ / σ_L := div_pos (ha.trans hσ.1) hσL
    have hsq_ne : Real.sqrt (σ / σ_L) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hlo : r₀ ≤ Real.sqrt (σ / σ_L) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hσ.1.le hσL.le)
    have hinv : 1 / (2 * σ_L * Real.sqrt (σ / σ_L)) ≤ D₁ :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlo (by positivity))
    have hz_pos : 0 < besselRoot k * Real.sqrt (σ / σ_L) := mul_pos hrk (Real.sqrt_pos.mpr hq_pos)
    have hd : deriv (fun z ↦ Real.besselJ 1 (besselRoot k * Real.sqrt (z / σ_L))) σ =
        deriv (Real.besselJ 1) (besselRoot k * Real.sqrt (σ / σ_L)) *
          (besselRoot k / (2 * σ_L * Real.sqrt (σ / σ_L))) := by
      have harg : HasDerivAt (fun z ↦ besselRoot k * Real.sqrt (z / σ_L))
          (besselRoot k / (2 * σ_L * Real.sqrt (σ / σ_L))) σ :=
        (((Real.hasDerivAt_sqrt hq_pos.ne').comp σ
          ((hasDerivAt_id' σ).div_const σ_L)).const_mul (besselRoot k)).congr_deriv (by
          field_simp [hσL.ne', hsq_ne])
      exact (((ContDiff.differentiable hcont1 (by norm_num)) _).hasDerivAt.comp σ harg).deriv
    rw [hd, abs_mul, abs_div, abs_of_pos hrk,
      abs_of_pos (by positivity : 0 < 2 * σ_L * Real.sqrt (σ / σ_L)),
      show besselRoot k / (2 * σ_L * Real.sqrt (σ / σ_L)) =
        besselRoot k * (1 / (2 * σ_L * Real.sqrt (σ / σ_L))) by ring]
    calc |deriv (Real.besselJ 1) (besselRoot k * Real.sqrt (σ / σ_L))| *
          (besselRoot k * (1 / (2 * σ_L * Real.sqrt (σ / σ_L))))
        ≤ 2 * (besselRoot k * D₁) :=
          mul_le_mul (hJ1_b1 _ hz_pos) (mul_le_mul_of_nonneg_left hinv hrk.le)
            (by positivity) zero_le_two
      _ = 2 * D₁ * besselRoot k := by ring
  · have hσ_pos : 0 < σ := ha.trans hσ.1
    have hq_pos : 0 < σ / σ_L := div_pos hσ_pos hσL
    have hsq_ne : Real.sqrt (σ / σ_L) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hlo : r₀ ≤ Real.sqrt (σ / σ_L) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hσ.1.le hσL.le)
    have hinv1 : 1 / (2 * σ_L * Real.sqrt (σ / σ_L)) ≤ D₁ :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlo (by positivity))
    have hinv3 : 1 / (4 * σ_L ^ 2 * (Real.sqrt (σ / σ_L)) ^ 3) ≤ D₂ :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr₀_pos.le hlo 3) (by positivity))
    have hz_pos : 0 < besselRoot k * Real.sqrt (σ / σ_L) := mul_pos hrk (Real.sqrt_pos.mpr hq_pos)
    have hev_d : deriv (fun z ↦ Real.besselJ 0 (besselRoot k * Real.sqrt (z / σ_L))) =ᶠ[𝓝 σ]
        fun z ↦ -(besselRoot k * Real.besselJ 1 (besselRoot k * Real.sqrt (z / σ_L))) /
          (2 * σ_L * Real.sqrt (z / σ_L)) := by
      filter_upwards [Ioi_mem_nhds hσ_pos] with z hz
      have hqz : 0 < z / σ_L := div_pos hz hσL
      have hsqz : Real.sqrt (z / σ_L) ≠ 0 := (Real.sqrt_pos.mpr hqz).ne'
      have harg : HasDerivAt (fun t ↦ besselRoot k * Real.sqrt (t / σ_L))
          (besselRoot k * (1 / (2 * Real.sqrt (z / σ_L)) * (1 / σ_L))) z :=
        (((Real.hasDerivAt_sqrt hqz.ne').comp z
          ((hasDerivAt_id' z).div_const σ_L)).const_mul (besselRoot k)).congr_deriv
          (by simp [one_div])
      refine ((Real.hasDerivAt_besselJ_zero _).comp z harg).deriv.trans ?_
      field_simp [hσL.ne', hsqz]
    have harg : HasDerivAt (fun t ↦ besselRoot k * Real.sqrt (t / σ_L))
        (besselRoot k / (2 * σ_L * Real.sqrt (σ / σ_L))) σ :=
      (((Real.hasDerivAt_sqrt hq_pos.ne').comp σ
        ((hasDerivAt_id' σ).div_const σ_L)).const_mul (besselRoot k)).congr_deriv (by
        field_simp [hσL.ne', hsq_ne])
    have hden : HasDerivAt (fun t ↦ 2 * σ_L * Real.sqrt (t / σ_L))
        (1 / Real.sqrt (σ / σ_L)) σ :=
      (((Real.hasDerivAt_sqrt hq_pos.ne').comp σ
        ((hasDerivAt_id' σ).div_const σ_L)).const_mul (2 * σ_L)).congr_deriv (by
        field_simp [hσL.ne', hsq_ne])
    have hnum : HasDerivAt
        (fun t ↦ -(besselRoot k * Real.besselJ 1 (besselRoot k * Real.sqrt (t / σ_L))))
        (-(besselRoot k * (deriv (Real.besselJ 1) (besselRoot k * Real.sqrt (σ / σ_L)) *
          (besselRoot k / (2 * σ_L * Real.sqrt (σ / σ_L)))))) σ :=
      ((((ContDiff.differentiable hcont1 (by norm_num)) _).hasDerivAt.comp σ harg).const_mul
        (besselRoot k)).neg
    have hquot := (hnum.div hden (by positivity)).congr_of_eventuallyEq hev_d
    rw [iteratedDeriv_succ, iteratedDeriv_one, hquot.deriv]
    have hrew : (-(besselRoot k * (deriv (Real.besselJ 1) (besselRoot k * Real.sqrt (σ / σ_L)) *
            (besselRoot k / (2 * σ_L * Real.sqrt (σ / σ_L))))) *
          (2 * σ_L * Real.sqrt (σ / σ_L)) -
        -(besselRoot k * Real.besselJ 1 (besselRoot k * Real.sqrt (σ / σ_L))) *
          (1 / Real.sqrt (σ / σ_L))) /
        (2 * σ_L * Real.sqrt (σ / σ_L)) ^ 2 =
        -(besselRoot k) ^ 2 * deriv (Real.besselJ 1) (besselRoot k * Real.sqrt (σ / σ_L)) *
          (1 / (2 * σ_L * Real.sqrt (σ / σ_L))) ^ 2 +
        besselRoot k * Real.besselJ 1 (besselRoot k * Real.sqrt (σ / σ_L)) *
          (1 / (4 * σ_L ^ 2 * (Real.sqrt (σ / σ_L)) ^ 3)) := by
      field_simp [hσL.ne', hsq_ne]; ring
    rw [hrew]
    have h1 : |Real.besselJ 1 (besselRoot k * Real.sqrt (σ / σ_L))| ≤ 1 := by
      simpa using Real.abs_besselJ_int_le_one 1 (besselRoot k * Real.sqrt (σ / σ_L))
    have hdom_k : besselRoot k * D₂ ≤ (D₂ / besselRoot 0) * (besselRoot k) ^ 2 := by
      have hle : 1 ≤ besselRoot k / besselRoot 0 := (one_le_div hr0).mpr (hroot_min k)
      calc besselRoot k * D₂ = (besselRoot k * D₂) * 1 := (mul_one _).symm
        _ ≤ (besselRoot k * D₂) * (besselRoot k / besselRoot 0) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (D₂ / besselRoot 0) * (besselRoot k) ^ 2 := by ring
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_neg, abs_pow, abs_of_pos hrk,
      abs_of_pos (by positivity : 0 < 1 / (2 * σ_L * Real.sqrt (σ / σ_L))),
      abs_of_pos (by positivity : 0 < 1 / (4 * σ_L ^ 2 * (Real.sqrt (σ / σ_L)) ^ 3))]
    have ht1 : (besselRoot k) ^ 2 * |deriv (Real.besselJ 1) (besselRoot k * Real.sqrt (σ / σ_L))| *
        (1 / (2 * σ_L * Real.sqrt (σ / σ_L))) ^ 2 ≤ 2 * D₁ ^ 2 * (besselRoot k) ^ 2 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (hJ1_b1 _ hz_pos) (sq_nonneg _))
        (pow_le_pow_left₀ (by positivity) hinv1 2) (sq_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : besselRoot k * |Real.besselJ 1 (besselRoot k * Real.sqrt (σ / σ_L))| *
        (1 / (4 * σ_L ^ 2 * (Real.sqrt (σ / σ_L)) ^ 3)) ≤ besselRoot k * D₂ :=
      (mul_le_mul (mul_le_mul_of_nonneg_left h1 hrk.le) hinv3 (by positivity)
        (by positivity)).trans_eq (by ring)
    have hMj2 : (2 : ℝ) ≤ M_j2 := by
      dsimp [M_j2]; linarith [div_pos (by norm_num : (0 : ℝ) < 3) hz₀_pos]
    have h1m : 2 * D₁ ^ 2 * (besselRoot k) ^ 2 ≤ M_j2 * D₁ ^ 2 * (besselRoot k) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMj2 (sq_nonneg D₁))
        (sq_nonneg (besselRoot k))
    have h2m : (D₂ / besselRoot 0) * (besselRoot k) ^ 2 ≤
        (2 * D₂ / besselRoot 0) * (besselRoot k) ^ 2 := by
      have hpos : 0 ≤ (D₂ / besselRoot 0) * (besselRoot k) ^ 2 := by positivity
      rw [show (2 * D₂ / besselRoot 0) * (besselRoot k) ^ 2 =
        2 * ((D₂ / besselRoot 0) * (besselRoot k) ^ 2) by ring]
      linarith
    calc (besselRoot k) ^ 2 * |deriv (Real.besselJ 1) (besselRoot k * Real.sqrt (σ / σ_L))| *
          (1 / (2 * σ_L * Real.sqrt (σ / σ_L))) ^ 2 +
          besselRoot k * |Real.besselJ 1 (besselRoot k * Real.sqrt (σ / σ_L))| *
          (1 / (4 * σ_L ^ 2 * (Real.sqrt (σ / σ_L)) ^ 3))
        ≤ 2 * D₁ ^ 2 * (besselRoot k) ^ 2 + besselRoot k * D₂ := add_le_add ht1 ht2
      _ ≤ M_j2 * D₁ ^ 2 * (besselRoot k) ^ 2 + (2 * D₂ / besselRoot 0) * (besselRoot k) ^ 2 :=
          add_le_add h1m (hdom_k.trans h2m)
      _ = (M_j2 * D₁ ^ 2 + 2 * D₂ / besselRoot 0) * (besselRoot k) ^ 2 := by ring
  · have hσ_pos : 0 < σ := ha.trans hσ.1
    have hq_pos : 0 < σ / σ_L := div_pos hσ_pos hσL
    have hsq_ne : Real.sqrt (σ / σ_L) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hlo : r₀ ≤ Real.sqrt (σ / σ_L) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hσ.1.le hσL.le)
    have hinv1 : 1 / (2 * σ_L * Real.sqrt (σ / σ_L)) ≤ D₁ :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlo (by positivity))
    have hinv3 : 1 / (4 * σ_L ^ 2 * (Real.sqrt (σ / σ_L)) ^ 3) ≤ D₂ :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr₀_pos.le hlo 3) (by positivity))
    have hz_pos : 0 < besselRoot k * Real.sqrt (σ / σ_L) := mul_pos hrk (Real.sqrt_pos.mpr hq_pos)
    have hz_ge : z₀ ≤ besselRoot k * Real.sqrt (σ / σ_L) :=
      mul_le_mul (hroot_min k) hlo hr₀_pos.le hrk.le
    have hev_d2 : deriv (fun z ↦ Real.besselJ 1 (besselRoot k * Real.sqrt (z / σ_L))) =ᶠ[𝓝 σ]
        fun z ↦ (besselRoot k * deriv (Real.besselJ 1) (besselRoot k * Real.sqrt (z / σ_L))) /
          (2 * σ_L * Real.sqrt (z / σ_L)) := by
      filter_upwards [Ioi_mem_nhds hσ_pos] with z hz
      have hqz : 0 < z / σ_L := div_pos hz hσL
      have hsqz : Real.sqrt (z / σ_L) ≠ 0 := (Real.sqrt_pos.mpr hqz).ne'
      have hargz : HasDerivAt (fun t ↦ besselRoot k * Real.sqrt (t / σ_L))
          (besselRoot k * (1 / (2 * Real.sqrt (z / σ_L)) * (1 / σ_L))) z :=
        (((Real.hasDerivAt_sqrt hqz.ne').comp z
          ((hasDerivAt_id' z).div_const σ_L)).const_mul (besselRoot k)).congr_deriv
          (by simp [one_div])
      refine ((((ContDiff.differentiable hcont1 (by norm_num)) _).hasDerivAt).comp z
        hargz).deriv.trans ?_
      field_simp [hσL.ne', hsqz]
    have harg : HasDerivAt (fun t ↦ besselRoot k * Real.sqrt (t / σ_L))
        (besselRoot k / (2 * σ_L * Real.sqrt (σ / σ_L))) σ :=
      (((Real.hasDerivAt_sqrt hq_pos.ne').comp σ
        ((hasDerivAt_id' σ).div_const σ_L)).const_mul (besselRoot k)).congr_deriv (by
        field_simp [hσL.ne', hsq_ne])
    have hden : HasDerivAt (fun t ↦ 2 * σ_L * Real.sqrt (t / σ_L))
        (1 / Real.sqrt (σ / σ_L)) σ :=
      (((Real.hasDerivAt_sqrt hq_pos.ne').comp σ
        ((hasDerivAt_id' σ).div_const σ_L)).const_mul (2 * σ_L)).congr_deriv (by
        field_simp [hσL.ne', hsq_ne])
    have hdj1 : HasDerivAt (deriv (Real.besselJ 1))
        (iteratedDeriv 2 (Real.besselJ 1) (besselRoot k * Real.sqrt (σ / σ_L)))
        (besselRoot k * Real.sqrt (σ / σ_L)) := by
      have hdiff : DifferentiableAt ℝ (deriv (Real.besselJ 1))
          (besselRoot k * Real.sqrt (σ / σ_L)) := by
        simpa [iteratedDeriv_one] using
          ContDiff.differentiable_iteratedDeriv 1
            (ContDiff.of_le hcont1 (by norm_num : (2 : ℕ∞) ≤ ∞)) (by norm_num)
            (besselRoot k * Real.sqrt (σ / σ_L))
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hdiff.hasDerivAt
    have hnum : HasDerivAt
        (fun t ↦ besselRoot k * deriv (Real.besselJ 1) (besselRoot k * Real.sqrt (t / σ_L)))
        (besselRoot k * (iteratedDeriv 2 (Real.besselJ 1) (besselRoot k * Real.sqrt (σ / σ_L)) *
          (besselRoot k / (2 * σ_L * Real.sqrt (σ / σ_L))))) σ := by
      simpa [Function.comp_def] using (hdj1.comp σ harg).const_mul (besselRoot k)
    have hquot := (hnum.div hden (by positivity)).congr_of_eventuallyEq hev_d2
    rw [iteratedDeriv_succ, iteratedDeriv_one, hquot.deriv]
    have hrew : (besselRoot k *
          (iteratedDeriv 2 (Real.besselJ 1) (besselRoot k * Real.sqrt (σ / σ_L)) *
          (besselRoot k / (2 * σ_L * Real.sqrt (σ / σ_L)))) *
          (2 * σ_L * Real.sqrt (σ / σ_L)) -
        besselRoot k * deriv (Real.besselJ 1) (besselRoot k * Real.sqrt (σ / σ_L)) *
          (1 / Real.sqrt (σ / σ_L))) /
        (2 * σ_L * Real.sqrt (σ / σ_L)) ^ 2 =
        (besselRoot k) ^ 2 * iteratedDeriv 2 (Real.besselJ 1) (besselRoot k * Real.sqrt (σ / σ_L)) *
          (1 / (2 * σ_L * Real.sqrt (σ / σ_L))) ^ 2 -
        besselRoot k * deriv (Real.besselJ 1) (besselRoot k * Real.sqrt (σ / σ_L)) *
          (1 / (4 * σ_L ^ 2 * (Real.sqrt (σ / σ_L)) ^ 3)) := by
      field_simp [hσL.ne', hsq_ne]; ring
    rw [hrew]
    have hdom_k : besselRoot k * D₂ ≤ (D₂ / besselRoot 0) * (besselRoot k) ^ 2 := by
      have hle : 1 ≤ besselRoot k / besselRoot 0 := (one_le_div hr0).mpr (hroot_min k)
      calc besselRoot k * D₂ = (besselRoot k * D₂) * 1 := (mul_one _).symm
        _ ≤ (besselRoot k * D₂) * (besselRoot k / besselRoot 0) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (D₂ / besselRoot 0) * (besselRoot k) ^ 2 := by ring
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_pow, abs_of_pos hrk,
      abs_of_pos (by positivity : 0 < 1 / (2 * σ_L * Real.sqrt (σ / σ_L))),
      abs_of_pos (by positivity : 0 < 1 / (4 * σ_L ^ 2 * (Real.sqrt (σ / σ_L)) ^ 3))]
    have ht1 : (besselRoot k) ^ 2 *
        |iteratedDeriv 2 (Real.besselJ 1) (besselRoot k * Real.sqrt (σ / σ_L))| *
        (1 / (2 * σ_L * Real.sqrt (σ / σ_L))) ^ 2 ≤ M_j2 * D₁ ^ 2 * (besselRoot k) ^ 2 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (hJ1_b2 _ hz_ge) (sq_nonneg _))
        (pow_le_pow_left₀ (by positivity) hinv1 2) (sq_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : besselRoot k * |deriv (Real.besselJ 1) (besselRoot k * Real.sqrt (σ / σ_L))| *
        (1 / (4 * σ_L ^ 2 * (Real.sqrt (σ / σ_L)) ^ 3)) ≤ 2 * (besselRoot k * D₂) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (hJ1_b1 _ hz_pos) hrk.le) hinv3
        (by positivity) (by positivity)).trans_eq (by ring)
    calc (besselRoot k) ^ 2 *
          |iteratedDeriv 2 (Real.besselJ 1) (besselRoot k * Real.sqrt (σ / σ_L))| *
          (1 / (2 * σ_L * Real.sqrt (σ / σ_L))) ^ 2 +
          besselRoot k * |deriv (Real.besselJ 1) (besselRoot k * Real.sqrt (σ / σ_L))| *
          (1 / (4 * σ_L ^ 2 * (Real.sqrt (σ / σ_L)) ^ 3))
        ≤ M_j2 * D₁ ^ 2 * (besselRoot k) ^ 2 + 2 * (besselRoot k * D₂) := add_le_add ht1 ht2
      _ ≤ M_j2 * D₁ ^ 2 * (besselRoot k) ^ 2 + 2 * ((D₂ / besselRoot 0) * (besselRoot k) ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hdom_k zero_le_two)
      _ = (M_j2 * D₁ ^ 2 + 2 * D₂ / besselRoot 0) * (besselRoot k) ^ 2 := by ring

private lemma duhamel_sin_ibp_gen {μ : ℝ} (hμ : μ ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (τ : ℝ) :
    ∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * f ξ =
      (1 / μ) * (f τ - Real.cos (μ * τ) * f 0 -
        ∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * deriv f ξ) := by
  let P : ℝ → ℝ := fun ξ ↦ (1 / μ) * Real.cos (μ * (τ - ξ)) * f ξ
  have hP_deriv : ∀ ξ ∈ uIcc (0 : ℝ) τ, HasDerivAt P
      (Real.sin (μ * (τ - ξ)) * f ξ + (1 / μ) * Real.cos (μ * (τ - ξ)) * deriv f ξ) ξ :=
    fun ξ _ ↦ by
      have hcos : HasDerivAt (fun u ↦ (1 / μ) * Real.cos (μ * (τ - u)))
          (Real.sin (μ * (τ - ξ))) ξ := by
        refine (((((hasDerivAt_id' ξ).const_sub τ).const_mul μ).cos).const_mul
          (1 / μ)).congr_deriv ?_
        field_simp [hμ]
      exact (hcos.mul ((ContDiff.differentiable hf (by norm_num)) ξ).hasDerivAt).congr_deriv
        (by ring)
  have hint1 : IntervalIntegrable (fun ξ ↦ Real.sin (μ * (τ - ξ)) * f ξ) volume 0 τ :=
    (by have := ContDiff.continuous hf; fun_prop : Continuous _).intervalIntegrable 0 τ
  have hc_df : Continuous (deriv f) := ContDiff.continuous_deriv hf (by norm_num)
  have hint2 : IntervalIntegrable
      (fun ξ ↦ (1 / μ) * Real.cos (μ * (τ - ξ)) * deriv f ξ) volume 0 τ :=
    (by fun_prop : Continuous _).intervalIntegrable 0 τ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hconst : ∫ ξ in (0 : ℝ)..τ, (1 / μ) * Real.cos (μ * (τ - ξ)) * deriv f ξ =
      (1 / μ) * ∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * deriv f ξ := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul _ _
  rw [hconst, show P τ = (1 / μ) * f τ by simp [P],
    show P 0 = (1 / μ) * Real.cos (μ * τ) * f 0 by simp [P]] at hftc
  linear_combination hftc

private lemma duhamel_cos_ibp_gen {μ : ℝ} (hμ : μ ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (τ : ℝ) :
    ∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * f ξ =
      (1 / μ) * (Real.sin (μ * τ) * f 0 +
        ∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * deriv f ξ) := by
  let P : ℝ → ℝ := fun ξ ↦ -(1 / μ) * Real.sin (μ * (τ - ξ)) * f ξ
  have hP_deriv : ∀ ξ ∈ uIcc (0 : ℝ) τ, HasDerivAt P
      (Real.cos (μ * (τ - ξ)) * f ξ - (1 / μ) * Real.sin (μ * (τ - ξ)) * deriv f ξ) ξ :=
    fun ξ _ ↦ by
      have hsin : HasDerivAt (fun u ↦ -(1 / μ) * Real.sin (μ * (τ - u)))
          (Real.cos (μ * (τ - ξ))) ξ := by
        refine (((((hasDerivAt_id' ξ).const_sub τ).const_mul μ).sin).const_mul
          (-(1 / μ))).congr_deriv ?_
        field_simp [hμ]
      exact (hsin.mul ((ContDiff.differentiable hf (by norm_num)) ξ).hasDerivAt).congr_deriv
        (by ring)
  have hint1 : IntervalIntegrable (fun ξ ↦ Real.cos (μ * (τ - ξ)) * f ξ) volume 0 τ :=
    (by have := ContDiff.continuous hf; fun_prop : Continuous _).intervalIntegrable 0 τ
  have hc_df : Continuous (deriv f) := ContDiff.continuous_deriv hf (by norm_num)
  have hint2 : IntervalIntegrable
      (fun ξ ↦ (1 / μ) * Real.sin (μ * (τ - ξ)) * deriv f ξ) volume 0 τ :=
    (by fun_prop : Continuous _).intervalIntegrable 0 τ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  have hconst : ∫ ξ in (0 : ℝ)..τ, (1 / μ) * Real.sin (μ * (τ - ξ)) * deriv f ξ =
      (1 / μ) * ∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * deriv f ξ := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul _ _
  rw [hconst, show P τ = 0 by simp [P],
    show P 0 = -(1 / μ) * Real.sin (μ * τ) * f 0 by simp [P]] at hftc
  linear_combination hftc

private lemma contDiff_iteratedDeriv_one_ibvp {m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (m + 1) f) :
    ContDiff ℝ 1 (iteratedDeriv m f) :=
  contDiff_iteratedDeriv_ibvp (m := 1) (k := m) (by
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hf)

private lemma deriv_iteratedDeriv_eq_ibvp {m : ℕ} {f : ℝ → ℝ} :
    deriv (iteratedDeriv m f) = iteratedDeriv (m + 1) f := by
  ext x; rw [iteratedDeriv_succ]

private lemma abs_deriv_modalCoeff_le_sqrt_c3_ibvp {σ_L R : ℝ} (hσ : 0 < σ_L) (hR : 0 ≤ R)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ_b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ℕ) {τ : ℝ}, τ ∈ Icc (-R) R →
      |deriv (modalCoeff σ_L ψ_b k) τ| ≤
        |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)| * K := by
  obtain ⟨ξ3, _, hξ3⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, ⟨by linarith, hR⟩⟩ : (Icc (-R) R).Nonempty)
    (ContDiff.continuous_iteratedDeriv 3 hψ le_rfl).abs.continuousOn
  set M₃ : ℝ := |iteratedDeriv 3 ψ_b ξ3|
  refine ⟨|iteratedDeriv 2 ψ_b 0| + M₃ * R,
    add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hR), fun k {τ} hτ ↦ ?_⟩
  set μ := Real.sqrt (shorelineFreq σ_L k)
  have hfreq := shorelineFreq_pos hσ k
  have hμ : 0 < μ := Real.sqrt_pos.mpr hfreq
  have h2 : ContDiff ℝ 1 (iteratedDeriv 2 ψ_b) := contDiff_iteratedDeriv_one_ibvp (m := 2) hψ
  rw [deriv_modalCoeff hσ (ContDiff.of_le hψ (by norm_num)) k τ,
    duhamel_cos_ibp_gen hμ.ne' h2 τ, deriv_iteratedDeriv_eq_ibvp, abs_mul, abs_mul,
    abs_of_pos (one_div_pos.mpr hμ), abs_div, abs_of_pos hμ]
  have hint : ‖∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * iteratedDeriv 3 ψ_b ξ‖ ≤
      M₃ * |τ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ ?_
    have hξ_Icc : ξ ∈ Icc (-R) R :=
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨by linarith, hR⟩ hτ)) hξ
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (hξ3 hξ_Icc)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul M₃)
  rw [Real.norm_eq_abs, sub_zero] at hint
  have hle_int : |∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * iteratedDeriv 3 ψ_b ξ| ≤ M₃ * R :=
    hint.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hτ) (abs_nonneg _))
  have hle_sin : |Real.sin (μ * τ) * iteratedDeriv 2 ψ_b 0| ≤ |iteratedDeriv 2 ψ_b 0| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (one_mul _)
  have hsum : |Real.sin (μ * τ) * iteratedDeriv 2 ψ_b 0 +
      ∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * iteratedDeriv 3 ψ_b ξ| ≤
      |iteratedDeriv 2 ψ_b 0| + M₃ * R :=
    (abs_add_le _ _).trans (add_le_add hle_sin hle_int)
  calc |shorelineWeight k| * ((1 / μ) *
          |Real.sin (μ * τ) * iteratedDeriv 2 ψ_b 0 +
            ∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * iteratedDeriv 3 ψ_b ξ|)
      ≤ |shorelineWeight k| * ((1 / μ) * (|iteratedDeriv 2 ψ_b 0| + M₃ * R)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (abs_nonneg _)
    _ = (|shorelineWeight k| / μ) * (|iteratedDeriv 2 ψ_b 0| + M₃ * R) := by ring

private lemma exists_modalCoeff_deriv_bounds_c4 {σ_L R : ℝ} (hσ : 0 < σ_L) (hR : 0 ≤ R)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ_b) (hψ2 : iteratedDeriv 2 ψ_b 0 = 0) :
    ∃ K₁ K₂ K₃ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ K₃ ∧ ∀ (k : ℕ) {τ : ℝ}, τ ∈ Icc (-R) R →
      |deriv (modalCoeff σ_L ψ_b k) τ| ≤ (|shorelineWeight k| / shorelineFreq σ_L k) * K₁ ∧
      |iteratedDeriv 2 (modalCoeff σ_L ψ_b k) τ| ≤
        (|shorelineWeight k| / Real.sqrt (shorelineFreq σ_L k)) * K₂ ∧
      |iteratedDeriv 3 (modalCoeff σ_L ψ_b k) τ| ≤ |shorelineWeight k| * K₃ := by
  have h0_mem : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR⟩
  obtain ⟨ξ3, _, hξ3⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, h0_mem⟩ : (Icc (-R) R).Nonempty)
    (ContDiff.continuous_iteratedDeriv 3 hψ (by norm_num)).abs.continuousOn
  obtain ⟨ξ4, _, hξ4⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, h0_mem⟩ : (Icc (-R) R).Nonempty)
    (ContDiff.continuous_iteratedDeriv 4 hψ le_rfl).abs.continuousOn
  set M₃ : ℝ := |iteratedDeriv 3 ψ_b ξ3|
  set M₄ : ℝ := |iteratedDeriv 4 ψ_b ξ4|
  set K₁ : ℝ := 2 * M₃ + M₄ * R
  set K₂ : ℝ := M₃ + M₄ * R
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨K₁, K₂, M₃ + K₁, hK₁, hK₂, add_nonneg (abs_nonneg _) hK₁, fun k {τ} hτ ↦ ?_⟩
  set μ := Real.sqrt (shorelineFreq σ_L k)
  have hfreq := shorelineFreq_pos hσ k
  have hμ : 0 < μ := Real.sqrt_pos.mpr hfreq
  have hsq : μ ^ 2 = shorelineFreq σ_L k := Real.sq_sqrt hfreq.le
  have h2 : ContDiff ℝ 1 (iteratedDeriv 2 ψ_b) :=
    contDiff_iteratedDeriv_one_ibvp (m := 2) (ContDiff.of_le hψ (by norm_num))
  have h3 : ContDiff ℝ 1 (iteratedDeriv 3 ψ_b) :=
    contDiff_iteratedDeriv_one_ibvp (m := 3) hψ
  have htrig_int : ∀ (g : ℝ → ℝ), (∀ x, |g x| ≤ 1) →
      |∫ ξ in (0 : ℝ)..τ, g (μ * (τ - ξ)) * iteratedDeriv 4 ψ_b ξ| ≤ M₄ * R := fun g hg ↦ by
    have hint : ‖∫ ξ in (0 : ℝ)..τ, g (μ * (τ - ξ)) * iteratedDeriv 4 ψ_b ξ‖ ≤ M₄ * |τ - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ ?_
      have hξ_Icc : ξ ∈ Icc (-R) R := (uIoc_subset_uIcc.trans (uIcc_subset_Icc h0_mem hτ)) hξ
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hg _) (hξ4 hξ_Icc) (abs_nonneg _) zero_le_one).trans_eq (one_mul M₄)
    rw [Real.norm_eq_abs, sub_zero] at hint
    exact hint.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hτ) (abs_nonneg _))
  have hd1_eq : deriv (modalCoeff σ_L ψ_b k) τ =
      (shorelineWeight k / shorelineFreq σ_L k) *
        (iteratedDeriv 3 ψ_b τ - Real.cos (μ * τ) * iteratedDeriv 3 ψ_b 0 -
          ∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * iteratedDeriv 4 ψ_b ξ) := by
    rw [deriv_modalCoeff hσ (ContDiff.of_le hψ (by norm_num)) k τ,
      duhamel_cos_ibp_gen hμ.ne' h2 τ, hψ2, mul_zero, zero_add, deriv_iteratedDeriv_eq_ibvp,
      duhamel_sin_ibp_gen hμ.ne' h3 τ, deriv_iteratedDeriv_eq_ibvp,
      show (3 + 1 : ℕ) = 4 by rfl]
    field_simp [hμ.ne', hfreq.ne']
    rw [hsq]; ring
  have hd1_le : |deriv (modalCoeff σ_L ψ_b k) τ| ≤
      (|shorelineWeight k| / shorelineFreq σ_L k) * K₁ := by
    rw [hd1_eq, abs_mul, abs_div, abs_of_pos hfreq]
    have hcos0 : |Real.cos (μ * τ) * iteratedDeriv 3 ψ_b 0| ≤ M₃ := by
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one _) (hξ3 h0_mem)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M₃)
    have hinner : |iteratedDeriv 3 ψ_b τ - Real.cos (μ * τ) * iteratedDeriv 3 ψ_b 0 -
        ∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * iteratedDeriv 4 ψ_b ξ| ≤ K₁ := by
      calc |iteratedDeriv 3 ψ_b τ - Real.cos (μ * τ) * iteratedDeriv 3 ψ_b 0 -
              ∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * iteratedDeriv 4 ψ_b ξ|
          ≤ |iteratedDeriv 3 ψ_b τ - Real.cos (μ * τ) * iteratedDeriv 3 ψ_b 0| +
              |∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * iteratedDeriv 4 ψ_b ξ| := abs_sub _ _
        _ ≤ (|iteratedDeriv 3 ψ_b τ| + |Real.cos (μ * τ) * iteratedDeriv 3 ψ_b 0|) +
              |∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * iteratedDeriv 4 ψ_b ξ| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ (M₃ + M₃) + M₄ * R :=
            add_le_add (add_le_add (hξ3 hτ) hcos0) (htrig_int Real.cos Real.abs_cos_le_one)
        _ = K₁ := by dsimp only [K₁]; ring
    exact mul_le_mul_of_nonneg_left hinner (by positivity)
  have hd2_eq : iteratedDeriv 2 (modalCoeff σ_L ψ_b k) τ =
      (shorelineWeight k / μ) *
        (Real.sin (μ * τ) * iteratedDeriv 3 ψ_b 0 +
          ∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * iteratedDeriv 4 ψ_b ξ) := by
    have hode := modalCoeff_solves_ode_shorelineWeight hσ (ContDiff.of_le hψ (by norm_num)) k τ
    rw [modalCoeff_def, duhamel_sin_ibp_gen hμ.ne' h2 τ, hψ2, mul_zero, sub_zero,
      deriv_iteratedDeriv_eq_ibvp, duhamel_cos_ibp_gen hμ.ne' h3 τ,
      deriv_iteratedDeriv_eq_ibvp, show (3 + 1 : ℕ) = 4 by rfl] at hode
    have hmul : shorelineFreq σ_L k * ((shorelineWeight k / μ) *
        ((1 / μ) * (iteratedDeriv 2 ψ_b τ - (1 / μ) * (Real.sin (μ * τ) * iteratedDeriv 3 ψ_b 0 +
          ∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * iteratedDeriv 4 ψ_b ξ)))) =
        shorelineWeight k * iteratedDeriv 2 ψ_b τ -
          (shorelineWeight k / μ) * (Real.sin (μ * τ) * iteratedDeriv 3 ψ_b 0 +
            ∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * iteratedDeriv 4 ψ_b ξ) := by
      field_simp [hμ.ne', hfreq.ne']
      rw [hsq]
    linarith
  have hd2_le : |iteratedDeriv 2 (modalCoeff σ_L ψ_b k) τ| ≤
      (|shorelineWeight k| / μ) * K₂ := by
    rw [hd2_eq, abs_mul, abs_div, abs_of_pos hμ]
    have hsin0 : |Real.sin (μ * τ) * iteratedDeriv 3 ψ_b 0| ≤ M₃ := by
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) (hξ3 h0_mem)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M₃)
    have hinner : |Real.sin (μ * τ) * iteratedDeriv 3 ψ_b 0 +
        ∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * iteratedDeriv 4 ψ_b ξ| ≤ K₂ :=
      (abs_add_le _ _).trans (add_le_add hsin0 (htrig_int Real.sin Real.abs_sin_le_one))
    exact mul_le_mul_of_nonneg_left hinner (by positivity)
  have hd3_eq : iteratedDeriv 3 (modalCoeff σ_L ψ_b k) τ =
      shorelineWeight k * iteratedDeriv 3 ψ_b τ -
        shorelineFreq σ_L k * deriv (modalCoeff σ_L ψ_b k) τ := by
    have hode_fn : iteratedDeriv 2 (modalCoeff σ_L ψ_b k) =
        fun t ↦ shorelineWeight k * iteratedDeriv 2 ψ_b t -
          shorelineFreq σ_L k * modalCoeff σ_L ψ_b k t :=
      funext fun t ↦ by
        have h := modalCoeff_solves_ode_shorelineWeight hσ (ContDiff.of_le hψ (by norm_num)) k t
        linarith
    have hc2 := contDiff_modalCoeff hσ (ContDiff.of_le hψ (by norm_num)) k
    have hd_rhs : HasDerivAt
        (fun t ↦ shorelineWeight k * iteratedDeriv 2 ψ_b t -
          shorelineFreq σ_L k * modalCoeff σ_L ψ_b k t)
        (shorelineWeight k * iteratedDeriv 3 ψ_b τ -
          shorelineFreq σ_L k * deriv (modalCoeff σ_L ψ_b k) τ) τ := by
      have hd_ψ3 : HasDerivAt (iteratedDeriv 2 ψ_b) (iteratedDeriv 3 ψ_b τ) τ := by
        simpa [deriv_iteratedDeriv_eq_ibvp] using
          ((ContDiff.differentiable h2 (by norm_num)) τ).hasDerivAt
      exact (hd_ψ3.const_mul (shorelineWeight k)).sub
        (((ContDiff.differentiable hc2 (by norm_num)) τ).hasDerivAt.const_mul
          (shorelineFreq σ_L k))
    rw [iteratedDeriv_succ, hode_fn, hd_rhs.deriv]
  have hd3_le : |iteratedDeriv 3 (modalCoeff σ_L ψ_b k) τ| ≤ |shorelineWeight k| * (M₃ + K₁) := by
    rw [hd3_eq]
    have hfreq_prod : shorelineFreq σ_L k * |deriv (modalCoeff σ_L ψ_b k) τ| ≤
        |shorelineWeight k| * K₁ := by
      have hm := hd1_le
      rw [div_mul_eq_mul_div, le_div_iff₀ hfreq] at hm
      linarith
    calc |shorelineWeight k * iteratedDeriv 3 ψ_b τ -
            shorelineFreq σ_L k * deriv (modalCoeff σ_L ψ_b k) τ|
        ≤ |shorelineWeight k * iteratedDeriv 3 ψ_b τ| +
            |shorelineFreq σ_L k * deriv (modalCoeff σ_L ψ_b k) τ| := abs_sub _ _
      _ = |shorelineWeight k| * |iteratedDeriv 3 ψ_b τ| +
            shorelineFreq σ_L k * |deriv (modalCoeff σ_L ψ_b k) τ| := by
          rw [abs_mul, abs_mul, abs_of_pos hfreq]
      _ ≤ |shorelineWeight k| * M₃ + |shorelineWeight k| * K₁ :=
          add_le_add (mul_le_mul_of_nonneg_left (hξ3 hτ) (abs_nonneg _)) hfreq_prod
      _ = |shorelineWeight k| * (M₃ + K₁) := by ring
  exact ⟨hd1_le, hd2_le, hd3_le⟩


/-! ### 2. Joint $C^2$ Regularity and Forward IBVP Classical Solution Theorems -/

/-- Joint $C^2$ two-variable regularity of the forward hodograph velocity potential
$\varphi(\sigma, \tau)$ on $(0, \sigma_L) \times \mathbb{R}$ for $\sigma_L > 0$ and
$\psi_{\mathrm{b}} \in C^4(\mathbb{R})$ with
$\psi_{\mathrm{b}}'(0) = \psi_{\mathrm{b}}''(0) = 0$. -/
theorem contDiffOn_hodographPhi_two {σ_L : ℝ} (hσL : 0 < σ_L)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ_b) (hdψ0 : deriv ψ_b 0 = 0)
    (hψ2 : iteratedDeriv 2 ψ_b 0 = 0) :
    ContDiffOn ℝ 2 (Function.uncurry (hodographPhi σ_L ψ_b)) (Ioo 0 σ_L ×ˢ univ) := by
  intro ⟨σ₀, τ₀⟩ ⟨hσ₀, _⟩
  refine ContDiffAt.contDiffWithinAt ?_
  set δ : ℝ := min (σ₀ / 2) ((σ_L - σ₀) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hσ₀.1) (half_pos (sub_pos.mpr hσ₀.2))
  set a₁ : ℝ := σ₀ - δ
  set b₁ : ℝ := σ₀ + δ
  have ha₁_pos : 0 < a₁ := by
    have hle : δ ≤ σ₀ / 2 := min_le_left _ _
    dsimp only [a₁]; linarith [hσ₀.1]
  have ha₁_lt_b₁ : a₁ < b₁ := by dsimp only [a₁, b₁]; linarith
  set a₂ : ℝ := τ₀ - 1
  set b₂ : ℝ := τ₀ + 1
  have ha₂_lt_b₂ : a₂ < b₂ := by dsimp only [a₂, b₂]; linarith
  set R : ℝ := |τ₀| + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨C₁, C₂, hC₁, hC₂, hrad⟩ := radial_besselJ_rect_bounds (b := b₁) hσL ha₁_pos
  obtain ⟨K₁, K₂, K₃, hK₁, hK₂, hK₃, hmod⟩ :=
    exists_modalCoeff_deriv_bounds_c4 hσL hR_pos.le hψ hψ2
  let s : ℕ → ℝ := fun k ↦ besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k
  have hs_sum : Summable s := summable_besselRoot_mul_abs_shorelineWeight_div_freq hσL
  have hs_nonneg : ∀ k : ℕ, 0 ≤ s k := fun k ↦ by
    dsimp only [s]
    exact div_nonneg (mul_nonneg (besselRoot_pos k).le (abs_nonneg _))
      (shorelineFreq_pos hσL k).le
  have hroot_min : ∀ k : ℕ, besselRoot 0 ≤ besselRoot k := fun k ↦
    strictMono_besselRoot.monotone (Nat.zero_le k)
  have hsqrt_freq : ∀ k : ℕ,
      Real.sqrt (shorelineFreq σ_L k) = besselRoot k / (2 * Real.sqrt σ_L) := fun k ↦ by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [shorelineFreq_def, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (besselRoot_pos k).le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
  have hsqrt_inv : ∀ k : ℕ,
      1 / Real.sqrt (shorelineFreq σ_L k) ≤ 2 * Real.sqrt σ_L / besselRoot 0 := fun k ↦ by
    rw [hsqrt_freq, one_div_div]
    exact div_le_div_of_nonneg_left (by positivity) (besselRoot_pos 0) (hroot_min k)
  have hroot_div_sqrt : ∀ k : ℕ,
      besselRoot k / Real.sqrt (shorelineFreq σ_L k) = 2 * Real.sqrt σ_L := fun k ↦ by
    rw [hsqrt_freq]
    field_simp [(besselRoot_pos k).ne', (Real.sqrt_pos.mpr hσL).ne']
  have hfreq_inv : ∀ k : ℕ, 1 / shorelineFreq σ_L k ≤ 4 * σ_L / (besselRoot 0) ^ 2 := fun k ↦ by
    rw [shorelineFreq_def, one_div_div]
    exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (besselRoot_pos 0))
      (pow_le_pow_left₀ (besselRoot_pos 0).le (hroot_min k) 2)
  have hroot_div_freq : ∀ k : ℕ, besselRoot k / shorelineFreq σ_L k ≤ 4 * σ_L / besselRoot 0 :=
    fun k ↦ by
      have hrk := besselRoot_pos k
      have hsf := shorelineFreq_pos hσL k
      rw [div_le_div_iff₀ hsf (besselRoot_pos 0), shorelineFreq_def]
      field_simp [hσL.ne']
      simpa [sq] using mul_le_mul_of_nonneg_left (hroot_min k) hrk.le
  have hroot_sq_div_freq : ∀ k : ℕ, (besselRoot k) ^ 2 / shorelineFreq σ_L k = 4 * σ_L := fun k ↦ by
    rw [shorelineFreq_def]; field_simp [hσL.ne']
  let A : ℕ → ℝ → ℝ := fun k σ ↦ Real.besselJ 1 (besselRoot k * Real.sqrt (σ / σ_L))
  let B : ℕ → ℝ → ℝ := fun k τ ↦
    besselRoot k * (-(deriv (modalCoeff σ_L ψ_b k) τ / shorelineFreq σ_L k))
  let α₀ : ℕ → ℝ := fun _ ↦ 1
  let α₁ : ℕ → ℝ := fun k ↦ C₁ * besselRoot k
  let α₂ : ℕ → ℝ := fun k ↦ C₂ * (besselRoot k) ^ 2
  let β₀ : ℕ → ℝ := fun k ↦ K₁ * (besselRoot k * |shorelineWeight k| / (shorelineFreq σ_L k) ^ 2)
  let β₁ : ℕ → ℝ := fun k ↦
    K₂ * (besselRoot k * |shorelineWeight k| /
      (shorelineFreq σ_L k * Real.sqrt (shorelineFreq σ_L k)))
  let β₂ : ℕ → ℝ := fun k ↦ K₃ * (besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k)
  have hτ_Icc : ∀ τ ∈ Ioo a₂ b₂, τ ∈ Icc (-R) R := fun τ hτ ↦ by
    dsimp only [a₂, b₂, R] at hτ ⊢
    constructor <;> linarith [neg_abs_le τ₀, le_abs_self τ₀, hτ.1, hτ.2]
  have hB_c : ∀ k : ℕ, ContDiff ℝ 2 (B k) := fun k ↦ by
    have hdc3 : ContDiff ℝ 3 (deriv (modalCoeff σ_L ψ_b k)) := by
      rw [← iteratedDeriv_one]
      exact contDiff_iteratedDeriv_ibvp (m := 3) (k := 1) (contDiff_modalCoeff_four hσL hψ k)
    exact contDiff_const.mul ((ContDiff.of_le hdc3 (by norm_num)).div_const _).neg
  have hB_der1 : ∀ k t, deriv (B k) t =
      besselRoot k * (-(iteratedDeriv 2 (modalCoeff σ_L ψ_b k) t / shorelineFreq σ_L k)) :=
    fun k t ↦ by
      have hdiff : DifferentiableAt ℝ (deriv (modalCoeff σ_L ψ_b k)) t := by
        simpa [iteratedDeriv_one] using
          ContDiff.differentiable_iteratedDeriv 1 (contDiff_modalCoeff_four hσL hψ k)
            (by norm_num) t
      have hd_c2 : HasDerivAt (deriv (modalCoeff σ_L ψ_b k))
          (iteratedDeriv 2 (modalCoeff σ_L ψ_b k) t) t := by
        simpa [iteratedDeriv_succ, iteratedDeriv_one] using hdiff.hasDerivAt
      exact (((hd_c2.div_const (shorelineFreq σ_L k)).neg).const_mul (besselRoot k)).deriv
  have hB0 : ∀ k, ∀ τ ∈ Ioo a₂ b₂, |B k τ| ≤ β₀ k := fun k τ hτ ↦ by
    have hsf := shorelineFreq_pos hσL k
    have hrk := besselRoot_pos k
    dsimp only [B, β₀]
    rw [abs_mul, abs_neg, abs_div, abs_of_pos hrk, abs_of_pos hsf]
    calc besselRoot k * (|deriv (modalCoeff σ_L ψ_b k) τ| / shorelineFreq σ_L k)
        ≤ besselRoot k * (((|shorelineWeight k| / shorelineFreq σ_L k) * K₁) /
            shorelineFreq σ_L k) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hmod k (hτ_Icc τ hτ)).1 hsf.le)
            hrk.le
      _ = K₁ * (besselRoot k * |shorelineWeight k| / (shorelineFreq σ_L k) ^ 2) := by ring
  have hB1 : ∀ k, ∀ τ ∈ Ioo a₂ b₂, |deriv (B k) τ| ≤ β₁ k := fun k τ hτ ↦ by
    have hsf := shorelineFreq_pos hσL k
    have hrk := besselRoot_pos k
    dsimp only [β₁]
    rw [hB_der1, abs_mul, abs_neg, abs_div, abs_of_pos hrk, abs_of_pos hsf]
    calc besselRoot k * (|iteratedDeriv 2 (modalCoeff σ_L ψ_b k) τ| / shorelineFreq σ_L k)
        ≤ besselRoot k * (((|shorelineWeight k| / Real.sqrt (shorelineFreq σ_L k)) * K₂) /
            shorelineFreq σ_L k) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hmod k (hτ_Icc τ hτ)).2.1 hsf.le)
            hrk.le
      _ = K₂ * (besselRoot k * |shorelineWeight k| /
            (shorelineFreq σ_L k * Real.sqrt (shorelineFreq σ_L k))) := by ring
  have hB2 : ∀ k, ∀ τ ∈ Ioo a₂ b₂, |iteratedDeriv 2 (B k) τ| ≤ β₂ k := fun k τ hτ ↦ by
    have hsf := shorelineFreq_pos hσL k
    have hrk := besselRoot_pos k
    have hd_c3 : HasDerivAt (iteratedDeriv 2 (modalCoeff σ_L ψ_b k))
        (iteratedDeriv 3 (modalCoeff σ_L ψ_b k) τ) τ := by
      have hdiff := ContDiff.differentiable_iteratedDeriv 2 (contDiff_modalCoeff_four hσL hψ k)
        (by norm_num) τ
      simpa [iteratedDeriv_succ] using hdiff.hasDerivAt
    have hder2 : iteratedDeriv 2 (B k) τ =
        besselRoot k * (-(iteratedDeriv 3 (modalCoeff σ_L ψ_b k) τ / shorelineFreq σ_L k)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, funext (hB_der1 k)]
      exact (((hd_c3.div_const (shorelineFreq σ_L k)).neg).const_mul (besselRoot k)).deriv
    dsimp only [β₂]
    rw [hder2, abs_mul, abs_neg, abs_div, abs_of_pos hrk, abs_of_pos hsf]
    calc besselRoot k * (|iteratedDeriv 3 (modalCoeff σ_L ψ_b k) τ| / shorelineFreq σ_L k)
        ≤ besselRoot k * ((|shorelineWeight k| * K₃) / shorelineFreq σ_L k) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hmod k (hτ_Icc τ hτ)).2.2 hsf.le)
            hrk.le
      _ = K₃ * (besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k) := by ring
  have htsum_c : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ ∑' k : ℕ, A k p.1 * B k p.2) (σ₀, τ₀) :=
    contDiffAt_tsum_prod_on_rect ha₁_lt_b₁ ha₂_lt_b₂
      (by dsimp only [a₁, b₁]; ring) (by dsimp only [a₂, b₂]; ring)
      (fun k ↦ (hrad k).2.1) (fun k ↦ (hB_c k).contDiffOn)
      (fun k ↦ (hrad k).2.2.2.1) (fun k ↦ (hrad k).2.2.2.2.2.1)
      (fun k ↦ (hrad k).2.2.2.2.2.2.2)
      hB0 hB1 hB2
      (Summable.of_nonneg_of_le
        (fun k ↦ by
          dsimp only [α₀, β₀]
          exact mul_nonneg zero_le_one (mul_nonneg hK₁
            (div_nonneg (mul_nonneg (besselRoot_pos k).le (abs_nonneg _)) (sq_nonneg _))))
        (fun k ↦ by
          dsimp only [α₀, β₀]
          calc 1 * (K₁ * (besselRoot k * |shorelineWeight k| / (shorelineFreq σ_L k) ^ 2))
              = (K₁ * (1 / shorelineFreq σ_L k)) * s k := by dsimp only [s]; ring
            _ ≤ (K₁ * (4 * σ_L / (besselRoot 0) ^ 2)) * s k :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfreq_inv k) hK₁)
                  (hs_nonneg k))
        (hs_sum.mul_left _))
      (Summable.of_nonneg_of_le
        (fun k ↦ by
          dsimp only [α₁, β₀]
          exact mul_nonneg (mul_nonneg hC₁ (besselRoot_pos k).le) (mul_nonneg hK₁
            (div_nonneg (mul_nonneg (besselRoot_pos k).le (abs_nonneg _)) (sq_nonneg _))))
        (fun k ↦ by
          dsimp only [α₁, β₀]
          calc (C₁ * besselRoot k) *
                  (K₁ * (besselRoot k * |shorelineWeight k| / (shorelineFreq σ_L k) ^ 2))
              = (C₁ * K₁ * (besselRoot k / shorelineFreq σ_L k)) * s k := by dsimp only [s]; ring
            _ ≤ (C₁ * K₁ * (4 * σ_L / besselRoot 0)) * s k :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hroot_div_freq k) (mul_nonneg hC₁ hK₁)) (hs_nonneg k))
        (hs_sum.mul_left _))
      (Summable.of_nonneg_of_le
        (fun k ↦ by
          dsimp only [α₀, β₁]
          exact mul_nonneg zero_le_one (mul_nonneg hK₂
            (div_nonneg (mul_nonneg (besselRoot_pos k).le (abs_nonneg _))
              (mul_nonneg (shorelineFreq_pos hσL k).le (Real.sqrt_nonneg _)))))
        (fun k ↦ by
          dsimp only [α₀, β₁]
          calc 1 * (K₂ * (besselRoot k * |shorelineWeight k| /
                  (shorelineFreq σ_L k * Real.sqrt (shorelineFreq σ_L k))))
              = (K₂ * (1 / Real.sqrt (shorelineFreq σ_L k))) * s k := by dsimp only [s]; ring
            _ ≤ (K₂ * (2 * Real.sqrt σ_L / besselRoot 0)) * s k :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsqrt_inv k) hK₂)
                  (hs_nonneg k))
        (hs_sum.mul_left _))
      (Summable.of_nonneg_of_le
        (fun k ↦ by
          dsimp only [α₂, β₀]
          exact mul_nonneg (mul_nonneg hC₂ (sq_nonneg _)) (mul_nonneg hK₁
            (div_nonneg (mul_nonneg (besselRoot_pos k).le (abs_nonneg _)) (sq_nonneg _))))
        (fun k ↦ by
          dsimp only [α₂, β₀]
          refine le_of_eq ?_
          calc (C₂ * (besselRoot k) ^ 2) *
                  (K₁ * (besselRoot k * |shorelineWeight k| / (shorelineFreq σ_L k) ^ 2))
              = (C₂ * K₁ * ((besselRoot k) ^ 2 / shorelineFreq σ_L k)) * s k := by
                dsimp only [s]; ring
            _ = (C₂ * K₁ * (4 * σ_L)) * s k := by rw [hroot_sq_div_freq k])
        (hs_sum.mul_left (C₂ * K₁ * (4 * σ_L))))
      (Summable.of_nonneg_of_le
        (fun k ↦ by
          dsimp only [α₁, β₁]
          exact mul_nonneg (mul_nonneg hC₁ (besselRoot_pos k).le) (mul_nonneg hK₂
            (div_nonneg (mul_nonneg (besselRoot_pos k).le (abs_nonneg _))
              (mul_nonneg (shorelineFreq_pos hσL k).le (Real.sqrt_nonneg _)))))
        (fun k ↦ by
          dsimp only [α₁, β₁]
          refine le_of_eq ?_
          calc (C₁ * besselRoot k) *
                  (K₂ * (besselRoot k * |shorelineWeight k| /
                    (shorelineFreq σ_L k * Real.sqrt (shorelineFreq σ_L k))))
              = (C₁ * K₂ * (besselRoot k / Real.sqrt (shorelineFreq σ_L k))) * s k := by
                dsimp only [s]; ring
            _ = (C₁ * K₂ * (2 * Real.sqrt σ_L)) * s k := by rw [hroot_div_sqrt k])
        (hs_sum.mul_left (C₁ * K₂ * (2 * Real.sqrt σ_L))))
      ((hs_sum.mul_left K₃).congr fun k ↦ by dsimp only [α₀, β₂, s]; ring)
  have hdψ_c2 : ContDiff ℝ 2 (deriv ψ_b) := by
    have hdψ_c3 : ContDiff ℝ 3 (deriv ψ_b) := by
      rw [← iteratedDeriv_one]
      exact contDiff_iteratedDeriv_ibvp (m := 3) (k := 1) hψ
    exact ContDiff.of_le hdψ_c3 (by norm_num)
  have hpre_c : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (1 / (2 * σ_L)) * Real.sqrt (σ_L / p.1))
      (σ₀, τ₀) := by
    have hinv_p : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ σ_L * p.1⁻¹) (σ₀, τ₀) :=
      contDiffAt_const.mul (contDiffAt_fst.inv hσ₀.1.ne')
    have hsq_p : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Real.sqrt (σ_L / p.1)) (σ₀, τ₀) := by
      simpa only [Function.comp_def, div_eq_mul_inv] using
        (Real.contDiffAt_sqrt (div_pos hσL hσ₀.1).ne').comp (σ₀, τ₀) hinv_p
    exact contDiffAt_const.mul hsq_p
  have hrhs_c : ContDiffAt ℝ 2
      (fun p : ℝ × ℝ ↦ -deriv ψ_b p.2 + (1 / (2 * σ_L)) * Real.sqrt (σ_L / p.1) *
        ∑' k : ℕ, A k p.1 * B k p.2) (σ₀, τ₀) :=
    ((hdψ_c2.comp contDiff_snd).neg.contDiffAt).add (hpre_c.mul htsum_c)
  refine hrhs_c.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hσ₀, mem_univ τ₀⟩] with p hp
  have h1 := hodographPhi_add_deriv_buoyPsi_eq hσL ⟨hp.1.1, hp.1.2.le⟩
    (ContDiff.of_le hψ (by norm_num)) hdψ0 hψ2 p.2
  rw [Function.uncurry_def]
  have hcomm : (∑' k : ℕ, besselRoot k * (-(deriv (modalCoeff σ_L ψ_b k) p.2 /
      shorelineFreq σ_L k)) * Real.besselJ 1 (besselRoot k * Real.sqrt (p.1 / σ_L))) =
      ∑' k : ℕ, A k p.1 * B k p.2 :=
    tsum_congr fun k ↦ by dsimp only [A, B]; ring
  rw [hcomm] at h1
  dsimp only
  linarith

/-- Joint $C^2$ two-variable regularity of the forward hodograph potential
$\psi(\sigma, \tau)$ on $(0, \sigma_L) \times \mathbb{R}$ for $\sigma_L > 0$ and
$\psi_{\mathrm{b}} \in C^4(\mathbb{R})$ with
$\psi_{\mathrm{b}}'(0) = \psi_{\mathrm{b}}''(0) = 0$. -/
theorem contDiffOn_hodographPsi_two {σ_L : ℝ} (hσL : 0 < σ_L)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ_b) (hdψ0 : deriv ψ_b 0 = 0)
    (hψ2 : iteratedDeriv 2 ψ_b 0 = 0) :
    ContDiffOn ℝ 2 (Function.uncurry (hodographPsi σ_L ψ_b)) (Ioo 0 σ_L ×ˢ univ) := by
  set U : Set (ℝ × ℝ) := Ioo 0 σ_L ×ˢ univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hφ := contDiffOn_hodographPhi_two hσL hψ hdψ0 hψ2
  have hSys := solvesHodographSystemOn_hodograph hσL (ContDiff.of_le hψ (by norm_num)) hdψ0 hψ2
  rw [solvesHodographSystemOn_def] at hSys
  let Φ : ℝ × ℝ → ℝ := Function.uncurry (hodographPhi σ_L ψ_b)
  let Ψ : ℝ × ℝ → ℝ := Function.uncurry (hodographPsi σ_L ψ_b)
  have hfderivΦ : ContDiffOn ℝ 1 (fderiv ℝ Φ) U := hφ.fderiv_of_isOpen hU (by norm_num)
  have hΦ_10 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ Φ p (1, 0)) U :=
    (ContinuousLinearMap.apply ℝ ℝ (1, 0) : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      hfderivΦ
  have hΦ_01 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ Φ p (0, 1)) U :=
    (ContinuousLinearMap.apply ℝ ℝ (0, 1) : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      hfderivΦ
  let gx : ℝ × ℝ → ℝ := fun p ↦ -(fderiv ℝ Φ p (0, 1))
  let gy : ℝ × ℝ → ℝ := fun p ↦ -p.1 * (fderiv ℝ Φ p (1, 0)) - Φ p
  have hfderivΨ_eq : EqOn (fderiv ℝ Ψ)
      (fun p ↦ gx p • ContinuousLinearMap.fst ℝ ℝ ℝ + gy p • ContinuousLinearMap.snd ℝ ℝ ℝ) U := by
    intro ⟨σ, τ⟩ hp
    have hpart1 : ∀ {F : ℝ → ℝ → ℝ}, DifferentiableAt ℝ (Function.uncurry F) (σ, τ) →
        fderiv ℝ (Function.uncurry F) (σ, τ) (1, 0) = deriv (fun σ' ↦ F σ' τ) σ := fun {F} hF ↦
      (show HasDerivAt (fun σ' ↦ F σ' τ) (fderiv ℝ (Function.uncurry F) (σ, τ) (1, 0)) σ by
        simpa [Function.comp_def] using (hF.hasFDerivAt.comp σ
          ((hasDerivAt_id' σ).hasFDerivAt.prodMk
            (hasDerivAt_const σ τ).hasFDerivAt)).hasDerivAt).deriv.symm
    have hpart2 : ∀ {F : ℝ → ℝ → ℝ}, DifferentiableAt ℝ (Function.uncurry F) (σ, τ) →
        fderiv ℝ (Function.uncurry F) (σ, τ) (0, 1) = deriv (fun τ' ↦ F σ τ') τ := fun {F} hF ↦
      (show HasDerivAt (fun τ' ↦ F σ τ') (fderiv ℝ (Function.uncurry F) (σ, τ) (0, 1)) τ by
        simpa [Function.comp_def] using (hF.hasFDerivAt.comp τ
          ((hasDerivAt_const τ σ).hasFDerivAt.prodMk
            (hasDerivAt_id' τ).hasFDerivAt)).hasDerivAt).deriv.symm
    obtain ⟨heq1, heq2⟩ := hSys.2 σ τ hp
    refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
    conv_lhs => rw [show (v₁, v₂) = v₁ • ((1 : ℝ), (0 : ℝ)) + v₂ • (0, 1) by ext <;> simp]
    rw [map_add, map_smul, map_smul, hpart1 (hSys.1 (σ, τ) hp).2, hpart2 (hSys.1 (σ, τ) hp).2,
      smul_eq_mul, smul_eq_mul]
    simp only [gx, gy, hpart1 (hSys.1 (σ, τ) hp).1, hpart2 (hSys.1 (σ, τ) hp).1, add_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Φ,
      Function.uncurry_apply_pair]
    linear_combination v₁ * heq2 + v₂ * heq1
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  exact ⟨fun p hp ↦ (hSys.1 p hp).2.differentiableWithinAt, fun h ↦ by simp at h,
    ((hΦ_01.neg.smul contDiffOn_const).add
      (((contDiffOn_fst.neg.mul hΦ_10).sub (hφ.of_le (by norm_num))).smul
        contDiffOn_const)).congr hfderivΨ_eq⟩

/-- Classical $C^2$ verification that the forward Fourier–Bessel potential
$\psi(\sigma, \tau)$ solves the second-order hodograph wave equation
$\partial_\tau^2 \psi = \sigma \partial_\sigma^2 \psi + \partial_\sigma \psi$ on
$(0, \sigma_L) \times \mathbb{R}$. -/
theorem solvesHodographWaveEqOn_hodographPsi {σ_L : ℝ} (hσL : 0 < σ_L)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ_b) (hdψ0 : deriv ψ_b 0 = 0)
    (hψ2 : iteratedDeriv 2 ψ_b 0 = 0) :
    SolvesHodographWaveEqOn (hodographPsi σ_L ψ_b) (Ioo 0 σ_L ×ˢ univ) :=
  solvesHodographWaveEqOn_of_system (isOpen_Ioo.prod isOpen_univ)
    (contDiffOn_hodographPhi_two hσL hψ hdψ0 hψ2)
    (contDiffOn_hodographPsi_two hσL hψ hdψ0 hψ2)
    (solvesHodographSystemOn_hodograph hσL (ContDiff.of_le hψ (by norm_num)) hdψ0 hψ2)

/-- Genuine differentiability and homogeneous initial velocity $\partial_\tau \psi(\sigma, 0) = 0$
for all $\sigma \in \mathbb{R}$ when $\psi_{\mathrm{b}} \in C^3(\mathbb{R})$ satisfies
$\psi_{\mathrm{b}}'(0) = 0$. -/
theorem hasDerivAt_hodographPsi_snd_zero {σ_L : ℝ} (hσL : 0 < σ_L) (σ : ℝ)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ_b) (hdψ0 : deriv ψ_b 0 = 0) :
    HasDerivAt (fun τ ↦ hodographPsi σ_L ψ_b σ τ) 0 0 := by
  have hψ_c2 : ContDiff ℝ 2 ψ_b := ContDiff.of_le hψ (by norm_num)
  obtain ⟨K₁, hK₁, hbd1⟩ := abs_deriv_modalCoeff_le_sqrt_c3_ibvp hσL zero_le_one hψ
  set r : ℝ := Real.sqrt (σ / σ_L)
  have htsum := hasDerivAt_tsum_of_isPreconnected
    (u := fun k : ℕ ↦ K₁ * |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)|)
    (g := fun k τ' ↦ modalCoeff σ_L ψ_b k τ' * Real.besselJ 0 (besselRoot k * r))
    (g' := fun k τ' ↦ deriv (modalCoeff σ_L ψ_b k) τ' * Real.besselJ 0 (besselRoot k * r))
    ((summable_abs_shorelineWeight_div_sqrt_freq hσL).mul_left K₁)
    isOpen_Ioo isPreconnected_Ioo
    (fun k τ' _ ↦
      ((ContDiff.differentiable (contDiff_modalCoeff hσL hψ_c2 k)
        (by norm_num)) τ').hasDerivAt.mul_const
        (Real.besselJ 0 (besselRoot k * r)))
    (fun k τ' hτ' ↦ by
      have hJ0 : |Real.besselJ 0 (besselRoot k * r)| ≤ 1 := by
        simpa using Real.abs_besselJ_int_le_one 0 (besselRoot k * r)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hbd1 k ⟨hτ'.1.le, hτ'.2.le⟩) hJ0 (abs_nonneg _)
        (by positivity)).trans_eq (by ring))
    (show (0 : ℝ) ∈ Ioo (-1) 1 by constructor <;> norm_num)
    (by simp [modalCoeff_zero])
    (show (0 : ℝ) ∈ Ioo (-1) 1 by constructor <;> norm_num)
  have hsum_zero : (∑' k : ℕ, deriv (modalCoeff σ_L ψ_b k) 0 *
      Real.besselJ 0 (besselRoot k * r)) + deriv ψ_b 0 = 0 := by
    simp [deriv_modalCoeff_zero hσL hψ_c2, hdψ0]
  have hsum_add : HasDerivAt
      (fun τ' ↦ (∑' k : ℕ, modalCoeff σ_L ψ_b k τ' * Real.besselJ 0 (besselRoot k * r)) +
        ψ_b τ') 0 0 :=
    (htsum.add ((ContDiff.differentiable hψ (by norm_num) 0).hasDerivAt)).congr_deriv hsum_zero
  simpa only [hodographPsi_def] using hsum_add

/-- Homogeneous initial velocity $\partial_\tau \psi(\sigma, 0) = 0$ for all $\sigma \in \mathbb{R}$
when $\psi_{\mathrm{b}} \in C^3(\mathbb{R})$ satisfies $\psi_{\mathrm{b}}'(0) = 0$. -/
theorem deriv_hodographPsi_snd_zero {σ_L : ℝ} (hσL : 0 < σ_L) (σ : ℝ)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ_b) (hdψ0 : deriv ψ_b 0 = 0) :
    deriv (fun τ ↦ hodographPsi σ_L ψ_b σ τ) 0 = 0 :=
  (hasDerivAt_hodographPsi_snd_zero hσL σ hψ hdψ0).deriv

/-- Complete forward Carrier–Greenspan hodograph wave initial-boundary value problem verification
(`arXiv:2510.14177v2`): for $\sigma_L > 0$ and
$\psi_{\mathrm{b}} \in C^4(\mathbb{R})$ satisfying the corner compatibility conditions
$\psi_{\mathrm{b}}(0) = \psi_{\mathrm{b}}'(0) = \psi_{\mathrm{b}}''(0) = 0$, the
Fourier–Bessel potential `hodographPsi σ_L ψ_b` solves
$\partial_\tau^2 \psi = \sigma \partial_\sigma^2 \psi + \partial_\sigma \psi$ on
$(0, \sigma_L) \times \mathbb{R}$, satisfies $\psi(\sigma, 0) = 0$ and genuine
$\partial_\tau \psi(\sigma, 0) = 0$ for all $\sigma \in [0, \sigma_L]$, attains the buoy trace
$\psi(\sigma_L, \tau) = \psi_{\mathrm{b}}(\tau)$, and attains the shoreline potential
$\psi(0, \tau) = \psi_{\mathrm{sh}}(\tau)$ for all $\tau \in \mathbb{R}$. -/
theorem hodographPsi_solves_forward_IBVP {σ_L : ℝ} (hσL : 0 < σ_L)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hψ2 : iteratedDeriv 2 ψ_b 0 = 0) :
    SolvesHodographWaveEqOn (hodographPsi σ_L ψ_b) (Ioo 0 σ_L ×ˢ univ) ∧
      (∀ σ ∈ Icc 0 σ_L, hodographPsi σ_L ψ_b σ 0 = 0) ∧
      (∀ σ ∈ Icc 0 σ_L,
        HasDerivAt (fun τ ↦ hodographPsi σ_L ψ_b σ τ) 0 0 ∧
          deriv (fun τ ↦ hodographPsi σ_L ψ_b σ τ) 0 = 0) ∧
      (∀ τ : ℝ, hodographPsi σ_L ψ_b σ_L τ = ψ_b τ) ∧
      (∀ τ : ℝ, hodographPsi σ_L ψ_b 0 τ = shorelinePsi σ_L ψ_b τ) :=
  ⟨solvesHodographWaveEqOn_hodographPsi hσL hψ hdψ0 hψ2,
    fun σ _ ↦ hodographPsi_init hψ0 σ_L σ,
    fun σ _ ↦ ⟨hasDerivAt_hodographPsi_snd_zero hσL σ (ContDiff.of_le hψ (by norm_num)) hdψ0,
      deriv_hodographPsi_snd_zero hσL σ (ContDiff.of_le hψ (by norm_num)) hdψ0⟩,
    fun τ ↦ hodographPsi_right_boundary hσL ψ_b τ,
    fun τ ↦ hodographPsi_zero_eq_shorelinePsi σ_L ψ_b τ⟩

end Papers.arxiv_2510_14177

end
