module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Shuixin Fang, Tao Zhou, "Deep
   random difference method for high-dimensional quasilinear parabolic partial differential
   equations", arXiv:2506.20308 (v2), https://arxiv.org/abs/2506.20308v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20308.MultiIndexRegularity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Local Truncation Error Analysis and `M_{2,4}` Counterexamples (`arXiv:2506.20308v2`)

This module formalizes Appendix A.1 of `arXiv:2506.20308v2` under standard Lean axioms: the
first-order local truncation error bound for the generalized frozen-coefficient random difference
operator (`Theorem 1`, `thm_pre_consist`), the consistency corollary for the quasilinear random
difference operator (`Corollary 2`, `coro_consist`), and two concrete counterexamples certifying
that omitting pure spatial (`α₀ = 0`) or pure temporal (`∑ᵢ αᵢ = 0`) multi-indices from
`\mathcal{M}_{2,4}` invalidates the local truncation bound.

## Main declarations

- `Papers.arxiv_2506_20308.generalizedRdmOp_sub_generalizedOp_le`,
  `generalizedRdmOp_sub_generalizedOp_le_of_le`: `Theorem 1` (`thm_pre_consist`).
- `Papers.arxiv_2506_20308.rdmOp_sub_quasilinearOp_le`, `rdmOp_sub_quasilinearOp_le_of_le`:
  `Corollary 2` (`coro_consist`).
- `Papers.arxiv_2506_20308.LiteralPolyGrowthAssumptions`: literal version of `assum_polygrow`
  indexed over `literalMultiIndexSet24` (`manuscript_r1.tex:1513`).
- `Papers.arxiv_2506_20308.not_thm_pre_consist_of_literalMultiIndexSet24_spatial`,
  `not_thm_pre_consist_of_literalMultiIndexSet24_temporal`: counterexamples showing that
  `v(t, x) = (x 0)^5` (spatial) and `v(t, x) = M t^2` (temporal) satisfy
  `LiteralPolyGrowthAssumptions` while violating the `Theorem 1` local truncation inequality.

## Source correspondence

- Assumption `assum_polygrow` and equations `(eq_lgrow_mu)`–`(eq_finite_moment)`
  (`manuscript_r1.tex:1536-1550`).
- Theorem 1 (`thm_pre_consist`) and proof steps `(i)`–`(iv)` (`manuscript_r1.tex:1563-1712`).
- Corollary 2 (`coro_consist`) (`manuscript_r1.tex:1715-1722`).

## Formalization Notes

In `manuscript_r1.tex:1513`, `\mathcal{M}_{2,4}` restricts to `α₀ ∈ {1, 2}` and
`∑_{i=1}^d α_i ∈ {1, 2, 3, 4}`. Section 4 below proves that both `v(t, x) = x_1^5` and
`v(t, x) = M t^2` satisfy `LiteralPolyGrowthAssumptions` while violating `Theorem 1`, and that
`1 ≤ d` is tacitly required by the `√d` factor in `localTruncConst`; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_20308

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Frobenius

/-! ### Taylor Remainder Decomposition and Algebraic Bounds -/

section LocalTruncBounds

private lemma taylor_four_lagrange_unit {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) :
    ∃ τ ∈ Set.Ioo (0 : ℝ) 1,
      g 1 - (g 0 + iteratedDeriv 1 g 0 + (1 / 2 : ℝ) * iteratedDeriv 2 g 0 +
          (1 / 6 : ℝ) * iteratedDeriv 3 g 0) = (1 / 24 : ℝ) * iteratedDeriv 4 g τ := by
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have huniq : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := huIcc ▸ uniqueDiffOn_Icc zero_lt_one
  obtain ⟨τ, hτ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) zero_ne_one
    (hg.contDiffOn (s := Set.uIcc 0 1))
  rw [Set.uIoo_of_lt zero_lt_one] at hτ
  refine ⟨τ, hτ, ?_⟩
  rw [taylor_within_apply] at hrem
  have hit : ∀ k ≤ 3, iteratedDerivWithin k g (Set.uIcc 0 1) 0 = iteratedDeriv k g 0 := fun k hk ↦
    iteratedDerivWithin_eq_iteratedDeriv huniq ((hg.of_le (by norm_cast; omega)).contDiffAt)
      (huIcc ▸ Set.left_mem_Icc.mpr zero_le_one)
  have hsum : (∑ k ∈ Finset.range 4, ((Nat.factorial k : ℝ)⁻¹ * (1 - (0 : ℝ)) ^ k) •
      iteratedDerivWithin k g (Set.uIcc 0 1) 0) = g 0 + iteratedDeriv 1 g 0 +
      (1 / 2 : ℝ) * iteratedDeriv 2 g 0 + (1 / 6 : ℝ) * iteratedDeriv 3 g 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hit 0 (by omega), hit 1 (by omega), hit 2 (by omega), hit 3 (by omega),
      iteratedDeriv_zero, sub_zero, one_pow, mul_one, smul_eq_mul, Nat.factorial]; norm_num
  rw [hsum] at hrem
  rw [hrem, show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]]; ring

private lemma shifted_spatial_taylor_pointwise {d q : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ} (hs : ContDiff ℝ 4 (v s))
    (y₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : Matrix (Fin d) (Fin q) ℝ)
    {h : ℝ} (hh : 0 ≤ h) (z : EuclideanSpace ℝ (Fin q)) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      v s (y₀ + σ₀.toEuclideanLin (Real.sqrt h • z)) -
          (v s y₀ + Real.sqrt h * ∑ i : Fin d, (σ₀.toEuclideanLin z) i * partialX i v s y₀ +
            (h / 2) * ∑ i : Fin d, ∑ j : Fin d,
              (σ₀.toEuclideanLin z) i * (σ₀.toEuclideanLin z) j * hessianX v s y₀ i j +
            (h * Real.sqrt h / 6) * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
              (σ₀.toEuclideanLin z) i * (σ₀.toEuclideanLin z) j * (σ₀.toEuclideanLin z) k *
                spatialPartial i (spatialPartial j (spatialPartial k (v s))) y₀) =
        (h ^ 2 / 24) *
          iteratedDeriv 4 (fun r : ℝ ↦ v s (y₀ + r • σ₀.toEuclideanLin z)) (c * Real.sqrt h) := by
  let u := σ₀.toEuclideanLin z
  let φ : ℝ → ℝ := fun r ↦ v s (y₀ + r • u)
  let γ : ℝ → ℝ := fun r ↦ v s (y₀ + r • (Real.sqrt h • u))
  have hφ4 : ContDiff ℝ 4 φ := hs.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hγ : ContDiff ℝ 4 γ := hs.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  obtain ⟨c, hc, hrem⟩ := taylor_four_lagrange_unit hγ
  refine ⟨c, hc, ?_⟩
  have hline : ∀ (k : ℕ), k ≤ 4 → ∀ τ : ℝ,
      iteratedDeriv k γ τ = (Real.sqrt h) ^ k * iteratedDeriv k φ (Real.sqrt h * τ) := by
    intro k hk τ
    have hcomp : γ = fun r ↦ φ (Real.sqrt h * r) := by
      ext r; simp only [γ, φ, smul_smul, mul_comm]
    rw [hcomp, iteratedDeriv_comp_const_mul (hφ4.of_le (by exact_mod_cast hk)) (Real.sqrt h)]
  have hsq : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh
  have hpow3 : Real.sqrt h ^ 3 = h * Real.sqrt h := by rw [pow_succ, hsq]
  have hpow4 : Real.sqrt h ^ 4 = h ^ 2 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hsq]
  have hγ1 : γ 1 = v s (y₀ + σ₀.toEuclideanLin (Real.sqrt h • z)) := by
    simp only [γ, one_smul, u, map_smul]
  have hγ0 : γ 0 = v s y₀ := by simp [γ]
  have hline4 := hline 4 (le_refl 4) c
  rw [mul_comm (Real.sqrt h) c] at hline4
  rw [hγ1, hγ0, hline 1 (by omega) 0, hline 2 (by omega) 0, hline 3 (by omega) 0, hline4,
    mul_zero, iteratedDeriv_spatial_line_one_zero hs, iteratedDeriv_spatial_line_two_zero hs,
    iteratedDeriv_spatial_line_three_zero hs, pow_one, hsq, hpow3, hpow4] at hrem
  dsimp only [u, φ] at hrem
  linarith

private lemma trace_eq_sum_hessian {d q : ℕ} (σ₀ : Matrix (Fin d) (Fin q) ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (σ₀ * σ₀.transpose * H) =
      ∑ k : Fin q, ∑ i : Fin d, ∑ j : Fin d, σ₀ i k * σ₀ j k * H i j := by
  have hswap : ∀ k : Fin q, (∑ i : Fin d, ∑ j : Fin d, σ₀ i k * σ₀ j k * H i j) =
      ∑ i : Fin d, ∑ j : Fin d, σ₀ j k * σ₀ i k * H j i := fun _ ↦ Finset.sum_comm
  simp_rw [hswap]; rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma multiDeriv_sum_shifted_le {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Cg pμ pσ pv : ℝ}
    (hAssum : PolyGrowthAssumptions P ξ μ σ T v vHat Cg pμ pσ pv)
    {s' : ℝ} (hs' : s' ∈ Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (μ₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : Matrix (Fin d) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin q)) :
    ∑ α ∈ multiIndexSet24 d, |multiDeriv α v s' (x + s • μ₀ + σ₀.toEuclideanLin z)| ≤
      Cg * mpvConst pv * (1 + ‖x‖ ^ pv + ‖μ₀‖ ^ pv + ‖σ₀‖ ^ pv * ‖z‖ ^ pv) := by
  have hpv := hAssum.pv_nonneg
  have hCg : 0 ≤ Cg := by linarith [hAssum.one_le_Cg]
  have hnorm : ‖x + s • μ₀ + σ₀.toEuclideanLin z‖ ≤ ‖x‖ + ‖μ₀‖ + ‖σ₀‖ * ‖z‖ := by
    calc ‖x + s • μ₀ + σ₀.toEuclideanLin z‖
        ≤ ‖x + s • μ₀‖ + ‖σ₀.toEuclideanLin z‖ := norm_add_le _ _
      _ ≤ (‖x‖ + ‖s • μ₀‖) + ‖σ₀‖ * ‖z‖ :=
          add_le_add (norm_add_le x (s • μ₀)) (norm_toEuclideanLin_le σ₀ z)
      _ = ‖x‖ + s * ‖μ₀‖ + ‖σ₀‖ * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hs0]
      _ ≤ ‖x‖ + 1 * ‖μ₀‖ + ‖σ₀‖ * ‖z‖ := by gcongr
      _ = ‖x‖ + ‖μ₀‖ + ‖σ₀‖ * ‖z‖ := by ring
  have hrpow : ‖x + s • μ₀ + σ₀.toEuclideanLin z‖ ^ pv ≤
      mpvConst pv * (‖x‖ ^ pv + ‖μ₀‖ ^ pv + ‖σ₀‖ ^ pv * ‖z‖ ^ pv) :=
    ((Real.rpow_le_rpow (norm_nonneg _) hnorm hpv).trans
      (add_three_rpow_le_mpvConst (norm_nonneg _) (norm_nonneg _) (by positivity) hpv)).trans_eq
      (by rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)])
  have hM := one_le_mpvConst pv
  calc ∑ α ∈ multiIndexSet24 d, |multiDeriv α v s' (x + s • μ₀ + σ₀.toEuclideanLin z)|
      ≤ Cg * (1 + ‖x + s • μ₀ + σ₀.toEuclideanLin z‖ ^ pv) := hAssum.growth_deriv_v s' hs' _
    _ ≤ Cg * (1 + mpvConst pv * (‖x‖ ^ pv + ‖μ₀‖ ^ pv + ‖σ₀‖ ^ pv * ‖z‖ ^ pv)) := by gcongr
    _ ≤ Cg * (mpvConst pv * (1 + ‖x‖ ^ pv + ‖μ₀‖ ^ pv + ‖σ₀‖ ^ pv * ‖z‖ ^ pv)) := by
        nlinarith [norm_nonneg x, norm_nonneg μ₀, norm_nonneg σ₀, norm_nonneg z]
    _ = Cg * mpvConst pv * (1 + ‖x‖ ^ pv + ‖μ₀‖ ^ pv + ‖σ₀‖ ^ pv * ‖z‖ ^ pv) := by ring

private lemma multiDeriv_sum_shifted_drift_le {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Cg pμ pσ pv : ℝ}
    (hAssum : PolyGrowthAssumptions P ξ μ σ T v vHat Cg pμ pσ pv)
    {s' : ℝ} (hs' : s' ∈ Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (μ₀ : EuclideanSpace ℝ (Fin d)) :
    ∑ α ∈ multiIndexSet24 d, |multiDeriv α v s' (x + s • μ₀)| ≤
      Cg * mpvConst pv * (1 + ‖x‖ ^ pv + ‖μ₀‖ ^ pv) := by
  have hpv := hAssum.pv_nonneg
  have hCg : 0 ≤ Cg := by linarith [hAssum.one_le_Cg]
  have hnorm : ‖x + s • μ₀‖ ≤ ‖x‖ + ‖μ₀‖ := by
    calc ‖x + s • μ₀‖ ≤ ‖x‖ + ‖s • μ₀‖ := norm_add_le _ _
      _ = ‖x‖ + s * ‖μ₀‖ := by rw [norm_smul, Real.norm_of_nonneg hs0]
      _ ≤ ‖x‖ + 1 * ‖μ₀‖ := by gcongr
      _ = ‖x‖ + ‖μ₀‖ := by ring
  have hrpow : ‖x + s • μ₀‖ ^ pv ≤ mpvConst pv * (‖x‖ ^ pv + ‖μ₀‖ ^ pv) :=
    (Real.rpow_le_rpow (norm_nonneg _) hnorm hpv).trans
      (add_two_rpow_le_mpvConst (norm_nonneg _) (norm_nonneg _) hpv)
  have hM := one_le_mpvConst pv
  calc ∑ α ∈ multiIndexSet24 d, |multiDeriv α v s' (x + s • μ₀)|
      ≤ Cg * (1 + ‖x + s • μ₀‖ ^ pv) := hAssum.growth_deriv_v s' hs' _
    _ ≤ Cg * (1 + mpvConst pv * (‖x‖ ^ pv + ‖μ₀‖ ^ pv)) := by gcongr
    _ ≤ Cg * (mpvConst pv * (1 + ‖x‖ ^ pv + ‖μ₀‖ ^ pv)) := by
        nlinarith [norm_nonneg x, norm_nonneg μ₀, Real.rpow_nonneg (norm_nonneg x) pv,
          Real.rpow_nonneg (norm_nonneg μ₀) pv]
    _ = Cg * mpvConst pv * (1 + ‖x‖ ^ pv + ‖μ₀‖ ^ pv) := by ring

private lemma r1_integrand_bound {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Cg pμ pσ pv : ℝ}
    (hAssum : PolyGrowthAssumptions P ξ μ σ T v vHat Cg pμ pσ pv)
    {t h : ℝ} (ht : t ∈ Set.Ico 0 T) (hh_pos : 0 < h) (hh1 : h ≤ 1) (hhT : h ≤ T - t)
    (x μ₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : Matrix (Fin d) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin q)) :
    |v (t + h) (x + (h • μ₀ + σ₀.toEuclideanLin (Real.sqrt h • z))) -
        (v (t + h) (x + h • μ₀) +
          Real.sqrt h * ∑ i : Fin d, (σ₀.toEuclideanLin z) i * partialX i v (t + h) (x + h • μ₀) +
          (h / 2) * ∑ i : Fin d, ∑ j : Fin d,
            (σ₀.toEuclideanLin z) i * (σ₀.toEuclideanLin z) j *
              hessianX v (t + h) (x + h • μ₀) i j +
          (h * Real.sqrt h / 6) * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            (σ₀.toEuclideanLin z) i * (σ₀.toEuclideanLin z) j * (σ₀.toEuclideanLin z) k *
              spatialPartial i (spatialPartial j (spatialPartial k (v (t + h))))
                (x + h • μ₀))| ≤
      (h ^ 2 / 4) * Cg * mpvConst pv * ‖σ₀‖ ^ 4 *
        ((1 + ‖x‖ ^ pv + ‖μ₀‖ ^ pv) * ‖z‖ ^ 4 + ‖σ₀‖ ^ pv * (‖z‖ ^ 4 * ‖z‖ ^ pv)) := by
  have hth_mem : t + h ∈ Set.Icc 0 T := ⟨by linarith [ht.1], by linarith⟩
  have hs4 : ContDiff ℝ 4 (v (t + h)) := hAssum.reg_v.spatial_contDiff4 (t + h) hth_mem
  set y₀ := x + h • μ₀
  set u := σ₀.toEuclideanLin z
  obtain ⟨c, hc, hrem⟩ := shifted_spatial_taylor_pointwise hs4 y₀ σ₀ hh_pos.le z
  rw [show x + (h • μ₀ + σ₀.toEuclideanLin (Real.sqrt h • z)) =
      y₀ + σ₀.toEuclideanLin (Real.sqrt h • z) by simp only [y₀, add_assoc],
    hrem, abs_mul, abs_of_pos (by positivity : 0 < h ^ 2 / 24)]
  have hderiv4 := abs_iteratedDeriv_spatial_line_four_le hs4 y₀ u (c * Real.sqrt h)
  have hu4 : ‖u‖ ^ 4 ≤ ‖σ₀‖ ^ 4 * ‖z‖ ^ 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le σ₀ z) 4).trans_eq (mul_pow _ _ 4)
  have hcz_le : ‖(c * Real.sqrt h) • z‖ ≤ ‖z‖ := by
    have hsh1 : Real.sqrt h ≤ 1 := Real.sqrt_le_one.mpr hh1
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hc.1.le (Real.sqrt_nonneg h))]
    exact mul_le_of_le_one_left (norm_nonneg z) (by nlinarith [hc.1.le, hc.2, Real.sqrt_nonneg h])
  have hpv := hAssum.pv_nonneg
  have hrpow_z : ‖(c * Real.sqrt h) • z‖ ^ pv ≤ ‖z‖ ^ pv :=
    Real.rpow_le_rpow (norm_nonneg _) hcz_le hpv
  have hCg : 0 ≤ Cg := by linarith [hAssum.one_le_Cg]
  have hM : 0 ≤ mpvConst pv := by linarith [one_le_mpvConst pv]
  have hS_le : ∑ α ∈ multiIndexSet24 d, |multiDeriv α v (t + h) (y₀ + (c * Real.sqrt h) • u)| ≤
      Cg * mpvConst pv * (1 + ‖x‖ ^ pv + ‖μ₀‖ ^ pv + ‖σ₀‖ ^ pv * ‖z‖ ^ pv) := by
    rw [show y₀ + (c * Real.sqrt h) • u = x + h • μ₀ + σ₀.toEuclideanLin ((c * Real.sqrt h) • z) by
      simp only [y₀, u, map_smul, add_assoc]]
    exact (multiDeriv_sum_shifted_le hAssum hth_mem x hh_pos.le hh1 μ₀ σ₀ _).trans (by gcongr)
  have hS_nn : 0 ≤ ∑ α ∈ multiIndexSet24 d, |multiDeriv α v (t + h) (y₀ + (c * Real.sqrt h) • u)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc (h ^ 2 / 24) * |iteratedDeriv 4 (fun r ↦ v (t + h) (y₀ + r • u)) (c * Real.sqrt h)|
      ≤ (h ^ 2 / 4) * ‖u‖ ^ 4 *
          ∑ α ∈ multiIndexSet24 d, |multiDeriv α v (t + h) (y₀ + (c * Real.sqrt h) • u)| := by
        calc (h ^ 2 / 24) * _ ≤ (h ^ 2 / 24) * (6 * ‖u‖ ^ 4 *
                ∑ α ∈ multiIndexSet24 d, |multiDeriv α v (t + h) (y₀ + (c * Real.sqrt h) • u)|) :=
              mul_le_mul_of_nonneg_left hderiv4 (by positivity)
          _ = _ := by ring
    _ ≤ (h ^ 2 / 4) * (‖σ₀‖ ^ 4 * ‖z‖ ^ 4) *
          (Cg * mpvConst pv * (1 + ‖x‖ ^ pv + ‖μ₀‖ ^ pv + ‖σ₀‖ ^ pv * ‖z‖ ^ pv)) := by gcongr
    _ = _ := by ring

private lemma one_add_rpow_mul_le {y a b : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 + y ^ a) * (1 + y ^ b) ≤ 2 * (1 + y ^ (a + b)) := by
  by_cases hy0 : y = 0
  · subst hy0
    rcases eq_or_lt_of_le ha with rfl | ha0 <;> rcases eq_or_lt_of_le hb with rfl | hb0
    · norm_num
    · rw [Real.rpow_zero, Real.zero_rpow hb0.ne', zero_add, Real.zero_rpow hb0.ne']; norm_num
    · rw [Real.rpow_zero, Real.zero_rpow ha0.ne', add_zero, add_zero, Real.zero_rpow ha0.ne']
      norm_num
    · rw [Real.zero_rpow ha0.ne', Real.zero_rpow hb0.ne', Real.zero_rpow (add_pos ha0 hb0).ne']
      norm_num
  · have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    have hadd : y ^ a * y ^ b = y ^ (a + b) := (Real.rpow_add hy_pos a b).symm
    rcases le_or_gt y 1 with hy1 | hy1
    · have h0 : 0 ≤ (1 - y ^ a) * (1 - y ^ b) :=
        mul_nonneg (sub_nonneg.mpr (Real.rpow_le_one hy hy1 ha))
          (sub_nonneg.mpr (Real.rpow_le_one hy hy1 hb))
      linarith
    · have h0 : 0 ≤ (y ^ a - 1) * (y ^ b - 1) :=
        mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow hy1.le ha))
          (sub_nonneg.mpr (Real.one_le_rpow hy1.le hb))
      linarith

private lemma one_add_rpow_le_of_le {y a b : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) (hab : a ≤ b) :
    1 + y ^ a ≤ 2 * (1 + y ^ b) := by
  have h2 : 0 ≤ y ^ b := Real.rpow_nonneg hy b
  rcases le_or_gt y 1 with hy1 | hy1
  · linarith [Real.rpow_le_one hy hy1 ha]
  · linarith [Real.rpow_le_rpow_of_exponent_le hy1.le hab]

private lemma one_add_rpow_three_mul_le {y a b c : ℝ} (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (dbar : ℝ) (habc : a + b + c ≤ dbar) :
    (1 + y ^ a) * (1 + y ^ b) * (1 + y ^ c) ≤ 8 * (1 + y ^ dbar) := by
  have h12 := one_add_rpow_mul_le hy ha hb
  have h123 := one_add_rpow_mul_le hy (add_nonneg ha hb) hc
  have hd := one_add_rpow_le_of_le hy (add_nonneg (add_nonneg ha hb) hc) habc
  have h3 : 0 ≤ 1 + y ^ c := by positivity
  calc (1 + y ^ a) * (1 + y ^ b) * (1 + y ^ c)
      ≤ (2 * (1 + y ^ (a + b))) * (1 + y ^ c) := mul_le_mul_of_nonneg_right h12 h3
    _ = 2 * ((1 + y ^ (a + b)) * (1 + y ^ c)) := by ring
    _ ≤ 2 * (2 * (1 + y ^ (a + b + c))) := by gcongr
    _ ≤ 2 * (2 * (2 * (1 + y ^ dbar))) := by gcongr
    _ = 8 * (1 + y ^ dbar) := by ring

private lemma fderiv_uncurry_time_space {d : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {s : ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hdiff : DifferentiableAt ℝ (Function.uncurry v) (s, y))
    (μ₀ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (Function.uncurry v) (s, y) (1, μ₀) =
      partialT v s y + inner ℝ μ₀ (gradX v s y) := by
  have hdecomp : ((1 : ℝ), μ₀) =
      (1, 0) + ∑ i : Fin d, μ₀ i • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  have ht : fderiv ℝ (Function.uncurry v) (s, y) (1, 0) = partialT v s y := by
    have hs : HasDerivAt (fun r : ℝ ↦ (r, y)) (1, 0) s := by
      simpa using ((hasFDerivAt_id s).prodMk (hasFDerivAt_const y s)).hasDerivAt
    simpa [Function.comp_def, partialT_apply] using
      (hdiff.hasFDerivAt.comp_hasDerivAt s hs).deriv.symm
  have hx : ∀ i : Fin d, fderiv ℝ (Function.uncurry v) (s, y) (0, EuclideanSpace.single i 1) =
      spatialPartial i (v s) y := fun i ↦ by
    have hι : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (s, z))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) y :=
      (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
    simpa [Function.comp_def, spatialPartial_apply] using
      (DFunLike.congr_fun (hdiff.hasFDerivAt.comp y hι).fderiv (EuclideanSpace.single i 1)).symm
  rw [hdecomp, map_add, map_sum, ht]; congr 1
  simp only [map_smul, smul_eq_mul, hx, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    star_trivial, gradX_apply, spatialPartial_apply, mul_comm]

private lemma poly_growth_K_bounds {d q : ℕ} (hd : 1 ≤ d) {Cg pμ pσ pv xnorm : ℝ}
    (hCg : 1 ≤ Cg) (hpμ : 0 ≤ pμ) (hpσ : 0 ≤ pσ) (hpv : 0 ≤ pv) (hx : 0 ≤ xnorm)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha_le : a ≤ Cg * (1 + xnorm ^ pμ)) (hb_le : b ≤ Cg * (1 + xnorm ^ pσ)) :
    let K := 1 + ((q : ℝ) + (d : ℝ)) * Cg ^ max 2 pv
    let M := mpvConst pv
    let Pμ := 1 + xnorm ^ (pμ * max 1 pv)
    let Pσ := 1 + xnorm ^ (pσ * max 2 pv)
    1 + a ≤ 2 * K * Pμ ∧ a ^ pv ≤ 2 * K * M * Pμ ∧
      b ^ 2 ≤ 4 * K * Pσ ∧ b ^ pv ≤ 2 * K * M * Pσ := by
  intro K M Pμ Pσ
  have hqd : (1 : ℝ) ≤ (q : ℝ) + (d : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have hqd_le : ∀ {z : ℝ}, z ≤ Cg ^ max 2 pv → z ≤ ((q : ℝ) + (d : ℝ)) * Cg ^ max 2 pv :=
    fun {z} hz ↦ hz.trans (le_mul_of_one_le_left (by positivity) hqd)
  have hCg_qd := hqd_le ((Real.rpow_one Cg).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le hCg (le_trans (by norm_num) (le_max_left 2 pv))))
  have hCg2_K : Cg ^ 2 ≤ K := by
    have h2 : Cg ^ 2 ≤ ((q : ℝ) + (d : ℝ)) * Cg ^ max 2 pv := hqd_le (by
      simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hCg (le_max_left 2 pv))
    dsimp only [K]; linarith
  have hCgpv_K : Cg ^ pv ≤ K := by
    have hp := hqd_le (Real.rpow_le_rpow_of_exponent_le hCg (le_max_right 2 pv))
    dsimp only [K]; linarith
  have hM1 : 1 ≤ M := one_le_mpvConst pv
  have hPμ1 : 1 ≤ Pμ := by dsimp only [Pμ]; linarith [Real.rpow_nonneg hx (pμ * max 1 pv)]
  have h1a : 1 + a ≤ 2 * K * Pμ := by
    have hxp : 1 + xnorm ^ pμ ≤ 2 * Pμ :=
      one_add_rpow_le_of_le hx hpμ (le_mul_of_one_le_right hpμ (le_max_left 1 pv))
    have ha_bd : a ≤ 2 * Cg * Pμ := ha_le.trans (by nlinarith [show 0 ≤ Cg by linarith])
    have h1K : 1 + Cg ≤ K := by dsimp only [K]; linarith
    calc 1 + a ≤ 2 * 1 * Pμ + 2 * Cg * Pμ := by nlinarith
      _ = 2 * (1 + Cg) * Pμ := by ring
      _ ≤ 2 * K * Pμ := by gcongr
  have hrpow_bd : ∀ {p : ℝ}, 0 ≤ p → (1 + xnorm ^ p) ^ pv ≤ M * (1 + xnorm ^ (p * pv)) :=
    fun {p} _ ↦ by
      have h' := add_two_rpow_le_mpvConst zero_le_one (Real.rpow_nonneg hx p) hpv
      rwa [Real.one_rpow, ← Real.rpow_mul hx] at h'
  have hapv : a ^ pv ≤ 2 * K * M * Pμ := by
    have hxp : 1 + xnorm ^ (pμ * pv) ≤ 2 * Pμ := one_add_rpow_le_of_le hx
      (mul_nonneg hpμ hpv) (mul_le_mul_of_nonneg_left (le_max_right 1 pv) hpμ)
    calc a ^ pv ≤ (Cg * (1 + xnorm ^ pμ)) ^ pv := Real.rpow_le_rpow ha ha_le hpv
      _ = Cg ^ pv * (1 + xnorm ^ pμ) ^ pv := Real.mul_rpow (by linarith) (by positivity)
      _ ≤ K * (M * (2 * Pμ)) := mul_le_mul hCgpv_K ((hrpow_bd hpμ).trans
            (mul_le_mul_of_nonneg_left hxp (by linarith))) (by positivity) (by positivity)
      _ = 2 * K * M * Pμ := by ring
  have hb2 : b ^ 2 ≤ 4 * K * Pσ := by
    have h2 : (xnorm ^ pσ) ^ 2 = xnorm ^ (2 * pσ) := by
      rw [← Real.rpow_natCast (xnorm ^ pσ) 2, ← Real.rpow_mul hx]; congr 1; push_cast; ring
    have h3 : 1 + xnorm ^ (2 * pσ) ≤ 2 * Pσ := one_add_rpow_le_of_le hx (by positivity)
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_left 2 pv) hpσ)
    have hsq : (1 + xnorm ^ pσ) ^ 2 ≤ 4 * Pσ := by nlinarith [sq_nonneg (1 - xnorm ^ pσ)]
    calc b ^ 2 ≤ (Cg * (1 + xnorm ^ pσ)) ^ 2 := pow_le_pow_left₀ hb hb_le 2
      _ = Cg ^ 2 * (1 + xnorm ^ pσ) ^ 2 := mul_pow _ _ 2
      _ ≤ K * (4 * Pσ) := mul_le_mul hCg2_K hsq (by positivity) (by positivity)
      _ = 4 * K * Pσ := by ring
  have hbpv : b ^ pv ≤ 2 * K * M * Pσ := by
    have hxp : 1 + xnorm ^ (pσ * pv) ≤ 2 * Pσ := one_add_rpow_le_of_le hx
      (mul_nonneg hpσ hpv) (mul_le_mul_of_nonneg_left (le_max_right 2 pv) hpσ)
    calc b ^ pv ≤ (Cg * (1 + xnorm ^ pσ)) ^ pv := Real.rpow_le_rpow hb hb_le hpv
      _ = Cg ^ pv * (1 + xnorm ^ pσ) ^ pv := Real.mul_rpow (by linarith) (by positivity)
      _ ≤ K * (M * (2 * Pσ)) := mul_le_mul hCgpv_K ((hrpow_bd hpσ).trans
            (mul_le_mul_of_nonneg_left hxp (by linarith))) (by positivity) (by positivity)
      _ = 2 * K * M * Pσ := by ring
  exact ⟨h1a, hapv, hb2, hbpv⟩

private lemma rdm_noise_lin_quad_cubic {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin q)} (hξ : IsRdmNoise P ξ)
    (σ₀ : Matrix (Fin d) (Fin q) ℝ) :
    (∀ (i : Fin d) (c : ℝ), Integrable (fun ω ↦ c * (σ₀.toEuclideanLin (ξ ω)) i) P ∧
      ∫ ω, (σ₀.toEuclideanLin (ξ ω)) i ∂P = 0) ∧
    (∀ i j : Fin d, Integrable (fun ω ↦ (σ₀.toEuclideanLin (ξ ω)) i *
      (σ₀.toEuclideanLin (ξ ω)) j) P ∧
      ∫ ω, (σ₀.toEuclideanLin (ξ ω)) i * (σ₀.toEuclideanLin (ξ ω)) j ∂P =
        ∑ m : Fin q, σ₀ i m * σ₀ j m) ∧
    (∀ i j k : Fin d, Integrable (fun ω ↦ (σ₀.toEuclideanLin (ξ ω)) i *
      (σ₀.toEuclideanLin (ξ ω)) j * (σ₀.toEuclideanLin (ξ ω)) k) P ∧
      ∫ ω, (σ₀.toEuclideanLin (ξ ω)) i * (σ₀.toEuclideanLin (ξ ω)) j *
        (σ₀.toEuclideanLin (ξ ω)) k ∂P = 0) := by
  have : IsProbabilityMeasure P := hξ.isProb
  refine ⟨fun i c ↦ ?_, fun i j ↦ ?_, fun i j k ↦ ?_⟩
  · have hint : ∀ c' : ℝ, Integrable (fun ω ↦ c' * (σ₀.toEuclideanLin (ξ ω)) i) P := fun c' ↦ by
      simp_rw [toEuclideanLin_coord, Finset.mul_sum]
      exact integrable_finsetSum Finset.univ fun m _ ↦ by
        simpa [mul_assoc] using (hξ.integrable_coord m).const_mul (c' * σ₀ i m)
    refine ⟨hint c, ?_⟩
    simp_rw [toEuclideanLin_coord]
    rw [integral_finsetSum Finset.univ fun m _ ↦ (hξ.integrable_coord m).const_mul (σ₀ i m)]
    simp_rw [integral_const_mul, hξ.mean_zero, mul_zero, Finset.sum_const_zero]
  · have hrew : (fun ω ↦ (σ₀.toEuclideanLin (ξ ω)) i * (σ₀.toEuclideanLin (ξ ω)) j) =
        fun ω ↦ ∑ p : Fin q × Fin q, (σ₀ i p.1 * σ₀ j p.2) * (ξ ω p.1 * ξ ω p.2) := by
      ext ω; simp only [toEuclideanLin_coord]
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ by ring
    have hint : ∀ p ∈ (Finset.univ : Finset (Fin q × Fin q)),
        Integrable (fun ω ↦ (σ₀ i p.1 * σ₀ j p.2) * (ξ ω p.1 * ξ ω p.2)) P := fun p _ ↦
      (hξ.integrable_pair p.1 p.2).const_mul _
    refine ⟨hrew ▸ integrable_finsetSum Finset.univ hint, ?_⟩
    rw [hrew, integral_finsetSum Finset.univ hint]
    simp_rw [integral_const_mul, hξ.cov_kronecker, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun m _ ↦ by simp
  · have hrew : (fun ω ↦ (σ₀.toEuclideanLin (ξ ω)) i * (σ₀.toEuclideanLin (ξ ω)) j *
        (σ₀.toEuclideanLin (ξ ω)) k) = fun ω ↦ ∑ p : Fin q × Fin q × Fin q,
          (σ₀ i p.1 * σ₀ j p.2.1 * σ₀ k p.2.2) * (ξ ω p.1 * ξ ω p.2.1 * ξ ω p.2.2) := by
      ext ω; simp only [toEuclideanLin_coord]
      calc (∑ m₁, σ₀ i m₁ * ξ ω m₁) * (∑ m₂, σ₀ j m₂ * ξ ω m₂) * (∑ m₃, σ₀ k m₃ * ξ ω m₃)
          = (∑ m₁, ∑ m₂, (σ₀ i m₁ * ξ ω m₁) * (σ₀ j m₂ * ξ ω m₂)) *
              (∑ m₃, σ₀ k m₃ * ξ ω m₃) := by rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        _ = ∑ m₁, ∑ m₂, ∑ m₃,
              (σ₀ i m₁ * σ₀ j m₂ * σ₀ k m₃) * (ξ ω m₁ * ξ ω m₂ * ξ ω m₃) := by
            rw [Finset.sum_mul]; simp_rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ p : Fin q × Fin q × Fin q, _ := by simp_rw [Fintype.sum_prod_type]
    have hint : ∀ p ∈ (Finset.univ : Finset (Fin q × Fin q × Fin q)), Integrable (fun ω ↦
        (σ₀ i p.1 * σ₀ j p.2.1 * σ₀ k p.2.2) * (ξ ω p.1 * ξ ω p.2.1 * ξ ω p.2.2)) P := fun p _ ↦
      (hξ.integrable_triple p.1 p.2.1 p.2.2).const_mul _
    refine ⟨hrew ▸ integrable_finsetSum Finset.univ hint, ?_⟩
    rw [hrew, integral_finsetSum Finset.univ hint]
    simp [integral_const_mul, hξ.third_moment_zero]

private lemma r1_expectation_bound {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Cg pμ pσ pv : ℝ}
    (hAssum : PolyGrowthAssumptions P ξ μ σ T v vHat Cg pμ pσ pv)
    {t h : ℝ} (ht : t ∈ Set.Ico 0 T) (hh_pos : 0 < h) (hh1 : h ≤ 1) (hhT : h ≤ T - t)
    (x μ₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : Matrix (Fin d) (Fin q) ℝ) :
    ∃ R₁ : ℝ,
      (∫ ω, (v (t + h) (x + (h • μ₀ + σ₀.toEuclideanLin (Real.sqrt h • ξ ω))) - v t x) ∂P) =
        (v (t + h) (x + h • μ₀) - v t x) +
          (h / 2) * Matrix.trace (σ₀ * σ₀.transpose * hessianX v (t + h) (x + h • μ₀)) + R₁ ∧
      |R₁| ≤ (h ^ 2 / 4) * Cg * mpvConst pv * ‖σ₀‖ ^ 4 *
        ((1 + ‖x‖ ^ pv + ‖μ₀‖ ^ pv) * noiseConstCxi P ξ pv +
          ‖σ₀‖ ^ pv * noiseConstCxi P ξ pv) := by
  have : IsProbabilityMeasure P := hAssum.rdm_noise.isProb
  have hpv := hAssum.pv_nonneg; have hCg := hAssum.one_le_Cg; have hM := one_le_mpvConst pv
  let y₀ := x + h • μ₀
  let φ : Ω → ℝ := fun ω ↦ v (t + h) (x + (h • μ₀ + σ₀.toEuclideanLin (Real.sqrt h • ξ ω)))
  let A₁ : Ω → ℝ := fun ω ↦
    Real.sqrt h * ∑ i : Fin d, (σ₀.toEuclideanLin (ξ ω)) i * partialX i v (t + h) y₀
  let A₂ : Ω → ℝ := fun ω ↦ (h / 2) * ∑ i : Fin d, ∑ j : Fin d,
    (σ₀.toEuclideanLin (ξ ω)) i * (σ₀.toEuclideanLin (ξ ω)) j * hessianX v (t + h) y₀ i j
  let A₃ : Ω → ℝ := fun ω ↦ (h * Real.sqrt h / 6) * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
    (σ₀.toEuclideanLin (ξ ω)) i * (σ₀.toEuclideanLin (ξ ω)) j * (σ₀.toEuclideanLin (ξ ω)) k *
      spatialPartial i (spatialPartial j (spatialPartial k (v (t + h)))) y₀
  have ⟨hlin, hquad, hcub⟩ := rdm_noise_lin_quad_cubic hAssum.rdm_noise σ₀
  have hA₁_int : Integrable A₁ P := (integrable_finsetSum Finset.univ fun i _ ↦ by
    simpa [mul_comm] using (hlin i (partialX i v (t + h) y₀)).1).const_mul _
  have hA₁_zero : ∫ ω, A₁ ω ∂P = 0 := by
    dsimp only [A₁]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      (by simpa [mul_comm] using (hlin i (partialX i v (t + h) y₀)).1)]
    simp_rw [integral_mul_const, fun i ↦ (hlin i 1).2, zero_mul, Finset.sum_const_zero, mul_zero]
  have hA₂_int : Integrable A₂ P := (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (hquad i j).1.mul_const (hessianX v (t + h) y₀ i j)).const_mul _
  have hA₂_val : ∫ ω, A₂ ω ∂P =
      (h / 2) * Matrix.trace (σ₀ * σ₀.transpose * hessianX v (t + h) y₀) := by
    have hsum : ∫ ω, (∑ i : Fin d, ∑ j : Fin d, (σ₀.toEuclideanLin (ξ ω)) i *
        (σ₀.toEuclideanLin (ξ ω)) j * hessianX v (t + h) y₀ i j) ∂P =
        ∑ i : Fin d, ∫ ω, (∑ j : Fin d, (σ₀.toEuclideanLin (ξ ω)) i *
          (σ₀.toEuclideanLin (ξ ω)) j * hessianX v (t + h) y₀ i j) ∂P :=
      integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hquad i j).1.mul_const _
    dsimp only [A₂]; rw [integral_const_mul, hsum]; congr 1
    have hrow : ∀ i : Fin d, ∫ ω, (∑ j : Fin d, (σ₀.toEuclideanLin (ξ ω)) i *
        (σ₀.toEuclideanLin (ξ ω)) j * hessianX v (t + h) y₀ i j) ∂P =
        ∑ j : Fin d, (∑ m : Fin q, σ₀ i m * σ₀ j m) * hessianX v (t + h) y₀ i j := fun i ↦ by
      rw [integral_finsetSum Finset.univ fun j _ ↦ (hquad i j).1.mul_const _]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, (hquad i j).2]
    rw [Finset.sum_congr rfl fun i _ ↦ hrow i, trace_eq_sum_hessian]
    simp_rw [Finset.sum_mul]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
  have hA₃_int : Integrable A₃ P := (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ (hcub i j k).1.mul_const _).const_mul _
  have hA₃_zero : ∫ ω, A₃ ω ∂P = 0 := by
    dsimp only [A₃]; rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ (hcub i j k).1.mul_const _]
    have hrow : ∀ i j : Fin d, ∫ ω, (∑ k : Fin d, (σ₀.toEuclideanLin (ξ ω)) i *
        (σ₀.toEuclideanLin (ξ ω)) j * (σ₀.toEuclideanLin (ξ ω)) k *
        spatialPartial i (spatialPartial j (spatialPartial k (v (t + h)))) y₀) ∂P = 0 :=
      fun i j ↦ by
        rw [integral_finsetSum Finset.univ fun k _ ↦ (hcub i j k).1.mul_const _]
        simp_rw [integral_mul_const, fun k ↦ (hcub i j k).2, zero_mul, Finset.sum_const_zero]
    have hrow2 : ∀ i : Fin d, ∫ ω, (∑ j : Fin d, ∑ k : Fin d, (σ₀.toEuclideanLin (ξ ω)) i *
        (σ₀.toEuclideanLin (ξ ω)) j * (σ₀.toEuclideanLin (ξ ω)) k *
        spatialPartial i (spatialPartial j (spatialPartial k (v (t + h)))) y₀) ∂P = 0 := fun i ↦ by
      rw [integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ (hcub i j k).1.mul_const _]
      rw [Finset.sum_congr rfl fun j _ ↦ hrow i j, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun i _ ↦ hrow2 i, Finset.sum_const_zero, mul_zero]
  have hφ_int : Integrable φ P := hAssum.integrable_shifted_v_pointwise ht hh_pos.le hhT x μ₀ σ₀
  let R₁_int : Ω → ℝ := fun ω ↦ φ ω - (v (t + h) y₀ + A₁ ω + A₂ ω + A₃ ω)
  have hR₁_int_integrable : Integrable R₁_int P :=
    hφ_int.sub ((((integrable_const (v (t + h) y₀)).add hA₁_int).add hA₂_int).add hA₃_int)
  refine ⟨∫ ω, R₁_int ω ∂P, ?_, ?_⟩
  · have hsum_int : Integrable (fun ω ↦ v (t + h) y₀ + A₁ ω + A₂ ω + A₃ ω) P :=
      (((integrable_const (v (t + h) y₀)).add hA₁_int).add hA₂_int).add hA₃_int
    have hEsum : ∫ ω, (v (t + h) y₀ + A₁ ω + A₂ ω + A₃ ω) ∂P =
        v (t + h) y₀ + (h / 2) * Matrix.trace (σ₀ * σ₀.transpose * hessianX v (t + h) y₀) := by
      rw [integral_add (f := fun ω ↦ v (t + h) y₀ + A₁ ω + A₂ ω) (g := A₃)
          (((integrable_const (v (t + h) y₀)).add hA₁_int).add hA₂_int) hA₃_int, hA₃_zero, add_zero,
        integral_add (f := fun ω ↦ v (t + h) y₀ + A₁ ω) (g := A₂)
          ((integrable_const (v (t + h) y₀)).add hA₁_int) hA₂_int, hA₂_val,
        integral_add (f := fun _ ↦ v (t + h) y₀) (g := A₁) (integrable_const _) hA₁_int,
        hA₁_zero, add_zero, integral_const, probReal_univ, one_smul]
    have hR₁_eq : (∫ ω, R₁_int ω ∂P) = (∫ ω, φ ω ∂P) -
        (v (t + h) y₀ + (h / 2) * Matrix.trace (σ₀ * σ₀.transpose * hessianX v (t + h) y₀)) := by
      dsimp only [R₁_int]; rw [integral_sub hφ_int hsum_int, hEsum]
    rw [integral_sub hφ_int (integrable_const (v t x)), integral_const, probReal_univ, one_smul]
    dsimp only [φ] at hR₁_eq ⊢; linarith
  · have hint4 : Integrable (fun ω ↦ ‖ξ ω‖ ^ (4 : ℕ)) P := by
      simpa [Real.rpow_natCast] using hAssum.integrable_norm_noise_rpow (r := 4) (by norm_num)
        (by rw [momentOrderBarM_apply]; exact le_trans (by norm_num) (le_max_right _ 8))
    have hint4pv : Integrable (fun ω ↦ ‖ξ ω‖ ^ (4 : ℕ) * ‖ξ ω‖ ^ pv) P := by
      have heq : (fun ω ↦ ‖ξ ω‖ ^ (4 : ℕ) * ‖ξ ω‖ ^ pv) = fun ω ↦ ‖ξ ω‖ ^ ((4 : ℝ) + pv) := by
        ext ω
        rcases eq_or_lt_of_le (norm_nonneg (ξ ω)) with h0 | hpos
        · rw [← h0, zero_pow (by norm_num), zero_mul, Real.zero_rpow (by linarith)]
        · rw [← Real.rpow_natCast ‖ξ ω‖ 4, ← Real.rpow_add hpos]; norm_num
      rw [heq]
      exact hAssum.integrable_norm_noise_rpow (by linarith)
        (by rw [momentOrderBarM_apply]; linarith [le_max_left (2 * pv) 8, le_max_right (2 * pv) 8])
    let B : Ω → ℝ := fun ω ↦ (h ^ 2 / 4) * Cg * mpvConst pv * ‖σ₀‖ ^ 4 *
      ((1 + ‖x‖ ^ pv + ‖μ₀‖ ^ pv) * ‖ξ ω‖ ^ (4 : ℕ) +
        ‖σ₀‖ ^ pv * (‖ξ ω‖ ^ (4 : ℕ) * ‖ξ ω‖ ^ pv))
    have hB_int : Integrable B P :=
      ((hint4.const_mul (1 + ‖x‖ ^ pv + ‖μ₀‖ ^ pv)).add
        (hint4pv.const_mul (‖σ₀‖ ^ pv))).const_mul _
    have hmono : |∫ ω, R₁_int ω ∂P| ≤ ∫ ω, B ω ∂P := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm R₁_int).trans
        (integral_mono hR₁_int_integrable.norm hB_int fun ω ↦ ?_)
      change |R₁_int ω| ≤ B ω
      exact r1_integrand_bound hAssum ht hh_pos hh1 hhT x μ₀ σ₀ (ξ ω)
    have hB_eval : ∫ ω, B ω ∂P = (h ^ 2 / 4) * Cg * mpvConst pv * ‖σ₀‖ ^ 4 *
        ((1 + ‖x‖ ^ pv + ‖μ₀‖ ^ pv) * ∫ ω, ‖ξ ω‖ ^ (4 : ℕ) ∂P +
          ‖σ₀‖ ^ pv * ∫ ω, ‖ξ ω‖ ^ (4 : ℕ) * ‖ξ ω‖ ^ pv ∂P) := by
      dsimp only [B]
      rw [integral_const_mul, integral_add (hint4.const_mul _) (hint4pv.const_mul _),
        integral_const_mul, integral_const_mul]
    have h4le := hAssum.integral_norm_noise_pow_four_le
    have h4pvle := hAssum.integral_norm_noise_pow_four_mul_rpow_le
    refine hmono.trans (hB_eval.symm ▸ ?_); gcongr

private lemma r2_drift_bound {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Cg pμ pσ pv : ℝ}
    (hAssum : PolyGrowthAssumptions P ξ μ σ T v vHat Cg pμ pσ pv)
    {t h : ℝ} (ht : t ∈ Set.Ico 0 T) (hh_pos : 0 < h) (hh1 : h ≤ 1) (hhT : h ≤ T - t)
    (x μ₀ : EuclideanSpace ℝ (Fin d)) :
    |v (t + h) (x + h • μ₀) - v t x - (partialT v t x + inner ℝ μ₀ (gradX v t x)) * h| ≤
      h ^ 2 * (1 + ‖μ₀‖) ^ 2 * Cg * mpvConst pv * (1 + ‖x‖ ^ pv + ‖μ₀‖ ^ pv) := by
  let γ₂ : ℝ → ℝ := fun r ↦ v (t + r) (x + r • μ₀)
  let γ₂' : ℝ → ℝ := fun r ↦
    partialT v (t + r) (x + r • μ₀) + inner ℝ μ₀ (gradX v (t + r) (x + r • μ₀))
  have hγ₂_deriv : ∀ r ∈ Set.Icc 0 h, HasDerivAt γ₂ (γ₂' r) r := fun r hr ↦
    hAssum.reg_v.hasDerivAt_time_space_line ⟨by linarith [ht.1, hr.1], by linarith [hr.2]⟩ x μ₀
  have hγ₂'_cont : ContinuousOn γ₂' (Set.Icc 0 h) := fun r hr ↦ by
    have htr : t + r ∈ Set.Icc 0 T := ⟨by linarith [ht.1, hr.1], by linarith [hr.2]⟩
    have hF2 := hAssum.reg_v.joint_contDiffAt2 (t + r) htr (x + r • μ₀)
    have hev_p : ∀ᶠ p in nhds (t + r, x + r • μ₀), ContDiffAt ℝ 1 (Function.uncurry v) p :=
      (hF2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)
    let φ_line : ℝ → ℝ × EuclideanSpace ℝ (Fin d) := fun r' ↦ (t + r', x + r' • μ₀)
    have hφ_cont : Continuous φ_line := (continuous_const.add continuous_id).prodMk
      (continuous_const.add (continuous_id.smul continuous_const))
    have hev_r : ∀ᶠ r' in nhds r,
        γ₂' r' = fderiv ℝ (Function.uncurry v) (φ_line r') (1, μ₀) :=
      (hφ_cont.continuousAt.eventually hev_p).mono fun r' hr' ↦
        (fderiv_uncurry_time_space (hr'.differentiableAt one_ne_zero) μ₀).symm
    have hcont_fderiv : ContinuousAt
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (Function.uncurry v) p (1, μ₀))
        (φ_line r) :=
      (Continuous.continuousAt (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), μ₀)).continuous).comp
        (hF2.fderiv_right (m := 1) (by norm_num)).continuousAt
    exact ((hcont_fderiv.comp (hφ_cont.continuousAt (x := r))).congr
      (hev_r.mono fun _ h ↦ h.symm)).continuousWithinAt
  let R₂ : ℝ := γ₂ h - γ₂ 0 - γ₂' 0 * h
  let f₂ : ℝ → ℝ := fun r ↦ γ₂ h - γ₂ r - γ₂' r * (h - r)
  let f₂' : ℝ → ℝ := fun r ↦ -(deriv γ₂' r * (h - r))
  let g₂ : ℝ → ℝ := fun r ↦ (h - r) ^ 2
  let g₂' : ℝ → ℝ := fun r ↦ -2 * (h - r)
  have hf₂_cont : ContinuousOn f₂ (Set.Icc 0 h) :=
    (continuousOn_const.sub fun r hr ↦ (hγ₂_deriv r hr).continuousAt.continuousWithinAt).sub
      (hγ₂'_cont.mul (continuousOn_const.sub continuousOn_id))
  have hf₂' : ∀ r ∈ Set.Ioo 0 h, HasDerivAt f₂ (f₂' r) r := fun r hr ↦ by
    have htr_oo : t + r ∈ Set.Ioo 0 T := ⟨by linarith [ht.1, hr.1], by linarith [hr.2]⟩
    have hline : HasDerivAt (fun r' ↦ h - r') (-1) r := (hasDerivAt_id r).const_sub h
    have hcomb := ((hasDerivAt_const r (γ₂ h)).sub
      (hγ₂_deriv r (Set.Ioo_subset_Icc_self hr))).sub
      ((hAssum.reg_v.differentiableAt_time_space_slope htr_oo x μ₀).hasDerivAt.mul hline)
    convert hcomb using 1; dsimp only [f₂']; ring
  have hg₂' : ∀ r ∈ Set.Ioo 0 h, HasDerivAt g₂ (g₂' r) r := fun r hr ↦ by
    have hline : HasDerivAt (fun r' ↦ h - r') (-1) r := (hasDerivAt_id r).const_sub h
    convert hline.pow 2 using 1; dsimp only [g₂']; ring
  obtain ⟨c₂, hc₂, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f₂ f₂' hh_pos hf₂_cont hf₂'
    g₂ g₂' ((continuousOn_const.sub continuousOn_id).pow 2) hg₂'
  have hc₂_oo : t + c₂ ∈ Set.Ioo 0 T := ⟨by linarith [ht.1, hc₂.1], by linarith [hc₂.2]⟩
  have hR₂_eq : R₂ = (h ^ 2 / 2) * deriv γ₂' c₂ := by
    have hf0 : f₂ 0 = R₂ := by simp only [f₂, R₂, sub_zero]
    have fhh : f₂ h = 0 := by simp only [f₂, sub_self, mul_zero]
    have hg0 : g₂ 0 = h ^ 2 := by simp only [g₂, sub_zero]
    have ghh : g₂ h = 0 := by
      simp only [g₂, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [hf0, fhh, hg0, ghh] at hratio; dsimp only [f₂', g₂'] at hratio
    rcases mul_eq_zero.mp (by linarith : (h ^ 2 * deriv γ₂' c₂ - 2 * R₂) * (h - c₂) = 0) with
      hz | hne
    · linarith
    · exact absurd hne (sub_ne_zero.mpr hc₂.2.ne')
  have hderiv_bd := hAssum.reg_v.abs_deriv_time_space_slope_le hc₂_oo x μ₀
  have hsum_bd := multiDeriv_sum_shifted_drift_le hAssum ⟨hc₂_oo.1.le, hc₂_oo.2.le⟩ x
    hc₂.1.le (hc₂.2.le.trans hh1) μ₀
  have hR₂_def : R₂ =
      v (t + h) (x + h • μ₀) - v t x - (partialT v t x + inner ℝ μ₀ (gradX v t x)) * h := by
    dsimp only [R₂, γ₂, γ₂']; simp
  rw [← hR₂_def, hR₂_eq, abs_mul, abs_of_pos (by positivity : 0 < h ^ 2 / 2)]
  have h12 : (h ^ 2 / 2) * |deriv γ₂' c₂| ≤ (h ^ 2 / 2) * (2 * (1 + ‖μ₀‖) ^ 2 *
      (Cg * mpvConst pv * (1 + ‖x‖ ^ pv + ‖μ₀‖ ^ pv))) := by
    gcongr
    exact hderiv_bd.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
  exact h12.trans_eq (by ring)

private lemma r3_hessian_bound {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Cg pμ pσ pv : ℝ}
    (hAssum : PolyGrowthAssumptions P ξ μ σ T v vHat Cg pμ pσ pv)
    {t h : ℝ} (ht : t ∈ Set.Ico 0 T) (hh_pos : 0 < h) (hh1 : h ≤ 1) (hhT : h ≤ T - t)
    (x μ₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : Matrix (Fin d) (Fin q) ℝ) :
    |Matrix.trace (σ₀ * σ₀.transpose * hessianX v (t + h) (x + h • μ₀)) -
        Matrix.trace (σ₀ * σ₀.transpose * hessianX v t x)| ≤
      4 * h * ‖σ₀‖ ^ 2 * (1 + ‖μ₀‖) * Cg * mpvConst pv * (1 + ‖x‖ ^ pv + ‖μ₀‖ ^ pv) := by
  let γ₃ : ℝ → ℝ := fun r ↦ Matrix.trace (σ₀ * σ₀.transpose * hessianX v (t + r) (x + r • μ₀))
  have hγ₃_diff : ∀ r ∈ Set.Icc 0 h, DifferentiableAt ℝ γ₃ r := fun r hr ↦
    hAssum.reg_v.differentiableAt_trace_hessian_line
      ⟨by linarith [ht.1, hr.1], by linarith [hr.2]⟩ x μ₀ σ₀
  obtain ⟨c₃, hc₃, hslope₃⟩ := exists_deriv_eq_slope γ₃ hh_pos
    (fun r hr ↦ (hγ₃_diff r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hγ₃_diff r (Set.Ioo_subset_Icc_self hr)).differentiableWithinAt)
  have hc₃_oo : t + c₃ ∈ Set.Ioo 0 T := ⟨by linarith [ht.1, hc₃.1], by linarith [hc₃.2]⟩
  have hR₃_eq : γ₃ h - γ₃ 0 = h * deriv γ₃ c₃ := by
    rw [sub_zero, eq_div_iff hh_pos.ne'] at hslope₃; linarith
  have hderiv_bd := hAssum.reg_v.abs_deriv_trace_hessian_line_le hc₃_oo x μ₀ σ₀
  have hsum_bd := multiDeriv_sum_shifted_drift_le hAssum ⟨hc₃_oo.1.le, hc₃_oo.2.le⟩ x
    hc₃.1.le (hc₃.2.le.trans hh1) μ₀
  have hdiff : γ₃ h - γ₃ 0 =
      Matrix.trace (σ₀ * σ₀.transpose * hessianX v (t + h) (x + h • μ₀)) -
        Matrix.trace (σ₀ * σ₀.transpose * hessianX v t x) := by
    dsimp only [γ₃]; simp
  rw [← hdiff, hR₃_eq, abs_mul, abs_of_pos hh_pos]
  calc h * |deriv γ₃ c₃|
      ≤ h * (4 * ‖σ₀‖ ^ 2 * (1 + ‖μ₀‖) *
          (Cg * mpvConst pv * (1 + ‖x‖ ^ pv + ‖μ₀‖ ^ pv))) := by
        gcongr
        exact hderiv_bd.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
    _ = 4 * h * ‖σ₀‖ ^ 2 * (1 + ‖μ₀‖) * Cg * mpvConst pv * (1 + ‖x‖ ^ pv + ‖μ₀‖ ^ pv) := by ring

private lemma combine_r1_r2_r3_bound {d q : ℕ} (hd : 1 ≤ d)
    {h Cg pμ pσ pv Cxi M xnorm μnorm σnorm R₁ R₂ R₃ : ℝ}
    (hh_pos : 0 < h) (hCg : 1 ≤ Cg) (hpμ : 0 ≤ pμ) (hpσ : 0 ≤ pσ) (hpv : 0 ≤ pv)
    (hCxi : 1 ≤ Cxi) (hM : 1 ≤ M) (hx : 0 ≤ xnorm) (hμ : 0 ≤ μnorm) (hσ : 0 ≤ σnorm)
    (hμ1 : 1 + μnorm ≤
      2 * (1 + ((q : ℝ) + (d : ℝ)) * Cg ^ max 2 pv) * (1 + xnorm ^ (pμ * max 1 pv)))
    (hμpv : μnorm ^ pv ≤
      2 * (1 + ((q : ℝ) + (d : ℝ)) * Cg ^ max 2 pv) * M * (1 + xnorm ^ (pμ * max 1 pv)))
    (hσ2 : σnorm ^ 2 ≤
      4 * (1 + ((q : ℝ) + (d : ℝ)) * Cg ^ max 2 pv) * (1 + xnorm ^ (pσ * max 2 pv)))
    (hσpv : σnorm ^ pv ≤
      2 * (1 + ((q : ℝ) + (d : ℝ)) * Cg ^ max 2 pv) * M * (1 + xnorm ^ (pσ * max 2 pv)))
    (hR₁ : |R₁| ≤ (h ^ 2 / 4) * Cg * M * σnorm ^ 4 *
      ((1 + xnorm ^ pv + μnorm ^ pv) * Cxi + σnorm ^ pv * Cxi))
    (hR₂ : |R₂| ≤ h ^ 2 * (1 + μnorm) ^ 2 * Cg * M * (1 + xnorm ^ pv + μnorm ^ pv))
    (hR₃ : |R₃| ≤ 4 * h * σnorm ^ 2 * (1 + μnorm) * Cg * M * (1 + xnorm ^ pv + μnorm ^ pv)) :
    |R₁ / h + R₂ / h + (1 / 2 : ℝ) * R₃| ≤
      6 * (2 : ℝ) ^ 7 * Real.sqrt (d : ℝ) * Cg * Cxi ^ 2 * M ^ 7 *
        (1 + ((q : ℝ) + (d : ℝ)) * Cg ^ max 2 pv) ^ 6 * h *
        (1 + xnorm ^ growthExponentBarP pv pμ pσ) := by
  let K := 1 + ((q : ℝ) + (d : ℝ)) * Cg ^ max 2 pv
  let barP := growthExponentBarP pv pμ pσ
  let Px := 1 + xnorm ^ pv
  let Pμ := 1 + xnorm ^ (pμ * max 1 pv)
  let Pσ := 1 + xnorm ^ (pσ * max 2 pv)
  have hbarP_eq : barP = pv + 3 * (pμ * max 1 pv) + 3 * (pσ * max 2 pv) := by
    simp only [barP, growthExponentBarP_apply]; ring
  change 1 + μnorm ≤ 2 * K * Pμ at hμ1
  change μnorm ^ pv ≤ 2 * K * M * Pμ at hμpv
  change σnorm ^ 2 ≤ 4 * K * Pσ at hσ2
  change σnorm ^ pv ≤ 2 * K * M * Pσ at hσpv
  have hK1 : 1 ≤ K := by
    dsimp only [K]; linarith [show (0 : ℝ) ≤ ((q : ℝ) + d) * Cg ^ max 2 pv by positivity]
  have hPxx_nn : 0 ≤ 1 + xnorm ^ barP := by positivity
  have hpμ1 : 0 ≤ pμ * max 1 pv := mul_nonneg hpμ (le_trans zero_le_one (le_max_left 1 pv))
  have hpσ2 : 0 ≤ pσ * max 2 pv := mul_nonneg hpσ (le_trans (by norm_num) (le_max_left 2 pv))
  have hP_bd := fun {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (habc : a + b + c ≤ barP) ↦ one_add_rpow_three_mul_le hx ha hb hc barP habc
  have hPx_le : Px ≤ K * M * Px :=
    le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hK1 hM)
  have hCxi2 : 1 ≤ Cxi ^ 2 := one_le_pow₀ hCxi
  have hR₁_h : |R₁ / h| ≤ 160 * h * Cg * M ^ 2 * Cxi ^ 2 * K ^ 3 * (1 + xnorm ^ barP) := by
    rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
    have hσ4 : σnorm ^ 4 ≤ 16 * K ^ 2 * Pσ ^ 2 := by
      rw [show σnorm ^ 4 = (σnorm ^ 2) ^ 2 by ring]
      exact (pow_le_pow_left₀ (sq_nonneg _) hσ2 2).trans_eq (by ring)
    have hsub : Px + μnorm ^ pv + σnorm ^ pv ≤ K * M * (Px + 2 * Pμ + 2 * Pσ) := by
      linarith [hPx_le, hμpv, hσpv]
    calc |R₁| ≤ (h ^ 2 / 4) * Cg * M * 1 * σnorm ^ 4 * (Cxi * (Px + μnorm ^ pv + σnorm ^ pv)) :=
          hR₁.trans_eq (by dsimp only [Px]; ring)
      _ ≤ (h ^ 2 / 4) * Cg * M * Cxi * (16 * K ^ 2 * Pσ ^ 2) *
            (Cxi * (K * M * (Px + 2 * Pμ + 2 * Pσ))) := by gcongr
      _ = 4 * h * Cg * M ^ 2 * Cxi ^ 2 * K ^ 3 *
            (Pσ * Pσ * Px + 2 * (Pσ * Pσ * Pμ) + 2 * (Pσ * Pσ * Pσ)) * h := by ring
      _ ≤ 4 * h * Cg * M ^ 2 * Cxi ^ 2 * K ^ 3 * (40 * (1 + xnorm ^ barP)) * h := by
          gcongr; linarith [hP_bd hpσ2 hpσ2 hpv (by rw [hbarP_eq]; linarith),
            hP_bd hpσ2 hpσ2 hpμ1 (by rw [hbarP_eq]; linarith),
            hP_bd hpσ2 hpσ2 hpσ2 (by rw [hbarP_eq]; linarith)]
      _ = 160 * h * Cg * M ^ 2 * Cxi ^ 2 * K ^ 3 * (1 + xnorm ^ barP) * h := by ring
  have hsub2 : Px + μnorm ^ pv ≤ K * M * (Px + 2 * Pμ) := by linarith [hPx_le, hμpv]
  have hR₂_h : |R₂ / h| ≤ 96 * h * Cg * M ^ 2 * Cxi ^ 2 * K ^ 3 * (1 + xnorm ^ barP) := by
    rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
    have hμsq : (1 + μnorm) ^ 2 ≤ 4 * K ^ 2 * Pμ ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hμ1 2).trans_eq (by ring)
    calc |R₂| ≤ h ^ 2 * (1 + μnorm) ^ 2 * Cg * M * (Px + μnorm ^ pv) := hR₂
      _ ≤ h ^ 2 * (4 * K ^ 2 * Pμ ^ 2) * Cg * M * (K * M * (Px + 2 * Pμ)) := by gcongr
      _ = 4 * h * Cg * M ^ 2 * 1 * K ^ 3 * (Pμ * Pμ * Px + 2 * (Pμ * Pμ * Pμ)) * h := by ring
      _ ≤ 4 * h * Cg * M ^ 2 * Cxi ^ 2 * K ^ 3 * (24 * (1 + xnorm ^ barP)) * h := by
          gcongr; linarith [hP_bd hpμ1 hpμ1 hpv (by rw [hbarP_eq]; linarith),
            hP_bd hpμ1 hpμ1 hpμ1 (by rw [hbarP_eq]; linarith)]
      _ = 96 * h * Cg * M ^ 2 * Cxi ^ 2 * K ^ 3 * (1 + xnorm ^ barP) * h := by ring
  have hR₃_h : |(1 / 2 : ℝ) * R₃| ≤
      384 * h * Cg * M ^ 2 * Cxi ^ 2 * K ^ 3 * (1 + xnorm ^ barP) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |R₃| ≤ (1 / 2 : ℝ) * (4 * h * σnorm ^ 2 * (1 + μnorm) * Cg * M *
            (Px + μnorm ^ pv)) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (4 * h * (4 * K * Pσ) * (2 * K * Pμ) * Cg * M *
            (K * M * (Px + 2 * Pμ))) := by gcongr
      _ = 16 * h * Cg * M ^ 2 * 1 * K ^ 3 * (Pσ * Pμ * Px + 2 * (Pσ * Pμ * Pμ)) := by ring
      _ ≤ 16 * h * Cg * M ^ 2 * Cxi ^ 2 * K ^ 3 * (24 * (1 + xnorm ^ barP)) := by
          gcongr; linarith [hP_bd hpσ2 hpμ1 hpv (by rw [hbarP_eq]; linarith),
            hP_bd hpσ2 hpμ1 hpμ1 (by rw [hbarP_eq]; linarith)]
      _ = 384 * h * Cg * M ^ 2 * Cxi ^ 2 * K ^ 3 * (1 + xnorm ^ barP) := by ring
  have hd_sqrt : 1 ≤ Real.sqrt (d : ℝ) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    simpa using Real.sqrt_le_sqrt hd1
  have hpow : M ^ 2 * K ^ 3 ≤ M ^ 7 * K ^ 6 := mul_le_mul
    (pow_le_pow_right₀ hM (by norm_num)) (pow_le_pow_right₀ hK1 (by norm_num))
    (by positivity) (by positivity)
  have h640_le : 640 * h * Cg * M ^ 2 * Cxi ^ 2 * K ^ 3 * (1 + xnorm ^ barP) ≤
      768 * h * (1 * Cg * M ^ 7 * Cxi ^ 2 * K ^ 6 * (1 + xnorm ^ barP)) := by
    calc 640 * h * Cg * M ^ 2 * Cxi ^ 2 * K ^ 3 * (1 + xnorm ^ barP)
        = 640 * (h * Cg * Cxi ^ 2 * (1 + xnorm ^ barP)) * (M ^ 2 * K ^ 3) := by ring
      _ ≤ 768 * (h * Cg * Cxi ^ 2 * (1 + xnorm ^ barP)) * (M ^ 7 * K ^ 6) := by gcongr; norm_num
      _ = 768 * h * (1 * Cg * M ^ 7 * Cxi ^ 2 * K ^ 6 * (1 + xnorm ^ barP)) := by ring
  calc |R₁ / h + R₂ / h + (1 / 2 : ℝ) * R₃|
      ≤ |R₁ / h| + |R₂ / h| + |(1 / 2 : ℝ) * R₃| := by
        linarith [abs_add_le (R₁ / h + R₂ / h) ((1 / 2 : ℝ) * R₃), abs_add_le (R₁ / h) (R₂ / h)]
    _ ≤ 640 * h * Cg * M ^ 2 * Cxi ^ 2 * K ^ 3 * (1 + xnorm ^ barP) := by linarith
    _ ≤ 768 * h * (Real.sqrt (d : ℝ) * Cg * M ^ 7 * Cxi ^ 2 * K ^ 6 * (1 + xnorm ^ barP)) :=
        h640_le.trans (by gcongr)
    _ = 6 * (2 : ℝ) ^ 7 * Real.sqrt (d : ℝ) * Cg * Cxi ^ 2 * M ^ 7 * K ^ 6 * h *
          (1 + xnorm ^ barP) := by ring

private lemma generalizedRdmOp_sub_generalizedOp_le_pointwise
    {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Cg pμ pσ pv : ℝ}
    (hAssum : PolyGrowthAssumptions P ξ μ σ T v vHat Cg pμ pσ pv)
    {t h : ℝ} (ht : t ∈ Set.Ico 0 T) (hh_pos : 0 < h) (hh1 : h ≤ 1) (hhT : h ≤ T - t)
    (x μ₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : Matrix (Fin d) (Fin q) ℝ)
    (hμ₀ : ‖μ₀‖ ≤ Cg * (1 + ‖x‖ ^ pμ)) (hσ₀ : ‖σ₀‖ ≤ Cg * (1 + ‖x‖ ^ pσ)) :
    |(1 / h) * ∫ ω, (v (t + h) (x + (h • μ₀ + σ₀.toEuclideanLin (Real.sqrt h • ξ ω))) - v t x) ∂P -
        (partialT v t x + inner ℝ μ₀ (gradX v t x) +
          (1 / 2 : ℝ) * Matrix.trace (σ₀ * σ₀.transpose * hessianX v t x))| ≤
      localTruncConst d q P ξ Cg pv * h * (1 + ‖x‖ ^ growthExponentBarP pv pμ pσ) := by
  obtain ⟨R₁, hR₁_split, hR₁_bd⟩ := r1_expectation_bound hAssum ht hh_pos hh1 hhT x μ₀ σ₀
  let R₂ := v (t + h) (x + h • μ₀) - v t x - (partialT v t x + inner ℝ μ₀ (gradX v t x)) * h
  let R₃ := Matrix.trace (σ₀ * σ₀.transpose * hessianX v (t + h) (x + h • μ₀)) -
    Matrix.trace (σ₀ * σ₀.transpose * hessianX v t x)
  have hR₂_bd := r2_drift_bound hAssum ht hh_pos hh1 hhT x μ₀
  have hR₃_bd := r3_hessian_bound hAssum ht hh_pos hh1 hhT x μ₀ σ₀
  have hdecomp : (1 / h) * ∫ ω,
        (v (t + h) (x + (h • μ₀ + σ₀.toEuclideanLin (Real.sqrt h • ξ ω))) - v t x) ∂P -
      (partialT v t x + inner ℝ μ₀ (gradX v t x) +
        (1 / 2 : ℝ) * Matrix.trace (σ₀ * σ₀.transpose * hessianX v t x)) =
      R₁ / h + R₂ / h + (1 / 2 : ℝ) * R₃ := by
    rw [hR₁_split]; dsimp only [R₂, R₃]; field_simp [hh_pos.ne']; ring
  have ⟨hμ1, hμpv, hσ2, hσpv⟩ := poly_growth_K_bounds (q := q) hd hAssum.one_le_Cg
    hAssum.pμ_nonneg hAssum.pσ_nonneg hAssum.pv_nonneg (norm_nonneg x)
    (norm_nonneg μ₀) (norm_nonneg σ₀) hμ₀ hσ₀
  rw [hdecomp, localTruncConst_def]
  exact combine_r1_r2_r3_bound hd hh_pos hAssum.one_le_Cg hAssum.pμ_nonneg hAssum.pσ_nonneg
    hAssum.pv_nonneg (one_le_noiseConstCxi P ξ pv) (one_le_mpvConst pv) (norm_nonneg x)
    (norm_nonneg μ₀) (norm_nonneg σ₀) hμ1 hμpv hσ2 hσpv hR₁_bd hR₂_bd hR₃_bd

end LocalTruncBounds

/-! ### Theorem 1 (`thm_pre_consist`) and Corollary 2 (`coro_consist`) -/

section MainLocalTrunc

/-- **Theorem 1** (`thm_pre_consist`, `≤`-step-size variant): local truncation error bound for the
frozen-coefficient random difference operator `\hat{\mathcal{D}}_h v - \hat{\mathcal{D}} v` when
`0 < h ≤ min 1 (T - t)`. -/
theorem generalizedRdmOp_sub_generalizedOp_le_of_le
    {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Cg pμ pσ pv : ℝ}
    (hAssum : PolyGrowthAssumptions P ξ μ σ T v vHat Cg pμ pσ pv)
    {t h : ℝ} (ht : t ∈ Set.Ico 0 T) (hh_pos : 0 < h) (hh_le : h ≤ min 1 (T - t))
    (x : EuclideanSpace ℝ (Fin d)) :
    |generalizedRdmOp P ξ μ σ vHat v h t x - generalizedOp μ σ vHat v t x| ≤
      localTruncConst d q P ξ Cg pv * h * (1 + ‖x‖ ^ growthExponentBarP pv pμ pσ) := by
  have hh1 : h ≤ 1 := hh_le.trans (min_le_left _ _)
  have hhT : h ≤ T - t := hh_le.trans (min_le_right _ _)
  have ht_mem : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.le⟩
  have hμ₀ : ‖μ t x (vHat t x)‖ ≤ Cg * (1 + ‖x‖ ^ pμ) := by
    have h0 : 0 ≤ ‖μ t x (v t x)‖ := norm_nonneg _; linarith [hAssum.growth_μ t ht_mem x]
  have hσ₀ : ‖σ t x (vHat t x)‖ ≤ Cg * (1 + ‖x‖ ^ pσ) := by
    have h0 : 0 ≤ ‖σ t x (v t x)‖ := norm_nonneg _; linarith [hAssum.growth_σ t ht_mem x]
  simpa only [generalizedRdmOp_apply, generalizedOp_apply, rdmShift_apply] using
    generalizedRdmOp_sub_generalizedOp_le_pointwise hd hAssum ht hh_pos hh1 hhT x
      (μ t x (vHat t x)) (σ t x (vHat t x)) hμ₀ hσ₀

/-- **Theorem 1**: first-order local truncation error bound
`|\hat{\mathcal{D}}_h v(t, x) - \hat{\mathcal{D}} v(t, x)| ≤ C_{\mathrm{loc}} h (1 + |x|^{\bar{p}})`
for `0 < h < min 1 (T - t)`. -/
theorem generalizedRdmOp_sub_generalizedOp_le
    {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Cg pμ pσ pv : ℝ}
    (hAssum : PolyGrowthAssumptions P ξ μ σ T v vHat Cg pμ pσ pv)
    {t h : ℝ} (ht : t ∈ Set.Ico 0 T) (hh_pos : 0 < h) (hh_lt : h < min 1 (T - t))
    (x : EuclideanSpace ℝ (Fin d)) :
    |generalizedRdmOp P ξ μ σ vHat v h t x - generalizedOp μ σ vHat v t x| ≤
      localTruncConst d q P ξ Cg pv * h * (1 + ‖x‖ ^ growthExponentBarP pv pμ pσ) :=
  generalizedRdmOp_sub_generalizedOp_le_of_le hd hAssum ht hh_pos hh_lt.le x

/-- **Corollary 2** (`coro_consist`, `≤`-step-size variant): local truncation error bound for
`\mathcal{D}_h v - \mathcal{D} v` when `0 < h ≤ min 1 (T - t)`. -/
theorem rdmOp_sub_quasilinearOp_le_of_le
    {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Cg pμ pσ pv : ℝ}
    (hAssum : PolyGrowthAssumptions P ξ μ σ T v vHat Cg pμ pσ pv)
    {t h : ℝ} (ht : t ∈ Set.Ico 0 T) (hh_pos : 0 < h) (hh_le : h ≤ min 1 (T - t))
    (x : EuclideanSpace ℝ (Fin d)) :
    |rdmOp P ξ μ σ v h t x - quasilinearOp μ σ v t x| ≤
      localTruncConst d q P ξ Cg pv * h * (1 + ‖x‖ ^ growthExponentBarP pv pμ pσ) := by
  have hh1 : h ≤ 1 := hh_le.trans (min_le_left _ _)
  have hhT : h ≤ T - t := hh_le.trans (min_le_right _ _)
  have ht_mem : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.le⟩
  have hμ₀ : ‖μ t x (v t x)‖ ≤ Cg * (1 + ‖x‖ ^ pμ) := by
    have h0 : 0 ≤ ‖μ t x (vHat t x)‖ := norm_nonneg _; linarith [hAssum.growth_μ t ht_mem x]
  have hσ₀ : ‖σ t x (v t x)‖ ≤ Cg * (1 + ‖x‖ ^ pσ) := by
    have h0 : 0 ≤ ‖σ t x (vHat t x)‖ := norm_nonneg _; linarith [hAssum.growth_σ t ht_mem x]
  simpa only [rdmOp_apply, quasilinearOp_apply, rdmShift_apply] using
    generalizedRdmOp_sub_generalizedOp_le_pointwise hd hAssum ht hh_pos hh1 hhT x
      (μ t x (v t x)) (σ t x (v t x)) hμ₀ hσ₀

/-- **Corollary 2**: first-order consistency
`|\mathcal{D}_h v(t, x) - \mathcal{D} v(t, x)| ≤ C_{\mathrm{loc}} h (1 + |x|^{\bar{p}})`
for `0 < h < min 1 (T - t)`. -/
theorem rdmOp_sub_quasilinearOp_le
    {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Cg pμ pσ pv : ℝ}
    (hAssum : PolyGrowthAssumptions P ξ μ σ T v vHat Cg pμ pσ pv)
    {t h : ℝ} (ht : t ∈ Set.Ico 0 T) (hh_pos : 0 < h) (hh_lt : h < min 1 (T - t))
    (x : EuclideanSpace ℝ (Fin d)) :
    |rdmOp P ξ μ σ v h t x - quasilinearOp μ σ v t x| ≤
      localTruncConst d q P ξ Cg pv * h * (1 + ‖x‖ ^ growthExponentBarP pv pμ pσ) :=
  rdmOp_sub_quasilinearOp_le_of_le hd hAssum ht hh_pos hh_lt.le x

end MainLocalTrunc

/-! ### Discrepancy 1: Counterexamples on Literal `literalMultiIndexSet24` -/

section LiteralMultiIndexErrata

/-- Literal polynomial-growth assumptions using `literalMultiIndexSet24 d`
(`manuscript_r1.tex:1513`), omitting pure spatial (`α₀ = 0`) and pure temporal (`∑ᵢ αᵢ = 0`)
multi-indices. -/
structure LiteralPolyGrowthAssumptions {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (P : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (T : ℝ) (v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (Cg pμ pσ pv : ℝ) : Prop where
  /-- Regularity `v ∈ C^{2,4}` on `[0, T] × ℝ^d`. -/
  reg_v : IsC24On T v
  /-- Borel measurability of the approximator `\hat{v}` on `ℝ × ℝ^d`. -/
  measurable_vHat : Measurable (Function.uncurry vHat)
  /-- Growth constant bound `C_{\mathrm{g}} ≥ 1`. -/
  one_le_Cg : 1 ≤ Cg
  /-- Nonnegativity of `p_μ`. -/
  pμ_nonneg : 0 ≤ pμ
  /-- Nonnegativity of `p_σ`. -/
  pσ_nonneg : 0 ≤ pσ
  /-- Nonnegativity of `p_v`. -/
  pv_nonneg : 0 ≤ pv
  /-- Polynomial growth of `μ` along `v` and `\hat{v}`. -/
  growth_μ : ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
    ‖μ t x (v t x)‖ + ‖μ t x (vHat t x)‖ ≤ Cg * (1 + ‖x‖ ^ pμ)
  /-- Polynomial growth of `σ` along `v` and `\hat{v}`. -/
  growth_σ : ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
    ‖σ t x (v t x)‖ + ‖σ t x (vHat t x)‖ ≤ Cg * (1 + ‖x‖ ^ pσ)
  /-- Polynomial growth summed only over the literal source set `literalMultiIndexSet24 d`. -/
  growth_deriv_v : ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
    ∑ α ∈ literalMultiIndexSet24 d, |multiDeriv α v t x| ≤ Cg * (1 + ‖x‖ ^ pv)
  /-- Basic RDM moment conditions Eq. (7) on `ξ`. -/
  rdm_noise : IsRdmNoise P ξ
  /-- Finite componentwise moments of order `\bar{m} = \max(2 p_v, 8)`. -/
  integrable_barM : ∀ i : Fin q,
    Integrable (fun ω ↦ |ξ ω i| ^ momentOrderBarM pv) P

private lemma measurePreserving_coord0_stdGaussian :
    MeasurePreserving (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) (gaussianReal 0 1) := by
  have hm1 : Measurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hm2 : Measurable (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable
  refine ⟨hm1, ?_⟩
  rw [← map_pi_eq_stdGaussian (ι := Fin 1), Measure.map_map hm1 hm2]
  exact (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq

private lemma integrable_abs_rpow_gaussianReal_one (m : ℝ) (hm : 0 ≤ m) :
    Integrable (fun x : ℝ ↦ |x| ^ m) (gaussianReal 0 1) := by
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hm] using
    (memLp_id_gaussianReal' (μ := 0) (v := 1) (ENNReal.ofReal m)
      ENNReal.ofReal_ne_top).integrable_norm_rpow'

private lemma integrable_pow_gaussianReal_one (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal 0 1) := by
  have habs : Integrable (fun x : ℝ ↦ |x| ^ n) (gaussianReal 0 1) := by
    simpa [Real.rpow_natCast] using integrable_abs_rpow_gaussianReal_one (n : ℝ) (Nat.cast_nonneg n)
  exact habs.mono' (continuous_pow n).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])

private lemma integral_sq_gaussianReal_one : ∫ y, y ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
  simpa using hv

private lemma integral_odd_pow_gaussianReal_one (k : ℕ) :
    ∫ y, y ^ (2 * k + 1) ∂gaussianReal 0 1 = 0 := by
  have hneg : (gaussianReal 0 1).map (fun y : ℝ ↦ -y) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hsymm : ∫ y, y ^ (2 * k + 1) ∂gaussianReal 0 1 =
      -(∫ y, y ^ (2 * k + 1) ∂gaussianReal 0 1) := by
    conv_lhs => rw [← hneg]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp_rw [show ∀ y : ℝ, (-y) ^ (2 * k + 1) = -(y ^ (2 * k + 1)) from fun y ↦
      (Odd.neg_pow ⟨k, rfl⟩ y), integral_neg]
  linarith

private lemma isRdmNoise_stdGaussian_one :
    IsRdmNoise (stdGaussian (EuclideanSpace ℝ (Fin 1))) id := by
  have hmp := measurePreserving_coord0_stdGaussian
  have hpull : ∀ {n : ℕ}, Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0) ^ n)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) := fun {n} ↦
    (integrable_map_measure (continuous_pow n).measurable.aestronglyMeasurable
      hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ integrable_pow_gaussianReal_one n)
  have heval : ∀ {g : ℝ → ℝ}, Measurable g →
      ∫ z : EuclideanSpace ℝ (Fin 1), g (z 0) ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) =
        ∫ x, g x ∂gaussianReal 0 1 := fun hg ↦
    (integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans
      (by rw [hmp.map_eq])
  refine ⟨inferInstance, measurable_id,
    fun i ↦ by rw [Fin.eq_zero i]; simpa using hpull (n := 1),
    fun i ↦ by rw [Fin.eq_zero i]; exact (heval measurable_id).trans integral_id_gaussianReal,
    fun i j ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]; simpa [id_eq, sq] using hpull (n := 2),
    fun i j ↦ by
      rw [Fin.eq_zero i, Fin.eq_zero j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by simp [sq])).trans
        ((heval (measurable_id.pow_const 2)).trans integral_sq_gaussianReal_one),
    fun i j k ↦ by
      rw [Fin.eq_zero i, Fin.eq_zero j, Fin.eq_zero k]
      simpa [id_eq, pow_succ, mul_assoc] using hpull (n := 3),
    fun i j k ↦ by
      rw [Fin.eq_zero i, Fin.eq_zero j, Fin.eq_zero k]
      exact (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by simp; ring)).trans
        ((heval (measurable_id.pow_const 3)).trans (integral_odd_pow_gaussianReal_one 1)),
    fun i j k l ↦ by
      rw [Fin.eq_zero i, Fin.eq_zero j, Fin.eq_zero k, Fin.eq_zero l]
      have hq : (fun ω : EuclideanSpace ℝ (Fin 1) ↦ |id ω 0 * id ω 0 * id ω 0 * id ω 0|) =
          fun z ↦ |z 0| ^ (4 : ℕ) := by
        ext z; rw [id_eq, abs_mul, abs_mul, abs_mul]; ring
      have habs4 : Integrable (fun x : ℝ ↦ |x| ^ (4 : ℕ)) (gaussianReal 0 1) := by
        simpa [Real.rpow_natCast] using integrable_abs_rpow_gaussianReal_one 4 (by norm_num)
      rw [hq]
      exact (integrable_map_measure (continuous_abs.pow 4).measurable.aestronglyMeasurable
        hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ habs4)⟩

/-- **Discrepancy 1 (spatial counterexample)**: omitting pure spatial multi-indices (`α₀ = 0`)
from `literalMultiIndexSet24` allows `v(t, x) = (x 0)^5` (`μ = 0, σ = 1`) to satisfy
`LiteralPolyGrowthAssumptions` with `Cg = 2, pμ = pσ = pv = 0` while violating `Theorem 1` at
large `x 0`. -/
theorem not_thm_pre_consist_of_literalMultiIndexSet24_spatial :
    let P := stdGaussian (EuclideanSpace ℝ (Fin 1))
    let μ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
    let σ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
    let v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (x 0) ^ 5
    LiteralPolyGrowthAssumptions P id μ σ 1 v v 2 0 0 0 ∧
      ∃ (t h : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
        t ∈ Set.Ico 0 1 ∧ 0 < h ∧ h < min 1 (1 - t) ∧
        localTruncConst 1 1 P id 2 0 * h * (1 + ‖x‖ ^ growthExponentBarP 0 0 0) <
          |generalizedRdmOp P id μ σ v v h t x - generalizedOp μ σ v v t x| := by
  intro P μ σ v
  have hmp := measurePreserving_coord0_stdGaussian
  have hint_abs8 : Integrable (fun x : ℝ ↦ |x| ^ (8 : ℕ)) (gaussianReal 0 1) := by
    simpa [Real.rpow_natCast] using integrable_abs_rpow_gaussianReal_one 8 (by norm_num)
  have hL : LiteralPolyGrowthAssumptions P id μ σ 1 v v 2 0 0 0 := by
    refine ⟨IsC24On.of_contDiff 1 ?_, ?_, by norm_num, le_rfl, le_rfl, le_rfl,
      fun _ _ _ ↦ by simp [μ], fun _ _ _ ↦ ?_, fun t _ x ↦ ?_,
      isRdmNoise_stdGaussian_one, fun i ↦ ?_⟩
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd).pow 5)
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp
        measurable_snd).pow_const 5
    · have hσ1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 :=
        (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [frobenius_norm_sq]; simp)
      simp [σ, hσ1]
    · have hzero : ∀ α ∈ literalMultiIndexSet24 1, multiDeriv α v t x = 0 := fun α hα ↦ by
        rw [mem_literalMultiIndexSet24_iff] at hα
        rw [multiDeriv_apply, show (fun s : ℝ ↦ iteratedSpatialPartial α.2 (v s) x) =
            fun _ ↦ iteratedSpatialPartial α.2 (v 0) x from rfl]
        rcases hα.1 with h1 | h1 <;> simp [h1, iteratedDeriv_succ]
      rw [Finset.sum_eq_zero fun α hα ↦ by rw [hzero α hα, abs_zero], Real.rpow_zero]; norm_num
    · rw [Fin.eq_zero i, momentOrderBarM_apply]; norm_num
      exact (integrable_map_measure (continuous_abs.pow 8).measurable.aestronglyMeasurable
        hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ hint_abs8)
  refine ⟨hL, ?_⟩
  set C := localTruncConst 1 1 P id 2 0; set r := C + 1
  have hC_nn : 0 ≤ C := by
    have hM0 : 0 ≤ mpvConst 0 := by linarith [one_le_mpvConst 0]
    dsimp only [C]; rw [localTruncConst_def]; positivity
  have hr_pos : 0 < r := by linarith
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ r
  refine ⟨0, 1 / 2, x, ⟨le_rfl, zero_lt_one⟩, by norm_num, by norm_num, ?_⟩
  have hpop : generalizedOp μ σ v v 0 x = 10 * r ^ 3 := by
    let L₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    have hpt : partialT v 0 x = 0 := by rw [partialT_apply]; exact deriv_const _ _
    have h1 : ∀ y : EuclideanSpace ℝ (Fin 1), spatialPartial 0 (v 0) y = 5 * (y 0) ^ 4 :=
      fun y ↦ by
        have hv0 : v 0 = fun z ↦ (L₀ z) ^ 5 := rfl
        rw [spatialPartial_apply, hv0, (L₀.hasFDerivAt.pow 5).fderiv]; simp [L₀]
    have h2 : hessianX v 0 x 0 0 = 20 * r ^ 3 := by
      rw [hessianX_apply, spatialPartial_apply, show spatialPartial 0 (v 0) =
          fun y : EuclideanSpace ℝ (Fin 1) ↦ 5 * (L₀ y) ^ 4 from funext h1]
      rw [((L₀.hasFDerivAt.pow 4).const_mul 5).fderiv]; simp [L₀, x]; ring
    rw [generalizedOp_apply, hpt, zero_add]
    simp only [μ, σ, inner_zero_left, Matrix.one_mul, Matrix.transpose_one,
      Matrix.trace_fin_one, h2]; ring
  have hm4 : 1 ≤ ∫ y, y ^ 4 ∂gaussianReal 0 1 := by
    have hint := integrable_pow_gaussianReal_one
    have hnn : 0 ≤ ∫ y, (y ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 := integral_nonneg fun _ ↦ sq_nonneg _
    have h42 : Integrable (fun y : ℝ ↦ y ^ 4 - 2 * y ^ 2) (gaussianReal 0 1) :=
      (hint 4).sub ((hint 2).const_mul 2)
    have heq : ∫ y, (y ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 =
        (∫ y, y ^ 4 ∂gaussianReal 0 1) - 2 * (∫ y, y ^ 2 ∂gaussianReal 0 1) + 1 := by
      rw [show (fun y : ℝ ↦ (y ^ 2 - 1) ^ 2) = fun y ↦ (y ^ 4 - 2 * y ^ 2) + 1 by ext y; ring,
        integral_add h42 (integrable_const 1),
        integral_sub (hint 4) ((hint 2).const_mul 2), integral_const_mul, integral_const,
        probReal_univ, one_smul]
    linarith [integral_sq_gaussianReal_one]
  have hrdm : generalizedRdmOp P id μ σ v v (1 / 2) 0 x =
      10 * r ^ 3 + (5 / 2) * r * (∫ y, y ^ 4 ∂gaussianReal 0 1) := by
    rw [generalizedRdmOp_apply]
    have hcoord : ∀ z : EuclideanSpace ℝ (Fin 1),
        (v (0 + 1 / 2) (x + rdmShift μ σ v (1 / 2) 0 x z) - v 0 x) =
          5 * r ^ 4 * Real.sqrt (1 / 2) * z 0 + 5 * r ^ 3 * (z 0) ^ 2 +
          5 * r ^ 2 * Real.sqrt (1 / 2) * (z 0) ^ 3 + (5 / 4) * r * (z 0) ^ 4 +
          (1 / 4) * Real.sqrt (1 / 2) * (z 0) ^ 5 := fun z ↦ by
      simp only [v, rdmShift_apply, μ, σ, smul_zero, zero_add, PiLp.add_apply,
        toEuclideanLin_coord, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton, Matrix.one_apply_eq, PiLp.smul_apply, smul_eq_mul, one_mul, x]
      have hsq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      have h3 : Real.sqrt (1 / 2) ^ 3 = (1 / 2) * Real.sqrt (1 / 2) := by rw [pow_succ, hsq]
      have h4 : Real.sqrt (1 / 2) ^ 4 = 1 / 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]; norm_num
      have h5 : Real.sqrt (1 / 2) ^ 5 = (1 / 4) * Real.sqrt (1 / 2) := by rw [pow_succ, h4]
      ring_nf; rw [hsq, h3, h4, h5]; ring
    simp_rw [id_eq, hcoord]
    have hm_poly : Measurable fun y : ℝ ↦ 5 * r ^ 4 * Real.sqrt (1 / 2) * y + 5 * r ^ 3 * y ^ 2 +
        5 * r ^ 2 * Real.sqrt (1 / 2) * y ^ 3 + (5 / 4) * r * y ^ 4 +
        (1 / 4) * Real.sqrt (1 / 2) * y ^ 5 := by fun_prop
    rw [(integral_map hmp.measurable.aemeasurable hm_poly.aestronglyMeasurable).symm.trans
      (by rw [hmp.map_eq])]
    have hint := integrable_pow_gaussianReal_one
    have h1 : Integrable (fun y : ℝ ↦ 5 * r ^ 4 * Real.sqrt (1 / 2) * y) (gaussianReal 0 1) := by
      simpa using (hint 1).const_mul (5 * r ^ 4 * Real.sqrt (1 / 2))
    have h2 : Integrable (fun y : ℝ ↦ 5 * r ^ 3 * y ^ 2) (gaussianReal 0 1) :=
      (hint 2).const_mul _
    have h3 : Integrable (fun y : ℝ ↦ 5 * r ^ 2 * Real.sqrt (1 / 2) * y ^ 3) (gaussianReal 0 1) :=
      (hint 3).const_mul _
    have h4 : Integrable (fun y : ℝ ↦ (5 / 4) * r * y ^ 4) (gaussianReal 0 1) :=
      (hint 4).const_mul _
    have h5 : Integrable (fun y : ℝ ↦ (1 / 4) * Real.sqrt (1 / 2) * y ^ 5) (gaussianReal 0 1) :=
      (hint 5).const_mul _
    have h12 : Integrable (fun y : ℝ ↦ 5 * r ^ 4 * Real.sqrt (1 / 2) * y + 5 * r ^ 3 * y ^ 2)
        (gaussianReal 0 1) := h1.add h2
    have h123 : Integrable (fun y : ℝ ↦ 5 * r ^ 4 * Real.sqrt (1 / 2) * y + 5 * r ^ 3 * y ^ 2 +
        5 * r ^ 2 * Real.sqrt (1 / 2) * y ^ 3) (gaussianReal 0 1) := h12.add h3
    have h1234 : Integrable (fun y : ℝ ↦ 5 * r ^ 4 * Real.sqrt (1 / 2) * y + 5 * r ^ 3 * y ^ 2 +
        5 * r ^ 2 * Real.sqrt (1 / 2) * y ^ 3 + (5 / 4) * r * y ^ 4) (gaussianReal 0 1) :=
      h123.add h4
    rw [integral_add h1234 h5, integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]
    simp_rw [integral_const_mul]
    rw [integral_const_mul (5 * r ^ 4 * Real.sqrt (1 / 2)) (fun y : ℝ ↦ y),
      integral_id_gaussianReal, integral_sq_gaussianReal_one,
      show (∫ y : ℝ, y ^ 3 ∂gaussianReal 0 1) = 0 from integral_odd_pow_gaussianReal_one 1,
      show (∫ y : ℝ, y ^ 5 ∂gaussianReal 0 1) = 0 from integral_odd_pow_gaussianReal_one 2]; ring
  have hrhs : C * (1 / 2) * (1 + ‖x‖ ^ growthExponentBarP 0 0 0) = C := by
    rw [growthExponentBarP_apply,
      show 0 + 3 * 0 * max (1 : ℝ) 0 + 3 * 0 * max 2 0 = 0 by norm_num, Real.rpow_zero]
    ring
  rw [hrdm, hpop, hrhs]
  have hdiff : (5 / 2) * r ≤
      |10 * r ^ 3 + (5 / 2) * r * (∫ y, y ^ 4 ∂gaussianReal 0 1) - 10 * r ^ 3| := by
    rw [show 10 * r ^ 3 + (5 / 2) * r * (∫ y, y ^ 4 ∂gaussianReal 0 1) - 10 * r ^ 3 =
        (5 / 2) * r * (∫ y, y ^ 4 ∂gaussianReal 0 1) by ring, abs_of_nonneg (by positivity)]
    nlinarith
  linarith

private lemma spatialPartial_const {d : ℕ} (i : Fin d) (c : ℝ) :
    spatialPartial i (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = fun _ ↦ 0 := by
  ext y; rw [spatialPartial_apply, fderiv_const_apply]; simp

private lemma spatialPartial_iterate_zero {d : ℕ} (i : Fin d) :
    ∀ k : ℕ, (spatialPartial i)^[k] (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = fun _ ↦ 0
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', spatialPartial_iterate_zero i k, spatialPartial_const]

/-- **Discrepancy 1 (temporal counterexample)**: omitting pure temporal multi-indices
(`∑ᵢ αᵢ = 0`) from `literalMultiIndexSet24` allows `v(t, x) = M t^2` (`μ = 0, σ = 1`) to satisfy
`LiteralPolyGrowthAssumptions` with `Cg = 1, pμ = pσ = pv = 0` while violating `Theorem 1` at
`(0, 0)` for large `M`. -/
theorem not_thm_pre_consist_of_literalMultiIndexSet24_temporal :
    let P := stdGaussian (EuclideanSpace ℝ (Fin 1))
    let μ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
    let σ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
    ∃ M : ℝ, 0 < M ∧
      let v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ M * t ^ 2
      LiteralPolyGrowthAssumptions P id μ σ 1 v v 1 0 0 0 ∧
        ∃ (t h : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
          t ∈ Set.Ico 0 1 ∧ 0 < h ∧ h < min 1 (1 - t) ∧
          localTruncConst 1 1 P id 1 0 * h * (1 + ‖x‖ ^ growthExponentBarP 0 0 0) <
            |generalizedRdmOp P id μ σ v v h t x - generalizedOp μ σ v v t x| := by
  intro P μ σ
  set C := localTruncConst 1 1 P id 1 0
  have hC_nn : 0 ≤ C := by
    have hM0 : 0 ≤ mpvConst 0 := by linarith [one_le_mpvConst 0]
    dsimp only [C]; rw [localTruncConst_def]; positivity
  refine ⟨4 * C + 1, by linarith, ?_⟩
  intro v
  have hmp := measurePreserving_coord0_stdGaussian
  have hint_abs8 : Integrable (fun x : ℝ ↦ |x| ^ (8 : ℕ)) (gaussianReal 0 1) := by
    simpa [Real.rpow_natCast] using integrable_abs_rpow_gaussianReal_one 8 (by norm_num)
  have hL : LiteralPolyGrowthAssumptions P id μ σ 1 v v 1 0 0 0 := by
    refine ⟨IsC24On.of_contDiff 1 ?_, ?_, le_rfl, le_rfl, le_rfl, le_rfl,
      fun _ _ _ ↦ by simp [μ], fun _ _ _ ↦ ?_, fun t _ x ↦ ?_,
      isRdmNoise_stdGaussian_one, fun i ↦ ?_⟩
    · exact contDiff_const.mul (contDiff_fst.pow 2)
    · exact measurable_const.mul (measurable_fst.pow_const 2)
    · have hσ1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 :=
        (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [frobenius_norm_sq]; simp)
      simp [σ, hσ1]
    · have hzero : ∀ α ∈ literalMultiIndexSet24 1, multiDeriv α v t x = 0 := fun α hα ↦ by
        rw [mem_literalMultiIndexSet24_iff] at hα
        have hpos : 1 ≤ α.2 0 := by simpa using hα.2.1
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α.2 0 ≠ 0)
        have hsp : ∀ s : ℝ, iteratedSpatialPartial α.2 (v s) x = 0 := fun s ↦ by
          rw [iteratedSpatialPartial_def]
          simp only [Fin.foldr_succ, Fin.foldr_zero, hk, Function.iterate_succ_apply]
          change (spatialPartial 0)^[k] (spatialPartial 0 (fun _ ↦ (4 * C + 1) * s ^ 2)) x = 0
          rw [spatialPartial_const, spatialPartial_iterate_zero]
        rw [multiDeriv_apply]; simp_rw [hsp]
        rcases hα.1 with h1 | h1 <;> simp [h1]
      rw [Finset.sum_eq_zero fun α hα ↦ by rw [hzero α hα, abs_zero], Real.rpow_zero]; norm_num
    · rw [Fin.eq_zero i, momentOrderBarM_apply]; norm_num
      exact (integrable_map_measure (continuous_abs.pow 8).measurable.aestronglyMeasurable
        hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ hint_abs8)
  refine ⟨hL, 0, 1 / 2, 0, ⟨le_rfl, zero_lt_one⟩, by norm_num, by norm_num, ?_⟩
  have hpop : generalizedOp μ σ v v 0 0 = 0 := by
    have ht0 : partialT v 0 0 = 0 := by
      rw [partialT_apply]
      simp [v]
    have hhess0 : hessianX v 0 0 = 0 := by
      ext i j; rw [hessianX_apply]; simp [v, spatialPartial_const]
    rw [generalizedOp_apply, ht0, hhess0]; simp [μ]
  have hrdm : generalizedRdmOp P id μ σ v v (1 / 2) 0 0 = (4 * C + 1) / 2 := by
    rw [generalizedRdmOp_apply]
    simp only [v, zero_add, integral_const, probReal_univ, smul_eq_mul]; ring
  have hrhs : localTruncConst 1 1 P id 1 0 * (1 / 2) *
      (1 + ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ growthExponentBarP 0 0 0) = C := by
    rw [growthExponentBarP_apply,
      show 0 + 3 * 0 * max (1 : ℝ) 0 + 3 * 0 * max 2 0 = 0 by norm_num, Real.rpow_zero]
    dsimp only [C]; ring
  rw [hrdm, hpop, sub_zero, hrhs, abs_of_nonneg (by positivity)]
  linarith

end LiteralMultiIndexErrata

end Papers.arxiv_2506_20308
