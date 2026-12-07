module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barron Han, Danil Akhtiamov, Reza Ghane,
   Babak Hassibi, "Robust Mean Estimation With Auxiliary Samples", arXiv:2501.18095 (v2),
   https://arxiv.org/abs/2501.18095v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18095.MatrixDuality

import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Moment-Level Matrix Minimax Optimization and Bures–Covariance Saddle Points

Complete moment-level saddle-point optimality (`IsGreatest`) and uniqueness theorems in Lean with
standard axioms for linear mean estimation under Frobenius, trace, and Euclidean operator covariance
normalizations, covering both the homoscedastic regime (`S₂ = S₁`) and the unrestricted finite-`N`
Bures regime.

## Main declarations

- **Homoscedastic saddle points & uniqueness**:
  `isGreatest_homoscedastic_frobenius`, `exists_homoscedastic_gt_optRiskFrobenius`,
  `exists_homoscedastic_pair_gt_optRiskFrobenius`, `isGreatest_homoscedastic_trace`,
  `exists_homoscedastic_gt_optRiskTrace`, `exists_homoscedastic_pair_gt_optRiskTrace`,
  `isGreatest_homoscedastic_op`, `exists_homoscedastic_gt_optRiskOp`,
  `exists_homoscedastic_pair_gt_optRiskOp`.
- **Unrestricted finite-`N` Bures saddle points & uniqueness**:
  `isGreatest_unrestricted_frobenius`, `exists_unrestricted_gt_exactOptRiskFrobenius`,
  `exists_unrestricted_pair_gt_exactOptRiskFrobenius`, `isGreatest_unrestricted_trace`,
  `exists_unrestricted_gt_exactOptRiskTrace`, `exists_unrestricted_pair_gt_exactOptRiskTrace`,
  `isGreatest_unrestricted_op`, `exists_unrestricted_gt_exactOptRiskOp`,
  `exists_unrestricted_pair_gt_exactOptRiskOp`.

## Source correspondence

- `template_isit25.tex` (`arXiv:2501.18095v2`):
  - `\label{thm: main}`: `isGreatest_homoscedastic_frobenius`,
    `exists_homoscedastic_gt_optRiskFrobenius`, `exists_homoscedastic_pair_gt_optRiskFrobenius`,
    `isGreatest_unrestricted_frobenius`, `exists_unrestricted_gt_exactOptRiskFrobenius`,
    `exists_unrestricted_pair_gt_exactOptRiskFrobenius`.
  - `\label{cor: trace}`: `isGreatest_homoscedastic_trace`,
    `exists_homoscedastic_gt_optRiskTrace`, `exists_homoscedastic_pair_gt_optRiskTrace`,
    `isGreatest_unrestricted_trace`, `exists_unrestricted_gt_exactOptRiskTrace`,
    `exists_unrestricted_pair_gt_exactOptRiskTrace`.
  - `\label{cor: op}`: `isGreatest_homoscedastic_op`, `exists_homoscedastic_gt_optRiskOp`,
    `exists_homoscedastic_pair_gt_optRiskOp`, `isGreatest_unrestricted_op`,
    `exists_unrestricted_gt_exactOptRiskOp`, `exists_unrestricted_pair_gt_exactOptRiskOp`.

## Formalization Notes

- The homoscedastic saddle-point theorems (`isGreatest_homoscedastic_*`) correspond to the
  `N → ∞` covariance step (`Σ_Z = Σ_X`) in Section IV, while the
  unrestricted saddle-point theorems (`isGreatest_unrestricted_*`) establish exact finite-`N`
  optimality over the full Bures ball (`README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2501_18095

private abbrev frobNorm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm S

private abbrev specNorm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm S

private lemma norm_single_zero {d : ℕ} (hd : 0 < d) :
    ‖(EuclideanSpace.single ⟨0, hd⟩ 1 : EuclideanSpace ℝ (Fin d))‖ = 1 :=
  (PiLp.norm_single (p := 2) (β := fun _ : Fin d ↦ ℝ) ⟨0, hd⟩ (1 : ℝ)).trans norm_one

private lemma ratio_mem_Ioo {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p / (p + q) ∈ Set.Ioo 0 1 :=
  ⟨div_pos hp (add_pos hp hq), (div_lt_one (add_pos hp hq)).mpr (lt_add_of_pos_right p hq)⟩

/-! ### 6. Moment-Level Saddle-Point Optimality and Uniqueness Theorems -/

section SaddlePointTheorems

private abbrev rawMomentMSE {d : ℕ} (n N : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ)
    (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
    (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * (Bᵀ * B * S₂).trace

private lemma scalar_quad_min_eq {P Q t : ℝ} (hPQ : P + Q ≠ 0) :
    P * (1 - t) ^ 2 + Q * t ^ 2 =
      P * Q / (P + Q) + (P + Q) * (t - P / (P + Q)) ^ 2 := by
  field_simp [hPQ]; ring

private lemma rawMomentMSE_scalar_eq {d : ℕ} (n N : ℕ) (s : ℝ)
    (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    rawMomentMSE n N (s • 1) (1 - s • 1) μX μZ S₁ S₂ =
      (1 - s) ^ 2 * ‖μX - μZ‖ ^ 2 + (n : ℝ)⁻¹ * s ^ 2 * S₁.trace +
        (N : ℝ)⁻¹ * (1 - s) ^ 2 * S₂.trace := by
  have hbias : (s • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin μX +
      (1 - s • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin μZ - μX =
      -(1 - s) • (μX - μZ) := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
      LinearMap.id_apply]
    module
  have hnorm : ‖-(1 - s) • (μX - μZ)‖ ^ 2 = (1 - s) ^ 2 * ‖μX - μZ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  have hA : (s • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ * (s • 1) * S₁ = s ^ 2 • S₁ := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, ← sq, Matrix.smul_mul, Matrix.one_mul]
  have hB : (1 - s • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ * (1 - s • 1) * S₂ =
      (1 - s) ^ 2 • S₂ := by
    have h1s : (1 : Matrix (Fin d) (Fin d) ℝ) - s • 1 = (1 - s) • 1 := by
      rw [sub_smul, one_smul]
    rw [h1s, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, ← sq, Matrix.smul_mul, Matrix.one_mul]
  rw [rawMomentMSE, hbias, hnorm, hA, hB, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul]
  ring

private lemma homoscedastic_scalar_le {d n N : ℕ} {c ε δ s ν : ℝ}
    (hN : 0 < N) (hδ : 0 < δ)
    {μX μZ : EuclideanSpace ℝ (Fin d)} {S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hμ : ‖μX - μZ‖ ^ 2 ≤ ε ^ 2) (hν : δ ^ 2 ≤ ν) (htr : S₁.trace ≤ c * ν) :
    rawMomentMSE n N (s • 1) (1 - s • 1) μX μZ S₁ S₁ / ν ≤
      homAuxPenalty N c ε δ * (1 - s) ^ 2 + (c / n) * s ^ 2 := by
  have hν_pos : 0 < ν := (sq_pos_of_pos hδ).trans_le hν
  have h1 : ‖μX - μZ‖ ^ 2 / ν ≤ ε ^ 2 / δ ^ 2 :=
    (div_le_div_of_nonneg_right hμ hν_pos.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg ε) (sq_pos_of_pos hδ) hν)
  have h2 : S₁.trace / ν ≤ c := (div_le_iff₀ hν_pos).mpr htr
  rw [rawMomentMSE_scalar_eq, add_div, add_div, homAuxPenalty_def, mul_div_assoc, mul_div_assoc,
    mul_div_assoc]
  have hb1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 - s))
  have hb2 := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (sq_nonneg s))
  have hb3 := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_pos.mpr hN).le) (sq_nonneg (1 - s)))
  linarith [show (1 - s) ^ 2 * (ε ^ 2 / δ ^ 2) + (n : ℝ)⁻¹ * s ^ 2 * c +
      (N : ℝ)⁻¹ * (1 - s) ^ 2 * c = (ε ^ 2 / δ ^ 2 + c / N) * (1 - s) ^ 2 + (c / n) * s ^ 2 by ring]

private lemma unrestricted_scalar_le {d n N : ℕ} {c ε δ s ν : ℝ}
    (hN : 0 < N) (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ)
    {μX μZ : EuclideanSpace ℝ (Fin d)} {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hX : S₁.PosSemidef) (hZ : S₂.PosSemidef)
    (hw : TauCeti.gaussianWassersteinSq μX μZ S₁ S₂ ≤ ε ^ 2)
    (hν : δ ^ 2 ≤ ν) (htr : S₁.trace ≤ c * ν) :
    rawMomentMSE n N (s • 1) (1 - s • 1) μX μZ S₁ S₂ / ν ≤
      exactAuxPenalty N c ε δ * (1 - s) ^ 2 + (c / n) * s ^ 2 := by
  have hν_pos : 0 < ν := (sq_pos_of_pos hδ).trans_le hν
  have hsν_pos : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν_pos
  have hsν_ge : δ ≤ Real.sqrt ν := (Real.le_sqrt hδ.le hν_pos.le).mpr hν
  have hsq_ν : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν_pos.le
  let x : ℝ := Real.sqrt S₁.trace
  let z : ℝ := Real.sqrt S₂.trace
  have hx_le : x ≤ Real.sqrt c * Real.sqrt ν :=
    (Real.sqrt_mul hc.le ν) ▸ Real.sqrt_le_sqrt htr
  let Δ : ℝ := max (z - x) 0
  have hΔ_nn : 0 ≤ Δ := le_max_right _ _
  have hw_decomp : ‖μX - μZ‖ ^ 2 + (z - x) ^ 2 ≤ ε ^ 2 := by
    have h1 := sq_sub_sqrt_trace_le_gaussianWassersteinSq_zero hX hZ
    rw [gaussianWassersteinSq_eq_norm_sub_sq_add_zero] at hw; linarith
  have hμ_le : ‖μX - μZ‖ ^ 2 ≤ ε ^ 2 - Δ ^ 2 := by
    by_cases hzx : z - x ≤ 0
    · rw [show Δ = 0 from max_eq_right hzx]; linarith [sq_nonneg (z - x)]
    · rw [show Δ = z - x from max_eq_left (le_of_not_ge hzx)]; linarith
  have hΔ_le_ε : Δ ≤ ε :=
    (sq_le_sq₀ hΔ_nn hε.le).mp (by linarith [sq_nonneg ‖μX - μZ‖])
  let u : ℝ := Δ * δ / Real.sqrt ν
  have hu_mem : u ∈ Set.Icc 0 ε := ⟨by positivity,
    ((div_le_iff₀ hsν_pos).mpr (mul_le_mul_of_nonneg_left hsν_ge hΔ_nn)).trans hΔ_le_ε⟩
  have hμ_div : ‖μX - μZ‖ ^ 2 / ν ≤ (ε ^ 2 - u ^ 2) / δ ^ 2 := by
    have hu_sq : u ^ 2 / δ ^ 2 = Δ ^ 2 / ν := by
      dsimp only [u]; rw [div_pow, mul_pow, hsq_ν]
      field_simp [hδ.ne', hν_pos.ne']
    have hε_div := div_le_div_of_nonneg_left (sq_nonneg ε) (sq_pos_of_pos hδ) hν
    calc ‖μX - μZ‖ ^ 2 / ν ≤ (ε ^ 2 - Δ ^ 2) / ν := div_le_div_of_nonneg_right hμ_le hν_pos.le
      _ = ε ^ 2 / ν - Δ ^ 2 / ν := sub_div _ _ _
      _ ≤ (ε ^ 2 - u ^ 2) / δ ^ 2 := by rw [sub_div, hu_sq]; linarith
  have hz_div : S₂.trace / ν ≤ (Real.sqrt c + u / δ) ^ 2 := by
    have hzx_le : z ≤ x + Δ := by dsimp only [Δ]; linarith [le_max_left (z - x) 0]
    have huδ : u / δ = Δ / Real.sqrt ν := by
      dsimp only [u]; rw [div_right_comm, mul_div_cancel_right₀ _ hδ.ne']
    have hzu : z / Real.sqrt ν ≤ Real.sqrt c + u / δ := by
      calc z / Real.sqrt ν ≤ (x + Δ) / Real.sqrt ν := div_le_div_of_nonneg_right hzx_le hsν_pos.le
        _ = x / Real.sqrt ν + Δ / Real.sqrt ν := add_div _ _ _
        _ ≤ Real.sqrt c + u / δ := by rw [huδ]; linarith [(div_le_iff₀ hsν_pos).mpr hx_le]
    rw [show S₂.trace / ν = (z / Real.sqrt ν) ^ 2 by
      rw [div_pow, Real.sq_sqrt hZ.trace_nonneg, hsq_ν]]
    exact pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hsν_pos.le) hzu 2
  have hx_div : S₁.trace / ν ≤ c := (div_le_iff₀ hν_pos).mpr htr
  have hquad_le := (isGreatest_auxShiftQuad_Icc hN hc hε hδ).2 ⟨u, hu_mem, rfl⟩
  rw [rawMomentMSE_scalar_eq, add_div, add_div]
  have h1 : (1 - s) ^ 2 * ‖μX - μZ‖ ^ 2 / ν + (N : ℝ)⁻¹ * (1 - s) ^ 2 * S₂.trace / ν ≤
      exactAuxPenalty N c ε δ * (1 - s) ^ 2 := by
    rw [show (1 - s) ^ 2 * ‖μX - μZ‖ ^ 2 / ν + (N : ℝ)⁻¹ * (1 - s) ^ 2 * S₂.trace / ν =
        (‖μX - μZ‖ ^ 2 / ν + (N : ℝ)⁻¹ * (S₂.trace / ν)) * (1 - s) ^ 2 by ring]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (add_le_add hμ_div
      (mul_le_mul_of_nonneg_left hz_div (inv_nonneg.mpr (Nat.cast_pos.mpr hN).le))).trans hquad_le
  have h2 : (n : ℝ)⁻¹ * s ^ 2 * S₁.trace / ν ≤ (c / n) * s ^ 2 := by
    rw [mul_div_assoc, show (c / n) * s ^ 2 = (n : ℝ)⁻¹ * s ^ 2 * c by ring]
    exact mul_le_mul_of_nonneg_left hx_div
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (sq_nonneg _))
  linarith

private lemma isotropic_witness_mse_gt_of_ne_smul_one {d n N : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {c ε δ u : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hu : u ∈ Set.Icc 0 ε)
    (A : Matrix (Fin d) (Fin d) ℝ)
    (hAne : A ≠ (auxShiftQuad N c ε δ u / (auxShiftQuad N c ε δ u + c / n)) • 1) :
    ∃ μZ : EuclideanSpace ℝ (Fin d),
      let S₁ : Matrix (Fin d) (Fin d) ℝ := (c * δ ^ 2 / d) • 1
      let a : ℝ := 1 + u / (Real.sqrt c * δ)
      let S₂ : Matrix (Fin d) (Fin d) ℝ := a ^ 2 • S₁
      ‖μZ‖ ^ 2 = ε ^ 2 - u ^ 2 ∧
        TauCeti.gaussianWassersteinSq 0 μZ S₁ S₂ = ε ^ 2 ∧
        auxShiftQuad N c ε δ u * (c / n) / (auxShiftQuad N c ε δ u + c / n) <
          rawMomentMSE n N A (1 - A) 0 μZ S₁ S₂ / δ ^ 2 := by
  let P := auxShiftQuad N c ε δ u
  let sOpt := P / (P + c / n)
  let rOpt := P * (c / n) / (P + c / n)
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set sc := Real.sqrt c
  have hsc : 0 < sc := Real.sqrt_pos.mpr hc
  have hrc : sc ^ 2 = c := Real.sq_sqrt hc.le
  have hr_nn : 0 ≤ ε ^ 2 - u ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hu.1 hu.2 2)
  have hP : 0 < P := add_pos_of_nonneg_of_pos (div_nonneg hr_nn (sq_nonneg δ))
    (mul_pos (inv_pos.mpr hN') (sq_pos_of_pos (add_pos_of_pos_of_nonneg hsc
      (div_nonneg hu.1 hδ.le))))
  have hQ : 0 < c / n := div_pos hc hn'
  obtain ⟨uμ, huμ1, huμK⟩ := exists_unit_norm_mulVec_eq_opNorm hd (1 - A)
  have hnorm_sub : specNorm (1 - A) = specNorm (A - 1) := by
    open scoped Matrix.Norms.L2Operator in
    change ‖(1 : Matrix (Fin d) (Fin d) ℝ) - A‖ = ‖A - 1‖
    rw [← neg_sub A 1, norm_neg]
  let r : ℝ := Real.sqrt (ε ^ 2 - u ^ 2)
  let μZ : EuclideanSpace ℝ (Fin d) := r • uμ
  have hμZ_sq : ‖μZ‖ ^ 2 = ε ^ 2 - u ^ 2 := by
    dsimp only [μZ, r]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), huμ1, mul_one,
      Real.sq_sqrt hr_nn]
  let S₁ : Matrix (Fin d) (Fin d) ℝ := (c * δ ^ 2 / d) • 1
  let a : ℝ := 1 + u / (sc * δ)
  let S₂ : Matrix (Fin d) (Fin d) ℝ := a ^ 2 • S₁
  refine ⟨μZ, hμZ_sq, ?_, ?_⟩
  · have hX_psd : S₁.PosSemidef := Matrix.PosSemidef.one.smul (by positivity)
    have ha_nn : 0 ≤ a := add_nonneg zero_le_one (div_nonneg hu.1 (mul_pos hsc hδ).le)
    have htrX : S₁.trace = c * δ ^ 2 := by
      dsimp only [S₁]; rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        div_mul_cancel₀ _ hd'.ne']
    rw [gaussianWassersteinSq_eq_norm_sub_sq_add_zero, zero_sub, norm_neg, hμZ_sq,
      gaussianWassersteinSq_zero_smul_sq hX_psd ha_nn, htrX]
    dsimp only [a]; rw [← hrc]; field_simp [hsc.ne', hδ.ne']; ring
  · have hbias : ‖A.toEuclideanLin 0 + (1 - A).toEuclideanLin μZ - 0‖ ^ 2 =
        specNorm (A - 1) ^ 2 * (ε ^ 2 - u ^ 2) := by
      rw [map_zero, zero_add, sub_zero]; dsimp only [μZ, r]
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), huμK]
      change (Real.sqrt (ε ^ 2 - u ^ 2) * specNorm (1 - A)) ^ 2 = _
      rw [hnorm_sub, mul_pow, Real.sq_sqrt hr_nn, mul_comm]
    have htrA : (Aᵀ * A * S₁).trace = (c * δ ^ 2 / d) *
        ∑ i : Fin d, ‖A.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 := by
      dsimp only [S₁]; rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
        trace_transpose_mul_self_eq_sum_norm_sq]
    have htrB : ((1 - A)ᵀ * (1 - A) * S₂).trace = ((sc * δ + u) ^ 2 / d) *
        ∑ i : Fin d, ‖(1 - A).toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 := by
      dsimp only [S₂, S₁, a]
      rw [smul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
        trace_transpose_mul_self_eq_sum_norm_sq]
      congr 1; rw [← hrc]; field_simp [hsc.ne', hδ.ne', hd'.ne']
    have hmse : rawMomentMSE n N A (1 - A) 0 μZ S₁ S₂ / δ ^ 2 =
        ((ε ^ 2 - u ^ 2) / δ ^ 2) * specNorm (A - 1) ^ 2 +
          (c / (n * d)) * (∑ i : Fin d, ‖A.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2) +
          ((N : ℝ)⁻¹ * (sc + u / δ) ^ 2 / d) *
            (∑ i : Fin d, ‖(1 - A).toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2) := by
      rw [rawMomentMSE, hbias, htrA, htrB]
      field_simp [hδ.ne', hd'.ne', hn'.ne', hN'.ne']
    change rOpt < rawMomentMSE n N A (1 - A) 0 μZ S₁ S₂ / δ ^ 2
    rw [hmse]
    have hsumA_ge : ∑ i : Fin d, diagShrink A i ^ 2 ≤
        ∑ i : Fin d, ‖A.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ diagShrink_sq_le_norm_mulVec_sq A i
    have hsumB_ge : ∑ i : Fin d, (1 - diagShrink A i) ^ 2 ≤
        ∑ i : Fin d, ‖(1 - A).toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ one_sub_diagShrink_sq_le_norm_sub_mulVec_sq A i
    have hspec_ge : (1 - diagShrinkMean A) ^ 2 ≤ specNorm (A - 1) ^ 2 :=
      one_sub_diagShrinkMean_sq_le_spectralNorm_sub_one_sq hd A
    have hvarA : ∀ f : Fin d → ℝ, ∑ i : Fin d, f i ^ 2 =
        (d : ℝ) * ((d : ℝ)⁻¹ * ∑ i : Fin d, f i) ^ 2 +
          ∑ i : Fin d, (f i - (d : ℝ)⁻¹ * ∑ j : Fin d, f j) ^ 2 := fun f ↦ by
      have h := sum_sq_sub_mean_eq hd f; dsimp only at h; linarith
    have hm1 : (d : ℝ)⁻¹ * (∑ i : Fin d, (1 - diagShrink A i)) = 1 - diagShrinkMean A := by
      rw [Finset.sum_sub_distrib, diagShrinkMean_def, mul_sub]; simp [inv_mul_cancel₀ hd'.ne']
    have hjensenA : (d : ℝ) * diagShrinkMean A ^ 2 ≤ ∑ i : Fin d, diagShrink A i ^ 2 := by
      rw [hvarA (diagShrink A), ← diagShrinkMean_def]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
        sq_nonneg (diagShrink A i - diagShrinkMean A)]
    have hjensenB : (d : ℝ) * (1 - diagShrinkMean A) ^ 2 ≤
        ∑ i : Fin d, (1 - diagShrink A i) ^ 2 := by
      rw [hvarA (fun i ↦ 1 - diagShrink A i), hm1]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
        sq_nonneg (1 - diagShrink A i - (1 - diagShrinkMean A))]
    have hcoef1_nn : 0 ≤ (ε ^ 2 - u ^ 2) / δ ^ 2 := div_nonneg hr_nn (sq_nonneg δ)
    have hcoef2_pos : 0 < c / (n * d) := div_pos hc (mul_pos hn' hd')
    have hcoef3_pos : 0 < (N : ℝ)⁻¹ * (sc + u / δ) ^ 2 / d :=
      div_pos (mul_pos (inv_pos.mpr hN')
        (sq_pos_of_pos (add_pos_of_pos_of_nonneg hsc (div_nonneg hu.1 hδ.le)))) hd'
    have hquad_id : P * (1 - diagShrinkMean A) ^ 2 + (c / n) * diagShrinkMean A ^ 2 =
        rOpt + (P + c / n) * (diagShrinkMean A - sOpt) ^ 2 :=
      scalar_quad_min_eq (add_pos hP hQ).ne'
    have halg : ((ε ^ 2 - u ^ 2) / δ ^ 2) * (1 - diagShrinkMean A) ^ 2 +
          (c / (n * d)) * ((d : ℝ) * diagShrinkMean A ^ 2) +
          ((N : ℝ)⁻¹ * (sc + u / δ) ^ 2 / d) * ((d : ℝ) * (1 - diagShrinkMean A) ^ 2) =
        P * (1 - diagShrinkMean A) ^ 2 + (c / n) * diagShrinkMean A ^ 2 := by
      change _ = auxShiftQuad N c ε δ u * _ + _; rw [auxShiftQuad_def]
      change _ = ((ε ^ 2 - u ^ 2) / δ ^ 2 + (N : ℝ)⁻¹ * (sc + u / δ) ^ 2) * _ + _
      field_simp [hd'.ne', hn'.ne', hN'.ne', hδ.ne']; ring
    have hge_all : rOpt + (P + c / n) * (diagShrinkMean A - sOpt) ^ 2 ≤
        ((ε ^ 2 - u ^ 2) / δ ^ 2) * specNorm (A - 1) ^ 2 +
          (c / (n * d)) * (∑ i : Fin d, ‖A.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2) +
          ((N : ℝ)⁻¹ * (sc + u / δ) ^ 2 / d) *
            (∑ i : Fin d, ‖(1 - A).toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2) := by
      rw [← hquad_id, ← halg]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hspec_ge hcoef1_nn)
        (mul_le_mul_of_nonneg_left (hjensenA.trans hsumA_ge) hcoef2_pos.le))
        (mul_le_mul_of_nonneg_left (hjensenB.trans hsumB_ge) hcoef3_pos.le)
    have hnn_sq : 0 ≤ (P + c / n) * (diagShrinkMean A - sOpt) ^ 2 :=
      mul_nonneg (add_pos hP hQ).le (sq_nonneg _)
    rcases lt_or_eq_of_le (le_trans (le_add_of_nonneg_right hnn_sq) hge_all) with hlt | heq
    · exact hlt
    · exfalso; apply hAne
      have hmean_eq : diagShrinkMean A = sOpt := by
        have hsq0 : (P + c / n) * (diagShrinkMean A - sOpt) ^ 2 = 0 := by linarith
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq0).resolve_left
          (add_pos hP hQ).ne'))
      have htermA_eq : (d : ℝ) * diagShrinkMean A ^ 2 =
          ∑ i : Fin d, ‖A.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 :=
        mul_left_cancel₀ hcoef2_pos.ne' (by
          linarith [mul_le_mul_of_nonneg_left hspec_ge hcoef1_nn,
            mul_le_mul_of_nonneg_left (hjensenA.trans hsumA_ge) hcoef2_pos.le,
            mul_le_mul_of_nonneg_left (hjensenB.trans hsumB_ge) hcoef3_pos.le])
      have htermB_eq : (d : ℝ) * (1 - diagShrinkMean A) ^ 2 =
          ∑ i : Fin d, ‖(1 - A).toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 :=
        mul_left_cancel₀ hcoef3_pos.ne' (by
          linarith [mul_le_mul_of_nonneg_left hspec_ge hcoef1_nn,
            mul_le_mul_of_nonneg_left (hjensenA.trans hsumA_ge) hcoef2_pos.le,
            mul_le_mul_of_nonneg_left (hjensenB.trans hsumB_ge) hcoef3_pos.le])
      have hs_each : ∀ i : Fin d, diagShrink A i = sOpt := by
        have hv := hvarA (diagShrink A); rw [← diagShrinkMean_def] at hv
        have hvar0 : ∑ i : Fin d, (diagShrink A i - diagShrinkMean A) ^ 2 = 0 := by
          linarith [hjensenA, hsumA_ge]
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hvar0
        exact fun i ↦ hmean_eq ▸ sub_eq_zero.mp (sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)))
      have hsOpt_Ioo : sOpt ∈ Set.Ioo 0 1 := ratio_mem_Ioo hP hQ
      have hcolA : ∀ i : Fin d, ‖A.toEuclideanLin (EuclideanSpace.single i 1)‖ = sOpt := by
        have hdiff0 : ∑ i : Fin d,
            (‖A.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 - diagShrink A i ^ 2) = 0 := by
          rw [Finset.sum_sub_distrib]; linarith [hjensenA, hsumA_ge]
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          sub_nonneg.mpr (diagShrink_sq_le_norm_mulVec_sq A i)).mp hdiff0
        exact fun i ↦ (sq_eq_sq₀ (norm_nonneg _) hsOpt_Ioo.1.le).mp
          (by rw [← hs_each i]; linarith [hall i (Finset.mem_univ i)])
      have hcol1A : ∀ i : Fin d, ‖(1 - A).toEuclideanLin (EuclideanSpace.single i 1)‖ =
          1 - sOpt := by
        have hdiff0 : ∑ i : Fin d,
            (‖(1 - A).toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 -
              (1 - diagShrink A i) ^ 2) = 0 := by
          rw [Finset.sum_sub_distrib]; linarith [hjensenB, hsumB_ge]
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          sub_nonneg.mpr (one_sub_diagShrink_sq_le_norm_sub_mulVec_sq A i)).mp hdiff0
        exact fun i ↦ (sq_eq_sq₀ (norm_nonneg _) (sub_nonneg.mpr hsOpt_Ioo.2.le)).mp
          (by rw [← hs_each i]; linarith [hall i (Finset.mem_univ i)])
      exact eq_smul_one_of_norm_col_and_sub_eq hcolA hcol1A

private lemma isotropic_cov_norms {d : ℕ} (hd : 0 < d) (δ : ℝ) :
    ((Real.sqrt d * δ ^ 2 / d) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
    frobNorm ((Real.sqrt d * δ ^ 2 / d) • (1 : Matrix (Fin d) (Fin d) ℝ)) = δ ^ 2 ∧
    ((1 * δ ^ 2 / d) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
    ((1 * δ ^ 2 / d) • (1 : Matrix (Fin d) (Fin d) ℝ)).trace = δ ^ 2 ∧
    (((d : ℝ) * δ ^ 2 / d) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
    specNorm (((d : ℝ) * δ ^ 2 / d) • (1 : Matrix (Fin d) (Fin d) ℝ)) = δ ^ 2 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd'
  have hf : (Real.sqrt d * δ ^ 2 / d : ℝ) = δ ^ 2 / Real.sqrt d := by
    have hsq : (d : ℝ) = Real.sqrt d ^ 2 := (Real.sq_sqrt hd'.le).symm
    conv_lhs => arg 2; rw [hsq]
    field_simp [hsd.ne']
  have hop : ((d : ℝ) * δ ^ 2 / d : ℝ) = δ ^ 2 := mul_div_cancel_left₀ (δ ^ 2) hd'.ne'
  obtain ⟨hF_psd, hF_norm, -⟩ := trace_smul_one_eq_sqrt_dim_mul_frobeniusNorm hd (sq_nonneg δ)
  obtain ⟨hO_psd, hO_norm, -, -⟩ :=
    trace_mul_smul_one_eq_trace_mul_spectralNorm hd (1 : Matrix (Fin d) (Fin d) ℝ) (sq_nonneg δ)
  refine ⟨hf ▸ hF_psd, hf ▸ hF_norm, Matrix.PosSemidef.one.smul (by positivity), ?_, ?_, ?_⟩
  · rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, one_mul,
      div_mul_cancel₀ _ hd'.ne']
  · simpa only [hop] using hO_psd
  · simpa only [hop] using hO_norm

private lemma exists_unrestricted_scalar_witness {d n N : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    {c ε δ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ) :
    let s := exactOptWeightGen n N c ε δ
    ∃ (μZ : EuclideanSpace ℝ (Fin d)),
      let S₁ : Matrix (Fin d) (Fin d) ℝ := (c * δ ^ 2 / d) • 1
      ∃ S₂ : Matrix (Fin d) (Fin d) ℝ,
        S₂.PosSemidef ∧ TauCeti.gaussianWassersteinSq 0 μZ S₁ S₂ ≤ ε ^ 2 ∧
        rawMomentMSE n N (s • 1) (1 - s • 1) 0 μZ S₁ S₂ / δ ^ 2 = exactOptRiskGen n N c ε δ := by
  intro s
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set sc := Real.sqrt c
  have hsc : 0 < sc := Real.sqrt_pos.mpr hc
  have hrc : sc ^ 2 = c := Real.sq_sqrt hc.le
  have hP : 0 < exactAuxPenalty N c ε δ := exactAuxPenalty_pos hN hc hε hδ
  have hQ : 0 < c / n := div_pos hc (Nat.cast_pos.mpr hn)
  obtain ⟨⟨u, hu, hu_eq⟩, -⟩ := isGreatest_auxShiftQuad_Icc hN hc hε hδ
  have hr_nn : 0 ≤ ε ^ 2 - u ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hu.1 hu.2 2)
  let μZ : EuclideanSpace ℝ (Fin d) := Real.sqrt (ε ^ 2 - u ^ 2) • EuclideanSpace.single ⟨0, hd⟩ 1
  let S₁ : Matrix (Fin d) (Fin d) ℝ := (c * δ ^ 2 / d) • 1
  let a : ℝ := 1 + u / (sc * δ)
  let S₂ : Matrix (Fin d) (Fin d) ℝ := a ^ 2 • S₁
  have hX_psd : S₁.PosSemidef := Matrix.PosSemidef.one.smul (by positivity)
  have ha_nn : 0 ≤ a := add_nonneg zero_le_one (div_nonneg hu.1 (mul_pos hsc hδ).le)
  have htrX : S₁.trace = c * δ ^ 2 := by
    dsimp only [S₁]; rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      div_mul_cancel₀ _ hd'.ne']
  have htrZ : S₂.trace = (sc * δ + u) ^ 2 := by
    dsimp only [S₂, a]; rw [Matrix.trace_smul, htrX, smul_eq_mul, ← hrc]
    field_simp [hsc.ne', hδ.ne']
  have hμZ : ‖(0 : EuclideanSpace ℝ (Fin d)) - μZ‖ ^ 2 = ε ^ 2 - u ^ 2 := by
    dsimp only [μZ]; rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, norm_single_zero hd, one_pow, mul_one,
      Real.sq_sqrt hr_nn]
  refine ⟨μZ, S₂, hX_psd.smul (sq_nonneg a), ?_, ?_⟩
  · refine le_of_eq ?_
    rw [gaussianWassersteinSq_eq_norm_sub_sq_add_zero, hμZ,
      gaussianWassersteinSq_zero_smul_sq hX_psd ha_nn, htrX]
    dsimp only [a]; rw [← hrc]; field_simp [hsc.ne', hδ.ne']; ring
  · have hr_eq : exactOptRiskGen n N c ε δ =
        exactAuxPenalty N c ε δ * (1 - s) ^ 2 + (c / n) * s ^ 2 := by
      rw [scalar_quad_min_eq (add_pos hP hQ).ne', ← exactOptWeightGen_def, sub_self,
        zero_pow two_ne_zero, mul_zero, add_zero, exactOptRiskGen_def]
    rw [rawMomentMSE_scalar_eq, hμZ, htrX, htrZ, hr_eq, ← hu_eq, auxShiftQuad_def]
    change _ = ((ε ^ 2 - u ^ 2) / δ ^ 2 + (N : ℝ)⁻¹ * (sc + u / δ) ^ 2) * (1 - s) ^ 2 + _
    field_simp [hδ.ne', (Nat.cast_pos.mpr hn).ne', (Nat.cast_pos.mpr hN).ne']; ring

private lemma trace_transpose_mul_self_mul_nonneg {d : ℕ}
    (M S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) :
    0 ≤ (Mᵀ * M * S).trace := by
  let L := CFC.sqrt S
  have hLL : L * Lᵀ = S := hS.sqrt_mul_transpose_sqrt
  have htr : (Mᵀ * M * S).trace = ((M * L)ᵀ * (M * L)).trace := by
    rw [Matrix.transpose_mul, ← hLL]
    calc (Mᵀ * M * (L * Lᵀ)).trace = ((Mᵀ * M * L) * Lᵀ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Lᵀ * (Mᵀ * M * L)).trace := Matrix.trace_mul_comm _ _
      _ = (Lᵀ * Mᵀ * (M * L)).trace := by simp only [Matrix.mul_assoc]
  rw [htr, trace_transpose_mul_self_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma exists_homoscedastic_pair_of_ne {d n N : ℕ} {ε δ rOpt sOpt : ℝ}
    (hδ : 0 < δ) {normFn : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hS0 : ∃ S₀ : Matrix (Fin d) (Fin d) ℝ, S₀.PosSemidef ∧ normFn S₀ = δ ^ 2)
    (hunit : ∀ A : Matrix (Fin d) (Fin d) ℝ, A ≠ sOpt • 1 →
      ∃ (μZ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ),
        S₁.PosSemidef ∧ ‖μZ‖ ^ 2 ≤ ε ^ 2 ∧ δ ^ 2 ≤ normFn S₁ ∧
        rOpt < rawMomentMSE n N A (1 - A) 0 μZ S₁ S₁ / normFn S₁)
    {A B : Matrix (Fin d) (Fin d) ℝ} (hAB : (A, B) ≠ (sOpt • 1, 1 - sOpt • 1)) :
    ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ),
      S₁.PosSemidef ∧ ‖μX - μZ‖ ^ 2 ≤ ε ^ 2 ∧ δ ^ 2 ≤ normFn S₁ ∧
      rOpt < rawMomentMSE n N A B μX μZ S₁ S₁ / normFn S₁ := by
  by_cases hsum : A + B = 1
  · have hB : B = 1 - A := eq_sub_of_add_eq' hsum; subst hB
    have hA : A ≠ sOpt • 1 := fun heq ↦ hAB (by rw [heq])
    obtain ⟨μZ, S₁, hX, hμ, hν, hgt⟩ := hunit A hA
    exact ⟨0, μZ, S₁, hX, by simpa using hμ, hν, hgt⟩
  · obtain ⟨S₀, hX0, hnorm0⟩ := hS0
    obtain ⟨μ, hμ⟩ := exists_norm_bias_sq_gt_of_add_ne_one hsum (rOpt * δ ^ 2)
    refine ⟨μ, μ, S₀, hX0, by rw [sub_self, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg ε,
      hnorm0.symm.le, ?_⟩
    rw [rawMomentMSE, hnorm0, lt_div_iff₀ (sq_pos_of_pos hδ)]
    have htrA : 0 ≤ (n : ℝ)⁻¹ * (Aᵀ * A * S₀).trace :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (trace_transpose_mul_self_mul_nonneg A S₀ hX0)
    have htrB : 0 ≤ (N : ℝ)⁻¹ * (Bᵀ * B * S₀).trace :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (trace_transpose_mul_self_mul_nonneg B S₀ hX0)
    linarith

private lemma exists_unrestricted_pair_of_ne {d n N : ℕ} {ε δ rOpt sOpt : ℝ}
    (hδ : 0 < δ) {normFn : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hS0 : ∃ S₀ : Matrix (Fin d) (Fin d) ℝ, S₀.PosSemidef ∧ normFn S₀ = δ ^ 2)
    (hunit : ∀ A : Matrix (Fin d) (Fin d) ℝ, A ≠ sOpt • 1 →
      ∃ (μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ),
        S₁.PosSemidef ∧ S₂.PosSemidef ∧ TauCeti.gaussianWassersteinSq 0 μZ S₁ S₂ ≤ ε ^ 2 ∧
        δ ^ 2 ≤ normFn S₁ ∧ rOpt < rawMomentMSE n N A (1 - A) 0 μZ S₁ S₂ / normFn S₁)
    {A B : Matrix (Fin d) (Fin d) ℝ} (hAB : (A, B) ≠ (sOpt • 1, 1 - sOpt • 1)) :
    ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ),
      S₁.PosSemidef ∧ S₂.PosSemidef ∧ TauCeti.gaussianWassersteinSq μX μZ S₁ S₂ ≤ ε ^ 2 ∧
      δ ^ 2 ≤ normFn S₁ ∧ rOpt < rawMomentMSE n N A B μX μZ S₁ S₂ / normFn S₁ := by
  by_cases hsum : A + B = 1
  · have hB : B = 1 - A := eq_sub_of_add_eq' hsum; subst hB
    have hA : A ≠ sOpt • 1 := fun heq ↦ hAB (by rw [heq])
    obtain ⟨μZ, S₁, S₂, hX, hZ, hw, hν, hgt⟩ := hunit A hA
    exact ⟨0, μZ, S₁, S₂, hX, hZ, hw, hν, hgt⟩
  · obtain ⟨S₀, hX0, hnorm0⟩ := hS0
    obtain ⟨μ, hμ⟩ := exists_norm_bias_sq_gt_of_add_ne_one hsum (rOpt * δ ^ 2)
    refine ⟨μ, μ, S₀, S₀, hX0, hX0, ?_, hnorm0.symm.le, ?_⟩
    · rw [MeasureTheory.gaussianWassersteinSq_self hX0]; exact sq_nonneg ε
    · rw [rawMomentMSE, hnorm0, lt_div_iff₀ (sq_pos_of_pos hδ)]
      have htrA : 0 ≤ (n : ℝ)⁻¹ * (Aᵀ * A * S₀).trace :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (trace_transpose_mul_self_mul_nonneg A S₀ hX0)
      have htrB : 0 ≤ (N : ℝ)⁻¹ * (Bᵀ * B * S₀).trace :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
          (trace_transpose_mul_self_mul_nonneg B S₀ hX0)
      linarith

private lemma isGreatest_homoscedastic_gen {d n N : ℕ} {c ε δ s r : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hc : 0 ≤ c) (hε : 0 < ε) (hδ : 0 < δ)
    {normFn : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (htr : ∀ S₁ : Matrix (Fin d) (Fin d) ℝ, S₁.PosSemidef → S₁.trace ≤ c * normFn S₁)
    (hs : s = homAuxPenalty N c ε δ / (homAuxPenalty N c ε δ + c / n))
    (hr : r = homAuxPenalty N c ε δ * (c / n) / (homAuxPenalty N c ε δ + c / n))
    (hS0 : ((c * δ ^ 2 / d) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
      normFn ((c * δ ^ 2 / d) • 1) = δ ^ 2) :
    let A : Matrix (Fin d) (Fin d) ℝ := s • 1
    let B : Matrix (Fin d) (Fin d) ℝ := 1 - A
    IsGreatest
      { y : ℝ | ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ),
          S₁.PosSemidef ∧ ‖μX - μZ‖ ^ 2 ≤ ε ^ 2 ∧ δ ^ 2 ≤ normFn S₁ ∧
          y = rawMomentMSE n N A B μX μZ S₁ S₁ / normFn S₁ } r := by
  intro A B
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hP : 0 < homAuxPenalty N c ε δ := homAuxPenalty_pos hN hc hε hδ
  have hQ : 0 ≤ c / n := div_nonneg hc (Nat.cast_pos.mpr hn).le
  have hr_eq : r = homAuxPenalty N c ε δ * (1 - s) ^ 2 + (c / n) * s ^ 2 := by
    rw [scalar_quad_min_eq (add_pos_of_pos_of_nonneg hP hQ).ne', ← hs, sub_self,
      zero_pow two_ne_zero, mul_zero, add_zero, hr]
  refine ⟨?_, ?_⟩
  · let μZ : EuclideanSpace ℝ (Fin d) := ε • EuclideanSpace.single ⟨0, hd⟩ 1
    have hμZ : ‖(0 : EuclideanSpace ℝ (Fin d)) - μZ‖ ^ 2 = ε ^ 2 := by
      rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε, mul_pow,
        norm_single_zero hd, one_pow, mul_one]
    have hX_tr : ((c * δ ^ 2 / d) • (1 : Matrix (Fin d) (Fin d) ℝ)).trace = c * δ ^ 2 := by
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        div_mul_cancel₀ _ hd'.ne']
    refine ⟨0, μZ, (c * δ ^ 2 / d) • 1, hS0.1, hμZ.le, hS0.2.symm.le, ?_⟩
    rw [rawMomentMSE_scalar_eq, hμZ, hX_tr, hS0.2, hr_eq, homAuxPenalty_def]
    field_simp [hδ.ne', (Nat.cast_pos.mpr hn).ne', (Nat.cast_pos.mpr hN).ne']; ring
  · rintro _ ⟨μX, μZ, S₁, hX, hμ, hν, rfl⟩
    rw [hr_eq]; exact homoscedastic_scalar_le hN hδ hμ hν (htr S₁ hX)

private lemma exists_homoscedastic_gt_gen {d n N : ℕ} {c ε δ s r : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ)
    {normFn : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hs : s = homAuxPenalty N c ε δ / (homAuxPenalty N c ε δ + c / n))
    (hr : r = homAuxPenalty N c ε δ * (c / n) / (homAuxPenalty N c ε δ + c / n))
    (hS0 : ((c * δ ^ 2 / d) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
      normFn ((c * δ ^ 2 / d) • 1) = δ ^ 2)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A ≠ s • 1) :
    ∃ (μZ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ),
      S₁.PosSemidef ∧ ‖μZ‖ ^ 2 ≤ ε ^ 2 ∧ δ ^ 2 ≤ normFn S₁ ∧
      r < rawMomentMSE n N A (1 - A) 0 μZ S₁ S₁ / normFn S₁ := by
  have hP0 := auxShiftQuad_zero_of_nonneg N hc.le ε δ
  have hA' : A ≠ (auxShiftQuad N c ε δ 0 / (auxShiftQuad N c ε δ 0 + c / n)) • 1 := by
    rwa [hP0, ← hs]
  obtain ⟨μZ, hμZ, -, hgt⟩ :=
    isotropic_witness_mse_gt_of_ne_smul_one hd hn hN hc hδ ⟨le_rfl, hε.le⟩ A hA'
  refine ⟨μZ, (c * δ ^ 2 / d) • 1, hS0.1, by linarith, hS0.2.symm.le, ?_⟩
  rw [hS0.2, hr, ← hP0]
  simpa only [zero_div, add_zero, one_pow, one_smul] using hgt

private lemma isGreatest_unrestricted_gen {d n N : ℕ} {c ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ)
    {normFn : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (htr : ∀ S₁ : Matrix (Fin d) (Fin d) ℝ, S₁.PosSemidef → S₁.trace ≤ c * normFn S₁)
    (hS0 : ((c * δ ^ 2 / d) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
      normFn ((c * δ ^ 2 / d) • 1) = δ ^ 2) :
    let s := exactOptWeightGen n N c ε δ
    let A : Matrix (Fin d) (Fin d) ℝ := s • 1
    let B : Matrix (Fin d) (Fin d) ℝ := 1 - A
    IsGreatest
      { y : ℝ | ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ),
          S₁.PosSemidef ∧ S₂.PosSemidef ∧
          TauCeti.gaussianWassersteinSq μX μZ S₁ S₂ ≤ ε ^ 2 ∧ δ ^ 2 ≤ normFn S₁ ∧
          y = rawMomentMSE n N A B μX μZ S₁ S₂ / normFn S₁ }
      (exactOptRiskGen n N c ε δ) := by
  intro s A B
  have hP : 0 < exactAuxPenalty N c ε δ := exactAuxPenalty_pos hN hc hε hδ
  have hQ : 0 < c / n := div_pos hc (Nat.cast_pos.mpr hn)
  obtain ⟨μZ, S₂, hZ, hw, heq⟩ := exists_unrestricted_scalar_witness hd hn hN hc hε hδ
  refine ⟨⟨0, μZ, (c * δ ^ 2 / d) • 1, S₂, hS0.1, hZ, hw, hS0.2.symm.le, ?_⟩, ?_⟩
  · rw [hS0.2]; exact heq.symm
  · rintro _ ⟨μX, μZ', S₁, S₂', hX, hZ', hw', hν, rfl⟩
    have hr_eq : exactOptRiskGen n N c ε δ =
        exactAuxPenalty N c ε δ * (1 - s) ^ 2 + (c / n) * s ^ 2 := by
      rw [scalar_quad_min_eq (add_pos hP hQ).ne', ← exactOptWeightGen_def, sub_self,
        zero_pow two_ne_zero, mul_zero, add_zero, exactOptRiskGen_def]
    rw [hr_eq]; exact unrestricted_scalar_le hN hc hε hδ hX hZ' hw' hν (htr S₁ hX)

private lemma exists_unrestricted_gt_gen {d n N : ℕ} {c ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ)
    {normFn : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hS0 : ((c * δ ^ 2 / d) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
      normFn ((c * δ ^ 2 / d) • 1) = δ ^ 2)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A ≠ exactOptWeightGen n N c ε δ • 1) :
    ∃ (μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ),
      S₁.PosSemidef ∧ S₂.PosSemidef ∧
      TauCeti.gaussianWassersteinSq 0 μZ S₁ S₂ ≤ ε ^ 2 ∧ δ ^ 2 ≤ normFn S₁ ∧
      exactOptRiskGen n N c ε δ <
        rawMomentMSE n N A (1 - A) 0 μZ S₁ S₂ / normFn S₁ := by
  obtain ⟨⟨u, hu, hu_eq⟩, -⟩ := isGreatest_auxShiftQuad_Icc hN hc hε hδ
  have hA' : A ≠ (auxShiftQuad N c ε δ u / (auxShiftQuad N c ε δ u + c / n)) • 1 := by
    rwa [hu_eq, ← exactOptWeightGen_def]
  obtain ⟨μZ, -, hw, hgt⟩ := isotropic_witness_mse_gt_of_ne_smul_one hd hn hN hc hδ hu A hA'
  let a : ℝ := 1 + u / (Real.sqrt c * δ)
  refine ⟨μZ, (c * δ ^ 2 / d) • 1, a ^ 2 • ((c * δ ^ 2 / d) • 1),
    hS0.1, hS0.1.smul (sq_nonneg a), hw.le, hS0.2.symm.le, ?_⟩
  rw [hS0.2, exactOptRiskGen_def, ← hu_eq]; exact hgt

/-- **Homoscedastic Frobenius saddle-point maximum**. -/
theorem isGreatest_homoscedastic_frobenius {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    let s := optWeightFrobenius d n N ε δ
    let A : Matrix (Fin d) (Fin d) ℝ := s • 1
    let B : Matrix (Fin d) (Fin d) ℝ := 1 - A
    IsGreatest
      { y : ℝ | ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ),
          S₁.PosSemidef ∧ ‖μX - μZ‖ ^ 2 ≤ ε ^ 2 ∧
          δ ^ 2 ≤ @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
            Matrix.frobeniusSeminormedAddCommGroup.toNorm S₁ ∧
          y = (‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
            (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * (Bᵀ * B * S₁).trace) /
            @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
              Matrix.frobeniusSeminormedAddCommGroup.toNorm S₁ }
      (optRiskFrobenius d n N ε δ) := by
  obtain ⟨hF_psd, hF_norm, -⟩ := isotropic_cov_norms hd δ
  exact isGreatest_homoscedastic_gen hd hn hN (Real.sqrt_nonneg d) hε hδ
    (fun S₁ _ ↦ trace_le_sqrt_dim_mul_frobeniusNorm S₁)
    (optWeightFrobenius_eq_homAuxPenalty d n N ε δ)
    (optRiskFrobenius_eq_homAuxPenalty hd hn hN hε hδ) ⟨hF_psd, hF_norm⟩

/-- **Homoscedastic Frobenius uniqueness** with `B = 1 - A`. -/
theorem exists_homoscedastic_gt_optRiskFrobenius {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A ≠ optWeightFrobenius d n N ε δ • 1) :
    ∃ (μZ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ),
      S₁.PosSemidef ∧ ‖μZ‖ ^ 2 ≤ ε ^ 2 ∧
      δ ^ 2 ≤ @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
        Matrix.frobeniusSeminormedAddCommGroup.toNorm S₁ ∧
      optRiskFrobenius d n N ε δ <
        (‖A.toEuclideanLin 0 + (1 - A).toEuclideanLin μZ - 0‖ ^ 2 +
          (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * ((1 - A)ᵀ * (1 - A) * S₁).trace) /
          @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
            Matrix.frobeniusSeminormedAddCommGroup.toNorm S₁ := by
  obtain ⟨hF_psd, hF_norm, -⟩ := isotropic_cov_norms hd δ
  exact exists_homoscedastic_gt_gen hd hn hN (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hε hδ
    (optWeightFrobenius_eq_homAuxPenalty d n N ε δ)
    (optRiskFrobenius_eq_homAuxPenalty hd hn hN hε hδ) ⟨hF_psd, hF_norm⟩ hA

/-- **Homoscedastic Frobenius arbitrary-pair uniqueness**. -/
theorem exists_homoscedastic_pair_gt_optRiskFrobenius {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ)
    {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : (A, B) ≠ (optWeightFrobenius d n N ε δ • 1, 1 - optWeightFrobenius d n N ε δ • 1)) :
    ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ),
      S₁.PosSemidef ∧ ‖μX - μZ‖ ^ 2 ≤ ε ^ 2 ∧
      δ ^ 2 ≤ @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
        Matrix.frobeniusSeminormedAddCommGroup.toNorm S₁ ∧
      optRiskFrobenius d n N ε δ <
        (‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
          (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * (Bᵀ * B * S₁).trace) /
          @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
            Matrix.frobeniusSeminormedAddCommGroup.toNorm S₁ := by
  obtain ⟨hF_psd, hF_norm, -⟩ := isotropic_cov_norms hd δ
  exact exists_homoscedastic_pair_of_ne hδ ⟨_, hF_psd, hF_norm⟩
    (fun _ hA ↦ exists_homoscedastic_gt_optRiskFrobenius hd hn hN hε hδ hA) hAB

/-- **Homoscedastic trace saddle-point maximum**. -/
theorem isGreatest_homoscedastic_trace {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    let s := optWeightTrace n N ε δ
    let A : Matrix (Fin d) (Fin d) ℝ := s • 1
    let B : Matrix (Fin d) (Fin d) ℝ := 1 - A
    IsGreatest
      { y : ℝ | ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ),
          S₁.PosSemidef ∧ ‖μX - μZ‖ ^ 2 ≤ ε ^ 2 ∧ δ ^ 2 ≤ S₁.trace ∧
          y = (‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
            (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * (Bᵀ * B * S₁).trace) / S₁.trace }
      (optRiskTrace n N ε δ) := by
  obtain ⟨-, -, hT_psd, hT_tr, -⟩ := isotropic_cov_norms hd δ
  exact isGreatest_homoscedastic_gen hd hn hN zero_le_one hε hδ
    (fun S₁ _ ↦ by rw [one_mul]) (optWeightTrace_eq_homAuxPenalty n N ε δ)
    (optRiskTrace_eq_homAuxPenalty hn hN hε hδ) ⟨hT_psd, hT_tr⟩

/-- **Homoscedastic trace uniqueness** with `B = 1 - A`. -/
theorem exists_homoscedastic_gt_optRiskTrace {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A ≠ optWeightTrace n N ε δ • 1) :
    ∃ (μZ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ),
      S₁.PosSemidef ∧ ‖μZ‖ ^ 2 ≤ ε ^ 2 ∧ δ ^ 2 ≤ S₁.trace ∧
      optRiskTrace n N ε δ <
        (‖A.toEuclideanLin 0 + (1 - A).toEuclideanLin μZ - 0‖ ^ 2 +
          (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * ((1 - A)ᵀ * (1 - A) * S₁).trace) /
          S₁.trace := by
  obtain ⟨-, -, hT_psd, hT_tr, -⟩ := isotropic_cov_norms hd δ
  exact exists_homoscedastic_gt_gen hd hn hN one_pos hε hδ
    (optWeightTrace_eq_homAuxPenalty n N ε δ) (optRiskTrace_eq_homAuxPenalty hn hN hε hδ)
    ⟨hT_psd, hT_tr⟩ hA

/-- **Homoscedastic trace arbitrary-pair uniqueness**. -/
theorem exists_homoscedastic_pair_gt_optRiskTrace {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ)
    {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : (A, B) ≠ (optWeightTrace n N ε δ • 1, 1 - optWeightTrace n N ε δ • 1)) :
    ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ),
      S₁.PosSemidef ∧ ‖μX - μZ‖ ^ 2 ≤ ε ^ 2 ∧ δ ^ 2 ≤ S₁.trace ∧
      optRiskTrace n N ε δ <
        (‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
          (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * (Bᵀ * B * S₁).trace) / S₁.trace := by
  obtain ⟨-, -, hT_psd, hT_tr, -⟩ := isotropic_cov_norms hd δ
  exact exists_homoscedastic_pair_of_ne hδ ⟨_, hT_psd, hT_tr⟩
    (fun _ hA ↦ exists_homoscedastic_gt_optRiskTrace hd hn hN hε hδ hA) hAB

/-- **Homoscedastic operator-norm saddle-point maximum**. -/
theorem isGreatest_homoscedastic_op {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    let s := optWeightOp d n N ε δ
    let A : Matrix (Fin d) (Fin d) ℝ := s • 1
    let B : Matrix (Fin d) (Fin d) ℝ := 1 - A
    IsGreatest
      { y : ℝ | ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ),
          S₁.PosSemidef ∧ ‖μX - μZ‖ ^ 2 ≤ ε ^ 2 ∧
          δ ^ 2 ≤ @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
            Matrix.instL2OpNormedAddCommGroup.toNorm S₁ ∧
          y = (‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
            (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * (Bᵀ * B * S₁).trace) /
            @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm S₁ }
      (optRiskOp d n N ε δ) := by
  obtain ⟨-, -, -, -, hO_psd, hO_norm⟩ := isotropic_cov_norms hd δ
  exact isGreatest_homoscedastic_gen hd hn hN (Nat.cast_nonneg d) hε hδ
    (fun _ hX ↦ trace_le_dim_mul_spectralNorm hX) (optWeightOp_eq_homAuxPenalty d n N ε δ)
    (optRiskOp_eq_homAuxPenalty hd hn hN hε hδ) ⟨hO_psd, hO_norm⟩

/-- **Homoscedastic operator-norm uniqueness** with `B = 1 - A`. -/
theorem exists_homoscedastic_gt_optRiskOp {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A ≠ optWeightOp d n N ε δ • 1) :
    ∃ (μZ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ),
      S₁.PosSemidef ∧ ‖μZ‖ ^ 2 ≤ ε ^ 2 ∧
      δ ^ 2 ≤ @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
        Matrix.instL2OpNormedAddCommGroup.toNorm S₁ ∧
      optRiskOp d n N ε δ <
        (‖A.toEuclideanLin 0 + (1 - A).toEuclideanLin μZ - 0‖ ^ 2 +
          (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * ((1 - A)ᵀ * (1 - A) * S₁).trace) /
          @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm S₁ := by
  obtain ⟨-, -, -, -, hO_psd, hO_norm⟩ := isotropic_cov_norms hd δ
  exact exists_homoscedastic_gt_gen hd hn hN (Nat.cast_pos.mpr hd) hε hδ
    (optWeightOp_eq_homAuxPenalty d n N ε δ) (optRiskOp_eq_homAuxPenalty hd hn hN hε hδ)
    ⟨hO_psd, hO_norm⟩ hA

/-- **Homoscedastic operator-norm arbitrary-pair uniqueness**. -/
theorem exists_homoscedastic_pair_gt_optRiskOp {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ)
    {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : (A, B) ≠ (optWeightOp d n N ε δ • 1, 1 - optWeightOp d n N ε δ • 1)) :
    ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ),
      S₁.PosSemidef ∧ ‖μX - μZ‖ ^ 2 ≤ ε ^ 2 ∧
      δ ^ 2 ≤ @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
        Matrix.instL2OpNormedAddCommGroup.toNorm S₁ ∧
      optRiskOp d n N ε δ <
        (‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
          (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * (Bᵀ * B * S₁).trace) /
          @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm S₁ := by
  obtain ⟨-, -, -, -, hO_psd, hO_norm⟩ := isotropic_cov_norms hd δ
  exact exists_homoscedastic_pair_of_ne hδ ⟨_, hO_psd, hO_norm⟩
    (fun _ hA ↦ exists_homoscedastic_gt_optRiskOp hd hn hN hε hδ hA) hAB

/-- **Unrestricted finite-`N` Frobenius saddle-point maximum**. -/
theorem isGreatest_unrestricted_frobenius {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    let s := exactOptWeightFrobenius d n N ε δ
    let A : Matrix (Fin d) (Fin d) ℝ := s • 1
    let B : Matrix (Fin d) (Fin d) ℝ := 1 - A
    IsGreatest
      { y : ℝ | ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ),
          S₁.PosSemidef ∧ S₂.PosSemidef ∧
          TauCeti.gaussianWassersteinSq μX μZ S₁ S₂ ≤ ε ^ 2 ∧
          δ ^ 2 ≤ @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
            Matrix.frobeniusSeminormedAddCommGroup.toNorm S₁ ∧
          y = (‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
            (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * (Bᵀ * B * S₂).trace) /
            @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
              Matrix.frobeniusSeminormedAddCommGroup.toNorm S₁ }
      (exactOptRiskFrobenius d n N ε δ) := by
  obtain ⟨hF_psd, hF_norm, -⟩ := isotropic_cov_norms hd δ
  exact isGreatest_unrestricted_gen hd hn hN (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hε hδ
    (fun S₁ _ ↦ trace_le_sqrt_dim_mul_frobeniusNorm S₁) ⟨hF_psd, hF_norm⟩

/-- **Unrestricted finite-`N` Frobenius uniqueness** with `B = 1 - A`. -/
theorem exists_unrestricted_gt_exactOptRiskFrobenius {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A ≠ exactOptWeightFrobenius d n N ε δ • 1) :
    ∃ (μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ),
      S₁.PosSemidef ∧ S₂.PosSemidef ∧
      TauCeti.gaussianWassersteinSq 0 μZ S₁ S₂ ≤ ε ^ 2 ∧
      δ ^ 2 ≤ @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
        Matrix.frobeniusSeminormedAddCommGroup.toNorm S₁ ∧
      exactOptRiskFrobenius d n N ε δ <
        (‖A.toEuclideanLin 0 + (1 - A).toEuclideanLin μZ - 0‖ ^ 2 +
          (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * ((1 - A)ᵀ * (1 - A) * S₂).trace) /
          @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
            Matrix.frobeniusSeminormedAddCommGroup.toNorm S₁ := by
  obtain ⟨hF_psd, hF_norm, -⟩ := isotropic_cov_norms hd δ
  exact exists_unrestricted_gt_gen hd hn hN (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hε hδ
    ⟨hF_psd, hF_norm⟩ hA

/-- **Unrestricted finite-`N` Frobenius arbitrary-pair uniqueness**. -/
theorem exists_unrestricted_pair_gt_exactOptRiskFrobenius {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ)
    {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : (A, B) ≠ (exactOptWeightFrobenius d n N ε δ • 1,
      1 - exactOptWeightFrobenius d n N ε δ • 1)) :
    ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ),
      S₁.PosSemidef ∧ S₂.PosSemidef ∧
      TauCeti.gaussianWassersteinSq μX μZ S₁ S₂ ≤ ε ^ 2 ∧
      δ ^ 2 ≤ @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
        Matrix.frobeniusSeminormedAddCommGroup.toNorm S₁ ∧
      exactOptRiskFrobenius d n N ε δ <
        (‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
          (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * (Bᵀ * B * S₂).trace) /
          @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
            Matrix.frobeniusSeminormedAddCommGroup.toNorm S₁ := by
  obtain ⟨hF_psd, hF_norm, -⟩ := isotropic_cov_norms hd δ
  exact exists_unrestricted_pair_of_ne hδ ⟨_, hF_psd, hF_norm⟩
    (fun _ hA ↦ exists_unrestricted_gt_exactOptRiskFrobenius hd hn hN hε hδ hA) hAB

/-- **Unrestricted finite-`N` trace saddle-point maximum**. -/
theorem isGreatest_unrestricted_trace {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    let s := exactOptWeightTrace n N ε δ
    let A : Matrix (Fin d) (Fin d) ℝ := s • 1
    let B : Matrix (Fin d) (Fin d) ℝ := 1 - A
    IsGreatest
      { y : ℝ | ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ),
          S₁.PosSemidef ∧ S₂.PosSemidef ∧
          TauCeti.gaussianWassersteinSq μX μZ S₁ S₂ ≤ ε ^ 2 ∧ δ ^ 2 ≤ S₁.trace ∧
          y = (‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
            (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * (Bᵀ * B * S₂).trace) / S₁.trace }
      (exactOptRiskTrace n N ε δ) := by
  obtain ⟨-, -, hT_psd, hT_tr, -⟩ := isotropic_cov_norms hd δ
  exact isGreatest_unrestricted_gen hd hn hN one_pos hε hδ
    (fun S₁ _ ↦ by rw [one_mul]) ⟨hT_psd, hT_tr⟩

/-- **Unrestricted finite-`N` trace uniqueness** with `B = 1 - A`. -/
theorem exists_unrestricted_gt_exactOptRiskTrace {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A ≠ exactOptWeightTrace n N ε δ • 1) :
    ∃ (μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ),
      S₁.PosSemidef ∧ S₂.PosSemidef ∧
      TauCeti.gaussianWassersteinSq 0 μZ S₁ S₂ ≤ ε ^ 2 ∧ δ ^ 2 ≤ S₁.trace ∧
      exactOptRiskTrace n N ε δ <
        (‖A.toEuclideanLin 0 + (1 - A).toEuclideanLin μZ - 0‖ ^ 2 +
          (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * ((1 - A)ᵀ * (1 - A) * S₂).trace) /
          S₁.trace := by
  obtain ⟨-, -, hT_psd, hT_tr, -⟩ := isotropic_cov_norms hd δ
  exact exists_unrestricted_gt_gen hd hn hN one_pos hε hδ ⟨hT_psd, hT_tr⟩ hA

/-- **Unrestricted finite-`N` trace arbitrary-pair uniqueness**. -/
theorem exists_unrestricted_pair_gt_exactOptRiskTrace {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ)
    {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : (A, B) ≠ (exactOptWeightTrace n N ε δ • 1, 1 - exactOptWeightTrace n N ε δ • 1)) :
    ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ),
      S₁.PosSemidef ∧ S₂.PosSemidef ∧
      TauCeti.gaussianWassersteinSq μX μZ S₁ S₂ ≤ ε ^ 2 ∧ δ ^ 2 ≤ S₁.trace ∧
      exactOptRiskTrace n N ε δ <
        (‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
          (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * (Bᵀ * B * S₂).trace) / S₁.trace := by
  obtain ⟨-, -, hT_psd, hT_tr, -⟩ := isotropic_cov_norms hd δ
  exact exists_unrestricted_pair_of_ne hδ ⟨_, hT_psd, hT_tr⟩
    (fun _ hA ↦ exists_unrestricted_gt_exactOptRiskTrace hd hn hN hε hδ hA) hAB

/-- **Unrestricted finite-`N` operator-norm saddle-point maximum**. -/
theorem isGreatest_unrestricted_op {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    let s := exactOptWeightOp d n N ε δ
    let A : Matrix (Fin d) (Fin d) ℝ := s • 1
    let B : Matrix (Fin d) (Fin d) ℝ := 1 - A
    IsGreatest
      { y : ℝ | ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ),
          S₁.PosSemidef ∧ S₂.PosSemidef ∧
          TauCeti.gaussianWassersteinSq μX μZ S₁ S₂ ≤ ε ^ 2 ∧
          δ ^ 2 ≤ @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
            Matrix.instL2OpNormedAddCommGroup.toNorm S₁ ∧
          y = (‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
            (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * (Bᵀ * B * S₂).trace) /
            @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
              Matrix.instL2OpNormedAddCommGroup.toNorm S₁ }
      (exactOptRiskOp d n N ε δ) := by
  obtain ⟨-, -, -, -, hO_psd, hO_norm⟩ := isotropic_cov_norms hd δ
  exact isGreatest_unrestricted_gen hd hn hN (Nat.cast_pos.mpr hd) hε hδ
    (fun _ hX ↦ trace_le_dim_mul_spectralNorm hX) ⟨hO_psd, hO_norm⟩

/-- **Unrestricted finite-`N` operator-norm uniqueness** with `B = 1 - A`. -/
theorem exists_unrestricted_gt_exactOptRiskOp {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A ≠ exactOptWeightOp d n N ε δ • 1) :
    ∃ (μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ),
      S₁.PosSemidef ∧ S₂.PosSemidef ∧
      TauCeti.gaussianWassersteinSq 0 μZ S₁ S₂ ≤ ε ^ 2 ∧
      δ ^ 2 ≤ @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
        Matrix.instL2OpNormedAddCommGroup.toNorm S₁ ∧
      exactOptRiskOp d n N ε δ <
        (‖A.toEuclideanLin 0 + (1 - A).toEuclideanLin μZ - 0‖ ^ 2 +
          (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * ((1 - A)ᵀ * (1 - A) * S₂).trace) /
          @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm S₁ := by
  obtain ⟨-, -, -, -, hO_psd, hO_norm⟩ := isotropic_cov_norms hd δ
  exact exists_unrestricted_gt_gen hd hn hN (Nat.cast_pos.mpr hd) hε hδ ⟨hO_psd, hO_norm⟩ hA

/-- **Unrestricted finite-`N` operator-norm arbitrary-pair uniqueness**. -/
theorem exists_unrestricted_pair_gt_exactOptRiskOp {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ)
    {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : (A, B) ≠ (exactOptWeightOp d n N ε δ • 1, 1 - exactOptWeightOp d n N ε δ • 1)) :
    ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ),
      S₁.PosSemidef ∧ S₂.PosSemidef ∧
      TauCeti.gaussianWassersteinSq μX μZ S₁ S₂ ≤ ε ^ 2 ∧
      δ ^ 2 ≤ @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
        Matrix.instL2OpNormedAddCommGroup.toNorm S₁ ∧
      exactOptRiskOp d n N ε δ <
        (‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
          (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * (Bᵀ * B * S₂).trace) /
          @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm S₁ := by
  obtain ⟨-, -, -, -, hO_psd, hO_norm⟩ := isotropic_cov_norms hd δ
  exact exists_unrestricted_pair_of_ne hδ ⟨_, hO_psd, hO_norm⟩
    (fun _ hA ↦ exists_unrestricted_gt_exactOptRiskOp hd hn hN hε hδ hA) hAB

end SaddlePointTheorems

end Papers.arxiv_2501_18095
