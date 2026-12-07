module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.QuicsortContractionSteps

/-!
# Exponential `L₂` Contractivity of the QUICSORT Integrator

This module completes Appendix B and Section 2.5 (`thm:main_contractivity_theorem`) of
`arXiv:2508.16485v1` under standing assumptions `(A.1)` and `(A.2)`, building on
`QuicsortContractionSteps.lean`:

* `thm:correction_mapping`: `O(h_n⁴)` bound for the splitting remainder `(X̄_n, V̄_n)`.
* `thm:main_contraction`: combined `L₂²` step contraction `(1 - 2 α h_n)` on `(0, 1]`.
* `thm:main_contractivity_theorem`: both the repaired `ℓ²` exponential contraction
  `√(‖W_{n+1}‖² + ‖Z_{n+1}‖²) ≤ e^{-α h_n} √(‖W_n‖² + ‖Z_n‖²)` and the `√2`-factor `ℓ¹` bound
  `‖W_{n+1}‖ + ‖Z_{n+1}‖ ≤ √2 e^{-α h_n} (‖W_n‖ + ‖Z_n‖)`.
* `thm:positive_contractivity_constant`: positivity of `α` for `γ² > ((3 + √3) / 2) u M₁`,
  `w = 0`, and sufficiently small `h_n > 0`.

## Source correspondence

* `thm:main_contractivity_theorem`, `thm:correction_mapping`, `thm:main_contraction`, and
  `thm:positive_contractivity_constant` (Appendix B) in `arXiv:2508.16485v1`.

## Formalization notes

* In `thm:main_contractivity_theorem`, the compiled display omits the `√2` Cauchy–Schwarz factor
  when converting from `‖W_{n+1}‖_{L₂}² + ‖Z_{n+1}‖_{L₂}²` to `‖W_{n+1}‖_{L₂} + ‖Z_{n+1}‖_{L₂}`.
  We prove both the exact `ℓ²` exponential contraction (without `√2`) and the `√2`-factor `ℓ¹`
  form, and refute the `√2`-free `ℓ¹` bound for an actual `quicsortNext` step in
  `erratum_quicsortNext_contractivity_omits_sqrt_two`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Correction Term Bound (`thm:correction_mapping`) -/

section CorrectionMapping

/-- Explicit positive `O(h⁴)` constant `K₃ > 0` in `thm:correction_mapping`. -/
def quicsortCorrK (γ u M₁ w : ℝ) : ℝ :=
  16 * γ ^ 2 * u ^ 2 * M₁ ^ 2 * (1 + γ) ^ 2 / (γ - 2 * w) ^ 2 + 1

theorem quicsortCorrK_def (γ u M₁ w : ℝ) :
    quicsortCorrK γ u M₁ w =
      16 * γ ^ 2 * u ^ 2 * M₁ ^ 2 * (1 + γ) ^ 2 / (γ - 2 * w) ^ 2 + 1 := by
  rw [quicsortCorrK]

theorem quicsortCorrK_pos (γ u M₁ w : ℝ) : 0 < quicsortCorrK γ u M₁ w := by
  rw [quicsortCorrK_def]
  have h1 : 0 ≤ 16 * γ ^ 2 * u ^ 2 * M₁ ^ 2 * (1 + γ) ^ 2 / (γ - 2 * w) ^ 2 := by positivity
  linarith

/-- Pointwise `O(h⁴)` bound for the splitting correction (`thm:correction_mapping`). -/
theorem quicsortCorrection_coord_sq_le {d : ℕ} {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha2 : HasPotentialA2 M₁ f) {γ u w h : ℝ} (hu : 0 ≤ u) (hw0 : 0 ≤ w) (hw : w < γ / 2)
    (hh0 : 0 < h) (hh1 : h ≤ 1) (X V Y U W H K : EuclideanSpace ℝ (Fin d)) :
    let cX := quicsortCorrection f γ u h X V W H K
    let cY := quicsortCorrection f γ u h Y U W H K
    ‖coordW w cX.1 cX.2 cY.1 cY.2‖ ^ 2 + ‖coordZ (γ - w) cX.1 cX.2 cY.1 cY.2‖ ^ 2 ≤
      quicsortCorrK γ u M₁ w * h ^ 4 *
        (‖coordW w X V Y U‖ ^ 2 + ‖coordZ (γ - w) X V Y U‖ ^ 2) := by
  intro cX cY
  have hγ : 0 < γ := by linarith
  have hM : 0 ≤ M₁ := ha2.nonneg
  set z := γ - w
  set δ := z - w
  have hδ : 0 < δ := by dsimp only [δ, z]; linarith
  have hwz : w ≤ z := by dsimp only [z]; linarith
  have hzγ : z ≤ γ := by dsimp only [z]; linarith
  set X₁ := quicsortSplitX1 γ u h X V W H K
  set Y₁ := quicsortSplitX1 γ u h Y U W H K
  set gdiff := gradient f X₁ - gradient f Y₁
  set kX := (1 / (2 * γ)) * (1 - phiFn γ h 0 (1 / 3 : ℝ) -
    phiFn γ h 0 (1 / 3 + lambdaMinus) + phiFn γ h 0 lambdaPlus) * u * h
  set kV := (1 / 2 : ℝ) * (phiFn γ h 0 (1 / 3 + lambdaMinus) - phiFn γ h 0 lambdaPlus) * u * h
  have hcX_sub : cX.1 - cY.1 = kX • gdiff := by
    simp only [cX, cY, quicsortCorrection_fst, quicsortCorrX_def, X₁, Y₁, gdiff, kX]; module
  have hcV_sub : cX.2 - cY.2 = kV • gdiff := by
    simp only [cX, cY, quicsortCorrection_snd, quicsortCorrV_def, X₁, Y₁, gdiff, kV]; module
  have h01 : |1 - phiFn γ h 0 (1 / 3 : ℝ)| ≤ (1 / 3 : ℝ) * γ * h := by
    rw [abs_sub_comm]; exact abs_phiFn_zero_sub_one_le hγ hh0.le (by norm_num)
  have h02 : |1 - phiFn γ h 0 (1 / 3 + lambdaMinus)| ≤ (1 / 3 + lambdaMinus) * γ * h := by
    rw [abs_sub_comm]
    exact abs_phiFn_zero_sub_one_le hγ hh0.le (add_nonneg (by norm_num) lambdaMinus_pos.le)
  have h03 : |1 - phiFn γ h 0 lambdaPlus| ≤ lambdaPlus * γ * h := by
    rw [abs_sub_comm]; exact abs_phiFn_zero_sub_one_le hγ hh0.le lambdaPlus_pos.le
  have hdiff0 : |phiFn γ h 0 (1 / 3 + lambdaMinus) - phiFn γ h 0 lambdaPlus| ≤ 2 * γ * h := by
    rw [show phiFn γ h 0 (1 / 3 + lambdaMinus) - phiFn γ h 0 lambdaPlus =
      (1 - phiFn γ h 0 lambdaPlus) - (1 - phiFn γ h 0 (1 / 3 + lambdaMinus)) by ring]
    refine (abs_sub _ _).trans ?_
    nlinarith [lambdaPlus_add_lambdaMinus, mul_nonneg hγ.le hh0.le]
  have hkX_le : |kX| ≤ u * h ^ 2 := by
    have hnum : |1 - phiFn γ h 0 (1 / 3 : ℝ) - phiFn γ h 0 (1 / 3 + lambdaMinus) +
        phiFn γ h 0 lambdaPlus| ≤ 2 * γ * h := by
      rw [show 1 - phiFn γ h 0 (1 / 3 : ℝ) - phiFn γ h 0 (1 / 3 + lambdaMinus) +
          phiFn γ h 0 lambdaPlus = (1 - phiFn γ h 0 (1 / 3 : ℝ)) +
          (1 - phiFn γ h 0 (1 / 3 + lambdaMinus)) - (1 - phiFn γ h 0 lambdaPlus) by ring]
      have ht1 := abs_sub ((1 - phiFn γ h 0 (1 / 3 : ℝ)) +
        (1 - phiFn γ h 0 (1 / 3 + lambdaMinus))) (1 - phiFn γ h 0 lambdaPlus)
      have ht2 := abs_add_le (1 - phiFn γ h 0 (1 / 3 : ℝ))
        (1 - phiFn γ h 0 (1 / 3 + lambdaMinus))
      nlinarith [lambdaPlus_add_lambdaMinus, mul_nonneg hγ.le hh0.le]
    rw [show kX = (1 / (2 * γ)) * (1 - phiFn γ h 0 (1 / 3 : ℝ) -
        phiFn γ h 0 (1 / 3 + lambdaMinus) + phiFn γ h 0 lambdaPlus) * (u * h) by
      dsimp only [kX]; ring, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * γ)), abs_of_nonneg (mul_nonneg hu hh0.le)]
    calc (1 / (2 * γ)) * |1 - phiFn γ h 0 (1 / 3 : ℝ) - phiFn γ h 0 (1 / 3 + lambdaMinus) +
          phiFn γ h 0 lambdaPlus| * (u * h)
        ≤ (1 / (2 * γ)) * (2 * γ * h) * (u * h) := by gcongr
      _ = u * h ^ 2 := by field_simp
  have hkV_le : |kV| ≤ γ * u * h ^ 2 := by
    rw [show kV = (1 / 2 : ℝ) * (phiFn γ h 0 (1 / 3 + lambdaMinus) -
        phiFn γ h 0 lambdaPlus) * (u * h) by dsimp only [kV]; ring, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (mul_nonneg hu hh0.le)]
    calc (1 / 2 : ℝ) * |phiFn γ h 0 (1 / 3 + lambdaMinus) - phiFn γ h 0 lambdaPlus| * (u * h)
        ≤ (1 / 2 : ℝ) * (2 * γ * h) * (u * h) := by gcongr
      _ = γ * u * h ^ 2 := by ring
  have hwk_le : ∀ c : ℝ, 0 ≤ c → c ≤ γ → |c * kX + kV| ≤ 2 * γ * u * h ^ 2 := fun c hc0 hcγ ↦ by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hc0]
    nlinarith [mul_le_mul_of_nonneg_left hkX_le hc0,
      mul_le_mul_of_nonneg_right hcγ (mul_nonneg hu (sq_nonneg h))]
  set WW := coordW w X V Y U
  set ZZ := coordZ z X V Y U
  have hX1 : X₁ - Y₁ = (X - Y) + phiFn γ h 1 lambdaMinus • (V - U) := by
    simp only [X₁, Y₁, quicsortSplitX1_def, quicsortSplitV1_def, quicsortC_def]; module
  have hXY_bd : ‖X - Y‖ ≤ δ⁻¹ * (‖WW‖ + ‖ZZ‖) := by
    rw [sub_X_eq_coord hδ.ne' X V Y U, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
    exact mul_le_mul_of_nonneg_left (by simpa only [add_comm] using norm_sub_le ZZ WW)
      (inv_nonneg.mpr hδ.le)
  have hVU_bd : ‖V - U‖ ≤ δ⁻¹ * (γ * (‖WW‖ + ‖ZZ‖)) := by
    rw [sub_V_eq_coord hδ.ne' X V Y U, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le)
    calc ‖z • WW - w • ZZ‖ ≤ ‖z • WW‖ + ‖w • ZZ‖ := norm_sub_le _ _
      _ = z * ‖WW‖ + w * ‖ZZ‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (le_trans hw0 hwz), Real.norm_of_nonneg hw0]
      _ ≤ γ * ‖WW‖ + γ * ‖ZZ‖ := by gcongr; linarith
      _ = γ * (‖WW‖ + ‖ZZ‖) := by ring
  have hφm_le : |phiFn γ h 1 lambdaMinus| ≤ 1 := by
    have h1 := abs_phiFn_one_le hγ hh0.le lambdaMinus_pos.le
    nlinarith [lambdaMinus_lt_one]
  have hg_bd : ‖gdiff‖ ≤ M₁ * (1 + γ) / δ * (‖WW‖ + ‖ZZ‖) := by
    refine (ha2.lipschitz X₁ Y₁).trans ?_
    rw [hX1]
    have h1 : ‖(X - Y) + phiFn γ h 1 lambdaMinus • (V - U)‖ ≤ ‖X - Y‖ + ‖V - U‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [mul_le_mul_of_nonneg_right hφm_le (norm_nonneg (V - U))]
    calc M₁ * ‖(X - Y) + phiFn γ h 1 lambdaMinus • (V - U)‖
        ≤ M₁ * (‖X - Y‖ + ‖V - U‖) := mul_le_mul_of_nonneg_left h1 hM
      _ ≤ M₁ * (δ⁻¹ * (‖WW‖ + ‖ZZ‖) + δ⁻¹ * (γ * (‖WW‖ + ‖ZZ‖))) :=
          mul_le_mul_of_nonneg_left (add_le_add hXY_bd hVU_bd) hM
      _ = M₁ * (1 + γ) / δ * (‖WW‖ + ‖ZZ‖) := by rw [div_eq_mul_inv]; ring
  have hout : ∀ c : ℝ, 0 ≤ c → c ≤ γ → ‖c • (cX.1 - cY.1) + (cX.2 - cY.2)‖ ^ 2 ≤
      8 * γ ^ 2 * u ^ 2 * M₁ ^ 2 * (1 + γ) ^ 2 / δ ^ 2 * h ^ 4 * (‖WW‖ ^ 2 + ‖ZZ‖ ^ 2) := by
    intro c hc0 hcγ
    rw [hcX_sub, hcV_sub, smul_smul, ← add_smul, norm_smul, Real.norm_eq_abs]
    have hnorm := mul_le_mul (hwk_le c hc0 hcγ) hg_bd (norm_nonneg _) (by positivity)
    have hsq := pow_le_pow_left₀ (by positivity) hnorm 2
    have hsum_sq : (‖WW‖ + ‖ZZ‖) ^ 2 ≤ 2 * (‖WW‖ ^ 2 + ‖ZZ‖ ^ 2) := by
      nlinarith [sq_nonneg (‖WW‖ - ‖ZZ‖)]
    calc (|c * kX + kV| * ‖gdiff‖) ^ 2
        ≤ ((2 * γ * u * h ^ 2) * (M₁ * (1 + γ) / δ * (‖WW‖ + ‖ZZ‖))) ^ 2 := hsq
      _ = 4 * γ ^ 2 * u ^ 2 * M₁ ^ 2 * (1 + γ) ^ 2 / δ ^ 2 * h ^ 4 * (‖WW‖ + ‖ZZ‖) ^ 2 := by
          ring
      _ ≤ 4 * γ ^ 2 * u ^ 2 * M₁ ^ 2 * (1 + γ) ^ 2 / δ ^ 2 * h ^ 4 *
            (2 * (‖WW‖ ^ 2 + ‖ZZ‖ ^ 2)) := by gcongr
      _ = 8 * γ ^ 2 * u ^ 2 * M₁ ^ 2 * (1 + γ) ^ 2 / δ ^ 2 * h ^ 4 *
            (‖WW‖ ^ 2 + ‖ZZ‖ ^ 2) := by ring
  have hW_out := hout w hw0 (le_trans hwz hzγ)
  have hZ_out := hout z (le_trans hw0 hwz) hzγ
  rw [← coordW_eq w cX.1 cX.2 cY.1 cY.2] at hW_out
  rw [← coordZ_eq z cX.1 cX.2 cY.1 cY.2] at hZ_out
  have hadd := add_le_add hW_out hZ_out
  have hδ_eq : δ = γ - 2 * w := by simp only [δ, z]; ring
  rw [hδ_eq] at hadd
  have hadd' : ‖coordW w cX.1 cX.2 cY.1 cY.2‖ ^ 2 + ‖coordZ z cX.1 cX.2 cY.1 cY.2‖ ^ 2 ≤
      16 * γ ^ 2 * u ^ 2 * M₁ ^ 2 * (1 + γ) ^ 2 / (γ - 2 * w) ^ 2 * h ^ 4 *
        (‖WW‖ ^ 2 + ‖ZZ‖ ^ 2) :=
    hadd.trans_eq (by ring)
  have hK_le : 16 * γ ^ 2 * u ^ 2 * M₁ ^ 2 * (1 + γ) ^ 2 / (γ - 2 * w) ^ 2 * h ^ 4 *
      (‖WW‖ ^ 2 + ‖ZZ‖ ^ 2) ≤ quicsortCorrK γ u M₁ w * h ^ 4 * (‖WW‖ ^ 2 + ‖ZZ‖ ^ 2) := by
    rw [quicsortCorrK_def]
    have hnn : 0 ≤ h ^ 4 * (‖WW‖ ^ 2 + ‖ZZ‖ ^ 2) := by positivity
    nlinarith
  exact hadd'.trans hK_le

/-- `L₂` `O(h⁴)` bound for the splitting correction (`thm:correction_mapping`). -/
theorem lpNorm_quicsortCorrection_coord_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    {γ u w h : ℝ} (hu : 0 ≤ u) (hw0 : 0 ≤ w) (hw : w < γ / 2) (hh0 : 0 < h) (hh1 : h ≤ 1)
    {X V Y U W H K : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hV : AEStronglyMeasurable V P)
    (hY : AEStronglyMeasurable Y P) (hU : AEStronglyMeasurable U P)
    (hW : AEStronglyMeasurable W P) (hH : AEStronglyMeasurable H P)
    (hK : AEStronglyMeasurable K P)
    (hW_mem : MemLp (fun ω ↦ coordW w (X ω) (V ω) (Y ω) (U ω)) 2 P)
    (hZ_mem : MemLp (fun ω ↦ coordZ (γ - w) (X ω) (V ω) (Y ω) (U ω)) 2 P) :
    let cX := fun ω ↦ quicsortCorrection f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)
    let cY := fun ω ↦ quicsortCorrection f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω)
    lpNorm (fun ω ↦ coordW w (cX ω).1 (cX ω).2 (cY ω).1 (cY ω).2) 2 P ^ 2 +
        lpNorm (fun ω ↦ coordZ (γ - w) (cX ω).1 (cX ω).2 (cY ω).1 (cY ω).2) 2 P ^ 2 ≤
      quicsortCorrK γ u M₁ w * h ^ 4 *
        (lpNorm (fun ω ↦ coordW w (X ω) (V ω) (Y ω) (U ω)) 2 P ^ 2 +
          lpNorm (fun ω ↦ coordZ (γ - w) (X ω) (V ω) (Y ω) (U ω)) 2 P ^ 2) := by
  intro cX cY
  have hcX := aestronglyMeasurable_quicsortCorrection ha2 γ u h hX hV hW hH hK
  have hcY := aestronglyMeasurable_quicsortCorrection ha2 γ u h hY hU hW hH hK
  exact (lift_pair_lpNorm_sq (mul_nonneg (quicsortCorrK_pos γ u M₁ w).le (by positivity))
    (aestronglyMeasurable_coordW w hcX.fst hcX.snd hcY.fst hcY.snd)
    (aestronglyMeasurable_coordZ (γ - w) hcX.fst hcX.snd hcY.fst hcY.snd)
    hW_mem hZ_mem fun ω ↦
      quicsortCorrection_coord_sq_le ha2 hu hw0 hw hh0 hh1
        (X ω) (V ω) (Y ω) (U ω) (W ω) (H ω) (K ω)).2.2

end CorrectionMapping

/-! ### Main Contraction, Exponential Contractivity, and Positivity (`thm:main_contraction`,
`thm:main_contractivity_theorem`, `thm:positive_contractivity_constant`) -/

section MainContraction

/-- Leading `O(1)` contraction rate in `thm:main_contraction` and
`thm:main_contractivity_theorem`. -/
def quicsortContractRate0 (γ u m M₁ w : ℝ) : ℝ :=
  let z := γ - w
  min (z ^ 2 - u * M₁)
      (min (u * m - w ^ 2) ((lambdaMinus * z ^ 2 - lambdaPlus * w ^ 2) -
        (1 / 2 : ℝ) * u * (M₁ - m))) / (z - w)

theorem quicsortContractRate0_def (γ u m M₁ w : ℝ) :
    quicsortContractRate0 γ u m M₁ w =
      min ((γ - w) ^ 2 - u * M₁)
          (min (u * m - w ^ 2)
            ((lambdaMinus * (γ - w) ^ 2 - lambdaPlus * w ^ 2) -
              (1 / 2 : ℝ) * u * (M₁ - m))) / (γ - 2 * w) := by
  rw [quicsortContractRate0]; ring_nf

/-- Explicit positive `O(h)` penalty constant `K > 0` in `thm:main_contraction`. -/
def quicsortContractK (γ u m M₁ w : ℝ) : ℝ :=
  let a1 := quicsortMap1Rate0 γ u m M₁ w
  let a2 := quicsortMap2Rate0 γ u m M₁ w
  let K1 := quicsortMap1K γ u m M₁ w
  let K2 := quicsortMap2K γ u m M₁ w
  let K3 := quicsortCorrK γ u M₁ w
  let α₀ := quicsortContractRate0 γ u m M₁ w
  (1 + |a1| + K1) * (1 + |a2| + K2) + K1 + K2 + (|a1| + K1) * (|a2| + K2) +
    2 * K3 + 2 * α₀ ^ 2 + 1

theorem quicsortContractK_def (γ u m M₁ w : ℝ) :
    quicsortContractK γ u m M₁ w =
      let a1 := quicsortMap1Rate0 γ u m M₁ w
      let a2 := quicsortMap2Rate0 γ u m M₁ w
      let K1 := quicsortMap1K γ u m M₁ w
      let K2 := quicsortMap2K γ u m M₁ w
      let K3 := quicsortCorrK γ u M₁ w
      let α₀ := quicsortContractRate0 γ u m M₁ w
      (1 + |a1| + K1) * (1 + |a2| + K2) + K1 + K2 + (|a1| + K1) * (|a2| + K2) +
        2 * K3 + 2 * α₀ ^ 2 + 1 := by
  rw [quicsortContractK]

theorem quicsortContractK_pos {γ u m M₁ w : ℝ} (hu : 0 ≤ u) (hM : 0 ≤ M₁) (hw0 : 0 ≤ w)
    (hw : w < γ / 2) : 0 < quicsortContractK γ u m M₁ w := by
  rw [quicsortContractK]
  have hK1 := (quicsortMap1K_pos (m := m) hu hM hw0 hw).le
  have hK2 := (quicsortMap2K_pos (m := m) hu hM hw0 hw).le
  have hK3 := (quicsortCorrK_pos γ u M₁ w).le
  positivity

/-- Step-size-dependent contractivity rate `α` in `thm:main_contraction` and
`thm:main_contractivity_theorem`. -/
def quicsortContractRate (γ u m M₁ w h : ℝ) : ℝ :=
  quicsortContractRate0 γ u m M₁ w - quicsortContractK γ u m M₁ w * h

theorem quicsortContractRate_def (γ u m M₁ w h : ℝ) :
    quicsortContractRate γ u m M₁ w h =
      quicsortContractRate0 γ u m M₁ w - quicsortContractK γ u m M₁ w * h := by
  rw [quicsortContractRate]

private lemma quicsortMap1Rate0_add_quicsortMap2Rate0 {γ u m M₁ w : ℝ} :
    quicsortMap1Rate0 γ u m M₁ w + quicsortMap2Rate0 γ u m M₁ w =
      2 * quicsortContractRate0 γ u m M₁ w := by
  rw [quicsortMap1Rate0_def, quicsortMap2Rate0_def, quicsortContractRate0]
  set z := γ - w
  set a1 := 2 * lambdaPlus * z ^ 2 - u * M₁
  set b1 := u * m - 2 * lambdaPlus * w ^ 2
  set a2 := 2 * lambdaMinus * z ^ 2 - u * M₁
  set b2 := u * m - 2 * lambdaMinus * w ^ 2
  set t1 := z ^ 2 - u * M₁
  set t2 := u * m - w ^ 2
  set t3 := lambdaMinus * z ^ 2 - lambdaPlus * w ^ 2 - (1 / 2 : ℝ) * u * (M₁ - m)
  have hs1 : a1 + a2 = 2 * t1 := by
    calc a1 + a2 = 2 * (lambdaPlus + lambdaMinus) * z ^ 2 - 2 * u * M₁ := by
          dsimp only [a1, a2]; ring
      _ = 2 * t1 := by rw [lambdaPlus_add_lambdaMinus]; dsimp only [t1]; ring
  have hs2 : b1 + b2 = 2 * t2 := by
    calc b1 + b2 = 2 * u * m - 2 * (lambdaPlus + lambdaMinus) * w ^ 2 := by
          dsimp only [b1, b2]; ring
      _ = 2 * t2 := by rw [lambdaPlus_add_lambdaMinus]; dsimp only [t2]; ring
  have hs3 : b1 + a2 = 2 * t3 := by dsimp only [b1, a2, t3]; ring
  have hs4 : 2 * t3 ≤ a1 + b2 := by
    have hdiff : 0 ≤ (lambdaPlus - lambdaMinus) * (z ^ 2 + w ^ 2) :=
      mul_nonneg (sub_nonneg.mpr lambdaMinus_lt_lambdaPlus.le)
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
    dsimp only [a1, b2, t3]; linarith
  have hnum : a1 ⊓ b1 + a2 ⊓ b2 = 2 * (t1 ⊓ (t2 ⊓ t3)) := by
    apply le_antisymm
    · rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      refine le_min ?_ (le_min ?_ ?_)
      · linarith [min_le_left a1 b1, min_le_left a2 b2]
      · linarith [min_le_right a1 b1, min_le_right a2 b2]
      · linarith [min_le_right a1 b1, min_le_left a2 b2]
    · rcases le_total a1 b1 with h1 | h1 <;> rcases le_total a2 b2 with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]
        linarith [min_le_left t1 (t2 ⊓ t3)]
      · rw [min_eq_left h1, min_eq_right h2]
        have h3 := min_le_right t2 t3
        have h4 := min_le_right t1 (t2 ⊓ t3)
        linarith
      · rw [min_eq_right h1, min_eq_left h2]
        have h3 := min_le_right t2 t3
        have h4 := min_le_right t1 (t2 ⊓ t3)
        linarith
      · rw [min_eq_right h1, min_eq_right h2]
        have h3 := min_le_left t2 t3
        have h4 := min_le_right t1 (t2 ⊓ t3)
        linarith
  rw [← add_div, hnum]; ring

theorem one_sub_two_mul_quicsortContractRate_mul_nonneg {γ u m M₁ w : ℝ}
    (hu : 0 ≤ u) (hM : 0 ≤ M₁) (hw0 : 0 ≤ w) (hw : w < γ / 2) (h : ℝ) :
    0 ≤ 1 - 2 * quicsortContractRate γ u m M₁ w h * h := by
  rw [quicsortContractRate_def, quicsortContractK]
  have hK1 := (quicsortMap1K_pos (m := m) hu hM hw0 hw).le
  have hK2 := (quicsortMap2K_pos (m := m) hu hM hw0 hw).le
  have hK3 := (quicsortCorrK_pos γ u M₁ w).le
  set α₀ := quicsortContractRate0 γ u m M₁ w
  set B := (1 + |quicsortMap1Rate0 γ u m M₁ w| + quicsortMap1K γ u m M₁ w) *
      (1 + |quicsortMap2Rate0 γ u m M₁ w| + quicsortMap2K γ u m M₁ w) +
    quicsortMap1K γ u m M₁ w + quicsortMap2K γ u m M₁ w +
    (|quicsortMap1Rate0 γ u m M₁ w| + quicsortMap1K γ u m M₁ w) *
      (|quicsortMap2Rate0 γ u m M₁ w| + quicsortMap2K γ u m M₁ w) + 2 * quicsortCorrK γ u M₁ w
  have hB : 0 ≤ B := by positivity
  have hsq : 0 ≤ (1 - α₀ * h) ^ 2 := sq_nonneg _
  have hrem : 0 ≤ (2 * B + 3 * α₀ ^ 2 + 2) * h ^ 2 := by positivity
  linarith [show 1 - 2 * (α₀ - (B + 2 * α₀ ^ 2 + 1) * h) * h =
    (1 - α₀ * h) ^ 2 + (2 * B + 3 * α₀ ^ 2 + 2) * h ^ 2 by ring]

/-- Pointwise `L₂²` step contraction (`thm:main_contraction`). -/
theorem quicsortNext_coord_sq_le {d : ℕ} {m M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u w h : ℝ} (hu : 0 ≤ u) (hw0 : 0 ≤ w) (hw : w < γ / 2) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (X V Y U W H K : EuclideanSpace ℝ (Fin d)) :
    let qX := quicsortNext f γ u h X V W H K
    let qY := quicsortNext f γ u h Y U W H K
    ‖coordW w qX.1 qX.2 qY.1 qY.2‖ ^ 2 + ‖coordZ (γ - w) qX.1 qX.2 qY.1 qY.2‖ ^ 2 ≤
      (1 - 2 * quicsortContractRate γ u m M₁ w h * h) *
        (‖coordW w X V Y U‖ ^ 2 + ‖coordZ (γ - w) X V Y U‖ ^ 2) := by
  intro qX qY
  have hγ : 0 < γ := by linarith
  have hM : 0 ≤ M₁ := ha2.nonneg
  set mX := quicsortSplit1 f γ u h X V W H K
  set mY := quicsortSplit1 f γ u h Y U W H K
  set sX := quicsortSplit2 f γ u h mX.1 mX.2 W H K
  set sY := quicsortSplit2 f γ u h mY.1 mY.2 W H K
  set cX := quicsortCorrection f γ u h X V W H K
  set cY := quicsortCorrection f γ u h Y U W H K
  have hqX_eq : qX = sX + cX := quicsortNext_eq_split_add_correction f hγ.ne' u h X V W H K
  have hqY_eq : qY = sY + cY := quicsortNext_eq_split_add_correction f hγ.ne' u h Y U W H K
  have hW_eq : coordW w qX.1 qX.2 qY.1 qY.2 =
      coordW w sX.1 sX.2 sY.1 sY.2 + coordW w cX.1 cX.2 cY.1 cY.2 := by
    rw [hqX_eq, hqY_eq, Prod.fst_add, Prod.snd_add, Prod.fst_add, Prod.snd_add, coordW_add]
  have hZ_eq : coordZ (γ - w) qX.1 qX.2 qY.1 qY.2 =
      coordZ (γ - w) sX.1 sX.2 sY.1 sY.2 + coordZ (γ - w) cX.1 cX.2 cY.1 cY.2 := by
    rw [hqX_eq, hqY_eq, Prod.fst_add, Prod.snd_add, Prod.fst_add, Prod.snd_add, coordZ_add]
  have hyoung : ∀ a b : EuclideanSpace ℝ (Fin d),
      ‖a + b‖ ^ 2 ≤ (1 + h ^ 2) * ‖a‖ ^ 2 + (1 + h ^ 2) / h ^ 2 * ‖b‖ ^ 2 := fun a b ↦ by
    have h1 := norm_add_sq_real a b
    have hcs := cauchy_schwarz_young (sq_pos_of_pos hh0) a b
    have h2 : 2 * ⟪a, b⟫ ≤ h ^ 2 * ‖a‖ ^ 2 + (1 / h ^ 2) * ‖b‖ ^ 2 := by
      linarith [show 2 * (h ^ 2 / 2 * ‖a‖ ^ 2 + 1 / (2 * h ^ 2) * ‖b‖ ^ 2) =
        h ^ 2 * ‖a‖ ^ 2 + 1 / h ^ 2 * ‖b‖ ^ 2 by field_simp]
    linarith [show (1 + h ^ 2) / h ^ 2 * ‖b‖ ^ 2 = (1 + 1 / h ^ 2) * ‖b‖ ^ 2 by field_simp; ring]
  have hyW := hyoung (coordW w sX.1 sX.2 sY.1 sY.2) (coordW w cX.1 cX.2 cY.1 cY.2)
  have hyZ := hyoung (coordZ (γ - w) sX.1 sX.2 sY.1 sY.2) (coordZ (γ - w) cX.1 cX.2 cY.1 cY.2)
  have h1 := quicsortSplit1_coord_sq_le ha1 ha2 hu hw0 hw hh0 hh1 X V Y U W H K
  have h2 := quicsortSplit2_coord_sq_le ha1 ha2 hu hw0 hw hh0 hh1 mX.1 mX.2 mY.1 mY.2 W H K
  have h3 := quicsortCorrection_coord_sq_le ha2 hu hw0 hw hh0 hh1 X V Y U W H K
  set α₁ := quicsortMap1Rate γ u m M₁ w h
  set α₂ := quicsortMap2Rate γ u m M₁ w h
  have hn2 : 0 ≤ 1 - α₂ * h := one_sub_quicsortMap2Rate_mul_nonneg hu hM hw0 hw h
  set S₀ := ‖coordW w X V Y U‖ ^ 2 + ‖coordZ (γ - w) X V Y U‖ ^ 2
  have hS₀ : 0 ≤ S₀ := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs_le : ‖coordW w sX.1 sX.2 sY.1 sY.2‖ ^ 2 +
        ‖coordZ (γ - w) sX.1 sX.2 sY.1 sY.2‖ ^ 2 ≤ (1 - α₁ * h) * (1 - α₂ * h) * S₀ := by
    have h12 := mul_le_mul_of_nonneg_left h1 hn2
    nlinarith
  have hc_le : (1 + h ^ 2) / h ^ 2 * (‖coordW w cX.1 cX.2 cY.1 cY.2‖ ^ 2 +
        ‖coordZ (γ - w) cX.1 cX.2 cY.1 cY.2‖ ^ 2) ≤
      (h ^ 2 + h ^ 4) * quicsortCorrK γ u M₁ w * S₀ := by
    have hdiv : (1 + h ^ 2) / h ^ 2 * (quicsortCorrK γ u M₁ w * h ^ 4 * S₀) =
        (h ^ 2 + h ^ 4) * quicsortCorrK γ u M₁ w * S₀ := by
      have hhne : h ^ 2 ≠ 0 := pow_ne_zero 2 hh0.ne'
      field_simp
    rw [← hdiv]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hcomb : ‖coordW w qX.1 qX.2 qY.1 qY.2‖ ^ 2 +
        ‖coordZ (γ - w) qX.1 qX.2 qY.1 qY.2‖ ^ 2 ≤
      ((1 + h ^ 2) * ((1 - α₁ * h) * (1 - α₂ * h)) +
        (h ^ 2 + h ^ 4) * quicsortCorrK γ u M₁ w) * S₀ := by
    rw [hW_eq, hZ_eq]
    have hm1 := mul_le_mul_of_nonneg_left hs_le (by positivity : 0 ≤ 1 + h ^ 2)
    linarith
  refine hcomb.trans (mul_le_mul_of_nonneg_right ?_ hS₀)
  set a1 := quicsortMap1Rate0 γ u m M₁ w
  set a2 := quicsortMap2Rate0 γ u m M₁ w
  set K1 := quicsortMap1K γ u m M₁ w
  set K2 := quicsortMap2K γ u m M₁ w
  set K3 := quicsortCorrK γ u M₁ w
  have hK1 : 0 ≤ K1 := (quicsortMap1K_pos (m := m) hu hM hw0 hw).le
  have hK2 : 0 ≤ K2 := (quicsortMap2K_pos (m := m) hu hM hw0 hw).le
  have hK3 : 0 ≤ K3 := (quicsortCorrK_pos γ u M₁ w).le
  have ha1_abs : |α₁| ≤ |a1| + K1 := by
    rw [show α₁ = a1 - K1 * h from quicsortMap1Rate_def ..]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hK1, abs_of_nonneg hh0.le]
    linarith [mul_le_mul_of_nonneg_left hh1 hK1]
  have ha2_abs : |α₂| ≤ |a2| + K2 := by
    rw [show α₂ = a2 - K2 * h from quicsortMap2Rate_def ..]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hK2, abs_of_nonneg hh0.le]
    linarith [mul_le_mul_of_nonneg_left hh1 hK2]
  have h1_α1 : 1 - α₁ * h ≤ 1 + |a1| + K1 := by
    have hle : -(α₁ * h) ≤ |α₁| * h := by
      have hn : -(α₁ * h) ≤ |α₁ * h| := neg_le_abs (α₁ * h)
      rwa [abs_mul, abs_of_nonneg hh0.le] at hn
    linarith [mul_le_mul_of_nonneg_right ha1_abs hh0.le,
      mul_le_mul_of_nonneg_left hh1 (add_nonneg (abs_nonneg a1) hK1)]
  have h1_α2 : 1 - α₂ * h ≤ 1 + |a2| + K2 := by
    have hle : -(α₂ * h) ≤ |α₂| * h := by
      have hn : -(α₂ * h) ≤ |α₂ * h| := neg_le_abs (α₂ * h)
      rwa [abs_mul, abs_of_nonneg hh0.le] at hn
    linarith [mul_le_mul_of_nonneg_right ha2_abs hh0.le,
      mul_le_mul_of_nonneg_left hh1 (add_nonneg (abs_nonneg a2) hK2)]
  have hprod_le : (1 - α₁ * h) * (1 - α₂ * h) ≤ (1 + |a1| + K1) * (1 + |a2| + K2) :=
    mul_le_mul h1_α1 h1_α2 hn2 (by positivity)
  have hα12_le : α₁ * α₂ ≤ (|a1| + K1) * (|a2| + K2) :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul ha1_abs ha2_abs (abs_nonneg _) (add_nonneg (abs_nonneg a1) hK1))
  have hh4_le : h ^ 4 ≤ h ^ 2 := by
    have hh2_le_one : h ^ 2 ≤ 1 := by nlinarith only [hh0, hh1]
    calc h ^ 4 = h ^ 2 * h ^ 2 := by ring
      _ ≤ 1 * h ^ 2 := mul_le_mul_of_nonneg_right hh2_le_one (sq_nonneg h)
      _ = h ^ 2 := one_mul _
  have h_id : (1 + h ^ 2) * ((1 - α₁ * h) * (1 - α₂ * h)) + (h ^ 2 + h ^ 4) * K3 =
      1 - (a1 + a2) * h +
        ((1 - α₁ * h) * (1 - α₂ * h) + K1 + K2 + α₁ * α₂) * h ^ 2 + (h ^ 2 + h ^ 4) * K3 := by
    simp only [α₁, α₂, quicsortMap1Rate_def, quicsortMap2Rate_def, a1, a2, K1, K2]; ring
  rw [h_id, quicsortMap1Rate0_add_quicsortMap2Rate0]
  have hq1 : ((1 - α₁ * h) * (1 - α₂ * h) + K1 + K2 + α₁ * α₂) * h ^ 2 ≤
      ((1 + |a1| + K1) * (1 + |a2| + K2) + K1 + K2 + (|a1| + K1) * (|a2| + K2)) * h ^ 2 := by
    gcongr
  have hq2 : (h ^ 2 + h ^ 4) * K3 ≤ (2 * K3) * h ^ 2 := by
    have hle : (h ^ 2 + h ^ 4) * K3 ≤ (2 * h ^ 2) * K3 :=
      mul_le_mul_of_nonneg_right (by linarith) hK3
    linarith
  have hq3 : 0 ≤ (2 * quicsortContractRate0 γ u m M₁ w ^ 2 + 1) * h ^ 2 := by positivity
  have hq1_nn : 0 ≤
      ((1 + |a1| + K1) * (1 + |a2| + K2) + K1 + K2 + (|a1| + K1) * (|a2| + K2)) * h ^ 2 := by
    positivity
  have hK3_nn : 0 ≤ (2 * K3) * h ^ 2 := by positivity
  linarith [show 1 - 2 * quicsortContractRate γ u m M₁ w h * h =
    1 - 2 * quicsortContractRate0 γ u m M₁ w * h +
      2 * (((1 + |a1| + K1) * (1 + |a2| + K2) + K1 + K2 + (|a1| + K1) * (|a2| + K2) +
        2 * K3) + 2 * quicsortContractRate0 γ u m M₁ w ^ 2 + 1) * h ^ 2 by
    simp only [quicsortContractRate_def, quicsortContractK, a1, a2, K1, K2, K3]; ring]

/-- `L₂²` step contraction (`thm:main_contraction`). -/
theorem lpNorm_quicsortNext_coord_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {m M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f)
    (ha2 : HasPotentialA2 M₁ f) {γ u w h : ℝ} (hu : 0 ≤ u) (hw0 : 0 ≤ w) (hw : w < γ / 2)
    (hh0 : 0 < h) (hh1 : h ≤ 1) {X V Y U W H K : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hV : AEStronglyMeasurable V P)
    (hY : AEStronglyMeasurable Y P) (hU : AEStronglyMeasurable U P)
    (hW : AEStronglyMeasurable W P) (hH : AEStronglyMeasurable H P)
    (hK : AEStronglyMeasurable K P)
    (hW_mem : MemLp (fun ω ↦ coordW w (X ω) (V ω) (Y ω) (U ω)) 2 P)
    (hZ_mem : MemLp (fun ω ↦ coordZ (γ - w) (X ω) (V ω) (Y ω) (U ω)) 2 P) :
    let qX := fun ω ↦ quicsortNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)
    let qY := fun ω ↦ quicsortNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω)
    lpNorm (fun ω ↦ coordW w (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P ^ 2 +
        lpNorm (fun ω ↦ coordZ (γ - w) (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P ^ 2 ≤
      (1 - 2 * quicsortContractRate γ u m M₁ w h * h) *
        (lpNorm (fun ω ↦ coordW w (X ω) (V ω) (Y ω) (U ω)) 2 P ^ 2 +
          lpNorm (fun ω ↦ coordZ (γ - w) (X ω) (V ω) (Y ω) (U ω)) 2 P ^ 2) := by
  intro qX qY
  have hqX := aestronglyMeasurable_quicsortNext ha2 γ u h hX hV hW hH hK
  have hqY := aestronglyMeasurable_quicsortNext ha2 γ u h hY hU hW hH hK
  exact (lift_pair_lpNorm_sq
    (one_sub_two_mul_quicsortContractRate_mul_nonneg hu ha2.nonneg hw0 hw h)
    (aestronglyMeasurable_coordW w hqX.fst hqX.snd hqY.fst hqY.snd)
    (aestronglyMeasurable_coordZ (γ - w) hqX.fst hqX.snd hqY.fst hqY.snd)
    hW_mem hZ_mem fun ω ↦
      quicsortNext_coord_sq_le ha1 ha2 hu hw0 hw hh0 hh1
        (X ω) (V ω) (Y ω) (U ω) (W ω) (H ω) (K ω)).2.2

/-- Repaired `ℓ²` exponential contractivity (`thm:main_contractivity_theorem`):
`√(‖W_{n+1}‖_{L₂}² + ‖Z_{n+1}‖_{L₂}²) ≤ e^{-α h} √(‖W_n‖_{L₂}² + ‖Z_n‖_{L₂}²)`. -/
theorem lpNorm_quicsortNext_coord_euclid_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {m M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f)
    (ha2 : HasPotentialA2 M₁ f) {γ u w h : ℝ} (hu : 0 ≤ u) (hw0 : 0 ≤ w) (hw : w < γ / 2)
    (hh0 : 0 < h) (hh1 : h ≤ 1) {X V Y U W H K : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hV : AEStronglyMeasurable V P)
    (hY : AEStronglyMeasurable Y P) (hU : AEStronglyMeasurable U P)
    (hW : AEStronglyMeasurable W P) (hH : AEStronglyMeasurable H P)
    (hK : AEStronglyMeasurable K P)
    (hW_mem : MemLp (fun ω ↦ coordW w (X ω) (V ω) (Y ω) (U ω)) 2 P)
    (hZ_mem : MemLp (fun ω ↦ coordZ (γ - w) (X ω) (V ω) (Y ω) (U ω)) 2 P) :
    let qX := fun ω ↦ quicsortNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)
    let qY := fun ω ↦ quicsortNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω)
    Real.sqrt
        (lpNorm (fun ω ↦ coordW w (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P ^ 2 +
          lpNorm (fun ω ↦ coordZ (γ - w) (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P ^ 2) ≤
      Real.exp (-(quicsortContractRate γ u m M₁ w h * h)) *
        Real.sqrt
          (lpNorm (fun ω ↦ coordW w (X ω) (V ω) (Y ω) (U ω)) 2 P ^ 2 +
            lpNorm (fun ω ↦ coordZ (γ - w) (X ω) (V ω) (Y ω) (U ω)) 2 P ^ 2) := by
  intro qX qY
  have hsq := lpNorm_quicsortNext_coord_sq_le ha1 ha2 hu hw0 hw hh0 hh1
    hX hV hY hU hW hH hK hW_mem hZ_mem
  set α := quicsortContractRate γ u m M₁ w h
  have hexp : 1 - 2 * α * h ≤ Real.exp (-(α * h)) ^ 2 := by
    have h1 := Real.add_one_le_exp (-(2 * α * h))
    have h2 : Real.exp (-(2 * α * h)) = Real.exp (-(α * h)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linarith
  have hle : lpNorm (fun ω ↦ coordW w (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P ^ 2 +
        lpNorm (fun ω ↦ coordZ (γ - w) (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P ^ 2 ≤
      Real.exp (-(α * h)) ^ 2 *
        (lpNorm (fun ω ↦ coordW w (X ω) (V ω) (Y ω) (U ω)) 2 P ^ 2 +
          lpNorm (fun ω ↦ coordZ (γ - w) (X ω) (V ω) (Y ω) (U ω)) 2 P ^ 2) :=
    hsq.trans (mul_le_mul_of_nonneg_right hexp (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hrt := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le] at hrt

/-- `√2`-factor `ℓ¹` exponential contractivity (`thm:main_contractivity_theorem`):
`‖W_{n+1}‖_{L₂} + ‖Z_{n+1}‖_{L₂} ≤ √2 e^{-α h} (‖W_n‖_{L₂} + ‖Z_n‖_{L₂})`. -/
theorem lpNorm_quicsortNext_coord_l1_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {m M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f)
    (ha2 : HasPotentialA2 M₁ f) {γ u w h : ℝ} (hu : 0 ≤ u) (hw0 : 0 ≤ w) (hw : w < γ / 2)
    (hh0 : 0 < h) (hh1 : h ≤ 1) {X V Y U W H K : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hV : AEStronglyMeasurable V P)
    (hY : AEStronglyMeasurable Y P) (hU : AEStronglyMeasurable U P)
    (hW : AEStronglyMeasurable W P) (hH : AEStronglyMeasurable H P)
    (hK : AEStronglyMeasurable K P)
    (hW_mem : MemLp (fun ω ↦ coordW w (X ω) (V ω) (Y ω) (U ω)) 2 P)
    (hZ_mem : MemLp (fun ω ↦ coordZ (γ - w) (X ω) (V ω) (Y ω) (U ω)) 2 P) :
    let qX := fun ω ↦ quicsortNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)
    let qY := fun ω ↦ quicsortNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω)
    lpNorm (fun ω ↦ coordW w (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P +
        lpNorm (fun ω ↦ coordZ (γ - w) (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P ≤
      Real.sqrt 2 * Real.exp (-(quicsortContractRate γ u m M₁ w h * h)) *
        (lpNorm (fun ω ↦ coordW w (X ω) (V ω) (Y ω) (U ω)) 2 P +
          lpNorm (fun ω ↦ coordZ (γ - w) (X ω) (V ω) (Y ω) (U ω)) 2 P) := by
  intro qX qY
  have heuc := lpNorm_quicsortNext_coord_euclid_le ha1 ha2 hu hw0 hw hh0 hh1
    hX hV hY hU hW hH hK hW_mem hZ_mem
  have h1 : lpNorm (fun ω ↦ coordW w (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P +
        lpNorm (fun ω ↦ coordZ (γ - w) (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P ≤
      Real.sqrt 2 * Real.sqrt
        (lpNorm (fun ω ↦ coordW w (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P ^ 2 +
          lpNorm (fun ω ↦ coordZ (γ - w) (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P ^ 2) := by
    have hnn : 0 ≤ lpNorm (fun ω ↦ coordW w (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P +
        lpNorm (fun ω ↦ coordZ (γ - w) (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P :=
      add_nonneg lpNorm_nonneg lpNorm_nonneg
    have hsq : (lpNorm (fun ω ↦ coordW w (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P +
          lpNorm (fun ω ↦ coordZ (γ - w) (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P) ^ 2 ≤
        2 * (lpNorm (fun ω ↦ coordW w (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P ^ 2 +
          lpNorm (fun ω ↦ coordZ (γ - w) (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P ^ 2) := by
      nlinarith [sq_nonneg (lpNorm (fun ω ↦ coordW w (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P -
        lpNorm (fun ω ↦ coordZ (γ - w) (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P)]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hnn, Real.sqrt_mul (by norm_num)] at hrt
  have h2 : Real.sqrt
        (lpNorm (fun ω ↦ coordW w (X ω) (V ω) (Y ω) (U ω)) 2 P ^ 2 +
          lpNorm (fun ω ↦ coordZ (γ - w) (X ω) (V ω) (Y ω) (U ω)) 2 P ^ 2) ≤
      lpNorm (fun ω ↦ coordW w (X ω) (V ω) (Y ω) (U ω)) 2 P +
        lpNorm (fun ω ↦ coordZ (γ - w) (X ω) (V ω) (Y ω) (U ω)) 2 P := by
    rw [Real.sqrt_le_left (add_nonneg lpNorm_nonneg lpNorm_nonneg)]
    nlinarith [lpNorm_nonneg (f := fun ω ↦ coordW w (X ω) (V ω) (Y ω) (U ω)) (p := 2) (μ := P),
      lpNorm_nonneg (f := fun ω ↦ coordZ (γ - w) (X ω) (V ω) (Y ω) (U ω)) (p := 2) (μ := P)]
  calc lpNorm (fun ω ↦ coordW w (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P +
        lpNorm (fun ω ↦ coordZ (γ - w) (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P
      ≤ Real.sqrt 2 * Real.sqrt
          (lpNorm (fun ω ↦ coordW w (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P ^ 2 +
            lpNorm (fun ω ↦ coordZ (γ - w) (qX ω).1 (qX ω).2 (qY ω).1 (qY ω).2) 2 P ^ 2) := h1
    _ ≤ Real.sqrt 2 * (Real.exp (-(quicsortContractRate γ u m M₁ w h * h)) *
          Real.sqrt (lpNorm (fun ω ↦ coordW w (X ω) (V ω) (Y ω) (U ω)) 2 P ^ 2 +
            lpNorm (fun ω ↦ coordZ (γ - w) (X ω) (V ω) (Y ω) (U ω)) 2 P ^ 2)) :=
        mul_le_mul_of_nonneg_left heuc (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 2 * (Real.exp (-(quicsortContractRate γ u m M₁ w h * h)) *
          (lpNorm (fun ω ↦ coordW w (X ω) (V ω) (Y ω) (U ω)) 2 P +
            lpNorm (fun ω ↦ coordZ (γ - w) (X ω) (V ω) (Y ω) (U ω)) 2 P)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- Positivity of the contractivity constant (`thm:positive_contractivity_constant`):
when `γ² > ((3 + √3) / 2) u M₁` and `w = 0`, the leading rate is positive and `α > 0`
for all sufficiently small `h > 0`. -/
theorem quicsortContractRate_pos_of_gamma_sq {γ u m M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hm : 0 < m) (hM : 0 ≤ M₁) (hgam : ((3 + √3) / 2) * u * M₁ < γ ^ 2) :
    0 < quicsortContractRate0 γ u m M₁ 0 ∧
      ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧
        ∀ h : ℝ, 0 < h → h ≤ h₀ → 0 < quicsortContractRate γ u m M₁ 0 h := by
  have h1 : 0 < quicsortContractRate0 γ u m M₁ 0 := by
    rw [quicsortContractRate0_def]
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    refine div_pos (lt_min ?_ (lt_min ?_ ?_)) hγ
    · have hsqrt3 : 1 < (3 + √3) / 2 := by
        have : 1 < √3 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
        linarith
      have hmul : u * M₁ ≤ ((3 + √3) / 2) * u * M₁ := by
        have huM : 0 ≤ u * M₁ := mul_nonneg hu.le hM
        nlinarith
      linarith
    · exact mul_pos hu hm
    · have hlam_prod : lambdaMinus * ((3 + √3) / 2) = 1 / 2 := by
        rw [lambdaMinus_def]
        have hsq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
        linear_combination -hsq / 12
      have hmul : lambdaMinus * (((3 + √3) / 2) * u * M₁) < lambdaMinus * γ ^ 2 :=
        mul_lt_mul_of_pos_left hgam lambdaMinus_pos
      have heq : lambdaMinus * (((3 + √3) / 2) * u * M₁) = (1 / 2 : ℝ) * u * M₁ := by
        calc lambdaMinus * (((3 + √3) / 2) * u * M₁)
            = (lambdaMinus * ((3 + √3) / 2)) * (u * M₁) := by ring
          _ = (1 / 2 : ℝ) * (u * M₁) := by rw [hlam_prod]
          _ = (1 / 2 : ℝ) * u * M₁ := by ring
      have hum : 0 < (1 / 2 : ℝ) * u * m := by positivity
      linarith
  have hK := quicsortContractK_pos (m := m) hu.le hM le_rfl (by linarith : (0 : ℝ) < γ / 2)
  refine ⟨h1, min 1 (quicsortContractRate0 γ u m M₁ 0 / (2 * quicsortContractK γ u m M₁ 0)),
    lt_min zero_lt_one (div_pos h1 (by positivity)), min_le_left _ _, ?_⟩
  intro h _ hh_le
  have hh2 := hh_le.trans (min_le_right _ _)
  have hKh : quicsortContractK γ u m M₁ 0 * h ≤ quicsortContractRate0 γ u m M₁ 0 / 2 :=
    (mul_le_mul_of_nonneg_left hh2 hK.le).trans_eq (by field_simp)
  rw [quicsortContractRate_def]
  linarith

/-- Counterexample showing that the literal `ℓ¹` contraction of `thm:main_contractivity_theorem`
(without `√2`) fails for an actual `quicsortNext` step on `quadraticPotential 1` in `ℝ²`
(`γ = 2`, `u = 1`, `w = 0`) for every sufficiently small `h > 0`. -/
theorem erratum_quicsortNext_contractivity_omits_sqrt_two :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := quadraticPotential 1
    let X₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let V₀ : EuclideanSpace ℝ (Fin 2) := 0
    let γ : ℝ := 2
    let u : ℝ := 1
    let w : ℝ := 0
    0 < quicsortContractRate0 γ u 1 1 w ∧
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
        let qX := quicsortNext f γ u h X₀ V₀ 0 0 0
        let qY := quicsortNext f γ u h 0 0 0 0 0
        let α := quicsortContractRate γ u 1 1 w h
        0 < α ∧
        Real.exp (-α * h) * (‖coordW w X₀ V₀ 0 0‖ + ‖coordZ (γ - w) X₀ V₀ 0 0‖) <
          ‖coordW w qX.1 qX.2 qY.1 qY.2‖ + ‖coordZ (γ - w) qX.1 qX.2 qY.1 qY.2‖ := by
  intro f X₀ V₀ γ u w
  have hα0_gt : (1 / 4 : ℝ) < quicsortContractRate0 γ u 1 1 w := by
    rw [quicsortContractRate0_def]
    simp only [γ, u, w, sub_zero, mul_one, sub_self, mul_zero, zero_pow (by norm_num : 2 ≠ 0)]
    rw [lambdaMinus_def]
    have hsqrt : Real.sqrt 3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsqrt_lo : (3 / 2 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hle1 : (3 - Real.sqrt 3) / 6 * 4 ≤ 1 := by linarith
    have hmin1 : min (4 - 1 : ℝ) (min 1 ((3 - Real.sqrt 3) / 6 * 4)) =
        (3 - Real.sqrt 3) / 6 * 4 := by
      rw [min_eq_right hle1, min_eq_right (by linarith)]
    have hmin2 : min ((2 : ℝ) ^ 2 - 1) (min 1 ((3 - Real.sqrt 3) / 6 * (2 : ℝ) ^ 2)) =
        (3 - Real.sqrt 3) / 6 * 4 := by
      have hsq4 : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [hsq4]; exact hmin1
    rw [hmin2]
    linarith
  have hK : 0 < quicsortContractK γ u 1 1 w :=
    quicsortContractK_pos (m := (1 : ℝ)) zero_le_one zero_le_one le_rfl (by norm_num : w < γ / 2)
  let h₀ : ℝ := min (1 / 100 : ℝ)
    (quicsortContractRate0 γ u 1 1 w / (2 * quicsortContractK γ u 1 1 w))
  refine ⟨by linarith, h₀, lt_min (by norm_num) (div_pos (by linarith) (by positivity)),
    (min_le_left _ _).trans (by norm_num), ?_⟩
  intro h hh0 hhle
  have hh_small : h ≤ 1 / 100 := le_trans hhle (min_le_left _ _)
  have hh_rate : h ≤ quicsortContractRate0 γ u 1 1 w / (2 * quicsortContractK γ u 1 1 w) :=
    le_trans hhle (min_le_right _ _)
  have hKh : quicsortContractK γ u 1 1 w * h ≤ quicsortContractRate0 γ u 1 1 w / 2 :=
    (mul_le_mul_of_nonneg_left hh_rate hK.le).trans_eq (by field_simp)
  have hα_ge : quicsortContractRate0 γ u 1 1 w / 2 ≤ quicsortContractRate γ u 1 1 w h := by
    rw [quicsortContractRate_def]; linarith
  have hα_gt : (1 / 8 : ℝ) < quicsortContractRate γ u 1 1 w h := by linarith
  refine ⟨by linarith, ?_⟩
  have hqY : quicsortNext f γ u h 0 0 0 0 0 = (0, 0) := by
    simp [quicsortNext_def, quicsortXNext_def, quicsortVNext_def, quicsortV2_def,
      quicsortX2_def, quicsortX1_def, quicsortV1_def, quicsortC_def, f, gradient_quadraticPotential]
  have hW0 : coordW w X₀ V₀ 0 0 = 0 := by simp [coordW_def, w, V₀]
  have hZ0 : coordZ (γ - w) X₀ V₀ 0 0 = (2 : ℝ) • X₀ := by simp [coordZ_def, γ, w, V₀]
  have hnormX0 : ‖X₀‖ = 1 := by simp [X₀]
  rw [hqY, hW0, hZ0, norm_zero, zero_add, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hnormX0, mul_one]
  have hqX1 : (quicsortNext f γ u h X₀ V₀ 0 0 0).1 =
      (1 - (1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * h -
        (1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * h *
          (1 - phiFn γ h 1 (1 / 3 : ℝ) * h)) • X₀ := by
    simp only [quicsortNext_def, quicsortXNext_def, quicsortX2_def, quicsortX1_def,
      quicsortV1_def, quicsortC_def, f, u, V₀, smul_zero, add_zero, sub_zero,
      gradient_quadraticPotential, one_smul, mul_one]
    ext i
    simp [PiLp.sub_apply, PiLp.smul_apply]
    ring
  have hqX2 : (quicsortNext f γ u h X₀ V₀ 0 0 0).2 =
      (-((1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * h) -
        (1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * h *
          (1 - phiFn γ h 1 (1 / 3 : ℝ) * h)) • X₀ := by
    simp only [quicsortNext_def, quicsortVNext_def, quicsortV2_def, quicsortX2_def,
      quicsortX1_def, quicsortV1_def, quicsortC_def, f, u, V₀, smul_zero, add_zero, sub_zero,
      gradient_quadraticPotential, one_smul, mul_one]
    ext i
    simp [PiLp.sub_apply, PiLp.smul_apply]
    ring
  set a : ℝ := 1 - (1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * h -
    (1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * h * (1 - phiFn γ h 1 (1 / 3 : ℝ) * h)
  set b : ℝ := -((1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * h) -
    (1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * h * (1 - phiFn γ h 1 (1 / 3 : ℝ) * h)
  have hW1 : coordW w (quicsortNext f γ u h X₀ V₀ 0 0 0).1
      (quicsortNext f γ u h X₀ V₀ 0 0 0).2 0 0 = b • X₀ := by
    rw [coordW_def, hqX2]; simp [w]
  have hZ1 : coordZ (γ - w) (quicsortNext f γ u h X₀ V₀ 0 0 0).1
      (quicsortNext f γ u h X₀ V₀ 0 0 0).2 0 0 = (2 * a + b) • X₀ := by
    rw [coordZ_def, hqX1, hqX2]; simp [γ, w, add_smul, smul_smul]
  rw [hW1, hZ1, norm_smul, norm_smul, hnormX0, mul_one, mul_one]
  have htri : 2 * a ≤ ‖b‖ + ‖2 * a + b‖ := by
    have h1 : -b ≤ ‖b‖ := by rw [Real.norm_eq_abs]; exact neg_le_abs b
    have h2 : 2 * a + b ≤ ‖2 * a + b‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    linarith
  have hlp0 : 0 ≤ lambdaPlus := by rw [lambdaPlus_def]; positivity
  have hlm0 : 0 ≤ lambdaMinus := by
    rw [lambdaMinus_def]
    have hsqrt3 : Real.sqrt 3 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hphi1_le : ∀ x : ℝ, phiFn γ h 1 x ≤ x * h := fun x ↦ by
    rw [phiFn_one]
    have hexp : 1 - x * γ * h ≤ Real.exp (-x * γ * h) := by
      linarith [Real.add_one_le_exp (-x * γ * h)]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < γ)]
    nlinarith
  have hphi1_lp : phiFn γ h 1 lambdaPlus ≤ lambdaPlus * h := hphi1_le lambdaPlus
  have hphi1_lm : phiFn γ h 1 lambdaMinus ≤ lambdaMinus * h := hphi1_le lambdaMinus
  have hphi1_lm0 : 0 ≤ phiFn γ h 1 lambdaMinus :=
    phiFn_nonneg (by norm_num) (le_of_lt hh0) hlm0 1
  have hphi1_13_0 : 0 ≤ phiFn γ h 1 (1 / 3 : ℝ) :=
    phiFn_nonneg (by norm_num) (le_of_lt hh0) (by norm_num) 1
  have ha_ge : 1 - (1 / 2 : ℝ) * h ^ 2 ≤ a := by
    have hsum : lambdaPlus + lambdaMinus = 1 := lambdaPlus_add_lambdaMinus
    have hterm1 : (1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * h ≤ (1 / 2 : ℝ) * lambdaPlus * h ^ 2 := by
      nlinarith
    have hterm2 : (1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * h *
        (1 - phiFn γ h 1 (1 / 3 : ℝ) * h) ≤ (1 / 2 : ℝ) * lambdaMinus * h ^ 2 := by
      have hfac0 : 0 ≤ (1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * h := by positivity
      have hsub1 : 1 - phiFn γ h 1 (1 / 3 : ℝ) * h ≤ 1 := by nlinarith
      have h1 := mul_le_mul_of_nonneg_left hsub1 hfac0
      nlinarith
    dsimp [a]
    nlinarith
  have hexp_le : Real.exp (-quicsortContractRate γ u 1 1 w h * h) ≤
      Real.exp (-((1 / 8 : ℝ) * h)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hexp_inv : Real.exp (-((1 / 8 : ℝ) * h)) ≤ 1 / (1 + (1 / 8 : ℝ) * h) := by
    rw [Real.exp_neg, one_div]
    have hpos : (0 : ℝ) < 1 + (1 / 8 : ℝ) * h := by linarith
    have hle : 1 + (1 / 8 : ℝ) * h ≤ Real.exp ((1 / 8 : ℝ) * h) := by
      linarith [Real.add_one_le_exp ((1 / 8 : ℝ) * h)]
    simpa [one_div] using inv_anti₀ hpos hle
  have hmain : 2 / (1 + (1 / 8 : ℝ) * h) < 2 * (1 - (1 / 2 : ℝ) * h ^ 2) := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  calc
    Real.exp (-quicsortContractRate γ u 1 1 w h * h) * 2
      ≤ (1 / (1 + (1 / 8 : ℝ) * h)) * 2 := by nlinarith
    _ = 2 / (1 + (1 / 8 : ℝ) * h) := by ring
    _ < 2 * (1 - (1 / 2 : ℝ) * h ^ 2) := hmain
    _ ≤ 2 * a := by linarith
    _ ≤ ‖b‖ + ‖2 * a + b‖ := htri

end MainContraction

end Papers.arxiv_2508_16485

end
