module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Mendoza-Smith, "Geometric Data
   Valuation via Leverage Scores", arXiv:2511.02100 (v1), https://arxiv.org/abs/2511.02100.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02100.Perturbation

/-!
# Downstream Decision Quality Guarantees for Ridge-Leverage Subsampling

This module formalizes Theorem 3 of Rodrigo
Mendoza-Smith, *Geometric Data Valuation via Leverage Scores* (`arXiv:2511.02100v1`), building on
the sketched ridge definitions and deterministic perturbation bounds (`(A)` and `(Q)`) in
`Papers.arxiv_2511_02100.Perturbation`:

- **Theorem 3**: under the repaired multiplicative
  sample complexity `m ≥ 3 * ((statDim X lam + 1) * log(2d / delta)) / eps^2` (and
  `m ≥ 6 * (statDim X lam * log(2d / delta)) / eps^2` when `statDim X lam ≥ 1`), all four bounds
  in `(A)` and `(Q)` (`IsEpsilonCloseRidge`) hold simultaneously with probability at least
  `1 - delta` under `Matrix.ridgeLeverageProductMeasure X lam hX hlam m`
  (`probReal_epsilonCloseRidgeFull`, `probReal_epsilonCloseRidgeFull_of_statDim_ge_one`).
- **Sample-complexity sharpness and non-vacuity**: proves that the additive sample-complexity
  formula `m ≥ C * (statDim X lam + log(2d / delta)) / eps^2` fails for every `C > 0` even on a
  full-column-rank design matrix `X` (`X.rank = Fintype.card (Fin d)`) with `0 < m`
  (`not_epsilonCloseRidgeFull_additive_sample_complexity`), and exhibits a concrete `Fin 2 × Fin 2`
  non-vacuity witness (`epsilonCloseRidgeFull_witness_fin_two`).

## Main declarations
- `Papers.arxiv_2511_02100.IsEpsilonCloseRidge`, `isEpsilonCloseRidge_def`
- `Papers.arxiv_2511_02100.probReal_epsilonCloseRidgeFull`,
  `probReal_epsilonCloseRidgeFull_of_statDim_ge_one`
- `Papers.arxiv_2511_02100.not_epsilonCloseRidgeFull_additive_sample_complexity`,
  `epsilonCloseRidgeFull_witness_fin_two`

## Source correspondence
`main.tex` (`arXiv:2511.02100v1`):
- Theorem 3 (`main.tex:315-342`) and Appendix B proof
  (`main.tex:578-775`): `IsEpsilonCloseRidge`, `probReal_epsilonCloseRidgeFull`,
  `probReal_epsilonCloseRidgeFull_of_statDim_ge_one`

## Formalization notes
In Theorem 3 (`main.tex:330` and `main.tex:633`), the
sample complexity is typeset additively as `m ≥ C (k_lam + log(2d / delta)) / eps^2` rather than
multiplicatively as `m ≥ C (k_lam + 1) log(2d / delta) / eps^2` (or `C k_lam log(2d / delta) /
eps^2` for `k_lam ≥ 1`), and tacitly requires `X ≠ 0` and `lam > 0` so `k_lam > 0` and `A ≻ 0`.
See `Papers/arxiv_2511_02100/README.md` (`## Formalization Notes`) and
`not_epsilonCloseRidgeFull_additive_sample_complexity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_02100

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder

/-! ### 3. Theorem 3: High-Probability Decision Quality Guarantees -/

section MainTheorem

variable {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n] [DecidableEq d]

/-- The joint `ε`-close ridge-sketching event of Theorem 3
for a row-index sample `ω : Fin m → n` on realizable labels `y = X *ᵥ thetaLin`:
1. `(1 - eps) • A ≤ A_S ∧ A_S ≤ (1 + eps) • A`,
2. `‖b_S - b‖_{A⁻¹} ≤ eps * ‖thetaLin‖_A`,
3. `‖thetaHat - thetaStar‖_A ≤ 4 * eps * ‖thetaLin‖_A`, and
4. `R(thetaHat) - R(thetaStar) ≤ 8 * eps^2 * ‖thetaLin‖_A^2`. -/
def IsEpsilonCloseRidge (X : Matrix n d ℝ) (lam : ℝ) (hX : X ≠ 0) (hlam : 0 < lam)
    (thetaLin : d → ℝ) (eps : ℝ) {m : ℕ} (ω : Fin m → n) : Prop :=
  let y := X *ᵥ thetaLin
  let A := Matrix.ridgeGram X lam
  let b := Xᵀ *ᵥ y
  let thetaStar := ridgeSolution X y lam
  let A_S := sketchedRidgeGram X lam hX hlam ω
  let b_S := sketchedRidgeRhs X y lam hX hlam ω
  let thetaHat := sketchedRidgeEstimator X y lam hX hlam ω
  ((1 - eps) • A ≤ A_S ∧ A_S ≤ (1 + eps) • A) ∧
    dualEllipsoidNorm A (b_S - b) ≤ eps * Matrix.ellipsoidNorm A thetaLin ∧
    Matrix.ellipsoidNorm A (thetaHat - thetaStar) ≤
      4 * eps * Matrix.ellipsoidNorm A thetaLin ∧
    Matrix.ridgeObj X y lam thetaHat - Matrix.ridgeObj X y lam thetaStar ≤
      8 * eps ^ 2 * Matrix.ellipsoidNorm A thetaLin ^ 2

/-- Definitional unfolding of `IsEpsilonCloseRidge`. -/
lemma isEpsilonCloseRidge_def (X : Matrix n d ℝ) (lam : ℝ) (hX : X ≠ 0) (hlam : 0 < lam)
    (thetaLin : d → ℝ) (eps : ℝ) {m : ℕ} (ω : Fin m → n) :
    IsEpsilonCloseRidge X lam hX hlam thetaLin eps ω ↔
      ((1 - eps) • Matrix.ridgeGram X lam ≤ sketchedRidgeGram X lam hX hlam ω ∧
          sketchedRidgeGram X lam hX hlam ω ≤ (1 + eps) • Matrix.ridgeGram X lam) ∧
        dualEllipsoidNorm (Matrix.ridgeGram X lam)
          (sketchedRidgeRhs X (X *ᵥ thetaLin) lam hX hlam ω - Xᵀ *ᵥ (X *ᵥ thetaLin)) ≤
          eps * Matrix.ellipsoidNorm (Matrix.ridgeGram X lam) thetaLin ∧
        Matrix.ellipsoidNorm (Matrix.ridgeGram X lam)
          (sketchedRidgeEstimator X (X *ᵥ thetaLin) lam hX hlam ω -
            ridgeSolution X (X *ᵥ thetaLin) lam) ≤
          4 * eps * Matrix.ellipsoidNorm (Matrix.ridgeGram X lam) thetaLin ∧
        Matrix.ridgeObj X (X *ᵥ thetaLin) lam
            (sketchedRidgeEstimator X (X *ᵥ thetaLin) lam hX hlam ω) -
          Matrix.ridgeObj X (X *ᵥ thetaLin) lam (ridgeSolution X (X *ᵥ thetaLin) lam) ≤
          8 * eps ^ 2 * Matrix.ellipsoidNorm (Matrix.ridgeGram X lam) thetaLin ^ 2 := by
  rfl

private lemma isEpsilonCloseRidge_of_loewner (X : Matrix n d ℝ) {lam : ℝ} (hX : X ≠ 0)
    (hlam : 0 < lam) (thetaLin : d → ℝ) {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1 / 2)
    {m : ℕ} (ω : Fin m → n)
    (hlo : (1 - eps) • Matrix.ridgeGram X lam ≤
      Matrix.ridgeGram
        (Matrix.rowSubsampleSketch (fun i ↦ (Matrix.ridgeLeveragePMF X lam hX hlam i).toReal) ω *
          X) lam)
    (hhi : Matrix.ridgeGram
      (Matrix.rowSubsampleSketch (fun i ↦ (Matrix.ridgeLeveragePMF X lam hX hlam i).toReal) ω *
        X) lam ≤
      (1 + eps) • Matrix.ridgeGram X lam) :
    IsEpsilonCloseRidge X lam hX hlam thetaLin eps ω := by
  have hlo' : (1 - eps) • Matrix.ridgeGram X lam ≤ sketchedRidgeGram X lam hX hlam ω := by
    rw [sketchedRidgeGram_def, sketchedDesignMatrix_eq_rowSubsampleSketch]
    exact hlo
  have hhi' : sketchedRidgeGram X lam hX hlam ω ≤ (1 + eps) • Matrix.ridgeGram X lam := by
    rw [sketchedRidgeGram_def, sketchedDesignMatrix_eq_rowSubsampleSketch]
    exact hhi
  rw [isEpsilonCloseRidge_def]
  exact ⟨⟨hlo', hhi'⟩,
    dualEllipsoidNorm_sketchedRidgeRhs_sub_le_of_loewner X hX hlam ω thetaLin heps0 hlo' hhi',
    ellipsoidNorm_sketchedRidgeEstimator_sub_le_of_loewner X hX hlam ω thetaLin heps0 heps1
      hlo' hhi',
    ridgeObj_sketchedRidgeEstimator_sub_le_of_loewner X hX hlam ω thetaLin heps0 heps1
      hlo' hhi'⟩

variable [MeasurableSpace n] [DiscreteMeasurableSpace n]

/-- **Theorem 3**: for `X ≠ 0`, `lam > 0`,
`eps ∈ (0, 1 / 2)`, `delta > 0`, and realizable labels `y = X *ᵥ thetaLin`, if
`m ≥ 3 * ((statDim X lam + 1) * Real.log (2 * Fintype.card d / delta)) / eps^2` (`m > 0`), then
under i.i.d. ridge-leverage sampling `Matrix.ridgeLeverageProductMeasure X lam hX hlam m`, with
probability at least `1 - delta`, all four approximation and decision-quality guarantees hold
simultaneously:
1. `(1 - eps) • A ≤ A_S ≤ (1 + eps) • A`,
2. `‖b_S - b‖_{A⁻¹} ≤ eps * ‖thetaLin‖_A`,
3. `‖thetaHat - thetaStar‖_A ≤ 4 * eps * ‖thetaLin‖_A`, and
4. `R(thetaHat) - R(thetaStar) ≤ 8 * eps^2 * ‖thetaLin‖_A^2`. -/
theorem probReal_epsilonCloseRidgeFull (X : Matrix n d ℝ) {lam : ℝ} (hX : X ≠ 0) (hlam : 0 < lam)
    (thetaLin : d → ℝ) {m : ℕ} (hm : 0 < m) {eps delta : ℝ}
    (heps0 : 0 < eps) (heps1 : eps < 1 / 2) (hdelta0 : 0 < delta)
    (hm_log :
      3 * ((Matrix.statDim X lam + 1) * Real.log (2 * (Fintype.card d : ℝ) / delta)) / eps ^ 2 ≤
        (m : ℝ)) :
    1 - delta ≤
      (Matrix.ridgeLeverageProductMeasure X lam hX hlam m).real
        {ω : Fin m → n | IsEpsilonCloseRidge X lam hX hlam thetaLin eps ω} := by
  have hloewner := Matrix.probReal_ridgeGram_sketch_loewner_of_ge_log X lam hX hlam hm heps0
    (by linarith : eps < 1) hdelta0 hm_log
  exact hloewner.trans (measureReal_mono fun ω ⟨hlo, hhi⟩ ↦
    isEpsilonCloseRidge_of_loewner X hX hlam thetaLin heps0 heps1 ω hlo hhi)

/-- **Theorem 3 (`1 ≤ statDim X lam` Form)**: when `1 ≤ statDim X lam`, sample size
`m ≥ 6 * (statDim X lam * Real.log (2 * Fintype.card d / delta)) / eps^2` suffices for all four
ridge-leverage sketching guarantees to hold with probability at least `1 - delta`. -/
theorem probReal_epsilonCloseRidgeFull_of_statDim_ge_one (X : Matrix n d ℝ) {lam : ℝ}
    (hX : X ≠ 0) (hlam : 0 < lam) (hdim : 1 ≤ Matrix.statDim X lam) (thetaLin : d → ℝ)
    {m : ℕ} (hm : 0 < m) {eps delta : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1 / 2)
    (hdelta0 : 0 < delta)
    (hm_log :
      6 * (Matrix.statDim X lam * Real.log (2 * (Fintype.card d : ℝ) / delta)) / eps ^ 2 ≤
        (m : ℝ)) :
    1 - delta ≤
      (Matrix.ridgeLeverageProductMeasure X lam hX hlam m).real
        {ω : Fin m → n | IsEpsilonCloseRidge X lam hX hlam thetaLin eps ω} := by
  have hloewner := Matrix.probReal_ridgeGram_sketch_loewner_of_statDim_ge_one X lam hX hlam hdim
    hm heps0 (by linarith : eps < 1) hdelta0 hm_log
  exact hloewner.trans (measureReal_mono fun ω ⟨hlo, hhi⟩ ↦
    isEpsilonCloseRidge_of_loewner X hX hlam thetaLin heps0 heps1 ω hlo hhi)

end MainTheorem

/-! ### 4. Counterexample to Additive Sample Complexity and Non-Vacuity Witness -/

section CounterexampleAndWitness

/-- **Coupon-collector disproof of the additive sample-complexity bound in Theorem 3
(`main.tex:330`)**: for every `C > 0`, there exist `d ≥ 2` and `m : ℕ` with
`X = Real.sqrt 10 • 1 : Matrix (Fin d) (Fin d) ℝ`, `lam = 1`, `eps = 1 / 4`, `delta = 1 / 5`,
and `thetaLin = fun _ ↦ 1` satisfying `X.rank = Fintype.card (Fin d)`, `0 < m`, and
`C * ((statDim X lam + Real.log (2 * Fintype.card (Fin d) / delta)) / eps ^ 2) ≤ m`, yet the joint
event of Theorem 3 holds with probability strictly less than `1 - delta`. -/
theorem not_epsilonCloseRidgeFull_additive_sample_complexity {C : ℝ} (hC : 0 < C) :
    ∃ d : ℕ, ∃ _ : 2 ≤ d, ∃ m : ℕ,
      let X : Matrix (Fin d) (Fin d) ℝ := Real.sqrt 10 • (1 : Matrix (Fin d) (Fin d) ℝ)
      let lam : ℝ := 1
      let eps : ℝ := 1 / 4
      let delta : ℝ := 1 / 5
      let thetaLin : Fin d → ℝ := fun _ ↦ 1
      let hX : X ≠ 0 := fun h0 ↦
        absurd (congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩) (by simp [X])
      let hlam : 0 < lam := zero_lt_one
      X.rank = Fintype.card (Fin d) ∧ 0 < m ∧
        C * ((Matrix.statDim X lam + Real.log (2 * (Fintype.card (Fin d) : ℝ) / delta)) /
            eps ^ 2) ≤ (m : ℝ) ∧
          (Matrix.ridgeLeverageProductMeasure X lam hX hlam m).real
            {ω : Fin m → Fin d | IsEpsilonCloseRidge X lam hX hlam thetaLin eps ω} <
            1 - delta := by
  obtain ⟨d, hd, m, hm_add, hfail⟩ := Matrix.not_ridgeLeverage_additive_sample_complexity hC
  refine ⟨d, hd, m, ?_, ?_, hm_add, ?_⟩
  · have hsqrt_ne : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hinj : Function.Injective
        (Real.sqrt 10 • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVecLin := by
      intro v w hvw
      have hsmul : Real.sqrt 10 • v = Real.sqrt 10 • w := by
        simpa [Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec] using hvw
      exact smul_right_injective (Fin d → ℝ) hsqrt_ne hsmul
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  · have hX : Real.sqrt 10 • (1 : Matrix (Fin d) (Fin d) ℝ) ≠ 0 := fun h0 ↦
      absurd (congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩) (by simp)
    have hdim_pos :
        0 < Matrix.statDim (Real.sqrt 10 • (1 : Matrix (Fin d) (Fin d) ℝ)) 1 :=
      (Matrix.statDim_pos_iff _ zero_lt_one).mpr hX
    have hd_real : (2 : ℝ) ≤ (Fintype.card (Fin d) : ℝ) := by
      rw [Fintype.card_fin]
      exact_mod_cast hd
    have hlog_pos : 0 < Real.log (2 * (Fintype.card (Fin d) : ℝ) / (1 / 5 : ℝ)) :=
      Real.log_pos (by linarith)
    have hpos :
        0 < C * ((Matrix.statDim (Real.sqrt 10 • (1 : Matrix (Fin d) (Fin d) ℝ)) 1 +
          Real.log (2 * (Fintype.card (Fin d) : ℝ) / (1 / 5 : ℝ))) / (1 / 4 : ℝ) ^ 2) := by
      positivity
    exact Nat.cast_pos.mp (hpos.trans_le hm_add)
  · refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hfail
    simp only [Set.mem_ofPred_eq, isEpsilonCloseRidge_def] at hω
    obtain ⟨⟨hlo, hhi⟩, _, _, _⟩ := hω
    rw [sketchedRidgeGram_def, sketchedDesignMatrix_eq_rowSubsampleSketch] at hlo hhi
    exact ⟨hlo, hhi⟩

/-- **Non-vacuity witness for Theorem 3 on `Fin 2 × Fin 2`**: for
`X = 1 : Matrix (Fin 2) (Fin 2) ℝ`, `lam = 1`, `eps = 1 / 4`, `delta = 1 / 5`, `m = 500`, and
`thetaLin = fun _ ↦ 1`, all hypotheses of `probReal_epsilonCloseRidgeFull` hold and the four
decision-quality bounds are simultaneously satisfied with probability at least `4 / 5 > 0`. -/
theorem epsilonCloseRidgeFull_witness_fin_two :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let lam : ℝ := 1
    let eps : ℝ := 1 / 4
    let delta : ℝ := 1 / 5
    let m : ℕ := 500
    let thetaLin : Fin 2 → ℝ := fun _ ↦ 1
    let hX : X ≠ 0 := one_ne_zero
    let hlam : 0 < lam := zero_lt_one
    3 * ((Matrix.statDim X lam + 1) * Real.log (2 * (Fintype.card (Fin 2) : ℝ) / delta)) /
        eps ^ 2 ≤ (m : ℝ) ∧
      (4 / 5 : ℝ) ≤
        (Matrix.ridgeLeverageProductMeasure X lam hX hlam m).real
          {ω : Fin m → Fin 2 | IsEpsilonCloseRidge X lam hX hlam thetaLin eps ω} := by
  intro X lam eps delta m thetaLin hX hlam
  have hdim : Matrix.statDim X lam = 1 :=
    (Matrix.ridgeLeverage_witness_fin_two).2.1
  have hm_log :
      3 * ((Matrix.statDim X lam + 1) * Real.log (2 * (Fintype.card (Fin 2) : ℝ) / delta)) /
        eps ^ 2 ≤ (m : ℝ) := by
    rw [hdim, Fintype.card_fin]
    have he1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have he2 : (4 : ℝ) < Real.exp 2 := by
      rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
      nlinarith
    have he4 : (16 : ℝ) < Real.exp 4 := by
      rw [show Real.exp 4 = Real.exp 2 * Real.exp 2 by rw [← Real.exp_add]; norm_num]
      nlinarith
    have he5 : (32 : ℝ) < Real.exp 5 := by
      rw [show Real.exp 5 = Real.exp 4 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
      nlinarith
    have hlog : Real.log (2 * ((2 : ℕ) : ℝ) / (1 / 5 : ℝ)) ≤ 5 := by
      have hlt : 2 * ((2 : ℕ) : ℝ) / (1 / 5 : ℝ) < Real.exp 5 := by linarith
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt |>.le
    dsimp only [eps, delta, m]
    norm_num at hlog ⊢
    linarith
  refine ⟨hm_log, ?_⟩
  have hmain := probReal_epsilonCloseRidgeFull X hX hlam thetaLin (by norm_num : 0 < m)
    (by norm_num : (0 : ℝ) < eps) (by norm_num : eps < 1 / 2) (by norm_num : (0 : ℝ) < delta)
    hm_log
  dsimp only [eps, delta] at hmain
  linarith

end CounterexampleAndWitness

end Papers.arxiv_2511_02100
