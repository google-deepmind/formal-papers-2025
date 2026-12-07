module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19290.QueryModel
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianHutchinson
public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import TauCeti.Probability.Distributions.Rademacher.Basic

import all Papers.arxiv_2507_19290.QueryModel
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rademacher Frobenius-Norm Sketching and One-Sided Hutchinson Algorithm

Formalization of the first half of Section 3.1 of
`arXiv:2507.19290v2` (L312–340):

1. **Rademacher Frobenius-norm sketching (`fact:hutch_standard`, L318)**: `fact_hutch_standard`
   (`ℓ ≥ 41 * log (2 / δ) / ε ^ 2`), `fact_hutch_standard_le_half` (`δ ≤ 1 / 2` with
   `ℓ ≥ 82 * log (1 / δ) / ε ^ 2`), `fact_hutch_standard_pi`, and the `n = 2` counterexample
   `fact_hutch_standard_counterexample` refuting unguarded `log (1 / δ)` as `δ → 1⁻`.
2. **Standard one-sided Hutchinson (`clm:one_sided_hutch`, L331)**: `oneSidedHutchAlg`,
   `isOneSided_oneSidedHutchAlg`, `isMeasurable_oneSidedHutchAlg`, `oneSidedHutchQueries_le`,
   `clm_one_sided_hutch`, and `exists_one_sided_hutch_alg`.

## Formalization Notes

- `\label{fact:hutch_standard}` (L318) states `ℓ ≥ c * log (1 / δ) / ε ^ 2` without guarding
  `δ → 1⁻` (refuted by `fact_hutch_standard_counterexample`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2507_19290

/-! ### 1. Rademacher Frobenius-Norm Sketching (`fact:hutch_standard`) -/

section HutchinsonSketching

/-- Scaled `n × ℓ` Rademacher sketching matrix with entries `r q i / √ℓ`. -/
def scaledRademacherSketch (n ℓ : ℕ) (r : Fin ℓ → Fin n → ℝ) : Matrix (Fin n) (Fin ℓ) ℝ :=
  Matrix.of fun i q ↦ r q i / √(ℓ : ℝ)

/-- Definitional unfolding of `scaledRademacherSketch`. -/
lemma scaledRademacherSketch_def (n ℓ : ℕ) (r : Fin ℓ → Fin n → ℝ) :
    scaledRademacherSketch n ℓ r = Matrix.of fun i q ↦ r q i / √(ℓ : ℝ) := by rfl

/-- Entrywise evaluation of `scaledRademacherSketch`. -/
@[simp, grind =]
theorem scaledRademacherSketch_apply (n ℓ : ℕ) (r : Fin ℓ → Fin n → ℝ) (i : Fin n) (q : Fin ℓ) :
    scaledRademacherSketch n ℓ r i q = r q i / √(ℓ : ℝ) := by rfl

/-- Canonical product Rademacher probability measure on `Fin ℓ × Fin n → ℝ`. -/
def rademacherSketchMeasure (n ℓ : ℕ) : Measure (Fin ℓ × Fin n → ℝ) :=
  Measure.pi fun _ : Fin ℓ × Fin n ↦ TauCeti.Probability.rademacherMeasure

/-- Definitional unfolding of `rademacherSketchMeasure`. -/
lemma rademacherSketchMeasure_def (n ℓ : ℕ) :
    rademacherSketchMeasure n ℓ =
      Measure.pi fun _ : Fin ℓ × Fin n ↦ TauCeti.Probability.rademacherMeasure := by rfl

instance instIsProbabilityMeasure_rademacherSketchMeasure (n ℓ : ℕ) :
    IsProbabilityMeasure (rademacherSketchMeasure n ℓ) := by
  rw [rademacherSketchMeasure_def]; infer_instance

/-- Coordinate projections on `rademacherSketchMeasure n ℓ` are jointly independent. -/
theorem iIndepFun_rademacherSketchMeasure (n ℓ : ℕ) :
    iIndepFun (fun (p : Fin ℓ × Fin n) (ω : Fin ℓ × Fin n → ℝ) ↦ ω p)
      (rademacherSketchMeasure n ℓ) := by
  rw [rademacherSketchMeasure_def]
  exact iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id

/-- Each coordinate `(q, i)` under `rademacherSketchMeasure n ℓ` has Rademacher law. -/
theorem hasLaw_rademacherSketchMeasure (n ℓ : ℕ) (q : Fin ℓ) (i : Fin n) :
    HasLaw (fun ω : Fin ℓ × Fin n → ℝ ↦ ω (q, i)) TauCeti.Probability.rademacherMeasure
      (rademacherSketchMeasure n ℓ) := by
  rw [rademacherSketchMeasure_def]
  exact ⟨(measurable_pi_apply (q, i)).aemeasurable, (measurePreserving_eval _ (q, i)).map_eq⟩

/-- Entrywise measurability of a matrix-valued map implies measurability of its Frobenius norm. -/
theorem measurable_frobeniusNorm {α m' n' : Type*} [MeasurableSpace α] [Fintype m'] [Fintype n']
    (M : α → Matrix m' n' ℝ) (hM : ∀ i j, Measurable fun a ↦ M a i j) :
    Measurable fun a ↦ (open scoped Matrix.Norms.Frobenius in ‖M a‖) := by
  open scoped Matrix.Norms.Frobenius in
  simp_rw [Matrix.frobenius_norm_def]; fun_prop

private lemma aemeasurable_frobeniusNorm {α m' n' : Type*} [MeasurableSpace α] {P : Measure α}
    [Fintype m'] [Fintype n'] (M : α → Matrix m' n' ℝ)
    (hM : ∀ i j, AEMeasurable (fun a ↦ M a i j) P) :
    AEMeasurable (fun a ↦ open scoped Matrix.Norms.Frobenius in ‖M a‖) P := by
  open scoped Matrix.Norms.Frobenius in
  simp_rw [Matrix.frobenius_norm_def]; fun_prop

private lemma trace_transpose_mul_self_eq_sum_sq {m' n' : Type*} [Fintype m'] [Fintype n']
    (M : Matrix m' n' ℝ) : (Mᵀ * M).trace = ∑ i : m', ∑ j : n', M i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

private lemma l2OpNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ (open scoped Matrix.Norms.L2Operator in ‖M‖) :=
  open scoped Matrix.Norms.L2Operator in norm_nonneg M

/-- Squared Frobenius norm of `C * S` equals the multi-sample Hutchinson trace estimator of
`Cᵀ * C` evaluated on the Rademacher columns. -/
theorem frobenius_norm_sq_mul_scaledRademacherSketch_eq_hutchinsonSampleEst
    {n ℓ : ℕ} {m : Type*} [Fintype m] {Ω : Type*} (C : Matrix m (Fin n) ℝ)
    (r : Fin ℓ → Fin n → Ω → ℝ) (ω : Ω) :
    (open scoped Matrix.Norms.Frobenius in
      ‖C * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)‖ ^ 2) =
      ProbabilityTheory.hutchinsonSampleEst (Cᵀ * C) ℓ r ω := by
  open scoped Matrix.Norms.Frobenius in
  rcases Nat.eq_zero_or_pos ℓ with rfl | _hℓ
  · have hzero : C * scaledRademacherSketch n 0 (fun q i ↦ r q i ω) = 0 := by
      ext k q; exact Fin.elim0 q
    rw [hzero, norm_zero, sq, mul_zero, ProbabilityTheory.hutchinsonSampleEst_zero]
  · rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
      trace_transpose_mul_self_eq_sum_sq, ProbabilityTheory.hutchinsonSampleEst_def,
      Finset.sum_comm]
    simp only [Matrix.mul_apply, scaledRademacherSketch_apply, ProbabilityTheory.hutchinsonEst_def,
      ProbabilityTheory.quadForm_def, Matrix.transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hsq : √(ℓ : ℝ) * √(ℓ : ℝ) = (ℓ : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg ℓ)
    have hterm (k : m) :
        (∑ i : Fin n, C k i * (r q i ω / √(ℓ : ℝ))) ^ 2 =
          (ℓ : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, C k i * C k j * r q i ω * r q j ω := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc (C k i * (r q i ω / √(ℓ : ℝ))) * (C k j * (r q j ω / √(ℓ : ℝ)))
          = (C k i * C k j * r q i ω * r q j ω) / (√(ℓ : ℝ) * √(ℓ : ℝ)) := by ring
        _ = (ℓ : ℝ)⁻¹ * (C k i * C k j * r q i ω * r q j ω) := by rw [hsq, div_eq_inv_mul]
    simp_rw [hterm, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.sum_mul]

private lemma offDiag_rademacher_bounds {n : ℕ} {m : Type*} [Fintype m]
    (C : Matrix m (Fin n) ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, (Cᵀ * C).offDiagPart i j ^ 2 ≤
        (open scoped Matrix.Norms.Frobenius in ‖C‖) ^ 4) ∧
      ((open scoped Matrix.Norms.L2Operator in ‖(Cᵀ * C).offDiagPart‖) ≤
        (open scoped Matrix.Norms.Frobenius in ‖C‖) ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  let A := Cᵀ * C
  have hA_psd : A.PosSemidef := by
    simpa [A, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self C
  have hA_frob : ‖A‖ ≤ ‖C‖ ^ 2 := by
    simpa [A, Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self] using
      hA_psd.frobenius_norm_le_trace
  have hsq_eq (M : Matrix (Fin n) (Fin n) ℝ) : ∑ i, ∑ j, M i j ^ 2 = ‖M‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, trace_transpose_mul_self_eq_sum_sq]
  have hoff_sum_sq : ∑ i : Fin n, ∑ j : Fin n, A.offDiagPart i j ^ 2 ≤ ‖C‖ ^ 4 := by
    calc ∑ i : Fin n, ∑ j : Fin n, A.offDiagPart i j ^ 2
        ≤ ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := Matrix.sum_sq_offDiagPart_le A
      _ = ‖A‖ ^ 2 := hsq_eq A
      _ ≤ (‖C‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hA_frob 2
      _ = ‖C‖ ^ 4 := by ring
  have hoff_frob_sq : ‖A.offDiagPart‖ ^ 2 ≤ (‖C‖ ^ 2) ^ 2 := by
    rw [← hsq_eq A.offDiagPart]; exact hoff_sum_sq.trans_eq (by ring)
  exact ⟨hoff_sum_sq,
    (Matrix.l2_opNorm_le_frobenius A.offDiagPart).trans (le_of_sq_le_sq hoff_frob_sq (sq_nonneg _))⟩

private lemma frobenius_rel_of_sq_abs_le {c x ε : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (h : |x ^ 2 - c ^ 2| ≤ ε * c ^ 2) :
    (1 - ε) * c ≤ x ∧ x ≤ (1 + ε) * c := by
  have hlo : (1 - ε) * c ^ 2 ≤ x ^ 2 := by linarith [(abs_le.mp h).1]
  have hhi : x ^ 2 ≤ (1 + ε) * c ^ 2 := by linarith [(abs_le.mp h).2]
  have h1 : ((1 - ε) * c) ^ 2 ≤ x ^ 2 :=
    ((mul_le_mul_of_nonneg_right (by nlinarith : (1 - ε) ^ 2 ≤ 1 - ε) (sq_nonneg c)).trans_eq'
      (by ring)).trans hlo
  have h2 : x ^ 2 ≤ ((1 + ε) * c) ^ 2 :=
    hhi.trans ((mul_le_mul_of_nonneg_right (by nlinarith : 1 + ε ≤ (1 + ε) ^ 2)
      (sq_nonneg c)).trans_eq (by ring))
  exact ⟨le_of_sq_le_sq h1 hx, le_of_sq_le_sq h2 (mul_nonneg (by linarith) hc)⟩

/-- Strict failure probability bound `< δ` for `(1 ± ε)` Rademacher Frobenius-norm sketching. -/
theorem fact_hutch_standard_fail_lt {n ℓ : ℕ} {m : Type*} [Fintype m]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : Fin ℓ → Fin n → Ω → ℝ} (hindep : iIndepFun (fun p : Fin ℓ × Fin n ↦ r p.1 p.2) P)
    (hr : ∀ q i, HasLaw (r q i) TauCeti.Probability.rademacherMeasure P)
    (C : Matrix m (Fin n) ℝ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hℓ : 41 * Real.log (2 / δ) / ε ^ 2 ≤ (ℓ : ℝ)) :
    P.real {ω | ¬((1 - ε) * (open scoped Matrix.Norms.Frobenius in ‖C‖) ≤
        (open scoped Matrix.Norms.Frobenius in
          ‖C * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)‖) ∧
        (open scoped Matrix.Norms.Frobenius in
          ‖C * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)‖) ≤
        (1 + ε) * (open scoped Matrix.Norms.Frobenius in ‖C‖))} < δ := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  open scoped Matrix.Norms.Frobenius in
  have hlog2_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hℓ_pos : 0 < ℓ := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hℓ)
  rcases eq_or_ne C 0 with rfl | hC0
  · have hempty : {ω | ¬((1 - ε) * ‖(0 : Matrix m (Fin n) ℝ)‖ ≤
        ‖(0 : Matrix m (Fin n) ℝ) * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)‖ ∧
        ‖(0 : Matrix m (Fin n) ℝ) * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)‖ ≤
        (1 + ε) * ‖(0 : Matrix m (Fin n) ℝ)‖)} = ∅ := by ext ω; simp
    rw [hempty, measureReal_empty]; exact hδ0
  · let A := Cᵀ * C
    have hC_pos : 0 < ‖C‖ := norm_pos_iff.mpr hC0
    have hAtr : A.trace = ‖C‖ ^ 2 := by
      simpa [A] using (Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self C).symm
    rcases eq_or_ne A.offDiagPart 0 with hoff0 | hoff_ne
    · have hae_sq : ∀ᵐ ω ∂P, ∀ q i, r q i ω ^ 2 = 1 := by
        rw [ae_all_iff]; intro q; rw [ae_all_iff]; intro i
        exact (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
          (hr q i).map_eq).mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
      have hae_good : ∀ᵐ ω ∂P, (1 - ε) * ‖C‖ ≤
          ‖C * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)‖ ∧
          ‖C * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)‖ ≤ (1 + ε) * ‖C‖ := by
        filter_upwards [hae_sq] with ω hω
        have hquad (q : Fin ℓ) : ProbabilityTheory.hutchinsonEst A (r q) ω = A.trace := by
          rw [ProbabilityTheory.hutchinsonEst_def,
            ProbabilityTheory.quadForm_eq_diag_add_offDiag A (r q) ω, hoff0,
            ProbabilityTheory.quadForm_zero, add_zero]
          simp only [Matrix.trace, Matrix.diag_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hω q i, mul_one]
        have hest : ProbabilityTheory.hutchinsonSampleEst A ℓ r ω = A.trace := by
          have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ_pos.ne'
          rw [ProbabilityTheory.hutchinsonSampleEst_def]
          simp_rw [hquad, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc]
          rw [inv_mul_cancel₀ hℓ0, one_mul]
        have hnorm_sq : ‖C * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)‖ ^ 2 = ‖C‖ ^ 2 := by
          rw [frobenius_norm_sq_mul_scaledRademacherSketch_eq_hutchinsonSampleEst, hest, hAtr]
        have hnorm_eq : ‖C * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)‖ = ‖C‖ :=
          le_antisymm (le_of_sq_le_sq hnorm_sq.le (norm_nonneg _))
            (le_of_sq_le_sq hnorm_sq.symm.le (norm_nonneg _))
        rw [hnorm_eq]
        exact ⟨mul_le_of_le_one_left (norm_nonneg _) (by linarith),
          le_mul_of_one_le_left (norm_nonneg _) (by linarith)⟩
      rw [measureReal_def, ae_iff.mp hae_good, ENNReal.toReal_zero]; exact hδ0
    · let t : ℝ := ε * ‖C‖ ^ 2
      have ht_pos : 0 < t := mul_pos hε0 (pow_pos hC_pos 2)
      have hsub : {ω | ¬((1 - ε) * ‖C‖ ≤
            ‖C * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)‖ ∧
            ‖C * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)‖ ≤ (1 + ε) * ‖C‖)} ⊆
          {ω | t ≤ |ProbabilityTheory.hutchinsonSampleEst A ℓ r ω - A.trace|} := by
        intro ω hω
        change ¬((1 - ε) * ‖C‖ ≤ ‖C * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)‖ ∧
          ‖C * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)‖ ≤ (1 + ε) * ‖C‖) at hω
        change t ≤ |ProbabilityTheory.hutchinsonSampleEst A ℓ r ω - A.trace|
        refine le_of_not_gt fun hlt ↦ hω ?_
        rw [← frobenius_norm_sq_mul_scaledRademacherSketch_eq_hutchinsonSampleEst, hAtr] at hlt
        exact frobenius_rel_of_sq_abs_le (norm_nonneg _) (norm_nonneg _) hε0.le hε1.le hlt.le
      have hhw := ProbabilityTheory.measureReal_abs_hutchinsonSampleEst_sub_trace_ge_le_rademacher
        A hℓ_pos hindep hr ht_pos.le
      obtain ⟨hsum_sq, hop_le⟩ := offDiag_rademacher_bounds C
      let D : ℝ := 2 * (16 * ∑ i : Fin n, ∑ j : Fin n, A.offDiagPart i j ^ 2 +
        4 * (open scoped Matrix.Norms.L2Operator in ‖A.offDiagPart‖) * t)
      have hsum_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, A.offDiagPart i j ^ 2 := by
        obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀, A.offDiagPart i₀ j₀ ≠ 0 := by
          by_contra! h0; exact hoff_ne (Matrix.ext fun i j ↦ h0 i j)
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hij)
          ((Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀)).trans
            (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ i₀)))
      have hop_nn : 0 ≤ (open scoped Matrix.Norms.L2Operator in ‖A.offDiagPart‖) :=
        l2OpNorm_nonneg A.offDiagPart
      have hD_pos : 0 < D := by dsimp [D]; positivity
      have hD_le : D ≤ 40 * ‖C‖ ^ 4 := by
        have hmul_le : 4 * (open scoped Matrix.Norms.L2Operator in ‖A.offDiagPart‖) * t ≤
            4 * ‖C‖ ^ 2 * (1 * ‖C‖ ^ 2) := by
          gcongr; exact mul_le_mul_of_nonneg_right hε1.le (sq_nonneg _)
        dsimp [D]; linarith
      have hnum_ge : 41 * Real.log (2 / δ) * ‖C‖ ^ 4 ≤ (ℓ : ℝ) * t ^ 2 := by
        have h1 : 41 * Real.log (2 / δ) ≤ (ℓ : ℝ) * ε ^ 2 :=
          (div_le_iff₀ (sq_pos_of_pos hε0)).mp hℓ
        rw [show (ℓ : ℝ) * t ^ 2 = ((ℓ : ℝ) * ε ^ 2) * ‖C‖ ^ 4 by dsimp [t]; ring]
        exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg _) 4)
      have hexp_ge : Real.log (2 / δ) < (ℓ : ℝ) * t ^ 2 / D := by
        have hC4 : 0 < ‖C‖ ^ 4 := pow_pos hC_pos 4
        calc Real.log (2 / δ)
            = (40 * Real.log (2 / δ) * ‖C‖ ^ 4) / (40 * ‖C‖ ^ 4) := by
              field_simp [hC4.ne']
          _ < (41 * Real.log (2 / δ) * ‖C‖ ^ 4) / (40 * ‖C‖ ^ 4) :=
              div_lt_div_of_pos_right (by nlinarith) (by positivity)
          _ ≤ ((ℓ : ℝ) * t ^ 2) / (40 * ‖C‖ ^ 4) :=
              div_le_div_of_nonneg_right hnum_ge (by positivity)
          _ ≤ ((ℓ : ℝ) * t ^ 2) / D :=
              div_le_div_of_nonneg_left (by positivity) hD_pos hD_le
      have hexp_lt : 2 * Real.exp (-((ℓ : ℝ) * t ^ 2) / D) < δ := by
        have hlt_exp : Real.exp (-((ℓ : ℝ) * t ^ 2) / D) < δ / 2 := by
          rw [neg_div, Real.exp_neg, ← inv_div (2 : ℝ) δ]
          exact (inv_lt_inv₀ (Real.exp_pos _) (div_pos two_pos hδ0)).mpr
            ((Real.exp_log (div_pos two_pos hδ0)).symm.trans_lt (Real.exp_lt_exp.mpr hexp_ge))
        linarith
      exact (measureReal_mono hsub (measure_ne_top P _)).trans_lt (hhw.trans_lt hexp_lt)

/-- **Frobenius-norm sketching (`\label{fact:hutch_standard}`, L318)**: for `ε, δ ∈ (0, 1)` and
`ℓ ≥ 41 * log (2 / δ) / ε ^ 2`, an `n × ℓ` i.i.d. scaled Rademacher sketch `S` preserves the
Frobenius norm of any `m × n` matrix `C` up to `1 ± ε` with probability `> 1 - δ`. -/
theorem fact_hutch_standard {n ℓ : ℕ} {m : Type*} [Fintype m]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : Fin ℓ → Fin n → Ω → ℝ} (hindep : iIndepFun (fun p : Fin ℓ × Fin n ↦ r p.1 p.2) P)
    (hr : ∀ q i, HasLaw (r q i) TauCeti.Probability.rademacherMeasure P)
    (C : Matrix m (Fin n) ℝ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hℓ : 41 * Real.log (2 / δ) / ε ^ 2 ≤ (ℓ : ℝ)) :
    1 - δ < P.real {ω | (1 - ε) * (open scoped Matrix.Norms.Frobenius in ‖C‖) ≤
        (open scoped Matrix.Norms.Frobenius in
          ‖C * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)‖) ∧
        (open scoped Matrix.Norms.Frobenius in
          ‖C * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)‖) ≤
        (1 + ε) * (open scoped Matrix.Norms.Frobenius in ‖C‖)} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  open scoped Matrix.Norms.Frobenius in
  let S : Set Ω := {ω | (1 - ε) * ‖C‖ ≤ ‖C * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)‖ ∧
    ‖C * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)‖ ≤ (1 + ε) * ‖C‖}
  have hnorm_ae := aemeasurable_frobeniusNorm
    (fun ω ↦ C * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)) fun k q ↦ by
      simp only [Matrix.mul_apply, scaledRademacherSketch_apply]
      exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        ((hr q i).aemeasurable.div_const _).const_mul (C k i)
  have hnull : NullMeasurableSet S P :=
    (nullMeasurableSet_le aemeasurable_const hnorm_ae).inter
      (nullMeasurableSet_le hnorm_ae aemeasurable_const)
  have hcompl := probReal_compl_eq_one_sub₀ hnull
  have hfail : P.real Sᶜ < δ := fact_hutch_standard_fail_lt hindep hr C hε0 hε1 hδ0 hδ1 hℓ
  linarith

/-- **Frobenius-norm sketching (`δ ∈ (0, 1 / 2]` specialization)**: for `ε ∈ (0, 1)`,
`δ ∈ (0, 1 / 2]`, and `ℓ ≥ 82 * log (1 / δ) / ε ^ 2`,
`(1 - ε) * ‖C‖_F ≤ ‖C * S‖_F ≤ (1 + ε) * ‖C‖_F` holds with probability `> 1 - δ`. -/
theorem fact_hutch_standard_le_half {n ℓ : ℕ} {m : Type*} [Fintype m]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : Fin ℓ → Fin n → Ω → ℝ} (hindep : iIndepFun (fun p : Fin ℓ × Fin n ↦ r p.1 p.2) P)
    (hr : ∀ q i, HasLaw (r q i) TauCeti.Probability.rademacherMeasure P)
    (C : Matrix m (Fin n) ℝ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hℓ : 82 * Real.log (1 / δ) / ε ^ 2 ≤ (ℓ : ℝ)) :
    1 - δ < P.real {ω | (1 - ε) * (open scoped Matrix.Norms.Frobenius in ‖C‖) ≤
        (open scoped Matrix.Norms.Frobenius in
          ‖C * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)‖) ∧
        (open scoped Matrix.Norms.Frobenius in
          ‖C * scaledRademacherSketch n ℓ (fun q i ↦ r q i ω)‖) ≤
        (1 + ε) * (open scoped Matrix.Norms.Frobenius in ‖C‖)} := by
  have h2 : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  have hsq : 2 / δ ≤ (1 / δ) ^ 2 := by
    calc 2 / δ = 2 * (1 / δ) := by ring
      _ ≤ (1 / δ) * (1 / δ) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (1 / δ) ^ 2 := by ring
  have hlog : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
    calc Real.log (2 / δ) ≤ Real.log ((1 / δ) ^ 2) := Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log (1 / δ) := by rw [Real.log_pow]; norm_num
  have hℓ' : 41 * Real.log (2 / δ) / ε ^ 2 ≤ (ℓ : ℝ) := by
    calc 41 * Real.log (2 / δ) / ε ^ 2
        ≤ 41 * (2 * Real.log (1 / δ)) / ε ^ 2 := by gcongr
      _ = 82 * Real.log (1 / δ) / ε ^ 2 := by ring
      _ ≤ (ℓ : ℝ) := hℓ
  exact fact_hutch_standard hindep hr C hε0 hε1 hδ0 (hδhalf.trans_lt (by norm_num)) hℓ'

/-- Canonical product-measure specialization of `fact_hutch_standard`. -/
theorem fact_hutch_standard_pi {n ℓ : ℕ} {m : Type*} [Fintype m]
    (C : Matrix m (Fin n) ℝ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hℓ : 41 * Real.log (2 / δ) / ε ^ 2 ≤ (ℓ : ℝ)) :
    1 - δ < (rademacherSketchMeasure n ℓ).real
      {ω | (1 - ε) * (open scoped Matrix.Norms.Frobenius in ‖C‖) ≤
          (open scoped Matrix.Norms.Frobenius in
            ‖C * scaledRademacherSketch n ℓ (fun q i ↦ ω (q, i))‖) ∧
          (open scoped Matrix.Norms.Frobenius in
            ‖C * scaledRademacherSketch n ℓ (fun q i ↦ ω (q, i))‖) ≤
          (1 + ε) * (open scoped Matrix.Norms.Frobenius in ‖C‖)} :=
  fact_hutch_standard (iIndepFun_rademacherSketchMeasure n ℓ)
    (hasLaw_rademacherSketchMeasure n ℓ) C hε0 hε1 hδ0 hδ1 hℓ

/-- Counterexample for `README.md#formalization-notes` (`n = 2`): for every fixed constant `c > 0`
and threshold
`δ₀ < 1`, there exist `ε ∈ (0, 1)`, `δ ∈ (δ₀, 1)`, `ℓ = 1 ≥ c * log (1 / δ) / ε ^ 2`, and a
nonzero `2 × 2` matrix `C` for which the `1 ± ε` Frobenius-norm sketching event under
`rademacherSketchMeasure 2 1` has probability `0`. -/
theorem fact_hutch_standard_counterexample (c : ℝ) (hc : 0 < c) (δ₀ : ℝ) (hδ₀ : δ₀ < 1) :
    ∃ (ε δ : ℝ) (ℓ : ℕ) (C : Matrix (Fin 2) (Fin 2) ℝ),
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧ δ ∈ Set.Ioo δ₀ 1 ∧ δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < ℓ ∧ c * Real.log (1 / δ) / ε ^ 2 ≤ (ℓ : ℝ) ∧ C ≠ 0 ∧
      (rademacherSketchMeasure 2 ℓ).real
        {ω | (1 - ε) * (open scoped Matrix.Norms.Frobenius in ‖C‖) ≤
            (open scoped Matrix.Norms.Frobenius in
              ‖C * scaledRademacherSketch 2 ℓ (fun q i ↦ ω (q, i))‖) ∧
            (open scoped Matrix.Norms.Frobenius in
              ‖C * scaledRademacherSketch 2 ℓ (fun q i ↦ ω (q, i))‖) ≤
            (1 + ε) * (open scoped Matrix.Norms.Frobenius in ‖C‖)} = 0 := by
  let ε : ℝ := 1 / 3
  let δ : ℝ := max (max (1 / 2 : ℝ) ((1 + δ₀) / 2)) (Real.exp (-(1 / 9 : ℝ) / c))
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hδ_lt_one : δ < 1 :=
    max_lt (max_lt (by norm_num) (by linarith))
      (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hc))
  have hδ_gt_δ₀ : δ₀ < δ :=
    lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hℓ_bound : c * Real.log (1 / δ) / ε ^ 2 ≤ ((1 : ℕ) : ℝ) := by
    have hlog_le : Real.log (1 / δ) ≤ (1 / 9 : ℝ) / c := by
      have h1 : 1 / δ ≤ Real.exp ((1 / 9 : ℝ) / c) := by
        rw [one_div, inv_le_comm₀ hδ_pos (Real.exp_pos _), ← Real.exp_neg, ← neg_div]
        exact le_max_right _ _
      exact (Real.log_le_log (one_div_pos.mpr hδ_pos) h1).trans_eq (Real.log_exp _)
    rw [show ε ^ 2 = (1 / 9 : ℝ) by dsimp [ε]; norm_num, Nat.cast_one]
    calc c * Real.log (1 / δ) / (1 / 9 : ℝ)
        ≤ c * ((1 / 9 : ℝ) / c) / (1 / 9 : ℝ) := by gcongr
      _ = 1 := by field_simp [hc.ne']
  have hC_ne : C ≠ 0 := fun h ↦ by have := congr_fun (congr_fun h 0) 0; simp [C] at this
  open scoped Matrix.Norms.Frobenius in
  have hC_norm : ‖C‖ = √2 := by
    have hsq : ‖C‖ ^ 2 = 2 := by
      rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
        trace_transpose_mul_self_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [C]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg C), hsq]
  have hae_out : ∀ᵐ ω ∂rademacherSketchMeasure 2 1,
      ¬((1 - ε) * ‖C‖ ≤ ‖C * scaledRademacherSketch 2 1 (fun q i ↦ ω (q, i))‖ ∧
        ‖C * scaledRademacherSketch 2 1 (fun q i ↦ ω (q, i))‖ ≤ (1 + ε) * ‖C‖) := by
    have h0 := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hasLaw_rademacherSketchMeasure 2 1 0 0).map_eq
    have h1 := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hasLaw_rademacherSketchMeasure 2 1 0 1).map_eq
    filter_upwards [h0, h1] with ω hω0 hω1
    have hS_sq : ‖C * scaledRademacherSketch 2 1 (fun q i ↦ ω (q, i))‖ ^ 2 =
        (ω (0, 0) + ω (0, 1)) ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
        trace_transpose_mul_self_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [C, Matrix.mul_apply, Fin.sum_univ_two]
    have hS_norm : ‖C * scaledRademacherSketch 2 1 (fun q i ↦ ω (q, i))‖ =
        |ω (0, 0) + ω (0, 1)| := by
      rw [← Real.sqrt_sq (norm_nonneg _), hS_sq, Real.sqrt_sq_eq_abs]
    rw [hC_norm, hS_norm]
    have hcases : |ω (0, 0) + ω (0, 1)| = 2 ∨ |ω (0, 0) + ω (0, 1)| = 0 := by
      rcases hω0 with ha | ha <;> rcases hω1 with hb | hb <;> rw [ha, hb] <;> norm_num
    rcases hcases with h2 | h0'
    · intro ⟨_, hhi⟩; rw [h2] at hhi
      have hsq : (2 : ℝ) ^ 2 ≤ ((1 + 1 / 3 : ℝ) * √2) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by simpa [ε] using hhi) 2
      rw [mul_pow, Real.sq_sqrt zero_le_two] at hsq; norm_num at hsq
    · intro ⟨hlo, _⟩; rw [h0'] at hlo
      have : (0 : ℝ) < (1 - 1 / 3 : ℝ) * √2 := mul_pos (by norm_num) (Real.sqrt_pos.mpr zero_lt_two)
      dsimp [ε] at hlo; linarith
  have hzero : rademacherSketchMeasure 2 1
      {ω | (1 - ε) * ‖C‖ ≤ ‖C * scaledRademacherSketch 2 1 (fun q i ↦ ω (q, i))‖ ∧
        ‖C * scaledRademacherSketch 2 1 (fun q i ↦ ω (q, i))‖ ≤ (1 + ε) * ‖C‖} = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr hae_out
  exact ⟨ε, δ, 1, C, ⟨by norm_num, by norm_num⟩, ⟨hδ_gt_δ₀, hδ_lt_one⟩,
    ⟨hδ_pos, hδ_lt_one⟩, Nat.one_pos, hℓ_bound, hC_ne,
    by rw [measureReal_def, hzero, ENNReal.toReal_zero]⟩

end HutchinsonSketching

/-! ### 2. Standard One-Sided Hutchinson Sketching (`clm:one_sided_hutch`) -/

section OneSidedHutch

/-- Assemble an `n × ℓ` matrix whose columns are `cols q : Fin n → ℝ`. -/
def matFromCols {n ℓ : ℕ} (cols : Fin ℓ → Fin n → ℝ) : Matrix (Fin n) (Fin ℓ) ℝ :=
  Matrix.of fun i q ↦ cols q i

/-- Definitional unfolding of `matFromCols`. -/
lemma matFromCols_def {n ℓ : ℕ} (cols : Fin ℓ → Fin n → ℝ) :
    matFromCols cols = Matrix.of fun i q ↦ cols q i := by rfl

/-- Entrywise evaluation of `matFromCols`. -/
@[simp] theorem matFromCols_apply {n ℓ : ℕ} (cols : Fin ℓ → Fin n → ℝ) (i : Fin n) (q : Fin ℓ) :
    matFromCols cols i q = cols q i := by rfl

private lemma evalPrefix_nonadaptive {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveMatvecAlg n m Ω Out) (queryVec : Ω → Fin m → Fin n → ℝ)
    (hstep : ∀ k ω h, alg.step k ω h = (false, queryVec ω k))
    (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m) (j : Fin k),
      alg.evalPrefix ω A k hk j = A *ᵥ queryVec ω ⟨j.1, lt_of_lt_of_le j.isLt hk⟩
  | 0, _, j => Fin.elim0 j
  | k + 1, hk, j => by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [alg.evalPrefix_last ω A hk, hstep]; dsimp only; rw [matvecSide_false]; rfl
    · rw [alg.evalPrefix_castSucc ω A hk i]
      exact evalPrefix_nonadaptive alg queryVec hstep ω A k (Nat.le_of_succ_le hk) i

/-- Transcript evaluation for a non-adaptive right-matvec `AdaptiveMatvecAlg`. -/
theorem evalAnswers_nonadaptive {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveMatvecAlg n m Ω Out) (queryVec : Ω → Fin m → Fin n → ℝ)
    (hstep : ∀ k ω h, alg.step k ω h = (false, queryVec ω k))
    (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin m) :
    alg.evalAnswers ω A j = A *ᵥ queryVec ω j :=
  evalPrefix_nonadaptive alg queryVec hstep ω A m le_rfl j

/-- Assembling `A *ᵥ (r q · / √ℓ)` columns yields the right matrix product with
`scaledRademacherSketch n ℓ r`. -/
theorem matFromCols_mulVec_sketch {n ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin ℓ → Fin n → ℝ) :
    matFromCols (fun q : Fin ℓ ↦ A *ᵥ fun i ↦ r q i / √(ℓ : ℝ)) =
      A * scaledRademacherSketch n ℓ r := by
  ext i q
  simp only [matFromCols_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    scaledRademacherSketch_apply]

/-- Number of one-sided matvec queries `⌈41 * log (2 * |F| / δ) / (ε / 3) ^ 2⌉` used by
`oneSidedHutchAlg`. -/
def oneSidedHutchQueries {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) : ℕ :=
  Nat.ceil (41 * Real.log (2 * (F.card : ℝ) / δ) / (ε / 3) ^ 2)

/-- Definitional unfolding of `oneSidedHutchQueries`. -/
lemma oneSidedHutchQueries_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    oneSidedHutchQueries F ε δ =
      Nat.ceil (41 * Real.log (2 * (F.card : ℝ) / δ) / (ε / 3) ^ 2) := by rfl

/-- Standard one-sided Hutchinson sketching algorithm: draws an
`n × ℓ` scaled Rademacher matrix `S`, queries `Z = A * S` via `ℓ` right matvecs, and outputs
`B̃ ∈ F` minimizing `‖Z - B * S‖_F`. -/
def oneSidedHutchAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty)
    (ε δ : ℝ) :
    AdaptiveMatvecAlg n (oneSidedHutchQueries F ε δ)
      (Fin (oneSidedHutchQueries F ε δ) × Fin n → ℝ) (Matrix (Fin n) (Fin n) ℝ) where
  step k ω _ := (false, fun i ↦ ω (k, i) / √(oneSidedHutchQueries F ε δ : ℝ))
  output ω answers :=
    let e := finsetIdx F
    (finArgminPair F.card hF.card_pos
      (fun idx ↦ open scoped Matrix.Norms.Frobenius in
        ‖matFromCols answers - (e idx : Matrix (Fin n) (Fin n) ℝ) *
          scaledRademacherSketch n (oneSidedHutchQueries F ε δ) (fun q i ↦ ω (q, i))‖)
      (fun idx ↦ (e idx : Matrix (Fin n) (Fin n) ℝ))).2

/-- `oneSidedHutchAlg` issues only right matvecs (`IsOneSided`). -/
theorem isOneSided_oneSidedHutchAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ) : (oneSidedHutchAlg F hF ε δ).IsOneSided := by
  intro _ _ _; rfl

/-- `oneSidedHutchAlg` is jointly measurable. -/
theorem isMeasurable_oneSidedHutchAlg {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ) : (oneSidedHutchAlg F hF ε δ).IsMeasurable := by
  let ℓ := oneSidedHutchQueries F ε δ
  let e := finsetIdx F
  refine ⟨fun k ↦ Measurable.prodMk measurable_const (measurable_pi_iff.mpr fun i ↦ by fun_prop),
    ?_⟩
  refine measurable_snd.comp (measurable_finArgminPair F.card hF.card_pos
    (fun idx (p : (Fin ℓ × Fin n → ℝ) × (Fin ℓ → Fin n → ℝ)) ↦
      open scoped Matrix.Norms.Frobenius in
        ‖matFromCols p.2 - (e idx : Matrix (Fin n) (Fin n) ℝ) *
          scaledRademacherSketch n ℓ (fun q i ↦ p.1 (q, i))‖)
    (fun idx _ ↦ (e idx : Matrix (Fin n) (Fin n) ℝ)) (fun idx ↦ ?_)
    (fun _ ↦ measurable_const))
  refine measurable_frobeniusNorm _ fun i q ↦ ?_
  simp only [Matrix.sub_apply, matFromCols_apply, Matrix.mul_apply, scaledRademacherSketch_apply]
  fun_prop

/-- Every execution of `oneSidedHutchAlg` returns an element of `F`. -/
theorem oneSidedHutchAlg_run_mem {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ) (ω : Fin (oneSidedHutchQueries F ε δ) × Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (oneSidedHutchAlg F hF ε δ).run ω A ∈ F := by
  rw [AdaptiveMatvecAlg.run_def]
  let e := finsetIdx F
  obtain ⟨idx, hEq, _⟩ := finArgminPair_mem_and_min F.card hF.card_pos
    (fun idx ↦ open scoped Matrix.Norms.Frobenius in
      ‖matFromCols ((oneSidedHutchAlg F hF ε δ).evalAnswers ω A) -
        (e idx : Matrix (Fin n) (Fin n) ℝ) *
          scaledRademacherSketch n (oneSidedHutchQueries F ε δ) (fun q i ↦ ω (q, i))‖)
    (fun idx ↦ (e idx : Matrix (Fin n) (Fin n) ℝ))
  rw [show (oneSidedHutchAlg F hF ε δ).output ω
      ((oneSidedHutchAlg F hF ε δ).evalAnswers ω A) = (e idx : Matrix (Fin n) (Fin n) ℝ) from
    congrArg Prod.snd hEq]
  exact (e idx).2

/-- Explicit `O(log (|F| / δ) / ε ^ 2)` query-complexity upper bound for `oneSidedHutchAlg`. -/
theorem oneSidedHutchQueries_le {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF : F.Nonempty) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (oneSidedHutchQueries F ε δ : ℝ) ≤ 371 * Real.log (2 * (F.card : ℝ) / δ) / ε ^ 2 ∧
      (2 ≤ F.card ∨ δ ≤ 1 / 2 →
        (oneSidedHutchQueries F ε δ : ℝ) ≤ 742 * Real.log ((F.card : ℝ) / δ) / ε ^ 2) := by
  have hF1 : (1 : ℝ) ≤ F.card := by exact_mod_cast hF.card_pos
  have hlog_ge : (0.6931471803 : ℝ) < Real.log (2 * (F.card : ℝ) / δ) :=
    Real.log_two_gt_d9.trans (Real.log_lt_log two_pos (by rw [lt_div_iff₀ hδ0]; nlinarith))
  have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith
  have h1_le : (1 : ℝ) ≤ 2 * Real.log (2 * (F.card : ℝ) / δ) / ε ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hε0)]; linarith
  have hbound :
      (oneSidedHutchQueries F ε δ : ℝ) ≤ 371 * Real.log (2 * (F.card : ℝ) / δ) / ε ^ 2 := by
    rw [oneSidedHutchQueries_def]
    calc (Nat.ceil (41 * Real.log (2 * (F.card : ℝ) / δ) / (ε / 3) ^ 2) : ℝ)
        ≤ 41 * Real.log (2 * (F.card : ℝ) / δ) / (ε / 3) ^ 2 + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
      _ = 369 * Real.log (2 * (F.card : ℝ) / δ) / ε ^ 2 + 1 := by ring
      _ ≤ 369 * Real.log (2 * (F.card : ℝ) / δ) / ε ^ 2 +
            2 * Real.log (2 * (F.card : ℝ) / δ) / ε ^ 2 := by linarith
      _ = 371 * Real.log (2 * (F.card : ℝ) / δ) / ε ^ 2 := by ring
  refine ⟨hbound, fun hcond ↦ hbound.trans ?_⟩
  have hratio : (2 : ℝ) ≤ (F.card : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]
    rcases hcond with hF2 | hδh
    · have h2F : (2 : ℝ) ≤ F.card := by exact_mod_cast hF2
      nlinarith
    · nlinarith
  have hsq : 2 * (F.card : ℝ) / δ ≤ ((F.card : ℝ) / δ) ^ 2 := by
    calc 2 * (F.card : ℝ) / δ = 2 * ((F.card : ℝ) / δ) := by ring
      _ ≤ ((F.card : ℝ) / δ) * ((F.card : ℝ) / δ) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = ((F.card : ℝ) / δ) ^ 2 := by ring
  have hlog_dbl : Real.log (2 * (F.card : ℝ) / δ) ≤ 2 * Real.log ((F.card : ℝ) / δ) := by
    calc Real.log (2 * (F.card : ℝ) / δ) ≤ Real.log (((F.card : ℝ) / δ) ^ 2) :=
          Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log ((F.card : ℝ) / δ) := by rw [Real.log_pow]; norm_num
  calc 371 * Real.log (2 * (F.card : ℝ) / δ) / ε ^ 2
      ≤ 371 * (2 * Real.log ((F.card : ℝ) / δ)) / ε ^ 2 := by gcongr
    _ = 742 * Real.log ((F.card : ℝ) / δ) / ε ^ 2 := by ring

/-- **Standard one-sided Hutchinson claim (`\label{clm:one_sided_hutch}`, L331)**:
`oneSidedHutchAlg` finds `B̃ ∈ F` with `‖A - B̃‖_F ≤ (1 + ε) * optFrob A F` with prob `> 1 - δ`.
-/
theorem clm_one_sided_hutch {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF : F.Nonempty) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    1 - δ < (rademacherSketchMeasure n (oneSidedHutchQueries F ε δ)).real
      {ω | (oneSidedHutchAlg F hF ε δ).run ω A ∈ F ∧
        (open scoped Matrix.Norms.Frobenius in
          ‖A - (oneSidedHutchAlg F hF ε δ).run ω A‖) ≤ (1 + ε) * optFrob A F} := by
  classical
  let ℓ := oneSidedHutchQueries F ε δ
  let P := rademacherSketchMeasure n ℓ
  let alg := oneSidedHutchAlg F hF ε δ
  let S (ω : Fin ℓ × Fin n → ℝ) := scaledRademacherSketch n ℓ (fun q i ↦ ω (q, i))
  let ε' := ε / 3
  let δ' := δ / (F.card : ℝ)
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' < 1 := by dsimp [ε']; linarith
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hF1 : (1 : ℝ) ≤ F.card := by exact_mod_cast hF.card_pos
  have hδ'0 : 0 < δ' := div_pos hδ0 hF_pos
  have hδ'1 : δ' < 1 := (div_lt_one hF_pos).mpr (hδ1.trans_le hF1)
  have hℓ_ge : 41 * Real.log (2 / δ') / ε' ^ 2 ≤ (ℓ : ℝ) := by
    have h2 : 2 / δ' = 2 * (F.card : ℝ) / δ := by dsimp [δ']; field_simp
    rw [h2]; exact Nat.le_ceil _
  let bad : Matrix (Fin n) (Fin n) ℝ → Set (Fin ℓ × Fin n → ℝ) := fun B ↦
    {ω | ¬((1 - ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B‖) ≤
        (open scoped Matrix.Norms.Frobenius in ‖(A - B) * S ω‖) ∧
      (open scoped Matrix.Norms.Frobenius in ‖(A - B) * S ω‖) ≤
        (1 + ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B‖))}
  have hunion_lt : P.real (⋃ B ∈ F, bad B) < δ := by
    calc P.real (⋃ B ∈ F, bad B)
        ≤ ∑ B ∈ F, P.real (bad B) := measureReal_biUnion_finset_le F bad
      _ < ∑ _B ∈ F, δ' := Finset.sum_lt_sum_of_nonempty hF fun B _ ↦
          fact_hutch_standard_fail_lt (iIndepFun_rademacherSketchMeasure n ℓ)
            (hasLaw_rademacherSketchMeasure n ℓ) (A - B) hε'0 hε'1 hδ'0 hδ'1 hℓ_ge
      _ = δ := by rw [Finset.sum_const, nsmul_eq_mul]; dsimp [δ']; field_simp [hF_pos.ne']
  obtain ⟨B_opt, hB_opt_mem, hB_opt_norm⟩ := exists_mem_frobenius_norm_eq_optFrob A hF
  have hgood_sub : (⋃ B ∈ F, bad B)ᶜ ⊆
      {ω | alg.run ω A ∈ F ∧
        (open scoped Matrix.Norms.Frobenius in ‖A - alg.run ω A‖) ≤ (1 + ε) * optFrob A F} := by
    intro ω hω
    have hω_all : ∀ B ∈ F,
        (1 - ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B‖) ≤
          (open scoped Matrix.Norms.Frobenius in ‖(A - B) * S ω‖) ∧
        (open scoped Matrix.Norms.Frobenius in ‖(A - B) * S ω‖) ≤
          (1 + ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B‖) := fun B hB ↦
      not_not.mp fun hnot ↦ hω (Set.mem_biUnion hB hnot)
    have hmem : alg.run ω A ∈ F := oneSidedHutchAlg_run_mem F hF ε δ ω A
    refine ⟨hmem, ?_⟩
    let e := finsetIdx F
    let score (idx : Fin F.card) : ℝ :=
      open scoped Matrix.Norms.Frobenius in ‖matFromCols (alg.evalAnswers ω A) - (e idx).1 * S ω‖
    obtain ⟨idx_best, hEq, hmin⟩ := finArgminPair_mem_and_min F.card hF.card_pos score
      (fun idx ↦ (e idx : Matrix (Fin n) (Fin n) ℝ))
    have hrun_eq : alg.run ω A = (e idx_best : Matrix (Fin n) (Fin n) ℝ) := by
      rw [AdaptiveMatvecAlg.run_def]; exact congrArg Prod.snd hEq
    have hans_eq : matFromCols (alg.evalAnswers ω A) = A * S ω := by
      have hvec : alg.evalAnswers ω A = fun q ↦ A *ᵥ fun i ↦ ω (q, i) / √(ℓ : ℝ) :=
        funext fun q ↦ evalAnswers_nonadaptive alg (fun ω' k i ↦ ω' (k, i) / √(ℓ : ℝ))
          (fun _ _ _ ↦ rfl) ω A q
      rw [hvec]; exact matFromCols_mulVec_sketch A (fun q i ↦ ω (q, i))
    let idx_opt := e.symm ⟨B_opt, hB_opt_mem⟩
    have he_opt : (e idx_opt : Matrix (Fin n) (Fin n) ℝ) = B_opt :=
      congrArg Subtype.val (e.apply_symm_apply ⟨B_opt, hB_opt_mem⟩)
    have hbest_le : (open scoped Matrix.Norms.Frobenius in ‖(A - alg.run ω A) * S ω‖) ≤
        (open scoped Matrix.Norms.Frobenius in ‖(A - B_opt) * S ω‖) := by
      have hmin_opt := hmin idx_opt; dsimp only [score] at hmin_opt
      rwa [hans_eq, ← Matrix.sub_mul, ← Matrix.sub_mul, ← hrun_eq, he_opt] at hmin_opt
    open scoped Matrix.Norms.Frobenius in
    have hchain : (1 - ε') * ‖A - alg.run ω A‖ ≤ (1 + ε') * optFrob A F := by
      calc (1 - ε') * ‖A - alg.run ω A‖
          ≤ ‖(A - alg.run ω A) * S ω‖ := (hω_all (alg.run ω A) hmem).1
        _ ≤ ‖(A - B_opt) * S ω‖ := hbest_le
        _ ≤ (1 + ε') * ‖A - B_opt‖ := (hω_all B_opt hB_opt_mem).2
        _ = (1 + ε') * optFrob A F := by rw [hB_opt_norm]
    have h1_ε'_pos : 0 < 1 - ε' := by dsimp [ε']; linarith
    have hdiv : (1 + ε') / (1 - ε') ≤ 1 + ε := by
      rw [div_le_iff₀ h1_ε'_pos]; dsimp [ε']; nlinarith
    calc (open scoped Matrix.Norms.Frobenius in ‖A - alg.run ω A‖)
        ≤ ((1 + ε') / (1 - ε')) * optFrob A F := by
          rw [div_mul_eq_mul_div, le_div_iff₀ h1_ε'_pos]; linarith
      _ ≤ (1 + ε) * optFrob A F := mul_le_mul_of_nonneg_right hdiv (optFrob_nonneg A F)
  have h1 : (1 : ℝ) ≤ P.real (⋃ B ∈ F, bad B)ᶜ + P.real (⋃ B ∈ F, bad B) := by
    calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ = P.real ((⋃ B ∈ F, bad B)ᶜ ∪ (⋃ B ∈ F, bad B)) := by rw [Set.compl_union_self]
      _ ≤ P.real (⋃ B ∈ F, bad B)ᶜ + P.real (⋃ B ∈ F, bad B) := measureReal_union_le _ _
  have hmono : P.real (⋃ B ∈ F, bad B)ᶜ ≤ P.real {ω | alg.run ω A ∈ F ∧
      (open scoped Matrix.Norms.Frobenius in ‖A - alg.run ω A‖) ≤ (1 + ε) * optFrob A F} :=
    measureReal_mono hgood_sub (measure_ne_top P _)
  linarith

/-- Existential formulation of `\label{clm:one_sided_hutch}` (L331). -/
theorem exists_one_sided_hutch_alg {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF : F.Nonempty) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (m : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
      IsProbabilityMeasure P ∧ alg.IsOneSided ∧ alg.IsMeasurable ∧
      (m : ℝ) ≤ 371 * Real.log (2 * (F.card : ℝ) / δ) / ε ^ 2 ∧
      (2 ≤ F.card ∨ δ ≤ 1 / 2 → (m : ℝ) ≤ 742 * Real.log ((F.card : ℝ) / δ) / ε ^ 2) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ,
        1 - δ < P.real {ω | alg.run ω A ∈ F ∧
          (open scoped Matrix.Norms.Frobenius in ‖A - alg.run ω A‖) ≤ (1 + ε) * optFrob A F} :=
  ⟨oneSidedHutchQueries F ε δ, Fin (oneSidedHutchQueries F ε δ) × Fin n → ℝ, inferInstance,
    rademacherSketchMeasure n (oneSidedHutchQueries F ε δ), oneSidedHutchAlg F hF ε δ,
    inferInstance, isOneSided_oneSidedHutchAlg F hF ε δ, isMeasurable_oneSidedHutchAlg F hF ε δ,
    (oneSidedHutchQueries_le hF hε0 hε1 hδ0 hδ1).1,
    (oneSidedHutchQueries_le hF hε0 hε1 hδ0 hδ1).2,
    fun A ↦ clm_one_sided_hutch hF hε0 hε1 hδ0 hδ1 A⟩

end OneSidedHutch

end Papers.arxiv_2507_19290
