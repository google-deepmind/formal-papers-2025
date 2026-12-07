module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dubbs, "Test Set Sizing for the
   Ridge Regression", arXiv:2504.19231 (v2), https://arxiv.org/abs/2504.19231. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2504_19231.OptimalSplit
public import Mathlib.Analysis.Asymptotics.Lemmas

import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Third-Order Integrity Metric Asymptotics and Uniform Two-Variable Error Bound

Establishes the exact `p⁻³` coefficient `integrityMetricThirdOrderCoeff` in the asymptotic
expansion of `integrityMetric p q S α c σ - integrityMetricLeadingPQ n σ p q` together with a
uniform two-variable error bound `O(p^{-7/2} + q⁻¹ p⁻²)` over all `P₀ ≤ p ≤ q` for Alexander
Dubbs, *Test Set Sizing for the Ridge Regression* (`arXiv:2504.19231v2`), under standard Lean
axioms.
-/

noncomputable section

namespace Papers.arxiv_2504_19231

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability Unitary
open scoped Asymptotics ENNReal NNReal MatrixOrder Topology

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev SymMat (n : ℕ) := selfAdjoint.submodule ℝ (Mat n)

/-! ### 1. Frobenius norm and algebraic trace inequalities -/
private def frobNormSq {n : ℕ} (A : Mat n) : ℝ := (Aᵀ * A).trace
private lemma frobNormSq_eq_sum {n : ℕ} (A : Mat n) :
    frobNormSq A = ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
  unfold frobNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm
private lemma frobNormSq_nonneg {n : ℕ} (A : Mat n) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
private lemma frobNormSq_one (n : ℕ) : frobNormSq (1 : Mat n) = (n : ℝ) := by
  unfold frobNormSq; rw [Matrix.transpose_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
private lemma frobNormSq_add_le {n : ℕ} (A B : Mat n) :
    frobNormSq (A + B) ≤ 2 * frobNormSq A + 2 * frobNormSq B := by
  rw [frobNormSq_eq_sum, frobNormSq_eq_sum, frobNormSq_eq_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.add_apply]; nlinarith [sq_nonneg (A i j - B i j)]
private lemma abs_trace_mul_le_sqrt_frobNormSq {n : ℕ} (A B : Mat n) :
    |(A * B).trace| ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  have hcs : ((A * B).trace) ^ 2 ≤ frobNormSq A * frobNormSq B := by
    have htr : (A * B).trace = ∑ p : Fin n × Fin n, A p.2 p.1 * B p.1 p.2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have hA : frobNormSq A = ∑ p : Fin n × Fin n, (A p.2 p.1) ^ 2 := by
      rw [frobNormSq_eq_sum, Finset.sum_comm, Fintype.sum_prod_type]
    have hB : frobNormSq B = ∑ p : Fin n × Fin n, (B p.1 p.2) ^ 2 := by
      rw [frobNormSq_eq_sum, Fintype.sum_prod_type]
    rw [htr, hA, hB]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin n × Fin n ↦ A p.2 p.1)
      (fun p : Fin n × Fin n ↦ B p.1 p.2)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (frobNormSq_nonneg A)]; exact Real.sqrt_le_sqrt hcs
private lemma frobNormSq_mul_le {n : ℕ} (A B : Mat n) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  rw [frobNormSq_eq_sum, frobNormSq_eq_sum, frobNormSq_eq_sum,
    show (∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2) = ∑ j : Fin n, ∑ k : Fin n, (B k j) ^ 2 from
      Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ A i k) (fun k ↦ B k j)
private lemma frobNormSq_le_trace_sq_of_posSemidef {n : ℕ} {M : Mat n} (hM : M.PosSemidef) :
    frobNormSq M = (M ^ 2).trace ∧ frobNormSq M ≤ M.trace ^ 2 := by
  have hsymm : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have heq : frobNormSq M = (M ^ 2).trace := by unfold frobNormSq; rw [hsymm, ← sq]
  exact ⟨heq, by rw [heq, sq, sq]; exact trace_mul_le_of_posSemidef hM hM⟩
private lemma sqrt_mul_sqrt_le_amgm {u v s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < s) :
    Real.sqrt u * Real.sqrt v ≤ s * u + s⁻¹ * v := by
  have h2 : 2 * s * (Real.sqrt u * Real.sqrt v) ≤ s ^ 2 * u + v := by
    nlinarith [sq_nonneg (s * Real.sqrt u - Real.sqrt v), Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hrw : 2 * s * (s * u + s⁻¹ * v) = 2 * s ^ 2 * u + 2 * v := by field_simp [hs.ne']
  nlinarith [mul_nonneg (sq_nonneg s) hu, hv]
private lemma abs_trace_prod_amgm {n : ℕ} (Q A B : Mat n) {s C T : ℝ} (hs : 0 < s) (hC : 1 ≤ C)
    (hB : frobNormSq B ≤ C * T) :
    |(Q * (A * B)).trace| ≤ Real.sqrt (frobNormSq Q) * C * (s * frobNormSq A + s⁻¹ * T) := by
  have h1 := abs_trace_mul_le_sqrt_frobNormSq Q (A * B)
  have h2 : Real.sqrt (frobNormSq (A * B)) ≤ s * frobNormSq A + s⁻¹ * frobNormSq B :=
    ((Real.sqrt_le_sqrt (frobNormSq_mul_le A B)).trans_eq
      (Real.sqrt_mul (frobNormSq_nonneg A) _)).trans
      (sqrt_mul_sqrt_le_amgm (frobNormSq_nonneg A) (frobNormSq_nonneg B) hs)
  have hu := le_mul_of_one_le_left (mul_nonneg hs.le (frobNormSq_nonneg A)) hC
  have hv : s⁻¹ * frobNormSq B ≤ C * (s⁻¹ * T) :=
    (mul_le_mul_of_nonneg_left hB (inv_nonneg.2 hs.le)).trans_eq (by ring)
  exact LE.le.trans_eq
    (h1.trans (mul_le_mul_of_nonneg_left (h2.trans (add_le_add hu hv)) (Real.sqrt_nonneg _)))
    (by ring)
private lemma abs_trace_mul_cube_sub_le {n : ℕ} (Q : Mat n) {M : Mat n} (hM : M.PosSemidef)
    {s : ℝ} (hs : 0 < s) :
    |(Q * M ^ 3).trace - Q.trace| ≤
      Real.sqrt (frobNormSq Q) * (6 + 2 * (n : ℝ)) *
        (s * frobNormSq (M - 1) + s⁻¹ * (1 + M.trace ^ 4)) := by
  have hsub : Q * M ^ 3 - Q = Q * ((M - 1) * (M ^ 2 + M + 1)) := by noncomm_ring
  have hM_le := (frobNormSq_le_trace_sq_of_posSemidef hM).2
  have hM2 : frobNormSq (M ^ 2) ≤ M.trace ^ 4 :=
    (sq M) ▸ (frobNormSq_mul_le M M).trans
      ((mul_le_mul hM_le hM_le (frobNormSq_nonneg M) (sq_nonneg _)).trans_eq (by ring))
  have hpoly : frobNormSq (M ^ 2 + M + 1) ≤ (6 + 2 * (n : ℝ)) * (1 + M.trace ^ 4) := by
    have h1 := frobNormSq_add_le (M ^ 2 + M) 1; have h2 := frobNormSq_add_le (M ^ 2) M
    rw [frobNormSq_one] at h1; nlinarith [sq_nonneg (M.trace ^ 2 - 1), sq_nonneg (M.trace ^ 2)]
  rw [← Matrix.trace_sub, hsub]
  exact abs_trace_prod_amgm Q (M - 1) (M ^ 2 + M + 1) hs
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) hpoly
private lemma abs_trace_mul_sq_mul_trace_sub_le {n : ℕ} (Q : Mat n) {M : Mat n} (hM : M.PosSemidef)
    {s : ℝ} (hs : 0 < s) :
    |(Q * M ^ 2).trace * M.trace - Q.trace * (n : ℝ)| ≤
      (Real.sqrt (frobNormSq Q) * (2 + (n : ℝ)) + |Q.trace| * ((n : ℝ) + 1)) *
        (s * frobNormSq (M - 1) + s⁻¹ * (1 + M.trace ^ 4)) := by
  have hid : (Q * M ^ 2).trace * M.trace - Q.trace * (n : ℝ) =
      (Q * ((M - 1) * (M.trace • (M + 1)))).trace + Q.trace * (M - 1).trace := by
    have hfac : Q * ((M - 1) * (M.trace • (M + 1))) = M.trace • (Q * M ^ 2 - Q) := by
      simp only [Matrix.mul_smul]; congr 1; noncomm_ring
    rw [hfac, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_one, Fintype.card_fin]; ring
  have hM1 : frobNormSq (M.trace • (M + 1)) ≤ (2 + (n : ℝ)) * (1 + M.trace ^ 4) := by
    have hsm : frobNormSq (M.trace • (M + 1)) = M.trace ^ 2 * frobNormSq (M + 1) := by
      unfold frobNormSq; rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.trace_smul, smul_eq_mul, sq]
    have h1 := frobNormSq_add_le M 1; rw [frobNormSq_one] at h1
    have hM_le := (frobNormSq_le_trace_sq_of_posSemidef hM).2
    rw [hsm]; nlinarith [sq_nonneg (M.trace ^ 2 - 1), sq_nonneg M.trace, Nat.cast_nonneg (α := ℝ) n]
  have hterm1 := abs_trace_prod_amgm Q (M - 1) (M.trace • (M + 1)) hs
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) hM1
  have hterm2 : |Q.trace * (M - 1).trace| ≤
      |Q.trace| * ((n : ℝ) + 1) * (s * frobNormSq (M - 1) + s⁻¹ * (1 + M.trace ^ 4)) := by
    have h1 := abs_trace_mul_le_sqrt_frobNormSq (1 : Mat n) (M - 1)
    rw [Matrix.one_mul, frobNormSq_one, mul_comm] at h1
    have h2 := h1.trans (sqrt_mul_sqrt_le_amgm (frobNormSq_nonneg (M - 1))
      (Nat.cast_nonneg (α := ℝ) n) hs)
    have hu := le_mul_of_one_le_left (mul_nonneg hs.le (frobNormSq_nonneg (M - 1)))
      (show (1 : ℝ) ≤ (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hn_le : (n : ℝ) ≤ ((n : ℝ) + 1) * (1 + M.trace ^ 4) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (M.trace ^ 2)]
    have hv : s⁻¹ * (n : ℝ) ≤ ((n : ℝ) + 1) * (s⁻¹ * (1 + M.trace ^ 4)) :=
      (mul_le_mul_of_nonneg_left hn_le (inv_nonneg.2 hs.le)).trans_eq (by ring)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (h2.trans (add_le_add hu hv))
      (abs_nonneg _)).trans_eq (by ring)
  rw [hid]; exact (abs_add_le _ _).trans (by linarith)

/-! ### 2. `L^2` concentration of `p • B₀ - 1` and `O(p^{-7/2})` inverse-Wishart cubic moments -/
private lemma isBigO_of_quadratic_div_D_pow (n k : ℕ) {f : ℕ → ℝ} (A B C : ℝ)
    (hf : ∀ p : ℕ, n + 3 < p →
      f p = (A * (p : ℝ) ^ 2 + B * (p : ℝ) + C) /
        ((((p : ℝ) - n) * ((p : ℝ) - n - 1) * ((p : ℝ) - n - 3)) * (p : ℝ) ^ k)) :
    f =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ (k + 1))⁻¹) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨8 * (|A| + |B| + |C|), ?_⟩
  filter_upwards [eventually_ge_atTop (2 * (n + 3) + 1)] with p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hhalf : (p : ℝ) / 2 ≤ (p : ℝ) - n - 3 := by
    have : (2 * (n + 3) : ℝ) ≤ p := by exact_mod_cast (show 2 * (n + 3) ≤ p by omega)
    linarith
  set D : ℝ := ((p : ℝ) - n) * ((p : ℝ) - n - 1) * ((p : ℝ) - n - 3)
  have h12 : ((p : ℝ) / 2) * ((p : ℝ) / 2) ≤ ((p : ℝ) - n) * ((p : ℝ) - n - 1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hD : ((p : ℝ) / 2) ^ 3 ≤ D :=
    (show ((p : ℝ) / 2) ^ 3 = ((p : ℝ) / 2) * ((p : ℝ) / 2) * ((p : ℝ) / 2) by ring) ▸
      mul_le_mul h12 hhalf (by linarith) (le_trans (by positivity) h12)
  have hnum : |A * (p : ℝ) ^ 2 + B * (p : ℝ) + C| ≤ (|A| + |B| + |C|) * (p : ℝ) ^ 2 := by
    have h1 : |A * (p : ℝ) ^ 2 + B * (p : ℝ) + C| ≤ |A * (p : ℝ) ^ 2| + |B * (p : ℝ)| + |C| := by
      linarith [abs_add_le (A * (p : ℝ) ^ 2 + B * (p : ℝ)) C,
        abs_add_le (A * (p : ℝ) ^ 2) (B * (p : ℝ))]
    rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hp0), abs_of_pos hp0] at h1
    nlinarith [abs_nonneg A, abs_nonneg B, abs_nonneg C, show (p : ℝ) ≤ (p : ℝ) ^ 2 by nlinarith,
      show (1 : ℝ) ≤ (p : ℝ) ^ 2 by nlinarith]
  rw [hf p (by omega), Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_div,
    abs_of_pos (mul_pos (lt_of_lt_of_le (by positivity) hD) (by positivity))]
  refine (div_le_div₀ (by positivity) hnum (by positivity)
    (mul_le_mul_of_nonneg_right hD (by positivity))).trans_eq ?_
  rw [pow_succ]; field_simp [hp0.ne']; ring
private lemma integrable_and_isBigO_frobNormSq_centered_iw_one (n : ℕ) :
    (∀ p : ℕ, n + 3 < p →
      Integrable (fun B₀ : SymMat n ↦ frobNormSq ((p : ℝ) • (B₀ : Mat n) - 1))
        (inverseWishartMeasure (p : ℝ) 1)) ∧
    (fun p : ℕ ↦ ∫ B₀ : SymMat n, frobNormSq ((p : ℝ) • (B₀ : Mat n) - 1)
        ∂inverseWishartMeasure (p : ℝ) 1)
      =O[atTop] (fun p : ℕ ↦ (p : ℝ)⁻¹) := by
  have hfun (p : ℕ) : (fun B₀ : SymMat n ↦ frobNormSq ((p : ℝ) • (B₀ : Mat n) - 1)) =
      fun B₀ : SymMat n ↦ (p : ℝ) ^ 2 * ((B₀ : Mat n) ^ 2).trace -
        2 * (p : ℝ) * (B₀ : Mat n).trace + (n : ℝ) := by
    ext B₀
    have hsymm : (B₀ : Mat n)ᵀ = (B₀ : Mat n) := by
      have h := selfAdjoint.mem_iff.1 B₀.2
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    unfold frobNormSq; rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hsymm]
    have halg : ((p : ℝ) • (B₀ : Mat n) - 1) * ((p : ℝ) • (B₀ : Mat n) - 1) =
        ((p : ℝ) ^ 2) • ((B₀ : Mat n) ^ 2) - (2 * (p : ℝ)) • (B₀ : Mat n) + 1 := by
      rw [sq ((B₀ : Mat n))]; simp only [mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.one_mul, Matrix.mul_one]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [halg, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  have hint_pair (p : ℕ) (hp : n + 3 < p) :
      Integrable (fun B₀ : SymMat n ↦ (p : ℝ) ^ 2 * ((B₀ : Mat n) ^ 2).trace)
        (inverseWishartMeasure (p : ℝ) 1) ∧
      Integrable (fun B₀ : SymMat n ↦ 2 * (p : ℝ) * (B₀ : Mat n).trace)
        (inverseWishartMeasure (p : ℝ) 1) := by
    have hpR : (n : ℝ) + 3 < p := by exact_mod_cast hp
    have hdom2 := (integrable_and_integral_trace_pow_inverseWishartMeasure (k := 2)
      (S := (1 : Mat n)) Matrix.PosDef.one (by push_cast; linarith)).1; rw [inv_one] at hdom2
    have hsq_cont : Continuous fun B₀ : SymMat n ↦ ((B₀ : Mat n) ^ 2).trace := by
      have hsub : Continuous fun B₀ : SymMat n ↦ (B₀ : Mat n) := continuous_subtype_val
      simpa only [sq] using (hsub.matrix_mul hsub).matrix_trace
    have hsq_int : Integrable (fun B₀ : SymMat n ↦ ((B₀ : Mat n) ^ 2).trace)
        (inverseWishartMeasure (p : ℝ) 1) := by
      refine hdom2.mono' hsq_cont.aestronglyMeasurable ?_
      filter_upwards [ae_posDef_inverseWishartMeasure (p : ℝ) (1 : Mat n)] with B₀ hB₀
      have ⟨heq, hle⟩ := frobNormSq_le_trace_sq_of_posSemidef hB₀.posSemidef
      rw [← heq, Real.norm_of_nonneg (frobNormSq_nonneg _)]; exact hle
    have h1 := (integrable_and_integral_trace_pow_inverseWishartMeasure (k := 1)
      (S := (1 : Mat n)) Matrix.PosDef.one (by push_cast; linarith)).1; rw [inv_one] at h1
    exact ⟨hsq_int.const_mul _, by simpa only [pow_one] using h1.const_mul (2 * (p : ℝ))⟩
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · have hpR : (n : ℝ) + 3 < p := by exact_mod_cast hp
    have : IsProbabilityMeasure (inverseWishartMeasure (p : ℝ) (1 : Mat n)) :=
      isProbabilityMeasure_inverseWishartMeasure Matrix.PosDef.one (by linarith)
    rw [hfun p]; exact ((hint_pair p hp).1.sub (hint_pair p hp).2).add (integrable_const _)
  · simpa only [zero_add, pow_one] using isBigO_of_quadratic_div_D_pow n 0
      (f := fun p : ℕ ↦ ∫ B₀ : SymMat n, frobNormSq ((p : ℝ) • (B₀ : Mat n) - 1)
        ∂inverseWishartMeasure (p : ℝ) 1)
      ((n : ℝ) * ((n : ℝ) + 1)) ((n : ℝ) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3))
      (-((n : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 3))) fun p hp ↦ by
        have hpR : (n : ℝ) + 3 < p := by exact_mod_cast hp
        have : IsProbabilityMeasure (inverseWishartMeasure (p : ℝ) (1 : Mat n)) :=
          isProbabilityMeasure_inverseWishartMeasure Matrix.PosDef.one (by linarith)
        have htr : (∫ B₀ : SymMat n, (B₀ : Mat n).trace ∂inverseWishartMeasure (p : ℝ) 1) =
            (n : ℝ) / ((p : ℝ) - n - 1) := by
          let trL : SymMat n →L[ℝ] ℝ :=
            ((Matrix.traceLinearMap (Fin n) ℝ ℝ).comp (SymMat n).subtype).toContinuousLinearMap
          change (∫ B₀, trL B₀ ∂inverseWishartMeasure (p : ℝ) 1) = _
          rw [trL.integral_comp_comm
            (integrable_id_inverseWishartMeasure Matrix.PosDef.one (by linarith)),
            integral_id_inverseWishartMeasure Matrix.PosDef.one (by linarith)]
          simp only [trL, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
            Submodule.subtype_apply, Matrix.traceLinearMap_apply, SetLike.val_smul,
            Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]; ring
        have ⟨h1, h2⟩ := hint_pair p hp
        rw [hfun p,
          integral_add (f := fun B₀ : SymMat n ↦
            (p : ℝ) ^ 2 * ((B₀ : Mat n) ^ 2).trace - 2 * (p : ℝ) * (B₀ : Mat n).trace)
            (g := fun _ : SymMat n ↦ (n : ℝ)) (h1.sub h2) (integrable_const (n : ℝ)),
          integral_sub (f := fun B₀ : SymMat n ↦ (p : ℝ) ^ 2 * ((B₀ : Mat n) ^ 2).trace)
            (g := fun B₀ : SymMat n ↦ 2 * (p : ℝ) * (B₀ : Mat n).trace) h1 h2,
          integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
          one_mul, integral_trace_sq_inverseWishartMeasure_one hpR, htr, pow_zero, mul_one]
        have hne0 : (p : ℝ) - n ≠ 0 := by linarith
        have hne1 : (p : ℝ) - n - 1 ≠ 0 := by linarith
        have hne3 : (p : ℝ) - n - 3 ≠ 0 := by linarith
        field_simp [hne0, hne1, hne3]; ring
private lemma transpose_mul_mul_eq_one_of_mul_transpose_eq_inv {n : ℕ} {S : Mat n} (hS : S.PosDef)
    {C : Matrix.GeneralLinearGroup (Fin n) ℝ} (hC : (C : Mat n) * (C : Mat n)ᵀ = S⁻¹) :
    (C : Mat n)ᵀ * S * (C : Mat n) = 1 := by
  set M : Mat n := (C : Mat n)
  have hMdet : IsUnit M.det := isUnit_iff_ne_zero.2 (Matrix.GeneralLinearGroup.det_ne_zero C)
  have hMt : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
  have hSeq : S = (M * Mᵀ)⁻¹ := by
    rw [hC, Matrix.nonsing_inv_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)]
  rw [hSeq, Matrix.mul_inv_rev, ← Matrix.mul_assoc Mᵀ (Mᵀ)⁻¹ M⁻¹,
    Matrix.mul_nonsing_inv Mᵀ hMt, Matrix.one_mul, Matrix.nonsing_inv_mul M hMdet]
private lemma integrable_and_isBigO_expect_invWishart_cubic_aux {n : ℕ} {S : Mat n} (hS : S.PosDef)
    (F : SymMat n → ℝ) (G : Mat n → SymMat n → ℝ) (c₀ : ℝ) (K₀ : Mat n → ℝ)
    (hF_cont : Continuous F)
    (hG_hom : ∀ Q (p : ℝ) (B₀ : SymMat n), (p : ℝ) ^ 3 * G Q B₀ = G Q ((p : ℝ) • B₀))
    (hcong : ∀ (C : Matrix.GeneralLinearGroup (Fin n) ℝ), (C : Mat n) * (C : Mat n)ᵀ = S⁻¹ →
      ∀ B₀, F (Matrix.GeneralLinearGroup.symmetricCongruence C B₀) =
        G ((C : Mat n)ᵀ * (C : Mat n)) B₀)
    (hK₀_nn : ∀ Q, 0 ≤ K₀ Q)
    (hbound : ∀ (C : Matrix.GeneralLinearGroup (Fin n) ℝ), (C : Mat n) * (C : Mat n)ᵀ = S⁻¹ →
      ∀ (M : SymMat n), (M : Mat n).PosSemidef → ∀ s : ℝ, 0 < s →
        |G ((C : Mat n)ᵀ * (C : Mat n)) M - c₀| ≤ K₀ ((C : Mat n)ᵀ * (C : Mat n)) *
          (s * frobNormSq ((M : Mat n) - 1) + s⁻¹ * (1 + (M : Mat n).trace ^ 4))) :
    (∀ p : ℕ, n + 8 ≤ p →
      Integrable (fun X : Matrix (Fin p) (Fin n) ℝ ↦ F (symmetricInv (wishartGram (matrixRow X))))
        (gaussianMatrixMeasure p S)) ∧
    (fun p : ℕ ↦ (∫ X : Matrix (Fin p) (Fin n) ℝ, F (symmetricInv (wishartGram (matrixRow X)))
        ∂gaussianMatrixMeasure p S) - c₀ / (p : ℝ) ^ 3)
      =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹) := by
  obtain ⟨C, hC⟩ := hS.inv.exists_generalLinearGroup_mul_transpose_eq
  set Q : Mat n := (C : Mat n)ᵀ * (C : Mat n)
  set φ := Matrix.GeneralLinearGroup.symmetricCongruence C
  have ⟨hL2_int, hL2_O⟩ := integrable_and_isBigO_frobNormSq_centered_iw_one n
  have hG_eq : F ∘ φ = G Q := funext (hcong C hC)
  have hG_cont : Continuous (G Q) := by rw [← hG_eq]; exact hF_cont.comp φ.continuous
  have hstep (p : ℕ) (hp8 : n + 8 ≤ p) :
      Integrable (fun X : Matrix (Fin p) (Fin n) ℝ ↦ F (symmetricInv (wishartGram (matrixRow X))))
        (gaussianMatrixMeasure p S) ∧
      (∫ X : Matrix (Fin p) (Fin n) ℝ, F (symmetricInv (wishartGram (matrixRow X)))
          ∂gaussianMatrixMeasure p S) - c₀ / (p : ℝ) ^ 3 =
        ((p : ℝ) ^ 3)⁻¹ *
          ∫ B₀ : SymMat n, (G Q ((p : ℝ) • B₀) - c₀) ∂inverseWishartMeasure (p : ℝ) 1 ∧
      ∀ s : ℝ, 0 < s →
        ‖∫ B₀ : SymMat n, (G Q ((p : ℝ) • B₀) - c₀) ∂inverseWishartMeasure (p : ℝ) 1‖ ≤
          K₀ Q * (s * (∫ B₀ : SymMat n, frobNormSq ((p : ℝ) • (B₀ : Mat n) - 1)
                ∂inverseWishartMeasure (p : ℝ) 1) +
            s⁻¹ * (1 + (p : ℝ) ^ 4 * ((n : ℝ) ^ 4 * (n : ℝ) ^ 4 * ((n : ℝ) + 1) /
                ((p : ℝ) - (n : ℝ) + 1 - 2 * (4 : ℕ)) ^ 4))) := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hpn7 : (n : ℝ) + 2 * ((4 : ℕ) : ℝ) - 1 < (p : ℝ) := by
      have : (n + 7 : ℝ) < p := by exact_mod_cast (show n + 7 < p by omega)
      push_cast; linarith
    have hlaw := (hasGaussianRows_id_gaussianMatrixMeasure p S).hasLaw_inverseWishartMeasure hS
      (by omega)
    have hmap : inverseWishartMeasure (p : ℝ) S⁻¹ =
        (inverseWishartMeasure (p : ℝ) (1 : Mat n)).map φ := by
      rw [map_symmetricCongruence_inverseWishartMeasure, Matrix.mul_one, hC]
    have htr4 := integrable_and_integral_trace_pow_inverseWishartMeasure (k := 4)
      (S := (1 : Mat n)) (p := (p : ℝ)) Matrix.PosDef.one hpn7
    rw [inv_one, Matrix.trace_one, Fintype.card_fin] at htr4
    have : IsProbabilityMeasure (inverseWishartMeasure (p : ℝ) (1 : Mat n)) :=
      isProbabilityMeasure_inverseWishartMeasure Matrix.PosDef.one
        (by linarith [show (n : ℝ) < p by exact_mod_cast (by omega : n < p)])
    have hmul : (fun B₀ : SymMat n ↦ ((p : ℝ) * (B₀ : Mat n).trace) ^ 4) =
        fun B₀ : SymMat n ↦ (p : ℝ) ^ 4 * ((B₀ : Mat n).trace) ^ 4 := by ext B₀; ring
    have hmul1 : (fun B₀ : SymMat n ↦ 1 + ((p : ℝ) * (B₀ : Mat n).trace) ^ 4) =
        fun B₀ : SymMat n ↦ 1 + (p : ℝ) ^ 4 * ((B₀ : Mat n).trace) ^ 4 := by ext B₀; ring
    have htr4_int : Integrable (fun B₀ : SymMat n ↦
        1 + ((p : ℝ) * (B₀ : Mat n).trace) ^ 4) (inverseWishartMeasure (p : ℝ) 1) := by
      rw [hmul1]; exact (integrable_const 1).add (htr4.1.const_mul ((p : ℝ) ^ 4))
    have hdom_bd (s : ℝ) (hs : 0 < s) :
        Integrable (fun B₀ : SymMat n ↦ K₀ Q * (s * frobNormSq ((p : ℝ) • (B₀ : Mat n) - 1) +
            s⁻¹ * (1 + ((p : ℝ) * (B₀ : Mat n).trace) ^ 4))) (inverseWishartMeasure (p : ℝ) 1) ∧
        ∀ᵐ B₀ : SymMat n ∂inverseWishartMeasure (p : ℝ) 1, ‖G Q ((p : ℝ) • B₀) - c₀‖ ≤
          K₀ Q * (s * frobNormSq ((p : ℝ) • (B₀ : Mat n) - 1) +
            s⁻¹ * (1 + ((p : ℝ) * (B₀ : Mat n).trace) ^ 4)) := by
      refine ⟨(((hL2_int p (by omega)).const_mul s).add (htr4_int.const_mul s⁻¹)).const_mul (K₀ Q),
        ?_⟩
      filter_upwards [ae_posDef_inverseWishartMeasure (p : ℝ) (1 : Mat n)] with B₀ hB₀
      have hpsd : (((p : ℝ) • B₀ : SymMat n) : Mat n).PosSemidef := by
        simpa only [SetLike.val_smul] using hB₀.posSemidef.smul hp0.le
      simpa only [Real.norm_eq_abs, SetLike.val_smul, Matrix.trace_smul, smul_eq_mul] using
        hbound C hC ((p : ℝ) • B₀) hpsd s hs
    have hG_sc_int : Integrable (fun B₀ : SymMat n ↦ G Q ((p : ℝ) • B₀) - c₀)
        (inverseWishartMeasure (p : ℝ) 1) :=
      (hdom_bd 1 one_pos).1.mono'
        ((hG_cont.comp (continuous_const_smul (p : ℝ))).sub continuous_const).aestronglyMeasurable
        (hdom_bd 1 one_pos).2
    have hG_int : Integrable (G Q) (inverseWishartMeasure (p : ℝ) 1) :=
      ((hG_sc_int.add (integrable_const c₀)).const_mul (((p : ℝ) ^ 3)⁻¹)).congr <|
        Eventually.of_forall fun B₀ ↦ by
          simp only [Pi.add_apply, sub_add_cancel, ← hG_hom Q (p : ℝ) B₀]; field_simp [hp0.ne']
    have hint_S : Integrable F (inverseWishartMeasure (p : ℝ) S⁻¹) := by
      rw [hmap]
      exact (integrable_map_measure hF_cont.aestronglyMeasurable
        φ.continuous.measurable.aemeasurable).2 (by rwa [hG_eq])
    refine ⟨(integrable_map_measure hF_cont.aestronglyMeasurable hlaw.aemeasurable).1
        (hlaw.map_eq.symm ▸ hint_S), ?_, fun s hs ↦ ?_⟩
    · have hcomp : (∫ X : Matrix (Fin p) (Fin n) ℝ, F (symmetricInv (wishartGram (matrixRow X)))
            ∂gaussianMatrixMeasure p S) =
          ∫ B₀ : SymMat n, G Q B₀ ∂inverseWishartMeasure (p : ℝ) 1 := by
        have hlaw' : HasLaw (fun X : Matrix (Fin p) (Fin n) ℝ ↦
            symmetricInv (wishartGram (matrixRow X))) (inverseWishartMeasure (p : ℝ) S⁻¹)
            (gaussianMatrixMeasure p S) := hlaw
        calc (∫ X : Matrix (Fin p) (Fin n) ℝ, F (symmetricInv (wishartGram (matrixRow X)))
                ∂gaussianMatrixMeasure p S)
            = ∫ X, (F ∘ fun X ↦ symmetricInv (wishartGram (matrixRow X))) X
                ∂gaussianMatrixMeasure p S := rfl
          _ = ∫ B, F B ∂inverseWishartMeasure (p : ℝ) S⁻¹ :=
                hlaw'.integral_comp hF_cont.aestronglyMeasurable
          _ = ∫ B₀ : SymMat n, G Q B₀ ∂inverseWishartMeasure (p : ℝ) 1 := by
                rw [hmap, integral_map φ.continuous.measurable.aemeasurable
                  hF_cont.aestronglyMeasurable]
                exact integral_congr_ae (Eventually.of_forall fun B₀ ↦ congrFun hG_eq B₀)
      rw [hcomp, integral_sub ((hG_sc_int.add (integrable_const c₀)).congr
          (Eventually.of_forall fun _ ↦ sub_add_cancel _ _)) (integrable_const c₀),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hsc : (∫ B₀, G Q ((p : ℝ) • B₀) ∂inverseWishartMeasure (p : ℝ) 1) =
          (p : ℝ) ^ 3 * ∫ B₀, G Q B₀ ∂inverseWishartMeasure (p : ℝ) 1 := by
        simp_rw [← hG_hom Q (p : ℝ), integral_const_mul]
      rw [hsc, mul_sub, inv_mul_cancel_left₀ (pow_ne_zero 3 hp0.ne'), div_eq_inv_mul]
    · have htr4_le : (∫ B₀ : SymMat n, (1 + ((p : ℝ) * (B₀ : Mat n).trace) ^ 4)
            ∂inverseWishartMeasure (p : ℝ) 1) ≤
          1 + (p : ℝ) ^ 4 * ((n : ℝ) ^ 4 * (n : ℝ) ^ 4 * ((n : ℝ) + 1) /
            ((p : ℝ) - (n : ℝ) + 1 - 2 * (4 : ℕ)) ^ 4) := by
        rw [integral_add (integrable_const 1) ((htr4_int.sub (integrable_const 1)).congr
            (Eventually.of_forall fun _ ↦ add_sub_cancel_left _ _)),
          integral_const, probReal_univ, smul_eq_mul, one_mul, hmul, integral_const_mul]
        linarith [mul_le_mul_of_nonneg_left htr4.2 (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 4)]
      calc ‖∫ B₀ : SymMat n, (G Q ((p : ℝ) • B₀) - c₀) ∂inverseWishartMeasure (p : ℝ) 1‖
          ≤ ∫ B₀ : SymMat n, ‖G Q ((p : ℝ) • B₀) - c₀‖ ∂inverseWishartMeasure (p : ℝ) 1 :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ B₀ : SymMat n, K₀ Q * (s * frobNormSq ((p : ℝ) • (B₀ : Mat n) - 1) +
              s⁻¹ * (1 + ((p : ℝ) * (B₀ : Mat n).trace) ^ 4)) ∂inverseWishartMeasure (p : ℝ) 1 :=
            integral_mono_ae hG_sc_int.norm (hdom_bd s hs).1 (hdom_bd s hs).2
        _ = K₀ Q * (s * (∫ B₀ : SymMat n, frobNormSq ((p : ℝ) • (B₀ : Mat n) - 1)
                ∂inverseWishartMeasure (p : ℝ) 1) +
              s⁻¹ * (∫ B₀ : SymMat n, (1 + ((p : ℝ) * (B₀ : Mat n).trace) ^ 4)
                ∂inverseWishartMeasure (p : ℝ) 1)) := by
            rw [integral_const_mul,
              integral_add ((hL2_int p (by omega)).const_mul s) (htr4_int.const_mul s⁻¹),
              integral_const_mul, integral_const_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left htr4_le (inv_nonneg.2 hs.le))) (hK₀_nn Q)
  refine ⟨fun p hp ↦ (hstep p hp).1, ?_⟩
  obtain ⟨C_L2, hC_L2⟩ := hL2_O.bound
  set C4 : ℝ := 1 + 16 * ((n : ℝ) ^ 4 * (n : ℝ) ^ 4 * ((n : ℝ) + 1))
  rw [Asymptotics.isBigO_iff]; refine ⟨K₀ Q * (|C_L2| + C4), ?_⟩
  filter_upwards [hC_L2, eventually_ge_atTop (2 * (n + 7) + 1)] with p hpL2 hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  set s : ℝ := Real.sqrt (p : ℝ); have hs_pos : 0 < s := Real.sqrt_pos.2 hp0
  have ⟨_, hint_eq, hint_bd⟩ := hstep p (by omega)
  have hL2_le : (∫ B₀ : SymMat n, frobNormSq ((p : ℝ) • (B₀ : Mat n) - 1)
      ∂inverseWishartMeasure (p : ℝ) 1) ≤ |C_L2| * (p : ℝ)⁻¹ := by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hpL2
    exact (le_abs_self _).trans
      (hpL2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  have hhalf : (p : ℝ) / 2 ≤ (p : ℝ) - (n : ℝ) + 1 - 2 * (4 : ℕ) := by
    have : (2 * (n + 7) : ℝ) ≤ p := by exact_mod_cast (show 2 * (n + 7) ≤ p by omega)
    push_cast; linarith
  have h16 : (p : ℝ) ^ 4 * ((n : ℝ) ^ 4 * (n : ℝ) ^ 4 * ((n : ℝ) + 1) /
      ((p : ℝ) - (n : ℝ) + 1 - 2 * (4 : ℕ)) ^ 4) ≤
      16 * ((n : ℝ) ^ 4 * (n : ℝ) ^ 4 * ((n : ℝ) + 1)) :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hhalf 4)) (by positivity)).trans_eq
      (by field_simp [hp0.ne']; ring)
  have hs_inv : s * (p : ℝ)⁻¹ = s⁻¹ := by
    have hsq : s * s = (p : ℝ) := Real.mul_self_sqrt hp0.le
    field_simp [hs_pos.ne', hp0.ne']; linarith
  have hC4 : C4 = 1 + 16 * ((n : ℝ) ^ 4 * (n : ℝ) ^ 4 * ((n : ℝ) + 1)) := rfl
  have h16' : 1 + (p : ℝ) ^ 4 * ((n : ℝ) ^ 4 * (n : ℝ) ^ 4 * ((n : ℝ) + 1) /
      ((p : ℝ) - (n : ℝ) + 1 - 2 * (4 : ℕ)) ^ 4) ≤ C4 := by
    rw [hC4]; linarith
  have habs : ‖∫ B₀ : SymMat n, (G Q ((p : ℝ) • B₀) - c₀) ∂inverseWishartMeasure (p : ℝ) 1‖ ≤
      K₀ Q * (|C_L2| + C4) * s⁻¹ :=
    (hint_bd s hs_pos).trans <| (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hL2_le hs_pos.le)
        (mul_le_mul_of_nonneg_left h16' (inv_nonneg.2 hs_pos.le)))
      (hK₀_nn Q)).trans_eq (by rw [← mul_assoc, mul_comm s |C_L2|, mul_assoc, hs_inv]; ring)
  have hrpow : ((p : ℝ) ^ 3)⁻¹ * s⁻¹ = ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹ := by
    rw [← mul_inv, show s = (p : ℝ) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
      ← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_add hp0]; norm_num
  rw [hint_eq, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((p : ℝ) ^ 3)⁻¹),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹)]
  exact (mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by rw [← hrpow]; ring)
private lemma integrable_and_isBigO_cov_invSq_cov_inv {n : ℕ} {S : Mat n} (hS : S.PosDef) :
    (∀ p : ℕ, n + 8 ≤ p → Integrable (fun X : Matrix (Fin p) (Fin n) ℝ ↦
        (S * (Xᵀ * X)⁻¹ ^ 2 * S * (Xᵀ * X)⁻¹).trace) (gaussianMatrixMeasure p S)) ∧
    (fun p : ℕ ↦ (∫ X : Matrix (Fin p) (Fin n) ℝ,
        (S * (Xᵀ * X)⁻¹ ^ 2 * S * (Xᵀ * X)⁻¹).trace ∂gaussianMatrixMeasure p S) -
        S⁻¹.trace / (p : ℝ) ^ 3) =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹) := by
  have hsub : Continuous fun B : SymMat n ↦ (B : Mat n) := continuous_subtype_val
  have hF_cont : Continuous fun B : SymMat n ↦ (S * (B : Mat n) ^ 2 * S * (B : Mat n)).trace := by
    simpa only [sq] using (((continuous_const.matrix_mul (hsub.matrix_mul hsub)).matrix_mul
      continuous_const).matrix_mul hsub).matrix_trace
  simpa only [coe_symmetricInv, coe_wishartGram_matrixRow] using
    integrable_and_isBigO_expect_invWishart_cubic_aux hS
      (F := fun B ↦ (S * (B : Mat n) ^ 2 * S * (B : Mat n)).trace)
      (G := fun Q B₀ ↦ (Q * (B₀ : Mat n) ^ 3).trace)
      (c₀ := S⁻¹.trace) (K₀ := fun Q ↦ Real.sqrt (frobNormSq Q) * (6 + 2 * (n : ℝ))) hF_cont
      (fun Q p B₀ ↦ by
        simp only [SetLike.val_smul, smul_pow, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])
      (fun C hC B₀ ↦ by
        set M : Mat n := (C : Mat n)
        have h1 := transpose_mul_mul_eq_one_of_mul_transpose_eq_inv hS hC
        rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply]
        have halg : S * (M * (B₀ : Mat n) * Mᵀ) ^ 2 * S * (M * (B₀ : Mat n) * Mᵀ) =
            (S * M) * ((B₀ : Mat n) * (Mᵀ * M) * (B₀ : Mat n) * (Mᵀ * S * M) *
              (B₀ : Mat n)) * Mᵀ := by rw [sq]; simp only [Matrix.mul_assoc]
        rw [halg, h1, Matrix.mul_one, Matrix.trace_mul_comm _ Mᵀ, ← Matrix.mul_assoc Mᵀ (S * M),
          ← Matrix.mul_assoc Mᵀ S M, h1, Matrix.one_mul,
          show (B₀ : Mat n) * (Mᵀ * M) * (B₀ : Mat n) * (B₀ : Mat n) =
            (B₀ : Mat n) * ((Mᵀ * M) * ((B₀ : Mat n) * (B₀ : Mat n))) by
            simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm (B₀ : Mat n)]
        congr 1; simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc])
      (fun Q ↦ mul_nonneg (Real.sqrt_nonneg _) (by positivity))
      (fun C hC M hM s hs ↦ by
        rw [← show ((C : Mat n)ᵀ * (C : Mat n)).trace = S⁻¹.trace by rw [Matrix.trace_mul_comm, hC]]
        exact abs_trace_mul_cube_sub_le _ hM hs)
private lemma integrable_and_isBigO_cov_invSq_mul_trace_cov_inv {n : ℕ} {S : Mat n}
    (hS : S.PosDef) :
    (∀ p : ℕ, n + 8 ≤ p → Integrable (fun X : Matrix (Fin p) (Fin n) ℝ ↦
        (S * (Xᵀ * X)⁻¹ ^ 2).trace * (S * (Xᵀ * X)⁻¹).trace) (gaussianMatrixMeasure p S)) ∧
    (fun p : ℕ ↦ (∫ X : Matrix (Fin p) (Fin n) ℝ,
        (S * (Xᵀ * X)⁻¹ ^ 2).trace * (S * (Xᵀ * X)⁻¹).trace ∂gaussianMatrixMeasure p S) -
        (n : ℝ) * S⁻¹.trace / (p : ℝ) ^ 3) =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹) := by
  have hF_cont : Continuous fun B : SymMat n ↦
      (S * (B : Mat n) ^ 2).trace * (S * (B : Mat n)).trace := by
    fun_prop
  simpa only [coe_symmetricInv, coe_wishartGram_matrixRow] using
    integrable_and_isBigO_expect_invWishart_cubic_aux hS
      (F := fun B ↦ (S * (B : Mat n) ^ 2).trace * (S * (B : Mat n)).trace)
      (G := fun Q B₀ ↦ (Q * (B₀ : Mat n) ^ 2).trace * (B₀ : Mat n).trace)
      (c₀ := (n : ℝ) * S⁻¹.trace)
      (K₀ := fun Q ↦ Real.sqrt (frobNormSq Q) * (2 + (n : ℝ)) + |Q.trace| * ((n : ℝ) + 1)) hF_cont
      (fun Q p B₀ ↦ by
        simp only [SetLike.val_smul, smul_pow, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        ring)
      (fun C hC B₀ ↦ by
        set M : Mat n := (C : Mat n)
        have h1 := transpose_mul_mul_eq_one_of_mul_transpose_eq_inv hS hC
        rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply]
        have htr1 : (S * (M * (B₀ : Mat n) * Mᵀ)).trace = (B₀ : Mat n).trace := by
          rw [← Matrix.mul_assoc S, Matrix.trace_mul_cycle S, ← Matrix.mul_assoc, h1,
            Matrix.one_mul]
        have htr2 : (S * (M * (B₀ : Mat n) * Mᵀ) ^ 2).trace =
          (Mᵀ * M * (B₀ : Mat n) ^ 2).trace := by
          have halg : S * (M * (B₀ : Mat n) * Mᵀ) ^ 2 =
              (S * M) * ((B₀ : Mat n) * (Mᵀ * M) * (B₀ : Mat n)) * Mᵀ := by
            rw [sq]; simp only [Matrix.mul_assoc]
          rw [halg, Matrix.trace_mul_comm _ Mᵀ, ← Matrix.mul_assoc Mᵀ (S * M),
            ← Matrix.mul_assoc Mᵀ S M, h1, Matrix.one_mul,
            Matrix.mul_assoc (B₀ : Mat n) (Mᵀ * M), Matrix.trace_mul_comm (B₀ : Mat n)]
          congr 1; rw [sq]; simp only [Matrix.mul_assoc]
        rw [htr1, htr2])
      (fun Q ↦ by positivity)
      (fun C hC M hM s hs ↦ by
        rw [mul_comm (n : ℝ) S⁻¹.trace,
          ← show ((C : Mat n)ᵀ * (C : Mat n)).trace = S⁻¹.trace by rw [Matrix.trace_mul_comm, hC]]
        exact abs_trace_mul_sq_mul_trace_sub_le _ hM hs)

/-- Third-order inverse-Wishart cubic trace asymptotic:
`E[tr(S (Xᵀ X)⁻² S (Xᵀ X)⁻¹)] = tr(S⁻¹) / p³ + O(p^{-7/2})` as `p → ∞`. -/
public theorem isBigO_expect_trace_cov_invSq_cov_inv {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) :
    (fun p : ℕ ↦ (∫ X : Matrix (Fin p) (Fin n) ℝ,
        (S * (Xᵀ * X)⁻¹ ^ 2 * S * (Xᵀ * X)⁻¹).trace ∂gaussianMatrixMeasure p S) -
        S⁻¹.trace / (p : ℝ) ^ 3) =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹) :=
  (integrable_and_isBigO_cov_invSq_cov_inv hS).2

/-- Third-order inverse-Wishart product-of-traces asymptotic:
`E[tr(S (Xᵀ X)⁻²) tr(S (Xᵀ X)⁻¹)] = n tr(S⁻¹) / p³ + O(p^{-7/2})` as `p → ∞`. -/
public theorem isBigO_expect_trace_cov_invSq_mul_trace_cov_inv {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) :
    (fun p : ℕ ↦ (∫ X : Matrix (Fin p) (Fin n) ℝ,
        (S * (Xᵀ * X)⁻¹ ^ 2).trace * (S * (Xᵀ * X)⁻¹).trace ∂gaussianMatrixMeasure p S) -
        (n : ℝ) * S⁻¹.trace / (p : ℝ) ^ 3) =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹) :=
  (integrable_and_isBigO_cov_invSq_mul_trace_cov_inv hS).2

/-! ### 3. Refined deterministic resolvent bounds and `O(p^{-7/2})` ridge expansions -/
private lemma spectral_psd_trace_bound {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef)
    (d : ℝ → ℝ) {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 1 ≤ k)
    (hd : ∀ lam : ℝ, 0 < lam → 0 ≤ d lam ∧ d lam ≤ c * (lam⁻¹) ^ k) :
    let M := conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hW.isHermitian.eigenvectorUnitary
      (diagonal fun j ↦ d (hW.isHermitian.eigenvalues j))
    M.PosSemidef ∧ M.trace ≤ c * (W⁻¹.trace) ^ k := by
  intro M
  have htrW : W⁻¹.trace = ∑ j : Fin n, (hW.isHermitian.eigenvalues j)⁻¹ := by
    have h0 : W⁻¹ = (W - (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by simp
    rw [h0, hW.isHermitian.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
      (zero_notMem_spectrum_of_posDef hW)]
    simp only [RCLike.ofReal_real_eq_id, id_eq, sub_zero]
    rw [conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      star_mul_self_of_mem hW.isHermitian.eigenvectorUnitary.2, Matrix.one_mul,
      Matrix.trace_diagonal]
  have hsum_pow : ∑ j : Fin n, ((hW.isHermitian.eigenvalues j)⁻¹) ^ k ≤
      (∑ j : Fin n, (hW.isHermitian.eigenvalues j)⁻¹) ^ k := by
    cases k with
    | zero => omega
    | succ m =>
      have hnn (j : Fin n) : 0 ≤ (hW.isHermitian.eigenvalues j)⁻¹ :=
        inv_nonneg.2 (hW.eigenvalues_pos j).le
      calc ∑ j : Fin n, ((hW.isHermitian.eigenvalues j)⁻¹) ^ (m + 1)
          = ∑ j : Fin n, (hW.isHermitian.eigenvalues j)⁻¹ *
              ((hW.isHermitian.eigenvalues j)⁻¹) ^ m := by simp only [pow_succ']
        _ ≤ ∑ j : Fin n, (hW.isHermitian.eigenvalues j)⁻¹ *
              (∑ i : Fin n, (hW.isHermitian.eigenvalues i)⁻¹) ^ m :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (hnn j) (Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j))
                m) (hnn j)
        _ = (∑ j : Fin n, (hW.isHermitian.eigenvalues j)⁻¹) ^ (m + 1) := by
            rw [← Finset.sum_mul, ← pow_succ']
  refine ⟨?_, ?_⟩
  · dsimp only [M]; rw [conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    exact ((Matrix.posSemidef_diagonal_iff.2 fun j ↦
      (hd _ (hW.eigenvalues_pos j)).1) : (Matrix.diagonal _).PosSemidef).mul_mul_conjTranspose_same
      (hW.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  · dsimp only [M]; rw [conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      star_mul_self_of_mem hW.isHermitian.eigenvectorUnitary.2, Matrix.one_mul,
      Matrix.trace_diagonal, htrW]
    exact ((Finset.sum_le_sum fun j _ ↦ (hd _ (hW.eigenvalues_pos j)).2).trans_eq
      (Finset.mul_sum _ _ _).symm).trans (mul_le_mul_of_nonneg_left hsum_pow hc)
private lemma trace_psd_nn {n : ℕ} {A : Mat n} (hA : A.PosSemidef) : 0 ≤ A.trace := by
  simpa only [Matrix.one_mul] using trace_mul_nonneg_of_posSemidef Matrix.PosSemidef.one hA
private lemma trace_four_psd_bounds {n : ℕ} {S T₁ T₂ : Mat n} (hS : S.PosSemidef)
    (hT₁ : T₁.PosSemidef) (hT₂ : T₂.PosSemidef) :
    0 ≤ (S * T₁ * S * T₂).trace ∧ (S * T₁ * S * T₂).trace ≤ S.trace ^ 2 * T₁.trace * T₂.trace := by
  have hSTS : (S * T₁ * S).PosSemidef := by
    have h := hT₁.mul_mul_conjTranspose_same S; rwa [hS.isHermitian.eq] at h
  have hSS : (S * S).PosSemidef := by
    have h := Matrix.PosSemidef.one.mul_mul_conjTranspose_same S
    rwa [Matrix.mul_one, hS.isHermitian.eq] at h
  refine ⟨trace_mul_nonneg_of_posSemidef hSTS hT₂, (trace_mul_le_of_posSemidef hSTS hT₂).trans
    (mul_le_mul_of_nonneg_right ?_ (trace_psd_nn hT₂))⟩
  rw [Matrix.trace_mul_comm (S * T₁) S, ← Matrix.mul_assoc S S T₁]
  exact (trace_mul_le_of_posSemidef hSS hT₁).trans <| by
    rw [sq]; exact mul_le_mul_of_nonneg_right (trace_mul_le_of_posSemidef hS hS) (trace_psd_nn hT₁)
private lemma deterministic_thirdOrder_ridge_bounds {n : ℕ} {S W : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hW : W.PosDef) {α : ℝ} (hα : 0 < α) :
    let G2 := (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2
    |(S * W⁻¹ ^ 2 * S * W⁻¹).trace - (S * G2 * S * W * G2).trace| ≤
        4 * α * S.trace ^ 2 * (W⁻¹.trace) ^ 4 ∧
      |(S * W⁻¹ ^ 2).trace * (S * W⁻¹).trace - (S * G2).trace * (S * W * G2).trace| ≤
        4 * α * S.trace ^ 2 * (W⁻¹.trace) ^ 4 ∧
      |((S * W⁻¹) ^ 2).trace - ((S * W * G2) ^ 2).trace -
          4 * α * (S * W⁻¹ ^ 2 * S * W⁻¹).trace| ≤
        10 * α ^ 2 * S.trace ^ 2 * (W⁻¹.trace) ^ 4 ∧
      |((S * W⁻¹).trace) ^ 2 - ((S * W * G2).trace) ^ 2 -
          4 * α * (S * W⁻¹ ^ 2).trace * (S * W⁻¹).trace| ≤
        10 * α ^ 2 * S.trace ^ 2 * (W⁻¹.trace) ^ 4 := by
  intro G2
  set B : Mat n := W⁻¹; set A : Mat n := W * G2; set D : Mat n := B - A
  set R : Mat n := (2 * α) • B ^ 2 - D
  have hW_sp : W = conjStarAlgAut ℝ (Mat n) hW.isHermitian.eigenvectorUnitary
      (diagonal hW.isHermitian.eigenvalues) := by
    simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using
      hW.isHermitian.spectral_theorem
  have hB_sp : B = conjStarAlgAut ℝ (Mat n) hW.isHermitian.eigenvectorUnitary
      (diagonal fun j ↦ (hW.isHermitian.eigenvalues j)⁻¹) := by
    have h0 : W⁻¹ = (W - (0 : ℝ) • (1 : Mat n))⁻¹ := by simp
    dsimp only [B]; rw [h0, hW.isHermitian.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
      (zero_notMem_spectrum_of_posDef hW)]
    simp only [RCLike.ofReal_real_eq_id, id_eq, sub_zero]
  have hB2_sp : B ^ 2 = conjStarAlgAut ℝ (Mat n) hW.isHermitian.eigenvectorUnitary
      (diagonal fun j ↦ ((hW.isHermitian.eigenvalues j)⁻¹) ^ 2) := by
    rw [sq, hB_sp, ← map_mul, diagonal_mul_diagonal]
    congr 1; ext i j; by_cases h : i = j <;> simp [h, sq]
  have hG2_sp : G2 = conjStarAlgAut ℝ (Mat n) hW.isHermitian.eigenvectorUnitary
      (diagonal fun j ↦ ((hW.isHermitian.eigenvalues j + α)⁻¹) ^ 2) := by
    have hinv : (W + α • (1 : Mat n))⁻¹ = conjStarAlgAut ℝ (Mat n)
        hW.isHermitian.eigenvectorUnitary (diagonal fun j ↦ (hW.isHermitian.eigenvalues j +
          α)⁻¹) := by
      rw [show W + α • (1 : Mat n) = W - (-α) • (1 : Mat n) by rw [neg_smul, sub_neg_eq_add],
        hW.isHermitian.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
          (neg_notMem_spectrum_of_posSemidef hW.posSemidef hα)]
      simp only [RCLike.ofReal_real_eq_id, id_eq, sub_neg_eq_add]
    dsimp only [G2]; rw [sq, hinv, ← map_mul, diagonal_mul_diagonal]
    congr 1; ext i j; by_cases h : i = j <;> simp [h, sq]
  have hD_sp : D = conjStarAlgAut ℝ (Mat n) hW.isHermitian.eigenvectorUnitary
      (diagonal fun j ↦ (hW.isHermitian.eigenvalues j)⁻¹ -
        hW.isHermitian.eigenvalues j * ((hW.isHermitian.eigenvalues j + α)⁻¹) ^ 2) := by
    have hA_sp : A = conjStarAlgAut ℝ (Mat n) hW.isHermitian.eigenvectorUnitary (diagonal fun j ↦
        hW.isHermitian.eigenvalues j * ((hW.isHermitian.eigenvalues j + α)⁻¹) ^ 2) := by
      dsimp only [A]; nth_rw 1 [hW_sp]; rw [hG2_sp, ← map_mul, diagonal_mul_diagonal]
    dsimp only [D]; rw [hB_sp, hA_sp, ← map_sub, diagonal_sub]
  have hB2G2_sp : B ^ 2 - G2 = conjStarAlgAut ℝ (Mat n) hW.isHermitian.eigenvectorUnitary
      (diagonal fun j ↦ ((hW.isHermitian.eigenvalues j)⁻¹) ^ 2 -
        ((hW.isHermitian.eigenvalues j + α)⁻¹) ^ 2) := by
    rw [hB2_sp, hG2_sp, ← map_sub, diagonal_sub]
  have hR_sp : R = conjStarAlgAut ℝ (Mat n) hW.isHermitian.eigenvectorUnitary
      (diagonal fun j ↦ 2 * α * ((hW.isHermitian.eigenvalues j)⁻¹) ^ 2 -
        ((hW.isHermitian.eigenvalues j)⁻¹ -
          hW.isHermitian.eigenvalues j * ((hW.isHermitian.eigenvalues j + α)⁻¹) ^ 2)) := by
    have hsm : (2 * α) • B ^ 2 = conjStarAlgAut ℝ (Mat n) hW.isHermitian.eigenvectorUnitary
        (diagonal fun j ↦ 2 * α * ((hW.isHermitian.eigenvalues j)⁻¹) ^ 2) := by
      rw [hB2_sp, ← map_smul]; congr 1; ext i j; by_cases h : i = j <;> simp [h]
    dsimp only [R]; rw [hsm, hD_sp, ← map_sub, diagonal_sub]
  have ⟨hG2_psd, hG2_tr⟩ : G2.PosSemidef ∧ G2.trace ≤ (W⁻¹.trace) ^ 2 := by
    rw [hG2_sp]; simpa only [one_mul] using spectral_psd_trace_bound hW
      (fun lam ↦ ((lam + α)⁻¹) ^ 2) (c := 1) zero_le_one (k := 2) (by omega) fun lam hlam ↦ by
        exact ⟨sq_nonneg _, by
          rw [one_mul]
          exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hlam (by linarith : lam ≤ lam + α)) 2⟩
  have ⟨hD_psd, hD_tr⟩ : D.PosSemidef ∧ D.trace ≤ 2 * α * (W⁻¹.trace) ^ 2 := by
    rw [hD_sp]; exact spectral_psd_trace_bound hW (fun lam ↦ lam⁻¹ - lam * ((lam + α)⁻¹) ^ 2)
      (c := 2 * α) (by positivity) (k := 2) (by omega) fun lam hlam ↦ by
        have hs : 0 < lam + α := by linarith
        refine ⟨?_, sub_nonneg.1 ?_⟩
        · rw [show lam⁻¹ - lam * ((lam + α)⁻¹) ^ 2 =
            α * (2 * lam + α) / (lam * (lam + α) ^ 2) by field_simp [hlam.ne', hs.ne']; ring]
          positivity
        · rw [show 2 * α * (lam⁻¹) ^ 2 - (lam⁻¹ - lam * ((lam + α)⁻¹) ^ 2) =
            α ^ 2 * (3 * lam + 2 * α) / (lam ^ 2 * (lam + α) ^ 2) by
              field_simp [hlam.ne', hs.ne']; ring]
          positivity
  have ⟨hB2G2_psd, hB2G2_tr⟩ :
      (B ^ 2 - G2).PosSemidef ∧ (B ^ 2 - G2).trace ≤ 2 * α * (W⁻¹.trace) ^ 3 := by
    rw [hB2G2_sp]; exact spectral_psd_trace_bound hW (fun lam ↦ (lam⁻¹) ^ 2 - ((lam + α)⁻¹) ^ 2)
      (c := 2 * α) (by positivity) (k := 3) (by omega) fun lam hlam ↦ by
        have hs : 0 < lam + α := by linarith
        refine ⟨?_, sub_nonneg.1 ?_⟩
        · rw [show (lam⁻¹) ^ 2 - ((lam + α)⁻¹) ^ 2 =
            α * (2 * lam + α) / (lam ^ 2 * (lam + α) ^ 2) by field_simp [hlam.ne', hs.ne']; ring]
          positivity
        · rw [show 2 * α * (lam⁻¹) ^ 3 - ((lam⁻¹) ^ 2 - ((lam + α)⁻¹) ^ 2) =
            α ^ 2 * (3 * lam + 2 * α) / (lam ^ 3 * (lam + α) ^ 2) by
              field_simp [hlam.ne', hs.ne']; ring]
          positivity
  have ⟨hR_psd, hR_tr⟩ : R.PosSemidef ∧ R.trace ≤ 3 * α ^ 2 * (W⁻¹.trace) ^ 3 := by
    rw [hR_sp]; exact spectral_psd_trace_bound hW
      (fun lam ↦ 2 * α * (lam⁻¹) ^ 2 - (lam⁻¹ - lam * ((lam + α)⁻¹) ^ 2))
      (c := 3 * α ^ 2) (by positivity) (k := 3) (by omega) fun lam hlam ↦ by
        have hs : 0 < lam + α := by linarith
        refine ⟨?_, sub_nonneg.1 ?_⟩
        · rw [show 2 * α * (lam⁻¹) ^ 2 - (lam⁻¹ - lam * ((lam + α)⁻¹) ^ 2) =
            α ^ 2 * (3 * lam + 2 * α) / (lam ^ 2 * (lam + α) ^ 2) by
              field_simp [hlam.ne', hs.ne']; ring]
          positivity
        · rw [show 3 * α ^ 2 * (lam⁻¹) ^ 3 -
            (2 * α * (lam⁻¹) ^ 2 - (lam⁻¹ - lam * ((lam + α)⁻¹) ^ 2)) =
            α ^ 3 * (4 * lam + 3 * α) / (lam ^ 3 * (lam + α) ^ 2) by
              field_simp [hlam.ne', hs.ne']; ring]
          positivity
  have hB_psd := hW.inv.posSemidef; have hS_nn := trace_psd_nn hS.posSemidef
  have hB_nn := trace_psd_nn hB_psd; have hD_nn := trace_psd_nn hD_psd
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hdiff : (S * B ^ 2 * S * B).trace - (S * G2 * S * W * G2).trace =
        (S * (B ^ 2 - G2) * S * B).trace + (S * G2 * S * D).trace := by
      rw [← Matrix.trace_sub, show S * B ^ 2 * S * B - S * G2 * S * W * G2 =
        S * (B ^ 2 - G2) * S * B + S * G2 * S * D by dsimp only [D, A]; noncomm_ring,
        Matrix.trace_add]
    have ⟨h1_nn, h1_le⟩ := trace_four_psd_bounds hS.posSemidef hB2G2_psd hB_psd
    have ⟨h2_nn, h2_le⟩ := trace_four_psd_bounds hS.posSemidef hG2_psd hD_psd
    rw [hdiff, abs_of_nonneg (add_nonneg h1_nn h2_nn)]
    have h1' : S.trace ^ 2 * (B ^ 2 - G2).trace * B.trace ≤ 2 * α * S.trace ^ 2 * (W⁻¹.trace) ^ 4 :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hB2G2_tr (sq_nonneg S.trace)) hB_nn).trans_eq (by ring)
    have h2' : S.trace ^ 2 * G2.trace * D.trace ≤ 2 * α * S.trace ^ 2 * (W⁻¹.trace) ^ 4 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hG2_tr (sq_nonneg S.trace)) hD_tr hD_nn
        (by positivity)).trans_eq (by ring)
    linarith
  · have hdiff : (S * B ^ 2).trace * (S * B).trace - (S * G2).trace * (S * W * G2).trace =
        (S * (B ^ 2 - G2)).trace * (S * B).trace + (S * G2).trace * (S * D).trace := by
      have h1 : (S * (B ^ 2 - G2)).trace = (S * B ^ 2).trace - (S * G2).trace := by
        rw [Matrix.mul_sub, Matrix.trace_sub]
      have h2 : (S * D).trace = (S * B).trace - (S * W * G2).trace := by
        dsimp only [D, A]; rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc S W G2]
      rw [h1, h2]; ring
    have h1b := trace_mul_nonneg_of_posSemidef hS.posSemidef hB_psd
    have h2b := trace_mul_nonneg_of_posSemidef hS.posSemidef hD_psd
    rw [hdiff, abs_of_nonneg (add_nonneg
      (mul_nonneg (trace_mul_nonneg_of_posSemidef hS.posSemidef hB2G2_psd) h1b)
      (mul_nonneg (trace_mul_nonneg_of_posSemidef hS.posSemidef hG2_psd) h2b))]
    have h1' : (S * (B ^ 2 - G2)).trace * (S * B).trace ≤ 2 * α * S.trace ^ 2 * (W⁻¹.trace) ^ 4 :=
      (mul_le_mul ((trace_mul_le_of_posSemidef hS.posSemidef hB2G2_psd).trans
        (mul_le_mul_of_nonneg_left hB2G2_tr hS_nn))
        (trace_mul_le_of_posSemidef hS.posSemidef hB_psd) h1b (by positivity)).trans_eq (by ring)
    have h2' : (S * G2).trace * (S * D).trace ≤ 2 * α * S.trace ^ 2 * (W⁻¹.trace) ^ 4 :=
      (mul_le_mul ((trace_mul_le_of_posSemidef hS.posSemidef hG2_psd).trans
        (mul_le_mul_of_nonneg_left hG2_tr hS_nn))
        ((trace_mul_le_of_posSemidef hS.posSemidef hD_psd).trans
          (mul_le_mul_of_nonneg_left hD_tr hS_nn)) h2b (by positivity)).trans_eq (by ring)
    linarith
  · have hdiff : ((S * B) ^ 2).trace - ((S * W * G2) ^ 2).trace -
        4 * α * (S * B ^ 2 * S * B).trace =
          -(2 * (S * B * S * R).trace + (S * D * S * D).trace) := by
      have hcomm1 : (S * D * S * B).trace = (S * B * S * D).trace := by
        have := Matrix.trace_mul_comm (S * D)
          (S * B); simp only [Matrix.mul_assoc] at this ⊢; exact this
      have hcomm2 : (S * B * S * B ^ 2).trace = (S * B ^ 2 * S * B).trace := by
        have := Matrix.trace_mul_comm (S * B)
          (S * B ^ 2); simp only [Matrix.mul_assoc] at this ⊢; exact this
      have hsq_sub : (S * B) ^ 2 - (S * W * G2) ^ 2 =
        S * B * S * D + S * D * S * B - S * D * S * D := by
        rw [show S * W * G2 = S * (B - D) by dsimp only [D, A]; noncomm_ring, sq, sq]; noncomm_ring
      have hD_eq : S * B * S * D = (2 * α) • (S * B * S * B ^ 2) - S * B * S * R := by
        dsimp only [R]; simp only [Matrix.mul_sub, Matrix.mul_smul]; abel
      rw [← Matrix.trace_sub, hsq_sub, Matrix.trace_sub, Matrix.trace_add, hcomm1,
        hD_eq, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hcomm2]; ring
    have ⟨h1_nn, h1_le⟩ := trace_four_psd_bounds hS.posSemidef hB_psd hR_psd
    have ⟨h2_nn, h2_le⟩ := trace_four_psd_bounds hS.posSemidef hD_psd hD_psd
    rw [hdiff, abs_neg, abs_of_nonneg (by linarith)]
    have h1' : S.trace ^ 2 * B.trace * R.trace ≤ 3 * α ^ 2 * S.trace ^ 2 * (W⁻¹.trace) ^ 4 :=
      (mul_le_mul_of_nonneg_left hR_tr
        (show 0 ≤ S.trace ^ 2 * B.trace by positivity)).trans_eq (by ring)
    have h2' : S.trace ^ 2 * D.trace * D.trace ≤ 4 * α ^ 2 * S.trace ^ 2 * (W⁻¹.trace) ^ 4 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hD_tr (sq_nonneg S.trace)) hD_tr hD_nn
        (by positivity)).trans_eq (by ring)
    linarith
  · have hdiff : ((S * B).trace) ^ 2 - ((S * W * G2).trace) ^ 2 -
        4 * α * (S * B ^ 2).trace * (S * B).trace =
        -(2 * (S * B).trace * (S * R).trace + ((S * D).trace) ^ 2) := by
      have h1 : (S * W * G2).trace = (S * B).trace - (S * D).trace := by
        dsimp only [D, A]; rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc S W G2]; ring
      have h2 : (S * D).trace = 2 * α * (S * B ^ 2).trace - (S * R).trace := by
        rw [show S * D = (2 * α) • (S * B ^ 2) - S * R by
          dsimp only [R]; simp only [Matrix.mul_sub, Matrix.mul_smul]; abel,
          Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      rw [h1]; linear_combination 2 * (S * B).trace * h2
    have hB_tr_nn := trace_mul_nonneg_of_posSemidef hS.posSemidef hB_psd
    have hR_tr_nn := trace_mul_nonneg_of_posSemidef hS.posSemidef hR_psd
    have hD_tr_nn := trace_mul_nonneg_of_posSemidef hS.posSemidef hD_psd
    rw [hdiff, abs_neg, abs_of_nonneg (add_nonneg (by positivity) (sq_nonneg _))]
    have h1' : (S * B).trace * (S * R).trace ≤ 3 * α ^ 2 * S.trace ^ 2 * (W⁻¹.trace) ^ 4 :=
      (mul_le_mul (trace_mul_le_of_posSemidef hS.posSemidef hB_psd)
        ((trace_mul_le_of_posSemidef hS.posSemidef hR_psd).trans
          (mul_le_mul_of_nonneg_left hR_tr hS_nn)) hR_tr_nn (by positivity)).trans_eq (by ring)
    have h2' : ((S * D).trace) ^ 2 ≤ 4 * α ^ 2 * S.trace ^ 2 * (W⁻¹.trace) ^ 4 :=
      (pow_le_pow_left₀ hD_tr_nn ((trace_mul_le_of_posSemidef hS.posSemidef hD_psd).trans
        (mul_le_mul_of_nonneg_left hD_tr hS_nn)) 2).trans_eq (by ring)
    linarith
private lemma isBigO_inv_rpow_of_le (a b : ℝ) (hab : b ≤ a) :
    (fun p : ℕ ↦ ((p : ℝ) ^ a)⁻¹) =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ b)⁻¹) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hp1 hab)
private lemma isBigO_inv_pow4_rpow72 :
    (fun p : ℕ ↦ ((p : ℝ) ^ 4)⁻¹) =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹) := by
  simpa only [Real.rpow_natCast] using isBigO_inv_rpow_of_le (4 : ℕ) (7 / 2) (by norm_num)
private lemma isBigO_unreg_thirdOrder {n : ℕ} {S : Mat n} (hS : S.PosDef) :
    ((fun p : ℕ ↦ (∫ X : Matrix (Fin p) (Fin n) ℝ,
        ((S * (Xᵀ * X)⁻¹) ^ 2).trace ∂gaussianMatrixMeasure p S) -
        (n : ℝ) / (p : ℝ) ^ 2 - 3 * (n : ℝ) * ((n : ℝ) + 1) / (p : ℝ) ^ 3)
      =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹)) ∧
    ((fun p : ℕ ↦ (∫ X : Matrix (Fin p) (Fin n) ℝ,
        ((S * (Xᵀ * X)⁻¹).trace) ^ 2 ∂gaussianMatrixMeasure p S) -
        (n : ℝ) ^ 2 / (p : ℝ) ^ 2 -
        ((n : ℝ) ^ 2 * (2 * (n : ℝ) + 2) + 2 * (n : ℝ)) / (p : ℝ) ^ 3)
      =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹)) := by
  refine ⟨(isBigO_of_quadratic_div_D_pow n 3 ((n : ℝ) * (6 * (n : ℝ) ^ 2 + 13 * (n : ℝ) + 9))
      (-(n : ℝ) * ((n : ℝ) + 1) * (8 * (n : ℝ) ^ 2 + 21 * (n : ℝ) + 9))
      (3 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 3)) fun p hp ↦ ?_).trans
      isBigO_inv_pow4_rpow72,
    (isBigO_of_quadratic_div_D_pow n 3 ((n : ℝ) * ((n : ℝ) + 1) * (3 * (n : ℝ) ^ 2 + 3 * (n : ℝ) +
      8))
      (-(n : ℝ) * (5 * (n : ℝ) ^ 4 + 18 * (n : ℝ) ^ 3 + 25 * (n : ℝ) ^ 2 + 22 * (n : ℝ) + 6))
      (2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 3) * ((n : ℝ) ^ 2 + (n : ℝ) + 1))
      fun p hp ↦ ?_).trans isBigO_inv_pow4_rpow72⟩
  · have hpR : (n : ℝ) + 3 < p := by exact_mod_cast hp
    have hE := expect_trace_sq_cov_mul_inv_gram (hasGaussianRows_id_gaussianMatrixMeasure p S) hS hp
    simp only [id_eq] at hE; rw [hE]
    have h0 : (p : ℝ) - n ≠ 0 := by linarith
    have h1 : (p : ℝ) - n - 1 ≠ 0 := by linarith
    have h3 : (p : ℝ) - n - 3 ≠ 0 := by linarith
    have hp0 : (p : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    field_simp [h0, h1, h3, hp0]; ring
  · have hpR : (n : ℝ) + 3 < p := by exact_mod_cast hp
    have hE := expect_sq_trace_cov_mul_inv_gram (hasGaussianRows_id_gaussianMatrixMeasure p S) hS hp
    simp only [id_eq] at hE; rw [hE]
    have h0 : (p : ℝ) - n ≠ 0 := by linarith
    have h1 : (p : ℝ) - n - 1 ≠ 0 := by linarith
    have h3 : (p : ℝ) - n - 3 ≠ 0 := by linarith
    have hp0 : (p : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    field_simp [h0, h1, h3, hp0]; ring
private lemma ae_posDef_gram_gmm {p n : ℕ} {S : Mat n} (hS : S.PosDef) (hp : n ≤ p) :
    ∀ᵐ X : Matrix (Fin p) (Fin n) ℝ ∂gaussianMatrixMeasure p S, (Xᵀ * X).PosDef := by
  have hlaw := (hasGaussianRows_id_gaussianMatrixMeasure p S).hasLaw_nonsingularWishartMeasure hS hp
  have hae := ae_posDef_nonsingularWishartMeasure (p : ℝ) S
  rw [← hlaw.map_eq, ae_map_iff hlaw.aemeasurable (measurableSet_posDefMatrix n)] at hae
  filter_upwards [hae] with X hX; simpa only [coe_wishartGram_matrixRow, id_eq] using hX
private lemma integrable_of_posDef_bound' {p n : ℕ} (k : ℕ) {S : Mat n} (hS : S.PosDef)
    (hp : n + 2 * k ≤ p) {F : Mat n → ℝ}
    (hF_cont : Continuous fun X : Matrix (Fin p) (Fin n) ℝ ↦ F (Xᵀ * X)) {C : ℝ}
    (hF_le : ∀ W : Mat n, W.PosDef → 0 ≤ F W ∧ F W ≤ C * (W⁻¹.trace) ^ k) :
    Integrable (fun X : Matrix (Fin p) (Fin n) ℝ ↦ F (Xᵀ * X)) (gaussianMatrixMeasure p S) := by
  refine (((integrable_and_expect_trace_inv_gram_pow_le
    (hasGaussianRows_id_gaussianMatrixMeasure p S) hS hp).1).const_mul C).mono'
    hF_cont.aestronglyMeasurable ?_
  filter_upwards [ae_posDef_gram_gmm hS (by omega)] with X hW
  have ⟨hnn, hle⟩ := hF_le (Xᵀ * X) hW; rw [Real.norm_of_nonneg hnn]; exact hle
private lemma isBigO_expect_abs_bound_pow4 {n : ℕ} {S : Mat n} (hS : S.PosDef) {C : ℝ} (hC : 0 ≤ C)
    {F : Mat n → ℝ} (hF_int : ∀ p : ℕ, n + 8 ≤ p →
      Integrable (fun X : Matrix (Fin p) (Fin n) ℝ ↦ F (Xᵀ * X)) (gaussianMatrixMeasure p S))
    (hF_le : ∀ W : Mat n, W.PosDef → |F W| ≤ C * (W⁻¹.trace) ^ 4) :
    (fun p : ℕ ↦ ∫ X : Matrix (Fin p) (Fin n) ℝ, F (Xᵀ * X) ∂gaussianMatrixMeasure p S)
      =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹) := by
  obtain ⟨K, hK⟩ := (isBigO_expect_trace_inv_gram_pow 4 hS
    (fun p ↦ hasGaussianRows_id_gaussianMatrixMeasure p S)).bound
  refine (Asymptotics.isBigO_iff.2 ⟨C * |K|, ?_⟩).trans isBigO_inv_pow4_rpow72
  filter_upwards [hK, eventually_ge_atTop (n + 8)] with p hpK hp
  have hdom := ((integrable_and_expect_trace_inv_gram_pow_le (k := 4)
    (hasGaussianRows_id_gaussianMatrixMeasure p S) hS (by omega)).1).const_mul C
  simp only [id_eq] at hpK hdom
  have hae : ∀ᵐ X : Matrix (Fin p) (Fin n) ℝ ∂gaussianMatrixMeasure p S,
      ‖F (Xᵀ * X)‖ ≤ C * ((Xᵀ * X)⁻¹.trace) ^ 4 := by
    filter_upwards [ae_posDef_gram_gmm hS (by omega)] with X hW
    rw [Real.norm_eq_abs]; exact hF_le (Xᵀ * X) hW
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((p : ℝ) ^ 4)⁻¹)] at hpK ⊢
  calc ‖∫ X, F (Xᵀ * X) ∂gaussianMatrixMeasure p S‖
      ≤ ∫ X, ‖F (Xᵀ * X)‖ ∂gaussianMatrixMeasure p S := norm_integral_le_integral_norm _
    _ ≤ ∫ X, C * ((Xᵀ * X)⁻¹.trace) ^ 4 ∂gaussianMatrixMeasure p S :=
        integral_mono_ae (hF_int p hp).norm hdom hae
    _ = C * ∫ X, ((Xᵀ * X)⁻¹.trace) ^ 4 ∂gaussianMatrixMeasure p S := integral_const_mul _ _
    _ ≤ C * (|K| * ((p : ℝ) ^ 4)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hC
        rw [← Real.norm_eq_abs]
        exact hpK.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
    _ = C * |K| * ((p : ℝ) ^ 4)⁻¹ := by ring
private lemma integrable_eight_ridge_terms {p n : ℕ} {S : Mat n} (hS : S.PosDef) {α : ℝ}
    (hα : 0 < α) (hp : n + 8 ≤ p) :
    let P := gaussianMatrixMeasure p S
    let G2 (X : Matrix (Fin p) (Fin n) ℝ) := (Xᵀ * X + α • (1 : Mat n))⁻¹ ^ 2
    Integrable (fun X ↦ (S * G2 X).trace) P ∧ Integrable (fun X ↦ ((S * G2 X) ^ 2).trace) P ∧
      Integrable (fun X ↦ ((S * G2 X).trace) ^ 2) P ∧
      Integrable (fun X ↦ (S * (Xᵀ * X) * G2 X).trace) P ∧
      Integrable (fun X ↦ ((S * (Xᵀ * X) * G2 X) ^ 2).trace) P ∧
      Integrable (fun X ↦ ((S * (Xᵀ * X) * G2 X).trace) ^ 2) P ∧
      Integrable (fun X ↦ (S * G2 X * S * (Xᵀ * X) * G2 X).trace) P ∧
      Integrable (fun X ↦ (S * G2 X).trace * (S * (Xᵀ * X) * G2 X).trace) P := by
  intro P G2
  have hS_c : Continuous fun _ : Matrix (Fin p) (Fin n) ℝ ↦ S := continuous_const
  have hW_c : Continuous fun X : Matrix (Fin p) (Fin n) ℝ ↦ Xᵀ * X :=
    (continuous_id.matrix_transpose).matrix_mul continuous_id
  have hG2 : Continuous G2 := by
    let M (X : Matrix (Fin p) (Fin n) ℝ) := Xᵀ * X + α • (1 : Mat n)
    have hM : Continuous M := hW_c.add continuous_const
    have hdet (X : Matrix (Fin p) (Fin n) ℝ) : (M X).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_gram_add_smul_one X hα)).ne_zero
    have hinv : Continuous fun X : Matrix (Fin p) (Fin n) ℝ ↦ (M X)⁻¹ := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact (hM.matrix_det.inv₀ hdet).smul hM.matrix_adjugate
    exact hinv.pow 2
  have hSG2 := hS_c.matrix_mul hG2; have hSWG2 := (hS_c.matrix_mul hW_c).matrix_mul hG2
  refine ⟨integrable_of_posDef_bound' 2 hS (by omega) hSG2.matrix_trace
      (fun _ hW ↦ trace_cov_mul_ridgeResolventSq_bounds hS hW hα),
    integrable_of_posDef_bound' 4 hS (by omega) (hSG2.pow 2).matrix_trace
      (fun _ hW ↦ trace_sq_cov_mul_ridgeResolventSq_bounds hS hW hα),
    integrable_of_posDef_bound' 4 hS (by omega) (hSG2.matrix_trace.pow 2)
      (fun _ hW ↦ sq_trace_cov_mul_ridgeResolventSq_bounds hS hW hα),
    integrable_of_posDef_bound' 1 hS (show n + 2 * 1 ≤ p by omega) hSWG2.matrix_trace fun _ hW ↦ by
      simpa only [pow_one] using trace_cov_mul_gram_mul_ridgeResolventSq_bounds hS hW hα,
    ?_, integrable_of_posDef_bound' 2 hS (show n + 2 * 2 ≤ p by omega) (hSWG2.matrix_trace.pow 2)
      (C := S.trace ^ 2) fun W hW ↦ by
        have ⟨hnn, hle⟩ := trace_cov_mul_gram_mul_ridgeResolventSq_bounds hS hW hα
        exact ⟨sq_nonneg _, (pow_le_pow_left₀ hnn hle 2).trans_eq (mul_pow S.trace W⁻¹.trace 2)⟩,
    integrable_of_posDef_bound' 3 hS (by omega)
      (((hSG2.matrix_mul hS_c).matrix_mul hW_c).matrix_mul hG2).matrix_trace
      (fun _ hW ↦ trace_cov_mul_ridge_mul_cov_mul_gram_ridge_bounds hS hW hα),
    integrable_of_posDef_bound' 3 hS (by omega) (hSG2.matrix_trace.mul hSWG2.matrix_trace)
      (fun _ hW ↦ trace_cov_mul_ridge_mul_trace_cov_mul_gram_ridge_bounds hS hW hα)⟩
  refine ((integrable_and_expect_trace_sq_cov_mul_inv_gram
    (hasGaussianRows_id_gaussianMatrixMeasure p S) hS (by omega)).1).mono'
    (hSWG2.pow 2).matrix_trace.aestronglyMeasurable ?_
  filter_upwards [ae_posDef_gram_gmm hS (by omega)] with X hW
  have ⟨hnn, hsub, _⟩ := trace_sq_cov_mul_inv_sub_ridge_bounds hS hW hα
  rw [Real.norm_of_nonneg hnn]; exact sub_nonneg.1 hsub
private lemma isBigO_four_ridge_thirdOrder {n : ℕ} {S : Mat n} (hS : S.PosDef) {α : ℝ}
    (hα : 0 < α) :
    let G2 (W : Mat n) := (W + α • (1 : Mat n))⁻¹ ^ 2
    ((fun p : ℕ ↦ (∫ X : Matrix (Fin p) (Fin n) ℝ,
        (S * G2 (Xᵀ * X) * S * (Xᵀ * X) * G2 (Xᵀ * X)).trace ∂gaussianMatrixMeasure p S) -
        S⁻¹.trace / (p : ℝ) ^ 3) =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹)) ∧
    ((fun p : ℕ ↦ (∫ X : Matrix (Fin p) (Fin n) ℝ,
        (S * G2 (Xᵀ * X)).trace * (S * (Xᵀ * X) * G2 (Xᵀ * X)).trace ∂gaussianMatrixMeasure p S) -
        (n : ℝ) * S⁻¹.trace / (p : ℝ) ^ 3) =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹)) ∧
    ((fun p : ℕ ↦ (∫ X : Matrix (Fin p) (Fin n) ℝ,
        ((S * (Xᵀ * X) * G2 (Xᵀ * X)) ^ 2).trace ∂gaussianMatrixMeasure p S) -
        (n : ℝ) / (p : ℝ) ^ 2 - (3 * (n : ℝ) * ((n : ℝ) + 1) - 4 * α * S⁻¹.trace) / (p : ℝ) ^ 3)
      =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹)) ∧
    ((fun p : ℕ ↦ (∫ X : Matrix (Fin p) (Fin n) ℝ,
        ((S * (Xᵀ * X) * G2 (Xᵀ * X)).trace) ^ 2 ∂gaussianMatrixMeasure p S) -
        (n : ℝ) ^ 2 / (p : ℝ) ^ 2 - ((n : ℝ) ^ 2 * (2 * (n : ℝ) + 2) + 2 * (n : ℝ) -
          4 * α * (n : ℝ) * S⁻¹.trace) / (p : ℝ) ^ 3)
      =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹)) := by
  intro G2
  have ⟨hu11_int, hu11_O⟩ := integrable_and_isBigO_cov_invSq_cov_inv hS
  have ⟨hu12_int, hu12_O⟩ := integrable_and_isBigO_cov_invSq_mul_trace_cov_inv hS
  have ⟨hu9_O, hu10_O⟩ := isBigO_unreg_thirdOrder hS
  have hd11 := isBigO_expect_abs_bound_pow4 hS (C := 4 * α * S.trace ^ 2) (by positivity)
    (F := fun W ↦ (S * W⁻¹ ^ 2 * S * W⁻¹).trace - (S * G2 W * S * W * G2 W).trace)
    (fun p hp ↦ (hu11_int p hp).sub (integrable_eight_ridge_terms hS hα hp).2.2.2.2.2.2.1)
    (fun _ hW ↦ (deterministic_thirdOrder_ridge_bounds hS hW hα).1)
  have hd12 := isBigO_expect_abs_bound_pow4 hS (C := 4 * α * S.trace ^ 2) (by positivity)
    (F := fun W ↦ (S * W⁻¹ ^ 2).trace * (S * W⁻¹).trace - (S * G2 W).trace * (S * W * G2 W).trace)
    (fun p hp ↦ (hu12_int p hp).sub (integrable_eight_ridge_terms hS hα hp).2.2.2.2.2.2.2)
    (fun _ hW ↦ (deterministic_thirdOrder_ridge_bounds hS hW hα).2.1)
  have hd9 := isBigO_expect_abs_bound_pow4 hS (C := 10 * α ^ 2 * S.trace ^ 2) (by positivity)
    (F := fun W ↦ ((S * W⁻¹) ^ 2).trace - ((S * W * G2 W) ^ 2).trace -
      4 * α * (S * W⁻¹ ^ 2 * S * W⁻¹).trace)
    (fun p hp ↦ (((integrable_and_expect_trace_sq_cov_mul_inv_gram
      (hasGaussianRows_id_gaussianMatrixMeasure p S) hS (by omega)).1).sub
      (integrable_eight_ridge_terms hS hα hp).2.2.2.2.1).sub ((hu11_int p hp).const_mul (4 * α)))
    (fun _ hW ↦ (deterministic_thirdOrder_ridge_bounds hS hW hα).2.2.1)
  have hd10 := isBigO_expect_abs_bound_pow4 hS (C := 10 * α ^ 2 * S.trace ^ 2) (by positivity)
    (F := fun W ↦ ((S * W⁻¹).trace) ^ 2 - ((S * W * G2 W).trace) ^ 2 -
      4 * α * (S * W⁻¹ ^ 2).trace * (S * W⁻¹).trace)
    (fun p hp ↦ (((integrable_and_expect_sq_trace_cov_mul_inv_gram
      (hasGaussianRows_id_gaussianMatrixMeasure p S) hS (by omega)).1).sub
      (integrable_eight_ridge_terms hS hα hp).2.2.2.2.2.1).sub
      (by simpa only [mul_assoc] using (hu12_int p hp).const_mul (4 * α)))
    (fun _ hW ↦ (deterministic_thirdOrder_ridge_bounds hS hW hα).2.2.2)
  refine ⟨(hu11_O.sub hd11).congr' ?_ EventuallyEq.rfl,
    (hu12_O.sub hd12).congr' ?_ EventuallyEq.rfl,
    ((hu9_O.sub (hu11_O.const_mul_left (4 * α))).sub hd9).congr' ?_ EventuallyEq.rfl,
    ((hu10_O.sub (hu12_O.const_mul_left (4 * α))).sub hd10).congr' ?_ EventuallyEq.rfl⟩
  · filter_upwards [eventually_ge_atTop (n + 8)] with p hp
    rw [integral_sub (hu11_int p hp) (integrable_eight_ridge_terms hS hα hp).2.2.2.2.2.2.1]; ring
  · filter_upwards [eventually_ge_atTop (n + 8)] with p hp
    rw [integral_sub (hu12_int p hp) (integrable_eight_ridge_terms hS hα hp).2.2.2.2.2.2.2]; ring
  · filter_upwards [eventually_ge_atTop (n + 8)] with p hp
    have h9 : Integrable (fun X : Matrix (Fin p) (Fin n) ℝ ↦ ((S * (Xᵀ * X)⁻¹) ^ 2).trace)
        (gaussianMatrixMeasure p S) := by
      simpa only [id_eq] using (integrable_and_expect_trace_sq_cov_mul_inv_gram
        (hasGaussianRows_id_gaussianMatrixMeasure p S) hS (by omega)).1
    have hr9 : Integrable (fun X : Matrix (Fin p) (Fin n) ℝ ↦
        ((S * (Xᵀ * X) * G2 (Xᵀ * X)) ^ 2).trace) (gaussianMatrixMeasure p S) :=
      (integrable_eight_ridge_terms hS hα hp).2.2.2.2.1
    have h9s : Integrable (fun X : Matrix (Fin p) (Fin n) ℝ ↦
        ((S * (Xᵀ * X)⁻¹) ^ 2).trace - ((S * (Xᵀ * X) * G2 (Xᵀ * X)) ^ 2).trace)
        (gaussianMatrixMeasure p S) := h9.sub hr9
    rw [integral_sub h9s ((hu11_int p hp).const_mul (4 * α)), integral_sub h9 hr9,
      integral_const_mul]; ring
  · filter_upwards [eventually_ge_atTop (n + 8)] with p hp
    have h10 : Integrable (fun X : Matrix (Fin p) (Fin n) ℝ ↦ ((S * (Xᵀ * X)⁻¹).trace) ^ 2)
        (gaussianMatrixMeasure p S) := by
      simpa only [id_eq] using (integrable_and_expect_sq_trace_cov_mul_inv_gram
        (hasGaussianRows_id_gaussianMatrixMeasure p S) hS (by omega)).1
    have hr10 : Integrable (fun X : Matrix (Fin p) (Fin n) ℝ ↦
        ((S * (Xᵀ * X) * G2 (Xᵀ * X)).trace) ^ 2) (gaussianMatrixMeasure p S) :=
      (integrable_eight_ridge_terms hS hα hp).2.2.2.2.2.1
    have h10s : Integrable (fun X : Matrix (Fin p) (Fin n) ℝ ↦
        ((S * (Xᵀ * X)⁻¹).trace) ^ 2 - ((S * (Xᵀ * X) * G2 (Xᵀ * X)).trace) ^ 2)
        (gaussianMatrixMeasure p S) := h10.sub hr10
    have h12' : Integrable (fun X : Matrix (Fin p) (Fin n) ℝ ↦
        4 * α * (S * (Xᵀ * X)⁻¹ ^ 2).trace * (S * (Xᵀ * X)⁻¹).trace)
        (gaussianMatrixMeasure p S) := by
      simpa only [mul_assoc] using (hu12_int p hp).const_mul (4 * α)
    rw [integral_sub h10s h12', integral_sub h10 hr10]; simp_rw [mul_assoc (4 * α)]
    rw [integral_const_mul]; ring

/-! ### 4. Explicit `integrityMetricThirdOrderCoeff` and uniform two-variable bound -/

/-- Exact `p⁻³` coefficient `C₃(n, S, α, c, σ)` in the asymptotic expansion of
`integrityMetric p q S α c σ - integrityMetricLeadingPQ n σ p q`. -/
public def integrityMetricThirdOrderCoeff (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ)
    (α c σ : ℝ) : ℝ :=
  σ ^ 4 * ((n : ℝ) ^ 2 * (2 * (n : ℝ) + 2) + 2 * (n : ℝ) - 4 * α * (n : ℝ) * S⁻¹.trace) +
    2 * σ ^ 4 * (3 * (n : ℝ) * ((n : ℝ) + 1) - 4 * α * S⁻¹.trace) +
    2 * c ^ 2 * σ ^ 2 * α ^ 2 * (n : ℝ) * S⁻¹.trace +
    4 * c ^ 2 * σ ^ 2 * α ^ 2 * S⁻¹.trace

/-- Definitional unfolding of `integrityMetricThirdOrderCoeff`. -/
public theorem integrityMetricThirdOrderCoeff_def (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ)
    (α c σ : ℝ) :
    integrityMetricThirdOrderCoeff n S α c σ =
      σ ^ 4 * ((n : ℝ) ^ 2 * (2 * (n : ℝ) + 2) + 2 * (n : ℝ) - 4 * α * (n : ℝ) * S⁻¹.trace) +
        2 * σ ^ 4 * (3 * (n : ℝ) * ((n : ℝ) + 1) - 4 * α * S⁻¹.trace) +
        2 * c ^ 2 * σ ^ 2 * α ^ 2 * (n : ℝ) * S⁻¹.trace +
        4 * c ^ 2 * σ ^ 2 * α ^ 2 * S⁻¹.trace := by
  rfl

private lemma integrityMetric_sub_leading_thirdOrder_eq {n : ℕ} {S : Mat n} (hS : S.PosDef)
    {α : ℝ} (hα : 0 < α) (c σ : ℝ) {p q : ℕ} (hp : n + 8 ≤ p) (hq : q ≠ 0) :
    let P := gaussianMatrixMeasure p S
    let G2 (X : Matrix (Fin p) (Fin n) ℝ) := (Xᵀ * X + α • (1 : Mat n))⁻¹ ^ 2
    let e5 := ∫ X, (S * G2 X).trace ∂P; let e6 := ∫ X, ((S * G2 X) ^ 2).trace ∂P
    let e7 := ∫ X, ((S * G2 X).trace) ^ 2 ∂P
    let e8 := (p : ℝ) * (∫ X, (S * (Xᵀ * X) * G2 X).trace ∂P) - (n : ℝ)
    let e9 := ∫ X, ((S * (Xᵀ * X) * G2 X) ^ 2).trace ∂P
    let e10 := ∫ X, ((S * (Xᵀ * X) * G2 X).trace) ^ 2 ∂P
    let e11 := ∫ X, (S * G2 X * S * (Xᵀ * X) * G2 X).trace ∂P
    let e12 := ∫ X, (S * G2 X).trace * (S * (Xᵀ * X) * G2 X).trace ∂P
    let c9 := 3 * (n : ℝ) * ((n : ℝ) + 1) - 4 * α * S⁻¹.trace
    let c10 := (n : ℝ) ^ 2 * (2 * (n : ℝ) + 2) + 2 * (n : ℝ) - 4 * α * (n : ℝ) * S⁻¹.trace
    integrityMetric p q S α c σ - integrityMetricLeadingPQ n σ p q -
      integrityMetricThirdOrderCoeff n S α c σ / (p : ℝ) ^ 3 =
    (c ^ 4 * α ^ 4 * e7 + 2 * c ^ 4 * α ^ 4 * e6 +
      σ ^ 4 * (e10 - (n : ℝ) ^ 2 / (p : ℝ) ^ 2 - c10 / (p : ℝ) ^ 3) +
      2 * σ ^ 4 * (e9 - (n : ℝ) / (p : ℝ) ^ 2 - c9 / (p : ℝ) ^ 3) +
      2 * c ^ 2 * σ ^ 2 * α ^ 2 * (e12 - (n : ℝ) * S⁻¹.trace / (p : ℝ) ^ 3) +
      4 * c ^ 2 * σ ^ 2 * α ^ 2 * (e11 - S⁻¹.trace / (p : ℝ) ^ 3)) +
    (q : ℝ)⁻¹ * (2 * c ^ 4 * α ^ 4 * e7 + 4 * c ^ 4 * α ^ 4 * e6 +
      2 * σ ^ 4 * (e10 - (n : ℝ) ^ 2 / (p : ℝ) ^ 2) + 4 * σ ^ 4 * (e9 - (n : ℝ) / (p : ℝ) ^ 2) +
      4 * c ^ 2 * σ ^ 2 * α ^ 2 * e12 + 8 * c ^ 2 * σ ^ 2 * α ^ 2 * e11 +
      4 * c ^ 2 * σ ^ 2 * α ^ 2 * e5 + 4 * σ ^ 4 * (p : ℝ)⁻¹ * e8) := by
  intro P G2 e5 e6 e7 e8 e9 e10 e11 e12 c9 c10
  have hp_pos : 0 < p := by omega
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp_pos.ne'
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have ⟨i5, i6, i7, i8, i9, i10, i11, i12⟩ := integrable_eight_ridge_terms hS hα hp
  let a7 := c ^ 4 * α ^ 4 * (q : ℝ) ^ 2 + 2 * c ^ 4 * α ^ 4 * (q : ℝ)
  let a6 := 2 * c ^ 4 * α ^ 4 * (q : ℝ) + 2 * c ^ 4 * α ^ 4 * ((q : ℝ) * ((q : ℝ) + 1))
  let a10 := σ ^ 4 * (q : ℝ) ^ 2 + 2 * σ ^ 4 * (q : ℝ)
  let a9 := 2 * σ ^ 4 * (q : ℝ) + 2 * σ ^ 4 * ((q : ℝ) * ((q : ℝ) + 1))
  let a12 := 2 * c ^ 2 * σ ^ 2 * α ^ 2 * (q : ℝ) ^ 2 + 4 * c ^ 2 * σ ^ 2 * α ^ 2 * (q : ℝ)
  let a11 := 4 * c ^ 2 * σ ^ 2 * α ^ 2 * (q : ℝ) +
    4 * c ^ 2 * σ ^ 2 * α ^ 2 * ((q : ℝ) * ((q : ℝ) + 1))
  let a5 := 4 * c ^ 2 * σ ^ 2 * α ^ 2 * (q : ℝ); let a8 := 4 * σ ^ 4 * (q : ℝ)
  have hcond (X : Matrix (Fin p) (Fin n) ℝ) :
      integrityMetricConditionalTrain q S X α c σ = ((q : ℝ) ^ 2)⁻¹ * (
        a7 * ((S * G2 X).trace) ^ 2 + a6 * ((S * G2 X) ^ 2).trace +
        a10 * ((S * (Xᵀ * X) * G2 X).trace) ^ 2 + a9 * ((S * (Xᵀ * X) * G2 X) ^ 2).trace +
        2 * σ ^ 4 * (q : ℝ) + a12 * ((S * G2 X).trace * (S * (Xᵀ * X) * G2 X).trace) +
        a11 * (S * G2 X * S * (Xᵀ * X) * G2 X).trace +
        a5 * (S * G2 X).trace + a8 * (S * (Xᵀ * X) * G2 X).trace) := by
    have hGG : ridgeG X α * (ridgeG X α)ᵀ = G2 X := by rw [ridgeG_transpose, ← sq, ridgeG_def]
    have hcomm : ridgeG X α * (Xᵀ * X) = (Xᵀ * X) * ridgeG X α := by
      have h1 := eq_add_of_sub_eq (ridgeG_mul_gram_sub_one X hα)
      have h2 := congrArg Matrix.transpose h1
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ridgeG_transpose,
        Matrix.transpose_add, Matrix.transpose_smul, ridgeG_transpose, Matrix.transpose_one] at h2
      exact h1.trans h2.symm
    have hHH : ridgeH X α * (ridgeH X α)ᵀ = (p : ℝ) • ((Xᵀ * X) * G2 X) := by
      rw [ridgeH_mul_transpose, hcomm, ridgeG_transpose, Matrix.mul_assoc (Xᵀ * X), ← sq,
        ridgeG_def]
    rw [integrityMetricConditionalTrain_def]; dsimp only; rw [hGG, hHH]
    have h1 : (S * (p : ℝ) • ((Xᵀ * X) * G2 X)).trace = (p : ℝ) * (S * (Xᵀ * X) * G2 X).trace := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc S (Xᵀ * X) (G2 X)]
    have h2 : ((S * (p : ℝ) • ((Xᵀ * X) * G2 X)) ^ 2).trace =
        (p : ℝ) ^ 2 * ((S * (Xᵀ * X) * G2 X) ^ 2).trace := by
      rw [Matrix.mul_smul, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
        smul_eq_mul, ← sq, ← sq, ← Matrix.mul_assoc S (Xᵀ * X) (G2 X)]
    have h3 : (S * G2 X * S * (p : ℝ) • ((Xᵀ * X) * G2 X)).trace =
        (p : ℝ) * (S * G2 X * S * (Xᵀ * X) * G2 X).trace := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc (S * G2 X * S)]
    rw [h1, h2, h3]; dsimp only [a7, a6, a10, a9, a12, a11, a5, a8]; field_simp [hpR, hqR]; ring
  rw [integrityMetric_eq_expect_integrityMetricConditionalTrain p q hS.posSemidef hα hp_pos hq c σ]
  simp_rw [hcond]; rw [integral_const_mul]
  have add_int {f g : Matrix (Fin p) (Fin n) ℝ → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
      Integrable (fun X ↦ f X + g X) P ∧ (∫ X, (f X + g X) ∂P) = (∫ X, f X ∂P) + ∫ X, g X ∂P :=
    ⟨hf.add hg, integral_add hf hg⟩
  have t5 : Integrable (fun _ : Matrix (Fin p) (Fin n) ℝ ↦ 2 * σ ^ 4 * (q : ℝ)) P :=
    integrable_const _
  have s2 := add_int (i7.const_mul a7) (i6.const_mul a6); have s3 :=
    add_int s2.1 (i10.const_mul a10)
  have s4 := add_int s3.1 (i9.const_mul a9); have s5 := add_int s4.1 t5
  have s6 := add_int s5.1 (i12.const_mul a12); have s7 := add_int s6.1 (i11.const_mul a11)
  have s8 := add_int s7.1 (i5.const_mul a5); have s9 := add_int s8.1 (i8.const_mul a8)
  rw [s9.2, s8.2, s7.2, s6.2, s5.2, s4.2, s3.2, s2.2]
  simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [integrityMetricLeadingPQ_def, integrityMetricLeading_def, integrityMetricThirdOrderCoeff_def,
    show (p : ℝ) + (q : ℝ) - (p : ℝ) = (q : ℝ) by ring]
  dsimp only [e5, e6, e7, e8, e9, e10, e11, e12, c9, c10, a7, a6, a10, a9, a12, a11, a5, a8]
  field_simp [hpR, hqR]; ring

/-- **Uniform two-variable third-order asymptotic bound for the Integrity Metric**:
For positive-definite covariance `S`, ridge parameter `0 < α`, and any `c, σ ∈ ℝ`, there exist
`P₀ ≥ n + 10` and `K ≥ 0` such that for all `P₀ ≤ p ≤ q`,
`|integrityMetric p q S α c σ - integrityMetricLeadingPQ n σ p q -`
`integrityMetricThirdOrderCoeff n S α c σ / p³| ≤ K (p^{-7/2} + q⁻¹ p⁻²)`. -/
public theorem exists_uniform_thirdOrder_bound_integrityMetric {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 < α) (c σ : ℝ) :
    ∃ (P₀ : ℕ) (K : ℝ), n + 10 ≤ P₀ ∧ 0 ≤ K ∧
      ∀ p q : ℕ, P₀ ≤ p → p ≤ q →
        |integrityMetric p q S α c σ - integrityMetricLeadingPQ n σ p q -
          integrityMetricThirdOrderCoeff n S α c σ / (p : ℝ) ^ 3| ≤
          K * (((p : ℝ) ^ (7 / 2 : ℝ))⁻¹ + ((q : ℝ) * (p : ℝ) ^ 2)⁻¹) := by
  let hX (p : ℕ) := hasGaussianRows_id_gaussianMatrixMeasure p S
  let G2 (W : Mat n) := (W + α • (1 : Mat n))⁻¹ ^ 2
  let P (p : ℕ) := gaussianMatrixMeasure p S
  let e5 (p : ℕ) := ∫ X : Matrix (Fin p) (Fin n) ℝ, (S * G2 (Xᵀ * X)).trace ∂P p
  let e6 (p : ℕ) := ∫ X : Matrix (Fin p) (Fin n) ℝ, ((S * G2 (Xᵀ * X)) ^ 2).trace ∂P p
  let e7 (p : ℕ) := ∫ X : Matrix (Fin p) (Fin n) ℝ, ((S * G2 (Xᵀ * X)).trace) ^ 2 ∂P p
  let e8 (p : ℕ) := (p : ℝ) * (∫ X : Matrix (Fin p) (Fin n) ℝ,
      (S * (Xᵀ * X) * G2 (Xᵀ * X)).trace ∂P p) - (n : ℝ)
  let e9 (p : ℕ) := ∫ X : Matrix (Fin p) (Fin n) ℝ, ((S * (Xᵀ * X) * G2 (Xᵀ * X)) ^ 2).trace ∂P p
  let e10 (p : ℕ) := ∫ X : Matrix (Fin p) (Fin n) ℝ, ((S * (Xᵀ * X) * G2 (Xᵀ * X)).trace) ^ 2 ∂P p
  let e11 (p : ℕ) := ∫ X : Matrix (Fin p) (Fin n) ℝ,
      (S * G2 (Xᵀ * X) * S * (Xᵀ * X) * G2 (Xᵀ * X)).trace ∂P p
  let e12 (p : ℕ) := ∫ X : Matrix (Fin p) (Fin n) ℝ,
      (S * G2 (Xᵀ * X)).trace * (S * (Xᵀ * X) * G2 (Xᵀ * X)).trace ∂P p
  set c9 := 3 * (n : ℝ) * ((n : ℝ) + 1) - 4 * α * S⁻¹.trace
  set c10 := (n : ℝ) ^ 2 * (2 * (n : ℝ) + 2) + 2 * (n : ℝ) - 4 * α * (n : ℝ) * S⁻¹.trace
  have ⟨h11_O, h12_O, h9_O, h10_O⟩ := isBigO_four_ridge_thirdOrder hS hα
  have h5_O : e5 =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹) := by
    simpa only [id_eq] using lemma5_eq5_isBigO hS hα hX
  have h6_O : e6 =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 4)⁻¹) := by
    simpa only [id_eq] using lemma5_eq6_isBigO hS hα hX
  have h7_O : e7 =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 4)⁻¹) := by
    simpa only [id_eq] using lemma5_eq7_isBigO hS hα hX
  have h8_O : e8 =O[atTop] (fun p : ℕ ↦ (p : ℝ)⁻¹) := by
    simpa only [id_eq] using lemma5_eq8_isBigO hS hα hX
  have hpow42 : (fun p : ℕ ↦ ((p : ℝ) ^ 4)⁻¹) =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹) := by
    simpa only [Real.rpow_natCast] using isBigO_inv_rpow_of_le (4 : ℕ) (2 : ℕ) (by norm_num)
  have hpow72_2 : (fun p : ℕ ↦ ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹) =O[atTop]
      (fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹) := by
    simpa only [Real.rpow_natCast] using isBigO_inv_rpow_of_le (7 / 2) (2 : ℕ) (by norm_num)
  have hpow32 : (fun p : ℕ ↦ ((p : ℝ) ^ 3)⁻¹) =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹) := by
    simpa only [Real.rpow_natCast] using isBigO_inv_rpow_of_le (3 : ℕ) (2 : ℕ) (by norm_num)
  have hc_div3 (a : ℝ) : (fun p : ℕ ↦ a / (p : ℝ) ^ 3) =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹) :=
    (((Asymptotics.isBigO_refl _ _).const_mul_left a).trans hpow32).congr'
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm) EventuallyEq.rfl
  have hA_O : (fun p : ℕ ↦ c ^ 4 * α ^ 4 * e7 p + 2 * c ^ 4 * α ^ 4 * e6 p +
      σ ^ 4 * (e10 p - (n : ℝ) ^ 2 / (p : ℝ) ^ 2 - c10 / (p : ℝ) ^ 3) +
      2 * σ ^ 4 * (e9 p - (n : ℝ) / (p : ℝ) ^ 2 - c9 / (p : ℝ) ^ 3) +
      2 * c ^ 2 * σ ^ 2 * α ^ 2 * (e12 p - (n : ℝ) * S⁻¹.trace / (p : ℝ) ^ 3) +
      4 * c ^ 2 * σ ^ 2 * α ^ 2 * (e11 p - S⁻¹.trace / (p : ℝ) ^ 3))
      =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹) :=
    ((((((h7_O.trans isBigO_inv_pow4_rpow72).const_mul_left _).add
      ((h6_O.trans isBigO_inv_pow4_rpow72).const_mul_left _)).add (h10_O.const_mul_left _)).add
      (h9_O.const_mul_left _)).add (h12_O.const_mul_left _)).add (h11_O.const_mul_left _)
  have he9_2 : (fun p : ℕ ↦ e9 p - (n : ℝ) / (p : ℝ) ^ 2) =O[atTop]
      (fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹) :=
    ((h9_O.trans hpow72_2).add (hc_div3 c9)).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have he10_2 : (fun p : ℕ ↦ e10 p - (n : ℝ) ^ 2 / (p : ℝ) ^ 2) =O[atTop]
      (fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹) :=
    ((h10_O.trans hpow72_2).add (hc_div3 c10)).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have he11_2 : e11 =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹) :=
    ((h11_O.trans hpow72_2).add (hc_div3 S⁻¹.trace)).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have he12_2 : e12 =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹) :=
    ((h12_O.trans hpow72_2).add (hc_div3 ((n : ℝ) * S⁻¹.trace))).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have h8' : (fun p : ℕ ↦ 4 * σ ^ 4 * (p : ℝ)⁻¹ * e8 p) =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹) :=
    ((((Asymptotics.isBigO_refl (fun p : ℕ ↦ (p : ℝ)⁻¹) atTop).mul h8_O).congr' EventuallyEq.rfl
      (Eventually.of_forall fun p ↦ by rw [sq, mul_inv])).const_mul_left (4 * σ ^ 4)).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have hB_O : (fun p : ℕ ↦ 2 * c ^ 4 * α ^ 4 * e7 p + 4 * c ^ 4 * α ^ 4 * e6 p +
      2 * σ ^ 4 * (e10 p - (n : ℝ) ^ 2 / (p : ℝ) ^ 2) + 4 * σ ^ 4 * (e9 p - (n : ℝ) / (p : ℝ) ^ 2) +
      4 * c ^ 2 * σ ^ 2 * α ^ 2 * e12 p + 8 * c ^ 2 * σ ^ 2 * α ^ 2 * e11 p +
      4 * c ^ 2 * σ ^ 2 * α ^ 2 * e5 p + 4 * σ ^ 4 * (p : ℝ)⁻¹ * e8 p)
      =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹) :=
    ((((((((h7_O.trans hpow42).const_mul_left _).add
      ((h6_O.trans hpow42).const_mul_left _)).add (he10_2.const_mul_left _)).add
      (he9_2.const_mul_left _)).add (he12_2.const_mul_left _)).add
      (he11_2.const_mul_left _)).add (h5_O.const_mul_left _)).add h8'
  obtain ⟨C₁, hC₁⟩ := hA_O.bound; obtain ⟨C₂, hC₂⟩ := hB_O.bound
  rw [eventually_atTop] at hC₁ hC₂; obtain ⟨P₁, hP₁⟩ := hC₁; obtain ⟨P₂, hP₂⟩ := hC₂
  refine ⟨max (n + 10) (max P₁ P₂), |C₁| + |C₂|, le_max_left _ _, by positivity,
    fun p q hp hpq ↦ ?_⟩
  have hp10 : n + 10 ≤ p := (le_max_left _ _).trans hp
  have h1 := hP₁ p ((le_max_left P₁ P₂).trans ((le_max_right _ _).trans hp))
  have h2 := hP₂ p ((le_max_right P₁ P₂).trans ((le_max_right _ _).trans hp))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h1 h2
  have hA_le := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity))
  have hB_le := h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
  rw [integrityMetric_sub_leading_thirdOrder_eq hS hα c σ (by omega) (by omega)]
  have hq_nn : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
  calc |(_ : ℝ) + (q : ℝ)⁻¹ * _|
      ≤ |(_ : ℝ)| + |(q : ℝ)⁻¹ * _| := abs_add_le _ _
    _ = |(_ : ℝ)| + (q : ℝ)⁻¹ * |_| := by rw [abs_mul, abs_of_nonneg hq_nn]
    _ ≤ |C₁| * ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹ + (q : ℝ)⁻¹ * (|C₂| * ((p : ℝ) ^ 2)⁻¹) :=
        add_le_add hA_le (mul_le_mul_of_nonneg_left hB_le hq_nn)
    _ = |C₁| * ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹ + |C₂| * ((q : ℝ) * (p : ℝ) ^ 2)⁻¹ := by rw [mul_inv]; ring
    _ ≤ (|C₁| + |C₂|) * (((p : ℝ) ^ (7 / 2 : ℝ))⁻¹ + ((q : ℝ) * (p : ℝ) ^ 2)⁻¹) := by
        nlinarith [abs_nonneg C₁, abs_nonneg C₂,
          show (0 : ℝ) ≤ ((p : ℝ) ^ (7 / 2 : ℝ))⁻¹ by positivity,
          show (0 : ℝ) ≤ ((q : ℝ) * (p : ℝ) ^ 2)⁻¹ by positivity]

end Papers.arxiv_2504_19231

end
