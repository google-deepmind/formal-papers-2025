module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bernardi, Antonio Canale, Marco
   Stefanucci, "Degrees of Freedom in Penalized Regression: Model Selection with Adaptive
   Penalties", arXiv:2511.21595 (v3), https://arxiv.org/abs/2511.21595. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.DegreesOfFreedom
public import Papers.arxiv_2511_21595.AdaptiveLassoCorollaries
public import Papers.arxiv_2511_21595.Defs
public import Papers.arxiv_2511_21595.GroupPenalty

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2511_21595.AdaptiveLasso

/-!
# Adaptive Lasso Corollary 3 Counterexamples

Genuine full-column-rank ($n > p$) counterexamples witnessing the unstated hypotheses required by
Corollary 3 (`\label{coro:linearincreasing}`, `secs/2_theory.tex:67-71`,
`secs/5_appendix_A.tex:125,127-129`) of Mauro Bernardi, Antonio Canale, and Marco Stefanucci,
*"Degrees of Freedom in Penalized Regression: Model Selection with Adaptive Penalties"*,
`arXiv:2511.21595v3`, proved under standard Lean axioms.

## Main declarations

- `coro3_zero_ols_counterexample`: `3 × 2` full-rank design with smooth strictly decreasing
  weights $w_j(r) = 1 / (1 + r^2)$, globally antitone active-set size on `(0, ∞)`, nonempty
  active set `{0}` at `γ = 1`, and sign concordance, where $\hat{\beta}_0^{\mathsf{LS}} = 0$
  gives zero slope `b_l = 0` and `b_1 = b_2 = 0`.
- `coro3_non_nested_interval_counterexample`: `6 × 5` full-rank design with reciprocal weights
  $w_j(r) = 1 / r$, strictly decreasing regular-interval active-set sizes `5 > 4 > 3 > 2 > 1 > 0`,
  and global sign concordance, where a non-nested active-set swap `{0, 1, 2} → {0, 3}` across
  the knot `γ = 16` strictly increases `adaLassoSlope` from `3 / 16` to `45 / 64`.

## Formalization notes

See `Papers/arxiv-2511.21595/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2511_21595

open Filter Matrix ProbabilityTheory Set
open scoped BigOperators

section Helpers

private def coro3X : Matrix (Fin 6) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then
      if j.1 = 0 then 4 else if j.1 = 3 then 10 else if j.1 = 4 then -4 else 0
    else if i.1 = 1 then if j.1 = 1 then 4 else 0
    else if i.1 = 2 then if j.1 = 2 then 4 else 0
    else if i.1 = 3 then if j.1 = 3 then 4 else if j.1 = 4 then -4 else 0
    else if i.1 = 4 then if j.1 = 4 then 4 else 0
    else 0

private lemma coro3X_mulVec (u : Fin 5 → ℝ) :
    coro3X *ᵥ u = ![4 * u 0 + 10 * u 3 - 4 * u 4, 4 * u 1, 4 * u 2, 4 * u 3 - 4 * u 4,
      4 * u 4, 0] := by
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  fin_cases i <;> simp [coro3X] <;> ring

private lemma coro3X_transpose_mulVec (r : Fin 6 → ℝ) :
    coro3Xᵀ *ᵥ r = ![4 * r 0, 4 * r 1, 4 * r 2, 10 * r 0 + 4 * r 3,
      -4 * r 0 - 4 * r 3 + 4 * r 4] := by
  ext j; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases j <;> simp [coro3X]; ring

private lemma coro3X_col_dot (j₁ j₂ : Fin 5) :
    (∑ i : Fin 6, coro3X i j₁ * coro3X i j₂) =
      if j₁ = 0 then (if j₂ = 0 then 16 else if j₂ = 3 then 40 else if j₂ = 4 then -16 else 0)
      else if j₁ = 1 then (if j₂ = 1 then 16 else 0)
      else if j₁ = 2 then (if j₂ = 2 then 16 else 0)
      else if j₁ = 3 then (if j₂ = 0 then 40 else if j₂ = 3 then 116 else if j₂ = 4 then -56 else 0)
      else (if j₂ = 0 then -16 else if j₂ = 3 then -56 else if j₂ = 4 then 48 else 0) := by
  rw [Fin.sum_univ_six]
  fin_cases j₁ <;> fin_cases j₂ <;> norm_num [coro3X]

private lemma gramMatrix_activeDesignSubmatrix_apply {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) (a b : Fin S.card) :
    gramMatrix (activeDesignSubmatrix X S) a b =
      ∑ i : Fin n, X i (S.orderIsoOfFin rfl a).1 * X i (S.orderIsoOfFin rfl b).1 := by
  simp only [gramMatrix_apply, activeDesignSubmatrix_apply]

private def coro3Y : Fin 6 → ℝ := ![5, 4, 4, -2, 4, 0]

private def coro3W : Fin 5 → ℝ := ![1, 1, 1, 2, 1]

private noncomputable def coro3BetaCand (γ : ℝ) : Fin 5 → ℝ :=
  if γ < 8 then ![1, 1 - γ / 16, 1 - γ / 16, 1 / 2 - γ / 16, 1 - 3 * γ / 32]
  else if γ < 12 then ![2 - γ / 8, 1 - γ / 16, 1 - γ / 16, 0, (12 - γ) / 16]
  else if γ < 16 then ![(20 - γ) / 16, 1 - γ / 16, 1 - γ / 16, 0, 0]
  else if γ < 160 / 9 then ![(160 - 9 * γ) / 64, 0, 0, (γ - 16) / 32, 0]
  else if γ < 21 then ![0, 0, 0, (21 - γ) / 58, 0]
  else 0

private lemma coro3BetaCand_of_1 {γ : ℝ} (h1 : γ < 8) :
    coro3BetaCand γ = ![1, 1 - γ / 16, 1 - γ / 16, 1 / 2 - γ / 16, 1 - 3 * γ / 32] := by
  simp [coro3BetaCand, h1]

private lemma coro3BetaCand_of_2 {γ : ℝ} (h1 : ¬ γ < 8) (h2 : γ < 12) :
    coro3BetaCand γ = ![2 - γ / 8, 1 - γ / 16, 1 - γ / 16, 0, (12 - γ) / 16] := by
  simp [coro3BetaCand, h1, h2]

private lemma coro3BetaCand_of_3 {γ : ℝ} (h1 : ¬ γ < 8) (h2 : ¬ γ < 12) (h3 : γ < 16) :
    coro3BetaCand γ = ![(20 - γ) / 16, 1 - γ / 16, 1 - γ / 16, 0, 0] := by
  simp [coro3BetaCand, h1, h2, h3]

private lemma coro3BetaCand_of_4 {γ : ℝ} (h1 : ¬ γ < 8) (h2 : ¬ γ < 12) (h3 : ¬ γ < 16)
    (h4 : γ < 160 / 9) :
    coro3BetaCand γ = ![(160 - 9 * γ) / 64, 0, 0, (γ - 16) / 32, 0] := by
  simp [coro3BetaCand, h1, h2, h3, h4]

private lemma coro3BetaCand_of_5 {γ : ℝ} (h1 : ¬ γ < 8) (h2 : ¬ γ < 12) (h3 : ¬ γ < 16)
    (h4 : ¬ γ < 160 / 9) (h5 : γ < 21) :
    coro3BetaCand γ = ![0, 0, 0, (21 - γ) / 58, 0] := by
  simp [coro3BetaCand, h1, h2, h3, h4, h5]

private lemma coro3BetaCand_of_6 {γ : ℝ} (h1 : ¬ γ < 8) (h2 : ¬ γ < 12) (h3 : ¬ γ < 16)
    (h4 : ¬ γ < 160 / 9) (h5 : ¬ γ < 21) : coro3BetaCand γ = 0 := by
  simp [coro3BetaCand, h1, h2, h3, h4, h5]

private lemma coro3X_injective : Function.Injective coro3X.mulVec := fun u v huv ↦ by
  have hu := huv; rw [coro3X_mulVec u, coro3X_mulVec v] at hu
  have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h2 := congrFun hu 2
  have h3 := congrFun hu 3; have h4 := congrFun hu 4
  dsimp at h0 h1 h2 h3 h4
  have hu4 : u 4 = v 4 := by linarith
  have hu3 : u 3 = v 3 := by linarith
  have hu2 : u 2 = v 2 := by linarith
  have hu1 : u 1 = v 1 := by linarith
  have hu0 : u 0 = v 0 := by linarith
  ext j; fin_cases j <;> assumption

private lemma coro3_ols : multipleOlsEstimate coro3X coro3Y = ![1, 1, 1, 1 / 2, 1] := by
  symm; rw [← isMinOn_olsObjective_iff_eq_multipleOlsEstimate
    ((isUnit_det_gramMatrix_iff_injective coro3X).mpr coro3X_injective)]
  intro β _
  have hmul : coro3X *ᵥ (![1, 1, 1, 1 / 2, 1] : Fin 5 → ℝ) = coro3Y := by
    rw [coro3X_mulVec]; ext i; fin_cases i <;> norm_num [coro3Y]
  simp only [olsObjective_apply, hmul, sub_self, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma coro3BetaCand_nonneg {γ : ℝ} (j : Fin 5) : 0 ≤ coro3BetaCand γ j := by
  by_cases h1 : γ < 8
  · rw [coro3BetaCand_of_1 h1]; fin_cases j <;> simp <;> linarith
  · by_cases h2 : γ < 12
    · rw [coro3BetaCand_of_2 h1 h2]; fin_cases j <;> simp <;> linarith
    · by_cases h3 : γ < 16
      · rw [coro3BetaCand_of_3 h1 h2 h3]; fin_cases j <;> simp <;> linarith
      · by_cases h4 : γ < 160 / 9
        · rw [coro3BetaCand_of_4 h1 h2 h3 h4]; fin_cases j <;> simp <;> linarith
        · by_cases h5 : γ < 21
          · rw [coro3BetaCand_of_5 h1 h2 h3 h4 h5]; fin_cases j <;> simp; linarith
          · rw [coro3BetaCand_of_6 h1 h2 h3 h4 h5]; simp

private lemma coro3_adaLassoEst {γ : ℝ} (hγ : 0 ≤ γ) :
    adaLassoEst coro3X coro3Y γ coro3W = coro3BetaCand γ := by
  have hw_nn : ∀ j : Fin 5, 0 ≤ coro3W j := fun j ↦ by fin_cases j <;> norm_num [coro3W]
  symm; rw [eq_adaLassoEst_iff_kkt coro3X_injective hγ hw_nn, isAdaLassoKKT_iff]
  by_cases h1 : γ < 8
  · have hb := coro3BetaCand_of_1 h1
    have hres : coro3Xᵀ *ᵥ (coro3Y - coro3X *ᵥ coro3BetaCand γ) = ![γ, γ, γ, 2 * γ, γ] := by
      rw [hb, coro3X_mulVec, coro3X_transpose_mulVec]; ext j; fin_cases j <;> (simp [coro3Y]; ring)
    refine ⟨fun j _ ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases j <;> rw [hres, hb, coro3W]
      · simp
      · change γ = γ * 1 * Real.sign (1 - γ / 16); rw [Real.sign_of_pos (by linarith)]; ring
      · change γ = γ * 1 * Real.sign (1 - γ / 16); rw [Real.sign_of_pos (by linarith)]; ring
      · change 2 * γ = γ * 2 * Real.sign (1 / 2 - γ / 16); rw [Real.sign_of_pos (by linarith)]; ring
      · change γ = γ * 1 * Real.sign (1 - 3 * γ / 32); rw [Real.sign_of_pos (by linarith)]; ring
    · rw [hb] at hj; fin_cases j <;> simp at hj <;> linarith
  · by_cases h2 : γ < 12
    · have hb := coro3BetaCand_of_2 h1 h2
      have hres : coro3Xᵀ *ᵥ (coro3Y - coro3X *ᵥ coro3BetaCand γ) =
          ![γ, γ, γ, 4 + 3 * γ / 2, γ] := by
        rw [hb, coro3X_mulVec, coro3X_transpose_mulVec]
        ext j; fin_cases j <;> (simp [coro3Y]; ring)
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · fin_cases j
        · rw [hres, hb, coro3W]; change γ = γ * 1 * Real.sign (2 - γ / 8)
          rw [Real.sign_of_pos (by linarith)]; ring
        · rw [hres, hb, coro3W]; change γ = γ * 1 * Real.sign (1 - γ / 16)
          rw [Real.sign_of_pos (by linarith)]; ring
        · rw [hres, hb, coro3W]; change γ = γ * 1 * Real.sign (1 - γ / 16)
          rw [Real.sign_of_pos (by linarith)]; ring
        · rw [hb] at hj; simp at hj
        · rw [hres, hb, coro3W]; change γ = γ * 1 * Real.sign ((12 - γ) / 16)
          rw [Real.sign_of_pos (by linarith)]; ring
      · fin_cases j
        · rw [hb] at hj; simp at hj; linarith
        · rw [hb] at hj; simp at hj; linarith
        · rw [hb] at hj; simp at hj; linarith
        · rw [hres, coro3W]; change |4 + 3 * γ / 2| ≤ γ * 2
          rw [abs_of_nonneg (by linarith)]; linarith
        · rw [hb] at hj; simp at hj; linarith
    · by_cases h3 : γ < 16
      · have hb := coro3BetaCand_of_3 h1 h2 h3
        have hres : coro3Xᵀ *ᵥ (coro3Y - coro3X *ᵥ coro3BetaCand γ) =
            ![γ, γ, γ, 5 * γ / 2 - 8, 24 - γ] := by
          rw [hb, coro3X_mulVec, coro3X_transpose_mulVec]
          ext j; fin_cases j <;> (simp [coro3Y]; ring)
        refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · fin_cases j
          · rw [hres, hb, coro3W]; change γ = γ * 1 * Real.sign ((20 - γ) / 16)
            rw [Real.sign_of_pos (by linarith)]; ring
          · rw [hres, hb, coro3W]; change γ = γ * 1 * Real.sign (1 - γ / 16)
            rw [Real.sign_of_pos (by linarith)]; ring
          · rw [hres, hb, coro3W]; change γ = γ * 1 * Real.sign (1 - γ / 16)
            rw [Real.sign_of_pos (by linarith)]; ring
          · rw [hb] at hj; simp at hj
          · rw [hb] at hj; simp at hj
        · fin_cases j
          · rw [hb] at hj; simp at hj; linarith
          · rw [hb] at hj; simp at hj; linarith
          · rw [hb] at hj; simp at hj; linarith
          · rw [hres, coro3W]; change |5 * γ / 2 - 8| ≤ γ * 2
            rw [abs_of_nonneg (by linarith)]; linarith
          · rw [hres, coro3W]; change |24 - γ| ≤ γ * 1
            rw [abs_of_nonneg (by linarith)]; linarith
      · by_cases h4 : γ < 160 / 9
        · have hb := coro3BetaCand_of_4 h1 h2 h3 h4
          have hres : coro3Xᵀ *ᵥ (coro3Y - coro3X *ᵥ coro3BetaCand γ) =
              ![γ, 16, 16, 2 * γ, 16 - γ / 2] := by
            rw [hb, coro3X_mulVec, coro3X_transpose_mulVec]
            ext j; fin_cases j <;> (simp [coro3Y]; ring)
          refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
          · fin_cases j
            · rw [hres, hb, coro3W]; change γ = γ * 1 * Real.sign ((160 - 9 * γ) / 64)
              rw [Real.sign_of_pos (by linarith)]; ring
            · rw [hb] at hj; simp at hj
            · rw [hb] at hj; simp at hj
            · rw [hb] at hj; simp only at hj
              have hpos3 : 0 < (γ - 16) / 32 := lt_of_le_of_ne (by linarith) (Ne.symm hj)
              rw [hres, hb, coro3W]; change 2 * γ = γ * 2 * Real.sign ((γ - 16) / 32)
              rw [Real.sign_of_pos hpos3]; ring
            · rw [hb] at hj; simp at hj
          · fin_cases j
            · rw [hb] at hj; simp at hj; linarith
            · rw [hres, coro3W]; simp; linarith
            · rw [hres, coro3W]; simp; linarith
            · rw [hres, coro3W]; change |2 * γ| ≤ γ * 2; rw [abs_of_nonneg (by linarith)]; linarith
            · rw [hres, coro3W]; change |16 - γ / 2| ≤ γ * 1
              rw [abs_of_nonneg (by linarith)]; linarith
        · by_cases h5 : γ < 21
          · have hb := coro3BetaCand_of_5 h1 h2 h3 h4 h5
            have hres : coro3Xᵀ *ᵥ (coro3Y - coro3X *ᵥ coro3BetaCand γ) =
                ![(160 + 20 * γ) / 29, 16, 16, 2 * γ, (704 - 28 * γ) / 29] := by
              rw [hb, coro3X_mulVec, coro3X_transpose_mulVec]
              ext j; fin_cases j <;> (simp [coro3Y]; ring)
            refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
            · fin_cases j
              · rw [hb] at hj; simp at hj
              · rw [hb] at hj; simp at hj
              · rw [hb] at hj; simp at hj
              · rw [hres, hb, coro3W]; change 2 * γ = γ * 2 * Real.sign ((21 - γ) / 58)
                rw [Real.sign_of_pos (by linarith)]; ring
              · rw [hb] at hj; simp at hj
            · fin_cases j
              · rw [hres, coro3W]; change |(160 + 20 * γ) / 29| ≤ γ * 1
                rw [abs_of_nonneg (by linarith)]; linarith
              · rw [hres, coro3W]; simp; linarith
              · rw [hres, coro3W]; simp; linarith
              · rw [hb] at hj; simp at hj; linarith
              · rw [hres, coro3W]; change |(704 - 28 * γ) / 29| ≤ γ * 1
                rw [abs_of_nonneg (by linarith)]; linarith
          · have hb := coro3BetaCand_of_6 h1 h2 h3 h4 h5
            have hres : coro3Xᵀ *ᵥ (coro3Y - coro3X *ᵥ coro3BetaCand γ) = ![20, 16, 16, 42, 4] := by
              rw [hb, Matrix.mulVec_zero, sub_zero, coro3X_transpose_mulVec]
              ext j; fin_cases j <;> norm_num [coro3Y]
            refine ⟨fun j hj ↦ absurd (congrFun hb j) hj, fun j _ ↦ ?_⟩
            rw [hres, coro3W]; fin_cases j <;> simp <;> linarith

private lemma coro3_slope14 :
    adaLassoSlope coro3X (fun (_ : Fin 5) r ↦ -1 / r ^ 2) {0, 1, 2} (coro3BetaCand 14)
      (![1, 1, 1, 1 / 2, 1] : Fin 5 → ℝ) = 3 / 16 := by
  let S₁₄ : Finset (Fin 5) := {0, 1, 2}
  have hS14_mem : ∀ x ∈ S₁₄, x = 0 ∨ x = 1 ∨ x = 2 := fun x hx ↦ by
    simp only [S₁₄, Finset.mem_insert, Finset.mem_singleton] at hx; exact hx
  have hS14_dot : ∀ x ∈ S₁₄, ∀ y ∈ S₁₄,
      (∑ i : Fin 6, coro3X i x * coro3X i y) = if x = y then 16 else 0 := fun x hx y hy ↦ by
    rcases hS14_mem x hx with rfl | rfl | rfl <;>
      rcases hS14_mem y hy with rfl | rfl | rfl <;>
      (rw [Fin.sum_univ_six]; norm_num [coro3X])
  have hG14 : gramMatrix (activeDesignSubmatrix coro3X S₁₄) = (16 : ℝ) • 1 := by
    ext a b; rw [gramMatrix_activeDesignSubmatrix_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [hS14_dot _ (S₁₄.orderIsoOfFin rfl a).2 _ (S₁₄.orderIsoOfFin rfl b).2]
    have hab : (S₁₄.orderIsoOfFin rfl a).1 = (S₁₄.orderIsoOfFin rfl b).1 ↔ a = b :=
      ⟨fun h ↦ (S₁₄.orderIsoOfFin rfl).injective (Subtype.ext h), fun h ↦ by subst h; rfl⟩
    by_cases heq : a = b
    · simp only [heq, ↓reduceIte, mul_one]
    · simp only [mt hab.mp heq, heq, ↓reduceIte, mul_zero]
  have hGinv14 : (gramMatrix (activeDesignSubmatrix coro3X S₁₄))⁻¹ = (1 / 16 : ℝ) • 1 := by
    rw [hG14]; exact Matrix.inv_eq_left_inv (by simp)
  have hdiag : ∀ i : Fin S₁₄.card,
      ((1 / 16 : ℝ) • (1 : Matrix (Fin S₁₄.card) (Fin S₁₄.card) ℝ)) i i = 1 / 16 :=
    fun i ↦ by simp
  rw [adaLassoSlope_apply, hGinv14]
  simp_rw [hdiag]
  let f14 : Fin 5 → ℝ := fun x ↦ Real.sign (coro3BetaCand 14 x) *
    Real.sign ((![1, 1, 1, 1 / 2, 1] : Fin 5 → ℝ) x) *
    (-1 / |((![1, 1, 1, 1 / 2, 1] : Fin 5 → ℝ) x)| ^ 2) * (1 / 16 : ℝ)
  have hsum14 : (∑ j : S₁₄, f14 j.1) = -3 / 16 := by
    rw [← Finset.attach_eq_univ, Finset.sum_attach S₁₄ f14]
    simp only [S₁₄]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hs14 : coro3BetaCand 14 = ![3 / 8, 1 / 8, 1 / 8, 0, 0] := by
      rw [coro3BetaCand_of_3 (by norm_num) (by norm_num) (by norm_num)]
      ext k; fin_cases k <;> norm_num
    simp [f14, hs14, Real.sign_of_pos (by norm_num : (0 : ℝ) < 3 / 8),
      Real.sign_of_pos (by norm_num : (0 : ℝ) < 8)]; norm_num
  change -∑ j : S₁₄, f14 j.1 = _; rw [hsum14]; norm_num

private lemma coro3_slope17 :
    adaLassoSlope coro3X (fun (_ : Fin 5) r ↦ -1 / r ^ 2) {0, 3} (coro3BetaCand 17)
      (![1, 1, 1, 1 / 2, 1] : Fin 5 → ℝ) = 45 / 64 := by
  let S₁₇ : Finset (Fin 5) := {0, 3}
  have hcard : S₁₇.card = 2 := by decide
  let j0 : S₁₇ := ⟨0, by decide⟩
  let j3 : S₁₇ := ⟨3, by decide⟩
  let k0 := activeOrderIso S₁₇ j0
  let k3 := activeOrderIso S₁₇ j3
  have hk03 : k0 < k3 := (activeOrderIso S₁₇).strictMono (by decide)
  have hk0_lt : k0.1 < 2 := hcard ▸ k0.2
  have hk3_lt : k3.1 < 2 := hcard ▸ k3.2
  have h03n : k0.1 < k3.1 := hk03
  have hk0v : k0.1 = 0 := by omega
  have hk3v : k3.1 = 1 := by omega
  have hk_cases : ∀ i : Fin S₁₇.card, i = k0 ∨ i = k3 := fun i ↦ by
    have hi_lt : i.1 < 2 := hcard ▸ i.2
    rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h | h
    · exact Or.inl (Fin.ext (h.trans hk0v.symm))
    · exact Or.inr (Fin.ext (h.trans hk3v.symm))
  have hS17_0 : (S₁₇.orderIsoOfFin rfl k0).1 = 0 := orderIsoOfFin_activeOrderIso S₁₇ (by decide)
  have hS17_3 : (S₁₇.orderIsoOfFin rfl k3).1 = 3 := orderIsoOfFin_activeOrderIso S₁₇ (by decide)
  let Ginv17 : Matrix (Fin S₁₇.card) (Fin S₁₇.card) ℝ := Matrix.of fun i j ↦
    if i = k0 then (if j = k0 then 29 / 64 else -5 / 32)
    else (if j = k0 then -5 / 32 else 1 / 16)
  have hG17_entry : ∀ a b : Fin S₁₇.card,
      gramMatrix (activeDesignSubmatrix coro3X S₁₇) a b =
        if a = k0 then (if b = k0 then 16 else 40) else (if b = k0 then 40 else 116) := by
    intro a b; rw [gramMatrix_activeDesignSubmatrix_apply]
    rcases hk_cases a with rfl | rfl <;> rcases hk_cases b with rfl | rfl
    · simp only [hS17_0, ↓reduceIte, coro3X_col_dot]
    · simp only [hS17_0, hS17_3, hk03.ne', ↓reduceIte, coro3X_col_dot]; norm_num
    · simp only [hS17_0, hS17_3, hk03.ne', ↓reduceIte, coro3X_col_dot]; norm_num
    · simp only [hS17_3, hk03.ne', ↓reduceIte, coro3X_col_dot]; norm_num
  have hsum17_mat : ∀ f : Fin S₁₇.card → ℝ, (∑ c : Fin S₁₇.card, f c) = f k0 + f k3 := by
    intro f; rw [← Finset.sum_add_sum_compl {k0}]
    have hcompl : ({k0} : Finset (Fin S₁₇.card))ᶜ = {k3} := by
      ext x; simp only [Finset.mem_compl, Finset.mem_singleton]
      exact ⟨fun hx ↦ (hk_cases x).resolve_left hx, fun hx ↦ by subst hx; exact hk03.ne'⟩
    rw [hcompl, Finset.sum_singleton, Finset.sum_singleton]
  have hmul17 : Ginv17 * gramMatrix (activeDesignSubmatrix coro3X S₁₇) = 1 := by
    ext a b; rw [Matrix.mul_apply, hsum17_mat, Matrix.one_apply]
    simp_rw [Ginv17, Matrix.of_apply, hG17_entry]
    rcases hk_cases a with rfl | rfl <;> rcases hk_cases b with rfl | rfl
    · simp only [hk03.ne', ↓reduceIte]; norm_num
    · simp only [hk03.ne, hk03.ne', ↓reduceIte]; norm_num
    · simp only [hk03.ne', ↓reduceIte]; norm_num
    · simp only [hk03.ne', ↓reduceIte]; norm_num
  have hGinv17 : (gramMatrix (activeDesignSubmatrix coro3X S₁₇))⁻¹ = Ginv17 :=
    Matrix.inv_eq_left_inv hmul17
  have hj_cases : ∀ j : S₁₇, j = j0 ∨ j = j3 := fun ⟨x, hx⟩ ↦ by
    simp only [S₁₇, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hj03 : j0 ≠ j3 := by decide
  have hsum_S17 : ∀ f : S₁₇ → ℝ, (∑ j : S₁₇, f j) = f j0 + f j3 := fun f ↦ by
    rw [← Finset.sum_add_sum_compl {j0}]
    have hcompl : ({j0} : Finset S₁₇)ᶜ = {j3} := by
      ext x; simp only [Finset.mem_compl, Finset.mem_singleton]
      exact ⟨fun hx ↦ (hj_cases x).resolve_left hx, fun hx ↦ by subst hx; exact hj03.symm⟩
    rw [hcompl, Finset.sum_singleton, Finset.sum_singleton]
  rw [adaLassoSlope_apply, hGinv17, hsum_S17]
  have hs17 : coro3BetaCand 17 = ![7 / 64, 0, 0, 1 / 32, 0] := by
    rw [coro3BetaCand_of_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    ext k; fin_cases k <;> norm_num
  have hk0_def : activeOrderIso S₁₇ j0 = k0 := rfl
  have hk3_def : activeOrderIso S₁₇ j3 = k3 := rfl
  rw [hk0_def, hk3_def]
  simp only [j0, j3, Ginv17, Matrix.of_apply, hk03.ne', ↓reduceIte, hs17, Matrix.cons_val_zero,
    Matrix.cons_val, abs_of_pos (by norm_num : (0 : ℝ) < 1),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    Real.sign_of_pos (by norm_num : (0 : ℝ) < 7 / 64),
    Real.sign_of_pos (by norm_num : (0 : ℝ) < 1 / 32),
    Real.sign_of_pos (by norm_num : (0 : ℝ) < 1),
    Real.sign_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

end Helpers

section Counterexamples

/-- **Corollary 3 Zero-OLS Counterexample**: on `n = 3`, `p = 2` (`n > p`), full-column-rank
`X = !![3, 1; 1, 0; 0, 0]`, `y = ![1, 0, 0]`, and smooth strictly decreasing weights
`w_j(r) = 1 / (1 + r^2)`, `multipleOlsEstimate X y = ![0, 1]` and `γ ↦ |adaLassoActiveSet ...|`
is globally antitone on `(0, ∞)`. Yet at `γ₁ = 1`, `A₁ = {0}` is nonempty and
`0 ≤ sgn(β̂_j) sgn(β̂_j^{LS})`, while `β̂_0^{LS} = 0` yields `adaLassoSlope = 0`,
`adaLassoDofEst = 1 = |A₁|`, and `adaLassoSlope(4) = adaLassoSlope(1) = 0`. -/
theorem coro3_zero_ols_counterexample :
    let X : Matrix (Fin 3) (Fin 2) ℝ := !![3, 1; 1, 0; 0, 0]
    let y : Fin 3 → ℝ := ![1, 0, 0]
    let wMag : Fin 2 → ℝ → ℝ := fun _ r ↦ 1 / (1 + r ^ 2)
    let wDeriv : Fin 2 → ℝ → ℝ := fun _ r ↦ -2 * r / (1 + r ^ 2) ^ 2
    let wFun : (Fin 3 → ℝ) → Fin 2 → ℝ := fun z j ↦ wMag j |multipleOlsEstimate X z j|
    let βLS := multipleOlsEstimate X y
    Function.Injective X.mulVec ∧ (∀ j : Fin 2, StrictAntiOn (wMag j) (Set.Ici 0)) ∧
      (∀ (j : Fin 2) {r : ℝ}, 0 ≤ r → 0 ≤ wMag j r ∧ HasDerivAt (wMag j) (wDeriv j r) r ∧
        (0 < r → wDeriv j r < 0)) ∧
      βLS = ![0, 1] ∧
      AntitoneOn (fun γ ↦ (adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y)).card)
        (Set.Ioi 0) ∧
      IsRegularAdaLasso X y 1 (wFun y) ∧ IsRegularAdaLasso X y 4 (wFun y) ∧
      (adaLassoActiveSet (adaLassoAdaptiveEst X wFun 1 y)).Nonempty ∧
      (adaLassoActiveSet (adaLassoAdaptiveEst X wFun 4 y)).card <
        (adaLassoActiveSet (adaLassoAdaptiveEst X wFun 1 y)).card ∧
      (∀ j : Fin 2, 0 ≤ Real.sign (adaLassoAdaptiveEst X wFun 1 y j) * Real.sign (βLS j)) ∧
      adaLassoSlope X wDeriv (adaLassoActiveSet (adaLassoAdaptiveEst X wFun 1 y))
        (adaLassoAdaptiveEst X wFun 1 y) βLS = 0 ∧
      adaLassoDofEst X wMag wDeriv 1 y =
        ((adaLassoActiveSet (adaLassoAdaptiveEst X wFun 1 y)).card : ℝ) ∧
      adaLassoSlope X wDeriv (adaLassoActiveSet (adaLassoAdaptiveEst X wFun 4 y))
        (adaLassoAdaptiveEst X wFun 4 y) βLS =
        adaLassoSlope X wDeriv (adaLassoActiveSet (adaLassoAdaptiveEst X wFun 1 y))
          (adaLassoAdaptiveEst X wFun 1 y) βLS := by
  intro X y wMag wDeriv wFun βLS
  have hX : Function.Injective X.mulVec := fun u v huv ↦ by
    have h0 := congrFun huv 0; have h1 := congrFun huv 1
    simp only [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have hu0 : u 0 = v 0 := by linarith
    have hu1 : u 1 = v 1 := by linarith
    ext j; fin_cases j <;> assumption
  have hw_anti : ∀ j : Fin 2, StrictAntiOn (wMag j) (Set.Ici 0) := fun _ a ha b hb hab ↦ by
    rw [Set.mem_Ici] at ha hb; exact one_div_lt_one_div_of_lt (by nlinarith) (by nlinarith)
  have hw_deriv : ∀ (j : Fin 2) {r : ℝ}, 0 ≤ r → 0 ≤ wMag j r ∧
      HasDerivAt (wMag j) (wDeriv j r) r ∧ (0 < r → wDeriv j r < 0) := fun j r _ ↦ by
    refine ⟨by positivity, ?_, fun hrp ↦ div_neg_of_neg_of_pos (by linarith) (by positivity)⟩
    have hden : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * r) r :=
      ((hasDerivAt_pow 2 r).const_add (1 : ℝ)).congr_deriv (by ring)
    exact ((hden.inv (by positivity : (1 + r ^ 2 : ℝ) ≠ 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp [wMag]; rw [one_div])).congr_deriv
      (by dsimp [wDeriv]; ring)
  have hβLS : βLS = ![0, 1] := by
    dsimp [βLS]; symm; rw [← isMinOn_olsObjective_iff_eq_multipleOlsEstimate
      ((isUnit_det_gramMatrix_iff_injective X).mpr hX)]
    intro β _
    have hmul : X *ᵥ (![0, 1] : Fin 2 → ℝ) = y := by
      ext i; fin_cases i <;> simp [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [olsObjective_apply, hmul, sub_self, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hβLS0 : βLS 0 = 0 := by simp [hβLS]
  have hβLS1 : βLS 1 = 1 := by simp [hβLS]
  have hw_y0 : wFun y 0 = 1 := by change wMag 0 |βLS 0| = 1; rw [hβLS0]; norm_num [wMag]
  have hw_y1 : wFun y 1 = 1 / 2 := by change wMag 1 |βLS 1| = 1 / 2; rw [hβLS1]; norm_num [wMag]
  have hw_nn : ∀ j, 0 ≤ wFun y j := fun j ↦ by fin_cases j <;> norm_num [hw_y0, hw_y1]
  have hw_y : wFun y = ![1, 1 / 2] := by ext j; fin_cases j <;> simp [hw_y0, hw_y1]
  let β_cand : ℝ → Fin 2 → ℝ := fun γ ↦
    if γ < 1 / 2 then ![γ / 2, 1 - 2 * γ]
    else if γ < 3 then ![(3 - γ) / 10, 0] else 0
  have hEst : ∀ {γ : ℝ}, 0 < γ → adaLassoAdaptiveEst X wFun γ y = β_cand γ := fun {γ} hγ ↦ by
    rw [adaLassoAdaptiveEst_apply]; symm
    rw [eq_adaLassoEst_iff_kkt hX hγ.le hw_nn, isAdaLassoKKT_iff]
    by_cases h1 : γ < 1 / 2
    · have hlt : β_cand γ = ![γ / 2, 1 - 2 * γ] := by simp only [β_cand, h1, ↓reduceIte]
      have hres : Xᵀ *ᵥ (y - X *ᵥ β_cand γ) = ![γ, γ / 2] := by
        rw [hlt]; ext j
        fin_cases j <;> (simp [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
      refine ⟨fun j _ ↦ ?_, fun j hj ↦ ?_⟩
      · fin_cases j <;> rw [hres, hlt, hw_y]
        · change γ = γ * 1 * Real.sign (γ / 2)
          rw [Real.sign_of_pos (by linarith)]; ring
        · change γ / 2 = γ * (1 / 2) * Real.sign (1 - 2 * γ)
          rw [Real.sign_of_pos (by linarith)]; ring
      · rw [hlt] at hj; fin_cases j <;> simp at hj <;> linarith
    · by_cases h2 : γ < 3
      · have hmid : β_cand γ = ![(3 - γ) / 10, 0] := by
          simp only [β_cand, h1, h2, ↓reduceIte]
        have hres : Xᵀ *ᵥ (y - X *ᵥ β_cand γ) = ![γ, (1 + 3 * γ) / 10] := by
          rw [hmid]; ext j
          fin_cases j <;> (simp [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
        refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · fin_cases j
          · rw [hres, hmid, hw_y]; change γ = γ * 1 * Real.sign ((3 - γ) / 10)
            rw [Real.sign_of_pos (by linarith)]; ring
          · rw [hmid] at hj; simp at hj
        · fin_cases j
          · rw [hmid] at hj; simp at hj; linarith
          · rw [hres, hw_y]; change |(1 + 3 * γ) / 10| ≤ γ * (1 / 2)
            rw [abs_of_nonneg (by linarith)]; linarith
      · have hhi : β_cand γ = 0 := by simp only [β_cand, h1, h2, ↓reduceIte]
        have hres : Xᵀ *ᵥ (y - X *ᵥ β_cand γ) = ![3, 1] := by
          rw [hhi, Matrix.mulVec_zero, sub_zero]
          ext j; fin_cases j <;> simp [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        refine ⟨fun j hj ↦ absurd (congrFun hhi j) hj, fun j _ ↦ ?_⟩
        rw [hres, hw_y]; fin_cases j
        · change |(3 : ℝ)| ≤ γ * 1; norm_num; linarith
        · change |(1 : ℝ)| ≤ γ * (1 / 2); norm_num; linarith
  have hA_card : ∀ {γ : ℝ}, 0 < γ →
      (adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y)).card =
        if γ < 1 / 2 then 2 else if γ < 3 then 1 else 0 := fun {γ} hγ ↦ by
    rw [hEst hγ]; by_cases h1 : γ < 1 / 2
    · have hlt : β_cand γ = ![γ / 2, 1 - 2 * γ] := by simp only [β_cand, h1, ↓reduceIte]
      have hfull : adaLassoActiveSet (β_cand γ) = Finset.univ := by
        ext j; simp only [mem_adaLassoActiveSet_iff, Finset.mem_univ, iff_true, hlt]
        fin_cases j <;> simp <;> linarith
      simp only [h1, ↓reduceIte, hfull, Finset.card_univ, Fintype.card_fin]
    · by_cases h2 : γ < 3
      · have hmid : β_cand γ = ![(3 - γ) / 10, 0] := by
          simp only [β_cand, h1, h2, ↓reduceIte]
        have hsing : adaLassoActiveSet (β_cand γ) = {0} := by
          ext j; rw [mem_adaLassoActiveSet_iff, Finset.mem_singleton, hmid]
          fin_cases j <;> simp; linarith
        simp only [h1, h2, ↓reduceIte, hsing, Finset.card_singleton]
      · have hhi : β_cand γ = 0 := by simp only [β_cand, h1, h2, ↓reduceIte]
        have hemp : adaLassoActiveSet (β_cand γ) = ∅ := by
          ext j; simp [mem_adaLassoActiveSet_iff, hhi]
        simp only [h1, h2, ↓reduceIte, hemp, Finset.card_empty]
  have hanti : AntitoneOn (fun γ ↦ (adaLassoActiveSet (adaLassoAdaptiveEst X wFun γ y)).card)
      (Set.Ioi 0) := fun a ha b hb hab ↦ by
    dsimp only; rw [hA_card ha, hA_card hb]; split_ifs <;> first | exact le_rfl | decide | linarith
  have hEst1 : adaLassoAdaptiveEst X wFun 1 y = ![1 / 5, 0] := by
    rw [hEst one_pos]; simp only [β_cand]; norm_num
  have hA1 : adaLassoActiveSet (adaLassoAdaptiveEst X wFun 1 y) = {0} := by
    ext j; rw [mem_adaLassoActiveSet_iff, Finset.mem_singleton, hEst1]
    fin_cases j <;> norm_num
  have hreg1 : IsRegularAdaLasso X y 1 (wFun y) := by
    rw [isRegularAdaLasso_iff]; intro j hj
    rw [← adaLassoAdaptiveEst_apply, hEst1] at hj
    have hj1 : j = 1 := by fin_cases j <;> simp at hj ⊢
    subst hj1
    have hmul : (Xᵀ *ᵥ (y - adaLassoFitted X y 1 (wFun y))) 1 = 2 / 5 := by
      rw [adaLassoFitted_def, ← adaLassoAdaptiveEst_apply, hEst1]
      simp [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
    rw [hmul, hw_y1]; norm_num
  have hEst4 : adaLassoAdaptiveEst X wFun 4 y = 0 := by
    rw [hEst (by norm_num)]; simp only [β_cand]; norm_num
  have hA4 : adaLassoActiveSet (adaLassoAdaptiveEst X wFun 4 y) = ∅ := by
    rw [hEst4]; ext j; simp [mem_adaLassoActiveSet_iff]
  have hreg4 : IsRegularAdaLasso X y 4 (wFun y) := by
    rw [isRegularAdaLasso_iff]; intro j _
    have hfit0 : adaLassoFitted X y 4 (wFun y) = 0 := by
      rw [adaLassoFitted_def, ← adaLassoAdaptiveEst_apply, hEst4, Matrix.mulVec_zero]
    rw [hfit0, sub_zero, hw_y]; fin_cases j
    · change |(Xᵀ *ᵥ y) 0| < 4 * 1
      simp [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
    · change |(Xᵀ *ᵥ y) 1| < 4 * (1 / 2)
      simp [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hsign1 : ∀ j : Fin 2, 0 ≤ Real.sign (adaLassoAdaptiveEst X wFun 1 y j) *
      Real.sign (βLS j) := fun j ↦ by
    rw [hEst1, hβLS]; fin_cases j <;> simp
  have hslope1 : adaLassoSlope X wDeriv (adaLassoActiveSet (adaLassoAdaptiveEst X wFun 1 y))
      (adaLassoAdaptiveEst X wFun 1 y) βLS = 0 := by
    rw [adaLassoSlope_apply, hA1]
    simp [hβLS0]
  have hdof1 : adaLassoDofEst X wMag wDeriv 1 y =
      ((adaLassoActiveSet (adaLassoAdaptiveEst X wFun 1 y)).card : ℝ) := by
    rw [adaLassoDofEst_apply, hA1]
    change ({0} : Finset (Fin 2)).card - 1 * ∑ j : ({0} : Finset (Fin 2)), Real.sign _ *
      Real.sign (βLS j.1) * _ * _ = ({0} : Finset (Fin 2)).card
    simp [hβLS0]
  have hslope4 : adaLassoSlope X wDeriv (adaLassoActiveSet (adaLassoAdaptiveEst X wFun 4 y))
      (adaLassoAdaptiveEst X wFun 4 y) βLS = 0 := by
    rw [adaLassoSlope_apply, hA4]; simp
  exact ⟨hX, hw_anti, hw_deriv, hβLS, hanti, hreg1, hreg4, by rw [hA1]; exact ⟨0, by simp⟩,
    by rw [hA1, hA4]; decide, hsign1, hslope1, hdof1, hslope4.trans hslope1.symm⟩

/-- **Corollary 3 Non-Nested Active-Set Counterexample**: on `n = 6`, `p = 5` (`n > p`),
full-column-rank `X`, `y = ![5, 4, 4, -2, 4, 0]`, and reciprocal weights `w_j(r) = 1 / r`
(`β̂^{LS} = ![1, 1, 1, 1/2, 1]`), all six regular open intervals `(0, 8)`, `(8, 12)`, `(12, 16)`,
`(16, 160 / 9)`, `(160 / 9, 21)`, and `(21, ∞)` have strictly decreasing active-set sizes
`5 > 4 > 3 > 2 > 1 > 0` with `0 ≤ sgn(β̂_j) sgn(β̂_j^{LS})` for all `γ ≥ 0`. Yet at the knot
`γ = 16` (`|A(16)| = 1`), the active set swaps `{0, 1, 2}` (`γ = 14`, `adaLassoSlope = 3 / 16`)
for the non-nested set `{0, 3}` (`γ = 17`, `adaLassoSlope = 45 / 64 > 3 / 16`). -/
theorem coro3_non_nested_interval_counterexample :
    let X : Matrix (Fin 6) (Fin 5) ℝ :=
      !![4, 0, 0, 10, -4; 0, 4, 0, 0, 0; 0, 0, 4, 0, 0; 0, 0, 0, 4, -4; 0, 0, 0, 0, 4;
        0, 0, 0, 0, 0]
    let y : Fin 6 → ℝ := ![5, 4, 4, -2, 4, 0]
    let wMag : Fin 5 → ℝ → ℝ := fun _ r ↦ 1 / r
    let wDeriv : Fin 5 → ℝ → ℝ := fun _ r ↦ -1 / r ^ 2
    let wFun : (Fin 6 → ℝ) → Fin 5 → ℝ := fun z j ↦ wMag j |multipleOlsEstimate X z j|
    let βhat : ℝ → Fin 5 → ℝ := fun γ ↦ adaLassoAdaptiveEst X wFun γ y
    let A : ℝ → Finset (Fin 5) := fun γ ↦ adaLassoActiveSet (βhat γ)
    let βLS := multipleOlsEstimate X y
    Function.Injective X.mulVec ∧ βLS = ![1, 1, 1, 1 / 2, 1] ∧
      (∀ γ ≥ 0, ∀ j : Fin 5, 0 ≤ Real.sign (βhat γ j) * Real.sign (βLS j)) ∧
      (∀ γ ∈ Set.Ioo (0 : ℝ) 8, IsRegularAdaLasso X y γ (wFun y) ∧
        A γ = {0, 1, 2, 3, 4} ∧ (A γ).card = 5) ∧
      (∀ γ ∈ Set.Ioo (8 : ℝ) 12, IsRegularAdaLasso X y γ (wFun y) ∧
        A γ = {0, 1, 2, 4} ∧ (A γ).card = 4) ∧
      (∀ γ ∈ Set.Ioo (12 : ℝ) 16, IsRegularAdaLasso X y γ (wFun y) ∧
        A γ = {0, 1, 2} ∧ (A γ).card = 3) ∧
      (A 16 = {0} ∧ (A 16).card = 1) ∧
      (∀ γ ∈ Set.Ioo (16 : ℝ) (160 / 9), IsRegularAdaLasso X y γ (wFun y) ∧
        A γ = {0, 3} ∧ (A γ).card = 2) ∧
      (∀ γ ∈ Set.Ioo (160 / 9 : ℝ) 21, IsRegularAdaLasso X y γ (wFun y) ∧
        A γ = {3} ∧ (A γ).card = 1) ∧
      (∀ γ ∈ Set.Ioi (21 : ℝ), IsRegularAdaLasso X y γ (wFun y) ∧
        A γ = ∅ ∧ (A γ).card = 0) ∧
      ¬ (A 17 ⊆ A 14) ∧ adaLassoSlope X wDeriv (A 14) (βhat 14) βLS = 3 / 16 ∧
      adaLassoSlope X wDeriv (A 17) (βhat 17) βLS = 45 / 64 ∧
      adaLassoSlope X wDeriv (A 14) (βhat 14) βLS <
        adaLassoSlope X wDeriv (A 17) (βhat 17) βLS := by
  intro X y wMag wDeriv wFun βhat A βLS
  have hX_eq : X = coro3X := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hy_eq : y = coro3Y := rfl
  have hX_mul : ∀ u : Fin 5 → ℝ, X *ᵥ u = coro3X *ᵥ u := fun u ↦ by rw [hX_eq]
  have hXt_mul : ∀ r : Fin 6 → ℝ, Xᵀ *ᵥ r = coro3Xᵀ *ᵥ r := fun r ↦ by rw [hX_eq]
  have hX : Function.Injective X.mulVec := hX_eq ▸ coro3X_injective
  have hβLS : βLS = ![1, 1, 1, 1 / 2, 1] := by dsimp [βLS]; rw [hX_eq, hy_eq]; exact coro3_ols
  have hw_y : wFun y = coro3W := by
    ext j; change wMag j |βLS j| = _; rw [hβLS]; fin_cases j <;> norm_num [wMag, coro3W]
  have hEst : ∀ {γ : ℝ}, 0 ≤ γ → βhat γ = coro3BetaCand γ := fun {γ} hγ ↦ by
    dsimp only [βhat]; rw [adaLassoAdaptiveEst_apply, hw_y, hX_eq, hy_eq]
    exact coro3_adaLassoEst hγ
  have hsign_all : ∀ γ ≥ 0, ∀ j : Fin 5, 0 ≤ Real.sign (βhat γ j) * Real.sign (βLS j) := by
    intro γ hγ j; rw [hEst hγ, hβLS]
    have hnn_β : 0 ≤ coro3BetaCand γ j := coro3BetaCand_nonneg j
    have hpos_LS : 0 < (![1, 1, 1, 1 / 2, 1] : Fin 5 → ℝ) j := by fin_cases j <;> norm_num
    rw [Real.sign_of_pos hpos_LS, mul_one]
    by_cases h0 : coro3BetaCand γ j = 0
    · simp [h0]
    · rw [Real.sign_of_pos (lt_of_le_of_ne hnn_β (Ne.symm h0))]; exact zero_le_one
  have hint1 : ∀ γ ∈ Set.Ioo (0 : ℝ) 8, IsRegularAdaLasso X y γ (wFun y) ∧
      A γ = {0, 1, 2, 3, 4} ∧ (A γ).card = 5 := fun γ ⟨hγ0, hγ8⟩ ↦ by
    have hb := coro3BetaCand_of_1 hγ8
    have hA : A γ = {0, 1, 2, 3, 4} := by
      ext j; simp only [A, hEst hγ0.le, hb, mem_adaLassoActiveSet_iff, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases j <;> simp <;> linarith
    have hreg : IsRegularAdaLasso X y γ (wFun y) := by
      rw [isRegularAdaLasso_iff]; intro j hj
      rw [← adaLassoAdaptiveEst_apply] at hj
      have hmem : j ∈ A γ := by rw [hA]; fin_cases j <;> simp
      exact absurd hj (mem_adaLassoActiveSet_iff.mp hmem)
    exact ⟨hreg, hA, by rw [hA]; decide⟩
  have hint2 : ∀ γ ∈ Set.Ioo (8 : ℝ) 12, IsRegularAdaLasso X y γ (wFun y) ∧
      A γ = {0, 1, 2, 4} ∧ (A γ).card = 4 := fun γ ⟨hγ8, hγ12⟩ ↦ by
    have hb := coro3BetaCand_of_2 (by linarith) hγ12
    have hA : A γ = {0, 1, 2, 4} := by
      ext j; simp only [A, hEst (by linarith), hb, mem_adaLassoActiveSet_iff, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases j <;> simp <;> linarith
    have hreg : IsRegularAdaLasso X y γ (wFun y) := by
      rw [isRegularAdaLasso_iff]; intro j hj
      rw [← adaLassoAdaptiveEst_apply] at hj
      have hnot : j ∉ A γ := fun hmem ↦ (mem_adaLassoActiveSet_iff.mp hmem) hj
      rw [hA] at hnot
      have hj3 : j = 3 := by fin_cases j <;> simp at hnot ⊢
      subst hj3
      rw [adaLassoFitted_def, ← adaLassoAdaptiveEst_apply, show adaLassoAdaptiveEst X wFun γ y =
        coro3BetaCand γ from hEst (by linarith), hb]
      have hres3 : (Xᵀ *ᵥ (y - X *ᵥ ![2 - γ / 8, 1 - γ / 16, 1 - γ / 16, 0, (12 - γ) / 16])) 3 =
          4 + 3 * γ / 2 := by
        rw [hX_mul, hXt_mul, coro3X_mulVec, coro3X_transpose_mulVec]; simp [y]; ring
      rw [hres3, hw_y]; simp [coro3W, abs_of_nonneg (by linarith : 0 ≤ 4 + 3 * γ / 2)]; linarith
    exact ⟨hreg, hA, by rw [hA]; decide⟩
  have hint3 : ∀ γ ∈ Set.Ioo (12 : ℝ) 16, IsRegularAdaLasso X y γ (wFun y) ∧
      A γ = {0, 1, 2} ∧ (A γ).card = 3 := fun γ ⟨hγ12, hγ16⟩ ↦ by
    have hb := coro3BetaCand_of_3 (by linarith) (by linarith) hγ16
    have hA : A γ = {0, 1, 2} := by
      ext j; simp only [A, hEst (by linarith), hb, mem_adaLassoActiveSet_iff, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases j <;> simp <;> linarith
    have hreg : IsRegularAdaLasso X y γ (wFun y) := by
      rw [isRegularAdaLasso_iff]; intro j hj
      rw [← adaLassoAdaptiveEst_apply] at hj
      have hnot : j ∉ A γ := fun hmem ↦ (mem_adaLassoActiveSet_iff.mp hmem) hj
      rw [hA] at hnot
      rw [adaLassoFitted_def, ← adaLassoAdaptiveEst_apply, show adaLassoAdaptiveEst X wFun γ y =
        coro3BetaCand γ from hEst (by linarith), hb]
      have hres : Xᵀ *ᵥ (y - X *ᵥ ![(20 - γ) / 16, 1 - γ / 16, 1 - γ / 16, 0, 0]) =
          ![γ, γ, γ, 5 * γ / 2 - 8, 24 - γ] := by
        rw [hX_mul, hXt_mul, coro3X_mulVec, coro3X_transpose_mulVec]
        ext k; fin_cases k <;> (simp [y]; ring)
      fin_cases j
      · exact absurd (by decide : (0 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5))) hnot
      · exact absurd (by decide : (1 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5))) hnot
      · exact absurd (by decide : (2 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5))) hnot
      · rw [hres, hw_y]; change |5 * γ / 2 - 8| < γ * 2
        rw [abs_of_nonneg (by linarith : 0 ≤ 5 * γ / 2 - 8)]; linarith
      · rw [hres, hw_y]; change |24 - γ| < γ * 1
        rw [abs_of_nonneg (by linarith : 0 ≤ 24 - γ)]; linarith
    exact ⟨hreg, hA, by rw [hA]; decide⟩
  have hknot16 : A 16 = {0} ∧ (A 16).card = 1 := by
    have hb16 : coro3BetaCand 16 = ![1 / 4, 0, 0, 0, 0] := by
      rw [coro3BetaCand_of_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      ext j; fin_cases j <;> norm_num
    have hA : A 16 = {0} := by
      ext j; simp only [A, hEst (γ := 16) (by norm_num), hb16, mem_adaLassoActiveSet_iff,
        Finset.mem_singleton]
      fin_cases j <;> norm_num
    exact ⟨hA, by rw [hA]; decide⟩
  have hint4 : ∀ γ ∈ Set.Ioo (16 : ℝ) (160 / 9), IsRegularAdaLasso X y γ (wFun y) ∧
      A γ = {0, 3} ∧ (A γ).card = 2 := fun γ ⟨hγ16, hγ160⟩ ↦ by
    have hb := coro3BetaCand_of_4 (by linarith) (by linarith) (by linarith) hγ160
    have hA : A γ = {0, 3} := by
      ext j; simp only [A, hEst (by linarith), hb, mem_adaLassoActiveSet_iff, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases j <;> simp <;> linarith
    have hreg : IsRegularAdaLasso X y γ (wFun y) := by
      rw [isRegularAdaLasso_iff]; intro j hj
      rw [← adaLassoAdaptiveEst_apply] at hj
      have hnot : j ∉ A γ := fun hmem ↦ (mem_adaLassoActiveSet_iff.mp hmem) hj
      rw [hA] at hnot
      rw [adaLassoFitted_def, ← adaLassoAdaptiveEst_apply, show adaLassoAdaptiveEst X wFun γ y =
        coro3BetaCand γ from hEst (by linarith), hb]
      have hres : Xᵀ *ᵥ (y - X *ᵥ ![(160 - 9 * γ) / 64, 0, 0, (γ - 16) / 32, 0]) =
          ![γ, 16, 16, 2 * γ, 16 - γ / 2] := by
        rw [hX_mul, hXt_mul, coro3X_mulVec, coro3X_transpose_mulVec]
        ext k; fin_cases k <;> (simp [y]; ring)
      fin_cases j
      · exact absurd (by decide : (0 : Fin 5) ∈ ({0, 3} : Finset (Fin 5))) hnot
      · rw [hres, hw_y]; change |(16 : ℝ)| < γ * 1; norm_num; linarith
      · rw [hres, hw_y]; change |(16 : ℝ)| < γ * 1; norm_num; linarith
      · exact absurd (by decide : (3 : Fin 5) ∈ ({0, 3} : Finset (Fin 5))) hnot
      · rw [hres, hw_y]; change |16 - γ / 2| < γ * 1
        rw [abs_of_nonneg (by linarith : 0 ≤ 16 - γ / 2)]; linarith
    exact ⟨hreg, hA, by rw [hA]; decide⟩
  have hint5 : ∀ γ ∈ Set.Ioo (160 / 9 : ℝ) 21, IsRegularAdaLasso X y γ (wFun y) ∧
      A γ = {3} ∧ (A γ).card = 1 := fun γ ⟨hγ160, hγ21⟩ ↦ by
    have hb := coro3BetaCand_of_5 (by linarith) (by linarith) (by linarith) (by linarith) hγ21
    have hA : A γ = {3} := by
      ext j; simp only [A, hEst (by linarith), hb, mem_adaLassoActiveSet_iff, Finset.mem_singleton]
      fin_cases j <;> simp; linarith
    have hreg : IsRegularAdaLasso X y γ (wFun y) := by
      rw [isRegularAdaLasso_iff]; intro j hj
      rw [← adaLassoAdaptiveEst_apply] at hj
      have hnot : j ∉ A γ := fun hmem ↦ (mem_adaLassoActiveSet_iff.mp hmem) hj
      rw [hA] at hnot
      rw [adaLassoFitted_def, ← adaLassoAdaptiveEst_apply, show adaLassoAdaptiveEst X wFun γ y =
        coro3BetaCand γ from hEst (by linarith), hb]
      have hres : Xᵀ *ᵥ (y - X *ᵥ ![0, 0, 0, (21 - γ) / 58, 0]) =
          ![(160 + 20 * γ) / 29, 16, 16, 2 * γ, (704 - 28 * γ) / 29] := by
        rw [hX_mul, hXt_mul, coro3X_mulVec, coro3X_transpose_mulVec]
        ext k; fin_cases k <;> (simp [y]; ring)
      fin_cases j
      · rw [hres, hw_y]; change |(160 + 20 * γ) / 29| < γ * 1
        rw [abs_of_nonneg (by linarith : 0 ≤ (160 + 20 * γ) / 29)]; linarith
      · rw [hres, hw_y]; change |(16 : ℝ)| < γ * 1; norm_num; linarith
      · rw [hres, hw_y]; change |(16 : ℝ)| < γ * 1; norm_num; linarith
      · exact absurd (by decide : (3 : Fin 5) ∈ ({3} : Finset (Fin 5))) hnot
      · rw [hres, hw_y]; change |(704 - 28 * γ) / 29| < γ * 1
        rw [abs_of_nonneg (by linarith : 0 ≤ (704 - 28 * γ) / 29)]; linarith
    exact ⟨hreg, hA, by rw [hA]; decide⟩
  have hint6 : ∀ γ ∈ Set.Ioi (21 : ℝ), IsRegularAdaLasso X y γ (wFun y) ∧
      A γ = ∅ ∧ (A γ).card = 0 := fun γ (hγ21 : 21 < γ) ↦ by
    have hb := coro3BetaCand_of_6 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
    have hA : A γ = ∅ := by
      ext j; simp [A, hEst (by linarith), hb, mem_adaLassoActiveSet_iff]
    have hreg : IsRegularAdaLasso X y γ (wFun y) := by
      rw [isRegularAdaLasso_iff]; intro j _
      have hfit0 : adaLassoFitted X y γ (wFun y) = 0 := by
        rw [adaLassoFitted_def, ← adaLassoAdaptiveEst_apply,
          show adaLassoAdaptiveEst X wFun γ y = coro3BetaCand γ from hEst (by linarith), hb,
          Matrix.mulVec_zero]
      rw [hfit0, sub_zero, hXt_mul, coro3X_transpose_mulVec, hw_y]
      fin_cases j <;> (simp [y, coro3W]; norm_num; linarith)
    exact ⟨hreg, hA, by rw [hA]; decide⟩
  have hA14 : A 14 = {0, 1, 2} := (hint3 14 ⟨by norm_num, by norm_num⟩).2.1
  have hA17 : A 17 = {0, 3} := (hint4 17 ⟨by norm_num, by norm_num⟩).2.1
  have hnot_sub : ¬ (A 17 ⊆ A 14) := fun h ↦ by
    have h3 : (3 : Fin 5) ∈ A 14 := h (by rw [hA17]; simp)
    rw [hA14] at h3; revert h3; decide
  have hslope14 : adaLassoSlope X wDeriv (A 14) (βhat 14) βLS = 3 / 16 := by
    rw [hA14, hX_eq, hβLS, hEst (by norm_num)]; exact coro3_slope14
  have hslope17 : adaLassoSlope X wDeriv (A 17) (βhat 17) βLS = 45 / 64 := by
    rw [hA17, hX_eq, hβLS, hEst (by norm_num)]; exact coro3_slope17
  exact ⟨hX, hβLS, hsign_all, hint1, hint2, hint3, hknot16, hint4, hint5, hint6, hnot_sub,
    hslope14, hslope17, by linarith⟩

end Counterexamples

end Papers.arxiv_2511_21595
