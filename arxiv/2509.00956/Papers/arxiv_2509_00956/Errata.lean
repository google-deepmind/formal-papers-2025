module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Cescon, Andrea Martin, Giancarlo
   Ferrari-Trecate, "On the Global Optimality of Linear Policies for Sinkhorn Distributionally
   Robust Linear Quadratic Control", arXiv:2509.00956 (v1), https://arxiv.org/abs/2509.00956.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2509_00956.GelbrichAmbiguity
public import Papers.arxiv_2509_00956.GelbrichGeometry

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt

/-!
# Formalization Notes and Explicit Counterexamples for arXiv:2509.00956v1

This module formalizes explicit counterexamples to claims in `arXiv:2509.00956v1` and documents
their repaired versions established in `GelbrichAmbiguity.lean` and `GelbrichGeometry.lean`:

1. **Minimum ambiguity radius (Eq. (3))**: The source preprint states that
   the smallest radius for which the zero-mean Sinkhorn ambiguity set is nonempty is
   `claimedMinRadius S S₁ ε` (corresponding to evaluating at `S₁ + (ε / 2) • 1`).
   * At `d = 1`, `S = 1`, `S₁ = 1`, `ε = 2`, we have `claimedMinRadius S S₁ ε = 1`, whereas the
     exact minimum discrepancy `trueMinRadius S S₁ ε = 1 / 2 + Real.log 2 > 1`, so both
     `sinkhornAmbiguitySet S S₁ ε 1` and `gelbrichMatrixSet S S₁ ε 1` are empty
     (`claimedMinRadius_counterexample`).
   * Conversely, at `d = 1`, `S = 1`, `S₁ = 4 • 1`, `ε = 2`, we have
     `trueMinRadius S S₁ ε = 2 + Real.log 2 < 3 < 4 = claimedMinRadius S S₁ ε`, so
     `sinkhornAmbiguitySet S S₁ ε 3` is nonempty even though `3 < claimedMinRadius S S₁ ε`
     (`claimedMinRadius_not_tight_above`).
   * The exact nonemptiness threshold for `0 ≤ ε` and `0 ≤ ρ` is `trueMinRadius S S₁ ε`, proved in
     `Papers.«arxiv-2509.00956».sinkhornAmbiguitySet_nonempty_iff` and
     `Papers.«arxiv-2509.00956».gelbrichMatrixSet_nonempty_iff`.

2. **Compactness of the Gelbrich covariance set at `ε = 0` (Lemma 1)**: The
   source preprint states that `gelbrichMatrixSet S S₁ ε ρ` is compact for all `ε ≥ 0`. While
   convexity holds for all `ε ≥ 0` (`Papers.«arxiv-2509.00956».convex_gelbrichMatrixSet`),
   compactness fails at `ε = 0`: at `d = 1`, `S = 1`, `S₁ = 1`, `ε = 0`, `ρ = 1`, every scalar
   matrix `c • 1` with `c ∈ (0, 1]` lies in `gelbrichMatrixSet 1 1 0 1`, so `0` lies in its
   closure without being positive definite (`gelbrichMatrixSet_not_compact_at_zero`). For
   strictly positive regularization `0 < ε`, compactness holds by
   `Papers.«arxiv-2509.00956».isCompact_gelbrichMatrixSet`.

3. **Conic reformulation of Gelbrich constraints (Proposition 5)**: The
   appendix reformulation of the Gelbrich divergence constraints omits a positive-definiteness
   requirement and uses the wrong state dimension in the measurement-noise block:
   * **Missing `E - (ε / 4) I ≻ 0` constraint**: Proposition 5 imposes only `E ⪰ 0` and the
     Schur LMI without requiring `E - (ε / 4) • 1 ≻ 0`. In dimension `n = 2` with `S = 1`,
     `S₁ = 1`, `ε = 4`, `ρ = 7 / 2`, `M = (1 / 16) • 1`, and `E = 0`, we have
     `(E - (ε / 4) • 1).det = (-1 : ℝ) ^ 2 = 1`, so all stated Proposition 5 matrix and scalar
     conditions hold even though `ρ < entropyRegGelbrich S S₁ M ε` and
     `M ∉ gelbrichMatrixSet S S₁ ε ρ` (`prop5_missing_posdef_counterexample`).
   * **Dimension mismatch `d` vs `p` in `V_t`**: Proposition 5 writes `d * log (ε / 2)` instead
     of `p * log (ε / 2)` in the measurement-noise constraint for `V_t ∈ ℝ^{p × p}`. At `d = 1`,
     `p = 2`, `ε = 4`, `Sv = 1`, `Vhat = 1`, `ρ = 7 / 2`, `gelbrichMatrixSet Sv Vhat ε ρ` is
     nonempty, yet no `V ≻ 0` and `E ⪰ 0` with `E - (ε / 4) • 1 ≻ 0` and the Schur LMI
     satisfies the `d`-dimensional scalar inequality (`prop5_dim_mismatch_counterexample`).

## Main declarations

* `Papers.«arxiv-2509.00956».claimedMinRadius` and
  `Papers.«arxiv-2509.00956».claimedMinRadius_def`: the minimum radius formula claimed in the
  source preprint.
* `Papers.«arxiv-2509.00956».claimedMinRadius_counterexample`: `d = 1` counterexample showing
  emptiness of `sinkhornAmbiguitySet` and `gelbrichMatrixSet` at `ρ = claimedMinRadius S S₁ ε`.
* `Papers.«arxiv-2509.00956».claimedMinRadius_not_tight_above`: `d = 1` counterexample showing
  nonemptiness strictly below `claimedMinRadius S S₁ ε`.
* `Papers.«arxiv-2509.00956».gelbrichMatrixSet_not_compact_at_zero`: `d = 1` counterexample
  showing non-compactness of `gelbrichMatrixSet S S₁ 0 1`.
* `Papers.«arxiv-2509.00956».prop5_missing_posdef_counterexample`: `n = 2` counterexample showing
  the necessity of `E - (ε / 4) • 1 ≻ 0` in Proposition 5.
* `Papers.«arxiv-2509.00956».prop5_dim_mismatch_counterexample`: `d = 1`, `p = 2` counterexample
  showing infeasibility of the measurement-noise constraint in Proposition 5 when `d` appears in
  place of `p`.

## Source correspondence

* Eq. (3): `claimedMinRadius`, `claimedMinRadius_def`,
  `claimedMinRadius_counterexample`, `claimedMinRadius_not_tight_above` (repaired in
  `GelbrichAmbiguity.lean` via `trueMinRadius` and `sinkhornAmbiguitySet_nonempty_iff`).
* Lemma 1: `gelbrichMatrixSet_not_compact_at_zero` (repaired in
  `GelbrichGeometry.lean` for `0 < ε` via `isCompact_gelbrichMatrixSet`).
* Proposition 5: `prop5_missing_posdef_counterexample`,
  `prop5_dim_mismatch_counterexample`.
-/

public section

namespace Papers.arxiv_2509_00956

noncomputable section

open Matrix Real Filter Topology
open scoped MatrixOrder ContinuousFunctionalCalculus

section MinimumRadiusCounterexamples

variable {d : ℕ}

/-- The minimum ambiguity radius formula claimed in the source preprint:
`(ε / 2) * (Tr(S⁻¹ (S₁ + (ε / 2) I)) - d + log |S| - d log(ε / 2))`. -/
def claimedMinRadius (S S₁ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) : ℝ :=
  (ε / 2) * ((S⁻¹ * (S₁ + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).trace - d +
    Real.log S.det - d * Real.log (ε / 2))

/-- Definitional unfolding of `claimedMinRadius`. -/
theorem claimedMinRadius_def (S S₁ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    claimedMinRadius S S₁ ε =
      (ε / 2) * ((S⁻¹ * (S₁ + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).trace - d +
        Real.log S.det - d * Real.log (ε / 2)) := by
  rw [claimedMinRadius]

private lemma inv_smul_one_fin_one (a : ℝ) (ha : a ≠ 0) :
    (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = a⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ha, one_smul]

/-- Evaluation of `claimedMinRadius` at `d = 1`, `S = 1`, `S₁ = 1`, `ε = 2`. -/
theorem claimedMinRadius_one_one_two :
    claimedMinRadius (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 2 = 1 := by
  rw [claimedMinRadius_def]
  have htr : ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *
      (1 + (2 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).trace = 2 := by
    have hsum : (1 : Matrix (Fin 1) (Fin 1) ℝ) + (2 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i
      fin_cases j
      simp
      norm_num
    rw [inv_one, Matrix.one_mul, hsum, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one]
  rw [htr, Matrix.det_one, Real.log_one]
  norm_num

/-- Evaluation of `trueMinRadius` at `d = 1`, `S = 1`, `S₁ = 1`, `ε = 2`. -/
theorem trueMinRadius_one_one_two :
    trueMinRadius (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 2 = 1 / 2 + Real.log 2 := by
  rw [trueMinRadius_def]
  have hsum : (1 : Matrix (Fin 1) (Fin 1) ℝ) + (2 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
    norm_num
  have hinv : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    inv_smul_one_fin_one 2 two_ne_zero
  have htr : (((2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
      (1 : Matrix (Fin 1) (Fin 1) ℝ)).trace = 1 / 2 := by
    rw [Matrix.mul_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one,
      smul_eq_mul, mul_one, one_div]
  have hdet : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = 2 := by
    rw [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]
  rw [hsum, hinv, htr, hdet]
  norm_num

/-- Explicit `d = 1` counterexample showing that at `S = 1`, `S₁ = 1`, `ε = 2`, the claimed
minimum radius equals `1` while `trueMinRadius S S₁ ε = 1 / 2 + log 2 > 1`, rendering both
`sinkhornAmbiguitySet` and `gelbrichMatrixSet` empty at `ρ = claimedMinRadius S S₁ ε`. -/
theorem claimedMinRadius_counterexample :
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ε : ℝ := 2
    let ρ : ℝ := claimedMinRadius S S₁ ε
    S.PosDef ∧ S₁.PosDef ∧ 0 < ε ∧ 0 ≤ ρ ∧
      claimedMinRadius S S₁ ε < trueMinRadius S S₁ ε ∧
      sinkhornAmbiguitySet S S₁ ε ρ = ∅ ∧
      gelbrichMatrixSet S S₁ ε ρ = ∅ := by
  intro S S₁ ε ρ
  have hS : S.PosDef := Matrix.PosDef.one
  have hS₁ : S₁.PosDef := Matrix.PosDef.one
  have hε : 0 < ε := two_pos
  have hclaim : claimedMinRadius S S₁ ε = 1 := claimedMinRadius_one_one_two
  have htrue : trueMinRadius S S₁ ε = 1 / 2 + Real.log 2 := trueMinRadius_one_one_two
  have hρ : 0 ≤ ρ := by
    dsimp only [ρ]
    rw [hclaim]
    exact zero_le_one
  have hlog : 1 / 2 < Real.log 2 := by
    have hexp1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have hexp2 : Real.exp (2 * Real.log 2) = 4 := by
      rw [two_mul, Real.exp_add, Real.exp_log two_pos]
      norm_num
    rw [← hexp2] at hexp1
    linarith [Real.exp_lt_exp.mp hexp1]
  have hlt : claimedMinRadius S S₁ ε < trueMinRadius S S₁ ε := by
    rw [hclaim, htrue]
    linarith
  have hsink_empty : sinkhornAmbiguitySet S S₁ ε ρ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro Q hQ
    have hne : (sinkhornAmbiguitySet S S₁ ε ρ).Nonempty := ⟨Q, hQ⟩
    have hle := (sinkhornAmbiguitySet_nonempty_iff hS hS₁ hε.le hρ).mp hne
    have hρ1 : ρ = claimedMinRadius S S₁ ε := rfl
    linarith
  have hgelb_empty : gelbrichMatrixSet S S₁ ε ρ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro M hM
    have hne : (gelbrichMatrixSet S S₁ ε ρ).Nonempty := ⟨M, hM⟩
    have hle := (gelbrichMatrixSet_nonempty_iff hS hS₁ hε.le ρ).mp hne
    have hρ1 : ρ = claimedMinRadius S S₁ ε := rfl
    linarith
  exact ⟨hS, hS₁, hε, hρ, hlt, hsink_empty, hgelb_empty⟩

/-- Explicit `d = 1` counterexample showing that `claimedMinRadius` is also not tight from above:
at `S = 1`, `S₁ = 4 • 1`, `ε = 2`, `ρ = 3`, we have
`trueMinRadius S S₁ ε = 2 + log 2 ≤ 3 < 4 = claimedMinRadius S S₁ ε`, and `sinkhornAmbiguitySet`
is nonempty at radius `ρ = 3`. -/
theorem claimedMinRadius_not_tight_above :
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • 1
    let ε : ℝ := 2
    let ρ : ℝ := 3
    S.PosDef ∧ S₁.PosDef ∧ 0 < ε ∧ 0 ≤ ρ ∧
      trueMinRadius S S₁ ε ≤ ρ ∧
      ρ < claimedMinRadius S S₁ ε ∧
      (sinkhornAmbiguitySet S S₁ ε ρ).Nonempty := by
  intro S S₁ ε ρ
  have hS : S.PosDef := Matrix.PosDef.one
  have hS₁ : S₁.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hε : 0 < ε := two_pos
  have hρ : 0 ≤ ρ := by norm_num
  have hclaim : claimedMinRadius S S₁ ε = 4 := by
    rw [claimedMinRadius_def]
    have hsum : S₁ + (2 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i
      fin_cases j
      simp [S₁]
      norm_num
    have htr : (S⁻¹ * (S₁ + (2 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).trace = 5 := by
      rw [show S = 1 from rfl, inv_one, Matrix.one_mul, hsum, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one]
    rw [htr, show S = 1 from rfl, Matrix.det_one, Real.log_one]
    norm_num
  have htrue : trueMinRadius S S₁ ε = 2 + Real.log 2 := by
    rw [trueMinRadius_def]
    have hsum : S + (2 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i
      fin_cases j
      simp [S]
      norm_num
    have hinv : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
        (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
      inv_smul_one_fin_one 2 two_ne_zero
    have htr : (((2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * S₁).trace = 2 := by
      rw [show S₁ = (4 : ℝ) • 1 from rfl, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        smul_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one,
        smul_eq_mul]
      norm_num
    have hdet : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = 2 := by
      rw [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]
    rw [hsum, hinv, htr, hdet]
    norm_num
  have hlog : Real.log 2 < 1 := by
    have hexp : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [← Real.exp_log two_pos] at hexp
    exact Real.exp_lt_exp.mp hexp
  have htrue_le : trueMinRadius S S₁ ε ≤ ρ := by
    rw [htrue]
    dsimp only [ρ]
    linarith
  have hlt_claim : ρ < claimedMinRadius S S₁ ε := by
    rw [hclaim]
    dsimp only [ρ]
    norm_num
  have hne : (sinkhornAmbiguitySet S S₁ ε ρ).Nonempty :=
    (sinkhornAmbiguitySet_nonempty_iff hS hS₁ hε.le hρ).mpr htrue_le
  exact ⟨hS, hS₁, hε, hρ, htrue_le, hlt_claim, hne⟩

end MinimumRadiusCounterexamples

section ZeroRegularizationCompactnessCounterexample

/-- Closed-form evaluation of `entropyRegGelbrich 1 1 (c • 1) 0 = (1 - Real.sqrt c) ^ 2` for
`0 ≤ c` in dimension `d = 1`. -/
theorem entropyRegGelbrich_one_one_smul_zero {c : ℝ} (hc : 0 ≤ c) :
    entropyRegGelbrich (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (c • 1) 0 = (1 - Real.sqrt c) ^ 2 := by
  rw [entropyRegGelbrich_zero]
  have h1 : CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by simp
  let E : Matrix (Fin 1) (Fin 1) ℝ := Real.sqrt c • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hEpsd : E.PosSemidef := Matrix.PosSemidef.one.smul (Real.sqrt_nonneg c)
  have hEE : E * E = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp only [E, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      Real.mul_self_sqrt hc]
  have hsqrtc : CFC.sqrt (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = E := by
    rw [← hEE]
    exact CFC.sqrt_mul_self E hEpsd.nonneg
  rw [h1, Matrix.one_mul, Matrix.mul_one, hsqrtc]
  simp only [E, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one,
    smul_eq_mul, mul_one]
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
  nlinarith

/-- Every scalar matrix `c • 1` with `c ∈ (0, 1]` belongs to `gelbrichMatrixSet 1 1 0 1` in
dimension `d = 1`. -/
theorem smul_one_mem_gelbrichMatrixSet_zero {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∈
      gelbrichMatrixSet (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 := by
  rcases hc with ⟨hc_pos, hc_le⟩
  refine ⟨Matrix.PosDef.one.smul hc_pos, ?_⟩
  rw [entropyRegGelbrich_one_one_smul_zero hc_pos.le]
  have h0 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  have h1 : Real.sqrt c ≤ 1 := Real.sqrt_le_one.mpr hc_le
  nlinarith

/-- The zero matrix does not belong to `gelbrichMatrixSet S S₁ ε ρ` in dimension `d = 1`. -/
theorem zero_notMem_gelbrichMatrixSet (S S₁ : Matrix (Fin 1) (Fin 1) ℝ) (ε ρ : ℝ) :
    (0 : Matrix (Fin 1) (Fin 1) ℝ) ∉ gelbrichMatrixSet S S₁ ε ρ := by
  intro hmem
  have hpos : (0 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := hmem.1
  have hx : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hlt := hpos.dotProduct_mulVec_pos hx
  simp at hlt

/-- Explicit `d = 1` counterexample showing that compactness of `gelbrichMatrixSet S S₁ ε ρ` fails
at `ε = 0`: for `S = 1`, `S₁ = 1`, `ε = 0`, `ρ = 1`, all standing assumptions hold while
`0 ∈ closure (gelbrichMatrixSet S S₁ 0 1) \ gelbrichMatrixSet S S₁ 0 1`, so the set is not
closed in the Hausdorff space `Matrix (Fin 1) (Fin 1) ℝ` and hence not compact. -/
theorem gelbrichMatrixSet_not_compact_at_zero :
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ε : ℝ := 0
    let ρ : ℝ := 1
    S.PosDef ∧ S₁.PosDef ∧ 0 ≤ ε ∧ 0 ≤ ρ ∧
      ¬ IsCompact (gelbrichMatrixSet S S₁ ε ρ) := by
  intro S S₁ ε ρ
  have hS : S.PosDef := Matrix.PosDef.one
  have hS₁ : S₁.PosDef := Matrix.PosDef.one
  have hε : 0 ≤ ε := le_rfl
  have hρ : 0 ≤ ρ := zero_le_one
  refine ⟨hS, hS₁, hε, hρ, fun hcomp ↦ ?_⟩
  let u : ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
    fun n ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hu_mem : ∀ n : ℕ, u n ∈ gelbrichMatrixSet S S₁ ε ρ := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hc_pos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := one_div_pos.mpr hn_pos
    have hc_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) hn_pos.le
    exact smul_one_mem_gelbrichMatrixSet_zero ⟨hc_pos, hc_le⟩
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds (0 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    have ht : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [u] using ht.smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hzero_cl : (0 : Matrix (Fin 1) (Fin 1) ℝ) ∈ closure (gelbrichMatrixSet S S₁ ε ρ) :=
    mem_closure_of_tendsto hu_tendsto (Filter.Eventually.of_forall hu_mem)
  rw [hcomp.isClosed.closure_eq] at hzero_cl
  exact zero_notMem_gelbrichMatrixSet S S₁ ε ρ hzero_cl

end ZeroRegularizationCompactnessCounterexample

section PropositionFiveCounterexamples

private lemma trueMinRadius_one_one_four_finTwo :
    trueMinRadius (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 4 = (4 / 3 : ℝ) + 4 * Real.log (3 / 2) := by
  rw [trueMinRadius_def]
  have hsum : (1 : Matrix (Fin 2) (Fin 2) ℝ) + (4 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hinv : ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (3⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have htr : (((3⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 / 3 := by
    rw [Matrix.mul_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
  have hdet : ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 9 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num
  have hlog : Real.log (9 : ℝ) - 2 * Real.log 2 = 2 * Real.log (3 / 2) := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow,
      Real.log_div three_ne_zero two_ne_zero]
    push_cast
    ring
  rw [hsum, hinv, htr, hdet, show (4 / 2 : ℝ) = 2 by norm_num]
  push_cast
  linarith [hlog]

private lemma trueMinRadius_one_one_four_le_seven_halves :
    trueMinRadius (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 4 ≤ 7 / 2 := by
  rw [trueMinRadius_one_one_four_finTwo]
  have hlog : Real.log (3 / 2 : ℝ) ≤ 3 / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  linarith

private lemma gelbrichD_one_smul_sixteenth_four :
    gelbrichD (1 : Matrix (Fin 2) (Fin 2) ℝ) ((1 / 16 : ℝ) • 1) 4 =
      Real.sqrt (17 / 16) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [gelbrichD_def]
  have h1 : CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by simp
  have hsum : (1 : Matrix (Fin 2) (Fin 2) ℝ) * ((1 / 16 : ℝ) • 1) * 1 +
      ((4 : ℝ) ^ 2 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (17 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  let D : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt (17 / 16) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hDpsd : D.PosSemidef := Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)
  have hDD : D * D = (17 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [D, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 17 / 16)]
  rw [h1, hsum, ← hDD]
  exact CFC.sqrt_mul_self D hDpsd.nonneg

/-- Explicit `n = 2` counterexample showing that Proposition 5
requires the omitted strict positive-definiteness constraint `E - (ε / 4) • 1 ≻ 0`: at `S = 1`,
`S₁ = 1`, `ε = 4`, `ρ = 7 / 2`, `M = (1 / 16) • 1`, and `E = 0`, all stated standing assumptions,
positivity, Schur LMI, and scalar log-determinant inequalities hold while
`ρ < entropyRegGelbrich S S₁ M ε` and `M ∉ gelbrichMatrixSet S S₁ ε ρ`. -/
theorem prop5_missing_posdef_counterexample :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ε : ℝ := 4
    let ρ : ℝ := 7 / 2
    let M : Matrix (Fin 2) (Fin 2) ℝ := (1 / 16 : ℝ) • 1
    let E : Matrix (Fin 2) (Fin 2) ℝ := 0
    S.PosDef ∧ S₁.PosDef ∧ 0 < ε ∧ 0 ≤ ρ ∧
      trueMinRadius S S₁ ε ≤ ρ ∧
      (gelbrichMatrixSet S S₁ ε ρ).Nonempty ∧
      M.PosDef ∧ E.PosSemidef ∧
      (Matrix.fromBlocks
        (CFC.sqrt S₁ * M * CFC.sqrt S₁ +
          (ε ^ 2 / 16) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        E E 1).PosSemidef ∧
      (M - (2 : ℝ) • E + (ε / 2) • (S⁻¹ * M)).trace -
          (ε / 2) * Real.log (E - (ε / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≤
        ρ - S₁.trace + (ε / 2) * ((2 : ℝ) * Real.log (ε / 2) - Real.log (S₁ * S).det) ∧
      ρ < entropyRegGelbrich S S₁ M ε ∧
      M ∉ gelbrichMatrixSet S S₁ ε ρ := by
  intro S S₁ ε ρ M E
  have hS : S.PosDef := Matrix.PosDef.one
  have hS₁ : S₁.PosDef := Matrix.PosDef.one
  have hε : 0 < ε := by norm_num
  have hρ : 0 ≤ ρ := by norm_num
  have htrue_le : trueMinRadius S S₁ ε ≤ ρ := trueMinRadius_one_one_four_le_seven_halves
  have hne : (gelbrichMatrixSet S S₁ ε ρ).Nonempty :=
    (gelbrichMatrixSet_nonempty_iff hS hS₁ hε.le ρ).mpr htrue_le
  have hM : M.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hE : E.PosSemidef := Matrix.PosSemidef.zero
  have hblock :
      (Matrix.fromBlocks
        (CFC.sqrt S₁ * M * CFC.sqrt S₁ +
          (ε ^ 2 / 16) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        E E 1).PosSemidef := by
    have hAeq : CFC.sqrt S₁ * M * CFC.sqrt S₁ +
        (ε ^ 2 / 16) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (17 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have h1 : CFC.sqrt S₁ = 1 := by simp [S₁]
      rw [h1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, ε] <;> norm_num
    have hA : ((17 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (by norm_num)
    let _ : Invertible ((17 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := hA.isUnit.invertible
    rw [hAeq, show E = 0 from rfl]
    nth_rw 2 [← Matrix.conjTranspose_zero]
    rw [Matrix.PosDef.fromBlocks₁₁ _ _ hA]
    simpa using Matrix.PosSemidef.one
  have hineq :
      (M - (2 : ℝ) • E + (ε / 2) • (S⁻¹ * M)).trace -
          (ε / 2) * Real.log (E - (ε / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≤
        ρ - S₁.trace + (ε / 2) * ((2 : ℝ) * Real.log (ε / 2) - Real.log (S₁ * S).det) := by
    have hmat1 : M - (2 : ℝ) • E + (ε / 2) • (S⁻¹ * M) =
        (3 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, E, S, ε] <;> norm_num
    have htr1 : (M - (2 : ℝ) • E + (ε / 2) • (S⁻¹ * M)).trace = 3 / 8 := by
      rw [hmat1, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      norm_num
    have hmat2 : E - (ε / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E, ε]
    have hdet2 : (E - (ε / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 := by
      rw [hmat2, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
      norm_num
    have htrS1 : S₁.trace = 2 := by
      simp [S₁, Matrix.trace_one]
    have hdetS1S : (S₁ * S).det = 1 := by
      simp [S₁, S]
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    rw [htr1, hdet2, Real.log_one, htrS1, hdetS1S, Real.log_one]
    dsimp only [ε, ρ]
    linarith
  have hlt_gelb : ρ < entropyRegGelbrich S S₁ M ε := by
    rw [entropyRegGelbrich_def]
    have hD : gelbrichD S₁ M ε =
        Real.sqrt (17 / 16) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      gelbrichD_one_smul_sixteenth_four
    have hD_lo : 1 ≤ Real.sqrt (17 / 16) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hD_hi : Real.sqrt (17 / 16) ≤ 5 / 4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have htrS1 : S₁.trace = 2 := by simp [S₁, Matrix.trace_one]
    have htrM : M.trace = 1 / 8 := by
      simp [M, Matrix.trace_smul, Matrix.trace_one]
      norm_num
    have htrD : (gelbrichD S₁ M ε).trace = 2 * Real.sqrt (17 / 16) := by
      rw [hD, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      ring
    have htrSM : (S⁻¹ * M).trace = 1 / 8 := by
      simpa [S] using htrM
    have hdet_ratio : Real.log (S.det / M.det) = 8 * Real.log 2 := by
      have hdetM : M.det = (1 / 256 : ℝ) := by
        simp [M, Matrix.det_one]
        norm_num
      have hdetS : S.det = 1 := by simp [S]
      rw [hdetS, hdetM, show (1 : ℝ) / (1 / 256) = (2 : ℝ) ^ (8 : ℕ) by norm_num,
        Real.log_pow]
      norm_num
    have hlogD_nn : 0 ≤ Real.log ((2 / ε) ^ 2 *
        (gelbrichD S₁ M ε + (ε / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) := by
      refine Real.log_nonneg ?_
      have hsumD : gelbrichD S₁ M ε + (ε / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          (Real.sqrt (17 / 16) + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [hD, show (ε / 4 : ℝ) = 1 by dsimp only [ε]; norm_num, one_smul, add_smul, one_smul]
      have hdetD : (gelbrichD S₁ M ε + (ε / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
          (Real.sqrt (17 / 16) + 1) ^ 2 := by
        rw [hsumD, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      rw [hdetD, show (2 / ε : ℝ) = 1 / 2 by dsimp only [ε]; norm_num]
      nlinarith
    rw [htrS1, htrM, htrD, htrSM, hdet_ratio]
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    dsimp only [ε, ρ]
    nlinarith
  have hnotmem : M ∉ gelbrichMatrixSet S S₁ ε ρ := fun hmem ↦
    not_le_of_gt hlt_gelb hmem.2
  exact ⟨hS, hS₁, hε, hρ, htrue_le, hne, hM, hE, hblock, hineq, hlt_gelb, hnotmem⟩

private lemma posSemidef_sub_sq_of_fromBlocks {d : ℕ} {A E : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hE : E.IsHermitian)
    (hblock : (Matrix.fromBlocks A E E 1).PosSemidef) :
    (A - E * E).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.sub ?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hE.eq]
  · let z : Fin d ⊕ Fin d → ℝ := Sum.elim x (-(E *ᵥ x))
    have hz : 0 ≤ star z ⬝ᵥ (Matrix.fromBlocks A E E 1) *ᵥ z :=
      hblock.dotProduct_mulVec_nonneg z
    have hmv : (Matrix.fromBlocks A E E 1) *ᵥ z = Sum.elim ((A - E * E) *ᵥ x) 0 := by
      rw [Matrix.fromBlocks_mulVec]
      simp [z, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec,
        sub_eq_add_neg]
    have hdot : star z ⬝ᵥ (Matrix.fromBlocks A E E 1) *ᵥ z = star x ⬝ᵥ (A - E * E) *ᵥ x := by
      rw [hmv, dotProduct, Fintype.sum_sum_type]
      simp [z, dotProduct]
    linarith

private lemma loewner_le_of_sq_le {d : ℕ} {E D : Matrix (Fin d) (Fin d) ℝ}
    (hE : E.PosSemidef) (hD : D.PosDef) (hsq : E * E ≤ D * D) :
    E ≤ D := by
  rw [Matrix.le_iff]
  have hH : (D - E).IsHermitian := hD.isHermitian.sub hE.isHermitian
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  intro i
  by_contra! hlt
  have hlt' : hH.eigenvalues i < 0 := hlt
  let v : Fin d → ℝ := ⇑(hH.eigenvectorBasis i)
  have hv_eig : (D - E) *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hnorm := hH.eigenvectorBasis.orthonormal.1 i
    have h0 : hH.eigenvectorBasis i = 0 := by
      ext k
      exact congrFun hv0 k
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hDpE : (D + E).PosDef := hD.add_posSemidef hE
  have hquad_pos : 0 < star v ⬝ᵥ (D + E) *ᵥ v := hDpE.dotProduct_mulVec_pos hv_ne
  have hdiff_nonneg : 0 ≤ star v ⬝ᵥ (D * D - E * E) *ᵥ v :=
    (Matrix.le_iff.mp hsq).dotProduct_mulVec_nonneg v
  have hid : (D + E) * (D - E) + (D - E) * (D + E) = (2 : ℝ) • (D * D - E * E) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, two_smul]
    abel
  have hDpE_T : (D + E)ᵀ = D + E := by simpa using hDpE.isHermitian.eq
  have hH_T : (D - E)ᵀ = D - E := by simpa using hH.eq
  have h1 : star v ⬝ᵥ ((D + E) * (D - E)) *ᵥ v =
      hH.eigenvalues i * (star v ⬝ᵥ (D + E) *ᵥ v) := by
    calc star v ⬝ᵥ ((D + E) * (D - E)) *ᵥ v
        = (v ᵥ* (D + E)) ⬝ᵥ ((D - E) *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial]
      _ = ((D + E) *ᵥ v) ⬝ᵥ (hH.eigenvalues i • v) := by
          rw [← Matrix.mulVec_transpose, hDpE_T, hv_eig]
      _ = hH.eigenvalues i * (star v ⬝ᵥ (D + E) *ᵥ v) := by
          rw [dotProduct_smul, dotProduct_comm, smul_eq_mul, star_trivial]
  have h2 : star v ⬝ᵥ ((D - E) * (D + E)) *ᵥ v =
      hH.eigenvalues i * (star v ⬝ᵥ (D + E) *ᵥ v) := by
    calc star v ⬝ᵥ ((D - E) * (D + E)) *ᵥ v
        = (v ᵥ* (D - E)) ⬝ᵥ ((D + E) *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial]
      _ = (hH.eigenvalues i • v) ⬝ᵥ ((D + E) *ᵥ v) := by
          rw [← Matrix.mulVec_transpose, hH_T, hv_eig]
      _ = hH.eigenvalues i * (star v ⬝ᵥ (D + E) *ᵥ v) := by
          rw [smul_dotProduct, smul_eq_mul, star_trivial]
  have hsum : 2 * (star v ⬝ᵥ (D * D - E * E) *ᵥ v) =
      2 * hH.eigenvalues i * (star v ⬝ᵥ (D + E) *ᵥ v) := by
    have hcongr := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ star v ⬝ᵥ M *ᵥ v) hid
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul] at hcongr
    linarith [hcongr, h1, h2]
  nlinarith

/-- Explicit `d = 1`, `p = 2` counterexample showing that the measurement-noise constraint in
Proposition 5 becomes infeasible when the state dimension `d`
appears instead of `p`: at `ε = 4`, `Sv = 1`, `Vhat = 1`, `ρ = 7 / 2`, the Gelbrich covariance
set `gelbrichMatrixSet Sv Vhat ε ρ` is nonempty, yet no positive-definite `V` and
positive-semidefinite `E` with `E - (ε / 4) • 1 ≻ 0` and the Schur LMI satisfies the
`d`-dimensional scalar inequality. -/
theorem prop5_dim_mismatch_counterexample :
    let ε : ℝ := 4
    let Sv : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Vhat : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ρ : ℝ := 7 / 2
    Sv.PosDef ∧ Vhat.PosDef ∧ 0 < ε ∧ 0 ≤ ρ ∧
      trueMinRadius Sv Vhat ε ≤ ρ ∧
      (gelbrichMatrixSet Sv Vhat ε ρ).Nonempty ∧
      ∀ V : Matrix (Fin 2) (Fin 2) ℝ, V.PosDef →
        ∀ E : Matrix (Fin 2) (Fin 2) ℝ, E.PosSemidef →
          (E - (ε / 4) • 1).PosDef →
          (Matrix.fromBlocks
            (CFC.sqrt Vhat * V * CFC.sqrt Vhat + (ε ^ 2 / 16) • 1) E E 1).PosSemidef →
          ¬ ((V - (2 : ℝ) • E + (ε / 2) • (Sv⁻¹ * V)).trace -
              (ε / 2) * Real.log (E - (ε / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≤
            ρ - Vhat.trace +
              (ε / 2) * (((1 : ℕ) : ℝ) * Real.log (ε / 2) - Real.log (Vhat * Sv).det)) := by
  intro ε Sv Vhat ρ
  have hSv : Sv.PosDef := Matrix.PosDef.one
  have hVhat : Vhat.PosDef := Matrix.PosDef.one
  have hε : 0 < ε := by norm_num
  have hρ : 0 ≤ ρ := by norm_num
  have htrue_le : trueMinRadius Sv Vhat ε ≤ ρ := trueMinRadius_one_one_four_le_seven_halves
  have hne : (gelbrichMatrixSet Sv Vhat ε ρ).Nonempty :=
    (gelbrichMatrixSet_nonempty_iff hSv hVhat hε.le ρ).mpr htrue_le
  refine ⟨hSv, hVhat, hε, hρ, htrue_le, hne, fun V hV E hE hEsub hblock hineq ↦ ?_⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    CFC.sqrt Vhat * V * CFC.sqrt Vhat + (ε ^ 2 / 16) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hA_eq : A = V + 1 := by
    simp [A, Vhat, ε, show (4 : ℝ) ^ 2 / 16 = 1 by norm_num]
  let D : Matrix (Fin 2) (Fin 2) ℝ := gelbrichD Vhat V ε
  have hD_def : D = CFC.sqrt (V + 1) := by
    rw [show D = gelbrichD Vhat V ε from rfl, gelbrichD_def, ← hA_eq]
  have hV1 : (V + 1).PosDef := hV.add_posSemidef Matrix.PosSemidef.one
  have hD_posDef : D.PosDef := by
    rw [hD_def]
    exact Matrix.isStrictlyPositive_iff_posDef.mp
      ⟨CFC.sqrt_nonneg _, hV1.isStrictlyPositive.isUnit_cfcSqrt _⟩
  have hD_sq : D * D = V + 1 := by
    rw [hD_def]
    exact CFC.sqrt_mul_sqrt_self _ hV1.posSemidef.nonneg
  have hA_herm : A.IsHermitian := by
    rw [hA_eq]
    exact hV1.isHermitian
  have hEE_le : E * E ≤ D * D := by
    rw [Matrix.le_iff, hD_sq, ← hA_eq]
    exact posSemidef_sub_sq_of_fromBlocks hA_herm hE.isHermitian hblock
  have hE_le_D : E ≤ D := loewner_le_of_sq_le hE hD_posDef hEE_le
  have htr_le : E.trace ≤ D.trace := by
    have hsub := (Matrix.le_iff.mp hE_le_D).trace_nonneg
    rw [Matrix.trace_sub] at hsub
    linarith
  have hsub_le : E - 1 ≤ D - 1 := by
    rw [Matrix.le_iff]
    simpa [sub_sub_sub_cancel_right] using Matrix.le_iff.mp hE_le_D
  have hE1 : (E - 1).PosDef := by
    simpa [ε, show (4 : ℝ) / 4 = 1 by norm_num] using hEsub
  have hdet_le : (E - 1).det ≤ (D - 1).det := hE1.posSemidef.det_le_det hsub_le
  have hlog_le : Real.log (E - 1).det ≤ Real.log (D - 1).det :=
    Real.log_le_log hE1.det_pos hdet_le
  have hD_prod : (D - 1) * (D + 1) = V := by
    calc (D - 1) * (D + 1)
        = D * D - 1 := by simp [Matrix.sub_mul, Matrix.mul_add]
      _ = V := by rw [hD_sq, add_sub_cancel_right]
  have hD1_pos : 0 < (D - 1).det := lt_of_lt_of_le hE1.det_pos hdet_le
  have hDp1_pos : 0 < (D + 1).det := (hD_posDef.add_posSemidef Matrix.PosSemidef.one).det_pos
  have hlog_D : Real.log (D - 1).det + Real.log (D + 1).det = Real.log V.det := by
    rw [← Real.log_mul hD1_pos.ne' hDp1_pos.ne', ← Matrix.det_mul, hD_prod]
  have hG_ge : (4 / 3 : ℝ) + 4 * Real.log (3 / 2) ≤ entropyRegGelbrich Sv Vhat V ε := by
    rw [← trueMinRadius_one_one_four_finTwo]
    exact trueMinRadius_le_entropyRegGelbrich hSv hVhat hV hε
  rw [entropyRegGelbrich_def] at hG_ge
  have hlog_ratio : Real.log (Sv.det / V.det) = -Real.log V.det := by
    simp [Sv]
  have hlog_Dp1 : Real.log ((2 / ε) ^ 2 *
      (D + (ε / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) =
      -2 * Real.log 2 + Real.log (D + 1).det := by
    rw [show (ε / 4 : ℝ) = 1 by dsimp only [ε]; norm_num, one_smul,
      show (2 / ε : ℝ) ^ 2 = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by dsimp only [ε]; norm_num,
      Real.log_mul (by norm_num) hDp1_pos.ne', Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hD_eq : gelbrichD Vhat V ε = D := rfl
  rw [hD_eq, hlog_ratio, hlog_Dp1] at hG_ge
  have htr_G : Vhat.trace + V.trace - 2 * D.trace + (ε / 2) * (Sv⁻¹ * V).trace =
      2 + 3 * V.trace - 2 * D.trace := by
    have hVhat_tr : Vhat.trace = 2 := by simp [Vhat, Matrix.trace_one]
    have hSvV : Sv⁻¹ * V = V := by simp [Sv]
    rw [hVhat_tr, hSvV]
    dsimp only [ε]
    ring
  have htr_L : (V - (2 : ℝ) • E + (ε / 2) • (Sv⁻¹ * V)).trace =
      3 * V.trace - 2 * E.trace := by
    have hSvV : Sv⁻¹ * V = V := by simp [Sv]
    rw [hSvV, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    dsimp only [ε]
    ring
  have hE_log_eq : Real.log (E - (ε / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      Real.log (E - 1).det := by
    simp [ε]
  have hRHS_eq : ρ - Vhat.trace +
      (ε / 2) * (((1 : ℕ) : ℝ) * Real.log (ε / 2) - Real.log (Vhat * Sv).det) =
      3 / 2 + 2 * Real.log 2 := by
    have hVhat_tr : Vhat.trace = 2 := by simp [Vhat, Matrix.trace_one]
    have hdet1 : (Vhat * Sv).det = 1 := by simp [Vhat, Sv]
    rw [hVhat_tr, hdet1, Real.log_one]
    dsimp only [ε, ρ]
    norm_num
  rw [htr_L, hE_log_eq, hRHS_eq] at hineq
  have hbound : 4 * Real.log (3 / 2) + 2 * Real.log 2 ≤ 13 / 6 := by
    dsimp only [ε] at hG_ge hineq
    linarith [htr_G, htr_le, hlog_le, hlog_D]
  have hlog32 : (1 / 3 : ℝ) < Real.log (3 / 2) := by
    have hexp1 : Real.exp 1 < (3 / 2 : ℝ) ^ (3 : ℕ) := by linarith [Real.exp_one_lt_d9]
    have hexp32 : Real.exp ((3 : ℕ) * Real.log (3 / 2)) = (3 / 2 : ℝ) ^ (3 : ℕ) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [← hexp32] at hexp1
    have hlt := Real.exp_lt_exp.mp hexp1
    norm_num at hlt
    linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

end PropositionFiveCounterexamples

end
attribute [nolint defsWithUnderscore] claimedMinRadius

end Papers.arxiv_2509_00956
