module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussam Al Daas, Grey Ballard, Laura
   Grigori, Mariana Martinez Aguilar, Arvind K. Saibaba, Bhisham Dev Verma, "Adaptive Randomized
   Tensor Train Rounding Using Khatri–Rao Products", arXiv:2511.03598,
   https://arxiv.org/abs/2511.03598, DOI: https://doi.org/10.1137/25m181708x. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03598.AdaptiveRounding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Adaptive Rank KRP TT-Rounding Algorithm and Accuracy Bounds

End-to-end modewise adaptive-rank tensor-train rounding using Khatri–Rao product sketches
(Algorithm 6), generalized initial-block-size `With`-sweep hooks for TT-sum rounding
(Algorithm 11), initial tensor-norm estimation (Remark 3.1), and multi-mode Pythagorean
perturbation decomposition with relative Frobenius-error guarantees from Section 3.3 of Al Daas,
Ballard, Grigori, Martinez Aguilar, Saibaba, and Verma (`arXiv:2511.03598`), proved under standard
Lean axioms.

## Main declarations

- `krpInitialNormEst`: KRP input tensor norm estimator `‖V(X_1) * W_2‖_F / √r`.
- `adapModeStepWith`, `adapSweepAuxWith`, `ttRoundingRandOrthKRPAdaptiveProfileWith`,
  `ttRoundingRandOrthKRPAdaptiveWith`: generalized modewise adaptive KRP sweep with arbitrary
  initial sketch width `r_init` and modewise initial block-size schedule `bInitOf`.
- `ttRoundingRandOrthKRPAdaptiveProfile`, `ttRoundingRandOrthKRPAdaptive`,
  `isLeftOrthogonalTT_ttRoundingRandOrthKRPAdaptive`,
  `ttRoundingRandOrthKRPAdaptive_rank_le_rBar`, `ttRoundingRandOrthKRPAdaptive_rank_le`:
  Algorithm 6, left-orthogonality, and interior bond-rank
  bounds.
- `adapSweepStateAtWith`, `adapSweepStateAt`, `adapModeRankL`, `adapModeQ`, `adapModeV`,
  `adapModeBLast`, `adapModeSLast`, `frobeniusNorm_sq_sub_ttRoundingRandOrthKRPAdaptive`,
  `frobeniusNorm_sub_ttRoundingRandOrthKRPAdaptive_le`,
  `frobeniusNorm_sub_ttRoundingRandOrthKRPAdaptive_le_sqrt_zeta`: multi-mode Pythagorean residual
  identity and relative Frobenius error bounds under exact and `ζ`-accurate KRP norm estimates.

## Source correspondence

- `main.tex` lines 302–386, 483–496.
- `algo/KRP_TTRounding_AdapRank_new.tex`.

## Formalization Notes

None (uses the repaired residual-sketch expansion width from `AdaptiveRounding.lean`).
-/

public section
namespace Papers.arxiv_2511_03598
open Matrix TensorTrain
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Algorithm 6: Adaptive-rank KRP TT-rounding and Remark 3.1 norm estimator -/

section AdaptiveKRPRoundingAlg6

/-- **Remark 3.1 / Equation (3.7) (`main.tex:378-386`)**: KRP estimator
`‖V(X_1) * W_2‖_F / √r` for the Frobenius norm of `T` from the initial partial contraction `W_2`. -/
@[nolint defsWithUnderscore]
noncomputable def krpInitialNormEst {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (hd : 1 < d) (T : TTDecomposition d n r ℝ) {r_init : ℕ}
    (W₂ : Matrix (Fin (r ⟨1, by omega⟩)) (Fin r_init) ℝ) : ℝ :=
  ‖coreVertUnfold T 0 (by omega) *
      W₂.submatrix (finCongr (congr_arg r (Fin.ext (Nat.zero_add 1)))) id‖ /
    Real.sqrt (r_init : ℝ)

theorem krpInitialNormEst_def {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (hd : 1 < d) (T : TTDecomposition d n r ℝ) {r_init : ℕ}
    (W₂ : Matrix (Fin (r ⟨1, by omega⟩)) (Fin r_init) ℝ) :
    krpInitialNormEst hd T W₂ =
      ‖coreVertUnfold T 0 (by omega) *
          W₂.submatrix (finCongr (congr_arg r (Fin.ext (Nat.zero_add 1)))) id‖ /
        Real.sqrt (r_init : ℝ) := by rfl

/-- Initial right-to-left KRP partial contractions `{W_j}_{j=2}^d` of width `ℓ` (Algorithm 6,
Line 8). -/
@[nolint defsWithUnderscore]
def initialKRPContractions {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) {ℓ : ℕ}
    (Ω_init : ∀ t : Fin (d - 1), Matrix (Fin (n ⟨1 + t.1, by omega⟩)) (Fin ℓ) ℝ) :
    ∀ t : Fin (d - 1), Matrix (Fin (r ⟨1 + t.1, by omega⟩)) (Fin ℓ) ℝ :=
  fun t ↦ krpSuffixContraction T (1 + t.1) (by omega) fun u : Fin (d - (1 + t.1)) ↦
    (Ω_init ⟨t.1 + u.1, by omega⟩).submatrix
      (finCongr (congr_arg n (Fin.ext (by dsimp; omega)))) id

theorem initialKRPContractions_def {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) {ℓ : ℕ}
    (Ω_init : ∀ t : Fin (d - 1), Matrix (Fin (n ⟨1 + t.1, by omega⟩)) (Fin ℓ) ℝ)
    (t : Fin (d - 1)) :
    initialKRPContractions T Ω_init t =
      krpSuffixContraction T (1 + t.1) (by omega) fun u : Fin (d - (1 + t.1)) ↦
        (Ω_init ⟨t.1 + u.1, by omega⟩).submatrix
          (finCongr (congr_arg n (Fin.ext (by dsimp; omega)))) id := by rfl

/-- Output of the Phase 2 iterative basis-enrichment loop at mode `k` of Algorithm 6. -/
@[nolint defsWithUnderscore]
abbrev Phase2Out {d : ℕ} (n : Fin d → ℕ) (r : Fin (d + 1) → ℕ)
    (k : ℕ) (hk : k + 1 < d) (rL rBar : ℕ) : Type :=
  Σ (colQ : ℕ), PLift (colQ ≤ rBar) ×
    Matrix (Fin (n ⟨k, by omega⟩) × Fin rL) (Fin colQ) ℝ ×
    Matrix (Fin colQ) (Fin (r ⟨k + 2, by omega⟩) × Fin (n ⟨k + 1, hk⟩)) ℝ ×
    (Σ colW : ℕ, ∀ t : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ) ×
    (Σ b_last : ℕ, Matrix (Fin (n ⟨k, by omega⟩) × Fin rL) (Fin b_last) ℝ)

private lemma add_lt_of_fin_sub {d a : ℕ} (t : Fin (d - a)) : a + t.1 < d :=
  Nat.add_comm t.1 a ▸ Nat.add_lt_of_lt_sub t.2

/-- Phase 2 basis-enrichment `while` loop at mode `k` (Algorithm 6, Lines 26–38), bounded by
`fuel` and clamping incremental block size to `rBar - colQ` (`main.tex:360`). -/
@[nolint defsWithUnderscore, expose]
noncomputable def adapPhase2Loop {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (k : ℕ) (hk : k + 1 < d) {rL : ℕ}
    (V_k : Matrix (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩) × Fin rL)
      (Fin (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩)) ℝ)
    (τ f_inc : ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ) :
    (fuel step : ℕ) → {colQ : ℕ} →
    (hQ_le : colQ ≤ coreMaxPossibleRank (n ⟨k, Nat.lt_of_succ_lt hk⟩) rL
      (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩)) →
    Matrix (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩) × Fin rL) (Fin colQ) ℝ →
    Matrix (Fin colQ) (Fin (r ⟨k + 2, Nat.succ_lt_succ hk⟩) × Fin (n ⟨k + 1, hk⟩)) ℝ →
    {colW : ℕ} →
    (∀ t : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ) →
    Phase2Out n r k hk rL (coreMaxPossibleRank (n ⟨k, Nat.lt_of_succ_lt hk⟩) rL
      (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩))
  | 0, _, colQ, hQ_le, Q, H_next, colW, W => ⟨colQ, ⟨hQ_le⟩, Q, H_next, ⟨colW, W⟩, ⟨0, 0⟩⟩
  | fuel + 1, step, colQ, hQ_le, Q, H_next, colW, W =>
      let rBar := coreMaxPossibleRank (n ⟨k, Nat.lt_of_succ_lt hk⟩) rL
        (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩)
      let b_step := min (incBlockSize f_inc rBar) (rBar - colQ)
      if _hb : 0 < b_step then
        let res := generateResidualSketch T k hk V_k Q W b_step
          (fun t ↦ Ω_stream k step ⟨k + 1 + t.1, by omega⟩ ((colQ + b_step) - colW))
        let S_k := res.1
        @ite _ (τ < ‖S_k‖ / Real.sqrt (b_step : ℝ)) (Classical.propDecidable _)
          (let hQ_le' : colQ + b_step ≤ rBar := by omega
           let hdim : colQ + b_step ≤ Fintype.card (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩) × Fin rL) :=
             by simpa using hQ_le'.trans (coreMaxPossibleRank_le_rows _ _ _)
           let Q' := expandOrthonormalBasis Q S_k hdim
           let H' := appendRows H_next
             (((reorthogonalizeBlock Q S_k hdim)ᵀ * V_k) * coreHorizUnfold T (k + 1) hk)
           adapPhase2Loop T k hk V_k τ f_inc Ω_stream fuel (step + 1) hQ_le' Q' H' res.2)
          ⟨colQ, ⟨hQ_le⟩, Q, H_next, ⟨resdSketchWidth colW colQ b_step, res.2⟩, ⟨b_step, S_k⟩⟩
      else ⟨colQ, ⟨hQ_le⟩, Q, H_next, ⟨colW, W⟩, ⟨0, 0⟩⟩

/-- Invariants and termination stopping disjunction for `adapPhase2Loop`. -/
lemma adapPhase2Loop_spec {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (k : ℕ) (hk : k + 1 < d) {rL : ℕ}
    (V_k : Matrix (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩) × Fin rL)
      (Fin (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩)) ℝ)
    (τ f_inc : ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ) (fuel : ℕ) :
    ∀ (step : ℕ) {colQ : ℕ}
      (hQ_le : colQ ≤ coreMaxPossibleRank (n ⟨k, Nat.lt_of_succ_lt hk⟩) rL
        (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩))
      (Q : Matrix (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩) × Fin rL) (Fin colQ) ℝ)
      (H_next : Matrix (Fin colQ) (Fin (r ⟨k + 2, Nat.succ_lt_succ hk⟩) × Fin (n ⟨k + 1, hk⟩)) ℝ)
      {colW : ℕ}
      (W : ∀ t : Fin (d - (k + 1)),
        Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ),
      Q.IsOrthonormalCols →
      H_next = (Qᵀ * V_k) * coreHorizUnfold T (k + 1) hk →
      let out := adapPhase2Loop T k hk V_k τ f_inc Ω_stream fuel step hQ_le Q H_next W
      out.2.2.1.IsOrthonormalCols ∧ colQ ≤ out.1 ∧
      out.2.2.2.1 = (out.2.2.1ᵀ * V_k) * coreHorizUnfold T (k + 1) hk ∧
      (0 < f_inc →
        coreMaxPossibleRank (n ⟨k, Nat.lt_of_succ_lt hk⟩) rL
          (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) - colQ ≤ fuel →
        out.1 = coreMaxPossibleRank (n ⟨k, Nat.lt_of_succ_lt hk⟩) rL
          (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) ∨
          (1 ≤ out.2.2.2.2.2.1 ∧
            ‖out.2.2.2.2.2.2‖ / Real.sqrt (out.2.2.2.2.2.1 : ℝ) ≤ τ)) := by
  induction fuel with
  | zero =>
    intro step colQ hQ_le Q H_next colW W hQ hH
    dsimp only [adapPhase2Loop]
    exact ⟨hQ, le_rfl, hH, fun _ hfuel ↦ Or.inl (by omega)⟩
  | succ fuel ih =>
    intro step colQ hQ_le Q H_next colW W hQ hH
    let rBar := coreMaxPossibleRank (n ⟨k, Nat.lt_of_succ_lt hk⟩) rL
      (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩)
    let P (out : Phase2Out n r k hk rL rBar) : Prop :=
      out.2.2.1.IsOrthonormalCols ∧ colQ ≤ out.1 ∧
      out.2.2.2.1 = (out.2.2.1ᵀ * V_k) * coreHorizUnfold T (k + 1) hk ∧
      (0 < f_inc → rBar - colQ ≤ fuel + 1 →
        out.1 = rBar ∨ (1 ≤ out.2.2.2.2.2.1 ∧
          ‖out.2.2.2.2.2.2‖ / Real.sqrt (out.2.2.2.2.2.1 : ℝ) ≤ τ))
    change P (adapPhase2Loop T k hk V_k τ f_inc Ω_stream (fuel + 1) step hQ_le Q H_next W)
    rw [adapPhase2Loop]; dsimp only
    split_ifs with hb hgt
    · have hQ_le' : colQ + min (incBlockSize f_inc rBar) (rBar - colQ) ≤ rBar := by
        dsimp only [rBar] at hb ⊢; omega
      have hdim : colQ + min (incBlockSize f_inc rBar) (rBar - colQ) ≤
          Fintype.card (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩) × Fin rL) := by
        simpa using hQ_le'.trans (coreMaxPossibleRank_le_rows _ _ _)
      let b_step := min (incBlockSize f_inc rBar) (rBar - colQ)
      let res := generateResidualSketch T k hk V_k Q W b_step
        (fun t ↦ Ω_stream k step ⟨k + 1 + t.1, add_lt_of_fin_sub t⟩ ((colQ + b_step) - colW))
      have hQ' : (expandOrthonormalBasis Q res.1 hdim).IsOrthonormalCols :=
        isOrthonormalCols_expandOrthonormalBasis hQ res.1 hdim
      have hH' : appendRows H_next ((reorthogonalizeBlock Q res.1 hdim)ᵀ * V_k *
          coreHorizUnfold T (k + 1) hk) =
          (expandOrthonormalBasis Q res.1 hdim)ᵀ * V_k * coreHorizUnfold T (k + 1) hk := by
        rw [hH, expandOrthonormalBasis_def, transpose_appendCols_mul_eq_appendRows]
      have hrec := ih (step + 1) hQ_le' (expandOrthonormalBasis Q res.1 hdim) _ res.2 hQ' hH'
      exact ⟨hrec.1, le_trans (Nat.le_add_right _ _) hrec.2.1, hrec.2.2.1,
        fun hf hfuel ↦ hrec.2.2.2 hf (by dsimp only [rBar] at hb hfuel ⊢; omega)⟩
    · exact ⟨hQ, le_rfl, hH, fun _ _ ↦ Or.inr ⟨Nat.succ_le_of_lt hb, le_of_not_gt hgt⟩⟩
    · refine ⟨hQ, le_rfl, hH, fun hf _ ↦ Or.inl ?_⟩
      dsimp only [rBar] at *
      by_cases hlt : colQ < coreMaxPossibleRank (n ⟨k, Nat.lt_of_succ_lt hk⟩) rL
          (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩)
      · have hinc := one_le_incBlockSize hf (by omega :
          1 ≤ coreMaxPossibleRank (n ⟨k, Nat.lt_of_succ_lt hk⟩) rL
            (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩))
        exfalso; apply hb; omega
      · omega

/-- Single mode step `k` (Phase 1 initialization + Phase 2 iterative basis expansion)
parameterized by an arbitrary modewise initial block-size schedule `bInitOf`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def adapModeStepWith {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (τ : ℝ)
    (bInitOf : (k : ℕ) → k + 1 < d → ℕ → ℕ) (f_inc : ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ)
    (k : ℕ) (hk : k + 1 < d)
    (r_curr : Fin (d + 1) → ℕ) (hr_gt : ∀ j : Fin (d + 1), k < j.1 → r_curr j = r j)
    (T_curr : TTDecomposition d n r_curr ℝ) {colW : ℕ}
    (W : ∀ t : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ) :
    (Σ colQ_k : ℕ,
      PLift (colQ_k ≤ coreMaxPossibleRank (n ⟨k, by omega⟩) (r_curr ⟨k, by omega⟩)
        (r ⟨k + 1, by omega⟩)) ×
      Matrix (Fin (n ⟨k, by omega⟩) × Fin (r_curr ⟨k, by omega⟩)) (Fin colQ_k) ℝ ×
      TTDecomposition d n (updateBondRank r_curr k hk colQ_k) ℝ ×
      (Σ colW' : ℕ, ∀ t : Fin (d - (k + 2)),
        Matrix (Fin (r ⟨k + 2 + t.1, by omega⟩)) (Fin colW') ℝ) ×
      (Σ b_last : ℕ,
        Matrix (Fin (n ⟨k, by omega⟩) × Fin (r_curr ⟨k, by omega⟩)) (Fin b_last) ℝ)) :=
  let hr_k1 : r_curr ⟨k + 1, by omega⟩ = r ⟨k + 1, by omega⟩ :=
    hr_gt ⟨k + 1, by omega⟩ (Nat.lt_succ_self k)
  let hr_k2 : r_curr ⟨k + 2, by omega⟩ = r ⟨k + 2, by omega⟩ :=
    hr_gt ⟨k + 2, by omega⟩ (by simp)
  let V_k : Matrix (Fin (n ⟨k, by omega⟩) × Fin (r_curr ⟨k, by omega⟩))
      (Fin (r ⟨k + 1, by omega⟩)) ℝ :=
    (coreVertUnfold T_curr k (by omega)).submatrix id (finCongr hr_k1.symm)
  let rBar := coreMaxPossibleRank (n ⟨k, by omega⟩) (r_curr ⟨k, by omega⟩) (r ⟨k + 1, by omega⟩)
  let b_init := min (bInitOf k hk rBar) rBar
  let hb_le : b_init ≤ rBar := Nat.min_le_right _ _
  let hb_rows : b_init ≤ Fintype.card (Fin (n ⟨k, by omega⟩) × Fin (r_curr ⟨k, by omega⟩)) := by
    simpa using hb_le.trans (coreMaxPossibleRank_le_rows _ _ _)
  let W_p1 := expandKRPContractions T k hk (colQ := 0) (b := b_init) W
    (fun t ↦ Ω_stream k 0 ⟨k + 1 + t.1, by omega⟩ ((0 + b_init) - colW))
  let W_k1_init := sliceCols ((W_p1 ⟨0, by omega⟩).submatrix
    (finCongr (congr_arg r (Fin.ext (Nat.add_zero (k + 1))))) id) 0 b_init (Nat.le_max_right _ _)
  let S_init := V_k * W_k1_init
  let Q_init := thinQRQ S_init hb_rows
  let H_init := (Q_initᵀ * V_k) * coreHorizUnfold T (k + 1) hk
  let p2 := adapPhase2Loop T k hk V_k τ f_inc Ω_stream rBar 1 hb_le Q_init H_init W_p1
  let colQ_f := p2.1
  let Q_f := p2.2.2.1
  let H_f := p2.2.2.2.1.submatrix id (Equiv.prodCongr (finCongr hr_k2) (Equiv.refl _))
  let T_next := updateCorePair T_curr k hk colQ_f Q_f H_f
  let colW_f := p2.2.2.2.2.1.1
  let W_f : ∀ t : Fin (d - (k + 2)), Matrix (Fin (r ⟨k + 2 + t.1, by omega⟩)) (Fin colW_f) ℝ :=
    fun t ↦ (p2.2.2.2.2.1.2 ⟨t.1 + 1, by omega⟩).submatrix
      (finCongr (congr_arg r (Fin.ext (by dsimp; omega)))) id
  ⟨colQ_f, p2.2.1, Q_f, T_next, ⟨colW_f, W_f⟩, p2.2.2.2.2.2⟩

/-- Single mode step `k` (Phase 1 initialization + Phase 2 iterative basis expansion) of
Algorithm 6, returning the updated `(r_next, T_next)`, remaining contractions `{W_j}_{j=k+2}^d`,
and mode-`k` basis/residual record `(colQ_k, Q_k, b_last, S_last)`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def adapModeStep {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (τ f_init f_inc : ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ)
    (k : ℕ) (hk : k + 1 < d)
    (r_curr : Fin (d + 1) → ℕ) (hr_gt : ∀ j : Fin (d + 1), k < j.1 → r_curr j = r j)
    (T_curr : TTDecomposition d n r_curr ℝ) {colW : ℕ}
    (W : ∀ t : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ) :
    (Σ colQ_k : ℕ,
      PLift (colQ_k ≤ coreMaxPossibleRank (n ⟨k, by omega⟩) (r_curr ⟨k, by omega⟩)
        (r ⟨k + 1, by omega⟩)) ×
      Matrix (Fin (n ⟨k, by omega⟩) × Fin (r_curr ⟨k, by omega⟩)) (Fin colQ_k) ℝ ×
      TTDecomposition d n (updateBondRank r_curr k hk colQ_k) ℝ ×
      (Σ colW' : ℕ, ∀ t : Fin (d - (k + 2)),
        Matrix (Fin (r ⟨k + 2 + t.1, by omega⟩)) (Fin colW') ℝ) ×
      (Σ b_last : ℕ,
        Matrix (Fin (n ⟨k, by omega⟩) × Fin (r_curr ⟨k, by omega⟩)) (Fin b_last) ℝ)) :=
  adapModeStepWith T τ (fun _ _ rBar ↦ initBlockSize f_init rBar) f_inc Ω_stream k hk r_curr
    hr_gt T_curr W

/-- Modewise sweep `k, k + 1, ..., d - 2` parameterized by initial block-size schedule `bInitOf`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def adapSweepAuxWith {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (τ : ℝ)
    (bInitOf : (k : ℕ) → k + 1 < d → ℕ → ℕ) (f_inc : ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ)
    (k : ℕ) (r_curr : Fin (d + 1) → ℕ)
    (hr_gt : ∀ j : Fin (d + 1), k < j.1 → r_curr j = r j)
    (T_curr : TTDecomposition d n r_curr ℝ) {colW : ℕ}
    (W : ∀ t : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ) :
    Σ r_out : Fin (d + 1) → ℕ, TTDecomposition d n r_out ℝ :=
  if hk : k + 1 < d then
    let step := adapModeStepWith T τ bInitOf f_inc Ω_stream k hk r_curr hr_gt T_curr W
    have hr_gt' : ∀ j : Fin (d + 1), k + 1 < j.1 → updateBondRank r_curr k hk step.1 j = r j :=
      fun j hj ↦ (updateBondRank_of_ne r_curr k hk step.1 (i := j) (j := j)).trans
        (hr_gt j (by omega))
    adapSweepAuxWith T τ bInitOf f_inc Ω_stream (k + 1) (updateBondRank r_curr k hk step.1) hr_gt'
      step.2.2.2.1 step.2.2.2.2.1.2
  else
    ⟨r_curr, T_curr⟩
termination_by d - k
decreasing_by omega

private lemma adapModeStepWith_vert_orth {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (τ : ℝ)
    (bInitOf : (k : ℕ) → k + 1 < d → ℕ → ℕ) (f_inc : ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ)
    (k : ℕ) (hk : k + 1 < d) (r_curr : Fin (d + 1) → ℕ)
    (hr_gt : ∀ j : Fin (d + 1), k < j.1 → r_curr j = r j)
    (T_curr : TTDecomposition d n r_curr ℝ) {colW : ℕ}
    (W : ∀ t : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ)
    (horth : ∀ p : Fin d, p.1 < k → (vertUnfold (T_curr.cores p)).IsOrthonormalCols) :
    let step := adapModeStepWith T τ bInitOf f_inc Ω_stream k hk r_curr hr_gt T_curr W
    ∀ p : Fin d, p.1 < k + 1 → (vertUnfold (step.2.2.2.1.cores p)).IsOrthonormalCols := by
  intro step p hp
  have hQ_f : step.2.2.1.IsOrthonormalCols := by
    dsimp only [step, adapModeStepWith]
    exact (adapPhase2Loop_spec T k hk _ τ f_inc Ω_stream _ 1 _ _ _ _
      (isOrthonormalCols_thinQRQ _ _) rfl).1
  by_cases hpk : p.1 = k
  · rw [show p = ⟨k, Nat.lt_of_succ_lt hk⟩ from Fin.ext hpk]
    exact updateCorePair_vert_curr T_curr k hk step.1 hQ_f _
  · exact (updateCorePair_other_cores T_curr k hk step.1 _ _ p hpk (by omega)).1
      (horth p (by omega))

lemma adapSweepAuxWith_spec {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (τ : ℝ)
    (bInitOf : (k : ℕ) → k + 1 < d → ℕ → ℕ) (f_inc : ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ)
    (k : ℕ) (r_curr : Fin (d + 1) → ℕ)
    (hr_gt : ∀ j : Fin (d + 1), k < j.1 → r_curr j = r j)
    (hr_last : r_curr (Fin.last d) = r (Fin.last d))
    (T_curr : TTDecomposition d n r_curr ℝ) {colW : ℕ}
    (W : ∀ t : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ)
    (horth : ∀ p : Fin d, p.1 < k → (vertUnfold (T_curr.cores p)).IsOrthonormalCols) :
    let out := adapSweepAuxWith T τ bInitOf f_inc Ω_stream k r_curr hr_gt T_curr W
    IsLeftOrthogonalTT out.2 ∧
    out.1 0 = r_curr 0 ∧
    out.1 (Fin.last d) = r (Fin.last d) ∧
    (∀ j : Fin (d + 1), j.1 ≤ k → out.1 j = r_curr j) ∧
    (∀ (m : ℕ) (hm : m + 1 < d), k ≤ m →
      out.1 ⟨m + 1, by omega⟩ ≤
        coreMaxPossibleRank (n ⟨m, by omega⟩) (out.1 ⟨m, by omega⟩) (r ⟨m + 1, by omega⟩)) := by
  obtain ⟨s, hs⟩ : ∃ s, d - k = s := ⟨_, rfl⟩
  induction s using Nat.strong_induction_on generalizing k r_curr T_curr colW W with
  | ind s ih =>
    let P (out : Σ r_out : Fin (d + 1) → ℕ, TTDecomposition d n r_out ℝ) : Prop :=
      IsLeftOrthogonalTT out.2 ∧ out.1 0 = r_curr 0 ∧
      out.1 (Fin.last d) = r (Fin.last d) ∧
      (∀ j : Fin (d + 1), j.1 ≤ k → out.1 j = r_curr j) ∧
      (∀ (m : ℕ) (hm : m + 1 < d), k ≤ m →
        out.1 ⟨m + 1, by omega⟩ ≤
          coreMaxPossibleRank (n ⟨m, by omega⟩) (out.1 ⟨m, by omega⟩) (r ⟨m + 1, by omega⟩))
    change P (adapSweepAuxWith T τ bInitOf f_inc Ω_stream k r_curr hr_gt T_curr W)
    rw [adapSweepAuxWith]
    split_ifs with hk
    · let step := adapModeStepWith T τ bInitOf f_inc Ω_stream k hk r_curr hr_gt T_curr W
      have hr_gt' : ∀ j : Fin (d + 1), k + 1 < j.1 → updateBondRank r_curr k hk step.1 j = r j :=
        fun j hj ↦ (updateBondRank_of_ne r_curr k hk step.1 (i := j) (j := j)).trans
          (hr_gt j (by omega))
      have hr_last' : updateBondRank r_curr k hk step.1 (Fin.last d) = r (Fin.last d) :=
        (updateBondRank_of_ne r_curr k hk step.1 (i := Fin.last d) (j := Fin.last d)).trans hr_last
      have horth' := adapModeStepWith_vert_orth T τ bInitOf f_inc Ω_stream k hk r_curr hr_gt T_curr
        W horth
      have hrec := ih (d - (k + 1)) (by omega) (k + 1) (updateBondRank r_curr k hk step.1) hr_gt'
        hr_last' step.2.2.2.1 step.2.2.2.2.1.2 horth' rfl
      have hr0_eq : updateBondRank r_curr k hk step.1 0 = r_curr 0 :=
        updateBondRank_of_ne r_curr k hk step.1 (i := 0) (j := 0)
      refine ⟨hrec.1, hrec.2.1.trans hr0_eq, hrec.2.2.1, fun j hj ↦ ?_, fun m hm hkm ↦ ?_⟩
      · exact (hrec.2.2.2.1 j (by omega)).trans
          (updateBondRank_of_ne r_curr k hk step.1 (i := j) (j := j))
      · by_cases hmk : m = k
        · subst hmk
          have heq1 := hrec.2.2.2.1 ⟨m + 1, by omega⟩ (by simp)
          have heq0 := hrec.2.2.2.1 ⟨m, by omega⟩ (by simp)
          rw [heq1, updateBondRank_self r_curr m hk step.1,
            heq0, updateBondRank_of_ne r_curr m hk step.1 (i := ⟨m, by omega⟩) (j := ⟨m, by omega⟩)]
          exact step.2.1.down
        · exact hrec.2.2.2.2 m hm (by omega)
    · exact ⟨isLeftOrthogonalTT_iff.mpr fun p hp ↦ horth p (by omega), rfl, hr_last,
        fun _ _ ↦ rfl, fun m hm hkm ↦ by omega⟩

section MainAlg6With
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
  (T : TTDecomposition d n r ℝ) (nrmx ε : ℝ)
  (bInitOf : (k : ℕ) → k + 1 < d → ℕ → ℕ) (f_inc : ℝ) {r_init : ℕ}
  (Ω_init : ∀ t : Fin (d - 1), Matrix (Fin (n ⟨1 + t.1, by omega⟩)) (Fin r_init) ℝ)
  (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ)

/-- Output bond-rank profile of generalized adaptive KRP TT-rounding (`r_init`, `bInitOf`). -/
@[nolint defsWithUnderscore]
noncomputable def ttRoundingRandOrthKRPAdaptiveProfileWith : Fin (d + 1) → ℕ :=
  (adapSweepAuxWith T (ttRoundingThreshold nrmx ε d) bInitOf f_inc Ω_stream 0 r
    (fun _ _ ↦ rfl) T (initialKRPContractions T Ω_init)).1

/-- Generalized adaptive-rank KRP TT-rounding parameterized by initial contraction width `r_init`
and modewise initial block-size schedule `bInitOf`. -/
@[nolint defsWithUnderscore]
noncomputable def ttRoundingRandOrthKRPAdaptiveWith :
    TTDecomposition d n
      (ttRoundingRandOrthKRPAdaptiveProfileWith T nrmx ε bInitOf f_inc Ω_init Ω_stream) ℝ :=
  (adapSweepAuxWith T (ttRoundingThreshold nrmx ε d) bInitOf f_inc Ω_stream 0 r
    (fun _ _ ↦ rfl) T (initialKRPContractions T Ω_init)).2

@[simp, grind =] theorem ttRoundingRandOrthKRPAdaptiveProfileWith_zero :
    ttRoundingRandOrthKRPAdaptiveProfileWith T nrmx ε bInitOf f_inc Ω_init Ω_stream 0 = r 0 :=
  (adapSweepAuxWith_spec T _ bInitOf f_inc Ω_stream 0 r (fun _ _ ↦ rfl) rfl T _
    (fun _ hp ↦ by omega)).2.1

@[simp, grind =] theorem ttRoundingRandOrthKRPAdaptiveProfileWith_last :
    ttRoundingRandOrthKRPAdaptiveProfileWith T nrmx ε bInitOf f_inc Ω_init Ω_stream (Fin.last d) =
      r (Fin.last d) :=
  (adapSweepAuxWith_spec T _ bInitOf f_inc Ω_stream 0 r (fun _ _ ↦ rfl) rfl T _
    (fun _ hp ↦ by omega)).2.2.1

instance instNeZeroAdapProfileWithZero [NeZero (r 0)] :
    NeZero
      (ttRoundingRandOrthKRPAdaptiveProfileWith T nrmx ε bInitOf f_inc Ω_init Ω_stream 0) :=
  ⟨ttRoundingRandOrthKRPAdaptiveProfileWith_zero T nrmx ε bInitOf f_inc Ω_init Ω_stream ▸
    NeZero.ne (r 0)⟩

instance instNeZeroAdapProfileWithLast [NeZero (r (Fin.last d))] :
    NeZero
      (ttRoundingRandOrthKRPAdaptiveProfileWith T nrmx ε bInitOf f_inc Ω_init Ω_stream
        (Fin.last d)) :=
  ⟨ttRoundingRandOrthKRPAdaptiveProfileWith_last T nrmx ε bInitOf f_inc Ω_init Ω_stream ▸
    NeZero.ne (r (Fin.last d))⟩

theorem isLeftOrthogonalTT_ttRoundingRandOrthKRPAdaptiveWith :
    IsLeftOrthogonalTT
      (ttRoundingRandOrthKRPAdaptiveWith T nrmx ε bInitOf f_inc Ω_init Ω_stream) :=
  (adapSweepAuxWith_spec T _ bInitOf f_inc Ω_stream 0 r (fun _ _ ↦ rfl) rfl T _
    (fun _ hp ↦ by omega)).1

theorem ttRoundingRandOrthKRPAdaptiveWith_rank_le_rBar (k : ℕ) (hk : k + 1 < d) :
    let r_adap :=
      ttRoundingRandOrthKRPAdaptiveProfileWith T nrmx ε bInitOf f_inc Ω_init Ω_stream
    r_adap ⟨k + 1, by omega⟩ ≤
      coreMaxPossibleRank (n ⟨k, by omega⟩) (r_adap ⟨k, by omega⟩) (r ⟨k + 1, by omega⟩) :=
  (adapSweepAuxWith_spec T _ bInitOf f_inc Ω_stream 0 r (fun _ _ ↦ rfl) rfl T _
    (fun _ hp ↦ by omega)).2.2.2.2 k hk (Nat.zero_le k)

theorem ttRoundingRandOrthKRPAdaptiveWith_rank_le (j : Fin (d + 1)) :
    ttRoundingRandOrthKRPAdaptiveProfileWith T nrmx ε bInitOf f_inc Ω_init Ω_stream j ≤ r j := by
  by_cases hj0 : j.1 = 0
  · rw [show j = 0 from Fin.ext hj0, ttRoundingRandOrthKRPAdaptiveProfileWith_zero]
  · by_cases hjd : j.1 < d
    · obtain ⟨k, hk_eq⟩ : ∃ k, j.1 = k + 1 := ⟨j.1 - 1, by omega⟩
      have hk : k + 1 < d := by omega
      rw [show j = ⟨k + 1, by omega⟩ from Fin.ext hk_eq]
      exact (ttRoundingRandOrthKRPAdaptiveWith_rank_le_rBar T nrmx ε bInitOf f_inc Ω_init
        Ω_stream k hk).trans (coreMaxPossibleRank_le_cols _ _ _)
    · rw [show j = Fin.last d from Fin.ext (by simp; omega),
        ttRoundingRandOrthKRPAdaptiveProfileWith_last]

end MainAlg6With

section MainAlg6
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
  (T : TTDecomposition d n r ℝ) (nrmx ε f_init f_inc : ℝ)
  (Ω_init : ∀ t : Fin (d - 1),
    Matrix (Fin (n ⟨1 + t.1, by omega⟩)) (Fin (initBlockSize f_init (maxCoreRank d r))) ℝ)
  (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ)

/-- Output bond-rank profile of Algorithm 6 (`TT-Rounding-RandOrth-KRP-Adaptive`). -/
@[nolint defsWithUnderscore]
noncomputable def ttRoundingRandOrthKRPAdaptiveProfile : Fin (d + 1) → ℕ :=
  ttRoundingRandOrthKRPAdaptiveProfileWith T nrmx ε (fun _ _ rBar ↦ initBlockSize f_init rBar)
    f_inc Ω_init Ω_stream

/-- **Algorithm 6 (`ttRoundingRandOrthKRPAdaptive`)**:
adaptive-rank Randomize-then-Orthogonalize TT-rounding using Khatri–Rao product sketches,
residual norm stopping threshold `τ = ε * nrmx / √(d - 1)`, and double-QR basis expansion. -/
@[nolint defsWithUnderscore]
noncomputable def ttRoundingRandOrthKRPAdaptive :
    TTDecomposition d n
      (ttRoundingRandOrthKRPAdaptiveProfile T nrmx ε f_init f_inc Ω_init Ω_stream) ℝ :=
  ttRoundingRandOrthKRPAdaptiveWith T nrmx ε (fun _ _ rBar ↦ initBlockSize f_init rBar) f_inc
    Ω_init Ω_stream

@[simp, grind =] theorem ttRoundingRandOrthKRPAdaptiveProfile_zero :
    ttRoundingRandOrthKRPAdaptiveProfile T nrmx ε f_init f_inc Ω_init Ω_stream 0 = r 0 :=
  ttRoundingRandOrthKRPAdaptiveProfileWith_zero T nrmx ε _ f_inc Ω_init Ω_stream

@[simp, grind =] theorem ttRoundingRandOrthKRPAdaptiveProfile_last :
    ttRoundingRandOrthKRPAdaptiveProfile T nrmx ε f_init f_inc Ω_init Ω_stream (Fin.last d) =
      r (Fin.last d) :=
  ttRoundingRandOrthKRPAdaptiveProfileWith_last T nrmx ε _ f_inc Ω_init Ω_stream

instance instNeZeroAdapProfileZero [NeZero (r 0)] :
    NeZero (ttRoundingRandOrthKRPAdaptiveProfile T nrmx ε f_init f_inc Ω_init Ω_stream 0) :=
  ⟨ttRoundingRandOrthKRPAdaptiveProfile_zero T nrmx ε f_init f_inc Ω_init Ω_stream ▸
    NeZero.ne (r 0)⟩

instance instNeZeroAdapProfileLast [NeZero (r (Fin.last d))] :
    NeZero (ttRoundingRandOrthKRPAdaptiveProfile T nrmx ε f_init f_inc Ω_init Ω_stream
      (Fin.last d)) :=
  ⟨ttRoundingRandOrthKRPAdaptiveProfile_last T nrmx ε f_init f_inc Ω_init Ω_stream ▸
    NeZero.ne (r (Fin.last d))⟩

/-- **Left-Orthogonality of Algorithm 6**: for all parameters `(nrmx, ε, f_init, f_inc)` and every
realization of the KRP sketch matrices `(Ω_init, Ω_stream)`, the compressed TT tensor produced by
`ttRoundingRandOrthKRPAdaptive` is left-orthogonal. -/
theorem isLeftOrthogonalTT_ttRoundingRandOrthKRPAdaptive :
    IsLeftOrthogonalTT
      (ttRoundingRandOrthKRPAdaptive T nrmx ε f_init f_inc Ω_init Ω_stream) :=
  isLeftOrthogonalTT_ttRoundingRandOrthKRPAdaptiveWith T nrmx ε _ f_inc Ω_init Ω_stream

/-- **Interior Rank Bound (`≤ rBar_k`) of Algorithm 6**: every interior bond `k + 1` (`k + 1 < d`)
is bounded by `coreMaxPossibleRank (n k) (r_adap k) (r (k + 1))`. -/
theorem ttRoundingRandOrthKRPAdaptive_rank_le_rBar (k : ℕ) (hk : k + 1 < d) :
    let r_adap := ttRoundingRandOrthKRPAdaptiveProfile T nrmx ε f_init f_inc Ω_init Ω_stream
    r_adap ⟨k + 1, by omega⟩ ≤
      coreMaxPossibleRank (n ⟨k, by omega⟩) (r_adap ⟨k, by omega⟩) (r ⟨k + 1, by omega⟩) :=
  ttRoundingRandOrthKRPAdaptiveWith_rank_le_rBar T nrmx ε _ f_inc Ω_init Ω_stream k hk

/-- Every bond rank of `ttRoundingRandOrthKRPAdaptive` is bounded by the input bond rank `r j`. -/
theorem ttRoundingRandOrthKRPAdaptive_rank_le (j : Fin (d + 1)) :
    ttRoundingRandOrthKRPAdaptiveProfile T nrmx ε f_init f_inc Ω_init Ω_stream j ≤ r j :=
  ttRoundingRandOrthKRPAdaptiveWith_rank_le T nrmx ε _ f_inc Ω_init Ω_stream j

end MainAlg6
end AdaptiveKRPRoundingAlg6

/-! ### 2. Multi-mode perturbation decomposition and relative Frobenius accuracy bounds -/

section AdaptivePerturbationBounds

/-- Single-step orthogonal-projection core update: when `T` is left-orthogonal on modes `< k` and
`H = (Qᵀ * V) * H(T_{k+1})`, `updateCorePair T k hk ρ Q H` matches replacing `V(T_k)` by
`Q * Qᵀ * V(T_k)` on `ttUnfold (k + 1)` and satisfies the exact residual norm identity and
Pythagorean orthogonality with any downstream `T''` sharing cores `0 .. k`. -/
private lemma prefixVertUnfold_congr_adap {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    [NeZero (r₁ 0)] [NeZero (r₂ 0)]
    {T₁ : TTDecomposition d n r₁ ℝ} {T₂ : TTDecomposition d n r₂ ℝ} (k : ℕ) (hk : k ≤ d)
    (hr : ∀ (j : ℕ) (_ : j ≤ k), r₁ ⟨j, by omega⟩ = r₂ ⟨j, by omega⟩)
    (hc : ∀ (j : ℕ) (hj : j < k) (α s β),
      T₁.cores ⟨j, Nat.lt_of_lt_of_le hj hk⟩ α s β =
        T₂.cores ⟨j, Nat.lt_of_lt_of_le hj hk⟩ (Fin.cast (hr j hj.le) α) s
          (Fin.cast (hr (j + 1) hj) β)) :
    prefixVertUnfold T₁ k hk =
      (prefixVertUnfold T₂ k hk).submatrix id (finCongr (hr k le_rfl)) := by
  induction k with
  | zero =>
    ext I₁ β
    rw [submatrix_apply, id_eq, prefixVertUnfold_zero, prefixVertUnfold_zero]
    simp only [Matrix.one_apply, Fin.ext_iff, finCongr_apply, Fin.val_cast]
  | succ k ih =>
    rw [prefixVertUnfold_succ_eq_kronecker_mul, prefixVertUnfold_succ_eq_kronecker_mul,
      ih (Nat.le_of_succ_le hk) (fun j hj ↦ hr j (by omega))
        (fun j hj ↦ hc j (Nat.lt_succ_of_lt hj))]
    ext I₁ β
    simp only [submatrix_apply, id_eq, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← (finCongr (hr k (Nat.le_succ k))).sum_comp]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [hc k (Nat.lt_succ_self k)]

private lemma suffixHorizUnfold_congr_adap {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    {T₁ : TTDecomposition d n r₁ ℝ} {T₂ : TTDecomposition d n r₂ ℝ} (k : ℕ) (hk : k ≤ d)
    (hr : ∀ j, k ≤ j → (hj : j ≤ d) → r₁ ⟨j, by omega⟩ = r₂ ⟨j, by omega⟩)
    (hc : ∀ (j : ℕ) (hjk : k ≤ j) (hj : j < d) (α s β), T₁.cores ⟨j, hj⟩ α s β =
      T₂.cores ⟨j, hj⟩ (Fin.cast (hr j hjk hj.le) α) s (Fin.cast (hr (j + 1) (by omega) hj) β)) :
    suffixHorizUnfold T₁ k hk =
      (suffixHorizUnfold T₂ k hk).submatrix (finCongr (hr k le_rfl hk)) id := by
  obtain ⟨m, hm⟩ : ∃ m, d - k = m := ⟨_, rfl⟩
  induction m generalizing k with
  | zero =>
    obtain rfl : k = d := by omega
    obtain rfl : hk = le_rfl := Subsingleton.elim _ _
    ext α I₂; simp
  | succ m ih =>
    have hlt : k < d := by omega
    obtain rfl : hk = hlt.le := Subsingleton.elim _ _
    rw [suffixHorizUnfold_eq_mul_kronecker T₁ k hlt, suffixHorizUnfold_eq_mul_kronecker T₂ k hlt,
      ih (k + 1) hlt (fun j hj hjd ↦ hr j (by omega) hjd)
        (fun j hjk hj ↦ hc j (by omega) hj) (by omega)]
    ext α I₂
    simp only [submatrix_apply, id_eq, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply]
    rw [← (finCongr (hr (k + 1) (Nat.le_succ k) hlt)).sum_comp]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp [hc k le_rfl hlt]

private lemma frobenius_inner_submatrix_left_adap {α α' β : Type*} [Fintype α] [Fintype α']
    [Fintype β] (e : α' ≃ α) (A B : Matrix α β ℝ) :
    ⟪A.submatrix e id, B.submatrix e id⟫_ℝ = ⟪A, B⟫_ℝ := by
  simp_rw [frobenius_real_inner_eq_sum_mul, submatrix_apply, id_eq]
  exact e.sum_comp fun a ↦ ∑ b, A a b * B a b

private lemma frobenius_norm_submatrix_left_adap {α α' β : Type*} [Fintype α] [Fintype α']
    [Fintype β] (e : α' ≃ α) (M : Matrix α β ℝ) :
    ‖M.submatrix e id‖ = ‖M‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      frobenius_inner_submatrix_left_adap])

/-- Explicit `ttUnfold (k + 1)` factorization of
`updateCorePair T k hk ρ Q ((Qᵀ * V) * H_{k+1})`. -/
private lemma ttUnfold_updateCorePair_proj {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] (T : TTDecomposition d n r ℝ)
    (k : ℕ) (hk : k + 1 < d) {ρ : ℕ}
    (Q : Matrix (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩) ×
      Fin (r ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hk)⟩)) (Fin ρ) ℝ)
    [NeZero (updateBondRank r k hk ρ 0)] [NeZero (updateBondRank r k hk ρ (Fin.last d))] :
    let T' := updateCorePair T k hk ρ Q
      ((Qᵀ * coreVertUnfold T k (Nat.lt_of_succ_lt hk)) * coreHorizUnfold T (k + 1) hk)
    ttUnfold (k + 1) hk.le T'.eval =
      (((1 : Matrix (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩)) _ ℝ) ⊗ₖ
          prefixVertUnfold T k (Nat.lt_of_succ_lt hk).le) *
        (Q * Qᵀ * (coreVertUnfold T k (Nat.lt_of_succ_lt hk) *
          suffixHorizUnfold T (k + 1) hk.le))).submatrix
        (prefixIdxSuccEquiv n k hk.le) id := by
  let T' := updateCorePair T k hk ρ Q
    ((Qᵀ * coreVertUnfold T k (Nat.lt_of_succ_lt hk)) * coreHorizUnfold T (k + 1) hk)
  have hp : prefixVertUnfold T' k (Nat.lt_of_succ_lt hk).le =
      (prefixVertUnfold T k (Nat.lt_of_succ_lt hk).le).submatrix id
        (finCongr (updateBondRank_of_ne r k hk ρ)) :=
    prefixVertUnfold_congr_adap k (Nat.lt_of_succ_lt hk).le
      (fun j _ ↦ updateBondRank_of_ne r k hk ρ)
      fun j hj α s β ↦ updateCorePair_cores_other T k hk ρ _ _
        ⟨j, Nat.lt_of_lt_of_le hj (Nat.lt_of_succ_lt hk).le⟩ (by dsimp; omega)
        (by dsimp; omega) α s β
  have hs : suffixHorizUnfold T' (k + 2) hk =
      (suffixHorizUnfold T (k + 2) hk).submatrix
        (finCongr (updateBondRank_of_ne r k hk ρ)) id :=
    suffixHorizUnfold_congr_adap (k + 2) hk (fun j _ _ ↦ updateBondRank_of_ne r k hk ρ)
      fun j _ hj α s β ↦ updateCorePair_cores_other T k hk ρ _ _ ⟨j, hj⟩ (by dsimp; omega)
        (by dsimp; omega) α s β
  intro T'
  rw [ttUnfold_eval_eq_four_factors T' k hk, hp, hs,
    suffixHorizUnfold_eq_mul_kronecker T (k + 1) hk]
  let PL := (1 : Matrix (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩))
    (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩)) ℝ) ⊗ₖ
    prefixVertUnfold T k (Nat.lt_of_succ_lt hk).le
  let SR := suffixHorizUnfold T (k + 2) hk ⊗ₖ
    (1 : Matrix (Fin (n ⟨k + 1, hk⟩)) (Fin (n ⟨k + 1, hk⟩)) ℝ)
  have hL : ((1 : Matrix (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩)) _ ℝ) ⊗ₖ
        (prefixVertUnfold T k (Nat.lt_of_succ_lt hk).le).submatrix id
          (finCongr (updateBondRank_of_ne r k hk ρ))) *
        coreVertUnfold T' k (Nat.lt_of_succ_lt hk) =
      (PL * Q).submatrix id (finCongr (updateBondRank_self r k hk ρ)) := by
    ext ⟨s, I₁⟩ γ
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, submatrix_apply, id_eq,
      PL]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← (finCongr (updateBondRank_of_ne r k hk ρ
      (i := ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hk)⟩)
      (j := ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hk)⟩))).symm.sum_comp]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [T', updateCorePair_cores_curr]
  have hR : coreHorizUnfold T' (k + 1) hk *
        ((suffixHorizUnfold T (k + 2) hk).submatrix
          (finCongr (updateBondRank_of_ne r k hk ρ)) id ⊗ₖ
          (1 : Matrix (Fin (n ⟨k + 1, hk⟩)) (Fin (n ⟨k + 1, hk⟩)) ℝ)) =
      (((Qᵀ * coreVertUnfold T k (Nat.lt_of_succ_lt hk)) *
          coreHorizUnfold T (k + 1) hk) * SR).submatrix
        (finCongr (updateBondRank_self r k hk ρ)) id := by
    ext γ ⟨I₂, s⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, submatrix_apply, id_eq,
      SR]
    rw [← (finCongr (updateBondRank_of_ne r k hk ρ (i := ⟨k + 2, Nat.succ_lt_succ hk⟩)
      (j := ⟨k + 2, Nat.succ_lt_succ hk⟩))).symm.sum_comp]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    simp [T', updateCorePair_cores_succ, Matrix.mul_apply, Fintype.sum_prod_type]
  have heq : updateBondRank r k hk ρ ⟨k + 1, Nat.lt_succ_of_lt hk⟩ = ρ :=
    updateBondRank_self r k hk ρ rfl
  have hLR : (PL * Q).submatrix id (finCongr heq) *
        (((Qᵀ * coreVertUnfold T k (Nat.lt_of_succ_lt hk)) * coreHorizUnfold T (k + 1) hk) *
          SR).submatrix (finCongr heq) id =
      (PL * Q) * (((Qᵀ * coreVertUnfold T k (Nat.lt_of_succ_lt hk)) *
        coreHorizUnfold T (k + 1) hk) * SR) := by
    ext a b
    simp only [Matrix.mul_apply, submatrix_apply, id_eq]
    exact (finCongr heq).sum_comp fun γ : Fin ρ ↦ (PL * Q) a γ *
      (((Qᵀ * coreVertUnfold T k (Nat.lt_of_succ_lt hk)) *
        coreHorizUnfold T (k + 1) hk) * SR) γ b
  rw [hL, hR, hLR]
  ext I₁ I₂
  simp only [submatrix_apply, id_eq, Matrix.mul_assoc]
  rfl

private lemma frobeniusNorm_sub_updateCorePair {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1)
    (T : TTDecomposition d n r ℝ) (k : ℕ) (hk : k + 1 < d)
    (horth : ∀ p : Fin d, p.1 < k → (vertUnfold (T.cores p)).IsOrthonormalCols)
    {ρ : ℕ} (Q : Matrix (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩) ×
      Fin (r ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hk)⟩)) (Fin ρ) ℝ)
    [NeZero (updateBondRank r k hk ρ 0)] [NeZero (updateBondRank r k hk ρ (Fin.last d))] :
    let T' := updateCorePair T k hk ρ Q
      ((Qᵀ * coreVertUnfold T k (Nat.lt_of_succ_lt hk)) * coreHorizUnfold T (k + 1) hk)
    frobeniusNorm (T.eval - T'.eval) =
      ‖(1 - Q * Qᵀ) *
        (coreVertUnfold T k (Nat.lt_of_succ_lt hk) * suffixHorizUnfold T (k + 1) hk.le)‖ := by
  intro T'
  rw [← frobeniusNorm_ttUnfold (k + 1) hk.le]
  have hsub : ttUnfold (k + 1) hk.le (T.eval - T'.eval) =
      (((1 : Matrix (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩)) _ ℝ) ⊗ₖ
          prefixVertUnfold T k (Nat.lt_of_succ_lt hk).le) *
        ((1 - Q * Qᵀ) * (coreVertUnfold T k (Nat.lt_of_succ_lt hk) *
          suffixHorizUnfold T (k + 1) hk.le))).submatrix
        (prefixIdxSuccEquiv n k hk.le) id := by
    rw [← ttUnfoldLinearEquiv_apply (R := ℝ), map_sub, ttUnfoldLinearEquiv_apply,
      ttUnfoldLinearEquiv_apply, ttUnfold_eval_eq_multi_factors T k (Nat.lt_of_succ_lt hk),
      ttUnfold_updateCorePair_proj T k hk Q]
    ext I₁ I₂
    simp [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [hsub, frobenius_norm_submatrix_left_adap,
    (isOrthonormalCols_prefixVertUnfold hr0 T k (Nat.lt_of_succ_lt hk).le
      horth).one_kronecker.frobenius_norm_mul_left]

private lemma frobeniusNorm_sq_sub_updateCorePair_pythagoras {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1)
    (T : TTDecomposition d n r ℝ) (k : ℕ) (hk : k + 1 < d)
    (horth : ∀ p : Fin d, p.1 < k → (vertUnfold (T.cores p)).IsOrthonormalCols)
    {ρ : ℕ} (Q : Matrix (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩) ×
      Fin (r ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hk)⟩)) (Fin ρ) ℝ)
    (hQ : Q.IsOrthonormalCols)
    [NeZero (updateBondRank r k hk ρ 0)] [NeZero (updateBondRank r k hk ρ (Fin.last d))]
    {r'' : Fin (d + 1) → ℕ} [NeZero (r'' 0)] [NeZero (r'' (Fin.last d))]
    (T'' : TTDecomposition d n r'' ℝ)
    (hr'' : ∀ (j : ℕ) (_ : j ≤ k + 1), r'' ⟨j, by omega⟩ = updateBondRank r k hk ρ ⟨j, by omega⟩)
    (hc'' : ∀ (j : ℕ) (hj : j < k + 1) (α s β),
      T''.cores ⟨j, Nat.lt_trans hj hk⟩ α s β =
        (updateCorePair T k hk ρ Q
          ((Qᵀ * coreVertUnfold T k (Nat.lt_of_succ_lt hk)) *
            coreHorizUnfold T (k + 1) hk)).cores ⟨j, Nat.lt_trans hj hk⟩
          (Fin.cast (hr'' j hj.le) α) s (Fin.cast (hr'' (j + 1) hj) β)) :
    let T' := updateCorePair T k hk ρ Q
      ((Qᵀ * coreVertUnfold T k (Nat.lt_of_succ_lt hk)) * coreHorizUnfold T (k + 1) hk)
    frobeniusNorm (T.eval - T''.eval) ^ 2 =
      frobeniusNorm (T.eval - T'.eval) ^ 2 + frobeniusNorm (T'.eval - T''.eval) ^ 2 := by
  intro T'
  let P := (1 : Matrix (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩))
    (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩)) ℝ) ⊗ₖ
    prefixVertUnfold T k (Nat.lt_of_succ_lt hk).le
  let A := coreVertUnfold T k (Nat.lt_of_succ_lt hk) * suffixHorizUnfold T (k + 1) hk.le
  let e := prefixIdxSuccEquiv n k hk.le
  have hP : P.IsOrthonormalCols :=
    (isOrthonormalCols_prefixVertUnfold hr0 T k (Nat.lt_of_succ_lt hk).le horth).one_kronecker
  have hpT' : prefixVertUnfold T' k (Nat.lt_of_succ_lt hk).le =
      (prefixVertUnfold T k (Nat.lt_of_succ_lt hk).le).submatrix id
        (finCongr (updateBondRank_of_ne r k hk ρ)) :=
    prefixVertUnfold_congr_adap k (Nat.lt_of_succ_lt hk).le
      (fun j _ ↦ updateBondRank_of_ne r k hk ρ)
      fun j hj α s β ↦ updateCorePair_cores_other T k hk ρ _ _
        ⟨j, Nat.lt_of_lt_of_le hj (Nat.lt_of_succ_lt hk).le⟩ (by dsimp; omega)
        (by dsimp; omega) α s β
  have hm1 := updateBondRank_self r k hk ρ (i := ⟨k + 1, Nat.lt_succ_of_lt hk⟩) rfl
  have hp1 : prefixVertUnfold T' (k + 1) hk.le = (P * Q).submatrix e (finCongr hm1) := by
    rw [prefixVertUnfold_succ_eq_kronecker_mul, hpT']
    ext I₁ γ
    simp only [submatrix_apply, id_eq, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      P, e]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← (finCongr (updateBondRank_of_ne r k hk ρ
      (i := ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hk)⟩)
      (j := ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hk)⟩))).symm.sum_comp]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [T', updateCorePair_cores_curr]
  have hp'' : prefixVertUnfold T'' (k + 1) hk.le =
      (prefixVertUnfold T' (k + 1) hk.le).submatrix id (finCongr (hr'' (k + 1) le_rfl)) :=
    prefixVertUnfold_congr_adap (k + 1) hk.le hr'' hc''
  let B : Matrix (Fin ρ) (TTSuffixIdx n (k + 1)) ℝ :=
    (suffixHorizUnfold T'' (k + 1) hk.le).submatrix
      (finCongr ((hr'' (k + 1) le_rfl).trans hm1).symm) id
  have hU'' : ttUnfold (k + 1) hk.le T''.eval = (P * (Q * B)).submatrix e id := by
    rw [ttUnfold_eval_eq_mul T'' (k + 1) hk.le, hp'', hp1]
    ext I₁ I₂
    simp only [Matrix.mul_apply, submatrix_apply, id_eq, B]
    rw [← (finCongr ((hr'' (k + 1) le_rfl).trans hm1)).symm.sum_comp]
    simp only [finCongr_symm_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hD₁ : ttUnfold (k + 1) hk.le (T.eval - T'.eval) =
      (P * ((1 - Q * Qᵀ) * A)).submatrix e id := by
    rw [← ttUnfoldLinearEquiv_apply (R := ℝ), map_sub, ttUnfoldLinearEquiv_apply,
      ttUnfoldLinearEquiv_apply, ttUnfold_eval_eq_multi_factors T k (Nat.lt_of_succ_lt hk),
      ttUnfold_updateCorePair_proj T k hk Q]
    ext I₁ I₂; simp [P, A, e, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
  have hD₂ : ttUnfold (k + 1) hk.le (T'.eval - T''.eval) =
      (P * (Q * (Qᵀ * A - B))).submatrix e id := by
    rw [← ttUnfoldLinearEquiv_apply (R := ℝ), map_sub, ttUnfoldLinearEquiv_apply,
      ttUnfoldLinearEquiv_apply, ttUnfold_updateCorePair_proj T k hk Q, hU'']
    ext I₁ I₂; simp [P, A, e, Matrix.mul_sub, Matrix.mul_assoc]
  have dinner : ⟪ttUnfold (k + 1) hk.le (T.eval - T'.eval),
      ttUnfold (k + 1) hk.le (T'.eval - T''.eval)⟫_ℝ = 0 := by
    rw [hD₁, hD₂, frobenius_inner_submatrix_left_adap, hP.frobenius_inner_mul_left,
      real_inner_comm, frobenius_inner_mul_left_adj]
    have hzero : Qᵀ * ((1 - Q * Qᵀ) * A) = 0 := by
      rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc Qᵀ Q Qᵀ,
        isOrthonormalCols_iff.mp hQ, Matrix.one_mul, sub_self, Matrix.zero_mul]
    rw [hzero, inner_zero_right]
  rw [← frobeniusNorm_ttUnfold (k + 1) hk.le (T.eval - T''.eval),
    ← frobeniusNorm_ttUnfold (k + 1) hk.le (T.eval - T'.eval),
    ← frobeniusNorm_ttUnfold (k + 1) hk.le (T'.eval - T''.eval)]
  have hsum : ttUnfold (k + 1) hk.le (T.eval - T''.eval) =
      ttUnfold (k + 1) hk.le (T.eval - T'.eval) + ttUnfold (k + 1) hk.le (T'.eval - T''.eval) := by
    rw [← ttUnfoldLinearEquiv_apply (R := ℝ), ← ttUnfoldLinearEquiv_apply (R := ℝ),
      ← ttUnfoldLinearEquiv_apply (R := ℝ), ← map_add, sub_add_sub_cancel]
  rw [hsum, norm_add_sq_real, dinner, mul_zero, add_zero]

section SweepHelpers
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
  (T : TTDecomposition d n r ℝ) (τ : ℝ)
  (bInitOf : (k : ℕ) → k + 1 < d → ℕ → ℕ) (f_inc : ℝ)
  (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ)

/-- Recursive state `(r_curr, T_curr)` reached at mode `target` (`target + 1 < d`) along
`adapSweepAuxWith`. -/
@[nolint defsWithUnderscore]
noncomputable def adapSweepStateAtWith (k : ℕ) (r_curr : Fin (d + 1) → ℕ)
    (hr_gt : ∀ j : Fin (d + 1), k < j.1 → r_curr j = r j)
    (T_curr : TTDecomposition d n r_curr ℝ) {colW : ℕ}
    (W : ∀ t : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ)
    (target : ℕ) (ht : target + 1 < d) (hkt : k ≤ target) :
    Σ r_at : Fin (d + 1) → ℕ,
      (PLift (∀ j : Fin (d + 1), target < j.1 → r_at j = r j)) ×
      TTDecomposition d n r_at ℝ ×
      (Σ colW_at : ℕ, ∀ t : Fin (d - (target + 1)),
        Matrix (Fin (r ⟨target + 1 + t.1, by omega⟩)) (Fin colW_at) ℝ) :=
  if hkeq : k = target then
    ⟨r_curr, ⟨fun j hj ↦ hr_gt j (hkeq ▸ hj)⟩, T_curr, ⟨colW, fun t ↦
      (W ⟨t.1, by omega⟩).submatrix (finCongr (congr_arg r (Fin.ext (by dsimp; omega)))) id⟩⟩
  else
    let hk : k + 1 < d := by omega
    let step := adapModeStepWith T τ bInitOf f_inc Ω_stream k hk r_curr hr_gt T_curr W
    have hr_gt' : ∀ j : Fin (d + 1), k + 1 < j.1 → updateBondRank r_curr k hk step.1 j = r j :=
      fun j hj ↦ (updateBondRank_of_ne r_curr k hk step.1 (i := j) (j := j)).trans
        (hr_gt j (by omega))
    adapSweepStateAtWith (k + 1) (updateBondRank r_curr k hk step.1)
      hr_gt' step.2.2.2.1 step.2.2.2.2.1.2 target ht (by omega)
termination_by d - k
decreasing_by omega

private lemma adapSweepStateAtWith_self (k : ℕ) (hk : k + 1 < d) (r_curr : Fin (d + 1) → ℕ)
    (hr_gt : ∀ j : Fin (d + 1), k < j.1 → r_curr j = r j)
    (T_curr : TTDecomposition d n r_curr ℝ) {colW : ℕ}
    (W : ∀ t : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ) :
    adapSweepStateAtWith T τ bInitOf f_inc Ω_stream k r_curr hr_gt T_curr W k hk le_rfl =
      ⟨r_curr, ⟨hr_gt⟩, T_curr, ⟨colW, fun t ↦ (W ⟨t.1, t.2⟩).submatrix
        (finCongr (congr_arg r (Fin.ext (by simp)))) id⟩⟩ := by
  rw [adapSweepStateAtWith]; simp

private lemma adapSweepStateAtWith_step (k : ℕ) (r_curr : Fin (d + 1) → ℕ)
    (hr_gt : ∀ j : Fin (d + 1), k < j.1 → r_curr j = r j)
    (T_curr : TTDecomposition d n r_curr ℝ) {colW : ℕ}
    (W : ∀ t : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + t.1, by omega⟩)) (Fin colW) ℝ)
    (target : ℕ) (ht : target + 1 < d) (hkt : k ≤ target) (hne : k ≠ target) :
    adapSweepStateAtWith T τ bInitOf f_inc Ω_stream k r_curr hr_gt T_curr W target ht hkt =
      let hk : k + 1 < d := by omega
      let step := adapModeStepWith T τ bInitOf f_inc Ω_stream k hk r_curr hr_gt T_curr W
      let hr_gt' : ∀ j : Fin (d + 1), k + 1 < j.1 → updateBondRank r_curr k hk step.1 j = r j :=
        fun j hj ↦ (updateBondRank_of_ne r_curr k hk step.1 (i := j) (j := j)).trans
          (hr_gt j (by omega))
      adapSweepStateAtWith T τ bInitOf f_inc Ω_stream (k + 1) (updateBondRank r_curr k hk step.1)
        hr_gt' step.2.2.2.1 step.2.2.2.2.1.2 target ht (by omega) := by
  rw [adapSweepStateAtWith]; simp [hne]

private lemma tt_sigma_cores_eq {p₁ p₂ : Σ r : Fin (d + 1) → ℕ, TTDecomposition d n r ℝ}
    (h : p₁ = p₂) (j : Fin d) (α s β) :
    p₁.2.cores j α s β = p₂.2.cores j (Fin.cast (congr_arg (fun x ↦ x.1 j.castSucc) h) α) s
      (Fin.cast (congr_arg (fun x ↦ x.1 j.succ) h) β) := by cases h; rfl

private lemma tt_sigma_eval_eq {p₁ p₂ : Σ r : Fin (d + 1) → ℕ, TTDecomposition d n r ℝ}
    (h : p₁ = p₂) [NeZero (p₁.1 0)] [NeZero (p₁.1 (Fin.last d))]
    [NeZero (p₂.1 0)] [NeZero (p₂.1 (Fin.last d))] : p₁.2.eval = p₂.2.eval := by cases h; rfl

private lemma adapSweepAuxWith_prefix_cores :
    ∀ (t k : ℕ), d - k = t →
    ∀ (r_curr : Fin (d + 1) → ℕ)
      (hr_gt : ∀ j : Fin (d + 1), k < j.1 → r_curr j = r j)
      (hr_last : r_curr (Fin.last d) = r (Fin.last d))
      (T_curr : TTDecomposition d n r_curr ℝ) {colW : ℕ}
      (W : ∀ u : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + u.1, by omega⟩)) (Fin colW) ℝ)
      (horth : ∀ p : Fin d, p.1 < k → (vertUnfold (T_curr.cores p)).IsOrthonormalCols),
      let out := adapSweepAuxWith T τ bInitOf f_inc Ω_stream k r_curr hr_gt T_curr W
      ∀ (j : ℕ) (hj : j < k) (hjd : j < d) (α x β),
        out.2.cores ⟨j, hjd⟩ α x β =
          T_curr.cores ⟨j, hjd⟩
            (Fin.cast ((adapSweepAuxWith_spec T τ bInitOf f_inc Ω_stream k r_curr hr_gt hr_last
              T_curr W horth).2.2.2.1 ⟨j, by omega⟩ hj.le) α) x
            (Fin.cast ((adapSweepAuxWith_spec T τ bInitOf f_inc Ω_stream k r_curr hr_gt hr_last
              T_curr W horth).2.2.2.1 ⟨j + 1, by omega⟩ hj) β) := by
  intro t
  induction t using Nat.strong_induction_on with | ind t ih => ?_
  intro k hkt r_curr hr_gt hr_last T_curr colW W horth out j hj hjd α x β
  by_cases hk : k + 1 < d
  · let step := adapModeStepWith T τ bInitOf f_inc Ω_stream k hk r_curr hr_gt T_curr W
    let r_next := updateBondRank r_curr k hk step.1
    have hr_gt' : ∀ q : Fin (d + 1), k + 1 < q.1 → r_next q = r q :=
      fun q hq ↦ (updateBondRank_of_ne r_curr k hk step.1 (i := q) (j := q)).trans
        (hr_gt q (by omega))
    have hr_last' : r_next (Fin.last d) = r (Fin.last d) :=
      (updateBondRank_of_ne r_curr k hk step.1 (i := Fin.last d) (j := Fin.last d)).trans hr_last
    have horth' := adapModeStepWith_vert_orth T τ bInitOf f_inc Ω_stream k hk r_curr hr_gt
      T_curr W horth
    have hout : out = adapSweepAuxWith T τ bInitOf f_inc Ω_stream (k + 1) r_next hr_gt'
        step.2.2.2.1 step.2.2.2.2.1.2 := by
      dsimp only [out]; rw [adapSweepAuxWith]; simp [hk, step, r_next]
    have hrec := ih (d - (k + 1)) (by omega) (k + 1) rfl r_next hr_gt' hr_last' step.2.2.2.1
      step.2.2.2.2.1.2 horth' j (by omega) hjd
      (Fin.cast (congr_arg (fun x ↦ x.1 ⟨j, by omega⟩) hout) α) x
      (Fin.cast (congr_arg (fun x ↦ x.1 ⟨j + 1, by omega⟩) hout) β)
    have hstep_other : ∀ α' β',
        step.2.2.2.1.cores ⟨j, hjd⟩ α' x β' =
          T_curr.cores ⟨j, hjd⟩
            (Fin.cast (updateBondRank_of_ne r_curr k hk step.1) α') x
            (Fin.cast (updateBondRank_of_ne r_curr k hk step.1) β') := fun α' β' ↦ by
      dsimp only [step, adapModeStepWith]
      exact updateCorePair_cores_other T_curr k hk _ _ _ ⟨j, hjd⟩ (by dsimp; omega)
        (by dsimp; omega) α' x β'
    have hout_val := tt_sigma_cores_eq hout ⟨j, hjd⟩ α x β
    rw [hout_val, hrec, hstep_other]
    exact congr_arg₂ (T_curr.cores ⟨j, hjd⟩ · x ·) (Fin.ext rfl) (Fin.ext rfl)
  · have hout : out = ⟨r_curr, T_curr⟩ := by
      dsimp only [out]; rw [adapSweepAuxWith]; simp [hk]
    rw [tt_sigma_cores_eq hout ⟨j, hjd⟩ α x β]

private lemma adapSweepAuxWith_pythagoras_core [NeZero (r (Fin.last d))] :
    ∀ (t k : ℕ), d - k = t →
    ∀ (r_curr : Fin (d + 1) → ℕ)
      (hr_gt : ∀ j : Fin (d + 1), k < j.1 → r_curr j = r j)
      [NeZero (r_curr 0)] [NeZero (r_curr (Fin.last d))]
      (hr0_curr : r_curr 0 = 1) (hrd_curr : r_curr (Fin.last d) = r (Fin.last d))
      (T_curr : TTDecomposition d n r_curr ℝ)
      (horth : ∀ p : Fin d, p.1 < k → (vertUnfold (T_curr.cores p)).IsOrthonormalCols)
      (hsuf_cores : ∀ (j : ℕ) (hkj : k < j) (hj : j < d) (α x β),
        T_curr.cores ⟨j, hj⟩ α x β =
          T.cores ⟨j, hj⟩ (Fin.cast (hr_gt ⟨j, Nat.lt_succ_of_lt hj⟩ hkj) α) x
            (Fin.cast (hr_gt ⟨j + 1, Nat.succ_lt_succ hj⟩ (Nat.lt_succ_of_lt hkj)) β))
      {colW : ℕ}
      (W : ∀ u : Fin (d - (k + 1)), Matrix (Fin (r ⟨k + 1 + u.1, by omega⟩)) (Fin colW) ℝ),
      let out := adapSweepAuxWith T τ bInitOf f_inc Ω_stream k r_curr hr_gt T_curr W
      let _ : NeZero (out.1 0) :=
        ⟨(adapSweepAuxWith_spec T τ bInitOf f_inc Ω_stream k r_curr hr_gt hrd_curr T_curr W
          horth).2.1 ▸ NeZero.ne (r_curr 0)⟩
      let _ : NeZero (out.1 (Fin.last d)) :=
        ⟨(adapSweepAuxWith_spec T τ bInitOf f_inc Ω_stream k r_curr hr_gt hrd_curr T_curr W
          horth).2.2.1 ▸ NeZero.ne (r (Fin.last d))⟩
      frobeniusNorm (T_curr.eval - out.2.eval) ^ 2 =
        ∑ m : Fin (d - 1),
          if hkm : k ≤ m.1 then
            let hm := Nat.lt_sub_iff_add_lt.mp m.2
            let st := adapSweepStateAtWith T τ bInitOf f_inc Ω_stream k r_curr hr_gt T_curr W
              m.1 hm hkm
            let step := adapModeStepWith T τ bInitOf f_inc Ω_stream m.1 hm st.1 st.2.1.down
              st.2.2.1 st.2.2.2.2
            let Qm := step.2.2.1
            let Vm := (coreVertUnfold st.2.2.1 m.1 (Nat.lt_of_succ_lt hm)).submatrix id
              (finCongr (st.2.1.down ⟨m.1 + 1, Nat.lt_succ_of_lt hm⟩
                (Nat.lt_succ_self m.1)).symm)
            ‖(1 - Qm * Qmᵀ) * (Vm * suffixHorizUnfold T (m.1 + 1) hm.le)‖ ^ 2
          else 0 := by
  intro t
  induction t using Nat.strong_induction_on with | ind t ih => ?_
  intro k hkt r_curr hr_gt i0_curr id_curr hr0_curr hrd_curr T_curr horth hsuf_cores colW W
  dsimp only
  let out := adapSweepAuxWith T τ bInitOf f_inc Ω_stream k r_curr hr_gt T_curr W
  have hspec := adapSweepAuxWith_spec T τ bInitOf f_inc Ω_stream k r_curr hr_gt hrd_curr T_curr W
    horth
  have i0_out : NeZero (out.1 0) := ⟨hspec.2.1 ▸ NeZero.ne (r_curr 0)⟩
  have id_out : NeZero (out.1 (Fin.last d)) := ⟨hspec.2.2.1 ▸ NeZero.ne (r (Fin.last d))⟩
  by_cases hk : k + 1 < d
  · let step := adapModeStepWith T τ bInitOf f_inc Ω_stream k hk r_curr hr_gt T_curr W
    let r_next := updateBondRank r_curr k hk step.1
    have hr_gt' : ∀ j : Fin (d + 1), k + 1 < j.1 → r_next j = r j :=
      fun j hj ↦ (updateBondRank_of_ne r_curr k hk step.1 (i := j) (j := j)).trans
        (hr_gt j (by omega))
    have hr0_next : r_next 0 = 1 :=
      (updateBondRank_of_ne r_curr k hk step.1 (i := 0) (j := 0)).trans hr0_curr
    have hrd_next : r_next (Fin.last d) = r (Fin.last d) :=
      (updateBondRank_of_ne r_curr k hk step.1 (i := Fin.last d) (j := Fin.last d)).trans hrd_curr
    have i0_next : NeZero (r_next 0) := ⟨by rw [hr0_next]; exact Nat.one_ne_zero⟩
    have id_next : NeZero (r_next (Fin.last d)) := ⟨by rw [hrd_next]; exact NeZero.ne _⟩
    have hQ_f : step.2.2.1.IsOrthonormalCols := by
      dsimp only [step, adapModeStepWith]
      exact (adapPhase2Loop_spec T k hk _ τ f_inc Ω_stream _ 1 _ _ _ _
        (isOrthonormalCols_thinQRQ _ _) rfl).1
    let V_k := (coreVertUnfold T_curr k (Nat.lt_of_succ_lt hk)).submatrix id
      (finCongr (hr_gt ⟨k + 1, by omega⟩ (Nat.lt_succ_self k)).symm)
    let rBar := coreMaxPossibleRank (n ⟨k, Nat.lt_of_succ_lt hk⟩)
      (r_curr ⟨k, Nat.lt_of_succ_lt (Nat.lt_succ_of_lt hk)⟩) (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩)
    let b_init := min (bInitOf k hk rBar) rBar
    have hb_le : b_init ≤ rBar := Nat.min_le_right _ _
    have hb_rows : b_init ≤ Fintype.card (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩) ×
        Fin (r_curr ⟨k, Nat.lt_of_succ_lt (Nat.lt_succ_of_lt hk)⟩)) := by
      simpa using hb_le.trans (coreMaxPossibleRank_le_rows _ _ _)
    let W_p1 := expandKRPContractions T k hk (colQ := 0) (b := b_init) W
      (fun u ↦ Ω_stream k 0 ⟨k + 1 + u.1, add_lt_of_fin_sub u⟩ ((0 + b_init) - colW))
    have hfin_k1 : (⟨k + 1 + (⟨0, Nat.zero_lt_sub_of_lt hk⟩ : Fin (d - (k + 1))).1,
          Nat.lt_succ_of_lt (add_lt_of_fin_sub ⟨0, Nat.zero_lt_sub_of_lt hk⟩)⟩ : Fin (d + 1)) =
        ⟨k + 1, Nat.lt_succ_of_lt hk⟩ := Fin.ext (Nat.add_zero (k + 1))
    let W_k1_init := sliceCols ((W_p1 ⟨0, by omega⟩).submatrix
      (finCongr (congr_arg r hfin_k1)) id) 0 b_init (Nat.le_max_right _ _)
    let Q_init := thinQRQ (V_k * W_k1_init) hb_rows
    let H_init := (Q_initᵀ * V_k) * coreHorizUnfold T (k + 1) hk
    let p2_loop := adapPhase2Loop T k hk V_k τ f_inc Ω_stream rBar 1 hb_le Q_init H_init W_p1
    have hH_spec : p2_loop.2.2.2.1 = (p2_loop.2.2.1ᵀ * V_k) * coreHorizUnfold T (k + 1) hk :=
      (adapPhase2Loop_spec T k hk V_k τ f_inc Ω_stream rBar 1 hb_le Q_init H_init W_p1
        (isOrthonormalCols_thinQRQ _ _) rfl).2.2.1
    have hstep_eq : step.2.2.2.1 = updateCorePair T_curr k hk step.1 step.2.2.1
        ((step.2.2.1ᵀ * coreVertUnfold T_curr k (Nat.lt_of_succ_lt hk)) *
          coreHorizUnfold T_curr (k + 1) hk) := by
      dsimp only [step, adapModeStepWith]
      change updateCorePair T_curr k hk p2_loop.1 p2_loop.2.2.1
          (p2_loop.2.2.2.1.submatrix id
            (Equiv.prodCongr (finCongr (hr_gt ⟨k + 2, by omega⟩ (by simp))) (Equiv.refl _))) =
        updateCorePair T_curr k hk p2_loop.1 p2_loop.2.2.1
          ((p2_loop.2.2.1ᵀ * coreVertUnfold T_curr k (Nat.lt_of_succ_lt hk)) *
            coreHorizUnfold T_curr (k + 1) hk)
      congr 1; ext α ⟨β, s⟩
      simp only [submatrix_apply, id_eq, Equiv.prodCongr_apply]
      change p2_loop.2.2.2.1 α (Fin.cast (hr_gt ⟨k + 2, by omega⟩ (by simp)) β, s) =
        ((p2_loop.2.2.1ᵀ * coreVertUnfold T_curr k (Nat.lt_of_succ_lt hk)) *
          coreHorizUnfold T_curr (k + 1) hk) α (β, s)
      rw [congr_fun (congr_fun hH_spec α)
        (Fin.cast (hr_gt ⟨k + 2, by omega⟩ (by simp)) β, s)]
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, transpose_apply, submatrix_apply, id_eq,
        V_k]
      rw [← (finCongr (hr_gt ⟨k + 1, by omega⟩ (Nat.lt_succ_self k))).symm.sum_comp]
      refine Finset.sum_congr rfl fun γ _ ↦ congr_arg _ ?_
      simp only [horizUnfold_apply]
      have hce := hsuf_cores (k + 1) (Nat.lt_succ_self k) hk
        ((finCongr (hr_gt ⟨k + 1, by omega⟩ (Nat.lt_succ_self k))).symm γ) s β
      exact (hce.trans (congr_arg (fun c ↦ T.cores ⟨k + 1, hk⟩ c s _) (Fin.ext rfl))).symm
    have horth' := adapModeStepWith_vert_orth T τ bInitOf f_inc Ω_stream k hk r_curr hr_gt
      T_curr W horth
    have hrec_spec := adapSweepAuxWith_spec T τ bInitOf f_inc Ω_stream (k + 1) r_next hr_gt'
      hrd_next step.2.2.2.1 step.2.2.2.2.1.2 horth'
    have hout_eq : out = adapSweepAuxWith T τ bInitOf f_inc Ω_stream (k + 1) r_next hr_gt'
        step.2.2.2.1 step.2.2.2.2.1.2 := by
      dsimp only [out]; rw [adapSweepAuxWith]; simp [hk, step, r_next]
    let out_rec := adapSweepAuxWith T τ bInitOf f_inc Ω_stream (k + 1) r_next hr_gt'
      step.2.2.2.1 step.2.2.2.2.1.2
    have hstep_cast : ∀ (j : ℕ) (hj : j < k + 1) α s β,
        out.2.cores ⟨j, Nat.lt_trans hj hk⟩ α s β =
          (updateCorePair T_curr k hk step.1 step.2.2.1
            ((step.2.2.1ᵀ * coreVertUnfold T_curr k (Nat.lt_of_succ_lt hk)) *
              coreHorizUnfold T_curr (k + 1) hk)).cores ⟨j, Nat.lt_trans hj hk⟩
            (Fin.cast ((congr_arg (fun x ↦ x.1 ⟨j, by omega⟩) hout_eq).trans
              (hrec_spec.2.2.2.1 ⟨j, by omega⟩ hj.le)) α) s
            (Fin.cast ((congr_arg (fun x ↦ x.1 ⟨j + 1, by omega⟩) hout_eq).trans
              (hrec_spec.2.2.2.1 ⟨j + 1, by omega⟩ hj)) β) := fun j hj α s β ↦ by
      have hpc := adapSweepAuxWith_prefix_cores T τ bInitOf f_inc Ω_stream (d - (k + 1)) (k + 1)
        rfl r_next hr_gt' hrd_next step.2.2.2.1 step.2.2.2.2.1.2 horth' j hj
        (Nat.lt_trans hj hk) (Fin.cast (congr_arg (fun x ↦ x.1 ⟨j, by omega⟩) hout_eq) α) s
        (Fin.cast (congr_arg (fun x ↦ x.1 ⟨j + 1, by omega⟩) hout_eq) β)
      have hstep_cores : ∀ α' β', step.2.2.2.1.cores ⟨j, Nat.lt_trans hj hk⟩ α' s β' =
          (updateCorePair T_curr k hk step.1 step.2.2.1
            ((step.2.2.1ᵀ * coreVertUnfold T_curr k (Nat.lt_of_succ_lt hk)) *
              coreHorizUnfold T_curr (k + 1) hk)).cores ⟨j, Nat.lt_trans hj hk⟩ α' s β' := by
        rw [hstep_eq]; intro _ _; rfl
      rw [tt_sigma_cores_eq hout_eq ⟨j, Nat.lt_trans hj hk⟩ α s β, hpc, hstep_cores]
      exact congr_arg₂ _ (Fin.ext rfl) (Fin.ext rfl)
    have hpyth := frobeniusNorm_sq_sub_updateCorePair_pythagoras hr0_curr T_curr k hk horth
      step.2.2.1 hQ_f out.2 (fun j hj ↦ (congr_arg (fun x ↦ x.1 ⟨j, by omega⟩) hout_eq).trans
        (hrec_spec.2.2.2.1 ⟨j, by omega⟩ hj)) hstep_cast
    have hstep_norm := frobeniusNorm_sub_updateCorePair hr0_curr T_curr k hk horth step.2.2.1
    have hsuf_next : ∀ (j : ℕ) (hkj : k + 1 < j) (hj : j < d) (α x β),
        step.2.2.2.1.cores ⟨j, hj⟩ α x β =
          T.cores ⟨j, hj⟩ (Fin.cast (hr_gt' ⟨j, Nat.lt_succ_of_lt hj⟩ hkj) α) x
            (Fin.cast (hr_gt' ⟨j + 1, Nat.succ_lt_succ hj⟩
              (Nat.lt_succ_of_lt hkj)) β) := fun j hkj hj α x β ↦ by
      rw [hstep_eq, updateCorePair_cores_other T_curr k hk _ _ _ ⟨j, hj⟩ (by dsimp; omega)
        (by dsimp; omega), hsuf_cores j (by omega) hj]
      exact congr_arg₂ (T.cores ⟨j, hj⟩ · x ·) (Fin.ext rfl) (Fin.ext rfl)
    have hrec_norm := ih (d - (k + 1)) (by omega) (k + 1) rfl r_next hr_gt' hr0_next hrd_next
      step.2.2.2.1 horth' hsuf_next step.2.2.2.2.1.2
    have hstep_eq_eval : (updateCorePair T_curr k hk step.1 step.2.2.1
        ((step.2.2.1ᵀ * coreVertUnfold T_curr k (Nat.lt_of_succ_lt hk)) *
          coreHorizUnfold T_curr (k + 1) hk)).eval = step.2.2.2.1.eval := by
      have _ : NeZero (updateBondRank r_curr k hk step.1 0) := i0_next
      have _ : NeZero (updateBondRank r_curr k hk step.1 (Fin.last d)) := id_next
      rw [hstep_eq]
    have _ : NeZero (out_rec.1 0) := ⟨hrec_spec.2.1 ▸ NeZero.ne (r_next 0)⟩
    have _ : NeZero (out_rec.1 (Fin.last d)) :=
      ⟨hrec_spec.2.2.1 ▸ NeZero.ne (r (Fin.last d))⟩
    have hmat_k : coreVertUnfold T_curr k (Nat.lt_of_succ_lt hk) *
          suffixHorizUnfold T_curr (k + 1) hk.le = V_k * suffixHorizUnfold T (k + 1) hk.le := by
      rw [suffixHorizUnfold_congr_adap (k + 1) hk.le
        (fun j hj _ ↦ hr_gt ⟨j, by omega⟩ hj) hsuf_cores]
      ext p I₂; simp only [Matrix.mul_apply, submatrix_apply, id_eq, V_k]
      exact (finCongr (hr_gt ⟨k + 1, by omega⟩ (Nat.lt_succ_self k))).sum_comp fun β ↦
        coreVertUnfold T_curr k (Nat.lt_of_succ_lt hk) p
          ((finCongr (hr_gt ⟨k + 1, by omega⟩ (Nat.lt_succ_self k))).symm β) *
          suffixHorizUnfold T (k + 1) hk.le β I₂
    rw [hpyth, hstep_norm, hmat_k, hstep_eq_eval, tt_sigma_eval_eq hout_eq, hrec_norm]
    have hst_congr :
        ∀ {mv : ℕ} (hmv : mv + 1 < d) {r₁ r₂ : Fin (d + 1) → ℕ}
          {hr₁ : PLift (∀ j : Fin (d + 1), mv < j.1 → r₁ j = r j)}
          {hr₂ : PLift (∀ j : Fin (d + 1), mv < j.1 → r₂ j = r j)}
          {T₁ : TTDecomposition d n r₁ ℝ} {T₂ : TTDecomposition d n r₂ ℝ} {w₁ w₂ : ℕ}
          {W₁ : ∀ t : Fin (d - (mv + 1)),
            Matrix (Fin (r ⟨mv + 1 + t.1, Nat.lt_succ_of_lt (add_lt_of_fin_sub t)⟩))
              (Fin w₁) ℝ}
          {W₂ : ∀ t : Fin (d - (mv + 1)),
            Matrix (Fin (r ⟨mv + 1 + t.1, Nat.lt_succ_of_lt (add_lt_of_fin_sub t)⟩))
              (Fin w₂) ℝ}
          (_h : (⟨r₁, hr₁, T₁, ⟨w₁, W₁⟩⟩ :
            Σ r_at : Fin (d + 1) → ℕ,
              (PLift (∀ j : Fin (d + 1), mv < j.1 → r_at j = r j)) ×
              TTDecomposition d n r_at ℝ ×
              (Σ colW_at : ℕ, ∀ t : Fin (d - (mv + 1)),
                Matrix (Fin (r ⟨mv + 1 + t.1, Nat.lt_succ_of_lt (add_lt_of_fin_sub t)⟩))
                  (Fin colW_at) ℝ)) = ⟨r₂, hr₂, T₂, ⟨w₂, W₂⟩⟩),
          let s₁ := adapModeStepWith T τ bInitOf f_inc Ω_stream mv hmv r₁ hr₁.down T₁ W₁
          let s₂ := adapModeStepWith T τ bInitOf f_inc Ω_stream mv hmv r₂ hr₂.down T₂ W₂
          let V₁ := (coreVertUnfold T₁ mv (Nat.lt_of_succ_lt hmv)).submatrix id
            (finCongr (hr₁.down ⟨mv + 1, Nat.lt_succ_of_lt hmv⟩ (Nat.lt_succ_self mv)).symm)
          let V₂ := (coreVertUnfold T₂ mv (Nat.lt_of_succ_lt hmv)).submatrix id
            (finCongr (hr₂.down ⟨mv + 1, Nat.lt_succ_of_lt hmv⟩ (Nat.lt_succ_self mv)).symm)
          ‖(1 - s₁.2.2.1 * s₁.2.2.1ᵀ) * (V₁ * suffixHorizUnfold T (mv + 1) hmv.le)‖ ^ 2 =
            ‖(1 - s₂.2.2.1 * s₂.2.2.1ᵀ) * (V₂ * suffixHorizUnfold T (mv + 1) hmv.le)‖ ^ 2 := by
      intro mv hmv r₁ r₂ hr₁ hr₂ T₁ T₂ w₁ w₂ W₁ W₂ h; cases h; rfl
    have hterm_eq : ∀ m : Fin (d - 1),
        (if hkm : k ≤ m.1 then
          let hm := Nat.lt_sub_iff_add_lt.mp m.2
          let st := adapSweepStateAtWith T τ bInitOf f_inc Ω_stream k r_curr hr_gt T_curr W
            m.1 hm hkm
          let s0 := adapModeStepWith T τ bInitOf f_inc Ω_stream m.1 hm st.1 st.2.1.down
            st.2.2.1 st.2.2.2.2
          let V0 := (coreVertUnfold st.2.2.1 m.1 (Nat.lt_of_succ_lt hm)).submatrix id
            (finCongr (st.2.1.down ⟨m.1 + 1, Nat.lt_succ_of_lt hm⟩ (Nat.lt_succ_self m.1)).symm)
          ‖(1 - s0.2.2.1 * s0.2.2.1ᵀ) * (V0 * suffixHorizUnfold T (m.1 + 1) hm.le)‖ ^ 2
        else 0) =
        (if m.1 = k then
          ‖(1 - step.2.2.1 * step.2.2.1ᵀ) * (V_k * suffixHorizUnfold T (k + 1) hk.le)‖ ^ 2
        else 0) +
        (if hkm' : k + 1 ≤ m.1 then
          let hm := Nat.lt_sub_iff_add_lt.mp m.2
          let st := adapSweepStateAtWith T τ bInitOf f_inc Ω_stream (k + 1) r_next hr_gt'
            step.2.2.2.1 step.2.2.2.2.1.2 m.1 hm hkm'
          let s1 := adapModeStepWith T τ bInitOf f_inc Ω_stream m.1 hm st.1 st.2.1.down
            st.2.2.1 st.2.2.2.2
          let V1 := (coreVertUnfold st.2.2.1 m.1 (Nat.lt_of_succ_lt hm)).submatrix id
            (finCongr (st.2.1.down ⟨m.1 + 1, Nat.lt_succ_of_lt hm⟩ (Nat.lt_succ_self m.1)).symm)
          ‖(1 - s1.2.2.1 * s1.2.2.1ᵀ) * (V1 * suffixHorizUnfold T (m.1 + 1) hm.le)‖ ^ 2
        else 0) := fun m ↦ by
      by_cases hm_eq : m.1 = k
      · obtain ⟨mv, hm_lt⟩ := m; dsimp only at hm_eq; subst hm_eq
        have hle : mv ≤ mv := le_rfl
        have hnot : ¬ mv + 1 ≤ mv := by omega
        simp only [↓reduceIte, hle, ↓reduceDIte, hnot, add_zero]
        have hW_id : (fun t : Fin (d - (mv + 1)) ↦ (W ⟨t.1, t.2⟩).submatrix
            (finCongr (congr_arg r (Fin.ext (by simp)))) id) = W := by ext t α c; simp
        have hst_eq : adapSweepStateAtWith T τ bInitOf f_inc Ω_stream mv r_curr hr_gt T_curr W
            mv hk hle = ⟨r_curr, ⟨hr_gt⟩, T_curr, ⟨colW, W⟩⟩ := by
          rw [adapSweepStateAtWith_self]
          exact congr_arg (fun w ↦ (⟨r_curr, ⟨hr_gt⟩, T_curr, ⟨colW, w⟩⟩ :
            Σ r_at : Fin (d + 1) → ℕ,
              (PLift (∀ j : Fin (d + 1), mv < j.1 → r_at j = r j)) ×
              TTDecomposition d n r_at ℝ ×
              (Σ colW_at : ℕ, ∀ t : Fin (d - (mv + 1)),
                Matrix (Fin (r ⟨mv + 1 + t.1, Nat.lt_succ_of_lt (add_lt_of_fin_sub t)⟩))
                  (Fin colW_at) ℝ))) hW_id
        exact hst_congr hk hst_eq
      · by_cases hkm : k ≤ m.1
        · have hkm' : k + 1 ≤ m.1 := by omega
          simp only [hm_eq, ↓reduceIte, hkm, ↓reduceDIte, hkm', zero_add]
          exact hst_congr (by omega) (adapSweepStateAtWith_step T τ bInitOf f_inc Ω_stream k r_curr
            hr_gt T_curr W m.1 (Nat.lt_sub_iff_add_lt.mp m.2) hkm (fun h ↦ hm_eq h.symm))
        · have hkm' : ¬ k + 1 ≤ m.1 := by omega
          simp [hm_eq, hkm, hkm']
    simp_rw [hterm_eq, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨k, by omega⟩
      (fun m _ hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hm)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · have hout_eq : out = ⟨r_curr, T_curr⟩ := by
      dsimp only [out]; rw [adapSweepAuxWith]; simp [hk]
    rw [tt_sigma_eval_eq hout_eq, sub_self, frobeniusNorm_zero, sq, mul_zero]
    exact (Finset.sum_eq_zero fun m _ ↦ dite_eq_right_iff.mpr fun h ↦ by
      have := m.2; omega).symm

end SweepHelpers

section ModeAccessors
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
  (T : TTDecomposition d n r ℝ) (nrmx ε : ℝ)
  (bInitOf : (k : ℕ) → k + 1 < d → ℕ → ℕ) (f_inc : ℝ) {r_init : ℕ}
  (Ω_init : ∀ t : Fin (d - 1), Matrix (Fin (n ⟨1 + t.1, by omega⟩)) (Fin r_init) ℝ)
  (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ)

/-- State `(r_curr, T_curr, W_curr)` entering mode `k` of `ttRoundingRandOrthKRPAdaptiveWith`. -/
@[nolint defsWithUnderscore]
noncomputable def adapSweepStateAt (k : ℕ) (hk : k + 1 < d) :=
  adapSweepStateAtWith T (ttRoundingThreshold nrmx ε d) bInitOf f_inc Ω_stream 0 r
    (fun _ _ ↦ rfl) T (initialKRPContractions T Ω_init) k hk (Nat.zero_le k)

/-- Left bond rank `r_curr k` entering mode `k` of `ttRoundingRandOrthKRPAdaptiveWith`. -/
@[nolint defsWithUnderscore]
noncomputable def adapModeRankL (k : ℕ) (hk : k + 1 < d) : ℕ :=
  (adapSweepStateAt T nrmx ε bInitOf f_inc Ω_init Ω_stream k hk).1
    ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hk)⟩

/-- Orthonormal basis `(colQ_k, Q_k)` at mode `k` of `ttRoundingRandOrthKRPAdaptiveWith`. -/
@[nolint defsWithUnderscore]
noncomputable def adapModeQ (k : ℕ) (hk : k + 1 < d) :
    Σ colQ : ℕ, Matrix (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩) ×
      Fin (adapModeRankL T nrmx ε bInitOf f_inc Ω_init Ω_stream k hk)) (Fin colQ) ℝ :=
  let st := adapSweepStateAt T nrmx ε bInitOf f_inc Ω_init Ω_stream k hk
  let step := adapModeStepWith T (ttRoundingThreshold nrmx ε d) bInitOf f_inc Ω_stream k hk
    st.1 st.2.1.down st.2.2.1 st.2.2.2.2
  ⟨step.1, step.2.2.1⟩

/-- Vertical unfolding `V(Y_k)` entering mode `k` of `ttRoundingRandOrthKRPAdaptiveWith`. -/
@[nolint defsWithUnderscore]
noncomputable def adapModeV (k : ℕ) (hk : k + 1 < d) :
    Matrix (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩) ×
      Fin (adapModeRankL T nrmx ε bInitOf f_inc Ω_init Ω_stream k hk))
      (Fin (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩)) ℝ :=
  let st := adapSweepStateAt T nrmx ε bInitOf f_inc Ω_init Ω_stream k hk
  (coreVertUnfold st.2.2.1 k (Nat.lt_of_succ_lt hk)).submatrix id
    (finCongr (st.2.1.down ⟨k + 1, by omega⟩ (Nat.lt_succ_self k)).symm)

/-- Final residual sketch width `b_last` at mode `k` of `ttRoundingRandOrthKRPAdaptiveWith`. -/
@[nolint defsWithUnderscore]
noncomputable def adapModeBLast (k : ℕ) (hk : k + 1 < d) : ℕ :=
  let st := adapSweepStateAt T nrmx ε bInitOf f_inc Ω_init Ω_stream k hk
  (adapModeStepWith T (ttRoundingThreshold nrmx ε d) bInitOf f_inc Ω_stream k hk st.1
    st.2.1.down st.2.2.1 st.2.2.2.2).2.2.2.2.2.1

/-- Final residual sketch matrix `S_last` at mode `k` of `ttRoundingRandOrthKRPAdaptiveWith`. -/
@[nolint defsWithUnderscore]
noncomputable def adapModeSLast (k : ℕ) (hk : k + 1 < d) :
    Matrix (Fin (n ⟨k, Nat.lt_of_succ_lt hk⟩) ×
      Fin (adapModeRankL T nrmx ε bInitOf f_inc Ω_init Ω_stream k hk))
      (Fin (adapModeBLast T nrmx ε bInitOf f_inc Ω_init Ω_stream k hk)) ℝ :=
  let st := adapSweepStateAt T nrmx ε bInitOf f_inc Ω_init Ω_stream k hk
  (adapModeStepWith T (ttRoundingThreshold nrmx ε d) bInitOf f_inc Ω_stream k hk st.1
    st.2.1.down st.2.2.1 st.2.2.2.2).2.2.2.2.2.2

end ModeAccessors

section AdaptiveAccuracyTheorems

/-- **Multi-mode Pythagorean Error Decomposition for Generalized Adaptive KRP Sweep**:
`‖X - Y‖_F^2 = ∑_{k=0}^{d-2} ‖(I - Q_k Q_k^T) V(Y_k) H(X_{k+1:d})‖_F^2`. -/
theorem frobeniusNorm_sq_sub_ttRoundingRandOrthKRPAdaptiveWith {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1)
    (T : TTDecomposition d n r ℝ) (nrmx ε : ℝ)
    (bInitOf : (k : ℕ) → k + 1 < d → ℕ → ℕ) (f_inc : ℝ) {r_init : ℕ}
    (Ω_init : ∀ t : Fin (d - 1), Matrix (Fin (n ⟨1 + t.1, by omega⟩)) (Fin r_init) ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ) :
    frobeniusNorm (T.eval -
        (ttRoundingRandOrthKRPAdaptiveWith T nrmx ε bInitOf f_inc Ω_init Ω_stream).eval) ^ 2 =
      ∑ k : Fin (d - 1),
        let Qk := (adapModeQ T nrmx ε bInitOf f_inc Ω_init Ω_stream k.1 (by omega)).2
        let Vk := adapModeV T nrmx ε bInitOf f_inc Ω_init Ω_stream k.1 (by omega)
        ‖(1 - Qk * Qkᵀ) * (Vk * suffixHorizUnfold T (k.1 + 1) (by omega))‖ ^ 2 := by
  have h := adapSweepAuxWith_pythagoras_core T (ttRoundingThreshold nrmx ε d) bInitOf f_inc Ω_stream
    d 0 (Nat.sub_zero d) r (fun _ _ ↦ rfl) hr0 rfl T (fun _ hp ↦ by omega)
    (fun _ _ _ _ _ _ ↦ rfl) (initialKRPContractions T Ω_init)
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp only [Nat.zero_le, ↓reduceDIte]
  rfl

/-- **Exact-Threshold Relative Accuracy for Generalized Adaptive KRP Sweep**:
if every mode's exact residual norm satisfies `‖(I - Q_k Q_kᵀ) V(Y_k) H(X_{k+1:d})‖_F ≤ τ`,
then `‖T.eval - Y.eval‖_F ≤ ε * nrmx`. -/
theorem frobeniusNorm_sub_ttRoundingRandOrthKRPAdaptiveWith_le {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1)
    (hd : 2 ≤ d) (T : TTDecomposition d n r ℝ) {nrmx ε : ℝ} (hnrmx : 0 ≤ nrmx) (hε : 0 ≤ ε)
    (bInitOf : (k : ℕ) → k + 1 < d → ℕ → ℕ) (f_inc : ℝ) {r_init : ℕ}
    (Ω_init : ∀ t : Fin (d - 1), Matrix (Fin (n ⟨1 + t.1, by omega⟩)) (Fin r_init) ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ)
    (hres : ∀ k : Fin (d - 1),
      let Qk := (adapModeQ T nrmx ε bInitOf f_inc Ω_init Ω_stream k.1 (by omega)).2
      let Vk := adapModeV T nrmx ε bInitOf f_inc Ω_init Ω_stream k.1 (by omega)
      ‖(1 - Qk * Qkᵀ) * (Vk * suffixHorizUnfold T (k.1 + 1) (by omega))‖ ≤
        ttRoundingThreshold nrmx ε d) :
    frobeniusNorm (T.eval -
        (ttRoundingRandOrthKRPAdaptiveWith T nrmx ε bInitOf f_inc Ω_init Ω_stream).eval) ≤
      ε * nrmx := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd; linarith
  have hsq_le : frobeniusNorm (T.eval -
      (ttRoundingRandOrthKRPAdaptiveWith T nrmx ε bInitOf f_inc Ω_init Ω_stream).eval) ^ 2 ≤
      (ε * nrmx) ^ 2 := by
    rw [frobeniusNorm_sq_sub_ttRoundingRandOrthKRPAdaptiveWith hr0]
    have hsum_le : (∑ k : Fin (d - 1),
        ‖(1 - (adapModeQ T nrmx ε bInitOf f_inc Ω_init Ω_stream
              k.1 (Nat.lt_sub_iff_add_lt.mp k.2)).2 *
            (adapModeQ T nrmx ε bInitOf f_inc Ω_init Ω_stream
              k.1 (Nat.lt_sub_iff_add_lt.mp k.2)).2ᵀ) *
          (adapModeV T nrmx ε bInitOf f_inc Ω_init Ω_stream
              k.1 (Nat.lt_sub_iff_add_lt.mp k.2) *
            suffixHorizUnfold T (k.1 + 1) (Nat.le_of_lt (Nat.lt_sub_iff_add_lt.mp k.2)))‖ ^ 2) ≤
        ∑ _k : Fin (d - 1), ttRoundingThreshold nrmx ε d ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hres k) 2
    have hval : ((d - 1 : ℕ) : ℝ) * ttRoundingThreshold nrmx ε d ^ 2 = (ε * nrmx) ^ 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, ttRoundingThreshold_def, div_pow,
        Real.sq_sqrt hd1_pos.le]
      field_simp [hd1_pos.ne']
    exact hsum_le.trans (by simp [hval])
  exact le_of_sq_le_sq hsq_le (mul_nonneg hε hnrmx)

/-- **`ζ`-Accurate KRP Residual Accuracy Bound for Generalized Adaptive KRP Sweep**:
if at termination of every mode `k`, either the exact residual is `≤ τ` or the sketched stopping
criterion `‖S_k‖_F / √b_k ≤ τ` holds with `(1 / ζ) ‖A_k‖_F^2 ≤ (1 / b_k) ‖S_k‖_F^2` (`1 ≤ ζ`),
then `‖T.eval - Y.eval‖_F ≤ √ζ * ε * nrmx`. -/
theorem frobeniusNorm_sub_ttRoundingRandOrthKRPAdaptiveWith_le_sqrt_zeta {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1)
    (hd : 2 ≤ d) (T : TTDecomposition d n r ℝ) {nrmx ε ζ : ℝ} (hnrmx : 0 ≤ nrmx) (hε : 0 ≤ ε)
    (hζ : 1 ≤ ζ) (bInitOf : (k : ℕ) → k + 1 < d → ℕ → ℕ) (f_inc : ℝ) {r_init : ℕ}
    (Ω_init : ∀ t : Fin (d - 1), Matrix (Fin (n ⟨1 + t.1, by omega⟩)) (Fin r_init) ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ)
    (hmode : ∀ k : Fin (d - 1),
      let Qk := (adapModeQ T nrmx ε bInitOf f_inc Ω_init Ω_stream k.1 (by omega)).2
      let Vk := adapModeV T nrmx ε bInitOf f_inc Ω_init Ω_stream k.1 (by omega)
      let bLast := adapModeBLast T nrmx ε bInitOf f_inc Ω_init Ω_stream k.1 (by omega)
      let SLast := adapModeSLast T nrmx ε bInitOf f_inc Ω_init Ω_stream k.1 (by omega)
      let A_k := (1 - Qk * Qkᵀ) * (Vk * suffixHorizUnfold T (k.1 + 1) (by omega))
      ‖A_k‖ ≤ ttRoundingThreshold nrmx ε d ∨
        (1 ≤ bLast ∧ ‖SLast‖ / Real.sqrt (bLast : ℝ) ≤ ttRoundingThreshold nrmx ε d ∧
          (1 / ζ) * ‖A_k‖ ^ 2 ≤ (1 / (bLast : ℝ)) * ‖SLast‖ ^ 2)) :
    frobeniusNorm (T.eval -
        (ttRoundingRandOrthKRPAdaptiveWith T nrmx ε bInitOf f_inc Ω_init Ω_stream).eval) ≤
      Real.sqrt ζ * (ε * nrmx) := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd; linarith
  have hζ_pos : 0 < ζ := lt_of_lt_of_le zero_lt_one hζ
  have hterm : ∀ k : Fin (d - 1),
      ‖(1 - (adapModeQ T nrmx ε bInitOf f_inc Ω_init Ω_stream
            k.1 (Nat.lt_sub_iff_add_lt.mp k.2)).2 *
          (adapModeQ T nrmx ε bInitOf f_inc Ω_init Ω_stream
            k.1 (Nat.lt_sub_iff_add_lt.mp k.2)).2ᵀ) *
        (adapModeV T nrmx ε bInitOf f_inc Ω_init Ω_stream
            k.1 (Nat.lt_sub_iff_add_lt.mp k.2) *
          suffixHorizUnfold T (k.1 + 1) (Nat.le_of_lt (Nat.lt_sub_iff_add_lt.mp k.2)))‖ ^ 2 ≤
        ζ * (ttRoundingThreshold nrmx ε d) ^ 2 := fun k ↦ by
    rcases hmode k with hle | ⟨hb1, hstop, hrel⟩
    · calc ‖_‖ ^ 2 ≤ ttRoundingThreshold nrmx ε d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = 1 * ttRoundingThreshold nrmx ε d ^ 2 := (one_mul _).symm
        _ ≤ ζ * ttRoundingThreshold nrmx ε d ^ 2 := mul_le_mul_of_nonneg_right hζ (sq_nonneg _)
    · have hb_pos : (0 : ℝ) <
          adapModeBLast T nrmx ε bInitOf f_inc Ω_init Ω_stream k.1 (by omega) :=
        Nat.cast_pos.mpr (by omega)
      have hS_le : (1 / (adapModeBLast T nrmx ε bInitOf f_inc Ω_init Ω_stream
          k.1 (by omega) : ℝ)) *
          ‖adapModeSLast T nrmx ε bInitOf f_inc Ω_init Ω_stream k.1 (by omega)‖ ^ 2 ≤
          ttRoundingThreshold nrmx ε d ^ 2 := by
        have hsq := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) hstop 2
        rw [div_pow, Real.sq_sqrt hb_pos.le] at hsq
        simpa [one_div, div_eq_inv_mul] using hsq
      have hmul := mul_le_mul_of_nonneg_left (hrel.trans hS_le) hζ_pos.le
      rwa [one_div, ← mul_assoc, mul_inv_cancel₀ hζ_pos.ne', one_mul] at hmul
  have hsq_le : frobeniusNorm (T.eval -
      (ttRoundingRandOrthKRPAdaptiveWith T nrmx ε bInitOf f_inc Ω_init Ω_stream).eval) ^ 2 ≤
      (Real.sqrt ζ * (ε * nrmx)) ^ 2 := by
    rw [frobeniusNorm_sq_sub_ttRoundingRandOrthKRPAdaptiveWith hr0]
    have hsum_le : (∑ k : Fin (d - 1),
        ‖(1 - (adapModeQ T nrmx ε bInitOf f_inc Ω_init Ω_stream
              k.1 (Nat.lt_sub_iff_add_lt.mp k.2)).2 *
            (adapModeQ T nrmx ε bInitOf f_inc Ω_init Ω_stream
              k.1 (Nat.lt_sub_iff_add_lt.mp k.2)).2ᵀ) *
          (adapModeV T nrmx ε bInitOf f_inc Ω_init Ω_stream
              k.1 (Nat.lt_sub_iff_add_lt.mp k.2) *
            suffixHorizUnfold T (k.1 + 1) (Nat.le_of_lt (Nat.lt_sub_iff_add_lt.mp k.2)))‖ ^ 2) ≤
        ∑ _k : Fin (d - 1), ζ * ttRoundingThreshold nrmx ε d ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ hterm k
    have hval : ((d - 1 : ℕ) : ℝ) * (ζ * ttRoundingThreshold nrmx ε d ^ 2) =
        (Real.sqrt ζ * (ε * nrmx)) ^ 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, ttRoundingThreshold_def, div_pow,
        Real.sq_sqrt hd1_pos.le, mul_pow (Real.sqrt ζ), Real.sq_sqrt hζ_pos.le]
      field_simp [hd1_pos.ne']
    exact hsum_le.trans (by simp [hval])
  exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hε hnrmx))

/-- **Multi-mode Pythagorean Error Decomposition for Algorithm 6**:
`‖X - Y‖_F^2 = ∑_{k=0}^{d-2} ‖(I - Q_k Q_k^T) V(Y_k) H(X_{k+1:d})‖_F^2`. -/
theorem frobeniusNorm_sq_sub_ttRoundingRandOrthKRPAdaptive {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1)
    (T : TTDecomposition d n r ℝ) (nrmx ε f_init f_inc : ℝ)
    (Ω_init : ∀ t : Fin (d - 1),
      Matrix (Fin (n ⟨1 + t.1, by omega⟩)) (Fin (initBlockSize f_init (maxCoreRank d r))) ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ) :
    frobeniusNorm (T.eval -
        (ttRoundingRandOrthKRPAdaptive T nrmx ε f_init f_inc Ω_init Ω_stream).eval) ^ 2 =
      ∑ k : Fin (d - 1),
        let bOf : (i : ℕ) → i + 1 < d → ℕ → ℕ := fun _ _ rBar ↦ initBlockSize f_init rBar
        let Qk := (adapModeQ T nrmx ε bOf f_inc Ω_init Ω_stream k.1 (by omega)).2
        let Vk := adapModeV T nrmx ε bOf f_inc Ω_init Ω_stream k.1 (by omega)
        ‖(1 - Qk * Qkᵀ) * (Vk * suffixHorizUnfold T (k.1 + 1) (by omega))‖ ^ 2 :=
  frobeniusNorm_sq_sub_ttRoundingRandOrthKRPAdaptiveWith hr0 T nrmx ε
    (fun _ _ rBar ↦ initBlockSize f_init rBar) f_inc Ω_init Ω_stream

/-- **Exact-Threshold Relative Accuracy of Algorithm 6**: if every mode's exact residual norm
`‖(I - Q_k Q_kᵀ) V(Y_k) H(X_{k+1:d})‖_F ≤ τ = ε * nrmx / √(d - 1)`, then
`‖T.eval - Y.eval‖_F ≤ ε * nrmx`. -/
theorem frobeniusNorm_sub_ttRoundingRandOrthKRPAdaptive_le {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1)
    (hd : 2 ≤ d) (T : TTDecomposition d n r ℝ) {nrmx ε : ℝ} (hnrmx : 0 ≤ nrmx) (hε : 0 ≤ ε)
    (f_init f_inc : ℝ)
    (Ω_init : ∀ t : Fin (d - 1),
      Matrix (Fin (n ⟨1 + t.1, by omega⟩)) (Fin (initBlockSize f_init (maxCoreRank d r))) ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ)
    (hres : ∀ k : Fin (d - 1),
      let bOf : (i : ℕ) → i + 1 < d → ℕ → ℕ := fun _ _ rBar ↦ initBlockSize f_init rBar
      let Qk := (adapModeQ T nrmx ε bOf f_inc Ω_init Ω_stream k.1 (by omega)).2
      let Vk := adapModeV T nrmx ε bOf f_inc Ω_init Ω_stream k.1 (by omega)
      ‖(1 - Qk * Qkᵀ) * (Vk * suffixHorizUnfold T (k.1 + 1) (by omega))‖ ≤
        ttRoundingThreshold nrmx ε d) :
    frobeniusNorm (T.eval -
        (ttRoundingRandOrthKRPAdaptive T nrmx ε f_init f_inc Ω_init Ω_stream).eval) ≤
      ε * nrmx :=
  frobeniusNorm_sub_ttRoundingRandOrthKRPAdaptiveWith_le hr0 hd T hnrmx hε
    (fun _ _ rBar ↦ initBlockSize f_init rBar) f_inc Ω_init Ω_stream hres

/-- **`ζ`-Accurate KRP Residual Accuracy Bound for Algorithm 6 (`main.tex:345, 458-495`)**:
if at termination of every mode `k`, either the exact residual is `≤ τ` or the sketched stopping
criterion `‖S_k‖_F / √b_k ≤ τ` holds with `‖A_k‖_F^2 ≤ ζ * (1 / b_k) * ‖S_k‖_F^2` (`1 ≤ ζ`),
then `‖T.eval - Y.eval‖_F ≤ √ζ * ε * nrmx`. -/
theorem frobeniusNorm_sub_ttRoundingRandOrthKRPAdaptive_le_sqrt_zeta {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1)
    (hd : 2 ≤ d) (T : TTDecomposition d n r ℝ) {nrmx ε ζ : ℝ} (hnrmx : 0 ≤ nrmx) (hε : 0 ≤ ε)
    (hζ : 1 ≤ ζ) (f_init f_inc : ℝ)
    (Ω_init : ∀ t : Fin (d - 1),
      Matrix (Fin (n ⟨1 + t.1, by omega⟩)) (Fin (initBlockSize f_init (maxCoreRank d r))) ℝ)
    (Ω_stream : ℕ → ℕ → ∀ (j : Fin d) (w : ℕ), Matrix (Fin (n j)) (Fin w) ℝ)
    (hmode : ∀ k : Fin (d - 1),
      let bOf : (i : ℕ) → i + 1 < d → ℕ → ℕ := fun _ _ rBar ↦ initBlockSize f_init rBar
      let Qk := (adapModeQ T nrmx ε bOf f_inc Ω_init Ω_stream k.1 (by omega)).2
      let Vk := adapModeV T nrmx ε bOf f_inc Ω_init Ω_stream k.1 (by omega)
      let bLast := adapModeBLast T nrmx ε bOf f_inc Ω_init Ω_stream k.1 (by omega)
      let SLast := adapModeSLast T nrmx ε bOf f_inc Ω_init Ω_stream k.1 (by omega)
      let A_k := (1 - Qk * Qkᵀ) * (Vk * suffixHorizUnfold T (k.1 + 1) (by omega))
      ‖A_k‖ ≤ ttRoundingThreshold nrmx ε d ∨
        (1 ≤ bLast ∧ ‖SLast‖ / Real.sqrt (bLast : ℝ) ≤ ttRoundingThreshold nrmx ε d ∧
          (1 / ζ) * ‖A_k‖ ^ 2 ≤ (1 / (bLast : ℝ)) * ‖SLast‖ ^ 2)) :
    frobeniusNorm (T.eval -
        (ttRoundingRandOrthKRPAdaptive T nrmx ε f_init f_inc Ω_init Ω_stream).eval) ≤
      Real.sqrt ζ * (ε * nrmx) :=
  frobeniusNorm_sub_ttRoundingRandOrthKRPAdaptiveWith_le_sqrt_zeta hr0 hd T hnrmx hε hζ
    (fun _ _ rBar ↦ initBlockSize f_init rBar) f_inc Ω_init Ω_stream hmode

end AdaptiveAccuracyTheorems
end AdaptivePerturbationBounds

end Papers.arxiv_2511_03598
