module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinchao Yang, Yahao Ding, Zhaohui Yang,
   Chongwen Huang, Zhaoyang Zhang, Dusit Niyato, Mohammad Shikh-Bahaei, "Toward Efficient and
   Privacy-Aware eHealth Systems: An Integrated Sensing, Computing, and Semantic Communication
   Approach", arXiv:2510.11514 (v2), https://arxiv.org/abs/2510.11514. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2510_11514.Indicators

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Robust Beamforming Reformulation and Sub-problem 1 (`arXiv:2510.11514v2`, Section V.A–V.B.1)

This module formalizes Section V.A and Section V.B.1 (`\eqref{eq40}`–`\eqref{eq51}`) of Yang et al.,
*"Toward Efficient and Privacy-Aware eHealth Systems: An Integrated Sensing, Computing, and Semantic
Communication Approach"* (`arXiv:2510.11514v2`):

- Epigraph reformulation (`\eqref{eq40}`, `\eqref{eq41}`): matrix-argument SINR matching
  `sinrDevUncorr`/`sinrPatUncorr` on rank-one matrices, feasibility and objective predicates for
  `\eqref{eq40}` and `\eqref{eq41}`, conditional equivalence when all secrecy differences are
  nonnegative, and a strict separation counterexample when secrecy differences are negative.
- Channel uncertainty ball and quadratic bounds (`\eqref{eq42}`, `\eqref{eq43}`): Euclidean
  `L²` norm `l2Norm` via `EuclideanSpace ℂ (Fin N)`, exact Hermitian expansion for `h ∈ H_i`,
  unconditional proof of the lower bound in `\eqref{eq43}`, counterexample showing the literal
  upper bound in `\eqref{eq43}` fails even for `K = 1` (due to dropping `uᴴ M u ≥ 0`), and the
  sharp repaired PSD upper bound `+ ε² Re(Tr(M))`.
- Conservative change of variables, Taylor linearization, and Sub-problem 1 (`\eqref{eq44}`–
  `\eqref{eq51}`): conservative implication from `\eqref{eq46b}`–`\eqref{eq46f}` to `\eqref{eq44}`,
  first-order exponential Taylor bound `\eqref{50}`–`\eqref{51}` via `Real.add_one_le_exp`,
  concavity of the Sub-problem 1 objective `\eqref{eq51a}`, and convexity of the Sub-problem 1
  feasible set.

## Main declarations

- `Papers.arxiv_2510_11514.totalCovarianceMat`, `Papers.arxiv_2510_11514.sinrDevMat`,
  `Papers.arxiv_2510_11514.sinrPatMat`, `Papers.arxiv_2510_11514.rank_rankOneMatrix_eq_one`.
- `Papers.arxiv_2510_11514.eq40Feasible`, `Papers.arxiv_2510_11514.eq40Obj`,
  `Papers.arxiv_2510_11514.eq41Feasible`, `Papers.arxiv_2510_11514.eq41Obj`,
  `Papers.arxiv_2510_11514.eq41Obj_le_eq40Obj`,
  `Papers.arxiv_2510_11514.eq40_eq_eq41_of_nonneg`,
  `Papers.arxiv_2510_11514.exists_eq41_lt_eq40`.
- `Papers.arxiv_2510_11514.l2Norm`, `Papers.arxiv_2510_11514.channelUncertaintyBall`,
  `Papers.arxiv_2510_11514.quadFormRe_lower_of_channelUncertaintyBall`,
  `Papers.arxiv_2510_11514.exists_eq43_literal_upper_counterexample`,
  `Papers.arxiv_2510_11514.quadFormRe_upper_repaired_of_channelUncertaintyBall`.
- `Papers.arxiv_2510_11514.term1`, `Papers.arxiv_2510_11514.term2`,
  `Papers.arxiv_2510_11514.term3`, `Papers.arxiv_2510_11514.term4`,
  `Papers.arxiv_2510_11514.term2Repaired`, `Papers.arxiv_2510_11514.term3Repaired`,
  `Papers.arxiv_2510_11514.eq44_of_eq46`, `Papers.arxiv_2510_11514.eq41b_of_eq46_repaired`,
  `Papers.arxiv_2510_11514.taylor_exp_le`, `Papers.arxiv_2510_11514.bHatUpdate`,
  `Papers.arxiv_2510_11514.cHatUpdate`, `Papers.arxiv_2510_11514.concaveOn_subproblem1Obj`,
  `Papers.arxiv_2510_11514.Subproblem1Point`,
  `Papers.arxiv_2510_11514.subproblem1FeasibleLiteral`,
  `Papers.arxiv_2510_11514.subproblem1Feasible`,
  `Papers.arxiv_2510_11514.convex_subproblem1FeasibleLiteral`,
  `Papers.arxiv_2510_11514.convex_subproblem1Feasible`.

## Source correspondence

- `main.tex`, Section V.A–V.B.1 (`L647-L796`).

## Formalization Notes

- Equation `\eqref{eq41}` (`main.tex:669-675`) omits `λ ≥ 0` when reformulating `\eqref{eq40}`:
  when `min_{k,l} (S_k - S_{l|k}) < 0`, `SSR_k = 0` in `\eqref{eq40}` while `λ < 0` in
  `\eqref{eq41}` (`exists_eq41_lt_eq40`); they match when all secrecy gaps are nonnegative.
- Equation `\eqref{eq43}` (`main.tex:684, 695`) drops the nonnegative error term `uᴴ M u` when
  claiming an upper bound (`exists_eq43_literal_upper_counterexample`). Adding `+ ε² Re(Tr(M))`
  yields the valid repaired bound `quadFormRe_upper_repaired_of_channelUncertaintyBall` (and
  `term2Repaired`/`term3Repaired` supply the corresponding missing terms in `\eqref{eq44}` and
  `\eqref{eq47}`–`\eqref{51}`).
- Equation `\eqref{eq51}` (`main.tex:792`) omits the fixed-`ρ` power budget `\eqref{eqGOPd}` in
  its explicit constraint list; adding it preserves convexity.
-/

public section

open Complex Matrix
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2510_11514

section MatrixFormulation

variable {N K L : ℕ}

/-- Total transmit covariance matrix `R_x = ∑ k, W_k + ∑ l, R_l` in matrix variables. -/
def totalCovarianceMat (W : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R : Fin L → Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (∑ k : Fin K, W k) + (∑ l : Fin L, R l)

/-- Definitional unfolding of `totalCovarianceMat`. -/
lemma totalCovarianceMat_def (W : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    totalCovarianceMat W R = (∑ k : Fin K, W k) + (∑ l : Fin L, R l) := by rfl

/-- When `W_k = w_k w_kᴴ` and `R_l = r_l r_lᴴ`, `totalCovarianceMat` coincides with
`transmitCovariance w r`. -/
theorem totalCovarianceMat_rankOne_eq (w : Fin K → (Fin N → ℂ)) (r : Fin L → (Fin N → ℂ)) :
    totalCovarianceMat (fun k ↦ rankOneMatrix (w k)) (fun l ↦ rankOneMatrix (r l)) =
      transmitCovariance w r := by
  rw [totalCovarianceMat_def, transmitCovariance_def]

/-- Positive semidefiniteness of `totalCovarianceMat` from PSD beamforming matrices. -/
theorem posSemidef_totalCovarianceMat {W : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R : Fin L → Matrix (Fin N) (Fin N) ℂ} (hW : ∀ k, (W k).PosSemidef)
    (hR : ∀ l, (R l).PosSemidef) :
    (totalCovarianceMat W R).PosSemidef := by
  rw [totalCovarianceMat_def]
  exact (Matrix.posSemidef_sum Finset.univ fun k _ ↦ hW k).add
    (Matrix.posSemidef_sum Finset.univ fun l _ ↦ hR l)

/-- Every nonzero vector `v` induces a rank-one beamforming matrix `rankOneMatrix v`
(`\eqref{eqGOPg}`, `main.tex:660`). -/
theorem rank_rankOneMatrix_eq_one {v : Fin N → ℂ} (hv : v ≠ 0) :
    (rankOneMatrix v).rank = 1 := by
  have hle : (rankOneMatrix v).rank ≤ 1 := by
    rw [rankOneMatrix_def]
    exact Matrix.rank_vecMulVec_le v (star v)
  have hpos : 0 < (rankOneMatrix v).rank := by
    have hex : ∃ i : Fin N, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨i, hi⟩ := hex
    have hmul : (rankOneMatrix v).mulVecLin (Pi.single i (1 : ℂ)) ≠ 0 := by
      intro hzero
      have hev := congrFun hzero i
      have hcalc : ((rankOneMatrix v).mulVecLin (Pi.single i (1 : ℂ))) i =
          v i * star (v i) := by
        simp [Matrix.mulVec, dotProduct, rankOneMatrix_apply, Pi.single_apply]
      rw [hcalc] at hev
      exact hi (mul_eq_zero.mp hev |>.elim id (star_eq_zero.mp))
    have hne : LinearMap.range (rankOneMatrix v).mulVecLin ≠ ⊥ := by
      intro hbot
      have hmem : (rankOneMatrix v).mulVecLin (Pi.single i (1 : ℂ)) ∈
          LinearMap.range (rankOneMatrix v).mulVecLin := ⟨Pi.single i 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmul hmem
    rw [Matrix.rank]
    exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
  exact le_antisymm hle hpos

/-- Device SINR `γ_k` written directly in matrix variables `W_k`, `R_l`. -/
noncomputable def sinrDevMat (hDev : Fin N → ℂ) (W : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R : Fin L → Matrix (Fin N) (Fin N) ℂ) (σcSq : ℝ) (k : Fin K) : ℝ :=
  quadFormRe hDev (W k) /
    (quadFormRe hDev (∑ k' ∈ Finset.univ.erase k, W k') +
      quadFormRe hDev (∑ l : Fin L, R l) + σcSq)

/-- Definitional unfolding of `sinrDevMat`. -/
lemma sinrDevMat_def (hDev : Fin N → ℂ) (W : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R : Fin L → Matrix (Fin N) (Fin N) ℂ) (σcSq : ℝ) (k : Fin K) :
    sinrDevMat hDev W R σcSq k =
      quadFormRe hDev (W k) /
        (quadFormRe hDev (∑ k' ∈ Finset.univ.erase k, W k') +
          quadFormRe hDev (∑ l : Fin L, R l) + σcSq) := by rfl

/-- Eavesdropping SINR `Γ_{l|k}` written directly in matrix variables `W_k`, `R_l`. -/
noncomputable def sinrPatMat (hPat : Fin N → ℂ) (W : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R : Fin L → Matrix (Fin N) (Fin N) ℂ) (σrSq : ℝ) (k : Fin K) : ℝ :=
  quadFormRe hPat (W k) /
    (quadFormRe hPat (∑ k' ∈ Finset.univ.erase k, W k') +
      quadFormRe hPat (∑ l : Fin L, R l) + σrSq)

/-- Definitional unfolding of `sinrPatMat`. -/
lemma sinrPatMat_def (hPat : Fin N → ℂ) (W : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R : Fin L → Matrix (Fin N) (Fin N) ℂ) (σrSq : ℝ) (k : Fin K) :
    sinrPatMat hPat W R σrSq k =
      quadFormRe hPat (W k) /
        (quadFormRe hPat (∑ k' ∈ Finset.univ.erase k, W k') +
          quadFormRe hPat (∑ l : Fin L, R l) + σrSq) := by rfl

/-- On rank-one beamforming matrices `W_k = w_k w_kᴴ`, `R_l = r_l r_lᴴ`, `sinrDevMat` reduces to
`sinrDevUncorr`. -/
theorem sinrDevMat_rankOne_eq (hDev : Fin N → ℂ) (w : Fin K → (Fin N → ℂ))
    (r : Fin L → (Fin N → ℂ)) (σcSq : ℝ) (k : Fin K) :
    sinrDevMat hDev (fun j ↦ rankOneMatrix (w j)) (fun l ↦ rankOneMatrix (r l)) σcSq k =
      sinrDevUncorr hDev w r σcSq k := by
  rw [sinrDevMat_def, ← sinrDevUncorr_eq_quadForm]

/-- On rank-one beamforming matrices `W_k = w_k w_kᴴ`, `R_l = r_l r_lᴴ`, `sinrPatMat` reduces to
`sinrPatUncorr`. -/
theorem sinrPatMat_rankOne_eq (hPat : Fin N → ℂ) (w : Fin K → (Fin N → ℂ))
    (r : Fin L → (Fin N → ℂ)) (σrSq : ℝ) (k : Fin K) :
    sinrPatMat hPat (fun j ↦ rankOneMatrix (w j)) (fun l ↦ rankOneMatrix (r l)) σrSq k =
      sinrPatUncorr hPat w r σrSq k := by
  rw [sinrPatMat_def, sinrPatUncorr_def, quadFormRe_rankOneMatrix, quadFormRe_sum, quadFormRe_sum]
  simp_rw [quadFormRe_rankOneMatrix]

/-- Feasibility predicate for problem `\eqref{eq40}` (`main.tex:656-660`). -/
def eq40Feasible (ρLB : Fin K → ℝ) (F Pt : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ρ : Fin K → ℝ) : Prop :=
  (∀ k, ρLB k ≤ ρ k ∧ ρ k ≤ 1) ∧
  computingPower F ρ +
    (∑ k : Fin K, ((W k).trace).re) + (∑ l : Fin L, ((R l).trace).re) ≤ Pt ∧
  (∀ k, (W k).PosSemidef) ∧
  (∀ l, (R l).PosSemidef) ∧
  (∀ k, (W k).rank = 1)

/-- Equivalence characterizing `eq40Feasible`. -/
lemma eq40Feasible_iff (ρLB : Fin K → ℝ) (F Pt : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ρ : Fin K → ℝ) :
    eq40Feasible ρLB F Pt W R ρ ↔
      (∀ k, ρLB k ≤ ρ k ∧ ρ k ≤ 1) ∧
      computingPower F ρ +
        (∑ k : Fin K, ((W k).trace).re) + (∑ l : Fin L, ((R l).trace).re) ≤ Pt ∧
      (∀ k, (W k).PosSemidef) ∧
      (∀ l, (R l).PosSemidef) ∧
      (∀ k, (W k).rank = 1) := by rfl

/-- Objective value of problem `\eqref{eq40}` (`main.tex:655`). -/
noncomputable def eq40Obj [NeZero K] [NeZero L] (κ₁ κ₂ ι σcSq σrSq : ℝ)
    (hDev : Fin K → (Fin N → ℂ)) (hPat : Fin L → (Fin N → ℂ))
    (Jθθ : Fin L → ℝ) (Jθβ : Fin L → Matrix (Fin 1) (Fin 2) ℝ)
    (Jββ : Fin L → Matrix (Fin 2) (Fin 2) ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ρ : Fin K → ℝ) : ℝ :=
  κ₁ * Finset.univ.inf' Finset.univ_nonempty (fun k ↦
      worstCaseSSR (semanticRate ι (ρ k) (sinrDevMat (hDev k) W R σcSq k))
        fun l ↦ eavesdropperSemanticRate ι (ρ k) (sinrPatMat (hPat l) W R σrSq k)) -
    κ₂ * ∑ l : Fin L, crbTheta (Jθθ l) (Jθβ l) (Jββ l)

/-- Definitional unfolding of `eq40Obj`. -/
lemma eq40Obj_def [NeZero K] [NeZero L] (κ₁ κ₂ ι σcSq σrSq : ℝ)
    (hDev : Fin K → (Fin N → ℂ)) (hPat : Fin L → (Fin N → ℂ))
    (Jθθ : Fin L → ℝ) (Jθβ : Fin L → Matrix (Fin 1) (Fin 2) ℝ)
    (Jββ : Fin L → Matrix (Fin 2) (Fin 2) ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ρ : Fin K → ℝ) :
    eq40Obj κ₁ κ₂ ι σcSq σrSq hDev hPat Jθθ Jθβ Jββ W R ρ =
      κ₁ * Finset.univ.inf' Finset.univ_nonempty (fun k ↦
          worstCaseSSR (semanticRate ι (ρ k) (sinrDevMat (hDev k) W R σcSq k))
            fun l ↦ eavesdropperSemanticRate ι (ρ k) (sinrPatMat (hPat l) W R σrSq k)) -
        κ₂ * ∑ l : Fin L, crbTheta (Jθθ l) (Jθβ l) (Jββ l) := by rfl

/-- Feasibility predicate for epigraph problem `\eqref{eq41}` (`main.tex:672-673`). -/
def eq41Feasible (ι σcSq σrSq : ℝ) (hDev : Fin K → (Fin N → ℂ)) (hPat : Fin L → (Fin N → ℂ))
    (ρLB : Fin K → ℝ) (F Pt : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ρ : Fin K → ℝ) (lam : ℝ) : Prop :=
  eq40Feasible ρLB F Pt W R ρ ∧
  ∀ k l,
    semanticRate ι (ρ k) (sinrDevMat (hDev k) W R σcSq k) -
      eavesdropperSemanticRate ι (ρ k) (sinrPatMat (hPat l) W R σrSq k) ≥ lam

/-- Equivalence characterizing `eq41Feasible`. -/
lemma eq41Feasible_iff (ι σcSq σrSq : ℝ) (hDev : Fin K → (Fin N → ℂ)) (hPat : Fin L → (Fin N → ℂ))
    (ρLB : Fin K → ℝ) (F Pt : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ρ : Fin K → ℝ) (lam : ℝ) :
    eq41Feasible ι σcSq σrSq hDev hPat ρLB F Pt W R ρ lam ↔
      eq40Feasible ρLB F Pt W R ρ ∧
      ∀ k l,
        semanticRate ι (ρ k) (sinrDevMat (hDev k) W R σcSq k) -
          eavesdropperSemanticRate ι (ρ k) (sinrPatMat (hPat l) W R σrSq k) ≥ lam := by rfl

/-- Objective value of epigraph problem `\eqref{eq41}` (`main.tex:671`). -/
noncomputable def eq41Obj (κ₁ κ₂ : ℝ) (Jθθ : Fin L → ℝ) (Jθβ : Fin L → Matrix (Fin 1) (Fin 2) ℝ)
    (Jββ : Fin L → Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) : ℝ :=
  κ₁ * lam - κ₂ * ∑ l : Fin L, crbTheta (Jθθ l) (Jθβ l) (Jββ l)

/-- Definitional unfolding of `eq41Obj`. -/
lemma eq41Obj_def (κ₁ κ₂ : ℝ) (Jθθ : Fin L → ℝ) (Jθβ : Fin L → Matrix (Fin 1) (Fin 2) ℝ)
    (Jββ : Fin L → Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) :
    eq41Obj κ₁ κ₂ Jθθ Jθβ Jββ lam =
      κ₁ * lam - κ₂ * ∑ l : Fin L, crbTheta (Jθθ l) (Jθβ l) (Jββ l) := by rfl

/-- Any `\eqref{eq41}`-feasible `(W, R, ρ, lam)` achieves objective at most `eq40Obj W R ρ` when
`0 ≤ κ₁`. -/
theorem eq41Obj_le_eq40Obj [NeZero K] [NeZero L] {κ₁ κ₂ ι σcSq σrSq : ℝ} (hκ : 0 ≤ κ₁)
    (hDev : Fin K → (Fin N → ℂ)) (hPat : Fin L → (Fin N → ℂ)) (ρLB : Fin K → ℝ) (F Pt : ℝ)
    (Jθθ : Fin L → ℝ) (Jθβ : Fin L → Matrix (Fin 1) (Fin 2) ℝ)
    (Jββ : Fin L → Matrix (Fin 2) (Fin 2) ℝ)
    {W : Fin K → Matrix (Fin N) (Fin N) ℂ} {R : Fin L → Matrix (Fin N) (Fin N) ℂ}
    {ρ : Fin K → ℝ} {lam : ℝ}
    (hfeas : eq41Feasible ι σcSq σrSq hDev hPat ρLB F Pt W R ρ lam) :
    eq41Obj κ₁ κ₂ Jθθ Jθβ Jββ lam ≤
      eq40Obj κ₁ κ₂ ι σcSq σrSq hDev hPat Jθθ Jθβ Jββ W R ρ := by
  have hle : lam ≤ Finset.univ.inf' Finset.univ_nonempty (fun k ↦
      worstCaseSSR (semanticRate ι (ρ k) (sinrDevMat (hDev k) W R σcSq k))
        fun l ↦ eavesdropperSemanticRate ι (ρ k) (sinrPatMat (hPat l) W R σrSq k)) :=
    (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun k _ ↦
      le_worstCaseSSR_of_forall fun l ↦ hfeas.2 k l
  rw [eq41Obj, eq40Obj]
  linarith [mul_le_mul_of_nonneg_left hle hκ]

/-- Conditional exact equivalence between `\eqref{eq40}` and `\eqref{eq41}` whenever all secrecy
gaps `S_k - S_{l|k}` are nonnegative. -/
theorem eq40_eq_eq41_of_nonneg [NeZero K] [NeZero L] (κ₁ κ₂ ι σcSq σrSq : ℝ)
    (hDev : Fin K → (Fin N → ℂ)) (hPat : Fin L → (Fin N → ℂ)) (ρLB : Fin K → ℝ) (F Pt : ℝ)
    (Jθθ : Fin L → ℝ) (Jθβ : Fin L → Matrix (Fin 1) (Fin 2) ℝ)
    (Jββ : Fin L → Matrix (Fin 2) (Fin 2) ℝ)
    {W : Fin K → Matrix (Fin N) (Fin N) ℂ} {R : Fin L → Matrix (Fin N) (Fin N) ℂ}
    {ρ : Fin K → ℝ} (hfeas : eq40Feasible ρLB F Pt W R ρ)
    (hnn : ∀ k l, 0 ≤ semanticRate ι (ρ k) (sinrDevMat (hDev k) W R σcSq k) -
      eavesdropperSemanticRate ι (ρ k) (sinrPatMat (hPat l) W R σrSq k)) :
    let lamStar := Finset.univ.inf' Finset.univ_nonempty (fun k ↦
      Finset.univ.inf' Finset.univ_nonempty (fun l ↦
        semanticRate ι (ρ k) (sinrDevMat (hDev k) W R σcSq k) -
          eavesdropperSemanticRate ι (ρ k) (sinrPatMat (hPat l) W R σrSq k)))
    eq41Feasible ι σcSq σrSq hDev hPat ρLB F Pt W R ρ lamStar ∧
      eq41Obj κ₁ κ₂ Jθθ Jθβ Jββ lamStar =
        eq40Obj κ₁ κ₂ ι σcSq σrSq hDev hPat Jθθ Jθβ Jββ W R ρ := by
  intro lamStar
  refine ⟨⟨hfeas, fun k l ↦ ?_⟩, ?_⟩
  · exact (Finset.inf'_le (fun k' ↦ Finset.univ.inf' Finset.univ_nonempty _)
      (Finset.mem_univ k)).trans (Finset.inf'_le _ (Finset.mem_univ l))
  · have heq : (fun k ↦ worstCaseSSR (semanticRate ι (ρ k) (sinrDevMat (hDev k) W R σcSq k))
        fun l ↦ eavesdropperSemanticRate ι (ρ k) (sinrPatMat (hPat l) W R σrSq k)) =
        fun k ↦ Finset.univ.inf' Finset.univ_nonempty fun l ↦
          semanticRate ι (ρ k) (sinrDevMat (hDev k) W R σcSq k) -
            eavesdropperSemanticRate ι (ρ k) (sinrPatMat (hPat l) W R σrSq k) :=
      funext fun k ↦ worstCaseSSR_eq_min_of_nonneg (hnn k)
    rw [eq41Obj, eq40Obj, heq]

/-- Discrepancy witness showing that when the eavesdropper SINR exceeds the device SINR, the
epigraph problem `\eqref{eq41}` forces `λ < 0` and has strictly smaller objective than
`\eqref{eq40}` (where `SSR_0 = 0`). -/
theorem exists_eq41_lt_eq40 :
    ∃ (κ₁ κ₂ ι σcSq σrSq F Pt : ℝ)
      (hDev : Fin 1 → (Fin 1 → ℂ)) (hPat : Fin 1 → (Fin 1 → ℂ)) (ρLB : Fin 1 → ℝ)
      (Jθθ : Fin 1 → ℝ) (Jθβ : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ)
      (Jββ : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (W : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ) (R : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ)
      (ρ : Fin 1 → ℝ),
      0 < κ₁ ∧ eq40Feasible ρLB F Pt W R ρ ∧
        ∀ lam, eq41Feasible ι σcSq σrSq hDev hPat ρLB F Pt W R ρ lam →
          eq41Obj κ₁ κ₂ Jθθ Jθβ Jββ lam <
            eq40Obj κ₁ κ₂ ι σcSq σrSq hDev hPat Jθθ Jθβ Jββ W R ρ := by
  let hDev : Fin 1 → (Fin 1 → ℂ) := ![ ![1] ]
  let hPat : Fin 1 → (Fin 1 → ℂ) := ![ ![2] ]
  let W : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := ![1]
  let R : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := ![0]
  let ρLB : Fin 1 → ℝ := ![1 / 2]
  let ρ : Fin 1 → ℝ := ![1]
  refine ⟨1, 0, 1, 1, 1, 1, 1, hDev, hPat, ρLB, ![1], ![0], ![1], W, R, ρ, one_pos, ?_, ?_⟩
  · refine ⟨fun k ↦ ?_, ?_, fun k ↦ ?_, fun l ↦ ?_, fun k ↦ ?_⟩
    · fin_cases k; constructor <;> norm_num [ρLB, ρ]
    · rw [computingPower_def]
      norm_num [W, R, ρ]
    · fin_cases k; exact Matrix.PosSemidef.one
    · fin_cases l; exact Matrix.PosSemidef.zero
    · fin_cases k; simp [W]
  · intro lam h41
    have hgap :
        semanticRate 1 (ρ 0) (sinrDevMat (hDev 0) W R 1 0) -
          eavesdropperSemanticRate 1 (ρ 0) (sinrPatMat (hPat 0) W R 1 0) < 0 := by
      have hs1 : sinrDevMat (hDev 0) W R 1 0 = 1 := by
        rw [sinrDevMat_def, quadFormRe_def, quadFormRe_def, quadFormRe_def]
        simp [hDev, W, R, dotProduct, Matrix.mulVec]
      have hs2 : sinrPatMat (hPat 0) W R 1 0 = 4 := by
        rw [sinrPatMat_def, quadFormRe_def, quadFormRe_def, quadFormRe_def]
        simp [hPat, W, R, dotProduct, Matrix.mulVec]
        norm_num
      rw [hs1, hs2, eavesdropperSemanticRate_def, show ρ 0 = 1 from rfl,
        semanticRate_one, semanticRate_one]
      have hlt : Real.logb 2 2 < Real.logb 2 5 :=
        Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
      rw [show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 4 = 5 by norm_num]
      linarith
    have hlam : lam < 0 := lt_of_le_of_lt (h41.2 0 0) hgap
    have hssr : worstCaseSSR (semanticRate 1 (ρ 0) (sinrDevMat (hDev 0) W R 1 0))
        (fun l ↦ eavesdropperSemanticRate 1 (ρ 0) (sinrPatMat (hPat l) W R 1 0)) = 0 := by
      rw [worstCaseSSR_def]
      refine max_eq_right ?_
      exact (Finset.inf'_le (fun l ↦
        semanticRate 1 (ρ 0) (sinrDevMat (hDev 0) W R 1 0) -
          eavesdropperSemanticRate 1 (ρ 0) (sinrPatMat (hPat l) W R 1 0))
        (Finset.mem_univ 0)).trans hgap.le
    rw [eq41Obj, eq40Obj]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.inf'_singleton, one_mul, zero_mul,
      sub_zero, hssr]
    exact hlam

end MatrixFormulation

section ChannelUncertainty

variable {N : ℕ}

/-- Euclidean `L²` norm on `Fin N → ℂ` via `EuclideanSpace ℂ (Fin N)` (`PiLp 2`). -/
noncomputable def l2Norm (v : Fin N → ℂ) : ℝ :=
  ‖(EuclideanSpace.equiv (Fin N) ℂ).symm v‖

/-- Definitional unfolding of `l2Norm`. -/
lemma l2Norm_def (v : Fin N → ℂ) :
    l2Norm v = ‖(EuclideanSpace.equiv (Fin N) ℂ).symm v‖ := by rfl

/-- Explicit sum-of-squares formula `l2Norm v = √(∑ i, ‖v i‖²)`. -/
theorem l2Norm_eq_sqrt (v : Fin N → ℂ) :
    l2Norm v = Real.sqrt (∑ i : Fin N, ‖v i‖ ^ 2) := by
  rw [l2Norm_def]
  exact PiLp.norm_eq_of_L2 _

/-- Nonnegativity of `l2Norm`. -/
theorem l2Norm_nonneg (v : Fin N → ℂ) : 0 ≤ l2Norm v :=
  norm_nonneg _

/-- Squared Euclidean norm `l2Norm v ^ 2 = ∑ i, ‖v i‖²`. -/
theorem l2Norm_sq (v : Fin N → ℂ) :
    l2Norm v ^ 2 = ∑ i : Fin N, ‖v i‖ ^ 2 := by
  rw [l2Norm_eq_sqrt, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]

/-- Subadditivity of `l2Norm`. -/
theorem l2Norm_add_le (u v : Fin N → ℂ) :
    l2Norm (u + v) ≤ l2Norm u + l2Norm v := by
  simpa only [l2Norm_def, map_add] using
    norm_add_le ((EuclideanSpace.equiv (Fin N) ℂ).symm u)
      ((EuclideanSpace.equiv (Fin N) ℂ).symm v)

/-- Positive homogeneity of `l2Norm` for nonnegative real scalars. -/
theorem l2Norm_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (v : Fin N → ℂ) :
    l2Norm ((c : ℂ) • v) = c * l2Norm v := by
  have h : (EuclideanSpace.equiv (Fin N) ℂ).symm ((c : ℂ) • v) =
      (c : ℂ) • (EuclideanSpace.equiv (Fin N) ℂ).symm v := map_smul _ _ _
  rw [l2Norm_def, h, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc, ← l2Norm_def]

/-- Cauchy–Schwarz inequality for `star u ⬝ᵥ v` with respect to `l2Norm`. -/
theorem abs_re_dotProduct_le_l2Norm (u v : Fin N → ℂ) :
    |(star u ⬝ᵥ v).re| ≤ l2Norm u * l2Norm v := by
  have hre : |(star u ⬝ᵥ v).re| ≤ ‖star u ⬝ᵥ v‖ := Complex.abs_re_le_norm _
  have hinner : inner ℂ ((EuclideanSpace.equiv (Fin N) ℂ).symm u)
      ((EuclideanSpace.equiv (Fin N) ℂ).symm v) = star u ⬝ᵥ v := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hcs : ‖inner ℂ ((EuclideanSpace.equiv (Fin N) ℂ).symm u)
      ((EuclideanSpace.equiv (Fin N) ℂ).symm v)‖ ≤
      ‖(EuclideanSpace.equiv (Fin N) ℂ).symm u‖ *
        ‖(EuclideanSpace.equiv (Fin N) ℂ).symm v‖ :=
    norm_inner_le_norm _ _
  rw [hinner, ← l2Norm_def, ← l2Norm_def] at hcs
  exact hre.trans hcs

/-- Bounded spherical channel uncertainty ball
`H_i = {ĥ_i + u_i | ‖u_i‖₂ ≤ ε_i}` (`\eqref{eq42}`, `main.tex:679`). -/
def channelUncertaintyBall (hHat : Fin N → ℂ) (ε : ℝ) : Set (Fin N → ℂ) :=
  {h : Fin N → ℂ | ∃ u : Fin N → ℂ, l2Norm u ≤ ε ∧ h = hHat + u}

/-- Membership characterization of `channelUncertaintyBall`. -/
lemma mem_channelUncertaintyBall_iff {hHat h : Fin N → ℂ} {ε : ℝ} :
    h ∈ channelUncertaintyBall hHat ε ↔ ∃ u : Fin N → ℂ, l2Norm u ≤ ε ∧ h = hHat + u := by
  rfl

/-- Exact Hermitian quadratic expansion `Re((ĥ + u)ᴴ M (ĥ + u))`. -/
theorem quadFormRe_add_eq (hHat u : Fin N → ℂ) {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) :
    quadFormRe (hHat + u) M =
      quadFormRe hHat M + 2 * (star u ⬝ᵥ (M *ᵥ hHat)).re + quadFormRe u M := by
  have hcross : (star hHat ⬝ᵥ (M *ᵥ u)).re = (star u ⬝ᵥ (M *ᵥ hHat)).re := by
    have hconj : star hHat ⬝ᵥ (M *ᵥ u) = star (star u ⬝ᵥ (M *ᵥ hHat)) := by
      rw [star_dotProduct, star_mulVec, hM.eq, dotProduct_comm, dotProduct_mulVec]
      simp [dotProduct_comm]
    rw [hconj, Complex.star_def, Complex.conj_re]
  simp only [quadFormRe_def, star_add, Matrix.mulVec_add, dotProduct_add,
    add_dotProduct, Complex.add_re]
  linarith

/-- Unconditional lower bound in `\eqref{eq43}` (`main.tex:685`): for any positive semidefinite
`M` and `h ∈ channelUncertaintyBall hHat ε`,
`Re(ĥᴴ M ĥ) - 2 ε ‖M ĥ‖₂ ≤ Re(hᴴ M h)`. -/
theorem quadFormRe_lower_of_channelUncertaintyBall {hHat h : Fin N → ℂ} {ε : ℝ}
    (hh : h ∈ channelUncertaintyBall hHat ε) {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.PosSemidef) :
    quadFormRe hHat M - 2 * ε * l2Norm (M *ᵥ hHat) ≤ quadFormRe h M := by
  obtain ⟨u, hu, rfl⟩ := hh
  rw [quadFormRe_add_eq hHat u hM.isHermitian]
  have hq : 0 ≤ quadFormRe u M := quadFormRe_nonneg_of_posSemidef u hM
  have hcs : |(star u ⬝ᵥ (M *ᵥ hHat)).re| ≤ l2Norm u * l2Norm (M *ᵥ hHat) :=
    abs_re_dotProduct_le_l2Norm u (M *ᵥ hHat)
  have hneg : -(ε * l2Norm (M *ᵥ hHat)) ≤ (star u ⬝ᵥ (M *ᵥ hHat)).re := by
    have h1 := neg_le_of_abs_le hcs
    have h2 : -(ε * l2Norm (M *ᵥ hHat)) ≤ -(l2Norm u * l2Norm (M *ᵥ hHat)) := by
      gcongr
      exact l2Norm_nonneg _
    exact h2.trans h1
  linarith

/-- Concrete counterexample (`N = 1, K = 1`) showing the literal upper bound in `\eqref{eq43}`
(`main.tex:684`) fails because step (a) (`main.tex:695`) drops the nonnegative term `uᴴ M u`. -/
theorem exists_eq43_literal_upper_counterexample :
    ∃ (hHat h : Fin 1 → ℂ) (w : Fin 1 → (Fin 1 → ℂ)) (ε : ℝ),
      0 < ε ∧ h ∈ channelUncertaintyBall hHat ε ∧
        quadFormRe hHat (rankOneMatrix (w 0)) +
          2 * ε * l2Norm (rankOneMatrix (w 0) *ᵥ hHat) <
          ‖star h ⬝ᵥ w 0‖ ^ 2 := by
  let hHat : Fin 1 → ℂ := 0
  let u : Fin 1 → ℂ := ![1]
  let w : Fin 1 → (Fin 1 → ℂ) := ![ ![1] ]
  refine ⟨hHat, hHat + u, w, 1, one_pos, ⟨u, ?_, rfl⟩, ?_⟩
  · simp [l2Norm_eq_sqrt, u]
  · simp [hHat, u, w, quadFormRe_def, dotProduct, l2Norm_eq_sqrt]

/-- General positive-semidefinite quadratic upper bound `Re(uᴴ M u) ≤ ‖u‖₂² Re(Tr(M))` via the
spectral theorem. -/
theorem quadFormRe_le_l2Norm_sq_mul_trace {u : Fin N → ℂ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.PosSemidef) :
    quadFormRe u M ≤ l2Norm u ^ 2 * (M.trace).re := by
  let U := hM.isHermitian.eigenvectorUnitary
  let lam := hM.isHermitian.eigenvalues
  let y : Fin N → ℂ := (star (U : Matrix (Fin N) (Fin N) ℂ)) *ᵥ u
  have hsy : star y = star u ᵥ* (U : Matrix (Fin N) (Fin N) ℂ) := by
    simp [y, Matrix.star_mulVec, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hspec : M = (U : Matrix (Fin N) (Fin N) ℂ) *
      Matrix.diagonal (fun i ↦ (lam i : ℂ)) * star (U : Matrix (Fin N) (Fin N) ℂ) := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hM.isHermitian.spectral_theorem
  have hquad : quadFormRe u M = ∑ i : Fin N, lam i * ‖y i‖ ^ 2 := by
    rw [quadFormRe_def, hspec]
    have hmul : star u ⬝ᵥ
        (((U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
          star (U : Matrix (Fin N) (Fin N) ℂ)) *ᵥ u) =
        star y ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i : ℂ)) *ᵥ y) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hsy,
        ← Matrix.mulVec_mulVec]
    rw [hmul]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomm : star (y i) * ((lam i : ℂ) * y i) =
        (lam i : ℂ) * (y i * (starRingEnd ℂ) (y i)) := by
      rw [Complex.star_def]
      ring
    rw [hcomm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hnormSq : ∀ v : Fin N → ℂ, (star v ⬝ᵥ v).re = ∑ i : Fin N, ‖v i‖ ^ 2 := by
    intro v
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hynorm : ∑ i : Fin N, ‖y i‖ ^ 2 = l2Norm u ^ 2 := by
    have hunit : (U : Matrix (Fin N) (Fin N) ℂ) * star (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
      Unitary.coe_mul_star_self U
    have hstep : star y ⬝ᵥ y = star u ⬝ᵥ u := by
      rw [hsy]
      dsimp only [y]
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec]
    rw [← hnormSq y, hstep, hnormSq u, l2Norm_sq]
  have htr : (M.trace).re = ∑ i : Fin N, lam i := by
    have hc := congrArg Complex.re hM.isHermitian.trace_eq_sum_eigenvalues
    simpa [lam, Complex.re_sum] using hc
  rw [hquad, htr, ← hynorm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : lam i ≤ ∑ j : Fin N, lam j :=
    Finset.single_le_sum (fun j _ ↦ hM.eigenvalues_nonneg j) (Finset.mem_univ i)
  rw [mul_comm (‖y i‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Sharp repaired upper bound for `\eqref{eq43}`: for any PSD `M` and
`h ∈ channelUncertaintyBall hHat ε`,
`Re(hᴴ M h) ≤ Re(ĥᴴ M ĥ) + 2 ε ‖M ĥ‖₂ + ε² Re(Tr(M))`. -/
theorem quadFormRe_upper_repaired_of_channelUncertaintyBall {hHat h : Fin N → ℂ} {ε : ℝ}
    (hh : h ∈ channelUncertaintyBall hHat ε) {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.PosSemidef) :
    quadFormRe h M ≤
      quadFormRe hHat M + 2 * ε * l2Norm (M *ᵥ hHat) + ε ^ 2 * (M.trace).re := by
  obtain ⟨u, hu, rfl⟩ := hh
  rw [quadFormRe_add_eq hHat u hM.isHermitian]
  have hcs : (star u ⬝ᵥ (M *ᵥ hHat)).re ≤ ε * l2Norm (M *ᵥ hHat) := by
    have h1 := le_of_abs_le (abs_re_dotProduct_le_l2Norm u (M *ᵥ hHat))
    exact h1.trans (mul_le_mul_of_nonneg_right hu (l2Norm_nonneg _))
  have htr0 : 0 ≤ (M.trace).re := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simpa [Pi.single_apply] using hM.re_dotProduct_nonneg (Pi.single i (1 : ℂ))
  have hquad : quadFormRe u M ≤ ε ^ 2 * (M.trace).re :=
    (quadFormRe_le_l2Norm_sq_mul_trace hM).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (l2Norm_nonneg _) hu 2) htr0)
  linarith

/-- Sharpness of `quadFormRe_upper_repaired_of_channelUncertaintyBall`: equality is attained at the
boundary of the uncertainty ball even for `N = 1`, `M = 1`. -/
theorem exists_quadFormRe_upper_repaired_eq :
    ∃ (hHat h : Fin 1 → ℂ) (M : Matrix (Fin 1) (Fin 1) ℂ) (ε : ℝ),
      0 < ε ∧ M.PosSemidef ∧ h ∈ channelUncertaintyBall hHat ε ∧
        quadFormRe h M =
          quadFormRe hHat M + 2 * ε * l2Norm (M *ᵥ hHat) + ε ^ 2 * (M.trace).re := by
  refine ⟨![1], ![2], 1, 1, one_pos, Matrix.PosSemidef.one, ⟨![1], ?_, ?_⟩, ?_⟩
  · simp [l2Norm_eq_sqrt]
  · ext i; fin_cases i; norm_num
  · simp [quadFormRe_def, l2Norm_eq_sqrt, dotProduct]
    norm_num

end ChannelUncertainty

section ConservativeReformulation

variable {N K L : ℕ}

/-- Conservative device numerator `Term 1` in `\eqref{eq44}` (`main.tex:707`). -/
noncomputable def term1 (hDevHat : Fin N → ℂ) (εDev σcSq : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  quadFormRe hDevHat (∑ j : Fin K, W j) - 2 * εDev * l2Norm ((∑ j : Fin K, W j) *ᵥ hDevHat) +
    quadFormRe hDevHat (∑ l : Fin L, R l) - 2 * εDev * l2Norm ((∑ l : Fin L, R l) *ᵥ hDevHat) +
    σcSq

/-- Definitional unfolding of `term1`. -/
lemma term1_def (hDevHat : Fin N → ℂ) (εDev σcSq : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    term1 hDevHat εDev σcSq W R =
      quadFormRe hDevHat (∑ j : Fin K, W j) - 2 * εDev * l2Norm ((∑ j : Fin K, W j) *ᵥ hDevHat) +
        quadFormRe hDevHat (∑ l : Fin L, R l) -
        2 * εDev * l2Norm ((∑ l : Fin L, R l) *ᵥ hDevHat) + σcSq := by rfl

/-- Conservative device denominator `Term 2` in `\eqref{eq44}` (`main.tex:707`). -/
noncomputable def term2 (hDevHat : Fin N → ℂ) (εDev σcSq : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    ℝ :=
  quadFormRe hDevHat (∑ k' ∈ Finset.univ.erase k, W k') +
    2 * εDev * l2Norm ((∑ k' ∈ Finset.univ.erase k, W k') *ᵥ hDevHat) +
    quadFormRe hDevHat (∑ l : Fin L, R l) +
    2 * εDev * l2Norm ((∑ l : Fin L, R l) *ᵥ hDevHat) + σcSq

/-- Definitional unfolding of `term2`. -/
lemma term2_def (hDevHat : Fin N → ℂ) (εDev σcSq : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    term2 hDevHat εDev σcSq W R k =
      quadFormRe hDevHat (∑ k' ∈ Finset.univ.erase k, W k') +
        2 * εDev * l2Norm ((∑ k' ∈ Finset.univ.erase k, W k') *ᵥ hDevHat) +
        quadFormRe hDevHat (∑ l : Fin L, R l) +
        2 * εDev * l2Norm ((∑ l : Fin L, R l) *ᵥ hDevHat) + σcSq := by rfl

/-- Conservative eavesdropper numerator `Term 3` in `\eqref{eq44}` (`main.tex:708`). -/
noncomputable def term3 (hPatHat : Fin N → ℂ) (εPat σrSq : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  quadFormRe hPatHat (∑ j : Fin K, W j) + 2 * εPat * l2Norm ((∑ j : Fin K, W j) *ᵥ hPatHat) +
    quadFormRe hPatHat (∑ l : Fin L, R l) + 2 * εPat * l2Norm ((∑ l : Fin L, R l) *ᵥ hPatHat) +
    σrSq

/-- Definitional unfolding of `term3`. -/
lemma term3_def (hPatHat : Fin N → ℂ) (εPat σrSq : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    term3 hPatHat εPat σrSq W R =
      quadFormRe hPatHat (∑ j : Fin K, W j) + 2 * εPat * l2Norm ((∑ j : Fin K, W j) *ᵥ hPatHat) +
        quadFormRe hPatHat (∑ l : Fin L, R l) +
        2 * εPat * l2Norm ((∑ l : Fin L, R l) *ᵥ hPatHat) + σrSq := by rfl

/-- Conservative eavesdropper denominator `Term 4` in `\eqref{eq44}` (`main.tex:708`). -/
noncomputable def term4 (hPatHat : Fin N → ℂ) (εPat σrSq : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    ℝ :=
  quadFormRe hPatHat (∑ k' ∈ Finset.univ.erase k, W k') -
    2 * εPat * l2Norm ((∑ k' ∈ Finset.univ.erase k, W k') *ᵥ hPatHat) +
    quadFormRe hPatHat (∑ l : Fin L, R l) -
    2 * εPat * l2Norm ((∑ l : Fin L, R l) *ᵥ hPatHat) + σrSq

/-- Definitional unfolding of `term4`. -/
lemma term4_def (hPatHat : Fin N → ℂ) (εPat σrSq : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    term4 hPatHat εPat σrSq W R k =
      quadFormRe hPatHat (∑ k' ∈ Finset.univ.erase k, W k') -
        2 * εPat * l2Norm ((∑ k' ∈ Finset.univ.erase k, W k') *ᵥ hPatHat) +
        quadFormRe hPatHat (∑ l : Fin L, R l) -
        2 * εPat * l2Norm ((∑ l : Fin L, R l) *ᵥ hPatHat) + σrSq := by rfl

/-- Algebraic equivalence between `\eqref{eq45}` and `\eqref{eq46b}` (`main.tex:726, 746`). -/
theorem eq45_iff_eq46b (ι ρ lam a b c d : ℝ) :
    (ι / ρ) * Real.logb 2 (Real.exp a / Real.exp b) -
        (ι / ρ) * Real.logb 2 (Real.exp c / Real.exp d) ≥ lam ↔
      (ι / ρ) * Real.logb 2 (Real.exp (a - b + d - c)) ≥ lam := by
  have hlog : Real.logb 2 (Real.exp a / Real.exp b) - Real.logb 2 (Real.exp c / Real.exp d) =
      Real.logb 2 (Real.exp (a - b + d - c)) := by
    rw [← Real.exp_sub, ← Real.exp_sub, Real.logb, Real.log_exp, Real.logb, Real.log_exp,
      Real.logb, Real.log_exp]
    ring
  rw [← mul_sub, hlog]

/-- Conservative soundness of `\eqref{eq46b}`–`\eqref{eq46f}` (`main.tex:746-750`) for
`\eqref{eq44}` (`main.tex:707-708`). -/
theorem eq44_of_eq46 {ι ρ lam t1 t2 t3 t4 a b c d : ℝ} (hι : 0 ≤ ι) (hρ : 0 < ρ)
    (ht2 : 0 < t2) (ht3 : 0 < t3) (ht4 : 0 < t4)
    (ha : Real.exp a ≤ t1) (hb : t2 ≤ Real.exp b) (hc : t3 ≤ Real.exp c) (hd : Real.exp d ≤ t4)
    (h46b : (ι / ρ) * Real.logb 2 (Real.exp (a - b + d - c)) ≥ lam) :
    (ι / ρ) * Real.logb 2 (t1 / t2) - (ι / ρ) * Real.logb 2 (t3 / t4) ≥ lam := by
  have ht1 : 0 < t1 := lt_of_lt_of_le (Real.exp_pos a) ha
  have h1 : Real.exp a / Real.exp b ≤ t1 / t2 :=
    div_le_div₀ ht1.le ha ht2 hb
  have h2 : t3 / t4 ≤ Real.exp c / Real.exp d :=
    div_le_div₀ (Real.exp_pos c).le hc (Real.exp_pos d) hd
  have hlog1 : Real.logb 2 (Real.exp a / Real.exp b) ≤ Real.logb 2 (t1 / t2) :=
    Real.logb_le_logb_of_le (by norm_num) (div_pos (Real.exp_pos a) (Real.exp_pos b)) h1
  have hlog2 : Real.logb 2 (t3 / t4) ≤ Real.logb 2 (Real.exp c / Real.exp d) :=
    Real.logb_le_logb_of_le (by norm_num) (div_pos ht3 ht4) h2
  have hstep : lam ≤ (ι / ρ) * Real.logb 2 (Real.exp a / Real.exp b) -
      (ι / ρ) * Real.logb 2 (Real.exp c / Real.exp d) :=
    (eq45_iff_eq46b ι ρ lam a b c d).mpr h46b
  have hdiff : Real.logb 2 (Real.exp a / Real.exp b) - Real.logb 2 (Real.exp c / Real.exp d) ≤
      Real.logb 2 (t1 / t2) - Real.logb 2 (t3 / t4) := sub_le_sub hlog1 hlog2
  have hm := mul_le_mul_of_nonneg_left hdiff (div_nonneg hι hρ.le)
  linarith

/-- Repaired `Term 2` adding the missing trace bound `+ ε_k² Re(Tr(∑_{k'≠k} W_{k'} + ∑_l R_l))`
from `\eqref{eq43}` so that it upper-bounds the denominator of `1 + γ_k` on `H_k`. -/
noncomputable def term2Repaired (hDevHat : Fin N → ℂ) (εDev σcSq : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    ℝ :=
  term2 hDevHat εDev σcSq W R k +
    εDev ^ 2 *
      (((∑ k' ∈ Finset.univ.erase k, W k').trace).re + ((∑ l : Fin L, R l).trace).re)

/-- Definitional unfolding of `term2Repaired`. -/
lemma term2Repaired_def (hDevHat : Fin N → ℂ) (εDev σcSq : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    term2Repaired hDevHat εDev σcSq W R k =
      term2 hDevHat εDev σcSq W R k +
        εDev ^ 2 *
          (((∑ k' ∈ Finset.univ.erase k, W k').trace).re + ((∑ l : Fin L, R l).trace).re) := by
  rfl

/-- Repaired `Term 3` adding the missing trace bound `+ ε_l² Re(Tr(∑_j W_j + ∑_l R_l))`
from `\eqref{eq43}` so that it upper-bounds the numerator of `1 + Γ_{l|k}` on `H_l`. -/
noncomputable def term3Repaired (hPatHat : Fin N → ℂ) (εPat σrSq : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  term3 hPatHat εPat σrSq W R +
    εPat ^ 2 * (((∑ j : Fin K, W j).trace).re + ((∑ l : Fin L, R l).trace).re)

/-- Definitional unfolding of `term3Repaired`. -/
lemma term3Repaired_def (hPatHat : Fin N → ℂ) (εPat σrSq : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    term3Repaired hPatHat εPat σrSq W R =
      term3 hPatHat εPat σrSq W R +
        εPat ^ 2 * (((∑ j : Fin K, W j).trace).re + ((∑ l : Fin L, R l).trace).re) := by rfl

/-- Exact identity `1 + sinrDevMat` as a ratio of Hermitian quadratic forms plus `σcSq`. -/
theorem one_add_sinrDevMat_eq (hDev : Fin N → ℂ) {W : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R : Fin L → Matrix (Fin N) (Fin N) ℂ} {σcSq : ℝ} (hW : ∀ j, (W j).PosSemidef)
    (hR : ∀ l, (R l).PosSemidef) (hσ : 0 < σcSq) (k : Fin K) :
    1 + sinrDevMat hDev W R σcSq k =
      (quadFormRe hDev (∑ j : Fin K, W j) + quadFormRe hDev (∑ l : Fin L, R l) + σcSq) /
        (quadFormRe hDev (∑ k' ∈ Finset.univ.erase k, W k') +
          quadFormRe hDev (∑ l : Fin L, R l) + σcSq) := by
  have hden : 0 < quadFormRe hDev (∑ k' ∈ Finset.univ.erase k, W k') +
      quadFormRe hDev (∑ l : Fin L, R l) + σcSq := by
    have h1 := quadFormRe_nonneg_of_posSemidef hDev
      (Matrix.posSemidef_sum (Finset.univ.erase k) fun k' _ ↦ hW k')
    have h2 := quadFormRe_nonneg_of_posSemidef hDev
      (Matrix.posSemidef_sum Finset.univ fun l _ ↦ hR l)
    linarith
  have hsplit : ∑ j : Fin K, W j = W k + ∑ k' ∈ Finset.univ.erase k, W k' := by
    rw [← Finset.add_sum_erase Finset.univ W (Finset.mem_univ k)]
  rw [sinrDevMat_def, one_add_div hden.ne', hsplit, quadFormRe_add]
  ring

/-- Uniform robust lower bound on `1 + γ_k` over the channel uncertainty ball `\eqref{eq42}` using
`term1` and `term2Repaired`. -/
theorem one_add_sinrDevMat_ge_of_channelUncertaintyBall {hDevHat hDev' : Fin N → ℂ} {εDev σcSq : ℝ}
    (hh : hDev' ∈ channelUncertaintyBall hDevHat εDev)
    {W : Fin K → Matrix (Fin N) (Fin N) ℂ} {R : Fin L → Matrix (Fin N) (Fin N) ℂ}
    (hW : ∀ j, (W j).PosSemidef) (hR : ∀ l, (R l).PosSemidef) (hσ : 0 < σcSq) (k : Fin K)
    (ht1 : 0 ≤ term1 hDevHat εDev σcSq W R) :
    term1 hDevHat εDev σcSq W R / term2Repaired hDevHat εDev σcSq W R k ≤
      1 + sinrDevMat hDev' W R σcSq k := by
  have hWsum : (∑ j : Fin K, W j).PosSemidef := Matrix.posSemidef_sum Finset.univ fun j _ ↦ hW j
  have hWerase : (∑ k' ∈ Finset.univ.erase k, W k').PosSemidef :=
    Matrix.posSemidef_sum (Finset.univ.erase k) fun k' _ ↦ hW k'
  have hRsum : (∑ l : Fin L, R l).PosSemidef := Matrix.posSemidef_sum Finset.univ fun l _ ↦ hR l
  have hnum : term1 hDevHat εDev σcSq W R ≤
      quadFormRe hDev' (∑ j : Fin K, W j) + quadFormRe hDev' (∑ l : Fin L, R l) + σcSq := by
    have ha := quadFormRe_lower_of_channelUncertaintyBall hh hWsum
    have hb := quadFormRe_lower_of_channelUncertaintyBall hh hRsum
    rw [term1]
    linarith
  have hdenLe : quadFormRe hDev' (∑ k' ∈ Finset.univ.erase k, W k') +
      quadFormRe hDev' (∑ l : Fin L, R l) + σcSq ≤
        term2Repaired hDevHat εDev σcSq W R k := by
    have ha := quadFormRe_upper_repaired_of_channelUncertaintyBall hh hWerase
    have hb := quadFormRe_upper_repaired_of_channelUncertaintyBall hh hRsum
    rw [term2Repaired, term2]
    linarith
  have hdenPos : 0 < quadFormRe hDev' (∑ k' ∈ Finset.univ.erase k, W k') +
      quadFormRe hDev' (∑ l : Fin L, R l) + σcSq := by
    linarith [quadFormRe_nonneg_of_posSemidef hDev' hWerase,
      quadFormRe_nonneg_of_posSemidef hDev' hRsum]
  rw [one_add_sinrDevMat_eq hDev' hW hR hσ k]
  exact div_le_div₀ (ht1.trans hnum) hnum hdenPos hdenLe

/-- Uniform robust upper bound on `1 + Γ_{l|k}` over the channel uncertainty ball `\eqref{eq42}`
using `term3Repaired` and `term4`. -/
theorem one_add_sinrPatMat_le_of_channelUncertaintyBall {hPatHat hPat' : Fin N → ℂ} {εPat σrSq : ℝ}
    (hh : hPat' ∈ channelUncertaintyBall hPatHat εPat)
    {W : Fin K → Matrix (Fin N) (Fin N) ℂ} {R : Fin L → Matrix (Fin N) (Fin N) ℂ}
    (hW : ∀ j, (W j).PosSemidef) (hR : ∀ l, (R l).PosSemidef) (hσ : 0 < σrSq) (k : Fin K)
    (ht4 : 0 < term4 hPatHat εPat σrSq W R k) :
    1 + sinrPatMat hPat' W R σrSq k ≤
      term3Repaired hPatHat εPat σrSq W R / term4 hPatHat εPat σrSq W R k := by
  have hWsum : (∑ j : Fin K, W j).PosSemidef := Matrix.posSemidef_sum Finset.univ fun j _ ↦ hW j
  have hWerase : (∑ k' ∈ Finset.univ.erase k, W k').PosSemidef :=
    Matrix.posSemidef_sum (Finset.univ.erase k) fun k' _ ↦ hW k'
  have hRsum : (∑ l : Fin L, R l).PosSemidef := Matrix.posSemidef_sum Finset.univ fun l _ ↦ hR l
  have hnumPos : 0 ≤ quadFormRe hPat' (∑ j : Fin K, W j) +
      quadFormRe hPat' (∑ l : Fin L, R l) + σrSq := by
    linarith [quadFormRe_nonneg_of_posSemidef hPat' hWsum,
      quadFormRe_nonneg_of_posSemidef hPat' hRsum]
  have hnumLe : quadFormRe hPat' (∑ j : Fin K, W j) + quadFormRe hPat' (∑ l : Fin L, R l) + σrSq ≤
      term3Repaired hPatHat εPat σrSq W R := by
    have ha := quadFormRe_upper_repaired_of_channelUncertaintyBall hh hWsum
    have hb := quadFormRe_upper_repaired_of_channelUncertaintyBall hh hRsum
    rw [term3Repaired, term3]
    linarith
  have hden : term4 hPatHat εPat σrSq W R k ≤
      quadFormRe hPat' (∑ k' ∈ Finset.univ.erase k, W k') +
        quadFormRe hPat' (∑ l : Fin L, R l) + σrSq := by
    have ha := quadFormRe_lower_of_channelUncertaintyBall hh hWerase
    have hb := quadFormRe_lower_of_channelUncertaintyBall hh hRsum
    rw [term4]
    linarith
  have hdenPos : 0 < quadFormRe hPat' (∑ k' ∈ Finset.univ.erase k, W k') +
      quadFormRe hPat' (∑ l : Fin L, R l) + σrSq := by
    linarith [quadFormRe_nonneg_of_posSemidef hPat' hWerase,
      quadFormRe_nonneg_of_posSemidef hPat' hRsum]
  have hcomb : quadFormRe hPat' (W k) + quadFormRe hPat' (∑ k' ∈ Finset.univ.erase k, W k') =
      quadFormRe hPat' (∑ j : Fin K, W j) := by
    rw [← quadFormRe_add, Finset.add_sum_erase Finset.univ W (Finset.mem_univ k)]
  rw [sinrPatMat_def, one_add_div hdenPos.ne']
  have hnumEq :
      quadFormRe hPat' (∑ k' ∈ Finset.univ.erase k, W k') + quadFormRe hPat' (∑ l : Fin L, R l) +
          σrSq + quadFormRe hPat' (W k) =
        quadFormRe hPat' (∑ j : Fin K, W j) + quadFormRe hPat' (∑ l : Fin L, R l) + σrSq := by
    rw [← hcomb]
    ring
  rw [hnumEq]
  exact div_le_div₀ (hnumPos.trans hnumLe) hnumLe ht4 hden

/-- End-to-end robust soundness: `\eqref{eq46b}`–`\eqref{eq46f}` using `term2Repaired` and
`term3Repaired` guarantees the epigraph secrecy constraint `\eqref{eq41b}` across every channel
realization in `channelUncertaintyBall`. -/
theorem eq41b_of_eq46_repaired {ι ρ lam a b c d σcSq σrSq εDev εPat : ℝ}
    {hDevHat hDev' hPatHat hPat' : Fin N → ℂ}
    {W : Fin K → Matrix (Fin N) (Fin N) ℂ} {R : Fin L → Matrix (Fin N) (Fin N) ℂ}
    (hι : 0 ≤ ι) (hρ : 0 < ρ) (hσc : 0 < σcSq) (hσr : 0 < σrSq)
    (hW : ∀ j, (W j).PosSemidef) (hR : ∀ m, (R m).PosSemidef)
    (hDevMem : hDev' ∈ channelUncertaintyBall hDevHat εDev)
    (hPatMem : hPat' ∈ channelUncertaintyBall hPatHat εPat) (k : Fin K)
    (ht2 : 0 < term2Repaired hDevHat εDev σcSq W R k)
    (ht3 : 0 < term3Repaired hPatHat εPat σrSq W R)
    (ht4 : 0 < term4 hPatHat εPat σrSq W R k)
    (ha : Real.exp a ≤ term1 hDevHat εDev σcSq W R)
    (hb : term2Repaired hDevHat εDev σcSq W R k ≤ Real.exp b)
    (hc : term3Repaired hPatHat εPat σrSq W R ≤ Real.exp c)
    (hd : Real.exp d ≤ term4 hPatHat εPat σrSq W R k)
    (h46b : (ι / ρ) * Real.logb 2 (Real.exp (a - b + d - c)) ≥ lam) :
    semanticRate ι ρ (sinrDevMat hDev' W R σcSq k) -
      eavesdropperSemanticRate ι ρ (sinrPatMat hPat' W R σrSq k) ≥ lam := by
  have ht1 : 0 ≤ term1 hDevHat εDev σcSq W R := (Real.exp_pos a).le.trans ha
  have h44 : (ι / ρ) * Real.logb 2 (term1 hDevHat εDev σcSq W R /
      term2Repaired hDevHat εDev σcSq W R k) -
      (ι / ρ) * Real.logb 2 (term3Repaired hPatHat εPat σrSq W R /
        term4 hPatHat εPat σrSq W R k) ≥ lam :=
    eq44_of_eq46 hι hρ ht2 ht3 ht4 ha hb hc hd h46b
  have hdev1 : 0 < term1 hDevHat εDev σcSq W R / term2Repaired hDevHat εDev σcSq W R k :=
    div_pos (lt_of_lt_of_le (Real.exp_pos a) ha) ht2
  have hdevLe := one_add_sinrDevMat_ge_of_channelUncertaintyBall hDevMem hW hR hσc k ht1
  have hpat1 : 0 < 1 + sinrPatMat hPat' W R σrSq k := by
    have hnn : 0 ≤ sinrPatMat hPat' W R σrSq k := by
      rw [sinrPatMat_def]
      refine div_nonneg (quadFormRe_nonneg_of_posSemidef hPat' (hW k)) ?_
      have ha' := quadFormRe_nonneg_of_posSemidef hPat'
        (Matrix.posSemidef_sum (Finset.univ.erase k) fun k' _ ↦ hW k')
      have hb' := quadFormRe_nonneg_of_posSemidef hPat'
        (Matrix.posSemidef_sum Finset.univ fun m _ ↦ hR m)
      linarith
    linarith
  have hpatLe := one_add_sinrPatMat_le_of_channelUncertaintyBall hPatMem hW hR hσr k ht4
  have hlogDev := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hdev1 hdevLe
  have hlogPat := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpat1 hpatLe
  rw [semanticRate_def, eavesdropperSemanticRate_def, semanticRate_def]
  have hmul : (ι / ρ) * Real.logb 2 (term1 hDevHat εDev σcSq W R /
      term2Repaired hDevHat εDev σcSq W R k) -
      (ι / ρ) * Real.logb 2 (term3Repaired hPatHat εPat σrSq W R /
        term4 hPatHat εPat σrSq W R k) ≤
      (ι / ρ) * Real.logb 2 (1 + sinrDevMat hDev' W R σcSq k) -
      (ι / ρ) * Real.logb 2 (1 + sinrPatMat hPat' W R σrSq k) := by
    have hcoeff : 0 ≤ ι / ρ := div_nonneg hι hρ.le
    nlinarith [mul_le_mul_of_nonneg_left hlogDev hcoeff,
      mul_le_mul_of_nonneg_left hlogPat hcoeff]
  linarith

/-- First-order Taylor under-approximation `exp(x̂) (x - x̂ + 1) ≤ exp(x)` (`\eqref{50}`,
`\eqref{51}`, `main.tex:777-778`). -/
theorem taylor_exp_le (xHat x : ℝ) :
    Real.exp xHat * (x - xHat + 1) ≤ Real.exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - xHat)) (Real.exp_pos xHat).le
  simpa only [← Real.exp_add, add_sub_cancel] using h

/-- Feasibility of `\eqref{50}` implies feasibility of `\eqref{eq46d}`. -/
theorem eq46d_of_taylor {t2 bHat b : ℝ} (h : t2 ≤ Real.exp bHat * (b - bHat + 1)) :
    t2 ≤ Real.exp b :=
  h.trans (taylor_exp_le bHat b)

/-- SCA base-point update `\hat{b}_k = \ln(\text{Term 2}(W^i, R^i))` (`\eqref{eq47}`,
`main.tex:759-762`). -/
noncomputable def bHatUpdate (hDevHat : Fin N → ℂ) (εDev σcSq : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    ℝ :=
  Real.log (term2 hDevHat εDev σcSq W R k)

/-- Definitional unfolding of `bHatUpdate`. -/
lemma bHatUpdate_def (hDevHat : Fin N → ℂ) (εDev σcSq : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    bHatUpdate hDevHat εDev σcSq W R k = Real.log (term2 hDevHat εDev σcSq W R k) := by rfl

/-- SCA base-point update `\hat{c}_{l|k} = \ln(\text{Term 3}(W^i, R^i))` (`\eqref{eq48}`,
`main.tex:765-768`). -/
noncomputable def cHatUpdate (hPatHat : Fin N → ℂ) (εPat σrSq : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  Real.log (term3 hPatHat εPat σrSq W R)

/-- Definitional unfolding of `cHatUpdate`. -/
lemma cHatUpdate_def (hPatHat : Fin N → ℂ) (εPat σrSq : ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) (R : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    cHatUpdate hPatHat εPat σrSq W R = Real.log (term3 hPatHat εPat σrSq W R) := by rfl

/-- Equality holds in `\eqref{50}` at the SCA expansion point `(W^i, R^i, \hat{b}_k)` when
`Term 2 > 0`. -/
theorem eq_taylor_at_bHatUpdate {hDevHat : Fin N → ℂ} {εDev σcSq : ℝ}
    {W : Fin K → Matrix (Fin N) (Fin N) ℂ} {R : Fin L → Matrix (Fin N) (Fin N) ℂ} {k : Fin K}
    (ht2 : 0 < term2 hDevHat εDev σcSq W R k) :
    term2 hDevHat εDev σcSq W R k =
      Real.exp (bHatUpdate hDevHat εDev σcSq W R k) *
        (bHatUpdate hDevHat εDev σcSq W R k - bHatUpdate hDevHat εDev σcSq W R k + 1) := by
  rw [bHatUpdate, Real.exp_log ht2]
  ring

/-- Equality holds in `\eqref{51}` at the SCA expansion point `(W^i, R^i, \hat{c}_{l|k})` when
`Term 3 > 0`. -/
theorem eq_taylor_at_cHatUpdate {hPatHat : Fin N → ℂ} {εPat σrSq : ℝ}
    {W : Fin K → Matrix (Fin N) (Fin N) ℂ} {R : Fin L → Matrix (Fin N) (Fin N) ℂ}
    (ht3 : 0 < term3 hPatHat εPat σrSq W R) :
    term3 hPatHat εPat σrSq W R =
      Real.exp (cHatUpdate hPatHat εPat σrSq W R) *
        (cHatUpdate hPatHat εPat σrSq W R - cHatUpdate hPatHat εPat σrSq W R + 1) := by
  rw [cHatUpdate, Real.exp_log ht3]
  ring

/-- Concavity of the Sub-problem 1 objective `κ₁ λ - κ₂ ∑ l, U_l⁻¹` (`\eqref{eq51a}`,
`main.tex:791`) on `{U | ∀ l, 0 < U l}` when `0 ≤ κ₂`. -/
theorem concaveOn_subproblem1Obj (κ₁ : ℝ) {κ₂ : ℝ} (hκ₂ : 0 ≤ κ₂) :
    ConcaveOn ℝ {p : ℝ × (Fin L → ℝ) | ∀ l, 0 < p.2 l}
      (fun p ↦ κ₁ * p.1 - κ₂ * ∑ l : Fin L, (p.2 l)⁻¹) := by
  have hconvSet : Convex ℝ {p : ℝ × (Fin L → ℝ) | ∀ l, 0 < p.2 l} := by
    intro x hx y hy a b ha hb _ l
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : b = 1 := by linarith
      simpa [hb'] using hy l
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx l)) (mul_nonneg hb (hy l).le)
  refine ⟨hconvSet, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hlam : a * (κ₁ * x.1) + b * (κ₁ * y.1) = κ₁ * (a * x.1 + b * y.1) := by ring
  have hinv : ∀ l : Fin L,
      (a * x.2 l + b * y.2 l)⁻¹ ≤ a * (x.2 l)⁻¹ + b * (y.2 l)⁻¹ := by
    intro l
    have hxpos : 0 < x.2 l := hx l
    have hypos : 0 < y.2 l := hy l
    have hden : 0 < a * x.2 l + b * y.2 l := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb' : b = 1 := by linarith
        simpa [hb'] using hypos
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hxpos) (mul_nonneg hb hypos.le)
    rw [← sub_nonneg]
    have hid : a * (x.2 l)⁻¹ + b * (y.2 l)⁻¹ - (a * x.2 l + b * y.2 l)⁻¹ =
        (a * b * (x.2 l - y.2 l) ^ 2) / (x.2 l * y.2 l * (a * x.2 l + b * y.2 l)) := by
      field_simp
      calc
        (a * y.2 l + x.2 l * b) * (a * x.2 l + b * y.2 l) - x.2 l * y.2 l
          = (a * y.2 l + x.2 l * b) * (a * x.2 l + b * y.2 l) - (a + b) ^ 2 * (x.2 l * y.2 l) := by
              rw [hab, one_pow, one_mul]
        _ = a * b * (x.2 l - y.2 l) ^ 2 := by ring
    rw [hid]
    positivity
  have hsum : ∑ l : Fin L, (a * x.2 l + b * y.2 l)⁻¹ ≤
      a * (∑ l : Fin L, (x.2 l)⁻¹) + b * (∑ l : Fin L, (y.2 l)⁻¹) := by
    calc
      ∑ l : Fin L, (a * x.2 l + b * y.2 l)⁻¹
        ≤ ∑ l : Fin L, (a * (x.2 l)⁻¹ + b * (y.2 l)⁻¹) := Finset.sum_le_sum fun l _ ↦ hinv l
      _ = a * (∑ l : Fin L, (x.2 l)⁻¹) + b * (∑ l : Fin L, (y.2 l)⁻¹) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  dsimp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply]
  nlinarith

/-- Convexity of the `Term 1`/`Term 4` exponential-norm constraint set `exp a ≤ quad - 2ε‖Mv‖ + c`
appearing in `\eqref{eq46c}`, `\eqref{eq46f}` (`main.tex:747, 750`). -/
theorem convex_exp_le_quadForm_sub_l2Norm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : Fin N → ℂ) (M : E →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) (ε c : ℝ) (hε : 0 ≤ ε) :
    Convex ℝ {p : E × ℝ |
      Real.exp p.2 ≤ quadFormRe h (M p.1) - 2 * ε * l2Norm (M p.1 *ᵥ h) + c} := by
  intro x hx y hy a b ha hb hab
  have hexp : Real.exp (a * x.2 + b * y.2) ≤ a * Real.exp x.2 + b * Real.exp y.2 :=
    convexOn_exp.2 (Set.mem_univ x.2) (Set.mem_univ y.2) ha hb hab
  have hlin : (M (a • x.1 + b • y.1)) =
      (a : ℂ) • M x.1 + (b : ℂ) • M y.1 := by
    rw [M.map_add, M.map_smul, M.map_smul]
    simp [Complex.coe_smul]
  have hquad : quadFormRe h (M (a • x.1 + b • y.1)) =
      a * quadFormRe h (M x.1) + b * quadFormRe h (M y.1) := by
    rw [hlin, quadFormRe_add]
    simp only [quadFormRe_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hnorm : l2Norm (M (a • x.1 + b • y.1) *ᵥ h) ≤
      a * l2Norm (M x.1 *ᵥ h) + b * l2Norm (M y.1 *ᵥ h) := by
    rw [hlin, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    calc
      l2Norm ((a : ℂ) • (M x.1 *ᵥ h) + (b : ℂ) • (M y.1 *ᵥ h))
        ≤ l2Norm ((a : ℂ) • (M x.1 *ᵥ h)) + l2Norm ((b : ℂ) • (M y.1 *ᵥ h)) :=
            l2Norm_add_le _ _
      _ = a * l2Norm (M x.1 *ᵥ h) + b * l2Norm (M y.1 *ᵥ h) := by
            rw [l2Norm_smul_of_nonneg ha, l2Norm_smul_of_nonneg hb]
  dsimp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  nlinarith [show a * c + b * c = c by linear_combination c * hab]

/-- Convexity of the `Term 2`/`Term 3` Taylor-linearized constraint set
`quad + 2ε‖Mv‖ + c ≤ exp(b̂)(b - b̂ + 1)` appearing in `\eqref{50}`, `\eqref{51}`
(`main.tex:777-778`). -/
theorem convex_quadForm_add_l2Norm_le_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : Fin N → ℂ) (M : E →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) (ε c bHat : ℝ) (hε : 0 ≤ ε) :
    Convex ℝ {p : E × ℝ |
      quadFormRe h (M p.1) + 2 * ε * l2Norm (M p.1 *ᵥ h) + c ≤
        Real.exp bHat * (p.2 - bHat + 1)} := by
  intro x hx y hy a b ha hb hab
  have hlin : (M (a • x.1 + b • y.1)) =
      (a : ℂ) • M x.1 + (b : ℂ) • M y.1 := by
    rw [M.map_add, M.map_smul, M.map_smul]
    simp [Complex.coe_smul]
  have hquad : quadFormRe h (M (a • x.1 + b • y.1)) =
      a * quadFormRe h (M x.1) + b * quadFormRe h (M y.1) := by
    rw [hlin, quadFormRe_add]
    simp only [quadFormRe_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hnorm : l2Norm (M (a • x.1 + b • y.1) *ᵥ h) ≤
      a * l2Norm (M x.1 *ᵥ h) + b * l2Norm (M y.1 *ᵥ h) := by
    rw [hlin, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    calc
      l2Norm ((a : ℂ) • (M x.1 *ᵥ h) + (b : ℂ) • (M y.1 *ᵥ h))
        ≤ l2Norm ((a : ℂ) • (M x.1 *ᵥ h)) + l2Norm ((b : ℂ) • (M y.1 *ᵥ h)) :=
            l2Norm_add_le _ _
      _ = a * l2Norm (M x.1 *ᵥ h) + b * l2Norm (M y.1 *ᵥ h) := by
            rw [l2Norm_smul_of_nonneg ha, l2Norm_smul_of_nonneg hb]
  dsimp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  nlinarith [show a * c + b * c = c by linear_combination c * hab,
    show a * (Real.exp bHat * (x.2 - bHat + 1)) + b * (Real.exp bHat * (y.2 - bHat + 1)) =
      Real.exp bHat * (a * x.2 + b * y.2 - bHat + 1) by
      linear_combination Real.exp bHat * (1 - bHat) * hab]

/-- Optimization variable space `Ψ = (W, R, U, λ, a, b, c, d)` for Sub-problem 1 (`\eqref{eq51}`,
`main.tex:795`). -/
abbrev Subproblem1Point (N K L : ℕ) : Type :=
  (Fin K → Matrix (Fin N) (Fin N) ℂ) ×
  (Fin L → Matrix (Fin N) (Fin N) ℂ) ×
  (Fin L → ℝ) ×
  ℝ ×
  (Fin K → ℝ) ×
  (Fin K → ℝ) ×
  (Fin L → Fin K → ℝ) ×
  (Fin L → Fin K → ℝ)

private lemma matrix_smul_add_sum {α : Type*} (s : Finset α)
    (X Y : α → Matrix (Fin N) (Fin N) ℂ) (a b : ℝ) :
    (∑ i ∈ s, ((a • X + b • Y) i)) =
      (a : ℂ) • (∑ i ∈ s, X i) + (b : ℂ) • (∑ i ∈ s, Y i) := by
  classical
  have h1 : ∀ i ∈ s, ((a • X + b • Y) i) = (a : ℂ) • X i + (b : ℂ) • Y i := by
    intro i _
    ext r c
    simp [Complex.real_smul]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]

private lemma quadFormRe_smul_add (h : Fin N → ℂ) (A B : Matrix (Fin N) (Fin N) ℂ) (a b : ℝ) :
    quadFormRe h ((a : ℂ) • A + (b : ℂ) • B) = a * quadFormRe h A + b * quadFormRe h B := by
  rw [quadFormRe_add]
  simp only [quadFormRe_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma trace_re_smul_add (A B : Matrix (Fin N) (Fin N) ℂ) (a b : ℝ) :
    (((a : ℂ) • A + (b : ℂ) • B).trace).re = a * (A.trace).re + b * (B.trace).re := by
  simp [Matrix.trace, Complex.re_sum, Finset.sum_add_distrib, Complex.mul_re,
    ← Finset.mul_sum]

private lemma crb_lmi_matrix_smul_add (T σeSq : ℝ) (β : ℂ) (B BDot : Matrix (Fin N) (Fin N) ℂ)
    (Rx₁ Rx₂ : Matrix (Fin N) (Fin N) ℂ) (U₁ U₂ a b : ℝ) :
    let M₁ := Matrix.fromBlocks
      (Matrix.of (fun (_ _ : Fin 1) ↦ fimThetaTheta T σeSq β BDot Rx₁ - U₁))
      (fimThetaBeta T σeSq β B Rx₁ BDot) (fimThetaBeta T σeSq β B Rx₁ BDot)ᵀ
      (fimBetaBeta T σeSq B Rx₁)
    let M₂ := Matrix.fromBlocks
      (Matrix.of (fun (_ _ : Fin 1) ↦ fimThetaTheta T σeSq β BDot Rx₂ - U₂))
      (fimThetaBeta T σeSq β B Rx₂ BDot) (fimThetaBeta T σeSq β B Rx₂ BDot)ᵀ
      (fimBetaBeta T σeSq B Rx₂)
    Matrix.fromBlocks
      (Matrix.of (fun (_ _ : Fin 1) ↦
        fimThetaTheta T σeSq β BDot ((a : ℂ) • Rx₁ + (b : ℂ) • Rx₂) - (a * U₁ + b * U₂)))
      (fimThetaBeta T σeSq β B ((a : ℂ) • Rx₁ + (b : ℂ) • Rx₂) BDot)
      (fimThetaBeta T σeSq β B ((a : ℂ) • Rx₁ + (b : ℂ) • Rx₂) BDot)ᵀ
      (fimBetaBeta T σeSq B ((a : ℂ) • Rx₁ + (b : ℂ) • Rx₂)) = a • M₁ + b • M₂ := by
  have htr : ∀ (X Y : Matrix (Fin N) (Fin N) ℂ),
      Matrix.trace (X * ((a : ℂ) • Rx₁ + (b : ℂ) • Rx₂) * Y) =
        (a : ℂ) * Matrix.trace (X * Rx₁ * Y) + (b : ℂ) * Matrix.trace (X * Rx₂ * Y) := by
    intro X Y
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
    simp [smul_eq_mul]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, fimThetaTheta_def, htr BDot BDotᴴ, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  · fin_cases j <;>
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        fimThetaBeta_def, Matrix.of_apply, htr B BDotᴴ]
      simp [Complex.mul_re, Complex.mul_im]
      ring
  · fin_cases i <;>
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, fimThetaBeta_def, Matrix.of_apply, htr B BDotᴴ]
      simp [Complex.mul_re, Complex.mul_im]
      ring
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      fimBetaBeta_def, Matrix.one_apply, htr B Bᴴ, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring

/-- Literal feasibility predicate for Sub-problem 1 (`\eqref{eq51}`, `main.tex:792`) with `0 < U_l`.
-/
def subproblem1FeasibleLiteral (ι σcSq σrSq T σeSq : ℝ)
    (hDevHat : Fin K → (Fin N → ℂ)) (εDev : Fin K → ℝ)
    (hPatHat : Fin L → (Fin N → ℂ)) (εPat : Fin L → ℝ)
    (β : Fin L → ℂ) (B BDot : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ρ bHat : Fin K → ℝ) (cHat : Fin L → Fin K → ℝ) (p : Subproblem1Point N K L) : Prop :=
  let (W, R, U, lam, a, b, c, d) := p
  (∀ k, (W k).PosSemidef) ∧
  (∀ l, (R l).PosSemidef) ∧
  (∀ l, 0 < U l ∧
    crbLMI (fimThetaTheta T σeSq (β l) (BDot l) (totalCovarianceMat W R))
      (fimThetaBeta T σeSq (β l) (B l) (totalCovarianceMat W R) (BDot l))
      (fimBetaBeta T σeSq (B l) (totalCovarianceMat W R)) (U l)) ∧
  (∀ k l, (ι / ρ k) * Real.logb 2 (Real.exp (a k - b k + d l k - c l k)) ≥ lam) ∧
  (∀ k, Real.exp (a k) ≤ term1 (hDevHat k) (εDev k) σcSq W R) ∧
  (∀ l k, Real.exp (d l k) ≤ term4 (hPatHat l) (εPat l) σrSq W R k) ∧
  (∀ k, term2 (hDevHat k) (εDev k) σcSq W R k ≤ Real.exp (bHat k) * (b k - bHat k + 1)) ∧
  (∀ l k, term3 (hPatHat l) (εPat l) σrSq W R ≤ Real.exp (cHat l k) * (c l k - cHat l k + 1))

/-- Equivalence characterizing `subproblem1FeasibleLiteral`. -/
lemma subproblem1FeasibleLiteral_iff (ι σcSq σrSq T σeSq : ℝ)
    (hDevHat : Fin K → (Fin N → ℂ)) (εDev : Fin K → ℝ)
    (hPatHat : Fin L → (Fin N → ℂ)) (εPat : Fin L → ℝ)
    (β : Fin L → ℂ) (B BDot : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ρ bHat : Fin K → ℝ) (cHat : Fin L → Fin K → ℝ) (p : Subproblem1Point N K L) :
    subproblem1FeasibleLiteral ι σcSq σrSq T σeSq hDevHat εDev hPatHat εPat β B BDot ρ bHat
        cHat p ↔
      let (W, R, U, lam, a, b, c, d) := p
      (∀ k, (W k).PosSemidef) ∧
      (∀ l, (R l).PosSemidef) ∧
      (∀ l, 0 < U l ∧
        crbLMI (fimThetaTheta T σeSq (β l) (BDot l) (totalCovarianceMat W R))
          (fimThetaBeta T σeSq (β l) (B l) (totalCovarianceMat W R) (BDot l))
          (fimBetaBeta T σeSq (B l) (totalCovarianceMat W R)) (U l)) ∧
      (∀ k l, (ι / ρ k) * Real.logb 2 (Real.exp (a k - b k + d l k - c l k)) ≥ lam) ∧
      (∀ k, Real.exp (a k) ≤ term1 (hDevHat k) (εDev k) σcSq W R) ∧
      (∀ l k, Real.exp (d l k) ≤ term4 (hPatHat l) (εPat l) σrSq W R k) ∧
      (∀ k, term2 (hDevHat k) (εDev k) σcSq W R k ≤ Real.exp (bHat k) * (b k - bHat k + 1)) ∧
      (∀ l k, term3 (hPatHat l) (εPat l) σrSq W R ≤
        Real.exp (cHat l k) * (c l k - cHat l k + 1)) := by rfl

/-- Repaired feasibility predicate for Sub-problem 1 adding the fixed-`ρ` power budget
`\eqref{eqGOPd}` omitted in `main.tex:792`. -/
def subproblem1Feasible (ι σcSq σrSq T σeSq F Pt : ℝ)
    (hDevHat : Fin K → (Fin N → ℂ)) (εDev : Fin K → ℝ)
    (hPatHat : Fin L → (Fin N → ℂ)) (εPat : Fin L → ℝ)
    (β : Fin L → ℂ) (B BDot : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ρ bHat : Fin K → ℝ) (cHat : Fin L → Fin K → ℝ) (p : Subproblem1Point N K L) : Prop :=
  subproblem1FeasibleLiteral ι σcSq σrSq T σeSq hDevHat εDev hPatHat εPat β B BDot ρ bHat cHat p ∧
    computingPower F ρ + (∑ k : Fin K, ((p.1 k).trace).re) +
      (∑ l : Fin L, ((p.2.1 l).trace).re) ≤ Pt

/-- Equivalence characterizing `subproblem1Feasible`. -/
lemma subproblem1Feasible_iff (ι σcSq σrSq T σeSq F Pt : ℝ)
    (hDevHat : Fin K → (Fin N → ℂ)) (εDev : Fin K → ℝ)
    (hPatHat : Fin L → (Fin N → ℂ)) (εPat : Fin L → ℝ)
    (β : Fin L → ℂ) (B BDot : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ρ bHat : Fin K → ℝ) (cHat : Fin L → Fin K → ℝ) (p : Subproblem1Point N K L) :
    subproblem1Feasible ι σcSq σrSq T σeSq F Pt hDevHat εDev hPatHat εPat β B BDot ρ bHat
        cHat p ↔
      subproblem1FeasibleLiteral ι σcSq σrSq T σeSq hDevHat εDev hPatHat εPat β B BDot ρ bHat
        cHat p ∧
      computingPower F ρ + (∑ k : Fin K, ((p.1 k).trace).re) +
        (∑ l : Fin L, ((p.2.1 l).trace).re) ≤ Pt := by rfl

/-- Convexity of the literal Sub-problem 1 feasible set (`\eqref{eq51}`, `main.tex:792-795`). -/
theorem convex_subproblem1FeasibleLiteral (ι σcSq σrSq T σeSq : ℝ)
    (hDevHat : Fin K → (Fin N → ℂ)) {εDev : Fin K → ℝ} (hεDev : ∀ k, 0 ≤ εDev k)
    (hPatHat : Fin L → (Fin N → ℂ)) {εPat : Fin L → ℝ} (hεPat : ∀ l, 0 ≤ εPat l)
    (β : Fin L → ℂ) (B BDot : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ρ bHat : Fin K → ℝ) (cHat : Fin L → Fin K → ℝ) :
    Convex ℝ {p : Subproblem1Point N K L |
      subproblem1FeasibleLiteral ι σcSq σrSq T σeSq hDevHat εDev hPatHat εPat β B BDot ρ bHat
        cHat p} := by
  intro x hx y hy s t hs ht hst
  rcases x with ⟨W₁, R₁, U₁, lam₁, a₁, b₁, c₁, d₁⟩
  rcases y with ⟨W₂, R₂, U₂, lam₂, a₂, b₂, c₂, d₂⟩
  rcases hx with ⟨hW₁, hR₁, hcrb₁, h46b₁, h46c₁, h46f₁, h50₁, h51₁⟩
  rcases hy with ⟨hW₂, hR₂, hcrb₂, h46b₂, h46c₂, h46f₂, h50₂, h51₂⟩
  have hWlin : ∀ q : Finset (Fin K),
      (∑ j ∈ q, (s • W₁ + t • W₂) j) = (s : ℂ) • (∑ j ∈ q, W₁ j) + (t : ℂ) • (∑ j ∈ q, W₂ j) :=
    fun q ↦ matrix_smul_add_sum q W₁ W₂ s t
  have hRlin : (∑ l : Fin L, (s • R₁ + t • R₂) l) =
      (s : ℂ) • (∑ l : Fin L, R₁ l) + (t : ℂ) • (∑ l : Fin L, R₂ l) :=
    matrix_smul_add_sum Finset.univ R₁ R₂ s t
  have hRx : totalCovarianceMat (s • W₁ + t • W₂) (s • R₁ + t • R₂) =
      (s : ℂ) • totalCovarianceMat W₁ R₁ + (t : ℂ) • totalCovarianceMat W₂ R₂ := by
    rw [totalCovarianceMat_def, totalCovarianceMat_def, totalCovarianceMat_def, hWlin, hRlin]
    simp only [smul_add]
    abel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    change (s • W₁ k + t • W₂ k).PosSemidef
    exact ((hW₁ k).smul hs).add ((hW₂ k).smul ht)
  · intro l
    change (s • R₁ l + t • R₂ l).PosSemidef
    exact ((hR₁ l).smul hs).add ((hR₂ l).smul ht)
  · intro l
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hs with rfl | hs'
      · have ht' : t = 1 := by linarith
        simpa [ht'] using (hcrb₂ l).1
      · exact add_pos_of_pos_of_nonneg (mul_pos hs' (hcrb₁ l).1) (mul_nonneg ht (hcrb₂ l).1.le)
    · have hl₁ := (hcrb₁ l).2
      have hl₂ := (hcrb₂ l).2
      rw [crbLMI_def] at hl₁ hl₂ ⊢
      dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [hRx, crb_lmi_matrix_smul_add]
      exact (hl₁.smul hs).add (hl₂.smul ht)
  · intro k l
    have hlog := fun x' : ℝ ↦ show Real.logb 2 (Real.exp x') = x' / Real.log 2 by
      rw [Real.logb, Real.log_exp]
    have h41 := h46b₁ k l
    have h42 := h46b₂ k l
    dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at h41 h42 ⊢
    rw [hlog] at h41 h42 ⊢
    have hcomb :
        (ι / ρ k) *
          (((s * a₁ k + t * a₂ k) - (s * b₁ k + t * b₂ k) + (s * d₁ l k + t * d₂ l k) -
            (s * c₁ l k + t * c₂ l k)) / Real.log 2) =
          s * ((ι / ρ k) * ((a₁ k - b₁ k + d₁ l k - c₁ l k) / Real.log 2)) +
          t * ((ι / ρ k) * ((a₂ k - b₂ k + d₂ l k - c₂ l k) / Real.log 2)) := by ring
    rw [hcomb]
    nlinarith [mul_le_mul_of_nonneg_left h41 hs, mul_le_mul_of_nonneg_left h42 ht]
  · intro k
    have hexp : Real.exp (s * a₁ k + t * a₂ k) ≤ s * Real.exp (a₁ k) + t * Real.exp (a₂ k) :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst
    have hWnorm : l2Norm (((s : ℂ) • (∑ j, W₁ j) + (t : ℂ) • (∑ j, W₂ j)) *ᵥ hDevHat k) ≤
        s * l2Norm ((∑ j, W₁ j) *ᵥ hDevHat k) + t * l2Norm ((∑ j, W₂ j) *ᵥ hDevHat k) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      exact (l2Norm_add_le _ _).trans_eq
        (by rw [l2Norm_smul_of_nonneg hs, l2Norm_smul_of_nonneg ht])
    have hRnorm : l2Norm (((s : ℂ) • (∑ l, R₁ l) + (t : ℂ) • (∑ l, R₂ l)) *ᵥ hDevHat k) ≤
        s * l2Norm ((∑ l, R₁ l) *ᵥ hDevHat k) + t * l2Norm ((∑ l, R₂ l) *ᵥ hDevHat k) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      exact (l2Norm_add_le _ _).trans_eq
        (by rw [l2Norm_smul_of_nonneg hs, l2Norm_smul_of_nonneg ht])
    have h1 := h46c₁ k
    have h2 := h46c₂ k
    dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [term1, hWlin, hRlin, quadFormRe_smul_add, quadFormRe_smul_add]
    rw [term1] at h1 h2
    nlinarith [hεDev k, show s * σcSq + t * σcSq = σcSq by linear_combination σcSq * hst]
  · intro l k
    have hexp : Real.exp (s * d₁ l k + t * d₂ l k) ≤
        s * Real.exp (d₁ l k) + t * Real.exp (d₂ l k) :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst
    have hWnorm : l2Norm (((s : ℂ) • (∑ k' ∈ Finset.univ.erase k, W₁ k') +
        (t : ℂ) • (∑ k' ∈ Finset.univ.erase k, W₂ k')) *ᵥ hPatHat l) ≤
        s * l2Norm ((∑ k' ∈ Finset.univ.erase k, W₁ k') *ᵥ hPatHat l) +
          t * l2Norm ((∑ k' ∈ Finset.univ.erase k, W₂ k') *ᵥ hPatHat l) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      exact (l2Norm_add_le _ _).trans_eq
        (by rw [l2Norm_smul_of_nonneg hs, l2Norm_smul_of_nonneg ht])
    have hRnorm : l2Norm (((s : ℂ) • (∑ m, R₁ m) + (t : ℂ) • (∑ m, R₂ m)) *ᵥ hPatHat l) ≤
        s * l2Norm ((∑ m, R₁ m) *ᵥ hPatHat l) + t * l2Norm ((∑ m, R₂ m) *ᵥ hPatHat l) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      exact (l2Norm_add_le _ _).trans_eq
        (by rw [l2Norm_smul_of_nonneg hs, l2Norm_smul_of_nonneg ht])
    have h1 := h46f₁ l k
    have h2 := h46f₂ l k
    dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [term4, hWlin, hRlin, quadFormRe_smul_add, quadFormRe_smul_add]
    rw [term4] at h1 h2
    nlinarith [hεPat l, show s * σrSq + t * σrSq = σrSq by linear_combination σrSq * hst]
  · intro k
    have hWnorm : l2Norm (((s : ℂ) • (∑ k' ∈ Finset.univ.erase k, W₁ k') +
        (t : ℂ) • (∑ k' ∈ Finset.univ.erase k, W₂ k')) *ᵥ hDevHat k) ≤
        s * l2Norm ((∑ k' ∈ Finset.univ.erase k, W₁ k') *ᵥ hDevHat k) +
          t * l2Norm ((∑ k' ∈ Finset.univ.erase k, W₂ k') *ᵥ hDevHat k) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      exact (l2Norm_add_le _ _).trans_eq
        (by rw [l2Norm_smul_of_nonneg hs, l2Norm_smul_of_nonneg ht])
    have hRnorm : l2Norm (((s : ℂ) • (∑ l, R₁ l) + (t : ℂ) • (∑ l, R₂ l)) *ᵥ hDevHat k) ≤
        s * l2Norm ((∑ l, R₁ l) *ᵥ hDevHat k) + t * l2Norm ((∑ l, R₂ l) *ᵥ hDevHat k) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      exact (l2Norm_add_le _ _).trans_eq
        (by rw [l2Norm_smul_of_nonneg hs, l2Norm_smul_of_nonneg ht])
    have h1 := h50₁ k
    have h2 := h50₂ k
    dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [term2, hWlin, hRlin, quadFormRe_smul_add, quadFormRe_smul_add]
    rw [term2] at h1 h2
    nlinarith [hεDev k, show s * σcSq + t * σcSq = σcSq by linear_combination σcSq * hst,
      show s * (Real.exp (bHat k) * (b₁ k - bHat k + 1)) +
        t * (Real.exp (bHat k) * (b₂ k - bHat k + 1)) =
        Real.exp (bHat k) * (s * b₁ k + t * b₂ k - bHat k + 1) by
        linear_combination Real.exp (bHat k) * (1 - bHat k) * hst]
  · intro l k
    have hWnorm : l2Norm (((s : ℂ) • (∑ j, W₁ j) + (t : ℂ) • (∑ j, W₂ j)) *ᵥ hPatHat l) ≤
        s * l2Norm ((∑ j, W₁ j) *ᵥ hPatHat l) + t * l2Norm ((∑ j, W₂ j) *ᵥ hPatHat l) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      exact (l2Norm_add_le _ _).trans_eq
        (by rw [l2Norm_smul_of_nonneg hs, l2Norm_smul_of_nonneg ht])
    have hRnorm : l2Norm (((s : ℂ) • (∑ m, R₁ m) + (t : ℂ) • (∑ m, R₂ m)) *ᵥ hPatHat l) ≤
        s * l2Norm ((∑ m, R₁ m) *ᵥ hPatHat l) + t * l2Norm ((∑ m, R₂ m) *ᵥ hPatHat l) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      exact (l2Norm_add_le _ _).trans_eq
        (by rw [l2Norm_smul_of_nonneg hs, l2Norm_smul_of_nonneg ht])
    have h1 := h51₁ l k
    have h2 := h51₂ l k
    dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [term3, hWlin, hRlin, quadFormRe_smul_add, quadFormRe_smul_add]
    rw [term3] at h1 h2
    nlinarith [hεPat l, show s * σrSq + t * σrSq = σrSq by linear_combination σrSq * hst,
      show s * (Real.exp (cHat l k) * (c₁ l k - cHat l k + 1)) +
        t * (Real.exp (cHat l k) * (c₂ l k - cHat l k + 1)) =
        Real.exp (cHat l k) * (s * c₁ l k + t * c₂ l k - cHat l k + 1) by
        linear_combination Real.exp (cHat l k) * (1 - cHat l k) * hst]

/-- Convexity of the repaired Sub-problem 1 feasible set (`\eqref{eq51}` together with the
fixed-`ρ` power budget `\eqref{eqGOPd}`). -/
theorem convex_subproblem1Feasible (ι σcSq σrSq T σeSq F Pt : ℝ)
    (hDevHat : Fin K → (Fin N → ℂ)) {εDev : Fin K → ℝ} (hεDev : ∀ k, 0 ≤ εDev k)
    (hPatHat : Fin L → (Fin N → ℂ)) {εPat : Fin L → ℝ} (hεPat : ∀ l, 0 ≤ εPat l)
    (β : Fin L → ℂ) (B BDot : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ρ bHat : Fin K → ℝ) (cHat : Fin L → Fin K → ℝ) :
    Convex ℝ {p : Subproblem1Point N K L |
      subproblem1Feasible ι σcSq σrSq T σeSq F Pt hDevHat εDev hPatHat εPat β B BDot ρ bHat
        cHat p} := by
  have hlit := convex_subproblem1FeasibleLiteral ι σcSq σrSq T σeSq hDevHat hεDev hPatHat hεPat
    β B BDot ρ bHat cHat
  intro x hx y hy s t hs ht hst
  refine ⟨hlit hx.1 hy.1 hs ht hst, ?_⟩
  have htr : ∀ {α : Type} (X Y : α → Matrix (Fin N) (Fin N) ℂ) (i : α),
      (((s • X + t • Y) i).trace).re = s * ((X i).trace).re + t * ((Y i).trace).re := by
    intro α X Y i
    have hmat : (s • X + t • Y) i = (s : ℂ) • X i + (t : ℂ) • Y i := by
      ext r c
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul, smul_eq_mul]
    rw [hmat, trace_re_smul_add]
  rcases x with ⟨W₁, R₁, U₁, lam₁, a₁, b₁, c₁, d₁⟩
  rcases y with ⟨W₂, R₂, U₂, lam₂, a₂, b₂, c₂, d₂⟩
  have hx' := hx.2
  have hy' := hy.2
  dsimp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add] at hx' hy' ⊢
  simp_rw [htr, Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith [hx', hy',
    show s * (computingPower F ρ - Pt) + t * (computingPower F ρ - Pt) =
      computingPower F ρ - Pt by linear_combination (computingPower F ρ - Pt) * hst]

end ConservativeReformulation

end Papers.arxiv_2510_11514
