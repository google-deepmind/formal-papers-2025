module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesus-Pablo Toledo-Zucco, Frédéric
   Gouaisbaut, Gaetan Chapput, "Reduced-order Smith predictor for state feedback control with
   guaranteed stability", arXiv:2512.02579 (v1), https://arxiv.org/abs/2512.02579. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Papers.arxiv_2512_02579.Example2Tables
public import Papers.arxiv_2512_02579.LmiPerturbation
import PaperLib.Analysis.ODE.Observability
import Mathlib.Tactic

/-!
# Example 2: Certified LQR CARE Solution, Loewner Sandwich, and Dynamic Controller Bounds

This module constructs the unique positive-definite stabilizing solution `example2CARESol` of the
continuous-time algebraic Riccati equation (CARE) for Example 2 (`Q = I₃`, `R = 1`) from Section V.B
of Toledo-Zucco, Gouaisbaut, and Chapput (arXiv:2512.02579v1), derives the feedback gain
`example2K = -careGain ex2B 1 example2CARESol`, proves closed-loop Hurwitz stability, establishes an
entrywise Loewner sandwich around `example2CARESol` to within `10⁻¹⁷`, and certifies the `N = 2`
controller matrices `K₁`, `K₂`, `H`, `Ã_d`, `B̃_d` against the reported 4-decimal values to within
`< 10⁻⁴`, together with subdivision exponential tables for `N ≤ 4`.
-/

public section

namespace Papers.arxiv_2512_02579

open Finset Matrix

/-! ### 1. Example 2 Plant and Unique Positive-Definite Stabilizing CARE Solution -/

/-- Open-loop state matrix $A \in \mathbb{R}^{3 \times 3}$ for Example 2 (Section V.B). -/
@[expose] def ex2A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2, 0, 1], ![1, -2, -2], ![0, 1, -1]]

/-- Input matrix $B = [0, 0, 1]^\top$ for Example 2 (Section V.B). -/
@[expose] def ex2B : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of ![![0], ![0], ![1]]

/-- Output matrix $C = [1, 0, 0]$ for Example 2 (Section V.B). -/
@[expose] def ex2C : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0]]

/-- Constant input delay $D = 1/2$ for Example 2 (Section V.B). -/
@[expose] noncomputable def ex2D : ℝ := 1 / 2

theorem ex2_isControllable : Matrix.IsControllable ex2A ex2B := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro x
  let c0 : ℝ := x 0 + x 2
  let c1 : ℝ := (7 * x 0 - x 1) / 9
  let c2 : ℝ := (2 * x 0 + x 1) / 9
  have hMem :
      (ex2A ^ 0 * ex2B) *ᵥ (fun _ ↦ c0) +
        (ex2A ^ 1 * ex2B) *ᵥ (fun _ ↦ c1) +
        (ex2A ^ 2 * ex2B) *ᵥ (fun _ ↦ c2) ∈ Matrix.reachableSubmodule ex2A ex2B :=
    Submodule.add_mem _
      (Submodule.add_mem _
        (Matrix.pow_mul_mulVec_mem_reachableSubmodule ex2A ex2B 0 _)
        (Matrix.pow_mul_mulVec_mem_reachableSubmodule ex2A ex2B 1 _))
      (Matrix.pow_mul_mulVec_mem_reachableSubmodule ex2A ex2B 2 _)
  have hEq :
      (ex2A ^ 0 * ex2B) *ᵥ (fun _ ↦ c0) +
        (ex2A ^ 1 * ex2B) *ᵥ (fun _ ↦ c1) +
        (ex2A ^ 2 * ex2B) *ᵥ (fun _ ↦ c2) = x := by
    rw [pow_zero, pow_one, sq]
    ext i
    fin_cases i <;> · simp [dotProduct, ex2A, ex2B, c0, c1, c2]; ring
  rwa [hEq] at hMem

theorem ex2_isObservable_one :
    Matrix.IsObservable ex2A (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [Matrix.isObservable_iff_forall_fin]
  intro v hv
  have h0 := hv 0
  simpa using h0

theorem ex2_care_existsUnique :
    (∃! P : Matrix (Fin 3) (Fin 3) ℝ, P.PosDef ∧
      Matrix.IsContinuousARE ex2A ex2B 1 ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1) P) ∧
      ∀ P : Matrix (Fin 3) (Fin 3) ℝ, P.PosDef →
        Matrix.IsContinuousARE ex2A ex2B 1 ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1) P →
        Matrix.IsStabilizingCARE ex2A ex2B 1 ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1) P :=
  Matrix.existsUnique_posDef_isContinuousARE_of_isObservable
    Matrix.PosDef.one ex2_isControllable.isContinuousStabilizable ex2_isObservable_one

/-- Unique positive-definite stabilizing solution $P$ of the LQR CARE ($Q = I_3, R = 1$) for
Example 2. -/
noncomputable def example2CARESol : Matrix (Fin 3) (Fin 3) ℝ :=
  Classical.choose ex2_care_existsUnique.1.exists

theorem example2CARESol_posDef : example2CARESol.PosDef :=
  (Classical.choose_spec ex2_care_existsUnique.1.exists).1

theorem example2CARESol_isContinuousARE :
    Matrix.IsContinuousARE ex2A ex2B 1 1 example2CARESol := by
  have h := (Classical.choose_spec ex2_care_existsUnique.1.exists).2
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1 = 1 := by
    rw [Matrix.transpose_one, Matrix.one_mul]
  dsimp [example2CARESol]
  convert h
  exact h1.symm

theorem example2CARESol_isStabilizingCARE :
    Matrix.IsStabilizingCARE ex2A ex2B 1 1 example2CARESol := by
  have h := ex2_care_existsUnique.2 example2CARESol example2CARESol_posDef
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1 = 1 := by
    rw [Matrix.transpose_one, Matrix.one_mul]
  have h2 : Matrix.IsContinuousARE ex2A ex2B 1 ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1)
      example2CARESol := by
    convert example2CARESol_isContinuousARE
  convert h h2
  exact h1.symm

/-- Stabilizing LQR state-feedback gain $K = -R^{-1} B^\top P$ for Example 2. -/
@[expose] noncomputable def example2K : Matrix (Fin 1) (Fin 3) ℝ :=
  -Matrix.careGain ex2B 1 example2CARESol

theorem example2_closedLoop_isHurwitzStable : (ex2A + ex2B * example2K).IsHurwitzStable := by
  have hcl : ex2A + ex2B * example2K = Matrix.careClosedLoop ex2A ex2B 1 example2CARESol := by
    rw [example2K, Matrix.careClosedLoop_def, Matrix.mul_neg, sub_eq_add_neg]
  rw [hcl]
  exact example2CARESol_isStabilizingCARE.2

/-! ### 2. Certified Loewner Sandwich for `example2CARESol` -/


/-- Boolean checker verifying entrywise proximity $|M_{ij} - R_{ij}| \le \text{err}$ for `Mat3Z`. -/
@[expose] def isMat3ZNearIntList (M_z : Mat3Z) (Mrows : List (List Int)) (err : Int) : Bool :=
  decide (|M_z.m00 - (Mrows.getD 0 []).getD 0 0| ≤ err) &&
  decide (|M_z.m01 - (Mrows.getD 0 []).getD 1 0| ≤ err) &&
  decide (|M_z.m02 - (Mrows.getD 0 []).getD 2 0| ≤ err) &&
  decide (|M_z.m10 - (Mrows.getD 1 []).getD 0 0| ≤ err) &&
  decide (|M_z.m11 - (Mrows.getD 1 []).getD 1 0| ≤ err) &&
  decide (|M_z.m12 - (Mrows.getD 1 []).getD 2 0| ≤ err) &&
  decide (|M_z.m20 - (Mrows.getD 2 []).getD 0 0| ≤ err) &&
  decide (|M_z.m21 - (Mrows.getD 2 []).getD 1 0| ≤ err) &&
  decide (|M_z.m22 - (Mrows.getD 2 []).getD 2 0| ≤ err)

/-- Boolean checker verifying every entry of every matrix in `ms` has absolute value $\le B$. -/
@[expose] def allMat3ZAbsLe (ms : List Mat3Z) (B : Int) : Bool :=
  ms.all fun M ↦
    decide (|M.m00| ≤ B) && decide (|M.m01| ≤ B) && decide (|M.m02| ≤ B) &&
    decide (|M.m10| ≤ B) && decide (|M.m11| ≤ B) && decide (|M.m12| ≤ B) &&
    decide (|M.m20| ≤ B) && decide (|M.m21| ≤ B) && decide (|M.m22| ≤ B)

private lemma mat3Z_toMatrix_apply (M : Mat3Z) (i j : Fin 3) :
    M.toMatrix i j = (M.entry i j : ℝ) := rfl

private lemma mat3Z_entry_00 (M : Mat3Z) : M.entry 0 0 = M.m00 := rfl
private lemma mat3Z_entry_01 (M : Mat3Z) : M.entry 0 1 = M.m01 := rfl
private lemma mat3Z_entry_02 (M : Mat3Z) : M.entry 0 2 = M.m02 := rfl
private lemma mat3Z_entry_10 (M : Mat3Z) : M.entry 1 0 = M.m10 := rfl
private lemma mat3Z_entry_11 (M : Mat3Z) : M.entry 1 1 = M.m11 := rfl
private lemma mat3Z_entry_12 (M : Mat3Z) : M.entry 1 2 = M.m12 := rfl
private lemma mat3Z_entry_20 (M : Mat3Z) : M.entry 2 0 = M.m20 := rfl
private lemma mat3Z_entry_21 (M : Mat3Z) : M.entry 2 1 = M.m21 := rfl
private lemma mat3Z_entry_22 (M : Mat3Z) : M.entry 2 2 = M.m22 := rfl

private lemma ex2_S_Y_eq : ex2SY = 1000000000000000000000000 := rfl
private lemma ex2_S_Q_eq : ex2SQ = 10000000000000000000000000000000000000000 := rfl
private lemma ex2_L_eq : ex2L = 4 := rfl
private lemma ex2_Minv_S_eq : ex2MinvS = 100000000000000 := rfl
private lemma ex2_A_z_def : ex2AZ = ⟨2, 0, 1, 1, -2, -2, 0, 1, -1⟩ := rfl
private lemma ex2_B_z_0 : ex2BZ 0 = 0 := rfl
private lemma ex2_B_z_1 : ex2BZ 1 = 0 := rfl
private lemma ex2_B_z_2 : ex2BZ 2 = 1 := rfl
private lemma ex2_qs_length : ex2Qs.length = 13 := rfl
private lemma ex2_K1_N2_num0_eq :
    ex2K1N2Num0 = -(961031702712742213575245233213205757309828647 * 10 ^ 60 +
      896976299575747211973633119035503208958576358764459761168978) := rfl
private lemma ex2_K1_N2_num1_eq :
    ex2K1N2Num1 = -(678764100699819687400887622823439910175064035 * 10 ^ 60 +
      647224939710915438007284081043642909463964671191904858742226) := rfl
private lemma ex2_K2_N2_num0_eq :
    ex2K2N2Num0 = -470112003424028269241342260946557122883486762680479832497758234993 := rfl
private lemma ex2_K2_N2_num1_eq :
    ex2K2N2Num1 = -31932883572981238672824752788544002691532757957876214940164516985 := rfl
private lemma ex2_K2_N2_num2_eq :
    ex2K2N2Num2 = -132171161835479515639916485806897246010185576891717069066674608258 := rfl

private lemma allMat3ZAbsLe_spec {ms : List Mat3Z} {B : Int}
    (h : allMat3ZAbsLe ms B = true) {q : Mat3Z} (hq : q ∈ ms) (i j : Fin 3) :
    |q.entry i j| ≤ B := by
  simp only [allMat3ZAbsLe, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hq' := h q hq
  fin_cases i <;> fin_cases j <;> tauto

private lemma isMat3ZNearIntList_entry_abs_le {M_z : Mat3Z} {Mrows : List (List Int)}
    {err : Int} (h : isMat3ZNearIntList M_z Mrows err = true) (i j : Fin 3) :
    |M_z.entry i j - (Mrows.getD i.val []).getD j.val 0| ≤ err := by
  simp only [isMat3ZNearIntList, Bool.and_eq_true, decide_eq_true_eq] at h
  fin_cases i <;> fin_cases j <;> tauto

private lemma posDef_mat3Z_of_intGram (M : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : M.IsSymm)
    (S δ err : Int) (hS : 0 < S) (hδ : 0 < δ) (_herr : 0 ≤ err) (hgap : 3 * err < δ)
    (M_z : Mat3Z) (hMeq : ∀ i j : Fin 3, M i j = (M_z.entry i j : ℝ) / (S : ℝ))
    (Lrows Mrows : List (List Int))
    (hLlen : Lrows.length = 3) (hLcol : ∀ r ∈ Lrows, r.length = 3)
    (hgram : isGramAddDiagRows δ Lrows Mrows = true)
    (hnear : isMat3ZNearIntList M_z Mrows err = true) :
    M.PosDef := by
  let Mref : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ ((Mrows.getD i.val []).getD j.val 0 : ℝ) / (S : ℝ)
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hlow := isGramAddDiagRows_lower δ S hδ hS Lrows Mrows hLlen hLcol hgram Mref
    (fun _ _ ↦ rfl)
  refine posDef_of_entrywise_near_posDefLower hSymm
    (c_low := (δ : ℝ) / (S : ℝ)) (ε := (err : ℝ) / (S : ℝ))
    (by positivity) hlow.2 (fun i j ↦ ?_) ?_
  · rw [hMeq i j]
    dsimp only [Mref, Matrix.of_apply]
    rw [← sub_div, abs_div, abs_of_pos hSpos]
    refine div_le_div_of_nonneg_right ?_ hSpos.le
    exact_mod_cast isMat3ZNearIntList_entry_abs_le hnear i j
  · have hgapR : (3 : ℝ) * (err : ℝ) < (δ : ℝ) := by exact_mod_cast hgap
    simpa [mul_div_assoc] using div_lt_div_of_pos_right hgapR hSpos

/-- Scaled rational approximation $Y_0$ of the Example 2 LQR CARE solution. -/
@[expose] noncomputable def ex2Y0 : Matrix (Fin 3) (Fin 3) ℝ :=
  (ex2SY : ℝ)⁻¹ • ex2Y0Z.toMatrix

private noncomputable def ex2_Ylo : Matrix (Fin 3) (Fin 3) ℝ :=
  (ex2SY : ℝ)⁻¹ • ex2YloZ.toMatrix

private noncomputable def ex2_Yhi : Matrix (Fin 3) (Fin 3) ℝ :=
  (ex2SY : ℝ)⁻¹ • ex2YhiZ.toMatrix

private lemma ex2_Y0_isSymm : ex2Y0.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma ex2_Ylo_isSymm : ex2_Ylo.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma ex2_Yhi_isSymm : ex2_Yhi.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma ex2_Ylo_posDef : ex2_Ylo.PosDef := by
  refine posDef_mat3Z_of_intGram ex2_Ylo ex2_Ylo_isSymm ex2SY ex2YloDelta ex2YloErr
    (by decide) (by decide) (by decide) (by decide) ex2YloZ
    (fun i j ↦ by simp [ex2_Ylo, mat3Z_toMatrix_apply, div_eq_mul_inv, mul_comm])
    ex2YloL ex2YloM rfl (by decide) (by decide) (by decide)

private lemma ex2_Yhi_posDef : ex2_Yhi.PosDef := by
  refine posDef_mat3Z_of_intGram ex2_Yhi ex2_Yhi_isSymm ex2SY ex2YhiDelta ex2YhiErr
    (by decide) (by decide) (by decide) (by decide) ex2YhiZ
    (fun i j ↦ by simp [ex2_Yhi, mat3Z_toMatrix_apply, div_eq_mul_inv, mul_comm])
    ex2YhiL ex2YhiM rfl (by decide) (by decide) (by decide)

private lemma ex2_Rlo_eq (i j : Fin 3) :
    Matrix.careResidual ex2A ex2B 1 1 ex2_Ylo i j =
      (ex2RloZ.entry i j : ℝ) / ((ex2SY * ex2SY : Int) : ℝ) := by
  have hSY : (ex2SY : ℝ) ≠ 0 := by exact_mod_cast (by decide : ex2SY ≠ 0)
  have hA : ∀ r c : Fin 3, ex2A r c = (ex2AZ.entry r c : ℝ) := by
    intro r c; fin_cases r <;> fin_cases c <;>
      simp [ex2A, ex2_A_z_def, mat3Z_entry_00, mat3Z_entry_01, mat3Z_entry_02,
        mat3Z_entry_10, mat3Z_entry_11, mat3Z_entry_12, mat3Z_entry_20, mat3Z_entry_21,
        mat3Z_entry_22]
  have hB : ∀ r : Fin 3, ex2B r 0 = if r = 2 then (1 : ℝ) else 0 := by
    intro r; fin_cases r <;> simp [ex2B]
  have hY : ∀ r c : Fin 3, ex2_Ylo r c = (ex2YloZ.entry r c : ℝ) / (ex2SY : ℝ) := by
    intro r c
    simp only [ex2_Ylo, Matrix.smul_apply, smul_eq_mul, mat3Z_toMatrix_apply, div_eq_mul_inv,
      mul_comm]
  have hYsym : ex2YloZ.entry 2 j = ex2YloZ.entry j 2 := by fin_cases j <;> decide
  have hint : ex2SY * (∑ k : Fin 3, (ex2AZ.entry k i * ex2YloZ.entry k j +
      ex2YloZ.entry i k * ex2AZ.entry k j)) -
      ex2YloZ.entry i 2 * ex2YloZ.entry j 2 +
      (if i = j then ex2SY * ex2SY else 0) = ex2RloZ.entry i j := by
    fin_cases i <;> fin_cases j <;> decide
  have hintR : (ex2SY : ℝ) * (∑ k : Fin 3, ((ex2AZ.entry k i : ℝ) * (ex2YloZ.entry k j : ℝ) +
      (ex2YloZ.entry i k : ℝ) * (ex2AZ.entry k j : ℝ))) -
      (ex2YloZ.entry i 2 : ℝ) * (ex2YloZ.entry j 2 : ℝ) +
      (if i = j then (ex2SY : ℝ) * (ex2SY : ℝ) else 0) =
      (ex2RloZ.entry i j : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ)) hint
    push_cast at h
    exact h
  simp only [Fin.sum_univ_three, hYsym] at hintR
  simp only [Matrix.careResidual_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.one_apply, Matrix.mul_one, Fin.sum_univ_one, hA, hB, hY]
  simp only [Fin.sum_univ_three, hYsym]
  rw [← hintR]
  push_cast
  split_ifs <;> · field_simp; ring

private lemma ex2_Rhi_neg_eq (i j : Fin 3) :
    (-(Matrix.careResidual ex2A ex2B 1 1 ex2_Yhi)) i j =
      (ex2RhiNegZ.entry i j : ℝ) / ((ex2SY * ex2SY : Int) : ℝ) := by
  have hSY : (ex2SY : ℝ) ≠ 0 := by exact_mod_cast (by decide : ex2SY ≠ 0)
  have hA : ∀ r c : Fin 3, ex2A r c = (ex2AZ.entry r c : ℝ) := by
    intro r c; fin_cases r <;> fin_cases c <;>
      simp [ex2A, ex2_A_z_def, mat3Z_entry_00, mat3Z_entry_01, mat3Z_entry_02,
        mat3Z_entry_10, mat3Z_entry_11, mat3Z_entry_12, mat3Z_entry_20, mat3Z_entry_21,
        mat3Z_entry_22]
  have hB : ∀ r : Fin 3, ex2B r 0 = if r = 2 then (1 : ℝ) else 0 := by
    intro r; fin_cases r <;> simp [ex2B]
  have hY : ∀ r c : Fin 3, ex2_Yhi r c = (ex2YhiZ.entry r c : ℝ) / (ex2SY : ℝ) := by
    intro r c
    simp only [ex2_Yhi, Matrix.smul_apply, smul_eq_mul, mat3Z_toMatrix_apply, div_eq_mul_inv,
      mul_comm]
  have hYsym : ex2YhiZ.entry 2 j = ex2YhiZ.entry j 2 := by fin_cases j <;> decide
  have hint : -(ex2SY * (∑ k : Fin 3, (ex2AZ.entry k i * ex2YhiZ.entry k j +
      ex2YhiZ.entry i k * ex2AZ.entry k j)) -
      ex2YhiZ.entry i 2 * ex2YhiZ.entry j 2 +
      (if i = j then ex2SY * ex2SY else 0)) = ex2RhiNegZ.entry i j := by
    fin_cases i <;> fin_cases j <;> decide
  have hintR : -( (ex2SY : ℝ) * (∑ k : Fin 3, ((ex2AZ.entry k i : ℝ) *
      (ex2YhiZ.entry k j : ℝ) + (ex2YhiZ.entry i k : ℝ) * (ex2AZ.entry k j : ℝ))) -
      (ex2YhiZ.entry i 2 : ℝ) * (ex2YhiZ.entry j 2 : ℝ) +
      (if i = j then (ex2SY : ℝ) * (ex2SY : ℝ) else 0)) =
      (ex2RhiNegZ.entry i j : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ)) hint
    push_cast at h
    exact h
  simp only [Fin.sum_univ_three, hYsym] at hintR
  simp only [Matrix.neg_apply, Matrix.careResidual_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mul_one, Fin.sum_univ_one,
    hA, hB, hY]
  simp only [Fin.sum_univ_three, hYsym]
  rw [← hintR]
  push_cast
  split_ifs <;> · field_simp; ring

private lemma ex2_Rlo_posDef : (Matrix.careResidual ex2A ex2B 1 1 ex2_Ylo).PosDef := by
  have hS : Matrix.IsSymm (Matrix.careResidual ex2A ex2B 1 1 ex2_Ylo) :=
    Matrix.isSymm_careResidual ex2A ex2B Matrix.isSymm_one Matrix.isSymm_one ex2_Ylo_isSymm
  refine posDef_mat3Z_of_intGram _ hS (ex2SY * ex2SY) ex2RloDelta ex2RloErr
    (by decide) (by decide) (by decide) (by decide) ex2RloZ ex2_Rlo_eq
    ex2RloL ex2RloM rfl (by decide) (by decide) (by decide)

private lemma ex2_Rhi_neg_posDef : (-(Matrix.careResidual ex2A ex2B 1 1 ex2_Yhi)).PosDef := by
  have hS : Matrix.IsSymm (-(Matrix.careResidual ex2A ex2B 1 1 ex2_Yhi)) :=
    (Matrix.isSymm_careResidual ex2A ex2B Matrix.isSymm_one Matrix.isSymm_one
      ex2_Yhi_isSymm).neg
  refine posDef_mat3Z_of_intGram _ hS (ex2SY * ex2SY) ex2RhiNegDelta ex2RhiNegErr
    (by decide) (by decide) (by decide) (by decide) ex2RhiNegZ ex2_Rhi_neg_eq
    ex2RhiNegL ex2RhiNegM rfl (by decide) (by decide) (by decide)

private lemma ex2_Yhi_sub_X_posSemidef : (ex2_Yhi - example2CARESol).PosSemidef := by
  have hstab : Matrix.IsStabilizingCARE ex2A ex2B 1
      ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1) example2CARESol := by
    have h := example2CARESol_isStabilizingCARE
    rwa [Matrix.transpose_one, Matrix.one_mul]
  have hres : (-(Matrix.careResidual ex2A ex2B (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹
      ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1) ex2_Yhi)).PosSemidef := by
    simpa [inv_one] using ex2_Rhi_neg_posDef.posSemidef
  exact Matrix.posSemidef_sub_of_isStabilizingCARE_of_residual_nonpos
    Matrix.PosDef.one hstab ex2_Yhi_posDef.posSemidef hres
    ex2_isObservable_one.isContinuousDetectable

private lemma ex2_X_sub_Ylo_posSemidef : (example2CARESol - ex2_Ylo).PosSemidef := by
  let X := example2CARESol
  let Acl := Matrix.careClosedLoop ex2A ex2B 1 X
  have hXcare : Matrix.IsContinuousARE ex2A ex2B 1 1 X := example2CARESol_isContinuousARE
  have hXsymm : X.IsSymm := hXcare.1
  have hXres : ex2Aᵀ * X + X * ex2A - X * ex2B * ex2Bᵀ * X + 1 = 0 := by
    simpa [Matrix.IsContinuousARE, Matrix.careResidual, inv_one, Matrix.mul_assoc] using hXcare.2
  have hAcl_hurw : Acl.IsHurwitzStable := example2CARESol_isStabilizingCARE.2
  have hAcl_eq : Acl = ex2A - ex2B * ex2Bᵀ * X := by
    simp [Acl, Matrix.careClosedLoop_def, Matrix.careGain_def, inv_one, Matrix.mul_assoc]
  have hAcl_T : Aclᵀ = ex2Aᵀ - X * ex2B * ex2Bᵀ := by
    rw [hAcl_eq, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hXsymm.eq, Matrix.mul_assoc]
  have hdiffSymm : (X - ex2_Ylo).IsSymm := hXsymm.sub ex2_Ylo_isSymm
  have hlyap : -(Aclᵀ * (X - ex2_Ylo) + (X - ex2_Ylo) * Acl) =
      Matrix.careResidual ex2A ex2B 1 1 ex2_Ylo +
        ((X - ex2_Ylo) * ex2B) * ((X - ex2_Ylo) * ex2B)ᵀ := by
    have hR : Matrix.careResidual ex2A ex2B 1 1 ex2_Ylo =
        ex2Aᵀ * ex2_Ylo + ex2_Ylo * ex2A - ex2_Ylo * ex2B * ex2Bᵀ * ex2_Ylo + 1 := by
      simp [Matrix.careResidual_def, Matrix.mul_assoc]
    have hZ : ((X - ex2_Ylo) * ex2B) * ((X - ex2_Ylo) * ex2B)ᵀ =
        X * ex2B * ex2Bᵀ * X - X * ex2B * ex2Bᵀ * ex2_Ylo -
          ex2_Ylo * ex2B * ex2Bᵀ * X + ex2_Ylo * ex2B * ex2Bᵀ * ex2_Ylo := by
      rw [Matrix.transpose_mul, Matrix.transpose_sub, hXsymm.eq, ex2_Ylo_isSymm.eq]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    have h1 : Aclᵀ * (X - ex2_Ylo) + (X - ex2_Ylo) * Acl =
        (ex2Aᵀ * X + X * ex2A) - (ex2Aᵀ * ex2_Ylo + ex2_Ylo * ex2A) -
          2 • (X * ex2B * ex2Bᵀ * X) + X * ex2B * ex2Bᵀ * ex2_Ylo +
          ex2_Ylo * ex2B * ex2Bᵀ * X := by
      rw [hAcl_T, hAcl_eq]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, two_smul]
      abel
    have hAtX : ex2Aᵀ * X + X * ex2A = X * ex2B * ex2Bᵀ * X - 1 := by
      calc ex2Aᵀ * X + X * ex2A
        _ = (ex2Aᵀ * X + X * ex2A - X * ex2B * ex2Bᵀ * X + 1) +
            (X * ex2B * ex2Bᵀ * X - 1) := by abel
        _ = 0 + (X * ex2B * ex2Bᵀ * X - 1) := by rw [hXres]
        _ = X * ex2B * ex2Bᵀ * X - 1 := zero_add _
    rw [h1, hAtX, hR, hZ, two_smul]
    abel
  have hZZ : (((X - ex2_Ylo) * ex2B) * ((X - ex2_Ylo) * ex2B)ᵀ).PosSemidef := by
    let Z := (X - ex2_Ylo) * ex2B
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j
      simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
    · have hsq : (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * (Z * Zᵀ) i j * xj) =
          (∑ i : Fin 3, v i * Z i 0) ^ 2 := by
        have h1 : ∀ i : Fin 3, (v.sum fun j xj ↦ star (v i) * (Z * Zᵀ) i j * xj) =
            ∑ j : Fin 3, v i * Z i 0 * Z j 0 * v j := fun i ↦ by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
          simp [Matrix.mul_apply, Matrix.transpose_apply, mul_assoc]
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simp_rw [h1, Fin.sum_univ_three]
        ring
      rw [show (X - ex2_Ylo) * ex2B * ((X - ex2_Ylo) * ex2B)ᵀ = Z * Zᵀ from rfl, hsq]
      exact sq_nonneg _
  have hpsd : (-(Aclᵀ * (X - ex2_Ylo) + (X - ex2_Ylo) * Acl)).PosSemidef := by
    rw [hlyap]
    exact ex2_Rlo_posDef.posSemidef.add hZZ
  exact hAcl_hurw.posSemidef_of_lyapunov_nonpos hdiffSymm hpsd

private lemma abs_quadForm_le_rowAbsSum {M : Matrix (Fin 3) (Fin 3) ℝ} (hSymm : M.IsSymm)
    {R : ℝ} (hR : ∀ i : Fin 3, ∑ j : Fin 3, |M i j| ≤ R) (v : Fin 3 → ℝ) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ R * (v ⬝ᵥ v) := by
  have hsub : v ⬝ᵥ (M *ᵥ v) = ∑ i : Fin 3, ∑ j : Fin 3, v i * M i j * v j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsub]
  calc |∑ i : Fin 3, ∑ j : Fin 3, v i * M i j * v j|
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |v i * M i j * v j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |M i j| * ((v i ^ 2 + v j ^ 2) / 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have h2 : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
          have : 0 ≤ (|v i| - |v j|) ^ 2 := sq_nonneg _
          have hsq : |v i| ^ 2 = v i ^ 2 ∧ |v j| ^ 2 = v j ^ 2 := ⟨sq_abs _, sq_abs _⟩
          nlinarith [hsq.1, hsq.2]
        calc |v i| * |M i j| * |v j| = |M i j| * (|v i| * |v j|) := by ring
          _ ≤ |M i j| * ((v i ^ 2 + v j ^ 2) / 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = (∑ i : Fin 3, (∑ j : Fin 3, |M i j|) * (v i ^ 2 / 2)) +
          (∑ j : Fin 3, (∑ i : Fin 3, |M j i|) * (v j ^ 2 / 2)) := by
        simp only [add_div, mul_add, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_mul]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hM : M i j = M j i := by
            have := congr_fun (congr_fun hSymm.eq j) i
            simpa [Matrix.transpose_apply] using this
          rw [hM]
    _ ≤ (∑ i : Fin 3, R * (v i ^ 2 / 2)) + (∑ j : Fin 3, R * (v j ^ 2 / 2)) := by
        refine add_le_add
          (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hR i) (by positivity))
          (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hR j) (by positivity))
    _ = R * (v ⬝ᵥ v) := by
        simp only [div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul, dotProduct, sq]
        ring

private lemma abs_symm_entry_le_of_quadForm_le {M : Matrix (Fin 3) (Fin 3) ℝ} (hSymm : M.IsSymm)
    {c : ℝ} (hc : ∀ v : Fin 3 → ℝ, |v ⬝ᵥ (M *ᵥ v)| ≤ c * (v ⬝ᵥ v)) (i j : Fin 3) :
    |M i j| ≤ c := by
  by_cases hij : i = j
  · subst hij
    have h := hc (Pi.single i 1)
    have hq : (Pi.single i (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single i 1) = M i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hv : (Pi.single i (1 : ℝ)) ⬝ᵥ Pi.single i 1 = 1 := by
      simp [dotProduct, Pi.single_apply]
    rw [hq, hv, mul_one] at h
    exact h
  · let vp : Fin 3 → ℝ := Pi.single i 1 + Pi.single j 1
    let vm : Fin 3 → ℝ := Pi.single i 1 - Pi.single j 1
    have hp := hc vp
    have hm := hc vm
    have hMji : M j i = M i j := by
      have := congr_fun (congr_fun hSymm.eq i) j
      simpa [Matrix.transpose_apply] using this
    have hqp : vp ⬝ᵥ (M *ᵥ vp) = M i i + 2 * M i j + M j j := by
      simp only [vp, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm] <;> ring
    have hqm : vm ⬝ᵥ (M *ᵥ vm) = M i i - 2 * M i j + M j j := by
      simp only [vm, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm] <;> ring
    have hvp : vp ⬝ᵥ vp = 2 := by
      simp only [vp, dotProduct, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
    have hvm : vm ⬝ᵥ vm = 2 := by
      simp only [vm, dotProduct, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
    rw [hqp, hvp] at hp
    rw [hqm, hvm] at hm
    have h4 : |4 * M i j| ≤ 4 * c := by
      have hre : 4 * M i j = (M i i + 2 * M i j + M j j) - (M i i - 2 * M i j + M j j) := by ring
      rw [hre]
      exact (abs_sub _ _).trans (by linarith)
    have h4' : 4 * |M i j| ≤ 4 * c := by
      simpa [abs_mul] using h4
    linarith

theorem ex2_care_entry_abs_le (i j : Fin 3) :
    |example2CARESol i j - ex2Y0 i j| ≤ (1 : ℝ) / 10 ^ 17 := by
  have hXsymm : example2CARESol.IsSymm := example2CARESol_isContinuousARE.1
  have hMsymm : (example2CARESol - ex2Y0).IsSymm := hXsymm.sub ex2_Y0_isSymm
  have h1symm : (ex2Y0 - ex2_Ylo).IsSymm := ex2_Y0_isSymm.sub ex2_Ylo_isSymm
  have h2symm : (ex2_Yhi - ex2Y0).IsSymm := ex2_Yhi_isSymm.sub ex2_Y0_isSymm
  have hSY : (0 : ℝ) < (ex2SY : ℝ) := by exact_mod_cast (by decide : 0 < ex2SY)
  have hR1 : ∀ r : Fin 3, ∑ c : Fin 3, |(ex2Y0 - ex2_Ylo) r c| ≤ (1 : ℝ) / 10 ^ 17 := by
    intro r
    have hz : (|ex2Y0Z.entry r 0 - ex2YloZ.entry r 0| +
        |ex2Y0Z.entry r 1 - ex2YloZ.entry r 1| +
        |ex2Y0Z.entry r 2 - ex2YloZ.entry r 2|) * 10 ^ 17 ≤ ex2SY := by
      fin_cases r <;> decide
    have hsum : ∑ c : Fin 3, |(ex2Y0 - ex2_Ylo) r c| =
        ((|ex2Y0Z.entry r 0 - ex2YloZ.entry r 0| : ℝ) +
          |ex2Y0Z.entry r 1 - ex2YloZ.entry r 1| +
          |ex2Y0Z.entry r 2 - ex2YloZ.entry r 2|) / (ex2SY : ℝ) := by
      simp only [Matrix.sub_apply, ex2Y0, ex2_Ylo, Matrix.smul_apply, smul_eq_mul,
        mat3Z_toMatrix_apply, Fin.sum_univ_three, ← mul_sub, abs_mul, abs_inv, abs_of_pos hSY,
        ← Int.cast_sub, ← Int.cast_abs, div_eq_mul_inv]
      ring
    rw [hsum, div_le_div_iff₀ hSY (by norm_num)]
    have hzR : ((|ex2Y0Z.entry r 0 - ex2YloZ.entry r 0| : ℝ) +
        |ex2Y0Z.entry r 1 - ex2YloZ.entry r 1| +
        |ex2Y0Z.entry r 2 - ex2YloZ.entry r 2|) * 10 ^ 17 ≤ (ex2SY : ℝ) := by
      exact_mod_cast hz
    linarith
  have hR2 : ∀ r : Fin 3, ∑ c : Fin 3, |(ex2_Yhi - ex2Y0) r c| ≤ (1 : ℝ) / 10 ^ 17 := by
    intro r
    have hz : (|ex2YhiZ.entry r 0 - ex2Y0Z.entry r 0| +
        |ex2YhiZ.entry r 1 - ex2Y0Z.entry r 1| +
        |ex2YhiZ.entry r 2 - ex2Y0Z.entry r 2|) * 10 ^ 17 ≤ ex2SY := by
      fin_cases r <;> decide
    have hsum : ∑ c : Fin 3, |(ex2_Yhi - ex2Y0) r c| =
        ((|ex2YhiZ.entry r 0 - ex2Y0Z.entry r 0| : ℝ) +
          |ex2YhiZ.entry r 1 - ex2Y0Z.entry r 1| +
          |ex2YhiZ.entry r 2 - ex2Y0Z.entry r 2|) / (ex2SY : ℝ) := by
      simp only [Matrix.sub_apply, ex2_Yhi, ex2Y0, Matrix.smul_apply, smul_eq_mul,
        mat3Z_toMatrix_apply, Fin.sum_univ_three, ← mul_sub, abs_mul, abs_inv, abs_of_pos hSY,
        ← Int.cast_sub, ← Int.cast_abs, div_eq_mul_inv]
      ring
    rw [hsum, div_le_div_iff₀ hSY (by norm_num)]
    have hzR : ((|ex2YhiZ.entry r 0 - ex2Y0Z.entry r 0| : ℝ) +
        |ex2YhiZ.entry r 1 - ex2Y0Z.entry r 1| +
        |ex2YhiZ.entry r 2 - ex2Y0Z.entry r 2|) * 10 ^ 17 ≤ (ex2SY : ℝ) := by
      exact_mod_cast hz
    linarith
  refine abs_symm_entry_le_of_quadForm_le hMsymm (fun v ↦ ?_) i j
  have hlow0 : 0 ≤ v ⬝ᵥ ((example2CARESol - ex2_Ylo) *ᵥ v) := by
    simpa [star_trivial] using ex2_X_sub_Ylo_posSemidef.dotProduct_mulVec_nonneg v
  have hhi0 : 0 ≤ v ⬝ᵥ ((ex2_Yhi - example2CARESol) *ᵥ v) := by
    simpa [star_trivial] using ex2_Yhi_sub_X_posSemidef.dotProduct_mulVec_nonneg v
  have hsplit1 : v ⬝ᵥ ((example2CARESol - ex2_Ylo) *ᵥ v) =
      v ⬝ᵥ ((example2CARESol - ex2Y0) *ᵥ v) + v ⬝ᵥ ((ex2Y0 - ex2_Ylo) *ᵥ v) := by
    simp only [Matrix.sub_mulVec, dotProduct_sub]; ring
  have hsplit2 : v ⬝ᵥ ((ex2_Yhi - example2CARESol) *ᵥ v) =
      v ⬝ᵥ ((ex2_Yhi - ex2Y0) *ᵥ v) - v ⬝ᵥ ((example2CARESol - ex2Y0) *ᵥ v) := by
    simp only [Matrix.sub_mulVec, dotProduct_sub]; ring
  have hq1 := (abs_le.mp (abs_quadForm_le_rowAbsSum h1symm hR1 v)).2
  have hq2 := (abs_le.mp (abs_quadForm_le_rowAbsSum h2symm hR2 v)).2
  rw [abs_le]
  constructor <;> linarith

/-- Integer-scaled numerator vector representing the Example 2 LQR gain $K$. -/
@[expose] def ex2KZ : Fin 3 → Int
  | 0 => -ex2Y0Z.m20
  | 1 => -ex2Y0Z.m21
  | 2 => -ex2Y0Z.m22

theorem ex2_K_entry_abs_le (a : Fin 3) :
    |example2K 0 a - (ex2KZ a : ℝ) / (ex2SY : ℝ)| ≤ (1 : ℝ) / 10 ^ 17 := by
  have hKeq : example2K 0 a = -example2CARESol 2 a := by
    simp [example2K, Matrix.careGain_def, inv_one, ex2B, Matrix.mul_apply, Fin.sum_univ_three]
  have hYeq : (ex2KZ a : ℝ) / (ex2SY : ℝ) = -ex2Y0 2 a := by
    have hKz : ex2KZ a = -ex2Y0Z.entry 2 a := by fin_cases a <;> decide
    rw [hKz]
    simp [ex2Y0, mat3Z_toMatrix_apply, div_eq_mul_inv, mul_comm]
  rw [hKeq, hYeq, show -example2CARESol 2 a - -ex2Y0 2 a = -(example2CARESol 2 a - ex2Y0 2 a) by
    ring, abs_neg]
  exact ex2_care_entry_abs_le 2 a

/-! ### 3. Certified Subdivision Exponential Tables for `ex2A` (`D = 1/2`, `L = 4`, `N ≤ 4`) -/

private lemma ex2_A_eq : ex2A = (1 : ℝ) • ex2AZ.toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex2A, ex2_A_z_def, mat3Z_toMatrix_apply, mat3Z_entry_00, mat3Z_entry_01,
      mat3Z_entry_02, mat3Z_entry_10, mat3Z_entry_11, mat3Z_entry_12, mat3Z_entry_20,
      mat3Z_entry_21, mat3Z_entry_22]

private lemma ex2_A_rowSum (i : Fin 3) : ∑ j : Fin 3, |ex2A i j| ≤ (5 : ℝ) := by
  fin_cases i <;> · simp [ex2A, Fin.sum_univ_three]; norm_num

private lemma ex2_Az_rowSum (i : Fin 3) : ∑ j : Fin 3, |ex2AZ.toMatrix i j| ≤ (5 : ℝ) := by
  simpa [ex2_A_eq] using ex2_A_rowSum i

private lemma ex2_ss_E_last_eq :
    ex2SsE.getLast (by decide : ex2SsE ≠ []) = ex2E0Z := by decide

private lemma ex2_ss_J0_last_eq :
    ex2SsJ0.getLast (by decide : ex2SsJ0 ≠ []) = ex2J0Z := by decide

private lemma ex2_ss_J1_last_eq :
    ex2SsJ1.getLast (by decide : ex2SsJ1 ≠ []) = ex2J1Z := by decide

private lemma ex2_sum5_le : ∑ k ∈ Finset.range 28, (5 : ℝ) ^ k ≤ (10 ^ 19 : ℝ) := by
  exact_mod_cast (by decide : ∑ k ∈ Finset.range 28, (5 : ℕ) ^ k ≤ 10 ^ 19)

private lemma ex2_E0_err_tight (a b : Fin 3) :
    |NormedSpace.exp (((1 / 8 : ℝ)) • ex2A) a b -
        ex2E0Z.toMatrix a b / (ex2SQ : ℝ)| ≤ (2 : ℝ) / 10 ^ 21 := by
  have htail := exp_smul_entry_sub_sum_abs_le ex2A 5 (by norm_num) ex2_A_rowSum
    (t := (1 / 8 : ℝ)) (M := (1 / 8 : ℝ)) (by norm_num) le_rfl 28 (by norm_num) a b
  have hsum := mat3Z_taylorSum_sub_abs_le ex2_A_eq ex2PsA (by decide) ex2SQ 1 8
    (by decide) (by decide) 0 0 1 1 (by decide) ex2TsE ex2SsE (by decide)
    (by decide) (by decide) 28 (by decide) (1 / 8 : ℝ) (by norm_num) (by norm_num)
    5 (by norm_num) ex2_Az_rowSum a b
  have hlast : (ex2SsE.getLast (by decide : ex2SsE ≠ [])).toMatrix a b =
      ex2E0Z.toMatrix a b := by
    rw [ex2_ss_E_last_eq]
  rw [hlast] at hsum
  norm_num at htail
  have htail' : |NormedSpace.exp ((1 / 8 : ℝ) • ex2A) a b -
      ∑ k ∈ Finset.range 28, ((1 / 8 : ℝ) ^ k / (k.factorial : ℝ)) * (ex2A ^ k) a b| ≤
      (1 : ℝ) / 10 ^ 25 :=
    htail.trans (by norm_num)
  have hsum0 : |∑ k ∈ Finset.range 28, ((1 / 8 : ℝ) ^ k / (k.factorial : ℝ)) * (ex2A ^ k) a b -
      ex2E0Z.toMatrix a b / (ex2SQ : ℝ)| ≤
      (ex2SQ : ℝ)⁻¹ * ∑ k ∈ Finset.range 28, (5 : ℝ) ^ k := by
    rw [abs_sub_comm]
    simpa using hsum
  have hsum' : |∑ k ∈ Finset.range 28, ((1 / 8 : ℝ) ^ k / (k.factorial : ℝ)) * (ex2A ^ k) a b -
      ex2E0Z.toMatrix a b / (ex2SQ : ℝ)| ≤ (ex2SQ : ℝ)⁻¹ * (10 ^ 19 : ℝ) :=
    hsum0.trans (mul_le_mul_of_nonneg_left ex2_sum5_le (by norm_num [ex2_S_Q_eq]))
  have hre := abs_sub_le (NormedSpace.exp ((1 / 8 : ℝ) • ex2A) a b)
    (∑ k ∈ Finset.range 28, ((1 / 8 : ℝ) ^ k / (k.factorial : ℝ)) * (ex2A ^ k) a b)
    (ex2E0Z.toMatrix a b / (ex2SQ : ℝ))
  have hnum : (1 : ℝ) / 10 ^ 25 + (ex2SQ : ℝ)⁻¹ * (10 ^ 19 : ℝ) ≤ (2 : ℝ) / 10 ^ 21 := by
    norm_num [ex2_S_Q_eq]
  linarith

theorem ex2_E0_err (a b : Fin 3) :
    |NormedSpace.exp (((1 / 8 : ℝ)) • ex2A) a b -
        ex2E0Z.toMatrix a b / (ex2SQ : ℝ)| ≤ (1 : ℝ) / 10 ^ 19 :=
  (ex2_E0_err_tight a b).trans (by norm_num)

theorem ex2_J0_err (a b : Fin 3) :
    |subdivJ0 ex2A (1 / 8 : ℝ) a b - ex2J0Z.toMatrix a b / (ex2SQ : ℝ)| ≤
      (1 : ℝ) / 10 ^ 19 := by
  have htail := subdivJ0_sub_sum_abs_le ex2A 5 (by norm_num) ex2_A_rowSum
    (δ := (1 / 8 : ℝ)) (by norm_num) 28 (by norm_num) a b
  have hsum := mat3Z_taylorSum_sub_abs_le ex2_A_eq ex2PsA (by decide) ex2SQ 1 8
    (by decide) (by decide) 1 1 1 8 (by decide) ex2TsJ0 ex2SsJ0 (by decide)
    (by decide) (by decide) 28 (by decide) (1 / 8 : ℝ) (by norm_num) (by norm_num)
    5 (by norm_num) ex2_Az_rowSum a b
  have hlast : (ex2SsJ0.getLast (by decide : ex2SsJ0 ≠ [])).toMatrix a b =
      ex2J0Z.toMatrix a b := by
    rw [ex2_ss_J0_last_eq]
  rw [hlast] at hsum
  norm_num at htail
  have htail' : |subdivJ0 ex2A (1 / 8 : ℝ) a b -
      ∑ k ∈ Finset.range 28, ((1 / 8 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (ex2A ^ k) a b| ≤
      (1 : ℝ) / 10 ^ 25 :=
    htail.trans (by norm_num)
  have hsum0 : |∑ k ∈ Finset.range 28,
      ((1 / 8 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (ex2A ^ k) a b -
      ex2J0Z.toMatrix a b / (ex2SQ : ℝ)| ≤
      (ex2SQ : ℝ)⁻¹ * ∑ k ∈ Finset.range 28, (5 : ℝ) ^ k := by
    rw [abs_sub_comm]
    simpa using hsum
  have hsum' : |∑ k ∈ Finset.range 28,
      ((1 / 8 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (ex2A ^ k) a b -
      ex2J0Z.toMatrix a b / (ex2SQ : ℝ)| ≤ (ex2SQ : ℝ)⁻¹ * (10 ^ 19 : ℝ) :=
    hsum0.trans (mul_le_mul_of_nonneg_left ex2_sum5_le (by norm_num [ex2_S_Q_eq]))
  have hre := abs_sub_le (subdivJ0 ex2A (1 / 8 : ℝ) a b)
    (∑ k ∈ Finset.range 28, ((1 / 8 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (ex2A ^ k) a b)
    (ex2J0Z.toMatrix a b / (ex2SQ : ℝ))
  have hnum : (1 : ℝ) / 10 ^ 25 + (ex2SQ : ℝ)⁻¹ * (10 ^ 19 : ℝ) ≤ (1 : ℝ) / 10 ^ 19 := by
    norm_num [ex2_S_Q_eq]
  linarith

theorem ex2_J1_err (a b : Fin 3) :
    |subdivJ1 ex2A (1 / 8 : ℝ) a b - ex2J1Z.toMatrix a b / (ex2SQ : ℝ)| ≤
      (1 : ℝ) / 10 ^ 19 := by
  have htail := subdivJ1_sub_sum_abs_le ex2A 5 (by norm_num) ex2_A_rowSum
    (δ := (1 / 8 : ℝ)) (by norm_num) 28 (by norm_num) a b
  have hsum := mat3Z_taylorSum_sub_abs_le ex2_A_eq ex2PsA (by decide) ex2SQ 1 8
    (by decide) (by decide) 2 1 1 8 (by decide) ex2TsJ1 ex2SsJ1 (by decide)
    (by decide) (by decide) 28 (by decide) (1 / 8 : ℝ) (by norm_num) (by norm_num)
    5 (by norm_num) ex2_Az_rowSum a b
  have hlast : (ex2SsJ1.getLast (by decide : ex2SsJ1 ≠ [])).toMatrix a b =
      ex2J1Z.toMatrix a b := by
    rw [ex2_ss_J1_last_eq]
  rw [hlast] at hsum
  norm_num at htail
  have htail' : |subdivJ1 ex2A (1 / 8 : ℝ) a b -
      ∑ k ∈ Finset.range 28, ((1 / 8 : ℝ) ^ (k + 1) / ((k + 2).factorial : ℝ)) * (ex2A ^ k) a b| ≤
      (1 : ℝ) / 10 ^ 25 :=
    htail.trans (by norm_num)
  have hsum0 : |∑ k ∈ Finset.range 28,
      ((1 / 8 : ℝ) ^ (k + 1) / ((k + 2).factorial : ℝ)) * (ex2A ^ k) a b -
      ex2J1Z.toMatrix a b / (ex2SQ : ℝ)| ≤
      (ex2SQ : ℝ)⁻¹ * ∑ k ∈ Finset.range 28, (5 : ℝ) ^ k := by
    rw [abs_sub_comm]
    simpa using hsum
  have hsum' : |∑ k ∈ Finset.range 28,
      ((1 / 8 : ℝ) ^ (k + 1) / ((k + 2).factorial : ℝ)) * (ex2A ^ k) a b -
      ex2J1Z.toMatrix a b / (ex2SQ : ℝ)| ≤ (ex2SQ : ℝ)⁻¹ * (10 ^ 19 : ℝ) :=
    hsum0.trans (mul_le_mul_of_nonneg_left ex2_sum5_le (by norm_num [ex2_S_Q_eq]))
  have hre := abs_sub_le (subdivJ1 ex2A (1 / 8 : ℝ) a b)
    (∑ k ∈ Finset.range 28, ((1 / 8 : ℝ) ^ (k + 1) / ((k + 2).factorial : ℝ)) * (ex2A ^ k) a b)
    (ex2J1Z.toMatrix a b / (ex2SQ : ℝ))
  have hnum : (1 : ℝ) / 10 ^ 25 + (ex2SQ : ℝ)⁻¹ * (10 ^ 19 : ℝ) ≤ (1 : ℝ) / 10 ^ 19 := by
    norm_num [ex2_S_Q_eq]
  linarith

private lemma ex2_qs_err_range (m kmax : ℕ) (hm : m ≤ kmax) (hk12 : kmax ≤ 12) (a b : Fin 3) :
    |((NormedSpace.exp ((1 / 8 : ℝ) • ex2A) ^ m) a b) -
        ((ex2Qs.getD m Mat3Z.zero).toMatrix a b / (ex2SQ : ℝ))| ≤
      (3 * 22 * ((2 : ℝ) / 10 ^ 21) + (ex2SQ : ℝ)⁻¹) *
        ∑ r ∈ Finset.range kmax, (3 / 2 : ℝ) ^ r := by
  have hm_len : m < ex2Qs.length := by
    have : m < 13 := by omega
    simpa [ex2_qs_length] using this
  have hμ : ∀ i : Fin 3, ∑ j : Fin 3, |NormedSpace.exp ((1 / 8 : ℝ) • ex2A) i j| ≤
      (3 / 2 : ℝ) := by
    intro i
    have h1 : ∀ j : Fin 3, |NormedSpace.exp ((1 / 8 : ℝ) • ex2A) i j| ≤
        |ex2E0Z.toMatrix i j / (ex2SQ : ℝ)| + (1 : ℝ) / 10 ^ 19 := by
      intro j
      have htri := abs_sub_le (NormedSpace.exp ((1 / 8 : ℝ) • ex2A) i j)
        (ex2E0Z.toMatrix i j / (ex2SQ : ℝ)) 0
      simp only [sub_zero] at htri
      linarith [ex2_E0_err i j]
    have hsum_z : ∀ r : Fin 3, ∑ c : Fin 3, |ex2E0Z.toMatrix r c / (ex2SQ : ℝ)| ≤
        (143 / 100 : ℝ) := by
      intro r
      have hz : |ex2E0Z.entry r 0| + |ex2E0Z.entry r 1| + |ex2E0Z.entry r 2| ≤
          143 * (10 ^ 38 : Int) := by
        fin_cases r <;> decide
      have hzR : ∑ c : Fin 3, |ex2E0Z.toMatrix r c / (ex2SQ : ℝ)| =
          ((|ex2E0Z.entry r 0| : ℝ) + (|ex2E0Z.entry r 1| : ℝ) +
            (|ex2E0Z.entry r 2| : ℝ)) / (ex2SQ : ℝ) := by
        simp only [Fin.sum_univ_three, mat3Z_toMatrix_apply, abs_div,
          abs_of_pos (by norm_num [ex2_S_Q_eq] : (0 : ℝ) < (ex2SQ : ℝ)), ← Int.cast_abs,
          ← add_div]
      rw [hzR]
      have hzR' : ((|ex2E0Z.entry r 0| : ℝ) + (|ex2E0Z.entry r 1| : ℝ) +
          (|ex2E0Z.entry r 2| : ℝ)) ≤ 143 * 10 ^ 38 := by exact_mod_cast hz
      linarith [show (143 * 10 ^ 38 : ℝ) / (ex2SQ : ℝ) = 143 / 100 by norm_num [ex2_S_Q_eq],
        div_le_div_of_nonneg_right hzR'
          (by norm_num [ex2_S_Q_eq] : (0 : ℝ) ≤ (ex2SQ : ℝ))]
    calc ∑ j : Fin 3, |NormedSpace.exp ((1 / 8 : ℝ) • ex2A) i j|
      _ ≤ ∑ j : Fin 3, (|ex2E0Z.toMatrix i j / (ex2SQ : ℝ)| + (1 : ℝ) / 10 ^ 19) :=
          Finset.sum_le_sum fun j _ ↦ h1 j
      _ = (∑ j : Fin 3, |ex2E0Z.toMatrix i j / (ex2SQ : ℝ)|) + 3 * ((1 : ℝ) / 10 ^ 19) := by
          simp [Finset.sum_add_distrib]
      _ ≤ 143 / 100 + 3 * ((1 : ℝ) / 10 ^ 19) := add_le_add (hsum_z i) le_rfl
      _ ≤ 3 / 2 := by norm_num
  have hB_Q : ∀ q ∈ ex2Qs, ∀ i j : Fin 3, |q.toMatrix i j / (ex2SQ : ℝ)| ≤ (22 : ℝ) := by
    intro q hq i j
    have hq_ij := allMat3ZAbsLe_spec (by decide : allMat3ZAbsLe ex2Qs (22 * ex2SQ) = true) hq i j
    rw [abs_div, abs_of_pos (by norm_num [ex2_S_Q_eq] : (0 : ℝ) < (ex2SQ : ℝ))]
    refine div_le_of_le_mul₀ (by norm_num [ex2_S_Q_eq]) (by norm_num) ?_
    rw [show q.toMatrix i j = (q.entry i j : ℝ) from rfl]
    exact_mod_cast hq_ij
  have hpow := approxPowList_sub_exp_abs_le (by decide : (0 : Int) < ex2SQ) ex2_E0_err_tight hμ
    (by norm_num) ex2Qs (by decide) hB_Q m hm_len a b
  have hgetD : ex2Qs.getD m Mat3Z.zero = ex2Qs.get ⟨m, hm_len⟩ := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_len]
  rw [hgetD]
  refine hpow.trans ?_
  have hgeom : ∑ r ∈ Finset.range m, (3 / 2 : ℝ) ^ r ≤
      ∑ r ∈ Finset.range kmax, (3 / 2 : ℝ) ^ r := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) ?_
    intro _ _ _; positivity
  have hpre : 0 ≤ 3 * 22 * ((2 : ℝ) / 10 ^ 21) + (ex2SQ : ℝ)⁻¹ := by norm_num [ex2_S_Q_eq]
  exact mul_le_mul_of_nonneg_left hgeom hpre

theorem ex2_qs_err (m : ℕ) (hm : m < 13) (a b : Fin 3) :
    |((NormedSpace.exp ((1 / 8 : ℝ) • ex2A) ^ m) a b) -
        ((ex2Qs.getD m Mat3Z.zero).toMatrix a b / (ex2SQ : ℝ))| ≤ (1 : ℝ) / 10 ^ 15 := by
  have hsum : ∑ r ∈ Finset.range 12, (3 / 2 : ℝ) ^ r ≤ 12 * (3 / 2 : ℝ) ^ 11 := by
    have h := Finset.sum_le_card_nsmul (Finset.range 12) (fun r ↦ (3 / 2 : ℝ) ^ r)
      ((3 / 2 : ℝ) ^ 11)
      fun k hk ↦ pow_le_pow_right₀ (by norm_num) (by rw [Finset.mem_range] at hk; omega)
    simpa [Finset.card_range, nsmul_eq_mul] using h
  refine (ex2_qs_err_range m 12 (by omega) le_rfl a b).trans ?_
  have h1 := mul_le_mul_of_nonneg_left hsum
    (by norm_num [ex2_S_Q_eq] : 0 ≤ 3 * 22 * ((2 : ℝ) / 10 ^ 21) + (ex2SQ : ℝ)⁻¹)
  refine h1.trans ?_
  norm_num [ex2_S_Q_eq]

theorem ex2_qs_err_N2 (m : ℕ) (hm : m < 5) (a b : Fin 3) :
    |((NormedSpace.exp ((1 / 8 : ℝ) • ex2A) ^ m) a b) -
        ((ex2Qs.getD m Mat3Z.zero).toMatrix a b / (ex2SQ : ℝ))| ≤ (1 : ℝ) / 10 ^ 16 := by
  have hsum : ∑ r ∈ Finset.range 4, (3 / 2 : ℝ) ^ r ≤ 4 * (3 / 2 : ℝ) ^ 3 := by
    have h := Finset.sum_le_card_nsmul (Finset.range 4) (fun r ↦ (3 / 2 : ℝ) ^ r)
      ((3 / 2 : ℝ) ^ 3)
      fun k hk ↦ pow_le_pow_right₀ (by norm_num) (by rw [Finset.mem_range] at hk; omega)
    simpa [Finset.card_range, nsmul_eq_mul] using h
  refine (ex2_qs_err_range m 4 (by omega) (by decide) a b).trans ?_
  have h1 := mul_le_mul_of_nonneg_left hsum
    (by norm_num [ex2_S_Q_eq] : 0 ≤ 3 * 22 * ((2 : ℝ) / 10 ^ 21) + (ex2SQ : ℝ)⁻¹)
  refine h1.trans ?_
  norm_num [ex2_S_Q_eq]

/-! ### 4. Certified `N = 2` Dynamic Controller Bounds (`K₁`, `K₂`, `H`, `Ã_d`, `B̃_d`) -/

private lemma meshStep_def (D : ℝ) (N : ℕ) : meshStep D N = D / ((N : ℝ) - 1) := rfl

private lemma matrixEd_apply_eq (D : ℝ) (N : ℕ) (i j : Fin N) :
    matrixEd D N i j = (D / ((N : ℝ) - 1) / 6) *
      if i.val = j.val then if i.val = 0 ∨ i.val + 1 = N then 2 else 4
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 := rfl

private lemma matrixAd_apply_eq (N : ℕ) (i j : Fin N) :
    matrixAd N i j = (1 / 2 : ℝ) *
      if (i.val = 0 ∧ j.val = 0) ∨ (i.val + 1 = N ∧ j.val + 1 = N) ∨ i.val = j.val + 1
      then -1 else if j.val = i.val + 1 then 1 else 0 := rfl

private lemma matrixBd_apply_eq (N : ℕ) (i : Fin N) (j : Fin 1) :
    matrixBd N i j = if i.val + 1 = N then 1 else 0 := rfl

private lemma tildeAd_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) (N : ℕ) :
    tildeAd A B K D N = (matrixEd D N)⁻¹ * (matrixAd N + matrixBd N * gainK1 A B K D N) := rfl

private lemma tildeBd_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) (N : ℕ) :
    tildeBd A B K D N = (matrixEd D N)⁻¹ * (matrixBd N * gainK2 A K D) := rfl

private lemma ex2_N2_step : meshStep ex2D 2 / (ex2L : ℝ) = (1 / 8 : ℝ) := by
  norm_num [meshStep_def, ex2D, ex2_L_eq]


private lemma ex2_K1_N2_num_eq (j : Fin 2) :
    evalGainK1Num ex2KZ ex2BZ 2 ex2L ex2Qs ex2J0Z ex2J1Z j =
      if j = 0 then ex2K1N2Num0 else ex2K1N2Num1 := by
  fin_cases j <;> decide

private lemma ex2_K2_N2_num_eq (b : Fin 3) :
    evalGainK2Num ex2KZ (ex2Qs.getD 4 Mat3Z.zero) b =
      match b with | 0 => ex2K2N2Num0 | 1 => ex2K2N2Num1 | 2 => ex2K2N2Num2 := by
  fin_cases b <;> decide

theorem ex2_K_abs_le_17 (a : Fin 3) : |example2K 0 a| ≤ (17 : ℝ) := by
  have h1 := ex2_K_entry_abs_le a
  have h2 : |(ex2KZ a : ℝ) / (ex2SY : ℝ)| ≤ (169 / 10 : ℝ) := by
    have hz : |ex2KZ a| * 10 ≤ 169 * ex2SY := by fin_cases a <;> decide
    rw [abs_div, abs_of_pos (by norm_num [ex2_S_Y_eq] : (0 : ℝ) < (ex2SY : ℝ))]
    have hzR : (|ex2KZ a| : ℝ) * 10 ≤ 169 * (ex2SY : ℝ) := by exact_mod_cast hz
    rw [div_le_iff₀ (by norm_num [ex2_S_Y_eq] : (0 : ℝ) < (ex2SY : ℝ))]
    linarith
  have htri := abs_sub_le (example2K 0 a) ((ex2KZ a : ℝ) / (ex2SY : ℝ)) 0
  simp only [sub_zero] at htri
  linarith

theorem ex2_N2_gainK1_ref_abs_le (j : Fin 2) :
    |gainK1 ex2A ex2B example2K ex2D 2 0 j -
        ((if j = 0 then ex2K1N2Num0 else ex2K1N2Num1 : ℝ) /
          ((ex2SY : ℝ) * (1 : Int) * (ex2SQ : ℝ) * (ex2SQ : ℝ) * (ex2L : ℝ)))| ≤
      (1 : ℝ) / 500000 := by
  have hB : ∀ b : Fin 3, ex2B b 0 = (ex2BZ b : ℝ) / (1 : Int) := by
    intro b; fin_cases b <;> simp [ex2B, ex2_B_z_0, ex2_B_z_1, ex2_B_z_2]
  have hMB : ∀ b : Fin 3, |ex2B b 0| ≤ (1 : ℝ) := by
    intro b; fin_cases b <;> simp [ex2B]
  have hQB : ∀ m < (2 - 1) * ex2L, ∀ a c : Fin 3,
      |(ex2Qs.getD m Mat3Z.zero).toMatrix a c / (ex2SQ : ℝ)| ≤ (22 : ℝ) := by
    intro m hm a c
    have hq_all : ∀ q ∈ ex2Qs, ∀ x y : Fin 3, |q.entry x y| ≤ 22 * ex2SQ :=
      fun q hq ↦ allMat3ZAbsLe_spec (by decide : allMat3ZAbsLe ex2Qs (22 * ex2SQ) = true) hq
    have hz : |(ex2Qs.getD m Mat3Z.zero).entry a c| ≤ 22 * ex2SQ := by
      have hm_len : m < ex2Qs.length := by
        rw [ex2_L_eq] at hm
        rw [ex2_qs_length]
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_len, Option.getD_some]
      exact hq_all _ (List.get_mem _ _) a c
    rw [abs_div, abs_of_pos (by norm_num [ex2_S_Q_eq] : (0 : ℝ) < (ex2SQ : ℝ))]
    refine div_le_of_le_mul₀ (by norm_num [ex2_S_Q_eq]) (by norm_num) ?_
    rw [show (ex2Qs.getD m Mat3Z.zero).toMatrix a c =
      ((ex2Qs.getD m Mat3Z.zero).entry a c : ℝ) from rfl]
    exact_mod_cast hz
  have hJ0B : ∀ c b : Fin 3, |subdivJ0 ex2A (1 / 8 : ℝ) c b| ≤ (1 : ℝ) := by
    intro c b
    have hz : |ex2J0Z.entry c b| * 10 ≤ 2 * ex2SQ := by fin_cases c <;> fin_cases b <;> decide
    have hzR : |ex2J0Z.toMatrix c b / (ex2SQ : ℝ)| ≤ (1 / 5 : ℝ) := by
      rw [abs_div, abs_of_pos (by norm_num [ex2_S_Q_eq] : (0 : ℝ) < (ex2SQ : ℝ))]
      rw [div_le_iff₀ (by norm_num [ex2_S_Q_eq] : (0 : ℝ) < (ex2SQ : ℝ))]
      have hcz : |(ex2J0Z.entry c b : ℝ)| * 10 ≤ 2 * (ex2SQ : ℝ) := by exact_mod_cast hz
      rw [mat3Z_toMatrix_apply]
      linarith
    have htri := abs_sub_le (subdivJ0 ex2A (1 / 8 : ℝ) c b)
      (ex2J0Z.toMatrix c b / (ex2SQ : ℝ)) 0
    simp only [sub_zero] at htri
    linarith [ex2_J0_err c b]
  have hJ1B : ∀ c b : Fin 3, |subdivJ1 ex2A (1 / 8 : ℝ) c b| ≤ (1 : ℝ) := by
    intro c b
    have hz : |ex2J1Z.entry c b| * 10 ≤ 2 * ex2SQ := by fin_cases c <;> fin_cases b <;> decide
    have hzR : |ex2J1Z.toMatrix c b / (ex2SQ : ℝ)| ≤ (1 / 5 : ℝ) := by
      rw [abs_div, abs_of_pos (by norm_num [ex2_S_Q_eq] : (0 : ℝ) < (ex2SQ : ℝ))]
      rw [div_le_iff₀ (by norm_num [ex2_S_Q_eq] : (0 : ℝ) < (ex2SQ : ℝ))]
      have hcz : |(ex2J1Z.entry c b : ℝ)| * 10 ≤ 2 * (ex2SQ : ℝ) := by exact_mod_cast hz
      rw [mat3Z_toMatrix_apply]
      linarith
    have htri := abs_sub_le (subdivJ1 ex2A (1 / 8 : ℝ) c b)
      (ex2J1Z.toMatrix c b / (ex2SQ : ℝ)) 0
    simp only [sub_zero] at htri
    linarith [ex2_J1_err c b]
  have hJ0zB : ∀ c b : Fin 3, |ex2J0Z.toMatrix c b / (ex2SQ : ℝ)| ≤ (1 : ℝ) := by
    intro c b
    have hz : |ex2J0Z.entry c b| ≤ ex2SQ := by fin_cases c <;> fin_cases b <;> decide
    rw [abs_div, abs_of_pos (by norm_num [ex2_S_Q_eq] : (0 : ℝ) < (ex2SQ : ℝ))]
    refine div_le_of_le_mul₀ (by norm_num [ex2_S_Q_eq]) (by norm_num) ?_
    rw [show ex2J0Z.toMatrix c b = (ex2J0Z.entry c b : ℝ) from rfl]
    exact_mod_cast hz
  have hJ1zB : ∀ c b : Fin 3, |ex2J1Z.toMatrix c b / (ex2SQ : ℝ)| ≤ (1 : ℝ) := by
    intro c b
    have hz : |ex2J1Z.entry c b| ≤ ex2SQ := by fin_cases c <;> fin_cases b <;> decide
    rw [abs_div, abs_of_pos (by norm_num [ex2_S_Q_eq] : (0 : ℝ) < (ex2SQ : ℝ))]
    refine div_le_of_le_mul₀ (by norm_num [ex2_S_Q_eq]) (by norm_num) ?_
    rw [show ex2J1Z.toMatrix c b = (ex2J1Z.entry c b : ℝ) from rfl]
    exact_mod_cast hz
  have hK1 := evalGainK1_sub_abs_le (A := ex2A) (B := ex2B)
    (B_z := ex2BZ) (S_B := 1) (by decide) hB hMB
    (K := example2K) (K_z := ex2KZ) (S_K := ex2SY) (by decide)
    ex2_K_entry_abs_le ex2_K_abs_le_17
    (D := ex2D) (N := 2) (L := ex2L) (by norm_num [ex2D]) le_rfl (by decide)
    (Eδ := NormedSpace.exp ((1 / 8 : ℝ) • ex2A))
    (J0 := subdivJ0 ex2A (1 / 8 : ℝ)) (J1 := subdivJ1 ex2A (1 / 8 : ℝ))
    (by rw [ex2_N2_step]) (by rw [ex2_N2_step]) (by rw [ex2_N2_step])
    ex2Qs ex2J0Z ex2J1Z (S_Q := ex2SQ) (by decide)
    (ε_Q := (1 : ℝ) / 10 ^ 16) (ε_J := (1 : ℝ) / 10 ^ 19) (B_Q := 22) (M_J := 1)
    (fun m hm ↦ by
      have hm5 : m < 5 := by rw [ex2_L_eq] at hm; omega
      simpa [ex2_N2_step] using ex2_qs_err_N2 m hm5)
    hQB
    (by simpa [ex2_N2_step] using ex2_J0_err)
    (by simpa [ex2_N2_step] using ex2_J1_err)
    (by simpa [ex2_N2_step] using hJ0B)
    (by simpa [ex2_N2_step] using hJ1B)
    hJ0zB hJ1zB j
  rw [ex2_K1_N2_num_eq j] at hK1
  have hcast : ((if j = 0 then ex2K1N2Num0 else ex2K1N2Num1 : Int) : ℝ) =
      (if j = 0 then (ex2K1N2Num0 : ℝ) else (ex2K1N2Num1 : ℝ)) := by
    split_ifs <;> rfl
  rw [hcast] at hK1
  refine hK1.trans ?_
  norm_num [ex2_L_eq]

theorem ex2_N2_gainK2_ref_abs_le (b : Fin 3) :
    |gainK2 ex2A example2K ex2D 0 b -
        ((match b with | 0 => ex2K2N2Num0 | 1 => ex2K2N2Num1 | 2 => ex2K2N2Num2 : Int) :
          ℝ) / ((ex2SY : ℝ) * (ex2SQ : ℝ))| ≤ (1 : ℝ) / 500000 := by
  have hQM : ∀ a c : Fin 3,
      |(NormedSpace.exp ((1 / 8 : ℝ) • ex2A) ^ ((2 - 1) * ex2L)) a c -
        (ex2Qs.getD 4 Mat3Z.zero).toMatrix a c / (ex2SQ : ℝ)| ≤ (1 : ℝ) / 10 ^ 16 :=
    fun a c ↦ ex2_qs_err_N2 4 (by omega) a c
  have hQMB : ∀ a c : Fin 3,
      |(ex2Qs.getD 4 Mat3Z.zero).toMatrix a c / (ex2SQ : ℝ)| ≤ (22 : ℝ) := by
    intro a c
    have hz : |(ex2Qs.getD 4 Mat3Z.zero).entry a c| ≤ 22 * ex2SQ := by
      fin_cases a <;> fin_cases c <;> decide
    rw [abs_div, abs_of_pos (by norm_num [ex2_S_Q_eq] : (0 : ℝ) < (ex2SQ : ℝ))]
    refine div_le_of_le_mul₀ (by norm_num [ex2_S_Q_eq]) (by norm_num) ?_
    rw [show (ex2Qs.getD 4 Mat3Z.zero).toMatrix a c =
      ((ex2Qs.getD 4 Mat3Z.zero).entry a c : ℝ) from rfl]
    exact_mod_cast hz
  have hK2 := evalGainK2_sub_abs_le (A := ex2A)
    (K := example2K) (K_z := ex2KZ) (S_K := ex2SY) (by decide)
    ex2_K_entry_abs_le ex2_K_abs_le_17
    (D := ex2D) (N := 2) (L := ex2L) le_rfl (by decide)
    (Eδ := NormedSpace.exp ((1 / 8 : ℝ) • ex2A)) (by rw [ex2_N2_step])
    (ex2Qs.getD 4 Mat3Z.zero) (S_Q := ex2SQ) (by decide)
    hQM hQMB b
  rw [ex2_K2_N2_num_eq b] at hK2
  exact hK2.trans (by norm_num)

theorem ex2_N2_gainK1_reported_abs_lt :
    |gainK1 ex2A ex2B example2K ex2D 2 0 0 - (-2.4026 : ℝ)| < 1 / 10000 ∧
    |gainK1 ex2A ex2B example2K ex2D 2 0 1 - (-1.6969 : ℝ)| < 1 / 10000 := by
  constructor
  · have h0 := ex2_N2_gainK1_ref_abs_le 0
    simp only [↓reduceIte] at h0
    have hnum : |((ex2K1N2Num0 : ℝ) /
        ((ex2SY : ℝ) * (1 : Int) * (ex2SQ : ℝ) * (ex2SQ : ℝ) * (ex2L : ℝ))) -
        (-2.4026 : ℝ)| < 1 / 20000 := by
      norm_num [ex2_K1_N2_num0_eq, ex2_S_Y_eq, ex2_S_Q_eq, ex2_L_eq]
    have htri := abs_sub_le (gainK1 ex2A ex2B example2K ex2D 2 0 0)
      ((ex2K1N2Num0 : ℝ) /
        ((ex2SY : ℝ) * (1 : Int) * (ex2SQ : ℝ) * (ex2SQ : ℝ) * (ex2L : ℝ))) (-2.4026 : ℝ)
    linarith
  · have h1 := ex2_N2_gainK1_ref_abs_le 1
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at h1
    have hnum : |((ex2K1N2Num1 : ℝ) /
        ((ex2SY : ℝ) * (1 : Int) * (ex2SQ : ℝ) * (ex2SQ : ℝ) * (ex2L : ℝ))) -
        (-1.6969 : ℝ)| < 1 / 20000 := by
      norm_num [ex2_K1_N2_num1_eq, ex2_S_Y_eq, ex2_S_Q_eq, ex2_L_eq]
    have htri := abs_sub_le (gainK1 ex2A ex2B example2K ex2D 2 0 1)
      ((ex2K1N2Num1 : ℝ) /
        ((ex2SY : ℝ) * (1 : Int) * (ex2SQ : ℝ) * (ex2SQ : ℝ) * (ex2L : ℝ))) (-1.6969 : ℝ)
    linarith

theorem ex2_N2_gainK2_reported_abs_lt :
    |gainK2 ex2A example2K ex2D 0 0 - (-47.0112 : ℝ)| < 1 / 10000 ∧
    |gainK2 ex2A example2K ex2D 0 1 - (-3.1933 : ℝ)| < 1 / 10000 ∧
    |gainK2 ex2A example2K ex2D 0 2 - (-13.2171 : ℝ)| < 1 / 10000 := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 := ex2_N2_gainK2_ref_abs_le 0
    have hnum : |(ex2K2N2Num0 : ℝ) / ((ex2SY : ℝ) * (ex2SQ : ℝ)) - (-47.0112 : ℝ)| <
        1 / 20000 := by norm_num [ex2_K2_N2_num0_eq, ex2_S_Y_eq, ex2_S_Q_eq]
    have htri := abs_sub_le (gainK2 ex2A example2K ex2D 0 0)
      ((ex2K2N2Num0 : ℝ) / ((ex2SY : ℝ) * (ex2SQ : ℝ))) (-47.0112 : ℝ)
    linarith
  · have h1 := ex2_N2_gainK2_ref_abs_le 1
    have hnum : |(ex2K2N2Num1 : ℝ) / ((ex2SY : ℝ) * (ex2SQ : ℝ)) - (-3.1933 : ℝ)| <
        1 / 20000 := by norm_num [ex2_K2_N2_num1_eq, ex2_S_Y_eq, ex2_S_Q_eq]
    have htri := abs_sub_le (gainK2 ex2A example2K ex2D 0 1)
      ((ex2K2N2Num1 : ℝ) / ((ex2SY : ℝ) * (ex2SQ : ℝ))) (-3.1933 : ℝ)
    linarith
  · have h2 := ex2_N2_gainK2_ref_abs_le 2
    have hnum : |(ex2K2N2Num2 : ℝ) / ((ex2SY : ℝ) * (ex2SQ : ℝ)) - (-13.2171 : ℝ)| <
        1 / 20000 := by norm_num [ex2_K2_N2_num2_eq, ex2_S_Y_eq, ex2_S_Q_eq]
    have htri := abs_sub_le (gainK2 ex2A example2K ex2D 0 2)
      ((ex2K2N2Num2 : ℝ) / ((ex2SY : ℝ) * (ex2SQ : ℝ))) (-13.2171 : ℝ)
    linarith

private lemma ex2_N2_ed_inv_eq :
    (matrixEd ex2D 2)⁻¹ = Matrix.of ![![8, -4], ![-4, 8]] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [matrixEd_apply_eq, ex2D, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num

theorem ex2_N2_tildeAd_reported_abs_lt (i j : Fin 2) :
    |tildeAd ex2A ex2B example2K ex2D 2 i j -
        (Matrix.of ![![7.6103, 12.7876], ![-21.2206, -19.5753]] :
          Matrix (Fin 2) (Fin 2) ℝ) i j| < 1 / 10000 := by
  have hk0 := abs_le.mp (ex2_N2_gainK1_ref_abs_le 0)
  have hk1 := abs_le.mp (ex2_N2_gainK1_ref_abs_le 1)
  simp only [↓reduceIte, Fin.isValue, Fin.reduceEq] at hk0 hk1
  fin_cases i <;> fin_cases j <;>
    · simp only [tildeAd_def, ex2_N2_ed_inv_eq, Matrix.mul_apply, Matrix.add_apply,
        matrixAd_apply_eq, matrixBd_apply_eq, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one]
      norm_num [ex2_K1_N2_num0_eq, ex2_K1_N2_num1_eq, ex2_S_Y_eq, ex2_S_Q_eq, ex2_L_eq]
        at hk0 hk1 ⊢
      rw [abs_lt]
      constructor <;> linarith [hk0.1, hk0.2, hk1.1, hk1.2]

theorem ex2_N2_tildeBd_reported_abs_lt (i : Fin 2) (j : Fin 3) :
    |tildeBd ex2A ex2B example2K ex2D 2 i j -
        (Matrix.of ![![188.0448, 12.7732, 52.8685], ![-376.0896, -25.5463, -105.7369]] :
          Matrix (Fin 2) (Fin 3) ℝ) i j| < 1 / 10000 := by
  have hk := fun b ↦ abs_le.mp (ex2_N2_gainK2_ref_abs_le b)
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
  fin_cases i <;> fin_cases j <;>
    · simp only [tildeBd_def, ex2_N2_ed_inv_eq, Matrix.mul_apply, matrixBd_apply_eq,
        Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one]
      norm_num [ex2_K2_N2_num0_eq, ex2_K2_N2_num1_eq, ex2_K2_N2_num2_eq, ex2_S_Y_eq, ex2_S_Q_eq]
        at h0 h1 h2 ⊢
      rw [abs_lt]
      constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

theorem ex2_dcGainInv_reported_abs_lt :
    |-((ex2C * (ex2A + ex2B * example2K)⁻¹ * ex2B) 0 0)⁻¹ - (5.6125 : ℝ)| < 1 / 10000 := by
  let M_cl := ex2A + ex2B * example2K
  let Q : Matrix (Fin 3) (Fin 3) ℝ := (ex2MinvS : ℝ)⁻¹ • ex2MinvZ.toMatrix
  have hdet : M_cl.det ≠ 0 := by
    intro h0
    have hchar : Polynomial.aeval (0 : ℂ) M_cl.charpoly = 0 := by
      have hm : (Polynomial.aeval (0 : ℂ) M_cl.charpoly) =
          (M_cl.map (algebraMap ℝ ℂ)).charpoly.eval 0 := by
        rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
      rw [hm, Matrix.eval_charpoly]
      have hsub : (Matrix.scalar (Fin 3) (0 : ℂ) - M_cl.map (algebraMap ℝ ℂ)) =
          -(M_cl.map (algebraMap ℝ ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
      have hmd : (M_cl.map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ M_cl.det :=
        (RingHom.map_det (algebraMap ℝ ℂ) M_cl).symm
      rw [hsub, Matrix.det_neg, hmd, h0]
      simp
    have hneg := Matrix.isHurwitzStable_iff.mp example2_closedLoop_isHurwitzStable (0 : ℂ) hchar
    simp at hneg
  have hQM : M_cl * M_cl⁻¹ = 1 := Matrix.mul_nonsing_inv M_cl hdet.isUnit
  have hdiff_id : (1 - Q * M_cl) * M_cl⁻¹ = M_cl⁻¹ - Q := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hQM, Matrix.mul_one]
  let R := 1 - Q * M_cl
  have hR_bound : ∀ i : Fin 3, ∑ k : Fin 3, |R i k| ≤ (1 : ℝ) / 10 ^ 7 := by
    intro i
    let M_ref : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c ↦
      ex2A r c + (if r = 2 then (ex2KZ c : ℝ) / (ex2SY : ℝ) else 0)
    have hMdiff : ∀ r c : Fin 3, |M_cl r c - M_ref r c| ≤ (1 : ℝ) / 10 ^ 17 := by
      intro r c
      fin_cases r
      · simp [M_cl, M_ref, ex2B, Matrix.vecMul, dotProduct]
      · simp [M_cl, M_ref, ex2B, Matrix.vecMul, dotProduct]
      · simpa [M_cl, M_ref, ex2B, Matrix.vecMul, dotProduct, Fin.sum_univ_one] using
          ex2_K_entry_abs_le c
    have hQrow : ∀ i : Fin 3, ∑ r : Fin 3, |Q i r| ≤ (5 : ℝ) := by
      intro r
      have hz : |ex2MinvZ.entry r 0| + |ex2MinvZ.entry r 1| + |ex2MinvZ.entry r 2| ≤
          5 * ex2MinvS := by fin_cases r <;> decide
      have hSpos : (0 : ℝ) < (ex2MinvS : ℝ) := by norm_num [ex2_Minv_S_eq]
      simp only [Q, Matrix.smul_apply, smul_eq_mul, mat3Z_toMatrix_apply,
        Fin.sum_univ_three, abs_mul, abs_inv, abs_of_pos hSpos, ← mul_add]
      have hzR : (|ex2MinvZ.entry r 0| : ℝ) + |ex2MinvZ.entry r 1| +
          |ex2MinvZ.entry r 2| ≤ 5 * (ex2MinvS : ℝ) := by exact_mod_cast hz
      rw [inv_mul_le_iff₀ hSpos]
      simpa [Int.cast_abs, mul_comm] using hzR
    have hRref : ∀ r c : Fin 3, |(1 - Q * M_ref) r c| ≤ (1 : ℝ) / 10 ^ 8 := by
      intro r c
      have hSpos : (0 : ℝ) < (ex2MinvS : ℝ) * (ex2SY : ℝ) := by
        exact_mod_cast (by decide : 0 < ex2MinvS * ex2SY)
      have hA : ∀ a b : Fin 3, ex2A a b = (ex2AZ.entry a b : ℝ) := by
        intro a b; fin_cases a <;> fin_cases b <;>
          simp [ex2A, ex2_A_z_def, mat3Z_entry_00, mat3Z_entry_01, mat3Z_entry_02,
            mat3Z_entry_10, mat3Z_entry_11, mat3Z_entry_12, mat3Z_entry_20, mat3Z_entry_21,
            mat3Z_entry_22]
      have hz : |(if r = c then ex2MinvS * ex2SY else 0) -
          ∑ k : Fin 3, ex2MinvZ.entry r k *
            (ex2AZ.entry k c * ex2SY + (if k = 2 then ex2KZ c else 0))| * 10 ^ 8 ≤
          ex2MinvS * ex2SY := by
        fin_cases r <;> fin_cases c <;> decide
      have hnum : (1 - Q * M_ref) r c =
          (((if r = c then ex2MinvS * ex2SY else 0) -
            ∑ k : Fin 3, ex2MinvZ.entry r k *
              (ex2AZ.entry k c * ex2SY + (if k = 2 then ex2KZ c else 0)) : Int) : ℝ) /
            ((ex2MinvS : ℝ) * (ex2SY : ℝ)) := by
        have hSY : (ex2SY : ℝ) ≠ 0 := by exact_mod_cast (by decide : ex2SY ≠ 0)
        have hMS : (ex2MinvS : ℝ) ≠ 0 := by exact_mod_cast (by decide : ex2MinvS ≠ 0)
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Q, M_ref,
          Matrix.smul_apply, smul_eq_mul, mat3Z_toMatrix_apply, Matrix.of_apply, hA,
          Fin.sum_univ_three]
        push_cast
        split_ifs <;> · field_simp; ring
      rw [hnum, abs_div, abs_of_pos hSpos, div_le_div_iff₀ hSpos (by norm_num)]
      have hzR : |(((if r = c then ex2MinvS * ex2SY else 0) -
          ∑ k : Fin 3, ex2MinvZ.entry r k *
            (ex2AZ.entry k c * ex2SY + (if k = 2 then ex2KZ c else 0)) : Int) : ℝ)| *
          10 ^ 8 ≤ (ex2MinvS : ℝ) * (ex2SY : ℝ) := by
        exact_mod_cast hz
      linarith
    calc ∑ k : Fin 3, |R i k|
      _ ≤ ∑ k : Fin 3, (|(1 - Q * M_ref) i k| + |(Q * (M_ref - M_cl)) i k|) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hrew : R i k = (1 - Q * M_ref) i k + (Q * (M_ref - M_cl)) i k := by
            simp only [R, Matrix.sub_apply, Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib]
            ring
          rw [hrew]
          exact abs_add_le _ _
      _ ≤ ∑ k : Fin 3, ((1 : ℝ) / 10 ^ 8 + 5 * ((1 : ℝ) / 10 ^ 17)) := by
          refine Finset.sum_le_sum fun k _ ↦ add_le_add (hRref i k) ?_
          calc |(Q * (M_ref - M_cl)) i k|
            _ = |∑ r : Fin 3, Q i r * (M_ref r k - M_cl r k)| := by simp [Matrix.mul_apply]
            _ ≤ ∑ r : Fin 3, |Q i r * (M_ref r k - M_cl r k)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ r : Fin 3, |Q i r| * ((1 : ℝ) / 10 ^ 17) := by
                refine Finset.sum_le_sum fun r _ ↦ ?_
                rw [abs_mul, abs_sub_comm]
                exact mul_le_mul_of_nonneg_left (hMdiff r k) (abs_nonneg _)
            _ = (∑ r : Fin 3, |Q i r|) * ((1 : ℝ) / 10 ^ 17) := (Finset.sum_mul _ _ _).symm
            _ ≤ 5 * ((1 : ℝ) / 10 ^ 17) :=
                mul_le_mul_of_nonneg_right (hQrow i) (by positivity)
      _ ≤ (1 : ℝ) / 10 ^ 7 := by norm_num
  have hQ_col2 : ∀ k : Fin 3, |Q k 2| ≤ (2 : ℝ) := by
    intro k
    have hz : |ex2MinvZ.entry k 2| ≤ 2 * ex2MinvS := by fin_cases k <;> decide
    have hSpos : (0 : ℝ) < (ex2MinvS : ℝ) := by norm_num [ex2_Minv_S_eq]
    simp only [Q, Matrix.smul_apply, smul_eq_mul, mat3Z_toMatrix_apply,
      abs_mul, abs_inv, abs_of_pos hSpos]
    rw [inv_mul_le_iff₀ hSpos]
    rw [mul_comm]
    exact_mod_cast hz
  let d : Fin 3 → ℝ := fun i ↦ M_cl⁻¹ i 2 - Q i 2
  obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |d i|) ⟨0, Finset.mem_univ 0⟩
  have hd_i0 : |d i0| ≤ (1 : ℝ) / 10 ^ 7 * (2 + |d i0|) := by
    have hdi : d i0 = ∑ k : Fin 3, R i0 k * (Q k 2 + d k) := by
      have hsub := congr_fun (congr_fun hdiff_id i0) 2
      simp only [Matrix.sub_apply, Matrix.mul_apply] at hsub
      rw [show d i0 = M_cl⁻¹ i0 2 - Q i0 2 from rfl, ← hsub]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [R, d, Matrix.sub_apply, Matrix.mul_apply]
    calc |d i0|
      _ = |∑ k : Fin 3, R i0 k * (Q k 2 + d k)| := congrArg abs hdi
      _ ≤ ∑ k : Fin 3, |R i0 k * (Q k 2 + d k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 3, |R i0 k| * (2 + |d i0|) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact (abs_add_le (Q k 2) (d k)).trans
            (add_le_add (hQ_col2 k) (hi0 k (Finset.mem_univ k)))
      _ = (∑ k : Fin 3, |R i0 k|) * (2 + |d i0|) := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 : ℝ) / 10 ^ 7 * (2 + |d i0|) :=
          mul_le_mul_of_nonneg_right (hR_bound i0) (by positivity)
  have hd0 : |M_cl⁻¹ 0 2 - Q 0 2| ≤ (1 : ℝ) / 10 ^ 6 := by
    have := hi0 0 (Finset.mem_univ 0)
    dsimp only [d] at this hd_i0 ⊢
    linarith
  have hQ02 : |Q 0 2 - (-0.17817416127495 : ℝ)| < (1 : ℝ) / 10 ^ 12 := by
    have hz02 : ex2MinvZ.entry 0 2 = -17817416127495 := by decide
    simp only [Q, Matrix.smul_apply, smul_eq_mul, mat3Z_toMatrix_apply, hz02]
    norm_num [ex2_Minv_S_eq]
  have hM02 : |M_cl⁻¹ 0 2 - (-0.17817416127495 : ℝ)| ≤ (2 : ℝ) / 10 ^ 6 := by
    have := abs_sub_le (M_cl⁻¹ 0 2) (Q 0 2) (-0.17817416127495 : ℝ)
    linarith
  have hM02_neg : M_cl⁻¹ 0 2 < -(1 / 6 : ℝ) := by
    linarith [(abs_le.mp hM02).2]
  have hCinvB : (ex2C * M_cl⁻¹ * ex2B) 0 0 = M_cl⁻¹ 0 2 := by
    simp [ex2C, ex2B, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  rw [show ex2A + ex2B * example2K = M_cl from rfl, hCinvB]
  have hM02_ne : M_cl⁻¹ 0 2 ≠ 0 := by linarith
  have hinv_diff : -((M_cl⁻¹ 0 2)⁻¹) - 5.6125 =
      (-1 - 5.6125 * M_cl⁻¹ 0 2) / (M_cl⁻¹ 0 2) := by
    field_simp
  rw [hinv_diff, abs_div, show |M_cl⁻¹ 0 2| = -(M_cl⁻¹ 0 2) from abs_of_neg (by linarith),
    div_lt_iff₀ (by linarith)]
  have hbounds := abs_le.mp hM02
  rw [abs_lt]
  constructor <;> nlinarith

end Papers.arxiv_2512_02579
