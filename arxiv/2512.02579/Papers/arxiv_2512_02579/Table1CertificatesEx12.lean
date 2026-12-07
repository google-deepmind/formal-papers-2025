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

public import Papers.arxiv_2512_02579.Example2CARE
import Papers.arxiv_2512_02579.Table1Checkers
import Papers.arxiv_2512_02579.Table1TablesEx1
import Papers.arxiv_2512_02579.Table1TablesEx2
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Certified Closed-Loop Table I LMI Feasibility for Examples 1 and 2

This module proves full closed-loop LMI feasibility
(`∃ P α, P.PosDef ∧ 0 < α ∧ (-matrixLambda A B K D N l P α).PosDef`)
for all six Table I benchmark configurations of Examples 1 (`N = 2, 3, 10`) and 2 (`N = 2, 3, 4`)
from Section V of Toledo-Zucco, Gouaisbaut, and Chapput (arXiv:2512.02579v1).
-/

public section

namespace Papers.arxiv_2512_02579

open Finset Matrix

/-! ### 1. Shared Certificate Verification Helpers -/

private theorem intMatGet_eq (M : List (List Int)) (i j : ℕ) :
    intMatGet M i j = (M.getD i []).getD j 0 := rfl

private theorem intVecGet_eq (v : List Int) (i : ℕ) :
    intVecGet v i = v.getD i 0 := rfl

private theorem allMat3ZAbsLe_eq (ms : List Mat3Z) (B : Int) :
    allMat3ZAbsLe ms B =
      ms.all fun M ↦
        decide (|M.m00| ≤ B) && decide (|M.m01| ≤ B) && decide (|M.m02| ≤ B) &&
        decide (|M.m10| ≤ B) && decide (|M.m11| ≤ B) && decide (|M.m12| ≤ B) &&
        decide (|M.m20| ≤ B) && decide (|M.m21| ≤ B) && decide (|M.m22| ≤ B) := rfl

private theorem mat3Z_entry_eq (M : Mat3Z) :
    M.entry = fun
      | 0, 0 => M.m00 | 0, 1 => M.m01 | 0, 2 => M.m02
      | 1, 0 => M.m10 | 1, 1 => M.m11 | 1, 2 => M.m12
      | 2, 0 => M.m20 | 2, 1 => M.m21 | 2, 2 => M.m22 := rfl

private theorem mat3Z_toMatrix_apply (M : Mat3Z) (i j : Fin 3) :
    M.toMatrix i j = (M.entry i j : ℝ) := rfl

private theorem barKOfGains_inl_inl {n N : ℕ} (l : ℕ)
    (K1 : Matrix (Fin 1) (Fin N) ℝ) (K2 : Matrix (Fin 1) (Fin n) ℝ)
    (r : Fin 1) (i : Fin n) :
    barKOfGains l K1 K2 r (Sum.inl (Sum.inl i)) = K2 r i := rfl

private theorem barKOfGains_inl_inr {n N : ℕ} (l : ℕ)
    (K1 : Matrix (Fin 1) (Fin N) ℝ) (K2 : Matrix (Fin 1) (Fin n) ℝ)
    (r : Fin 1) (j : Fin N) :
    barKOfGains l K1 K2 r (Sum.inl (Sum.inr j)) = K1 r j := rfl

private theorem barKOfGains_inr {n N : ℕ} (l : ℕ)
    (K1 : Matrix (Fin 1) (Fin N) ℝ) (K2 : Matrix (Fin 1) (Fin n) ℝ)
    (r : Fin 1) (k : Fin l) :
    barKOfGains l K1 K2 r (Sum.inr k) = 0 := rfl

private theorem meshStep_eq (D : ℝ) (N : ℕ) :
    meshStep D N = D / ((N : ℝ) - 1) := rfl

private lemma augPosDef_of_intGramAddDiag {n N l : ℕ}
    (LP P_z : List (List Int)) (S_P : Int) (hSP : 0 < S_P)
    (hLPlen : LP.length = n + N + l)
    (hLPcol : ∀ r ∈ LP, r.length = n + N + l)
    (hgram : isGramAddDiagRows 1 LP P_z = true) :
    ∃ P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ,
      P.PosDef ∧
      (∀ x y : AugIdx n N l,
        P x y = (intMatGet P_z (augIdxEquiv n N l x).val (augIdxEquiv n N l y).val : ℝ) /
          (S_P : ℝ)) := by
  let P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ :=
    Matrix.of fun x y ↦
      (intMatGet P_z (augIdxEquiv n N l x).val (augIdxEquiv n N l y).val : ℝ) / (S_P : ℝ)
  let P_idx : Matrix (Fin (n + N + l)) (Fin (n + N + l)) ℝ :=
    Matrix.of fun i j ↦ (intMatGet P_z i.val j.val : ℝ) / (S_P : ℝ)
  have hP_idx : P_idx.PosDef :=
    posDef_of_intGramAddDiag 1 S_P (by decide) hSP LP P_z hLPlen hLPcol hgram P_idx
      (fun _ _ ↦ rfl)
  refine ⟨P, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_, fun _ _ ↦ rfl⟩
  · ext x y
    simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply, star_trivial]
    have hsy := hP_idx.1.apply (augIdxEquiv n N l y) (augIdxEquiv n N l x)
    simpa [P_idx, star_trivial] using hsy.symm
  · let w : Fin (n + N + l) → ℝ := fun k ↦ v ((augIdxEquiv n N l).symm k)
    have hw : w ≠ 0 := by
      intro h0
      apply hv
      ext x
      have hkx := congr_fun h0 (augIdxEquiv n N l x)
      simpa [w] using hkx
    have hpos := hP_idx.dotProduct_mulVec_pos hw
    have heq : star v ⬝ᵥ (P *ᵥ v) = star w ⬝ᵥ (P_idx *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial]
      rw [← Equiv.sum_comp (augIdxEquiv n N l).symm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Equiv.sum_comp (augIdxEquiv n N l).symm]
      simp only [P, P_idx, Matrix.of_apply, Equiv.apply_symm_apply, w]
    rw [heq]
    exact hpos

private lemma abs_div_sub_div_le_of_intCheck {a b c d p q : Int}
    (hb : 0 < b) (hd : 0 < d) (hq : 0 < q)
    (h : decide (|a * d - c * b| * q ≤ p * (b * d)) = true) :
    |(a : ℝ) / (b : ℝ) - (c : ℝ) / (d : ℝ)| ≤ (p : ℝ) / (q : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [decide_eq_true_eq] at h
  have hR : |(a : ℝ) * (d : ℝ) - (c : ℝ) * (b : ℝ)| * (q : ℝ) ≤
      (p : ℝ) * ((b : ℝ) * (d : ℝ)) := by exact_mod_cast h
  have hsub : (a : ℝ) / (b : ℝ) - (c : ℝ) / (d : ℝ) =
      ((a : ℝ) * (d : ℝ) - (c : ℝ) * (b : ℝ)) / ((b : ℝ) * (d : ℝ)) := by
    field_simp
  rw [hsub, abs_div, abs_of_pos (mul_pos hbR hdR), div_le_div_iff₀ (mul_pos hbR hdR) hqR]
  exact hR

private def allIntMatAbsLe (M : List (List Int)) (B : Int) : Bool :=
  M.all fun row ↦ row.all fun x ↦ decide (|x| ≤ B)

private lemma allIntMatAbsLe_spec {M : List (List Int)} {B : Int}
    (h : allIntMatAbsLe M B = true) (hB : 0 ≤ B) (i j : ℕ) :
    |intMatGet M i j| ≤ B := by
  simp only [allIntMatAbsLe, List.all_eq_true, decide_eq_true_eq] at h
  rw [intMatGet_eq]
  dsimp only [List.getD]
  cases hrow : M[i]? with
  | none => simpa [hrow] using hB
  | some row =>
    have hrow' := h row (List.mem_of_getElem? hrow)
    cases hent : row[j]? with
    | none => simpa [hent] using hB
    | some v =>
      simpa [hent] using hrow' v (List.mem_of_getElem? hent)

private def isIntListAbsLe (v : List Int) (B : Int) : Bool :=
  v.all fun x ↦ decide (|x| ≤ B)

private lemma isIntListAbsLe_spec {v : List Int} {B : Int}
    (h : isIntListAbsLe v B = true) (hB : 0 ≤ B) (i : ℕ) :
    |intVecGet v i| ≤ B := by
  simp only [isIntListAbsLe, List.all_eq_true, decide_eq_true_eq] at h
  rw [intVecGet_eq]
  dsimp only [List.getD]
  cases hx : v[i]? with
  | none => simpa [hx] using hB
  | some x => simpa [hx] using h x (List.mem_of_getElem? hx)

private lemma matrixEdInv_col_abs_le {N : ℕ} (hN : 2 ≤ N)
    {D : ℝ} {Dnum Dden : Int} (hD : D = (Dnum : ℝ) / (Dden : ℝ)) (hDn : 0 < Dnum) (hDd : 0 < Dden)
    (Einv_z : List (List Int)) {S_E : Int} (hSE : 0 < S_E)
    (hEdinv : isEdInvInt N S_E Einv_z = true) (M_E_int : Int)
    (hchk : (List.range N).all (fun j ↦
      decide (6 * Int.ofNat (N - 1) * Dden * |intMatGet Einv_z j (N - 1)| ≤
        M_E_int * (Dnum * S_E))) = true)
    (j : Fin N) :
    |(matrixEd D N)⁻¹ j ⟨N - 1, by omega⟩| ≤ (M_E_int : ℝ) := by
  have hEd := inv_matrixEd_of_isEdInvInt hD hDn hDd hN hSE Einv_z hEdinv
  rw [hEd, Matrix.of_apply]
  have hDnR : (0 : ℝ) < (Dnum : ℝ) := by exact_mod_cast hDn
  have hSER : (0 : ℝ) < (S_E : ℝ) := by exact_mod_cast hSE
  have hDdN : (Dden.toNat : ℝ) = (Dden : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hDd.le
  have hmem : j.val ∈ List.range N := List.mem_range.mpr j.isLt
  simp only [List.all_eq_true, decide_eq_true_eq] at hchk
  have hj := hchk j.val hmem
  have hjR : 6 * ((N - 1 : ℕ) : ℝ) * (Dden : ℝ) * |(intMatGet Einv_z j.val (N - 1) : ℝ)| ≤
      (M_E_int : ℝ) * ((Dnum : ℝ) * (S_E : ℝ)) := by
    have hcast := Int.cast_le (R := ℝ).mpr hj
    push_cast at hcast
    simpa [Int.ofNat_eq_natCast] using hcast
  have heq : ((6 * (N - 1) * Dden.toNat : ℕ) : ℝ) * (intMatGet Einv_z j.val (N - 1) : ℝ) /
      ((Dnum : ℝ) * (S_E : ℝ)) =
      (6 * ((N - 1 : ℕ) : ℝ) * (Dden : ℝ) * (intMatGet Einv_z j.val (N - 1) : ℝ)) /
        ((Dnum : ℝ) * (S_E : ℝ)) := by
    push_cast; rw [hDdN]
  rw [heq, abs_div, abs_of_pos (mul_pos hDnR hSER), div_le_iff₀ (mul_pos hDnR hSER)]
  have hnonneg : 0 ≤ 6 * ((N - 1 : ℕ) : ℝ) * (Dden : ℝ) := by positivity
  rw [abs_mul, abs_of_nonneg hnonneg]
  exact hjR

private lemma allMat3ZAbsLe_spec' {ms : List Mat3Z} {B : Int}
    (h : allMat3ZAbsLe ms B = true) {q : Mat3Z} (hq : q ∈ ms) (i j : Fin 3) :
    |q.entry i j| ≤ B := by
  simp only [allMat3ZAbsLe_eq, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hq' := h q hq
  fin_cases i <;> fin_cases j <;> simp only [mat3Z_entry_eq] <;> tauto

/-! ### 2. Table I Certificates for Example 1 (`N = 2, 3, 10`) -/

/-- Open-loop state matrix $A = [1]$ for Example 1. -/
@[expose] def ex1A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
/-- Input matrix $B = [1]$ for Example 1. -/
@[expose] def ex1B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
/-- State-feedback gain $K = [-2]$ for Example 1. -/
@[expose] def ex1K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![-2]]
/-- Constant input delay $D = 1$ for Example 1. -/
@[expose] noncomputable def ex1D : ℝ := 1

private theorem hatLeftMoment_eq (m k : ℕ) :
    hatLeftMoment m k =
      ((m + 1 : ℚ) ^ (k + 2) - (m : ℚ) ^ (k + 2)) / (((k + 1 : ℚ) * (k + 2))) -
        (m : ℚ) ^ (k + 1) / (k + 1 : ℚ) := rfl

private theorem hatRightMoment_eq (m k : ℕ) :
    hatRightMoment m k =
      (m + 1 : ℚ) ^ (k + 1) / (k + 1 : ℚ) -
        ((m + 1 : ℚ) ^ (k + 2) - (m : ℚ) ^ (k + 2)) / (((k + 1 : ℚ) * (k + 2))) := rfl

private theorem hatBasisMoment_eq (D : ℚ) (N : ℕ) (j : Fin N) (k : ℕ) :
    hatBasisMoment D N j k =
      let h := D / ((N : ℚ) - 1)
      (h ^ (k + 1) / (k.factorial : ℚ)) *
        ((if 0 < j.val then hatLeftMoment (N - 1 - j.val) k else 0) +
          (if j.val + 1 < N then hatRightMoment (N - 2 - j.val) k else 0)) := rfl

private theorem gainK1_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N : ℕ) :
    gainK1 A B K D N = Matrix.of fun _ j ↦
      ∫ ζ in (0 : ℝ)..D,
        (K * NormedSpace.exp ((D - ζ) • A) * B) 0 0 * pwLinearBasis D N j ζ := rfl

private theorem gainK2_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) :
    gainK2 A K D = K * NormedSpace.exp (D • A) := rfl

private theorem t1_S_P_eq : t1SP = 10 ^ 16 := rfl
private theorem t1_S_K_eq : t1SK = 10 ^ 16 := rfl
private theorem t1_ex1_N2_S_E_eq : t1Ex1N2SE = 3 := rfl
private theorem t1_ex1_N2_delta_L_eq :
    t1Ex1N2DeltaL = 300000000000000000000000000000000000000000000 := rfl
private theorem t1_ex1_N2_err_L_eq : t1Ex1N2ErrL = 23934333731394249047856141 := rfl
private theorem t1_ex1_N3_S_E_eq : t1Ex1N3SE = 12 := rfl
private theorem t1_ex1_N3_delta_L_eq :
    t1Ex1N3DeltaL = 1200000000000000000000000000000000000000000000 := rfl
private theorem t1_ex1_N3_err_L_eq : t1Ex1N3ErrL = 62443838420397413488938200 := rfl
private theorem t1_ex1_N10_S_E_eq : t1Ex1N10SE = 121635 := rfl
private theorem t1_ex1_N10_delta_L_eq :
    t1Ex1N10DeltaL = 12163500000000000000000000000000000000000000000000 := rfl
private theorem t1_ex1_N10_err_L_eq :
    t1Ex1N10ErrL = 10380670311980706699319326834 := rfl

private def hatLeftInt (m k : ℕ) : Int :=
  ((m + 1 : Int) ^ (k + 2) - (m : Int) ^ (k + 2)) - ((k : Int) + 2) * (m : Int) ^ (k + 1)

private def hatRightInt (m k : ℕ) : Int :=
  ((k : Int) + 2) * (m + 1 : Int) ^ (k + 1) - ((m + 1 : Int) ^ (k + 2) - (m : Int) ^ (k + 2))

private def ex1HatSumNum (N j : ℕ) : Int :=
  (List.range 20).foldl (fun acc k ↦
    acc + Int.ofNat ((N - 1) ^ (19 - k) * (Nat.factorial 21 / Nat.factorial (k + 2))) *
      ((if 0 < j then hatLeftInt (N - 1 - j) k else 0) +
       (if j + 1 < N then hatRightInt (N - 2 - j) k else 0))) 0

private def ex1HatDen (N : ℕ) : Int :=
  Int.ofNat ((N - 1) ^ 20 * Nat.factorial 21)

private def ex1K2Num : Int :=
  (List.range 20).foldl (fun acc k ↦ acc + Int.ofNat (Nat.factorial 19 / Nat.factorial k)) 0

private def ex1K2Den : Int :=
  Int.ofNat (Nat.factorial 19)

private def isEx1K1Close (N : ℕ) (K1_z : List Int) : Bool :=
  (List.range N).all fun j ↦
    decide (|(-2) * ex1HatSumNum N j * t1SK - intVecGet K1_z j * ex1HatDen N| * 10 ^ 16 ≤
      5 * (ex1HatDen N * t1SK))

private lemma ex1HatSum_eq {N : ℕ} (hN : 2 ≤ N) (j : Fin N) :
    (((Finset.range 20).sum (fun k ↦ hatBasisMoment 1 N j k) : ℚ) : ℝ) =
      (ex1HatSumNum N j.val : ℝ) / (ex1HatDen N : ℝ) := by
  have hfold : ∀ (f : ℕ → Int) (m : ℕ) (init : Int),
      (List.range m).foldl (fun acc k ↦ acc + f k) init =
        init + ∑ k ∈ Finset.range m, f k := by
    intro f m
    induction m with
    | zero => intro init; simp
    | succ k ih =>
      intro init
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, add_assoc]
  have hsum : (ex1HatSumNum N j.val : ℝ) =
      ∑ k ∈ Finset.range 20,
        (((N - 1) ^ (19 - k) * (Nat.factorial 21 / Nat.factorial (k + 2)) : ℕ) : ℝ) *
          ((if 0 < j.val then (hatLeftInt (N - 1 - j.val) k : ℝ) else 0) +
           (if j.val + 1 < N then (hatRightInt (N - 2 - j.val) k : ℝ) else 0)) := by
    dsimp only [ex1HatSumNum]
    rw [hfold, zero_add]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp [Int.cast_zero]
  have hdenPos : (0 : ℝ) < (ex1HatDen N : ℝ) := by
    dsimp only [ex1HatDen]
    have hNm : 0 < N - 1 := by omega
    rw [Int.ofNat_eq_natCast]
    exact_mod_cast Nat.mul_pos (pow_pos hNm 20) (Nat.factorial_pos 21)
  rw [hsum, Finset.sum_div]
  push_cast
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hNm1 : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
    exact_mod_cast show 0 < N - 1 by omega
  have hdvd : (k + 2).factorial ∣ (21).factorial := Nat.factorial_dvd_factorial (by omega)
  have hmul_den :
      ((N - 1) ^ (19 - k) * (Nat.factorial 21 / Nat.factorial (k + 2)) : ℕ) *
        ((N - 1) ^ (k + 1) * (k + 2).factorial) = (N - 1) ^ 20 * Nat.factorial 21 := by
    calc ((N - 1) ^ (19 - k) * (Nat.factorial 21 / Nat.factorial (k + 2))) *
          ((N - 1) ^ (k + 1) * (k + 2).factorial)
      _ = ((N - 1) ^ (19 - k) * (N - 1) ^ (k + 1)) *
            ((Nat.factorial 21 / Nat.factorial (k + 2)) * (k + 2).factorial) := by ring
      _ = (N - 1) ^ ((19 - k) + (k + 1)) * Nat.factorial 21 := by
            rw [← pow_add, Nat.div_mul_cancel hdvd]
      _ = (N - 1) ^ 20 * Nat.factorial 21 := by
            rw [show (19 - k) + (k + 1) = 20 by omega]
  have hmul_denR :
      (((N - 1) ^ (19 - k) * (Nat.factorial 21 / Nat.factorial (k + 2)) : ℕ) : ℝ) *
        (((N - 1 : ℕ) : ℝ) ^ (k + 1) * ((k + 2).factorial : ℝ)) = (ex1HatDen N : ℝ) := by
    have hcast := congrArg (fun x : ℕ ↦ (x : ℝ)) hmul_den
    push_cast at hcast
    simpa [ex1HatDen, Int.ofNat_eq_natCast] using hcast
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hleft : ∀ m : ℕ, (hatLeftMoment m k : ℝ) =
      (hatLeftInt m k : ℝ) / (((k + 1 : ℝ) * (k + 2 : ℝ))) := fun m ↦ by
    rw [hatLeftMoment_eq]
    dsimp only [hatLeftInt]
    push_cast
    field_simp
  have hright : ∀ m : ℕ, (hatRightMoment m k : ℝ) =
      (hatRightInt m k : ℝ) / (((k + 1 : ℝ) * (k + 2 : ℝ))) := fun m ↦ by
    rw [hatRightMoment_eq]
    dsimp only [hatRightInt]
    push_cast
    field_simp
  have hfact : (k.factorial : ℝ) * ((k + 1 : ℝ) * (k + 2 : ℝ)) = ((k + 2).factorial : ℝ) := by
    rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    push_cast; ring
  have hfac20 : ((k + 2).factorial : ℝ) ≠ 0 := by positivity
  have hterm_scale : ∀ c : ℝ,
      ((1 / (((N : ℝ) - 1))) ^ (k + 1) / (k.factorial : ℝ)) * (c / ((k + 1 : ℝ) * (k + 2 : ℝ))) =
        (((N - 1) ^ (19 - k) * (Nat.factorial 21 / Nat.factorial (k + 2)) : ℕ) : ℝ) * c /
          (ex1HatDen N : ℝ) := by
    intro c
    rw [hNm1, _root_.one_div_pow]
    have hNm1_ne : (((N - 1 : ℕ) : ℝ)) ≠ 0 := hNm1_pos.ne'
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    calc ((1 / (((N - 1 : ℕ) : ℝ) ^ (k + 1))) / (k.factorial : ℝ)) *
          (c / ((k + 1 : ℝ) * (k + 2 : ℝ)))
      _ = c / ((((N - 1 : ℕ) : ℝ) ^ (k + 1)) *
            ((k.factorial : ℝ) * ((k + 1 : ℝ) * (k + 2 : ℝ)))) := by
          field_simp
      _ = c / ((((N - 1 : ℕ) : ℝ) ^ (k + 1)) * ((k + 2).factorial : ℝ)) := by rw [hfact]
      _ = (((N - 1) ^ (19 - k) * (Nat.factorial 21 / Nat.factorial (k + 2)) : ℕ) : ℝ) * c /
            (ex1HatDen N : ℝ) := by
          have hden_ne : (((N - 1 : ℕ) : ℝ) ^ (k + 1) * ((k + 2).factorial : ℝ)) ≠ 0 := by
            positivity
          rw [div_eq_div_iff hden_ne hdenPos.ne', ← hmul_denR]
          ring
  rw [hatBasisMoment_eq]
  dsimp only
  push_cast
  split_ifs with h1 h2
  · rw [hleft, hright, ← add_div]
    simpa [mul_add] using hterm_scale ((hatLeftInt (N - 1 - j.val) k : ℝ) +
      (hatRightInt (N - 2 - j.val) k : ℝ))
  · rw [hleft, Rat.cast_zero, add_zero]
    simpa using hterm_scale (hatLeftInt (N - 1 - j.val) k : ℝ)
  · rw [hright, Rat.cast_zero, zero_add]
    simpa using hterm_scale (hatRightInt (N - 2 - j.val) k : ℝ)
  · simp

private lemma ex1K2Sum_eq :
    (((Finset.range 20).sum (fun k ↦ (1 : ℚ) / (k.factorial : ℚ)) : ℚ) : ℝ) =
      (ex1K2Num : ℝ) / (ex1K2Den : ℝ) := by
  have hfold : ∀ (f : ℕ → Int) (m : ℕ) (init : Int),
      (List.range m).foldl (fun acc k ↦ acc + f k) init =
        init + ∑ k ∈ Finset.range m, f k := by
    intro f m
    induction m with
    | zero => intro init; simp
    | succ k ih =>
      intro init
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, add_assoc]
  have hsum : (ex1K2Num : ℝ) =
      ∑ k ∈ Finset.range 20, ((Nat.factorial 19 / Nat.factorial k : ℕ) : ℝ) := by
    dsimp only [ex1K2Num]
    rw [hfold, zero_add, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [Int.ofNat_eq_natCast, Int.cast_natCast]
  rw [hsum, Finset.sum_div]
  push_cast
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hdvd : k.factorial ∣ (19).factorial := Nat.factorial_dvd_factorial (by omega)
  have hmul : (Nat.factorial 19 / k.factorial) * k.factorial = Nat.factorial 19 :=
    Nat.div_mul_cancel hdvd
  have hmulR : ((Nat.factorial 19 / k.factorial : ℕ) : ℝ) * (k.factorial : ℝ) =
      (ex1K2Den : ℝ) := by
    have hcast := congrArg (fun x : ℕ ↦ (x : ℝ)) hmul
    push_cast at hcast
    simpa [ex1K2Den, Int.ofNat_eq_natCast] using hcast
  have hfac0 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hden0 : (ex1K2Den : ℝ) ≠ 0 := by
    dsimp only [ex1K2Den]; positivity
  rw [div_eq_div_iff hfac0 hden0, one_mul, hmulR]

private lemma ex1_gainK1_err {N : ℕ} (hN : 2 ≤ N) (K1_z : List Int)
    (hchk : isEx1K1Close N K1_z = true) (j : Fin N) :
    |gainK1 ex1A ex1B ex1K ex1D N 0 j - (intVecGet K1_z j.val : ℝ) / (t1SK : ℝ)| ≤
      (1 : ℝ) / 10 ^ 15 := by
  have hrow : ∀ i : Fin 1, ∑ j' : Fin 1, |ex1A i j'| ≤ (1 : ℝ) := by
    intro i; fin_cases i; simp [ex1A]
  have htail := integral_exp_smul_mul_pwLinearBasis_sub_sum_abs_le ex1A 1 (by norm_num) hrow
    (Dq := 1) (by norm_num) hN 20 (by norm_num) 0 0 j
  have hpow : ∀ k : ℕ, (ex1A ^ k) 0 0 = 1 := by
    intro k
    have h1 : ex1A = 1 := by
      ext i j'; fin_cases i; fin_cases j'; simp [ex1A]
    rw [h1, one_pow]; simp
  have hsum_eq : ∑ k ∈ Finset.range 20, (hatBasisMoment 1 N j k : ℝ) * (ex1A ^ k) 0 0 =
      (((Finset.range 20).sum (fun k ↦ hatBasisMoment 1 N j k) : ℚ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hpow k, mul_one]
  rw [hsum_eq] at htail
  have htail' : |(∫ ζ in (0 : ℝ)..(1 : ℝ),
        NormedSpace.exp (((1 : ℝ) - ζ) • ex1A) 0 0 * pwLinearBasis (1 : ℝ) N j ζ) -
      (((Finset.range 20).sum (fun k ↦ hatBasisMoment 1 N j k) : ℚ) : ℝ)| ≤
      (1 : ℝ) * ((1 * 1 : ℝ) ^ 20 / (Nat.factorial 20 : ℝ) *
        ((20 + 1 : ℝ) / ((20 + 1 : ℝ) - 1 * 1))) := by
    simpa using htail
  have htail2 : |(-2 : ℝ) * (∫ ζ in (0 : ℝ)..(1 : ℝ),
        NormedSpace.exp (((1 : ℝ) - ζ) • ex1A) 0 0 * pwLinearBasis (1 : ℝ) N j ζ) -
      (-2 : ℝ) * (((Finset.range 20).sum (fun k ↦ hatBasisMoment 1 N j k) : ℚ) : ℝ)| ≤
      (1 : ℝ) / 10 ^ 16 := by
    have hmul : |(-2 : ℝ)| = 2 := by norm_num
    have heq : (-2 : ℝ) * (∫ ζ in (0 : ℝ)..(1 : ℝ),
          NormedSpace.exp (((1 : ℝ) - ζ) • ex1A) 0 0 * pwLinearBasis (1 : ℝ) N j ζ) -
        (-2 : ℝ) * (((Finset.range 20).sum (fun k ↦ hatBasisMoment 1 N j k) : ℚ) : ℝ) =
        (-2 : ℝ) * ((∫ ζ in (0 : ℝ)..(1 : ℝ),
          NormedSpace.exp (((1 : ℝ) - ζ) • ex1A) 0 0 * pwLinearBasis (1 : ℝ) N j ζ) -
          (((Finset.range 20).sum (fun k ↦ hatBasisMoment 1 N j k) : ℚ) : ℝ)) := by ring
    rw [heq, abs_mul, hmul]
    have hnum : 2 * ((1 : ℝ) * ((1 * 1 : ℝ) ^ 20 / (Nat.factorial 20 : ℝ) *
        ((20 + 1 : ℝ) / ((20 + 1 : ℝ) - 1 * 1)))) ≤ (1 : ℝ) / 10 ^ 16 := by
      norm_num
    exact (mul_le_mul_of_nonneg_left htail' (by norm_num)).trans hnum
  have hden_pos : 0 < ex1HatDen N := by
    dsimp only [ex1HatDen]
    have hNm : 0 < N - 1 := by omega
    rw [Int.ofNat_eq_natCast]
    exact_mod_cast Nat.mul_pos (pow_pos hNm 20) (Nat.factorial_pos 21)
  have hrat : |(-2 : ℝ) * (((Finset.range 20).sum (fun k ↦ hatBasisMoment 1 N j k) : ℚ) : ℝ) -
      (intVecGet K1_z j.val : ℝ) / (t1SK : ℝ)| ≤ (5 : ℝ) / 10 ^ 16 := by
    simp only [isEx1K1Close, List.all_eq_true] at hchk
    have hj := hchk j.val (List.mem_range.mpr j.isLt)
    have hle := abs_div_sub_div_le_of_intCheck hden_pos (by decide : (0 : Int) < t1SK)
      (by decide : (0 : Int) < 10 ^ 16) hj
    rw [ex1HatSum_eq hN j]
    have h1 : ((-2 * ex1HatSumNum N j.val : Int) : ℝ) / (ex1HatDen N : ℝ) =
        (-2 : ℝ) * ((ex1HatSumNum N j.val : ℝ) / (ex1HatDen N : ℝ)) := by
      push_cast; ring
    rw [← h1]
    exact hle.trans (by norm_num)
  have hK1_eq : gainK1 ex1A ex1B ex1K ex1D N 0 j =
      (-2 : ℝ) * (∫ ζ in (0 : ℝ)..(1 : ℝ),
        NormedSpace.exp (((1 : ℝ) - ζ) • ex1A) 0 0 * pwLinearBasis (1 : ℝ) N j ζ) := by
    simp only [gainK1_eq, ex1K, ex1B, ex1D, Matrix.of_apply, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.cons_val_fin_one, mul_one, mul_assoc]
    rw [intervalIntegral.integral_const_mul]
  rw [hK1_eq]
  have htri := abs_sub_le
    ((-2 : ℝ) * (∫ ζ in (0 : ℝ)..(1 : ℝ),
      NormedSpace.exp (((1 : ℝ) - ζ) • ex1A) 0 0 * pwLinearBasis (1 : ℝ) N j ζ))
    ((-2 : ℝ) * (((Finset.range 20).sum (fun k ↦ hatBasisMoment 1 N j k) : ℚ) : ℝ))
    ((intVecGet K1_z j.val : ℝ) / (t1SK : ℝ))
  have hnum : (1 : ℝ) / 10 ^ 16 + (5 : ℝ) / 10 ^ 16 ≤ 1 / 10 ^ 15 := by norm_num
  exact (htri.trans (add_le_add htail2 hrat)).trans hnum

private lemma ex1_gainK2_err (K2_z : List Int)
    (hchk : decide (|(-2) * ex1K2Num * t1SK - intVecGet K2_z 0 * ex1K2Den| * 10 ^ 16 ≤
      5 * (ex1K2Den * t1SK)) = true)
    (i : Fin 1) :
    |gainK2 ex1A ex1K ex1D 0 i - (intVecGet K2_z i.val : ℝ) / (t1SK : ℝ)| ≤
      (1 : ℝ) / 10 ^ 15 := by
  rw [Fin.eq_zero i]
  have hrow : ∀ r : Fin 1, ∑ c : Fin 1, |ex1A r c| ≤ (1 : ℝ) := by
    intro r; fin_cases r; simp [ex1A]
  have htail := exp_smul_entry_sub_sum_abs_le ex1A 1 (by norm_num) hrow
    (t := 1) (M := 1) (by norm_num) le_rfl 20 (by norm_num) 0 0
  have hpow : ∀ k : ℕ, (ex1A ^ k) 0 0 = 1 := by
    intro k
    have h1 : ex1A = 1 := by
      ext a b; fin_cases a; fin_cases b; simp [ex1A]
    rw [h1, one_pow]; simp
  have hsum_eq : ∑ k ∈ Finset.range 20, ((1 : ℝ) ^ k / (k.factorial : ℝ)) * (ex1A ^ k) 0 0 =
      (((Finset.range 20).sum (fun k ↦ (1 : ℚ) / (k.factorial : ℚ)) : ℚ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hpow k, one_pow, mul_one]
  rw [hsum_eq] at htail
  have htail2 : |(-2 : ℝ) * NormedSpace.exp ((1 : ℝ) • ex1A) 0 0 -
      (-2 : ℝ) * (((Finset.range 20).sum (fun k ↦ (1 : ℚ) / (k.factorial : ℚ)) : ℚ) : ℝ)| ≤
      (1 : ℝ) / 10 ^ 16 := by
    have hmul : |(-2 : ℝ)| = 2 := by norm_num
    have heq : (-2 : ℝ) * NormedSpace.exp ((1 : ℝ) • ex1A) 0 0 -
        (-2 : ℝ) * (((Finset.range 20).sum (fun k ↦ (1 : ℚ) / (k.factorial : ℚ)) : ℚ) : ℝ) =
        (-2 : ℝ) * (NormedSpace.exp ((1 : ℝ) • ex1A) 0 0 -
          (((Finset.range 20).sum (fun k ↦ (1 : ℚ) / (k.factorial : ℚ)) : ℚ) : ℝ)) := by ring
    rw [heq, abs_mul, hmul]
    have hnum : 2 * ((1 * 1 : ℝ) ^ 20 / (Nat.factorial 20 : ℝ) *
        ((20 + 1 : ℝ) / ((20 + 1 : ℝ) - 1 * 1))) ≤ (1 : ℝ) / 10 ^ 16 := by
      norm_num
    exact (mul_le_mul_of_nonneg_left htail (by norm_num)).trans hnum
  have hden_pos : 0 < ex1K2Den := by
    dsimp only [ex1K2Den]
    rw [Int.ofNat_eq_natCast]
    exact_mod_cast Nat.factorial_pos 19
  have hrat : |(-2 : ℝ) * (((Finset.range 20).sum (fun k ↦ (1 : ℚ) / (k.factorial : ℚ)) : ℚ) : ℝ) -
      (intVecGet K2_z 0 : ℝ) / (t1SK : ℝ)| ≤ (5 : ℝ) / 10 ^ 16 := by
    have hle := abs_div_sub_div_le_of_intCheck hden_pos (by decide : (0 : Int) < t1SK)
      (by decide : (0 : Int) < 10 ^ 16) hchk
    rw [ex1K2Sum_eq]
    have h1 : ((-2 * ex1K2Num : Int) : ℝ) / (ex1K2Den : ℝ) =
        (-2 : ℝ) * ((ex1K2Num : ℝ) / (ex1K2Den : ℝ)) := by
      push_cast; ring
    rw [← h1]
    exact hle.trans (by norm_num)
  have hK2_eq : gainK2 ex1A ex1K ex1D 0 0 =
      (-2 : ℝ) * NormedSpace.exp ((1 : ℝ) • ex1A) 0 0 := by
    simp [gainK2_eq, ex1K, ex1D, Matrix.mul_apply]
  rw [hK2_eq]
  have htri := abs_sub_le
    ((-2 : ℝ) * NormedSpace.exp ((1 : ℝ) • ex1A) 0 0)
    ((-2 : ℝ) * (((Finset.range 20).sum (fun k ↦ (1 : ℚ) / (k.factorial : ℚ)) : ℚ) : ℝ))
    ((intVecGet K2_z 0 : ℝ) / (t1SK : ℝ))
  simp only [Fin.val_zero]
  have hnum : (1 : ℝ) / 10 ^ 16 + (5 : ℝ) / 10 ^ 16 ≤ 1 / 10 ^ 15 := by norm_num
  exact (htri.trans (add_le_add htail2 hrat)).trans hnum

private lemma ex1_feasible_of_check {N l : ℕ} (hN : 2 ≤ N)
    (Einv_z : List (List Int)) (S_E : Int) (hSE : 0 < S_E)
    (hEdinv : isEdInvInt N S_E Einv_z = true)
    (K1_z K2_z : List Int)
    (hK1 : isEx1K1Close N K1_z = true)
    (hK2 : decide (|(-2) * ex1K2Num * t1SK - intVecGet K2_z 0 * ex1K2Den| * 10 ^ 16 ≤
      5 * (ex1K2Den * t1SK)) = true)
    (LP P_z : List (List Int))
    (hLPlen : LP.length = 1 + N + l)
    (hLPcol : ∀ r ∈ LP, r.length = 1 + N + l)
    (hPgram : isGramAddDiagRows 1 LP P_z = true)
    (M_E_int M_P_int : Int) (_hME0 : 0 ≤ M_E_int) (hMP0 : 0 ≤ M_P_int)
    (hEchk : (List.range N).all (fun j ↦
      decide (6 * Int.ofNat (N - 1) * 1 * |intMatGet Einv_z j (N - 1)| ≤
        M_E_int * (1 * S_E))) = true)
    (hPchk : allIntMatAbsLe P_z (M_P_int * t1SP) = true)
    (hK1B : isIntListAbsLe K1_z (6 * t1SK) = true)
    (hK2B : isIntListAbsLe K2_z (6 * t1SK) = true)
    (delta_L err_L : Int) (hdL : 0 < delta_L) (heL : 0 ≤ err_L)
    (LL ML : List (List Int))
    (hLLlen : LL.length = 1 + N + l + 1)
    (hLLcol : ∀ r ∈ LL, r.length = 1 + N + l + 1)
    (hLgram : isGramAddDiagRows delta_L LL ML = true)
    (hdiff : isIntMatDiffLe (1 + N + l + 1)
      (evalNegLambdaNum 1 N l [[1]] 1 1 [1] 1 1 1 1 Einv_z S_E K1_z K2_z t1SK P_z t1SP)
      ML err_L = true)
    (hgap : ((1 + N + l + 1 : ℕ) : ℝ) * ((err_L : ℝ) /
        (((2 * 1 * S_E * 1 * t1SK) * t1SP * 1 * t1SK * 1 : Int) : ℝ) +
        ((1 : ℝ) / 10 ^ 15) * (2 * (N : ℝ) * (M_E_int : ℝ) * (M_P_int : ℝ) +
          |1 * (1 + ex1D)| * (2 * (6 : ℝ) + (1 : ℝ) / 10 ^ 15) +
          2 * (M_P_int : ℝ) * (l : ℝ) ^ 2)) <
      (delta_L : ℝ) /
        (((2 * 1 * S_E * 1 * t1SK) * t1SP * 1 * t1SK * 1 : Int) : ℝ)) :
    ∃ P : Matrix (AugIdx 1 N l) (AugIdx 1 N l) ℝ, ∃ α : ℝ,
      P.PosDef ∧ 0 < α ∧ (-matrixLambda ex1A ex1B ex1K ex1D N l P α).PosDef := by
  obtain ⟨P, hPpos, hPeq⟩ := augPosDef_of_intGramAddDiag (n := 1) (N := N) (l := l)
    LP P_z t1SP (by decide) hLPlen hLPcol hPgram
  refine ⟨P, 1, hPpos, zero_lt_one, ?_⟩
  have hA : ∀ i j : Fin 1, ex1A i j =
      (1 : Int) * (intMatGet [[1]] i.val j.val : ℝ) / (1 : Int) := by
    intro i j; fin_cases i; fin_cases j; simp [ex1A, intMatGet_eq]
  have hB : ∀ i : Fin 1, ex1B i 0 =
      (1 : Int) * (intVecGet [1] i.val : ℝ) / (1 : Int) := by
    intro i; fin_cases i; simp [ex1B, intVecGet_eq]
  have hPB : ∀ x y : AugIdx 1 N l, |P x y| ≤ (M_P_int : ℝ) := by
    intro x y
    rw [hPeq x y, abs_div, abs_of_pos (by norm_num [t1_S_P_eq] : (0 : ℝ) < (t1SP : ℝ))]
    refine div_le_of_le_mul₀ (by norm_num [t1_S_P_eq]) (by exact_mod_cast hMP0) ?_
    exact_mod_cast allIntMatAbsLe_spec hPchk (mul_nonneg hMP0 (by decide))
      (augIdxEquiv 1 N l x).val (augIdxEquiv 1 N l y).val
  have hKB : ∀ x : AugIdx 1 N l,
      |barKOfGains l
        (Matrix.of fun (_ : Fin 1) (j : Fin N) ↦ (intVecGet K1_z j.val : ℝ) / (t1SK : ℝ))
        (Matrix.of fun (_ : Fin 1) (i : Fin 1) ↦ (intVecGet K2_z i.val : ℝ) / (t1SK : ℝ))
        0 x| ≤ (6 : ℝ) := by
    intro x
    have hSKpos : (0 : ℝ) < (t1SK : ℝ) := by norm_num [t1_S_K_eq]
    rcases x with (i | j) | k
    · simp only [barKOfGains_inl_inl, Matrix.of_apply, abs_div, abs_of_pos hSKpos]
      refine div_le_of_le_mul₀ hSKpos.le (by norm_num) ?_
      exact_mod_cast isIntListAbsLe_spec hK2B (by decide) i.val
    · simp only [barKOfGains_inl_inr, Matrix.of_apply, abs_div, abs_of_pos hSKpos]
      refine div_le_of_le_mul₀ hSKpos.le (by norm_num) ?_
      exact_mod_cast isIntListAbsLe_spec hK1B (by decide) j.val
    · simp [barKOfGains_inr]
  exact posDef_negLambda_of_intCheck hN [[1]] (by decide) hA [1] (by decide) hB
    (show ex1D = ((1 : Int) : ℝ) / ((1 : Int) : ℝ) by norm_num [ex1D])
    (by decide) (by decide) ex1K Einv_z hSE hEdinv K1_z K2_z (by decide) P hPpos.1 P_z
    (by decide) hPeq (by norm_num) (ex1_gainK1_err hN K1_z hK1) (ex1_gainK2_err K2_z hK2)
    (matrixEdInv_col_abs_le hN (show ex1D = ((1 : Int) : ℝ) / ((1 : Int) : ℝ) by norm_num [ex1D])
      (by decide) (by decide) Einv_z hSE hEdinv M_E_int hEchk)
    hPB hKB delta_L err_L hdL heL LL ML hLLlen hLLcol hLgram hdiff hgap

/-- Closed-loop LMI feasibility for Table I Example 1 at `(N = 2, l = 4)`. -/
theorem table1_ex1_N2_l4_feasible :
    ∃ P : Matrix (AugIdx 1 2 4) (AugIdx 1 2 4) ℝ, ∃ α : ℝ,
      P.PosDef ∧ 0 < α ∧ (-matrixLambda ex1A ex1B ex1K ex1D 2 4 P α).PosDef := by
  refine ex1_feasible_of_check le_rfl t1Ex1N2EinvZ t1Ex1N2SE (by decide) (by decide)
    t1Ex1N2K1Z t1Ex1N2K2Z (by decide) (by decide) t1Ex1N2LP t1Ex1N2PZ
    (by decide) (by decide) (by decide) 4 69 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) t1Ex1N2DeltaL t1Ex1N2ErrL (by decide) (by decide)
    t1Ex1N2LL t1Ex1N2ML (by decide) (by decide) (by decide) (by decide) ?_
  norm_num [ex1D, t1_ex1_N2_S_E_eq, t1_S_K_eq, t1_S_P_eq, t1_ex1_N2_delta_L_eq,
    t1_ex1_N2_err_L_eq]

/-- Closed-loop LMI feasibility for Table I Example 1 at `(N = 3, l = 4)`. -/
theorem table1_ex1_N3_l4_feasible :
    ∃ P : Matrix (AugIdx 1 3 4) (AugIdx 1 3 4) ℝ, ∃ α : ℝ,
      P.PosDef ∧ 0 < α ∧ (-matrixLambda ex1A ex1B ex1K ex1D 3 4 P α).PosDef := by
  refine ex1_feasible_of_check (by decide) t1Ex1N3EinvZ t1Ex1N3SE (by decide) (by decide)
    t1Ex1N3K1Z t1Ex1N3K2Z (by decide) (by decide) t1Ex1N3LP t1Ex1N3PZ
    (by decide) (by decide) (by decide) 7 92 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) t1Ex1N3DeltaL t1Ex1N3ErrL (by decide) (by decide)
    t1Ex1N3LL t1Ex1N3ML (by decide) (by decide) (by decide) (by decide) ?_
  norm_num [ex1D, t1_ex1_N3_S_E_eq, t1_S_K_eq, t1_S_P_eq, t1_ex1_N3_delta_L_eq,
    t1_ex1_N3_err_L_eq]

/-- Closed-loop LMI feasibility for Table I Example 1 at `(N = 10, l = 7)`. -/
theorem table1_ex1_N10_l7_feasible :
    ∃ P : Matrix (AugIdx 1 10 7) (AugIdx 1 10 7) ℝ, ∃ α : ℝ,
      P.PosDef ∧ 0 < α ∧ (-matrixLambda ex1A ex1B ex1K ex1D 10 7 P α).PosDef := by
  refine ex1_feasible_of_check (by decide) t1Ex1N10EinvZ t1Ex1N10SE (by decide) (by decide)
    t1Ex1N10K1Z t1Ex1N10K2Z (by decide) (by decide) t1Ex1N10LP t1Ex1N10PZ
    (by decide) (by decide) (by decide) 32 60 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) t1Ex1N10DeltaL t1Ex1N10ErrL (by decide) (by decide)
    t1Ex1N10LL t1Ex1N10ML (by decide) (by decide) (by decide) (by decide) ?_
  norm_num [ex1D, t1_ex1_N10_S_E_eq, t1_S_K_eq, t1_S_P_eq, t1_ex1_N10_delta_L_eq,
    t1_ex1_N10_err_L_eq]

/-! ### 3. Table I Certificates for Example 2 (`N = 2, 3, 4`) -/

private theorem ex2A_eq : ex2A = Matrix.of ![![2, 0, 1], ![1, -2, -2], ![0, 1, -1]] := rfl
private theorem ex2B_eq : ex2B = Matrix.of ![![0], ![0], ![1]] := rfl
private theorem ex2D_eq : ex2D = 1 / 2 := rfl
private theorem ex2_B_z_eq : ex2BZ = fun | 0 => 0 | 1 => 0 | 2 => 1 := rfl
private theorem ex2_A_z_eq : ex2AZ = ⟨2, 0, 1, 1, -2, -2, 0, 1, -1⟩ := rfl
private theorem ex2_qs_length : 5 ≤ ex2Qs.length := by decide
private theorem ex2_S_Q_eq : ex2SQ = 10000000000000000000000000000000000000000 := rfl
private theorem t1_ex2_N2_S_E_eq : t1Ex2N2SE = 3 := rfl
private theorem t1_ex2_N2_delta_L_eq :
    t1Ex2N2DeltaL = 600000000000000000000000000000000000000000000 := rfl
private theorem t1_ex2_N2_err_L_eq : t1Ex2N2ErrL = 377078906978797449128132124 := rfl
private theorem t1_ex2_N3_S_E_eq : t1Ex2N3SE = 12 := rfl
private theorem t1_ex2_N3_delta_L_eq :
    t1Ex2N3DeltaL = 2400000000000000000000000000000000000000000000 := rfl
private theorem t1_ex2_N3_err_L_eq : t1Ex2N3ErrL = 950374070569769508908360704 := rfl
private theorem t1_ex2N4_qs_length : t1Ex2N4Qs.length = 7 := rfl
private theorem t1_ex2N4_S_Q_eq : t1Ex2N4SQ = 10 ^ 30 := rfl
private theorem t1_ex2_N4_S_E_eq : t1Ex2N4SE = 45 := rfl
private theorem t1_ex2_N4_delta_L_eq :
    t1Ex2N4DeltaL = 9000000000000000000000000000000000000000000000 := rfl
private theorem t1_ex2_N4_err_L_eq : t1Ex2N4ErrL = 5309358755960050263889519766 := rfl

private lemma ex2_A_int_eq (i j : Fin 3) :
    ex2A i j = (1 : Int) * (intMatGet [[2, 0, 1], [1, -2, -2], [0, 1, -1]] i.val j.val : ℝ) /
      (1 : Int) := by
  fin_cases i <;> fin_cases j <;> simp [ex2A_eq, intMatGet_eq]

private lemma ex2_B_int_eq (i : Fin 3) :
    ex2B i 0 = (1 : Int) * (intVecGet [0, 0, 1] i.val : ℝ) / (1 : Int) := by
  fin_cases i <;> simp [ex2B_eq, intVecGet_eq]

private lemma ex2_N23_step {N L : ℕ} (hNL : (N - 1) * L = 4) (hN : 2 ≤ N) (hL : 1 ≤ L) :
    meshStep ex2D N / (L : ℝ) = (1 / 8 : ℝ) := by
  have hN1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast show N - 1 ≠ 0 by omega
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast show L ≠ 0 by omega
  have hprod : ((N - 1 : ℕ) : ℝ) * (L : ℝ) = 4 := by exact_mod_cast hNL
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hN1 hprod
  rw [meshStep_eq, ex2D_eq]
  field_simp [hN1, hL0]
  linarith

private lemma ex2_feasible_N23 {N l L : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) (hNL : (N - 1) * L = 4)
    (Einv_z : List (List Int)) (S_E : Int) (hSE : 0 < S_E)
    (hEdinv : isEdInvInt N S_E Einv_z = true)
    (K1_z K2_z : List Int)
    (hK1num : (List.range N).all (fun j ↦
      if hj : j < N then
        decide (|evalGainK1Num ex2KZ ex2BZ N L ex2Qs ex2J0Z ex2J1Z ⟨j, hj⟩ * t1SK -
          intVecGet K1_z j * (ex2SY * 1 * ex2SQ * ex2SQ * Int.ofNat L)| * 10 ^ 16 ≤
          1 * ((ex2SY * 1 * ex2SQ * ex2SQ * Int.ofNat L) * t1SK))
      else true) = true)
    (hK2num : (List.range 3).all (fun b ↦
      if hb : b < 3 then
        decide (|evalGainK2Num ex2KZ (ex2Qs.getD 4 Mat3Z.zero) ⟨b, hb⟩ * t1SK -
          intVecGet K2_z b * (ex2SY * ex2SQ)| * 10 ^ 16 ≤
          1 * ((ex2SY * ex2SQ) * t1SK))
      else true) = true)
    (LP P_z : List (List Int))
    (hLPlen : LP.length = 3 + N + l)
    (hLPcol : ∀ r ∈ LP, r.length = 3 + N + l)
    (hPgram : isGramAddDiagRows 1 LP P_z = true)
    (M_E_int M_P_int : Int) (_hME0 : 0 ≤ M_E_int) (hMP0 : 0 ≤ M_P_int)
    (hEchk : (List.range N).all (fun j ↦
      decide (6 * Int.ofNat (N - 1) * 2 * |intMatGet Einv_z j (N - 1)| ≤
        M_E_int * (1 * S_E))) = true)
    (hPchk : allIntMatAbsLe P_z (M_P_int * t1SP) = true)
    (hK1B : isIntListAbsLe K1_z (48 * t1SK) = true)
    (hK2B : isIntListAbsLe K2_z (48 * t1SK) = true)
    (delta_L err_L : Int) (hdL : 0 < delta_L) (heL : 0 ≤ err_L)
    (LL ML : List (List Int))
    (hLLlen : LL.length = 3 + N + l + 1)
    (hLLcol : ∀ r ∈ LL, r.length = 3 + N + l + 1)
    (hLgram : isGramAddDiagRows delta_L LL ML = true)
    (hdiff : isIntMatDiffLe (3 + N + l + 1)
      (evalNegLambdaNum 3 N l [[2, 0, 1], [1, -2, -2], [0, 1, -1]] 1 1 [0, 0, 1] 1 1
        1 2 Einv_z S_E K1_z K2_z t1SK P_z t1SP) ML err_L = true)
    (hgap : ((3 + N + l + 1 : ℕ) : ℝ) * ((err_L : ℝ) /
        (((2 * 1 * S_E * 1 * t1SK) * t1SP * 2 * t1SK * 1 : Int) : ℝ) +
        ((1 : ℝ) / 10 ^ 12) * (2 * (N : ℝ) * (M_E_int : ℝ) * (M_P_int : ℝ) +
          |1 * (1 + ex2D)| * (2 * (48 : ℝ) + (1 : ℝ) / 10 ^ 12) +
          2 * (M_P_int : ℝ) * (l : ℝ) ^ 2)) <
      (delta_L : ℝ) /
        (((2 * 1 * S_E * 1 * t1SK) * t1SP * 2 * t1SK * 1 : Int) : ℝ)) :
    ∃ P : Matrix (AugIdx 3 N l) (AugIdx 3 N l) ℝ, ∃ α : ℝ,
      P.PosDef ∧ 0 < α ∧ (-matrixLambda ex2A ex2B example2K ex2D N l P α).PosDef := by
  have hstep := ex2_N23_step hNL hN hL
  have hL4 : (L : ℝ) ≤ 4 := by
    have : L ≤ 4 := by
      have : 1 ≤ N - 1 := by omega
      nlinarith
    exact_mod_cast this
  have hB : ∀ b : Fin 3, ex2B b 0 = (ex2BZ b : ℝ) / (1 : Int) := by
    intro b; fin_cases b <;> simp [ex2B_eq, ex2_B_z_eq]
  have hMB : ∀ b : Fin 3, |ex2B b 0| ≤ (1 : ℝ) := by
    intro b; fin_cases b <;> simp [ex2B_eq]
  have hQB : ∀ m < (N - 1) * L, ∀ a c : Fin 3,
      |(ex2Qs.getD m Mat3Z.zero).toMatrix a c / (ex2SQ : ℝ)| ≤ (22 : ℝ) := by
    intro m hm a c
    have hq_all : ∀ q ∈ ex2Qs, ∀ x y : Fin 3, |q.entry x y| ≤ 22 * ex2SQ :=
      fun q hq ↦ allMat3ZAbsLe_spec' (by decide : allMat3ZAbsLe ex2Qs (22 * ex2SQ) = true) hq
    have hm_len : m < ex2Qs.length := by
      rw [hNL] at hm
      have hlen := ex2_qs_length
      omega
    have hz : |(ex2Qs.getD m Mat3Z.zero).entry a c| ≤ 22 * ex2SQ := by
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
      rw [abs_div, abs_of_pos (by norm_num [ex2_S_Q_eq] : (0 : ℝ) < (ex2SQ : ℝ)),
        div_le_iff₀ (by norm_num [ex2_S_Q_eq] : (0 : ℝ) < (ex2SQ : ℝ))]
      have hcz : |(ex2J0Z.entry c b : ℝ)| * 10 ≤ 2 * (ex2SQ : ℝ) := by exact_mod_cast hz
      rw [mat3Z_toMatrix_apply]; linarith
    have htri := abs_sub_le (subdivJ0 ex2A (1 / 8 : ℝ) c b)
      (ex2J0Z.toMatrix c b / (ex2SQ : ℝ)) 0
    simp only [sub_zero] at htri
    linarith [ex2_J0_err c b]
  have hJ1B : ∀ c b : Fin 3, |subdivJ1 ex2A (1 / 8 : ℝ) c b| ≤ (1 : ℝ) := by
    intro c b
    have hz : |ex2J1Z.entry c b| * 10 ≤ 2 * ex2SQ := by fin_cases c <;> fin_cases b <;> decide
    have hzR : |ex2J1Z.toMatrix c b / (ex2SQ : ℝ)| ≤ (1 / 5 : ℝ) := by
      rw [abs_div, abs_of_pos (by norm_num [ex2_S_Q_eq] : (0 : ℝ) < (ex2SQ : ℝ)),
        div_le_iff₀ (by norm_num [ex2_S_Q_eq] : (0 : ℝ) < (ex2SQ : ℝ))]
      have hcz : |(ex2J1Z.entry c b : ℝ)| * 10 ≤ 2 * (ex2SQ : ℝ) := by exact_mod_cast hz
      rw [mat3Z_toMatrix_apply]; linarith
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
  have hK1 : ∀ j : Fin N,
      |gainK1 ex2A ex2B example2K ex2D N 0 j - (intVecGet K1_z j.val : ℝ) / (t1SK : ℝ)| ≤
        (1 : ℝ) / 10 ^ 12 := by
    intro j
    have hev := evalGainK1_sub_abs_le (A := ex2A) (B := ex2B)
      (B_z := ex2BZ) (S_B := 1) (by decide) hB hMB
      (K := example2K) (K_z := ex2KZ) (S_K := ex2SY) (by decide)
      ex2_K_entry_abs_le ex2_K_abs_le_17
      (D := ex2D) (N := N) (L := L) (by norm_num [ex2D_eq]) hN hL
      (Eδ := NormedSpace.exp ((1 / 8 : ℝ) • ex2A))
      (J0 := subdivJ0 ex2A (1 / 8 : ℝ)) (J1 := subdivJ1 ex2A (1 / 8 : ℝ))
      (by rw [hstep]) (by rw [hstep]) (by rw [hstep])
      ex2Qs ex2J0Z ex2J1Z (S_Q := ex2SQ) (by decide)
      (ε_Q := (1 : ℝ) / 10 ^ 16) (ε_J := (1 : ℝ) / 10 ^ 19) (B_Q := 22) (M_J := 1)
      (fun m hm ↦ by
        have hm5 : m < 5 := by rw [hNL] at hm; omega
        simpa [hstep] using ex2_qs_err_N2 m hm5)
      hQB
      (by simpa [hstep] using ex2_J0_err)
      (by simpa [hstep] using ex2_J1_err)
      (by simpa [hstep] using hJ0B)
      (by simpa [hstep] using hJ1B)
      hJ0zB hJ1zB j
    have hev' : |gainK1 ex2A ex2B example2K ex2D N 0 j -
        (evalGainK1Num ex2KZ ex2BZ N L ex2Qs ex2J0Z ex2J1Z j : ℝ) /
          (((ex2SY * 1 * ex2SQ * ex2SQ * Int.ofNat L : Int) : ℝ))| ≤
        3 * 4 * 27 * ((1 : ℝ) / 10 ^ 17 * 1 * 22 * 1 +
          17 * 1 * ((1 : ℝ) / 10 ^ 16 * 1 + 22 * ((1 : ℝ) / 10 ^ 19))) := by
      have hcast : ((ex2SY : ℝ) * ((1 : Int) : ℝ) * (ex2SQ : ℝ) * (ex2SQ : ℝ) * (L : ℝ)) =
          ((ex2SY * 1 * ex2SQ * ex2SQ * Int.ofNat L : Int) : ℝ) := by
        push_cast [Int.ofNat_eq_natCast]; ring
      rw [hcast] at hev
      refine hev.trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL4 (by norm_num)) (by norm_num)) (by norm_num)
    simp only [List.all_eq_true] at hK1num
    have hj := hK1num j.val (List.mem_range.mpr j.isLt)
    simp only [j.isLt, ↓reduceDIte] at hj
    have hdenPos : (0 : Int) < ex2SY * 1 * ex2SQ * ex2SQ * Int.ofNat L := by
      have hLpos : (0 : Int) < Int.ofNat L := by
        rw [Int.ofNat_eq_natCast]
        exact_mod_cast hL
      have hSY : (0 : Int) < ex2SY := by decide
      have hSQ : (0 : Int) < ex2SQ := by decide
      positivity
    have hjR := abs_div_sub_div_le_of_intCheck hdenPos (by decide : (0 : Int) < t1SK)
      (by decide : (0 : Int) < 10 ^ 16) hj
    have htri := abs_sub_le (gainK1 ex2A ex2B example2K ex2D N 0 j)
      ((evalGainK1Num ex2KZ ex2BZ N L ex2Qs ex2J0Z ex2J1Z j : ℝ) /
        (((ex2SY * 1 * ex2SQ * ex2SQ * Int.ofNat L : Int) : ℝ)))
      ((intVecGet K1_z j.val : ℝ) / (t1SK : ℝ))
    have hnum : 3 * 4 * 27 * ((1 : ℝ) / 10 ^ 17 * 1 * 22 * 1 +
          17 * 1 * ((1 : ℝ) / 10 ^ 16 * 1 + 22 * ((1 : ℝ) / 10 ^ 19))) +
        ((1 : Int) : ℝ) / ((10 ^ 16 : Int) : ℝ) ≤ (1 : ℝ) / 10 ^ 12 := by
      norm_num
    exact (htri.trans (add_le_add hev' hjR)).trans hnum
  have hK2 : ∀ i : Fin 3,
      |gainK2 ex2A example2K ex2D 0 i - (intVecGet K2_z i.val : ℝ) / (t1SK : ℝ)| ≤
        (1 : ℝ) / 10 ^ 12 := by
    intro b
    have hQM : ∀ a c : Fin 3,
        |(NormedSpace.exp ((1 / 8 : ℝ) • ex2A) ^ ((N - 1) * L)) a c -
          (ex2Qs.getD 4 Mat3Z.zero).toMatrix a c / (ex2SQ : ℝ)| ≤ (1 : ℝ) / 10 ^ 16 := by
      rw [hNL]; exact fun a c ↦ ex2_qs_err_N2 4 (by omega) a c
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
    have hev := evalGainK2_sub_abs_le (A := ex2A)
      (K := example2K) (K_z := ex2KZ) (S_K := ex2SY) (by decide)
      ex2_K_entry_abs_le ex2_K_abs_le_17
      (D := ex2D) (N := N) (L := L) hN hL
      (Eδ := NormedSpace.exp ((1 / 8 : ℝ) • ex2A)) (by rw [hstep])
      (ex2Qs.getD 4 Mat3Z.zero) (S_Q := ex2SQ) (by decide)
      hQM hQMB b
    simp only [List.all_eq_true] at hK2num
    have hb := hK2num b.val (List.mem_range.mpr b.isLt)
    simp only [b.isLt, ↓reduceDIte] at hb
    have hbR := abs_div_sub_div_le_of_intCheck (by decide : (0 : Int) < ex2SY * ex2SQ)
      (by decide : (0 : Int) < t1SK) (by decide : (0 : Int) < 10 ^ 16) hb
    have hcast : ((ex2SY : ℝ) * (ex2SQ : ℝ)) = ((ex2SY * ex2SQ : Int) : ℝ) := by
      push_cast; ring
    rw [hcast] at hev
    have htri := abs_sub_le (gainK2 ex2A example2K ex2D 0 b)
      ((evalGainK2Num ex2KZ (ex2Qs.getD 4 Mat3Z.zero) b : ℝ) / ((ex2SY * ex2SQ : Int) : ℝ))
      ((intVecGet K2_z b.val : ℝ) / (t1SK : ℝ))
    have hnum : 3 * ((1 : ℝ) / 10 ^ 17 * 22 + 17 * ((1 : ℝ) / 10 ^ 16)) +
        ((1 : Int) : ℝ) / ((10 ^ 16 : Int) : ℝ) ≤ (1 : ℝ) / 10 ^ 12 := by
      norm_num
    exact (htri.trans (add_le_add hev hbR)).trans hnum
  obtain ⟨P, hPpos, hPeq⟩ := augPosDef_of_intGramAddDiag (n := 3) (N := N) (l := l)
    LP P_z t1SP (by decide) hLPlen hLPcol hPgram
  refine ⟨P, 1, hPpos, zero_lt_one, ?_⟩
  have hPB : ∀ x y : AugIdx 3 N l, |P x y| ≤ (M_P_int : ℝ) := by
    intro x y
    rw [hPeq x y, abs_div, abs_of_pos (by norm_num [t1_S_P_eq] : (0 : ℝ) < (t1SP : ℝ))]
    refine div_le_of_le_mul₀ (by norm_num [t1_S_P_eq]) (by exact_mod_cast hMP0) ?_
    exact_mod_cast allIntMatAbsLe_spec hPchk (mul_nonneg hMP0 (by decide))
      (augIdxEquiv 3 N l x).val (augIdxEquiv 3 N l y).val
  have hKB : ∀ x : AugIdx 3 N l,
      |barKOfGains l
        (Matrix.of fun (_ : Fin 1) (j : Fin N) ↦ (intVecGet K1_z j.val : ℝ) / (t1SK : ℝ))
        (Matrix.of fun (_ : Fin 1) (i : Fin 3) ↦ (intVecGet K2_z i.val : ℝ) / (t1SK : ℝ))
        0 x| ≤ (48 : ℝ) := by
    intro x
    have hSKpos : (0 : ℝ) < (t1SK : ℝ) := by norm_num [t1_S_K_eq]
    rcases x with (i | j) | k
    · simp only [barKOfGains_inl_inl, Matrix.of_apply, abs_div, abs_of_pos hSKpos]
      refine div_le_of_le_mul₀ hSKpos.le (by norm_num) ?_
      exact_mod_cast isIntListAbsLe_spec hK2B (by decide) i.val
    · simp only [barKOfGains_inl_inr, Matrix.of_apply, abs_div, abs_of_pos hSKpos]
      refine div_le_of_le_mul₀ hSKpos.le (by norm_num) ?_
      exact_mod_cast isIntListAbsLe_spec hK1B (by decide) j.val
    · simp [barKOfGains_inr]
  exact posDef_negLambda_of_intCheck hN [[2, 0, 1], [1, -2, -2], [0, 1, -1]] (by decide)
    ex2_A_int_eq [0, 0, 1] (by decide) ex2_B_int_eq
    (show ex2D = ((1 : Int) : ℝ) / ((2 : Int) : ℝ) by norm_num [ex2D_eq])
    (by decide) (by decide) example2K Einv_z hSE hEdinv K1_z K2_z (by decide) P hPpos.1 P_z
    (by decide) hPeq (by norm_num) hK1 hK2
    (matrixEdInv_col_abs_le hN (show ex2D = ((1 : Int) : ℝ) / ((2 : Int) : ℝ) by norm_num [ex2D_eq])
      (by decide) (by decide) Einv_z hSE hEdinv M_E_int hEchk)
    hPB hKB delta_L err_L hdL heL LL ML hLLlen hLLcol hLgram hdiff hgap

/-- Closed-loop LMI feasibility for Table I Example 2 at `(N = 2, l = 5)`. -/
theorem table1_ex2_N2_l5_feasible :
    ∃ P : Matrix (AugIdx 3 2 5) (AugIdx 3 2 5) ℝ, ∃ α : ℝ,
      P.PosDef ∧ 0 < α ∧ (-matrixLambda ex2A ex2B example2K ex2D 2 5 P α).PosDef := by
  refine ex2_feasible_N23 (L := 4) le_rfl (by decide) rfl t1Ex2N2EinvZ t1Ex2N2SE
    (by decide) (by decide) t1Ex2N2K1Z t1Ex2N2K2Z (by decide) (by decide)
    t1Ex2N2LP t1Ex2N2PZ (by decide) (by decide) (by decide) 8 4279 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) t1Ex2N2DeltaL t1Ex2N2ErrL
    (by decide) (by decide) t1Ex2N2LL t1Ex2N2ML (by decide) (by decide) (by decide)
    (by decide) ?_
  norm_num [ex2D_eq, t1_ex2_N2_S_E_eq, t1_S_K_eq, t1_S_P_eq, t1_ex2_N2_delta_L_eq,
    t1_ex2_N2_err_L_eq]

/-- Closed-loop LMI feasibility for Table I Example 2 at `(N = 3, l = 6)`. -/
theorem table1_ex2_N3_l6_feasible :
    ∃ P : Matrix (AugIdx 3 3 6) (AugIdx 3 3 6) ℝ, ∃ α : ℝ,
      P.PosDef ∧ 0 < α ∧ (-matrixLambda ex2A ex2B example2K ex2D 3 6 P α).PosDef := by
  refine ex2_feasible_N23 (L := 2) (by decide) (by decide) rfl t1Ex2N3EinvZ t1Ex2N3SE
    (by decide) (by decide) t1Ex2N3K1Z t1Ex2N3K2Z (by decide) (by decide)
    t1Ex2N3LP t1Ex2N3PZ (by decide) (by decide) (by decide) 14 3591 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) t1Ex2N3DeltaL t1Ex2N3ErrL
    (by decide) (by decide) t1Ex2N3LL t1Ex2N3ML (by decide) (by decide) (by decide)
    (by decide) ?_
  norm_num [ex2D_eq, t1_ex2_N3_S_E_eq, t1_S_K_eq, t1_S_P_eq, t1_ex2_N3_delta_L_eq,
    t1_ex2_N3_err_L_eq]

private lemma ex2N4_A_eq : ex2A = (((1 : Int) : ℝ) / ((1 : Int) : ℝ)) • ex2AZ.toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex2A_eq, ex2_A_z_eq, mat3Z_toMatrix_apply, mat3Z_entry_eq]

private lemma ex2N4_A_rowSum (i : Fin 3) : ∑ j : Fin 3, |ex2A i j| ≤ (5 : ℝ) := by
  fin_cases i <;> · simp [ex2A_eq, Fin.sum_univ_three]; norm_num

private lemma ex2N4_E0_err (a b : Fin 3) :
    |NormedSpace.exp ((1 / 12 : ℝ) • ex2A) a b -
        t1Ex2N4E0Z.toMatrix a b / (t1Ex2N4SQ : ℝ)| ≤ (1 : ℝ) / 10 ^ 25 := by
  have hsum : sumMat3ZList t1Ex2N4PsE = t1Ex2N4E0Z := by decide
  have hsc := scaledTaylor_sum_sub_abs_le (S := t1Ex2N4SQ) (d_num := 1) (d_den := 12)
    (c_num := 1) (c_den := 1) (by decide) (by decide) (by decide) ex2N4_A_eq (δ := 1 / 12)
    (by norm_num) (by norm_num) (by norm_num) ex2N4_A_rowSum 0 0 26 t1Ex2N4PsE (by decide)
    (by decide) a b
  rw [hsum] at hsc
  have htail := exp_smul_entry_sub_sum_abs_le ex2A 5 (by norm_num) ex2N4_A_rowSum
    (t := (1 / 12 : ℝ)) (M := (1 / 12 : ℝ)) (by norm_num) le_rfl 26 (by norm_num) a b
  norm_num at htail
  have hexp : Real.exp ((1 / 12 : ℝ) * 5) ≤ (3 : ℝ) := by
    have : (1 / 12 : ℝ) * 5 ≤ 1 := by norm_num
    exact (Real.exp_le_exp.mpr this).trans (by linarith [Real.exp_one_lt_d9])
  have hsc' : |t1Ex2N4E0Z.toMatrix a b / (t1Ex2N4SQ : ℝ) -
      ∑ k ∈ Finset.range 26, ((1 / 12 : ℝ) ^ k / (k.factorial : ℝ)) * (ex2A ^ k) a b| ≤
      26 * 3 / (t1Ex2N4SQ : ℝ) := by
    refine hsc.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num))
      (by norm_num [t1_ex2N4_S_Q_eq])
  have htri := abs_sub_le (NormedSpace.exp ((1 / 12 : ℝ) • ex2A) a b)
    (∑ k ∈ Finset.range 26, ((1 / 12 : ℝ) ^ k / (k.factorial : ℝ)) * (ex2A ^ k) a b)
    (t1Ex2N4E0Z.toMatrix a b / (t1Ex2N4SQ : ℝ))
  rw [abs_sub_comm (∑ k ∈ Finset.range 26, _)] at htri
  have hnum : (1 : ℝ) / 10 ^ 28 + 26 * 3 / (t1Ex2N4SQ : ℝ) ≤ (1 : ℝ) / 10 ^ 25 := by
    norm_num [t1_ex2N4_S_Q_eq]
  linarith [show |NormedSpace.exp ((1 / 12 : ℝ) • ex2A) a b -
      ∑ k ∈ Finset.range 26, ((1 / 12 : ℝ) ^ k / (k.factorial : ℝ)) * (ex2A ^ k) a b| ≤
      (1 : ℝ) / 10 ^ 28 from htail.trans (by norm_num)]

private lemma ex2N4_J0_err (a b : Fin 3) :
    |subdivJ0 ex2A (1 / 12 : ℝ) a b -
        t1Ex2N4J0Z.toMatrix a b / (t1Ex2N4SQ : ℝ)| ≤ (1 : ℝ) / 10 ^ 25 := by
  have hsum : sumMat3ZList t1Ex2N4PsJ0 = t1Ex2N4J0Z := by decide
  have hsc := scaledTaylor_sum_sub_abs_le (S := t1Ex2N4SQ) (d_num := 1) (d_den := 12)
    (c_num := 1) (c_den := 1) (by decide) (by decide) (by decide) ex2N4_A_eq (δ := 1 / 12)
    (by norm_num) (by norm_num) (by norm_num) ex2N4_A_rowSum 1 1 26 t1Ex2N4PsJ0 (by decide)
    (by decide) a b
  rw [hsum] at hsc
  have htail := subdivJ0_sub_sum_abs_le ex2A 5 (by norm_num) ex2N4_A_rowSum
    (δ := (1 / 12 : ℝ)) (by norm_num) 26 (by norm_num) a b
  norm_num at htail
  have hexp : Real.exp ((1 / 12 : ℝ) * 5) ≤ (3 : ℝ) := by
    have : (1 / 12 : ℝ) * 5 ≤ 1 := by norm_num
    exact (Real.exp_le_exp.mpr this).trans (by linarith [Real.exp_one_lt_d9])
  have hsc' : |t1Ex2N4J0Z.toMatrix a b / (t1Ex2N4SQ : ℝ) -
      ∑ k ∈ Finset.range 26,
        ((1 / 12 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (ex2A ^ k) a b| ≤
      26 * 3 / (t1Ex2N4SQ : ℝ) := by
    refine hsc.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num))
      (by norm_num [t1_ex2N4_S_Q_eq])
  have htri := abs_sub_le (subdivJ0 ex2A (1 / 12 : ℝ) a b)
    (∑ k ∈ Finset.range 26, ((1 / 12 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (ex2A ^ k) a b)
    (t1Ex2N4J0Z.toMatrix a b / (t1Ex2N4SQ : ℝ))
  rw [abs_sub_comm (∑ k ∈ Finset.range 26, _)] at htri
  have hnum : (1 : ℝ) / 10 ^ 28 + 26 * 3 / (t1Ex2N4SQ : ℝ) ≤ (1 : ℝ) / 10 ^ 25 := by
    norm_num [t1_ex2N4_S_Q_eq]
  linarith [show |subdivJ0 ex2A (1 / 12 : ℝ) a b -
      ∑ k ∈ Finset.range 26, ((1 / 12 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (ex2A ^ k) a b| ≤
      (1 : ℝ) / 10 ^ 28 from htail.trans (by norm_num)]

private lemma ex2N4_J1_err (a b : Fin 3) :
    |subdivJ1 ex2A (1 / 12 : ℝ) a b -
        t1Ex2N4J1Z.toMatrix a b / (t1Ex2N4SQ : ℝ)| ≤ (1 : ℝ) / 10 ^ 25 := by
  have hsum : sumMat3ZList t1Ex2N4PsJ1 = t1Ex2N4J1Z := by decide
  have hsc := scaledTaylor_sum_sub_abs_le (S := t1Ex2N4SQ) (d_num := 1) (d_den := 12)
    (c_num := 1) (c_den := 1) (by decide) (by decide) (by decide) ex2N4_A_eq (δ := 1 / 12)
    (by norm_num) (by norm_num) (by norm_num) ex2N4_A_rowSum 1 2 26 t1Ex2N4PsJ1 (by decide)
    (by decide) a b
  rw [hsum] at hsc
  have htail := subdivJ1_sub_sum_abs_le ex2A 5 (by norm_num) ex2N4_A_rowSum
    (δ := (1 / 12 : ℝ)) (by norm_num) 26 (by norm_num) a b
  norm_num at htail
  have hexp : Real.exp ((1 / 12 : ℝ) * 5) ≤ (3 : ℝ) := by
    have : (1 / 12 : ℝ) * 5 ≤ 1 := by norm_num
    exact (Real.exp_le_exp.mpr this).trans (by linarith [Real.exp_one_lt_d9])
  have hsc' : |t1Ex2N4J1Z.toMatrix a b / (t1Ex2N4SQ : ℝ) -
      ∑ k ∈ Finset.range 26,
        ((1 / 12 : ℝ) ^ (k + 1) / ((k + 2).factorial : ℝ)) * (ex2A ^ k) a b| ≤
      26 * 3 / (t1Ex2N4SQ : ℝ) := by
    refine hsc.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num))
      (by norm_num [t1_ex2N4_S_Q_eq])
  have htri := abs_sub_le (subdivJ1 ex2A (1 / 12 : ℝ) a b)
    (∑ k ∈ Finset.range 26, ((1 / 12 : ℝ) ^ (k + 1) / ((k + 2).factorial : ℝ)) * (ex2A ^ k) a b)
    (t1Ex2N4J1Z.toMatrix a b / (t1Ex2N4SQ : ℝ))
  rw [abs_sub_comm (∑ k ∈ Finset.range 26, _)] at htri
  have hnum : (1 : ℝ) / 10 ^ 28 + 26 * 3 / (t1Ex2N4SQ : ℝ) ≤ (1 : ℝ) / 10 ^ 25 := by
    norm_num [t1_ex2N4_S_Q_eq]
  linarith [show |subdivJ1 ex2A (1 / 12 : ℝ) a b -
      ∑ k ∈ Finset.range 26, ((1 / 12 : ℝ) ^ (k + 1) / ((k + 2).factorial : ℝ)) * (ex2A ^ k) a b| ≤
      (1 : ℝ) / 10 ^ 28 from htail.trans (by norm_num)]

private lemma ex2N4_qs_err (m : ℕ) (hm : m < 7) (a b : Fin 3) :
    |((NormedSpace.exp ((1 / 12 : ℝ) • ex2A) ^ m) a b) -
        ((t1Ex2N4Qs.getD m Mat3Z.zero).toMatrix a b / (t1Ex2N4SQ : ℝ))| ≤
      (1 : ℝ) / 10 ^ 22 := by
  have hm_len : m < t1Ex2N4Qs.length := by
    rw [t1_ex2N4_qs_length]
    omega
  have hμ : ∀ i : Fin 3, ∑ j : Fin 3, |NormedSpace.exp ((1 / 12 : ℝ) • ex2A) i j| ≤
      (13 / 10 : ℝ) := by
    intro i
    have h1 : ∀ j : Fin 3, |NormedSpace.exp ((1 / 12 : ℝ) • ex2A) i j| ≤
        |t1Ex2N4E0Z.toMatrix i j / (t1Ex2N4SQ : ℝ)| + (1 : ℝ) / 10 ^ 25 := by
      intro j
      have htri := abs_sub_le (NormedSpace.exp ((1 / 12 : ℝ) • ex2A) i j)
        (t1Ex2N4E0Z.toMatrix i j / (t1Ex2N4SQ : ℝ)) 0
      simp only [sub_zero] at htri
      linarith [ex2N4_E0_err i j]
    have hsum_z : ∀ r : Fin 3,
        ∑ c : Fin 3, |t1Ex2N4E0Z.toMatrix r c / (t1Ex2N4SQ : ℝ)| ≤ (128 / 100 : ℝ) := by
      intro r
      have hz : |t1Ex2N4E0Z.entry r 0| + |t1Ex2N4E0Z.entry r 1| +
          |t1Ex2N4E0Z.entry r 2| ≤ 128 * (10 ^ 28 : Int) := by
        fin_cases r <;> decide
      have hzR : ∑ c : Fin 3, |t1Ex2N4E0Z.toMatrix r c / (t1Ex2N4SQ : ℝ)| =
          ((|t1Ex2N4E0Z.entry r 0| : ℝ) + (|t1Ex2N4E0Z.entry r 1| : ℝ) +
            (|t1Ex2N4E0Z.entry r 2| : ℝ)) / (t1Ex2N4SQ : ℝ) := by
        simp only [Fin.sum_univ_three, mat3Z_toMatrix_apply, abs_div,
          abs_of_pos (by norm_num [t1_ex2N4_S_Q_eq] : (0 : ℝ) < (t1Ex2N4SQ : ℝ)), ← Int.cast_abs,
          ← add_div]
      rw [hzR]
      have hzR' : ((|t1Ex2N4E0Z.entry r 0| : ℝ) + (|t1Ex2N4E0Z.entry r 1| : ℝ) +
          (|t1Ex2N4E0Z.entry r 2| : ℝ)) ≤ 128 * 10 ^ 28 := by exact_mod_cast hz
      linarith [show (128 * 10 ^ 28 : ℝ) / (t1Ex2N4SQ : ℝ) = 128 / 100 by
        norm_num [t1_ex2N4_S_Q_eq],
        div_le_div_of_nonneg_right hzR'
          (by norm_num [t1_ex2N4_S_Q_eq] : (0 : ℝ) ≤ (t1Ex2N4SQ : ℝ))]
    calc ∑ j : Fin 3, |NormedSpace.exp ((1 / 12 : ℝ) • ex2A) i j|
      _ ≤ ∑ j : Fin 3, (|t1Ex2N4E0Z.toMatrix i j / (t1Ex2N4SQ : ℝ)| + (1 : ℝ) / 10 ^ 25) :=
          Finset.sum_le_sum fun j _ ↦ h1 j
      _ = (∑ j : Fin 3, |t1Ex2N4E0Z.toMatrix i j / (t1Ex2N4SQ : ℝ)|) +
            3 * ((1 : ℝ) / 10 ^ 25) := by
          simp [Finset.sum_add_distrib]
      _ ≤ 128 / 100 + 3 * ((1 : ℝ) / 10 ^ 25) := add_le_add (hsum_z i) le_rfl
      _ ≤ 13 / 10 := by norm_num
  have hB_Q : ∀ q ∈ t1Ex2N4Qs, ∀ i j : Fin 3,
      |q.toMatrix i j / (t1Ex2N4SQ : ℝ)| ≤ (3 : ℝ) := by
    intro q hq i j
    have hq_ij := allMat3ZAbsLe_spec'
      (by decide : allMat3ZAbsLe t1Ex2N4Qs (3 * t1Ex2N4SQ) = true) hq i j
    rw [abs_div, abs_of_pos (by norm_num [t1_ex2N4_S_Q_eq] : (0 : ℝ) < (t1Ex2N4SQ : ℝ))]
    refine div_le_of_le_mul₀ (by norm_num [t1_ex2N4_S_Q_eq]) (by norm_num) ?_
    rw [show q.toMatrix i j = (q.entry i j : ℝ) from rfl]
    exact_mod_cast hq_ij
  have hpow := approxPowList_sub_exp_abs_le (by decide : (0 : Int) < t1Ex2N4SQ) ex2N4_E0_err
    hμ (by norm_num) t1Ex2N4Qs (by decide) hB_Q m hm_len a b
  have hgetD : t1Ex2N4Qs.getD m Mat3Z.zero = t1Ex2N4Qs.get ⟨m, hm_len⟩ := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_len]
  rw [hgetD]
  refine hpow.trans ?_
  have hgeom : ∑ r ∈ Finset.range m, (13 / 10 : ℝ) ^ r ≤ 6 * (13 / 10 : ℝ) ^ 5 := by
    have hsub : ∑ r ∈ Finset.range m, (13 / 10 : ℝ) ^ r ≤
        ∑ r ∈ Finset.range 6, (13 / 10 : ℝ) ^ r := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
      intro _ _ _; positivity
    have hmax := Finset.sum_le_card_nsmul (Finset.range 6) (fun r ↦ (13 / 10 : ℝ) ^ r)
      ((13 / 10 : ℝ) ^ 5)
      fun k hk ↦ pow_le_pow_right₀ (by norm_num) (by rw [Finset.mem_range] at hk; omega)
    simp only [Finset.card_range, nsmul_eq_mul] at hmax
    exact hsub.trans hmax
  have hpre : 0 ≤ 3 * 3 * ((1 : ℝ) / 10 ^ 25) + (t1Ex2N4SQ : ℝ)⁻¹ := by
    norm_num [t1_ex2N4_S_Q_eq]
  have h1 := mul_le_mul_of_nonneg_left hgeom hpre
  exact h1.trans (by norm_num [t1_ex2N4_S_Q_eq])

/-- Closed-loop LMI feasibility for Table I Example 2 at `(N = 4, l = 5)`. -/
theorem table1_ex2_N4_l5_feasible :
    ∃ P : Matrix (AugIdx 3 4 5) (AugIdx 3 4 5) ℝ, ∃ α : ℝ,
      P.PosDef ∧ 0 < α ∧ (-matrixLambda ex2A ex2B example2K ex2D 4 5 P α).PosDef := by
  have hstep : meshStep ex2D 4 / ((2 : ℕ) : ℝ) = (1 / 12 : ℝ) := by
    norm_num [meshStep_eq, ex2D_eq]
  have hB : ∀ b : Fin 3, ex2B b 0 = (ex2BZ b : ℝ) / (1 : Int) := by
    intro b; fin_cases b <;> simp [ex2B_eq, ex2_B_z_eq]
  have hMB : ∀ b : Fin 3, |ex2B b 0| ≤ (1 : ℝ) := by
    intro b; fin_cases b <;> simp [ex2B_eq]
  have hQB : ∀ m ≤ (4 - 1) * 2, ∀ a c : Fin 3,
      |(t1Ex2N4Qs.getD m Mat3Z.zero).toMatrix a c / (t1Ex2N4SQ : ℝ)| ≤ (3 : ℝ) := by
    intro m hm a c
    have hq_all : ∀ q ∈ t1Ex2N4Qs, ∀ x y : Fin 3, |q.entry x y| ≤ 3 * t1Ex2N4SQ :=
      fun q hq ↦ allMat3ZAbsLe_spec'
        (by decide : allMat3ZAbsLe t1Ex2N4Qs (3 * t1Ex2N4SQ) = true) hq
    have hm_len : m < t1Ex2N4Qs.length := by
      rw [t1_ex2N4_qs_length]
      omega
    have hz : |(t1Ex2N4Qs.getD m Mat3Z.zero).entry a c| ≤ 3 * t1Ex2N4SQ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_len, Option.getD_some]
      exact hq_all _ (List.get_mem _ _) a c
    rw [abs_div, abs_of_pos (by norm_num [t1_ex2N4_S_Q_eq] : (0 : ℝ) < (t1Ex2N4SQ : ℝ))]
    refine div_le_of_le_mul₀ (by norm_num [t1_ex2N4_S_Q_eq]) (by norm_num) ?_
    rw [show (t1Ex2N4Qs.getD m Mat3Z.zero).toMatrix a c =
      ((t1Ex2N4Qs.getD m Mat3Z.zero).entry a c : ℝ) from rfl]
    exact_mod_cast hz
  have hJ0B : ∀ c b : Fin 3, |subdivJ0 ex2A (1 / 12 : ℝ) c b| ≤ (1 : ℝ) := by
    intro c b
    have hz : |t1Ex2N4J0Z.entry c b| * 10 ≤ 2 * t1Ex2N4SQ := by
      fin_cases c <;> fin_cases b <;> decide
    have hzR : |t1Ex2N4J0Z.toMatrix c b / (t1Ex2N4SQ : ℝ)| ≤ (1 / 5 : ℝ) := by
      rw [abs_div, abs_of_pos (by norm_num [t1_ex2N4_S_Q_eq] : (0 : ℝ) < (t1Ex2N4SQ : ℝ)),
        div_le_iff₀ (by norm_num [t1_ex2N4_S_Q_eq] : (0 : ℝ) < (t1Ex2N4SQ : ℝ))]
      have hcz : |(t1Ex2N4J0Z.entry c b : ℝ)| * 10 ≤ 2 * (t1Ex2N4SQ : ℝ) := by
        exact_mod_cast hz
      rw [mat3Z_toMatrix_apply]; linarith
    have htri := abs_sub_le (subdivJ0 ex2A (1 / 12 : ℝ) c b)
      (t1Ex2N4J0Z.toMatrix c b / (t1Ex2N4SQ : ℝ)) 0
    simp only [sub_zero] at htri
    linarith [ex2N4_J0_err c b]
  have hJ1B : ∀ c b : Fin 3, |subdivJ1 ex2A (1 / 12 : ℝ) c b| ≤ (1 : ℝ) := by
    intro c b
    have hz : |t1Ex2N4J1Z.entry c b| * 10 ≤ 2 * t1Ex2N4SQ := by
      fin_cases c <;> fin_cases b <;> decide
    have hzR : |t1Ex2N4J1Z.toMatrix c b / (t1Ex2N4SQ : ℝ)| ≤ (1 / 5 : ℝ) := by
      rw [abs_div, abs_of_pos (by norm_num [t1_ex2N4_S_Q_eq] : (0 : ℝ) < (t1Ex2N4SQ : ℝ)),
        div_le_iff₀ (by norm_num [t1_ex2N4_S_Q_eq] : (0 : ℝ) < (t1Ex2N4SQ : ℝ))]
      have hcz : |(t1Ex2N4J1Z.entry c b : ℝ)| * 10 ≤ 2 * (t1Ex2N4SQ : ℝ) := by
        exact_mod_cast hz
      rw [mat3Z_toMatrix_apply]; linarith
    have htri := abs_sub_le (subdivJ1 ex2A (1 / 12 : ℝ) c b)
      (t1Ex2N4J1Z.toMatrix c b / (t1Ex2N4SQ : ℝ)) 0
    simp only [sub_zero] at htri
    linarith [ex2N4_J1_err c b]
  have hJ0zB : ∀ c b : Fin 3, |t1Ex2N4J0Z.toMatrix c b / (t1Ex2N4SQ : ℝ)| ≤ (1 : ℝ) := by
    intro c b
    have hz : |t1Ex2N4J0Z.entry c b| ≤ t1Ex2N4SQ := by fin_cases c <;> fin_cases b <;> decide
    rw [abs_div, abs_of_pos (by norm_num [t1_ex2N4_S_Q_eq] : (0 : ℝ) < (t1Ex2N4SQ : ℝ))]
    refine div_le_of_le_mul₀ (by norm_num [t1_ex2N4_S_Q_eq]) (by norm_num) ?_
    rw [show t1Ex2N4J0Z.toMatrix c b = (t1Ex2N4J0Z.entry c b : ℝ) from rfl]
    exact_mod_cast hz
  have hJ1zB : ∀ c b : Fin 3, |t1Ex2N4J1Z.toMatrix c b / (t1Ex2N4SQ : ℝ)| ≤ (1 : ℝ) := by
    intro c b
    have hz : |t1Ex2N4J1Z.entry c b| ≤ t1Ex2N4SQ := by fin_cases c <;> fin_cases b <;> decide
    rw [abs_div, abs_of_pos (by norm_num [t1_ex2N4_S_Q_eq] : (0 : ℝ) < (t1Ex2N4SQ : ℝ))]
    refine div_le_of_le_mul₀ (by norm_num [t1_ex2N4_S_Q_eq]) (by norm_num) ?_
    rw [show t1Ex2N4J1Z.toMatrix c b = (t1Ex2N4J1Z.entry c b : ℝ) from rfl]
    exact_mod_cast hz
  have hK1 : ∀ j : Fin 4,
      |gainK1 ex2A ex2B example2K ex2D 4 0 j -
        (intVecGet t1Ex2N4K1Z j.val : ℝ) / (t1SK : ℝ)| ≤ (1 : ℝ) / 10 ^ 14 := by
    intro j
    have hev := evalGainK1_sub_abs_le (A := ex2A) (B := ex2B)
      (B_z := ex2BZ) (S_B := 1) (by decide) hB hMB
      (K := example2K) (K_z := ex2KZ) (S_K := ex2SY) (by decide)
      ex2_K_entry_abs_le ex2_K_abs_le_17
      (D := ex2D) (N := 4) (L := 2) (by norm_num [ex2D_eq]) (by decide) (by decide)
      (Eδ := NormedSpace.exp ((1 / 12 : ℝ) • ex2A))
      (J0 := subdivJ0 ex2A (1 / 12 : ℝ)) (J1 := subdivJ1 ex2A (1 / 12 : ℝ))
      (by rw [hstep]) (by rw [hstep]) (by rw [hstep])
      t1Ex2N4Qs t1Ex2N4J0Z t1Ex2N4J1Z (S_Q := t1Ex2N4SQ) (by decide)
      (ε_Q := (1 : ℝ) / 10 ^ 22) (ε_J := (1 : ℝ) / 10 ^ 25) (B_Q := 3) (M_J := 1)
      (fun m hm ↦ by
        have hm7 : m < 7 := by omega
        simpa [hstep] using ex2N4_qs_err m hm7)
      (fun m hm ↦ hQB m (by omega))
      (by simpa [hstep] using ex2N4_J0_err)
      (by simpa [hstep] using ex2N4_J1_err)
      (by simpa [hstep] using hJ0B)
      (by simpa [hstep] using hJ1B)
      hJ0zB hJ1zB j
    have hnum : (List.range 4).all (fun j' ↦
        if hj : j' < 4 then
          decide (|evalGainK1Num ex2KZ ex2BZ 4 2 t1Ex2N4Qs
            t1Ex2N4J0Z t1Ex2N4J1Z ⟨j', hj⟩ * t1SK -
            intVecGet t1Ex2N4K1Z j' * (ex2SY * 1 * t1Ex2N4SQ * t1Ex2N4SQ * 2)| *
            10 ^ 16 ≤
            1 * ((ex2SY * 1 * t1Ex2N4SQ * t1Ex2N4SQ * 2) * t1SK))
        else true) = true := by decide
    simp only [List.all_eq_true] at hnum
    have hj := hnum j.val (List.mem_range.mpr j.isLt)
    simp only [j.isLt, ↓reduceDIte] at hj
    have hjR := abs_div_sub_div_le_of_intCheck
      (by decide : (0 : Int) < ex2SY * 1 * t1Ex2N4SQ * t1Ex2N4SQ * 2)
      (by decide : (0 : Int) < t1SK) (by decide : (0 : Int) < 10 ^ 16) hj
    have hcast : ((ex2SY : ℝ) * ((1 : Int) : ℝ) * (t1Ex2N4SQ : ℝ) *
        (t1Ex2N4SQ : ℝ) * ((2 : ℕ) : ℝ)) =
        ((ex2SY * 1 * t1Ex2N4SQ * t1Ex2N4SQ * 2 : Int) : ℝ) := by
      push_cast; ring
    rw [hcast] at hev
    have htri := abs_sub_le (gainK1 ex2A ex2B example2K ex2D 4 0 j)
      ((evalGainK1Num ex2KZ ex2BZ 4 2 t1Ex2N4Qs t1Ex2N4J0Z t1Ex2N4J1Z j : ℝ) /
        ((ex2SY * 1 * t1Ex2N4SQ * t1Ex2N4SQ * 2 : Int) : ℝ))
      ((intVecGet t1Ex2N4K1Z j.val : ℝ) / (t1SK : ℝ))
    have hnum14 : 3 * ((2 : ℕ) : ℝ) * 27 * ((1 : ℝ) / 10 ^ 17 * 1 * 3 * 1 +
          17 * 1 * ((1 : ℝ) / 10 ^ 22 * 1 + 3 * ((1 : ℝ) / 10 ^ 25))) +
        ((1 : Int) : ℝ) / ((10 ^ 16 : Int) : ℝ) ≤ (1 : ℝ) / 10 ^ 14 := by
      norm_num
    exact (htri.trans (add_le_add hev hjR)).trans hnum14
  have hK2 : ∀ b : Fin 3,
      |gainK2 ex2A example2K ex2D 0 b -
        (intVecGet t1Ex2N4K2Z b.val : ℝ) / (t1SK : ℝ)| ≤ (1 : ℝ) / 10 ^ 14 := by
    intro b
    have hQM : ∀ a c : Fin 3,
        |(NormedSpace.exp ((1 / 12 : ℝ) • ex2A) ^ ((4 - 1) * 2)) a c -
          (t1Ex2N4Qs.getD 6 Mat3Z.zero).toMatrix a c / (t1Ex2N4SQ : ℝ)| ≤
          (1 : ℝ) / 10 ^ 22 :=
      fun a c ↦ ex2N4_qs_err 6 (by omega) a c
    have hQMB : ∀ a c : Fin 3,
        |(t1Ex2N4Qs.getD 6 Mat3Z.zero).toMatrix a c / (t1Ex2N4SQ : ℝ)| ≤ (3 : ℝ) :=
      fun a c ↦ hQB 6 (by omega) a c
    have hev := evalGainK2_sub_abs_le (A := ex2A)
      (K := example2K) (K_z := ex2KZ) (S_K := ex2SY) (by decide)
      ex2_K_entry_abs_le ex2_K_abs_le_17
      (D := ex2D) (N := 4) (L := 2) (by decide) (by decide)
      (Eδ := NormedSpace.exp ((1 / 12 : ℝ) • ex2A)) (by rw [hstep])
      (t1Ex2N4Qs.getD 6 Mat3Z.zero) (S_Q := t1Ex2N4SQ) (by decide)
      hQM hQMB b
    have hnum : (List.range 3).all (fun b' ↦
        if hb : b' < 3 then
          decide (|evalGainK2Num ex2KZ (t1Ex2N4Qs.getD 6 Mat3Z.zero) ⟨b', hb⟩ * t1SK -
            intVecGet t1Ex2N4K2Z b' * (ex2SY * t1Ex2N4SQ)| * 10 ^ 16 ≤
            1 * ((ex2SY * t1Ex2N4SQ) * t1SK))
        else true) = true := by decide
    simp only [List.all_eq_true] at hnum
    have hb := hnum b.val (List.mem_range.mpr b.isLt)
    simp only [b.isLt, ↓reduceDIte] at hb
    have hbR := abs_div_sub_div_le_of_intCheck (by decide : (0 : Int) < ex2SY * t1Ex2N4SQ)
      (by decide : (0 : Int) < t1SK) (by decide : (0 : Int) < 10 ^ 16) hb
    have hcast : ((ex2SY : ℝ) * (t1Ex2N4SQ : ℝ)) = ((ex2SY * t1Ex2N4SQ : Int) : ℝ) := by
      push_cast; ring
    rw [hcast] at hev
    have htri := abs_sub_le (gainK2 ex2A example2K ex2D 0 b)
      ((evalGainK2Num ex2KZ (t1Ex2N4Qs.getD 6 Mat3Z.zero) b : ℝ) /
        ((ex2SY * t1Ex2N4SQ : Int) : ℝ))
      ((intVecGet t1Ex2N4K2Z b.val : ℝ) / (t1SK : ℝ))
    have hnum14 : 3 * ((1 : ℝ) / 10 ^ 17 * 3 + 17 * ((1 : ℝ) / 10 ^ 22)) +
        ((1 : Int) : ℝ) / ((10 ^ 16 : Int) : ℝ) ≤ (1 : ℝ) / 10 ^ 14 := by
      norm_num
    exact (htri.trans (add_le_add hev hbR)).trans hnum14
  obtain ⟨P, hPpos, hPeq⟩ := augPosDef_of_intGramAddDiag (n := 3) (N := 4) (l := 5)
    t1Ex2N4LP t1Ex2N4PZ t1SP (by decide) (by decide) (by decide) (by decide)
  refine ⟨P, 1, hPpos, zero_lt_one, ?_⟩
  have hPB : ∀ x y : AugIdx 3 4 5, |P x y| ≤ (34672 : ℝ) := by
    intro x y
    rw [hPeq x y, abs_div, abs_of_pos (by norm_num [t1_S_P_eq] : (0 : ℝ) < (t1SP : ℝ))]
    refine div_le_of_le_mul₀ (by norm_num [t1_S_P_eq]) (by norm_num) ?_
    exact_mod_cast allIntMatAbsLe_spec
      (by decide : allIntMatAbsLe t1Ex2N4PZ (34672 * t1SP) = true)
      (by decide) (augIdxEquiv 3 4 5 x).val (augIdxEquiv 3 4 5 y).val
  have hKB : ∀ x : AugIdx 3 4 5,
      |barKOfGains 5
        (Matrix.of fun (_ : Fin 1) (j : Fin 4) ↦
          (intVecGet t1Ex2N4K1Z j.val : ℝ) / (t1SK : ℝ))
        (Matrix.of fun (_ : Fin 1) (i : Fin 3) ↦
          (intVecGet t1Ex2N4K2Z i.val : ℝ) / (t1SK : ℝ))
        0 x| ≤ (48 : ℝ) := by
    intro x
    have hSKpos : (0 : ℝ) < (t1SK : ℝ) := by norm_num [t1_S_K_eq]
    rcases x with (i | j) | k
    · simp only [barKOfGains_inl_inl, Matrix.of_apply, abs_div, abs_of_pos hSKpos]
      refine div_le_of_le_mul₀ hSKpos.le (by norm_num) ?_
      exact_mod_cast isIntListAbsLe_spec
        (by decide : isIntListAbsLe t1Ex2N4K2Z (48 * t1SK) = true) (by decide) i.val
    · simp only [barKOfGains_inl_inr, Matrix.of_apply, abs_div, abs_of_pos hSKpos]
      refine div_le_of_le_mul₀ hSKpos.le (by norm_num) ?_
      exact_mod_cast isIntListAbsLe_spec
        (by decide : isIntListAbsLe t1Ex2N4K1Z (48 * t1SK) = true) (by decide) j.val
    · simp [barKOfGains_inr]
  refine posDef_negLambda_of_intCheck (by decide) [[2, 0, 1], [1, -2, -2], [0, 1, -1]]
    (by decide) ex2_A_int_eq [0, 0, 1] (by decide) ex2_B_int_eq
    (show ex2D = ((1 : Int) : ℝ) / ((2 : Int) : ℝ) by norm_num [ex2D_eq])
    (by decide) (by decide) example2K t1Ex2N4EinvZ (S_E := t1Ex2N4SE)
    (by decide) (by decide)
    t1Ex2N4K1Z t1Ex2N4K2Z (by decide) P hPpos.1 t1Ex2N4PZ (by decide) hPeq
    (by norm_num) hK1 hK2
    (matrixEdInv_col_abs_le (by decide)
      (show ex2D = ((1 : Int) : ℝ) / ((2 : Int) : ℝ) by norm_num [ex2D_eq])
      (by decide) (by decide) t1Ex2N4EinvZ (S_E := t1Ex2N4SE)
      (by decide) (by decide) 21 (by decide))
    hPB hKB t1Ex2N4DeltaL t1Ex2N4ErrL (by decide) (by decide)
    t1Ex2N4LL t1Ex2N4ML (by decide) (by decide) (by decide) (by decide) ?_
  norm_num [ex2D_eq, t1_ex2_N4_S_E_eq, t1_S_K_eq, t1_S_P_eq, t1_ex2_N4_delta_L_eq,
    t1_ex2_N4_err_L_eq]

end Papers.arxiv_2512_02579
