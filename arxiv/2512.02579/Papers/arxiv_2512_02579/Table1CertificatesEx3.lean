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

public import Papers.arxiv_2512_02579.ClosedLoopStability
import Papers.arxiv_2512_02579.Table1Checkers
import Papers.arxiv_2512_02579.Table1TablesEx3P
import Papers.arxiv_2512_02579.Table1TablesEx3Q
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Certified Closed-Loop Table I LMI Feasibility for Example 3 (`N = 4, 5, 6`)

This module proves full closed-loop LMI feasibility
(`∃ P α, P.PosDef ∧ 0 < α ∧ (-matrixLambda A B K D N l P α).PosDef`)
for all three Table I benchmark configurations of the unstable CSTR plant in Example 3
(`N = 4, 5, 6` with `l = 5, 5, 7`) from Section V.C of Toledo-Zucco, Gouaisbaut, and Chapput
(arXiv:2512.02579v1).
-/

public section

namespace Papers.arxiv_2512_02579

open Finset Matrix

/-! ### 1. Example 3 Plant and Controller Constants -/

/-- Open-loop CSTR state matrix $A \in \mathbb{R}^{3 \times 3}$ for Example 3. -/
@[expose] noncomputable def ex3A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-9.3310, -4.2220, 2.1521], ![4, 0, 0], ![0, 4, 0]]

/-- CSTR input matrix $B = [0.0625, 0, 0]^\top$ for Example 3. -/
@[expose] noncomputable def ex3B : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of ![![0.0625], ![0], ![0]]

/-- Constant input delay $D = 1.65$ for Example 3. -/
@[expose] noncomputable def ex3D : ℝ := 1.65

/-- Pole-placement state-feedback gain $K$ for Example 3. -/
@[expose] noncomputable def ex3K : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of ![![101.296, 54.552, -36.9336]]

/-- Integer-scaled ($10^4$) list representation of `ex3A`. -/
@[expose] def ex3AList : List (List Int) :=
  [[-93310, -42220, 21521], [40000, 0, 0], [0, 40000, 0]]

/-- Normalized integer list representation $[1, 0, 0]$ of `ex3B / 0.0625`. -/
@[expose] def ex3BList : List Int := [1, 0, 0]

/-- Integer-scaled ($10^4$) function representation of `ex3B`. -/
@[expose] def ex3BFn : Fin 3 → Int
  | 0 => 625
  | _ => 0

/-- Integer-scaled ($10^4$) function representation of `ex3K`. -/
@[expose] def ex3KFn : Fin 3 → Int
  | 0 => 1012960
  | 1 => 545520
  | 2 => -369336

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

private theorem matrixLambdaOfGains_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (D : ℝ) (N l : ℕ)
    (K1 : Matrix (Fin 1) (Fin N) ℝ) (K2 : Matrix (Fin 1) (Fin n) ℝ)
    (P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ) (α : ℝ) :
    matrixLambdaOfGains A B D N l K1 K2 P α =
      Matrix.fromBlocks (matrixPsiOfGains A D N l K1 K2 P α) (P * mathcalB2 B N l)
        ((mathcalB2 B N l)ᵀ * P) (Matrix.of fun _ _ ↦ -α) := rfl

private theorem tildeAdOfGains_eq {N : ℕ} (D : ℝ) (K1 : Matrix (Fin 1) (Fin N) ℝ) :
    tildeAdOfGains D K1 = (matrixEd D N)⁻¹ * (matrixAd N + matrixBd N * K1) := rfl

private theorem tildeBdOfGains_eq {n N : ℕ} (D : ℝ) (K2 : Matrix (Fin 1) (Fin n) ℝ) :
    tildeBdOfGains D K2 = (matrixEd D N)⁻¹ * (matrixBd N * K2) := rfl

private theorem matrixBd_eq (N : ℕ) :
    matrixBd N = Matrix.of fun i _ ↦ if i.val + 1 = N then 1 else 0 := rfl

private theorem mathcalAOfGains_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : ℝ) (N l : ℕ)
    (K1 : Matrix (Fin 1) (Fin N) ℝ) (K2 : Matrix (Fin 1) (Fin n) ℝ) :
    mathcalAOfGains A D N l K1 K2 =
      Matrix.fromBlocks
        (Matrix.fromBlocks A 0 (tildeBdOfGains D K2) (tildeAdOfGains D K1))
        0 0 (-(1 / D) • matrixM l) := rfl

private theorem matrixPsiOfGains_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : ℝ) (N l : ℕ)
    (K1 : Matrix (Fin 1) (Fin N) ℝ) (K2 : Matrix (Fin 1) (Fin n) ℝ)
    (P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ) (α : ℝ) :
    matrixPsiOfGains A D N l K1 K2 P α =
      (mathcalAOfGains A D N l K1 K2)ᵀ * P + P * (mathcalAOfGains A D N l K1 K2) +
        (α * (1 + D)) • ((barKOfGains l K1 K2)ᵀ * (barKOfGains l K1 K2)) -
        (α / D) • (barQ n N l) +
        P * (mathcalB1 n N l) * (barKOfGains l K1 K2) +
        (barKOfGains l K1 K2)ᵀ * (mathcalB1 n N l)ᵀ * P := rfl

private theorem isIntMatDiffLe_eq (m : ℕ) (M1 M2 : List (List Int)) (err : Int) :
    isIntMatDiffLe m M1 M2 err =
      (List.range m).all fun i ↦
        (List.range m).all fun j ↦
          decide (|intMatGet M1 i j - intMatGet M2 i j| ≤ err) := rfl

private theorem intMatGet_eq (M : List (List Int)) (i j : ℕ) :
    intMatGet M i j = (M.getD i []).getD j 0 := rfl

private theorem intVecGet_eq (v : List Int) (i : ℕ) :
    intVecGet v i = v.getD i 0 := rfl

private theorem mat3Z_entry_eq (M : Mat3Z) :
    M.entry = fun
      | 0, 0 => M.m00 | 0, 1 => M.m01 | 0, 2 => M.m02
      | 1, 0 => M.m10 | 1, 1 => M.m11 | 1, 2 => M.m12
      | 2, 0 => M.m20 | 2, 1 => M.m21 | 2, 2 => M.m22 := rfl

private theorem mat3Z_toMatrix_apply (M : Mat3Z) (i j : Fin 3) :
    M.toMatrix i j = (M.entry i j : ℝ) := rfl

private theorem meshStep_eq (D : ℝ) (N : ℕ) :
    meshStep D N = D / ((N : ℝ) - 1) := rfl

private theorem t1_ex3_A_z_eq :
    t1Ex3AZ = ⟨-93310, -42220, 21521, 40000, 0, 0, 0, 40000, 0⟩ := rfl
private theorem t1_ex3_S_Q_eq : t1Ex3SQ = 10 ^ 30 := rfl
private theorem t1_ex3_S_K_eq : t1Ex3SK = 10 ^ 18 := rfl
private theorem t1_ex3_11_100_qs_length : t1Ex311Div100qs.length = 16 := rfl
private theorem t1_ex3_11_80_qs_length : t1Ex311Div80qs.length = 13 := rfl
private theorem t1_ex3_N4_S_E_eq : t1Ex3N4SE = 45 := rfl
private theorem t1_ex3_N4_delta_L_eq :
    t1Ex3N4DeltaL = 4752000000000000000000000000000000000000000000000000000000 := rfl
private theorem t1_ex3_N4_err_L_eq :
    t1Ex3N4ErrL = 6526770141184986704610183015789128 := rfl
private theorem t1_ex3_N5_S_E_eq : t1Ex3N5SE = 168 := rfl
private theorem t1_ex3_N5_delta_L_eq :
    t1Ex3N5DeltaL = 17740800000000000000000000000000000000000000000000000000000 := rfl
private theorem t1_ex3_N5_err_L_eq :
    t1Ex3N5ErrL = 30696652291543920891695848217535932 := rfl
private theorem t1_ex3_N6_S_E_eq : t1Ex3N6SE = 627 := rfl
private theorem t1_ex3_N6_delta_L_eq :
    t1Ex3N6DeltaL = 66211200000000000000000000000000000000000000000000000000000 := rfl
private theorem t1_ex3_N6_err_L_eq :
    t1Ex3N6ErrL = 46143470524257770997915080012758921 := rfl

/-! ### 2. Column-Sum `E_d⁻¹` Perturbation Checker and Gram Positivity Helpers -/

private lemma abs_barK_diff_le' {n N l : ℕ}
    {K1 K1' : Matrix (Fin 1) (Fin N) ℝ} {K2 K2' : Matrix (Fin 1) (Fin n) ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (h1 : ∀ j : Fin N, |K1 0 j - K1' 0 j| ≤ ε)
    (h2 : ∀ i : Fin n, |K2 0 i - K2' 0 i| ≤ ε) (idx : AugIdx n N l) :
    |barKOfGains l K1 K2 0 idx - barKOfGains l K1' K2' 0 idx| ≤ ε := by
  rcases idx with (i | j) | k
  · simpa [barKOfGains_inl_inl] using h2 i
  · simpa [barKOfGains_inl_inr] using h1 j
  · simp [barKOfGains_inr, hε]

private lemma vecLD_abs_sum_le' (l : ℕ) :
    ∑ k : Fin l, |vecLD l k 0| ≤ (l : ℝ) ^ 2 := by
  have h1 : ∑ k : Fin l, |vecLD l k 0| = (l : ℝ) := by
    simp [vecLD_apply]
  rw [h1]
  have hnat : l ≤ l ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) l
  exact_mod_cast hnat

private lemma abs_matrixLambdaOfGains_sub_le_colSum {n N l : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ) (D : ℝ)
    (K1 K1' : Matrix (Fin 1) (Fin N) ℝ) (K2 K2' : Matrix (Fin 1) (Fin n) ℝ)
    (P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ) (α : ℝ)
    {ε M_Esum M_P M_K : ℝ} (hε : 0 ≤ ε)
    (h1 : ∀ j : Fin N, |K1 0 j - K1' 0 j| ≤ ε)
    (h2 : ∀ i : Fin n, |K2 0 i - K2' 0 i| ≤ ε)
    (hEsum : ∑ j : Fin N, |(matrixEd D N)⁻¹ j ⟨N - 1, by omega⟩| ≤ M_Esum)
    (hP : ∀ r c : AugIdx n N l, |P r c| ≤ M_P)
    (hK : ∀ idx : AugIdx n N l, |barKOfGains l K1' K2' 0 idx| ≤ M_K)
    (r c : LambdaIdx n N l) :
    |(-matrixLambdaOfGains A B D N l K1 K2 P α) r c -
        (-matrixLambdaOfGains A B D N l K1' K2' P α) r c| ≤
      ε * (2 * M_Esum * M_P + |α * (1 + D)| * (2 * M_K + ε) + 2 * M_P * (l : ℝ) ^ 2) := by
  have hM_E0 : 0 ≤ M_Esum := le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hEsum
  have hM_P0 : 0 ≤ M_P := le_trans (abs_nonneg _) (hP (Sum.inl (Sum.inr ⟨0, by omega⟩))
    (Sum.inl (Sum.inr ⟨0, by omega⟩)))
  have hM_K0 : 0 ≤ M_K := le_trans (abs_nonneg _) (hK (Sum.inl (Sum.inr ⟨0, by omega⟩)))
  rcases r with r | r <;> rcases c with c | c
  · simp only [Matrix.neg_apply, matrixLambdaOfGains_eq, Matrix.fromBlocks_apply₁₁, neg_sub_neg]
    rw [abs_sub_comm]
    have hAd_diff : ∀ j₁ j₂ : Fin N,
        |tildeAdOfGains D K1 j₁ j₂ - tildeAdOfGains D K1' j₁ j₂| ≤
          |(matrixEd D N)⁻¹ j₁ ⟨N - 1, by omega⟩| * ε := by
      intro j₁ j₂
      rw [tildeAdOfGains_eq, tildeAdOfGains_eq]
      have heq : ((matrixEd D N)⁻¹ * (matrixAd N + matrixBd N * K1)) j₁ j₂ -
          ((matrixEd D N)⁻¹ * (matrixAd N + matrixBd N * K1')) j₁ j₂ =
          (matrixEd D N)⁻¹ j₁ ⟨N - 1, by omega⟩ * (K1 0 j₂ - K1' 0 j₂) := by
        simp only [Matrix.mul_apply, Matrix.add_apply, matrixBd_eq, Matrix.of_apply]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨N - 1, by omega⟩]
        · have hN1 : (N - 1) + 1 = N := by omega
          simp [hN1]; ring
        · intro b _ hne
          have hb0 : b.val ≠ N - 1 := fun hval ↦ hne (Fin.ext hval)
          have hb : b.val + 1 ≠ N := by omega
          simp [hb]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [heq, abs_mul]
      exact mul_le_mul_of_nonneg_left (h1 j₂) (abs_nonneg _)
    have hBd_diff : ∀ (j : Fin N) (i : Fin n),
        |tildeBdOfGains D K2 j i - tildeBdOfGains D K2' j i| ≤
          |(matrixEd D N)⁻¹ j ⟨N - 1, by omega⟩| * ε := by
      intro j i
      rw [tildeBdOfGains_eq, tildeBdOfGains_eq]
      have heq : ((matrixEd D N)⁻¹ * (matrixBd N * K2)) j i -
          ((matrixEd D N)⁻¹ * (matrixBd N * K2')) j i =
          (matrixEd D N)⁻¹ j ⟨N - 1, by omega⟩ * (K2 0 i - K2' 0 i) := by
        simp only [Matrix.mul_apply, matrixBd_eq, Matrix.of_apply]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨N - 1, by omega⟩]
        · have hN1 : (N - 1) + 1 = N := by omega
          simp [hN1]; ring
        · intro b _ hne
          have hb0 : b.val ≠ N - 1 := fun hval ↦ hne (Fin.ext hval)
          have hb : b.val + 1 ≠ N := by omega
          simp [hb]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [heq, abs_mul]
      exact mul_le_mul_of_nonneg_left (h2 i) (abs_nonneg _)
    have hA_diff_row : ∀ r' c' : AugIdx n N l,
        |mathcalAOfGains A D N l K1 K2 r' c' - mathcalAOfGains A D N l K1' K2' r' c'| ≤
          match r' with
          | Sum.inl (Sum.inr j) => |(matrixEd D N)⁻¹ j ⟨N - 1, by omega⟩| * ε
          | _ => 0 := by
      intro r' c'
      rcases r' with (i | j) | k <;> rcases c' with (i' | j') | k'
      · simp [mathcalAOfGains_eq]
      · simp [mathcalAOfGains_eq]
      · simp [mathcalAOfGains_eq]
      · simpa [mathcalAOfGains_eq] using hBd_diff j i'
      · simpa [mathcalAOfGains_eq] using hAd_diff j j'
      · simp only [mathcalAOfGains_eq, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, sub_zero,
          abs_zero]
        exact mul_nonneg (abs_nonneg _) hε
      · simp [mathcalAOfGains_eq]
      · simp [mathcalAOfGains_eq]
      · simp [mathcalAOfGains_eq]
    have hAP1 : |((mathcalAOfGains A D N l K1 K2)ᵀ * P) r c -
        ((mathcalAOfGains A D N l K1' K2')ᵀ * P) r c| ≤ M_Esum * M_P * ε := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_sub_distrib, ← sub_mul]
      calc |∑ x : AugIdx n N l,
            (mathcalAOfGains A D N l K1 K2 x r - mathcalAOfGains A D N l K1' K2' x r) * P x c|
        _ ≤ ∑ x : AugIdx n N l,
              |(mathcalAOfGains A D N l K1 K2 x r - mathcalAOfGains A D N l K1' K2' x r) *
                P x c| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : AugIdx n N l,
              (match x with
              | Sum.inl (Sum.inr j) => |(matrixEd D N)⁻¹ j ⟨N - 1, by omega⟩| * ε * M_P
              | _ => 0) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [abs_mul]
            rcases x with (i | j) | k
            · have h0 := hA_diff_row (Sum.inl (Sum.inl i)) r
              simp only [abs_nonpos_iff] at h0; simp [h0]
            · exact mul_le_mul (hA_diff_row (Sum.inl (Sum.inr j)) r) (hP _ c)
                (abs_nonneg _) (mul_nonneg (abs_nonneg _) hε)
            · have h0 := hA_diff_row (Sum.inr k) r
              simp only [abs_nonpos_iff] at h0; simp [h0]
        _ = (∑ j : Fin N, |(matrixEd D N)⁻¹ j ⟨N - 1, by omega⟩|) * ε * M_P := by
            simp only [Fintype.sum_sum_type, Finset.sum_const_zero, zero_add, add_zero]
            simp only [← Finset.sum_mul]
        _ ≤ M_Esum * M_P * ε := by
            have h1' := mul_le_mul_of_nonneg_right hEsum (mul_nonneg hε hM_P0)
            linarith
    have hAP2 : |(P * mathcalAOfGains A D N l K1 K2) r c -
        (P * mathcalAOfGains A D N l K1' K2') r c| ≤ M_Esum * M_P * ε := by
      simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib, ← mul_sub]
      calc |∑ x : AugIdx n N l,
            P r x * (mathcalAOfGains A D N l K1 K2 x c - mathcalAOfGains A D N l K1' K2' x c)|
        _ ≤ ∑ x : AugIdx n N l,
              |P r x * (mathcalAOfGains A D N l K1 K2 x c -
                mathcalAOfGains A D N l K1' K2' x c)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : AugIdx n N l,
              (match x with
              | Sum.inl (Sum.inr j) => M_P * (|(matrixEd D N)⁻¹ j ⟨N - 1, by omega⟩| * ε)
              | _ => 0) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [abs_mul]
            rcases x with (i | j) | k
            · have h0 := hA_diff_row (Sum.inl (Sum.inl i)) c
              simp only [abs_nonpos_iff] at h0; simp [h0]
            · exact mul_le_mul (hP r _) (hA_diff_row (Sum.inl (Sum.inr j)) c)
                (abs_nonneg _) hM_P0
            · have h0 := hA_diff_row (Sum.inr k) c
              simp only [abs_nonpos_iff] at h0; simp [h0]
        _ = M_P * ((∑ j : Fin N, |(matrixEd D N)⁻¹ j ⟨N - 1, by omega⟩|) * ε) := by
            simp only [Fintype.sum_sum_type, Finset.sum_const_zero, zero_add, add_zero]
            simp only [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ M_Esum * M_P * ε := by
            have h1' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEsum hε) hM_P0
            linarith
    have hKK : |((α * (1 + D)) • ((barKOfGains l K1 K2)ᵀ * barKOfGains l K1 K2)) r c -
        ((α * (1 + D)) • ((barKOfGains l K1' K2')ᵀ * barKOfGains l K1' K2')) r c| ≤
        |α * (1 + D)| * (2 * M_K + ε) * ε := by
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      have hre : (α * (1 + D)) * (barKOfGains l K1 K2 0 r * barKOfGains l K1 K2 0 c) -
          (α * (1 + D)) * (barKOfGains l K1' K2' 0 r * barKOfGains l K1' K2' 0 c) =
          (α * (1 + D)) *
            ((barKOfGains l K1 K2 0 r - barKOfGains l K1' K2' 0 r) * barKOfGains l K1' K2' 0 c +
              barKOfGains l K1 K2 0 r * (barKOfGains l K1 K2 0 c - barKOfGains l K1' K2' 0 c)) := by
        ring
      rw [hre, abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have d_r := abs_barK_diff_le' hε h1 h2 r
      have d_c := abs_barK_diff_le' hε h1 h2 c
      have hbr : |barKOfGains l K1 K2 0 r| ≤ M_K + ε := by
        have htri : |barKOfGains l K1 K2 0 r| ≤
            |barKOfGains l K1 K2 0 r - barKOfGains l K1' K2' 0 r| +
              |barKOfGains l K1' K2' 0 r| := by
          simpa using abs_add_le (barKOfGains l K1 K2 0 r - barKOfGains l K1' K2' 0 r)
            (barKOfGains l K1' K2' 0 r)
        linarith [hK r]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have t1 := mul_le_mul d_r (hK c) (abs_nonneg _) hε
      have t2 := mul_le_mul hbr d_c (abs_nonneg _) (by positivity)
      linarith
    have hPB1 : |(P * mathcalB1 n N l * barKOfGains l K1 K2) r c -
        (P * mathcalB1 n N l * barKOfGains l K1' K2') r c| ≤ M_P * (l : ℝ) ^ 2 * ε := by
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton, ← mul_sub]
      rw [abs_mul]
      have hPB_bound : |(P * mathcalB1 n N l) r 0| ≤ M_P * (l : ℝ) ^ 2 := by
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, mathcalB1_inl, mul_zero,
          Finset.sum_const_zero, zero_add, mathcalB1_inr]
        calc |∑ k : Fin l, P r (Sum.inr k) * vecLD l k 0|
          _ ≤ ∑ k : Fin l, |P r (Sum.inr k) * vecLD l k 0| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin l, M_P * |vecLD l k 0| := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hP r (Sum.inr k)) (abs_nonneg _)
          _ = M_P * ∑ k : Fin l, |vecLD l k 0| := (Finset.mul_sum _ _ _).symm
          _ ≤ M_P * (l : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (vecLD_abs_sum_le' l) hM_P0
      exact mul_le_mul hPB_bound (abs_barK_diff_le' hε h1 h2 c) (abs_nonneg _) (by positivity)
    have hPB2 : |((barKOfGains l K1 K2)ᵀ * (mathcalB1 n N l)ᵀ * P) r c -
        ((barKOfGains l K1' K2')ᵀ * (mathcalB1 n N l)ᵀ * P) r c| ≤ M_P * (l : ℝ) ^ 2 * ε := by
      have heq : ∀ K_g1 K_g2,
          ((barKOfGains l K_g1 K_g2)ᵀ * (mathcalB1 n N l)ᵀ * P) r c =
          (Pᵀ * mathcalB1 n N l * barKOfGains l K_g1 K_g2) c r := fun K_g1 K_g2 ↦ by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [heq K1 K2, heq K1' K2']
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton, ← mul_sub]
      rw [abs_mul]
      have hPB_bound : |(Pᵀ * mathcalB1 n N l) c 0| ≤ M_P * (l : ℝ) ^ 2 := by
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, mathcalB1_inl, mul_zero,
          Finset.sum_const_zero, zero_add, mathcalB1_inr, Matrix.transpose_apply]
        calc |∑ k : Fin l, P (Sum.inr k) c * vecLD l k 0|
          _ ≤ ∑ k : Fin l, |P (Sum.inr k) c * vecLD l k 0| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin l, M_P * |vecLD l k 0| := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hP (Sum.inr k) c) (abs_nonneg _)
          _ = M_P * ∑ k : Fin l, |vecLD l k 0| := (Finset.mul_sum _ _ _).symm
          _ ≤ M_P * (l : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (vecLD_abs_sum_le' l) hM_P0
      exact mul_le_mul hPB_bound (abs_barK_diff_le' hε h1 h2 r) (abs_nonneg _) (by positivity)
    rw [matrixPsiOfGains_eq, matrixPsiOfGains_eq]
    dsimp only [Matrix.add_apply, Matrix.sub_apply]
    have hsplit : ∀ a1 a2 a3 a4 a5 a6 b1 b2 b3 b5 b6 : ℝ,
        (a1 + a2 + a3 - a4 + a5 + a6) - (b1 + b2 + b3 - a4 + b5 + b6) =
          (a1 - b1) + (a2 - b2) + (a3 - b3) + (a5 - b5) + (a6 - b6) :=
        fun _ _ _ _ _ _ _ _ _ _ _ ↦ by ring
    have htri5 : ∀ x1 x2 x3 x4 x5 : ℝ,
        |x1 + x2 + x3 + x4 + x5| ≤ |x1| + |x2| + |x3| + |x4| + |x5| := fun x1 x2 x3 x4 x5 ↦ by
      linarith [abs_add_le (x1 + x2 + x3 + x4) x5, abs_add_le (x1 + x2 + x3) x4,
        abs_add_le (x1 + x2) x3, abs_add_le x1 x2]
    rw [hsplit]
    have hbound := htri5
      (((mathcalAOfGains A D N l K1 K2)ᵀ * P) r c -
        ((mathcalAOfGains A D N l K1' K2')ᵀ * P) r c)
      ((P * mathcalAOfGains A D N l K1 K2) r c -
        (P * mathcalAOfGains A D N l K1' K2') r c)
      (((α * (1 + D)) • ((barKOfGains l K1 K2)ᵀ * barKOfGains l K1 K2)) r c -
        ((α * (1 + D)) • ((barKOfGains l K1' K2')ᵀ * barKOfGains l K1' K2')) r c)
      ((P * mathcalB1 n N l * barKOfGains l K1 K2) r c -
        (P * mathcalB1 n N l * barKOfGains l K1' K2') r c)
      (((barKOfGains l K1 K2)ᵀ * (mathcalB1 n N l)ᵀ * P) r c -
        ((barKOfGains l K1' K2')ᵀ * (mathcalB1 n N l)ᵀ * P) r c)
    linarith [hbound, hAP1, hAP2, hKK, hPB1, hPB2, show ((M_Esum * M_P * ε +
      M_Esum * M_P * ε) + |α * (1 + D)| * (2 * M_K + ε) * ε) +
      M_P * (l : ℝ) ^ 2 * ε + M_P * (l : ℝ) ^ 2 * ε =
      ε * (2 * M_Esum * M_P + |α * (1 + D)| * (2 * M_K + ε) +
        2 * M_P * (l : ℝ) ^ 2) by ring]
  · suffices 0 ≤ ε * (2 * M_Esum * M_P + |α * (1 + D)| * (2 * M_K + ε) +
        2 * M_P * (l : ℝ) ^ 2) by
      simpa [matrixLambdaOfGains_eq] using this
    positivity
  · suffices 0 ≤ ε * (2 * M_Esum * M_P + |α * (1 + D)| * (2 * M_K + ε) +
        2 * M_P * (l : ℝ) ^ 2) by
      simpa [matrixLambdaOfGains_eq] using this
    positivity
  · suffices 0 ≤ ε * (2 * M_Esum * M_P + |α * (1 + D)| * (2 * M_K + ε) +
        2 * M_P * (l : ℝ) ^ 2) by
      simpa [matrixLambdaOfGains_eq] using this
    positivity

private lemma isIntMatDiffLe_spec' {m : ℕ} {M1 M2 : List (List Int)} {err : Int}
    (h : isIntMatDiffLe m M1 M2 err = true) {i j : ℕ} (hi : i < m) (hj : j < m) :
    |intMatGet M1 i j - intMatGet M2 i j| ≤ err := by
  simp only [isIntMatDiffLe_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact h i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)

private lemma posDef_negLambda_of_intCheck_colSum {n N l : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} (A_z : List (List Int)) {c_Anum c_Aden : Int} (hcA : 0 < c_Aden)
    (hA : ∀ i j : Fin n, A i j = (c_Anum : ℝ) * (intMatGet A_z i.val j.val : ℝ) / (c_Aden : ℝ))
    {B : Matrix (Fin n) (Fin 1) ℝ} (B_z : List Int) {c_Bnum c_Bden : Int} (hcB : 0 < c_Bden)
    (hB : ∀ i : Fin n, B i 0 = (c_Bnum : ℝ) * (intVecGet B_z i.val : ℝ) / (c_Bden : ℝ))
    {D : ℝ} {Dnum Dden : Int} (hD : D = (Dnum : ℝ) / (Dden : ℝ)) (hDn : 0 < Dnum) (hDd : 0 < Dden)
    (K : Matrix (Fin 1) (Fin n) ℝ)
    (Einv_z : List (List Int)) {S_E : Int} (hSE : 0 < S_E)
    (hEdinv : isEdInvInt N S_E Einv_z = true)
    (K1_z K2_z : List Int) {S_K : Int} (hSK : 0 < S_K)
    (P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ) (hPsymm : P.IsSymm)
    (P_z : List (List Int)) {S_P : Int} (hSP : 0 < S_P)
    (hP : ∀ x y : AugIdx n N l,
      P x y = (intMatGet P_z (augIdxEquiv n N l x).val (augIdxEquiv n N l y).val : ℝ) / (S_P : ℝ))
    {ε M_Esum M_P M_K : ℝ} (hε : 0 ≤ ε)
    (hK1 : ∀ j : Fin N,
      |gainK1 A B K D N 0 j - (intVecGet K1_z j.val : ℝ) / (S_K : ℝ)| ≤ ε)
    (hK2 : ∀ i : Fin n,
      |gainK2 A K D 0 i - (intVecGet K2_z i.val : ℝ) / (S_K : ℝ)| ≤ ε)
    (hEsum : ∑ j : Fin N, |(matrixEd D N)⁻¹ j ⟨N - 1, by omega⟩| ≤ M_Esum)
    (hPB : ∀ x y : AugIdx n N l, |P x y| ≤ M_P)
    (hKB : ∀ x : AugIdx n N l,
      |barKOfGains l
        (Matrix.of fun (_ : Fin 1) (j : Fin N) ↦ (intVecGet K1_z j.val : ℝ) / (S_K : ℝ))
        (Matrix.of fun (_ : Fin 1) (i : Fin n) ↦ (intVecGet K2_z i.val : ℝ) / (S_K : ℝ))
        0 x| ≤ M_K)
    (δ_L err_L : Int) (hδL : 0 < δ_L) (herrL : 0 ≤ err_L)
    (L_L M_L : List (List Int))
    (hLlen : L_L.length = n + N + l + 1) (hLcol : ∀ r ∈ L_L, r.length = n + N + l + 1)
    (hgram : isGramAddDiagRows δ_L L_L M_L = true)
    (hdiff : isIntMatDiffLe (n + N + l + 1)
      (evalNegLambdaNum n N l A_z c_Anum c_Aden B_z c_Bnum c_Bden
        Dnum Dden Einv_z S_E K1_z K2_z S_K P_z S_P) M_L err_L = true)
    (hgap : ((n + N + l + 1 : ℕ) : ℝ) * ((err_L : ℝ) /
        (((2 * Dnum * S_E * c_Aden * S_K) * S_P * Dden * S_K * c_Bden : Int) : ℝ) +
        ε * (2 * M_Esum * M_P + |1 * (1 + D)| * (2 * M_K + ε) +
          2 * M_P * (l : ℝ) ^ 2)) <
      (δ_L : ℝ) /
        (((2 * Dnum * S_E * c_Aden * S_K) * S_P * Dden * S_K * c_Bden : Int) : ℝ)) :
    (-matrixLambda A B K D N l P 1).PosDef := by
  let S_lam : Int := (2 * Dnum * S_E * c_Aden * S_K) * S_P * Dden * S_K * c_Bden
  have hSlam : 0 < S_lam := by dsimp only [S_lam]; positivity
  have hSlamR : (0 : ℝ) < (S_lam : ℝ) := by exact_mod_cast hSlam
  let K1' : Matrix (Fin 1) (Fin N) ℝ :=
    Matrix.of fun _ j ↦ (intVecGet K1_z j.val : ℝ) / (S_K : ℝ)
  let K2' : Matrix (Fin 1) (Fin n) ℝ :=
    Matrix.of fun _ i ↦ (intVecGet K2_z i.val : ℝ) / (S_K : ℝ)
  let M_ref_idx : Matrix (Fin (n + N + l + 1)) (Fin (n + N + l + 1)) ℝ :=
    Matrix.of fun i j ↦ (intMatGet M_L i.val j.val : ℝ) / (S_lam : ℝ)
  have hgram_idx := isGramAddDiagRows_lower δ_L S_lam hδL hSlam L_L M_L hLlen hLcol hgram
    M_ref_idx (fun _ _ ↦ rfl)
  let M_ref : Matrix (LambdaIdx n N l) (LambdaIdx n N l) ℝ :=
    fun r c ↦ M_ref_idx (lambdaIdxEquiv n N l r) (lambdaIdxEquiv n N l c)
  have hlow : ∀ v : LambdaIdx n N l → ℝ,
      ((δ_L : ℝ) / (S_lam : ℝ)) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M_ref *ᵥ v) := by
    intro v
    let w : Fin (n + N + l + 1) → ℝ := fun i ↦ v ((lambdaIdxEquiv n N l).symm i)
    have hw := hgram_idx.2 w
    have hvv : v ⬝ᵥ v = w ⬝ᵥ w := by
      simp only [dotProduct]
      rw [← Equiv.sum_comp (lambdaIdxEquiv n N l).symm]
    have hMv : v ⬝ᵥ (M_ref *ᵥ v) = w ⬝ᵥ (M_ref_idx *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [← Equiv.sum_comp (lambdaIdxEquiv n N l).symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Equiv.sum_comp (lambdaIdxEquiv n N l).symm]
      simp [M_ref, w]
    rw [hvv, hMv]; exact hw
  have hnum_eq := evalNegLambdaNum_eq (n := n) (N := N) (l := l) hN A_z hcA hA B_z hcB hB
    hD hDn hDd Einv_z hSE hEdinv (K1 := K1') K1_z (K2 := K2') K2_z hSK
    (fun _ ↦ rfl) (fun _ ↦ rfl) (P := P) P_z hSP hP
  have hnear : ∀ r c : LambdaIdx n N l,
      |(-matrixLambda A B K D N l P 1) r c - M_ref r c| ≤
        (err_L : ℝ) / (S_lam : ℝ) +
          ε * (2 * M_Esum * M_P + |1 * (1 + D)| * (2 * M_K + ε) +
            2 * M_P * (l : ℝ) ^ 2) := by
    intro r c
    rw [matrixLambda_eq_ofGains]
    have h1 := abs_matrixLambdaOfGains_sub_le_colSum (by omega : 1 ≤ N) A B D (gainK1 A B K D N) K1'
      (gainK2 A K D) K2' P 1 hε hK1 hK2 hEsum hPB hKB r c
    have h2 : |(-matrixLambdaOfGains A B D N l K1' K2' P 1) r c - M_ref r c| ≤
        (err_L : ℝ) / (S_lam : ℝ) := by
      rw [hnum_eq r c]
      dsimp only [M_ref, M_ref_idx, Matrix.of_apply, S_lam]
      rw [← sub_div, abs_div, abs_of_pos hSlamR]
      refine div_le_div_of_nonneg_right ?_ hSlamR.le
      have hd := isIntMatDiffLe_spec' hdiff (lambdaIdxEquiv n N l r).isLt
        (lambdaIdxEquiv n N l c).isLt
      exact_mod_cast hd
    have htri := abs_sub_le
      (-matrixLambdaOfGains A B D N l (gainK1 A B K D N) (gainK2 A K D) P 1 r c)
      (-matrixLambdaOfGains A B D N l K1' K2' P 1 r c) (M_ref r c)
    simp only [Matrix.neg_apply] at h1 h2
    exact (htri.trans (add_le_add h1 h2)).trans_eq (add_comm _ _)
  have hsymm : (-matrixLambda A B K D N l P 1).IsSymm := by
    have h := matrixLambda_isSymm A B K D N l hPsymm 1
    simpa [Matrix.IsSymm, Matrix.conjTranspose_neg] using congrArg Neg.neg h
  have hME0 : 0 ≤ M_Esum := le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hEsum
  have hMP0 : 0 ≤ M_P := le_trans (abs_nonneg _) (hPB (Sum.inl (Sum.inr ⟨0, by omega⟩))
    (Sum.inl (Sum.inr ⟨0, by omega⟩)))
  have hMK0 : 0 ≤ M_K := le_trans (abs_nonneg _) (hKB (Sum.inl (Sum.inr ⟨0, by omega⟩)))
  have hεtot : 0 ≤ (err_L : ℝ) / (S_lam : ℝ) +
      ε * (2 * M_Esum * M_P + |1 * (1 + D)| * (2 * M_K + ε) + 2 * M_P * (l : ℝ) ^ 2) := by
    have : 0 ≤ (err_L : ℝ) / (S_lam : ℝ) := div_nonneg (by exact_mod_cast herrL) hSlamR.le
    positivity
  have hpos_idx :
      (Matrix.of fun i j : Fin (n + N + l + 1) ↦
        (-matrixLambda A B K D N l P 1)
          ((lambdaIdxEquiv n N l).symm i) ((lambdaIdxEquiv n N l).symm j)).PosDef := by
    refine posDef_of_entrywise_near_posDefLower (M_ref := M_ref_idx) ?_ hεtot hgram_idx.2 ?_ hgap
    · ext i j
      have hs := hsymm.apply ((lambdaIdxEquiv n N l).symm i) ((lambdaIdxEquiv n N l).symm j)
      simpa [Matrix.conjTranspose_apply, star_trivial] using hs
    · intro i j
      simpa [M_ref, M_ref_idx] using
        hnear ((lambdaIdxEquiv n N l).symm i) ((lambdaIdxEquiv n N l).symm j)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  let w : Fin (n + N + l + 1) → ℝ := fun i ↦ v ((lambdaIdxEquiv n N l).symm i)
  have hw : w ≠ 0 := by
    intro h0; apply hv; ext r
    have hr := congr_fun h0 (lambdaIdxEquiv n N l r)
    simpa [w] using hr
  have hwpos := hpos_idx.dotProduct_mulVec_pos hw
  have heq : star v ⬝ᵥ ((-matrixLambda A B K D N l P 1) *ᵥ v) =
      star w ⬝ᵥ ((Matrix.of fun i j ↦ (-matrixLambda A B K D N l P 1)
        ((lambdaIdxEquiv n N l).symm i) ((lambdaIdxEquiv n N l).symm j)) *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial]
    rw [← Equiv.sum_comp (lambdaIdxEquiv n N l).symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp (lambdaIdxEquiv n N l).symm]
    simp [w]
  rw [heq]; exact hwpos

private lemma augPosDef_of_intGramAddDiag' {n N l : ℕ}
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
    rw [heq]; exact hpos

private lemma abs_div_sub_div_le_of_intCheck' {a b c d p q : Int}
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

private def t1_ex3_S_P : Int := 10 ^ 16

private def allIntMatAbsLe' (M : List (List Int)) (B : Int) : Bool :=
  M.all fun row ↦ row.all fun x ↦ decide (|x| ≤ B)

private lemma allIntMatAbsLe_spec'' {M : List (List Int)} {B : Int}
    (h : allIntMatAbsLe' M B = true) (hB : 0 ≤ B) (i j : ℕ) :
    |intMatGet M i j| ≤ B := by
  simp only [allIntMatAbsLe', List.all_eq_true, decide_eq_true_eq] at h
  rw [intMatGet_eq]
  dsimp only [List.getD]
  cases hrow : M[i]? with
  | none => simpa [hrow] using hB
  | some row =>
    have hrow' := h row (List.mem_of_getElem? hrow)
    cases hent : row[j]? with
    | none => simpa [hent] using hB
    | some v => simpa [hent] using hrow' v (List.mem_of_getElem? hent)

private def isIntListAbsLe' (v : List Int) (B : Int) : Bool :=
  v.all fun x ↦ decide (|x| ≤ B)

private lemma isIntListAbsLe_spec' {v : List Int} {B : Int}
    (h : isIntListAbsLe' v B = true) (hB : 0 ≤ B) (i : ℕ) :
    |intVecGet v i| ≤ B := by
  simp only [isIntListAbsLe', List.all_eq_true, decide_eq_true_eq] at h
  rw [intVecGet_eq]
  dsimp only [List.getD]
  cases hx : v[i]? with
  | none => simpa [hx] using hB
  | some x => simpa [hx] using h x (List.mem_of_getElem? hx)

private def isAllMat3ZAbsLe' (ms : List Mat3Z) (B : Int) : Bool :=
  ms.all fun m ↦
    decide (|m.m00| ≤ B) && decide (|m.m01| ≤ B) && decide (|m.m02| ≤ B) &&
    decide (|m.m10| ≤ B) && decide (|m.m11| ≤ B) && decide (|m.m12| ≤ B) &&
    decide (|m.m20| ≤ B) && decide (|m.m21| ≤ B) && decide (|m.m22| ≤ B)

private lemma isAllMat3ZAbsLe_spec {ms : List Mat3Z} {B : Int}
    (h : isAllMat3ZAbsLe' ms B = true) {q : Mat3Z} (hq : q ∈ ms) (i j : Fin 3) :
    |q.entry i j| ≤ B := by
  simp only [isAllMat3ZAbsLe', List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hq' := h q hq
  fin_cases i <;> fin_cases j <;> simp only [mat3Z_entry_eq] <;> tauto

private lemma matrixEdInv_col_sum_le {N : ℕ} (hN : 2 ≤ N)
    (Einv_z : List (List Int)) {S_E : Int} (hSE : 0 < S_E)
    (hEdinv : isEdInvInt N S_E Einv_z = true) (M_Esum_int : Int)
    (hchk : decide (6 * Int.ofNat (N - 1) * 100 *
      ((List.range N).foldl (fun acc j ↦ acc + |intMatGet Einv_z j (N - 1)|) 0) ≤
        M_Esum_int * (165 * S_E)) = true) :
    ∑ j : Fin N, |(matrixEd ex3D N)⁻¹ j ⟨N - 1, by omega⟩| ≤ (M_Esum_int : ℝ) := by
  have hD : ex3D = ((165 : Int) : ℝ) / ((100 : Int) : ℝ) := by norm_num [ex3D]
  have hEd := inv_matrixEd_of_isEdInvInt hD (by decide) (by decide) hN hSE Einv_z hEdinv
  have hsum_fold : ∀ (f : ℕ → Int) (m : ℕ),
      (List.range m).foldl (fun acc j ↦ acc + f j) 0 = ∑ j ∈ Finset.range m, f j := by
    intro f m
    suffices ∀ init, (List.range m).foldl (fun acc j ↦ acc + f j) init =
        init + ∑ j ∈ Finset.range m, f j by
      simpa using this 0
    induction m with
    | zero => simp
    | succ k ih =>
      intro init
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, add_assoc]
  rw [decide_eq_true_eq, hsum_fold] at hchk
  have hchkR : 6 * ((N - 1 : ℕ) : ℝ) * 100 *
      ∑ j : Fin N, |(intMatGet Einv_z j.val (N - 1) : ℝ)| ≤
      (M_Esum_int : ℝ) * (165 * (S_E : ℝ)) := by
    have hcast := Int.cast_le (R := ℝ).mpr hchk
    push_cast at hcast
    rw [← Fin.sum_univ_eq_sum_range] at hcast
    simpa [Int.ofNat_eq_natCast] using hcast
  have hden : (0 : ℝ) < 165 * (S_E : ℝ) := by
    have : (0 : ℝ) < (S_E : ℝ) := by exact_mod_cast hSE
    positivity
  have heq : ∑ j : Fin N, |(matrixEd ex3D N)⁻¹ j ⟨N - 1, by omega⟩| =
      (6 * ((N - 1 : ℕ) : ℝ) * 100 *
        ∑ j : Fin N, |(intMatGet Einv_z j.val (N - 1) : ℝ)|) / (165 * (S_E : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hEd, Matrix.of_apply, abs_div]
    push_cast
    rw [abs_of_pos hden, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6 * ((N - 1 : ℕ) : ℝ) * 100)]
  rw [heq, div_le_iff₀ hden]
  exact hchkR

/-! ### 3. Example 3 Plant Bounds and Subdivision Exponential Helpers -/

private lemma ex3A_int_eq (i j : Fin 3) :
    ex3A i j = (1 : Int) * (intMatGet ex3AList i.val j.val : ℝ) / (10000 : Int) := by
  fin_cases i <;> fin_cases j <;> simp [ex3A, ex3AList, intMatGet_eq] <;> norm_num

private lemma ex3B_int_eq (i : Fin 3) :
    ex3B i 0 = (1 : Int) * (intVecGet ex3BList i.val : ℝ) / (16 : Int) := by
  fin_cases i <;> simp [ex3B, ex3BList, intVecGet_eq]; norm_num

private lemma ex3A_mat3z_eq :
    ex3A = (((1 : Int) : ℝ) / ((10000 : Int) : ℝ)) • t1Ex3AZ.toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex3A, t1_ex3_A_z_eq, mat3Z_toMatrix_apply, mat3Z_entry_eq] <;> norm_num

private lemma ex3A_rowSum (i : Fin 3) : ∑ j : Fin 3, |ex3A i j| ≤ (16 : ℝ) := by
  fin_cases i <;> · simp [ex3A, Fin.sum_univ_three]; norm_num

private lemma ex3B_fn_eq (b : Fin 3) : ex3B b 0 = (ex3BFn b : ℝ) / (10000 : Int) := by
  fin_cases b <;> simp [ex3B, ex3BFn]; norm_num

private lemma ex3B_abs_le (b : Fin 3) : |ex3B b 0| ≤ (1 / 16 : ℝ) := by
  fin_cases b <;> simp [ex3B]; norm_num

private lemma ex3K_fn_eq (a : Fin 3) :
    |ex3K 0 a - (ex3KFn a : ℝ) / (10000 : ℝ)| ≤ 0 := by
  fin_cases a <;> · simp [ex3K, ex3KFn]; norm_num

private lemma ex3K_abs_le (a : Fin 3) : |ex3K 0 a| ≤ (102 : ℝ) := by
  fin_cases a <;> · simp [ex3K]; norm_num

private lemma ex3_exp_bound : Real.exp ((11 / 80 : ℝ) * 16) ≤ (27 : ℝ) := by
  have hle : (11 / 80 : ℝ) * 16 ≤ 3 := by norm_num
  have h3 : Real.exp (3 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [show (3 : ℝ) = (1 + 1) + 1 by norm_num, Real.exp_add, Real.exp_add]
  have h1 := Real.exp_one_lt_d9
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  exact (Real.exp_le_exp.mpr hle).trans (by rw [h3]; nlinarith)

private lemma ex3_scaledTaylor_err
    {d_num d_den : Int} (hdd : 0 < d_den)
    {δ : ℝ} (hδ : δ = (d_num : ℝ) / (d_den : ℝ)) (hδ0 : 0 < δ) (hδle : δ ≤ 11 / 80)
    (K0 : ℕ) (hK0 : 40 ≤ K0) (hK0le : K0 ≤ 45)
    (ps_E ps_J0 ps_J1 : List Mat3Z)
    (E0_z J0_z J1_z : Mat3Z)
    (hEsum : sumMat3ZList ps_E = E0_z)
    (hJ0sum : sumMat3ZList ps_J0 = J0_z)
    (hJ1sum : sumMat3ZList ps_J1 = J1_z)
    (hElen : ps_E.length = K0) (hJ0len : ps_J0.length = K0) (hJ1len : ps_J1.length = K0)
    (hEchk : isScaledTaylorList t1Ex3SQ d_num d_den 1 10000 0 0 t1Ex3AZ ps_E = true)
    (hJ0chk : isScaledTaylorList t1Ex3SQ d_num d_den 1 10000 1 1 t1Ex3AZ ps_J0 = true)
    (hJ1chk : isScaledTaylorList t1Ex3SQ d_num d_den 1 10000 1 2 t1Ex3AZ ps_J1 = true) :
    (∀ a b : Fin 3,
      |NormedSpace.exp (δ • ex3A) a b - E0_z.toMatrix a b / (t1Ex3SQ : ℝ)| ≤
        (2 : ℝ) / 10 ^ 27) ∧
    (∀ a b : Fin 3,
      |subdivJ0 ex3A δ a b - J0_z.toMatrix a b / (t1Ex3SQ : ℝ)| ≤ (2 : ℝ) / 10 ^ 27) ∧
    (∀ a b : Fin 3,
      |subdivJ1 ex3A δ a b - J1_z.toMatrix a b / (t1Ex3SQ : ℝ)| ≤ (2 : ℝ) / 10 ^ 27) := by
  have hexp : Real.exp (δ * 16) ≤ (27 : ℝ) :=
    (Real.exp_le_exp.mpr (by nlinarith)).trans ex3_exp_bound
  have hK0R : (K0 : ℝ) ≤ 45 := by exact_mod_cast hK0le
  have hsc_bnd : (K0 : ℝ) * Real.exp (δ * 16) / (t1Ex3SQ : ℝ) ≤ (13 : ℝ) / 10 ^ 28 := by
    have hnum : (K0 : ℝ) * Real.exp (δ * 16) ≤ 45 * 27 :=
      mul_le_mul hK0R hexp (Real.exp_pos _).le (by norm_num)
    refine (div_le_div_of_nonneg_right hnum (by norm_num [t1_ex3_S_Q_eq])).trans ?_
    norm_num [t1_ex3_S_Q_eq]
  have hfact40 : (10 ^ 47 : ℝ) ≤ (K0.factorial : ℝ) := by
    have h1 : 10 ^ 47 ≤ Nat.factorial 40 := by decide
    have h2 : Nat.factorial 40 ≤ Nat.factorial K0 := Nat.factorial_le hK0
    exact_mod_cast h1.trans h2
  have htail_bnd : (δ * 16) ^ K0 / (K0.factorial : ℝ) *
      ((K0 + 1 : ℝ) / ((K0 + 1 : ℝ) - δ * 16)) ≤ (1 : ℝ) / 10 ^ 28 := by
    have hδ16 : δ * 16 ≤ 11 / 5 := by nlinarith
    have hpow : (δ * 16) ^ K0 ≤ (11 / 5 : ℝ) ^ 45 := by
      have h1 : (δ * 16) ^ K0 ≤ (11 / 5 : ℝ) ^ K0 :=
        pow_le_pow_left₀ (by positivity) hδ16 K0
      have h2 : (11 / 5 : ℝ) ^ K0 ≤ (11 / 5 : ℝ) ^ 45 :=
        pow_le_pow_right₀ (by norm_num) hK0le
      exact h1.trans h2
    have hK41 : (41 : ℝ) ≤ (K0 + 1 : ℝ) := by
      have : (40 : ℝ) ≤ K0 := by exact_mod_cast hK0
      linarith
    have hden : (38 : ℝ) ≤ (K0 + 1 : ℝ) - δ * 16 := by linarith
    have hK46 : (K0 + 1 : ℝ) ≤ 46 := by
      have : (K0 : ℝ) ≤ 45 := by exact_mod_cast hK0le
      linarith
    have hfrac1 : (δ * 16) ^ K0 / (K0.factorial : ℝ) ≤ (11 / 5 : ℝ) ^ 45 / (10 ^ 47 : ℝ) :=
      div_le_div₀ (by positivity) hpow (by positivity) hfact40
    have hfrac2 : (K0 + 1 : ℝ) / ((K0 + 1 : ℝ) - δ * 16) ≤ 46 / 38 :=
      div_le_div₀ (by positivity) hK46 (by norm_num) hden
    have hmul := mul_le_mul hfrac1 hfrac2 (by positivity) (by positivity)
    exact hmul.trans (by norm_num)
  have hδ16_lt : (11 / 80 : ℝ) * 16 < (K0 + 1 : ℝ) := by
    have : (40 : ℝ) ≤ K0 := by exact_mod_cast hK0
    linarith
  have hδR : δ * 16 < (K0 + 1 : ℝ) := by nlinarith
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · have hsc := scaledTaylor_sum_sub_abs_le (S := t1Ex3SQ) (d_num := d_num) (d_den := d_den)
      (c_num := 1) (c_den := 10000) (by decide) hdd (by decide) ex3A_mat3z_eq hδ hδ0.le
      (by norm_num) ex3A_rowSum 0 0 K0 ps_E hElen hEchk a b
    rw [hEsum] at hsc
    have htail := exp_smul_entry_sub_sum_abs_le ex3A 16 (by norm_num) ex3A_rowSum
      (t := δ) (M := δ) hδ0.le le_rfl K0 hδR a b
    have htri := abs_sub_le (NormedSpace.exp (δ • ex3A) a b)
      (∑ k ∈ Finset.range K0, (δ ^ k / (k.factorial : ℝ)) * (ex3A ^ k) a b)
      (E0_z.toMatrix a b / (t1Ex3SQ : ℝ))
    rw [abs_sub_comm (∑ k ∈ Finset.range K0, _)] at htri
    have hsc0 : |E0_z.toMatrix a b / (t1Ex3SQ : ℝ) -
        ∑ k ∈ Finset.range K0, (δ ^ k / (k.factorial : ℝ)) * (ex3A ^ k) a b| ≤
        (K0 : ℝ) * Real.exp (δ * 16) / (t1Ex3SQ : ℝ) := by
      simpa using hsc
    have hsc' : |E0_z.toMatrix a b / (t1Ex3SQ : ℝ) -
        ∑ k ∈ Finset.range K0, (δ ^ k / (k.factorial : ℝ)) * (ex3A ^ k) a b| ≤
        (13 : ℝ) / 10 ^ 28 := hsc0.trans hsc_bnd
    have htail' : |NormedSpace.exp (δ • ex3A) a b -
        ∑ k ∈ Finset.range K0, (δ ^ k / (k.factorial : ℝ)) * (ex3A ^ k) a b| ≤
        (1 : ℝ) / 10 ^ 28 := htail.trans htail_bnd
    linarith
  · have hsc := scaledTaylor_sum_sub_abs_le (S := t1Ex3SQ) (d_num := d_num) (d_den := d_den)
      (c_num := 1) (c_den := 10000) (by decide) hdd (by decide) ex3A_mat3z_eq hδ hδ0.le
      (by norm_num) ex3A_rowSum 1 1 K0 ps_J0 hJ0len hJ0chk a b
    rw [hJ0sum] at hsc
    have htail := subdivJ0_sub_sum_abs_le ex3A 16 (by norm_num) ex3A_rowSum
      hδ0 K0 hδR a b
    have htail2 : |subdivJ0 ex3A δ a b -
        ∑ k ∈ Finset.range K0, (δ ^ (k + 1) / ((k + 1).factorial : ℝ)) * (ex3A ^ k) a b| ≤
        (1 : ℝ) / 10 ^ 28 := by
      refine htail.trans ?_
      have h1 := mul_le_mul_of_nonneg_left htail_bnd hδ0.le
      exact h1.trans (by nlinarith)
    have htri := abs_sub_le (subdivJ0 ex3A δ a b)
      (∑ k ∈ Finset.range K0, (δ ^ (k + 1) / ((k + 1).factorial : ℝ)) * (ex3A ^ k) a b)
      (J0_z.toMatrix a b / (t1Ex3SQ : ℝ))
    rw [abs_sub_comm (∑ k ∈ Finset.range K0, _)] at htri
    have hsc' : |J0_z.toMatrix a b / (t1Ex3SQ : ℝ) -
        ∑ k ∈ Finset.range K0, (δ ^ (k + 1) / ((k + 1).factorial : ℝ)) * (ex3A ^ k) a b| ≤
        (13 : ℝ) / 10 ^ 28 := hsc.trans hsc_bnd
    linarith
  · have hsc := scaledTaylor_sum_sub_abs_le (S := t1Ex3SQ) (d_num := d_num) (d_den := d_den)
      (c_num := 1) (c_den := 10000) (by decide) hdd (by decide) ex3A_mat3z_eq hδ hδ0.le
      (by norm_num) ex3A_rowSum 1 2 K0 ps_J1 hJ1len hJ1chk a b
    rw [hJ1sum] at hsc
    have htail := subdivJ1_sub_sum_abs_le ex3A 16 (by norm_num) ex3A_rowSum
      hδ0 K0 hδR a b
    have htail2 : |subdivJ1 ex3A δ a b -
        ∑ k ∈ Finset.range K0, (δ ^ (k + 1) / ((k + 2).factorial : ℝ)) * (ex3A ^ k) a b| ≤
        (1 : ℝ) / 10 ^ 28 := by
      refine htail.trans ?_
      have h1 := mul_le_mul_of_nonneg_left htail_bnd hδ0.le
      exact h1.trans (by nlinarith)
    have htri := abs_sub_le (subdivJ1 ex3A δ a b)
      (∑ k ∈ Finset.range K0, (δ ^ (k + 1) / ((k + 2).factorial : ℝ)) * (ex3A ^ k) a b)
      (J1_z.toMatrix a b / (t1Ex3SQ : ℝ))
    rw [abs_sub_comm (∑ k ∈ Finset.range K0, _)] at htri
    have hsc' : |J1_z.toMatrix a b / (t1Ex3SQ : ℝ) -
        ∑ k ∈ Finset.range K0, (δ ^ (k + 1) / ((k + 2).factorial : ℝ)) * (ex3A ^ k) a b| ≤
        (13 : ℝ) / 10 ^ 28 := hsc.trans hsc_bnd
    linarith

private lemma ex3_11_100_taylor :
    (∀ a b : Fin 3,
      |NormedSpace.exp ((11 / 100 : ℝ) • ex3A) a b -
          t1Ex311Div100E0Z.toMatrix a b / (t1Ex3SQ : ℝ)| ≤ (2 : ℝ) / 10 ^ 27) ∧
    (∀ a b : Fin 3,
      |subdivJ0 ex3A (11 / 100 : ℝ) a b -
          t1Ex311Div100J0Z.toMatrix a b / (t1Ex3SQ : ℝ)| ≤ (2 : ℝ) / 10 ^ 27) ∧
    (∀ a b : Fin 3,
      |subdivJ1 ex3A (11 / 100 : ℝ) a b -
          t1Ex311Div100J1Z.toMatrix a b / (t1Ex3SQ : ℝ)| ≤ (2 : ℝ) / 10 ^ 27) :=
  ex3_scaledTaylor_err (d_num := 11) (d_den := 100) (by decide) (δ := 11 / 100)
    (by norm_num) (by norm_num) (by norm_num) 40 le_rfl (by decide)
    t1Ex311Div100psE t1Ex311Div100psJ0 t1Ex311Div100psJ1
    t1Ex311Div100E0Z t1Ex311Div100J0Z t1Ex311Div100J1Z
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma ex3_11_80_taylor :
    (∀ a b : Fin 3,
      |NormedSpace.exp ((11 / 80 : ℝ) • ex3A) a b -
          t1Ex311Div80E0Z.toMatrix a b / (t1Ex3SQ : ℝ)| ≤ (2 : ℝ) / 10 ^ 27) ∧
    (∀ a b : Fin 3,
      |subdivJ0 ex3A (11 / 80 : ℝ) a b -
          t1Ex311Div80J0Z.toMatrix a b / (t1Ex3SQ : ℝ)| ≤ (2 : ℝ) / 10 ^ 27) ∧
    (∀ a b : Fin 3,
      |subdivJ1 ex3A (11 / 80 : ℝ) a b -
          t1Ex311Div80J1Z.toMatrix a b / (t1Ex3SQ : ℝ)| ≤ (2 : ℝ) / 10 ^ 27) :=
  ex3_scaledTaylor_err (d_num := 11) (d_den := 80) (by decide) (δ := 11 / 80)
    (by norm_num) (by norm_num) (by norm_num) 40 le_rfl (by decide)
    (t1Ex311Div80psE.take 40) (t1Ex311Div80psJ0.take 40) (t1Ex311Div80psJ1.take 40)
    t1Ex311Div80E0Z t1Ex311Div80J0Z t1Ex311Div80J1Z
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma ex3_qs_err_of_check {δ μ_E : ℝ}
    {E0_z : Mat3Z} (hE0 : ∀ a b : Fin 3,
      |NormedSpace.exp (δ • ex3A) a b - E0_z.toMatrix a b / (t1Ex3SQ : ℝ)| ≤
        (2 : ℝ) / 10 ^ 27)
    (μ_num : Int) (hμ1 : 1 < μ_E) (_hμz : (151 / 100 : ℝ) ≤ μ_E)
    (hE0_row : ∀ r : Fin 3,
      |E0_z.entry r 0| + |E0_z.entry r 1| + |E0_z.entry r 2| ≤ μ_num * 10 ^ 28)
    (hμ_num : (μ_num : ℝ) / 100 + 3 * ((2 : ℝ) / 10 ^ 27) ≤ μ_E)
    (qs : List Mat3Z) (hqs_pow : isApproxPowList t1Ex3SQ E0_z qs = true)
    (hqs_bnd : isAllMat3ZAbsLe' qs (7 * t1Ex3SQ) = true)
    (qmax : ℕ) (hqlen : qmax + 1 ≤ qs.length)
    (hgeom_bnd : (3 * 7 * ((2 : ℝ) / 10 ^ 27) + (t1Ex3SQ : ℝ)⁻¹) *
      ((μ_E ^ qmax - 1) / (μ_E - 1)) ≤ (5 : ℝ) / 10 ^ 23)
    (m : ℕ) (hm : m ≤ qmax) (a b : Fin 3) :
    |((NormedSpace.exp (δ • ex3A) ^ m) a b) -
        ((qs.getD m Mat3Z.zero).toMatrix a b / (t1Ex3SQ : ℝ))| ≤ (5 : ℝ) / 10 ^ 23 := by
  have hm_len : m < qs.length := by omega
  have hμ : ∀ i : Fin 3, ∑ j : Fin 3, |NormedSpace.exp (δ • ex3A) i j| ≤ μ_E := by
    intro i
    have h1 : ∀ j : Fin 3, |NormedSpace.exp (δ • ex3A) i j| ≤
        |E0_z.toMatrix i j / (t1Ex3SQ : ℝ)| + (2 : ℝ) / 10 ^ 27 := by
      intro j
      have htri := abs_sub_le (NormedSpace.exp (δ • ex3A) i j)
        (E0_z.toMatrix i j / (t1Ex3SQ : ℝ)) 0
      simp only [sub_zero] at htri
      linarith [hE0 i j]
    have hsum_z : ∑ c : Fin 3, |E0_z.toMatrix i c / (t1Ex3SQ : ℝ)| ≤ (μ_num : ℝ) / 100 := by
      have hzR : ∑ c : Fin 3, |E0_z.toMatrix i c / (t1Ex3SQ : ℝ)| =
          ((|E0_z.entry i 0| : ℝ) + (|E0_z.entry i 1| : ℝ) +
            (|E0_z.entry i 2| : ℝ)) / (t1Ex3SQ : ℝ) := by
        simp only [Fin.sum_univ_three, mat3Z_toMatrix_apply, abs_div,
          abs_of_pos (by norm_num [t1_ex3_S_Q_eq] : (0 : ℝ) < (t1Ex3SQ : ℝ)), ← Int.cast_abs,
          ← add_div]
      rw [hzR]
      have hzR' : ((|E0_z.entry i 0| : ℝ) + (|E0_z.entry i 1| : ℝ) +
          (|E0_z.entry i 2| : ℝ)) ≤ (μ_num : ℝ) * 10 ^ 28 := by
        exact_mod_cast hE0_row i
      have hdiv : ((μ_num : ℝ) * 10 ^ 28) / (t1Ex3SQ : ℝ) = (μ_num : ℝ) / 100 := by
        norm_num [t1_ex3_S_Q_eq]; ring
      linarith [hdiv, div_le_div_of_nonneg_right hzR'
        (by norm_num [t1_ex3_S_Q_eq] : (0 : ℝ) ≤ (t1Ex3SQ : ℝ))]
    calc ∑ j : Fin 3, |NormedSpace.exp (δ • ex3A) i j|
      _ ≤ ∑ j : Fin 3, (|E0_z.toMatrix i j / (t1Ex3SQ : ℝ)| + (2 : ℝ) / 10 ^ 27) :=
          Finset.sum_le_sum fun j _ ↦ h1 j
      _ = (∑ j : Fin 3, |E0_z.toMatrix i j / (t1Ex3SQ : ℝ)|) + 3 * ((2 : ℝ) / 10 ^ 27) := by
          simp [Finset.sum_add_distrib]
      _ ≤ (μ_num : ℝ) / 100 + 3 * ((2 : ℝ) / 10 ^ 27) := add_le_add hsum_z le_rfl
      _ ≤ μ_E := hμ_num
  have hB_Q : ∀ q ∈ qs, ∀ i j : Fin 3, |q.toMatrix i j / (t1Ex3SQ : ℝ)| ≤ (7 : ℝ) := by
    intro q hq i j
    have hq_ij := isAllMat3ZAbsLe_spec hqs_bnd hq i j
    rw [abs_div, abs_of_pos (by norm_num [t1_ex3_S_Q_eq] : (0 : ℝ) < (t1Ex3SQ : ℝ))]
    refine div_le_of_le_mul₀ (by norm_num [t1_ex3_S_Q_eq]) (by norm_num) ?_
    rw [show q.toMatrix i j = (q.entry i j : ℝ) from rfl]
    exact_mod_cast hq_ij
  have hpow := approxPowList_sub_exp_abs_le (by decide : (0 : Int) < t1Ex3SQ) hE0
    hμ (by linarith) qs hqs_pow hB_Q m hm_len a b
  have hgetD : qs.getD m Mat3Z.zero = qs.get ⟨m, hm_len⟩ := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_len]
  rw [hgetD]
  refine hpow.trans ?_
  have hsub : ∑ r ∈ Finset.range m, μ_E ^ r ≤ ∑ r ∈ Finset.range qmax, μ_E ^ r := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) ?_
    intro _ _ _; positivity
  have hgeom : ∑ r ∈ Finset.range qmax, μ_E ^ r = (μ_E ^ qmax - 1) / (μ_E - 1) :=
    geom_sum_eq hμ1.ne' qmax
  have hpre : 0 ≤ 3 * 7 * ((2 : ℝ) / 10 ^ 27) + (t1Ex3SQ : ℝ)⁻¹ := by
    norm_num [t1_ex3_S_Q_eq]
  exact (mul_le_mul_of_nonneg_left (hsub.trans hgeom.le) hpre).trans hgeom_bnd

private lemma ex3_11_100_qs_err (m : ℕ) (hm : m < 16) (a b : Fin 3) :
    |((NormedSpace.exp ((11 / 100 : ℝ) • ex3A) ^ m) a b) -
        ((t1Ex311Div100qs.getD m Mat3Z.zero).toMatrix a b / (t1Ex3SQ : ℝ))| ≤
      (5 : ℝ) / 10 ^ 23 := by
  refine ex3_qs_err_of_check (E0_z := t1Ex311Div100E0Z) (μ_E := 152 / 100)
    ex3_11_100_taylor.1 151 (by norm_num) (by norm_num)
    (fun r ↦ by fin_cases r <;> decide) (by norm_num)
    t1Ex311Div100qs (by decide) (by decide) 15 (by decide) ?_ m (by omega) a b
  norm_num [t1_ex3_S_Q_eq]

private lemma ex3_11_80_qs_err (m : ℕ) (hm : m < 13) (a b : Fin 3) :
    |((NormedSpace.exp ((11 / 80 : ℝ) • ex3A) ^ m) a b) -
        ((t1Ex311Div80qs.getD m Mat3Z.zero).toMatrix a b / (t1Ex3SQ : ℝ))| ≤
      (5 : ℝ) / 10 ^ 23 := by
  refine ex3_qs_err_of_check (E0_z := t1Ex311Div80E0Z) (μ_E := 166 / 100)
    ex3_11_80_taylor.1 165 (by norm_num) (by norm_num)
    (fun r ↦ by fin_cases r <;> decide) (by norm_num)
    t1Ex311Div80qs (by decide) (by decide) 12 (by decide) ?_ m (by omega) a b
  norm_num [t1_ex3_S_Q_eq]

/-! ### 4. Table I Certificates for Example 3 (`N = 4, 5, 6`) -/

private lemma ex3_feasible_of_check {N l L : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) (hL5 : L ≤ 5)
    (_hNL_le : (N - 1) * L ≤ 15)
    {δ : ℝ} (hstep : meshStep ex3D N / (L : ℝ) = δ)
    (qs : List Mat3Z) (J0_z J1_z : Mat3Z)
    (hq_err : ∀ m ≤ (N - 1) * L, ∀ a b : Fin 3,
      |((NormedSpace.exp (δ • ex3A) ^ m) a b) -
          ((qs.getD m Mat3Z.zero).toMatrix a b / (t1Ex3SQ : ℝ))| ≤ (5 : ℝ) / 10 ^ 23)
    (hq_bnd : ∀ m ≤ (N - 1) * L, ∀ a b : Fin 3,
      |(qs.getD m Mat3Z.zero).toMatrix a b / (t1Ex3SQ : ℝ)| ≤ (7 : ℝ))
    (hJ0_err : ∀ a b : Fin 3,
      |subdivJ0 ex3A δ a b - J0_z.toMatrix a b / (t1Ex3SQ : ℝ)| ≤ (2 : ℝ) / 10 ^ 27)
    (hJ1_err : ∀ a b : Fin 3,
      |subdivJ1 ex3A δ a b - J1_z.toMatrix a b / (t1Ex3SQ : ℝ)| ≤ (2 : ℝ) / 10 ^ 27)
    (hJ0z_bnd : ∀ c b : Fin 3, |J0_z.entry c b| * 5 ≤ t1Ex3SQ)
    (hJ1z_bnd : ∀ c b : Fin 3, |J1_z.entry c b| * 5 ≤ t1Ex3SQ)
    (Einv_z : List (List Int)) (S_E : Int) (hSE : 0 < S_E)
    (hEdinv : isEdInvInt N S_E Einv_z = true)
    (K1_z K2_z : List Int)
    (hK1num : (List.range N).all (fun j ↦
      if hj : j < N then
        decide (|evalGainK1Num ex3KFn ex3BFn N L qs J0_z J1_z ⟨j, hj⟩ * t1Ex3SK -
          intVecGet K1_z j * (10000 * 10000 * t1Ex3SQ * t1Ex3SQ * Int.ofNat L)| *
          10 ^ 21 ≤
          550 * ((10000 * 10000 * t1Ex3SQ * t1Ex3SQ * Int.ofNat L) * t1Ex3SK))
      else true) = true)
    (hK2num : (List.range 3).all (fun b ↦
      if hb : b < 3 then
        decide (|evalGainK2Num ex3KFn (qs.getD ((N - 1) * L) Mat3Z.zero) ⟨b, hb⟩ * t1Ex3SK -
          intVecGet K2_z b * (10000 * t1Ex3SQ)| * 10 ^ 21 ≤
          550 * ((10000 * t1Ex3SQ) * t1Ex3SK))
      else true) = true)
    (LP P_z : List (List Int))
    (hLPlen : LP.length = 3 + N + l)
    (hLPcol : ∀ r ∈ LP, r.length = 3 + N + l)
    (hPgram : isGramAddDiagRows 1 LP P_z = true)
    (M_Esum_int M_P_int : Int) (hMP0 : 0 ≤ M_P_int)
    (hEchk : decide (6 * Int.ofNat (N - 1) * 100 *
      ((List.range N).foldl (fun acc j ↦ acc + |intMatGet Einv_z j (N - 1)|) 0) ≤
        M_Esum_int * (165 * S_E)) = true)
    (hPchk : allIntMatAbsLe' P_z (M_P_int * t1_ex3_S_P) = true)
    (hK1B : isIntListAbsLe' K1_z (83 * t1Ex3SK) = true)
    (hK2B : isIntListAbsLe' K2_z (83 * t1Ex3SK) = true)
    (delta_L err_L : Int) (hdL : 0 < delta_L) (heL : 0 ≤ err_L)
    (LL ML : List (List Int))
    (hLLlen : LL.length = 3 + N + l + 1)
    (hLLcol : ∀ r ∈ LL, r.length = 3 + N + l + 1)
    (hLgram : isGramAddDiagRows delta_L LL ML = true)
    (hdiff : isIntMatDiffLe (3 + N + l + 1)
      (evalNegLambdaNum 3 N l ex3AList 1 10000 ex3BList 1 16
        33 20 Einv_z S_E K1_z K2_z t1Ex3SK P_z t1_ex3_S_P) ML err_L = true)
    (hgap : ((3 + N + l + 1 : ℕ) : ℝ) * ((err_L : ℝ) /
        (((2 * 33 * S_E * 10000 * t1Ex3SK) * t1_ex3_S_P *
          20 * t1Ex3SK * 16 : Int) : ℝ) +
        ((1 : ℝ) / 10 ^ 17) * (2 * (M_Esum_int : ℝ) * (M_P_int : ℝ) +
          |1 * (1 + ex3D)| * (2 * (83 : ℝ) + (1 : ℝ) / 10 ^ 17) +
          2 * (M_P_int : ℝ) * (l : ℝ) ^ 2)) <
      (delta_L : ℝ) /
        (((2 * 33 * S_E * 10000 * t1Ex3SK) * t1_ex3_S_P *
          20 * t1Ex3SK * 16 : Int) : ℝ)) :
    ∃ P : Matrix (AugIdx 3 N l) (AugIdx 3 N l) ℝ, ∃ α : ℝ,
      P.PosDef ∧ 0 < α ∧ (-matrixLambda ex3A ex3B ex3K ex3D N l P α).PosDef := by
  have hLR : (L : ℝ) ≤ 5 := by exact_mod_cast hL5
  have hJ0zB : ∀ c b : Fin 3, |J0_z.toMatrix c b / (t1Ex3SQ : ℝ)| ≤ (1 / 5 : ℝ) := by
    intro c b
    rw [abs_div, abs_of_pos (by norm_num [t1_ex3_S_Q_eq] : (0 : ℝ) < (t1Ex3SQ : ℝ)),
      div_le_iff₀ (by norm_num [t1_ex3_S_Q_eq] : (0 : ℝ) < (t1Ex3SQ : ℝ))]
    have hcz : |((J0_z.entry c b : Int) : ℝ)| * 5 ≤ (t1Ex3SQ : ℝ) := by
      exact_mod_cast hJ0z_bnd c b
    rw [mat3Z_toMatrix_apply]; linarith
  have hJ1zB : ∀ c b : Fin 3, |J1_z.toMatrix c b / (t1Ex3SQ : ℝ)| ≤ (1 / 5 : ℝ) := by
    intro c b
    rw [abs_div, abs_of_pos (by norm_num [t1_ex3_S_Q_eq] : (0 : ℝ) < (t1Ex3SQ : ℝ)),
      div_le_iff₀ (by norm_num [t1_ex3_S_Q_eq] : (0 : ℝ) < (t1Ex3SQ : ℝ))]
    have hcz : |((J1_z.entry c b : Int) : ℝ)| * 5 ≤ (t1Ex3SQ : ℝ) := by
      exact_mod_cast hJ1z_bnd c b
    rw [mat3Z_toMatrix_apply]; linarith
  have hJ0B : ∀ c b : Fin 3, |subdivJ0 ex3A δ c b| ≤ (1 / 5 + 2 / 10 ^ 27 : ℝ) := by
    intro c b
    have htri := abs_sub_le (subdivJ0 ex3A δ c b) (J0_z.toMatrix c b / (t1Ex3SQ : ℝ)) 0
    simp only [sub_zero] at htri
    linarith [hJ0_err c b, hJ0zB c b]
  have hJ1B : ∀ c b : Fin 3, |subdivJ1 ex3A δ c b| ≤ (1 / 5 + 2 / 10 ^ 27 : ℝ) := by
    intro c b
    have htri := abs_sub_le (subdivJ1 ex3A δ c b) (J1_z.toMatrix c b / (t1Ex3SQ : ℝ)) 0
    simp only [sub_zero] at htri
    linarith [hJ1_err c b, hJ1zB c b]
  have hK1 : ∀ j : Fin N,
      |gainK1 ex3A ex3B ex3K ex3D N 0 j - (intVecGet K1_z j.val : ℝ) / (t1Ex3SK : ℝ)| ≤
        (1 : ℝ) / 10 ^ 17 := by
    intro j
    have hev := evalGainK1_sub_abs_le (A := ex3A) (B := ex3B)
      (B_z := ex3BFn) (S_B := 10000) (by decide) ex3B_fn_eq ex3B_abs_le
      (K := ex3K) (K_z := ex3KFn) (S_K := 10000) (by decide) ex3K_fn_eq ex3K_abs_le
      (D := ex3D) (N := N) (L := L) (by norm_num [ex3D]) hN hL
      (Eδ := NormedSpace.exp (δ • ex3A)) (J0 := subdivJ0 ex3A δ) (J1 := subdivJ1 ex3A δ)
      (by rw [hstep]) (by rw [hstep]) (by rw [hstep])
      qs J0_z J1_z (S_Q := t1Ex3SQ) (by decide)
      (ε_Q := (5 : ℝ) / 10 ^ 23) (ε_J := (2 : ℝ) / 10 ^ 27)
      (B_Q := 7) (M_J := (1 / 5 + 2 / 10 ^ 27 : ℝ))
      (fun m hm ↦ by simpa [hstep] using hq_err m (by omega))
      (fun m hm ↦ hq_bnd m (by omega))
      (by simpa [hstep] using hJ0_err)
      (by simpa [hstep] using hJ1_err)
      (by simpa [hstep] using hJ0B)
      (by simpa [hstep] using hJ1B)
      (fun c b ↦ (hJ0zB c b).trans (by norm_num))
      (fun c b ↦ (hJ1zB c b).trans (by norm_num))
      j
    have hcast : (((10000 : Int) : ℝ) * ((10000 : Int) : ℝ) * (t1Ex3SQ : ℝ) *
        (t1Ex3SQ : ℝ) * (L : ℝ)) =
        ((10000 * 10000 * t1Ex3SQ * t1Ex3SQ * Int.ofNat L : Int) : ℝ) := by
      push_cast [Int.ofNat_eq_natCast]; ring
    rw [hcast] at hev
    have hev' : |gainK1 ex3A ex3B ex3K ex3D N 0 j -
        (evalGainK1Num ex3KFn ex3BFn N L qs J0_z J1_z j : ℝ) /
          ((10000 * 10000 * t1Ex3SQ * t1Ex3SQ * Int.ofNat L : Int) : ℝ)| ≤
        (26 : ℝ) / 10 ^ 21 := by
      refine hev.trans ?_
      have hLmul : 3 * (L : ℝ) * 27 * (0 * (1 / 16 : ℝ) * 7 * (1 / 5 + 2 / 10 ^ 27) +
          102 * (1 / 16) * ((5 / 10 ^ 23) * (1 / 5 + 2 / 10 ^ 27) + 7 * (2 / 10 ^ 27))) ≤
          3 * 5 * 27 * (0 * (1 / 16 : ℝ) * 7 * (1 / 5 + 2 / 10 ^ 27) +
            102 * (1 / 16) * ((5 / 10 ^ 23) * (1 / 5 + 2 / 10 ^ 27) + 7 * (2 / 10 ^ 27))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLR (by norm_num)) (by norm_num)) (by norm_num)
      exact hLmul.trans (by norm_num)
    simp only [List.all_eq_true] at hK1num
    have hj := hK1num j.val (List.mem_range.mpr j.isLt)
    simp only [j.isLt, ↓reduceDIte] at hj
    have hdenPos : (0 : Int) < 10000 * 10000 * t1Ex3SQ * t1Ex3SQ * Int.ofNat L := by
      have hLpos : (0 : Int) < Int.ofNat L := by
        rw [Int.ofNat_eq_natCast]
        exact_mod_cast hL
      have hSQ : (0 : Int) < t1Ex3SQ := by decide
      positivity
    have hjR := abs_div_sub_div_le_of_intCheck' hdenPos (by decide : (0 : Int) < t1Ex3SK)
      (by decide : (0 : Int) < 10 ^ 21) hj
    have htri := abs_sub_le (gainK1 ex3A ex3B ex3K ex3D N 0 j)
      ((evalGainK1Num ex3KFn ex3BFn N L qs J0_z J1_z j : ℝ) /
        ((10000 * 10000 * t1Ex3SQ * t1Ex3SQ * Int.ofNat L : Int) : ℝ))
      ((intVecGet K1_z j.val : ℝ) / (t1Ex3SK : ℝ))
    have hsum : (26 : ℝ) / 10 ^ 21 + ((550 : Int) : ℝ) / ((10 ^ 21 : Int) : ℝ) ≤
        (1 : ℝ) / 10 ^ 17 := by
      norm_num
    exact (htri.trans (add_le_add hev' hjR)).trans hsum
  have hK2 : ∀ i : Fin 3,
      |gainK2 ex3A ex3K ex3D 0 i - (intVecGet K2_z i.val : ℝ) / (t1Ex3SK : ℝ)| ≤
        (1 : ℝ) / 10 ^ 17 := by
    intro b
    have hev := evalGainK2_sub_abs_le (A := ex3A)
      (K := ex3K) (K_z := ex3KFn) (S_K := 10000) (by decide) ex3K_fn_eq ex3K_abs_le
      (D := ex3D) (N := N) (L := L) hN hL
      (Eδ := NormedSpace.exp (δ • ex3A)) (by rw [hstep])
      (qs.getD ((N - 1) * L) Mat3Z.zero) (S_Q := t1Ex3SQ) (by decide)
      (fun a c ↦ hq_err ((N - 1) * L) le_rfl a c)
      (fun a c ↦ hq_bnd ((N - 1) * L) le_rfl a c) b
    have hcast : (((10000 : Int) : ℝ) * (t1Ex3SQ : ℝ)) =
        ((10000 * t1Ex3SQ : Int) : ℝ) := by
      push_cast; ring
    rw [hcast] at hev
    have hev' : |gainK2 ex3A ex3K ex3D 0 b -
        (evalGainK2Num ex3KFn (qs.getD ((N - 1) * L) Mat3Z.zero) b : ℝ) /
          ((10000 * t1Ex3SQ : Int) : ℝ)| ≤ (26 : ℝ) / 10 ^ 21 :=
      hev.trans (by norm_num)
    simp only [List.all_eq_true] at hK2num
    have hb := hK2num b.val (List.mem_range.mpr b.isLt)
    simp only [b.isLt, ↓reduceDIte] at hb
    have hbR := abs_div_sub_div_le_of_intCheck' (by decide : (0 : Int) < 10000 * t1Ex3SQ)
      (by decide : (0 : Int) < t1Ex3SK) (by decide : (0 : Int) < 10 ^ 21) hb
    have htri := abs_sub_le (gainK2 ex3A ex3K ex3D 0 b)
      ((evalGainK2Num ex3KFn (qs.getD ((N - 1) * L) Mat3Z.zero) b : ℝ) /
        ((10000 * t1Ex3SQ : Int) : ℝ))
      ((intVecGet K2_z b.val : ℝ) / (t1Ex3SK : ℝ))
    have hsum : (26 : ℝ) / 10 ^ 21 + ((550 : Int) : ℝ) / ((10 ^ 21 : Int) : ℝ) ≤
        (1 : ℝ) / 10 ^ 17 := by
      norm_num
    exact (htri.trans (add_le_add hev' hbR)).trans hsum
  obtain ⟨P, hPpos, hPeq⟩ := augPosDef_of_intGramAddDiag' (n := 3) (N := N) (l := l)
    LP P_z t1_ex3_S_P (by decide) hLPlen hLPcol hPgram
  refine ⟨P, 1, hPpos, zero_lt_one, ?_⟩
  have hPB : ∀ x y : AugIdx 3 N l, |P x y| ≤ (M_P_int : ℝ) := by
    intro x y
    rw [hPeq x y, abs_div, abs_of_pos (by norm_num [t1_ex3_S_P] : (0 : ℝ) < (t1_ex3_S_P : ℝ))]
    refine div_le_of_le_mul₀ (by norm_num [t1_ex3_S_P]) (by exact_mod_cast hMP0) ?_
    exact_mod_cast allIntMatAbsLe_spec'' hPchk (mul_nonneg hMP0 (by decide))
      (augIdxEquiv 3 N l x).val (augIdxEquiv 3 N l y).val
  have hKB : ∀ x : AugIdx 3 N l,
      |barKOfGains l
        (Matrix.of fun (_ : Fin 1) (j : Fin N) ↦
          (intVecGet K1_z j.val : ℝ) / (t1Ex3SK : ℝ))
        (Matrix.of fun (_ : Fin 1) (i : Fin 3) ↦
          (intVecGet K2_z i.val : ℝ) / (t1Ex3SK : ℝ))
        0 x| ≤ (83 : ℝ) := by
    intro x
    have hSKpos : (0 : ℝ) < (t1Ex3SK : ℝ) := by norm_num [t1_ex3_S_K_eq]
    rcases x with (i | j) | k
    · simp only [barKOfGains_inl_inl, Matrix.of_apply, abs_div, abs_of_pos hSKpos]
      refine div_le_of_le_mul₀ hSKpos.le (by norm_num) ?_
      exact_mod_cast isIntListAbsLe_spec' hK2B (by decide) i.val
    · simp only [barKOfGains_inl_inr, Matrix.of_apply, abs_div, abs_of_pos hSKpos]
      refine div_le_of_le_mul₀ hSKpos.le (by norm_num) ?_
      exact_mod_cast isIntListAbsLe_spec' hK1B (by decide) j.val
    · simp [barKOfGains_inr]
  exact posDef_negLambda_of_intCheck_colSum hN ex3AList (by decide) ex3A_int_eq
    ex3BList (by decide) ex3B_int_eq (show ex3D = ((33 : Int) : ℝ) / ((20 : Int) : ℝ) by
      norm_num [ex3D]) (by decide) (by decide) ex3K Einv_z hSE hEdinv K1_z K2_z (by decide)
    P hPpos.1 P_z (by decide) hPeq (by norm_num) hK1 hK2
    (matrixEdInv_col_sum_le hN Einv_z hSE hEdinv M_Esum_int hEchk)
    hPB hKB delta_L err_L hdL heL LL ML hLLlen hLLcol hLgram hdiff hgap

/-- Closed-loop LMI feasibility for Table I Example 3 at `(N = 4, l = 5)`. -/
theorem table1_ex3_N4_l5_feasible :
    ∃ P : Matrix (AugIdx 3 4 5) (AugIdx 3 4 5) ℝ, ∃ α : ℝ,
      P.PosDef ∧ 0 < α ∧ (-matrixLambda ex3A ex3B ex3K ex3D 4 5 P α).PosDef := by
  refine ex3_feasible_of_check (L := 5) (by decide) (by decide) le_rfl (by decide)
    (by norm_num [meshStep_eq, ex3D]) t1Ex311Div100qs t1Ex311Div100J0Z t1Ex311Div100J1Z
    (fun m hm ↦ ex3_11_100_qs_err m (by omega))
    (fun m hm a b ↦ by
      have hm_len : m < t1Ex311Div100qs.length := by
        rw [t1_ex3_11_100_qs_length]; omega
      have hq := isAllMat3ZAbsLe_spec
        (by decide : isAllMat3ZAbsLe' t1Ex311Div100qs (7 * t1Ex3SQ) = true)
        (List.get_mem _ ⟨m, hm_len⟩) a b
      have hget : t1Ex311Div100qs.getD m Mat3Z.zero = t1Ex311Div100qs.get ⟨m, hm_len⟩ := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_len]
      rw [hget, abs_div, abs_of_pos (by norm_num [t1_ex3_S_Q_eq] : (0 : ℝ) < (t1Ex3SQ : ℝ))]
      refine div_le_of_le_mul₀ (by norm_num [t1_ex3_S_Q_eq]) (by norm_num) ?_
      rw [show (t1Ex311Div100qs.get ⟨m, hm_len⟩).toMatrix a b =
        ((t1Ex311Div100qs.get ⟨m, hm_len⟩).entry a b : ℝ) from rfl]
      exact_mod_cast hq)
    ex3_11_100_taylor.2.1 ex3_11_100_taylor.2.2
    (fun c b ↦ by fin_cases c <;> fin_cases b <;> decide)
    (fun c b ↦ by fin_cases c <;> fin_cases b <;> decide)
    t1Ex3N4EinvZ t1Ex3N4SE (by decide) (by decide)
    t1Ex3N4K1Z t1Ex3N4K2Z (by decide) (by decide)
    t1Ex3N4LP t1Ex3N4PZ (by decide) (by decide) (by decide)
    9 1876233 (by decide) (by decide) (by decide) (by decide) (by decide)
    t1Ex3N4DeltaL t1Ex3N4ErrL (by decide) (by decide)
    t1Ex3N4LL t1Ex3N4ML (by decide) (by decide) (by decide) (by decide) ?_
  norm_num [ex3D, t1_ex3_N4_S_E_eq, t1_ex3_S_K_eq, t1_ex3_S_P, t1_ex3_N4_delta_L_eq,
    t1_ex3_N4_err_L_eq]

/-- Closed-loop LMI feasibility for Table I Example 3 at `(N = 5, l = 5)`. -/
theorem table1_ex3_N5_l5_feasible :
    ∃ P : Matrix (AugIdx 3 5 5) (AugIdx 3 5 5) ℝ, ∃ α : ℝ,
      P.PosDef ∧ 0 < α ∧ (-matrixLambda ex3A ex3B ex3K ex3D 5 5 P α).PosDef := by
  refine ex3_feasible_of_check (L := 3) (by decide) (by decide) (by decide) (by decide)
    (by norm_num [meshStep_eq, ex3D]) t1Ex311Div80qs t1Ex311Div80J0Z t1Ex311Div80J1Z
    (fun m hm ↦ ex3_11_80_qs_err m (by omega))
    (fun m hm a b ↦ by
      have hm_len : m < t1Ex311Div80qs.length := by
        rw [t1_ex3_11_80_qs_length]; omega
      have hq := isAllMat3ZAbsLe_spec
        (by decide : isAllMat3ZAbsLe' t1Ex311Div80qs (7 * t1Ex3SQ) = true)
        (List.get_mem _ ⟨m, hm_len⟩) a b
      have hget : t1Ex311Div80qs.getD m Mat3Z.zero = t1Ex311Div80qs.get ⟨m, hm_len⟩ := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_len]
      rw [hget, abs_div, abs_of_pos (by norm_num [t1_ex3_S_Q_eq] : (0 : ℝ) < (t1Ex3SQ : ℝ))]
      refine div_le_of_le_mul₀ (by norm_num [t1_ex3_S_Q_eq]) (by norm_num) ?_
      rw [show (t1Ex311Div80qs.get ⟨m, hm_len⟩).toMatrix a b =
        ((t1Ex311Div80qs.get ⟨m, hm_len⟩).entry a b : ℝ) from rfl]
      exact_mod_cast hq)
    ex3_11_80_taylor.2.1 ex3_11_80_taylor.2.2
    (fun c b ↦ by fin_cases c <;> fin_cases b <;> decide)
    (fun c b ↦ by fin_cases c <;> fin_cases b <;> decide)
    t1Ex3N5EinvZ t1Ex3N5SE (by decide) (by decide)
    t1Ex3N5K1Z t1Ex3N5K2Z (by decide) (by decide)
    t1Ex3N5LP t1Ex3N5PZ (by decide) (by decide) (by decide)
    12 2831546 (by decide) (by decide) (by decide) (by decide) (by decide)
    t1Ex3N5DeltaL t1Ex3N5ErrL (by decide) (by decide)
    t1Ex3N5LL t1Ex3N5ML (by decide) (by decide) (by decide) (by decide) ?_
  norm_num [ex3D, t1_ex3_N5_S_E_eq, t1_ex3_S_K_eq, t1_ex3_S_P, t1_ex3_N5_delta_L_eq,
    t1_ex3_N5_err_L_eq]

/-- Closed-loop LMI feasibility for Table I Example 3 at `(N = 6, l = 7)`. -/
theorem table1_ex3_N6_l7_feasible :
    ∃ P : Matrix (AugIdx 3 6 7) (AugIdx 3 6 7) ℝ, ∃ α : ℝ,
      P.PosDef ∧ 0 < α ∧ (-matrixLambda ex3A ex3B ex3K ex3D 6 7 P α).PosDef := by
  refine ex3_feasible_of_check (L := 3) (by decide) (by decide) (by decide) (by decide)
    (by norm_num [meshStep_eq, ex3D]) t1Ex311Div100qs t1Ex311Div100J0Z t1Ex311Div100J1Z
    (fun m hm ↦ ex3_11_100_qs_err m (by omega))
    (fun m hm a b ↦ by
      have hm_len : m < t1Ex311Div100qs.length := by
        rw [t1_ex3_11_100_qs_length]; omega
      have hq := isAllMat3ZAbsLe_spec
        (by decide : isAllMat3ZAbsLe' t1Ex311Div100qs (7 * t1Ex3SQ) = true)
        (List.get_mem _ ⟨m, hm_len⟩) a b
      have hget : t1Ex311Div100qs.getD m Mat3Z.zero = t1Ex311Div100qs.get ⟨m, hm_len⟩ := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_len]
      rw [hget, abs_div, abs_of_pos (by norm_num [t1_ex3_S_Q_eq] : (0 : ℝ) < (t1Ex3SQ : ℝ))]
      refine div_le_of_le_mul₀ (by norm_num [t1_ex3_S_Q_eq]) (by norm_num) ?_
      rw [show (t1Ex311Div100qs.get ⟨m, hm_len⟩).toMatrix a b =
        ((t1Ex311Div100qs.get ⟨m, hm_len⟩).entry a b : ℝ) from rfl]
      exact_mod_cast hq)
    ex3_11_100_taylor.2.1 ex3_11_100_taylor.2.2
    (fun c b ↦ by fin_cases c <;> fin_cases b <;> decide)
    (fun c b ↦ by fin_cases c <;> fin_cases b <;> decide)
    t1Ex3N6EinvZ t1Ex3N6SE (by decide) (by decide)
    t1Ex3N6K1Z t1Ex3N6K2Z (by decide) (by decide)
    t1Ex3N6LP t1Ex3N6PZ (by decide) (by decide) (by decide)
    15 1805148 (by decide) (by decide) (by decide) (by decide) (by decide)
    t1Ex3N6DeltaL t1Ex3N6ErrL (by decide) (by decide)
    t1Ex3N6LL t1Ex3N6ML (by decide) (by decide) (by decide) (by decide) ?_
  norm_num [ex3D, t1_ex3_N6_S_E_eq, t1_ex3_S_K_eq, t1_ex3_S_P, t1_ex3_N6_delta_L_eq,
    t1_ex3_N6_err_L_eq]

end Papers.arxiv_2512_02579
