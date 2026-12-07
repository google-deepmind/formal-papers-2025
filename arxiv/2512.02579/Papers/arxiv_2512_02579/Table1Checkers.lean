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

public import Papers.arxiv_2512_02579.LmiPerturbation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Fast Integer Matrix Checkers and Scaled Taylor Chains for Table I LMI Certificates

This module provides:
1. Exact integer `(matrixEd D N)⁻¹` verification (`isEdInvInt`, `inv_matrixEd_of_isEdInvInt`)
   for arbitrary `N ≥ 2` and rational delay `D = Dnum / Dden`.
2. Fast integer evaluation and entrywise proximity checking for `-matrixLambdaOfGains`
   (`evalNegLambdaNum`, `isIntMatDiffLe`, `posDef_negLambda_of_intCheck`), avoiding per-entry
   `norm_num` expansion up to dimension `18 × 18`.
3. Scaled integer Taylor-step chains (`isScaledTaylorList`, `scaledTaylor_sum_sub_abs_le`) for
   3×3 plants with rational entries such as Example 3.
-/

public section

namespace Papers.arxiv_2512_02579

open Finset Matrix

/-! ### 1. Integer Matrix List Utilities and Exact `(matrixEd D N)⁻¹` Checker -/

/-- Safe integer matrix entry lookup with default `0`. -/
@[expose] def intMatGet (M : List (List Int)) (i j : ℕ) : Int :=
  (M.getD i []).getD j 0

/-- Safe integer vector entry lookup with default `0`. -/
@[expose] def intVecGet (v : List Int) (i : ℕ) : Int :=
  v.getD i 0

/-- Unscaled integer entry of the FEM mass matrix $(6/h) E_d$. -/
@[expose] def edIntEntry (N i j : ℕ) : Int :=
  if i = j then (if i = 0 ∨ i + 1 = N then 2 else 4)
  else if i + 1 = j ∨ j + 1 = i then 1
  else 0

/-- Integer row-column product verifying $E_d \cdot E_d^{-1} = S_E I$. -/
@[expose] def edInvDot (N : ℕ) (Einv : List (List Int)) (i j : ℕ) : Int :=
  (List.range N).foldl (fun acc k ↦ acc + edIntEntry N i k * intMatGet Einv k j) 0

/-- Boolean checker verifying $E_{\text{inv}}$ is $S_E E_d^{-1}$ for unscaled $E_d$. -/
@[expose] def isEdInvInt (N : ℕ) (S_E : Int) (Einv : List (List Int)) : Bool :=
  (List.range N).all fun i ↦
    (List.range N).all fun j ↦
      decide (edInvDot N Einv i j = if i = j then S_E else 0)

private lemma foldl_add_range_int (f : ℕ → Int) (m : ℕ) (init : Int) :
    (List.range m).foldl (fun acc k ↦ acc + f k) init =
      init + ∑ k ∈ Finset.range m, f k := by
  induction m generalizing init with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, Finset.sum_range_succ]
    ring

private lemma matrixEd_apply_eq (D : ℝ) (N : ℕ) (i j : Fin N) :
    matrixEd D N i j = (D / ((N : ℝ) - 1) / 6) *
      if i.val = j.val then if i.val = 0 ∨ i.val + 1 = N then 2 else 4
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 := rfl

theorem inv_matrixEd_of_isEdInvInt {D : ℝ} {Dnum Dden : Int}
    (hD : D = (Dnum : ℝ) / (Dden : ℝ)) (hDn : 0 < Dnum) (hDd : 0 < Dden)
    {N : ℕ} (hN : 2 ≤ N) {S_E : Int} (hSE : 0 < S_E) (Einv : List (List Int))
    (hchk : isEdInvInt N S_E Einv = true) :
    (matrixEd D N)⁻¹ = Matrix.of fun i j : Fin N ↦
      (((6 * (N - 1) * Dden.toNat : ℕ) : ℝ) * (intMatGet Einv i.val j.val : ℝ)) /
        ((Dnum : ℝ) * (S_E : ℝ)) := by
  have hDn_pos : (0 : ℝ) < (Dnum : ℝ) := by exact_mod_cast hDn
  have hDd_pos : (0 : ℝ) < (Dden : ℝ) := by exact_mod_cast hDd
  have hSE_pos : (0 : ℝ) < (S_E : ℝ) := by exact_mod_cast hSE
  have hDden_nat : (Dden.toNat : ℝ) = (Dden : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hDd.le
  have hN1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
    have : 1 ≤ N - 1 := by omega
    exact_mod_cast this
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, matrixEd_apply_eq]
  have hscale : ∀ k : Fin N,
      (D / ((N : ℝ) - 1) / 6) *
        ((((6 * (N - 1) * Dden.toNat : ℕ) : ℝ) * (intMatGet Einv k.val j.val : ℝ)) /
          ((Dnum : ℝ) * (S_E : ℝ))) =
        (intMatGet Einv k.val j.val : ℝ) / (S_E : ℝ) := by
    intro k
    have hNsub : ((N : ℝ) - 1) = ((N - 1 : ℕ) : ℝ) := by
      have : 1 ≤ N := by omega
      rw [Nat.cast_sub this]; simp
    have hnat : ((6 * (N - 1) * Dden.toNat : ℕ) : ℝ) =
        6 * ((N - 1 : ℕ) : ℝ) * (Dden : ℝ) := by
      push_cast; rw [hDden_nat]
    rw [hD, hNsub, hnat]
    field_simp
  have hdot : ∀ k : Fin N,
      (D / ((N : ℝ) - 1) / 6 *
        if i.val = k.val then if i.val = 0 ∨ i.val + 1 = N then (2 : ℝ) else 4
        else if i.val + 1 = k.val ∨ k.val + 1 = i.val then 1 else 0) *
      (((6 * (N - 1) * Dden.toNat : ℕ) : ℝ) * (intMatGet Einv k.val j.val : ℝ) /
        ((Dnum : ℝ) * (S_E : ℝ))) =
      (edIntEntry N i.val k.val : ℝ) * (intMatGet Einv k.val j.val : ℝ) / (S_E : ℝ) := by
    intro k
    have hEd : (if i.val = k.val then if i.val = 0 ∨ i.val + 1 = N then (2 : ℝ) else 4
        else if i.val + 1 = k.val ∨ k.val + 1 = i.val then 1 else 0) =
        (edIntEntry N i.val k.val : ℝ) := by
      dsimp only [edIntEntry]
      split_ifs <;> simp
    rw [hEd]
    calc (D / ((N : ℝ) - 1) / 6 * (edIntEntry N i.val k.val : ℝ)) *
          (((6 * (N - 1) * Dden.toNat : ℕ) : ℝ) * (intMatGet Einv k.val j.val : ℝ) /
            ((Dnum : ℝ) * (S_E : ℝ)))
      _ = (edIntEntry N i.val k.val : ℝ) *
            ((D / ((N : ℝ) - 1) / 6) *
              (((6 * (N - 1) * Dden.toNat : ℕ) : ℝ) * (intMatGet Einv k.val j.val : ℝ) /
                ((Dnum : ℝ) * (S_E : ℝ)))) := by ring
      _ = (edIntEntry N i.val k.val : ℝ) * ((intMatGet Einv k.val j.val : ℝ) / (S_E : ℝ)) := by
          rw [hscale k]
      _ = (edIntEntry N i.val k.val : ℝ) * (intMatGet Einv k.val j.val : ℝ) / (S_E : ℝ) := by ring
  simp_rw [hdot, ← Finset.sum_div]
  simp only [isEdInvInt, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
  have hij := hchk i.val i.isLt j.val j.isLt
  dsimp only [edInvDot] at hij
  rw [foldl_add_range_int, zero_add] at hij
  have hsum : (∑ k : Fin N, (edIntEntry N i.val k.val : ℝ) * (intMatGet Einv k.val j.val : ℝ)) =
      ((∑ k ∈ Finset.range N, edIntEntry N i.val k * intMatGet Einv k j.val : Int) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      (edIntEntry N i.val k : ℝ) * (intMatGet Einv k j.val : ℝ)) N]
    push_cast
    rfl
  rw [hsum, hij]
  by_cases h : i = j
  · simp [h, hSE_pos.ne']
  · have hval : i.val ≠ j.val := Fin.val_ne_of_ne h
    simp [h, hval]

/-! ### 2. Fast Integer `-matrixLambdaOfGains` Evaluation and Positivity -/

/-- Scaled integer entry $2 (A_d)_{ij}$ of the FEM drift matrix. -/
@[expose] def adIntEntry (N i j : ℕ) : Int :=
  if (i = 0 ∧ j = 0) ∨ (i + 1 = N ∧ j + 1 = N) ∨ i = j + 1 then -1
  else if j = i + 1 then 1 else 0

/-- Exact integer entry $M_{kr}$ of the Legendre derivative matrix. -/
@[expose] def matrixMIntEntry (k r : ℕ) : Int :=
  if r < k ∧ (k + r) % 2 = 1 then 2 * (2 * Int.ofNat r + 1) else 0

/-- Integer-scaled numerator matrix for $\mathcal{A}$ in Table I certificates. -/
@[expose] def evalMathcalANum (n N l : ℕ)
    (A_z : List (List Int)) (c_Anum c_Aden Dnum Dden : Int)
    (Einv_z : List (List Int)) (S_E : Int)
    (K1_z K2_z : List Int) (S_K : Int) : List (List Int) :=
  let dim := n + N + l
  (List.range dim).map fun r ↦
    (List.range dim).map fun c ↦
      if r < n ∧ c < n then
        2 * Dnum * S_E * S_K * c_Anum * intMatGet A_z r c
      else if n ≤ r ∧ r < n + N ∧ c < n then
        12 * Int.ofNat (N - 1) * Dden * c_Aden *
          intMatGet Einv_z (r - n) (N - 1) * intVecGet K2_z c
      else if n ≤ r ∧ r < n + N ∧ n ≤ c ∧ c < n + N then
        6 * Int.ofNat (N - 1) * Dden * c_Aden *
          ((List.range N).foldl (fun acc k ↦
            acc + intMatGet Einv_z (r - n) k *
              (S_K * adIntEntry N k (c - n) +
                if k + 1 = N then 2 * intVecGet K1_z (c - n) else 0)) 0)
      else if n + N ≤ r ∧ n + N ≤ c then
        -(2 * Dden * S_E * c_Aden * S_K * matrixMIntEntry (r - (n + N)) (c - (n + N)))
      else 0

/-- Integer-scaled augmented gain vector $\bar{K}$ in Table I certificates. -/
@[expose] def evalBarKVecNum (n N l : ℕ) (K1_z K2_z : List Int) : List Int :=
  (List.range (n + N + l)).map fun idx ↦
    if idx < n then intVecGet K2_z idx
    else if idx < n + N then intVecGet K1_z (idx - n)
    else 0

/-- Integer-scaled numerator matrix for $-\Lambda$ in Table I certificates. -/
@[expose] def evalNegLambdaNum (n N l : ℕ)
    (A_z : List (List Int)) (c_Anum c_Aden : Int)
    (B_z : List Int) (c_Bnum c_Bden : Int)
    (Dnum Dden : Int) (Einv_z : List (List Int)) (S_E : Int)
    (K1_z K2_z : List Int) (S_K : Int)
    (P_z : List (List Int)) (S_P : Int) : List (List Int) :=
  let dim := n + N + l
  let S_A := 2 * Dnum * S_E * c_Aden * S_K
  let mA := evalMathcalANum n N l A_z c_Anum c_Aden Dnum Dden Einv_z S_E K1_z K2_z S_K
  let bK := evalBarKVecNum n N l K1_z K2_z
  let cKK := 2 * Dnum * S_E * c_Aden * S_P * c_Bden
  let cB1 := S_A * Dden * c_Bden
  let cQ := 2 * Dden * S_E * c_Aden * S_K * S_P * Dden * S_K * c_Bden
  let cB2 := S_A * Dden * S_K
  let S_lam := S_A * S_P * Dden * S_K * c_Bden
  (List.range (dim + 1)).map fun r ↦
    (List.range (dim + 1)).map fun c ↦
      if r < dim then
        if c < dim then
          let ap := (List.range dim).foldl (fun acc k ↦
            acc + intMatGet mA k r * intMatGet P_z k c +
              intMatGet P_z r k * intMatGet mA k c) 0;
          let pb1k := (List.range l).foldl (fun acc k ↦
            acc + intMatGet P_z r (n + N + k)) 0 * intVecGet bK c +
            intVecGet bK r * (List.range l).foldl (fun acc k ↦
              acc + intMatGet P_z (n + N + k) c) 0;
          let qterm := if r = c ∧ n + N ≤ r then
            cQ * (2 * Int.ofNat (r - (n + N)) + 1) else 0;
          let psi := Dden * S_K * c_Bden * ap +
            cKK * (Dnum + Dden) * intVecGet bK r * intVecGet bK c -
            qterm + cB1 * pb1k;
          (-psi)
        else
          let pb2 := (List.range n).foldl (fun acc i ↦
            acc + intMatGet P_z r i * (c_Bnum * intVecGet B_z i)) 0 -
            c_Bden * (List.range l).foldl (fun acc k ↦
              acc + intMatGet P_z r (n + N + k) * (if k % 2 = 0 then 1 else -1)) 0;
          -(cB2 * pb2)
      else
        if c < dim then
          let b2p := (List.range n).foldl (fun acc i ↦
            acc + (c_Bnum * intVecGet B_z i) * intMatGet P_z i c) 0 -
            c_Bden * (List.range l).foldl (fun acc k ↦
              acc + (if k % 2 = 0 then 1 else -1) * intMatGet P_z (n + N + k) c) 0;
          -(cB2 * b2p)
        else
          S_lam

/-- Boolean checker verifying $|M_1 - M_2| \le \text{err}$ entrywise on $m \times m$ integer
matrices. -/
@[expose] def isIntMatDiffLe (m : ℕ) (M1 M2 : List (List Int)) (err : Int) : Bool :=
  (List.range m).all fun i ↦
    (List.range m).all fun j ↦
      decide (|intMatGet M1 i j - intMatGet M2 i j| ≤ err)

private lemma isIntMatDiffLe_spec {m : ℕ} {M1 M2 : List (List Int)} {err : Int}
    (h : isIntMatDiffLe m M1 M2 err = true) {i j : ℕ} (hi : i < m) (hj : j < m) :
    |intMatGet M1 i j - intMatGet M2 i j| ≤ err := by
  simp only [isIntMatDiffLe, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h i hi j hj

private lemma augIdxEquiv_inl_inl {n N l : ℕ} (i : Fin n) :
    (augIdxEquiv n N l (Sum.inl (Sum.inl i))).val = i.val := rfl

private lemma augIdxEquiv_inl_inr {n N l : ℕ} (j : Fin N) :
    (augIdxEquiv n N l (Sum.inl (Sum.inr j))).val = n + j.val := rfl

private lemma augIdxEquiv_inr {n N l : ℕ} (k : Fin l) :
    (augIdxEquiv n N l (Sum.inr k)).val = n + N + k.val := rfl

private lemma lambdaIdxEquiv_inl {n N l : ℕ} (x : AugIdx n N l) :
    (lambdaIdxEquiv n N l (Sum.inl x)).val = (augIdxEquiv n N l x).val := rfl

private lemma lambdaIdxEquiv_inr_val {n N l : ℕ} (u : Fin 1) :
    (lambdaIdxEquiv n N l (Sum.inr u)).val = n + N + l + u.val := rfl

private lemma lambdaIdxEquiv_inr {n N l : ℕ} (u : Fin 1) :
    (lambdaIdxEquiv n N l (Sum.inr u)).val = n + N + l := by
  rw [lambdaIdxEquiv_inr_val, Fin.eq_zero u, Fin.val_zero, Nat.add_zero]

private lemma intMatGet_map_map (m : ℕ) (f : ℕ → ℕ → Int) {i j : ℕ} (hi : i < m) (hj : j < m) :
    intMatGet ((List.range m).map fun r ↦ (List.range m).map fun c ↦ f r c) i j = f i j := by
  simp [intMatGet, List.getD_eq_getElem?_getD, hi, hj]

private lemma intVecGet_map (m : ℕ) (f : ℕ → Int) {i : ℕ} (hi : i < m) :
    intVecGet ((List.range m).map f) i = f i := by
  simp [intVecGet, List.getD_eq_getElem?_getD, hi]

private lemma sum_augIdx {n N l : ℕ} (f : AugIdx n N l → ℝ) :
    (∑ x : AugIdx n N l, f x) =
      ∑ r : Fin (n + N + l), f ((augIdxEquiv n N l).symm r) :=
  (Equiv.sum_comp (augIdxEquiv n N l).symm f).symm

private lemma tildeAdOfGains_def {N : ℕ} (D : ℝ) (K1 : Matrix (Fin 1) (Fin N) ℝ) :
    tildeAdOfGains D K1 = (matrixEd D N)⁻¹ * (matrixAd N + matrixBd N * K1) := rfl

private lemma tildeBdOfGains_def {n N : ℕ} (D : ℝ) (K2 : Matrix (Fin 1) (Fin n) ℝ) :
    tildeBdOfGains D K2 = (matrixEd D N)⁻¹ * (matrixBd N * K2) := rfl

private lemma mathcalAOfGains_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : ℝ) (N l : ℕ) (K1 : Matrix (Fin 1) (Fin N) ℝ) (K2 : Matrix (Fin 1) (Fin n) ℝ) :
    mathcalAOfGains A D N l K1 K2 =
      Matrix.fromBlocks
        (Matrix.fromBlocks A 0 (tildeBdOfGains D K2) (tildeAdOfGains D K1))
        0 0 (-(1 / D) • matrixM l) := rfl

private lemma matrixAd_apply_eq (N : ℕ) (i j : Fin N) :
    matrixAd N i j = (1 / 2 : ℝ) *
      if (i.val = 0 ∧ j.val = 0) ∨ (i.val + 1 = N ∧ j.val + 1 = N) ∨ i.val = j.val + 1
      then -1 else if j.val = i.val + 1 then 1 else 0 := rfl

private lemma matrixBd_apply_eq (N : ℕ) (i : Fin N) (j : Fin 1) :
    matrixBd N i j = if i.val + 1 = N then 1 else 0 := rfl

private lemma barKOfGains_inl_inl {n N l : ℕ}
    (K1 : Matrix (Fin 1) (Fin N) ℝ) (K2 : Matrix (Fin 1) (Fin n) ℝ)
    (r : Fin 1) (i : Fin n) :
    barKOfGains l K1 K2 r (Sum.inl (Sum.inl i)) = K2 r i := rfl

private lemma barKOfGains_inl_inr {n N l : ℕ}
    (K1 : Matrix (Fin 1) (Fin N) ℝ) (K2 : Matrix (Fin 1) (Fin n) ℝ)
    (r : Fin 1) (j : Fin N) :
    barKOfGains l K1 K2 r (Sum.inl (Sum.inr j)) = K1 r j := rfl

private lemma barKOfGains_inr {n N l : ℕ}
    (K1 : Matrix (Fin 1) (Fin N) ℝ) (K2 : Matrix (Fin 1) (Fin n) ℝ)
    (r : Fin 1) (k : Fin l) :
    barKOfGains l K1 K2 r (Sum.inr k) = 0 := rfl

private lemma barQ_def (n N l : ℕ) :
    barQ n N l = Matrix.fromBlocks 0 0 0 (matrixQ l) := rfl

private lemma matrixQ_def (l : ℕ) :
    matrixQ l = Matrix.diagonal fun k : Fin l ↦ 2 * (k : ℝ) + 1 := rfl

private lemma matrixPsiOfGains_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : ℝ) (N l : ℕ) (K1 : Matrix (Fin 1) (Fin N) ℝ) (K2 : Matrix (Fin 1) (Fin n) ℝ)
    (P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ) (α : ℝ) :
    matrixPsiOfGains A D N l K1 K2 P α =
      (mathcalAOfGains A D N l K1 K2)ᵀ * P + P * (mathcalAOfGains A D N l K1 K2) +
        (α * (1 + D)) • ((barKOfGains l K1 K2)ᵀ * (barKOfGains l K1 K2)) -
        (α / D) • (barQ n N l) +
        P * (mathcalB1 n N l) * (barKOfGains l K1 K2) +
        (barKOfGains l K1 K2)ᵀ * (mathcalB1 n N l)ᵀ * P := rfl

private lemma matrixLambdaOfGains_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (D : ℝ) (N l : ℕ)
    (K1 : Matrix (Fin 1) (Fin N) ℝ) (K2 : Matrix (Fin 1) (Fin n) ℝ)
    (P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ) (α : ℝ) :
    matrixLambdaOfGains A B D N l K1 K2 P α =
      Matrix.fromBlocks (matrixPsiOfGains A D N l K1 K2 P α) (P * mathcalB2 B N l)
        ((mathcalB2 B N l)ᵀ * P) (Matrix.of fun _ _ ↦ -α) := rfl

private lemma evalMathcalANum_eq {n N l : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} (A_z : List (List Int)) {c_Anum c_Aden : Int} (hcA : 0 < c_Aden)
    (hA : ∀ i j : Fin n, A i j = (c_Anum : ℝ) * (intMatGet A_z i.val j.val : ℝ) / (c_Aden : ℝ))
    {D : ℝ} {Dnum Dden : Int} (hD : D = (Dnum : ℝ) / (Dden : ℝ)) (hDn : 0 < Dnum) (hDd : 0 < Dden)
    (Einv_z : List (List Int)) {S_E : Int} (hSE : 0 < S_E)
    (hEdinv : isEdInvInt N S_E Einv_z = true)
    {K1 : Matrix (Fin 1) (Fin N) ℝ} (K1_z : List Int)
    {K2 : Matrix (Fin 1) (Fin n) ℝ} (K2_z : List Int)
    {S_K : Int} (hSK : 0 < S_K)
    (hK1 : ∀ j : Fin N, K1 0 j = (intVecGet K1_z j.val : ℝ) / (S_K : ℝ))
    (hK2 : ∀ i : Fin n, K2 0 i = (intVecGet K2_z i.val : ℝ) / (S_K : ℝ))
    (x y : AugIdx n N l) :
    mathcalAOfGains A D N l K1 K2 x y =
      (intMatGet (evalMathcalANum n N l A_z c_Anum c_Aden Dnum Dden Einv_z S_E K1_z K2_z S_K)
        (augIdxEquiv n N l x).val (augIdxEquiv n N l y).val : ℝ) /
        ((2 * Dnum * S_E * c_Aden * S_K : Int) : ℝ) := by
  have hDn_pos : (0 : ℝ) < (Dnum : ℝ) := by exact_mod_cast hDn
  have hDd_pos : (0 : ℝ) < (Dden : ℝ) := by exact_mod_cast hDd
  have hSE_pos : (0 : ℝ) < (S_E : ℝ) := by exact_mod_cast hSE
  have hcA_pos : (0 : ℝ) < (c_Aden : ℝ) := by exact_mod_cast hcA
  have hSK_pos : (0 : ℝ) < (S_K : ℝ) := by exact_mod_cast hSK
  have hDpos : 0 < D := by rw [hD]; exact div_pos hDn_pos hDd_pos
  have hEd := inv_matrixEd_of_isEdInvInt hD hDn hDd hN hSE Einv_z hEdinv
  have hDden_nat : (Dden.toNat : ℝ) = (Dden : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hDd.le
  have hx := (augIdxEquiv n N l x).isLt
  have hy := (augIdxEquiv n N l y).isLt
  rw [evalMathcalANum, intMatGet_map_map (n + N + l) _ hx hy]
  rcases x with (i | j) | k <;> rcases y with (i' | j') | k'
  · simp only [mathcalAOfGains_def, Matrix.fromBlocks_apply₁₁, augIdxEquiv_inl_inl, i.isLt,
      i'.isLt, and_self, ↓reduceIte, hA i i']
    push_cast; field_simp
  · have hif1 : ¬(i.val < n ∧ n + j'.val < n) := by omega
    have hif2 : ¬(n ≤ i.val ∧ i.val < n + N ∧ n + j'.val < n) := by omega
    have hif3 : ¬(n ≤ i.val ∧ i.val < n + N ∧ n ≤ n + j'.val ∧ n + j'.val < n + N) := by
      have := i.isLt; omega
    have hif4 : ¬(n + N ≤ i.val ∧ n + N ≤ n + j'.val) := by
      have := i.isLt; omega
    simp only [mathcalAOfGains_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, augIdxEquiv_inl_inl, augIdxEquiv_inl_inr,
      eq_false hif1, eq_false hif2, eq_false hif3, eq_false hif4, ↓reduceIte,
      Int.cast_zero, zero_div]
  · have hif1 : ¬(i.val < n ∧ n + N + k'.val < n) := by omega
    have hif2 : ¬(n ≤ i.val ∧ i.val < n + N ∧ n + N + k'.val < n) := by omega
    have hif3 : ¬(n ≤ i.val ∧ i.val < n + N ∧ n ≤ n + N + k'.val ∧ n + N + k'.val < n + N) := by
      have := i.isLt; omega
    have hif4 : ¬(n + N ≤ i.val ∧ n + N ≤ n + N + k'.val) := by
      have := i.isLt; omega
    simp only [mathcalAOfGains_def, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      augIdxEquiv_inl_inl, augIdxEquiv_inr,
      eq_false hif1, eq_false hif2, eq_false hif3, eq_false hif4, ↓reduceIte,
      Int.cast_zero, zero_div]
  · simp only [mathcalAOfGains_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      tildeBdOfGains_def, augIdxEquiv_inl_inr, augIdxEquiv_inl_inl, hEd, Matrix.mul_apply,
      Matrix.of_apply, matrixBd_apply_eq, Fin.sum_univ_one]
    have hif1 : ¬(n + j.val < n ∧ i'.val < n) := by omega
    have hif2 : n ≤ n + j.val ∧ n + j.val < n + N ∧ i'.val < n := ⟨by omega, by omega, i'.isLt⟩
    simp only [eq_false hif1, eq_true hif2, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
    · simp only [show N - 1 + 1 = N by omega, ↓reduceIte, hK2 i', Int.ofNat_eq_natCast]
      push_cast; rw [hDden_nat]; field_simp; ring
    · intro b _ hne
      have : b.val + 1 ≠ N := by
        intro h; apply hne; ext; simp; omega
      simp [this]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [mathcalAOfGains_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
      tildeAdOfGains_def, augIdxEquiv_inl_inr, hEd, Matrix.mul_apply, Matrix.add_apply,
      matrixAd_apply_eq, matrixBd_apply_eq, Matrix.of_apply, Fin.sum_univ_one]
    have hif1 : ¬(n + j.val < n ∧ n + j'.val < n) := by omega
    have hif2 : ¬(n ≤ n + j.val ∧ n + j.val < n + N ∧ n + j'.val < n) := by omega
    have hif3 : n ≤ n + j.val ∧ n + j.val < n + N ∧ n ≤ n + j'.val ∧ n + j'.val < n + N :=
      ⟨by omega, by omega, by omega, by omega⟩
    simp only [eq_false hif1, eq_false hif2, eq_true hif3, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [foldl_add_range_int, zero_add]
    have hsum : (∑ k : Fin N,
        (((6 * (N - 1) * Dden.toNat : ℕ) : ℝ) * (intMatGet Einv_z j.val k.val : ℝ) /
          ((Dnum : ℝ) * (S_E : ℝ))) *
        ((1 / 2 : ℝ) * (if (k.val = 0 ∧ j'.val = 0) ∨ (k.val + 1 = N ∧ j'.val + 1 = N) ∨
            k.val = j'.val + 1 then -1 else if j'.val = k.val + 1 then 1 else 0) +
          (if k.val + 1 = N then 1 else 0) * K1 0 j')) =
        (((6 * Int.ofNat (N - 1) * Dden * c_Aden *
            ∑ k ∈ Finset.range N, intMatGet Einv_z j.val k *
              (S_K * adIntEntry N k j'.val +
                if k + 1 = N then 2 * intVecGet K1_z j'.val else 0) : Int) : ℝ)) /
          ((2 * Dnum * S_E * c_Aden * S_K : Int) : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦
        (((6 * (N - 1) * Dden.toNat : ℕ) : ℝ) * (intMatGet Einv_z j.val k : ℝ) /
          ((Dnum : ℝ) * (S_E : ℝ))) *
        ((1 / 2 : ℝ) * (if (k = 0 ∧ j'.val = 0) ∨ (k + 1 = N ∧ j'.val + 1 = N) ∨
            k = j'.val + 1 then -1 else if j'.val = k + 1 then 1 else 0) +
          (if k + 1 = N then 1 else 0) * K1 0 j')) N]
      simp only [Int.ofNat_eq_natCast]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have had : (if (k = 0 ∧ j'.val = 0) ∨ (k + 1 = N ∧ j'.val + 1 = N) ∨
          k = j'.val + 1 then (-1 : ℝ) else if j'.val = k + 1 then 1 else 0) =
          (adIntEntry N k j'.val : ℝ) := by
        dsimp only [adIntEntry]; split_ifs <;> simp
      rw [had, hK1 j', hDden_nat]
      by_cases hkn : k + 1 = N <;> simp [hkn] <;> field_simp
    exact hsum
  · have hif1 : ¬(n + j.val < n ∧ n + N + k'.val < n) := by omega
    have hif2 : ¬(n ≤ n + j.val ∧ n + j.val < n + N ∧ n + N + k'.val < n) := by omega
    have hif3 : ¬(n ≤ n + j.val ∧ n + j.val < n + N ∧
        n ≤ n + N + k'.val ∧ n + N + k'.val < n + N) := by omega
    have hif4 : ¬(n + N ≤ n + j.val ∧ n + N ≤ n + N + k'.val) := by
      have := j.isLt; omega
    simp only [mathcalAOfGains_def, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      augIdxEquiv_inl_inr, augIdxEquiv_inr,
      eq_false hif1, eq_false hif2, eq_false hif3, eq_false hif4, ↓reduceIte,
      Int.cast_zero, zero_div]
  · have hif1 : ¬(n + N + k.val < n ∧ i'.val < n) := by omega
    have hif2 : ¬(n ≤ n + N + k.val ∧ n + N + k.val < n + N ∧ i'.val < n) := by omega
    have hif3 : ¬(n ≤ n + N + k.val ∧ n + N + k.val < n + N ∧
        n ≤ i'.val ∧ i'.val < n + N) := by omega
    have hif4 : ¬(n + N ≤ n + N + k.val ∧ n + N ≤ i'.val) := by
      have := i'.isLt; omega
    simp only [mathcalAOfGains_def, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
      augIdxEquiv_inr, augIdxEquiv_inl_inl,
      eq_false hif1, eq_false hif2, eq_false hif3, eq_false hif4, ↓reduceIte,
      Int.cast_zero, zero_div]
  · have hif1 : ¬(n + N + k.val < n ∧ n + j'.val < n) := by omega
    have hif2 : ¬(n ≤ n + N + k.val ∧ n + N + k.val < n + N ∧ n + j'.val < n) := by omega
    have hif3 : ¬(n ≤ n + N + k.val ∧ n + N + k.val < n + N ∧
        n ≤ n + j'.val ∧ n + j'.val < n + N) := by omega
    have hif4 : ¬(n + N ≤ n + N + k.val ∧ n + N ≤ n + j'.val) := by
      have := j'.isLt; omega
    simp only [mathcalAOfGains_def, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
      augIdxEquiv_inr, augIdxEquiv_inl_inr,
      eq_false hif1, eq_false hif2, eq_false hif3, eq_false hif4, ↓reduceIte,
      Int.cast_zero, zero_div]
  · simp only [mathcalAOfGains_def, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul,
      matrixM_apply, augIdxEquiv_inr]
    have hif1 : ¬(n + N + k.val < n ∧ n + N + k'.val < n) := by omega
    have hif2 : ¬(n ≤ n + N + k.val ∧ n + N + k.val < n + N ∧ n + N + k'.val < n) := by omega
    have hif3 : ¬(n ≤ n + N + k.val ∧ n + N + k.val < n + N ∧
      n ≤ n + N + k'.val ∧ n + N + k'.val < n + N) := by omega
    have hif4 : n + N ≤ n + N + k.val ∧ n + N ≤ n + N + k'.val := ⟨by omega, by omega⟩
    simp only [eq_false hif1, eq_false hif2, eq_false hif3, eq_true hif4, ↓reduceIte,
      Nat.add_sub_cancel_left]
    have hM : (if k'.val < k.val then
        (2 * (k'.val : ℝ) + 1) * (1 - (-1 : ℝ) ^ (k.val + k'.val)) else 0) =
        (matrixMIntEntry k.val k'.val : ℝ) := by
      dsimp only [matrixMIntEntry]
      by_cases hlt : k'.val < k.val
      · have hmod := Nat.even_or_odd (k.val + k'.val)
        rcases hmod with he | ho
        · have hm : (k.val + k'.val) % 2 = 0 := Nat.even_iff.mp he
          simp [hlt, hm, he.neg_one_pow]
        · have hm : (k.val + k'.val) % 2 = 1 := Nat.odd_iff.mp ho
          simp only [hlt, hm, ho.neg_one_pow, ↓reduceIte, and_self, Int.ofNat_eq_natCast]
          push_cast; ring
      · simp [hlt]
    rw [hM, hD]
    push_cast; field_simp

private lemma evalBarKVecNum_eq {n N l : ℕ}
    {K1 : Matrix (Fin 1) (Fin N) ℝ} (K1_z : List Int)
    {K2 : Matrix (Fin 1) (Fin n) ℝ} (K2_z : List Int)
    {S_K : Int}
    (hK1 : ∀ j : Fin N, K1 0 j = (intVecGet K1_z j.val : ℝ) / (S_K : ℝ))
    (hK2 : ∀ i : Fin n, K2 0 i = (intVecGet K2_z i.val : ℝ) / (S_K : ℝ))
    (x : AugIdx n N l) :
    barKOfGains l K1 K2 0 x =
      (intVecGet (evalBarKVecNum n N l K1_z K2_z) (augIdxEquiv n N l x).val : ℝ) / (S_K : ℝ) := by
  have hx := (augIdxEquiv n N l x).isLt
  rw [evalBarKVecNum, intVecGet_map (n + N + l) _ hx]
  rcases x with (i | j) | k
  · simp [barKOfGains_inl_inl, augIdxEquiv_inl_inl, i.isLt, hK2 i]
  · have h1 : ¬(n + j.val < n) := by omega
    have h2 : n + j.val < n + N := by omega
    simp [barKOfGains_inl_inr, augIdxEquiv_inl_inr, h1, h2, hK1 j]
  · have h1 : ¬(n + N + k.val < n) := by omega
    have h2 : ¬(n + N + k.val < n + N) := by omega
    simp [barKOfGains_inr, augIdxEquiv_inr, h1, h2]

theorem evalNegLambdaNum_eq {n N l : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} (A_z : List (List Int)) {c_Anum c_Aden : Int} (hcA : 0 < c_Aden)
    (hA : ∀ i j : Fin n, A i j = (c_Anum : ℝ) * (intMatGet A_z i.val j.val : ℝ) / (c_Aden : ℝ))
    {B : Matrix (Fin n) (Fin 1) ℝ} (B_z : List Int) {c_Bnum c_Bden : Int} (hcB : 0 < c_Bden)
    (hB : ∀ i : Fin n, B i 0 = (c_Bnum : ℝ) * (intVecGet B_z i.val : ℝ) / (c_Bden : ℝ))
    {D : ℝ} {Dnum Dden : Int} (hD : D = (Dnum : ℝ) / (Dden : ℝ)) (hDn : 0 < Dnum) (hDd : 0 < Dden)
    (Einv_z : List (List Int)) {S_E : Int} (hSE : 0 < S_E)
    (hEdinv : isEdInvInt N S_E Einv_z = true)
    {K1 : Matrix (Fin 1) (Fin N) ℝ} (K1_z : List Int)
    {K2 : Matrix (Fin 1) (Fin n) ℝ} (K2_z : List Int)
    {S_K : Int} (hSK : 0 < S_K)
    (hK1 : ∀ j : Fin N, K1 0 j = (intVecGet K1_z j.val : ℝ) / (S_K : ℝ))
    (hK2 : ∀ i : Fin n, K2 0 i = (intVecGet K2_z i.val : ℝ) / (S_K : ℝ))
    {P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ} (P_z : List (List Int)) {S_P : Int} (hSP : 0 < S_P)
    (hP : ∀ x y : AugIdx n N l,
      P x y = (intMatGet P_z (augIdxEquiv n N l x).val (augIdxEquiv n N l y).val : ℝ) / (S_P : ℝ))
    (r c : LambdaIdx n N l) :
    (-matrixLambdaOfGains A B D N l K1 K2 P 1) r c =
      (intMatGet (evalNegLambdaNum n N l A_z c_Anum c_Aden B_z c_Bnum c_Bden
        Dnum Dden Einv_z S_E K1_z K2_z S_K P_z S_P)
        (lambdaIdxEquiv n N l r).val (lambdaIdxEquiv n N l c).val : ℝ) /
        (((2 * Dnum * S_E * c_Aden * S_K) * S_P * Dden * S_K * c_Bden : Int) : ℝ) := by
  have hDn_pos : (0 : ℝ) < (Dnum : ℝ) := by exact_mod_cast hDn
  have hDd_pos : (0 : ℝ) < (Dden : ℝ) := by exact_mod_cast hDd
  have hSE_pos : (0 : ℝ) < (S_E : ℝ) := by exact_mod_cast hSE
  have hcA_pos : (0 : ℝ) < (c_Aden : ℝ) := by exact_mod_cast hcA
  have hcB_pos : (0 : ℝ) < (c_Bden : ℝ) := by exact_mod_cast hcB
  have hSK_pos : (0 : ℝ) < (S_K : ℝ) := by exact_mod_cast hSK
  have hSP_pos : (0 : ℝ) < (S_P : ℝ) := by exact_mod_cast hSP
  have hDpos : 0 < D := by rw [hD]; exact div_pos hDn_pos hDd_pos
  have hr := (lambdaIdxEquiv n N l r).isLt
  have hc := (lambdaIdxEquiv n N l c).isLt
  rw [evalNegLambdaNum, intMatGet_map_map (n + N + l + 1) _ hr hc]
  let mA := evalMathcalANum n N l A_z c_Anum c_Aden Dnum Dden Einv_z S_E K1_z K2_z S_K
  let bK := evalBarKVecNum n N l K1_z K2_z
  have hmA := evalMathcalANum_eq (l := l) hN A_z hcA hA hD hDn hDd Einv_z hSE hEdinv
    K1_z K2_z hSK hK1 hK2
  have hbK := evalBarKVecNum_eq (l := l) K1_z K2_z hK1 hK2
  rcases r with x | u <;> rcases c with y | v
  · have hx := (augIdxEquiv n N l x).isLt
    have hy := (augIdxEquiv n N l y).isLt
    simp only [Matrix.neg_apply, matrixLambdaOfGains_def, Matrix.fromBlocks_apply₁₁,
      lambdaIdxEquiv_inl, hx, hy, ↓reduceIte]
    simp_rw [add_assoc]
    rw [foldl_add_range_int, foldl_add_range_int, foldl_add_range_int, zero_add, zero_add,
      zero_add]
    have hap : (((mathcalAOfGains A D N l K1 K2)ᵀ * P +
        P * mathcalAOfGains A D N l K1 K2) x y) =
        (((∑ k ∈ Finset.range (n + N + l),
            (intMatGet mA k (augIdxEquiv n N l x).val *
                intMatGet P_z k (augIdxEquiv n N l y).val +
              intMatGet P_z (augIdxEquiv n N l x).val k *
                intMatGet mA k (augIdxEquiv n N l y).val) : Int) : ℝ)) /
          (((2 * Dnum * S_E * c_Aden * S_K) * S_P : Int) : ℝ) := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [← Finset.sum_add_distrib, sum_augIdx]
      push_cast
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦
        (intMatGet mA k (augIdxEquiv n N l x).val : ℝ) *
          (intMatGet P_z k (augIdxEquiv n N l y).val : ℝ) +
        (intMatGet P_z (augIdxEquiv n N l x).val k : ℝ) *
          (intMatGet mA k (augIdxEquiv n N l y).val : ℝ))]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hmA, hmA, hP, hP, Equiv.apply_symm_apply]
      dsimp only [mA]
      push_cast; field_simp
    have hpb1 : ((P * mathcalB1 n N l * barKOfGains l K1 K2 +
        (barKOfGains l K1 K2)ᵀ * (mathcalB1 n N l)ᵀ * P) x y) =
        ((((∑ k ∈ Finset.range l, intMatGet P_z (augIdxEquiv n N l x).val (n + N + k)) *
              intVecGet bK (augIdxEquiv n N l y).val +
            intVecGet bK (augIdxEquiv n N l x).val *
              ∑ k ∈ Finset.range l, intMatGet P_z (n + N + k) (augIdxEquiv n N l y).val : Int) :
            ℝ)) / ((S_P * S_K : Int) : ℝ) := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_one, Fintype.sum_sum_type, mathcalB1_inl, mul_zero, zero_mul,
        Finset.sum_const_zero, zero_add, mathcalB1_inr, vecLD_apply, mul_one]
      rw [hbK x, hbK y]
      have hp1 : (∑ k : Fin l, P x (Sum.inr k)) =
          ((∑ k ∈ Finset.range l, intMatGet P_z (augIdxEquiv n N l x).val (n + N + k) : Int) :
            ℝ) / (S_P : ℝ) := by
        push_cast
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦
          (intMatGet P_z (augIdxEquiv n N l x).val (n + N + k) : ℝ))]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hP x (Sum.inr k), augIdxEquiv_inr]
      have hp2 : (∑ k : Fin l, P (Sum.inr k) y) =
          ((∑ k ∈ Finset.range l, intMatGet P_z (n + N + k) (augIdxEquiv n N l y).val : Int) :
            ℝ) / (S_P : ℝ) := by
        push_cast
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦
          (intMatGet P_z (n + N + k) (augIdxEquiv n N l y).val : ℝ))]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hP (Sum.inr k) y, augIdxEquiv_inr]
      have hy_sum : (∑ x_1 : Fin l,
            (intVecGet (evalBarKVecNum n N l K1_z K2_z) (augIdxEquiv n N l x).val : ℝ) /
              (S_K : ℝ) * P (Sum.inr x_1) y) =
          ((intVecGet (evalBarKVecNum n N l K1_z K2_z) (augIdxEquiv n N l x).val : ℝ) /
            (S_K : ℝ)) * ∑ k : Fin l, P (Sum.inr k) y := (Finset.mul_sum _ _ _).symm
      rw [hp1, hy_sum, hp2]
      dsimp only [bK]
      push_cast
      field_simp
    have hq : ((1 / D) • barQ n N l) x y =
        ((if (augIdxEquiv n N l x).val = (augIdxEquiv n N l y).val ∧
            n + N ≤ (augIdxEquiv n N l x).val then
          2 * Int.ofNat ((augIdxEquiv n N l x).val - (n + N)) + 1 else 0 : Int) : ℝ) *
          (Dden : ℝ) / (Dnum : ℝ) := by
      rcases x with (i | j) | k <;> rcases y with (i' | j') | k'
      · simp [barQ_def, augIdxEquiv_inl_inl, show ¬(n + N ≤ i.val) by omega]
      · simp [barQ_def, augIdxEquiv_inl_inl, augIdxEquiv_inl_inr, show ¬(n + N ≤ i.val) by omega]
      · simp [barQ_def, augIdxEquiv_inl_inl, augIdxEquiv_inr, show ¬(n + N ≤ i.val) by omega]
      · simp [barQ_def, augIdxEquiv_inl_inr, augIdxEquiv_inl_inl,
          show ¬(n + N ≤ n + j.val) by omega]
      · simp [barQ_def, augIdxEquiv_inl_inr, show ¬(n + N ≤ n + j.val) by omega]
      · simp [barQ_def, augIdxEquiv_inl_inr, augIdxEquiv_inr, show ¬(n + N ≤ n + j.val) by omega]
      · simp [barQ_def, augIdxEquiv_inr, augIdxEquiv_inl_inl, show n + N + k.val ≠ i'.val by omega]
      · simp [barQ_def, augIdxEquiv_inr, augIdxEquiv_inl_inr,
          show n + N + k.val ≠ n + j'.val by omega]
      · simp only [barQ_def, Matrix.smul_apply, smul_eq_mul, Matrix.fromBlocks_apply₂₂,
          matrixQ_def, Matrix.diagonal_apply, augIdxEquiv_inr]
        rw [hD]
        by_cases hk : k = k'
        · subst hk
          have hnn : n + N ≤ n + N + k.val := by omega
          simp only [hnn, and_self, ↓reduceIte, Nat.add_sub_cancel_left, Int.ofNat_eq_natCast]
          push_cast; field_simp
        · have hkv : k.val ≠ k'.val := Fin.val_ne_of_ne hk
          simp [hk, hkv]
    have hkk : ((1 * (1 + D)) • ((barKOfGains l K1 K2)ᵀ * barKOfGains l K1 K2)) x y =
        ((Dnum + Dden : Int) : ℝ) * (intVecGet bK (augIdxEquiv n N l x).val : ℝ) *
          (intVecGet bK (augIdxEquiv n N l y).val : ℝ) / ((Dden : ℝ) * (S_K : ℝ) ^ 2) := by
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_one]
      rw [hbK x, hbK y, hD]
      push_cast; field_simp; ring
    have hpsi : matrixPsiOfGains A D N l K1 K2 P 1 x y =
        ((mathcalAOfGains A D N l K1 K2)ᵀ * P + P * mathcalAOfGains A D N l K1 K2) x y +
        ((1 * (1 + D)) • ((barKOfGains l K1 K2)ᵀ * barKOfGains l K1 K2)) x y -
        ((1 / D) • barQ n N l) x y +
        (P * mathcalB1 n N l * barKOfGains l K1 K2 +
          (barKOfGains l K1 K2)ᵀ * (mathcalB1 n N l)ᵀ * P) x y := by
      simp [matrixPsiOfGains_def, add_assoc]
    dsimp only [mA, bK] at hap hpb1 hkk
    rw [hpsi, hap, hkk, hq, hpb1]
    simp only [Nat.add_assoc]
    generalize
      (∑ k ∈ Finset.range (n + (N + l)),
        (intMatGet (evalMathcalANum n N l A_z c_Anum c_Aden Dnum Dden Einv_z S_E K1_z K2_z S_K) k
            (augIdxEquiv n N l x).val * intMatGet P_z k (augIdxEquiv n N l y).val +
          intMatGet P_z (augIdxEquiv n N l x).val k *
            intMatGet (evalMathcalANum n N l A_z c_Anum c_Aden Dnum Dden Einv_z S_E K1_z K2_z S_K) k
              (augIdxEquiv n N l y).val)) = sap
    generalize (∑ k ∈ Finset.range l, intMatGet P_z (augIdxEquiv n N l x).val (n + (N + k))) = sx
    generalize (∑ k ∈ Finset.range l, intMatGet P_z (n + (N + k)) (augIdxEquiv n N l y).val) = sy
    by_cases hq_cond : (augIdxEquiv n N l x).val = (augIdxEquiv n N l y).val ∧
        n + N ≤ (augIdxEquiv n N l x).val
    · simp only [eq_true hq_cond, ↓reduceIte, Int.ofNat_eq_natCast]
      push_cast; field_simp
    · simp only [eq_false hq_cond, ↓reduceIte, Int.cast_zero, zero_mul, zero_div, sub_zero]
      push_cast; field_simp
  · have hx := (augIdxEquiv n N l x).isLt
    have hv : ¬((n + N + l : ℕ) < n + N + l) := lt_irrefl _
    simp only [Matrix.neg_apply, matrixLambdaOfGains_def, Matrix.fromBlocks_apply₁₂,
      lambdaIdxEquiv_inl, lambdaIdxEquiv_inr, hx, hv, ↓reduceIte]
    rw [foldl_add_range_int, foldl_add_range_int, zero_add, zero_add]
    generalize hs1 : (∑ i ∈ Finset.range n,
      intMatGet P_z (augIdxEquiv n N l x).val i * (c_Bnum * intVecGet B_z i)) = s1
    generalize hs2 : (∑ k ∈ Finset.range l,
      intMatGet P_z (augIdxEquiv n N l x).val (n + N + k) *
        (if k % 2 = 0 then 1 else -1)) = s2
    have hpb2 : (P * mathcalB2 B N l) x v =
        ((s1 - c_Bden * s2 : Int) : ℝ) / ((S_P * c_Bden : Int) : ℝ) := by
      rw [Fin.eq_zero v]
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, mathcalB2_inl_inl,
        mathcalB2_inl_inr, mul_zero, Finset.sum_const_zero, add_zero, mathcalB2_inr, vecL0_apply]
      have h1 : (∑ i : Fin n, P x (Sum.inl (Sum.inl i)) * B i 0) =
          (s1 : ℝ) / ((S_P * c_Bden : Int) : ℝ) := by
        rw [← hs1]
        push_cast
        rw [← Fin.sum_univ_eq_sum_range (fun i ↦
          (intMatGet P_z (augIdxEquiv n N l x).val i : ℝ) *
            ((c_Bnum : ℝ) * (intVecGet B_z i : ℝ)))]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hP x (Sum.inl (Sum.inl i)), augIdxEquiv_inl_inl, hB i]
        field_simp
      have h2 : (∑ k : Fin l, P x (Sum.inr k) * -((-1 : ℝ) ^ k.val)) =
          -((c_Bden : ℝ) * (s2 : ℝ)) / ((S_P * c_Bden : Int) : ℝ) := by
        rw [← hs2]
        push_cast
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦
          (intMatGet P_z (augIdxEquiv n N l x).val (n + N + k) : ℝ) *
            (if k % 2 = 0 then (1 : ℝ) else -1))]
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hP x (Sum.inr k), augIdxEquiv_inr]
        have hpow : (-1 : ℝ) ^ k.val = if k.val % 2 = 0 then 1 else -1 := by
          rcases Nat.even_or_odd k.val with he | ho
          · simp [Nat.even_iff.mp he, he.neg_one_pow]
          · simp [Nat.odd_iff.mp ho, ho.neg_one_pow]
        rw [hpow]; field_simp
      rw [h1, h2]
      push_cast; ring
    rw [hpb2]
    push_cast; field_simp
  · have hy := (augIdxEquiv n N l y).isLt
    have hu : ¬((n + N + l : ℕ) < n + N + l) := lt_irrefl _
    simp only [Matrix.neg_apply, matrixLambdaOfGains_def, Matrix.fromBlocks_apply₂₁,
      lambdaIdxEquiv_inr, lambdaIdxEquiv_inl, hu, hy, ↓reduceIte]
    rw [foldl_add_range_int, foldl_add_range_int, zero_add, zero_add]
    generalize hs1 : (∑ i ∈ Finset.range n,
      (c_Bnum * intVecGet B_z i) * intMatGet P_z i (augIdxEquiv n N l y).val) = s1
    generalize hs2 : (∑ k ∈ Finset.range l,
      (if k % 2 = 0 then 1 else -1) *
        intMatGet P_z (n + N + k) (augIdxEquiv n N l y).val) = s2
    have hb2p : ((mathcalB2 B N l)ᵀ * P) u y =
        ((s1 - c_Bden * s2 : Int) : ℝ) / ((S_P * c_Bden : Int) : ℝ) := by
      rw [Fin.eq_zero u]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        mathcalB2_inl_inl, mathcalB2_inl_inr, zero_mul, Finset.sum_const_zero, add_zero,
        mathcalB2_inr, vecL0_apply]
      have h1 : (∑ i : Fin n, B i 0 * P (Sum.inl (Sum.inl i)) y) =
          (s1 : ℝ) / ((S_P * c_Bden : Int) : ℝ) := by
        rw [← hs1]
        push_cast
        rw [← Fin.sum_univ_eq_sum_range (fun i ↦
          ((c_Bnum : ℝ) * (intVecGet B_z i : ℝ)) *
            (intMatGet P_z i (augIdxEquiv n N l y).val : ℝ))]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hP (Sum.inl (Sum.inl i)) y, augIdxEquiv_inl_inl, hB i]
        field_simp
      have h2 : (∑ k : Fin l, -((-1 : ℝ) ^ k.val) * P (Sum.inr k) y) =
          -((c_Bden : ℝ) * (s2 : ℝ)) / ((S_P * c_Bden : Int) : ℝ) := by
        rw [← hs2]
        push_cast
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦
          (if k % 2 = 0 then (1 : ℝ) else -1) *
            (intMatGet P_z (n + N + k) (augIdxEquiv n N l y).val : ℝ))]
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hP (Sum.inr k) y, augIdxEquiv_inr]
        have hpow : (-1 : ℝ) ^ k.val = if k.val % 2 = 0 then 1 else -1 := by
          rcases Nat.even_or_odd k.val with he | ho
          · simp [Nat.even_iff.mp he, he.neg_one_pow]
          · simp [Nat.odd_iff.mp ho, ho.neg_one_pow]
        rw [hpow]; field_simp
      rw [h1, h2]
      push_cast; ring
    rw [hb2p]
    push_cast; field_simp
  · have hu : ¬((n + N + l : ℕ) < n + N + l) := lt_irrefl _
    simp only [Matrix.neg_apply, matrixLambdaOfGains_def, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, neg_neg, lambdaIdxEquiv_inr, hu, ↓reduceIte]
    push_cast; field_simp

theorem posDef_negLambda_of_intCheck {n N l : ℕ} (hN : 2 ≤ N)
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
    {ε M_E M_P M_K : ℝ} (hε : 0 ≤ ε)
    (hK1 : ∀ j : Fin N,
      |gainK1 A B K D N 0 j - (intVecGet K1_z j.val : ℝ) / (S_K : ℝ)| ≤ ε)
    (hK2 : ∀ i : Fin n,
      |gainK2 A K D 0 i - (intVecGet K2_z i.val : ℝ) / (S_K : ℝ)| ≤ ε)
    (hE : ∀ j : Fin N, |(matrixEd D N)⁻¹ j ⟨N - 1, by omega⟩| ≤ M_E)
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
        ε * (2 * (N : ℝ) * M_E * M_P + |1 * (1 + D)| * (2 * M_K + ε) +
          2 * M_P * (l : ℝ) ^ 2)) <
      (δ_L : ℝ) /
        (((2 * Dnum * S_E * c_Aden * S_K) * S_P * Dden * S_K * c_Bden : Int) : ℝ)) :
    (-matrixLambda A B K D N l P 1).PosDef := by
  let S_lam : Int := (2 * Dnum * S_E * c_Aden * S_K) * S_P * Dden * S_K * c_Bden
  have hSlam : 0 < S_lam := by
    have h1 : 0 < 2 * Dnum * S_E * c_Aden * S_K := by positivity
    positivity
  have hSlamR : (0 : ℝ) < (S_lam : ℝ) := by exact_mod_cast hSlam
  let K1' : Matrix (Fin 1) (Fin N) ℝ :=
    Matrix.of fun _ j ↦ (intVecGet K1_z j.val : ℝ) / (S_K : ℝ)
  let K2' : Matrix (Fin 1) (Fin n) ℝ :=
    Matrix.of fun _ i ↦ (intVecGet K2_z i.val : ℝ) / (S_K : ℝ)
  let M_ref : Matrix (LambdaIdx n N l) (LambdaIdx n N l) ℝ :=
    Matrix.of fun r c ↦
      ((M_L.getD (lambdaIdxEquiv n N l r).val []).getD (lambdaIdxEquiv n N l c).val 0 : ℝ) /
        (S_lam : ℝ)
  have hlow_fin := isGramAddDiagRows_lower δ_L S_lam hδL hSlam L_L M_L hLlen hLcol hgram
    (Matrix.of fun i j : Fin (n + N + l + 1) ↦
      ((M_L.getD i.val []).getD j.val 0 : ℝ) / (S_lam : ℝ))
    (fun _ _ ↦ rfl)
  have hlow : ∀ v : LambdaIdx n N l → ℝ,
      ((δ_L : ℝ) / (S_lam : ℝ)) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M_ref *ᵥ v) := by
    intro v
    let w : Fin (n + N + l + 1) → ℝ := fun i ↦ v ((lambdaIdxEquiv n N l).symm i)
    have hvw : v ⬝ᵥ v = w ⬝ᵥ w := by
      simp only [dotProduct, w]
      rw [← Equiv.sum_comp (lambdaIdxEquiv n N l).symm]
    have hvMv : v ⬝ᵥ (M_ref *ᵥ v) =
        w ⬝ᵥ ((Matrix.of fun i j : Fin (n + N + l + 1) ↦
          ((M_L.getD i.val []).getD j.val 0 : ℝ) / (S_lam : ℝ)) *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, M_ref, Matrix.of_apply, w]
      rw [← Equiv.sum_comp (lambdaIdxEquiv n N l).symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Equiv.sum_comp (lambdaIdxEquiv n N l).symm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    rw [hvw, hvMv]
    exact hlow_fin.2 w
  have hEval := evalNegLambdaNum_eq hN A_z hcA hA B_z hcB hB hD hDn hDd
    Einv_z hSE hEdinv (K1 := K1') (K2 := K2') K1_z K2_z hSK (fun _ ↦ rfl) (fun _ ↦ rfl) P_z hSP hP
  have hLip := abs_matrixLambdaOfGains_sub_le (by omega : 1 ≤ N) A B D
    (gainK1 A B K D N) K1' (gainK2 A K D) K2' P 1 hε hK1 hK2 hE hPB hKB
  have hnear : ∀ r c : LambdaIdx n N l,
      |(-matrixLambda A B K D N l P 1) r c - M_ref r c| ≤
        (err_L : ℝ) / (S_lam : ℝ) +
          ε * (2 * (N : ℝ) * M_E * M_P + |1 * (1 + D)| * (2 * M_K + ε) +
            2 * M_P * (l : ℝ) ^ 2) := by
    intro r c
    rw [matrixLambda_eq_ofGains]
    have h1 := hLip r c
    have h2 : |(-matrixLambdaOfGains A B D N l K1' K2' P 1) r c - M_ref r c| ≤
        (err_L : ℝ) / (S_lam : ℝ) := by
      rw [hEval r c]
      dsimp only [M_ref, Matrix.of_apply]
      rw [← sub_div, abs_div, abs_of_pos hSlamR]
      refine div_le_div_of_nonneg_right ?_ hSlamR.le
      exact_mod_cast isIntMatDiffLe_spec hdiff (lambdaIdxEquiv n N l r).isLt
        (lambdaIdxEquiv n N l c).isLt
    exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq (add_comm _ _))
  have hSymm : (-matrixLambda A B K D N l P 1).IsSymm :=
    (matrixLambda_isSymm A B K D N l hPsymm 1).neg
  -- Map to Fin (n + N + l + 1) to apply posDef_of_entrywise_near_posDefLower
  let M_fin : Matrix (Fin (n + N + l + 1)) (Fin (n + N + l + 1)) ℝ :=
    Matrix.of fun i j ↦ (-matrixLambda A B K D N l P 1)
      ((lambdaIdxEquiv n N l).symm i) ((lambdaIdxEquiv n N l).symm j)
  let M_ref_fin : Matrix (Fin (n + N + l + 1)) (Fin (n + N + l + 1)) ℝ :=
    Matrix.of fun i j ↦ M_ref ((lambdaIdxEquiv n N l).symm i) ((lambdaIdxEquiv n N l).symm j)
  have hSymm_fin : M_fin.IsSymm := by
    ext i j
    simp only [M_fin, Matrix.transpose_apply, Matrix.of_apply]
    have := congr_fun (congr_fun hSymm.eq ((lambdaIdxEquiv n N l).symm i))
      ((lambdaIdxEquiv n N l).symm j)
    simpa [Matrix.transpose_apply] using this
  have hlow_ref_fin : ∀ w : Fin (n + N + l + 1) → ℝ,
      ((δ_L : ℝ) / (S_lam : ℝ)) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (M_ref_fin *ᵥ w) := by
    intro w
    let v : LambdaIdx n N l → ℝ := fun idx ↦ w (lambdaIdxEquiv n N l idx)
    have hvw : w ⬝ᵥ w = v ⬝ᵥ v := by
      simp only [dotProduct, v]
      rw [← Equiv.sum_comp (lambdaIdxEquiv n N l)]
    have hwv : w ⬝ᵥ (M_ref_fin *ᵥ w) = v ⬝ᵥ (M_ref *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, M_ref_fin, Matrix.of_apply, v]
      rw [← Equiv.sum_comp (lambdaIdxEquiv n N l)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Equiv.sum_comp (lambdaIdxEquiv n N l)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp
    rw [hvw, hwv]
    exact hlow v
  have hε_nonneg : 0 ≤ (err_L : ℝ) / (S_lam : ℝ) +
      ε * (2 * (N : ℝ) * M_E * M_P + |1 * (1 + D)| * (2 * M_K + ε) +
        2 * M_P * (l : ℝ) ^ 2) := by
    have herrR : (0 : ℝ) ≤ (err_L : ℝ) := by exact_mod_cast herrL
    have hME0 : 0 ≤ M_E := (abs_nonneg _).trans (hE ⟨0, by omega⟩)
    have hMP0 : 0 ≤ M_P :=
      (abs_nonneg _).trans (hPB (Sum.inl (Sum.inr ⟨0, by omega⟩)) (Sum.inl (Sum.inr ⟨0, by omega⟩)))
    have hMK0 : 0 ≤ M_K := (abs_nonneg _).trans (hKB (Sum.inl (Sum.inr ⟨0, by omega⟩)))
    positivity
  have hpos_fin := posDef_of_entrywise_near_posDefLower hSymm_fin hε_nonneg hlow_ref_fin
    (fun i j ↦ hnear ((lambdaIdxEquiv n N l).symm i) ((lambdaIdxEquiv n N l).symm j)) hgap
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun v hv ↦ ?_
  let w : Fin (n + N + l + 1) → ℝ := fun i ↦ v ((lambdaIdxEquiv n N l).symm i)
  have hw : w ≠ 0 := by
    intro h0; apply hv; ext idx
    have := congrFun h0 (lambdaIdxEquiv n N l idx)
    simpa [w] using this
  have hpos := hpos_fin.dotProduct_mulVec_pos hw
  have hEq : v ⬝ᵥ ((-matrixLambda A B K D N l P 1) *ᵥ v) = w ⬝ᵥ (M_fin *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, M_fin, Matrix.of_apply, w]
    rw [← Equiv.sum_comp (lambdaIdxEquiv n N l).symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Equiv.sum_comp (lambdaIdxEquiv n N l).symm]
  simpa [star_trivial, hEq] using hpos

/-! ### 3. Scaled Integer Taylor-Step Chains (`isScaledTaylorList`) -/

/-- Checks the initial shifted Taylor term in integer-scaled `Mat3Z` form. -/
@[expose] def isScaledTaylorStart (S d_num d_den pS fS : Int) (P0 : Mat3Z) : Bool :=
  let den := d_den ^ pS.toNat * Int.ofNat fS.toNat.factorial
  let targ := S * d_num ^ pS.toNat
  decide (|P0.m00 * den - targ| ≤ den) && decide (|P0.m01| * den ≤ den) &&
  decide (|P0.m02| * den ≤ den) && decide (|P0.m10| * den ≤ den) &&
  decide (|P0.m11 * den - targ| ≤ den) && decide (|P0.m12| * den ≤ den) &&
  decide (|P0.m20| * den ≤ den) && decide (|P0.m21| * den ≤ den) &&
  decide (|P0.m22 * den - targ| ≤ den)

/-- Checks one inductive Taylor step $P_{\text{next}} \approx \frac{\delta}{\text{step}} A
P_{\text{cur}}$. -/
@[expose] def isScaledTaylorStep (d_num d_den c_num c_den : Int) (step : Nat)
    (A_z Pcur Pnext : Mat3Z) : Bool :=
  let den := d_den * c_den * Int.ofNat step
  let mul := d_num * c_num
  let Q := Mat3Z.mul A_z Pcur
  decide (|Pnext.m00 * den - mul * Q.m00| ≤ den) &&
  decide (|Pnext.m01 * den - mul * Q.m01| ≤ den) &&
  decide (|Pnext.m02 * den - mul * Q.m02| ≤ den) &&
  decide (|Pnext.m10 * den - mul * Q.m10| ≤ den) &&
  decide (|Pnext.m11 * den - mul * Q.m11| ≤ den) &&
  decide (|Pnext.m12 * den - mul * Q.m12| ≤ den) &&
  decide (|Pnext.m20 * den - mul * Q.m20| ≤ den) &&
  decide (|Pnext.m21 * den - mul * Q.m21| ≤ den) &&
  decide (|Pnext.m22 * den - mul * Q.m22| ≤ den)

/-- Checks a chain of scaled matrix Taylor step inequalities. -/
@[expose] def isScaledTaylorSteps (d_num d_den c_num c_den : Int) (A_z : Mat3Z) :
    Nat → Mat3Z → List Mat3Z → Bool
  | _, _, [] => true
  | step, cur, nxt :: rest =>
    isScaledTaylorStep d_num d_den c_num c_den step A_z cur nxt &&
      isScaledTaylorSteps d_num d_den c_num c_den A_z (step + 1) nxt rest

/-- Checks a complete scaled Taylor term list starting at `(pS, fS)`. -/
@[expose] def isScaledTaylorList (S d_num d_den c_num c_den : Int) (pS fS : Nat)
    (A_z : Mat3Z) : List Mat3Z → Bool
  | [] => false
  | p0 :: rest =>
    isScaledTaylorStart S d_num d_den (Int.ofNat pS) (Int.ofNat fS) p0 &&
      isScaledTaylorSteps d_num d_den c_num c_den A_z (fS + 1) p0 rest

/-- Entrywise sum of a `List Mat3Z`. -/
@[expose] def sumMat3ZList : List Mat3Z → Mat3Z
  | [] => Mat3Z.zero
  | x :: xs => Mat3Z.addScale x (sumMat3ZList xs) 1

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

private lemma isScaledTaylorStart_abs_le {S d_num d_den : Int} (hS : 0 < S) (hdd : 0 < d_den)
    {pS fS : ℕ} {P0 : Mat3Z}
    (h : isScaledTaylorStart S d_num d_den (Int.ofNat pS) (Int.ofNat fS) P0 = true)
    (a b : Fin 3) :
    |P0.toMatrix a b / (S : ℝ) -
      (((d_num : ℝ) / (d_den : ℝ)) ^ pS / (fS.factorial : ℝ)) *
        (1 : Matrix (Fin 3) (Fin 3) ℝ) a b| ≤ (S : ℝ)⁻¹ := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hddpos : (0 : ℝ) < (d_den : ℝ) := by exact_mod_cast hdd
  have hden : 0 < d_den ^ pS * Int.ofNat fS.factorial := by
    have hf : (0 : Int) < Int.ofNat fS.factorial := Int.natCast_pos.mpr (Nat.factorial_pos fS)
    positivity
  have hdenR : (0 : ℝ) < ((d_den ^ pS * Int.ofNat fS.factorial : Int) : ℝ) := by
    exact_mod_cast hden
  simp only [isScaledTaylorStart, Int.ofNat_eq_natCast, Int.toNat_natCast, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have hentry : |P0.entry a b * (d_den ^ pS * Int.ofNat fS.factorial) -
      (if a = b then S * d_num ^ pS else 0)| ≤ d_den ^ pS * Int.ofNat fS.factorial := by
    fin_cases a <;> fin_cases b <;>
      simp [mat3Z_entry_00, mat3Z_entry_01, mat3Z_entry_02, mat3Z_entry_10, mat3Z_entry_11,
        mat3Z_entry_12, mat3Z_entry_20, mat3Z_entry_21, mat3Z_entry_22, abs_of_pos hdd] <;>
      tauto
  have hentryR : |(P0.entry a b : ℝ) * ((d_den ^ pS * Int.ofNat fS.factorial : Int) : ℝ) -
      (if a = b then (S : ℝ) * (d_num : ℝ) ^ pS else 0)| ≤
      ((d_den ^ pS * Int.ofNat fS.factorial : Int) : ℝ) := by
    have hle := Int.cast_le (R := ℝ).mpr hentry
    push_cast at hle
    simpa using hle
  have hrew : P0.toMatrix a b / (S : ℝ) -
      (((d_num : ℝ) / (d_den : ℝ)) ^ pS / (fS.factorial : ℝ)) *
        (1 : Matrix (Fin 3) (Fin 3) ℝ) a b =
      ((P0.entry a b : ℝ) * ((d_den ^ pS * Int.ofNat fS.factorial : Int) : ℝ) -
        (if a = b then (S : ℝ) * (d_num : ℝ) ^ pS else 0)) /
      ((S : ℝ) * ((d_den ^ pS * Int.ofNat fS.factorial : Int) : ℝ)) := by
    simp only [mat3Z_toMatrix_apply, Matrix.one_apply, Int.ofNat_eq_natCast]
    have hddpow : (d_den : ℝ) ^ pS ≠ 0 := pow_ne_zero _ hddpos.ne'
    have hfne : (fS.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero fS)
    push_cast
    by_cases hab : a = b <;> simp [hab, div_pow] <;> field_simp [hSpos.ne', hddpow, hfne]
  rw [hrew, abs_div, abs_of_pos (mul_pos hSpos hdenR), div_le_iff₀ (mul_pos hSpos hdenR)]
  calc |(P0.entry a b : ℝ) * ((d_den ^ pS * Int.ofNat fS.factorial : Int) : ℝ) - _|
    _ ≤ ((d_den ^ pS * Int.ofNat fS.factorial : Int) : ℝ) := hentryR
    _ = (S : ℝ)⁻¹ * ((S : ℝ) * ((d_den ^ pS * Int.ofNat fS.factorial : Int) : ℝ)) := by
        field_simp

private lemma isScaledTaylorStep_abs_le {S d_num d_den c_num c_den : Int}
    (hS : 0 < S) (hdd : 0 < d_den) (hcd : 0 < c_den) (step : ℕ) (hstep : 0 < step)
    {A_z Pcur Pnext : Mat3Z}
    (h : isScaledTaylorStep d_num d_den c_num c_den step A_z Pcur Pnext = true)
    (a b : Fin 3) :
    |Pnext.toMatrix a b / (S : ℝ) -
      (((d_num : ℝ) / (d_den : ℝ)) / (step : ℝ)) *
        ((((c_num : ℝ) / (c_den : ℝ)) • A_z.toMatrix) *
          ((S : ℝ)⁻¹ • Pcur.toMatrix)) a b| ≤
      (S : ℝ)⁻¹ := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hddpos : (0 : ℝ) < (d_den : ℝ) := by exact_mod_cast hdd
  have hcdpos : (0 : ℝ) < (c_den : ℝ) := by exact_mod_cast hcd
  have hstpos : (0 : ℝ) < (step : ℝ) := by exact_mod_cast hstep
  let den := d_den * c_den * Int.ofNat step
  have hden : 0 < den := by
    have : (0 : Int) < Int.ofNat step := Int.natCast_pos.mpr hstep
    dsimp only [den]; positivity
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  simp only [isScaledTaylorStep, Bool.and_eq_true, decide_eq_true_eq] at h
  have hentry : |Pnext.entry a b * den - d_num * c_num * (Mat3Z.mul A_z Pcur).entry a b| ≤
      den := by
    fin_cases a <;> fin_cases b <;> dsimp only <;> tauto
  have hmul_eq : (((Mat3Z.mul A_z Pcur).entry a b : Int) : ℝ) =
      (A_z.toMatrix * Pcur.toMatrix) a b := by
    rw [← Mat3Z.toMatrix_mul A_z Pcur, mat3Z_toMatrix_apply]
  have hrew : Pnext.toMatrix a b / (S : ℝ) -
      (((d_num : ℝ) / (d_den : ℝ)) / (step : ℝ)) *
        ((((c_num : ℝ) / (c_den : ℝ)) • A_z.toMatrix) *
          ((S : ℝ)⁻¹ • Pcur.toMatrix)) a b =
      ((Pnext.entry a b : ℝ) * (den : ℝ) -
        ((d_num : ℝ) * (c_num : ℝ)) * (A_z.toMatrix * Pcur.toMatrix) a b) /
      ((S : ℝ) * (den : ℝ)) := by
    have hsm : ((((c_num : ℝ) / (c_den : ℝ)) • A_z.toMatrix) *
          ((S : ℝ)⁻¹ • Pcur.toMatrix)) a b =
        ((c_num : ℝ) / ((S : ℝ) * (c_den : ℝ))) * (A_z.toMatrix * Pcur.toMatrix) a b := by
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsm]
    simp only [mat3Z_toMatrix_apply, den, Int.ofNat_eq_natCast]
    push_cast
    field_simp
  rw [hrew, abs_div, abs_of_pos (mul_pos hSpos hdenR), div_le_iff₀ (mul_pos hSpos hdenR)]
  have hentryR : |(Pnext.entry a b : ℝ) * (den : ℝ) -
      ((d_num : ℝ) * (c_num : ℝ)) * (A_z.toMatrix * Pcur.toMatrix) a b| ≤ (den : ℝ) := by
    rw [← hmul_eq]
    exact_mod_cast hentry
  calc |(Pnext.entry a b : ℝ) * (den : ℝ) - _|
    _ ≤ (den : ℝ) := hentryR
    _ = (S : ℝ)⁻¹ * ((S : ℝ) * (den : ℝ)) := by field_simp

private lemma isScaledTaylorSteps_abs_le {S d_num d_den c_num c_den : Int}
    (hS : 0 < S) (hdd : 0 < d_den) (hcd : 0 < c_den)
    {A_z : Mat3Z} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A = ((c_num : ℝ) / (c_den : ℝ)) • A_z.toMatrix)
    {δ R : ℝ} (hδ : δ = (d_num : ℝ) / (d_den : ℝ)) (hδ0 : 0 ≤ δ) (hR : 0 ≤ R)
    (hAR : ∀ i : Fin 3, ∑ j : Fin 3, |A i j| ≤ R)
    (fS : ℕ) (pS : ℕ) (k0 : ℕ) (cur : Mat3Z) (rest : List Mat3Z)
    (hsteps : isScaledTaylorSteps d_num d_den c_num c_den A_z (k0 + fS + 1) cur rest = true)
    (hcur : ∀ a b : Fin 3,
      |cur.toMatrix a b / (S : ℝ) -
        (δ ^ (k0 + pS) / ((k0 + fS).factorial : ℝ)) * (A ^ k0) a b| ≤
      (S : ℝ)⁻¹ * ∑ j ∈ Finset.range (k0 + 1), (δ * R) ^ j / (j.factorial : ℝ))
    (m : ℕ) (hm : m < rest.length + 1) (a b : Fin 3) :
    let pm := if h0 : m = 0 then cur else rest.get ⟨m - 1, by omega⟩
    |pm.toMatrix a b / (S : ℝ) -
      (δ ^ ((k0 + m) + pS) / (((k0 + m) + fS).factorial : ℝ)) * (A ^ (k0 + m)) a b| ≤
      (S : ℝ)⁻¹ * ∑ j ∈ Finset.range ((k0 + m) + 1), (δ * R) ^ j / (j.factorial : ℝ) := by
  induction m generalizing k0 cur rest with
  | zero => simpa using hcur a b
  | succ m ih =>
    cases rest with
    | nil => simp at hm
    | cons nxt tl =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hm
      simp only [isScaledTaylorSteps, Bool.and_eq_true] at hsteps
      have hnxt : ∀ x y : Fin 3,
          |nxt.toMatrix x y / (S : ℝ) -
            (δ ^ ((k0 + 1) + pS) / (((k0 + 1) + fS).factorial : ℝ)) * (A ^ (k0 + 1)) x y| ≤
          (S : ℝ)⁻¹ * ∑ j ∈ Finset.range ((k0 + 1) + 1), (δ * R) ^ j / (j.factorial : ℝ) := by
        intro x y
        have hstep := isScaledTaylorStep_abs_le hS hdd hcd (k0 + fS + 1) (by omega) hsteps.1 x y
        rw [← hδ, ← hA] at hstep
        let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun u v : Fin 3 ↦
          (δ ^ (k0 + pS) / ((k0 + fS).factorial : ℝ)) * (A ^ k0) u v
        have hT_eq : (δ / ((k0 + fS + 1 : ℕ) : ℝ)) * (A * T) x y =
            (δ ^ ((k0 + 1) + pS) / (((k0 + 1) + fS).factorial : ℝ)) * (A ^ (k0 + 1)) x y := by
          have hpow : (A ^ (k0 + 1)) x y = ∑ z : Fin 3, A x z * (A ^ k0) z y := by
            rw [pow_succ', Matrix.mul_apply]
          have hfact : (((k0 + 1 + fS).factorial : ℕ) : ℝ) =
              ((k0 + fS + 1 : ℕ) : ℝ) * ((k0 + fS).factorial : ℝ) := by
            have : k0 + 1 + fS = (k0 + fS) + 1 := by omega
            rw [this, Nat.factorial_succ]; push_cast; ring
          simp only [Matrix.mul_apply, T, Matrix.of_apply]
          rw [hpow, Finset.mul_sum, Finset.mul_sum, hfact]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [show (k0 + 1) + pS = (k0 + pS) + 1 by omega, pow_succ]
          ring
        have hdiff_mul : |(A * ((S : ℝ)⁻¹ • cur.toMatrix)) x y - (A * T) x y| ≤
            R * ((S : ℝ)⁻¹ * ∑ j ∈ Finset.range (k0 + 1), (δ * R) ^ j / (j.factorial : ℝ)) := by
          simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
            ← Finset.sum_sub_distrib, ← mul_sub]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ z : Fin 3, |A x z * ((S : ℝ)⁻¹ * cur.toMatrix z y - T z y)|
            _ = ∑ z : Fin 3, |A x z| * |cur.toMatrix z y / (S : ℝ) - T z y| := by
                refine Finset.sum_congr rfl fun z _ ↦ ?_
                rw [abs_mul, inv_mul_eq_div]
            _ ≤ ∑ z : Fin 3, |A x z| *
                  ((S : ℝ)⁻¹ * ∑ j ∈ Finset.range (k0 + 1), (δ * R) ^ j / (j.factorial : ℝ)) := by
                refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hcur z y)
                  (abs_nonneg _)
            _ = (∑ z : Fin 3, |A x z|) *
                  ((S : ℝ)⁻¹ * ∑ j ∈ Finset.range (k0 + 1), (δ * R) ^ j / (j.factorial : ℝ)) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ R * ((S : ℝ)⁻¹ * ∑ j ∈ Finset.range (k0 + 1), (δ * R) ^ j / (j.factorial : ℝ)) := by
                refine mul_le_mul_of_nonneg_right (hAR x) ?_
                have hS0 : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
                positivity
        have hS0 : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
        have hstep_div : ((k0 + 1 : ℕ) : ℝ) ≤ ((k0 + fS + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k0 + 1 ≤ k0 + fS + 1)
        have hterm_le : (δ / ((k0 + fS + 1 : ℕ) : ℝ)) * R ≤
            (δ * R) / ((k0 + 1 : ℕ) : ℝ) := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_left (mul_nonneg hδ0 hR) (by positivity) hstep_div
        have hsum_nn :
            0 ≤ (S : ℝ)⁻¹ * ∑ j ∈ Finset.range (k0 + 1), (δ * R) ^ j / (j.factorial : ℝ) := by
          refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
          positivity
        have hseries : (S : ℝ)⁻¹ +
            ((δ * R) / ((k0 + 1 : ℕ) : ℝ)) *
              ((S : ℝ)⁻¹ * ∑ j ∈ Finset.range (k0 + 1), (δ * R) ^ j / (j.factorial : ℝ)) ≤
            (S : ℝ)⁻¹ * ∑ j ∈ Finset.range ((k0 + 1) + 1), (δ * R) ^ j / (j.factorial : ℝ) := by
          have hshift :
              ∑ j ∈ Finset.range (k0 + 1),
                ((δ * R) / ((k0 + 1 : ℕ) : ℝ)) * ((δ * R) ^ j / (j.factorial : ℝ)) ≤
              ∑ j ∈ Finset.range (k0 + 1),
                (δ * R) ^ (j + 1) / (((j + 1).factorial : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            have hj1 : ((j + 1 : ℕ) : ℝ) ≤ ((k0 + 1 : ℕ) : ℝ) := by exact_mod_cast hj
            have hinv : (((k0 + 1 : ℕ) : ℝ))⁻¹ ≤ (((j + 1 : ℕ) : ℝ))⁻¹ :=
              inv_anti₀ (by positivity) hj1
            have hrn : 0 ≤ (δ * R) ^ (j + 1) / (j.factorial : ℝ) := by positivity
            calc ((δ * R) / ((k0 + 1 : ℕ) : ℝ)) * ((δ * R) ^ j / (j.factorial : ℝ))
              _ = (((k0 + 1 : ℕ) : ℝ))⁻¹ * ((δ * R) ^ (j + 1) / (j.factorial : ℝ)) := by
                  rw [pow_succ]; ring
              _ ≤ (((j + 1 : ℕ) : ℝ))⁻¹ * ((δ * R) ^ (j + 1) / (j.factorial : ℝ)) :=
                  mul_le_mul_of_nonneg_right hinv hrn
              _ = (δ * R) ^ (j + 1) / (((j + 1).factorial : ℕ) : ℝ) := by
                  rw [Nat.factorial_succ]; push_cast; field_simp
          have hsucc : ∑ j ∈ Finset.range ((k0 + 1) + 1), (δ * R) ^ j / (j.factorial : ℝ) =
              1 + ∑ j ∈ Finset.range (k0 + 1),
                (δ * R) ^ (j + 1) / (((j + 1).factorial : ℕ) : ℝ) := by
            rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
              add_comm]
          calc (S : ℝ)⁻¹ + ((δ * R) / ((k0 + 1 : ℕ) : ℝ)) *
                ((S : ℝ)⁻¹ * ∑ j ∈ Finset.range (k0 + 1), (δ * R) ^ j / (j.factorial : ℝ))
            _ = (S : ℝ)⁻¹ * (1 + ∑ j ∈ Finset.range (k0 + 1),
                  ((δ * R) / ((k0 + 1 : ℕ) : ℝ)) * ((δ * R) ^ j / (j.factorial : ℝ))) := by
                rw [mul_add, mul_one, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                refine congrArg ((S : ℝ)⁻¹ + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
            _ ≤ (S : ℝ)⁻¹ * (1 + ∑ j ∈ Finset.range (k0 + 1),
                  (δ * R) ^ (j + 1) / (((j + 1).factorial : ℕ) : ℝ)) := by
                gcongr
            _ = (S : ℝ)⁻¹ * ∑ j ∈ Finset.range ((k0 + 1) + 1), (δ * R) ^ j / (j.factorial : ℝ) := by
                rw [hsucc]
        calc |nxt.toMatrix x y / (S : ℝ) -
              (δ ^ ((k0 + 1) + pS) / (((k0 + 1) + fS).factorial : ℝ)) * (A ^ (k0 + 1)) x y|
          _ ≤ |nxt.toMatrix x y / (S : ℝ) -
                (δ / ((k0 + fS + 1 : ℕ) : ℝ)) * (A * ((S : ℝ)⁻¹ • cur.toMatrix)) x y| +
              |(δ / ((k0 + fS + 1 : ℕ) : ℝ)) * (A * ((S : ℝ)⁻¹ • cur.toMatrix)) x y -
                (δ / ((k0 + fS + 1 : ℕ) : ℝ)) * (A * T) x y| := by
              rw [← hT_eq]; exact abs_sub_le _ _ _
          _ ≤ (S : ℝ)⁻¹ + (δ / ((k0 + fS + 1 : ℕ) : ℝ)) *
                |(A * ((S : ℝ)⁻¹ • cur.toMatrix)) x y - (A * T) x y| := by
              refine add_le_add hstep ?_
              rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg hδ0 (Nat.cast_nonneg _))]
          _ ≤ (S : ℝ)⁻¹ + (δ / ((k0 + fS + 1 : ℕ) : ℝ)) * (R * ((S : ℝ)⁻¹ *
                ∑ j ∈ Finset.range (k0 + 1), (δ * R) ^ j / (j.factorial : ℝ))) := by
              gcongr
          _ ≤ (S : ℝ)⁻¹ + ((δ * R) / ((k0 + 1 : ℕ) : ℝ)) *
                ((S : ℝ)⁻¹ * ∑ j ∈ Finset.range (k0 + 1), (δ * R) ^ j / (j.factorial : ℝ)) := by
              rw [← mul_assoc]
              gcongr
          _ ≤ _ := hseries
      have hsteps' :
          isScaledTaylorSteps d_num d_den c_num c_den A_z ((k0 + 1) + fS + 1) nxt tl = true := by
        rw [show (k0 + 1) + fS + 1 = k0 + fS + 1 + 1 by omega]
        exact hsteps.2
      have ih' := ih (k0 + 1) nxt tl hsteps' hnxt hm
      have hpm : (if h0 : m + 1 = 0 then cur else (nxt :: tl).get ⟨m + 1 - 1, by omega⟩) =
          (if h0 : m = 0 then nxt else tl.get ⟨m - 1, by omega⟩) := by
        cases m with
        | zero => rfl
        | succ m' => rfl
      rw [hpm]
      simpa only [show k0 + (m + 1) = (k0 + 1) + m by omega] using ih'

private lemma sumMat3ZList_toMatrix (ps : List Mat3Z) (a b : Fin 3) :
    (sumMat3ZList ps).toMatrix a b =
      ∑ k ∈ Finset.range ps.length, (ps.getD k Mat3Z.zero).toMatrix a b := by
  induction ps with
  | nil => simp [sumMat3ZList, Mat3Z.toMatrix_zero]
  | cons p ps ih =>
    rw [sumMat3ZList, Mat3Z.toMatrix_addScale]
    simp only [Matrix.add_apply, Int.cast_one, one_smul, List.length_cons,
      Finset.sum_range_succ', List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      Option.getD_some, ih]
    rw [add_comm]
    congr 1

theorem scaledTaylor_sum_sub_abs_le {S d_num d_den c_num c_den : Int}
    (hS : 0 < S) (hdd : 0 < d_den) (hcd : 0 < c_den)
    {A_z : Mat3Z} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A = ((c_num : ℝ) / (c_den : ℝ)) • A_z.toMatrix)
    {δ R : ℝ} (hδ : δ = (d_num : ℝ) / (d_den : ℝ)) (hδ0 : 0 ≤ δ) (hR : 0 ≤ R)
    (hAR : ∀ i : Fin 3, ∑ j : Fin 3, |A i j| ≤ R)
    (pS fS K0 : ℕ) (ps : List Mat3Z) (hlen : ps.length = K0)
    (hchk : isScaledTaylorList S d_num d_den c_num c_den pS fS A_z ps = true)
    (a b : Fin 3) :
    |(sumMat3ZList ps).toMatrix a b / (S : ℝ) -
      ∑ k ∈ Finset.range K0, (δ ^ (k + pS) / ((k + fS).factorial : ℝ)) * (A ^ k) a b| ≤
      (K0 : ℝ) * Real.exp (δ * R) / (S : ℝ) := by
  cases ps with
  | nil => simp [isScaledTaylorList] at hchk
  | cons p0 rest =>
    simp only [isScaledTaylorList, Bool.and_eq_true] at hchk
    have hS0 : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    have h0 : ∀ x y : Fin 3,
        |p0.toMatrix x y / (S : ℝ) -
          (δ ^ (0 + pS) / ((0 + fS).factorial : ℝ)) * (A ^ 0) x y| ≤
          (S : ℝ)⁻¹ * ∑ j ∈ Finset.range (0 + 1), (δ * R) ^ j / (j.factorial : ℝ) := by
      intro x y
      have := isScaledTaylorStart_abs_le hS hdd hchk.1 x y
      simpa [hδ, pow_zero, Nat.zero_add, Finset.range_one] using this
    have hsteps : isScaledTaylorSteps d_num d_den c_num c_den A_z (0 + fS + 1) p0 rest = true := by
      simpa using hchk.2
    have hL : (sumMat3ZList (p0 :: rest)).toMatrix a b / (S : ℝ) =
        ∑ k ∈ Finset.range K0, ((p0 :: rest).getD k Mat3Z.zero).toMatrix a b / (S : ℝ) := by
      rw [sumMat3ZList_toMatrix, ← hlen, Finset.sum_div]
    rw [hL, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range K0,
        |((p0 :: rest).getD k Mat3Z.zero).toMatrix a b / (S : ℝ) -
          (δ ^ (k + pS) / ((k + fS).factorial : ℝ)) * (A ^ k) a b| ≤
          Real.exp (δ * R) / (S : ℝ) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hk' : k < rest.length + 1 := by simp only [List.length_cons] at hlen; omega
      have hst := isScaledTaylorSteps_abs_le hS hdd hcd hA hδ hδ0 hR hAR fS pS 0 p0 rest
        hsteps h0 k hk' a b
      have hget : ((p0 :: rest).getD k Mat3Z.zero) =
          if h0 : k = 0 then p0 else rest.get ⟨k - 1, by omega⟩ := by
        cases k with
        | zero => rfl
        | succ k' =>
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.get_eq_getElem]
          have hlt : k' < rest.length := by omega
          rw [List.getElem?_eq_getElem hlt, Option.getD_some]
          rfl
      rw [← hget, Nat.zero_add] at hst
      have hexp : ∑ j ∈ Finset.range (k + 1), (δ * R) ^ j / (j.factorial : ℝ) ≤ Real.exp (δ * R) :=
        Real.sum_le_exp_of_nonneg (mul_nonneg hδ0 hR) (k + 1)
      calc _
        _ ≤ (S : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1), (δ * R) ^ j / (j.factorial : ℝ) := hst
        _ ≤ (S : ℝ)⁻¹ * Real.exp (δ * R) := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = Real.exp (δ * R) / (S : ℝ) := by ring
    calc ∑ k ∈ Finset.range K0,
          |((p0 :: rest).getD k Mat3Z.zero).toMatrix a b / (S : ℝ) -
            (δ ^ (k + pS) / ((k + fS).factorial : ℝ)) * (A ^ k) a b|
      _ ≤ ∑ _ ∈ Finset.range K0, (Real.exp (δ * R) / (S : ℝ)) := Finset.sum_le_sum hterm
      _ = (K0 : ℝ) * Real.exp (δ * R) / (S : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end Papers.arxiv_2512_02579
