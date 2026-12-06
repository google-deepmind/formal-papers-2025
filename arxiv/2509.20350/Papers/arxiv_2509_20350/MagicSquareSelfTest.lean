module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Minglong Qin, Haochen Xu,
   Penghui Yao, "Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity",
   arXiv:2509.20350, https://arxiv.org/abs/2509.20350. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2509_20350.LocalUnitary
public import Papers.arxiv_2509_20350.MagicSquareLocalization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Magic Square Self-Testing Under Noise (`arXiv:2509.20350`, §4.1)

This module proves local canonical unitary alignment (`lem_mgs_local_canonical_form`,
`lem:ms-local-canonical-form`) and the main noisy Magic Square self-testing theorem
(`thm_mgs_self_test`, `mgs-self-testing-main-thm`, Theorem IV.2) of Fu, Qin, Xu, and Yao
(`arXiv:2509.20350`).
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Block decomposition and X-axis rotation helpers -/

section MagicSquareSelfTestHelpers

/-- Helper: extracting the `(a, b)` `2 × 2` block of a `4 × 4` matrix on `Fin 2 × Fin 2`. -/
private def msBlock2 (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (a b : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => M (a, i) (b, j)

private theorem normFrob_sq_eq_sum_msBlock2 (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    normFrob M ^ 2 = (1 / 2 : ℝ) * ∑ a : Fin 2, ∑ b : Fin 2, normFrob (msBlock2 M a b) ^ 2 := by
  simp only [normFrob_sq_eq_sum_norm_sq, msBlock2, Fintype.card_prod, Fintype.card_fin,
    Fintype.sum_prod_type]
  have h1 : ∀ a : Fin 2, ∑ i : Fin 2, ∑ b : Fin 2, ∑ j : Fin 2, ‖M (a, i) (b, j)‖ ^ 2 =
      ∑ b : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, ‖M (a, i) (b, j)‖ ^ 2 := fun _ => Finset.sum_comm
  simp_rw [h1, ← Finset.mul_sum]
  push_cast
  ring

private theorem msBlock2_mul (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (a b : Fin 2) :
    msBlock2 (M * N) a b = msBlock2 M a 0 * msBlock2 N 0 b + msBlock2 M a 1 * msBlock2 N 1 b := by
  ext i j
  simp only [msBlock2, Matrix.mul_apply, Matrix.add_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem msBlock2_conjTranspose (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (a b : Fin 2) : msBlock2 Mᴴ a b = (msBlock2 M b a)ᴴ := by
  ext i j; rfl

/-- Explicit `X`-axis rotation `W ∈ U(2)` satisfying `W X Wᴴ = X` and
`W (b Y + c Z) Wᴴ = Z` whenever `b² + c² = 1`. -/
private theorem exists_x_axis_unitary_to_Z {b c : ℝ} (hbc : b ^ 2 + c ^ 2 = 1) :
    ∃ W ∈ unitaryGroup (Fin 2) ℂ,
      W * pauliX₂ * Wᴴ = pauliX₂ ∧
      W * TauCeti.pauli ![0, b, c] * Wᴴ = pauliZ₂ := by
  have hc_lo : -1 ≤ c := by nlinarith [sq_nonneg b]
  have hc_hi : c ≤ 1 := by nlinarith [sq_nonneg b]
  let θ : ℝ := if 0 ≤ -b then Real.arccos c else -Real.arccos c
  have hcos_θ : Real.cos θ = c := by
    simp only [θ]; split_ifs <;> simp [Real.cos_arccos hc_lo hc_hi]
  have hsin_θ : Real.sin θ = -b := by
    have hs : Real.sin (Real.arccos c) = |b| := by
      rw [Real.sin_arccos, show (1 : ℝ) - c ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    simp only [θ]
    split_ifs with hb
    · rw [hs, abs_of_nonpos (by linarith)]
    · rw [Real.sin_neg, hs, abs_of_pos (by linarith)]
  let α : ℝ := θ / 2
  have h2α : 2 * α = θ := by simp only [α]; ring
  have hcos2 : Real.cos α ^ 2 - Real.sin α ^ 2 = c := by
    have h1 := Real.cos_two_mul α
    have h2 := Real.sin_sq_add_cos_sq α
    rw [h2α, hcos_θ] at h1
    linarith
  have hsin2 : 2 * Real.sin α * Real.cos α = -b := by
    have h1 := Real.sin_two_mul α
    rw [h2α, hsin_θ] at h1
    linarith
  have hcs_sq : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq α]
  let W : Matrix (Fin 2) (Fin 2) ℂ :=
    (Real.cos α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Complex.I * (Real.sin α : ℂ)) • pauliX₂
  have hXh : pauliX₂ᴴ = pauliX₂ := by rw [pauliX₂_eq]; exact (TauCeti.isHermitian_pauli _).eq
  have hXX : pauliX₂ * pauliX₂ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX₂_eq, TauCeti.pauli_apply]
  have hXY : pauliX₂ * pauliY₂ = Complex.I • pauliZ₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX₂_eq, pauliY₂_eq, pauliZ₂_eq,
        TauCeti.pauli_apply]
  have hYX : pauliY₂ * pauliX₂ = (-Complex.I) • pauliZ₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX₂_eq, pauliY₂_eq, pauliZ₂_eq,
        TauCeti.pauli_apply]
  have hXZ : pauliX₂ * pauliZ₂ = (-Complex.I) • pauliY₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX₂_eq, pauliY₂_eq, pauliZ₂_eq,
        TauCeti.pauli_apply]
  have hZX : pauliZ₂ * pauliX₂ = Complex.I • pauliY₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX₂_eq, pauliY₂_eq, pauliZ₂_eq,
        TauCeti.pauli_apply]
  have hWH : Wᴴ = (Real.cos α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (-(Complex.I * (Real.sin α : ℂ))) • pauliX₂ := by
    simp only [W, conjTranspose_add, conjTranspose_smul, conjTranspose_one, hXh, Complex.star_def,
      map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hcs_c : ((Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hcs_sq,
      Complex.ofReal_one]
  have hcos2_c : ((Real.cos α : ℂ) ^ 2 - (Real.sin α : ℂ) ^ 2) = (c : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, hcos2]
  have hsin2_c : (2 * (Real.sin α : ℂ) * (Real.cos α : ℂ)) = -(b : ℂ) := by
    rw [← Complex.ofReal_neg, ← hsin2]; push_cast; ring
  have hbc_c : (b : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hbc, Complex.ofReal_one]
  have hW_mem : W ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hWH]
    simp only [W, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
      Matrix.mul_one, hXX]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (1 : Matrix (Fin 2) (Fin 2) ℂ) i j *
      (hcs_c - (Real.sin α : ℂ) ^ 2 * Complex.I_sq)
  have hWWH : W * Wᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hW_mem
  have hW_sq : W * W = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (-(Complex.I * (b : ℂ))) • pauliX₂ := by
    simp only [W, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
      Matrix.mul_one, hXX]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (1 : Matrix (Fin 2) (Fin 2) ℂ) i j *
      (hcos2_c + (Real.sin α : ℂ) ^ 2 * Complex.I_sq) +
      pauliX₂ i j * Complex.I * hsin2_c
  refine ⟨W, hW_mem, ?_, ?_⟩
  · have hcomm : W * pauliX₂ = pauliX₂ * W := by
      simp only [W, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one]
    rw [hcomm, Matrix.mul_assoc, hWWH, Matrix.mul_one]
  · have hbc_mat : TauCeti.pauli ![0, b, c] = (b : ℂ) • pauliY₂ + (c : ℂ) • pauliZ₂ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliY₂_eq, pauliZ₂_eq, TauCeti.pauli_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hYW : pauliY₂ * Wᴴ = W * pauliY₂ := by
      rw [hWH]
      simp only [W, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, hXY, hYX, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hZW : pauliZ₂ * Wᴴ = W * pauliZ₂ := by
      rw [hWH]
      simp only [W, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, hXZ, hZX, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hbc_mat, mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_assoc W pauliY₂ Wᴴ, hYW, Matrix.mul_assoc W pauliZ₂ Wᴴ, hZW,
      ← Matrix.mul_assoc W W pauliY₂, ← Matrix.mul_assoc W W pauliZ₂, hW_sq]
    simp only [add_mul, Matrix.smul_mul, smul_smul, Matrix.one_mul, hXY, hXZ]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination pauliZ₂ i j * (hbc_c - (b : ℂ) ^ 2 * Complex.I_sq) +
      pauliY₂ i j * ((b : ℂ) * (c : ℂ) * Complex.I_sq)

end MagicSquareSelfTestHelpers

/-! ### Local canonical form and main self-testing theorem -/

section MagicSquareSelfTesting

/-- Helper: align the four Magic Square generators `(1,1), (0,0), (0,1), (1,0)` to
`msCanonicalTable` via a single `4 × 4` unitary `U ∈ U(4)` whenever `δ < 1 / 40`. -/
private theorem mgs_align_four_generators
    {P_loc : Fin 3 → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hbig : δ < 1 / 40)
    (hP_tb : ∀ i j, IsTracelessBinary (P_loc i j))
    (hrow_comm : ∀ i j j', normFrob (matComm (P_loc i j) (P_loc i j')) ≤ δ)
    (hcol_comm : ∀ i i' j, normFrob (matComm (P_loc i j) (P_loc i' j)) ≤ δ)
    (hanti : ∀ {i i' j j'}, i ≠ i' → j ≠ j' →
      normFrob (matAnticomm (P_loc i j) (P_loc i' j')) ≤ δ) :
    ∃ U ∈ unitaryGroup (Fin 2 × Fin 2) ℂ,
      U * P_loc 1 1 * Uᴴ = msCanonicalTable 1 1 ∧
      normFrob (U * P_loc 0 0 * Uᴴ - msCanonicalTable 0 0) ≤ 2 * δ ∧
      normFrob (U * P_loc 0 1 * Uᴴ - msCanonicalTable 0 1) ≤ 15 * δ ∧
      normFrob (U * P_loc 1 0 * Uᴴ - msCanonicalTable 1 0) ≤ 38 * δ := by
  -- Step 1: Apply `lemma_mgs_local_unitary` to `(P_loc 1 1, P_loc 0 0, P_loc 0 1)`.
  obtain ⟨U₀, hU₀, hU₀_11, hU₀_00, hU₀_01⟩ := lemma_mgs_local_unitary hδ
    (hP_tb 1 1) (hP_tb 0 0) (hP_tb 0 1)
    (hanti (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 0))
    (hcol_comm 1 0 1) (hrow_comm 0 0 1)
  have hU₀' : U₀ᴴ * U₀ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU₀
  set Z1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliZ₂ ⊗ₖ 1
  set X1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliX₂ ⊗ₖ 1
  set IX : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1 ⊗ₖ pauliX₂
  set D' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := U₀ * P_loc 1 0 * U₀ᴴ
  have hD'_tb : IsTracelessBinary D' := (hP_tb 1 0).conj_unitary hU₀
  have hD'_herm : D'.IsHermitian := hD'_tb.isBinary.isHermitian
  have hD'_sq : D' * D' = 1 := hD'_tb.isBinary.mul_self
  have hD'_tr : D'.trace = 0 := hD'_tb.trace_eq_zero
  have hD'_obs : IsObservable D' := hD'_tb.isBinary.isObservable
  have hZ1_D' : normFrob (matComm Z1 D') ≤ δ := by
    have heq : matComm Z1 D' = U₀ * matComm (P_loc 1 1) (P_loc 1 0) * U₀ᴴ := by
      rw [← hU₀_11, matComm_eq, matComm_eq]
      simp only [D', mul_sub, sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U₀ᴴ U₀, hU₀', Matrix.one_mul,
        ← Matrix.mul_assoc U₀ᴴ U₀, hU₀', Matrix.one_mul]
    rw [heq, normFrob_conj_unitary hU₀]; exact hrow_comm 1 1 0
  have hX1_D' : normFrob (matComm X1 D') ≤ 5 * δ := by
    have hB_D' : normFrob (matComm (U₀ * P_loc 0 0 * U₀ᴴ) D') ≤ δ := by
      have heq : matComm (U₀ * P_loc 0 0 * U₀ᴴ) D' =
          U₀ * matComm (P_loc 0 0) (P_loc 1 0) * U₀ᴴ := by
        rw [matComm_eq, matComm_eq]
        simp only [D', mul_sub, sub_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U₀ᴴ U₀, hU₀', Matrix.one_mul,
          ← Matrix.mul_assoc U₀ᴴ U₀, hU₀', Matrix.one_mul]
      rw [heq, normFrob_conj_unitary hU₀]; exact hcol_comm 0 1 0
    have hsplit : matComm X1 D' = matComm (U₀ * P_loc 0 0 * U₀ᴴ) D' +
        (X1 - U₀ * P_loc 0 0 * U₀ᴴ) * D' + D' * (U₀ * P_loc 0 0 * U₀ᴴ - X1) := by
      simp only [matComm_eq, sub_mul, mul_sub]; abel
    rw [hsplit]
    have h1 : normFrob ((X1 - U₀ * P_loc 0 0 * U₀ᴴ) * D') ≤ 2 * δ :=
      (normFrob_mul_le_of_isObservable_right hD'_obs _).trans
        (by rw [normFrob_sub_comm]; exact hU₀_00)
    have h2 : normFrob (D' * (U₀ * P_loc 0 0 * U₀ᴴ - X1)) ≤ 2 * δ :=
      (normFrob_mul_le_of_isObservable_left hD'_obs _).trans hU₀_00
    calc normFrob (matComm (U₀ * P_loc 0 0 * U₀ᴴ) D' +
            (X1 - U₀ * P_loc 0 0 * U₀ᴴ) * D' + D' * (U₀ * P_loc 0 0 * U₀ᴴ - X1))
        ≤ normFrob (matComm (U₀ * P_loc 0 0 * U₀ᴴ) D' + (X1 - U₀ * P_loc 0 0 * U₀ᴴ) * D') +
          normFrob (D' * (U₀ * P_loc 0 0 * U₀ᴴ - X1)) := normFrob_add_le _ _
      _ ≤ normFrob (matComm (U₀ * P_loc 0 0 * U₀ᴴ) D') +
          normFrob ((X1 - U₀ * P_loc 0 0 * U₀ᴴ) * D') +
          normFrob (D' * (U₀ * P_loc 0 0 * U₀ᴴ - X1)) :=
          add_le_add (normFrob_add_le _ _) le_rfl
      _ ≤ 5 * δ := by linarith
  have hIX_D' : normFrob (matAnticomm IX D') ≤ 31 * δ := by
    have hC_D' : normFrob (matAnticomm (U₀ * P_loc 0 1 * U₀ᴴ) D') ≤ δ := by
      have heq : matAnticomm (U₀ * P_loc 0 1 * U₀ᴴ) D' =
          U₀ * matAnticomm (P_loc 0 1) (P_loc 1 0) * U₀ᴴ := by
        rw [matAnticomm_eq, matAnticomm_eq]
        simp only [D', mul_add, add_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U₀ᴴ U₀, hU₀', Matrix.one_mul,
          ← Matrix.mul_assoc U₀ᴴ U₀, hU₀', Matrix.one_mul]
      rw [heq, normFrob_conj_unitary hU₀]
      exact hanti (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 0)
    have hsplit : matAnticomm IX D' = matAnticomm (U₀ * P_loc 0 1 * U₀ᴴ) D' +
        (IX - U₀ * P_loc 0 1 * U₀ᴴ) * D' + D' * (IX - U₀ * P_loc 0 1 * U₀ᴴ) := by
      simp only [matAnticomm_eq, sub_mul, mul_sub]; abel
    rw [hsplit]
    have h1 : normFrob ((IX - U₀ * P_loc 0 1 * U₀ᴴ) * D') ≤ 15 * δ :=
      (normFrob_mul_le_of_isObservable_right hD'_obs _).trans
        (by rw [normFrob_sub_comm]; exact hU₀_01)
    have h2 : normFrob (D' * (IX - U₀ * P_loc 0 1 * U₀ᴴ)) ≤ 15 * δ :=
      (normFrob_mul_le_of_isObservable_left hD'_obs _).trans
        (by rw [normFrob_sub_comm]; exact hU₀_01)
    calc normFrob (matAnticomm (U₀ * P_loc 0 1 * U₀ᴴ) D' +
            (IX - U₀ * P_loc 0 1 * U₀ᴴ) * D' + D' * (IX - U₀ * P_loc 0 1 * U₀ᴴ))
        ≤ normFrob (matAnticomm (U₀ * P_loc 0 1 * U₀ᴴ) D' + (IX - U₀ * P_loc 0 1 * U₀ᴴ) * D') +
          normFrob (D' * (IX - U₀ * P_loc 0 1 * U₀ᴴ)) := normFrob_add_le _ _
      _ ≤ normFrob (matAnticomm (U₀ * P_loc 0 1 * U₀ᴴ) D') +
          normFrob ((IX - U₀ * P_loc 0 1 * U₀ᴴ) * D') +
          normFrob (D' * (IX - U₀ * P_loc 0 1 * U₀ᴴ)) :=
          add_le_add (normFrob_add_le _ _) le_rfl
      _ ≤ 31 * δ := by linarith
  -- Step 2: Project `D'` onto `1 ⊗ M` and rotate around the X-axis so `M ↦≈ Z`.
  have hZ_ent (a b : Fin 2) :
      pauliZ₂ a b = if a = b then (if a = 0 then 1 else -1) else 0 := by
    fin_cases a <;> fin_cases b <;> (rw [pauliZ₂_eq, TauCeti.pauli_apply]; norm_num)
  have hX_ent (a b : Fin 2) : pauliX₂ a b = if a = b then 0 else 1 := by
    fin_cases a <;> fin_cases b <;> (rw [pauliX₂_eq, TauCeti.pauli_apply]; norm_num)
  have hDoff : normFrob (msBlock2 D' 0 1) ^ 2 + normFrob (msBlock2 D' 1 0) ^ 2 ≤ δ ^ 2 / 2 := by
    have hblk := normFrob_sq_eq_sum_msBlock2 (matComm Z1 D')
    have hb01 : msBlock2 (matComm Z1 D') 0 1 = (2 : ℂ) • msBlock2 D' 0 1 := by
      ext i j; simp only [matComm_eq, msBlock2, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Z1, kroneckerMap_apply, hZ_ent, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    have hb10 : msBlock2 (matComm Z1 D') 1 0 = (-2 : ℂ) • msBlock2 D' 1 0 := by
      ext i j; simp only [matComm_eq, msBlock2, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Z1, kroneckerMap_apply, hZ_ent, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    have hsq : normFrob (matComm Z1 D') ^ 2 ≤ δ ^ 2 := (sq_le_sq₀ (normFrob_nonneg _) hδ).mpr hZ1_D'
    rw [hblk, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hb01, hb10, normFrob_smul,
      normFrob_smul, show ‖(2 : ℂ)‖ = 2 by norm_num, show ‖(-2 : ℂ)‖ = 2 by norm_num] at hsq
    nlinarith [sq_nonneg (normFrob (msBlock2 (matComm Z1 D') 0 0)),
      sq_nonneg (normFrob (msBlock2 (matComm Z1 D') 1 1))]
  have hDdiag_diff : normFrob (msBlock2 D' 0 0 - msBlock2 D' 1 1) ≤ 5 * δ := by
    have hblk := normFrob_sq_eq_sum_msBlock2 (matComm X1 D')
    have hb01 : msBlock2 (matComm X1 D') 0 1 = msBlock2 D' 1 1 - msBlock2 D' 0 0 := by
      ext i j; simp only [matComm_eq, msBlock2, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, X1, kroneckerMap_apply, hX_ent, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp
    have hb10 : msBlock2 (matComm X1 D') 1 0 = msBlock2 D' 0 0 - msBlock2 D' 1 1 := by
      ext i j; simp only [matComm_eq, msBlock2, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, X1, kroneckerMap_apply, hX_ent, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp
    have hsq : normFrob (matComm X1 D') ^ 2 ≤ (5 * δ) ^ 2 :=
      (sq_le_sq₀ (normFrob_nonneg _) (by positivity)).mpr hX1_D'
    rw [hblk, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hb01, hb10,
      normFrob_sub_comm (msBlock2 D' 1 1)] at hsq
    exact (sq_le_sq₀ (normFrob_nonneg _) (by positivity)).mp (by
      nlinarith [sq_nonneg (normFrob (msBlock2 (matComm X1 D') 0 0)),
        sq_nonneg (normFrob (msBlock2 (matComm X1 D') 1 1))])
  set M : Matrix (Fin 2) (Fin 2) ℂ := ((2 : ℂ)⁻¹) • (msBlock2 D' 0 0 + msBlock2 D' 1 1)
  have hM_herm : M.IsHermitian := by
    have h0 : (msBlock2 D' 0 0).IsHermitian := by
      change (msBlock2 D' 0 0)ᴴ = _; rw [← msBlock2_conjTranspose, hD'_herm.eq]
    have h1 : (msBlock2 D' 1 1).IsHermitian := by
      change (msBlock2 D' 1 1)ᴴ = _; rw [← msBlock2_conjTranspose, hD'_herm.eq]
    change (((2 : ℂ)⁻¹) • (msBlock2 D' 0 0 + msBlock2 D' 1 1))ᴴ = _
    rw [conjTranspose_smul, conjTranspose_add, h0.eq, h1.eq]; simp [M]
  have hM_tr : M.trace = 0 := by
    simp only [M, trace_smul, trace_add, smul_eq_mul]
    have hsum_tr : (msBlock2 D' 0 0).trace + (msBlock2 D' 1 1).trace = D'.trace := by
      simp [msBlock2, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [hsum_tr, hD'_tr, mul_zero]
  have hD'_M : normFrob (D' - (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) ≤ 3 * δ := by
    rw [← sq_le_sq₀ (normFrob_nonneg _) (by positivity), normFrob_sq_eq_sum_msBlock2,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hb00 : msBlock2 (D' - 1 ⊗ₖ M) 0 0 = ((2 : ℂ)⁻¹) • (msBlock2 D' 0 0 - msBlock2 D' 1 1) := by
      ext i j; simp [msBlock2, M, kroneckerMap_apply]; ring
    have hb11 : msBlock2 (D' - 1 ⊗ₖ M) 1 1 =
        ((-2 : ℂ)⁻¹) • (msBlock2 D' 0 0 - msBlock2 D' 1 1) := by
      ext i j; simp [msBlock2, M, kroneckerMap_apply]; ring
    have hb01 : msBlock2 (D' - 1 ⊗ₖ M) 0 1 = msBlock2 D' 0 1 := by
      ext i j; simp [msBlock2, kroneckerMap_apply]
    have hb10 : msBlock2 (D' - 1 ⊗ₖ M) 1 0 = msBlock2 D' 1 0 := by
      ext i j; simp [msBlock2, kroneckerMap_apply]
    rw [hb00, hb11, hb01, hb10, normFrob_smul, normFrob_smul,
      show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num, show ‖(-2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
    have hd_sq : normFrob (msBlock2 D' 0 0 - msBlock2 D' 1 1) ^ 2 ≤ 25 * δ ^ 2 := by
      have := (sq_le_sq₀ (normFrob_nonneg _) (by positivity)).mpr hDdiag_diff
      nlinarith
    nlinarith
  set v := TauCeti.pauliCoord M
  have hMp : M = TauCeti.pauli v := (TauCeti.pauli_pauliCoord hM_herm hM_tr).symm
  have hM_norm_le : normFrob M ≤ 1 := by
    have hblk_le (a : Fin 2) : normFrob (msBlock2 D' a a) ≤ 1 := by
      have h1 : (1 - msBlock2 D' a a * msBlock2 D' a a).PosSemidef := by
        have h := msBlock2_mul D' D' a a
        rw [hD'_sq] at h
        have h1blk : msBlock2 (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) a a = 1 := by
          ext i j; simp [msBlock2, Matrix.one_apply]
        rw [h1blk] at h
        fin_cases a
        · simp only [Fin.zero_eta, Fin.isValue] at h ⊢
          have h10 : msBlock2 D' 1 0 = (msBlock2 D' 0 1)ᴴ := by
            rw [← msBlock2_conjTranspose, hD'_herm.eq]
          rw [h10] at h
          have heq : 1 - msBlock2 D' 0 0 * msBlock2 D' 0 0 =
              msBlock2 D' 0 1 * (msBlock2 D' 0 1)ᴴ := by rw [h]; abel
          rw [heq]; exact posSemidef_self_mul_conjTranspose _
        · simp only [Fin.mk_one, Fin.isValue] at h ⊢
          have h01 : msBlock2 D' 0 1 = (msBlock2 D' 1 0)ᴴ := by
            rw [← msBlock2_conjTranspose, hD'_herm.eq]
          rw [h01] at h
          have heq : 1 - msBlock2 D' 1 1 * msBlock2 D' 1 1 =
              msBlock2 D' 1 0 * (msBlock2 D' 1 0)ᴴ := by rw [h]; abel
          rw [heq]; exact posSemidef_self_mul_conjTranspose _
      exact IsObservable.normFrob_le_one
        ⟨by change (msBlock2 D' a a)ᴴ = _; rw [← msBlock2_conjTranspose, hD'_herm.eq], h1⟩
    calc normFrob M = ‖(2 : ℂ)⁻¹‖ * normFrob (msBlock2 D' 0 0 + msBlock2 D' 1 1) :=
          normFrob_smul _ _
      _ ≤ (2 : ℝ)⁻¹ * (normFrob (msBlock2 D' 0 0) + normFrob (msBlock2 D' 1 1)) := by
          rw [show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
          exact mul_le_mul_of_nonneg_left (normFrob_add_le _ _) (by norm_num)
      _ ≤ 1 := by linarith [hblk_le 0, hblk_le 1]
  have hv_le : v ⬝ᵥ v ≤ 1 := by
    rw [← normFrob_pauli_sq, ← hMp]; nlinarith [normFrob_nonneg M]
  have hv_close : |v ⬝ᵥ v - 1| ≤ 6 * δ := by
    have h1M_o : IsObservable ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) := by
      refine ⟨by change ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M)ᴴ = _
                 rw [conjTranspose_kronecker, conjTranspose_one, hM_herm.eq], ?_⟩
      rw [← mul_kronecker_mul, Matrix.one_mul, hMp, TauCeti.pauli_mul_self]
      have hsub : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
          (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (((v ⬝ᵥ v : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          ((1 - v ⬝ᵥ v : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
        rw [← one_kronecker_one]
        ext ⟨p, q⟩ ⟨r, s⟩
        simp only [Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul,
          Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [hsub]
      exact PosSemidef.one.smul (by
        rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨by linarith, rfl⟩)
    have hM_sq : normFrob (M * M - 1) ≤ 6 * δ := by
      have hk : normFrob ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (M * M - 1)) =
        normFrob (M * M - 1) := by
        rw [normFrob_kronecker, normFrob_one, one_mul]
      rw [← hk]
      have heq : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (M * M - 1) =
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) * (1 ⊗ₖ M) - D' * D' := by
        rw [hD'_sq, ← mul_kronecker_mul, Matrix.one_mul, ← one_kronecker_one]
        ext ⟨p, q⟩ ⟨r, s⟩; simp only [Matrix.sub_apply, kroneckerMap_apply]; ring
      rw [heq]
      calc normFrob (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) * (1 ⊗ₖ M) - D' * D')
          ≤ normFrob (1 ⊗ₖ M - D') + normFrob (1 ⊗ₖ M - D') :=
            fact_approx_multiply h1M_o hD'_obs
        _ = 2 * normFrob (D' - 1 ⊗ₖ M) := by rw [normFrob_sub_comm]; ring
        _ ≤ 6 * δ := by linarith
    have h1 : M * M - 1 = ((v ⬝ᵥ v - 1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hMp, TauCeti.pauli_mul_self, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [h1, normFrob_smul, normFrob_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at hM_sq
    exact hM_sq
  have hv0_bd : |v 0| ≤ (37 / 2 : ℝ) * δ := by
    have hIX_o : IsObservable IX := by
      rw [show IX = msCanonicalTable 0 1 by rw [msCanonicalTable_01]]
      exact (msCanonicalTable_isTracelessBinary 0 1).isBinary.isObservable
    have h1M_anti : normFrob (matAnticomm IX ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M)) ≤ 37 * δ := by
      have hsplit : matAnticomm IX ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) =
          matAnticomm IX D' + IX * (1 ⊗ₖ M - D') + (1 ⊗ₖ M - D') * IX := by
        simp only [matAnticomm_eq, mul_sub, sub_mul]; abel
      rw [hsplit]
      have h1 : normFrob (IX * (1 ⊗ₖ M - D')) ≤ 3 * δ :=
        (normFrob_mul_le_of_isObservable_left hIX_o _).trans
          (by rw [normFrob_sub_comm]; exact hD'_M)
      have h2 : normFrob ((1 ⊗ₖ M - D') * IX) ≤ 3 * δ :=
        (normFrob_mul_le_of_isObservable_right hIX_o _).trans
          (by rw [normFrob_sub_comm]; exact hD'_M)
      calc normFrob (matAnticomm IX D' + IX * (1 ⊗ₖ M - D') + (1 ⊗ₖ M - D') * IX)
          ≤ normFrob (matAnticomm IX D' + IX * (1 ⊗ₖ M - D')) +
            normFrob ((1 ⊗ₖ M - D') * IX) := normFrob_add_le _ _
        _ ≤ normFrob (matAnticomm IX D') + normFrob (IX * (1 ⊗ₖ M - D')) +
            normFrob ((1 ⊗ₖ M - D') * IX) := add_le_add (normFrob_add_le _ _) le_rfl
        _ ≤ 37 * δ := by linarith
    have heq : matAnticomm IX ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ matAnticomm pauliX₂ M := by
      simp only [IX, matAnticomm_eq, ← mul_kronecker_mul, Matrix.one_mul]
      ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply]; ring
    rw [heq, normFrob_kronecker, normFrob_one, one_mul, hMp, pauliX₂_eq,
      normFrob_matAnticomm_pauli] at h1M_anti
    have hdot : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ v = v 0 := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [hdot] at h1M_anti
    linarith
  set s := Real.sqrt (v 1 ^ 2 + v 2 ^ 2)
  have hv_sum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = v ⬝ᵥ v := by
    simp only [dotProduct, Fin.sum_univ_three, sq]
  have hs_sq : s ^ 2 = v 1 ^ 2 + v 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hs_pos : 0 < s := by
    have h1 : 1 - 6 * δ ≤ v ⬝ᵥ v := by linarith [(abs_le.mp hv_close).1]
    have h2 : v 0 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (by linarith)
    have h3 : (0 : ℝ) < v 1 ^ 2 + v 2 ^ 2 := by nlinarith
    exact Real.sqrt_pos.mpr h3
  set b := v 1 / s
  set c := v 2 / s
  have hbc : b ^ 2 + c ^ 2 = 1 := by
    simp only [b, c, div_pow, ← add_div, ← hs_sq]
    exact div_self (pow_ne_zero 2 hs_pos.ne')
  obtain ⟨W, hW_mem, hWX, hWYZ⟩ := exists_x_axis_unitary_to_Z hbc
  have hW_kron : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul,
      show Wᴴ * W = 1 by simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hW_mem,
      one_kronecker_one]
  set U := ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W) * U₀
  have hU_mem : U ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := (unitaryGroup _ ℂ).mul_mem hW_kron hU₀
  have hWWH : W * Wᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hW_mem
  have hM_yz_close : normFrob (M - TauCeti.pauli ![0, b, c]) ≤ 35 * δ := by
    have hdiff : M - TauCeti.pauli ![0, b, c] =
        TauCeti.pauli ![v 0, (s - 1) * b, (s - 1) * c] := by
      rw [hMp, ← map_sub]
      congr 1; ext k; fin_cases k <;>
        simp [b, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons] <;>
        field_simp [hs_pos.ne']
    have hs1_bd : |s - 1| ≤ 16 * δ := by
      have hv0_sq : v 0 ^ 2 ≤ 10 * δ := by
        have h1 : |v 0| ≤ 1 / 2 := by linarith
        rw [← sq_abs]; nlinarith [abs_nonneg (v 0)]
      have hs2_close : |s ^ 2 - 1| ≤ 16 * δ := by
        have h1 : s ^ 2 - 1 = (v ⬝ᵥ v - 1) - v 0 ^ 2 := by linarith
        rw [h1, sub_eq_add_neg]
        exact (abs_add_le _ _).trans
          (by rw [abs_neg, abs_of_nonneg (sq_nonneg (v 0))]; linarith)
      have hfac : |s ^ 2 - 1| = |s - 1| * |s + 1| := by rw [← abs_mul]; congr 1; ring
      rw [hfac, abs_of_pos (by linarith : 0 < s + 1)] at hs2_close
      nlinarith [abs_nonneg (s - 1)]
    rw [hdiff, ← sq_le_sq₀ (normFrob_nonneg _) (by positivity), normFrob_pauli_sq]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have heq : v 0 * v 0 + (s - 1) * b * ((s - 1) * b) + (s - 1) * c * ((s - 1) * c) =
        v 0 ^ 2 + (s - 1) ^ 2 * (b ^ 2 + c ^ 2) := by ring
    rw [heq, hbc, mul_one, ← sq_abs (v 0), ← sq_abs (s - 1)]
    nlinarith [abs_nonneg (v 0), abs_nonneg (s - 1)]
  -- Step 3: Verify the 4 generators under `U`.
  set R : Fin 3 → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun i j =>
    U * P_loc i j * Uᴴ
  have hR_11 : R 1 1 = msCanonicalTable 1 1 := by
    simp only [R, U, conjTranspose_mul, Matrix.mul_assoc]
    have h1 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W) * (U₀ * P_loc 1 1 * U₀ᴴ) *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W)ᴴ = msCanonicalTable 1 1 := by
      rw [hU₀_11, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
        ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hWWH,
        msCanonicalTable_11]
    simpa only [Matrix.mul_assoc] using h1
  have hR_00 : normFrob (R 0 0 - msCanonicalTable 0 0) ≤ 2 * δ := by
    have heq : R 0 0 - msCanonicalTable 0 0 =
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W) * (U₀ * P_loc 0 0 * U₀ᴴ - X1) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W)ᴴ := by
      rw [mul_sub, sub_mul, conjTranspose_kronecker, conjTranspose_one]
      have hfix : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W) * X1 *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Wᴴ) = msCanonicalTable 0 0 := by
        simp only [X1, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hWWH,
          msCanonicalTable_00]
      rw [hfix]; simp only [R, U, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
        Matrix.mul_assoc]
    rw [heq, normFrob_conj_unitary hW_kron]; exact hU₀_00
  have hR_01 : normFrob (R 0 1 - msCanonicalTable 0 1) ≤ 15 * δ := by
    have heq : R 0 1 - msCanonicalTable 0 1 =
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W) * (U₀ * P_loc 0 1 * U₀ᴴ - IX) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W)ᴴ := by
      rw [mul_sub, sub_mul, conjTranspose_kronecker, conjTranspose_one]
      have hfix : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W) * IX *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Wᴴ) = msCanonicalTable 0 1 := by
        simp only [IX, ← mul_kronecker_mul, Matrix.mul_one, hWX, msCanonicalTable_01]
      rw [hfix]; simp only [R, U, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
        Matrix.mul_assoc]
    rw [heq, normFrob_conj_unitary hW_kron]; exact hU₀_01
  have hR_10 : normFrob (R 1 0 - msCanonicalTable 1 0) ≤ 38 * δ := by
    have heq : R 1 0 - msCanonicalTable 1 0 =
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W) *
          (D' - (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TauCeti.pauli ![0, b, c]) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W)ᴴ := by
      rw [mul_sub, sub_mul, conjTranspose_kronecker, conjTranspose_one]
      have hfix : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TauCeti.pauli ![0, b, c]) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Wᴴ) = msCanonicalTable 1 0 := by
        simp only [← mul_kronecker_mul, Matrix.one_mul, hWYZ, msCanonicalTable_10]
      rw [hfix]; simp only [R, U, D', conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
        Matrix.mul_assoc]
    rw [heq, normFrob_conj_unitary hW_kron]
    calc normFrob (D' - (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TauCeti.pauli ![0, b, c])
        ≤ normFrob (D' - (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) +
          normFrob ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M -
            (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TauCeti.pauli ![0, b, c]) :=
          normFrob_sub_le D' _ _
      _ = normFrob (D' - 1 ⊗ₖ M) + normFrob (M - TauCeti.pauli ![0, b, c]) := by
          congr 1
          have hs : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M -
              (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TauCeti.pauli ![0, b, c] =
              (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (M - TauCeti.pauli ![0, b, c]) := by
            ext ⟨p, q⟩ ⟨r, s⟩; simp only [Matrix.sub_apply, kroneckerMap_apply]; ring
          rw [hs, normFrob_kronecker, normFrob_one, one_mul]
      _ ≤ 38 * δ := by linarith
  exact ⟨U, hU_mem, hR_11, hR_00, hR_01, hR_10⟩

/-- **Local canonical form for the Magic Square table** (`lem:ms-local-canonical-form`,
Lemma IV.9): if `4 × 4` traceless binary observables `P_loc` and `4 × 4` matrices `Q_loc` satisfy
the Magic Square commutation, anti-commutation, row/column triple-product, and Bob-transpose
alignment relations within `δ ≥ 0`, then there exists a `4 × 4` unitary `U ∈ U(4)` such that for
all `i, j : Fin 3`:
* `‖U * P_loc i j * Uᴴ - msCanonicalTable i j‖_2 ≤ 80 δ`;
* `‖U.map star * Q_loc i j * Uᵀ - msCanonicalTable i j‖_2 ≤ 81 δ`. -/
theorem lem_mgs_local_canonical_form
    {P_loc Q_loc : Fin 3 → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hP_tb : ∀ i j, IsTracelessBinary (P_loc i j))
    (hPQ : ∀ i j, normFrob (P_loc i j - (Q_loc i j)ᵀ) ≤ δ)
    (hrow_comm : ∀ i j j', normFrob (matComm (P_loc i j) (P_loc i j')) ≤ δ)
    (hcol_comm : ∀ i i' j, normFrob (matComm (P_loc i j) (P_loc i' j)) ≤ δ)
    (hanti : ∀ {i i' j j'}, i ≠ i' → j ≠ j' →
      normFrob (matAnticomm (P_loc i j) (P_loc i' j')) ≤ δ)
    (hrow_prod : ∀ i, normFrob (P_loc i 0 * P_loc i 1 * P_loc i 2 - 1) ≤ δ)
    (hcol_prod : ∀ j,
      normFrob (P_loc 0 j * P_loc 1 j * P_loc 2 j -
        (boolSign (msParityTarget (Sum.inr j)) : ℂ) • 1) ≤ δ) :
    ∃ U ∈ unitaryGroup (Fin 2 × Fin 2) ℂ,
      (∀ i j, normFrob (U * P_loc i j * Uᴴ - msCanonicalTable i j) ≤ 80 * δ) ∧
      (∀ i j, normFrob (U.map star * Q_loc i j * Uᵀ - msCanonicalTable i j) ≤ 81 * δ) := by
  have hbob_from_alice (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (hU : U ∈ unitaryGroup (Fin 2 × Fin 2) ℂ)
      (hA : ∀ i j, normFrob (U * P_loc i j * Uᴴ - msCanonicalTable i j) ≤ 80 * δ) (i j : Fin 3) :
      normFrob (U.map star * Q_loc i j * Uᵀ - msCanonicalTable i j) ≤ 81 * δ := by
    have htr_eq : (U.map star * Q_loc i j * Uᵀ - msCanonicalTable i j)ᵀ =
        U * (Q_loc i j)ᵀ * Uᴴ - msCanonicalTable i j := by
      have hUmap : (U.map star)ᵀ = Uᴴ := by ext a b; rfl
      rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, hUmap,
        msCanonicalTable_transpose, Matrix.mul_assoc]
    rw [← normFrob_transpose, htr_eq]
    have htri := normFrob_sub_le (U * (Q_loc i j)ᵀ * Uᴴ) (U * P_loc i j * Uᴴ)
      (msCanonicalTable i j)
    have h1 : normFrob (U * (Q_loc i j)ᵀ * Uᴴ - U * P_loc i j * Uᴴ) ≤ δ := by
      have heq : U * (Q_loc i j)ᵀ * Uᴴ - U * P_loc i j * Uᴴ =
          U * ((Q_loc i j)ᵀ - P_loc i j) * Uᴴ := by rw [mul_sub, sub_mul]
      rw [heq, normFrob_conj_unitary hU, normFrob_sub_comm]
      exact hPQ i j
    linarith [hA i j]
  by_cases hbig : (1 / 40 : ℝ) ≤ δ
  · refine ⟨1, one_mem _, fun i j => ?_, hbob_from_alice 1 (one_mem _) fun i j => ?_⟩
    all_goals
      rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      have hP1 : normFrob (P_loc i j) = 1 := by
        rw [← sq_eq_sq₀ (normFrob_nonneg _) zero_le_one, normFrob_sq, hsInner_eq,
          (hP_tb i j).isBinary.isHermitian.eq, (hP_tb i j).isBinary.mul_self, normTrace_one,
          Complex.one_re, one_pow]
      have hT1 : normFrob (msCanonicalTable i j) = 1 := by
        have htb := msCanonicalTable_isTracelessBinary i j
        rw [← sq_eq_sq₀ (normFrob_nonneg _) zero_le_one, normFrob_sq, hsInner_eq,
          htb.isBinary.isHermitian.eq, htb.isBinary.mul_self, normTrace_one, Complex.one_re,
          one_pow]
      have htri : normFrob (P_loc i j - msCanonicalTable i j) ≤ 2 := by
        rw [sub_eq_add_neg]
        exact (normFrob_add_le _ _).trans (by rw [normFrob_neg, hP1, hT1]; norm_num)
      linarith
  push Not at hbig
  obtain ⟨U, hU_mem, hR_11, hR_00, hR_01, hR_10⟩ :=
    mgs_align_four_generators hδ hbig hP_tb hrow_comm hcol_comm hanti
  set R : Fin 3 → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun i j =>
    U * P_loc i j * Uᴴ
  have hR_tb (i j : Fin 3) : IsTracelessBinary (R i j) := (hP_tb i j).conj_unitary hU_mem
  have hUHU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU_mem
  have hUUH : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hU_mem
  have hprop_step {A B C Ta Tb : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} {cA cB : ℝ}
      (hA_tb : IsTracelessBinary A) (hC_tb : IsTracelessBinary C)
      (hTb_tb : IsTracelessBinary Tb)
      (hprod : normFrob (A * B * C - 1) ≤ δ)
      (hA : normFrob (A - Ta) ≤ cA * δ) (hB : normFrob (B - Tb) ≤ cB * δ) :
      normFrob (C - Ta * Tb) ≤ (1 + cA + cB) * δ := by
    have hAB_C : normFrob (C - A * B) ≤ δ := by
      have heq : C - A * B = -(A * B * C - 1) * C := by
        rw [Matrix.neg_mul, sub_mul, Matrix.one_mul, Matrix.mul_assoc, hC_tb.isBinary.mul_self,
          Matrix.mul_one]
        abel
      rw [heq, Matrix.neg_mul, normFrob_neg]
      exact (normFrob_mul_le_of_isObservable_right hC_tb.isBinary.isObservable _).trans hprod
    have hAB_T : normFrob (A * B - Ta * Tb) ≤ (cA + cB) * δ :=
      (fact_approx_multiply hA_tb.isBinary.isObservable hTb_tb.isBinary.isObservable).trans
        (by linarith only [hA, hB])
    exact (normFrob_sub_le C (A * B) (Ta * Tb)).trans (by linarith only [hAB_C, hAB_T])
  have hR_row (i : Fin 3) : normFrob (R i 0 * R i 1 * R i 2 - 1) ≤ δ := by
    have heq : R i 0 * R i 1 * R i 2 - 1 = U * (P_loc i 0 * P_loc i 1 * P_loc i 2 - 1) * Uᴴ := by
      rw [mul_sub, sub_mul, Matrix.mul_one, hUUH]
      simp only [R, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hUHU, Matrix.one_mul,
        ← Matrix.mul_assoc Uᴴ U, hUHU, Matrix.one_mul]
    rw [heq, normFrob_conj_unitary hU_mem]; exact hrow_prod i
  have hR_col01 (j : Fin 3) (hj : msParityTarget (Sum.inr j) = false) :
      normFrob (R 0 j * R 1 j * R 2 j - 1) ≤ δ := by
    have heq : R 0 j * R 1 j * R 2 j - 1 = U * (P_loc 0 j * P_loc 1 j * P_loc 2 j - 1) * Uᴴ := by
      rw [mul_sub, sub_mul, Matrix.mul_one, hUUH]
      simp only [R, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hUHU, Matrix.one_mul,
        ← Matrix.mul_assoc Uᴴ U, hUHU, Matrix.one_mul]
    rw [heq, normFrob_conj_unitary hU_mem]
    simpa [hj] using hcol_prod j
  have hR_11' : normFrob (R 1 1 - msCanonicalTable 1 1) ≤ 0 * δ := by
    change normFrob (U * P_loc 1 1 * Uᴴ - msCanonicalTable 1 1) ≤ 0 * δ
    rw [hR_11, sub_self, normFrob_zero, zero_mul]
  have hR_02 : normFrob (R 0 2 - msCanonicalTable 0 2) ≤ 18 * δ := by
    have hmul : msCanonicalTable 0 0 * msCanonicalTable 0 1 = msCanonicalTable 0 2 := by
      simp only [msCanonicalTable_00, msCanonicalTable_01, msCanonicalTable_02,
        ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [← hmul]
    exact (hprop_step (hR_tb 0 0) (hR_tb 0 2) (msCanonicalTable_isTracelessBinary 0 1)
      (hR_row 0) hR_00 hR_01).trans (by linarith only [hδ])
  have hR_12 : normFrob (R 1 2 - msCanonicalTable 1 2) ≤ 39 * δ := by
    have hmul : msCanonicalTable 1 0 * msCanonicalTable 1 1 = msCanonicalTable 1 2 := by
      simp only [msCanonicalTable_10, msCanonicalTable_11, msCanonicalTable_12,
        ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [← hmul]
    exact (hprop_step (hR_tb 1 0) (hR_tb 1 2) (msCanonicalTable_isTracelessBinary 1 1)
      (hR_row 1) hR_10 hR_11').trans (by linarith only [hδ])
  have hR_20 : normFrob (R 2 0 - msCanonicalTable 2 0) ≤ 41 * δ := by
    have hmul : msCanonicalTable 0 0 * msCanonicalTable 1 0 = msCanonicalTable 2 0 := by
      simp only [msCanonicalTable_00, msCanonicalTable_10, msCanonicalTable_20,
        ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [← hmul]
    exact (hprop_step (hR_tb 0 0) (hR_tb 2 0) (msCanonicalTable_isTracelessBinary 1 0)
      (hR_col01 0 msParityTarget_inr_zero) hR_00 hR_10).trans (by linarith only [hδ])
  have hR_21 : normFrob (R 2 1 - msCanonicalTable 2 1) ≤ 16 * δ := by
    have hmul : msCanonicalTable 0 1 * msCanonicalTable 1 1 = msCanonicalTable 2 1 := by
      simp only [msCanonicalTable_01, msCanonicalTable_11, msCanonicalTable_21,
        ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [← hmul]
    exact (hprop_step (hR_tb 0 1) (hR_tb 2 1) (msCanonicalTable_isTracelessBinary 1 1)
      (hR_col01 1 msParityTarget_inr_one) hR_01 hR_11').trans (by linarith only [hδ])
  have hR_22 : normFrob (R 2 2 - msCanonicalTable 2 2) ≤ 58 * δ := by
    have hmul : msCanonicalTable 2 0 * msCanonicalTable 2 1 = msCanonicalTable 2 2 := by
      have hXZ : pauliX₂ * pauliZ₂ = (-Complex.I) • pauliY₂ := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX₂_eq, pauliY₂_eq, pauliZ₂_eq,
            TauCeti.pauli_apply]
      have hZX : pauliZ₂ * pauliX₂ = Complex.I • pauliY₂ := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX₂_eq, pauliY₂_eq, pauliZ₂_eq,
            TauCeti.pauli_apply]
      simp only [msCanonicalTable_20, msCanonicalTable_21, msCanonicalTable_22,
        ← mul_kronecker_mul, hXZ, hZX]
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      simp only [kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination -(pauliY₂ a₁ b₁ * pauliY₂ a₂ b₂) * Complex.I_sq
    rw [← hmul]
    exact (hprop_step (hR_tb 2 0) (hR_tb 2 2) (msCanonicalTable_isTracelessBinary 2 1)
      (hR_row 2) hR_20 hR_21).trans (by linarith only [hδ])
  have hA_all (i j : Fin 3) : normFrob (R i j - msCanonicalTable i j) ≤ 80 * δ := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact hR_00.trans (by linarith only [hδ])
    · exact hR_01.trans (by linarith only [hδ])
    · exact hR_02.trans (by linarith only [hδ])
    · exact hR_10.trans (by linarith only [hδ])
    · exact hR_11'.trans (by linarith only [hδ])
    · exact hR_12.trans (by linarith only [hδ])
    · exact hR_20.trans (by linarith only [hδ])
    · exact hR_21.trans (by linarith only [hδ])
    · exact hR_22.trans (by linarith only [hδ])
  exact ⟨U, hU_mem, hA_all, hbob_from_alice U hU_mem hA_all⟩

/-- **Noisy Magic Square self-testing theorem** (`mgs-self-testing-main-thm`, Theorem IV.2):
if Alice and Bob share `n ≥ 1` copies of `depolarizedTwoEpr ρ` (`0 < ρ < 1`) and win the
Magic Square game with probability at least `(1 + ρ) / 2 - ε_win` (`0 ≤ ε_win`) and trace error
`msTraceError alice bob ≤ ε_tr`, setting `γ = (1 - ρ)⁻¹` and `ε = ε_win / ρ + ε_tr² / ρ²`,
whenever `√ε · γ ≤ 1 / 60000`, there exist a common register `ℓ : Fin n`, `4 × 4` traceless binary
observables `P_loc, Q_loc`, and a `4 × 4` unitary `U ∈ U(4)` such that for all `i, j : Fin 3`:
1. `‖P^{row}_{i,j} - Q_{i,j}ᵀ‖_2 ≤ 18 √ε`,
   `‖P^{col}_{i,j} - Q_{i,j}ᵀ‖_2 ≤ 18 √ε`, and
   `‖P^{row}_{i,j} - P^{col}_{i,j}‖_2 ≤ 36 √ε`;
2. `‖P^{row}_{i,j} - P_loc(i,j)^{(ℓ)}‖_2 ≤ 8842 √ε γ`,
   `‖P^{col}_{i,j} - P_loc(i,j)^{(ℓ)}‖_2 ≤ 8878 √ε γ`,
   `‖Q_{i,j} - Q_loc(i,j)^{(ℓ)}‖_2 ≤ 8842 √ε γ`;
3. `‖U P_loc(i,j) Uᴴ - P⋆_{i,j}‖_2 ≤ 8419520 √ε γ`,
   `‖U.map star * Q_loc(i,j) * Uᵀ - P⋆_{i,j}‖_2 ≤ 8524764 √ε γ`,
   `‖U^{(ℓ)} P^{row}_{i,j} (U^{(ℓ)})ᴴ - (P⋆_{i,j})^{(ℓ)}‖_2 ≤ 8428362 √ε γ`,
   `‖U^{(ℓ)} P^{col}_{i,j} (U^{(ℓ)})ᴴ - (P⋆_{i,j})^{(ℓ)}‖_2 ≤ 8428398 √ε γ`, and
   `‖(U.map star)^{(ℓ)} Q_{i,j} ((U.map star)^{(ℓ)})ᴴ - (P⋆_{i,j})^{(ℓ)}‖_2 ≤ 8533606 √ε γ`. -/
theorem thm_mgs_self_test {n : ℕ} [NeZero n] {ρ ε_win ε_tr : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hε_win : 0 ≤ ε_win)
    (alice : MSLine → POVM (Fin 3 → Bool) (Fin n → Fin 2 × Fin 2))
    (bob : MSCell → POVM Bool (Fin n → Fin 2 × Fin 2))
    (htr : msTraceError alice bob ≤ ε_tr)
    (hwin : (1 + ρ) / 2 - ε_win ≤
      msWinProb (bipartiteTensorPower n (depolarizedTwoEpr ρ)) alice bob)
    (hsmall : Real.sqrt (ε_win / ρ + ε_tr ^ 2 / ρ ^ 2) * (1 - ρ)⁻¹ ≤ 1 / 60000) :
    let γ : ℝ := (1 - ρ)⁻¹
    let ε : ℝ := ε_win / ρ + ε_tr ^ 2 / ρ ^ 2
    ∃ (ℓ : Fin n) (P_loc Q_loc : Fin 3 → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      (∀ i j, normFrob (msRowObs alice i j - (bob (i, j)).observableᵀ) ≤ 18 * Real.sqrt ε) ∧
      (∀ i j, normFrob (msColObs alice i j - (bob (i, j)).observableᵀ) ≤ 18 * Real.sqrt ε) ∧
      (∀ i j, normFrob (msRowObs alice i j - msColObs alice i j) ≤ 36 * Real.sqrt ε) ∧
      (∀ i j, IsTracelessBinary (P_loc i j)) ∧
      (∀ i j, IsTracelessBinary (Q_loc i j)) ∧
      (∀ i j, normFrob (msRowObs alice i j - embedAt ℓ (P_loc i j)) ≤ 8842 * Real.sqrt ε * γ) ∧
      (∀ i j, normFrob (msColObs alice i j - embedAt ℓ (P_loc i j)) ≤ 8878 * Real.sqrt ε * γ) ∧
      (∀ i j, normFrob ((bob (i, j)).observable - embedAt ℓ (Q_loc i j)) ≤
        8842 * Real.sqrt ε * γ) ∧
      U ∈ unitaryGroup (Fin 2 × Fin 2) ℂ ∧
      (∀ i j, normFrob (U * P_loc i j * Uᴴ - msCanonicalTable i j) ≤
        8419520 * Real.sqrt ε * γ) ∧
      (∀ i j, normFrob (U.map star * Q_loc i j * Uᵀ - msCanonicalTable i j) ≤
        8524764 * Real.sqrt ε * γ) ∧
      (∀ i j, normFrob (embedAt ℓ U * msRowObs alice i j * (embedAt ℓ U)ᴴ -
        embedAt ℓ (msCanonicalTable i j)) ≤ 8428362 * Real.sqrt ε * γ) ∧
      (∀ i j, normFrob (embedAt ℓ U * msColObs alice i j * (embedAt ℓ U)ᴴ -
        embedAt ℓ (msCanonicalTable i j)) ≤ 8428398 * Real.sqrt ε * γ) ∧
      (∀ i j, normFrob (embedAt ℓ (U.map star) * (bob (i, j)).observable *
        (embedAt ℓ (U.map star))ᴴ - embedAt ℓ (msCanonicalTable i j)) ≤
        8533606 * Real.sqrt ε * γ) := by
  intro γ ε
  have h1mρ : 0 < 1 - ρ := by linarith
  have hγ_ge1 : 1 ≤ γ := (one_le_inv₀ h1mρ).mpr (by linarith)
  obtain ⟨_, _, _, hwin_le_cons⟩ := thm_mgs_winning_rate_upper_bound hρ hρ1 alice bob htr
  have hcons : (1 + ρ) / 2 - ε_win ≤
      msConsistencyPassProb (bipartiteTensorPower n (depolarizedTwoEpr ρ)) alice bob :=
    hwin.trans hwin_le_cons
  obtain ⟨hε_nn, _, hrc⟩ := lem_mgs_consist_row_col hρ hρ1 hε_win alice bob htr hcons
  obtain ⟨_, hrow_comm, hcol_comm⟩ := lem_mgs_commute_same_row_col hρ hρ1 hε_win alice bob htr hcons
  obtain ⟨_, hrow_prod, hcol_prod⟩ := lem_mgs_obs_constraint hρ hρ1 hε_win alice bob htr hwin
  obtain ⟨ℓ, P_loc, Q_loc, hP_tb, hQ_tb, hP_cl, hCol_cl, hQ_cl⟩ :=
    lem_mgs_common_register hρ hρ1 hε_win alice bob htr hwin hsmall
  have hsq_le_γ : Real.sqrt ε ≤ Real.sqrt ε * γ := by nlinarith [Real.sqrt_nonneg ε]
  set δ := 105244 * Real.sqrt ε * γ
  have hδ_nn : 0 ≤ δ := by positivity
  have hE_obs (i j : Fin 3) : IsObservable (embedAt ℓ (P_loc i j)) :=
    isObservable_embedAt_of_isBinary ℓ (hP_tb i j).isBinary
  have hmul_approx (i₁ j₁ i₂ j₂ : Fin 3) :
      normFrob (msRowObs alice i₁ j₁ * msRowObs alice i₂ j₂ -
        embedAt ℓ (P_loc i₁ j₁ * P_loc i₂ j₂)) ≤ 2 * (8842 * Real.sqrt ε * γ) := by
    rw [← embedAt_mul_same]
    exact (fact_approx_multiply (isObservable_msRowObs alice i₁ j₁)
      (hE_obs i₂ j₂)).trans (by linarith [hP_cl i₁ j₁, hP_cl i₂ j₂])
  have hloc_PQ (i j : Fin 3) : normFrob (P_loc i j - (Q_loc i j)ᵀ) ≤ δ := by
    rw [← normFrob_embedAt (k := ℓ), embedAt_sub, ← embedAt_transpose]
    have hQtr : normFrob ((bob (i, j)).observableᵀ - (embedAt ℓ (Q_loc i j))ᵀ) ≤
        8842 * Real.sqrt ε * γ := by
      rw [← transpose_sub, normFrob_transpose]; exact hQ_cl i j
    have hP1 : normFrob (embedAt ℓ (P_loc i j) - msRowObs alice i j) ≤
        8842 * Real.sqrt ε * γ := by
      rw [normFrob_sub_comm]; exact hP_cl i j
    have h1 := normFrob_sub_le (embedAt ℓ (P_loc i j)) (msRowObs alice i j)
      (embedAt ℓ (Q_loc i j))ᵀ
    have h2 := normFrob_sub_le (msRowObs alice i j) (bob (i, j)).observableᵀ
      (embedAt ℓ (Q_loc i j))ᵀ
    have hrc1 : normFrob (msRowObs alice i j - (bob (i, j)).observableᵀ) ≤ 18 * Real.sqrt ε :=
      (hrc i j).1
    have hsq_nn : 0 ≤ Real.sqrt ε * γ := mul_nonneg (Real.sqrt_nonneg ε) (by linarith)
    simp only [δ]
    linarith only [h1, h2, hP1, hQtr, hrc1, hsq_le_γ, hsq_nn]
  have hloc_comm (i₁ j₁ i₂ j₂ : Fin 3) {C : ℝ}
      (hC : normFrob (matComm (msRowObs alice i₁ j₁) (msRowObs alice i₂ j₂)) ≤ C * Real.sqrt ε)
      (hCle : C + 4 * 8842 ≤ 105244) :
      normFrob (matComm (P_loc i₁ j₁) (P_loc i₂ j₂)) ≤ δ := by
    rw [← normFrob_embedAt (k := ℓ)]
    have hdiff : normFrob (matComm (msRowObs alice i₁ j₁) (msRowObs alice i₂ j₂) -
        embedAt ℓ (matComm (P_loc i₁ j₁) (P_loc i₂ j₂))) ≤ 4 * (8842 * Real.sqrt ε * γ) := by
      have heq : matComm (msRowObs alice i₁ j₁) (msRowObs alice i₂ j₂) -
          embedAt ℓ (matComm (P_loc i₁ j₁) (P_loc i₂ j₂)) =
          (msRowObs alice i₁ j₁ * msRowObs alice i₂ j₂ - embedAt ℓ (P_loc i₁ j₁ * P_loc i₂ j₂)) -
          (msRowObs alice i₂ j₂ * msRowObs alice i₁ j₁ -
            embedAt ℓ (P_loc i₂ j₂ * P_loc i₁ j₁)) := by
        rw [matComm_eq, matComm_eq, embedAt_sub]; abel
      rw [heq, sub_eq_add_neg]
      exact (normFrob_add_le _ _).trans
        (by rw [normFrob_neg]; linarith [hmul_approx i₁ j₁ i₂ j₂, hmul_approx i₂ j₂ i₁ j₁])
    have htri : normFrob (embedAt ℓ (matComm (P_loc i₁ j₁) (P_loc i₂ j₂))) ≤
        normFrob (matComm (msRowObs alice i₁ j₁) (msRowObs alice i₂ j₂)) +
        normFrob (matComm (msRowObs alice i₁ j₁) (msRowObs alice i₂ j₂) -
          embedAt ℓ (matComm (P_loc i₁ j₁) (P_loc i₂ j₂))) := by
      have heq : embedAt ℓ (matComm (P_loc i₁ j₁) (P_loc i₂ j₂)) =
          matComm (msRowObs alice i₁ j₁) (msRowObs alice i₂ j₂) +
          -(matComm (msRowObs alice i₁ j₁) (msRowObs alice i₂ j₂) -
            embedAt ℓ (matComm (P_loc i₁ j₁) (P_loc i₂ j₂))) := by abel
      have h := normFrob_add_le (matComm (msRowObs alice i₁ j₁) (msRowObs alice i₂ j₂))
        (-(matComm (msRowObs alice i₁ j₁) (msRowObs alice i₂ j₂) -
          embedAt ℓ (matComm (P_loc i₁ j₁) (P_loc i₂ j₂))))
      rw [← heq, normFrob_neg] at h; exact h
    nlinarith [Real.sqrt_nonneg ε]
  have hloc_anti {i i' j j' : Fin 3} (hi : i ≠ i') (hj : j ≠ j') :
      normFrob (matAnticomm (P_loc i j) (P_loc i' j')) ≤ δ := by
    rw [← normFrob_embedAt (k := ℓ)]
    have hga := (lem_mgs_anti_commute hρ hρ1 hε_win alice bob htr hwin hi hj).1
    have hdiff : normFrob (matAnticomm (msRowObs alice i j) (msRowObs alice i' j') -
        embedAt ℓ (matAnticomm (P_loc i j) (P_loc i' j'))) ≤ 4 * (8842 * Real.sqrt ε * γ) := by
      have heq : matAnticomm (msRowObs alice i j) (msRowObs alice i' j') -
          embedAt ℓ (matAnticomm (P_loc i j) (P_loc i' j')) =
          (msRowObs alice i j * msRowObs alice i' j' - embedAt ℓ (P_loc i j * P_loc i' j')) +
          (msRowObs alice i' j' * msRowObs alice i j -
            embedAt ℓ (P_loc i' j' * P_loc i j)) := by
        rw [matAnticomm_eq, matAnticomm_eq, embedAt_add]; abel
      rw [heq]
      exact (normFrob_add_le _ _).trans
        (by linarith [hmul_approx i j i' j', hmul_approx i' j' i j])
    have htri : normFrob (embedAt ℓ (matAnticomm (P_loc i j) (P_loc i' j'))) ≤
        normFrob (matAnticomm (msRowObs alice i j) (msRowObs alice i' j')) +
        normFrob (matAnticomm (msRowObs alice i j) (msRowObs alice i' j') -
          embedAt ℓ (matAnticomm (P_loc i j) (P_loc i' j'))) := by
      have heq : embedAt ℓ (matAnticomm (P_loc i j) (P_loc i' j')) =
          matAnticomm (msRowObs alice i j) (msRowObs alice i' j') +
          -(matAnticomm (msRowObs alice i j) (msRowObs alice i' j') -
            embedAt ℓ (matAnticomm (P_loc i j) (P_loc i' j'))) := by abel
      have h := normFrob_add_le (matAnticomm (msRowObs alice i j) (msRowObs alice i' j'))
        (-(matAnticomm (msRowObs alice i j) (msRowObs alice i' j') -
          embedAt ℓ (matAnticomm (P_loc i j) (P_loc i' j'))))
      rw [← heq, normFrob_neg] at h; exact h
    nlinarith [Real.sqrt_nonneg ε]
  have hloc_triple (i₀ j₀ i₁ j₁ i₂ j₂ : Fin 3) (s : ℂ) {C : ℝ}
      (hC : normFrob (msRowObs alice i₀ j₀ * msRowObs alice i₁ j₁ * msRowObs alice i₂ j₂ - s • 1) ≤
        C * Real.sqrt ε) (hCle : C + 3 * 8842 ≤ 105244) :
      normFrob (P_loc i₀ j₀ * P_loc i₁ j₁ * P_loc i₂ j₂ - s • 1) ≤ δ := by
    rw [← normFrob_embedAt (k := ℓ), embedAt_sub, embedAt_smul, embedAt_one]
    have htr_diff : normFrob (msRowObs alice i₀ j₀ * msRowObs alice i₁ j₁ * msRowObs alice i₂ j₂ -
        embedAt ℓ (P_loc i₀ j₀ * P_loc i₁ j₁ * P_loc i₂ j₂)) ≤ 3 * (8842 * Real.sqrt ε * γ) := by
      rw [← embedAt_mul_same, ← embedAt_mul_same]
      set A₀ := msRowObs alice i₀ j₀
      set A₁ := msRowObs alice i₁ j₁
      set A₂ := msRowObs alice i₂ j₂
      set B₀ := embedAt ℓ (P_loc i₀ j₀)
      set B₁ := embedAt ℓ (P_loc i₁ j₁)
      set B₂ := embedAt ℓ (P_loc i₂ j₂)
      have heq : A₀ * A₁ * A₂ - B₀ * B₁ * B₂ =
          (A₀ - B₀) * B₁ * B₂ + A₀ * (A₁ - B₁) * B₂ + A₀ * A₁ * (A₂ - B₂) := by
        simp only [sub_mul, mul_sub, Matrix.mul_assoc]; abel
      rw [heq]
      have ht0 : normFrob ((A₀ - B₀) * B₁ * B₂) ≤ 8842 * Real.sqrt ε * γ := by
        calc normFrob ((A₀ - B₀) * B₁ * B₂)
            ≤ normFrob ((A₀ - B₀) * B₁) :=
              normFrob_mul_le_of_isObservable_right (hE_obs i₂ j₂) _
          _ ≤ normFrob (A₀ - B₀) :=
              normFrob_mul_le_of_isObservable_right (hE_obs i₁ j₁) _
          _ ≤ 8842 * Real.sqrt ε * γ := hP_cl i₀ j₀
      have ht1 : normFrob (A₀ * (A₁ - B₁) * B₂) ≤ 8842 * Real.sqrt ε * γ := by
        calc normFrob (A₀ * (A₁ - B₁) * B₂)
            ≤ normFrob (A₀ * (A₁ - B₁)) :=
              normFrob_mul_le_of_isObservable_right (hE_obs i₂ j₂) _
          _ ≤ normFrob (A₁ - B₁) :=
              normFrob_mul_le_of_isObservable_left (isObservable_msRowObs alice i₀ j₀) _
          _ ≤ 8842 * Real.sqrt ε * γ := hP_cl i₁ j₁
      have ht2 : normFrob (A₀ * A₁ * (A₂ - B₂)) ≤ 8842 * Real.sqrt ε * γ := by
        rw [Matrix.mul_assoc]
        calc normFrob (A₀ * (A₁ * (A₂ - B₂)))
            ≤ normFrob (A₁ * (A₂ - B₂)) :=
              normFrob_mul_le_of_isObservable_left (isObservable_msRowObs alice i₀ j₀) _
          _ ≤ normFrob (A₂ - B₂) :=
              normFrob_mul_le_of_isObservable_left (isObservable_msRowObs alice i₁ j₁) _
          _ ≤ 8842 * Real.sqrt ε * γ := hP_cl i₂ j₂
      calc normFrob ((A₀ - B₀) * B₁ * B₂ + A₀ * (A₁ - B₁) * B₂ + A₀ * A₁ * (A₂ - B₂))
          ≤ normFrob ((A₀ - B₀) * B₁ * B₂ + A₀ * (A₁ - B₁) * B₂) +
            normFrob (A₀ * A₁ * (A₂ - B₂)) := normFrob_add_le _ _
        _ ≤ normFrob ((A₀ - B₀) * B₁ * B₂) + normFrob (A₀ * (A₁ - B₁) * B₂) +
            normFrob (A₀ * A₁ * (A₂ - B₂)) := add_le_add (normFrob_add_le _ _) le_rfl
        _ ≤ 3 * (8842 * Real.sqrt ε * γ) := by linarith
    have heq : embedAt ℓ (P_loc i₀ j₀ * P_loc i₁ j₁ * P_loc i₂ j₂) - s • 1 =
        (msRowObs alice i₀ j₀ * msRowObs alice i₁ j₁ * msRowObs alice i₂ j₂ - s • 1) -
        (msRowObs alice i₀ j₀ * msRowObs alice i₁ j₁ * msRowObs alice i₂ j₂ -
          embedAt ℓ (P_loc i₀ j₀ * P_loc i₁ j₁ * P_loc i₂ j₂)) := by abel
    rw [heq, sub_eq_add_neg]
    have htri : normFrob ((msRowObs alice i₀ j₀ * msRowObs alice i₁ j₁ * msRowObs alice i₂ j₂ -
          s • 1) + -(msRowObs alice i₀ j₀ * msRowObs alice i₁ j₁ * msRowObs alice i₂ j₂ -
          embedAt ℓ (P_loc i₀ j₀ * P_loc i₁ j₁ * P_loc i₂ j₂))) ≤
        C * Real.sqrt ε + 3 * (8842 * Real.sqrt ε * γ) := by
      calc normFrob ((msRowObs alice i₀ j₀ * msRowObs alice i₁ j₁ * msRowObs alice i₂ j₂ -
            s • 1) + -(msRowObs alice i₀ j₀ * msRowObs alice i₁ j₁ * msRowObs alice i₂ j₂ -
            embedAt ℓ (P_loc i₀ j₀ * P_loc i₁ j₁ * P_loc i₂ j₂)))
          ≤ normFrob (msRowObs alice i₀ j₀ * msRowObs alice i₁ j₁ * msRowObs alice i₂ j₂ - s • 1) +
            normFrob (-(msRowObs alice i₀ j₀ * msRowObs alice i₁ j₁ * msRowObs alice i₂ j₂ -
              embedAt ℓ (P_loc i₀ j₀ * P_loc i₁ j₁ * P_loc i₂ j₂))) := normFrob_add_le _ _
        _ = normFrob (msRowObs alice i₀ j₀ * msRowObs alice i₁ j₁ * msRowObs alice i₂ j₂ - s • 1) +
            normFrob (msRowObs alice i₀ j₀ * msRowObs alice i₁ j₁ * msRowObs alice i₂ j₂ -
              embedAt ℓ (P_loc i₀ j₀ * P_loc i₁ j₁ * P_loc i₂ j₂)) := by rw [normFrob_neg]
        _ ≤ C * Real.sqrt ε + 3 * (8842 * Real.sqrt ε * γ) := add_le_add hC htr_diff
    have hCγ : C * Real.sqrt ε + 3 * (8842 * Real.sqrt ε * γ) ≤ δ := by
      have h1 : C * Real.sqrt ε ≤ C * (Real.sqrt ε * γ) := by
        by_cases hC0 : 0 ≤ C
        · exact mul_le_mul_of_nonneg_left hsq_le_γ hC0
        · have : 0 ≤ C * Real.sqrt ε := (normFrob_nonneg _).trans hC
          have : Real.sqrt ε = 0 := by nlinarith [Real.sqrt_nonneg ε]
          simp [this]
      have h2 : (C + 3 * 8842) * (Real.sqrt ε * γ) ≤ 105244 * (Real.sqrt ε * γ) :=
        mul_le_mul_of_nonneg_right hCle (mul_nonneg (Real.sqrt_nonneg ε) (by linarith))
      simp only [δ]
      linarith only [h1, h2]
    exact htri.trans hCγ
  obtain ⟨U, hU_mem, hUA, hUB⟩ := lem_mgs_local_canonical_form hδ_nn hP_tb hloc_PQ
    (fun i j j' => hloc_comm i j i j' (hrow_comm i j j') (by norm_num))
    (fun i i' j => hloc_comm i j i' j (hcol_comm i i' j) (by norm_num))
    (fun hi hj => hloc_anti hi hj)
    (fun i => by
      simpa using hloc_triple i 0 i 1 i 2 1 (by simpa using hrow_prod i) (by norm_num))
    (fun j => hloc_triple 0 j 1 j 2 j (boolSign (msParityTarget (Sum.inr j)) : ℂ)
      (hcol_prod j) (by norm_num))
  have hU_emb : embedAt ℓ U ∈ unitaryGroup (Fin n → Fin 2 × Fin 2) ℂ := by
    rw [embedAt_eq]
    exact tensorProd_mem_unitaryGroup fun t => by
      by_cases ht : t = ℓ
      · subst ht; simpa using hU_mem
      · simp [ht, one_mem]
  have hUstar_mem : U.map star ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    have hUHU : Uᴴ * U = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU_mem
    have hconj : (U.map star)ᴴ = Uᵀ := by ext a b; simp [conjTranspose_apply, transpose_apply]
    rw [hconj]
    have hmul : Uᵀ * U.map star = (Uᴴ * U).map star := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.map_apply, transpose_apply, conjTranspose_apply,
        star_sum, star_mul, star_star]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hmul, hUHU]
    ext a b; simp [Matrix.one_apply]
  have hUstar_emb : embedAt ℓ (U.map star) ∈ unitaryGroup (Fin n → Fin 2 × Fin 2) ℂ := by
    rw [embedAt_eq]
    exact tensorProd_mem_unitaryGroup fun t => by
      by_cases ht : t = ℓ
      · subst ht; simpa using hUstar_mem
      · simp [ht, one_mem]
  have hUstar_conj : (U.map star)ᴴ = Uᵀ := by ext a b; simp [conjTranspose_apply, transpose_apply]
  refine ⟨ℓ, P_loc, Q_loc, U,
    fun i j => (hrc i j).1, fun i j => (hrc i j).2.1, fun i j => (hrc i j).2.2,
    hP_tb, hQ_tb, hP_cl, hCol_cl, hQ_cl, hU_mem,
    fun i j => (hUA i j).trans (by simp only [δ]; linarith),
    fun i j => (hUB i j).trans (by simp only [δ]; linarith),
    fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · have htri := normFrob_sub_le (embedAt ℓ U * msRowObs alice i j * (embedAt ℓ U)ᴴ)
      (embedAt ℓ (U * P_loc i j * Uᴴ)) (embedAt ℓ (msCanonicalTable i j))
    have h1 : normFrob (embedAt ℓ U * msRowObs alice i j * (embedAt ℓ U)ᴴ -
        embedAt ℓ (U * P_loc i j * Uᴴ)) =
          normFrob (msRowObs alice i j - embedAt ℓ (P_loc i j)) := by
      have heq : embedAt ℓ U * msRowObs alice i j * (embedAt ℓ U)ᴴ -
          embedAt ℓ (U * P_loc i j * Uᴴ) =
          embedAt ℓ U * (msRowObs alice i j - embedAt ℓ (P_loc i j)) * (embedAt ℓ U)ᴴ := by
        rw [mul_sub, sub_mul, embedAt_conjTranspose, embedAt_mul_same, embedAt_mul_same]
      rw [heq, normFrob_conj_unitary hU_emb]
    have h2 : normFrob (embedAt ℓ (U * P_loc i j * Uᴴ) - embedAt ℓ (msCanonicalTable i j)) =
        normFrob (U * P_loc i j * Uᴴ - msCanonicalTable i j) := by
      rw [← embedAt_sub, normFrob_embedAt]
    rw [h1, h2] at htri
    linarith [hP_cl i j, hUA i j]
  · have htri := normFrob_sub_le (embedAt ℓ U * msColObs alice i j * (embedAt ℓ U)ᴴ)
      (embedAt ℓ (U * P_loc i j * Uᴴ)) (embedAt ℓ (msCanonicalTable i j))
    have h1 : normFrob (embedAt ℓ U * msColObs alice i j * (embedAt ℓ U)ᴴ -
        embedAt ℓ (U * P_loc i j * Uᴴ)) =
          normFrob (msColObs alice i j - embedAt ℓ (P_loc i j)) := by
      have heq : embedAt ℓ U * msColObs alice i j * (embedAt ℓ U)ᴴ -
          embedAt ℓ (U * P_loc i j * Uᴴ) =
          embedAt ℓ U * (msColObs alice i j - embedAt ℓ (P_loc i j)) * (embedAt ℓ U)ᴴ := by
        rw [mul_sub, sub_mul, embedAt_conjTranspose, embedAt_mul_same, embedAt_mul_same]
      rw [heq, normFrob_conj_unitary hU_emb]
    have h2 : normFrob (embedAt ℓ (U * P_loc i j * Uᴴ) - embedAt ℓ (msCanonicalTable i j)) =
        normFrob (U * P_loc i j * Uᴴ - msCanonicalTable i j) := by
      rw [← embedAt_sub, normFrob_embedAt]
    rw [h1, h2] at htri
    linarith [hCol_cl i j, hUA i j]
  · have htri := normFrob_sub_le
      (embedAt ℓ (U.map star) * (bob (i, j)).observable * (embedAt ℓ (U.map star))ᴴ)
      (embedAt ℓ (U.map star * Q_loc i j * Uᵀ)) (embedAt ℓ (msCanonicalTable i j))
    have h1 : normFrob (embedAt ℓ (U.map star) * (bob (i, j)).observable *
        (embedAt ℓ (U.map star))ᴴ - embedAt ℓ (U.map star * Q_loc i j * Uᵀ)) =
        normFrob ((bob (i, j)).observable - embedAt ℓ (Q_loc i j)) := by
      have heq : embedAt ℓ (U.map star) * (bob (i, j)).observable * (embedAt ℓ (U.map star))ᴴ -
          embedAt ℓ (U.map star * Q_loc i j * Uᵀ) =
          embedAt ℓ (U.map star) * ((bob (i, j)).observable - embedAt ℓ (Q_loc i j)) *
            (embedAt ℓ (U.map star))ᴴ := by
        rw [mul_sub, sub_mul, embedAt_conjTranspose, hUstar_conj, embedAt_mul_same,
          embedAt_mul_same]
      rw [heq, normFrob_conj_unitary hUstar_emb]
    have h2 : normFrob (embedAt ℓ (U.map star * Q_loc i j * Uᵀ) -
        embedAt ℓ (msCanonicalTable i j)) =
        normFrob (U.map star * Q_loc i j * Uᵀ - msCanonicalTable i j) := by
      rw [← embedAt_sub, normFrob_embedAt]
    rw [h1, h2] at htri
    linarith [hQ_cl i j, hUB i j]

end MagicSquareSelfTesting

end Papers.arxiv_2509_20350
