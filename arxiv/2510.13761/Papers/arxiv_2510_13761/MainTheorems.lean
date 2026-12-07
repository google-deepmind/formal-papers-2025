module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Nemirovsky, Lee Peleg, Amit Ben
   Kish, Yotam Shapira, "Reduced constant-cost implementations of Clifford operations using
   global interactions", arXiv:2510.13761, https://arxiv.org/abs/2510.13761. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import Papers.arxiv_2510_13761.LinearReversibleGates
public import Papers.arxiv_2510_13761.MultiqubitGates

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_13761.TausskyFactorization

/-!
# Headline Circuit Cost Theorems, Nuclear-Norm Bounds, and Witnesses

This module proves the main circuit-synthesis theorems and nuclear-norm entanglement-cost
properties of `arXiv:2510.13761` (*Reduced constant-cost implementations of Clifford operations
using global interactions*) on genuine `2^n × 2^n` unitary matrices over `ℂ` and real binary
coupling matrices over `ℝ`, reusing `PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic`.

## Main definitions

- `Papers.arxiv_2510_13761.NativeGate`, `Papers.arxiv_2510_13761.NativeGate.toUnitary`,
  `Papers.arxiv_2510_13761.evalCircuit`, `Papers.arxiv_2510_13761.mqGateCount`: native
  circuit model consisting of arbitrary single-qubit unitaries `U ∈ U(2)` and programmable
  all-to-all multiqubit Ising gates `pureIsingZMat ξ` / `pureIsingXMat ξ` (`main.tex:82-85`).
- `Papers.arxiv_2510_13761.hadLayerCircuit`, `Papers.arxiv_2510_13761.pauliLayerZCircuit`,
  `Papers.arxiv_2510_13761.pauliLayerXCircuit`, `Papers.arxiv_2510_13761.gczCircuit`,
  `Papers.arxiv_2510_13761.gcxCircuit`: explicit compilers into `List (NativeGate n)`.
- `Papers.arxiv_2510_13761.binaryMatrixReal`: real `{0, 1}` matrix lift of a binary coupling
  matrix `ξ : Matrix (Fin n) (Fin n) (ZMod 2)` (`main.tex:227-238`).

## Main results

- `Papers.arxiv_2510_13761.cxGate_five_mq_XZXZX`,
  `Papers.arxiv_2510_13761.cxGate_five_mq_ZXZXZ`: repaired unitary Eqs. (15) and
  (16) (`main.tex:209, 217`), with exact gate-argument ordering matching Eqs.
  (13) and (14), explicit single-qubit Pauli layer, and unit-modulus global
  phase.
- `Papers.arxiv_2510_13761.cxGate_circuit_five_mq`,
  `Papers.arxiv_2510_13761.cnot_sequence_five_mq`: every `n`-qubit linear reversible unitary
  `cxGate M` and every finite sequence of `CNOT` gates is realized with **`≤ 5`** multiqubit
  gates, independent of `n` and sequence length (`main.tex:95, 209-221`).
- `Papers.arxiv_2510_13761.cxGate_circuit_three_mq_of_isSymm`: symmetric `-CX-` circuits need
  **`≤ 3`** multiqubit gates (`main.tex:225`).
- `Papers.arxiv_2510_13761.clifford_bravyiMaslov_decomp`: unitary Bravyi–Maslov normal form
  (Eq. (2), `main.tex:91`).
- `Papers.arxiv_2510_13761.clifford_circuit_six_mq`,
  `Papers.arxiv_2510_13761.clifford_sequence_six_mq`: every `n`-qubit Clifford unitary (and any
  finite sequence of Clifford gates) is realized with **`≤ 6`** multiqubit gates, independent of
  `n` (`main.tex:93, 223`).
- `Papers.arxiv_2510_13761.clifford_circuit_four_mq_of_symm_cx`: any Clifford whose
  Bravyi–Maslov `-CX-` block has symmetric `B` is realized with **`≤ 4`** multiqubit gates
  (`main.tex:93, 225`).
- `Papers.arxiv_2510_13761.nuclearNorm_eq_sum_abs_eigenvalues_of_isHermitian`,
  `Papers.arxiv_2510_13761.nuclearNorm_binaryMatrixReal_le`,
  `Papers.arxiv_2510_13761.totalNuclearNormFive_le`,
  `Papers.arxiv_2510_13761.nuclearNorm_binaryMatrixReal_perm_conj`: eigenvalue `ℓ¹` formula,
  `n^{3/2}` and `5 n^{3/2}` upper bounds, and virtual qubit relabeling invariance for the nuclear
  norm cost functional (`main.tex:227-238`).
- `Papers.arxiv_2510_13761.nonSymm_cx_fin_two_witness`,
  `Papers.arxiv_2510_13761.symm_swap_fin_two_witness`,
  `Papers.arxiv_2510_13761.bell_clifford_fin_two_witness`,
  `Papers.arxiv_2510_13761.nuclearNorm_fin_two_witness`: concrete non-degenerate `n = 2`
  witnesses.
-/

public section

namespace Papers.arxiv_2510_13761

open scoped Matrix

section NativeCircuits

/-- Native quantum gate alphabet on `n` qubits (`main.tex:82-85`): arbitrary single-qubit unitaries
`U ∈ U(2)` acting on qubit `k`, and programmable all-to-all multiqubit `ZZ` or `XX` Ising
entangling gates `pureIsingZMat ξ`, `pureIsingXMat ξ`. -/
inductive NativeGate (n : ℕ) where
  /-- Arbitrary single-qubit unitary `U ∈ U(2)` applied to qubit `k`. -/
  | singleQubit (k : Fin n) (U : Matrix.unitaryGroup (Fin 2) ℂ)
  /-- Programmable all-to-all `ZZ` multiqubit Ising gate
  `exp(-i (π/4) ∑_{k > j} ξ_{kj} Z_k Z_j)`. -/
  | isingZ (ξ : Matrix (Fin n) (Fin n) (ZMod 2))
  /-- Programmable all-to-all `XX` multiqubit Ising gate
  `exp(-i (π/4) ∑_{k > j} ξ_{kj} X_k X_j)`. -/
  | isingX (ξ : Matrix (Fin n) (Fin n) (ZMod 2))

/-- Unitary matrix semantics of a single `NativeGate n` in `U(2^n)`. -/
noncomputable def NativeGate.toUnitary {n : ℕ} :
    NativeGate n → Matrix.unitaryGroup (Fin n → ZMod 2) ℂ
  | .singleQubit k U => singleQubitUnitary k U
  | .isingZ ξ => ⟨pureIsingZMat ξ, pureIsingZMat_mem_unitaryGroup ξ⟩
  | .isingX ξ => ⟨pureIsingXMat ξ, pureIsingXMat_mem_unitaryGroup ξ⟩

/-- Evaluate a native circuit (list of gates) by multiplying their `2^n × 2^n` unitary matrices. -/
noncomputable def evalCircuit {n : ℕ} (C : List (NativeGate n)) :
    Matrix.unitaryGroup (Fin n → ZMod 2) ℂ :=
  (C.map NativeGate.toUnitary).prod

/-- Number of programmable all-to-all multiqubit entangling gates in a native circuit `C`
(single-qubit gates contribute `0`). -/
def mqGateCount {n : ℕ} (C : List (NativeGate n)) : ℕ :=
  C.countP fun g ↦
    match g with
    | .singleQubit _ _ => false
    | .isingZ _ => true
    | .isingX _ => true

@[simp]
theorem evalCircuit_nil (n : ℕ) : evalCircuit ([] : List (NativeGate n)) = 1 := by
  simp [evalCircuit]

@[simp]
theorem evalCircuit_append {n : ℕ} (C₁ C₂ : List (NativeGate n)) :
    evalCircuit (C₁ ++ C₂) = evalCircuit C₁ * evalCircuit C₂ := by
  simp [evalCircuit]

@[simp]
theorem mqGateCount_nil (n : ℕ) : mqGateCount ([] : List (NativeGate n)) = 0 := by
  rfl

@[simp]
theorem mqGateCount_append {n : ℕ} (C₁ C₂ : List (NativeGate n)) :
    mqGateCount (C₁ ++ C₂) = mqGateCount C₁ + mqGateCount C₂ := by
  simp [mqGateCount, List.countP_append]

private lemma evalCircuit_coe_eq_list_prod {n : ℕ} (C : List (NativeGate n)) :
    (evalCircuit C).1 = (C.map fun g ↦ g.toUnitary.1).prod := by
  induction C with
  | nil => rfl
  | cons g t ih =>
    rw [evalCircuit, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    change g.toUnitary.1 * (evalCircuit t).1 = _
    rw [ih]

/-- Native circuit compiling a Hadamard layer `H(J)` using only single-qubit gates. -/
noncomputable def hadLayerCircuit {n : ℕ} (J : Finset (Fin n)) : List (NativeGate n) :=
  ((List.finRange n).filter (· ∈ J)).map fun k ↦ NativeGate.singleQubit k hadamard2

@[simp]
theorem mqGateCount_hadLayerCircuit {n : ℕ} (J : Finset (Fin n)) :
    mqGateCount (hadLayerCircuit J) = 0 := by
  simp [mqGateCount, hadLayerCircuit, List.countP_map]

/-- `hadLayerCircuit J` evaluates to `hadLayerMat J`. -/
theorem evalCircuit_hadLayerCircuit {n : ℕ} (J : Finset (Fin n)) :
    (evalCircuit (hadLayerCircuit J)).1 = hadLayerMat J := by
  rw [evalCircuit_coe_eq_list_prod, hadLayerCircuit, List.map_map, hadLayerMat_eq_list_prod]
  simp [Function.comp_def, NativeGate.toUnitary]

/-- Native circuit compiling the single-qubit Pauli `Z` layer `pauliLayerZMat μ`. -/
noncomputable def pauliLayerZCircuit {n : ℕ} (μ : Fin n → ZMod 2) : List (NativeGate n) :=
  ((List.finRange n).filter (fun k ↦ μ k = 1)).map fun k ↦
    NativeGate.singleQubit k pauliZPhase2

@[simp]
theorem mqGateCount_pauliLayerZCircuit {n : ℕ} (μ : Fin n → ZMod 2) :
    mqGateCount (pauliLayerZCircuit μ) = 0 := by
  simp [mqGateCount, pauliLayerZCircuit, List.countP_map]

/-- `pauliLayerZCircuit μ` evaluates to `pauliLayerZMat μ`. -/
theorem evalCircuit_pauliLayerZCircuit {n : ℕ} (μ : Fin n → ZMod 2) :
    (evalCircuit (pauliLayerZCircuit μ)).1 = pauliLayerZMat μ := by
  rw [evalCircuit_coe_eq_list_prod, pauliLayerZCircuit, List.map_map, pauliLayerZMat_eq_list_prod]
  simp [Function.comp_def, NativeGate.toUnitary]

/-- Native circuit compiling the single-qubit Pauli `X` layer `pauliLayerXMat η`. -/
noncomputable def pauliLayerXCircuit {n : ℕ} (η : Fin n → ZMod 2) : List (NativeGate n) :=
  hadLayerCircuit Finset.univ ++ pauliLayerZCircuit η ++ hadLayerCircuit Finset.univ

@[simp]
theorem mqGateCount_pauliLayerXCircuit {n : ℕ} (η : Fin n → ZMod 2) :
    mqGateCount (pauliLayerXCircuit η) = 0 := by
  simp [pauliLayerXCircuit]

/-- `pauliLayerXCircuit η` evaluates to `pauliLayerXMat η`. -/
theorem evalCircuit_pauliLayerXCircuit {n : ℕ} (η : Fin n → ZMod 2) :
    (evalCircuit (pauliLayerXCircuit η)).1 = pauliLayerXMat η := by
  rw [pauliLayerXCircuit, evalCircuit_append, evalCircuit_append, Submonoid.coe_mul,
    Submonoid.coe_mul, evalCircuit_hadLayerCircuit, evalCircuit_pauliLayerZCircuit,
    pauliLayerXMat_eq_had_conj]

/-- Native circuit compiling `gczGate ξ`: uses `0` multiqubit gates when `ξ` is diagonal (zero
off-diagonal entries) and `1` multiqubit `isingZ` gate otherwise (`main.tex:85, 225`). -/
noncomputable def gczCircuit {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) : List (NativeGate n) :=
  let sq : List (NativeGate n) :=
    ((List.finRange n).filter (fun k ↦ gczDiagCorrection ξ k = 1)).map fun k ↦
      NativeGate.singleQubit k rotZHalf2
  if (List.finRange n).all fun k ↦
      (List.finRange n).all fun j ↦ decide (k = j ∨ ξ k j = 0) then
    sq
  else
    sq ++ [NativeGate.isingZ ξ]

/-- `gczCircuit ξ` uses at most `1` multiqubit gate. -/
theorem mqGateCount_gczCircuit_le_one {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    mqGateCount (gczCircuit ξ) ≤ 1 := by
  dsimp only [gczCircuit]
  split_ifs
  · simp [mqGateCount, List.countP_map, Function.comp_def]
  · simp [mqGateCount, List.countP_append, List.countP_map, Function.comp_def]

/-- When `ξ` has zero off-diagonal entries, `gczCircuit ξ` uses `0` multiqubit gates. -/
theorem mqGateCount_gczCircuit_eq_zero_of_diag {n : ℕ} {ξ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hdiag : ∀ k j : Fin n, k ≠ j → ξ k j = 0) :
    mqGateCount (gczCircuit ξ) = 0 := by
  have hall :
      ((List.finRange n).all fun k ↦
        (List.finRange n).all fun j ↦ decide (k = j ∨ ξ k j = 0)) = true := by
    simp only [List.all_eq_true, List.mem_finRange, forall_true_left, decide_eq_true_eq]
    intro k j
    by_cases hkj : k = j
    · exact Or.inl hkj
    · exact Or.inr (hdiag k j hkj)
  dsimp only [gczCircuit]
  rw [hall]
  simp [mqGateCount, List.countP_map, Function.comp_def]

/-- `gczCircuit ξ` evaluates to `gczGate ξ`. -/
theorem evalCircuit_gczCircuit {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (evalCircuit (gczCircuit ξ)).1 = (gczGate ξ).1.1 := by
  have hsq :
      (evalCircuit (((List.finRange n).filter (fun k ↦ gczDiagCorrection ξ k = 1)).map
          fun k ↦ NativeGate.singleQubit k rotZHalf2)).1 = (gczSingleQubitLayer ξ).1.1 := by
    rw [evalCircuit_coe_eq_list_prod, List.map_map, gczSingleQubitLayer_coe_eq_list_prod]
    simp [Function.comp_def, NativeGate.toUnitary]
  have hgcz : (gczGate ξ).1.1 = (gczSingleQubitLayer ξ).1.1 * pureIsingZMat ξ := by
    rw [gczGate_eq_singleQubit_mul_pureIsingZ]
    change (gczSingleQubitLayer ξ).1.1 * (pureIsingZGate ξ).1.1 = _
    rw [pureIsingZGate_coe]
  rw [hgcz]
  dsimp only [gczCircuit]
  split_ifs with hall
  · have hdiag : ∀ k j : Fin n, k ≠ j → ξ k j = 0 := by
      simp only [List.all_eq_true, List.mem_finRange, forall_true_left, decide_eq_true_eq] at hall
      intro k j hkj
      exact (hall k j).resolve_left hkj
    rw [hsq, pureIsingZMat_eq_one_of_diag hdiag, Matrix.mul_one]
  · rw [evalCircuit_append, Submonoid.coe_mul, hsq, evalCircuit_coe_eq_list_prod]
    simp [NativeGate.toUnitary]

/-- Native circuit compiling `gcxGate ξ`: conjugates `gczCircuit ξ` by single-qubit Hadamard
layers (`main.tex:85`), using `0` multiqubit gates when `ξ` is diagonal and `1` otherwise. -/
noncomputable def gcxCircuit {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) : List (NativeGate n) :=
  hadLayerCircuit Finset.univ ++ gczCircuit ξ ++ hadLayerCircuit Finset.univ

/-- `gcxCircuit ξ` uses at most `1` multiqubit gate. -/
theorem mqGateCount_gcxCircuit_le_one {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    mqGateCount (gcxCircuit ξ) ≤ 1 := by
  simpa [gcxCircuit] using mqGateCount_gczCircuit_le_one ξ

/-- When `ξ` has zero off-diagonal entries, `gcxCircuit ξ` uses `0` multiqubit gates. -/
theorem mqGateCount_gcxCircuit_eq_zero_of_diag {n : ℕ} {ξ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hdiag : ∀ k j : Fin n, k ≠ j → ξ k j = 0) :
    mqGateCount (gcxCircuit ξ) = 0 := by
  simp [gcxCircuit, mqGateCount_gczCircuit_eq_zero_of_diag hdiag]

/-- `gcxCircuit ξ` evaluates to `gcxGate ξ`. -/
theorem evalCircuit_gcxCircuit {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (evalCircuit (gcxCircuit ξ)).1 = (gcxGate ξ).1.1 := by
  rw [gcxCircuit, evalCircuit_append, evalCircuit_append, Submonoid.coe_mul, Submonoid.coe_mul,
    gcxGate_eq_had_conj_gczGate]
  change (evalCircuit (hadLayerCircuit Finset.univ)).1 * (evalCircuit (gczCircuit ξ)).1 *
      (evalCircuit (hadLayerCircuit Finset.univ)).1 =
      (hadLayerGate Finset.univ).1.1 * (gczGate ξ).1.1 * (hadLayerGate Finset.univ).1.1
  rw [evalCircuit_hadLayerCircuit, evalCircuit_gczCircuit, hadLayerGate_coe]

end NativeCircuits

section MainCircuitTheorems

private lemma isSymm_inv_zmod2 {n : ℕ} {S : Matrix (Fin n) (Fin n) (ZMod 2)} (hS : S.IsSymm) :
    S⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hS.eq]

private lemma gl_transpose_inv_transpose_mul {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    (((M : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ)⁻¹)ᵀ * (M : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
  have hM_det : IsUnit (M : Matrix (Fin n) (Fin n) (ZMod 2)).det := by
    have hmul : (M : Matrix (Fin n) (Fin n) (ZMod 2)).det *
        ((M⁻¹ : GL (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2)).det = 1 := by
      rw [← Matrix.det_mul, show (M : Matrix (Fin n) (Fin n) (ZMod 2)) *
          ((M⁻¹ : GL (Fin n) (ZMod 2)) : Matrix _ _ _) = 1 from by exact_mod_cast M.mul_inv,
        Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hmul)
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, Matrix.nonsing_inv_mul _ hM_det]

/-- **Repaired unitary Eq. (15) (`main.tex:209`)**: given invertible symmetric
`S₁, S₂` with `B = S₂ * S₁` and `S₁ * S₂ * M = 1` (`main.tex:287`), the linear reversible unitary
`cxGate M` equals the five-gate `X-Z-X-Z-X` multiqubit product
`gcxGate S₂⁻¹ * gczGate S₂ * gcxGate (S₂⁻¹ + S₁) * gczGate S₁⁻¹ * gcxGate S₁` up to a
single-qubit Pauli layer and unit-modulus global phase `ω`. -/
theorem cxGate_five_mq_XZXZX {n : ℕ} (M : GL (Fin n) (ZMod 2))
    {S₁ S₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hS₁ : S₁.IsSymm) (hS₂ : S₂.IsSymm) (hS₁_u : IsUnit S₁) (hS₂_u : IsUnit S₂)
    (hB : ((M : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ)⁻¹ = S₂ * S₁)
    (hS₁S₂M : S₁ * S₂ * (M : Matrix (Fin n) (Fin n) (ZMod 2)) = 1) :
    ∃ (ω : ℂ) (μ η : Fin n → ZMod 2), ‖ω‖ = 1 ∧
      (cxGate M).1.1 =
        ω • ((gcxGate S₂⁻¹ * gczGate S₂ * gcxGate (S₂⁻¹ + S₁) * gczGate S₁⁻¹ * gcxGate S₁).1.1 *
          pauliLayerZMat μ * pauliLayerXMat η) := by
  let V : cliffordGroup n :=
    gcxGate S₂⁻¹ * gczGate S₂ * gcxGate (S₂⁻¹ + S₁) * gczGate S₁⁻¹ * gcxGate S₁
  have hsymp : symplecticHom n (cxGate M) = symplecticHom n V := by
    apply Subtype.ext
    rw [symplecticHom_cxGate, sympCX_eq_five_XZXZX hS₁_u hS₂_u hB hS₁S₂M]
    simp only [V, map_mul, Submonoid.coe_mul,
      symplecticHom_gcxGate (isSymm_inv_zmod2 hS₂),
      symplecticHom_gczGate hS₂,
      symplecticHom_gcxGate ((isSymm_inv_zmod2 hS₂).add hS₁),
      symplecticHom_gczGate (isSymm_inv_zmod2 hS₁),
      symplecticHom_gcxGate hS₁]
  exact eq_mul_pauliLayer_of_symplecticHom_eq hsymp

/-- **Repaired unitary Eq. (16) (`main.tex:217`)**: given invertible symmetric
`S₁, S₂` with `B = S₂ * S₁` and `S₁ * S₂ * M = 1` (`main.tex:287`), the linear reversible unitary
`cxGate M` equals the five-gate `Z-X-Z-X-Z` multiqubit product
`gczGate S₂ * gcxGate S₂⁻¹ * gczGate (S₂ + S₁⁻¹) * gcxGate S₁ * gczGate S₁⁻¹` up to a
single-qubit Pauli layer and unit-modulus global phase `ω`. -/
theorem cxGate_five_mq_ZXZXZ {n : ℕ} (M : GL (Fin n) (ZMod 2))
    {S₁ S₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hS₁ : S₁.IsSymm) (hS₂ : S₂.IsSymm) (hS₁_u : IsUnit S₁) (hS₂_u : IsUnit S₂)
    (hB : ((M : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ)⁻¹ = S₂ * S₁)
    (hS₁S₂M : S₁ * S₂ * (M : Matrix (Fin n) (Fin n) (ZMod 2)) = 1) :
    ∃ (ω : ℂ) (μ η : Fin n → ZMod 2), ‖ω‖ = 1 ∧
      (cxGate M).1.1 =
        ω • ((gczGate S₂ * gcxGate S₂⁻¹ * gczGate (S₂ + S₁⁻¹) * gcxGate S₁ * gczGate S₁⁻¹).1.1 *
          pauliLayerZMat μ * pauliLayerXMat η) := by
  let V : cliffordGroup n :=
    gczGate S₂ * gcxGate S₂⁻¹ * gczGate (S₂ + S₁⁻¹) * gcxGate S₁ * gczGate S₁⁻¹
  have hsymp : symplecticHom n (cxGate M) = symplecticHom n V := by
    apply Subtype.ext
    rw [symplecticHom_cxGate, sympCX_eq_five_ZXZXZ hS₁_u hS₂_u hB hS₁S₂M]
    simp only [V, map_mul, Submonoid.coe_mul,
      symplecticHom_gczGate hS₂,
      symplecticHom_gcxGate (isSymm_inv_zmod2 hS₂),
      symplecticHom_gczGate (hS₂.add (isSymm_inv_zmod2 hS₁)),
      symplecticHom_gcxGate hS₁,
      symplecticHom_gczGate (isSymm_inv_zmod2 hS₁)]
  exact eq_mul_pauliLayer_of_symplecticHom_eq hsymp

/-- **Headline 5-gate linear reversible (`-CX-`) theorem (`main.tex:95, 209-221`)**: every
`n`-qubit linear reversible unitary `cxGate M` (`M ∈ GL (Fin n) (ZMod 2)`) is implemented up to a
unit-modulus global phase `ω` by a native circuit `C` using at most **`5`** programmable
all-to-all multiqubit gates, independent of `n`. -/
theorem cxGate_circuit_five_mq {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    ∃ (C : List (NativeGate n)) (ω : ℂ),
      mqGateCount C ≤ 5 ∧ ‖ω‖ = 1 ∧ (cxGate M).1.1 = ω • (evalCircuit C).1 := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hS₁_u, hS₂_u, hB, hS₁S₂M, -⟩ :=
    exists_symm_factorization_zmod_two (gl_transpose_inv_transpose_mul M)
  obtain ⟨ω, μ, η, hω, hEq⟩ := cxGate_five_mq_XZXZX M hS₁ hS₂ hS₁_u hS₂_u hB hS₁S₂M
  let C : List (NativeGate n) :=
    gcxCircuit S₂⁻¹ ++ gczCircuit S₂ ++ gcxCircuit (S₂⁻¹ + S₁) ++ gczCircuit S₁⁻¹ ++
      gcxCircuit S₁ ++ pauliLayerZCircuit μ ++ pauliLayerXCircuit η
  refine ⟨C, ω, ?_, hω, ?_⟩
  · have h1 := mqGateCount_gcxCircuit_le_one S₂⁻¹
    have h2 := mqGateCount_gczCircuit_le_one S₂
    have h3 := mqGateCount_gcxCircuit_le_one (S₂⁻¹ + S₁)
    have h4 := mqGateCount_gczCircuit_le_one S₁⁻¹
    have h5 := mqGateCount_gcxCircuit_le_one S₁
    simp only [C, mqGateCount_append, mqGateCount_pauliLayerZCircuit,
      mqGateCount_pauliLayerXCircuit]
    omega
  · rw [hEq]
    congr 1
    simp only [C, evalCircuit_append, Submonoid.coe_mul, evalCircuit_gcxCircuit,
      evalCircuit_gczCircuit, evalCircuit_pauliLayerZCircuit, evalCircuit_pauliLayerXCircuit]
    rfl

/-- **Any finite sequence of `CNOT` gates needs at most `5` multiqubit gates (`main.tex:95`)**:
for any `n` and any arbitrarily long list `L` of `CNOT` gates on `n` qubits, the composite unitary
`(L.map fun p ↦ cnotGate p.2).prod` is realized up to global phase with `mqGateCount C ≤ 5`. -/
theorem cnot_sequence_five_mq {n : ℕ} (L : List {p : Fin n × Fin n // p.1 ≠ p.2}) :
    ∃ (C : List (NativeGate n)) (ω : ℂ),
      mqGateCount C ≤ 5 ∧ ‖ω‖ = 1 ∧
        ((L.map fun p ↦ cnotGate p.2).prod).1.1 = ω • (evalCircuit C).1 := by
  have hprod : (L.map fun p ↦ cnotGate p.2).prod = cxGate (L.map fun p ↦ cnotGL p.2).prod := by
    induction L with
    | nil => simp [cxGate_one]
    | cons a t ih =>
      rw [List.map_cons, List.prod_cons, ih, cnotGate_eq_cxGate, ← cxGate_mul,
        List.map_cons, List.prod_cons]
  rw [hprod]
  exact cxGate_circuit_five_mq _

/-- **Symmetric `-CX-` 3-gate reduction (`main.tex:225`)**: whenever `M : GL (Fin n) (ZMod 2)` is
symmetric (equivalently `B = (Mᵀ)⁻¹` is symmetric), `cxGate M` is implemented up to a unit-modulus
global phase by a native circuit using at most **`3`** programmable multiqubit gates. -/
theorem cxGate_circuit_three_mq_of_isSymm {n : ℕ} (M : GL (Fin n) (ZMod 2))
    (hM : (M : Matrix (Fin n) (Fin n) (ZMod 2)).IsSymm) :
    ∃ (C : List (NativeGate n)) (ω : ℂ),
      mqGateCount C ≤ 3 ∧ ‖ω‖ = 1 ∧ (cxGate M).1.1 = ω • (evalCircuit C).1 := by
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := ((M : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ)⁻¹
  have hB_symm : B.IsSymm := isSymm_inv_zmod2 (by rwa [hM.eq])
  have hBA : Bᵀ * (M : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := gl_transpose_inv_transpose_mul M
  let V : cliffordGroup n :=
    gcxGate B⁻¹ * gczGate B * gcxGate (B⁻¹ + 1) * gczGate 1 * gcxGate 1
  have hsymp : symplecticHom n (cxGate M) = symplecticHom n V := by
    apply Subtype.ext
    rw [symplecticHom_cxGate, (sympCX_eq_three_entangling_of_isSymm hBA hB_symm).1]
    simp only [V, map_mul, Submonoid.coe_mul,
      symplecticHom_gcxGate (isSymm_inv_zmod2 hB_symm),
      symplecticHom_gczGate hB_symm,
      symplecticHom_gcxGate ((isSymm_inv_zmod2 hB_symm).add Matrix.isSymm_one),
      symplecticHom_gczGate Matrix.isSymm_one,
      symplecticHom_gcxGate Matrix.isSymm_one]
  obtain ⟨ω, μ, η, hω, hEq⟩ := eq_mul_pauliLayer_of_symplecticHom_eq hsymp
  let C : List (NativeGate n) :=
    gcxCircuit B⁻¹ ++ gczCircuit B ++ gcxCircuit (B⁻¹ + 1) ++ gczCircuit 1 ++
      gcxCircuit 1 ++ pauliLayerZCircuit μ ++ pauliLayerXCircuit η
  have hdiag1 : ∀ k j : Fin n, k ≠ j → (1 : Matrix (Fin n) (Fin n) (ZMod 2)) k j = 0 :=
    fun k j hkj ↦ Matrix.one_apply_ne hkj
  refine ⟨C, ω, ?_, hω, ?_⟩
  · have h1 := mqGateCount_gcxCircuit_le_one B⁻¹
    have h2 := mqGateCount_gczCircuit_le_one B
    have h3 := mqGateCount_gcxCircuit_le_one (B⁻¹ + 1)
    have h4 := mqGateCount_gczCircuit_eq_zero_of_diag hdiag1
    have h5 := mqGateCount_gcxCircuit_eq_zero_of_diag hdiag1
    simp only [C, mqGateCount_append, mqGateCount_pauliLayerZCircuit,
      mqGateCount_pauliLayerXCircuit, h4, h5]
    omega
  · rw [hEq]
    congr 1
    simp only [C, evalCircuit_append, Submonoid.coe_mul, evalCircuit_gcxCircuit,
      evalCircuit_gczCircuit, evalCircuit_pauliLayerZCircuit, evalCircuit_pauliLayerXCircuit]
    rfl

/-- **Unitary Bravyi–Maslov normal form (Eq. (2), `main.tex:91`)**: every `n`-qubit Clifford
unitary `U` factors (up to unit-modulus global phase and a single-qubit Pauli layer) as a
single-qubit Hadamard layer, two symmetric `GCZ`/`GCX` layers, and one linear reversible `-CX-`
gate `cxGate M`. -/
theorem clifford_bravyiMaslov_decomp {n : ℕ} (U : cliffordGroup n) :
    ∃ (J : Finset (Fin n)) (Γ₁ Γ₂ : Matrix (Fin n) (Fin n) (ZMod 2))
      (M : GL (Fin n) (ZMod 2)) (ω : ℂ) (μ η : Fin n → ZMod 2),
      Γ₁.IsSymm ∧ Γ₂.IsSymm ∧ ‖ω‖ = 1 ∧
      U.1.1 =
        ω • ((hadLayerGate J * gcxGate Γ₂ * gczGate Γ₁ * cxGate M).1.1 *
          pauliLayerZMat μ * pauliLayerXMat η) := by
  obtain ⟨J, Γ₁, Γ₂, A, B, hΓ₁, hΓ₂, hBA, hS_eq, -⟩ :=
    exists_symp_bravyiMaslov_decomp (symplecticHom n U).2
  have hA_det : IsUnit A.det := by
    have hmul : Bᵀ.det * A.det = 1 := by rw [← Matrix.det_mul, hBA, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hmul)
  have hA_inv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_det
  have hA_mul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_det
  let M : GL (Fin n) (ZMod 2) := ⟨A, A⁻¹, hA_mul_inv, hA_inv_mul⟩
  have hB_eq : ((M : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ)⁻¹ = B := by
    have hmul : (M : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ * B = 1 := by
      have ht := congrArg Matrix.transpose hBA
      simpa [Matrix.transpose_mul, M] using ht
    exact Matrix.inv_eq_right_inv hmul
  let V : cliffordGroup n := hadLayerGate J * gcxGate Γ₂ * gczGate Γ₁ * cxGate M
  have hsymp : symplecticHom n U = symplecticHom n V := by
    apply Subtype.ext
    rw [hS_eq]
    simp only [V, map_mul, Submonoid.coe_mul, symplecticHom_hadLayerGate,
      symplecticHom_gcxGate hΓ₂, symplecticHom_gczGate hΓ₁, symplecticHom_cxGate, hB_eq]
    rfl
  obtain ⟨ω, μ, η, hω, hEq⟩ := eq_mul_pauliLayer_of_symplecticHom_eq hsymp
  exact ⟨J, Γ₁, Γ₂, M, ω, μ, η, hΓ₁, hΓ₂, hω, hEq⟩

/-- **Headline 6-gate arbitrary Clifford theorem (`main.tex:93, 223`)**: every `n`-qubit Clifford
unitary `U ∈ cliffordGroup n` is implemented up to a unit-modulus global phase `ω` (`‖ω‖ = 1`) by
a native circuit `C` using at most **`6`** programmable all-to-all multiqubit entangling gates,
independent of `n`. -/
theorem clifford_circuit_six_mq {n : ℕ} (U : cliffordGroup n) :
    ∃ (C : List (NativeGate n)) (ω : ℂ),
      mqGateCount C ≤ 6 ∧ ‖ω‖ = 1 ∧ U.1.1 = ω • (evalCircuit C).1 := by
  obtain ⟨J, Γ₁, Γ₂, S₁, S₂, hΓ₁, hΓ₂, hS₁, hS₂, -, -, hS_eq⟩ :=
    exists_symp_six_mq_decomp (symplecticHom n U).2
  let V : cliffordGroup n :=
    hadLayerGate J * gcxGate Γ₂ * gczGate (Γ₁ + S₂) * gcxGate S₂⁻¹ *
      gczGate (S₂ + S₁⁻¹) * gcxGate S₁ * gczGate S₁⁻¹
  have hsymp : symplecticHom n U = symplecticHom n V := by
    apply Subtype.ext
    rw [hS_eq]
    simp only [V, map_mul, Submonoid.coe_mul, symplecticHom_hadLayerGate,
      symplecticHom_gcxGate hΓ₂,
      symplecticHom_gczGate (hΓ₁.add hS₂),
      symplecticHom_gcxGate (isSymm_inv_zmod2 hS₂),
      symplecticHom_gczGate (hS₂.add (isSymm_inv_zmod2 hS₁)),
      symplecticHom_gcxGate hS₁,
      symplecticHom_gczGate (isSymm_inv_zmod2 hS₁)]
  obtain ⟨ω, μ, η, hω, hEq⟩ := eq_mul_pauliLayer_of_symplecticHom_eq hsymp
  let C : List (NativeGate n) :=
    hadLayerCircuit J ++ gcxCircuit Γ₂ ++ gczCircuit (Γ₁ + S₂) ++ gcxCircuit S₂⁻¹ ++
      gczCircuit (S₂ + S₁⁻¹) ++ gcxCircuit S₁ ++ gczCircuit S₁⁻¹ ++
      pauliLayerZCircuit μ ++ pauliLayerXCircuit η
  refine ⟨C, ω, ?_, hω, ?_⟩
  · have h1 := mqGateCount_gcxCircuit_le_one Γ₂
    have h2 := mqGateCount_gczCircuit_le_one (Γ₁ + S₂)
    have h3 := mqGateCount_gcxCircuit_le_one S₂⁻¹
    have h4 := mqGateCount_gczCircuit_le_one (S₂ + S₁⁻¹)
    have h5 := mqGateCount_gcxCircuit_le_one S₁
    have h6 := mqGateCount_gczCircuit_le_one S₁⁻¹
    simp only [C, mqGateCount_append, mqGateCount_hadLayerCircuit,
      mqGateCount_pauliLayerZCircuit, mqGateCount_pauliLayerXCircuit]
    omega
  · rw [hEq]
    congr 1
    simp only [C, V, evalCircuit_append, Subgroup.coe_mul, Submonoid.coe_mul,
      evalCircuit_hadLayerCircuit, hadLayerGate_coe, evalCircuit_gcxCircuit,
      evalCircuit_gczCircuit, evalCircuit_pauliLayerZCircuit, evalCircuit_pauliLayerXCircuit]

/-- **Any finite sequence of Clifford gates needs at most `6` multiqubit gates (`main.tex:93`)**:
any product `L.prod` of arbitrarily many `n`-qubit Clifford operations is realized up to global
phase with `mqGateCount C ≤ 6`. -/
theorem clifford_sequence_six_mq {n : ℕ} (L : List (cliffordGroup n)) :
    ∃ (C : List (NativeGate n)) (ω : ℂ),
      mqGateCount C ≤ 6 ∧ ‖ω‖ = 1 ∧ L.prod.1.1 = ω • (evalCircuit C).1 :=
  clifford_circuit_six_mq L.prod

/-- **Symmetric-`-CX-` 4-gate Clifford reduction (`main.tex:93, 225`)**: if a Clifford operation `U`
has symplectic normal form `sympHadLayer J * sympX Γ₂ * sympZ Γ₁ * sympCX A B` with symmetric `B`,
then `U` is implemented up to a unit-modulus global phase using at most **`4`** programmable
multiqubit gates. -/
theorem clifford_circuit_four_mq_of_symm_cx {n : ℕ} (U : cliffordGroup n)
    {J : Finset (Fin n)} {Γ₁ Γ₂ A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hΓ₁ : Γ₁.IsSymm) (hΓ₂ : Γ₂.IsSymm) (hBA : Bᵀ * A = 1) (hB : B.IsSymm)
    (hS : (symplecticHom n U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) =
      sympHadLayer J * sympX Γ₂ * sympZ Γ₁ * sympCX A B) :
    ∃ (C : List (NativeGate n)) (ω : ℂ),
      mqGateCount C ≤ 4 ∧ ‖ω‖ = 1 ∧ U.1.1 = ω • (evalCircuit C).1 := by
  let V : cliffordGroup n :=
    hadLayerGate J * gcxGate Γ₂ * gczGate (Γ₁ + B) * gcxGate B⁻¹ *
      gczGate (B + 1) * gcxGate 1 * gczGate 1
  have hsymp : symplecticHom n U = symplecticHom n V := by
    apply Subtype.ext
    rw [hS, (sympCX_eq_three_entangling_of_isSymm hBA hB).2]
    simp only [V, map_mul, Submonoid.coe_mul, symplecticHom_hadLayerGate,
      symplecticHom_gcxGate hΓ₂,
      symplecticHom_gczGate (hΓ₁.add hB),
      symplecticHom_gcxGate (isSymm_inv_zmod2 hB),
      symplecticHom_gczGate (hB.add Matrix.isSymm_one),
      symplecticHom_gcxGate Matrix.isSymm_one,
      symplecticHom_gczGate Matrix.isSymm_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (sympZ Γ₁) (sympZ B), sympZ_mul]
  obtain ⟨ω, μ, η, hω, hEq⟩ := eq_mul_pauliLayer_of_symplecticHom_eq hsymp
  let C : List (NativeGate n) :=
    hadLayerCircuit J ++ gcxCircuit Γ₂ ++ gczCircuit (Γ₁ + B) ++ gcxCircuit B⁻¹ ++
      gczCircuit (B + 1) ++ gcxCircuit 1 ++ gczCircuit 1 ++
      pauliLayerZCircuit μ ++ pauliLayerXCircuit η
  have hdiag1 : ∀ k j : Fin n, k ≠ j → (1 : Matrix (Fin n) (Fin n) (ZMod 2)) k j = 0 :=
    fun k j hkj ↦ Matrix.one_apply_ne hkj
  refine ⟨C, ω, ?_, hω, ?_⟩
  · have h1 := mqGateCount_gcxCircuit_le_one Γ₂
    have h2 := mqGateCount_gczCircuit_le_one (Γ₁ + B)
    have h3 := mqGateCount_gcxCircuit_le_one B⁻¹
    have h4 := mqGateCount_gczCircuit_le_one (B + 1)
    have h5 := mqGateCount_gcxCircuit_eq_zero_of_diag hdiag1
    have h6 := mqGateCount_gczCircuit_eq_zero_of_diag hdiag1
    simp only [C, mqGateCount_append, mqGateCount_hadLayerCircuit,
      mqGateCount_pauliLayerZCircuit, mqGateCount_pauliLayerXCircuit, h5, h6]
    omega
  · rw [hEq]
    congr 1
    simp only [C, V, evalCircuit_append, Subgroup.coe_mul, Submonoid.coe_mul,
      evalCircuit_hadLayerCircuit, hadLayerGate_coe, evalCircuit_gcxCircuit,
      evalCircuit_gczCircuit, evalCircuit_pauliLayerZCircuit, evalCircuit_pauliLayerXCircuit]

end MainCircuitTheorems

section NuclearNormAnalysis

/-- Real `{0, 1}` matrix lift of a binary coupling matrix `ξ : Matrix (Fin n) (Fin n) (ZMod 2)`
for evaluating the nuclear norm `‖ξ‖_*` (`main.tex:227-238`). -/
def binaryMatrixReal {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ((ξ i j).val : ℝ)

private lemma permMatrix_mem_unitaryGroup_real {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℝ ∈ Matrix.unitaryGroup (Fin n) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- **Eigenvalue `ℓ¹` characterization of the nuclear norm for real symmetric matrices
(`main.tex:227`)**: for any symmetric `A : Matrix (Fin n) (Fin n) ℝ` (`hA : A.IsHermitian`),
`Matrix.OrderedSVD.nuclearNorm A = ∑ k : Fin n, |hA.eigenvalues k|`. -/
theorem nuclearNorm_eq_sum_abs_eigenvalues_of_isHermitian {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Matrix.OrderedSVD.nuclearNorm A = ∑ k : Fin n, |hA.eigenvalues k| := by
  let U : Matrix.unitaryGroup (Fin n) ℝ := hA.eigenvectorUnitary
  have hspec : A = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hA.eigenvalues *
      (star U : Matrix.unitaryGroup (Fin n) ℝ).1 := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have h1 : Matrix.OrderedSVD.nuclearNorm A =
      Matrix.OrderedSVD.nuclearNorm (Matrix.diagonal hA.eigenvalues) := by
    conv_lhs => rw [hspec]
    exact Matrix.OrderedSVD.nuclearNorm_unitary_mul_mul_unitary
      (Matrix.diagonal hA.eigenvalues) U (star U)
  let sgn : Fin n → ℝ := fun k ↦ if hA.eigenvalues k < 0 then -1 else 1
  have hsgn_unit : Matrix.diagonal sgn ∈ Matrix.unitaryGroup (Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, star_trivial]
    by_cases hij : i = j
    · subst hij
      dsimp only [sgn]; split_ifs <;> simp
    · simp [hij]
  let Dsgn : Matrix.unitaryGroup (Fin n) ℝ := ⟨Matrix.diagonal sgn, hsgn_unit⟩
  have habs_diag : (Dsgn : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hA.eigenvalues =
      Matrix.diagonal (fun k ↦ |hA.eigenvalues k|) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext k
    dsimp only [Dsgn, sgn]
    split_ifs with hlt
    · rw [abs_of_neg hlt]; ring
    · rw [abs_of_nonneg (not_lt.mp hlt), one_mul]
  let τ : Equiv.Perm (Fin n) := Tuple.sort fun k : Fin n ↦ -|hA.eigenvalues k|
  have hanti : Antitone (fun k : Fin n ↦ |hA.eigenvalues (τ k)|) := by
    intro a b hab
    have hmon := Tuple.monotone_sort (fun k : Fin n ↦ -|hA.eigenvalues k|) hab
    simp only [Function.comp_apply] at hmon
    dsimp only [τ]
    linarith
  let Pτ : Matrix.unitaryGroup (Fin n) ℝ := ⟨τ.permMatrix ℝ, permMatrix_mem_unitaryGroup_real τ⟩
  let PτInv : Matrix.unitaryGroup (Fin n) ℝ :=
    ⟨τ⁻¹.permMatrix ℝ, permMatrix_mem_unitaryGroup_real τ⁻¹⟩
  have hperm_apply : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n),
      σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := fun σ i j ↦ by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hperm_diag :
      (Pτ : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun k ↦ |hA.eigenvalues k|) *
          (PτInv : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.OrderedSVD.rectDiag n n (fun k : Fin (min n n) ↦
          |hA.eigenvalues (τ ⟨k.val, lt_of_lt_of_le k.isLt (min_le_left n n)⟩)|) := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Pτ, PτInv, hperm_apply, Matrix.OrderedSVD.rectDiag_apply]
    rw [Finset.sum_eq_single (τ i)]
    · rw [Matrix.diagonal_mul]
      simp only [↓reduceIte, one_mul, hperm_apply]
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · have hval_ne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        simp [hij, hval_ne]
    · intro k _ hki
      have hne : τ i ≠ k := fun h ↦ hki h.symm
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 : Matrix.OrderedSVD.nuclearNorm (Matrix.diagonal hA.eigenvalues) =
      Matrix.OrderedSVD.nuclearNorm
        (Matrix.OrderedSVD.rectDiag n n (fun k : Fin (min n n) ↦
          |hA.eigenvalues (τ ⟨k.val, lt_of_lt_of_le k.isLt (min_le_left n n)⟩)|)) := by
    rw [← hperm_diag, ← habs_diag]
    have hmul : (Pτ : Matrix _ _ ℝ) * ((Dsgn : Matrix _ _ ℝ) * Matrix.diagonal hA.eigenvalues) *
        (PτInv : Matrix _ _ ℝ) =
        ((Pτ * Dsgn : Matrix.unitaryGroup (Fin n) ℝ) : Matrix _ _ ℝ) *
          Matrix.diagonal hA.eigenvalues * (PτInv : Matrix _ _ ℝ) := by
      simp [Matrix.mul_assoc]
    rw [hmul, Matrix.OrderedSVD.nuclearNorm_unitary_mul_mul_unitary]
  rw [h1, h2, Matrix.OrderedSVD.nuclearNorm_def]
  have hnn : ∀ k : Fin (min n n),
      0 ≤ |hA.eigenvalues (τ ⟨k.val, lt_of_lt_of_le k.isLt (min_le_left n n)⟩)| :=
    fun _ ↦ abs_nonneg _
  have hanti' : Antitone (fun k : Fin (min n n) ↦
      |hA.eigenvalues (τ ⟨k.val, lt_of_lt_of_le k.isLt (min_le_left n n)⟩)|) :=
    fun a b hab ↦ hanti (show (⟨a.val, _⟩ : Fin n) ≤ ⟨b.val, _⟩ from hab)
  have hsing : ∀ k : Fin (min n n),
      Matrix.OrderedSVD.singVal
        (Matrix.OrderedSVD.rectDiag n n (fun j : Fin (min n n) ↦
          |hA.eigenvalues (τ ⟨j.val, lt_of_lt_of_le j.isLt (min_le_left n n)⟩)|)) k =
        |hA.eigenvalues (τ ⟨k.val, lt_of_lt_of_le k.isLt (min_le_left n n)⟩)| :=
    Matrix.OrderedSVD.singVal_rectDiag n n _ hnn hanti'
  simp_rw [hsing]
  let e : Fin (min n n) ≃ Fin n := finCongr (min_self n)
  rw [Fintype.sum_equiv e _ (fun k : Fin n ↦ |hA.eigenvalues (τ k)|) (fun k ↦ by rfl)]
  exact Equiv.sum_comp τ (fun k : Fin n ↦ |hA.eigenvalues k|)

/-- **Analytical `O(n^{3/2})` upper bound on the nuclear norm of any binary coupling matrix
(`main.tex:227-238`)**: for every `ξ : Matrix (Fin n) (Fin n) (ZMod 2)`,
`‖binaryMatrixReal ξ‖_* ≤ n * √n = n^{3/2}`. -/
theorem nuclearNorm_binaryMatrixReal_le {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix.OrderedSVD.nuclearNorm (binaryMatrixReal ξ) ≤ (n : ℝ) * Real.sqrt n := by
  let A : Matrix (Fin n) (Fin n) ℝ := binaryMatrixReal ξ
  have hcs : (∑ k : Fin (min n n), Matrix.OrderedSVD.singVal A k) ^ 2 ≤
      (∑ _ : Fin (min n n), (1 : ℝ) ^ 2) *
        ∑ k : Fin (min n n), Matrix.OrderedSVD.singVal A k ^ 2 := by
    simpa only [one_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (min n n)))
        (fun _ ↦ (1 : ℝ)) (fun k ↦ Matrix.OrderedSVD.singVal A k)
  have hcard : (∑ _ : Fin (min n n), (1 : ℝ) ^ 2) = (n : ℝ) := by
    simp [min_self]
  have htrace :
      ∑ k : Fin (min n n), Matrix.OrderedSVD.singVal A k ^ 2 = (Aᴴ * A).trace := by
    simpa using Matrix.OrderedSVD.sum_sq_singVal_eq_re_trace_conjTranspose_mul A
  have htrace_le : (Aᴴ * A).trace ≤ (n : ℝ) ^ 2 := by
    rw [Matrix.trace]
    have hdiag : ∀ i : Fin n, (Aᴴ * A) i i ≤ (n : ℝ) := fun i ↦ by
      rw [Matrix.mul_apply]
      calc ∑ j : Fin n, Aᴴ i j * A j i
          ≤ ∑ _ : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            simp only [A, Matrix.conjTranspose_apply, star_trivial, binaryMatrixReal,
              Matrix.of_apply]
            rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (ξ j i) with h0 | h1
            · simp [h0]
            · simp [h1, ZMod.val_one]
        _ = (n : ℝ) := by simp
    calc ∑ i : Fin n, (Aᴴ * A) i i
        ≤ ∑ _ : Fin n, (n : ℝ) := Finset.sum_le_sum fun i _ ↦ hdiag i
      _ = (n : ℝ) ^ 2 := by simp [sq]
  have hsq : Matrix.OrderedSVD.nuclearNorm A ^ 2 ≤ ((n : ℝ) * Real.sqrt n) ^ 2 := by
    rw [Matrix.OrderedSVD.nuclearNorm_def]
    calc (∑ k : Fin (min n n), Matrix.OrderedSVD.singVal A k) ^ 2
        ≤ (n : ℝ) * (Aᴴ * A).trace := by rw [← hcard, ← htrace]; exact hcs
      _ ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left htrace_le (Nat.cast_nonneg n)
      _ = ((n : ℝ) * Real.sqrt n) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  have hnn1 : 0 ≤ Matrix.OrderedSVD.nuclearNorm A := Matrix.OrderedSVD.nuclearNorm_nonneg A
  have hnn2 : 0 ≤ (n : ℝ) * Real.sqrt n := by positivity
  nlinarith

/-- Total nuclear norm of the five coupling matrices in any 5-gate `-CX-` decomposition is at most
`5 * n * √n` (`main.tex:227-238`). -/
theorem totalNuclearNormFive_le {n : ℕ} (ξ : Fin 5 → Matrix (Fin n) (Fin n) (ZMod 2)) :
    ∑ r : Fin 5, Matrix.OrderedSVD.nuclearNorm (binaryMatrixReal (ξ r)) ≤
      5 * ((n : ℝ) * Real.sqrt n) := by
  calc ∑ r : Fin 5, Matrix.OrderedSVD.nuclearNorm (binaryMatrixReal (ξ r))
      ≤ ∑ _ : Fin 5, ((n : ℝ) * Real.sqrt n) :=
        Finset.sum_le_sum fun r _ ↦ nuclearNorm_binaryMatrixReal_le (ξ r)
    _ = 5 * ((n : ℝ) * Real.sqrt n) := by simp

/-- **Virtual qubit permutation invariance (`main.tex:229`)**: relabeling the `n` qubits by any
permutation `σ : Equiv.Perm (Fin n)` (`ξ ↦ ξ.submatrix σ σ`) leaves the nuclear norm of
`binaryMatrixReal ξ` unchanged. -/
theorem nuclearNorm_binaryMatrixReal_perm_conj {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix.OrderedSVD.nuclearNorm (binaryMatrixReal (ξ.submatrix σ σ)) =
      Matrix.OrderedSVD.nuclearNorm (binaryMatrixReal ξ) := by
  let Pσ : Matrix.unitaryGroup (Fin n) ℝ := ⟨σ.permMatrix ℝ, permMatrix_mem_unitaryGroup_real σ⟩
  let PσInv : Matrix.unitaryGroup (Fin n) ℝ :=
    ⟨σ⁻¹.permMatrix ℝ, permMatrix_mem_unitaryGroup_real σ⁻¹⟩
  have hsub : binaryMatrixReal (ξ.submatrix σ σ) =
      (Pσ : Matrix (Fin n) (Fin n) ℝ) * binaryMatrixReal ξ *
        (PσInv : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Pσ, PσInv, binaryMatrixReal, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.Perm.permMatrix]
    rw [Finset.sum_eq_single (σ i)]
    · simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (σ j)]
      · simp
      · intro k _ hkj
        have hne : σ.symm k ≠ j := fun h ↦ hkj (by rw [← h, Equiv.apply_symm_apply])
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hki
      have hne : σ i ≠ k := fun h ↦ hki h.symm
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsub, Matrix.OrderedSVD.nuclearNorm_unitary_mul_mul_unitary]

end NuclearNormAnalysis

section NonDegenerateWitnesses

/-- Concrete non-degenerate `n = 2` non-symmetric `-CX-` witness (`CNOT_{1 → 0}`): `M` is not
symmetric and is realized with `≤ 5` multiqubit gates. -/
theorem nonSymm_cx_fin_two_witness :
    let M : GL (Fin 2) (ZMod 2) := cnotGL (by decide : (1 : Fin 2) ≠ 0)
    ¬ (M : Matrix (Fin 2) (Fin 2) (ZMod 2)).IsSymm ∧
      ∃ (C : List (NativeGate 2)) (ω : ℂ),
        mqGateCount C ≤ 5 ∧ ‖ω‖ = 1 ∧ (cxGate M).1.1 = ω • (evalCircuit C).1 := by
  let M : GL (Fin 2) (ZMod 2) := cnotGL (by decide : (1 : Fin 2) ≠ 0)
  refine ⟨?_, cxGate_circuit_five_mq M⟩
  intro hsym
  have h01 := congrFun₂ hsym.eq 0 1
  simp only [Matrix.transpose_apply, cnotGL_coe, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply] at h01
  revert h01
  decide

/-- Concrete non-degenerate `n = 2` symmetric `-CX-` witness (`SWAP`): `M` is symmetric and
nontrivial (`M ≠ 1`), and is realized with `≤ 3` multiqubit gates. -/
theorem symm_swap_fin_two_witness :
    ∃ M : GL (Fin 2) (ZMod 2),
      M ≠ 1 ∧ (M : Matrix (Fin 2) (Fin 2) (ZMod 2)).IsSymm ∧
      ∃ (C : List (NativeGate 2)) (ω : ℂ),
        mqGateCount C ≤ 3 ∧ ‖ω‖ = 1 ∧ (cxGate M).1.1 = ω • (evalCircuit C).1 := by
  let S : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![1, 0]]
  have hsq : S * S = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> decide
  have hS_sym : S.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> decide
  let M : GL (Fin 2) (ZMod 2) := ⟨S, S, hsq, hsq⟩
  have hne : M ≠ 1 := by
    intro h
    have hmat : (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 :=
      congrArg (fun u : GL (Fin 2) (ZMod 2) ↦ (u : Matrix (Fin 2) (Fin 2) (ZMod 2))) h
    have h00 : S 0 0 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 := congrFun₂ hmat 0 0
    revert h00; decide
  exact ⟨M, hne, hS_sym, cxGate_circuit_three_mq_of_isSymm M hS_sym⟩

/-- Concrete non-degenerate `n = 2` entangling Clifford witness (Bell-state preparation circuit
`CNOT_{0 → 1} · H_0`): genuinely entangling (`symplecticHom 2 U ≠ 1`) and realized with `≤ 6`
multiqubit gates. -/
theorem bell_clifford_fin_two_witness :
    let U : cliffordGroup 2 :=
      cnotGate (by decide : (0 : Fin 2) ≠ 1) * hadLayerGate ({0} : Finset (Fin 2))
    (symplecticHom 2 U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) ≠ 1 ∧
      ∃ (C : List (NativeGate 2)) (ω : ℂ),
        mqGateCount C ≤ 6 ∧ ‖ω‖ = 1 ∧ U.1.1 = ω • (evalCircuit C).1 := by
  let U : cliffordGroup 2 :=
    cnotGate (by decide : (0 : Fin 2) ≠ 1) * hadLayerGate ({0} : Finset (Fin 2))
  refine ⟨?_, clifford_circuit_six_mq U⟩
  intro h1
  have hval := congrFun₂ h1 (.inr 0) (.inl 0)
  rw [map_mul, Submonoid.coe_mul, symplecticHom_cnotGate, symplecticHom_hadLayerGate,
    Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two] at hval
  simp only [sympCNOT_eq_sympCX, sympCX_apply_inr_inl, sympCX_apply_inr_inr,
    sympHadLayer_apply_inl_inl, sympHadLayer_apply_inr_inl, diagMask_apply,
    Matrix.add_apply, Matrix.one_apply, Matrix.single_apply] at hval
  revert hval
  decide

/-- Concrete non-degenerate `n = 2` nuclear norm witness: for the symmetric binary matrix
`ξ = [[0, 1], [1, 0]]`, `‖binaryMatrixReal ξ‖_* = 2 ≤ 2 * √2`. -/
theorem nuclearNorm_fin_two_witness :
    let ξ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![1, 0]]
    ξ.IsSymm ∧
      Matrix.OrderedSVD.nuclearNorm (binaryMatrixReal ξ) = 2 ∧
      Matrix.OrderedSVD.nuclearNorm (binaryMatrixReal ξ) ≤ (2 : ℝ) * Real.sqrt 2 := by
  let ξ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![1, 0]]
  have hsym : ξ.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hEq : binaryMatrixReal ξ =
      ((Equiv.swap (0 : Fin 2) 1).permMatrix ℝ) *
        Matrix.OrderedSVD.rectDiag 2 2 (fun _ ↦ (1 : ℝ)) * (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_two]
    have hcast1 : (ZMod.cast (1 : ZMod 2) : ℝ) = 1 := by
      have hv : (1 : ZMod 2).val = 1 := rfl
      change ((1 : ZMod 2).val : ℝ) = 1
      rw [hv, Nat.cast_one]
    fin_cases i <;> fin_cases j <;>
      simp [ξ, binaryMatrixReal, Equiv.Perm.permMatrix, Matrix.OrderedSVD.rectDiag_apply, hcast1]
  let P : Matrix.unitaryGroup (Fin 2) ℝ :=
    ⟨(Equiv.swap (0 : Fin 2) 1).permMatrix ℝ, permMatrix_mem_unitaryGroup_real _⟩
  have hnuc : Matrix.OrderedSVD.nuclearNorm (binaryMatrixReal ξ) = 2 := by
    have h1 : Matrix.OrderedSVD.nuclearNorm (binaryMatrixReal ξ) =
        Matrix.OrderedSVD.nuclearNorm (Matrix.OrderedSVD.rectDiag 2 2 (fun _ ↦ (1 : ℝ))) := by
      conv_lhs => rw [hEq]
      exact Matrix.OrderedSVD.nuclearNorm_unitary_mul_mul_unitary _ P 1
    rw [h1, Matrix.OrderedSVD.nuclearNorm_def]
    have hsing : ∀ k : Fin (min 2 2),
        Matrix.OrderedSVD.singVal (Matrix.OrderedSVD.rectDiag 2 2 (fun _ ↦ (1 : ℝ))) k = 1 :=
      Matrix.OrderedSVD.singVal_rectDiag 2 2 _ (fun _ ↦ zero_le_one) (fun _ _ _ ↦ le_rfl)
    simp_rw [hsing]
    norm_num
  exact ⟨hsym, hnuc, nuclearNorm_binaryMatrixReal_le ξ⟩

end NonDegenerateWitnesses

end Papers.arxiv_2510_13761
