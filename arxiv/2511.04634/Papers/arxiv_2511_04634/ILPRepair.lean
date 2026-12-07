module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koki Okada, Kenta Kasai, "Random
   Construction of Quantum LDPC Codes", arXiv:2511.04634 (v2), https://arxiv.org/abs/2511.04634.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04634.CrossSwap
public import Papers.arxiv_2511_04634.Localization

import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Integer Linear Program Local Repair Formulation and Soundness

Formalizes Sections II-E and II-F of Okada and Kasai,
*Random Construction of Quantum LDPC Codes* (`arXiv:2511.04634v2`).

## Main declarations

* `Papers.arxiv_2511_04634.IsBinaryVec`,
  `Papers.arxiv_2511_04634.parity_mod_two_iff_exists_nat_slack`: binary `{0, 1}` vector
  predicate and exact equivalence between `A *ᵥ x ≡ b (mod 2)` and nonnegative integer slack
  `A *ᵥ x - 2s = b`.
* `Papers.arxiv_2511_04634.ilpParityMatrix`, `Papers.arxiv_2511_04634.ilpParityRhs`,
  `Papers.arxiv_2511_04634.IsLocalRepairILPFeasible`: constraint matrix `A_big`, target vector
  `b_big`, and feasibility predicate for the local repair ILP.
* `Papers.arxiv_2511_04634.ilpVecToSubmatrix`, `Papers.arxiv_2511_04634.ilpVecToDelta`,
  `Papers.arxiv_2511_04634.isLocalRepairILPFeasible_iff_repair`: soundness and completeness of
  the ILP with respect to restoring `IsCSSPair` while preserving all row and column weights.
* `Papers.arxiv_2511_04634.repairedCSSCode`,
  `Papers.arxiv_2511_04634.repairedCSSCode_preserves_weights`,
  `Papers.arxiv_2511_04634.sum_ilpVec_eq_hammingDist`,
  `Papers.arxiv_2511_04634.exists_min_flip_repair_of_feasible`,
  `Papers.arxiv_2511_04634.cssCodeSwapRoles_isCSSPair`,
  `Papers.arxiv_2511_04634.crossSwap_and_repair_step`,
  `Papers.arxiv_2511_04634.alternatingCrossSwapRepair_step`: repaired `TauCeti.CSSCode`,
  flip-count objective equivalence, minimum-flip optimal solution existence, zero-violation
  feasibility, and multi-iteration role-exchange algorithm soundness.

## Source correspondence

* `main.tex` (`arXiv:2511.04634v2`), Sections II-E and II-F:
  `IsBinaryVec`, `parity_mod_two_iff_exists_nat_slack`, `ilpParityMatrix`, `ilpParityRhs`,
  `IsLocalRepairILPFeasible`, `isLocalRepairILPFeasible_iff_repair`, `repairedCSSCode`,
  `sum_ilpVec_eq_hammingDist`, `exists_min_flip_repair_of_feasible`,
  `isLocalRepairILPFeasible_zero_of_isCSSPair`, `cssCodeSwapRoles_isCSSPair`,
  `crossSwap_and_repair_step`, `alternatingCrossSwapRepair_step`.

## Formalization Notes

None in Sections II-E and II-F.
-/

public section

namespace Papers.arxiv_2511_04634

open Finset Matrix TauCeti

/-! ### Integer Linear Program Formulation and Soundness (Sections II-E, II-F) -/

section ILPRepair

variable {rX rZ ι : Type*}

/-- Predicate asserting that every entry of `x : α → ℤ` lies in `{0, 1}`. -/
def IsBinaryVec {α : Type*} (x : α → ℤ) : Prop :=
  ∀ p, x p = 0 ∨ x p = 1

theorem isBinaryVec_def {α : Type*} (x : α → ℤ) :
    IsBinaryVec x = ∀ p, x p = 0 ∨ x p = 1 := by
  rfl

@[simp, grind =]
theorem isBinaryVec_iff {α : Type*} {x : α → ℤ} :
    IsBinaryVec x ↔ ∀ p, x p = 0 ∨ x p = 1 := by
  rfl

theorem IsBinaryVec.nonneg {α : Type*} {x : α → ℤ} (hx : IsBinaryVec x) (p : α) : 0 ≤ x p := by
  rcases hx p with h | h <;> simp [h]

theorem IsBinaryVec.cast_zmod_val {α : Type*} {x : α → ℤ} (hx : IsBinaryVec x) (p : α) :
    (((x p : ZMod 2).val : ℤ)) = x p := by
  rcases hx p with h | h
  · simp [h]
  · rw [h]
    decide

/-- Exact equivalence between a modulo-`2` linear congruence `A *ᵥ x ≡ b (mod 2)` and the
existence of a nonnegative integer slack vector `s : α → ℕ` solving `A *ᵥ x - 2s = b` over `ℤ`,
assuming `A` and `x` are nonnegative and `b` takes values in `{0, 1}`. -/
theorem parity_mod_two_iff_exists_nat_slack {α β : Type*} [Fintype β]
    (A : Matrix α β ℤ) (b : α → ℤ) (x : β → ℤ)
    (hA : ∀ r c, 0 ≤ A r c) (hb : ∀ r, b r = 0 ∨ b r = 1) (hx : ∀ c, 0 ≤ x c) :
    (∀ r, ((A *ᵥ x) r : ZMod 2) = (b r : ZMod 2)) ↔
      ∃ s : α → ℕ, ∀ r, (A *ᵥ x) r - 2 * (s r : ℤ) = b r := by
  constructor
  · intro hmod
    have hex : ∀ r : α, ∃ s : ℕ, (A *ᵥ x) r - 2 * (s : ℤ) = b r := by
      intro r
      have hnonneg : 0 ≤ (A *ᵥ x) r := by
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (hA r c) (hx c)
      have hdiff_mod : (((A *ᵥ x) r - b r : ℤ) : ZMod 2) = 0 := by
        push_cast
        rw [hmod r, sub_self]
      have hdvd : (2 : ℤ) ∣ (A *ᵥ x) r - b r :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ((A *ᵥ x) r - b r) 2).mp hdiff_mod
      rcases hdvd with ⟨q, hq⟩
      have hqnonneg : 0 ≤ q := by
        rcases hb r with hbr | hbr <;> omega
      exact ⟨q.toNat, by omega⟩
    exact Classical.axiomOfChoice hex
  · rintro ⟨s, hs⟩ r
    have heq : (A *ᵥ x) r = b r + 2 * (s r : ℤ) := by
      linarith [hs r]
    have hcast := congrArg (Int.cast : ℤ → ZMod 2) heq
    push_cast at hcast
    have htwo : (2 : ZMod 2) = 0 := by decide
    rw [hcast, htwo, zero_mul, add_zero]

/-- Binary `{0,1}` constraint matrix `A_big` of size `(K × I) × (I × J)` representing the
localized `GF(2)` system `(HX')_{K,J} (Δ_{I,J})ᵀ`. -/
def ilpParityMatrix [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) :
    Matrix (affectedChecks HX' HZ × violatedRows HX' HZ)
      (violatedRows HX' HZ × affectedCols HX' HZ) ℤ :=
  Matrix.of fun ki ij ↦ if ki.2 = ij.1 then ((HX' ki.1.1 ij.2.1).val : ℤ) else 0

theorem ilpParityMatrix_def [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) :
    ilpParityMatrix HX' HZ = Matrix.of fun ki ij ↦
      if ki.2 = ij.1 then ((HX' ki.1.1 ij.2.1).val : ℤ) else 0 := by
  rfl

@[simp] theorem ilpParityMatrix_apply [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (ki : affectedChecks HX' HZ × violatedRows HX' HZ)
    (ij : violatedRows HX' HZ × affectedCols HX' HZ) :
    ilpParityMatrix HX' HZ ki ij =
      if ki.2 = ij.1 then ((HX' ki.1.1 ij.2.1).val : ℤ) else 0 := by
  rfl

theorem ilpParityMatrix_nonneg [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) (ki ij) :
    0 ≤ ilpParityMatrix HX' HZ ki ij := by
  rw [ilpParityMatrix_apply]
  split_ifs <;> positivity

/-- Binary `{0,1}` target vector `b_big = vec((HX' * HZᵀ)_{K,I})` in `ℤ`. -/
def ilpParityRhs [Fintype rX] [Fintype ι] [Fintype rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) :
    affectedChecks HX' HZ × violatedRows HX' HZ → ℤ :=
  fun ki ↦ (((HX' * HZᵀ) ki.1.1 ki.2.1).val : ℤ)

theorem ilpParityRhs_def [Fintype rX] [Fintype ι] [Fintype rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) :
    ilpParityRhs HX' HZ = fun ki ↦ (((HX' * HZᵀ) ki.1.1 ki.2.1).val : ℤ) := by
  rfl

@[simp] theorem ilpParityRhs_apply [Fintype rX] [Fintype ι] [Fintype rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (ki : affectedChecks HX' HZ × violatedRows HX' HZ) :
    ilpParityRhs HX' HZ ki = (((HX' * HZᵀ) ki.1.1 ki.2.1).val : ℤ) := by
  rfl

theorem ilpParityRhs_binary [Fintype rX] [Fintype ι] [Fintype rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) (ki) :
    ilpParityRhs HX' HZ ki = 0 ∨ ilpParityRhs HX' HZ ki = 1 := by
  rw [ilpParityRhs_apply]
  have hv : ∀ z : ZMod 2, (z.val : ℤ) = 0 ∨ (z.val : ℤ) = 1 := by
    intro z
    fin_cases z <;> decide
  exact hv ((HX' * HZᵀ) ki.1.1 ki.2.1)

/-- Feasibility predicate for the local repair ILP of Section II-E: `x ∈ {0, 1}^v`, nonnegative
slack `s : K × I → ℕ` solving `A_big *ᵥ x - 2s = b_big`, and row/column signed-balance
constraints on `I` and `J`. -/
def IsLocalRepairILPFeasible [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (x : violatedRows HX' HZ × affectedCols HX' HZ → ℤ)
    (s : affectedChecks HX' HZ × violatedRows HX' HZ → ℕ) : Prop :=
  IsBinaryVec x ∧
    (∀ r, (ilpParityMatrix HX' HZ *ᵥ x) r - 2 * (s r : ℤ) = ilpParityRhs HX' HZ r) ∧
    (∀ i : violatedRows HX' HZ,
      ∑ j : affectedCols HX' HZ, x (i, j) * (1 - 2 * ((HZ i.1 j.1).val : ℤ)) = 0) ∧
    (∀ j : affectedCols HX' HZ,
      ∑ i : violatedRows HX' HZ, x (i, j) * (1 - 2 * ((HZ i.1 j.1).val : ℤ)) = 0)

theorem isLocalRepairILPFeasible_def [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (x : violatedRows HX' HZ × affectedCols HX' HZ → ℤ)
    (s : affectedChecks HX' HZ × violatedRows HX' HZ → ℕ) :
    IsLocalRepairILPFeasible HX' HZ x s =
      (IsBinaryVec x ∧
        (∀ r, (ilpParityMatrix HX' HZ *ᵥ x) r - 2 * (s r : ℤ) = ilpParityRhs HX' HZ r) ∧
        (∀ i : violatedRows HX' HZ,
          ∑ j : affectedCols HX' HZ, x (i, j) * (1 - 2 * ((HZ i.1 j.1).val : ℤ)) = 0) ∧
        (∀ j : affectedCols HX' HZ,
          ∑ i : violatedRows HX' HZ, x (i, j) * (1 - 2 * ((HZ i.1 j.1).val : ℤ)) = 0)) := by
  rfl

/-- Submatrix `Δ_IJ : Matrix I J (ZMod 2)` decoded from an ILP decision vector `x`. -/
def ilpVecToSubmatrix [Fintype rX] [Fintype ι] [Fintype rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (x : violatedRows HX' HZ × affectedCols HX' HZ → ℤ) :
    Matrix (violatedRows HX' HZ) (affectedCols HX' HZ) (ZMod 2) :=
  Matrix.of fun i j ↦ (x (i, j) : ZMod 2)

theorem ilpVecToSubmatrix_def [Fintype rX] [Fintype ι] [Fintype rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (x : violatedRows HX' HZ × affectedCols HX' HZ → ℤ) :
    ilpVecToSubmatrix HX' HZ x = Matrix.of fun i j ↦ (x (i, j) : ZMod 2) := by
  rfl

@[simp] theorem ilpVecToSubmatrix_apply [Fintype rX] [Fintype ι] [Fintype rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (x : violatedRows HX' HZ × affectedCols HX' HZ → ℤ)
    (i : violatedRows HX' HZ) (j : affectedCols HX' HZ) :
    ilpVecToSubmatrix HX' HZ x i j = (x (i, j) : ZMod 2) := by
  rfl

/-- Full `rZ × ι` binary repair matrix `Δ` zero-extended from an ILP decision vector `x`. -/
def ilpVecToDelta [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rZ] [DecidableEq ι]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (x : violatedRows HX' HZ × affectedCols HX' HZ → ℤ) : Matrix rZ ι (ZMod 2) :=
  extendSubmatrix (ilpVecToSubmatrix HX' HZ x)

theorem ilpVecToDelta_def [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rZ] [DecidableEq ι]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (x : violatedRows HX' HZ × affectedCols HX' HZ → ℤ) :
    ilpVecToDelta HX' HZ x = extendSubmatrix (ilpVecToSubmatrix HX' HZ x) := by
  rfl

theorem supportedOn_ilpVecToDelta [Fintype rX] [Fintype ι] [Fintype rZ]
    [DecidableEq rZ] [DecidableEq ι]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (x : violatedRows HX' HZ × affectedCols HX' HZ → ℤ) :
    SupportedOn (ilpVecToDelta HX' HZ x) (violatedRows HX' HZ) (affectedCols HX' HZ) :=
  supportedOn_extendSubmatrix (ilpVecToSubmatrix HX' HZ x)

private theorem ilpParityMatrix_mulVec_cast [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (x : violatedRows HX' HZ × affectedCols HX' HZ → ℤ)
    (k : affectedChecks HX' HZ) (i : violatedRows HX' HZ) :
    ((ilpParityMatrix HX' HZ *ᵥ x) (k, i) : ZMod 2) =
      ((HX'.submatrix (Subtype.val : affectedChecks HX' HZ → rX)
          (Subtype.val : affectedCols HX' HZ → ι)) *
        (ilpVecToSubmatrix HX' HZ x)ᵀ) k i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hrow : ∀ i' : violatedRows HX' HZ,
      (∑ j : affectedCols HX' HZ, ilpParityMatrix HX' HZ (k, i) (i', j) * x (i', j)) =
        if i = i' then ∑ j : affectedCols HX' HZ, ((HX' k.1 j.1).val : ℤ) * x (i, j) else 0 := by
    intro i'
    by_cases heq : i = i'
    · subst heq
      simp [ilpParityMatrix]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [ilpParityMatrix, heq]
  simp_rw [hrow, Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]
  rw [Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.submatrix_apply, Matrix.transpose_apply, ilpVecToSubmatrix_apply, ZMod.natCast_val,
    ZMod.cast_id']
  rfl

private theorem rowSignedBalance_ilpVecToDelta [Fintype rX] [Fintype ι] [Fintype rZ]
    [DecidableEq rZ] [DecidableEq ι]
    {HX' : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)}
    {x : violatedRows HX' HZ × affectedCols HX' HZ → ℤ} (hx : IsBinaryVec x)
    (i : violatedRows HX' HZ) :
    rowSignedBalance HZ (ilpVecToDelta HX' HZ x) (affectedCols HX' HZ) i.1 =
      ∑ j : affectedCols HX' HZ, x (i, j) * (1 - 2 * ((HZ i.1 j.1).val : ℤ)) := by
  rw [rowSignedBalance_def, ← Finset.sum_coe_sort (affectedCols HX' HZ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [signedBalanceTerm_def, ilpVecToDelta_def, extendSubmatrix_apply_mem _ i.2 j.2,
    ilpVecToSubmatrix_apply, hx.cast_zmod_val]

private theorem colSignedBalance_ilpVecToDelta [Fintype rX] [Fintype ι] [Fintype rZ]
    [DecidableEq rZ] [DecidableEq ι]
    {HX' : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)}
    {x : violatedRows HX' HZ × affectedCols HX' HZ → ℤ} (hx : IsBinaryVec x)
    (j : affectedCols HX' HZ) :
    colSignedBalance HZ (ilpVecToDelta HX' HZ x) (violatedRows HX' HZ) j.1 =
      ∑ i : violatedRows HX' HZ, x (i, j) * (1 - 2 * ((HZ i.1 j.1).val : ℤ)) := by
  rw [colSignedBalance_def, ← Finset.sum_coe_sort (violatedRows HX' HZ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [signedBalanceTerm_def, ilpVecToDelta_def, extendSubmatrix_apply_mem _ i.2 j.2,
    ilpVecToSubmatrix_apply, hx.cast_zmod_val]

/-- **ILP Soundness and Completeness Theorem (Section II-E)**: For any binary decision vector
`x ∈ {0, 1}^v`, existence of a slack vector `s` making `(x, s)` feasible for the local repair
ILP is equivalent to `HZ' = HZ + ilpVecToDelta HX' HZ x` restoring CSS orthogonality with `HX'`
while preserving every row weight and every column weight of `HZ`. -/
theorem isLocalRepairILPFeasible_iff_repair [Fintype rX] [Fintype ι] [Fintype rZ]
    [DecidableEq rZ] [DecidableEq ι]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    {x : violatedRows HX' HZ × affectedCols HX' HZ → ℤ} (hx : IsBinaryVec x) :
    (∃ s, IsLocalRepairILPFeasible HX' HZ x s) ↔
      IsCSSPair HX' (HZ + ilpVecToDelta HX' HZ x) ∧
        (∀ i : rZ, hammingNorm ((HZ + ilpVecToDelta HX' HZ x).row i) =
          hammingNorm (HZ.row i)) ∧
        (∀ j : ι, hammingNorm ((HZ + ilpVecToDelta HX' HZ x).col j) =
          hammingNorm (HZ.col j)) := by
  have hmod_iff :
      (∃ s : affectedChecks HX' HZ × violatedRows HX' HZ → ℕ,
        ∀ r, (ilpParityMatrix HX' HZ *ᵥ x) r - 2 * (s r : ℤ) = ilpParityRhs HX' HZ r) ↔
        IsCSSPair HX' (HZ + ilpVecToDelta HX' HZ x) := by
    rw [← parity_mod_two_iff_exists_nat_slack (ilpParityMatrix HX' HZ) (ilpParityRhs HX' HZ) x
      (ilpParityMatrix_nonneg HX' HZ) (ilpParityRhs_binary HX' HZ) hx.nonneg,
      ilpVecToDelta_def, isCSSPair_add_extendSubmatrix_iff]
    constructor
    · intro h
      ext k i
      have hk := h (k, i)
      rw [ilpParityMatrix_mulVec_cast, ilpParityRhs_apply] at hk
      simpa [Matrix.submatrix_apply, ZMod.natCast_val, ZMod.cast_id'] using hk
    · intro h ⟨k, i⟩
      have hk := congrArg (fun M ↦ M k i) h
      rw [ilpParityMatrix_mulVec_cast, ilpParityRhs_apply]
      simpa [Matrix.submatrix_apply, ZMod.natCast_val, ZMod.cast_id'] using hk
  have hrow_iff :
      (∀ i : violatedRows HX' HZ,
        ∑ j : affectedCols HX' HZ, x (i, j) * (1 - 2 * ((HZ i.1 j.1).val : ℤ)) = 0) ↔
      ∀ i : rZ, hammingNorm ((HZ + ilpVecToDelta HX' HZ x).row i) = hammingNorm (HZ.row i) := by
    rw [hammingNorm_row_add_iff_rowSignedBalance (supportedOn_ilpVecToDelta HX' HZ x)]
    constructor
    · intro h i hi
      rw [rowSignedBalance_ilpVecToDelta hx ⟨i, hi⟩]
      exact h ⟨i, hi⟩
    · intro h ⟨i, hi⟩
      rw [← rowSignedBalance_ilpVecToDelta hx ⟨i, hi⟩]
      exact h i hi
  have hcol_iff :
      (∀ j : affectedCols HX' HZ,
        ∑ i : violatedRows HX' HZ, x (i, j) * (1 - 2 * ((HZ i.1 j.1).val : ℤ)) = 0) ↔
      ∀ j : ι, hammingNorm ((HZ + ilpVecToDelta HX' HZ x).col j) = hammingNorm (HZ.col j) := by
    rw [hammingNorm_col_add_iff_colSignedBalance (supportedOn_ilpVecToDelta HX' HZ x)]
    constructor
    · intro h j hj
      rw [colSignedBalance_ilpVecToDelta hx ⟨j, hj⟩]
      exact h ⟨j, hj⟩
    · intro h ⟨j, hj⟩
      rw [← colSignedBalance_ilpVecToDelta hx ⟨j, hj⟩]
      exact h j hj
  constructor
  · rintro ⟨s, _, hs, hr, hc⟩
    exact ⟨hmod_iff.mp ⟨s, hs⟩, hrow_iff.mp hr, hcol_iff.mp hc⟩
  · rintro ⟨hcss, hrow, hcol⟩
    rcases hmod_iff.mpr hcss with ⟨s, hs⟩
    exact ⟨s, hx, hs, hrow_iff.mpr hrow, hcol_iff.mpr hcol⟩

/-- Any feasible solution `(x, s)` of the local repair ILP yields a valid `TauCeti.CSSCode` whose
Z-parity-check matrix `HZ + ilpVecToDelta HX' HZ x` preserves all row and column weights of `HZ`. -/
def repairedCSSCode [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rZ] [DecidableEq ι]
    {HX' : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)}
    {x : violatedRows HX' HZ × affectedCols HX' HZ → ℤ}
    {s : affectedChecks HX' HZ × violatedRows HX' HZ → ℕ}
    (hfeas : IsLocalRepairILPFeasible HX' HZ x s) :
    TauCeti.CSSCode (ZMod 2) ι rX rZ where
  checkX := HX'
  checkZ := HZ + ilpVecToDelta HX' HZ x
  comm := (isLocalRepairILPFeasible_iff_repair HX' HZ hfeas.1).mp ⟨s, hfeas⟩ |>.1

@[simp] theorem repairedCSSCode_checkX [Fintype rX] [Fintype ι] [Fintype rZ]
    [DecidableEq rZ] [DecidableEq ι]
    {HX' : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)}
    {x : violatedRows HX' HZ × affectedCols HX' HZ → ℤ}
    {s : affectedChecks HX' HZ × violatedRows HX' HZ → ℕ}
    (hfeas : IsLocalRepairILPFeasible HX' HZ x s) :
    (repairedCSSCode hfeas).checkX = HX' := by
  rfl

@[simp] theorem repairedCSSCode_checkZ [Fintype rX] [Fintype ι] [Fintype rZ]
    [DecidableEq rZ] [DecidableEq ι]
    {HX' : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)}
    {x : violatedRows HX' HZ × affectedCols HX' HZ → ℤ}
    {s : affectedChecks HX' HZ × violatedRows HX' HZ → ℕ}
    (hfeas : IsLocalRepairILPFeasible HX' HZ x s) :
    (repairedCSSCode hfeas).checkZ = HZ + ilpVecToDelta HX' HZ x := by
  rfl

/-- `repairedCSSCode hfeas` preserves every row and column Hamming weight of `HZ`. -/
theorem repairedCSSCode_preserves_weights [Fintype rX] [Fintype ι] [Fintype rZ]
    [DecidableEq rZ] [DecidableEq ι]
    {HX' : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)}
    {x : violatedRows HX' HZ × affectedCols HX' HZ → ℤ}
    {s : affectedChecks HX' HZ × violatedRows HX' HZ → ℕ}
    (hfeas : IsLocalRepairILPFeasible HX' HZ x s) :
    (∀ i : rZ, hammingNorm ((repairedCSSCode hfeas).checkZ.row i) = hammingNorm (HZ.row i)) ∧
      (∀ j : ι, hammingNorm ((repairedCSSCode hfeas).checkZ.col j) = hammingNorm (HZ.col j)) :=
  let h := (isLocalRepairILPFeasible_iff_repair HX' HZ hfeas.1).mp ⟨s, hfeas⟩
  ⟨h.2.1, h.2.2⟩

/-- For any binary decision vector `x ∈ {0, 1}^v`, the ILP objective `∑ p, x p` equals the total
number of flipped entries (`hammingDist`) between `HZ` and `HZ + ilpVecToDelta HX' HZ x`. -/
theorem sum_ilpVec_eq_hammingDist [Fintype rX] [Fintype ι] [Fintype rZ]
    [DecidableEq rZ] [DecidableEq ι]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    {x : violatedRows HX' HZ × affectedCols HX' HZ → ℤ} (hx : IsBinaryVec x) :
    ∑ p : violatedRows HX' HZ × affectedCols HX' HZ, x p =
      (hammingDist (fun q : rZ × ι ↦ HZ q.1 q.2)
        (fun q : rZ × ι ↦ (HZ + ilpVecToDelta HX' HZ x) q.1 q.2) : ℤ) := by
  classical
  have hnorm : hammingDist (fun q : rZ × ι ↦ HZ q.1 q.2)
      (fun q : rZ × ι ↦ (HZ + ilpVecToDelta HX' HZ x) q.1 q.2) =
      hammingNorm (fun q : rZ × ι ↦ ilpVecToDelta HX' HZ x q.1 q.2) := by
    have hne_iff : ∀ q : rZ × ι,
        HZ q.1 q.2 ≠ (HZ + ilpVecToDelta HX' HZ x) q.1 q.2 ↔
          ilpVecToDelta HX' HZ x q.1 q.2 ≠ 0 := by
      intro ⟨i, j⟩
      simp only [Matrix.add_apply, ne_eq]
      constructor
      · intro hne hzero
        apply hne
        rw [hzero, add_zero]
      · intro hne heq
        apply hne
        have hadd : HZ i j + ilpVecToDelta HX' HZ x i j = HZ i j + 0 := by
          rw [← heq, add_zero]
        exact add_left_cancel hadd
    simp only [hammingDist, hammingNorm, hne_iff]
  rw [hnorm, ← TauCeti.sum_val_eq_hammingNorm]
  push_cast
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hsub₁ : (∑ i : rZ, ∑ j : ι, ((ilpVecToDelta HX' HZ x i j).val : ℤ)) =
      ∑ i : rZ, ∑ j ∈ affectedCols HX' HZ, ((ilpVecToDelta HX' HZ x i j).val : ℤ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [ilpVecToDelta_def, extendSubmatrix_apply_notMem_right _ i hj]
    rfl
  have hsub₂ : (∑ i : rZ, ∑ j ∈ affectedCols HX' HZ,
      ((ilpVecToDelta HX' HZ x i j).val : ℤ)) =
      ∑ i ∈ violatedRows HX' HZ, ∑ j ∈ affectedCols HX' HZ,
        ((ilpVecToDelta HX' HZ x i j).val : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [ilpVecToDelta_def, extendSubmatrix_apply_notMem_left _ hi j]
      rfl
  rw [hsub₁, hsub₂, ← Finset.sum_coe_sort (violatedRows HX' HZ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_coe_sort (affectedCols HX' HZ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ilpVecToDelta_def, extendSubmatrix_apply_mem _ i.2 j.2, ilpVecToSubmatrix_apply,
    hx.cast_zmod_val]

/-- Whenever the local repair ILP is feasible, there exists a feasible solution `(x*, s*)`
minimizing the total number of flipped entries `∑ p, x p`. -/
theorem exists_min_flip_repair_of_feasible [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (hnonempty : ∃ x s, IsLocalRepairILPFeasible HX' HZ x s) :
    ∃ x s, IsLocalRepairILPFeasible HX' HZ x s ∧
      ∀ x' s', IsLocalRepairILPFeasible HX' HZ x' s' →
        ∑ p, x p ≤ ∑ p, x' p := by
  classical
  let e : (violatedRows HX' HZ × affectedCols HX' HZ → Bool) ≃
      {x : violatedRows HX' HZ × affectedCols HX' HZ → ℤ // IsBinaryVec x} :=
    { toFun := fun b ↦ ⟨fun p ↦ if b p then 1 else 0,
        fun p ↦ by cases b p <;> simp⟩
      invFun := fun x p ↦ decide (x.1 p = 1)
      left_inv := fun b ↦ funext fun p ↦ by
        cases hp : b p <;> simp [hp]
      right_inv := fun x ↦ Subtype.ext <| funext fun p ↦ by
        rcases x.2 p with h | h <;> simp [h] }
  let F : Finset (violatedRows HX' HZ × affectedCols HX' HZ → Bool) :=
    Finset.univ.filter fun b ↦ ∃ s, IsLocalRepairILPFeasible HX' HZ (e b).1 s
  have hF : F.Nonempty := by
    rcases hnonempty with ⟨x, s, hfeas⟩
    refine ⟨e.symm ⟨x, hfeas.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, ?_⟩⟩
    simpa [e.apply_symm_apply ⟨x, hfeas.1⟩] using hfeas
  rcases Finset.exists_min_image F (fun b ↦ ∑ p, (e b).1 p) hF with ⟨b₀, hb₀, hmin⟩
  rcases (Finset.mem_filter.mp hb₀).2 with ⟨s₀, hs₀⟩
  refine ⟨(e b₀).1, s₀, hs₀, fun x' s' hfeas' ↦ ?_⟩
  let b' := e.symm ⟨x', hfeas'.1⟩
  have hb' : b' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s', by
    simpa [b', e.apply_symm_apply ⟨x', hfeas'.1⟩] using hfeas'⟩
  simpa [b', e.apply_symm_apply ⟨x', hfeas'.1⟩] using hmin b' hb'

/-- Repaired `TauCeti.CSSCode` preserves the full row and column weight distributions of
`HZ`. -/
theorem repairedCSSCode_preserves_weightDist [Fintype rX] [Fintype ι] [Fintype rZ]
    [DecidableEq rZ] [DecidableEq ι]
    {HX' : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)}
    {x : violatedRows HX' HZ × affectedCols HX' HZ → ℤ}
    {s : affectedChecks HX' HZ × violatedRows HX' HZ → ℕ}
    (hfeas : IsLocalRepairILPFeasible HX' HZ x s) (w : ℕ) :
    (Finset.univ.filter fun i : rZ ↦ hammingNorm ((repairedCSSCode hfeas).checkZ.row i) = w).card =
      (Finset.univ.filter fun i : rZ ↦ hammingNorm (HZ.row i) = w).card ∧
    (Finset.univ.filter fun j : ι ↦ hammingNorm ((repairedCSSCode hfeas).checkZ.col j) = w).card =
      (Finset.univ.filter fun j : ι ↦ hammingNorm (HZ.col j) = w).card := by
  have hw := repairedCSSCode_preserves_weights hfeas
  refine ⟨?_, ?_⟩
  · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw.1 i]
  · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw.2 j]

/-- Zero-violation case of Step 2: if `(HX', HZ)` already satisfies CSS orthogonality, then
`I = ∅` and the zero repair `(0, 0)` is feasible for the local repair ILP with `Δ = 0`. -/
theorem isLocalRepairILPFeasible_zero_of_isCSSPair [Fintype rX] [Fintype ι] [Fintype rZ]
    [DecidableEq rZ] [DecidableEq ι]
    {HX' : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)}
    (hcss : IsCSSPair HX' HZ) :
    IsLocalRepairILPFeasible HX' HZ 0 0 ∧ ilpVecToDelta HX' HZ 0 = 0 := by
  have hI : violatedRows HX' HZ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rcases mem_violatedRows.mp hi with ⟨k, hne⟩
    have hz : (HX' * HZᵀ) k i = 0 := by rw [(isCSSPair_def HX' HZ).mp hcss]; rfl
    exact hne hz
  have hbin : IsBinaryVec (0 : violatedRows HX' HZ × affectedCols HX' HZ → ℤ) := fun _ ↦
    Or.inl rfl
  have hΔ : ilpVecToDelta HX' HZ 0 = 0 := by
    ext i j
    have hi : i ∉ violatedRows HX' HZ := by rw [hI]; exact Finset.notMem_empty i
    rw [ilpVecToDelta_def, extendSubmatrix_apply_notMem_left _ hi j, Matrix.zero_apply]
  have hfeas : IsLocalRepairILPFeasible HX' HZ 0 0 := by
    refine ⟨hbin, fun ⟨k, i⟩ ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · exact absurd (by simpa [hI] using i.2) (Finset.notMem_empty i.1)
    · exact absurd (by simpa [hI] using i.2) (Finset.notMem_empty i.1)
    · simp
  exact ⟨hfeas, hΔ⟩

/-- Step 6 of the repair algorithm: exchanging the roles of `HX'` and `HZ'` via
`TauCeti.CSSCode.dual` preserves CSS orthogonality. -/
theorem cssCodeSwapRoles_isCSSPair [Fintype ι] [Fintype rX] [Fintype rZ]
    (Q : TauCeti.CSSCode (ZMod 2) ι rX rZ) :
    IsCSSPair Q.dual.checkX Q.dual.checkZ :=
  Q.dual.comm

/-- Single iteration of the local modification and repair algorithm (Steps 2–6): given CSS pair
`Q`, a `2 × 2` cross swap on `Q.checkX`, and a feasible ILP repair `(x, s)` on `Q.checkZ`, the
repaired code `Q' = repairedCSSCode hfeas` satisfies CSS orthogonality, preserves every row and
column Hamming weight of both matrices, and yields a valid role-exchanged `Q'.dual` for the next
iteration. -/
theorem crossSwap_and_repair_step [Fintype ι] [Fintype rX] [Fintype rZ]
    [DecidableEq rX] [DecidableEq rZ] [DecidableEq ι]
    (Q : TauCeti.CSSCode (ZMod 2) ι rX rZ)
    {i₁ i₂ : rX} {j₁ j₂ : ι} (hsite : IsCrossSwapSite Q.checkX i₁ i₂ j₁ j₂)
    {x : violatedRows (crossSwap Q.checkX i₁ i₂ j₁ j₂) Q.checkZ ×
      affectedCols (crossSwap Q.checkX i₁ i₂ j₁ j₂) Q.checkZ → ℤ}
    {s : affectedChecks (crossSwap Q.checkX i₁ i₂ j₁ j₂) Q.checkZ ×
      violatedRows (crossSwap Q.checkX i₁ i₂ j₁ j₂) Q.checkZ → ℕ}
    (hfeas : IsLocalRepairILPFeasible (crossSwap Q.checkX i₁ i₂ j₁ j₂) Q.checkZ x s) :
    let Q' := repairedCSSCode hfeas
    IsCSSPair Q'.checkX Q'.checkZ ∧
      IsCSSPair Q'.dual.checkX Q'.dual.checkZ ∧
      (∀ i : rX, hammingNorm (Q'.checkX.row i) = hammingNorm (Q.checkX.row i)) ∧
      (∀ j : ι, hammingNorm (Q'.checkX.col j) = hammingNorm (Q.checkX.col j)) ∧
      (∀ i : rZ, hammingNorm (Q'.checkZ.row i) = hammingNorm (Q.checkZ.row i)) ∧
      (∀ j : ι, hammingNorm (Q'.checkZ.col j) = hammingNorm (Q.checkZ.col j)) := by
  dsimp only
  have hZ := repairedCSSCode_preserves_weights hfeas
  refine ⟨(repairedCSSCode hfeas).isCSSPair, (repairedCSSCode hfeas).dual.isCSSPair,
    fun i ↦ hammingNorm_row_crossSwap hsite i, fun j ↦ hammingNorm_col_crossSwap hsite j,
    hZ.1, hZ.2⟩

/-- Two-step role-alternating iteration (modifying `checkX` and repairing `checkZ`, then exchanging
roles via `dual` to modify `checkZ'` and repair `checkX'`): restores CSS orthogonality and
preserves every row and column Hamming weight of both `Q.checkX` and `Q.checkZ`. -/
theorem alternatingCrossSwapRepair_step [Fintype ι] [Fintype rX] [Fintype rZ]
    [DecidableEq rX] [DecidableEq rZ] [DecidableEq ι]
    (Q : TauCeti.CSSCode (ZMod 2) ι rX rZ)
    {i₁ i₂ : rX} {j₁ j₂ : ι} (hsite₁ : IsCrossSwapSite Q.checkX i₁ i₂ j₁ j₂)
    {x₁ : violatedRows (crossSwap Q.checkX i₁ i₂ j₁ j₂) Q.checkZ ×
      affectedCols (crossSwap Q.checkX i₁ i₂ j₁ j₂) Q.checkZ → ℤ}
    {s₁ : affectedChecks (crossSwap Q.checkX i₁ i₂ j₁ j₂) Q.checkZ ×
      violatedRows (crossSwap Q.checkX i₁ i₂ j₁ j₂) Q.checkZ → ℕ}
    (hfeas₁ : IsLocalRepairILPFeasible (crossSwap Q.checkX i₁ i₂ j₁ j₂) Q.checkZ x₁ s₁)
    {k₁ k₂ : rZ} {l₁ l₂ : ι}
    (hsite₂ : IsCrossSwapSite (repairedCSSCode hfeas₁).dual.checkX k₁ k₂ l₁ l₂)
    {x₂ : violatedRows (crossSwap (repairedCSSCode hfeas₁).dual.checkX k₁ k₂ l₁ l₂)
        (repairedCSSCode hfeas₁).dual.checkZ ×
      affectedCols (crossSwap (repairedCSSCode hfeas₁).dual.checkX k₁ k₂ l₁ l₂)
        (repairedCSSCode hfeas₁).dual.checkZ → ℤ}
    {s₂ : affectedChecks (crossSwap (repairedCSSCode hfeas₁).dual.checkX k₁ k₂ l₁ l₂)
        (repairedCSSCode hfeas₁).dual.checkZ ×
      violatedRows (crossSwap (repairedCSSCode hfeas₁).dual.checkX k₁ k₂ l₁ l₂)
        (repairedCSSCode hfeas₁).dual.checkZ → ℕ}
    (hfeas₂ : IsLocalRepairILPFeasible
      (crossSwap (repairedCSSCode hfeas₁).dual.checkX k₁ k₂ l₁ l₂)
      (repairedCSSCode hfeas₁).dual.checkZ x₂ s₂) :
    let Q'' := (repairedCSSCode hfeas₂).dual
    IsCSSPair Q''.checkX Q''.checkZ ∧
      (∀ i : rX, hammingNorm (Q''.checkX.row i) = hammingNorm (Q.checkX.row i)) ∧
      (∀ j : ι, hammingNorm (Q''.checkX.col j) = hammingNorm (Q.checkX.col j)) ∧
      (∀ i : rZ, hammingNorm (Q''.checkZ.row i) = hammingNorm (Q.checkZ.row i)) ∧
      (∀ j : ι, hammingNorm (Q''.checkZ.col j) = hammingNorm (Q.checkZ.col j)) := by
  dsimp only
  have h₁ := crossSwap_and_repair_step Q hsite₁ hfeas₁
  have h₂ := crossSwap_and_repair_step (repairedCSSCode hfeas₁).dual hsite₂ hfeas₂
  refine ⟨(repairedCSSCode hfeas₂).dual.isCSSPair,
    fun i ↦ (h₂.2.2.2.2.1 i).trans (h₁.2.2.1 i),
    fun j ↦ (h₂.2.2.2.2.2 j).trans (h₁.2.2.2.1 j),
    fun i ↦ (h₂.2.2.1 i).trans (h₁.2.2.2.2.1 i),
    fun j ↦ (h₂.2.2.2.1 j).trans (h₁.2.2.2.2.2 j)⟩

end ILPRepair

end Papers.arxiv_2511_04634
