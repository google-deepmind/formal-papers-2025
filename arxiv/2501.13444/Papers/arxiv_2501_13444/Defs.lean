module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Komoto, Kenta Kasai, "Explicit
   Construction of Quantum Quasi-Cyclic Low-Density Parity-Check Codes with Column Weight 2 and
   Girth 12", arXiv:2501.13444 (v2), https://arxiv.org/abs/2501.13444v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import PaperLib.InformationTheory.QuantumCode.CSS

/-!
# Definitions and Block-Matrix Constructions for Girth-12 Quantum QC-LDPC Codes

This module defines the permutation mappings, circulant permutation matrices (CPMs), block
quasi-cyclic low-density parity-check (QC-LDPC) parity-check matrices, block-walk composition
operators, classical `(2, L / 2, P)` and `(2, L, P)` QC-LDPC constructions, orthogonal quantum
QC-LDPC matrix pairs, finite-field extension predicates, and spatially coupled QC-LDPC matrix
pairs from Daiki Komoto and Kenta Kasai, *Explicit Construction of Quantum Quasi-Cyclic
Low-Density Parity-Check Codes with Column Weight 2 and Girth 12* (`arXiv:2501.13444v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13444.permMatrixOf`: permutation matrix over `R` on `ZMod P` with entry `1`
  at `(f x, x)`.
* `Papers.arxiv_2501_13444.cpmPerm`, `Papers.arxiv_2501_13444.cpmMatrix`: circulant shift
  mapping `x ↦ x + b` on `ZMod P` and its circulant permutation matrix.
* `Papers.arxiv_2501_13444.qcMatrix`: block parity-check matrix assembled from a `ρ × κ` array
  of permutation mappings on `ZMod P`.
* `Papers.arxiv_2501_13444.BlockStep`, `Papers.arxiv_2501_13444.blockWalkPerm`,
  `Papers.arxiv_2501_13444.IsValidBlockCycle`: block-route steps, composed permutation mapping
  `f*`, and closed non-backtracking block routes.
* `Papers.arxiv_2501_13444.classicalHalfShift`, `Papers.arxiv_2501_13444.classicalRightShift`,
  `Papers.arxiv_2501_13444.classicalHalfArray`, `Papers.arxiv_2501_13444.classicalRightArray`,
  `Papers.arxiv_2501_13444.classicalFullArray`, `Papers.arxiv_2501_13444.classicalHalfMatrix`,
  `Papers.arxiv_2501_13444.classicalRightMatrix`, `Papers.arxiv_2501_13444.classicalFullMatrix`:
  classical column-weight-2 power-of-two QC-LDPC function arrays and binary parity-check matrices.
* `Papers.arxiv_2501_13444.hagiwaraImaiXArray`, `Papers.arxiv_2501_13444.hagiwaraImaiZArray`,
  `Papers.arxiv_2501_13444.quantumXArray`, `Papers.arxiv_2501_13444.quantumZArray`,
  `Papers.arxiv_2501_13444.quantumHX`, `Papers.arxiv_2501_13444.quantumHZ`: general `(J, L, P)`
  and `(2, L, P)` orthogonal QC-LDPC function arrays and binary parity-check matrices.
* `Papers.arxiv_2501_13444.FiniteFieldExtCondition`,
  `Papers.arxiv_2501_13444.HasSameSupport`,
  `Papers.arxiv_2501_13444.IsFiniteFieldExtPair`: finite-field extension condition, support
  equivalence, and non-binary orthogonal extension pairs.
* `Papers.arxiv_2501_13444.scSectionXArray`, `Papers.arxiv_2501_13444.scSectionZArray`,
  `Papers.arxiv_2501_13444.scSectionHX`, `Papers.arxiv_2501_13444.scSectionHZ`,
  `Papers.arxiv_2501_13444.scHX`, `Papers.arxiv_2501_13444.scHZ`,
  `Papers.arxiv_2501_13444.IsAdjacentSection8Cycle`: spatially coupled QC-LDPC section and global
  parity-check matrices and adjacent-section 8-cycle predicate.

## Source correspondence

* `IEEE-conference-template-062824.tex:403-425` (CPM and QC-LDPC Matrices): `cpmPerm`,
  `cpmMatrix`, `qcMatrix`.
* `IEEE-conference-template-062824.tex:700-719`:
  `classicalHalfArray`, `classicalRightArray`, `classicalFullArray`, `classicalHalfMatrix`,
  `classicalRightMatrix`, `classicalFullMatrix`.
* `IEEE-conference-template-062824.tex:892-918`:
  `hagiwaraImaiXArray`, `hagiwaraImaiZArray`, `quantumXArray`, `quantumZArray`, `quantumHX`,
  `quantumHZ`.
* `IEEE-conference-template-062824.tex:1165-1174`:
  `FiniteFieldExtCondition`, `HasSameSupport`, `IsFiniteFieldExtPair`.
* `IEEE-conference-template-062824.tex:1384-1427`:
  `scSectionXArray`, `scSectionZArray`, `scSectionHX`, `scSectionHZ`, `scHX`, `scHZ`.
* `appendix.tex:2-19`: `BlockStep`,
  `blockWalkPerm`, `IsValidBlockCycle`.
* `appendix.tex:40-52`: `classicalHalfArray`,
  `classicalHalfMatrix`.

## Formalization Notes

In `IEEE-conference-template-062824.tex:1404`, the English
prose prints the spatially coupled parity-check dimension as `(n_c + 1) P / 2 × n_c P L`, whereas
stacking `n_c` sections of height `2 P` that overlap by `P` rows produces `(n_c + 1) P` rows (as
used throughout the proof of `\label{thr:SC-H_X-H_Z-equiv}` at `appendix.tex:218`, where
`Q' ∈ M_{(n_c + 1) P}`). Here `scHX` and `scHZ` have row index `Fin (n_c + 1) × ZMod P` of
cardinality `(n_c + 1) * P`. See `README.md#formalization-notes` for full errata notes on
`\label{thr:q_nonbiqc_withgirth_12}`, and the base-`n`
remark (`IEEE-conference-template-062824.tex:1612-1613`).
-/

public section

namespace Papers.arxiv_2501_13444

open Finset Matrix SimpleGraph TauCeti

/-! ### 1. Permutation Mappings, CPMs, and Block QC-LDPC Matrices -/

section PermAndQC

variable {P : ℕ} {ρ κ R : Type*}

/-- The `P × P` permutation matrix over `R` associated with `f : Equiv.Perm (ZMod P)` under the
convention `(F)_{f(x), x} = 1` and `0` elsewhere (`Equiv.Perm.permMatrix R f.symm`). -/
def permMatrixOf (R : Type*) [Zero R] [One R] {P : ℕ} (f : Equiv.Perm (ZMod P)) :
    Matrix (ZMod P) (ZMod P) R :=
  Equiv.Perm.permMatrix R f.symm

theorem permMatrixOf_def (R : Type*) [Zero R] [One R] {P : ℕ} (f : Equiv.Perm (ZMod P)) :
    permMatrixOf R f = Equiv.Perm.permMatrix R f.symm :=
by rfl

@[simp, grind =]
theorem permMatrixOf_apply [Zero R] [One R] (f : Equiv.Perm (ZMod P)) (y x : ZMod P) :
    permMatrixOf R f y x = if y = f x then 1 else 0 := by
  simp only [permMatrixOf, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  exact ite_congr (propext ⟨fun h ↦ by simpa using (congrArg f h.symm).symm,
    fun h ↦ by simpa using (congrArg f.symm h.symm).symm⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Transposing `permMatrixOf R f` yields `permMatrixOf R f.symm`. -/
@[simp]
theorem permMatrixOf_transpose [Zero R] [One R] (f : Equiv.Perm (ZMod P)) :
    (permMatrixOf R f)ᵀ = permMatrixOf R f.symm := by
  ext y x
  simp only [Matrix.transpose_apply, permMatrixOf_apply]
  exact ite_congr (propext ⟨fun h ↦ by simpa using congrArg f.symm h.symm,
    fun h ↦ by simpa using congrArg f h.symm⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Identity permutation yields the identity matrix on `ZMod P`. -/
@[simp]
theorem permMatrixOf_refl [Zero R] [One R] :
    permMatrixOf R (Equiv.refl (ZMod P)) = 1 := by
  ext y x
  simp only [permMatrixOf_apply, Equiv.refl_apply, Matrix.one_apply]
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Multiplying two permutation matrices composes their permutation mappings (`(FG)_{f(g(x)),x}=1`).
-/
theorem permMatrixOf_mul [NonAssocSemiring R] [NeZero P] (f g : Equiv.Perm (ZMod P)) :
    permMatrixOf R f * permMatrixOf R g = permMatrixOf R (g.trans f) := by
  ext y x
  simp only [Matrix.mul_apply, permMatrixOf_apply, Equiv.trans_apply]
  rw [Finset.sum_eq_single (g x)]
  · simp only [↓reduceIte, mul_one]
    exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  · intro z _ hz
    simp [hz]
  · intro hmem
    exact absurd (Finset.mem_univ (g x)) hmem

/-- The circulant permutation mapping `x ↦ x + b` on `ZMod P`. -/
def cpmPerm {P : ℕ} (b : ZMod P) : Equiv.Perm (ZMod P) :=
  Equiv.addRight b

theorem cpmPerm_def {P : ℕ} (b : ZMod P) : cpmPerm b = Equiv.addRight b := by
  rfl

@[simp, grind =]
theorem cpmPerm_apply {P : ℕ} (b x : ZMod P) : cpmPerm b x = x + b := by
  rfl

@[simp, grind =]
theorem cpmPerm_symm {P : ℕ} (b : ZMod P) : (cpmPerm b).symm = cpmPerm (-b) := by
  ext x
  simp [cpmPerm_def]

@[simp]
theorem cpmPerm_zero (P : ℕ) : cpmPerm (0 : ZMod P) = Equiv.refl (ZMod P) := by
  ext x
  simp

@[simp]
theorem cpmPerm_trans {P : ℕ} (a b : ZMod P) :
    (cpmPerm a).trans (cpmPerm b) = cpmPerm (a + b) := by
  ext x
  simp [add_assoc]

/-- The circulant permutation matrix (CPM) over `R` of shift `b : ZMod P`. -/
def cpmMatrix (R : Type*) [Zero R] [One R] {P : ℕ} (b : ZMod P) :
    Matrix (ZMod P) (ZMod P) R :=
  permMatrixOf R (cpmPerm b)

theorem cpmMatrix_def (R : Type*) [Zero R] [One R] {P : ℕ} (b : ZMod P) :
    cpmMatrix R b = permMatrixOf R (cpmPerm b) :=
by rfl

@[simp, grind =]
theorem cpmMatrix_apply [Zero R] [One R] (b y x : ZMod P) :
    cpmMatrix R b y x = if y = x + b then 1 else 0 := by
  simp [cpmMatrix_def, permMatrixOf_apply, cpmPerm_apply]

@[simp]
theorem cpmMatrix_transpose [Zero R] [One R] (b : ZMod P) :
    (cpmMatrix R b)ᵀ = cpmMatrix R (-b) := by
  rw [cpmMatrix_def, permMatrixOf_transpose, cpmPerm_symm, ← cpmMatrix_def]

theorem cpmMatrix_mul [NonAssocSemiring R] [NeZero P] (a b : ZMod P) :
    cpmMatrix R a * cpmMatrix R b = cpmMatrix R (b + a) := by
  rw [cpmMatrix_def, cpmMatrix_def, permMatrixOf_mul, cpmPerm_trans, ← cpmMatrix_def]

/-- The block LDPC parity-check matrix over `R` assembled from a `ρ × κ` array of permutation
mappings `F_arr : ρ → κ → Equiv.Perm (ZMod P)`, indexed by check nodes `ρ × ZMod P` and variable
nodes `κ × ZMod P`. -/
def qcMatrix (R : Type*) [Zero R] [One R] {P : ℕ} {ρ κ : Type*}
    (F_arr : ρ → κ → Equiv.Perm (ZMod P)) : Matrix (ρ × ZMod P) (κ × ZMod P) R :=
  Matrix.of fun c v ↦ permMatrixOf R (F_arr c.1 v.1) c.2 v.2

theorem qcMatrix_def (R : Type*) [Zero R] [One R] {P : ℕ} {ρ κ : Type*}
    (F_arr : ρ → κ → Equiv.Perm (ZMod P)) :
    qcMatrix R F_arr = Matrix.of fun c v ↦ permMatrixOf R (F_arr c.1 v.1) c.2 v.2 :=
by rfl

@[simp, grind =]
theorem qcMatrix_apply [Zero R] [One R] (F_arr : ρ → κ → Equiv.Perm (ZMod P))
    (c : ρ × ZMod P) (v : κ × ZMod P) :
    qcMatrix R F_arr c v = if c.2 = F_arr c.1 v.1 v.2 then 1 else 0 := by
  simp [qcMatrix_def, permMatrixOf_apply]

/-- Adjacency in the Tanner graph of `qcMatrix R F_arr` over a nontrivial zero-one type `R` holds
precisely when `c.2 = F_arr c.1 v.1 v.2`. -/
@[grind =]
theorem qcMatrix_tannerGraph_adj_inl_inr [Zero R] [One R] [NeZero (1 : R)]
    (F_arr : ρ → κ → Equiv.Perm (ZMod P)) (v : κ × ZMod P) (c : ρ × ZMod P) :
    (qcMatrix R F_arr).tannerGraph.Adj (.inl v) (.inr c) ↔ c.2 = F_arr c.1 v.1 v.2 := by
  simp [Matrix.tannerGraph_adj_inl_inr, qcMatrix_apply, one_ne_zero]

@[grind =]
theorem qcMatrix_tannerGraph_adj_inr_inl [Zero R] [One R] [NeZero (1 : R)]
    (F_arr : ρ → κ → Equiv.Perm (ZMod P)) (c : ρ × ZMod P) (v : κ × ZMod P) :
    (qcMatrix R F_arr).tannerGraph.Adj (.inr c) (.inl v) ↔ c.2 = F_arr c.1 v.1 v.2 := by
  simp [Matrix.tannerGraph_adj_inr_inl, qcMatrix_apply, one_ne_zero]

/-- The classical binary linear code `Matrix.checkedBy` associated with a QC-LDPC function array
`F_arr : ρ → κ → Equiv.Perm (ZMod P)`. -/
def qcLinearCode {P : ℕ} [NeZero P] {ρ κ : Type*} [Fintype κ]
    (F_arr : ρ → κ → Equiv.Perm (ZMod P)) : LinearCode (ZMod 2) (κ × ZMod P) :=
  (qcMatrix (ZMod 2) F_arr).checkedBy

theorem qcLinearCode_def {P : ℕ} [NeZero P] {ρ κ : Type*} [Fintype κ]
    (F_arr : ρ → κ → Equiv.Perm (ZMod P)) :
    qcLinearCode F_arr = (qcMatrix (ZMod 2) F_arr).checkedBy :=
by rfl

end PermAndQC

/-! ### 2. Block Sequences and Composed Permutation Mappings `f*` -/

section BlockWalk

variable {P : ℕ} {ρ κ : Type*}

/-- One two-edge transition step `(l_in, j_chk, l_out)` in a block sequence of a `ρ × κ`
permutation-block matrix: entering check-row block `j_chk` from variable-column block `l_in` via
`F_arr j_chk l_in`, and exiting `j_chk` to variable-column block `l_out` via
`(F_arr j_chk l_out)⁻¹`. -/
@[ext]
structure BlockStep (ρ κ : Type*) where
  /-- Incoming variable-column block index `l_{i-1}`. -/
  colIn : κ
  /-- Shared check-row block index `j_{i-1}`. -/
  row : ρ
  /-- Outgoing variable-column block index `l_i`. -/
  colOut : κ
  deriving DecidableEq

/-- The single-step permutation `g_i⁻¹ ∘ f_i` on `ZMod P` induced by `s : BlockStep ρ κ`. -/
def BlockStep.toPerm (F_arr : ρ → κ → Equiv.Perm (ZMod P)) (s : BlockStep ρ κ) :
    Equiv.Perm (ZMod P) :=
  (F_arr s.row s.colIn).trans (F_arr s.row s.colOut).symm

@[simp, grind =]
theorem BlockStep.toPerm_apply (F_arr : ρ → κ → Equiv.Perm (ZMod P)) (s : BlockStep ρ κ)
    (x : ZMod P) :
    s.toPerm F_arr x = (F_arr s.row s.colOut).symm (F_arr s.row s.colIn x) :=
by rfl

/-- Composed permutation mapping `f* = g_n⁻¹ f_n ⋯ g_1⁻¹ f_1` along a list of block steps
`steps : List (BlockStep ρ κ)`, applied left-to-right from the head step to the last step. -/
def blockWalkPerm (F_arr : ρ → κ → Equiv.Perm (ZMod P)) :
    List (BlockStep ρ κ) → Equiv.Perm (ZMod P)
  | [] => Equiv.refl (ZMod P)
  | s :: rest => (s.toPerm F_arr).trans (blockWalkPerm F_arr rest)

@[simp]
theorem blockWalkPerm_nil (F_arr : ρ → κ → Equiv.Perm (ZMod P)) :
    blockWalkPerm F_arr ([] : List (BlockStep ρ κ)) = Equiv.refl (ZMod P) :=
by rfl

@[simp]
theorem blockWalkPerm_cons (F_arr : ρ → κ → Equiv.Perm (ZMod P))
    (s : BlockStep ρ κ) (rest : List (BlockStep ρ κ)) :
    blockWalkPerm F_arr (s :: rest) = (s.toPerm F_arr).trans (blockWalkPerm F_arr rest) :=
by rfl

@[simp]
theorem blockWalkPerm_append (F_arr : ρ → κ → Equiv.Perm (ZMod P))
    (xs ys : List (BlockStep ρ κ)) :
    blockWalkPerm F_arr (xs ++ ys) =
      (blockWalkPerm F_arr xs).trans (blockWalkPerm F_arr ys) := by
  induction xs with
  | nil =>
    ext x
    simp
  | cons s rest ih =>
    ext x
    simp [ih]

/-- Partial lift coordinates along a block sequence starting at `x₀ : ZMod P`. -/
def blockWalkTrace (F_arr : ρ → κ → Equiv.Perm (ZMod P)) (x₀ : ZMod P) :
    List (BlockStep ρ κ) → List (κ × ZMod P)
  | [] => []
  | s :: rest => (s.colIn, x₀) :: blockWalkTrace F_arr (s.toPerm F_arr x₀) rest

@[simp]
theorem blockWalkTrace_nil (F_arr : ρ → κ → Equiv.Perm (ZMod P)) (x₀ : ZMod P) :
    blockWalkTrace F_arr x₀ ([] : List (BlockStep ρ κ)) = [] :=
by rfl

@[simp]
theorem blockWalkTrace_cons (F_arr : ρ → κ → Equiv.Perm (ZMod P)) (x₀ : ZMod P)
    (s : BlockStep ρ κ) (rest : List (BlockStep ρ κ)) :
    blockWalkTrace F_arr x₀ (s :: rest) =
      (s.colIn, x₀) :: blockWalkTrace F_arr (s.toPerm F_arr x₀) rest :=
by rfl

@[simp]
theorem length_blockWalkTrace (F_arr : ρ → κ → Equiv.Perm (ZMod P)) (x₀ : ZMod P)
    (steps : List (BlockStep ρ κ)) :
    (blockWalkTrace F_arr x₀ steps).length = steps.length := by
  induction steps generalizing x₀ with
  | nil => rfl
  | cons s rest ih => simp [ih]

/-- Check-node coordinates visited along a block sequence starting at `x₀ : ZMod P`. -/
def blockWalkCheckTrace (F_arr : ρ → κ → Equiv.Perm (ZMod P)) (x₀ : ZMod P) :
    List (BlockStep ρ κ) → List (ρ × ZMod P)
  | [] => []
  | s :: rest =>
      (s.row, F_arr s.row s.colIn x₀) :: blockWalkCheckTrace F_arr (s.toPerm F_arr x₀) rest

@[simp]
theorem blockWalkCheckTrace_nil (F_arr : ρ → κ → Equiv.Perm (ZMod P)) (x₀ : ZMod P) :
    blockWalkCheckTrace F_arr x₀ ([] : List (BlockStep ρ κ)) = [] :=
by rfl

@[simp]
theorem blockWalkCheckTrace_cons (F_arr : ρ → κ → Equiv.Perm (ZMod P)) (x₀ : ZMod P)
    (s : BlockStep ρ κ) (rest : List (BlockStep ρ κ)) :
    blockWalkCheckTrace F_arr x₀ (s :: rest) =
      (s.row, F_arr s.row s.colIn x₀) :: blockWalkCheckTrace F_arr (s.toPerm F_arr x₀) rest :=
by rfl

@[simp]
theorem length_blockWalkCheckTrace (F_arr : ρ → κ → Equiv.Perm (ZMod P)) (x₀ : ZMod P)
    (steps : List (BlockStep ρ κ)) :
    (blockWalkCheckTrace F_arr x₀ steps).length = steps.length := by
  induction steps generalizing x₀ with
  | nil => rfl
  | cons s rest ih => simp [ih]

/-- A non-empty list of block steps `steps` of length `n ≥ 2` forms a closed non-backtracking block
route when consecutive steps match on variable blocks (`s_i.colOut = s_{i+1}.colIn`), switch check
rows (`s_i.row ≠ s_{i+1}.row`, including wrap-around), and never immediately backtrack inside a
check row (`s_i.colIn ≠ s_i.colOut`), closing up with `(last.colOut = head.colIn)`. -/
def IsValidBlockCycle (steps : List (BlockStep ρ κ)) : Prop :=
  2 ≤ steps.length ∧
    (∀ s ∈ steps, s.colIn ≠ s.colOut) ∧
    (∀ i (hi : i + 1 < steps.length),
      (steps[i]'((Nat.lt_succ_self i).trans hi)).colOut = (steps[i + 1]'hi).colIn ∧
      (steps[i]'((Nat.lt_succ_self i).trans hi)).row ≠ (steps[i + 1]'hi).row) ∧
    ∀ hne : steps ≠ [],
      (steps.getLast hne).colOut = (steps.head hne).colIn ∧
      (steps.getLast hne).row ≠ (steps.head hne).row

theorem isValidBlockCycle_iff (steps : List (BlockStep ρ κ)) :
    IsValidBlockCycle steps ↔
      2 ≤ steps.length ∧
        (∀ s ∈ steps, s.colIn ≠ s.colOut) ∧
        (∀ i (hi : i + 1 < steps.length),
          (steps[i]'((Nat.lt_succ_self i).trans hi)).colOut = (steps[i + 1]'hi).colIn ∧
          (steps[i]'((Nat.lt_succ_self i).trans hi)).row ≠ (steps[i + 1]'hi).row) ∧
        ∀ hne : steps ≠ [],
          (steps.getLast hne).colOut = (steps.head hne).colIn ∧
          (steps.getLast hne).row ≠ (steps.head hne).row :=
  Iff.rfl

/-- A valid block cycle together with a fixed point `x₀` of `blockWalkPerm` whose visited variable
and check lift nodes are pairwise distinct — the exact data of a simple Tanner cycle of length
`2 * steps.length` realizing `steps`. -/
def RealizesSimpleTannerCycle (F_arr : ρ → κ → Equiv.Perm (ZMod P))
    (steps : List (BlockStep ρ κ)) (x₀ : ZMod P) : Prop :=
  IsValidBlockCycle steps ∧
    blockWalkPerm F_arr steps x₀ = x₀ ∧
    (blockWalkTrace F_arr x₀ steps).Nodup ∧
    (blockWalkCheckTrace F_arr x₀ steps).Nodup

theorem realizesSimpleTannerCycle_iff (F_arr : ρ → κ → Equiv.Perm (ZMod P))
    (steps : List (BlockStep ρ κ)) (x₀ : ZMod P) :
    RealizesSimpleTannerCycle F_arr steps x₀ ↔
      IsValidBlockCycle steps ∧
        blockWalkPerm F_arr steps x₀ = x₀ ∧
        (blockWalkTrace F_arr x₀ steps).Nodup ∧
        (blockWalkCheckTrace F_arr x₀ steps).Nodup :=
  Iff.rfl

end BlockWalk

/-! ### 3. Classical Power-of-Two `(2, m, P)` and `(2, 2m, P)` QC-LDPC Matrices -/

section ClassicalConstruction

/-- Cyclic predecessor `(l - 1) mod m` on `Fin m`. -/
def cyclicPred {m : ℕ} (l : Fin m) : Fin m :=
  ⟨(l.1 + m - 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hm ↦ by subst hm; exact Fin.elim0 l)⟩

@[simp, grind =]
theorem val_cyclicPred {m : ℕ} (l : Fin m) :
    (cyclicPred l).1 = if l.1 = 0 then m - 1 else l.1 - 1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 l
  have hl : l.1 < m := l.2
  by_cases h0 : l.1 = 0
  · simp [cyclicPred, h0, Nat.mod_eq_of_lt (Nat.sub_lt hm Nat.one_pos)]
  · have hpos : 1 ≤ l.1 := Nat.pos_of_ne_zero h0
    have heq : l.1 + m - 1 = (l.1 - 1) + m := by omega
    have hlt : l.1 - 1 < m := by omega
    simp [cyclicPred, h0, heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

/-- Cyclic shift `(l - j) mod m` on `Fin m` for any `j : ℕ`. -/
def cyclicSub {m : ℕ} (l : Fin m) (j : ℕ) : Fin m :=
  have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 l
  ⟨(l.1 + m - j % m) % m, Nat.mod_lt _ hm⟩

theorem val_cyclicSub {m : ℕ} (l : Fin m) (j : ℕ) :
    (cyclicSub l j).1 = (l.1 + m - j % m) % m :=
by rfl

@[simp]
theorem cyclicSub_zero {m : ℕ} (l : Fin m) : cyclicSub l 0 = l := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 l
  ext
  simp [cyclicSub, Nat.add_mod_right, Nat.mod_eq_of_lt l.2]

@[simp]
theorem cyclicSub_one {m : ℕ} (l : Fin m) : cyclicSub l 1 = cyclicPred l := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 l
  ext
  by_cases hm1 : m = 1
  · subst hm1
    simp [cyclicSub]
  · have h1lt : 1 < m := by omega
    simp [cyclicSub, cyclicPred, Nat.mod_eq_of_lt h1lt]

/-- Cyclic reflection `(j - l) mod m` on `Fin m` for `j : ℕ`. -/
def cyclicNegAdd {m : ℕ} (j : ℕ) (l : Fin m) : Fin m :=
  have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 l
  ⟨(j % m + m - l.1) % m, Nat.mod_lt _ hm⟩

theorem val_cyclicNegAdd {m : ℕ} (j : ℕ) (l : Fin m) :
    (cyclicNegAdd j l).1 = (j % m + m - l.1) % m :=
by rfl

/-- Power-of-two shift exponent `(2 ^ ((-j + l) mod m) : ZMod P)` for the left `(2, m, P)`
classical QC-LDPC block (`f_l(x) = x + 2^l`, `0 ≤ l < m`). -/
def classicalHalfShift (m P : ℕ) (j : Fin 2) (l : Fin m) : ZMod P :=
  ((2 ^ (cyclicSub l j.1).1 : ℕ) : ZMod P)

theorem classicalHalfShift_def (m P : ℕ) (j : Fin 2) (l : Fin m) :
    classicalHalfShift m P j l = ((2 ^ (cyclicSub l j.1).1 : ℕ) : ZMod P) :=
by rfl

@[simp, grind =]
theorem classicalHalfShift_zero (m P : ℕ) (l : Fin m) :
    classicalHalfShift m P 0 l = ((2 ^ l.1 : ℕ) : ZMod P) := by
  simp [classicalHalfShift]

@[simp, grind =]
theorem classicalHalfShift_one (m P : ℕ) (l : Fin m) :
    classicalHalfShift m P 1 l = ((2 ^ (cyclicPred l).1 : ℕ) : ZMod P) := by
  simp [classicalHalfShift]

/-- Power-of-two shift exponent `(2 ^ (m + ((-j + l) mod m)) : ZMod P)` for the right `(2, m, P)`
classical QC-LDPC block (`g_l(x) = x + 2^{l + m}`, `0 ≤ l < m`). -/
def classicalRightShift (m P : ℕ) (j : Fin 2) (l : Fin m) : ZMod P :=
  ((2 ^ (m + (cyclicSub l j.1).1) : ℕ) : ZMod P)

theorem classicalRightShift_def (m P : ℕ) (j : Fin 2) (l : Fin m) :
    classicalRightShift m P j l = ((2 ^ (m + (cyclicSub l j.1).1) : ℕ) : ZMod P) :=
by rfl

@[simp, grind =]
theorem classicalRightShift_zero (m P : ℕ) (l : Fin m) :
    classicalRightShift m P 0 l = ((2 ^ (m + l.1) : ℕ) : ZMod P) := by
  simp [classicalRightShift]

@[simp, grind =]
theorem classicalRightShift_one (m P : ℕ) (l : Fin m) :
    classicalRightShift m P 1 l = ((2 ^ (m + (cyclicPred l).1) : ℕ) : ZMod P) := by
  simp [classicalRightShift]

/-- Function array mapping for the left `(2, m, P)` classical QC-LDPC block (`m = L / 2`). -/
def classicalHalfArray (m P : ℕ) (j : Fin 2) (l : Fin m) : Equiv.Perm (ZMod P) :=
  cpmPerm (classicalHalfShift m P j l)

theorem classicalHalfArray_def (m P : ℕ) (j : Fin 2) (l : Fin m) :
    classicalHalfArray m P j l = cpmPerm (classicalHalfShift m P j l) :=
by rfl

@[simp, grind =]
theorem classicalHalfArray_apply (m P : ℕ) (j : Fin 2) (l : Fin m) (x : ZMod P) :
    classicalHalfArray m P j l x = x + classicalHalfShift m P j l :=
by rfl

/-- Function array mapping for the right `(2, m, P)` classical QC-LDPC block (`g_l = x +
2^{l + m}`). -/
def classicalRightArray (m P : ℕ) (j : Fin 2) (l : Fin m) : Equiv.Perm (ZMod P) :=
  cpmPerm (classicalRightShift m P j l)

theorem classicalRightArray_def (m P : ℕ) (j : Fin 2) (l : Fin m) :
    classicalRightArray m P j l = cpmPerm (classicalRightShift m P j l) :=
by rfl

@[simp, grind =]
theorem classicalRightArray_apply (m P : ℕ) (j : Fin 2) (l : Fin m) (x : ZMod P) :
    classicalRightArray m P j l x = x + classicalRightShift m P j l :=
by rfl

/-- Two-section function array `[F(H), F(H')]` of the `(2, 2m, P)` classical QC-LDPC matrix,
indexed by `Fin 2` and `Fin m ⊕ Fin m`. -/
def classicalFullArray (m P : ℕ) (j : Fin 2) : Fin m ⊕ Fin m → Equiv.Perm (ZMod P)
  | .inl l => classicalHalfArray m P j l
  | .inr l => classicalRightArray m P j l

theorem classicalFullArray_def (m P : ℕ) (j : Fin 2) (c : Fin m ⊕ Fin m) :
    classicalFullArray m P j c =
      Sum.elim (classicalHalfArray m P j) (classicalRightArray m P j) c := by
  cases c <;> rfl

@[simp, grind =]
theorem classicalFullArray_inl (m P : ℕ) (j : Fin 2) (l : Fin m) :
    classicalFullArray m P j (.inl l) = classicalHalfArray m P j l :=
by rfl

@[simp, grind =]
theorem classicalFullArray_inr (m P : ℕ) (j : Fin 2) (l : Fin m) :
    classicalFullArray m P j (.inr l) = classicalRightArray m P j l :=
by rfl

/-- Binary parity-check matrix `H` of the `(2, m, P)` classical QC-LDPC construction. -/
def classicalHalfMatrix (m P : ℕ) : Matrix (Fin 2 × ZMod P) (Fin m × ZMod P) (ZMod 2) :=
  qcMatrix (ZMod 2) (classicalHalfArray m P)

theorem classicalHalfMatrix_def (m P : ℕ) :
    classicalHalfMatrix m P = qcMatrix (ZMod 2) (classicalHalfArray m P) :=
by rfl

/-- Binary parity-check matrix `H'` of the right `(2, m, P)` classical QC-LDPC block. -/
def classicalRightMatrix (m P : ℕ) : Matrix (Fin 2 × ZMod P) (Fin m × ZMod P) (ZMod 2) :=
  qcMatrix (ZMod 2) (classicalRightArray m P)

theorem classicalRightMatrix_def (m P : ℕ) :
    classicalRightMatrix m P = qcMatrix (ZMod 2) (classicalRightArray m P) :=
by rfl

/-- Binary parity-check matrix `\hat{H} = [H, H']` of the `(2, 2m, P)` classical QC-LDPC
construction. -/
def classicalFullMatrix (m P : ℕ) :
    Matrix (Fin 2 × ZMod P) ((Fin m ⊕ Fin m) × ZMod P) (ZMod 2) :=
  qcMatrix (ZMod 2) (classicalFullArray m P)

theorem classicalFullMatrix_def (m P : ℕ) :
    classicalFullMatrix m P = qcMatrix (ZMod 2) (classicalFullArray m P) :=
by rfl

end ClassicalConstruction

/-! ### 4. Orthogonal Quantum QC-LDPC Matrix Pairs -/

section QuantumOrthogonalDefs

/-- General Hagiwara–Imai `X`-type `(J, 2m, P)` function array constructed from two `m`-tuples of
CPMs `f, g : Fin m → ZMod P`. -/
def hagiwaraImaiXArray {J m P : ℕ} (f g : Fin m → ZMod P) (j : Fin J) :
    Fin m ⊕ Fin m → Equiv.Perm (ZMod P)
  | .inl l => cpmPerm (f (cyclicSub l j.1))
  | .inr l => cpmPerm (g (cyclicSub l j.1))

@[simp, grind =]
theorem hagiwaraImaiXArray_inl {J m P : ℕ} (f g : Fin m → ZMod P) (j : Fin J) (l : Fin m) :
    hagiwaraImaiXArray f g j (.inl l) = cpmPerm (f (cyclicSub l j.1)) :=
by rfl

@[simp, grind =]
theorem hagiwaraImaiXArray_inr {J m P : ℕ} (f g : Fin m → ZMod P) (j : Fin J) (l : Fin m) :
    hagiwaraImaiXArray f g j (.inr l) = cpmPerm (g (cyclicSub l j.1)) :=
by rfl

/-- General Hagiwara–Imai `Z`-type `(J, 2m, P)` function array constructed from `f, g : Fin m →
ZMod P`. -/
def hagiwaraImaiZArray {J m P : ℕ} (f g : Fin m → ZMod P) (j : Fin J) :
    Fin m ⊕ Fin m → Equiv.Perm (ZMod P)
  | .inl l => cpmPerm (-g (cyclicNegAdd j.1 l))
  | .inr l => cpmPerm (-f (cyclicNegAdd j.1 l))

@[simp, grind =]
theorem hagiwaraImaiZArray_inl {J m P : ℕ} (f g : Fin m → ZMod P) (j : Fin J) (l : Fin m) :
    hagiwaraImaiZArray f g j (.inl l) = cpmPerm (-g (cyclicNegAdd j.1 l)) :=
by rfl

@[simp, grind =]
theorem hagiwaraImaiZArray_inr {J m P : ℕ} (f g : Fin m → ZMod P) (j : Fin J) (l : Fin m) :
    hagiwaraImaiZArray f g j (.inr l) = cpmPerm (-f (cyclicNegAdd j.1 l)) :=
by rfl

/-- Power-of-two base shifts `f_l = 2^l` (`l ∈ Fin m`) in `ZMod P`. -/
def powTwoLeftShifts (m P : ℕ) (l : Fin m) : ZMod P :=
  ((2 ^ l.1 : ℕ) : ZMod P)

/-- Power-of-two shifted shifts `g_l = 2^{m + l}` (`l ∈ Fin m`) in `ZMod P`. -/
def powTwoRightShifts (m P : ℕ) (l : Fin m) : ZMod P :=
  ((2 ^ (m + l.1) : ℕ) : ZMod P)

@[simp, grind =]
theorem powTwoLeftShifts_apply (m P : ℕ) (l : Fin m) :
    powTwoLeftShifts m P l = ((2 ^ l.1 : ℕ) : ZMod P) :=
by rfl

@[simp, grind =]
theorem powTwoRightShifts_apply (m P : ℕ) (l : Fin m) :
    powTwoRightShifts m P l = ((2 ^ (m + l.1) : ℕ) : ZMod P) :=
by rfl

/-- Explicit `X`-type function array `F(\hat{H}_X)` for the `(2, 2m, P)` quantum QC-LDPC
construction. -/
def quantumXArray (m P : ℕ) : Fin 2 → Fin m ⊕ Fin m → Equiv.Perm (ZMod P) :=
  hagiwaraImaiXArray (powTwoLeftShifts m P) (powTwoRightShifts m P)

theorem quantumXArray_def (m P : ℕ) :
    quantumXArray m P = hagiwaraImaiXArray (powTwoLeftShifts m P) (powTwoRightShifts m P) :=
by rfl

/-- `quantumXArray m P` coincides with `classicalFullArray m P`. -/
@[simp]
theorem quantumXArray_eq_classicalFullArray (m P : ℕ) :
    quantumXArray m P = classicalFullArray m P := by
  funext j c
  cases c <;> rfl

/-- Explicit `Z`-type function array `F(\hat{H}_Z)` for the `(2, 2m, P)` quantum QC-LDPC
construction. -/
def quantumZArray (m P : ℕ) : Fin 2 → Fin m ⊕ Fin m → Equiv.Perm (ZMod P) :=
  hagiwaraImaiZArray (powTwoLeftShifts m P) (powTwoRightShifts m P)

theorem quantumZArray_def (m P : ℕ) :
    quantumZArray m P = hagiwaraImaiZArray (powTwoLeftShifts m P) (powTwoRightShifts m P) :=
by rfl

/-- Binary `X`-type parity-check matrix `\hat{H}_X` of the `(2, 2m, P)` quantum QC-LDPC pair. -/
def quantumHX (m P : ℕ) :
    Matrix (Fin 2 × ZMod P) ((Fin m ⊕ Fin m) × ZMod P) (ZMod 2) :=
  qcMatrix (ZMod 2) (quantumXArray m P)

theorem quantumHX_def (m P : ℕ) :
    quantumHX m P = qcMatrix (ZMod 2) (quantumXArray m P) :=
by rfl

@[simp]
theorem quantumHX_eq_classicalFullMatrix (m P : ℕ) :
    quantumHX m P = classicalFullMatrix m P := by
  rw [quantumHX_def, quantumXArray_eq_classicalFullArray, classicalFullMatrix_def]

/-- Binary `Z`-type parity-check matrix `\hat{H}_Z` of the `(2, 2m, P)` quantum QC-LDPC pair. -/
def quantumHZ (m P : ℕ) :
    Matrix (Fin 2 × ZMod P) ((Fin m ⊕ Fin m) × ZMod P) (ZMod 2) :=
  qcMatrix (ZMod 2) (quantumZArray m P)

theorem quantumHZ_def (m P : ℕ) :
    quantumHZ m P = qcMatrix (ZMod 2) (quantumZArray m P) :=
by rfl

end QuantumOrthogonalDefs

/-! ### 5. Finite-Field Extension Predicates -/

section FiniteFieldExtensionDefs

/-- The Komoto–Kasai finite-field extension condition: for all `l ≠ l'` in `Fin m` and
`k, k' ∈ Fin 2`, the composed CPM mappings `f_{l - k} ∘ g_{-l + k'}` and `f_{l' - k} ∘ g_{-l' + k'}`
are distinct at every `x ∈ ZMod P`. -/
def FiniteFieldExtCondition {m P : ℕ} (f g : Fin m → Equiv.Perm (ZMod P)) : Prop :=
  ∀ ⦃l l' : Fin m⦄, l ≠ l' → ∀ (k k' : Fin 2) (x : ZMod P),
    f (cyclicSub l k.1) (g (cyclicNegAdd k'.1 l) x) ≠
      f (cyclicSub l' k.1) (g (cyclicNegAdd k'.1 l') x)

@[simp, grind =]
theorem finiteFieldExtCondition_iff {m P : ℕ} (f g : Fin m → Equiv.Perm (ZMod P)) :
    FiniteFieldExtCondition f g ↔
      ∀ ⦃l l' : Fin m⦄, l ≠ l' → ∀ (k k' : Fin 2) (x : ZMod P),
        f (cyclicSub l k.1) (g (cyclicNegAdd k'.1 l) x) ≠
          f (cyclicSub l' k.1) (g (cyclicNegAdd k'.1 l') x) :=
by rfl

/-- Two matrices `A : Matrix ρ ι R₁` and `B : Matrix ρ ι R₂` have identical nonzero support when
`A r c ≠ 0 ↔ B r c ≠ 0` at every entry `(r, c)`. -/
def HasSameSupport {ρ ι R₁ R₂ : Type*} [Zero R₁] [Zero R₂]
    (A : Matrix ρ ι R₁) (B : Matrix ρ ι R₂) : Prop :=
  ∀ r c, (A r c ≠ 0 ↔ B r c ≠ 0)

@[simp, grind =]
theorem hasSameSupport_iff {ρ ι R₁ R₂ : Type*} [Zero R₁] [Zero R₂]
    (A : Matrix ρ ι R₁) (B : Matrix ρ ι R₂) :
    HasSameSupport A B ↔ ∀ r c, (A r c ≠ 0 ↔ B r c ≠ 0) :=
by rfl

/-- Two matrices with identical support have identical Tanner graphs on `ι ⊕ ρ`. -/
theorem HasSameSupport.tannerGraph_eq {ρ ι R₁ R₂ : Type*} [Zero R₁] [Zero R₂]
    {A : Matrix ρ ι R₁} {B : Matrix ρ ι R₂} (h : HasSameSupport A B) :
    A.tannerGraph = B.tannerGraph := by
  ext (v₁ | c₁) (v₂ | c₂) <;> simp [h _ _]

/-- A pair `(H_Γ, H_Δ)` over a commutative ring `K` is a support-preserving CSS orthogonal
extension of `(H_X, H_Z)` when `H_Γ` has the exact support of `H_X`, `H_Δ` has the exact support of
`H_Z`, and `H_Γ * H_Δᵀ = 0` (`TauCeti.IsCSSPair H_Γ H_Δ`). -/
structure IsFiniteFieldExtPair {ρX ρZ ι K : Type*} [CommRing K] [Fintype ι]
    (HX : Matrix ρX ι (ZMod 2)) (HZ : Matrix ρZ ι (ZMod 2))
    (HGamma : Matrix ρX ι K) (HDelta : Matrix ρZ ι K) : Prop where
  /-- `H_Γ` replaces precisely the `1`-entries of `H_X` by nonzero elements of `K`. -/
  sameSupportX : HasSameSupport HGamma HX
  /-- `H_Δ` replaces precisely the `1`-entries of `H_Z` by nonzero elements of `K`. -/
  sameSupportZ : HasSameSupport HDelta HZ
  /-- CSS orthogonality `H_Γ * H_Δᵀ = 0` over `K`. -/
  isCSSPair : IsCSSPair HGamma HDelta

theorem isFiniteFieldExtPair_iff {ρX ρZ ι K : Type*} [CommRing K] [Fintype ι]
    (HX : Matrix ρX ι (ZMod 2)) (HZ : Matrix ρZ ι (ZMod 2))
    (HGamma : Matrix ρX ι K) (HDelta : Matrix ρZ ι K) :
    IsFiniteFieldExtPair HX HZ HGamma HDelta ↔
      HasSameSupport HGamma HX ∧ HasSameSupport HDelta HZ ∧ IsCSSPair HGamma HDelta :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

end FiniteFieldExtensionDefs

/-! ### 6. Spatially Coupled QC-LDPC Matrix Pairs -/

section SpatialCouplingDefs

/-- Base-shift offset `0` for even coupling section `i_c` and `2 * m` (`= L`) for odd `i_c`. -/
def scSectionOffset (m i_c : ℕ) : ℕ :=
  if Even i_c then 0 else 2 * m

theorem scSectionOffset_def (m i_c : ℕ) :
    scSectionOffset m i_c = if Even i_c then 0 else 2 * m :=
by rfl

@[simp]
theorem scSectionOffset_of_even {m i_c : ℕ} (h : Even i_c) :
    scSectionOffset m i_c = 0 := by
  simp [scSectionOffset, h]

@[simp]
theorem scSectionOffset_of_odd {m i_c : ℕ} (h : ¬ Even i_c) :
    scSectionOffset m i_c = 2 * m := by
  simp [scSectionOffset, h]

/-- Left shifts `f_l(x) = x + 2^{l + offset(i_c)}` for section `i_c` (`l ∈ Fin m`). -/
def scLeftShifts (m P i_c : ℕ) (l : Fin m) : ZMod P :=
  ((2 ^ (scSectionOffset m i_c + l.1) : ℕ) : ZMod P)

@[simp, grind =]
theorem scLeftShifts_apply (m P i_c : ℕ) (l : Fin m) :
    scLeftShifts m P i_c l = ((2 ^ (scSectionOffset m i_c + l.1) : ℕ) : ZMod P) :=
by rfl

/-- Right shifts `g_l(x) = x + 2^{l + m + offset(i_c)}` for section `i_c` (`l ∈ Fin m`). -/
def scRightShifts (m P i_c : ℕ) (l : Fin m) : ZMod P :=
  ((2 ^ (scSectionOffset m i_c + m + l.1) : ℕ) : ZMod P)

@[simp, grind =]
theorem scRightShifts_apply (m P i_c : ℕ) (l : Fin m) :
    scRightShifts m P i_c l = ((2 ^ (scSectionOffset m i_c + m + l.1) : ℕ) : ZMod P) :=
by rfl

/-- Section `i_c` `X`-type function array `F(\hat{H}_X^{i_c})`. -/
def scSectionXArray (m P i_c : ℕ) : Fin 2 → Fin m ⊕ Fin m → Equiv.Perm (ZMod P) :=
  hagiwaraImaiXArray (scLeftShifts m P i_c) (scRightShifts m P i_c)

theorem scSectionXArray_def (m P i_c : ℕ) :
    scSectionXArray m P i_c = hagiwaraImaiXArray (scLeftShifts m P i_c) (scRightShifts m P i_c) :=
by rfl

/-- Section `i_c` `Z`-type function array `F(\hat{H}_Z^{i_c})`. -/
def scSectionZArray (m P i_c : ℕ) : Fin 2 → Fin m ⊕ Fin m → Equiv.Perm (ZMod P) :=
  hagiwaraImaiZArray (scLeftShifts m P i_c) (scRightShifts m P i_c)

theorem scSectionZArray_def (m P i_c : ℕ) :
    scSectionZArray m P i_c = hagiwaraImaiZArray (scLeftShifts m P i_c) (scRightShifts m P i_c) :=
by rfl

/-- Binary `X`-type parity-check matrix `H_X^{i_c}` for coupling section `i_c`. -/
def scSectionHX (m P i_c : ℕ) :
    Matrix (Fin 2 × ZMod P) ((Fin m ⊕ Fin m) × ZMod P) (ZMod 2) :=
  qcMatrix (ZMod 2) (scSectionXArray m P i_c)

theorem scSectionHX_def (m P i_c : ℕ) :
    scSectionHX m P i_c = qcMatrix (ZMod 2) (scSectionXArray m P i_c) :=
by rfl

@[simp, grind =]
theorem scSectionHX_apply (m P i_c : ℕ) (r : Fin 2 × ZMod P) (c : (Fin m ⊕ Fin m) × ZMod P) :
    scSectionHX m P i_c r c = if r.2 = scSectionXArray m P i_c r.1 c.1 c.2 then 1 else 0 := by
  simp [scSectionHX_def, qcMatrix_apply]

/-- Binary `Z`-type parity-check matrix `H_Z^{i_c}` for coupling section `i_c`. -/
def scSectionHZ (m P i_c : ℕ) :
    Matrix (Fin 2 × ZMod P) ((Fin m ⊕ Fin m) × ZMod P) (ZMod 2) :=
  qcMatrix (ZMod 2) (scSectionZArray m P i_c)

theorem scSectionHZ_def (m P i_c : ℕ) :
    scSectionHZ m P i_c = qcMatrix (ZMod 2) (scSectionZArray m P i_c) :=
by rfl

@[simp, grind =]
theorem scSectionHZ_apply (m P i_c : ℕ) (r : Fin 2 × ZMod P) (c : (Fin m ⊕ Fin m) × ZMod P) :
    scSectionHZ m P i_c r c = if r.2 = scSectionZArray m P i_c r.1 c.1 c.2 then 1 else 0 := by
  simp [scSectionHZ_def, qcMatrix_apply]

/-- Spatially coupled `(n_c + 1) P × n_c P (2m)` `X`-type parity-check matrix `H_X`, where section
`i_c ∈ Fin n_c` occupies check-row blocks `i_c` (local row `0`) and `i_c + 1` (local row `1`). -/
def scHX (m P n_c : ℕ) :
    Matrix (Fin (n_c + 1) × ZMod P) (Fin n_c × (Fin m ⊕ Fin m) × ZMod P) (ZMod 2) :=
  Matrix.of fun r c ↦
    if r.1.1 = c.1.1 then
      scSectionHX m P c.1.1 (0, r.2) c.2
    else if r.1.1 = c.1.1 + 1 then
      scSectionHX m P c.1.1 (1, r.2) c.2
    else
      0

theorem scHX_def (m P n_c : ℕ) :
    scHX m P n_c = Matrix.of fun r c ↦
      if r.1.1 = c.1.1 then
        scSectionHX m P c.1.1 (0, r.2) c.2
      else if r.1.1 = c.1.1 + 1 then
        scSectionHX m P c.1.1 (1, r.2) c.2
      else 0 :=
by rfl

@[simp, grind =]
theorem scHX_apply (m P n_c : ℕ) (r : Fin (n_c + 1) × ZMod P)
    (c : Fin n_c × (Fin m ⊕ Fin m) × ZMod P) :
    scHX m P n_c r c =
      if r.1.1 = c.1.1 then
        scSectionHX m P c.1.1 (0, r.2) c.2
      else if r.1.1 = c.1.1 + 1 then
        scSectionHX m P c.1.1 (1, r.2) c.2
      else 0 :=
by rfl

/-- Spatially coupled `(n_c + 1) P × n_c P (2m)` `Z`-type parity-check matrix `H_Z`, where section
`i_c ∈ Fin n_c` occupies reversed check-row blocks `n_c - 1 - i_c` (local row `0`) and
`n_c - i_c` (local row `1`). -/
def scHZ (m P n_c : ℕ) :
    Matrix (Fin (n_c + 1) × ZMod P) (Fin n_c × (Fin m ⊕ Fin m) × ZMod P) (ZMod 2) :=
  Matrix.of fun r c ↦
    if r.1.1 = n_c - 1 - c.1.1 then
      scSectionHZ m P c.1.1 (0, r.2) c.2
    else if r.1.1 = n_c - c.1.1 then
      scSectionHZ m P c.1.1 (1, r.2) c.2
    else
      0

theorem scHZ_def (m P n_c : ℕ) :
    scHZ m P n_c = Matrix.of fun r c ↦
      if r.1.1 = n_c - 1 - c.1.1 then
        scSectionHZ m P c.1.1 (0, r.2) c.2
      else if r.1.1 = n_c - c.1.1 then
        scSectionHZ m P c.1.1 (1, r.2) c.2
      else 0 :=
by rfl

@[simp, grind =]
theorem scHZ_apply (m P n_c : ℕ) (r : Fin (n_c + 1) × ZMod P)
    (c : Fin n_c × (Fin m ⊕ Fin m) × ZMod P) :
    scHZ m P n_c r c =
      if r.1.1 = n_c - 1 - c.1.1 then
        scSectionHZ m P c.1.1 (0, r.2) c.2
      else if r.1.1 = n_c - c.1.1 then
        scSectionHZ m P c.1.1 (1, r.2) c.2
      else 0 :=
by rfl

/-- A cycle `w` in `(scHX m P n_c).tannerGraph` is an *adjacent-section 8-cycle* when `w` is a
simple cycle of length `8` that visits variable nodes in two consecutive coupling sections `i_c` and
`i_c + 1`. -/
def IsAdjacentSection8Cycle {m P n_c : ℕ}
    {u : ((Fin n_c × (Fin m ⊕ Fin m) × ZMod P) ⊕ (Fin (n_c + 1) × ZMod P))}
    (w : (scHX m P n_c).tannerGraph.Walk u u) : Prop :=
  w.IsCycle ∧ w.length = 8 ∧
    ∃ (i_c : ℕ) (hi : i_c + 1 < n_c),
      (∃ col₁ x₁, Sum.inl (⟨i_c, Nat.lt_of_succ_lt hi⟩, col₁, x₁) ∈ w.support) ∧
      (∃ col₂ x₂, Sum.inl (⟨i_c + 1, hi⟩, col₂, x₂) ∈ w.support)

theorem isAdjacentSection8Cycle_iff {m P n_c : ℕ}
    {u : ((Fin n_c × (Fin m ⊕ Fin m) × ZMod P) ⊕ (Fin (n_c + 1) × ZMod P))}
    (w : (scHX m P n_c).tannerGraph.Walk u u) :
    IsAdjacentSection8Cycle w ↔
      w.IsCycle ∧ w.length = 8 ∧
        ∃ (i_c : ℕ) (hi : i_c + 1 < n_c),
          (∃ col₁ x₁, Sum.inl (⟨i_c, Nat.lt_of_succ_lt hi⟩, col₁, x₁) ∈ w.support) ∧
          (∃ col₂ x₂, Sum.inl (⟨i_c + 1, hi⟩, col₂, x₂) ∈ w.support) :=
by rfl

end SpatialCouplingDefs

end Papers.arxiv_2501_13444
