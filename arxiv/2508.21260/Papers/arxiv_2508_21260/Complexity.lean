module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tara Mina, Lindsey Marinello, John
   Christian, "Remarks on stochastic cloning and delayed-state filtering", arXiv:2508.21260
   (v2), https://arxiv.org/abs/2508.21260v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computational Complexity and Memory Bounds for Stochastic Cloning and DSKF

Formalization of Section 9 (`sections/9_computationsMemory.tex`: Tables 1–2, Eqs. (84)–(89),
Figs. 1–2) of `arXiv:2508.21260v2`, using standard Lean axioms.

## Formalization Notes

- Table 1 (`sections/9_computationsMemory.tex:166,170`): printed SC covariance `# Adds` and
  `Total Flops` write `-2 n^2 + n`, whereas dense operation counting gives `-3 n^2 + n`.
- Table 2 (`sections/9_computationsMemory.tex:271-273`): rendered SC `Total` omits `\scTotmemThree`
  (`+ 1`), giving `-1` relative to the exact column sum.
-/

public section

namespace Papers.arxiv_2508_21260

open Asymptotics Filter

/-! ### 1. Operation and Memory Cost Primitives -/

section ComplexityPrimitives

/-- Multiplications in dense `(a × b) * (b × c)` matrix multiplication. -/
def matMulMuls (a b c : ℕ) : ℕ := a * b * c
lemma matMulMuls_def : matMulMuls = fun a b c ↦ a * b * c := by rfl
@[simp] lemma matMulMuls_apply (a b c : ℕ) : matMulMuls a b c = a * b * c := by rfl
/-- Additions in dense `(a × b) * (b × c)` matrix multiplication. -/
def matMulAdds (a b c : ℕ) : ℕ := a * (b - 1) * c
lemma matMulAdds_def : matMulAdds = fun a b c ↦ a * (b - 1) * c := by rfl
@[simp] lemma matMulAdds_apply (a b c : ℕ) : matMulAdds a b c = a * (b - 1) * c := by rfl
/-- Integer cast of `matMulAdds` when `1 ≤ b`. -/
lemma matMulAdds_cast (a b c : ℕ) (hb : 1 ≤ b) :
    (matMulAdds a b c : ℤ) = (a : ℤ) * ((b : ℤ) - 1) * (c : ℤ) := by
  rw [matMulAdds_apply]; push_cast [Nat.cast_sub hb]; ring
/-- Multiplications in `N × N` LU-based matrix inversion. -/
def matInvMuls (N : ℕ) : ℕ := N ^ 3
lemma matInvMuls_def : matInvMuls = fun N ↦ N ^ 3 := by rfl
@[simp] lemma matInvMuls_apply (N : ℕ) : matInvMuls N = N ^ 3 := by rfl
/-- Additions in `N × N` LU-based matrix inversion. -/
def matInvAdds (N : ℕ) : ℕ := N ^ 3
lemma matInvAdds_def : matInvAdds = fun N ↦ N ^ 3 := by rfl
@[simp] lemma matInvAdds_apply (N : ℕ) : matInvAdds N = N ^ 3 := by rfl
/-- Additions in elementwise `(a × b) ± (a × b)` matrix addition/subtraction. -/
def matAddAdds (a b : ℕ) : ℕ := a * b
lemma matAddAdds_def : matAddAdds = fun a b ↦ a * b := by rfl
@[simp] lemma matAddAdds_apply (a b : ℕ) : matAddAdds a b = a * b := by rfl
/-- Additions in subtracting a matrix from `I_n` along the `n` diagonal entries. -/
def diagSubAdds (n : ℕ) : ℕ := n
lemma diagSubAdds_def : diagSubAdds = fun n ↦ n := by rfl
@[simp] lemma diagSubAdds_apply (n : ℕ) : diagSubAdds n = n := by rfl
/-- Float storage count for an `a × b` dense matrix. -/
def matMem (a b : ℕ) : ℕ := a * b
lemma matMem_def : matMem = fun a b ↦ a * b := by rfl
@[simp] lemma matMem_apply (a b : ℕ) : matMem a b = a * b := by rfl
/-- LAPACK `dgetri` in-place workspace floats for an `N × N` matrix inversion. -/
def dgetriMem (N : ℕ) : ℕ := 2 * N
lemma dgetriMem_def : dgetriMem = fun N ↦ 2 * N := by rfl
@[simp] lemma dgetriMem_apply (N : ℕ) : dgetriMem N = 2 * N := by rfl
/-- Scalar float cost for representing the identity matrix diagonal in `I_n - K H`. -/
def eyeMem : ℕ := 1
@[simp] lemma eyeMem_def : eyeMem = 1 := by rfl

end ComplexityPrimitives

/-! ### 2. Table 1: Operation-Sequence Counts and Closed-Form Polynomials -/

section ArithmeticComplexity

/-- Step-wise `# Multiplies` for SC Kalman gain (`B`, `T₁`, `Υ`, `Υ⁻¹`, `K`). -/
def scGainMulsSeq (ℓ m n : ℕ) : ℕ := matMulMuls n n ℓ + matMulMuls m (ℓ + n) (ℓ + n) +
  matMulMuls m (ℓ + n) m + matInvMuls m + matMulMuls n m m
lemma scGainMulsSeq_def (ℓ m n : ℕ) : scGainMulsSeq ℓ m n = matMulMuls n n ℓ +
  matMulMuls m (ℓ + n) (ℓ + n) + matMulMuls m (ℓ + n) m + matInvMuls m + matMulMuls n m m := by rfl
/-- Step-wise `# Adds` for SC Kalman gain. -/
def scGainAddsSeq (ℓ m n : ℕ) : ℕ := matMulAdds n n ℓ + matMulAdds m (ℓ + n) (ℓ + n) +
  matMulAdds m (ℓ + n) m + matAddAdds m m + matInvAdds m + matMulAdds n m m
lemma scGainAddsSeq_def (ℓ m n : ℕ) : scGainAddsSeq ℓ m n = matMulAdds n n ℓ +
  matMulAdds m (ℓ + n) (ℓ + n) + matMulAdds m (ℓ + n) m + matAddAdds m m + matInvAdds m +
  matMulAdds n m m := by rfl
/-- Step-wise `# Multiplies` for forward DSKF Kalman gain. -/
def fwdGainMulsSeq (ℓ m n : ℕ) : ℕ := matMulMuls m n n + matMulMuls m ℓ n +
  matMulMuls m n n + matMulMuls m ℓ m + matMulMuls m n m + matMulMuls m n m +
  matInvMuls m + matMulMuls n m m
lemma fwdGainMulsSeq_def (ℓ m n : ℕ) : fwdGainMulsSeq ℓ m n = matMulMuls m n n +
  matMulMuls m ℓ n + matMulMuls m n n + matMulMuls m ℓ m + matMulMuls m n m +
  matMulMuls m n m + matInvMuls m + matMulMuls n m m := by rfl
/-- Step-wise `# Adds` for forward DSKF Kalman gain. -/
def fwdGainAddsSeq (ℓ m n : ℕ) : ℕ := matMulAdds m n n + matMulAdds m ℓ n +
  matMulAdds m n n + matAddAdds m n + matMulAdds m ℓ m + matMulAdds m n m +
  matMulAdds m n m + 3 * matAddAdds m m + matInvAdds m + matMulAdds n m m
lemma fwdGainAddsSeq_def (ℓ m n : ℕ) : fwdGainAddsSeq ℓ m n = matMulAdds m n n +
  matMulAdds m ℓ n + matMulAdds m n n + matAddAdds m n + matMulAdds m ℓ m +
  matMulAdds m n m + matMulAdds m n m + 3 * matAddAdds m m + matInvAdds m +
  matMulAdds n m m := by rfl
/-- Step-wise `# Multiplies` for backward DSKF Kalman gain. -/
def bwdGainMulsSeq (ℓ m n : ℕ) : ℕ := matInvMuls n + matMulMuls m ℓ n + matMulMuls m n n +
  matMulMuls m n m + matMulMuls n n m + matMulMuls m n m + matMulMuls m n m +
  matInvMuls m + matMulMuls n m m
lemma bwdGainMulsSeq_def (ℓ m n : ℕ) : bwdGainMulsSeq ℓ m n = matInvMuls n +
  matMulMuls m ℓ n + matMulMuls m n n + matMulMuls m n m + matMulMuls n n m +
  matMulMuls m n m + matMulMuls m n m + matInvMuls m + matMulMuls n m m := by rfl
/-- Step-wise `# Adds` for backward DSKF Kalman gain. -/
def bwdGainAddsSeq (ℓ m n : ℕ) : ℕ := matInvAdds n + matMulAdds m ℓ n + matAddAdds m n +
  matMulAdds m n n + matMulAdds m n m + matAddAdds m m + matMulAdds n n m + matAddAdds n m +
  matMulAdds m n m + matMulAdds m n m + 3 * matAddAdds m m + matInvAdds m + matMulAdds n m m
lemma bwdGainAddsSeq_def (ℓ m n : ℕ) : bwdGainAddsSeq ℓ m n = matInvAdds n +
  matMulAdds m ℓ n + matAddAdds m n + matMulAdds m n n + matMulAdds m n m + matAddAdds m m +
  matMulAdds n n m + matAddAdds n m + matMulAdds m n m + matMulAdds m n m +
  3 * matAddAdds m m + matInvAdds m + matMulAdds n m m := by rfl
/-- Step-wise `# Multiplies` for SC state update. -/
def scStateMulsSeq (ℓ m n : ℕ) : ℕ := matMulMuls m ℓ 1 + matMulMuls m n 1 + matMulMuls n m 1
lemma scStateMulsSeq_def (ℓ m n : ℕ) :
    scStateMulsSeq ℓ m n = matMulMuls m ℓ 1 + matMulMuls m n 1 + matMulMuls n m 1 := by rfl
/-- Step-wise `# Adds` for SC state update. -/
def scStateAddsSeq (ℓ m n : ℕ) : ℕ := matMulAdds m ℓ 1 + matAddAdds m 1 +
  matMulAdds m n 1 + matAddAdds m 1 + matMulAdds n m 1 + matAddAdds n 1
lemma scStateAddsSeq_def (ℓ m n : ℕ) : scStateAddsSeq ℓ m n = matMulAdds m ℓ 1 +
  matAddAdds m 1 + matMulAdds m n 1 + matAddAdds m 1 + matMulAdds n m 1 + matAddAdds n 1 := by rfl
/-- Step-wise `# Multiplies` for forward DSKF state update. -/
def fwdStateMulsSeq (ℓ m n : ℕ) : ℕ := matMulMuls m ℓ 1 + matMulMuls m n 1 + matMulMuls n m 1
lemma fwdStateMulsSeq_def (ℓ m n : ℕ) :
    fwdStateMulsSeq ℓ m n = matMulMuls m ℓ 1 + matMulMuls m n 1 + matMulMuls n m 1 := by rfl
/-- Step-wise `# Adds` for forward DSKF state update. -/
def fwdStateAddsSeq (ℓ m n : ℕ) : ℕ := matMulAdds m ℓ 1 + matAddAdds m 1 +
  matMulAdds m n 1 + matAddAdds m 1 + matMulAdds n m 1 + matAddAdds n 1
lemma fwdStateAddsSeq_def (ℓ m n : ℕ) : fwdStateAddsSeq ℓ m n = matMulAdds m ℓ 1 +
  matAddAdds m 1 + matMulAdds m n 1 + matAddAdds m 1 + matMulAdds n m 1 + matAddAdds n 1 := by rfl
/-- Step-wise `# Multiplies` for backward DSKF state update. -/
def bwdStateMulsSeq (ℓ m n : ℕ) : ℕ := matMulMuls m ℓ 1 + matMulMuls m n 1 + matMulMuls n m 1
lemma bwdStateMulsSeq_def (ℓ m n : ℕ) :
    bwdStateMulsSeq ℓ m n = matMulMuls m ℓ 1 + matMulMuls m n 1 + matMulMuls n m 1 := by rfl
/-- Step-wise `# Adds` for backward DSKF state update. -/
def bwdStateAddsSeq (ℓ m n : ℕ) : ℕ := matMulAdds m ℓ 1 + matAddAdds m 1 +
  matMulAdds m n 1 + matAddAdds m 1 + matMulAdds n m 1 + matAddAdds n 1
lemma bwdStateAddsSeq_def (ℓ m n : ℕ) : bwdStateAddsSeq ℓ m n = matMulAdds m ℓ 1 +
  matAddAdds m 1 + matMulAdds m n 1 + matAddAdds m 1 + matMulAdds n m 1 + matAddAdds n 1 := by rfl
/-- Step-wise `# Multiplies` for SC covariance update. -/
def scCovMulsSeq (ℓ m n : ℕ) : ℕ := matMulMuls n m (ℓ + n) +
  matMulMuls n (ℓ + n) (ℓ + n) + matMulMuls n (ℓ + n) n + matMulMuls n m m + matMulMuls n m n
lemma scCovMulsSeq_def (ℓ m n : ℕ) : scCovMulsSeq ℓ m n = matMulMuls n m (ℓ + n) +
  matMulMuls n (ℓ + n) (ℓ + n) + matMulMuls n (ℓ + n) n + matMulMuls n m m +
  matMulMuls n m n := by rfl
/-- Step-wise `# Adds` for SC covariance update (diagonal `U - K H`). -/
def scCovAddsSeq (ℓ m n : ℕ) : ℕ := matMulAdds n m (ℓ + n) + diagSubAdds n +
  matMulAdds n (ℓ + n) (ℓ + n) + matMulAdds n (ℓ + n) n + matMulAdds n m m +
  matMulAdds n m n + matAddAdds n n
lemma scCovAddsSeq_def (ℓ m n : ℕ) : scCovAddsSeq ℓ m n = matMulAdds n m (ℓ + n) +
  diagSubAdds n + matMulAdds n (ℓ + n) (ℓ + n) + matMulAdds n (ℓ + n) n +
  matMulAdds n m m + matMulAdds n m n + matAddAdds n n := by rfl
/-- Step-wise `# Multiplies` for forward DSKF covariance update. -/
def fwdCovMulsSeq (_ℓ m n : ℕ) : ℕ := matMulMuls n m n
lemma fwdCovMulsSeq_def (ℓ m n : ℕ) : fwdCovMulsSeq ℓ m n = matMulMuls n m n := by rfl
/-- Step-wise `# Adds` for forward DSKF covariance update. -/
def fwdCovAddsSeq (_ℓ m n : ℕ) : ℕ := matMulAdds n m n + matAddAdds n n
lemma fwdCovAddsSeq_def (ℓ m n : ℕ) :
    fwdCovAddsSeq ℓ m n = matMulAdds n m n + matAddAdds n n := by rfl
/-- Step-wise `# Multiplies` for backward DSKF covariance update. -/
def bwdCovMulsSeq (_ℓ m n : ℕ) : ℕ := matMulMuls n m n + matMulMuls n n n +
  matMulMuls n n n + matMulMuls n m n + matMulMuls n n n + matMulMuls n m m + matMulMuls n m n
lemma bwdCovMulsSeq_def (ℓ m n : ℕ) : bwdCovMulsSeq ℓ m n = matMulMuls n m n +
  matMulMuls n n n + matMulMuls n n n + matMulMuls n m n + matMulMuls n n n +
  matMulMuls n m m + matMulMuls n m n := by rfl
/-- Step-wise `# Adds` for backward DSKF covariance update. -/
def bwdCovAddsSeq (_ℓ m n : ℕ) : ℕ := matMulAdds n m n + diagSubAdds n + matMulAdds n n n +
  matMulAdds n n n + matMulAdds n m n + matMulAdds n n n + matMulAdds n m m +
  matMulAdds n m n + 3 * matAddAdds n n
lemma bwdCovAddsSeq_def (ℓ m n : ℕ) : bwdCovAddsSeq ℓ m n = matMulAdds n m n + diagSubAdds n +
  matMulAdds n n n + matMulAdds n n n + matMulAdds n m n + matMulAdds n n n +
  matMulAdds n m m + matMulAdds n m n + 3 * matAddAdds n n := by rfl
/-- Total step-wise flops for SC. -/
def scTotalFlopsSeq (ℓ m n : ℕ) : ℕ := scGainMulsSeq ℓ m n + scStateMulsSeq ℓ m n +
  scCovMulsSeq ℓ m n + scGainAddsSeq ℓ m n + scStateAddsSeq ℓ m n + scCovAddsSeq ℓ m n
lemma scTotalFlopsSeq_def (ℓ m n : ℕ) : scTotalFlopsSeq ℓ m n = scGainMulsSeq ℓ m n +
  scStateMulsSeq ℓ m n + scCovMulsSeq ℓ m n + scGainAddsSeq ℓ m n + scStateAddsSeq ℓ m n +
  scCovAddsSeq ℓ m n := by rfl
/-- Total step-wise flops for forward DSKF. -/
def fwdTotalFlopsSeq (ℓ m n : ℕ) : ℕ := fwdGainMulsSeq ℓ m n + fwdStateMulsSeq ℓ m n +
  fwdCovMulsSeq ℓ m n + fwdGainAddsSeq ℓ m n + fwdStateAddsSeq ℓ m n + fwdCovAddsSeq ℓ m n
lemma fwdTotalFlopsSeq_def (ℓ m n : ℕ) : fwdTotalFlopsSeq ℓ m n = fwdGainMulsSeq ℓ m n +
  fwdStateMulsSeq ℓ m n + fwdCovMulsSeq ℓ m n + fwdGainAddsSeq ℓ m n + fwdStateAddsSeq ℓ m n +
  fwdCovAddsSeq ℓ m n := by rfl
/-- Total step-wise flops for backward DSKF. -/
def bwdTotalFlopsSeq (ℓ m n : ℕ) : ℕ := bwdGainMulsSeq ℓ m n + bwdStateMulsSeq ℓ m n +
  bwdCovMulsSeq ℓ m n + bwdGainAddsSeq ℓ m n + bwdStateAddsSeq ℓ m n + bwdCovAddsSeq ℓ m n
lemma bwdTotalFlopsSeq_def (ℓ m n : ℕ) : bwdTotalFlopsSeq ℓ m n = bwdGainMulsSeq ℓ m n +
  bwdStateMulsSeq ℓ m n + bwdCovMulsSeq ℓ m n + bwdGainAddsSeq ℓ m n + bwdStateAddsSeq ℓ m n +
  bwdCovAddsSeq ℓ m n := by rfl

/-- Closed-form polynomial for SC Kalman gain `# Multiplies` (Table 1). -/
def scGainMuls (ℓ m n : ℕ) : ℤ := (ℓ : ℤ) ^ 2 * m + (ℓ : ℤ) * m ^ 2 +
  2 * ℓ * m * n + (ℓ : ℤ) * n ^ 2 + (m : ℤ) ^ 3 + 2 * m ^ 2 * n + (m : ℤ) * n ^ 2
lemma scGainMuls_def (ℓ m n : ℕ) : scGainMuls ℓ m n = (ℓ : ℤ) ^ 2 * m + (ℓ : ℤ) * m ^ 2 +
  2 * ℓ * m * n + (ℓ : ℤ) * n ^ 2 + (m : ℤ) ^ 3 + 2 * m ^ 2 * n + (m : ℤ) * n ^ 2 := by rfl
/-- Closed-form polynomial for SC Kalman gain `# Adds` (Table 1). -/
def scGainAdds (ℓ m n : ℕ) : ℤ := (ℓ : ℤ) ^ 2 * m + (ℓ : ℤ) * m ^ 2 + 2 * ℓ * m * n -
  (ℓ : ℤ) * m + (ℓ : ℤ) * n ^ 2 - (ℓ : ℤ) * n + (m : ℤ) ^ 3 + 2 * m ^ 2 * n +
  (m : ℤ) * n ^ 2 - 2 * m * n
lemma scGainAdds_def (ℓ m n : ℕ) : scGainAdds ℓ m n = (ℓ : ℤ) ^ 2 * m + (ℓ : ℤ) * m ^ 2 +
  2 * ℓ * m * n - (ℓ : ℤ) * m + (ℓ : ℤ) * n ^ 2 - (ℓ : ℤ) * n + (m : ℤ) ^ 3 +
  2 * m ^ 2 * n + (m : ℤ) * n ^ 2 - 2 * m * n := by rfl
/-- Closed-form polynomial for forward DSKF Kalman gain `# Multiplies` (Table 1). -/
def fwdGainMuls (ℓ m n : ℕ) : ℤ :=
  (ℓ : ℤ) * m ^ 2 + (ℓ : ℤ) * m * n + (m : ℤ) ^ 3 + 3 * m ^ 2 * n + 2 * m * n ^ 2
lemma fwdGainMuls_def (ℓ m n : ℕ) : fwdGainMuls ℓ m n =
  (ℓ : ℤ) * m ^ 2 + (ℓ : ℤ) * m * n + (m : ℤ) ^ 3 + 3 * m ^ 2 * n + 2 * m * n ^ 2 := by rfl
/-- Closed-form polynomial for forward DSKF Kalman gain `# Adds` (Table 1). -/
def fwdGainAdds (ℓ m n : ℕ) : ℤ :=
  (ℓ : ℤ) * m ^ 2 + (ℓ : ℤ) * m * n + (m : ℤ) ^ 3 + 3 * m ^ 2 * n + 2 * m * n ^ 2 - 3 * m * n
lemma fwdGainAdds_def (ℓ m n : ℕ) : fwdGainAdds ℓ m n = (ℓ : ℤ) * m ^ 2 + (ℓ : ℤ) * m * n +
  (m : ℤ) ^ 3 + 3 * m ^ 2 * n + 2 * m * n ^ 2 - 3 * m * n := by rfl
/-- Closed-form polynomial for backward DSKF Kalman gain `# Multiplies` (Table 1). -/
def bwdGainMuls (ℓ m n : ℕ) : ℤ :=
  (ℓ : ℤ) * m * n + (m : ℤ) ^ 3 + 4 * m ^ 2 * n + 2 * m * n ^ 2 + (n : ℤ) ^ 3
lemma bwdGainMuls_def (ℓ m n : ℕ) : bwdGainMuls ℓ m n =
  (ℓ : ℤ) * m * n + (m : ℤ) ^ 3 + 4 * m ^ 2 * n + 2 * m * n ^ 2 + (n : ℤ) ^ 3 := by rfl
/-- Closed-form polynomial for backward DSKF Kalman gain `# Adds` (Table 1). -/
def bwdGainAdds (ℓ m n : ℕ) : ℤ := (ℓ : ℤ) * m * n + (m : ℤ) ^ 3 +
  4 * m ^ 2 * n + (m : ℤ) ^ 2 + 2 * m * n ^ 2 - 2 * m * n + (n : ℤ) ^ 3
lemma bwdGainAdds_def (ℓ m n : ℕ) : bwdGainAdds ℓ m n = (ℓ : ℤ) * m * n + (m : ℤ) ^ 3 +
  4 * m ^ 2 * n + (m : ℤ) ^ 2 + 2 * m * n ^ 2 - 2 * m * n + (n : ℤ) ^ 3 := by rfl
/-- Closed-form polynomial for SC state update `# Multiplies` (Table 1). -/
def scStateMuls (ℓ m n : ℕ) : ℤ := (ℓ : ℤ) * m + 2 * m * n
lemma scStateMuls_def (ℓ m n : ℕ) : scStateMuls ℓ m n = (ℓ : ℤ) * m + 2 * m * n := by rfl
/-- Closed-form polynomial for SC state update `# Adds` (Table 1). -/
def scStateAdds (ℓ m n : ℕ) : ℤ := (ℓ : ℤ) * m + 2 * m * n
lemma scStateAdds_def (ℓ m n : ℕ) : scStateAdds ℓ m n = (ℓ : ℤ) * m + 2 * m * n := by rfl
/-- Closed-form polynomial for forward DSKF state update `# Multiplies` (Table 1). -/
def fwdStateMuls (ℓ m n : ℕ) : ℤ := (ℓ : ℤ) * m + 2 * m * n
lemma fwdStateMuls_def (ℓ m n : ℕ) : fwdStateMuls ℓ m n = (ℓ : ℤ) * m + 2 * m * n := by rfl
/-- Closed-form polynomial for forward DSKF state update `# Adds` (Table 1). -/
def fwdStateAdds (ℓ m n : ℕ) : ℤ := (ℓ : ℤ) * m + 2 * m * n
lemma fwdStateAdds_def (ℓ m n : ℕ) : fwdStateAdds ℓ m n = (ℓ : ℤ) * m + 2 * m * n := by rfl
/-- Closed-form polynomial for backward DSKF state update `# Multiplies` (Table 1). -/
def bwdStateMuls (ℓ m n : ℕ) : ℤ := (ℓ : ℤ) * m + 2 * m * n
lemma bwdStateMuls_def (ℓ m n : ℕ) : bwdStateMuls ℓ m n = (ℓ : ℤ) * m + 2 * m * n := by rfl
/-- Closed-form polynomial for backward DSKF state update `# Adds` (Table 1). -/
def bwdStateAdds (ℓ m n : ℕ) : ℤ := (ℓ : ℤ) * m + 2 * m * n
lemma bwdStateAdds_def (ℓ m n : ℕ) : bwdStateAdds ℓ m n = (ℓ : ℤ) * m + 2 * m * n := by rfl
/-- Closed-form polynomial for SC covariance update `# Multiplies` (Table 1). -/
def scCovMuls (ℓ m n : ℕ) : ℤ := (ℓ : ℤ) ^ 2 * n +
  (ℓ : ℤ) * m * n + 3 * ℓ * n ^ 2 + (m : ℤ) ^ 2 * n + 2 * m * n ^ 2 + 2 * n ^ 3
lemma scCovMuls_def (ℓ m n : ℕ) : scCovMuls ℓ m n = (ℓ : ℤ) ^ 2 * n +
  (ℓ : ℤ) * m * n + 3 * ℓ * n ^ 2 + (m : ℤ) ^ 2 * n + 2 * m * n ^ 2 + 2 * n ^ 3 := by rfl
/-- Exact operation-count polynomial for SC covariance update `# Adds` (`-3 n^2 + n`). -/
def exactScCovAdds (ℓ m n : ℕ) : ℤ := (ℓ : ℤ) ^ 2 * n + (ℓ : ℤ) * m * n + 3 * ℓ * n ^ 2 -
  2 * ℓ * n + (m : ℤ) ^ 2 * n + 2 * m * n ^ 2 - (m : ℤ) * n + 2 * n ^ 3 - 3 * n ^ 2 + n
lemma exactScCovAdds_def (ℓ m n : ℕ) : exactScCovAdds ℓ m n = (ℓ : ℤ) ^ 2 * n +
  (ℓ : ℤ) * m * n + 3 * ℓ * n ^ 2 - 2 * ℓ * n + (m : ℤ) ^ 2 * n + 2 * m * n ^ 2 -
  (m : ℤ) * n + 2 * n ^ 3 - 3 * n ^ 2 + n := by rfl
/-- Printed Table 1 polynomial for SC covariance update `# Adds` (`-2 n^2 + n`). -/
def printedScCovAdds (ℓ m n : ℕ) : ℤ := (ℓ : ℤ) ^ 2 * n + (ℓ : ℤ) * m * n + 3 * ℓ * n ^ 2 -
  2 * ℓ * n + (m : ℤ) ^ 2 * n + 2 * m * n ^ 2 - (m : ℤ) * n + 2 * n ^ 3 - 2 * n ^ 2 + n
lemma printedScCovAdds_def (ℓ m n : ℕ) : printedScCovAdds ℓ m n = (ℓ : ℤ) ^ 2 * n +
  (ℓ : ℤ) * m * n + 3 * ℓ * n ^ 2 - 2 * ℓ * n + (m : ℤ) ^ 2 * n + 2 * m * n ^ 2 -
  (m : ℤ) * n + 2 * n ^ 3 - 2 * n ^ 2 + n := by rfl
/-- Closed-form polynomial for forward DSKF covariance update `# Multiplies` (Table 1). -/
def fwdCovMuls (_ℓ m n : ℕ) : ℤ := (m : ℤ) * n ^ 2
lemma fwdCovMuls_def (ℓ m n : ℕ) : fwdCovMuls ℓ m n = (m : ℤ) * n ^ 2 := by rfl
/-- Closed-form polynomial for forward DSKF covariance update `# Adds` (Table 1). -/
def fwdCovAdds (_ℓ m n : ℕ) : ℤ := (m : ℤ) * n ^ 2
lemma fwdCovAdds_def (ℓ m n : ℕ) : fwdCovAdds ℓ m n = (m : ℤ) * n ^ 2 := by rfl
/-- Closed-form polynomial for backward DSKF covariance update `# Multiplies` (Table 1). -/
def bwdCovMuls (_ℓ m n : ℕ) : ℤ := (m : ℤ) ^ 2 * n + 3 * m * n ^ 2 + 3 * n ^ 3
lemma bwdCovMuls_def (ℓ m n : ℕ) :
    bwdCovMuls ℓ m n = (m : ℤ) ^ 2 * n + 3 * m * n ^ 2 + 3 * n ^ 3 := by rfl
/-- Closed-form polynomial for backward DSKF covariance update `# Adds` (Table 1). -/
def bwdCovAdds (_ℓ m n : ℕ) : ℤ :=
  (m : ℤ) ^ 2 * n + 3 * m * n ^ 2 - (m : ℤ) * n + 3 * n ^ 3 - 3 * n ^ 2 + n
lemma bwdCovAdds_def (ℓ m n : ℕ) : bwdCovAdds ℓ m n =
    (m : ℤ) ^ 2 * n + 3 * m * n ^ 2 - (m : ℤ) * n + 3 * n ^ 3 - 3 * n ^ 2 + n := by rfl
/-- Exact total flop polynomial for SC (`-3 n^2 + n`). -/
def exactScTotalFlops (ℓ m n : ℕ) : ℤ := 2 * (ℓ : ℤ) ^ 2 * m + 2 * ℓ ^ 2 * n +
  2 * ℓ * m ^ 2 + 6 * ℓ * m * n + (ℓ : ℤ) * m + 8 * ℓ * n ^ 2 - 3 * ℓ * n + 2 * m ^ 3 +
  6 * m ^ 2 * n + 6 * m * n ^ 2 + (m : ℤ) * n + 4 * n ^ 3 - 3 * n ^ 2 + n
lemma exactScTotalFlops_def (ℓ m n : ℕ) : exactScTotalFlops ℓ m n = 2 * (ℓ : ℤ) ^ 2 * m +
  2 * ℓ ^ 2 * n + 2 * ℓ * m ^ 2 + 6 * ℓ * m * n + (ℓ : ℤ) * m + 8 * ℓ * n ^ 2 - 3 * ℓ * n +
  2 * m ^ 3 + 6 * m ^ 2 * n + 6 * m * n ^ 2 + (m : ℤ) * n + 4 * n ^ 3 - 3 * n ^ 2 + n := by rfl
/-- Printed Table 1 total flop polynomial for SC (`-2 n^2 + n`). -/
def printedScTotalFlops (ℓ m n : ℕ) : ℤ := 2 * (ℓ : ℤ) ^ 2 * m + 2 * ℓ ^ 2 * n +
  2 * ℓ * m ^ 2 + 6 * ℓ * m * n + (ℓ : ℤ) * m + 8 * ℓ * n ^ 2 - 3 * ℓ * n + 2 * m ^ 3 +
  6 * m ^ 2 * n + 6 * m * n ^ 2 + (m : ℤ) * n + 4 * n ^ 3 - 2 * n ^ 2 + n
lemma printedScTotalFlops_def (ℓ m n : ℕ) : printedScTotalFlops ℓ m n = 2 * (ℓ : ℤ) ^ 2 * m +
  2 * ℓ ^ 2 * n + 2 * ℓ * m ^ 2 + 6 * ℓ * m * n + (ℓ : ℤ) * m + 8 * ℓ * n ^ 2 - 3 * ℓ * n +
  2 * m ^ 3 + 6 * m ^ 2 * n + 6 * m * n ^ 2 + (m : ℤ) * n + 4 * n ^ 3 - 2 * n ^ 2 + n := by rfl
/-- Closed-form total flop polynomial for forward DSKF (Table 1). -/
def fwdTotalFlops (ℓ m n : ℕ) : ℤ := 2 * (ℓ : ℤ) * m ^ 2 +
  2 * ℓ * m * n + 2 * ℓ * m + 2 * m ^ 3 + 6 * m ^ 2 * n + 6 * m * n ^ 2 + (m : ℤ) * n
lemma fwdTotalFlops_def (ℓ m n : ℕ) : fwdTotalFlops ℓ m n = 2 * (ℓ : ℤ) * m ^ 2 +
  2 * ℓ * m * n + 2 * ℓ * m + 2 * m ^ 3 + 6 * m ^ 2 * n + 6 * m * n ^ 2 + (m : ℤ) * n := by rfl
/-- Closed-form total flop polynomial for backward DSKF (Table 1). -/
def bwdTotalFlops (ℓ m n : ℕ) : ℤ := 2 * (ℓ : ℤ) * m * n + 2 * ℓ * m + 2 * m ^ 3 +
  10 * m ^ 2 * n + (m : ℤ) ^ 2 + 10 * m * n ^ 2 + (m : ℤ) * n + 8 * n ^ 3 - 3 * n ^ 2 + n
lemma bwdTotalFlops_def (ℓ m n : ℕ) : bwdTotalFlops ℓ m n = 2 * (ℓ : ℤ) * m * n + 2 * ℓ * m +
  2 * m ^ 3 + 10 * m ^ 2 * n + (m : ℤ) ^ 2 + 10 * m * n ^ 2 + (m : ℤ) * n +
  8 * n ^ 3 - 3 * n ^ 2 + n := by rfl

theorem scGainMulsSeq_eq (ℓ m n : ℕ) : (scGainMulsSeq ℓ m n : ℤ) = scGainMuls ℓ m n := by
  rw [scGainMulsSeq_def, scGainMuls_def]; simp; ring
theorem scGainAddsSeq_eq (ℓ m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (scGainAddsSeq ℓ m n : ℤ) = scGainAdds ℓ m n := by
  have hln : 1 ≤ ℓ + n := by omega
  rw [scGainAddsSeq_def, scGainAdds_def]
  simp only [Nat.cast_add, matMulAdds_cast _ _ _ hn, matMulAdds_cast _ _ _ hln,
    matMulAdds_cast _ _ _ hm]
  simp only [matAddAdds_apply, matInvAdds_apply]; push_cast; ring
theorem fwdGainMulsSeq_eq (ℓ m n : ℕ) : (fwdGainMulsSeq ℓ m n : ℤ) = fwdGainMuls ℓ m n := by
  rw [fwdGainMulsSeq_def, fwdGainMuls_def]; simp; ring
theorem fwdGainAddsSeq_eq (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (fwdGainAddsSeq ℓ m n : ℤ) = fwdGainAdds ℓ m n := by
  rw [fwdGainAddsSeq_def, fwdGainAdds_def]
  simp only [Nat.cast_add, matMulAdds_cast _ _ _ hn, matMulAdds_cast _ _ _ hℓ,
    matMulAdds_cast _ _ _ hm]
  simp only [matAddAdds_apply, matInvAdds_apply]; push_cast; ring
theorem bwdGainMulsSeq_eq (ℓ m n : ℕ) : (bwdGainMulsSeq ℓ m n : ℤ) = bwdGainMuls ℓ m n := by
  rw [bwdGainMulsSeq_def, bwdGainMuls_def]; simp; ring
theorem bwdGainAddsSeq_eq (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (bwdGainAddsSeq ℓ m n : ℤ) = bwdGainAdds ℓ m n := by
  rw [bwdGainAddsSeq_def, bwdGainAdds_def]
  simp only [Nat.cast_add, matMulAdds_cast _ _ _ hℓ, matMulAdds_cast _ _ _ hn,
    matMulAdds_cast _ _ _ hm]
  simp only [matAddAdds_apply, matInvAdds_apply]; push_cast; ring
theorem scStateMulsSeq_eq (ℓ m n : ℕ) : (scStateMulsSeq ℓ m n : ℤ) = scStateMuls ℓ m n := by
  rw [scStateMulsSeq_def, scStateMuls_def]; simp; ring
theorem scStateAddsSeq_eq (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (scStateAddsSeq ℓ m n : ℤ) = scStateAdds ℓ m n := by
  rw [scStateAddsSeq_def, scStateAdds_def]
  simp only [Nat.cast_add, matMulAdds_cast _ _ _ hℓ, matMulAdds_cast _ _ _ hn,
    matMulAdds_cast _ _ _ hm]
  simp only [matAddAdds_apply]; push_cast; ring
theorem fwdStateMulsSeq_eq (ℓ m n : ℕ) : (fwdStateMulsSeq ℓ m n : ℤ) = fwdStateMuls ℓ m n := by
  rw [fwdStateMulsSeq_def, fwdStateMuls_def]; simp; ring
theorem fwdStateAddsSeq_eq (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (fwdStateAddsSeq ℓ m n : ℤ) = fwdStateAdds ℓ m n := by
  rw [fwdStateAddsSeq_def, fwdStateAdds_def]
  simp only [Nat.cast_add, matMulAdds_cast _ _ _ hℓ, matMulAdds_cast _ _ _ hn,
    matMulAdds_cast _ _ _ hm]
  simp only [matAddAdds_apply]; push_cast; ring
theorem bwdStateMulsSeq_eq (ℓ m n : ℕ) : (bwdStateMulsSeq ℓ m n : ℤ) = bwdStateMuls ℓ m n := by
  rw [bwdStateMulsSeq_def, bwdStateMuls_def]; simp; ring
theorem bwdStateAddsSeq_eq (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (bwdStateAddsSeq ℓ m n : ℤ) = bwdStateAdds ℓ m n := by
  rw [bwdStateAddsSeq_def, bwdStateAdds_def]
  simp only [Nat.cast_add, matMulAdds_cast _ _ _ hℓ, matMulAdds_cast _ _ _ hn,
    matMulAdds_cast _ _ _ hm]
  simp only [matAddAdds_apply]; push_cast; ring
theorem scCovMulsSeq_eq (ℓ m n : ℕ) : (scCovMulsSeq ℓ m n : ℤ) = scCovMuls ℓ m n := by
  rw [scCovMulsSeq_def, scCovMuls_def]; simp; ring
theorem scCovAddsSeq_eq (ℓ m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (scCovAddsSeq ℓ m n : ℤ) = exactScCovAdds ℓ m n := by
  have hln : 1 ≤ ℓ + n := by omega
  rw [scCovAddsSeq_def, exactScCovAdds_def]
  simp only [Nat.cast_add, matMulAdds_cast _ _ _ hm, matMulAdds_cast _ _ _ hln]
  simp only [matAddAdds_apply, diagSubAdds_apply]; push_cast; ring
theorem fwdCovMulsSeq_eq (ℓ m n : ℕ) : (fwdCovMulsSeq ℓ m n : ℤ) = fwdCovMuls ℓ m n := by
  rw [fwdCovMulsSeq_def, fwdCovMuls_def]; simp; ring
theorem fwdCovAddsSeq_eq (ℓ m n : ℕ) (hm : 1 ≤ m) :
    (fwdCovAddsSeq ℓ m n : ℤ) = fwdCovAdds ℓ m n := by
  rw [fwdCovAddsSeq_def, fwdCovAdds_def]
  simp only [Nat.cast_add, matMulAdds_cast _ _ _ hm]
  simp only [matAddAdds_apply]; push_cast; ring
theorem bwdCovMulsSeq_eq (ℓ m n : ℕ) : (bwdCovMulsSeq ℓ m n : ℤ) = bwdCovMuls ℓ m n := by
  rw [bwdCovMulsSeq_def, bwdCovMuls_def]; simp; ring
theorem bwdCovAddsSeq_eq (ℓ m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (bwdCovAddsSeq ℓ m n : ℤ) = bwdCovAdds ℓ m n := by
  rw [bwdCovAddsSeq_def, bwdCovAdds_def]
  simp only [Nat.cast_add, matMulAdds_cast _ _ _ hm, matMulAdds_cast _ _ _ hn]
  simp only [matAddAdds_apply, diagSubAdds_apply]; push_cast; ring
theorem exactScTotalFlops_eq_colSum (ℓ m n : ℕ) : exactScTotalFlops ℓ m n = scGainMuls ℓ m n +
    scStateMuls ℓ m n + scCovMuls ℓ m n + scGainAdds ℓ m n + scStateAdds ℓ m n +
    exactScCovAdds ℓ m n := by
  rw [exactScTotalFlops_def, scGainMuls_def, scStateMuls_def, scCovMuls_def, scGainAdds_def,
    scStateAdds_def, exactScCovAdds_def]; ring
theorem printedScTotalFlops_eq_colSum (ℓ m n : ℕ) : printedScTotalFlops ℓ m n = scGainMuls ℓ m n +
    scStateMuls ℓ m n + scCovMuls ℓ m n + scGainAdds ℓ m n + scStateAdds ℓ m n +
    printedScCovAdds ℓ m n := by
  rw [printedScTotalFlops_def, scGainMuls_def, scStateMuls_def, scCovMuls_def, scGainAdds_def,
    scStateAdds_def, printedScCovAdds_def]; ring
theorem fwdTotalFlops_eq_colSum (ℓ m n : ℕ) : fwdTotalFlops ℓ m n = fwdGainMuls ℓ m n +
    fwdStateMuls ℓ m n + fwdCovMuls ℓ m n + fwdGainAdds ℓ m n + fwdStateAdds ℓ m n +
    fwdCovAdds ℓ m n := by
  rw [fwdTotalFlops_def, fwdGainMuls_def, fwdStateMuls_def, fwdCovMuls_def, fwdGainAdds_def,
    fwdStateAdds_def, fwdCovAdds_def]; ring
theorem bwdTotalFlops_eq_colSum (ℓ m n : ℕ) : bwdTotalFlops ℓ m n = bwdGainMuls ℓ m n +
    bwdStateMuls ℓ m n + bwdCovMuls ℓ m n + bwdGainAdds ℓ m n + bwdStateAdds ℓ m n +
    bwdCovAdds ℓ m n := by
  rw [bwdTotalFlops_def, bwdGainMuls_def, bwdStateMuls_def, bwdCovMuls_def, bwdGainAdds_def,
    bwdStateAdds_def, bwdCovAdds_def]; ring
theorem scTotalFlopsSeq_eq (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (scTotalFlopsSeq ℓ m n : ℤ) = exactScTotalFlops ℓ m n := by
  rw [scTotalFlopsSeq_def]; simp only [Nat.cast_add, scGainMulsSeq_eq, scStateMulsSeq_eq,
    scCovMulsSeq_eq, scGainAddsSeq_eq _ _ _ hm hn, scStateAddsSeq_eq _ _ _ hℓ hm hn,
    scCovAddsSeq_eq _ _ _ hm hn]; exact (exactScTotalFlops_eq_colSum ℓ m n).symm
theorem fwdTotalFlopsSeq_eq (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (fwdTotalFlopsSeq ℓ m n : ℤ) = fwdTotalFlops ℓ m n := by
  rw [fwdTotalFlopsSeq_def]; simp only [Nat.cast_add, fwdGainMulsSeq_eq, fwdStateMulsSeq_eq,
    fwdCovMulsSeq_eq, fwdGainAddsSeq_eq _ _ _ hℓ hm hn, fwdStateAddsSeq_eq _ _ _ hℓ hm hn,
    fwdCovAddsSeq_eq _ _ _ hm]; exact (fwdTotalFlops_eq_colSum ℓ m n).symm
theorem bwdTotalFlopsSeq_eq (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (bwdTotalFlopsSeq ℓ m n : ℤ) = bwdTotalFlops ℓ m n := by
  rw [bwdTotalFlopsSeq_def]; simp only [Nat.cast_add, bwdGainMulsSeq_eq, bwdStateMulsSeq_eq,
    bwdCovMulsSeq_eq, bwdGainAddsSeq_eq _ _ _ hℓ hm hn, bwdStateAddsSeq_eq _ _ _ hℓ hm hn,
    bwdCovAddsSeq_eq _ _ _ hm hn]; exact (bwdTotalFlops_eq_colSum ℓ m n).symm
/-- Printed Table 1 SC covariance `# Adds` exceeds the exact count by `n ^ 2`. -/
theorem printedScCovAdds_sub_exactScCovAdds (ℓ m n : ℕ) :
    printedScCovAdds ℓ m n - exactScCovAdds ℓ m n = (n : ℤ) ^ 2 := by
  rw [printedScCovAdds_def, exactScCovAdds_def]; ring
/-- Printed Table 1 SC `Total Flops` exceeds the exact count by `n ^ 2`. -/
theorem printedScTotalFlops_sub_exactScTotalFlops (ℓ m n : ℕ) :
    printedScTotalFlops ℓ m n - exactScTotalFlops ℓ m n = (n : ℤ) ^ 2 := by
  rw [printedScTotalFlops_def, exactScTotalFlops_def]; ring
theorem fwdTotalFlops_pos (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    0 < fwdTotalFlops ℓ m n := by
  have ⟨hℓz, hmz, hnz⟩ : (0 : ℤ) < ℓ ∧ (0 : ℤ) < m ∧ (0 : ℤ) < n := by omega
  rw [fwdTotalFlops_def]; positivity
theorem bwdTotalFlops_pos (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    0 < bwdTotalFlops ℓ m n := by
  have hid : bwdTotalFlops ℓ m n = 2 * (ℓ : ℤ) * m * n + 2 * ℓ * m + 2 * m ^ 3 + 10 * m ^ 2 * n +
      (m : ℤ) ^ 2 + 10 * m * n ^ 2 + (m : ℤ) * n +
      (n : ℤ) * (8 * ((n : ℤ) - 1) ^ 2 + 13 * ((n : ℤ) - 1) + 6) := by
    rw [bwdTotalFlops_def]; ring
  have ⟨hℓz, hmz, hnz, hn1⟩ :
      (0 : ℤ) < ℓ ∧ (0 : ℤ) < m ∧ (0 : ℤ) < n ∧ (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
  rw [hid]; positivity

end ArithmeticComplexity

/-! ### 3. Table 2: Memory Sequences and Closed-Form Polynomials -/

section MemoryAllocation

/-- Step-wise float memory for SC Kalman gain. -/
def scGainMemSeq (ℓ m n : ℕ) : ℕ := matMem m (ℓ + n) + 3 * matMem n ℓ +
  matMem n n + matMem m (ℓ + n) + 2 * matMem m m + dgetriMem m + matMem n m
lemma scGainMemSeq_def (ℓ m n : ℕ) : scGainMemSeq ℓ m n = matMem m (ℓ + n) +
  3 * matMem n ℓ + matMem n n + matMem m (ℓ + n) + 2 * matMem m m + dgetriMem m +
  matMem n m := by rfl
/-- Step-wise float memory for forward DSKF Kalman gain. -/
def fwdGainMemSeq (ℓ m n : ℕ) : ℕ :=
  matMem m ℓ + matMem n ℓ + matMem n n + 6 * matMem m n + 4 * matMem m m + dgetriMem m
lemma fwdGainMemSeq_def (ℓ m n : ℕ) : fwdGainMemSeq ℓ m n =
  matMem m ℓ + matMem n ℓ + matMem n n + 6 * matMem m n + 4 * matMem m m + dgetriMem m := by rfl
/-- Step-wise float memory for backward DSKF Kalman gain. -/
def bwdGainMemSeq (ℓ m n : ℕ) : ℕ := matMem m ℓ +
  2 * matMem n n + dgetriMem n + 5 * matMem m n + 4 * matMem m m + dgetriMem m
lemma bwdGainMemSeq_def (ℓ m n : ℕ) : bwdGainMemSeq ℓ m n = matMem m ℓ +
  2 * matMem n n + dgetriMem n + 5 * matMem m n + 4 * matMem m m + dgetriMem m := by rfl
/-- Step-wise float memory for SC state update. -/
def scStateMemSeq (ℓ m n : ℕ) : ℕ := matMem (ℓ + n) 1 + matMem m 1 + matMem m 1 + matMem n 1
lemma scStateMemSeq_def (ℓ m n : ℕ) :
    scStateMemSeq ℓ m n = matMem (ℓ + n) 1 + matMem m 1 + matMem m 1 + matMem n 1 := by rfl
/-- Step-wise float memory for forward DSKF state update. -/
def fwdStateMemSeq (_ℓ m n : ℕ) : ℕ := 3 * matMem m 1 + matMem n 1
lemma fwdStateMemSeq_def (ℓ m n : ℕ) : fwdStateMemSeq ℓ m n = 3 * matMem m 1 + matMem n 1 := by rfl
/-- Step-wise float memory for backward DSKF state update. -/
def bwdStateMemSeq (_ℓ m n : ℕ) : ℕ := 3 * matMem m 1 + matMem n 1
lemma bwdStateMemSeq_def (ℓ m n : ℕ) : bwdStateMemSeq ℓ m n = 3 * matMem m 1 + matMem n 1 := by rfl
/-- Step-wise float memory for SC covariance update. -/
def scCovMemSeq (ℓ m n : ℕ) : ℕ :=
  matMem n (ℓ + n) + eyeMem + matMem n (ℓ + n) + matMem n n + matMem n m + matMem n n
lemma scCovMemSeq_def (ℓ m n : ℕ) : scCovMemSeq ℓ m n = matMem n (ℓ + n) +
  eyeMem + matMem n (ℓ + n) + matMem n n + matMem n m + matMem n n := by rfl
/-- Step-wise float memory for forward DSKF covariance update. -/
def fwdCovMemSeq (_ℓ _m n : ℕ) : ℕ := matMem n n + matMem n n
lemma fwdCovMemSeq_def (ℓ m n : ℕ) : fwdCovMemSeq ℓ m n = matMem n n + matMem n n := by rfl
/-- Step-wise float memory for backward DSKF covariance update. -/
def bwdCovMemSeq (_ℓ m n : ℕ) : ℕ := matMem n n + eyeMem + 5 * matMem n n + matMem n m
lemma bwdCovMemSeq_def (ℓ m n : ℕ) :
    bwdCovMemSeq ℓ m n = matMem n n + eyeMem + 5 * matMem n n + matMem n m := by rfl
/-- Total step-wise float memory for SC. -/
def scTotalMemSeq (ℓ m n : ℕ) : ℕ := scGainMemSeq ℓ m n + scStateMemSeq ℓ m n + scCovMemSeq ℓ m n
lemma scTotalMemSeq_def (ℓ m n : ℕ) :
    scTotalMemSeq ℓ m n = scGainMemSeq ℓ m n + scStateMemSeq ℓ m n + scCovMemSeq ℓ m n := by rfl
/-- Total step-wise float memory for forward DSKF. -/
def fwdTotalMemSeq (ℓ m n : ℕ) : ℕ :=
  fwdGainMemSeq ℓ m n + fwdStateMemSeq ℓ m n + fwdCovMemSeq ℓ m n
lemma fwdTotalMemSeq_def (ℓ m n : ℕ) : fwdTotalMemSeq ℓ m n =
  fwdGainMemSeq ℓ m n + fwdStateMemSeq ℓ m n + fwdCovMemSeq ℓ m n := by rfl
/-- Total step-wise float memory for backward DSKF. -/
def bwdTotalMemSeq (ℓ m n : ℕ) : ℕ :=
  bwdGainMemSeq ℓ m n + bwdStateMemSeq ℓ m n + bwdCovMemSeq ℓ m n
lemma bwdTotalMemSeq_def (ℓ m n : ℕ) : bwdTotalMemSeq ℓ m n =
  bwdGainMemSeq ℓ m n + bwdStateMemSeq ℓ m n + bwdCovMemSeq ℓ m n := by rfl
/-- Closed-form memory polynomial for SC Kalman gain (Table 2). -/
def scGainMem (ℓ m n : ℕ) : ℤ :=
  2 * (ℓ : ℤ) * m + 3 * ℓ * n + 2 * m ^ 2 + 3 * m * n + 2 * m + (n : ℤ) ^ 2
lemma scGainMem_def (ℓ m n : ℕ) : scGainMem ℓ m n =
  2 * (ℓ : ℤ) * m + 3 * ℓ * n + 2 * m ^ 2 + 3 * m * n + 2 * m + (n : ℤ) ^ 2 := by rfl
/-- Closed-form memory polynomial for forward DSKF Kalman gain (Table 2). -/
def fwdGainMem (ℓ m n : ℕ) : ℤ :=
  (ℓ : ℤ) * m + (ℓ : ℤ) * n + 4 * m ^ 2 + 6 * m * n + 2 * m + (n : ℤ) ^ 2
lemma fwdGainMem_def (ℓ m n : ℕ) : fwdGainMem ℓ m n =
  (ℓ : ℤ) * m + (ℓ : ℤ) * n + 4 * m ^ 2 + 6 * m * n + 2 * m + (n : ℤ) ^ 2 := by rfl
/-- Closed-form memory polynomial for backward DSKF Kalman gain (Table 2). -/
def bwdGainMem (ℓ m n : ℕ) : ℤ := (ℓ : ℤ) * m + 4 * m ^ 2 + 5 * m * n + 2 * m + 2 * n ^ 2 + 2 * n
lemma bwdGainMem_def (ℓ m n : ℕ) : bwdGainMem ℓ m n =
  (ℓ : ℤ) * m + 4 * m ^ 2 + 5 * m * n + 2 * m + 2 * n ^ 2 + 2 * n := by rfl
/-- Closed-form memory polynomial for SC state update (Table 2). -/
def scStateMem (ℓ m n : ℕ) : ℤ := (ℓ : ℤ) + 2 * m + 2 * n
lemma scStateMem_def (ℓ m n : ℕ) : scStateMem ℓ m n = (ℓ : ℤ) + 2 * m + 2 * n := by rfl
/-- Closed-form memory polynomial for forward DSKF state update (Table 2). -/
def fwdStateMem (_ℓ m n : ℕ) : ℤ := 3 * (m : ℤ) + n
lemma fwdStateMem_def (ℓ m n : ℕ) : fwdStateMem ℓ m n = 3 * (m : ℤ) + n := by rfl
/-- Closed-form memory polynomial for backward DSKF state update (Table 2). -/
def bwdStateMem (_ℓ m n : ℕ) : ℤ := 3 * (m : ℤ) + n
lemma bwdStateMem_def (ℓ m n : ℕ) : bwdStateMem ℓ m n = 3 * (m : ℤ) + n := by rfl
/-- Closed-form memory polynomial for SC covariance update (Table 2). -/
def scCovMem (ℓ m n : ℕ) : ℤ := 2 * (ℓ : ℤ) * n + (m : ℤ) * n + 4 * n ^ 2 + 1
lemma scCovMem_def (ℓ m n : ℕ) :
    scCovMem ℓ m n = 2 * (ℓ : ℤ) * n + (m : ℤ) * n + 4 * n ^ 2 + 1 := by rfl
/-- Closed-form memory polynomial for forward DSKF covariance update (Table 2). -/
def fwdCovMem (_ℓ _m n : ℕ) : ℤ := 2 * (n : ℤ) ^ 2
lemma fwdCovMem_def (ℓ m n : ℕ) : fwdCovMem ℓ m n = 2 * (n : ℤ) ^ 2 := by rfl
/-- Closed-form memory polynomial for backward DSKF covariance update (Table 2). -/
def bwdCovMem (_ℓ m n : ℕ) : ℤ := (m : ℤ) * n + 6 * n ^ 2 + 1
lemma bwdCovMem_def (ℓ m n : ℕ) : bwdCovMem ℓ m n = (m : ℤ) * n + 6 * n ^ 2 + 1 := by rfl
/-- Exact total memory polynomial for SC (column sum including `+ 1`). -/
def exactScTotalMem (ℓ m n : ℕ) : ℤ := 2 * (ℓ : ℤ) * m + 5 * ℓ * n +
  ℓ + 2 * m ^ 2 + 4 * m * n + 4 * m + 5 * n ^ 2 + 2 * n + 1
lemma exactScTotalMem_def (ℓ m n : ℕ) : exactScTotalMem ℓ m n = 2 * (ℓ : ℤ) * m +
  5 * ℓ * n + ℓ + 2 * m ^ 2 + 4 * m * n + 4 * m + 5 * n ^ 2 + 2 * n + 1 := by rfl
/-- Printed Table 2 total memory polynomial for SC (omitting `\scTotmemThree = +1`). -/
def printedScTotalMem (ℓ m n : ℕ) : ℤ :=
  2 * (ℓ : ℤ) * m + 5 * ℓ * n + ℓ + 2 * m ^ 2 + 4 * m * n + 4 * m + 5 * n ^ 2 + 2 * n
lemma printedScTotalMem_def (ℓ m n : ℕ) : printedScTotalMem ℓ m n =
  2 * (ℓ : ℤ) * m + 5 * ℓ * n + ℓ + 2 * m ^ 2 + 4 * m * n + 4 * m + 5 * n ^ 2 + 2 * n := by rfl
/-- Closed-form total memory polynomial for forward DSKF (Table 2). -/
def fwdTotalMem (ℓ m n : ℕ) : ℤ :=
  (ℓ : ℤ) * m + (ℓ : ℤ) * n + 4 * m ^ 2 + 6 * m * n + 5 * m + 3 * n ^ 2 + n
lemma fwdTotalMem_def (ℓ m n : ℕ) : fwdTotalMem ℓ m n =
  (ℓ : ℤ) * m + (ℓ : ℤ) * n + 4 * m ^ 2 + 6 * m * n + 5 * m + 3 * n ^ 2 + n := by rfl
/-- Closed-form total memory polynomial for backward DSKF (Table 2). -/
def bwdTotalMem (ℓ m n : ℕ) : ℤ :=
  (ℓ : ℤ) * m + 4 * m ^ 2 + 6 * m * n + 5 * m + 8 * n ^ 2 + 3 * n + 1
lemma bwdTotalMem_def (ℓ m n : ℕ) : bwdTotalMem ℓ m n =
  (ℓ : ℤ) * m + 4 * m ^ 2 + 6 * m * n + 5 * m + 8 * n ^ 2 + 3 * n + 1 := by rfl

theorem scGainMemSeq_eq (ℓ m n : ℕ) : (scGainMemSeq ℓ m n : ℤ) = scGainMem ℓ m n := by
  rw [scGainMemSeq_def, scGainMem_def]; simp; ring
theorem fwdGainMemSeq_eq (ℓ m n : ℕ) : (fwdGainMemSeq ℓ m n : ℤ) = fwdGainMem ℓ m n := by
  rw [fwdGainMemSeq_def, fwdGainMem_def]; simp; ring
theorem bwdGainMemSeq_eq (ℓ m n : ℕ) : (bwdGainMemSeq ℓ m n : ℤ) = bwdGainMem ℓ m n := by
  rw [bwdGainMemSeq_def, bwdGainMem_def]; simp; ring
theorem scStateMemSeq_eq (ℓ m n : ℕ) : (scStateMemSeq ℓ m n : ℤ) = scStateMem ℓ m n := by
  rw [scStateMemSeq_def, scStateMem_def]; simp; ring
theorem fwdStateMemSeq_eq (ℓ m n : ℕ) : (fwdStateMemSeq ℓ m n : ℤ) = fwdStateMem ℓ m n := by
  rw [fwdStateMemSeq_def, fwdStateMem_def]; simp
theorem bwdStateMemSeq_eq (ℓ m n : ℕ) : (bwdStateMemSeq ℓ m n : ℤ) = bwdStateMem ℓ m n := by
  rw [bwdStateMemSeq_def, bwdStateMem_def]; simp
theorem scCovMemSeq_eq (ℓ m n : ℕ) : (scCovMemSeq ℓ m n : ℤ) = scCovMem ℓ m n := by
  rw [scCovMemSeq_def, scCovMem_def]; simp; ring
theorem fwdCovMemSeq_eq (ℓ m n : ℕ) : (fwdCovMemSeq ℓ m n : ℤ) = fwdCovMem ℓ m n := by
  rw [fwdCovMemSeq_def, fwdCovMem_def]; simp; ring
theorem bwdCovMemSeq_eq (ℓ m n : ℕ) : (bwdCovMemSeq ℓ m n : ℤ) = bwdCovMem ℓ m n := by
  rw [bwdCovMemSeq_def, bwdCovMem_def]; simp; ring
theorem exactScTotalMem_eq_colSum (ℓ m n : ℕ) :
    exactScTotalMem ℓ m n = scGainMem ℓ m n + scStateMem ℓ m n + scCovMem ℓ m n := by
  rw [exactScTotalMem_def, scGainMem_def, scStateMem_def, scCovMem_def]; ring
theorem fwdTotalMem_eq_colSum (ℓ m n : ℕ) :
    fwdTotalMem ℓ m n = fwdGainMem ℓ m n + fwdStateMem ℓ m n + fwdCovMem ℓ m n := by
  rw [fwdTotalMem_def, fwdGainMem_def, fwdStateMem_def, fwdCovMem_def]; ring
theorem bwdTotalMem_eq_colSum (ℓ m n : ℕ) :
    bwdTotalMem ℓ m n = bwdGainMem ℓ m n + bwdStateMem ℓ m n + bwdCovMem ℓ m n := by
  rw [bwdTotalMem_def, bwdGainMem_def, bwdStateMem_def, bwdCovMem_def]; ring
theorem scTotalMemSeq_eq (ℓ m n : ℕ) : (scTotalMemSeq ℓ m n : ℤ) = exactScTotalMem ℓ m n := by
  rw [scTotalMemSeq_def]; simp only [Nat.cast_add, scGainMemSeq_eq, scStateMemSeq_eq,
    scCovMemSeq_eq]; exact (exactScTotalMem_eq_colSum ℓ m n).symm
theorem fwdTotalMemSeq_eq (ℓ m n : ℕ) : (fwdTotalMemSeq ℓ m n : ℤ) = fwdTotalMem ℓ m n := by
  rw [fwdTotalMemSeq_def]; simp only [Nat.cast_add, fwdGainMemSeq_eq, fwdStateMemSeq_eq,
    fwdCovMemSeq_eq]; exact (fwdTotalMem_eq_colSum ℓ m n).symm
theorem bwdTotalMemSeq_eq (ℓ m n : ℕ) : (bwdTotalMemSeq ℓ m n : ℤ) = bwdTotalMem ℓ m n := by
  rw [bwdTotalMemSeq_def]; simp only [Nat.cast_add, bwdGainMemSeq_eq, bwdStateMemSeq_eq,
    bwdCovMemSeq_eq]; exact (bwdTotalMem_eq_colSum ℓ m n).symm
/-- Exact SC total memory exceeds printed Table 2 SC total memory by `1`. -/
theorem exactScTotalMem_sub_printedScTotalMem (ℓ m n : ℕ) :
    exactScTotalMem ℓ m n - printedScTotalMem ℓ m n = 1 := by
  rw [exactScTotalMem_def, printedScTotalMem_def]; ring

end MemoryAllocation

/-! ### 4. Comparison Inequalities (Figs. 1 and 2) -/

section ComplexityComparisons

/-- Explicit sum-of-nonnegative-terms factorization of `exactScTotalFlops - fwdTotalFlops`. -/
theorem exactScTotalFlops_sub_fwdTotalFlops_eq (ℓ m n : ℕ) :
    exactScTotalFlops ℓ m n - fwdTotalFlops ℓ m n =
      2 * (ℓ : ℤ) ^ 2 * m + (ℓ : ℤ) * m * (4 * ((n : ℤ) - 1) + 3) + 2 * (ℓ : ℤ) ^ 2 * n +
        (ℓ : ℤ) * n * (8 * ((n : ℤ) - 1) + 5) +
        (n : ℤ) * (4 * ((n : ℤ) - 1) ^ 2 + 5 * ((n : ℤ) - 1) + 2) := by
  rw [exactScTotalFlops_def, fwdTotalFlops_def]; ring
/-- Explicit sum-of-nonnegative-terms factorization of `printedScTotalFlops - fwdTotalFlops`. -/
theorem printedScTotalFlops_sub_fwdTotalFlops_eq (ℓ m n : ℕ) :
    printedScTotalFlops ℓ m n - fwdTotalFlops ℓ m n =
      2 * (ℓ : ℤ) ^ 2 * m + (ℓ : ℤ) * m * (4 * ((n : ℤ) - 1) + 3) + 2 * (ℓ : ℤ) ^ 2 * n +
        (ℓ : ℤ) * n * (8 * ((n : ℤ) - 1) + 5) +
        (n : ℤ) * (4 * ((n : ℤ) - 1) ^ 2 + 6 * ((n : ℤ) - 1) + 3) := by
  rw [printedScTotalFlops_def, fwdTotalFlops_def]; ring
/-- Fig. 1: forward DSKF uses strictly fewer flops than exact SC for all `ℓ, m, n ≥ 1`. -/
theorem fwdTotalFlops_lt_exactScTotalFlops (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    fwdTotalFlops ℓ m n < exactScTotalFlops ℓ m n := by
  have hdiff := exactScTotalFlops_sub_fwdTotalFlops_eq ℓ m n
  have ⟨hℓz, hmz, hnz, hn1⟩ :
      (0 : ℤ) < ℓ ∧ (0 : ℤ) < m ∧ (0 : ℤ) < n ∧ (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
  linarith [show 0 < exactScTotalFlops ℓ m n - fwdTotalFlops ℓ m n from by rw [hdiff]; positivity]
/-- Fig. 1: forward DSKF uses strictly fewer flops than printed SC for all `ℓ, m, n ≥ 1`. -/
theorem fwdTotalFlops_lt_printedScTotalFlops (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    fwdTotalFlops ℓ m n < printedScTotalFlops ℓ m n := by
  linarith [fwdTotalFlops_lt_exactScTotalFlops ℓ m n hℓ hm hn,
    printedScTotalFlops_sub_exactScTotalFlops ℓ m n, sq_nonneg (n : ℤ)]
theorem exactScTotalFlops_pos (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    0 < exactScTotalFlops ℓ m n :=
  (fwdTotalFlops_pos ℓ m n hℓ hm hn).trans (fwdTotalFlops_lt_exactScTotalFlops ℓ m n hℓ hm hn)
theorem printedScTotalFlops_pos (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    0 < printedScTotalFlops ℓ m n :=
  (fwdTotalFlops_pos ℓ m n hℓ hm hn).trans (fwdTotalFlops_lt_printedScTotalFlops ℓ m n hℓ hm hn)
/-- Exact difference `exactScTotalMem - fwdTotalMem`. -/
theorem exactScTotalMem_sub_fwdTotalMem_eq (ℓ m n : ℕ) :
    exactScTotalMem ℓ m n - fwdTotalMem ℓ m n =
      (ℓ : ℤ) * m + 4 * ℓ * n + ℓ + 2 * n ^ 2 + n - 2 * m ^ 2 - 2 * m * n - m + 1 := by
  rw [exactScTotalMem_def, fwdTotalMem_def]; ring
/-- Printed difference `printedScTotalMem - fwdTotalMem`. -/
theorem printedScTotalMem_sub_fwdTotalMem_eq (ℓ m n : ℕ) :
    printedScTotalMem ℓ m n - fwdTotalMem ℓ m n =
      (ℓ : ℤ) * m + 4 * ℓ * n + ℓ + 2 * n ^ 2 + n - 2 * m ^ 2 - 2 * m * n - m := by
  rw [printedScTotalMem_def, fwdTotalMem_def]; ring
/-- Factorization of `printedScTotalMem - fwdTotalMem` in terms of `n - 2 * m`. -/
theorem printedScTotalMem_sub_fwdTotalMem_factor (ℓ m n : ℕ) :
    printedScTotalMem ℓ m n - fwdTotalMem ℓ m n =
      (ℓ : ℤ) * m + 4 * ℓ * n + ℓ + 2 * ((n : ℤ) - 2 * m) ^ 2 +
        6 * m * ((n : ℤ) - 2 * m) + 2 * m ^ 2 + ((n : ℤ) - 2 * m) + m := by
  rw [printedScTotalMem_def, fwdTotalMem_def]; ring
/-- Factorization of `fwdTotalMem - exactScTotalMem` in terms of `n - ℓ`, `m - 2 * n`, `n - 1`. -/
theorem fwdTotalMem_sub_exactScTotalMem_factor (ℓ m n : ℕ) :
    fwdTotalMem ℓ m n - exactScTotalMem ℓ m n =
      ((n : ℤ) - ℓ) * (m + 4 * n + 1) + 2 * ((m : ℤ) - 2 * n) ^ 2 +
        9 * n * ((m : ℤ) - 2 * n) + ((m : ℤ) - 2 * n) +
        (4 * ((n : ℤ) - 1) ^ 2 + 8 * ((n : ℤ) - 1) + 3) := by
  rw [fwdTotalMem_def, exactScTotalMem_def]; ring
/-- Fig. 2 (`2 * m ≤ n`): forward DSKF uses strictly less memory than printed SC. -/
theorem fwdTotalMem_lt_printedScTotalMem (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (hmn : 2 * m ≤ n) : fwdTotalMem ℓ m n < printedScTotalMem ℓ m n := by
  have hfac := printedScTotalMem_sub_fwdTotalMem_factor ℓ m n
  have ⟨hℓz, hmz, hnz, hdz⟩ :
      (0 : ℤ) < ℓ ∧ (0 : ℤ) < m ∧ (0 : ℤ) < n ∧ (0 : ℤ) ≤ (n : ℤ) - 2 * m := by omega
  linarith [show 0 < printedScTotalMem ℓ m n - fwdTotalMem ℓ m n from by rw [hfac]; positivity]
/-- Fig. 2 (`2 * m ≤ n`): forward DSKF uses strictly less memory than exact SC. -/
theorem fwdTotalMem_lt_exactScTotalMem (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (hmn : 2 * m ≤ n) : fwdTotalMem ℓ m n < exactScTotalMem ℓ m n := by
  linarith [fwdTotalMem_lt_printedScTotalMem ℓ m n hℓ hm hmn,
    exactScTotalMem_sub_printedScTotalMem ℓ m n]
/-- Fig. 2 (`1 ≤ ℓ ≤ n`, `2 * n ≤ m`): exact SC uses strictly less memory than forward DSKF. -/
theorem exactScTotalMem_lt_fwdTotalMem (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    (hnm : 2 * n ≤ m) : exactScTotalMem ℓ m n < fwdTotalMem ℓ m n := by
  have hfac := fwdTotalMem_sub_exactScTotalMem_factor ℓ m n
  have ⟨hnz, hmz, hnℓz, hdmz, hn1⟩ : (0 : ℤ) < n ∧ (0 : ℤ) < m ∧
      (0 : ℤ) ≤ (n : ℤ) - ℓ ∧ (0 : ℤ) ≤ (m : ℤ) - 2 * n ∧ (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
  linarith [show 0 < fwdTotalMem ℓ m n - exactScTotalMem ℓ m n from by rw [hfac]; positivity]
/-- Fig. 2 (`1 ≤ ℓ ≤ n`, `2 * n ≤ m`): printed SC uses strictly less memory than forward DSKF. -/
theorem printedScTotalMem_lt_fwdTotalMem (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    (hnm : 2 * n ≤ m) : printedScTotalMem ℓ m n < fwdTotalMem ℓ m n := by
  linarith [exactScTotalMem_lt_fwdTotalMem ℓ m n hℓ hℓn hnm,
    exactScTotalMem_sub_printedScTotalMem ℓ m n]

end ComplexityComparisons

/-! ### 5. Asymptotic Complexity and Memory Scaling (Eqs. (84)–(89)) -/

section AsymptoticBounds

private lemma eventually_ge_one_triple :
    ∀ᶠ p : ℕ × ℕ × ℕ in atTop, 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 :=
  eventually_atTop.2 ⟨(1, 1, 1), fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2⟩⟩
private lemma sc_upper_mono (a b c : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    2 * a ^ 2 * b + 2 * a ^ 2 * c + 2 * a * b ^ 2 + 6 * a * b * c + a * b + 8 * a * c ^ 2 -
      3 * a * c + 2 * b ^ 3 + 6 * b ^ 2 * c + 6 * b * c ^ 2 + b * c + 4 * c ^ 3 - 2 * c ^ 2 + c ≤
      8 * (a ^ 2 * b + a ^ 2 * c + a * b ^ 2 + a * b * c + a * c ^ 2 + b ^ 3 + b ^ 2 * c +
        b * c ^ 2 + c ^ 3) := by
  have ⟨ha0, hb0, hc0, ha1, hb1, hc1⟩ :
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ a - 1 ∧ 0 ≤ b - 1 ∧ 0 ≤ 2 * c - 1 :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hpos : 0 ≤ 5 * a ^ 2 * b + a * b * (a - 1) + 6 * a ^ 2 * c + 6 * a * b ^ 2 +
      2 * a * b * c + 3 * a * c + 6 * b ^ 3 + b ^ 2 * c + b * c * (b - 1) + 2 * b * c ^ 2 +
      4 * c ^ 3 + c * (2 * c - 1) := by positivity
  linarith [show 8 * (a ^ 2 * b + a ^ 2 * c + a * b ^ 2 + a * b * c + a * c ^ 2 + b ^ 3 +
      b ^ 2 * c + b * c ^ 2 + c ^ 3) - (2 * a ^ 2 * b + 2 * a ^ 2 * c + 2 * a * b ^ 2 +
      6 * a * b * c + a * b + 8 * a * c ^ 2 - 3 * a * c + 2 * b ^ 3 + 6 * b ^ 2 * c +
      6 * b * c ^ 2 + b * c + 4 * c ^ 3 - 2 * c ^ 2 + c) = 5 * a ^ 2 * b + a * b * (a - 1) +
      6 * a ^ 2 * c + 6 * a * b ^ 2 + 2 * a * b * c + 3 * a * c + 6 * b ^ 3 + b ^ 2 * c +
      b * c * (b - 1) + 2 * b * c ^ 2 + 4 * c ^ 3 + c * (2 * c - 1) by ring]
private lemma eq84_le_cube (p : ℕ × ℕ × ℕ) : (p.1 : ℝ) ^ 2 * p.2.1 + (p.1 : ℝ) ^ 2 * p.2.2 +
    (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2 + (p.1 : ℝ) * p.2.1 * p.2.2 + (p.1 : ℝ) * (p.2.2 : ℝ) ^ 2 +
    (p.2.1 : ℝ) ^ 3 + (p.2.1 : ℝ) ^ 2 * p.2.2 + (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 +
    (p.2.2 : ℝ) ^ 3 ≤ ((p.1 : ℝ) + p.2.1 + p.2.2) ^ 3 := by
  calc _ ≤ _ + ((p.1 : ℝ) ^ 3 + 2 * p.1 ^ 2 * p.2.1 + 2 * p.1 ^ 2 * p.2.2 +
      2 * p.1 * p.2.1 ^ 2 + 5 * p.1 * p.2.1 * p.2.2 + 2 * p.1 * p.2.2 ^ 2 +
      2 * p.2.1 ^ 2 * p.2.2 + 2 * p.2.1 * p.2.2 ^ 2) := le_add_of_nonneg_right (by positivity)
    _ = _ := by ring
private lemma bigO_cube_of_le {f g : ℕ × ℕ × ℕ → ℝ} (hf : f =O[atTop] g)
    (hle : ∀ p : ℕ × ℕ × ℕ, 0 ≤ g p ∧ g p ≤ ((p.1 : ℝ) + p.2.1 + p.2.2) ^ 3) :
    f =O[atTop] (fun p : ℕ × ℕ × ℕ ↦ ((p.1 : ℝ) + p.2.1 + p.2.2) ^ 3) :=
  hf.trans (IsBigO.of_bound 1 (Eventually.of_forall fun p ↦ by
    rw [one_mul, Real.norm_of_nonneg (hle p).1, Real.norm_of_nonneg (by positivity)]
    exact (hle p).2))
private lemma bigO_sq_of_le {f g : ℕ × ℕ × ℕ → ℝ} (hf : f =O[atTop] g)
    (hle : ∀ p : ℕ × ℕ × ℕ, 0 ≤ g p ∧ g p ≤ ((p.1 : ℝ) + p.2.1 + p.2.2) ^ 2) :
    f =O[atTop] (fun p : ℕ × ℕ × ℕ ↦ ((p.1 : ℝ) + p.2.1 + p.2.2) ^ 2) :=
  hf.trans (IsBigO.of_bound 1 (Eventually.of_forall fun p ↦ by
    rw [one_mul, Real.norm_of_nonneg (hle p).1, Real.norm_of_nonneg (by positivity)]
    exact (hle p).2))
/-- Eq. (84): exact SC flop complexity in terms of leading cubic monomials. -/
theorem exactScTotalFlops_isBigO_monomials :
    (fun p : ℕ × ℕ × ℕ ↦ (exactScTotalFlops p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ × ℕ ↦ (p.1 : ℝ) ^ 2 * p.2.1 + (p.1 : ℝ) ^ 2 * p.2.2 +
        (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2 + (p.1 : ℝ) * p.2.1 * p.2.2 +
        (p.1 : ℝ) * (p.2.2 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 3 + (p.2.1 : ℝ) ^ 2 * p.2.2 +
        (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 3) := by
  refine IsBigO.of_bound 8 (eventually_ge_one_triple.mono fun p ⟨h1, h2, h3⟩ ↦ ?_)
  have hp := exactScTotalFlops_pos p.1 p.2.1 p.2.2 h1 h2 h3
  have hb := sc_upper_mono p.1 p.2.1 p.2.2 (by exact_mod_cast h1) (by exact_mod_cast h2)
    (by exact_mod_cast h3)
  rw [Real.norm_of_nonneg (by exact_mod_cast hp.le), Real.norm_of_nonneg (by positivity),
    exactScTotalFlops_def]; push_cast; linarith [sq_nonneg (p.2.2 : ℝ)]
/-- Eq. (84) for printed Table 1 SC total flops. -/
theorem printedScTotalFlops_isBigO_monomials :
    (fun p : ℕ × ℕ × ℕ ↦ (printedScTotalFlops p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ × ℕ ↦ (p.1 : ℝ) ^ 2 * p.2.1 + (p.1 : ℝ) ^ 2 * p.2.2 +
        (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2 + (p.1 : ℝ) * p.2.1 * p.2.2 +
        (p.1 : ℝ) * (p.2.2 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 3 + (p.2.1 : ℝ) ^ 2 * p.2.2 +
        (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 3) := by
  refine IsBigO.of_bound 8 (eventually_ge_one_triple.mono fun p ⟨h1, h2, h3⟩ ↦ ?_)
  have hp := printedScTotalFlops_pos p.1 p.2.1 p.2.2 h1 h2 h3
  rw [Real.norm_of_nonneg (by exact_mod_cast hp.le), Real.norm_of_nonneg (by positivity),
    printedScTotalFlops_def]; push_cast
  exact sc_upper_mono p.1 p.2.1 p.2.2 (by exact_mod_cast h1) (by exact_mod_cast h2)
    (by exact_mod_cast h3)
/-- Eq. (85): forward DSKF flop complexity in terms of leading cubic monomials. -/
theorem fwdTotalFlops_isBigO_monomials :
    (fun p : ℕ × ℕ × ℕ ↦ (fwdTotalFlops p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ × ℕ ↦ (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2 + (p.1 : ℝ) * p.2.1 * p.2.2 +
        (p.2.1 : ℝ) ^ 3 + (p.2.1 : ℝ) ^ 2 * p.2.2 + (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2) := by
  refine IsBigO.of_bound 7 (eventually_ge_one_triple.mono fun p ⟨h1, h2, h3⟩ ↦ ?_)
  have hp := fwdTotalFlops_pos p.1 p.2.1 p.2.2 h1 h2 h3
  have h2r : (1 : ℝ) ≤ p.2.1 := by exact_mod_cast h2
  have ha : (p.1 : ℝ) * p.2.1 ≤ (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ (p.1 : ℝ) * p.2.1 by positivity]
  have hb : (p.2.1 : ℝ) * p.2.2 ≤ (p.2.1 : ℝ) ^ 2 * p.2.2 := by
    nlinarith [show (0 : ℝ) ≤ (p.2.1 : ℝ) * p.2.2 by positivity]
  rw [Real.norm_of_nonneg (by exact_mod_cast hp.le), Real.norm_of_nonneg (by positivity),
    fwdTotalFlops_def]; push_cast
  linarith [show 0 ≤ (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2 by positivity,
    show 0 ≤ (p.1 : ℝ) * p.2.1 * p.2.2 by positivity, show 0 ≤ (p.2.1 : ℝ) ^ 3 by positivity,
    show 0 ≤ (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 by positivity]
/-- Eq. (86): backward DSKF flop complexity in terms of leading cubic monomials. -/
theorem bwdTotalFlops_isBigO_monomials :
    (fun p : ℕ × ℕ × ℕ ↦ (bwdTotalFlops p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ × ℕ ↦ (p.1 : ℝ) * p.2.1 * p.2.2 + (p.2.1 : ℝ) ^ 3 +
        (p.2.1 : ℝ) ^ 2 * p.2.2 + (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 3) := by
  refine IsBigO.of_bound 11 (eventually_ge_one_triple.mono fun p ⟨h1, h2, h3⟩ ↦ ?_)
  have hp := bwdTotalFlops_pos p.1 p.2.1 p.2.2 h1 h2 h3
  have ⟨h2r, h3r⟩ : (1 : ℝ) ≤ p.2.1 ∧ (1 : ℝ) ≤ p.2.2 :=
    ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩
  have ha : (p.1 : ℝ) * p.2.1 ≤ (p.1 : ℝ) * p.2.1 * p.2.2 := by
    nlinarith [show (0 : ℝ) ≤ (p.1 : ℝ) * p.2.1 by positivity]
  have hb : (p.2.1 : ℝ) ^ 2 ≤ (p.2.1 : ℝ) ^ 3 := by nlinarith [sq_nonneg (p.2.1 : ℝ)]
  have hc : (p.2.1 : ℝ) * p.2.2 ≤ (p.2.1 : ℝ) ^ 2 * p.2.2 := by
    nlinarith [show (0 : ℝ) ≤ (p.2.1 : ℝ) * p.2.2 by positivity]
  have hd : (p.2.2 : ℝ) ≤ (p.2.2 : ℝ) ^ 3 := by
    have : (p.2.2 : ℝ) ≤ (p.2.2 : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (p.2.2 : ℝ)]
  rw [Real.norm_of_nonneg (by exact_mod_cast hp.le), Real.norm_of_nonneg (by positivity),
    bwdTotalFlops_def]; push_cast
  linarith [show 0 ≤ (p.1 : ℝ) * p.2.1 * p.2.2 by positivity,
    show 0 ≤ (p.2.1 : ℝ) ^ 3 by positivity, show 0 ≤ (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 by positivity,
    show 0 ≤ (p.2.2 : ℝ) ^ 2 by positivity, show 0 ≤ (p.2.2 : ℝ) ^ 3 by positivity]
theorem exactScTotalFlops_isBigO_cube :
    (fun p : ℕ × ℕ × ℕ ↦ (exactScTotalFlops p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ × ℕ ↦ ((p.1 : ℝ) + p.2.1 + p.2.2) ^ 3) :=
  bigO_cube_of_le exactScTotalFlops_isBigO_monomials fun p ↦ ⟨by positivity, eq84_le_cube p⟩
theorem printedScTotalFlops_isBigO_cube :
    (fun p : ℕ × ℕ × ℕ ↦ (printedScTotalFlops p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ × ℕ ↦ ((p.1 : ℝ) + p.2.1 + p.2.2) ^ 3) :=
  bigO_cube_of_le printedScTotalFlops_isBigO_monomials fun p ↦ ⟨by positivity, eq84_le_cube p⟩
theorem fwdTotalFlops_isBigO_cube :
    (fun p : ℕ × ℕ × ℕ ↦ (fwdTotalFlops p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ × ℕ ↦ ((p.1 : ℝ) + p.2.1 + p.2.2) ^ 3) :=
  bigO_cube_of_le fwdTotalFlops_isBigO_monomials fun p ↦ ⟨by positivity, by
    linarith [eq84_le_cube p, show 0 ≤ (p.1 : ℝ) ^ 2 * p.2.1 + (p.1 : ℝ) ^ 2 * p.2.2 +
      (p.1 : ℝ) * (p.2.2 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 3 by positivity]⟩
theorem bwdTotalFlops_isBigO_cube :
    (fun p : ℕ × ℕ × ℕ ↦ (bwdTotalFlops p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ × ℕ ↦ ((p.1 : ℝ) + p.2.1 + p.2.2) ^ 3) :=
  bigO_cube_of_le bwdTotalFlops_isBigO_monomials fun p ↦ ⟨by positivity, by
    linarith [eq84_le_cube p, show 0 ≤ (p.1 : ℝ) ^ 2 * p.2.1 + (p.1 : ℝ) ^ 2 * p.2.2 +
      (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2.2 : ℝ) ^ 2 by positivity]⟩
/-- Eq. (87): exact SC memory complexity in terms of leading quadratic monomials. -/
theorem exactScTotalMem_isBigO_monomials :
    (fun p : ℕ × ℕ × ℕ ↦ (exactScTotalMem p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ × ℕ ↦ (p.1 : ℝ) * p.2.1 + (p.1 : ℝ) * p.2.2 + (p.2.1 : ℝ) ^ 2 +
        (p.2.1 : ℝ) * p.2.2 + (p.2.2 : ℝ) ^ 2) := by
  refine IsBigO.of_bound 8 (eventually_ge_one_triple.mono fun p ⟨h1, h2, h3⟩ ↦ ?_)
  rw [exactScTotalMem_def]; push_cast
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith [show (1 : ℝ) ≤ p.1 by exact_mod_cast h1, show (1 : ℝ) ≤ p.2.1 by exact_mod_cast h2,
    show (1 : ℝ) ≤ p.2.2 by exact_mod_cast h3]
/-- Eq. (87) for printed Table 2 SC total memory. -/
theorem printedScTotalMem_isBigO_monomials :
    (fun p : ℕ × ℕ × ℕ ↦ (printedScTotalMem p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ × ℕ ↦ (p.1 : ℝ) * p.2.1 + (p.1 : ℝ) * p.2.2 + (p.2.1 : ℝ) ^ 2 +
        (p.2.1 : ℝ) * p.2.2 + (p.2.2 : ℝ) ^ 2) := by
  refine IsBigO.of_bound 8 (eventually_ge_one_triple.mono fun p ⟨h1, h2, h3⟩ ↦ ?_)
  rw [printedScTotalMem_def]; push_cast
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith [show (1 : ℝ) ≤ p.1 by exact_mod_cast h1, show (1 : ℝ) ≤ p.2.1 by exact_mod_cast h2,
    show (1 : ℝ) ≤ p.2.2 by exact_mod_cast h3]
/-- Eq. (88): forward DSKF memory complexity in terms of leading quadratic monomials. -/
theorem fwdTotalMem_isBigO_monomials :
    (fun p : ℕ × ℕ × ℕ ↦ (fwdTotalMem p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ × ℕ ↦ (p.1 : ℝ) * p.2.1 + (p.1 : ℝ) * p.2.2 + (p.2.1 : ℝ) ^ 2 +
        (p.2.1 : ℝ) * p.2.2 + (p.2.2 : ℝ) ^ 2) := by
  refine IsBigO.of_bound 9 (eventually_ge_one_triple.mono fun p ⟨h1, h2, h3⟩ ↦ ?_)
  rw [fwdTotalMem_def]; push_cast
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith [show (1 : ℝ) ≤ p.1 by exact_mod_cast h1, show (1 : ℝ) ≤ p.2.1 by exact_mod_cast h2,
    show (1 : ℝ) ≤ p.2.2 by exact_mod_cast h3]
/-- Eq. (89): backward DSKF memory complexity in terms of leading quadratic monomials. -/
theorem bwdTotalMem_isBigO_monomials :
    (fun p : ℕ × ℕ × ℕ ↦ (bwdTotalMem p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ × ℕ ↦
        (p.1 : ℝ) * p.2.1 + (p.2.1 : ℝ) ^ 2 + (p.2.1 : ℝ) * p.2.2 + (p.2.2 : ℝ) ^ 2) := by
  refine IsBigO.of_bound 12 (eventually_ge_one_triple.mono fun p ⟨h1, h2, h3⟩ ↦ ?_)
  rw [bwdTotalMem_def]; push_cast
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith [show (1 : ℝ) ≤ p.1 by exact_mod_cast h1, show (1 : ℝ) ≤ p.2.1 by exact_mod_cast h2,
    show (1 : ℝ) ≤ p.2.2 by exact_mod_cast h3]
theorem exactScTotalMem_isBigO_sq :
    (fun p : ℕ × ℕ × ℕ ↦ (exactScTotalMem p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ × ℕ ↦ ((p.1 : ℝ) + p.2.1 + p.2.2) ^ 2) :=
  bigO_sq_of_le exactScTotalMem_isBigO_monomials fun p ↦ ⟨by positivity, by nlinarith⟩
theorem printedScTotalMem_isBigO_sq :
    (fun p : ℕ × ℕ × ℕ ↦ (printedScTotalMem p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ × ℕ ↦ ((p.1 : ℝ) + p.2.1 + p.2.2) ^ 2) :=
  bigO_sq_of_le printedScTotalMem_isBigO_monomials fun p ↦ ⟨by positivity, by nlinarith⟩
theorem fwdTotalMem_isBigO_sq : (fun p : ℕ × ℕ × ℕ ↦ (fwdTotalMem p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
    (fun p : ℕ × ℕ × ℕ ↦ ((p.1 : ℝ) + p.2.1 + p.2.2) ^ 2) :=
  bigO_sq_of_le fwdTotalMem_isBigO_monomials fun p ↦ ⟨by positivity, by nlinarith⟩
theorem bwdTotalMem_isBigO_sq : (fun p : ℕ × ℕ × ℕ ↦ (bwdTotalMem p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
    (fun p : ℕ × ℕ × ℕ ↦ ((p.1 : ℝ) + p.2.1 + p.2.2) ^ 2) :=
  bigO_sq_of_le bwdTotalMem_isBigO_monomials fun p ↦ ⟨by positivity, by nlinarith⟩

end AsymptoticBounds

end Papers.arxiv_2508_21260
