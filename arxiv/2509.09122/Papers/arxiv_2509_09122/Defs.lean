module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntao Lu, Yunxin Zhang, "Approximation
   Error of the Burst Approximation for a Stochastic Gene Expression Model", arXiv:2509.09122
   (v3), https://arxiv.org/abs/2509.09122. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Model Definitions for Multi-State Stochastic Gene Expression

Foundational types and definitions for Yuntao Lu and Yunxin Zhang, *Approximation Error of the
Burst Approximation for a Stochastic Gene Expression Model* (`arXiv:2509.09122v3`):

* `GeneExpressionRates`: silent transitions `a i j` (`i ≠ j`), transcriptional transitions `b i j`,
  mRNA decay rate `u > 0`, translation rate `v ≥ 0`, and protein decay rate `δ > 0`.
* `GeneExpressionRates.D₀`, `GeneExpressionRates.D₁`, `GeneExpressionRates.D`: silent,
  transcriptional, and total Markov generator matrices (`Matrix.IsMarkovGenerator R.D`).
* `GeneExpressionRates.cmeRhs`, `SatisfiesCME`, `matrixGenFun`: matrix-form Chemical Master
  Equation (`\eqref{CME1}`, `\eqref{CME_Matrix}`) and bivariate generating function
  (`\eqref{generating1}`).
* `figOneRates`: concrete 3-state parameter set from Figure 1.
-/

@[expose] public section

open Finset
open scoped BigOperators Matrix

namespace Papers.arxiv_2509_09122

variable {S : Type*}

/-- Kinetic rate parameters for a stochastic gene expression network with gene state space `S`:
silent promoter transitions `a i j` (`i ≠ j`), transcriptional transitions `b i j` producing one
mRNA molecule, mRNA degradation rate `u > 0`, translation rate `v ≥ 0`, and protein degradation
rate `δ > 0`. -/
structure GeneExpressionRates (S : Type*) where
  /-- Silent gene-state transition rates `a i j` for `i ≠ j` (with `a i i = 0`). -/
  a : S → S → ℝ
  /-- Transcriptional gene-state transition rates `b i j` producing one mRNA molecule. -/
  b : S → S → ℝ
  /-- mRNA hydrolysis rate `u > 0`. -/
  u : ℝ
  /-- Protein translation rate `v ≥ 0`. -/
  v : ℝ
  /-- Protein hydrolysis rate `δ > 0`. -/
  δ : ℝ
  /-- Diagonal entries of `a` vanish (`a i i = 0`). -/
  a_diag : ∀ i, a i i = 0
  /-- Off-diagonal silent transition rates are nonnegative. -/
  a_nonneg : ∀ i j, i ≠ j → 0 ≤ a i j
  /-- All transcriptional transition rates are nonnegative. -/
  b_nonneg : ∀ i j, 0 ≤ b i j
  /-- mRNA degradation rate is strictly positive. -/
  u_pos : 0 < u
  /-- Translation rate is nonnegative. -/
  v_nonneg : 0 ≤ v
  /-- Protein degradation rate is strictly positive. -/
  δ_pos : 0 < δ

namespace GeneExpressionRates

/-- The transcriptional transition matrix `D₁ = (b_{i,j})`. -/
def D₁ (R : GeneExpressionRates S) : Matrix S S ℝ :=
  Matrix.of fun i j ↦ R.b i j

/-- Entrywise evaluation of `D₁`. -/
@[simp]
lemma D₁_apply (R : GeneExpressionRates S) (i j : S) : R.D₁ i j = R.b i j := rfl

/-- Every entry of `D₁` is nonnegative. -/
lemma D₁_nonneg (R : GeneExpressionRates S) (i j : S) : 0 ≤ R.D₁ i j := R.b_nonneg i j

variable [Fintype S] [DecidableEq S]

/-- The silent transition matrix `D₀` with diagonal entries
`D₀ i i = -∑_{k ≠ i} a_{i,k} - ∑_k b_{i,k}` and off-diagonal entries `D₀ i j = a_{i,j}`. -/
def D₀ (R : GeneExpressionRates S) : Matrix S S ℝ :=
  Matrix.of fun i j ↦
    if i = j then -(∑ k ∈ Finset.univ.erase i, R.a i k) - ∑ k, R.b i k else R.a i j

/-- Entrywise evaluation of `D₀` on the diagonal. -/
@[simp]
lemma D₀_apply_self (R : GeneExpressionRates S) (i : S) :
    R.D₀ i i = -(∑ k ∈ Finset.univ.erase i, R.a i k) - ∑ k, R.b i k := by
  simp [D₀]

/-- Entrywise evaluation of `D₀` off the diagonal. -/
@[simp]
lemma D₀_apply_ne (R : GeneExpressionRates S) {i j : S} (hij : i ≠ j) :
    R.D₀ i j = R.a i j := by
  simp [D₀, hij]

/-- The total gene-state transition generator `D = D₀ + D₁`. -/
def D (R : GeneExpressionRates S) : Matrix S S ℝ := R.D₀ + R.D₁

/-- Entrywise evaluation of `D = D₀ + D₁`. -/
@[simp]
lemma D_apply (R : GeneExpressionRates S) (i j : S) : R.D i j = R.D₀ i j + R.D₁ i j := rfl

/-- Off-diagonal entries of `D` are `a_{i,j} + b_{i,j}`. -/
lemma D_apply_ne (R : GeneExpressionRates S) {i j : S} (hij : i ≠ j) :
    R.D i j = R.a i j + R.b i j := by
  simp [D, hij]

/-- Diagonal entries of `D` are `-(∑_{k ≠ i} (a_{i,k} + b_{i,k}))`. -/
lemma D_apply_self (R : GeneExpressionRates S) (i : S) :
    R.D i i = -(∑ k ∈ Finset.univ.erase i, R.a i k) - ∑ k ∈ Finset.univ.erase i, R.b i k := by
  simp only [D, Matrix.add_apply, D₀_apply_self, D₁_apply]
  have hb : ∑ k : S, R.b i k = R.b i i + ∑ k ∈ Finset.univ.erase i, R.b i k :=
    (Finset.add_sum_erase Finset.univ (fun k ↦ R.b i k) (Finset.mem_univ i)).symm
  linarith

/-- Every row of `R.D` sums to `0`. -/
theorem D_row_sum (R : GeneExpressionRates S) (i : S) : ∑ j : S, R.D i j = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), R.D_apply_self]
  have hoff : ∑ j ∈ Finset.univ.erase i, R.D i j =
      (∑ j ∈ Finset.univ.erase i, R.a i j) + ∑ j ∈ Finset.univ.erase i, R.b i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ R.D_apply_ne (Finset.ne_of_mem_erase hj).symm
  linarith

/-- The total gene-state rate matrix `R.D = R.D₀ + R.D₁` is a conservative continuous-time Markov
generator (`Matrix.IsMarkovGenerator R.D`). -/
theorem isMarkovGenerator_D (R : GeneExpressionRates S) : R.D.IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, R.D_row_sum⟩
  rw [R.D_apply_ne hij]
  exact add_nonneg (R.a_nonneg i j hij) (R.b_nonneg i j)

/-- Right-hand side of the matrix-form Chemical Master Equation at copy-number pair `(m, n)`
(with boundary convention `Q (-1, n) = 0` and `Q (m, -1) = 0`). -/
def cmeRhs (R : GeneExpressionRates S) (Q : ℕ → ℕ → Matrix S S ℝ) (m n : ℕ) : Matrix S S ℝ :=
  Q m n * R.D₀ +
    (if 0 < m then Q (m - 1) n * R.D₁ else 0) +
    (if 0 < n then ((m : ℝ) * R.v) • Q m (n - 1) else 0) +
    (((m + 1 : ℕ) : ℝ) * R.u) • Q (m + 1) n +
    (((n + 1 : ℕ) : ℝ) * R.δ) • Q m (n + 1) -
    ((m : ℝ) * R.u + (n : ℝ) * R.δ + (m : ℝ) * R.v) • Q m n

/-- Entrywise expansion of `cmeRhs` showing equivalence between the scalar Chemical Master Equation
and its matrix form. -/
theorem cmeRhs_apply (R : GeneExpressionRates S) (Q : ℕ → ℕ → Matrix S S ℝ)
    (m n : ℕ) (i j : S) :
    R.cmeRhs Q m n i j =
      (∑ s ∈ Finset.univ.erase j, R.a s j * Q m n i s) +
      (if 0 < m then ∑ s : S, R.b s j * Q (m - 1) n i s else 0) +
      (if 0 < n then (m : ℝ) * R.v * Q m (n - 1) i j else 0) +
      ((m + 1 : ℕ) : ℝ) * R.u * Q (m + 1) n i j +
      ((n + 1 : ℕ) : ℝ) * R.δ * Q m (n + 1) i j -
      ((m : ℝ) * R.u + (n : ℝ) * R.δ + (m : ℝ) * R.v +
        (∑ s ∈ Finset.univ.erase j, R.a j s) + ∑ s : S, R.b j s) * Q m n i j := by
  simp only [cmeRhs, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
    smul_eq_mul]
  have hd₀ : ∑ s : S, Q m n i s * R.D₀ s j =
      (∑ s ∈ Finset.univ.erase j, R.a s j * Q m n i s) -
      ((∑ s ∈ Finset.univ.erase j, R.a j s) + ∑ s : S, R.b j s) * Q m n i j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), D₀_apply_self]
    have hoff : ∑ s ∈ Finset.univ.erase j, Q m n i s * R.D₀ s j =
        ∑ s ∈ Finset.univ.erase j, R.a s j * Q m n i s :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [D₀_apply_ne R (Finset.ne_of_mem_erase hs), mul_comm]
    rw [hoff]
    ring
  have hd₁ : (if 0 < m then Q (m - 1) n * R.D₁ else 0) i j =
      if 0 < m then ∑ s : S, R.b s j * Q (m - 1) n i s else 0 := by
    split_ifs with hm
    · simp only [Matrix.mul_apply, D₁_apply]
      exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    · rfl
  have hv : (if 0 < n then ((m : ℝ) * R.v) • Q m (n - 1) else 0) i j =
      if 0 < n then (m : ℝ) * R.v * Q m (n - 1) i j else 0 := by
    split_ifs <;> simp [mul_assoc]
  rw [hd₀, hd₁, hv]
  ring

end GeneExpressionRates

variable [Fintype S] [DecidableEq S]

/-- Predicate stating that `P : ℝ → ℕ → ℕ → Matrix S S ℝ` satisfies the matrix-form Chemical Master
Equation at time `t` with derivative family `dP t`. -/
def SatisfiesCME (R : GeneExpressionRates S) (P dP : ℝ → ℕ → ℕ → Matrix S S ℝ)
    (t : ℝ) : Prop :=
  (∀ m n, HasDerivAt (fun τ ↦ P τ m n) (dP t m n) t) ∧
    ∀ m n, dP t m n = R.cmeRhs (P t) m n

/-- The matrix-form bivariate probability generating function
`𝒢(z, w; t) = ∑'_{m, n} z^m w^n ℙ(m, n; t)`. -/
noncomputable def matrixGenFun {S : Type*} (P : ℝ → ℕ → ℕ → Matrix S S ℝ)
    (t z w : ℝ) : Matrix S S ℝ :=
  ∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) • P t p.1 p.2

/-- Unfolding lemma for `matrixGenFun`. -/
theorem matrixGenFun_def {S : Type*} (P : ℝ → ℕ → ℕ → Matrix S S ℝ) (t z w : ℝ) :
    matrixGenFun P t z w = ∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) • P t p.1 p.2 := rfl

/-- Concrete 3-state gene expression parameter set from Figure 1 (`N = 3`, `u = 3`, `v = 2`,
`δ = 1`) certifying joint satisfiability of `GeneExpressionRates`. -/
def figOneRates : GeneExpressionRates (Fin 3) where
  a
    | 0, 1 => 0.01
    | 0, 2 => 0.01
    | 1, 0 => 0.1
    | 1, 2 => 0.1
    | 2, 0 => 0
    | 2, 1 => 0.01
    | _, _ => 0
  b
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => 1
    | 1, 0 => 1
    | 1, 1 => 5
    | 1, 2 => 1
    | 2, 0 => 0
    | 2, 1 => 1
    | 2, 2 => 5
  u := 3
  v := 2
  δ := 1
  a_diag i := by fin_cases i <;> rfl
  a_nonneg i j hij := by fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  b_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  u_pos := by norm_num
  v_nonneg := by norm_num
  δ_pos := by norm_num

/-- mRNA degradation rate of the Figure 1 model (`u = 3`). -/
@[simp]
lemma figOneRates_u : figOneRates.u = 3 := rfl

/-- Translation rate of the Figure 1 model (`v = 2`). -/
@[simp]
lemma figOneRates_v : figOneRates.v = 2 := rfl

/-- Protein degradation rate of the Figure 1 model (`δ = 1`). -/
@[simp]
lemma figOneRates_δ : figOneRates.δ = 1 := rfl

/-- Verification that the Figure 1 3-state rate matrix `figOneRates.D` is a Markov generator. -/
theorem figOneRates_isMarkovGenerator_D : figOneRates.D.IsMarkovGenerator :=
  figOneRates.isMarkovGenerator_D

end Papers.arxiv_2509_09122
