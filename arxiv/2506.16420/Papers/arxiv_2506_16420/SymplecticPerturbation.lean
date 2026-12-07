module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.Matrix.SymplecticEigenvalues
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# First-Order Matrix Square-Root Expansion of `\Omega(\eta)`

Formalization under standard Lean axioms of the first-order matrix square-root perturbation
expansion `\Omega(\eta) = (A_-(\eta)^{1/2} A_+(\eta) A_-(\eta)^{1/2})^{1/2} = \Omega_0 +
\eta \Omega_1 + \mathcal{O}(\eta^2)` and the `2 × 2` orthogonal diagonalization on each
doubly-degenerate pair `{i, n + i}` (`arXiv:2506.16420v2`, Appendix A.3, lines 1171–1188).
The resulting symplectic-eigenvalue perturbation bounds live in
`Papers/arxiv_2506_16420/SymplecticBlockPerturbation.lean`.

## Main declarations

* `dupFreq`, `symplecticOmega0`: doubly-degenerate diagonal frequency vector and `2n × 2n` block
  matrix `\Omega_0 = \mathrm{diag}(\omega_1^0, \dots, \omega_n^0, \omega_1^0, \dots, \omega_n^0)`.
* `sqrtPerturbMatrix`, `sandwichPerturbMatrix`, `omegaFirstOrderMatrix`,
  `omegaFirstOrderMatrix_eq`: first-order coefficient matrices `C`, `D`, and `\Omega_1` in the
  square-root expansion of `\Omega(\eta) = (A_-(\eta)^{1/2} A_+(\eta) A_-(\eta)^{1/2})^{1/2}` and
  their closed-form entrywise identity.
* `pairIndex`, `pairPerturbationBlock`, `pairPerturbationEigMinus`, `pairPerturbationEigPlus`,
  `exists_orthogonal_diag_pairPerturbationBlock`: restriction of `\Omega_1` to each degenerate
  pair `(i, n + i)` as `(1/2)(B_+ + B_-)` and its `2 × 2` orthogonal diagonalization.
* `cfc_sqrt_first_order_at_diagonal`, `omega_matrix_first_order_expansion`: Sylvester-Lipschitz
  `\mathcal{O}(\eta^2)` expansion of `CFC.sqrt` at a positive diagonal matrix and its iterated
  application to `\Omega(\eta)`.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Appendix A.3
  (lines 1147–1188).

## Formalization Notes

None.
-/

public section
open Matrix Set
open scoped Matrix.Norms.Frobenius MatrixOrder
noncomputable section

namespace Papers.arxiv_2506_16420

/-! ### 1. Doubly-Degenerate Diagonal Matrix and First-Order Coefficient Matrices -/

/-- Duplicated frequency vector `(\omega_1^0, \dots, \omega_n^0, \omega_1^0, \dots, \omega_n^0)`
on `Fin n ⊕ Fin n`. -/
def dupFreq {n : ℕ} (ω₀ : Fin n → ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim ω₀ ω₀

theorem dupFreq_def {n : ℕ} (ω₀ : Fin n → ℝ) : dupFreq ω₀ = Sum.elim ω₀ ω₀ := by rfl

@[simp, grind =]
theorem dupFreq_inl {n : ℕ} (ω₀ : Fin n → ℝ) (i : Fin n) :
    dupFreq ω₀ (Sum.inl i) = ω₀ i := by rfl

@[simp, grind =]
theorem dupFreq_inr {n : ℕ} (ω₀ : Fin n → ℝ) (i : Fin n) :
    dupFreq ω₀ (Sum.inr i) = ω₀ i := by rfl

theorem dupFreq_comp {n : ℕ} (f : ℝ → ℝ) (ω₀ : Fin n → ℝ) (p : Fin n ⊕ Fin n) :
    dupFreq (f ∘ ω₀) p = f (dupFreq ω₀ p) := by
  rcases p with i | i <;> rfl

theorem dupFreq_pos {n : ℕ} {ω₀ : Fin n → ℝ} (hω₀ : ∀ i, 0 < ω₀ i) (p : Fin n ⊕ Fin n) :
    0 < dupFreq ω₀ p := by
  rcases p with i | i <;> exact hω₀ i

/-- Doubly-degenerate `2n × 2n` diagonal block matrix
`\Omega_0 = \mathrm{blockDiag}(\mathrm{diag}(\omega_0), \mathrm{diag}(\omega_0))`. -/
def symplecticOmega0 {n : ℕ} (ω₀ : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal ω₀) 0 0 (Matrix.diagonal ω₀)

theorem symplecticOmega0_def {n : ℕ} (ω₀ : Fin n → ℝ) :
    symplecticOmega0 ω₀ = Matrix.fromBlocks (Matrix.diagonal ω₀) 0 0 (Matrix.diagonal ω₀) := by
  rfl

theorem symplecticOmega0_eq_williamsonDiag {n : ℕ} (ω₀ : Fin n → ℝ) :
    symplecticOmega0 ω₀ = Matrix.williamsonDiag ω₀ :=
  (Matrix.williamsonDiag_def ω₀).symm

theorem symplecticOmega0_eq_diagonal {n : ℕ} (ω₀ : Fin n → ℝ) :
    symplecticOmega0 ω₀ = Matrix.diagonal (dupFreq ω₀) := by
  rw [symplecticOmega0_eq_williamsonDiag, Matrix.williamsonDiag_eq_diagonal_sumElim, dupFreq_def]

@[simp, grind =]
theorem symplecticOmega0_apply {n : ℕ} (ω₀ : Fin n → ℝ) (p q : Fin n ⊕ Fin n) :
    symplecticOmega0 ω₀ p q = if p = q then dupFreq ω₀ p else 0 := by
  rw [symplecticOmega0_eq_diagonal, Matrix.diagonal_apply]

theorem symplecticOmega0_transpose {n : ℕ} (ω₀ : Fin n → ℝ) :
    (symplecticOmega0 ω₀)ᵀ = symplecticOmega0 ω₀ := by
  rw [symplecticOmega0_eq_diagonal, Matrix.diagonal_transpose]

theorem symplecticOmega0_isHermitian {n : ℕ} (ω₀ : Fin n → ℝ) :
    (symplecticOmega0 ω₀).IsHermitian := by
  rw [symplecticOmega0_eq_williamsonDiag]
  exact Matrix.isHermitian_williamsonDiag ω₀

/-- First-order coefficient matrix `C` in the expansion
`A_-(\eta)^{1/2} = \Omega_0^{1/2} + \eta C + \mathcal{O}(\eta^2)`. -/
def sqrtPerturbMatrix {n : ℕ} (ω₀ : Fin n → ℝ)
    (Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun p q ↦
    Bminus p q / (Real.sqrt (dupFreq ω₀ p) + Real.sqrt (dupFreq ω₀ q))

theorem sqrtPerturbMatrix_def {n : ℕ} (ω₀ : Fin n → ℝ)
    (Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    sqrtPerturbMatrix ω₀ Bminus = Matrix.of fun p q ↦
      Bminus p q / (Real.sqrt (dupFreq ω₀ p) + Real.sqrt (dupFreq ω₀ q)) := by rfl

@[simp, grind =]
theorem sqrtPerturbMatrix_apply {n : ℕ} (ω₀ : Fin n → ℝ)
    (Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (p q : Fin n ⊕ Fin n) :
    sqrtPerturbMatrix ω₀ Bminus p q =
      Bminus p q / (Real.sqrt (dupFreq ω₀ p) + Real.sqrt (dupFreq ω₀ q)) := by rfl

/-- First-order coefficient matrix `D` in the sandwich expansion
`A_-(\eta)^{1/2} A_+(\eta) A_-(\eta)^{1/2} = \Omega_0^2 + \eta D + \mathcal{O}(\eta^2)`. -/
def sandwichPerturbMatrix {n : ℕ} (ω₀ : Fin n → ℝ)
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  symplecticOmega0 (fun i ↦ ω₀ i ^ (3 / 2 : ℝ)) * sqrtPerturbMatrix ω₀ Bminus +
    symplecticOmega0 (Real.sqrt ∘ ω₀) * Bplus * symplecticOmega0 (Real.sqrt ∘ ω₀) +
    sqrtPerturbMatrix ω₀ Bminus * symplecticOmega0 (fun i ↦ ω₀ i ^ (3 / 2 : ℝ))

theorem sandwichPerturbMatrix_def {n : ℕ} (ω₀ : Fin n → ℝ)
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    sandwichPerturbMatrix ω₀ Bplus Bminus =
      symplecticOmega0 (fun i ↦ ω₀ i ^ (3 / 2 : ℝ)) * sqrtPerturbMatrix ω₀ Bminus +
        symplecticOmega0 (Real.sqrt ∘ ω₀) * Bplus * symplecticOmega0 (Real.sqrt ∘ ω₀) +
        sqrtPerturbMatrix ω₀ Bminus * symplecticOmega0 (fun i ↦ ω₀ i ^ (3 / 2 : ℝ)) := by rfl

@[simp]
theorem sandwichPerturbMatrix_apply {n : ℕ} (ω₀ : Fin n → ℝ)
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (p q : Fin n ⊕ Fin n) :
    sandwichPerturbMatrix ω₀ Bplus Bminus p q =
      dupFreq ω₀ p ^ (3 / 2 : ℝ) * sqrtPerturbMatrix ω₀ Bminus p q +
        Real.sqrt (dupFreq ω₀ p) * Bplus p q * Real.sqrt (dupFreq ω₀ q) +
        sqrtPerturbMatrix ω₀ Bminus p q * dupFreq ω₀ q ^ (3 / 2 : ℝ) := by
  rw [sandwichPerturbMatrix_def]
  simp only [symplecticOmega0_eq_diagonal, Matrix.add_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  have hp : dupFreq (fun i ↦ ω₀ i ^ (3 / 2 : ℝ)) p = dupFreq ω₀ p ^ (3 / 2 : ℝ) :=
    dupFreq_comp (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) ω₀ p
  have hq : dupFreq (fun i ↦ ω₀ i ^ (3 / 2 : ℝ)) q = dupFreq ω₀ q ^ (3 / 2 : ℝ) :=
    dupFreq_comp (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) ω₀ q
  rw [hp, hq, dupFreq_comp Real.sqrt ω₀ p, dupFreq_comp Real.sqrt ω₀ q]

/-- First-order coefficient matrix `\Omega_1` in the expansion
`\Omega(\eta) = \Omega_0 + \eta \Omega_1 + \mathcal{O}(\eta^2)`. -/
def omegaFirstOrderMatrix {n : ℕ} (ω₀ : Fin n → ℝ)
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun p q ↦
    sandwichPerturbMatrix ω₀ Bplus Bminus p q / (dupFreq ω₀ p + dupFreq ω₀ q)

theorem omegaFirstOrderMatrix_def {n : ℕ} (ω₀ : Fin n → ℝ)
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    omegaFirstOrderMatrix ω₀ Bplus Bminus = Matrix.of fun p q ↦
      sandwichPerturbMatrix ω₀ Bplus Bminus p q / (dupFreq ω₀ p + dupFreq ω₀ q) := by rfl

@[simp, grind =]
theorem omegaFirstOrderMatrix_apply {n : ℕ} (ω₀ : Fin n → ℝ)
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (p q : Fin n ⊕ Fin n) :
    omegaFirstOrderMatrix ω₀ Bplus Bminus p q =
      sandwichPerturbMatrix ω₀ Bplus Bminus p q / (dupFreq ω₀ p + dupFreq ω₀ q) := by rfl

private lemma rpow_three_halves_eq_sqrt_cube {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = Real.sqrt x ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hx]
  norm_num

/-- Explicit algebraic formula for the entries of `\Omega_1` in terms of `B_-` and `B_+ - B_-`. -/
theorem omegaFirstOrderMatrix_eq {n : ℕ} {ω₀ : Fin n → ℝ} (hω₀ : ∀ i, 0 < ω₀ i)
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (p q : Fin n ⊕ Fin n) :
    omegaFirstOrderMatrix ω₀ Bplus Bminus p q =
      Bminus p q +
        (Real.sqrt (dupFreq ω₀ p) * Real.sqrt (dupFreq ω₀ q) /
          (dupFreq ω₀ p + dupFreq ω₀ q)) * (Bplus p q - Bminus p q) := by
  have hp : 0 < dupFreq ω₀ p := dupFreq_pos hω₀ p
  have hq : 0 < dupFreq ω₀ q := dupFreq_pos hω₀ q
  rw [omegaFirstOrderMatrix_apply, sandwichPerturbMatrix_apply, sqrtPerturbMatrix_apply,
    rpow_three_halves_eq_sqrt_cube hp.le, rpow_three_halves_eq_sqrt_cube hq.le]
  set a := Real.sqrt (dupFreq ω₀ p)
  set b := Real.sqrt (dupFreq ω₀ q)
  have ha : 0 < a := Real.sqrt_pos.mpr hp
  have hb : 0 < b := Real.sqrt_pos.mpr hq
  have hpa : dupFreq ω₀ p = a ^ 2 := (Real.sq_sqrt hp.le).symm
  have hqb : dupFreq ω₀ q = b ^ 2 := (Real.sq_sqrt hq.le).symm
  rw [hpa, hqb]
  have hsum1 : a + b ≠ 0 := by linarith
  have hsum2 : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  field_simp [hsum1, hsum2]
  ring

theorem omegaFirstOrderMatrix_transpose {n : ℕ} (ω₀ : Fin n → ℝ)
    {Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hBp : Bplusᵀ = Bplus) (hBm : Bminusᵀ = Bminus) :
    (omegaFirstOrderMatrix ω₀ Bplus Bminus)ᵀ = omegaFirstOrderMatrix ω₀ Bplus Bminus := by
  ext p q
  have hBp_pq : Bplus q p = Bplus p q := congrArg (fun M ↦ M p q) hBp
  have hBm_pq : Bminus q p = Bminus p q := congrArg (fun M ↦ M p q) hBm
  simp only [Matrix.transpose_apply, omegaFirstOrderMatrix_apply, sandwichPerturbMatrix_apply,
    sqrtPerturbMatrix_apply, hBp_pq, hBm_pq]
  rw [add_comm (Real.sqrt (dupFreq ω₀ q)) (Real.sqrt (dupFreq ω₀ p)),
    add_comm (dupFreq ω₀ q) (dupFreq ω₀ p)]
  ring

/-! ### 2. Restriction to `2 × 2` Degenerate Blocks and Orthogonal Diagonalization -/

/-- Index embedding of the `i`-th degenerate pair `{Sum.inl i, Sum.inr i}` into `Fin n ⊕ Fin n`. -/
def pairIndex {n : ℕ} (i : Fin n) (a : Fin 2) : Fin n ⊕ Fin n :=
  if a = 0 then Sum.inl i else Sum.inr i

theorem pairIndex_def {n : ℕ} (i : Fin n) (a : Fin 2) :
    pairIndex i a = if a = 0 then Sum.inl i else Sum.inr i := by rfl

@[simp, grind =]
theorem pairIndex_zero {n : ℕ} (i : Fin n) : pairIndex i 0 = Sum.inl i := by rfl

@[simp, grind =]
theorem pairIndex_one {n : ℕ} (i : Fin n) : pairIndex i 1 = Sum.inr i := by rfl

@[simp]
theorem dupFreq_pairIndex {n : ℕ} (ω₀ : Fin n → ℝ) (i : Fin n) (a : Fin 2) :
    dupFreq ω₀ (pairIndex i a) = ω₀ i := by
  fin_cases a <;> rfl

/-- The `2 × 2` first-order perturbation block `(1/2)(B_+ + B_-)` on the `i`-th degenerate pair
`{Sum.inl i, Sum.inr i}`. -/
def pairPerturbationBlock {n : ℕ}
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (i : Fin n) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦
    (1 / 2 : ℝ) * (Bplus (pairIndex i a) (pairIndex i b) +
      Bminus (pairIndex i a) (pairIndex i b))

theorem pairPerturbationBlock_def {n : ℕ}
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (i : Fin n) :
    pairPerturbationBlock Bplus Bminus i = Matrix.of fun a b ↦
      (1 / 2 : ℝ) * (Bplus (pairIndex i a) (pairIndex i b) +
        Bminus (pairIndex i a) (pairIndex i b)) := by rfl

@[simp, grind =]
theorem pairPerturbationBlock_apply {n : ℕ}
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (i : Fin n) (a b : Fin 2) :
    pairPerturbationBlock Bplus Bminus i a b =
      (1 / 2 : ℝ) * (Bplus (pairIndex i a) (pairIndex i b) +
        Bminus (pairIndex i a) (pairIndex i b)) := by rfl

/-- On each degenerate pair `{Sum.inl i, Sum.inr i}`, `\Omega_1` coincides with
`pairPerturbationBlock Bplus Bminus i`. -/
theorem omegaFirstOrderMatrix_pairIndex {n : ℕ} {ω₀ : Fin n → ℝ} (hω₀ : ∀ i, 0 < ω₀ i)
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (i : Fin n) (a b : Fin 2) :
    omegaFirstOrderMatrix ω₀ Bplus Bminus (pairIndex i a) (pairIndex i b) =
      pairPerturbationBlock Bplus Bminus i a b := by
  rw [omegaFirstOrderMatrix_eq hω₀, dupFreq_pairIndex, dupFreq_pairIndex,
    Real.mul_self_sqrt (hω₀ i).le, pairPerturbationBlock_apply]
  have hne : ω₀ i + ω₀ i ≠ 0 := by linarith [hω₀ i]
  field_simp [hne, (hω₀ i).ne']
  ring

theorem pairPerturbationBlock_transpose {n : ℕ}
    {Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hBp : Bplusᵀ = Bplus) (hBm : Bminusᵀ = Bminus) (i : Fin n) :
    (pairPerturbationBlock Bplus Bminus i)ᵀ = pairPerturbationBlock Bplus Bminus i := by
  ext a b
  have h1 : Bplus (pairIndex i b) (pairIndex i a) = Bplus (pairIndex i a) (pairIndex i b) :=
    congrArg (fun M ↦ M (pairIndex i a) (pairIndex i b)) hBp
  have h2 : Bminus (pairIndex i b) (pairIndex i a) = Bminus (pairIndex i a) (pairIndex i b) :=
    congrArg (fun M ↦ M (pairIndex i a) (pairIndex i b)) hBm
  simp [h1, h2]

/-- Lower eigenvalue `\lambda_{i,-}` of `pairPerturbationBlock Bplus Bminus i`. -/
def pairPerturbationEigMinus {n : ℕ}
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (i : Fin n) : ℝ :=
  let P := pairPerturbationBlock Bplus Bminus i
  (P 0 0 + P 1 1 - Real.sqrt ((P 0 0 - P 1 1) ^ 2 + 4 * P 0 1 ^ 2)) / 2

/-- Upper eigenvalue `\lambda_{i,+}` of `pairPerturbationBlock Bplus Bminus i`. -/
def pairPerturbationEigPlus {n : ℕ}
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (i : Fin n) : ℝ :=
  let P := pairPerturbationBlock Bplus Bminus i
  (P 0 0 + P 1 1 + Real.sqrt ((P 0 0 - P 1 1) ^ 2 + 4 * P 0 1 ^ 2)) / 2

theorem pairPerturbationEigMinus_def {n : ℕ}
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (i : Fin n) :
    pairPerturbationEigMinus Bplus Bminus i =
      (pairPerturbationBlock Bplus Bminus i 0 0 + pairPerturbationBlock Bplus Bminus i 1 1 -
        Real.sqrt ((pairPerturbationBlock Bplus Bminus i 0 0 -
          pairPerturbationBlock Bplus Bminus i 1 1) ^ 2 +
          4 * pairPerturbationBlock Bplus Bminus i 0 1 ^ 2)) / 2 := by rfl

theorem pairPerturbationEigPlus_def {n : ℕ}
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (i : Fin n) :
    pairPerturbationEigPlus Bplus Bminus i =
      (pairPerturbationBlock Bplus Bminus i 0 0 + pairPerturbationBlock Bplus Bminus i 1 1 +
        Real.sqrt ((pairPerturbationBlock Bplus Bminus i 0 0 -
          pairPerturbationBlock Bplus Bminus i 1 1) ^ 2 +
          4 * pairPerturbationBlock Bplus Bminus i 0 1 ^ 2)) / 2 := by rfl

theorem pairPerturbationEigMinus_le_eigPlus {n : ℕ}
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (i : Fin n) :
    pairPerturbationEigMinus Bplus Bminus i ≤ pairPerturbationEigPlus Bplus Bminus i := by
  rw [pairPerturbationEigMinus_def, pairPerturbationEigPlus_def]
  linarith [Real.sqrt_nonneg ((pairPerturbationBlock Bplus Bminus i 0 0 -
    pairPerturbationBlock Bplus Bminus i 1 1) ^ 2 +
    4 * pairPerturbationBlock Bplus Bminus i 0 1 ^ 2)]

/-- Explicit simplification of `pairPerturbationEigMinus` and `pairPerturbationEigPlus` when the
two diagonal entries of `pairPerturbationBlock` coincide (`[[d, b], [b, d]]`). -/
theorem pairPerturbationEig_of_diag_eq {n : ℕ}
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (i : Fin n) {d b : ℝ}
    (h00 : pairPerturbationBlock Bplus Bminus i 0 0 = d)
    (h11 : pairPerturbationBlock Bplus Bminus i 1 1 = d)
    (h01 : pairPerturbationBlock Bplus Bminus i 0 1 = b) :
    pairPerturbationEigMinus Bplus Bminus i = d - |b| ∧
      pairPerturbationEigPlus Bplus Bminus i = d + |b| := by
  have hsq : Real.sqrt ((d - d) ^ 2 + 4 * b ^ 2) = 2 * |b| := by
    rw [sub_self, zero_pow two_ne_zero, zero_add,
      show 4 * b ^ 2 = (2 * b) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  rw [pairPerturbationEigMinus_def, pairPerturbationEigPlus_def, h00, h11, h01, hsq]
  constructor <;> ring

private lemma exists_orthogonal_diag_symm_fin2 (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hP : P 1 0 = P 0 1) :
    let δ := Real.sqrt ((P 0 0 - P 1 1) ^ 2 + 4 * P 0 1 ^ 2)
    let lamM := (P 0 0 + P 1 1 - δ) / 2
    let lamP := (P 0 0 + P 1 1 + δ) / 2
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ,
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ Qᵀ * P * Q = Matrix.diagonal ![lamM, lamP] := by
  intro δ lamM lamP
  by_cases hb : P 0 1 = 0
  · by_cases had : P 0 0 ≤ P 1 1
    · have hδ : δ = P 1 1 - P 0 0 := by
        dsimp [δ]
        rw [hb, zero_pow two_ne_zero, mul_zero, add_zero,
          show (P 0 0 - P 1 1) ^ 2 = (P 1 1 - P 0 0) ^ 2 by ring,
          Real.sqrt_sq (by linarith)]
      refine ⟨1, by simp, by simp, ?_⟩
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [lamM, lamP, hδ, hb, hP] <;> ring
    · push Not at had
      have hδ : δ = P 0 0 - P 1 1 := by
        dsimp [δ]
        rw [hb, zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_sq (by linarith)]
      let Q : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun r c ↦ if r = c then 0 else 1
      refine ⟨Q, ?_, ?_, ?_⟩
      · ext r c; fin_cases r <;> fin_cases c <;>
          simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
      · ext r c; fin_cases r <;> fin_cases c <;>
          simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
      · ext r c; fin_cases r <;> fin_cases c <;>
          simp [Q, lamM, lamP, hδ, hb, hP, Matrix.mul_apply, Fin.sum_univ_two]
  · have hδ_sq : δ ^ 2 = (P 0 0 - P 1 1) ^ 2 + 4 * P 0 1 ^ 2 :=
      Real.sq_sqrt (by positivity)
    let u := P 0 0 - P 1 1 - δ
    let v := 2 * P 0 1
    have hv_ne : v ≠ 0 := mul_ne_zero two_ne_zero hb
    have huv_pos : 0 < u ^ 2 + v ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv_ne)
    let r := Real.sqrt (u ^ 2 + v ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr huv_pos
    have hr_sq : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt huv_pos.le
    let c₀ := u / r
    let s₀ := v / r
    have hcs : c₀ ^ 2 + s₀ ^ 2 = 1 := by
      dsimp [c₀, s₀]
      rw [div_pow, div_pow, ← add_div, ← hr_sq, div_self (pow_ne_zero 2 hr_pos.ne')]
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then c₀ else -s₀) else (if j = 0 then s₀ else c₀)
    have hQTQ : Qᵀ * Q = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hcs]
    have hQQT : Q * Qᵀ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hcs]
    refine ⟨Q, hQTQ, hQQT, ?_⟩
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
    have hr_sq' : r ^ 2 = (P 0 0 - P 1 1 - δ) ^ 2 + (2 * P 0 1) ^ 2 := hr_sq
    have hδ_cub : δ ^ 3 = δ * ((P 0 0 - P 1 1) ^ 2 + 4 * P 0 1 ^ 2) := by
      calc δ ^ 3 = δ * δ ^ 2 := by ring
        _ = δ * ((P 0 0 - P 1 1) ^ 2 + 4 * P 0 1 ^ 2) := by rw [hδ_sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one,
        Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hP, c₀, s₀]
    · field_simp [hr2]
      dsimp [u, v, lamM]
      rw [hr_sq']
      ring_nf
      rw [hδ_cub, hδ_sq]
      ring
    · field_simp [hr2]
      dsimp [u, v]
      ring_nf
      rw [hδ_sq]
      ring
    · field_simp [hr2]
      dsimp [u, v]
      ring_nf
      rw [hδ_sq]
      ring
    · field_simp [hr2]
      dsimp [u, v, lamP]
      rw [hr_sq']
      ring_nf
      rw [hδ_cub, hδ_sq]
      ring

/-- Orthogonal diagonalization of `pairPerturbationBlock Bplus Bminus i` into
`diag(\lambda_{i,-}, \lambda_{i,+})`. -/
theorem exists_orthogonal_diag_pairPerturbationBlock {n : ℕ}
    {Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hBp : Bplusᵀ = Bplus) (hBm : Bminusᵀ = Bminus) (i : Fin n) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ,
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
        Qᵀ * pairPerturbationBlock Bplus Bminus i * Q =
          Matrix.diagonal ![pairPerturbationEigMinus Bplus Bminus i,
            pairPerturbationEigPlus Bplus Bminus i] := by
  have hsymm := pairPerturbationBlock_transpose hBp hBm i
  have h10 : pairPerturbationBlock Bplus Bminus i 1 0 = pairPerturbationBlock Bplus Bminus i 0 1 :=
    congrArg (fun M ↦ M 0 1) hsymm
  exact exists_orthogonal_diag_symm_fin2 (pairPerturbationBlock Bplus Bminus i) h10

/-! ### 3. Sylvester-Lipschitz Square-Root Bound and `\Omega(\eta)` Expansion -/

private lemma frobenius_norm_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    ‖A‖ ^ 2 = ∑ p, ∑ q, (A p q) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ p : ι, ∑ q : ι, ‖A p q‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
  norm_num

private lemma frobenius_norm_le_of_entry_le {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ p q, |A p q| ≤ c) :
    ‖A‖ ≤ (Fintype.card ι : ℝ) * c := by
  have hsq : ‖A‖ ^ 2 ≤ ((Fintype.card ι : ℝ) * c) ^ 2 := by
    rw [frobenius_norm_sq]
    have h1 : ∀ p q : ι, (A p q) ^ 2 ≤ c ^ 2 := fun p q ↦ by
      rw [← sq_abs (A p q)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h p q) 2
    calc ∑ p : ι, ∑ q : ι, (A p q) ^ 2
        ≤ ∑ _p : ι, ∑ _q : ι, c ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ h1 p q
      _ = ((Fintype.card ι : ℝ) * c) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)

private lemma abs_dotProduct_mulVec_le_frobenius {ι : Type*} [Fintype ι] (E : Matrix ι ι ℝ)
    (v : ι → ℝ) :
    |v ⬝ᵥ (E *ᵥ v)| ≤ ‖E‖ * (v ⬝ᵥ v) := by
  have h1 : v ⬝ᵥ (E *ᵥ v) = ∑ x : ι × ι, E x.1 x.2 * (v x.1 * v x.2) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun x ↦ E x.1 x.2) (fun x ↦ v x.1 * v x.2)
  have hE : (∑ x : ι × ι, (E x.1 x.2) ^ 2) = ‖E‖ ^ 2 := by
    rw [frobenius_norm_sq, ← Fintype.sum_prod_type']
  have hv : (∑ x : ι × ι, (v x.1 * v x.2) ^ 2) = (v ⬝ᵥ v) ^ 2 := by
    rw [Fintype.sum_prod_type]
    calc ∑ a : ι, ∑ b : ι, (v a * v b) ^ 2
        = ∑ a : ι, ∑ b : ι, v a ^ 2 * v b ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      _ = (∑ a : ι, v a ^ 2) * (∑ b : ι, v b ^ 2) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (v ⬝ᵥ v) ^ 2 := by simp only [dotProduct, sq]
  rw [← h1, hE, hv] at hcs
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hcs.trans_eq (mul_pow ‖E‖ (v ⬝ᵥ v) 2).symm)
    (mul_nonneg (norm_nonneg _) hvv))

private lemma sylvester_frobenius_bound {ι : Type*} [Fintype ι]
    {P Q : Matrix ι ι ℝ} (hP : Pᵀ = P) (hQ : Qᵀ = Q) {μ : ℝ} (hμ : 0 < μ)
    (hP_lb : ∀ v : ι → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (P *ᵥ v))
    (hQ_lb : ∀ v : ι → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q *ᵥ v)) :
    ‖P - Q‖ ≤ (2 * μ)⁻¹ * ‖P * P - Q * Q‖ := by
  let X := P - Q
  let R := P * P - Q * Q
  have hX : Xᵀ = X := by simp [X, hP, hQ]
  have hR_eq : R = P * X + X * Q := by dsimp [X, R]; noncomm_ring
  have hleft : μ * ‖X‖ ^ 2 ≤ ∑ p, ∑ q, X p q * (P * X) p q := by
    have hsum : (∑ p, ∑ q, X p q * (P * X) p q) =
        ∑ q, (fun p ↦ X p q) ⬝ᵥ (P *ᵥ fun p ↦ X p q) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum]
    rw [hsum, frobenius_norm_sq, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    simpa [dotProduct, sq] using hP_lb (fun p ↦ X p q)
  have hright : μ * ‖X‖ ^ 2 ≤ ∑ p, ∑ q, X p q * (X * Q) p q := by
    have hsum : (∑ p, ∑ q, X p q * (X * Q) p q) =
        ∑ p, (fun q ↦ X p q) ⬝ᵥ (Q *ᵥ fun q ↦ X p q) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hQrq : Q r q = Q q r := congrArg (fun M ↦ M q r) hQ
      rw [hQrq]; ring
    rw [hsum, frobenius_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    simpa [dotProduct, sq] using hQ_lb (fun q ↦ X p q)
  have hcomb : 2 * μ * ‖X‖ ^ 2 ≤ ∑ p, ∑ q, X p q * R p q := by
    have hsplit : (∑ p, ∑ q, X p q * R p q) =
        (∑ p, ∑ q, X p q * (P * X) p q) + ∑ p, ∑ q, X p q * (X * Q) p q := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hR_eq, Matrix.add_apply, mul_add]
    linarith
  have hyoung : (∑ p, ∑ q, X p q * R p q) ≤ μ * ‖X‖ ^ 2 + (4 * μ)⁻¹ * ‖R‖ ^ 2 := by
    rw [frobenius_norm_sq X, frobenius_norm_sq R, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hsq : 0 ≤ (4 * μ)⁻¹ * (2 * μ * X p q - R p q) ^ 2 := by positivity
    have hid : μ * X p q ^ 2 + (4 * μ)⁻¹ * R p q ^ 2 - X p q * R p q =
        (4 * μ)⁻¹ * (2 * μ * X p q - R p q) ^ 2 := by
      field_simp [hμ.ne']
      ring
    linarith
  have hsq : ‖X‖ ^ 2 ≤ ((2 * μ)⁻¹ * ‖R‖) ^ 2 := by
    have h1 : μ * ‖X‖ ^ 2 ≤ (4 * μ)⁻¹ * ‖R‖ ^ 2 := by linarith
    have h2 : ‖X‖ ^ 2 ≤ μ⁻¹ * ((4 * μ)⁻¹ * ‖R‖ ^ 2) := by
      rwa [le_inv_mul_iff₀ hμ]
    calc ‖X‖ ^ 2 ≤ μ⁻¹ * ((4 * μ)⁻¹ * ‖R‖ ^ 2) := h2
      _ = ((2 * μ)⁻¹ * ‖R‖) ^ 2 := by field_simp [hμ.ne']; ring
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)

private lemma posDef_sqrt_quad_lower_bound {ι : Type*} [Fintype ι]
    {A P : Matrix ι ι ℝ} (hP_pos : P.PosDef) (hP_sq : P * P = A) {c : ℝ}
    (hquad : ∀ v : ι → ℝ, c ^ 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) :
    ∀ v : ι → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (P *ᵥ v) := fun v ↦ by
  classical
  have hP_herm : P.IsHermitian := hP_pos.isHermitian
  let U : Matrix ι ι ℝ := (hP_herm.eigenvectorUnitary : Matrix ι ι ℝ)
  let ev : ι → ℝ := hP_herm.eigenvalues
  have hUTU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hP_herm.eigenvectorUnitary
  have hUUT : U * Uᵀ = 1 := mul_eq_one_comm.mp hUTU
  have hUdiag : Uᵀ * P * U = Matrix.diagonal ev := by
    have h1 : Uᵀ * P * U = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
      simpa [U, ev, Matrix.star_eq_conjTranspose] using
        hP_herm.conjStarAlgAut_star_eigenvectorUnitary
    exact h1.trans rfl
  have hPU : P * U = U * Matrix.diagonal ev := by
    calc P * U = (U * Uᵀ) * P * U := by rw [hUUT, Matrix.one_mul]
      _ = U * (Uᵀ * P * U) := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal ev := by rw [hUdiag]
  have hAU : A * U = U * Matrix.diagonal (fun k ↦ ev k ^ 2) := by
    calc A * U = P * (P * U) := by rw [← Matrix.mul_assoc, hP_sq]
      _ = P * (U * Matrix.diagonal ev) := by rw [hPU]
      _ = (P * U) * Matrix.diagonal ev := by rw [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal ev * Matrix.diagonal ev) := by rw [hPU, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k ↦ ev k ^ 2) := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext k; ring
  have hev_ge : ∀ k : ι, c ≤ ev k := fun k ↦ by
    let uk : ι → ℝ := fun p ↦ U p k
    have huk_norm : uk ⬝ᵥ uk = 1 := by
      have h1 := congrArg (fun M ↦ M k k) hUTU
      simpa [uk, dotProduct, Matrix.mul_apply, Matrix.one_apply] using h1
    have hAuk : A *ᵥ uk = ev k ^ 2 • uk := by
      ext p
      have h1 := congrArg (fun M ↦ M p k) hAU
      simp only [Matrix.mul_apply, Matrix.diagonal_apply] at h1
      simpa [uk, Matrix.mulVec, dotProduct, mul_comm] using h1
    have hlb := hquad uk
    rw [hAuk, dotProduct_smul, smul_eq_mul, huk_norm, mul_one, mul_one] at hlb
    have hev_pos : 0 < ev k := hP_pos.eigenvalues_pos k
    exact nonneg_le_nonneg_of_sq_le_sq hev_pos.le (by simpa only [sq] using hlb)
  let w : ι → ℝ := Uᵀ *ᵥ v
  have hv_eq : v = U *ᵥ w := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]
  have hvw_norm : v ⬝ᵥ v = w ⬝ᵥ w := by
    calc v ⬝ᵥ v = v ⬝ᵥ (U *ᵥ w) := by nth_rw 2 [hv_eq]
      _ = (v ᵥ* U) ⬝ᵥ w := Matrix.dotProduct_mulVec v U w
      _ = w ⬝ᵥ w := by rw [← Matrix.mulVec_transpose]
  have hPvw : v ⬝ᵥ (P *ᵥ v) = ∑ k, ev k * w k ^ 2 := by
    calc v ⬝ᵥ (P *ᵥ v)
        = (P *ᵥ (U *ᵥ w)) ⬝ᵥ (U *ᵥ w) := by rw [hv_eq, dotProduct_comm]
      _ = ((P *ᵥ (U *ᵥ w)) ᵥ* U) ⬝ᵥ w := Matrix.dotProduct_mulVec _ U w
      _ = (Uᵀ *ᵥ (P *ᵥ (U *ᵥ w))) ⬝ᵥ w := by rw [Matrix.mulVec_transpose]
      _ = ((Uᵀ * P * U) *ᵥ w) ⬝ᵥ w := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = w ⬝ᵥ (Matrix.diagonal ev *ᵥ w) := by rw [hUdiag, dotProduct_comm]
      _ = ∑ k, ev k * w k ^ 2 := by
          simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
  rw [hvw_norm, hPvw, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hwk : 0 ≤ w k ^ 2 := sq_nonneg (w k)
  simpa [sq] using mul_le_mul_of_nonneg_right (hev_ge k) hwk

/-- **First-Order Matrix Square-Root Expansion at a Positive Diagonal Matrix**:
if `M(\eta) = \mathrm{diag}(d) + \eta \Delta + \mathcal{O}(\eta^2)` is symmetric with `d > 0`,
then for small `\eta \ge 0`, `M(\eta)` is positive-definite and
`CFC.sqrt (M \eta) = \mathrm{diag}(\sqrt{d}) + \eta C_\Delta + \mathcal{O}(\eta^2)` where
`(C_\Delta)_{pq} = \Delta_{pq} / (\sqrt{d_p} + \sqrt{d_q})`. -/
theorem cfc_sqrt_first_order_at_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ k, 0 < d k) (Δ : Matrix ι ι ℝ) (hΔ : Δᵀ = Δ)
    (M : ℝ → Matrix ι ι ℝ) {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (hMsymm : ∀ η ∈ Set.Ico 0 δ, (M η)ᵀ = M η)
    (hM : ∀ η ∈ Set.Ico 0 δ, ‖M η - (Matrix.diagonal d + η • Δ)‖ ≤ K * η ^ 2) :
    ∃ K' > 0, ∃ δ' > 0, δ' ≤ δ ∧ ∀ η ∈ Set.Ico 0 δ',
      (M η).PosDef ∧
        ‖CFC.sqrt (M η) -
          (Matrix.diagonal (Real.sqrt ∘ d) +
            η • Matrix.of fun p q ↦ Δ p q / (Real.sqrt (d p) + Real.sqrt (d q)))‖ ≤
          K' * η ^ 2 := by
  by_cases hne : Nonempty ι
  · classical
    have hne_univ : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    let m₀ : ℝ := Finset.univ.inf' hne_univ d
    have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff hne_univ).mpr fun k _ ↦ hd k
    have hm₀_le : ∀ k, m₀ ≤ d k := fun k ↦ Finset.inf'_le d (Finset.mem_univ k)
    let Cmat : Matrix ι ι ℝ := Matrix.of fun p q ↦ Δ p q / (Real.sqrt (d p) + Real.sqrt (d q))
    have hC_symm : Cmatᵀ = Cmat := by
      ext p q
      have hΔpq : Δ q p = Δ p q := congrArg (fun N ↦ N p q) hΔ
      simp only [Cmat, Matrix.transpose_apply, Matrix.of_apply, hΔpq]
      rw [add_comm (Real.sqrt (d q)) (Real.sqrt (d p))]
    let δ₁ := min δ (min 1 (min (m₀ / (2 * (1 + ‖Δ‖ + K))) (Real.sqrt m₀ / (2 * (1 + ‖Cmat‖)))))
    have hδ₁_pos : 0 < δ₁ := by
      refine lt_min hδ (lt_min zero_lt_one (lt_min ?_ ?_)) <;> positivity
    have hδ₁_le : δ₁ ≤ δ := min_le_left _ _
    let μ := Real.sqrt m₀ / 2
    have hμ_pos : 0 < μ := by positivity
    let K' := (2 * μ)⁻¹ * (K + ‖Cmat * Cmat‖) + 1
    have hK'_pos : 0 < K' := by positivity
    refine ⟨K', hK'_pos, δ₁, hδ₁_pos, hδ₁_le, fun η hη ↦ ?_⟩
    have hη_nonneg : 0 ≤ η := hη.1
    have hη_lt : η < δ₁ := hη.2
    have hη_Ico : η ∈ Set.Ico 0 δ := ⟨hη_nonneg, lt_of_lt_of_le hη_lt hδ₁_le⟩
    have hη_le_one : η ≤ 1 := le_of_lt (lt_of_lt_of_le hη_lt
      ((min_le_right _ _).trans (min_le_left _ _)))
    have hη_m₀ : η < m₀ / (2 * (1 + ‖Δ‖ + K)) := lt_of_lt_of_le hη_lt
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hη_C : η < Real.sqrt m₀ / (2 * (1 + ‖Cmat‖)) := lt_of_lt_of_le hη_lt
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hdiff_M : ‖M η - Matrix.diagonal d‖ ≤ (3 / 4) * m₀ := by
      have htri : ‖M η - Matrix.diagonal d‖ ≤
          ‖M η - (Matrix.diagonal d + η • Δ)‖ + ‖η • Δ‖ := by
        simpa [sub_eq_add_neg, add_assoc] using
          norm_add_le (M η - (Matrix.diagonal d + η • Δ)) (η • Δ)
      have hsmul : ‖η • Δ‖ = η * ‖Δ‖ := by
        rw [norm_smul, Real.norm_of_nonneg hη_nonneg]
      have hη2 : η ^ 2 ≤ η := by nlinarith
      have h1 : 2 * (1 + ‖Δ‖ + K) * η < m₀ := by
        have hpos_den : 0 < 2 * (1 + ‖Δ‖ + K) := by positivity
        rwa [lt_div_iff₀ hpos_den, mul_comm] at hη_m₀
      have hM_bd := hM η hη_Ico
      nlinarith [norm_nonneg Δ]
    have hM_quad : ∀ v : ι → ℝ, μ ^ 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M η *ᵥ v) := fun v ↦ by
      have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun k _ ↦ by
        simpa only [sq] using mul_self_nonneg (v k)
      have hdiag_lb : m₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.diagonal d *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hvk : 0 ≤ v k * v k := mul_self_nonneg (v k)
        nlinarith [hm₀_le k]
      have herr := abs_dotProduct_mulVec_le_frobenius (M η - Matrix.diagonal d) v
      have hsplit : v ⬝ᵥ (M η *ᵥ v) = v ⬝ᵥ (Matrix.diagonal d *ᵥ v) +
          v ⬝ᵥ ((M η - Matrix.diagonal d) *ᵥ v) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]; ring
      have hμ2 : μ ^ 2 = m₀ / 4 := by
        dsimp [μ]; rw [div_pow, Real.sq_sqrt hm₀_pos.le]; ring
      rw [hμ2]
      linarith [(abs_le.mp herr).1, mul_le_mul_of_nonneg_right hdiff_M hvv]
    have hM_herm : (M η).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hMsymm η hη_Ico
    have hM_pos : (M η).PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm fun v hv ↦ by
      have hvv_pos : 0 < v ⬝ᵥ v := by
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
        exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
          ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
      have hlb := hM_quad v
      have hpos : 0 < μ ^ 2 * (v ⬝ᵥ v) := mul_pos (sq_pos_of_pos hμ_pos) hvv_pos
      simpa using lt_of_lt_of_le hpos hlb
    have hP_pos : (CFC.sqrt (M η)).PosDef := Matrix.isStrictlyPositive_iff_posDef.mp
      (IsStrictlyPositive.sqrt (M η) hM_pos.isStrictlyPositive)
    have hP_symm : (CFC.sqrt (M η))ᵀ = CFC.sqrt (M η) := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP_pos.isHermitian.eq
    have hP_sq : CFC.sqrt (M η) * CFC.sqrt (M η) = M η :=
      CFC.sqrt_mul_sqrt_self (M η) hM_pos.posSemidef.nonneg
    have hP_lb := posDef_sqrt_quad_lower_bound hP_pos hP_sq hM_quad
    let Q := Matrix.diagonal (Real.sqrt ∘ d) + η • Cmat
    have hQ_symm : Qᵀ = Q := by
      simp [Q, Matrix.diagonal_transpose, hC_symm]
    have hQ_lb : ∀ v : ι → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q *ᵥ v) := fun v ↦ by
      have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun k _ ↦ by
        simpa only [sq] using mul_self_nonneg (v k)
      have hdiag_lb : Real.sqrt m₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.diagonal (Real.sqrt ∘ d) *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hm₀_le k)) (mul_self_nonneg (v k))
        exact hk.trans_eq (by ring)
      have herr := abs_dotProduct_mulVec_le_frobenius (η • Cmat) v
      have hsmul : ‖η • Cmat‖ ≤ Real.sqrt m₀ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hη_nonneg]
        have hpos_den : 0 < 2 * (1 + ‖Cmat‖) := by positivity
        have h1 : 2 * (1 + ‖Cmat‖) * η < Real.sqrt m₀ := by
          rwa [lt_div_iff₀ hpos_den, mul_comm] at hη_C
        nlinarith [norm_nonneg Cmat]
      have hsplit : v ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Matrix.diagonal (Real.sqrt ∘ d) *ᵥ v) +
          v ⬝ᵥ ((η • Cmat) *ᵥ v) := by
        dsimp [Q]; rw [Matrix.add_mulVec, dotProduct_add]
      dsimp [μ]
      linarith [(abs_le.mp herr).1, mul_le_mul_of_nonneg_right hsmul hvv]
    have hQ_sq : Q * Q = Matrix.diagonal d + η • Δ + η ^ 2 • (Cmat * Cmat) := by
      have hD2 : Matrix.diagonal (Real.sqrt ∘ d) * Matrix.diagonal (Real.sqrt ∘ d) =
          Matrix.diagonal d := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext k; exact Real.mul_self_sqrt (hd k).le
      have hSyl : Matrix.diagonal (Real.sqrt ∘ d) * Cmat +
          Cmat * Matrix.diagonal (Real.sqrt ∘ d) = Δ := by
        ext p q
        simp only [Cmat, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
          Function.comp_apply, Matrix.of_apply]
        have hsum_pos : 0 < Real.sqrt (d p) + Real.sqrt (d q) :=
          add_pos (Real.sqrt_pos.mpr (hd p)) (Real.sqrt_pos.mpr (hd q))
        field_simp [hsum_pos.ne']
      dsimp [Q]
      calc (Matrix.diagonal (Real.sqrt ∘ d) + η • Cmat) *
              (Matrix.diagonal (Real.sqrt ∘ d) + η • Cmat)
          = Matrix.diagonal (Real.sqrt ∘ d) * Matrix.diagonal (Real.sqrt ∘ d) +
              η • (Matrix.diagonal (Real.sqrt ∘ d) * Cmat +
                Cmat * Matrix.diagonal (Real.sqrt ∘ d)) +
              (η * η) • (Cmat * Cmat) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Algebra.smul_mul_assoc,
              Algebra.mul_smul_comm, smul_smul, smul_add]
            abel
        _ = Matrix.diagonal d + η • Δ + η ^ 2 • (Cmat * Cmat) := by
            rw [hD2, hSyl, sq]
    have hsyl := sylvester_frobenius_bound hP_symm hQ_symm hμ_pos hP_lb hQ_lb
    refine ⟨hM_pos, ?_⟩
    have hdiff_sq : ‖CFC.sqrt (M η) * CFC.sqrt (M η) - Q * Q‖ ≤
        (K + ‖Cmat * Cmat‖) * η ^ 2 := by
      rw [hP_sq, hQ_sq,
        show M η - (Matrix.diagonal d + η • Δ + η ^ 2 • (Cmat * Cmat)) =
          (M η - (Matrix.diagonal d + η • Δ)) - η ^ 2 • (Cmat * Cmat) by abel]
      calc ‖(M η - (Matrix.diagonal d + η • Δ)) - η ^ 2 • (Cmat * Cmat)‖
          ≤ ‖M η - (Matrix.diagonal d + η • Δ)‖ + ‖η ^ 2 • (Cmat * Cmat)‖ := norm_sub_le _ _
        _ ≤ K * η ^ 2 + ‖Cmat * Cmat‖ * η ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg (sq_nonneg η), mul_comm (η ^ 2)]
            linarith [hM η hη_Ico]
        _ = (K + ‖Cmat * Cmat‖) * η ^ 2 := by ring
    calc ‖CFC.sqrt (M η) - Q‖ ≤ (2 * μ)⁻¹ * ‖CFC.sqrt (M η) * CFC.sqrt (M η) - Q * Q‖ := hsyl
      _ ≤ (2 * μ)⁻¹ * ((K + ‖Cmat * Cmat‖) * η ^ 2) :=
          mul_le_mul_of_nonneg_left hdiff_sq (by positivity)
      _ ≤ K' * η ^ 2 := by
          dsimp [K']; nlinarith [sq_nonneg η]
  · have hEmpty : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨1, zero_lt_one, δ, hδ, le_rfl, fun η _ ↦ ⟨?_, ?_⟩⟩
    · refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (by ext i j; exact hEmpty.elim i) fun v hv ↦ ?_
      exact False.elim (hv (funext fun i ↦ hEmpty.elim i))
    · have hzero : CFC.sqrt (M η) -
          (Matrix.diagonal (Real.sqrt ∘ d) +
            η • Matrix.of fun p q ↦ Δ p q / (Real.sqrt (d p) + Real.sqrt (d q))) = 0 := by
        ext i j; exact hEmpty.elim i
      rw [hzero, norm_zero]
      positivity

/-- Iterated `\mathcal{O}(\eta^2)` expansion of
`\Omega(\eta) = (A_-(\eta)^{1/2} A_+(\eta) A_-(\eta)^{1/2})^{1/2}` around `\Omega_0`. -/
theorem omega_matrix_first_order_expansion {n : ℕ} {ω₀ : Fin n → ℝ} (hω₀ : ∀ i, 0 < ω₀ i)
    (Aplus Aminus : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hBp : Bplusᵀ = Bplus) (hBm : Bminusᵀ = Bminus)
    {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (hAp_symm : ∀ η ∈ Set.Ico 0 δ, (Aplus η)ᵀ = Aplus η)
    (hAm_symm : ∀ η ∈ Set.Ico 0 δ, (Aminus η)ᵀ = Aminus η)
    (hAp : ∀ η ∈ Set.Ico 0 δ, ‖Aplus η - (symplecticOmega0 ω₀ + η • Bplus)‖ ≤ K * η ^ 2)
    (hAm : ∀ η ∈ Set.Ico 0 δ, ‖Aminus η - (symplecticOmega0 ω₀ + η • Bminus)‖ ≤ K * η ^ 2) :
    ∃ K_Ω > 0, ∃ δ_Ω > 0, δ_Ω ≤ δ ∧ ∀ η ∈ Set.Ico 0 δ_Ω,
      (Aplus η).PosDef ∧ (Aminus η).PosDef ∧
        (CFC.sqrt (CFC.sqrt (Aminus η) * Aplus η * CFC.sqrt (Aminus η))).PosDef ∧
        ‖CFC.sqrt (CFC.sqrt (Aminus η) * Aplus η * CFC.sqrt (Aminus η)) -
          (symplecticOmega0 ω₀ + η • omegaFirstOrderMatrix ω₀ Bplus Bminus)‖ ≤ K_Ω * η ^ 2 := by
  have hd_pos : ∀ p : Fin n ⊕ Fin n, 0 < dupFreq ω₀ p := dupFreq_pos hω₀
  have hAp_diag : ∀ η ∈ Set.Ico 0 δ,
      ‖Aplus η - (Matrix.diagonal (dupFreq ω₀) + η • Bplus)‖ ≤ K * η ^ 2 := by
    simpa only [← symplecticOmega0_eq_diagonal] using hAp
  have hAm_diag : ∀ η ∈ Set.Ico 0 δ,
      ‖Aminus η - (Matrix.diagonal (dupFreq ω₀) + η • Bminus)‖ ≤ K * η ^ 2 := by
    simpa only [← symplecticOmega0_eq_diagonal] using hAm
  obtain ⟨Kp, _, δp, hδp_pos, hδp_le, hAp_sqrt⟩ :=
    cfc_sqrt_first_order_at_diagonal (dupFreq ω₀) hd_pos Bplus hBp Aplus hK hδ hAp_symm hAp_diag
  obtain ⟨Km, hKm_pos, δm, hδm_pos, hδm_le, hAm_sqrt⟩ :=
    cfc_sqrt_first_order_at_diagonal (dupFreq ω₀) hd_pos Bminus hBm Aminus hK hδ hAm_symm hAm_diag
  let δ₁ := min 1 (min δp δm)
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (lt_min hδp_pos hδm_pos)
  have hδ₁_le_δ : δ₁ ≤ δ := (min_le_right _ _).trans ((min_le_left _ _).trans hδp_le)
  let S₀ := Matrix.diagonal (Real.sqrt ∘ dupFreq ω₀)
  let C := sqrtPerturbMatrix ω₀ Bminus
  let D := sandwichPerturbMatrix ω₀ Bplus Bminus
  let W : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    fun η ↦ CFC.sqrt (Aminus η) * Aplus η * CFC.sqrt (Aminus η)
  have hS₀_eq : S₀ = symplecticOmega0 (Real.sqrt ∘ ω₀) := by
    rw [symplecticOmega0_eq_diagonal]
    ext p q
    simp [S₀, Matrix.diagonal_apply, dupFreq_comp]
  have hS₀_Ω₀ : S₀ * symplecticOmega0 ω₀ = symplecticOmega0 (fun i ↦ ω₀ i ^ (3 / 2 : ℝ)) := by
    rw [symplecticOmega0_eq_diagonal, symplecticOmega0_eq_diagonal]
    simp only [S₀, Matrix.diagonal_mul_diagonal]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.diagonal_apply, ↓reduceIte, Function.comp_apply]
      set x := Real.sqrt (dupFreq ω₀ p)
      have hsq : dupFreq ω₀ p = x ^ 2 := (Real.sq_sqrt (hd_pos p).le).symm
      rw [show (fun i ↦ ω₀ i ^ (3 / 2 : ℝ)) = (fun y : ℝ ↦ y ^ (3 / 2 : ℝ)) ∘ ω₀ from rfl,
        dupFreq_comp, rpow_three_halves_eq_sqrt_cube (hd_pos p).le, hsq,
        Real.sqrt_sq (Real.sqrt_nonneg _)]
      ring
    · simp [hpq]
  have hΩ₀_S₀ : symplecticOmega0 ω₀ * S₀ = symplecticOmega0 (fun i ↦ ω₀ i ^ (3 / 2 : ℝ)) := by
    rw [← hS₀_Ω₀, hS₀_eq, symplecticOmega0_eq_williamsonDiag, symplecticOmega0_eq_williamsonDiag,
      Matrix.williamsonDiag_mul, Matrix.williamsonDiag_mul]
    congr 1; ext i; exact mul_comm _ _
  have hS₀_Ω₀_S₀ : S₀ * symplecticOmega0 ω₀ * S₀ =
      Matrix.diagonal (fun p ↦ dupFreq ω₀ p ^ 2) := by
    simp only [S₀, symplecticOmega0_eq_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext p
    have hsq := Real.mul_self_sqrt (hd_pos p).le
    calc Real.sqrt (dupFreq ω₀ p) * dupFreq ω₀ p * Real.sqrt (dupFreq ω₀ p)
        = (Real.sqrt (dupFreq ω₀ p) * Real.sqrt (dupFreq ω₀ p)) * dupFreq ω₀ p := by ring
      _ = dupFreq ω₀ p ^ 2 := by rw [hsq, sq]
  have hD_symm : Dᵀ = D := by
    have hC_symm : (sqrtPerturbMatrix ω₀ Bminus)ᵀ = sqrtPerturbMatrix ω₀ Bminus := by
      ext p q
      have h1 : Bminus q p = Bminus p q := congrArg (fun M ↦ M p q) hBm
      simp only [sqrtPerturbMatrix_apply, Matrix.transpose_apply, h1]
      rw [add_comm (Real.sqrt (dupFreq ω₀ q)) (Real.sqrt (dupFreq ω₀ p))]
    dsimp [D]
    simp only [sandwichPerturbMatrix_def, Matrix.transpose_add, Matrix.transpose_mul,
      symplecticOmega0_transpose, hC_symm, hBp, Matrix.mul_assoc]
    abel
  have hW_symm : ∀ η ∈ Set.Ico 0 δ₁, (W η)ᵀ = W η := fun η hη ↦ by
    have hηδ : η ∈ Set.Ico 0 δ := ⟨hη.1, lt_of_lt_of_le hη.2 hδ₁_le_δ⟩
    have hSm_symm : (CFC.sqrt (Aminus η))ᵀ = CFC.sqrt (Aminus η) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aminus η))).isHermitian.eq
    dsimp [W]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hSm_symm, hAp_symm η hηδ, Matrix.mul_assoc]
  let BS := ‖S₀‖ + ‖C‖ + Km
  let BA := ‖symplecticOmega0 ω₀‖ + ‖Bplus‖ + K
  let KW := Km * BA * BS + (‖S₀‖ + ‖C‖) * K * BS + (‖S₀‖ + ‖C‖) * BA * Km +
    ‖S₀‖ * ‖Bplus‖ * ‖C‖ + ‖C‖ * ‖symplecticOmega0 ω₀‖ * ‖C‖ +
    ‖C‖ * ‖Bplus‖ * ‖S₀‖ + ‖C‖ * ‖Bplus‖ * ‖C‖ + 1
  have hKW_pos : 0 < KW := by positivity
  have hW_est : ∀ η ∈ Set.Ico 0 δ₁,
      ‖W η - (Matrix.diagonal (fun p ↦ dupFreq ω₀ p ^ 2) + η • D)‖ ≤ KW * η ^ 2 := fun η hη ↦ by
    have hη0 : 0 ≤ η := hη.1
    have hη1 : η ≤ 1 := le_of_lt (lt_of_lt_of_le hη.2 (min_le_left _ _))
    have hηm : η ∈ Set.Ico 0 δm := ⟨hη0, lt_of_lt_of_le hη.2
      ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hηδ : η ∈ Set.Ico 0 δ := ⟨hη0, lt_of_lt_of_le hη.2 hδ₁_le_δ⟩
    let S := CFC.sqrt (Aminus η)
    let S₁ := S₀ + η • C
    let A := Aplus η
    let A₁ := symplecticOmega0 ω₀ + η • Bplus
    have hS_err : ‖S - S₁‖ ≤ Km * η ^ 2 := (hAm_sqrt η hηm).2
    have hA_err : ‖A - A₁‖ ≤ K * η ^ 2 := hAp η hηδ
    have hη2_le_1 : η ^ 2 ≤ 1 := by nlinarith
    have hη3_le_2 : η ^ 3 ≤ η ^ 2 := by nlinarith [sq_nonneg η]
    have hS₁_norm : ‖S₁‖ ≤ ‖S₀‖ + ‖C‖ := by
      calc ‖S₀ + η • C‖ ≤ ‖S₀‖ + ‖η • C‖ := norm_add_le _ _
        _ = ‖S₀‖ + η * ‖C‖ := by rw [norm_smul, Real.norm_of_nonneg hη0]
        _ ≤ ‖S₀‖ + ‖C‖ := by nlinarith [norm_nonneg C]
    have hS_norm : ‖S‖ ≤ BS := by
      have h1 : ‖S‖ ≤ ‖S - S₁‖ + ‖S₁‖ := by simpa using norm_add_le (S - S₁) S₁
      dsimp [BS]; nlinarith [hS_err, hS₁_norm]
    have hA₁_norm : ‖A₁‖ ≤ ‖symplecticOmega0 ω₀‖ + ‖Bplus‖ := by
      calc ‖symplecticOmega0 ω₀ + η • Bplus‖
          ≤ ‖symplecticOmega0 ω₀‖ + ‖η • Bplus‖ := norm_add_le _ _
        _ = ‖symplecticOmega0 ω₀‖ + η * ‖Bplus‖ := by rw [norm_smul, Real.norm_of_nonneg hη0]
        _ ≤ ‖symplecticOmega0 ω₀‖ + ‖Bplus‖ := by nlinarith [norm_nonneg Bplus]
    have hA_norm : ‖A‖ ≤ BA := by
      have h1 : ‖A‖ ≤ ‖A - A₁‖ + ‖A₁‖ := by simpa using norm_add_le (A - A₁) A₁
      dsimp [BA]; nlinarith [hA_err, hA₁_norm]
    have hdecomp : W η - (Matrix.diagonal (fun p ↦ dupFreq ω₀ p ^ 2) + η • D) =
        (S - S₁) * A * S + S₁ * (A - A₁) * S + S₁ * A₁ * (S - S₁) +
          (S₁ * A₁ * S₁ - (Matrix.diagonal (fun p ↦ dupFreq ω₀ p ^ 2) + η • D)) := by
      dsimp [W]
      change S * A * S - _ = _
      noncomm_ring
    have hlin_D : S₀ * symplecticOmega0 ω₀ * C + S₀ * Bplus * S₀ + C * symplecticOmega0 ω₀ * S₀ =
        D := by
      dsimp [D]
      rw [sandwichPerturbMatrix_def, hS₀_Ω₀, ← hS₀_eq, Matrix.mul_assoc C (symplecticOmega0 ω₀) S₀,
        hΩ₀_S₀]
    have hpoly : S₁ * A₁ * S₁ - (Matrix.diagonal (fun p ↦ dupFreq ω₀ p ^ 2) + η • D) =
        η ^ 2 • (S₀ * Bplus * C + C * symplecticOmega0 ω₀ * C + C * Bplus * S₀) +
          η ^ 3 • (C * Bplus * C) := by
      have hexp : S₁ * A₁ * S₁ = S₀ * symplecticOmega0 ω₀ * S₀ +
          η • (S₀ * symplecticOmega0 ω₀ * C + S₀ * Bplus * S₀ + C * symplecticOmega0 ω₀ * S₀) +
          η ^ 2 • (S₀ * Bplus * C + C * symplecticOmega0 ω₀ * C + C * Bplus * S₀) +
          η ^ 3 • (C * Bplus * C) := by
        dsimp [S₁, A₁]
        simp only [Matrix.add_mul, Matrix.mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          smul_smul, smul_add]
        rw [show η * η = η ^ 2 by ring, show η * η ^ 2 = η ^ 3 by ring]
        abel
      rw [hexp, hS₀_Ω₀_S₀, hlin_D]
      abel
    have h1 : ‖(S - S₁) * A * S‖ ≤ Km * BA * BS * η ^ 2 := by
      calc ‖(S - S₁) * A * S‖ ≤ ‖(S - S₁) * A‖ * ‖S‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖S - S₁‖ * ‖A‖) * ‖S‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ ≤ (Km * η ^ 2 * BA) * BS := by
            refine mul_le_mul (mul_le_mul hS_err hA_norm (norm_nonneg _) (by positivity))
              hS_norm (norm_nonneg _) (by positivity)
        _ = Km * BA * BS * η ^ 2 := by ring
    have h2 : ‖S₁ * (A - A₁) * S‖ ≤ (‖S₀‖ + ‖C‖) * K * BS * η ^ 2 := by
      calc ‖S₁ * (A - A₁) * S‖ ≤ ‖S₁ * (A - A₁)‖ * ‖S‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖S₁‖ * ‖A - A₁‖) * ‖S‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ ≤ ((‖S₀‖ + ‖C‖) * (K * η ^ 2)) * BS := by
            refine mul_le_mul (mul_le_mul hS₁_norm hA_err (norm_nonneg _) (by positivity))
              hS_norm (norm_nonneg _) (by positivity)
        _ = (‖S₀‖ + ‖C‖) * K * BS * η ^ 2 := by ring
    have h3 : ‖S₁ * A₁ * (S - S₁)‖ ≤ (‖S₀‖ + ‖C‖) * BA * Km * η ^ 2 := by
      have hA₁_BA : ‖A₁‖ ≤ BA := by dsimp [BA]; linarith [hA₁_norm]
      calc ‖S₁ * A₁ * (S - S₁)‖ ≤ ‖S₁ * A₁‖ * ‖S - S₁‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖S₁‖ * ‖A₁‖) * ‖S - S₁‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ ≤ ((‖S₀‖ + ‖C‖) * BA) * (Km * η ^ 2) := by
            refine mul_le_mul (mul_le_mul hS₁_norm hA₁_BA (norm_nonneg _) (by positivity))
              hS_err (norm_nonneg _) (by positivity)
        _ = (‖S₀‖ + ‖C‖) * BA * Km * η ^ 2 := by ring
    have h4 : ‖η ^ 2 • (S₀ * Bplus * C + C * symplecticOmega0 ω₀ * C + C * Bplus * S₀)‖ ≤
        (‖S₀‖ * ‖Bplus‖ * ‖C‖ + ‖C‖ * ‖symplecticOmega0 ω₀‖ * ‖C‖ +
          ‖C‖ * ‖Bplus‖ * ‖S₀‖) * η ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg η), mul_comm (η ^ 2)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg η)
      have hb1 : ‖S₀ * Bplus * C‖ ≤ ‖S₀‖ * ‖Bplus‖ * ‖C‖ :=
        (Matrix.frobenius_norm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
      have hb2 : ‖C * symplecticOmega0 ω₀ * C‖ ≤ ‖C‖ * ‖symplecticOmega0 ω₀‖ * ‖C‖ :=
        (Matrix.frobenius_norm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
      have hb3 : ‖C * Bplus * S₀‖ ≤ ‖C‖ * ‖Bplus‖ * ‖S₀‖ :=
        (Matrix.frobenius_norm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hb1 hb2)) hb3)
    have h5 : ‖η ^ 3 • (C * Bplus * C)‖ ≤ ‖C‖ * ‖Bplus‖ * ‖C‖ * η ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hη0 3)]
      have hb : ‖C * Bplus * C‖ ≤ ‖C‖ * ‖Bplus‖ * ‖C‖ :=
        (Matrix.frobenius_norm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
      calc η ^ 3 * ‖C * Bplus * C‖ ≤ η ^ 2 * (‖C‖ * ‖Bplus‖ * ‖C‖) :=
            mul_le_mul hη3_le_2 hb (norm_nonneg _) (sq_nonneg η)
        _ = ‖C‖ * ‖Bplus‖ * ‖C‖ * η ^ 2 := by ring
    rw [hdecomp, hpoly]
    have htri : ‖(S - S₁) * A * S + S₁ * (A - A₁) * S + S₁ * A₁ * (S - S₁) +
        (η ^ 2 • (S₀ * Bplus * C + C * symplecticOmega0 ω₀ * C + C * Bplus * S₀) +
          η ^ 3 • (C * Bplus * C))‖ ≤
        ‖(S - S₁) * A * S‖ + ‖S₁ * (A - A₁) * S‖ + ‖S₁ * A₁ * (S - S₁)‖ +
          ‖η ^ 2 • (S₀ * Bplus * C + C * symplecticOmega0 ω₀ * C + C * Bplus * S₀)‖ +
          ‖η ^ 3 • (C * Bplus * C)‖ := by
      calc _ ≤ ‖(S - S₁) * A * S + S₁ * (A - A₁) * S + S₁ * A₁ * (S - S₁)‖ +
              ‖η ^ 2 • (S₀ * Bplus * C + C * symplecticOmega0 ω₀ * C + C * Bplus * S₀) +
                η ^ 3 • (C * Bplus * C)‖ := norm_add_le _ _
        _ ≤ (‖(S - S₁) * A * S + S₁ * (A - A₁) * S‖ + ‖S₁ * A₁ * (S - S₁)‖) +
              (‖η ^ 2 • (S₀ * Bplus * C + C * symplecticOmega0 ω₀ * C + C * Bplus * S₀)‖ +
                ‖η ^ 3 • (C * Bplus * C)‖) := add_le_add (norm_add_le _ _) (norm_add_le _ _)
        _ ≤ _ := by linarith [norm_add_le ((S - S₁) * A * S) (S₁ * (A - A₁) * S)]
    calc _ ≤ _ := htri
      _ ≤ KW * η ^ 2 := by dsimp [KW]; nlinarith [sq_nonneg η]
  obtain ⟨K_Ω, hK_Ω_pos, δ_Ω, hδ_Ω_pos, hδ_Ω_le, hW_sqrt⟩ :=
    cfc_sqrt_first_order_at_diagonal (fun p ↦ dupFreq ω₀ p ^ 2)
      (fun p ↦ sq_pos_of_pos (hd_pos p)) D hD_symm W hKW_pos hδ₁_pos hW_symm hW_est
  have hsqrt_d : (Real.sqrt ∘ fun p ↦ dupFreq ω₀ p ^ 2) = dupFreq ω₀ := by
    ext p; exact Real.sqrt_sq (hd_pos p).le
  have hO1_eq : (Matrix.of fun p q ↦
      D p q / (Real.sqrt (dupFreq ω₀ p ^ 2) + Real.sqrt (dupFreq ω₀ q ^ 2))) =
      omegaFirstOrderMatrix ω₀ Bplus Bminus := by
    ext p q
    simp only [Matrix.of_apply, Real.sqrt_sq (hd_pos p).le, Real.sqrt_sq (hd_pos q).le,
      omegaFirstOrderMatrix_apply, D]
  refine ⟨K_Ω, hK_Ω_pos, δ_Ω, hδ_Ω_pos, hδ_Ω_le.trans hδ₁_le_δ, fun η hη ↦ ?_⟩
  have hη₁ : η ∈ Set.Ico 0 δ₁ := ⟨hη.1, lt_of_lt_of_le hη.2 hδ_Ω_le⟩
  have hηp : η ∈ Set.Ico 0 δp := ⟨hη₁.1, lt_of_lt_of_le hη₁.2
    ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hηm : η ∈ Set.Ico 0 δm := ⟨hη₁.1, lt_of_lt_of_le hη₁.2
    ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨hW_pos, hW_err⟩ := hW_sqrt η hη
  refine ⟨(hAp_sqrt η hηp).1, (hAm_sqrt η hηm).1,
    Matrix.isStrictlyPositive_iff_posDef.mp
      (IsStrictlyPositive.sqrt (W η) hW_pos.isStrictlyPositive), ?_⟩
  simpa only [W, hsqrt_d, ← symplecticOmega0_eq_diagonal, hO1_eq] using hW_err

end Papers.arxiv_2506_16420
