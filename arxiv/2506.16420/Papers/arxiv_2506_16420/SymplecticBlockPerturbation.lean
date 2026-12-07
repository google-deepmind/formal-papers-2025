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
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Matrix.SymplecticEigenvalues
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2506_16420.SymplecticPerturbation
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_16420.WilliamsonNormalForm
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Degenerate Perturbation Expansion of Symplectic Eigenvalues (Appendix A.3 Lemma)

Formalization under standard Lean axioms of the Appendix A.3 perturbation lemma
(`LR_Kahler_v2.tex` lines 1154–1188) for `4n × 4n` block-diagonal positive-definite matrices
`A(\eta) = \mathrm{blockDiag}(A_+(\eta), A_-(\eta))` with
`A_\pm(\eta) = \Omega_0 + \eta B_\pm + \mathcal{O}(\eta^2)` around a doubly-degenerate
spectrum `\Omega_0 = \mathrm{blockDiag}(\mathrm{diag}(\omega_0), \mathrm{diag}(\omega_0))`,
`0 < \omega_1^0 < \cdots < \omega_n^0`.

## Main declarations

* `sum2Equiv`, `symplecticMatrix4n`: canonical `(4n) × (4n)` block matrix embedding
  `Matrix.fromBlocks (reindex A_+) 0 0 (reindex A_-)` on `Fin (2 * n) ⊕ Fin (2 * n)`.
* `symplecticEigenvalues_degenerate_perturbation`: first-order expansion
  `\omega_{i,\pm}(\eta) = \omega_i^0 + \eta \lambda_{i,\pm} + \mathcal{O}(\eta^2)` via
  Schrieffer–Wolff exponential decoupling `\exp(\eta S)`, `2 × 2` orthogonal diagonalization of
  `pairPerturbationBlock`, `omega_matrix_first_order_expansion`, and Weyl's perturbation bound.
* `symplecticEigenvalues_degenerate_split`: strict splitting
  `\omega_{i,-}(\eta) < \omega_{i,+}(\eta)` when `\lambda_{i,-} \ne \lambda_{i,+}`.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Appendix A.3 Lemma
  (lines 1154–1188).

## Formalization Notes

None.
-/

public section
open Matrix Set
open scoped Matrix.Norms.Frobenius MatrixOrder
noncomputable section

namespace Papers.arxiv_2506_16420

/-! ### 1. Canonical `(4n) × (4n)` Block Embedding and Symplectic Swap -/

/-- Canonical equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)`. -/
def sum2Equiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

/-- `(4n) × (4n)` block matrix `\mathrm{blockDiag}(A_+, A_-)` over `Fin (2 * n) ⊕ Fin (2 * n)`. -/
def symplecticMatrix4n {n : ℕ} (Aplus Aminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin (2 * n) ⊕ Fin (2 * n)) (Fin (2 * n) ⊕ Fin (2 * n)) ℝ :=
  Matrix.fromBlocks
    (Matrix.reindex (sum2Equiv n) (sum2Equiv n) Aplus) 0 0
    (Matrix.reindex (sum2Equiv n) (sum2Equiv n) Aminus)

theorem symplecticMatrix4n_def {n : ℕ}
    (Aplus Aminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    symplecticMatrix4n Aplus Aminus =
      Matrix.fromBlocks
        (Matrix.reindex (sum2Equiv n) (sum2Equiv n) Aplus) 0 0
        (Matrix.reindex (sum2Equiv n) (sum2Equiv n) Aminus) := by rfl

private def pairEquiv (n : ℕ) : Fin 2 × Fin n ≃ Fin n ⊕ Fin n where
  toFun p := pairIndex p.2 p.1
  invFun s := match s with
    | Sum.inl i => (0, i)
    | Sum.inr i => (1, i)
  left_inv p := by rcases p with ⟨a, i⟩; fin_cases a <;> simp [pairIndex_zero, pairIndex_one]
  right_inv s := by rcases s with i | i <;> simp [pairIndex_zero, pairIndex_one]

private lemma pairEquiv_apply {n : ℕ} (a : Fin 2) (i : Fin n) :
    pairEquiv n (a, i) = pairIndex i a := by rfl

private lemma cfc_sqrt_reindex {n : ℕ} (e : Fin n ⊕ Fin n ≃ Fin (2 * n))
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosSemidef) :
    CFC.sqrt (Matrix.reindex e e M) = Matrix.reindex e e (CFC.sqrt M) := by
  have hM_nn : (0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) ≤ M :=
    Matrix.nonneg_iff_posSemidef.mpr hM
  have hMe_psd : (Matrix.reindex e e M).PosSemidef := by
    simpa [Matrix.reindex_apply] using hM.submatrix e.symm
  have hS_psd : (CFC.sqrt M).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hSe_psd : (Matrix.reindex e e (CFC.sqrt M)).PosSemidef := by
    simpa [Matrix.reindex_apply] using hS_psd.submatrix e.symm
  refine (CFC.sqrt_eq_iff (Matrix.reindex e e M) (Matrix.reindex e e (CFC.sqrt M))
    (Matrix.nonneg_iff_posSemidef.mpr hMe_psd)
    (Matrix.nonneg_iff_posSemidef.mpr hSe_psd)).mpr ?_
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    CFC.sqrt_mul_sqrt_self M hM_nn]

private lemma symplecticEigenvalues_symplecticMatrix4n_eq {n : ℕ}
    {Aplus Aminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hAp : Aplus.PosDef) (hAm : Aminus.PosDef) :
    let hM : (symplecticMatrix4n Aplus Aminus).PosDef :=
      Matrix.PosDef.fromBlocks_zero
        (by simpa [Matrix.reindex_apply] using hAp.submatrix (sum2Equiv n).symm.injective)
        (by simpa [Matrix.reindex_apply] using hAm.submatrix (sum2Equiv n).symm.injective)
    let Ω := CFC.sqrt (CFC.sqrt Aminus * Aplus * CFC.sqrt Aminus)
    ∀ (hΩ : Ω.IsHermitian) (k : Fin (2 * n)),
      hM.symplecticEigenvalues k =
        hΩ.eigenvaluesInc (Fin.cast (by simp [Fintype.card_sum, two_mul]) k) := by
  intro hM Ω hΩ k
  let Xr := Matrix.reindex (sum2Equiv n) (sum2Equiv n) Aplus
  let Yr := Matrix.reindex (sum2Equiv n) (sum2Equiv n) Aminus
  have hXr : Xr.PosDef := by
    simpa [Xr, Matrix.reindex_apply] using hAp.submatrix (sum2Equiv n).symm.injective
  have hYr : Yr.PosDef := by
    simpa [Yr, Matrix.reindex_apply] using hAm.submatrix (sum2Equiv n).symm.injective
  let Mswap : Matrix (Fin (2 * n) ⊕ Fin (2 * n)) (Fin (2 * n) ⊕ Fin (2 * n)) ℝ :=
    Matrix.fromBlocks Yr 0 0 Xr
  have hJ : (Matrix.symplecticJ (2 * n))ᵀ * symplecticMatrix4n Aplus Aminus *
      Matrix.symplecticJ (2 * n) = Mswap := by
    rw [symplecticMatrix4n_def, Matrix.symplecticJ_def, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.transpose_one, Matrix.transpose_neg,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Mswap, Xr, Yr]
  have hMswap : Mswap.PosDef := by
    rw [← hJ]
    exact hM.transpose_mul_mul_of_mem_symplecticGroup (Matrix.symplecticJ_mem_symplecticGroup _)
  have hsymp_swap : hM.symplecticEigenvalues = hMswap.symplecticEigenvalues := by
    have h1 := Matrix.PosDef.symplecticEigenvalues_transpose_mul_mul hM
      (Matrix.symplecticJ_mem_symplecticGroup (2 * n)) (hJ ▸ hMswap)
    have hcongr := Matrix.PosDef.symplecticEigenvalues_congr hJ (hJ ▸ hMswap) hMswap
    exact h1.symm.trans hcongr
  obtain ⟨_, hspec⟩ := separable_hamiltonian_symplecticEigenvalues (2 * n) hYr hXr
  obtain ⟨U, hUo, hUd⟩ := hspec hMswap
  let Ωtilde := CFC.sqrt (CFC.sqrt Yr * Xr * CFC.sqrt Yr)
  have hΩtilde_eq : Ωtilde = Matrix.reindex (sum2Equiv n) (sum2Equiv n) Ω := by
    have hYr_sqrt : CFC.sqrt Yr = Matrix.reindex (sum2Equiv n) (sum2Equiv n) (CFC.sqrt Aminus) :=
      cfc_sqrt_reindex (sum2Equiv n) hAm.posSemidef
    have hW : CFC.sqrt Yr * Xr * CFC.sqrt Yr =
        Matrix.reindex (sum2Equiv n) (sum2Equiv n) (CFC.sqrt Aminus * Aplus * CFC.sqrt Aminus) := by
      rw [hYr_sqrt]
      simp only [Xr, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have hW_psd : (CFC.sqrt Aminus * Aplus * CFC.sqrt Aminus).PosSemidef := by
      have hS_symm : (CFC.sqrt Aminus)ᵀ = CFC.sqrt Aminus := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Aminus)).isHermitian.eq
      have h := hAp.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt Aminus)
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm] using h
    dsimp only [Ωtilde, Ω]
    rw [hW, cfc_sqrt_reindex (sum2Equiv n) hW_psd]
  have hΩtilde_herm : Ωtilde.IsHermitian := by
    rw [hΩtilde_eq]
    exact hΩ.reindex (sum2Equiv n)
  have hU_unit : Uᴴ * U = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hUo
  have hdiag_inc :
      (Matrix.isHermitian_conjTranspose_mul_mul U hΩtilde_herm).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (2 * n)).symm k) =
      hMswap.symplecticEigenvalues k := by
    have heq : Uᴴ * Ωtilde * U = Matrix.diagonal hMswap.symplecticEigenvalues := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hUd
    have hD_herm : (Matrix.diagonal hMswap.symplecticEigenvalues).IsHermitian := by
      simp [Matrix.IsHermitian]
    rw [Matrix.IsHermitian.eigenvaluesInc_congr heq
      (Matrix.isHermitian_conjTranspose_mul_mul U hΩtilde_herm) hD_herm]
    exact Matrix.IsHermitian.eigenvaluesInc_diagonal hMswap.symplecticEigenvalues_mono hD_herm _
  have hunit_inc :=
    Matrix.IsHermitian.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hΩtilde_herm hU_unit
      (Fin.cast (Fintype.card_fin (2 * n)).symm k)
  have hΩr_inc : hΩtilde_herm.eigenvaluesInc (Fin.cast (Fintype.card_fin (2 * n)).symm k) =
      (hΩ.reindex (sum2Equiv n)).eigenvaluesInc (Fin.cast (Fintype.card_fin (2 * n)).symm k) := by
    exact congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hΩtilde_eq hΩtilde_herm
      (hΩ.reindex (sum2Equiv n))) _
  have hre_inc := Matrix.IsHermitian.eigenvaluesInc_reindex hΩ (sum2Equiv n)
    (Fin.cast (Fintype.card_fin (2 * n)).symm k)
  rw [hsymp_swap, ← hdiag_inc, hunit_inc, hΩr_inc, hre_inc]
  congr 1

/-! ### 2. Schrieffer–Wolff Decoupling Generator `S` and `exp(\eta S)` Bounds -/

private def swGenerator {n : ℕ} (ω₀ : Fin n → ℝ)
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun p q ↦
    if dupFreq ω₀ p = dupFreq ω₀ q then 0
    else omegaFirstOrderMatrix ω₀ Bplus Bminus p q / (dupFreq ω₀ q - dupFreq ω₀ p)

private lemma swGenerator_transpose {n : ℕ} (ω₀ : Fin n → ℝ)
    {Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hBp : Bplusᵀ = Bplus) (hBm : Bminusᵀ = Bminus) :
    (swGenerator ω₀ Bplus Bminus)ᵀ = -swGenerator ω₀ Bplus Bminus := by
  have hO1 := omegaFirstOrderMatrix_transpose ω₀ hBp hBm
  ext p q
  have hO1_pq : omegaFirstOrderMatrix ω₀ Bplus Bminus q p =
      omegaFirstOrderMatrix ω₀ Bplus Bminus p q :=
    congrArg (fun M ↦ M p q) hO1
  simp only [Matrix.transpose_apply, Matrix.neg_apply, swGenerator, Matrix.of_apply, hO1_pq]
  by_cases h : dupFreq ω₀ p = dupFreq ω₀ q
  · rw [h]; simp
  · simp only [h, ↓reduceIte, Ne.symm h]
    have hsub : dupFreq ω₀ p - dupFreq ω₀ q = -(dupFreq ω₀ q - dupFreq ω₀ p) := by ring
    rw [hsub, div_neg]

private lemma sw_commutator_cancellation {n : ℕ} {ω₀ : Fin n → ℝ}
    (hω₀_pos : ∀ i, 0 < ω₀ i) (hω₀_mono : StrictMono ω₀)
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    symplecticOmega0 ω₀ * swGenerator ω₀ Bplus Bminus -
      swGenerator ω₀ Bplus Bminus * symplecticOmega0 ω₀ +
      omegaFirstOrderMatrix ω₀ Bplus Bminus =
      Matrix.reindex (pairEquiv n) (pairEquiv n)
        (Matrix.blockDiagonal (pairPerturbationBlock Bplus Bminus)) := by
  let S := swGenerator ω₀ Bplus Bminus
  let Ω₁ := omegaFirstOrderMatrix ω₀ Bplus Bminus
  ext p q
  obtain ⟨⟨a, i⟩, rfl⟩ := (pairEquiv n).surjective p
  obtain ⟨⟨b, j⟩, rfl⟩ := (pairEquiv n).surjective q
  have hL : (symplecticOmega0 ω₀ * S - S * symplecticOmega0 ω₀ + Ω₁)
      (pairEquiv n (a, i)) (pairEquiv n (b, j)) =
      (dupFreq ω₀ (pairEquiv n (a, i)) - dupFreq ω₀ (pairEquiv n (b, j))) *
        S (pairEquiv n (a, i)) (pairEquiv n (b, j)) +
      Ω₁ (pairEquiv n (a, i)) (pairEquiv n (b, j)) := by
    simp only [Matrix.add_apply, Matrix.sub_apply, symplecticOmega0_eq_diagonal,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hR : Matrix.reindex (pairEquiv n) (pairEquiv n)
      (Matrix.blockDiagonal (pairPerturbationBlock Bplus Bminus))
      (pairEquiv n (a, i)) (pairEquiv n (b, j)) =
      if i = j then pairPerturbationBlock Bplus Bminus i a b else 0 := by
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    by_cases hij : i = j
    · subst hij; rw [Matrix.blockDiagonal_apply_eq]; simp
    · rw [Matrix.blockDiagonal_apply_ne _ _ _ hij]; simp [hij]
  rw [hL, hR, pairEquiv_apply, pairEquiv_apply, dupFreq_pairIndex, dupFreq_pairIndex]
  by_cases hij : i = j
  · subst hij
    simp only [S, swGenerator, Matrix.of_apply, dupFreq_pairIndex, ↓reduceIte, sub_self,
      mul_zero, zero_add]
    exact omegaFirstOrderMatrix_pairIndex hω₀_pos Bplus Bminus i a b
  · have hne : ω₀ i ≠ ω₀ j := hω₀_mono.injective.ne hij
    have hsub : ω₀ j - ω₀ i ≠ 0 := sub_ne_zero.mpr hne.symm
    simp only [S, swGenerator, Matrix.of_apply, dupFreq_pairIndex, hne, ↓reduceIte, hij]
    field_simp [hsub]
    ring

private lemma frobenius_norm_pow_succ_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ∀ k : ℕ, ‖A ^ (k + 1)‖ ≤ ‖A‖ ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
      calc ‖A ^ (k + 2)‖ = ‖A ^ (k + 1) * A‖ := by rw [pow_succ]
        _ ≤ ‖A ^ (k + 1)‖ * ‖A‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ ‖A‖ ^ (k + 1) * ‖A‖ :=
            mul_le_mul_of_nonneg_right (frobenius_norm_pow_succ_le A k) (norm_nonneg _)
        _ = ‖A‖ ^ (k + 2) := (pow_succ ‖A‖ (k + 1)).symm

private lemma factorial_add_two_ge (k : ℕ) : 2 * 2 ^ k ≤ (k + 2).factorial := by
  induction k with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
      have hk : 2 ≤ k + 3 := by omega
      calc 2 * 2 ^ (k + 1) = 2 * (2 * 2 ^ k) := by ring
        _ ≤ (k + 3) * (k + 2).factorial := Nat.mul_le_mul hk ih
        _ = (k + 3).factorial := (Nat.factorial_succ (k + 2)).symm

private lemma frobenius_norm_exp_sub_one_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) {η : ℝ} (hη0 : 0 ≤ η) (hηS : η * ‖S‖ ≤ 1) :
    ‖NormedSpace.exp (η • S) - (1 + η • S)‖ ≤ ‖S‖ ^ 2 * η ^ 2 := by
  let A : Matrix ι ι ℝ := η • S
  have hA_norm : ‖A‖ ≤ 1 := by
    simpa [A, norm_smul, Real.norm_of_nonneg hη0] using hηS
  have hsumm_norm : Summable fun k : ℕ ↦ ‖((k.factorial : ℝ)⁻¹) • A ^ k‖ :=
    NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A
  have hsumm : Summable fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • A ^ k := hsumm_norm.of_norm
  have hexp_eq : NormedSpace.exp A = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • A ^ k :=
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := Matrix ι ι ℝ)) A
  have htsum1 := hsumm.tsum_eq_zero_add
  have hsumm1 : Summable fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹) • A ^ (k + 1) :=
    (summable_nat_add_iff 1).mpr hsumm
  have htsum2 := hsumm1.tsum_eq_zero_add
  have htail : NormedSpace.exp A - (1 + A) =
      ∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹) • A ^ (k + 2) := by
    rw [hexp_eq, htsum1, htsum2]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
      zero_add, Nat.factorial_one, pow_one]
    rw [← add_assoc, add_sub_cancel_left]
  have hsumm_tail : Summable fun k : ℕ ↦ (((k + 2).factorial : ℝ)⁻¹) • A ^ (k + 2) :=
    (summable_nat_add_iff 2).mpr hsumm
  have hterm : ∀ k : ℕ, ‖(((k + 2).factorial : ℝ)⁻¹) • A ^ (k + 2)‖ ≤
      ((1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) * ‖A‖ ^ 2) := fun k ↦ by
    have hpow : ‖A ^ (k + 2)‖ ≤ ‖A‖ ^ (k + 2) := frobenius_norm_pow_succ_le A (k + 1)
    have hpow_le : ‖A‖ ^ (k + 2) ≤ ‖A‖ ^ 2 := by
      rw [pow_add, mul_comm (‖A‖ ^ k)]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hA_norm)
    have hfac_pos : (0 : ℝ) < 2 * 2 ^ k := by positivity
    have hfac : ((k + 2).factorial : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      have hcast : (2 * 2 ^ k : ℝ) ≤ ((k + 2).factorial : ℝ) := by
        exact_mod_cast factorial_add_two_ge k
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      calc (1 : ℝ) = ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) * (2 * 2 ^ k) := by
            field_simp; rw [← mul_pow]; norm_num
        _ ≤ ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) * ((k + 2).factorial : ℝ) :=
            mul_le_mul_of_nonneg_left hcast (by positivity)
    calc ‖(((k + 2).factorial : ℝ)⁻¹) • A ^ (k + 2)‖
        = ((k + 2).factorial : ℝ)⁻¹ * ‖A ^ (k + 2)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      _ ≤ ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) * ‖A‖ ^ 2 :=
          mul_le_mul hfac (hpow.trans hpow_le) (norm_nonneg _) (by positivity)
      _ = ((1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) * ‖A‖ ^ 2) := by ring
  have hsumm_tail_norm : Summable fun k : ℕ ↦ ‖(((k + 2).factorial : ℝ)⁻¹) • A ^ (k + 2)‖ :=
    (summable_nat_add_iff 2).mpr hsumm_norm
  have hsumm_geom : Summable fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) * ‖A‖ ^ 2) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hgeom_sum : (∑' k : ℕ, ((1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) * ‖A‖ ^ 2)) = ‖A‖ ^ 2 := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num; ring
  have hA2 : ‖A‖ ^ 2 = ‖S‖ ^ 2 * η ^ 2 := by
    rw [show ‖A‖ = η * ‖S‖ by simp [A, norm_smul, Real.norm_of_nonneg hη0]]; ring
  calc ‖NormedSpace.exp (η • S) - (1 + η • S)‖
      = ‖∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹) • A ^ (k + 2)‖ := by rw [htail]
    _ ≤ ∑' k : ℕ, ‖(((k + 2).factorial : ℝ)⁻¹) • A ^ (k + 2)‖ :=
        norm_tsum_le_tsum_norm hsumm_tail_norm
    _ ≤ ∑' k : ℕ, ((1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) * ‖A‖ ^ 2) :=
        hsumm_tail_norm.tsum_le_tsum hterm hsumm_geom
    _ = ‖S‖ ^ 2 * η ^ 2 := hgeom_sum.trans hA2

/-! ### 3. Degenerate Perturbation Expansion of Symplectic Eigenvalues -/

private def pairBlockOrthogonal {n : ℕ}
    {Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hBp : Bplusᵀ = Bplus) (hBm : Bminusᵀ = Bminus) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.reindex (pairEquiv n) (pairEquiv n)
    (Matrix.blockDiagonal fun i ↦
      (exists_orthogonal_diag_pairPerturbationBlock hBp hBm i).choose)

private lemma pairBlockOrthogonal_mul {n : ℕ}
    {Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hBp : Bplusᵀ = Bplus) (hBm : Bminusᵀ = Bminus) :
    (pairBlockOrthogonal hBp hBm)ᵀ * pairBlockOrthogonal hBp hBm = 1 := by
  let Q := fun i : Fin n ↦ (exists_orthogonal_diag_pairPerturbationBlock hBp hBm i).choose
  have hQo : ∀ i, (Q i)ᵀ * Q i = 1 := fun i ↦
    (exists_orthogonal_diag_pairPerturbationBlock hBp hBm i).choose_spec.1
  rw [pairBlockOrthogonal, Matrix.reindex_apply, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul]
  have h1 : Matrix.blockDiagonal (fun i ↦ (Q i)ᵀ * Q i) = 1 := by
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases hij : i = j
    · subst hij
      rw [Matrix.blockDiagonal_apply_eq, hQo i]
      by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
    · rw [Matrix.blockDiagonal_apply_ne _ _ _ hij]
      simp [hij]
  rw [h1]
  ext p q
  by_cases hpq : p = q
  · subst hpq; simp [Matrix.submatrix_apply]
  · have hne : (pairEquiv n).symm p ≠ (pairEquiv n).symm q :=
      (pairEquiv n).symm.injective.ne hpq
    simp [Matrix.submatrix_apply, hpq, hne]

private lemma pairBlockOrthogonal_conj_omega0 {n : ℕ} (ω₀ : Fin n → ℝ)
    {Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hBp : Bplusᵀ = Bplus) (hBm : Bminusᵀ = Bminus) :
    (pairBlockOrthogonal hBp hBm)ᵀ * symplecticOmega0 ω₀ * pairBlockOrthogonal hBp hBm =
      symplecticOmega0 ω₀ := by
  let Q := fun i : Fin n ↦ (exists_orthogonal_diag_pairPerturbationBlock hBp hBm i).choose
  have hQo : ∀ i, (Q i)ᵀ * Q i = 1 := fun i ↦
    (exists_orthogonal_diag_pairPerturbationBlock hBp hBm i).choose_spec.1
  have hO0_eq : symplecticOmega0 ω₀ =
      Matrix.reindex (pairEquiv n) (pairEquiv n)
        (Matrix.blockDiagonal fun i ↦ ω₀ i • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    ext p q
    obtain ⟨⟨a, i⟩, rfl⟩ := (pairEquiv n).surjective p
    obtain ⟨⟨b, j⟩, rfl⟩ := (pairEquiv n).surjective q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      symplecticOmega0_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.blockDiagonal_apply_eq]
      simp only [pairEquiv_apply, dupFreq_pairIndex, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : pairIndex i a ≠ pairIndex i b := fun h ↦
          hab (Prod.ext_iff.mp ((pairEquiv n).injective
            (show pairEquiv n (a, i) = pairEquiv n (b, i) from h))).1
        simp [hab, hne]
    · rw [Matrix.blockDiagonal_apply_ne _ _ _ hij]
      have hne : pairEquiv n (a, i) ≠ pairEquiv n (b, j) :=
        (pairEquiv n).injective.ne (fun h ↦ hij (congrArg Prod.snd h))
      simp [hne]
  rw [hO0_eq, pairBlockOrthogonal, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  congr 2; ext i a b
  rw [Matrix.mul_smul, Algebra.smul_mul_assoc, Matrix.mul_one, hQo i]

private lemma pairBlockOrthogonal_conj_pert {n : ℕ}
    {Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hBp : Bplusᵀ = Bplus) (hBm : Bminusᵀ = Bminus) :
    (pairBlockOrthogonal hBp hBm)ᵀ *
        Matrix.reindex (pairEquiv n) (pairEquiv n)
          (Matrix.blockDiagonal (pairPerturbationBlock Bplus Bminus)) *
        pairBlockOrthogonal hBp hBm =
      Matrix.reindex (pairEquiv n) (pairEquiv n)
        (Matrix.diagonal fun p : Fin 2 × Fin n ↦
          if p.1 = 0 then pairPerturbationEigMinus Bplus Bminus p.2
          else pairPerturbationEigPlus Bplus Bminus p.2) := by
  let Q := fun i : Fin n ↦ (exists_orthogonal_diag_pairPerturbationBlock hBp hBm i).choose
  have hQd : ∀ i, (Q i)ᵀ * pairPerturbationBlock Bplus Bminus i * Q i =
      Matrix.diagonal ![pairPerturbationEigMinus Bplus Bminus i,
        pairPerturbationEigPlus Bplus Bminus i] := fun i ↦
    (exists_orthogonal_diag_pairPerturbationBlock hBp hBm i).choose_spec.2.2
  rw [pairBlockOrthogonal, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  congr 1
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hij : i = j
  · subst hij
    rw [Matrix.blockDiagonal_apply_eq, hQd]
    fin_cases a <;> fin_cases b <;> simp
  · rw [Matrix.blockDiagonal_apply_ne _ _ _ hij, Matrix.diagonal_apply_ne _ (by simp [hij])]

private def pairOrderedEquiv (n : ℕ) : Fin (2 * n) ≃ Fin 2 × Fin n :=
  ((finCongr (mul_comm 2 n)).trans finProdFinEquiv.symm).trans (Equiv.prodComm (Fin n) (Fin 2))

private lemma pairOrderedEquiv_symm_val {n : ℕ} (a : Fin 2) (i : Fin n) :
    ((pairOrderedEquiv n).symm (a, i)).1 = 2 * i.1 + a.1 := by
  simp [pairOrderedEquiv, finProdFinEquiv]; ring

private lemma pairOrderedEquiv_even {n : ℕ} (i : Fin n) :
    pairOrderedEquiv n ⟨2 * i.1, by omega⟩ = (0, i) := by
  rw [← Equiv.eq_symm_apply]
  ext
  simpa using (pairOrderedEquiv_symm_val (0 : Fin 2) i).symm

private lemma pairOrderedEquiv_odd {n : ℕ} (i : Fin n) :
    pairOrderedEquiv n ⟨2 * i.1 + 1, by omega⟩ = (1, i) := by
  rw [← Equiv.eq_symm_apply]
  ext
  simpa using (pairOrderedEquiv_symm_val (1 : Fin 2) i).symm

private lemma frobenius_norm_mul_submatrix {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (A : Matrix ι₁ ι₁ ℝ) :
    ‖Matrix.reindex e e A‖ = ‖A‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  congr 1
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
  exact Fintype.sum_equiv e.symm _ _ fun j ↦ rfl

private lemma alg_sw_decomp {R : Type*} [Ring R] (W WT A B₀ B₁ C : R) :
    WT * A * W - C = (WT - B₀) * A * W + B₀ * (A * (W - B₁)) + (B₀ * A * B₁ - C) := by
  have hWT : WT = B₀ + (WT - B₀) := by abel
  have hW : W = B₁ + (W - B₁) := by abel
  calc WT * A * W - C = (B₀ + (WT - B₀)) * A * (B₁ + (W - B₁)) - C := by rw [← hWT, ← hW]
    _ = _ := by noncomm_ring

private lemma alg_sw_poly {R : Type*} [Ring R] [Algebra ℝ R] (η : ℝ) (S Ω₀ Ω₁ Ω₁_blk : R)
    (hSW : Ω₀ * S - S * Ω₀ + Ω₁ = Ω₁_blk) :
    (1 - η • S) * (Ω₀ + η • Ω₁) * (1 + η • S) - (Ω₀ + η • Ω₁_blk) =
      η ^ 2 • (-(S * Ω₁) + Ω₁ * S - S * Ω₀ * S) - η ^ 3 • (S * Ω₁ * S) := by
  have h_lin : Ω₁ + Ω₀ * S - S * Ω₀ = Ω₁_blk := by rw [← hSW]; abel
  have h1 : (1 - η • S) * (Ω₀ + η • Ω₁) * (1 + η • S) =
      Ω₀ + η • (Ω₁ + Ω₀ * S - S * Ω₀) +
        η ^ 2 • (-(S * Ω₁) + Ω₁ * S - S * Ω₀ * S) - η ^ 3 • (S * Ω₁ * S) := by
    simp only [sub_mul, add_mul, mul_add, one_mul, mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_add, smul_sub, smul_neg]
    rw [show η * η = η ^ 2 by ring, show η * η ^ 2 = η ^ 3 by ring]
    abel
  rw [h1, h_lin]
  abel

private lemma alg_conj_split {R : Type*} [Ring R] (Q QT W WT Ω A₀ B₀ : R) :
    (QT * WT) * Ω * (W * Q) - QT * B₀ * Q =
      QT * (WT * (Ω - A₀) * W + (WT * A₀ * W - B₀)) * Q := by
  noncomm_ring

private lemma frobenius_norm_one_add_smul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ‖(1 : Matrix ι ι ℝ) + η • S‖ ≤ ‖(1 : Matrix ι ι ℝ)‖ + ‖S‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hη0]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg S) hη1)

private lemma sw_conjugate_linear_bound {n : ℕ} (hn : 0 < n)
    (Ω₀ Ω₁ Ω₁_blk S W WT : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hSW : Ω₀ * S - S * Ω₀ + Ω₁ = Ω₁_blk)
    (hER : ‖W - (1 + η • S)‖ ≤ ‖S‖ ^ 2 * η ^ 2)
    (hEL : ‖WT - (1 - η • S)‖ ≤ ‖S‖ ^ 2 * η ^ 2)
    (hW_norm : ‖W‖ ≤ ‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖ + ‖S‖ ^ 2) :
    ‖WT * (Ω₀ + η • Ω₁) * W - (Ω₀ + η • Ω₁_blk)‖ ≤
      (‖S‖ ^ 2 * (‖Ω₀‖ + ‖Ω₁‖) *
        (‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖ + ‖S‖ ^ 2) +
        (‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖) *
          (‖S‖ * ‖Ω₁‖ + ‖Ω₁‖ * ‖S‖ + ‖S‖ * ‖Ω₀‖ * ‖S‖ + ‖S‖ * ‖Ω₁‖ * ‖S‖) *
          (‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖ + ‖S‖ ^ 2) +
        ‖S‖ ^ 2 * (‖Ω₀‖ + ‖Ω₁‖) *
          (‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖) + 1) * η ^ 2 := by
  let KW := ‖S‖ ^ 2
  let BW := ‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖ + KW
  let S_term := ‖S‖ * ‖Ω₁‖ + ‖Ω₁‖ * ‖S‖ + ‖S‖ * ‖Ω₀‖ * ‖S‖ + ‖S‖ * ‖Ω₁‖ * ‖S‖
  have hA_norm : ‖Ω₀ + η • Ω₁‖ ≤ ‖Ω₀‖ + ‖Ω₁‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hη0]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg Ω₁) hη1)
  have hB₀_norm : ‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - η • S‖ ≤
      ‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖ := by
    simpa only [sub_eq_add_neg, ← smul_neg, norm_neg] using
      frobenius_norm_one_add_smul_le (-S) hη0 hη1
  have hdec := alg_sw_decomp W WT (Ω₀ + η • Ω₁) (1 - η • S) (1 + η • S) (Ω₀ + η • Ω₁_blk)
  have hpoly := alg_sw_poly η S Ω₀ Ω₁ Ω₁_blk hSW
  have h1 : ‖(WT - (1 - η • S)) * (Ω₀ + η • Ω₁) * W‖ ≤ KW * (‖Ω₀‖ + ‖Ω₁‖) * BW * η ^ 2 := by
    calc ‖(WT - (1 - η • S)) * (Ω₀ + η • Ω₁) * W‖
        ≤ ‖(WT - (1 - η • S)) * (Ω₀ + η • Ω₁)‖ * ‖W‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖WT - (1 - η • S)‖ * ‖Ω₀ + η • Ω₁‖) * ‖W‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ ≤ (KW * η ^ 2 * (‖Ω₀‖ + ‖Ω₁‖)) * BW :=
          mul_le_mul (mul_le_mul hEL hA_norm (norm_nonneg _) (by positivity))
            hW_norm (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h2 : ‖((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - η • S) *
        ((Ω₀ + η • Ω₁) * (W - (1 + η • S)))‖ ≤
      KW * (‖Ω₀‖ + ‖Ω₁‖) * (‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖) * η ^ 2 := by
    calc ‖((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - η • S) *
            ((Ω₀ + η • Ω₁) * (W - (1 + η • S)))‖
        ≤ ‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - η • S‖ *
            ‖(Ω₀ + η • Ω₁) * (W - (1 + η • S))‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ ‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - η • S‖ *
            (‖Ω₀ + η • Ω₁‖ * ‖W - (1 + η • S)‖) :=
          mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ ≤ (‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖) *
            ((‖Ω₀‖ + ‖Ω₁‖) * (KW * η ^ 2)) :=
          mul_le_mul hB₀_norm (mul_le_mul hA_norm hER (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = _ := by ring
  have h3 : ‖(1 - η • S) * (Ω₀ + η • Ω₁) * (1 + η • S) - (Ω₀ + η • Ω₁_blk)‖ ≤
      S_term * η ^ 2 := by
    rw [hpoly]
    have hn1 : ‖-(S * Ω₁) + Ω₁ * S - S * Ω₀ * S‖ ≤
        ‖S‖ * ‖Ω₁‖ + ‖Ω₁‖ * ‖S‖ + ‖S‖ * ‖Ω₀‖ * ‖S‖ := by
      have hs1 : ‖-(S * Ω₁)‖ ≤ ‖S‖ * ‖Ω₁‖ := by
        rw [norm_neg]; exact Matrix.frobenius_norm_mul _ _
      have hs2 : ‖Ω₁ * S‖ ≤ ‖Ω₁‖ * ‖S‖ := Matrix.frobenius_norm_mul _ _
      have hs3 : ‖S * Ω₀ * S‖ ≤ ‖S‖ * ‖Ω₀‖ * ‖S‖ :=
        (Matrix.frobenius_norm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
      exact (norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hs1 hs2)) hs3)
    have hn2 : ‖S * Ω₁ * S‖ ≤ ‖S‖ * ‖Ω₁‖ * ‖S‖ :=
      (Matrix.frobenius_norm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
    have hη3 : η ^ 3 ≤ η ^ 2 := by nlinarith [sq_nonneg η]
    calc ‖η ^ 2 • (-(S * Ω₁) + Ω₁ * S - S * Ω₀ * S) - η ^ 3 • (S * Ω₁ * S)‖
        ≤ ‖η ^ 2 • (-(S * Ω₁) + Ω₁ * S - S * Ω₀ * S)‖ + ‖η ^ 3 • (S * Ω₁ * S)‖ :=
            norm_sub_le _ _
      _ = η ^ 2 * ‖-(S * Ω₁) + Ω₁ * S - S * Ω₀ * S‖ + η ^ 3 * ‖S * Ω₁ * S‖ := by
          rw [norm_smul, Real.norm_of_nonneg (sq_nonneg η), norm_smul,
            Real.norm_of_nonneg (pow_nonneg hη0 3)]
      _ ≤ η ^ 2 * (‖S‖ * ‖Ω₁‖ + ‖Ω₁‖ * ‖S‖ + ‖S‖ * ‖Ω₀‖ * ‖S‖) +
            η ^ 2 * (‖S‖ * ‖Ω₁‖ * ‖S‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hn1 (sq_nonneg η))
            (mul_le_mul hη3 hn2 (norm_nonneg _) (sq_nonneg η))
      _ = S_term * η ^ 2 := by dsimp [S_term]; ring
  have h1_norm : (1 : ℝ) ≤ ‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ := by
    let i0 : Fin n ⊕ Fin n := Sum.inl ⟨0, hn⟩
    calc (1 : ℝ) = ‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) i0 i0‖ := by simp
      _ ≤ _ := Matrix.norm_apply_le_frobenius_norm _ i0 i0
  have h1_le_b0 : (1 : ℝ) ≤ ‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖ := by
    linarith [norm_nonneg S]
  have h_bw : (1 : ℝ) ≤ BW := by
    dsimp [BW]; linarith [norm_nonneg S, show 0 ≤ KW by positivity]
  have h3' : S_term * η ^ 2 ≤
      ((‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖) * S_term * BW) * η ^ 2 := by
    have h_le :
        S_term ≤ (‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖) * S_term * BW := by
      calc S_term = 1 * S_term * 1 := by ring
        _ ≤ (‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖) * S_term * BW :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1_le_b0 (by dsimp [S_term]; positivity))
              h_bw zero_le_one (by dsimp [S_term]; positivity)
    exact mul_le_mul_of_nonneg_right h_le (sq_nonneg η)
  have htri :=
    (norm_add_le ((WT - (1 - η • S)) * (Ω₀ + η • Ω₁) * W +
        (1 - η • S) * ((Ω₀ + η • Ω₁) * (W - (1 + η • S))))
      ((1 - η • S) * (Ω₀ + η • Ω₁) * (1 + η • S) - (Ω₀ + η • Ω₁_blk))).trans
      (add_le_add (norm_add_le _ _) le_rfl)
  rw [hdec]
  refine htri.trans ?_
  calc ‖(WT - (1 - η • S)) * (Ω₀ + η • Ω₁) * W‖ +
        ‖((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - η • S) *
          ((Ω₀ + η • Ω₁) * (W - (1 + η • S)))‖ +
        ‖(1 - η • S) * (Ω₀ + η • Ω₁) * (1 + η • S) - (Ω₀ + η • Ω₁_blk)‖
      ≤ KW * (‖Ω₀‖ + ‖Ω₁‖) * BW * η ^ 2 +
          KW * (‖Ω₀‖ + ‖Ω₁‖) * (‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖) * η ^ 2 +
          ((‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖) * S_term * BW) * η ^ 2 :=
        add_le_add (add_le_add h1 h2) (h3.trans h3')
    _ ≤ _ := by
        have hsq : 0 ≤ η ^ 2 := sq_nonneg η
        dsimp [KW, BW, S_term]
        linarith

private lemma omega0_eq_reindex_diagonal {n : ℕ} (ω₀ : Fin n → ℝ) :
    symplecticOmega0 ω₀ =
      Matrix.reindex (pairEquiv n) (pairEquiv n)
        (Matrix.diagonal fun p : Fin 2 × Fin n ↦ ω₀ p.2) := by
  ext p q
  obtain ⟨⟨a, i⟩, rfl⟩ := (pairEquiv n).surjective p
  obtain ⟨⟨b, j⟩, rfl⟩ := (pairEquiv n).surjective q
  simp only [symplecticOmega0_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.diagonal_apply]
  by_cases h : a = b ∧ i = j
  · rcases h with ⟨rfl, rfl⟩; simp [pairEquiv_apply, dupFreq_pairIndex]
  · have hp : (a, i) ≠ (b, j) := fun h' ↦ h (Prod.ext_iff.mp h')
    have hne : pairEquiv n (a, i) ≠ pairEquiv n (b, j) := (pairEquiv n).injective.ne hp
    simp [hp, hne]

private def pairPerturbDiag {n : ℕ} (ω₀ : Fin n → ℝ)
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (η : ℝ) :
    Fin 2 × Fin n → ℝ := fun p ↦
  ω₀ p.2 + η * (if p.1 = 0 then pairPerturbationEigMinus Bplus Bminus p.2
    else pairPerturbationEigPlus Bplus Bminus p.2)

private lemma pairBlockOrthogonal_conj_total {n : ℕ} (ω₀ : Fin n → ℝ)
    {Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hBp : Bplusᵀ = Bplus) (hBm : Bminusᵀ = Bminus) (η : ℝ) :
    (pairBlockOrthogonal hBp hBm)ᵀ *
        (symplecticOmega0 ω₀ + η • Matrix.reindex (pairEquiv n) (pairEquiv n)
          (Matrix.blockDiagonal (pairPerturbationBlock Bplus Bminus))) *
        pairBlockOrthogonal hBp hBm =
      Matrix.reindex (pairEquiv n) (pairEquiv n)
        (Matrix.diagonal (pairPerturbDiag ω₀ Bplus Bminus η)) := by
  have hD0 := pairBlockOrthogonal_conj_omega0 ω₀ hBp hBm
  have hD1 := pairBlockOrthogonal_conj_pert hBp hBm
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Algebra.smul_mul_assoc, hD0, hD1,
    omega0_eq_reindex_diagonal ω₀]
  ext p q
  obtain ⟨⟨a, i⟩, rfl⟩ := (pairEquiv n).surjective p
  obtain ⟨⟨b, j⟩, rfl⟩ := (pairEquiv n).surjective q
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.diagonal_apply, smul_eq_mul, pairPerturbDiag]
  by_cases h : a = b ∧ i = j
  · rcases h with ⟨rfl, rfl⟩; simp
  · have hp : (a, i) ≠ (b, j) := fun h' ↦ h (Prod.ext_iff.mp h')
    simp [hp]

private lemma pairPerturbDiag_monotone {n : ℕ} {ω₀ : Fin n → ℝ}
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hgap : ∀ i₁ i₂ : Fin n, i₁ < i₂ →
      η * (1 + |pairPerturbationEigPlus Bplus Bminus i₁| +
        |pairPerturbationEigMinus Bplus Bminus i₂|) < ω₀ i₂ - ω₀ i₁) :
    Monotone (pairPerturbDiag ω₀ Bplus Bminus η ∘ pairOrderedEquiv n) := by
  intro k₁ k₂ hk
  obtain ⟨⟨a₁, i₁⟩, hk₁⟩ := (pairOrderedEquiv n).symm.surjective k₁
  obtain ⟨⟨a₂, i₂⟩, hk₂⟩ := (pairOrderedEquiv n).symm.surjective k₂
  subst hk₁; subst hk₂
  simp only [Function.comp_apply, Equiv.apply_symm_apply, pairPerturbDiag]
  have hidx : 2 * i₁.1 + a₁.1 ≤ 2 * i₂.1 + a₂.1 := by
    have h1 := pairOrderedEquiv_symm_val a₁ i₁
    have h2 := pairOrderedEquiv_symm_val a₂ i₂
    simpa [Fin.le_def, h1, h2] using hk
  have hi12 : i₁ ≤ i₂ := by omega
  rcases eq_or_lt_of_le hi12 with rfl | hlt
  · fin_cases a₁ <;> fin_cases a₂
    · exact le_rfl
    · simpa using mul_le_mul_of_nonneg_left
        (pairPerturbationEigMinus_le_eigPlus Bplus Bminus i₁) hη0
    · exfalso; dsimp at hidx; omega
    · exact le_rfl
  · have hmul := hgap i₁ i₂ hlt
    have hmul_sum : η * |pairPerturbationEigPlus Bplus Bminus i₁| +
        η * |pairPerturbationEigMinus Bplus Bminus i₂| < ω₀ i₂ - ω₀ i₁ := by
      nlinarith
    have h_up : η * (if a₁ = 0 then pairPerturbationEigMinus Bplus Bminus i₁
        else pairPerturbationEigPlus Bplus Bminus i₁) ≤
        η * |pairPerturbationEigPlus Bplus Bminus i₁| := by
      refine mul_le_mul_of_nonneg_left ?_ hη0
      split_ifs
      · exact (pairPerturbationEigMinus_le_eigPlus Bplus Bminus i₁).trans (le_abs_self _)
      · exact le_abs_self _
    have h_lo : -(η * |pairPerturbationEigMinus Bplus Bminus i₂|) ≤
        η * (if a₂ = 0 then pairPerturbationEigMinus Bplus Bminus i₂
          else pairPerturbationEigPlus Bplus Bminus i₂) := by
      have h1 : -|pairPerturbationEigMinus Bplus Bminus i₂| ≤
          if a₂ = 0 then pairPerturbationEigMinus Bplus Bminus i₂
          else pairPerturbationEigPlus Bplus Bminus i₂ := by
        split_ifs
        · exact neg_abs_le _
        · exact (neg_abs_le _).trans (pairPerturbationEigMinus_le_eigPlus Bplus Bminus i₂)
      nlinarith [mul_le_mul_of_nonneg_left h1 hη0]
    linarith

private lemma weyl_pair_bound {n : ℕ}
    {Aplus Aminus Ω U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hAp : Aplus.PosDef) (hAm : Aminus.PosDef)
    (hPos : (symplecticMatrix4n Aplus Aminus).PosDef)
    (hΩ_herm : Ω.IsHermitian)
    (hΩ_eq : Ω = CFC.sqrt (CFC.sqrt Aminus * Aplus * CFC.sqrt Aminus))
    (hU_orth : Uᵀ * U = 1) (d : Fin 2 × Fin n → ℝ)
    (hd_mono : Monotone (d ∘ pairOrderedEquiv n))
    {r : ℝ} (hdiff : ‖Uᵀ * Ω * U - Matrix.reindex (pairEquiv n) (pairEquiv n)
      (Matrix.diagonal d)‖ ≤ r) :
    ∀ i : Fin n,
      |hPos.symplecticEigenvalues ⟨2 * i.1, by omega⟩ - d (0, i)| ≤
        ((2 * n : ℕ) : ℝ) * r ∧
      |hPos.symplecticEigenvalues ⟨2 * i.1 + 1, by omega⟩ - d (1, i)| ≤
        ((2 * n : ℕ) : ℝ) * r := by
  let e_fin : Fin n ⊕ Fin n ≃ Fin (2 * n) := (pairEquiv n).symm.trans (pairOrderedEquiv n).symm
  let D := Matrix.reindex (pairEquiv n) (pairEquiv n) (Matrix.diagonal d)
  let M₁ := Matrix.reindex e_fin e_fin (Uᵀ * Ω * U)
  let M₂ := Matrix.reindex e_fin e_fin D
  have hM₁_herm : M₁.IsHermitian :=
    (Matrix.isHermitian_conjTranspose_mul_mul U hΩ_herm).reindex e_fin
  have he_symm : ∀ x : Fin (2 * n), (pairEquiv n).symm (e_fin.symm x) = pairOrderedEquiv n x :=
    fun x ↦ by simp [e_fin]
  have hM₂_eq : M₂ = Matrix.diagonal (d ∘ pairOrderedEquiv n) := by
    ext a b
    simp only [M₂, D, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply,
      Function.comp_apply, he_symm, (pairOrderedEquiv n).injective.eq_iff]
  have hM₂_herm : M₂.IsHermitian := by rw [hM₂_eq]; simp [Matrix.IsHermitian]
  have hentry : ∀ a b : Fin (2 * n), ‖M₁ a b - M₂ a b‖ ≤ r := fun a b ↦ by
    refine (Matrix.norm_apply_le_frobenius_norm (M₁ - M₂) a b).trans ?_
    have heq : M₁ - M₂ = Matrix.reindex e_fin e_fin (Uᵀ * Ω * U - D) := by
      ext p q; simp [M₁, M₂]
    rw [heq, frobenius_norm_mul_submatrix]
    exact hdiff
  have hweyl := fun k : Fin (2 * n) ↦
    Matrix.IsHermitian.abs_eigenvalues₀_sub_le_of_entry_le hM₁_herm hM₂_herm hentry
      (Fin.cast (Fintype.card_fin (2 * n)).symm k).rev
  have hM₁_eig : ∀ k : Fin (2 * n),
      hM₁_herm.eigenvaluesInc (Fin.cast (Fintype.card_fin (2 * n)).symm k) =
        hPos.symplecticEigenvalues k := fun k ↦ by
    have hΩ_herm' : (CFC.sqrt (CFC.sqrt Aminus * Aplus * CFC.sqrt Aminus)).IsHermitian :=
      hΩ_eq ▸ hΩ_herm
    rw [symplecticEigenvalues_symplecticMatrix4n_eq hAp hAm hΩ_herm' k]
    have hM₁_herm' : (Matrix.reindex e_fin e_fin (Uᴴ * Ω * U)).IsHermitian :=
      (Matrix.isHermitian_conjTranspose_mul_mul U hΩ_herm).reindex e_fin
    have hM₁_eq : M₁ = Matrix.reindex e_fin e_fin (Uᴴ * Ω * U) := by
      simp [M₁, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hcongr := congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hM₁_eq hM₁_herm hM₁_herm')
      (Fin.cast (Fintype.card_fin (2 * n)).symm k)
    have hre := Matrix.IsHermitian.eigenvaluesInc_reindex
      (Matrix.isHermitian_conjTranspose_mul_mul U hΩ_herm) e_fin
      (Fin.cast (Fintype.card_fin (2 * n)).symm k)
    have hU_unit : Uᴴ * U = 1 := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hU_orth
    have hun := Matrix.IsHermitian.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hΩ_herm hU_unit
      (Fin.cast (Fintype.card_congr e_fin).symm (Fin.cast (Fintype.card_fin (2 * n)).symm k))
    let k' : Fin (Fintype.card (Fin n ⊕ Fin n)) :=
      Fin.cast (by simp [Fintype.card_sum, two_mul]) k
    have hΩ_congr := congrFun
      (Matrix.IsHermitian.eigenvaluesInc_congr hΩ_eq hΩ_herm hΩ_herm') k'
    have h_idx :
        Fin.cast (Fintype.card_congr e_fin).symm
          (Fin.cast (Fintype.card_fin (2 * n)).symm k) = k' := Fin.ext rfl
    rw [hcongr, hre, hun, h_idx, hΩ_congr]
  have hM₂_eig : ∀ k : Fin (2 * n),
      hM₂_herm.eigenvaluesInc (Fin.cast (Fintype.card_fin (2 * n)).symm k) =
        d (pairOrderedEquiv n k) := fun k ↦ by
    have hdiag_herm : (Matrix.diagonal (d ∘ pairOrderedEquiv n)).IsHermitian := by
      simp [Matrix.IsHermitian]
    rw [Matrix.IsHermitian.eigenvaluesInc_congr hM₂_eq hM₂_herm hdiag_herm,
      Matrix.IsHermitian.eigenvaluesInc_diagonal hd_mono hdiag_herm]
    simp
  intro i
  have h1 := hweyl ⟨2 * i.1, by omega⟩
  have h2 := hweyl ⟨2 * i.1 + 1, by omega⟩
  rw [← Matrix.IsHermitian.eigenvaluesInc_def, ← Matrix.IsHermitian.eigenvaluesInc_def,
    hM₁_eig, hM₂_eig, pairOrderedEquiv_even] at h1
  rw [← Matrix.IsHermitian.eigenvaluesInc_def, ← Matrix.IsHermitian.eigenvaluesInc_def,
    hM₁_eig, hM₂_eig, pairOrderedEquiv_odd] at h2
  simp only [Fintype.card_fin] at h1 h2
  exact ⟨h1, h2⟩

/-- **Appendix A.3 Lemma: Degenerate Perturbation of Symplectic Eigenvalues**
(`LR_Kahler_v2.tex` lines 1154–1188). For `A(\eta) = \mathrm{blockDiag}(A_+(\eta), A_-(\eta))`
with `A_\pm(\eta) = \Omega_0 + \eta B_\pm + \mathcal{O}(\eta^2)` around `0 < \omega_1^0 < \cdots
< \omega_n^0`, the sorted symplectic eigenvalues satisfy
`\omega_{i,\pm}(\eta) = \omega_i^0 + \eta \lambda_{i,\pm} + \mathcal{O}(\eta^2)` for all small
`\eta \ge 0`, where `\lambda_{i,\pm}` are the eigenvalues of the `2 × 2` block `(1/2)(B_+ + B_-)`
on `{i, n + i}`. -/
theorem symplecticEigenvalues_degenerate_perturbation {n : ℕ} {ω₀ : Fin n → ℝ}
    (hω₀_pos : ∀ i, 0 < ω₀ i) (hω₀_mono : StrictMono ω₀)
    (Aplus Aminus : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hBp : Bplusᵀ = Bplus) (hBm : Bminusᵀ = Bminus)
    {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (hAp_symm : ∀ η ∈ Set.Ico 0 δ, (Aplus η)ᵀ = Aplus η)
    (hAm_symm : ∀ η ∈ Set.Ico 0 δ, (Aminus η)ᵀ = Aminus η)
    (hAp : ∀ η ∈ Set.Ico 0 δ, ‖Aplus η - (symplecticOmega0 ω₀ + η • Bplus)‖ ≤ K * η ^ 2)
    (hAm : ∀ η ∈ Set.Ico 0 δ, ‖Aminus η - (symplecticOmega0 ω₀ + η • Bminus)‖ ≤ K * η ^ 2) :
    ∃ C > 0, ∃ δ' > 0, δ' ≤ δ ∧ ∀ η ∈ Set.Ico 0 δ',
      ∃ hPos : (symplecticMatrix4n (Aplus η) (Aminus η)).PosDef,
        ∀ i : Fin n,
          |hPos.symplecticEigenvalues ⟨2 * i.1, by omega⟩ -
            (ω₀ i + η * pairPerturbationEigMinus Bplus Bminus i)| ≤ C * η ^ 2 ∧
          |hPos.symplecticEigenvalues ⟨2 * i.1 + 1, by omega⟩ -
            (ω₀ i + η * pairPerturbationEigPlus Bplus Bminus i)| ≤ C * η ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, δ, hδ, le_rfl, fun η _ ↦ ⟨?_, fun i ↦ Fin.elim0 i⟩⟩
    refine Matrix.PosDef.fromBlocks_zero ?_ ?_
    · exact Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i; exact Fin.elim0 i)
        fun _ hv ↦ False.elim (hv (funext fun i ↦ Fin.elim0 i))
    · exact Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i; exact Fin.elim0 i)
        fun _ hv ↦ False.elim (hv (funext fun i ↦ Fin.elim0 i))
  · obtain ⟨K_Ω, hK_Ω_pos, δ_Ω, hδ_Ω_pos, hδ_Ω_le, hΩ_exp⟩ :=
      omega_matrix_first_order_expansion hω₀_pos Aplus Aminus Bplus Bminus hBp hBm hK hδ
        hAp_symm hAm_symm hAp hAm
    let Ω₀ := symplecticOmega0 ω₀
    let Ω₁ := omegaFirstOrderMatrix ω₀ Bplus Bminus
    let S := swGenerator ω₀ Bplus Bminus
    let Qblk := pairBlockOrthogonal hBp hBm
    let Ω₁_blk := Matrix.reindex (pairEquiv n) (pairEquiv n)
      (Matrix.blockDiagonal (pairPerturbationBlock Bplus Bminus))
    have hS_skew : Sᵀ = -S := swGenerator_transpose ω₀ hBp hBm
    have hSW : Ω₀ * S - S * Ω₀ + Ω₁ = Ω₁_blk :=
      sw_commutator_cancellation hω₀_pos hω₀_mono Bplus Bminus
    let KW := ‖S‖ ^ 2
    let BW := ‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖ + KW
    let C_lin : ℝ :=
      KW * (‖Ω₀‖ + ‖Ω₁‖) * BW + (‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖) *
        (‖S‖ * ‖Ω₁‖ + ‖Ω₁‖ * ‖S‖ + ‖S‖ * ‖Ω₀‖ * ‖S‖ + ‖S‖ * ‖Ω₁‖ * ‖S‖) * BW +
        KW * (‖Ω₀‖ + ‖Ω₁‖) * (‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖) + 1
    let C_tot : ℝ := ‖Qblkᵀ‖ * (BW * K_Ω * BW + C_lin) * ‖Qblk‖ + 1
    let C : ℝ := ((2 * n : ℕ) : ℝ) * C_tot
    have hC_pos : 0 < C := by
      have h2n : 0 < ((2 * n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    let gaps := Finset.univ.image fun p : Fin n × Fin n ↦
      if p.1 < p.2 then (ω₀ p.2 - ω₀ p.1) /
        (1 + |pairPerturbationEigPlus Bplus Bminus p.1| +
          |pairPerturbationEigMinus Bplus Bminus p.2|)
      else 1
    have hgaps_pos : ∀ r ∈ gaps, 0 < r := fun r hr ↦ by
      rcases Finset.mem_image.mp hr with ⟨p, _, rfl⟩
      split_ifs with hp
      · exact div_pos (sub_pos.mpr (hω₀_mono hp)) (by positivity)
      · exact one_pos
    have hgaps_ne : gaps.Nonempty := ⟨_, Finset.mem_image.mpr ⟨(⟨0, hn⟩, ⟨0, hn⟩),
      Finset.mem_univ _, rfl⟩⟩
    let δ_gap := gaps.min' hgaps_ne
    have hδ_gap_pos : 0 < δ_gap := (Finset.lt_min'_iff gaps hgaps_ne).mpr hgaps_pos
    let δ' := min (min δ_Ω (1 / (1 + ‖S‖))) δ_gap
    have hδ'_pos : 0 < δ' := lt_min (lt_min hδ_Ω_pos (by positivity)) hδ_gap_pos
    have hδ'_le : δ' ≤ δ := (min_le_left _ _).trans ((min_le_left _ _).trans hδ_Ω_le)
    refine ⟨C, hC_pos, δ', hδ'_pos, hδ'_le, fun η hη ↦ ?_⟩
    have hη_Ω : η ∈ Set.Ico 0 δ_Ω := ⟨hη.1, lt_of_lt_of_le hη.2
      ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hηS_lt : η < 1 / (1 + ‖S‖) := lt_of_lt_of_le hη.2
      ((min_le_left _ _).trans (min_le_right _ _))
    have hη_le1 : η ≤ 1 := by
      have h1_le : 1 / (1 + ‖S‖) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [norm_nonneg S]) (by positivity)
      exact le_of_lt (lt_of_lt_of_le hηS_lt h1_le)
    have hηS : η * ‖S‖ ≤ 1 := by
      have hpos : 0 < 1 + ‖S‖ := by positivity
      have hmul : η * (1 + ‖S‖) < 1 := (lt_div_iff₀ hpos).mp hηS_lt
      nlinarith [hη.1, norm_nonneg S]
    have hη_gap : η < δ_gap := lt_of_lt_of_le hη.2 (min_le_right _ _)
    obtain ⟨hAp_pos, hAm_pos, hΩ_pos, hΩ_bd⟩ := hΩ_exp η hη_Ω
    let hPos : (symplecticMatrix4n (Aplus η) (Aminus η)).PosDef :=
      Matrix.PosDef.fromBlocks_zero
        (by simpa [Matrix.reindex_apply] using hAp_pos.submatrix (sum2Equiv n).symm.injective)
        (by simpa [Matrix.reindex_apply] using hAm_pos.submatrix (sum2Equiv n).symm.injective)
    refine ⟨hPos, ?_⟩
    let Ω := CFC.sqrt (CFC.sqrt (Aminus η) * Aplus η * CFC.sqrt (Aminus η))
    have hΩ_herm : Ω.IsHermitian := hΩ_pos.isHermitian
    let W := NormedSpace.exp (η • S)
    have hW_trans : Wᵀ = NormedSpace.exp ((-η) • S) := by
      dsimp [W]
      rw [← Matrix.exp_transpose, Matrix.transpose_smul, hS_skew, smul_neg, ← neg_smul]
    have hW_orth : Wᵀ * W = 1 := by
      rw [hW_trans, ← Matrix.exp_add_of_commute _ _
        ((Commute.refl S).smul_left (-η) |>.smul_right η), ← add_smul, neg_add_cancel,
        zero_smul, NormedSpace.exp_zero]
    have hER := frobenius_norm_exp_sub_one_add_le S hη.1 hηS
    have hEL : ‖Wᵀ - (1 - η • S)‖ ≤ KW * η ^ 2 := by
      rw [hW_trans, show (-η) • S = η • (-S) from by rw [neg_smul, smul_neg],
        show (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - η • S = 1 + η • (-S) from by
          rw [smul_neg, sub_eq_add_neg]]
      simpa only [KW, norm_neg] using
        frobenius_norm_exp_sub_one_add_le (-S) hη.1 (by simpa only [norm_neg] using hηS)
    have hη2 : η ^ 2 ≤ 1 := by nlinarith [hη.1, hη_le1]
    have hW_norm : ‖W‖ ≤ BW := by
      have h2 := frobenius_norm_one_add_smul_le S hη.1 hη_le1
      have h3 : ‖W - (1 + η • S)‖ ≤ KW :=
        hER.trans (mul_le_of_le_one_right (by positivity) hη2)
      calc ‖W‖ = ‖(W - (1 + η • S)) + (1 + η • S)‖ := by rw [sub_add_cancel]
        _ ≤ ‖W - (1 + η • S)‖ + ‖1 + η • S‖ := norm_add_le _ _
        _ ≤ KW + (‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖) := add_le_add h3 h2
        _ = BW := by dsimp [BW]; ring
    have hWT_norm : ‖Wᵀ‖ ≤ BW := by
      have h2 : ‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - η • S‖ ≤
          ‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖ := by
        simpa only [sub_eq_add_neg, ← smul_neg, norm_neg] using
          frobenius_norm_one_add_smul_le (-S) hη.1 hη_le1
      have h3 : ‖Wᵀ - (1 - η • S)‖ ≤ KW :=
        hEL.trans (mul_le_of_le_one_right (by positivity) hη2)
      calc ‖Wᵀ‖ = ‖(Wᵀ - (1 - η • S)) + (1 - η • S)‖ := by rw [sub_add_cancel]
        _ ≤ ‖Wᵀ - (1 - η • S)‖ + ‖1 - η • S‖ := norm_add_le _ _
        _ ≤ KW + (‖(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)‖ + ‖S‖) := add_le_add h3 h2
        _ = BW := by dsimp [BW]; ring
    have hSW_est : ‖Wᵀ * (Ω₀ + η • Ω₁) * W - (Ω₀ + η • Ω₁_blk)‖ ≤ C_lin * η ^ 2 :=
      sw_conjugate_linear_bound hn Ω₀ Ω₁ Ω₁_blk S W Wᵀ hη.1 hη_le1 hSW hER hEL hW_norm
    let U := W * Qblk
    have hU_orth : Uᵀ * U = 1 := by
      dsimp only [U]
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ W, hW_orth,
        Matrix.one_mul]
      exact pairBlockOrthogonal_mul hBp hBm
    let d_pair := pairPerturbDiag ω₀ Bplus Bminus η
    let D := Matrix.reindex (pairEquiv n) (pairEquiv n) (Matrix.diagonal d_pair)
    have hD_eq : Qblkᵀ * (Ω₀ + η • Ω₁_blk) * Qblk = D :=
      pairBlockOrthogonal_conj_total ω₀ hBp hBm η
    have hUD_est : ‖Uᵀ * Ω * U - D‖ ≤ C_tot * η ^ 2 := by
      have hsplit : Uᵀ * Ω * U - D =
          Qblkᵀ * (Wᵀ * (Ω - (Ω₀ + η • Ω₁)) * W +
            (Wᵀ * (Ω₀ + η • Ω₁) * W - (Ω₀ + η • Ω₁_blk))) * Qblk := by
        rw [← hD_eq]
        dsimp only [U]
        rw [Matrix.transpose_mul]
        exact alg_conj_split Qblk Qblkᵀ W Wᵀ Ω (Ω₀ + η • Ω₁) (Ω₀ + η • Ω₁_blk)
      have hpart1 : ‖Wᵀ * (Ω - (Ω₀ + η • Ω₁)) * W‖ ≤ BW * K_Ω * BW * η ^ 2 := by
        calc ‖Wᵀ * (Ω - (Ω₀ + η • Ω₁)) * W‖
            ≤ ‖Wᵀ * (Ω - (Ω₀ + η • Ω₁))‖ * ‖W‖ := Matrix.frobenius_norm_mul _ _
          _ ≤ (‖Wᵀ‖ * ‖Ω - (Ω₀ + η • Ω₁)‖) * ‖W‖ :=
              mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
          _ ≤ (BW * (K_Ω * η ^ 2)) * BW :=
              mul_le_mul (mul_le_mul hWT_norm hΩ_bd (norm_nonneg _) (by positivity))
                hW_norm (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hpart := (norm_add_le (Wᵀ * (Ω - (Ω₀ + η • Ω₁)) * W)
        (Wᵀ * (Ω₀ + η • Ω₁) * W - (Ω₀ + η • Ω₁_blk))).trans (add_le_add hpart1 hSW_est)
      rw [hsplit]
      calc ‖Qblkᵀ * (Wᵀ * (Ω - (Ω₀ + η • Ω₁)) * W +
              (Wᵀ * (Ω₀ + η • Ω₁) * W - (Ω₀ + η • Ω₁_blk))) * Qblk‖
          ≤ ‖Qblkᵀ * (Wᵀ * (Ω - (Ω₀ + η • Ω₁)) * W +
              (Wᵀ * (Ω₀ + η • Ω₁) * W - (Ω₀ + η • Ω₁_blk)))‖ * ‖Qblk‖ :=
              Matrix.frobenius_norm_mul _ _
        _ ≤ ‖Qblkᵀ‖ * ‖Wᵀ * (Ω - (Ω₀ + η • Ω₁)) * W +
              (Wᵀ * (Ω₀ + η • Ω₁) * W - (Ω₀ + η • Ω₁_blk))‖ * ‖Qblk‖ :=
              mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ ≤ ‖Qblkᵀ‖ * ((BW * K_Ω * BW + C_lin) * η ^ 2) * ‖Qblk‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hpart.trans_eq (by ring)) (norm_nonneg _))
                (norm_nonneg _)
        _ ≤ C_tot * η ^ 2 := by
              have hle : ‖Qblkᵀ‖ * (BW * K_Ω * BW + C_lin) * ‖Qblk‖ ≤ C_tot := by
                dsimp [C_tot]; linarith
              calc ‖Qblkᵀ‖ * ((BW * K_Ω * BW + C_lin) * η ^ 2) * ‖Qblk‖
                  = (‖Qblkᵀ‖ * (BW * K_Ω * BW + C_lin) * ‖Qblk‖) * η ^ 2 := by ring
                _ ≤ C_tot * η ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg η)
    have hgap_pair : ∀ i₁ i₂ : Fin n, i₁ < i₂ →
        η * (1 + |pairPerturbationEigPlus Bplus Bminus i₁| +
          |pairPerturbationEigMinus Bplus Bminus i₂|) < ω₀ i₂ - ω₀ i₁ := fun i₁ i₂ hlt ↦ by
      have hmem : (ω₀ i₂ - ω₀ i₁) / (1 + |pairPerturbationEigPlus Bplus Bminus i₁| +
            |pairPerturbationEigMinus Bplus Bminus i₂|) ∈ gaps :=
        Finset.mem_image.mpr ⟨(i₁, i₂), Finset.mem_univ _, by simp [hlt]⟩
      have hle_gap := lt_of_lt_of_le hη_gap (gaps.min'_le _ hmem)
      have hden : 0 < 1 + |pairPerturbationEigPlus Bplus Bminus i₁| +
          |pairPerturbationEigMinus Bplus Bminus i₂| := by positivity
      exact (lt_div_iff₀ hden).mp hle_gap
    have hd_mono := pairPerturbDiag_monotone Bplus Bminus hη.1 hgap_pair
    simpa only [d_pair, pairPerturbDiag, ↓reduceIte, one_ne_zero, C, mul_assoc] using
      weyl_pair_bound hAp_pos hAm_pos hPos hΩ_herm rfl hU_orth d_pair hd_mono hUD_est

/-- Strict splitting `\omega_{i,-}(\eta) < \omega_{i,+}(\eta)` for small `\eta > 0` under the
Appendix A.3 distinct-eigenvalue hypothesis `\lambda_{i,-} \ne \lambda_{i,+}`. -/
theorem symplecticEigenvalues_degenerate_split {n : ℕ} {ω₀ : Fin n → ℝ}
    (hω₀_pos : ∀ i, 0 < ω₀ i) (hω₀_mono : StrictMono ω₀)
    (Aplus Aminus : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Bplus Bminus : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hBp : Bplusᵀ = Bplus) (hBm : Bminusᵀ = Bminus)
    {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (hAp_symm : ∀ η ∈ Set.Ico 0 δ, (Aplus η)ᵀ = Aplus η)
    (hAm_symm : ∀ η ∈ Set.Ico 0 δ, (Aminus η)ᵀ = Aminus η)
    (hAp : ∀ η ∈ Set.Ico 0 δ, ‖Aplus η - (symplecticOmega0 ω₀ + η • Bplus)‖ ≤ K * η ^ 2)
    (hAm : ∀ η ∈ Set.Ico 0 δ, ‖Aminus η - (symplecticOmega0 ω₀ + η • Bminus)‖ ≤ K * η ^ 2)
    (hdist : ∀ i : Fin n,
      pairPerturbationEigMinus Bplus Bminus i ≠ pairPerturbationEigPlus Bplus Bminus i) :
    ∃ δ'' > 0, δ'' ≤ δ ∧ ∀ η ∈ Set.Ioo 0 δ'',
      ∃ hPos : (symplecticMatrix4n (Aplus η) (Aminus η)).PosDef,
        ∀ i : Fin n,
          hPos.symplecticEigenvalues ⟨2 * i.1, by omega⟩ <
            hPos.symplecticEigenvalues ⟨2 * i.1 + 1, by omega⟩ := by
  obtain ⟨C, hC_pos, δ', hδ'_pos, hδ'_le, hbound⟩ :=
    symplecticEigenvalues_degenerate_perturbation hω₀_pos hω₀_mono Aplus Aminus Bplus Bminus
      hBp hBm hK hδ hAp_symm hAm_symm hAp hAm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨δ', hδ'_pos, hδ'_le, fun η hη ↦ ?_⟩
    obtain ⟨hPos, _⟩ := hbound η ⟨hη.1.le, hη.2⟩
    exact ⟨hPos, fun i ↦ Fin.elim0 i⟩
  · let gaps := Finset.univ.image fun i : Fin n ↦
      (pairPerturbationEigPlus Bplus Bminus i - pairPerturbationEigMinus Bplus Bminus i) / (3 * C)
    have hgap_pos : ∀ r ∈ gaps, 0 < r := fun r hr ↦ by
      rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
      exact div_pos
        (sub_pos.mpr (lt_of_le_of_ne (pairPerturbationEigMinus_le_eigPlus Bplus Bminus i)
          (hdist i)))
        (by positivity)
    have hgaps_ne : gaps.Nonempty := ⟨_, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
    let δ'' := min δ' (gaps.min' hgaps_ne)
    have hδ''_pos : 0 < δ'' := lt_min hδ'_pos ((Finset.lt_min'_iff gaps hgaps_ne).mpr hgap_pos)
    refine ⟨δ'', hδ''_pos, (min_le_left _ _).trans hδ'_le, fun η hη ↦ ?_⟩
    have hη' : η ∈ Set.Ico 0 δ' := ⟨hη.1.le, lt_of_lt_of_le hη.2 (min_le_left _ _)⟩
    obtain ⟨hPos, hi_bd⟩ := hbound η hη'
    refine ⟨hPos, fun i ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hi_bd i
    have hgap_i := lt_of_lt_of_le hη.2 ((min_le_right _ _).trans
      (gaps.min'_le _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
    have hmul : 3 * C * η < pairPerturbationEigPlus Bplus Bminus i -
        pairPerturbationEigMinus Bplus Bminus i := by
      rwa [lt_div_iff₀ (by positivity : 0 < 3 * C), mul_comm] at hgap_i
    have hmul2 : 2 * C * η ^ 2 < η * (pairPerturbationEigPlus Bplus Bminus i -
        pairPerturbationEigMinus Bplus Bminus i) := by
      nlinarith [hη.1, hC_pos]
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]

end Papers.arxiv_2506_16420
