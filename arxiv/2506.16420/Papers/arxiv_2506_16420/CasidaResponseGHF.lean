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
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2506_16420.MeanFieldGHF
public import Papers.arxiv_2506_16420.WilliamsonNormalForm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# GHF Casida Matrices, Symplectic Eigenvalues, and Non-Vacuity (Section 3.4)

Formalization under standard Lean axioms of the GHF Casida `A, B` matrices, the block
decomposition `\mathfrak{H}_\star^{\mathrm{LR-GHF}} = \mathrm{blockDiag}(A + B, A - B)`
(Eq. `eqn:H_symplectic`), its Williamson symplectic eigenvalues, and a concrete `N = 1, m = 1,
N_b = 2` non-vacuity witness from Section 3.4 of Laura Grazioli, Yukuan Hu, and Eric Cancès
(`arXiv:2506.16420v2`, `LR_Kahler_v2.tex` lines 644–659).

## Main declarations

* `ghfCasidaA`, `ghfCasidaB`, `ghfCasidaA_transpose`, `ghfCasidaB_transpose`: symmetric GHF
  Casida matrices `A_{ia,jb}` and `B_{ia,jb}`.
* `ghfHessianBlockMatrix`, `ghfHessianBlockMatrix_eq_fromBlocks`, `ghf_lr_symplecticEigenvalues`:
  GHF Riemannian Hessian in the Darboux basis as `blockDiag(A + B, A - B)` and its Williamson
  symplectic eigenvalues via `separable_hamiltonian_symplecticEigenvalues`.
* `ghfWitnessV`, `ghfWitnessH`, `ghfWitnessEps`, `ghfWitnessEps_nus`, `ghfWitness_aufbau`,
  `ghfWitness_casida_posDef`, `ghfWitness_symplecticEigenvalues`: non-vacuity witness for
  `N = 1, m = 1, N_b = 2` jointly instantiating Aufbau diagonalization, strict HOMO–LUMO gap,
  `(A + B).PosDef`, and `(A - B).PosDef`.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 3.4
  (`\label{subsec:mean-field_models}`, lines 644–659).

## Formalization Notes

None.
-/

public section
open Complex Matrix
open scoped Matrix.Norms.Frobenius MatrixOrder
noncomputable section
namespace Papers.arxiv_2506_16420

section CasidaHessian

private theorem ghfAufbauProjector_eq_one_conj {N m Nb : ℕ} (hdim : N + m = Nb) :
    (ghfAufbauProjector hdim).1 =
      (1 : Matrix.unitaryGroup (Fin Nb) ℂ).1 * blockProj N m hdim *
        star (1 : Matrix.unitaryGroup (Fin Nb) ℂ).1 := by
  simp [coe_ghfAufbauProjector]

private theorem conjTranspose_single_one {N m : ℕ} (i : Fin N) (a : Fin m) :
    (Matrix.single i a (1 : ℂ))ᴴ = Matrix.single a i 1 := by
  ext r s; simp [Matrix.single_apply, and_comm]

private theorem conj_ofReal_inv_sqrt2 :
    starRingEnd ℂ (1 / (Real.sqrt 2 : ℂ)) = (1 / (Real.sqrt 2 : ℂ)) := by
  have h1 : (1 / (Real.sqrt 2 : ℂ)) = (((1 / Real.sqrt 2 : ℝ) : ℂ)) := by push_cast; rfl
  rw [h1, Complex.conj_ofReal]

private theorem ghfBasisU_eq_blockEquiv {N m Nb : ℕ} (hdim : N + m = Nb) (p : Fin N × Fin m) :
    ghfBasisU hdim p =
      grassmannTangentBlockEquiv hdim 1 (ghfAufbauProjector_eq_one_conj hdim)
        ((1 / Real.sqrt 2 : ℂ) • Matrix.single p.1 p.2 1) := by
  ext1
  rw [coe_ghfBasisU, coe_grassmannTangentBlockEquiv_apply, Matrix.UnitaryGroup.one_val,
    Matrix.one_mul, star_one, Matrix.mul_one, Matrix.conjTranspose_smul, RCLike.star_def,
    conj_ofReal_inv_sqrt2, conjTranspose_single_one]

/-- GHF Casida `A` matrix:
`A_{ia,jb} = (\varepsilon_a - \varepsilon_i)\delta_{ij}\delta_{ab} + (ai||jb)`
(`LR_Kahler_v2.tex` line 649). -/
def ghfCasidaA {N m Nb : ℕ} (hdim : N + m = Nb) (ε : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  Matrix.of fun p q ↦
    (ε (blockSumEquiv hdim (Sum.inr p.2)) - ε (blockSumEquiv hdim (Sum.inl p.1))) *
        (if p.1 = q.1 ∧ p.2 = q.2 then 1 else 0) +
      V.antisym (blockSumEquiv hdim (Sum.inr p.2)) (blockSumEquiv hdim (Sum.inl p.1))
        (blockSumEquiv hdim (Sum.inl q.1)) (blockSumEquiv hdim (Sum.inr q.2))

theorem ghfCasidaA_def {N m Nb : ℕ} (hdim : N + m = Nb) (ε : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) :
    ghfCasidaA hdim ε V = Matrix.of fun p q ↦
      (ε (blockSumEquiv hdim (Sum.inr p.2)) - ε (blockSumEquiv hdim (Sum.inl p.1))) *
          (if p.1 = q.1 ∧ p.2 = q.2 then 1 else 0) +
        V.antisym (blockSumEquiv hdim (Sum.inr p.2)) (blockSumEquiv hdim (Sum.inl p.1))
          (blockSumEquiv hdim (Sum.inl q.1)) (blockSumEquiv hdim (Sum.inr q.2)) := by rfl

@[simp, grind =]
theorem ghfCasidaA_apply {N m Nb : ℕ} (hdim : N + m = Nb) (ε : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (p q : Fin N × Fin m) :
    ghfCasidaA hdim ε V p q =
      (ε (blockSumEquiv hdim (Sum.inr p.2)) - ε (blockSumEquiv hdim (Sum.inl p.1))) *
          (if p.1 = q.1 ∧ p.2 = q.2 then 1 else 0) +
        V.antisym (blockSumEquiv hdim (Sum.inr p.2)) (blockSumEquiv hdim (Sum.inl p.1))
          (blockSumEquiv hdim (Sum.inl q.1)) (blockSumEquiv hdim (Sum.inr q.2)) := by rfl

/-- GHF Casida `B` matrix: `B_{ia,jb} = (ai||bj)` (`LR_Kahler_v2.tex` line 649). -/
def ghfCasidaB {N m Nb : ℕ} (hdim : N + m = Nb) (V : TwoElectronIntegrals Nb) :
    Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  Matrix.of fun p q ↦
    V.antisym (blockSumEquiv hdim (Sum.inr p.2)) (blockSumEquiv hdim (Sum.inl p.1))
      (blockSumEquiv hdim (Sum.inr q.2)) (blockSumEquiv hdim (Sum.inl q.1))

theorem ghfCasidaB_def {N m Nb : ℕ} (hdim : N + m = Nb) (V : TwoElectronIntegrals Nb) :
    ghfCasidaB hdim V = Matrix.of fun p q ↦
      V.antisym (blockSumEquiv hdim (Sum.inr p.2)) (blockSumEquiv hdim (Sum.inl p.1))
        (blockSumEquiv hdim (Sum.inr q.2)) (blockSumEquiv hdim (Sum.inl q.1)) := by rfl

@[simp, grind =]
theorem ghfCasidaB_apply {N m Nb : ℕ} (hdim : N + m = Nb) (V : TwoElectronIntegrals Nb)
    (p q : Fin N × Fin m) :
    ghfCasidaB hdim V p q =
      V.antisym (blockSumEquiv hdim (Sum.inr p.2)) (blockSumEquiv hdim (Sum.inl p.1))
        (blockSumEquiv hdim (Sum.inr q.2)) (blockSumEquiv hdim (Sum.inl q.1)) := by rfl

/-- Symmetry `A^T = A` of the GHF Casida `A` matrix. -/
theorem ghfCasidaA_transpose {N m Nb : ℕ} (hdim : N + m = Nb) (ε : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) : (ghfCasidaA hdim ε V)ᵀ = ghfCasidaA hdim ε V := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, ghfCasidaA_apply]
  congr 1
  · by_cases hij : i = j <;> by_cases hab : a = b
    · subst hij; subst hab; simp
    · simp [hab, Ne.symm hab]
    · simp [hij, Ne.symm hij]
    · simp [hij, Ne.symm hij]
  · rw [V.antisym_swap_pair, V.antisym_swap_both]

/-- Symmetry `B^T = B` of the GHF Casida `B` matrix. -/
theorem ghfCasidaB_transpose {N m Nb : ℕ} (hdim : N + m = Nb) (V : TwoElectronIntegrals Nb) :
    (ghfCasidaB hdim V)ᵀ = ghfCasidaB hdim V := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, ghfCasidaB_apply]
  exact V.antisym_swap_pair _ _ _ _

/-- `2 N m × 2 N m` real Hessian block matrix `\mathfrak{H}_\star^{\mathrm{LR-GHF}}` of
`E^{\mathrm{GHF}}` at `\gamma_\star` in the Darboux basis `ghfDarbouxVectors hdim`
(`Eq. eqn:H_symplectic`). -/
def ghfHessianBlockMatrix {N m Nb : ℕ} (hdim : N + m = Nb) (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb) :
    Matrix (Fin (N * m) ⊕ Fin (N * m)) (Fin (N * m) ⊕ Fin (N * m)) ℝ :=
  Matrix.of fun p q ↦
    grassmannMetric (ghfAufbauProjector hdim) (ghfDarbouxVectors hdim p)
      (ghfHessian h hh V (ghfAufbauProjector hdim) (ghfDarbouxVectors hdim q))

theorem ghfHessianBlockMatrix_def {N m Nb : ℕ} (hdim : N + m = Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb) :
    ghfHessianBlockMatrix hdim h hh V = Matrix.of fun p q ↦
      grassmannMetric (ghfAufbauProjector hdim) (ghfDarbouxVectors hdim p)
        (ghfHessian h hh V (ghfAufbauProjector hdim) (ghfDarbouxVectors hdim q)) := by rfl

@[simp, grind =]
theorem ghfHessianBlockMatrix_apply {N m Nb : ℕ} (hdim : N + m = Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb)
    (p q : Fin (N * m) ⊕ Fin (N * m)) :
    ghfHessianBlockMatrix hdim h hh V p q =
      grassmannMetric (ghfAufbauProjector hdim) (ghfDarbouxVectors hdim p)
        (ghfHessian h hh V (ghfAufbauProjector hdim) (ghfDarbouxVectors hdim q)) := by rfl

private theorem single_block_eq_single_global {N m Nb : ℕ} (hdim : N + m = Nb)
    (c : ℂ) (i : Fin N) (a : Fin m) :
    blockMatrix hdim 0 (c • Matrix.single i a 1) (star c • Matrix.single a i 1) 0 =
      Matrix.single (blockSumEquiv hdim (Sum.inl i)) (blockSumEquiv hdim (Sum.inr a)) c +
        Matrix.single (blockSumEquiv hdim (Sum.inr a))
          (blockSumEquiv hdim (Sum.inl i)) (star c) := by
  ext p q
  obtain ⟨sp, rfl⟩ := (blockSumEquiv hdim).surjective p
  obtain ⟨sq, rfl⟩ := (blockSumEquiv hdim).surjective q
  simp only [blockMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.add_apply, Matrix.single_apply, (blockSumEquiv hdim).injective.eq_iff]
  rcases sp with i' | a' <;> rcases sq with j' | b'
  · simp
  · by_cases hi : i = i' <;> by_cases ha : a = b' <;> simp [hi, ha, eq_comm]
  · by_cases ha : a = a' <;> by_cases hi : i = j' <;> simp [ha, hi, eq_comm]
  · simp

private theorem trace_single_mul {Nb : ℕ} (p q : Fin Nb) (c : ℂ)
    (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    (Matrix.single p q c * M).trace = c * M q p := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro k _ hkq; simp [hkq.symm]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · intro x _ hxp
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [hxp.symm]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private theorem ghfTwoBodyMatrix_single {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (j b : Fin Nb) (c : ℂ) (p q : Fin Nb) :
    ghfTwoBodyMatrix V (Matrix.single j b c) p q = (V.antisym p q b j : ℂ) * c := by
  rw [ghfTwoBodyMatrix_apply, Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro s _ hsj; simp [hsj.symm]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · intro r _ hrb
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    simp [hrb.symm]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private theorem commutator_aufbau_commutator_single {N m Nb : ℕ} (hdim : N + m = Nb)
    (ε : Fin Nb → ℝ) (c : ℂ) (j : Fin N) (b : Fin m) :
    commutator (ghfAufbauProjector hdim).1
      (commutator (blockMatrix hdim 0 (c • Matrix.single j b 1)
          (star c • Matrix.single b j 1) 0)
        (Matrix.diagonal (fun p ↦ (ε p : ℂ)))) =
      blockMatrix hdim 0
        (((ε (blockSumEquiv hdim (Sum.inr b)) - ε (blockSumEquiv hdim (Sum.inl j)) : ℝ) : ℂ) •
          (c • Matrix.single j b 1))
        (((ε (blockSumEquiv hdim (Sum.inr b)) - ε (blockSumEquiv hdim (Sum.inl j)) : ℝ) : ℂ) •
          (star c • Matrix.single b j 1))
        0 := by
  have hD : Matrix.diagonal (fun p ↦ (ε p : ℂ)) =
      blockMatrix hdim (Matrix.diagonal fun k ↦ (ε (blockSumEquiv hdim (Sum.inl k)) : ℂ)) 0 0
        (Matrix.diagonal fun d ↦ (ε (blockSumEquiv hdim (Sum.inr d)) : ℂ)) := by
    ext p q
    obtain ⟨sp, rfl⟩ := (blockSumEquiv hdim).surjective p
    obtain ⟨sq, rfl⟩ := (blockSumEquiv hdim).surjective q
    simp only [blockMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.diagonal_apply, (blockSumEquiv hdim).injective.eq_iff]
    rcases sp with i' | a' <;> rcases sq with j' | b'
    · by_cases hij : i' = j' <;> simp [hij]
    · simp
    · simp
    · by_cases hab : a' = b' <;> simp [hab]
  rw [hD, coe_ghfAufbauProjector, blockProj_def, commutator_def, commutator_def,
    blockMatrix_mul, blockMatrix_mul, blockMatrix_sub, blockMatrix_mul, blockMatrix_mul,
    blockMatrix_sub]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, sub_zero, zero_sub,
    Matrix.one_mul, Matrix.mul_one, neg_sub]
  congr 1
  · ext i a
    simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul]
    by_cases hia : j = i ∧ b = a
    · rcases hia with ⟨rfl, rfl⟩; simp [Complex.ofReal_sub]; ring
    · simp [hia]
  · ext a i
    simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul]
    by_cases hai : b = a ∧ j = i
    · rcases hai with ⟨rfl, rfl⟩; simp [Complex.ofReal_sub]; ring
    · simp [hai]

private theorem grassmannMetric_ghfHessian_single {N m Nb : ℕ} (hdim : N + m = Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb)
    (ε : Fin Nb → ℝ) (hAufbau : ghfFockMatrix h V (ghfAufbauProjector hdim).1 =
      Matrix.diagonal (fun p ↦ (ε p : ℂ)))
    (c₁ c₂ : ℂ) (i j : Fin N) (a b : Fin m) :
    let Q₁ : grassmannTangentSpace (ghfAufbauProjector hdim) :=
      grassmannTangentBlockEquiv hdim 1 (ghfAufbauProjector_eq_one_conj hdim)
        (c₁ • Matrix.single i a 1)
    let Q₂ : grassmannTangentSpace (ghfAufbauProjector hdim) :=
      grassmannTangentBlockEquiv hdim 1 (ghfAufbauProjector_eq_one_conj hdim)
        (c₂ • Matrix.single j b 1)
    grassmannMetric (ghfAufbauProjector hdim) Q₁ (ghfHessian h hh V (ghfAufbauProjector hdim) Q₂) =
      ((ε (blockSumEquiv hdim (Sum.inr a)) - ε (blockSumEquiv hdim (Sum.inl i))) *
          (if i = j ∧ a = b then 1 else 0) +
        V.antisym (blockSumEquiv hdim (Sum.inr a)) (blockSumEquiv hdim (Sum.inl i))
          (blockSumEquiv hdim (Sum.inl j)) (blockSumEquiv hdim (Sum.inr b))) *
          (2 * (star c₁ * c₂).re) +
        V.antisym (blockSumEquiv hdim (Sum.inr a)) (blockSumEquiv hdim (Sum.inl i))
          (blockSumEquiv hdim (Sum.inr b)) (blockSumEquiv hdim (Sum.inl j)) *
          (2 * (c₁ * c₂).re) := by
  intro Q₁ Q₂
  have hQ₁ : Q₁.1 = blockMatrix hdim 0 (c₁ • Matrix.single i a 1)
      (star c₁ • Matrix.single a i 1) 0 := by
    dsimp [Q₁]
    rw [Matrix.one_mul, star_one, Matrix.mul_one, Matrix.conjTranspose_smul,
      conjTranspose_single_one, Complex.star_def]
  have hQ₂ : Q₂.1 = blockMatrix hdim 0 (c₂ • Matrix.single j b 1)
      (star c₂ • Matrix.single b j 1) 0 := by
    dsimp [Q₂]
    rw [Matrix.one_mul, star_one, Matrix.mul_one, Matrix.conjTranspose_smul,
      conjTranspose_single_one, Complex.star_def]
  rw [grassmannMetric_eq_trace, coe_ghfHessian, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have horth := grassmannProj_orthogonal (ghfAufbauProjector hdim) (ghfTwoBodyMatrix V Q₂.1) Q₁
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, sub_eq_zero,
    Matrix.trace_mul_comm (ghfTwoBodyMatrix V Q₂.1) Q₁.1,
    Matrix.trace_mul_comm (grassmannProj (ghfAufbauProjector hdim) _) Q₁.1] at horth
  rw [← horth, hAufbau]
  set i' := blockSumEquiv hdim (Sum.inl i)
  set a' := blockSumEquiv hdim (Sum.inr a)
  set j' := blockSumEquiv hdim (Sum.inl j)
  set b' := blockSumEquiv hdim (Sum.inr b)
  have hterm1 :
      (Q₁.1 * commutator (ghfAufbauProjector hdim).1
        (commutator Q₂.1 (Matrix.diagonal (fun p ↦ (ε p : ℂ))))).trace.re =
        ((ε a' - ε i') * (if i = j ∧ a = b then 1 else 0)) * (2 * (star c₁ * c₂).re) := by
    rw [hQ₁, hQ₂, commutator_aufbau_commutator_single, single_block_eq_single_global]
    simp only [smul_smul]
    have hstar : star (((ε b' - ε j' : ℝ) : ℂ) * c₂) = ((ε b' - ε j' : ℝ) : ℂ) * star c₂ := by
      simp [star_mul']
    rw [← hstar, single_block_eq_single_global, Matrix.add_mul, Matrix.trace_add,
      trace_single_mul, trace_single_mul, hstar]
    simp only [Matrix.add_apply, Matrix.single_apply, (blockSumEquiv hdim).injective.eq_iff,
      reduceCtorEq, and_false, ↓reduceIte, add_zero, zero_add]
    by_cases hij : i = j <;> by_cases hab : a = b
    · subst hij; subst hab
      simp only [and_self, ↓reduceIte, mul_one]
      have hconj : c₁ * (((ε b' - ε j' : ℝ) : ℂ) * star c₂) =
          star (star c₁ * (((ε b' - ε j' : ℝ) : ℂ) * c₂)) := by
        simp [star_mul', mul_comm, mul_left_comm]
      have hre : (c₁ * (((ε b' - ε j' : ℝ) : ℂ) * star c₂) +
          star c₁ * (((ε b' - ε j' : ℝ) : ℂ) * c₂)).re =
          2 * ((ε b' - ε j') * (star c₁ * c₂).re) := by
        rw [hconj, Complex.star_def, add_comm, Complex.add_conj, Complex.ofReal_re,
          mul_left_comm (starRingEnd ℂ c₁), Complex.re_ofReal_mul]
      dsimp [a', i', b', j'] at hre ⊢
      rw [hre]; ring
    · simp [hij, hab, Ne.symm hab]
    · simp [hij, hab, Ne.symm hij]
    · simp [hij, hab, Ne.symm hij]
  have hterm2 :
      (Q₁.1 * ghfTwoBodyMatrix V Q₂.1).trace.re =
        V.antisym a' i' j' b' * (2 * (star c₁ * c₂).re) +
          V.antisym a' i' b' j' * (2 * (c₁ * c₂).re) := by
    rw [hQ₁, hQ₂, single_block_eq_single_global, single_block_eq_single_global,
      ghfTwoBodyMatrix_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, trace_single_mul, trace_single_mul,
      trace_single_mul, trace_single_mul, ghfTwoBodyMatrix_single, ghfTwoBodyMatrix_single,
      ghfTwoBodyMatrix_single, ghfTwoBodyMatrix_single, V.antisym_swap_both a' i' j' b',
      V.antisym_swap_both a' i' b' j']
    have hre1 : (c₁ * ((V.antisym a' i' j' b' : ℂ) * star c₂) +
        star c₁ * ((V.antisym a' i' j' b' : ℂ) * c₂)).re =
        V.antisym a' i' j' b' * (2 * (star c₁ * c₂).re) := by
      have hc : c₁ * ((V.antisym a' i' j' b' : ℂ) * star c₂) +
          star c₁ * ((V.antisym a' i' j' b' : ℂ) * c₂) =
          (V.antisym a' i' j' b' : ℂ) * (star c₁ * c₂ + star (star c₁ * c₂)) := by
        simp [star_mul']; ring
      rw [hc, Complex.star_def, Complex.add_conj, Complex.re_ofReal_mul, Complex.ofReal_re]
    have hre2 : (c₁ * ((V.antisym a' i' b' j' : ℂ) * c₂) +
        star c₁ * ((V.antisym a' i' b' j' : ℂ) * star c₂)).re =
        V.antisym a' i' b' j' * (2 * (c₁ * c₂).re) := by
      have hc : c₁ * ((V.antisym a' i' b' j' : ℂ) * c₂) +
          star c₁ * ((V.antisym a' i' b' j' : ℂ) * star c₂) =
          (V.antisym a' i' b' j' : ℂ) * (c₁ * c₂ + star (c₁ * c₂)) := by
        simp [star_mul']; ring
      rw [hc, Complex.star_def, Complex.add_conj, Complex.re_ofReal_mul, Complex.ofReal_re]
    change (c₁ * ((V.antisym a' i' b' j' : ℂ) * c₂) +
        c₁ * ((V.antisym a' i' j' b' : ℂ) * star c₂) +
        (star c₁ * ((V.antisym a' i' j' b' : ℂ) * c₂) +
        star c₁ * ((V.antisym a' i' b' j' : ℂ) * star c₂))).re = _
    rw [show c₁ * ((V.antisym a' i' b' j' : ℂ) * c₂) +
        c₁ * ((V.antisym a' i' j' b' : ℂ) * star c₂) +
        (star c₁ * ((V.antisym a' i' j' b' : ℂ) * c₂) +
        star c₁ * ((V.antisym a' i' b' j' : ℂ) * star c₂)) =
        (c₁ * ((V.antisym a' i' j' b' : ℂ) * star c₂) +
        star c₁ * ((V.antisym a' i' j' b' : ℂ) * c₂)) +
        (c₁ * ((V.antisym a' i' b' j' : ℂ) * c₂) +
        star c₁ * ((V.antisym a' i' b' j' : ℂ) * star c₂)) by ring,
      Complex.add_re, hre1, hre2]
  rw [hterm1, hterm2]; ring

/-- Block decomposition of the GHF Hessian (`Eq. eqn:H_symplectic`, `LR_Kahler_v2.tex` line 645):
`\mathfrak{H}_\star^{\mathrm{LR-GHF}} = \mathrm{blockDiag}(A + B, A - B)`. -/
theorem ghfHessianBlockMatrix_eq_fromBlocks {N m Nb : ℕ} (hdim : N + m = Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb)
    (ε : Fin Nb → ℝ) (hAufbau : ghfFockMatrix h V (ghfAufbauProjector hdim).1 =
      Matrix.diagonal (fun p ↦ (ε p : ℂ))) :
    let Ar := Matrix.reindex finProdFinEquiv finProdFinEquiv (ghfCasidaA hdim ε V)
    let Br := Matrix.reindex finProdFinEquiv finProdFinEquiv (ghfCasidaB hdim V)
    ghfHessianBlockMatrix hdim h hh V = Matrix.fromBlocks (Ar + Br) 0 0 (Ar - Br) := by
  intro Ar Br
  let r : ℂ := (1 / Real.sqrt 2 : ℂ)
  have hrr : r * r = (2⁻¹ : ℂ) := by
    have hsq : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
    dsimp [r]; field_simp [hne]; rw [sq, hsq]
  have hsr : star r = r := conj_ofReal_inv_sqrt2
  have h2rr : 2 * (star r * r).re = 1 := by rw [hsr, hrr]; norm_num
  have h2rr' : 2 * (r * r).re = 1 := by rw [hrr]; norm_num
  have h2ri : 2 * (star r * ((-Complex.I) * r)).re = 0 := by
    rw [hsr, show r * (-Complex.I * r) = -Complex.I * (r * r) by ring, hrr]; simp
  have h2ri' : 2 * (r * ((-Complex.I) * r)).re = 0 := by
    rw [show r * (-Complex.I * r) = -Complex.I * (r * r) by ring, hrr]; simp
  have hstar_neg_Ir : star ((-Complex.I) * r) = Complex.I * r := by
    rw [star_mul', hsr, Complex.star_def, map_neg, Complex.conj_I, neg_neg]
  have h2ir : 2 * (star ((-Complex.I) * r) * r).re = 0 := by
    rw [hstar_neg_Ir, show Complex.I * r * r = Complex.I * (r * r) by ring, hrr]; simp
  have h2ir' : 2 * (((-Complex.I) * r) * r).re = 0 := by
    rw [show (-Complex.I * r) * r = -Complex.I * (r * r) by ring, hrr]; simp
  have h2ii : 2 * (star ((-Complex.I) * r) * ((-Complex.I) * r)).re = 1 := by
    rw [hstar_neg_Ir,
      show (Complex.I * r) * (-Complex.I * r) = (-(Complex.I * Complex.I)) * (r * r) by ring,
      Complex.I_mul_I, neg_neg, one_mul, hrr]; norm_num
  have h2ii' : 2 * (((-Complex.I) * r) * ((-Complex.I) * r)).re = -1 := by
    rw [show (-Complex.I * r) * (-Complex.I * r) = (Complex.I * Complex.I) * (r * r) by ring,
      Complex.I_mul_I, hrr]; norm_num
  have hJ_eq : ∀ p : Fin N × Fin m,
      -grassmannJ (ghfAufbauProjector hdim) (ghfBasisU hdim p) =
        grassmannTangentBlockEquiv hdim 1 (ghfAufbauProjector_eq_one_conj hdim)
          (((-Complex.I) * r) • Matrix.single p.1 p.2 1) := fun p ↦ by
    rw [ghfBasisU_eq_blockEquiv, grassmannJ_block, ← map_neg, ← neg_smul, smul_smul]
  ext p q
  rcases p with k | k <;> rcases q with l | l <;>
  · obtain ⟨⟨i, a⟩, hk⟩ := finProdFinEquiv.surjective k
    obtain ⟨⟨j, b⟩, hl⟩ := finProdFinEquiv.surjective l
    subst hk; subst hl
    simp only [ghfHessianBlockMatrix_apply, ghfDarbouxVectors_inl, ghfDarbouxVectors_inr,
      finProdFinEquiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply,
      Matrix.zero_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Ar, Br, ghfCasidaA_apply,
      ghfCasidaB_apply]
    first
    | (rw [ghfBasisU_eq_blockEquiv, ghfBasisU_eq_blockEquiv,
        grassmannMetric_ghfHessian_single hdim h hh V ε hAufbau, h2rr, h2rr']; ring)
    | (rw [ghfBasisU_eq_blockEquiv, hJ_eq,
        grassmannMetric_ghfHessian_single hdim h hh V ε hAufbau, h2ri, h2ri']; ring)
    | (rw [hJ_eq, ghfBasisU_eq_blockEquiv,
        grassmannMetric_ghfHessian_single hdim h hh V ε hAufbau, h2ir, h2ir']; ring)
    | (rw [hJ_eq, hJ_eq,
        grassmannMetric_ghfHessian_single hdim h hh V ε hAufbau, h2ii, h2ii']; ring)

/-- **Linear-Response GHF Symplectic Eigenvalues** (`LR_Kahler_v2.tex` line 653): when `A + B`
and `A - B` are positive definite, `\mathfrak{H}_\star^{\mathrm{LR-GHF}}` is positive definite and
its Williamson symplectic eigenvalues are the eigenvalues of
`\widetilde{\Omega} = ((A + B)^{1/2} (A - B) (A + B)^{1/2})^{1/2}`. -/
theorem ghf_lr_symplecticEigenvalues {N m Nb : ℕ} (hdim : N + m = Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb)
    (ε : Fin Nb → ℝ) (hAufbau : ghfFockMatrix h V (ghfAufbauProjector hdim).1 =
      Matrix.diagonal (fun p ↦ (ε p : ℂ)))
    (hAdd : (Matrix.reindex finProdFinEquiv finProdFinEquiv (ghfCasidaA hdim ε V) +
      Matrix.reindex finProdFinEquiv finProdFinEquiv (ghfCasidaB hdim V)).PosDef)
    (hSub : (Matrix.reindex finProdFinEquiv finProdFinEquiv (ghfCasidaA hdim ε V) -
      Matrix.reindex finProdFinEquiv finProdFinEquiv (ghfCasidaB hdim V)).PosDef) :
    let Ar := Matrix.reindex finProdFinEquiv finProdFinEquiv (ghfCasidaA hdim ε V)
    let Br := Matrix.reindex finProdFinEquiv finProdFinEquiv (ghfCasidaB hdim V)
    let Hmat := ghfHessianBlockMatrix hdim h hh V
    let Ωtilde := CFC.sqrt (CFC.sqrt (Ar + Br) * (Ar - Br) * CFC.sqrt (Ar + Br))
    Hmat.PosDef ∧ ∀ hHmat : Hmat.PosDef, ∃ U : Matrix (Fin (N * m)) (Fin (N * m)) ℝ,
      Uᵀ * U = 1 ∧ Uᵀ * Ωtilde * U = Matrix.diagonal hHmat.symplecticEigenvalues := by
  intro Ar Br Hmat Ωtilde
  have heq : Hmat = Matrix.fromBlocks (Ar + Br) 0 0 (Ar - Br) :=
    ghfHessianBlockMatrix_eq_fromBlocks hdim h hh V ε hAufbau
  obtain ⟨hMpos, hMspec⟩ := separable_hamiltonian_symplecticEigenvalues (N * m) hAdd hSub
  refine ⟨heq ▸ hMpos, fun hHmat ↦ ?_⟩
  obtain ⟨U, hUo, hUd⟩ := hMspec (heq ▸ hHmat)
  have hcongr : hHmat.symplecticEigenvalues = (heq ▸ hHmat).symplecticEigenvalues :=
    Matrix.PosDef.symplecticEigenvalues_congr heq hHmat (heq ▸ hHmat)
  exact ⟨U, hUo, hcongr ▸ hUd⟩

end CasidaHessian

/-! ### 5. Concrete Non-Vacuity Witness (`N = 1, m = 1, N_b = 2`) -/

section NonVacuity

private def witnessVal (p q r s : Fin 2) : ℝ :=
  if (p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0) ∨ (p = 1 ∧ q = 1 ∧ r = 1 ∧ s = 1) then 2
  else if (p = 0 ∧ q = 0 ∧ r = 1 ∧ s = 1) ∨ (p = 1 ∧ q = 1 ∧ r = 0 ∧ s = 0) then 1
  else if p ≠ q ∧ r ≠ s then 1 / 2
  else 0

/-- Parity-symmetric interacting two-electron integral tensor on `N_b = 2` orbitals (`J_{01} = 1`,
`K_{01} = 1/2`). -/
def ghfWitnessV : TwoElectronIntegrals 2 where
  val := witnessVal
  symm_left p q r s := by
    fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;> simp [witnessVal]
  symm_right p q r s := by
    fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;> simp [witnessVal]
  symm_pair p q r s := by
    fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;> simp [witnessVal]

/-- Non-degenerate one-electron Hamiltonian `h = \mathrm{diag}(1, 2)` on `N_b = 2` orbitals. -/
def ghfWitnessH : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1 : ℂ), (2 : ℂ)]

theorem ghfWitnessH_isHermitian : ghfWitnessH.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ghfWitnessH]

/-- Aufbau orbital energies `\varepsilon = (1, 5/2)` satisfying strict HOMO–LUMO gap. -/
def ghfWitnessEps : Fin 2 → ℝ := ![1, 5 / 2]

theorem ghfWitnessEps_nus : IsNonUnfilledShell (rfl : 1 + 1 = 2) ghfWitnessEps := by
  rw [isNonUnfilledShell_iff]
  refine ⟨fun i j hij ↦ ?_, fun i a ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · rfl
    · norm_num [ghfWitnessEps]
    · exact absurd hij (by decide)
    · rfl
  fin_cases i; fin_cases a
  change ghfWitnessEps 0 < ghfWitnessEps 1; norm_num [ghfWitnessEps]

theorem ghfWitness_aufbau :
    ghfFockMatrix ghfWitnessH ghfWitnessV (ghfAufbauProjector (rfl : 1 + 1 = 2)).1 =
      Matrix.diagonal (fun p ↦ (ghfWitnessEps p : ℂ)) := by
  have hproj : (ghfAufbauProjector (rfl : 1 + 1 = 2)).1 = Matrix.diagonal ![(1 : ℂ), (0 : ℂ)] := by
    have h0 : blockSumEquiv (rfl : 1 + 1 = 2) (Sum.inl (0 : Fin 1)) = 0 := rfl
    have h1 : blockSumEquiv (rfl : 1 + 1 = 2) (Sum.inr (0 : Fin 1)) = 1 := rfl
    have hs0 : (blockSumEquiv (rfl : 1 + 1 = 2)).symm 0 = Sum.inl 0 :=
      (blockSumEquiv _).symm_apply_eq.mpr h0.symm
    have hs1 : (blockSumEquiv (rfl : 1 + 1 = 2)).symm 1 = Sum.inr 0 :=
      (blockSumEquiv _).symm_apply_eq.mpr h1.symm
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [coe_ghfAufbauProjector, blockProj_def, blockMatrix_def, hs0, hs1]
  rw [hproj]
  ext p q
  rw [ghfFockMatrix_def, Matrix.add_apply, ghfTwoBodyMatrix_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases p <;> fin_cases q <;>
    simp [ghfWitnessH, ghfWitnessV, witnessVal, ghfWitnessEps]; norm_num

private theorem witness_casidaA_eq :
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (ghfCasidaA (rfl : 1 + 1 = 2) ghfWitnessEps ghfWitnessV) = 1 := by
  ext i j; fin_cases i; fin_cases j
  have h00 : blockSumEquiv (rfl : 1 + 1 = 2) (Sum.inl (0 : Fin 1)) = 0 := rfl
  have h01 : blockSumEquiv (rfl : 1 + 1 = 2) (Sum.inr (0 : Fin 1)) = 1 := rfl
  have hp : ∀ x : Fin (1 * 1), finProdFinEquiv.symm x = (0, 0) := fun _ ↦ Subsingleton.elim _ _
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, ghfCasidaA_apply, Matrix.one_apply,
    ↓reduceIte]
  rw [hp, h00, h01]; simp [ghfWitnessEps, ghfWitnessV, witnessVal]; norm_num

private theorem witness_casidaB_eq :
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (ghfCasidaB (rfl : 1 + 1 = 2) ghfWitnessV) = 0 := by
  ext i j; fin_cases i; fin_cases j
  have h00 : blockSumEquiv (rfl : 1 + 1 = 2) (Sum.inl (0 : Fin 1)) = 0 := rfl
  have h01 : blockSumEquiv (rfl : 1 + 1 = 2) (Sum.inr (0 : Fin 1)) = 1 := rfl
  have hp : ∀ x : Fin (1 * 1), finProdFinEquiv.symm x = (0, 0) := fun _ ↦ Subsingleton.elim _ _
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, ghfCasidaB_apply, Matrix.zero_apply]
  rw [hp, h00, h01]; simp [ghfWitnessV, witnessVal]

theorem ghfWitness_casida_posDef :
    let Ar := Matrix.reindex finProdFinEquiv finProdFinEquiv
      (ghfCasidaA (rfl : 1 + 1 = 2) ghfWitnessEps ghfWitnessV)
    let Br := Matrix.reindex finProdFinEquiv finProdFinEquiv
      (ghfCasidaB (rfl : 1 + 1 = 2) ghfWitnessV)
    (Ar + Br).PosDef ∧ (Ar - Br).PosDef := by
  intro Ar Br
  rw [show Ar = 1 from witness_casidaA_eq, show Br = 0 from witness_casidaB_eq, add_zero, sub_zero]
  exact ⟨Matrix.PosDef.one, Matrix.PosDef.one⟩

theorem ghfWitness_symplecticEigenvalues :
    let hdim : 1 + 1 = 2 := rfl
    let Hmat := ghfHessianBlockMatrix hdim ghfWitnessH ghfWitnessH_isHermitian ghfWitnessV
    ∃ hHmat : Hmat.PosDef, hHmat.symplecticEigenvalues 0 = 1 := by
  intro hdim Hmat
  have hPos := ghfWitness_casida_posDef
  obtain ⟨hHmat, _⟩ := ghf_lr_symplecticEigenvalues hdim ghfWitnessH ghfWitnessH_isHermitian
    ghfWitnessV ghfWitnessEps ghfWitness_aufbau hPos.1 hPos.2
  refine ⟨hHmat, ?_⟩
  have hmat1 : Hmat = 1 := by
    dsimp [Hmat]
    rw [ghfHessianBlockMatrix_eq_fromBlocks hdim ghfWitnessH ghfWitnessH_isHermitian ghfWitnessV
      ghfWitnessEps ghfWitness_aufbau, witness_casidaA_eq, witness_casidaB_eq, add_zero, sub_zero,
      Matrix.fromBlocks_one]
  have hcongr : hHmat.symplecticEigenvalues = Matrix.PosDef.one.symplecticEigenvalues :=
    Matrix.PosDef.symplecticEigenvalues_congr hmat1 hHmat Matrix.PosDef.one
  rw [hcongr, Matrix.PosDef.symplecticEigenvalues_one]

end NonVacuity

end Papers.arxiv_2506_16420
