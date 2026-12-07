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
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2506_16420.RHFFrame
public import Papers.arxiv_2506_16420.RestrictedFCI
public import Papers.arxiv_2506_16420.SymplecticSimplePerturbation
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fintype.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear-Response RHF (LR-RHF) vs. R-FCI and CP-RHF (Section 4.2)

Formalizes linear-response restricted Hartree–Fock (`LR-RHF`) on the diagonal Kähler
submanifold under Assumption `(H)` (`LR_Kahler_v2.tex` Section 4.2, line 809) under standard Lean
axioms: block-diagonalization of the RHF Riemannian Hessian into `rhfCasidaPlus` and
`rhfCasidaMinus`, symplectic perturbation of excitation branches, and an explicit `N_p = 1, N_b = 2`
separating witness showing `R-FCI = CP-RHF \ne LR-RHF` at both `0`-th and `1`-st order.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 4.2
  (line 809).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

/-! ### 1. RHF Casida Blocks and Block-Diagonal Hessian Decomposition -/

section LRRestrictedHF

/-- Canonical `A_+^{\mathrm{RHF}}(\eta)` Casida block matrix in the analytic RHF ground-state
MO frame `(Φ(η), ε(η))` (`A_+ = E + η(M_+ + N)`). -/
def rhfCasidaPlus {Np m Nb : ℕ} (hdim : Np + m = Nb) (ε : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) : Matrix (Fin (Np * m)) (Fin (Np * m)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv <| Matrix.of fun p q : Fin Np × Fin m ↦
    let i' := blockSumEquiv hdim (Sum.inl p.1)
    let a' := blockSumEquiv hdim (Sum.inr p.2)
    let j' := blockSumEquiv hdim (Sum.inl q.1)
    let b' := blockSumEquiv hdim (Sum.inr q.2)
    (if p = q then ε a' - ε i' else 0) +
      η * (V.antisym a' i' j' b' + V.antisym a' i' b' j' + 2 * V a' i' j' b')

theorem rhfCasidaPlus_def {Np m Nb : ℕ} (hdim : Np + m = Nb) (ε : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) :
    rhfCasidaPlus hdim ε V η =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.of fun p q : Fin Np × Fin m ↦
        let i' := blockSumEquiv hdim (Sum.inl p.1)
        let a' := blockSumEquiv hdim (Sum.inr p.2)
        let j' := blockSumEquiv hdim (Sum.inl q.1)
        let b' := blockSumEquiv hdim (Sum.inr q.2)
        (if p = q then ε a' - ε i' else 0) +
          η * (V.antisym a' i' j' b' + V.antisym a' i' b' j' + 2 * V a' i' j' b')) := by rfl

/-- Canonical `A_-^{\mathrm{RHF}}(\eta)` Casida block matrix in the analytic RHF ground-state
MO frame `(Φ(η), ε(η))` (`A_- = E + η M_-`). -/
def rhfCasidaMinus {Np m Nb : ℕ} (hdim : Np + m = Nb) (ε : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) : Matrix (Fin (Np * m)) (Fin (Np * m)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv <| Matrix.of fun p q : Fin Np × Fin m ↦
    let i' := blockSumEquiv hdim (Sum.inl p.1)
    let a' := blockSumEquiv hdim (Sum.inr p.2)
    let j' := blockSumEquiv hdim (Sum.inl q.1)
    let b' := blockSumEquiv hdim (Sum.inr q.2)
    (if p = q then ε a' - ε i' else 0) +
      η * (V.antisym a' i' j' b' - V.antisym a' i' b' j')

theorem rhfCasidaMinus_def {Np m Nb : ℕ} (hdim : Np + m = Nb) (ε : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) :
    rhfCasidaMinus hdim ε V η =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.of fun p q : Fin Np × Fin m ↦
        let i' := blockSumEquiv hdim (Sum.inl p.1)
        let a' := blockSumEquiv hdim (Sum.inr p.2)
        let j' := blockSumEquiv hdim (Sum.inl q.1)
        let b' := blockSumEquiv hdim (Sum.inr q.2)
        (if p = q then ε a' - ε i' else 0) +
          η * (V.antisym a' i' j' b' - V.antisym a' i' b' j')) := by rfl

private theorem rhfCasidaPlus_transpose {Np m Nb : ℕ} (hdim : Np + m = Nb) (ε : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) :
    (rhfCasidaPlus hdim ε V η)ᵀ = rhfCasidaPlus hdim ε V η := by
  ext k l
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective l
  simp only [Matrix.transpose_apply, rhfCasidaPlus_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.of_apply]
  congr 1
  · by_cases hij : (i, a) = (j, b)
    · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩; simp
    · simp [hij, Ne.symm hij]
  · congr 1
    let i' := blockSumEquiv hdim (Sum.inl i); let a' := blockSumEquiv hdim (Sum.inr a)
    let j' := blockSumEquiv hdim (Sum.inl j); let b' := blockSumEquiv hdim (Sum.inr b)
    change V.antisym b' j' i' a' + V.antisym b' j' a' i' + 2 * V b' j' i' a' =
      V.antisym a' i' j' b' + V.antisym a' i' b' j' + 2 * V a' i' j' b'
    rw [V.antisym_swap_pair i' a' b' j', V.antisym_swap_both a' i' j' b',
      V.antisym_swap_pair a' i' b' j', V.symm_pair b' j' i' a', V.symm_left i' a' b' j',
      V.symm_right a' i' b' j']

private theorem rhfCasidaMinus_transpose {Np m Nb : ℕ} (hdim : Np + m = Nb) (ε : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) :
    (rhfCasidaMinus hdim ε V η)ᵀ = rhfCasidaMinus hdim ε V η := by
  ext k l
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective l
  simp only [Matrix.transpose_apply, rhfCasidaMinus_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.of_apply]
  congr 1
  · by_cases hij : (i, a) = (j, b)
    · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩; simp
    · simp [hij, Ne.symm hij]
  · congr 1
    let i' := blockSumEquiv hdim (Sum.inl i); let a' := blockSumEquiv hdim (Sum.inr a)
    let j' := blockSumEquiv hdim (Sum.inl j); let b' := blockSumEquiv hdim (Sum.inr b)
    change V.antisym b' j' i' a' - V.antisym b' j' a' i' =
      V.antisym a' i' j' b' - V.antisym a' i' b' j'
    rw [V.antisym_swap_pair i' a' b' j', V.antisym_swap_both a' i' j' b',
      V.antisym_swap_pair a' i' b' j']

theorem grassmannMetric_rhfHessian_eq_fromBlocks {Np m Nb : ℕ} (hdim : Np + m = Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) (ε : Fin Nb → ℝ)
    (γ : GrassmannProjector Np Nb)
    (hγ : γ.1 = (orthogonalToUnitary Φ).1 * (ghfAufbauProjector hdim).1 *
      star (orthogonalToUnitary Φ).1)
    (hFock : rhfFockMatrix h V η γ.1 = (orthogonalToUnitary Φ).1 *
      Matrix.diagonal (fun p ↦ (ε p : ℂ)) * star (orthogonalToUnitary Φ).1) :
    let U := orthogonalToUnitary Φ
    let B : Fin (Np * m) ⊕ Fin (Np * m) → grassmannTangentSpace γ :=
      fun idx ↦ tangentConjEquiv U hγ (ghfDarbouxVectors hdim idx)
    Matrix.of (fun p q ↦ grassmannMetric γ (B p) (rhfHessian h hh V η γ (B q))) =
      Matrix.fromBlocks (rhfCasidaPlus hdim ε (V.transform Φ.1) η) 0 0
        (rhfCasidaMinus hdim ε (V.transform Φ.1) η) := by
  intro U B
  let r : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hrr : r * r = (2⁻¹ : ℂ) := by
    dsimp [r]
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
    push_cast; norm_num
  have hsr : star r = r := by simp [r]
  have hrr_re : (star r * r).re = 1 / 2 := by rw [hsr, hrr]; norm_num
  have hrr'_re : (r * r).re = 1 / 2 := by rw [hrr]; norm_num
  have hr_re : r.re = 1 / Real.sqrt 2 := Complex.ofReal_re _
  have hir_re : ((-Complex.I) * r).re = 0 := by dsimp [r]; simp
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
    rw [hstar_neg_Ir, show Complex.I * r * (-Complex.I * r) = -(Complex.I * Complex.I) * (r * r)
      by ring, Complex.I_mul_I, neg_neg, one_mul, hrr]; norm_num
  have h2ii' : 2 * (((-Complex.I) * r) * ((-Complex.I) * r)).re = -1 := by
    rw [show (-Complex.I * r) * (-Complex.I * r) = Complex.I * Complex.I * (r * r) by ring,
      Complex.I_mul_I, hrr]; norm_num
  have hquad : ∀ c₁ c₂ : ℂ, ∀ i j : Fin Np, ∀ a b : Fin m,
      let Q₁₀ := grassmannTangentBlockEquiv hdim 1 (ghfAufbauProjector_eq_one_conj_one hdim)
        (c₁ • Matrix.single i a 1)
      let Q₂₀ := grassmannTangentBlockEquiv hdim 1 (ghfAufbauProjector_eq_one_conj_one hdim)
        (c₂ • Matrix.single j b 1)
      grassmannMetric γ (tangentConjEquiv U hγ Q₁₀)
          (rhfHessian h hh V η γ (tangentConjEquiv U hγ Q₂₀)) =
        let i' := blockSumEquiv hdim (Sum.inl i); let a' := blockSumEquiv hdim (Sum.inr a)
        let j' := blockSumEquiv hdim (Sum.inl j); let b' := blockSumEquiv hdim (Sum.inr b)
        ((ε a' - ε i') * (if i = j ∧ a = b then 1 else 0) +
          η * (V.transform Φ.1).antisym a' i' j' b') * (2 * (star c₁ * c₂).re) +
        η * (V.transform Φ.1).antisym a' i' b' j' * (2 * (c₁ * c₂).re) +
        η * (4 * (V.transform Φ.1) a' i' j' b' * c₁.re * c₂.re) := by
    intro c₁ c₂ i j a b Q₁₀ Q₂₀
    rw [grassmannMetric_eq_trace, coe_tangentConjEquiv, coe_rhfHessian, coe_tangentConjEquiv]
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    have horth := grassmannProj_orthogonal γ
      (η • ((2 : ℝ) • coulombMatrix V (U.1 * Q₂₀.1 * star U.1) -
        exchangeMatrix V (U.1 * Q₂₀.1 * star U.1)))
      (tangentConjEquiv U hγ Q₁₀)
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, sub_eq_zero, Matrix.trace_mul_comm _ _,
      Matrix.trace_mul_comm (grassmannProj γ _) _, coe_tangentConjEquiv] at horth
    rw [← horth]
    have hsplit : (2 : ℝ) • coulombMatrix V (U.1 * Q₂₀.1 * star U.1) -
        exchangeMatrix V (U.1 * Q₂₀.1 * star U.1) =
        coulombMatrix V (U.1 * Q₂₀.1 * star U.1) +
        ghfTwoBodyMatrix V (U.1 * Q₂₀.1 * star U.1) := by
      rw [two_smul, ghfTwoBodyMatrix_def]; abel
    have hU2 : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
    have hU1 : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.1 U.2
    have htr_conj : ∀ M : Matrix (Fin Nb) (Fin Nb) ℂ,
        ((U.1 * Q₁₀.1 * star U.1) * M).trace = (Q₁₀.1 * (U.1ᴴ * M * U.1)).trace := fun M ↦ by
      calc ((U.1 * Q₁₀.1 * star U.1) * M).trace
          = (U.1 * Q₁₀.1 * (star U.1 * M)).trace := by simp only [Matrix.mul_assoc]
        _ = ((star U.1 * M) * (U.1 * Q₁₀.1)).trace := Matrix.trace_mul_comm _ _
        _ = ((star U.1 * M * U.1) * Q₁₀.1).trace := by simp only [Matrix.mul_assoc]
        _ = (Q₁₀.1 * (U.1ᴴ * M * U.1)).trace := by
            rw [Matrix.trace_mul_comm, Matrix.star_eq_conjTranspose]
    rw [hsplit, smul_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re, htr_conj, htr_conj,
      htr_conj]
    have hc1 : U.1ᴴ * commutator γ.1 (commutator (U.1 * Q₂₀.1 * star U.1)
        (rhfFockMatrix h V η γ.1)) * U.1 =
        commutator (ghfAufbauProjector hdim).1
          (commutator Q₂₀.1 (Matrix.diagonal fun p ↦ (ε p : ℂ))) := by
      have hUconj_mul : ∀ A B : Matrix (Fin Nb) (Fin Nb) ℂ,
          (U.1 * A * star U.1) * (U.1 * B * star U.1) = U.1 * (A * B) * star U.1 := fun A B ↦ by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (star U.1) U.1, hU2, Matrix.one_mul]
      have hcomm_conj : ∀ A B : Matrix (Fin Nb) (Fin Nb) ℂ,
          commutator (U.1 * A * star U.1) (U.1 * B * star U.1) =
            U.1 * commutator A B * star U.1 := fun A B ↦ by
        simp only [commutator_def, hUconj_mul, Matrix.mul_sub, Matrix.sub_mul]
      rw [hFock, hγ, hcomm_conj, hcomm_conj, unitary_conjTranspose_mul_conj]
    have hc2 : U.1ᴴ * (η • ghfTwoBodyMatrix V (U.1 * Q₂₀.1 * star U.1)) * U.1 =
        η • ghfTwoBodyMatrix (V.transform Φ.1) Q₂₀.1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ghfTwoBodyMatrix_def, ghfTwoBodyMatrix_def,
        Matrix.mul_sub, Matrix.sub_mul, coulombMatrix_conj_orthogonal Φ V,
        exchangeMatrix_conj_orthogonal Φ V, unitary_conjTranspose_mul_conj U Q₂₀.1]
    have hc3 : U.1ᴴ * (η • coulombMatrix V (U.1 * Q₂₀.1 * star U.1)) * U.1 =
        η • coulombMatrix (V.transform Φ.1) Q₂₀.1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, coulombMatrix_conj_orthogonal Φ V,
        unitary_conjTranspose_mul_conj U Q₂₀.1]
    have hQ₁₀ : Q₁₀.1 = blockMatrix hdim 0 (c₁ • Matrix.single i a 1)
        (star c₁ • Matrix.single a i 1) 0 := by
      dsimp [Q₁₀]; simp
    have hQ₂₀ : Q₂₀.1 = blockMatrix hdim 0 (c₂ • Matrix.single j b 1)
        (star c₂ • Matrix.single b j 1) 0 := by
      dsimp [Q₂₀]; simp
    rw [hc1, hc2, hc3, hQ₁₀, hQ₂₀, trace_commutator_diagonal_single hdim ε c₁ c₂ i j a b]
    rw [single_block_eq_single_global_add hdim c₁ i a,
      single_block_eq_single_global_add hdim c₂ j b, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, Complex.real_smul, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, trace_ghfTwoBody_single_mul_single,
      trace_coulomb_single_mul_single]
    ring
  have hr_eq : r = (1 / Real.sqrt 2 : ℂ) := by dsimp [r]; push_cast; rfl
  have hJ_eq : ∀ p : Fin Np × Fin m,
      -grassmannJ (ghfAufbauProjector hdim) (ghfBasisU hdim p) =
        grassmannTangentBlockEquiv hdim 1 (ghfAufbauProjector_eq_one_conj_one hdim)
          (((-Complex.I) * r) • Matrix.single p.1 p.2 1) := fun p ↦ by
    rw [ghfBasisU_eq_tangentBlockEquiv, grassmannJ_block, ← map_neg, ← neg_smul, smul_smul,
      ← hr_eq]
  have hU_eq : ∀ p : Fin Np × Fin m, ghfBasisU hdim p =
      grassmannTangentBlockEquiv hdim 1 (ghfAufbauProjector_eq_one_conj_one hdim)
        (r • Matrix.single p.1 p.2 1) := fun p ↦ by
    rw [ghfBasisU_eq_tangentBlockEquiv hdim p, ← hr_eq]
  have hhalf : 4 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 2 := by
    rw [mul_assoc, div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]; norm_num
  ext p q
  rcases p with k | k <;> rcases q with l | l <;>
  · obtain ⟨⟨i, a⟩, hk⟩ := finProdFinEquiv.surjective k
    obtain ⟨⟨j, b⟩, hl⟩ := finProdFinEquiv.surjective l
    subst hk; subst hl
    simp only [Matrix.of_apply, B, ghfDarbouxVectors_inl, ghfDarbouxVectors_inr,
      finProdFinEquiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, rhfCasidaPlus_def, rhfCasidaMinus_def,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply]
    first
    | (rw [hU_eq, hU_eq, hquad]
       simp only [hrr_re, hrr'_re, hr_re]
       rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num]
       rw [show 4 * (V.transform Φ.1) _ _ _ _ * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) =
           2 * (V.transform Φ.1) _ _ _ _ by linear_combination (V.transform Φ.1) _ _ _ _ * hhalf]
       by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab] <;> ring)
    | (rw [hU_eq, hJ_eq, hquad]; simp only [h2ri, h2ri', hir_re]; ring)
    | (rw [hJ_eq, hU_eq, hquad]; simp only [h2ir, h2ir', hir_re]; ring)
    | (rw [hJ_eq, hJ_eq, hquad]; simp only [h2ii, h2ii', hir_re]
       by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab] <;> ring)

/-- Linear-response RHF (`LR-RHF`) on the diagonal Kähler submanifold: along the analytic RHF
ground-state frame `(Φ(η), ε(η))`, the RHF Hessian matrix in the canonical Darboux basis
decomposes as `fromBlocks (rhfCasidaPlus ...) 0 0 (rhfCasidaMinus ...)`, and its symplectic
eigenvalues give the first-order singlet-type single-excitation energies
`\omega^{LR-RHF}_{ia}(η) = (ε₀ a - ε₀ i) + η (ε_a^{(1)} - ε_i^{(1)} + (ai||ia) + (ai|ia)) + O(η²)`.
-/
theorem lrRHF_excitation_branches_general {Np m Nb : ℕ} (hdim : Np + m = Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (Φ₀ : Matrix.orthogonalGroup (Fin Nb) ℝ) {ε₀ : Fin Nb → ℝ}
    (hH : HasNonDegenerateOrbitalSums Np Nb ε₀)
    (hdiag : (orthogonalToUnitary Φ₀).1ᴴ * h * (orthogonalToUnitary Φ₀).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) :
    let hh := isHermitian_of_orthogonalToUnitary_diag hdiag
    let V' := V.transform Φ₀.1
    let ω₀ : Fin (Np * m) → ℝ := fun idx ↦
      let p := finProdFinEquiv.symm idx
      ε₀ (blockSumEquiv hdim (Sum.inr p.2)) - ε₀ (blockSumEquiv hdim (Sum.inl p.1))
    let σ := Tuple.sort ω₀
    ∃ δ > 0, ∃ (γ : ℝ → GrassmannProjector Np Nb) (ε : ℝ → Fin Nb → ℝ)
      (Φ : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ)
      (freq : ℝ → Fin (Np * m) → ℝ),
      AnalyticOnNhd ℝ (fun η ↦ (γ η).1) (Metric.ball 0 δ) ∧
      AnalyticOnNhd ℝ ε (Metric.ball 0 δ) ∧
      AnalyticOnNhd ℝ Φ (Metric.ball 0 δ) ∧
      ε 0 = ε₀ ∧ Φ 0 = Φ₀.1 ∧
      (γ 0).1 = (orthogonalToUnitary Φ₀).1 * (ghfAufbauProjector hdim).1 *
        star (orthogonalToUnitary Φ₀).1 ∧
      (∀ η ∈ Metric.ball 0 δ, ∃ hΦ : Φ η ∈ Matrix.orthogonalGroup (Fin Nb) ℝ,
        ∃ hγ : (γ η).1 = (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 *
            (ghfAufbauProjector hdim).1 * star (orthogonalToUnitary ⟨Φ η, hΦ⟩).1,
        let B : Fin (Np * m) ⊕ Fin (Np * m) → grassmannTangentSpace (γ η) :=
          fun idx ↦ tangentConjEquiv (orthogonalToUnitary ⟨Φ η, hΦ⟩) hγ
            (ghfDarbouxVectors hdim idx)
        StrictMono (ε η) ∧
        matConj (γ η).1 = (γ η).1 ∧
        rhfFockMatrix h V η (γ η).1 = (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 *
          Matrix.diagonal (fun p ↦ (ε η p : ℂ)) * star (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 ∧
        commutator (rhfFockMatrix h V η (γ η).1) (γ η).1 = 0 ∧
        Orthonormal ℝ B ∧ Submodule.span ℝ (Set.range B) = ⊤ ∧
        Matrix.of (fun p q ↦ grassmannMetric (γ η) (B p) (rhfHessian h hh V η (γ η) (B q))) =
          Matrix.fromBlocks (rhfCasidaPlus hdim (ε η) (V.transform (Φ η)) η) 0 0
            (rhfCasidaMinus hdim (ε η) (V.transform (Φ η)) η)) ∧
      (∀ᶠ η in 𝓝 (0 : ℝ),
        (Matrix.fromBlocks (rhfCasidaPlus hdim (ε η) (V.transform (Φ η)) η) 0 0
          (rhfCasidaMinus hdim (ε η) (V.transform (Φ η)) η)).PosDef) ∧
      (∀ᶠ η in 𝓝 (0 : ℝ),
        ∀ hM : (Matrix.fromBlocks (rhfCasidaPlus hdim (ε η) (V.transform (Φ η)) η) 0 0
          (rhfCasidaMinus hdim (ε η) (V.transform (Φ η)) η)).PosDef,
          freq η = hM.symplecticEigenvalues) ∧
      (∀ p : Fin Np × Fin m,
        let i' := blockSumEquiv hdim (Sum.inl p.1)
        let a' := blockSumEquiv hdim (Sum.inr p.2)
        let idx := finProdFinEquiv p
        freq 0 (σ.symm idx) = ε₀ a' - ε₀ i' ∧
        HasDerivAt (fun η ↦ freq η (σ.symm idx))
          ((∑ j ∈ occBelow Np Nb, (V'.antisym a' a' j j + V' a' a' j j)) -
            (∑ j ∈ occBelow Np Nb, (V'.antisym i' i' j j + V' i' i' j j)) +
            V'.antisym a' i' i' a' + V' a' i' i' a') 0) := by
  intro hh V' ω₀ σ
  obtain ⟨δ, hδ, γ, ε, Φ, hγ_ana, hε_ana, hΦ_ana, hε0, hΦ0, hprops, hε_deriv⟩ :=
    rhf_ground_analytic_mo_frame hdim h V Φ₀ hH hdiag
  let Ap : ℝ → Matrix (Fin (Np * m)) (Fin (Np * m)) ℝ :=
    fun η ↦ rhfCasidaPlus hdim (ε η) (V.transform (Φ η)) η
  let Am : ℝ → Matrix (Fin (Np * m)) (Fin (Np * m)) ℝ :=
    fun η ↦ rhfCasidaMinus hdim (ε η) (V.transform (Φ η)) η
  have hω₀_pos : ∀ idx, 0 < ω₀ idx := fun idx ↦ by
    dsimp only [ω₀]
    let p := finProdFinEquiv.symm idx
    exact hH.single_gap_pos (by change p.1.1 < Np; exact p.1.2)
      (by change Np ≤ Np + p.2.1; omega)
  have hω₀_inj : Function.Injective ω₀ := fun idx₁ idx₂ heq ↦ by
    dsimp only [ω₀] at heq
    let p₁ := finProdFinEquiv.symm idx₁
    let p₂ := finProdFinEquiv.symm idx₂
    have hgap := hH.single_gap_injective (Nat.le_of_add_right_le hdim.le)
      (by change p₁.1.1 < Np; exact p₁.1.2) (by change Np ≤ Np + p₁.2.1; omega)
      (by change p₂.1.1 < Np; exact p₂.1.2) (by change Np ≤ Np + p₂.2.1; omega) heq
    exact finProdFinEquiv.symm.injective (Prod.ext
      (Sum.inl.inj ((blockSumEquiv hdim).injective hgap.1))
      (Sum.inr.inj ((blockSumEquiv hdim).injective hgap.2)))
  have hε0_ana : AnalyticAt ℝ ε 0 := hε_ana 0 (Metric.mem_ball_self hδ)
  have hΦ0_ana : AnalyticAt ℝ Φ 0 := hΦ_ana 0 (Metric.mem_ball_self hδ)
  have hAp_ana : AnalyticAt ℝ Ap 0 := by
    refine analyticAt_matrix_iff.mpr fun k l ↦ ?_
    let p := finProdFinEquiv.symm k; let q := finProdFinEquiv.symm l
    let i' := blockSumEquiv hdim (Sum.inl p.1); let a' := blockSumEquiv hdim (Sum.inr p.2)
    let j' := blockSumEquiv hdim (Sum.inl q.1); let b' := blockSumEquiv hdim (Sum.inr q.2)
    simp only [Ap, rhfCasidaPlus_def, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    have h1 : AnalyticAt ℝ (fun η ↦ ε η a' - ε η i') 0 :=
      (analyticAt_pi_iff.mp hε0_ana a').sub (analyticAt_pi_iff.mp hε0_ana i')
    have hV : ∀ x y z w, AnalyticAt ℝ (fun η ↦ V.transform (Φ η) x y z w) 0 :=
      analyticAt_V_transform V hΦ0_ana
    have h2 : AnalyticAt ℝ (fun η ↦ η * ((V.transform (Φ η)).antisym a' i' j' b' +
        (V.transform (Φ η)).antisym a' i' b' j' + 2 * V.transform (Φ η) a' i' j' b')) 0 := by
      simp only [TwoElectronIntegrals.antisym_apply]
      exact analyticAt_id.mul ((((hV a' i' j' b').sub (hV a' b' j' i')).add
        ((hV a' i' b' j').sub (hV a' j' b' i'))).add
        ((analyticAt_const (v := (2 : ℝ))).mul (hV a' i' j' b')))
    split_ifs with hpq
    · exact h1.add h2
    · exact analyticAt_const.add h2
  have hAm_ana : AnalyticAt ℝ Am 0 := by
    refine analyticAt_matrix_iff.mpr fun k l ↦ ?_
    let p := finProdFinEquiv.symm k; let q := finProdFinEquiv.symm l
    let i' := blockSumEquiv hdim (Sum.inl p.1); let a' := blockSumEquiv hdim (Sum.inr p.2)
    let j' := blockSumEquiv hdim (Sum.inl q.1); let b' := blockSumEquiv hdim (Sum.inr q.2)
    simp only [Am, rhfCasidaMinus_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply]
    have h1 : AnalyticAt ℝ (fun η ↦ ε η a' - ε η i') 0 :=
      (analyticAt_pi_iff.mp hε0_ana a').sub (analyticAt_pi_iff.mp hε0_ana i')
    have hV : ∀ x y z w, AnalyticAt ℝ (fun η ↦ V.transform (Φ η) x y z w) 0 :=
      analyticAt_V_transform V hΦ0_ana
    have h2 : AnalyticAt ℝ (fun η ↦ η * ((V.transform (Φ η)).antisym a' i' j' b' -
        (V.transform (Φ η)).antisym a' i' b' j')) 0 := by
      simp only [TwoElectronIntegrals.antisym_apply]
      exact analyticAt_id.mul (((hV a' i' j' b').sub (hV a' b' j' i')).sub
        ((hV a' i' b' j').sub (hV a' j' b' i')))
    split_ifs with hpq
    · exact h1.add h2
    · exact analyticAt_const.add h2
  have hAp0 : Ap 0 = Matrix.diagonal ω₀ := by
    ext k l
    simp only [Ap, rhfCasidaPlus_def, ω₀, hε0, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply, zero_mul, add_zero, Matrix.diagonal_apply,
      finProdFinEquiv.symm.injective.eq_iff]
  have hAm0 : Am 0 = Matrix.diagonal ω₀ := by
    ext k l
    simp only [Am, rhfCasidaMinus_def, ω₀, hε0, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply, zero_mul, add_zero, Matrix.diagonal_apply,
      finProdFinEquiv.symm.injective.eq_iff]
  obtain ⟨freq, hfreq_eq, hpos_ev, hfreq_deriv⟩ :=
    symplecticEigenvalues_nondegenerate_hasDerivAt ω₀ hω₀_pos hω₀_inj Ap Am hAp_ana hAm_ana
      (.of_forall fun η ↦ rhfCasidaPlus_transpose _ _ _ _)
      (.of_forall fun η ↦ rhfCasidaMinus_transpose _ _ _ _) hAp0 hAm0
  have hγ0 : (γ 0).1 = (orthogonalToUnitary Φ₀).1 * (ghfAufbauProjector hdim).1 *
      star (orthogonalToUnitary Φ₀).1 := by
    have hγ0' := (hprops 0 (Metric.mem_ball_self hδ)).2.2.2.1
    have hstar0 : star (orthogonalToUnitary Φ₀).1 = Φ₀.1ᵀ.map Complex.ofReal := by
      ext r s; simp [coe_orthogonalToUnitary, Matrix.star_apply, Complex.conj_ofReal]
    rw [hstar0, coe_orthogonalToUnitary, coe_ghfAufbauProjector, ← hΦ0]
    exact hγ0'
  refine ⟨δ, hδ, γ, ε, Φ, freq, hγ_ana, hε_ana, hΦ_ana, hε0, hΦ0, hγ0,
    fun η hη ↦ ?_, hpos_ev, hfreq_eq, fun p ↦ ?_⟩
  · obtain ⟨hPo, hEm, hrc, hγeq, hFock, hcr, _, _⟩ := hprops η hη
    have hΦ_mem : Φ η ∈ Matrix.orthogonalGroup (Fin Nb) ℝ :=
      (Matrix.mem_orthogonalGroup_iff (Fin Nb) ℝ).mpr hPo
    let Φg : Matrix.orthogonalGroup (Fin Nb) ℝ := ⟨Φ η, hΦ_mem⟩
    have hstar : (orthogonalToUnitary Φg).1 = (Φ η).map Complex.ofReal ∧
        star (orthogonalToUnitary Φg).1 = (Φ η)ᵀ.map Complex.ofReal := by
      refine ⟨coe_orthogonalToUnitary Φg, ?_⟩
      ext r s; simp [Φg, coe_orthogonalToUnitary, Matrix.star_apply, Complex.conj_ofReal]
    have hγ' : (γ η).1 = (orthogonalToUnitary Φg).1 * (ghfAufbauProjector hdim).1 *
        star (orthogonalToUnitary Φg).1 := by
      rw [hstar.2, hstar.1, coe_ghfAufbauProjector]; exact hγeq
    have hFock' : rhfFockMatrix h V η (γ η).1 = (orthogonalToUnitary Φg).1 *
        Matrix.diagonal (fun q ↦ (ε η q : ℂ)) * star (orthogonalToUnitary Φg).1 := by
      rw [hstar.2, hstar.1]; exact hFock
    let e := tangentConjEquiv (orthogonalToUnitary Φg) hγ'
    refine ⟨hΦ_mem, hγ', hEm, hrc, hFock', hcr, ?_, ?_,
      grassmannMetric_rhfHessian_eq_fromBlocks hdim h hh V η Φg (ε η) (γ η) hγ' hFock'⟩
    · rw [orthonormal_iff_ite]
      have ho := orthonormal_iff_ite.mp (orthonormal_ghfDarbouxVectors hdim)
      intro x y
      simpa only [inner_grassmannTangentSpace_eq, grassmannMetric_tangentConjEquiv] using ho x y
    · have hrng : Set.range (fun idx ↦ e (ghfDarbouxVectors hdim idx)) =
          (e : _ →ₗ[ℝ] _) '' Set.range (ghfDarbouxVectors hdim) := by
        ext y; simp only [Set.mem_image, Set.mem_range]
        exact ⟨fun ⟨idx, h⟩ ↦ ⟨_, ⟨idx, rfl⟩, h⟩, fun ⟨_, ⟨idx, rfl⟩, h⟩ ↦ ⟨idx, h⟩⟩
      rw [hrng, ← Submodule.map_span, span_ghfDarbouxVectors, Submodule.map_top, LinearEquiv.range]
  · obtain ⟨h0, hdrv⟩ := hfreq_deriv (finProdFinEquiv p)
    have hp' : finProdFinEquiv.symm (finProdFinEquiv p) = p := finProdFinEquiv.symm_apply_apply p
    let i' := blockSumEquiv hdim (Sum.inl p.1)
    let a' := blockSumEquiv hdim (Sum.inr p.2)
    have hdAp : HasDerivAt (fun η ↦ Ap η (finProdFinEquiv p) (finProdFinEquiv p))
        ((∑ j ∈ occBelow Np Nb, (V'.antisym a' a' j j + V' a' a' j j)) -
          (∑ j ∈ occBelow Np Nb, (V'.antisym i' i' j j + V' i' i' j j)) +
          V'.antisym a' i' i' a' + V'.antisym a' i' a' i' + 2 * V' a' i' i' a') 0 := by
      have heq : (fun η ↦ Ap η (finProdFinEquiv p) (finProdFinEquiv p)) = fun η ↦
          (ε η a' - ε η i') + η * ((V.transform (Φ η)).antisym a' i' i' a' +
            (V.transform (Φ η)).antisym a' i' a' i' + 2 * (V.transform (Φ η)) a' i' i' a') := by
        ext η; simp [Ap, rhfCasidaPlus_def, hp', a', i']
      rw [heq]
      have hdε := (hε_deriv a').fun_sub (hε_deriv i')
      have hdV : HasDerivAt (fun η ↦ η * ((V.transform (Φ η)).antisym a' i' i' a' +
            (V.transform (Φ η)).antisym a' i' a' i' + 2 * (V.transform (Φ η)) a' i' i' a'))
          (V'.antisym a' i' i' a' + V'.antisym a' i' a' i' + 2 * V' a' i' i' a') 0 := by
        have hV : ∀ x y z w, AnalyticAt ℝ (fun η ↦ V.transform (Φ η) x y z w) 0 :=
          analyticAt_V_transform V hΦ0_ana
        have hana : AnalyticAt ℝ (fun η ↦ (V.transform (Φ η)).antisym a' i' i' a' +
            (V.transform (Φ η)).antisym a' i' a' i' + 2 * V.transform (Φ η) a' i' i' a') 0 := by
          simp only [TwoElectronIntegrals.antisym_apply]
          exact (((hV a' i' i' a').sub (hV a' a' i' i')).add
            ((hV a' i' a' i').sub (hV a' i' a' i'))).add
            ((analyticAt_const (v := (2 : ℝ))).mul (hV a' i' i' a'))
        have hmul := (hasDerivAt_id (0 : ℝ)).fun_mul hana.differentiableAt.hasDerivAt
        simpa [hΦ0, V', TwoElectronIntegrals.antisym_apply] using hmul
      exact (hdε.fun_add hdV).congr_deriv (by dsimp only [V']; ring)
    have hdAm : HasDerivAt (fun η ↦ Am η (finProdFinEquiv p) (finProdFinEquiv p))
        ((∑ j ∈ occBelow Np Nb, (V'.antisym a' a' j j + V' a' a' j j)) -
          (∑ j ∈ occBelow Np Nb, (V'.antisym i' i' j j + V' i' i' j j)) +
          V'.antisym a' i' i' a' - V'.antisym a' i' a' i') 0 := by
      have heq : (fun η ↦ Am η (finProdFinEquiv p) (finProdFinEquiv p)) = fun η ↦
          (ε η a' - ε η i') + η * ((V.transform (Φ η)).antisym a' i' i' a' -
            (V.transform (Φ η)).antisym a' i' a' i') := by
        ext η; simp [Am, rhfCasidaMinus_def, hp', a', i']
      rw [heq]
      have hdε := (hε_deriv a').fun_sub (hε_deriv i')
      have hdV : HasDerivAt (fun η ↦ η * ((V.transform (Φ η)).antisym a' i' i' a' -
            (V.transform (Φ η)).antisym a' i' a' i'))
          (V'.antisym a' i' i' a' - V'.antisym a' i' a' i') 0 := by
        have hV : ∀ x y z w, AnalyticAt ℝ (fun η ↦ V.transform (Φ η) x y z w) 0 :=
          analyticAt_V_transform V hΦ0_ana
        have hana : AnalyticAt ℝ (fun η ↦ (V.transform (Φ η)).antisym a' i' i' a' -
            (V.transform (Φ η)).antisym a' i' a' i') 0 := by
          simp only [TwoElectronIntegrals.antisym_apply]
          exact ((hV a' i' i' a').sub (hV a' a' i' i')).sub
            ((hV a' i' a' i').sub (hV a' i' a' i'))
        have hmul := (hasDerivAt_id (0 : ℝ)).fun_mul hana.differentiableAt.hasDerivAt
        simpa [hΦ0, V', TwoElectronIntegrals.antisym_apply] using hmul
      exact (hdε.fun_add hdV).congr_deriv (by dsimp only [V']; ring)
    have hderiv_val : (deriv Ap 0 (finProdFinEquiv p) (finProdFinEquiv p) +
          deriv Am 0 (finProdFinEquiv p) (finProdFinEquiv p)) / 2 =
        (∑ j ∈ occBelow Np Nb, (V'.antisym a' a' j j + V' a' a' j j)) -
          (∑ j ∈ occBelow Np Nb, (V'.antisym i' i' j j + V' i' i' j j)) +
          V'.antisym a' i' i' a' + V' a' i' i' a' := by
      have ha1 : deriv Ap 0 (finProdFinEquiv p) (finProdFinEquiv p) =
          deriv (fun η ↦ Ap η (finProdFinEquiv p) (finProdFinEquiv p)) 0 :=
        (hasDerivAt_matrix_iff.mp hAp_ana.differentiableAt.hasDerivAt _ _).deriv.symm
      have ha2 : deriv Am 0 (finProdFinEquiv p) (finProdFinEquiv p) =
          deriv (fun η ↦ Am η (finProdFinEquiv p) (finProdFinEquiv p)) 0 :=
        (hasDerivAt_matrix_iff.mp hAm_ana.differentiableAt.hasDerivAt _ _).deriv.symm
      rw [ha1, ha2, hdAp.deriv, hdAm.deriv]; ring
    rw [hderiv_val] at hdrv
    refine ⟨?_, hdrv⟩
    rw [h0]; dsimp only [ω₀]; rw [hp']

end LRRestrictedHF

/-! ### 2. Separating `Np = 1, Nb = 2` Witness: `R-FCI = CP-RHF ≠ LR-RHF` -/

section SeparatingWitness

/-- Concrete `N_p = 1, N_b = 2` witness demonstrating Section 4.2 line 809: `R-FCI` and
`CP-RHF` share excitation energy `2` and first-order shift `0`, while `LR-RHF` yields `1` at
order `0` (`1 \ne 2`) and `1` at order `1` (`1 \ne 0`). -/
theorem rhf_separating_witness :
    let h : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), (2 : ℂ)]
    let hh : h.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [h]
    let V := erratumIntegrals2
    let S₀ : SpinlessConfig 1 2 := ⟨occBelow 1 2, card_occBelow (by omega)⟩
    let S₁ : SpinlessConfig 1 2 := ⟨{(1 : Fin 2)}, by simp⟩
    ∃ (δ : ℝ) (E_rFCI : SpinlessConfig 1 2 → ℝ → ℝ)
      (Ψ_rFCI : SpinlessConfig 1 2 → ℝ → FermionFockSpace 2)
      (γ_rhf : SpinlessConfig 1 2 → ℝ → GrassmannProjector 1 2)
      (γ_gs : ℝ → GrassmannProjector 1 2) (ε_gs : ℝ → Fin 2 → ℝ)
      (Φ_gs : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (ω_lr : ℝ → Fin (1 * 1) → ℝ) (idx : Fin (1 * 1)),
      0 < δ ∧
      (∀ S, AnalyticOnNhd ℝ (E_rFCI S) (Metric.ball 0 δ) ∧
        Ψ_rFCI S 0 = rDet S ∧
        ∀ η ∈ Metric.ball 0 δ,
          Ψ_rFCI S η ∈ rFciSubspace 1 2 ∧
          fockInner (Ψ_rFCI S η) (Ψ_rFCI S η) = 1 ∧
          ∀ w ∈ rFciSubspace 1 2,
            fockInner w (fockGeneralHamiltonian h V η (Ψ_rFCI S η)) =
              (E_rFCI S η : ℂ) * fockInner w (Ψ_rFCI S η)) ∧
      (∀ S, AnalyticAt ℝ (fun η ↦ (γ_rhf S η).1) 0 ∧
        γ_rhf S 0 = subsetProjector S ∧
        ∀ η ∈ Metric.ball 0 δ,
          matConj (γ_rhf S η).1 = (γ_rhf S η).1 ∧
          commutator (rhfFockMatrix h V η (γ_rhf S η).1) (γ_rhf S η).1 = 0) ∧
      (AnalyticOnNhd ℝ (fun η ↦ (γ_gs η).1) (Metric.ball 0 δ) ∧
        AnalyticOnNhd ℝ ε_gs (Metric.ball 0 δ) ∧
        AnalyticOnNhd ℝ Φ_gs (Metric.ball 0 δ) ∧
        ε_gs 0 = ![1, 2] ∧ Φ_gs 0 = 1 ∧
        (γ_gs 0).1 = (ghfAufbauProjector (rfl : 1 + 1 = 2)).1) ∧
      (∀ η ∈ Metric.ball 0 δ, ∃ hΦ : Φ_gs η ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
        ∃ hγ : (γ_gs η).1 = (orthogonalToUnitary ⟨Φ_gs η, hΦ⟩).1 *
            (ghfAufbauProjector (rfl : 1 + 1 = 2)).1 *
            star (orthogonalToUnitary ⟨Φ_gs η, hΦ⟩).1,
        let B : Fin (1 * 1) ⊕ Fin (1 * 1) → grassmannTangentSpace (γ_gs η) :=
          fun k ↦ tangentConjEquiv (orthogonalToUnitary ⟨Φ_gs η, hΦ⟩) hγ
            (ghfDarbouxVectors (rfl : 1 + 1 = 2) k)
        StrictMono (ε_gs η) ∧
        matConj (γ_gs η).1 = (γ_gs η).1 ∧
        rhfFockMatrix h V η (γ_gs η).1 = (orthogonalToUnitary ⟨Φ_gs η, hΦ⟩).1 *
          Matrix.diagonal (fun p ↦ (ε_gs η p : ℂ)) *
          star (orthogonalToUnitary ⟨Φ_gs η, hΦ⟩).1 ∧
        commutator (rhfFockMatrix h V η (γ_gs η).1) (γ_gs η).1 = 0 ∧
        Orthonormal ℝ B ∧ Submodule.span ℝ (Set.range B) = ⊤ ∧
        Matrix.of (fun p q ↦
            grassmannMetric (γ_gs η) (B p) (rhfHessian h hh V η (γ_gs η) (B q))) =
          Matrix.fromBlocks
            (rhfCasidaPlus (rfl : 1 + 1 = 2) (ε_gs η) (V.transform (Φ_gs η)) η) 0 0
            (rhfCasidaMinus (rfl : 1 + 1 = 2) (ε_gs η) (V.transform (Φ_gs η)) η)) ∧
      (∀ᶠ η in 𝓝 (0 : ℝ),
        ∃ hM : (Matrix.fromBlocks
            (rhfCasidaPlus (rfl : 1 + 1 = 2) (ε_gs η) (V.transform (Φ_gs η)) η) 0 0
            (rhfCasidaMinus (rfl : 1 + 1 = 2) (ε_gs η) (V.transform (Φ_gs η)) η)).PosDef,
          ω_lr η = hM.symplecticEigenvalues) ∧
      (E_rFCI S₁ 0 - E_rFCI S₀ 0 = 2 ∧
        rhfEnergy h V 0 (γ_rhf S₁ 0).1 - rhfEnergy h V 0 (γ_rhf S₀ 0).1 = 2 ∧
        ω_lr 0 idx = 1 ∧ ω_lr 0 idx ≠ E_rFCI S₁ 0 - E_rFCI S₀ 0) ∧
      (HasDerivAt (fun η ↦ E_rFCI S₁ η - E_rFCI S₀ η) 0 0 ∧
        HasDerivAt (fun η ↦ rhfEnergy h V η (γ_rhf S₁ η).1 -
          rhfEnergy h V η (γ_rhf S₀ η).1) 0 0 ∧
        HasDerivAt (fun η ↦ ω_lr η idx) 1 0) := by
  intro h hh V S₀ S₁
  let ε₀ : Fin 2 → ℝ := ![1, 2]
  let Φ₀ : Matrix.orthogonalGroup (Fin 2) ℝ := 1
  have hH : HasNonDegenerateOrbitalSums 1 2 ε₀ := by
    rw [hasNonDegenerateOrbitalSums_iff]
    refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [ε₀],
      fun s₁ s₂ hs₁ hs₂ hsum ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs₁
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hs₂
    simp only [Finset.sum_singleton] at hsum
    fin_cases a <;> fin_cases b <;> simp_all [ε₀]
  have hdiag : (orthogonalToUnitary Φ₀).1ᴴ * h * (orthogonalToUnitary Φ₀).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ) := by
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [Φ₀, coe_orthogonalToUnitary, h, ε₀]
  obtain ⟨ηc, γ_rhf, δ_fci, E_rFCI, Ψ_rFCI, hηc, hδ_fci, hγ_rhf_ana, hγ_rhf0, hγ_rhf_crit, _,
      hE_ana, hΨ0, hGal, hE0_fci, _, hd_fci, h0_eq, hd_eq⟩ :=
    cpRHF_coincides_with_rFCI_general h V Φ₀ (by omega) hH hdiag
  obtain ⟨δ_lr, hδ_lr, γ_gs, ε_gs, Φ_gs, freq, hγ_gs_ana, hε_gs_ana, hΦ_gs_ana,
      hε_gs0, hΦ_gs0, hγ_gs0, hgs_props, hpos_ev, hfreq_eq, hlr⟩ :=
    lrRHF_excitation_branches_general (rfl : 1 + 1 = 2) h V Φ₀ hH hdiag
  let δ := min ηc (min δ_fci δ_lr)
  have hδ : 0 < δ := lt_min hηc (lt_min hδ_fci hδ_lr)
  have hsub_fci : Metric.ball (0 : ℝ) δ ⊆ Metric.ball 0 δ_fci :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hsub_lr : Metric.ball (0 : ℝ) δ ⊆ Metric.ball 0 δ_lr :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hΦ₀_coe : Φ₀.1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
  have hU1 : (orthogonalToUnitary Φ₀).1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ₀, coe_orthogonalToUnitary]
  have hfot : fockOrbitalTransform Φ₀.1 = LinearMap.id := by
    rw [hΦ₀_coe, fockOrbitalTransform_one]
  have hmap_id : Submodule.map (fockOrbitalTransform Φ₀.1) (rFciSubspace 1 2) =
      rFciSubspace 1 2 := by
    rw [hfot, Submodule.map_id]
  have hrfci_eqs : ∀ S, AnalyticOnNhd ℝ (E_rFCI S) (Metric.ball 0 δ) ∧
      Ψ_rFCI S 0 = rDet S ∧
      ∀ η ∈ Metric.ball 0 δ,
        Ψ_rFCI S η ∈ rFciSubspace 1 2 ∧
        fockInner (Ψ_rFCI S η) (Ψ_rFCI S η) = 1 ∧
        ∀ w ∈ rFciSubspace 1 2,
          fockInner w (fockGeneralHamiltonian h V η (Ψ_rFCI S η)) =
            (E_rFCI S η : ℂ) * fockInner w (Ψ_rFCI S η) := fun S ↦ by
    refine ⟨(hE_ana S).mono hsub_fci, by simpa [hfot] using hΨ0 S, fun η hη ↦ ?_⟩
    simpa only [hmap_id] using hGal S η (hsub_fci hη)
  have hcprhf_eqs : ∀ S, AnalyticAt ℝ (fun η ↦ (γ_rhf S η).1) 0 ∧
      γ_rhf S 0 = subsetProjector S ∧
      ∀ η ∈ Metric.ball 0 δ,
        matConj (γ_rhf S η).1 = (γ_rhf S η).1 ∧
        commutator (rhfFockMatrix h V η (γ_rhf S η).1) (γ_rhf S η).1 = 0 := fun S ↦ by
    refine ⟨hγ_rhf_ana S, ?_, fun η hη ↦ ?_⟩
    · rw [hγ_rhf0 S]
      exact Subtype.ext (by rw [coe_unitaryConjProj, hU1, Matrix.one_mul, star_one, Matrix.mul_one])
    · have hηc' : η ∈ Set.Ioo (-ηc) ηc :=
        abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using
          Metric.ball_subset_ball (min_le_left _ _) hη)
      exact hγ_rhf_crit S η hηc'
  have hγ_gs0' : (γ_gs 0).1 = (ghfAufbauProjector (rfl : 1 + 1 = 2)).1 := by
    rw [hγ_gs0, hU1, Matrix.one_mul, star_one, Matrix.mul_one]
  have hlr_symp : ∀ᶠ η in 𝓝 (0 : ℝ),
      ∃ hM : (Matrix.fromBlocks
          (rhfCasidaPlus (rfl : 1 + 1 = 2) (ε_gs η) (V.transform (Φ_gs η)) η) 0 0
          (rhfCasidaMinus (rfl : 1 + 1 = 2) (ε_gs η) (V.transform (Φ_gs η)) η)).PosDef,
        freq η = hM.symplecticEigenvalues := by
    filter_upwards [hpos_ev, hfreq_eq] with η hM hfeq
    exact ⟨hM, hfeq hM⟩
  obtain ⟨h0_r, h1_r⟩ := hlr (0, 0)
  have hocc : occBelow 1 2 = {0} := by ext k; fin_cases k <;> simp [occBelow_def]
  have hr0 : E_rFCI S₁ 0 - E_rFCI S₀ 0 = 2 := by
    rw [hE0_fci S₁, hE0_fci S₀]; dsimp [S₀, S₁]; rw [hocc]; norm_num [ε₀]
  have hrhf0 : rhfEnergy h V 0 (γ_rhf S₁ 0).1 - rhfEnergy h V 0 (γ_rhf S₀ 0).1 = 2 := by
    rw [h0_eq S₁, hr0]
  have hb0 : blockSumEquiv (rfl : 1 + 1 = 2) (Sum.inl (0 : Fin 1)) = 0 := rfl
  have hb1 : blockSumEquiv (rfl : 1 + 1 = 2) (Sum.inr (0 : Fin 1)) = 1 := rfl
  have hlr0 : freq 0 ((Tuple.sort fun idx : Fin (1 * 1) ↦
      let p := finProdFinEquiv.symm idx
      ε₀ (blockSumEquiv (rfl : 1 + 1 = 2) (Sum.inr p.2)) -
        ε₀ (blockSumEquiv (rfl : 1 + 1 = 2) (Sum.inl p.1))).symm (finProdFinEquiv (0, 0))) =
      1 := by
    rw [h0_r, hb1, hb0]; norm_num [ε₀]
  have hVtr : V.transform Φ₀.1 = V := by
    ext p q r s
    fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;> simp [Φ₀]
  have hd_fci_val : cpUHFFirstOrderEnergy (V.transform Φ₀.1) (S₁, S₁) -
      cpUHFFirstOrderEnergy (V.transform Φ₀.1) (gsConfig (by omega : 1 ≤ 2)) = 0 := by
    rw [hVtr, cpUHFFirstOrderEnergy_def, cpUHFFirstOrderEnergy_def, gsConfig_def]
    dsimp only
    rw [show S₁.1 = {1} from rfl, hocc]
    simp only [V, Finset.sum_singleton, TwoElectronIntegrals.antisym_apply,
      erratumIntegrals2_apply]
    norm_num
  have hdf : HasDerivAt (fun η ↦ E_rFCI S₁ η - E_rFCI S₀ η) 0 0 := by
    simpa only [hd_fci_val] using hd_fci S₁
  have hdr : HasDerivAt (fun η ↦ rhfEnergy h V η (γ_rhf S₁ η).1 -
      rhfEnergy h V η (γ_rhf S₀ η).1) 0 0 := by
    have h' := hd_eq S₁; rw [hdf.deriv] at h'; exact h'
  have hlr1 : HasDerivAt (fun η ↦ freq η ((Tuple.sort fun idx : Fin (1 * 1) ↦
      let p := finProdFinEquiv.symm idx
      ε₀ (blockSumEquiv (rfl : 1 + 1 = 2) (Sum.inr p.2)) -
        ε₀ (blockSumEquiv (rfl : 1 + 1 = 2) (Sum.inl p.1))).symm (finProdFinEquiv (0, 0))))
      1 0 := by
    rw [hVtr, hocc, hb1, hb0] at h1_r
    simp only [Finset.sum_singleton, TwoElectronIntegrals.antisym_apply] at h1_r
    have hval : ((V 1 1 0 0 - V 1 0 0 1 + V 1 1 0 0) -
        (V 0 0 0 0 - V 0 0 0 0 + V 0 0 0 0) +
        (V 1 0 0 1 - V 1 1 0 0) + V 1 0 0 1) = 1 := by simp [V]
    rwa [hval] at h1_r
  refine ⟨δ, E_rFCI, Ψ_rFCI, γ_rhf, γ_gs, ε_gs, Φ_gs, freq, _, hδ, hrfci_eqs, hcprhf_eqs,
    ⟨hγ_gs_ana.mono hsub_lr, hε_gs_ana.mono hsub_lr, hΦ_gs_ana.mono hsub_lr,
      hε_gs0, hΦ_gs0, hγ_gs0'⟩,
    fun η hη ↦ hgs_props η (hsub_lr hη), hlr_symp,
    ⟨hr0, hrhf0, hlr0, by rw [hr0, hlr0]; norm_num⟩,
    hdf, hdr, hlr1⟩

end SeparatingWitness

end Papers.arxiv_2506_16420
