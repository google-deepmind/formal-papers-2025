module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail S. Arbatskiy, Maksim V. Kukushkin,
   Dmitriy E. Balandin, Alexey V. Churov, "Natural methods of unsupervised topological
   alignment", arXiv:2510.26631v2, https://arxiv.org/abs/2510.26631v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2510_26631.GeneralizedEigenproblem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Nonzero Generalized Root Subspace and Restricted B-Orthonormal Eigenbases

Formalization of Remark 1 (Subsection 3.1.2, lines 714–738 of `Aligh-arXive.tex`) of
*Natural methods of unsupervised topological alignment* (`arXiv:2510.26631v2`) under standard Lean
axioms: the nonzero generalized root subspace `\mathfrak{R}(A) = \bigoplus_{\lambda \neq 0}
\ker(A - \lambda I)^{m_\lambda}`, its `A`-invariance, direct-sum complementation with the zero
generalized eigenspace, algebraic-multiplicity dimension formula, diagonal-case range and
`B`-orthogonal-kernel identifications, and the `B`-orthonormal eigenbasis criterion on
`\mathfrak{R}(B^{-1} L)`.

## Main declarations

- `Papers.arxiv_2510_26631.nonzeroEigenspaceSup`,
  `Papers.arxiv_2510_26631.nonzeroRootSubspace`: supremum of nonzero eigenspaces and nonzero
  generalized root subspace `\mathfrak{R}(A)` of a complex `n × n` matrix `A`.
- `Papers.arxiv_2510_26631.isCompl_maxGenEigenspace_zero_nonzeroRootSubspace`,
  `Papers.arxiv_2510_26631.finrank_nonzeroRootSubspace_add_rootMultiplicity_zero`,
  `Papers.arxiv_2510_26631.finrank_nonzeroRootSubspace_eq_sum_rootMultiplicity`: direct-sum
  decomposition `ℂ^n = \ker(A^{m_0}) ⊕ \mathfrak{R}(A)` and dimension equal to the sum of
  algebraic multiplicities of nonzero eigenvalues.
- `Papers.arxiv_2510_26631.nonzeroEigenspaceSup_eq_nonzeroRootSubspace`,
  `Papers.arxiv_2510_26631.nonzeroEigenspaceSup_eq_range`,
  `Papers.arxiv_2510_26631.map_nonzeroEigenspaceSup_eq_range`,
  `Papers.arxiv_2510_26631.nonzeroRootSubspace_eq_bOrthogonal_ker`: diagonalizable-case
  identifications `\mathfrak{R}(B^{-1} L) = \mathrm{R}(B^{-1} L) = \mathrm{N}(L)^{\perp(B)}` and
  `B(\mathfrak{R}(B^{-1} L)) = \mathrm{R}(L)`.
- `Papers.arxiv_2510_26631.HasRootSubspaceBOrthonormalEigenbasis`,
  `Papers.arxiv_2510_26631.hasRootSubspaceBOrthonormalEigenbasis_of_posDef_of_isBNormal`,
  `Papers.arxiv_2510_26631.hasRootSubspaceBOrthonormalEigenbasis_iff`: global sufficient
  condition and intrinsic necessary-and-sufficient restricted `B`-inner-product criterion.
- `Papers.arxiv_2510_26631.bOrthogonal_ker_coupledLaplacian_ne_range_witness`,
  `Papers.arxiv_2510_26631.rootSubspace_bOrthonormalEigenbasis_not_posDef_witness`: concrete
  `2 × 2` connected-graph witnesses for `\mathfrak{R}(B^{-1} L) \neq \mathrm{R}(L)` and
  root-subspace `B`-orthonormality under indefinite `B`.

## Source correspondence

- Remark 1 (Subsection 3.1.2, lines 714–738 of `Aligh-arXive.tex`): `nonzeroEigenspaceSup`,
  `nonzeroRootSubspace`, `nonzeroRootSubspace_eq_iSup_genEigenspace`,
  `nonzeroRootSubspace_invariant`, `isCompl_maxGenEigenspace_zero_nonzeroRootSubspace`,
  `finrank_nonzeroRootSubspace_add_rootMultiplicity_zero`,
  `finrank_nonzeroRootSubspace_eq_sum_rootMultiplicity`,
  `nonzeroEigenspaceSup_eq_nonzeroRootSubspace`, `nonzeroEigenspaceSup_eq_range`,
  `map_nonzeroEigenspaceSup_eq_range`, `nonzeroRootSubspace_eq_bOrthogonal_ker`,
  `HasRootSubspaceBOrthonormalEigenbasis`,
  `hasRootSubspaceBOrthonormalEigenbasis_of_posDef_of_isBNormal`,
  `hasRootSubspaceBOrthonormalEigenbasis_iff`,
  `bOrthogonal_ker_coupledLaplacian_ne_range_witness`,
  `rootSubspace_bOrthonormalEigenbasis_not_posDef_witness`.

## Formalization Notes

- Remark 1 (lines 723–725 of `Aligh-arXive.tex`, `arXiv:2510.26631v2`) states that in the diagonal
  case `\mathfrak{R}(B^{-1} L)` coincides with `\mathrm{R}(L)`. In the diagonalizable case,
  `\mathfrak{R}(B^{-1} L) = \mathrm{R}(B^{-1} L) = \mathrm{N}(L)^{\perp(B)}` and
  `B(\mathfrak{R}(B^{-1} L)) = \mathrm{R}(L)` (`nonzeroEigenspaceSup_eq_range`,
  `nonzeroRootSubspace_eq_bOrthogonal_ker`, `map_nonzeroEigenspaceSup_eq_range`), whereas for
  non-scalar positive definite `B`, `\mathfrak{R}(B^{-1} L) \neq \mathrm{R}(L)` in general
  (`bOrthogonal_ker_coupledLaplacian_ne_range_witness`).
- Remark 1 (lines 727–729 of `Aligh-arXive.tex`, `arXiv:2510.26631v2`) states that a complete
  `B`-orthonormal system of eigenvectors in `\mathfrak{R}(B^{-1} L)` exists if and only if `B` is
  Hermitian positive definite and `B^{-1} L` is `B`-normal. Global `B.PosDef` and `IsBNormal` are
  sufficient (`hasRootSubspaceBOrthonormalEigenbasis_of_posDef_of_isBNormal`), while the exact
  characterization is Hermitian positive definiteness of `bInner B` restricted to
  `\mathfrak{R}(B^{-1} L)` together with `B`-normality of `(B^{-1} L)|_{\mathfrak{R}(B^{-1} L)}`
  (`hasRootSubspaceBOrthonormalEigenbasis_iff`);
  `rootSubspace_bOrthonormalEigenbasis_not_posDef_witness` gives a connected `2 × 2` witness with
  invertible Hermitian indefinite `B` where a root-subspace `B`-orthonormal eigenbasis exists.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2510_26631

private theorem toEuclideanLin_mul {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
  ext1 x; ext i; simp [toEuclideanLin_apply]

private theorem toEuclideanLin_one_eq {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix.toEuclideanLin (1 : Matrix n n ℂ) = 1 := by ext1 x; ext i; simp

private theorem mul_inv_eq_one_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : IsUnit B) : B * B⁻¹ = 1 :=
  Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)

private theorem inv_mul_eq_one_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : IsUnit B) : B⁻¹ * B = 1 :=
  Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB)

private theorem toEuclideanLin_inv_mul_apply_eq {n : Type*} [Fintype n] [DecidableEq n]
    {L B : Matrix n n ℂ} (hB : IsUnit B) {v : EuclideanSpace ℂ n} {μ : ℂ}
    (hv : Matrix.toEuclideanLin L v = μ • Matrix.toEuclideanLin B v) :
    Matrix.toEuclideanLin (B⁻¹ * L) v = μ • v := by
  rw [toEuclideanLin_mul, LinearMap.comp_apply, hv, map_smul, ← LinearMap.comp_apply,
    ← toEuclideanLin_mul, inv_mul_eq_one_of_isUnit hB, toEuclideanLin_one_eq]; rfl

private theorem basis_sum_repr {V ι : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V] {e : ι → V}
    (hLin : LinearIndependent ℂ e) (hSpan : Submodule.span ℂ (Set.range e) = ⊤) (z : V) :
    let b := Module.Basis.mk hLin hSpan.ge; z = ∑ s : ι, b.repr z s • e s := by
  intro b; conv_lhs => rw [← b.linearCombination_repr z, Finsupp.linearCombination_apply]
  rw [Finsupp.sum_fintype (b.repr z) (fun i a ↦ a • b i) (fun i ↦ zero_smul ℂ (b i))]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [b]

private theorem basis_repr_sum_smul {V ι : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    {e : ι → V} (hLin : LinearIndependent ℂ e) (hSpan : Submodule.span ℂ (Set.range e) = ⊤)
    (f : ι → ℂ) (s : ι) :
    (Module.Basis.mk hLin hSpan.ge).repr (∑ t : ι, f t • e t) s = f s := by
  classical
  let b := Module.Basis.mk hLin hSpan.ge
  have hbe : ∀ t : ι, b.repr (e t) = Finsupp.single t 1 := fun t ↦ by
    have : e t = b t := by simp [b]
    rw [this, b.repr_self]
  change b.repr (∑ t : ι, f t • e t) s = f s
  simp [map_sum, map_smul, hbe, Finsupp.single_apply]

private theorem bInner_eq_sum_repr {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    {B : Matrix n n ℂ} {e : ι → EuclideanSpace ℂ n} (he : IsBOrthonormal B e)
    (hLin : LinearIndependent ℂ e) (hSpan : Submodule.span ℂ (Set.range e) = ⊤)
    (x y : EuclideanSpace ℂ n) :
    bInner B x y = ∑ s : ι, (Module.Basis.mk hLin hSpan.ge).repr x s *
      starRingEnd ℂ ((Module.Basis.mk hLin hSpan.ge).repr y s) := by
  classical
  rw [isBOrthonormal_def] at he
  conv_lhs => rw [basis_sum_repr hLin hSpan x, basis_sum_repr hLin hSpan y, bInner_sum_left]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [bInner_smul_left, bInner_sum_right]; simp_rw [bInner_smul_right]
  rw [Finset.sum_eq_single s (fun t _ hts ↦ by rw [he.2 hts.symm, mul_zero])
    (fun hs ↦ absurd (Finset.mem_univ s) hs), he.1 s, mul_one]

/-! ### Nonzero Generalized Root Subspace, Invariance, and Dimension -/

/-- Nonzero-eigenvalue eigenspace supremum `\bigsqcup_{\mu \neq 0} \ker(A - \mu I)`. -/
noncomputable def nonzeroEigenspaceSup {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : Submodule ℂ (EuclideanSpace ℂ n) :=
  ⨆ μ ≠ (0 : ℂ), Module.End.eigenspace (Matrix.toEuclideanLin A) μ

/-- Definitional unfolding of `nonzeroEigenspaceSup`. -/
theorem nonzeroEigenspaceSup_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    nonzeroEigenspaceSup A =
      ⨆ μ ≠ (0 : ℂ), Module.End.eigenspace (Matrix.toEuclideanLin A) μ := by rfl

/-- Nonzero-spectrum generalized root subspace
`\bigoplus_{\mu \neq 0} \bigcup_{k \ge 0} \ker(A - \mu I)^k`. -/
noncomputable def nonzeroRootSubspace {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : Submodule ℂ (EuclideanSpace ℂ n) :=
  ⨆ μ ≠ (0 : ℂ), Module.End.maxGenEigenspace (Matrix.toEuclideanLin A) μ

/-- Definitional unfolding of `nonzeroRootSubspace`. -/
theorem nonzeroRootSubspace_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    nonzeroRootSubspace A =
      ⨆ μ ≠ (0 : ℂ), Module.End.maxGenEigenspace (Matrix.toEuclideanLin A) μ := by rfl

/-- Characterization of `nonzeroRootSubspace` via `genEigenspace`. -/
theorem nonzeroRootSubspace_eq_iSup_genEigenspace {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : nonzeroRootSubspace A =
      ⨆ μ ≠ (0 : ℂ), ⨆ k : ℕ, Module.End.genEigenspace (Matrix.toEuclideanLin A) μ k := by
  simp only [nonzeroRootSubspace_def, Module.End.iSup_genEigenspace_eq]

/-- `nonzeroRootSubspace A` is invariant under `Matrix.toEuclideanLin A`. -/
theorem nonzeroRootSubspace_invariant {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {x : EuclideanSpace ℂ n} (hx : x ∈ nonzeroRootSubspace A) :
    Matrix.toEuclideanLin A x ∈ nonzeroRootSubspace A := by
  rw [nonzeroRootSubspace_def] at hx ⊢
  have hle : (⨆ μ ≠ (0 : ℂ), Module.End.maxGenEigenspace (Matrix.toEuclideanLin A) μ) ≤
      Submodule.comap (Matrix.toEuclideanLin A)
        (⨆ μ ≠ (0 : ℂ), Module.End.maxGenEigenspace (Matrix.toEuclideanLin A) μ) :=
    iSup_le fun μ ↦ iSup_le fun hμ y hy ↦ Submodule.mem_comap.mpr
      (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ
        (Module.End.genEigenspace_mem_invtSubmodule (Matrix.toEuclideanLin A) μ ⊤ hy)))
  exact hle hx

/-- Direct-sum decomposition `ℂ^n = \ker(A^{m_0}) ⊕ \mathfrak{R}(A)` of `EuclideanSpace ℂ n` into
the zero generalized eigenspace and the nonzero generalized root subspace of `A`. -/
theorem isCompl_maxGenEigenspace_zero_nonzeroRootSubspace {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    IsCompl (Module.End.maxGenEigenspace (Matrix.toEuclideanLin A) 0)
      (nonzeroRootSubspace A) := by
  let T : Module.End ℂ (EuclideanSpace ℂ n) := Matrix.toEuclideanLin A
  rw [nonzeroRootSubspace_def]; refine IsCompl.of_eq ?_ ?_
  · exact disjoint_iff.mp ((Module.End.independent_maxGenEigenspace T) 0)
  · rw [← Module.End.iSup_maxGenEigenspace_eq_top T]
    refine le_antisymm (sup_le (le_iSup _ 0) (iSup₂_le fun μ _ ↦ le_iSup _ μ))
      (iSup_le fun μ ↦ ?_)
    by_cases hμ : μ = 0
    · subst hμ; exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le μ hμ le_rfl)

/-- Dimension identity `\dim \mathfrak{R}(A) + m_0 = |n|` relating the dimension of
`nonzeroRootSubspace A` and the algebraic multiplicity of `0` in
`(Matrix.toEuclideanLin A).charpoly`. -/
theorem finrank_nonzeroRootSubspace_add_rootMultiplicity_zero {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℂ) :
    Module.finrank ℂ (nonzeroRootSubspace A) +
      (Matrix.toEuclideanLin A).charpoly.rootMultiplicity 0 = Fintype.card n := by
  let T : Module.End ℂ (EuclideanSpace ℂ n) := Matrix.toEuclideanLin A
  have hCompl := isCompl_maxGenEigenspace_zero_nonzeroRootSubspace A
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (Module.End.maxGenEigenspace T 0) (nonzeroRootSubspace A)
  rw [hCompl.sup_eq_top, hCompl.inf_eq_bot, finrank_top, finrank_euclideanSpace, finrank_bot,
    add_zero, LinearMap.finrank_maxGenEigenspace_eq T 0, add_comm] at hdim
  exact hdim.symm

/-- The dimension of `nonzeroRootSubspace A` equals the sum of algebraic multiplicities of all
nonzero eigenvalues of `Matrix.toEuclideanLin A`. -/
theorem finrank_nonzeroRootSubspace_eq_sum_rootMultiplicity {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℂ) :
    Module.finrank ℂ (nonzeroRootSubspace A) =
      ∑ μ ∈ (Matrix.toEuclideanLin A).charpoly.roots.toFinset.erase 0,
        (Matrix.toEuclideanLin A).charpoly.rootMultiplicity μ := by
  let p := (Matrix.toEuclideanLin A).charpoly
  have hp_card : p.roots.card = Fintype.card n := by
    rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots, LinearMap.charpoly_natDegree,
      finrank_euclideanSpace]
  have hsum_all : ∑ μ ∈ p.roots.toFinset, p.rootMultiplicity μ = Fintype.card n := by
    simp_rw [← Polynomial.count_roots]
    exact (Multiset.toFinset_sum_count_eq p.roots).trans hp_card
  have hsum_erase :
      (∑ μ ∈ p.roots.toFinset.erase 0, p.rootMultiplicity μ) + p.rootMultiplicity 0 =
        Fintype.card n := by
    by_cases h0 : (0 : ℂ) ∈ p.roots.toFinset
    · rw [Finset.sum_erase_add _ _ h0, hsum_all]
    · have hc0 : p.rootMultiplicity 0 = 0 := by
        rw [← Polynomial.count_roots, Multiset.count_eq_zero]
        exact Multiset.mem_toFinset.not.mp h0
      rw [Finset.erase_eq_of_notMem h0, hc0, add_zero, hsum_all]
  exact Nat.add_right_cancel
    ((finrank_nonzeroRootSubspace_add_rootMultiplicity_zero A).trans hsum_erase.symm)

/-! ### Diagonalizable Identifications and Restricted B-Orthonormal Eigenbases -/

private theorem pow_sub_smul_apply_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) {v : V} {lam μ : ℂ} (hv : T v = lam • v) (k : ℕ) :
    ((T - μ • (1 : Module.End ℂ V)) ^ k) v = (lam - μ) ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, map_smul,
      LinearMap.sub_apply, hv, LinearMap.smul_apply, show (1 : Module.End ℂ V) v = v from rfl,
      ← sub_smul, smul_smul, pow_succ', mul_comm]

/-- In the diagonalizable case, `nonzeroEigenspaceSup (B⁻¹ * L)` coincides with
`nonzeroRootSubspace (B⁻¹ * L)`. -/
theorem nonzeroEigenspaceSup_eq_nonzeroRootSubspace {n : Type*} [Fintype n] [DecidableEq n]
    {L B : Matrix n n ℂ} (hB : IsUnit B) (hEig : HasCompleteBOrthonormalEigenbasis L B) :
    nonzeroEigenspaceSup (B⁻¹ * L) = nonzeroRootSubspace (B⁻¹ * L) := by
  rw [hasCompleteBOrthonormalEigenbasis_def] at hEig; rcases hEig with ⟨e, lam, hComp⟩
  rw [isCompleteBOrthonormalEigenbasis_def] at hComp; rcases hComp with ⟨_, hLin, hSpan, heig⟩
  let T : Module.End ℂ (EuclideanSpace ℂ n) := Matrix.toEuclideanLin (B⁻¹ * L)
  have hTe : ∀ s : n, T (e s) = lam s • e s := fun s ↦ toEuclideanLin_inv_mul_apply_eq hB (heig s)
  let b := Module.Basis.mk hLin hSpan.ge
  have hrepr := basis_sum_repr hLin hSpan
  have hmax_eq : ∀ μ : ℂ, Module.End.maxGenEigenspace (Matrix.toEuclideanLin (B⁻¹ * L)) μ =
      Module.End.eigenspace (Matrix.toEuclideanLin (B⁻¹ * L)) μ := fun μ ↦ by
    change Module.End.maxGenEigenspace T μ = Module.End.eigenspace T μ
    refine le_antisymm (fun x hx ↦ ?_) Module.End.eigenspace_le_maxGenEigenspace
    rw [Module.End.mem_maxGenEigenspace T μ x] at hx; rcases hx with ⟨k, hk⟩
    let S : Module.End ℂ (EuclideanSpace ℂ n) := (T - μ • (1 : Module.End ℂ _)) ^ k
    have hpow : ∑ s : n, (b.repr x s * (lam s - μ) ^ k) • e s = 0 := calc
      ∑ s : n, (b.repr x s * (lam s - μ) ^ k) • e s
        = ∑ s : n, b.repr x s • S (e s) := Finset.sum_congr rfl fun s _ ↦ by
            rw [pow_sub_smul_apply_eigenvector T (hTe s) k, smul_smul]
      _ = S (∑ s : n, b.repr x s • e s) := by simp only [map_sum, map_smul]
      _ = 0 := by rw [← hrepr x]; exact hk
    have hcoeff := Fintype.linearIndependent_iff.mp hLin _ hpow
    rw [Module.End.mem_eigenspace_iff, ← sub_eq_zero]
    let S₁ : Module.End ℂ (EuclideanSpace ℂ n) := T - μ • (1 : Module.End ℂ _)
    calc T x - μ • x = S₁ (∑ s : n, b.repr x s • e s) := by rw [← hrepr x]; rfl
      _ = ∑ s : n, (b.repr x s * (lam s - μ)) • e s := by
            simp only [map_sum, map_smul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [LinearMap.sub_apply, hTe s, LinearMap.smul_apply,
              show (1 : Module.End ℂ (EuclideanSpace ℂ n)) (e s) = e s from rfl,
              ← sub_smul, smul_smul]
      _ = 0 := Finset.sum_eq_zero fun s _ ↦ by
            by_cases hμ : lam s = μ
            · rw [hμ, sub_self, mul_zero, zero_smul]
            · rw [(mul_eq_zero.mp (hcoeff s)).resolve_right (pow_ne_zero k (sub_ne_zero.mpr hμ)),
                zero_mul, zero_smul]
  simp_rw [nonzeroEigenspaceSup_def, nonzeroRootSubspace_def, hmax_eq]

/-- In the diagonalizable case, `nonzeroEigenspaceSup (B⁻¹ * L)` equals `range (B⁻¹ * L)`. -/
theorem nonzeroEigenspaceSup_eq_range {n : Type*} [Fintype n] [DecidableEq n] {L B : Matrix n n ℂ}
    (hB : IsUnit B) (hEig : HasCompleteBOrthonormalEigenbasis L B) :
    nonzeroEigenspaceSup (B⁻¹ * L) = LinearMap.range (Matrix.toEuclideanLin (B⁻¹ * L)) := by
  rw [hasCompleteBOrthonormalEigenbasis_def] at hEig; rcases hEig with ⟨e, lam, hComp⟩
  rw [isCompleteBOrthonormalEigenbasis_def] at hComp; rcases hComp with ⟨_, hLin, hSpan, heig⟩
  let T : Module.End ℂ (EuclideanSpace ℂ n) := Matrix.toEuclideanLin (B⁻¹ * L)
  have hTe : ∀ s : n, T (e s) = lam s • e s := fun s ↦ toEuclideanLin_inv_mul_apply_eq hB (heig s)
  let b := Module.Basis.mk hLin hSpan.ge
  rw [nonzeroEigenspaceSup_def]; refine le_antisymm (iSup_le fun μ ↦ iSup_le fun hμ x hx ↦ ?_) ?_
  · rw [Module.End.mem_eigenspace_iff] at hx
    exact ⟨μ⁻¹ • x, by rw [map_smul, hx, smul_smul, inv_mul_cancel₀ hμ, one_smul]⟩
  · rintro _ ⟨x, rfl⟩
    have hTx : T x = ∑ s : n, (b.repr x s * lam s) • e s := by
      conv_lhs => rw [basis_sum_repr hLin hSpan x]; simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [hTe s, smul_smul]
    rw [hTx]; refine Submodule.sum_mem _ fun s _ ↦ ?_
    by_cases hs : lam s = 0
    · simp [hs]
    · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (lam s)
        (Submodule.mem_iSup_of_mem hs (Module.End.mem_eigenspace_iff.mpr (hTe s))))

/-- The image of `nonzeroEigenspaceSup (B⁻¹ * L)` under `B` coincides with `\mathrm{R}(L)`. -/
theorem map_nonzeroEigenspaceSup_eq_range {n : Type*} [Fintype n] [DecidableEq n]
    {L B : Matrix n n ℂ} (hB : IsUnit B) (hEig : HasCompleteBOrthonormalEigenbasis L B) :
    Submodule.map (Matrix.toEuclideanLin B) (nonzeroEigenspaceSup (B⁻¹ * L)) =
      LinearMap.range (Matrix.toEuclideanLin L) := by
  rw [nonzeroEigenspaceSup_eq_range hB hEig, ← LinearMap.range_comp, ← toEuclideanLin_mul,
    ← Matrix.mul_assoc, mul_inv_eq_one_of_isUnit hB, Matrix.one_mul]

/-- When `B` is positive definite and `L e = λ B e` possesses a complete `B`-orthonormal
eigenbasis, the nonzero root subspace `\mathfrak{R}(B^{-1} L)` coincides with
`\mathrm{N}(L)^{\perp(B)}`. -/
theorem nonzeroRootSubspace_eq_bOrthogonal_ker {n : Type*} [Fintype n] [DecidableEq n]
    {L B : Matrix n n ℂ} (hB : B.PosDef) (hEig : HasCompleteBOrthonormalEigenbasis L B) :
    nonzeroRootSubspace (B⁻¹ * L) = bOrthogonal B (LinearMap.ker (Matrix.toEuclideanLin L)) := by
  have hBu := hB.isUnit
  rw [← nonzeroEigenspaceSup_eq_nonzeroRootSubspace hBu hEig, nonzeroEigenspaceSup_def]
  rw [hasCompleteBOrthonormalEigenbasis_def] at hEig; rcases hEig with ⟨e, lam, hComp⟩
  rw [isCompleteBOrthonormalEigenbasis_def] at hComp; rcases hComp with ⟨hOrth, hLin, hSpan, heig⟩
  let b := Module.Basis.mk hLin hSpan.ge
  have hb_repr := bInner_eq_sum_repr hOrth hLin hSpan
  have hTe : ∀ s : n, Matrix.toEuclideanLin (B⁻¹ * L) (e s) = lam s • e s :=
    fun s ↦ toEuclideanLin_inv_mul_apply_eq hBu (heig s)
  have hbe : ∀ t : n, (Module.Basis.mk hLin hSpan.ge).repr (e t) = Finsupp.single t 1 :=
    fun t ↦ by
      have : e t = Module.Basis.mk hLin hSpan.ge t := by simp
      rw [this, Module.Basis.repr_self]
  have hb_es : ∀ (v : EuclideanSpace ℂ n) (s : n), bInner B v (e s) = b.repr v s := fun v s ↦ by
    change bInner B v (e s) = (Module.Basis.mk hLin hSpan.ge).repr v s
    rw [hb_repr]; simp_rw [hbe, Finsupp.single_apply]; simp
  have hrepr_T : ∀ (v : EuclideanSpace ℂ n) (s : n),
      b.repr (Matrix.toEuclideanLin (B⁻¹ * L) v) s = b.repr v s * lam s := fun v s ↦ by
    have hTv : Matrix.toEuclideanLin (B⁻¹ * L) v = ∑ t : n, (b.repr v t * lam t) • e t := by
      conv_lhs => rw [basis_sum_repr hLin hSpan v]; simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [hTe t, smul_smul]
    rw [hTv]; exact basis_repr_sum_smul hLin hSpan _ s
  refine le_antisymm (iSup_le fun μ ↦ iSup_le fun hμ x hx ↦ mem_bOrthogonal_iff.mpr fun y hy ↦ ?_)
    fun z hz ↦ ?_
  · rw [Module.End.mem_eigenspace_iff] at hx; rw [LinearMap.mem_ker] at hy
    have h1 : μ * bInner B x y = ∑ s : n, (b.repr x s * lam s) * starRingEnd ℂ (b.repr y s) := by
      rw [← bInner_smul_left, ← hx, hb_repr]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [hrepr_T]
    have h2 : ∑ s : n, (b.repr x s * lam s) * starRingEnd ℂ (b.repr y s) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hs : lam s = 0
      · simp [hs]
      · have hLy : b.repr y s * lam s = 0 := by
          rw [← hrepr_T, ← hb_es, toEuclideanLin_mul, LinearMap.comp_apply, hy, map_zero,
            bInner_zero_left]
        rw [(mul_eq_zero.mp hLy).resolve_right hs, map_zero, mul_zero]
    exact (mul_eq_zero.mp (h1.trans h2)).resolve_left hμ
  · have hrepr_z := basis_sum_repr hLin hSpan z
    change z = ∑ s : n, b.repr z s • e s at hrepr_z
    rw [hrepr_z]; refine Submodule.sum_mem _ fun s _ ↦ ?_
    by_cases hs : lam s = 0
    · have hzs :=
        mem_bOrthogonal_iff.mp hz (e s) (by rw [LinearMap.mem_ker, heig s, hs, zero_smul])
      rw [hb_es] at hzs; rw [hzs, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (lam s)
        (Submodule.mem_iSup_of_mem hs (Module.End.mem_eigenspace_iff.mpr (hTe s))))

/-- Existence of a `B`-orthonormal eigenbasis of `L e = λ B e` spanning the nonzero generalized
root subspace `nonzeroRootSubspace (B⁻¹ * L)`. -/
def HasRootSubspaceBOrthonormalEigenbasis {n : Type*} [Fintype n] [DecidableEq n]
    (L B : Matrix n n ℂ) : Prop :=
  ∃ (k : ℕ) (e : Fin k → EuclideanSpace ℂ n) (lam : Fin k → ℂ),
    IsBOrthonormal B e ∧ Submodule.span ℂ (Set.range e) = nonzeroRootSubspace (B⁻¹ * L) ∧
      ∀ s : Fin k, Matrix.toEuclideanLin L (e s) = lam s • Matrix.toEuclideanLin B (e s)

/-- Definitional unfolding of `HasRootSubspaceBOrthonormalEigenbasis`. -/
theorem hasRootSubspaceBOrthonormalEigenbasis_def {n : Type*} [Fintype n] [DecidableEq n]
    (L B : Matrix n n ℂ) : HasRootSubspaceBOrthonormalEigenbasis L B ↔
      ∃ (k : ℕ) (e : Fin k → EuclideanSpace ℂ n) (lam : Fin k → ℂ),
        IsBOrthonormal B e ∧ Submodule.span ℂ (Set.range e) = nonzeroRootSubspace (B⁻¹ * L) ∧
          ∀ s : Fin k, Matrix.toEuclideanLin L (e s) = lam s • Matrix.toEuclideanLin B (e s) :=
  Iff.rfl

/-- Sufficient condition for `HasRootSubspaceBOrthonormalEigenbasis L B`: global positive
definiteness `B.PosDef` and `B`-normality `IsBNormal B (B⁻¹ * L)`. -/
theorem hasRootSubspaceBOrthonormalEigenbasis_of_posDef_of_isBNormal {n : Type*} [Fintype n]
    [DecidableEq n] {L B : Matrix n n ℂ} (hB : B.PosDef) (hN : IsBNormal B (B⁻¹ * L)) :
    HasRootSubspaceBOrthonormalEigenbasis L B := by
  classical
  have hEig := (hasCompleteBOrthonormalEigenbasis_iff L hB.isUnit).mpr ⟨hB, hN⟩
  have hEq := (nonzeroEigenspaceSup_eq_nonzeroRootSubspace hB.isUnit hEig).symm.trans
    (nonzeroEigenspaceSup_eq_range hB.isUnit hEig)
  rw [hasCompleteBOrthonormalEigenbasis_def] at hEig; rcases hEig with ⟨e₀, lam₀, hComp₀⟩
  rw [isCompleteBOrthonormalEigenbasis_def] at hComp₀
  rcases hComp₀ with ⟨hOrth₀, hLin₀, hSpan₀, heig₀⟩
  let S : Finset n := Finset.univ.filter fun s ↦ lam₀ s ≠ 0
  let eqv := S.equivFin.symm
  refine ⟨S.card, fun i ↦ e₀ (eqv i).1, fun i ↦ lam₀ (eqv i).1,
    hOrth₀.comp (Subtype.val ∘ eqv) (Subtype.val_injective.comp eqv.injective), ?_,
    fun i ↦ heig₀ (eqv i).1⟩
  rw [hEq]; refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    have hi : lam₀ (eqv i).1 ≠ 0 := (Finset.mem_filter.mp (eqv i).2).2
    have hTe := toEuclideanLin_inv_mul_apply_eq hB.isUnit (heig₀ (eqv i).1)
    exact ⟨(lam₀ (eqv i).1)⁻¹ • e₀ (eqv i).1,
      by rw [map_smul, hTe, smul_smul, inv_mul_cancel₀ hi, one_smul]⟩
  · rintro _ ⟨x, rfl⟩
    let b := Module.Basis.mk hLin₀ hSpan₀.ge
    have hTx : Matrix.toEuclideanLin (B⁻¹ * L) x = ∑ s : n, (b.repr x s * lam₀ s) • e₀ s := by
      conv_lhs => rw [basis_sum_repr hLin₀ hSpan₀ x]; simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [toEuclideanLin_inv_mul_apply_eq hB.isUnit (heig₀ s), smul_smul]
    rw [hTx]; refine Submodule.sum_mem _ fun s _ ↦ ?_
    by_cases hs : lam₀ s = 0
    · simp [hs]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨eqv.symm ⟨s,
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩, by simp⟩)

private theorem hasRootSubspaceBOrthonormalEigenbasis_mp {n : Type*} [Fintype n] [DecidableEq n]
    {L B : Matrix n n ℂ} (hB : IsUnit B) (h : HasRootSubspaceBOrthonormalEigenbasis L B) :
    let R := nonzeroRootSubspace (B⁻¹ * L)
    (∀ x ∈ R, ∀ y ∈ R, starRingEnd ℂ (bInner B x y) = bInner B y x) ∧
    (∀ x ∈ R, x ≠ 0 → 0 < (bInner B x x).re) ∧
    ∃ T_adj : R →ₗ[ℂ] R,
      (∀ x y : R,
        bInner B (Matrix.toEuclideanLin (B⁻¹ * L) x.1) y.1 = bInner B x.1 (T_adj y).1) ∧
      ∀ x : R, Matrix.toEuclideanLin (B⁻¹ * L) (T_adj x).1 =
        (T_adj ⟨Matrix.toEuclideanLin (B⁻¹ * L) x.1,
          nonzeroRootSubspace_invariant _ x.2⟩).1 := by
  dsimp only; set R := nonzeroRootSubspace (B⁻¹ * L)
  let TR : R →ₗ[ℂ] R :=
    (Matrix.toEuclideanLin (B⁻¹ * L)).restrict fun _ hx ↦ nonzeroRootSubspace_invariant _ hx
  rcases h with ⟨k, e, lam, hOrth, hSpan, hEig⟩
  have heR : ∀ s : Fin k, e s ∈ R := fun s ↦ by
    change e s ∈ nonzeroRootSubspace (B⁻¹ * L); rw [← hSpan]; exact Submodule.subset_span ⟨s, rfl⟩
  let eR : Fin k → R := fun s ↦ ⟨e s, heR s⟩
  have hLinR : LinearIndependent ℂ eR :=
    LinearIndependent.of_comp R.subtype hOrth.linearIndependent
  rw [isBOrthonormal_def] at hOrth
  have hSpanR : Submodule.span ℂ (Set.range eR) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    have hx' : x ∈ Submodule.span ℂ (Set.range e) := by
      change x ∈ nonzeroRootSubspace (B⁻¹ * L) at hx; rwa [hSpan]
    have hmap : Submodule.map R.subtype (Submodule.span ℂ (Set.range eR)) =
        Submodule.span ℂ (Set.range e) := by rw [LinearMap.map_span, ← Set.range_comp]; rfl
    rw [← hmap] at hx'; rcases hx' with ⟨y, hy, rfl⟩; exact hy
  obtain ⟨bR, hbR⟩ : ∃ bR : Module.Basis (Fin k) ℂ R, ∀ s, bR s = eR s :=
    ⟨Module.Basis.mk hLinR hSpanR.ge, fun s ↦ Module.Basis.mk_apply _ _ s⟩
  have hrepr : ∀ z : R, z.1 = ∑ s : Fin k, bR.repr z s • e s := fun z ↦ by
    have hz : z = ∑ s : Fin k, bR.repr z s • bR s := by
      conv_lhs => rw [← bR.linearCombination_repr z, Finsupp.linearCombination_apply]
      rw [Finsupp.sum_fintype _ _ (fun i ↦ zero_smul ℂ (bR i))]
    simpa only [hbR, eR, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hz
  have hb_repr : ∀ x y : R,
      bInner B x.1 y.1 = ∑ s : Fin k, bR.repr x s * starRingEnd ℂ (bR.repr y s) := fun x y ↦ by
    conv_lhs => rw [hrepr x, hrepr y, bInner_sum_left]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [bInner_smul_left, bInner_sum_right]; simp_rw [bInner_smul_right]
    rw [Finset.sum_eq_single s (fun t _ hts ↦ by rw [hOrth.2 hts.symm, mul_zero])
      (fun hs ↦ absurd (Finset.mem_univ s) hs), hOrth.1 s, mul_one]
  have hTR_b : ∀ s : Fin k, TR (bR s) = lam s • bR s := fun s ↦ by
    apply Subtype.ext; rw [hbR]; exact toEuclideanLin_inv_mul_apply_eq hB (hEig s)
  obtain ⟨T_adj, hAdj_b⟩ : ∃ T_adj : R →ₗ[ℂ] R, ∀ s : Fin k, T_adj (bR s) = star (lam s) • bR s :=
    ⟨bR.constr ℂ fun s ↦ star (lam s) • bR s, fun s ↦ by simp⟩
  have hrepr_eig : ∀ (F : R →ₗ[ℂ] R) (μ : Fin k → ℂ), (∀ s, F (bR s) = μ s • bR s) →
      ∀ z s, bR.repr (F z) s = μ s * bR.repr z s := fun F μ hF z s ↦ by
    have hFz : F z = ∑ t : Fin k, (bR.repr z t * μ t) • bR t := by
      conv_lhs => rw [← bR.linearCombination_repr z, Finsupp.linearCombination_apply,
        Finsupp.sum_fintype _ _ (fun i ↦ zero_smul ℂ (bR i)), map_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [map_smul, hF t, smul_smul]
    rw [hFz]; simp [map_sum, map_smul, Finsupp.single_apply, mul_comm]
  refine ⟨fun x hx y hy ↦ ?_, fun x hx hx0 ↦ ?_, T_adj, fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [hb_repr ⟨x, hx⟩ ⟨y, hy⟩, hb_repr ⟨y, hy⟩ ⟨x, hx⟩, map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [mul_comm]
  · have hne : ∃ s : Fin k, bR.repr ⟨x, hx⟩ s ≠ 0 := by
      by_contra hall; push Not at hall; apply hx0
      calc x = (⟨x, hx⟩ : R).1 := rfl
        _ = ∑ s : Fin k, bR.repr ⟨x, hx⟩ s • e s := hrepr ⟨x, hx⟩
        _ = 0 := Finset.sum_eq_zero fun s _ ↦ by simp [hall s]
    rcases hne with ⟨s₀, hs₀⟩
    have hre : (bInner B x x).re = ∑ s : Fin k, ‖bR.repr ⟨x, hx⟩ s‖ ^ 2 := by
      change (bInner B (⟨x, hx⟩ : R).1 (⟨x, hx⟩ : R).1).re = _
      rw [hb_repr, Complex.re_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hre]; exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨s₀, Finset.mem_univ s₀, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hs₀)⟩
  · change bInner B (TR x).1 y.1 = bInner B x.1 (T_adj y).1
    rw [hb_repr (TR x) y, hb_repr x (T_adj y)]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hrepr_eig TR lam hTR_b x s, hrepr_eig T_adj (fun t ↦ star (lam t)) hAdj_b y s, map_mul]
    simp_rw [starRingEnd_apply, star_star]; ring
  · have hcomm : TR ∘ₗ T_adj = T_adj ∘ₗ TR := bR.ext fun s ↦ by
      simp only [LinearMap.comp_apply, hAdj_b, hTR_b, map_smul, smul_smul, mul_comm]
    exact congrArg Subtype.val (LinearMap.congr_fun hcomm x)

/-- Intrinsic necessary and sufficient characterization of `HasRootSubspaceBOrthonormalEigenbasis`
for invertible `B`: `bInner B` restricted to `R := nonzeroRootSubspace (B⁻¹ * L)` is Hermitian
positive definite and `(B⁻¹ * L)` restricted to `R` is `B`-normal on `R`. -/
theorem hasRootSubspaceBOrthonormalEigenbasis_iff {n : Type*} [Fintype n] [DecidableEq n]
    (L : Matrix n n ℂ) {B : Matrix n n ℂ} (hB : IsUnit B) :
    let R := nonzeroRootSubspace (B⁻¹ * L)
    HasRootSubspaceBOrthonormalEigenbasis L B ↔
      (∀ x ∈ R, ∀ y ∈ R, starRingEnd ℂ (bInner B x y) = bInner B y x) ∧
      (∀ x ∈ R, x ≠ 0 → 0 < (bInner B x x).re) ∧
      ∃ T_adj : R →ₗ[ℂ] R,
        (∀ x y : R,
          bInner B (Matrix.toEuclideanLin (B⁻¹ * L) x.1) y.1 = bInner B x.1 (T_adj y).1) ∧
        ∀ x : R, Matrix.toEuclideanLin (B⁻¹ * L) (T_adj x).1 =
          (T_adj ⟨Matrix.toEuclideanLin (B⁻¹ * L) x.1,
            nonzeroRootSubspace_invariant _ x.2⟩).1 := by
  dsimp only; refine ⟨hasRootSubspaceBOrthonormalEigenbasis_mp hB, ?_⟩
  set R := nonzeroRootSubspace (B⁻¹ * L)
  let TR : R →ₗ[ℂ] R :=
    (Matrix.toEuclideanLin (B⁻¹ * L)).restrict fun _ hx ↦ nonzeroRootSubspace_invariant _ hx
  rintro ⟨hHerm, hPos, T_adj, hAdj, hComm⟩
  let k := Module.finrank ℂ R
  obtain ⟨b₀⟩ : Nonempty (Module.Basis (Fin k) ℂ R) := ⟨Module.finBasis ℂ R⟩
  let ψ : EuclideanSpace ℂ (Fin k) ≃ₗ[ℂ] R :=
    (WithLp.linearEquiv 2 ℂ (Fin k → ℂ)).trans b₀.equivFun.symm
  have hψ_apply : ∀ u : EuclideanSpace ℂ (Fin k), (ψ u).1 = ∑ q : Fin k, u q • (b₀ q).1 :=
    fun u ↦ by
      have h1 : ψ u = ∑ q : Fin k, u q • b₀ q := by
        change b₀.equivFun.symm (WithLp.linearEquiv 2 ℂ (Fin k → ℂ) u) = _
        rw [Module.Basis.equivFun_symm_apply]; rfl
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val h1
  let B_R : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun p q ↦ bInner B (b₀ q).1 (b₀ p).1
  have hb_eq : ∀ u v : EuclideanSpace ℂ (Fin k), bInner B_R u v = bInner B (ψ u).1 (ψ v).1 :=
    fun u v ↦ by
      rw [hψ_apply u, hψ_apply v, bInner_sum_left, bInner_def, cInner_def]
      simp_rw [bInner_smul_left, bInner_sum_right, bInner_smul_right, toEuclideanLin_apply,
        Finset.sum_mul, Finset.mul_sum, B_R, Matrix.of_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  have hBR_herm : B_R.IsHermitian := by
    ext p q; simp only [Matrix.conjTranspose_apply, B_R, Matrix.of_apply, ← starRingEnd_apply]
    exact hHerm _ (b₀ p).2 _ (b₀ q).2
  have hBR_pos : B_R.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hBR_herm fun u hu ↦ by
    let uE : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 u
    have huE : (ψ uE).1 ≠ 0 := fun h0 ↦ hu (congrArg WithLp.ofLp
      (ψ.injective ((Subtype.ext h0).trans (map_zero ψ).symm)))
    rw [(bInner_eq_dotProduct B_R uE uE).symm, hb_eq uE uE]
    have him : (bInner B (ψ uE).1 (ψ uE).1).im = 0 :=
      Complex.conj_eq_iff_im.mp (hHerm _ (ψ uE).2 _ (ψ uE).2)
    rw [show bInner B (ψ uE).1 (ψ uE).1 = ((bInner B (ψ uE).1 (ψ uE).1).re : ℂ) from
      Complex.ext rfl him, Complex.zero_lt_real]
    exact hPos _ (ψ uE).2 huE
  let A_R : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.toEuclideanLin.symm (ψ.symm.toLinearMap ∘ₗ TR ∘ₗ ψ.toLinearMap)
  let A_adj : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.toEuclideanLin.symm (ψ.symm.toLinearMap ∘ₗ T_adj ∘ₗ ψ.toLinearMap)
  have hAR : ∀ u, ψ (Matrix.toEuclideanLin A_R u) = TR (ψ u) := fun u ↦ by simp [A_R]
  have hAadj : ∀ v, ψ (Matrix.toEuclideanLin A_adj v) = T_adj (ψ v) := fun v ↦ by simp [A_adj]
  have hBNorm_R : IsBNormal B_R A_R := (isBNormal_def B_R A_R).mpr ⟨A_adj, fun u v ↦ by
      rw [hb_eq, hb_eq, hAR, hAadj]; exact hAdj (ψ u) (ψ v), by
    apply Matrix.toEuclideanLin.injective; ext1 u
    rw [toEuclideanLin_mul, toEuclideanLin_mul, LinearMap.comp_apply, LinearMap.comp_apply]
    apply ψ.injective; rw [hAR, hAadj, hAadj, hAR]; exact Subtype.ext (hComm (ψ u))⟩
  have hEigBA := (hasCompleteBOrthonormalEigenbasis_iff (B_R * A_R) hBR_pos.isUnit).mpr ⟨hBR_pos,
    by rwa [← Matrix.mul_assoc, inv_mul_eq_one_of_isUnit hBR_pos.isUnit, Matrix.one_mul]⟩
  rw [hasCompleteBOrthonormalEigenbasis_def] at hEigBA; obtain ⟨u, lam, hCompU⟩ := hEigBA
  rw [isCompleteBOrthonormalEigenbasis_def] at hCompU
  rcases hCompU with ⟨hOrthU, _, hSpanU, hEigU⟩; rw [isBOrthonormal_def] at hOrthU
  let e : Fin k → EuclideanSpace ℂ n := fun s ↦ (ψ (u s)).1
  refine ⟨k, e, lam, (isBOrthonormal_def B e).mpr
    ⟨fun s ↦ by dsimp only [e]; rw [← hb_eq]; exact hOrthU.1 s,
      fun s t hst ↦ by dsimp only [e]; rw [← hb_eq]; exact hOrthU.2 hst⟩, ?_, fun s ↦ ?_⟩
  · have hmap : Submodule.span ℂ (Set.range e) =
        Submodule.map (R.subtype ∘ₗ ψ.toLinearMap) (Submodule.span ℂ (Set.range u)) := by
      rw [LinearMap.map_span, ← Set.range_comp]; rfl
    rw [hmap, hSpanU, Submodule.map_top, LinearMap.range_comp, LinearEquiv.range,
      Submodule.map_top, Submodule.range_subtype]
  · have hu_eig := toEuclideanLin_inv_mul_apply_eq hBR_pos.isUnit (hEigU s)
    rw [← Matrix.mul_assoc, inv_mul_eq_one_of_isUnit hBR_pos.isUnit, Matrix.one_mul] at hu_eig
    have he_eig : Matrix.toEuclideanLin (B⁻¹ * L) (e s) = lam s • e s := by
      change (TR (ψ (u s))).1 = lam s • (ψ (u s)).1
      rw [← hAR, hu_eig, map_smul, Submodule.coe_smul]
    have hBhs := congrArg (Matrix.toEuclideanLin B) he_eig
    rwa [← LinearMap.comp_apply, ← toEuclideanLin_mul, ← Matrix.mul_assoc,
      mul_inv_eq_one_of_isUnit hB, Matrix.one_mul, map_smul] at hBhs

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Concrete witness confirming `\mathrm{N}(L)^{\perp_B} \neq \mathrm{R}(L)`,
`\mathfrak{R}(B^{-1} L) \neq \mathrm{R}(L)`, and that `\mathrm{R}(L)` need not be `B`-invariant
when `B` is positive definite but not scalar. -/
theorem bOrthogonal_ker_coupledLaplacian_ne_range_witness :
    ∃ W B : Matrix (Fin 2) (Fin 2) ℂ, W.IsSymm ∧ (∀ s j, 0 ≤ (W s j).re) ∧
      (∀ s j, 0 ≤ (W s j).im) ∧ B.PosDef ∧ (∀ c : ℂ, B ≠ c • 1) ∧
      bOrthogonal B (LinearMap.ker (Matrix.toEuclideanLin (coupledLaplacian W))) ≠
        LinearMap.range (Matrix.toEuclideanLin (coupledLaplacian W)) ∧
      nonzeroRootSubspace (B⁻¹ * coupledLaplacian W) ≠
        LinearMap.range (Matrix.toEuclideanLin (coupledLaplacian W)) ∧
      ¬ ∀ x ∈ LinearMap.range (Matrix.toEuclideanLin (coupledLaplacian W)),
        Matrix.toEuclideanLin B x ∈
          LinearMap.range (Matrix.toEuclideanLin (coupledLaplacian W)) := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun s j ↦ if s = j then 0 else 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
  have hWsymm : W.IsSymm := by ext s j; fin_cases s <;> fin_cases j <;> rfl
  have hWre : ∀ s j, 0 ≤ (W s j).re := by intro s j; fin_cases s <;> fin_cases j <;> simp [W]
  have hWim : ∀ s j, 0 ≤ (W s j).im := by intro s j; fin_cases s <;> fin_cases j <;> simp [W]
  have hBpos : B.PosDef := by rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hBnonscalar : ∀ c : ℂ, B ≠ c • 1 := fun c hc ↦ by
    have h0 := congrFun (congrFun hc 0) 0; have h1 := congrFun (congrFun hc 1) 1
    simp [B] at h0 h1; norm_num [← h0] at h1
  have hrange : ∀ y : EuclideanSpace ℂ (Fin 2),
      y ∈ LinearMap.range (Matrix.toEuclideanLin (coupledLaplacian W)) → y 0 + y 1 = 0 := by
    rintro y ⟨z, rfl⟩
    simp only [toEuclideanLin_apply, Fin.sum_univ_two, coupledLaplacian_apply_same,
      coupledLaplacian_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      coupledLaplacian_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]; simp [W]; ring
  let x₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![2, -1]
  have hx₀_orth :
      x₀ ∈ bOrthogonal B (LinearMap.ker (Matrix.toEuclideanLin (coupledLaplacian W))) :=
    mem_bOrthogonal_iff.mpr fun y hy ↦ by
      rw [LinearMap.mem_ker] at hy
      have hy01 : y 0 = y 1 := (coupledLaplacian_mulVec_eq_zero_iff hWsymm hWre hWim y.ofLp).mp
        (by ext i; simpa [Matrix.toLpLin_apply] using congrFun (congrArg WithLp.ofLp hy) i)
        0 1 (by simp [W])
      rw [bInner_def, cInner_def, Fin.sum_univ_two]; simp [B, x₀, hy01, Matrix.mulVec_diagonal]
  have hne : bOrthogonal B (LinearMap.ker (Matrix.toEuclideanLin (coupledLaplacian W))) ≠
      LinearMap.range (Matrix.toEuclideanLin (coupledLaplacian W)) := fun hEq ↦ by
    have hsum := hrange x₀ (hEq ▸ hx₀_orth); simp [x₀] at hsum; norm_num at hsum
  have hLherm : (coupledLaplacian W).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_coupledLaplacian_eq_conjMatrix hWsymm]
    ext s j; fin_cases s <;> fin_cases j <;> simp [W, Fin.sum_univ_two]
  have hEig : HasCompleteBOrthonormalEigenbasis (coupledLaplacian W) B :=
    (hasCompleteBOrthonormalEigenbasis_iff _ hBpos.isUnit).mpr
      ⟨hBpos, (isBNormal_inv_mul_iff hBpos.isHermitian hBpos.isUnit _).mpr (by rw [hLherm.eq])⟩
  have hroot_ne : nonzeroRootSubspace (B⁻¹ * coupledLaplacian W) ≠
      LinearMap.range (Matrix.toEuclideanLin (coupledLaplacian W)) := by
    rwa [nonzeroRootSubspace_eq_bOrthogonal_ker hBpos hEig]
  have hnoninv : ¬ ∀ x ∈ LinearMap.range (Matrix.toEuclideanLin (coupledLaplacian W)),
      Matrix.toEuclideanLin B x ∈ LinearMap.range (Matrix.toEuclideanLin (coupledLaplacian W)) :=
    fun hinv ↦ by
      have hsum := hrange _ (hinv _ ⟨WithLp.toLp 2 ![1, 0], rfl⟩)
      simp only [toEuclideanLin_apply, Fin.sum_univ_two, coupledLaplacian_apply_same,
        coupledLaplacian_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        coupledLaplacian_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)] at hsum
      simp [W, B] at hsum; norm_num at hsum
  exact ⟨W, B, hWsymm, hWre, hWim, hBpos, hBnonscalar, hne, hroot_ne, hnoninv⟩

/-- Concrete `2 × 2` witness with invertible Hermitian indefinite `B = \mathrm{diag}(1, -2)`
(`¬ B.PosDef`) where `HasRootSubspaceBOrthonormalEigenbasis (coupledLaplacian W) B` holds, showing
that global positive definiteness of `B` is not necessary for a root-subspace `B`-orthonormal
eigenbasis. -/
theorem rootSubspace_bOrthonormalEigenbasis_not_posDef_witness :
    ∃ W B : Matrix (Fin 2) (Fin 2) ℂ,
      W.IsSymm ∧ (∀ s j, 0 ≤ (W s j).re) ∧ (∀ s j, 0 ≤ (W s j).im) ∧
      (supportGraph W).Connected ∧ IsUnit B ∧ B.IsHermitian ∧ ¬ B.PosDef ∧
      HasRootSubspaceBOrthonormalEigenbasis (coupledLaplacian W) B := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun s j ↦ if s = j then 0 else 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -2]
  have hWsymm : W.IsSymm := by ext s j; fin_cases s <;> fin_cases j <;> rfl
  have hWre : ∀ s j, 0 ≤ (W s j).re := by intro s j; fin_cases s <;> fin_cases j <;> simp [W]
  have hWim : ∀ s j, 0 ≤ (W s j).im := by intro s j; fin_cases s <;> fin_cases j <;> simp [W]
  have hadj01 : (supportGraph W).Adj 0 1 := by rw [supportGraph_adj_of_isSymm hWsymm]; simp [W]
  have hConn : (supportGraph W).Connected := ⟨fun u v ↦ by
    fin_cases u <;> fin_cases v
    · exact .rfl
    · exact hadj01.reachable
    · exact hadj01.symm.reachable
    · exact .rfl⟩
  have hBinv_eq : B * Matrix.diagonal ![1, -(1 / 2 : ℂ)] = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num
  have hBu : IsUnit B :=
    ⟨⟨B, Matrix.diagonal ![1, -(1 / 2 : ℂ)], hBinv_eq, mul_eq_one_comm.mp hBinv_eq⟩, rfl⟩
  have hBh : B.IsHermitian := by ext s j; fin_cases s <;> fin_cases j <;> simp [B]
  have hBnotPos : ¬ B.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; push Not; exact ⟨1, by norm_num⟩
  let v₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![2, 1]
  let v₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let c₀ : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hc₀_ne : c₀ ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr two_pos))
  let e : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ c₀ • v₁
  let lam : Fin 1 → ℂ := fun _ ↦ (1 / 2 : ℂ)
  have hv₁_eig : Matrix.toEuclideanLin (coupledLaplacian W) v₁ =
      (1 / 2 : ℂ) • Matrix.toEuclideanLin B v₁ := by
    ext i; fin_cases i <;>
      simp [v₁, W, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hv₀_eig : Matrix.toEuclideanLin (coupledLaplacian W) v₀ =
      (0 : ℂ) • Matrix.toEuclideanLin B v₀ := by
    ext i; fin_cases i <;> simp [v₀, W, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have he_orth : IsBOrthonormal B e := (isBOrthonormal_def B e).mpr ⟨fun s ↦ by
      fin_cases s; dsimp only [e, c₀]
      rw [bInner_smul_left, bInner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hb : bInner B v₁ v₁ = 2 := by
        rw [bInner_def, cInner_def, Fin.sum_univ_two]
        simp only [B, v₁, toEuclideanLin_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, starRingEnd_apply, star_ofNat, star_one]; norm_num
      rw [hb]; push_cast; ring,
    fun s t hst ↦ absurd (Subsingleton.elim s t) hst⟩
  have he_eig : ∀ s : Fin 1, Matrix.toEuclideanLin (coupledLaplacian W) (e s) =
      lam s • Matrix.toEuclideanLin B (e s) := fun s ↦ by
    fin_cases s; dsimp only [e, lam]; rw [map_smul, hv₁_eig, map_smul, smul_comm]
  refine ⟨W, B, hWsymm, hWre, hWim, hConn, hBu, hBh, hBnotPos, 1, e, lam, he_orth, ?_, he_eig⟩
  let T : Module.End ℂ (EuclideanSpace ℂ (Fin 2)) :=
    Matrix.toEuclideanLin (B⁻¹ * coupledLaplacian W)
  have hTv₁ : T v₁ = (1 / 2 : ℂ) • v₁ := toEuclideanLin_inv_mul_apply_eq hBu hv₁_eig
  have hTv₀ : T v₀ = (0 : ℂ) • v₀ := toEuclideanLin_inv_mul_apply_eq hBu hv₀_eig
  rw [nonzeroRootSubspace_def]; refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨s, rfl⟩; fin_cases s
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (1 / 2 : ℂ)
      (Submodule.mem_iSup_of_mem (by norm_num)
        (Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr hTv₁))))
  · refine iSup_le fun μ ↦ iSup_le fun hμ x hx ↦ ?_
    rw [Module.End.mem_maxGenEigenspace T μ x] at hx; rcases hx with ⟨k, hk⟩
    have hx_decomp : x = (x 0 - x 1) • v₁ + (2 * x 1 - x 0) • v₀ := by
      ext i; fin_cases i <;> simp [v₁, v₀] <;> ring
    let S : Module.End ℂ (EuclideanSpace ℂ (Fin 2)) := (T - μ • (1 : Module.End ℂ _)) ^ k
    have hSx : S x = ((x 0 - x 1) * (1 / 2 - μ) ^ k) • v₁ +
        ((2 * x 1 - x 0) * (0 - μ) ^ k) • v₀ := by
      conv_lhs => rw [hx_decomp]
      rw [map_add, map_smul, map_smul, pow_sub_smul_apply_eigenvector T hTv₁ k,
        pow_sub_smul_apply_eigenvector T hTv₀ k, smul_smul, smul_smul]
    rw [hk] at hSx
    have hc0 : (2 * x 1 - x 0) * (-μ) ^ k = 0 := by
      have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) hSx
      have h1 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 1) hSx
      simp [v₁, v₀] at h0 h1; linear_combination h0 - 2 * h1
    have hcoeff0 : 2 * x 1 - x 0 = 0 :=
      (mul_eq_zero.mp hc0).resolve_right (pow_ne_zero k (neg_ne_zero.mpr hμ))
    rw [hx_decomp, hcoeff0, zero_smul, add_zero,
      show v₁ = c₀⁻¹ • e 0 by dsimp only [e]; rw [smul_smul, inv_mul_cancel₀ hc₀_ne, one_smul],
      smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

end Papers.arxiv_2510_26631
