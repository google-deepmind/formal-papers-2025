module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Permutation
   Equivariant Neural Networks for Symmetric Tensors", arXiv:2503.11276 (v2),
   https://arxiv.org/abs/2503.11276v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.PiTensorProduct.Symmetric
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Intertwining
public import Papers.arxiv_2503_11276.Bipartitions
public import Papers.arxiv_2503_11276.OrbitBasis
public import Papers.arxiv_2503_11276.SymRep
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import TauCeti.LinearAlgebra.PiTensorProduct.Basis.Basic

/-!
# Embedding into Tensor Power Space (Unrolling)

This module formalizes Section 6 ("Embedding into Tensor Power Space") of `arXiv:2503.11276`
(`v1`) under standard Lean axioms, constructing the unrolling embedding of
$\Hom_{S_n}(S^k(\mathbb{R}^n), S^l(\mathbb{R}^n))$ into
$\Hom_{S_n}((\mathbb{R}^n)^{\otimes k}, (\mathbb{R}^n)^{\otimes l})$ via the quotient map
$T \mapsto [T]_{S^k}$ (`SymmetricPower.mk`) and the symmetric-subspace embedding
$S^l(\mathbb{R}^n) \hookrightarrow (\mathbb{R}^n)^{\otimes l}$ (`symToTensorMap`).

## Main definitions

- `Papers.arxiv_2503_11276.unrollMatrix`: unrolls a matrix `W` indexed by `Sym (Fin n) l` and
  `Sym (Fin n) k` to a matrix indexed by ordered tuples `Fin l → Fin n` and `Fin k → Fin n`.
- `Papers.arxiv_2503_11276.unrollLinearMap`: embeds linear maps `S^k(ℝ^n) →ₗ[ℝ] S^l(ℝ^n)` into
  linear maps `(ℝ^n)^{⊗ k} →ₗ[ℝ] (ℝ^n)^{⊗ l}`.
- `Papers.arxiv_2503_11276.unrollHom`: restricts `unrollLinearMap` to $S_n$-equivariant maps
  `SymEquivHom n k l →ₗ[ℝ] Representation.IntertwiningMap (symTensorPermRep n k)
  (symTensorPermRep n l)`.
- `Papers.arxiv_2503_11276.symTensorBisymmetricSubmodule`: submodule of $S_n$-equivariant maps
  `(ℝ^n)^{⊗ k} →ₗ[ℝ] (ℝ^n)^{⊗ l}` that are invariant under input index permutations $S_k$ and
  take values in the symmetric subspace `PiTensorProduct.symmetricSubspace ℝ (Fin l) (Fin n → ℝ)`.
- `Papers.arxiv_2503_11276.unrollHomEquiv`: linear equivalence
  `SymEquivHom n k l ≃ₗ[ℝ] symTensorBisymmetricSubmodule n k l`.

## Main results

- `Papers.arxiv_2503_11276.unrollMatrix_comp_perm`,
  `Papers.arxiv_2503_11276.unrollMatrix_comp_sort_perm`,
  `Papers.arxiv_2503_11276.unrollMatrix_injective`,
  `Papers.arxiv_2503_11276.unrollMatrix_perm_eq_iff`: permutation invariance, sorting-permutation
  identity, injectivity, and image characterization of `unrollMatrix`.
- `Papers.arxiv_2503_11276.isPermEquivariant_iff_unrollMatrix_comp`,
  `Papers.arxiv_2503_11276.isPermEquivariant_iff_unrollMatrix_simultaneous_perm`:
  $S_n$-equivariance characterization on unrolled matrices.
- `Papers.arxiv_2503_11276.toMatrix_unrollLinearMap`,
  `Papers.arxiv_2503_11276.unrollLinearMap_coord_eq_sum`,
  `Papers.arxiv_2503_11276.toMatrix_unrollHom`: matrix and coordinate formulas in
  `TauCeti.tensorPowerBasis`.
- `Papers.arxiv_2503_11276.unrollHom_reindex`,
  `Papers.arxiv_2503_11276.unrollHom_mem_symmetricSubspace`: input $S_k$-invariance and output
  $S_l$-symmetry of unrolled equivariant maps.
- `Papers.arxiv_2503_11276.toMatrix_unrollHom_orbitBasisHom`,
  `Papers.arxiv_2503_11276.unrollHom_orbitBasisHom_coord`: unrolled orbit basis matrices and
  tensor coordinate action.
-/

@[expose] public section

open scoped TensorProduct
open Module

namespace Papers.arxiv_2503_11276

open scoped Papers.arxiv_2503_11276

/-! ### Unrolled Matrices and Permutation Characterization -/

/-- Unrolls a matrix `W` indexed by `Sym (Fin n) l × Sym (Fin n) k` into a matrix indexed by
ordered tuples `(Fin l → Fin n) × (Fin k → Fin n)` by forgetting factor orderings via
`Sym.ofFn`. -/
def unrollMatrix {n k l : ℕ} (W : Matrix (Sym (Fin n) l) (Sym (Fin n) k) ℝ) :
    Matrix (Fin l → Fin n) (Fin k → Fin n) ℝ :=
  Matrix.of fun I J => W (Sym.ofFn I) (Sym.ofFn J)

@[simp]
theorem unrollMatrix_apply {n k l : ℕ} (W : Matrix (Sym (Fin n) l) (Sym (Fin n) k) ℝ)
    (I : Fin l → Fin n) (J : Fin k → Fin n) :
    unrollMatrix W I J = W (Sym.ofFn I) (Sym.ofFn J) := rfl

@[simp]
theorem unrollMatrix_zero {n k l : ℕ} :
    unrollMatrix (0 : Matrix (Sym (Fin n) l) (Sym (Fin n) k) ℝ) = 0 := rfl

@[simp]
theorem unrollMatrix_add {n k l : ℕ}
    (W₁ W₂ : Matrix (Sym (Fin n) l) (Sym (Fin n) k) ℝ) :
    unrollMatrix (W₁ + W₂) = unrollMatrix W₁ + unrollMatrix W₂ := rfl

@[simp]
theorem unrollMatrix_smul {n k l : ℕ} (c : ℝ)
    (W : Matrix (Sym (Fin n) l) (Sym (Fin n) k) ℝ) :
    unrollMatrix (c • W) = c • unrollMatrix W := rfl

/-- Unrolled matrices are invariant under arbitrary permutations of the output and input tuple
indices `(I ∘ τ, J ∘ σ)`. -/
theorem unrollMatrix_comp_perm {n k l : ℕ}
    (W : Matrix (Sym (Fin n) l) (Sym (Fin n) k) ℝ)
    (I : Fin l → Fin n) (J : Fin k → Fin n)
    (τ : Equiv.Perm (Fin l)) (σ : Equiv.Perm (Fin k)) :
    unrollMatrix W (I ∘ τ) (J ∘ σ) = unrollMatrix W I J := by
  simp only [unrollMatrix_apply, Sym.ofFn_comp_perm]

/-- The canonical sorting permutation `Tuple.sort I` reorders `I : Fin t → Fin n` into the
canonical ascending representative `symAscFn (Sym.ofFn I)`. -/
theorem comp_tupleSort_eq_symAscFn {n t : ℕ} (I : Fin t → Fin n) :
    I ∘ Tuple.sort I = symAscFn (Sym.ofFn I) := by
  have heq : Sym.ofFn I = Sym.ofFn (symAscFn (Sym.ofFn I)) := (ofFn_symAscFn (Sym.ofFn I)).symm
  obtain ⟨τ, hτ⟩ := Sym.ofFn_eq_ofFn_iff.mp heq
  have hmono : Monotone (I ∘ τ) := by
    rw [hτ]
    exact symAscFn_monotone (Sym.ofFn I)
  exact (Tuple.unique_monotone (Tuple.monotone_sort I) hmono).trans hτ

/-- Any permutation `π` making `I ∘ π` monotone sends `I` to `symAscFn (Sym.ofFn I)`. -/
theorem comp_perm_eq_symAscFn_of_monotone {n t : ℕ} {I : Fin t → Fin n}
    {π : Equiv.Perm (Fin t)} (hπ : Monotone (I ∘ π)) :
    I ∘ π = symAscFn (Sym.ofFn I) :=
  (Tuple.unique_monotone hπ (Tuple.monotone_sort I)).trans (comp_tupleSort_eq_symAscFn I)

/-- For any tuple `I : Fin t → Fin n`, there exists a permutation `π : Equiv.Perm (Fin t)` sending
`I` to its ascending representative `symAscFn (Sym.ofFn I)`. -/
theorem exists_perm_comp_eq_symAscFn {n t : ℕ} (I : Fin t → Fin n) :
    ∃ π : Equiv.Perm (Fin t), I ∘ π = symAscFn (Sym.ofFn I) :=
  ⟨Tuple.sort I, comp_tupleSort_eq_symAscFn I⟩

/-- **Section 6 (entry formula)**: for any permutations `πI` and `πJ` restoring ascending
numerical order in `I` and `J` (i.e., `I ∘ πI = symAscFn (Sym.ofFn I)` and
`J ∘ πJ = symAscFn (Sym.ofFn J)`), the `(I, J)`-entry of `unrollMatrix W` equals the
`(I πI, J πJ)`-entry of `W`. -/
theorem unrollMatrix_comp_sort_perm {n k l : ℕ}
    (W : Matrix (Sym (Fin n) l) (Sym (Fin n) k) ℝ)
    {I : Fin l → Fin n} {J : Fin k → Fin n}
    {πI : Equiv.Perm (Fin l)} {πJ : Equiv.Perm (Fin k)}
    (hI : I ∘ πI = symAscFn (Sym.ofFn I)) (hJ : J ∘ πJ = symAscFn (Sym.ofFn J)) :
    unrollMatrix W I J =
      W ((symEquivAscendingTuple n l).symm ⟨I ∘ πI, hI ▸ symAscFn_monotone (Sym.ofFn I)⟩)
        ((symEquivAscendingTuple n k).symm ⟨J ∘ πJ, hJ ▸ symAscFn_monotone (Sym.ofFn J)⟩) :=
  (unrollMatrix_comp_perm W I J πI πJ).symm

/-- Entry formula of `unrollMatrix W` using the explicit sorting permutations `Tuple.sort I` and
`Tuple.sort J`, viewed in `Sym (Fin n)` and in `AscendingTuple`. -/
theorem unrollMatrix_comp_tupleSort {n k l : ℕ}
    (W : Matrix (Sym (Fin n) l) (Sym (Fin n) k) ℝ)
    (I : Fin l → Fin n) (J : Fin k → Fin n) :
    unrollMatrix W I J = W (Sym.ofFn (I ∘ Tuple.sort I)) (Sym.ofFn (J ∘ Tuple.sort J)) :=
  unrollMatrix_comp_sort_perm W (comp_tupleSort_eq_symAscFn I) (comp_tupleSort_eq_symAscFn J)

/-- `unrollMatrix` matches the ascending-tuple lookup via `symEquivAscendingTuple` and
`Tuple.sort`. -/
theorem unrollMatrix_eq_ascendingTuple {n k l : ℕ}
    (W : Matrix (Sym (Fin n) l) (Sym (Fin n) k) ℝ)
    (I : Fin l → Fin n) (J : Fin k → Fin n) :
    unrollMatrix W I J =
      W ((symEquivAscendingTuple n l).symm ⟨I ∘ Tuple.sort I, Tuple.monotone_sort I⟩)
        ((symEquivAscendingTuple n k).symm ⟨J ∘ Tuple.sort J, Tuple.monotone_sort J⟩) :=
  unrollMatrix_comp_tupleSort W I J

/-- `unrollMatrix` is injective. -/
theorem unrollMatrix_injective {n k l : ℕ} :
    Function.Injective (unrollMatrix (n := n) (k := k) (l := l)) := by
  intro W₁ W₂ h
  ext s t
  obtain ⟨I, rfl⟩ := Sym.ofFn_surjective s
  obtain ⟨J, rfl⟩ := Sym.ofFn_surjective t
  exact congrFun (congrFun h I) J

/-- Image characterization of `unrollMatrix`: a matrix `M` over `(Fin l → Fin n) × (Fin k → Fin n)`
is the unrolling of some `W` over `Sym (Fin n) l × Sym (Fin n) k` if and only if `M` is invariant
under permutations of both row and column tuple coordinates. -/
theorem unrollMatrix_perm_eq_iff {n k l : ℕ}
    (M : Matrix (Fin l → Fin n) (Fin k → Fin n) ℝ) :
    (∃ W : Matrix (Sym (Fin n) l) (Sym (Fin n) k) ℝ, unrollMatrix W = M) ↔
      ∀ (I : Fin l → Fin n) (J : Fin k → Fin n)
        (τ : Equiv.Perm (Fin l)) (σ : Equiv.Perm (Fin k)),
        M (I ∘ τ) (J ∘ σ) = M I J := by
  constructor
  · rintro ⟨W, rfl⟩ I J τ σ
    exact unrollMatrix_comp_perm W I J τ σ
  · intro h
    refine ⟨Matrix.of fun s t => M (symAscFn s) (symAscFn t), ?_⟩
    ext I J
    simp only [unrollMatrix_apply, Matrix.of_apply, ← comp_tupleSort_eq_symAscFn]
    exact h I J (Tuple.sort I) (Tuple.sort J)

/-- $S_n$-equivariance of `f : S^k(ℝ^n) →ₗ[ℝ] S^l(ℝ^n)` is equivalent to invariance of its
unrolled matrix under simultaneous `Equiv.Perm (Fin n)` action on row and column tuples. -/
theorem isPermEquivariant_iff_unrollMatrix_comp {n k l : ℕ}
    (f : Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ)) :
    IsPermEquivariant f ↔
      ∀ (σ : Equiv.Perm (Fin n)) (I : Fin l → Fin n) (J : Fin k → Fin n),
        unrollMatrix (LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l) f)
            (σ ∘ I) (σ ∘ J) =
          unrollMatrix (LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l) f) I J := by
  rw [isPermEquivariant_iff_toMatrix_smul]
  constructor
  · intro h σ I J
    simpa only [unrollMatrix_apply, ← Sym.map_ofFn, ← sym_smul_eq_map] using
      h σ (Sym.ofFn I) (Sym.ofFn J)
  · intro h σ s t
    obtain ⟨I, rfl⟩ := Sym.ofFn_surjective s
    obtain ⟨J, rfl⟩ := Sym.ofFn_surjective t
    simpa only [unrollMatrix_apply, sym_smul_eq_map, Sym.map_ofFn] using h σ I J

/-- $S_n$-equivariance of `f : S^k(ℝ^n) →ₗ[ℝ] S^l(ℝ^n)` is equivalent to invariance of its
unrolled matrix under simultaneous `Fin n`, `Fin l`, and `Fin k` permutations. -/
theorem isPermEquivariant_iff_unrollMatrix_simultaneous_perm {n k l : ℕ}
    (f : Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ)) :
    IsPermEquivariant f ↔
      ∀ (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin l)) (ρ : Equiv.Perm (Fin k))
        (I : Fin l → Fin n) (J : Fin k → Fin n),
        unrollMatrix (LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l) f)
            (σ ∘ I ∘ τ) (σ ∘ J ∘ ρ) =
          unrollMatrix (LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l) f) I J := by
  rw [isPermEquivariant_iff_unrollMatrix_comp]
  constructor
  · intro h σ τ ρ I J
    rw [← Function.comp_assoc (⇑σ) I (⇑τ), ← Function.comp_assoc (⇑σ) J (⇑ρ),
      unrollMatrix_comp_perm _ (σ ∘ I) (σ ∘ J) τ ρ]
    exact h σ I J
  · intro h σ I J
    simpa using h σ 1 1 I J

/-- A matrix `M : Matrix (Fin l → Fin n) (Fin k → Fin n) ℝ` is the unrolled matrix of an
$S_n$-equivariant linear map `f : SymEquivHom n k l` if and only if `M` is invariant under
simultaneous `Fin n`, `Fin l`, and `Fin k` permutations. -/
theorem exists_symEquivHom_unrollMatrix_eq_iff {n k l : ℕ}
    (M : Matrix (Fin l → Fin n) (Fin k → Fin n) ℝ) :
    (∃ f : SymEquivHom n k l,
        unrollMatrix (LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l) f.toLinearMap) =
          M) ↔
      ∀ (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin l)) (ρ : Equiv.Perm (Fin k))
        (I : Fin l → Fin n) (J : Fin k → Fin n),
        M (σ ∘ I ∘ τ) (σ ∘ J ∘ ρ) = M I J := by
  constructor
  · rintro ⟨f, rfl⟩
    exact (isPermEquivariant_iff_unrollMatrix_simultaneous_perm f.toLinearMap).mp
      fun σ v => LinearMap.congr_fun (f.isIntertwining' σ) v
  · intro h
    have hperm : ∃ W : Matrix (Sym (Fin n) l) (Sym (Fin n) k) ℝ, unrollMatrix W = M := by
      rw [unrollMatrix_perm_eq_iff]
      intro I J τ ρ
      simpa using h 1 τ ρ I J
    obtain ⟨W, hW⟩ := hperm
    let f₀ := Matrix.toLin (symStdBasis n k) (symStdBasis n l) W
    have hf₀ : IsPermEquivariant f₀ := by
      rw [isPermEquivariant_iff_unrollMatrix_simultaneous_perm]
      simp only [f₀, LinearMap.toMatrix_toLin, hW]
      exact h
    refine ⟨⟨f₀, fun σ => LinearMap.ext fun v => hf₀ σ v⟩, ?_⟩
    simpa [f₀] using hW

/-! ### Unrolled Linear Maps and Equivariant Hom Spaces -/

/-- The quotient map `SymmetricPower.mk` sends the monomial basis tensor at `J` to the standard
symmetric basis vector at `Sym.ofFn J`. -/
theorem mk_tensorPowerBasis (n k : ℕ) (J : Fin k → Fin n) :
    SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ) (TauCeti.tensorPowerBasis ℝ n k J) =
      symStdBasis n k (Sym.ofFn J) := by
  rw [TauCeti.tensorPowerBasis_apply, symStdBasis_ofFn]
  rfl

/-- The orbit-indicator map `symToTensorMap n l` is injective. -/
theorem symToTensorMap_injective (n l : ℕ) :
    Function.Injective (symToTensorMap n l) := by
  intro v₁ v₂ h
  exact (symToTensorEmbed n l).injective (Subtype.ext h)

/-- Unrolling linear maps `S^k(ℝ^n) →ₗ[ℝ] S^l(ℝ^n)` to `(ℝ^n)^{⊗ k} →ₗ[ℝ] (ℝ^n)^{⊗ l}` via
`symToTensorMap n l ∘ₗ f ∘ₗ SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ)`. -/
noncomputable def unrollLinearMap (n k l : ℕ) :
    (Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ)) →ₗ[ℝ]
      ((⨂[ℝ] _ : Fin k, Fin n → ℝ) →ₗ[ℝ] (⨂[ℝ] _ : Fin l, Fin n → ℝ)) where
  toFun f := symToTensorMap n l ∘ₗ f ∘ₗ SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ)
  map_add' f₁ f₂ := LinearMap.ext fun T => by simp [map_add]
  map_smul' c f := LinearMap.ext fun T => by simp [map_smul]

@[simp]
theorem unrollLinearMap_apply (n k l : ℕ)
    (f : Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ))
    (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) :
    unrollLinearMap n k l f T =
      symToTensorMap n l (f (SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ) T)) := rfl

/-- The matrix of `unrollLinearMap n k l f` in the monomial tensor-power bases is
`unrollMatrix` of the matrix of `f` in the standard symmetric-power bases. -/
@[simp]
theorem toMatrix_unrollLinearMap (n k l : ℕ)
    (f : Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ)) :
    LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l)
        (unrollLinearMap n k l f) =
      unrollMatrix (LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l) f) := by
  ext I J
  rw [LinearMap.toMatrix_apply, unrollLinearMap_apply, mk_tensorPowerBasis,
    repr_symToTensorMap, ← LinearMap.toMatrix_apply (symStdBasis n k) (symStdBasis n l),
    unrollMatrix_apply]

/-- Explicit coordinate formula for `(unrollLinearMap n k l f) T` in `TauCeti.tensorPowerBasis`.
-/
theorem unrollLinearMap_coord_eq_sum (n k l : ℕ)
    (f : Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ))
    (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) (I : Fin l → Fin n) :
    (TauCeti.tensorPowerBasis ℝ n l).repr (unrollLinearMap n k l f T) I =
      ∑ J : Fin k → Fin n,
        LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l) f (Sym.ofFn I) (Sym.ofFn J) *
          (TauCeti.tensorPowerBasis ℝ n k).repr T J := by
  rw [← LinearMap.toMatrix_mulVec_repr (TauCeti.tensorPowerBasis ℝ n k)
      (TauCeti.tensorPowerBasis ℝ n l),
    toMatrix_unrollLinearMap, Matrix.mulVec_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Matrix.row_apply, unrollMatrix_apply]

/-- `unrollLinearMap n k l` is injective. -/
theorem unrollLinearMap_injective (n k l : ℕ) :
    Function.Injective (unrollLinearMap n k l) := by
  intro f₁ f₂ h
  have hmat := congrArg
    (LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l)) h
  rw [toMatrix_unrollLinearMap, toMatrix_unrollLinearMap] at hmat
  exact (LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l)).injective
    (unrollMatrix_injective hmat)

/-- `unrollLinearMap` preserves $S_n$-intertwining from `symPermRep` to `symTensorPermRep`. -/
theorem unrollLinearMap_isIntertwining {n k l : ℕ}
    {f : Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ)}
    (hf : Representation.IsIntertwiningMap (symPermRep n k) (symPermRep n l) f) :
    Representation.IsIntertwiningMap (symTensorPermRep n k) (symTensorPermRep n l)
      (unrollLinearMap n k l f) := by
  refine ⟨fun σ T => ?_⟩
  rw [unrollLinearMap_apply, mk_symTensorPermRep, hf.isIntertwining,
    ← symToTensorMap_equivariant, unrollLinearMap_apply]

/-- `unrollLinearMap n k l f` intertwines `symTensorPermRep n k` and `symTensorPermRep n l` if and
only if `f` intertwines `symPermRep n k` and `symPermRep n l`. -/
theorem isIntertwiningMap_unrollLinearMap_iff {n k l : ℕ}
    (f : Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ)) :
    Representation.IsIntertwiningMap (symTensorPermRep n k) (symTensorPermRep n l)
        (unrollLinearMap n k l f) ↔
      Representation.IsIntertwiningMap (symPermRep n k) (symPermRep n l) f := by
  refine ⟨fun hf => ⟨fun σ v => ?_⟩, unrollLinearMap_isIntertwining⟩
  have hsurj : Function.Surjective (SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ)) :=
    LinearMap.range_eq_top.mp (SymmetricPower.range_mk ℝ (Fin k) (Fin n → ℝ))
  obtain ⟨T, rfl⟩ := hsurj v
  apply symToTensorMap_injective n l
  have h1 := hf.isIntertwining σ T
  rw [unrollLinearMap_apply, mk_symTensorPermRep, unrollLinearMap_apply,
    symToTensorMap_equivariant] at h1
  exact h1

/-- `unrollLinearMap n k l f` is an $S_n$-intertwining map if and only if `f` is
`IsPermEquivariant`. -/
theorem unrollLinearMap_isPermEquivariant_iff {n k l : ℕ}
    (f : Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ)) :
    Representation.IsIntertwiningMap (symTensorPermRep n k) (symTensorPermRep n l)
        (unrollLinearMap n k l f) ↔
      IsPermEquivariant f :=
  (isIntertwiningMap_unrollLinearMap_iff f).trans
    (isPermEquivariant_iff_isIntertwiningMap f).symm

/-- Unrolling embedding of $S_n$-equivariant maps `SymEquivHom n k l` into $S_n$-intertwining
maps `(ℝ^n)^{⊗ k} →ₗ[ℝ] (ℝ^n)^{⊗ l}`. -/
noncomputable def unrollHom (n k l : ℕ) :
    SymEquivHom n k l →ₗ[ℝ]
      Representation.IntertwiningMap (symTensorPermRep n k) (symTensorPermRep n l) where
  toFun f :=
    { toLinearMap := unrollLinearMap n k l f.toLinearMap
      isIntertwining' := fun σ => LinearMap.ext fun T =>
        (unrollLinearMap_isIntertwining
          ⟨fun τ v => LinearMap.congr_fun (f.isIntertwining' τ) v⟩).isIntertwining σ T }
  map_add' _ _ := Representation.IntertwiningMap.ext (map_add (unrollLinearMap n k l) _ _)
  map_smul' c _ := Representation.IntertwiningMap.ext (map_smul (unrollLinearMap n k l) c _)

@[simp]
theorem unrollHom_toLinearMap (n k l : ℕ) (f : SymEquivHom n k l) :
    (unrollHom n k l f).toLinearMap = unrollLinearMap n k l f.toLinearMap := rfl

@[simp]
theorem unrollHom_apply (n k l : ℕ) (f : SymEquivHom n k l)
    (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) :
    unrollHom n k l f T =
      symToTensorMap n l (f (SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ) T)) := rfl

/-- The matrix of `(unrollHom n k l f).toLinearMap` in `TauCeti.tensorPowerBasis` is
`unrollMatrix` of the matrix of `f.toLinearMap` in `symStdBasis`. -/
theorem toMatrix_unrollHom (n k l : ℕ) (f : SymEquivHom n k l) :
    LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l)
        (unrollHom n k l f).toLinearMap =
      unrollMatrix (LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l) f.toLinearMap) :=
  toMatrix_unrollLinearMap n k l f.toLinearMap

/-- `unrollHom n k l` is injective. -/
theorem unrollHom_injective (n k l : ℕ) :
    Function.Injective (unrollHom n k l) := by
  intro f₁ f₂ h
  exact Representation.IntertwiningMap.ext
    (unrollLinearMap_injective n k l (congrArg Representation.IntertwiningMap.toLinearMap h))

/-! ### Symmetry Subspace Characterization of Unrolled Equivariant Maps -/

/-- Reindexing tensor factors by `τ : Equiv.Perm (Fin k)` does not change the image in the
symmetric power quotient `Sym[ℝ]^k(Fin n → ℝ)`. -/
@[simp]
theorem mk_reindex (n k : ℕ) (τ : Equiv.Perm (Fin k)) (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) :
    SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ)
        (PiTensorProduct.reindex ℝ (fun _ : Fin k => Fin n → ℝ) τ T) =
      SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ) T := by
  have hcomp :
      SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ) ∘ₗ
          (PiTensorProduct.reindex ℝ (fun _ : Fin k => Fin n → ℝ) τ).toLinearMap =
        SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun m => ?_)
    have hmk (u : Fin k → Fin n → ℝ) :
        SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ) (⨂ₜ[ℝ] i, u i) = ⨂ₛ[ℝ] i, u i := rfl
    simp [PiTensorProduct.reindex_tprod, hmk, SymmetricPower.tprod_equiv]
  exact LinearMap.congr_fun hcomp T

/-- Input $S_k$-invariance for `unrollLinearMap`. -/
theorem unrollLinearMap_reindex (n k l : ℕ)
    (f : Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ))
    (τ : Equiv.Perm (Fin k)) (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) :
    unrollLinearMap n k l f (PiTensorProduct.reindex ℝ (fun _ : Fin k => Fin n → ℝ) τ T) =
      unrollLinearMap n k l f T := by
  rw [unrollLinearMap_apply, mk_reindex, unrollLinearMap_apply]

/-- Input $S_k$-invariance for `unrollHom`: unrolled equivariant maps are invariant under
arbitrary permutations of the input tensor indices. -/
theorem unrollHom_reindex (n k l : ℕ) (f : SymEquivHom n k l)
    (τ : Equiv.Perm (Fin k)) (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) :
    unrollHom n k l f (PiTensorProduct.reindex ℝ (fun _ : Fin k => Fin n → ℝ) τ T) =
      unrollHom n k l f T :=
  unrollLinearMap_reindex n k l f.toLinearMap τ T

/-- Permuting output tensor indices fixes `symToTensorMap n l v`. -/
@[simp]
theorem reindex_symToTensorMap (n l : ℕ) (ρ : Equiv.Perm (Fin l))
    (v : Sym[ℝ]^l(Fin n → ℝ)) :
    PiTensorProduct.reindex ℝ (fun _ : Fin l => Fin n → ℝ) ρ (symToTensorMap n l v) =
      symToTensorMap n l v :=
  PiTensorProduct.mem_symmetricSubspace_iff.mp (symToTensorMap_mem_symmetricSubspace n l v) ρ

/-- Output $S_l$-symmetry for `unrollHom`: unrolled equivariant maps land inside
`PiTensorProduct.symmetricSubspace ℝ (Fin l) (Fin n → ℝ)`. -/
theorem unrollHom_mem_symmetricSubspace (n k l : ℕ) (f : SymEquivHom n k l)
    (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) :
    unrollHom n k l f T ∈ PiTensorProduct.symmetricSubspace ℝ (Fin l) (Fin n → ℝ) :=
  symToTensorMap_mem_symmetricSubspace n l _

/-- Output $S_l$-invariance for `unrollHom`: permuting output tensor indices fixes
`unrollHom n k l f T`. -/
theorem reindex_unrollHom_apply (n k l : ℕ) (f : SymEquivHom n k l)
    (ρ : Equiv.Perm (Fin l)) (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) :
    PiTensorProduct.reindex ℝ (fun _ : Fin l => Fin n → ℝ) ρ (unrollHom n k l f T) =
      unrollHom n k l f T :=
  PiTensorProduct.mem_symmetricSubspace_iff.mp (unrollHom_mem_symmetricSubspace n k l f T) ρ

/-- Submodule of $S_n$-intertwining linear maps `(ℝ^n)^{⊗ k} →ₗ[ℝ] (ℝ^n)^{⊗ l}` that are
input-$S_k$-invariant (`g (reindex τ T) = g T`) and output-$S_l$-symmetric (`g T ∈
symmetricSubspace ℝ (Fin l) (Fin n → ℝ)`). -/
noncomputable def symTensorBisymmetricSubmodule (n k l : ℕ) :
    Submodule ℝ (Representation.IntertwiningMap (symTensorPermRep n k) (symTensorPermRep n l)) where
  carrier :=
    {g | (∀ τ : Equiv.Perm (Fin k),
        g.toLinearMap ∘ₗ
          (PiTensorProduct.reindex ℝ (fun _ : Fin k => Fin n → ℝ) τ).toLinearMap =
            g.toLinearMap) ∧
      ∀ T : ⨂[ℝ] _ : Fin k, Fin n → ℝ,
        g T ∈ PiTensorProduct.symmetricSubspace ℝ (Fin l) (Fin n → ℝ)}
  zero_mem' := ⟨fun _ => LinearMap.ext fun _ => by simp, fun _ => by simp⟩
  add_mem' {g h} hg hh :=
    ⟨fun τ => LinearMap.ext fun T => by
      have hg' := LinearMap.congr_fun (hg.1 τ) T
      have hh' := LinearMap.congr_fun (hh.1 τ) T
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        Representation.IntertwiningMap.coe_toLinearMap,
        Representation.IntertwiningMap.coe_add, Pi.add_apply] at hg' hh' ⊢
      rw [hg', hh'],
     fun T => Submodule.add_mem _ (hg.2 T) (hh.2 T)⟩
  smul_mem' c {g} hg :=
    ⟨fun τ => LinearMap.ext fun T => by
      have hg' := LinearMap.congr_fun (hg.1 τ) T
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        Representation.IntertwiningMap.coe_toLinearMap,
        Representation.IntertwiningMap.coe_smul, Pi.smul_apply] at hg' ⊢
      exact congrArg (c • ·) hg',
     fun T => Submodule.smul_mem _ c (hg.2 T)⟩

/-- Membership characterization of `symTensorBisymmetricSubmodule`. -/
@[simp]
theorem mem_symTensorBisymmetricSubmodule_iff {n k l : ℕ}
    {g : Representation.IntertwiningMap (symTensorPermRep n k) (symTensorPermRep n l)} :
    g ∈ symTensorBisymmetricSubmodule n k l ↔
      (∀ (τ : Equiv.Perm (Fin k)) (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ),
        g (PiTensorProduct.reindex ℝ (fun _ : Fin k => Fin n → ℝ) τ T) = g T) ∧
      (∀ T : ⨂[ℝ] _ : Fin k, Fin n → ℝ,
        g T ∈ PiTensorProduct.symmetricSubspace ℝ (Fin l) (Fin n → ℝ)) := by
  change ((∀ τ : Equiv.Perm (Fin k),
      g.toLinearMap ∘ₗ
        (PiTensorProduct.reindex ℝ (fun _ : Fin k => Fin n → ℝ) τ).toLinearMap =
          g.toLinearMap) ∧
      ∀ T : ⨂[ℝ] _ : Fin k, Fin n → ℝ,
        g T ∈ PiTensorProduct.symmetricSubspace ℝ (Fin l) (Fin n → ℝ)) ↔ _
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h τ T
    exact LinearMap.congr_fun (h τ) T
  · intro h τ
    exact LinearMap.ext (h τ)

/-- Equivalent input-$S_k$ / output-$S_l$ reindexing characterization of
`symTensorBisymmetricSubmodule`. -/
theorem mem_symTensorBisymmetricSubmodule_iff_reindex {n k l : ℕ}
    {g : Representation.IntertwiningMap (symTensorPermRep n k) (symTensorPermRep n l)} :
    g ∈ symTensorBisymmetricSubmodule n k l ↔
      (∀ (τ : Equiv.Perm (Fin k)) (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ),
        g (PiTensorProduct.reindex ℝ (fun _ : Fin k => Fin n → ℝ) τ T) = g T) ∧
      (∀ (ρ : Equiv.Perm (Fin l)) (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ),
        PiTensorProduct.reindex ℝ (fun _ : Fin l => Fin n → ℝ) ρ (g T) = g T) := by
  rw [mem_symTensorBisymmetricSubmodule_iff]
  refine and_congr Iff.rfl ?_
  simp only [PiTensorProduct.mem_symmetricSubspace_iff]
  exact ⟨fun h ρ T => h T ρ, fun h T ρ => h ρ T⟩

private theorem coe_symSubspaceRep_apply (n l : ℕ) (σ : Equiv.Perm (Fin n))
    (y : PiTensorProduct.symmetricSubspace ℝ (Fin l) (Fin n → ℝ)) :
    (symSubspaceRep n l σ y : ⨂[ℝ] _ : Fin l, Fin n → ℝ) = symTensorPermRep n l σ y.1 := rfl

/-- Canonical linear equivalence identifying `S_k`-invariant intertwining maps into
`symPermRep n l` with bisymmetric intertwining maps into `symTensorPermRep n l` via
`symToTensorRepEquiv n l`. -/
noncomputable def symTensorInvariantSymEquivBisymmetric (n k l : ℕ) :
    symTensorInvariantSubmodule n k (symPermRep n l) ≃ₗ[ℝ]
      symTensorBisymmetricSubmodule n k l where
  toFun φ :=
    ⟨{ toLinearMap :=
        (PiTensorProduct.symmetricSubspace ℝ (Fin l) (Fin n → ℝ)).subtype ∘ₗ
          (symToTensorRepEquiv n l).toLinearMap ∘ₗ φ.1.toLinearMap
       isIntertwining' := fun σ => LinearMap.ext fun T => by
         have hφ := LinearMap.congr_fun (φ.1.isIntertwining' σ) T
         have he := LinearMap.congr_fun ((symToTensorRepEquiv n l).isIntertwining' σ) (φ.1 T)
         simp only [LinearMap.comp_apply, Submodule.coe_subtype,
           Representation.IntertwiningMap.coe_toLinearMap] at hφ he ⊢
         rw [hφ, he, coe_symSubspaceRep_apply] },
     (mem_symTensorBisymmetricSubmodule_iff).mpr
       ⟨fun τ T => by
          have h := LinearMap.congr_fun (φ.2 τ) T
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
            Representation.IntertwiningMap.coe_toLinearMap] at h ⊢
          change ((symToTensorRepEquiv n l) (φ.1 (PiTensorProduct.reindex ℝ
            (fun _ : Fin k => Fin n → ℝ) τ T))).1 = ((symToTensorRepEquiv n l) (φ.1 T)).1
          rw [h],
        fun T => ((symToTensorRepEquiv n l) (φ.1 T)).2⟩⟩
  map_add' _ _ := Subtype.ext (Representation.IntertwiningMap.ext (LinearMap.ext fun T => by
    simp only [LinearMap.comp_apply, Submodule.coe_subtype,
      Representation.IntertwiningMap.coe_toLinearMap, Representation.IntertwiningMap.coe_add,
      Submodule.coe_add, Pi.add_apply, map_add]
    rfl))
  map_smul' c _ := Subtype.ext (Representation.IntertwiningMap.ext (LinearMap.ext fun T => by
    simp only [LinearMap.comp_apply, Submodule.coe_subtype,
      Representation.IntertwiningMap.coe_toLinearMap, Representation.IntertwiningMap.coe_smul,
      Submodule.coe_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
    rfl))
  invFun g :=
    let gSub :
        (⨂[ℝ] _ : Fin k, Fin n → ℝ) →ₗ[ℝ]
          PiTensorProduct.symmetricSubspace ℝ (Fin l) (Fin n → ℝ) :=
      LinearMap.codRestrict (PiTensorProduct.symmetricSubspace ℝ (Fin l) (Fin n → ℝ))
        g.1.toLinearMap ((mem_symTensorBisymmetricSubmodule_iff).mp g.2).2
    ⟨{ toLinearMap := (symToTensorRepEquiv n l).symm.toLinearMap ∘ₗ gSub
       isIntertwining' := fun σ => LinearMap.ext fun T => by
         have hg := LinearMap.congr_fun (g.1.isIntertwining' σ) T
         have hgSub : gSub (symTensorPermRep n k σ T) = symSubspaceRep n l σ (gSub T) :=
           Subtype.ext (by simpa [gSub, coe_symSubspaceRep_apply] using hg)
         have he := LinearMap.congr_fun
           ((symToTensorRepEquiv n l).symm.isIntertwining' σ) (gSub T)
         simp only [LinearMap.comp_apply,
           Representation.IntertwiningMap.coe_toLinearMap] at he ⊢
         rw [hgSub, he] },
     fun τ => LinearMap.ext fun T => by
       have hτ := ((mem_symTensorBisymmetricSubmodule_iff).mp g.2).1 τ T
       have hgSub : gSub (PiTensorProduct.reindex ℝ (fun _ : Fin k => Fin n → ℝ) τ T) = gSub T :=
         Subtype.ext hτ
       simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
         Representation.IntertwiningMap.coe_toLinearMap]
       exact congrArg (symToTensorRepEquiv n l).symm hgSub⟩
  left_inv φ := Subtype.ext (Representation.IntertwiningMap.ext (LinearMap.ext fun T => by
    simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap]
    change (symToTensorRepEquiv n l).symm
        ⟨((symToTensorRepEquiv n l) (φ.1 T)).1, ((symToTensorRepEquiv n l) (φ.1 T)).2⟩ =
      φ.1 T
    exact (symToTensorRepEquiv n l).toLinearEquiv.symm_apply_apply (φ.1 T)))
  right_inv g := Subtype.ext (Representation.IntertwiningMap.ext (LinearMap.ext fun T => by
    simp only [LinearMap.comp_apply, Submodule.coe_subtype,
      Representation.IntertwiningMap.coe_toLinearMap]
    exact congrArg Subtype.val
      ((symToTensorRepEquiv n l).toLinearEquiv.apply_symm_apply
        ⟨g.1 T, ((mem_symTensorBisymmetricSubmodule_iff).mp g.2).2 T⟩)))

/-- **Section 6 equivalence**: `SymEquivHom n k l` identifies linearly and bijectively with
$S_n$-equivariant maps `(ℝ^n)^{⊗ k} →ₗ[ℝ] (ℝ^n)^{⊗ l}` that are invariant under input index
permutations and map into `PiTensorProduct.symmetricSubspace ℝ (Fin l) (Fin n → ℝ)`. -/
noncomputable def unrollHomEquiv (n k l : ℕ) :
    SymEquivHom n k l ≃ₗ[ℝ] symTensorBisymmetricSubmodule n k l :=
  (symTensorFactorEquiv (symPermRep n l)).symm.trans
    (symTensorInvariantSymEquivBisymmetric n k l)

/-- Coercing `unrollHomEquiv n k l f` to `IntertwiningMap` recovers `unrollHom n k l f`. -/
@[simp]
theorem unrollHomEquiv_apply_coe (n k l : ℕ) (f : SymEquivHom n k l) :
    (unrollHomEquiv n k l f :
      Representation.IntertwiningMap (symTensorPermRep n k) (symTensorPermRep n l)) =
      unrollHom n k l f := by
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun T => ?_)
  rfl

/-- `unrollHom n k l f` belongs to `symTensorBisymmetricSubmodule n k l`. -/
theorem unrollHom_mem_symTensorBisymmetricSubmodule (n k l : ℕ) (f : SymEquivHom n k l) :
    unrollHom n k l f ∈ symTensorBisymmetricSubmodule n k l := by
  rw [← unrollHomEquiv_apply_coe]
  exact (unrollHomEquiv n k l f).2

/-- Dimension of `symTensorBisymmetricSubmodule n k l` equals `pBounded n k l`. -/
theorem finrank_symTensorBisymmetricSubmodule (n k l : ℕ) :
    Module.finrank ℝ (symTensorBisymmetricSubmodule n k l) = pBounded n k l := by
  rw [← (unrollHomEquiv n k l).finrank_eq, finrank_symEquivHom]

/-! ### Unrolled Orbit Basis Elements and Tensor Coordinate Action -/

/-- **Section 6 (unrolled orbit basis matrix)**: the `(I, J)`-entry of the unrolled orbit basis
element `X_π` in `TauCeti.tensorPowerBasis` is `1` if `orbitBipartition (Sym.ofFn I, Sym.ofFn J)
= π.1` and `0` otherwise. -/
theorem toMatrix_unrollHom_orbitBasisHom (n k l : ℕ)
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (I : Fin l → Fin n) (J : Fin k → Fin n) :
    LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l)
        (unrollHom n k l (orbitBasisHom n k l π)).toLinearMap I J =
      if orbitBipartition (Sym.ofFn I, Sym.ofFn J) = π.1 then 1 else 0 := by
  rw [toMatrix_unrollHom, unrollMatrix_apply, toMatrix_orbitBasisHom]

/-- Explicit coordinate formula for the action of the unrolled orbit basis element `X_π` on a
tensor `T : ⨂[ℝ] _ : Fin k, Fin n → ℝ` at output index `I : Fin l → Fin n`. -/
theorem unrollHom_orbitBasisHom_coord (n k l : ℕ)
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) (I : Fin l → Fin n) :
    (TauCeti.tensorPowerBasis ℝ n l).repr (unrollHom n k l (orbitBasisHom n k l π) T) I =
      ∑ J ∈ Finset.univ.filter (fun J : Fin k → Fin n =>
          orbitBipartition (Sym.ofFn I, Sym.ofFn J) = π.1),
        (TauCeti.tensorPowerBasis ℝ n k).repr T J := by
  change (TauCeti.tensorPowerBasis ℝ n l).repr
      (unrollLinearMap n k l (orbitBasisHom n k l π).toLinearMap T) I = _
  rw [unrollLinearMap_coord_eq_sum]
  simp only [toMatrix_orbitBasisHom, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]

/-- Indicator-sum variant of `unrollHom_orbitBasisHom_coord`. -/
theorem unrollHom_orbitBasisHom_coord_ite (n k l : ℕ)
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) (I : Fin l → Fin n) :
    (TauCeti.tensorPowerBasis ℝ n l).repr (unrollHom n k l (orbitBasisHom n k l π) T) I =
      ∑ J : Fin k → Fin n,
        if orbitBipartition (Sym.ofFn I, Sym.ofFn J) = π.1 then
          (TauCeti.tensorPowerBasis ℝ n k).repr T J
        else 0 := by
  rw [unrollHom_orbitBasisHom_coord, Finset.sum_filter]

/-- Action of an unrolled orbit basis element `X_π` on a monomial tensor-power basis vector. -/
theorem unrollHom_orbitBasisHom_tensorPowerBasis (n k l : ℕ)
    (π : {π : Bipartition k l // π.parts.card ≤ n}) (J : Fin k → Fin n) :
    unrollHom n k l (orbitBasisHom n k l π) (TauCeti.tensorPowerBasis ℝ n k J) =
      ∑ I ∈ Finset.univ.filter (fun I : Fin l → Fin n =>
          orbitBipartition (Sym.ofFn I, Sym.ofFn J) = π.1),
        TauCeti.tensorPowerBasis ℝ n l I := by
  refine (TauCeti.tensorPowerBasis ℝ n l).repr.injective ?_
  refine Finsupp.ext fun I => ?_
  rw [unrollHom_orbitBasisHom_coord_ite]
  simp only [Basis.repr_self, Finsupp.single_apply, map_sum, Finsupp.coe_finsetSum,
    Finset.sum_apply]
  have hL :
      (∑ J' : Fin k → Fin n,
        if orbitBipartition (Sym.ofFn I, Sym.ofFn J') = π.1 then
          if J = J' then (1 : ℝ) else 0
        else 0) =
      if orbitBipartition (Sym.ofFn I, Sym.ofFn J) = π.1 then 1 else 0 := by
    rw [Finset.sum_eq_single J]
    · simp
    · intro J' _ hJ'
      simp [Ne.symm hJ']
    · intro hmem
      exact absurd (Finset.mem_univ J) hmem
  have hR :
      (∑ I' ∈ Finset.univ.filter (fun I' : Fin l → Fin n =>
          orbitBipartition (Sym.ofFn I', Sym.ofFn J) = π.1),
        if I' = I then (1 : ℝ) else 0) =
      if orbitBipartition (Sym.ofFn I, Sym.ofFn J) = π.1 then 1 else 0 := by
    simp [Finset.sum_ite_eq', Finset.mem_filter]
  rw [hL, hR]

/-- Orbit-basis expansion of any unrolled $S_n$-equivariant map `unrollHom n k l f`. -/
theorem unrollHom_eq_sum_orbitBasis {n k l : ℕ} (f : SymEquivHom n k l) :
    unrollHom n k l f =
      ∑ π : {π : Bipartition k l // π.parts.card ≤ n},
        (orbitBasisHom n k l).repr f π • unrollHom n k l (orbitBasisHom n k l π) := by
  conv_lhs => rw [← (orbitBasisHom n k l).sum_repr f]
  simp only [map_sum, map_smul]

end Papers.arxiv_2503_11276
