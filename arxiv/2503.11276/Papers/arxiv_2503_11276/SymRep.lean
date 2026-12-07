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
public import Mathlib.RepresentationTheory.Intertwining
public import Papers.arxiv_2503_11276.Bipartitions
public import TauCeti.LinearAlgebra.SymmetricPower.Basis
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
public import TauCeti.RepresentationTheory.SymmetricPower

import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Sym.Card
import TauCeti.LinearAlgebra.SymmetricPower.Coordinates

/-!
# Symmetric Powers of $\mathbb{R}^n$, Representations, and Equivariant Hom Spaces

This module formalizes Section 3 and Proposition `\ref{linearsymmchar}` (Appendix A) of
`arXiv:2503.11276` (`v1`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- `permStdRep` on `Fin n → ℝ`,
- `symPermRep` ($\rho_k^S$) on `Sym[ℝ]^k(Fin n → ℝ)`,
- `symStdBasis` ($\{e_I\}_{I \in S[n]^k}$), stars-and-bars dimension `card_sym_eq_choose` /
  `card_ascendingTuple` / `finrank_symPower`,
- ascending-tuple bijection `symEquivAscendingTuple : Sym (Fin n) k ≃ AscendingTuple n k`,
- equivariant linear maps `SymEquivHom n k l` ($\Hom_{S_n}(S^k(\mathbb{R}^n), S^l(\mathbb{R}^n))$),
- `symToTensorEmbed` mapping `Sym[ℝ]^k(Fin n → ℝ)` into
  `PiTensorProduct.symmetricSubspace ℝ (Fin k) (Fin n → ℝ)`,
  and `symTensorPermRep` / `symSubspaceRep`, plus the scalar and vector characterizations of
  Proposition `\ref{linearsymmchar}`.

## Main definitions

- `Papers.arxiv_2503_11276.AscendingTuple`: non-decreasing tuples `Fin k → Fin n`.
- `Papers.arxiv_2503_11276.symEquivAscendingTuple`:
  bijection `Sym (Fin n) k ≃ AscendingTuple n k`.
- `Papers.arxiv_2503_11276.permStdRep`, `Papers.arxiv_2503_11276.symPermRep`: $S_n$-actions on
  $\mathbb{R}^n$ and $S^k(\mathbb{R}^n)$.
- `Papers.arxiv_2503_11276.symStdBasis`: basis `Sym (Fin n) k` of `Sym[ℝ]^k(Fin n → ℝ)`.
- `Papers.arxiv_2503_11276.SymEquivHom`:
  `Representation.IntertwiningMap (symPermRep n k) (symPermRep n l)`.
- `Papers.arxiv_2503_11276.symToTensorMap`, `Papers.arxiv_2503_11276.symToTensorEmbed`:
  $S_n$-equivariant orbit-indicator embedding into `PiTensorProduct.symmetricSubspace`.

## Main results

- `Papers.arxiv_2503_11276.card_sym_eq_choose`,
  `Papers.arxiv_2503_11276.card_ascendingTuple`,
  `Papers.arxiv_2503_11276.finrank_symPower`: dimension $\binom{k + n - 1}{k}$.
- `Papers.arxiv_2503_11276.symPermRep_symStdBasis`: $\rho_k^S(\sigma)(e_I) = e_{\sigma \cdot I}$.
- `Papers.arxiv_2503_11276.symScalarEquivHom_quotientEquiv`,
  `Papers.arxiv_2503_11276.symVectorEquivHom_quotientEquiv`,
  `Papers.arxiv_2503_11276.symScalarEquivHom_subspaceEquiv`,
  `Papers.arxiv_2503_11276.symVectorEquivHom_subspaceEquiv`: Proposition `\ref{linearsymmchar}`.
-/

@[expose] public section

open scoped TensorProduct
open Module

namespace Papers.arxiv_2503_11276

open scoped Papers.arxiv_2503_11276

/-! ### Ordered Representative Set $S[n]^k$ and Stars-and-Bars Dimension -/

/-- The paper's ascending-tuple set $S[n]^k$: non-decreasing `k`-tuples in `Fin n`. -/
abbrev AscendingTuple (n k : ℕ) : Type :=
  {f : Fin k → Fin n // Monotone f}

/-- Canonical ascending tuple representing an unordered tuple `s : Sym (Fin n) k`. -/
def symAscFn {n k : ℕ} (s : Sym (Fin n) k) : Fin k → Fin n :=
  fun i => (s.1.sort (· ≤ ·))[i]'(by simp)

theorem symAscFn_monotone {n k : ℕ} (s : Sym (Fin n) k) : Monotone (symAscFn s) := by
  intro i j hij
  exact (Multiset.pairwise_sort s.1 (· ≤ ·)).sortedLE.getElem_le_getElem_of_le hij

@[simp]
theorem ofFn_symAscFn {n k : ℕ} (s : Sym (Fin n) k) : Sym.ofFn (symAscFn s) = s := by
  refine Sym.coe_injective ?_
  rw [Sym.coe_ofFn]
  have hofFn : List.ofFn (symAscFn s) = s.1.sort (· ≤ ·) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp [symAscFn]
  rw [hofFn, Multiset.sort_eq]
  rfl

theorem symAscFn_ofFn_of_monotone {n k : ℕ} {f : Fin k → Fin n} (hf : Monotone f) :
    symAscFn (Sym.ofFn f) = f := by
  have hperm : ((Sym.ofFn f).1.sort (· ≤ ·)).Perm (List.ofFn f) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Sym.val_eq_coe, Sym.coe_ofFn]
  have hsort1 : ((Sym.ofFn f).1.sort (· ≤ ·)).SortedLE :=
    (Multiset.pairwise_sort _ _).sortedLE
  have hsort2 : (List.ofFn f).SortedLE := hf.sortedLE_ofFn
  have heq : (Sym.ofFn f).1.sort (· ≤ ·) = List.ofFn f :=
    hperm.eq_of_sortedLE hsort1 hsort2
  funext i
  simp only [symAscFn, heq]
  simp

/-- Bijection between `Sym (Fin n) k` and ascending tuples $S[n]^k$. -/
def symEquivAscendingTuple (n k : ℕ) : Sym (Fin n) k ≃ AscendingTuple n k where
  toFun s := ⟨symAscFn s, symAscFn_monotone s⟩
  invFun f := Sym.ofFn f.1
  left_inv s := ofFn_symAscFn s
  right_inv f := Subtype.ext (symAscFn_ofFn_of_monotone f.2)

/-- Stars-and-bars cardinality for $S[n]^k$ (`Sym (Fin n) k`). -/
theorem card_sym_eq_choose (n k : ℕ) :
    Fintype.card (Sym (Fin n) k) = Nat.choose (k + n - 1) k := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, add_comm n k]

/-- Cardinality of $S[n]^k$ via ascending tuples. -/
theorem card_ascendingTuple (n k : ℕ) :
    Fintype.card (AscendingTuple n k) = Nat.choose (k + n - 1) k := by
  rw [← Fintype.card_congr (symEquivAscendingTuple n k), card_sym_eq_choose]

/-! ### Standard Representation, Symmetric Power $\rho_k^S$, and Standard Basis -/

/-- Standard permutation representation of $S_n$ on $\mathbb{R}^n$:
`(permStdRep n σ x) i = x (σ.symm i)`, so `permStdRep n σ (Pi.single i 1) = Pi.single (σ i) 1`. -/
def permStdRep (n : ℕ) : Representation ℝ (Equiv.Perm (Fin n)) (Fin n → ℝ) where
  toFun σ := (LinearEquiv.funCongrLeft ℝ ℝ σ.symm).toLinearMap
  map_one' := LinearMap.ext fun x => by
    ext i
    simp [Equiv.Perm.one_def]
  map_mul' σ τ := LinearMap.ext fun x => by
    ext i
    simp [Equiv.Perm.mul_def]

@[simp]
theorem permStdRep_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    permStdRep n σ x i = x (σ.symm i) := rfl

theorem permStdRep_single (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permStdRep n σ (Pi.single i (1 : ℝ)) = Pi.single (σ i) (1 : ℝ) := by
  ext j
  simp [Pi.single_apply, Equiv.symm_apply_eq]

/-- Permutation representation $\rho_k^S$ of $S_n$ on $S^k(\mathbb{R}^n)$. -/
noncomputable def symPermRep (n k : ℕ) :
    Representation ℝ (Equiv.Perm (Fin n)) (Sym[ℝ]^k(Fin n → ℝ)) :=
  (permStdRep n).symmetricPower k

theorem symPermRep_def (n k : ℕ) :
    symPermRep n k = (permStdRep n).symmetricPower k := rfl

/-- Standard basis $\{e_I\}_{I \in S[n]^k}$ of $S^k(\mathbb{R}^n)$. -/
noncomputable def symStdBasis (n k : ℕ) :
    Basis (Sym (Fin n) k) ℝ (Sym[ℝ]^k(Fin n → ℝ)) :=
  (Pi.basisFun ℝ (Fin n)).symmetricPower k

@[simp]
theorem symStdBasis_ofFn (n k : ℕ) (f : Fin k → Fin n) :
    symStdBasis n k (Sym.ofFn f) = ⨂ₛ[ℝ] i, Pi.single (f i) (1 : ℝ) := by
  simp [symStdBasis, Pi.basisFun_apply]

/-- Dimension of $S^k(\mathbb{R}^n)$ by stars and bars. -/
theorem finrank_symPower (n k : ℕ) :
    Module.finrank ℝ (Sym[ℝ]^k(Fin n → ℝ)) = Nat.choose (k + n - 1) k := by
  rw [Module.finrank_eq_card_basis (symStdBasis n k), card_sym_eq_choose]

/-- Action of $\rho_k^S(\sigma)$ on a standard basis element $e_I$ permutes its unordered index. -/
@[simp]
theorem symPermRep_symStdBasis (n k : ℕ) (σ : Equiv.Perm (Fin n)) (s : Sym (Fin n) k) :
    symPermRep n k σ (symStdBasis n k s) = symStdBasis n k (σ • s) := by
  obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
  rw [symStdBasis_ofFn, symPermRep, Representation.symmetricPower_apply_tprod]
  simp_rw [permStdRep_single]
  rw [sym_smul_eq_map, Sym.map_ofFn, symStdBasis_ofFn]
  rfl

/-! ### Equivariant Maps $\Hom_{S_n}(S^k(\mathbb{R}^n), S^l(\mathbb{R}^n))$ -/

/-- Definition `\ref{equivariance}`: equivariance predicate on linear maps $S^k(\mathbb{R}^n) \to
S^l(\mathbb{R}^n)$. -/
def IsPermEquivariant {n k l : ℕ}
    (f : Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (v : Sym[ℝ]^k(Fin n → ℝ)),
    f (symPermRep n k σ v) = symPermRep n l σ (f v)

/-- Space $\Hom_{S_n}(S^k(\mathbb{R}^n), S^l(\mathbb{R}^n))$ of permutation equivariant
linear maps. -/
abbrev SymEquivHom (n k l : ℕ) : Type :=
  Representation.IntertwiningMap (symPermRep n k) (symPermRep n l)

theorem isPermEquivariant_iff_isIntertwiningMap {n k l : ℕ}
    (f : Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ)) :
    IsPermEquivariant f ↔
      Representation.IsIntertwiningMap (symPermRep n k) (symPermRep n l) f := by
  simp only [IsPermEquivariant, Representation.isIntertwiningMap_iff]

/-! ### Tensor Action, Symmetric Subspace Embedding, and Base Degrees $l = 0, 1$ -/

/-- Diagonal $S_n$-action on $(\mathbb{R}^n)^{\otimes k}$. -/
noncomputable def symTensorPermRep (n k : ℕ) :
    Representation ℝ (Equiv.Perm (Fin n)) (⨂[ℝ] _ : Fin k, Fin n → ℝ) where
  toFun σ := PiTensorProduct.map (fun _ : Fin k => permStdRep n σ)
  map_one' := by
    ext m
    simp
  map_mul' σ τ := by
    ext m
    simp [PiTensorProduct.map_tprod, map_mul]

/-- Diagonal permutation action on monomial tensor-power basis vectors. -/
theorem symTensorPermRep_tensorPowerBasis (n k : ℕ) (σ : Equiv.Perm (Fin n))
    (f : Fin k → Fin n) :
    symTensorPermRep n k σ (TauCeti.tensorPowerBasis ℝ n k f) =
      TauCeti.tensorPowerBasis ℝ n k (σ ∘ f) := by
  simp [symTensorPermRep, permStdRep_single]

/-- Every permutation of `Fin k` commutes with `symTensorPermRep n k σ`. -/
theorem reindex_symTensorPermRep_comm (n k : ℕ) (σ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin k)) (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) :
    PiTensorProduct.reindex ℝ (fun _ : Fin k => Fin n → ℝ) τ (symTensorPermRep n k σ T) =
      symTensorPermRep n k σ (PiTensorProduct.reindex ℝ (fun _ : Fin k => Fin n → ℝ) τ T) := by
  have hcomp :
      (PiTensorProduct.reindex ℝ (fun _ : Fin k => Fin n → ℝ) τ).toLinearMap ∘ₗ
          symTensorPermRep n k σ =
        symTensorPermRep n k σ ∘ₗ
          (PiTensorProduct.reindex ℝ (fun _ : Fin k => Fin n → ℝ) τ).toLinearMap := by
    ext m
    simp [symTensorPermRep]
  exact LinearMap.congr_fun hcomp T

theorem mem_symmetricSubspace_symTensorPermRep (n k : ℕ) (σ : Equiv.Perm (Fin n))
    {T : ⨂[ℝ] _ : Fin k, Fin n → ℝ}
    (hT : T ∈ PiTensorProduct.symmetricSubspace ℝ (Fin k) (Fin n → ℝ)) :
    symTensorPermRep n k σ T ∈ PiTensorProduct.symmetricSubspace ℝ (Fin k) (Fin n → ℝ) := by
  rw [PiTensorProduct.mem_symmetricSubspace_iff] at hT ⊢
  intro τ
  rw [reindex_symTensorPermRep_comm, hT τ]

/-- Restriction of `symTensorPermRep n k` to
`PiTensorProduct.symmetricSubspace ℝ (Fin k) (Fin n → ℝ)`. -/
noncomputable def symSubspaceRep (n k : ℕ) :
    Representation ℝ (Equiv.Perm (Fin n))
      (PiTensorProduct.symmetricSubspace ℝ (Fin k) (Fin n → ℝ)) where
  toFun σ :=
    LinearMap.codRestrict (PiTensorProduct.symmetricSubspace ℝ (Fin k) (Fin n → ℝ))
      (symTensorPermRep n k σ ∘ₗ (PiTensorProduct.symmetricSubspace ℝ (Fin k) (Fin n → ℝ)).subtype)
      fun T => mem_symmetricSubspace_symTensorPermRep n k σ T.2
  map_one' := by
    ext T
    simp
  map_mul' σ τ := by
    ext T
    simp [map_mul]

/-- The quotient map `SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ)` is $S_n$-equivariant. -/
theorem mk_symTensorPermRep (n k : ℕ) (σ : Equiv.Perm (Fin n))
    (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) :
    SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ) (symTensorPermRep n k σ T) =
      symPermRep n k σ (SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ) T) := by
  have hcomp :
      SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ) ∘ₗ symTensorPermRep n k σ =
        symPermRep n k σ ∘ₗ SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun m => ?_)
    have hmk (u : Fin k → Fin n → ℝ) :
        SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ) (⨂ₜ[ℝ] i, u i) = ⨂ₛ[ℝ] i, u i := rfl
    change SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ)
        ((PiTensorProduct.map fun _ : Fin k => permStdRep n σ) (⨂ₜ[ℝ] i, m i)) =
      symPermRep n k σ (SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ) (⨂ₜ[ℝ] i, m i))
    rw [PiTensorProduct.map_tprod, hmk, hmk, symPermRep,
      Representation.symmetricPower_apply_tprod]
  exact LinearMap.congr_fun hcomp T

/-- Orbit-indicator linear embedding `S^k(ℝ^n) →ₗ[ℝ] (ℝ^n)^{⊗ k}`, mapping standard basis
vector `e_s` (`s : Sym (Fin n) k`) to `∑ I with Sym.ofFn I = s, e_I`. -/
noncomputable def symToTensorMap (n k : ℕ) :
    Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] (⨂[ℝ] _ : Fin k, Fin n → ℝ) :=
  (symStdBasis n k).constr ℝ fun s =>
    ∑ I ∈ Finset.univ.filter (fun I : Fin k → Fin n => Sym.ofFn I = s),
      TauCeti.tensorPowerBasis ℝ n k I

@[simp]
theorem symToTensorMap_basis (n k : ℕ) (s : Sym (Fin n) k) :
    symToTensorMap n k (symStdBasis n k s) =
      ∑ I ∈ Finset.univ.filter (fun I : Fin k → Fin n => Sym.ofFn I = s),
        TauCeti.tensorPowerBasis ℝ n k I := by
  classical
  simp [symToTensorMap]

@[simp]
theorem repr_symToTensorMap (n k : ℕ) (v : Sym[ℝ]^k(Fin n → ℝ)) (I : Fin k → Fin n) :
    (TauCeti.tensorPowerBasis ℝ n k).repr (symToTensorMap n k v) I =
      (symStdBasis n k).repr v (Sym.ofFn I) := by
  classical
  rw [← (symStdBasis n k).sum_repr v, map_sum]
  simp only [map_smul, symToTensorMap_basis, map_sum, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply]
  have hinner (s : Sym (Fin n) k) :
      (∑ J ∈ Finset.univ.filter (fun J : Fin k → Fin n => Sym.ofFn J = s),
        if J = I then (1 : ℝ) else 0) = if Sym.ofFn I = s then 1 else 0 := by
    by_cases hs : Sym.ofFn I = s
    · rw [ite_eq_left_iff.mpr fun h => absurd hs h, Finset.sum_eq_single I]
      · simp
      · intro J _ hJI
        exact ite_eq_right_iff.mpr fun h => absurd h hJI
      · intro hI
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hs⟩) hI
    · rw [ite_eq_right_iff.mpr fun h => absurd h hs]
      refine Finset.sum_eq_zero fun J hJ => ite_eq_right_iff.mpr fun h => ?_
      subst h
      exact absurd (Finset.mem_filter.mp hJ).2 hs
  simp_rw [hinner]
  rw [Finset.sum_eq_single (Sym.ofFn I)]
  · simp
  · intro s _ hs
    simp [eq_comm, hs]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

theorem symToTensorMap_mem_symmetricSubspace (n k : ℕ) (v : Sym[ℝ]^k(Fin n → ℝ)) :
    symToTensorMap n k v ∈ PiTensorProduct.symmetricSubspace ℝ (Fin k) (Fin n → ℝ) := by
  rw [PiTensorProduct.symmetricSubspace_fin_eq_symmetricTensors,
    TensorPower.mem_symmetricTensors_iff_repr (Pi.basisFun ℝ (Fin n))]
  intro τ I
  have hb : (Basis.piTensorProduct fun _ : Fin k => Pi.basisFun ℝ (Fin n)) =
      TauCeti.tensorPowerBasis ℝ n k := (TauCeti.tensorPowerBasis_def ℝ n k).symm
  rw [hb, repr_symToTensorMap, repr_symToTensorMap, Sym.ofFn_comp_perm]

theorem symToTensorMap_equivariant (n k : ℕ) (σ : Equiv.Perm (Fin n))
    (v : Sym[ℝ]^k(Fin n → ℝ)) :
    symTensorPermRep n k σ (symToTensorMap n k v) =
      symToTensorMap n k (symPermRep n k σ v) := by
  classical
  have hcomp :
      symTensorPermRep n k σ ∘ₗ symToTensorMap n k =
        symToTensorMap n k ∘ₗ symPermRep n k σ := by
    refine (symStdBasis n k).ext fun s => ?_
    simp only [LinearMap.comp_apply, symToTensorMap_basis, map_sum,
      symTensorPermRep_tensorPowerBasis, symPermRep_symStdBasis]
    let e : (Fin k → Fin n) ≃ (Fin k → Fin n) :=
      { toFun := fun I => σ ∘ I
        invFun := fun J => σ.symm ∘ J
        left_inv := fun I => by ext i; simp
        right_inv := fun J => by ext i; simp }
    refine Finset.sum_equiv e (fun I => ?_) (fun _ _ => rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change Sym.ofFn I = s ↔ Sym.ofFn ((σ : Fin n → Fin n) ∘ I) = σ • s
    rw [← Sym.map_ofFn (σ : Fin n → Fin n) I, ← sym_smul_eq_map]
    exact (smul_left_cancel_iff σ).symm
  exact LinearMap.congr_fun hcomp v

/-- Canonical $S_n$-equivariant linear isomorphism
`Sym[ℝ]^k(Fin n → ℝ) ≃ₗ[ℝ] symmetricSubspace ℝ (Fin k) (Fin n → ℝ)`. -/
noncomputable def symToTensorEmbed (n k : ℕ) :
    Sym[ℝ]^k(Fin n → ℝ) ≃ₗ[ℝ]
      PiTensorProduct.symmetricSubspace ℝ (Fin k) (Fin n → ℝ) where
  toFun v := ⟨symToTensorMap n k v, symToTensorMap_mem_symmetricSubspace n k v⟩
  map_add' v w := Subtype.ext (map_add _ v w)
  map_smul' c v := Subtype.ext (map_smul _ c v)
  invFun T := ∑ s : Sym (Fin n) k,
    (TauCeti.tensorPowerBasis ℝ n k).repr T.1 (symAscFn s) • symStdBasis n k s
  left_inv v := by
    refine (symStdBasis n k).repr.injective ?_
    refine Finsupp.ext fun s => ?_
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, repr_symToTensorMap,
      ofFn_symAscFn]
  right_inv T := by
    ext1
    refine (TauCeti.tensorPowerBasis ℝ n k).repr.injective ?_
    refine Finsupp.ext fun I => ?_
    rw [repr_symToTensorMap]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsym : T.1 ∈ TensorPower.symmetricTensors ℝ (Fin n → ℝ) k :=
      PiTensorProduct.symmetricSubspace_fin_eq_symmetricTensors (R := ℝ) (M := Fin n → ℝ) k ▸ T.2
    rw [TensorPower.mem_symmetricTensors_iff_repr (Pi.basisFun ℝ (Fin n))] at hsym
    have heq : Sym.ofFn (symAscFn (Sym.ofFn I)) = Sym.ofFn I := ofFn_symAscFn (Sym.ofFn I)
    obtain ⟨τ, hτ⟩ := Sym.ofFn_eq_ofFn_iff.mp heq
    have hb : (Basis.piTensorProduct fun _ : Fin k => Pi.basisFun ℝ (Fin n)) =
        TauCeti.tensorPowerBasis ℝ n k := (TauCeti.tensorPowerBasis_def ℝ n k).symm
    conv_rhs => rw [← hτ]
    exact (hb ▸ hsym τ (symAscFn (Sym.ofFn I))).symm

@[simp]
theorem coe_symToTensorEmbed (n k : ℕ) (v : Sym[ℝ]^k(Fin n → ℝ)) :
    (symToTensorEmbed n k v : ⨂[ℝ] _ : Fin k, Fin n → ℝ) = symToTensorMap n k v := rfl

/-- `symToTensorEmbed` as a representation equivalence
`(symPermRep n k).Equiv (symSubspaceRep n k)`. -/
noncomputable def symToTensorRepEquiv (n k : ℕ) :
    (symPermRep n k).Equiv (symSubspaceRep n k) :=
  Representation.Equiv.mk (symToTensorEmbed n k) fun σ => LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact Subtype.ext (symToTensorMap_equivariant n k σ v).symm

/-- Canonical identification $S^0(\mathbb{R}^n) \simeq \mathbb{R}$. -/
noncomputable def symZeroEquiv (n : ℕ) :
    Sym[ℝ]^0(Fin n → ℝ) ≃ₗ[ℝ] ℝ :=
  (symStdBasis n 0).repr.trans
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Sym (Fin n) 0) |>.trans
      (LinearEquiv.funUnique (Sym (Fin n) 0) ℝ ℝ))

theorem symZeroEquiv_equivariant (n : ℕ) (σ : Equiv.Perm (Fin n))
    (v : Sym[ℝ]^0(Fin n → ℝ)) :
    symZeroEquiv n (symPermRep n 0 σ v) = symZeroEquiv n v := by
  have hv : v = symZeroEquiv n v • symStdBasis n 0 default := by
    apply (symStdBasis n 0).repr.injective
    refine Finsupp.ext fun s => ?_
    rw [Subsingleton.elim s default]
    simp [symZeroEquiv]
  rw [hv, map_smul, map_smul, symPermRep_symStdBasis, Subsingleton.elim (σ • default) default]
  simp [symZeroEquiv]

/-- Canonical identification $S^1(\mathbb{R}^n) \simeq \mathbb{R}^n$. -/
noncomputable def symOneEquiv (n : ℕ) :
    Sym[ℝ]^1(Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  (symStdBasis n 1).equiv (Pi.basisFun ℝ (Fin n)) Sym.oneEquiv.symm

theorem symOneEquiv_symStdBasis_ofFn (n : ℕ) (f : Fin 1 → Fin n) :
    symOneEquiv n (symStdBasis n 1 (Sym.ofFn f)) = Pi.single (f 0) (1 : ℝ) := by
  classical
  simp only [symOneEquiv, Basis.equiv_apply, Pi.basisFun_apply]
  congr 1
  rw [Equiv.symm_apply_eq]
  ext1
  simp [Sym.oneEquiv_apply, List.ofFn_succ]

theorem symOneEquiv_equivariant (n : ℕ) (σ : Equiv.Perm (Fin n))
    (v : Sym[ℝ]^1(Fin n → ℝ)) :
    symOneEquiv n (symPermRep n 1 σ v) = permStdRep n σ (symOneEquiv n v) := by
  have hcomp :
      (symOneEquiv n).toLinearMap ∘ₗ symPermRep n 1 σ =
        permStdRep n σ ∘ₗ (symOneEquiv n).toLinearMap := by
    refine (symStdBasis n 1).ext fun s => ?_
    obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, symPermRep_symStdBasis]
    have hmap : σ • Sym.ofFn f = Sym.ofFn (σ ∘ f) := by
      rw [sym_smul_eq_map, Sym.map_ofFn]
    rw [hmap, symOneEquiv_symStdBasis_ofFn, LinearMap.comp_apply, LinearEquiv.coe_coe,
      symOneEquiv_symStdBasis_ofFn, Function.comp_apply, permStdRep_single]
  exact LinearMap.congr_fun hcomp v

/-- Representation equivalence $S^0(\mathbb{R}^n) \simeq \mathbb{R}$ (trivial representation). -/
noncomputable def symZeroRepEquiv (n : ℕ) :
    (symPermRep n 0).Equiv (Representation.trivial ℝ (Equiv.Perm (Fin n)) ℝ) :=
  Representation.Equiv.mk (symZeroEquiv n) fun σ => LinearMap.ext fun v =>
    symZeroEquiv_equivariant n σ v

/-- Representation equivalence $S^1(\mathbb{R}^n) \simeq \mathbb{R}^n$. -/
noncomputable def symOneRepEquiv (n : ℕ) :
    (symPermRep n 1).Equiv (permStdRep n) :=
  Representation.Equiv.mk (symOneEquiv n) fun σ => LinearMap.ext fun v =>
    symOneEquiv_equivariant n σ v

/-- Transporting intertwining maps along equivalences of representations. -/
noncomputable def intertwiningCongrEquiv {G V₁ V₂ W₁ W₂ : Type*} [Monoid G]
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    {ρ₁ : Representation ℝ G V₁} {ρ₂ : Representation ℝ G V₂}
    {σ₁ : Representation ℝ G W₁} {σ₂ : Representation ℝ G W₂}
    (e₁ : ρ₁.Equiv σ₁) (e₂ : ρ₂.Equiv σ₂) :
    Representation.IntertwiningMap ρ₁ ρ₂ ≃ₗ[ℝ] Representation.IntertwiningMap σ₁ σ₂ where
  toFun f := (e₂.toIntertwiningMap.comp f).comp e₁.symm.toIntertwiningMap
  map_add' f g := by
    ext v
    simp
  map_smul' c f := by
    ext v
    simp
  invFun g := (e₂.symm.toIntertwiningMap.comp g).comp e₁.toIntertwiningMap
  left_inv f := by
    ext v
    simp
  right_inv g := by
    ext v
    simp

/-- Submodule of $S_k$-invariant intertwining maps from `(ℝ^n)^{⊗ k}` to `V`. -/
noncomputable def symTensorInvariantSubmodule (n k : ℕ) {V : Type*}
    [AddCommGroup V] [Module ℝ V] (ρV : Representation ℝ (Equiv.Perm (Fin n)) V) :
    Submodule ℝ (Representation.IntertwiningMap (symTensorPermRep n k) ρV) where
  carrier :=
    {φ | ∀ τ : Equiv.Perm (Fin k),
      φ.toLinearMap ∘ₗ (PiTensorProduct.reindex ℝ (fun _ : Fin k => Fin n → ℝ) τ).toLinearMap =
        φ.toLinearMap}
  zero_mem' _ := LinearMap.ext fun T => by simp
  add_mem' {φ ψ} hφ hψ τ := LinearMap.ext fun T => by
    have h1 := LinearMap.congr_fun (hφ τ) T
    have h2 := LinearMap.congr_fun (hψ τ) T
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      Representation.IntertwiningMap.coe_toLinearMap] at h1 h2 ⊢
    change φ ((PiTensorProduct.reindex ℝ (fun _ : Fin k => Fin n → ℝ) τ) T) +
        ψ ((PiTensorProduct.reindex ℝ (fun _ : Fin k => Fin n → ℝ) τ) T) = φ T + ψ T
    rw [h1, h2]
  smul_mem' c {φ} hφ τ := LinearMap.ext fun T => by
    have h1 := LinearMap.congr_fun (hφ τ) T
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      Representation.IntertwiningMap.coe_toLinearMap] at h1
    change c • φ ((PiTensorProduct.reindex ℝ (fun _ : Fin k => Fin n → ℝ) τ) T) = c • φ T
    exact congrArg (c • ·) h1

/-- Equivalence between $S_k$-invariant, $S_n$-equivariant linear maps
`(ℝ^n)^{⊗ k} →ₗ[ℝ] V` and intertwining maps `symPermRep n k → V`. -/
noncomputable def symTensorFactorEquiv {n k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρV : Representation ℝ (Equiv.Perm (Fin n)) V) :
    symTensorInvariantSubmodule n k ρV ≃ₗ[ℝ]
      Representation.IntertwiningMap (symPermRep n k) ρV where
  toFun φ :=
    { toLinearMap :=
        SymmetricPower.lift
          ((φ.1.toLinearMap).compMultilinearMap (PiTensorProduct.tprod ℝ))
          fun τ => by
            ext m
            have hτ := LinearMap.congr_fun (φ.2 τ.symm) (⨂ₜ[ℝ] i, m i)
            simpa [MultilinearMap.domDomCongr_apply, PiTensorProduct.reindex_tprod] using hτ
      isIntertwining' := fun σ => by
        refine SymmetricPower.ext fun m => ?_
        simp only [LinearMap.comp_apply, SymmetricPower.lift_tprod,
          LinearMap.compMultilinearMap_apply]
        have h1 : symPermRep n k σ (⨂ₛ[ℝ] i, m i) = ⨂ₛ[ℝ] i, permStdRep n σ (m i) :=
          Representation.symmetricPower_apply_tprod _ _ _ _
        have h2 : symTensorPermRep n k σ (⨂ₜ[ℝ] i, m i) = ⨂ₜ[ℝ] i, permStdRep n σ (m i) :=
          PiTensorProduct.map_tprod _ _
        rw [h1, SymmetricPower.lift_tprod, LinearMap.compMultilinearMap_apply, ← h2]
        exact LinearMap.congr_fun (φ.1.isIntertwining' σ) _ }
  map_add' φ ψ := by
    apply Representation.IntertwiningMap.ext
    refine SymmetricPower.ext fun m => ?_
    simp
  map_smul' c φ := by
    apply Representation.IntertwiningMap.ext
    refine SymmetricPower.ext fun m => ?_
    simp
  invFun ψ :=
    ⟨{ toLinearMap := ψ.toLinearMap ∘ₗ SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ)
       isIntertwining' := fun σ => LinearMap.ext fun T => by
         simp only [LinearMap.comp_apply]
         rw [mk_symTensorPermRep]
         exact LinearMap.congr_fun (ψ.isIntertwining' σ) _ },
     fun τ => LinearMap.ext fun T => by
       have hcomp :
           (ψ.toLinearMap ∘ₗ SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ)) ∘ₗ
               (PiTensorProduct.reindex ℝ (fun _ : Fin k => Fin n → ℝ) τ).toLinearMap =
             ψ.toLinearMap ∘ₗ SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ) := by
         refine PiTensorProduct.ext (MultilinearMap.ext fun m => ?_)
         have hmk (u : Fin k → Fin n → ℝ) :
             SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ) (⨂ₜ[ℝ] i, u i) = ⨂ₛ[ℝ] i, u i := rfl
         simp [PiTensorProduct.reindex_tprod, hmk, SymmetricPower.tprod_equiv]
       exact LinearMap.congr_fun hcomp T⟩
  left_inv φ := by
    refine Subtype.ext (Representation.IntertwiningMap.ext
      (PiTensorProduct.ext (MultilinearMap.ext fun m => ?_)))
    have hmk (u : Fin k → Fin n → ℝ) :
        SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ) (⨂ₜ[ℝ] i, u i) = ⨂ₛ[ℝ] i, u i := rfl
    simp [hmk]
  right_inv ψ := by
    apply Representation.IntertwiningMap.ext
    refine SymmetricPower.ext fun m => ?_
    have hmk (u : Fin k → Fin n → ℝ) :
        SymmetricPower.mk ℝ (Fin k) (Fin n → ℝ) (⨂ₜ[ℝ] i, u i) = ⨂ₛ[ℝ] i, u i := rfl
    simp [← hmk]

/-- **Proposition `\ref{linearsymmchar}` (scalar case, quotient form)**: linear permutation
equivariant scalar-valued functions on $(\mathbb{R}^n)^{\otimes k}$ that are invariant under input
index permutations identify linearly with $\Hom_{S_n}(S^k(\mathbb{R}^n), S^0(\mathbb{R}^n))$. -/
noncomputable def symScalarEquivHom_quotientEquiv (n k : ℕ) :
    symTensorInvariantSubmodule n k (Representation.trivial ℝ (Equiv.Perm (Fin n)) ℝ) ≃ₗ[ℝ]
      SymEquivHom n k 0 :=
  (symTensorFactorEquiv (Representation.trivial ℝ (Equiv.Perm (Fin n)) ℝ)).trans
    (intertwiningCongrEquiv (Representation.Equiv.refl _) (symZeroRepEquiv n).symm)

/-- **Proposition `\ref{linearsymmchar}` (vector case, quotient form)**: linear permutation
equivariant vector-valued functions $(\mathbb{R}^n)^{\otimes k} \to \mathbb{R}^n$ that are
invariant under input index permutations identify linearly with
$\Hom_{S_n}(S^k(\mathbb{R}^n), S^1(\mathbb{R}^n))$. -/
noncomputable def symVectorEquivHom_quotientEquiv (n k : ℕ) :
    symTensorInvariantSubmodule n k (permStdRep n) ≃ₗ[ℝ] SymEquivHom n k 1 :=
  (symTensorFactorEquiv (permStdRep n)).trans
    (intertwiningCongrEquiv (Representation.Equiv.refl _) (symOneRepEquiv n).symm)

/-- **Proposition `\ref{linearsymmchar}` (scalar case, symmetric subspace form)**: linear
permutation equivariant scalar-valued maps on
`PiTensorProduct.symmetricSubspace ℝ (Fin k) (Fin n → ℝ)`
identify linearly with $\Hom_{S_n}(S^k(\mathbb{R}^n), S^0(\mathbb{R}^n))$. -/
noncomputable def symScalarEquivHom_subspaceEquiv (n k : ℕ) :
    Representation.IntertwiningMap (symSubspaceRep n k)
        (Representation.trivial ℝ (Equiv.Perm (Fin n)) ℝ) ≃ₗ[ℝ]
      SymEquivHom n k 0 :=
  intertwiningCongrEquiv (symToTensorRepEquiv n k).symm (symZeroRepEquiv n).symm

/-- **Proposition `\ref{linearsymmchar}` (vector case, symmetric subspace form)**: linear
permutation equivariant vector-valued maps on
`PiTensorProduct.symmetricSubspace ℝ (Fin k) (Fin n → ℝ)`
to $\mathbb{R}^n$ identify linearly with $\Hom_{S_n}(S^k(\mathbb{R}^n), S^1(\mathbb{R}^n))$. -/
noncomputable def symVectorEquivHom_subspaceEquiv (n k : ℕ) :
    Representation.IntertwiningMap (symSubspaceRep n k) (permStdRep n) ≃ₗ[ℝ]
      SymEquivHom n k 1 :=
  intertwiningCongrEquiv (symToTensorRepEquiv n k).symm (symOneRepEquiv n).symm

end Papers.arxiv_2503_11276
