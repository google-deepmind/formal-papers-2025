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

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Invariants
public import Papers.arxiv_2503_11276.Bipartitions
public import Papers.arxiv_2503_11276.SymRep
public import TauCeti.RepresentationTheory.OfMulAction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Sym.Card

/-!
# Orbit Basis of $\Hom_{S_n}(S^k(\mathbb{R}^n), S^l(\mathbb{R}^n))$

This module formalizes Section 4 and the orbit-basis summary procedure of Appendix A of
`arXiv:2503.11276` (`v1`) under standard Lean axioms, building on the $(k,l)$-bipartitions and
$S_n$-representation machinery of `Bipartitions.lean` and `SymRep.lean`.

## Main definitions

- `Papers.arxiv_2503_11276.symHomMatrixUnitBasis`: the standard basis $\{E_{I,J}\}$ of
  $S^k(\mathbb{R}^n) \to_{\mathbb{R}} S^l(\mathbb{R}^n)$ induced by `symStdBasis n k` and
  `symStdBasis n l`.
- `Papers.arxiv_2503_11276.monoidAlgebraEquivLinHom`: $S_n$-representation equivalence
  between `Representation.ofMulAction ℝ (Equiv.Perm (Fin n)) (Sym (Fin n) l × Sym (Fin n) k)`
  and `Representation.linHom (symPermRep n k) (symPermRep n l)`.
- `Papers.arxiv_2503_11276.orbitSumEquivHomBasis`: orbit-sum basis of `SymEquivHom n k l`
  indexed by `MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Sym (Fin n) l × Sym (Fin n) k)`
  (Proposition `\ref{basisorbits}`).
- `Papers.arxiv_2503_11276.orbitBasisHom`: orbit basis $\{X_\pi\}$ of `SymEquivHom n k l`
  indexed by `{π : Bipartition k l // π.parts.card ≤ n}` (Theorem `\ref{orbitbasisSn}`).
- `Papers.arxiv_2503_11276.propagateOrbitPair`: propagates an injective `t`-tuple
  `v : Fin t ↪ Fin n` along a block tuple `f : Fin t → ℕ × ℕ` of `π` to produce
  `(I, J) : Sym (Fin n) l × Sym (Fin n) k`.
- `Papers.arxiv_2503_11276.tupleOrbitHom`: deduplicated sum of matrix units over the image of
  `propagateOrbitPair`, repairing the multiplicity discrepancy when `π` has repeated blocks.
- `Papers.arxiv_2503_11276.rawTupleOrbitHom`: literal un-deduplicated sum over all injective
  `t`-tuples `v : Fin t ↪ Fin n`.

## Main results

- `Papers.arxiv_2503_11276.isPermEquivariant_iff_toMatrix_smul`: matrix-entry equivariance
  characterization (equations `\ref{equivarg}`, `\ref{centeq2}`, `\ref{centeq1}`).
- `Papers.arxiv_2503_11276.toMatrix_orbitSumEquivHomBasis`,
  `Papers.arxiv_2503_11276.toMatrix_orbitBasisHom`: $0/1$ orbit-indicator matrix entries.
- `Papers.arxiv_2503_11276.finrank_symEquivHom`:
  `Module.finrank ℝ (SymEquivHom n k l) = pBounded n k l` (Theorem `\ref{orbitbasisSn}`).
- `Papers.arxiv_2503_11276.symEquivHom_eq_sum_orbitBasis`,
  `Papers.arxiv_2503_11276.orbitBasisHom_eq_sum_matrixUnits`: unique orbit-basis expansion
  and matrix-unit sum formula.
- `Papers.arxiv_2503_11276.orbitBipartition_propagateOrbitPair`,
  `Papers.arxiv_2503_11276.mem_range_propagateOrbitPair`,
  `Papers.arxiv_2503_11276.tupleOrbitHom_eq_orbitBasisHom`: correctness of the repaired
  injective-tuple construction.
- `Papers.arxiv_2503_11276.rawTupleOrbitHom_eq_card_stabilizer_smul`,
  `Papers.arxiv_2503_11276.rawTupleOrbitHom_eq_orbitBasisHom_iff_nodup`: exact stabilizer
  multiplicity of the raw tuple sum.
-/

@[expose] public section

namespace Papers.arxiv_2503_11276

open scoped Papers.arxiv_2503_11276 TensorProduct
open Module

/-! ### Matrix-Unit Basis and Permutation Action on Linear Maps -/

/-- Matrix-unit basis `{E_{I,J}}` of `Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ)` induced
by the standard bases `symStdBasis n k` and `symStdBasis n l`. -/
noncomputable def symHomMatrixUnitBasis (n k l : ℕ) :
    Basis (Sym (Fin n) l × Sym (Fin n) k) ℝ
      (Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ)) :=
  (symStdBasis n k).linearMap (symStdBasis n l)

/-- Action of a matrix unit `E_{I,J}` on a standard basis vector `e_P`:
`E_{I,J}(e_P) = δ_{J,P} e_I`. -/
@[simp]
theorem symHomMatrixUnitBasis_apply_stdBasis (n k l : ℕ)
    (I : Sym (Fin n) l) (J P : Sym (Fin n) k) :
    symHomMatrixUnitBasis n k l (I, J) (symStdBasis n k P) =
      if J = P then symStdBasis n l I else 0 :=
  Basis.linearMap_apply_apply (symStdBasis n k) (symStdBasis n l) (I, J) P

theorem symHomMatrixUnitBasis_eq_toLin_stdBasis (n k l : ℕ)
    (p : Sym (Fin n) l × Sym (Fin n) k) :
    symHomMatrixUnitBasis n k l p =
      Matrix.toLin (symStdBasis n k) (symStdBasis n l)
        (Matrix.stdBasis ℝ (Sym (Fin n) l) (Sym (Fin n) k) p) :=
  Basis.linearMap_apply (symStdBasis n k) (symStdBasis n l) p

@[simp]
theorem symHomMatrixUnitBasis_repr_apply (n k l : ℕ)
    (f : Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ))
    (I : Sym (Fin n) l) (J : Sym (Fin n) k) :
    (symHomMatrixUnitBasis n k l).repr f (I, J) =
      LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l) f I J := by
  simp only [symHomMatrixUnitBasis, Basis.linearMap_repr_apply, Matrix.stdBasis]
  simp [Basis.repr_reindex]

@[simp]
theorem toMatrix_symHomMatrixUnitBasis (n k l : ℕ)
    (p : Sym (Fin n) l × Sym (Fin n) k)
    (I : Sym (Fin n) l) (J : Sym (Fin n) k) :
    LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l)
        (symHomMatrixUnitBasis n k l p) I J =
      if p = (I, J) then 1 else 0 := by
  rw [← symHomMatrixUnitBasis_repr_apply, Basis.repr_self, Finsupp.single_apply]

/-- Expansion of any linear map `f : S^k(ℝ^n) →ₗ[ℝ] S^l(ℝ^n)` in matrix units. -/
theorem linearMap_eq_sum_toMatrix_smul_matrixUnit (n k l : ℕ)
    (f : Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ)) :
    f = ∑ I : Sym (Fin n) l, ∑ J : Sym (Fin n) k,
      LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l) f I J •
        symHomMatrixUnitBasis n k l (I, J) := by
  rw [← Fintype.sum_prod_type']
  symm
  convert (symHomMatrixUnitBasis n k l).sum_repr f using 2 with p
  rw [symHomMatrixUnitBasis_repr_apply]

/-- Action of a linear map `f` on `e_P` expanded via its matrix entries. -/
theorem linearMap_apply_symStdBasis_eq_sum (n k l : ℕ)
    (f : Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ)) (P : Sym (Fin n) k) :
    f (symStdBasis n k P) = ∑ I : Sym (Fin n) l,
      LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l) f I P • symStdBasis n l I := by
  symm
  convert (symStdBasis n l).sum_repr (f (symStdBasis n k P)) using 2 with I
  rw [LinearMap.toMatrix_apply]

/-\- The conjugation action of `S_n` on `Hom(S^k(ℝ^n), S^l(ℝ^n))` permutes matrix units via the
diagonal `S_n`-action on `Sym (Fin n) l × Sym (Fin n) k`. -/
theorem linHom_symHomMatrixUnitBasis (n k l : ℕ) (σ : Equiv.Perm (Fin n))
    (p : Sym (Fin n) l × Sym (Fin n) k) :
    Representation.linHom (symPermRep n k) (symPermRep n l) σ
        (symHomMatrixUnitBasis n k l p) =
      symHomMatrixUnitBasis n k l (σ • p) := by
  rcases p with ⟨I, J⟩
  refine (symStdBasis n k).ext fun P => ?_
  rw [Representation.linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    symPermRep_symStdBasis, symHomMatrixUnitBasis_apply_stdBasis,
    Prod.smul_mk, symHomMatrixUnitBasis_apply_stdBasis]
  by_cases h : J = σ⁻¹ • P
  · simp only [h, smul_inv_smul, ite_true, symPermRep_symStdBasis]
  · have h' : σ • J ≠ P := fun heq => h (by rw [← heq, inv_smul_smul])
    simp only [h, h', ite_false, map_zero]

/-- Representation equivalence identifying the permutation representation on
`MonoidAlgebra ℝ (Sym (Fin n) l × Sym (Fin n) k)` with `Representation.linHom` on
`Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ)`. -/
noncomputable def monoidAlgebraEquivLinHom (n k l : ℕ) :
    (Representation.ofMulAction ℝ (Equiv.Perm (Fin n))
        (Sym (Fin n) l × Sym (Fin n) k)).Equiv
      (Representation.linHom (symPermRep n k) (symPermRep n l)) :=
  Representation.Equiv.mk
    ((MonoidAlgebra.basis (Sym (Fin n) l × Sym (Fin n) k) ℝ).equiv
      (symHomMatrixUnitBasis n k l) (Equiv.refl _))
    fun σ => by
      refine MonoidAlgebra.lhom_ext' fun p => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, LinearEquiv.coe_toLinearMap,
        Representation.ofMulAction_single]
      simp only [← MonoidAlgebra.basis_apply, Basis.equiv_apply, Equiv.refl_apply,
        linHom_symHomMatrixUnitBasis]

@[simp]
theorem monoidAlgebraEquivLinHom_single (n k l : ℕ)
    (p : Sym (Fin n) l × Sym (Fin n) k) (r : ℝ) :
    monoidAlgebraEquivLinHom n k l (MonoidAlgebra.single p r) =
      r • symHomMatrixUnitBasis n k l p := by
  have hsingle : MonoidAlgebra.single p r =
      r • MonoidAlgebra.basis (Sym (Fin n) l × Sym (Fin n) k) ℝ p := by
    simp
  rw [hsingle, map_smul, monoidAlgebraEquivLinHom, Representation.Equiv.mk_apply,
    Basis.equiv_apply, Equiv.refl_apply]

@[simp]
theorem toMatrix_monoidAlgebraEquivLinHom (n k l : ℕ)
    (v : MonoidAlgebra ℝ (Sym (Fin n) l × Sym (Fin n) k))
    (I : Sym (Fin n) l) (J : Sym (Fin n) k) :
    LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l)
        (monoidAlgebraEquivLinHom n k l v) I J =
      v.coeff (I, J) := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single p r =>
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]

@[simp]
theorem coeff_monoidAlgebraEquivLinHom_symm (n k l : ℕ)
    (f : Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ))
    (I : Sym (Fin n) l) (J : Sym (Fin n) k) :
    ((monoidAlgebraEquivLinHom n k l).symm f).coeff (I, J) =
      LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l) f I J := by
  conv_rhs => rw [← (monoidAlgebraEquivLinHom n k l).apply_symm_apply f]
  exact (toMatrix_monoidAlgebraEquivLinHom n k l _ I J).symm

/-! ### Matrix-Entry Equivariance Characterization -/

theorem toMatrix_linHom_symPermRep (n k l : ℕ) (σ : Equiv.Perm (Fin n))
    (f : Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ))
    (I : Sym (Fin n) l) (J : Sym (Fin n) k) :
    LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l)
        (Representation.linHom (symPermRep n k) (symPermRep n l) σ f) I J =
      LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l) f (σ⁻¹ • I) (σ⁻¹ • J) := by
  let v := (monoidAlgebraEquivLinHom n k l).symm f
  have hf : f = monoidAlgebraEquivLinHom n k l v :=
    ((monoidAlgebraEquivLinHom n k l).apply_symm_apply f).symm
  have hlin : Representation.linHom (symPermRep n k) (symPermRep n l) σ
        (monoidAlgebraEquivLinHom n k l v) =
      monoidAlgebraEquivLinHom n k l
        (Representation.ofMulAction ℝ (Equiv.Perm (Fin n))
          (Sym (Fin n) l × Sym (Fin n) k) σ v) := by
    have hcomp := LinearMap.congr_fun
      ((monoidAlgebraEquivLinHom n k l).toIntertwiningMap.isIntertwining' σ) v
    simpa [LinearMap.comp_apply] using hcomp.symm
  conv_lhs => rw [hf, hlin]
  rw [toMatrix_monoidAlgebraEquivLinHom, Representation.coeff_ofMulAction, Prod.smul_mk]
  exact toMatrix_monoidAlgebraEquivLinHom n k l v (σ⁻¹ • I) (σ⁻¹ • J) ▸ hf ▸ rfl

/-- **Equations `\ref{equivarg}`, `\ref{centeq2}`, `\ref{centeq1}`**: a linear map
`f : S^k(ℝ^n) →ₗ[ℝ] S^l(ℝ^n)` is $S_n$-equivariant if and only if its matrix entries with
respect to `symStdBasis n k` and `symStdBasis n l` are constant along $S_n$-orbits on
`Sym (Fin n) l × Sym (Fin n) k`. -/
theorem isPermEquivariant_iff_toMatrix_smul {n k l : ℕ}
    (f : Sym[ℝ]^k(Fin n → ℝ) →ₗ[ℝ] Sym[ℝ]^l(Fin n → ℝ)) :
    IsPermEquivariant f ↔
      ∀ (σ : Equiv.Perm (Fin n)) (I : Sym (Fin n) l) (J : Sym (Fin n) k),
        LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l) f (σ • I) (σ • J) =
          LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l) f I J := by
  rw [isPermEquivariant_iff_isIntertwiningMap,
    ← Representation.mem_linHom_invariants_iff_isIntertwining]
  change (∀ σ : Equiv.Perm (Fin n),
      Representation.linHom (symPermRep n k) (symPermRep n l) σ f = f) ↔ _
  have hinv : (∀ σ : Equiv.Perm (Fin n),
        Representation.linHom (symPermRep n k) (symPermRep n l) σ f = f) ↔
      (monoidAlgebraEquivLinHom n k l).symm f ∈
        (Representation.ofMulAction ℝ (Equiv.Perm (Fin n))
          (Sym (Fin n) l × Sym (Fin n) k)).invariants := by
    rw [Representation.mem_invariants]
    refine forall_congr' fun σ => ?_
    have hcomp := LinearMap.congr_fun
      ((monoidAlgebraEquivLinHom n k l).symm.isIntertwining' σ) f
    simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap] at hcomp
    rw [← (EquivLike.injective (monoidAlgebraEquivLinHom n k l).symm).eq_iff, hcomp]
  rw [hinv, TauCeti.mem_invariants_ofMulAction_iff]
  constructor
  · intro h σ I J
    simpa [Prod.smul_mk] using h σ (I, J)
  · intro h σ p
    rcases p with ⟨I, J⟩
    simpa [Prod.smul_mk] using h σ I J

/-! ### Orbit-Sum Basis of $\Hom_{S_n}(S^k(\mathbb{R}^n), S^l(\mathbb{R}^n))$ -/

/-- Linear isomorphism between `S_n`-invariants of `MonoidAlgebra ℝ (Sym (Fin n) l × Sym (Fin n) k)`
and `SymEquivHom n k l`. -/
noncomputable def ofMulActionInvariantsEquivSymEquivHom (n k l : ℕ) :
    (Representation.ofMulAction ℝ (Equiv.Perm (Fin n))
        (Sym (Fin n) l × Sym (Fin n) k)).invariants ≃ₗ[ℝ] SymEquivHom n k l :=
  let e := monoidAlgebraEquivLinHom n k l
  let invEquiv :
      (Representation.ofMulAction ℝ (Equiv.Perm (Fin n))
          (Sym (Fin n) l × Sym (Fin n) k)).invariants ≃ₗ[ℝ]
        (Representation.linHom (symPermRep n k) (symPermRep n l)).invariants :=
    { toFun := fun v => ⟨e v.1, fun σ => by
        have h := LinearMap.congr_fun (e.isIntertwining' σ) v.1
        simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap] at h
        rw [← h, v.2 σ]⟩
      map_add' := fun _ _ => Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul e _ _)
      invFun := fun w => ⟨e.symm w.1, fun σ => by
        have h := LinearMap.congr_fun (e.symm.isIntertwining' σ) w.1
        simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap] at h
        rw [← h, w.2 σ]⟩
      left_inv := fun v => Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w => Subtype.ext (e.apply_symm_apply w.1) }
  invEquiv.trans
    (Representation.invariantsEquivIntertwiningMap (symPermRep n k) (symPermRep n l))

@[simp]
theorem toLinearMap_ofMulActionInvariantsEquivSymEquivHom (n k l : ℕ)
    (v : (Representation.ofMulAction ℝ (Equiv.Perm (Fin n))
      (Sym (Fin n) l × Sym (Fin n) k)).invariants) :
    (ofMulActionInvariantsEquivSymEquivHom n k l v).toLinearMap =
      monoidAlgebraEquivLinHom n k l v.1 := rfl

@[simp]
theorem coeff_ofMulActionInvariantsEquivSymEquivHom_symm (n k l : ℕ)
    (f : SymEquivHom n k l) (I : Sym (Fin n) l) (J : Sym (Fin n) k) :
    (((ofMulActionInvariantsEquivSymEquivHom n k l).symm f : _) :
        MonoidAlgebra ℝ (Sym (Fin n) l × Sym (Fin n) k)).coeff (I, J) =
      LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l) f.toLinearMap I J :=
  coeff_monoidAlgebraEquivLinHom_symm n k l f.toLinearMap I J

/-- **Proposition `\ref{basisorbits}`**: orbit-sum basis of
$\Hom_{S_n}(S^k(\mathbb{R}^n), S^l(\mathbb{R}^n))$ indexed by $S_n$-orbits on
`Sym (Fin n) l × Sym (Fin n) k`. -/
noncomputable def orbitSumEquivHomBasis (n k l : ℕ) :
    Basis (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n))
        (Sym (Fin n) l × Sym (Fin n) k)) ℝ (SymEquivHom n k l) :=
  (TauCeti.invariantOrbitSumBasis ℝ (Equiv.Perm (Fin n))
    (Sym (Fin n) l × Sym (Fin n) k)).map (ofMulActionInvariantsEquivSymEquivHom n k l)

@[simp]
theorem toMatrix_orbitSumEquivHomBasis (n k l : ℕ)
    (ω : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n))
      (Sym (Fin n) l × Sym (Fin n) k))
    (I : Sym (Fin n) l) (J : Sym (Fin n) k)
    [Decidable (Quotient.mk'' (I, J) = ω)] :
    LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l)
        (orbitSumEquivHomBasis n k l ω).toLinearMap I J =
      if Quotient.mk'' (I, J) = ω then 1 else 0 := by
  classical
  have hmap : (orbitSumEquivHomBasis n k l ω).toLinearMap =
      monoidAlgebraEquivLinHom n k l
        (TauCeti.invariantOrbitSumBasis ℝ (Equiv.Perm (Fin n))
          (Sym (Fin n) l × Sym (Fin n) k) ω :
            MonoidAlgebra ℝ (Sym (Fin n) l × Sym (Fin n) k)) := by
    rw [orbitSumEquivHomBasis, Basis.map_apply,
      toLinearMap_ofMulActionInvariantsEquivSymEquivHom]
  rw [hmap, toMatrix_monoidAlgebraEquivLinHom, TauCeti.coeff_invariantOrbitSumBasis,
    Set.indicator_apply, MulAction.orbitRel.Quotient.mem_orbit]
  by_cases h : Quotient.mk'' (I, J) = ω <;> simp [h]

/-! ### Orbit Basis Indexed by Bipartitions and Dimension $p_n(k, l)$ -/

/-- **Theorem `\ref{orbitbasisSn}`**: orbit basis $\{X_\pi\}$ of
$\Hom_{S_n}(S^k(\mathbb{R}^n), S^l(\mathbb{R}^n))$ indexed by $(k, l)$-bipartitions having at
most `n` blocks. -/
noncomputable def orbitBasisHom (n k l : ℕ) :
    Basis {π : Bipartition k l // π.parts.card ≤ n} ℝ (SymEquivHom n k l) :=
  (orbitSumEquivHomBasis n k l).reindex (orbitQuotientEquivBipartition n k l)

@[simp]
theorem toMatrix_orbitBasisHom (n k l : ℕ)
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (I : Sym (Fin n) l) (J : Sym (Fin n) k) :
    LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l)
        (orbitBasisHom n k l π).toLinearMap I J =
      if orbitBipartition (I, J) = π.1 then 1 else 0 := by
  classical
  rw [orbitBasisHom, Basis.reindex_apply, toMatrix_orbitSumEquivHomBasis]
  have hiff : Quotient.mk'' (I, J) = (orbitQuotientEquivBipartition n k l).symm π ↔
      orbitBipartition (I, J) = π.1 := by
    rw [Equiv.eq_symm_apply, Subtype.ext_iff, orbitQuotientEquivBipartition_mk]
  by_cases h : orbitBipartition (I, J) = π.1 <;> simp [hiff, h]

/-- **Theorem `\ref{orbitbasisSn}` (dimension)**:
$\dim_{\mathbb{R}} \Hom_{S_n}(S^k(\mathbb{R}^n), S^l(\mathbb{R}^n)) = p_n(k, l)$. -/
theorem finrank_symEquivHom (n k l : ℕ) :
    Module.finrank ℝ (SymEquivHom n k l) = pBounded n k l :=
  (Module.finrank_eq_card_basis (orbitSumEquivHomBasis n k l)).trans
    (card_orbitQuotient_eq_pBounded n k l)

/-- The `π`-coordinate of `f : SymEquivHom n k l` in the orbit basis equals its `(I, J)` matrix
entry for any `(I, J)` in the orbit corresponding to `π`. -/
theorem orbitBasisHom_repr_eq_toMatrix {n k l : ℕ} (f : SymEquivHom n k l)
    {π : {π : Bipartition k l // π.parts.card ≤ n}}
    {I : Sym (Fin n) l} {J : Sym (Fin n) k} (h : orbitBipartition (I, J) = π.1) :
    (orbitBasisHom n k l).repr f π =
      LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l) f.toLinearMap I J := by
  have hmk : (orbitQuotientEquivBipartition n k l).symm π = Quotient.mk'' (I, J) := by
    rw [Equiv.symm_apply_eq, Subtype.ext_iff, orbitQuotientEquivBipartition_mk, h]
  rw [orbitBasisHom, Basis.repr_reindex_apply, hmk]
  change (TauCeti.invariantOrbitSumBasis ℝ (Equiv.Perm (Fin n))
      (Sym (Fin n) l × Sym (Fin n) k)).repr
    ((ofMulActionInvariantsEquivSymEquivHom n k l).symm f) ⟦(I, J)⟧ = _
  rw [TauCeti.invariantOrbitSumBasis_repr_mk, coeff_ofMulActionInvariantsEquivSymEquivHom_symm]

/-- **Section 4 Corollary**: every equivariant linear map `f : SymEquivHom n k l` expands
uniquely as a linear combination of the orbit basis elements `{X_\pi}`. -/
theorem symEquivHom_eq_sum_orbitBasis {n k l : ℕ} (f : SymEquivHom n k l) :
    ∃! c : {π : Bipartition k l // π.parts.card ≤ n} → ℝ,
      f = ∑ π : {π : Bipartition k l // π.parts.card ≤ n}, c π • orbitBasisHom n k l π := by
  refine ⟨fun π => (orbitBasisHom n k l).repr f π,
    ((orbitBasisHom n k l).sum_repr f).symm, fun c hc => ?_⟩
  funext π
  rw [hc, map_sum, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

/-- Each orbit basis map `X_\pi` is the sum of the matrix units `E_{I,J}` over the orbit of
`(k, l)`-bipartition `π`. -/
theorem orbitBasisHom_eq_sum_matrixUnits {n k l : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n}) :
    (orbitBasisHom n k l π).toLinearMap =
      ∑ p ∈ Finset.univ.filter (fun p : Sym (Fin n) l × Sym (Fin n) k =>
          orbitBipartition p = π.1),
        symHomMatrixUnitBasis n k l p := by
  apply (LinearMap.toMatrix (symStdBasis n k) (symStdBasis n l)).injective
  ext I J
  simp only [map_sum, toMatrix_orbitBasisHom, toMatrix_symHomMatrixUnitBasis,
    Matrix.sum_apply, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]

/-! ### Injective $t$-Tuple Construction and Stabilizer Multiplicity -/

private theorem sum_fst_of_ofFn {k l t : ℕ} {π : Bipartition k l}
    {f : Fin t → ℕ × ℕ} (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts) :
    ∑ i : Fin t, (f i).1 = k := by
  have h := π.sum_fst
  rwa [← hf, Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn] at h

private theorem sum_snd_of_ofFn {k l t : ℕ} {π : Bipartition k l}
    {f : Fin t → ℕ × ℕ} (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts) :
    ∑ i : Fin t, (f i).2 = l := by
  have h := π.sum_snd
  rwa [← hf, Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn] at h

private theorem card_parts_eq_of_ofFn {k l t : ℕ} {π : Bipartition k l}
    {f : Fin t → ℕ × ℕ} (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts) :
    π.parts.card = t := by
  have h := congrArg Multiset.card hf
  simpa using h.symm

private theorem orbitBipartition_parts_eq {n k l : ℕ}
    (I : Sym (Fin n) l) (J : Sym (Fin n) k) :
    (orbitBipartition (I, J)).parts = (activeColors I J).val.map (fullProfile I J) := rfl

private theorem fullProfile_eq {n k l : ℕ}
    (I : Sym (Fin n) l) (J : Sym (Fin n) k) (c : Fin n) :
    fullProfile I J c = (Multiset.count c J.1, Multiset.count c I.1) := rfl

private theorem finset_univ_val_map_eq_ofFn' {t : ℕ} {α : Type*} (f : Fin t → α) :
    (Finset.univ : Finset (Fin t)).val.map f = ↑(List.ofFn f) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, List.ofFn_succ, ← Multiset.cons_coe]
    congr 1
    rw [Finset.map_val, Multiset.map_map]
    exact ih (f ∘ Fin.succ)

/-- Propagates injective spider labels `v : Fin t ↪ Fin n` along the block sizes
`f : Fin t → ℕ × ℕ` of a `(k, l)`-bipartition `π`, producing the unordered output/input pair
`(I, J) : Sym (Fin n) l × Sym (Fin n) k` (Steps 2–5 of the paper's blue-box procedure). -/
def propagateOrbitPair {n t : ℕ} (k l : ℕ) {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (v : Fin t ↪ Fin n) : Sym (Fin n) l × Sym (Fin n) k :=
  (⟨(Finset.univ : Finset (Fin t)).val.bind fun i => Multiset.replicate (f i).2 (v i), by
    simp only [Multiset.card_bind, Function.comp_def, Multiset.card_replicate]
    exact sum_snd_of_ofFn hf⟩,
   ⟨(Finset.univ : Finset (Fin t)).val.bind fun i => Multiset.replicate (f i).1 (v i), by
    simp only [Multiset.card_bind, Function.comp_def, Multiset.card_replicate]
    exact sum_fst_of_ofFn hf⟩)

theorem count_fst_propagateOrbitPair_apply {n k l t : ℕ} {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (v : Fin t ↪ Fin n) (i : Fin t) :
    Multiset.count (v i) (propagateOrbitPair k l f hf v).1.1 = (f i).2 := by
  simp only [propagateOrbitPair, Multiset.count_bind, Multiset.count_replicate]
  change (∑ j : Fin t, if v j = v i then (f j).2 else 0) = (f i).2
  simp [v.injective.eq_iff]

theorem count_snd_propagateOrbitPair_apply {n k l t : ℕ} {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (v : Fin t ↪ Fin n) (i : Fin t) :
    Multiset.count (v i) (propagateOrbitPair k l f hf v).2.1 = (f i).1 := by
  simp only [propagateOrbitPair, Multiset.count_bind, Multiset.count_replicate]
  change (∑ j : Fin t, if v j = v i then (f j).1 else 0) = (f i).1
  simp [v.injective.eq_iff]

theorem count_fst_propagateOrbitPair_of_notMem {n k l t : ℕ} {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (v : Fin t ↪ Fin n) {c : Fin n} (hc : c ∉ Set.range v) :
    Multiset.count c (propagateOrbitPair k l f hf v).1.1 = 0 := by
  simp only [propagateOrbitPair, Multiset.count_bind, Multiset.count_replicate]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hne : v j ≠ c := fun h => hc ⟨j, h⟩
  simp [hne]

theorem count_snd_propagateOrbitPair_of_notMem {n k l t : ℕ} {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (v : Fin t ↪ Fin n) {c : Fin n} (hc : c ∉ Set.range v) :
    Multiset.count c (propagateOrbitPair k l f hf v).2.1 = 0 := by
  simp only [propagateOrbitPair, Multiset.count_bind, Multiset.count_replicate]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hne : v j ≠ c := fun h => hc ⟨j, h⟩
  simp [hne]

/-- Any injective labeling `v : Fin t ↪ Fin n` of the blocks of `π` lands in the orbit
corresponding to `π`. -/
theorem orbitBipartition_propagateOrbitPair {n k l t : ℕ} {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (v : Fin t ↪ Fin n) :
    orbitBipartition (propagateOrbitPair k l f hf v) = π := by
  let I := (propagateOrbitPair k l f hf v).1
  let J := (propagateOrbitPair k l f hf v).2
  have hact : activeColors I J = Finset.univ.image v := by
    ext c
    rw [mem_activeColors_iff, Finset.mem_image]
    constructor
    · intro h
      by_contra hnot
      have hc : c ∉ Set.range v := fun ⟨j, hj⟩ => hnot ⟨j, Finset.mem_univ j, hj⟩
      exact h (by
        rw [fullProfile_eq, count_snd_propagateOrbitPair_of_notMem f hf v hc,
          count_fst_propagateOrbitPair_of_notMem f hf v hc])
    · rintro ⟨j, _, rfl⟩
      have hmem : f j ∈ π.parts := by
        rw [← hf]
        exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
      have hne := π.parts_ne_zero hmem
      rw [fullProfile_eq, count_snd_propagateOrbitPair_apply f hf v j,
        count_fst_propagateOrbitPair_apply f hf v j]
      exact hne
  ext1
  change (orbitBipartition (I, J)).parts = π.parts
  rw [orbitBipartition_parts_eq, hact, Finset.image_val_of_injOn v.injective.injOn,
    Multiset.map_map]
  have hcongr :
      (Finset.univ : Finset (Fin t)).val.map ((fullProfile I J) ∘ v) =
        (Finset.univ : Finset (Fin t)).val.map f := by
    refine Multiset.map_congr rfl fun i _ => ?_
    change fullProfile I J (v i) = f i
    rw [fullProfile_eq, count_snd_propagateOrbitPair_apply f hf v i,
      count_fst_propagateOrbitPair_apply f hf v i]
  rw [hcongr, finset_univ_val_map_eq_ofFn', hf]

/-- Translating an unordered pair produced by `propagateOrbitPair` by `σ : Equiv.Perm (Fin n)`
corresponds to postcomposing the injective label tuple `v` with `σ`. -/
theorem propagateOrbitPair_trans_perm {n k l t : ℕ} {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (σ : Equiv.Perm (Fin n)) (v : Fin t ↪ Fin n) :
    σ • propagateOrbitPair k l f hf v =
      propagateOrbitPair k l f hf (v.trans σ.toEmbedding) := by
  ext1
  · apply Sym.coe_injective
    rw [Prod.smul_fst, sym_smul_eq_map, Sym.coe_map]
    simp [propagateOrbitPair, Multiset.map_bind]
  · apply Sym.coe_injective
    rw [Prod.smul_snd, sym_smul_eq_map, Sym.coe_map]
    simp [propagateOrbitPair, Multiset.map_bind]

/-- Every `(I, J)` in the orbit of `π` arises from `propagateOrbitPair k l f hf` for some
injective `t`-tuple `v : Fin t ↪ Fin n`. -/
theorem mem_range_propagateOrbitPair {n k l t : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.1.parts)
    {p : Sym (Fin n) l × Sym (Fin n) k} (hp : orbitBipartition p = π.1) :
    p ∈ Set.range (propagateOrbitPair k l f hf) := by
  have ht : t ≤ n := (card_parts_eq_of_ofFn hf).symm.trans_le π.2
  let v₀ : Fin t ↪ Fin n := ⟨Fin.castLE ht, Fin.castLE_injective ht⟩
  have horb : orbitBipartition p = orbitBipartition (propagateOrbitPair k l f hf v₀) :=
    hp.trans (orbitBipartition_propagateOrbitPair f hf v₀).symm
  obtain ⟨σ, hσ⟩ := (orbitBipartition_eq_iff_mem_orbit p _).mp horb
  refine ⟨v₀.trans σ.toEmbedding, ?_⟩
  rw [← propagateOrbitPair_trans_perm, hσ]

private theorem propagateOrbitPair_perm_self {n k l t : ℕ} {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (τ : Equiv.Perm (Fin t)) (hτ : f ∘ τ = f) (v₀ : Fin t ↪ Fin n) :
    propagateOrbitPair k l f hf (τ.toEmbedding.trans v₀) =
      propagateOrbitPair k l f hf v₀ := by
  have hbind (g : ℕ × ℕ → ℕ) :
      ((Finset.univ : Finset (Fin t)).val.bind fun i =>
        Multiset.replicate (g (f i)) (v₀ (τ i))) =
      (Finset.univ : Finset (Fin t)).val.bind fun j =>
        Multiset.replicate (g (f j)) (v₀ j) := by
    have hfun : (fun i => Multiset.replicate (g (f i)) (v₀ (τ i))) =
        fun i => Multiset.replicate (g (f (τ i))) (v₀ (τ i)) := by
      funext i
      rw [← congrFun hτ i]
      rfl
    have hmap : (Finset.univ : Finset (Fin t)).val.map τ.toEmbedding =
        (Finset.univ : Finset (Fin t)).val := by
      rw [← Finset.map_val, Finset.map_univ_equiv]
    rw [hfun]
    calc
      ((Finset.univ : Finset (Fin t)).val.bind fun i =>
          Multiset.replicate (g (f (τ i))) (v₀ (τ i)))
        = ((Finset.univ : Finset (Fin t)).val.map τ.toEmbedding).bind fun j =>
            Multiset.replicate (g (f j)) (v₀ j) := by
          rw [Multiset.bind_map]
          rfl
      _ = (Finset.univ : Finset (Fin t)).val.bind fun j =>
            Multiset.replicate (g (f j)) (v₀ j) := by rw [hmap]
  ext1
  · apply Sym.coe_injective
    simpa [propagateOrbitPair] using hbind Prod.snd
  · apply Sym.coe_injective
    simpa [propagateOrbitPair] using hbind Prod.fst

private theorem propagateOrbitPair_mem_range {n k l t : ℕ} {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    {v v₀ : Fin t ↪ Fin n}
    (hv : propagateOrbitPair k l f hf v = propagateOrbitPair k l f hf v₀)
    (i : Fin t) : ∃ j : Fin t, v₀ j = v i := by
  by_contra hnot
  have hc : v i ∉ Set.range v₀ := fun ⟨j, hj⟩ => hnot ⟨j, hj⟩
  have h1 := count_fst_propagateOrbitPair_of_notMem f hf v₀ hc
  have h2 := count_snd_propagateOrbitPair_of_notMem f hf v₀ hc
  rw [← hv, count_fst_propagateOrbitPair_apply] at h1
  rw [← hv, count_snd_propagateOrbitPair_apply] at h2
  have hmem_pi : f i ∈ π.parts := by
    rw [← hf]
    exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact π.parts_ne_zero hmem_pi (Prod.ext h2 h1)

private noncomputable def fiberPropagateEquiv {n k l t : ℕ} {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (v₀ : Fin t ↪ Fin n) :
    {τ : Equiv.Perm (Fin t) // f ∘ τ = f} ≃
      {v : Fin t ↪ Fin n //
        propagateOrbitPair k l f hf v = propagateOrbitPair k l f hf v₀} where
  toFun τ := ⟨τ.1.toEmbedding.trans v₀, propagateOrbitPair_perm_self f hf τ.1 τ.2 v₀⟩
  invFun v :=
    let τ_fun : Fin t → Fin t := fun i =>
      Classical.choose (propagateOrbitPair_mem_range f hf v.2 i)
    have hτ_spec : ∀ i : Fin t, v₀ (τ_fun i) = v.1 i := fun i =>
      Classical.choose_spec (propagateOrbitPair_mem_range f hf v.2 i)
    have hτ_inj : Function.Injective τ_fun := by
      intro i₁ i₂ h
      exact v.1.injective (by rw [← hτ_spec i₁, ← hτ_spec i₂, h])
    let τ : Equiv.Perm (Fin t) :=
      Equiv.ofBijective τ_fun ((Finite.injective_iff_bijective).mp hτ_inj)
    have hτ_comp : f ∘ τ = f := by
      funext i
      have h1 : (f (τ i)).1 = (f i).1 := by
        have hv1 := congrArg (fun p => Multiset.count (v.1 i) p.2.1) v.2
        rw [count_snd_propagateOrbitPair_apply] at hv1
        rw [← count_snd_propagateOrbitPair_apply f hf v₀ (τ i),
          show v₀ (τ i) = v.1 i from hτ_spec i, ← hv1]
      have h2 : (f (τ i)).2 = (f i).2 := by
        have hv2 := congrArg (fun p => Multiset.count (v.1 i) p.1.1) v.2
        rw [count_fst_propagateOrbitPair_apply] at hv2
        rw [← count_fst_propagateOrbitPair_apply f hf v₀ (τ i),
          show v₀ (τ i) = v.1 i from hτ_spec i, ← hv2]
      exact Prod.ext h1 h2
    ⟨τ, hτ_comp⟩
  left_inv τ := by
    refine Subtype.ext (Equiv.ext fun i => v₀.injective ?_)
    exact Classical.choose_spec
      (propagateOrbitPair_mem_range f hf
        (propagateOrbitPair_perm_self f hf τ.1 τ.2 v₀) i)
  right_inv v := by
    refine Subtype.ext (Function.Embedding.ext fun i => ?_)
    exact Classical.choose_spec (propagateOrbitPair_mem_range f hf v.2 i)

private theorem image_propagateOrbitPair_eq_filter {n k l t : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.1.parts) :
    Finset.univ.image (propagateOrbitPair k l f hf) =
      Finset.univ.filter (fun p : Sym (Fin n) l × Sym (Fin n) k =>
        orbitBipartition p = π.1) := by
  ext p
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨v, rfl⟩
    exact orbitBipartition_propagateOrbitPair f hf v
  · intro hp
    exact mem_range_propagateOrbitPair π f hf hp

private theorem tupleOrbitHom_linearMap_eq {n k l t : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.1.parts) :
    (∑ p ∈ Finset.univ.image (propagateOrbitPair k l f hf),
        symHomMatrixUnitBasis n k l p) =
      (orbitBasisHom n k l π).toLinearMap := by
  rw [image_propagateOrbitPair_eq_filter π f hf, orbitBasisHom_eq_sum_matrixUnits π]

private theorem rawTupleOrbitHom_linearMap_eq {n k l t : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.1.parts) :
    (∑ v : Fin t ↪ Fin n, symHomMatrixUnitBasis n k l (propagateOrbitPair k l f hf v)) =
      (Fintype.card {τ : Equiv.Perm (Fin t) // f ∘ τ = f}) •
        (orbitBasisHom n k l π).toLinearMap := by
  rw [← tupleOrbitHom_linearMap_eq π f hf, Finset.smul_sum]
  symm
  calc
    ∑ p ∈ Finset.univ.image (propagateOrbitPair k l f hf),
        Fintype.card {τ : Equiv.Perm (Fin t) // f ∘ τ = f} • symHomMatrixUnitBasis n k l p
      = ∑ p ∈ Finset.univ.image (propagateOrbitPair k l f hf),
          ∑ _v ∈ Finset.univ.filter (fun v : Fin t ↪ Fin n =>
            propagateOrbitPair k l f hf v = p),
          symHomMatrixUnitBasis n k l p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rcases Finset.mem_image.mp hp with ⟨v₀, _, rfl⟩
        rw [Finset.sum_const, ← Fintype.card_subtype,
          Fintype.card_congr (fiberPropagateEquiv f hf v₀)]
    _ = ∑ p ∈ Finset.univ.image (propagateOrbitPair k l f hf),
          ∑ v ∈ Finset.univ.filter (fun v : Fin t ↪ Fin n =>
            propagateOrbitPair k l f hf v = p),
          symHomMatrixUnitBasis n k l (propagateOrbitPair k l f hf v) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun v hv => ?_
        rw [(Finset.mem_filter.mp hv).2]
    _ = ∑ v : Fin t ↪ Fin n, symHomMatrixUnitBasis n k l (propagateOrbitPair k l f hf v) :=
        Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
          (t := Finset.univ.image (propagateOrbitPair k l f hf))
          (fun v _ => Finset.mem_image_of_mem _ (Finset.mem_univ v)) _

/-- Repaired injective-tuple construction of the orbit basis element $X_\pi$ (Paper Blue Box
steps 1–5 and App. A), summing matrix units over the deduplicated image of `propagateOrbitPair`.
-/
noncomputable def tupleOrbitHom {n k l t : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.1.parts) :
    SymEquivHom n k l where
  toLinearMap := ∑ p ∈ Finset.univ.image (propagateOrbitPair k l f hf),
    symHomMatrixUnitBasis n k l p
  isIntertwining' σ := by
    rw [tupleOrbitHom_linearMap_eq π f hf]
    exact (orbitBasisHom n k l π).isIntertwining' σ

@[simp]
theorem tupleOrbitHom_toLinearMap {n k l t : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.1.parts) :
    (tupleOrbitHom π f hf).toLinearMap =
      ∑ p ∈ Finset.univ.image (propagateOrbitPair k l f hf),
        symHomMatrixUnitBasis n k l p := rfl

/-- The deduplicated injective-tuple construction `tupleOrbitHom` equals `orbitBasisHom n k l π`.
-/
theorem tupleOrbitHom_eq_orbitBasisHom {n k l t : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.1.parts) :
    tupleOrbitHom π f hf = orbitBasisHom n k l π :=
  Representation.IntertwiningMap.ext (tupleOrbitHom_linearMap_eq π f hf)

/-- Literal un-deduplicated sum of matrix units over all injective `t`-tuples `v : Fin t ↪ Fin n`,
corresponding to the un-deduplicated wording of Paper Blue Box / App. A. -/
noncomputable def rawTupleOrbitHom {n k l t : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.1.parts) :
    SymEquivHom n k l where
  toLinearMap := ∑ v : Fin t ↪ Fin n,
    symHomMatrixUnitBasis n k l (propagateOrbitPair k l f hf v)
  isIntertwining' σ := by
    rw [rawTupleOrbitHom_linearMap_eq π f hf]
    exact ((Fintype.card {τ : Equiv.Perm (Fin t) // f ∘ τ = f}) •
      orbitBasisHom n k l π).isIntertwining' σ

@[simp]
theorem rawTupleOrbitHom_toLinearMap {n k l t : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.1.parts) :
    (rawTupleOrbitHom π f hf).toLinearMap =
      ∑ v : Fin t ↪ Fin n,
        symHomMatrixUnitBasis n k l (propagateOrbitPair k l f hf v) := rfl

/-- The raw injective-tuple sum `rawTupleOrbitHom` equals `orbitBasisHom n k l π` scaled by the
cardinality of the block-permutation stabilizer `{τ : Equiv.Perm (Fin t) // f ∘ τ = f}`. -/
theorem rawTupleOrbitHom_eq_card_stabilizer_smul {n k l t : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.1.parts) :
    rawTupleOrbitHom π f hf =
      (Fintype.card {τ : Equiv.Perm (Fin t) // f ∘ τ = f}) • orbitBasisHom n k l π :=
  Representation.IntertwiningMap.ext (rawTupleOrbitHom_linearMap_eq π f hf)

/-- The raw injective-tuple sum agrees with `orbitBasisHom n k l π` if and only if `π` has no
repeated blocks (`π.1.parts.Nodup`). -/
theorem rawTupleOrbitHom_eq_orbitBasisHom_iff_nodup {n k l t : ℕ}
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.1.parts) :
    rawTupleOrbitHom π f hf = orbitBasisHom n k l π ↔ π.1.parts.Nodup := by
  have hnodup : Function.Injective f ↔ π.1.parts.Nodup := by
    rw [← hf, Multiset.coe_nodup, List.nodup_ofFn]
  have hcard : Fintype.card {τ : Equiv.Perm (Fin t) // f ∘ τ = f} = 1 ↔
      Function.Injective f := by
    constructor
    · intro h1 i j hij
      by_contra hne
      let τ : Equiv.Perm (Fin t) := Equiv.swap i j
      have hτ : f ∘ τ = f := by
        funext x
        change f (Equiv.swap i j x) = f x
        by_cases hxi : x = i
        · subst hxi
          simpa [τ] using hij.symm
        · by_cases hxj : x = j
          · subst hxj
            simpa [τ] using hij
          · simp [Equiv.swap_apply_of_ne_of_ne hxi hxj]
      have hne_one : (⟨1, rfl⟩ : {τ : Equiv.Perm (Fin t) // f ∘ τ = f}) ≠ ⟨τ, hτ⟩ := by
        intro heq
        have hperm := congrArg Subtype.val heq
        have hswap := congrArg (fun p : Equiv.Perm (Fin t) => p i) hperm
        simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, τ] at hswap
        exact hne hswap
      have hgt : 1 < Fintype.card {τ : Equiv.Perm (Fin t) // f ∘ τ = f} :=
        Fintype.one_lt_card_iff.mpr ⟨⟨1, rfl⟩, ⟨τ, hτ⟩, hne_one⟩
      omega
    · intro hinj
      refine Fintype.card_eq_one_iff.mpr ⟨⟨1, rfl⟩, fun ⟨τ, hτ⟩ => Subtype.ext ?_⟩
      exact Equiv.ext fun i => hinj (congrFun hτ i)
  rw [rawTupleOrbitHom_eq_card_stabilizer_smul π f hf, ← hnodup, ← hcard]
  constructor
  · intro heq
    have hcoeff := congrArg (fun x => (orbitBasisHom n k l).repr x π) heq
    simp only [map_nsmul, Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_eq_same, nsmul_eq_mul, mul_one] at hcoeff
    exact Nat.cast_injective (R := ℝ) (by simpa using hcoeff)
  · intro h1
    rw [h1, one_smul]

end Papers.arxiv_2503_11276
