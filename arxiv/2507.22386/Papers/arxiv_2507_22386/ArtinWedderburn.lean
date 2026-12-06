module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Rook sums in the symmetric
   group algebra", arXiv:2507.22386, https://arxiv.org/abs/2507.22386. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Localization.Away.Basic
import Papers.arxiv_2507_22386.SpechtStandardCommRing
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
import TauCeti.RepresentationTheory.Symmetric.Specht.SumOfSquares

/-!
# Artin–Wedderburn Decomposition of `k[S_n]` over Commutative Rings

This module formalizes the canonical `k`-algebra isomorphism (`AW` in Theorem `thm.IJ.rep` of
Darij Grinberg, *Rook sums in the symmetric group algebra*)
$$k[S_n] \xrightarrow{\;\sim\;} \prod_{\mu \vdash n} \mathrm{End}_k(S^\mu)$$
over any commutative ring `k` in which `n!` is a unit (`IsUnit ((n.factorial : ℕ) : k)`), proved
under standard Lean axioms without external megatheorems:

1. **Canonical Artin–Wedderburn map** (`artinWedderburnHom`): sends `a ∈ k[S_n]` to the family
   `fun μ ↦ Representation.asAlgebraHom (spechtModule (R := k) μ).ρ a`.
2. **Explicit character-trace inverse and `ℚ`-isomorphism** (`artinWedderburnEquivRat`): using
   column orthogonality of Specht characters against the identity class
   (`TauCeti.sum_finrank_spechtModule_mul_spechtChar`), the explicit character-trace linear map is
   a left inverse to `artinWedderburnHom ℚ n`, yielding injectivity and—by the dimension identity
   `n! = ∑_{\mu \vdash n} (f^\mu)^2` (`TauCeti.sum_sq_standardCount`)—bijectivity over `ℚ`, so the
   character-trace map is a two-sided inverse over `ℚ`.
3. **Descent via `ℤ[1/n!]` and specialization to `[CommRing k]`** (`artinWedderburnHom_bijective`,
   `artinWedderburnEquiv`): in the standard polytabloid basis of `S^\mu`, the action matrices of
   permutations commute with arbitrary ring homomorphisms between commutative rings in which `n!`
   is invertible. The two-sided inverse identities descend along the injective map
   `Localization.Away (n.factorial : ℤ) →+* ℚ` and specialize along the universal localization
   lift `Localization.Away (n.factorial : ℤ) →+* k`.

## Main declarations

* `Papers.arxiv_2507_22386.artinWedderburnHom`: canonical `k`-algebra homomorphism
  `MonoidAlgebra k (Equiv.Perm (Fin n)) →ₐ[k] ∀ μ : n.Partition, Module.End k (spechtModule μ)`.
* `Papers.arxiv_2507_22386.artinWedderburnEquivRat`: the `ℚ`-algebra isomorphism for `ℚ[S_n]`.
* `Papers.arxiv_2507_22386.artinWedderburnHom_bijective`: bijectivity of `artinWedderburnHom k n`
  whenever `IsUnit ((n.factorial : ℕ) : k)`.
* `Papers.arxiv_2507_22386.artinWedderburnEquiv`: the `k`-algebra isomorphism `AW` over any
  commutative ring `k` with `IsUnit ((n.factorial : ℕ) : k)`.
* `Papers.arxiv_2507_22386.spechtModuleEndBasisCommRing`,
  `Papers.arxiv_2507_22386.finrank_end_spechtModule_commRing`: standard matrix basis and free
  rank `(f^\mu)^2` of `Module.End k (spechtModule (R := k) μ)`.

## Source correspondence

* `rooksn.tex`: Section 2.9.1, Theorem `thm.IJ.rep` (the map `AW`
  and its `k`-algebra isomorphism property when `n!` is invertible in `k`) and Corollary
  `cor.num-avoid` (`dim_k End_k(S^λ) = (f^λ)^2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22386

open TauCeti TauCeti.YoungTableau
open scoped BigOperators

section Hom

/-- **The canonical Artin–Wedderburn `k`-algebra homomorphism `AW`** sending `a ∈ k[S_n]` to its
action on each Specht module `S^μ` (`μ ⊢ n`). -/
noncomputable def artinWedderburnHom (k : Type*) [CommRing k] (n : ℕ) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) →ₐ[k]
      ∀ μ : n.Partition, Module.End k (TauCeti.spechtModule (R := k) μ) :=
  AlgHom.pi fun μ ↦ Representation.asAlgebraHom (TauCeti.spechtModule (R := k) μ).ρ

/-- Unapplied definitional equality for `artinWedderburnHom`. -/
theorem artinWedderburnHom_def (k : Type*) [CommRing k] (n : ℕ) :
    artinWedderburnHom k n =
      AlgHom.pi fun μ ↦ Representation.asAlgebraHom (TauCeti.spechtModule (R := k) μ).ρ := by
  rfl

/-- Evaluating `artinWedderburnHom k n a` at a partition `μ` gives the `k[S_n]`-action of `a` on
`spechtModule (R := k) μ`. -/
@[simp]
theorem artinWedderburnHom_apply (k : Type*) [CommRing k] (n : ℕ)
    (a : MonoidAlgebra k (Equiv.Perm (Fin n))) (μ : n.Partition) :
    artinWedderburnHom k n a μ =
      Representation.asAlgebraHom (TauCeti.spechtModule (R := k) μ).ρ a := by
  rfl

/-- Constructive decidable equality on standard Young tableaux via `DFunLike.coe_injective`. -/
local instance instDecidableEqSYT (D : YoungDiagram) :
    DecidableEq (TauCeti.StandardYoungTableau D) :=
  fun T U ↦ decidable_of_iff (⇑T = ⇑U) DFunLike.coe_injective.eq_iff

/-- Standard `k`-basis of `Module.End k (spechtModule (R := k) μ)` indexed by pairs of standard
Young tableaux when `n!` is invertible in `k`. -/
noncomputable def spechtModuleEndBasisCommRing (k : Type*) [CommRing k] {n : ℕ}
    (hn : IsUnit ((n.factorial : ℕ) : k)) (μ : n.Partition) :
    Module.Basis
      (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ) ×
        TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ))
      k (Module.End k (TauCeti.spechtModule (R := k) μ)) :=
  (Matrix.stdBasis k
    (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ))
    (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ))).map
      (LinearMap.toMatrix (spechtModuleStandardBasisCommRing k hn μ)
        (spechtModuleStandardBasisCommRing k hn μ)).symm

/-- Free rank `(f^μ)^2` of `Module.End k (spechtModule (R := k) μ)` when `n!` is invertible in
`k`. -/
theorem finrank_end_spechtModule_commRing (k : Type*) [CommRing k] [StrongRankCondition k]
    {n : ℕ} (hn : IsUnit ((n.factorial : ℕ) : k)) (μ : n.Partition) :
    Module.finrank k (Module.End k (TauCeti.spechtModule (R := k) μ)) =
      TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 := by
  rw [Module.finrank_eq_card_basis (spechtModuleEndBasisCommRing k hn μ), Fintype.card_prod,
    ← TauCeti.standardCount_def, sq]

end Hom

section MatrixAndRat

private abbrev SYT {n : ℕ} (μ : n.Partition) : Type :=
  TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)

private noncomputable def spechtMat (R : Type*) [CommRing R] {n : ℕ}
    (hR : IsUnit ((n.factorial : ℕ) : R)) (μ : n.Partition) :
    Module.End R (TauCeti.spechtModule (R := R) μ) ≃ₐ[R] Matrix (SYT μ) (SYT μ) R :=
  LinearMap.toMatrixAlgEquiv (spechtModuleStandardBasisCommRing R hR μ)

private noncomputable def ρMat (R : Type*) [CommRing R] {n : ℕ}
    (hR : IsUnit ((n.factorial : ℕ) : R)) (μ : n.Partition) (w : Equiv.Perm (Fin n)) :
    Matrix (SYT μ) (SYT μ) R :=
  spechtMat R hR μ ((TauCeti.spechtModule (R := R) μ).ρ w)

private noncomputable def awMatHom (R : Type*) [CommRing R] {n : ℕ}
    (hR : IsUnit ((n.factorial : ℕ) : R)) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) →ₐ[R] ∀ μ : n.Partition, Matrix (SYT μ) (SYT μ) R :=
  (AlgEquiv.piCongrRight fun μ ↦ spechtMat R hR μ).toAlgHom.comp (artinWedderburnHom R n)

private theorem awMatHom_single_one (R : Type*) [CommRing R] {n : ℕ}
    (hR : IsUnit ((n.factorial : ℕ) : R)) (w : Equiv.Perm (Fin n)) (μ : n.Partition) :
    awMatHom R hR (MonoidAlgebra.single w 1) μ = ρMat R hR μ w := by
  simp [awMatHom, ρMat]

private theorem map_ringHom_polytabloid {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {D : YoungDiagram} (t : YoungTableau D) :
    MonoidAlgebra.map φ.toAddMonoidHom (polytabloid (R := R) t) = polytabloid (R := S) t := by
  rw [polytabloid_eq_sum, polytabloid_eq_sum, MonoidAlgebra.map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ext m
  simp [MonoidAlgebra.smul_single, MonoidAlgebra.map_single]

private theorem map_ringHom_smul_monoidAlgebra {M R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (r : R) (v : MonoidAlgebra R M) :
    MonoidAlgebra.map φ.toAddMonoidHom (r • v) = φ r • MonoidAlgebra.map φ.toAddMonoidHom v := by
  ext m; simp [map_mul]

private theorem map_ringHom_permModule_ρ {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {D : YoungDiagram} (g : Equiv.Perm (Fin D.card))
    (v : (permutationModule (R := R) (shapePartition D)).V) :
    MonoidAlgebra.map φ.toAddMonoidHom ((permutationModule (R := R) (shapePartition D)).ρ g v) =
      (permutationModule (R := S) (shapePartition D)).ρ g
        (MonoidAlgebra.map φ.toAddMonoidHom v) := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, MonoidAlgebra.map_add, hx, hy, MonoidAlgebra.map_add, map_add]
  | single m r =>
    simp [Representation.ofMulAction_single, MonoidAlgebra.map_single]

private theorem coe_spechtModule_ρ_apply (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition)
    (w : Equiv.Perm (Fin n)) (x : TauCeti.spechtModule (R := R) μ) :
    (((TauCeti.spechtModule (R := R) μ).ρ w x : TauCeti.spechtModule (R := R) μ) :
      (permutationModule (R := R) (shapePartition (YoungDiagram.ofPartition μ))).V) =
      (permutationModule (R := R) (shapePartition (YoungDiagram.ofPartition μ))).ρ
        ((finCongr (YoungDiagram.card_ofPartition μ).symm).permCongrHom w)
        (x : (permutationModule (R := R) (shapePartition (YoungDiagram.ofPartition μ))).V) :=
  rfl

private theorem map_ρMat {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (hR : IsUnit ((n.factorial : ℕ) : R)) (hS : IsUnit ((n.factorial : ℕ) : S))
    (μ : n.Partition) (w : Equiv.Perm (Fin n)) :
    (ρMat R hR μ w).map φ = ρMat S hS μ w := by
  let bR := spechtModuleStandardBasisCommRing R hR μ
  let bS := spechtModuleStandardBasisCommRing S hS μ
  ext P Q
  have hexpR : (TauCeti.spechtModule (R := R) μ).ρ w (bR Q) =
      ∑ T : SYT μ, ρMat R hR μ w T Q • bR T := by
    have h := (bR.sum_repr ((TauCeti.spechtModule (R := R) μ).ρ w (bR Q))).symm
    simp only [ρMat, spechtMat, LinearMap.toMatrixAlgEquiv_apply, bR]
    exact h
  have hexpS : (TauCeti.spechtModule (R := S) μ).ρ w (bS Q) =
      ∑ T : SYT μ, ρMat S hS μ w T Q • bS T := by
    have h := (bS.sum_repr ((TauCeti.spechtModule (R := S) μ).ρ w (bS Q))).symm
    simp only [ρMat, spechtMat, LinearMap.toMatrixAlgEquiv_apply, bS]
    exact h
  have hcoeR : MonoidAlgebra.map φ.toAddMonoidHom
      (((TauCeti.spechtModule (R := R) μ).ρ w (bR Q) : TauCeti.spechtModule (R := R) μ) :
        (permutationModule (R := R) (shapePartition (YoungDiagram.ofPartition μ))).V) =
      ∑ T : SYT μ, φ (ρMat R hR μ w T Q) • polytabloid (R := S) T.toTableau := by
    rw [hexpR, Submodule.coe_sum, MonoidAlgebra.map_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, map_ringHom_smul_monoidAlgebra,
      coe_spechtModuleStandardBasisCommRing, map_ringHom_polytabloid]
  have hcoeS :
      (((TauCeti.spechtModule (R := S) μ).ρ w (bS Q) : TauCeti.spechtModule (R := S) μ) :
        (permutationModule (R := S) (shapePartition (YoungDiagram.ofPartition μ))).V) =
      ∑ T : SYT μ, ρMat S hS μ w T Q • polytabloid (R := S) T.toTableau := by
    rw [hexpS, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, coe_spechtModuleStandardBasisCommRing]
  rw [coe_spechtModule_ρ_apply, coe_spechtModuleStandardBasisCommRing, map_ringHom_permModule_ρ,
    map_ringHom_polytabloid] at hcoeR
  rw [coe_spechtModule_ρ_apply, coe_spechtModuleStandardBasisCommRing] at hcoeS
  have hsum : ∑ T : SYT μ, φ (ρMat R hR μ w T Q) • polytabloid (R := S) T.toTableau =
      ∑ T : SYT μ, ρMat S hS μ w T Q • polytabloid (R := S) T.toTableau :=
    hcoeR.symm.trans hcoeS
  exact Fintype.linearIndependent_iff.mp
    (linearIndependent_polytabloid_commRing S (YoungDiagram.ofPartition μ))
    (fun T ↦ φ (ρMat R hR μ w T Q) - ρMat S hS μ w T Q)
    (by simp_rw [sub_smul, Finset.sum_sub_distrib, hsum, sub_self]) P |> sub_eq_zero.mp

private theorem map_awMatHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (hR : IsUnit ((n.factorial : ℕ) : R)) (hS : IsUnit ((n.factorial : ℕ) : S))
    (a : MonoidAlgebra R (Equiv.Perm (Fin n))) (μ : n.Partition) :
    (awMatHom R hR a μ).map φ =
      awMatHom S hS (MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) φ a) μ := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => ext i j; simp
  | add x y hx hy =>
    ext i j
    have hxij := congrFun (congrFun hx i) j
    have hyij := congrFun (congrFun hy i) j
    simp only [Matrix.map_apply] at hxij hyij
    simp [hxij, hyij]
  | single w r =>
    have hsr : MonoidAlgebra.single w r = r • MonoidAlgebra.single w (1 : R) := by simp
    have hss : MonoidAlgebra.single w (φ r) = φ r • MonoidAlgebra.single w (1 : S) := by simp
    rw [MonoidAlgebra.mapRingHom_single, hsr, hss, map_smul, Pi.smul_apply, awMatHom_single_one,
      map_smul, Pi.smul_apply, awMatHom_single_one]
    ext i j
    have hm := congrFun (congrFun (map_ρMat φ hR hS μ w) i) j
    simp only [Matrix.map_apply] at hm
    simp [map_mul, hm]

private noncomputable def invFac (R : Type*) [CommRing R] {n : ℕ}
    (hR : IsUnit ((n.factorial : ℕ) : R)) : R :=
  ((hR.unit⁻¹ : Rˣ) : R)

private theorem invFac_mul (R : Type*) [CommRing R] {n : ℕ}
    (hR : IsUnit ((n.factorial : ℕ) : R)) :
    invFac R hR * ((n.factorial : ℕ) : R) = 1 :=
  calc
    invFac R hR * ((n.factorial : ℕ) : R) = ((hR.unit⁻¹ : Rˣ) : R) * (hR.unit : R) := by
      rw [invFac, hR.unit_spec]
    _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

private theorem map_invFac {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (hR : IsUnit ((n.factorial : ℕ) : R)) (hS : IsUnit ((n.factorial : ℕ) : S)) :
    φ (invFac R hR) = invFac S hS := by
  have h1 : φ (invFac R hR) * ((n.factorial : ℕ) : S) = 1 := by
    rw [← map_natCast φ, ← map_mul, invFac_mul, map_one]
  calc
    φ (invFac R hR) = φ (invFac R hR) * (((n.factorial : ℕ) : S) * invFac S hS) := by
      rw [mul_comm _ (invFac S hS), invFac_mul, mul_one]
    _ = invFac S hS := by rw [← mul_assoc, h1, one_mul]

private noncomputable def awMatInv (R : Type*) [CommRing R] {n : ℕ}
    (hR : IsUnit ((n.factorial : ℕ) : R)) :
    (∀ μ : n.Partition, Matrix (SYT μ) (SYT μ) R) →ₗ[R]
      MonoidAlgebra R (Equiv.Perm (Fin n)) where
  toFun M :=
    ∑ w : Equiv.Perm (Fin n),
      MonoidAlgebra.single w
        (invFac R hR * ∑ μ : n.Partition,
          (TauCeti.standardCount (YoungDiagram.ofPartition μ) : R) *
            Matrix.trace (ρMat R hR μ w⁻¹ * M μ))
  map_add' M N := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Pi.add_apply, mul_add, Matrix.trace_add, Finset.sum_add_distrib,
      MonoidAlgebra.single_add]
  map_smul' r M := by
    simp only [RingHom.id_apply, Finset.smul_sum, MonoidAlgebra.smul_single, smul_eq_mul]
    refine Finset.sum_congr rfl fun w _ ↦ congrArg (MonoidAlgebra.single w) ?_
    exact (calc
      r * (invFac R hR * ∑ μ : n.Partition,
          (TauCeti.standardCount (YoungDiagram.ofPartition μ) : R) *
            (ρMat R hR μ w⁻¹ * M μ).trace)
        = invFac R hR * (r * ∑ μ : n.Partition,
            (TauCeti.standardCount (YoungDiagram.ofPartition μ) : R) *
              (ρMat R hR μ w⁻¹ * M μ).trace) := by ring
      _ = invFac R hR * ∑ μ : n.Partition,
            (TauCeti.standardCount (YoungDiagram.ofPartition μ) : R) *
              (ρMat R hR μ w⁻¹ * (r • M) μ).trace := by
        rw [Finset.mul_sum]
        refine congrArg (invFac R hR * ·) (Finset.sum_congr rfl fun μ _ ↦ ?_)
        rw [Pi.smul_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_left_comm]).symm

private theorem map_matrix_mul {m R S : Type*} [Fintype m] [CommRing R] [CommRing S]
    (φ : R →+* S) (A B : Matrix m m R) :
    (A * B).map φ = A.map φ * B.map φ := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private theorem map_matrix_trace {m R S : Type*} [Fintype m] [CommRing R] [CommRing S]
    (φ : R →+* S) (A : Matrix m m R) :
    φ A.trace = (A.map φ).trace := by
  simp [Matrix.trace, Matrix.diag, map_sum]

private theorem map_awMatInv {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (hR : IsUnit ((n.factorial : ℕ) : R)) (hS : IsUnit ((n.factorial : ℕ) : S))
    (M : ∀ μ : n.Partition, Matrix (SYT μ) (SYT μ) R) :
    MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) φ (awMatInv R hR M) =
      awMatInv S hS (fun μ ↦ (M μ).map φ) := by
  simp only [awMatInv, LinearMap.coe_mk, AddHom.coe_mk, map_sum, MonoidAlgebra.mapRingHom_single]
  refine Finset.sum_congr rfl fun w _ ↦ congrArg (MonoidAlgebra.single w) ?_
  rw [map_mul, map_invFac φ hR hS, map_sum]
  refine congrArg (invFac S hS * ·) (Finset.sum_congr rfl fun μ _ ↦ ?_)
  rw [map_mul, map_natCast, map_matrix_trace, map_matrix_mul, map_ρMat φ hR hS μ w⁻¹]

private theorem trace_ρMat_rat {n : ℕ} (hQ : IsUnit ((n.factorial : ℕ) : ℚ))
    (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (ρMat ℚ hQ μ σ).trace = (TauCeti.spechtChar μ σ : ℚ) := by
  rw [TauCeti.spechtChar_cast, FDRep.character]
  exact (LinearMap.trace_eq_matrix_trace ℚ (spechtModuleStandardBasisCommRing ℚ hQ μ)
    ((TauCeti.spechtModule (R := ℚ) μ).ρ σ)).symm

private theorem sum_standardCount_mul_trace_ρMat_rat {n : ℕ}
    (hQ : IsUnit ((n.factorial : ℕ) : ℚ)) (σ : Equiv.Perm (Fin n)) :
    invFac ℚ hQ * ∑ μ : n.Partition,
        (TauCeti.standardCount (YoungDiagram.ofPartition μ) : ℚ) * (ρMat ℚ hQ μ σ).trace =
      if σ = 1 then 1 else 0 := by
  have hsum : ∑ μ : n.Partition,
      (TauCeti.standardCount (YoungDiagram.ofPartition μ) : ℚ) * (ρMat ℚ hQ μ σ).trace =
        ((∑ μ : n.Partition,
          (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : ℤ) *
            TauCeti.spechtChar μ σ : ℤ) : ℚ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Int.cast_mul, Int.cast_natCast, TauCeti.finrank_spechtModule, trace_ρMat_rat hQ]
  rw [hsum, TauCeti.sum_finrank_spechtModule_mul_spechtChar]
  split_ifs with h1
  · rw [Int.cast_natCast, invFac_mul ℚ hQ]
  · rw [Int.cast_zero, mul_zero]

private theorem awMatInv_awMatHom_rat {n : ℕ} (hQ : IsUnit ((n.factorial : ℕ) : ℚ))
    (a : MonoidAlgebra ℚ (Equiv.Perm (Fin n))) :
    awMatInv ℚ hQ (awMatHom ℚ hQ a) = a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single u r =>
    have hsr : MonoidAlgebra.single u r = r • MonoidAlgebra.single u (1 : ℚ) := by simp
    rw [hsr, map_smul, map_smul]
    refine congrArg (r • ·) ?_
    simp only [awMatInv, LinearMap.coe_mk, AddHom.coe_mk]
    have hterm : ∀ w : Equiv.Perm (Fin n),
        invFac ℚ hQ * ∑ μ : n.Partition,
          (TauCeti.standardCount (YoungDiagram.ofPartition μ) : ℚ) *
            Matrix.trace (ρMat ℚ hQ μ w⁻¹ * awMatHom ℚ hQ (MonoidAlgebra.single u 1) μ) =
          if w = u then 1 else 0 := fun w ↦ by
      have hmul : ∀ μ : n.Partition,
          ρMat ℚ hQ μ w⁻¹ * awMatHom ℚ hQ (MonoidAlgebra.single u 1) μ =
            ρMat ℚ hQ μ (w⁻¹ * u) := fun μ ↦ by
        rw [awMatHom_single_one, ρMat, ρMat, ρMat, ← map_mul, ← map_mul]
      simp_rw [hmul]
      rw [sum_standardCount_mul_trace_ρMat_rat hQ (w⁻¹ * u)]
      simp only [inv_mul_eq_one, eq_comm]
    simp_rw [hterm]
    rw [Finset.sum_eq_single u (fun w _ hwu ↦ by simp [hwu]) (by simp)]
    simp

private theorem finrank_monoidAlgebra_perm_rat (n : ℕ) :
    Module.finrank ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n))) = n.factorial := by
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Equiv.Perm (Fin n)) ℚ),
    Fintype.card_perm, Fintype.card_fin]

private theorem finrank_pi_end_spechtModule_rat (n : ℕ) :
    Module.finrank ℚ (∀ μ : n.Partition, Module.End ℚ (TauCeti.spechtModule (R := ℚ) μ)) =
      n.factorial := by
  have hQ : IsUnit ((n.factorial : ℕ) : ℚ) :=
    isUnit_iff_ne_zero.mpr (by exact_mod_cast n.factorial_ne_zero)
  rw [Module.finrank_pi_fintype ℚ]
  simp_rw [finrank_end_spechtModule_commRing ℚ hQ]
  exact TauCeti.sum_sq_standardCount n

private theorem artinWedderburnHom_rat_bijective (n : ℕ) :
    Function.Bijective (artinWedderburnHom ℚ n) := by
  have hQ : IsUnit ((n.factorial : ℕ) : ℚ) :=
    isUnit_iff_ne_zero.mpr (by exact_mod_cast n.factorial_ne_zero)
  have hinj_mat : Function.Injective (awMatHom ℚ hQ) :=
    Function.LeftInverse.injective (awMatInv_awMatHom_rat hQ)
  have hinj : Function.Injective (artinWedderburnHom ℚ n) := fun x y hxy ↦
    hinj_mat (by simp [awMatHom, hxy])
  have hinj_lin : Function.Injective (artinWedderburnHom ℚ n).toLinearMap := hinj
  have hdim : Module.finrank ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n))) =
      Module.finrank ℚ (∀ μ : n.Partition, Module.End ℚ (TauCeti.spechtModule (R := ℚ) μ)) :=
    (finrank_monoidAlgebra_perm_rat n).trans (finrank_pi_end_spechtModule_rat n).symm
  have hsurj_lin : Function.Surjective (artinWedderburnHom ℚ n).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj_lin
  exact ⟨hinj, hsurj_lin⟩

/-- **The Artin–Wedderburn `ℚ`-algebra isomorphism**
`ℚ[S_n] ≃ₐ[ℚ] ∀ μ : n.Partition, Module.End ℚ (spechtModule (R := ℚ) μ)`. -/
noncomputable def artinWedderburnEquivRat (n : ℕ) :
    MonoidAlgebra ℚ (Equiv.Perm (Fin n)) ≃ₐ[ℚ]
      ∀ μ : n.Partition, Module.End ℚ (TauCeti.spechtModule (R := ℚ) μ) :=
  AlgEquiv.ofBijective (artinWedderburnHom ℚ n) (artinWedderburnHom_rat_bijective n)

/-- Evaluating `artinWedderburnEquivRat n` agrees with `artinWedderburnHom ℚ n`. -/
@[simp]
theorem artinWedderburnEquivRat_apply (n : ℕ) (a : MonoidAlgebra ℚ (Equiv.Perm (Fin n))) :
    artinWedderburnEquivRat n a = artinWedderburnHom ℚ n a := by
  rfl

/-- Coercing `artinWedderburnEquivRat n` to a `ℚ`-algebra homomorphism recovers
`artinWedderburnHom ℚ n`. -/
@[simp]
theorem coe_artinWedderburnEquivRat_toAlgHom (n : ℕ) :
    (artinWedderburnEquivRat n :
      MonoidAlgebra ℚ (Equiv.Perm (Fin n)) →ₐ[ℚ]
        ∀ μ : n.Partition, Module.End ℚ (TauCeti.spechtModule (R := ℚ) μ)) =
      artinWedderburnHom ℚ n := by
  rfl

private theorem awMatHom_awMatInv_rat {n : ℕ} (hQ : IsUnit ((n.factorial : ℕ) : ℚ))
    (M : ∀ μ : n.Partition, Matrix (SYT μ) (SYT μ) ℚ) :
    awMatHom ℚ hQ (awMatInv ℚ hQ M) = M := by
  have hbij : Function.Bijective (awMatHom ℚ hQ) :=
    (AlgEquiv.piCongrRight fun μ ↦ spechtMat ℚ hQ μ).bijective.comp
      (artinWedderburnHom_rat_bijective n)
  obtain ⟨a, rfl⟩ := hbij.2 M
  rw [awMatInv_awMatHom_rat hQ a]

private noncomputable def elemMat (R : Type*) [CommRing R] {n : ℕ} (μ₀ : n.Partition)
    (P Q : SYT μ₀) : ∀ μ : n.Partition, Matrix (SYT μ) (SYT μ) R :=
  Pi.single μ₀ (Matrix.single P Q (1 : R))

private theorem map_elemMat {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (μ₀ : n.Partition) (P Q : SYT μ₀) :
    (fun μ ↦ (elemMat R μ₀ P Q μ).map φ) = elemMat S μ₀ P Q := by
  funext μ; ext i j
  by_cases hμ : μ = μ₀
  · subst hμ; simp [elemMat, Matrix.single]
  · simp [elemMat, Pi.single_eq_of_ne hμ]

private theorem matrix_pi_eq_sum_elemMat (R : Type*) [CommRing R] {n : ℕ}
    (M : ∀ μ : n.Partition, Matrix (SYT μ) (SYT μ) R) :
    M = ∑ μ₀ : n.Partition, ∑ P : SYT μ₀, ∑ Q : SYT μ₀,
      M μ₀ P Q • elemMat R μ₀ P Q := by
  funext ν; ext i j
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ν
    (fun μ₀ _ hne ↦ Finset.sum_eq_zero fun P _ ↦ Finset.sum_eq_zero fun Q _ ↦ by
      simp [elemMat, Pi.single_eq_of_ne hne.symm])
    (by simp)]
  simp only [elemMat, Pi.single_eq_same]
  rw [Finset.sum_eq_single i
    (fun P _ hPi ↦ Finset.sum_eq_zero fun Q _ ↦ by simp [Matrix.single, hPi]) (by simp),
    Finset.sum_eq_single j (fun Q _ hQj ↦ by simp [Matrix.single, hQj]) (by simp)]
  simp [Matrix.single]

end MatrixAndRat

section OverCommRing

private abbrev LocInt (n : ℕ) : Type :=
  Localization.Away (n.factorial : ℤ)

private theorem isUnit_factorial_locInt (n : ℕ) :
    IsUnit ((n.factorial : ℕ) : LocInt n) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := LocInt n) (n.factorial : ℤ)

private noncomputable def locIntToRat (n : ℕ) : LocInt n →+* ℚ :=
  IsLocalization.Away.lift (g := Int.castRingHom ℚ) (n.factorial : ℤ)
    (show IsUnit (Int.castRingHom ℚ (n.factorial : ℤ)) by simp [n.factorial_ne_zero])

private theorem locIntToRat_injective (n : ℕ) : Function.Injective (locIntToRat n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨z, ⟨_, m, rfl⟩⟩, hsec⟩ := IsLocalization.surj (Submonoid.powers (n.factorial : ℤ)) x
  dsimp only at hsec
  have hz0 : (z : ℚ) = 0 := by
    have hq := congrArg (locIntToRat n) hsec
    rw [map_mul, hx, zero_mul, locIntToRat, IsLocalization.Away.lift_eq] at hq
    simpa using hq.symm
  have hz : z = 0 := Int.cast_eq_zero.mp hz0
  rw [hz, map_zero, map_pow] at hsec
  have hunit : IsUnit ((algebraMap ℤ (LocInt n) (n.factorial : ℤ)) ^ m) :=
    (IsLocalization.Away.algebraMap_isUnit (S := LocInt n) (n.factorial : ℤ)).pow m
  exact hunit.mul_left_eq_zero.mp (by simpa [mul_comm] using hsec)

private noncomputable def locIntLift (k : Type*) [CommRing k] (n : ℕ)
    (hn : IsUnit ((n.factorial : ℕ) : k)) : LocInt n →+* k :=
  IsLocalization.Away.lift (g := Int.castRingHom k) (n.factorial : ℤ)
    (show IsUnit (Int.castRingHom k (n.factorial : ℤ)) by simpa using hn)

private theorem awMatInv_awMatHom_single_locInt (n : ℕ) (u : Equiv.Perm (Fin n)) :
    awMatInv (LocInt n) (isUnit_factorial_locInt n)
        (awMatHom (LocInt n) (isUnit_factorial_locInt n) (MonoidAlgebra.single u 1)) =
      MonoidAlgebra.single u 1 := by
  have hQ : IsUnit ((n.factorial : ℕ) : ℚ) :=
    isUnit_iff_ne_zero.mpr (by exact_mod_cast n.factorial_ne_zero)
  apply MonoidAlgebra.map_injective (locIntToRat n).toAddMonoidHom (locIntToRat_injective n)
  change MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (locIntToRat n) _ =
    MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (locIntToRat n) _
  rw [map_awMatInv (locIntToRat n) (isUnit_factorial_locInt n) hQ]
  simp_rw [map_awMatHom (locIntToRat n) (isUnit_factorial_locInt n) hQ,
    MonoidAlgebra.mapRingHom_single, map_one]
  exact awMatInv_awMatHom_rat hQ (MonoidAlgebra.single u 1)

private theorem awMatHom_awMatInv_elemMat_locInt (n : ℕ) (μ₀ : n.Partition)
    (P Q : SYT μ₀) :
    awMatHom (LocInt n) (isUnit_factorial_locInt n)
        (awMatInv (LocInt n) (isUnit_factorial_locInt n) (elemMat (LocInt n) μ₀ P Q)) =
      elemMat (LocInt n) μ₀ P Q := by
  have hQ : IsUnit ((n.factorial : ℕ) : ℚ) :=
    isUnit_iff_ne_zero.mpr (by exact_mod_cast n.factorial_ne_zero)
  funext ν; ext i j
  apply locIntToRat_injective n
  change ((awMatHom (LocInt n) (isUnit_factorial_locInt n) _ ν).map (locIntToRat n)) i j =
    ((elemMat (LocInt n) μ₀ P Q ν).map (locIntToRat n)) i j
  rw [map_awMatHom (locIntToRat n) (isUnit_factorial_locInt n) hQ,
    map_awMatInv (locIntToRat n) (isUnit_factorial_locInt n) hQ,
    map_elemMat (locIntToRat n) μ₀ P Q, awMatHom_awMatInv_rat hQ]
  exact congrArg (fun f : ∀ μ : n.Partition, Matrix (SYT μ) (SYT μ) ℚ ↦ f ν i j)
    (map_elemMat (locIntToRat n) μ₀ P Q).symm

private theorem awMatInv_awMatHom_commRing (k : Type*) [CommRing k] (n : ℕ)
    (hn : IsUnit ((n.factorial : ℕ) : k)) (a : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    awMatInv k hn (awMatHom k hn a) = a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single u r =>
    have hsr : MonoidAlgebra.single u r = r • MonoidAlgebra.single u (1 : k) := by simp
    rw [hsr, map_smul, map_smul]
    refine congrArg (r • ·) ?_
    have hloc := congrArg (MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (locIntLift k n hn))
      (awMatInv_awMatHom_single_locInt n u)
    rw [map_awMatInv (locIntLift k n hn) (isUnit_factorial_locInt n) hn] at hloc
    simp_rw [map_awMatHom (locIntLift k n hn) (isUnit_factorial_locInt n) hn,
      MonoidAlgebra.mapRingHom_single, map_one] at hloc
    exact hloc

private theorem awMatHom_awMatInv_commRing (k : Type*) [CommRing k] (n : ℕ)
    (hn : IsUnit ((n.factorial : ℕ) : k))
    (M : ∀ μ : n.Partition, Matrix (SYT μ) (SYT μ) k) :
    awMatHom k hn (awMatInv k hn M) = M := by
  have helem : ∀ (μ₀ : n.Partition) (P Q : SYT μ₀),
      awMatHom k hn (awMatInv k hn (elemMat k μ₀ P Q)) = elemMat k μ₀ P Q := fun μ₀ P Q ↦ by
    funext ν
    have hloc := congrArg (fun F : ∀ μ : n.Partition, Matrix (SYT μ) (SYT μ) (LocInt n) ↦
      (F ν).map (locIntLift k n hn)) (awMatHom_awMatInv_elemMat_locInt n μ₀ P Q)
    change (awMatHom (LocInt n) (isUnit_factorial_locInt n) _ ν).map (locIntLift k n hn) =
      (elemMat (LocInt n) μ₀ P Q ν).map (locIntLift k n hn) at hloc
    rw [map_awMatHom (locIntLift k n hn) (isUnit_factorial_locInt n) hn,
      map_awMatInv (locIntLift k n hn) (isUnit_factorial_locInt n) hn,
      map_elemMat (locIntLift k n hn) μ₀ P Q] at hloc
    exact hloc.trans (congrFun (map_elemMat (locIntLift k n hn) μ₀ P Q) ν)
  have hlin : ∀ M : ∀ μ : n.Partition, Matrix (SYT μ) (SYT μ) k,
      awMatHom k hn (awMatInv k hn M) =
        ((awMatHom k hn).toLinearMap.comp (awMatInv k hn)) M := fun _ ↦ rfl
  rw [hlin, matrix_pi_eq_sum_elemMat k M]
  simp_rw [map_sum, map_smul, ← hlin, helem]

/-- **Bijectivity of the Artin–Wedderburn map** over any commutative ring `k` in which `n!` is
invertible. -/
theorem artinWedderburnHom_bijective (k : Type*) [CommRing k] (n : ℕ)
    (hn : IsUnit ((n.factorial : ℕ) : k)) :
    Function.Bijective (artinWedderburnHom k n) := by
  let E := AlgEquiv.piCongrRight fun μ ↦ spechtMat k hn μ
  have hbij_mat : Function.Bijective (awMatHom k hn) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨awMatInv k hn, awMatInv_awMatHom_commRing k n hn, awMatHom_awMatInv_commRing k n hn⟩
  refine ⟨fun x y hxy ↦ hbij_mat.1 (by simp [awMatHom, hxy]), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hbij_mat.2 (E y)
  exact ⟨x, E.injective hx⟩

/-- **The Artin–Wedderburn `k`-algebra isomorphism**: when `n!` is invertible in a commutative ring
`k`, `k[S_n]` is canonically `k`-algebra isomorphic via `artinWedderburnHom k n` to
`∀ μ : n.Partition, Module.End k (spechtModule (R := k) μ)`. -/
noncomputable def artinWedderburnEquiv (k : Type*) [CommRing k] (n : ℕ)
    (hn : IsUnit ((n.factorial : ℕ) : k)) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) ≃ₐ[k]
      ∀ μ : n.Partition, Module.End k (TauCeti.spechtModule (R := k) μ) :=
  AlgEquiv.ofBijective (artinWedderburnHom k n) (artinWedderburnHom_bijective k n hn)

/-- Evaluating `artinWedderburnEquiv k n hn` agrees with `artinWedderburnHom k n`. -/
@[simp]
theorem artinWedderburnEquiv_apply (k : Type*) [CommRing k] (n : ℕ)
    (hn : IsUnit ((n.factorial : ℕ) : k)) (a : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    artinWedderburnEquiv k n hn a = artinWedderburnHom k n a := by
  rfl

/-- Coercing `artinWedderburnEquiv k n hn` to a `k`-algebra homomorphism recovers
`artinWedderburnHom k n`. -/
@[simp]
theorem coe_artinWedderburnEquiv_toAlgHom (k : Type*) [CommRing k] (n : ℕ)
    (hn : IsUnit ((n.factorial : ℕ) : k)) :
    (artinWedderburnEquiv k n hn :
      MonoidAlgebra k (Equiv.Perm (Fin n)) →ₐ[k]
        ∀ μ : n.Partition, Module.End k (TauCeti.spechtModule (R := k) μ)) =
      artinWedderburnHom k n := by
  rfl

end OverCommRing

end Papers.arxiv_2507_22386
