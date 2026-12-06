module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric M. Schmid Jr., Fernando Tohmé, and
   William Chin, "Sheaf Subcategories of Quiver Representations", arXiv:2510.23580,
   https://arxiv.org/abs/2510.23580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23580.ComparisonProjectives
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.RepresentationTheory.Quiver.Acyclic.PathAlgebra
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Opposite
public import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional
public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Section 6.6 (Part 1): Idempotent Corner Algebras and $\mathrm{mod}\text{-}kQ$

This module formalizes the algebra-level half of Section 6.6 (Proposition 6.8, first claim) and the
foundational category $\mathrm{mod}\text{-}kQ$ of finite-dimensional right $kQ$-modules:

* `sigmaIdempotent`, `isIdempotentElem_sigmaIdempotent`, `cornerAlgEquivReducedPathAlgebra`: for
  $A = kQ$, $e = \sum_{u \in \Sigma} e_u$, and $B = eAe$, there is a canonical $k$-algebra
  isomorphism $B \cong kQ_\Sigma$ (Proposition 6.8).
* `pathOp`, `pathUnop`, `pathOpEquiv`, `opPathAlgebraAlgEquiv`: path reversal gives
  $(kQ)^{\mathrm{op}} \cong k(Q^{\mathrm{op}})$, matching right $kQ$-modules with covariant
  representations of $Q^{\mathrm{op}}$ (contravariant $k$-linear representations of
  $\mathrm{Paths}(Q)$).
* `ModkQ`, `modkQEquivFinDimPathModule`, `FinDimRightMod`, `finDimRightModEquivModkQ`,
  `finDimCornerRightModEquivModReduced`: the abelian $k$-linear category $\mathrm{mod}\text{-}kQ$
  and its equivalences with finite-dimensional right $kQ$-modules and right $B$-modules.
* `CornerLeftIdeal`, `algResMod`, `algCoindMod`, `algResCoindAdjunction`, `finDimAlgResMod`,
  `finDimAlgCoindMod`, `finDimAlgResCoindAdjunction`: the $(A, B)$-bimodule $Ae$, the idempotent
  restriction functor $i^* = (-)e$, and the bimodule coinduction functor
  $i_* = \mathrm{Hom}_B(Ae, -)$ on right modules.
-/

public section

namespace Papers.arxiv_2510_23580

open CategoryTheory CategoryTheory.Limits Opposite Quiver TauCeti
open scoped ModuleCat

universe u v w'

/-! ### Part 1: Corner Algebra Isomorphism $B = e(kQ)e \cong kQ_\Sigma$ -/

section CornerAlgebra

variable (k : Type w') [CommSemiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- The idempotent $e = \sum_{u \in \Sigma} e_u \in kQ$ attached to a vertex subset $\Sigma$
(Section 6.6, line 907). -/
noncomputable def sigmaIdempotent (U : Set Q) : pathAlgebra k Q :=
  @Finset.sum (ReducedQuiver Q U) (pathAlgebra k Q) _
    (@Finset.univ (ReducedQuiver Q U) (Fintype.ofFinite (ReducedQuiver Q U)))
    fun u ↦ PathAlgebra.vertexIdempotent k u.val

theorem sigmaIdempotent_eq_sum (U : Set Q) [Fintype (ReducedQuiver Q U)] :
    sigmaIdempotent k U =
      ∑ u : ReducedQuiver Q U, PathAlgebra.vertexIdempotent k u.val :=
  Finset.sum_congr (congrArg (@Finset.univ (ReducedQuiver Q U)) (Subsingleton.elim _ _))
    fun _ _ ↦ rfl

theorem sigmaIdempotent_mul_ofPath_of_mem {U : Set Q} {x : TauCeti.Quiver.TotalPath Q}
    (hx : x.2.1 ∈ U) :
    sigmaIdempotent k U * PathAlgebra.ofPath x = PathAlgebra.ofPath x := by
  let _ : Fintype (ReducedQuiver Q U) := Fintype.ofFinite (ReducedQuiver Q U)
  rw [sigmaIdempotent_eq_sum, Finset.sum_mul,
    Finset.sum_eq_single_of_mem (⟨x.2.1, hx⟩ : ReducedQuiver Q U) (Finset.mem_univ _)]
  · exact PathAlgebra.vertexIdempotent_mul_ofPath x.2.2
  · intro u _ hu
    have hval : u.val ≠ x.2.1 := fun h ↦ hu (ReducedQuiver.ext h)
    exact PathAlgebra.vertexIdempotent_mul_ofPath_of_ne x hval

theorem sigmaIdempotent_mul_ofPath_of_not_mem {U : Set Q} {x : TauCeti.Quiver.TotalPath Q}
    (hx : x.2.1 ∉ U) :
    sigmaIdempotent k U * PathAlgebra.ofPath x = 0 := by
  let _ : Fintype (ReducedQuiver Q U) := Fintype.ofFinite (ReducedQuiver Q U)
  rw [sigmaIdempotent_eq_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hval : u.val ≠ x.2.1 := fun h ↦ hx (h ▸ u.prop)
  exact PathAlgebra.vertexIdempotent_mul_ofPath_of_ne x hval

theorem ofPath_mul_sigmaIdempotent_of_mem {U : Set Q} {x : TauCeti.Quiver.TotalPath Q}
    (hx : x.1 ∈ U) :
    PathAlgebra.ofPath x * sigmaIdempotent k U = PathAlgebra.ofPath x := by
  let _ : Fintype (ReducedQuiver Q U) := Fintype.ofFinite (ReducedQuiver Q U)
  rw [sigmaIdempotent_eq_sum, Finset.mul_sum,
    Finset.sum_eq_single_of_mem (⟨x.1, hx⟩ : ReducedQuiver Q U) (Finset.mem_univ _)]
  · exact PathAlgebra.ofPath_mul_vertexIdempotent x.2.2
  · intro u _ hu
    have hval : u.val ≠ x.1 := fun h ↦ hu (ReducedQuiver.ext h)
    exact PathAlgebra.ofPath_mul_vertexIdempotent_of_ne x hval

theorem ofPath_mul_sigmaIdempotent_of_not_mem {U : Set Q} {x : TauCeti.Quiver.TotalPath Q}
    (hx : x.1 ∉ U) :
    PathAlgebra.ofPath x * sigmaIdempotent k U = 0 := by
  let _ : Fintype (ReducedQuiver Q U) := Fintype.ofFinite (ReducedQuiver Q U)
  rw [sigmaIdempotent_eq_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hval : u.val ≠ x.1 := fun h ↦ hx (h ▸ u.prop)
  exact PathAlgebra.ofPath_mul_vertexIdempotent_of_ne x hval

/-- The element $e = \sum_{u \in \Sigma} e_u$ is an idempotent in $kQ$. -/
theorem isIdempotentElem_sigmaIdempotent (U : Set Q) :
    IsIdempotentElem (sigmaIdempotent k U) := by
  let _ : Fintype (ReducedQuiver Q U) := Fintype.ofFinite (ReducedQuiver Q U)
  change sigmaIdempotent k U * sigmaIdempotent k U = sigmaIdempotent k U
  conv_lhs => rhs; rw [sigmaIdempotent_eq_sum]
  conv_rhs => rw [sigmaIdempotent_eq_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [PathAlgebra.vertexIdempotent_eq_single, ← PathAlgebra.ofPath_eq_single]
  exact sigmaIdempotent_mul_ofPath_of_mem k u.prop

/-- Path-expansion assignment from paths in $Q_\Sigma$ to elements of the corner $e(kQ)e$. -/
noncomputable def reducedTotalPathToCorner (U : Set Q)
    (x : TauCeti.Quiver.TotalPath (ReducedQuiver Q U)) :
    (isIdempotentElem_sigmaIdempotent k U).Corner :=
  ⟨PathAlgebra.ofPath ⟨x.1.val, x.2.1.val, expandReducedPath x.2.2⟩,
    (Subsemigroup.mem_corner_iff (isIdempotentElem_sigmaIdempotent k U)).mpr
      ⟨sigmaIdempotent_mul_ofPath_of_mem k x.2.1.prop,
       ofPath_mul_sigmaIdempotent_of_mem k x.1.prop⟩⟩

theorem reducedCorner_hcomp (U : Set Q) {u w z : ReducedQuiver Q U}
    (P : Path u w) (Q_p : Path z u) :
    reducedTotalPathToCorner k U ⟨u, w, P⟩ * reducedTotalPathToCorner k U ⟨z, u, Q_p⟩ =
      reducedTotalPathToCorner k U ⟨z, w, Q_p.comp P⟩ :=
  Subtype.ext <| by
    change PathAlgebra.ofPath ⟨u.val, w.val, expandReducedPath P⟩ *
        PathAlgebra.ofPath ⟨z.val, u.val, expandReducedPath Q_p⟩ =
      PathAlgebra.ofPath ⟨z.val, w.val, expandReducedPath (Q_p.comp P)⟩
    rw [PathAlgebra.ofPath_mul_ofPath_of_comp, expandReducedPath_comp]

theorem reducedCorner_hzero (U : Set Q)
    {x y : TauCeti.Quiver.TotalPath (ReducedQuiver Q U)} (hne : y.2.1 ≠ x.1) :
    reducedTotalPathToCorner k U x * reducedTotalPathToCorner k U y = 0 :=
  Subtype.ext <| by
    have hval : y.2.1.val ≠ x.1.val := fun h ↦ hne (ReducedQuiver.ext h)
    change PathAlgebra.ofPath ⟨x.1.val, x.2.1.val, expandReducedPath x.2.2⟩ *
        PathAlgebra.ofPath ⟨y.1.val, y.2.1.val, expandReducedPath y.2.2⟩ = 0
    rw [PathAlgebra.ofPath_eq_single, PathAlgebra.ofPath_eq_single,
      PathAlgebra.single_mul_single_of_not_composable hval]

theorem reducedCorner_hone (U : Set Q) :
    @Finset.sum (ReducedQuiver Q U) (isIdempotentElem_sigmaIdempotent k U).Corner _
      (@Finset.univ (ReducedQuiver Q U) (Fintype.ofFinite (ReducedQuiver Q U)))
      (fun v ↦ reducedTotalPathToCorner k U ⟨v, v, Path.nil⟩) = 1 := by
  let _ : Fintype (ReducedQuiver Q U) := Fintype.ofFinite (ReducedQuiver Q U)
  apply Subtype.ext
  have hval_sum : ∀ s : Finset (ReducedQuiver Q U),
      (∑ v ∈ s, reducedTotalPathToCorner k U ⟨v, v, Path.nil⟩).1 =
        ∑ v ∈ s, (reducedTotalPathToCorner k U ⟨v, v, Path.nil⟩).1 := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, IsIdempotentElem.Corner.val_add, ih]
  change (∑ v, reducedTotalPathToCorner k U ⟨v, v, Path.nil⟩).1 = sigmaIdempotent k U
  rw [hval_sum]
  conv_rhs => rw [sigmaIdempotent_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  change PathAlgebra.ofPath ⟨u.val, u.val, Path.nil⟩ = PathAlgebra.vertexIdempotent k u.val
  rw [PathAlgebra.ofPath_eq_single, PathAlgebra.vertexIdempotent_eq_single]

/-- Canonical $k$-algebra homomorphism $kQ_\Sigma \to e(kQ)e$ induced by path expansion. -/
noncomputable def reducedPathAlgebraToCorner (U : Set Q) :
    pathAlgebra k (ReducedQuiver Q U) →ₐ[k] (isIdempotentElem_sigmaIdempotent k U).Corner :=
  PathAlgebra.liftAlgHom k (reducedTotalPathToCorner k U)
    (reducedCorner_hcomp k U) (reducedCorner_hzero k U) (reducedCorner_hone k U)

@[simp]
theorem reducedPathAlgebraToCorner_ofPath (U : Set Q)
    (x : TauCeti.Quiver.TotalPath (ReducedQuiver Q U)) :
    (reducedPathAlgebraToCorner k U (PathAlgebra.ofPath x)).1 =
      PathAlgebra.ofPath ⟨x.1.val, x.2.1.val, expandReducedPath x.2.2⟩ :=
  congrArg Subtype.val
    (PathAlgebra.liftAlgHom_ofPath k (reducedTotalPathToCorner k U)
      (reducedCorner_hcomp k U) (reducedCorner_hzero k U) (reducedCorner_hone k U) x)

omit [Finite Q] in
private theorem expandTotalPath_injective (U : Set Q) :
    Function.Injective (fun x : TauCeti.Quiver.TotalPath (ReducedQuiver Q U) ↦
      (⟨x.1.val, x.2.1.val, expandReducedPath x.2.2⟩ : TauCeti.Quiver.TotalPath Q)) := by
  rintro ⟨u₁, w₁, P₁⟩ ⟨u₂, w₂, P₂⟩ h
  have hu : u₁ = u₂ :=
    ReducedQuiver.ext (congrArg (fun z : TauCeti.Quiver.TotalPath Q ↦ z.1) h)
  have hw : w₁ = w₂ :=
    ReducedQuiver.ext (congrArg (fun z : TauCeti.Quiver.TotalPath Q ↦ z.2.1) h)
  subst hu hw
  injection h with _ h₂
  injection h₂ with _ hp
  have hP : P₁ = P₂ :=
    (expandReducedPathEquiv U u₁ w₁).injective
      (((expandReducedPathEquiv_apply P₁).trans hp).trans
        (expandReducedPathEquiv_apply P₂).symm)
  subst hP
  rfl

theorem reducedPathAlgebraToCorner_bijective (U : Set Q) :
    Function.Bijective (reducedPathAlgebraToCorner k U) := by
  constructor
  · intro f g hfg
    suffices ∀ d : pathAlgebra k (ReducedQuiver Q U),
        (pathAlgebraBasis k Q).repr (reducedPathAlgebraToCorner k U d).1 =
          Finsupp.mapDomain
            (fun x : TauCeti.Quiver.TotalPath (ReducedQuiver Q U) ↦
              (⟨x.1.val, x.2.1.val, expandReducedPath x.2.2⟩ : TauCeti.Quiver.TotalPath Q))
            ((pathAlgebraBasis k (ReducedQuiver Q U)).repr d) by
      have hf := this f
      have hg := this g
      have hval : (pathAlgebraBasis k Q).repr (reducedPathAlgebraToCorner k U f).1 =
          (pathAlgebraBasis k Q).repr (reducedPathAlgebraToCorner k U g).1 :=
        congrArg (fun z ↦ (pathAlgebraBasis k Q).repr z.1) hfg
      rw [hf, hg] at hval
      exact (pathAlgebraBasis k (ReducedQuiver Q U)).repr.injective
        (Finsupp.mapDomain_injective (expandTotalPath_injective U) hval)
    intro d
    induction d using PathAlgebra.induction_linear with
    | zero =>
      simp only [map_zero, IsIdempotentElem.Corner.val_zero, Finsupp.mapDomain_zero]
    | add d₁ d₂ hd₁ hd₂ =>
      rw [map_add, IsIdempotentElem.Corner.val_add, map_add, hd₁, hd₂, map_add,
        Finsupp.mapDomain_add]
    | single x c =>
      rw [PathAlgebra.single_eq_smul_ofPath, map_smul, IsIdempotentElem.Corner.val_smul,
        reducedPathAlgebraToCorner_ofPath, map_smul, map_smul, Finsupp.mapDomain_smul]
      congr 1
      rw [PathAlgebra.ofPath_eq_single, PathAlgebra.ofPath_eq_single,
        TauCeti.pathAlgebraBasis_repr_single, TauCeti.pathAlgebraBasis_repr_single,
        Finsupp.mapDomain_single]
  · intro b
    let he := isIdempotentElem_sigmaIdempotent k U
    suffices ∀ y : pathAlgebra k Q, he.compress y ∈ Set.range (reducedPathAlgebraToCorner k U) by
      exact Set.mem_range.mp (by simpa only [he.compress_val b] using this b.1)
    intro y
    induction y using PathAlgebra.induction_linear with
    | zero =>
      exact ⟨0, by simp⟩
    | add y₁ y₂ hy₁ hy₂ =>
      obtain ⟨z₁, hz₁⟩ := hy₁
      obtain ⟨z₂, hz₂⟩ := hy₂
      exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂, he.compress_add]⟩
    | single x c =>
      obtain ⟨a, d, p⟩ := x
      rw [PathAlgebra.single_eq_smul_ofPath, he.compress_smul]
      by_cases ha : a ∈ U
      · by_cases hd : d ∈ U
        · let u : ReducedQuiver Q U := ⟨a, ha⟩
          let w : ReducedQuiver Q U := ⟨d, hd⟩
          let P : Path u w := (expandReducedPathEquiv U u w).symm p
          have hP : expandReducedPath P = p := by
            rw [← expandReducedPathEquiv_apply, Equiv.apply_symm_apply]
          refine ⟨c • PathAlgebra.ofPath ⟨u, w, P⟩, Subtype.ext ?_⟩
          rw [map_smul, IsIdempotentElem.Corner.val_smul, reducedPathAlgebraToCorner_ofPath,
            IsIdempotentElem.Corner.val_smul, he.val_compress]
          dsimp only [u, w]
          rw [hP, sigmaIdempotent_mul_ofPath_of_mem k hd, ofPath_mul_sigmaIdempotent_of_mem k ha]
        · refine ⟨0, Subtype.ext ?_⟩
          rw [map_zero, IsIdempotentElem.Corner.val_zero, IsIdempotentElem.Corner.val_smul,
            he.val_compress, sigmaIdempotent_mul_ofPath_of_not_mem k hd, zero_mul, smul_zero]
      · refine ⟨0, Subtype.ext ?_⟩
        rw [map_zero, IsIdempotentElem.Corner.val_zero, IsIdempotentElem.Corner.val_smul,
          he.val_compress, mul_assoc, ofPath_mul_sigmaIdempotent_of_not_mem k ha, mul_zero,
          smul_zero]

/-- Proposition 6.8, first claim (line 911): the corner
algebra $B = e(kQ)e$ for $e = \sum_{u \in \Sigma} e_u$ is canonically isomorphic as a $k$-algebra to
the path algebra $kQ_\Sigma$ of the reduced quiver. -/
noncomputable def cornerAlgEquivReducedPathAlgebra (U : Set Q) :
    (isIdempotentElem_sigmaIdempotent k U).Corner ≃ₐ[k] pathAlgebra k (ReducedQuiver Q U) :=
  (AlgEquiv.ofBijective (reducedPathAlgebraToCorner k U)
    (reducedPathAlgebraToCorner_bijective k U)).symm

@[simp]
theorem cornerAlgEquivReducedPathAlgebra_symm_ofPath (U : Set Q)
    (x : TauCeti.Quiver.TotalPath (ReducedQuiver Q U)) :
    ((cornerAlgEquivReducedPathAlgebra k U).symm (PathAlgebra.ofPath x)).1 =
      PathAlgebra.ofPath ⟨x.1.val, x.2.1.val, expandReducedPath x.2.2⟩ :=
  reducedPathAlgebraToCorner_ofPath k U x

@[simp]
theorem cornerAlgEquivReducedPathAlgebra_symm_vertexIdempotent (U : Set Q)
    (u : ReducedQuiver Q U) :
    ((cornerAlgEquivReducedPathAlgebra k U).symm (PathAlgebra.vertexIdempotent k u)).1 =
      PathAlgebra.vertexIdempotent k u.val := by
  rw [PathAlgebra.vertexIdempotent_eq_single, ← PathAlgebra.ofPath_eq_single,
    cornerAlgEquivReducedPathAlgebra_symm_ofPath]
  change PathAlgebra.ofPath ⟨u.val, u.val, Path.nil⟩ = PathAlgebra.vertexIdempotent k u.val
  rw [PathAlgebra.ofPath_eq_single, PathAlgebra.vertexIdempotent_eq_single]

end CornerAlgebra

section SigmaIdempotentFilter

/-- Explicit sum presentation $e = \sum_{v \in Q_0,\, v \in \Sigma} e_v$. -/
theorem sigmaIdempotent_eq_sum_filter (k : Type w') [CommSemiring k] {Q : Type u} [Quiver.{v} Q]
    (U : Set Q) [Fintype Q] [DecidablePred (· ∈ U)] :
    sigmaIdempotent k U =
      ∑ v ∈ Finset.univ.filter (· ∈ U), PathAlgebra.vertexIdempotent k v := by
  let _ : Fintype (ReducedQuiver Q U) := Fintype.ofFinite (ReducedQuiver Q U)
  rw [sigmaIdempotent_eq_sum]
  refine Finset.sum_bij (fun u _ ↦ u.val)
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.prop⟩)
    (fun _ _ _ _ h ↦ ReducedQuiver.ext h)
    (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl

end SigmaIdempotentFilter

/-! ### Part 2: Opposite Quiver Paths, Variance Dictionary, and $\mathrm{mod}\text{-}kQ$ -/

section OppositePathsAndModkQ

/-- Equivalence `R ≃ Rᵒᵖ`. -/
def oppositeEquiv (R : Type u) : R ≃ Rᵒᵖ where
  toFun := op
  invFun := unop
  left_inv := unop_op
  right_inv := op_unop

scoped instance instFiniteOpposite {R : Type u} [Finite R] : Finite Rᵒᵖ :=
  Finite.of_equiv R (oppositeEquiv R)

scoped instance instFiniteOppositeHom {R : Type u} [Quiver.{v} R] [∀ a b : R, Finite (a ⟶ b)]
    (x y : Rᵒᵖ) : Finite (x ⟶ y) :=
  Finite.of_equiv (y.unop ⟶ x.unop) Quiver.Hom.opEquiv

/-- Reversing a path in $R$ gives a path in the opposite quiver $R^{\mathrm{op}}$. -/
@[expose] def pathOp {R : Type u} [Quiver.{v} R] {a : R} :
    ∀ {b : R}, Path a b → Path (op b) (op a)
  | _, .nil => .nil
  | _, .cons p e => (Quiver.Hom.op e).toPath.comp (pathOp p)

/-- Unreversing a path in $R^{\mathrm{op}}$ gives a path in $R$. -/
@[expose] def pathUnop {R : Type u} [Quiver.{v} R] {x : Rᵒᵖ} :
    ∀ {y : Rᵒᵖ}, Path x y → Path y.unop x.unop
  | _, .nil => .nil
  | _, .cons p e => (Quiver.Hom.unop e).toPath.comp (pathUnop p)

@[simp]
theorem pathOp_nil {R : Type u} [Quiver.{v} R] (a : R) :
    pathOp (Path.nil : Path a a) = Path.nil :=
  rfl

@[simp]
theorem pathOp_toPath {R : Type u} [Quiver.{v} R] {a b : R} (e : a ⟶ b) :
    pathOp e.toPath = (Quiver.Hom.op e).toPath := by
  simp [pathOp, Quiver.Hom.toPath]

theorem pathOp_comp {R : Type u} [Quiver.{v} R] {a b c : R} (p : Path a b) :
    ∀ (q : Path b c), pathOp (p.comp q) = (pathOp q).comp (pathOp p)
  | .nil => by simp [pathOp]
  | .cons q e => by
    rw [Path.comp_cons, pathOp, pathOp_comp p q, pathOp, ← Path.comp_assoc]

@[simp]
theorem pathUnop_nil {R : Type u} [Quiver.{v} R] (x : Rᵒᵖ) :
    pathUnop (Path.nil : Path x x) = Path.nil :=
  rfl

@[simp]
theorem pathUnop_toPath {R : Type u} [Quiver.{v} R] {x y : Rᵒᵖ} (e : x ⟶ y) :
    pathUnop e.toPath = (Quiver.Hom.unop e).toPath := by
  simp [pathUnop, Quiver.Hom.toPath]

theorem pathUnop_comp {R : Type u} [Quiver.{v} R] {x y z : Rᵒᵖ} (p : Path x y) :
    ∀ (q : Path y z), pathUnop (p.comp q) = (pathUnop q).comp (pathUnop p)
  | .nil => by simp [pathUnop]
  | .cons q e => by
    rw [Path.comp_cons, pathUnop, pathUnop_comp p q, pathUnop, ← Path.comp_assoc]

@[simp]
theorem pathUnop_pathOp {R : Type u} [Quiver.{v} R] {a : R} :
    ∀ {b : R} (p : Path a b), pathUnop (pathOp p) = p
  | _, .nil => rfl
  | _, .cons p e => by
    rw [pathOp, pathUnop_comp, pathUnop_pathOp, pathUnop_toPath]
    exact Path.comp_toPath_eq_cons p e

@[simp]
theorem pathOp_pathUnop {R : Type u} [Quiver.{v} R] {x : Rᵒᵖ} :
    ∀ {y : Rᵒᵖ} (p : Path x y), pathOp (pathUnop p) = p
  | _, .nil => rfl
  | _, .cons p e => by
    rw [pathUnop, pathOp_comp, pathOp_pathUnop, pathOp_toPath]
    exact Path.comp_toPath_eq_cons p e

/-- Equivalence `Path a b ≃ Path (op b) (op a)` reversing directed paths. -/
def pathOpEquiv {R : Type u} [Quiver.{v} R] (a b : R) :
    Path a b ≃ Path (op b) (op a) where
  toFun := pathOp
  invFun := pathUnop
  left_inv := pathUnop_pathOp
  right_inv := pathOp_pathUnop

@[simp]
theorem length_pathUnop {R : Type u} [Quiver.{v} R] {x : Rᵒᵖ} :
    ∀ {y : Rᵒᵖ} (p : Path x y), (pathUnop p).length = p.length
  | _, .nil => rfl
  | _, .cons p e => by
    rw [pathUnop, Path.length_comp, length_pathUnop p, Path.length_toPath, Path.length_cons,
      Nat.add_comm]

theorem isAcyclic_opposite {R : Type u} [Quiver.{v} R] (hR : Quiver.IsAcyclic R) :
    Quiver.IsAcyclic Rᵒᵖ := by
  rw [Quiver.isAcyclic_iff_forall_length_eq_zero]
  intro x p
  rw [← length_pathUnop p]
  exact hR.length_eq_zero (pathUnop p)

theorem finite_opposite_hom {R : Type u} [Quiver.{v} R] [∀ a b : R, Finite (a ⟶ b)]
    (x y : Rᵒᵖ) : Finite (x ⟶ y) :=
  inferInstance

theorem finite_path_of_isAcyclic {R : Type u} [Quiver.{v} R] [Finite R]
    [∀ a b : R, Finite (a ⟶ b)] (hR : Quiver.IsAcyclic R) (a b : R) :
    Finite (Path a b) := by
  have _ : Finite (TauCeti.Quiver.TotalPath R) := TauCeti.finite_paths_of_isAcyclic hR
  exact Finite.of_injective (fun p : Path a b ↦ (⟨a, b, p⟩ : TauCeti.Quiver.TotalPath R))
    fun p₁ p₂ h ↦ by
      injection h with _ h₂
      injection h₂ with _ hp

/-- Variance dictionary isomorphism $(kQ)^{\mathrm{op}} \simeq_k k(Q^{\mathrm{op}})$ identifying
right $kQ$-modules with left $k(Q^{\mathrm{op}})$-modules (Section 2 & Section 8.2). -/
@[expose] noncomputable def opPathAlgebraAlgEquiv (k : Type w') [CommSemiring k] (Q : Type u)
    [Quiver.{v} Q] [Finite Q] :
    (pathAlgebra k Q)ᵐᵒᵖ ≃ₐ[k] pathAlgebra k Qᵒᵖ :=
  AlgEquiv.ofAlgHom
    (AlgHom.opComm
      (PathAlgebra.liftAlgHom k
        (fun x : TauCeti.Quiver.TotalPath Q ↦
          MulOpposite.op (PathAlgebra.ofPath ⟨op x.2.1, op x.1, pathOp x.2.2⟩))
        (fun {a b c} p q ↦ by
          rw [← MulOpposite.op_mul, PathAlgebra.ofPath_mul_ofPath_of_comp, ← pathOp_comp])
        (fun {x y} hne ↦ by
          have hop : op x.1 ≠ op y.2.1 := fun h ↦ hne (congrArg Opposite.unop h).symm
          rw [← MulOpposite.op_mul, PathAlgebra.ofPath_eq_single, PathAlgebra.ofPath_eq_single,
            PathAlgebra.single_mul_single_of_not_composable hop, MulOpposite.op_zero])
        (by
          let _ : Fintype Q := Fintype.ofFinite Q
          let _ : Fintype Qᵒᵖ := Fintype.ofFinite Qᵒᵖ
          rw [← Finset.op_sum Finset.univ]
          refine (congrArg MulOpposite.op ?_).trans
            (congrArg MulOpposite.op PathAlgebra.one_def.symm)
          refine Finset.sum_bij (fun v _ ↦ op v) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Opposite.op_injective h)
            (fun x _ ↦ ⟨x.unop, Finset.mem_univ _, rfl⟩) fun v _ ↦ ?_
          change PathAlgebra.ofPath ⟨op v, op v, Path.nil⟩ = PathAlgebra.vertexIdempotent k (op v)
          rw [PathAlgebra.ofPath_eq_single, PathAlgebra.vertexIdempotent_eq_single])))
    (PathAlgebra.liftAlgHom k
      (fun x : TauCeti.Quiver.TotalPath Qᵒᵖ ↦
        MulOpposite.op (PathAlgebra.ofPath ⟨x.2.1.unop, x.1.unop, pathUnop x.2.2⟩))
      (fun {x y z} p q ↦ by
        rw [← MulOpposite.op_mul, PathAlgebra.ofPath_mul_ofPath_of_comp, ← pathUnop_comp])
      (fun {x y} hne ↦ by
        have hunop : x.1.unop ≠ y.2.1.unop := fun h ↦ hne (Opposite.unop_injective h.symm)
        rw [← MulOpposite.op_mul, PathAlgebra.ofPath_eq_single, PathAlgebra.ofPath_eq_single,
          PathAlgebra.single_mul_single_of_not_composable hunop, MulOpposite.op_zero])
      (by
        let _ : Fintype Q := Fintype.ofFinite Q
        let _ : Fintype Qᵒᵖ := Fintype.ofFinite Qᵒᵖ
        rw [← Finset.op_sum Finset.univ]
        refine (congrArg MulOpposite.op ?_).trans
          (congrArg MulOpposite.op PathAlgebra.one_def.symm)
        refine Finset.sum_bij (fun x _ ↦ x.unop) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Opposite.unop_injective h)
          (fun v _ ↦ ⟨op v, Finset.mem_univ _, rfl⟩) fun x _ ↦ ?_
        change PathAlgebra.ofPath ⟨x.unop, x.unop, Path.nil⟩ = PathAlgebra.vertexIdempotent k x.unop
        rw [PathAlgebra.ofPath_eq_single, PathAlgebra.vertexIdempotent_eq_single]))
    (PathAlgebra.algHom_ext k fun ⟨x, y, p⟩ ↦ by simp)
    (AlgHom.unop.injective <| PathAlgebra.algHom_ext k fun ⟨a, b, p⟩ ↦ by simp)

@[simp]
theorem opPathAlgebraAlgEquiv_op_ofPath (k : Type w') [CommSemiring k] (Q : Type u)
    [Quiver.{v} Q] [Finite Q] (x : TauCeti.Quiver.TotalPath Q) :
    opPathAlgebraAlgEquiv k Q (MulOpposite.op (PathAlgebra.ofPath x)) =
      PathAlgebra.ofPath ⟨op x.2.1, op x.1, pathOp x.2.2⟩ := by
  simp [opPathAlgebraAlgEquiv]

@[simp]
theorem opPathAlgebraAlgEquiv_op_vertexIdempotent (k : Type w') [CommSemiring k] (Q : Type u)
    [Quiver.{v} Q] [Finite Q] (v : Q) :
    opPathAlgebraAlgEquiv k Q (MulOpposite.op (PathAlgebra.vertexIdempotent k v)) =
      PathAlgebra.vertexIdempotent k (op v) := by
  rw [PathAlgebra.vertexIdempotent_eq_single, ← PathAlgebra.ofPath_eq_single,
    opPathAlgebraAlgEquiv_op_ofPath]
  change PathAlgebra.ofPath ⟨op v, op v, Path.nil⟩ = PathAlgebra.vertexIdempotent k (op v)
  rw [PathAlgebra.ofPath_eq_single, PathAlgebra.vertexIdempotent_eq_single]

@[simp]
theorem opPathAlgebraAlgEquiv_symm_ofPath (k : Type w') [CommSemiring k] (Q : Type u)
    [Quiver.{v} Q] [Finite Q] (x : TauCeti.Quiver.TotalPath Qᵒᵖ) :
    (opPathAlgebraAlgEquiv k Q).symm (PathAlgebra.ofPath x) =
      MulOpposite.op (PathAlgebra.ofPath ⟨x.2.1.unop, x.1.unop, pathUnop x.2.2⟩) := by
  simp [opPathAlgebraAlgEquiv]

@[simp]
theorem opPathAlgebraAlgEquiv_symm_vertexIdempotent (k : Type w') [CommSemiring k] (Q : Type u)
    [Quiver.{v} Q] [Finite Q] (v : Q) :
    (opPathAlgebraAlgEquiv k Q).symm (PathAlgebra.vertexIdempotent k (op v)) =
      MulOpposite.op (PathAlgebra.vertexIdempotent k v) :=
  (opPathAlgebraAlgEquiv k Q).symm_apply_eq.mpr
    (opPathAlgebraAlgEquiv_op_vertexIdempotent k Q v).symm

/-- The abelian $k$-linear category $\mathrm{mod}\text{-}kQ$ of finite-dimensional right
$kQ$-modules, realized as pointwise finite-dimensional representations of $Q^{\mathrm{op}}$
(contravariant $k$-linear representations of $\mathrm{Paths}(Q)$, Section 6.6 & Section 7). -/
abbrev ModkQ (k : Type u) [Field k] (Q : Type u) [Quiver.{u} Q] : Type (u + 1) :=
  ObjectProperty.FullSubcategory (TauCeti.IsFinDim.{u, u, u, u} k Qᵒᵖ)

/-- Standard `HasExt` instance on `ModkQ k Q` scoped to this paper's namespace. -/
scoped instance instHasExtModkQ (k : Type u) [Field k] (Q : Type u) [Quiver.{u} Q] :
    CategoryTheory.HasExt.{u + 1} (ModkQ k Q) :=
  CategoryTheory.HasExt.standard (ModkQ k Q)

namespace ModkQ

variable {k : Type u} [Field k] {Q : Type u} [Quiver.{u} Q]

/-- Vector space $M(v)$ assigned by $M \in \mathrm{mod}\text{-}kQ$ to a vertex $v \in Q_0$. -/
@[expose] def eval (M : ModkQ k Q) (v : Q) : ModuleCat.{u} k :=
  M.obj.obj (ofVertex (op v))

instance instFiniteDimensionalEval (M : ModkQ k Q) (v : Q) :
    FiniteDimensional k (M.eval v) :=
  TauCeti.isFinDim_iff.mp M.property (ofVertex (op v))

/-- Contravariant structure map $M(p) : M(v) \to M(u)$ along a path $p : u \to v$ in $Q$. -/
@[expose] def mapPath (M : ModkQ k Q) {u v : Q} (p : Path u v) : M.eval v ⟶ M.eval u :=
  M.obj.map (pathToHom (R := Qᵒᵖ) (pathOp p))

/-- Contravariant structure map $M(a) : M(v) \to M(u)$ along an arrow $a : u \to v$ in $Q$. -/
@[expose] def mapArrow (M : ModkQ k Q) {u v : Q} (a : u ⟶ v) : M.eval v ⟶ M.eval u :=
  M.mapPath a.toPath

@[simp]
theorem mapPath_nil (M : ModkQ k Q) (v : Q) :
    M.mapPath (Path.nil : Path v v) = 𝟙 (M.eval v) := by
  change M.obj.map (pathToHom (R := Qᵒᵖ) Path.nil) = 𝟙 _
  rw [pathToHom_nil]
  exact M.obj.map_id _

theorem mapPath_comp (M : ModkQ k Q) {u v w : Q} (p : Path u v) (q : Path v w) :
    M.mapPath (p.comp q) = M.mapPath q ≫ M.mapPath p := by
  change M.obj.map (pathToHom (R := Qᵒᵖ) (pathOp (p.comp q))) = _
  rw [pathOp_comp, pathToHom_comp, M.obj.map_comp]
  rfl

/-- Component $f_v : M(v) \to N(v)$ of a morphism $f : M \to N$ in $\mathrm{mod}\text{-}kQ$. -/
@[expose] def appHom {M N : ModkQ k Q} (f : M ⟶ N) (v : Q) : M.eval v ⟶ N.eval v :=
  f.hom.app (ofVertex (op v))

theorem appHom_naturality_path {M N : ModkQ k Q} (f : M ⟶ N) {u v : Q} (p : Path u v) :
    M.mapPath p ≫ appHom f u = appHom f v ≫ N.mapPath p :=
  f.hom.naturality (pathToHom (R := Qᵒᵖ) (pathOp p))

theorem hom_ext {M N : ModkQ k Q} {f g : M ⟶ N} (h : ∀ v : Q, appHom f v = appHom g v) :
    f = g := by
  apply (ObjectProperty.ι _).map_injective
  refine NatTrans.ext (funext fun x ↦ ?_)
  have hx : x = ofVertex (op (toVertex x).unop) := by
    rw [Opposite.op_unop]
    rfl
  rw [hx]
  exact h (toVertex x).unop

end ModkQ

/-- Equivalence between `ModkQ k Q` and finite-dimensional modules over `pathAlgebra k Qᵒᵖ`
($\cong (kQ)^{\mathrm{op}}$). -/
@[expose] noncomputable def modkQEquivFinDimPathModule (k : Type u) [Field k] (Q : Type u)
    [Quiver.{u} Q] [Finite Q] :
    ModkQ k Q ≌
      ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{u} (pathAlgebra k Qᵒᵖ) ↦ FiniteDimensional k M) :=
  let E := TauCeti.quiverRepEquivalence.{u, u, u, u} k Qᵒᵖ
  let F : ModkQ k Q ⥤
      ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{u} (pathAlgebra k Qᵒᵖ) ↦ FiniteDimensional k M) :=
    ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ E.functor) fun M ↦
      TauCeti.module_finite_quiverRepEquivalenceFunctorObj_of_isFinDim k Qᵒᵖ M.obj M.property
  let G :
      ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{u} (pathAlgebra k Qᵒᵖ) ↦ FiniteDimensional k M) ⥤ ModkQ k Q :=
    ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ E.inverse) fun N ↦ by
      change TauCeti.IsFinDim k Qᵒᵖ (E.inverse.obj N.obj)
      rw [TauCeti.quiverRepEquivalence_inverse]
      exact TauCeti.isFinDim_quiverRepFunctor_obj k Qᵒᵖ N.obj N.property
  CategoryTheory.Equivalence.mk F G
    (NatIso.ofComponents
      (fun M ↦
        { hom := ObjectProperty.homMk (E.unitIso.hom.app M.obj)
          inv := ObjectProperty.homMk (E.unitIso.inv.app M.obj)
          hom_inv_id := (ObjectProperty.ι _).map_injective (E.unitIso.app M.obj).hom_inv_id
          inv_hom_id := (ObjectProperty.ι _).map_injective (E.unitIso.app M.obj).inv_hom_id })
      fun f ↦ (ObjectProperty.ι _).map_injective (E.unitIso.hom.naturality f.hom))
    (NatIso.ofComponents
      (fun N ↦
        { hom := ObjectProperty.homMk (E.counitIso.hom.app N.obj)
          inv := ObjectProperty.homMk (E.counitIso.inv.app N.obj)
          hom_inv_id := (ObjectProperty.ι _).map_injective (E.counitIso.app N.obj).hom_inv_id
          inv_hom_id := (ObjectProperty.ι _).map_injective (E.counitIso.app N.obj).inv_hom_id })
      fun g ↦ (ObjectProperty.ι _).map_injective (E.counitIso.hom.naturality g.hom))

end OppositePathsAndModkQ

/-! ### Part 3: Bimodule $Ae$, Idempotent Restriction $(-)e$, and $\mathrm{Hom}_B(Ae,-)$ -/

section RightModulesAndBimoduleFunctors

/-- Category $\mathrm{mod}\text{-}R$ of finite-dimensional right $R$-modules (left
$R^{\mathrm{op}}$-modules) over a $k$-algebra $R$. -/
abbrev FinDimRightMod (k : Type u) [Field k] (R : Type u) [Ring R] [Algebra k R] :
    Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun M : ModuleCat.{u} Rᵐᵒᵖ ↦ FiniteDimensional k M)

/-- Opposite algebra equivalence `Rᵐᵒᵖ ≃ₐ[k] Sᵐᵒᵖ` induced by `φ : R ≃ₐ[k] S`. -/
@[expose] def algEquivOp {k : Type*} [CommSemiring k] {R S : Type*} [Semiring R] [Semiring S]
    [Algebra k R] [Algebra k S] (φ : R ≃ₐ[k] S) : Rᵐᵒᵖ ≃ₐ[k] Sᵐᵒᵖ where
  toFun x := MulOpposite.op (φ x.unop)
  invFun y := MulOpposite.op (φ.symm y.unop)
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by simp
  map_add' x y := by simp
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem algEquivOp_apply {k : Type*} [CommSemiring k] {R S : Type*} [Semiring R] [Semiring S]
    [Algebra k R] [Algebra k S] (φ : R ≃ₐ[k] S) (x : R) :
    algEquivOp φ (MulOpposite.op x) = MulOpposite.op (φ x) :=
  rfl

@[simp]
theorem algEquivOp_symm_apply {k : Type*} [CommSemiring k] {R S : Type*} [Semiring R] [Semiring S]
    [Algebra k R] [Algebra k S] (φ : R ≃ₐ[k] S) (y : S) :
    (algEquivOp φ).symm (MulOpposite.op y) = MulOpposite.op (φ.symm y) :=
  rfl

/-- Equivalence `ModuleCat.{u} R ≌ ModuleCat.{u} S` induced by a $k$-algebra isomorphism
`φ : R ≃ₐ[k] S`. -/
@[expose] noncomputable def moduleCatEquivOfAlgEquiv {k : Type*} [CommRing k] {R S : Type u}
    [Ring R] [Ring S] [Algebra k R] [Algebra k S] (φ : R ≃ₐ[k] S) :
    ModuleCat.{u} R ≌ ModuleCat.{u} S :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv φ.toRingEquiv).symm

theorem finiteDimensional_restrictScalars_of_algEquiv {k : Type u} [Field k] {R S : Type u}
    [Ring R] [Ring S] [Algebra k R] [Algebra k S] (φ : R →ₐ[k] S) (M : ModuleCat.{u} S) :
    FiniteDimensional k ((ModuleCat.restrictScalars φ.toRingHom).obj M) ↔
      FiniteDimensional k M := by
  let e : ((ModuleCat.restrictScalars φ.toRingHom).obj M) ≃ₗ[k] M :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ by
        let x' : M := x
        have h₁ : c • x = (algebraMap k R c) • x := (IsScalarTower.algebraMap_smul R c x).symm
        have h₂ : (algebraMap k R c) • x = φ (algebraMap k R c) • x' :=
          ModuleCat.restrictScalars.smul_def φ.toRingHom (algebraMap k R c) x
        have h₃ : φ (algebraMap k R c) = algebraMap k S c := φ.commutes c
        have h₄ : (algebraMap k S c) • x' = c • x' := IsScalarTower.algebraMap_smul S c x'
        exact h₁.trans (h₂.trans (by rw [h₃, h₄]; rfl)) }
  exact ⟨fun _ ↦ Module.Finite.equiv e, fun _ ↦ Module.Finite.equiv e.symm⟩

/-- Equivalence `FinDimRightMod k R ≌ FinDimRightMod k S` induced by a $k$-algebra isomorphism
`φ : R ≃ₐ[k] S`. -/
@[expose] noncomputable def finDimRightModEquivOfAlgEquiv (k : Type u) [Field k] {R S : Type u}
    [Ring R] [Ring S] [Algebra k R] [Algebra k S] (φ : R ≃ₐ[k] S) :
    FinDimRightMod k R ≌ FinDimRightMod k S :=
  let φop := algEquivOp φ
  let E : ModuleCat.{u} Rᵐᵒᵖ ≌ ModuleCat.{u} Sᵐᵒᵖ := moduleCatEquivOfAlgEquiv φop
  let F : FinDimRightMod k R ⥤ FinDimRightMod k S :=
    ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ E.functor) fun M ↦
      (finiteDimensional_restrictScalars_of_algEquiv φop.symm.toAlgHom M.obj).mpr M.property
  let G : FinDimRightMod k S ⥤ FinDimRightMod k R :=
    ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ E.inverse) fun N ↦
      (finiteDimensional_restrictScalars_of_algEquiv φop.toAlgHom N.obj).mpr N.property
  CategoryTheory.Equivalence.mk F G
    (NatIso.ofComponents
      (fun M ↦
        { hom := ObjectProperty.homMk (E.unitIso.hom.app M.obj)
          inv := ObjectProperty.homMk (E.unitIso.inv.app M.obj)
          hom_inv_id := (ObjectProperty.ι _).map_injective (E.unitIso.app M.obj).hom_inv_id
          inv_hom_id := (ObjectProperty.ι _).map_injective (E.unitIso.app M.obj).inv_hom_id })
      fun f ↦ (ObjectProperty.ι _).map_injective (E.unitIso.hom.naturality f.hom))
    (NatIso.ofComponents
      (fun N ↦
        { hom := ObjectProperty.homMk (E.counitIso.hom.app N.obj)
          inv := ObjectProperty.homMk (E.counitIso.inv.app N.obj)
          hom_inv_id := (ObjectProperty.ι _).map_injective (E.counitIso.app N.obj).hom_inv_id
          inv_hom_id := (ObjectProperty.ι _).map_injective (E.counitIso.app N.obj).inv_hom_id })
      fun g ↦ (ObjectProperty.ι _).map_injective (E.counitIso.hom.naturality g.hom))

/-- Equivalence between finite-dimensional right $kQ$-modules `FinDimRightMod k (pathAlgebra k Q)`
and `ModkQ k Q`. -/
@[expose] noncomputable def finDimRightModEquivModkQ (k : Type u) [Field k] (Q : Type u)
    [Quiver.{u} Q] [Finite Q] :
    FinDimRightMod k (pathAlgebra k Q) ≌ ModkQ k Q :=
  let φ := opPathAlgebraAlgEquiv k Q
  let E : ModuleCat.{u} (pathAlgebra k Q)ᵐᵒᵖ ≌ ModuleCat.{u} (pathAlgebra k Qᵒᵖ) :=
    moduleCatEquivOfAlgEquiv φ
  let F : FinDimRightMod k (pathAlgebra k Q) ⥤
      ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{u} (pathAlgebra k Qᵒᵖ) ↦ FiniteDimensional k M) :=
    ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ E.functor) fun M ↦
      (finiteDimensional_restrictScalars_of_algEquiv φ.symm.toAlgHom M.obj).mpr M.property
  let G :
      ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{u} (pathAlgebra k Qᵒᵖ) ↦ FiniteDimensional k M) ⥤
      FinDimRightMod k (pathAlgebra k Q) :=
    ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ E.inverse) fun N ↦
      (finiteDimensional_restrictScalars_of_algEquiv φ.toAlgHom N.obj).mpr N.property
  let E_fin : FinDimRightMod k (pathAlgebra k Q) ≌
      ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{u} (pathAlgebra k Qᵒᵖ) ↦ FiniteDimensional k M) :=
    CategoryTheory.Equivalence.mk F G
      (NatIso.ofComponents
        (fun M ↦
          { hom := ObjectProperty.homMk (E.unitIso.hom.app M.obj)
            inv := ObjectProperty.homMk (E.unitIso.inv.app M.obj)
            hom_inv_id := (ObjectProperty.ι _).map_injective (E.unitIso.app M.obj).hom_inv_id
            inv_hom_id := (ObjectProperty.ι _).map_injective (E.unitIso.app M.obj).inv_hom_id })
        fun f ↦ (ObjectProperty.ι _).map_injective (E.unitIso.hom.naturality f.hom))
      (NatIso.ofComponents
        (fun N ↦
          { hom := ObjectProperty.homMk (E.counitIso.hom.app N.obj)
            inv := ObjectProperty.homMk (E.counitIso.inv.app N.obj)
            hom_inv_id := (ObjectProperty.ι _).map_injective (E.counitIso.app N.obj).hom_inv_id
            inv_hom_id := (ObjectProperty.ι _).map_injective (E.counitIso.app N.obj).inv_hom_id })
        fun g ↦ (ObjectProperty.ι _).map_injective (E.counitIso.hom.naturality g.hom))
  E_fin.trans (modkQEquivFinDimPathModule k Q).symm

/-- Equivalence between finite-dimensional right $B$-modules for $B = e(kQ)e$ and
`ModkQ k (ReducedQuiver Q U)` ($\mathrm{mod}\text{-}kQ_\Sigma$), combining Proposition 6.8's corner
isomorphism $B \cong kQ_\Sigma$ with `finDimRightModEquivModkQ`. -/
@[expose] noncomputable def finDimCornerRightModEquivModReduced (k : Type u) [Field k] {Q : Type u}
    [Quiver.{u} Q] [Finite Q] (U : Set Q) :
    FinDimRightMod k (isIdempotentElem_sigmaIdempotent k U).Corner ≌
      ModkQ k (ReducedQuiver Q U) :=
  (finDimRightModEquivOfAlgEquiv k (cornerAlgEquivReducedPathAlgebra k U)).trans
    (finDimRightModEquivModkQ k (ReducedQuiver Q U))

/-- The $(A, B)$-bimodule $Ae = \{ x \in A \mid x e = x \}$ for an idempotent $e \in A$ and
$B = eAe$ (Proposition 6.8, line 917). -/
@[ext]
structure CornerLeftIdeal {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e) : Type u where
  /-- Underlying element of `A`. -/
  val : A
  /-- Membership condition `x * e = x`. -/
  mul_idemp : val * e = val

namespace CornerLeftIdeal

variable {A : Type u} [Ring A] {e : A} {he : IsIdempotentElem e}

instance : AddCommGroup (CornerLeftIdeal he) :=
  let _ : Zero (CornerLeftIdeal he) := ⟨⟨0, zero_mul e⟩⟩
  let _ : Add (CornerLeftIdeal he) :=
    ⟨fun x y ↦ ⟨x.val + y.val, by rw [add_mul, x.mul_idemp, y.mul_idemp]⟩⟩
  let _ : Neg (CornerLeftIdeal he) :=
    ⟨fun x ↦ ⟨-x.val, by rw [neg_mul, x.mul_idemp]⟩⟩
  let _ : Sub (CornerLeftIdeal he) :=
    ⟨fun x y ↦ ⟨x.val - y.val, by rw [sub_mul, x.mul_idemp, y.mul_idemp]⟩⟩
  let _ : SMul ℕ (CornerLeftIdeal he) :=
    ⟨fun n x ↦ ⟨n • x.val, by rw [nsmul_eq_mul, mul_assoc, x.mul_idemp, ← nsmul_eq_mul]⟩⟩
  let _ : SMul ℤ (CornerLeftIdeal he) :=
    ⟨fun z x ↦ ⟨z • x.val, by rw [zsmul_eq_mul, mul_assoc, x.mul_idemp, ← zsmul_eq_mul]⟩⟩
  Function.Injective.addCommGroup CornerLeftIdeal.val
    (fun _ _ h ↦ CornerLeftIdeal.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem val_zero : (0 : CornerLeftIdeal he).val = 0 := rfl
@[simp] theorem val_add (x y : CornerLeftIdeal he) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg (x : CornerLeftIdeal he) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (x y : CornerLeftIdeal he) : (x - y).val = x.val - y.val := rfl

instance instModuleLeft : Module A (CornerLeftIdeal he) :=
  let _ : SMul A (CornerLeftIdeal he) :=
    ⟨fun a x ↦ ⟨a * x.val, by rw [mul_assoc, x.mul_idemp]⟩⟩
  { smul := (· • ·)
    one_smul := fun x ↦ CornerLeftIdeal.ext (one_mul x.val)
    mul_smul := fun a₁ a₂ x ↦ CornerLeftIdeal.ext (mul_assoc a₁ a₂ x.val)
    smul_zero := fun a ↦ CornerLeftIdeal.ext (mul_zero a)
    smul_add := fun a x y ↦ CornerLeftIdeal.ext (mul_add a x.val y.val)
    add_smul := fun a₁ a₂ x ↦ CornerLeftIdeal.ext (add_mul a₁ a₂ x.val)
    zero_smul := fun x ↦ CornerLeftIdeal.ext (zero_mul x.val) }

@[simp]
theorem val_smul_left (a : A) (x : CornerLeftIdeal he) : (a • x).val = a * x.val :=
  rfl

instance instModuleCornerOp : Module he.Cornerᵐᵒᵖ (CornerLeftIdeal he) :=
  let _ : SMul he.Cornerᵐᵒᵖ (CornerLeftIdeal he) :=
    ⟨fun b x ↦ ⟨x.val * b.unop.1, by rw [mul_assoc, he.corner_val_mul b.unop]⟩⟩
  { smul := (· • ·)
    one_smul := fun x ↦ CornerLeftIdeal.ext (by
      change x.val * (1 : he.Corner).1 = x.val
      rw [IsIdempotentElem.Corner.val_one, x.mul_idemp])
    mul_smul := fun b₁ b₂ x ↦ CornerLeftIdeal.ext (by
      change x.val * (b₂.unop.1 * b₁.unop.1) = (x.val * b₂.unop.1) * b₁.unop.1
      rw [mul_assoc])
    smul_zero := fun b ↦ CornerLeftIdeal.ext (zero_mul _)
    smul_add := fun b x y ↦ CornerLeftIdeal.ext (add_mul x.val y.val b.unop.1)
    add_smul := fun b₁ b₂ x ↦ CornerLeftIdeal.ext (mul_add x.val b₁.unop.1 b₂.unop.1)
    zero_smul := fun x ↦ CornerLeftIdeal.ext (mul_zero _) }

@[simp]
theorem val_smul_cornerOp (b : he.Cornerᵐᵒᵖ) (x : CornerLeftIdeal he) :
    (b • x).val = x.val * b.unop.1 :=
  rfl

instance instSMulCommClass : SMulCommClass A he.Cornerᵐᵒᵖ (CornerLeftIdeal he) where
  smul_comm a b x := CornerLeftIdeal.ext (mul_assoc a x.val b.unop.1).symm

/-- The idempotent element `e` itself inside `Ae = CornerLeftIdeal he`. -/
@[expose] def idemp (he : IsIdempotentElem e) : CornerLeftIdeal he :=
  ⟨e, he.eq⟩

@[simp]
theorem val_idemp (he : IsIdempotentElem e) : (idemp he).val = e :=
  rfl

section Algebra

variable {k : Type u} [Field k] [Algebra k A]

instance instModuleScalar : Module k (CornerLeftIdeal he) :=
  let _ : SMul k (CornerLeftIdeal he) :=
    ⟨fun c x ↦ ⟨c • x.val, by rw [smul_mul_assoc, x.mul_idemp]⟩⟩
  { smul := (· • ·)
    one_smul := fun x ↦ CornerLeftIdeal.ext (one_smul k x.val)
    mul_smul := fun c₁ c₂ x ↦ CornerLeftIdeal.ext (mul_smul c₁ c₂ x.val)
    smul_zero := fun c ↦ CornerLeftIdeal.ext (smul_zero c)
    smul_add := fun c x y ↦ CornerLeftIdeal.ext (smul_add c x.val y.val)
    add_smul := fun c₁ c₂ x ↦ CornerLeftIdeal.ext (add_smul c₁ c₂ x.val)
    zero_smul := fun x ↦ CornerLeftIdeal.ext (zero_smul k x.val) }

@[simp]
theorem val_smul_scalar (c : k) (x : CornerLeftIdeal he) : (c • x).val = c • x.val :=
  rfl

instance instIsScalarTowerLeft : IsScalarTower k A (CornerLeftIdeal he) where
  smul_assoc c a x := CornerLeftIdeal.ext (smul_mul_assoc c a x.val)

instance instIsScalarTowerCornerOp : IsScalarTower k he.Cornerᵐᵒᵖ (CornerLeftIdeal he) where
  smul_assoc c b x := CornerLeftIdeal.ext (by
    change x.val * (c • b.unop.1) = c • (x.val * b.unop.1)
    rw [mul_smul_comm])

/-- The canonical $k$-linear inclusion `CornerLeftIdeal he →ₗ[k] A`. -/
def valLinearMap : CornerLeftIdeal he →ₗ[k] A where
  toFun := CornerLeftIdeal.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem valLinearMap_injective : Function.Injective (valLinearMap (k := k) (he := he)) :=
  fun _ _ h ↦ CornerLeftIdeal.ext h

instance instFiniteDimensional [FiniteDimensional k A] :
    FiniteDimensional k (CornerLeftIdeal he) :=
  FiniteDimensional.of_injective (valLinearMap (k := k) (he := he)) valLinearMap_injective

end Algebra

end CornerLeftIdeal

/-- The right $B$-module $Me = \{ m \in M \mid m e = m \}$ cut out from a right $A$-module $M$
(Proposition 6.8, line 920: $i^* = (-)e$). -/
@[ext]
structure RightCornerSubmodule {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)
    (M : ModuleCat.{u} Aᵐᵒᵖ) : Type u where
  /-- Underlying element of `M`. -/
  val : M
  /-- Fixed-point condition `m · e = m`. -/
  op_idemp_smul : (MulOpposite.op e) • val = val

namespace RightCornerSubmodule

variable {A : Type u} [Ring A] {e : A} {he : IsIdempotentElem e} {M : ModuleCat.{u} Aᵐᵒᵖ}

instance : AddCommGroup (RightCornerSubmodule he M) :=
  let _ : Zero (RightCornerSubmodule he M) := ⟨⟨0, smul_zero _⟩⟩
  let _ : Add (RightCornerSubmodule he M) :=
    ⟨fun x y ↦ ⟨x.val + y.val, by rw [smul_add, x.op_idemp_smul, y.op_idemp_smul]⟩⟩
  let _ : Neg (RightCornerSubmodule he M) :=
    ⟨fun x ↦ ⟨-x.val, by rw [smul_neg, x.op_idemp_smul]⟩⟩
  let _ : Sub (RightCornerSubmodule he M) :=
    ⟨fun x y ↦ ⟨x.val - y.val, by rw [smul_sub, x.op_idemp_smul, y.op_idemp_smul]⟩⟩
  let _ : SMul ℕ (RightCornerSubmodule he M) :=
    ⟨fun n x ↦ ⟨n • x.val, by rw [smul_comm, x.op_idemp_smul]⟩⟩
  let _ : SMul ℤ (RightCornerSubmodule he M) :=
    ⟨fun z x ↦ ⟨z • x.val, by rw [smul_comm, x.op_idemp_smul]⟩⟩
  Function.Injective.addCommGroup RightCornerSubmodule.val
    (fun _ _ h ↦ RightCornerSubmodule.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem val_zero : (0 : RightCornerSubmodule he M).val = 0 := rfl
@[simp] theorem val_add (x y : RightCornerSubmodule he M) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg (x : RightCornerSubmodule he M) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (x y : RightCornerSubmodule he M) : (x - y).val = x.val - y.val := rfl

instance instModuleCornerOp : Module he.Cornerᵐᵒᵖ (RightCornerSubmodule he M) :=
  let _ : SMul he.Cornerᵐᵒᵖ (RightCornerSubmodule he M) :=
    ⟨fun b x ↦ ⟨(MulOpposite.op b.unop.1) • x.val, by
      rw [← mul_smul, ← MulOpposite.op_mul, he.corner_val_mul b.unop]⟩⟩
  { smul := (· • ·)
    one_smul := fun x ↦ RightCornerSubmodule.ext (by
      change (MulOpposite.op (1 : he.Corner).1) • x.val = x.val
      rw [IsIdempotentElem.Corner.val_one, x.op_idemp_smul])
    mul_smul := fun b₁ b₂ x ↦ RightCornerSubmodule.ext (by
      change (MulOpposite.op (b₁ * b₂).unop.1) • x.val =
        (MulOpposite.op b₁.unop.1) • ((MulOpposite.op b₂.unop.1) • x.val)
      rw [MulOpposite.unop_mul, IsIdempotentElem.Corner.val_mul, MulOpposite.op_mul, mul_smul])
    smul_zero := fun b ↦ RightCornerSubmodule.ext (smul_zero _)
    smul_add := fun b x y ↦ RightCornerSubmodule.ext (smul_add _ _ _)
    add_smul := fun b₁ b₂ x ↦ RightCornerSubmodule.ext (by
      change (MulOpposite.op (b₁ + b₂).unop.1) • x.val =
        (MulOpposite.op b₁.unop.1) • x.val + (MulOpposite.op b₂.unop.1) • x.val
      rw [MulOpposite.unop_add, IsIdempotentElem.Corner.val_add, MulOpposite.op_add, add_smul])
    zero_smul := fun x ↦ RightCornerSubmodule.ext (by
      change (MulOpposite.op (0 : he.Corner).1) • x.val = 0
      rw [IsIdempotentElem.Corner.val_zero, MulOpposite.op_zero, zero_smul]) }

@[simp]
theorem val_smul_cornerOp (b : he.Cornerᵐᵒᵖ) (x : RightCornerSubmodule he M) :
    (b • x).val = (MulOpposite.op b.unop.1) • x.val :=
  rfl

end RightCornerSubmodule

/-- Algebraic restriction functor $i^* = (-)e : \mathrm{Mod}\text{-}A \to \mathrm{Mod}\text{-}B$
(Proposition 6.8, line 920). -/
@[expose] def algResMod {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e) :
    ModuleCat.{u} Aᵐᵒᵖ ⥤ ModuleCat.{u} he.Cornerᵐᵒᵖ where
  obj M := ModuleCat.of he.Cornerᵐᵒᵖ (RightCornerSubmodule he M)
  map {M₁ M₂} f := ModuleCat.ofHom
    (X := ModuleCat.of he.Cornerᵐᵒᵖ (RightCornerSubmodule he M₁))
    (Y := ModuleCat.of he.Cornerᵐᵒᵖ (RightCornerSubmodule he M₂))
    { toFun := fun x ↦ ⟨f.hom x.val, by rw [← map_smul, x.op_idemp_smul]⟩
      map_add' := fun _ _ ↦ RightCornerSubmodule.ext (map_add f.hom _ _)
      map_smul' := fun b x ↦ RightCornerSubmodule.ext (by
        change f.hom ((MulOpposite.op b.unop.1) • x.val) = (MulOpposite.op b.unop.1) • f.hom x.val
        exact map_smul f.hom _ _) }
  map_id _ := by
    ext x
    rfl
  map_comp _ _ := by
    ext x
    rfl

theorem finiteDimensional_algResMod_obj {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A]
    {e : A} (he : IsIdempotentElem e) (M : ModuleCat.{u} Aᵐᵒᵖ) [FiniteDimensional k M] :
    FiniteDimensional k ((algResMod he).obj M) := by
  let incl : ((algResMod he).obj M) →ₗ[k] M :=
    { toFun := fun x ↦ x.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ by
        rw [← IsScalarTower.algebraMap_smul he.Cornerᵐᵒᵖ c x]
        change (MulOpposite.op (algebraMap k he.Corner c).1) • x.val = c • x.val
        rw [IsIdempotentElem.Corner.val_algebraMap, MulOpposite.op_smul, smul_assoc,
          x.op_idemp_smul] }
  exact FiniteDimensional.of_injective incl fun _ _ h ↦ RightCornerSubmodule.ext h

/-- Right $A$-module structure on $\mathrm{Hom}_B(Ae, N)$ for a right $B$-module $N$
(Proposition 6.8, lines 916–919: $i_* = \mathrm{Hom}_B(Ae, -)$). -/
@[ext]
structure RightCornerCoind {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)
    (N : ModuleCat.{u} he.Cornerᵐᵒᵖ) : Type u where
  /-- Underlying right $B$-module homomorphism `Ae →ₗ[Bᵐᵒᵖ] N`. -/
  toLinearMap : CornerLeftIdeal he →ₗ[he.Cornerᵐᵒᵖ] N

namespace RightCornerCoind

variable {A : Type u} [Ring A] {e : A} {he : IsIdempotentElem e}
  {N : ModuleCat.{u} he.Cornerᵐᵒᵖ}

instance : AddCommGroup (RightCornerCoind he N) :=
  let _ : Zero (RightCornerCoind he N) := ⟨⟨0⟩⟩
  let _ : Add (RightCornerCoind he N) := ⟨fun φ ψ ↦ ⟨φ.toLinearMap + ψ.toLinearMap⟩⟩
  let _ : Neg (RightCornerCoind he N) := ⟨fun φ ↦ ⟨-φ.toLinearMap⟩⟩
  let _ : Sub (RightCornerCoind he N) := ⟨fun φ ψ ↦ ⟨φ.toLinearMap - ψ.toLinearMap⟩⟩
  let _ : SMul ℕ (RightCornerCoind he N) := ⟨fun n φ ↦ ⟨n • φ.toLinearMap⟩⟩
  let _ : SMul ℤ (RightCornerCoind he N) := ⟨fun z φ ↦ ⟨z • φ.toLinearMap⟩⟩
  Function.Injective.addCommGroup RightCornerCoind.toLinearMap
    (fun _ _ h ↦ RightCornerCoind.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem toLinearMap_zero : (0 : RightCornerCoind he N).toLinearMap = 0 := rfl
@[simp] theorem toLinearMap_add (φ ψ : RightCornerCoind he N) :
    (φ + ψ).toLinearMap = φ.toLinearMap + ψ.toLinearMap := rfl
@[simp] theorem toLinearMap_neg (φ : RightCornerCoind he N) :
    (-φ).toLinearMap = -φ.toLinearMap := rfl
@[simp] theorem toLinearMap_sub (φ ψ : RightCornerCoind he N) :
    (φ - ψ).toLinearMap = φ.toLinearMap - ψ.toLinearMap := rfl

instance instModuleOp : Module Aᵐᵒᵖ (RightCornerCoind he N) where
  smul a φ :=
    ⟨{ toFun := fun x ↦ φ.toLinearMap (a.unop • x)
       map_add' := fun x y ↦ by rw [smul_add, map_add]
       map_smul' := fun b x ↦ by rw [smul_comm, map_smul]; rfl }⟩
  one_smul φ := RightCornerCoind.ext (LinearMap.ext fun x ↦ by
    change φ.toLinearMap ((1 : A) • x) = φ.toLinearMap x
    rw [one_smul])
  mul_smul a₁ a₂ φ := RightCornerCoind.ext (LinearMap.ext fun x ↦ by
    change φ.toLinearMap ((a₂.unop * a₁.unop) • x) = φ.toLinearMap (a₂.unop • (a₁.unop • x))
    rw [mul_smul])
  smul_zero a := RightCornerCoind.ext (LinearMap.ext fun _ ↦ rfl)
  smul_add a φ ψ := RightCornerCoind.ext (LinearMap.ext fun _ ↦ rfl)
  add_smul a₁ a₂ φ := RightCornerCoind.ext (LinearMap.ext fun x ↦ by
    change φ.toLinearMap ((a₁.unop + a₂.unop) • x) =
      φ.toLinearMap (a₁.unop • x) + φ.toLinearMap (a₂.unop • x)
    rw [add_smul, map_add])
  zero_smul φ := RightCornerCoind.ext (LinearMap.ext fun x ↦ by
    change φ.toLinearMap ((0 : A) • x) = 0
    rw [zero_smul, map_zero])

@[simp]
theorem toLinearMap_smul_apply (a : Aᵐᵒᵖ) (φ : RightCornerCoind he N) (x : CornerLeftIdeal he) :
    (a • φ).toLinearMap x = φ.toLinearMap (a.unop • x) :=
  rfl

end RightCornerCoind

/-- Algebraic bimodule coinduction functor $i_* = \mathrm{Hom}_B(Ae, -) : \mathrm{Mod}\text{-}B
\to \mathrm{Mod}\text{-}A$ (Proposition 6.8, lines 916–919). -/
def algCoindMod {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e) :
    ModuleCat.{u} he.Cornerᵐᵒᵖ ⥤ ModuleCat.{u} Aᵐᵒᵖ where
  obj N := ModuleCat.of Aᵐᵒᵖ (RightCornerCoind he N)
  map {N₁ N₂} g := ModuleCat.ofHom
    (X := ModuleCat.of Aᵐᵒᵖ (RightCornerCoind he N₁))
    (Y := ModuleCat.of Aᵐᵒᵖ (RightCornerCoind he N₂))
    { toFun := fun φ ↦ ⟨g.hom.comp φ.toLinearMap⟩
      map_add' := fun _ _ ↦ RightCornerCoind.ext (LinearMap.ext fun _ ↦ map_add g.hom _ _)
      map_smul' := fun _ _ ↦ RightCornerCoind.ext (LinearMap.ext fun _ ↦ rfl) }
  map_id _ := by
    ext φ x
    rfl
  map_comp _ _ := by
    ext φ x
    rfl

theorem finiteDimensional_algCoindMod_obj {k : Type u} [Field k] {A : Type u} [Ring A]
    [Algebra k A] [FiniteDimensional k A] {e : A} (he : IsIdempotentElem e)
    (N : ModuleCat.{u} he.Cornerᵐᵒᵖ) [FiniteDimensional k N] :
    FiniteDimensional k ((algCoindMod he).obj N) := by
  have smul_eq (c : k) (x : CornerLeftIdeal he) :
      c • x = (MulOpposite.op (algebraMap k he.Corner c)) • x := by
    apply CornerLeftIdeal.ext
    change c • x.val = x.val * (algebraMap k he.Corner c).1
    rw [IsIdempotentElem.Corner.val_algebraMap, mul_smul_comm, x.mul_idemp]
  let toKLin : ((algCoindMod he).obj N) →ₗ[k] (CornerLeftIdeal he →ₗ[k] N) :=
    { toFun := fun φ ↦
        { toFun := φ.toLinearMap
          map_add' := φ.toLinearMap.map_add
          map_smul' := fun c x ↦ by
            let φ' : RightCornerCoind he N := φ
            have hcN : c • φ'.toLinearMap x =
                (MulOpposite.op (algebraMap k he.Corner c)) • φ'.toLinearMap x := by
              rw [← MulOpposite.algebraMap_apply, IsScalarTower.algebraMap_smul]
            calc
              φ'.toLinearMap (c • x)
                = φ'.toLinearMap ((MulOpposite.op (algebraMap k he.Corner c)) • x) :=
                    congrArg φ'.toLinearMap (smul_eq c x)
              _ = (MulOpposite.op (algebraMap k he.Corner c)) • φ'.toLinearMap x :=
                    φ'.toLinearMap.map_smul _ x
              _ = (RingHom.id k) c • φ'.toLinearMap x := hcN.symm }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun c φ ↦ LinearMap.ext fun x ↦ by
        let φ' : RightCornerCoind he N := φ
        have hcN : (MulOpposite.op (algebraMap k he.Corner c)) • φ'.toLinearMap x =
            c • φ'.toLinearMap x := by
          rw [← MulOpposite.algebraMap_apply, IsScalarTower.algebraMap_smul]
        calc
          ((c • φ : (algCoindMod he).obj N) : RightCornerCoind he N).toLinearMap x
            = (((algebraMap k Aᵐᵒᵖ c) • φ : (algCoindMod he).obj N) :
                RightCornerCoind he N).toLinearMap x := by
                rw [← IsScalarTower.algebraMap_smul Aᵐᵒᵖ c φ]
          _ = φ'.toLinearMap ((algebraMap k A c) • x) := rfl
          _ = φ'.toLinearMap (c • x) :=
                congrArg φ'.toLinearMap (IsScalarTower.algebraMap_smul A c x)
          _ = φ'.toLinearMap ((MulOpposite.op (algebraMap k he.Corner c)) • x) :=
                congrArg φ'.toLinearMap (smul_eq c x)
          _ = (MulOpposite.op (algebraMap k he.Corner c)) • φ'.toLinearMap x :=
                φ'.toLinearMap.map_smul _ x
          _ = c • φ'.toLinearMap x := hcN }
  exact FiniteDimensional.of_injective toKLin fun φ₁ φ₂ h ↦
    RightCornerCoind.ext (LinearMap.ext fun x ↦ LinearMap.congr_fun h x)

/-- Algebraic adjunction $i^* = (-)e \dashv \mathrm{Hom}_B(Ae, -) = i_*$ on right modules
(Proposition 6.8, lines 916–920). -/
noncomputable def algResCoindAdjunction {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e) :
    algResMod he ⊣ algCoindMod he :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N ↦
        { toFun := fun f ↦ ModuleCat.ofHom
            (X := M) (Y := (algCoindMod he).obj N)
            { toFun := fun m ↦
                ⟨{ toFun := fun x ↦ f.hom ⟨(MulOpposite.op x.val) • m, by
                      rw [← mul_smul, ← MulOpposite.op_mul, x.mul_idemp]⟩
                   map_add' := fun x₁ x₂ ↦ by
                     let a₁ : (algResMod he).obj M := ⟨(MulOpposite.op x₁.val) • m,
                       by rw [← mul_smul, ← MulOpposite.op_mul, x₁.mul_idemp]⟩
                     let a₂ : (algResMod he).obj M := ⟨(MulOpposite.op x₂.val) • m,
                       by rw [← mul_smul, ← MulOpposite.op_mul, x₂.mul_idemp]⟩
                     have hadd : (⟨(MulOpposite.op (x₁ + x₂).val) • m,
                         by rw [← mul_smul, ← MulOpposite.op_mul, (x₁ + x₂).mul_idemp]⟩ :
                         (algResMod he).obj M) = a₁ + a₂ :=
                       RightCornerSubmodule.ext (by
                         change (MulOpposite.op (x₁.val + x₂.val)) • m =
                           (MulOpposite.op x₁.val) • m + (MulOpposite.op x₂.val) • m
                         rw [MulOpposite.op_add, add_smul])
                     exact (congrArg f.hom hadd).trans (f.hom.map_add a₁ a₂)
                   map_smul' := fun b x ↦ by
                     let a : (algResMod he).obj M := ⟨(MulOpposite.op x.val) • m,
                       by rw [← mul_smul, ← MulOpposite.op_mul, x.mul_idemp]⟩
                     have hsmul : (⟨(MulOpposite.op (b • x).val) • m,
                         by rw [← mul_smul, ← MulOpposite.op_mul, (b • x).mul_idemp]⟩ :
                         (algResMod he).obj M) = b • a :=
                       RightCornerSubmodule.ext (by
                         change (MulOpposite.op (x.val * b.unop.1)) • m =
                           (MulOpposite.op b.unop.1) • ((MulOpposite.op x.val) • m)
                         rw [MulOpposite.op_mul, mul_smul])
                     exact (congrArg f.hom hsmul).trans (f.hom.map_smul b a) }⟩
              map_add' := fun m₁ m₂ ↦ RightCornerCoind.ext (LinearMap.ext fun x ↦ by
                let a₁ : (algResMod he).obj M := ⟨(MulOpposite.op x.val) • m₁,
                  by rw [← mul_smul, ← MulOpposite.op_mul, x.mul_idemp]⟩
                let a₂ : (algResMod he).obj M := ⟨(MulOpposite.op x.val) • m₂,
                  by rw [← mul_smul, ← MulOpposite.op_mul, x.mul_idemp]⟩
                have hadd : (⟨(MulOpposite.op x.val) • (m₁ + m₂),
                    by rw [← mul_smul, ← MulOpposite.op_mul, x.mul_idemp]⟩ :
                    (algResMod he).obj M) = a₁ + a₂ :=
                  RightCornerSubmodule.ext (smul_add _ _ _)
                exact (congrArg f.hom hadd).trans (f.hom.map_add a₁ a₂))
              map_smul' := fun a m ↦ RightCornerCoind.ext (LinearMap.ext fun x ↦ by
                change f.hom ⟨(MulOpposite.op x.val) • (a • m), _⟩ =
                  f.hom ⟨(MulOpposite.op (a.unop • x).val) • m, _⟩
                congr 1
                apply RightCornerSubmodule.ext
                change (MulOpposite.op x.val) • (a • m) = (MulOpposite.op (a.unop * x.val)) • m
                rw [MulOpposite.op_mul, mul_smul]; rfl) }
          invFun := fun g ↦ ModuleCat.ofHom
            (X := (algResMod he).obj M) (Y := N)
            { toFun := fun m ↦ (g.hom m.val).toLinearMap (CornerLeftIdeal.idemp he)
              map_add' := fun m₁ m₂ ↦ by
                have hadd : (m₁ + m₂).val = m₁.val + m₂.val := rfl
                change (g.hom (m₁ + m₂).val).toLinearMap (CornerLeftIdeal.idemp he) = _
                rw [hadd, map_add]; rfl
              map_smul' := fun b m ↦ by
                have hsmul : (b • m).val = (MulOpposite.op b.unop.1) • m.val := rfl
                change (g.hom (b • m).val).toLinearMap (CornerLeftIdeal.idemp he) =
                  b • (g.hom m.val).toLinearMap (CornerLeftIdeal.idemp he)
                rw [hsmul, map_smul]
                have h_eq : b.unop.1 • CornerLeftIdeal.idemp he =
                    b • CornerLeftIdeal.idemp he :=
                  CornerLeftIdeal.ext (by
                    change b.unop.1 * e = e * b.unop.1
                    rw [he.corner_val_mul, he.mul_corner_val])
                change (g.hom m.val).toLinearMap (b.unop.1 • CornerLeftIdeal.idemp he) = _
                rw [h_eq, map_smul] }
          left_inv := fun f ↦ by
            ext m
            change f.hom ⟨(MulOpposite.op e) • m.val, _⟩ = f.hom m
            congr 1
            exact RightCornerSubmodule.ext m.op_idemp_smul
          right_inv := fun g ↦ by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro m
            apply RightCornerCoind.ext
            apply LinearMap.ext
            intro x
            let m' : M := (MulOpposite.op x.val) • m
            have h1 : (g.hom m).toLinearMap (x.val • CornerLeftIdeal.idemp he) =
                (g.hom m).toLinearMap x :=
              congrArg (g.hom m).toLinearMap (CornerLeftIdeal.ext x.mul_idemp)
            have h2 : (g.hom m').toLinearMap (CornerLeftIdeal.idemp he) =
                (g.hom m).toLinearMap (x.val • CornerLeftIdeal.idemp he) := by
              change (g.hom ((MulOpposite.op x.val) • m)).toLinearMap
                (CornerLeftIdeal.idemp he) = _
              rw [map_smul]
              rfl
            exact h2.trans h1 }
      homEquiv_naturality_left_symm := fun {M' M N} h g ↦
        ModuleCat.hom_ext (LinearMap.ext fun m ↦ rfl)
      homEquiv_naturality_right := fun {M N N'} f l ↦
        ModuleCat.hom_ext (LinearMap.ext fun m ↦ RightCornerCoind.ext (LinearMap.ext fun x ↦ rfl)) }

/-- Restriction functor $i^* = (-)e$ on finite-dimensional right modules `FinDimRightMod`. -/
@[expose] def finDimAlgResMod (k : Type u) [Field k] {A : Type u} [Ring A] [Algebra k A] {e : A}
    (he : IsIdempotentElem e) :
    FinDimRightMod k A ⥤ FinDimRightMod k he.Corner :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ algResMod he) fun M ↦
    have _ : FiniteDimensional k M.obj := M.property
    finiteDimensional_algResMod_obj he M.obj

/-- Bimodule coinduction functor $i_* = \mathrm{Hom}_B(Ae, -)$ on finite-dimensional right modules
`FinDimRightMod` (Proposition 6.8, lines 916–919). -/
def finDimAlgCoindMod (k : Type u) [Field k] {A : Type u} [Ring A] [Algebra k A]
    [FiniteDimensional k A] {e : A} (he : IsIdempotentElem e) :
    FinDimRightMod k he.Corner ⥤ FinDimRightMod k A :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ algCoindMod he) fun N ↦
    have _ : FiniteDimensional k N.obj := N.property
    finiteDimensional_algCoindMod_obj he N.obj

/-- Adjunction $i^* = (-)e \dashv \mathrm{Hom}_B(Ae, -) = i_*$ on `FinDimRightMod`
(Proposition 6.8, lines 916–920). -/
noncomputable def finDimAlgResCoindAdjunction (k : Type u) [Field k] {A : Type u} [Ring A]
    [Algebra k A] [FiniteDimensional k A] {e : A} (he : IsIdempotentElem e) :
    finDimAlgResMod k he ⊣ finDimAlgCoindMod k he :=
  let adj := algResCoindAdjunction he
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N ↦
        { toFun := fun f ↦
            ObjectProperty.homMk (X := M) (Y := (finDimAlgCoindMod k he).obj N)
              (adj.homEquiv M.obj N.obj f.hom)
          invFun := fun g ↦
            ObjectProperty.homMk (X := (finDimAlgResMod k he).obj M) (Y := N)
              ((adj.homEquiv M.obj N.obj).symm g.hom)
          left_inv := fun f ↦ (ObjectProperty.ι _).map_injective
            ((adj.homEquiv M.obj N.obj).left_inv f.hom)
          right_inv := fun g ↦ (ObjectProperty.ι _).map_injective
            ((adj.homEquiv M.obj N.obj).right_inv g.hom) }
      homEquiv_naturality_left_symm := fun {_ _ _} h g ↦
        (ObjectProperty.ι _).map_injective (adj.homEquiv_naturality_left_symm h.hom g.hom)
      homEquiv_naturality_right := fun {_ _ _} f l ↦
        (ObjectProperty.ι _).map_injective (adj.homEquiv_naturality_right f.hom l.hom) }

instance instIsIsoFinDimAlgResCoindCounit (k : Type u) [Field k] {A : Type u} [Ring A]
    [Algebra k A] [FiniteDimensional k A] {e : A} (he : IsIdempotentElem e) :
    IsIso (finDimAlgResCoindAdjunction k he).counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro N
  let compressLeft (x : CornerLeftIdeal he) : he.Corner :=
    ⟨e * x.val, (Subsemigroup.mem_corner_iff he).2
      ⟨by rw [← mul_assoc, he.eq], by rw [mul_assoc, x.mul_idemp]⟩⟩
  let invHom : N.obj ⟶ (algResMod he).obj ((algCoindMod he).obj N.obj) :=
    ModuleCat.ofHom (X := N.obj) (Y := (algResMod he).obj ((algCoindMod he).obj N.obj))
      { toFun := fun n ↦
          ⟨⟨{ toFun := fun x ↦ (MulOpposite.op (compressLeft x)) • n
              map_add' := fun x₁ x₂ ↦ by
                have hadd : compressLeft (x₁ + x₂) = compressLeft x₁ + compressLeft x₂ :=
                  Subtype.ext (mul_add e x₁.val x₂.val)
                rw [hadd, MulOpposite.op_add, add_smul]
              map_smul' := fun b x ↦ by
                have hmul : compressLeft (b • x) = compressLeft x * b.unop :=
                  Subtype.ext (by
                    change e * (x.val * b.unop.1) = (e * x.val) * b.unop.1
                    rw [mul_assoc])
                rw [hmul, MulOpposite.op_mul, mul_smul]
                rfl }⟩,
           RightCornerCoind.ext (LinearMap.ext fun x ↦ by
             have h_ex : compressLeft (e • x) = compressLeft x :=
               Subtype.ext (by
                 change e * (e * x.val) = e * x.val
                 rw [← mul_assoc, he.eq])
             change (MulOpposite.op (compressLeft (e • x))) • n =
               (MulOpposite.op (compressLeft x)) • n
             rw [h_ex])⟩
        map_add' := fun n₁ n₂ ↦ RightCornerSubmodule.ext (RightCornerCoind.ext (LinearMap.ext
          fun _ ↦ smul_add _ n₁ n₂))
        map_smul' := fun b n ↦ RightCornerSubmodule.ext (RightCornerCoind.ext (LinearMap.ext
          fun x ↦ by
            have h_eq : b.unop * compressLeft x = compressLeft (b.unop.1 • x) := by
              apply Subtype.ext
              change b.unop.1 * (e * x.val) = e * (b.unop.1 * x.val)
              rw [← mul_assoc, he.corner_val_mul, ← mul_assoc, he.mul_corner_val]
            have h_smul : (MulOpposite.op (compressLeft x)) • (b • n) =
                (MulOpposite.op (compressLeft (b.unop.1 • x))) • n := by
              rw [← mul_smul]
              conv_lhs =>
                arg 1
                rw [← MulOpposite.op_unop b, ← MulOpposite.op_mul, h_eq]
            exact h_smul)) }
  let counitApp := (finDimAlgResCoindAdjunction k he).counit.app N
  have h_inv_hom : ObjectProperty.homMk
      (X := N) (Y := (finDimAlgResMod k he).obj ((finDimAlgCoindMod k he).obj N)) invHom ≫
      counitApp = 𝟙 N := by
    apply (ObjectProperty.ι _).map_injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro n
    dsimp [counitApp, finDimAlgResCoindAdjunction, algResCoindAdjunction,
      Adjunction.mkOfHomEquiv]
    have hone : compressLeft (CornerLeftIdeal.idemp he) = 1 := Subtype.ext he.eq
    exact (congrArg (fun z : he.Corner ↦ (MulOpposite.op z) • n) hone).trans
      (by rw [MulOpposite.op_one, one_smul])
  have h_hom_inv : counitApp ≫ ObjectProperty.homMk
      (X := N) (Y := (finDimAlgResMod k he).obj ((finDimAlgCoindMod k he).obj N)) invHom =
      𝟙 ((finDimAlgCoindMod k he ⋙ finDimAlgResMod k he).obj N) := by
    apply (ObjectProperty.ι _).map_injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply RightCornerSubmodule.ext
    apply RightCornerCoind.ext
    apply LinearMap.ext
    intro x
    dsimp [counitApp, finDimAlgResCoindAdjunction, algResCoindAdjunction,
      Adjunction.mkOfHomEquiv]
    let φ' : RightCornerSubmodule he ((algCoindMod he).obj N.obj) := φ
    have h_op_ex :
        e • x = (MulOpposite.op (compressLeft x)) • CornerLeftIdeal.idemp he := by
      apply CornerLeftIdeal.ext
      change e * x.val = e * (e * x.val)
      rw [← mul_assoc, he.eq]
    have h_eval : φ'.val.toLinearMap (e • x) = φ'.val.toLinearMap x := by
      have h1 : ((MulOpposite.op e) • φ'.val).toLinearMap x = φ'.val.toLinearMap x := by
        rw [φ'.op_idemp_smul]
      exact h1
    have h_smul : (MulOpposite.op (compressLeft x)) •
        (φ'.val.toLinearMap (CornerLeftIdeal.idemp he)) =
        φ'.val.toLinearMap ((MulOpposite.op (compressLeft x)) • CornerLeftIdeal.idemp he) :=
      (φ'.val.toLinearMap.map_smul (MulOpposite.op (compressLeft x))
        (CornerLeftIdeal.idemp he)).symm
    exact h_smul.trans ((congrArg φ'.val.toLinearMap h_op_ex.symm).trans h_eval)
  exact ⟨⟨ObjectProperty.homMk
    (X := N) (Y := (finDimAlgResMod k he).obj ((finDimAlgCoindMod k he).obj N)) invHom,
    h_hom_inv, h_inv_hom⟩⟩

/-- Algebraic coinduction $i_* = \mathrm{Hom}_B(Ae, -)$ is fully faithful on `FinDimRightMod`. -/
noncomputable def finDimAlgCoindModFullyFaithful (k : Type u) [Field k] {A : Type u} [Ring A]
    [Algebra k A] [FiniteDimensional k A] {e : A} (he : IsIdempotentElem e) :
    (finDimAlgCoindMod k he).FullyFaithful :=
  (finDimAlgResCoindAdjunction k he).fullyFaithfulROfIsIsoCounit

end RightModulesAndBimoduleFunctors

end Papers.arxiv_2510_23580
