module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imed Basdouri, Mariem Jendoubi, Ahmed
   Zahari Abdou Damdji, "Related Hom-rhizaform algebras and Rota-Baxter Operators, Hom-Rhizaform
   Family Algebras", arXiv:2512.06798, https://arxiv.org/abs/2512.06798. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Papers.arxiv_2512_06798.Basic

import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# O-Operators, Rota-Baxter Operators, and Connes Cocycles on Hom-Rhizaform Algebras

This module formalizes Sections 3 and 4 of Basdouri, Jendoubi, and Damdji (`arXiv:2512.06798`),
building on `Papers.arxiv_2512_06798.Basic`.

## Main declarations

- `IsOOperator`, `isOOperator_iff`, `IsOOperator.toHomModuleHom`, `IsRotaBaxterOp`,
  `isRotaBaxterOp_iff`: $\mathcal{O}$-operators associated to bimodules over multiplicative
  Hom-algebras and weight-$0$ Rota-Baxter operators.
- `HomSplitAlgebra.ofOOperator`, `isHomRhizaform_ofOOperator`, `oOperatorHom`,
  `HomSplitAlgebra.rangeOfOOperator`, `oOperatorRangeHom`, `isHomRhizaform_rangeOfOOperator`:
  the Hom-rhizaform algebra induced by an $\mathcal{O}$-operator on a bimodule $V$, the total
  Hom-algebra morphism $T : (V, \ast, \beta) \to (A, \cdot, \alpha)$, and the induced
  Hom-rhizaform structure on the range $T(V)$ without assuming injectivity of $T$.
- `HomSplitAlgebra.ofRotaBaxterOp`, `isHomRhizaform_ofRotaBaxterOp`: the Hom-rhizaform algebra
  induced by a weight-$0$ Rota-Baxter operator on a Hom-anti-associative algebra.
- `exists_compatible_isHomRhizaform_iff_exists_equiv_oOperator`: equivalence between compatible
  Hom-rhizaform structures on a Hom-anti-associative algebra and invertible
  $\mathcal{O}$-operators.
- `threeDimTwistedRB`, `threeDimTwistedRB_split_nontrivial`, `fourDimNonInjOOp_range_nontrivial`:
  concrete nontrivial twisted Rota-Baxter and non-injective $\mathcal{O}$-operator witnesses.
- `IsConnesCocycle`, `IsConnesCompatibleSplit`, `not_thm42_symmetric`, `not_thm42_twisted`:
  scalar Connes cocycles on Hom-magmas, compatible splits, and 4-dimensional counterexamples over
  `ℚ` showing failure of the splitting theorem in the symmetric untwisted case and in the
  skew-symmetric twisted ($\alpha \neq \mathrm{id}$) case.
- `HomSplitAlgebra.ofConnesCocycle`, `homRhizaform_of_skew_connesCocycle_equiv`,
  `homRhizaform_of_skew_connesCocycle`, `homRhizaform_of_skew_connesCocycle_ker_eq_bot`,
  `fourDimSkewCocycleWitness_spec`: sharp repaired splitting theorem for untwisted skew-symmetric
  nondegenerate Connes cocycles and a concrete 4-dimensional witness.

## Source correspondence

- `HomRhizaformAlgebras.tex`:
  - Section 3 definitions (`\mathcal{O}`-operator and weight-0 Rota-Baxter operator):
    `IsOOperator`, `IsRotaBaxterOp`, `isOOperator_iff`, `isRotaBaxterOp_iff`.
  - Section 3 construction from an `\mathcal{O}`-operator:
    `HomSplitAlgebra.ofOOperator`, `isHomRhizaform_ofOOperator`, `oOperatorHom`,
    `HomSplitAlgebra.rangeOfOOperator`, `oOperatorRangeHom`, `isHomRhizaform_rangeOfOOperator`.
  - Section 3 Rota-Baxter corollary:
    `HomSplitAlgebra.ofRotaBaxterOp`, `isHomRhizaform_ofRotaBaxterOp`.
  - Section 3 invertible `\mathcal{O}`-operator characterization:
    `exists_compatible_isHomRhizaform_iff_exists_equiv_oOperator`.
  - Section 4 Connes cocycle definition and splitting theorem:
    `IsConnesCocycle`, `IsConnesCompatibleSplit`, `not_thm42_symmetric`, `not_thm42_twisted`,
    `HomSplitAlgebra.ofConnesCocycle`, `homRhizaform_of_skew_connesCocycle_equiv`,
    `homRhizaform_of_skew_connesCocycle`.

## Formalization Notes

- In Section 4, the existence of a compatible split satisfying $B(x \succ y, z) = B(y, z \ast x)$
  and $B(x \prec y, z) = B(x, y \ast z)$ requires skew-symmetry $B(x, y) = -B(y, x)$ and
  untwistedness $\alpha = \mathrm{id}$:
  1. For a symmetric nondegenerate Connes cocycle even with $\alpha = \mathrm{id}$, the cocycle
     identity gives $B(x \ast y, z) = -(B(y, z \ast x) + B(x, y \ast z))$ with the opposite sign,
     and no compatible split with $x \succ y + x \prec y = x \ast y$ exists
     (`not_thm42_symmetric`).
  2. For a twisted ($\alpha \neq \mathrm{id}$) skew-symmetric nondegenerate Connes cocycle (even
     when $B(\alpha(x), y) = B(x, \alpha(y))$ holds alongside $B(\alpha(x), \alpha(y)) = B(x, y)$),
     the cocycle identity pairs products with $\alpha(c)$ rather than $c$, and again no compatible
     split exists (`not_thm42_twisted`).
  Under the sharp additional hypotheses $\alpha = \mathrm{id}$ and $B(x, y) = -B(y, x)$, the
  splitting holds both over any commutative ring given an isomorphism $A \simeq A^*$ induced by $B$
  (`homRhizaform_of_skew_connesCocycle_equiv`) and over any field in finite dimensions for
  nondegenerate $B$ (`homRhizaform_of_skew_connesCocycle`).
-/

public section

namespace Papers.arxiv_2512_06798

universe u v w

/-! ### 1. O-Operators and Weight-0 Rota-Baxter Operators -/

section OOperators

variable {R : Type u} [CommRing R]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [AddCommGroup V] [Module R V]

/-- An *$\mathcal{O}$-operator* of a Hom-algebra `H = (A, *, α)` associated to a bimodule action
`B` on `M = (V, β)` is an `R`-linear map `T : V →ₗ[R] A` satisfying `T ∘ β = α ∘ T` and
`T(u) * T(v) = T(l(T(u))(v) + r(u)(T(v)))` for all `u, v ∈ V`. -/
class IsOOperator {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (T : V →ₗ[R] A) : Prop where
  /-- Intertwining of twisting endomorphisms: `T(β(v)) = α(T(v))`. -/
  map_twist : ∀ v : V, T (M.twist v) = H.twist (T v)
  /-- The $\mathcal{O}$-operator identity: `T(u) * T(v) = T(l(T(u))(v) + r(u)(T(v)))`. -/
  o_op : ∀ u v : V, H.mul (T u) (T v) = T (B.left.act (T u) v + B.right.act u (T v))

/-- Characterization of `IsOOperator`. -/
@[simp, grind =]
theorem isOOperator_iff {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (T : V →ₗ[R] A) :
    IsOOperator B T ↔
      (∀ v : V, T (M.twist v) = H.twist (T v)) ∧
      (∀ u v : V, H.mul (T u) (T v) = T (B.left.act (T u) v + B.right.act u (T v))) :=
  ⟨fun h ↦ ⟨h.map_twist, h.o_op⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- View an $\mathcal{O}$-operator as a Hom-module morphism `M → H.toHomModule`. -/
@[expose] def IsOOperator.toHomModuleHom {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (T : V →ₗ[R] A) [IsOOperator B T] :
    HomModuleHom M H.toHomModule where
  toLinearMap := T
  map_twist' := IsOOperator.map_twist (B := B) (T := T)

/-- Evaluation of `IsOOperator.toHomModuleHom`. -/
@[simp, grind =]
theorem IsOOperator.toHomModuleHom_apply {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (T : V →ₗ[R] A) [IsOOperator B T] (v : V) :
    IsOOperator.toHomModuleHom B T v = T v := rfl

/-- A *Rota-Baxter operator of weight `0`* on a Hom-algebra `H = (A, *, α)` is an
$\mathcal{O}$-operator associated to the regular bimodule `(A, l_*, r_*, α)`. -/
abbrev IsRotaBaxterOp (H : HomAlgebra R A) (T : A →ₗ[R] A) : Prop :=
  IsOOperator (HomAlgebra.BimoduleAction.regular H) T

/-- Expanded characterization of a weight-`0` Rota-Baxter operator on a Hom-algebra. -/
theorem isRotaBaxterOp_iff (H : HomAlgebra R A) (T : A →ₗ[R] A) :
    IsRotaBaxterOp H T ↔
      (∀ x : A, T (H.twist x) = H.twist (T x)) ∧
      (∀ x y : A, H.mul (T x) (T y) = T (H.mul (T x) y + H.mul x (T y))) := by
  simp only [IsRotaBaxterOp, isOOperator_iff, HomAlgebra.BimoduleAction.regular_left_act,
    HomAlgebra.BimoduleAction.regular_right_act]

namespace HomSplitAlgebra

/-- The split Hom-algebra on `V` induced by an $\mathcal{O}$-operator `T : V →ₗ[R] A` with
`u ≻ v = l(T(u))(v)` and `u ≺ v = r(u)(T(v))`. -/
@[expose] def ofOOperator {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (T : V →ₗ[R] A) : HomSplitAlgebra R V where
  toHomModule := M
  prec :=
    { toFun := fun u ↦ (B.right.act u).comp T
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by simp
      map_smul' := fun r u ↦ LinearMap.ext fun v ↦ by simp }
  succ := B.left.act.comp T

/-- Twisting map of `HomSplitAlgebra.ofOOperator`. -/
@[simp, grind =]
theorem ofOOperator_twist {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (T : V →ₗ[R] A) (v : V) :
    (ofOOperator B T).twist v = M.twist v := rfl

/-- Left operation `u ≺ v = r(u)(T(v))` of `HomSplitAlgebra.ofOOperator`. -/
@[simp, grind =]
theorem ofOOperator_prec {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (T : V →ₗ[R] A) (u v : V) :
    (ofOOperator B T).prec u v = B.right.act u (T v) := rfl

/-- Right operation `u ≻ v = l(T(u))(v)` of `HomSplitAlgebra.ofOOperator`. -/
@[simp, grind =]
theorem ofOOperator_succ {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (T : V →ₗ[R] A) (u v : V) :
    (ofOOperator B T).succ u v = B.left.act (T u) v := rfl

/-- Total multiplication on `HomSplitAlgebra.ofOOperator`. -/
@[simp, grind =]
theorem ofOOperator_totalMul {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (T : V →ₗ[R] A) (u v : V) :
    (ofOOperator B T).totalMul u v = B.left.act (T u) v + B.right.act u (T v) := rfl

end HomSplitAlgebra

/-- Any $\mathcal{O}$-operator induces a multiplicative split Hom-algebra on `V`. -/
instance isMultiplicativeSplit_ofOOperator {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (T : V →ₗ[R] A) [IsOOperator B T] :
    (HomSplitAlgebra.ofOOperator B T).IsMultiplicativeSplit where
  map_prec u v := by
    simp only [HomSplitAlgebra.ofOOperator_twist, HomSplitAlgebra.ofOOperator_prec,
      B.right.map_twist, IsOOperator.map_twist (B := B) (T := T)]
  map_succ u v := by
    simp only [HomSplitAlgebra.ofOOperator_twist, HomSplitAlgebra.ofOOperator_succ,
      B.left.map_twist, IsOOperator.map_twist (B := B) (T := T)]

/-- An $\mathcal{O}$-operator associated to a Hom-anti-associative bimodule induces a
Hom-rhizaform algebra structure on `V` (`u ≻ v = l(T(u))(v)`, `u ≺ v = r(u)(T(v))`). -/
theorem isHomRhizaform_ofOOperator {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (T : V →ₗ[R] A)
    [IsHomAntiAssocBimodule B] [IsOOperator B T] :
    (HomSplitAlgebra.ofOOperator B T).IsHomRhizaform where
  map_prec := (isMultiplicativeSplit_ofOOperator B T).map_prec
  map_succ := (isMultiplicativeSplit_ofOOperator B T).map_succ
  total_succ u v w := by
    simp only [HomSplitAlgebra.ofOOperator_succ, HomSplitAlgebra.ofOOperator_prec,
      HomSplitAlgebra.ofOOperator_twist]
    rw [← IsOOperator.o_op (B := B) (T := T) u v,
      IsOOperator.map_twist (B := B) (T := T) u,
      IsHomAntiAssocBimodule.left_left (B := B) (T u) (T v) w, neg_neg]
  prec_total u v w := by
    simp only [HomSplitAlgebra.ofOOperator_prec, HomSplitAlgebra.ofOOperator_succ,
      HomSplitAlgebra.ofOOperator_twist]
    rw [← IsOOperator.o_op (B := B) (T := T) v w,
      IsOOperator.map_twist (B := B) (T := T) w]
    exact eq_neg_of_add_eq_zero_left
      (by rw [IsHomAntiAssocBimodule.right_right (B := B) (T v) (T w) u, add_neg_cancel])
  succ_prec u v w := by
    simp only [HomSplitAlgebra.ofOOperator_succ, HomSplitAlgebra.ofOOperator_prec,
      HomSplitAlgebra.ofOOperator_twist]
    rw [IsOOperator.map_twist (B := B) (T := T) u,
      IsOOperator.map_twist (B := B) (T := T) w]
    exact IsHomAntiAssocBimodule.left_right (B := B) (T u) (T w) v

/-- An $\mathcal{O}$-operator `T : V →ₗ[R] A` is a Hom-algebra morphism from the total
Hom-algebra `(ofOOperator B T).totalHomAlgebra` to `H`. -/
@[expose] def oOperatorHom {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (T : V →ₗ[R] A) [IsOOperator B T] :
    HomAlgebraHom (HomSplitAlgebra.ofOOperator B T).totalHomAlgebra H where
  toLinearMap := T
  map_twist' v := IsOOperator.map_twist (B := B) (T := T) v
  map_mul' u v := (IsOOperator.o_op (B := B) (T := T) u v).symm

/-- Evaluation of `oOperatorHom`. -/
@[simp, grind =]
theorem oOperatorHom_apply {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (T : V →ₗ[R] A) [IsOOperator B T] (v : V) :
    oOperatorHom B T v = T v := rfl

section RangeStructure

variable {H : HomAlgebra R A} {M : HomModule R V}
  (B : HomAlgebra.BimoduleAction H M) (T : V →ₗ[R] A)

/-- Twisting stability of the range `LinearMap.range T` under `H.twist`. -/
theorem isOOperator_twist_mem_range [IsOOperator B T] {x : A} (hx : x ∈ LinearMap.range T) :
    H.twist x ∈ LinearMap.range T := by
  rcases hx with ⟨v, rfl⟩
  exact ⟨M.twist v, IsOOperator.map_twist (B := B) (T := T) v⟩

/-- Vanishing on `ker T` in the right factor of `u ≻ v`: if `T w = 0`, then
`T(l(T u)(w)) = 0` for all `u`, so `T(u ≻ v)` depends only on `T u` and `T v`. -/
theorem isOOperator_succ_eq_zero_of_eq_zero [IsOOperator B T] {w : V} (hw : T w = 0) (u : V) :
    T (B.left.act (T u) w) = 0 := by
  have h := IsOOperator.o_op (B := B) (T := T) u w
  rw [hw, map_zero, map_zero, add_zero] at h
  exact h.symm

/-- Vanishing on `ker T` in the left factor of `u ≺ v`: if `T u = 0`, then
`T(r(u)(T v)) = 0` for all `v`, so `T(u ≺ v)` depends only on `T u` and `T v`. -/
theorem isOOperator_prec_eq_zero_of_eq_zero [IsOOperator B T] {u : V} (hu : T u = 0) (v : V) :
    T (B.right.act u (T v)) = 0 := by
  have h := IsOOperator.o_op (B := B) (T := T) u v
  rw [hu, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, zero_add] at h
  exact h.symm

private theorem isOOperator_succ_wellDef [IsOOperator B T] (x : LinearMap.range T)
    {v₁ v₂ : V} (hv : T v₁ = T v₂) :
    T (B.left.act x.1 v₁) = T (B.left.act x.1 v₂) := by
  rcases x.2 with ⟨u, hu⟩
  rw [← hu, ← sub_eq_zero, ← map_sub, ← map_sub]
  exact isOOperator_succ_eq_zero_of_eq_zero B T (by rw [map_sub, hv, sub_self]) u

private theorem isOOperator_prec_wellDef [IsOOperator B T] {u₁ u₂ : V} (hu : T u₁ = T u₂)
    (y : LinearMap.range T) :
    T (B.right.act u₁ y.1) = T (B.right.act u₂ y.1) := by
  rcases y.2 with ⟨v, hv⟩
  rw [← hv, ← sub_eq_zero, ← map_sub, ← LinearMap.sub_apply, ← map_sub]
  exact isOOperator_prec_eq_zero_of_eq_zero B T (by rw [map_sub, hu, sub_self]) v

/-- The induced split Hom-algebra structure on `LinearMap.range T` (`T(V)`) given by
`T(u) ≻ T(v) = T(u ≻ v)` and `T(u) ≺ T(v) = T(u ≺ v)`, without requiring `T` to be injective. -/
@[expose] noncomputable def HomSplitAlgebra.rangeOfOOperator [IsOOperator B T] :
    HomSplitAlgebra R (LinearMap.range T) where
  twist := H.twist.restrict (fun _ hx ↦ isOOperator_twist_mem_range B T hx)
  prec :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            ⟨T (B.right.act (LinearMap.mem_range.mp x.2).choose y.1),
              B.right.act (LinearMap.mem_range.mp x.2).choose y.1, rfl⟩
          map_add' := fun y₁ y₂ ↦ Subtype.ext (by simp [map_add])
          map_smul' := fun r y ↦ Subtype.ext (by simp [map_smul]) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ Subtype.ext (by
        have hx₁ := (LinearMap.mem_range.mp x₁.2).choose_spec
        have hx₂ := (LinearMap.mem_range.mp x₂.2).choose_spec
        have hx₁₂ := (LinearMap.mem_range.mp (x₁ + x₂).2).choose_spec
        have heq :
            T (LinearMap.mem_range.mp (x₁ + x₂).2).choose =
              T ((LinearMap.mem_range.mp x₁.2).choose +
                (LinearMap.mem_range.mp x₂.2).choose) := by
          rw [map_add, hx₁, hx₂, hx₁₂]; rfl
        change T (B.right.act (LinearMap.mem_range.mp (x₁ + x₂).2).choose y.1) =
          T (B.right.act (LinearMap.mem_range.mp x₁.2).choose y.1) +
            T (B.right.act (LinearMap.mem_range.mp x₂.2).choose y.1)
        rw [isOOperator_prec_wellDef B T heq y, map_add, LinearMap.add_apply, map_add])
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ Subtype.ext (by
        have hx := (LinearMap.mem_range.mp x.2).choose_spec
        have hrx := (LinearMap.mem_range.mp (r • x).2).choose_spec
        have heq :
            T (LinearMap.mem_range.mp (r • x).2).choose =
              T (r • (LinearMap.mem_range.mp x.2).choose) := by
          rw [map_smul, hx, hrx]; rfl
        change T (B.right.act (LinearMap.mem_range.mp (r • x).2).choose y.1) =
          r • T (B.right.act (LinearMap.mem_range.mp x.2).choose y.1)
        rw [isOOperator_prec_wellDef B T heq y, map_smul, LinearMap.smul_apply, map_smul]) }
  succ :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            ⟨T (B.left.act x.1 (LinearMap.mem_range.mp y.2).choose),
              B.left.act x.1 (LinearMap.mem_range.mp y.2).choose, rfl⟩
          map_add' := fun y₁ y₂ ↦ Subtype.ext (by
            have hy₁ := (LinearMap.mem_range.mp y₁.2).choose_spec
            have hy₂ := (LinearMap.mem_range.mp y₂.2).choose_spec
            have hy₁₂ := (LinearMap.mem_range.mp (y₁ + y₂).2).choose_spec
            have heq :
                T (LinearMap.mem_range.mp (y₁ + y₂).2).choose =
                  T ((LinearMap.mem_range.mp y₁.2).choose +
                    (LinearMap.mem_range.mp y₂.2).choose) := by
              rw [map_add, hy₁, hy₂, hy₁₂]; rfl
            change T (B.left.act x.1 (LinearMap.mem_range.mp (y₁ + y₂).2).choose) =
              T (B.left.act x.1 (LinearMap.mem_range.mp y₁.2).choose) +
                T (B.left.act x.1 (LinearMap.mem_range.mp y₂.2).choose)
            rw [isOOperator_succ_wellDef B T x heq, map_add, map_add])
          map_smul' := fun r y ↦ Subtype.ext (by
            have hy := (LinearMap.mem_range.mp y.2).choose_spec
            have hry := (LinearMap.mem_range.mp (r • y).2).choose_spec
            have heq :
                T (LinearMap.mem_range.mp (r • y).2).choose =
                  T (r • (LinearMap.mem_range.mp y.2).choose) := by
              rw [map_smul, hy, hry]; rfl
            change T (B.left.act x.1 (LinearMap.mem_range.mp (r • y).2).choose) =
              r • T (B.left.act x.1 (LinearMap.mem_range.mp y.2).choose)
            rw [isOOperator_succ_wellDef B T x heq, map_smul, map_smul]) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ Subtype.ext (by simp [map_smul]) }

/-- Underlying value of the twisting map on `HomSplitAlgebra.rangeOfOOperator`. -/
@[simp, grind =]
theorem HomSplitAlgebra.rangeOfOOperator_twist [IsOOperator B T] (x : LinearMap.range T) :
    ((HomSplitAlgebra.rangeOfOOperator B T).twist x : A) = H.twist x := rfl

/-- Evaluation of `prec` on `HomSplitAlgebra.rangeOfOOperator` at `T.rangeRestrict`. -/
@[simp, grind =]
theorem HomSplitAlgebra.rangeOfOOperator_prec_rangeRestrict [IsOOperator B T] (u v : V) :
    (HomSplitAlgebra.rangeOfOOperator B T).prec (T.rangeRestrict u) (T.rangeRestrict v) =
      T.rangeRestrict ((HomSplitAlgebra.ofOOperator B T).prec u v) := by
  refine Subtype.ext ?_
  have hu : T (LinearMap.mem_range.mp (T.rangeRestrict u).2).choose = T u :=
    (LinearMap.mem_range.mp (T.rangeRestrict u).2).choose_spec
  exact isOOperator_prec_wellDef B T hu (T.rangeRestrict v)

/-- Evaluation of `succ` on `HomSplitAlgebra.rangeOfOOperator` at `T.rangeRestrict`. -/
@[simp, grind =]
theorem HomSplitAlgebra.rangeOfOOperator_succ_rangeRestrict [IsOOperator B T] (u v : V) :
    (HomSplitAlgebra.rangeOfOOperator B T).succ (T.rangeRestrict u) (T.rangeRestrict v) =
      T.rangeRestrict ((HomSplitAlgebra.ofOOperator B T).succ u v) := by
  refine Subtype.ext ?_
  have hv : T (LinearMap.mem_range.mp (T.rangeRestrict v).2).choose = T v :=
    (LinearMap.mem_range.mp (T.rangeRestrict v).2).choose_spec
  exact isOOperator_succ_wellDef B T (T.rangeRestrict u) hv

/-- The range restriction `T.rangeRestrict` as a split Hom-algebra morphism
`ofOOperator B T → rangeOfOOperator B T`. -/
@[expose] noncomputable def oOperatorRangeHom [IsOOperator B T] :
    HomSplitHom (HomSplitAlgebra.ofOOperator B T) (HomSplitAlgebra.rangeOfOOperator B T) where
  toLinearMap := T.rangeRestrict
  map_twist' v := Subtype.ext (IsOOperator.map_twist (B := B) (T := T) v)
  map_prec' u v := (HomSplitAlgebra.rangeOfOOperator_prec_rangeRestrict B T u v).symm
  map_succ' u v := (HomSplitAlgebra.rangeOfOOperator_succ_rangeRestrict B T u v).symm

/-- Evaluation of `oOperatorRangeHom`. -/
@[simp, grind =]
theorem oOperatorRangeHom_apply [IsOOperator B T] (v : V) :
    oOperatorRangeHom B T v = T.rangeRestrict v := rfl

/-- Surjective pushforward of `IsHomRhizaform` along a `HomSplitHom`. -/
theorem HomSplitHom.isHomRhizaform_of_surjective {D₁ : HomSplitAlgebra R V}
    {C : Type*} [AddCommGroup C] [Module R C] {D₂ : HomSplitAlgebra R C}
    (f : HomSplitHom D₁ D₂) (hf : Function.Surjective f) [D₁.IsHomRhizaform] :
    D₂.IsHomRhizaform where
  map_prec x y := by
    obtain ⟨u, rfl⟩ := hf x
    obtain ⟨v, rfl⟩ := hf y
    rw [← f.map_prec, ← f.map_twist, HomSplitAlgebra.IsMultiplicativeSplit.map_prec,
      f.map_prec, f.map_twist, f.map_twist]
  map_succ x y := by
    obtain ⟨u, rfl⟩ := hf x
    obtain ⟨v, rfl⟩ := hf y
    rw [← f.map_succ, ← f.map_twist, HomSplitAlgebra.IsMultiplicativeSplit.map_succ,
      f.map_succ, f.map_twist, f.map_twist]
  total_succ x y z := by
    obtain ⟨u, rfl⟩ := hf x
    obtain ⟨v, rfl⟩ := hf y
    obtain ⟨w, rfl⟩ := hf z
    rw [← f.map_succ, ← f.map_prec, ← f.map_add, ← f.map_twist, ← f.map_succ,
      HomSplitAlgebra.IsWeakHomRhizaform.total_succ, f.map_neg, f.map_succ, f.map_twist,
      f.map_succ]
  prec_total x y z := by
    obtain ⟨u, rfl⟩ := hf x
    obtain ⟨v, rfl⟩ := hf y
    obtain ⟨w, rfl⟩ := hf z
    rw [← f.map_succ, ← f.map_prec, ← f.map_add, ← f.map_twist, ← f.map_prec,
      HomSplitAlgebra.IsWeakHomRhizaform.prec_total, f.map_neg, f.map_prec, f.map_prec,
      f.map_twist]
  succ_prec x y z := by
    obtain ⟨u, rfl⟩ := hf x
    obtain ⟨v, rfl⟩ := hf y
    obtain ⟨w, rfl⟩ := hf z
    rw [← f.map_prec, ← f.map_twist, ← f.map_succ,
      HomSplitAlgebra.IsWeakHomRhizaform.succ_prec, f.map_neg, f.map_prec, f.map_succ,
      f.map_twist]

/-- The range `LinearMap.range T` of an $\mathcal{O}$-operator associated to a
Hom-anti-associative bimodule inherits a Hom-rhizaform algebra structure via `rangeOfOOperator`. -/
theorem isHomRhizaform_rangeOfOOperator [IsHomAntiAssocBimodule B] [IsOOperator B T] :
    (HomSplitAlgebra.rangeOfOOperator B T).IsHomRhizaform := by
  let _ := isHomRhizaform_ofOOperator B T
  exact HomSplitHom.isHomRhizaform_of_surjective (oOperatorRangeHom B T)
    (fun ⟨_, v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩)

end RangeStructure

/-- The split Hom-algebra on `A` induced by a weight-`0` Rota-Baxter operator `T : A →ₗ[R] A`:
`x ≻ y = T(x) * y` and `x ≺ y = x * T(y)`. -/
@[expose]
def HomSplitAlgebra.ofRotaBaxterOp (H : HomAlgebra R A) (T : A →ₗ[R] A) : HomSplitAlgebra R A :=
  HomSplitAlgebra.ofOOperator (HomAlgebra.BimoduleAction.regular H) T

/-- Twisting map of `HomSplitAlgebra.ofRotaBaxterOp`. -/
@[simp, grind =]
theorem HomSplitAlgebra.ofRotaBaxterOp_twist (H : HomAlgebra R A) (T : A →ₗ[R] A) (x : A) :
    (HomSplitAlgebra.ofRotaBaxterOp H T).twist x = H.twist x := rfl

/-- Left operation `x ≺ y = x * T(y)` of `HomSplitAlgebra.ofRotaBaxterOp`. -/
@[simp, grind =]
theorem HomSplitAlgebra.ofRotaBaxterOp_prec (H : HomAlgebra R A) (T : A →ₗ[R] A) (x y : A) :
    (HomSplitAlgebra.ofRotaBaxterOp H T).prec x y = H.mul x (T y) := rfl

/-- Right operation `x ≻ y = T(x) * y` of `HomSplitAlgebra.ofRotaBaxterOp`. -/
@[simp, grind =]
theorem HomSplitAlgebra.ofRotaBaxterOp_succ (H : HomAlgebra R A) (T : A →ₗ[R] A) (x y : A) :
    (HomSplitAlgebra.ofRotaBaxterOp H T).succ x y = H.mul (T x) y := rfl

/-- Total multiplication on `HomSplitAlgebra.ofRotaBaxterOp`. -/
@[simp, grind =]
theorem HomSplitAlgebra.ofRotaBaxterOp_totalMul (H : HomAlgebra R A) (T : A →ₗ[R] A) (x y : A) :
    (HomSplitAlgebra.ofRotaBaxterOp H T).totalMul x y = H.mul (T x) y + H.mul x (T y) := rfl

/-- A weight-`0` Rota-Baxter operator on a Hom-anti-associative algebra `H` induces a
Hom-rhizaform algebra structure via `x ≻ y = T(x) * y` and `x ≺ y = x * T(y)`. -/
theorem isHomRhizaform_ofRotaBaxterOp (H : HomAlgebra R A)
    [(HomMagma.ofHomAlgebra H).IsHomAntiAssociative] (T : A →ₗ[R] A) [IsRotaBaxterOp H T] :
    (HomSplitAlgebra.ofRotaBaxterOp H T).IsHomRhizaform := by
  let _ := isHomAntiAssocBimodule_regular H
  exact isHomRhizaform_ofOOperator (HomAlgebra.BimoduleAction.regular H) T

/-- A Hom-algebra `H` admits a compatible Hom-rhizaform structure if and only if it admits an
invertible $\mathcal{O}$-operator associated to a Hom-anti-associative bimodule (both conditions
imply Hom-anti-associativity of `H`). -/
theorem exists_compatible_isHomRhizaform_iff_exists_equiv_oOperator (H : HomAlgebra R A) :
    (∃ D : HomSplitAlgebra R A, D.IsHomRhizaform ∧ D.twist = H.twist ∧ D.totalMul = H.mul) ↔
      ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module R V) (M : HomModule R V)
        (B : HomAlgebra.BimoduleAction H M) (T : V ≃ₗ[R] A),
        IsHomAntiAssocBimodule B ∧ IsOOperator B (T : V →ₗ[R] A) := by
  constructor
  · rintro ⟨D, hD, htw, hmul⟩
    let B : HomAlgebra.BimoduleAction H H.toHomModule :=
      { left :=
          { act := D.succ
            map_twist' := fun a v ↦ by
              rw [← htw]
              exact hD.map_succ a v }
        right :=
          { act := D.prec
            map_twist' := fun v a ↦ by
              rw [← htw]
              exact hD.map_prec v a } }
    have hB : IsHomAntiAssocBimodule B :=
      { left_left := fun a b m ↦ by
          change D.succ (H.twist a) (D.succ b m) = -D.succ (H.mul a b) (H.twist m)
          rw [← htw, ← hmul, HomSplitAlgebra.totalMul_apply, hD.total_succ a b m, neg_neg]
        right_right := fun a b m ↦ by
          change D.prec (D.prec m a) (H.twist b) = -D.prec (H.twist m) (H.mul a b)
          rw [← htw, ← hmul, HomSplitAlgebra.totalMul_apply, hD.prec_total m a b, neg_neg]
        left_right := fun a b m ↦ by
          change D.succ (H.twist a) (D.prec m b) = -D.prec (D.succ a m) (H.twist b)
          rw [← htw]
          exact hD.succ_prec a m b }
    have hO : IsOOperator B ((LinearEquiv.refl R A : A ≃ₗ[R] A) : A →ₗ[R] A) :=
      { map_twist := fun _ ↦ rfl
        o_op := fun u v ↦ by
          change H.mul u v = D.succ u v + D.prec u v
          rw [← hmul]
          rfl }
    exact ⟨A, inferInstance, inferInstance, H.toHomModule, B, LinearEquiv.refl R A, hB, hO⟩
  · rintro ⟨V, _, _, M, B, T, hB, hO⟩
    let D₀ := HomSplitAlgebra.ofOOperator B (T : V →ₗ[R] A)
    let _ := isHomRhizaform_ofOOperator B (T : V →ₗ[R] A)
    let D : HomSplitAlgebra R A :=
      { toHomModule := H.toHomModule
        prec :=
          { toFun := fun x ↦ (T.toLinearMap.comp (D₀.prec (T.symm x))).comp T.symm.toLinearMap
            map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp [map_add]
            map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by simp [map_smul] }
        succ :=
          { toFun := fun x ↦ (T.toLinearMap.comp (D₀.succ (T.symm x))).comp T.symm.toLinearMap
            map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp [map_add]
            map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by simp [map_smul] } }
    let e : HomSplitEquiv D₀ D :=
      { toLinearEquiv := T
        map_twist' := fun v ↦ hO.map_twist v
        map_prec' := fun u v ↦ by
          change T (D₀.prec u v) = T (D₀.prec (T.symm (T u)) (T.symm (T v)))
          simp only [LinearEquiv.symm_apply_apply]
        map_succ' := fun u v ↦ by
          change T (D₀.succ u v) = T (D₀.succ (T.symm (T u)) (T.symm (T v)))
          simp only [LinearEquiv.symm_apply_apply] }
    have hD : D.IsHomRhizaform := (e.isHomRhizaform_iff).mp inferInstance
    refine ⟨D, hD, rfl, LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
    change T (D₀.succ (T.symm x) (T.symm y)) + T (D₀.prec (T.symm x) (T.symm y)) = H.mul x y
    rw [← map_add]
    have hoop := (hO.o_op (T.symm x) (T.symm y)).symm
    simpa [D₀, LinearEquiv.apply_symm_apply] using hoop

/-- If a Hom-algebra `H` admits a compatible Hom-rhizaform structure, then `H` is
Hom-anti-associative. -/
theorem isHomAntiAssociative_of_compatible_isHomRhizaform (H : HomAlgebra R A)
    (D : HomSplitAlgebra R A) [D.IsHomRhizaform] (htw : D.twist = H.twist)
    (hmul : D.totalMul = H.mul) : (HomMagma.ofHomAlgebra H).IsHomAntiAssociative where
  twist_mul_assoc x y z := by
    have ha := (D.isHomAntiAssociative_totalMagma).twist_mul_assoc x y z
    simp only [HomSplitAlgebra.totalMagma_mul, HomSplitAlgebra.totalMagma_twist] at ha
    simp only [HomMagma.ofHomAlgebra_mul, HomMagma.ofHomAlgebra_twist, ← htw, ← hmul,
      HomSplitAlgebra.totalMul_apply]
    exact ha

end OOperators

/-! ### 2. Concrete Nontrivial O-Operator and Rota-Baxter Witnesses -/

section OOperatorWitness

private theorem threeDimTwistedAntiAssoc_twist (x : Fin 3 → ℚ) :
    threeDimTwistedAntiAssoc.twist x = ![2 * x 0, 4 * x 1, 8 * x 2] := rfl

private theorem threeDimTwistedAntiAssoc_mul (x y : Fin 3 → ℚ) :
    threeDimTwistedAntiAssoc.mul x y = ![0, x 0 * y 0, x 1 * y 0 - x 0 * y 1] := rfl

/-- A nontrivial weight-`0` Rota-Baxter operator `T(e₀) = 2e₀, T(e₁) = e₁, T(e₂) = (2/3)e₂` on
the 3-dimensional twisted Hom-anti-associative algebra `threeDimTwistedAntiAssoc`. -/
def threeDimTwistedRB : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun x := ![2 * x 0, x 1, (2 / 3) * x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

/-- `threeDimTwistedRB` is a weight-`0` Rota-Baxter operator on `threeDimTwistedAntiAssoc`. -/
instance instIsRotaBaxterOp_threeDimTwistedRB :
    IsRotaBaxterOp threeDimTwistedAntiAssoc threeDimTwistedRB where
  map_twist x := by
    ext i
    fin_cases i <;> first |
      (simp [threeDimTwistedRB, threeDimTwistedAntiAssoc_twist]; done) |
      (simp [threeDimTwistedRB, threeDimTwistedAntiAssoc_twist]; ring)
  o_op x y := by
    ext i
    fin_cases i <;> first |
      (simp [threeDimTwistedRB, threeDimTwistedAntiAssoc_mul]; done) |
      (simp [threeDimTwistedRB, threeDimTwistedAntiAssoc_mul]; ring)

/-- Non-vacuity and nontriviality of the Hom-rhizaform algebra induced by `threeDimTwistedRB`. -/
theorem threeDimTwistedRB_split_nontrivial :
    let D := HomSplitAlgebra.ofRotaBaxterOp threeDimTwistedAntiAssoc threeDimTwistedRB
    D.IsHomRhizaform ∧
      threeDimTwistedRB ≠ 0 ∧
      threeDimTwistedRB ≠ LinearMap.id ∧
      threeDimTwistedAntiAssoc.twist ≠ LinearMap.id ∧
      ∃ x y : Fin 3 → ℚ, D.prec x y ≠ 0 ∧ D.succ x y ≠ 0 := by
  let D := HomSplitAlgebra.ofRotaBaxterOp threeDimTwistedAntiAssoc threeDimTwistedRB
  refine ⟨isHomRhizaform_ofRotaBaxterOp threeDimTwistedAntiAssoc threeDimTwistedRB,
    ?_, ?_, ?_, ![1, 0, 0], ![1, 0, 0], ?_, ?_⟩
  · intro h
    have hv := congrFun (LinearMap.congr_fun h ![1, 0, 0]) 0
    simp [threeDimTwistedRB] at hv
  · intro h
    have hv := congrFun (LinearMap.congr_fun h ![1, 0, 0]) 0
    simp [threeDimTwistedRB] at hv
  · intro h
    have hv := congrFun (LinearMap.congr_fun h ![1, 0, 0]) 0
    simp [threeDimTwistedAntiAssoc_twist] at hv
  · intro h
    have h1 := congrFun h 1
    simp [threeDimTwistedRB, threeDimTwistedAntiAssoc_mul] at h1
  · intro h
    have h1 := congrFun h 1
    simp [threeDimTwistedRB, threeDimTwistedAntiAssoc_mul] at h1

/-- Projection `Fin 4 → ℚ` onto `Fin 3 → ℚ` providing a non-injective $\mathcal{O}$-operator
onto `threeDimTwistedAntiAssoc`. -/
def fourDimNonInjOOpMap : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun x := ![2 * x 0, x 1, (2 / 3) * x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

/-- 4-dimensional Hom-module `(Fin 4 → ℚ, β)` with `β(e₀)=2e₀, β(e₁)=4e₁, β(e₂)=8e₂, β(e₃)=e₃`. -/
def fourDimNonInjHomModule : HomModule ℚ (Fin 4 → ℚ) where
  twist :=
    { toFun := fun x ↦ ![2 * x 0, 4 * x 1, 8 * x 2, x 3]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Bimodule action of `threeDimTwistedAntiAssoc` on `fourDimNonInjHomModule` supported on the
first three coordinates. -/
def fourDimNonInjBimodule :
    HomAlgebra.BimoduleAction threeDimTwistedAntiAssoc fourDimNonInjHomModule where
  left :=
    { act :=
        { toFun := fun a ↦
            { toFun := fun v ↦ ![0, a 0 * v 0, a 1 * v 0 - a 0 * v 1, 0]
              map_add' := fun v₁ v₂ ↦ by ext i; fin_cases i <;> simp <;> ring
              map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }
          map_add' := fun a₁ a₂ ↦ LinearMap.ext fun v ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun r a ↦ LinearMap.ext fun v ↦ by ext i; fin_cases i <;> simp <;> ring }
      map_twist' := fun a v ↦ by
        ext i
        fin_cases i <;> first |
          (simp [fourDimNonInjHomModule, threeDimTwistedAntiAssoc_twist]; done) |
          (simp [fourDimNonInjHomModule, threeDimTwistedAntiAssoc_twist]; ring) }
  right :=
    { act :=
        { toFun := fun v ↦
            { toFun := fun a ↦ ![0, v 0 * a 0, v 1 * a 0 - v 0 * a 1, 0]
              map_add' := fun a₁ a₂ ↦ by ext i; fin_cases i <;> simp <;> ring
              map_smul' := fun r a ↦ by ext i; fin_cases i <;> simp <;> ring }
          map_add' := fun v₁ v₂ ↦ LinearMap.ext fun a ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun r v ↦ LinearMap.ext fun a ↦ by ext i; fin_cases i <;> simp <;> ring }
      map_twist' := fun v a ↦ by
        ext i
        fin_cases i <;> first |
          (simp [fourDimNonInjHomModule, threeDimTwistedAntiAssoc_twist]; done) |
          (simp [fourDimNonInjHomModule, threeDimTwistedAntiAssoc_twist]; ring) }

/-- `fourDimNonInjBimodule` is a Hom-anti-associative bimodule over `threeDimTwistedAntiAssoc`. -/
instance instIsHomAntiAssocBimodule_fourDimNonInj :
    IsHomAntiAssocBimodule fourDimNonInjBimodule where
  left_left a b m := by
    ext i
    fin_cases i <;> first |
      (simp [fourDimNonInjBimodule, threeDimTwistedAntiAssoc_mul]; done) |
      (simp [fourDimNonInjBimodule, threeDimTwistedAntiAssoc_mul,
        threeDimTwistedAntiAssoc_twist, fourDimNonInjHomModule]; ring)
  right_right a b m := by
    ext i
    fin_cases i <;> first |
      (simp [fourDimNonInjBimodule, threeDimTwistedAntiAssoc_mul]; done) |
      (simp [fourDimNonInjBimodule, threeDimTwistedAntiAssoc_mul,
        threeDimTwistedAntiAssoc_twist, fourDimNonInjHomModule]; ring)
  left_right a b m := by
    ext i
    fin_cases i <;> first |
      (simp [fourDimNonInjBimodule]; done) |
      (simp [fourDimNonInjBimodule, threeDimTwistedAntiAssoc_twist, fourDimNonInjHomModule]; ring)

/-- `fourDimNonInjOOpMap` is a non-injective $\mathcal{O}$-operator onto
`threeDimTwistedAntiAssoc`. -/
instance instIsOOperator_fourDimNonInj :
    IsOOperator fourDimNonInjBimodule fourDimNonInjOOpMap where
  map_twist v := by
    ext i
    fin_cases i <;> first |
      (simp [fourDimNonInjOOpMap, fourDimNonInjHomModule, threeDimTwistedAntiAssoc_twist]; done) |
      (simp [fourDimNonInjOOpMap, fourDimNonInjHomModule, threeDimTwistedAntiAssoc_twist]; ring)
  o_op u v := by
    ext i
    fin_cases i <;> first |
      (simp [fourDimNonInjOOpMap, fourDimNonInjBimodule, threeDimTwistedAntiAssoc_mul]; done) |
      (simp [fourDimNonInjOOpMap, fourDimNonInjBimodule, threeDimTwistedAntiAssoc_mul]; ring)

/-- Non-vacuity of `HomSplitAlgebra.rangeOfOOperator` for a non-injective $\mathcal{O}$-operator:
`fourDimNonInjOOpMap` is non-injective yet induces a nontrivial Hom-rhizaform structure on its
range. -/
theorem fourDimNonInjOOp_range_nontrivial :
    (HomSplitAlgebra.rangeOfOOperator fourDimNonInjBimodule fourDimNonInjOOpMap).IsHomRhizaform ∧
      ¬ Function.Injective fourDimNonInjOOpMap ∧
      ∃ x y : LinearMap.range fourDimNonInjOOpMap,
        (HomSplitAlgebra.rangeOfOOperator fourDimNonInjBimodule fourDimNonInjOOpMap).prec x y ≠ 0 ∧
        (HomSplitAlgebra.rangeOfOOperator fourDimNonInjBimodule fourDimNonInjOOpMap).succ x y ≠
          0 := by
  refine ⟨isHomRhizaform_rangeOfOOperator fourDimNonInjBimodule fourDimNonInjOOpMap, ?_,
    fourDimNonInjOOpMap.rangeRestrict ![1, 0, 0, 0],
    fourDimNonInjOOpMap.rangeRestrict ![1, 0, 0, 0], ?_, ?_⟩
  · intro hinj
    have h0 : fourDimNonInjOOpMap ![0, 0, 0, 1] = fourDimNonInjOOpMap 0 := by
      ext i; fin_cases i <;> simp [fourDimNonInjOOpMap]
    have hne : (![0, 0, 0, 1] : Fin 4 → ℚ) ≠ 0 := by
      intro heq
      have h3 := congrFun heq 3
      simp at h3
    exact hne (hinj h0)
  · rw [HomSplitAlgebra.rangeOfOOperator_prec_rangeRestrict]
    intro h
    have h1 :
        fourDimNonInjOOpMap
            ((HomSplitAlgebra.ofOOperator fourDimNonInjBimodule fourDimNonInjOOpMap).prec
              ![1, 0, 0, 0] ![1, 0, 0, 0]) 1 = 0 :=
      congrFun (congrArg Subtype.val h) 1
    simp [fourDimNonInjOOpMap, fourDimNonInjBimodule] at h1
  · rw [HomSplitAlgebra.rangeOfOOperator_succ_rangeRestrict]
    intro h
    have h1 :
        fourDimNonInjOOpMap
            ((HomSplitAlgebra.ofOOperator fourDimNonInjBimodule fourDimNonInjOOpMap).succ
              ![1, 0, 0, 0] ![1, 0, 0, 0]) 1 = 0 :=
      congrFun (congrArg Subtype.val h) 1
    simp [fourDimNonInjOOpMap, fourDimNonInjBimodule] at h1

end OOperatorWitness

/-! ### 3. Scalar Connes Cocycles and Counterexamples -/

section ConnesCocycles

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- A bilinear form `B : A × A → R` is a *Connes cocycle* on a Hom-magma `H = (A, *, α)` if
`B(a * b, α(c)) + B(b * c, α(a)) + B(c * a, α(b)) = 0` for all `a, b, c` and
`B(α(x), α(y)) = B(x, y)` for all `x, y`. -/
@[expose] def IsConnesCocycle (H : HomMagma R A) (B : LinearMap.BilinForm R A) : Prop :=
  (∀ a b c : A,
    B (H.mul a b) (H.twist c) + B (H.mul b c) (H.twist a) + B (H.mul c a) (H.twist b) = 0) ∧
  (∀ x y : A, B (H.twist x) (H.twist y) = B x y)

/-- Characterization of `IsConnesCocycle`. -/
@[simp, grind =]
theorem isConnesCocycle_iff (H : HomMagma R A) (B : LinearMap.BilinForm R A) :
    IsConnesCocycle H B ↔
      (∀ a b c : A,
        B (H.mul a b) (H.twist c) + B (H.mul b c) (H.twist a) +
          B (H.mul c a) (H.twist b) = 0) ∧
      (∀ x y : A, B (H.twist x) (H.twist y) = B x y) :=
  Iff.rfl

/-- Compatibility between a split Hom-algebra `D` and a bilinear form `B` on `H`:
`B(x ≻ y, z) = B(y, z * x)` and `B(x ≺ y, z) = B(x, y * z)` for all `x, y, z`. -/
@[expose] def IsConnesCompatibleSplit (H : HomMagma R A) (B : LinearMap.BilinForm R A)
    (D : HomSplitAlgebra R A) : Prop :=
  (∀ x y z : A, B (D.succ x y) z = B y (H.mul z x)) ∧
  (∀ x y z : A, B (D.prec x y) z = B x (H.mul y z))

/-- Characterization of `IsConnesCompatibleSplit`. -/
@[simp, grind =]
theorem isConnesCompatibleSplit_iff (H : HomMagma R A) (B : LinearMap.BilinForm R A)
    (D : HomSplitAlgebra R A) :
    IsConnesCompatibleSplit H B D ↔
      (∀ x y z : A, B (D.succ x y) z = B y (H.mul z x)) ∧
      (∀ x y z : A, B (D.prec x y) z = B x (H.mul y z)) := by
  cases D
  exact Iff.rfl

/-- 4-dimensional untwisted Hom-anti-associative `ℚ`-algebra (`e₀ * e₁ = e₃`, `e₁ * e₀ = e₃`,
`e₁ * e₁ = -2e₂`, `α = id`), carrying both a symmetric nondegenerate Connes cocycle without
compatible split and a skew-symmetric nondegenerate Connes cocycle with compatible split. -/
def fourDimUntwistedAntiAssoc : HomAlgebra ℚ (Fin 4 → ℚ) where
  twist := LinearMap.id
  mul :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![0, 0, -2 * x 1 * y 1, x 0 * y 1 + x 1 * y 0]
          map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp <;> ring }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_mul' _ _ := rfl

/-- `fourDimUntwistedAntiAssoc` is Hom-anti-associative. -/
instance instIsHomAntiAssociative_fourDimUntwistedAntiAssoc :
    (HomMagma.ofHomAlgebra fourDimUntwistedAntiAssoc).IsHomAntiAssociative where
  twist_mul_assoc x y z := by
    ext i
    fin_cases i <;> simp [fourDimUntwistedAntiAssoc]

/-- Symmetric nondegenerate bilinear form `B(e₀, e₂) = B(e₂, e₀) = 1`,
`B(e₁, e₃) = B(e₃, e₁) = 1` on `Fin 4 → ℚ`. -/
def fourDimSymmBilin : LinearMap.BilinForm ℚ (Fin 4 → ℚ) where
  toFun x :=
    { toFun := fun y ↦ x 0 * y 2 + x 2 * y 0 + x 1 * y 3 + x 3 * y 1
      map_add' := fun y₁ y₂ ↦ by simp; ring
      map_smul' := fun r y ↦ by simp; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp; ring
  map_smul' r x := LinearMap.ext fun y ↦ by simp; ring

/-- Counterexample in the symmetric untwisted case: `fourDimSymmBilin` is a symmetric
nondegenerate Connes cocycle on `fourDimUntwistedAntiAssoc` (`α = id`), yet no split Hom-algebra
`D` can satisfy `IsConnesCompatibleSplit` together with `D.totalMul = H.mul`. -/
theorem not_thm42_symmetric :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (H : HomAlgebra ℚ A)
      (B : LinearMap.BilinForm ℚ A),
      (HomMagma.ofHomAlgebra H).IsHomAntiAssociative ∧
      H.twist = LinearMap.id ∧
      IsConnesCocycle (HomMagma.ofHomAlgebra H) B ∧
      B.IsSymm ∧
      B.Nondegenerate ∧
      LinearMap.ker B = ⊥ ∧
      ¬ ∃ D : HomSplitAlgebra ℚ A,
        IsConnesCompatibleSplit (HomMagma.ofHomAlgebra H) B D ∧ D.totalMul = H.mul := by
  refine ⟨Fin 4 → ℚ, inferInstance, inferInstance, fourDimUntwistedAntiAssoc,
    fourDimSymmBilin, instIsHomAntiAssociative_fourDimUntwistedAntiAssoc, rfl, ?_, ?_, ?_, ?_,
    ?_⟩
  · refine ⟨fun a b c ↦ ?_, fun _ _ ↦ rfl⟩
    simp [fourDimSymmBilin, fourDimUntwistedAntiAssoc]
    ring
  · refine ⟨fun x y ↦ ?_⟩
    simp [fourDimSymmBilin]
    ring
  · refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have h0 := hx ![0, 0, 1, 0]
      have h1 := hx ![0, 0, 0, 1]
      have h2 := hx ![1, 0, 0, 0]
      have h3 := hx ![0, 1, 0, 0]
      simp [fourDimSymmBilin] at h0 h1 h2 h3
      ext i
      fin_cases i <;> assumption
    · have h0 := hy ![0, 0, 1, 0]
      have h1 := hy ![0, 0, 0, 1]
      have h2 := hy ![1, 0, 0, 0]
      have h3 := hy ![0, 1, 0, 0]
      simp [fourDimSymmBilin] at h0 h1 h2 h3
      ext i
      fin_cases i <;> assumption
  · refine LinearMap.BilinForm.Nondegenerate.ker_eq_bot ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have h0 := hx ![0, 0, 1, 0]
      have h1 := hx ![0, 0, 0, 1]
      have h2 := hx ![1, 0, 0, 0]
      have h3 := hx ![0, 1, 0, 0]
      simp [fourDimSymmBilin] at h0 h1 h2 h3
      ext i
      fin_cases i <;> assumption
    · have h0 := hy ![0, 0, 1, 0]
      have h1 := hy ![0, 0, 0, 1]
      have h2 := hy ![1, 0, 0, 0]
      have h3 := hy ![0, 1, 0, 0]
      simp [fourDimSymmBilin] at h0 h1 h2 h3
      ext i
      fin_cases i <;> assumption
  · rintro ⟨D, hcomp, hmul⟩
    have heq := LinearMap.congr_fun (LinearMap.congr_fun hmul ![0, 1, 0, 0]) ![0, 1, 0, 0]
    have hb :
        fourDimSymmBilin (D.totalMul ![0, 1, 0, 0] ![0, 1, 0, 0]) ![1, 0, 0, 0] =
          fourDimSymmBilin (fourDimUntwistedAntiAssoc.mul ![0, 1, 0, 0] ![0, 1, 0, 0])
            ![1, 0, 0, 0] := by
      rw [heq]
    rw [HomSplitAlgebra.totalMul_apply, map_add, LinearMap.add_apply,
      hcomp.1 ![0, 1, 0, 0] ![0, 1, 0, 0] ![1, 0, 0, 0],
      hcomp.2 ![0, 1, 0, 0] ![0, 1, 0, 0] ![1, 0, 0, 0]] at hb
    simp [fourDimSymmBilin, fourDimUntwistedAntiAssoc] at hb
    norm_num at hb

/-- 4-dimensional twisted Hom-anti-associative `ℚ`-algebra (`e₀ * e₁ = e₃`, `e₁ * e₀ = e₃`,
`e₁ * e₁ = 2e₂`, `α(e₀)=e₀, α(e₁)=-e₁, α(e₂)=e₂, α(e₃)=-e₃`). -/
def fourDimTwistedAntiAssoc : HomAlgebra ℚ (Fin 4 → ℚ) where
  twist :=
    { toFun := fun x ↦ ![x 0, -x 1, x 2, -x 3]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
  mul :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![0, 0, 2 * x 1 * y 1, x 0 * y 1 + x 1 * y 0]
          map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp <;> ring }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_mul' x y := by
    ext i
    fin_cases i <;> first | (simp; done) | (simp; ring)

/-- `fourDimTwistedAntiAssoc` is Hom-anti-associative. -/
instance instIsHomAntiAssociative_fourDimTwistedAntiAssoc :
    (HomMagma.ofHomAlgebra fourDimTwistedAntiAssoc).IsHomAntiAssociative where
  twist_mul_assoc x y z := by
    ext i
    fin_cases i <;> simp [fourDimTwistedAntiAssoc]

/-- Skew-symmetric nondegenerate bilinear form `B(e₀, e₂) = 1`, `B(e₂, e₀) = -1`,
`B(e₁, e₃) = 1`, `B(e₃, e₁) = -1` on `Fin 4 → ℚ`. -/
def fourDimSkewBilin : LinearMap.BilinForm ℚ (Fin 4 → ℚ) where
  toFun x :=
    { toFun := fun y ↦ x 0 * y 2 - x 2 * y 0 + x 1 * y 3 - x 3 * y 1
      map_add' := fun y₁ y₂ ↦ by simp; ring
      map_smul' := fun r y ↦ by simp; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp; ring
  map_smul' r x := LinearMap.ext fun y ↦ by simp; ring

/-- `fourDimSkewBilin` is skew-symmetric and nondegenerate. -/
theorem fourDimSkewBilin_skew_and_nondegenerate :
    (∀ x y : Fin 4 → ℚ, fourDimSkewBilin x y = -fourDimSkewBilin y x) ∧
      fourDimSkewBilin.Nondegenerate := by
  refine ⟨fun x y ↦ ?_, ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩⟩
  · simp [fourDimSkewBilin]
    ring
  · have h0 := hx ![0, 0, 1, 0]
    have h1 := hx ![0, 0, 0, 1]
    have h2 := hx ![1, 0, 0, 0]
    have h3 := hx ![0, 1, 0, 0]
    simp [fourDimSkewBilin] at h0 h1 h2 h3
    ext i
    fin_cases i <;> assumption
  · have h0 := hy ![0, 0, 1, 0]
    have h1 := hy ![0, 0, 0, 1]
    have h2 := hy ![1, 0, 0, 0]
    have h3 := hy ![0, 1, 0, 0]
    simp [fourDimSkewBilin] at h0 h1 h2 h3
    ext i
    fin_cases i <;> assumption

/-- Counterexample in the twisted skew-symmetric case: `fourDimSkewBilin` is a skew-symmetric
nondegenerate Connes cocycle on `fourDimTwistedAntiAssoc` (`α ≠ id`) satisfying both
`B(α x, α y) = B(x, y)` and `B(α x, y) = B(x, α y)`, yet no split Hom-algebra `D` can satisfy
`IsConnesCompatibleSplit` together with `D.totalMul = H.mul`. -/
theorem not_thm42_twisted :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (H : HomAlgebra ℚ A)
      (B : LinearMap.BilinForm ℚ A),
      (HomMagma.ofHomAlgebra H).IsHomAntiAssociative ∧
      H.twist ≠ LinearMap.id ∧
      IsConnesCocycle (HomMagma.ofHomAlgebra H) B ∧
      (∀ x y : A, B x y = -B y x) ∧
      B.Nondegenerate ∧
      (∀ x y : A, B (H.twist x) y = B x (H.twist y)) ∧
      ¬ ∃ D : HomSplitAlgebra ℚ A,
        IsConnesCompatibleSplit (HomMagma.ofHomAlgebra H) B D ∧ D.totalMul = H.mul := by
  refine ⟨Fin 4 → ℚ, inferInstance, inferInstance, fourDimTwistedAntiAssoc, fourDimSkewBilin,
    instIsHomAntiAssociative_fourDimTwistedAntiAssoc, ?_, ?_,
    fourDimSkewBilin_skew_and_nondegenerate.1, fourDimSkewBilin_skew_and_nondegenerate.2, ?_, ?_⟩
  · intro h
    have hv := congrFun (LinearMap.congr_fun h ![0, 1, 0, 0]) 1
    simp [fourDimTwistedAntiAssoc] at hv
    norm_num at hv
  · refine ⟨fun a b c ↦ ?_, fun x y ↦ ?_⟩
    · simp [fourDimSkewBilin, fourDimTwistedAntiAssoc]
      ring
    · simp [fourDimSkewBilin, fourDimTwistedAntiAssoc]
      ring
  · intro x y
    simp [fourDimSkewBilin, fourDimTwistedAntiAssoc]
  · rintro ⟨D, hcomp, hmul⟩
    have heq := LinearMap.congr_fun (LinearMap.congr_fun hmul ![0, 1, 0, 0]) ![0, 1, 0, 0]
    have hb :
        fourDimSkewBilin (D.totalMul ![0, 1, 0, 0] ![0, 1, 0, 0]) ![1, 0, 0, 0] =
          fourDimSkewBilin (fourDimTwistedAntiAssoc.mul ![0, 1, 0, 0] ![0, 1, 0, 0])
            ![1, 0, 0, 0] := by
      rw [heq]
    rw [HomSplitAlgebra.totalMul_apply, map_add, LinearMap.add_apply,
      hcomp.1 ![0, 1, 0, 0] ![0, 1, 0, 0] ![1, 0, 0, 0],
      hcomp.2 ![0, 1, 0, 0] ![0, 1, 0, 0] ![1, 0, 0, 0]] at hb
    simp [fourDimSkewBilin, fourDimTwistedAntiAssoc] at hb
    norm_num at hb

end ConnesCocycles

/-! ### 4. Repaired Splitting Theorem for Untwisted Skew-Symmetric Connes Cocycles -/

section RepairedConnesTheorem

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- Split Hom-algebra constructed from a Hom-algebra `H` and a linear equivalence
`T : A ≃ₗ[R] Module.Dual R A` via `T(x ≻ y)(z) = T(y)(z * x)` and `T(x ≺ y)(z) = T(x)(y * z)`. -/
@[expose] def HomSplitAlgebra.ofConnesCocycle (H : HomAlgebra R A) (T : A ≃ₗ[R] Module.Dual R A) :
    HomSplitAlgebra R A where
  toHomModule := H.toHomModule
  prec :=
    { toFun := fun x ↦
        { toFun := fun y ↦ T.symm ((H.mul y).dualMap (T x))
          map_add' := fun y₁ y₂ ↦ T.injective (LinearMap.ext fun z ↦ by simp)
          map_smul' := fun r y ↦ T.injective (LinearMap.ext fun z ↦ by simp) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦
        T.injective (LinearMap.ext fun z ↦ by simp)
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦
        T.injective (LinearMap.ext fun z ↦ by simp) }
  succ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ T.symm ((H.mul.flip x).dualMap (T y))
          map_add' := fun y₁ y₂ ↦ T.injective (LinearMap.ext fun z ↦ by simp)
          map_smul' := fun r y ↦ T.injective (LinearMap.ext fun z ↦ by simp) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦
        T.injective (LinearMap.ext fun z ↦ by simp)
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦
        T.injective (LinearMap.ext fun z ↦ by simp) }

/-- Twisting map of `HomSplitAlgebra.ofConnesCocycle`. -/
@[simp, grind =]
theorem HomSplitAlgebra.ofConnesCocycle_twist (H : HomAlgebra R A)
    (T : A ≃ₗ[R] Module.Dual R A) (x : A) :
    (HomSplitAlgebra.ofConnesCocycle H T).twist x = H.twist x := rfl

/-- Left operation of `HomSplitAlgebra.ofConnesCocycle`. -/
@[simp, grind =]
theorem HomSplitAlgebra.ofConnesCocycle_prec (H : HomAlgebra R A)
    (T : A ≃ₗ[R] Module.Dual R A) (x y : A) :
    (HomSplitAlgebra.ofConnesCocycle H T).prec x y = T.symm ((H.mul y).dualMap (T x)) := rfl

/-- Right operation of `HomSplitAlgebra.ofConnesCocycle`. -/
@[simp, grind =]
theorem HomSplitAlgebra.ofConnesCocycle_succ (H : HomAlgebra R A)
    (T : A ≃ₗ[R] Module.Dual R A) (x y : A) :
    (HomSplitAlgebra.ofConnesCocycle H T).succ x y = T.symm ((H.mul.flip x).dualMap (T y)) := rfl

/-- Evaluation of `T` on `(ofConnesCocycle H T).prec x y`. -/
theorem HomSplitAlgebra.apply_ofConnesCocycle_prec (H : HomAlgebra R A)
    (T : A ≃ₗ[R] Module.Dual R A) (x y z : A) :
    T ((HomSplitAlgebra.ofConnesCocycle H T).prec x y) z = T x (H.mul y z) := by
  simp

/-- Evaluation of `T` on `(ofConnesCocycle H T).succ x y`. -/
theorem HomSplitAlgebra.apply_ofConnesCocycle_succ (H : HomAlgebra R A)
    (T : A ≃ₗ[R] Module.Dual R A) (x y z : A) :
    T ((HomSplitAlgebra.ofConnesCocycle H T).succ x y) z = T y (H.mul z x) := by
  simp

/-- Repaired Connes cocycle splitting theorem over an arbitrary commutative ring `R`: if
`H.twist = id`, `B` is a skew-symmetric Connes cocycle on `H`, and `T : A ≃ₗ[R] Module.Dual R A`
represents `B`, then `HomSplitAlgebra.ofConnesCocycle H T` is a compatible Hom-rhizaform algebra
structure on `H` satisfying `IsConnesCompatibleSplit`. -/
theorem homRhizaform_of_skew_connesCocycle_equiv (H : HomAlgebra R A)
    [(HomMagma.ofHomAlgebra H).IsHomAntiAssociative] (htw : H.twist = LinearMap.id)
    (B : LinearMap.BilinForm R A) (hcoc : IsConnesCocycle (HomMagma.ofHomAlgebra H) B)
    (hskew : ∀ x y : A, B x y = -B y x) (T : A ≃ₗ[R] Module.Dual R A)
    (hT : ∀ x y : A, T x y = B x y) :
    let D := HomSplitAlgebra.ofConnesCocycle H T
    D.IsHomRhizaform ∧ D.twist = H.twist ∧ D.totalMul = H.mul ∧
      IsConnesCompatibleSplit (HomMagma.ofHomAlgebra H) B D := by
  let B_reg := HomAlgebra.BimoduleAction.regular H
  have hB_reg : IsHomAntiAssocBimodule B_reg := isHomAntiAssocBimodule_regular H
  let B_dual := dualUntwistedBimodule B_reg htw htw
  have hB_dual : IsHomAntiAssocBimodule B_dual :=
    isHomAntiAssocBimodule_dual_untwisted B_reg htw htw
  have hO : IsOOperator B_dual (T.symm : Module.Dual R A →ₗ[R] A) :=
    { map_twist := fun f ↦ T.injective (by
        ext z
        simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, htw, LinearMap.id_apply,
          dualHomModule_twist])
      o_op := fun f g ↦ T.injective (LinearMap.ext fun z ↦ by
        simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hT]
        have hcoc1 := hcoc.1 (T.symm f) (T.symm g) z
        simp only [HomMagma.ofHomAlgebra_mul, HomMagma.ofHomAlgebra_twist, htw,
          LinearMap.id_apply] at hcoc1
        have hs1 := hskew (H.mul (T.symm g) z) (T.symm f)
        have hs2 := hskew (H.mul z (T.symm f)) (T.symm g)
        have hsum :
            B (H.mul (T.symm f) (T.symm g)) z =
              B (T.symm g) (H.mul z (T.symm f)) + B (T.symm f) (H.mul (T.symm g) z) := by
          rw [hs1, hs2] at hcoc1
          refine add_neg_eq_zero.mp ?_
          calc
            B (H.mul (T.symm f) (T.symm g)) z +
                -(B (T.symm g) (H.mul z (T.symm f)) + B (T.symm f) (H.mul (T.symm g) z))
                = B (H.mul (T.symm f) (T.symm g)) z + -B (T.symm f) (H.mul (T.symm g) z) +
                    -B (T.symm g) (H.mul z (T.symm f)) := by abel
            _ = 0 := hcoc1
        rw [hsum]
        simp only [LinearMap.add_apply, B_dual, dualUntwistedBimodule_left_apply,
          dualUntwistedBimodule_right_apply, B_reg, HomAlgebra.BimoduleAction.regular_left_act,
          HomAlgebra.BimoduleAction.regular_right_act]
        rw [← hT (T.symm g) (H.mul z (T.symm f)), ← hT (T.symm f) (H.mul (T.symm g) z),
          T.apply_symm_apply, T.apply_symm_apply, add_comm]) }
  let D₀ := HomSplitAlgebra.ofOOperator B_dual (T.symm : Module.Dual R A →ₗ[R] A)
  have hD₀ : D₀.IsHomRhizaform :=
    isHomRhizaform_ofOOperator B_dual (T.symm : Module.Dual R A →ₗ[R] A)
  let D := HomSplitAlgebra.ofConnesCocycle H T
  let e : HomSplitEquiv D₀ D :=
    { toLinearEquiv := T.symm
      map_twist' := fun f ↦ hO.map_twist f
      map_prec' := fun f g ↦ congrArg T.symm (LinearMap.ext fun z ↦ by
        simp [D₀, B_dual, B_reg, T.apply_symm_apply])
      map_succ' := fun f g ↦ congrArg T.symm (LinearMap.ext fun z ↦ by
        simp [D₀, B_dual, B_reg, T.apply_symm_apply]) }
  refine ⟨(e.isHomRhizaform_iff).mp hD₀, rfl, LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_,
    ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩⟩
  · have hoop := hO.o_op (T x) (T y)
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hoop
    rw [hoop]
    change T.symm ((H.mul.flip x).dualMap (T y)) + T.symm ((H.mul y).dualMap (T x)) =
      T.symm (B_dual.left.act x (T y) + B_dual.right.act (T x) y)
    rw [← map_add]
    congr 1
  · rw [← hT (D.succ x y) z, HomSplitAlgebra.apply_ofConnesCocycle_succ, hT]; rfl
  · rw [← hT (D.prec x y) z, HomSplitAlgebra.apply_ofConnesCocycle_prec, hT]; rfl

end RepairedConnesTheorem

section FieldConnesTheorem

/-- Repaired Connes cocycle splitting theorem over a field `F` in finite dimension: every
untwisted (`H.twist = id`), skew-symmetric, nondegenerate Connes cocycle on a finite-dimensional
Hom-anti-associative algebra `H` induces a compatible Hom-rhizaform structure on `H`. -/
theorem homRhizaform_of_skew_connesCocycle {F : Type u} [Field F]
    {A : Type v} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    (H : HomAlgebra F A) [(HomMagma.ofHomAlgebra H).IsHomAntiAssociative]
    (htw : H.twist = LinearMap.id) (B : LinearMap.BilinForm F A)
    (hcoc : IsConnesCocycle (HomMagma.ofHomAlgebra H) B)
    (hskew : ∀ x y : A, B x y = -B y x) (hnd : B.Nondegenerate) :
    ∃ D : HomSplitAlgebra F A,
      D.IsHomRhizaform ∧ D.twist = H.twist ∧ D.totalMul = H.mul ∧
        IsConnesCompatibleSplit (HomMagma.ofHomAlgebra H) B D :=
  ⟨HomSplitAlgebra.ofConnesCocycle H (B.toDual hnd),
    homRhizaform_of_skew_connesCocycle_equiv H htw B hcoc hskew (B.toDual hnd)
      (fun x y ↦ LinearMap.BilinForm.toDual_def hnd (m := x) (n := y))⟩

/-- Kernel-triviality variant of `homRhizaform_of_skew_connesCocycle` over a finite-dimensional
vector space using `LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot`. -/
theorem homRhizaform_of_skew_connesCocycle_ker_eq_bot {F : Type u} [Field F]
    {A : Type v} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    (H : HomAlgebra F A) [(HomMagma.ofHomAlgebra H).IsHomAntiAssociative]
    (htw : H.twist = LinearMap.id) (B : LinearMap.BilinForm F A)
    (hcoc : IsConnesCocycle (HomMagma.ofHomAlgebra H) B)
    (hskew : ∀ x y : A, B x y = -B y x) (hker : LinearMap.ker B = ⊥) :
    ∃ D : HomSplitAlgebra F A,
      D.IsHomRhizaform ∧ D.twist = H.twist ∧ D.totalMul = H.mul ∧
        IsConnesCompatibleSplit (HomMagma.ofHomAlgebra H) B D :=
  homRhizaform_of_skew_connesCocycle H htw B hcoc hskew
    (LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr hker)

/-- Concrete 4-dimensional untwisted skew-symmetric witness inhabiting
`homRhizaform_of_skew_connesCocycle`, with nontrivial distinct split operations `prec ≠ succ`. -/
theorem fourDimSkewCocycleWitness_spec :
    IsConnesCocycle (HomMagma.ofHomAlgebra fourDimUntwistedAntiAssoc) fourDimSkewBilin ∧
      (∀ x y : Fin 4 → ℚ, fourDimSkewBilin x y = -fourDimSkewBilin y x) ∧
      fourDimSkewBilin.Nondegenerate ∧
      ∃ D : HomSplitAlgebra ℚ (Fin 4 → ℚ),
        D.IsHomRhizaform ∧
        D.twist = fourDimUntwistedAntiAssoc.twist ∧
        D.totalMul = fourDimUntwistedAntiAssoc.mul ∧
        IsConnesCompatibleSplit (HomMagma.ofHomAlgebra fourDimUntwistedAntiAssoc)
          fourDimSkewBilin D ∧
        ∃ x y : Fin 4 → ℚ, D.prec x y ≠ 0 ∧ D.succ x y ≠ 0 ∧ D.prec x y ≠ D.succ x y := by
  have hcoc :
      IsConnesCocycle (HomMagma.ofHomAlgebra fourDimUntwistedAntiAssoc) fourDimSkewBilin := by
    refine ⟨fun a b c ↦ ?_, fun _ _ ↦ rfl⟩
    simp [fourDimSkewBilin, fourDimUntwistedAntiAssoc]
    ring
  obtain ⟨D, hD, htw, hmul, hcomp⟩ := homRhizaform_of_skew_connesCocycle
    fourDimUntwistedAntiAssoc rfl fourDimSkewBilin hcoc
    fourDimSkewBilin_skew_and_nondegenerate.1 fourDimSkewBilin_skew_and_nondegenerate.2
  refine ⟨hcoc, fourDimSkewBilin_skew_and_nondegenerate.1,
    fourDimSkewBilin_skew_and_nondegenerate.2, D, hD, htw, hmul, hcomp,
    ![1, 0, 0, 0], ![0, 1, 0, 0], ?_, ?_, ?_⟩
  · intro hp
    have hb := hcomp.2 ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 1, 0, 0]
    rw [hp, LinearMap.BilinForm.zero_left] at hb
    simp [fourDimSkewBilin, fourDimUntwistedAntiAssoc] at hb
  · intro hs
    have hb := hcomp.1 ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 1, 0, 0]
    rw [hs, LinearMap.BilinForm.zero_left] at hb
    simp [fourDimSkewBilin, fourDimUntwistedAntiAssoc] at hb
  · intro hps
    have hb1 := hcomp.1 ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 1, 0, 0]
    have hb2 := hcomp.2 ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 1, 0, 0]
    rw [← hps, hb2] at hb1
    simp [fourDimSkewBilin, fourDimUntwistedAntiAssoc] at hb1
    norm_num at hb1

end FieldConnesTheorem

end Papers.arxiv_2512_06798
