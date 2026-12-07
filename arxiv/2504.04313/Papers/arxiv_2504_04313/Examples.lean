module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Z. Feng, "The Math Teaching Atlas:
   Trails, Anchors, and Compass in Action", arXiv:2504.04313 (v3),
   https://arxiv.org/abs/2504.04313v3, DOI: https://doi.org/10.5642/jhummath.ZXTF5739. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04313.RouteGraph
public import Papers.arxiv_2504_04313.Refinement
public import PaperLib.Probability.RandomWalk.ReflectionPrinciple.Ballot
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable

import PaperLib.Probability.RandomWalk.ReflectionPrinciple.RunningMax
import PaperLib.RepresentationTheory.Character.GroupDeterminant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases

/-!
# Worked Examples, Random-Walk First Return Time, and Non-Vacuity Witnesses

Worked mathematical examples, concrete route-graph instantiations, and non-vacuity witnesses
from Ivan Z. Feng, *The Math Teaching Atlas: Trails, Anchors, and Compass in Action*
(`arXiv:2504.04313v3`), formalized under standard Lean axioms:

1. **Inequality base-field extension**: `IneqTrail`,
   `elemIneqBase ⊆ advIneqBase`, base-field monotonicity, and strict separation of irreducibility.
2. **Groups of order `p ^ 2` are solvable**: prime-square classification,
   `group_isSolvable_of_card_eq_prime_sq`, and the 3-step `B`-irreducible routeway contrasted
   with defective and reducible 1-step units.
3. **Finite integral domains are fields**: `finite_integral_domain_has_inv`,
   `finiteIntegralDomainField`, and the 6-step `B`-irreducible routeway with two-way steps.
4. **Roadmaps and teaching atlases**: `commuteRoadmap` (longer `P`-route vs.
   shorter anchored `Q`-route Home → Father's Office → Campus Gate → School),
   `Roadmap.waypoints`, `Roadmap.toWideSubquiver`, and `commuteTeachingAtlas`.
5. **First return time of a symmetric simple random walk**: path-counting
   formulas on `TauCeti.Probability.integerWalk`, Ballot count connection, symmetry hint
   (`\eqref{eq:hint-prob}`), and closed-form return law (`\eqref{eq:main-prob}`).
6. **Compass, driving simulation, and non-complete refinement (`Sections 3.1, 3.2, 4.2`)**:
   `geometric_limit_zero_via_log`, `even_pow_two_mul`, `counterexample_detector` refutation of
   `∀ u : ℝ, 0 < u ^ 2`, and a non-complete 4-vertex witness for `exists_irreducible_refinement`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_04313

/-! ### Inequality Base-Field Extension -/

section InequalityBaseField

/-- Trails for scaling strict real inequalities: general positive scaling `mulPos` and the
specialized doubling shortcut `mulTwo`. -/
inductive IneqTrail : Type
  | mulPos | mulTwo
  deriving DecidableEq

/-- Single-step relation on real inequality pairs `(x, y)` (representing `x < y`). -/
def ineqStep : IneqTrail → (ℝ × ℝ) → (ℝ × ℝ) → Prop
  | .mulPos, (x, y), (x', y') => ∃ c : ℝ, 0 < c ∧ x' = c * x ∧ y' = c * y
  | .mulTwo, (x, y), (x', y') => x' = 2 * x ∧ y' = 2 * y

@[simp]
theorem ineqStep_mulPos (x y x' y' : ℝ) :
    ineqStep .mulPos (x, y) (x', y') ↔ ∃ c : ℝ, 0 < c ∧ x' = c * x ∧ y' = c * y := by rfl

@[simp]
theorem ineqStep_mulTwo (x y x' y' : ℝ) :
    ineqStep .mulTwo (x, y) (x', y') ↔ x' = 2 * x ∧ y' = 2 * y := by rfl

/-- Every `ineqStep` transition preserves strict real inequalities. -/
theorem ineqStep_sound {t : IneqTrail} {w₁ w₂ : ℝ × ℝ}
    (hstep : ineqStep t w₁ w₂) (h₁ : w₁.1 < w₁.2) : w₂.1 < w₂.2 := by
  rcases w₁ with ⟨x, y⟩; rcases w₂ with ⟨x', y'⟩
  cases t with
  | mulPos => rcases hstep with ⟨c, hc, rfl, rfl⟩; exact mul_lt_mul_of_pos_left h₁ hc
  | mulTwo => rcases hstep with ⟨rfl, rfl⟩; exact mul_lt_mul_of_pos_left h₁ (by norm_num)

/-- Elementary pedagogical base field containing only the general positive-scaling trail. -/
def elemIneqBase : Set IneqTrail := {.mulPos}

/-- Advanced pedagogical base field containing both general scaling and the `× 2` shortcut. -/
def advIneqBase : Set IneqTrail := {.mulPos, .mulTwo}

theorem elemIneqBase_def : elemIneqBase = {.mulPos} := by rfl
theorem advIneqBase_def : advIneqBase = {.mulPos, .mulTwo} := by rfl

@[simp]
theorem mem_elemIneqBase (t : IneqTrail) : t ∈ elemIneqBase ↔ t = .mulPos := by
  rw [elemIneqBase_def]; exact Set.mem_singleton_iff

@[simp]
theorem mem_advIneqBase (t : IneqTrail) : t ∈ advIneqBase ↔ t = .mulPos ∨ t = .mulTwo := by
  rw [advIneqBase_def]; exact Set.mem_insert_iff

/-- The elementary inequality base field is contained in the advanced base field. -/
theorem elemIneqBase_subset_advIneqBase : elemIneqBase ⊆ advIneqBase := by
  intro t ht; rw [mem_advIneqBase]; exact Or.inl ((mem_elemIneqBase t).mp ht)

/-- Route unit `a < b ⇒ 2a < 2b` justified by the general positive-scaling trail. -/
def ineqMulPosUnit (a b : ℝ) : RouteUnit (ℝ × ℝ) IneqTrail :=
  ⟨(a, b), (2 * a, 2 * b), some .mulPos⟩

/-- Route unit `a < b ⇒ 2a < 2b` justified by the specialized doubling shortcut trail. -/
def ineqMulTwoUnit (a b : ℝ) : RouteUnit (ℝ × ℝ) IneqTrail :=
  ⟨(a, b), (2 * a, 2 * b), some .mulTwo⟩

theorem ineqMulPosUnit_def (a b : ℝ) :
    ineqMulPosUnit a b = ⟨(a, b), (2 * a, 2 * b), some .mulPos⟩ := by rfl

theorem ineqMulTwoUnit_def (a b : ℝ) :
    ineqMulTwoUnit a b = ⟨(a, b), (2 * a, 2 * b), some .mulTwo⟩ := by rfl

/-- The positive-scaling route unit `a < b ⇒ 2a < 2b` is irreducible over `elemIneqBase`
(obtained by instantiating the parameterized scaling rule at `(a, b, 2)`). -/
theorem ineqMulPosUnit_isIrreducible_elem (a b : ℝ) :
    IsIrreducible ineqStep elemIneqBase (ineqMulPosUnit a b) := by
  have h := instantiation
    (A := fun u : ℝ × ℝ × ℝ ↦ (u.1, u.2.1))
    (B := fun u : ℝ × ℝ × ℝ ↦ (u.2.2 * u.1, u.2.2 * u.2.1))
    (P := fun _ : ℝ × ℝ × ℝ ↦ IneqTrail.mulPos)
    (H := fun u : ℝ × ℝ × ℝ ↦ 0 < u.2.2)
    (sound := IsIrreducible ineqStep elemIneqBase)
    (fun u hu ↦ by
      rw [isIrreducible_mk_some]
      exact ⟨(mem_elemIneqBase _).mpr rfl, u.2.2, hu, rfl, rfl⟩)
    (a := (a, b, 2)) (by norm_num)
  simpa [ineqMulPosUnit_def] using h

/-- By base-field extension monotonicity, `ineqMulPosUnit a b` is also
`advIneqBase`-irreducible. -/
theorem ineqMulPosUnit_isIrreducible_adv (a b : ℝ) :
    IsIrreducible ineqStep advIneqBase (ineqMulPosUnit a b) :=
  (ineqMulPosUnit_isIrreducible_elem a b).mono elemIneqBase_subset_advIneqBase

/-- The doubling shortcut route unit `a < b ⇒ 2a < 2b` is irreducible over `advIneqBase`. -/
theorem ineqMulTwoUnit_isIrreducible_adv (a b : ℝ) :
    IsIrreducible ineqStep advIneqBase (ineqMulTwoUnit a b) := by
  rw [ineqMulTwoUnit_def, isIrreducible_mk_some]
  exact ⟨(mem_advIneqBase _).mpr (Or.inr rfl), rfl, rfl⟩

/-- The doubling shortcut route unit is not irreducible over `elemIneqBase`. -/
theorem ineqMulTwoUnit_not_isIrreducible_elem (a b : ℝ) :
    ¬ IsIrreducible ineqStep elemIneqBase (ineqMulTwoUnit a b) := by
  rw [ineqMulTwoUnit_def, isIrreducible_mk_some]
  rintro ⟨hmem, _⟩; simp at hmem

end InequalityBaseField

/-! ### Groups of Order `p ^ 2` Are Solvable -/

section PrimeSquareSolvable

private def mulProdEquivMultiplicativeProd (A B : Type*) [Add A] [Add B] :
    Multiplicative A × Multiplicative B ≃* Multiplicative (A × B) where
  toFun x := Multiplicative.ofAdd (Multiplicative.toAdd x.1, Multiplicative.toAdd x.2)
  invFun y := (Multiplicative.ofAdd (Multiplicative.toAdd y).1,
    Multiplicative.ofAdd (Multiplicative.toAdd y).2)
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Every group of order `p ^ 2` (`p` prime) is isomorphic either to the cyclic group
`Multiplicative (ZMod (p ^ 2))` or to the elementary abelian group
`Multiplicative (ZMod p × ZMod p)`. -/
theorem group_mulEquiv_zmod_sq_or_prod {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p ^ 2) :
    Nonempty (G ≃* Multiplicative (ZMod (p ^ 2))) ∨
      Nonempty (G ≃* Multiplicative (ZMod p × ZMod p)) := by
  have hcl := PaperLib.Group.isMulCommutative_and_exists_mulEquiv_of_card_eq_prime_sq
    (Fact.out : p.Prime) hG
  rcases hcl.2 with hcyc | hprod
  · exact Or.inl hcyc
  · rcases hprod with ⟨e⟩
    exact Or.inr ⟨e.trans (mulProdEquivMultiplicativeProd (ZMod p) (ZMod p))⟩

/-- Both model groups `Multiplicative (ZMod (p ^ 2))` and `Multiplicative (ZMod p × ZMod p)` are
abelian and solvable. -/
theorem zmod_prime_sq_models_comm_and_isSolvable (p : ℕ) :
    ((∀ a b : Multiplicative (ZMod (p ^ 2)), a * b = b * a) ∧
      Group.IsSolvable (Multiplicative (ZMod (p ^ 2)))) ∧
    ((∀ a b : Multiplicative (ZMod p × ZMod p), a * b = b * a) ∧
      Group.IsSolvable (Multiplicative (ZMod p × ZMod p))) :=
  ⟨⟨fun a b ↦ mul_comm a b, Group.isSolvable_of_comm (fun a b ↦ mul_comm a b)⟩,
   ⟨fun a b ↦ mul_comm a b, Group.isSolvable_of_comm (fun a b ↦ mul_comm a b)⟩⟩

/-- Any group isomorphic to `Multiplicative (ZMod (p ^ 2))` or
`Multiplicative (ZMod p × ZMod p)` is abelian. -/
theorem comm_of_mulEquiv_zmod_sq_or_prod {G : Type*} [Group G] {p : ℕ}
    (h : Nonempty (G ≃* Multiplicative (ZMod (p ^ 2))) ∨
      Nonempty (G ≃* Multiplicative (ZMod p × ZMod p))) :
    ∀ a b : G, a * b = b * a := by
  rcases h with hcyc | hprod
  · rcases hcyc with ⟨e⟩; intro a b; exact e.injective (by simp [mul_comm])
  · rcases hprod with ⟨e⟩; intro a b; exact e.injective (by simp [mul_comm])

/-- Every group of order `p ^ 2` (`p` prime) is solvable. -/
theorem group_isSolvable_of_card_eq_prime_sq {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p ^ 2) : Group.IsSolvable G := by
  have hcomm : IsMulCommutative G := IsPGroup.isMulCommutative_of_card_eq_prime_sq hG
  exact Group.isSolvable_of_comm hcomm.is_comm.comm

/-- Waypoints in the proof that a group of order `p ^ 2` is solvable. -/
inductive PrimeSqWaypoint : Type
  | cardEqPrimeSq | isoModel | isAbelian | isSolvable
  deriving DecidableEq

/-- Mathematical proposition denoted by each `PrimeSqWaypoint` for a group `G` and prime `p`. -/
def PrimeSqWaypoint.holds (G : Type*) [Group G] (p : ℕ) : PrimeSqWaypoint → Prop
  | .cardEqPrimeSq => Nat.card G = p ^ 2
  | .isoModel =>
      Nonempty (G ≃* Multiplicative (ZMod (p ^ 2))) ∨
        Nonempty (G ≃* Multiplicative (ZMod p × ZMod p))
  | .isAbelian => ∀ a b : G, a * b = b * a
  | .isSolvable => Group.IsSolvable G

/-- The three atomic trails `P₁, P₂, P₃` in the prime-square solvability routeway. -/
inductive PrimeSqTrail : Type
  | p1Classify | p2IsoAbelian | p3AbelianSolvable
  deriving DecidableEq

/-- Single-step relation matching the three explicit trails `P₁, P₂, P₃`. -/
def primeSqStep : PrimeSqTrail → PrimeSqWaypoint → PrimeSqWaypoint → Prop
  | .p1Classify, .cardEqPrimeSq, .isoModel => True
  | .p2IsoAbelian, .isoModel, .isAbelian => True
  | .p3AbelianSolvable, .isAbelian, .isSolvable => True
  | _, _, _ => False

/-- Every `primeSqStep` transition corresponds to a valid mathematical implication on any
group `G` and prime `p`. -/
theorem primeSqStep_sound {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    {t : PrimeSqTrail} {w₁ w₂ : PrimeSqWaypoint} (hstep : primeSqStep t w₁ w₂) :
    w₁.holds G p → w₂.holds G p := by
  cases t <;> cases w₁ <;> cases w₂ <;> simp [primeSqStep] at hstep
  · exact group_mulEquiv_zmod_sq_or_prod
  · exact comm_of_mulEquiv_zmod_sq_or_prod
  · exact Group.isSolvable_of_comm

/-- Pedagogical base field containing all three trails `P₁, P₂, P₃`. -/
def primeSqBase : Set PrimeSqTrail := Set.univ

/-- Route graph for the prime-square solvability proof. -/
abbrev PrimeSqGraph := RouteGraph PrimeSqWaypoint primeSqStep primeSqBase

/-- Explicit 3-step `B`-irreducible directed path in `PrimeSqGraph`. -/
def primeSqIrreduciblePath :
    Quiver.Path (RouteGraph.equiv.symm PrimeSqWaypoint.cardEqPrimeSq : PrimeSqGraph)
      (RouteGraph.equiv.symm PrimeSqWaypoint.isSolvable) :=
  let v (w : PrimeSqWaypoint) : PrimeSqGraph := RouteGraph.equiv.symm w
  ((RouteGraph.homOfStep (a := v .cardEqPrimeSq) (b := v .isoModel) .p1Classify
      (Set.mem_univ _) trivial).toPath.cons
    (RouteGraph.homOfStep (b := v .isAbelian) .p2IsoAbelian (Set.mem_univ _) trivial)).cons
    (RouteGraph.homOfStep .p3AbelianSolvable (Set.mem_univ _) trivial)

/-- The 3-step routeway has length 3 and is `primeSqBase`-irreducible. -/
theorem primeSqIrreduciblePath_spec :
    primeSqIrreduciblePath.length = 3 ∧
      IsIrreducibleRouteway primeSqStep primeSqBase
        (RouteGraph.toRouteway primeSqIrreduciblePath) := by
  exact ⟨rfl, RouteGraph.isIrreducibleRouteway_toRouteway primeSqIrreduciblePath⟩

/-- The defective 1-step route unit omitting its trail (`|G| = p^2 ⇒ G is solvable`). -/
def primeSqDefectiveUnit : RouteUnit PrimeSqWaypoint PrimeSqTrail :=
  ⟨.cardEqPrimeSq, .isSolvable, none⟩

/-- The reducible (non-defective) 1-step route unit citing only `P₃` directly from `|G| = p^2`. -/
def primeSqReducibleUnit : RouteUnit PrimeSqWaypoint PrimeSqTrail :=
  ⟨.cardEqPrimeSq, .isSolvable, some .p3AbelianSolvable⟩

/-- The omitted-trail unit is defective and hence not `primeSqBase`-irreducible. -/
theorem primeSqDefectiveUnit_spec :
    primeSqDefectiveUnit.isDefective ∧
      ¬ IsIrreducible primeSqStep primeSqBase primeSqDefectiveUnit := by
  exact ⟨rfl, not_isIrreducible_mk_none primeSqStep primeSqBase
    PrimeSqWaypoint.cardEqPrimeSq PrimeSqWaypoint.isSolvable⟩

/-- The compressed 1-step unit citing `P₃` is non-defective yet fails to be
`primeSqBase`-irreducible because `P₃` requires the intermediate waypoint `isAbelian`. -/
theorem primeSqReducibleUnit_spec :
    ¬ primeSqReducibleUnit.isDefective ∧
      ¬ IsIrreducible primeSqStep primeSqBase primeSqReducibleUnit := by
  refine ⟨RouteUnit.not_isDefective_some PrimeSqWaypoint.cardEqPrimeSq
    PrimeSqWaypoint.isSolvable PrimeSqTrail.p3AbelianSolvable, ?_⟩
  rw [primeSqReducibleUnit, isIrreducible_mk_some]
  rintro ⟨_, hstep⟩; exact hstep

end PrimeSquareSolvable

/-! ### Finite Integral Domains Are Fields -/

section FiniteIntegralDomainField

/-- Every nonzero element of a finite integral domain admits a two-sided multiplicative inverse,
proved by injectivity and surjectivity of left multiplication `x ↦ a * x`. -/
theorem finite_integral_domain_has_inv {R : Type*} [CommRing R] [IsDomain R] [Finite R] :
    ∀ a : R, a ≠ 0 → ∃ b : R, a * b = 1 ∧ b * a = 1 := by
  intro a ha
  let m : R → R := fun x ↦ a * x
  have hinj : Function.Injective m := fun _ _ hxy ↦ mul_left_cancel₀ ha hxy
  have hsurj : Function.Surjective m := Finite.injective_iff_surjective.mp hinj
  obtain ⟨b, hb⟩ := hsurj 1
  exact ⟨b, hb, by rw [mul_comm]; exact hb⟩

/-- Every finite integral domain satisfies `IsField`. -/
theorem finite_integral_domain_isField (R : Type*) [CommRing R] [IsDomain R] [Finite R] :
    IsField R where
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel ha := by
    obtain ⟨b, hb, _⟩ := finite_integral_domain_has_inv _ ha; exact ⟨b, hb⟩

/-- Field structure constructed on any finite integral domain via
`finite_integral_domain_has_inv`. -/
@[instance_reducible]
noncomputable def finiteIntegralDomainField (R : Type*) [CommRing R] [IsDomain R] [Finite R] :
    Field R :=
  (finite_integral_domain_isField R).toField

theorem finiteIntegralDomainField_def (R : Type*) [CommRing R] [IsDomain R] [Finite R] :
    finiteIntegralDomainField R = (finite_integral_domain_isField R).toField := by rfl

/-- Waypoints in the finite integral domain to field routeway for a fixed `a ≠ 0`. -/
inductive DomainFieldWaypoint : Type
  | nonzeroElem | leftCancel | mulMapCancel | mulMapInj | mulMapSurj
  | existsPreimageOne | existsTwoSidedInv
  deriving DecidableEq

/-- Mathematical proposition represented by each `DomainFieldWaypoint`. -/
def DomainFieldWaypoint.holds {R : Type*} [CommRing R] (a : R) : DomainFieldWaypoint → Prop
  | .nonzeroElem => a ≠ 0
  | .leftCancel => ∀ x y : R, a * x = a * y → x = y
  | .mulMapCancel => ∀ x y : R, (fun z ↦ a * z) x = (fun z ↦ a * z) y → x = y
  | .mulMapInj => Function.Injective (fun z : R ↦ a * z)
  | .mulMapSurj => Function.Surjective (fun z : R ↦ a * z)
  | .existsPreimageOne => ∃ b : R, (fun z ↦ a * z) b = 1
  | .existsTwoSidedInv => ∃ b : R, a * b = 1 ∧ b * a = 1

/-- Atomic trails used in the boxed routeway for finite integral domains. -/
inductive DomainFieldTrail : Type
  | p1NoZeroDivisors | defMulMap | defInjective
  | p2FiniteInjIffSurj | p3SurjAtOne | defMulMapComm
  deriving DecidableEq

/-- Single-step transition relation for the finite-integral-domain proof (including both
directions of two-way equivalence steps). -/
def domainFieldStep : DomainFieldTrail → DomainFieldWaypoint → DomainFieldWaypoint → Prop
  | .p1NoZeroDivisors, .nonzeroElem, .leftCancel => True
  | .defMulMap, .leftCancel, .mulMapCancel => True
  | .defMulMap, .mulMapCancel, .leftCancel => True
  | .defInjective, .mulMapCancel, .mulMapInj => True
  | .defInjective, .mulMapInj, .mulMapCancel => True
  | .p2FiniteInjIffSurj, .mulMapInj, .mulMapSurj => True
  | .p2FiniteInjIffSurj, .mulMapSurj, .mulMapInj => True
  | .p3SurjAtOne, .mulMapSurj, .existsPreimageOne => True
  | .defMulMapComm, .existsPreimageOne, .existsTwoSidedInv => True
  | .defMulMapComm, .existsTwoSidedInv, .existsPreimageOne => True
  | _, _, _ => False

/-- Every `domainFieldStep` transition is mathematically sound in any finite integral domain. -/
theorem domainFieldStep_sound {R : Type*} [CommRing R] [IsDomain R] [Finite R] {a : R}
    {t : DomainFieldTrail} {w₁ w₂ : DomainFieldWaypoint} (hstep : domainFieldStep t w₁ w₂) :
    w₁.holds a → w₂.holds a := by
  cases t <;> cases w₁ <;> cases w₂ <;> simp [domainFieldStep] at hstep
  · intro ha x y hxy; exact mul_left_cancel₀ ha hxy
  · exact id
  · exact id
  · exact id
  · exact id
  · exact Finite.injective_iff_surjective.mp
  · exact Finite.injective_iff_surjective.mpr
  · exact fun hsurj ↦ hsurj 1
  · rintro ⟨b, hb⟩; exact ⟨b, hb, by rw [mul_comm]; exact hb⟩
  · rintro ⟨b, hb, _⟩; exact ⟨b, hb⟩

/-- Pedagogical base field containing the trails of the finite-integral-domain routeway. -/
def domainFieldBase : Set DomainFieldTrail := Set.univ

/-- Route graph for the finite-integral-domain routeway. -/
abbrev DomainFieldGraph := RouteGraph DomainFieldWaypoint domainFieldStep domainFieldBase

/-- Two-way route unit `m_a is injective ⇔ m_a is surjective` justified by `P₂`. -/
def domainFieldInjSurjTwoWay : TwoWayRouteUnit DomainFieldWaypoint DomainFieldTrail :=
  ⟨.mulMapInj, .mulMapSurj, .p2FiniteInjIffSurj⟩

/-- Explicit 6-step `B`-irreducible directed path in `DomainFieldGraph` matching the boxed proof
that every nonzero element of a finite integral domain has a two-sided inverse. -/
def domainFieldIrreduciblePath :
    Quiver.Path (RouteGraph.equiv.symm DomainFieldWaypoint.nonzeroElem : DomainFieldGraph)
      (RouteGraph.equiv.symm DomainFieldWaypoint.existsTwoSidedInv) :=
  let v (w : DomainFieldWaypoint) : DomainFieldGraph := RouteGraph.equiv.symm w
  (((((RouteGraph.homOfStep (a := v .nonzeroElem) (b := v .leftCancel) .p1NoZeroDivisors
      (Set.mem_univ _) trivial).toPath.cons
    (RouteGraph.homOfStep (b := v .mulMapCancel) .defMulMap (Set.mem_univ _) trivial)).cons
    (RouteGraph.homOfStep (b := v .mulMapInj) .defInjective (Set.mem_univ _) trivial)).cons
    (RouteGraph.homOfTwoWayForward domainFieldInjSurjTwoWay (Set.mem_univ _) trivial)).cons
    (RouteGraph.homOfStep (b := v .existsPreimageOne) .p3SurjAtOne (Set.mem_univ _) trivial)).cons
    (RouteGraph.homOfStep .defMulMapComm (Set.mem_univ _) trivial)

/-- The finite-integral-domain routeway has length 6 and is `domainFieldBase`-irreducible. -/
theorem domainFieldIrreduciblePath_spec :
    domainFieldIrreduciblePath.length = 6 ∧
      IsIrreducibleRouteway domainFieldStep domainFieldBase
        (RouteGraph.toRouteway domainFieldIrreduciblePath) := by
  exact ⟨rfl, RouteGraph.isIrreducibleRouteway_toRouteway domainFieldIrreduciblePath⟩

end FiniteIntegralDomainField

/-! ### Roadmaps and Teaching Atlases -/

section CommuteRoadmapAndAtlas

/-- Locations (waypoints) in the Home-to-School roadmap comparing the longer `P`-route with the
anchored `Q`-route through Father's Office and the Campus Gate. -/
inductive CommuteWaypoint : Type
  | home | midB | midC | midD | midE | fathersOffice | campusGate | school
  deriving DecidableEq

/-- Directed trail labels in the Home-to-School roadmap (`P`-route and anchored `Q`-route). -/
inductive CommuteTrail : Type
  | p1 | p2 | p4 | p5 | p6 | q1 | q2 | q3
  deriving DecidableEq

/-- Single-step relation for the Home-to-School route graph. -/
def commuteStep : CommuteTrail → CommuteWaypoint → CommuteWaypoint → Prop
  | .p1, .home, .midB => True
  | .p2, .midB, .midC => True
  | .p4, .midC, .midD => True
  | .p5, .midD, .midE => True
  | .p6, .midE, .school => True
  | .p6, .school, .midE => True
  | .q1, .home, .fathersOffice => True
  | .q2, .fathersOffice, .campusGate => True
  | .q3, .campusGate, .school => True
  | _, _, _ => False

/-- Base field containing all trails in the Home-to-School route graph. -/
def commuteBase : Set CommuteTrail := Set.univ

/-- Route graph for the Home-to-School roadmap. -/
abbrev CommuteGraph := RouteGraph CommuteWaypoint commuteStep commuteBase

/-- The longer 5-step `P`-routeway from Home to School. -/
def commutePPath :
    Quiver.Path (RouteGraph.equiv.symm CommuteWaypoint.home : CommuteGraph)
      (RouteGraph.equiv.symm CommuteWaypoint.school) :=
  let v (w : CommuteWaypoint) : CommuteGraph := RouteGraph.equiv.symm w
  ((((RouteGraph.homOfStep (a := v .home) (b := v .midB) .p1 (Set.mem_univ _) trivial).toPath.cons
    (RouteGraph.homOfStep (b := v .midC) .p2 (Set.mem_univ _) trivial)).cons
    (RouteGraph.homOfStep (b := v .midD) .p4 (Set.mem_univ _) trivial)).cons
    (RouteGraph.homOfStep (b := v .midE) .p5 (Set.mem_univ _) trivial)).cons
    (RouteGraph.homOfStep .p6 (Set.mem_univ _) trivial)

/-- Anchored edge `Q₁: Home → Father's Office`. -/
def commuteEdgeQ1 : (RouteGraph.equiv.symm CommuteWaypoint.home : CommuteGraph) ⟶
    RouteGraph.equiv.symm CommuteWaypoint.fathersOffice :=
  RouteGraph.homOfStep .q1 (Set.mem_univ _) trivial

/-- Anchored edge `Q₂: Father's Office → Campus Gate`. -/
def commuteEdgeQ2 : (RouteGraph.equiv.symm CommuteWaypoint.fathersOffice : CommuteGraph) ⟶
    RouteGraph.equiv.symm CommuteWaypoint.campusGate :=
  RouteGraph.homOfStep .q2 (Set.mem_univ _) trivial

/-- Anchored edge `Q₃: Campus Gate → School`. -/
def commuteEdgeQ3 : (RouteGraph.equiv.symm CommuteWaypoint.campusGate : CommuteGraph) ⟶
    RouteGraph.equiv.symm CommuteWaypoint.school :=
  RouteGraph.homOfStep .q3 (Set.mem_univ _) trivial

/-- The shorter 3-step anchored `Q`-routeway Home → Father's Office → Campus Gate → School. -/
def commuteQPath :
    Quiver.Path (RouteGraph.equiv.symm CommuteWaypoint.home : CommuteGraph)
      (RouteGraph.equiv.symm CommuteWaypoint.school) :=
  ((commuteEdgeQ1.toPath).cons commuteEdgeQ2).cons commuteEdgeQ3

/-- The anchored `Q`-routeway has length 3, strictly shorter than the length-5 `P`-routeway. -/
theorem commuteQPath_length_lt_commutePPath_length :
    commuteQPath.length = 3 ∧ commutePPath.length = 5 ∧
      commuteQPath.length < commutePPath.length := by
  exact ⟨rfl, rfl, by decide⟩

/-- The Home-to-School `Roadmap` containing both the `P`-route and the anchored `Q`-route. -/
def commuteRoadmap : Roadmap CommuteWaypoint commuteStep commuteBase where
  start := RouteGraph.equiv.symm CommuteWaypoint.home
  dest := RouteGraph.equiv.symm CommuteWaypoint.school
  routes := {commutePPath, commuteQPath}

/-- Every anchored edge `Q₁, Q₂, Q₃` belongs to the wide subquiver induced by `commuteRoadmap`. -/
theorem commuteQEdges_mem_toWideSubquiver :
    commuteEdgeQ1 ∈ commuteRoadmap.toWideSubquiver _ _ ∧
      commuteEdgeQ2 ∈ commuteRoadmap.toWideSubquiver _ _ ∧
      commuteEdgeQ3 ∈ commuteRoadmap.toWideSubquiver _ _ :=
  ⟨⟨commuteQPath, .nil, (commuteEdgeQ2.toPath).cons commuteEdgeQ3,
      Set.mem_insert_of_mem _ rfl, rfl⟩,
   ⟨commuteQPath, commuteEdgeQ1.toPath, commuteEdgeQ3.toPath,
      Set.mem_insert_of_mem _ rfl, rfl⟩,
   ⟨commuteQPath, (commuteEdgeQ1.toPath).cons commuteEdgeQ2, .nil,
      Set.mem_insert_of_mem _ rfl, rfl⟩⟩

/-- Every waypoint in `CommuteWaypoint` is visited by at least one routeway in
`commuteRoadmap`. -/
theorem commuteRoadmap_waypoints_eq_univ : commuteRoadmap.waypoints = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  rw [← RouteGraph.equiv.symm_apply_apply x]
  cases RouteGraph.equiv x with
  | home | midB | midC | midD | midE =>
    exact Roadmap.mem_waypoints_of_mem_routes (R := commuteRoadmap) (γ := commutePPath)
      (Set.mem_insert _ _)
      (by simp [commutePPath, Quiver.Hom.toPath, Quiver.Path.vertices, Quiver.Path.end,
        commuteRoadmap])
  | fathersOffice | campusGate | school =>
    exact Roadmap.mem_waypoints_of_mem_routes (R := commuteRoadmap) (γ := commuteQPath)
      (Set.mem_insert_of_mem _ rfl)
      (by simp [commuteQPath, Quiver.Hom.toPath, Quiver.Path.vertices, Quiver.Path.end,
        commuteRoadmap])

/-- A concrete `TeachingAtlas` built from `commuteRoadmap` covering all locations. -/
def commuteTeachingAtlas :
    TeachingAtlas CommuteWaypoint commuteStep commuteBase Set.univ Unit where
  roadmaps _ := commuteRoadmap
  covers x _ := ⟨(), commuteRoadmap_waypoints_eq_univ ▸ Set.mem_univ x⟩

end CommuteRoadmapAndAtlas

/-! ### First Return Time of Symmetric Simple Random Walk and Ballot Theorem -/

section SymmetricRandomWalkReturn

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped unitInterval

/-- Parameter `1 / 2` in `unitInterval` defining the symmetric simple random walk. -/
noncomputable def symmHalf : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

@[simp]
theorem symmHalf_coe : (symmHalf : ℝ) = 1 / 2 := by rfl

private lemma symm_step_weight_eq (n : ℕ) (ε : Fin n → Bool) :
    (symmHalf : ℝ) ^ #{j : Fin n | ε j = true} *
      (1 - (symmHalf : ℝ)) ^ (n - #{j : Fin n | ε j = true}) = (1 / 2 : ℝ) ^ n := by
  have hle : #{j : Fin n | ε j = true} ≤ n := by
    simpa using card_filter_le (univ : Finset (Fin n)) (fun j : Fin n ↦ ε j = true)
  rw [symmHalf_coe, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hle]

/-- Generalized path-counting formula for the symmetric simple random walk: the probability of any
prefix-determined event on `(S₀, …, Sₙ)` equals the count of valid `n`-step binary trajectories
times `(1 / 2) ^ n`. -/
theorem symmWalk_prefix_event_real (a : ℤ) (n : ℕ) (Q : (Fin (n + 1) → ℤ) → Prop)
    [DecidablePred Q] :
    (markovChainLaw (Measure.dirac a) (integerWalk symmHalf)).real
        {ω | Q (fun i : Fin (n + 1) ↦ ω i.1)} =
      (#(univ.filter fun ε : Fin n → Bool ↦
        Q (fun i : Fin (n + 1) ↦ binaryWalkPos a ε i.1)) : ℝ) * (1 / 2 : ℝ) ^ n := by
  rw [Measure.real_def, markovChainLaw_integerWalk_prefix_event symmHalf a n Q]
  set S := univ.filter fun ε : Fin n → Bool ↦ Q (fun i : Fin (n + 1) ↦ binaryWalkPos a ε i.1)
  have hsum : ∑ ε ∈ S, ENNReal.ofReal ((symmHalf : ℝ) ^ #{j : Fin n | ε j = true} *
        (1 - (symmHalf : ℝ)) ^ (n - #{j : Fin n | ε j = true})) =
      ENNReal.ofReal ((S.card : ℝ) * (1 / 2 : ℝ) ^ n) := by
    calc _ = ∑ _ε ∈ S, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
          sum_congr rfl fun ε _ ↦ by rw [symm_step_weight_eq]
      _ = (S.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
          rw [sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((S.card : ℝ) * (1 / 2 : ℝ) ^ n) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hsum, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (by positivity))]

private lemma card_fin_bool_true_eq (n r : ℕ) :
    #(univ.filter fun ε : Fin n → Bool ↦ #{j : Fin n | ε j = true} = r) = n.choose r := by
  have hbij : #(univ.filter fun ε : Fin n → Bool ↦ #{j : Fin n | ε j = true} = r) =
      #(powersetCard r (univ : Finset (Fin n))) := by
    refine card_bij (fun ε _ ↦ univ.filter fun j : Fin n ↦ ε j = true)
      (fun _ hε ↦ mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hε).2⟩) ?_
      (fun s hs ↦ ⟨fun j ↦ decide (j ∈ s), by simp [(mem_powersetCard.mp hs).2], by ext j; simp⟩)
    intro ε₁ _ ε₂ _ h; ext j
    have hj := Finset.ext_iff.mp h j; simp only [mem_filter, mem_univ, true_and] at hj
    cases h1 : ε₁ j <;> cases h2 : ε₂ j <;> simp_all
  rw [hbij, card_powersetCard, card_fin]

/-- Unrestricted binomial path-counting formula: the number of `n`-step `±1` trajectories from `a`
to `b` is `n.choose ((n + b - a) / 2)` when `n + b - a` is a nonnegative even integer, and `0`
otherwise. -/
theorem card_binaryWalkPos_eq (a b : ℤ) (n : ℕ) :
    #(univ.filter fun ε : Fin n → Bool ↦ binaryWalkPos a ε n = b) =
      if Even ((n : ℤ) + b - a) ∧ 0 ≤ (n : ℤ) + b - a then
        n.choose (((n : ℤ) + b - a).toNat / 2)
      else 0 := by
  split_ifs with h
  · rcases h with ⟨⟨k, hk⟩, hnonneg⟩
    have heq : (univ.filter fun ε : Fin n → Bool ↦ binaryWalkPos a ε n = b) =
        univ.filter fun ε : Fin n → Bool ↦ #{j : Fin n | ε j = true} = k.toNat := by
      ext ε; simp only [mem_filter, mem_univ, true_and, binaryWalkPos_end]; omega
    rw [heq, show ((n : ℤ) + b - a).toNat / 2 = k.toNat by omega, card_fin_bool_true_eq]
  · have hempty : (univ.filter fun ε : Fin n → Bool ↦ binaryWalkPos a ε n = b) = ∅ := by
      ext ε
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, binaryWalkPos_end]
      intro hpos; exact h ⟨⟨#{j : Fin n | ε j = true}, by omega⟩, by omega⟩
    rw [hempty, card_empty]

/-- Unrestricted endpoint probability for the symmetric simple random walk:
`P_a(S_n = b)` equals the number of `n`-step paths from `a` to `b` times `(1 / 2) ^ n`. -/
theorem symmWalk_end_prob_real (a b : ℤ) (n : ℕ) :
    (markovChainLaw (Measure.dirac a) (integerWalk symmHalf)).real {ω | ω n = b} =
      (#(univ.filter fun ε : Fin n → Bool ↦ binaryWalkPos a ε n = b) : ℝ) *
        (1 / 2 : ℝ) ^ n := by
  simpa [Fin.val_last] using
    symmWalk_prefix_event_real a n (fun w : Fin (n + 1) → ℤ ↦ w (Fin.last n) = b)

/-- Explicit binomial form of the unrestricted endpoint probability `P_a(S_n = b)`. -/
theorem symmWalk_end_prob_binomial (a b : ℤ) (n : ℕ) :
    (markovChainLaw (Measure.dirac a) (integerWalk symmHalf)).real {ω | ω n = b} =
      ((if Even ((n : ℤ) + b - a) ∧ 0 ≤ (n : ℤ) + b - a then
          n.choose (((n : ℤ) + b - a).toNat / 2)
        else 0 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n := by
  rw [symmWalk_end_prob_real, card_binaryWalkPos_eq]

/-- Ballot count connection: for `0 < q`, `u + d = p`, and `u = d + q` (which automatically
entails `1 ≤ p`), the number of strictly positive ballot paths of length `p` with `u` up-steps
and `d` down-steps equals `(q / p) * p.choose u`. -/
theorem card_strictBallotWords_eq_div_mul_choose {p q u d : ℕ}
    (hq : 0 < q) (hud : u + d = p) (huq : u = d + q) :
    ((strictBallotWords u d).card : ℝ) = ((q : ℝ) / (p : ℝ)) * (p.choose u : ℝ) := by
  have hballot := card_strictBallotWords_cast (by omega : d < u)
  have hsub : (u : ℝ) - (d : ℝ) = (q : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) huq; push_cast at h; linarith
  have hadd : (u : ℝ) + (d : ℝ) = (p : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hud; push_cast at h; linarith
  rw [hballot, hsub, hadd, hud]

private lemma hittingAfter_one_eq_nat_iff {z : ℤ} {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → ℤ) :
    hittingAfter (fun k w ↦ w k) {z} 1 ω = (n : WithTop ℕ) ↔
      ω n = z ∧ ∀ k : ℕ, 1 ≤ k → k < n → ω k ≠ z := by
  constructor
  · intro hτ
    have hmem : ω n = z := by
      have hm := hittingAfter_mem_set_of_ne_top (u := fun k (w : ℕ → ℤ) ↦ w k)
        (s := {z}) (n := 1) (ω := ω) (by simp [hτ])
      rw [hτ] at hm; exact hm
    exact ⟨hmem, fun k hk1 hkn hkz ↦
      notMem_of_lt_hittingAfter (by rw [hτ]; exact WithTop.coe_lt_coe.mpr hkn) hk1 hkz⟩
  · rintro ⟨hnz, havoid⟩
    have hle := hittingAfter_le_of_mem (u := fun k (w : ℕ → ℤ) ↦ w k) (s := {z}) hn hnz
    refine le_antisymm hle ?_
    cases hτ : hittingAfter (fun k w ↦ w k) {z} 1 ω with
    | top => simp
    | coe k =>
      have hk1 : 1 ≤ k := WithTop.coe_le_coe.mp (hτ ▸ le_hittingAfter ω)
      rcases eq_or_lt_of_le (WithTop.coe_le_coe.mp (hτ ▸ hle)) with rfl | hlt
      · exact le_rfl
      · have hkz : ω k = z := by
          have hm := hittingAfter_mem_set_of_ne_top (u := fun k (w : ℕ → ℤ) ↦ w k)
            (s := {z}) (n := 1) (ω := ω) (by simp [hτ])
          rw [hτ] at hm; exact hm
        exact absurd hkz (havoid k hk1 hlt)

private lemma binaryWalkPos_prefix_congr {r n : ℕ} (hrn : r ≤ n) (x : ℤ)
    (ε : Fin n → Bool) (η : Fin r → Bool)
    (hagree : ∀ j : Fin r, ε ⟨j.1, lt_of_lt_of_le j.2 hrn⟩ = η j)
    {k : ℕ} (hkr : k ≤ r) :
    binaryWalkPos x ε k = binaryWalkPos x η k := by
  simp only [binaryWalkPos_def]; congr 1
  refine sum_bij (fun j hj ↦ ⟨j.1, lt_of_lt_of_le (mem_filter.mp hj).2 hkr⟩)
    (fun _ hj ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
    (fun j hj ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hrn⟩,
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, rfl⟩)
    (fun j hj ↦ congrArg binaryStep (hagree ⟨j.1, lt_of_lt_of_le (mem_filter.mp hj).2 hkr⟩))

private lemma symmWalk_avoid_zero_prefix_real {n : ℕ} (b : ℤ) (m : ℕ) (hmn : m ≤ n + 1) :
    (markovChainLaw (Measure.dirac 0) (integerWalk symmHalf)).real
        {ω | ω n = b ∧ ∀ k : ℕ, 1 ≤ k → k < m → ω k ≠ 0} =
      (#(univ.filter fun ε : Fin n → Bool ↦
        binaryWalkPos 0 ε n = b ∧ ∀ k : ℕ, 1 ≤ k → k < m → binaryWalkPos 0 ε k ≠ 0) : ℝ) *
        (1 / 2 : ℝ) ^ n := by
  classical
  have hset : {ω : ℕ → ℤ | ω n = b ∧ ∀ k : ℕ, 1 ≤ k → k < m → ω k ≠ 0} =
      {ω | ω (Fin.last n).1 = b ∧ ∀ i : Fin (n + 1), 1 ≤ i.1 → i.1 < m → ω i.1 ≠ 0} := by
    ext ω; simp only [Set.mem_ofPred_eq, Fin.val_last]
    exact and_congr Iff.rfl ⟨fun h i hi1 him ↦ h i.1 hi1 him,
      fun h k hk1 hkm ↦ h ⟨k, by omega⟩ hk1 hkm⟩
  rw [hset, symmWalk_prefix_event_real 0 n
    (fun w ↦ w (Fin.last n) = b ∧ ∀ i : Fin (n + 1), 1 ≤ i.1 → i.1 < m → w i ≠ 0)]
  refine congrArg (fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ n) (congrArg Finset.card ?_)
  ext ε; simp only [mem_filter, mem_univ, true_and, Fin.val_last]
  exact and_congr Iff.rfl ⟨fun h k hk1 hkm ↦ h ⟨k, by omega⟩ hk1 hkm,
    fun h i hi1 him ↦ h i.1 hi1 him⟩

private lemma card_firstReturn_eq_two_mul_pos {m : ℕ} (hm : 1 ≤ m) :
    #(univ.filter fun ε : Fin (2 * m) → Bool ↦
      binaryWalkPos 0 ε (2 * m) = 0 ∧
        ∀ k : ℕ, 1 ≤ k → k < 2 * m → binaryWalkPos 0 ε k ≠ 0) =
    2 * #(univ.filter fun η : Fin (2 * m - 1) → Bool ↦
      binaryWalkPos 0 η (2 * m - 1) = 1 ∧
        ∀ k : ℕ, 1 ≤ k → k < 2 * m → binaryWalkPos 0 η k ≠ 0) := by
  classical
  let r := 2 * m - 1
  have hr : r + 1 = 2 * m := by omega
  have hr_lt : r < 2 * m := by omega
  have hr_le : r ≤ 2 * m := hr_lt.le
  let A : Finset (Fin (2 * m) → Bool) := univ.filter fun ε ↦
    binaryWalkPos 0 ε (2 * m) = 0 ∧ ∀ k : ℕ, 1 ≤ k → k < 2 * m → binaryWalkPos 0 ε k ≠ 0
  let Apos : Finset (Fin (2 * m) → Bool) := A.filter fun ε ↦ binaryWalkPos 0 ε r = 1
  let Aneg : Finset (Fin (2 * m) → Bool) := A.filter fun ε ↦ binaryWalkPos 0 ε r = -1
  let C : Finset (Fin r → Bool) := univ.filter fun η ↦
    binaryWalkPos 0 η r = 1 ∧ ∀ k : ℕ, 1 ≤ k → k < 2 * m → binaryWalkPos 0 η k ≠ 0
  have hstep_last (ε : Fin (2 * m) → Bool) :
      binaryWalkPos 0 ε (2 * m) = binaryWalkPos 0 ε r + binaryStep (ε ⟨r, hr_lt⟩) :=
    (congrArg (binaryWalkPos 0 ε) hr.symm).trans (binaryWalkPos_succ_of_lt 0 ε hr_lt)
  have hpart : A = Apos ∪ Aneg := by
    ext ε; simp only [Apos, Aneg, mem_union, mem_filter]
    refine ⟨fun hε ↦ ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
    have h0 : binaryWalkPos 0 ε (2 * m) = 0 := (mem_filter.mp hε).2.1
    have hs := hstep_last ε
    cases hb : ε ⟨r, hr_lt⟩
    · left; exact ⟨hε, by simp [hb, binaryStep_false] at hs; omega⟩
    · right; exact ⟨hε, by simp [hb, binaryStep_true] at hs; omega⟩
  have hdisj : Disjoint Apos Aneg := disjoint_left.mpr fun _ h1 h2 ↦ by
    have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2; omega
  have hflip (ε : Fin (2 * m) → Bool) (s : ℤ) (hA : ε ∈ A) (hv : binaryWalkPos 0 ε r = s) :
      (fun j ↦ !ε j) ∈ A ∧ binaryWalkPos 0 (fun j ↦ !ε j) r = -s := by
    rcases (mem_filter.mp hA).2 with ⟨hend, havoid⟩
    refine ⟨mem_filter.mpr ⟨mem_univ _, by simpa [hend] using binaryWalkPos_neg 0 ε (2 * m),
      fun k hk1 hkm ↦ ?_⟩, by simpa [hv] using binaryWalkPos_neg 0 ε r⟩
    have h := binaryWalkPos_neg 0 ε k; simp only [neg_zero] at h
    rw [h, neg_ne_zero]; exact havoid k hk1 hkm
  have hsymm : Apos.card = Aneg.card := by
    refine card_bij (fun ε _ j ↦ !ε j)
      (fun ε hε ↦ mem_filter.mpr (hflip ε 1 (mem_filter.mp hε).1 (mem_filter.mp hε).2))
      (fun _ _ _ _ heq ↦ funext fun j ↦ by simpa using congrFun heq j)
      (fun ε hε ↦ ⟨fun j ↦ !ε j, ?_, funext fun j ↦ by simp⟩)
    have hf := hflip ε (-1) (mem_filter.mp hε).1 (mem_filter.mp hε).2
    exact mem_filter.mpr ⟨hf.1, by simpa using hf.2⟩
  have hpos_eq : Apos.card = C.card := by
    refine card_bij (fun ε _ (j : Fin r) ↦ ε ⟨j.1, lt_of_lt_of_le j.2 hr_le⟩) ?_ ?_ ?_
    · intro ε hε; rcases mem_filter.mp hε with ⟨hA, hpos⟩
      refine mem_filter.mpr ⟨mem_univ _,
        by rw [← binaryWalkPos_prefix_congr hr_le 0 ε _ (fun _ ↦ rfl) le_rfl]; exact hpos,
        fun k hk1 hkm ↦ ?_⟩
      rw [← binaryWalkPos_prefix_congr hr_le 0 ε _ (fun _ ↦ rfl) (by omega)]
      exact (mem_filter.mp hA).2.2 k hk1 hkm
    · intro ε₁ hε₁ ε₂ hε₂ heq
      have hlast (ε : Fin (2 * m) → Bool) (hε : ε ∈ Apos) : ε ⟨r, hr_lt⟩ = false := by
        have h0 := (mem_filter.mp (mem_filter.mp hε).1).2.1
        have h1 := (mem_filter.mp hε).2; have hs := hstep_last ε
        cases hb : ε ⟨r, hr_lt⟩
        · rfl
        · simp [hb, binaryStep_true, h0, h1] at hs
      ext j
      by_cases hj : j.1 < r
      · exact congrFun heq ⟨j.1, hj⟩
      · have hjr : j = ⟨r, hr_lt⟩ := Fin.ext (by dsimp only [r] at hj ⊢; have := j.2; omega)
        rw [hjr, hlast ε₁ hε₁, hlast ε₂ hε₂]
    · intro η hη; rcases (mem_filter.mp hη).2 with ⟨hη1, hηavoid⟩
      let ε : Fin (2 * m) → Bool := fun j ↦ if h : j.1 < r then η ⟨j.1, h⟩ else false
      have hagree : ∀ j : Fin r, ε ⟨j.1, lt_of_lt_of_le j.2 hr_le⟩ = η j := fun j ↦ by
        simp [ε, j.2]
      have hεr : binaryWalkPos 0 ε r = 1 := by
        rw [binaryWalkPos_prefix_congr hr_le 0 ε η hagree le_rfl]; exact hη1
      have hεend : binaryWalkPos 0 ε (2 * m) = 0 := by
        rw [hstep_last ε, hεr, show ε ⟨r, hr_lt⟩ = false by simp [ε], binaryStep_false]; norm_num
      refine ⟨ε, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hεend, fun k hk1 hkm ↦ ?_⟩, hεr⟩,
        funext fun j ↦ by simp [ε, j.2]⟩
      rw [binaryWalkPos_prefix_congr hr_le 0 ε η hagree (by omega)]; exact hηavoid k hk1 hkm
  change A.card = 2 * C.card
  rw [hpart, card_union_of_disjoint hdisj, ← hsymm, hpos_eq]; omega

/-- First-return symmetry hint for the symmetric simple random walk: for `m ≥ 1`,
`P(T = 2m) = P(S_{2m - 1} = 1 ∧ ∀ 1 ≤ k < 2m, S_k ≠ 0)`. -/
theorem symmWalk_firstReturn_hint {m : ℕ} (hm : 1 ≤ m) :
    (markovChainLaw (Measure.dirac 0) (integerWalk symmHalf)).real
        {ω | hittingAfter (fun k w ↦ w k) {0} 1 ω = ((2 * m : ℕ) : WithTop ℕ)} =
      (markovChainLaw (Measure.dirac 0) (integerWalk symmHalf)).real
        {ω | ω (2 * m - 1) = 1 ∧ ∀ k : ℕ, 1 ≤ k → k < 2 * m → ω k ≠ 0} := by
  have hlhs_set :
      {ω : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {0} 1 ω = ((2 * m : ℕ) : WithTop ℕ)} =
        {ω | ω (2 * m) = 0 ∧ ∀ k : ℕ, 1 ≤ k → k < 2 * m → ω k ≠ 0} :=
    Set.ext fun ω ↦ hittingAfter_one_eq_nat_iff (by omega : 1 ≤ 2 * m) ω
  rw [hlhs_set, symmWalk_avoid_zero_prefix_real 0 (2 * m) (by omega),
    symmWalk_avoid_zero_prefix_real 1 (2 * m) (by omega), card_firstReturn_eq_two_mul_pos hm]
  have hpow : (1 / 2 : ℝ) ^ (2 * m) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * m - 1) := by
    conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ']
  push_cast; rw [hpow]; ring

private lemma card_pos_avoid_zero_eq_strictBallotWords {m : ℕ} (hm : 1 ≤ m) :
    #(univ.filter fun η : Fin (2 * m - 1) → Bool ↦
      binaryWalkPos 0 η (2 * m - 1) = 1 ∧
        ∀ k : ℕ, 1 ≤ k → k < 2 * m → binaryWalkPos 0 η k ≠ 0) =
    (strictBallotWords m (m - 1)).card := by
  classical
  have hmn : m + (m - 1) = 2 * m - 1 := by omega
  let e : (Fin (2 * m - 1) → Bool) ≃ (Fin (m + (m - 1)) → Bool) :=
    Equiv.arrowCongr (finCongr hmn.symm) (Equiv.refl Bool)
  have hpos (η : Fin (2 * m - 1) → Bool) (k : ℕ) :
      binaryWalkPos 0 (e η) k = binaryWalkPos 0 η k :=
    binaryWalkPos_congr_fin hmn.symm 0 η k
  refine card_bij (fun η _ ↦ e η) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro η hη; rcases (mem_filter.mp hη).2 with ⟨hend, havoid⟩
    rw [mem_strictBallotWords]
    have hcnt : #{j : Fin (m + (m - 1)) | e η j = true} = m := by
      have he := binaryWalkPos_end 0 (e η)
      have hend' : binaryWalkPos 0 η (m + (m - 1)) = 1 := by rwa [hmn]
      rw [hpos, hend'] at he; omega
    refine ⟨hcnt, fun k hk1 hkle ↦ ?_⟩
    rw [hpos]; by_contra hle; push Not at hle
    obtain ⟨t, ht, hzero⟩ := exists_eq_of_unit_step
      (f := fun j ↦ binaryWalkPos 0 η (k + j)) (a := 0) (r := (2 * m - 1) - k)
      (by simpa using hle)
      (by simp [show k + ((2 * m - 1) - k) = 2 * m - 1 by omega, hend])
      (fun j _ ↦ by simpa [Nat.add_assoc] using abs_binaryWalkPos_succ_sub_le_one 0 η (k + j))
    exact havoid (k + t) (by omega) (by omega) hzero
  · intro ε hε; rw [mem_strictBallotWords] at hε
    refine ⟨e.symm ε, mem_filter.mpr ⟨mem_univ _, ?_, fun k hk1 hkm ↦ ?_⟩, e.apply_symm_apply ε⟩
    · have he := binaryWalkPos_end 0 ε
      rw [← hpos (e.symm ε), e.apply_symm_apply, ← hmn, he, hε.1]; omega
    · rw [← hpos (e.symm ε), e.apply_symm_apply]; exact (hε.2 k hk1 (by omega)).ne'

/-- Anchored probability formula for positive trajectories ending at `1` at step `2m - 1` without
touching `0`:
`P(S_{2m - 1} = 1, S_k ≠ 0 ∀ 1 ≤ k < 2m) = (1 / (2m - 1)) * C(2m - 1, m) * (1 / 2) ^ (2m - 1)`. -/
theorem symmWalk_pos_avoid_zero_prob {m : ℕ} (hm : 1 ≤ m) :
    (markovChainLaw (Measure.dirac 0) (integerWalk symmHalf)).real
        {ω | ω (2 * m - 1) = 1 ∧ ∀ k : ℕ, 1 ≤ k → k < 2 * m → ω k ≠ 0} =
      (1 : ℝ) / (2 * (m : ℝ) - 1) * ((2 * m - 1).choose m : ℝ) *
        (1 / 2 : ℝ) ^ (2 * m - 1) := by
  rw [symmWalk_avoid_zero_prefix_real 1 (2 * m) (by omega),
    card_pos_avoid_zero_eq_strictBallotWords hm,
    card_strictBallotWords_eq_div_mul_choose (p := 2 * m - 1) (q := 1) (u := m) (d := m - 1)
      Nat.one_pos (by omega) (by omega)]
  have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; rfl
  rw [hcast, Nat.cast_one]

private lemma two_mul_choose_pred_eq_central {m : ℕ} (hm : 1 ≤ m) :
    2 * (2 * m - 1).choose m = (2 * m).choose m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  conv_rhs => rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ]
  have hsym : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
    rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1)]; congr 1; omega
  simp only [Nat.succ_eq_add_one] at *; omega

/-- First return-time probability of the symmetric simple random walk started at `0`: for every
`m ≥ 1`, `P(T = 2m) = (1 / (2m - 1)) * C(2m, m) * (1 / 2) ^ (2m)`. -/
theorem symmWalk_firstReturn_prob {m : ℕ} (hm : 1 ≤ m) :
    (markovChainLaw (Measure.dirac 0) (integerWalk symmHalf)).real
        {ω | hittingAfter (fun k w ↦ w k) {0} 1 ω = ((2 * m : ℕ) : WithTop ℕ)} =
      (1 : ℝ) / (2 * (m : ℝ) - 1) * ((2 * m).choose m : ℝ) *
        ((1 / 2 : ℝ) ^ (2 * m)) := by
  rw [symmWalk_firstReturn_hint hm, symmWalk_pos_avoid_zero_prob hm]
  have hchoose : ((2 * m - 1).choose m : ℝ) = (1 / 2 : ℝ) * ((2 * m).choose m : ℝ) := by
    have hnat := congrArg (Nat.cast (R := ℝ)) (two_mul_choose_pred_eq_central hm)
    push_cast at hnat; linarith
  have hpow : (1 / 2 : ℝ) ^ (2 * m) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * m - 1) := by
    conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ']
  rw [hchoose, hpow]; ring

/-- Concrete checks of the first return-time law: `P(T = 2) = 1 / 2` and `P(T = 4) = 1 / 8`. -/
theorem symmWalk_firstReturn_small_values :
    (markovChainLaw (Measure.dirac 0) (integerWalk symmHalf)).real
        {ω | hittingAfter (fun k w ↦ w k) {0} 1 ω = ((2 : ℕ) : WithTop ℕ)} = 1 / 2 ∧
    (markovChainLaw (Measure.dirac 0) (integerWalk symmHalf)).real
        {ω | hittingAfter (fun k w ↦ w k) {0} 1 ω = ((4 : ℕ) : WithTop ℕ)} = 1 / 8 := by
  refine ⟨?_, ?_⟩
  · have h := symmWalk_firstReturn_prob (m := 1) le_rfl
    norm_num [Nat.choose] at h; exact h
  · have h := symmWalk_firstReturn_prob (m := 2) (by omega)
    have hc : (4 : ℕ).choose 2 = 6 := by decide
    norm_num [hc] at h; exact h

end SymmetricRandomWalkReturn

/-! ### Compass, Driving Simulation, and Non-Complete Refinement Witness -/

section CompassSimulationRefinement

/-- Explicit Archimedean logarithm proof of `lim_{n → ∞} q ^ n = 0` for `0 < |q| < 1`. -/
theorem geometric_limit_zero_via_log {q : ℝ} (hq0 : 0 < |q|) (hq1 : |q| < 1) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |q ^ n - 0| < ε := by
  intro ε hε
  have hlogq : Real.log |q| < 0 := Real.log_neg hq0 hq1
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log ε / Real.log |q|)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt : Real.log ε / Real.log |q| < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
  have hmul : (n : ℝ) * Real.log |q| < Real.log ε := by
    have h := mul_lt_mul_of_neg_right hlt hlogq; rwa [div_mul_cancel₀ _ hlogq.ne] at h
  have hpow : |q| ^ n < ε :=
    (Real.log_lt_log_iff (pow_pos hq0 n) hε).mp (by rwa [Real.log_pow])
  rwa [sub_zero, abs_pow]

/-- Filter-limit formulation matching `tendsto_pow_atTop_nhds_zero_of_abs_lt_one`, deduced from
`geometric_limit_zero_via_log`. -/
theorem geometric_tendsto_zero_via_log {q : ℝ} (hq0 : 0 < |q|) (hq1 : |q| < 1) :
    Filter.Tendsto (fun n : ℕ ↦ q ^ n) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := geometric_limit_zero_via_log hq0 hq1 ε hε
  exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩

/-- Every even natural power function `x ↦ x ^ (2 * k)` on `ℝ` is even. -/
theorem even_pow_two_mul (k : ℕ) : Function.Even (fun x : ℝ ↦ x ^ (2 * k)) := by
  intro x; simp [pow_mul]

/-- Every even integer power function `x ↦ x ^ (2 * k)` on `ℝ` is even. -/
theorem even_zpow_two_mul (k : ℤ) : Function.Even (fun x : ℝ ↦ x ^ (2 * k)) := by
  intro x; dsimp only; rw [zpow_mul, zpow_mul]; congr 1; simp

/-- Parameterized single-step routeway testing the candidate universal statement
`∀ u : ℝ, 0 < u ^ 2`. -/
def sqPosParameterizedRouteway : ParameterizedRouteway Prop Unit ℝ where
  start _ := UniversalRouteQuiver.equiv.symm True
  dest u := UniversalRouteQuiver.equiv.symm (0 < u ^ 2)
  route u :=
    let e : (UniversalRouteQuiver.equiv.symm True : UniversalRouteQuiver Prop Unit) ⟶
        UniversalRouteQuiver.equiv.symm (0 < u ^ 2) := some ()
    e.toPath

/-- Driving simulation at `u = 3` succeeds because `0 < (3 : ℝ) ^ 2`. -/
theorem sqPos_drivingSimulation_three :
    IsDrivingSimulation sqPosParameterizedRouteway (fun _ ↦ True)
      (fun r ↦ r.init → r.term) (3 : ℝ) := by
  refine ⟨trivial, ?_⟩
  simp only [sqPosParameterizedRouteway, Quiver.Hom.toPath, routewayAllSound_cons,
    routewayAllSound_nil, true_and, UniversalRouteQuiver.toRouteUnit_init,
    UniversalRouteQuiver.toRouteUnit_term, Equiv.apply_symm_apply]
  intro _; norm_num

/-- Concrete counterexample detector refuting the candidate universal parameterized routeway for
`0 < u ^ 2` at the specialization `u = 0`. -/
theorem not_forall_sq_pos_via_counterexample_detector :
    ¬ ∀ u : ℝ, True →
      RoutewayAllSound (fun r : RouteUnit Prop Unit ↦ r.init → r.term)
        (sqPosParameterizedRouteway.route u) := by
  refine counterexample_detector sqPosParameterizedRouteway (fun _ ↦ True)
    (fun r ↦ r.init → r.term) (a := (0 : ℝ)) trivial ?_
  simp [sqPosParameterizedRouteway, Quiver.Hom.toPath]

/-- Single-step relation on a non-complete 4-vertex graph (`Fin 4`) with base-field edges
`0 ⟶ 1` (trail `0`) and `1 ⟶ 2` (trail `1`), a non-base composite step `0 ⟶ 2` (trail `2`),
and an isolated vertex `3`. -/
def nonCompleteStep : Fin 3 → Fin 4 → Fin 4 → Prop
  | 0, 0, 1 => True
  | 1, 1, 2 => True
  | 2, 0, 2 => True
  | _, _, _ => False

/-- Pedagogical base field containing trails `0` and `1` (excluding the composite trail `2`). -/
def nonCompleteBase : Set (Fin 3) := {0, 1}

/-- The 4-vertex route graph is non-complete: vertex `3` is unreachable from `0`, and `0` is
unreachable from `2`. -/
theorem nonCompleteRouteGraph_disconnected :
    IsEmpty (Quiver.Path
      (RouteGraph.equiv.symm (0 : Fin 4) : RouteGraph (Fin 4) nonCompleteStep nonCompleteBase)
      (RouteGraph.equiv.symm (3 : Fin 4))) ∧
    IsEmpty (Quiver.Path
      (RouteGraph.equiv.symm (2 : Fin 4) : RouteGraph (Fin 4) nonCompleteStep nonCompleteBase)
      (RouteGraph.equiv.symm (0 : Fin 4))) := by
  constructor <;> refine ⟨fun p ↦ ?_⟩ <;> cases p with
  | @cons b _ _ e =>
    rcases e with ⟨t, _, hstep⟩; generalize RouteGraph.equiv b = v at hstep
    fin_cases t <;> fin_cases v <;> simp [nonCompleteStep] at hstep

private lemma exists_hom_of_length_eq_one {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) (hp : p.length = 1) : ∃ e : a ⟶ b, p = e.toPath := by
  cases p with
  | nil => simp at hp
  | cons p' e => cases p' with | nil => exact ⟨e, rfl⟩ | cons _ _ => simp at hp

/-- Non-vacuity witness for `exists_irreducible_refinement` on the non-complete 4-vertex graph:
the 1-step non-irreducible routeway `0 ⇒ 2` refines to a 2-step `nonCompleteBase`-irreducible
routeway `0 ⇒ 1 ⇒ 2`. -/
theorem exists_irreducible_refinement_nonComplete_witness :
    let v0 : UniversalRouteQuiver (Fin 4) (Fin 3) := UniversalRouteQuiver.equiv.symm 0
    let v2 : UniversalRouteQuiver (Fin 4) (Fin 3) := UniversalRouteQuiver.equiv.symm 2
    let e02 : v0 ⟶ v2 := some (2 : Fin 3)
    ¬ IsIrreducibleRouteway nonCompleteStep nonCompleteBase e02.toPath ∧
      ∃ η : Routeway (Fin 4) (Fin 3) v0 v2,
        IsIrreducibleRouteway nonCompleteStep nonCompleteBase η ∧
          Refines e02.toPath η ∧ 2 ≤ η.length := by
  dsimp only
  let v0 : UniversalRouteQuiver (Fin 4) (Fin 3) := UniversalRouteQuiver.equiv.symm 0
  let v1 : UniversalRouteQuiver (Fin 4) (Fin 3) := UniversalRouteQuiver.equiv.symm 1
  let v2 : UniversalRouteQuiver (Fin 4) (Fin 3) := UniversalRouteQuiver.equiv.symm 2
  let e02 : v0 ⟶ v2 := some (2 : Fin 3)
  let e01 : v0 ⟶ v1 := some (0 : Fin 3)
  let e12 : v1 ⟶ v2 := some (1 : Fin 3)
  let η0 : Routeway (Fin 4) (Fin 3) v0 v2 := e01.toPath.cons e12
  have hnot : ¬ IsIrreducibleRouteway nonCompleteStep nonCompleteBase e02.toPath := by
    rw [isIrreducibleRouteway_toPath, isIrreducible_def]
    rintro ⟨t, htr, htB, _⟩
    rw [UniversalRouteQuiver.toRouteUnit_trail] at htr
    have ht : t = 2 := Option.some.inj htr.symm
    subst ht; rcases htB with h | h <;> exact absurd h (by decide)
  have hη0_irr : IsIrreducibleRouteway nonCompleteStep nonCompleteBase η0 := by
    simp only [η0, isIrreducibleRouteway_cons, isIrreducibleRouteway_toPath, isIrreducible_def,
      UniversalRouteQuiver.toRouteUnit_trail, UniversalRouteQuiver.toRouteUnit_init,
      UniversalRouteQuiver.toRouteUnit_term, e01, e12, v0, v1, v2, Equiv.apply_symm_apply]
    exact ⟨⟨0, rfl, Set.mem_insert _ _, trivial⟩, ⟨1, rfl, Set.mem_insert_of_mem _ rfl, trivial⟩⟩
  have hη0_ref : Refines e02.toPath η0 := by
    rw [show η0 = (Quiver.Path.nil : Routeway (Fin 4) (Fin 3) v0 v0).comp η0 by simp]
    exact Refines.cons .nil (by simp [η0])
  obtain ⟨η, hη_irr, hη_ref⟩ := exists_irreducible_refinement nonCompleteStep nonCompleteBase
    e02.toPath ((forallUnits_toPath _ _).mpr ⟨η0, hη0_irr, hη0_ref⟩)
  refine ⟨hnot, η, hη_irr, hη_ref, ?_⟩
  by_contra hlt
  have hlen1 : η.length = 1 := by
    have hge := hη_ref.length_le; simp only [Quiver.Path.length_toPath] at hge; omega
  obtain ⟨e, rfl⟩ := exists_hom_of_length_eq_one η hlen1
  rw [isIrreducibleRouteway_toPath] at hη_irr
  rcases hη_irr with ⟨t, _, htB, hstep⟩
  rcases htB with rfl | rfl <;> simp [nonCompleteStep, v0, v2] at hstep

end CompassSimulationRefinement

end Papers.arxiv_2504_04313
