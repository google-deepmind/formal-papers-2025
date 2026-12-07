module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. van Nispen, "Coherent Conditions:
   Algebraic Geometry for Arbitrary Classes of Algebras", arXiv:2510.23647,
   https://arxiv.org/abs/2510.23647. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Order.Closure
public import Mathlib.Topology.NoetherianSpace

import Mathlib.Topology.Compactness.Compact
import TauCeti.Topology.NoetherianSpace.Decomposition

/-!
# Closure Operators, Topologization, Noetherian Bases, and Irreducibility

This module formalizes the closure-theoretic and topological foundations of `arXiv:2510.23647v1`
(Sections 1.2, 4 Proposition 4.1, and 5.1) over Mathlib's `ClosureOperator (Set X)` and
`TopologicalSpace X`, inside `namespace Papers.arxiv_2510_23647`:

- 1-1 correspondence between closure operators on `Set X` and intersection-closed families
  (`ClosureSys.ofInterClosed`, `ClosureSys.closureOperatorEquivInterClosed`), plus the scoped
  complete lattice structure on `c.Closeds` (`ClosureSys.Closeds.instCompleteLattice`).
- Closure morphisms (`ClosureSys.IsClosureMorphism`), quasi-isomorphisms
  (`ClosureSys.IsQuasiIsomorphism`), automatic surjectivity, direct-image inverse, and arbitrary
  intersection preservation (Proposition 1.1).
- Topological closure operators (`ClosureSys.IsTopological`), invariance under quasi-isomorphism
  (Remark 1.2), topologization (`ClosureSys.topologization`), closed-set representation,
  continuity functoriality (Proposition 1.3), and homeomorphism under closure isomorphisms
  (Corollary 1.4).
- Prebasis characterization of Noetherian spaces (Proposition 4.1): a counterexample on discrete
  `ℕ` showing that prebasis DCC alone does not suffice, together with the repaired equivalence
  assuming the closed prebasis is closed under binary intersections (`Prebasis`).
- Irreducibility in closure operators (`ClosureSys.IsClosureIrreducible`), closure preservation
  (Proposition 5.1), prebasis irreducibility in topological spaces (Proposition 5.2), induced
  subclosure operators and subspace topologization (Proposition 5.4), invariance under
  quasi-isomorphisms (Proposition 5.5), equivalence with irreducibility in `topologization c`,
  a counterexample on `CofiniteTopology ℕ` for non-closed irreducible decompositions, and the
  repaired unique irredundant decomposition into closed irreducibles (Proposition 5.6).

## Main declarations

- `Papers.arxiv_2510_23647.ClosureSys.ofInterClosed`,
  `Papers.arxiv_2510_23647.ClosureSys.closureOperatorEquivInterClosed`,
  `Papers.arxiv_2510_23647.ClosureSys.Closeds.instCompleteLattice`: 1-1 correspondence with
  intersection-closed families and complete lattice of closed sets.
- `Papers.arxiv_2510_23647.ClosureSys.IsClosureMorphism`,
  `Papers.arxiv_2510_23647.ClosureSys.IsQuasiIsomorphism`,
  `Papers.arxiv_2510_23647.ClosureSys.IsQuasiIsomorphism.surjective`,
  `Papers.arxiv_2510_23647.ClosureSys.IsQuasiIsomorphism.closedsOrderIso`,
  `Papers.arxiv_2510_23647.ClosureSys.IsQuasiIsomorphism.image_sInf`: morphisms and
  quasi-isomorphisms.
- `Papers.arxiv_2510_23647.ClosureSys.IsTopological`,
  `Papers.arxiv_2510_23647.ClosureSys.IsQuasiIsomorphism.isTopological_iff`,
  `Papers.arxiv_2510_23647.ClosureSys.topologization`,
  `Papers.arxiv_2510_23647.ClosureSys.isClosed_topologization_iff`,
  `Papers.arxiv_2510_23647.ClosureSys.IsClosureMorphism.continuous_topologization`,
  `Papers.arxiv_2510_23647.ClosureSys.IsClosureIso`,
  `Papers.arxiv_2510_23647.ClosureSys.IsClosureIso.homeomorphTopologization`: topologization
  and functoriality.
- `Papers.arxiv_2510_23647.Prebasis.not_noetherianSpace_discrete_nat_prebasis_wellFounded`,
  `Papers.arxiv_2510_23647.Prebasis.noetherianSpace_iff_wellFoundedLT_of_prebasis_inter`,
  `Papers.arxiv_2510_23647.Prebasis.noetherianSpace_components_and_cover`: Proposition 4.1
  counterexample, repaired equivalence, and component decomposition.
- `Papers.arxiv_2510_23647.ClosureSys.IsClosureIrreducible`,
  `Papers.arxiv_2510_23647.ClosureSys.IsClosureIrreducible.closure`,
  `Papers.arxiv_2510_23647.Prebasis.isIrreducible_iff_prebasis`,
  `Papers.arxiv_2510_23647.ClosureSys.subClosureOp`,
  `Papers.arxiv_2510_23647.ClosureSys.topologization_subClosureOp_eq_induced`,
  `Papers.arxiv_2510_23647.ClosureSys.isClosureIrreducible_iff_subClosureOp`,
  `Papers.arxiv_2510_23647.ClosureSys.isIrreducible_topologization_iff`,
  `Papers.arxiv_2510_23647.ClosureSys.IsQuasiIsomorphism.isClosureIrreducible_image_iff`,
  `Papers.arxiv_2510_23647.Prebasis.cofinite_nat_exists_irredundant_nonclosed_irreducible_decomp`,
  `Papers.arxiv_2510_23647.Prebasis.unique_irredundant_isClosed_isIrreducible_decomp`,
  `Papers.arxiv_2510_23647.Prebasis.unique_irredundant_isClosed_isIrreducible_decomp_univ`:
  irreducibility and Noetherian decomposition theorems.

## Source correspondence

- `UAGfromCoherentConditions.tex` (`arXiv:2510.23647v1`, submitted 2025-10-25, updated 2025-10-29):
  Section 1.2 (Proposition 1.1, Remark 1.2, Proposition 1.3, Corollary 1.4), Section 4
  (Proposition 4.1), and Section 5.1 (Propositions 5.1, 5.2, 5.4, 5.5, and 5.6).

## Formalization notes

Two compiled statements in Sections 4 and 5.1 require additional hypotheses:
1. Proposition 4.1 assumes only that `ℬ` is a closed prebasis; discrete `ℕ` with
   `ℬ = { ({n}ᶜ) | n : ℕ }` satisfies DCC on `ℬ` without being Noetherian. Closing `ℬ` under
   binary intersections yields the intended equivalence.
2. Proposition 5.6 omits closedness of the pieces in minimal irreducible decompositions;
   `CofiniteTopology ℕ` admits both `{Set.univ}` and `{{n | Even n}, {n | Odd n}}`. Restricting to
   closed irreducibles recovers uniqueness and identifies the unique minimal decomposition of
   `Set.univ` with `irreducibleComponents X`.
-/

@[expose] public section

open Set TopologicalSpace

namespace Papers.arxiv_2510_23647

namespace ClosureSys

section IntersectionClosed

variable {X : Type*}

/-- Construct the closure operator on `Set X` associated to a family `M : Set (Set X)` closed under
arbitrary intersections: `A ↦ ⋂₀ {S ∈ M | A ⊆ S}`. -/
def ofInterClosed (M : Set (Set X)) (hM : ∀ ℱ : Set (Set X), ℱ ⊆ M → ⋂₀ ℱ ∈ M) :
    ClosureOperator (Set X) :=
  ClosureOperator.ofCompletePred (· ∈ M) fun ℱ hℱ ↦ by
    rw [sInf_eq_sInter]; exact hM ℱ hℱ

/-- Definitional equality for `ofInterClosed`. -/
theorem ofInterClosed_def (M : Set (Set X)) (hM : ∀ ℱ : Set (Set X), ℱ ⊆ M → ⋂₀ ℱ ∈ M)
    (A : Set X) :
    ofInterClosed M hM A = ⋂₀ {S ∈ M | A ⊆ S} := by
  change (⨅ S : {S : Set X // A ≤ S ∧ S ∈ M}, S.1) = ⋂₀ {S ∈ M | A ⊆ S}
  ext x
  simp only [iInf_eq_iInter, mem_iInter, Subtype.forall, mem_sInter]
  exact ⟨fun h S ⟨hSM, hAS⟩ ↦ h S ⟨hAS, hSM⟩, fun h S ⟨hAS, hSM⟩ ↦ h S ⟨hSM, hAS⟩⟩

/-- A set is closed for `ofInterClosed M hM` iff it belongs to `M`. -/
@[simp, grind =] theorem ofInterClosed_isClosed_iff (M : Set (Set X))
    (hM : ∀ ℱ : Set (Set X), ℱ ⊆ M → ⋂₀ ℱ ∈ M) {A : Set X} :
    (ofInterClosed M hM).IsClosed A ↔ A ∈ M := Iff.rfl

/-- The family of closed sets of `ofInterClosed M hM` is `M`. -/
theorem ofInterClosed_closedSet_eq (M : Set (Set X))
    (hM : ∀ ℱ : Set (Set X), ℱ ⊆ M → ⋂₀ ℱ ∈ M) :
    {A : Set X | (ofInterClosed M hM).IsClosed A} = M := rfl

/-- Any closure operator `c` on `Set X` is recovered from its intersection-closed family of closed
sets via `ofInterClosed`. -/
theorem ofInterClosed_isClosedSet (c : ClosureOperator (Set X)) :
    ofInterClosed {A : Set X | c.IsClosed A} (fun ℱ hℱ ↦ by
      rw [← Set.sInf_eq_sInter]; exact c.sInf_isClosed hℱ) = c := by
  ext A x
  rw [ofInterClosed_def]
  simp only [Set.mem_sInter, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h (c A) ⟨c.isClosed_closure A, c.le_closure A⟩,
    fun hx S ⟨hS, hAS⟩ ↦ hS.closure_le_iff.mpr hAS hx⟩

/-- The 1-1 correspondence between closure operators on `Set X` and intersection-closed subsets of
`Set (Set X)` (Section 1.2). -/
def closureOperatorEquivInterClosed (X : Type*) :
    ClosureOperator (Set X) ≃ {M : Set (Set X) // ∀ ℱ : Set (Set X), ℱ ⊆ M → ⋂₀ ℱ ∈ M} where
  toFun c := ⟨{A : Set X | c.IsClosed A}, fun ℱ hℱ ↦ by
    rw [← Set.sInf_eq_sInter]; exact c.sInf_isClosed hℱ⟩
  invFun M := ofInterClosed M.1 M.2
  left_inv c := ofInterClosed_isClosedSet c
  right_inv _ := Subtype.ext rfl

/-- Evaluation of `closureOperatorEquivInterClosed` on underlying sets. -/
@[simp] theorem closureOperatorEquivInterClosed_apply (c : ClosureOperator (Set X)) :
    (closureOperatorEquivInterClosed X c).1 = {A : Set X | c.IsClosed A} := rfl

/-- Inverse evaluation of `closureOperatorEquivInterClosed`. -/
@[simp] theorem closureOperatorEquivInterClosed_symm_apply
    (M : {M : Set (Set X) // ∀ ℱ : Set (Set X), ℱ ⊆ M → ⋂₀ ℱ ∈ M}) :
    (closureOperatorEquivInterClosed X).symm M = ofInterClosed M.1 M.2 := rfl

/-- Every set-closure operator induces a complete lattice structure on its subtype of closed sets,
where arbitrary infima are set intersections and arbitrary suprema are closures of unions. -/
noncomputable scoped instance Closeds.instCompleteLattice (c : ClosureOperator (Set X)) :
    CompleteLattice c.Closeds :=
  c.gi.liftCompleteLattice

/-- Coercion from `c.Closeds` to `Set X` commutes with `sInf`. -/
@[scoped simp] theorem Closeds.coe_sInf (c : ClosureOperator (Set X)) (S : Set c.Closeds) :
    ((sInf S : c.Closeds) : Set X) = ⋂ A ∈ S, (A : Set X) := by
  have hcl : c.IsClosed (⋂ A ∈ S, (A : Set X)) := by
    rw [← Set.sInter_image]
    change c.IsClosed (sInf ((Subtype.val : c.Closeds → Set X) '' S))
    exact c.sInf_isClosed fun _ ⟨A, _, hA⟩ ↦ hA ▸ A.2
  refine Set.Subset.antisymm (Set.subset_iInter₂ fun A hA ↦ (sInf_le hA : sInf S ≤ A)) ?_
  change (⟨⋂ A ∈ S, (A : Set X), hcl⟩ : c.Closeds) ≤ sInf S
  exact le_sInf (α := c.Closeds) fun A hA ↦ Set.biInter_subset_of_mem hA

/-- Coercion from `c.Closeds` to `Set X` commutes with `iInf`. -/
@[scoped simp] theorem Closeds.coe_iInf {ι : Sort*} (c : ClosureOperator (Set X))
    (f : ι → c.Closeds) :
    ((⨅ i, f i : c.Closeds) : Set X) = ⋂ i, (f i : Set X) := by
  rw [iInf, Closeds.coe_sInf, Set.biInter_range]

/-- Coercion from `c.Closeds` to `Set X` commutes with `sSup` as closure of the union. -/
@[scoped simp] theorem Closeds.coe_sSup (c : ClosureOperator (Set X)) (S : Set c.Closeds) :
    ((sSup S : c.Closeds) : Set X) = c (⋃ A ∈ S, (A : Set X)) := by
  change (c (sSup ((↑) '' S)) : Set X) = _
  rw [sSup_eq_sUnion, sUnion_image]

/-- Coercion from `c.Closeds` to `Set X` commutes with `iSup` as closure of the indexed union. -/
@[scoped simp] theorem Closeds.coe_iSup {ι : Sort*} (c : ClosureOperator (Set X))
    (f : ι → c.Closeds) :
    ((⨆ i, f i : c.Closeds) : Set X) = c (⋃ i, (f i : Set X)) := by
  rw [iSup, Closeds.coe_sSup, Set.biUnion_range]

/-- Binary join in `c.Closeds` is the closure of the binary union. -/
@[scoped simp] theorem Closeds.coe_sup (c : ClosureOperator (Set X)) (A B : c.Closeds) :
    ((A ⊔ B : c.Closeds) : Set X) = c ((A : Set X) ∪ (B : Set X)) := rfl

end IntersectionClosed

section Morphisms

variable {X Y Z : Type*} {c : ClosureOperator (Set X)} {d : ClosureOperator (Set Y)}
  {e : ClosureOperator (Set Z)}

/-- A function `f : X → Y` is a morphism of closure systems `(X, c) → (Y, d)` if the preimage of
every `d`-closed set is `c`-closed. -/
def IsClosureMorphism (c : ClosureOperator (Set X)) (d : ClosureOperator (Set Y))
    (f : X → Y) : Prop :=
  ∀ B : Set Y, d.IsClosed B → c.IsClosed (f ⁻¹' B)

/-- Definitional equality for `IsClosureMorphism`. -/
theorem isClosureMorphism_def (c : ClosureOperator (Set X)) (d : ClosureOperator (Set Y))
    (f : X → Y) :
    IsClosureMorphism c d f = ∀ B : Set Y, d.IsClosed B → c.IsClosed (f ⁻¹' B) := rfl

/-- `f` is a closure morphism iff preimages of `d`-closed sets are `c`-closed. -/
@[grind =] theorem isClosureMorphism_iff {f : X → Y} :
    IsClosureMorphism c d f ↔ ∀ B : Set Y, d.IsClosed B → c.IsClosed (f ⁻¹' B) := Iff.rfl

/-- Preimage of a `d`-closed set under a closure morphism is `c`-closed. -/
theorem IsClosureMorphism.isClosed_preimage {f : X → Y} (hf : IsClosureMorphism c d f)
    {B : Set Y} (hB : d.IsClosed B) : c.IsClosed (f ⁻¹' B) := hf B hB

/-- The identity map is a closure morphism. -/
@[simp] theorem isClosureMorphism_id (c : ClosureOperator (Set X)) :
    IsClosureMorphism c c (_root_.id : X → X) := fun _ hB ↦ hB

/-- Composition of closure morphisms is a closure morphism. -/
theorem IsClosureMorphism.comp {g : Y → Z} {f : X → Y} (hg : IsClosureMorphism d e g)
    (hf : IsClosureMorphism c d f) : IsClosureMorphism c e (g ∘ f) :=
  fun B hB ↦ hf (g ⁻¹' B) (hg B hB)

/-- Preimage map `d.Closeds → c.Closeds` induced by a closure morphism `f`. -/
def IsClosureMorphism.comapCloseds {f : X → Y} (hf : IsClosureMorphism c d f)
    (B : d.Closeds) : c.Closeds :=
  ⟨f ⁻¹' B, hf.isClosed_preimage B.2⟩

/-- Evaluation of `IsClosureMorphism.comapCloseds` on underlying sets. -/
@[simp, grind =] theorem IsClosureMorphism.coe_comapCloseds {f : X → Y}
    (hf : IsClosureMorphism c d f) (B : d.Closeds) :
    (hf.comapCloseds B : Set X) = f ⁻¹' (B : Set Y) := rfl

/-- A quasi-isomorphism `(X, c) → (Y, d)` is a closure morphism `f` that maps `c`-closed sets to
`d`-closed sets and induces a bijection `d.Closeds → c.Closeds` via preimage. -/
def IsQuasiIsomorphism (c : ClosureOperator (Set X)) (d : ClosureOperator (Set Y))
    (f : X → Y) : Prop :=
  ∃ hf : IsClosureMorphism c d f,
    (∀ A : Set X, c.IsClosed A → d.IsClosed (f '' A)) ∧ Function.Bijective hf.comapCloseds

/-- Definitional equality for `IsQuasiIsomorphism`. -/
theorem isQuasiIsomorphism_def (c : ClosureOperator (Set X)) (d : ClosureOperator (Set Y))
    (f : X → Y) :
    IsQuasiIsomorphism c d f =
      ∃ hf : IsClosureMorphism c d f,
        (∀ A : Set X, c.IsClosed A → d.IsClosed (f '' A)) ∧
          Function.Bijective hf.comapCloseds := rfl

/-- Equivalence characterization of `IsQuasiIsomorphism`. -/
@[grind =] theorem isQuasiIsomorphism_iff {f : X → Y} :
    IsQuasiIsomorphism c d f ↔
      ∃ hf : IsClosureMorphism c d f,
        (∀ A : Set X, c.IsClosed A → d.IsClosed (f '' A)) ∧
          Function.Bijective hf.comapCloseds := Iff.rfl

/-- Underlying `IsClosureMorphism` of a quasi-isomorphism. -/
theorem IsQuasiIsomorphism.isClosureMorphism {f : X → Y} (hf : IsQuasiIsomorphism c d f) :
    IsClosureMorphism c d f := hf.1

/-- Direct image of a `c`-closed set under a quasi-isomorphism is `d`-closed. -/
theorem IsQuasiIsomorphism.isClosed_image {f : X → Y} (hf : IsQuasiIsomorphism c d f)
    {A : Set X} (hA : c.IsClosed A) : d.IsClosed (f '' A) := hf.2.1 A hA

/-- Direct image map `c.Closeds → d.Closeds` induced by a quasi-isomorphism `f`. -/
def IsQuasiIsomorphism.mapCloseds {f : X → Y} (hf : IsQuasiIsomorphism c d f)
    (A : c.Closeds) : d.Closeds :=
  ⟨f '' A, hf.isClosed_image A.2⟩

/-- Evaluation of `IsQuasiIsomorphism.mapCloseds` on underlying sets. -/
@[simp, grind =] theorem IsQuasiIsomorphism.coe_mapCloseds {f : X → Y}
    (hf : IsQuasiIsomorphism c d f) (A : c.Closeds) :
    (hf.mapCloseds A : Set Y) = f '' (A : Set X) := rfl

/-- Every quasi-isomorphism is automatically surjective: `f '' Set.univ` and `Set.univ` are
`d`-closed sets with equal preimages under `f`. -/
theorem IsQuasiIsomorphism.surjective {f : X → Y} (hf : IsQuasiIsomorphism c d f) :
    Function.Surjective f := by
  have hImgClosed : d.IsClosed (f '' Set.univ) := hf.isClosed_image c.isClosed_top
  let bImg : d.Closeds := ⟨f '' Set.univ, hImgClosed⟩
  let bTop : d.Closeds := ⟨Set.univ, d.isClosed_top⟩
  have heq : hf.isClosureMorphism.comapCloseds bImg = hf.isClosureMorphism.comapCloseds bTop := by
    ext x
    simp [bImg, bTop]
  have hclosed : bImg = bTop := hf.2.2.injective heq
  intro y
  have hy : y ∈ (bTop : Set Y) := mem_univ y
  rw [← hclosed] at hy
  simpa [bImg] using hy

/-- For any quasi-isomorphism `f`, `f '' (f ⁻¹' B) = B` on all sets `B`. -/
theorem IsQuasiIsomorphism.image_preimage {f : X → Y} (hf : IsQuasiIsomorphism c d f)
    (B : Set Y) : f '' (f ⁻¹' B) = B :=
  hf.surjective.image_preimage B

/-- Proposition 1.1(1): For a quasi-isomorphism `f`, direct image `mapCloseds` is a right
inverse of preimage `comapCloseds`. -/
theorem IsQuasiIsomorphism.mapCloseds_comapCloseds {f : X → Y} (hf : IsQuasiIsomorphism c d f)
    (B : d.Closeds) : hf.mapCloseds (hf.isClosureMorphism.comapCloseds B) = B := by
  ext y
  exact Set.ext_iff.mp (hf.image_preimage (B : Set Y)) y

/-- Proposition 1.1(1): For a quasi-isomorphism `f`, direct image `mapCloseds` is a left
inverse of preimage `comapCloseds`. -/
theorem IsQuasiIsomorphism.comapCloseds_mapCloseds {f : X → Y} (hf : IsQuasiIsomorphism c d f)
    (A : c.Closeds) : hf.isClosureMorphism.comapCloseds (hf.mapCloseds A) = A := by
  have hbij := hf.2.2
  obtain ⟨B, hB⟩ := hbij.surjective A
  have hB' : hf.mapCloseds A = B := by
    rw [← hB]
    exact hf.mapCloseds_comapCloseds B
  rw [hB', hB]

/-- On `c`-closed sets, `f ⁻¹' (f '' A) = A`. -/
theorem IsQuasiIsomorphism.preimage_image_of_isClosed {f : X → Y} (hf : IsQuasiIsomorphism c d f)
    {A : Set X} (hA : c.IsClosed A) : f ⁻¹' (f '' A) = A :=
  congrArg Subtype.val (hf.comapCloseds_mapCloseds ⟨A, hA⟩)

/-- A quasi-isomorphism induces an order isomorphism `c.Closeds ≃o d.Closeds` via `mapCloseds`
and `comapCloseds`. -/
def IsQuasiIsomorphism.closedsOrderIso {f : X → Y} (hf : IsQuasiIsomorphism c d f) :
    c.Closeds ≃o d.Closeds where
  toFun := hf.mapCloseds
  invFun := hf.isClosureMorphism.comapCloseds
  left_inv := hf.comapCloseds_mapCloseds
  right_inv := hf.mapCloseds_comapCloseds
  map_rel_iff' {A₁ A₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ Set.image_mono h⟩
    have hpre : (hf.isClosureMorphism.comapCloseds (hf.mapCloseds A₁) : Set X) ⊆
        (hf.isClosureMorphism.comapCloseds (hf.mapCloseds A₂) : Set X) :=
      Set.preimage_mono h
    rwa [hf.comapCloseds_mapCloseds A₁, hf.comapCloseds_mapCloseds A₂] at hpre

/-- Evaluation of `closedsOrderIso`. -/
@[simp] theorem IsQuasiIsomorphism.closedsOrderIso_apply {f : X → Y}
    (hf : IsQuasiIsomorphism c d f) (A : c.Closeds) :
    hf.closedsOrderIso A = hf.mapCloseds A := rfl

/-- Inverse evaluation of `closedsOrderIso`. -/
@[simp] theorem IsQuasiIsomorphism.closedsOrderIso_symm_apply {f : X → Y}
    (hf : IsQuasiIsomorphism c d f) (B : d.Closeds) :
    hf.closedsOrderIso.symm B = hf.isClosureMorphism.comapCloseds B := rfl

/-- Proposition 1.1(2): Direct image under a quasi-isomorphism preserves arbitrary indexed
intersections of closed sets. -/
theorem IsQuasiIsomorphism.image_iInter {ι : Sort*} {f : X → Y} (hf : IsQuasiIsomorphism c d f)
    (A : ι → Set X) (hA : ∀ i, c.IsClosed (A i)) :
    f '' (⋂ i, A i) = ⋂ i, f '' A i := by
  have h1 : f '' (⋂ i, A i) = f '' (f ⁻¹' (⋂ i, f '' A i)) := by
    rw [Set.preimage_iInter]
    congr 1
    apply Set.iInter_congr
    intro i
    exact (hf.preimage_image_of_isClosed (hA i)).symm
  rw [h1, hf.image_preimage]

/-- Proposition 1.1(2) (`sInf` form): Direct image under a quasi-isomorphism preserves `⋂₀` of
closed sets. -/
theorem IsQuasiIsomorphism.image_sInf {f : X → Y} (hf : IsQuasiIsomorphism c d f)
    (S : Set (Set X)) (hS : ∀ A ∈ S, c.IsClosed A) :
    f '' (⋂₀ S) = ⋂ A ∈ S, f '' A := by
  rw [Set.sInter_eq_biInter, Set.biInter_eq_iInter]
  rw [hf.image_iInter (fun p : S ↦ p.1) (fun p ↦ hS p.1 p.2)]
  rw [Set.biInter_eq_iInter]

end Morphisms

section Topologization

variable {X Y : Type*}

/-- A closure operator `c` on `Set X` is topological if `c (A ∪ B) = c A ∪ c B` for all
`A, B : Set X`. -/
def IsTopological (c : ClosureOperator (Set X)) : Prop :=
  ∀ A B : Set X, c (A ∪ B) = c A ∪ c B

/-- Definitional equality for `IsTopological`. -/
theorem isTopological_def (c : ClosureOperator (Set X)) :
    IsTopological c = ∀ A B : Set X, c (A ∪ B) = c A ∪ c B := rfl

/-- A closure operator `c` is topological iff `c`-closed sets are closed under binary union. -/
theorem isTopological_iff_isClosed_union (c : ClosureOperator (Set X)) :
    IsTopological c ↔ ∀ A B : Set X, c.IsClosed A → c.IsClosed B → c.IsClosed (A ∪ B) := by
  refine ⟨fun h A B hA hB ↦ ?_, fun h A B ↦ ?_⟩
  · rw [c.isClosed_iff]
    change c (A ∪ B) = A ∪ B
    rw [h, hA.closure_eq, hB.closure_eq]
  · refine Set.Subset.antisymm ?_
      (Set.union_subset (c.monotone Set.subset_union_left) (c.monotone Set.subset_union_right))
    refine c.closure_min ?_ (h (c A) (c B) (c.isClosed_closure A) (c.isClosed_closure B))
    exact Set.union_subset ((c.le_closure A).trans Set.subset_union_left)
      ((c.le_closure B).trans Set.subset_union_right)

/-- Remark 1.2: Being topological is preserved and reflected by quasi-isomorphisms. -/
theorem IsQuasiIsomorphism.isTopological_iff {c : ClosureOperator (Set X)}
    {d : ClosureOperator (Set Y)} {f : X → Y} (hf : IsQuasiIsomorphism c d f) :
    IsTopological c ↔ IsTopological d := by
  rw [isTopological_iff_isClosed_union, isTopological_iff_isClosed_union]
  constructor
  · intro hc B₁ B₂ hB₁ hB₂
    have hpre : c.IsClosed (f ⁻¹' B₁ ∪ f ⁻¹' B₂) :=
      hc _ _ (hf.isClosureMorphism.isClosed_preimage hB₁)
        (hf.isClosureMorphism.isClosed_preimage hB₂)
    have himg : d.IsClosed (f '' (f ⁻¹' B₁ ∪ f ⁻¹' B₂)) := hf.isClosed_image hpre
    rwa [Set.image_union, hf.image_preimage B₁, hf.image_preimage B₂] at himg
  · intro hd A₁ A₂ hA₁ hA₂
    have himg : d.IsClosed (f '' A₁ ∪ f '' A₂) :=
      hd _ _ (hf.isClosed_image hA₁) (hf.isClosed_image hA₂)
    have hpre : c.IsClosed (f ⁻¹' (f '' A₁ ∪ f '' A₂)) :=
      hf.isClosureMorphism.isClosed_preimage himg
    rwa [Set.preimage_union, hf.preimage_image_of_isClosed hA₁,
      hf.preimage_image_of_isClosed hA₂] at hpre

/-- The topologization of a closure operator `c` on `Set X`: the topology generated by taking the
`c`-closed sets as a prebasis of closed sets (equivalently, their complements as an open
subbasis). -/
@[instance_reducible]
def topologization (c : ClosureOperator (Set X)) : TopologicalSpace X :=
  TopologicalSpace.generateFrom (compl '' {A : Set X | c.IsClosed A})

/-- Definitional equality for `topologization`. -/
theorem topologization_def (c : ClosureOperator (Set X)) :
    topologization c = TopologicalSpace.generateFrom (compl '' {A : Set X | c.IsClosed A}) := rfl

/-- Every `c`-closed set is closed in `topologization c`. -/
theorem isClosed_topologization_of_isClosed (c : ClosureOperator (Set X)) {A : Set X}
    (hA : c.IsClosed A) : @_root_.IsClosed X (topologization c) A := by
  rw [← @_root_.isOpen_compl_iff X A (topologization c)]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨A, hA, rfl⟩

/-- The topological closure of any `A ⊆ X` in `topologization c` is contained in its
`c`-closure `c A`. -/
theorem closure_topologization_subset (c : ClosureOperator (Set X)) (A : Set X) :
    @_root_.closure X (topologization c) A ⊆ c A := by
  let _ : TopologicalSpace X := topologization c
  exact closure_minimal (c.le_closure A)
    (isClosed_topologization_of_isClosed c (c.isClosed_closure A))

/-- Auxiliary representation of open sets in `generateFrom g` as unions of finite intersections of
elements of `g`. -/
private theorem generateOpen_iff_sUnion_finset {X : Type*} {g : Set (Set X)} {U : Set X} :
    GenerateOpen g U ↔
      ∃ S : Set (Finset (Set X)), (∀ F ∈ S, (F : Set (Set X)) ⊆ g) ∧ U = ⋃ F ∈ S, ⋂ s ∈ F, s := by
  classical
  constructor
  · intro hU
    induction hU with
    | basic s hs =>
      refine ⟨{{s}}, fun F hF ↦ ?_, ?_⟩
      · simp only [Set.mem_singleton_iff] at hF
        subst hF
        simpa using hs
      · simp
    | univ =>
      refine ⟨{∅}, fun F hF ↦ ?_, ?_⟩
      · simp only [Set.mem_singleton_iff] at hF
        subst hF
        simp
      · simp
    | inter s t _ _ ihs iht =>
      obtain ⟨Ss, hSs, rfl⟩ := ihs
      obtain ⟨St, hSt, rfl⟩ := iht
      refine ⟨{F | ∃ Fs ∈ Ss, ∃ Ft ∈ St, F = Fs ∪ Ft}, ?_, ?_⟩
      · rintro F ⟨Fs, hFs, Ft, hFt, rfl⟩
        rw [Finset.coe_union]
        exact Set.union_subset (hSs Fs hFs) (hSt Ft hFt)
      · ext x
        simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, exists_prop]
        constructor
        · rintro ⟨⟨Fs, hFs, hxFs⟩, ⟨Ft, hFt, hxFt⟩⟩
          refine ⟨Fs ∪ Ft, ⟨Fs, hFs, Ft, hFt, rfl⟩, fun s hs ↦ ?_⟩
          rcases Finset.mem_union.mp hs with hs | hs
          · exact hxFs s hs
          · exact hxFt s hs
        · rintro ⟨F, ⟨Fs, hFs, Ft, hFt, rfl⟩, hx⟩
          exact ⟨⟨Fs, hFs, fun s hs ↦ hx s (Finset.mem_union_left Ft hs)⟩,
            ⟨Ft, hFt, fun s hs ↦ hx s (Finset.mem_union_right Fs hs)⟩⟩
    | sUnion S _ ihS =>
      choose ψ hψ_sub hψ_eq using ihS
      refine ⟨⋃ s : S, ψ s.1 s.2, ?_, ?_⟩
      · intro F hF
        simp only [Set.mem_iUnion, Subtype.exists] at hF
        rcases hF with ⟨s, hs, hFs⟩
        exact hψ_sub s hs F hFs
      · ext x
        simp only [Set.mem_sUnion, Set.mem_iUnion, Set.mem_iInter, Subtype.exists, exists_prop]
        constructor
        · rintro ⟨s, hs, hxs⟩
          rw [hψ_eq s hs] at hxs
          simp only [Set.mem_iUnion, Set.mem_iInter, exists_prop] at hxs
          rcases hxs with ⟨F, hFs, hxF⟩
          exact ⟨F, ⟨s, hs, hFs⟩, hxF⟩
        · rintro ⟨F, ⟨s, hs, hFs⟩, hxF⟩
          refine ⟨s, hs, ?_⟩
          rw [hψ_eq s hs]
          exact Set.mem_biUnion hFs (Set.mem_iInter₂.mpr hxF)
  · rintro ⟨S, hS, rfl⟩
    refine GenerateOpen.sUnion _ ?_
    rintro _ ⟨F, rfl⟩
    change GenerateOpen g (⋃ (_ : F ∈ S), ⋂ s ∈ F, s)
    by_cases hFS : F ∈ S
    · have hFsub : (F : Set (Set X)) ⊆ g := hS F hFS
      suffices hgoal : GenerateOpen g (⋂ s ∈ F, s) by
        simpa [hFS] using hgoal
      clear hFS
      induction F using Finset.induction_on with
      | empty => simpa using GenerateOpen.univ
      | @insert a G _ ih =>
        have hG : (G : Set (Set X)) ⊆ g := fun x hx ↦ hFsub (Finset.mem_insert_of_mem hx)
        have ha : a ∈ g := hFsub (Finset.mem_insert_self a G)
        simpa [Finset.set_biInter_insert] using GenerateOpen.inter _ _ (.basic a ha) (ih hG)
    · have hempty : (⋃ (_ : F ∈ S), ⋂ s ∈ F, s) = ∅ := by simp [hFS]
      rw [hempty]
      have hempty_sUnion : (∅ : Set X) = ⋃₀ ∅ := by simp
      rw [hempty_sUnion]
      exact GenerateOpen.sUnion ∅ (fun _ h ↦ h.elim)

/-- Characterization of closed sets in `generateFrom (compl '' ℬ)` as arbitrary intersections of
finite unions of elements of `ℬ`. -/
theorem isClosed_generateFrom_compl_iff {X : Type*} (ℬ : Set (Set X)) {S : Set X} :
    @_root_.IsClosed X (generateFrom (compl '' ℬ)) S ↔
      ∃ ℱ : Set (Finset (Set X)), (∀ F ∈ ℱ, ∀ A ∈ F, A ∈ ℬ) ∧ S = ⋂ F ∈ ℱ, ⋃ A ∈ F, A := by
  classical
  let T : TopologicalSpace X := generateFrom (compl '' ℬ)
  constructor
  · intro hS
    have hopen : @IsOpen X T Sᶜ := (@_root_.isOpen_compl_iff X S T).mpr hS
    change GenerateOpen (compl '' ℬ) Sᶜ at hopen
    obtain ⟨U, hUsub, hUeq⟩ := generateOpen_iff_sUnion_finset.mp hopen
    have hU' : ∀ G ∈ U, ∃ F : Finset (Set X), (∀ A ∈ F, A ∈ ℬ) ∧ (⋂ s ∈ G, s)ᶜ = ⋃ A ∈ F, A := by
      intro G hG
      have hGsub : ∀ s ∈ G, ∃ A ∈ ℬ, Aᶜ = s := fun s hs ↦ hUsub G hG hs
      choose φ hφ using hGsub
      refine ⟨G.attach.image (fun p ↦ φ p.1 p.2), ?_, ?_⟩
      · intro A hA
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hA
        rcases hA with ⟨s, hsG, rfl⟩
        exact (hφ s hsG).1
      · ext x
        simp only [Set.mem_compl_iff, Set.mem_iInter, not_forall, Set.mem_iUnion,
          Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, exists_prop]
        constructor
        · rintro ⟨s, hsG, hxs⟩
          refine ⟨φ s hsG, ⟨s, hsG, rfl⟩, ?_⟩
          have hmem : x ∈ (φ s hsG)ᶜᶜ := by
            rw [(hφ s hsG).2]
            exact hxs
          rwa [compl_compl] at hmem
        · rintro ⟨A, ⟨s, hsG, rfl⟩, hxA⟩
          refine ⟨s, hsG, ?_⟩
          rw [← (hφ s hsG).2]
          exact fun hxc ↦ hxc hxA
    choose ψ hψ_mem hψ_eq using hU'
    refine ⟨{F | ∃ G : U, ψ G.1 G.2 = F}, ?_, ?_⟩
    · rintro F ⟨G, rfl⟩ A hA
      exact hψ_mem G.1 G.2 A hA
    · have hScompl : S = (Sᶜ)ᶜ := (compl_compl S).symm
      rw [hScompl, hUeq, Set.compl_iUnion₂]
      ext x
      simp only [Set.mem_iInter]
      constructor
      · rintro hx F ⟨G, rfl⟩
        rw [← hψ_eq G.1 G.2]
        exact hx G.1 G.2
      · intro hx G hG
        rw [hψ_eq G hG]
        exact hx (ψ G hG) ⟨⟨G, hG⟩, rfl⟩
  · rintro ⟨ℱ, hℱ, rfl⟩
    refine @isClosed_biInter X _ T ℱ _ fun F hF ↦ ?_
    refine @Set.Finite.isClosed_biUnion X (Set X) T F _ F.finite_toSet fun A hA ↦ ?_
    rw [← @_root_.isOpen_compl_iff X A T]
    exact isOpen_generateFrom_of_mem ⟨A, hℱ F hF A hA, rfl⟩

/-- Characterization of closed sets in `topologization c` as arbitrary intersections of finite
unions of `c`-closed sets (including the empty union `∅`). -/
theorem isClosed_topologization_iff (c : ClosureOperator (Set X)) {S : Set X} :
    @_root_.IsClosed X (topologization c) S ↔
      ∃ ℱ : Set (Finset (Set X)),
        (∀ F ∈ ℱ, ∀ A ∈ F, c.IsClosed A) ∧ S = ⋂ F ∈ ℱ, ⋃ A ∈ F, A :=
  isClosed_generateFrom_compl_iff {A : Set X | c.IsClosed A}

/-- Proposition 1.3: Every morphism of closure operators induces a continuous map between their
topologizations. -/
theorem IsClosureMorphism.continuous_topologization {c : ClosureOperator (Set X)}
    {d : ClosureOperator (Set Y)} {f : X → Y} (hf : IsClosureMorphism c d f) :
    @Continuous X Y (topologization c) (topologization d) f := by
  let TX : TopologicalSpace X := topologization c
  let TY : TopologicalSpace Y := topologization d
  rw [@continuous_iff_isClosed X Y TX TY]
  intro B hB
  obtain ⟨ℱ, hℱ, hBeq⟩ := (isClosed_topologization_iff d).mp hB
  rw [hBeq, Set.preimage_iInter₂]
  refine @isClosed_biInter X _ TX ℱ _ fun F hF ↦ ?_
  rw [Set.preimage_iUnion₂]
  exact @Set.Finite.isClosed_biUnion X (Set Y) TX F _ F.finite_toSet fun A hA ↦
    isClosed_topologization_of_isClosed c (hf.isClosed_preimage (hℱ F hF A hA))

/-- An isomorphism of closure operators `(X, c)` and `(Y, d)` is an equivalence `e : X ≃ Y` such
that both `e` and `e.symm` are closure morphisms. -/
def IsClosureIso (c : ClosureOperator (Set X)) (d : ClosureOperator (Set Y))
    (e : X ≃ Y) : Prop :=
  IsClosureMorphism c d e ∧ IsClosureMorphism d c e.symm

/-- Definitional equality for `IsClosureIso`. -/
theorem isClosureIso_def (c : ClosureOperator (Set X)) (d : ClosureOperator (Set Y))
    (e : X ≃ Y) :
    IsClosureIso c d e = (IsClosureMorphism c d e ∧ IsClosureMorphism d c e.symm) := rfl

/-- An equivalence `e : X ≃ Y` is a closure isomorphism iff `c.IsClosed (e ⁻¹' B) ↔ d.IsClosed B`
for all `B : Set Y`. -/
theorem isClosureIso_iff {c : ClosureOperator (Set X)} {d : ClosureOperator (Set Y)}
    {e : X ≃ Y} :
    IsClosureIso c d e ↔ ∀ B : Set Y, c.IsClosed (e ⁻¹' B) ↔ d.IsClosed B := by
  refine ⟨fun ⟨h1, h2⟩ B ↦ ⟨fun hc ↦ ?_, h1 B⟩, fun h ↦ ⟨fun B hB ↦ (h B).mpr hB, fun A hA ↦ ?_⟩⟩
  · have := h2 (e ⁻¹' B) hc
    rwa [e.symm_preimage_preimage] at this
  · rw [← h (e.symm ⁻¹' A), e.preimage_symm_preimage]
    exact hA

/-- Corollary 1.4: An isomorphism of closure operators induces a homeomorphism between their
topologizations. -/
def IsClosureIso.homeomorphTopologization {c : ClosureOperator (Set X)}
    {d : ClosureOperator (Set Y)} {e : X ≃ Y} (he : IsClosureIso c d e) :
    @Homeomorph X Y (topologization c) (topologization d) :=
  @Homeomorph.mk X Y (topologization c) (topologization d) e
    he.1.continuous_topologization he.2.continuous_topologization

/-- Evaluation of `IsClosureIso.homeomorphTopologization`. -/
@[simp] theorem IsClosureIso.homeomorphTopologization_apply {c : ClosureOperator (Set X)}
    {d : ClosureOperator (Set Y)} {e : X ≃ Y} (he : IsClosureIso c d e) (x : X) :
    he.homeomorphTopologization x = e x := rfl

end Topologization

end ClosureSys

namespace Prebasis

section NoetherianPrebasis

/-- Counterexample to Proposition 4.1 as stated in the paper: on `ℕ` with the discrete topology
(`⊥`), the family `ℬ = { ({n}ᶜ) | n : ℕ }` is a prebasis of closed sets (its complements generate
`⊥`) satisfying the descending chain condition on `ℬ`, yet `ℕ` with the discrete topology is not a
Noetherian space. -/
theorem not_noetherianSpace_discrete_nat_prebasis_wellFounded :
    let T : TopologicalSpace ℕ := ⊥
    let ℬ : Set (Set ℕ) := {S : Set ℕ | ∃ n : ℕ, S = ({n} : Set ℕ)ᶜ}
    (T = generateFrom (compl '' ℬ)) ∧
      (∀ B ∈ ℬ, @IsClosed ℕ T B) ∧
      WellFounded (fun B₁ B₂ : ℬ ↦ B₁.1 ⊂ B₂.1) ∧
      ¬ @NoetherianSpace ℕ T := by
  let T : TopologicalSpace ℕ := ⊥
  let ℬ : Set (Set ℕ) := {S : Set ℕ | ∃ n : ℕ, S = ({n} : Set ℕ)ᶜ}
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm bot_le
    intro U _
    change @IsOpen ℕ (generateFrom (compl '' ℬ)) U
    rw [← Set.biUnion_of_singleton U]
    exact @isOpen_biUnion ℕ ℕ (generateFrom (compl '' ℬ)) U (fun n ↦ {n}) fun n _ ↦
      isOpen_generateFrom_of_mem ⟨({n} : Set ℕ)ᶜ, ⟨n, rfl⟩, compl_compl _⟩
  · intro B _
    exact @isClosed_discrete ℕ T ⟨rfl⟩ B
  · refine ⟨fun B ↦ Acc.intro B fun C hCB ↦ ?_⟩
    exfalso
    rcases B with ⟨B, n, rfl⟩
    rcases C with ⟨C, m, rfl⟩
    have hsub : ({m} : Set ℕ)ᶜ ⊂ ({n} : Set ℕ)ᶜ := hCB
    have hn : n ∉ ({m} : Set ℕ)ᶜ := fun h ↦ hsub.1 h (by simp)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hn
    subst hn
    exact hsub.2 Set.Subset.rfl
  · intro hnoeth
    have hcomp : @IsCompact ℕ T Set.univ := @NoetherianSpace.isCompact ℕ T hnoeth Set.univ
    have hfin : (Set.univ : Set ℕ).Finite := @IsCompact.finite_of_discrete ℕ T _ ⟨rfl⟩ hcomp
    exact Set.infinite_univ hfin

/-- Repaired Proposition 4.1: If `ℬ : Set (Set X)` is a prebasis of closed sets of `X`
(`‹TopologicalSpace X› = generateFrom (compl '' ℬ)`) that is closed under binary intersections,
then `X` is a Noetherian space (satisfies the DCC on closed sets) if and only if `ℬ` satisfies the
DCC. -/
theorem noetherianSpace_iff_wellFoundedLT_of_prebasis_inter {X : Type*} [T : TopologicalSpace X]
    (ℬ : Set (Set X)) (hgen : T = generateFrom (compl '' ℬ))
    (hℬ_inter : ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ∩ B₂ ∈ ℬ) :
    NoetherianSpace X ↔ WellFounded (fun B₁ B₂ : ℬ ↦ B₁.1 ⊂ B₂.1) := by
  classical
  constructor
  · intro _
    have hclosed : ∀ B : ℬ, IsClosed B.1 := fun B ↦ by
      rw [← isOpen_compl_iff, hgen]
      exact isOpen_generateFrom_of_mem ⟨B.1, B.2, rfl⟩
    have hwf : WellFounded (fun A B : Closeds X ↦ A < B) := wellFounded_lt
    let f : ℬ → Closeds X := fun B ↦ ⟨B.1, hclosed B⟩
    exact Subrelation.wf (r := fun B₁ B₂ : ℬ ↦ f B₁ < f B₂) (fun h ↦ h) (InvImage.wf f hwf)
  · intro hwf
    rw [noetherianSpace_iff_isCompact]
    intro s
    refine isCompact_generateFrom hgen fun P hP hs ↦ ?_
    by_cases hP_empty : P = ∅
    · subst hP_empty
      exact ⟨∅, Set.Subset.rfl, Set.finite_empty, hs⟩
    · let ℱ : Set ℬ := {B | ∃ F : Finset (Set X), F.Nonempty ∧
        (F : Set (Set X)) ⊆ P ∧ (B.1)ᶜ = ⋃ V ∈ F, V}
      have hℱ_ne : ℱ.Nonempty := by
        obtain ⟨U₀, hU₀P⟩ := Set.nonempty_iff_ne_empty.mpr hP_empty
        obtain ⟨B₀, hB₀, hB₀eq⟩ := hP hU₀P
        refine ⟨⟨B₀, hB₀⟩, {U₀}, ⟨U₀, Finset.mem_singleton_self U₀⟩, ?_, ?_⟩
        · simpa using hU₀P
        · simp [hB₀eq]
      obtain ⟨B₀, hB₀ℱ, hB₀_min⟩ := hwf.has_min ℱ hℱ_ne
      rcases hB₀ℱ with ⟨F₀, _, hF₀P, hF₀eq⟩
      refine ⟨(F₀ : Set (Set X)), hF₀P, F₀.finite_toSet, hs.trans ?_⟩
      rw [Set.sUnion_subset_iff]
      intro U hUP
      obtain ⟨B, hB, hBeq⟩ := hP hUP
      let B' : ℬ := ⟨B₀.1 ∩ B, hℬ_inter B₀.1 B₀.2 B hB⟩
      have hB'ℱ : B' ∈ ℱ := by
        refine ⟨insert U F₀, Finset.insert_nonempty U F₀, ?_, ?_⟩
        · simp only [Finset.coe_insert, Set.insert_subset_iff]
          exact ⟨hUP, hF₀P⟩
        · change (B₀.1 ∩ B)ᶜ = ⋃ V ∈ insert U F₀, V
          rw [Set.compl_inter, hBeq, hF₀eq]
          ext x
          simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert, exists_prop]
          exact ⟨fun hx ↦ hx.elim (fun ⟨V, hVF, hxV⟩ ↦ ⟨V, Or.inr hVF, hxV⟩)
              (fun hxU ↦ ⟨U, Or.inl rfl, hxU⟩),
            fun ⟨V, hV, hxV⟩ ↦ hV.elim (fun hVU ↦ Or.inr (hVU ▸ hxV))
              (fun hVF ↦ Or.inl ⟨V, hVF, hxV⟩)⟩
      have hnotlt : ¬ (B'.1 ⊂ B₀.1) := hB₀_min B' hB'ℱ
      have hsub : B'.1 ⊆ B₀.1 := Set.inter_subset_left
      have heq : B'.1 = B₀.1 := by
        by_contra hne
        exact hnotlt ⟨hsub, fun hle ↦ hne (Set.Subset.antisymm hsub hle)⟩
      have hB₀subB : B₀.1 ⊆ B := fun x hx ↦ (heq.symm ▸ hx).2
      have hUsub : U ⊆ B₀.1ᶜ := by
        rw [← hBeq]
        exact Set.compl_subset_compl.mpr hB₀subB
      intro x hx
      have hx' : x ∈ B₀.1ᶜ := hUsub hx
      rw [hF₀eq] at hx'
      simp only [Set.mem_iUnion, exists_prop] at hx'
      rcases hx' with ⟨V, hVF, hxV⟩
      exact Set.mem_sUnion.mpr ⟨V, Finset.mem_coe.mpr hVF, hxV⟩

/-- Second part of Proposition 4.1: every Noetherian topological space has finitely many
irreducible components, every closed subset is a finite union of closed irreducible subsets, and
`Set.univ` is covered by the irreducible components. -/
theorem noetherianSpace_components_and_cover {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] :
    (irreducibleComponents X).Finite ∧
      (∀ s : Set X, IsClosed s →
        ∃ S : Set (Set X), S.Finite ∧ (∀ t ∈ S, IsClosed t) ∧
          (∀ t ∈ S, IsIrreducible t) ∧ s = ⋃₀ S) ∧
      ⋃₀ irreducibleComponents X = Set.univ :=
  ⟨NoetherianSpace.finite_irreducibleComponents,
    fun _ hs ↦ NoetherianSpace.exists_finite_set_isClosed_irreducible hs,
    sUnion_irreducibleComponents⟩

/-- Proposition 5.2: If `X` is a topological space with closed prebasis `ℬ : Set (Set X)`
(`‹TopologicalSpace X› = generateFrom (compl '' ℬ)`), then `Y : Set X` is irreducible iff `Y` is
nonempty and whenever `Y` is contained in a finite union of elements of `ℬ`, `Y` is contained in
one of them. -/
theorem isIrreducible_iff_prebasis {X : Type*} [T : TopologicalSpace X] (ℬ : Set (Set X))
    (hgen : T = generateFrom (compl '' ℬ)) {Y : Set X} :
    IsIrreducible Y ↔
      Y.Nonempty ∧ ∀ s : Finset (Set X), (∀ B ∈ s, B ∈ ℬ) → Y ⊆ ⋃ B ∈ s, B → ∃ B ∈ s, Y ⊆ B := by
  classical
  have hℬ_closed : ∀ B ∈ ℬ, IsClosed B := fun B hB ↦ by
    rw [← isOpen_compl_iff, hgen]
    exact isOpen_generateFrom_of_mem ⟨B, hB, rfl⟩
  constructor
  · intro hY
    refine ⟨hY.nonempty, fun s hs hsub ↦ ?_⟩
    exact isIrreducible_iff_sUnion_isClosed.mp hY s (fun B hB ↦ hℬ_closed B (hs B hB))
      (by simpa [Set.sUnion_eq_biUnion] using hsub)
  · rintro ⟨hne, hpre⟩
    refine ⟨hne, ?_⟩
    rw [isPreirreducible_iff_isClosed_union_isClosed]
    intro A B hAc hBc hYAB
    have hrep : ∀ C : Set X, IsClosed C →
        ∃ ℱ : Set (Finset (Set X)), (∀ F ∈ ℱ, ∀ D ∈ F, D ∈ ℬ) ∧ C = ⋂ F ∈ ℱ, ⋃ D ∈ F, D := by
      intro C hC
      rw [hgen] at hC
      exact (ClosureSys.isClosed_generateFrom_compl_iff ℬ).mp hC
    obtain ⟨ℱ, hℱℬ, rfl⟩ := hrep A hAc
    obtain ⟨𝒢, h𝒢ℬ, rfl⟩ := hrep B hBc
    by_cases hA_cov : ∀ F ∈ ℱ, ∃ D ∈ F, Y ⊆ D
    · left
      intro y hy
      simp only [Set.mem_iInter]
      intro F hF
      obtain ⟨D, hDF, hYD⟩ := hA_cov F hF
      exact Set.mem_biUnion hDF (hYD hy)
    · right
      push Not at hA_cov
      rcases hA_cov with ⟨F₀, hF₀ℱ, hF₀_not⟩
      intro y hy
      simp only [Set.mem_iInter]
      intro G hG
      have hYFG : Y ⊆ ⋃ D ∈ F₀ ∪ G, D := by
        intro z hz
        rcases hYAB hz with hzA | hzB
        · simp only [Set.mem_iInter] at hzA
          have hzF := hzA F₀ hF₀ℱ
          simp only [Set.mem_iUnion, exists_prop] at hzF
          rcases hzF with ⟨D, hDF, hzD⟩
          exact Set.mem_biUnion (Finset.mem_union_left G hDF) hzD
        · simp only [Set.mem_iInter] at hzB
          have hzG := hzB G hG
          simp only [Set.mem_iUnion, exists_prop] at hzG
          rcases hzG with ⟨D, hDG, hzD⟩
          exact Set.mem_biUnion (Finset.mem_union_right F₀ hDG) hzD
      have hFGℬ : ∀ D ∈ F₀ ∪ G, D ∈ ℬ := by
        intro D hD
        rcases Finset.mem_union.mp hD with hDF | hDG
        · exact hℱℬ F₀ hF₀ℱ D hDF
        · exact h𝒢ℬ G hG D hDG
      obtain ⟨D, hDFG, hYD⟩ := hpre (F₀ ∪ G) hFGℬ hYFG
      rcases Finset.mem_union.mp hDFG with hDF | hDG
      · exact absurd hYD (hF₀_not D hDF)
      · exact Set.mem_biUnion hDG (hYD hy)

/-- Counterexample to Proposition 5.6 as stated when closedness of the irreducible pieces is
omitted: `CofiniteTopology ℕ` is a Noetherian irreducible space, so `{Set.univ}` is an irredundant
finite decomposition into irreducibles, yet `{ {n | Even n}, {n | Odd n} }` is a second distinct
irredundant finite decomposition into (non-closed) irreducibles. -/
theorem cofinite_nat_exists_irredundant_nonclosed_irreducible_decomp :
    let E : Set (CofiniteTopology ℕ) := {n | Even (CofiniteTopology.of.symm n)}
    let O : Set (CofiniteTopology ℕ) := {n | Odd (CofiniteTopology.of.symm n)}
    NoetherianSpace (CofiniteTopology ℕ) ∧
      IsIrreducible (Set.univ : Set (CofiniteTopology ℕ)) ∧
      IsIrreducible E ∧ IsIrreducible O ∧
      E ∪ O = Set.univ ∧ ¬ E ⊆ O ∧ ¬ O ⊆ E := by
  let E : Set (CofiniteTopology ℕ) := {n | Even (CofiniteTopology.of.symm n)}
  let O : Set (CofiniteTopology ℕ) := {n | Odd (CofiniteTopology.of.symm n)}
  have hE_inf : E.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ CofiniteTopology.of (2 * k))
      (fun a b h ↦ by
        have h' := CofiniteTopology.of.injective h
        omega) (fun k ↦ ?_)
    change Even (CofiniteTopology.of.symm (CofiniteTopology.of (2 * k)))
    simp [even_two_mul k]
  have hO_inf : O.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ CofiniteTopology.of (2 * k + 1))
      (fun a b h ↦ by
        have h' := CofiniteTopology.of.injective h
        omega) (fun k ↦ ?_)
    change Odd (CofiniteTopology.of.symm (CofiniteTopology.of (2 * k + 1)))
    simp [odd_two_mul_add_one k]
  have h_inf_irr : ∀ S : Set (CofiniteTopology ℕ), S.Infinite → IsIrreducible S := by
    intro S hSinf
    refine ⟨hSinf.nonempty, ?_⟩
    rw [isPreirreducible_iff_isClosed_union_isClosed]
    intro A B hAc hBc hSAB
    rw [CofiniteTopology.isClosed_iff] at hAc hBc
    rcases hAc with rfl | hAfin
    · left; exact Set.subset_univ S
    · rcases hBc with rfl | hBfin
      · right; exact Set.subset_univ S
      · exfalso
        exact hSinf ((hAfin.union hBfin).subset hSAB)
  have huniv_inf : (Set.univ : Set (CofiniteTopology ℕ)).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := CofiniteTopology.of)
      CofiniteTopology.of.injective (fun _ ↦ Set.mem_univ _)
  refine ⟨inferInstance, h_inf_irr Set.univ huniv_inf, h_inf_irr E hE_inf,
    h_inf_irr O hO_inf, ?_, ?_, ?_⟩
  · ext n
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    exact Nat.even_or_odd (CofiniteTopology.of.symm n)
  · intro hEO
    have h0E : CofiniteTopology.of 0 ∈ E := by
      change Even (CofiniteTopology.of.symm (CofiniteTopology.of 0))
      rw [Equiv.symm_apply_apply]
      exact Even.zero
    have h0 : CofiniteTopology.of 0 ∈ O := hEO h0E
    change Odd (CofiniteTopology.of.symm (CofiniteTopology.of 0)) at h0
    rw [Equiv.symm_apply_apply] at h0
    exact Nat.not_odd_zero h0
  · intro hOE
    have h1O : CofiniteTopology.of 1 ∈ O := by
      change Odd (CofiniteTopology.of.symm (CofiniteTopology.of 1))
      rw [Equiv.symm_apply_apply]
      exact odd_one
    have h1 : CofiniteTopology.of 1 ∈ E := hOE h1O
    change Even (CofiniteTopology.of.symm (CofiniteTopology.of 1)) at h1
    rw [Equiv.symm_apply_apply] at h1
    exact Nat.not_even_one h1

/-- Repaired Proposition 5.6: In a Noetherian space `X`, every closed set `s` admits an irredundant
finite decomposition `s = ⋃₀ S` into closed irreducibles, and any two irredundant finite
decompositions of `s` into closed irreducibles coincide (with `S` equal to the maximal irreducible
subsets of `s`). See `unique_irredundant_isClosed_isIrreducible_decomp_univ` for the specialization
`s = Set.univ`. -/
theorem unique_irredundant_isClosed_isIrreducible_decomp {X : Type*}
    [TopologicalSpace X] [NoetherianSpace X] {s : Set X} (hs : IsClosed s) :
    ∃! S : Set (Set X), S.Finite ∧ (∀ t ∈ S, IsClosed t) ∧ (∀ t ∈ S, IsIrreducible t) ∧
      IsAntichain (· ⊆ ·) S ∧ s = ⋃₀ S := by
  obtain ⟨S, hSf, hSc, hSi, hSa, rfl⟩ :=
    TauCeti.exists_finite_isAntichain_irreducible_of_noetherianSpace hs
  refine ⟨S, ⟨hSf, hSc, hSi, hSa, rfl⟩, ?_⟩
  rintro T ⟨hTf, hTc, hTi, hTa, hTu⟩
  rw [TauCeti.eq_setOf_maximal_isIrreducible_of_isAntichain hSf hSc hSi hSa,
    TauCeti.eq_setOf_maximal_isIrreducible_of_isAntichain hTf hTc hTi hTa, hTu]

/-- Specialization of `unique_irredundant_isClosed_isIrreducible_decomp` at `s = Set.univ`
(Proposition 5.6): in a Noetherian space `X`, `irreducibleComponents X` is the unique irredundant
finite decomposition of `Set.univ` into closed irreducible subsets. -/
theorem unique_irredundant_isClosed_isIrreducible_decomp_univ {X : Type*}
    [TopologicalSpace X] [NoetherianSpace X] (S : Set (Set X)) :
    (S.Finite ∧ (∀ t ∈ S, IsClosed t) ∧ (∀ t ∈ S, IsIrreducible t) ∧
        IsAntichain (· ⊆ ·) S ∧ Set.univ = ⋃₀ S) ↔
      S = irreducibleComponents X := by
  have hirr : (irreducibleComponents X).Finite ∧
      (∀ t ∈ irreducibleComponents X, IsClosed t) ∧
      (∀ t ∈ irreducibleComponents X, IsIrreducible t) ∧
      IsAntichain (· ⊆ ·) (irreducibleComponents X) ∧
      Set.univ = ⋃₀ irreducibleComponents X := by
    refine ⟨NoetherianSpace.finite_irreducibleComponents, ?_, fun _ ht ↦ ht.prop, ?_,
      sUnion_irreducibleComponents.symm⟩
    · intro t ht
      rw [← closure_eq_iff_isClosed]
      exact Set.Subset.antisymm
        (ht.le_of_ge (isIrreducible_iff_closure.mpr ht.prop) subset_closure)
        subset_closure
    · intro t₁ ht₁ t₂ ht₂ hne hle
      exact hne (Set.Subset.antisymm hle (ht₁.le_of_ge ht₂.prop hle))
  obtain ⟨S₀, _, huniq⟩ := unique_irredundant_isClosed_isIrreducible_decomp (X := X) isClosed_univ
  have hS₀ : irreducibleComponents X = S₀ := huniq (irreducibleComponents X) hirr
  exact ⟨fun hS ↦ (huniq S hS).trans hS₀.symm, fun h ↦ h ▸ hirr⟩

end NoetherianPrebasis

end Prebasis

namespace ClosureSys

section Irreducibility

variable {X Y : Type*}

/-- A subset `Y ⊆ X` is irreducible in a closure operator `c` if `Y` is nonempty and whenever `Y`
is contained in a finite union of `c`-closed sets, it is contained in one of them. -/
def IsClosureIrreducible (c : ClosureOperator (Set X)) (Y : Set X) : Prop :=
  Y.Nonempty ∧ ∀ s : Finset (Set X), (∀ A ∈ s, c.IsClosed A) → Y ⊆ ⋃ A ∈ s, A → ∃ A ∈ s, Y ⊆ A

/-- Definitional equality for `IsClosureIrreducible`. -/
theorem isClosureIrreducible_def (c : ClosureOperator (Set X)) (Y : Set X) :
    IsClosureIrreducible c Y =
      (Y.Nonempty ∧ ∀ s : Finset (Set X), (∀ A ∈ s, c.IsClosed A) → Y ⊆ ⋃ A ∈ s, A →
        ∃ A ∈ s, Y ⊆ A) := rfl

/-- A subset `Y` is irreducible in a closure operator `c` iff `Y` is nonempty and cannot be covered
by a finite union of `c`-closed sets without being contained in one of them. -/
@[grind =] theorem isClosureIrreducible_iff {c : ClosureOperator (Set X)} {Y : Set X} :
    IsClosureIrreducible c Y ↔
      Y.Nonempty ∧ ∀ s : Finset (Set X), (∀ A ∈ s, c.IsClosed A) → Y ⊆ ⋃ A ∈ s, A →
        ∃ A ∈ s, Y ⊆ A := Iff.rfl

/-- Proposition 5.1: If `Y` is irreducible in `c`, then its closure `c Y` is also irreducible
in `c`. -/
theorem IsClosureIrreducible.closure {c : ClosureOperator (Set X)} {Y : Set X}
    (hY : IsClosureIrreducible c Y) : IsClosureIrreducible c (c Y) := by
  refine ⟨hY.1.mono (c.le_closure Y), fun s hs hsub ↦ ?_⟩
  obtain ⟨A, hAs, hYA⟩ := hY.2 s hs ((c.le_closure Y).trans hsub)
  exact ⟨A, hAs, (hs A hAs).closure_le_iff.mpr hYA⟩

/-- Induced subclosure operator on a subset `Y : Set X`: `A ↦ (↑) ⁻¹' c ((↑) '' A)`, whose closed
sets are preimages `Subtype.val ⁻¹' A` of `c`-closed sets `A`. -/
def subClosureOp (c : ClosureOperator (Set X)) (Y : Set X) : ClosureOperator (Set Y) :=
  ClosureOperator.ofPred (fun A ↦ (Subtype.val : Y → X) ⁻¹' c ((Subtype.val : Y → X) '' A))
    (fun A ↦ ∃ B : Set X, c.IsClosed B ∧ (Subtype.val : Y → X) ⁻¹' B = A)
    (fun A _ hx ↦ c.le_closure _ (Set.mem_image_of_mem _ hx))
    (fun A ↦ ⟨c ((Subtype.val : Y → X) '' A), c.isClosed_closure _, rfl⟩)
    (by
      rintro A B hAB ⟨C, hC, rfl⟩ x hx
      refine c.closure_min ?_ hC hx
      rintro y ⟨z, hz, rfl⟩
      exact hAB hz)

/-- Definitional equality for `subClosureOp`. -/
theorem subClosureOp_def (c : ClosureOperator (Set X)) (Y : Set X) (A : Set Y) :
    subClosureOp c Y A = (Subtype.val : Y → X) ⁻¹' c ((Subtype.val : Y → X) '' A) := rfl

/-- A subset of `Y` is closed for `subClosureOp c Y` iff it is `Subtype.val ⁻¹' B` for some
`c`-closed set `B : Set X`. -/
@[simp, grind =] theorem subClosureOp_isClosed_iff (c : ClosureOperator (Set X)) (Y : Set X)
    {A : Set Y} :
    (subClosureOp c Y).IsClosed A ↔
      ∃ B : Set X, c.IsClosed B ∧ (Subtype.val : Y → X) ⁻¹' B = A := Iff.rfl

/-- The topologization of `subClosureOp c Y` equals the subspace topology induced on `Y` from
`topologization c`. -/
theorem topologization_subClosureOp_eq_induced (c : ClosureOperator (Set X)) (Y : Set X) :
    topologization (subClosureOp c Y) =
      TopologicalSpace.induced Subtype.val (topologization c) := by
  rw [topologization_def, topologization_def, induced_generateFrom_eq]
  congr 1
  ext U
  simp only [Set.mem_image, Set.mem_ofPred_eq, subClosureOp_isClosed_iff]
  constructor
  · rintro ⟨A, ⟨B, hB, rfl⟩, rfl⟩
    exact ⟨Bᶜ, ⟨B, hB, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    exact ⟨Subtype.val ⁻¹' B, ⟨B, hB, rfl⟩, rfl⟩

/-- Proposition 5.4: A subset `Y ⊆ X` is irreducible in `c` if and only if `Set.univ : Set Y` is
irreducible in the induced subclosure operator `subClosureOp c Y`. -/
theorem isClosureIrreducible_iff_subClosureOp (c : ClosureOperator (Set X)) (Y : Set X) :
    IsClosureIrreducible c Y ↔ IsClosureIrreducible (subClosureOp c Y) Set.univ := by
  classical
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨⟨⟨hne.some, hne.some_mem⟩, trivial⟩, fun s hs hsub ↦ ?_⟩
    have hchoose : ∀ A ∈ s, ∃ B : Set X, c.IsClosed B ∧ (Subtype.val : Y → X) ⁻¹' B = A :=
      fun A hA ↦ (subClosureOp_isClosed_iff c Y).mp (hs A hA)
    choose φ hφ using hchoose
    let t : Finset (Set X) := s.attach.image (fun p ↦ φ p.1 p.2)
    have ht_closed : ∀ B ∈ t, c.IsClosed B := by
      intro B hB
      simp only [t, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hB
      rcases hB with ⟨A, hAs, rfl⟩
      exact (hφ A hAs).1
    have hYt : Y ⊆ ⋃ B ∈ t, B := by
      intro y hy
      have hy' := hsub (Set.mem_univ ⟨y, hy⟩)
      simp only [Set.mem_iUnion, exists_prop] at hy'
      rcases hy' with ⟨A, hAs, hyA⟩
      refine Set.mem_biUnion (x := φ A hAs) ?_ ?_
      · simp only [t, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists]
        exact ⟨A, hAs, rfl⟩
      · have hyA' : (⟨y, hy⟩ : Y) ∈ (Subtype.val : Y → X) ⁻¹' φ A hAs := by
          rwa [(hφ A hAs).2]
        exact hyA'
    obtain ⟨B, hBt, hYB⟩ := h t ht_closed hYt
    simp only [t, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hBt
    rcases hBt with ⟨A, hAs, rfl⟩
    refine ⟨A, hAs, fun ⟨y, hy⟩ _ ↦ ?_⟩
    rw [← (hφ A hAs).2]
    exact hYB hy
  · rintro ⟨⟨⟨y₀, hy₀⟩, _⟩, h⟩
    refine ⟨⟨y₀, hy₀⟩, fun s hs hsub ↦ ?_⟩
    let t : Finset (Set Y) := s.image (fun A ↦ (Subtype.val : Y → X) ⁻¹' A)
    have ht_closed : ∀ A ∈ t, (subClosureOp c Y).IsClosed A := by
      intro A hA
      simp only [t, Finset.mem_image] at hA
      rcases hA with ⟨B, hBs, rfl⟩
      exact ⟨B, hs B hBs, rfl⟩
    have hut : (Set.univ : Set Y) ⊆ ⋃ A ∈ t, A := by
      rintro ⟨y, hy⟩ _
      have hy' := hsub hy
      simp only [Set.mem_iUnion, exists_prop] at hy'
      rcases hy' with ⟨B, hBs, hyB⟩
      exact Set.mem_biUnion (x := (Subtype.val : Y → X) ⁻¹' B)
        (Finset.mem_image_of_mem (fun A ↦ (Subtype.val : Y → X) ⁻¹' A) hBs) hyB
    obtain ⟨A, hAt, huA⟩ := h t ht_closed hut
    simp only [t, Finset.mem_image] at hAt
    rcases hAt with ⟨B, hBs, rfl⟩
    exact ⟨B, hBs, fun y hy ↦ huA (Set.mem_univ ⟨y, hy⟩)⟩

/-- Proposition 5.5: A quasi-isomorphism `f : (X, c) → (Y, d)` preserves and reflects
closure irreducibility for any subset `Z : Set X`. -/
theorem IsQuasiIsomorphism.isClosureIrreducible_image_iff {c : ClosureOperator (Set X)}
    {d : ClosureOperator (Set Y)} {f : X → Y} (hf : IsQuasiIsomorphism c d f) (Z : Set X) :
    IsClosureIrreducible c Z ↔ IsClosureIrreducible d (f '' Z) := by
  classical
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne.image f, fun s hs hsub ↦ ?_⟩
    let t : Finset (Set X) := s.image (fun B ↦ f ⁻¹' B)
    have ht_closed : ∀ A ∈ t, c.IsClosed A := by
      intro A hA
      simp only [t, Finset.mem_image] at hA
      rcases hA with ⟨B, hBs, rfl⟩
      exact hf.isClosureMorphism.isClosed_preimage (hs B hBs)
    have hZt : Z ⊆ ⋃ A ∈ t, A := by
      intro x hx
      have hfx : f x ∈ ⋃ B ∈ s, B := hsub (Set.mem_image_of_mem f hx)
      simp only [Set.mem_iUnion, exists_prop] at hfx
      rcases hfx with ⟨B, hBs, hfxB⟩
      exact Set.mem_biUnion (x := f ⁻¹' B) (Finset.mem_image_of_mem (fun B ↦ f ⁻¹' B) hBs) hfxB
    obtain ⟨A, hAt, hZA⟩ := h t ht_closed hZt
    simp only [t, Finset.mem_image] at hAt
    rcases hAt with ⟨B, hBs, rfl⟩
    refine ⟨B, hBs, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hZA hx
  · rintro ⟨hne, h⟩
    refine ⟨?_, fun s hs hsub ↦ ?_⟩
    · obtain ⟨_, x, hx, rfl⟩ := hne
      exact ⟨x, hx⟩
    · let t : Finset (Set Y) := s.image (fun A ↦ f '' A)
      have ht_closed : ∀ B ∈ t, d.IsClosed B := by
        intro B hB
        simp only [t, Finset.mem_image] at hB
        rcases hB with ⟨A, hAs, rfl⟩
        exact hf.isClosed_image (hs A hAs)
      have hft : f '' Z ⊆ ⋃ B ∈ t, B := by
        rintro _ ⟨x, hx, rfl⟩
        have hx' := hsub hx
        simp only [Set.mem_iUnion, exists_prop] at hx'
        rcases hx' with ⟨A, hAs, hxA⟩
        exact Set.mem_biUnion (x := f '' A) (Finset.mem_image_of_mem (fun A ↦ f '' A) hAs)
          (Set.mem_image_of_mem f hxA)
      obtain ⟨B, hBt, hfB⟩ := h t ht_closed hft
      simp only [t, Finset.mem_image] at hBt
      rcases hBt with ⟨A, hAs, rfl⟩
      refine ⟨A, hAs, fun x hx ↦ ?_⟩
      have hfx : f x ∈ f '' A := hfB (Set.mem_image_of_mem f hx)
      rw [← hf.preimage_image_of_isClosed (hs A hAs)]
      exact hfx

/-- A subset `Y ⊆ X` is irreducible in the topologization `topologization c` if and only if it is
irreducible in the closure operator `c`. -/
theorem isIrreducible_topologization_iff (c : ClosureOperator (Set X)) (Y : Set X) :
    @IsIrreducible X (topologization c) Y ↔ IsClosureIrreducible c Y := by
  let _ : TopologicalSpace X := topologization c
  rw [Prebasis.isIrreducible_iff_prebasis {A : Set X | c.IsClosed A} rfl,
    isClosureIrreducible_iff]
  simp only [Set.mem_ofPred_eq]

end Irreducibility

end ClosureSys

end Papers.arxiv_2510_23647
