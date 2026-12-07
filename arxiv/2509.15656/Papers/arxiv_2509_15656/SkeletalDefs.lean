module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
C S Preenu, R S Indu, and Sijo George,
"On the structure and skeletals of principal ideal graphs of inverse semigroups",
arXiv:2509.15656v1, https://arxiv.org/abs/2509.15656v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.StructuralDecomposition.Twin

/-!
# Graph Skeletals and Skeletons: Definitions and Fundamental API

Formalizes the definitions of *skeletal*, *proper skeletal*, and *skeleton* introduced in
Section 4 (`\label{sect:skeletal}`, Definitions 4.1 and 4.4, lines 118–120 and 165–168) of
`main.tex` (C S Preenu, R S Indu, and Sijo George, "On the
structure and skeletals of principal ideal graphs of inverse semigroups", arXiv:2509.15656),
together with their characterization via upstream `SimpleGraph.IsTrueTwin`, universe-polymorphic
invariance, isomorphism invariance, connectedness preservation, and fiber degree identities.

## Main declarations

- **Core definitions**: `Papers.arxiv_2509_15656.IsSkeletalMap`,
  `Papers.arxiv_2509_15656.IsSkeletal`, `Papers.arxiv_2509_15656.IsProperSkeletalMap`,
  `Papers.arxiv_2509_15656.IsProperSkeletal`, `Papers.arxiv_2509_15656.IsSkeleton`.
- **True-twin characterization & universe invariance**:
  `Papers.arxiv_2509_15656.IsSkeletalMap.isTrueTwin_of_ne_of_eq`,
  `Papers.arxiv_2509_15656.isSkeleton_iff_forall_not_isTrueTwin`,
  `Papers.arxiv_2509_15656.IsSkeleton.not_isProperSkeletal`,
  `Papers.arxiv_2509_15656.isSkeleton_iff_forall_universe`,
  `Papers.arxiv_2509_15656.isSkeleton_iff_forall_max_universe`.
- **Functoriality, connectedness, nontrivial fibers, and fiber degrees**:
  `Papers.arxiv_2509_15656.IsSkeletalMap.id`, `Papers.arxiv_2509_15656.IsSkeletalMap.comp`,
  `Papers.arxiv_2509_15656.IsSkeletal.refl`, `Papers.arxiv_2509_15656.IsSkeletal.trans`,
  `Papers.arxiv_2509_15656.isSkeletal_iff_of_iso`,
  `Papers.arxiv_2509_15656.isSkeleton_iff_of_iso`,
  `Papers.arxiv_2509_15656.IsSkeletalMap.connected_iff`,
  `Papers.arxiv_2509_15656.IsProperSkeletalMap.iff_exists_nontrivial_fiber`,
  `Papers.arxiv_2509_15656.IsSkeletalMap.degree_eq_on_fiber`,
  `Papers.arxiv_2509_15656.IsSkeletalMap.degree_eq_fiber_sum`.

## Source correspondence

- `main.tex` (`arXiv:2509.15656`), Section 4:
  - Definition 4.1 (lines 118–120): `IsSkeletalMap`, `IsSkeletal`.
  - Definition 4.4 and proper skeletal prose (lines 165–168): `IsSkeletal.refl`,
    `IsProperSkeletalMap`, `IsProperSkeletal`, `IsSkeleton`,
    `IsProperSkeletalMap.iff_exists_nontrivial_fiber`.
-/

public section

namespace Papers.arxiv_2509_15656

open Function SimpleGraph

/-! ### 1. Skeletal, Proper Skeletal, and Skeleton Definitions -/

section Definitions

variable {V W : Type*}

/-- A map `φ : V → W` is a *skeletal map* from `G : SimpleGraph V` to `H : SimpleGraph W` if it is
surjective and for all distinct `a ≠ b : V`, `G.Adj a b ↔ φ a = φ b ∨ H.Adj (φ a) (φ b)`. -/
def IsSkeletalMap (G : SimpleGraph V) (H : SimpleGraph W) (φ : V → W) : Prop :=
  Surjective φ ∧ ∀ ⦃a b : V⦄, a ≠ b → (G.Adj a b ↔ φ a = φ b ∨ H.Adj (φ a) (φ b))

/-- Definitional expansion of `IsSkeletalMap`. -/
lemma isSkeletalMap_def (G : SimpleGraph V) (H : SimpleGraph W) (φ : V → W) :
    IsSkeletalMap G H φ =
      (Surjective φ ∧ ∀ ⦃a b : V⦄, a ≠ b → (G.Adj a b ↔ φ a = φ b ∨ H.Adj (φ a) (φ b))) := by
  rfl

/-- Equivalence unfolding `IsSkeletalMap`. -/
@[simp, grind =]
theorem isSkeletalMap_iff (G : SimpleGraph V) (H : SimpleGraph W) (φ : V → W) :
    IsSkeletalMap G H φ ↔
      Surjective φ ∧ ∀ ⦃a b : V⦄, a ≠ b → (G.Adj a b ↔ φ a = φ b ∨ H.Adj (φ a) (φ b)) := by
  rw [isSkeletalMap_def]

/-- Decidability of `IsSkeletalMap` on finite vertex types with decidable equality and
adjacency. -/
instance instDecidableIsSkeletalMap [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : V → W) : Decidable (IsSkeletalMap G H φ) :=
  decidable_of_iff' _ (isSkeletalMap_iff G H φ)

/-- A simple graph `H : SimpleGraph W` is a *skeletal* of `G : SimpleGraph V` if there exists a
skeletal map `φ : V → W` from `G` to `H`. -/
def IsSkeletal (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ φ : V → W, IsSkeletalMap G H φ

/-- Definitional expansion of `IsSkeletal`. -/
lemma isSkeletal_def (H : SimpleGraph W) (G : SimpleGraph V) :
    IsSkeletal H G = ∃ φ : V → W, IsSkeletalMap G H φ := by rfl

/-- Equivalence unfolding `IsSkeletal`. -/
@[simp, grind =]
theorem isSkeletal_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    IsSkeletal H G ↔ ∃ φ : V → W, IsSkeletalMap G H φ := by
  rw [isSkeletal_def]

/-- Decidability of `IsSkeletal` on finite vertex types with decidable equality and adjacency. -/
instance instDecidableIsSkeletal [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph W) (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    Decidable (IsSkeletal H G) :=
  decidable_of_iff' _ (isSkeletal_iff H G)

/-- A map `φ : V → W` is a *proper skeletal map* from `G` to `H` if it is a non-injective skeletal
map. -/
def IsProperSkeletalMap (G : SimpleGraph V) (H : SimpleGraph W) (φ : V → W) : Prop :=
  IsSkeletalMap G H φ ∧ ¬ Injective φ

/-- Definitional expansion of `IsProperSkeletalMap`. -/
lemma isProperSkeletalMap_def (G : SimpleGraph V) (H : SimpleGraph W) (φ : V → W) :
    IsProperSkeletalMap G H φ = (IsSkeletalMap G H φ ∧ ¬ Injective φ) := by rfl

/-- Equivalence unfolding `IsProperSkeletalMap`. -/
@[simp, grind =]
theorem isProperSkeletalMap_iff (G : SimpleGraph V) (H : SimpleGraph W) (φ : V → W) :
    IsProperSkeletalMap G H φ ↔ IsSkeletalMap G H φ ∧ ¬ Injective φ := by
  rw [isProperSkeletalMap_def]

/-- Decidability of `IsProperSkeletalMap` on finite vertex types with decidable equality and
adjacency. -/
instance instDecidableIsProperSkeletalMap [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : V → W) : Decidable (IsProperSkeletalMap G H φ) :=
  decidable_of_iff' _ (isProperSkeletalMap_iff G H φ)

/-- A simple graph `H : SimpleGraph W` is a *proper skeletal* of `G : SimpleGraph V` if there
exists a proper skeletal map from `G` to `H`. -/
def IsProperSkeletal (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ φ : V → W, IsProperSkeletalMap G H φ

/-- Definitional expansion of `IsProperSkeletal`. -/
lemma isProperSkeletal_def (H : SimpleGraph W) (G : SimpleGraph V) :
    IsProperSkeletal H G = ∃ φ : V → W, IsProperSkeletalMap G H φ := by rfl

/-- Equivalence unfolding `IsProperSkeletal`. -/
@[simp, grind =]
theorem isProperSkeletal_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    IsProperSkeletal H G ↔ ∃ φ : V → W, IsProperSkeletalMap G H φ := by
  rw [isProperSkeletal_def]

/-- Decidability of `IsProperSkeletal` on finite vertex types with decidable equality and
adjacency. -/
instance instDecidableIsProperSkeletal [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph W) (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    Decidable (IsProperSkeletal H G) :=
  decidable_of_iff' _ (isProperSkeletal_iff H G)

end Definitions

/-! ### 2. Skeleton Predicate, True-Twin Characterization, and Universe Invariance -/

section SkeletonPredicate

universe u w

/-- A simple graph `G : SimpleGraph V` over `V : Type u` is a *skeleton* if it admits no proper
skeletal over any vertex type `W : Type u`. -/
def IsSkeleton {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ ⦃W : Type u⦄ ⦃H : SimpleGraph W⦄, ¬ IsProperSkeletal H G

/-- Definitional expansion of `IsSkeleton`. -/
lemma isSkeleton_def {V : Type u} (G : SimpleGraph V) :
    IsSkeleton G = ∀ ⦃W : Type u⦄ ⦃H : SimpleGraph W⦄, ¬ IsProperSkeletal H G := by rfl

/-- Equivalence unfolding `IsSkeleton`. -/
@[simp, grind =]
theorem isSkeleton_iff {V : Type u} (G : SimpleGraph V) :
    IsSkeleton G ↔ ∀ ⦃W : Type u⦄ ⦃H : SimpleGraph W⦄, ¬ IsProperSkeletal H G := by
  rw [isSkeleton_def]

/-- Any two distinct vertices identified by a skeletal map `φ` are true twins in the domain graph.
-/
theorem IsSkeletalMap.isTrueTwin_of_ne_of_eq {V : Type*} {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {φ : V → W} (hφ : IsSkeletalMap G H φ) {a b : V} (hne : a ≠ b)
    (heq : φ a = φ b) : G.IsTrueTwin a b := by
  refine isTrueTwin_iff.mpr ⟨(hφ.2 hne).mpr (Or.inl heq), fun z hza hzb ↦ ?_⟩
  rw [hφ.2 hza.symm, hφ.2 hzb.symm, heq]

private lemma exists_properSkeletal_of_isTrueTwin_subtype {V : Type u} {G : SimpleGraph V}
    {a b : V} (htw : G.IsTrueTwin a b) :
    IsProperSkeletal (G.induce {x : V | x ≠ b}) G := by
  classical
  let S : Set V := {x : V | x ≠ b}
  let φ : V → S := fun x ↦ if hx : x = b then ⟨a, htw.ne⟩ else ⟨x, hx⟩
  have hval (x : V) : (φ x : V) = if x = b then a else x := by
    by_cases hx : x = b <;> simp [φ, hx]
  refine ⟨φ, ⟨⟨fun y ↦ ⟨y.1, ?_⟩, ?_⟩, fun hinj ↦ htw.ne (hinj ?_)⟩⟩
  · have hy : y.1 ≠ b := y.2
    exact Subtype.ext (by simp [hval, hy])
  · intro x y hxy
    change G.Adj x y ↔ φ x = φ y ∨ G.Adj (φ x : V) (φ y : V)
    rw [← Subtype.coe_inj, hval x, hval y]
    by_cases hx : x = b <;> by_cases hy : y = b
    · exact absurd (hx.trans hy.symm) hxy
    · subst hx
      by_cases hya : y = a
      · subst hya; simp [htw.adj.symm]
      · have hay : a ≠ y := fun h ↦ hya h.symm
        simp only [↓reduceIte, hy, hay, false_or]
        exact (htw.adj_iff hya hy).symm
    · subst hy
      by_cases hxa : x = a
      · subst hxa; simp [htw.adj]
      · simp only [hx, ↓reduceIte, hxa, false_or]
        exact (G.adj_comm x y).trans ((htw.adj_iff hxa hx).symm.trans (G.adj_comm a x))
    · simp only [hx, ↓reduceIte, hy, hxy, false_or]
  · exact Subtype.ext (by simp [hval, htw.ne])

private lemma not_isProperSkeletal_of_forall_not_isTrueTwin {V : Type u} {G : SimpleGraph V}
    (h : ∀ a b : V, ¬ G.IsTrueTwin a b) {W : Type w} {H : SimpleGraph W} :
    ¬ IsProperSkeletal H G := by
  rintro ⟨φ, hφ, hninj⟩
  have hex : ∃ a b : V, φ a = φ b ∧ a ≠ b := by
    by_contra! hne
    exact hninj fun a b hab ↦ hne a b hab
  obtain ⟨a, b, heq, hne⟩ := hex
  exact h a b (hφ.isTrueTwin_of_ne_of_eq hne heq)

/-- A simple graph `G` is a skeleton if and only if it contains no pair of true twins. -/
theorem isSkeleton_iff_forall_not_isTrueTwin {V : Type u} (G : SimpleGraph V) :
    IsSkeleton G ↔ ∀ a b : V, ¬ G.IsTrueTwin a b := by
  refine ⟨fun hG a b htw ↦ ?_, fun h W H ↦ not_isProperSkeletal_of_forall_not_isTrueTwin h⟩
  exact hG (exists_properSkeletal_of_isTrueTwin_subtype htw)

/-- Decidability of `IsSkeleton` on finite vertex types with decidable equality and adjacency. -/
instance instDecidableIsSkeleton {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Decidable (IsSkeleton G) :=
  decidable_of_iff' _ (isSkeleton_iff_forall_not_isTrueTwin G)

/-- A skeleton admits no proper skeletal in any target universe `Type w`. -/
theorem IsSkeleton.not_isProperSkeletal {V : Type u} {G : SimpleGraph V} (hG : IsSkeleton G)
    {W : Type w} {H : SimpleGraph W} : ¬ IsProperSkeletal H G :=
  not_isProperSkeletal_of_forall_not_isTrueTwin
    ((isSkeleton_iff_forall_not_isTrueTwin G).mp hG)

private lemma exists_properSkeletal_shrink_of_isTrueTwin {V : Type u} {G : SimpleGraph V}
    [Small.{w} V] {a b : V} (htw : G.IsTrueTwin a b) :
    ∃ (W : Type w) (H : SimpleGraph W), IsProperSkeletal H G := by
  let S : Set V := {x : V | x ≠ b}
  let e : S ≃ Shrink.{w} S := equivShrink S
  let H : SimpleGraph (Shrink.{w} S) := (G.induce S).comap e.symm
  obtain ⟨φ, hφ, hninj⟩ := exists_properSkeletal_of_isTrueTwin_subtype htw
  refine ⟨Shrink.{w} S, H, e ∘ φ, ⟨e.surjective.comp hφ.1, fun x y hxy ↦ ?_⟩, fun hinj ↦ ?_⟩
  · have heq : e (φ x) = e (φ y) ↔ φ x = φ y := e.injective.eq_iff
    have hadj : H.Adj (e (φ x)) (e (φ y)) ↔ (G.induce S).Adj (φ x) (φ y) := by simp [H]
    rw [Function.comp_apply, Function.comp_apply, heq, hadj]
    exact hφ.2 hxy
  · exact hninj (fun x y hxy ↦ hinj (congrArg e hxy))

/-- Universe-polymorphic characterization of `IsSkeleton` across any target universe `w` for which
`V` is `w`-small (automatic when `V : Type`, `Countable V`, `Finite V`, or `w = u`). -/
theorem isSkeleton_iff_forall_universe {V : Type u} (G : SimpleGraph V) [Small.{w} V] :
    IsSkeleton G ↔ ∀ ⦃W : Type w⦄ ⦃H : SimpleGraph W⦄, ¬ IsProperSkeletal H G := by
  refine ⟨fun hG W H ↦ hG.not_isProperSkeletal, fun h ↦ ?_⟩
  rw [isSkeleton_iff_forall_not_isTrueTwin]
  intro a b htw
  obtain ⟨W, H, hprop⟩ := exists_properSkeletal_shrink_of_isTrueTwin.{u, w} htw
  exact h hprop

/-- Unconditional universe-polymorphic characterization of `IsSkeleton` over any universe
`max u w` at least as large as `u`. -/
theorem isSkeleton_iff_forall_max_universe {V : Type u} (G : SimpleGraph V) :
    IsSkeleton G ↔ ∀ ⦃W : Type max u w⦄ ⦃H : SimpleGraph W⦄, ¬ IsProperSkeletal H G := by
  have hsmall : Small.{max u w} V := small_max V
  exact @isSkeleton_iff_forall_universe.{u, max u w} V G hsmall

end SkeletonPredicate

/-! ### 3. Basic Skeletal Map API, Connectedness, and Fiber Degrees -/

section BasicAPI

variable {V W X : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X} {φ : V → W}

/-- Every skeletal map is surjective. -/
theorem IsSkeletalMap.surjective (hφ : IsSkeletalMap G H φ) : Surjective φ :=
  hφ.1

/-- Adjacency characterization along a skeletal map for distinct vertices. -/
theorem IsSkeletalMap.adj_iff (hφ : IsSkeletalMap G H φ) {a b : V} (hne : a ≠ b) :
    G.Adj a b ↔ φ a = φ b ∨ H.Adj (φ a) (φ b) :=
  hφ.2 hne

/-- Distinct vertices mapped to the same vertex by a skeletal map are adjacent. -/
theorem IsSkeletalMap.adj_of_eq (hφ : IsSkeletalMap G H φ) {a b : V} (hne : a ≠ b)
    (heq : φ a = φ b) : G.Adj a b :=
  (hφ.adj_iff hne).mpr (Or.inl heq)

/-- Across distinct fibers (`φ a ≠ φ b`), a skeletal map preserves and reflects adjacency. -/
theorem IsSkeletalMap.adj_iff_of_ne (hφ : IsSkeletalMap G H φ) {a b : V} (hne : φ a ≠ φ b) :
    G.Adj a b ↔ H.Adj (φ a) (φ b) := by
  have hab : a ≠ b := fun h ↦ hne (congrArg φ h)
  rw [hφ.adj_iff hab]
  exact or_iff_right hne

/-- The identity map is a skeletal map from any graph `G` to itself. -/
theorem IsSkeletalMap.id (G : SimpleGraph V) : IsSkeletalMap G G id :=
  ⟨surjective_id, fun _ _ hab ↦ by simp [hab]⟩

/-- Composition of skeletal maps is a skeletal map. -/
theorem IsSkeletalMap.comp {ψ : W → X} (hψ : IsSkeletalMap H K ψ) (hφ : IsSkeletalMap G H φ) :
    IsSkeletalMap G K (ψ ∘ φ) := by
  refine ⟨hψ.surjective.comp hφ.surjective, fun a b hab ↦ ?_⟩
  rw [hφ.adj_iff hab]
  by_cases hpeq : φ a = φ b
  · simp [hpeq]
  · simp [hpeq, hψ.adj_iff hpeq]

/-- Every simple graph is a skeletal of itself. -/
theorem IsSkeletal.refl (G : SimpleGraph V) : IsSkeletal G G :=
  ⟨_root_.id, IsSkeletalMap.id G⟩

/-- Transitivity of the skeletal relation: if `K` is a skeletal of `H` and `H` is a skeletal of
`G`, then `K` is a skeletal of `G`. -/
theorem IsSkeletal.trans (hKH : IsSkeletal K H) (hHG : IsSkeletal H G) : IsSkeletal K G := by
  obtain ⟨ψ, hψ⟩ := hKH
  obtain ⟨φ, hφ⟩ := hHG
  exact ⟨ψ ∘ φ, hψ.comp hφ⟩

/-- Every graph isomorphism `e : G ≃g H` is a skeletal map. -/
theorem IsSkeletalMap.of_iso (e : G ≃g H) : IsSkeletalMap G H e := by
  refine ⟨e.surjective, fun a b hab ↦ ?_⟩
  have he : e a ≠ e b := e.injective.ne hab
  simp [he, e.map_adj_iff]

/-- If `G` and `H` are isomorphic, then `H` is a skeletal of `G`. -/
theorem isSkeletal_of_iso (e : G ≃g H) : IsSkeletal H G :=
  ⟨e, IsSkeletalMap.of_iso e⟩

/-- Isomorphic source graphs admit the same skeletal graphs. -/
theorem isSkeletal_iff_of_iso (e : G ≃g H) (K : SimpleGraph X) :
    IsSkeletal K G ↔ IsSkeletal K H :=
  ⟨fun hKG ↦ hKG.trans (isSkeletal_of_iso e.symm), fun hKH ↦ hKH.trans (isSkeletal_of_iso e)⟩

/-- Isomorphic target graphs are skeletals of the same graphs. -/
theorem isSkeletal_left_iff_of_iso {H₁ : SimpleGraph W} {H₂ : SimpleGraph X} (e : H₁ ≃g H₂)
    (G : SimpleGraph V) : IsSkeletal H₁ G ↔ IsSkeletal H₂ G :=
  ⟨fun h ↦ (isSkeletal_of_iso e).trans h, fun h ↦ (isSkeletal_of_iso e.symm).trans h⟩

/-- Graph isomorphisms preserve the `IsSkeleton` property. -/
theorem isSkeleton_iff_of_iso (e : G ≃g H) : IsSkeleton G ↔ IsSkeleton H := by
  rw [isSkeleton_iff_forall_not_isTrueTwin, isSkeleton_iff_forall_not_isTrueTwin]
  refine ⟨fun hG x y hxy ↦ ?_, fun hH a b hab ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    exact hG a b (e.isTrueTwin_iff.mp hxy)
  · exact hH (e a) (e b) (e.isTrueTwin_iff.mpr hab)

private lemma walk_map_reachable_of_isSkeletalMap (hφ : IsSkeletalMap G H φ)
    {u v : V} (p : G.Walk u v) : H.Reachable (φ u) (φ v) := by
  induction p with
  | nil => exact .rfl
  | cons hadj _ ih =>
    refine Reachable.trans ?_ ih
    rcases (hφ.adj_iff hadj.ne).mp hadj with heq | hadjH
    · rw [heq]
    · exact hadjH.reachable

private lemma walk_lift_reachable_of_isSkeletalMap (hφ : IsSkeletalMap G H φ)
    {w₁ w₂ : W} (q : H.Walk w₁ w₂) : ∀ x y : V, φ x = w₁ → φ y = w₂ → G.Reachable x y := by
  induction q with
  | nil =>
    intro x y hx hy
    by_cases hxy : x = y
    · subst hxy; exact .rfl
    · exact (hφ.adj_of_eq hxy (hx.trans hy.symm)).reachable
  | cons hadj _ ih =>
    intro x y hx hy
    obtain ⟨z, hz⟩ := hφ.surjective _
    have hxzH : H.Adj (φ x) (φ z) := by rwa [hx, hz]
    have hxz : G.Adj x z := (hφ.adj_iff_of_ne (H.ne_of_adj hxzH)).mpr hxzH
    exact hxz.reachable.trans (ih z y hz hy)

/-- A skeletal map preserves and reflects preconnectedness. -/
theorem IsSkeletalMap.preconnected_iff (hφ : IsSkeletalMap G H φ) :
    G.Preconnected ↔ H.Preconnected := by
  refine ⟨fun hG w₁ w₂ ↦ ?_, fun hH u v ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := hφ.surjective w₁
    obtain ⟨v, rfl⟩ := hφ.surjective w₂
    exact (hG u v).elim fun p ↦ walk_map_reachable_of_isSkeletalMap hφ p
  · exact (hH (φ u) (φ v)).elim fun q ↦ walk_lift_reachable_of_isSkeletalMap hφ q u v rfl rfl

/-- A skeletal map preserves and reflects connectedness. -/
theorem IsSkeletalMap.connected_iff (hφ : IsSkeletalMap G H φ) :
    G.Connected ↔ H.Connected := by
  rw [_root_.SimpleGraph.connected_iff, _root_.SimpleGraph.connected_iff, hφ.preconnected_iff]
  refine ⟨fun ⟨hp, ⟨v⟩⟩ ↦ ⟨hp, ⟨φ v⟩⟩, fun ⟨hp, ⟨w⟩⟩ ↦ ?_⟩
  obtain ⟨v, _⟩ := hφ.surjective w
  exact ⟨hp, ⟨v⟩⟩

/-- If `H` is a skeletal of `G`, then `G` is connected if and only if `H` is connected. -/
theorem IsSkeletal.connected_iff (h : IsSkeletal H G) : G.Connected ↔ H.Connected := by
  obtain ⟨φ, hφ⟩ := h
  exact hφ.connected_iff

/-- A skeletal map is proper if and only if some fiber `φ ⁻¹' {w}` is nontrivial (contains at least
two distinct vertices). -/
theorem IsProperSkeletalMap.iff_exists_nontrivial_fiber (G : SimpleGraph V) (H : SimpleGraph W)
    (φ : V → W) :
    IsProperSkeletalMap G H φ ↔ IsSkeletalMap G H φ ∧ ∃ w : W, (φ ⁻¹' {w}).Nontrivial := by
  rw [isProperSkeletalMap_iff, and_congr_right_iff]
  intro _
  constructor
  · intro hninj
    have hex : ∃ a b : V, φ a = φ b ∧ a ≠ b := by
      by_contra! hne
      exact hninj fun a b hab ↦ hne a b hab
    obtain ⟨a, b, heq, hne⟩ := hex
    exact ⟨φ a, a, rfl, b, heq.symm, hne⟩
  · rintro ⟨w, a, ha, b, hb, hne⟩ hinj
    exact hne (hinj (ha.trans hb.symm))

/-- A given skeletal map is proper if and only if it has a nontrivial fiber. -/
theorem IsSkeletalMap.isProperSkeletalMap_iff_exists_nontrivial_fiber (hφ : IsSkeletalMap G H φ) :
    IsProperSkeletalMap G H φ ↔ ∃ w : W, (φ ⁻¹' {w}).Nontrivial := by
  rw [IsProperSkeletalMap.iff_exists_nontrivial_fiber, and_iff_right hφ]

/-- Vertices in the same fiber of a skeletal map have the same degree in `G`. -/
theorem IsSkeletalMap.degree_eq_on_fiber [Fintype V] [DecidableRel G.Adj]
    (hφ : IsSkeletalMap G H φ) {x y : V} (hxy : φ x = φ y) :
    G.degree x = G.degree y := by
  classical
  by_cases heq : x = y
  · subst heq; rfl
  · have htw : G.IsTrueTwin x y := hφ.isTrueTwin_of_ne_of_eq heq hxy
    have hins := (isTrueTwin_iff_insert_neighborFinset_eq.mp htw).2
    have hcard := congrArg Finset.card hins
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self y),
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard
    omega

/-- Exact degree formula along a skeletal map `φ : V → W`: the degree of `x ∈ φ ⁻¹' {v}` equals
`|φ ⁻¹' {v}| - 1` plus the sum of cardinalities of fibers `φ ⁻¹' {u}` over neighbors `u` of `v`
in `H`. -/
theorem IsSkeletalMap.degree_eq_fiber_sum [Fintype V] [DecidableRel G.Adj]
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj] (hφ : IsSkeletalMap G H φ)
    {x : V} {v : W} (hxv : φ x = v) :
    G.degree x = ((Finset.univ.filter fun z ↦ φ z = v).card - 1) +
      ∑ u ∈ H.neighborFinset v, (Finset.univ.filter fun z ↦ φ z = u).card := by
  classical
  let F : W → Finset V := fun u ↦ Finset.univ.filter fun z ↦ φ z = u
  have hxF : x ∈ F v := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv⟩
  have hpart : G.neighborFinset x = (F v).erase x ∪ (H.neighborFinset v).biUnion F := by
    ext z
    simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_erase, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, F]
    constructor
    · intro hxz
      rcases (hφ.adj_iff (G.ne_of_adj hxz)).mp hxz with heq | hadj
      · exact Or.inl ⟨(G.ne_of_adj hxz).symm, heq.symm.trans hxv⟩
      · exact Or.inr ⟨φ z, by rwa [← hxv], rfl⟩
    · rintro (⟨hzx, hzv⟩ | ⟨u, huv, hzu⟩)
      · exact hφ.adj_of_eq hzx.symm (hxv.trans hzv.symm)
      · have hne : φ x ≠ φ z := by rw [hxv, hzu]; exact H.ne_of_adj huv
        exact (hφ.adj_iff_of_ne hne).mpr (by rwa [hxv, hzu])
  have hdisj : Disjoint ((F v).erase x) ((H.neighborFinset v).biUnion F) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, F] at hz1
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_neighborFinset, F] at hz2
    obtain ⟨u, huv, hzu⟩ := hz2
    rw [hz1.2] at hzu
    exact H.ne_of_adj huv hzu
  have hdisj_bi : Set.PairwiseDisjoint ↑(H.neighborFinset v) F := by
    intro u₁ _ u₂ _ hu
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hz1 hz2
    exact hu (hz1.symm.trans hz2)
  rw [← card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_erase_of_mem hxF, Finset.card_biUnion hdisj_bi]

end BasicAPI

end Papers.arxiv_2509_15656
