module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lü, "The Coase Theorem and Ideal
   Exchanges", arXiv:2504.11484 (v6), https://arxiv.org/abs/2504.11484v6. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Defs.PartialOrder

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# Foundations of Coasean Bargaining and Ideal Exchanges

Formalization of Section 3 of Daniel Lü, *"The Coase Theorem and Ideal Exchanges"*
(`arXiv:2504.11484v6`), under standard Lean axioms.

## Main declarations

- **Ownership & distributions**: `IsWellDefinedOwnership`, `HasNoUnclaimedResources`,
  `IsDistribution`, `Distribution`, `Distribution.equivFun`, `Distribution.card_eq`.
- **Rational preferences**: `IsAsymmetricPref`, `IsTransitivePref`, `LiteralIsCompletePref`,
  `not_isAsymmetricPref_and_literalIsCompletePref`, `IsCompletePref`, `IsRationalPref`,
  `rankPref`, `isRationalPref_rankPref`, `ExchangeEconomy`.
- **Bilateral trading**: `IsBeneficialSwap`, `swapBundles`, `isDistribution_swapBundles`,
  `LiteralDoubleCoincidence`, `DoubleCoincidence`, `BilateralStagnation`, `IsBilateralProcess`,
  `exists_isBilateralProcess_of_isDistribution`,
  `exists_literalDoubleCoincidence_not_doubleCoincidence`.
- **Pareto optimality**: `projectionFn`, `existsUnique_projectionFn`, `StrictlyPrefersDist`,
  `IsParetoOptimal`, `LiteralUnrestrictedParetoOptimal`,
  `exists_isParetoOptimal_not_literalUnrestricted`, `AgentBundle`,
  `isParetoOptimal_iff_isEfficient`, `ExchangeEconomy.isParetoOptimal_iff_isEfficient`.

## Source correspondence

Anchored to Section 3 of
`The_Coase_Theorem_And_Ideal_Exchanges.tex` (`arXiv:2504.11484v6`):

- **(A1)–(A2)**:
  `IsWellDefinedOwnership`, `HasNoUnclaimedResources`.
- **Definition 3.1**: `IsDistribution`, `Distribution`, `Distribution.equivFun`,
  `Distribution.card_eq`.
- **(B1)–(B3)**:
  `IsAsymmetricPref`, `IsTransitivePref`, `LiteralIsCompletePref`,
  `not_isAsymmetricPref_and_literalIsCompletePref`, `IsCompletePref`, `IsRationalPref`,
  `rankPref`, `isRationalPref_rankPref`, `ExchangeEconomy`.
- **(C1)–(C2)**:
  `IsBeneficialSwap`, `swapBundles`, `isDistribution_swapBundles`, `LiteralDoubleCoincidence`,
  `DoubleCoincidence`, `BilateralStagnation`, `IsBilateralProcess`,
  `exists_isBilateralProcess_of_isDistribution`,
  `exists_literalDoubleCoincidence_not_doubleCoincidence`.
- **Definitions 3.2–3.4**: `projectionFn`, `existsUnique_projectionFn`, `StrictlyPrefersDist`,
  `IsParetoOptimal`, `LiteralUnrestrictedParetoOptimal`,
  `exists_isParetoOptimal_not_literalUnrestricted`, `AgentBundle`,
  `isParetoOptimal_iff_isEfficient`, `ExchangeEconomy.isParetoOptimal_iff_isEfficient`.

## Formalization Notes

1. **Completeness on equal bundles in (B3)**: The literal formula omits `X ≠ Y`, forcing
   `(∅, ∅) ∈ W a` and contradicting (B1) whenever `A` is nonempty
   (`not_isAsymmetricPref_and_literalIsCompletePref`). Restricting to `X ≠ Y` (`IsCompletePref`)
   yields strict total orders (`IsRationalPref`), matching the prose and `rankPref`.
2. **Consequent and frame preservation in (C1)**: `LiteralDoubleCoincidence` existentially
   quantifies a fresh pair of agents and bundles without requiring `IsBeneficialSwap` or
   third-party bundle invariance (`DoubleCoincidence`), permitting stagnation despite an available
   beneficial swap (`exists_literalDoubleCoincidence_not_doubleCoincidence`).
3. **Partition constraint in Definition 3.4**: The symbolic display omits `IsDistribution K'`
   (`LiteralUnrestrictedParetoOptimal`). On nonempty resources where agents prefer larger bundles,
   an efficient distribution is dominated by the infeasible constant assignment giving all
   resources to every agent (`exists_isParetoOptimal_not_literalUnrestricted`). `IsParetoOptimal`
   restricts alternatives to `IsDistribution K'`, matching `Multiobjective.IsEfficient`.
-/

@[expose] public section

namespace Papers.arxiv_2504_11484

/-! ### Ownership and resource distributions -/

section Distributions

variable {A R : Type*}

/-- Well-defined ownership rights: distinct agents hold pairwise disjoint bundles at all times. -/
def IsWellDefinedOwnership (I : ℕ → A → Set R) : Prop :=
  ∀ t : ℕ, ∀ a b : A, a ≠ b → Disjoint (I t a) (I t b)
/-- Definitional equality for `IsWellDefinedOwnership`. -/
theorem isWellDefinedOwnership_def (I : ℕ → A → Set R) :
    IsWellDefinedOwnership I = (∀ t : ℕ, ∀ a b : A, a ≠ b → Disjoint (I t a) (I t b)) := rfl
/-- Logical characterization of `IsWellDefinedOwnership`. -/
theorem isWellDefinedOwnership_iff {I : ℕ → A → Set R} :
    IsWellDefinedOwnership I ↔ ∀ t : ℕ, ∀ a b : A, a ≠ b → Disjoint (I t a) (I t b) := Iff.rfl

/-- Absence of unclaimed resources: at every time step, all bundles cover `Set.univ`. -/
def HasNoUnclaimedResources (I : ℕ → A → Set R) : Prop :=
  ∀ t : ℕ, (⋃ a : A, I t a) = Set.univ
/-- Definitional equality for `HasNoUnclaimedResources`. -/
theorem hasNoUnclaimedResources_def (I : ℕ → A → Set R) :
    HasNoUnclaimedResources I = (∀ t : ℕ, (⋃ a : A, I t a) = Set.univ) := rfl
/-- Logical characterization of `HasNoUnclaimedResources`. -/
theorem hasNoUnclaimedResources_iff {I : ℕ → A → Set R} :
    HasNoUnclaimedResources I ↔ ∀ t : ℕ, (⋃ a : A, I t a) = Set.univ := Iff.rfl

/-- Static resource distribution predicate: bundles are pairwise disjoint and cover `Set.univ`. -/
def IsDistribution (K : A → Set R) : Prop :=
  (∀ a b : A, a ≠ b → Disjoint (K a) (K b)) ∧ (⋃ a : A, K a) = Set.univ
/-- Definitional equality for `IsDistribution`. -/
theorem isDistribution_def (K : A → Set R) :
    IsDistribution K =
      ((∀ a b : A, a ≠ b → Disjoint (K a) (K b)) ∧ (⋃ a : A, K a) = Set.univ) := rfl
/-- Logical characterization of `IsDistribution`. -/
theorem isDistribution_iff {K : A → Set R} :
    IsDistribution K ↔
      (∀ a b : A, a ≠ b → Disjoint (K a) (K b)) ∧ (⋃ a : A, K a) = Set.univ := Iff.rfl

/-- Every resource belongs to a unique agent's bundle under `IsDistribution`. -/
theorem IsDistribution.existsUnique_owner {K : A → Set R} (hK : IsDistribution K) (r : R) :
    ∃! a : A, r ∈ K a := by
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hK.2 ▸ Set.mem_univ r)
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  by_contra hba
  exact Set.disjoint_left.mp (hK.1 b a hba) hb ha

/-- Equivalence between timewise ownership/covering and every time slice being a distribution. -/
theorem isWellDefinedOwnership_and_hasNoUnclaimedResources_iff (I : ℕ → A → Set R) :
    IsWellDefinedOwnership I ∧ HasNoUnclaimedResources I ↔ ∀ t : ℕ, IsDistribution (I t) :=
  ⟨fun ⟨h1, h2⟩ t ↦ ⟨h1 t, h2 t⟩, fun h ↦ ⟨fun t ↦ (h t).1, fun t ↦ (h t).2⟩⟩

/-- Bundled resource distribution partitioning `R` among agents in `A`. -/
@[ext]
structure Distribution (A R : Type*) where
  /-- The bundle of resources assigned to each agent. -/
  toFun : A → Set R
  /-- Distinct agents receive disjoint bundles. -/
  disjoint' : ∀ a b : A, a ≠ b → Disjoint (toFun a) (toFun b)
  /-- All resources are assigned to some agent. -/
  cover' : (⋃ a : A, toFun a) = Set.univ

/-- Function coercion instance for `Distribution`. -/
instance : FunLike (Distribution A R) A (Set R) where
  coe := Distribution.toFun
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr

/-- Underlying function of a `Distribution` equals its `FunLike` coercion. -/
@[simp]
theorem Distribution.toFun_eq_coe (K : Distribution A R) : K.toFun = K := rfl
/-- Beta reduction for `Distribution.mk`. -/
@[simp]
theorem Distribution.coe_mk (f : A → Set R)
    (hd : ∀ a b : A, a ≠ b → Disjoint (f a) (f b)) (hc : (⋃ a : A, f a) = Set.univ) :
    ((⟨f, hd, hc⟩ : Distribution A R) : A → Set R) = f := rfl
/-- Pairwise disjointness of bundles for a `Distribution`. -/
theorem Distribution.disjoint (K : Distribution A R) {a b : A} (hab : a ≠ b) :
    Disjoint (K a) (K b) := K.disjoint' a b hab
/-- Covering union of bundles for a `Distribution`. -/
theorem Distribution.iUnion_eq_univ (K : Distribution A R) : (⋃ a : A, K a) = Set.univ := K.cover'
/-- Coercion of a `Distribution` satisfies `IsDistribution`. -/
theorem Distribution.isDistribution (K : Distribution A R) : IsDistribution K :=
  ⟨K.disjoint', K.cover'⟩
/-- Constructs a bundled `Distribution` from an allocation satisfying `IsDistribution`. -/
def Distribution.ofIsDistribution (K : A → Set R) (hK : IsDistribution K) :
    Distribution A R := ⟨K, hK.1, hK.2⟩
/-- Coercion of `Distribution.ofIsDistribution` equals the underlying function. -/
@[simp]
theorem Distribution.coe_ofIsDistribution (K : A → Set R) (hK : IsDistribution K) :
    (Distribution.ofIsDistribution K hK : A → Set R) = K := rfl
/-- Every resource belongs to a unique agent's bundle in a `Distribution`. -/
theorem Distribution.existsUnique_owner (K : Distribution A R) (r : R) : ∃! a : A, r ∈ K a :=
  K.isDistribution.existsUnique_owner r
/-- The unique agent holding resource `r` in distribution `K`. -/
noncomputable def Distribution.owner (K : Distribution A R) (r : R) : A :=
  (K.existsUnique_owner r).choose
/-- Characterization of bundle membership via `Distribution.owner`. -/
@[simp]
theorem Distribution.mem_owner_iff (K : Distribution A R) {r : R} {a : A} :
    r ∈ K a ↔ K.owner r = a := by
  have hspec := (K.existsUnique_owner r).choose_spec
  exact ⟨fun hr ↦ (hspec.2 a hr).symm, fun ha ↦ ha ▸ hspec.1⟩

/-- Equivalence between distributions `Distribution A R` and owner maps `R → A`. -/
noncomputable def Distribution.equivFun : Distribution A R ≃ (R → A) where
  toFun K r := K.owner r
  invFun f :=
    { toFun := fun a ↦ {r : R | f r = a}
      disjoint' := fun _ _ hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.symm.trans hb)
      cover' := Set.eq_univ_of_forall fun r ↦ Set.mem_iUnion.mpr ⟨f r, rfl⟩ }
  left_inv K := DFunLike.ext _ K fun _ ↦ Set.ext fun _ ↦ K.mem_owner_iff.symm
  right_inv _ := funext fun _ ↦ (Distribution.mem_owner_iff _).mp rfl
/-- Evaluation of `Distribution.equivFun`. -/
@[simp]
theorem Distribution.equivFun_apply (K : Distribution A R) (r : R) :
    Distribution.equivFun K r = K.owner r := rfl
/-- Evaluation of the inverse of `Distribution.equivFun`. -/
@[simp]
theorem Distribution.equivFun_symm_apply (f : R → A) (a : A) :
    Distribution.equivFun.symm f a = {r : R | f r = a} := rfl

/-- Constant distribution assigning every resource to a single designated agent `a₀`. -/
def Distribution.const (a₀ : A) : Distribution A R where
  toFun := fun a ↦ Set.ofPred fun (_ : R) ↦ a = a₀
  disjoint' := fun _ _ hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.trans hb.symm)
  cover' := Set.eq_univ_of_forall fun _ ↦ Set.mem_iUnion.mpr ⟨a₀, rfl⟩

/-- Nonemptiness of `Distribution A R` whenever `A` is nonempty. -/
instance [Nonempty A] : Nonempty (Distribution A R) := ⟨Distribution.const (Classical.arbitrary A)⟩
/-- Finiteness of `Distribution A R` when both `A` and `R` are finite. -/
instance [Finite A] [Finite R] : Finite (Distribution A R) :=
  Finite.of_equiv (R → A) Distribution.equivFun.symm
/-- `Fintype` instance for `Distribution A R` when both `A` and `R` are `Fintype`. -/
noncomputable instance [Fintype A] [Fintype R] : Fintype (Distribution A R) := by
  classical exact Fintype.ofEquiv (R → A) Distribution.equivFun.symm

/-- Cardinality formula `|Distribution A R| = |A| ^ |R|` for finite agent and resource sets. -/
theorem Distribution.card_eq [Fintype A] [Fintype R] :
    Fintype.card (Distribution A R) = Fintype.card A ^ Fintype.card R := by
  classical rw [Fintype.card_congr Distribution.equivFun, Fintype.card_fun]

end Distributions

/-! ### Rational preference relations and exchange economies -/

section Preferences

variable {A R : Type*}

/-- Strict preference asymmetry: if `(X, Y) ∈ W a` then `(Y, X) ∉ W a`. -/
def IsAsymmetricPref (W : A → Set (Set R × Set R)) : Prop :=
  ∀ a : A, ∀ X Y : Set R, (X, Y) ∈ W a → (Y, X) ∉ W a
/-- Definitional equality for `IsAsymmetricPref`. -/
theorem isAsymmetricPref_def (W : A → Set (Set R × Set R)) :
    IsAsymmetricPref W = (∀ a : A, ∀ X Y : Set R, (X, Y) ∈ W a → (Y, X) ∉ W a) := rfl
/-- Logical characterization of `IsAsymmetricPref`. -/
theorem isAsymmetricPref_iff {W : A → Set (Set R × Set R)} :
    IsAsymmetricPref W ↔ ∀ a : A, ∀ X Y : Set R, (X, Y) ∈ W a → (Y, X) ∉ W a := Iff.rfl

/-- Strict preference transitivity: if `(X, Y) ∈ W a` and `(Y, Z) ∈ W a`, then `(X, Z) ∈ W a`. -/
def IsTransitivePref (W : A → Set (Set R × Set R)) : Prop :=
  ∀ a : A, ∀ X Y Z : Set R, (X, Y) ∈ W a → (Y, Z) ∈ W a → (X, Z) ∈ W a
/-- Definitional equality for `IsTransitivePref`. -/
theorem isTransitivePref_def (W : A → Set (Set R × Set R)) :
    IsTransitivePref W =
      (∀ a : A, ∀ X Y Z : Set R, (X, Y) ∈ W a → (Y, Z) ∈ W a → (X, Z) ∈ W a) := rfl
/-- Logical characterization of `IsTransitivePref`. -/
theorem isTransitivePref_iff {W : A → Set (Set R × Set R)} :
    IsTransitivePref W ↔
      ∀ a : A, ∀ X Y Z : Set R, (X, Y) ∈ W a → (Y, Z) ∈ W a → (X, Z) ∈ W a := Iff.rfl

/-- Unqualified completeness over all bundle pairs `(X, Y)` without requiring `X ≠ Y`. -/
def LiteralIsCompletePref (W : A → Set (Set R × Set R)) : Prop :=
  ∀ a : A, ∀ X Y : Set R, (X, Y) ∈ W a ∨ (Y, X) ∈ W a
/-- Definitional equality for `LiteralIsCompletePref`. -/
theorem literalIsCompletePref_def (W : A → Set (Set R × Set R)) :
    LiteralIsCompletePref W = (∀ a : A, ∀ X Y : Set R, (X, Y) ∈ W a ∨ (Y, X) ∈ W a) := rfl
/-- Logical characterization of `LiteralIsCompletePref`. -/
theorem literalIsCompletePref_iff {W : A → Set (Set R × Set R)} :
    LiteralIsCompletePref W ↔ ∀ a : A, ∀ X Y : Set R, (X, Y) ∈ W a ∨ (Y, X) ∈ W a := Iff.rfl

/-- Asymmetry and unqualified completeness are jointly inconsistent whenever `A` is nonempty. -/
theorem not_isAsymmetricPref_and_literalIsCompletePref [Nonempty A]
    (W : A → Set (Set R × Set R)) : ¬ (IsAsymmetricPref W ∧ LiteralIsCompletePref W) := by
  rintro ⟨hasym, hcomp⟩
  obtain ⟨a⟩ := ‹Nonempty A›
  rcases hcomp a ∅ ∅ with h | h <;> exact hasym a ∅ ∅ h h

/-- Strict preference completeness on distinct bundles: `X ≠ Y → (X, Y) ∈ W a ∨ (Y, X) ∈ W a`. -/
def IsCompletePref (W : A → Set (Set R × Set R)) : Prop :=
  ∀ a : A, ∀ X Y : Set R, X ≠ Y → (X, Y) ∈ W a ∨ (Y, X) ∈ W a
/-- Definitional equality for `IsCompletePref`. -/
theorem isCompletePref_def (W : A → Set (Set R × Set R)) :
    IsCompletePref W = (∀ a : A, ∀ X Y : Set R, X ≠ Y → (X, Y) ∈ W a ∨ (Y, X) ∈ W a) := rfl
/-- Logical characterization of `IsCompletePref`. -/
theorem isCompletePref_iff {W : A → Set (Set R × Set R)} :
    IsCompletePref W ↔ ∀ a : A, ∀ X Y : Set R, X ≠ Y → (X, Y) ∈ W a ∨ (Y, X) ∈ W a := Iff.rfl

/-- Rational preference profile: asymmetric, transitive, and complete on distinct bundles. -/
def IsRationalPref (W : A → Set (Set R × Set R)) : Prop :=
  IsAsymmetricPref W ∧ IsTransitivePref W ∧ IsCompletePref W
/-- Definitional equality for `IsRationalPref`. -/
theorem isRationalPref_def (W : A → Set (Set R × Set R)) :
    IsRationalPref W = (IsAsymmetricPref W ∧ IsTransitivePref W ∧ IsCompletePref W) := rfl
/-- Logical characterization of `IsRationalPref`. -/
theorem isRationalPref_iff {W : A → Set (Set R × Set R)} :
    IsRationalPref W ↔ IsAsymmetricPref W ∧ IsTransitivePref W ∧ IsCompletePref W := Iff.rfl

/-- Asymmetry projection for `IsRationalPref`. -/
theorem IsRationalPref.asymm {W : A → Set (Set R × Set R)} (hW : IsRationalPref W)
    {a : A} {X Y : Set R} (h : (X, Y) ∈ W a) : (Y, X) ∉ W a := hW.1 a X Y h
/-- Irreflexivity for `IsRationalPref`. -/
theorem IsRationalPref.irrefl {W : A → Set (Set R × Set R)} (hW : IsRationalPref W)
    (a : A) (X : Set R) : (X, X) ∉ W a := fun h ↦ hW.asymm h h
/-- Transitivity projection for `IsRationalPref`. -/
theorem IsRationalPref.trans {W : A → Set (Set R × Set R)} (hW : IsRationalPref W)
    {a : A} {X Y Z : Set R} (hXY : (X, Y) ∈ W a) (hYZ : (Y, Z) ∈ W a) : (X, Z) ∈ W a :=
  hW.2.1 a X Y Z hXY hYZ
/-- Completeness projection for `IsRationalPref`. -/
theorem IsRationalPref.complete {W : A → Set (Set R × Set R)} (hW : IsRationalPref W)
    {a : A} {X Y : Set R} (hne : X ≠ Y) : (X, Y) ∈ W a ∨ (Y, X) ∈ W a := hW.2.2 a X Y hne

/-- Trichotomy for `IsRationalPref`. -/
theorem IsRationalPref.trichotomous {W : A → Set (Set R × Set R)} (hW : IsRationalPref W)
    (a : A) (X Y : Set R) : (X, Y) ∈ W a ∨ X = Y ∨ (Y, X) ∈ W a :=
  if h : X = Y then Or.inr (Or.inl h)
  else (hW.complete h).elim Or.inl (Or.inr ∘ Or.inr)

/-- Negated strict preference equivalence under `IsRationalPref`. -/
theorem IsRationalPref.notMem_iff_eq_or_mem {W : A → Set (Set R × Set R)}
    (hW : IsRationalPref W) {a : A} {X Y : Set R} :
    (Y, X) ∉ W a ↔ X = Y ∨ (X, Y) ∈ W a := by
  refine ⟨fun hnot ↦ ?_, fun hor hYX ↦
    hor.elim (fun h ↦ hW.irrefl a X (h ▸ hYX)) (fun hXY ↦ hW.asymm hXY hYX)⟩
  rcases hW.trichotomous a X Y with hXY | rfl | hYX
  · exact Or.inr hXY
  · exact Or.inl rfl
  · exact False.elim (hnot hYX)

/-- Strict preference relation induced by a rank map `rank : A → Set R → ℕ`. -/
def rankPref (rank : A → Set R → ℕ) (a : A) : Set (Set R × Set R) :=
  {p : Set R × Set R | rank a p.1 < rank a p.2}
/-- Definitional equality for `rankPref`. -/
theorem rankPref_def (rank : A → Set R → ℕ) (a : A) :
    rankPref rank a = {p : Set R × Set R | rank a p.1 < rank a p.2} := rfl
/-- Membership characterization for `rankPref`. -/
@[simp, grind =]
theorem mem_rankPref_iff (rank : A → Set R → ℕ) (a : A) (X Y : Set R) :
    (X, Y) ∈ rankPref rank a ↔ rank a X < rank a Y := Iff.rfl

/-- Any family of injective rank maps induces a rational preference profile. -/
theorem isRationalPref_rankPref (rank : A → Set R → ℕ)
    (hrank : ∀ a : A, Function.Injective (rank a)) : IsRationalPref (rankPref rank) :=
  ⟨fun _ _ _ hXY hYX ↦ lt_asymm ((mem_rankPref_iff _ _ _ _).mp hXY) hYX,
   fun _ _ _ _ hXY hYZ ↦ lt_trans ((mem_rankPref_iff _ _ _ _).mp hXY) hYZ,
   fun a _ _ hne ↦ lt_or_gt_of_ne fun h ↦ hne (hrank a h)⟩

/-- An exchange economy bundling a strict preference profile `pref` and its rationality proof. -/
@[ext]
structure ExchangeEconomy (A R : Type*) where
  /-- Strict preference relation on bundle pairs for each agent. -/
  pref : A → Set (Set R × Set R)
  /-- Rationality of each agent's strict preference relation. -/
  rational : IsRationalPref pref

/-- Asymmetry of preferences in an `ExchangeEconomy`. -/
theorem ExchangeEconomy.asymm (E : ExchangeEconomy A R) {a : A} {X Y : Set R}
    (h : (X, Y) ∈ E.pref a) : (Y, X) ∉ E.pref a := E.rational.asymm h
/-- Irreflexivity of preferences in an `ExchangeEconomy`. -/
theorem ExchangeEconomy.irrefl (E : ExchangeEconomy A R) (a : A) (X : Set R) :
    (X, X) ∉ E.pref a := E.rational.irrefl a X
/-- Transitivity of preferences in an `ExchangeEconomy`. -/
theorem ExchangeEconomy.trans (E : ExchangeEconomy A R) {a : A} {X Y Z : Set R}
    (hXY : (X, Y) ∈ E.pref a) (hYZ : (Y, Z) ∈ E.pref a) : (X, Z) ∈ E.pref a :=
  E.rational.trans hXY hYZ
/-- Negated preference equivalence in an `ExchangeEconomy`. -/
theorem ExchangeEconomy.notMem_iff_eq_or_mem (E : ExchangeEconomy A R) {a : A} {X Y : Set R} :
    (Y, X) ∉ E.pref a ↔ X = Y ∨ (X, Y) ∈ E.pref a := E.rational.notMem_iff_eq_or_mem

/-- Constructs an `ExchangeEconomy` from injective rank maps `rank : A → Set R → ℕ`. -/
def ExchangeEconomy.ofRank (rank : A → Set R → ℕ)
    (hrank : ∀ a : A, Function.Injective (rank a)) : ExchangeEconomy A R where
  pref := rankPref rank
  rational := isRationalPref_rankPref rank hrank
/-- Preference relation of `ExchangeEconomy.ofRank`. -/
@[simp]
theorem ExchangeEconomy.ofRank_pref (rank : A → Set R → ℕ)
    (hrank : ∀ a : A, Function.Injective (rank a)) :
    (ExchangeEconomy.ofRank rank hrank).pref = rankPref rank := rfl

/-- Every agent type `A` and finite resource type `R` admit a rational `ExchangeEconomy`. -/
noncomputable instance [Finite R] : Nonempty (ExchangeEconomy A R) := by
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set R)
  exact ⟨ExchangeEconomy.ofRank (fun _ X ↦ (e X).val) fun _ _ _ h ↦ e.injective (Fin.ext h)⟩

end Preferences

/-! ### Bilateral trading dynamics -/

section BilateralTrading

variable {A R : Type*}

/-- Mutually beneficial bilateral swap between distinct agents `a ≠ b` exchanging `R₁ ⊆ K a`
for `R₂ ⊆ K b`. -/
def IsBeneficialSwap (W : A → Set (Set R × Set R)) (K : A → Set R)
    (a b : A) (R₁ R₂ : Set R) : Prop :=
  a ≠ b ∧ (R₁, R₂) ∈ W a ∧ (R₂, R₁) ∈ W b ∧ R₁ ⊆ K a ∧ R₂ ⊆ K b ∧
    (K a, (K a \ R₁) ∪ R₂) ∈ W a ∧ (K b, (K b \ R₂) ∪ R₁) ∈ W b
/-- Definitional equality for `IsBeneficialSwap`. -/
theorem isBeneficialSwap_def (W : A → Set (Set R × Set R)) (K : A → Set R)
    (a b : A) (R₁ R₂ : Set R) : IsBeneficialSwap W K a b R₁ R₂ = (a ≠ b ∧
      (R₁, R₂) ∈ W a ∧ (R₂, R₁) ∈ W b ∧ R₁ ⊆ K a ∧ R₂ ⊆ K b ∧
      (K a, (K a \ R₁) ∪ R₂) ∈ W a ∧ (K b, (K b \ R₂) ∪ R₁) ∈ W b) := rfl
/-- Logical characterization of `IsBeneficialSwap`. -/
theorem isBeneficialSwap_iff {W : A → Set (Set R × Set R)} {K : A → Set R}
    {a b : A} {R₁ R₂ : Set R} : IsBeneficialSwap W K a b R₁ R₂ ↔ (a ≠ b ∧
      (R₁, R₂) ∈ W a ∧ (R₂, R₁) ∈ W b ∧ R₁ ⊆ K a ∧ R₂ ⊆ K b ∧
      (K a, (K a \ R₁) ∪ R₂) ∈ W a ∧ (K b, (K b \ R₂) ∪ R₁) ∈ W b) := Iff.rfl

/-- Symmetry of `IsBeneficialSwap` in the two trading parties. -/
theorem IsBeneficialSwap.symm {W : A → Set (Set R × Set R)} {K : A → Set R}
    {a b : A} {R₁ R₂ : Set R} (h : IsBeneficialSwap W K a b R₁ R₂) :
    IsBeneficialSwap W K b a R₂ R₁ :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2, h.2.2.2.2.2.1⟩

/-- Updated resource allocation obtained from `K` when `a` and `b` swap `R₁` for `R₂`. -/
noncomputable def swapBundles (K : A → Set R) (a b : A) (R₁ R₂ : Set R) (c : A) : Set R := by
  classical
  exact if c = a then (K a \ R₁) ∪ R₂ else if c = b then (K b \ R₂) ∪ R₁ else K c

/-- Value of `swapBundles` on the first trading agent `a`. -/
@[simp]
theorem swapBundles_apply_left (K : A → Set R) (a b : A) (R₁ R₂ : Set R) :
    swapBundles K a b R₁ R₂ a = (K a \ R₁) ∪ R₂ := by classical simp [swapBundles]
/-- Value of `swapBundles` on the second trading agent `b` when `a ≠ b`. -/
@[simp]
theorem swapBundles_apply_right (K : A → Set R) {a b : A} (hab : a ≠ b) (R₁ R₂ : Set R) :
    swapBundles K a b R₁ R₂ b = (K b \ R₂) ∪ R₁ := by classical simp [swapBundles, hab.symm]
/-- Value of `swapBundles` on any non-participating agent `c`. -/
@[simp]
theorem swapBundles_apply_ne (K : A → Set R) {a b c : A}
    (hca : c ≠ a) (hcb : c ≠ b) (R₁ R₂ : Set R) : swapBundles K a b R₁ R₂ c = K c := by
  classical simp [swapBundles, hca, hcb]

private theorem swapBundles_subset_union (K : A → Set R) {a b : A}
    (hab : a ≠ b) {R₁ R₂ : Set R} (hR₁ : R₁ ⊆ K a) (hR₂ : R₂ ⊆ K b) (c : A) :
    swapBundles K a b R₁ R₂ c ⊆ K a ∪ K b ∪ K c := by
  by_cases hca : c = a
  · rw [hca, swapBundles_apply_left]
    exact fun _ h ↦ h.elim (fun h' ↦ Or.inl (Or.inl h'.1)) (fun h' ↦ Or.inl (Or.inr (hR₂ h')))
  · by_cases hcb : c = b
    · rw [hcb, swapBundles_apply_right K hab]
      exact fun _ h ↦ h.elim (fun h' ↦ Or.inl (Or.inr h'.1)) (fun h' ↦ Or.inl (Or.inl (hR₁ h')))
    · rw [swapBundles_apply_ne K hca hcb]; exact fun _ hr ↦ Or.inr hr

private theorem disjoint_swapBundles_pair {K : A → Set R} (hK : IsDistribution K)
    {a b : A} (hab : a ≠ b) {R₁ R₂ : Set R} (hR₁ : R₁ ⊆ K a) (hR₂ : R₂ ⊆ K b) :
    Disjoint ((K a \ R₁) ∪ R₂) ((K b \ R₂) ∪ R₁) := by
  rw [Set.disjoint_left]; intro r hra hrb
  rcases hra with ⟨ha, hnot₁⟩ | hr₂ <;> rcases hrb with ⟨hb, hnot₂⟩ | hr₁
  · exact Set.disjoint_left.mp (hK.1 a b hab) ha hb
  · exact hnot₁ hr₁
  · exact hnot₂ hr₂
  · exact Set.disjoint_left.mp (hK.1 a b hab) (hR₁ hr₁) (hR₂ hr₂)

/-- Swapping sub-bundles `R₁ ⊆ K a` and `R₂ ⊆ K b` between distinct agents preserves
`IsDistribution`. -/
theorem isDistribution_swapBundles {K : A → Set R} (hK : IsDistribution K)
    {a b : A} (hab : a ≠ b) {R₁ R₂ : Set R} (hR₁ : R₁ ⊆ K a) (hR₂ : R₂ ⊆ K b) :
    IsDistribution (swapBundles K a b R₁ R₂) := by
  refine ⟨fun c d hcd ↦ ?_, Set.eq_univ_of_forall fun r ↦ ?_⟩
  · by_cases hca : c = a
    · rw [hca, swapBundles_apply_left]
      by_cases hdb : d = b
      · rw [hdb, swapBundles_apply_right K hab]; exact disjoint_swapBundles_pair hK hab hR₁ hR₂
      · rw [swapBundles_apply_ne K (hca ▸ hcd.symm) hdb, Set.disjoint_left]
        rintro r (⟨ha, _⟩ | hr₂) hrd
        · exact Set.disjoint_left.mp (hK.1 a d (hca ▸ hcd)) ha hrd
        · exact Set.disjoint_left.mp (hK.1 b d (Ne.symm hdb)) (hR₂ hr₂) hrd
    · by_cases hcb : c = b
      · rw [hcb, swapBundles_apply_right K hab]
        by_cases hda : d = a
        · rw [hda, swapBundles_apply_left]; exact disjoint_swapBundles_pair hK hab.symm hR₂ hR₁
        · rw [swapBundles_apply_ne K hda (hcb ▸ hcd.symm), Set.disjoint_left]
          rintro r (⟨hb, _⟩ | hr₁) hrd
          · exact Set.disjoint_left.mp (hK.1 b d (hcb ▸ hcd)) hb hrd
          · exact Set.disjoint_left.mp (hK.1 a d (Ne.symm hda)) (hR₁ hr₁) hrd
      · rw [swapBundles_apply_ne K hca hcb, Set.disjoint_left]
        intro r hrc hrd
        rcases swapBundles_subset_union K hab hR₁ hR₂ d hrd with (hra | hrb) | hrd'
        · exact Set.disjoint_left.mp (hK.1 c a hca) hrc hra
        · exact Set.disjoint_left.mp (hK.1 c b hcb) hrc hrb
        · exact Set.disjoint_left.mp (hK.1 c d hcd) hrc hrd'
  · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hK.2 ▸ Set.mem_univ r)
    by_cases hca : c = a
    · by_cases hr₁ : r ∈ R₁
      · exact Set.mem_iUnion.mpr ⟨b, by rw [swapBundles_apply_right K hab]; exact Or.inr hr₁⟩
      · exact Set.mem_iUnion.mpr ⟨a, by rw [swapBundles_apply_left]; exact Or.inl ⟨hca ▸ hc, hr₁⟩⟩
    · by_cases hcb : c = b
      · by_cases hr₂ : r ∈ R₂
        · exact Set.mem_iUnion.mpr ⟨a, by rw [swapBundles_apply_left]; exact Or.inr hr₂⟩
        · exact Set.mem_iUnion.mpr
            ⟨b, by rw [swapBundles_apply_right K hab]; exact Or.inl ⟨hcb ▸ hc, hr₂⟩⟩
      · exact Set.mem_iUnion.mpr ⟨c, by rw [swapBundles_apply_ne K hca hcb]; exact hc⟩

/-- Unqualified double-coincidence condition where the consequent existentially quantifies a fresh
pair of distinct agents and swapped bundles without requiring mutual benefit or frame invariance. -/
def LiteralDoubleCoincidence (W : A → Set (Set R × Set R)) (I : ℕ → A → Set R) : Prop :=
  ∀ t : ℕ,
    (∃ a b : A, a ≠ b ∧ ∃ R₁ R₂ : Set R,
      (((R₁, R₂) ∈ W a ∧ (R₂, R₁) ∈ W b) ∧ (R₁ ⊆ I t a ∧ R₂ ⊆ I t b)) ∧
      ((I t a, (I t a \ R₁) ∪ R₂) ∈ W a ∧ (I t b, (I t b \ R₂) ∪ R₁) ∈ W b)) →
    ∃ a b : A, a ≠ b ∧ ∃ R₁ R₂ : Set R,
      I (t + 1) a = (I t a \ R₁) ∪ R₂ ∧ I (t + 1) b = (I t b \ R₂) ∪ R₁
/-- Definitional equality for `LiteralDoubleCoincidence`. -/
theorem literalDoubleCoincidence_def (W : A → Set (Set R × Set R)) (I : ℕ → A → Set R) :
    LiteralDoubleCoincidence W I = (∀ t : ℕ, (∃ a b : A, a ≠ b ∧ ∃ R₁ R₂ : Set R,
      (((R₁, R₂) ∈ W a ∧ (R₂, R₁) ∈ W b) ∧ (R₁ ⊆ I t a ∧ R₂ ⊆ I t b)) ∧
      ((I t a, (I t a \ R₁) ∪ R₂) ∈ W a ∧ (I t b, (I t b \ R₂) ∪ R₁) ∈ W b)) →
      ∃ a b : A, a ≠ b ∧ ∃ R₁ R₂ : Set R,
        I (t + 1) a = (I t a \ R₁) ∪ R₂ ∧ I (t + 1) b = (I t b \ R₂) ∪ R₁) := rfl
/-- Logical characterization of `LiteralDoubleCoincidence`. -/
theorem literalDoubleCoincidence_iff {W : A → Set (Set R × Set R)} {I : ℕ → A → Set R} :
    LiteralDoubleCoincidence W I ↔ (∀ t : ℕ, (∃ a b : A, a ≠ b ∧ ∃ R₁ R₂ : Set R,
      (((R₁, R₂) ∈ W a ∧ (R₂, R₁) ∈ W b) ∧ (R₁ ⊆ I t a ∧ R₂ ⊆ I t b)) ∧
      ((I t a, (I t a \ R₁) ∪ R₂) ∈ W a ∧ (I t b, (I t b \ R₂) ∪ R₁) ∈ W b)) →
      ∃ a b : A, a ≠ b ∧ ∃ R₁ R₂ : Set R,
        I (t + 1) a = (I t a \ R₁) ∪ R₂ ∧ I (t + 1) b = (I t b \ R₂) ∪ R₁) := Iff.rfl

/-- Double coincidence of wants: whenever a mutually beneficial swap exists at step `t`, some
mutually beneficial swap is executed at step `t + 1` while non-participants keep their bundles. -/
def DoubleCoincidence (W : A → Set (Set R × Set R)) (I : ℕ → A → Set R) : Prop :=
  ∀ t : ℕ, (∃ a b : A, ∃ R₁ R₂ : Set R, IsBeneficialSwap W (I t) a b R₁ R₂) →
    ∃ a b : A, ∃ R₁ R₂ : Set R, IsBeneficialSwap W (I t) a b R₁ R₂ ∧
      I (t + 1) a = (I t a \ R₁) ∪ R₂ ∧ I (t + 1) b = (I t b \ R₂) ∪ R₁ ∧
      ∀ c : A, c ≠ a → c ≠ b → I (t + 1) c = I t c
/-- Definitional equality for `DoubleCoincidence`. -/
theorem doubleCoincidence_def (W : A → Set (Set R × Set R)) (I : ℕ → A → Set R) :
    DoubleCoincidence W I = (∀ t : ℕ,
      (∃ a b : A, ∃ R₁ R₂ : Set R, IsBeneficialSwap W (I t) a b R₁ R₂) →
      ∃ a b : A, ∃ R₁ R₂ : Set R, IsBeneficialSwap W (I t) a b R₁ R₂ ∧
        I (t + 1) a = (I t a \ R₁) ∪ R₂ ∧ I (t + 1) b = (I t b \ R₂) ∪ R₁ ∧
        ∀ c : A, c ≠ a → c ≠ b → I (t + 1) c = I t c) := rfl
/-- Logical characterization of `DoubleCoincidence`. -/
theorem doubleCoincidence_iff {W : A → Set (Set R × Set R)} {I : ℕ → A → Set R} :
    DoubleCoincidence W I ↔ (∀ t : ℕ,
      (∃ a b : A, ∃ R₁ R₂ : Set R, IsBeneficialSwap W (I t) a b R₁ R₂) →
      ∃ a b : A, ∃ R₁ R₂ : Set R, IsBeneficialSwap W (I t) a b R₁ R₂ ∧
        I (t + 1) a = (I t a \ R₁) ∪ R₂ ∧ I (t + 1) b = (I t b \ R₂) ∪ R₁ ∧
        ∀ c : A, c ≠ a → c ≠ b → I (t + 1) c = I t c) := Iff.rfl

/-- `DoubleCoincidence` implies `LiteralDoubleCoincidence`. -/
theorem DoubleCoincidence.literal {W : A → Set (Set R × Set R)} {I : ℕ → A → Set R}
    (h : DoubleCoincidence W I) : LiteralDoubleCoincidence W I := by
  intro t ⟨a, b, hab, R₁, R₂, h1, h2⟩
  obtain ⟨a', b', R₁', R₂', hswap, ha', hb', _⟩ :=
    h t ⟨a, b, R₁, R₂, hab, h1.1.1, h1.1.2, h1.2.1, h1.2.2, h2.1, h2.2⟩
  exact ⟨a', b', hswap.1, R₁', R₂', ha', hb'⟩

/-- Bilateral stagnation: if no pair of distinct agents has a mutually beneficial swap at step `t`,
then every agent's bundle remains unchanged at step `t + 1`. -/
def BilateralStagnation (W : A → Set (Set R × Set R)) (I : ℕ → A → Set R) : Prop :=
  ∀ t : ℕ,
    (∀ a b : A, a ≠ b → ∀ R₁ R₂ : Set R,
      (((R₁, R₂) ∉ W a ∨ (R₂, R₁) ∉ W b) ∨ (¬ R₁ ⊆ I t a ∨ ¬ R₂ ⊆ I t b)) ∨
      ((I t a, (I t a \ R₁) ∪ R₂) ∉ W a ∨ (I t b, (I t b \ R₂) ∪ R₁) ∉ W b)) →
    ∀ a : A, I (t + 1) a = I t a
/-- Definitional equality for `BilateralStagnation`. -/
theorem bilateralStagnation_def (W : A → Set (Set R × Set R)) (I : ℕ → A → Set R) :
    BilateralStagnation W I = (∀ t : ℕ, (∀ a b : A, a ≠ b → ∀ R₁ R₂ : Set R,
      (((R₁, R₂) ∉ W a ∨ (R₂, R₁) ∉ W b) ∨ (¬ R₁ ⊆ I t a ∨ ¬ R₂ ⊆ I t b)) ∨
      ((I t a, (I t a \ R₁) ∪ R₂) ∉ W a ∨ (I t b, (I t b \ R₂) ∪ R₁) ∉ W b)) →
      ∀ a : A, I (t + 1) a = I t a) := rfl

/-- Characterization of `BilateralStagnation` in terms of `IsBeneficialSwap`. -/
theorem bilateralStagnation_iff (W : A → Set (Set R × Set R)) (I : ℕ → A → Set R) :
    BilateralStagnation W I ↔
      ∀ t : ℕ, (∀ a b : A, ∀ R₁ R₂ : Set R, ¬ IsBeneficialSwap W (I t) a b R₁ R₂) →
        I (t + 1) = I t := by
  refine forall_congr' fun t ↦ ?_
  have hcond :
      (∀ a b : A, a ≠ b → ∀ R₁ R₂ : Set R,
        (((R₁, R₂) ∉ W a ∨ (R₂, R₁) ∉ W b) ∨ (¬ R₁ ⊆ I t a ∨ ¬ R₂ ⊆ I t b)) ∨
        ((I t a, (I t a \ R₁) ∪ R₂) ∉ W a ∨ (I t b, (I t b \ R₂) ∪ R₁) ∉ W b)) ↔
      (∀ a b : A, ∀ R₁ R₂ : Set R, ¬ IsBeneficialSwap W (I t) a b R₁ R₂) := by
    simp only [isBeneficialSwap_iff]
    refine ⟨fun h a b R₁ R₂ ⟨hab, h1, h2, h3, h4, h5, h6⟩ ↦ ?_, fun h a b hab R₁ R₂ ↦ ?_⟩
    · rcases h a b hab R₁ R₂ with ((h' | h') | (h' | h')) | (h' | h') <;> exact h' ‹_›
    · by_contra! hnot
      exact h a b R₁ R₂ ⟨hab, hnot.1.1.1, hnot.1.1.2, hnot.1.2.1, hnot.1.2.2, hnot.2.1, hnot.2.2⟩
  rw [hcond, funext_iff]

/-- Complete bilateral bargaining process combining well-defined ownership, absence of unclaimed
resources, double coincidence of wants, and bilateral stagnation. -/
def IsBilateralProcess (W : A → Set (Set R × Set R)) (I : ℕ → A → Set R) : Prop :=
  IsWellDefinedOwnership I ∧ HasNoUnclaimedResources I ∧
    DoubleCoincidence W I ∧ BilateralStagnation W I
/-- Definitional equality for `IsBilateralProcess`. -/
theorem isBilateralProcess_def (W : A → Set (Set R × Set R)) (I : ℕ → A → Set R) :
    IsBilateralProcess W I = (IsWellDefinedOwnership I ∧ HasNoUnclaimedResources I ∧
      DoubleCoincidence W I ∧ BilateralStagnation W I) := rfl
/-- Logical characterization of `IsBilateralProcess`. -/
theorem isBilateralProcess_iff {W : A → Set (Set R × Set R)} {I : ℕ → A → Set R} :
    IsBilateralProcess W I ↔ IsWellDefinedOwnership I ∧ HasNoUnclaimedResources I ∧
      DoubleCoincidence W I ∧ BilateralStagnation W I := Iff.rfl

/-- Every time slice of a bilateral process is a valid distribution. -/
theorem IsBilateralProcess.isDistribution {W : A → Set (Set R × Set R)} {I : ℕ → A → Set R}
    (hI : IsBilateralProcess W I) (t : ℕ) : IsDistribution (I t) := ⟨hI.1 t, hI.2.1 t⟩

/-- One-step dichotomy for a bilateral process: either the allocation stagnates or it executes a
mutually beneficial bilateral swap. -/
theorem IsBilateralProcess.step_cases {W : A → Set (Set R × Set R)} {I : ℕ → A → Set R}
    (hI : IsBilateralProcess W I) (t : ℕ) :
    I (t + 1) = I t ∨
      ∃ a b : A, ∃ R₁ R₂ : Set R,
        IsBeneficialSwap W (I t) a b R₁ R₂ ∧ I (t + 1) = swapBundles (I t) a b R₁ R₂ := by
  by_cases hex : ∃ a b : A, ∃ R₁ R₂ : Set R, IsBeneficialSwap W (I t) a b R₁ R₂
  · obtain ⟨a, b, R₁, R₂, hswap, ha, hb, hc⟩ := hI.2.2.1 t hex
    refine Or.inr ⟨a, b, R₁, R₂, hswap, funext fun c ↦ ?_⟩
    by_cases hca : c = a
    · rw [hca, ha, swapBundles_apply_left]
    · by_cases hcb : c = b
      · rw [hcb, hb, swapBundles_apply_right (I t) hswap.1]
      · rw [hc c hca hcb, swapBundles_apply_ne (I t) hca hcb]
  · push Not at hex; exact Or.inl ((bilateralStagnation_iff W I).mp hI.2.2.2 t hex)

/-- Monotonicity of individual bundles along a bilateral process: at every step, each agent either
retains the exact same bundle or moves to a strictly preferred one. -/
theorem IsBilateralProcess.monotone_step {W : A → Set (Set R × Set R)} {I : ℕ → A → Set R}
    (hI : IsBilateralProcess W I) (t : ℕ) (c : A) :
    I (t + 1) c = I t c ∨ (I t c, I (t + 1) c) ∈ W c := by
  rcases hI.step_cases t with hstag | ⟨a, b, R₁, R₂, hswap, heq⟩
  · exact Or.inl (congrFun hstag c)
  · rw [heq]
    by_cases hca : c = a
    · rw [hca, swapBundles_apply_left]; exact Or.inr hswap.2.2.2.2.2.1
    · by_cases hcb : c = b
      · rw [hcb, swapBundles_apply_right (I t) hswap.1]; exact Or.inr hswap.2.2.2.2.2.2
      · rw [swapBundles_apply_ne (I t) hca hcb]; exact Or.inl rfl

private noncomputable def stepBilateral
    (W : A → Set (Set R × Set R)) (K : A → Set R) : A → Set R := by
  classical
  exact if h : ∃ a b : A, ∃ R₁ R₂ : Set R, IsBeneficialSwap W K a b R₁ R₂ then
    swapBundles K h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
      h.choose_spec.choose_spec.choose_spec.choose
  else K

private theorem isDistribution_stepBilateral
    (W : A → Set (Set R × Set R)) {K : A → Set R} (hK : IsDistribution K) :
    IsDistribution (stepBilateral W K) := by
  dsimp only [stepBilateral]; split_ifs with h
  · have hswap := h.choose_spec.choose_spec.choose_spec.choose_spec
    exact isDistribution_swapBundles hK hswap.1 hswap.2.2.2.1 hswap.2.2.2.2.1
  · exact hK

/-- Existence of a bilateral bargaining process starting from any initial distribution `I₀`. -/
theorem exists_isBilateralProcess_of_isDistribution
    (W : A → Set (Set R × Set R)) (I₀ : A → Set R) (hI₀ : IsDistribution I₀) :
    ∃ I : ℕ → A → Set R, I 0 = I₀ ∧ IsBilateralProcess W I := by
  let I : ℕ → A → Set R := Nat.rec I₀ (fun _ K ↦ stepBilateral W K)
  have hIdist : ∀ t : ℕ, IsDistribution (I t) :=
    Nat.rec hI₀ (fun _ ih ↦ isDistribution_stepBilateral W ih)
  obtain ⟨hown, hunclaim⟩ := (isWellDefinedOwnership_and_hasNoUnclaimedResources_iff I).mpr hIdist
  refine ⟨I, rfl, hown, hunclaim, fun t hex ↦ ?_, (bilateralStagnation_iff W I).mpr fun t hno ↦ ?_⟩
  · change ∃ a b : A, ∃ R₁ R₂ : Set R, IsBeneficialSwap W (I t) a b R₁ R₂ ∧
      stepBilateral W (I t) a = (I t a \ R₁) ∪ R₂ ∧
      stepBilateral W (I t) b = (I t b \ R₂) ∪ R₁ ∧
      ∀ c : A, c ≠ a → c ≠ b → stepBilateral W (I t) c = I t c
    have hstep : ∃ a b : A, ∃ R₁ R₂ : Set R, IsBeneficialSwap W (I t) a b R₁ R₂ ∧
        stepBilateral W (I t) = swapBundles (I t) a b R₁ R₂ := by
      dsimp only [stepBilateral]; split_ifs
      exact ⟨_, _, _, _, hex.choose_spec.choose_spec.choose_spec.choose_spec, rfl⟩
    obtain ⟨a, b, R₁, R₂, hswap, heq⟩ := hstep
    rw [heq]
    exact ⟨a, b, R₁, R₂, hswap, swapBundles_apply_left (I t) a b R₁ R₂,
      swapBundles_apply_right (I t) hswap.1 R₁ R₂,
      fun c hca hcb ↦ swapBundles_apply_ne (I t) hca hcb R₁ R₂⟩
  · change stepBilateral W (I t) = I t
    dsimp only [stepBilateral]; split_ifs with h
    · obtain ⟨a, b, R₁, R₂, hswap⟩ := h; exact False.elim (hno a b R₁ R₂ hswap)
    · rfl

/-- Witness showing that `LiteralDoubleCoincidence` and `BilateralStagnation` can hold jointly
with rational preferences and valid distributions on an economy where `DoubleCoincidence` fails
due to a stagnant mutually beneficial trade. -/
theorem exists_literalDoubleCoincidence_not_doubleCoincidence :
    ∃ (E : ExchangeEconomy (Fin 2) (Fin 2)) (I : ℕ → Fin 2 → Set (Fin 2)),
      IsWellDefinedOwnership I ∧ HasNoUnclaimedResources I ∧
        LiteralDoubleCoincidence E.pref I ∧ BilateralStagnation E.pref I ∧
        ¬ DoubleCoincidence E.pref I := by
  classical
  let rank : Fin 2 → Set (Fin 2) → ℕ := fun a X ↦
    if a = 0 then (if (1 : Fin 2) ∈ X then 2 else 0) + (if (0 : Fin 2) ∈ X then 1 else 0)
    else (if (0 : Fin 2) ∈ X then 2 else 0) + (if (1 : Fin 2) ∈ X then 1 else 0)
  have hrank : ∀ a : Fin 2, Function.Injective (rank a) := by
    intro a X Y hXY; ext x
    fin_cases a <;>
      by_cases h1X : (1 : Fin 2) ∈ X <;> by_cases h0X : (0 : Fin 2) ∈ X <;>
      by_cases h1Y : (1 : Fin 2) ∈ Y <;> by_cases h0Y : (0 : Fin 2) ∈ Y <;>
      fin_cases x <;> simp_all [rank]
  let E := ExchangeEconomy.ofRank rank hrank
  let I : ℕ → Fin 2 → Set (Fin 2) := fun _ a ↦ {a}
  refine ⟨E, I, fun _ a b hab ↦ Set.disjoint_singleton.mpr hab,
    fun _ ↦ Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, rfl⟩,
    fun t _ ↦ ⟨0, 1, by decide, ∅, ∅, by simp [I], by simp [I]⟩,
    fun t _ a ↦ rfl, fun hDC ↦ ?_⟩
  have hswap : IsBeneficialSwap E.pref (I 0) 0 1 {0} {1} := by
    refine ⟨by decide, by simp [E, rank], by simp [E, rank], fun _ h ↦ h, fun _ h ↦ h, ?_, ?_⟩
    · have heq : (I 0 0 \ ({0} : Set (Fin 2))) ∪ {1} = {1} := by simp [I]
      rw [heq]; simp [E, I, rank]
    · have heq : (I 0 1 \ ({1} : Set (Fin 2))) ∪ {0} = {0} := by simp [I]
      rw [heq]; simp [E, I, rank]
  obtain ⟨a, b, R₁, R₂, hswap', ha, _⟩ := hDC 0 ⟨0, 1, {0}, {1}, hswap⟩
  have himp := hswap'.2.2.2.2.2.1; rw [← ha] at himp; exact E.irrefl a (I 0 a) himp

end BilateralTrading

/-! ### Distributional preferences and Pareto optimality -/

section ParetoOptimality

variable {A R : Type*}

/-- Bundle projection function associated with a resource distribution `K`. -/
def projectionFn (K : A → Set R) : A → Set R := K
/-- Definitional equality for `projectionFn`. -/
theorem projectionFn_def (K : A → Set R) : projectionFn K = K := rfl
/-- Application of `projectionFn`. -/
@[simp]
theorem projectionFn_apply (K : A → Set R) (a : A) : projectionFn K a = K a := rfl

/-- Existence and uniqueness of the projection function `f` satisfying `f a = α ↔ K a = α`. -/
theorem existsUnique_projectionFn (K : A → Set R) :
    ∃! f : A → Set R, ∀ a : A, ∀ α : Set R, f a = α ↔ K a = α :=
  ⟨projectionFn K, fun _ _ ↦ Iff.rfl, fun _ hf ↦ funext fun a ↦ (hf a (K a)).mpr rfl⟩

/-- Strict distributional preference: agent `a` strictly prefers `K₂` over `K₁`. -/
def StrictlyPrefersDist (W : A → Set (Set R × Set R))
    (K₁ K₂ : A → Set R) (a : A) : Prop := (K₁ a, K₂ a) ∈ W a
/-- Definitional equality for `StrictlyPrefersDist`. -/
theorem strictlyPrefersDist_def (W : A → Set (Set R × Set R)) (K₁ K₂ : A → Set R) (a : A) :
    StrictlyPrefersDist W K₁ K₂ a = ((K₁ a, K₂ a) ∈ W a) := rfl
/-- Logical characterization of `StrictlyPrefersDist`. -/
@[simp, grind =]
theorem strictlyPrefersDist_iff (W : A → Set (Set R × Set R)) (K₁ K₂ : A → Set R) (a : A) :
    StrictlyPrefersDist W K₁ K₂ a ↔ (K₁ a, K₂ a) ∈ W a := Iff.rfl

/-- Pareto optimality of `K`: for every alternative distribution `K' ≠ K` with `IsDistribution K'`,
if some agent `a` strictly prefers `K'` over `K`, some `b ≠ a` strictly prefers `K` over `K'`. -/
def IsParetoOptimal (W : A → Set (Set R × Set R)) (K : A → Set R) : Prop :=
  ∀ K' : A → Set R, IsDistribution K' → K' ≠ K →
    ∀ a : A, (K a, K' a) ∈ W a → ∃ b : A, b ≠ a ∧ (K' b, K b) ∈ W b
/-- Definitional equality for `IsParetoOptimal`. -/
theorem isParetoOptimal_def (W : A → Set (Set R × Set R)) (K : A → Set R) :
    IsParetoOptimal W K = (∀ K' : A → Set R, IsDistribution K' → K' ≠ K →
      ∀ a : A, (K a, K' a) ∈ W a → ∃ b : A, b ≠ a ∧ (K' b, K b) ∈ W b) := rfl
/-- Logical characterization of `IsParetoOptimal`. -/
theorem isParetoOptimal_iff {W : A → Set (Set R × Set R)} {K : A → Set R} :
    IsParetoOptimal W K ↔ ∀ K' : A → Set R, IsDistribution K' → K' ≠ K →
      ∀ a : A, (K a, K' a) ∈ W a → ∃ b : A, b ≠ a ∧ (K' b, K b) ∈ W b := Iff.rfl

/-- Unrestricted Pareto optimality quantifying over arbitrary maps `K' : A → Set R` without
requiring `IsDistribution K'`. -/
def LiteralUnrestrictedParetoOptimal (W : A → Set (Set R × Set R)) (K : A → Set R) : Prop :=
  ∀ K' : A → Set R, K' ≠ K →
    ∀ a : A, (K a, K' a) ∈ W a → ∃ b : A, b ≠ a ∧ (K' b, K b) ∈ W b
/-- Definitional equality for `LiteralUnrestrictedParetoOptimal`. -/
theorem literalUnrestrictedParetoOptimal_def (W : A → Set (Set R × Set R)) (K : A → Set R) :
    LiteralUnrestrictedParetoOptimal W K = (∀ K' : A → Set R, K' ≠ K →
      ∀ a : A, (K a, K' a) ∈ W a → ∃ b : A, b ≠ a ∧ (K' b, K b) ∈ W b) := rfl
/-- Logical characterization of `LiteralUnrestrictedParetoOptimal`. -/
theorem literalUnrestrictedParetoOptimal_iff {W : A → Set (Set R × Set R)} {K : A → Set R} :
    LiteralUnrestrictedParetoOptimal W K ↔ (∀ K' : A → Set R, K' ≠ K →
      ∀ a : A, (K a, K' a) ∈ W a → ∃ b : A, b ≠ a ∧ (K' b, K b) ∈ W b) := Iff.rfl

/-- Unrestricted Pareto optimality implies `IsParetoOptimal`. -/
theorem LiteralUnrestrictedParetoOptimal.isParetoOptimal {W : A → Set (Set R × Set R)}
    {K : A → Set R} (h : LiteralUnrestrictedParetoOptimal W K) : IsParetoOptimal W K :=
  fun K' _ hne a ha ↦ h K' hne a ha

/-- Witness showing that a valid Pareto optimal distribution need not satisfy
`LiteralUnrestrictedParetoOptimal` when overlapping resource assignments are permitted. -/
theorem exists_isParetoOptimal_not_literalUnrestricted :
    ∃ (E : ExchangeEconomy (Fin 2) (Fin 1)) (K : Fin 2 → Set (Fin 1)),
      IsDistribution K ∧ IsParetoOptimal E.pref K ∧
        ¬ LiteralUnrestrictedParetoOptimal E.pref K := by
  classical
  let rank : Fin 2 → Set (Fin 1) → ℕ := fun _ X ↦ if (0 : Fin 1) ∈ X then 1 else 0
  have hrank : ∀ a : Fin 2, Function.Injective (rank a) := by
    intro _ X Y hXY; ext x; fin_cases x
    by_cases hX : (0 : Fin 1) ∈ X <;> by_cases hY : (0 : Fin 1) ∈ Y <;> simp_all [rank]
  let E := ExchangeEconomy.ofRank rank hrank
  let K : Fin 2 → Set (Fin 1) := fun a ↦ Set.ofPred fun (_ : Fin 1) ↦ a = 0
  refine ⟨E, K, ⟨fun a b hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.trans hb.symm),
    Set.eq_univ_of_forall fun _ ↦ Set.mem_iUnion.mpr ⟨0, rfl⟩⟩, ?_, fun hLit ↦ ?_⟩
  · intro K' hK' _ a ha
    have ha0 : a ≠ 0 := by
      rintro rfl; have h0 : (0 : Fin 1) ∈ K 0 := rfl
      by_cases h0' : (0 : Fin 1) ∈ K' 0 <;> simp [E, rank, h0, h0'] at ha
    have ha1 : a = 1 := by fin_cases a <;> simp_all
    rw [ha1] at ha
    have h1not : (0 : Fin 1) ∉ K 1 := by simp [K]
    have h1in : (0 : Fin 1) ∈ K' 1 := by by_contra hnot; simp [E, rank, h1not, hnot] at ha
    have h0not : (0 : Fin 1) ∉ K' 0 := Set.disjoint_right.mp (hK'.1 0 1 (by decide)) h1in
    have h0in : (0 : Fin 1) ∈ K 0 := rfl
    exact ⟨0, ha1 ▸ (by decide), by simp [E, rank, h0not, h0in]⟩
  · let K' : Fin 2 → Set (Fin 1) := fun _ ↦ Set.univ
    have hne : K' ≠ K := fun heq ↦ by
      have hmem : (0 : Fin 1) ∈ K' 1 := Set.mem_univ 0
      rw [heq] at hmem; exact absurd hmem (by decide)
    obtain ⟨b, _, hb⟩ := hLit K' hne 1 (by simp [E, K, K', rank])
    have hbin : (0 : Fin 1) ∈ K' b := Set.mem_univ 0
    by_cases hb0 : (0 : Fin 1) ∈ K b <;> simp [E, rank, hbin, hb0] at hb

/-- Ordered pair `(agent, bundle)` equipping each agent's bundle space with the reverse of her
strict preference relation. -/
@[ext]
structure AgentBundle {A R : Type*} (E : ExchangeEconomy A R) where
  /-- The agent holding the bundle. -/
  agent : A
  /-- The bundle of resources held by the agent. -/
  bundle : Set R

/-- Partial order on `AgentBundle E` comparing bundles held by the same agent in reverse
preference order. -/
instance (E : ExchangeEconomy A R) : PartialOrder (AgentBundle E) where
  le x y := x.agent = y.agent ∧ (x.bundle = y.bundle ∨ (y.bundle, x.bundle) ∈ E.pref x.agent)
  le_refl x := ⟨rfl, Or.inl rfl⟩
  le_trans x y z hxy hyz := by
    rcases x with ⟨a, X⟩; rcases y with ⟨b, Y⟩; rcases z with ⟨c, Z⟩
    rcases hxy with ⟨rfl, hxy⟩; rcases hyz with ⟨rfl, hyz⟩
    refine ⟨rfl, ?_⟩
    rcases hxy with rfl | hxy <;> rcases hyz with rfl | hyz
    · exact Or.inl rfl
    · exact Or.inr hyz
    · exact Or.inr hxy
    · exact Or.inr (E.trans hyz hxy)
  le_antisymm x y hxy hyx := by
    rcases hxy with ⟨h1, hxy⟩; rcases hyx with ⟨_, hyx⟩
    refine AgentBundle.ext h1 ?_
    rcases hxy with heq | hxy <;> rcases hyx with heq' | hyx
    · exact heq
    · exact heq
    · exact heq'.symm
    · exact False.elim (E.asymm hxy (h1 ▸ hyx))

/-- Non-strict order characterization on `AgentBundle E` for a fixed agent `a`. -/
@[simp]
theorem AgentBundle.le_iff (E : ExchangeEconomy A R) (a : A) (X Y : Set R) :
    (⟨a, X⟩ : AgentBundle E) ≤ ⟨a, Y⟩ ↔ (X, Y) ∉ E.pref a := by
  change (a = a ∧ (X = Y ∨ (Y, X) ∈ E.pref a)) ↔ (X, Y) ∉ E.pref a
  simp only [true_and]; rw [eq_comm]
  exact (@ExchangeEconomy.notMem_iff_eq_or_mem A R E a Y X).symm
/-- Strict order characterization on `AgentBundle E` for a fixed agent `a`. -/
@[simp]
theorem AgentBundle.lt_iff (E : ExchangeEconomy A R) (a : A) (X Y : Set R) :
    (⟨a, X⟩ : AgentBundle E) < ⟨a, Y⟩ ↔ (Y, X) ∈ E.pref a := by
  rw [lt_iff_le_not_ge, AgentBundle.le_iff, AgentBundle.le_iff, not_not]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨E.asymm h, h⟩⟩

/-- Bridge between economic Pareto optimality `IsParetoOptimal` and multiobjective Pareto
efficiency `Multiobjective.IsEfficient` over `{K' : A → Set R | IsDistribution K'}` under
rational preferences. -/
theorem isParetoOptimal_iff_isEfficient (W : A → Set (Set R × Set R)) (hW : IsRationalPref W)
    {K : A → Set R} (hK : IsDistribution K) :
    IsParetoOptimal W K ↔
      Multiobjective.IsEfficient {K' : A → Set R | IsDistribution K'}
        (fun K' a ↦ (⟨a, K' a⟩ : AgentBundle ⟨W, hW⟩)) K := by
  rw [Multiobjective.isEfficient_iff, isParetoOptimal_iff]
  simp only [Set.mem_ofPred_eq, hK, true_and, Pi.lt_def, Pi.le_def,
    AgentBundle.le_iff, AgentBundle.lt_iff]
  constructor
  · rintro hPO K' hK' ⟨hle, a, ha⟩
    obtain ⟨b, _, hb⟩ := hPO K' hK' (fun heq ↦ hW.irrefl a (K a) (heq ▸ ha)) a ha
    exact hle b hb
  · rintro hEff K' hK' _ a ha
    by_contra! hno
    refine hEff K' hK' ⟨fun b ↦ ?_, a, ha⟩
    by_cases hba : b = a
    · subst hba; exact hW.asymm ha
    · exact hno b hba

/-- Bundled form of `isParetoOptimal_iff_isEfficient` on `ExchangeEconomy` and `Distribution`. -/
theorem ExchangeEconomy.isParetoOptimal_iff_isEfficient
    (E : ExchangeEconomy A R) (K : Distribution A R) :
    IsParetoOptimal E.pref K ↔
      Multiobjective.IsEfficient Set.univ
        (fun (K' : Distribution A R) a ↦ (⟨a, K' a⟩ : AgentBundle E)) K := by
  have hrange : {K' : A → Set R | IsDistribution K'} =
      Set.range (DFunLike.coe : Distribution A R → A → Set R) :=
    Set.ext fun K' ↦ ⟨fun h ↦ ⟨Distribution.ofIsDistribution K' h, rfl⟩,
      fun ⟨K'', h⟩ ↦ h ▸ K''.isDistribution⟩
  rw [Papers.arxiv_2504_11484.isParetoOptimal_iff_isEfficient
    E.pref E.rational K.isDistribution, hrange,
    ← Multiobjective.isEfficient_preimage_iff
      (g := (DFunLike.coe : Distribution A R → A → Set R))
      (S := Set.range (DFunLike.coe : Distribution A R → A → Set R))
      (J := fun K' a ↦ (⟨a, K' a⟩ : AgentBundle E))
      (vStar := K) Set.Subset.rfl,
    Set.preimage_range]
  rfl

end ParetoOptimality

end Papers.arxiv_2504_11484
