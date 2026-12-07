module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Arrieta, "Joins of closed sublocales
   are not always a coframe", arXiv:2510.00987, https://arxiv.org/abs/2510.00987, DOI:
   https://doi.org/10.1007/s11083-025-09725-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.Frame.InducedSublocale
public import Papers.arxiv_2510_00987.NotCoframeTheorem

import Mathlib.Tactic.TFAE

/-!
# Symmetric Spaces, Unions of Closed Subspaces, and $T_D$ Spatial Locales

This module formalizes Subsection 3.2 (*What happens for spaces?*) of Igor Arrieta, *Joins of
closed sublocales are not always a coframe* (`arXiv:2510.00987v2`,
`joinscoframe.tex`).

For a topological space `X`:
1. We construct the complete distributive lattice `ClosedUnion X` ($U_c(X)$) of unions of closed
   subspaces of `X` (closed under both arbitrary unions and arbitrary intersections in `Set X`, so
   simultaneously a frame and a coframe), identify it with specialization-stable subsets, and
   construct its explicit order anti-isomorphism onto the lattice of saturated
   (`StableUnderGeneralization`) subsets of `X`.
2. We prove the five-way equivalence between `R0Space X` (topological symmetry), Booleanness of
   `ClosedUnion X`, weak subfitness of `ClosedUnion X`, containment of every proper open subspace
   in a proper union of closed subspaces, and containment of every proper open dense subspace in a
   proper union of closed subspaces (`r0Space_closedUnion_tfae`).
3. Using the Banaschewski–Pultr embedding of subspaces into `Sublocale (Opens X)` on $T_D$ spaces
   (`TopologicalSpace.IsTDSpace`), we prove that `ClosedUnion X` is order-isomorphic to
   `Sublocale.ClosedJoin (Opens X)` (`ClosedUnion.orderIsoClosedJoin`), deduce that
   `Sublocale.ClosedJoin (Opens X)` is a coframe on every $T_D$ space, and establish that for any
   $T_D$ space `X`, `X` is symmetric (and hence $T_1$) if and only if the locale `Opens X` is
   symmetric (`r0Space_iff_isSymmetricLocale_opens`, `t1Space_iff_isSymmetricLocale_opens`).

## Main declarations

- `Papers.arxiv_2510_00987.IsClosedUnion`,
  `Papers.arxiv_2510_00987.isClosedUnion_iff_stableUnderSpecialization`,
  `Papers.arxiv_2510_00987.ClosedUnion`,
  `Papers.arxiv_2510_00987.ClosedUnion.instCompleteDistribLattice`,
  `Papers.arxiv_2510_00987.ClosedUnion.orderIsoSaturatedDual`: unions of closed subspaces
  $U_c(X)$, their complete distributive lattice (frame and coframe) structure, and their order
  anti-isomorphism with saturated subsets of `X`.
- `Papers.arxiv_2510_00987.closedUnion_exists_booleanAlgebra_iff`,
  `Papers.arxiv_2510_00987.r0Space_closedUnion_tfae`,
  `Papers.arxiv_2510_00987.r0Space_iff_forall_sup_compl_eq_top_closedUnion`,
  `Papers.arxiv_2510_00987.ClosedUnion.toCompleteBooleanAlgebra`: five-way characterization of
  symmetric (`R0Space`) topological spaces via `ClosedUnion X`.
- `Papers.arxiv_2510_00987.ClosedUnion.toClosedJoin`,
  `Papers.arxiv_2510_00987.ClosedUnion.toClosedJoin_surjective`,
  `Papers.arxiv_2510_00987.ClosedUnion.orderIsoClosedJoin`,
  `Papers.arxiv_2510_00987.exists_coframe_closedJoin_opens_of_isTDSpace`,
  `Papers.arxiv_2510_00987.r0Space_iff_isSymmetricLocale_opens`,
  `Papers.arxiv_2510_00987.t1Space_iff_isSymmetricLocale_opens`: correspondence between
  `ClosedUnion X` and `Sublocale.ClosedJoin (Opens X)` on $T_D$ spaces and equivalence of spatial
  and localic symmetry.
- `Papers.arxiv_2510_00987.isSymmetricLocale_opens_real`,
  `Papers.arxiv_2510_00987.not_r0Space_prop`,
  `Papers.arxiv_2510_00987.not_isSymmetricLocale_opens_prop`: concrete `[Nontrivial]` $T_D$
  witnesses on `ℝ` and Sierpiński space `Prop`.

## Source correspondence

- `joinscoframe.tex` (`subse3`, Section 3.2 & Section 1):
  - Construction and frame/coframe/saturated-set properties of $U_c(X)$ (lines 265–269):
    `IsClosedUnion`, `ClosedUnion`, `ClosedUnion.instCompleteDistribLattice`,
    `ClosedUnion.orderIsoSaturatedDual`, `t1Space_iff_t0Space_and_isWeaklySubfitFrame_closedUnion`.
  - Proposition (Section 3.2, lines 271–287): `r0Space_closedUnion_tfae`,
    `r0Space_iff_forall_sup_compl_eq_top_closedUnion`, `ClosedUnion.toCompleteBooleanAlgebra`.
  - Remark (Section 3.2, lines 289–291) & Introduction $T_D$-spatial coframe claim (line 140):
    `ClosedUnion.orderIsoClosedJoin`, `exists_coframe_closedJoin_opens_of_isTDSpace`,
    `r0Space_iff_isSymmetricLocale_opens`, `t1Space_iff_isSymmetricLocale_opens`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00987

section ClosedUnionLattice

variable {X : Type*} [TopologicalSpace X]

/-- A subset `s : Set X` is a *union of closed subspaces* if `s = ⋃₀ ℱ` for some family `ℱ` of
closed subsets of `X`. -/
def IsClosedUnion (s : Set X) : Prop :=
  ∃ ℱ : Set (Set X), (∀ F ∈ ℱ, IsClosed F) ∧ ⋃₀ ℱ = s

/-- Definitional formula for `IsClosedUnion`. -/
theorem isClosedUnion_def (s : Set X) :
    IsClosedUnion s = (∃ ℱ : Set (Set X), (∀ F ∈ ℱ, IsClosed F) ∧ ⋃₀ ℱ = s) := rfl

@[grind =]
theorem isClosedUnion_iff {s : Set X} :
    IsClosedUnion s ↔ ∃ ℱ : Set (Set X), (∀ F ∈ ℱ, IsClosed F) ∧ ⋃₀ ℱ = s := Iff.rfl

/-- `IsClosedUnion s` holds if and only if `s` is stable under specialization. -/
theorem isClosedUnion_iff_stableUnderSpecialization {s : Set X} :
    IsClosedUnion s ↔ StableUnderSpecialization s :=
  stableUnderSpecialization_iff_exists_sUnion_eq.symm

/-- The empty set is a union of closed subspaces. -/
@[simp]
theorem isClosedUnion_empty : IsClosedUnion (∅ : Set X) :=
  isClosedUnion_iff_stableUnderSpecialization.mpr stableUnderSpecialization_empty

/-- The whole space `Set.univ` is a union of closed subspaces. -/
@[simp]
theorem isClosedUnion_univ : IsClosedUnion (Set.univ : Set X) :=
  isClosedUnion_iff_stableUnderSpecialization.mpr stableUnderSpecialization_univ

/-- Every closed subset of `X` belongs to `IsClosedUnion`. -/
theorem isClosedUnion_of_isClosed {F : Set X} (hF : IsClosed F) : IsClosedUnion F :=
  ⟨{F}, by simp [hF]⟩

/-- Binary unions preserve `IsClosedUnion`. -/
theorem IsClosedUnion.union {s t : Set X} (hs : IsClosedUnion s) (ht : IsClosedUnion t) :
    IsClosedUnion (s ∪ t) := by
  rw [isClosedUnion_iff_stableUnderSpecialization, ← Set.sUnion_pair]
  exact stableUnderSpecialization_sUnion {s, t} (by
    rintro u (rfl | rfl)
    · exact isClosedUnion_iff_stableUnderSpecialization.mp hs
    · exact isClosedUnion_iff_stableUnderSpecialization.mp ht)

/-- Binary intersections preserve `IsClosedUnion`. -/
theorem IsClosedUnion.inter {s t : Set X} (hs : IsClosedUnion s) (ht : IsClosedUnion t) :
    IsClosedUnion (s ∩ t) := by
  rw [isClosedUnion_iff_stableUnderSpecialization, ← Set.sInter_pair]
  exact stableUnderSpecialization_sInter {s, t} (by
    rintro u (rfl | rfl)
    · exact isClosedUnion_iff_stableUnderSpecialization.mp hs
    · exact isClosedUnion_iff_stableUnderSpecialization.mp ht)

/-- Arbitrary set-theoretic unions preserve `IsClosedUnion`. -/
theorem isClosedUnion_sUnion {𝒮 : Set (Set X)} (h𝒮 : ∀ s ∈ 𝒮, IsClosedUnion s) :
    IsClosedUnion (⋃₀ 𝒮) :=
  isClosedUnion_iff_stableUnderSpecialization.mpr <|
    stableUnderSpecialization_sUnion 𝒮 fun s hs ↦
      isClosedUnion_iff_stableUnderSpecialization.mp (h𝒮 s hs)

/-- Indexed unions preserve `IsClosedUnion`. -/
theorem isClosedUnion_iUnion {ι : Sort*} {f : ι → Set X} (hf : ∀ i, IsClosedUnion (f i)) :
    IsClosedUnion (⋃ i, f i) :=
  isClosedUnion_iff_stableUnderSpecialization.mpr <|
    stableUnderSpecialization_iUnion f fun i ↦
      isClosedUnion_iff_stableUnderSpecialization.mp (hf i)

/-- Arbitrary set-theoretic intersections preserve `IsClosedUnion`. -/
theorem isClosedUnion_sInter {𝒮 : Set (Set X)} (h𝒮 : ∀ s ∈ 𝒮, IsClosedUnion s) :
    IsClosedUnion (⋂₀ 𝒮) :=
  isClosedUnion_iff_stableUnderSpecialization.mpr <|
    stableUnderSpecialization_sInter 𝒮 fun s hs ↦
      isClosedUnion_iff_stableUnderSpecialization.mp (h𝒮 s hs)

/-- Indexed intersections preserve `IsClosedUnion`. -/
theorem isClosedUnion_iInter {ι : Sort*} {f : ι → Set X} (hf : ∀ i, IsClosedUnion (f i)) :
    IsClosedUnion (⋂ i, f i) :=
  isClosedUnion_iff_stableUnderSpecialization.mpr <|
    stableUnderSpecialization_iInter f fun i ↦
      isClosedUnion_iff_stableUnderSpecialization.mp (hf i)

variable (X) in
/-- The lattice `ClosedUnion X` ($U_c(X)$) of unions of closed subspaces of `X`, ordered by
inclusion. -/
@[ext]
structure ClosedUnion where
  /-- The underlying subset of `X`. -/
  toSet : Set X
  /-- Witness that `toSet` is a union of closed subsets of `X`. -/
  isClosedUnion : IsClosedUnion toSet

namespace ClosedUnion

/-- Coercion from `ClosedUnion X` to `Set X`. -/
@[coe] def val (U : ClosedUnion X) : Set X := U.toSet

/-- Definitional formula for `ClosedUnion.val`. -/
theorem val_def (U : ClosedUnion X) : U.val = U.toSet := rfl

/-- `CoeOut` instance coercing `ClosedUnion X` to `Set X`. -/
instance instCoeOut : CoeOut (ClosedUnion X) (Set X) := ⟨val⟩

/-- Coercion `ClosedUnion X → Set X` is injective. -/
theorem coe_injective : Function.Injective ((↑) : ClosedUnion X → Set X) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ (rfl : _ = _)
  rfl

@[simp, norm_cast]
theorem coe_inj {U V : ClosedUnion X} : (U : Set X) = V ↔ U = V :=
  coe_injective.eq_iff

/-- Partial order on `ClosedUnion X` inherited from subset inclusion on `Set X`. -/
instance instPartialOrder : PartialOrder (ClosedUnion X) :=
  PartialOrder.lift ((↑) : ClosedUnion X → Set X) coe_injective

@[simp, norm_cast]
theorem coe_le_coe {U V : ClosedUnion X} : (U : Set X) ⊆ V ↔ U ≤ V := Iff.rfl

/-- Construct an element of `ClosedUnion X` from a closed subset `F : Set X`. -/
def ofClosed (F : Set X) (hF : IsClosed F) : ClosedUnion X :=
  ⟨F, isClosedUnion_of_isClosed hF⟩

/-- Definitional formula for `ClosedUnion.ofClosed`. -/
theorem ofClosed_def (F : Set X) (hF : IsClosed F) :
    ofClosed F hF = ⟨F, isClosedUnion_of_isClosed hF⟩ := rfl

@[simp, norm_cast, grind =]
theorem coe_ofClosed (F : Set X) (hF : IsClosed F) :
    (ofClosed F hF : Set X) = F := rfl

/-- Bottom element `∅` of `ClosedUnion X`. -/
instance instBot : Bot (ClosedUnion X) where
  bot := ⟨∅, isClosedUnion_empty⟩

/-- Top element `Set.univ` of `ClosedUnion X`. -/
instance instTop : Top (ClosedUnion X) where
  top := ⟨Set.univ, isClosedUnion_univ⟩

/-- Binary join `∪` on `ClosedUnion X`. -/
instance instMax : Max (ClosedUnion X) where
  max U V := ⟨(U : Set X) ∪ V, U.isClosedUnion.union V.isClosedUnion⟩

/-- Binary meet `∩` on `ClosedUnion X`. -/
instance instMin : Min (ClosedUnion X) where
  min U V := ⟨(U : Set X) ∩ V, U.isClosedUnion.inter V.isClosedUnion⟩

/-- Arbitrary join `⋃₀` on `ClosedUnion X`. -/
instance instSupSet : SupSet (ClosedUnion X) where
  sSup 𝒰 := ⟨⋃₀ ((↑) '' 𝒰), isClosedUnion_sUnion (by rintro _ ⟨U, _, rfl⟩; exact U.isClosedUnion)⟩

/-- Arbitrary meet `⋂₀` on `ClosedUnion X`. -/
instance instInfSet : InfSet (ClosedUnion X) where
  sInf 𝒰 := ⟨⋂₀ ((↑) '' 𝒰), isClosedUnion_sInter (by rintro _ ⟨U, _, rfl⟩; exact U.isClosedUnion)⟩

@[simp, norm_cast, grind =]
theorem coe_bot : ((⊥ : ClosedUnion X) : Set X) = ∅ := rfl

@[simp, norm_cast, grind =]
theorem coe_top : ((⊤ : ClosedUnion X) : Set X) = Set.univ := rfl

@[simp, norm_cast, grind =]
theorem coe_sup (U V : ClosedUnion X) : ((U ⊔ V : ClosedUnion X) : Set X) = (U : Set X) ∪ V := rfl

@[simp, norm_cast, grind =]
theorem coe_inf (U V : ClosedUnion X) : ((U ⊓ V : ClosedUnion X) : Set X) = (U : Set X) ∩ V := rfl

@[simp, norm_cast, grind =]
theorem coe_sSup (𝒰 : Set (ClosedUnion X)) :
    ((sSup 𝒰 : ClosedUnion X) : Set X) = ⋃₀ ((↑) '' 𝒰) := rfl

@[simp, norm_cast, grind =]
theorem coe_sInf (𝒰 : Set (ClosedUnion X)) :
    ((sInf 𝒰 : ClosedUnion X) : Set X) = ⋂₀ ((↑) '' 𝒰) := rfl

/-- Complete lattice structure on `ClosedUnion X` with exact set-theoretic unions and
intersections. -/
instance instCompleteLattice : CompleteLattice (ClosedUnion X) where
  bot := ⊥
  bot_le _ := Set.empty_subset _
  top := ⊤
  le_top _ := Set.subset_univ _
  inf := (· ⊓ ·)
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h1 h2 := Set.subset_inter h1 h2
  sup := (· ⊔ ·)
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h1 h2 := Set.union_subset h1 h2
  sSup := sSup
  isLUB_sSup 𝒰 :=
    ⟨fun U hU ↦ Set.subset_sUnion_of_mem ⟨U, hU, rfl⟩,
     fun _ hW ↦ Set.sUnion_subset (by rintro _ ⟨U, hU, rfl⟩; exact hW hU)⟩
  sInf := sInf
  isGLB_sInf 𝒰 :=
    ⟨fun U hU ↦ Set.sInter_subset_of_mem ⟨U, hU, rfl⟩,
     fun _ hW ↦ Set.subset_sInter (by rintro _ ⟨U, hU, rfl⟩; exact hW hU)⟩

@[simp, norm_cast, grind =]
theorem coe_iSup {ι : Sort*} (f : ι → ClosedUnion X) :
    ((⨆ i, f i : ClosedUnion X) : Set X) = ⋃ i, (f i : Set X) := by
  rw [iSup, coe_sSup, ← Set.range_comp, Set.sUnion_range]
  rfl

@[simp, norm_cast, grind =]
theorem coe_iInf {ι : Sort*} (f : ι → ClosedUnion X) :
    ((⨅ i, f i : ClosedUnion X) : Set X) = ⋂ i, (f i : Set X) := by
  rw [iInf, coe_sInf, ← Set.range_comp, Set.sInter_range]
  rfl

/-- `ClosedUnion X` is a complete distributive lattice (hence simultaneously an `Order.Frame` and
an `Order.Coframe`). -/
instance instCompleteDistribLattice : CompleteDistribLattice (ClosedUnion X) :=
  CompleteDistribLattice.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun U 𝒮 ↦ by
        rw [← coe_le_coe, coe_inf, coe_sSup]
        rintro x ⟨hxU, -, ⟨V, hV, rfl⟩, hxV⟩
        simp only [coe_iSup, coe_inf, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨V, hV, hxU, hxV⟩
      iInf_sup_le_sup_sInf := fun U 𝒮 ↦ by
        rw [← coe_le_coe, coe_sup, coe_sInf]
        intro x hx
        by_cases hxU : x ∈ (U : Set X)
        · exact Or.inl hxU
        · refine Or.inr ?_
          rintro _ ⟨V, hV, rfl⟩
          simp only [coe_iInf, coe_sup, Set.mem_iInter, Set.mem_union] at hx
          exact (hx V hV).resolve_left hxU }

/-- Inhabited instance on `ClosedUnion X` via `⊥`. -/
instance instInhabited : Inhabited (ClosedUnion X) := ⟨⊥⟩

/-- Whenever `X` is nonempty, `ClosedUnion X` is nontrivial (`∅ ≠ Set.univ`). -/
instance instNontrivial [Nonempty X] : Nontrivial (ClosedUnion X) :=
  ⟨⟨⊥, ⊤, fun h ↦ Set.empty_ne_univ (congrArg val h)⟩⟩

/-- Order anti-isomorphism between `ClosedUnion X` ($U_c(X)$) and the lattice of saturated
(`StableUnderGeneralization`) subsets of `X`, given by set complementation. -/
def orderIsoSaturatedDual :
    ClosedUnion X ≃o ({s : Set X // StableUnderGeneralization s})ᵒᵈ where
  toFun U := OrderDual.toDual
    ⟨(U : Set X)ᶜ,
      stableUnderGeneralization_compl_iff.mpr
        (isClosedUnion_iff_stableUnderSpecialization.mp U.isClosedUnion)⟩
  invFun V :=
    ⟨(OrderDual.ofDual V : {s : Set X // StableUnderGeneralization s}).1ᶜ,
      isClosedUnion_iff_stableUnderSpecialization.mpr
        (stableUnderSpecialization_compl_iff.mpr (OrderDual.ofDual V).2)⟩
  left_inv U := coe_injective (compl_compl (U : Set X))
  right_inv V := OrderDual.ofDual.injective (Subtype.ext (compl_compl (OrderDual.ofDual V).1))
  map_rel_iff' := Set.compl_subset_compl

@[simp, grind =]
theorem coe_ofDual_orderIsoSaturatedDual_apply (U : ClosedUnion X) :
    ((OrderDual.ofDual (orderIsoSaturatedDual U) :
      {s : Set X // StableUnderGeneralization s}) : Set X) = (U : Set X)ᶜ := rfl

end ClosedUnion

end ClosedUnionLattice

section SymmetricSpacesEquivalence

variable {X : Type*} [TopologicalSpace X]

/-- `ClosedUnion X` admits a `BooleanAlgebra` structure agreeing with its inclusion order if and
only if every `U : ClosedUnion X` satisfies `U ⊔ Uᶜ = ⊤`. -/
theorem closedUnion_exists_booleanAlgebra_iff :
    (∃ hba : BooleanAlgebra (ClosedUnion X), ∀ U V, @LE.le _ hba.toLE U V ↔ U ≤ V) ↔
      ∀ U : ClosedUnion X, U ⊔ Uᶜ = ⊤ := by
  refine ⟨fun ⟨hba, hle⟩ U ↦ ?_, fun hall ↦ ?_⟩
  · let V : ClosedUnion X := @Compl.compl (ClosedUnion X) hba.toCompl U
    have hdisj_le : U ⊓ V ≤ ⊥ := by
      have hU2 : @LE.le _ hba.toLE (U ⊓ V) U := (hle _ _).mpr inf_le_left
      have hV2 : @LE.le _ hba.toLE (U ⊓ V) V := (hle _ _).mpr inf_le_right
      have hinf2 : @LE.le _ hba.toLE (U ⊓ V) (@Min.min _ hba.toMin U V) :=
        @le_inf _ hba.toSemilatticeInf _ _ _ hU2 hV2
      have hbot2 : @LE.le _ hba.toLE (@Min.min _ hba.toMin U V) (@Bot.bot _ hba.toBot) :=
        hba.inf_compl_le_bot U
      have hle_bot2 : @LE.le _ hba.toLE (@Bot.bot _ hba.toBot) ⊥ :=
        @bot_le _ hba.toPartialOrder.toPreorder.toLE hba.toBoundedOrder.toOrderBot ⊥
      exact (hle _ _).mp
        (@le_trans _ hba.toPreorder _ _ _
          (@le_trans _ hba.toPreorder _ _ _ hinf2 hbot2) hle_bot2)
    have hcodisj_le : ⊤ ≤ U ⊔ V := by
      have hU2 : @LE.le _ hba.toLE U (U ⊔ V) := (hle _ _).mpr le_sup_left
      have hV2 : @LE.le _ hba.toLE V (U ⊔ V) := (hle _ _).mpr le_sup_right
      have hsup2 : @LE.le _ hba.toLE (@Max.max _ hba.toMax U V) (U ⊔ V) :=
        @sup_le _ hba.toSemilatticeSup _ _ _ hU2 hV2
      have htop2 : @LE.le _ hba.toLE (@Top.top _ hba.toTop) (@Max.max _ hba.toMax U V) :=
        hba.top_le_sup_compl U
      have htop_le2 : @LE.le _ hba.toLE ⊤ (@Top.top _ hba.toTop) :=
        @le_top _ hba.toPartialOrder.toPreorder.toLE hba.toBoundedOrder.toOrderTop ⊤
      exact (hle _ _).mp
        (@le_trans _ hba.toPreorder _ _ _ htop_le2
          (@le_trans _ hba.toPreorder _ _ _ htop2 hsup2))
    have hV_le_compl : V ≤ @Compl.compl (ClosedUnion X) HeytingAlgebra.toCompl U :=
      le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr (le_bot_iff.mp hdisj_le))
    exact eq_top_iff.mpr (hcodisj_le.trans (sup_le_sup_left hV_le_compl U))
  · let hba : BooleanAlgebra (ClosedUnion X) :=
      BooleanAlgebra.ofRegular fun U ↦ by
        have htop : U ⊔ Uᶜ = ⊤ := hall U
        rw [htop]
        exact Heyting.isRegular_top
    exact ⟨hba, fun _ _ ↦ Iff.rfl⟩

variable (X) in
/-- Five-way equivalence characterizing symmetric (`R0Space`) topological spaces via `ClosedUnion X`
($U_c(X)$) and containment of proper open (and proper open dense) subspaces in proper unions of
closed subspaces. -/
theorem r0Space_closedUnion_tfae :
    List.TFAE
      [R0Space X,
       ∃ hba : BooleanAlgebra (ClosedUnion X), ∀ U V, @LE.le _ hba.toLE U V ↔ U ≤ V,
       Order.IsWeaklySubfitFrame (ClosedUnion X),
       ∀ U : Set X, IsOpen U → U ≠ Set.univ →
         ∃ S : Set X, IsClosedUnion S ∧ S ≠ Set.univ ∧ U ⊆ S,
       ∀ U : Set X, IsOpen U → U ≠ Set.univ → Dense U →
         ∃ S : Set X, IsClosedUnion S ∧ S ≠ Set.univ ∧ U ⊆ S] := by
  tfae_have 2 ↔ 3 := by
    rw [closedUnion_exists_booleanAlgebra_iff]
    exact ⟨Order.IsWeaklySubfitFrame.of_forall_sup_compl_eq_top,
      fun hws U ↦ @Order.IsWeaklySubfitFrame.sup_compl_eq_top (ClosedUnion X) _ hws U⟩
  tfae_have 3 → 4 := by
    intro hws U hU_open hU_ne
    have hF_ne : Uᶜ ≠ ∅ := Set.nonempty_iff_ne_empty.mp (Set.nonempty_compl.mpr hU_ne)
    let W : ClosedUnion X := ClosedUnion.ofClosed Uᶜ hU_open.isClosed_compl
    have hW_ne : W ≠ ⊥ := fun hbot ↦
      hF_ne ((congrArg ClosedUnion.val hbot).trans ClosedUnion.coe_bot)
    obtain ⟨T, hT_ne, hWT_top⟩ :=
      @Order.IsWeaklySubfitFrame.exists_ne_top_sup_eq_top_of_ne_bot _ _ hws W hW_ne
    refine ⟨(T : Set X), T.isClosedUnion,
      fun huniv ↦ hT_ne (ClosedUnion.coe_injective (huniv.trans ClosedUnion.coe_top.symm)), ?_⟩
    have hunion : Uᶜ ∪ (T : Set X) = Set.univ := by
      have h1 := congrArg ClosedUnion.val hWT_top
      rwa [ClosedUnion.coe_sup, ClosedUnion.coe_ofClosed, ClosedUnion.coe_top] at h1
    intro x hxU
    have hx_univ : x ∈ Uᶜ ∪ (T : Set X) := hunion.symm ▸ trivial
    exact hx_univ.resolve_left (fun hxUc ↦ hxUc hxU)
  tfae_have 4 → 5 := fun h U hU hne _ ↦ h U hU hne
  tfae_have 5 → 3 := by
    intro h
    refine ⟨fun W hW_ne ↦ ?_⟩
    rcases W.isClosedUnion with ⟨ℱ, hℱ_closed, hℱ_eq⟩
    change ⋃₀ ℱ = (W : Set X) at hℱ_eq
    have hnonempty : (⋃₀ ℱ).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun hempty ↦
        hW_ne (ClosedUnion.coe_injective (hℱ_eq.symm.trans (hempty.trans ClosedUnion.coe_bot.symm)))
    rcases Set.nonempty_sUnion.mp hnonempty with ⟨F, hF_mem, hF_nonempty⟩
    have hF_sub : F ⊆ (W : Set X) := hℱ_eq ▸ Set.subset_sUnion_of_mem hF_mem
    let U : Set X := Fᶜ
    have hU_open : IsOpen U := (hℱ_closed F hF_mem).isOpen_compl
    have hU_ne : U ≠ Set.univ := by
      intro huniv
      rcases hF_nonempty with ⟨x, hxF⟩
      have hxU : x ∈ U := huniv.symm ▸ trivial
      exact hxU hxF
    by_cases hdense : Dense U
    · obtain ⟨S, hS_closed, hS_ne, hUS⟩ := h U hU_open hU_ne hdense
      refine ⟨⟨S, hS_closed⟩,
        fun htop ↦ hS_ne ((congrArg ClosedUnion.val htop).trans ClosedUnion.coe_top),
        ClosedUnion.coe_injective ?_⟩
      rw [ClosedUnion.coe_sup, ClosedUnion.coe_top]
      refine Set.eq_univ_of_forall fun x ↦ ?_
      by_cases hxF : x ∈ F
      · exact Or.inl (hF_sub hxF)
      · exact Or.inr (hUS hxF)
    · have hcl_ne : closure U ≠ Set.univ := mt dense_iff_closure_eq.mpr hdense
      let T : ClosedUnion X := ClosedUnion.ofClosed (closure U) isClosed_closure
      refine ⟨T, fun htop ↦ hcl_ne ((congrArg ClosedUnion.val htop).trans ClosedUnion.coe_top),
        ClosedUnion.coe_injective ?_⟩
      rw [ClosedUnion.coe_sup, ClosedUnion.coe_top, ClosedUnion.coe_ofClosed]
      refine Set.eq_univ_of_forall fun x ↦ ?_
      by_cases hxF : x ∈ F
      · exact Or.inl (hF_sub hxF)
      · exact Or.inr (subset_closure hxF)
  tfae_have 1 → 4 := by
    intro hr0 U hU_open hU_ne
    obtain ⟨x, hx_not_U⟩ := Set.nonempty_compl.mpr hU_ne
    have hU_sub_compl : U ⊆ (closure ({x} : Set X))ᶜ := by
      intro y hyU hycl
      have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hycl
      exact hx_not_U (hxy.mem_open hU_open hyU)
    let S : Set X := ⋃ (y : X) (_ : y ∉ closure ({x} : Set X)), closure ({y} : Set X)
    have hS_closed : IsClosedUnion S :=
      isClosedUnion_iUnion fun y ↦
        isClosedUnion_iUnion fun _ ↦ isClosedUnion_of_isClosed isClosed_closure
    have hx_not_S : x ∉ S := by
      simp only [S, Set.mem_iUnion]
      rintro ⟨y, hynot, hx_cly⟩
      have hyx : y ⤳ x := specializes_iff_mem_closure.mpr hx_cly
      have hxy : x ⤳ y := @Specializes.symm X _ hr0 _ _ hyx
      exact hynot (specializes_iff_mem_closure.mp hxy)
    have hS_ne : S ≠ Set.univ := fun huniv ↦ hx_not_S (huniv.symm ▸ trivial)
    have hcompl_sub_S : (closure ({x} : Set X))ᶜ ⊆ S := by
      intro y hynot
      simp only [S, Set.mem_iUnion]
      exact ⟨y, hynot, subset_closure rfl⟩
    exact ⟨S, hS_closed, hS_ne, hU_sub_compl.trans hcompl_sub_S⟩
  tfae_have 4 → 1 := by
    intro h
    rw [r0Space_iff]
    refine ⟨fun y x hyx ↦ ?_⟩
    let U : Set X := (closure ({x} : Set X))ᶜ
    have hU_open : IsOpen U := isClosed_closure.isOpen_compl
    have hU_ne : U ≠ Set.univ := fun huniv ↦ by
      have hxU : x ∈ U := huniv.symm ▸ trivial
      exact hxU (subset_closure rfl)
    obtain ⟨S, hS_closed, hS_ne, hUS⟩ := h U hU_open hU_ne
    have hS_spec : StableUnderSpecialization S :=
      isClosedUnion_iff_stableUnderSpecialization.mp hS_closed
    obtain ⟨z, hz_not_S⟩ := Set.nonempty_compl.mpr hS_ne
    have hz_prop : ∀ w : X, z ∈ closure ({w} : Set X) → w ∈ closure ({x} : Set X) := by
      intro w hzw
      by_contra hwnot
      have hwS : w ∈ S := hUS hwnot
      have hwz : w ⤳ z := specializes_iff_mem_closure.mpr hzw
      exact hz_not_S (hS_spec hwz hwS)
    have hz_clx : z ∈ closure ({x} : Set X) := hz_prop z (subset_closure rfl)
    have hxz : x ⤳ z := specializes_iff_mem_closure.mpr hz_clx
    have hyz : y ⤳ z := hyx.trans hxz
    have hy_clx : y ∈ closure ({x} : Set X) := hz_prop y (specializes_iff_mem_closure.mp hyz)
    exact specializes_iff_mem_closure.mpr hy_clx
  tfae_finish

/-- `X` is symmetric (`R0Space X`) if and only if every `U : ClosedUnion X` satisfies
`U ⊔ Uᶜ = ⊤`. -/
theorem r0Space_iff_forall_sup_compl_eq_top_closedUnion :
    R0Space X ↔ ∀ U : ClosedUnion X, U ⊔ Uᶜ = ⊤ :=
  ((r0Space_closedUnion_tfae X).out 1 2).trans closedUnion_exists_booleanAlgebra_iff

/-- `X` is symmetric (`R0Space X`) if and only if `ClosedUnion X` is weakly subfit. -/
theorem r0Space_iff_isWeaklySubfitFrame_closedUnion :
    R0Space X ↔ Order.IsWeaklySubfitFrame (ClosedUnion X) :=
  (r0Space_closedUnion_tfae X).out 1 3

variable (X) in
/-- When `X` is symmetric (`R0Space X`), `ClosedUnion X` carries a complete Boolean algebra
structure. -/
@[instance_reducible]
def ClosedUnion.toCompleteBooleanAlgebra [R0Space X] :
    CompleteBooleanAlgebra (ClosedUnion X) :=
  have : Order.IsWeaklySubfitFrame (ClosedUnion X) :=
    r0Space_iff_isWeaklySubfitFrame_closedUnion.mp inferInstance
  Order.IsWeaklySubfitFrame.toCompleteBooleanAlgebra (ClosedUnion X)

/-- `X` is a $T_1$ space if and only if `X` is $T_0$ and `ClosedUnion X` is weakly subfit. -/
theorem t1Space_iff_t0Space_and_isWeaklySubfitFrame_closedUnion :
    T1Space X ↔ T0Space X ∧ Order.IsWeaklySubfitFrame (ClosedUnion X) :=
  t1Space_iff_t0Space_and_r0Space.trans
    (and_congr Iff.rfl r0Space_iff_isWeaklySubfitFrame_closedUnion)

end SymmetricSpacesEquivalence

section TDSpatialCorrespondence

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- Every union of closed subsets `S : Set X` induces a join of closed sublocales in
`Sublocale (Opens X)`. -/
theorem isClosedJoin_inducedSublocale_of_isClosedUnion {S : Set X} (hS : IsClosedUnion S) :
    (Opens.inducedSublocale S).IsClosedJoin := by
  rcases hS with ⟨ℱ, hℱ, rfl⟩
  rw [Opens.inducedSublocale_sUnion]
  refine Sublocale.isClosedJoin_sSup ?_
  rintro _ ⟨F, hF, rfl⟩
  rw [Opens.inducedSublocale_of_isClosed (hℱ F hF)]
  exact Sublocale.isClosedJoin_closedSublocale _

/-- Canonical map `ClosedUnion X → Sublocale.ClosedJoin (Opens X)` sending a union of closed
subspaces `U` to its induced sublocale `Opens.inducedSublocale (U : Set X)`. -/
def ClosedUnion.toClosedJoin (U : ClosedUnion X) : Sublocale.ClosedJoin (Opens X) :=
  ⟨Opens.inducedSublocale (U : Set X),
    isClosedJoin_inducedSublocale_of_isClosedUnion U.isClosedUnion⟩

/-- Definitional formula for `ClosedUnion.toClosedJoin`. -/
theorem ClosedUnion.toClosedJoin_def (U : ClosedUnion X) :
    U.toClosedJoin =
      ⟨Opens.inducedSublocale (U : Set X),
        isClosedJoin_inducedSublocale_of_isClosedUnion U.isClosedUnion⟩ := rfl

@[simp, norm_cast, grind =]
theorem ClosedUnion.coe_toClosedJoin (U : ClosedUnion X) :
    ((U.toClosedJoin : Sublocale.ClosedJoin (Opens X)) : Sublocale (Opens X)) =
      Opens.inducedSublocale (U : Set X) := rfl

/-- `ClosedUnion.toClosedJoin` is surjective for every topological space `X`. -/
theorem ClosedUnion.toClosedJoin_surjective :
    Function.Surjective (ClosedUnion.toClosedJoin (X := X)) := by
  intro T
  rcases T.isClosedJoin with ⟨A, hA⟩
  change (T : Sublocale (Opens X)) = sSup (Sublocale.closedSublocale '' A) at hA
  let ℱ : Set (Set X) := (fun V : Opens X ↦ (V : Set X)ᶜ) '' A
  have hℱ_closed : ∀ F ∈ ℱ, IsClosed F := by
    rintro _ ⟨V, _, rfl⟩
    exact V.isOpen.isClosed_compl
  let U : ClosedUnion X := ⟨⋃₀ ℱ, ⟨ℱ, hℱ_closed, rfl⟩⟩
  refine ⟨U, Sublocale.ClosedJoin.coe_injective ?_⟩
  rw [ClosedUnion.coe_toClosedJoin, show (U : Set X) = ⋃₀ ℱ from rfl,
    Opens.inducedSublocale_sUnion, hA]
  congr 1
  ext S
  simp only [ℱ, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨V, hVA, rfl⟩, rfl⟩
    exact ⟨V, hVA, Opens.closedSublocale_eq_inducedSublocale_compl V⟩
  · rintro ⟨V, hVA, rfl⟩
    exact ⟨(V : Set X)ᶜ, ⟨V, hVA, rfl⟩, (Opens.closedSublocale_eq_inducedSublocale_compl V).symm⟩

/-- On any $T_D$ space `X`, `ClosedUnion.toClosedJoin` is an order isomorphism between
`ClosedUnion X` ($U_c(X)$) and `Sublocale.ClosedJoin (Opens X)` ($\mathsf{S}_c(\Omega(X))$). -/
noncomputable def ClosedUnion.orderIsoClosedJoin [IsTDSpace X] :
    ClosedUnion X ≃o Sublocale.ClosedJoin (Opens X) :=
  have hle : ∀ {U V : ClosedUnion X}, U.toClosedJoin ≤ V.toClosedJoin ↔ U ≤ V := fun {U V} ↦ by
    rw [← Sublocale.ClosedJoin.coe_le_coe, ClosedUnion.coe_toClosedJoin,
      ClosedUnion.coe_toClosedJoin, ← ClosedUnion.coe_le_coe]
    exact isTDSpace_iff_inducedSublocale_le_iff.mp inferInstance (U : Set X) (V : Set X)
  { __ := Equiv.ofBijective ClosedUnion.toClosedJoin
      ⟨fun _ _ h ↦ le_antisymm (hle.mp h.le) (hle.mp h.ge), ClosedUnion.toClosedJoin_surjective⟩
    map_rel_iff' := hle }

@[simp, grind =]
theorem ClosedUnion.orderIsoClosedJoin_apply [IsTDSpace X] (U : ClosedUnion X) :
    ClosedUnion.orderIsoClosedJoin U = U.toClosedJoin := rfl

/-- For every $T_D$ space `X`, `Sublocale.ClosedJoin (Opens X)` admits an `Order.Coframe`
structure agreeing with its canonical inclusion order. -/
theorem exists_coframe_closedJoin_opens_of_isTDSpace [IsTDSpace X] :
    ∃ hco : Order.Coframe (Sublocale.ClosedJoin (Opens X)),
      ∀ S T, @LE.le _ hco.toLE S T ↔ S ≤ T := by
  let e := ClosedUnion.orderIsoClosedJoin (X := X)
  have hmin : Order.Coframe.MinimalAxioms (Sublocale.ClosedJoin (Opens X)) :=
    { iInf_sup_le_sup_sInf := fun a s ↦ by
        have hs : (⨅ b ∈ s, e.symm b) = sInf (e.symm '' s) := sInf_image.symm
        rw [← e.symm.map_rel_iff, e.symm.map_sup a (sInf s), e.symm.map_sInf s, hs,
          e.symm.map_iInf]
        simp only [e.symm.map_iInf, e.symm.map_sup]
        refine le_trans ?_
          (Order.Coframe.MinimalAxioms.of.iInf_sup_le_sup_sInf (e.symm a) (e.symm '' s))
        refine le_iInf₂ ?_
        rintro _ ⟨b, hb, rfl⟩
        exact iInf₂_le (f := fun b (_ : b ∈ s) ↦ e.symm a ⊔ e.symm b) b hb }
  exact ⟨Order.Coframe.ofMinimalAxioms hmin, fun _ _ ↦ Iff.rfl⟩

/-- On a $T_D$ space `X`, `X` is a symmetric space (`R0Space X`) if and only if the spatial locale
`Opens X` ($\Omega(X)$) is symmetric (`IsSymmetricLocale (Opens X)`). -/
theorem r0Space_iff_isSymmetricLocale_opens [IsTDSpace X] :
    R0Space X ↔ IsSymmetricLocale (Opens X) :=
  r0Space_iff_isWeaklySubfitFrame_closedUnion.trans
    ((ClosedUnion.orderIsoClosedJoin (X := X)).isWeaklySubfitFrame_iff.trans
      isSymmetricLocale_iff.symm)

/-- On a $T_D$ space `X`, `X` is $T_1$ if and only if the spatial locale `Opens X` ($\Omega(X)$) is
symmetric (`IsSymmetricLocale (Opens X)`). -/
theorem t1Space_iff_isSymmetricLocale_opens [IsTDSpace X] :
    T1Space X ↔ IsSymmetricLocale (Opens X) :=
  (r0Space_iff_t1Space_of_isTDSpace (X := X)).symm.trans r0Space_iff_isSymmetricLocale_opens

end TDSpatialCorrespondence

section SpatialNonVacuityWitnesses

open TopologicalSpace

/-- Positive `[Nontrivial]` spatial witness: `ℝ` is a symmetric $T_D$ (and $T_1$) space, and
`Opens ℝ` is a symmetric locale. -/
theorem isSymmetricLocale_opens_real : IsSymmetricLocale (Opens ℝ) :=
  (t1Space_iff_isSymmetricLocale_opens (X := ℝ)).mp inferInstance

/-- Sierpiński space `Prop` is not an `R0Space` (not symmetric). -/
theorem not_r0Space_prop : ¬ R0Space Prop :=
  fun hr0 ↦ not_t1Space_prop ((r0Space_iff_t1Space_of_isTDSpace (X := Prop)).mp hr0)

/-- Negative `[Nontrivial]` $T_D$ witness: Sierpiński space `Prop` is $T_D$ (so
`Sublocale.ClosedJoin (Opens Prop)` is a coframe), yet `Opens Prop` is not a symmetric locale. -/
theorem not_isSymmetricLocale_opens_prop : ¬ IsSymmetricLocale (Opens Prop) :=
  mt (r0Space_iff_isSymmetricLocale_opens (X := Prop)).mpr not_r0Space_prop

end SpatialNonVacuityWitnesses

end Papers.arxiv_2510_00987
