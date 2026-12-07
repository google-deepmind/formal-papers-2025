module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohimenul Kabir, Kuldeep S Meel, "A Simple
   and Effective ASP-Based Tool for Enumerating Minimal Hitting Sets", arXiv:2507.09194,
   https://arxiv.org/abs/2507.09194v3, DOI: https://doi.org/10.4204/EPTCS.439.17. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09194.Reduction

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Set.Image

/-!
# Extensions of HS2ASP: Counting, Constraints, Optimization, Reasoning, and Shifting

This module formalizes the extensions of the `HS2ASP` reduction discussed in Kabir and Meel
(arXiv:2507.09194): counting minimal hitting sets, size-constrained and containment-constrained
enumeration (including ASP integrity constraints for required items), general objective and
weighted optimality, brave and cautious reasoning, and the normal-program shifting translation
with its quadratic size blowup.

## Main declarations

* Counting and size constraints: `ncard_answerSets_hs2asp`, `finite_answerSets_hs2asp_of_finite`,
  `answerSets_hs2asp_ncard_eq_image`, `sizeMinimalHittingSetsEquiv`, `ncard_sep_answerSets_hs2asp`.
* Required items: `answerSets_hs2asp_superset_eq_image`, `requireConstraint`, `hs2aspWithRequired`,
  `isAnswerSet_hs2aspWithRequired_iff`, `answerSets_hs2aspWithRequired_eq_image`.
* Optimization: `IsOptimalMinimalHittingSetObj`, `IsOptimalAnswerSetObj`,
  `isOptimalAnswerSetObj_hs2asp_iff`, `setWeight`, `IsOptimalMinimalHittingSet`,
  `IsOptimalAnswerSet`, `isOptimalAnswerSet_hs2asp_iff`.
* Brave and cautious reasoning: `mem_sUnion_minimalHittingSets_iff`,
  `forall_mem_minimalHittingSets_iff`.
* Normal-program shifting and quadratic blowup: `ruleSize`, `shiftFactRules`,
  `card_shiftFactRules`, `sum_ruleSize_shiftFactRules`,
  `sum_ruleSize_shiftFactRules_hs2aspRule_of_injOn`, `shiftHs2asp`, `isNormal_shiftHs2asp`,
  `isAnswerSet_shiftHs2asp_iff`, `answerSets_shiftHs2asp_eq_image`.

## Source correspondence

* Section 3 (`section/methods.tex`, normal-program shifting and quadratic blowup): `ruleSize`,
  `shiftFactRules`, `card_shiftFactRules`, `sum_ruleSize_shiftFactRules`, `shiftHs2asp`,
  `isNormal_shiftHs2asp`, `isAnswerSet_shiftHs2asp_iff`, `answerSets_shiftHs2asp_eq_image`.
* Section 5 (`section/conclusion.tex`): `ncard_answerSets_hs2asp`,
  `answerSets_hs2asp_ncard_eq_image`, `sizeMinimalHittingSetsEquiv`, `hs2aspWithRequired`,
  `answerSets_hs2aspWithRequired_eq_image`, `isOptimalAnswerSetObj_hs2asp_iff`,
  `isOptimalAnswerSet_hs2asp_iff`, `mem_sUnion_minimalHittingSets_iff`,
  `forall_mem_minimalHittingSets_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_09194

variable {α β : Type*}

section CountingAndSize

/-- Counting correspondence: the number of answer sets of `hs2asp g S` equals the number of
minimal hitting sets of `coeFamily S`. -/
theorem ncard_answerSets_hs2asp {g : α → β} {S : Set (Finset α)}
    (hg : Set.InjOn g (setUniverse (coeFamily S))) :
    (hs2asp g S).answerSets.ncard = (minimalHittingSets (coeFamily S)).ncard :=
  (Set.ncard_congr' (minimalHittingSetsEquivAnswerSets hg)).symm

/-- When `S : Set (Finset α)` is finite, `(hs2asp g S).answerSets` is finite. -/
theorem finite_answerSets_hs2asp_of_finite {g : α → β} {S : Set (Finset α)} (hS : S.Finite) :
    (hs2asp g S).answerSets.Finite := by
  have hatoms : (hs2asp g S).atoms.Finite := by
    rw [atoms_hs2asp]; exact (finite_setUniverse_coeFamily_of_finite hS).image g
  exact hatoms.powerset.subset fun _ hM ↦
    Set.mem_powerset (AnswerSet.Program.subset_atoms_of_mem_answerSets hM)

/-- Any minimal hitting set `h` has the same cardinality as `g '' h` under universe injectivity. -/
theorem ncard_image_eq_of_mem_minimalHittingSets {g : α → β} {S : Set (Finset α)}
    (hg : Set.InjOn g (setUniverse (coeFamily S))) {h : Set α}
    (hh : h ∈ minimalHittingSets (coeFamily S)) : (g '' h).ncard = h.ncard :=
  (hg.mono (subset_setUniverse_of_mem_minimalHittingSets hh)).ncard_image

/-- Answer sets of `hs2asp g S` of size `k` correspond to minimal hitting sets of size `k`. -/
theorem answerSets_hs2asp_ncard_eq_image {g : α → β} {S : Set (Finset α)}
    (hg : Set.InjOn g (setUniverse (coeFamily S))) (k : ℕ) :
    {M ∈ (hs2asp g S).answerSets | M.ncard = k} =
      (Set.image g) '' {h ∈ minimalHittingSets (coeFamily S) | h.ncard = k} := by
  ext M
  simp only [Set.mem_sep_iff, mem_answerSets_hs2asp_iff hg, Set.mem_image]
  constructor
  · rintro ⟨⟨h, hh, rfl⟩, hcard⟩
    exact ⟨h, ⟨hh, by rwa [← ncard_image_eq_of_mem_minimalHittingSets hg hh]⟩, rfl⟩
  · rintro ⟨h, ⟨hh, hcard⟩, rfl⟩
    exact ⟨⟨h, hh, rfl⟩, by rwa [ncard_image_eq_of_mem_minimalHittingSets hg hh]⟩

/-- Explicit bijection between minimal hitting sets of size `k` and answer sets of `hs2asp g S`
of size `k`. -/
noncomputable def sizeMinimalHittingSetsEquiv {g : α → β} {S : Set (Finset α)}
    (hg : Set.InjOn g (setUniverse (coeFamily S))) (k : ℕ) :
    {h ∈ minimalHittingSets (coeFamily S) | h.ncard = k} ≃
      {M ∈ (hs2asp g S).answerSets | M.ncard = k} where
  toFun h :=
    ⟨g '' h.1, mhstoasp_part_one hg h.2.1,
      (ncard_image_eq_of_mem_minimalHittingSets hg h.2.1).trans h.2.2⟩
  invFun M :=
    ⟨g ⁻¹' M.1 ∩ setUniverse (coeFamily S), (mhstoasp_part_two hg M.2.1).1, by
      have ⟨hmin, himg⟩ := mhstoasp_part_two hg M.2.1
      rw [← ncard_image_eq_of_mem_minimalHittingSets hg hmin, himg]; exact M.2.2⟩
  left_inv h := Subtype.ext <| by
    have hEq := congrArg Subtype.val
      ((minimalHittingSetsEquivAnswerSets hg).symm_apply_apply ⟨h.1, h.2.1⟩)
    simpa only [minimalHittingSetsEquivAnswerSets_symm_apply,
      minimalHittingSetsEquivAnswerSets_apply] using hEq
  right_inv M := Subtype.ext (mhstoasp_part_two hg M.2.1).2

/-- Forward evaluation of `sizeMinimalHittingSetsEquiv`. -/
@[simp, grind =]
theorem sizeMinimalHittingSetsEquiv_apply {g : α → β} {S : Set (Finset α)}
    (hg : Set.InjOn g (setUniverse (coeFamily S))) (k : ℕ)
    (h : {h ∈ minimalHittingSets (coeFamily S) | h.ncard = k}) :
    (sizeMinimalHittingSetsEquiv hg k h).1 = g '' h.1 := by rfl

/-- Inverse evaluation of `sizeMinimalHittingSetsEquiv`. -/
@[simp, grind =]
theorem sizeMinimalHittingSetsEquiv_symm_apply {g : α → β} {S : Set (Finset α)}
    (hg : Set.InjOn g (setUniverse (coeFamily S))) (k : ℕ)
    (M : {M ∈ (hs2asp g S).answerSets | M.ncard = k}) :
    ((sizeMinimalHittingSetsEquiv hg k).symm M).1 =
      g ⁻¹' M.1 ∩ setUniverse (coeFamily S) := by rfl

/-- The number of answer sets of `hs2asp g S` of size `k` equals the number of minimal hitting
sets of size `k`. -/
theorem ncard_sep_answerSets_hs2asp {g : α → β} {S : Set (Finset α)}
    (hg : Set.InjOn g (setUniverse (coeFamily S))) (k : ℕ) :
    {M ∈ (hs2asp g S).answerSets | M.ncard = k}.ncard =
      {h ∈ minimalHittingSets (coeFamily S) | h.ncard = k}.ncard :=
  (Set.ncard_congr' (sizeMinimalHittingSetsEquiv hg k)).symm

end CountingAndSize

section RequiredItems

/-- Answer sets of `hs2asp g S` containing `g '' K` correspond to minimal hitting sets containing
`K`, for `K ⊆ setUniverse (coeFamily S)`. -/
theorem answerSets_hs2asp_superset_eq_image {g : α → β} {S : Set (Finset α)}
    (hg : Set.InjOn g (setUniverse (coeFamily S))) {K : Set α}
    (hK : K ⊆ setUniverse (coeFamily S)) :
    {M ∈ (hs2asp g S).answerSets | g '' K ⊆ M} =
      (Set.image g) '' {h ∈ minimalHittingSets (coeFamily S) | K ⊆ h} := by
  ext M
  simp only [Set.mem_sep_iff, mem_answerSets_hs2asp_iff hg, Set.mem_image]
  constructor
  · rintro ⟨⟨h, hh, rfl⟩, hsub⟩
    refine ⟨h, ⟨hh, fun a haK ↦ ?_⟩, rfl⟩
    obtain ⟨x, hxh, hxg⟩ := hsub ⟨a, haK, rfl⟩
    exact (hg (subset_setUniverse_of_mem_minimalHittingSets hh hxh) (hK haK) hxg) ▸ hxh
  · rintro ⟨h, ⟨hh, hsub⟩, rfl⟩
    exact ⟨⟨h, hh, rfl⟩, Set.image_mono hsub⟩

/-- Constrained minimal hitting sets containing an arbitrary set `K` when `g` is injective. -/
theorem answerSets_hs2asp_superset_eq_image_of_injective {g : α → β} {S : Set (Finset α)}
    (hg : Function.Injective g) (K : Set α) :
    {M ∈ (hs2asp g S).answerSets | g '' K ⊆ M} =
      (Set.image g) '' {h ∈ minimalHittingSets (coeFamily S) | K ⊆ h} := by
  ext M
  simp only [Set.mem_sep_iff, mem_answerSets_hs2asp_iff hg.injOn, Set.mem_image]
  constructor
  · rintro ⟨⟨h, hh, rfl⟩, hsub⟩
    exact ⟨h, ⟨hh, fun a haK ↦ hg.mem_set_image.mp (hsub ⟨a, haK, rfl⟩)⟩, rfl⟩
  · rintro ⟨h, ⟨hh, hsub⟩, rfl⟩
    exact ⟨⟨h, hh, rfl⟩, Set.image_mono hsub⟩

/-- ASP integrity constraint `⊥ ← not b` enforcing that atom `b` belongs to every model. -/
def requireConstraint (b : β) : AnswerSet.Rule β := ⟨∅, ∅, {b}⟩

/-- Definitional unfolding of `requireConstraint`. -/
theorem requireConstraint_def (b : β) : requireConstraint b = ⟨∅, ∅, {b}⟩ := by rfl

/-- The head of `requireConstraint b` is empty. -/
@[simp, grind =]
theorem head_requireConstraint (b : β) : (requireConstraint b).head = ∅ := by rfl

/-- The positive body of `requireConstraint b` is empty. -/
@[simp, grind =]
theorem posBody_requireConstraint (b : β) : (requireConstraint b).posBody = ∅ := by rfl

/-- The negative body of `requireConstraint b` is `{b}`. -/
@[simp, grind =]
theorem negBody_requireConstraint (b : β) : (requireConstraint b).negBody = {b} := by rfl

/-- Every `requireConstraint b` is a normal ASP rule. -/
theorem isNormal_requireConstraint (b : β) : (requireConstraint b).IsNormal := by
  rw [AnswerSet.Rule.isNormal_iff, head_requireConstraint, Finset.card_empty]
  exact Nat.zero_le 1

/-- Classical satisfaction of `requireConstraint b`: `M` satisfies `⊥ ← not b` iff `b ∈ M`. -/
theorem satisfies_requireConstraint_iff {b : β} {M : Set β} :
    (requireConstraint b).Satisfies M ↔ b ∈ M := by
  rw [AnswerSet.Rule.satisfies_iff_forall, head_requireConstraint, posBody_requireConstraint,
    negBody_requireConstraint]; simp

/-- The ASP program `hs2asp g S` augmented with integrity constraints `⊥ ← not g(a)` for each
required item `a ∈ K`. -/
noncomputable def hs2aspWithRequired (g : α → β) (S : Set (Finset α)) (K : Set α) :
    AnswerSet.Program β :=
  ⟨(hs2asp g S).rules ∪ (fun a ↦ requireConstraint (g a)) '' K⟩

/-- Definitional unfolding of `hs2aspWithRequired`. -/
theorem hs2aspWithRequired_def (g : α → β) (S : Set (Finset α)) (K : Set α) :
    hs2aspWithRequired g S K =
      ⟨(hs2asp g S).rules ∪ (fun a ↦ requireConstraint (g a)) '' K⟩ := by rfl

/-- `hs2aspWithRequired g S K` is head-cycle-free because every rule has an empty positive body. -/
theorem isHeadCycleFree_hs2aspWithRequired (g : α → β) (S : Set (Finset α)) (K : Set α) :
    (hs2aspWithRequired g S K).IsHeadCycleFree := by
  refine AnswerSet.Program.IsHeadCycleFree.of_forall_posBody_eq_empty fun r hr ↦ ?_
  rw [hs2aspWithRequired_def] at hr
  rcases hr with hr | ⟨a, _, rfl⟩
  · obtain ⟨s, _, rfl⟩ := mem_rules_hs2asp_iff.mp hr; exact posBody_hs2aspRule g s
  · exact posBody_requireConstraint (g a)

/-- `M` is a model of `hs2aspWithRequired g S K` iff `M` is a model of `hs2asp g S` containing
`g '' K`. -/
theorem isModel_hs2aspWithRequired_iff {g : α → β} {S : Set (Finset α)} {K : Set α} {M : Set β} :
    (hs2aspWithRequired g S K).IsModel M ↔ (hs2asp g S).IsModel M ∧ g '' K ⊆ M := by
  rw [AnswerSet.Program.isModel_iff, AnswerSet.Program.isModel_iff, hs2aspWithRequired_def]
  constructor
  · intro hmod
    refine ⟨fun r hr ↦ hmod r (Or.inl hr), ?_⟩
    rintro _ ⟨a, haK, rfl⟩; exact satisfies_requireConstraint_iff.mp (hmod _ (Or.inr ⟨a, haK, rfl⟩))
  · rintro ⟨hmod, hKM⟩ r (hr | ⟨a, haK, rfl⟩)
    · exact hmod r hr
    · exact satisfies_requireConstraint_iff.mpr (hKM ⟨a, haK, rfl⟩)

/-- Whenever `g '' K ⊆ M`, every integrity constraint `⊥ ← not g(a)` (`a ∈ K`) drops from the
Gelfond–Lifschitz reduct, leaving `(hs2aspWithRequired g S K).reduct M = hs2asp g S`. -/
theorem reduct_hs2aspWithRequired_of_subset {g : α → β} {S : Set (Finset α)} {K : Set α}
    {M : Set β} (hKM : g '' K ⊆ M) :
    (hs2aspWithRequired g S K).reduct M = hs2asp g S := by
  apply AnswerSet.Program.ext; ext r'
  rw [AnswerSet.Program.mem_reduct_iff, hs2aspWithRequired_def]
  constructor
  · rintro ⟨r, hr | ⟨a, haK, rfl⟩, hdisj, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := mem_rules_hs2asp_iff.mp hr
      rw [AnswerSet.Rule.reduct_eq_self_of_isPositive (isPositive_hs2aspRule g s)]
      exact mem_rules_hs2asp_iff.mpr ⟨s, hs, rfl⟩
    · have hneg : g a ∈ ((requireConstraint (g a)).negBody : Set β) := by
        rw [negBody_requireConstraint]; simp
      exact absurd (hKM ⟨a, haK, rfl⟩) (Set.disjoint_left.mp hdisj hneg)
  · intro hr'
    obtain ⟨s, hs, rfl⟩ := mem_rules_hs2asp_iff.mp hr'
    refine ⟨hs2aspRule g s, Or.inl (mem_rules_hs2asp_iff.mpr ⟨s, hs, rfl⟩), ?_, ?_⟩
    · rw [negBody_hs2aspRule, Finset.coe_empty]; simp
    · exact (AnswerSet.Rule.reduct_eq_self_of_isPositive (isPositive_hs2aspRule g s)).symm

/-- `M` is an answer set of `hs2aspWithRequired g S K` iff `M` is an answer set of `hs2asp g S`
containing `g '' K`. -/
theorem isAnswerSet_hs2aspWithRequired_iff {g : α → β} {S : Set (Finset α)} {K : Set α}
    {M : Set β} :
    (hs2aspWithRequired g S K).IsAnswerSet M ↔ (hs2asp g S).IsAnswerSet M ∧ g '' K ⊆ M := by
  rw [AnswerSet.Program.isAnswerSet_iff,
    AnswerSet.Program.isAnswerSet_iff_of_isPositive (isPositive_hs2asp g S),
    isModel_hs2aspWithRequired_iff]
  constructor
  · rintro ⟨⟨hmod, hKM⟩, hmin⟩
    rw [reduct_hs2aspWithRequired_of_subset hKM] at hmin; exact ⟨⟨hmod, hmin⟩, hKM⟩
  · rintro ⟨⟨hmod, hmin⟩, hKM⟩
    exact ⟨⟨hmod, hKM⟩, by rwa [reduct_hs2aspWithRequired_of_subset hKM]⟩

private theorem answerSets_hs2aspWithRequired_eq_sep (g : α → β) (S : Set (Finset α)) (K : Set α) :
    (hs2aspWithRequired g S K).answerSets = {M ∈ (hs2asp g S).answerSets | g '' K ⊆ M} := by
  ext M
  rw [AnswerSet.Program.mem_answerSets_iff, isAnswerSet_hs2aspWithRequired_iff, Set.mem_sep_iff,
    AnswerSet.Program.mem_answerSets_iff]

/-- Answer sets of `hs2aspWithRequired g S K` equal the `g`-images of minimal hitting sets
containing `K`, for `K ⊆ setUniverse (coeFamily S)`. -/
theorem answerSets_hs2aspWithRequired_eq_image {g : α → β} {S : Set (Finset α)}
    (hg : Set.InjOn g (setUniverse (coeFamily S))) {K : Set α}
    (hK : K ⊆ setUniverse (coeFamily S)) :
    (hs2aspWithRequired g S K).answerSets =
      (Set.image g) '' {h ∈ minimalHittingSets (coeFamily S) | K ⊆ h} := by
  rw [answerSets_hs2aspWithRequired_eq_sep, answerSets_hs2asp_superset_eq_image hg hK]

/-- Answer sets of `hs2aspWithRequired g S K` equal the `g`-images of minimal hitting sets
containing `K` for any `K : Set α` when `g` is globally injective. -/
theorem answerSets_hs2aspWithRequired_eq_image_of_injective {g : α → β} {S : Set (Finset α)}
    (hg : Function.Injective g) (K : Set α) :
    (hs2aspWithRequired g S K).answerSets =
      (Set.image g) '' {h ∈ minimalHittingSets (coeFamily S) | K ⊆ h} := by
  rw [answerSets_hs2aspWithRequired_eq_sep, answerSets_hs2asp_superset_eq_image_of_injective hg K]

end RequiredItems

section Optimization

/-- Predicate expressing that `h` minimizes objective `obj : Set α → W` over minimal hitting
sets of `S`. -/
def IsOptimalMinimalHittingSetObj {W : Type*} [LE W]
    (S : Set (Set α)) (obj : Set α → W) (h : Set α) : Prop :=
  h ∈ minimalHittingSets S ∧ ∀ h' ∈ minimalHittingSets S, obj h ≤ obj h'

/-- Definitional unfolding of `IsOptimalMinimalHittingSetObj`. -/
theorem isOptimalMinimalHittingSetObj_def {W : Type*} [LE W]
    (S : Set (Set α)) (obj : Set α → W) (h : Set α) :
    IsOptimalMinimalHittingSetObj S obj h =
      (h ∈ minimalHittingSets S ∧ ∀ h' ∈ minimalHittingSets S, obj h ≤ obj h') := by rfl

/-- Logical characterization of `IsOptimalMinimalHittingSetObj`. -/
@[simp, grind =]
theorem isOptimalMinimalHittingSetObj_iff {W : Type*} [LE W]
    {S : Set (Set α)} {obj : Set α → W} {h : Set α} :
    IsOptimalMinimalHittingSetObj S obj h ↔
      h ∈ minimalHittingSets S ∧ ∀ h' ∈ minimalHittingSets S, obj h ≤ obj h' := by rfl

/-- Predicate expressing that `M` minimizes objective `obj : Set β → W` over answer sets of `P`. -/
def IsOptimalAnswerSetObj {W : Type*} [LE W]
    (P : AnswerSet.Program β) (obj : Set β → W) (M : Set β) : Prop :=
  M ∈ P.answerSets ∧ ∀ M' ∈ P.answerSets, obj M ≤ obj M'

/-- Definitional unfolding of `IsOptimalAnswerSetObj`. -/
theorem isOptimalAnswerSetObj_def {W : Type*} [LE W]
    (P : AnswerSet.Program β) (obj : Set β → W) (M : Set β) :
    IsOptimalAnswerSetObj P obj M =
      (M ∈ P.answerSets ∧ ∀ M' ∈ P.answerSets, obj M ≤ obj M') := by rfl

/-- Logical characterization of `IsOptimalAnswerSetObj`. -/
@[simp, grind =]
theorem isOptimalAnswerSetObj_iff {W : Type*} [LE W]
    {P : AnswerSet.Program β} {obj : Set β → W} {M : Set β} :
    IsOptimalAnswerSetObj P obj M ↔
      M ∈ P.answerSets ∧ ∀ M' ∈ P.answerSets, obj M ≤ obj M' := by rfl

/-- General objective-function optimality correspondence: if `obj'` agrees with `obj` on images
of minimal hitting sets, then `g '' h` is `obj'`-optimal for `hs2asp g S` iff `h` is
`obj`-optimal for `coeFamily S`. -/
theorem isOptimalAnswerSetObj_hs2asp_iff {W : Type*} [LE W]
    {g : α → β} {S : Set (Finset α)} (hg : Set.InjOn g (setUniverse (coeFamily S)))
    {obj : Set α → W} {obj' : Set β → W}
    (hobj : ∀ h₀ ∈ minimalHittingSets (coeFamily S), obj' (g '' h₀) = obj h₀)
    {h : Set α} (hh : h ∈ minimalHittingSets (coeFamily S)) :
    IsOptimalAnswerSetObj (hs2asp g S) obj' (g '' h) ↔
      IsOptimalMinimalHittingSetObj (coeFamily S) obj h := by
  rw [isOptimalAnswerSetObj_iff, isOptimalMinimalHittingSetObj_iff]
  constructor
  · rintro ⟨_, hopt⟩
    refine ⟨hh, fun h' hh' ↦ ?_⟩
    have hle := hopt (g '' h') (mhstoasp_part_one hg hh'); rwa [hobj h hh, hobj h' hh'] at hle
  · rintro ⟨_, hopt⟩
    refine ⟨mhstoasp_part_one hg hh, fun M' hM' ↦ ?_⟩
    obtain ⟨h', hh', rfl⟩ := (mem_answerSets_hs2asp_iff hg).mp hM'
    have hle := hopt h' hh'; rwa [← hobj h hh, ← hobj h' hh'] at hle

/-- Full-set characterization of `obj'`-optimal answer sets of `hs2asp g S`. -/
theorem isOptimalAnswerSetObj_hs2asp_exists_iff {W : Type*} [LE W]
    {g : α → β} {S : Set (Finset α)} (hg : Set.InjOn g (setUniverse (coeFamily S)))
    {obj : Set α → W} {obj' : Set β → W}
    (hobj : ∀ h₀ ∈ minimalHittingSets (coeFamily S), obj' (g '' h₀) = obj h₀) {M : Set β} :
    IsOptimalAnswerSetObj (hs2asp g S) obj' M ↔
      ∃ h, IsOptimalMinimalHittingSetObj (coeFamily S) obj h ∧ g '' h = M := by
  constructor
  · intro hopt
    obtain ⟨h, hh, rfl⟩ := (mem_answerSets_hs2asp_iff hg).mp (isOptimalAnswerSetObj_iff.mp hopt).1
    exact ⟨h, (isOptimalAnswerSetObj_hs2asp_iff hg hobj hh).mp hopt, rfl⟩
  · rintro ⟨h, hopt, rfl⟩
    exact (isOptimalAnswerSetObj_hs2asp_iff hg hobj
      (isOptimalMinimalHittingSetObj_iff.mp hopt).1).mpr hopt

/-- Weight sum of a finite set `s : Set γ` under `w : γ → W` (`0` on infinite sets). -/
noncomputable def setWeight {γ W : Type*} [AddCommMonoid W] (w : γ → W) (s : Set γ) : W :=
  let _ := Classical.propDecidable
  if hs : s.Finite then ∑ x ∈ hs.toFinset, w x else 0

/-- Definitional unfolding of `setWeight`. -/
theorem setWeight_def {γ W : Type*} [AddCommMonoid W] (w : γ → W) (s : Set γ) :
    setWeight w s = @dite W s.Finite (Classical.propDecidable s.Finite)
      (fun hs ↦ ∑ x ∈ hs.toFinset, w x) (fun _ ↦ 0) := by rfl

/-- Evaluation of `setWeight` on a finite set `s`. -/
theorem setWeight_of_finite {γ W : Type*} [AddCommMonoid W] (w : γ → W) {s : Set γ}
    (hs : s.Finite) : setWeight w s = ∑ x ∈ hs.toFinset, w x := by
  classical
  rw [setWeight_def]; split_ifs; rfl

/-- Evaluation of `setWeight` on a coerced `Finset γ`. -/
@[simp, grind =]
theorem setWeight_coe_finset {γ W : Type*} [AddCommMonoid W] (w : γ → W) (s : Finset γ) :
    setWeight w (s : Set γ) = ∑ x ∈ s, w x := by
  rw [setWeight_of_finite w s.finite_toSet]
  have htf : s.finite_toSet.toFinset = s := by ext x; simp
  rw [htf]

/-- Invariance of `setWeight` under an injective map on a finite set `s`. -/
theorem setWeight_image_of_injOn {γ δ W : Type*} [AddCommMonoid W] {f : γ → δ} {s : Set γ}
    (hs : s.Finite) (hf : Set.InjOn f s) (w : δ → W) :
    setWeight w (f '' s) = setWeight (fun x ↦ w (f x)) s := by
  classical
  have himg : (f '' s).Finite := hs.image f
  rw [setWeight_of_finite w himg, setWeight_of_finite (fun x ↦ w (f x)) hs]
  have htoFinset : himg.toFinset = hs.toFinset.image f := by
    ext y; simp only [Set.Finite.mem_toFinset, Finset.mem_image, Set.mem_image]
  rw [htoFinset, Finset.sum_image]
  exact fun x hx y hy hxy ↦ hf (hs.mem_toFinset.mp hx) (hs.mem_toFinset.mp hy) hxy

/-- Predicate expressing that `h` is a minimum-weight minimal hitting set of `S`. -/
def IsOptimalMinimalHittingSet {W : Type*} [AddCommMonoid W] [LE W]
    (S : Set (Set α)) (w : α → W) (h : Set α) : Prop :=
  h ∈ minimalHittingSets S ∧ ∀ h' ∈ minimalHittingSets S, setWeight w h ≤ setWeight w h'

/-- Definitional unfolding of `IsOptimalMinimalHittingSet`. -/
theorem isOptimalMinimalHittingSet_def {W : Type*} [AddCommMonoid W] [LE W]
    (S : Set (Set α)) (w : α → W) (h : Set α) :
    IsOptimalMinimalHittingSet S w h =
      (h ∈ minimalHittingSets S ∧ ∀ h' ∈ minimalHittingSets S, setWeight w h ≤ setWeight w h') := by
  rfl

/-- Logical characterization of `IsOptimalMinimalHittingSet`. -/
@[simp, grind =]
theorem isOptimalMinimalHittingSet_iff {W : Type*} [AddCommMonoid W] [LE W]
    {S : Set (Set α)} {w : α → W} {h : Set α} :
    IsOptimalMinimalHittingSet S w h ↔
      h ∈ minimalHittingSets S ∧ ∀ h' ∈ minimalHittingSets S, setWeight w h ≤ setWeight w h' := by
  rfl

/-- Weighted minimal hitting set optimality coincides with `IsOptimalMinimalHittingSetObj`. -/
theorem isOptimalMinimalHittingSet_iff_obj {W : Type*} [AddCommMonoid W] [LE W]
    {S : Set (Set α)} {w : α → W} {h : Set α} :
    IsOptimalMinimalHittingSet S w h ↔ IsOptimalMinimalHittingSetObj S (setWeight w) h := by rfl

/-- Predicate expressing that `M` is a minimum-weight answer set of `P`. -/
def IsOptimalAnswerSet {W : Type*} [AddCommMonoid W] [LE W]
    (P : AnswerSet.Program β) (w : β → W) (M : Set β) : Prop :=
  M ∈ P.answerSets ∧ ∀ M' ∈ P.answerSets, setWeight w M ≤ setWeight w M'

/-- Definitional unfolding of `IsOptimalAnswerSet`. -/
theorem isOptimalAnswerSet_def {W : Type*} [AddCommMonoid W] [LE W]
    (P : AnswerSet.Program β) (w : β → W) (M : Set β) :
    IsOptimalAnswerSet P w M =
      (M ∈ P.answerSets ∧ ∀ M' ∈ P.answerSets, setWeight w M ≤ setWeight w M') := by rfl

/-- Logical characterization of `IsOptimalAnswerSet`. -/
@[simp, grind =]
theorem isOptimalAnswerSet_iff {W : Type*} [AddCommMonoid W] [LE W]
    {P : AnswerSet.Program β} {w : β → W} {M : Set β} :
    IsOptimalAnswerSet P w M ↔
      M ∈ P.answerSets ∧ ∀ M' ∈ P.answerSets, setWeight w M ≤ setWeight w M' := by rfl

/-- Weighted answer-set optimality coincides with `IsOptimalAnswerSetObj`. -/
theorem isOptimalAnswerSet_iff_obj {W : Type*} [AddCommMonoid W] [LE W]
    {P : AnswerSet.Program β} {w : β → W} {M : Set β} :
    IsOptimalAnswerSet P w M ↔ IsOptimalAnswerSetObj P (setWeight w) M := by rfl

private theorem setWeight_image_eq_of_mem_minimalHittingSets {W : Type*} [AddCommMonoid W]
    {g : α → β} {S : Set (Finset α)} (hS : S.Finite)
    (hg : Set.InjOn g (setUniverse (coeFamily S)))
    {w : α → W} {w' : β → W} (hw : ∀ a ∈ setUniverse (coeFamily S), w' (g a) = w a)
    {h₀ : Set α} (hh₀ : h₀ ∈ minimalHittingSets (coeFamily S)) :
    setWeight w' (g '' h₀) = setWeight w h₀ := by
  have hfin : h₀.Finite := (mem_minimalHittingSets_iff.mp hh₀).finite_of_finite hS
  have hsub : h₀ ⊆ setUniverse (coeFamily S) := subset_setUniverse_of_mem_minimalHittingSets hh₀
  rw [setWeight_image_of_injOn hfin (hg.mono hsub) w', setWeight_of_finite _ hfin,
    setWeight_of_finite _ hfin]
  exact Finset.sum_congr rfl fun a ha ↦ hw a (hsub (hfin.mem_toFinset.mp ha))

/-- Optimal hitting set correspondence for additive weights on a finite family `S`. -/
theorem isOptimalAnswerSet_hs2asp_iff {W : Type*} [AddCommMonoid W] [LE W]
    {g : α → β} {S : Set (Finset α)} (hS : S.Finite)
    (hg : Set.InjOn g (setUniverse (coeFamily S)))
    {w : α → W} {w' : β → W} (hw : ∀ a ∈ setUniverse (coeFamily S), w' (g a) = w a)
    {h : Set α} (hh : h ∈ minimalHittingSets (coeFamily S)) :
    IsOptimalAnswerSet (hs2asp g S) w' (g '' h) ↔
      IsOptimalMinimalHittingSet (coeFamily S) w h := by
  rw [isOptimalAnswerSet_iff_obj, isOptimalMinimalHittingSet_iff_obj]
  exact isOptimalAnswerSetObj_hs2asp_iff hg
    (fun _ hh₀ ↦ setWeight_image_eq_of_mem_minimalHittingSets hS hg hw hh₀) hh

/-- Full-set characterization of minimum-weight answer sets of `hs2asp g S`. -/
theorem isOptimalAnswerSet_hs2asp_exists_iff {W : Type*} [AddCommMonoid W] [LE W]
    {g : α → β} {S : Set (Finset α)} (hS : S.Finite)
    (hg : Set.InjOn g (setUniverse (coeFamily S)))
    {w : α → W} {w' : β → W} (hw : ∀ a ∈ setUniverse (coeFamily S), w' (g a) = w a)
    {M : Set β} :
    IsOptimalAnswerSet (hs2asp g S) w' M ↔
      ∃ h, IsOptimalMinimalHittingSet (coeFamily S) w h ∧ g '' h = M := by
  rw [isOptimalAnswerSet_iff_obj]
  simpa only [isOptimalMinimalHittingSet_iff_obj] using
    isOptimalAnswerSetObj_hs2asp_exists_iff hg
      (fun _ hh₀ ↦ setWeight_image_eq_of_mem_minimalHittingSets hS hg hw hh₀) (M := M)

end Optimization

section BraveAndCautious

/-- Brave reasoning correspondence on `setUniverse (coeFamily S)`. -/
theorem mem_sUnion_minimalHittingSets_iff {g : α → β} {S : Set (Finset α)}
    (hg : Set.InjOn g (setUniverse (coeFamily S))) {a : α} (ha : a ∈ setUniverse (coeFamily S)) :
    (∃ h ∈ minimalHittingSets (coeFamily S), a ∈ h) ↔
      ∃ M ∈ (hs2asp g S).answerSets, g a ∈ M := by
  constructor
  · rintro ⟨h, hh, hah⟩; exact ⟨g '' h, mhstoasp_part_one hg hh, ⟨a, hah, rfl⟩⟩
  · rintro ⟨M, hM, hga⟩
    obtain ⟨h, hh, rfl⟩ := (mem_answerSets_hs2asp_iff hg).mp hM
    obtain ⟨x, hxh, hxg⟩ := hga
    exact ⟨h, hh, (hg (subset_setUniverse_of_mem_minimalHittingSets hh hxh) ha hxg) ▸ hxh⟩

/-- Brave reasoning correspondence for arbitrary elements `a` when `g` is globally injective. -/
theorem mem_sUnion_minimalHittingSets_iff_of_injective {g : α → β} {S : Set (Finset α)}
    (hg : Function.Injective g) (a : α) :
    (∃ h ∈ minimalHittingSets (coeFamily S), a ∈ h) ↔
      ∃ M ∈ (hs2asp g S).answerSets, g a ∈ M := by
  constructor
  · rintro ⟨h, hh, hah⟩; exact ⟨g '' h, mhstoasp_part_one hg.injOn hh, ⟨a, hah, rfl⟩⟩
  · rintro ⟨M, hM, hga⟩
    obtain ⟨h, hh, rfl⟩ := (mem_answerSets_hs2asp_iff hg.injOn).mp hM
    exact ⟨h, hh, hg.mem_set_image.mp hga⟩

/-- Cautious reasoning correspondence on `setUniverse (coeFamily S)`. -/
theorem forall_mem_minimalHittingSets_iff {g : α → β} {S : Set (Finset α)}
    (hg : Set.InjOn g (setUniverse (coeFamily S))) {a : α} (ha : a ∈ setUniverse (coeFamily S)) :
    (∀ h ∈ minimalHittingSets (coeFamily S), a ∈ h) ↔
      ∀ M ∈ (hs2asp g S).answerSets, g a ∈ M := by
  constructor
  · intro hall M hM
    obtain ⟨h, hh, rfl⟩ := (mem_answerSets_hs2asp_iff hg).mp hM; exact ⟨a, hall h hh, rfl⟩
  · intro hall h hh
    obtain ⟨x, hxh, hxg⟩ := hall (g '' h) (mhstoasp_part_one hg hh)
    exact (hg (subset_setUniverse_of_mem_minimalHittingSets hh hxh) ha hxg) ▸ hxh

/-- Cautious reasoning correspondence for arbitrary elements `a` when `g` is globally injective. -/
theorem forall_mem_minimalHittingSets_iff_of_injective {g : α → β} {S : Set (Finset α)}
    (hg : Function.Injective g) (a : α) :
    (∀ h ∈ minimalHittingSets (coeFamily S), a ∈ h) ↔
      ∀ M ∈ (hs2asp g S).answerSets, g a ∈ M := by
  constructor
  · intro hall M hM
    obtain ⟨h, hh, rfl⟩ := (mem_answerSets_hs2asp_iff hg.injOn).mp hM; exact ⟨a, hall h hh, rfl⟩
  · intro hall h hh
    exact hg.mem_set_image.mp (hall (g '' h) (mhstoasp_part_one hg.injOn hh))

end BraveAndCautious

section ShiftingTranslation

/-- Literal count (size) of an ASP rule `r`, equal to `|r.head| + |r.posBody| + |r.negBody|`. -/
def ruleSize (r : AnswerSet.Rule β) : ℕ :=
  r.head.card + r.posBody.card + r.negBody.card

/-- Definitional unfolding of `ruleSize`. -/
theorem ruleSize_def (r : AnswerSet.Rule β) :
    ruleSize r = r.head.card + r.posBody.card + r.negBody.card := by rfl

/-- The literal count of a disjunctive fact rule `factRule H` equals `H.card`. -/
@[simp, grind =]
theorem ruleSize_factRule (H : Finset β) : ruleSize (factRule H) = H.card := by
  rw [ruleSize_def, head_factRule, posBody_factRule, negBody_factRule]; simp

/-- Normal-program shifting translation of a disjunctive fact rule with head `H`:
keeps `factRule ∅` when `H = ∅`, and produces `{a ← not (H \ {a}) | a ∈ H}` otherwise. -/
noncomputable def shiftFactRules (H : Finset β) : Finset (AnswerSet.Rule β) :=
  let _ := Classical.decEq β; let _ := Classical.decEq (AnswerSet.Rule β)
  if H = ∅ then {factRule ∅} else H.image (fun a ↦ ⟨{a}, ∅, H.erase a⟩)

/-- Definitional unfolding of `shiftFactRules`. -/
theorem shiftFactRules_def (H : Finset β) :
    shiftFactRules H =
      let _ := Classical.decEq β; let _ := Classical.decEq (AnswerSet.Rule β)
      if H = ∅ then {factRule ∅} else H.image (fun a ↦ ⟨{a}, ∅, H.erase a⟩) := by rfl

private theorem shiftFactRules_eq_image_of_nonempty {H : Finset β} (hH : H.Nonempty) :
    shiftFactRules H =
      let _ := Classical.decEq β; let _ := Classical.decEq (AnswerSet.Rule β)
      H.image (fun a ↦ ⟨{a}, ∅, H.erase a⟩) := by
  let _ := Classical.decEq β; let _ := Classical.decEq (AnswerSet.Rule β)
  rw [shiftFactRules_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hH.ne_empty

private theorem shiftFactRules_empty : shiftFactRules (∅ : Finset β) = {factRule ∅} := by
  let _ := Classical.decEq β; let _ := Classical.decEq (AnswerSet.Rule β)
  rw [shiftFactRules_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private theorem shiftRule_inj (H : Finset β) :
    Function.Injective (fun a : β ↦
      let _ := Classical.decEq β; (⟨{a}, ∅, H.erase a⟩ : AnswerSet.Rule β)) := fun _ _ h ↦
  Finset.singleton_injective (congrArg AnswerSet.Rule.head h)

/-- For nonempty `H`, shifting produces exactly `H.card` normal rules. -/
theorem card_shiftFactRules {H : Finset β} (hH : H.Nonempty) :
    (shiftFactRules H).card = H.card := by
  let _ := Classical.decEq β; let _ := Classical.decEq (AnswerSet.Rule β)
  rw [shiftFactRules_eq_image_of_nonempty hH]
  exact Finset.card_image_of_injective H (shiftRule_inj H)

/-- Quadratic blowup of shifting: for nonempty `H`, the total literal count of the shifted normal
rules equals `H.card ^ 2` (compared to `H.card` for `factRule H`). -/
theorem sum_ruleSize_shiftFactRules {H : Finset β} (hH : H.Nonempty) :
    ∑ r ∈ shiftFactRules H, ruleSize r = H.card ^ 2 := by
  let _ := Classical.decEq β; let _ := Classical.decEq (AnswerSet.Rule β)
  rw [shiftFactRules_eq_image_of_nonempty hH, Finset.sum_image fun _ _ _ _ h ↦ shiftRule_inj H h]
  have hterm : ∀ a ∈ H, ruleSize (⟨{a}, ∅, H.erase a⟩ : AnswerSet.Rule β) = H.card := by
    intro a ha
    rw [ruleSize_def]
    simp only [Finset.card_singleton, Finset.card_empty, add_zero, Finset.card_erase_of_mem ha]
    have hpos : 1 ≤ H.card := Finset.one_le_card.mpr ⟨a, ha⟩; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, sq]

/-- Quadratic blowup for `hs2aspRule g s`: if `s` is nonempty and `g` is injective on `s`, the
shifted normal rules for `hs2aspRule g s` have total literal count `s.card ^ 2`. -/
theorem sum_ruleSize_shiftFactRules_hs2aspRule_of_injOn {g : α → β} {s : Finset α}
    (hs : s.Nonempty) (hg : Set.InjOn g (s : Set α)) :
    ∑ r ∈ shiftFactRules (hs2aspRule g s).head, ruleSize r = s.card ^ 2 := by
  obtain ⟨a, ha⟩ := hs
  have hne : (hs2aspRule g s).head.Nonempty := ⟨g a, mem_head_hs2aspRule_iff.mpr ⟨a, ha, rfl⟩⟩
  rw [sum_ruleSize_shiftFactRules hne, card_head_hs2aspRule_of_injOn hg]

/-- The shifted normal ASP program obtained by applying `shiftFactRules` to every rule of
`hs2asp g S`. -/
noncomputable def shiftHs2asp (g : α → β) (S : Set (Finset α)) : AnswerSet.Program β :=
  ⟨⋃ s ∈ S, (shiftFactRules (hs2aspRule g s).head : Set (AnswerSet.Rule β))⟩

/-- Definitional unfolding of `shiftHs2asp`. -/
theorem shiftHs2asp_def (g : α → β) (S : Set (Finset α)) :
    shiftHs2asp g S =
      ⟨⋃ s ∈ S, (shiftFactRules (hs2aspRule g s).head : Set (AnswerSet.Rule β))⟩ := by rfl

private theorem mem_rules_shiftHs2asp_iff {g : α → β} {S : Set (Finset α)} {r : AnswerSet.Rule β} :
    r ∈ (shiftHs2asp g S).rules ↔ ∃ s ∈ S, r ∈ shiftFactRules (hs2aspRule g s).head := by
  rw [shiftHs2asp_def]; simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]

/-- Every rule in `shiftHs2asp g S` is normal (`head.card ≤ 1`). -/
theorem isNormal_shiftHs2asp (g : α → β) (S : Set (Finset α)) : (shiftHs2asp g S).IsNormal := by
  let _ := Classical.decEq β; let _ := Classical.decEq (AnswerSet.Rule β)
  rw [AnswerSet.Program.isNormal_iff]
  intro r hr
  obtain ⟨s, _, hr⟩ := mem_rules_shiftHs2asp_iff.mp hr
  by_cases hH : (hs2aspRule g s).head = ∅
  · rw [hH, shiftFactRules_empty, Finset.mem_singleton] at hr; subst hr
    rw [AnswerSet.Rule.isNormal_iff, head_factRule, Finset.card_empty]; exact Nat.zero_le 1
  · rw [shiftFactRules_eq_image_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hH),
      Finset.mem_image] at hr
    obtain ⟨_, _, rfl⟩ := hr; rw [AnswerSet.Rule.isNormal_iff]; simp

/-- `shiftHs2asp g S` is head-cycle-free because it is normal. -/
theorem isHeadCycleFree_shiftHs2asp (g : α → β) (S : Set (Finset α)) :
    (shiftHs2asp g S).IsHeadCycleFree :=
  (isNormal_shiftHs2asp g S).isHeadCycleFree

private theorem forall_satisfies_shiftFactRules_iff {H : Finset β} {M : Set β} :
    (∀ r ∈ shiftFactRules H, r.Satisfies M) ↔ (factRule H).Satisfies M := by
  let _ := Classical.decEq β; let _ := Classical.decEq (AnswerSet.Rule β)
  by_cases hH : H = ∅
  · subst hH; rw [shiftFactRules_empty]; simp
  · have hne : H.Nonempty := Finset.nonempty_iff_ne_empty.mpr hH
    rw [shiftFactRules_eq_image_of_nonempty hne, satisfies_factRule_iff]
    constructor
    · intro hsat
      obtain ⟨a, haH⟩ := hne
      have hrule := hsat _ (Finset.mem_image_of_mem _ haH)
      rw [AnswerSet.Rule.satisfies_iff_forall] at hrule
      by_cases hother : ∃ c ∈ H.erase a, c ∈ M
      · obtain ⟨c, hc, hcM⟩ := hother; exact ⟨c, Finset.mem_of_mem_erase hc, hcM⟩
      · push Not at hother
        obtain ⟨x, hx, hxM⟩ := hrule (fun _ hb ↦ absurd hb (Finset.notMem_empty _)) hother
        exact ⟨a, haH, Finset.mem_singleton.mp hx ▸ hxM⟩
    · rintro ⟨x, hxH, hxM⟩ r hr
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hr
      rw [AnswerSet.Rule.satisfies_iff_forall]
      intro _ hneg
      by_cases hxa : x = a
      · exact ⟨a, Finset.mem_singleton_self a, hxa ▸ hxM⟩
      · exact absurd hxM (hneg x (Finset.mem_erase.mpr ⟨hxa, hxH⟩))

/-- Classical model equivalence between `shiftHs2asp g S` and `hs2asp g S`. -/
theorem isModel_shiftHs2asp_iff {g : α → β} {S : Set (Finset α)} {M : Set β} :
    (shiftHs2asp g S).IsModel M ↔ (hs2asp g S).IsModel M := by
  rw [AnswerSet.Program.isModel_iff, AnswerSet.Program.isModel_iff]
  constructor
  · intro hmod r hr
    obtain ⟨s, hs, rfl⟩ := mem_rules_hs2asp_iff.mp hr
    have hsat := forall_satisfies_shiftFactRules_iff.mp fun r' hr' ↦
      hmod r' (mem_rules_shiftHs2asp_iff.mpr ⟨s, hs, hr'⟩)
    exact (AnswerSet.Rule.satisfies_of_isFact (isFact_hs2aspRule g s)).mpr
      (satisfies_factRule_iff.mp hsat)
  · intro hmod r hr
    obtain ⟨s, hs, hr⟩ := mem_rules_shiftHs2asp_iff.mp hr
    have hsat : (factRule (hs2aspRule g s).head).Satisfies M :=
      satisfies_factRule_iff.mpr <|
        (AnswerSet.Rule.satisfies_of_isFact (isFact_hs2aspRule g s)).mp
          (hmod _ (mem_rules_hs2asp_iff.mpr ⟨s, hs, rfl⟩))
    exact forall_satisfies_shiftFactRules_iff.mpr hsat r hr

/-- Answer-set equivalence between the shifted normal program `shiftHs2asp g S` and `hs2asp g S`. -/
theorem isAnswerSet_shiftHs2asp_iff {g : α → β} {S : Set (Finset α)} {M : Set β} :
    (shiftHs2asp g S).IsAnswerSet M ↔ (hs2asp g S).IsAnswerSet M := by
  let _ := Classical.decEq β; let _ := Classical.decEq (AnswerSet.Rule β)
  rw [AnswerSet.Program.isAnswerSet_iff,
    AnswerSet.Program.isAnswerSet_iff_of_isPositive (isPositive_hs2asp g S),
    isModel_shiftHs2asp_iff]
  constructor
  · rintro ⟨hmod, hmin⟩
    exact ⟨hmod, fun M' hss hM' ↦ hmin M' hss
      (AnswerSet.Program.isModel_reduct_of_subset hss.subset (isModel_shiftHs2asp_iff.mpr hM'))⟩
  · rintro ⟨hmod, hmin⟩
    refine ⟨hmod, fun M' hss hM'red ↦ ?_⟩
    obtain ⟨a, haM, haM'⟩ := Set.exists_of_ssubset hss
    have hdiff_ss : M \ {a} ⊂ M := ssubset_iff_subset_ne.mpr
      ⟨Set.sdiff_subset, fun heq ↦ (heq.symm ▸ haM).2 rfl⟩
    have hnotmod : ¬ (hs2asp g S).IsModel (M \ {a}) := hmin (M \ {a}) hdiff_ss
    rw [AnswerSet.Program.isModel_iff] at hnotmod; push Not at hnotmod
    obtain ⟨r, hr, hnsat⟩ := hnotmod
    obtain ⟨s, hs, rfl⟩ := mem_rules_hs2asp_iff.mp hr
    have ⟨x, hxH, hxM⟩ := (AnswerSet.Rule.satisfies_of_isFact (isFact_hs2aspRule g s)).mp
      (AnswerSet.Program.isModel_iff.mp hmod _ (mem_rules_hs2asp_iff.mpr ⟨s, hs, rfl⟩))
    rw [AnswerSet.Rule.satisfies_of_isFact (isFact_hs2aspRule g s)] at hnsat; push Not at hnsat
    have huniq : ∀ y ∈ (hs2aspRule g s).head, y ∈ M → y = a := fun y hyH hyM ↦ by
      by_contra hne; exact hnsat y hyH ⟨hyM, hne⟩
    have haH : a ∈ (hs2aspRule g s).head := huniq x hxH hxM ▸ hxH
    let r₀ : AnswerSet.Rule β := ⟨{a}, ∅, (hs2aspRule g s).head.erase a⟩
    have hr₀ : r₀ ∈ (shiftHs2asp g S).rules := mem_rules_shiftHs2asp_iff.mpr ⟨s, hs, by
      rw [shiftFactRules_eq_image_of_nonempty ⟨a, haH⟩]
      exact Finset.mem_image_of_mem _ haH⟩
    have hdisj : Disjoint (r₀.negBody : Set β) M := Set.disjoint_left.mpr fun c hc hcM ↦ by
      rw [Finset.mem_coe, Finset.mem_erase] at hc; exact hc.1 (huniq c hc.2 hcM)
    have hsatM' : r₀.reduct.Satisfies M' := AnswerSet.Program.isModel_iff.mp hM'red r₀.reduct
      (AnswerSet.Program.mem_reduct_iff.mpr ⟨r₀, hr₀, hdisj, rfl⟩)
    rw [AnswerSet.Rule.satisfies_reduct_iff] at hsatM'
    obtain ⟨z, hz, hzM'⟩ := hsatM' fun _ hb ↦ absurd hb (Finset.notMem_empty _)
    exact haM' (Finset.mem_singleton.mp hz ▸ hzM')

/-- The shifted normal program `shiftHs2asp g S` has the exact same answer sets as `hs2asp g S`. -/
theorem answerSets_shiftHs2asp (g : α → β) (S : Set (Finset α)) :
    (shiftHs2asp g S).answerSets = (hs2asp g S).answerSets := by
  ext M; simp only [AnswerSet.Program.mem_answerSets_iff, isAnswerSet_shiftHs2asp_iff]

/-- Under injectivity on `setUniverse (coeFamily S)`, the answer sets of `shiftHs2asp g S`
coincide with the `g`-images of minimal hitting sets of `coeFamily S`. -/
theorem answerSets_shiftHs2asp_eq_image {g : α → β} {S : Set (Finset α)}
    (hg : Set.InjOn g (setUniverse (coeFamily S))) :
    (shiftHs2asp g S).answerSets = (Set.image g) '' minimalHittingSets (coeFamily S) := by
  rw [answerSets_shiftHs2asp, answerSets_hs2asp_eq_image hg]

end ShiftingTranslation

end Papers.arxiv_2507_09194
