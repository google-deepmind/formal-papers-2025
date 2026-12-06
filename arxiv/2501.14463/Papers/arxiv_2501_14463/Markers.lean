module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barbieri, Nicanor
   Carrasco-Vargas, Paola Rivera-Burgos, "The automorphism group of a strongly irreducible
   subshift on a group", arXiv:2501.14463, https://arxiv.org/abs/2501.14463. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14463.StronglyIrreducible
public import PaperLib.GroupTheory.Growth.Basic

import Mathlib.Basic.Countable.Defs
import Mathlib.Data.List.TFAE
import Mathlib.Tactic.Linarith

/-!
# Markers on Infinite Groups, Pattern Overlaps, and Word Rings

This module formalizes the general theory of pattern overlaps, markers, markable subshifts,
monotone exhaustion characterizations on countably infinite groups, and word-metric rings from
Section 3 (lines 660–777) of Barbieri, Carrasco-Vargas, and Rivera-Burgos,
*"The automorphism group of a strongly irreducible subshift on a group"* (`arXiv:2501.14463`),
under standard Lean axioms.

## Main declarations

* Decidable-equality-free finite set difference `finsetSdiff` and pattern overlap predicate
  `IsGOverlapping`, together with `obs_monotony_of_overlappings` and
  `obs_patterns_with_overlappings`.
* `(Y, W)`-markers `IsMarker` and markable subshifts `IsMarkable`.
* Non-faithful example `z2VerticalSubshift` (`isMarkable_z2VerticalSubshift` vs. universal
  `(0, 1)`-overlap `isGOverlapping_z2VerticalSubshift`) and subsingleton markability
  `isMarkable_of_subsingleton`.
* Marker completion `obs_markers_can_be_completed` and four-way equivalence
  `prop_alternative_notions_for_markers` on countably infinite groups.
* Word-metric rings `wordRing`, geodesic splitting helpers `exists_wordLength_split` and
  `exists_wordLength_eq_of_le`, and `lem_most_very_ugliest`.

## Source correspondence

* `main.tex` (`arXiv:2501.14463v1`):
  * Pattern overlaps (lines 665, 756–761): `IsGOverlapping`,
    `obs_monotony_of_overlappings`,
    `obs_patterns_with_overlappings`.
  * Markers and markability (lines 669–716): `IsMarker`,
    `IsMarkable`, `z2VerticalSubshift`
    (lines 688–690), `isMarkable_of_subsingleton` (lines 692–694),
    `obs_markers_can_be_completed`,
    `prop_alternative_notions_for_markers`.
  * Word rings and annulus intersection (lines 667, 763–777): `wordRing`,
    `lem_most_very_ugliest`.

## Formalization Notes

None in lines 660–777.
-/

public section

namespace Papers.arxiv_2501_14463

open Set SymbolicDynamics.FullShift
open scoped Pointwise

/-! ### 1. Classical finite set difference and pattern overlaps -/

section Overlaps

/-- Finite set difference `W \ Y` defined without a `[DecidableEq G]` typeclass parameter so that
pattern types `finsetSdiff W Y → A` carry no `DecidableEq` instance dependence. -/
@[nolint defsWithUnderscore]
noncomputable def finsetSdiff {G : Type*} (W Y : Finset G) : Finset G :=
  @Finset.filter G (· ∉ Y) (fun _ ↦ Classical.propDecidable _) W

/-- Membership characterization for `finsetSdiff W Y`. -/
@[simp]
theorem mem_finsetSdiff {G : Type*} {W Y : Finset G} {g : G} :
    g ∈ finsetSdiff W Y ↔ g ∈ W ∧ g ∉ Y :=
  @Finset.mem_filter G (· ∉ Y) (fun _ ↦ Classical.propDecidable _) W g

/-- Under any `[DecidableEq G]` instance, `finsetSdiff W Y` coincides with `W \ Y`. -/
theorem finsetSdiff_eq {G : Type*} [DecidableEq G] (W Y : Finset G) :
    finsetSdiff W Y = W \ Y := by
  ext g
  simp

/-- Coercion of `finsetSdiff W Y` to `Set G`. -/
@[simp]
theorem coe_finsetSdiff {G : Type*} (W Y : Finset G) :
    ((finsetSdiff W Y : Finset G) : Set G) = (W : Set G) \ (Y : Set G) := by
  ext g
  simp

/-- `finsetSdiff W Y` is always a subset of `W`. -/
theorem finsetSdiff_subset {G : Type*} (W Y : Finset G) : finsetSdiff W Y ⊆ W :=
  fun _ hg ↦ (mem_finsetSdiff.mp hg).1

/-- Monotonicity of `finsetSdiff` covariant in `W` and contravariant in `Y`. -/
theorem finsetSdiff_subset_finsetSdiff {G : Type*} {W₁ W₂ Y₁ Y₂ : Finset G}
    (hW : W₁ ⊆ W₂) (hY : Y₂ ⊆ Y₁) : finsetSdiff W₁ Y₁ ⊆ finsetSdiff W₂ Y₂ :=
  fun _ hg ↦ mem_finsetSdiff.mpr
    ⟨hW (mem_finsetSdiff.mp hg).1, fun hy ↦ (mem_finsetSdiff.mp hg).2 (hY hy)⟩

/-- Whenever `Y ⊂ W`, `finsetSdiff W Y` is nonempty. -/
theorem finsetSdiff_nonempty_of_ssubset {G : Type*} {Y W : Finset G} (h : Y ⊂ W) :
    (finsetSdiff W Y).Nonempty := by
  classical
  rw [finsetSdiff_eq]
  exact Finset.sdiff_nonempty.mpr h.not_subset

/-- A pattern `p : F → A` is **`g`-overlapping** if `p` agrees with its left translate `g • p` on
the overlap `F ∩ g • F`, i.e., `p h = p (g⁻¹ * h)` whenever both `h` and `g⁻¹ * h` lie in `F`. -/
@[nolint defsWithUnderscore]
def IsGOverlapping {A G : Type*} [Group G] (g : G) {F : Finset G} (p : F → A) : Prop :=
  ∀ (h : G) (hf : h ∈ F) (hgf : g⁻¹ * h ∈ F), p ⟨h, hf⟩ = p ⟨g⁻¹ * h, hgf⟩

/-- Definitional expansion of `IsGOverlapping`. -/
theorem isGOverlapping_def {A G : Type*} [Group G] (g : G) {F : Finset G} (p : F → A) :
    IsGOverlapping g p =
      ∀ (h : G) (hf : h ∈ F) (hgf : g⁻¹ * h ∈ F), p ⟨h, hf⟩ = p ⟨g⁻¹ * h, hgf⟩ := (rfl)

/-- Logical characterization of `IsGOverlapping`. -/
@[simp]
theorem isGOverlapping_iff {A G : Type*} [Group G] {g : G} {F : Finset G} {p : F → A} :
    IsGOverlapping g p ↔
      ∀ (h : G) (hf : h ∈ F) (hgf : g⁻¹ * h ∈ F), p ⟨h, hf⟩ = p ⟨g⁻¹ * h, hgf⟩ := Iff.rfl

/-- Characterization of `IsGOverlapping g p` via pointwise agreement with `shiftPat g p` on
`F ∩ (g • F)`. -/
theorem isGOverlapping_iff_shiftPat {A G : Type*} [Group G] [DecidableEq G] {g : G}
    {F : Finset G} {p : F → A} :
    IsGOverlapping g p ↔
      ∀ (h : G) (hf : h ∈ F) (hgf : h ∈ g • F), p ⟨h, hf⟩ = shiftPat g p ⟨h, hgf⟩ := by
  constructor
  · intro hover h hf hgf
    rcases Finset.mem_smul_finset.mp hgf with ⟨t, ht, hgt⟩
    rw [smul_eq_mul] at hgt
    have hginv : g⁻¹ * h ∈ F := by simpa [← hgt] using ht
    rw [shiftPat_apply g p ⟨h, hgf⟩ hginv]
    exact hover h hf hginv
  · intro hshift h hf hginv
    have hgf : h ∈ g • F := by
      refine Finset.mem_smul_finset.mpr ⟨g⁻¹ * h, hginv, ?_⟩
      simp
    have heq := hshift h hf hgf
    rwa [shiftPat_apply g p ⟨h, hgf⟩ hginv] at heq

/-- Characterization of `IsGOverlapping g p` as equality of restrictions to `F ∩ (g • F)`. -/
theorem isGOverlapping_iff_patSub_inter {A G : Type*} [Group G] [DecidableEq G] {g : G}
    {F : Finset G} {p : F → A} :
    IsGOverlapping g p ↔
      patSub Finset.inter_subset_left p = patSub Finset.inter_subset_right (shiftPat g p) := by
  rw [isGOverlapping_iff_shiftPat, funext_iff]
  constructor
  · intro h x
    rw [patSub_apply, patSub_apply]
    exact h x.1 (Finset.mem_inter.mp x.2).1 (Finset.mem_inter.mp x.2).2
  · intro h k hk hgk
    have hx := h ⟨k, Finset.mem_inter.mpr ⟨hk, hgk⟩⟩
    rwa [patSub_apply, patSub_apply] at hx

/-- Monotonicity of pattern overlaps: any sub-pattern `patSub hMN q` of a `g`-overlapping pattern
`q` is `g`-overlapping. -/
theorem obs_monotony_of_overlappings {A G : Type*} [Group G] {g : G} {M N : Finset G}
    (hMN : M ⊆ N) {q : N → A} (hq : IsGOverlapping g q) :
    IsGOverlapping g (patSub hMN q) := by
  intro h hf hgf
  rw [patSub_apply, patSub_apply]
  exact hq h (hMN hf) (hMN hgf)

/-- Contrapositive of `obs_monotony_of_overlappings`: if a sub-pattern `patSub hMN q` is
non-`g`-overlapping, then `q` is non-`g`-overlapping. -/
theorem not_isGOverlapping_of_patSub {A G : Type*} [Group G] {g : G} {M N : Finset G}
    (hMN : M ⊆ N) {q : N → A} (hp : ¬ IsGOverlapping g (patSub hMN q)) :
    ¬ IsGOverlapping g q :=
  fun hq ↦ hp (obs_monotony_of_overlappings hMN hq)

/-- A pattern `p : F → A` is `g`-overlapping if and only if `p h = p (g * h)` whenever both `h` and
`g * h` lie in `F`. -/
theorem obs_patterns_with_overlappings {A G : Type*} [Group G] {g : G} {F : Finset G}
    {p : F → A} :
    IsGOverlapping g p ↔
      ∀ (h : G) (hf : h ∈ F) (hgh : g * h ∈ F), p ⟨h, hf⟩ = p ⟨g * h, hgh⟩ := by
  constructor
  · intro hover h hf hgh
    have hginv : g⁻¹ * (g * h) ∈ F := by simpa using hf
    have heq := hover (g * h) hgh hginv
    have hsub : (⟨g⁻¹ * (g * h), hginv⟩ : F) = ⟨h, hf⟩ := Subtype.ext (inv_mul_cancel_left g h)
    exact (heq.trans (congrArg p hsub)).symm
  · intro hmul h hf hginv
    have hgh : g * (g⁻¹ * h) ∈ F := by simpa using hf
    have heq := hmul (g⁻¹ * h) hginv hgh
    have hsub : (⟨g * (g⁻¹ * h), hgh⟩ : F) = ⟨h, hf⟩ := Subtype.ext (mul_inv_cancel_left g h)
    exact (congrArg p hsub).symm.trans heq.symm

/-- `IsGOverlapping g⁻¹ p` is equivalent to `IsGOverlapping g p`. -/
theorem isGOverlapping_inv_iff {A G : Type*} [Group G] {g : G} {F : Finset G} {p : F → A} :
    IsGOverlapping g⁻¹ p ↔ IsGOverlapping g p := by
  rw [obs_patterns_with_overlappings (g := g), isGOverlapping_iff]
  refine ⟨fun h x hx hgx ↦ ?_, fun h x hx hgx ↦ ?_⟩
  · have h1 : (g⁻¹)⁻¹ * x ∈ F := by simpa using hgx
    have hs : (⟨(g⁻¹)⁻¹ * x, h1⟩ : F) = ⟨g * x, hgx⟩ := Subtype.ext (by simp)
    simpa [hs] using h x hx h1
  · have h1 : g * x ∈ F := by simpa using hgx
    have hs : (⟨(g⁻¹)⁻¹ * x, hgx⟩ : F) = ⟨g * x, h1⟩ := Subtype.ext (by simp)
    simpa [hs] using h x hx h1

/-- A pattern `p` is `g`-overlapping if and only if `shiftPat g p` is `g⁻¹`-overlapping. -/
theorem isGOverlapping_shiftPat_inv_iff {A G : Type*} [Group G] [DecidableEq G] {g : G}
    {F : Finset G} {p : F → A} :
    IsGOverlapping g⁻¹ (shiftPat g p) ↔ IsGOverlapping g p := by
  rw [isGOverlapping_iff, obs_patterns_with_overlappings]
  constructor
  · intro hinv h hf hgh
    have hgh_smul : g * h ∈ g • F := Finset.smul_mem_smul_finset (a := g) hf
    have hggh_smul : (g⁻¹)⁻¹ * (g * h) ∈ g • F := by
      simpa using Finset.smul_mem_smul_finset (a := g) hgh
    have heq := hinv (g * h) hgh_smul hggh_smul
    have h1 : g⁻¹ * (g * h) ∈ F := by simpa using hf
    have h2 : g⁻¹ * ((g⁻¹)⁻¹ * (g * h)) ∈ F := by simpa using hgh
    rw [shiftPat_apply g p ⟨g * h, hgh_smul⟩ h1,
      shiftPat_apply g p ⟨(g⁻¹)⁻¹ * (g * h), hggh_smul⟩ h2] at heq
    have hs1 : (⟨g⁻¹ * (g * h), h1⟩ : F) = ⟨h, hf⟩ := Subtype.ext (inv_mul_cancel_left g h)
    have hs2 : (⟨g⁻¹ * ((g⁻¹)⁻¹ * (g * h)), h2⟩ : F) = ⟨g * h, hgh⟩ := Subtype.ext (by simp)
    rwa [hs1, hs2] at heq
  · intro hover t ht hgt
    rcases Finset.mem_smul_finset.mp ht with ⟨u, hu, hgu⟩
    rcases Finset.mem_smul_finset.mp hgt with ⟨v, hv, hgv⟩
    rw [smul_eq_mul] at hgu hgv
    have hut : g⁻¹ * t ∈ F := by simpa [← hgu] using hu
    have hvt' : v = t := by simpa using hgv
    have htf : g * (g⁻¹ * t) ∈ F := by simpa [← hvt'] using hv
    have hvt : g⁻¹ * ((g⁻¹)⁻¹ * t) ∈ F := by simpa using htf
    rw [shiftPat_apply g p ⟨t, ht⟩ hut, shiftPat_apply g p ⟨(g⁻¹)⁻¹ * t, hgt⟩ hvt]
    have hs2 : (⟨g⁻¹ * ((g⁻¹)⁻¹ * t), hvt⟩ : F) = ⟨g * (g⁻¹ * t), htf⟩ := Subtype.ext (by simp)
    rw [hs2]
    exact hover (g⁻¹ * t) hut htf

end Overlaps

/-! ### 2. Markers, markability, remarks, and countably infinite equivalences -/

section Markers

variable {A G : Type*} [TopologicalSpace A] [Group G]

/-- Given finite subsets `Y ⊂ W` of `G`, a **`(Y, W)`-marker** for a subshift `X` is an admissible
pattern `p ∈ lang X (W \ Y)` that is non-`g`-overlapping for every `g ∈ W * Y⁻¹ \ fixSubgroup X`. -/
@[nolint defsWithUnderscore]
def IsMarker (X : MulSubshift A G) (Y W : Finset G) (p : finsetSdiff W Y → A) : Prop :=
  Y ⊂ W ∧ p ∈ lang X (finsetSdiff W Y) ∧
    ∀ g : G, (∃ w ∈ W, ∃ y ∈ Y, w * y⁻¹ = g) → g ∉ fixSubgroup X → ¬ IsGOverlapping g p

/-- Definitional expansion of `IsMarker`. -/
theorem isMarker_def (X : MulSubshift A G) (Y W : Finset G) (p : finsetSdiff W Y → A) :
    IsMarker X Y W p =
      (Y ⊂ W ∧ p ∈ lang X (finsetSdiff W Y) ∧
        ∀ g : G, (∃ w ∈ W, ∃ y ∈ Y, w * y⁻¹ = g) → g ∉ fixSubgroup X → ¬ IsGOverlapping g p) :=
  (rfl)

/-- Logical characterization of `IsMarker`. -/
@[simp]
theorem isMarker_iff {X : MulSubshift A G} {Y W : Finset G} {p : finsetSdiff W Y → A} :
    IsMarker X Y W p ↔
      Y ⊂ W ∧ p ∈ lang X (finsetSdiff W Y) ∧
        ∀ g : G, (∃ w ∈ W, ∃ y ∈ Y, w * y⁻¹ = g) → g ∉ fixSubgroup X → ¬ IsGOverlapping g p :=
  Iff.rfl

/-- Pointwise-product characterization of `IsMarker` when `[DecidableEq G]` is available. -/
theorem isMarker_iff_mul [DecidableEq G] {X : MulSubshift A G} {Y W : Finset G}
    {p : finsetSdiff W Y → A} :
    IsMarker X Y W p ↔
      Y ⊂ W ∧ p ∈ lang X (finsetSdiff W Y) ∧
        ∀ g ∈ W * Y⁻¹, g ∉ fixSubgroup X → ¬ IsGOverlapping g p := by
  rw [isMarker_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun g ↦ ?_
  have hmem : (∃ w ∈ W, ∃ y ∈ Y, w * y⁻¹ = g) ↔ g ∈ W * Y⁻¹ := by
    rw [Finset.mem_mul]
    constructor
    · rintro ⟨w, hw, y, hy, rfl⟩
      exact ⟨w, hw, y⁻¹, Finset.mem_inv.mpr (by simpa using hy), rfl⟩
    · rintro ⟨w, hw, z, hz, rfl⟩
      rcases Finset.mem_inv.mp hz with ⟨y, hy, rfl⟩
      exact ⟨w, hw, y, hy, rfl⟩
  rw [hmem]

/-- A `G`-subshift `X` is **markable** if every finite `Y : Finset G` admits some `W : Finset G`
and a `(Y, W)`-marker for `X`. -/
@[nolint defsWithUnderscore]
def IsMarkable (X : MulSubshift A G) : Prop :=
  ∀ Y : Finset G, ∃ (W : Finset G) (p : finsetSdiff W Y → A), IsMarker X Y W p

/-- Definitional expansion of `IsMarkable`. -/
theorem isMarkable_def (X : MulSubshift A G) :
    IsMarkable X = ∀ Y : Finset G, ∃ (W : Finset G) (p : finsetSdiff W Y → A), IsMarker X Y W p :=
  (rfl)

/-- Logical characterization of `IsMarkable`. -/
@[simp]
theorem isMarkable_iff {X : MulSubshift A G} :
    IsMarkable X ↔ ∀ Y : Finset G, ∃ (W : Finset G) (p : finsetSdiff W Y → A), IsMarker X Y W p :=
  Iff.rfl

/-- Monotonicity / completion of markers: if `p` is a `(Y, W)`-marker for `X`, `Y' ⊆ Y`, and
`q ∈ lang X (W \ Y')` restricts to `p` on `W \ Y`, then `q` is a `(Y', W)`-marker for `X`. -/
theorem obs_markers_can_be_completed {X : MulSubshift A G} {Y' Y W : Finset G}
    {p : finsetSdiff W Y → A} (hp : IsMarker X Y W p) (hY' : Y' ⊆ Y)
    {q : finsetSdiff W Y' → A} (hq : q ∈ lang X (finsetSdiff W Y'))
    (hres : patSub (finsetSdiff_subset_finsetSdiff Subset.rfl hY') q = p) :
    IsMarker X Y' W q := by
  refine ⟨lt_of_le_of_lt hY' hp.1, hq, fun g ⟨w, hw, y', hy', hg⟩ hgfix ↦ ?_⟩
  have hnotp : ¬ IsGOverlapping g p := hp.2.2 g ⟨w, hw, y', hY' hy', hg⟩ hgfix
  rw [← hres] at hnotp
  exact not_isGOverlapping_of_patSub _ hnotp

/-- Every subsingleton subshift has shift kernel `fixSubgroup X = ⊤`. -/
theorem fixSubgroup_eq_top_of_subsingleton {X : MulSubshift A G}
    (hsub : (X : Set (G → A)).Subsingleton) : fixSubgroup X = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [mem_fixSubgroup_iff]
  exact fun x hx ↦ hsub (mem_mulSubshift_leftShift_iff.mpr hx) hx

/-- Every subsingleton subshift is strongly irreducible (with constant `∅`). -/
theorem isStronglyIrreducible_of_subsingleton {X : MulSubshift A G}
    (hsub : (X : Set (G → A)).Subsingleton) : IsStronglyIrreducible X := by
  rw [isStronglyIrreducible_iff]
  refine ⟨∅, ?_⟩
  rw [isStronglyIrreducibleWith_iff]
  intro S T _ p hp q hq
  obtain ⟨x, hx, rfl⟩ := mem_lang_iff.mp hp
  obtain ⟨y, hy, rfl⟩ := mem_lang_iff.mp hq
  exact ⟨x, hx, rfl, by rw [hsub hx hy]⟩

/-- Every nonempty subsingleton subshift on an infinite group is markable. -/
theorem isMarkable_of_subsingleton [Infinite G] {X : MulSubshift A G}
    (hne : (X : Set (G → A)).Nonempty) (hsub : (X : Set (G → A)).Subsingleton) :
    IsMarkable X := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  intro Y
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset Y
  have hssub : Y ⊂ insert z Y := Finset.ssubset_insert hz
  refine ⟨insert z Y, res (finsetSdiff (insert z Y) Y) x₀, hssub, res_mem_lang hx₀ _,
    fun g _ hgfix ↦ False.elim (hgfix ?_)⟩
  rw [fixSubgroup_eq_top_of_subsingleton hsub]
  exact Subgroup.mem_top g

/-- Equivalent characterizations of markability on a countably infinite group `G`:
1. Every `Y` admits `(Y, W n)`-markers whose outer supports exhaust `G`.
2. `X` is markable.
3. There exists `Y₀` such that every `Y ⊇ Y₀` admits a `(Y, W)`-marker.
4. There exists an increasing sequence of `(Y n, W n)`-markers with `⋃ n, Y n = G`. -/
theorem prop_alternative_notions_for_markers [Countable G] [Infinite G] (X : MulSubshift A G) :
    [∀ Y : Finset G, ∃ (W : ℕ → Finset G) (p : ∀ n : ℕ, finsetSdiff (W n) Y → A),
        (∀ n : ℕ, IsMarker X Y (W n) (p n)) ∧ (⋃ n : ℕ, (W n : Set G)) = Set.univ,
     IsMarkable X,
     ∃ Y₀ : Finset G, ∀ Y : Finset G, Y₀ ⊆ Y →
        ∃ (W : Finset G) (p : finsetSdiff W Y → A), IsMarker X Y W p,
     ∃ (Y W : ℕ → Finset G) (p : ∀ n : ℕ, finsetSdiff (W n) (Y n) → A),
        (∀ n : ℕ, IsMarker X (Y n) (W n) (p n)) ∧
        (∀ n : ℕ, Y n ⊆ Y (n + 1)) ∧
        (⋃ n : ℕ, (Y n : Set G)) = Set.univ].TFAE := by
  classical
  tfae_have 1 → 2 := by
    intro h Y
    obtain ⟨W, p, hM, _⟩ := h Y
    exact ⟨W 0, p 0, hM 0⟩
  tfae_have 2 → 3 := by
    intro h
    exact ⟨∅, fun Y _ ↦ h Y⟩
  tfae_have 3 → 4 := by
    rintro ⟨Y₀, hY₀⟩
    obtain ⟨e, he⟩ := exists_surjective_nat G
    let Yseq : ℕ → Finset G := fun n ↦ Y₀ ∪ (Finset.range n).image e
    have hsub₀ : ∀ n : ℕ, Y₀ ⊆ Yseq n := fun _ ↦ Finset.subset_union_left
    have hmono : ∀ n : ℕ, Yseq n ⊆ Yseq (n + 1) := fun n ↦
      Finset.union_subset_union Subset.rfl
        (Finset.image_subset_image (Finset.range_mono (Nat.le_succ n)))
    have huniv : (⋃ n : ℕ, (Yseq n : Set G)) = Set.univ := by
      ext g
      simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
      obtain ⟨k, rfl⟩ := he g
      exact ⟨k + 1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, by simp, rfl⟩)⟩
    choose Wseq pseq hpseq using fun n : ℕ ↦ hY₀ (Yseq n) (hsub₀ n)
    exact ⟨Yseq, Wseq, pseq, hpseq, hmono, huniv⟩
  tfae_have 4 → 1 := by
    rintro ⟨Yseq, Wseq, pseq, hM, hmono, huniv⟩ Y
    have hmono' : Monotone Yseq := monotone_nat_of_le_succ hmono
    have hcov : (Y : Set G) ⊆ ⋃ n : ℕ, (Yseq n : Set G) := by
      rw [huniv]
      exact Set.subset_univ _
    have hex : ∃ n₀ : ℕ, Y ⊆ Yseq n₀ := by
      induction Y using Finset.induction with
      | empty => exact ⟨0, Finset.empty_subset _⟩
      | @insert a s _ ih =>
        obtain ⟨n₁, hn₁⟩ := ih (Subset.trans (by simp) hcov)
        have ha : a ∈ ⋃ n : ℕ, (Yseq n : Set G) := hcov (by simp)
        obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp ha
        refine ⟨max n₁ n₂, Finset.insert_subset ?_ (Subset.trans hn₁ (hmono' (le_max_left _ _)))⟩
        exact hmono' (le_max_right _ _) hn₂
    obtain ⟨n₀, hn₀⟩ := hex
    let W' : ℕ → Finset G := fun k ↦ Wseq (n₀ + k)
    have hq_ex : ∀ k : ℕ, ∃ q : finsetSdiff (W' k) Y → A, IsMarker X Y (W' k) q := by
      intro k
      have hYk : Y ⊆ Yseq (n₀ + k) := Subset.trans hn₀ (hmono' (Nat.le_add_right n₀ k))
      have hMK := hM (n₀ + k)
      obtain ⟨x, hx, hres⟩ := mem_lang_iff.mp hMK.2.1
      refine ⟨res (finsetSdiff (W' k) Y) x,
        obs_markers_can_be_completed hMK hYk (res_mem_lang hx _) ?_⟩
      rw [patSub_res]
      exact hres
    choose qseq hqseq using hq_ex
    refine ⟨W', qseq, hqseq, ?_⟩
    ext g
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    have hg : g ∈ ⋃ n : ℕ, (Yseq n : Set G) := by rw [huniv]; trivial
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hg
    refine ⟨m, ?_⟩
    have hm' : g ∈ Yseq (n₀ + m) := hmono' (Nat.le_add_left m n₀) hm
    exact (hM (n₀ + m)).1.subset hm'
  tfae_finish

end Markers

/-! ### 3. Vertically constant `ℤ²`-subshift example -/

section Z2VerticalExample

/-- The non-faithful `ℤ²`-subshift `{x : ℤ² → Bool | ∀ a b, x (a, b) = x (a, b + 1)}` of
vertically constant configurations. -/
@[nolint defsWithUnderscore]
def z2VerticalSubshift : MulSubshift Bool (Multiplicative (ℤ × ℤ)) where
  carrier := {x | ∀ a b : ℤ,
    x (Multiplicative.ofAdd (a, b)) = x (Multiplicative.ofAdd (a, b + 1))}
  isClosed := by
    have heq : {x : Multiplicative (ℤ × ℤ) → Bool |
        ∀ a b : ℤ, x (Multiplicative.ofAdd (a, b)) = x (Multiplicative.ofAdd (a, b + 1))} =
        ⋂ (a : ℤ) (b : ℤ),
          {x | x (Multiplicative.ofAdd (a, b)) = x (Multiplicative.ofAdd (a, b + 1))} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply _) (continuous_apply _)
  mapsTo g x hx a b := by
    simp only [Set.mem_ofPred_eq, mulShift_apply] at hx ⊢
    rcases g with ⟨ga, gb⟩
    change x (Multiplicative.ofAdd (ga + a, gb + b)) =
      x (Multiplicative.ofAdd (ga + a, gb + (b + 1)))
    rw [← add_assoc gb b 1]; exact hx (ga + a) (gb + b)

private theorem z2VerticalSubshift_const_vert {x : Multiplicative (ℤ × ℤ) → Bool}
    (hx : x ∈ z2VerticalSubshift) (a b₁ b₂ : ℤ) :
    x (Multiplicative.ofAdd (a, b₁)) = x (Multiplicative.ofAdd (a, b₂)) := by
  have hstep : ∀ (c : ℤ) (n : ℕ),
      x (Multiplicative.ofAdd (a, c)) = x (Multiplicative.ofAdd (a, c + (n : ℤ))) := by
    intro c n
    induction n with
    | zero => simp
    | succ n ih => rw [ih, Nat.cast_succ, ← add_assoc]; exact hx a (c + n)
  rcases le_total b₁ b₂ with hle | hle
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
    rw [show b₂ = b₁ + (n : ℤ) by omega]; exact hstep b₁ n
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
    rw [show b₁ = b₂ + (n : ℤ) by omega]; exact (hstep b₂ n).symm

/-- `fixSubgroup z2VerticalSubshift` consists precisely of vertical shifts `(0, b)`. -/
theorem mem_fixSubgroup_z2VerticalSubshift_iff {g : Multiplicative (ℤ × ℤ)} :
    g ∈ fixSubgroup z2VerticalSubshift ↔ (Multiplicative.toAdd g).1 = 0 := by
  constructor
  · intro hg
    by_contra hne
    let x₀ : Multiplicative (ℤ × ℤ) → Bool := fun t ↦ decide ((Multiplicative.toAdd t).1 = 0)
    have hev := congrFun (mem_fixSubgroup_iff.mp hg x₀ (fun _ _ ↦ rfl))
      (Multiplicative.ofAdd (0, 0))
    simp only [leftShift_apply, x₀] at hev
    have hlhs : (Multiplicative.toAdd (g⁻¹ * Multiplicative.ofAdd (0, 0))).1 =
        -(Multiplicative.toAdd g).1 := by
      change (-(Multiplicative.toAdd g) + (0, 0)).1 = _; simp
    have hrhs : (Multiplicative.toAdd (Multiplicative.ofAdd ((0 : ℤ), (0 : ℤ)))).1 = 0 := rfl
    rw [hlhs, hrhs] at hev
    simp [neg_ne_zero.mpr hne] at hev
  · intro hg0
    rw [mem_fixSubgroup_iff]
    intro x hx; funext t; simp only [leftShift_apply]
    have h1 : g⁻¹ * t =
        Multiplicative.ofAdd ((Multiplicative.toAdd t).1, (Multiplicative.toAdd (g⁻¹ * t)).2) := by
      apply Multiplicative.toAdd.injective
      change -(Multiplicative.toAdd g) + Multiplicative.toAdd t =
        ((Multiplicative.toAdd t).1, (-(Multiplicative.toAdd g) + Multiplicative.toAdd t).2)
      ext; · simp [hg0]
      · rfl
    have h2 : t = Multiplicative.ofAdd ((Multiplicative.toAdd t).1, (Multiplicative.toAdd t).2) :=
      Multiplicative.toAdd.injective (Prod.eta _)
    rw [h1]; conv_rhs => rw [h2]
    exact z2VerticalSubshift_const_vert hx _ _ _

/-- Every admissible pattern of `z2VerticalSubshift` is `(0, 1)`-overlapping, so no `(Y, W)`-marker
exists under the stricter faithfulness-assuming definition when `(0, 0) ∈ Y` and `(0, 1) ∈ W`. -/
theorem isGOverlapping_z2VerticalSubshift {F : Finset (Multiplicative (ℤ × ℤ))}
    {p : F → Bool} (hp : p ∈ lang z2VerticalSubshift F) :
    IsGOverlapping (Multiplicative.ofAdd (0, 1)) p := by
  obtain ⟨x, hx, rfl⟩ := mem_lang_iff.mp hp
  intro h _ _; simp only [res_apply]
  have h1 : h = Multiplicative.ofAdd ((Multiplicative.toAdd h).1, (Multiplicative.toAdd h).2) :=
    Multiplicative.toAdd.injective (Prod.eta _)
  have h2 : (Multiplicative.ofAdd (0, 1))⁻¹ * h =
      Multiplicative.ofAdd ((Multiplicative.toAdd h).1, (Multiplicative.toAdd h).2 - 1) := by
    apply Multiplicative.toAdd.injective
    change -(0, (1 : ℤ)) + Multiplicative.toAdd h =
      ((Multiplicative.toAdd h).1, (Multiplicative.toAdd h).2 - 1)
    ext; · simp
    · simp; omega
  rw [h2]; conv_lhs => rw [h1]
  exact z2VerticalSubshift_const_vert hx _ _ _

/-- The non-faithful subshift `z2VerticalSubshift` is markable under `IsMarkable`. -/
theorem isMarkable_z2VerticalSubshift : IsMarkable z2VerticalSubshift := by
  intro Y
  let fsup : Multiplicative (ℤ × ℤ) → ℕ := fun y ↦
    (Multiplicative.toAdd y).1.natAbs + (Multiplicative.toAdd y).2.natAbs
  let M : ℤ := (Y.sup fsup : ℕ) + 1
  have hYbound : ∀ y ∈ Y,
      |(Multiplicative.toAdd y).1| < M ∧ |(Multiplicative.toAdd y).2| < M := by
    intro y hy
    have hle : (Multiplicative.toAdd y).1.natAbs + (Multiplicative.toAdd y).2.natAbs ≤ Y.sup fsup :=
      Finset.le_sup (f := fsup) hy
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]; exact ⟨by omega, by omega⟩
  let W : Finset (Multiplicative (ℤ × ℤ)) :=
    ((Finset.Icc (-6 * M) (6 * M)).product (Finset.Icc (-2 * M) (2 * M))).map
      ⟨fun p ↦ Multiplicative.ofAdd p, Multiplicative.ofAdd.injective⟩
  have hmemW : ∀ a b : ℤ, Multiplicative.ofAdd (a, b) ∈ W ↔
      (-6 * M ≤ a ∧ a ≤ 6 * M) ∧ (-2 * M ≤ b ∧ b ≤ 2 * M) := fun a b ↦ by
    simp [W, Finset.mem_product]
  have hssub : Y ⊂ W := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hYbound y hy
      have hy_eq : Multiplicative.ofAdd (Multiplicative.toAdd y) = y :=
        Multiplicative.toAdd.injective (Prod.eta _)
      rw [← hy_eq, hmemW]; rw [abs_lt] at h1 h2
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · have hw : Multiplicative.ofAdd (2 * M, 0) ∈ W :=
        (hmemW _ _).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      obtain ⟨h1, _⟩ := hYbound _ (heq.symm ▸ hw)
      change |2 * M| < M at h1; rw [abs_lt] at h1; omega
  let x₀ : Multiplicative (ℤ × ℤ) → Bool := fun t ↦ decide ((Multiplicative.toAdd t).1 = 2 * M)
  let p := res (finsetSdiff W Y) x₀
  refine ⟨W, p, hssub, res_mem_lang (fun _ _ ↦ rfl) _, fun g ⟨w, hw, y, hy, hgw⟩ hgfix hover ↦ ?_⟩
  have hd_ne : (Multiplicative.toAdd g).1 ≠ 0 := fun h0 ↦
    hgfix (mem_fixSubgroup_z2VerticalSubshift_iff.mpr h0)
  have hw_eq : Multiplicative.ofAdd ((Multiplicative.toAdd w).1, (Multiplicative.toAdd w).2) = w :=
    Multiplicative.toAdd.injective (Prod.eta _)
  have hw_mem : (-6 * M ≤ (Multiplicative.toAdd w).1 ∧ (Multiplicative.toAdd w).1 ≤ 6 * M) ∧
      (-2 * M ≤ (Multiplicative.toAdd w).2 ∧ (Multiplicative.toAdd w).2 ≤ 2 * M) :=
    (hmemW _ _).mp (hw_eq.symm ▸ hw)
  obtain ⟨hy1, hy2⟩ := hYbound y hy
  rw [abs_lt] at hy1 hy2
  have hgd : (Multiplicative.toAdd g).1 =
      (Multiplicative.toAdd w).1 - (Multiplicative.toAdd y).1 := by rw [← hgw]; rfl
  have hge : (Multiplicative.toAdd g).2 =
      (Multiplicative.toAdd w).2 - (Multiplicative.toAdd y).2 := by rw [← hgw]; rfl
  have haux : ∀ u : Multiplicative (ℤ × ℤ),
      0 < (Multiplicative.toAdd u).1 → (Multiplicative.toAdd u).1 < 7 * M →
      -3 * M < (Multiplicative.toAdd u).2 → (Multiplicative.toAdd u).2 < 3 * M →
      ¬ IsGOverlapping u p := by
    intro u hdu_pos hdu_ub heu_lb heu_ub huov
    set d := (Multiplicative.toAdd u).1
    set e := (Multiplicative.toAdd u).2
    let b : ℤ := if 0 ≤ e then 2 * M else -2 * M
    have hb_in : -2 * M ≤ b ∧ b ≤ 2 * M := by dsimp [b]; split_ifs <;> omega
    have hbe_in : -2 * M ≤ b - e ∧ b - e ≤ 2 * M := by dsimp [b]; split_ifs <;> omega
    let a : ℤ := if d ≤ 4 * M then 2 * M + d else 2 * M
    have ha_in : -6 * M ≤ a ∧ a ≤ 6 * M := by dsimp [a]; split_ifs <;> omega
    have had_in : -6 * M ≤ a - d ∧ a - d ≤ 6 * M := by dsimp [a]; split_ifs <;> omega
    have ha_out : M ≤ |a| := by
      dsimp [a]; split_ifs <;> (rw [abs_of_nonneg (by omega)]; omega)
    have had_out : M ≤ |a - d| := by
      dsimp [a]; split_ifs
      · simp only [add_sub_cancel_right]; rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_nonpos (by omega : 2 * M - d ≤ 0)]; omega
    have hh_mem : Multiplicative.ofAdd (a, b) ∈ finsetSdiff W Y :=
      mem_finsetSdiff.mpr ⟨(hmemW a b).mpr ⟨ha_in, hb_in⟩,
        fun hY ↦ absurd (hYbound _ hY).1 (not_lt.mpr ha_out)⟩
    have hinv_eq : u⁻¹ * Multiplicative.ofAdd (a, b) = Multiplicative.ofAdd (a - d, b - e) := by
      apply Multiplicative.toAdd.injective
      change -(Multiplicative.toAdd u) + (a, b) = (a - d, b - e)
      ext; · simp [d]; omega
      · simp [e]; omega
    have hinv_mem : u⁻¹ * Multiplicative.ofAdd (a, b) ∈ finsetSdiff W Y := by
      rw [hinv_eq]
      exact mem_finsetSdiff.mpr ⟨(hmemW (a - d) (b - e)).mpr ⟨had_in, hbe_in⟩,
        fun hY ↦ absurd (hYbound _ hY).1 (not_lt.mpr had_out)⟩
    have heval := huov (Multiplicative.ofAdd (a, b)) hh_mem hinv_mem
    have hlhs : p ⟨Multiplicative.ofAdd (a, b), hh_mem⟩ = decide (a = 2 * M) := by
      simp only [p, res_apply, x₀]; rfl
    have hrhs : p ⟨u⁻¹ * Multiplicative.ofAdd (a, b), hinv_mem⟩ = decide (a - d = 2 * M) := by
      simp only [p, res_apply, x₀, hinv_eq]; rfl
    rw [hlhs, hrhs] at heval
    dsimp [a] at heval
    split_ifs at heval <;> (simp at heval; omega)
  rcases lt_or_gt_of_ne hd_ne with hneg | hpos
  · refine haux g⁻¹ ?_ ?_ ?_ ?_ (isGOverlapping_inv_iff.mpr hover)
    · change 0 < -(Multiplicative.toAdd g).1; omega
    · change -(Multiplicative.toAdd g).1 < 7 * M; omega
    · change -3 * M < -(Multiplicative.toAdd g).2; omega
    · change -(Multiplicative.toAdd g).2 < 3 * M; omega
  · exact haux g hpos (by omega) (by omega) (by omega) hover

end Z2VerticalExample

/-! ### 4. Word-metric rings, geodesic splitting, and Lemma 3.10 -/

section WordRings

variable {G : Type*} [Group G]

/-- Closed-open word-metric ring `B_S(r, R) = B_S(R) \ B_S(r) = {g ∈ G | r < |g|_S ≤ R}` defined via
`finsetSdiff` so `wordRing S r R` is definitionally `finsetSdiff (wordBall S R) (wordBall S r)`. -/
@[nolint defsWithUnderscore]
noncomputable def wordRing [DecidableEq G] (S : Finset G) (r R : ℕ) : Finset G :=
  finsetSdiff (Group.wordBall S R) (Group.wordBall S r)

/-- Definitional expansion of `wordRing`. -/
theorem wordRing_def [DecidableEq G] (S : Finset G) (r R : ℕ) :
    wordRing S r R = finsetSdiff (Group.wordBall S R) (Group.wordBall S r) := (rfl)

/-- Equality `wordRing S r R = Group.wordBall S R \ Group.wordBall S r`. -/
theorem wordRing_eq_sdiff [DecidableEq G] (S : Finset G) (r R : ℕ) :
    wordRing S r R = Group.wordBall S R \ Group.wordBall S r :=
  finsetSdiff_eq _ _

/-- Membership characterization for `wordRing S r R`. -/
@[simp]
theorem mem_wordRing_iff [DecidableEq G] {S : Finset G} {r R : ℕ} {g : G} :
    g ∈ wordRing S r R ↔
      g ∈ Subgroup.closure (S : Set G) ∧
        r < Group.wordLength (S : Set G) g ∧ Group.wordLength (S : Set G) g ≤ R := by
  rw [wordRing_def, mem_finsetSdiff, Group.mem_wordBall_iff, Group.mem_wordBall_iff]
  constructor
  · rintro ⟨⟨hcl, hR⟩, hnot⟩
    exact ⟨hcl, not_le.mp fun hr ↦ hnot ⟨hcl, hr⟩, hR⟩
  · rintro ⟨hcl, hr, hR⟩
    exact ⟨⟨hcl, hR⟩, fun ⟨_, hr'⟩ ↦ not_lt_of_ge hr' hr⟩

/-- On a generating set `S`, membership in `wordRing S r R` reduces to `r < |g|_S ≤ R`. -/
theorem mem_wordRing_iff_of_closure_eq_top [DecidableEq G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) {r R : ℕ} {g : G} :
    g ∈ wordRing S r R ↔
      r < Group.wordLength (S : Set G) g ∧ Group.wordLength (S : Set G) g ≤ R := by
  simp [hS]

/-- Geodesic splitting in a word metric: for any generating set `S` of `G`, any `g : G`, and any
`m ≤ Group.wordLength S g`, there exists `h : G` with `|h|_S = m` and `|g⁻¹ * h|_S = |g|_S - m`. -/
theorem exists_wordLength_split {S : Set G} (hS : Subgroup.closure S = ⊤) (g : G) {m : ℕ}
    (hm : m ≤ Group.wordLength S g) :
    ∃ h : G, Group.wordLength S h = m ∧
      Group.wordLength S (g⁻¹ * h) = Group.wordLength S g - m := by
  have hfact : Fact (Subgroup.closure S = ⊤) := ⟨hS⟩
  have hlen1 : Group.wordLength S ((1 : G)⁻¹ * g) = Group.wordLength S g := by simp
  obtain ⟨γ, hγ0, hγn, hdist⟩ :=
    @Group.exists_isometric_geodesic_withWordDist G _ S hfact (.ofGroup 1) (.ofGroup g)
  rw [Group.WithWordDist.toGroup_ofGroup, Group.WithWordDist.toGroup_ofGroup, hlen1] at hγn hdist
  refine ⟨(γ m).toGroup, ?_, ?_⟩
  · have hd := hdist 0 (Nat.zero_le _) m hm
    rw [hγ0, Group.dist_withWordDist, Group.wordDist_def, Group.WithWordDist.toGroup_ofGroup,
      inv_one, one_mul, show |((0 : ℕ) : ℝ) - (m : ℝ)| = (m : ℝ) by simp] at hd
    exact_mod_cast hd
  · have hd := hdist m hm (Group.wordLength S g) le_rfl
    rw [hγn, Group.dist_withWordDist, Group.wordDist_def, Group.WithWordDist.toGroup_ofGroup] at hd
    have hinv :
        Group.wordLength S ((γ m).toGroup⁻¹ * g) = Group.wordLength S (g⁻¹ * (γ m).toGroup) := by
      rw [← Group.wordLength_inv, mul_inv_rev, inv_inv]
    have hsub : |(m : ℝ) - (Group.wordLength S g : ℝ)| = ((Group.wordLength S g - m : ℕ) : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hm)), Nat.cast_sub hm]
    rw [hsub] at hd; rw [← hinv]; exact_mod_cast hd

/-- Sphere nonemptiness below group diameter: if `∃ z : G, m ≤ Group.wordLength S z`, then there
exists `h : G` with `Group.wordLength S h = m`. -/
theorem exists_wordLength_eq_of_le {S : Set G} (hS : Subgroup.closure S = ⊤) {m : ℕ} {z : G}
    (hm : m ≤ Group.wordLength S z) : ∃ h : G, Group.wordLength S h = m :=
  let ⟨h, hh, _⟩ := exists_wordLength_split hS z hm; ⟨h, hh⟩

/-- Reverse triangle lower bound `|x|_S - |y|_S ≤ |x * y|_S` for group word length. -/
theorem wordLength_sub_le_mul_left {S : Set G} (hS : Subgroup.closure S = ⊤) (x y : G) :
    Group.wordLength S x - Group.wordLength S y ≤ Group.wordLength S (x * y) := by
  have h := Group.wordLength_mul_le hS (x * y) y⁻¹
  rw [mul_inv_cancel_right, Group.wordLength_inv] at h; omega

/-- Reverse triangle lower bound `|y|_S - |x|_S ≤ |x * y|_S` for group word length. -/
theorem wordLength_sub_le_mul_right {S : Set G} (hS : Subgroup.closure S = ⊤) (x y : G) :
    Group.wordLength S y - Group.wordLength S x ≤ Group.wordLength S (x * y) := by
  have h := Group.wordLength_mul_le hS x⁻¹ (x * y)
  rw [inv_mul_cancel_left, Group.wordLength_inv] at h; omega

/-- Annulus intersection placement: for any finite symmetric generating set `S` of `G`, any `r ≥ 4`
with group diameter strictly exceeding `38 * r`, and any `g ∈ B_S(38 * r)`, there exists `h : G`
such that `h • B_S(r) ⊆ B_S(6 * r, 37 * r) ∩ g • B_S(6 * r, 37 * r)`. -/
theorem lem_most_very_ugliest [DecidableEq G] {S : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) {r : ℕ} (hr : 4 ≤ r)
    (hdiam : ∃ z : G, 38 * r < Group.wordLength (S : Set G) z)
    {g : G} (hg : g ∈ Group.wordBall S (38 * r)) :
    ∃ h : G, ∀ b ∈ Group.wordBall S r,
      h * b ∈ wordRing S (6 * r) (37 * r) ∧ g⁻¹ * (h * b) ∈ wordRing S (6 * r) (37 * r) := by
  have hgen : Subgroup.closure (S : Set G) = ⊤ := hS.closure_eq_top
  have hglen : Group.wordLength (S : Set G) g ≤ 38 * r := (Group.mem_wordBall_iff.mp hg).2
  set n := Group.wordLength (S : Set G) g
  by_cases hcase : 14 * r + 2 ≤ n
  · obtain ⟨h, hhlen, hghlen⟩ := exists_wordLength_split hgen g (m := (n + 1) / 2) (by omega)
    refine ⟨h, fun b hb ↦ ?_⟩
    have hblen : Group.wordLength (S : Set G) b ≤ r := (Group.mem_wordBall_iff.mp hb).2
    constructor
    · rw [mem_wordRing_iff_of_closure_eq_top hgen]
      have h1 := wordLength_sub_le_mul_left hgen h b
      have h2 := Group.wordLength_mul_le hgen h b
      exact ⟨by omega, by omega⟩
    · rw [mem_wordRing_iff_of_closure_eq_top hgen, ← mul_assoc]
      have h1 := wordLength_sub_le_mul_left hgen (g⁻¹ * h) b
      have h2 := Group.wordLength_mul_le hgen (g⁻¹ * h) b
      exact ⟨by omega, by omega⟩
  · obtain ⟨z, hz⟩ := hdiam
    obtain ⟨h, hhlen⟩ := exists_wordLength_eq_of_le (z := z) hgen (m := 21 * r + 2) (by omega)
    refine ⟨h, fun b hb ↦ ?_⟩
    have hblen : Group.wordLength (S : Set G) b ≤ r := (Group.mem_wordBall_iff.mp hb).2
    have hgh_lb : 7 * r + 1 ≤ Group.wordLength (S : Set G) (g⁻¹ * h) := by
      have h1 := wordLength_sub_le_mul_right hgen g⁻¹ h; rw [Group.wordLength_inv] at h1; omega
    have hgh_ub : Group.wordLength (S : Set G) (g⁻¹ * h) ≤ 35 * r + 3 := by
      have h1 := Group.wordLength_mul_le hgen g⁻¹ h; rw [Group.wordLength_inv] at h1; omega
    constructor
    · rw [mem_wordRing_iff_of_closure_eq_top hgen]
      have h1 := wordLength_sub_le_mul_left hgen h b
      have h2 := Group.wordLength_mul_le hgen h b
      exact ⟨by omega, by omega⟩
    · rw [mem_wordRing_iff_of_closure_eq_top hgen, ← mul_assoc]
      have h1 := wordLength_sub_le_mul_left hgen (g⁻¹ * h) b
      have h2 := Group.wordLength_mul_le hgen (g⁻¹ * h) b
      exact ⟨by omega, by omega⟩

end WordRings

end Papers.arxiv_2501_14463
