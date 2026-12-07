module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Balcerzak, Ľubica Holá, Olena
   Karlova, Piotr Szuca, "Borel 1 type mappings and the respective equi-families",
   arXiv:2512.15912, https://arxiv.org/abs/2512.15912. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BaireOne
public import PaperLib.Topology.Baire.SigmaDiscreteFamily
public import PaperLib.Topology.Baire.SigmaProduct
public import Papers.arxiv_2512_15912.SingleMapDefs

import PaperLib.Topology.Baire.BanachCategory
import PaperLib.Topology.Baire.SigmaDiscreteMap
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Baire.Lemmas

/-!
# Borel 1 Type Mappings: General Topological and Metric Hierarchies

This module formalizes Theorems 2.2 and 2.3 and Corollary 2.4 of Balcerzak, Holá, Karlova, and
Szuca, *"Borel 1 type mappings and the respective equi-families"* (`arXiv:2512.15912v3`):

1. **General topological domain hierarchy (`thm:topX`)**: all implications between `(WS)`, `(Frag)`,
   `(Cliq)`, `(LP)`, `(GLP)`, `(PCP)`, `(PWD)`, and `(Borel 1)` for maps from a topological space
   into a metric space (under Baire, hereditarily Baire, and separable-target hypotheses).
2. **Metric domain hierarchy (`thm:metricX`, `Cor4`)**: equivalence `(WS) ↔ (LTZ)`, `(LTZ) → (GLP)`,
   `(Frag) → (Borel 1)`, Koumoullis's theorem `(Borel 1) → (PCP)` for hereditarily Baire metric
   domains into arbitrary metric targets, `(GLP) → (LP)` for separable metric domains, and the
   six- and seven-way equivalences on hereditarily Baire metric spaces.

## Main declarations

- `Papers.arxiv_2512_15912.isFragmentable_iff_cliquish_domRestrict`: characterization of
  fragmentability via cliquishness on closed subsets.
- `Papers.arxiv_2512_15912.theorem_2_2`: complete implication diagram for topological domains.
- `Papers.arxiv_2512_15912.theorem_2_3`: complete implication diagram for metric domains.
- `Papers.arxiv_2512_15912.corollary_2_4_tfae`,
  `Papers.arxiv_2512_15912.corollary_2_4_separable_tfae`: equivalence of `(GLP)`, `(WS)`,
  `(LTZ)`, `(PCP)`, `(Borel 1)`, `(Frag)` (and `(LP)` under separability) on hereditarily Baire
  metric spaces.
- `Papers.arxiv_2512_15912.singleMap_hierarchy_witness`: non-degenerate discontinuous witness on
  `ℝ → ℝ` satisfying all properties in the hierarchy.

## Source correspondence

- `Equi_properties.tex` (`arXiv:2512.15912v3`, Section 2.1):
  - Remark in Definition 2.1: `isFragmentable_iff_cliquish_domRestrict`.
  - Theorem: `theorem_2_2` and individual implication lemmas.
  - Theorem: `theorem_2_3` and individual metric implication lemmas.
  - Corollary: `corollary_2_4_tfae`, `corollary_2_4_separable_tfae`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set TopologicalSpace Topology
open scoped ENNReal

namespace Papers.arxiv_2512_15912

/-! ### Theorem 2.2: Implications on arbitrary topological domains -/

section Theorem22

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]

/-- Fragmentability is equivalent to cliquishness of the restriction to every nonempty closed
subset. -/
theorem isFragmentable_iff_cliquish_domRestrict {f : X → Y} :
    IsFragmentable f ↔ ∀ F : Set X, IsClosed F → F.Nonempty → IsCliquish (F.domRestrict f) :=
  isFragmentable_iff_restrict_isCliquish

/-- `(Frag) → (Cliq)`: every fragmentable map `f : X → Y` is cliquish. -/
theorem IsFragmentable.isCliquish {f : X → Y} (hf : IsFragmentable f) : IsCliquish f := by
  intro ε hε U hUo hUne
  obtain ⟨W, hWo, hWne, hdiam⟩ :=
    hf ε hε (closure U) isClosed_closure (hUne.mono subset_closure)
  have hWU : (W ∩ U).Nonempty := by
    obtain ⟨x, hxW, hxcl⟩ := hWne
    exact mem_closure_iff.mp hxcl W hWo hxW
  refine ⟨W ∩ U, inter_subset_right, hWo.inter hUo, hWU, ?_⟩
  exact (Metric.ediam_mono (image_mono (inter_subset_inter_right W subset_closure))).trans_lt hdiam

/-- `(Frag) → (WS)` (Bouziad): every fragmentable map `f : X → Y` is weakly separated. -/
theorem IsFragmentable.isWeaklySeparated {f : X → Y} (hf : IsFragmentable f) :
    IsWeaklySeparated f := by
  classical
  intro ε hε
  let θ : Ordinal := Ordinal.type (WellOrderingRel : Set X → Set X → Prop)
  let ι := θ.ToType
  let eι : Set X ≃ ι :=
    (Ordinal.enum (WellOrderingRel : Set X → Set X → Prop)).symm.toEquiv.trans
      Ordinal.ToType.mk.toEquiv
  let step : ∀ i : ι, (∀ j < i, {U : Set X // IsOpen U}) → {U : Set X // IsOpen U} :=
    fun i rec ↦
      let W : Set X := ⋃ j : {j : ι // j < i}, (rec j.1 j.2).1
      let hWo : IsOpen W := isOpen_iUnion fun j ↦ (rec j.1 j.2).2
      let C : Set X := Wᶜ
      if hCne : C.Nonempty then
        let h := hf ε hε C hWo.isClosed_compl hCne
        ⟨h.choose, h.choose_spec.1⟩
      else
        ⟨∅, isOpen_empty⟩
  let U_sub : ι → {U : Set X // IsOpen U} := wellFounded_lt.fix step
  let U : ι → Set X := fun i ↦ (U_sub i).1
  have hUo (i : ι) : IsOpen (U i) := (U_sub i).2
  let Wlt : ι → Set X := fun i ↦ ⋃ j : {j : ι // j < i}, U j.1
  let C : ι → Set X := fun i ↦ (Wlt i)ᶜ
  have hstep_spec (i : ι) (hCne : (C i).Nonempty) :
      (U i ∩ C i).Nonempty ∧ Metric.ediam (f '' (U i ∩ C i)) < ENNReal.ofReal ε := by
    have hfix : U_sub i = step i (fun j _ ↦ U_sub j) := wellFounded_lt.fix_eq step i
    dsimp only [U, C, Wlt] at hCne ⊢
    rw [hfix]
    simp only [step, hCne, ↓reduceDIte]
    exact (hf ε hε _ (isOpen_iUnion fun j : {j : ι // j < i} ↦
      (U_sub j.1).2).isClosed_compl hCne).choose_spec.2
  have hcov : (⋃ i : ι, U i) = Set.univ := by
    by_contra hnotcov
    have hex_out : ∃ x₀ : X, x₀ ∉ ⋃ i : ι, U i := by
      by_contra! hall
      exact hnotcov (eq_univ_of_forall hall)
    obtain ⟨x₀, hx₀⟩ := hex_out
    have hCne_all (i : ι) : (C i).Nonempty := by
      refine ⟨x₀, fun hxW ↦ hx₀ ?_⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxW
      exact mem_iUnion.mpr ⟨j.1, hxj⟩
    choose p hp using fun i : ι ↦ (hstep_spec i (hCne_all i)).1
    have hinj : Injective (fun s : Set X ↦ p (eι s)) := by
      intro s₁ s₂ heq
      dsimp only at heq
      apply eι.injective
      rcases lt_trichotomy (eι s₁) (eι s₂) with hlt | h_eq | hgt
      · exfalso
        have hp₁ : p (eι s₁) ∈ Wlt (eι s₂) := mem_iUnion.mpr ⟨⟨eι s₁, hlt⟩, (hp (eι s₁)).1⟩
        exact (hp (eι s₂)).2 (heq ▸ hp₁)
      · exact h_eq
      · exfalso
        have hp₂ : p (eι s₂) ∈ Wlt (eι s₁) := mem_iUnion.mpr ⟨⟨eι s₂, hgt⟩, (hp (eι s₂)).1⟩
        exact (hp (eι s₁)).2 (heq.symm ▸ hp₂)
    exact Function.cantor_injective _ hinj
  have hcov_pt : ∀ x : X, ∃ i : ι, x ∈ U i := iUnion_eq_univ_iff.mp hcov
  let ind (x : X) : ι := wellFounded_lt.min {i : ι | x ∈ U i} (hcov_pt x)
  have hx_mem_U (x : X) : x ∈ U (ind x) :=
    wellFounded_lt.min_mem {i : ι | x ∈ U i} (hcov_pt x)
  have hx_mem_C (x : X) : x ∈ C (ind x) := by
    intro hxW
    obtain ⟨⟨j, hjlt⟩, hxj⟩ := mem_iUnion.mp hxW
    exact wellFounded_lt.not_lt_min {i : ι | x ∈ U i} hxj hjlt
  refine ⟨fun x ↦ U (ind x), fun x ↦ ⟨hUo (ind x), hx_mem_U x⟩, fun x y hxy hyx ↦ ?_⟩
  have hle₁ : ind x ≤ ind y := not_lt.mp fun hlt ↦
    hx_mem_C x (mem_iUnion.mpr ⟨⟨ind y, hlt⟩, hxy⟩)
  have hle₂ : ind y ≤ ind x := not_lt.mp fun hlt ↦
    hx_mem_C y (mem_iUnion.mpr ⟨⟨ind x, hlt⟩, hyx⟩)
  have hind_eq : ind x = ind y := le_antisymm hle₁ hle₂
  have hx_UC : x ∈ U (ind x) ∩ C (ind x) := ⟨hx_mem_U x, hx_mem_C x⟩
  have hy_UC : y ∈ U (ind x) ∩ C (ind x) := hind_eq ▸ ⟨hx_mem_U y, hx_mem_C y⟩
  have hed : edist (f x) (f y) < ENNReal.ofReal ε :=
    (Metric.edist_le_ediam_of_mem (mem_image_of_mem f hx_UC)
      (mem_image_of_mem f hy_UC)).trans_lt (hstep_spec (ind x) ⟨x, hx_UC.2⟩).2
  rw [edist_dist] at hed
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hed

/-- `(PCP) → (Frag)`: every map with the point of continuity property is fragmentable. -/
theorem HasPCP.isFragmentable {f : X → Y} (hf : HasPCP f) : IsFragmentable f := by
  intro ε hε F hFc hFne
  obtain ⟨x, hxF, hcont⟩ := hasPCP_iff_continuousWithinAt.mp hf F hFc hFne
  obtain ⟨U, hxU, hball⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (Metric.tendsto_nhds.mp hcont (ε / 4) (by positivity))
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hxU
  refine ⟨V, hVo, ⟨x, hxV, hxF⟩, ediam_lt_of_forall_dist_lt hε ?_⟩
  rintro _ ⟨y₁, ⟨hy₁V, hy₁F⟩, rfl⟩ _ ⟨y₂, ⟨hy₂V, hy₂F⟩, rfl⟩
  have h1 : dist (f y₁) (f x) < ε / 4 := hball ⟨hVU hy₁V, hy₁F⟩
  have h2 : dist (f y₂) (f x) < ε / 4 := hball ⟨hVU hy₂V, hy₂F⟩
  calc
    dist (f y₁) (f y₂) ≤ dist (f y₁) (f x) + dist (f y₂) (f x) := dist_triangle_right _ _ _
    _ < ε / 4 + ε / 4 := add_lt_add h1 h2
    _ = ε / 2 := by ring

/-- `(PWD) → (Cliq)`: every pointwise discontinuous map `f : X → Y` is cliquish. -/
theorem HasPWD.isCliquish {f : X → Y} (hf : HasPWD f) : IsCliquish f := by
  intro ε hε U hUo hUne
  obtain ⟨x, hxU, hcont⟩ :=
    (hasPWD_iff_dense_continuousAt.mp hf).inter_open_nonempty U hUo hUne
  obtain ⟨V, hball, hVo, hxV⟩ :=
    mem_nhds_iff.mp (Metric.tendsto_nhds.mp hcont (ε / 4) (by positivity))
  refine ⟨V ∩ U, inter_subset_right, hVo.inter hUo, ⟨x, hxV, hxU⟩,
    ediam_lt_of_forall_dist_lt hε ?_⟩
  rintro _ ⟨y₁, ⟨hy₁V, -⟩, rfl⟩ _ ⟨y₂, ⟨hy₂V, -⟩, rfl⟩
  calc
    dist (f y₁) (f y₂) ≤ dist (f y₁) (f x) + dist (f y₂) (f x) := dist_triangle_right _ _ _
    _ < ε / 4 + ε / 4 := add_lt_add (hball hy₁V) (hball hy₂V)
    _ = ε / 2 := by ring

/-- `(Cliq) → (PWD)` on Baire spaces: every cliquish map out of a Baire space is pointwise
discontinuous. -/
theorem IsCliquish.hasPWD [BaireSpace X] {f : X → Y} (hf : IsCliquish f) : HasPWD f := by
  rw [hasPWD_iff_dense_continuousAt]
  let G : ℕ → Set X := fun n ↦
    ⋃ O ∈ {O : Set X | IsOpen O ∧ Metric.ediam (f '' O) < ENNReal.ofReal (1 / ((n : ℝ) + 1))},
      O
  have hGo (n : ℕ) : IsOpen (G n) := isOpen_biUnion fun _ h ↦ h.1
  have hGd (n : ℕ) : Dense (G n) := by
    rw [dense_iff_inter_open]
    intro U hUo hUne
    obtain ⟨O, hOU, hOo, ⟨x, hxO⟩, hdiam⟩ := hf (1 / ((n : ℝ) + 1)) (by positivity) U hUo hUne
    exact ⟨x, hOU hxO, mem_iUnion₂.mpr ⟨O, ⟨hOo, hdiam⟩, hxO⟩⟩
  have hGint : Dense (⋂ n : ℕ, G n) := dense_iInter_of_isOpen_nat hGo hGd
  refine hGint.mono fun x hx ↦ ?_
  change Filter.Tendsto f (𝓝 x) (𝓝 (f x))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨O, ⟨hOo, hdiam⟩, hxO⟩ := mem_iUnion₂.mp (mem_iInter.mp hx n)
  refine eventually_of_mem (hOo.mem_nhds hxO) fun y hyO ↦ ?_
  have hed : edist (f y) (f x) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    (Metric.edist_le_ediam_of_mem (mem_image_of_mem f hyO) (mem_image_of_mem f hxO)).trans_lt
      hdiam
  rw [edist_dist] at hed
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hed).trans hn

/-- `(Frag) → (PCP)` on hereditarily Baire spaces: every fragmentable map out of a hereditarily
Baire space has the point of continuity property. -/
theorem IsFragmentable.hasPCP (hX : TopologicalSpace.IsHereditarilyBaireSpace X) {f : X → Y}
    (hf : IsFragmentable f) : HasPCP f := by
  intro F hFc hFne
  have _ : BaireSpace F := hX.baireSpace_of_isClosed F hFc
  have hcliq : IsCliquish (F.domRestrict f) :=
    (isFragmentable_iff_restrict_isCliquish.mp hf) F hFc hFne
  obtain ⟨⟨x, hxF⟩, -, hxcont⟩ :=
    (hasPWD_iff_dense_continuousAt.mp hcliq.hasPWD).inter_open_nonempty
      Set.univ isOpen_univ ⟨⟨hFne.some, hFne.some_mem⟩, trivial⟩
  exact ⟨⟨x, hxF⟩, hxcont⟩

/-- `(LP) → (GLP)`: every map with the Lebesgue property has the generalized Lebesgue property. -/
theorem HasLP.hasGLP {f : X → Y} (hf : HasLP f) : HasGLP f := by
  intro ε hε
  obtain ⟨C, hCc, hCcov, hCdiam⟩ := hf ε hε
  refine ⟨Set.range C, ?_, ?_, ?_, ?_⟩
  · exact isSigmaDiscreteSetFamily_iff.mpr
      ⟨fun n ↦ {C n}, by ext S; simp [mem_range], fun _ ↦ isDiscreteSetFamily_singleton⟩
  · rintro _ ⟨n, rfl⟩
    exact hCc n
  · simpa [sUnion_range] using hCcov
  · rintro _ ⟨n, rfl⟩
    exact hCdiam n

/-- `(GLP) → (WS)`: every map with the generalized Lebesgue property is weakly separated. -/
theorem HasGLP.isWeaklySeparated {f : X → Y} (hf : HasGLP f) : IsWeaklySeparated f := by
  classical
  intro ε hε
  obtain ⟨𝒜, h𝒜sd, h𝒜c, h𝒜cov, h𝒜diam⟩ := hf (ε / 2) (by positivity)
  obtain ⟨B, rfl, hBdisc⟩ := isSigmaDiscreteSetFamily_iff.mp h𝒜sd
  let Xn : ℕ → Set X := fun n ↦ ⋃₀ B n
  have hXn_closed (n : ℕ) : IsClosed (Xn n) :=
    (hBdisc n).isClosed_sUnion fun A hA ↦ h𝒜c A (mem_iUnion.mpr ⟨n, hA⟩)
  have hcov_nat (x : X) : ∃ n : ℕ, x ∈ Xn n := by
    have hx : x ∈ ⋃₀ (⋃ n : ℕ, B n) := h𝒜cov.symm ▸ mem_univ x
    rw [sUnion_iUnion] at hx
    exact mem_iUnion.mp hx
  let n₀ (x : X) : ℕ := Nat.find (hcov_nat x)
  have hx_mem_Xn (x : X) : x ∈ Xn (n₀ x) := Nat.find_spec (hcov_nat x)
  have hx_not_lt (x : X) {k : ℕ} (hk : k < n₀ x) : x ∉ Xn k := Nat.find_min (hcov_nat x) hk
  let Fx (x : X) : Set X := (hx_mem_Xn x).choose
  have hFx_mem (x : X) : Fx x ∈ B (n₀ x) := (hx_mem_Xn x).choose_spec.1
  have hx_mem_Fx (x : X) : x ∈ Fx x := (hx_mem_Xn x).choose_spec.2
  let R (x : X) : Set X := ⋃₀ (B (n₀ x) \ {Fx x})
  have hR_closed (x : X) : IsClosed (R x) :=
    ((hBdisc (n₀ x)).mono sdiff_subset).isClosed_sUnion fun A hA ↦
      h𝒜c A (mem_iUnion.mpr ⟨n₀ x, hA.1⟩)
  have hx_not_R (x : X) : x ∉ R x := by
    rintro ⟨A, ⟨hAB, hAne⟩, hxA⟩
    exact hAne ((hBdisc (n₀ x)).pairwiseDisjoint.elim hAB (hFx_mem x)
      (Set.not_disjoint_iff.mpr ⟨x, hxA, hx_mem_Fx x⟩))
  let V (x : X) : Set X := (⋃ k ∈ Finset.range (n₀ x), Xn k)ᶜ ∩ (R x)ᶜ
  have hVo (x : X) : IsOpen (V x) :=
    (isClosed_biUnion_finset fun k _ ↦ hXn_closed k).isOpen_compl.inter
      (hR_closed x).isOpen_compl
  have hxV (x : X) : x ∈ V x :=
    ⟨fun hxU ↦ let ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hxU
      hx_not_lt x (Finset.mem_range.mp hk) hxk, hx_not_R x⟩
  refine ⟨V, fun x ↦ ⟨hVo x, hxV x⟩, fun x y hxy hyx ↦ ?_⟩
  have hle₁ : n₀ y ≤ n₀ x := not_lt.mp fun hlt ↦
    hxy.1 (mem_iUnion₂.mpr ⟨n₀ x, Finset.mem_range.mpr hlt, hx_mem_Xn x⟩)
  have hle₂ : n₀ x ≤ n₀ y := not_lt.mp fun hlt ↦
    hyx.1 (mem_iUnion₂.mpr ⟨n₀ y, Finset.mem_range.mpr hlt, hx_mem_Xn y⟩)
  have hn_eq : n₀ x = n₀ y := le_antisymm hle₂ hle₁
  have hx_in_Fy : x ∈ Fx y := by
    have hx_Xn : x ∈ Xn (n₀ y) := hn_eq ▸ hx_mem_Xn x
    obtain ⟨A, hAB, hxA⟩ := hx_Xn
    by_cases hAF : A = Fx y
    · exact hAF ▸ hxA
    · exact False.elim (hxy.2 ⟨A, ⟨hAB, hAF⟩, hxA⟩)
  have hed : edist (f x) (f y) ≤ ENNReal.ofReal (ε / 2) :=
    (Metric.edist_le_ediam_of_mem (mem_image_of_mem f hx_in_Fy)
      (mem_image_of_mem f (hx_mem_Fx y))).trans
      (h𝒜diam (Fx y) (mem_iUnion.mpr ⟨n₀ y, hFx_mem y⟩))
  rw [edist_dist] at hed
  exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed).trans_lt (half_lt_self hε)

/-- `(GLP) → (Borel 1)`: every map with the generalized Lebesgue property is $F_\sigma$-measurable.
-/
theorem HasGLP.isBaireOne {f : X → Y} (hf : HasGLP f) : Descriptive.IsBaireOne f := by
  choose 𝒜 h𝒜sd h𝒜c h𝒜cov h𝒜diam using fun n : ℕ ↦
    hf (1 / ((n : ℝ) + 1)) (by positivity)
  let ℬ : Set (Set X) := ⋃ n : ℕ, 𝒜 n
  have hℬsd : IsSigmaDiscreteSetFamily ℬ := .iUnion_nat h𝒜sd
  have hℬFσ : ∀ B ∈ ℬ, PaperLib.Descriptive.IsBoldfaceSigma0 2 B := fun B hB ↦
    let ⟨n, hn⟩ := mem_iUnion.mp hB
    (PaperLib.Descriptive.isBoldfacePi0_one_iff.mpr (h𝒜c n B hn)).isBoldfaceSigma0_succ
  have hbase : IsFunctionBase ℬ f := by
    refine isFunctionBase_iff_sUnion_subset.mpr fun V hVo ↦
      Subset.antisymm (fun x hxV ↦ ?_) (sUnion_subset fun _ hB ↦ hB.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVo (f x) hxV
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨A, hA_mem, hxA⟩ := mem_sUnion.mp (h𝒜cov n ▸ mem_univ x)
    refine mem_sUnion.mpr ⟨A, ⟨mem_iUnion.mpr ⟨n, hA_mem⟩, fun y hyA ↦ ?_⟩, hxA⟩
    have hed : edist (f y) (f x) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      (Metric.edist_le_ediam_of_mem (mem_image_of_mem f hyA) (mem_image_of_mem f hxA)).trans
        (h𝒜diam n A hA_mem)
    rw [edist_dist] at hed
    have hdist : dist (f y) (f x) < δ :=
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed).trans_lt hn
    exact hball (mem_ball.mpr hdist)
  exact isBaireOne_of_isSigmaDiscreteSetFamily_isFunctionBase hℬsd hℬFσ hbase

/-- `(LP) → (Borel 1)`: every map with the Lebesgue property is $F_\sigma$-measurable. -/
theorem HasLP.isBaireOne {f : X → Y} (hf : HasLP f) : Descriptive.IsBaireOne f :=
  hf.hasGLP.isBaireOne

/-- `(GLP) → (Cliq)` on Baire spaces: every map out of a Baire space with the generalized
Lebesgue property is cliquish. -/
theorem HasGLP.isCliquish [BaireSpace X] {f : X → Y} (hf : HasGLP f) : IsCliquish f := by
  intro ε hε U hUo hUne
  obtain ⟨𝒜, h𝒜sd, h𝒜c, h𝒜cov, h𝒜diam⟩ := hf (ε / 2) (by positivity)
  obtain ⟨B, rfl, hBdisc⟩ := isSigmaDiscreteSetFamily_iff.mp h𝒜sd
  let Xn : ℕ → Set X := fun n ↦ ⋃₀ B n
  have hXn_closed (n : ℕ) : IsClosed (Xn n) :=
    (hBdisc n).isClosed_sUnion fun A hA ↦ h𝒜c A (mem_iUnion.mpr ⟨n, hA⟩)
  have hcov : (⋃ n : ℕ, Xn n) = Set.univ := by
    rw [← sUnion_iUnion]
    exact h𝒜cov
  have _ : BaireSpace U := hUo.baireSpace
  have hex_int : ∃ n : ℕ, (U ∩ interior (Xn n)).Nonempty := by
    by_contra hnot
    have hemp : ∀ n : ℕ, ¬ (U ∩ interior (Xn n)).Nonempty := fun n h ↦ hnot ⟨n, h⟩
    have hnd : ∀ n : ℕ, IsNowhereDense ((Subtype.val : U → X) ⁻¹' Xn n) := by
      intro n
      rw [IsNowhereDense, IsClosed.closure_eq ((hXn_closed n).preimage continuous_subtype_val)]
      ext ⟨x, hxU⟩
      simp only [mem_empty_iff_false, iff_false]
      intro hxint
      obtain ⟨W, hWo, hWsub⟩ := isOpen_induced_iff.mp
        (isOpen_interior : IsOpen (interior ((Subtype.val : U → X) ⁻¹' Xn n)))
      have hxW : x ∈ W := (Set.ext_iff.mp hWsub ⟨x, hxU⟩).mpr hxint
      have hWU_sub : W ∩ U ⊆ Xn n := fun z ⟨hzW, hzU⟩ ↦
        @interior_subset U _ ((Subtype.val : U → X) ⁻¹' Xn n) ⟨z, hzU⟩
          ((Set.ext_iff.mp hWsub ⟨z, hzU⟩).mp hzW)
      exact hemp n ⟨x, hxU, mem_interior.mpr ⟨W ∩ U, hWU_sub, hWo.inter hUo, hxW, hxU⟩⟩
    have hint_U : interior (⋃ n : ℕ, ((Subtype.val : U → X) ⁻¹' Xn n)) = ∅ :=
      interior_iUnion_eq_empty_of_isClosed_nat
        (fun n ↦ (hXn_closed n).preimage continuous_subtype_val) hnd
    have huniv : (⋃ n : ℕ, ((Subtype.val : U → X) ⁻¹' Xn n)) = Set.univ := by
      ext ⟨x, hxU⟩
      simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
      exact mem_iUnion.mp (hcov ▸ mem_univ x)
    rw [huniv, interior_univ] at hint_U
    obtain ⟨x, hxU⟩ := hUne
    have : (⟨x, hxU⟩ : U) ∈ (∅ : Set U) := hint_U ▸ mem_univ _
    exact this
  obtain ⟨n₀, x, hxU, hxint⟩ := hex_int
  have hx_Xn : x ∈ Xn n₀ := interior_subset hxint
  obtain ⟨A₀, hA₀B, hxA₀⟩ := hx_Xn
  have hn₀ := hBdisc n₀
  rw [isDiscreteSetFamily_iff] at hn₀
  obtain ⟨V, hVo, hxV, hVsub⟩ := hn₀ x
  refine ⟨U ∩ interior (Xn n₀) ∩ V, inter_subset_left.trans inter_subset_left,
    (hUo.inter isOpen_interior).inter hVo, ⟨x, ⟨hxU, hxint⟩, hxV⟩, ?_⟩
  have hsubA : U ∩ interior (Xn n₀) ∩ V ⊆ A₀ := by
    rintro y ⟨⟨_, hyint⟩, hyV⟩
    obtain ⟨A, hAB, hyA⟩ := (interior_subset hyint : y ∈ Xn n₀)
    have hAA₀ : A = A₀ := hVsub ⟨hAB, y, hyV, hyA⟩ ⟨hA₀B, x, hxV, hxA₀⟩
    exact hAA₀ ▸ hyA
  exact ((Metric.ediam_mono (image_mono hsubA)).trans
    (h𝒜diam A₀ (mem_iUnion.mpr ⟨n₀, hA₀B⟩))).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))

/-- `(GLP) → (Frag)` on hereditarily Baire spaces: every map out of a hereditarily Baire space
with the generalized Lebesgue property is fragmentable. -/
theorem HasGLP.isFragmentable (hX : TopologicalSpace.IsHereditarilyBaireSpace X) {f : X → Y}
    (hf : HasGLP f) : IsFragmentable f := by
  rw [isFragmentable_iff_restrict_isCliquish]
  intro F hFc _
  have _ : BaireSpace F := hX.baireSpace_of_isClosed F hFc
  refine HasGLP.isCliquish fun ε hε ↦ ?_
  obtain ⟨𝒜, h𝒜sd, h𝒜c, h𝒜cov, h𝒜diam⟩ := hf ε hε
  refine ⟨(fun A : Set X ↦ (Subtype.val : F → X) ⁻¹' A) '' 𝒜,
    h𝒜sd.image_preimage_subtypeVal F, ?_, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact (h𝒜c A hA).preimage continuous_subtype_val
  · ext ⟨x, hxF⟩
    simp only [mem_sUnion, mem_image, mem_univ, iff_true]
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp (h𝒜cov ▸ mem_univ x)
    exact ⟨(Subtype.val : F → X) ⁻¹' A, ⟨A, hA, rfl⟩, hxA⟩
  · rintro _ ⟨A, hA, rfl⟩
    refine (Metric.ediam_mono ?_).trans (h𝒜diam A hA)
    rintro _ ⟨⟨x, hxF⟩, hxA, rfl⟩
    exact ⟨x, hxA, rfl⟩

/-- `(Borel 1) → (LP)` for separable targets: every $F_\sigma$-measurable map into a separable
metric space has the Lebesgue property. -/
theorem hasLP_of_isBaireOne [SeparableSpace Y] {f : X → Y}
    (hf : Descriptive.IsBaireOne f) : HasLP f := by
  intro ε hε
  rcases isEmpty_or_nonempty Y with hYe | hYne
  · refine ⟨fun _ ↦ Set.univ, fun _ ↦ isClosed_univ, Set.iUnion_const Set.univ, fun _ ↦ ?_⟩
    have himg : f '' Set.univ = ∅ := Set.eq_empty_of_isEmpty _
    rw [himg, Metric.ediam_empty]
    exact bot_le
  · obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Y
    have hpre (m : ℕ) : ∃ F : ℕ → Set X,
        (∀ k, IsClosed (F k)) ∧ f ⁻¹' Metric.ball (d m) (ε / 3) = ⋃ k, F k :=
      Descriptive.isBaireOne_iff_exists_isClosed_iUnion.mp hf
        (Metric.ball (d m) (ε / 3)) Metric.isOpen_ball
    choose F hFc hFeq using hpre
    let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
    refine ⟨fun n ↦ F (e n).1 (e n).2, fun n ↦ hFc (e n).1 (e n).2, ?_, fun n ↦ ?_⟩
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨m, hm⟩ := hd.mem_nhds (Metric.ball_mem_nhds (f x) (by positivity : 0 < ε / 3))
      have hx_pre : x ∈ f ⁻¹' Metric.ball (d m) (ε / 3) := by
        rw [mem_preimage, Metric.mem_ball, dist_comm]
        exact Metric.mem_ball.mp hm
      rw [hFeq m, mem_iUnion] at hx_pre
      obtain ⟨k, hxk⟩ := hx_pre
      exact ⟨e.symm (m, k), by simpa using hxk⟩
    · refine Metric.ediam_le_of_forall_dist_le fun y₁ hy₁ y₂ hy₂ ↦ ?_
      obtain ⟨x₁, hx₁, rfl⟩ := hy₁
      obtain ⟨x₂, hx₂, rfl⟩ := hy₂
      have hx₁_pre : x₁ ∈ f ⁻¹' Metric.ball (d (e n).1) (ε / 3) :=
        hFeq (e n).1 ▸ mem_iUnion.mpr ⟨(e n).2, hx₁⟩
      have hx₂_pre : x₂ ∈ f ⁻¹' Metric.ball (d (e n).1) (ε / 3) :=
        hFeq (e n).1 ▸ mem_iUnion.mpr ⟨(e n).2, hx₂⟩
      have h1 : dist (f x₁) (d (e n).1) < ε / 3 := Metric.mem_ball.mp hx₁_pre
      have h2 : dist (f x₂) (d (e n).1) < ε / 3 := Metric.mem_ball.mp hx₂_pre
      exact (calc
        dist (f x₁) (f x₂) ≤ dist (f x₁) (d (e n).1) + dist (f x₂) (d (e n).1) :=
          dist_triangle_right _ _ _
        _ < ε / 3 + ε / 3 := add_lt_add h1 h2
        _ < ε := by linarith).le

/-- All implications between `(WS)`, `(Frag)`, `(Cliq)`, `(LP)`, `(GLP)`, `(PCP)`, `(PWD)`, and
`(Borel 1)` for a map `f : X → Y` from an arbitrary topological space `X` into a metric space `Y`.
-/
theorem theorem_2_2 (f : X → Y) :
    (IsFragmentable f → IsCliquish f) ∧
    (IsFragmentable f → IsWeaklySeparated f) ∧
    (TopologicalSpace.IsHereditarilyBaireSpace X → IsFragmentable f → HasPCP f) ∧
    (BaireSpace X → HasGLP f → IsCliquish f) ∧
    (HasGLP f → IsWeaklySeparated f) ∧
    (HasLP f → HasGLP f) ∧
    (HasPCP f → IsFragmentable f) ∧
    (HasGLP f → Descriptive.IsBaireOne f) ∧
    (SeparableSpace Y → Descriptive.IsBaireOne f → HasLP f) ∧
    (BaireSpace X → IsCliquish f → HasPWD f) ∧
    (HasPWD f → IsCliquish f) ∧
    (TopologicalSpace.IsHereditarilyBaireSpace X → HasGLP f → IsFragmentable f) :=
  ⟨IsFragmentable.isCliquish,
   IsFragmentable.isWeaklySeparated,
   fun hX hf ↦ hf.hasPCP hX,
   fun _ hf ↦ hf.isCliquish,
   HasGLP.isWeaklySeparated,
   HasLP.hasGLP,
   HasPCP.isFragmentable,
   HasGLP.isBaireOne,
   fun _ hf ↦ hasLP_of_isBaireOne hf,
   fun _ hf ↦ hf.hasPWD,
   HasPWD.isCliquish,
   fun hX hf ↦ hf.isFragmentable hX⟩

end Theorem22

/-! ### Theorem 2.3 & Corollary 2.4: Metric-domain implications (`\label{thm:metricX}`, `Cor4`)
-/

section Theorem23

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- `(WS) ↔ (LTZ)` on metric spaces: weak separation is equivalent to the Lee–Tang–Zhao
property. -/
theorem isWeaklySeparated_iff_hasLTZ {f : X → Y} : IsWeaklySeparated f ↔ HasLTZ f := by
  refine ⟨fun hf ε hε ↦ ?_, fun hf ε hε ↦ ?_⟩
  · obtain ⟨V, hV, hdist⟩ := hf ε hε
    choose δ hδ_pos hball using fun x : X ↦ Metric.isOpen_iff.mp (hV x).1 x (hV x).2
    refine ⟨δ, hδ_pos, fun x y hxy ↦ hdist x y ?_ ?_⟩
    · exact hball y (Metric.mem_ball.mpr (lt_of_lt_of_le hxy (min_le_right _ _)))
    · exact hball x (Metric.mem_ball.mpr (lt_of_lt_of_le (dist_comm y x ▸ hxy) (min_le_left _ _)))
  · obtain ⟨δ, hδ_pos, hdist⟩ := hf ε hε
    refine ⟨fun x ↦ Metric.ball x (δ x),
      fun x ↦ ⟨Metric.isOpen_ball, Metric.mem_ball_self (hδ_pos x)⟩,
      fun x y hxy hyx ↦ hdist x y (lt_min ?_ ?_)⟩
    · exact dist_comm x y ▸ Metric.mem_ball.mp hyx
    · exact Metric.mem_ball.mp hxy

/-- `(LTZ) → (GLP)` on metric spaces. -/
theorem HasLTZ.hasGLP {f : X → Y} (hf : HasLTZ f) : HasGLP f := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hdist⟩ := hf (ε / 3) (by positivity)
  let Xn : ℕ → Set X := fun n ↦ {x : X | 1 / ((n : ℝ) + 1) ≤ δ x}
  choose ℬ hℬsd _ hℬcov hℬdiam using fun n : ℕ ↦
    exists_isSigmaDiscreteSetFamily_isOpen_ediam_lt X
      (by positivity : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)))
  let 𝒜 : ℕ → Set (Set X) := fun n ↦ closure '' ((fun U : Set X ↦ U ∩ Xn n) '' ℬ n)
  have h𝒜sd (n : ℕ) : IsSigmaDiscreteSetFamily (𝒜 n) :=
    (isSigmaDiscreteSetFamily_inter_right (hℬsd n) (Xn n)).image_closure
  refine ⟨⋃ n : ℕ, 𝒜 n, .iUnion_nat h𝒜sd, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨n, _, ⟨_, -, rfl⟩, rfl⟩ := mem_iUnion.mp hA
    exact isClosed_closure
  · ext x
    simp only [mem_sUnion, mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hδ_pos x)
    obtain ⟨U, hUℬ, hxU⟩ := mem_sUnion.mp (hℬcov n ▸ mem_univ x)
    exact ⟨closure (U ∩ Xn n), ⟨n, mem_image_of_mem closure ⟨U, hUℬ, rfl⟩⟩,
      subset_closure ⟨hxU, hn.le⟩⟩
  · intro A hA
    obtain ⟨n, _, ⟨U, hUℬ, rfl⟩, rfl⟩ := mem_iUnion.mp hA
    refine Metric.ediam_le_of_forall_dist_le fun y₁ hy₁ y₂ hy₂ ↦ ?_
    obtain ⟨z₁, hz₁cl, rfl⟩ := hy₁
    obtain ⟨z₂, hz₂cl, rfl⟩ := hy₂
    have hr_pos : 0 < 1 / (4 * ((n : ℝ) + 1)) := by positivity
    obtain ⟨x₁, ⟨hx₁U, hx₁X⟩, hx₁B⟩ := Metric.mem_closure_iff.mp hz₁cl
      (min (δ z₁) (1 / (4 * ((n : ℝ) + 1)))) (lt_min (hδ_pos z₁) hr_pos)
    obtain ⟨x₂, ⟨hx₂U, hx₂X⟩, hx₂B⟩ := Metric.mem_closure_iff.mp hz₂cl
      (min (δ z₂) (1 / (4 * ((n : ℝ) + 1)))) (lt_min (hδ_pos z₂) hr_pos)
    have h4le : (1 : ℝ) / (4 * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith : (n : ℝ) + 1 ≤ 4 * ((n : ℝ) + 1))
    have hz₁x₁ : dist z₁ x₁ < min (δ z₁) (δ x₁) := lt_min (lt_of_lt_of_le hx₁B (min_le_left _ _))
      ((lt_of_lt_of_le hx₁B (min_le_right _ _)).trans_le (h4le.trans hx₁X))
    have hz₂x₂ : dist z₂ x₂ < min (δ z₂) (δ x₂) := lt_min (lt_of_lt_of_le hx₂B (min_le_left _ _))
      ((lt_of_lt_of_le hx₂B (min_le_right _ _)).trans_le (h4le.trans hx₂X))
    have hx₁x₂_ed : edist x₁ x₂ < ENNReal.ofReal (1 / (2 * ((n : ℝ) + 1))) :=
      (Metric.edist_le_ediam_of_mem hx₁U hx₂U).trans_lt (hℬdiam n U hUℬ)
    rw [edist_dist] at hx₁x₂_ed
    have hx₁x₂_lt : dist x₁ x₂ < 1 / (2 * ((n : ℝ) + 1)) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hx₁x₂_ed
    have hhalf : (1 : ℝ) / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]
      linarith
    have hx₁x₂_min : dist x₁ x₂ < min (δ x₁) (δ x₂) :=
      lt_min ((hx₁x₂_lt.trans hhalf).trans_le hx₁X) ((hx₁x₂_lt.trans hhalf).trans_le hx₂X)
    have h12 : dist (f z₁) (f z₂) ≤ dist (f z₁) (f x₁) + dist (f x₁) (f z₂) := dist_triangle _ _ _
    have h23 : dist (f x₁) (f z₂) ≤ dist (f x₁) (f x₂) + dist (f x₂) (f z₂) := dist_triangle _ _ _
    have h3 : dist (f x₂) (f z₂) < ε / 3 := by rw [dist_comm]; exact hdist z₂ x₂ hz₂x₂
    have h1 := hdist z₁ x₁ hz₁x₁
    have h2 := hdist x₁ x₂ hx₁x₂_min
    linarith

/-- `(WS) → (GLP)` on metric spaces. -/
theorem IsWeaklySeparated.hasGLP {f : X → Y} (hf : IsWeaklySeparated f) : HasGLP f :=
  (isWeaklySeparated_iff_hasLTZ.mp hf).hasGLP

/-- `(GLP) → (LTZ)` on metric spaces. -/
theorem HasGLP.hasLTZ {f : X → Y} (hf : HasGLP f) : HasLTZ f :=
  isWeaklySeparated_iff_hasLTZ.mp hf.isWeaklySeparated

/-- `(Frag) → (Borel 1)` on metric spaces. -/
theorem IsFragmentable.isBaireOne {f : X → Y} (hf : IsFragmentable f) :
    Descriptive.IsBaireOne f := by
  classical
  have hpiece (r : ℕ) : ∃ ℰ : Set (Set X),
      IsSigmaDiscreteSetFamily ℰ ∧ (∀ E ∈ ℰ, PaperLib.Descriptive.IsBoldfaceSigma0 2 E) ∧
      ⋃₀ ℰ = Set.univ ∧ ∀ E ∈ ℰ, Metric.ediam (f '' E) < ENNReal.ofReal (1 / ((r : ℝ) + 1)) := by
    have hr : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
    let θ : Ordinal := Ordinal.type (WellOrderingRel : Set X → Set X → Prop)
    let ι := θ.ToType
    let eι : Set X ≃ ι :=
      (Ordinal.enum (WellOrderingRel : Set X → Set X → Prop)).symm.toEquiv.trans
        Ordinal.ToType.mk.toEquiv
    let step : ∀ i : ι, (∀ j < i, {U : Set X // IsOpen U}) → {U : Set X // IsOpen U} :=
      fun i rec ↦
        let W : Set X := ⋃ j : {j : ι // j < i}, (rec j.1 j.2).1
        let hWo : IsOpen W := isOpen_iUnion fun j ↦ (rec j.1 j.2).2
        if hCne : Wᶜ.Nonempty then
          let h := hf (1 / ((r : ℝ) + 1)) hr Wᶜ hWo.isClosed_compl hCne
          ⟨h.choose, h.choose_spec.1⟩
        else ⟨∅, isOpen_empty⟩
    let U_sub : ι → {U : Set X // IsOpen U} := wellFounded_lt.fix step
    let U : ι → Set X := fun i ↦ (U_sub i).1
    have hUo (i : ι) : IsOpen (U i) := (U_sub i).2
    let Wlt : ι → Set X := fun i ↦ ⋃ j : {j : ι // j < i}, U j.1
    let C : ι → Set X := fun i ↦ (Wlt i)ᶜ
    have hstep_spec (i : ι) (hCne : (C i).Nonempty) :
        (U i ∩ C i).Nonempty ∧
          Metric.ediam (f '' (U i ∩ C i)) < ENNReal.ofReal (1 / ((r : ℝ) + 1)) := by
      have hfix : U_sub i = step i (fun j _ ↦ U_sub j) := wellFounded_lt.fix_eq step i
      dsimp only [U, C, Wlt] at hCne ⊢
      rw [hfix]
      simp only [step, hCne, ↓reduceDIte]
      exact (hf (1 / ((r : ℝ) + 1)) hr _ (isOpen_iUnion fun j : {j : ι // j < i} ↦
        (U_sub j.1).2).isClosed_compl hCne).choose_spec.2
    have hcov : (⋃ i : ι, U i) = Set.univ := by
      by_contra hnotcov
      have hex_out : ∃ x₀ : X, x₀ ∉ ⋃ i : ι, U i := by
        by_contra! hall
        exact hnotcov (eq_univ_of_forall hall)
      obtain ⟨x₀, hx₀⟩ := hex_out
      have hCne_all (i : ι) : (C i).Nonempty := ⟨x₀, fun hxW ↦
        let ⟨j, hxj⟩ := mem_iUnion.mp hxW
        hx₀ (mem_iUnion.mpr ⟨j.1, hxj⟩)⟩
      choose p hp using fun i : ι ↦ (hstep_spec i (hCne_all i)).1
      have hinj : Injective (fun s : Set X ↦ p (eι s)) := by
        intro s₁ s₂ heq
        dsimp only at heq
        apply eι.injective
        rcases lt_trichotomy (eι s₁) (eι s₂) with hlt | h_eq | hgt
        · exact False.elim ((hp (eι s₂)).2 (heq ▸ mem_iUnion.mpr ⟨⟨eι s₁, hlt⟩, (hp (eι s₁)).1⟩))
        · exact h_eq
        · exact False.elim ((hp (eι s₁)).2 (heq.symm ▸ mem_iUnion.mpr ⟨⟨eι s₂, hgt⟩,
          (hp (eι s₂)).1⟩))
      exact Function.cantor_injective _ hinj
    obtain ⟨E, hE_sub, hE_Fσ, hE_disc, -, hE_cov⟩ :=
      exists_isDiscreteFamily_isBoldfaceSigma0_two_refinement_wellFoundedLT U hUo hcov
    refine ⟨⋃ k : ℕ, Set.range (E k), isSigmaDiscreteSetFamily_iff.mpr
      ⟨fun k ↦ Set.range (E k), rfl, fun k ↦ (hE_disc k).isDiscreteSetFamily_range⟩, ?_, ?_, ?_⟩
    · rintro _ hA
      obtain ⟨k, i, rfl⟩ := mem_iUnion.mp hA
      exact hE_Fσ k i
    · rw [sUnion_iUnion]
      simpa only [sUnion_range] using hE_cov
    · rintro _ hA
      obtain ⟨k, i, rfl⟩ := mem_iUnion.mp hA
      have hsub_UC : E k i ⊆ U i ∩ C i := fun x hx ↦
        ⟨(hE_sub k i hx).1, fun hxW ↦
          let ⟨j, hxj⟩ := mem_iUnion.mp hxW
          (hE_sub k i hx).2 (mem_iUnion₂.mpr ⟨j.1, j.2, hxj⟩)⟩
      rcases (E k i).eq_empty_or_nonempty with hemp | hne
      · rw [hemp, image_empty, Metric.ediam_empty]
        exact ENNReal.ofReal_pos.mpr hr
      · exact (Metric.ediam_mono (image_mono hsub_UC)).trans_lt
          (hstep_spec i ((hne.mono hsub_UC).mono inter_subset_right)).2
  choose ℰ hℰsd hℰFσ hℰcov hℰdiam using hpiece
  let ℬ : Set (Set X) := ⋃ r : ℕ, ℰ r
  have hℬsd : IsSigmaDiscreteSetFamily ℬ := .iUnion_nat hℰsd
  have hℬFσ : ∀ E ∈ ℬ, PaperLib.Descriptive.IsBoldfaceSigma0 2 E := fun E hE ↦
    let ⟨r, hr⟩ := mem_iUnion.mp hE
    hℰFσ r E hr
  have hbase : IsFunctionBase ℬ f := by
    refine isFunctionBase_iff_sUnion_subset.mpr fun V hVo ↦
      Subset.antisymm (fun x hxV ↦ ?_) (sUnion_subset fun _ hE ↦ hE.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVo (f x) hxV
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hδ
    have hxU : x ∈ ⋃₀ ℰ r := hℰcov r ▸ mem_univ x
    obtain ⟨E, hE_mem, hxE⟩ := mem_sUnion.mp hxU
    refine mem_sUnion.mpr ⟨E, ⟨mem_iUnion.mpr ⟨r, hE_mem⟩, fun y hyE ↦ ?_⟩, hxE⟩
    have hed : edist (f y) (f x) < ENNReal.ofReal (1 / ((r : ℝ) + 1)) :=
      (Metric.edist_le_ediam_of_mem (mem_image_of_mem f hyE) (mem_image_of_mem f hxE)).trans_lt
        (hℰdiam r E hE_mem)
    rw [edist_dist] at hed
    exact hball (mem_ball.mpr (((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hed).trans hr))
  exact isBaireOne_of_isSigmaDiscreteSetFamily_isFunctionBase hℬsd hℬFσ hbase

private lemma oscillation_le_ediam_of_isOpen {f : X → Y} {U : Set X} (hUo : IsOpen U) {x : X}
    (hxU : x ∈ U) : oscillation f x ≤ Metric.ediam (f '' U) :=
  biInf_le Metric.ediam
    (Filter.mem_map.mpr (mem_of_superset (hUo.mem_nhds hxU) (subset_preimage_image f U)))

private lemma exists_continuousAt_of_isBaireOne [Nonempty X]
    (hX : TopologicalSpace.IsHereditarilyBaireSpace X) {f : X → Y}
    (hf : Descriptive.IsBaireOne f) :
    ∃ x : X, ContinuousAt f x := by
  classical
  by_contra! hnocont
  have hosc_pos : ∀ x : X, ∃ n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ oscillation f x := by
    intro x
    have hne0 : oscillation f x ≠ 0 := fun h0 ↦
      hnocont x ((Set.ext_iff.mp (setOf_oscillation_eq_zero f) x).mp h0)
    rcases eq_top_or_lt_top (oscillation f x) with htop | hlt
    · exact ⟨0, htop ▸ le_top⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hne0 hlt.ne)
      exact ⟨n, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hn |>.le.trans
        ENNReal.ofReal_toReal_le⟩
  let A : ℕ → Set X := fun n ↦ {x : X | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ oscillation f x}
  have hAc (n : ℕ) : IsClosed (A n) := isClosed_setOf_le_oscillation f _
  have hAcov : (⋃ n : ℕ, A n) = Set.univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr (hosc_pos x)
  have _ : BaireSpace X := @TopologicalSpace.IsHereditarilyBaireSpace.toBaireSpace X _ hX
  have hex_int : ∃ n : ℕ, (interior (A n)).Nonempty := by
    by_contra hnot
    have hemp : ∀ n : ℕ, ¬ (interior (A n)).Nonempty := fun n h ↦ hnot ⟨n, h⟩
    have hnd : ∀ n : ℕ, IsNowhereDense (A n) := fun n ↦ by
      rw [IsNowhereDense, (hAc n).closure_eq]
      exact eq_empty_iff_forall_notMem.mpr fun x hx ↦ hemp n ⟨x, hx⟩
    have hint := interior_iUnion_eq_empty_of_isClosed_nat hAc hnd
    rw [hAcov, interior_univ] at hint
    exact (hint ▸ mem_univ ‹Nonempty X›.some : ‹Nonempty X›.some ∈ (∅ : Set X)).elim
  obtain ⟨n₀, x_init, hx_init⟩ := hex_int
  let U₀ : Set X := interior (A n₀)
  let H : Set X := closure U₀
  have hHc : IsClosed H := isClosed_closure
  have hH_sub : H ⊆ A n₀ := closure_minimal interior_subset (hAc n₀)
  have hH_diam : ∀ W : Set X, IsOpen W → (W ∩ H).Nonempty →
      ENNReal.ofReal (1 / ((n₀ : ℝ) + 1)) ≤ Metric.ediam (f '' (W ∩ H)) := by
    intro W hWo ⟨y, hyW, hyH⟩
    obtain ⟨x, hxW, hxU₀⟩ := mem_closure_iff.mp hyH W hWo hyW
    exact (hH_sub (subset_closure hxU₀)).trans
      ((oscillation_le_ediam_of_isOpen (hWo.inter isOpen_interior) ⟨hxW, hxU₀⟩).trans
        (Metric.ediam_mono (image_mono (inter_subset_inter_right W subset_closure))))
  let r : ℝ := 1 / (4 * ((n₀ : ℝ) + 1))
  have hr_pos : 0 < r := by positivity
  obtain ⟨𝒱, h𝒱sd, h𝒱o, h𝒱cov, h𝒱diam⟩ :=
    exists_isSigmaDiscreteSetFamily_isOpen_ediam_lt Y hr_pos
  obtain ⟨ℬ, rfl, hℬdisc⟩ := isSigmaDiscreteSetFamily_iff.mp h𝒱sd
  have hpre (k : ℕ) : ∃ E : ℕ → Set X, (∀ m, IsClosed (E m)) ∧ f ⁻¹' (⋃₀ ℬ k) = ⋃ m, E m :=
    Descriptive.isBaireOne_iff_exists_isClosed_iUnion.mp hf (⋃₀ ℬ k)
      (isOpen_sUnion fun V hV ↦ h𝒱o V (mem_iUnion.mpr ⟨k, hV⟩))
  choose E hEc hEeq using hpre
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let C_H : ℕ → Set H := fun p ↦ (Subtype.val : H → X) ⁻¹' E (e p).1 (e p).2
  have hCH_closed (p : ℕ) : IsClosed (C_H p) :=
    (hEc (e p).1 (e p).2).preimage continuous_subtype_val
  have hCH_cov : (⋃ p : ℕ, C_H p) = Set.univ := by
    ext ⟨x, hxH⟩
    simp only [C_H, mem_iUnion, mem_preimage, mem_univ, iff_true]
    obtain ⟨V, hV, hfxV⟩ := mem_sUnion.mp (h𝒱cov ▸ mem_univ (f x))
    obtain ⟨k, hVk⟩ := mem_iUnion.mp hV
    have hx_pre : x ∈ f ⁻¹' (⋃₀ ℬ k) := mem_sUnion.mpr ⟨V, hVk, hfxV⟩
    rw [hEeq k, mem_iUnion] at hx_pre
    obtain ⟨m, hxm⟩ := hx_pre
    exact ⟨e.symm (k, m), by simpa using hxm⟩
  have _ : BaireSpace H := hX.baireSpace_of_isClosed H hHc
  have hex_H : ∃ p : ℕ, (interior (C_H p)).Nonempty := by
    by_contra hnot
    have hemp : ∀ p : ℕ, ¬ (interior (C_H p)).Nonempty := fun p h ↦ hnot ⟨p, h⟩
    have hnd : ∀ p : ℕ, IsNowhereDense (C_H p) := fun p ↦ by
      rw [IsNowhereDense, (hCH_closed p).closure_eq]
      exact eq_empty_iff_forall_notMem.mpr fun x hx ↦ hemp p ⟨x, hx⟩
    have hint := interior_iUnion_eq_empty_of_isClosed_nat hCH_closed hnd
    rw [hCH_cov, interior_univ] at hint
    exact (hint ▸ mem_univ (⟨x_init, subset_closure hx_init⟩ : H) :
      (⟨x_init, subset_closure hx_init⟩ : H) ∈ (∅ : Set H)).elim
  obtain ⟨p₀, ⟨⟨x₀, hx₀H⟩, hx₀int⟩⟩ := hex_H
  obtain ⟨G₀, hG₀o, hG₀eq⟩ := isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior (C_H p₀)))
  have hx₀G₀ : x₀ ∈ G₀ := (Set.ext_iff.mp hG₀eq ⟨x₀, hx₀H⟩).mpr hx₀int
  let k₀ : ℕ := (e p₀).1
  let m₀ : ℕ := (e p₀).2
  let 𝒲 : Set (Set Y) := ℬ k₀
  let O₀ : Set X := G₀ ∩ H
  have hO₀_sub : O₀ ⊆ f ⁻¹' (⋃₀ 𝒲) := by
    intro x ⟨hxG₀, hxH⟩
    have hxint : (⟨x, hxH⟩ : H) ∈ interior (C_H p₀) := (Set.ext_iff.mp hG₀eq ⟨x, hxH⟩).mp hxG₀
    have hxCH : (⟨x, hxH⟩ : H) ∈ C_H p₀ := interior_subset hxint
    have hxU : x ∈ ⋃ m, E k₀ m := mem_iUnion.mpr ⟨m₀, hxCH⟩
    rw [← hEeq k₀] at hxU
    exact hxU
  have hHits_unc : ∀ G : Set X, IsOpen G → (G ∩ O₀).Nonempty →
      ¬ ({V ∈ 𝒲 | (G ∩ O₀ ∩ f ⁻¹' V).Nonempty}).Countable := by
    intro G hGo hGO₀ne hcnt
    let Hits : Set (Set Y) := {V ∈ 𝒲 | (G ∩ O₀ ∩ f ⁻¹' V).Nonempty}
    have hVpre (V : Hits) : ∃ Fv : ℕ → Set X, (∀ j, IsClosed (Fv j)) ∧ f ⁻¹' V.1 = ⋃ j, Fv j :=
      Descriptive.isBaireOne_iff_exists_isClosed_iUnion.mp hf V.1
        (h𝒱o V.1 (mem_iUnion.mpr ⟨k₀, V.2.1⟩))
    choose Fv hFvc hFveq using hVpre
    let GO₀_sub : Set H := (Subtype.val : H → X) ⁻¹' (G ∩ G₀)
    have hGO₀_open : IsOpen GO₀_sub := (hGo.inter hG₀o).preimage continuous_subtype_val
    have _ : BaireSpace GO₀_sub := hGO₀_open.baireSpace
    have hGO₀_ne : Nonempty GO₀_sub :=
      let ⟨x, hxG, hxG₀, hxH⟩ := hGO₀ne
      ⟨⟨⟨x, hxH⟩, hxG, hxG₀⟩⟩
    have _ : Countable Hits := hcnt.to_subtype
    have hHits_ne : Nonempty Hits :=
      let ⟨x, hxG, hxO₀⟩ := hGO₀ne
      let ⟨V, hV𝒲, hfxV⟩ := mem_sUnion.mp (hO₀_sub hxO₀)
      ⟨⟨V, hV𝒲, x, ⟨hxG, hxO₀⟩, hfxV⟩⟩
    obtain ⟨q, hq_surj⟩ := exists_surjective_nat (Hits × ℕ)
    let D_sub : ℕ → Set GO₀_sub := fun s ↦
      ((Subtype.val : H → X) ∘ (Subtype.val : GO₀_sub → H)) ⁻¹' Fv (q s).1 (q s).2
    have hD_closed (s : ℕ) : IsClosed (D_sub s) :=
      (hFvc (q s).1 (q s).2).preimage (continuous_subtype_val.comp continuous_subtype_val)
    have hD_cov : (⋃ s : ℕ, D_sub s) = Set.univ := by
      ext ⟨⟨x, hxH⟩, hxG, hxG₀⟩
      simp only [D_sub, mem_iUnion, mem_preimage, Function.comp_apply, mem_univ, iff_true]
      obtain ⟨V, hV𝒲, hfxV⟩ := mem_sUnion.mp (hO₀_sub ⟨hxG₀, hxH⟩)
      have hV_hits : V ∈ Hits := ⟨hV𝒲, x, ⟨hxG, hxG₀, hxH⟩, hfxV⟩
      have hx_pre : x ∈ f ⁻¹' (⟨V, hV_hits⟩ : Hits).1 := hfxV
      rw [hFveq ⟨V, hV_hits⟩, mem_iUnion] at hx_pre
      obtain ⟨j, hxj⟩ := hx_pre
      obtain ⟨s, hs⟩ := hq_surj (⟨V, hV_hits⟩, j)
      exact ⟨s, hs ▸ hxj⟩
    have hex_s : ∃ s : ℕ, (interior (D_sub s)).Nonempty := by
      by_contra hnot
      have hemp : ∀ s : ℕ, ¬ (interior (D_sub s)).Nonempty := fun s h ↦ hnot ⟨s, h⟩
      have hnd : ∀ s : ℕ, IsNowhereDense (D_sub s) := fun s ↦ by
        rw [IsNowhereDense, (hD_closed s).closure_eq]
        exact eq_empty_iff_forall_notMem.mpr fun x hx ↦ hemp s ⟨x, hx⟩
      have hint := interior_iUnion_eq_empty_of_isClosed_nat hD_closed hnd
      rw [hD_cov, interior_univ] at hint
      exact (hint ▸ mem_univ hGO₀_ne.some : hGO₀_ne.some ∈ (∅ : Set GO₀_sub)).elim
    obtain ⟨s₀, z₀, hz₀int⟩ := hex_s
    obtain ⟨G'H, hG'Ho, hG'Heq⟩ :=
      isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior (D_sub s₀)))
    obtain ⟨G', hG'o, hG'eq⟩ := isOpen_induced_iff.mp hG'Ho
    have hz₀G'H : z₀.1 ∈ G'H := (Set.ext_iff.mp hG'Heq z₀).mpr hz₀int
    have hz₀G' : z₀.1.1 ∈ G' := (Set.ext_iff.mp hG'eq z₀.1).mpr hz₀G'H
    have hG'GO₀_ne : ((G' ∩ (G ∩ G₀)) ∩ H).Nonempty :=
      ⟨z₀.1.1, ⟨hz₀G', z₀.2.1, z₀.2.2⟩, z₀.1.2⟩
    have hG'GO₀_sub : G' ∩ (G ∩ G₀) ∩ H ⊆ f ⁻¹' (q s₀).1.1 := by
      rintro x ⟨⟨hxG', hxG, hxG₀⟩, hxH⟩
      have hxG'H : (⟨x, hxH⟩ : H) ∈ G'H := (Set.ext_iff.mp hG'eq ⟨x, hxH⟩).mp hxG'
      have hxint : (⟨⟨x, hxH⟩, ⟨hxG, hxG₀⟩⟩ : GO₀_sub) ∈ interior (D_sub s₀) :=
        (Set.ext_iff.mp hG'Heq ⟨⟨x, hxH⟩, ⟨hxG, hxG₀⟩⟩).mp hxG'H
      have hxD : (⟨⟨x, hxH⟩, ⟨hxG, hxG₀⟩⟩ : GO₀_sub) ∈ D_sub s₀ := interior_subset hxint
      have hmem : x ∈ f ⁻¹' (q s₀).1.1 := by
        rw [hFveq (q s₀).1]
        exact mem_iUnion.mpr ⟨(q s₀).2, hxD⟩
      exact hmem
    have hlow := hH_diam (G' ∩ (G ∩ G₀)) (hG'o.inter (hGo.inter hG₀o)) hG'GO₀_ne
    have hupp : Metric.ediam (f '' (G' ∩ (G ∩ G₀) ∩ H)) < ENNReal.ofReal r :=
      (Metric.ediam_mono (image_subset_iff.mpr hG'GO₀_sub)).trans_lt
        (h𝒱diam (q s₀).1.1 (mem_iUnion.mpr ⟨k₀, (q s₀).1.2.1⟩))
    have hr_lt : (1 : ℝ) / ((n₀ : ℝ) + 1) < r :=
      (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp (hlow.trans_lt hupp)
    dsimp only [r] at hr_lt
    rw [one_div_lt_one_div (by positivity) (by positivity)] at hr_lt
    linarith
  let State := {st : (X × Set Y) × (X × Set Y) // st.1.1 ∈ O₀ ∧ st.2.1 ∈ O₀}
  have hstep : ∀ (m : ℕ) (prev : ∀ j < m, State),
      ∃ st : State,
        st.1.1.2 ∈ 𝒲 ∧ f st.1.1.1 ∈ st.1.1.2 ∧ st.1.2.2 ∈ 𝒲 ∧ f st.1.2.1 ∈ st.1.2.2 ∧
        st.1.1.2 ≠ st.1.2.2 ∧
        (∀ j (hj : j < m),
          st.1.1.2 ≠ (prev j hj).1.1.2 ∧ st.1.1.2 ≠ (prev j hj).1.2.2 ∧
          st.1.2.2 ≠ (prev j hj).1.1.2 ∧ st.1.2.2 ≠ (prev j hj).1.2.2) ∧
        (∀ hlt : (Nat.unpair m).1 < m,
          let base := if Even (Nat.unpair m).1
            then (prev ((Nat.unpair m).1 / 2) ((Nat.div_le_self _ 2).trans_lt hlt)).1.1.1
            else (prev ((Nat.unpair m).1 / 2) ((Nat.div_le_self _ 2).trans_lt hlt)).1.2.1
          st.1.1.1 ∈ Metric.ball base (1 / (((Nat.unpair m).2 : ℝ) + 1)) ∧
          st.1.2.1 ∈ Metric.ball base (1 / (((Nat.unpair m).2 : ℝ) + 1))) := by
    intro m prev
    let r_idx := (Nat.unpair m).1
    let k_idx := (Nat.unpair m).2
    let base : X := if hlt : r_idx < m then
        if Even r_idx
        then (prev (r_idx / 2) ((Nat.div_le_self r_idx 2).trans_lt hlt)).1.1.1
        else (prev (r_idx / 2) ((Nat.div_le_self r_idx 2).trans_lt hlt)).1.2.1
      else x₀
    have hbase_O₀ : base ∈ O₀ := by
      dsimp only [base]
      split_ifs with hlt hev
      · exact (prev (r_idx / 2) ((Nat.div_le_self r_idx 2).trans_lt hlt)).2.1
      · exact (prev (r_idx / 2) ((Nat.div_le_self r_idx 2).trans_lt hlt)).2.2
      · exact ⟨hx₀G₀, hx₀H⟩
    have hrad : (0 : ℝ) < 1 / ((k_idx : ℝ) + 1) := by positivity
    let G : Set X := Metric.ball base (1 / ((k_idx : ℝ) + 1))
    have hunc := hHits_unc G Metric.isOpen_ball ⟨base, Metric.mem_ball_self hrad, hbase_O₀⟩
    let Used : Set (Set Y) :=
      ⋃ j : {j : ℕ // j < m}, ({(prev j.1 j.2).1.1.2, (prev j.1 j.2).1.2.2} : Set (Set Y))
    have hUsed_cnt : Used.Countable :=
      Set.countable_iUnion fun j ↦ (Set.finite_singleton _ |>.insert _).countable
    have hRem_unc : ¬ ({V ∈ 𝒲 | (G ∩ O₀ ∩ f ⁻¹' V).Nonempty} \ Used).Countable :=
      fun hcnt ↦ hunc ((hcnt.union hUsed_cnt).mono fun V hV ↦
        if hVu : V ∈ Used then Or.inr hVu else Or.inl ⟨hV, hVu⟩)
    have hRem_nontriv : ({V ∈ 𝒲 | (G ∩ O₀ ∩ f ⁻¹' V).Nonempty} \ Used).Nontrivial := by
      by_contra hnot
      rw [Set.not_nontrivial_iff] at hnot
      exact hRem_unc hnot.countable
    obtain ⟨V₁, ⟨⟨hV₁𝒲, x₁, ⟨hx₁G, hx₁O₀⟩, hfx₁V₁⟩, hV₁used⟩,
            V₂, ⟨⟨hV₂𝒲, x₂, ⟨hx₂G, hx₂O₀⟩, hfx₂V₂⟩, hV₂used⟩, hV₁₂⟩ := hRem_nontriv
    have hnotUsed : ∀ {V : Set Y}, V ∉ Used → ∀ j (hj : j < m),
        V ≠ (prev j hj).1.1.2 ∧ V ≠ (prev j hj).1.2.2 := fun {V} hVu j hj ↦
      ⟨fun h1 ↦ hVu (mem_iUnion.mpr ⟨⟨j, hj⟩, h1 ▸ mem_insert _ _⟩),
       fun h2 ↦ hVu (mem_iUnion.mpr ⟨⟨j, hj⟩, h2 ▸ mem_insert_of_mem _ (mem_singleton _)⟩)⟩
    refine ⟨⟨((x₁, V₁), (x₂, V₂)), hx₁O₀, hx₂O₀⟩,
      hV₁𝒲, hfx₁V₁, hV₂𝒲, hfx₂V₂, hV₁₂, fun j hj ↦ ?_, fun hlt ↦ ?_⟩
    · exact ⟨(hnotUsed hV₁used j hj).1, (hnotUsed hV₁used j hj).2,
             (hnotUsed hV₂used j hj).1, (hnotUsed hV₂used j hj).2⟩
    · have hbase_eq : (if Even (Nat.unpair m).1
          then (prev ((Nat.unpair m).1 / 2) ((Nat.div_le_self _ 2).trans_lt hlt)).1.1.1
          else (prev ((Nat.unpair m).1 / 2) ((Nat.div_le_self _ 2).trans_lt hlt)).1.2.1) =
          base := by
        dsimp only [base]
        split_ifs <;> rfl
      rw [hbase_eq]
      exact ⟨hx₁G, hx₂G⟩
  let seq : ℕ → State := Nat.strongRec fun m prev ↦ (hstep m prev).choose
  have hseq_spec (m : ℕ) := (hstep m (fun j _ ↦ seq j)).choose_spec
  have hseq_eq (m : ℕ) : seq m = (hstep m (fun j _ ↦ seq j)).choose := Nat.strongRec_eq _ m
  let x1 : ℕ → X := fun m ↦ (seq m).1.1.1
  let V1 : ℕ → Set Y := fun m ↦ (seq m).1.1.2
  let x2 : ℕ → X := fun m ↦ (seq m).1.2.1
  let V2 : ℕ → Set Y := fun m ↦ (seq m).1.2.2
  have hx1_O₀ (m : ℕ) : x1 m ∈ O₀ := (seq m).2.1
  have hx2_O₀ (m : ℕ) : x2 m ∈ O₀ := (seq m).2.2
  have hV1_𝒲 (m : ℕ) : V1 m ∈ 𝒲 := by have h := (hseq_spec m).1; rwa [← hseq_eq m] at h
  have hfx1 (m : ℕ) : f (x1 m) ∈ V1 m := by have h := (hseq_spec m).2.1; rwa [← hseq_eq m] at h
  have hV2_𝒲 (m : ℕ) : V2 m ∈ 𝒲 := by have h := (hseq_spec m).2.2.1; rwa [← hseq_eq m] at h
  have hfx2 (m : ℕ) : f (x2 m) ∈ V2 m := by have h := (hseq_spec m).2.2.2.1; rwa [← hseq_eq m] at h
  have hV1_ne_V2 (j m : ℕ) : V1 j ≠ V2 m := by
    rcases lt_trichotomy j m with hjm | rfl | hmj
    · have h := (hseq_spec m).2.2.2.2.2.1 j hjm; rw [← hseq_eq m] at h; exact h.2.2.1.symm
    · have h := (hseq_spec j).2.2.2.2.1; rwa [← hseq_eq j] at h
    · have h := (hseq_spec j).2.2.2.2.2.1 m hmj; rw [← hseq_eq j] at h; exact h.2.1
  let Q : Set X := range x1 ∪ range x2
  have hQ_O₀ : Q ⊆ O₀ := union_subset (range_subset_iff.mpr hx1_O₀) (range_subset_iff.mpr hx2_O₀)
  let F : Set X := closure Q
  have hFc : IsClosed F := isClosed_closure
  have hF_H : F ⊆ H := closure_minimal (hQ_O₀.trans inter_subset_right) hHc
  let U_F : Set F := (Subtype.val : F → X) ⁻¹' G₀
  have hU_F_open : IsOpen U_F := hG₀o.preimage continuous_subtype_val
  have _ : BaireSpace F := hX.baireSpace_of_isClosed F hFc
  have _ : BaireSpace U_F := hU_F_open.baireSpace
  have hx1_0_F : x1 0 ∈ F := subset_closure (Or.inl (mem_range_self 0))
  have _ : Nonempty U_F := ⟨⟨⟨x1 0, hx1_0_F⟩, (hx1_O₀ 0).1⟩⟩
  let 𝒲₁ : Set (Set Y) := range V1
  let 𝒲₂ : Set (Set Y) := 𝒲 \ 𝒲₁
  have hV2_𝒲₂ (m : ℕ) : V2 m ∈ 𝒲₂ := ⟨hV2_𝒲 m, fun ⟨j, hj⟩ ↦ hV1_ne_V2 j m hj⟩
  let Y₁ : Set Y := ⋃₀ 𝒲₁
  let Y₂ : Set Y := ⋃₀ 𝒲₂
  have hY₁o : IsOpen Y₁ := isOpen_sUnion fun V ⟨m, hm⟩ ↦
    hm ▸ h𝒱o (V1 m) (mem_iUnion.mpr ⟨k₀, hV1_𝒲 m⟩)
  have hY₂o : IsOpen Y₂ := isOpen_sUnion fun V hV ↦ h𝒱o V (mem_iUnion.mpr ⟨k₀, hV.1⟩)
  have hY_disj : Disjoint Y₁ Y₂ := by
    rw [Set.disjoint_left]
    rintro y ⟨V, ⟨m, rfl⟩, hyV⟩ ⟨V', ⟨hV'𝒲, hV'not⟩, hyV'⟩
    exact hV'not ⟨m, (hℬdisc k₀).pairwiseDisjoint.elim (hV1_𝒲 m) hV'𝒲
      (Set.not_disjoint_iff.mpr ⟨y, hyV, hyV'⟩)⟩
  let g : U_F → Y := fun u ↦ f u.1.1
  have hg_b1 : Descriptive.IsBaireOne g :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
  let S₁ : Set U_F := g ⁻¹' Y₁
  let S₂ : Set U_F := g ⁻¹' Y₂
  have hS_cov : S₁ ∪ S₂ = Set.univ := by
    ext ⟨⟨x, hxF⟩, hxG₀⟩
    simp only [S₁, S₂, g, mem_union, mem_preimage, mem_univ, iff_true]
    obtain ⟨V, hV𝒲, hfxV⟩ := mem_sUnion.mp (hO₀_sub ⟨hxG₀, hF_H hxF⟩)
    exact if hV1 : V ∈ 𝒲₁ then Or.inl (mem_sUnion.mpr ⟨V, hV1, hfxV⟩)
      else Or.inr (mem_sUnion.mpr ⟨V, ⟨hV𝒲, hV1⟩, hfxV⟩)
  have hS_disj : Disjoint S₁ S₂ := hY_disj.preimage g
  have hS_dense : Dense S₁ ∧ Dense S₂ := by
    suffices h : ∀ W : Set X, IsOpen W → (W ∩ G₀ ∩ F).Nonempty →
        ∃ m : ℕ, x1 m ∈ W ∩ G₀ ∩ F ∧ x2 m ∈ W ∩ G₀ ∩ F by
      rw [dense_iff_inter_open, dense_iff_inter_open]
      refine ⟨fun W_U hWo hWne ↦ ?_, fun W_U hWo hWne ↦ ?_⟩
      · obtain ⟨W', hW'o, hW'eq⟩ := isOpen_induced_iff.mp hWo
        obtain ⟨W, hWoX, hWeq⟩ := isOpen_induced_iff.mp hW'o
        obtain ⟨u, huW⟩ := hWne
        have huW' : u.1 ∈ W' := (Set.ext_iff.mp hW'eq u).mpr huW
        have huWX : u.1.1 ∈ W := (Set.ext_iff.mp hWeq u.1).mpr huW'
        obtain ⟨m, hx1m, _⟩ := h W hWoX ⟨u.1.1, ⟨huWX, u.2⟩, u.1.2⟩
        have hx1W' : (⟨x1 m, hx1m.2⟩ : F) ∈ W' :=
          (Set.ext_iff.mp hWeq ⟨x1 m, hx1m.2⟩).mp hx1m.1.1
        have hx1W_U : (⟨⟨x1 m, hx1m.2⟩, hx1m.1.2⟩ : U_F) ∈ W_U :=
          (Set.ext_iff.mp hW'eq ⟨⟨x1 m, hx1m.2⟩, hx1m.1.2⟩).mp hx1W'
        exact ⟨⟨⟨x1 m, hx1m.2⟩, hx1m.1.2⟩, hx1W_U,
          mem_sUnion.mpr ⟨V1 m, mem_range_self m, hfx1 m⟩⟩
      · obtain ⟨W', hW'o, hW'eq⟩ := isOpen_induced_iff.mp hWo
        obtain ⟨W, hWoX, hWeq⟩ := isOpen_induced_iff.mp hW'o
        obtain ⟨u, huW⟩ := hWne
        have huW' : u.1 ∈ W' := (Set.ext_iff.mp hW'eq u).mpr huW
        have huWX : u.1.1 ∈ W := (Set.ext_iff.mp hWeq u.1).mpr huW'
        obtain ⟨m, _, hx2m⟩ := h W hWoX ⟨u.1.1, ⟨huWX, u.2⟩, u.1.2⟩
        have hx2W' : (⟨x2 m, hx2m.2⟩ : F) ∈ W' :=
          (Set.ext_iff.mp hWeq ⟨x2 m, hx2m.2⟩).mp hx2m.1.1
        have hx2W_U : (⟨⟨x2 m, hx2m.2⟩, hx2m.1.2⟩ : U_F) ∈ W_U :=
          (Set.ext_iff.mp hW'eq ⟨⟨x2 m, hx2m.2⟩, hx2m.1.2⟩).mp hx2W'
        exact ⟨⟨⟨x2 m, hx2m.2⟩, hx2m.1.2⟩, hx2W_U,
          mem_sUnion.mpr ⟨V2 m, hV2_𝒲₂ m, hfx2 m⟩⟩
    rintro W hWo ⟨x, ⟨hxW, hxG₀⟩, hxF⟩
    obtain ⟨q, ⟨hqW, hqG₀⟩, hqQ⟩ :=
      mem_closure_iff.mp hxF (W ∩ G₀) (hWo.inter hG₀o) ⟨hxW, hxG₀⟩
    have hpair_step : ∀ (r_idx : ℕ) (base_q : X), base_q ∈ W ∩ G₀ →
        (∀ m (hlt : r_idx < m), (Nat.unpair m).1 = r_idx →
          (if Even r_idx
            then (seq (r_idx / 2)).1.1.1
            else (seq (r_idx / 2)).1.2.1) = base_q) →
        ∃ m : ℕ, x1 m ∈ W ∩ G₀ ∩ F ∧ x2 m ∈ W ∩ G₀ ∩ F := by
      intro r_idx base_q hbase_WG₀ hbase_eq
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hWo.inter hG₀o) base_q hbase_WG₀
      obtain ⟨k_idx, hk_idx⟩ := exists_nat_one_div_lt hδ
      let m := Nat.pair r_idx (k_idx + r_idx + 1)
      have hm_unpair : Nat.unpair m = (r_idx, k_idx + r_idx + 1) := Nat.unpair_pair _ _
      have hr_lt_m : (Nat.unpair m).1 < m := by
        rw [hm_unpair]
        exact (by omega : r_idx < k_idx + r_idx + 1).trans_le
          (Nat.right_le_pair r_idx (k_idx + r_idx + 1))
      have hspec := (hseq_spec m).2.2.2.2.2.2 hr_lt_m
      rw [← hseq_eq m] at hspec
      have hsub_ball : Metric.ball base_q (1 / (((Nat.unpair m).2 : ℝ) + 1)) ⊆ W ∩ G₀ := by
        intro z hz
        apply hball
        rw [Metric.mem_ball] at hz ⊢
        have hle : (1 : ℝ) / (((Nat.unpair m).2 : ℝ) + 1) ≤ 1 / ((k_idx : ℝ) + 1) := by
          rw [hm_unpair]; gcongr; exact_mod_cast (by omega : k_idx ≤ k_idx + r_idx + 1)
        exact (hz.trans_le hle).trans hk_idx
      have hif_eq : (if Even (Nat.unpair m).1
          then (seq ((Nat.unpair m).1 / 2)).1.1.1
          else (seq ((Nat.unpair m).1 / 2)).1.2.1) = base_q := by
        rw [hm_unpair]
        have hm1 : (Nat.unpair m).1 = r_idx := congrArg Prod.fst hm_unpair
        exact hbase_eq m (hm1 ▸ hr_lt_m) hm1
      rw [hif_eq] at hspec
      exact ⟨m, ⟨hsub_ball hspec.1, subset_closure (Or.inl (mem_range_self m))⟩,
        ⟨hsub_ball hspec.2, subset_closure (Or.inr (mem_range_self m))⟩⟩
    rcases hqQ with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine hpair_step (2 * i) (x1 i) (hi ▸ ⟨hqW, hqG₀⟩) fun m _ _ ↦ ?_
      simp [x1, Nat.mul_div_right i (by omega : 0 < 2)]
    · refine hpair_step (2 * i + 1) (x2 i) (hi ▸ ⟨hqW, hqG₀⟩) fun m _ _ ↦ ?_
      have hodd : ¬ Even (2 * i + 1) := Nat.not_even_bit1 i
      have hdiv : (2 * i + 1) / 2 = i := by omega
      simp [x2, hodd, hdiv]
  obtain ⟨C₁, hC₁c, hC₁eq⟩ := Descriptive.isBaireOne_iff_exists_isClosed_iUnion.mp hg_b1 Y₁ hY₁o
  obtain ⟨C₂, hC₂c, hC₂eq⟩ := Descriptive.isBaireOne_iff_exists_isClosed_iUnion.mp hg_b1 Y₂ hY₂o
  let D : ℕ → Set U_F := fun n ↦ if Even n then C₁ (n / 2) else C₂ (n / 2)
  have hDc (n : ℕ) : IsClosed (D n) := by dsimp only [D]; split_ifs <;> [exact hC₁c _; exact hC₂c _]
  have hDnd (n : ℕ) : IsNowhereDense (D n) := by
    rw [IsNowhereDense, (hDc n).closure_eq, interior_eq_empty_iff_dense_compl]
    dsimp only [D]
    split_ifs
    · refine hS_dense.2.mono fun u hu2 hu1 ↦ ?_
      have hu1' : u ∈ ⋃ k, C₁ k := mem_iUnion.mpr ⟨n / 2, hu1⟩
      rw [← hC₁eq] at hu1'; exact Set.disjoint_left.mp hS_disj hu1' hu2
    · refine hS_dense.1.mono fun u hu1 hu2 ↦ ?_
      have hu2' : u ∈ ⋃ k, C₂ k := mem_iUnion.mpr ⟨n / 2, hu2⟩
      rw [← hC₂eq] at hu2'; exact Set.disjoint_left.mp hS_disj hu1 hu2'
  have hDcov : (⋃ n : ℕ, D n) = Set.univ := by
    ext u; simp only [mem_iUnion, mem_univ, iff_true]
    rcases (hS_cov.symm ▸ mem_univ u : u ∈ S₁ ∪ S₂) with hu1 | hu2
    · obtain ⟨k, hk⟩ := mem_iUnion.mp ((Set.ext_iff.mp hC₁eq u).mp hu1)
      have hev : Even (2 * k) := even_two_mul k
      exact ⟨2 * k, by
        simp only [D, hev, ↓reduceIte, Nat.mul_div_right k (by omega : 0 < 2)]
        exact hk⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.mp ((Set.ext_iff.mp hC₂eq u).mp hu2)
      have hodd : ¬ Even (2 * k + 1) := Nat.not_even_bit1 k
      have hdiv : (2 * k + 1) / 2 = k := by omega
      exact ⟨2 * k + 1, by simp only [D, hodd, ↓reduceIte, hdiv]; exact hk⟩
  have hint := interior_iUnion_eq_empty_of_isClosed_nat hDc hDnd
  rw [hDcov, interior_univ] at hint
  exact (hint ▸ mem_univ ‹Nonempty U_F›.some : ‹Nonempty U_F›.some ∈ (∅ : Set U_F)).elim

/-- `(Borel 1) → (PCP)` (Koumoullis) on hereditarily Baire metric spaces into arbitrary metric
spaces. -/
theorem hasPCP_of_isBaireOne (hX : TopologicalSpace.IsHereditarilyBaireSpace X) {f : X → Y}
    (hf : Descriptive.IsBaireOne f) : HasPCP f := fun F hFc hFne ↦
  have _ : Nonempty F := hFne.coe_sort
  have _ : TopologicalSpace.IsHereditarilyBaireSpace X := hX
  exists_continuousAt_of_isBaireOne hFc.isHereditarilyBaireSpace (hf.domRestrict F)

/-- `(Borel 1) → (Frag)` on hereditarily Baire metric spaces. -/
theorem isFragmentable_of_isBaireOne (hX : TopologicalSpace.IsHereditarilyBaireSpace X)
    {f : X → Y} (hf : Descriptive.IsBaireOne f) : IsFragmentable f :=
  (hasPCP_of_isBaireOne hX hf).isFragmentable

/-- `(Borel 1) → (WS)` on hereditarily Baire metric spaces. -/
theorem isWeaklySeparated_of_isBaireOne (hX : TopologicalSpace.IsHereditarilyBaireSpace X)
    {f : X → Y} (hf : Descriptive.IsBaireOne f) : IsWeaklySeparated f :=
  (isFragmentable_of_isBaireOne hX hf).isWeaklySeparated

/-- `(Borel 1) → (LTZ)` on hereditarily Baire metric spaces. -/
theorem hasLTZ_of_isBaireOne (hX : TopologicalSpace.IsHereditarilyBaireSpace X) {f : X → Y}
    (hf : Descriptive.IsBaireOne f) : HasLTZ f :=
  isWeaklySeparated_iff_hasLTZ.mp (isWeaklySeparated_of_isBaireOne hX hf)

/-- `(Borel 1) → (GLP)` on hereditarily Baire metric spaces. -/
theorem hasGLP_of_isBaireOne (hX : TopologicalSpace.IsHereditarilyBaireSpace X) {f : X → Y}
    (hf : Descriptive.IsBaireOne f) : HasGLP f :=
  (hasLTZ_of_isBaireOne hX hf).hasGLP

/-- `(WS) → (Frag)` on hereditarily Baire metric spaces. -/
theorem IsWeaklySeparated.isFragmentable (hX : TopologicalSpace.IsHereditarilyBaireSpace X)
    {f : X → Y} (hf : IsWeaklySeparated f) : IsFragmentable f :=
  isFragmentable_of_isBaireOne hX hf.hasGLP.isBaireOne

/-- `(LTZ) → (PCP)` on hereditarily Baire metric spaces. -/
theorem HasLTZ.hasPCP (hX : TopologicalSpace.IsHereditarilyBaireSpace X) {f : X → Y}
    (hf : HasLTZ f) : HasPCP f :=
  hasPCP_of_isBaireOne hX hf.hasGLP.isBaireOne

/-- `(GLP) → (LP)` on separable metric spaces: in a separable metric space, every $\sigma$-discrete
family has countably many nonempty members. -/
theorem HasGLP.hasLP [SeparableSpace X] {f : X → Y} (hf : HasGLP f) : HasLP f := by
  classical
  intro ε hε
  obtain ⟨𝒜, h𝒜sd, h𝒜c, h𝒜cov, h𝒜diam⟩ := hf ε hε
  obtain ⟨B, rfl, hBdisc⟩ := isSigmaDiscreteSetFamily_iff.mp h𝒜sd
  let ℬ₀ := countableBasis X
  have hℬ₀basis : IsTopologicalBasis ℬ₀ := isBasis_countableBasis X
  have _ : Countable ℬ₀ := (countable_countableBasis X).to_subtype
  have hdisc_cnt (n : ℕ) : ({A ∈ B n | A.Nonempty}).Countable := by
    have hn_disc := hBdisc n
    rw [isDiscreteSetFamily_iff] at hn_disc
    have hpick : ∀ A : {A ∈ B n | A.Nonempty}, ∃ U : ℬ₀, (U.1 ∩ A.1).Nonempty ∧
        ∀ A' ∈ B n, (U.1 ∩ A').Nonempty → A' = A.1 := by
      rintro ⟨A, hAB, x, hxA⟩
      obtain ⟨V, hVo, hxV, hsub⟩ := hn_disc x
      obtain ⟨U, hUℬ₀, hxU, hUV⟩ := hℬ₀basis.exists_subset_of_mem_open hxV hVo
      exact ⟨⟨U, hUℬ₀⟩, ⟨x, hxU, hxA⟩, fun A' hA'B ⟨y, hyU, hyA'⟩ ↦
        hsub ⟨hA'B, y, hUV hyU, hyA'⟩ ⟨hAB, x, hxV, hxA⟩⟩
    choose φ hφ using hpick
    have hinj : Function.Injective φ := fun A₁ A₂ heq ↦ Subtype.ext
      ((hφ A₁).2 A₂.1 A₂.2.1 ((Subtype.ext_iff.mp heq) ▸ (hφ A₂).1)).symm
    exact Set.countable_coe_iff.mp hinj.countable
  let 𝒜ne : Set (Set X) := {A ∈ ⋃ n : ℕ, B n | A.Nonempty}
  have h𝒜ne_cnt : 𝒜ne.Countable := by
    have heq : 𝒜ne = ⋃ n : ℕ, {A ∈ B n | A.Nonempty} := by ext A; simp [𝒜ne]
    exact heq ▸ Set.countable_iUnion hdisc_cnt
  rcases 𝒜ne.eq_empty_or_nonempty with hemp | hne
  · refine ⟨fun _ ↦ ∅, fun _ ↦ isClosed_empty, ?_, fun _ ↦ by simp⟩
    ext x
    simp only [mem_iUnion, mem_empty_iff_false, exists_const, mem_univ, false_iff]
    intro _
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp (h𝒜cov.symm ▸ mem_univ x : x ∈ ⋃₀ ⋃ n, B n)
    exact (hemp ▸ (⟨hA, x, hxA⟩ : A ∈ 𝒜ne) : A ∈ (∅ : Set (Set X)))
  · have _ : Countable 𝒜ne := h𝒜ne_cnt.to_subtype
    have _ : Nonempty 𝒜ne := hne.coe_sort
    obtain ⟨e, he_surj⟩ := exists_surjective_nat 𝒜ne
    refine ⟨fun n ↦ (e n).1, fun n ↦ h𝒜c (e n).1 (e n).2.1, ?_,
      fun n ↦ h𝒜diam (e n).1 (e n).2.1⟩
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp (h𝒜cov ▸ mem_univ x)
    obtain ⟨n, hn⟩ := he_surj ⟨A, hA, x, hxA⟩
    exact ⟨n, hn ▸ hxA⟩

/-- `(LTZ) → (LP)` on separable metric spaces. -/
theorem HasLTZ.hasLP [SeparableSpace X] {f : X → Y} (hf : HasLTZ f) : HasLP f :=
  hf.hasGLP.hasLP

/-- Metric-domain implications between `(WS)`, `(LTZ)`, `(GLP)`, `(Frag)`, `(Borel 1)`, `(PCP)`,
and `(LP)`. -/
theorem theorem_2_3 (f : X → Y) :
    (IsWeaklySeparated f ↔ HasLTZ f) ∧ (HasLTZ f → HasGLP f) ∧ (IsWeaklySeparated f → HasGLP f) ∧
    (IsFragmentable f → Descriptive.IsBaireOne f) ∧
    (TopologicalSpace.IsHereditarilyBaireSpace X → Descriptive.IsBaireOne f → HasPCP f) ∧
    (TopologicalSpace.IsHereditarilyBaireSpace X → IsWeaklySeparated f → IsFragmentable f) ∧
    (TopologicalSpace.IsHereditarilyBaireSpace X → HasLTZ f → HasPCP f) ∧
    (SeparableSpace X → HasGLP f → HasLP f) :=
  ⟨isWeaklySeparated_iff_hasLTZ, HasLTZ.hasGLP, IsWeaklySeparated.hasGLP,
   IsFragmentable.isBaireOne, fun hX hf ↦ hasPCP_of_isBaireOne hX hf,
   fun hX hf ↦ hf.isFragmentable hX,
   fun hX hf ↦ hf.hasPCP hX, fun _ hf ↦ hf.hasLP⟩

/-- On a hereditarily Baire metric space `X` into any metric space `Y`, the six properties
`(GLP)`, `(WS)`, `(LTZ)`, `(PCP)`, `(Borel 1)`, and `(Frag)` are pairwise equivalent. -/
theorem corollary_2_4_tfae (hX : TopologicalSpace.IsHereditarilyBaireSpace X) (f : X → Y) :
    List.TFAE [HasGLP f, IsWeaklySeparated f, HasLTZ f, HasPCP f,
      Descriptive.IsBaireOne f, IsFragmentable f] := by
  tfae_have 1 → 2 := HasGLP.isWeaklySeparated
  tfae_have 2 → 3 := isWeaklySeparated_iff_hasLTZ.mp
  tfae_have 3 → 4 := fun h ↦ h.hasPCP hX
  tfae_have 4 → 5 := fun h ↦ h.isFragmentable.isBaireOne
  tfae_have 5 → 6 := fun h ↦ isFragmentable_of_isBaireOne hX h
  tfae_have 6 → 1 := fun h ↦ h.isWeaklySeparated.hasGLP
  tfae_finish

/-- When `X` is a hereditarily Baire metric space and either `X` or `Y` is separable, `(LP)` is
also equivalent to the six properties of `corollary_2_4_tfae`. -/
theorem corollary_2_4_separable_tfae (hX : TopologicalSpace.IsHereditarilyBaireSpace X)
    (hsep : SeparableSpace X ∨ SeparableSpace Y) (f : X → Y) :
    List.TFAE [HasLP f, HasGLP f, IsWeaklySeparated f, HasLTZ f, HasPCP f,
      Descriptive.IsBaireOne f, IsFragmentable f] := by
  tfae_have 1 → 2 := HasLP.hasGLP
  tfae_have 2 → 3 := HasGLP.isWeaklySeparated
  tfae_have 3 → 4 := isWeaklySeparated_iff_hasLTZ.mp
  tfae_have 4 → 5 := fun h ↦ h.hasPCP hX
  tfae_have 5 → 6 := fun h ↦ h.isFragmentable.isBaireOne
  tfae_have 6 → 7 := fun h ↦ isFragmentable_of_isBaireOne hX h
  tfae_have 7 → 2 := fun h ↦ h.isWeaklySeparated.hasGLP
  tfae_have 2 → 1 := fun hglp ↦
    hsep.elim (fun _ ↦ hglp.hasLP) (fun _ ↦ hasLP_of_isBaireOne hglp.isBaireOne)
  tfae_finish

/-- Non-degenerate witness on `ℝ → ℝ`: the indicator of `{0}` is discontinuous (hence
non-constant) yet satisfies all properties in the single-map hierarchy (`HasLP`, `HasGLP`,
`IsWeaklySeparated`, `HasLTZ`, `HasPCP`, `Descriptive.IsBaireOne`, `IsFragmentable`, `IsCliquish`,
and `HasPWD`). -/
theorem singleMap_hierarchy_witness :
    ∃ f : ℝ → ℝ, ¬ Continuous f ∧
      HasLP f ∧ HasGLP f ∧ IsWeaklySeparated f ∧ HasLTZ f ∧ HasPCP f ∧
      Descriptive.IsBaireOne f ∧ IsFragmentable f ∧ IsCliquish f ∧ HasPWD f := by
  let f : ℝ → ℝ := Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ))
  have hf_b1 : Descriptive.IsBaireOne f := by
    refine Descriptive.isBaireOne_iff.mpr fun V _ ↦ ?_
    by_cases h1 : (1 : ℝ) ∈ V <;> by_cases h0 : (0 : ℝ) ∈ V
    · have hpre : f ⁻¹' V = Set.univ := by
        ext x
        simp only [f, mem_preimage, Set.indicator, mem_singleton_iff, mem_univ, iff_true]
        split_ifs <;> assumption
      rw [hpre]
      exact (PaperLib.Descriptive.isBoldfacePi0_one_iff.mpr isClosed_univ).isBoldfaceSigma0_succ
    · have hpre : f ⁻¹' V = {0} := by
        ext x
        simp only [f, mem_preimage, Set.indicator, mem_singleton_iff]
        split_ifs with hx
        · simp [hx, h1]
        · simp [hx, h0]
      rw [hpre]
      exact (PaperLib.Descriptive.isBoldfacePi0_one_iff.mpr
        isClosed_singleton).isBoldfaceSigma0_succ
    · have hpre : f ⁻¹' V = ({0} : Set ℝ)ᶜ := by
        ext x
        simp only [f, mem_preimage, Set.indicator, mem_singleton_iff, mem_compl_iff]
        split_ifs with hx
        · simp [hx, h1]
        · simp [hx, h0]
      rw [hpre]
      exact isClosed_singleton.isOpen_compl.isBoldfaceSigma0_two
    · have hpre : f ⁻¹' V = ∅ := by
        ext x
        simp only [f, mem_preimage, Set.indicator, mem_singleton_iff, mem_empty_iff_false,
          iff_false]
        split_ifs <;> assumption
      rw [hpre]
      exact (PaperLib.Descriptive.isBoldfacePi0_one_iff.mpr isClosed_empty).isBoldfaceSigma0_succ
  have hf_not_cont : ¬ Continuous f := by
    intro hcont
    have ho : IsOpen (f ⁻¹' Set.Ioi ((1 : ℝ) / 2)) := isOpen_Ioi.preimage hcont
    have hpre : f ⁻¹' Set.Ioi ((1 : ℝ) / 2) = {0} := by
      ext x
      simp only [f, mem_preimage, Set.mem_Ioi, Set.indicator, mem_singleton_iff]
      split_ifs with hx
      · simp only [hx]; norm_num
      · simp only [hx, iff_false, not_lt]; norm_num
    rw [hpre] at ho
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho 0 (mem_singleton 0)
    have hmem : δ / 2 ∈ ({0} : Set ℝ) :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
    linarith [mem_singleton_iff.mp hmem]
  have hHB : TopologicalSpace.IsHereditarilyBaireSpace ℝ := inferInstance
  have htfae := corollary_2_4_separable_tfae hHB (Or.inl inferInstance) f
  have hlp : HasLP f := (htfae.out 1 6).mpr hf_b1
  have hglp : HasGLP f := hlp.hasGLP
  have hws : IsWeaklySeparated f := hglp.isWeaklySeparated
  have hltz : HasLTZ f := isWeaklySeparated_iff_hasLTZ.mp hws
  have hpcp : HasPCP f := hltz.hasPCP hHB
  have hfrag : IsFragmentable f := hpcp.isFragmentable
  have hcliq : IsCliquish f := hfrag.isCliquish
  exact ⟨f, hf_not_cont, hlp, hglp, hws, hltz, hpcp, hf_b1, hfrag, hcliq, hcliq.hasPWD⟩

end Theorem23

end Papers.arxiv_2512_15912

