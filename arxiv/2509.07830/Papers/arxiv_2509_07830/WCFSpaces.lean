module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Aliabad, A. Taherifar, "An extension
   of $F$-spaces and its applications", arXiv:2509.07830, https://arxiv.org/abs/2509.07830.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07830.TopBackground

import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Separation.PerfectlyNormal

/-!
# $WCF$-Spaces: Basic Properties, Counterexamples, and Invariance Theorems

This module formalizes the general topological theory of $WCF$-spaces from Section 3 of
A. R. Aliabad and A. Taherifar, *An extension of $F$-spaces and its applications*
(`arXiv:2509.07830`):

- **Remark 3.3**: $\mathcal{D}$-$Z^\circ(X)$-separation characterizations of $WED$-spaces and
  $WCF$-spaces (`isWEDSpace_iff_isFamilySeparated`, `isWCFSpace_iff_isFamilySeparated`) and
  basic $Z^\circ(X)$-separation of Tychonoff $WCF$-spaces (`IsWCFSpace.isBasicallySeparated`).
- **Proposition 3.4 (Counterexample + Sharp Repair)**: the cozero intersection identity
  (`interior_closure_inter_cozero`), an explicit counterexample on $\mathbb{R}$ showing that
  supports with disjoint interiors need not be $Z^\circ(\mathbb{R})$-separated
  (`exists_wcfs_supports_disjoint_interior_not_separated`), and the sharp characterization via
  interiors of supports (`isWCFSpace_iff_interior_closure_cozero_separated`).
- **Example 3.5**: every $WED$-space (`IsWEDSpace.isWCFSpace`), perfectly normal space
  (`isWEDSpace_of_perfectlyNormalSpace`), pseudometric/pseudometrizable space
  (`isWEDSpace_of_pseudoMetricSpace`, `isWEDSpace_of_pseudoMetrizable`), and $F$-space
  (`isWCFSpace_of_isFSpace`) is a $WCF$-space.
- **Proposition 3.6**: every cozero-complemented space is a $WCF$-space
  (`IsCozeroComplemented.isWCFSpace`), and every $WCF$ quasi-$F$-space is an $F'$-space
  (`IsWCFSpace.isFPrimeSpace_of_isQuasiFSpace`).
- **Theorem 3.13**: invariance of $WCF$-spaces under dense $z$-embeddings
  (`isWCFSpace_subtype_iff_of_dense_isZEmbedded`), dense $C^*$-embeddings
  (`isWCFSpace_subtype_iff_of_dense_isCStarEmbedded`), and heredity to cozero-sets
  (`isZEmbedded_of_mem_cozeroSets`, `IsWCFSpace.of_mem_cozeroSets`).
- **Corollary 3.14**: invariance of $WCF$-spaces between $X$, $\beta X$,
  intermediate subspaces $X \subseteq Y \subseteq \beta X$, and $\upsilon X$ for Tychonoff spaces
  (`isWCFSpace_iff_stoneCech`, `isWCFSpace_iff_intermediate_stoneCech`,
  `isWCFSpace_iff_hewittRealcompactification`).
- **Proposition 3.15**: heredity of $WED$-spaces to open subsets (`IsWEDSpace.of_isOpen`) and
  cozero-sets (`IsWEDSpace.of_mem_cozeroSets`).
- **Proposition 3.16**: $\mathcal{D}$-$Z^\circ(X)$-separation of elementary cylinder families in
  arbitrary products of $WED$-spaces (`isFamilySeparated_pi_open_zZeroSets`) and $WCF$-spaces
  (`isFamilySeparated_pi_cozero_zZeroSets`).

## Main declarations

- `isWEDSpace_iff_isFamilySeparated`, `isWCFSpace_iff_isFamilySeparated`,
  `isTopologicalBasis_cozeroSets`, `IsWCFSpace.isBasicallySeparated`
- `interior_closure_inter_cozero`, `exists_wcfs_supports_disjoint_interior_not_separated`,
  `isWCFSpace_iff_interior_closure_cozero_separated`
- `IsWEDSpace.isWCFSpace`, `isWEDSpace_of_pseudoMetricSpace`,
  `isWEDSpace_of_pseudoMetrizable`, `isWCFSpace_of_isFSpace`
- `IsCozeroComplemented.isWCFSpace`, `IsWCFSpace.isFPrimeSpace_of_isQuasiFSpace`
- `isWCFSpace_subtype_iff_of_dense_isZEmbedded`,
  `isWCFSpace_subtype_iff_of_dense_isCStarEmbedded`, `isZEmbedded_of_mem_cozeroSets`,
  `IsWCFSpace.of_mem_cozeroSets`
- `isWCFSpace_iff_stoneCech`, `isWCFSpace_iff_intermediate_stoneCech`,
  `isWCFSpace_iff_hewittRealcompactification`
- `IsWEDSpace.of_isOpen`, `IsWEDSpace.of_mem_cozeroSets`
- `isFamilySeparated_pi_open_zZeroSets`, `isFamilySeparated_pi_cozero_zZeroSets`

## Source correspondence

- `AN_EXTENSION_OF_F-SP.new.tex`: Remark 3.3, Proposition 3.4,
  Example 3.5, Proposition 3.6, Theorem 3.13, Corollary 3.14,
  Proposition 3.15, and Proposition 3.16.

## Formalization notes

- Proposition 3.4: `exists_wcfs_supports_disjoint_interior_not_separated` exhibits an explicit
  counterexample on $\mathbb{R}$ where two supports have disjoint interiors yet share a boundary
  point and are not $Z^\circ(\mathbb{R})$-separated;
  `isWCFSpace_iff_interior_closure_cozero_separated` proves the sharp characterization for
  interiors of supports.
-/

public section

namespace Papers.arxiv_2509_07830

open Filter Set Topology
open scoped BoundedContinuousFunction

/-! ### Private Topological Helpers -/

section PrivateHelpers

variable {X : Type*} [TopologicalSpace X]

private lemma min_one_abs_eq_zero_iff (r : ℝ) : min 1 |r| = 0 ↔ r = 0 := by
  refine ⟨fun h ↦ ?_, fun hr ↦ by simp [hr]⟩
  rcases min_eq_iff.mp h with ⟨h1, _⟩ | ⟨ha, _⟩
  · exact False.elim (one_ne_zero h1)
  · exact abs_eq_zero.mp ha

private lemma max_zero_min_ne_zero_iff {a b : ℝ} : max 0 (min a b) ≠ 0 ↔ 0 < a ∧ 0 < b := by
  refine ⟨fun hne ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
  · have hpos : 0 < min a b := by
      by_contra hle
      exact hne (max_eq_left (not_lt.mp hle))
    exact lt_min_iff.mp hpos
  · have hpos : 0 < min a b := lt_min ha hb
    rw [max_eq_right hpos.le]
    exact hpos.ne'

private lemma sq_add_sq_zeroSet (a b : C(X, ℝ)) :
    (a ^ 2 + b ^ 2).zeroSet = a.zeroSet ∩ b.zeroSet := by
  ext x
  simp only [ContinuousMap.mem_zeroSet_iff, Set.mem_inter_iff, ContinuousMap.add_apply,
    ContinuousMap.pow_apply]
  refine ⟨fun hsum ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; ring⟩
  exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (a x), sq_nonneg (b x)]),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (a x), sq_nonneg (b x)])⟩

private lemma isOpen_of_mem_cozeroSets {A : Set X} (hA : A ∈ TopologicalSpace.cozeroSets X) :
    IsOpen A := by
  obtain ⟨f, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
  exact (isClosed_singleton.preimage f.continuous).isOpen_compl

private lemma disjoint_interior_closure_iff_of_isOpen {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) :
    Disjoint (interior (closure U)) (interior (closure V)) ↔ Disjoint U V := by
  refine ⟨fun h ↦ h.mono (interior_maximal subset_closure hU)
    (interior_maximal subset_closure hV), fun h ↦ ?_⟩
  have h1 : Disjoint U (interior (closure V)) := (h.closure_right hU).mono_right interior_subset
  exact ((h1.symm.closure_right isOpen_interior).symm).mono_left interior_subset

private lemma preimage_val_mem_zeroSets {Y : Set X} {Z : Set X}
    (hZ : Z ∈ TopologicalSpace.zeroSets X) :
    ((↑) : Y → X) ⁻¹' Z ∈ TopologicalSpace.zeroSets Y := by
  obtain ⟨f, rfl⟩ := TopologicalSpace.mem_zeroSets_iff.mp hZ
  exact TopologicalSpace.mem_zeroSets_iff.mpr
    ⟨⟨fun y : Y ↦ f y.1, f.continuous.comp continuous_subtype_val⟩, rfl⟩

private lemma preimage_val_mem_cozeroSets {Y : Set X} {A : Set X}
    (hA : A ∈ TopologicalSpace.cozeroSets X) :
    ((↑) : Y → X) ⁻¹' A ∈ TopologicalSpace.cozeroSets Y := by
  rw [← TopologicalSpace.compl_mem_zeroSets_iff, ← Set.preimage_compl]
  exact preimage_val_mem_zeroSets (TopologicalSpace.compl_mem_zeroSets_iff.mpr hA)

private lemma preimage_val_interior_subset {Y : Set X} (S : Set X) :
    ((↑) : Y → X) ⁻¹' interior S ⊆ interior (((↑) : Y → X) ⁻¹' S) :=
  interior_maximal (Set.preimage_mono interior_subset)
    (isOpen_interior.preimage continuous_subtype_val)

private lemma disjoint_interior_preimage_of_isOpen {U : Set X} (hU : IsOpen U) {S₁ S₂ : Set X}
    (hdisj : Disjoint (interior S₁) (interior S₂)) :
    Disjoint (interior (((↑) : U → X) ⁻¹' S₁)) (interior (((↑) : U → X) ⁻¹' S₂)) := by
  have hsub (S : Set X) : Subtype.val '' interior (((↑) : U → X) ⁻¹' S) ⊆ interior S :=
    interior_maximal
      (by rintro _ ⟨y, hy, rfl⟩; exact (interior_subset hy : y ∈ ((↑) : U → X) ⁻¹' S))
      (hU.isOpenMap_subtype_val _ isOpen_interior)
  exact hdisj.mono (hsub S₁) (hsub S₂) |> fun h ↦ by
    rw [Set.disjoint_left] at h ⊢
    exact fun y hy1 hy2 ↦ h ⟨y, hy1, rfl⟩ ⟨y, hy2, rfl⟩

private lemma subset_of_dense_preimage_subset {Y : Set X} (hdense : Dense Y) {W F : Set X}
    (hW : IsOpen W) (hF : IsClosed F) (hsub : ((↑) : Y → X) ⁻¹' W ⊆ ((↑) : Y → X) ⁻¹' F) :
    W ⊆ F := by
  have hWY : W ∩ Y ⊆ F := fun x ⟨hxW, hxY⟩ ↦
    hsub (show (⟨x, hxY⟩ : Y) ∈ ((↑) : Y → X) ⁻¹' W from hxW)
  have hW_cl : W ⊆ closure (W ∩ Y) := fun x hxW ↦ mem_closure_iff.mpr fun G hGo hxG ↦ by
    obtain ⟨z, ⟨hzW, hzG⟩, hzY⟩ :=
      dense_iff_inter_open.mp hdense (W ∩ G) (hW.inter hGo) ⟨x, hxW, hxG⟩
    exact ⟨z, hzG, hzW, hzY⟩
  exact hW_cl.trans (hF.closure_subset_iff.mpr hWY)

private lemma disjoint_of_dense_preimage_disjoint {Y : Set X} (hdense : Dense Y) {W₁ W₂ : Set X}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hdisj : Disjoint (((↑) : Y → X) ⁻¹' W₁) (((↑) : Y → X) ⁻¹' W₂)) :
    Disjoint W₁ W₂ := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  obtain ⟨z, ⟨hz1, hz2⟩, hzY⟩ :=
    dense_iff_inter_open.mp hdense (W₁ ∩ W₂) (hW₁.inter hW₂) ⟨x, hx1, hx2⟩
  exact Set.disjoint_left.mp hdisj
    (show (⟨z, hzY⟩ : Y) ∈ ((↑) : Y → X) ⁻¹' W₁ from hz1)
    (show (⟨z, hzY⟩ : Y) ∈ ((↑) : Y → X) ⁻¹' W₂ from hz2)

private lemma continuous_extend_cozero_of_unitTrunc {u : C(X, ℝ)}
    (h : C((u.zeroSetᶜ : Set X), ℝ)) :
    ∃ f : C(X, ℝ),
      (∀ y : (u.zeroSetᶜ : Set X), f y.1 = min 1 |h y| * |u y.1|) ∧
      (∀ z ∉ (u.zeroSetᶜ : Set X), f z = 0) := by
  classical
  let D : Set X := u.zeroSetᶜ
  have hD_open : IsOpen D := (isClosed_singleton.preimage u.continuous).isOpen_compl
  let F : X → ℝ := fun z ↦ if hz : z ∈ D then min 1 |h ⟨z, hz⟩| * |u z| else 0
  have hF_in : ∀ y : D, F y.1 = min 1 |h y| * |u y.1| := fun y ↦ by
    dsimp only [F]; rw [dite_eq_left_of_eq_true (eq_true y.2)]
  have hF_out : ∀ z ∉ D, F z = 0 := fun z hz ↦ by
    dsimp only [F]; rw [dite_eq_right_of_eq_false (eq_false hz)]
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx : x ∈ D
    · have h_on : ContinuousOn F D := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hc : Continuous (fun y : D ↦ min 1 |h y| * |u y.1|) :=
          (continuous_const.min h.continuous.abs).mul (u.continuous.comp continuous_subtype_val).abs
        convert hc using 1; ext y; exact hF_in y
      exact h_on.continuousAt (hD_open.mem_nhds hx)
    · have hux0 : u x = 0 := not_not.mp hx
      rw [ContinuousAt, hF_out x hx, Metric.tendsto_nhds]
      intro ε hε
      have hu_nhds : ∀ᶠ z in 𝓝 x, |u z| < ε :=
        ((Metric.tendsto_nhds.mp (u.continuous.continuousAt (x := x))) ε hε).mono fun z hz ↦ by
          simpa [Real.dist_eq, hux0] using hz
      refine hu_nhds.mono fun z hz ↦ ?_
      rw [Real.dist_eq, sub_zero]
      by_cases hzd : z ∈ D
      · rw [hF_in ⟨z, hzd⟩, abs_mul, abs_of_nonneg (le_min zero_le_one (abs_nonneg _)), abs_abs]
        calc min 1 |h ⟨z, hzd⟩| * |u z| ≤ 1 * |u z| :=
              mul_le_mul_of_nonneg_right (min_le_left 1 _) (abs_nonneg _)
          _ = |u z| := one_mul _
          _ < ε := hz
      · rw [hF_out z hzd, abs_zero]; exact hε
  exact ⟨⟨F, hF_cont⟩, hF_in, hF_out⟩

private lemma homeomorph_isWCFSpace {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (hA : IsWCFSpace A) : IsWCFSpace B := by
  rw [isWCFSpace_iff]
  intro U V hU hV hdisj
  obtain ⟨f, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hU
  obtain ⟨g, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hV
  let f₀ : C(A, ℝ) := ⟨fun a ↦ f (e a), f.continuous.comp e.continuous⟩
  let g₀ : C(A, ℝ) := ⟨fun a ↦ g (e a), g.continuous.comp e.continuous⟩
  have hdisj₀ : Disjoint f₀.zeroSetᶜ g₀.zeroSetᶜ :=
    Set.disjoint_left.mpr fun a ha hb ↦ Set.disjoint_left.mp hdisj ha hb
  obtain ⟨U₀, hU₀, V₀, hV₀, hdisjUV₀, hf₀U₀, hg₀V₀⟩ := areSetSeparated_iff.mp <|
    hA.separated_cozero (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨f₀, rfl⟩)
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨g₀, rfl⟩) hdisj₀
  obtain ⟨φ₁, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hU₀)
  obtain ⟨φ₂, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hV₀)
  let ψ₁ : C(B, ℝ) := ⟨fun b ↦ φ₁ (e.symm b), φ₁.continuous.comp e.symm.continuous⟩
  let ψ₂ : C(B, ℝ) := ⟨fun b ↦ φ₂ (e.symm b), φ₂.continuous.comp e.symm.continuous⟩
  have hpre1 : ψ₁.zeroSet = e.symm ⁻¹' φ₁.zeroSet := rfl
  have hpre2 : ψ₂.zeroSet = e.symm ⁻¹' φ₂.zeroSet := rfl
  rw [areSetSeparated_iff]
  refine ⟨interior ψ₁.zeroSet, mem_zZeroSets_iff.mpr (isZZeroSet_iff.mpr ⟨ψ₁, rfl⟩),
    interior ψ₂.zeroSet, mem_zZeroSets_iff.mpr (isZZeroSet_iff.mpr ⟨ψ₂, rfl⟩), ?_, ?_, ?_⟩
  · rw [hpre1, hpre2, ← e.symm.preimage_interior, ← e.symm.preimage_interior]
    exact hdisjUV₀.preimage e.symm
  · intro b hb
    rw [hpre1, ← e.symm.preimage_interior]
    exact hf₀U₀ (show f (e (e.symm b)) ≠ 0 by simpa using hb)
  · intro b hb
    rw [hpre2, ← e.symm.preimage_interior]
    exact hg₀V₀ (show g (e (e.symm b)) ≠ 0 by simpa using hb)

end PrivateHelpers

/-! ### 1. Remark 3.3: Separation Characterizations and Basic Separation -/

section Remark33

variable {X : Type*} [TopologicalSpace X]

/-- **Remark 3.3 (1)**: A topological space $X$ is a $WED$-space if and only if the family of open
subsets of $X$ is $Z^\circ(X)$-separated. -/
theorem isWEDSpace_iff_isFamilySeparated :
    IsWEDSpace X ↔ IsFamilySeparated (zZeroSets X) {U : Set X | IsOpen U} := by
  rw [isWEDSpace_iff, isFamilySeparated_iff]
  rfl

/-- **Remark 3.3 (2)**: A topological space $X$ is a $WCF$-space if and only if the family
$\mathrm{Coz}(X)$ of cozero-sets of $X$ is $Z^\circ(X)$-separated. -/
theorem isWCFSpace_iff_isFamilySeparated :
    IsWCFSpace X ↔ IsFamilySeparated (zZeroSets X) (TopologicalSpace.cozeroSets X) := by
  rw [isWCFSpace_iff, isFamilySeparated_iff]

/-- In any Tychonoff ($T_{3\frac{1}{2}}$) space $X$, the family $\mathrm{Coz}(X)$ of cozero-sets
forms a topological basis for $X$. -/
theorem isTopologicalBasis_cozeroSets [T35Space X] :
    TopologicalSpace.IsTopologicalBasis (TopologicalSpace.cozeroSets X) :=
  TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun _ hU ↦ isOpen_of_mem_cozeroSets hU)
    (fun _ _ hxU hUo ↦ TopologicalSpace.exists_cozeroSet_mem_subset_of_isOpen hUo hxU)

/-- **Remark 3.3 (3)**: Every Tychonoff ($T_{3\frac{1}{2}}$) $WCF$-space is basically
$Z^\circ(X)$-separated. -/
theorem IsWCFSpace.isBasicallySeparated [T35Space X] (h : IsWCFSpace X) :
    IsBasicallySeparated (zZeroSets X) :=
  isBasicallySeparated_iff.mpr
    ⟨TopologicalSpace.cozeroSets X, isTopologicalBasis_cozeroSets,
      isWCFSpace_iff_isFamilySeparated.mp h⟩

end Remark33

/-! ### 2. Example 3.5: $WED$-Spaces, Metric Spaces, and $F$-Spaces are $WCF$-Spaces -/

section Example35

/-- **Example 3.5 (1a)**: Every $WED$-space is a $WCF$-space. -/
theorem IsWEDSpace.isWCFSpace {X : Type*} [TopologicalSpace X] (h : IsWEDSpace X) :
    IsWCFSpace X :=
  isWCFSpace_iff.mpr fun _ _ hA hB hdisj ↦
    h.separated_open (isOpen_of_mem_cozeroSets hA) (isOpen_of_mem_cozeroSets hB) hdisj

private lemma isClosed_mem_zeroSets_of_pseudoMetric {X : Type*} [PseudoMetricSpace X]
    {F : Set X} (hF : IsClosed F) : F ∈ TopologicalSpace.zeroSets X := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact TopologicalSpace.mem_zeroSets_iff.mpr ⟨1, by ext x; simp⟩
  · refine TopologicalSpace.mem_zeroSets_iff.mpr
      ⟨⟨fun x ↦ Metric.infDist x F, Metric.continuous_infDist_pt F⟩, ?_⟩
    ext x
    simp only [ContinuousMap.mem_zeroSet_iff, ContinuousMap.coe_mk]
    exact (hF.mem_iff_infDist_zero hne).symm

/-- **Example 3.5 (1b)**: Every pseudometric space is a $WED$-space (and hence a $WCF$-space). -/
theorem isWEDSpace_of_pseudoMetricSpace {X : Type*} [PseudoMetricSpace X] :
    IsWEDSpace X := by
  refine isWEDSpace_iff.mpr fun U V hU hV hdisj ↦ areSetSeparated_iff.mpr ?_
  refine ⟨interior (closure U),
    mem_zZeroSets_iff.mpr (by
      rw [isZZeroSet_def]
      exact ⟨closure U, isClosed_mem_zeroSets_of_pseudoMetric isClosed_closure, rfl⟩),
    interior (closure V),
    mem_zZeroSets_iff.mpr (by
      rw [isZZeroSet_def]
      exact ⟨closure V, isClosed_mem_zeroSets_of_pseudoMetric isClosed_closure, rfl⟩),
    (disjoint_interior_closure_iff_of_isOpen hU hV).mpr hdisj,
    interior_maximal subset_closure hU, interior_maximal subset_closure hV⟩

/-- **Example 3.5 (1c)**: Every pseudometrizable topological space is a $WED$-space (and hence a
$WCF$-space). -/
theorem isWEDSpace_of_pseudoMetrizable {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] : IsWEDSpace X := by
  let m : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  exact @isWEDSpace_of_pseudoMetricSpace X m

/-- **Example 3.5 (1d)**: Every perfectly normal topological space is a $WED$-space (and hence a
$WCF$-space). -/
theorem isWEDSpace_of_perfectlyNormalSpace {X : Type*} [TopologicalSpace X]
    [PerfectlyNormalSpace X] : IsWEDSpace X := by
  refine isWEDSpace_iff.mpr fun U V hU hV hdisj ↦ areSetSeparated_iff.mpr ?_
  have hcl : ∀ {F : Set X}, IsClosed F → F ∈ TopologicalSpace.zeroSets X := by
    intro F hF
    obtain ⟨f, hf, _⟩ := perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp ‹_› F hF
    exact TopologicalSpace.mem_zeroSets_iff.mpr ⟨f, hf.symm⟩
  refine ⟨interior (closure U),
    mem_zZeroSets_iff.mpr (by rw [isZZeroSet_def]; exact ⟨closure U, hcl isClosed_closure, rfl⟩),
    interior (closure V),
    mem_zZeroSets_iff.mpr (by rw [isZZeroSet_def]; exact ⟨closure V, hcl isClosed_closure, rfl⟩),
    (disjoint_interior_closure_iff_of_isOpen hU hV).mpr hdisj,
    interior_maximal subset_closure hU, interior_maximal subset_closure hV⟩

/-- **Example 3.5 (2)**: Every $F$-space is a $WCF$-space (by Lemma 2.1). -/
theorem isWCFSpace_of_isFSpace {X : Type*} [TopologicalSpace X]
    (h : TopologicalSpace.IsFSpace X) : IsWCFSpace X := by
  rw [isWCFSpace_iff]
  intro A B hA hB hdisj
  obtain ⟨u, _, huA, huB⟩ := areCompletelySeparated_iff.mp
    (isFSpace_iff_disjoint_cozero_completelySeparated.mp h hA hB hdisj)
  let f₁ : C(X, ℝ) :=
    ⟨fun x ↦ max 0 (u x - 1 / 3), continuous_const.max (u.continuous.sub continuous_const)⟩
  let f₂ : C(X, ℝ) :=
    ⟨fun x ↦ max 0 (2 / 3 - u x), continuous_const.max (continuous_const.sub u.continuous)⟩
  have hU₁ : {x : X | u x < 1 / 3} ⊆ f₁.zeroSet := fun x hx ↦ by
    rw [Set.mem_ofPred_eq] at hx
    change max 0 (u x - 1 / 3) = 0
    exact max_eq_left (by linarith)
  have hU₂ : {x : X | (2 / 3 : ℝ) < u x} ⊆ f₂.zeroSet := fun x hx ↦ by
    rw [Set.mem_ofPred_eq] at hx
    change max 0 (2 / 3 - u x) = 0
    exact max_eq_left (by linarith)
  rw [areSetSeparated_iff]
  refine ⟨interior f₁.zeroSet, mem_zZeroSets_iff.mpr (isZZeroSet_iff.mpr ⟨f₁, rfl⟩),
    interior f₂.zeroSet, mem_zZeroSets_iff.mpr (isZZeroSet_iff.mpr ⟨f₂, rfl⟩), ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 : u x ≤ 1 / 3 := by
      have hmax : max 0 (u x - 1 / 3) = 0 := interior_subset hx1
      linarith [max_eq_left_iff.mp hmax]
    have h2 : 2 / 3 ≤ u x := by
      have hmax : max 0 (2 / 3 - u x) = 0 := interior_subset hx2
      linarith [max_eq_left_iff.mp hmax]
    linarith
  · refine Set.Subset.trans
      (fun x hxA ↦ Set.mem_ofPred_eq.mpr (by rw [huA x hxA]; norm_num))
      (interior_maximal hU₁ (isOpen_lt u.continuous continuous_const))
  · refine Set.Subset.trans
      (fun x hxB ↦ Set.mem_ofPred_eq.mpr (by rw [huB x hxB]; norm_num))
      (interior_maximal hU₂ (isOpen_lt continuous_const u.continuous))

end Example35

/-! ### 3. Proposition 3.4: Supports Counterexample on $\mathbb{R}$ and Sharp Repair -/

section Proposition34

/-- For any two continuous functions $f, g \in C(X, \mathbb{R})$, the interior of the closure of
$\mathrm{Coz}(f) \cap \mathrm{Coz}(g)$ equals the intersection of the interiors of their
supports. -/
theorem interior_closure_inter_cozero {X : Type*} [TopologicalSpace X] (f g : C(X, ℝ)) :
    interior (closure (f.zeroSetᶜ ∩ g.zeroSetᶜ)) =
      interior (closure f.zeroSetᶜ) ∩ interior (closure g.zeroSetᶜ) := by
  have hf_open : IsOpen f.zeroSetᶜ := (isClosed_singleton.preimage f.continuous).isOpen_compl
  refine Set.Subset.antisymm
    (Set.subset_inter (interior_mono (closure_mono Set.inter_subset_left))
      (interior_mono (closure_mono Set.inter_subset_right))) ?_
  refine interior_maximal ?_ (isOpen_interior.inter isOpen_interior)
  intro x hx
  rw [mem_closure_iff]
  intro G hGo hxG
  have hGW_open : IsOpen (G ∩ (interior (closure f.zeroSetᶜ) ∩ interior (closure g.zeroSetᶜ))) :=
    hGo.inter (isOpen_interior.inter isOpen_interior)
  obtain ⟨y, hyGW, hyf⟩ := mem_closure_iff.mp (interior_subset hx.1) _ hGW_open ⟨hxG, hx⟩
  obtain ⟨z, ⟨⟨hzG, _⟩, hzf⟩, hzg⟩ :=
    mem_closure_iff.mp (interior_subset hyGW.2.2) _ (hGW_open.inter hf_open) ⟨hyGW, hyf⟩
  exact ⟨z, hzG, hzf, hzg⟩

/-- **Proposition 3.4 (Counterexample)**: $\mathbb{R}$ is a $WCF$-space, yet the
supports $[0, 1] = \overline{\mathrm{Coz}(f)}$ and $[1, 2] = \overline{\mathrm{Coz}(g)}$ of two
continuous tent functions have disjoint interiors $(0, 1) \cap (1, 2) = \emptyset$ while sharing
the point $1$, so they are not $Z^\circ(\mathbb{R})$-separated. -/
theorem exists_wcfs_supports_disjoint_interior_not_separated :
    IsWCFSpace ℝ ∧ ∃ f g : C(ℝ, ℝ),
      Disjoint (interior (closure f.zeroSetᶜ)) (interior (closure g.zeroSetᶜ)) ∧
      ¬ AreSetSeparated (zZeroSets ℝ) (closure f.zeroSetᶜ) (closure g.zeroSetᶜ) := by
  refine ⟨isWEDSpace_of_pseudoMetricSpace.isWCFSpace, ?_⟩
  let f : C(ℝ, ℝ) :=
    ⟨fun x ↦ max 0 (min x (1 - x)),
      continuous_const.max (continuous_id.min (continuous_const.sub continuous_id))⟩
  let g : C(ℝ, ℝ) :=
    ⟨fun x ↦ max 0 (min (x - 1) (2 - x)),
      continuous_const.max
        ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id))⟩
  have hf_coz : f.zeroSetᶜ = Set.Ioo (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff, Set.mem_Ioo, f,
      ContinuousMap.coe_mk, max_zero_min_ne_zero_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
  have hg_coz : g.zeroSetᶜ = Set.Ioo (1 : ℝ) 2 := by
    ext x
    simp only [Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff, Set.mem_Ioo, g,
      ContinuousMap.coe_mk, max_zero_min_ne_zero_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hf_supp : closure f.zeroSetᶜ = Set.Icc (0 : ℝ) 1 := by
    rw [hf_coz, closure_Ioo zero_ne_one]
  have hg_supp : closure g.zeroSetᶜ = Set.Icc (1 : ℝ) 2 := by
    rw [hg_coz, closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]
  refine ⟨f, g, ?_, ?_⟩
  · rw [hf_supp, hg_supp, interior_Icc, interior_Icc]
    exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  · rw [hf_supp, hg_supp, areSetSeparated_iff]
    rintro ⟨A, _, B, _, hdisjAB, hA, hB⟩
    exact Set.disjoint_left.mp hdisjAB (hA ⟨zero_le_one, le_rfl⟩) (hB ⟨le_rfl, one_le_two⟩)

/-- **Proposition 3.4 (Sharp Repair)**: A topological space $X$ is a $WCF$-space if and only if
every two supports $\overline{\mathrm{Coz}(f)}, \overline{\mathrm{Coz}(g)}$ with disjoint
interiors have $Z^\circ(X)$-separated interiors
$\mathrm{int}(\overline{\mathrm{Coz}(f)})$ and $\mathrm{int}(\overline{\mathrm{Coz}(g)})$. -/
theorem isWCFSpace_iff_interior_closure_cozero_separated {X : Type*} [TopologicalSpace X] :
    IsWCFSpace X ↔ ∀ f g : C(X, ℝ),
      Disjoint (interior (closure f.zeroSetᶜ)) (interior (closure g.zeroSetᶜ)) →
      AreSetSeparated (zZeroSets X)
        (interior (closure f.zeroSetᶜ)) (interior (closure g.zeroSetᶜ)) := by
  rw [isWCFSpace_iff]
  refine ⟨fun hwcf f g hdisj_int ↦ ?_, fun hsep A B hA hB hdisj ↦ ?_⟩
  · have hf_open : IsOpen f.zeroSetᶜ := (isClosed_singleton.preimage f.continuous).isOpen_compl
    have hg_open : IsOpen g.zeroSetᶜ := (isClosed_singleton.preimage g.continuous).isOpen_compl
    obtain ⟨U, hU, V, hV, hdisjUV, hfU, hgV⟩ := areSetSeparated_iff.mp <| hwcf
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨f, rfl⟩)
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨g, rfl⟩)
      ((disjoint_interior_closure_iff_of_isOpen hf_open hg_open).mp hdisj_int)
    have hU' : IsZZeroSet X U := mem_zZeroSets_iff.mp hU
    have hV' : IsZZeroSet X V := mem_zZeroSets_iff.mp hV
    rw [isZZeroSet_def] at hU' hV'
    obtain ⟨Z₁, hZ₁, rfl⟩ := hU'
    obtain ⟨Z₂, hZ₂, rfl⟩ := hV'
    rw [areSetSeparated_iff]
    exact ⟨interior Z₁, hU, interior Z₂, hV, hdisjUV,
      interior_mono ((TopologicalSpace.isClosed_of_mem_zeroSets hZ₁).closure_subset_iff.mpr
        (hfU.trans interior_subset)),
      interior_mono ((TopologicalSpace.isClosed_of_mem_zeroSets hZ₂).closure_subset_iff.mpr
        (hgV.trans interior_subset))⟩
  · obtain ⟨f, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
    obtain ⟨g, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hB
    have hf_open : IsOpen f.zeroSetᶜ := (isClosed_singleton.preimage f.continuous).isOpen_compl
    have hg_open : IsOpen g.zeroSetᶜ := (isClosed_singleton.preimage g.continuous).isOpen_compl
    obtain ⟨U, hU, V, hV, hdisjUV, hfU, hgV⟩ := areSetSeparated_iff.mp <| hsep f g
      ((disjoint_interior_closure_iff_of_isOpen hf_open hg_open).mpr hdisj)
    exact areSetSeparated_iff.mpr ⟨U, hU, V, hV, hdisjUV,
      (interior_maximal subset_closure hf_open).trans hfU,
      (interior_maximal subset_closure hg_open).trans hgV⟩

end Proposition34

/-! ### 4. Proposition 3.6: Cozero-Complemented Spaces and $F'$-Spaces -/

section Proposition36

variable {X : Type*} [TopologicalSpace X]

/-- **Proposition 3.6 (1)**: Every cozero-complemented space is a $WCF$-space. -/
theorem IsCozeroComplemented.isWCFSpace (h : IsCozeroComplemented X) : IsWCFSpace X := by
  rw [isWCFSpace_iff]
  intro A B hA hB hdisj
  obtain ⟨f, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA
  obtain ⟨g, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hB
  obtain ⟨f₁, hf₁_disj, _⟩ := h.exists_cozero_complement f
  obtain ⟨g₁, hg₁_disj, hg₁_dense⟩ := h.exists_cozero_complement g
  let f₂ : C(X, ℝ) := f₁ ^ 2 + g ^ 2
  let g₂ : C(X, ℝ) := g₁ ^ 2 + f ^ 2
  have hf₂_zero : f₂.zeroSet = f₁.zeroSet ∩ g.zeroSet := sq_add_sq_zeroSet f₁ g
  have hg₂_zero : g₂.zeroSet = g₁.zeroSet ∩ f.zeroSet := sq_add_sq_zeroSet g₁ f
  have hf_open : IsOpen f.zeroSetᶜ := (isClosed_singleton.preimage f.continuous).isOpen_compl
  have hg_open : IsOpen g.zeroSetᶜ := (isClosed_singleton.preimage g.continuous).isOpen_compl
  have hf_sub : f.zeroSetᶜ ⊆ f₂.zeroSet := fun x hxf ↦ by
    rw [hf₂_zero]
    exact ⟨by by_contra hf1x; exact Set.disjoint_left.mp hf₁_disj hxf hf1x,
      by by_contra hgx; exact Set.disjoint_left.mp hdisj hxf hgx⟩
  have hg_sub : g.zeroSetᶜ ⊆ g₂.zeroSet := fun x hxg ↦ by
    rw [hg₂_zero]
    exact ⟨by by_contra hg1x; exact Set.disjoint_left.mp hg₁_disj hxg hg1x,
      by by_contra hfx; exact Set.disjoint_left.mp hdisj hfx hxg⟩
  rw [areSetSeparated_iff]
  refine ⟨interior f₂.zeroSet, mem_zZeroSets_iff.mpr (isZZeroSet_iff.mpr ⟨f₂, rfl⟩),
    interior g₂.zeroSet, mem_zZeroSets_iff.mpr (isZZeroSet_iff.mpr ⟨g₂, rfl⟩), ?_,
    interior_maximal hf_sub hf_open, interior_maximal hg_sub hg_open⟩
  rw [Set.disjoint_left]
  intro x hx1 hx2
  obtain ⟨z, ⟨hz1, hz2⟩, hz_union⟩ := dense_iff_inter_open.mp hg₁_dense
    (interior f₂.zeroSet ∩ interior g₂.zeroSet)
    (isOpen_interior.inter isOpen_interior) ⟨x, hx1, hx2⟩
  have hzf2 : z ∈ f₂.zeroSet := interior_subset hz1
  have hzg2 : z ∈ g₂.zeroSet := interior_subset hz2
  rw [hf₂_zero] at hzf2; rw [hg₂_zero] at hzg2
  rcases hz_union with hgz | hg1z
  · exact hgz hzf2.2
  · exact hg1z hzg2.1

/-- **Proposition 3.6 (2)**: Every $WCF$-space that is also a quasi-$F$-space is an $F'$-space. -/
theorem IsWCFSpace.isFPrimeSpace_of_isQuasiFSpace (hwcf : IsWCFSpace X) (hqf : IsQuasiFSpace X) :
    IsFPrimeSpace X := by
  rw [isFPrimeSpace_iff]
  intro A B hA hB hdisj
  obtain ⟨U, hU, V, hV, hdisjUV, hAU, hBV⟩ := areSetSeparated_iff.mp <|
    hwcf.separated_cozero hA hB hdisj
  exact (isQuasiFSpace_iff_disjoint_zZeroSet_disjoint_closure.mp hqf
    (mem_zZeroSets_iff.mp hU) (mem_zZeroSets_iff.mp hV) hdisjUV).mono
    (closure_mono hAU) (closure_mono hBV)

/-- Non-vacuity witness: discrete `Bool` is a nontrivial $T_{3.5}$ quasi-$F$-space and
$F'$-space. -/
theorem exists_nontrivial_t35_isQuasiFSpace_isFPrimeSpace :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Nontrivial X ∧ T35Space X ∧ IsQuasiFSpace X ∧ IsFPrimeSpace X := by
  refine ⟨Bool, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · rw [isQuasiFSpace_iff]
    intro U _ hU
    have hU_univ : U = Set.univ :=
      (isClosed_discrete U).closure_eq.symm.trans hU.closure_eq
    simpa [hU_univ] using (TopologicalSpace.isCStarEmbedded_univ :
      TopologicalSpace.IsCStarEmbedded (Set.univ : Set Bool))
  · rw [isFPrimeSpace_iff]
    intro A B _ _ hdisj
    rwa [(isClosed_discrete A).closure_eq, (isClosed_discrete B).closure_eq]

end Proposition36

/-! ### 5. Theorem 3.13: Dense Embeddings and Cozero-Sets -/

section Theorem313

variable {X : Type*} [TopologicalSpace X]

/-- **Theorem 3.13 (1)**: Let $Y$ be a dense $z$-embedded subspace of $X$.
Then $Y$ is a $WCF$-space if and only if $X$ is a $WCF$-space. -/
theorem isWCFSpace_subtype_iff_of_dense_isZEmbedded {Y : Set X}
    (hdense : Dense Y) (hz : TopologicalSpace.IsZEmbedded Y) : IsWCFSpace Y ↔ IsWCFSpace X := by
  refine ⟨fun hY ↦ ?_, fun hX ↦ ?_⟩
  · rw [isWCFSpace_iff]
    intro A B hA hB hdisj
    obtain ⟨U₀, hU₀, V₀, hV₀, hdisjUV₀, hAU₀, hBV₀⟩ := areSetSeparated_iff.mp <|
      hY.separated_cozero (preimage_val_mem_cozeroSets hA) (preimage_val_mem_cozeroSets hB)
        (hdisj.preimage Subtype.val)
    have hU₀' : IsZZeroSet Y U₀ := mem_zZeroSets_iff.mp hU₀
    have hV₀' : IsZZeroSet Y V₀ := mem_zZeroSets_iff.mp hV₀
    rw [isZZeroSet_def] at hU₀' hV₀'
    obtain ⟨Z₀₁, hZ₀₁, rfl⟩ := hU₀'
    obtain ⟨Z₀₂, hZ₀₂, rfl⟩ := hV₀'
    obtain ⟨Z₁, hZ₁, hZ₁_eq⟩ := TopologicalSpace.isZEmbedded_iff.mp hz Z₀₁ hZ₀₁
    obtain ⟨Z₂, hZ₂, hZ₂_eq⟩ := TopologicalSpace.isZEmbedded_iff.mp hz Z₀₂ hZ₀₂
    have hAZ₁ : A ⊆ Z₁ := subset_of_dense_preimage_subset hdense
      (isOpen_of_mem_cozeroSets hA) (TopologicalSpace.isClosed_of_mem_zeroSets hZ₁)
      (by rw [hZ₁_eq]; exact hAU₀.trans interior_subset)
    have hBZ₂ : B ⊆ Z₂ := subset_of_dense_preimage_subset hdense
      (isOpen_of_mem_cozeroSets hB) (TopologicalSpace.isClosed_of_mem_zeroSets hZ₂)
      (by rw [hZ₂_eq]; exact hBV₀.trans interior_subset)
    rw [areSetSeparated_iff]
    refine ⟨interior Z₁, mem_zZeroSets_iff.mpr (by rw [isZZeroSet_def]; exact ⟨Z₁, hZ₁, rfl⟩),
      interior Z₂, mem_zZeroSets_iff.mpr (by rw [isZZeroSet_def]; exact ⟨Z₂, hZ₂, rfl⟩), ?_,
      interior_maximal hAZ₁ (isOpen_of_mem_cozeroSets hA),
      interior_maximal hBZ₂ (isOpen_of_mem_cozeroSets hB)⟩
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨w, ⟨hw1, hw2⟩, hwY⟩ := dense_iff_inter_open.mp hdense
      (interior Z₁ ∩ interior Z₂) (isOpen_interior.inter isOpen_interior) ⟨x, hx1, hx2⟩
    exact Set.disjoint_left.mp hdisjUV₀
      (hZ₁_eq ▸ preimage_val_interior_subset Z₁ hw1 : (⟨w, hwY⟩ : Y) ∈ interior Z₀₁)
      (hZ₂_eq ▸ preimage_val_interior_subset Z₂ hw2 : (⟨w, hwY⟩ : Y) ∈ interior Z₀₂)
  · rw [isWCFSpace_iff]
    intro A₀ B₀ hA₀ hB₀ hdisj₀
    obtain ⟨Z_A, hZ_A, hZA_eq⟩ := TopologicalSpace.isZEmbedded_iff.mp hz A₀ᶜ
      (TopologicalSpace.compl_mem_zeroSets_iff.mpr hA₀)
    obtain ⟨Z_B, hZ_B, hZB_eq⟩ := TopologicalSpace.isZEmbedded_iff.mp hz B₀ᶜ
      (TopologicalSpace.compl_mem_zeroSets_iff.mpr hB₀)
    have hA'_coz : Z_Aᶜ ∈ TopologicalSpace.cozeroSets X :=
      TopologicalSpace.compl_mem_zeroSets_iff.mp (by simpa using hZ_A)
    have hB'_coz : Z_Bᶜ ∈ TopologicalSpace.cozeroSets X :=
      TopologicalSpace.compl_mem_zeroSets_iff.mp (by simpa using hZ_B)
    have hA'_pre : ((↑) : Y → X) ⁻¹' Z_Aᶜ = A₀ := by rw [Set.preimage_compl, hZA_eq, compl_compl]
    have hB'_pre : ((↑) : Y → X) ⁻¹' Z_Bᶜ = B₀ := by rw [Set.preimage_compl, hZB_eq, compl_compl]
    have hdisj' : Disjoint Z_Aᶜ Z_Bᶜ := disjoint_of_dense_preimage_disjoint hdense
      (isOpen_of_mem_cozeroSets hA'_coz) (isOpen_of_mem_cozeroSets hB'_coz)
      (by rw [hA'_pre, hB'_pre]; exact hdisj₀)
    obtain ⟨U, hU, V, hV, hdisjUV, hAU, hBV⟩ := areSetSeparated_iff.mp <|
      hX.separated_cozero hA'_coz hB'_coz hdisj'
    have hU' : IsZZeroSet X U := mem_zZeroSets_iff.mp hU
    have hV' : IsZZeroSet X V := mem_zZeroSets_iff.mp hV
    rw [isZZeroSet_def] at hU' hV'
    obtain ⟨Z₁, hZ₁, rfl⟩ := hU'
    obtain ⟨Z₂, hZ₂, rfl⟩ := hV'
    let Z₀₁ : Set Y := ((↑) : Y → X) ⁻¹' Z₁
    let Z₀₂ : Set Y := ((↑) : Y → X) ⁻¹' Z₂
    rw [areSetSeparated_iff]
    refine ⟨interior Z₀₁,
      mem_zZeroSets_iff.mpr (by
        rw [isZZeroSet_def]; exact ⟨Z₀₁, preimage_val_mem_zeroSets hZ₁, rfl⟩),
      interior Z₀₂,
      mem_zZeroSets_iff.mpr (by
        rw [isZZeroSet_def]; exact ⟨Z₀₂, preimage_val_mem_zeroSets hZ₂, rfl⟩),
      ?_,
      hA'_pre ▸ (Set.preimage_mono hAU).trans (preimage_val_interior_subset Z₁),
      hB'_pre ▸ (Set.preimage_mono hBV).trans (preimage_val_interior_subset Z₂)⟩
    rw [Set.disjoint_left]
    intro y hy1 hy2
    obtain ⟨G, hGo, hG_eq⟩ := isOpen_induced_iff.mp
      ((isOpen_interior (s := Z₀₁)).inter (isOpen_interior (s := Z₀₂)))
    have hyG : y.1 ∈ G := by
      change y ∈ ((↑) : Y → X) ⁻¹' G; rw [hG_eq]; exact ⟨hy1, hy2⟩
    have hG_sub : G ⊆ Z₁ ∩ Z₂ := subset_of_dense_preimage_subset hdense hGo
      ((TopologicalSpace.isClosed_of_mem_zeroSets hZ₁).inter
        (TopologicalSpace.isClosed_of_mem_zeroSets hZ₂))
      (by
        rw [hG_eq]
        rintro w ⟨hw1, hw2⟩
        exact ⟨interior_subset (s := Z₀₁) hw1, interior_subset (s := Z₀₂) hw2⟩)
    exact Set.disjoint_left.mp hdisjUV
      (interior_maximal (hG_sub.trans Set.inter_subset_left) hGo hyG)
      (interior_maximal (hG_sub.trans Set.inter_subset_right) hGo hyG)

/-- **Theorem 3.13 (2)**: Let $Y$ be a dense $C^*$-embedded subspace of $X$.
Then $Y$ is a $WCF$-space if and only if $X$ is a $WCF$-space. -/
theorem isWCFSpace_subtype_iff_of_dense_isCStarEmbedded {Y : Set X}
    (hdense : Dense Y) (hc : TopologicalSpace.IsCStarEmbedded Y) :
    IsWCFSpace Y ↔ IsWCFSpace X :=
  isWCFSpace_subtype_iff_of_dense_isZEmbedded hdense hc.isZEmbedded

/-- **Blair--Hager Proposition 1.1**: Every cozero-set $U \in \mathrm{Coz}(X)$ is $z$-embedded in
$X$. -/
theorem isZEmbedded_of_mem_cozeroSets {U : Set X} (hU : U ∈ TopologicalSpace.cozeroSets X) :
    TopologicalSpace.IsZEmbedded U := by
  obtain ⟨u, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hU
  rw [TopologicalSpace.isZEmbedded_iff]
  intro Z₀ hZ₀
  obtain ⟨h, rfl⟩ := TopologicalSpace.mem_zeroSets_iff.mp hZ₀
  obtain ⟨f, hf_in, _⟩ := continuous_extend_cozero_of_unitTrunc h
  refine ⟨f.zeroSet, TopologicalSpace.mem_zeroSets_iff.mpr ⟨f, rfl⟩, ?_⟩
  ext y
  simp only [Set.mem_preimage, ContinuousMap.mem_zeroSet_iff, hf_in y]
  rw [mul_eq_zero, or_iff_left (abs_ne_zero.mpr y.2)]
  exact min_one_abs_eq_zero_iff (h y)

/-- **Theorem 3.13 (3)**: Every cozero-set $U \in \mathrm{Coz}(X)$ in a
$WCF$-space $X$ is a $WCF$-space. -/
theorem IsWCFSpace.of_mem_cozeroSets (hwcf : IsWCFSpace X) {U : Set X}
    (hU : U ∈ TopologicalSpace.cozeroSets X) : IsWCFSpace U := by
  obtain ⟨u, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hU
  let D : Set X := u.zeroSetᶜ
  have hD_open : IsOpen D := (isClosed_singleton.preimage u.continuous).isOpen_compl
  rw [isWCFSpace_iff]
  intro A₀ B₀ hA₀ hB₀ hdisj₀
  obtain ⟨ha, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hA₀
  obtain ⟨hb, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hB₀
  obtain ⟨fa, hfa_in, hfa_out⟩ := continuous_extend_cozero_of_unitTrunc ha
  obtain ⟨fb, hfb_in, hfb_out⟩ := continuous_extend_cozero_of_unitTrunc hb
  have hdisj_ab : Disjoint fa.zeroSetᶜ fb.zeroSetᶜ := by
    rw [Set.disjoint_left]
    intro x hxa hxb
    have hxu : x ∈ D := by by_contra hnot; exact hxa (hfa_out x hnot)
    have h1 : ha ⟨x, hxu⟩ ≠ 0 := fun h0 ↦
      hxa (show fa x = 0 by rw [hfa_in ⟨x, hxu⟩]; change min 1 |ha ⟨x, hxu⟩| * |u x| = 0; simp [h0])
    have h2 : hb ⟨x, hxu⟩ ≠ 0 := fun h0 ↦
      hxb (show fb x = 0 by rw [hfb_in ⟨x, hxu⟩]; change min 1 |hb ⟨x, hxu⟩| * |u x| = 0; simp [h0])
    exact Set.disjoint_left.mp hdisj₀ h1 h2
  obtain ⟨U₁, hU₁, V₁, hV₁, hdisjUV₁, hfaU₁, hfbV₁⟩ := areSetSeparated_iff.mp <|
    hwcf.separated_cozero (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨fa, rfl⟩)
      (TopologicalSpace.mem_cozeroSets_iff.mpr ⟨fb, rfl⟩) hdisj_ab
  have hU₁' : IsZZeroSet X U₁ := mem_zZeroSets_iff.mp hU₁
  have hV₁' : IsZZeroSet X V₁ := mem_zZeroSets_iff.mp hV₁
  rw [isZZeroSet_def] at hU₁' hV₁'
  obtain ⟨Z₁, hZ₁, rfl⟩ := hU₁'
  obtain ⟨Z₂, hZ₂, rfl⟩ := hV₁'
  let Z₀₁ : Set D := ((↑) : D → X) ⁻¹' Z₁
  let Z₀₂ : Set D := ((↑) : D → X) ⁻¹' Z₂
  rw [areSetSeparated_iff]
  refine ⟨interior Z₀₁,
    mem_zZeroSets_iff.mpr (by rw [isZZeroSet_def]; exact ⟨Z₀₁, preimage_val_mem_zeroSets hZ₁, rfl⟩),
    interior Z₀₂,
    mem_zZeroSets_iff.mpr (by rw [isZZeroSet_def]; exact ⟨Z₀₂, preimage_val_mem_zeroSets hZ₂, rfl⟩),
    disjoint_interior_preimage_of_isOpen hD_open hdisjUV₁, ?_, ?_⟩
  · refine Set.Subset.trans (fun y hy ↦ hfaU₁ ?_) (preimage_val_interior_subset Z₁)
    change fa y.1 ≠ 0; rw [hfa_in y]
    exact mul_ne_zero (fun h0 ↦ hy ((min_one_abs_eq_zero_iff (ha y)).mp h0))
      (abs_ne_zero.mpr y.2)
  · refine Set.Subset.trans (fun y hy ↦ hfbV₁ ?_) (preimage_val_interior_subset Z₂)
    change fb y.1 ≠ 0; rw [hfb_in y]
    exact mul_ne_zero (fun h0 ↦ hy ((min_one_abs_eq_zero_iff (hb y)).mp h0))
      (abs_ne_zero.mpr y.2)

end Theorem313

/-! ### 6. Corollary 3.14: Stone--Čech and Hewitt Realcompactifications -/

section Corollary314

variable {X : Type*} [TopologicalSpace X] [T35Space X]

omit [T35Space X] in
private lemma isCStarEmbedded_range_stoneCechUnit :
    TopologicalSpace.IsCStarEmbedded (Set.range (stoneCechUnit : X → StoneCech X)) := by
  rw [TopologicalSpace.isCStarEmbedded_iff]
  intro g
  let g₀ : X →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : X ↦ g ⟨stoneCechUnit x, ⟨x, rfl⟩⟩)
      (g.continuous.comp (continuous_stoneCechUnit.subtype_mk _))
      ‖g‖ fun x ↦ g.norm_coe_le_norm _
  refine ⟨BoundedContinuousFunction.mkOfCompact
    (BoundedContinuousFunction.stoneCechContinuousMapRingEquiv X g₀), ?_⟩
  ext ⟨_, x, rfl⟩
  change BoundedContinuousFunction.stoneCechContinuousMapRingEquiv X g₀ (stoneCechUnit x) =
    g ⟨stoneCechUnit x, ⟨x, rfl⟩⟩
  rw [BoundedContinuousFunction.stoneCechContinuousMapRingEquiv_apply_stoneCechUnit]
  rfl

/-- **Corollary 3.14 (1)**: A Tychonoff ($T_{3\frac{1}{2}}$) space $X$ is a
$WCF$-space if and only if its Stone--Čech compactification $\beta X$ is a $WCF$-space. -/
theorem isWCFSpace_iff_stoneCech : IsWCFSpace X ↔ IsWCFSpace (StoneCech X) := by
  let e : X ≃ₜ Set.range (stoneCechUnit : X → StoneCech X) :=
    isEmbedding_stoneCechUnit.toHomeomorph
  have he : IsWCFSpace X ↔ IsWCFSpace (Set.range (stoneCechUnit : X → StoneCech X)) :=
    ⟨homeomorph_isWCFSpace e, homeomorph_isWCFSpace e.symm⟩
  exact he.trans (isWCFSpace_subtype_iff_of_dense_isCStarEmbedded
    denseRange_stoneCechUnit isCStarEmbedded_range_stoneCechUnit)

/-- **Corollary 3.14 (2)**: For any Tychonoff ($T_{3\frac{1}{2}}$) space $X$ and any
intermediate subspace $X \subseteq Y \subseteq \beta X$, $X$ is a $WCF$-space if and only if $Y$ is
a $WCF$-space. -/
theorem isWCFSpace_iff_intermediate_stoneCech {Y : Set (StoneCech X)}
    (hXY : Set.range (stoneCechUnit : X → StoneCech X) ⊆ Y) :
    IsWCFSpace X ↔ IsWCFSpace Y := by
  have hY_cstar : TopologicalSpace.IsCStarEmbedded Y := by
    rw [TopologicalSpace.isCStarEmbedded_iff]
    intro g
    let g₀ : X →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x : X ↦ g ⟨stoneCechUnit x, hXY ⟨x, rfl⟩⟩)
        (g.continuous.comp (continuous_stoneCechUnit.subtype_mk _))
        ‖g‖ fun x ↦ g.norm_coe_le_norm _
    let f := BoundedContinuousFunction.stoneCechContinuousMapRingEquiv X g₀
    refine ⟨BoundedContinuousFunction.mkOfCompact f, ?_⟩
    have hdense_sub :
        Dense (((↑) : Y → StoneCech X) ⁻¹' Set.range (stoneCechUnit : X → StoneCech X)) := by
      rw [dense_iff_inter_open]
      rintro W hWo ⟨y₀, hy₀W⟩
      obtain ⟨G, hGo, rfl⟩ := isOpen_induced_iff.mp hWo
      obtain ⟨_, hzG, x, hxz⟩ :=
        dense_iff_inter_open.mp denseRange_stoneCechUnit G hGo ⟨y₀.1, hy₀W⟩
      exact ⟨⟨stoneCechUnit x, hXY ⟨x, rfl⟩⟩, hxz ▸ hzG, ⟨x, rfl⟩⟩
    have heq : (fun z : Y ↦ f z.1) = g := by
      refine (f.continuous.comp continuous_subtype_val).ext_on hdense_sub g.continuous ?_
      rintro z ⟨x, hxz⟩
      have hz_eq : z = ⟨stoneCechUnit x, hXY ⟨x, rfl⟩⟩ := Subtype.ext hxz.symm
      rw [hz_eq]
      change BoundedContinuousFunction.stoneCechContinuousMapRingEquiv X g₀ (stoneCechUnit x) =
        g ⟨stoneCechUnit x, hXY ⟨x, rfl⟩⟩
      rw [BoundedContinuousFunction.stoneCechContinuousMapRingEquiv_apply_stoneCechUnit]
      rfl
    ext y
    exact congrFun heq y
  exact isWCFSpace_iff_stoneCech.trans
    (isWCFSpace_subtype_iff_of_dense_isCStarEmbedded
      (denseRange_stoneCechUnit.mono hXY) hY_cstar).symm

/-- **Corollary 3.14 (3)**: A Tychonoff ($T_{3\frac{1}{2}}$) space $X$ is a
$WCF$-space if and only if its Hewitt realcompactification $\upsilon X$ is a $WCF$-space. -/
theorem isWCFSpace_iff_hewittRealcompactification :
    IsWCFSpace X ↔ IsWCFSpace (TopologicalSpace.hewittRealcompactification X) :=
  isWCFSpace_iff_intermediate_stoneCech
    (TopologicalSpace.range_stoneCechUnit_subset_hewittRealcompactification X)

end Corollary314

/-! ### 7. Proposition 3.15: Open and Cozero Subspaces of $WED$-Spaces -/

section Proposition315

variable {X : Type*} [TopologicalSpace X]

/-- **Proposition 3.15 (1)**: Every open subspace of a $WED$-space is a $WED$-space. -/
theorem IsWEDSpace.of_isOpen (hwed : IsWEDSpace X) {U : Set X} (hU : IsOpen U) :
    IsWEDSpace U := by
  rw [isWEDSpace_iff]
  intro A₀ B₀ hA₀ hB₀ hdisj₀
  obtain ⟨U₁, hU₁, V₁, hV₁, hdisjUV₁, hAU₁, hBV₁⟩ := areSetSeparated_iff.mp <|
    hwed.separated_open (hU.isOpenMap_subtype_val _ hA₀) (hU.isOpenMap_subtype_val _ hB₀)
      ((Set.disjoint_image_iff Subtype.val_injective).mpr hdisj₀)
  have hU₁' : IsZZeroSet X U₁ := mem_zZeroSets_iff.mp hU₁
  have hV₁' : IsZZeroSet X V₁ := mem_zZeroSets_iff.mp hV₁
  rw [isZZeroSet_def] at hU₁' hV₁'
  obtain ⟨Z₁, hZ₁, rfl⟩ := hU₁'
  obtain ⟨Z₂, hZ₂, rfl⟩ := hV₁'
  let Z₀₁ : Set U := ((↑) : U → X) ⁻¹' Z₁
  let Z₀₂ : Set U := ((↑) : U → X) ⁻¹' Z₂
  rw [areSetSeparated_iff]
  refine ⟨interior Z₀₁,
    mem_zZeroSets_iff.mpr (by rw [isZZeroSet_def]; exact ⟨Z₀₁, preimage_val_mem_zeroSets hZ₁, rfl⟩),
    interior Z₀₂,
    mem_zZeroSets_iff.mpr (by rw [isZZeroSet_def]; exact ⟨Z₀₂, preimage_val_mem_zeroSets hZ₂, rfl⟩),
    disjoint_interior_preimage_of_isOpen hU hdisjUV₁,
    Set.Subset.trans (fun y hy ↦ hAU₁ ⟨y, hy, rfl⟩) (preimage_val_interior_subset Z₁),
    Set.Subset.trans (fun y hy ↦ hBV₁ ⟨y, hy, rfl⟩) (preimage_val_interior_subset Z₂)⟩

/-- **Proposition 3.15 (2)**: Every cozero-set in a $WED$-space is a $WED$-space. -/
theorem IsWEDSpace.of_mem_cozeroSets (hwed : IsWEDSpace X) {U : Set X}
    (hU : U ∈ TopologicalSpace.cozeroSets X) : IsWEDSpace U :=
  hwed.of_isOpen (isOpen_of_mem_cozeroSets hU)

end Proposition315

/-! ### 8. Proposition 3.16: Elementary Cylinder Separation in Products -/

section Proposition316

private lemma exists_coord_disjoint_of_iInter_disjoint {ι : Type*} {X : ι → Type*}
    {F₁ F₂ : Finset ι} {A B : ∀ i, Set (X i)}
    (hdisj : Disjoint (⋂ i ∈ F₁, Function.eval i ⁻¹' A i) (⋂ i ∈ F₂, Function.eval i ⁻¹' B i)) :
    (⋂ i ∈ F₁, Function.eval i ⁻¹' A i) = ∅ ∨
    (⋂ i ∈ F₂, Function.eval i ⁻¹' B i) = ∅ ∨
    ∃ γ ∈ F₁, γ ∈ F₂ ∧ Disjoint (A γ) (B γ) := by
  classical
  rcases (⋂ i ∈ F₁, Function.eval i ⁻¹' A i).eq_empty_or_nonempty with hU | ⟨x₀, hx₀⟩
  · exact Or.inl hU
  rcases (⋂ i ∈ F₂, Function.eval i ⁻¹' B i).eq_empty_or_nonempty with hV | ⟨y₀, hy₀⟩
  · exact Or.inr (Or.inl hV)
  refine Or.inr (Or.inr ?_)
  by_contra hnot
  push Not at hnot
  choose z hzA hzB using fun i (hi : i ∈ F₁ ∧ i ∈ F₂) ↦
    Set.not_disjoint_iff.mp (hnot i hi.1 hi.2)
  let w : ∀ i, X i := fun i ↦
    if hi : i ∈ F₁ ∧ i ∈ F₂ then z i hi else if i ∈ F₁ then x₀ i else y₀ i
  have hwU : w ∈ ⋂ i ∈ F₁, Function.eval i ⁻¹' A i := by
    simp only [Set.mem_iInter, Set.mem_preimage, Function.eval]
    intro i hi1
    by_cases hi2 : i ∈ F₂
    · have hi12 : i ∈ F₁ ∧ i ∈ F₂ := ⟨hi1, hi2⟩
      dsimp only [w]; rw [dite_eq_left_of_eq_true (eq_true hi12)]; exact hzA i hi12
    · have hi12 : ¬ (i ∈ F₁ ∧ i ∈ F₂) := fun h ↦ hi2 h.2
      dsimp only [w]
      rw [dite_eq_right_of_eq_false (eq_false hi12),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi1))]
      exact Set.mem_iInter₂.mp hx₀ i hi1
  have hwV : w ∈ ⋂ i ∈ F₂, Function.eval i ⁻¹' B i := by
    simp only [Set.mem_iInter, Set.mem_preimage, Function.eval]
    intro i hi2
    by_cases hi1 : i ∈ F₁
    · have hi12 : i ∈ F₁ ∧ i ∈ F₂ := ⟨hi1, hi2⟩
      dsimp only [w]; rw [dite_eq_left_of_eq_true (eq_true hi12)]; exact hzB i hi12
    · have hi12 : ¬ (i ∈ F₁ ∧ i ∈ F₂) := fun h ↦ hi1 h.1
      dsimp only [w]
      rw [dite_eq_right_of_eq_false (eq_false hi12),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hi1 h))]
      exact Set.mem_iInter₂.mp hy₀ i hi2
  exact Set.disjoint_left.mp hdisj hwU hwV

private lemma areSetSeparated_pi_of_coord {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {F₁ F₂ : Finset ι} {A B : ∀ i, Set (X i)}
    (hdisj : Disjoint (⋂ i ∈ F₁, Function.eval i ⁻¹' A i) (⋂ i ∈ F₂, Function.eval i ⁻¹' B i))
    (hsep : ∀ γ, γ ∈ F₁ → γ ∈ F₂ → Disjoint (A γ) (B γ) →
      AreSetSeparated (zZeroSets (X γ)) (A γ) (B γ)) :
    AreSetSeparated (zZeroSets (∀ i, X i))
      (⋂ i ∈ F₁, Function.eval i ⁻¹' A i) (⋂ i ∈ F₂, Function.eval i ⁻¹' B i) := by
  rcases exists_coord_disjoint_of_iInter_disjoint hdisj with hU | hV | ⟨γ, hγ1, hγ2, hdisj_γ⟩
  · rw [hU, areSetSeparated_iff]
    exact ⟨∅, mem_zZeroSets_iff.mpr empty_isZZeroSet,
      Set.univ, mem_zZeroSets_iff.mpr univ_isZZeroSet, empty_disjoint _,
      Set.Subset.rfl, Set.subset_univ _⟩
  · rw [hV, areSetSeparated_iff]
    exact ⟨Set.univ, mem_zZeroSets_iff.mpr univ_isZZeroSet,
      ∅, mem_zZeroSets_iff.mpr empty_isZZeroSet, disjoint_bot_right,
      Set.subset_univ _, Set.Subset.rfl⟩
  · obtain ⟨U₀, hU₀, V₀, hV₀, hdisjUV₀, hAU₀, hBV₀⟩ := areSetSeparated_iff.mp <|
      hsep γ hγ1 hγ2 hdisj_γ
    obtain ⟨f₁, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hU₀)
    obtain ⟨f₂, rfl⟩ := isZZeroSet_iff.mp (mem_zZeroSets_iff.mp hV₀)
    let g₁ : C(∀ i, X i, ℝ) := ⟨fun x ↦ f₁ (x γ), f₁.continuous.comp (continuous_apply γ)⟩
    let g₂ : C(∀ i, X i, ℝ) := ⟨fun x ↦ f₂ (x γ), f₂.continuous.comp (continuous_apply γ)⟩
    have hpre_int1 : interior g₁.zeroSet = Function.eval γ ⁻¹' interior f₁.zeroSet :=
      ((isOpenMap_eval γ).preimage_interior_eq_interior_preimage
        (continuous_apply γ) f₁.zeroSet).symm
    have hpre_int2 : interior g₂.zeroSet = Function.eval γ ⁻¹' interior f₂.zeroSet :=
      ((isOpenMap_eval γ).preimage_interior_eq_interior_preimage
        (continuous_apply γ) f₂.zeroSet).symm
    rw [areSetSeparated_iff]
    refine ⟨interior g₁.zeroSet, mem_zZeroSets_iff.mpr (isZZeroSet_iff.mpr ⟨g₁, rfl⟩),
      interior g₂.zeroSet, mem_zZeroSets_iff.mpr (isZZeroSet_iff.mpr ⟨g₂, rfl⟩), ?_, ?_, ?_⟩
    · rw [hpre_int1, hpre_int2]; exact hdisjUV₀.preimage (Function.eval γ)
    · rw [hpre_int1]; exact (Set.biInter_subset_of_mem hγ1).trans (Set.preimage_mono hAU₀)
    · rw [hpre_int2]; exact (Set.biInter_subset_of_mem hγ2).trans (Set.preimage_mono hBV₀)

/-- **Proposition 3.16 (1)**: If $\{X_i\}_{i \in I}$ is a family of $WED$-spaces, then the family
$\mathcal{D}$ of elementary open cylinder sets in $\prod_{i \in I} X_i$ is
$Z^\circ(\prod_{i \in I} X_i)$-separated. -/
theorem isFamilySeparated_pi_open_zZeroSets {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] (hwed : ∀ i, IsWEDSpace (X i)) :
    IsFamilySeparated (zZeroSets (∀ i, X i))
      {U : Set (∀ i, X i) | ∃ (F : Finset ι) (A : ∀ i, Set (X i)),
        (∀ i ∈ F, IsOpen (A i)) ∧ U = ⋂ i ∈ F, Function.eval i ⁻¹' A i} := by
  rw [isFamilySeparated_iff]
  rintro _ _ ⟨F₁, A, hA, rfl⟩ ⟨F₂, B, hB, rfl⟩ hdisj
  exact areSetSeparated_pi_of_coord hdisj fun γ hγ1 hγ2 hdisj_γ ↦
    (hwed γ).separated_open (hA γ hγ1) (hB γ hγ2) hdisj_γ

/-- **Proposition 3.16 (2)**: If $\{X_i\}_{i \in I}$ is a family of $WCF$-spaces, then the family
$\mathcal{D}$ of elementary cozero cylinder sets in $\prod_{i \in I} X_i$ is
$Z^\circ(\prod_{i \in I} X_i)$-separated. -/
theorem isFamilySeparated_pi_cozero_zZeroSets {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] (hwcf : ∀ i, IsWCFSpace (X i)) :
    IsFamilySeparated (zZeroSets (∀ i, X i))
      {U : Set (∀ i, X i) | ∃ (F : Finset ι) (A : ∀ i, Set (X i)),
        (∀ i ∈ F, A i ∈ TopologicalSpace.cozeroSets (X i)) ∧
        U = ⋂ i ∈ F, Function.eval i ⁻¹' A i} := by
  rw [isFamilySeparated_iff]
  rintro _ _ ⟨F₁, A, hA, rfl⟩ ⟨F₂, B, hB, rfl⟩ hdisj
  exact areSetSeparated_pi_of_coord hdisj fun γ hγ1 hγ2 hdisj_γ ↦
    (hwcf γ).separated_cozero (hA γ hγ1) (hB γ hγ2) hdisj_γ

end Proposition316

end Papers.arxiv_2509_07830
