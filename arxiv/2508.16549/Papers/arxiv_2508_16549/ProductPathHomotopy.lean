module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjeza Krakulli, Elton Pasku, "A groupoid
   approach to the study of fuzzy topological spaces", arXiv:2508.16549,
   https://arxiv.org/abs/2508.16549v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Subpath
public import Papers.arxiv_2508_16549.FuzzyTopologicalSpaces
public import TauCeti.Topology.Homotopy.Path

import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Product Path Lifts, Openness of Retraction, Path-Connectivity, and Slice Homotopies

This module formalizes the path-lifting, subbasis-retraction, path-connectedness, local
path-connectedness, and free and relative path-homotopy constructions on $(X \times [0, 1),
\iota(\mathcal{T}))$, $(X \times \{0\}, \iota(\mathcal{T}))$, and $(X, \iota_X(\mathcal{T}))$,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_16549.horizontalSection`, `Papers.arxiv_2508_16549.horizontalLift`:
  continuous horizontal slice embeddings $x \mapsto (x, \alpha)$ and horizontal path lifts
  ${}_{\alpha}p : I \to X \times [0, 1)$ of paths $p$ in $X \times \{0\}$.
* `Papers.arxiv_2508_16549.mem_shiftedEvalOpen_of_le`,
  `Papers.arxiv_2508_16549.zero_mem_shiftedEvalOpen_of_mem`,
  `Papers.arxiv_2508_16549.sigmaRetract_image_shiftedEvalOpen`,
  `Papers.arxiv_2508_16549.sigmaRetract_image_sndOpen`,
  `Papers.arxiv_2508_16549.sigmaRetract_image_biInter_shiftedEvalOpen`,
  `Papers.arxiv_2508_16549.sigmaRetract_image_iInter_shiftedEvalOpen`,
  `Papers.arxiv_2508_16549.isOpenMap_sigmaRetract`:
  downward fiber closure of shifted-evaluation open sets, finite-intersection preservation by
  $\sigma$, explicit subbasis image formulas, openness of $\sigma$ restricted to subbasis members,
  and global openness and quotient-map properties of $\sigma : X \times [0, 1) \to X \times \{0\}$.
* `Papers.arxiv_2508_16549.kappa`, `Papers.arxiv_2508_16549.slicePath`,
  `Papers.arxiv_2508_16549.retractSlicePath`, `Papers.arxiv_2508_16549.chiMap`,
  `Papers.arxiv_2508_16549.retractSliceHomotopy`, `Papers.arxiv_2508_16549.chiLeftTrace`,
  `Papers.arxiv_2508_16549.chiRightTrace`, `Papers.arxiv_2508_16549.chiParamTrace`,
  `Papers.arxiv_2508_16549.fiberPath`, `Papers.arxiv_2508_16549.homotopic_chiTrace_conj`,
  `Papers.arxiv_2508_16549.retractSlicePath_symm`,
  `Papers.arxiv_2508_16549.retractSlicePath_trans`,
  `Papers.arxiv_2508_16549.retractSlicePath_concat`, `Papers.arxiv_2508_16549.chainTrans`,
  `Papers.arxiv_2508_16549.retractSlicePath_chainTrans`:
  affine parameter paths $\kappa(s, t)$, slice paths $\gamma_t = (c_t, \gamma)$ and retracted slice
  paths $H \circ \gamma_t$, zero-slice invariance and time-$0$/time-$1$ specializations, free
  homotopies $\chi_{\rho, \kappa(s, t)}$, endpoint traces and vertical fiber paths, subbasis
  convexity along vertical fibers, relative endpoint-homotopy conjugation
  $p^{-1} * (H \circ \rho_s) * q \sim H \circ \rho_t$, and compatibility of $H \circ (-)_t$ with
  path reversal and binary and finite concatenations.
* `Papers.arxiv_2508_16549.locallyPathConnectedSpace_zeroSlice_iff`,
  `Papers.arxiv_2508_16549.locallyPathConnectedSpace_baseSpace_iff`,
  `Papers.arxiv_2508_16549.pathConnectedSpace_zeroSlice_iff`,
  `Papers.arxiv_2508_16549.pathConnectedSpace_baseSpace_iff`:
  equivalences of local path-connectedness and path-connectedness among $X \times \{0\}$, $X$, and
  $X \times [0, 1)$.

## Source correspondence

* Section 3, Lemma 3.1: `horizontalSection`, `horizontalLift`,
  `coe_horizontalLift_zero`, `horizontalLift_zero_eq_map_subtypeVal`.
* Section 3, Lemma 3.2: `sigmaRetract_image_biInter_shiftedEvalOpen`,
  `sigmaRetract_image_iInter_shiftedEvalOpen`.
* Section 3, Lemma 3.3: `mem_shiftedEvalOpen_of_le`,
  `zero_mem_shiftedEvalOpen_of_mem`.
* Section 3, Lemma 3.4: `range_fiberPath_subset_shiftedEvalOpen`,
  `range_fiberPath_subset_sndOpen`.
* Section 3, Lemma 3.5: `sigmaRetract_image_shiftedEvalOpen`,
  `sigmaRetract_image_sndOpen`, `isOpen_sigmaRetract_image_shiftedEvalOpen`,
  `isOpen_sigmaRetract_image_sndOpen`, `isOpenMap_sigmaRetract`,
  `isOpenMap_restrict_shiftedEvalOpen`, `isOpenMap_restrict_sndOpen`.
* Section 3, Proposition 3.1: `locallyPathConnectedSpace_zeroSlice_iff`,
  `locallyPathConnectedSpace_baseSpace_iff`, `pathConnectedSpace_zeroSlice_iff`,
  `pathConnectedSpace_baseSpace_iff`.
* Section 3, Lemma 3.6: `slicePath`, `slicePath_eq_refl_prod`.
* Section 3, Lemma 3.7: `coe_retractSlicePath_of_range_subset_zeroSlice`,
  `retractSlicePath_eq_cast_of_range_subset_zeroSlice`.
* Section 3, Lemma 3.8: `range_retractSlicePath_one_subset_zeroSlice`,
  `codRestrict_retractSlicePath_one`.
* Section 3, Lemma 3.9: `coe_retractSlicePath_zero`,
  `retractSlicePath_zero_eq_cast`.
* Section 3, Lemma 3.10 & Remark 3.1: `kappa`,
  `chiMap`, `chiMap_zero_right`, `chiMap_one_right`, `retractSliceHomotopy`,
  `homotopic_retractSlicePath`, `chiLeftTrace`, `chiRightTrace`, `chiParamTrace`, `fiberPath`,
  `fiberPath_eq_chiLeftTrace`, `coe_fiberPath_snd_mem_Icc`.
* Section 3, Lemma 3.11: `homotopic_chiTrace_conj`,
  `homotopic_chiTrace_conj_assoc`.
* Section 3, Lemma 3.12: `retractSlicePath_symm`.
* Section 3, Lemma 3.13: `retractSlicePath_trans`,
  `retractSlicePath_concat`, `chainTrans`, `retractSlicePath_chainTrans`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16549

open Function Set Topology
open scoped ContinuousMap

/-! ### Horizontal sections and horizontal path lifts -/

section HorizontalLift

variable {X : Type*} (𝒯 : Set (FuzzySubset X))

/-- For fixed `α ∈ [0, 1)`, the horizontal slice map `x ↦ (x, α)` from `(X, ι_X(𝒯))` into
`(X × [0, 1), ι(𝒯))` is continuous. -/
@[expose] def horizontalSection (α : HalfOpenUnit) : C(BaseSpace 𝒯, ProdSpace 𝒯) where
  toFun x := ⟨x.val, α⟩
  continuous_toFun := by
    rw [continuous_into_prodSpace_iff]
    refine ⟨fun T hT γ _ _ ↦ ?_, fun γ _ _ ↦ ?_⟩
    · have hpre : (fun x : BaseSpace 𝒯 ↦ ProdSpace.mk (𝒯 := 𝒯) x.val α) ⁻¹'
          shiftedEvalOpen 𝒯 T γ = baseEvalOpen 𝒯 T (γ + (α : ℝ)) := by
        ext x; simp [lt_sub_iff_add_lt]
      exact hpre ▸ isOpen_baseEvalOpen 𝒯 hT (γ + (α : ℝ))
    · by_cases hγ : γ < (α : ℝ)
      · have hpre : (fun x : BaseSpace 𝒯 ↦ ProdSpace.mk (𝒯 := 𝒯) x.val α) ⁻¹' sndOpen 𝒯 γ =
            Set.univ := by ext x; simp [hγ]
        exact hpre ▸ isOpen_univ
      · have hpre : (fun x : BaseSpace 𝒯 ↦ ProdSpace.mk (𝒯 := 𝒯) x.val α) ⁻¹' sndOpen 𝒯 γ =
            ∅ := by ext x; simp [hγ]
        exact hpre ▸ isOpen_empty

lemma horizontalSection_def (α : HalfOpenUnit) (x : BaseSpace 𝒯) :
    horizontalSection 𝒯 α x = ⟨x.val, α⟩ := rfl
@[simp, grind =] lemma horizontalSection_apply (α : HalfOpenUnit) (x : BaseSpace 𝒯) :
    horizontalSection 𝒯 α x = ⟨x.val, α⟩ := rfl

/-- Reconstructing a point `a ∈ X × {0}` from its first-coordinate projection and height `0`
recovers `(a : ProdSpace 𝒯)`. -/
lemma mk_zeroSliceHomeomorph_zero (a : ZeroSlice 𝒯) :
    (⟨(zeroSliceHomeomorph 𝒯 a).val, 0⟩ : ProdSpace 𝒯) = (a : ProdSpace 𝒯) :=
  ProdSpace.ext rfl (mem_zeroSlice_iff 𝒯 |>.mp a.2).symm

/-- For any path `p` in `X × {0}` and fixed `α ∈ [0, 1)`, the horizontal lift `${}_α p` in
`X × [0, 1)` sending `u ↦ (π₁(p(u)), α)`. -/
@[expose] def horizontalLift {a b : ZeroSlice 𝒯} (p : Path a b) (α : HalfOpenUnit) :
    Path (⟨(zeroSliceHomeomorph 𝒯 a).val, α⟩ : ProdSpace 𝒯)
      ⟨(zeroSliceHomeomorph 𝒯 b).val, α⟩ where
  toFun u := ⟨(zeroSliceHomeomorph 𝒯 (p u)).val, α⟩
  continuous_toFun := by
    exact (horizontalSection 𝒯 α).continuous.comp
      ((zeroSliceHomeomorph 𝒯).continuous.comp p.continuous)
  source' := by simp
  target' := by simp

lemma horizontalLift_def {a b : ZeroSlice 𝒯} (p : Path a b) (α : HalfOpenUnit) (u : unitInterval) :
    horizontalLift 𝒯 p α u = ⟨(zeroSliceHomeomorph 𝒯 (p u)).val, α⟩ := rfl
@[simp, grind =] lemma horizontalLift_apply {a b : ZeroSlice 𝒯} (p : Path a b) (α : HalfOpenUnit)
    (u : unitInterval) : horizontalLift 𝒯 p α u = ⟨(p u).1.fst, α⟩ := rfl
lemma horizontalLift_fst {a b : ZeroSlice 𝒯} (p : Path a b) (α : HalfOpenUnit) (u : unitInterval) :
    (horizontalLift 𝒯 p α u).fst = (p u).1.fst := rfl
lemma horizontalLift_snd {a b : ZeroSlice 𝒯} (p : Path a b) (α : HalfOpenUnit) (u : unitInterval) :
    (horizontalLift 𝒯 p α u).snd = α := rfl

/-- Retracting the horizontal lift `${}_α p` along `σ` at parameter `u` recovers `p u`. -/
lemma sigmaRetract_horizontalLift_apply {a b : ZeroSlice 𝒯} (p : Path a b) (α : HalfOpenUnit)
    (u : unitInterval) : sigmaRetract 𝒯 (horizontalLift 𝒯 p α u) = p u :=
  Subtype.ext (ProdSpace.ext rfl (mem_zeroSlice_iff 𝒯 |>.mp (p u).2).symm)

/-- At height `α = 0`, the underlying function of `horizontalLift 𝒯 p 0` coincides with `p`
composed with the subtype inclusion `ZeroSlice 𝒯 → ProdSpace 𝒯`. -/
@[simp] theorem coe_horizontalLift_zero {a b : ZeroSlice 𝒯} (p : Path a b) :
    (horizontalLift 𝒯 p 0 : unitInterval → ProdSpace 𝒯) = p.map continuous_subtype_val :=
  funext fun u ↦ ProdSpace.ext rfl (mem_zeroSlice_iff 𝒯 |>.mp (p u).2).symm

/-- At height `α = 0`, casting the endpoints of `horizontalLift 𝒯 p 0` yields
`p.map continuous_subtype_val`. -/
theorem horizontalLift_zero_eq_map_subtypeVal {a b : ZeroSlice 𝒯} (p : Path a b) :
    (horizontalLift 𝒯 p 0).cast (mk_zeroSliceHomeomorph_zero 𝒯 a).symm
      (mk_zeroSliceHomeomorph_zero 𝒯 b).symm = p.map continuous_subtype_val :=
  Path.ext (coe_horizontalLift_zero 𝒯 p)

end HorizontalLift

/-! ### Subbasis monotonicity, finite intersections, and openness of `sigmaRetract` -/

section SubbasisRetract

variable {X : Type*} (𝒯 : Set (FuzzySubset X))

/-- Each subbasis set `(T*)⁻¹((γ, 1])` is downward closed in the second coordinate: if
`(y, β) ∈ (T*)⁻¹((γ, 1])` and `0 ≤ β' ≤ β`, then `(y, β') ∈ (T*)⁻¹((γ, 1])`. -/
theorem mem_shiftedEvalOpen_of_le {T : FuzzySubset X} {γ : ℝ} {p : ProdSpace 𝒯}
    (hp : p ∈ shiftedEvalOpen 𝒯 T γ) {β' : HalfOpenUnit} (hβ' : (β' : ℝ) ≤ (p.snd : ℝ)) :
    (⟨p.fst, β'⟩ : ProdSpace 𝒯) ∈ shiftedEvalOpen 𝒯 T γ := by
  rw [mem_shiftedEvalOpen_iff] at hp ⊢; dsimp only; linarith

/-- If `(y, β) ∈ (T*)⁻¹((γ, 1])`, then its zero-slice projection `(y, 0)` also lies in
`(T*)⁻¹((γ, 1])`. -/
theorem zero_mem_shiftedEvalOpen_of_mem {T : FuzzySubset X} {γ : ℝ} {p : ProdSpace 𝒯}
    (hp : p ∈ shiftedEvalOpen 𝒯 T γ) :
    (⟨p.fst, 0⟩ : ProdSpace 𝒯) ∈ shiftedEvalOpen 𝒯 T γ :=
  mem_shiftedEvalOpen_of_le 𝒯 hp p.snd.2.1

/-- The canonical retraction `σ : ProdSpace 𝒯 → ZeroSlice 𝒯` is surjective. -/
theorem sigmaRetract_surjective : Surjective (sigmaRetract 𝒯) :=
  fun q ↦ ⟨q, sigmaRetract_inclusion 𝒯 q⟩

/-- For every fuzzy subset `T` and threshold `γ : ℝ`, the image under `σ` of `(T*)⁻¹((γ, 1])`
equals its intersection with `X × {0}` viewed in `ZeroSlice 𝒯`. -/
@[simp] theorem sigmaRetract_image_shiftedEvalOpen (T : FuzzySubset X) (γ : ℝ) :
    sigmaRetract 𝒯 '' shiftedEvalOpen 𝒯 T γ = Subtype.val ⁻¹' shiftedEvalOpen 𝒯 T γ := by
  ext q; simp only [mem_image, mem_preimage]
  exact ⟨fun ⟨_, hp, hq⟩ ↦ hq ▸ zero_mem_shiftedEvalOpen_of_mem 𝒯 hp,
    fun hq ↦ ⟨q.1, hq, sigmaRetract_inclusion 𝒯 q⟩⟩

/-- For every `γ < 1` (in particular `-1 ≤ γ < 1`), the image under `σ` of `π₂⁻¹((γ, 1])` is the
entire zero slice `X × {0}`. -/
theorem sigmaRetract_image_sndOpen {γ : ℝ} (hγ : γ < 1) :
    sigmaRetract 𝒯 '' sndOpen 𝒯 γ = Set.univ := by
  ext q; simp only [mem_image, mem_univ, iff_true]
  let c : ℝ := (max 0 γ + 1) / 2
  have hm : max 0 γ < 1 := max_lt zero_lt_one hγ
  have hc0 : 0 ≤ c := by dsimp only [c]; linarith [le_max_left (0 : ℝ) γ]
  have hc1 : c < 1 := by dsimp only [c]; linarith
  have hγc : γ < c := by dsimp only [c]; linarith [le_max_right (0 : ℝ) γ]
  exact ⟨⟨q.1.fst, ⟨c, hc0, hc1⟩⟩, hγc,
    Subtype.ext (ProdSpace.ext rfl (mem_zeroSlice_iff 𝒯 |>.mp q.2).symm)⟩

/-- `σ` commutes with finite `Finset`-indexed intersections of shifted-evaluation subbasis sets
`(T_i*)⁻¹((γ_i, 1])`. -/
theorem sigmaRetract_image_biInter_shiftedEvalOpen {ι : Type*} (s : Finset ι)
    (T : ι → FuzzySubset X) (γ : ι → ℝ) :
    sigmaRetract 𝒯 '' (⋂ i ∈ s, shiftedEvalOpen 𝒯 (T i) (γ i)) =
      ⋂ i ∈ s, sigmaRetract 𝒯 '' shiftedEvalOpen 𝒯 (T i) (γ i) := by
  ext q; simp only [sigmaRetract_image_shiftedEvalOpen, mem_image, mem_iInter, mem_preimage]
  exact ⟨fun ⟨_, hp, hq⟩ i hi ↦ hq ▸ zero_mem_shiftedEvalOpen_of_mem 𝒯 (hp i hi),
    fun hq ↦ ⟨q.1, hq, sigmaRetract_inclusion 𝒯 q⟩⟩

/-- `σ` commutes with indexed intersections of shifted-evaluation subbasis sets
`(T_i*)⁻¹((γ_i, 1])`. -/
theorem sigmaRetract_image_iInter_shiftedEvalOpen {ι : Sort*} (T : ι → FuzzySubset X)
    (γ : ι → ℝ) :
    sigmaRetract 𝒯 '' (⋂ i, shiftedEvalOpen 𝒯 (T i) (γ i)) =
      ⋂ i, sigmaRetract 𝒯 '' shiftedEvalOpen 𝒯 (T i) (γ i) := by
  ext q; simp only [sigmaRetract_image_shiftedEvalOpen, mem_image, mem_iInter, mem_preimage]
  exact ⟨fun ⟨_, hp, hq⟩ i ↦ hq ▸ zero_mem_shiftedEvalOpen_of_mem 𝒯 (hp i),
    fun hq ↦ ⟨q.1, hq, sigmaRetract_inclusion 𝒯 q⟩⟩

/-- For every `T ∈ 𝒯` and `γ : ℝ`, `σ '' (T*)⁻¹((γ, 1])` is open in `ZeroSlice 𝒯`. -/
theorem isOpen_sigmaRetract_image_shiftedEvalOpen {T : FuzzySubset X} (hT : T ∈ 𝒯) (γ : ℝ) :
    IsOpen (sigmaRetract 𝒯 '' shiftedEvalOpen 𝒯 T γ) := by
  rw [sigmaRetract_image_shiftedEvalOpen]
  exact (isOpen_shiftedEvalOpen 𝒯 hT γ).preimage continuous_subtype_val

/-- For every `γ < 1`, `σ '' π₂⁻¹((γ, 1])` is open in `ZeroSlice 𝒯`. -/
theorem isOpen_sigmaRetract_image_sndOpen {γ : ℝ} (hγ : γ < 1) :
    IsOpen (sigmaRetract 𝒯 '' sndOpen 𝒯 γ) := by
  rw [sigmaRetract_image_sndOpen 𝒯 hγ]; exact isOpen_univ

private lemma sndOpen_neg_one : sndOpen 𝒯 (-1) = Set.univ := by
  ext p; simp only [mem_sndOpen_iff, mem_univ, iff_true]; linarith [p.snd.2.1]

private lemma sndOpen_inter (δ₁ δ₂ : ℝ) :
    sndOpen 𝒯 δ₁ ∩ sndOpen 𝒯 δ₂ = sndOpen 𝒯 (max δ₁ δ₂) := by
  ext p; simp only [mem_inter_iff, mem_sndOpen_iff, max_lt_iff]

private def prodSubbasis : Set (Set (ProdSpace 𝒯)) :=
  {s | ∃ T ∈ 𝒯, ∃ γ : ℝ, (-1 ≤ γ ∧ γ < 1) ∧ s = shiftedEvalOpen 𝒯 T γ} ∪
    {s | ∃ γ : ℝ, (-1 ≤ γ ∧ γ < 1) ∧ s = sndOpen 𝒯 γ}

private lemma eq_cylinder_of_subset_subbasis {F : Finset (Set (ProdSpace 𝒯))}
    (hF : (F : Set (Set (ProdSpace 𝒯))) ⊆ prodSubbasis 𝒯) :
    ∃ (n : ℕ) (T : Fin n → FuzzySubset X) (γ : Fin n → ℝ) (δ : ℝ),
      (∀ i, T i ∈ 𝒯) ∧ (-1 ≤ δ ∧ δ < 1) ∧
      (⋂ B ∈ F, B) = (⋂ i : Fin n, shiftedEvalOpen 𝒯 (T i) (γ i)) ∩ sndOpen 𝒯 δ := by
  classical
  induction F using Finset.induction with
  | empty =>
    refine ⟨0, Fin.elim0, Fin.elim0, -1, fun i ↦ Fin.elim0 i, ⟨le_rfl, by norm_num⟩, ?_⟩
    simp [sndOpen_neg_one 𝒯]
  | @insert B F _ ih =>
    have hB : B ∈ prodSubbasis 𝒯 := hF (Finset.mem_coe.mpr (Finset.mem_insert_self B F))
    have hF' : (F : Set (Set (ProdSpace 𝒯))) ⊆ prodSubbasis 𝒯 :=
      fun s hs ↦ hF (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hs))
    obtain ⟨n, T, γ, δ, hT, ⟨hδ_lo, hδ_hi⟩, hEq⟩ := ih hF'
    rcases hB with ⟨T₀, hT₀, γ₀, _, rfl⟩ | ⟨δ₀, ⟨hδ₀_lo, hδ₀_hi⟩, rfl⟩
    · let T' : Fin (n + 1) → FuzzySubset X := @Fin.cons n (fun _ ↦ FuzzySubset X) T₀ T
      let γ' : Fin (n + 1) → ℝ := @Fin.cons n (fun _ ↦ ℝ) γ₀ γ
      refine ⟨n + 1, T', γ', δ, Fin.cases hT₀ hT, ⟨hδ_lo, hδ_hi⟩, ?_⟩
      have hcons : (⋂ i : Fin (n + 1), shiftedEvalOpen 𝒯 (T' i) (γ' i)) =
          shiftedEvalOpen 𝒯 T₀ γ₀ ∩ ⋂ i : Fin n, shiftedEvalOpen 𝒯 (T i) (γ i) := by
        ext p; simp [T', γ', Fin.forall_fin_succ]
      rw [Finset.set_biInter_insert, hEq, hcons, Set.inter_assoc]
    · refine ⟨n, T, γ, max δ₀ δ, hT, ⟨hδ₀_lo.trans (le_max_left _ _), max_lt hδ₀_hi hδ_hi⟩, ?_⟩
      rw [Finset.set_biInter_insert, hEq, ← sndOpen_inter 𝒯 δ₀ δ]
      ext p; simp only [mem_inter_iff]; tauto

private lemma exists_cylinder_subset_of_isOpen {U : Set (ProdSpace 𝒯)} (hU : IsOpen U)
    {p : ProdSpace 𝒯} (hpU : p ∈ U) :
    ∃ (n : ℕ) (T : Fin n → FuzzySubset X) (γ : Fin n → ℝ) (δ : ℝ),
      (∀ i, T i ∈ 𝒯) ∧ (-1 ≤ δ ∧ δ < 1) ∧
      p ∈ (⋂ i : Fin n, shiftedEvalOpen 𝒯 (T i) (γ i)) ∩ sndOpen 𝒯 δ ∧
      (⋂ i : Fin n, shiftedEvalOpen 𝒯 (T i) (γ i)) ∩ sndOpen 𝒯 δ ⊆ U := by
  have hbasis : TopologicalSpace.IsTopologicalBasis ((fun f ↦ ⋂₀ f) ''
      {f | f.Finite ∧ f ⊆ prodSubbasis 𝒯}) :=
    TopologicalSpace.isTopologicalBasis_of_subbasis
      (instTopologicalSpaceProdSpace_eq_generateFrom 𝒯)
  obtain ⟨_, ⟨f, ⟨hf_fin, hf_sub⟩, rfl⟩, hpC₀, hC₀U⟩ :=
    TopologicalSpace.IsTopologicalBasis.mem_nhds_iff hbasis |>.mp (hU.mem_nhds hpU)
  let F : Finset (Set (ProdSpace 𝒯)) := hf_fin.toFinset
  have hF_sub : (F : Set (Set (ProdSpace 𝒯))) ⊆ prodSubbasis 𝒯 := by
    simpa only [F, Finite.coe_toFinset] using hf_sub
  have hC₀_eq : ⋂₀ f = ⋂ B ∈ F, B := by rw [sInter_eq_biInter]; ext z; simp [F]
  obtain ⟨n, T, γ, δ, hT, hδ, hCyl⟩ := eq_cylinder_of_subset_subbasis 𝒯 hF_sub
  exact ⟨n, T, γ, δ, hT, hδ, hCyl ▸ hC₀_eq ▸ hpC₀, hCyl ▸ hC₀_eq ▸ hC₀U⟩

private lemma sigmaRetract_image_cylinder {n : ℕ} (T : Fin n → FuzzySubset X) (γ : Fin n → ℝ)
    {δ : ℝ} (hδ : δ < 1) :
    sigmaRetract 𝒯 '' ((⋂ i : Fin n, shiftedEvalOpen 𝒯 (T i) (γ i)) ∩ sndOpen 𝒯 δ) =
      ⋂ i : Fin n, Subtype.val ⁻¹' shiftedEvalOpen 𝒯 (T i) (γ i + max 0 δ) := by
  ext q
  simp only [mem_image, mem_inter_iff, mem_iInter, mem_shiftedEvalOpen_iff, mem_sndOpen_iff,
    mem_preimage]
  refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨p, ⟨hpT, hpδ⟩, rfl⟩ i
    have hi := hpT i
    have hm : max 0 δ ≤ (p.snd : ℝ) := max_le p.snd.2.1 hpδ.le
    change γ i + max 0 δ < (T i p.fst : ℝ) - 0; linarith
  · have hq0 : q.1.snd = 0 := mem_zeroSlice_iff 𝒯 |>.mp q.2
    by_cases hδ0 : δ < 0
    · have hmax : max 0 δ = 0 := max_eq_left hδ0.le
      refine ⟨q.1, ⟨fun i ↦ ?_, ?_⟩, sigmaRetract_inclusion 𝒯 q⟩
      · have hi := hq i; rwa [hmax, add_zero] at hi
      · simpa only [hq0, coe_zero_halfOpenUnit] using hδ0
    · push Not at hδ0
      have hmax : max 0 δ = δ := max_eq_right hδ0
      cases n with
      | zero =>
        let α : HalfOpenUnit := ⟨(δ + 1) / 2, by linarith, by linarith⟩
        refine ⟨⟨q.1.fst, α⟩, ⟨fun i ↦ Fin.elim0 i, ?_⟩,
          Subtype.ext (ProdSpace.ext rfl hq0.symm)⟩
        change δ < (δ + 1) / 2; linarith
      | succ m =>
        have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty := Finset.univ_nonempty
        let bound : ℝ :=
          min 1 ((Finset.univ : Finset (Fin (m + 1))).inf' hne fun i ↦ (T i q.1.fst : ℝ) - γ i)
        have hδ_lt_bound : δ < bound := by
          refine lt_min hδ ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ ?_)
          have hi : γ i + max 0 δ < (T i q.1.fst : ℝ) - (q.1.snd : ℝ) := hq i
          rw [hmax, hq0, coe_zero_halfOpenUnit, sub_zero] at hi; linarith
        have hbound_le : bound ≤ 1 := min_le_left _ _
        let c : ℝ := (δ + bound) / 2
        let α : HalfOpenUnit := ⟨c, by dsimp [c]; linarith, by dsimp [c]; linarith⟩
        refine ⟨⟨q.1.fst, α⟩, ⟨fun i ↦ ?_, ?_⟩, Subtype.ext (ProdSpace.ext rfl hq0.symm)⟩
        · have h_inf : bound ≤ (T i q.1.fst : ℝ) - γ i :=
            (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
          change γ i < (T i q.1.fst : ℝ) - c; dsimp only [c]; linarith
        · change δ < c; dsimp only [c]; linarith

/-- The canonical retraction `σ : ProdSpace 𝒯 → ZeroSlice 𝒯` is globally an open map. -/
theorem isOpenMap_sigmaRetract : IsOpenMap (sigmaRetract 𝒯) := by
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro q ⟨p, hpU, rfl⟩
  obtain ⟨n, T, γ, δ, hT, ⟨_, hδ_hi⟩, hpcyl, hcylU⟩ := exists_cylinder_subset_of_isOpen 𝒯 hU hpU
  refine ⟨sigmaRetract 𝒯 '' ((⋂ i : Fin n, shiftedEvalOpen 𝒯 (T i) (γ i)) ∩ sndOpen 𝒯 δ),
    image_mono hcylU, ?_, ⟨p, hpcyl, rfl⟩⟩
  rw [sigmaRetract_image_cylinder 𝒯 T γ hδ_hi]
  exact isOpen_iInter_of_finite fun i ↦
    (isOpen_shiftedEvalOpen 𝒯 (hT i) (γ i + max 0 δ)).preimage continuous_subtype_val

/-- The canonical retraction `σ : ProdSpace 𝒯 → ZeroSlice 𝒯` is an open quotient map. -/
theorem isQuotientMap_sigmaRetract : IsQuotientMap (sigmaRetract 𝒯) :=
  (isOpenMap_sigmaRetract 𝒯).isQuotientMap (sigmaRetract 𝒯).continuous
    (sigmaRetract_surjective 𝒯)

/-- For every `T ∈ 𝒯` and `γ : ℝ`, the restriction of `σ` to `(T*)⁻¹((γ, 1])` is an open map. -/
theorem isOpenMap_restrict_shiftedEvalOpen {T : FuzzySubset X} (hT : T ∈ 𝒯) (γ : ℝ) :
    IsOpenMap ((shiftedEvalOpen 𝒯 T γ).domRestrict (sigmaRetract 𝒯)) :=
  (isOpenMap_sigmaRetract 𝒯).comp
    (isOpen_shiftedEvalOpen 𝒯 hT γ).isOpenEmbedding_subtypeVal.isOpenMap

/-- For every `γ : ℝ`, the restriction of `σ` to `π₂⁻¹((γ, 1])` is an open map. -/
theorem isOpenMap_restrict_sndOpen (γ : ℝ) :
    IsOpenMap ((sndOpen 𝒯 γ).domRestrict (sigmaRetract 𝒯)) :=
  (isOpenMap_sigmaRetract 𝒯).comp (isOpen_sndOpen 𝒯 γ).isOpenEmbedding_subtypeVal.isOpenMap

end SubbasisRetract

/-! ### Affine interval paths, slice paths, free homotopies, fiber paths, and relative homotopies -/

section AffineKappa

/-- For `s, t, x ∈ [0, 1]`, the affine interpolation `(t - s) x + s` lies between `min s t` and
`max s t`. -/
lemma affine_mem_Icc_min_max (s t x : unitInterval) :
    ((t : ℝ) - (s : ℝ)) * (x : ℝ) + (s : ℝ) ∈
      Set.Icc (min (s : ℝ) (t : ℝ)) (max (s : ℝ) (t : ℝ)) := by
  rcases le_total (s : ℝ) (t : ℝ) with hst | hts
  · rw [min_eq_left hst, max_eq_right hst]; exact ⟨by nlinarith [x.2.1], by nlinarith [x.2.2]⟩
  · rw [min_eq_right hts, max_eq_left hts]; exact ⟨by nlinarith [x.2.2], by nlinarith [x.2.1]⟩

/-- Affine path `κ(s, t) : I → I` from `s` to `t` in `[0, 1]`, given by `x ↦ (t - s) x + s`. -/
@[expose] def kappa (s t : unitInterval) : Path s t where
  toFun x := ⟨((t : ℝ) - (s : ℝ)) * (x : ℝ) + (s : ℝ), by
    have h := affine_mem_Icc_min_max s t x
    exact ⟨(le_min s.2.1 t.2.1).trans h.1, h.2.trans (max_le s.2.2 t.2.2)⟩⟩
  continuous_toFun := by fun_prop
  source' := by ext; simp
  target' := by ext; simp

lemma kappa_def (s t x : unitInterval) :
    (kappa s t x : ℝ) = ((t : ℝ) - (s : ℝ)) * (x : ℝ) + (s : ℝ) := rfl
@[simp, grind =] lemma coe_kappa_apply (s t x : unitInterval) :
    (kappa s t x : ℝ) = ((t : ℝ) - (s : ℝ)) * (x : ℝ) + (s : ℝ) := rfl

/-- When `s = t`, `κ(s, s)` is the constant path at `s`. -/
@[simp] theorem kappa_refl (s : unitInterval) : kappa s s = Path.refl s := by ext x; simp

/-- Reversing `κ(t, s)` yields `κ(s, t)`. -/
@[simp] theorem kappa_symm (s t : unitInterval) : (kappa t s).symm = kappa s t := by
  ext x; simp only [Path.symm_apply, comp_apply, coe_kappa_apply, unitInterval.coe_symm_eq]; ring

/-- Every value of `κ(s, t)` lies in `[min s t, max s t]`. -/
theorem coe_kappa_mem_Icc (s t x : unitInterval) :
    (kappa s t x : ℝ) ∈ Set.Icc (min (s : ℝ) (t : ℝ)) (max (s : ℝ) (t : ℝ)) :=
  affine_mem_Icc_min_max s t x

end AffineKappa

section SlicePath

variable {X : Type*} {𝒯 : Set (FuzzySubset X)}

/-- Given a path `γ : Path p q` in `ProdSpace 𝒯` and fixed `t ∈ [0, 1]`, the horizontal slice
path `γ_t : Path (t, p) (t, q)` in `I × ProdSpace 𝒯` sending `s ↦ (t, γ s)`. -/
@[expose] def slicePath {p q : ProdSpace 𝒯} (γ : Path p q) (t : unitInterval) :
    Path (t, p) (t, q) where
  toFun s := (t, γ s)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

lemma slicePath_def {p q : ProdSpace 𝒯} (γ : Path p q) (t s : unitInterval) :
    slicePath γ t s = (t, γ s) := rfl
@[simp, grind =] lemma slicePath_apply {p q : ProdSpace 𝒯} (γ : Path p q) (t s : unitInterval) :
    slicePath γ t s = (t, γ s) := rfl

/-- The slice path `γ_t` equals the product path `(c_t, γ)` of the constant path at `t` with `γ`. -/
theorem slicePath_eq_refl_prod {p q : ProdSpace 𝒯} (γ : Path p q) (t : unitInterval) :
    slicePath γ t = (Path.refl t).prod γ := by ext s <;> rfl

end SlicePath

section SliceAndHomotopy

variable {X : Type*} (𝒯 : Set (FuzzySubset X))

/-- The retracted slice path `H ∘ γ_t` in `ProdSpace 𝒯` obtained by composing `slicePath γ t`
with the deformation retraction homotopy `retractHomotopy 𝒯`. -/
@[expose] noncomputable def retractSlicePath {p q : ProdSpace 𝒯} (γ : Path p q) (t : unitInterval) :
    Path (retractHomotopy 𝒯 (t, p)) (retractHomotopy 𝒯 (t, q)) :=
  (slicePath γ t).map (retractHomotopy 𝒯).continuous

lemma retractSlicePath_def {p q : ProdSpace 𝒯} (γ : Path p q) (t : unitInterval) :
    retractSlicePath 𝒯 γ t = (slicePath γ t).map (retractHomotopy 𝒯).continuous := rfl
@[simp, grind =] lemma retractSlicePath_apply {p q : ProdSpace 𝒯} (γ : Path p q)
    (t s : unitInterval) : retractSlicePath 𝒯 γ t s = retractHomotopy 𝒯 (t, γ s) := rfl
@[simp] lemma retractSlicePath_refl (p : ProdSpace 𝒯) (t : unitInterval) :
    retractSlicePath 𝒯 (Path.refl p) t = Path.refl (retractHomotopy 𝒯 (t, p)) :=
  Path.ext (funext fun s ↦ retractSlicePath_apply 𝒯 (Path.refl p) t s)

/-- Endpoint-relative path homotopy is preserved under `retractSlicePath 𝒯 · t`. -/
theorem retractSlicePath_homotopic {p q : ProdSpace 𝒯} {γ δ : Path p q} (h : γ.Homotopic δ)
    (t : unitInterval) :
    (retractSlicePath 𝒯 γ t).Homotopic (retractSlicePath 𝒯 δ t) := by
  have hprod : (slicePath γ t).Homotopic (slicePath δ t) := by
    rw [slicePath_eq_refl_prod, slicePath_eq_refl_prod]
    exact ⟨Path.Homotopic.prodHomotopy (.refl _) h.some⟩
  exact hprod.map (retractHomotopy 𝒯)

/-- If `γ` takes values in `X × {0}`, then `H ∘ γ_t` agrees pointwise with `γ` for every `t ∈ I`. -/
theorem coe_retractSlicePath_of_range_subset_zeroSlice {p q : ProdSpace 𝒯} {γ : Path p q}
    (hγ : Set.range γ ⊆ ZeroSlice 𝒯) (t : unitInterval) :
    (retractSlicePath 𝒯 γ t : unitInterval → ProdSpace 𝒯) = γ :=
  funext fun s ↦ retractHomotopy_of_mem_zeroSlice 𝒯 t (hγ ⟨s, rfl⟩)

/-- Path-level formulation of zero-slice invariance: when `Set.range γ ⊆ ZeroSlice 𝒯`,
`retractSlicePath 𝒯 γ t` equals `γ` cast along its fixed endpoints. -/
theorem retractSlicePath_eq_cast_of_range_subset_zeroSlice {p q : ProdSpace 𝒯} {γ : Path p q}
    (hγ : Set.range γ ⊆ ZeroSlice 𝒯) (t : unitInterval) :
    retractSlicePath 𝒯 γ t =
      γ.cast (retractHomotopy_of_mem_zeroSlice 𝒯 t (γ.source ▸ hγ ⟨0, rfl⟩))
        (retractHomotopy_of_mem_zeroSlice 𝒯 t (γ.target ▸ hγ ⟨1, rfl⟩)) :=
  Path.ext (coe_retractSlicePath_of_range_subset_zeroSlice 𝒯 hγ t)

/-- At `t = 1`, the image of `H ∘ γ_1` lies entirely inside `X × {0}`. -/
theorem range_retractSlicePath_one_subset_zeroSlice {p q : ProdSpace 𝒯} (γ : Path p q) :
    Set.range (retractSlicePath 𝒯 γ 1) ⊆ ZeroSlice 𝒯 := by rintro _ ⟨s, rfl⟩; simp

/-- Corestricting `H ∘ γ_1` to `ZeroSlice 𝒯` yields the retracted path `σ ∘ γ`. -/
theorem codRestrict_retractSlicePath_one {p q : ProdSpace 𝒯} (γ : Path p q) :
    Path.codRestrict
      ((retractSlicePath 𝒯 γ 1).cast
        (coe_sigmaRetract_eq_retractHomotopy_one 𝒯 p)
        (coe_sigmaRetract_eq_retractHomotopy_one 𝒯 q))
      (fun s ↦ by rw [Path.cast_coe]; exact retractHomotopy_one_mem_zeroSlice 𝒯 (γ s)) =
      γ.map (sigmaRetract 𝒯).continuous := by
  apply Path.ext; funext s; apply Subtype.ext
  rw [Path.codRestrict_coe, Path.cast_coe, retractSlicePath_apply]; simp

/-- At `t = 0`, `H ∘ γ_0` agrees pointwise with `γ`. -/
@[simp] theorem coe_retractSlicePath_zero {p q : ProdSpace 𝒯} (γ : Path p q) :
    (retractSlicePath 𝒯 γ 0 : unitInterval → ProdSpace 𝒯) = γ := by funext s; simp

/-- Path-level formulation at `t = 0`: `retractSlicePath 𝒯 γ 0` equals `γ` cast along
`H(0, ·) = id`. -/
theorem retractSlicePath_zero_eq_cast {p q : ProdSpace 𝒯} (γ : Path p q) :
    retractSlicePath 𝒯 γ 0 = γ.cast (retractHomotopy_zero 𝒯 p) (retractHomotopy_zero 𝒯 q) :=
  Path.ext (coe_retractSlicePath_zero 𝒯 γ)

/-- The continuous two-parameter map `χ_{ρ, κ(s, t)} : I × I → X × [0, 1)` sending
`(η, x) ↦ H(κ(s, t)(x), ρ(η))`. -/
@[expose] noncomputable def chiMap {p q : ProdSpace 𝒯} (ρ : Path p q) (s t : unitInterval) :
    C(unitInterval × unitInterval, ProdSpace 𝒯) where
  toFun w := retractHomotopy 𝒯 (kappa s t w.2, ρ w.1)
  continuous_toFun := by
    exact (retractHomotopy 𝒯).continuous.comp
      (((kappa s t).continuous.comp continuous_snd).prodMk (ρ.continuous.comp continuous_fst))

lemma chiMap_def {p q : ProdSpace 𝒯} (ρ : Path p q) (s t η x : unitInterval) :
    chiMap 𝒯 ρ s t (η, x) = retractHomotopy 𝒯 (kappa s t x, ρ η) := rfl
@[simp, grind =] lemma chiMap_apply {p q : ProdSpace 𝒯} (ρ : Path p q) (s t η x : unitInterval) :
    chiMap 𝒯 ρ s t (η, x) = retractHomotopy 𝒯 (kappa s t x, ρ η) := rfl

/-- Evaluating `χ_{ρ, κ(s, t)}` at `x = 0` yields `H ∘ ρ_s`. -/
theorem chiMap_zero_right {p q : ProdSpace 𝒯} (ρ : Path p q) (s t η : unitInterval) :
    chiMap 𝒯 ρ s t (η, 0) = retractSlicePath 𝒯 ρ s η := by simp

/-- Evaluating `χ_{ρ, κ(s, t)}` at `x = 1` yields `H ∘ ρ_t`. -/
theorem chiMap_one_right {p q : ProdSpace 𝒯} (ρ : Path p q) (s t η : unitInterval) :
    chiMap 𝒯 ρ s t (η, 1) = retractSlicePath 𝒯 ρ t η := by simp

/-- Free homotopy from `H ∘ ρ_s` to `H ∘ ρ_t` induced by `(x, η) ↦ χ_{ρ, κ(s, t)}(η, x)`. -/
@[expose] noncomputable def retractSliceHomotopy {p q : ProdSpace 𝒯} (ρ : Path p q)
    (s t : unitInterval) :
    (retractSlicePath 𝒯 ρ s).toContinuousMap.Homotopy
      (retractSlicePath 𝒯 ρ t).toContinuousMap where
  toFun w := chiMap 𝒯 ρ s t (w.2, w.1)
  continuous_toFun := by
    exact (chiMap 𝒯 ρ s t).continuous.comp (continuous_snd.prodMk continuous_fst)
  map_zero_left η := by simp
  map_one_left η := by simp

@[simp, grind =] lemma retractSliceHomotopy_apply {p q : ProdSpace 𝒯} (ρ : Path p q)
    (s t x η : unitInterval) : retractSliceHomotopy 𝒯 ρ s t (x, η) = chiMap 𝒯 ρ s t (η, x) := rfl

/-- For every path `ρ` in `ProdSpace 𝒯` and all `s, t ∈ I`, `H ∘ ρ_s` and `H ∘ ρ_t` are freely
homotopic in `ProdSpace 𝒯`. -/
theorem homotopic_retractSlicePath {p q : ProdSpace 𝒯} (ρ : Path p q) (s t : unitInterval) :
    (retractSlicePath 𝒯 ρ s).toContinuousMap.Homotopic
      (retractSlicePath 𝒯 ρ t).toContinuousMap :=
  ⟨retractSliceHomotopy 𝒯 ρ s t⟩

/-- Cross-sectional trace path `x ↦ χ_{ρ, κ(s, t)}(η, x)` at a fixed parameter `η ∈ I`, joining
`(H ∘ ρ_s)(η)` to `(H ∘ ρ_t)(η)`. -/
@[expose] noncomputable def chiParamTrace {p q : ProdSpace 𝒯} (ρ : Path p q)
    (s t η : unitInterval) :
    Path (retractSlicePath 𝒯 ρ s η) (retractSlicePath 𝒯 ρ t η) where
  toFun x := chiMap 𝒯 ρ s t (η, x)
  continuous_toFun := by
    exact (chiMap 𝒯 ρ s t).continuous.comp (continuous_const.prodMk continuous_id)
  source' := by simp
  target' := by simp

@[simp, grind =] lemma chiParamTrace_apply {p q : ProdSpace 𝒯} (ρ : Path p q)
    (s t η x : unitInterval) :
    chiParamTrace 𝒯 ρ s t η x = retractHomotopy 𝒯 (kappa s t x, ρ η) := rfl

/-- Left endpoint trace path `p(x) = χ_{ρ, κ(s, t)}(0, x)` joining `H(s, ρ(0))` to `H(t, ρ(0))`. -/
@[expose] noncomputable def chiLeftTrace {p q : ProdSpace 𝒯} (ρ : Path p q) (s t : unitInterval) :
    Path (retractHomotopy 𝒯 (s, p)) (retractHomotopy 𝒯 (t, p)) where
  toFun x := chiMap 𝒯 ρ s t (0, x)
  continuous_toFun := by
    exact (chiMap 𝒯 ρ s t).continuous.comp (continuous_const.prodMk continuous_id)
  source' := by simp
  target' := by simp

lemma chiLeftTrace_def {p q : ProdSpace 𝒯} (ρ : Path p q) (s t x : unitInterval) :
    chiLeftTrace 𝒯 ρ s t x = chiMap 𝒯 ρ s t (0, x) := rfl
@[simp, grind =] lemma chiLeftTrace_apply {p q : ProdSpace 𝒯} (ρ : Path p q)
    (s t x : unitInterval) : chiLeftTrace 𝒯 ρ s t x = retractHomotopy 𝒯 (kappa s t x, p) := by
  simp [chiLeftTrace]

/-- Right endpoint trace path `q(x) = χ_{ρ, κ(s, t)}(1, x)` joining `H(s, ρ(1))` to
`H(t, ρ(1))`. -/
@[expose] noncomputable def chiRightTrace {p q : ProdSpace 𝒯} (ρ : Path p q) (s t : unitInterval) :
    Path (retractHomotopy 𝒯 (s, q)) (retractHomotopy 𝒯 (t, q)) where
  toFun x := chiMap 𝒯 ρ s t (1, x)
  continuous_toFun := by
    exact (chiMap 𝒯 ρ s t).continuous.comp (continuous_const.prodMk continuous_id)
  source' := by simp
  target' := by simp

lemma chiRightTrace_def {p q : ProdSpace 𝒯} (ρ : Path p q) (s t x : unitInterval) :
    chiRightTrace 𝒯 ρ s t x = chiMap 𝒯 ρ s t (1, x) := rfl
@[simp, grind =] lemma chiRightTrace_apply {p q : ProdSpace 𝒯} (ρ : Path p q)
    (s t x : unitInterval) : chiRightTrace 𝒯 ρ s t x = retractHomotopy 𝒯 (kappa s t x, q) := by
  simp [chiRightTrace]

/-- Convex combination `(1 - u) α + u β` of two coordinates in `[0, 1)` stays in
`[min α β, max α β]`. -/
lemma convex_halfOpenUnit_mem_Icc (α β : HalfOpenUnit) (u : unitInterval) :
    (1 - (u : ℝ)) * (α : ℝ) + (u : ℝ) * (β : ℝ) ∈
      Set.Icc (min (α : ℝ) (β : ℝ)) (max (α : ℝ) (β : ℝ)) := by
  rcases le_total (α : ℝ) (β : ℝ) with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨by nlinarith [u.2.1, u.2.2], by nlinarith [u.2.1, u.2.2]⟩
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨by nlinarith [u.2.1, u.2.2], by nlinarith [u.2.1, u.2.2]⟩

/-- Vertical fiber path in `ProdSpace 𝒯` connecting `(y, α)` to `(y, β)` via
`u ↦ (y, (1 - u) α + u β)`. -/
@[expose] noncomputable def fiberPath (y : X) (α β : HalfOpenUnit) :
    Path (⟨y, α⟩ : ProdSpace 𝒯) ⟨y, β⟩ where
  toFun u := ⟨y, ⟨(1 - (u : ℝ)) * (α : ℝ) + (u : ℝ) * (β : ℝ), by
    have h := convex_halfOpenUnit_mem_Icc α β u
    exact ⟨(le_min α.2.1 β.2.1).trans h.1, h.2.trans_lt (max_lt α.2.2 β.2.2)⟩⟩⟩
  continuous_toFun := by
    rw [continuous_into_prodSpace_iff]
    refine ⟨fun T _ γ _ _ ↦ ?_, fun γ _ _ ↦ ?_⟩
    · change IsOpen {u : unitInterval |
        γ < (T y : ℝ) - ((1 - (u : ℝ)) * (α : ℝ) + (u : ℝ) * (β : ℝ))}
      exact isOpen_lt continuous_const (by fun_prop)
    · change IsOpen {u : unitInterval | γ < (1 - (u : ℝ)) * (α : ℝ) + (u : ℝ) * (β : ℝ)}
      exact isOpen_lt continuous_const (by fun_prop)
  source' := by ext <;> simp
  target' := by ext <;> simp

lemma fiberPath_def (y : X) (α β : HalfOpenUnit) (u : unitInterval) :
    (fiberPath 𝒯 y α β u).fst = y ∧
      ((fiberPath 𝒯 y α β u).snd : ℝ) = (1 - (u : ℝ)) * (α : ℝ) + (u : ℝ) * (β : ℝ) :=
  ⟨rfl, rfl⟩
@[simp] lemma fiberPath_fst (y : X) (α β : HalfOpenUnit) (u : unitInterval) :
    (fiberPath 𝒯 y α β u).fst = y := rfl
@[simp] lemma coe_fiberPath_snd (y : X) (α β : HalfOpenUnit) (u : unitInterval) :
    ((fiberPath 𝒯 y α β u).snd : ℝ) = (1 - (u : ℝ)) * (α : ℝ) + (u : ℝ) * (β : ℝ) := rfl

/-- Reversing `fiberPath 𝒯 y α β` swaps its vertical endpoints `α` and `β`. -/
@[simp] theorem fiberPath_symm (y : X) (α β : HalfOpenUnit) :
    (fiberPath 𝒯 y α β).symm = fiberPath 𝒯 y β α := by
  ext u
  · rfl
  · simp only [Path.symm_apply, comp_apply, coe_fiberPath_snd, unitInterval.coe_symm_eq]; ring

lemma sigmaRetract_fiberPath_apply (y : X) (α β : HalfOpenUnit) (u : unitInterval) :
    sigmaRetract 𝒯 (fiberPath 𝒯 y α β u) = ⟨⟨y, 0⟩, rfl⟩ := rfl

/-- The second coordinate of `fiberPath 𝒯 y α β u` lies in `[min α β, max α β]`. -/
theorem coe_fiberPath_snd_mem_Icc (y : X) (α β : HalfOpenUnit) (u : unitInterval) :
    ((fiberPath 𝒯 y α β u).snd : ℝ) ∈ Set.Icc (min (α : ℝ) (β : ℝ)) (max (α : ℝ) (β : ℝ)) :=
  convex_halfOpenUnit_mem_Icc α β u

/-- Normalized deformation parameter `1 - α / max α β ∈ [0, 1]` (or `0` when `max α β = 0`)
realizing `fiberPath 𝒯 y α β` as `chiLeftTrace` of the constant path at `(y, max α β)`. -/
noncomputable def fiberScaleParam (α M : HalfOpenUnit) (hαM : α ≤ M) : unitInterval :=
  @dite _ ((M : ℝ) = 0) (Classical.propDecidable _)
    (fun _ ↦ 0)
    (fun hM ↦ ⟨1 - (α : ℝ) / (M : ℝ), by
      have hM_pos : 0 < (M : ℝ) := lt_of_le_of_ne M.2.1 (Ne.symm hM)
      have hle : (α : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hαM
      linarith, by
      have hdiv : 0 ≤ (α : ℝ) / (M : ℝ) := div_nonneg α.2.1 M.2.1
      linarith⟩)

/-- Evaluating `retractHomotopy 𝒯` at `fiberScaleParam α M hαM` scales `(y, M)` to `(y, α)`. -/
lemma retractHomotopy_fiberScaleParam (y : X) (α M : HalfOpenUnit) (hαM : α ≤ M) :
    retractHomotopy 𝒯 (fiberScaleParam α M hαM, ⟨y, M⟩) = ⟨y, α⟩ := by
  ext
  · rfl
  · simp only [coe_retractHomotopy_snd, fiberScaleParam]
    split_ifs with hM
    · have hα0 : (α : ℝ) = 0 := le_antisymm (le_trans hαM (le_of_eq hM)) α.2.1
      simp [hM, hα0]
    · dsimp only; field_simp [hM]; ring

/-- Every vertical fiber path `fiberPath 𝒯 y α β` arises as `chiLeftTrace` applied to the constant
path at `(y, max α β)` between parameters `fiberScaleParam α (max α β)` and
`fiberScaleParam β (max α β)`. -/
theorem fiberPath_eq_chiLeftTrace (y : X) (α β : HalfOpenUnit) :
    fiberPath 𝒯 y α β =
      (chiLeftTrace 𝒯 (Path.refl (⟨y, max α β⟩ : ProdSpace 𝒯))
        (fiberScaleParam α (max α β) (le_max_left α β))
        (fiberScaleParam β (max α β) (le_max_right α β))).cast
        (retractHomotopy_fiberScaleParam 𝒯 y α (max α β) (le_max_left α β)).symm
        (retractHomotopy_fiberScaleParam 𝒯 y β (max α β) (le_max_right α β)).symm := by
  apply Path.ext; funext u
  rw [Path.cast_coe, chiLeftTrace_apply]
  ext
  · rfl
  · rw [coe_fiberPath_snd, coe_retractHomotopy_snd, coe_kappa_apply]
    dsimp only [fiberScaleParam]
    split_ifs with hM
    · have hM' : ((max α β : HalfOpenUnit) : ℝ) = 0 := hM
      have hle_α : (α : ℝ) ≤ ((max α β : HalfOpenUnit) : ℝ) := le_max_left α β
      have hle_β : (β : ℝ) ≤ ((max α β : HalfOpenUnit) : ℝ) := le_max_right α β
      have hα0 : (α : ℝ) = 0 := le_antisymm (hle_α.trans_eq hM') α.2.1
      have hβ0 : (β : ℝ) = 0 := le_antisymm (hle_β.trans_eq hM') β.2.1
      simp [hM', hα0, hβ0]
    · dsimp only; field_simp [hM]; ring

/-- If `(y, β₁)` and `(y, β₂)` belong to `(T*)⁻¹((γ, 1])`, then the vertical fiber path between
them stays inside `(T*)⁻¹((γ, 1])`. -/
theorem range_fiberPath_subset_shiftedEvalOpen {T : FuzzySubset X} {γ : ℝ} {y : X}
    {β₁ β₂ : HalfOpenUnit}
    (h₁ : (⟨y, β₁⟩ : ProdSpace 𝒯) ∈ shiftedEvalOpen 𝒯 T γ)
    (h₂ : (⟨y, β₂⟩ : ProdSpace 𝒯) ∈ shiftedEvalOpen 𝒯 T γ) :
    Set.range (fiberPath 𝒯 y β₁ β₂) ⊆ shiftedEvalOpen 𝒯 T γ := by
  rintro _ ⟨u, rfl⟩
  have hub := (coe_fiberPath_snd_mem_Icc 𝒯 y β₁ β₂ u).2
  rcases le_total (β₁ : ℝ) (β₂ : ℝ) with hle | hge
  · rw [max_eq_right hle] at hub; exact mem_shiftedEvalOpen_of_le 𝒯 h₂ hub
  · rw [max_eq_left hge] at hub; exact mem_shiftedEvalOpen_of_le 𝒯 h₁ hub

/-- If `(y, β₁)` and `(y, β₂)` belong to `π₂⁻¹((γ, 1])`, then the vertical fiber path between
them stays inside `π₂⁻¹((γ, 1])`. -/
theorem range_fiberPath_subset_sndOpen {γ : ℝ} {y : X} {β₁ β₂ : HalfOpenUnit}
    (h₁ : (⟨y, β₁⟩ : ProdSpace 𝒯) ∈ sndOpen 𝒯 γ)
    (h₂ : (⟨y, β₂⟩ : ProdSpace 𝒯) ∈ sndOpen 𝒯 γ) :
    Set.range (fiberPath 𝒯 y β₁ β₂) ⊆ sndOpen 𝒯 γ := by
  rintro _ ⟨u, rfl⟩
  rw [mem_sndOpen_iff] at h₁ h₂ ⊢
  exact (lt_min h₁ h₂).trans_le (coe_fiberPath_snd_mem_Icc 𝒯 y β₁ β₂ u).1

/-- For every path `ρ : Path p q` in `ProdSpace 𝒯` and `s, t ∈ I`, the path
`p_trace⁻¹ * ((H ∘ ρ_s) * q_trace)` is homotopic relative to endpoints to `H ∘ ρ_t`. -/
theorem homotopic_chiTrace_conj_assoc {p q : ProdSpace 𝒯} (ρ : Path p q) (s t : unitInterval) :
    ((chiLeftTrace 𝒯 ρ s t).symm.trans
      ((retractSlicePath 𝒯 ρ s).trans (chiRightTrace 𝒯 ρ s t))).Homotopic
      (retractSlicePath 𝒯 ρ t) := by
  let f : C(ProdSpace 𝒯, ProdSpace 𝒯) :=
    ⟨fun w ↦ retractHomotopy 𝒯 (s, w),
      (retractHomotopy 𝒯).continuous.comp (continuous_const.prodMk continuous_id)⟩
  let g : C(ProdSpace 𝒯, ProdSpace 𝒯) :=
    ⟨fun w ↦ retractHomotopy 𝒯 (t, w),
      (retractHomotopy 𝒯).continuous.comp (continuous_const.prodMk continuous_id)⟩
  let F : f.Homotopy g :=
    { toFun := fun xw ↦ retractHomotopy 𝒯 (kappa s t xw.1, xw.2)
      continuous_toFun := (retractHomotopy 𝒯).continuous.comp
        (((kappa s t).continuous.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun w ↦ by simp [f]
      map_one_left := fun w ↦ by simp [g] }
  have hsq : ((retractSlicePath 𝒯 ρ s).trans (chiRightTrace 𝒯 ρ s t)).Homotopic
      ((chiLeftTrace 𝒯 ρ s t).trans (retractSlicePath 𝒯 ρ t)) := by
    have hraw := Path.Homotopic.map_trans_evalAt F ρ
    have hL : F.evalAt p = chiLeftTrace 𝒯 ρ s t :=
      Path.ext (funext fun x ↦ (chiLeftTrace_apply 𝒯 ρ s t x).symm)
    have hR : F.evalAt q = chiRightTrace 𝒯 ρ s t :=
      Path.ext (funext fun x ↦ (chiRightTrace_apply 𝒯 ρ s t x).symm)
    have hfs : ρ.map (map_continuous f) = retractSlicePath 𝒯 ρ s := Path.ext (funext fun _ ↦ rfl)
    have hgt : ρ.map (map_continuous g) = retractSlicePath 𝒯 ρ t := Path.ext (funext fun _ ↦ rfl)
    rw [hL, hR, hfs, hgt] at hraw
    exact hraw
  exact ((Path.Homotopic.refl (chiLeftTrace 𝒯 ρ s t).symm).hcomp hsq).trans
    ((Path.Homotopic.trans_assoc (chiLeftTrace 𝒯 ρ s t).symm
      (chiLeftTrace 𝒯 ρ s t) (retractSlicePath 𝒯 ρ t)).symm.trans
      (Path.Homotopic.trans_left_of_nullhomotopic (Path.Homotopic.symm_trans _)))

/-- Left-associated relative homotopy `(p_trace⁻¹ * (H ∘ ρ_s)) * q_trace ∼ H ∘ ρ_t`. -/
theorem homotopic_chiTrace_conj {p q : ProdSpace 𝒯} (ρ : Path p q) (s t : unitInterval) :
    (((chiLeftTrace 𝒯 ρ s t).symm.trans (retractSlicePath 𝒯 ρ s)).trans
      (chiRightTrace 𝒯 ρ s t)).Homotopic (retractSlicePath 𝒯 ρ t) :=
  (Path.Homotopic.trans_assoc _ _ _).trans (homotopic_chiTrace_conj_assoc 𝒯 ρ s t)

/-- Retracted slice paths commute with path reversal: `(H ∘ γ_t)⁻¹ = H ∘ (γ⁻¹)_t`. -/
@[simp] theorem retractSlicePath_symm {p q : ProdSpace 𝒯} (γ : Path p q) (t : unitInterval) :
    (retractSlicePath 𝒯 γ t).symm = retractSlicePath 𝒯 γ.symm t :=
  Path.ext (funext fun _ ↦ rfl)

/-- Retracted slice paths commute with binary path concatenation:
`H ∘ (γ₁ * γ₂)_t = (H ∘ (γ₁)_t) * (H ∘ (γ₂)_t)`. -/
@[simp] theorem retractSlicePath_trans {p q r : ProdSpace 𝒯} (γ₁ : Path p q) (γ₂ : Path q r)
    (t : unitInterval) :
    retractSlicePath 𝒯 (γ₁.trans γ₂) t =
      (retractSlicePath 𝒯 γ₁ t).trans (retractSlicePath 𝒯 γ₂ t) := by
  apply Path.ext; funext s
  rw [retractSlicePath_apply, Path.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

private lemma coe_concat_succ {Y : Type*} [TopologicalSpace Y] {m : ℕ}
    (pts : Fin (m + 2) → Y) (γ : (k : Fin (m + 1)) → Path (pts k.castSucc) (pts k.succ)) :
    ⇑(Path.concat pts γ) =
      ⇑((Path.concat (pts ∘ Fin.castSucc) (fun k ↦ γ k.castSucc)).trans (γ (Fin.last m))) :=
  funext fun s ↦ DFunLike.congr_fun (Path.concat_succ pts γ) s

/-- Retracted slice paths commute with `n`-fold `Path.concat` chains. -/
theorem retractSlicePath_concat {n : ℕ} (pts : Fin (n + 1) → ProdSpace 𝒯)
    (γ : (k : Fin n) → Path (pts k.castSucc) (pts k.succ)) (t : unitInterval) :
    retractSlicePath 𝒯 (Path.concat pts γ) t =
      Path.concat (fun k ↦ retractHomotopy 𝒯 (t, pts k))
        (fun k ↦ retractSlicePath 𝒯 (γ k) t) := by
  induction n with
  | zero => rw [Path.concat_zero, Path.concat_zero, retractSlicePath_refl]
  | succ m ih =>
    apply Path.ext; funext s
    rw [retractSlicePath_apply, congrFun (coe_concat_succ pts γ) s,
      congrFun (coe_concat_succ _ _) s, Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact (retractSlicePath_apply 𝒯 _ t _).symm.trans
        (DFunLike.congr_fun (ih (pts ∘ Fin.castSucc) (fun k ↦ γ k.castSucc)) _)
    · rfl

/-- Left-associated concatenation `γ₀ * γ₁ * ⋯ * γₙ` of `n + 1` composable paths without a leading
constant path. -/
@[expose] noncomputable def chainTrans {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (pts : Fin (n + 2) → Y) (γ : (k : Fin (n + 1)) → Path (pts k.castSucc) (pts k.succ)) :
    Path (pts 0) (pts (Fin.last (n + 1))) :=
  match n with
  | 0 => γ 0
  | m + 1 =>
    (chainTrans (pts ∘ Fin.castSucc) (fun k ↦ γ k.castSucc)).trans (γ (Fin.last (m + 1)))

@[simp] lemma chainTrans_zero {Y : Type*} [TopologicalSpace Y] (pts : Fin 2 → Y)
    (γ : (k : Fin 1) → Path (pts k.castSucc) (pts k.succ)) : chainTrans pts γ = γ 0 := rfl
lemma chainTrans_succ {Y : Type*} [TopologicalSpace Y] {m : ℕ} (pts : Fin (m + 3) → Y)
    (γ : (k : Fin (m + 2)) → Path (pts k.castSucc) (pts k.succ)) :
    chainTrans pts γ =
      (chainTrans (pts ∘ Fin.castSucc) (fun k ↦ γ k.castSucc)).trans (γ (Fin.last (m + 1))) := rfl

private lemma coe_chainTrans_succ {Y : Type*} [TopologicalSpace Y] {m : ℕ}
    (pts : Fin (m + 3) → Y) (γ : (k : Fin (m + 2)) → Path (pts k.castSucc) (pts k.succ)) :
    ⇑(chainTrans pts γ) =
      ⇑((chainTrans (pts ∘ Fin.castSucc)
        (fun k ↦ γ k.castSucc)).trans (γ (Fin.last (m + 1)))) :=
  funext fun s ↦ DFunLike.congr_fun (chainTrans_succ pts γ) s

/-- Retracted slice paths commute with left-associated chains `γ₀ * ⋯ * γₙ` of `n + 1` composable
paths (in particular for `n + 1 ≥ 2`). -/
theorem retractSlicePath_chainTrans {n : ℕ} (pts : Fin (n + 2) → ProdSpace 𝒯)
    (γ : (k : Fin (n + 1)) → Path (pts k.castSucc) (pts k.succ)) (t : unitInterval) :
    retractSlicePath 𝒯 (chainTrans pts γ) t =
      chainTrans (fun k ↦ retractHomotopy 𝒯 (t, pts k))
        (fun k ↦ retractSlicePath 𝒯 (γ k) t) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    apply Path.ext; funext s
    rw [retractSlicePath_apply, congrFun (coe_chainTrans_succ pts γ) s,
      congrFun (coe_chainTrans_succ _ _) s, Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact (retractSlicePath_apply 𝒯 _ t _).symm.trans
        (DFunLike.congr_fun (ih (pts ∘ Fin.castSucc) (fun k ↦ γ k.castSucc)) _)
    · rfl

end SliceAndHomotopy

/-! ### Equivalence of local path-connectedness and path-connectedness -/

section ConnectivityEquivalence

variable {X : Type*} (𝒯 : Set (FuzzySubset X))

/-- `(X × {0}, ι(𝒯))` is locally path-connected if and only if `(X × [0, 1), ι(𝒯))` is locally
path-connected. -/
theorem locallyPathConnectedSpace_zeroSlice_iff :
    LocallyPathConnectedSpace (ZeroSlice 𝒯) ↔ LocallyPathConnectedSpace (ProdSpace 𝒯) := by
  refine ⟨fun hZero ↦ ?_, fun _ ↦ (isQuotientMap_sigmaRetract 𝒯).locallyPathConnectedSpace⟩
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro p U hU hpU
  obtain ⟨n, T, γ, δ, hT, _, hpC, hCU⟩ := exists_cylinder_subset_of_isOpen 𝒯 hU hpU
  let C : Set (ProdSpace 𝒯) := (⋂ i : Fin n, shiftedEvalOpen 𝒯 (T i) (γ i)) ∩ sndOpen 𝒯 δ
  have hC_open : IsOpen C :=
    (isOpen_iInter_of_finite fun i ↦ isOpen_shiftedEvalOpen 𝒯 (hT i) (γ i)).inter
      (isOpen_sndOpen 𝒯 δ)
  let α : HalfOpenUnit := p.snd
  let O₀ : Set (ZeroSlice 𝒯) :=
    ⋂ i : Fin n, Subtype.val ⁻¹' shiftedEvalOpen 𝒯 (T i) (γ i + (α : ℝ))
  have hO₀_open : IsOpen O₀ :=
    isOpen_iInter_of_finite fun i ↦
      (isOpen_shiftedEvalOpen 𝒯 (hT i) (γ i + (α : ℝ))).preimage continuous_subtype_val
  have hpO₀ : sigmaRetract 𝒯 p ∈ O₀ := by
    simp only [O₀, mem_iInter, mem_preimage, coe_sigmaRetract_apply, mem_shiftedEvalOpen_iff,
      coe_zero_halfOpenUnit, sub_zero]
    intro i
    have hi : γ i < (T i p.fst : ℝ) - (α : ℝ) := mem_iInter.mp hpC.1 i
    linarith
  let Vstar : Set (ZeroSlice 𝒯) := pathComponentIn O₀ (sigmaRetract 𝒯 p)
  have hV_open : IsOpen Vstar := hO₀_open.pathComponentIn (sigmaRetract 𝒯 p)
  have hpV : sigmaRetract 𝒯 p ∈ Vstar := mem_pathComponentIn_self hpO₀
  have hV_pc : IsPathConnected Vstar := isPathConnected_pathComponentIn hpO₀
  have hV_sub : Vstar ⊆ O₀ := pathComponentIn_subset
  let W : Set (ProdSpace 𝒯) := sigmaRetract 𝒯 ⁻¹' Vstar ∩ C
  have hW_open : IsOpen W := (hV_open.preimage (sigmaRetract 𝒯).continuous).inter hC_open
  have hpW : p ∈ W := ⟨hpV, hpC⟩
  have hW_pc : IsPathConnected W := by
    refine ⟨p, hpW, fun {q} hqW ↦ ?_⟩
    have hα_snd : δ < (α : ℝ) := hpC.2
    have hq_lift_C : (⟨q.fst, α⟩ : ProdSpace 𝒯) ∈ C := by
      refine ⟨mem_iInter.mpr fun i ↦ ?_, hα_snd⟩
      have hi := mem_iInter.mp (hV_sub hqW.1) i
      simp only [mem_preimage, coe_sigmaRetract_apply, mem_shiftedEvalOpen_iff,
        coe_zero_halfOpenUnit, sub_zero] at hi
      rw [mem_shiftedEvalOpen_iff]; dsimp only; linarith
    obtain ⟨pStar, hpStar_mem⟩ := hV_pc.joinedIn _ hpV _ hqW.1
    let h := horizontalLift 𝒯 pStar α
    let v₂ : Path ⟨q.fst, α⟩ q := fiberPath 𝒯 q.fst α q.snd
    have hh_W : ∀ u, h u ∈ W := by
      intro u
      refine ⟨by simpa only [h, mem_preimage, sigmaRetract_horizontalLift_apply] using hpStar_mem u,
        mem_iInter.mpr fun i ↦ ?_, hα_snd⟩
      have hi := mem_iInter.mp (hV_sub (hpStar_mem u)) i
      have hu0 : (pStar u).1.snd = 0 := mem_zeroSlice_iff 𝒯 |>.mp (pStar u).2
      simp only [mem_preimage, mem_shiftedEvalOpen_iff, hu0, coe_zero_halfOpenUnit, sub_zero] at hi
      rw [mem_shiftedEvalOpen_iff]; simp only [h, horizontalLift_apply]; linarith
    have hv₂_W : ∀ u, v₂ u ∈ W := fun u ↦
      ⟨hqW.1, mem_iInter.mpr fun i ↦ range_fiberPath_subset_shiftedEvalOpen 𝒯
        (mem_iInter.mp hq_lift_C.1 i) (mem_iInter.mp hqW.2.1 i) ⟨u, rfl⟩,
        range_fiberPath_subset_sndOpen 𝒯 hq_lift_C.2 hqW.2.2 ⟨u, rfl⟩⟩
    exact JoinedIn.trans ⟨h.cast rfl rfl, hh_W⟩ ⟨v₂, hv₂_W⟩
  refine mem_nhds_iff.mpr ⟨W, ?_, hW_open, hpW⟩
  exact hW_pc.subset_pathComponentIn hpW (inter_subset_right.trans hCU)

/-- `(X, ι_X(𝒯))` is locally path-connected if and only if `(X × [0, 1), ι(𝒯))` is locally
path-connected. -/
theorem locallyPathConnectedSpace_baseSpace_iff :
    LocallyPathConnectedSpace (BaseSpace 𝒯) ↔ LocallyPathConnectedSpace (ProdSpace 𝒯) :=
  ⟨fun _ ↦ (locallyPathConnectedSpace_zeroSlice_iff 𝒯).mp
      (zeroSliceHomeomorph 𝒯).symm.locallyPathConnectedSpace,
    fun h ↦ by
      have hZ : LocallyPathConnectedSpace (ZeroSlice 𝒯) :=
        (locallyPathConnectedSpace_zeroSlice_iff 𝒯).mpr h
      exact (zeroSliceHomeomorph 𝒯).locallyPathConnectedSpace⟩

/-- `(X × {0}, ι(𝒯))` is path-connected if and only if `(X × [0, 1), ι(𝒯))` is path-connected. -/
theorem pathConnectedSpace_zeroSlice_iff :
    PathConnectedSpace (ZeroSlice 𝒯) ↔ PathConnectedSpace (ProdSpace 𝒯) := by
  refine ⟨fun hZero ↦ ?_, fun _ ↦
    (sigmaRetract_surjective 𝒯).pathConnectedSpace (sigmaRetract 𝒯).continuous⟩
  have hne : Nonempty (ProdSpace 𝒯) := let ⟨q₀⟩ := hZero.nonempty; ⟨q₀.1⟩
  refine { nonempty := hne, joined := fun p q ↦ ?_ }
  let v₁ : Path p ⟨p.fst, 0⟩ := fiberPath 𝒯 p.fst p.snd 0
  let r₀ : Path (sigmaRetract 𝒯 p) (sigmaRetract 𝒯 q) :=
    PathConnectedSpace.somePath (sigmaRetract 𝒯 p) (sigmaRetract 𝒯 q)
  let r : Path (⟨p.fst, 0⟩ : ProdSpace 𝒯) ⟨q.fst, 0⟩ := r₀.map continuous_subtype_val
  let v₂ : Path ⟨q.fst, 0⟩ q := (fiberPath 𝒯 q.fst q.snd 0).symm
  exact ⟨v₁.trans (r.trans v₂)⟩

/-- `(X, ι_X(𝒯))` is path-connected if and only if `(X × [0, 1), ι(𝒯))` is path-connected. -/
theorem pathConnectedSpace_baseSpace_iff :
    PathConnectedSpace (BaseSpace 𝒯) ↔ PathConnectedSpace (ProdSpace 𝒯) :=
  ⟨fun _ ↦ (pathConnectedSpace_zeroSlice_iff 𝒯).mp (zeroSliceHomeomorph 𝒯).symm.pathConnectedSpace,
    fun h ↦ by
      have hZ : PathConnectedSpace (ZeroSlice 𝒯) := (pathConnectedSpace_zeroSlice_iff 𝒯).mpr h
      exact (zeroSliceHomeomorph 𝒯).pathConnectedSpace⟩

end ConnectivityEquivalence

end Papers.arxiv_2508_16549
