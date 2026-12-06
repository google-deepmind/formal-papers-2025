module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Miladinović,
   "$G\mathrm{-CGWH}$ spaces and their (homotopy) colimits", arXiv:2508.19037,
   https://arxiv.org/abs/2508.19037. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19037.GCGWHSpaces
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.Topology.Category.TopCat.Limits.Basic

import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-!
# Sequential Colimits of Closed `G`-Inclusions, Fixed Points, and Mapping Spaces

This module formalizes the first part of the sequential colimit theory of Section 3 of
`arXiv:2508.19037`:

- Closed embedding of colimit legs `X_n ↪ colim_{m ∈ ℕ} X_m`, compactness factoring of maps
  `K → colim_{m ∈ ℕ} X_m` through finite stages `X_n`, and CGWH closure of sequential colimits
  along closed embeddings (`[Swe, Prop. A.14]`, `[Rezk, 10.14]`).
- Commutation of subgroup fixed points with sequential colimits along closed `G`-inclusions:
  `colim_{n ∈ ℕ} X_n^H ≃ₜ (colim_{n ∈ ℕ} X_n)^H` (`[Swe, Prop. B.1(ii)]`).
- **Proposition 3.6**: `G`-equivariant bijection
  `τ : colim_{n ∈ ℕ} C(K, X_n) ≃ C(K, colim_{n ∈ ℕ} X_n)` and induced bijection
  `τ^H : colim_{n ∈ ℕ} EquivariantMap H K X_n ≃ EquivariantMap H K (colim_{n ∈ ℕ} X_n)` for every
  compact `G`-space `K` and subgroup `H ≤ G`.

## Main declarations

- `Papers.arxiv_2508_19037.isClosedEmbedding_cocone_ι_app`,
  `Papers.arxiv_2508_19037.exists_factor_through_stage`,
  `Papers.arxiv_2508_19037.uCGWHSpace_cocone_pt_of_isClosedEmbedding`: closed embedding of
  sequential colimit legs, factorization of maps from compact spaces through finite stages, and
  `u`-CGWH closure of sequential colimits along closed embeddings.
- `Papers.arxiv_2508_19037.fixedPointsDiagram`,
  `Papers.arxiv_2508_19037.fixedPointsCocone`,
  `Papers.arxiv_2508_19037.isColimit_fixedPointsCocone`: commutation of subgroup fixed points
  with sequential colimits of `u`-CGWH spaces along closed `G`-inclusions.
- `Papers.arxiv_2508_19037.colimitToContinuousMapEquiv`,
  `Papers.arxiv_2508_19037.colimitToContinuousMap_equivariant`,
  `Papers.arxiv_2508_19037.colimitToEquivariantMapEquiv`: Proposition 3.6.

## Source correspondence

- `GCGWHspaces.tex`, Section 3 (`G-CGWH spaces`):
  - Proposition 3.6: `colimitToContinuousMapEquiv`,
    `colimitToContinuousMap_equivariant`, `colimitToEquivariantMapEquiv`.

## Formalization Notes

None.
-/

public section

universe u v w

open CategoryTheory Limits TopologicalSpace Topology
open scoped ContinuousMap

namespace Papers.arxiv_2508_19037

/-! ### 1. Sequential Colimits of Closed Embeddings and Compactness Factoring -/

section SequentialClosedEmbeddings

variable {X : ℕ ⥤ TopCat.{u}}

private def topCatIsColimitOfIsClosed (c : Cocone X)
    (hcForget : IsColimit ((CategoryTheory.forget TopCat.{u}).mapCocone c))
    (hclosed : ∀ U : Set c.pt, (∀ n : ℕ, IsClosed (c.ι.app n ⁻¹' U)) → IsClosed U) :
    IsColimit c where
  desc s :=
    TopCat.ofHom
      ⟨hcForget.desc ((CategoryTheory.forget TopCat.{u}).mapCocone s), by
        rw [continuous_iff_isClosed]
        intro V hV
        refine hclosed _ fun n ↦ ?_
        have hpre : (c.ι.app n) ⁻¹'
            ((hcForget.desc ((CategoryTheory.forget TopCat.{u}).mapCocone s)) ⁻¹' V) =
            (s.ι.app n) ⁻¹' V := by
          ext x
          have hfac := ConcreteCategory.congr_hom
            (hcForget.fac ((CategoryTheory.forget TopCat.{u}).mapCocone s) n) x
          exact iff_of_eq (congrArg (· ∈ V) hfac)
        rw [hpre]
        exact hV.preimage (s.ι.app n).hom.continuous⟩
  fac s n := by
    ext x
    exact ConcreteCategory.congr_hom
      (hcForget.fac ((CategoryTheory.forget TopCat.{u}).mapCocone s) n) x
  uniq s m hm := by
    ext x
    have huniq := hcForget.uniq ((CategoryTheory.forget TopCat.{u}).mapCocone s)
      ((CategoryTheory.forget TopCat.{u}).map m) fun n ↦ by
        ext y
        exact ConcreteCategory.congr_hom (hm n) y
    exact ConcreteCategory.congr_hom huniq x

/-- Every composite transition map `X.map (homOfLE h)` in a sequential diagram of closed
embeddings is again a closed embedding. -/
theorem isClosedEmbedding_map_homOfLE
    (hstep : ∀ n : ℕ, Topology.IsClosedEmbedding (X.map (homOfLE (Nat.le_succ n))))
    {m n : ℕ} (h : m ≤ n) :
    Topology.IsClosedEmbedding (X.map (homOfLE h)) := by
  induction h with
  | refl =>
    have hid : homOfLE (le_refl m) = 𝟙 m := rfl
    rw [hid, X.map_id]
    exact Topology.IsClosedEmbedding.id
  | @step k hk ih =>
    have hcomp : homOfLE (Nat.le_succ_of_le hk) = homOfLE hk ≫ homOfLE (Nat.le_succ k) := rfl
    rw [hcomp, X.map_comp]
    exact (hstep k).comp ih

/-- Every element of a sequential colimit `c.pt` in `TopCat.{u}` lies in the image of some leg
`c.ι.app n`. -/
theorem exists_cocone_ι_eq (c : Cocone X) (hc : IsColimit c) (y : c.pt) :
    ∃ (n : ℕ) (x : X.obj n), c.ι.app n x = y := by
  have hType : IsColimit ((CategoryTheory.forget TopCat.{u}).mapCocone c) :=
    isColimitOfPreserves _ hc
  obtain ⟨n, x, hx⟩ := Types.jointly_surjective_of_isColimit hType y
  exact ⟨n, x, hx⟩

/-- Two elements `x₁ : X.obj m` and `x₂ : X.obj n` map to the same point in `c.pt` if and only if
they agree after pushing forward to some common stage `k ≥ max m n`. -/
theorem cocone_ι_eq_iff (c : Cocone X) (hc : IsColimit c) {m n : ℕ} (x₁ : X.obj m) (x₂ : X.obj n) :
    c.ι.app m x₁ = c.ι.app n x₂ ↔
      ∃ (k : ℕ) (hm : m ≤ k) (hn : n ≤ k),
        X.map (homOfLE hm) x₁ = X.map (homOfLE hn) x₂ := by
  have hType : IsColimit ((CategoryTheory.forget TopCat.{u}).mapCocone c) :=
    isColimitOfPreserves _ hc
  change ((CategoryTheory.forget TopCat.{u}).mapCocone c).ι.app m x₁ =
      ((CategoryTheory.forget TopCat.{u}).mapCocone c).ι.app n x₂ ↔ _
  rw [Types.FilteredColimit.isColimit_eq_iff _ hType]
  constructor
  · rintro ⟨k, hm, hn, h⟩
    exact ⟨k, leOfHom hm, leOfHom hn, h⟩
  · rintro ⟨k, hm, hn, h⟩
    exact ⟨k, homOfLE hm, homOfLE hn, h⟩

/-- When all step maps of `X : ℕ ⥤ TopCat.{u}` are injective, every colimit leg `c.ι.app n` is
injective. -/
theorem injective_cocone_ι_app (c : Cocone X) (hc : IsColimit c)
    (hinj : ∀ n : ℕ, Function.Injective (X.map (homOfLE (Nat.le_succ n)))) (n : ℕ) :
    Function.Injective (c.ι.app n) := by
  have hinj_le : ∀ {a b : ℕ} (h : a ≤ b), Function.Injective (X.map (homOfLE h)) := by
    intro a b h
    induction h with
    | refl =>
      have hid : homOfLE (le_refl a) = 𝟙 a := rfl
      rw [hid, X.map_id]
      exact Function.injective_id
    | @step k hk ih =>
      have hcomp : homOfLE (Nat.le_succ_of_le hk) = homOfLE hk ≫ homOfLE (Nat.le_succ k) := rfl
      rw [hcomp, X.map_comp]
      exact (hinj k).comp ih
  intro x₁ x₂ h
  rw [cocone_ι_eq_iff c hc] at h
  obtain ⟨k, hm₁, hm₂, hk⟩ := h
  exact hinj_le hm₁ hk

/-- In a sequential colimit of closed embeddings, every colimit leg `c.ι.app n : X.obj n ⟶ c.pt`
is a closed embedding (`[Swe, Prop. A.14]`). -/
theorem isClosedEmbedding_cocone_ι_app (c : Cocone X) (hc : IsColimit c)
    (hstep : ∀ n : ℕ, Topology.IsClosedEmbedding (X.map (homOfLE (Nat.le_succ n)))) (n : ℕ) :
    Topology.IsClosedEmbedding (c.ι.app n) := by
  have hinj : ∀ m : ℕ, Function.Injective (c.ι.app m) :=
    injective_cocone_ι_app c hc fun k ↦ (hstep k).injective
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (c.ι.app n).hom.continuous (hinj n) fun F hF ↦ ?_
  rw [TopCat.isClosed_iff_of_isColimit c hc]
  intro k
  let m := max n k
  have hn : n ≤ m := le_max_left n k
  have hk : k ≤ m := le_max_right n k
  have heq : (c.ι.app k) ⁻¹' ((c.ι.app n) '' F) =
      (X.map (homOfLE hk)) ⁻¹' ((X.map (homOfLE hn)) '' F) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨x, hxF, hx⟩
      refine ⟨x, hxF, (hinj m) ?_⟩
      have h1 : c.ι.app m (X.map (homOfLE hn) x) = c.ι.app n x :=
        ConcreteCategory.congr_hom (c.w (homOfLE hn)) x
      have h2 : c.ι.app m (X.map (homOfLE hk) y) = c.ι.app k y :=
        ConcreteCategory.congr_hom (c.w (homOfLE hk)) y
      rw [h1, h2, hx]
    · rintro ⟨x, hxF, hx⟩
      refine ⟨x, hxF, ?_⟩
      have h1 : c.ι.app m (X.map (homOfLE hn) x) = c.ι.app n x :=
        ConcreteCategory.congr_hom (c.w (homOfLE hn)) x
      have h2 : c.ι.app m (X.map (homOfLE hk) y) = c.ι.app k y :=
        ConcreteCategory.congr_hom (c.w (homOfLE hk)) y
      rw [← h1, ← h2, hx]
  rw [heq]
  exact ((isClosedEmbedding_map_homOfLE hstep hn).isClosedMap F hF).preimage
    (X.map (homOfLE hk)).hom.continuous

/-- Every continuous map `f : C(K, c.pt)` from a compact space `K` into the colimit of a
sequence of closed embeddings of `T₁` spaces factors through some finite stage `X.obj n`
(`[Rezk, 10.14]`). -/
theorem exists_factor_through_stage (c : Cocone X) (hc : IsColimit c)
    [∀ n : ℕ, T1Space (X.obj n)]
    (hstep : ∀ n : ℕ, Topology.IsClosedEmbedding (X.map (homOfLE (Nat.le_succ n))))
    {K : Type*} [TopologicalSpace K] [CompactSpace K] (f : C(K, c.pt)) :
    ∃ (n : ℕ) (f' : C(K, X.obj n)), (c.ι.app n).hom.comp f' = f := by
  have hclosed_emb : ∀ n : ℕ, Topology.IsClosedEmbedding (c.ι.app n) :=
    isClosedEmbedding_cocone_ι_app c hc hstep
  have hsub : ∃ n : ℕ, Set.range f ⊆ Set.range (c.ι.app n) := by
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ (k : K) (m : ℕ), n < m ∧ f k ∉ Set.range (c.ι.app n) ∧
        f k ∈ Set.range (c.ι.app m) := by
      intro n
      obtain ⟨y, ⟨k, rfl⟩, hyn⟩ := Set.not_subset.mp (hno n)
      obtain ⟨m₀, x₀, hm₀⟩ := exists_cocone_ι_eq c hc (f k)
      refine ⟨k, max (n + 1) m₀, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _),
        hyn, ?_⟩
      refine ⟨X.map (homOfLE (le_max_right (n + 1) m₀)) x₀, ?_⟩
      exact (ConcreteCategory.congr_hom (c.w (homOfLE (le_max_right (n + 1) m₀))) x₀).trans hm₀
    choose kseq mseq hm_gt hk_not hk_in using hex
    let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ mseq prev)
    have hφ_mono : StrictMono φ :=
      strictMono_nat_of_lt_succ fun i ↦ hm_gt (φ i)
    let y : ℕ → c.pt := fun i ↦ f (kseq (φ i))
    have hy_inj : Function.Injective y := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exfalso
        have h1 : y i ∈ Set.range (c.ι.app (φ (i + 1))) := hk_in (φ i)
        have hle : φ (i + 1) ≤ φ j := hφ_mono.monotone (Nat.succ_le_of_lt hlt)
        have hsub_ij : Set.range (c.ι.app (φ (i + 1))) ⊆ Set.range (c.ι.app (φ j)) := by
          rintro _ ⟨x, rfl⟩
          exact ⟨X.map (homOfLE hle) x, ConcreteCategory.congr_hom (c.w (homOfLE hle)) x⟩
        have h2 : y j ∉ Set.range (c.ι.app (φ j)) := hk_not (φ j)
        exact h2 (hij ▸ hsub_ij h1)
      · rfl
      · exfalso
        have h1 : y j ∈ Set.range (c.ι.app (φ (j + 1))) := hk_in (φ j)
        have hle : φ (j + 1) ≤ φ i := hφ_mono.monotone (Nat.succ_le_of_lt hgt)
        have hsub_ji : Set.range (c.ι.app (φ (j + 1))) ⊆ Set.range (c.ι.app (φ i)) := by
          rintro _ ⟨x, rfl⟩
          exact ⟨X.map (homOfLE hle) x, ConcreteCategory.congr_hom (c.w (homOfLE hle)) x⟩
        have h2 : y i ∉ Set.range (c.ι.app (φ i)) := hk_not (φ i)
        exact h2 (hij.symm ▸ hsub_ji h1)
    have hS_closed : ∀ S : Set c.pt, S ⊆ Set.range y → IsClosed S := by
      intro S hS
      rw [TopCat.isClosed_iff_of_isColimit c hc]
      intro n
      have hfin_inter : (S ∩ Set.range (c.ι.app n)).Finite := by
        refine Set.Finite.subset ((Set.finite_lt_nat n).image y) ?_
        rintro z ⟨hzS, hzn⟩
        obtain ⟨i, rfl⟩ := hS hzS
        refine ⟨i, ?_, rfl⟩
        by_contra hni
        have hle : n ≤ φ i := le_trans (Nat.not_lt.mp hni) (hφ_mono.id_le i)
        have hsub_ni : Set.range (c.ι.app n) ⊆ Set.range (c.ι.app (φ i)) := by
          rintro _ ⟨x, rfl⟩
          exact ⟨X.map (homOfLE hle) x, ConcreteCategory.congr_hom (c.w (homOfLE hle)) x⟩
        exact hk_not (φ i) (hsub_ni hzn)
      have hfin_pre : ((c.ι.app n) ⁻¹' S).Finite := by
        have heq : (c.ι.app n) ⁻¹' S = (c.ι.app n) ⁻¹' (S ∩ Set.range (c.ι.app n)) := by
          ext x
          simp
        rw [heq]
        exact hfin_inter.preimage (hclosed_emb n).injective.injOn
      exact hfin_pre.isClosed
    have hrange_closed : IsClosed (Set.range y) := hS_closed (Set.range y) Set.Subset.rfl
    have hrange_compact : IsCompact (Set.range y) := by
      have hpre_compact : IsCompact (f ⁻¹' Set.range y) :=
        (hrange_closed.preimage f.continuous).isCompact
      have himg : f '' (f ⁻¹' Set.range y) = Set.range y := by
        ext z
        simp only [Set.mem_image, Set.mem_preimage, Set.mem_range]
        constructor
        · rintro ⟨_, hz, rfl⟩
          exact hz
        · rintro ⟨i, rfl⟩
          exact ⟨kseq (φ i), ⟨i, rfl⟩, rfl⟩
      rw [← himg]
      exact hpre_compact.image f.continuous
    have : CompactSpace (Set.range y) := isCompact_iff_compactSpace.mp hrange_compact
    have : DiscreteTopology (Set.range y) := by
      rw [discreteTopology_iff_forall_isClosed]
      intro U
      rw [isClosed_induced_iff]
      refine ⟨Subtype.val '' U, hS_closed _ (Subtype.coe_image_subset _ _), ?_⟩
      ext ⟨z, hz⟩
      simp
    have : Finite (Set.range y) := finite_of_compact_of_discrete
    have : Finite ℕ := Finite.of_injective (fun i ↦ (⟨y i, ⟨i, rfl⟩⟩ : Set.range y))
      fun i j h ↦ hy_inj (congrArg Subtype.val h)
    exact not_finite ℕ
  obtain ⟨n, hn⟩ := hsub
  let codEmb : Topology.IsEmbedding
      (fun x : X.obj n ↦ (⟨c.ι.app n x, ⟨x, rfl⟩⟩ : Set.range (c.ι.app n))) :=
    (hclosed_emb n).isEmbedding.codRestrict (Set.range (c.ι.app n)) (fun x ↦ ⟨x, rfl⟩)
  let e : X.obj n ≃ₜ Set.range (c.ι.app n) :=
    codEmb.toHomeomorphOfSurjective fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩
  let liftFn : K → X.obj n := fun k ↦ e.symm ⟨f k, hn ⟨k, rfl⟩⟩
  have hlift_cont : Continuous liftFn :=
    e.symm.continuous.comp (f.continuous.subtype_mk _)
  refine ⟨n, ⟨liftFn, hlift_cont⟩, ?_⟩
  ext k
  exact congrArg Subtype.val (e.apply_symm_apply ⟨f k, hn ⟨k, rfl⟩⟩)

/-- A sequential colimit of `u`-CGWH spaces along closed embeddings is again `u`-CGWH
(`[Swe, Prop. A.14]`). -/
theorem uCGWHSpace_cocone_pt_of_isClosedEmbedding (c : Cocone X) (hc : IsColimit c)
    [∀ n : ℕ, UCGWHSpace.{u} (X.obj n)]
    (hstep : ∀ n : ℕ, Topology.IsClosedEmbedding (X.map (homOfLE (Nat.le_succ n)))) :
    UCGWHSpace.{u} c.pt where
  le_compactlyGenerated := by
    let p : (Σ n : ℕ, X.obj n) → c.pt := fun ⟨n, x⟩ ↦ c.ι.app n x
    have hp_cont : Continuous p := continuous_sigma_iff.mpr fun n ↦ (c.ι.app n).hom.continuous
    have hp_eq : c.pt.str = coinduced p inferInstance := by
      refine le_antisymm ?_ ?_
      · rw [TopCat.coinduced_of_isColimit c hc, iSup_le_iff]
        intro k U hU
        rw [isOpen_coinduced] at hU ⊢
        rw [isOpen_sigma_iff] at hU
        exact hU k
      · rw [coinduced_le_iff_le_induced, ← continuous_iff_le_induced]
        exact hp_cont
    exact (uCompactlyGeneratedSpace_of_coinduced hp_cont hp_eq).le_compactlyGenerated
  isClosed_range := fun K f ↦ by
    obtain ⟨n, f', rfl⟩ := exists_factor_through_stage c hc hstep f
    have himg : Set.range ((c.ι.app n).hom.comp f') =
        (c.ι.app n) '' Set.range f' := by
      ext z
      simp [Set.mem_range, Set.mem_image]
    rw [himg]
    exact (isClosedEmbedding_cocone_ι_app c hc hstep n).isClosedMap _
      (UWeakHausdorffSpace.isClosed_range K f')

end SequentialClosedEmbeddings

/-! ### 2. Commutation of Subgroup Fixed Points with Sequential Colimits (`[Swe, Prop. B.1(ii)]`) -/

section SequentialFixedPoints

variable {G : Type*} [Group G]

/-- Naturality of the `G`-action along arbitrary transition maps `X.map (homOfLE h)`. -/
theorem map_homOfLE_smul (X : ℕ ⥤ TopCat.{u}) [∀ n : ℕ, MulAction G (X.obj n)]
    (hstepG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      X.map (homOfLE (Nat.le_succ n)) (g • x) = g • X.map (homOfLE (Nat.le_succ n)) x)
    {m n : ℕ} (h : m ≤ n) (g : G) (x : X.obj m) :
    X.map (homOfLE h) (g • x) = g • X.map (homOfLE h) x := by
  induction h with
  | refl =>
    have hid : homOfLE (le_refl m) = 𝟙 m := rfl
    rw [hid, X.map_id]
    rfl
  | @step k hk ih =>
    have hcomp : homOfLE (Nat.le_succ_of_le hk) = homOfLE hk ≫ homOfLE (Nat.le_succ k) := rfl
    rw [hcomp, X.map_comp]
    change X.map (homOfLE (Nat.le_succ k)) (X.map (homOfLE hk) (g • x)) =
      g • X.map (homOfLE (Nat.le_succ k)) (X.map (homOfLE hk) x)
    rw [ih, hstepG k g (X.map (homOfLE hk) x)]

/-- Sequential diagram `n ↦ X_n^H` of `H`-fixed point subspaces in `TopCat.{u}`. -/
@[expose] public def fixedPointsDiagram (H : Subgroup G) (X : ℕ ⥤ TopCat.{u})
    [∀ n : ℕ, MulAction G (X.obj n)]
    (hstepG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      X.map (homOfLE (Nat.le_succ n)) (g • x) = g • X.map (homOfLE (Nat.le_succ n)) x) :
    ℕ ⥤ TopCat.{u} where
  obj n := TopCat.of (MulAction.fixedPoints H (X.obj n))
  map {m n} f :=
    TopCat.ofHom
      ⟨fun x ↦ ⟨X.map f x.1, fun h ↦ by
        have hle : m ≤ n := leOfHom f
        have heq : f = homOfLE hle := Subsingleton.elim _ _
        rw [heq, Subgroup.smul_def, ← map_homOfLE_smul X hstepG hle]
        exact congrArg (X.map (homOfLE hle)) (x.2 h)⟩,
      ((X.map f).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  map_id n := by
    ext x
    exact ConcreteCategory.congr_hom (X.map_id n) x.1
  map_comp {m n k} f g := by
    ext x
    exact ConcreteCategory.congr_hom (X.map_comp f g) x.1

/-- Step maps in `fixedPointsDiagram H X hstepG` are closed embeddings when step maps of `X` are
closed embeddings. -/
theorem isClosedEmbedding_fixedPointsDiagram_step (H : Subgroup G) (X : ℕ ⥤ TopCat.{u})
    [∀ n : ℕ, MulAction G (X.obj n)]
    (hstepG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      X.map (homOfLE (Nat.le_succ n)) (g • x) = g • X.map (homOfLE (Nat.le_succ n)) x)
    (hstep : ∀ n : ℕ, Topology.IsClosedEmbedding (X.map (homOfLE (Nat.le_succ n)))) (n : ℕ) :
    Topology.IsClosedEmbedding ((fixedPointsDiagram H X hstepG).map (homOfLE (Nat.le_succ n))) := by
  dsimp [fixedPointsDiagram]
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (((X.map (homOfLE (Nat.le_succ n))).hom.continuous.comp continuous_subtype_val).subtype_mk _)
    (fun (x₁ x₂ : MulAction.fixedPoints H (X.obj n)) h ↦
      Subtype.ext ((hstep n).injective (congrArg Subtype.val h)))
    fun F hF ↦ ?_
  obtain ⟨K, hK, hFK⟩ := isClosed_induced_iff.mp hF
  refine isClosed_induced_iff.mpr
    ⟨X.map (homOfLE (Nat.le_succ n)) '' K, (hstep n).isClosedMap K hK, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨a, haK, hax⟩
    have ha : a ∈ MulAction.fixedPoints H (X.obj n) := by
      intro h
      refine (hstep n).injective ?_
      rw [Subgroup.smul_def, hstepG n (h : G) a, hax, ← Subgroup.smul_def]
      exact x.2 h
    have hyF : (⟨a, ha⟩ : MulAction.fixedPoints H (X.obj n)) ∈ F := by
      rw [← hFK]
      exact haK
    exact ⟨⟨a, ha⟩, hyF, Subtype.ext hax⟩
  · rintro ⟨y, hyF, hyx⟩
    have hyK : y.1 ∈ K := by
      have : y ∈ Subtype.val ⁻¹' K := by rwa [hFK]
      exact this
    exact ⟨y.1, hyK, congrArg Subtype.val hyx⟩

/-- Induced cocone over `TopCat.of (MulAction.fixedPoints H c.pt)` for any `G`-equivariant cocone
`c : Cocone X`. -/
@[expose] public def fixedPointsCocone (H : Subgroup G) (X : ℕ ⥤ TopCat.{u})
    [∀ n : ℕ, MulAction G (X.obj n)]
    (hstepG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      X.map (homOfLE (Nat.le_succ n)) (g • x) = g • X.map (homOfLE (Nat.le_succ n)) x)
    (c : Cocone X) [MulAction G c.pt]
    (hcG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      let ι : X.obj n → c.pt := (c.ι.app n).hom
      ι (g • x) = g • ι x) :
    Cocone (fixedPointsDiagram H X hstepG) where
  pt := TopCat.of (MulAction.fixedPoints H c.pt)
  ι :=
    { app := fun n ↦
        (TopCat.ofHom
          ⟨fun (x : MulAction.fixedPoints H (X.obj n)) ↦
            ⟨(c.ι.app n).hom x.1, fun h ↦ by
              have hcGn := hcG n (h : G) x.1
              dsimp only at hcGn
              rw [Subgroup.smul_def, ← hcGn]
              exact congrArg (c.ι.app n).hom (x.2 h)⟩,
          ((c.ι.app n).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
          TopCat.of (MulAction.fixedPoints H (X.obj n)) ⟶
            TopCat.of (MulAction.fixedPoints H c.pt))
      naturality := fun {m n} f ↦ by
        dsimp [fixedPointsDiagram]
        ext x
        exact ConcreteCategory.congr_hom (c.w f) x.1 }

/-- Taking `H`-fixed points commutes with sequential colimits of `u`-CGWH spaces along closed
`G`-inclusions (`[Swe, Prop. B.1(ii)]`). -/
noncomputable def isColimit_fixedPointsCocone (H : Subgroup G) (X : ℕ ⥤ TopCat.{u})
    [∀ n : ℕ, MulAction G (X.obj n)]
    (hstepG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      X.map (homOfLE (Nat.le_succ n)) (g • x) = g • X.map (homOfLE (Nat.le_succ n)) x)
    (c : Cocone X) (hc : IsColimit c)
    [∀ n : ℕ, UCGWHSpace.{u} (X.obj n)] [∀ n : ℕ, ContinuousConstSMul G (X.obj n)]
    [MulAction G c.pt]
    (hcG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      let ι : X.obj n → c.pt := (c.ι.app n).hom
      ι (g • x) = g • ι x)
    (hstep : ∀ n : ℕ, Topology.IsClosedEmbedding (X.map (homOfLE (Nat.le_succ n)))) :
    IsColimit (fixedPointsCocone H X hstepG c hcG) := by
  have hinj : ∀ n : ℕ, Function.Injective (c.ι.app n) :=
    injective_cocone_ι_app c hc fun k ↦ (hstep k).injective
  refine topCatIsColimitOfIsClosed _ ?_ ?_
  · refine Types.FilteredColimit.isColimitOf' _ _ (fun y ↦ ?_) (fun n x₁ x₂ h ↦ ?_)
    · obtain ⟨n, x, hx⟩ := exists_cocone_ι_eq c hc y.1
      refine ⟨n, ⟨x, fun h ↦ hinj n ?_⟩, Subtype.ext hx.symm⟩
      have hcGn := hcG n (h : G) x
      dsimp only at hcGn
      rw [Subgroup.smul_def, hcGn, hx]
      exact y.2 h
    · have hval : c.ι.app n x₁.1 = c.ι.app n x₂.1 := congrArg Subtype.val h
      exact ⟨n, 𝟙 n, by simp [Subtype.ext (hinj n hval)]⟩
  · intro U hU
    have hclosed_ambient : IsClosed (Subtype.val '' U : Set c.pt) := by
      rw [TopCat.isClosed_iff_of_isColimit c hc]
      intro n
      have hpre_eq : (c.ι.app n) ⁻¹' (Subtype.val '' U) =
          Subtype.val '' (((fixedPointsCocone H X hstepG c hcG).ι.app n) ⁻¹' U) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨y, hyU, hyx⟩
          have hxH : x ∈ MulAction.fixedPoints H (X.obj n) := by
            intro h
            refine hinj n ?_
            have hcGn := hcG n (h : G) x
            dsimp only at hcGn
            rw [Subgroup.smul_def, hcGn, ← hyx]
            exact y.2 h
          have hy_eq : y = (fixedPointsCocone H X hstepG c hcG).ι.app n ⟨x, hxH⟩ :=
            Subtype.ext hyx
          refine ⟨⟨x, hxH⟩, ?_, rfl⟩
          change (fixedPointsCocone H X hstepG c hcG).ι.app n ⟨x, hxH⟩ ∈ U
          rwa [← hy_eq]
        · rintro ⟨y, hyU, hyx⟩
          exact ⟨(fixedPointsCocone H X hstepG c hcG).ι.app n y, hyU, congrArg (c.ι.app n) hyx⟩
      rw [hpre_eq]
      exact (isClosed_fixedPoints_of_uCGWHSpace
        (X := X.obj n) H).isClosedEmbedding_subtypeVal.isClosedMap _ (hU n)
    rw [← Set.preimage_image_eq U Subtype.val_injective]
    exact hclosed_ambient.preimage continuous_subtype_val

end SequentialFixedPoints

/-! ### 3. Mapping Spaces and Sequential Colimits (Proposition 3.6) -/

section SequentialMappingSpaces

variable {G : Type*} [Group G]
variable (K : Type w) [TopologicalSpace K]
variable (X : ℕ ⥤ TopCat.{u})

/-- Sequential diagram `n ↦ C(K, X.obj n)` in `Type max u w` induced by postcomposition with the
transition maps of `X`. -/
@[expose] public def continuousMapDiagram : ℕ ⥤ Type max u w where
  obj n := C(K, X.obj n)
  map {m n} f := TypeCat.ofHom fun (g : C(K, X.obj m)) ↦ (X.map f).hom.comp g
  map_id n := by
    ext (g : C(K, X.obj n)) k
    simp
  map_comp {m n r} f g := by
    ext (h : C(K, X.obj m)) k
    simp

/-- Canonical map `τ : colim_{n ∈ ℕ} C(K, X_n) → C(K, c.pt)` induced by postcomposition with the
colimit legs `c.ι.app n`. -/
def colimitToContinuousMap (c : Cocone X) (mc : Cocone (continuousMapDiagram K X))
    (hmc : IsColimit mc) : mc.pt → C(K, c.pt) :=
  hmc.desc
    { pt := C(K, c.pt)
      ι :=
        { app := fun n ↦ TypeCat.ofHom fun (f : C(K, X.obj n)) ↦ (c.ι.app n).hom.comp f
          naturality := fun {m n} f ↦ by
            dsimp [continuousMapDiagram]
            ext g k
            exact ConcreteCategory.congr_hom (c.w f) (g k) } }

theorem colimitToContinuousMap_ι_app (c : Cocone X) (mc : Cocone (continuousMapDiagram K X))
    (hmc : IsColimit mc) (n : ℕ) (f : C(K, X.obj n)) :
    colimitToContinuousMap K X c mc hmc (mc.ι.app n f) = (c.ι.app n).hom.comp f :=
  ConcreteCategory.congr_hom (hmc.fac _ n) f

/-- **Proposition 3.6 (`\label{tfact}`, part 1)**: For a compact space `K` and a sequential
colimit `c` of `T₁` spaces along closed embeddings, `τ : colim_{n ∈ ℕ} C(K, X_n) → C(K, c.pt)` is
bijective. -/
theorem colimitToContinuousMap_bijective [CompactSpace K] (c : Cocone X) (hc : IsColimit c)
    [∀ n : ℕ, T1Space (X.obj n)]
    (hstep : ∀ n : ℕ, Topology.IsClosedEmbedding (X.map (homOfLE (Nat.le_succ n))))
    (mc : Cocone (continuousMapDiagram K X)) (hmc : IsColimit mc) :
    Function.Bijective (colimitToContinuousMap K X c mc hmc) := by
  have hinj : ∀ n : ℕ, Function.Injective (c.ι.app n) :=
    injective_cocone_ι_app c hc fun k ↦ (hstep k).injective
  refine ⟨fun z₁ z₂ hz ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨m, f₁, rfl⟩ := Types.jointly_surjective_of_isColimit hmc z₁
    obtain ⟨n, f₂, rfl⟩ := Types.jointly_surjective_of_isColimit hmc z₂
    let f₁' : C(K, X.obj m) := f₁
    let f₂' : C(K, X.obj n) := f₂
    have hz' : (c.ι.app m).hom.comp f₁' = (c.ι.app n).hom.comp f₂' := by
      change colimitToContinuousMap K X c mc hmc (mc.ι.app m f₁') =
        colimitToContinuousMap K X c mc hmc (mc.ι.app n f₂') at hz
      rwa [colimitToContinuousMap_ι_app, colimitToContinuousMap_ι_app] at hz
    let r := max m n
    have hm : m ≤ r := le_max_left m n
    have hn : n ≤ r := le_max_right m n
    have hcomp : (X.map (homOfLE hm)).hom.comp f₁' =
        (X.map (homOfLE hn)).hom.comp f₂' := by
      ext k
      apply hinj r
      have h1 : c.ι.app r (X.map (homOfLE hm) (f₁' k)) = c.ι.app m (f₁' k) :=
        ConcreteCategory.congr_hom (c.w (homOfLE hm)) (f₁' k)
      have h2 : c.ι.app r (X.map (homOfLE hn) (f₂' k)) = c.ι.app n (f₂' k) :=
        ConcreteCategory.congr_hom (c.w (homOfLE hn)) (f₂' k)
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, h1, h2]
      exact DFunLike.congr_fun hz' k
    rw [Types.FilteredColimit.isColimit_eq_iff _ hmc]
    exact ⟨r, homOfLE hm, homOfLE hn, hcomp⟩
  · obtain ⟨n, f', rfl⟩ := exists_factor_through_stage c hc hstep f
    exact ⟨mc.ι.app n f', colimitToContinuousMap_ι_app K X c mc hmc n f'⟩

/-- Equivalence `colim_{n ∈ ℕ} C(K, X_n) ≃ C(K, c.pt)` from Proposition 3.6. -/
noncomputable def colimitToContinuousMapEquiv [CompactSpace K] (c : Cocone X) (hc : IsColimit c)
    [∀ n : ℕ, T1Space (X.obj n)]
    (hstep : ∀ n : ℕ, Topology.IsClosedEmbedding (X.map (homOfLE (Nat.le_succ n))))
    (mc : Cocone (continuousMapDiagram K X)) (hmc : IsColimit mc) :
    mc.pt ≃ C(K, c.pt) :=
  Equiv.ofBijective _ (colimitToContinuousMap_bijective K X c hc hstep mc hmc)

/-- **Proposition 3.6 (`\label{tfact}`, equivariance)**: The bijection `τ` is `G`-equivariant
with respect to the conjugation action `conjAct` on mapping spaces. -/
theorem colimitToContinuousMap_equivariant [MulAction G K] [ContinuousConstSMul G K]
    [∀ n : ℕ, MulAction G (X.obj n)] [∀ n : ℕ, ContinuousConstSMul G (X.obj n)]
    (hstepG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      X.map (homOfLE (Nat.le_succ n)) (g • x) = g • X.map (homOfLE (Nat.le_succ n)) x)
    (c : Cocone X) [MulAction G c.pt] [ContinuousConstSMul G c.pt]
    (hcG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      let ι : X.obj n → c.pt := (c.ι.app n).hom
      ι (g • x) = g • ι x)
    (mc : Cocone (continuousMapDiagram K X)) (hmc : IsColimit mc) (g : G) (z : mc.pt) :
    let actColim : mc.pt → mc.pt :=
      hmc.desc
        { pt := mc.pt
          ι :=
            { app := fun n ↦ TypeCat.ofHom fun (f : C(K, X.obj n)) ↦ mc.ι.app n (conjAct g f)
              naturality := fun {m n} e ↦ by
                dsimp [continuousMapDiagram]
                ext f
                have hle : m ≤ n := leOfHom e
                have heq : e = homOfLE hle := Subsingleton.elim _ _
                have hconj : (X.map e).hom.comp (conjAct g f) =
                    conjAct g ((X.map e).hom.comp f) := by
                  ext k
                  simp only [ContinuousMap.comp_apply, conjAct_apply]
                  rw [heq, map_homOfLE_smul X hstepG hle]
                change mc.ι.app n (conjAct g ((X.map e).hom.comp f)) =
                  mc.ι.app m (conjAct g f)
                rw [← hconj]
                exact ConcreteCategory.congr_hom (mc.w e) (conjAct g f) } }
    colimitToContinuousMap K X c mc hmc (actColim z) =
      conjAct g (colimitToContinuousMap K X c mc hmc z) := by
  intro actColim
  obtain ⟨n, f, rfl⟩ := Types.jointly_surjective_of_isColimit hmc z
  let f₀ : C(K, X.obj n) := f
  have hact : actColim (mc.ι.app n f₀) = mc.ι.app n (conjAct g f₀) := by
    dsimp only [actColim]
    exact ConcreteCategory.congr_hom (hmc.fac _ n) f₀
  change colimitToContinuousMap K X c mc hmc (actColim (mc.ι.app n f₀)) =
    conjAct g (colimitToContinuousMap K X c mc hmc (mc.ι.app n f₀))
  rw [hact, colimitToContinuousMap_ι_app, colimitToContinuousMap_ι_app]
  ext k
  simp only [ContinuousMap.comp_apply, conjAct_apply]
  exact hcG n g (f₀ (g⁻¹ • k))

/-- Sequential diagram `n ↦ EquivariantMap H K (X.obj n)` in `Type max u w` for a subgroup
`H ≤ G`. -/
@[expose] public def equivariantMapDiagram (H : Subgroup G) [MulAction G K]
    [∀ n : ℕ, MulAction G (X.obj n)]
    (hstepG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      X.map (homOfLE (Nat.le_succ n)) (g • x) = g • X.map (homOfLE (Nat.le_succ n)) x) :
    ℕ ⥤ Type max u w where
  obj n := EquivariantMap H K (X.obj n)
  map {m n} f := TypeCat.ofHom fun (g : EquivariantMap H K (X.obj m)) ↦
    ({ toContinuousMap := (X.map f).hom.comp g.toContinuousMap
       map_smul' := fun h k ↦ by
         have hle : m ≤ n := leOfHom f
         have heq : f = homOfLE hle := Subsingleton.elim _ _
         simp only [ContinuousMap.comp_apply, Subgroup.smul_def]
         rw [heq, ← map_homOfLE_smul X hstepG hle]
         exact congrArg (X.map (homOfLE hle)) (g.map_smul h k) } :
      EquivariantMap H K (X.obj n))
  map_id n := by
    ext (g : EquivariantMap H K (X.obj n))
    change ((X.map (𝟙 n)).hom.comp g.toContinuousMap) _ = g _
    simp
  map_comp {m n r} f g := by
    ext (h : EquivariantMap H K (X.obj m))
    change ((X.map (f ≫ g)).hom.comp h.toContinuousMap) _ =
      ((X.map g).hom.comp ((X.map f).hom.comp h.toContinuousMap)) _
    simp

/-- Canonical map `τ^H : colim_{n ∈ ℕ} EquivariantMap H K X_n → EquivariantMap H K c.pt`. -/
def colimitToEquivariantMap (H : Subgroup G) [MulAction G K] [∀ n : ℕ, MulAction G (X.obj n)]
    (hstepG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      X.map (homOfLE (Nat.le_succ n)) (g • x) = g • X.map (homOfLE (Nat.le_succ n)) x)
    (c : Cocone X) [MulAction G c.pt]
    (hcG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      let ι : X.obj n → c.pt := (c.ι.app n).hom
      ι (g • x) = g • ι x)
    (emc : Cocone (equivariantMapDiagram K X H hstepG)) (hemc : IsColimit emc) :
    emc.pt → EquivariantMap H K c.pt :=
  hemc.desc
    { pt := EquivariantMap H K c.pt
      ι :=
        { app := fun n ↦ TypeCat.ofHom fun (f : EquivariantMap H K (X.obj n)) ↦
            ({ toContinuousMap := (c.ι.app n).hom.comp f.toContinuousMap
               map_smul' := fun h k ↦ by
                 have hcGn := hcG n (h : G) (f.toContinuousMap k)
                 dsimp only at hcGn
                 simp only [ContinuousMap.comp_apply, Subgroup.smul_def]
                 rw [← hcGn]
                 exact congrArg (c.ι.app n) (f.map_smul h k) } :
              EquivariantMap H K c.pt)
          naturality := fun {m n} f ↦ by
            dsimp [equivariantMapDiagram]
            ext g k
            exact ConcreteCategory.congr_hom (c.w f) (g k) } }

theorem colimitToEquivariantMap_ι_app (H : Subgroup G) [MulAction G K]
    [∀ n : ℕ, MulAction G (X.obj n)]
    (hstepG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      X.map (homOfLE (Nat.le_succ n)) (g • x) = g • X.map (homOfLE (Nat.le_succ n)) x)
    (c : Cocone X) [MulAction G c.pt]
    (hcG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      let ι : X.obj n → c.pt := (c.ι.app n).hom
      ι (g • x) = g • ι x)
    (emc : Cocone (equivariantMapDiagram K X H hstepG)) (hemc : IsColimit emc)
    (n : ℕ) (f : EquivariantMap H K (X.obj n)) :
    (colimitToEquivariantMap K X H hstepG c hcG emc hemc (emc.ι.app n f)).toContinuousMap =
      (c.ι.app n).hom.comp f.toContinuousMap := by
  have h1 :
      colimitToEquivariantMap K X H hstepG c hcG emc hemc (emc.ι.app n f) =
        { toContinuousMap := (c.ι.app n).hom.comp f.toContinuousMap
          map_smul' := fun h k ↦ by
            have hcGn := hcG n (h : G) (f.toContinuousMap k)
            dsimp only at hcGn
            simp only [ContinuousMap.comp_apply, Subgroup.smul_def]
            rw [← hcGn]
            exact congrArg (c.ι.app n) (f.map_smul h k) } :=
    ConcreteCategory.congr_hom (hemc.fac _ n) f
  exact congrArg EquivariantMap.toContinuousMap h1

/-- **Proposition 3.6 (`\label{tfact}`, part 2)**: For every subgroup `H ≤ G` and compact
`G`-space `K`, `τ^H : colim_{n ∈ ℕ} EquivariantMap H K X_n ≃ EquivariantMap H K c.pt` is a
bijection. -/
noncomputable def colimitToEquivariantMapEquiv [CompactSpace K] (H : Subgroup G) [MulAction G K]
    [∀ n : ℕ, MulAction G (X.obj n)]
    (hstepG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      X.map (homOfLE (Nat.le_succ n)) (g • x) = g • X.map (homOfLE (Nat.le_succ n)) x)
    (c : Cocone X) (hc : IsColimit c) [∀ n : ℕ, T1Space (X.obj n)]
    [MulAction G c.pt]
    (hcG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      let ι : X.obj n → c.pt := (c.ι.app n).hom
      ι (g • x) = g • ι x)
    (hstep : ∀ n : ℕ, Topology.IsClosedEmbedding (X.map (homOfLE (Nat.le_succ n))))
    (emc : Cocone (equivariantMapDiagram K X H hstepG)) (hemc : IsColimit emc) :
    emc.pt ≃ EquivariantMap H K c.pt := by
  have hinj : ∀ n : ℕ, Function.Injective (c.ι.app n) :=
    injective_cocone_ι_app c hc fun k ↦ (hstep k).injective
  refine Equiv.ofBijective (colimitToEquivariantMap K X H hstepG c hcG emc hemc) ⟨?_, ?_⟩
  · intro z₁ z₂ hz
    obtain ⟨m, f₁, rfl⟩ := Types.jointly_surjective_of_isColimit hemc z₁
    obtain ⟨n, f₂, rfl⟩ := Types.jointly_surjective_of_isColimit hemc z₂
    let f₁' : EquivariantMap H K (X.obj m) := f₁
    let f₂' : EquivariantMap H K (X.obj n) := f₂
    have hcont : (c.ι.app m).hom.comp f₁'.toContinuousMap =
        (c.ι.app n).hom.comp f₂'.toContinuousMap := by
      have h1 := congrArg EquivariantMap.toContinuousMap hz
      change
        (colimitToEquivariantMap K X H hstepG c hcG emc hemc (emc.ι.app m f₁')).toContinuousMap =
          (colimitToEquivariantMap K X H hstepG c hcG emc hemc (emc.ι.app n f₂')).toContinuousMap
        at h1
      rwa [colimitToEquivariantMap_ι_app, colimitToEquivariantMap_ι_app] at h1
    let r := max m n
    have hm : m ≤ r := le_max_left m n
    have hn : n ≤ r := le_max_right m n
    have hcomp : (equivariantMapDiagram K X H hstepG).map (homOfLE hm) f₁' =
        (equivariantMapDiagram K X H hstepG).map (homOfLE hn) f₂' := by
      dsimp [equivariantMapDiagram]
      ext k
      apply hinj r
      have h1 : c.ι.app r (X.map (homOfLE hm) (f₁' k)) = c.ι.app m (f₁' k) :=
        ConcreteCategory.congr_hom (c.w (homOfLE hm)) (f₁' k)
      have h2 : c.ι.app r (X.map (homOfLE hn) (f₂' k)) = c.ι.app n (f₂' k) :=
        ConcreteCategory.congr_hom (c.w (homOfLE hn)) (f₂' k)
      change c.ι.app r (X.map (homOfLE hm) (f₁' k)) = c.ι.app r (X.map (homOfLE hn) (f₂' k))
      rw [h1, h2]
      exact DFunLike.congr_fun hcont k
    rw [Types.FilteredColimit.isColimit_eq_iff _ hemc]
    exact ⟨r, homOfLE hm, homOfLE hn, hcomp⟩
  · intro f
    obtain ⟨n, f', hf'⟩ := exists_factor_through_stage c hc hstep f.toContinuousMap
    let fH : EquivariantMap H K (X.obj n) :=
      { toContinuousMap := f'
        map_smul' := fun h k ↦ by
          apply hinj n
          have hcGn := hcG n (h : G) (f' k)
          dsimp only at hcGn
          have h1 : c.ι.app n (f' (h • k)) = f (h • k) :=
            DFunLike.congr_fun hf' (h • k)
          have h2 : c.ι.app n (h • f' k) = h • f k := by
            rw [Subgroup.smul_def, hcGn, Subgroup.smul_def]
            exact congrArg ((h : G) • ·) (DFunLike.congr_fun hf' k)
          rw [h1, h2, f.map_smul] }
    refine ⟨emc.ι.app n fH, ?_⟩
    ext k
    have h1 :
        (colimitToEquivariantMap K X H hstepG c hcG emc hemc (emc.ι.app n fH)).toContinuousMap =
          (c.ι.app n).hom.comp f' :=
      colimitToEquivariantMap_ι_app K X H hstepG c hcG emc hemc n fH
    exact (DFunLike.congr_fun h1 k).trans (DFunLike.congr_fun hf' k)

end SequentialMappingSpaces

end Papers.arxiv_2508_19037
