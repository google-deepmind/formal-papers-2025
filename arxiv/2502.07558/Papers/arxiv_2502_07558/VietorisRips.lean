module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Savostianov, Michael T. Schaub,
   Nicola Guglielmi, Francesco Tudisco, "Efficient Sparsification of Simplicial Complexes via
   Local Densities of States", arXiv:2502.07558 (v2), https://arxiv.org/abs/2502.07558. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2502_07558.Defs

/-!
# Vietoris–Rips Filtration and Two-Cluster Point Cloud Witness

Formalization of Section 5 ("Vietoris–Rips filtration") of `arXiv:2502.07558v2` (Savostianov,
Schaub, Guglielmi, Tudisco, *Efficient Sparsification of Simplicial Complexes via Local Densities
of States*) under standard Lean axioms:

1. **Closed Vietoris–Rips complex**: `closedVietorisRipsComplex` (`dist ≤ ε`), diameter
   characterization `Metric.diam (σ : Set X) ≤ ε`, and `Finite` face instance.
2. **Bridges to strict `vietorisRipsComplex`**: `< ε` into `≤ ε`, `≤ ε` into `< ε'`, and equality
   off the pairwise distance spectrum.
3. **Filtration & simplex-count monotonicity** in `ε` and subcomplex inclusion `L ≤ K`.
4. **Extremal regimes**: discreteness (`⊥`, `m_{k+1} = 0`) and saturation (`⊤`, binomial counts).
5. **Point-cloud & two-cluster `ℝ²` witness**: `pointCloudVR` (`PseudoMetricSpace.induced`) and
   `twoClusterPointCloud_filtration_witness`.

## Main declarations

- `closedVietorisRipsComplex`, `closedVietorisRipsComplex_def`,
  `mem_closedVietorisRipsComplex_iff`, `mem_closedVietorisRipsComplex_iff_diam_le`,
  `vietorisRipsComplex_le_closedVietorisRipsComplex`,
  `closedVietorisRipsComplex_le_vietorisRipsComplex`,
  `closedVietorisRipsComplex_eq_vietorisRipsComplex_of_ne`, `closedVietorisRipsComplex_mono`,
  `faceCount_le_of_le`, `faceCount_closedVietorisRipsComplex_mono`,
  `faceCount_closedVietorisRipsComplex_succ_eq_zero_of_lt_dist`,
  `closedVietorisRipsComplex_eq_top_of_diam_le`, `faceCount_top`,
  `faceCount_closedVietorisRipsComplex_eq_choose_of_diam_le`, `pointCloudVR`,
  `pointCloudVR_eq_closedVietorisRipsComplex_induced`, `twoClusterPointCloud`,
  `twoClusterPointCloud_filtration_witness` (all in `Papers.«arxiv-2502.07558»`).

## Source correspondence & formalization notes

- `ex_article.tex`: Section 5 (`\label{sec:benchmark}`,
  "Vietoris--Rips filtration", lines 587–603) and Figure 4 (`\label{fig:example}`).
- Statement discrepancies: None.
-/

public section

noncomputable section

open Finset

namespace Papers.arxiv_2502_07558

attribute [local instance] instFintypeRealizationCell

/-! ### 1. Closed Vietoris–Rips Complex -/

/-- Closed Vietoris–Rips complex on a pseudometric space `X` at threshold `ε ≥ 0`: a nonempty
finite subset `σ` is a face iff `dist x y ≤ ε` for all `x, y ∈ σ`. -/
def closedVietorisRipsComplex (X : Type*) [PseudoMetricSpace X] (ε : ℝ) (hε : 0 ≤ ε) :
    AbstractSimplicialComplex X where
  faces := {σ : Finset X | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ ε}
  isRelLowerSet_faces := fun {_} ⟨hσ, hdist⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, fun x hx y hy ↦ hdist x (hτσ hx) y (hτσ hy)⟩⟩
  singleton_mem x :=
    ⟨Finset.singleton_nonempty x, fun a ha b hb ↦ by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb, dist_self]; exact hε⟩

/-- Definitional face-set formula for `closedVietorisRipsComplex`. -/
theorem closedVietorisRipsComplex_def (X : Type*) [PseudoMetricSpace X] (ε : ℝ) (hε : 0 ≤ ε) :
    (closedVietorisRipsComplex X ε hε).faces =
      {σ : Finset X | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ ε} := by rfl

/-- Unfolding simp lemma for membership in `closedVietorisRipsComplex`. -/
@[simp, grind =]
theorem mem_closedVietorisRipsComplex_iff {X : Type*} [PseudoMetricSpace X] {ε : ℝ} {hε : 0 ≤ ε}
    {σ : Finset X} :
    σ ∈ closedVietorisRipsComplex X ε hε ↔
      σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ ε := by rfl

/-- Diameter characterization: `σ ∈ closedVietorisRipsComplex X ε hε` iff `σ` is nonempty and
`Metric.diam (σ : Set X) ≤ ε`. -/
theorem mem_closedVietorisRipsComplex_iff_diam_le {X : Type*} [PseudoMetricSpace X] {ε : ℝ}
    {hε : 0 ≤ ε} {σ : Finset X} :
    σ ∈ closedVietorisRipsComplex X ε hε ↔ σ.Nonempty ∧ Metric.diam (σ : Set X) ≤ ε := by
  rw [mem_closedVietorisRipsComplex_iff]
  refine ⟨fun ⟨hσ, hdist⟩ ↦ ⟨hσ, Metric.diam_le_of_forall_dist_le hε fun x hx y hy ↦
    hdist x hx y hy⟩, fun ⟨hσ, hdiam⟩ ↦ ⟨hσ, fun x hx y hy ↦
      (Metric.dist_le_diam_of_mem σ.finite_toSet.isBounded hx hy).trans hdiam⟩⟩

/-- Canonical `Finite` instance on faces of `closedVietorisRipsComplex` when `X` is finite. -/
scoped instance instFiniteFaceClosedVietorisRipsComplex {X : Type*} [PseudoMetricSpace X]
    [Finite X] (ε : ℝ) (hε : 0 ≤ ε) :
    Finite (TauCeti.SetLike.Face (closedVietorisRipsComplex X ε hε)) := by
  let _ : Fintype X := Fintype.ofFinite X
  exact Subtype.finite

attribute [local instance] instFiniteFaceClosedVietorisRipsComplex

/-! ### 2. Bridges to Strict Vietoris–Rips Complexes -/

/-- The strict Vietoris–Rips complex (`dist < ε`) is a subcomplex of the closed Vietoris–Rips
complex (`dist ≤ ε`) at the same scale `ε > 0`. -/
theorem vietorisRipsComplex_le_closedVietorisRipsComplex (X : Type*) [PseudoMetricSpace X]
    (ε : ℝ) (hε : 0 < ε) :
    AbstractSimplicialComplex.vietorisRipsComplex X ε hε ≤
      closedVietorisRipsComplex X ε hε.le := by
  intro σ (hσ : σ ∈ AbstractSimplicialComplex.vietorisRipsComplex X ε hε)
  rw [AbstractSimplicialComplex.mem_vietorisRipsComplex_iff] at hσ
  exact (mem_closedVietorisRipsComplex_iff).mpr ⟨hσ.1, fun x hx y hy ↦ (hσ.2 x hx y hy).le⟩

/-- For any `0 ≤ ε < ε'`, the closed Vietoris–Rips complex at scale `ε` lies inside the strict
Vietoris–Rips complex at scale `ε'`. -/
theorem closedVietorisRipsComplex_le_vietorisRipsComplex (X : Type*) [PseudoMetricSpace X]
    {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 < ε') (h : ε < ε') :
    closedVietorisRipsComplex X ε hε ≤
      AbstractSimplicialComplex.vietorisRipsComplex X ε' hε' := by
  intro σ (hσ : σ ∈ closedVietorisRipsComplex X ε hε)
  rw [mem_closedVietorisRipsComplex_iff] at hσ
  exact AbstractSimplicialComplex.mem_vietorisRipsComplex_iff.mpr
    ⟨hσ.1, fun x hx y hy ↦ lt_of_le_of_lt (hσ.2 x hx y hy) h⟩

/-- When no pairwise distance in `X` equals `ε > 0`, the closed and strict Vietoris–Rips
complexes at scale `ε` coincide. -/
theorem closedVietorisRipsComplex_eq_vietorisRipsComplex_of_ne (X : Type*) [PseudoMetricSpace X]
    {ε : ℝ} (hε : 0 < ε) (hne : ∀ x y : X, dist x y ≠ ε) :
    closedVietorisRipsComplex X ε hε.le =
      AbstractSimplicialComplex.vietorisRipsComplex X ε hε := by
  refine le_antisymm ?_ (vietorisRipsComplex_le_closedVietorisRipsComplex X ε hε)
  intro σ (hσ : σ ∈ closedVietorisRipsComplex X ε hε.le)
  rw [mem_closedVietorisRipsComplex_iff] at hσ
  exact AbstractSimplicialComplex.mem_vietorisRipsComplex_iff.mpr
    ⟨hσ.1, fun x hx y hy ↦ lt_of_le_of_ne (hσ.2 x hx y hy) (hne x y)⟩

/-! ### 3. Filtration and Simplex-Count Monotonicity -/

/-- Monotonicity of `closedVietorisRipsComplex` in the filtration radius `ε`. -/
theorem closedVietorisRipsComplex_mono (X : Type*) [PseudoMetricSpace X] {ε₁ ε₂ : ℝ}
    (h₁ : 0 ≤ ε₁) (h₂ : 0 ≤ ε₂) (h : ε₁ ≤ ε₂) :
    closedVietorisRipsComplex X ε₁ h₁ ≤ closedVietorisRipsComplex X ε₂ h₂ := by
  intro σ (hσ : σ ∈ closedVietorisRipsComplex X ε₁ h₁)
  rw [mem_closedVietorisRipsComplex_iff] at hσ
  exact mem_closedVietorisRipsComplex_iff.mpr ⟨hσ.1, fun x hx y hy ↦ (hσ.2 x hx y hy).trans h⟩

/-- Monotonicity of `AbstractSimplicialComplex.faceCount` under subcomplex inclusion `L ≤ K`. -/
theorem faceCount_le_of_le {ι : Type*} {L K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face L)] [Finite (TauCeti.SetLike.Face K)]
    (hLK : L ≤ K) (k : ℕ) :
    L.faceCount k ≤ K.faceCount k := by
  rw [← card_realizationCell_eq_faceCount, ← card_realizationCell_eq_faceCount]
  refine Fintype.card_le_of_injective
    (fun c : L.RealizationCell k ↦ (⟨⟨c.1.1, hLK c.1.2⟩, c.2⟩ : K.RealizationCell k)) ?_
  intro a b hab
  exact AbstractSimplicialComplex.RealizationCell.ext (congrArg (fun c ↦ c.1.1) hab)

/-- Simplex counts `m_k` of `closedVietorisRipsComplex` are nondecreasing in `ε`. -/
theorem faceCount_closedVietorisRipsComplex_mono (X : Type*) [PseudoMetricSpace X] [Finite X]
    {ε₁ ε₂ : ℝ} (h₁ : 0 ≤ ε₁) (h₂ : 0 ≤ ε₂) (h : ε₁ ≤ ε₂) (k : ℕ) :
    (closedVietorisRipsComplex X ε₁ h₁).faceCount k ≤
      (closedVietorisRipsComplex X ε₂ h₂).faceCount k :=
  faceCount_le_of_le (closedVietorisRipsComplex_mono X h₁ h₂ h) k

/-! ### 4. Small-`ε` Discreteness and Large-`ε` Diameter Saturation -/

/-- When `ε` is strictly smaller than every distinct pairwise distance in `X`, the closed
Vietoris–Rips complex collapses to the discrete complex `⊥` of singletons. -/
theorem closedVietorisRipsComplex_eq_bot_of_lt_dist (X : Type*) [PseudoMetricSpace X] {ε : ℝ}
    (hε : 0 ≤ ε) (hlt : ∀ x y : X, x ≠ y → ε < dist x y) :
    closedVietorisRipsComplex X ε hε = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro σ (hσ : σ ∈ closedVietorisRipsComplex X ε hε)
  rw [mem_closedVietorisRipsComplex_iff] at hσ
  obtain ⟨x, hx⟩ := hσ.1
  refine TauCeti.AbstractSimplicialComplex.mem_bot.mpr
    ⟨x, Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ ?_⟩⟩
  by_contra hyx
  exact absurd (hσ.2 x hx y hy) (not_le_of_gt (hlt x y (Ne.symm hyx)))

/-- When `ε` is strictly below every distinct pairwise distance in a finite space `X`, all
positive-order simplex counts `m_{k+1}` vanish. -/
theorem faceCount_closedVietorisRipsComplex_succ_eq_zero_of_lt_dist (X : Type*)
    [PseudoMetricSpace X] [Finite X] {ε : ℝ} (hε : 0 ≤ ε)
    (hlt : ∀ x y : X, x ≠ y → ε < dist x y) (k : ℕ) :
    (closedVietorisRipsComplex X ε hε).faceCount (k + 1) = 0 := by
  have hbot := closedVietorisRipsComplex_eq_bot_of_lt_dist X hε hlt
  have hempty : IsEmpty ((closedVietorisRipsComplex X ε hε).RealizationCell (k + 1)) :=
    ⟨fun c ↦ by
      have hc : c.1.1 ∈ (⊥ : AbstractSimplicialComplex X) := by rw [← hbot]; exact c.1.2
      obtain ⟨v, hv⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hc
      have hcard := c.2
      rw [hv, Finset.card_singleton] at hcard; omega⟩
  rw [← card_realizationCell_eq_faceCount]
  exact Fintype.card_eq_zero

/-- If every pair of points in `X` has distance at most `ε`, then every nonempty finite subset is
a face (`closedVietorisRipsComplex X ε hε = ⊤`). -/
theorem closedVietorisRipsComplex_eq_top_of_forall_dist_le (X : Type*) [PseudoMetricSpace X]
    {ε : ℝ} (hε : 0 ≤ ε) (hdist : ∀ x y : X, dist x y ≤ ε) :
    closedVietorisRipsComplex X ε hε = ⊤ :=
  le_antisymm le_top fun σ (hσ : σ ∈ (⊤ : AbstractSimplicialComplex X)) ↦
    mem_closedVietorisRipsComplex_iff.mpr
      ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mp hσ, fun x _ y _ ↦ hdist x y⟩

/-- Diameter saturation: on a finite pseudometric space `X`, if
`Metric.diam (Set.univ : Set X) ≤ ε`, then `closedVietorisRipsComplex X ε hε = ⊤`. -/
theorem closedVietorisRipsComplex_eq_top_of_diam_le (X : Type*) [PseudoMetricSpace X] [Finite X]
    {ε : ℝ} (hε : 0 ≤ ε) (hdiam : Metric.diam (Set.univ : Set X) ≤ ε) :
    closedVietorisRipsComplex X ε hε = ⊤ :=
  closedVietorisRipsComplex_eq_top_of_forall_dist_le X hε fun x y ↦
    (Metric.dist_le_diam_of_mem (Set.toFinite (Set.univ : Set X)).isBounded
      (Set.mem_univ x) (Set.mem_univ y)).trans hdiam

/-- Canonical `Finite` instance on faces of `⊤ : AbstractSimplicialComplex X` for finite `X`. -/
scoped instance instFiniteFaceTop {X : Type*} [Finite X] :
    Finite (TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex X)) := by
  let _ : Fintype X := Fintype.ofFinite X
  exact Subtype.finite

attribute [local instance] instFiniteFaceTop

/-- The full complex `⊤` on a finite vertex type `X` has `(Fintype.card X).choose (k + 1)`
`k`-simplices. -/
theorem faceCount_top (X : Type*) [Fintype X] (k : ℕ) :
    (⊤ : AbstractSimplicialComplex X).faceCount k = (Fintype.card X).choose (k + 1) := by
  classical
  rw [← card_realizationCell_eq_faceCount]
  let e : (⊤ : AbstractSimplicialComplex X).RealizationCell k ≃
      ↥((Finset.univ : Finset X).powersetCard (k + 1)) :=
    ⟨fun c ↦ ⟨c.1.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, c.2⟩⟩,
     fun s ↦ ⟨⟨s.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
       (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp s.2).2]; omega))⟩,
       (Finset.mem_powersetCard.mp s.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- Once `Metric.diam (Set.univ : Set X) ≤ ε`, the closed Vietoris–Rips complex attains the full
binomial simplex count `(Fintype.card X).choose (k + 1)`. -/
theorem faceCount_closedVietorisRipsComplex_eq_choose_of_diam_le (X : Type*)
    [PseudoMetricSpace X] [Fintype X] {ε : ℝ} (hε : 0 ≤ ε)
    (hdiam : Metric.diam (Set.univ : Set X) ≤ ε) (k : ℕ) :
    (closedVietorisRipsComplex X ε hε).faceCount k = (Fintype.card X).choose (k + 1) := by
  have htop := closedVietorisRipsComplex_eq_top_of_diam_le X hε hdiam
  have hcard : (closedVietorisRipsComplex X ε hε).faceCount k =
      (⊤ : AbstractSimplicialComplex X).faceCount k :=
    le_antisymm (faceCount_le_of_le (le_of_eq htop) k)
      (faceCount_le_of_le (le_of_eq htop.symm) k)
  exact hcard.trans (faceCount_top X k)

/-! ### 5. Point-Cloud Vietoris–Rips Complex and Two-Cluster Witness -/

/-- Indexed closed Vietoris–Rips complex `pointCloudVR pts ε hε` of a point cloud `pts : ι → M`,
keeping vertex indices in `ι` distinct even if points collide in `M`. -/
def pointCloudVR {ι M : Type*} [PseudoMetricSpace M] (pts : ι → M) (ε : ℝ) (hε : 0 ≤ ε) :
    AbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ.Nonempty ∧ ∀ i ∈ σ, ∀ j ∈ σ, dist (pts i) (pts j) ≤ ε}
  isRelLowerSet_faces := fun {_} ⟨hσ, hdist⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, fun i hi j hj ↦ hdist i (hτσ hi) j (hτσ hj)⟩⟩
  singleton_mem i :=
    ⟨Finset.singleton_nonempty i, fun a ha b hb ↦ by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb, dist_self]; exact hε⟩

/-- Definitional face-set formula for `pointCloudVR`. -/
theorem pointCloudVR_def {ι M : Type*} [PseudoMetricSpace M] (pts : ι → M) (ε : ℝ)
    (hε : 0 ≤ ε) :
    (pointCloudVR pts ε hε).faces =
      {σ : Finset ι | σ.Nonempty ∧ ∀ i ∈ σ, ∀ j ∈ σ, dist (pts i) (pts j) ≤ ε} := by rfl

/-- Unfolding simp lemma for membership in `pointCloudVR`. -/
@[simp, grind =]
theorem mem_pointCloudVR_iff {ι M : Type*} [PseudoMetricSpace M] {pts : ι → M} {ε : ℝ}
    {hε : 0 ≤ ε} {σ : Finset ι} :
    σ ∈ pointCloudVR pts ε hε ↔
      σ.Nonempty ∧ ∀ i ∈ σ, ∀ j ∈ σ, dist (pts i) (pts j) ≤ ε := by rfl

/-- `pointCloudVR pts ε hε` equals `closedVietorisRipsComplex` on `ι` equipped with the pullback
pseudometric `PseudoMetricSpace.induced pts inferInstance`. -/
theorem pointCloudVR_eq_closedVietorisRipsComplex_induced {ι M : Type*} [PseudoMetricSpace M]
    (pts : ι → M) (ε : ℝ) (hε : 0 ≤ ε) :
    pointCloudVR pts ε hε =
      @closedVietorisRipsComplex ι (PseudoMetricSpace.induced pts inferInstance) ε hε :=
  SetLike.ext fun σ ↦ by
    rw [mem_pointCloudVR_iff, @mem_closedVietorisRipsComplex_iff ι
      (PseudoMetricSpace.induced pts inferInstance)]; rfl

/-- Canonical `Finite` instance on faces of `pointCloudVR` when the index type `ι` is finite. -/
scoped instance instFiniteFacePointCloudVR {ι M : Type*} [PseudoMetricSpace M] [Finite ι]
    (pts : ι → M) (ε : ℝ) (hε : 0 ≤ ε) :
    Finite (TauCeti.SetLike.Face (pointCloudVR pts ε hε)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact Subtype.finite

attribute [local instance] instFiniteFacePointCloudVR

/-- Monotonicity of `pointCloudVR` in the filtration radius `ε`. -/
theorem pointCloudVR_mono {ι M : Type*} [PseudoMetricSpace M] (pts : ι → M) {ε₁ ε₂ : ℝ}
    (h₁ : 0 ≤ ε₁) (h₂ : 0 ≤ ε₂) (h : ε₁ ≤ ε₂) :
    pointCloudVR pts ε₁ h₁ ≤ pointCloudVR pts ε₂ h₂ :=
  fun _ (hσ : _ ∈ pointCloudVR pts ε₁ h₁) ↦
    mem_pointCloudVR_iff.mpr ⟨(mem_pointCloudVR_iff.mp hσ).1,
      fun i hi j hj ↦ ((mem_pointCloudVR_iff.mp hσ).2 i hi j hj).trans h⟩

/-- Simplex counts of `pointCloudVR` are nondecreasing in `ε`. -/
theorem faceCount_pointCloudVR_mono {ι M : Type*} [PseudoMetricSpace M] [Finite ι]
    (pts : ι → M) {ε₁ ε₂ : ℝ} (h₁ : 0 ≤ ε₁) (h₂ : 0 ≤ ε₂) (h : ε₁ ≤ ε₂) (k : ℕ) :
    (pointCloudVR pts ε₁ h₁).faceCount k ≤ (pointCloudVR pts ε₂ h₂).faceCount k :=
  faceCount_le_of_le (pointCloudVR_mono pts h₁ h₂ h) k

/-- Distinct indices `i, j` whose embedded points collide (`pts i = pts j`) still form an edge
`{i, j}` in `pointCloudVR pts ε hε` for every `ε ≥ 0`. -/
theorem pair_mem_pointCloudVR_of_eq {ι M : Type*} [PseudoMetricSpace M] [DecidableEq ι]
    {pts : ι → M} {ε : ℝ} (hε : 0 ≤ ε) {i j : ι} (hij : pts i = pts j) :
    ({i, j} : Finset ι) ∈ pointCloudVR pts ε hε := by
  refine mem_pointCloudVR_iff.mpr ⟨Finset.insert_nonempty i {j}, fun a ha b hb ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hij, hε]

/-- Four-point two-cluster point cloud in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`): points `0, 1` lie
near `(0, 0)` and points `2, 3` lie near `3 • (1, 1) = (3, 3)`. -/
def twoClusterPointCloud : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0]
  | 1 => !₂[1, 0]
  | 2 => !₂[3, 3]
  | 3 => !₂[2, 3]

private lemma twoClusterPointCloud_dist_sq (i j : Fin 4) :
    dist (twoClusterPointCloud i) (twoClusterPointCloud j) ^ 2 =
      (twoClusterPointCloud i 0 - twoClusterPointCloud j 0) ^ 2 +
        (twoClusterPointCloud i 1 - twoClusterPointCloud j 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma twoClusterPointCloud_zero_lt_dist {i j : Fin 4} (hij : i ≠ j) :
    0 < dist (twoClusterPointCloud i) (twoClusterPointCloud j) := by
  have hsq : 0 < dist (twoClusterPointCloud i) (twoClusterPointCloud j) ^ 2 := by
    rw [twoClusterPointCloud_dist_sq]
    fin_cases i <;> fin_cases j <;> simp_all [twoClusterPointCloud] <;> norm_num
  nlinarith [dist_nonneg (x := twoClusterPointCloud i) (y := twoClusterPointCloud j)]

private lemma twoClusterPointCloud_dist_le_one_iff (i j : Fin 4) :
    dist (twoClusterPointCloud i) (twoClusterPointCloud j) ≤ 1 ↔
      (i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) := by
  rw [← sq_le_sq₀ dist_nonneg zero_le_one, one_pow, twoClusterPointCloud_dist_sq]
  fin_cases i <;> fin_cases j <;> simp [twoClusterPointCloud] <;> norm_num

private lemma twoClusterPointCloud_dist_le_six (i j : Fin 4) :
    dist (twoClusterPointCloud i) (twoClusterPointCloud j) ≤ 6 := by
  rw [← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 6), twoClusterPointCloud_dist_sq]
  fin_cases i <;> fin_cases j <;> simp [twoClusterPointCloud] <;> norm_num

private def twoClusterAdj1 (i j : Fin 4) : Bool :=
  decide (i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))

private def twoClusterSimplexCount1Dec (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin 4))).filter fun σ ↦
    σ.Nonempty ∧ σ.card = k + 1 ∧ ∀ i ∈ σ, ∀ j ∈ σ, twoClusterAdj1 i j = true).card

private lemma faceCount_pointCloudVR_twoCluster_one (k : ℕ) :
    (pointCloudVR twoClusterPointCloud 1 zero_le_one).faceCount k =
      twoClusterSimplexCount1Dec k := by
  classical
  rw [← card_realizationCell_eq_faceCount, twoClusterSimplexCount1Dec, ← Fintype.card_coe]
  let S := (Finset.univ : Finset (Finset (Fin 4))).filter fun σ ↦
    σ.Nonempty ∧ σ.card = k + 1 ∧ ∀ i ∈ σ, ∀ j ∈ σ, twoClusterAdj1 i j = true
  have hmem : ∀ {σ : Finset (Fin 4)}, σ ∈ S ↔
      σ ∈ pointCloudVR twoClusterPointCloud 1 zero_le_one ∧ σ.card = k + 1 := fun {σ} ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_pointCloudVR_iff,
      twoClusterAdj1, decide_eq_true_eq, twoClusterPointCloud_dist_le_one_iff]
    tauto
  exact Fintype.card_congr
    { toFun := fun c ↦ ⟨c.1.1, hmem.mpr ⟨c.1.2, c.2⟩⟩
      invFun := fun s ↦ ⟨⟨s.1, (hmem.mp s.2).1⟩, (hmem.mp s.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Cluster-center distance witness for `twoClusterPointCloud`: cluster 1 lies within unit
radius of `0` and cluster 2 lies within unit radius of `3 • !₂[1, 1]`. -/
theorem twoClusterPointCloud_cluster_radii :
    twoClusterPointCloud 0 = !₂[0, 0] ∧ dist (twoClusterPointCloud 1) !₂[0, 0] = 1 ∧
      twoClusterPointCloud 2 = (3 : ℝ) • !₂[1, 1] ∧
      dist (twoClusterPointCloud 3) ((3 : ℝ) • !₂[1, 1]) = 1 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ dist_nonneg zero_le_one, one_pow, EuclideanSpace.dist_sq_eq,
      Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    simp [twoClusterPointCloud]
  · ext i; fin_cases i <;> norm_num [twoClusterPointCloud]
  · rw [← sq_eq_sq₀ dist_nonneg zero_le_one, one_pow, EuclideanSpace.dist_sq_eq,
      Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    norm_num [twoClusterPointCloud]

/-- Non-vacuity filtration witness on `twoClusterPointCloud` across radii `ε = 0`, `ε = 1`, and
`ε = 6`: simplex counts grow strictly from discrete points (`m₁ = 0`) to two within-cluster edges
(`m₁ = 2, m₂ = 0`) to the full `3`-simplex `K₄` (`m₁ = 6, m₂ = 4, m₃ = 1`). -/
theorem twoClusterPointCloud_filtration_witness :
    let K0 := pointCloudVR twoClusterPointCloud 0 le_rfl
    let K1 := pointCloudVR twoClusterPointCloud 1 zero_le_one
    let K6 := pointCloudVR twoClusterPointCloud 6 (by norm_num)
    K0 ≤ K1 ∧ K1 ≤ K6 ∧
      (K0.faceCount 0 = 4 ∧ K0.faceCount 1 = 0 ∧ K0.faceCount 2 = 0 ∧ K0.faceCount 3 = 0) ∧
      (K1.faceCount 0 = 4 ∧ K1.faceCount 1 = 2 ∧ K1.faceCount 2 = 0 ∧ K1.faceCount 3 = 0) ∧
      (K6.faceCount 0 = 4 ∧ K6.faceCount 1 = 6 ∧ K6.faceCount 2 = 4 ∧ K6.faceCount 3 = 1) ∧
      (K0.faceCount 1 < K1.faceCount 1 ∧
        K1.faceCount 1 < K6.faceCount 1 ∧
        K1.faceCount 2 < K6.faceCount 2 ∧
        K1.faceCount 3 < K6.faceCount 3) := by
  intro K0 K1 K6
  have h01 : K0 ≤ K1 := pointCloudVR_mono twoClusterPointCloud le_rfl zero_le_one zero_le_one
  have h16 : K1 ≤ K6 :=
    pointCloudVR_mono twoClusterPointCloud zero_le_one (by norm_num) (by norm_num)
  have hK0_0 : K0.faceCount 0 = 4 := by
    rw [← card_realizationCell_eq_faceCount]
    exact (Fintype.card_congr (Equiv.mk (fun c ↦ c.vertexEmbedding 0)
      (AbstractSimplicialComplex.RealizationCell.vertex K0) (fun c ↦ c.eq_vertex.symm)
      (fun i ↦ AbstractSimplicialComplex.RealizationCell.vertexEmbedding_vertex i 0))).trans
      (Fintype.card_fin 4)
  have hK0_succ : ∀ k, K0.faceCount (k + 1) = 0 := fun k ↦ by
    have hm := pointCloudVR_eq_closedVietorisRipsComplex_induced twoClusterPointCloud 0 le_rfl
    refine le_antisymm (le_trans (faceCount_le_of_le (le_of_eq hm) (k + 1)) ?_) (Nat.zero_le _)
    exact (@faceCount_closedVietorisRipsComplex_succ_eq_zero_of_lt_dist (Fin 4)
      (PseudoMetricSpace.induced twoClusterPointCloud inferInstance) _ 0 le_rfl
      (fun _ _ hij ↦ twoClusterPointCloud_zero_lt_dist hij) k).le
  have hK6_eq : K6 = ⊤ := le_antisymm le_top fun σ (hσ : σ ∈ (⊤ : AbstractSimplicialComplex _)) ↦
    mem_pointCloudVR_iff.mpr ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mp hσ,
      fun i _ j _ ↦ twoClusterPointCloud_dist_le_six i j⟩
  have hK6_c (k : ℕ) : K6.faceCount k = (4 : ℕ).choose (k + 1) := by
    have hcard := le_antisymm (faceCount_le_of_le (le_of_eq hK6_eq) k)
      (faceCount_le_of_le (le_of_eq hK6_eq.symm) k)
    rw [hcard, faceCount_top (Fin 4) k, Fintype.card_fin]
  have hK0_1 : K0.faceCount 1 = 0 := hK0_succ 0
  have hK1_c : K1.faceCount 0 = 4 ∧ K1.faceCount 1 = 2 ∧
      K1.faceCount 2 = 0 ∧ K1.faceCount 3 = 0 := by
    dsimp only [K1]; simp only [faceCount_pointCloudVR_twoCluster_one]; decide
  have hK6_counts : K6.faceCount 0 = 4 ∧ K6.faceCount 1 = 6 ∧
      K6.faceCount 2 = 4 ∧ K6.faceCount 3 = 1 := by
    simp only [hK6_c]; decide
  refine ⟨h01, h16, ⟨hK0_0, hK0_1, hK0_succ 1, hK0_succ 2⟩, hK1_c, hK6_counts, ?_⟩
  omega

end Papers.arxiv_2502_07558
