module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Set-valued metrics and generalized Hausdorff distances", arXiv:2503.10815
(2026-03-11), https://arxiv.org/abs/2503.10815. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2503_10815.RelationalHausdorff
public import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Geometric Distances Between Metric Spaces and Non-sv-Metrizable Spaces

Formalizes Section 4 (`Definition` of $(H, \mathcal{G})$-, $\mathrm{UR}(R, \mathcal{G})$-, and
$\mathrm{CUR}(\mathcal{R}, \mathcal{G})$-geometric distances and `Question GHDQuestion3(i)`) from
Earnest Akofor, *Set-valued metrics and generalized Hausdorff distances* (`arXiv:2503.10815`,
`2026-03-11`).

## Main declarations

- `IsSimultaneousEmbedding`: simultaneous topological embeddings $(I, J)$ of metric spaces $X$ and
  $Y$ into an ambient metric space $Z$.
- `geometricSetDist`, `hausdorffGeometricDist`, `upperRelGeometricDist`,
  `collectiveUpperRelGeometricDist`: the $(H, \mathcal{G})$-, $\mathrm{UR}(R, \mathcal{G})$-, and
  $\mathrm{CUR}(\mathcal{R}, \mathcal{G})$-geometric distances across a universe-polymorphic
  class $\mathrm{Met}$ of ambient metric spaces and admissible embedding pairs $\mathcal{G}$.
- `hausdorffGeometricDist_isometry_eq_ghDist`: exact identification of the isometric
  compact-space $(H, \mathcal{G})$-geometric distance with Mathlib's `GromovHausdorff.ghDist`
  via `GromovHausdorff.OptimalGHCoupling`.
- `hausdorffGeometricDist_le_upperRelGeometricDist`, `upperRelGeometricDist_hausdorffRel_eq`:
  comparison for complete relational geometric distances and exact recovery for `hausdorffRel`
  when ambient spaces are compact.
- `geometricDist_Icc_zero_one_zero_three`: non-degenerate witness showing that the Hausdorff,
  Gromov--Hausdorff, and $R_H$-geometric distances between $[0, 1]$ and $[0, 3]$ all equal $1$.
- `t1Space_of_isSVMetrizable`, `not_isSVMetrizable_indiscrete_bool`: every sv-metrizable space is
  $T_1$, resolving the first half of `Question GHDQuestion3(i)` negatively for the indiscrete
  two-point space.

## Source correspondence

- `SvMetricsGenHausDist.tex` (Section 4, lines 681–714):
  - `Definition 4.1 (GHDextends)` (`lines 681–706`: `IsSimultaneousEmbedding`, `geometricSetDist`,
    `hausdorffGeometricDist`, `upperRelGeometricDist`, `collectiveUpperRelGeometricDist`,
    `hausdorffGeometricDist_isometry_eq_ghDist`,
    `hausdorffGeometricDist_le_upperRelGeometricDist`, `upperRelGeometricDist_hausdorffRel_eq`)
  - `Question 4.2 (GHDQuestion3)` (`t1Space_of_isSVMetrizable`,
    `not_isSVMetrizable_indiscrete_bool`; the converse openness question in `(i)` and uniformity
    question `(ii)` remain open in the source).
-/

public section

namespace Papers.arxiv_2503_10815

open Bornology Filter GromovHausdorff Metric Set TopologicalSpace Topology

/-! ### Simultaneous Embeddings and Geometric Distances (`lines 623–648`) -/

section GeometricDistances

universe u v w

/-- A pair of maps `I : X → Z` and `J : Y → Z` is a simultaneous topological embedding into `Z`.
-/
@[expose]
def IsSimultaneousEmbedding {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (I : X → Z) (J : Y → Z) : Prop :=
  Topology.IsEmbedding I ∧ Topology.IsEmbedding J

/-- Definitional unfolding of `IsSimultaneousEmbedding`. -/
theorem isSimultaneousEmbedding_def {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (I : X → Z) (J : Y → Z) :
    IsSimultaneousEmbedding I J = (Topology.IsEmbedding I ∧ Topology.IsEmbedding J) := rfl

@[simp, grind =]
theorem isSimultaneousEmbedding_iff {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {I : X → Z} {J : Y → Z} :
    IsSimultaneousEmbedding I J ↔ Topology.IsEmbedding I ∧ Topology.IsEmbedding J := Iff.rfl

theorem isSimultaneousEmbedding_of_isometry {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] {I : X → Z} {J : Y → Z}
    (hI : Isometry I) (hJ : Isometry J) : IsSimultaneousEmbedding I J :=
  ⟨hI.isEmbedding, hJ.isEmbedding⟩

/-- General geometric distance between nonempty metric spaces `X` and `Y` over a class `Met` of
ambient metric spaces `Z : Type w`, a family `𝒢` of admissible embedding pairs `(I, J)` with
bounded images, and an ambient set-distance `D Z : BoundedCloseds Z → BoundedCloseds Z → ℝ`. -/
@[expose]
noncomputable def geometricSetDist
    (X : Type u) (Y : Type v) [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y]
    (Met : ∀ (Z : Type w) [MetricSpace Z], Prop)
    (𝒢 : ∀ (Z : Type w) [MetricSpace Z], (X → Z) → (Y → Z) → Prop)
    (D : ∀ (Z : Type w) [MetricSpace Z], BoundedCloseds Z → BoundedCloseds Z → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (Z : Type w) (mZ : MetricSpace Z), let _ := mZ
    ∃ (I : X → Z) (J : Y → Z) (hI : IsBounded (Set.range I)) (hJ : IsBounded (Set.range J)),
      Met Z ∧ 𝒢 Z I J ∧ IsSimultaneousEmbedding I J ∧
        r = D Z (BoundedCloseds.ofParam I hI) (BoundedCloseds.ofParam J hJ)}

/-- Definitional unfolding of `geometricSetDist`. -/
theorem geometricSetDist_def
    (X : Type u) (Y : Type v) [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y]
    (Met : ∀ (Z : Type w) [MetricSpace Z], Prop)
    (𝒢 : ∀ (Z : Type w) [MetricSpace Z], (X → Z) → (Y → Z) → Prop)
    (D : ∀ (Z : Type w) [MetricSpace Z], BoundedCloseds Z → BoundedCloseds Z → ℝ) :
    geometricSetDist X Y Met 𝒢 D =
      sInf {r : ℝ | ∃ (Z : Type w) (mZ : MetricSpace Z), let _ := mZ
        ∃ (I : X → Z) (J : Y → Z) (hI : IsBounded (Set.range I)) (hJ : IsBounded (Set.range J)),
          Met Z ∧ 𝒢 Z I J ∧ IsSimultaneousEmbedding I J ∧
            r = D Z (BoundedCloseds.ofParam I hI) (BoundedCloseds.ofParam J hJ)} := rfl

theorem geometricSetDist_nonneg
    (X : Type u) (Y : Type v) [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y]
    {Met : ∀ (Z : Type w) [MetricSpace Z], Prop}
    {𝒢 : ∀ (Z : Type w) [MetricSpace Z], (X → Z) → (Y → Z) → Prop}
    {D : ∀ (Z : Type w) [MetricSpace Z], BoundedCloseds Z → BoundedCloseds Z → ℝ}
    (hD : ∀ (Z : Type w) [MetricSpace Z] (A B : BoundedCloseds Z), 0 ≤ D Z A B) :
    0 ≤ geometricSetDist X Y Met 𝒢 D := by
  rw [geometricSetDist_def]
  refine Real.sInf_nonneg ?_
  rintro r ⟨Z, mZ, I, J, hI, hJ, _, _, _, rfl⟩
  let _ := mZ
  exact hD Z _ _

theorem geometricSetDist_le
    {X : Type u} {Y : Type v} [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y]
    {Met : ∀ (Z : Type w) [MetricSpace Z], Prop}
    {𝒢 : ∀ (Z : Type w) [MetricSpace Z], (X → Z) → (Y → Z) → Prop}
    {D : ∀ (Z : Type w) [MetricSpace Z], BoundedCloseds Z → BoundedCloseds Z → ℝ}
    (hD : ∀ (Z : Type w) [MetricSpace Z] (A B : BoundedCloseds Z), 0 ≤ D Z A B)
    {Z : Type w} [mZ : MetricSpace Z] {I : X → Z} {J : Y → Z}
    (hI : IsBounded (Set.range I)) (hJ : IsBounded (Set.range J))
    (hMet : Met Z) (h𝒢 : 𝒢 Z I J) (hEmb : IsSimultaneousEmbedding I J) :
    geometricSetDist X Y Met 𝒢 D ≤
      D Z (BoundedCloseds.ofParam I hI) (BoundedCloseds.ofParam J hJ) := by
  rw [geometricSetDist_def]
  refine csInf_le ⟨0, ?_⟩ ⟨Z, mZ, I, J, hI, hJ, hMet, h𝒢, hEmb, rfl⟩
  rintro r ⟨Z', mZ', I', J', hI', hJ', _, _, _, rfl⟩
  let _ := mZ'
  exact hD Z' _ _

/-- The $(H, \mathcal{G})$-geometric distance $d_{H, \mathcal{G}}(X, Y)$ (`Eq. (630)`). -/
@[expose]
noncomputable def hausdorffGeometricDist
    (X : Type u) (Y : Type v) [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y]
    (Met : ∀ (Z : Type w) [MetricSpace Z], Prop)
    (𝒢 : ∀ (Z : Type w) [MetricSpace Z], (X → Z) → (Y → Z) → Prop) : ℝ :=
  geometricSetDist X Y Met 𝒢 (fun Z _ A B ↦ @hausdorffDist Z _ (A : Set Z) B)

/-- Definitional unfolding of `hausdorffGeometricDist`. -/
theorem hausdorffGeometricDist_def
    (X : Type u) (Y : Type v) [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y]
    (Met : ∀ (Z : Type w) [MetricSpace Z], Prop)
    (𝒢 : ∀ (Z : Type w) [MetricSpace Z], (X → Z) → (Y → Z) → Prop) :
    hausdorffGeometricDist X Y Met 𝒢 =
      geometricSetDist X Y Met 𝒢 (fun Z _ A B ↦ @hausdorffDist Z _ (A : Set Z) B) := rfl

theorem hausdorffGeometricDist_nonneg
    (X : Type u) (Y : Type v) [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y]
    (Met : ∀ (Z : Type w) [MetricSpace Z], Prop)
    (𝒢 : ∀ (Z : Type w) [MetricSpace Z], (X → Z) → (Y → Z) → Prop) :
    0 ≤ hausdorffGeometricDist X Y Met 𝒢 :=
  geometricSetDist_nonneg X Y (fun _ _ _ _ ↦ hausdorffDist_nonneg)

/-- The $\mathrm{UR}(R, \mathcal{G})$-geometric distance $d^R_{\mathcal{G}}(X, Y)$
(`Eq. (640)`). -/
@[expose]
noncomputable def upperRelGeometricDist
    (X : Type u) (Y : Type v) [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y]
    (Met : ∀ (Z : Type w) [MetricSpace Z], Prop)
    (𝒢 : ∀ (Z : Type w) [MetricSpace Z], (X → Z) → (Y → Z) → Prop)
    (R : ∀ (Z : Type w) [MetricSpace Z], BoundedCloseds Z → BoundedCloseds Z → Set (Z × Z)) :
    ℝ :=
  geometricSetDist X Y Met 𝒢 (fun Z _ ↦ upperRelDist (R Z))

/-- Definitional unfolding of `upperRelGeometricDist`. -/
theorem upperRelGeometricDist_def
    (X : Type u) (Y : Type v) [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y]
    (Met : ∀ (Z : Type w) [MetricSpace Z], Prop)
    (𝒢 : ∀ (Z : Type w) [MetricSpace Z], (X → Z) → (Y → Z) → Prop)
    (R : ∀ (Z : Type w) [MetricSpace Z], BoundedCloseds Z → BoundedCloseds Z → Set (Z × Z)) :
    upperRelGeometricDist X Y Met 𝒢 R =
      geometricSetDist X Y Met 𝒢 (fun Z _ ↦ upperRelDist (R Z)) := rfl

theorem upperRelGeometricDist_nonneg
    (X : Type u) (Y : Type v) [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y]
    (Met : ∀ (Z : Type w) [MetricSpace Z], Prop)
    (𝒢 : ∀ (Z : Type w) [MetricSpace Z], (X → Z) → (Y → Z) → Prop)
    (R : ∀ (Z : Type w) [MetricSpace Z], BoundedCloseds Z → BoundedCloseds Z → Set (Z × Z)) :
    0 ≤ upperRelGeometricDist X Y Met 𝒢 R :=
  geometricSetDist_nonneg X Y (fun Z _ ↦ upperRelDist_nonneg (R Z))

/-- The $\mathrm{CUR}(\mathcal{R}, \mathcal{G})$-geometric distance
$d^{\mathcal{R}}_{\mathcal{G}}(X, Y)$ (`Eq. (644)`). -/
@[expose]
noncomputable def collectiveUpperRelGeometricDist
    (X : Type u) (Y : Type v) [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y]
    (Met : ∀ (Z : Type w) [MetricSpace Z], Prop)
    (𝒢 : ∀ (Z : Type w) [MetricSpace Z], (X → Z) → (Y → Z) → Prop)
    (ℛ : ∀ (Z : Type w) [MetricSpace Z],
      Set (BoundedCloseds Z → BoundedCloseds Z → Set (Z × Z))) : ℝ :=
  geometricSetDist X Y Met 𝒢 (fun Z _ ↦ collectiveUpperRelDist (ℛ Z))

/-- Definitional unfolding of `collectiveUpperRelGeometricDist`. -/
theorem collectiveUpperRelGeometricDist_def
    (X : Type u) (Y : Type v) [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y]
    (Met : ∀ (Z : Type w) [MetricSpace Z], Prop)
    (𝒢 : ∀ (Z : Type w) [MetricSpace Z], (X → Z) → (Y → Z) → Prop)
    (ℛ : ∀ (Z : Type w) [MetricSpace Z],
      Set (BoundedCloseds Z → BoundedCloseds Z → Set (Z × Z))) :
    collectiveUpperRelGeometricDist X Y Met 𝒢 ℛ =
      geometricSetDist X Y Met 𝒢 (fun Z _ ↦ collectiveUpperRelDist (ℛ Z)) := rfl

theorem collectiveUpperRelGeometricDist_nonneg
    (X : Type u) (Y : Type v) [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y]
    (Met : ∀ (Z : Type w) [MetricSpace Z], Prop)
    (𝒢 : ∀ (Z : Type w) [MetricSpace Z], (X → Z) → (Y → Z) → Prop)
    (ℛ : ∀ (Z : Type w) [MetricSpace Z],
      Set (BoundedCloseds Z → BoundedCloseds Z → Set (Z × Z))) :
    0 ≤ collectiveUpperRelGeometricDist X Y Met 𝒢 ℛ :=
  geometricSetDist_nonneg X Y (fun Z _ ↦ collectiveUpperRelDist_nonneg (ℛ Z))

/-- Comparison with Gromov--Hausdorff distance (`line 634`): when `Met` consists of nonempty
compact metric spaces in `Type (max u v)` and `𝒢` selects pairs of isometric embeddings,
`hausdorffGeometricDist` equals `GromovHausdorff.ghDist`. -/
theorem hausdorffGeometricDist_isometry_eq_ghDist
    (X : Type u) (Y : Type v) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    hausdorffGeometricDist X Y
      (fun (Z : Type (max u v)) _ ↦ CompactSpace Z ∧ Nonempty Z)
      (fun _ _ I J ↦ Isometry I ∧ Isometry J) =
      GromovHausdorff.ghDist X Y := by
  let Met : ∀ (Z : Type (max u v)) [MetricSpace Z], Prop :=
    fun Z _ ↦ CompactSpace Z ∧ Nonempty Z
  let 𝒢 : ∀ (Z : Type (max u v)) [MetricSpace Z], (X → Z) → (Y → Z) → Prop :=
    fun _ _ I J ↦ Isometry I ∧ Isometry J
  let I₀ := optimalGHInjl X Y
  let J₀ := optimalGHInjr X Y
  have hI₀iso : Isometry I₀ := isometry_optimalGHInjl X Y
  have hJ₀iso : Isometry J₀ := isometry_optimalGHInjr X Y
  have hI₀bdd : IsBounded (Set.range I₀) := (isCompact_range hI₀iso.continuous).isBounded
  have hJ₀bdd : IsBounded (Set.range J₀) := (isCompact_range hJ₀iso.continuous).isBounded
  have hOptNE : Nonempty (OptimalGHCoupling X Y) := ⟨I₀ (Classical.arbitrary X)⟩
  have hOptMet : Met (OptimalGHCoupling X Y) := ⟨inferInstance, hOptNE⟩
  refine le_antisymm ?_ ?_
  · have hle := geometricSetDist_le
      (𝒢 := fun _ _ I J ↦ Isometry I ∧ Isometry J)
      (D := fun Z _ A B ↦ @hausdorffDist Z _ (A : Set Z) B)
      (fun _ _ _ _ ↦ hausdorffDist_nonneg) hI₀bdd hJ₀bdd hOptMet
      (⟨hI₀iso, hJ₀iso⟩ : Isometry I₀ ∧ Isometry J₀)
      (isSimultaneousEmbedding_of_isometry hI₀iso hJ₀iso)
    rw [hausdorffGeometricDist_def]
    refine hle.trans_eq ?_
    simp only [BoundedCloseds.coe_ofParam, Metric.hausdorffDist_closure]
    exact hausdorffDist_optimal
  · rw [hausdorffGeometricDist_def, geometricSetDist_def]
    refine le_csInf ?_ ?_
    · refine ⟨_, OptimalGHCoupling X Y, inferInstance, I₀, J₀, hI₀bdd, hJ₀bdd, hOptMet,
        ⟨hI₀iso, hJ₀iso⟩, isSimultaneousEmbedding_of_isometry hI₀iso hJ₀iso, rfl⟩
    · rintro r ⟨Z, mZ, I, J, hI, hJ, _, ⟨hIiso, hJiso⟩, _, rfl⟩
      let _ := mZ
      simp only [BoundedCloseds.coe_ofParam, Metric.hausdorffDist_closure]
      exact ghDist_le_hausdorffDist hIiso hJiso

/-- Complete relational selections yield an upper bound on the $(H, \mathcal{G})$-geometric
distance whenever at least one admissible embedding pair exists. -/
theorem hausdorffGeometricDist_le_upperRelGeometricDist
    {X : Type u} {Y : Type v} [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y]
    {Met : ∀ (Z : Type w) [MetricSpace Z], Prop}
    {𝒢 : ∀ (Z : Type w) [MetricSpace Z], (X → Z) → (Y → Z) → Prop}
    {R : ∀ (Z : Type w) [MetricSpace Z], BoundedCloseds Z → BoundedCloseds Z → Set (Z × Z)}
    (hcomp : ∀ (Z : Type w) [MetricSpace Z] (A B : BoundedCloseds Z),
      IsCompleteRelation (A : Set Z) B (R Z A B))
    (hne : ∃ (Z : Type w) (mZ : MetricSpace Z), let _ := mZ
      ∃ (I : X → Z) (J : Y → Z) (_ : IsBounded (Set.range I)) (_ : IsBounded (Set.range J)),
        Met Z ∧ 𝒢 Z I J ∧ IsSimultaneousEmbedding I J) :
    hausdorffGeometricDist X Y Met 𝒢 ≤ upperRelGeometricDist X Y Met 𝒢 R := by
  rw [hausdorffGeometricDist_def, upperRelGeometricDist_def, geometricSetDist_def,
    geometricSetDist_def]
  obtain ⟨Z₀, mZ₀, I₀, J₀, hI₀, hJ₀, hMet₀, h𝒢₀, hEmb₀⟩ := hne
  have hS_ne : {r : ℝ | ∃ (Z : Type w) (mZ : MetricSpace Z), let _ := mZ
      ∃ (I : X → Z) (J : Y → Z) (hI : IsBounded (Set.range I)) (hJ : IsBounded (Set.range J)),
        Met Z ∧ 𝒢 Z I J ∧ IsSimultaneousEmbedding I J ∧
        r = upperRelDist (R Z) (BoundedCloseds.ofParam I hI)
          (BoundedCloseds.ofParam J hJ)}.Nonempty :=
    ⟨_, Z₀, mZ₀, I₀, J₀, hI₀, hJ₀, hMet₀, h𝒢₀, hEmb₀, rfl⟩
  have hS_bdd : BddBelow {r : ℝ | ∃ (Z : Type w) (mZ : MetricSpace Z), let _ := mZ
      ∃ (I : X → Z) (J : Y → Z) (hI : IsBounded (Set.range I)) (hJ : IsBounded (Set.range J)),
        Met Z ∧ 𝒢 Z I J ∧ IsSimultaneousEmbedding I J ∧
        r = hausdorffDist (BoundedCloseds.ofParam I hI : Set Z)
          (BoundedCloseds.ofParam J hJ)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Z', mZ', _, _, _, _, _, _, _, rfl⟩
    let _ := mZ'
    exact hausdorffDist_nonneg
  refine le_csInf hS_ne ?_
  rintro _ ⟨Z, mZ, I, J, hI, hJ, hMet, h𝒢, hEmb, rfl⟩
  let _ := mZ
  exact (csInf_le hS_bdd ⟨Z, mZ, I, J, hI, hJ, hMet, h𝒢, hEmb, rfl⟩).trans
    (hausdorffDist_le_upperRelDist_of_isComplete
      (hcomp Z (BoundedCloseds.ofParam I hI) (BoundedCloseds.ofParam J hJ)))

/-- Exact recovery: when every ambient space in `Met` is compact, the upper relational geometric
distance for `hausdorffRel` equals `hausdorffGeometricDist`. -/
theorem upperRelGeometricDist_hausdorffRel_eq
    {X : Type u} {Y : Type v} [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y]
    {Met : ∀ (Z : Type w) [MetricSpace Z], Prop}
    (hComp : ∀ (Z : Type w) [MetricSpace Z], Met Z → CompactSpace Z)
    (𝒢 : ∀ (Z : Type w) [MetricSpace Z], (X → Z) → (Y → Z) → Prop) :
    upperRelGeometricDist X Y Met 𝒢 (fun Z _ U V ↦ hausdorffRel Z U V) =
      hausdorffGeometricDist X Y Met 𝒢 := by
  rw [upperRelGeometricDist_def, hausdorffGeometricDist_def, geometricSetDist_def,
    geometricSetDist_def]
  congr 1
  ext r
  refine exists_congr fun Z ↦ exists_congr fun mZ ↦ exists_congr fun I ↦ exists_congr fun J ↦
    exists_congr fun hI ↦ exists_congr fun hJ ↦ and_congr_right fun hMet ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  let _ := mZ
  have : CompactSpace Z := hComp Z hMet
  let A : BoundedCloseds Z := BoundedCloseds.ofParam I hI
  let B : BoundedCloseds Z := BoundedCloseds.ofParam J hJ
  let KA : NonemptyCompacts Z := ⟨⟨(A : Set Z), A.isClosed.isCompact⟩, A.nonempty⟩
  let KB : NonemptyCompacts Z := ⟨⟨(B : Set Z), B.isClosed.isCompact⟩, B.nonempty⟩
  have hKA : nonemptyCompactsToBoundedCloseds KA = A := by ext; rfl
  have hKB : nonemptyCompactsToBoundedCloseds KB = B := by ext; rfl
  have heq := upperRelDist_hausdorffRel_eq_of_compacts KA KB
  rw [hKA, hKB] at heq
  exact eq_iff_iff.mp (congrArg (r = ·) heq)

end GeometricDistances

section Witness

/-- Non-degenerate witness on `[0, 1]` and `[0, 3]` in `ℝ`: the Gromov--Hausdorff distance,
the compact isometric `(H, 𝒢)`-geometric distance, and the `R_H`-geometric distance all equal `1`.
-/
theorem geometricDist_Icc_zero_one_zero_three :
    let _ : Nonempty ↥(Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
    let _ : Nonempty ↥(Set.Icc (0 : ℝ) 3) := ⟨⟨0, by norm_num⟩⟩
    GromovHausdorff.ghDist ↥(Set.Icc (0 : ℝ) 1) ↥(Set.Icc (0 : ℝ) 3) = 1 ∧
      hausdorffGeometricDist ↥(Set.Icc (0 : ℝ) 1) ↥(Set.Icc (0 : ℝ) 3)
        (fun (Z : Type) _ ↦ CompactSpace Z ∧ Nonempty Z)
        (fun _ _ I J ↦ Isometry I ∧ Isometry J) = 1 ∧
      upperRelGeometricDist ↥(Set.Icc (0 : ℝ) 1) ↥(Set.Icc (0 : ℝ) 3)
        (fun (Z : Type) _ ↦ CompactSpace Z ∧ Nonempty Z)
        (fun _ _ I J ↦ Isometry I ∧ Isometry J)
        (fun Z _ U V ↦ hausdorffRel Z U V) = 1 := by
  have : Nonempty ↥(Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  have : Nonempty ↥(Set.Icc (0 : ℝ) 3) := ⟨⟨0, by norm_num⟩⟩
  have hXcomp : CompactSpace ↥(Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hYcomp : CompactSpace ↥(Set.Icc (0 : ℝ) 3) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hgh : GromovHausdorff.ghDist ↥(Set.Icc (0 : ℝ) 1) ↥(Set.Icc (0 : ℝ) 3) = 1 := by
    refine le_antisymm ?_ ?_
    · let I : ↥(Set.Icc (0 : ℝ) 1) → ↥(Set.Icc (0 : ℝ) 3) :=
        fun x ↦ ⟨x.1 + 1, by linarith [x.2.1], by linarith [x.2.2]⟩
      let J : ↥(Set.Icc (0 : ℝ) 3) → ↥(Set.Icc (0 : ℝ) 3) := id
      have hIiso : Isometry I := Isometry.of_dist_eq fun a b ↦ by
        rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
        simp [I]
      have hJiso : Isometry J := isometry_id
      have hle := ghDist_le_hausdorffDist hIiso hJiso
      have hhd : hausdorffDist (Set.range I) (Set.range J) ≤ 1 := by
        refine hausdorffDist_le_of_mem_dist zero_le_one ?_ ?_
        · rintro _ ⟨a, rfl⟩
          exact ⟨I a, Set.mem_range_self _, by simp⟩
        · rintro _ ⟨b, rfl⟩
          by_cases hb1 : b.1 ≤ 1
          · refine ⟨I ⟨0, by norm_num⟩, Set.mem_range_self _, ?_⟩
            rw [Subtype.dist_eq, Real.dist_eq, abs_le]
            dsimp [I, J]
            exact ⟨by linarith [b.2.1], by linarith⟩
          · by_cases hb2 : b.1 ≤ 2
            · refine ⟨I ⟨b.1 - 1, by linarith, by linarith⟩, Set.mem_range_self _, ?_⟩
              simp [I, J]
            · refine ⟨I ⟨1, by norm_num⟩, Set.mem_range_self _, ?_⟩
              rw [Subtype.dist_eq, Real.dist_eq, abs_le]
              dsimp [I, J]
              exact ⟨by linarith, by linarith [b.2.2]⟩
      exact hle.trans hhd
    · obtain ⟨Φ, Ψ, hΦ, hΨ, hEq⟩ :=
        ghDist_eq_hausdorffDist ↥(Set.Icc (0 : ℝ) 1) ↥(Set.Icc (0 : ℝ) 3)
      rw [hEq]
      let y₀ : ↥(Set.Icc (0 : ℝ) 3) := ⟨0, by norm_num⟩
      let y₃ : ↥(Set.Icc (0 : ℝ) 3) := ⟨3, by norm_num⟩
      have hΦbdd : IsBounded (Set.range Φ) := (isCompact_range hΦ.continuous).isBounded
      have hΨbdd : IsBounded (Set.range Ψ) := (isCompact_range hΨ.continuous).isBounded
      have hfin : hausdorffEDist (Set.range Ψ) (Set.range Φ) ≠ ⊤ :=
        hausdorffEDist_ne_top_of_nonempty_of_bounded (Set.range_nonempty Ψ) (Set.range_nonempty Φ)
          hΨbdd hΦbdd
      have hΦcomp : IsCompact (Set.range Φ) := isCompact_range hΦ.continuous
      obtain ⟨z₀, ⟨x₀, rfl⟩, hz₀⟩ :=
        hΦcomp.exists_infDist_eq_dist (Set.range_nonempty Φ) (Ψ y₀)
      obtain ⟨z₃, ⟨x₃, rfl⟩, hz₃⟩ :=
        hΦcomp.exists_infDist_eq_dist (Set.range_nonempty Φ) (Ψ y₃)
      have hle0 : dist (Ψ y₀) (Φ x₀) ≤ hausdorffDist (Set.range Φ) (Set.range Ψ) := by
        rw [hausdorffDist_comm, ← hz₀]
        exact infDist_le_hausdorffDist_of_mem (Set.mem_range_self y₀) hfin
      have hle3 : dist (Ψ y₃) (Φ x₃) ≤ hausdorffDist (Set.range Φ) (Set.range Ψ) := by
        rw [hausdorffDist_comm, ← hz₃]
        exact infDist_le_hausdorffDist_of_mem (Set.mem_range_self y₃) hfin
      have hdistY : dist (Ψ y₀) (Ψ y₃) = 3 := by
        rw [hΨ.dist_eq, Subtype.dist_eq, Real.dist_eq]
        norm_num [y₀, y₃]
      have hdistX : dist (Φ x₀) (Φ x₃) ≤ 1 := by
        rw [hΦ.dist_eq, Subtype.dist_eq, Real.dist_eq, abs_le]
        exact ⟨by linarith [x₀.2.1, x₃.2.2], by linarith [x₀.2.2, x₃.2.1]⟩
      have htri1 := dist_triangle (Ψ y₀) (Φ x₀) (Ψ y₃)
      have htri2 := dist_triangle (Φ x₀) (Φ x₃) (Ψ y₃)
      rw [dist_comm (Ψ y₃) (Φ x₃)] at hle3
      linarith
  have hHG : hausdorffGeometricDist ↥(Set.Icc (0 : ℝ) 1) ↥(Set.Icc (0 : ℝ) 3)
      (fun (Z : Type) _ ↦ CompactSpace Z ∧ Nonempty Z)
      (fun _ _ I J ↦ Isometry I ∧ Isometry J) = 1 := by
    rw [hausdorffGeometricDist_isometry_eq_ghDist ↥(Set.Icc (0 : ℝ) 1) ↥(Set.Icc (0 : ℝ) 3), hgh]
  have hUR : upperRelGeometricDist ↥(Set.Icc (0 : ℝ) 1) ↥(Set.Icc (0 : ℝ) 3)
      (fun (Z : Type) _ ↦ CompactSpace Z ∧ Nonempty Z)
      (fun _ _ I J ↦ Isometry I ∧ Isometry J)
      (fun Z _ U V ↦ hausdorffRel Z U V) = 1 := by
    rw [upperRelGeometricDist_hausdorffRel_eq (fun _ _ h ↦ h.1), hHG]
  exact ⟨hgh, hHG, hUR⟩

end Witness

/-! ### Partial Answer to `Question GHDQuestion3(i)` (`line 654`) -/

section SVMetrizableT1

/-- Every `sv-metrizable` topological space is $T_1$. -/
theorem t1Space_of_isSVMetrizable {X : Type*} [TopologicalSpace X]
    (hX : IsSVMetrizable X) : T1Space X := by
  obtain ⟨V, instV, M, d, hd, ⟨e⟩⟩ := hX
  let _ : TopologicalSpace M := svMetricTopology d
  have hT1M : T1Space M := t1Space_svMetricTopology hd.isSVSemimetric
  refine T1Space.mk fun x ↦ ?_
  have hclosed : IsClosed ({e x} : Set M) := isClosed_singleton
  have hpre : IsClosed (e ⁻¹' ({e x} : Set M)) := hclosed.preimage e.continuous
  have heq : e ⁻¹' ({e x} : Set M) = {x} := by
    ext y
    simp [e.injective.eq_iff]
  rwa [heq] at hpre

/-- First part of `Question GHDQuestion3(i)` (`line 654`): there exist topological spaces that
are not `sv-metrizable`, witnessed by the two-point indiscrete space `(Bool, ⊤)`. -/
theorem not_isSVMetrizable_indiscrete_bool :
    ¬ @IsSVMetrizable Bool ⊤ := by
  intro hSV
  have hT1 := @t1Space_of_isSVMetrizable Bool ⊤ hSV
  have hclosed : @IsClosed Bool ⊤ ({false} : Set Bool) :=
    @T1Space.t1 Bool ⊤ hT1 false
  have hopen : @IsOpen Bool ⊤ ({false}ᶜ : Set Bool) :=
    (@isOpen_compl_iff Bool ({false} : Set Bool) ⊤).mpr hclosed
  have hopen' : ∀ s : Set Bool, @IsOpen Bool ⊤ s → s = ∅ ∨ s = Set.univ := by
    intro s hs
    induction hs with
    | basic u hu => cases hu
    | univ => exact Or.inr rfl
    | inter u v _ _ ihu ihv =>
      rcases ihu with rfl | rfl <;> rcases ihv with rfl | rfl <;> simp
    | sUnion S _ ih =>
      by_cases h : Set.univ ∈ S
      · right; exact Set.eq_univ_of_forall fun x ↦ ⟨Set.univ, h, trivial⟩
      · left; ext x; simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]
        intro u hu hxu
        rcases ih u hu with rfl | rfl
        · exact hxu
        · exact h hu
  rcases hopen' _ hopen with h | h
  · have hmem : true ∈ ({false}ᶜ : Set Bool) := by simp
    rw [h] at hmem
    exact hmem
  · have hmem : false ∈ ({false}ᶜ : Set Bool) := h ▸ Set.mem_univ false
    exact hmem rfl

end SVMetrizableT1

end Papers.arxiv_2503_10815

end
