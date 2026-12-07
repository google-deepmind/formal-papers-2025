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

public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Papers.arxiv_2512_15912.SingleMap
public import PaperLib.Topology.MetricSpace.TruncatedMetric
public import Papers.arxiv_2512_15912.SingleMapDefs

import Mathlib.Topology.Baire.Lemmas

/-!
# Equi-Families of Borel 1 Type Mappings, Orbit Functions, and Pointwise Closures

This module formalizes Sections 3.1 and 3.2 of Balcerzak, Holá, Karlova, and Szuca,
*"Borel 1 type mappings and the respective equi-families"* (`arXiv:2512.15912v3`):

1. **Equi-families (`defi`, `nowa`)**: equi-weakly separated (`IsEquiWeaklySeparated`),
   equi-Baire 1 (`IsEquiBaireOne`), equi-fragmentable (`IsEquiFragmentable`), equi-cliquish
   (`IsEquiCliquish`), equi-Lebesgue (`IsEquiLP`), equi-GLP (`IsEquiGLP`), and the point of
   equicontinuity property (`HasPECP`).
2. **Orbit reduction and truncated bounded metric (`prop:orbit`, `remi`)**: equivalence between
   each equi-property of `ℱ ⊆ Y ^ X` and the corresponding single-map property of the orbit map
   `orbitFun ℱ : X → (ℱ →ᵤ Y)`, together with the bounded metric `TruncatedMetric Y`
   (`d^*(x, y) = min(d(x, y), 1)`).
3. **Applications (`propa1`, `propa2`, `propa3`)**: equivalence `(PECP) ↔ equi-Baire 1` on
   hereditarily Baire metric spaces, equi-cliquishness of equi-GLP and equi-Baire 1 families on
   Baire spaces, and dense $G_\delta$ equicontinuity loci `equicontinuityPoints ℱ`.
4. **Pointwise closures (Section 3.2)**: preservation of equicontinuity, equi-Baire 1,
   equi-Lebesgue, equi-weakly separated, equi-GLP, equi-cliquish, equi-fragmentable, and `(PECP)`
   under closure in the product topology of pointwise convergence.

## Main declarations

- `Papers.arxiv_2512_15912.IsEquiWeaklySeparated`,
  `Papers.arxiv_2512_15912.IsEquiBaireOne`,
  `Papers.arxiv_2512_15912.IsEquiFragmentable`,
  `Papers.arxiv_2512_15912.IsEquiCliquish`,
  `Papers.arxiv_2512_15912.IsEquiLP`,
  `Papers.arxiv_2512_15912.IsEquiGLP`,
  `Papers.arxiv_2512_15912.HasPECP`.
- `Papers.arxiv_2512_15912.orbitFun`, `Papers.arxiv_2512_15912.proposition_3_3`,
  `Papers.arxiv_2512_15912.proposition_3_3_metric`:
  orbit-function reduction for bounded metric targets.
- `Papers.arxiv_2512_15912.truncateFamily`, `Papers.arxiv_2512_15912.remark_3_4`:
  invariance under the canonical bounded metric `Metric.TruncatedMetric Y` (`min(d, 1)`).
- `Papers.arxiv_2512_15912.HasPECP.isEquiBaireOne`,
  `Papers.arxiv_2512_15912.isEquiBaireOne_iff_hasPECP`,
  `Papers.arxiv_2512_15912.proposition_3_5`,
  `Papers.arxiv_2512_15912.IsEquiGLP.isEquiCliquish`,
  `Papers.arxiv_2512_15912.IsEquiBaireOne.isEquiCliquish`,
  `Papers.arxiv_2512_15912.proposition_3_6`,
  `Papers.arxiv_2512_15912.equicontinuityPoints`,
  `Papers.arxiv_2512_15912.proposition_3_7`: applications to arbitrary metric targets.
- `Papers.arxiv_2512_15912.EquicontinuousAt.closure_pi`,
  `Papers.arxiv_2512_15912.IsEquiBaireOne.closure_pi`,
  `Papers.arxiv_2512_15912.IsEquiLP.closure_pi`,
  `Papers.arxiv_2512_15912.IsEquiWeaklySeparated.closure_pi`,
  `Papers.arxiv_2512_15912.proposition_3_12`: closure in the topology of pointwise convergence.

## Source correspondence

- `Equi_properties.tex` (`arXiv:2512.15912v3`, Sections 3.1–3.2):
  - Definition, Remark, Proposition,
    Remark, Propositions.
  - Section 3.2 pointwise-closure propositions (`EquicontinuousAt.closure_pi`,
    `IsEquiBaireOne.closure_pi`, `IsEquiLP.closure_pi`, `IsEquiWeaklySeparated.closure_pi`,
    `proposition_3_12`).

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set TopologicalSpace Topology
open scoped ENNReal Topology UniformConvergence Uniformity

namespace Papers.arxiv_2512_15912

/-! ### Section 3.1: Equi-families -/

section EquiDefinitions

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]

/-- A family `ℱ : Set (X → Y)` is **equi-weakly separated** (`IsEquiWeaklySeparated ℱ`) if for
every `ε > 0` there is an open neighborhood assignment `V : X → Set X` (`x ∈ V x`) such that
`(x, y) ∈ V y × V x` implies `dist (f x) (f y) < ε` simultaneously for all `f ∈ ℱ`. -/
@[expose]
def IsEquiWeaklySeparated (ℱ : Set (X → Y)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ V : X → Set X,
    (∀ x : X, IsOpen (V x) ∧ x ∈ V x) ∧
      ∀ x y : X, x ∈ V y → y ∈ V x → ∀ f ∈ ℱ, dist (f x) (f y) < ε

lemma isEquiWeaklySeparated_def (ℱ : Set (X → Y)) : IsEquiWeaklySeparated ℱ =
    (∀ ε : ℝ, 0 < ε → ∃ V : X → Set X,
      (∀ x : X, IsOpen (V x) ∧ x ∈ V x) ∧
        ∀ x y : X, x ∈ V y → y ∈ V x → ∀ f ∈ ℱ, dist (f x) (f y) < ε) := rfl

@[simp, grind =]
lemma isEquiWeaklySeparated_iff {ℱ : Set (X → Y)} : IsEquiWeaklySeparated ℱ ↔
    ∀ ε : ℝ, 0 < ε → ∃ V : X → Set X,
      (∀ x : X, IsOpen (V x) ∧ x ∈ V x) ∧
        ∀ x y : X, x ∈ V y → y ∈ V x → ∀ f ∈ ℱ, dist (f x) (f y) < ε := Iff.rfl

/-- A family `ℱ : Set (X → Y)` is **equi-fragmentable** (`IsEquiFragmentable ℱ`) if for every
`ε > 0` and nonempty closed `F ⊆ X`, there exists an open `U ⊆ X` with `(U ∩ F).Nonempty` and
`Metric.ediam (f '' (U ∩ F)) < ENNReal.ofReal ε` for all `f ∈ ℱ`. -/
@[expose]
def IsEquiFragmentable (ℱ : Set (X → Y)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ F : Set X, IsClosed F → F.Nonempty →
    ∃ U : Set X, IsOpen U ∧ (U ∩ F).Nonempty ∧
      ∀ f ∈ ℱ, Metric.ediam (f '' (U ∩ F)) < ENNReal.ofReal ε

lemma isEquiFragmentable_def (ℱ : Set (X → Y)) : IsEquiFragmentable ℱ =
    (∀ ε : ℝ, 0 < ε → ∀ F : Set X, IsClosed F → F.Nonempty →
      ∃ U : Set X, IsOpen U ∧ (U ∩ F).Nonempty ∧
        ∀ f ∈ ℱ, Metric.ediam (f '' (U ∩ F)) < ENNReal.ofReal ε) := rfl

@[simp, grind =]
lemma isEquiFragmentable_iff {ℱ : Set (X → Y)} : IsEquiFragmentable ℱ ↔
    ∀ ε : ℝ, 0 < ε → ∀ F : Set X, IsClosed F → F.Nonempty →
      ∃ U : Set X, IsOpen U ∧ (U ∩ F).Nonempty ∧
        ∀ f ∈ ℱ, Metric.ediam (f '' (U ∩ F)) < ENNReal.ofReal ε := Iff.rfl

/-- A family `ℱ : Set (X → Y)` is **equi-cliquish** (`IsEquiCliquish ℱ`) if for every `ε > 0` and
nonempty open `U ⊆ X`, there exists a nonempty open `O ⊆ U` with
`Metric.ediam (f '' O) < ENNReal.ofReal ε` for all `f ∈ ℱ`. -/
@[expose]
def IsEquiCliquish (ℱ : Set (X → Y)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ O ⊆ U, IsOpen O ∧ O.Nonempty ∧ ∀ f ∈ ℱ, Metric.ediam (f '' O) < ENNReal.ofReal ε

lemma isEquiCliquish_def (ℱ : Set (X → Y)) : IsEquiCliquish ℱ =
    (∀ ε : ℝ, 0 < ε → ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ O ⊆ U, IsOpen O ∧ O.Nonempty ∧ ∀ f ∈ ℱ, Metric.ediam (f '' O) < ENNReal.ofReal ε) := rfl

@[simp, grind =]
lemma isEquiCliquish_iff {ℱ : Set (X → Y)} : IsEquiCliquish ℱ ↔
    ∀ ε : ℝ, 0 < ε → ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ O ⊆ U, IsOpen O ∧ O.Nonempty ∧ ∀ f ∈ ℱ, Metric.ediam (f '' O) < ENNReal.ofReal ε := Iff.rfl

/-- A family `ℱ : Set (X → Y)` is **equi-Lebesgue** (`IsEquiLP ℱ`) if for every `ε > 0` there is
a countable closed cover `(C n)_{n ∈ ℕ}` of `X` with
`Metric.ediam (f '' C n) ≤ ENNReal.ofReal ε` for all `n` and all `f ∈ ℱ`. -/
@[expose]
def IsEquiLP (ℱ : Set (X → Y)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℕ → Set X,
    (∀ n : ℕ, IsClosed (C n)) ∧ (⋃ n : ℕ, C n) = Set.univ ∧
      ∀ n : ℕ, ∀ f ∈ ℱ, Metric.ediam (f '' C n) ≤ ENNReal.ofReal ε

lemma isEquiLP_def (ℱ : Set (X → Y)) : IsEquiLP ℱ =
    (∀ ε : ℝ, 0 < ε → ∃ C : ℕ → Set X,
      (∀ n : ℕ, IsClosed (C n)) ∧ (⋃ n : ℕ, C n) = Set.univ ∧
        ∀ n : ℕ, ∀ f ∈ ℱ, Metric.ediam (f '' C n) ≤ ENNReal.ofReal ε) := rfl

@[simp, grind =]
lemma isEquiLP_iff {ℱ : Set (X → Y)} : IsEquiLP ℱ ↔
    ∀ ε : ℝ, 0 < ε → ∃ C : ℕ → Set X,
      (∀ n : ℕ, IsClosed (C n)) ∧ (⋃ n : ℕ, C n) = Set.univ ∧
        ∀ n : ℕ, ∀ f ∈ ℱ, Metric.ediam (f '' C n) ≤ ENNReal.ofReal ε := Iff.rfl

/-- A family `ℱ : Set (X → Y)` has **equi-GLP** (`IsEquiGLP ℱ`) if for every `ε > 0` there is a
$\sigma$-discrete family `𝒜` of closed subsets of `X` covering `X` with
`Metric.ediam (f '' A) ≤ ENNReal.ofReal ε` for all `A ∈ 𝒜` and all `f ∈ ℱ`. -/
@[expose]
def IsEquiGLP (ℱ : Set (X → Y)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ 𝒜 : Set (Set X),
    IsSigmaDiscreteSetFamily 𝒜 ∧ (∀ A ∈ 𝒜, IsClosed A) ∧ ⋃₀ 𝒜 = Set.univ ∧
      ∀ A ∈ 𝒜, ∀ f ∈ ℱ, Metric.ediam (f '' A) ≤ ENNReal.ofReal ε

lemma isEquiGLP_def (ℱ : Set (X → Y)) : IsEquiGLP ℱ =
    (∀ ε : ℝ, 0 < ε → ∃ 𝒜 : Set (Set X),
      IsSigmaDiscreteSetFamily 𝒜 ∧ (∀ A ∈ 𝒜, IsClosed A) ∧ ⋃₀ 𝒜 = Set.univ ∧
        ∀ A ∈ 𝒜, ∀ f ∈ ℱ, Metric.ediam (f '' A) ≤ ENNReal.ofReal ε) := rfl

@[simp, grind =]
lemma isEquiGLP_iff {ℱ : Set (X → Y)} : IsEquiGLP ℱ ↔
    ∀ ε : ℝ, 0 < ε → ∃ 𝒜 : Set (Set X),
      IsSigmaDiscreteSetFamily 𝒜 ∧ (∀ A ∈ 𝒜, IsClosed A) ∧ ⋃₀ 𝒜 = Set.univ ∧
        ∀ A ∈ 𝒜, ∀ f ∈ ℱ, Metric.ediam (f '' A) ≤ ENNReal.ofReal ε := Iff.rfl

/-- A family `ℱ : Set (X → Y)` has the **point of equicontinuity property** (`HasPECP ℱ`,
`(PECP)`) if for every nonempty closed subset `F ⊆ X`, the restricted family
`{F.domRestrict f | f ∈ ℱ}` has a point of equicontinuity. -/
@[expose]
def HasPECP (ℱ : Set (X → Y)) : Prop :=
  ∀ F : Set X, IsClosed F → F.Nonempty → ∃ x : F, EquicontinuousAt (fun f : ℱ ↦ F.domRestrict f.1) x

lemma hasPECP_def (ℱ : Set (X → Y)) : HasPECP ℱ =
    (∀ F : Set X, IsClosed F → F.Nonempty →
      ∃ x : F, EquicontinuousAt (fun f : ℱ ↦ F.domRestrict f.1) x) := rfl

@[simp, grind =]
lemma hasPECP_iff {ℱ : Set (X → Y)} : HasPECP ℱ ↔
    ∀ F : Set X, IsClosed F → F.Nonempty →
      ∃ x : F, EquicontinuousAt (fun f : ℱ ↦ F.domRestrict f.1) x := Iff.rfl

/-- A family `ℱ : Set (X → Y)` between metric spaces is **equi-Baire 1** (`IsEquiBaireOne ℱ`) if
for every `ε > 0` there is `δ : X → ℝ` with `∀ x, 0 < δ x` such that
`dist x y < min (δ x) (δ y)` implies `dist (f x) (f y) < ε` for all `f ∈ ℱ`. -/
@[expose]
def IsEquiBaireOne {X : Type*} [PseudoMetricSpace X] (ℱ : Set (X → Y)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : X → ℝ,
    (∀ x : X, 0 < δ x) ∧ ∀ x y : X, dist x y < min (δ x) (δ y) → ∀ f ∈ ℱ, dist (f x) (f y) < ε

lemma isEquiBaireOne_def {X : Type*} [PseudoMetricSpace X] (ℱ : Set (X → Y)) :
    IsEquiBaireOne ℱ = (∀ ε : ℝ, 0 < ε → ∃ δ : X → ℝ,
      (∀ x : X, 0 < δ x) ∧ ∀ x y : X, dist x y < min (δ x) (δ y) →
        ∀ f ∈ ℱ, dist (f x) (f y) < ε) := rfl

@[simp, grind =]
lemma isEquiBaireOne_iff {X : Type*} [PseudoMetricSpace X] {ℱ : Set (X → Y)} :
    IsEquiBaireOne ℱ ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : X → ℝ,
      (∀ x : X, 0 < δ x) ∧ ∀ x y : X, dist x y < min (δ x) (δ y) →
        ∀ f ∈ ℱ, dist (f x) (f y) < ε := Iff.rfl

/-- **Remark 3.2**: on a metric space `X`, `IsEquiWeaklySeparated ℱ` and
`IsEquiBaireOne ℱ` coincide. -/
theorem isEquiWeaklySeparated_iff_isEquiBaireOne {X : Type*} [PseudoMetricSpace X]
    (ℱ : Set (X → Y)) : IsEquiWeaklySeparated ℱ ↔ IsEquiBaireOne ℱ := by
  refine ⟨fun hℱ ε hε ↦ ?_, fun hℱ ε hε ↦ ?_⟩
  · obtain ⟨V, hV, hdist⟩ := hℱ ε hε
    choose δ hδ_pos hball using fun x : X ↦ Metric.isOpen_iff.mp (hV x).1 x (hV x).2
    refine ⟨δ, hδ_pos, fun x y hxy f hf ↦ hdist x y ?_ ?_ f hf⟩
    · exact hball y (Metric.mem_ball.mpr (lt_of_lt_of_le hxy (min_le_right _ _)))
    · exact hball x (Metric.mem_ball.mpr (lt_of_lt_of_le (dist_comm y x ▸ hxy) (min_le_left _ _)))
  · obtain ⟨δ, hδ_pos, hdist⟩ := hℱ ε hε
    refine ⟨fun x ↦ Metric.ball x (δ x),
      fun x ↦ ⟨Metric.isOpen_ball, Metric.mem_ball_self (hδ_pos x)⟩,
      fun x y hxy hyx f hf ↦ hdist x y (lt_min ?_ ?_) f hf⟩
    · exact dist_comm x y ▸ Metric.mem_ball.mp hyx
    · exact Metric.mem_ball.mp hxy

end EquiDefinitions

/-! ### Orbit function and Proposition 3.3 -/

section OrbitReduction

/-- Indexed orbit map `orbitIdx g : X → (ι →ᵤ Y)` into the uniform function space. -/
@[expose]
def orbitIdx {X Y ι : Type*} (g : ι → X → Y) (x : X) : ι →ᵤ Y :=
  UniformFun.ofFun (fun i ↦ g i x)

@[simp]
lemma orbitIdx_apply {X Y ι : Type*} (g : ι → X → Y) (x : X) (i : ι) :
    UniformFun.toFun (orbitIdx g x) i = g i x := rfl

/-- The **orbit function** `orbitFun ℱ : X → (ℱ →ᵤ Y)` mapping `x : X` to `(f x)_{f ∈ ℱ}`
in the uniform function space `ℱ →ᵤ Y` equipped with the supremum metric. -/
@[expose]
def orbitFun {X Y : Type*} (ℱ : Set (X → Y)) (x : X) : ℱ →ᵤ Y :=
  orbitIdx (fun f : ℱ ↦ f.1) x

lemma orbitFun_def {X Y : Type*} (ℱ : Set (X → Y)) (x : X) :
    orbitFun ℱ x = UniformFun.ofFun (fun f : ℱ ↦ f.1 x) := rfl

@[simp]
lemma orbitFun_apply {X Y : Type*} (ℱ : Set (X → Y)) (x : X) (f : ℱ) :
    UniformFun.toFun (orbitFun ℱ x) f = f.1 x := rfl

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] [BoundedSpace Y]

private lemma equicontinuousAt_iff_continuousAt_orbitIdx {ι : Type*} (g : ι → X → Y) (x : X) :
    EquicontinuousAt g x ↔ ContinuousAt (orbitIdx g) x := by
  simp only [Metric.equicontinuousAt_iff_right, ContinuousAt, Metric.tendsto_nhds,
    _root_.eventually_nhds_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨U, hUball, hUo, hxU⟩ := h (ε / 2) (by positivity)
    refine ⟨U, fun y hyU ↦ ?_, hUo, hxU⟩
    have hle : dist (orbitIdx g y) (orbitIdx g x) ≤ ε / 2 :=
      (UniformFun.dist_le (by positivity)).mpr fun i ↦ (dist_comm (g i x) (g i y) ▸
        hUball y hyU i).le
    exact hle.trans_lt (half_lt_self hε)
  · obtain ⟨U, hUball, hUo, hxU⟩ := h ε hε
    refine ⟨U, fun y hyU i ↦ ?_, hUo, hxU⟩
    exact dist_comm (g i y) (g i x) ▸
      ((UniformFun.dist_le dist_nonneg).mp le_rfl i).trans_lt (hUball y hyU)

omit [TopologicalSpace X] [BoundedSpace Y] in
private lemma ediam_orbitFun_image_le {ℱ : Set (X → Y)} {S : Set X} {ε : ℝ} :
    Metric.ediam ((orbitFun ℱ) '' S) ≤ ENNReal.ofReal ε ↔
      ∀ f ∈ ℱ, Metric.ediam (f '' S) ≤ ENNReal.ofReal ε := by
  simp only [Metric.ediam_le_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h f hf x hx y hy
    exact (UniformFun.edist_eval_le (f := orbitFun ℱ x) (g := orbitFun ℱ y) (x := ⟨f, hf⟩)).trans
      (h x hx y hy)
  · intro h x hx y hy
    rw [UniformFun.edist_def]
    exact iSup_le fun ⟨f, hf⟩ ↦ h f hf x hx y hy

omit [TopologicalSpace X] [BoundedSpace Y] in
private lemma ediam_image_le_ediam_orbitFun {ℱ : Set (X → Y)} (S : Set X) {f : X → Y}
    (hf : f ∈ ℱ) : Metric.ediam (f '' S) ≤ Metric.ediam ((orbitFun ℱ) '' S) := by
  have heq : f '' S =
      (fun (z : ℱ →ᵤ Y) ↦ UniformFun.toFun z ⟨f, hf⟩) '' ((orbitFun ℱ) '' S) := by
    ext y; simp [mem_image]
  rw [heq]
  simpa using (UniformFun.lipschitzWith_eval ⟨f, hf⟩).ediam_image_le ((orbitFun ℱ) '' S)

/-- **Proposition 3.3(1)**: `ℱ` is equicontinuous at `x` iff `orbitFun ℱ` is continuous at `x`. -/
theorem equicontinuousAt_iff_continuousAt_orbitFun (ℱ : Set (X → Y)) (x : X) :
    EquicontinuousAt (fun f : ℱ ↦ f.1) x ↔ ContinuousAt (orbitFun ℱ) x :=
  equicontinuousAt_iff_continuousAt_orbitIdx (fun f : ℱ ↦ f.1) x

/-- **Proposition 3.3(1')**: `ℱ` is equicontinuous on `X` iff `orbitFun ℱ` is continuous on `X`. -/
theorem equicontinuous_iff_continuous_orbitFun (ℱ : Set (X → Y)) :
    Equicontinuous (fun f : ℱ ↦ f.1) ↔ Continuous (orbitFun ℱ) := by
  rw [equicontinuous_iff_continuous, continuous_iff_continuousAt, continuous_iff_continuousAt]
  exact forall_congr' fun x ↦ by
    rw [← equicontinuousAt_iff_continuousAt, equicontinuousAt_iff_continuousAt_orbitFun]

/-- **Proposition 3.3(2)**: `ℱ` is equi-weakly separated iff `orbitFun ℱ` is weakly separated. -/
theorem isEquiWeaklySeparated_iff_isWeaklySeparated_orbitFun (ℱ : Set (X → Y)) :
    IsEquiWeaklySeparated ℱ ↔ IsWeaklySeparated (orbitFun ℱ) := by
  refine ⟨fun hℱ ε hε ↦ ?_, fun hℱ ε hε ↦ ?_⟩
  · obtain ⟨V, hV, hdist⟩ := hℱ (ε / 2) (by positivity)
    refine ⟨V, hV, fun x y hxy hyx ↦ ?_⟩
    have hle : dist (orbitFun ℱ x) (orbitFun ℱ y) ≤ ε / 2 :=
      (UniformFun.dist_le (by positivity)).mpr fun ⟨f, hf⟩ ↦ (hdist x y hxy hyx f hf).le
    exact hle.trans_lt (half_lt_self hε)
  · obtain ⟨V, hV, hdist⟩ := hℱ ε hε
    refine ⟨V, hV, fun x y hxy hyx f hf ↦ ?_⟩
    have hlt := hdist x y hxy hyx
    exact ((UniformFun.dist_le dist_nonneg).mp le_rfl ⟨f, hf⟩).trans_lt hlt

/-- **Proposition 3.3(3)**: When `X` is metric, `ℱ` is equi-Baire 1 iff `orbitFun ℱ` has `(LTZ)`. -/
theorem isEquiBaireOne_iff_hasLTZ_orbitFun {X : Type*} [PseudoMetricSpace X] (ℱ : Set (X → Y)) :
    IsEquiBaireOne ℱ ↔ HasLTZ (orbitFun ℱ) := by
  rw [← isEquiWeaklySeparated_iff_isEquiBaireOne, ← isWeaklySeparated_iff_hasLTZ]
  exact isEquiWeaklySeparated_iff_isWeaklySeparated_orbitFun ℱ

/-- **Proposition 3.3(4)**: `ℱ` is equi-fragmentable iff `orbitFun ℱ` is fragmentable. -/
theorem isEquiFragmentable_iff_isFragmentable_orbitFun (ℱ : Set (X → Y)) :
    IsEquiFragmentable ℱ ↔ IsFragmentable (orbitFun ℱ) := by
  refine ⟨fun hℱ ε hε F hFc hFne ↦ ?_, fun hℱ ε hε F hFc hFne ↦ ?_⟩
  · obtain ⟨U, hUo, hUne, hdiam⟩ := hℱ (ε / 2) (by positivity) F hFc hFne
    refine ⟨U, hUo, hUne, ?_⟩
    have hle : Metric.ediam ((orbitFun ℱ) '' (U ∩ F)) ≤ ENNReal.ofReal (ε / 2) :=
      ediam_orbitFun_image_le.mpr fun f hf ↦ (hdiam f hf).le
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
  · obtain ⟨U, hUo, hUne, hdiam⟩ := hℱ ε hε F hFc hFne
    exact ⟨U, hUo, hUne, fun f hf ↦ (ediam_image_le_ediam_orbitFun (U ∩ F) hf).trans_lt hdiam⟩

/-- **Proposition 3.3(5)**: `ℱ` is equi-cliquish iff `orbitFun ℱ` is cliquish. -/
theorem isEquiCliquish_iff_isCliquish_orbitFun (ℱ : Set (X → Y)) :
    IsEquiCliquish ℱ ↔ IsCliquish (orbitFun ℱ) := by
  refine ⟨fun hℱ ε hε U hUo hUne ↦ ?_, fun hℱ ε hε U hUo hUne ↦ ?_⟩
  · obtain ⟨O, hOU, hOo, hOne, hdiam⟩ := hℱ (ε / 2) (by positivity) U hUo hUne
    refine ⟨O, hOU, hOo, hOne, ?_⟩
    have hle : Metric.ediam ((orbitFun ℱ) '' O) ≤ ENNReal.ofReal (ε / 2) :=
      ediam_orbitFun_image_le.mpr fun f hf ↦ (hdiam f hf).le
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
  · obtain ⟨O, hOU, hOo, hOne, hdiam⟩ := hℱ ε hε U hUo hUne
    exact ⟨O, hOU, hOo, hOne, fun f hf ↦ (ediam_image_le_ediam_orbitFun O hf).trans_lt hdiam⟩

/-- **Proposition 3.3(6)**: `ℱ` is equi-Lebesgue iff `orbitFun ℱ` has `(LP)`. -/
theorem isEquiLP_iff_hasLP_orbitFun (ℱ : Set (X → Y)) :
    IsEquiLP ℱ ↔ HasLP (orbitFun ℱ) := by
  refine ⟨fun hℱ ε hε ↦ ?_, fun hℱ ε hε ↦ ?_⟩
  · obtain ⟨C, hCc, hCcov, hCdiam⟩ := hℱ ε hε
    exact ⟨C, hCc, hCcov, fun n ↦ ediam_orbitFun_image_le.mpr (hCdiam n)⟩
  · obtain ⟨C, hCc, hCcov, hCdiam⟩ := hℱ ε hε
    exact ⟨C, hCc, hCcov, fun n ↦ ediam_orbitFun_image_le.mp (hCdiam n)⟩

/-- **Proposition 3.3(7)**: `ℱ` is equi-GLP iff `orbitFun ℱ` has `(GLP)`. -/
theorem isEquiGLP_iff_hasGLP_orbitFun (ℱ : Set (X → Y)) :
    IsEquiGLP ℱ ↔ HasGLP (orbitFun ℱ) := by
  refine ⟨fun hℱ ε hε ↦ ?_, fun hℱ ε hε ↦ ?_⟩
  · obtain ⟨𝒜, h𝒜sd, h𝒜c, h𝒜cov, h𝒜diam⟩ := hℱ ε hε
    exact ⟨𝒜, h𝒜sd, h𝒜c, h𝒜cov, fun A hA ↦ ediam_orbitFun_image_le.mpr (h𝒜diam A hA)⟩
  · obtain ⟨𝒜, h𝒜sd, h𝒜c, h𝒜cov, h𝒜diam⟩ := hℱ ε hε
    exact ⟨𝒜, h𝒜sd, h𝒜c, h𝒜cov, fun A hA ↦ ediam_orbitFun_image_le.mp (h𝒜diam A hA)⟩

/-- **Proposition 3.3(8)**: `ℱ` has `(PECP)` iff `orbitFun ℱ` has `(PCP)`. -/
theorem hasPECP_iff_hasPCP_orbitFun (ℱ : Set (X → Y)) :
    HasPECP ℱ ↔ HasPCP (orbitFun ℱ) := by
  refine forall₃_congr fun F _ _ ↦ exists_congr fun x ↦ ?_
  have heq : F.domRestrict (orbitFun ℱ) = orbitIdx (fun f : ℱ ↦ F.domRestrict f.1) := by
    ext z; rfl
  rw [heq]
  exact equicontinuousAt_iff_continuousAt_orbitIdx (fun f : ℱ ↦ F.domRestrict f.1) x

/-- **Proposition 3.3**: Complete equivalence between equi-properties of
`ℱ ⊆ Y ^ X` (for bounded metric `Y`) and single-map properties of `orbitFun ℱ`. -/
theorem proposition_3_3 (ℱ : Set (X → Y)) :
    ((∀ x : X, EquicontinuousAt (fun f : ℱ ↦ f.1) x ↔ ContinuousAt (orbitFun ℱ) x) ∧
     (Equicontinuous (fun f : ℱ ↦ f.1) ↔ Continuous (orbitFun ℱ))) ∧
    (IsEquiWeaklySeparated ℱ ↔ IsWeaklySeparated (orbitFun ℱ)) ∧
    (IsEquiFragmentable ℱ ↔ IsFragmentable (orbitFun ℱ)) ∧
    (IsEquiCliquish ℱ ↔ IsCliquish (orbitFun ℱ)) ∧
    (IsEquiLP ℱ ↔ HasLP (orbitFun ℱ)) ∧
    (IsEquiGLP ℱ ↔ HasGLP (orbitFun ℱ)) ∧
    (HasPECP ℱ ↔ HasPCP (orbitFun ℱ)) :=
  ⟨⟨equicontinuousAt_iff_continuousAt_orbitFun ℱ, equicontinuous_iff_continuous_orbitFun ℱ⟩,
   isEquiWeaklySeparated_iff_isWeaklySeparated_orbitFun ℱ,
   isEquiFragmentable_iff_isFragmentable_orbitFun ℱ,
   isEquiCliquish_iff_isCliquish_orbitFun ℱ,
   isEquiLP_iff_hasLP_orbitFun ℱ,
   isEquiGLP_iff_hasGLP_orbitFun ℱ,
   hasPECP_iff_hasPCP_orbitFun ℱ⟩

/-- **Proposition 3.3(3)** bundled for metric domains `X`:
`IsEquiBaireOne ℱ ↔ HasLTZ (orbitFun ℱ)`. -/
theorem proposition_3_3_metric {X : Type*} [PseudoMetricSpace X] (ℱ : Set (X → Y)) :
    IsEquiBaireOne ℱ ↔ HasLTZ (orbitFun ℱ) :=
  isEquiBaireOne_iff_hasLTZ_orbitFun ℱ

end OrbitReduction

/-! ### Remark 3.4: Bounded metric `d^* = min(d, 1)` -/

section TruncatedMetricSection

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]

/-- Pushforward of a function family `ℱ : Set (X → Y)` to the canonical bounded metric space
`Metric.TruncatedMetric Y` (`d^*(x, y) = min(d(x, y), 1)`). -/
@[expose]
def truncateFamily (ℱ : Set (X → Y)) : Set (X → Metric.TruncatedMetric Y) :=
  (fun f : X → Y ↦ Metric.TruncatedMetric.ofVal ∘ f) '' ℱ

omit [TopologicalSpace X] [PseudoMetricSpace Y] in
lemma truncateFamily_def (ℱ : Set (X → Y)) :
    truncateFamily ℱ = (fun f : X → Y ↦ Metric.TruncatedMetric.ofVal ∘ f) '' ℱ := rfl

omit [TopologicalSpace X] [PseudoMetricSpace Y] in
@[simp, grind =]
lemma mem_truncateFamily_iff {ℱ : Set (X → Y)} {g : X → Metric.TruncatedMetric Y} :
    g ∈ truncateFamily ℱ ↔
      ∃ f ∈ ℱ, Metric.TruncatedMetric.ofVal ∘ f = g := Iff.rfl

/-- **Remark 3.4**: Replacing `d` by `d^* = min(d, 1)` preserves equicontinuity
at a point and all equi-properties of Section 3.1. -/
theorem equicontinuousAt_truncateFamily_iff (ℱ : Set (X → Y)) (x : X) :
    EquicontinuousAt (fun f : truncateFamily ℱ ↦ f.1) x ↔
      EquicontinuousAt (fun f : ℱ ↦ f.1) x := by
  simp only [Metric.equicontinuousAt_iff_right, _root_.eventually_nhds_iff]
  constructor
  · intro h ε hε
    obtain ⟨U, hUball, hUo, hxU⟩ := h (min ε (1 / 2)) (lt_min hε (by norm_num))
    refine ⟨U, fun y hyU ⟨f, hf⟩ ↦ ?_, hUo, hxU⟩
    have hlt := hUball y hyU ⟨Metric.TruncatedMetric.ofVal ∘ f, ⟨f, hf, rfl⟩⟩
    exact lt_of_lt_of_le
      ((Metric.TruncatedMetric.dist_lt_iff (min_le_right _ _)).mp hlt)
      (min_le_left _ _)
  · intro h ε hε
    obtain ⟨U, hUball, hUo, hxU⟩ := h ε hε
    refine ⟨U, ?_, hUo, hxU⟩
    rintro y hyU ⟨_, f, hf, rfl⟩
    exact lt_of_le_of_lt (min_le_left _ _) (hUball y hyU ⟨f, hf⟩)

theorem isEquiWeaklySeparated_truncateFamily_iff (ℱ : Set (X → Y)) :
    IsEquiWeaklySeparated (truncateFamily ℱ) ↔ IsEquiWeaklySeparated ℱ := by
  constructor
  · intro hℱ ε hε
    obtain ⟨V, hV, hdist⟩ := hℱ (min ε (1 / 2)) (lt_min hε (by norm_num))
    refine ⟨V, hV, fun x y hxy hyx f hf ↦ ?_⟩
    have hlt := hdist x y hxy hyx (Metric.TruncatedMetric.ofVal ∘ f) ⟨f, hf, rfl⟩
    exact lt_of_lt_of_le
      ((Metric.TruncatedMetric.dist_lt_iff (min_le_right _ _)).mp hlt)
      (min_le_left _ _)
  · intro hℱ ε hε
    obtain ⟨V, hV, hdist⟩ := hℱ ε hε
    refine ⟨V, hV, ?_⟩
    rintro x y hxy hyx _ ⟨f, hf, rfl⟩
    exact lt_of_le_of_lt (min_le_left _ _) (hdist x y hxy hyx f hf)

theorem isEquiBaireOne_truncateFamily_iff {X : Type*} [PseudoMetricSpace X] (ℱ : Set (X → Y)) :
    IsEquiBaireOne (truncateFamily ℱ) ↔ IsEquiBaireOne ℱ := by
  rw [← isEquiWeaklySeparated_iff_isEquiBaireOne, ← isEquiWeaklySeparated_iff_isEquiBaireOne]
  exact isEquiWeaklySeparated_truncateFamily_iff ℱ

theorem isEquiFragmentable_truncateFamily_iff (ℱ : Set (X → Y)) :
    IsEquiFragmentable (truncateFamily ℱ) ↔ IsEquiFragmentable ℱ := by
  constructor
  · intro hℱ ε hε F hFc hFne
    obtain ⟨U, hUo, hUne, hdiam⟩ := hℱ (min ε (1 / 2)) (lt_min hε (by norm_num)) F hFc hFne
    refine ⟨U, hUo, hUne, fun f hf ↦ ?_⟩
    have himg : (Metric.TruncatedMetric.ofVal ∘ f) '' (U ∩ F) =
        Metric.TruncatedMetric.ofVal '' (f '' (U ∩ F)) := by
      ext z; simp [mem_image]
    have h0 := hdiam (Metric.TruncatedMetric.ofVal ∘ f) ⟨f, hf, rfl⟩
    rw [himg] at h0
    have h1 := (Metric.TruncatedMetric.ediam_lt_iff (min_le_right _ _)).mp h0
    exact h1.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  · intro hℱ ε hε F hFc hFne
    obtain ⟨U, hUo, hUne, hdiam⟩ := hℱ ε hε F hFc hFne
    refine ⟨U, hUo, hUne, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    refine lt_of_le_of_lt (Metric.ediam_le_iff.mpr ?_) (hdiam f hf)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (min_le_left _ _).trans (Metric.edist_le_ediam_of_mem
      (mem_image_of_mem f hx) (mem_image_of_mem f hy))

theorem isEquiCliquish_truncateFamily_iff (ℱ : Set (X → Y)) :
    IsEquiCliquish (truncateFamily ℱ) ↔ IsEquiCliquish ℱ := by
  constructor
  · intro hℱ ε hε U hUo hUne
    obtain ⟨O, hOU, hOo, hOne, hdiam⟩ := hℱ (min ε (1 / 2)) (lt_min hε (by norm_num)) U hUo hUne
    refine ⟨O, hOU, hOo, hOne, fun f hf ↦ ?_⟩
    have himg : (Metric.TruncatedMetric.ofVal ∘ f) '' O =
        Metric.TruncatedMetric.ofVal '' (f '' O) := by
      ext z; simp [mem_image]
    have h0 := hdiam (Metric.TruncatedMetric.ofVal ∘ f) ⟨f, hf, rfl⟩
    rw [himg] at h0
    have h1 := (Metric.TruncatedMetric.ediam_lt_iff (min_le_right _ _)).mp h0
    exact h1.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  · intro hℱ ε hε U hUo hUne
    obtain ⟨O, hOU, hOo, hOne, hdiam⟩ := hℱ ε hε U hUo hUne
    refine ⟨O, hOU, hOo, hOne, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    refine lt_of_le_of_lt (Metric.ediam_le_iff.mpr ?_) (hdiam f hf)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (min_le_left _ _).trans (Metric.edist_le_ediam_of_mem
      (mem_image_of_mem f hx) (mem_image_of_mem f hy))

theorem isEquiLP_truncateFamily_iff (ℱ : Set (X → Y)) :
    IsEquiLP (truncateFamily ℱ) ↔ IsEquiLP ℱ := by
  constructor
  · intro hℱ ε hε
    obtain ⟨C, hCc, hCcov, hCdiam⟩ := hℱ (min ε (1 / 2)) (lt_min hε (by norm_num))
    refine ⟨C, hCc, hCcov, fun n f hf ↦ ?_⟩
    have himg : (Metric.TruncatedMetric.ofVal ∘ f) '' C n =
        Metric.TruncatedMetric.ofVal '' (f '' C n) := by
      ext z; simp [mem_image]
    have h0 := hCdiam n (Metric.TruncatedMetric.ofVal ∘ f) ⟨f, hf, rfl⟩
    rw [himg] at h0
    have h1 := (Metric.TruncatedMetric.ediam_le_iff (le_min hε.le (by norm_num))
      (min_le_right _ _)).mp h0
    exact h1.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  · intro hℱ ε hε
    obtain ⟨C, hCc, hCcov, hCdiam⟩ := hℱ ε hε
    refine ⟨C, hCc, hCcov, fun n ↦ ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    refine (Metric.ediam_le_iff.mpr ?_).trans (hCdiam n f hf)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (min_le_left _ _).trans (Metric.edist_le_ediam_of_mem
      (mem_image_of_mem f hx) (mem_image_of_mem f hy))

theorem isEquiGLP_truncateFamily_iff (ℱ : Set (X → Y)) :
    IsEquiGLP (truncateFamily ℱ) ↔ IsEquiGLP ℱ := by
  constructor
  · intro hℱ ε hε
    obtain ⟨𝒜, h𝒜sd, h𝒜c, h𝒜cov, h𝒜diam⟩ := hℱ (min ε (1 / 2)) (lt_min hε (by norm_num))
    refine ⟨𝒜, h𝒜sd, h𝒜c, h𝒜cov, fun A hA f hf ↦ ?_⟩
    have himg : (Metric.TruncatedMetric.ofVal ∘ f) '' A =
        Metric.TruncatedMetric.ofVal '' (f '' A) := by
      ext z; simp [mem_image]
    have h0 := h𝒜diam A hA (Metric.TruncatedMetric.ofVal ∘ f) ⟨f, hf, rfl⟩
    rw [himg] at h0
    have h1 := (Metric.TruncatedMetric.ediam_le_iff (le_min hε.le (by norm_num))
      (min_le_right _ _)).mp h0
    exact h1.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  · intro hℱ ε hε
    obtain ⟨𝒜, h𝒜sd, h𝒜c, h𝒜cov, h𝒜diam⟩ := hℱ ε hε
    refine ⟨𝒜, h𝒜sd, h𝒜c, h𝒜cov, fun A hA ↦ ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    refine (Metric.ediam_le_iff.mpr ?_).trans (h𝒜diam A hA f hf)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (min_le_left _ _).trans (Metric.edist_le_ediam_of_mem
      (mem_image_of_mem f hx) (mem_image_of_mem f hy))

theorem hasPECP_truncateFamily_iff (ℱ : Set (X → Y)) :
    HasPECP (truncateFamily ℱ) ↔ HasPECP ℱ := by
  refine forall₃_congr fun F _ _ ↦ exists_congr fun x ↦ ?_
  simp only [Metric.equicontinuousAt_iff_right, _root_.eventually_nhds_iff]
  constructor
  · intro h ε hε
    obtain ⟨U, hUball, hUo, hxU⟩ := h (min ε (1 / 2)) (lt_min hε (by norm_num))
    refine ⟨U, fun y hyU ⟨f, hf⟩ ↦ ?_, hUo, hxU⟩
    have hlt := hUball y hyU ⟨Metric.TruncatedMetric.ofVal ∘ f, ⟨f, hf, rfl⟩⟩
    exact lt_of_lt_of_le
      ((Metric.TruncatedMetric.dist_lt_iff (min_le_right _ _)).mp hlt)
      (min_le_left _ _)
  · intro h ε hε
    obtain ⟨U, hUball, hUo, hxU⟩ := h ε hε
    refine ⟨U, ?_, hUo, hxU⟩
    rintro y hyU ⟨_, f, hf, rfl⟩
    exact lt_of_le_of_lt (min_le_left _ _) (hUball y hyU ⟨f, hf⟩)

/-- Summary of **Remark 3.4**: all equi-properties from Definition 3.1 are
invariant under replacing the target metric `d` by `d^* = min(d, 1)`. -/
theorem remark_3_4 (ℱ : Set (X → Y)) :
    (IsEquiWeaklySeparated (truncateFamily ℱ) ↔ IsEquiWeaklySeparated ℱ) ∧
    (IsEquiFragmentable (truncateFamily ℱ) ↔ IsEquiFragmentable ℱ) ∧
    (IsEquiCliquish (truncateFamily ℱ) ↔ IsEquiCliquish ℱ) ∧
    (IsEquiLP (truncateFamily ℱ) ↔ IsEquiLP ℱ) ∧
    (IsEquiGLP (truncateFamily ℱ) ↔ IsEquiGLP ℱ) ∧
    (HasPECP (truncateFamily ℱ) ↔ HasPECP ℱ) :=
  ⟨isEquiWeaklySeparated_truncateFamily_iff ℱ,
   isEquiFragmentable_truncateFamily_iff ℱ,
   isEquiCliquish_truncateFamily_iff ℱ,
   isEquiLP_truncateFamily_iff ℱ,
   isEquiGLP_truncateFamily_iff ℱ,
   hasPECP_truncateFamily_iff ℱ⟩

/-- **Remark 3.4** (`\label{remi}`, metric domain): When `X` is a metric space, replacing `d` by
`d^* = min(d, 1)` preserves `IsEquiBaireOne`. -/
theorem remark_3_4_metric {X : Type*} [PseudoMetricSpace X] (ℱ : Set (X → Y)) :
    IsEquiBaireOne (truncateFamily ℱ) ↔ IsEquiBaireOne ℱ :=
  isEquiBaireOne_truncateFamily_iff ℱ

end TruncatedMetricSection

/-! ### Propositions 3.5, 3.6, 3.7 -/

section EquiApplications

/-- **Proposition 3.5**: Let `X, Y` be metric spaces and `ℱ : Set (X → Y)`:
1. If `ℱ` has `(PECP)`, then `ℱ` is equi-Baire 1.
2. If `X` is hereditarily Baire, then `ℱ` is equi-Baire 1 iff `ℱ` has `(PECP)`. -/
theorem HasPECP.isEquiBaireOne {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ℱ : Set (X → Y)} (hℱ : HasPECP ℱ) : IsEquiBaireOne ℱ := by
  rw [← isEquiBaireOne_truncateFamily_iff, isEquiBaireOne_iff_hasLTZ_orbitFun]
  have hpcp : HasPCP (orbitFun (truncateFamily ℱ)) :=
    (hasPECP_iff_hasPCP_orbitFun _).mp ((hasPECP_truncateFamily_iff ℱ).mpr hℱ)
  exact isWeaklySeparated_iff_hasLTZ.mp hpcp.isFragmentable.isWeaklySeparated

theorem isEquiBaireOne_iff_hasPECP {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hX : TopologicalSpace.IsHereditarilyBaireSpace X) (ℱ : Set (X → Y)) :
    IsEquiBaireOne ℱ ↔ HasPECP ℱ := by
  refine ⟨fun hℱ ↦ ?_, HasPECP.isEquiBaireOne⟩
  rw [← hasPECP_truncateFamily_iff, hasPECP_iff_hasPCP_orbitFun]
  have hltz : HasLTZ (orbitFun (truncateFamily ℱ)) :=
    (isEquiBaireOne_iff_hasLTZ_orbitFun _).mp ((isEquiBaireOne_truncateFamily_iff ℱ).mpr hℱ)
  exact hltz.hasPCP hX

theorem proposition_3_5 {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ℱ : Set (X → Y)) :
    (HasPECP ℱ → IsEquiBaireOne ℱ) ∧
    (TopologicalSpace.IsHereditarilyBaireSpace X → (IsEquiBaireOne ℱ ↔ HasPECP ℱ)) :=
  ⟨HasPECP.isEquiBaireOne, fun hX ↦ isEquiBaireOne_iff_hasPECP hX ℱ⟩

/-- **Proposition 3.6(1)**: On a Baire topological space `X`, every equi-GLP
family is equi-cliquish. -/
theorem IsEquiGLP.isEquiCliquish {X Y : Type*} [TopologicalSpace X] [BaireSpace X]
    [PseudoMetricSpace Y] {ℱ : Set (X → Y)} (hℱ : IsEquiGLP ℱ) : IsEquiCliquish ℱ := by
  rw [← isEquiCliquish_truncateFamily_iff, isEquiCliquish_iff_isCliquish_orbitFun]
  exact ((isEquiGLP_iff_hasGLP_orbitFun _).mp ((isEquiGLP_truncateFamily_iff ℱ).mpr hℱ)).isCliquish

/-- **Proposition 3.6(2)**: On a Baire metric space `X`, every equi-Baire 1
family is equi-cliquish. -/
theorem IsEquiBaireOne.isEquiCliquish {X Y : Type*} [PseudoMetricSpace X] [BaireSpace X]
    [PseudoMetricSpace Y] {ℱ : Set (X → Y)} (hℱ : IsEquiBaireOne ℱ) : IsEquiCliquish ℱ := by
  rw [← isEquiCliquish_truncateFamily_iff, isEquiCliquish_iff_isCliquish_orbitFun]
  have hltz : HasLTZ (orbitFun (truncateFamily ℱ)) :=
    (isEquiBaireOne_iff_hasLTZ_orbitFun _).mp ((isEquiBaireOne_truncateFamily_iff ℱ).mpr hℱ)
  exact hltz.hasGLP.isCliquish

theorem proposition_3_6 {X Y : Type*} [PseudoMetricSpace X] [BaireSpace X]
    [PseudoMetricSpace Y] (ℱ : Set (X → Y)) :
    (IsEquiGLP ℱ → IsEquiCliquish ℱ) ∧ (IsEquiBaireOne ℱ → IsEquiCliquish ℱ) :=
  ⟨IsEquiGLP.isEquiCliquish, IsEquiBaireOne.isEquiCliquish⟩

/-- The set `equicontinuityPoints ℱ` (`EC(ℱ)`) of equicontinuity points of `ℱ`. -/
@[expose]
def equicontinuityPoints {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (ℱ : Set (X → Y)) : Set X :=
  {x : X | EquicontinuousAt (fun f : ℱ ↦ f.1) x}

lemma mem_equicontinuityPoints_iff {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {ℱ : Set (X → Y)} {x : X} :
    x ∈ equicontinuityPoints ℱ ↔ EquicontinuousAt (fun f : ℱ ↦ f.1) x :=
  Iff.rfl

/-- Characterization `EC(ℱ) = ⋂ n, ⋃ {U | U nonempty open, ∀ f ∈ ℱ, ediam(f '' U) < 1/(n+1)}`. -/
theorem equicontinuityPoints_eq_iInter {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (ℱ : Set (X → Y)) :
    equicontinuityPoints ℱ = ⋂ n : ℕ, ⋃₀ {U : Set X | IsOpen U ∧ U.Nonempty ∧
      ∀ f ∈ ℱ, Metric.ediam (f '' U) < ENNReal.ofReal (1 / ((n : ℝ) + 1))} := by
  ext x
  simp only [equicontinuityPoints, mem_ofPred_eq, Metric.equicontinuousAt_iff_right,
    _root_.eventually_nhds_iff, mem_iInter, mem_sUnion]
  constructor
  · intro hx n
    obtain ⟨U, hUball, hUo, hxU⟩ := hx (1 / (5 * ((n : ℝ) + 1))) (by positivity)
    refine ⟨U, ⟨hUo, ⟨x, hxU⟩, fun f hf ↦ ediam_lt_of_forall_dist_lt (by positivity) ?_⟩, hxU⟩
    rintro _ ⟨y₁, hy₁U, rfl⟩ _ ⟨y₂, hy₂U, rfl⟩
    have h1 : dist (f y₁) (f x) < 1 / (5 * ((n : ℝ) + 1)) :=
      dist_comm (f x) (f y₁) ▸ hUball y₁ hy₁U ⟨f, hf⟩
    have h2 : dist (f y₂) (f x) < 1 / (5 * ((n : ℝ) + 1)) :=
      dist_comm (f x) (f y₂) ▸ hUball y₂ hy₂U ⟨f, hf⟩
    have hsum : 1 / (5 * ((n : ℝ) + 1)) + 1 / (5 * ((n : ℝ) + 1)) < (1 / ((n : ℝ) + 1)) / 2 := by
      field_simp
      linarith
    exact (dist_triangle_right _ _ _).trans_lt ((add_lt_add h1 h2).trans hsum)
  · intro hx ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨U, ⟨hUo, _, hUdiam⟩, hxU⟩ := hx n
    refine ⟨U, fun y hyU ⟨f, hf⟩ ↦ ?_, hUo, hxU⟩
    have hed : edist (f y) (f x) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      (Metric.edist_le_ediam_of_mem (mem_image_of_mem f hyU) (mem_image_of_mem f hxU)).trans_lt
        (hUdiam f hf)
    rw [edist_dist] at hed
    exact dist_comm (f y) (f x) ▸ ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hed).trans hn

/-- For any family `ℱ : Set (X → Y)`, `equicontinuityPoints ℱ` is a $G_\delta$ set. -/
theorem isGδ_equicontinuityPoints {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (ℱ : Set (X → Y)) : IsGδ (equicontinuityPoints ℱ) := by
  have heq : equicontinuityPoints ℱ = {x : X | ContinuousAt (orbitFun (truncateFamily ℱ)) x} := by
    ext x
    rw [mem_equicontinuityPoints_iff, ← equicontinuousAt_truncateFamily_iff,
      equicontinuousAt_iff_continuousAt_orbitFun]
    rfl
  rw [heq, ← setOf_oscillation_eq_zero]
  exact isGδ_setOf_oscillation_eq_zero _

/-- **Proposition 3.7**: Let `X` be a Baire topological space, `Y` be a metric
space, and `ℱ : Set (X → Y)`:
1. If `ℱ` is equi-cliquish (in particular, if `ℱ` is equi-GLP), then `equicontinuityPoints ℱ` is
   a dense $G_\delta$ set.
2. If `X` is a metric space and `ℱ` is equi-Baire 1, then `equicontinuityPoints ℱ` is a dense
   $G_\delta$ set. -/
theorem IsEquiCliquish.dense_equicontinuityPoints {X Y : Type*} [TopologicalSpace X] [BaireSpace X]
    [PseudoMetricSpace Y] {ℱ : Set (X → Y)} (hℱ : IsEquiCliquish ℱ) :
    Dense (equicontinuityPoints ℱ) := by
  have heq : equicontinuityPoints ℱ = {x : X | ContinuousAt (orbitFun (truncateFamily ℱ)) x} := by
    ext x
    rw [mem_equicontinuityPoints_iff, ← equicontinuousAt_truncateFamily_iff,
      equicontinuousAt_iff_continuousAt_orbitFun]
    rfl
  rw [heq, ← hasPWD_iff_dense_continuousAt]
  exact ((isEquiCliquish_iff_isCliquish_orbitFun _).mp
    ((isEquiCliquish_truncateFamily_iff ℱ).mpr hℱ)).hasPWD

theorem IsEquiGLP.dense_equicontinuityPoints {X Y : Type*} [TopologicalSpace X] [BaireSpace X]
    [PseudoMetricSpace Y] {ℱ : Set (X → Y)} (hℱ : IsEquiGLP ℱ) :
    Dense (equicontinuityPoints ℱ) :=
  hℱ.isEquiCliquish.dense_equicontinuityPoints

theorem IsEquiBaireOne.dense_equicontinuityPoints {X Y : Type*} [PseudoMetricSpace X]
    [BaireSpace X] [PseudoMetricSpace Y] {ℱ : Set (X → Y)} (hℱ : IsEquiBaireOne ℱ) :
    Dense (equicontinuityPoints ℱ) :=
  hℱ.isEquiCliquish.dense_equicontinuityPoints

theorem proposition_3_7 {X Y : Type*} [TopologicalSpace X] [BaireSpace X]
    [PseudoMetricSpace Y] (ℱ : Set (X → Y)) :
    (IsEquiCliquish ℱ → IsGδ (equicontinuityPoints ℱ) ∧ Dense (equicontinuityPoints ℱ)) ∧
    (IsEquiGLP ℱ → IsGδ (equicontinuityPoints ℱ) ∧ Dense (equicontinuityPoints ℱ)) :=
  ⟨fun h ↦ ⟨isGδ_equicontinuityPoints ℱ, h.dense_equicontinuityPoints⟩,
   fun h ↦ ⟨isGδ_equicontinuityPoints ℱ, h.dense_equicontinuityPoints⟩⟩

theorem proposition_3_7_metric {X Y : Type*} [PseudoMetricSpace X] [BaireSpace X]
    [PseudoMetricSpace Y] (ℱ : Set (X → Y)) :
    IsEquiBaireOne ℱ → IsGδ (equicontinuityPoints ℱ) ∧ Dense (equicontinuityPoints ℱ) :=
  fun h ↦ ⟨isGδ_equicontinuityPoints ℱ, h.dense_equicontinuityPoints⟩

end EquiApplications

/-! ### Section 3.2: Closures in the topology of pointwise convergence -/

section PointwiseClosures

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]

omit [TopologicalSpace X] in
private lemma exists_mem_of_mem_closure_pi {ℱ : Set (X → Y)} {g : X → Y}
    (hg : g ∈ closure ℱ) (I : Finset X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f ∈ ℱ, ∀ x ∈ I, dist (f x) (g x) < δ := by
  have hmem : {f : X → Y | ∀ x ∈ I, dist (f x) (g x) < δ} ∈ 𝓝 g :=
    set_pi_mem_nhds I.finite_toSet fun x _ ↦ Metric.ball_mem_nhds (g x) hδ
  obtain ⟨f, hfball, hfℱ⟩ := mem_closure_iff_nhds.mp hg _ hmem
  exact ⟨f, hfℱ, hfball⟩

omit [TopologicalSpace X] in
private lemma exists_mem_of_mem_closure_pi_two {ℱ : Set (X → Y)} {g : X → Y}
    (hg : g ∈ closure ℱ) (x y : X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f ∈ ℱ, dist (f x) (g x) < δ ∧ dist (f y) (g y) < δ := by
  classical
  obtain ⟨f, hf, h⟩ := exists_mem_of_mem_closure_pi hg {x, y} hδ
  exact ⟨f, hf, h x (Finset.mem_insert_self x {y}),
    h y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩

/-- **Proposition 3.8** (Kelley, Ch. 7, Thm. 14): Equicontinuity at `x₀` is preserved under closure
in the topology of pointwise convergence. -/
theorem EquicontinuousAt.closure_pi {ℱ : Set (X → Y)} {x₀ : X}
    (hℱ : EquicontinuousAt (fun f : ℱ ↦ f.1) x₀) :
    EquicontinuousAt (fun g : (closure ℱ : Set (X → Y)) ↦ g.1) x₀ := by
  rw [Metric.equicontinuousAt_iff_right] at hℱ ⊢
  intro ε hε
  obtain ⟨V, hVball, hVo, hx₀V⟩ := _root_.eventually_nhds_iff.mp (hℱ (ε / 3) (by positivity))
  refine _root_.eventually_nhds_iff.mpr ⟨V, fun x hxV ⟨g, hg⟩ ↦ ?_, hVo, hx₀V⟩
  obtain ⟨f, hf, hfx₀, hfx⟩ := exists_mem_of_mem_closure_pi_two hg x₀ x (by positivity : 0 < ε / 3)
  have hff : dist (f x₀) (f x) < ε / 3 := hVball x hxV ⟨f, hf⟩
  have h1 : dist (g x₀) (g x) ≤ dist (g x₀) (f x₀) + dist (f x₀) (g x) := dist_triangle _ _ _
  have h2 : dist (f x₀) (g x) ≤ dist (f x₀) (f x) + dist (f x) (g x) := dist_triangle _ _ _
  rw [dist_comm (g x₀) (f x₀)] at h1
  linarith

/-- **Proposition 3.9** (Lecomte, Prop. 35): Being equi-Baire 1 is preserved under closure in the
topology of pointwise convergence. -/
theorem IsEquiBaireOne.closure_pi {X : Type*} [PseudoMetricSpace X] {ℱ : Set (X → Y)}
    (hℱ : IsEquiBaireOne ℱ) : IsEquiBaireOne (closure ℱ) := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hdist⟩ := hℱ (ε / 3) (by positivity)
  refine ⟨δ, hδ_pos, fun x y hxy g hg ↦ ?_⟩
  obtain ⟨f, hf, hfx, hfy⟩ := exists_mem_of_mem_closure_pi_two hg x y (by positivity : 0 < ε / 3)
  have hff : dist (f x) (f y) < ε / 3 := hdist x y hxy f hf
  have h1 : dist (g x) (g y) ≤ dist (g x) (f x) + dist (f x) (g y) := dist_triangle _ _ _
  have h2 : dist (f x) (g y) ≤ dist (f x) (f y) + dist (f y) (g y) := dist_triangle _ _ _
  rw [dist_comm (g x) (f x)] at h1
  linarith

/-- **Proposition 3.10** (BHH, Prop. 4.1) & **Proposition 3.12(1)**: Being equi-Lebesgue is
preserved under closure in the topology of pointwise convergence. -/
theorem IsEquiLP.closure_pi {ℱ : Set (X → Y)} (hℱ : IsEquiLP ℱ) :
    IsEquiLP (closure ℱ) := by
  intro ε hε
  obtain ⟨C, hCc, hCcov, hCdiam⟩ := hℱ (ε / 3) (by positivity)
  refine ⟨C, hCc, hCcov, fun n g hg ↦ Metric.ediam_le_of_forall_dist_le ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨f, hf, hfx, hfy⟩ := exists_mem_of_mem_closure_pi_two hg x y (by positivity : 0 < ε / 3)
  have hed : edist (f x) (f y) ≤ ENNReal.ofReal (ε / 3) :=
    (Metric.edist_le_ediam_of_mem (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans
      (hCdiam n f hf)
  rw [edist_dist] at hed
  have hff : dist (f x) (f y) ≤ ε / 3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
  have h1 : dist (g x) (g y) ≤ dist (g x) (f x) + dist (f x) (g y) := dist_triangle _ _ _
  have h2 : dist (f x) (g y) ≤ dist (f x) (f y) + dist (f y) (g y) := dist_triangle _ _ _
  rw [dist_comm (g x) (f x)] at h1
  linarith

/-- **Proposition 3.11**: Being equi-weakly separated is preserved under closure in the topology
of pointwise convergence. -/
theorem IsEquiWeaklySeparated.closure_pi {ℱ : Set (X → Y)} (hℱ : IsEquiWeaklySeparated ℱ) :
    IsEquiWeaklySeparated (closure ℱ) := by
  intro ε hε
  obtain ⟨V, hV, hdist⟩ := hℱ (ε / 3) (by positivity)
  refine ⟨V, hV, fun x y hxy hyx g hg ↦ ?_⟩
  obtain ⟨f, hf, hfx, hfy⟩ := exists_mem_of_mem_closure_pi_two hg x y (by positivity : 0 < ε / 3)
  have hff : dist (f x) (f y) < ε / 3 := hdist x y hxy hyx f hf
  have h1 : dist (g x) (g y) ≤ dist (g x) (f x) + dist (f x) (g y) := dist_triangle _ _ _
  have h2 : dist (f x) (g y) ≤ dist (f x) (f y) + dist (f y) (g y) := dist_triangle _ _ _
  rw [dist_comm (g x) (f x)] at h1
  linarith

/-- **Proposition 3.12(2)**: Being equi-GLP is preserved under closure in the topology of
pointwise convergence. -/
theorem IsEquiGLP.closure_pi {ℱ : Set (X → Y)} (hℱ : IsEquiGLP ℱ) :
    IsEquiGLP (closure ℱ) := by
  intro ε hε
  obtain ⟨𝒜, h𝒜sd, h𝒜c, h𝒜cov, h𝒜diam⟩ := hℱ (ε / 3) (by positivity)
  refine ⟨𝒜, h𝒜sd, h𝒜c, h𝒜cov, fun A hA g hg ↦ Metric.ediam_le_of_forall_dist_le ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨f, hf, hfx, hfy⟩ := exists_mem_of_mem_closure_pi_two hg x y (by positivity : 0 < ε / 3)
  have hed : edist (f x) (f y) ≤ ENNReal.ofReal (ε / 3) :=
    (Metric.edist_le_ediam_of_mem (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans
      (h𝒜diam A hA f hf)
  rw [edist_dist] at hed
  have hff : dist (f x) (f y) ≤ ε / 3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
  have h1 : dist (g x) (g y) ≤ dist (g x) (f x) + dist (f x) (g y) := dist_triangle _ _ _
  have h2 : dist (f x) (g y) ≤ dist (f x) (f y) + dist (f y) (g y) := dist_triangle _ _ _
  rw [dist_comm (g x) (f x)] at h1
  linarith

/-- **Proposition 3.12(3)**: Being equi-cliquish is preserved under closure in the topology of
pointwise convergence. -/
theorem IsEquiCliquish.closure_pi {ℱ : Set (X → Y)} (hℱ : IsEquiCliquish ℱ) :
    IsEquiCliquish (closure ℱ) := by
  intro ε hε U hUo hUne
  obtain ⟨O, hOU, hOo, hOne, hdiam⟩ := hℱ (ε / 4) (by positivity) U hUo hUne
  refine ⟨O, hOU, hOo, hOne, fun g hg ↦ ?_⟩
  refine (Metric.ediam_le_of_forall_dist_le ?_).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith : 3 * ε / 4 < ε))
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨f, hf, hfx, hfy⟩ := exists_mem_of_mem_closure_pi_two hg x y (by positivity : 0 < ε / 4)
  have hed : edist (f x) (f y) < ENNReal.ofReal (ε / 4) :=
    (Metric.edist_le_ediam_of_mem (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans_lt
      (hdiam f hf)
  rw [edist_dist] at hed
  have hff : dist (f x) (f y) < ε / 4 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hed
  have h1 : dist (g x) (g y) ≤ dist (g x) (f x) + dist (f x) (g y) := dist_triangle _ _ _
  have h2 : dist (f x) (g y) ≤ dist (f x) (f y) + dist (f y) (g y) := dist_triangle _ _ _
  rw [dist_comm (g x) (f x)] at h1
  linarith

/-- **Proposition 3.12(4)**: Being equi-fragmentable is preserved under closure in the topology of
pointwise convergence. -/
theorem IsEquiFragmentable.closure_pi {ℱ : Set (X → Y)} (hℱ : IsEquiFragmentable ℱ) :
    IsEquiFragmentable (closure ℱ) := by
  intro ε hε F hFc hFne
  obtain ⟨U, hUo, hUne, hdiam⟩ := hℱ (ε / 4) (by positivity) F hFc hFne
  refine ⟨U, hUo, hUne, fun g hg ↦ ?_⟩
  refine (Metric.ediam_le_of_forall_dist_le ?_).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith : 3 * ε / 4 < ε))
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨f, hf, hfx, hfy⟩ := exists_mem_of_mem_closure_pi_two hg x y (by positivity : 0 < ε / 4)
  have hed : edist (f x) (f y) < ENNReal.ofReal (ε / 4) :=
    (Metric.edist_le_ediam_of_mem (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans_lt
      (hdiam f hf)
  rw [edist_dist] at hed
  have hff : dist (f x) (f y) < ε / 4 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hed
  have h1 : dist (g x) (g y) ≤ dist (g x) (f x) + dist (f x) (g y) := dist_triangle _ _ _
  have h2 : dist (f x) (g y) ≤ dist (f x) (f y) + dist (f y) (g y) := dist_triangle _ _ _
  rw [dist_comm (g x) (f x)] at h1
  linarith

/-- **Proposition 3.12(5)**: Having `(PECP)` is preserved under closure in the topology of
pointwise convergence. -/
theorem HasPECP.closure_pi {ℱ : Set (X → Y)} (hℱ : HasPECP ℱ) :
    HasPECP (closure ℱ) := by
  intro F hFc hFne
  obtain ⟨x, hx⟩ := hℱ F hFc hFne
  refine ⟨x, ?_⟩
  simp only [Metric.equicontinuousAt_iff_right, _root_.eventually_nhds_iff] at hx ⊢
  intro ε hε
  obtain ⟨U, hUball, hUo, hxU⟩ := hx (ε / 3) (by positivity)
  refine ⟨U, fun y hyU ⟨g, hg⟩ ↦ ?_, hUo, hxU⟩
  obtain ⟨f, hf, hfx, hfy⟩ :=
    exists_mem_of_mem_closure_pi_two hg x.1 y.1 (by positivity : 0 < ε / 3)
  have hff : dist (f x.1) (f y.1) < ε / 3 := hUball y hyU ⟨f, hf⟩
  have h1 : dist (g x.1) (g y.1) ≤ dist (g x.1) (f x.1) + dist (f x.1) (g y.1) :=
    dist_triangle _ _ _
  have h2 : dist (f x.1) (g y.1) ≤ dist (f x.1) (f y.1) + dist (f y.1) (g y.1) :=
    dist_triangle _ _ _
  rw [dist_comm (g x.1) (f x.1)] at h1
  change dist (g x.1) (g y.1) < ε
  linarith

/-- **Proposition 3.12**: Summary of closure under the topology of pointwise convergence for
equi-Lebesgue, equi-GLP, equi-cliquish, equi-fragmentable, and `(PECP)` families. -/
theorem proposition_3_12 (ℱ : Set (X → Y)) :
    (IsEquiLP ℱ → IsEquiLP (closure ℱ)) ∧
    (IsEquiGLP ℱ → IsEquiGLP (closure ℱ)) ∧
    (IsEquiCliquish ℱ → IsEquiCliquish (closure ℱ)) ∧
    (IsEquiFragmentable ℱ → IsEquiFragmentable (closure ℱ)) ∧
    (HasPECP ℱ → HasPECP (closure ℱ)) :=
  ⟨IsEquiLP.closure_pi, IsEquiGLP.closure_pi, IsEquiCliquish.closure_pi,
   IsEquiFragmentable.closure_pi, HasPECP.closure_pi⟩

/-- Non-degenerate witness: the singleton family `{Set.indicator {(0 : ℝ)} 1}` on `ℝ → ℝ` is
equi-Baire 1 and satisfies `(PECP)` without being equicontinuous at `0`. -/
theorem equiFamilies_nondegenerate_witness :
    let ℱ : Set (ℝ → ℝ) := {Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ)}
    IsEquiBaireOne ℱ ∧ HasPECP ℱ ∧ ¬ EquicontinuousAt (fun f : ℱ ↦ f.1) (0 : ℝ) := by
  intro ℱ
  have hpcp : HasPECP ℱ := by
    intro F hFc hFne
    by_cases h0 : (0 : ℝ) ∈ F
    · rcases eq_or_ne F {0} with rfl | hne
      · refine ⟨⟨0, rfl⟩, Metric.equicontinuousAt_iff_right.mpr fun ε hε ↦ ?_⟩
        refine Eventually.of_forall fun ⟨y, hy⟩ ⟨f, hf⟩ ↦ ?_
        have hy0 : y = 0 := mem_singleton_iff.mp hy
        subst hy0
        simp [dist_self, hε]
      · have hex : ∃ z ∈ F, z ≠ (0 : ℝ) := by
          by_contra! hall
          exact hne (Subset.antisymm hall (singleton_subset_iff.mpr h0))
        obtain ⟨z, hzF, hz0⟩ := hex
        refine ⟨⟨z, hzF⟩, Metric.equicontinuousAt_iff_right.mpr fun ε hε ↦ ?_⟩
        have hnhds : {y : F | y.1 ≠ (0 : ℝ)} ∈ 𝓝 (⟨z, hzF⟩ : F) :=
          (isOpen_ne.preimage continuous_subtype_val).mem_nhds hz0
        refine Filter.mem_of_superset hnhds fun ⟨y, hyF⟩ hy0 ⟨f, hf⟩ ↦ ?_
        rcases mem_singleton_iff.mp hf with rfl
        have hy0' : y ≠ (0 : ℝ) := hy0
        simp only [domRestrict_apply, Set.indicator_of_notMem (mem_singleton_iff.not.mpr hz0),
          Set.indicator_of_notMem (mem_singleton_iff.not.mpr hy0'), dist_self]
        exact hε
    · refine ⟨⟨hFne.some, hFne.some_mem⟩, Metric.equicontinuousAt_iff_right.mpr fun ε hε ↦ ?_⟩
      refine Eventually.of_forall fun ⟨y, hyF⟩ ⟨f, hf⟩ ↦ ?_
      have h1 : hFne.some ≠ (0 : ℝ) := fun h ↦ h0 (h ▸ hFne.some_mem)
      have h2 : y ≠ (0 : ℝ) := fun h ↦ h0 (h ▸ hyF)
      rcases mem_singleton_iff.mp hf with rfl
      simp only [domRestrict_apply, Set.indicator_of_notMem (mem_singleton_iff.not.mpr h1),
        Set.indicator_of_notMem (mem_singleton_iff.not.mpr h2), dist_self]
      exact hε
  refine ⟨hpcp.isEquiBaireOne, hpcp, fun heq ↦ ?_⟩
  obtain ⟨U, hUball, hUo, hxU⟩ :=
    _root_.eventually_nhds_iff.mp (Metric.equicontinuousAt_iff_right.mp heq (1 / 2) (by norm_num))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo 0 hxU
  have h1 : δ / 2 ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  have h2 := hUball (δ / 2) h1 ⟨Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ), rfl⟩
  have hne0 : δ / 2 ≠ (0 : ℝ) := (half_pos hδ).ne'
  change dist (Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ) 0)
    (Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ) (δ / 2)) < 1 / 2 at h2
  rw [Set.indicator_of_mem (mem_singleton (0 : ℝ)),
    Set.indicator_of_notMem (mem_singleton_iff.not.mpr hne0), Pi.one_apply,
    Real.dist_eq, sub_zero, abs_one] at h2
  linarith

end PointwiseClosures

end Papers.arxiv_2512_15912
