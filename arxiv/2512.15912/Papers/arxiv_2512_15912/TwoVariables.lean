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

public import PaperLib.SetTheory.Descriptive.BernsteinSet
public import PaperLib.SetTheory.Descriptive.SelivanovHierarchy
public import Papers.arxiv_2512_15912.EquiFamilies
public import Papers.arxiv_2512_15912.SingleMap
public import Papers.arxiv_2512_15912.SingleMapDefs

import PaperLib.SetTheory.Descriptive.TransfiniteBaire
import PaperLib.Topology.Baire.SigmaDiscreteFamily
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Perfect

/-!
# Applications to Functions of Two Variables and Borel Class $\alpha$

This module formalizes Section 3.3 of Balcerzak, Holá, Karlova, and Szuca,
*"Borel 1 type mappings and the respective equi-families"* (`arXiv:2512.15912v3`), under standard
Lean axioms:

1. **Separate equicontinuity and Corollary 3.13**:
   `IsSeparatelyEquicontinuous`, Bouziad's separate-continuity theorem
   `isWeaklySeparated_of_separately_continuous`, and the orbit-function proof of
   `corollary_3_13` (`IsSeparatelyEquicontinuous ℱ → IsEquiWeaklySeparated ℱ`) and
   `corollary_3_13_metric` (`IsSeparatelyEquicontinuous ℱ → IsEquiBaireOne ℱ`).
2. **Negative solution to Problem 3.11**:
   `bernsteinDiagIndicator` and `bernsteinDiagSeq` built from `Descriptive.bernsteinSetReal`,
   whose $x$- and $y$-sections are Baire 1 / equi-Baire 1, whereas their restrictions to
   `A ×ˢ Set.univ` fail to be Baire 1 / equi-Baire 1 for every nonmeagre $G_\delta$ set `A ⊆ ℝ`.
3. **Borel class $\alpha$, `HasAlphaGLP`, Theorem 3.16, and Corollary 3.17**:
   `IsBorelClass`, `HasAlphaGLP`, `IsEquiAlphaGLP`, level-`1` bridges to `Descriptive.IsBaireOne`
   and `HasGLP`, Hansell's discrete-union closure for `Descriptive.IsSelivanovSigma0 γ`
   (`2 ≤ γ < Ordinal.omega 1`), uniform-limit closure of `IsBorelClass α`, `theorem_3_16`, and
   `corollary_3_17` generalizing Grande's theorem.

## Source correspondence

- `Equi_properties.tex` (`arXiv:2512.15912v3`, Section 3.3):
  - Corollary 3.13: `IsSeparatelyEquicontinuous`,
    `isWeaklySeparated_of_separately_continuous`, `corollary_3_13`, `corollary_3_13_metric`.
  - Problem 3.11: `bernsteinDiagIndicator`,
    `bernsteinDiagSeq`, `isBaireOne_bernsteinDiagIndicator_fst`,
    `isBaireOne_bernsteinDiagIndicator_snd`, `isEquiBaireOne_bernsteinDiagSeq_sections`,
    `not_isBaireOne_domRestrict_bernsteinDiagIndicator`,
    `not_isEquiBaireOne_domRestrict_bernsteinDiagSeq`.
  - Definition 3.14, Definition 3.15, Theorem 3.16, Corollary 3.17:
    `IsBorelClass`, `HasAlphaGLP`, `IsEquiAlphaGLP`, `theorem_3_16`, `corollary_3_17`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set TopologicalSpace Topology
open scoped Cardinal ENNReal Topology UniformConvergence Uniformity

namespace Papers.arxiv_2512_15912

/-! ### Separate equicontinuity and Corollary 3.13 -/

section SeparateEquicontinuity

/-- A family `ℱ : Set (X × Y → Z)` is **separately equicontinuous** (`IsSeparatelyEquicontinuous ℱ`)
if `{fun y ↦ f (x, y) | f ∈ ℱ}` is equicontinuous for every `x : X` and
`{fun x ↦ f (x, y) | f ∈ ℱ}` is equicontinuous for every `y : Y`. -/
@[expose]
def IsSeparatelyEquicontinuous {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PseudoMetricSpace Z] (ℱ : Set (X × Y → Z)) : Prop :=
  (∀ x : X, Equicontinuous (fun f : ℱ ↦ fun y : Y ↦ f.1 (x, y))) ∧
    (∀ y : Y, Equicontinuous (fun f : ℱ ↦ fun x : X ↦ f.1 (x, y)))

lemma isSeparatelyEquicontinuous_def {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PseudoMetricSpace Z] (ℱ : Set (X × Y → Z)) :
    IsSeparatelyEquicontinuous ℱ =
      ((∀ x : X, Equicontinuous (fun f : ℱ ↦ fun y : Y ↦ f.1 (x, y))) ∧
        (∀ y : Y, Equicontinuous (fun f : ℱ ↦ fun x : X ↦ f.1 (x, y)))) :=
  rfl

@[simp, grind =]
lemma isSeparatelyEquicontinuous_iff {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PseudoMetricSpace Z] {ℱ : Set (X × Y → Z)} :
    IsSeparatelyEquicontinuous ℱ ↔
      (∀ x : X, Equicontinuous (fun f : ℱ ↦ fun y : Y ↦ f.1 (x, y))) ∧
        (∀ y : Y, Equicontinuous (fun f : ℱ ↦ fun x : X ↦ f.1 (x, y))) :=
  Iff.rfl

/-- **Bouziad's separate-continuity lemma**: if `X, Y` are topological spaces, `Z` is a metric
space, and `f : X × Y → Z` has continuous `x`-sections and `y`-sections, then `f` is weakly
separated. -/
theorem isWeaklySeparated_of_separately_continuous {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [PseudoMetricSpace Z]
    {f : X × Y → Z} (hx : ∀ x : X, Continuous (fun y : Y ↦ f (x, y)))
    (hy : ∀ y : Y, Continuous (fun x : X ↦ f (x, y))) :
    IsWeaklySeparated f := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hVx : ∀ (x : X) (y : Y), ∃ U : Set Y,
      (∀ y' ∈ U, dist (f (x, y')) (f (x, y)) < ε / 2) ∧ IsOpen U ∧ y ∈ U := fun x y ↦
    _root_.mem_nhds_iff.mp (Metric.tendsto_nhds.mp ((hx x).tendsto y) (ε / 2) hε2)
  have hVy : ∀ (y : Y) (x : X), ∃ U : Set X,
      (∀ x' ∈ U, dist (f (x', y)) (f (x, y)) < ε / 2) ∧ IsOpen U ∧ x ∈ U := fun y x ↦
    _root_.mem_nhds_iff.mp (Metric.tendsto_nhds.mp ((hy y).tendsto x) (ε / 2) hε2)
  choose Vx hVx_dist hVx_o hVx_mem using hVx
  choose Vy hVy_dist hVy_o hVy_mem using hVy
  refine ⟨fun p ↦ Vy p.2 p.1 ×ˢ Vx p.1 p.2,
    fun p ↦ ⟨(hVy_o p.2 p.1).prod (hVx_o p.1 p.2), ⟨hVy_mem p.2 p.1, hVx_mem p.1 p.2⟩⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨hxV, -⟩ ⟨-, hy'V⟩
  have h1 : dist (f (x, y')) (f (x, y)) < ε / 2 := hVx_dist x y y' hy'V
  have h2 : dist (f (x, y')) (f (x', y')) < ε / 2 := hVy_dist y' x' x hxV
  calc
    dist (f (x, y)) (f (x', y')) ≤ dist (f (x, y')) (f (x, y)) + dist (f (x, y')) (f (x', y')) :=
      dist_triangle_left _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- **Corollary 3.13**: Every separately equicontinuous family `ℱ : Set (X × Y → Z)`
into a metric space is equi-weakly separated. -/
theorem corollary_3_13 {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PseudoMetricSpace Z] {ℱ : Set (X × Y → Z)} (hℱ : IsSeparatelyEquicontinuous ℱ) :
    IsEquiWeaklySeparated ℱ := by
  rw [← isEquiWeaklySeparated_truncateFamily_iff,
    isEquiWeaklySeparated_iff_isWeaklySeparated_orbitFun]
  refine isWeaklySeparated_of_separately_continuous (fun x ↦ ?_) (fun y ↦ ?_)
  · rw [continuous_iff_continuousAt]; intro y₀
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Metric.equicontinuousAt_iff_right.mp (hℱ.1 x y₀) (ε / 2) (half_pos hε)] with
      y hy
    refine ((UniformFun.dist_le (by positivity)).mpr ?_).trans_lt (half_lt_self hε)
    rintro ⟨_, f, hf, rfl⟩
    exact (min_le_left _ _).trans (dist_comm (f (x, y₀)) (f (x, y)) ▸ (hy ⟨f, hf⟩).le)
  · rw [continuous_iff_continuousAt]; intro x₀
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Metric.equicontinuousAt_iff_right.mp (hℱ.2 y x₀) (ε / 2) (half_pos hε)] with
      x hx
    refine ((UniformFun.dist_le (by positivity)).mpr ?_).trans_lt (half_lt_self hε)
    rintro ⟨_, f, hf, rfl⟩
    exact (min_le_left _ _).trans (dist_comm (f (x₀, y)) (f (x, y)) ▸ (hx ⟨f, hf⟩).le)

/-- **Corollary 3.13 (metric domains)**: When `X` and `Y` are metric spaces, every separately
equicontinuous family `ℱ : Set (X × Y → Z)` is equi-Baire 1. -/
theorem corollary_3_13_metric {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {ℱ : Set (X × Y → Z)} (hℱ : IsSeparatelyEquicontinuous ℱ) :
    IsEquiBaireOne ℱ :=
  (isEquiWeaklySeparated_iff_isEquiBaireOne ℱ).mp (corollary_3_13 hℱ)

/-- **Corollary 3.13 (Polish spaces, positive solution to Problem 3.7 of [BKS])**: For Polish
spaces `X` and `Y`, every separately equicontinuous family `ℱ : Set (X × Y → ℝ)` is equi-Baire 1
with respect to compatible metrics on `X` and `Y` inducing their respective topologies. -/
theorem corollary_3_13_polish {X Y : Type*} [tX : TopologicalSpace X] [PolishSpace X]
    [tY : TopologicalSpace Y] [PolishSpace Y] {ℱ : Set (X × Y → ℝ)}
    (hℱ : IsSeparatelyEquicontinuous ℱ) :
    ∃ (mX : MetricSpace X) (mY : MetricSpace Y),
      mX.toUniformSpace.toTopologicalSpace = tX ∧
      mY.toUniformSpace.toTopologicalSpace = tY ∧
      let _ := mX
      let _ := mY
      IsEquiBaireOne ℱ := by
  let _ := upgradeIsCompletelyMetrizable X
  let _ := upgradeIsCompletelyMetrizable Y
  exact ⟨inferInstance, inferInstance, rfl, rfl, corollary_3_13_metric hℱ⟩

/-- Non-degenerate witness for `IsSeparatelyEquicontinuous` and `corollary_3_13_metric`: the
singleton family `{fun p : ℝ × ℝ ↦ (p.1 * p.2) / (p.1 ^ 2 + p.2 ^ 2)}` is separately
equicontinuous and equi-Baire 1 on `ℝ × ℝ`, yet fails to be jointly equicontinuous at `(0, 0)`. -/
theorem separateEquicontinuity_nondegenerate_witness :
    let f : ℝ × ℝ → ℝ := fun p ↦ (p.1 * p.2) / (p.1 ^ 2 + p.2 ^ 2)
    let ℱ : Set (ℝ × ℝ → ℝ) := {f}
    IsSeparatelyEquicontinuous ℱ ∧ IsEquiBaireOne ℱ ∧
      ¬ Equicontinuous (fun g : ℱ ↦ g.1) := by
  intro f ℱ
  have hsep : IsSeparatelyEquicontinuous ℱ := by
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · have hcont : Continuous (fun y : ℝ ↦ f (x, y)) := by
        by_cases hx : x = 0
        · have heq : (fun y : ℝ ↦ f (x, y)) = fun _ ↦ (0 : ℝ) := by
            ext y
            simp [f, hx]
          rw [heq]
          exact continuous_const
        · exact Continuous.div (continuous_const.mul continuous_id)
            ((continuous_const.pow 2).add (continuous_id.pow 2)) (fun y ↦ by positivity)
      intro y₀
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp (hcont.tendsto y₀) ε hε] with y hy ⟨g, hg⟩
      rcases mem_singleton_iff.mp hg with rfl
      rw [dist_comm]
      exact hy
    · have hcont : Continuous (fun x : ℝ ↦ f (x, y)) := by
        by_cases hy : y = 0
        · have heq : (fun x : ℝ ↦ f (x, y)) = fun _ ↦ (0 : ℝ) := by
            ext x
            simp [f, hy]
          rw [heq]
          exact continuous_const
        · exact Continuous.div (continuous_id.mul continuous_const)
            ((continuous_id.pow 2).add (continuous_const.pow 2)) (fun x ↦ by positivity)
      intro x₀
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp (hcont.tendsto x₀) ε hε] with x hx ⟨g, hg⟩
      rcases mem_singleton_iff.mp hg with rfl
      rw [dist_comm]
      exact hx
  refine ⟨hsep, corollary_3_13_metric hsep, fun heq ↦ ?_⟩
  have h0 := Metric.equicontinuousAt_iff_right.mp (heq (0, 0)) (1 / 2) (by norm_num)
  obtain ⟨U, hUball, hUo, h0U⟩ := _root_.eventually_nhds_iff.mp h0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo (0, 0) h0U
  have hp_dist : dist (δ / 2, δ / 2) ((0 : ℝ), (0 : ℝ)) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ), max_self]
    exact half_lt_self hδ
  have hdist := hUball (δ / 2, δ / 2) (hball hp_dist) ⟨f, rfl⟩
  have hf0 : f (0, 0) = 0 := by simp [f]
  have hfp : f (δ / 2, δ / 2) = 1 / 2 := by
    dsimp only [f]
    have hδ0 : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  change dist (f (0, 0)) (f (δ / 2, δ / 2)) < 1 / 2 at hdist
  rw [hf0, hfp, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by norm_num)] at hdist
  linarith

end SeparateEquicontinuity

/-! ### Negative solution to Problem 3.11 -/

section Problem311Counterexample

/-- Indicator function `g : ℝ × ℝ → ℝ` of the diagonal copy `{(x, x) | x ∈ B}` of the canonical
Bernstein set `Descriptive.bernsteinSetReal`. -/
@[expose]
noncomputable def bernsteinDiagIndicator : ℝ × ℝ → ℝ :=
  Set.indicator {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ∈ Descriptive.bernsteinSetReal} 1

lemma bernsteinDiagIndicator_def :
    bernsteinDiagIndicator =
      Set.indicator {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ∈ Descriptive.bernsteinSetReal} 1 :=
  rfl

/-- Constant sequence `(g, g, …)` witnessing the negative answer to Problem 3.11. -/
@[expose]
noncomputable def bernsteinDiagSeq : ℕ → ℝ × ℝ → ℝ :=
  fun _ ↦ bernsteinDiagIndicator

lemma bernsteinDiagSeq_def : bernsteinDiagSeq = fun _ ↦ bernsteinDiagIndicator :=
  rfl

@[simp]
lemma bernsteinDiagSeq_apply (n : ℕ) (p : ℝ × ℝ) :
    bernsteinDiagSeq n p = bernsteinDiagIndicator p := rfl

private lemma isBaireOne_indicator_singleton_real (z : ℝ) :
    Descriptive.IsBaireOne (Set.indicator ({z} : Set ℝ) (1 : ℝ → ℝ)) := by
  intro V _
  by_cases h1 : (1 : ℝ) ∈ V <;> by_cases h0 : (0 : ℝ) ∈ V
  · have hpre : Set.indicator ({z} : Set ℝ) (1 : ℝ → ℝ) ⁻¹' V = Set.univ := by
      ext y; by_cases hy : y = z <;> simp [hy, h1, h0]
    rw [hpre]; exact PaperLib.Descriptive.IsBoldfaceSigma0.univ
  · have hpre : Set.indicator ({z} : Set ℝ) (1 : ℝ → ℝ) ⁻¹' V = {z} := by
      ext y; by_cases hy : y = z <;> simp [hy, h1, h0]
    rw [hpre]
    exact (PaperLib.Descriptive.isBoldfacePi0_one_iff.mpr
      isClosed_singleton).isBoldfaceSigma0_succ
  · have hpre : Set.indicator ({z} : Set ℝ) (1 : ℝ → ℝ) ⁻¹' V = ({z} : Set ℝ)ᶜ := by
      ext y; by_cases hy : y = z <;> simp [hy, h1, h0]
    rw [hpre]; exact isClosed_singleton.isOpen_compl.isBoldfaceSigma0_two
  · have hpre : Set.indicator ({z} : Set ℝ) (1 : ℝ → ℝ) ⁻¹' V = ∅ := by
      ext y; by_cases hy : y = z <;> simp [hy, h1, h0]
    rw [hpre]; exact PaperLib.Descriptive.IsBoldfaceSigma0.empty

@[simp]
lemma bernsteinDiagIndicator_apply (x y : ℝ)
    [Decidable (x = y ∧ x ∈ Descriptive.bernsteinSetReal)] :
    bernsteinDiagIndicator (x, y) =
      if x = y ∧ x ∈ Descriptive.bernsteinSetReal then 1 else 0 := by
  rw [bernsteinDiagIndicator_def, Set.indicator_apply]
  by_cases h : x = y ∧ x ∈ Descriptive.bernsteinSetReal
  · simp only [mem_ofPred_eq, h, Pi.one_apply]
  · simp only [mem_ofPred_eq, h, ↓reduceIte]

/-- Every `x`-section of `bernsteinDiagIndicator` is Baire class 1. -/
theorem isBaireOne_bernsteinDiagIndicator_fst (x : ℝ) :
    Descriptive.IsBaireOne (fun y : ℝ ↦ bernsteinDiagIndicator (x, y)) := by
  classical
  by_cases hx : x ∈ Descriptive.bernsteinSetReal
  · have heq : (fun y : ℝ ↦ bernsteinDiagIndicator (x, y)) =
        Set.indicator ({x} : Set ℝ) (1 : ℝ → ℝ) := by
      ext y; rw [bernsteinDiagIndicator_apply, Set.indicator_apply]
      by_cases hy : y = x
      · simp [hx, hy]
      · simp [hx, hy, Ne.symm hy]
    rw [heq]; exact isBaireOne_indicator_singleton_real x
  · have heq : (fun y : ℝ ↦ bernsteinDiagIndicator (x, y)) = fun _ ↦ 0 := by
      ext y; rw [bernsteinDiagIndicator_apply]; simp [hx]
    rw [heq]; exact Descriptive.isBaireOne_const 0

/-- Every `y`-section of `bernsteinDiagIndicator` is Baire class 1. -/
theorem isBaireOne_bernsteinDiagIndicator_snd (y : ℝ) :
    Descriptive.IsBaireOne (fun x : ℝ ↦ bernsteinDiagIndicator (x, y)) := by
  classical
  by_cases hy : y ∈ Descriptive.bernsteinSetReal
  · have heq : (fun x : ℝ ↦ bernsteinDiagIndicator (x, y)) =
        Set.indicator ({y} : Set ℝ) (1 : ℝ → ℝ) := by
      ext x; rw [bernsteinDiagIndicator_apply, Set.indicator_apply]
      by_cases hx : x = y <;> simp [hy, hx]
    rw [heq]; exact isBaireOne_indicator_singleton_real y
  · have heq : (fun x : ℝ ↦ bernsteinDiagIndicator (x, y)) = fun _ ↦ 0 := by
      ext x; rw [bernsteinDiagIndicator_apply]
      by_cases hx : x = y <;> simp [hx, hy]
    rw [heq]; exact Descriptive.isBaireOne_const 0

private lemma isEquiBaireOne_singleton_of_isBaireOne {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (hX : TopologicalSpace.IsHereditarilyBaireSpace X) {g : X → Y}
    (hg : Descriptive.IsBaireOne g) : IsEquiBaireOne {g} := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hdist⟩ := hasLTZ_of_isBaireOne hX hg ε hε
  refine ⟨δ, hδ_pos, fun x y hxy f hf ↦ ?_⟩
  rw [mem_singleton_iff.mp hf]; exact hdist x y hxy

/-- Every `x`-section family and every `y`-section family of `bernsteinDiagSeq` is equi-Baire 1. -/
theorem isEquiBaireOne_bernsteinDiagSeq_sections :
    (∀ x : ℝ, IsEquiBaireOne {fun y : ℝ ↦ bernsteinDiagSeq n (x, y) | n : ℕ}) ∧
      (∀ y : ℝ, IsEquiBaireOne {fun x : ℝ ↦ bernsteinDiagSeq n (x, y) | n : ℕ}) := by
  have hR : TopologicalSpace.IsHereditarilyBaireSpace ℝ := inferInstance
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · have heq : {fun z : ℝ ↦ bernsteinDiagSeq n (x, z) | n : ℕ} =
        {fun z : ℝ ↦ bernsteinDiagIndicator (x, z)} := by ext g; simp [bernsteinDiagSeq]
    rw [heq]
    exact isEquiBaireOne_singleton_of_isBaireOne hR (isBaireOne_bernsteinDiagIndicator_fst x)
  · have heq : {fun z : ℝ ↦ bernsteinDiagSeq n (z, y) | n : ℕ} =
        {fun z : ℝ ↦ bernsteinDiagIndicator (z, y)} := by ext g; simp [bernsteinDiagSeq]
    rw [heq]
    exact isEquiBaireOne_singleton_of_isBaireOne hR (isBaireOne_bernsteinDiagIndicator_snd y)

private lemma exists_isClosed_not_countable_subset_of_isGδ_not_isMeagre {A : Set ℝ}
    (hGδ : IsGδ A) (hnm : ¬ IsMeagre A) :
    ∃ F : Set ℝ, IsClosed F ∧ ¬ F.Countable ∧ F ⊆ A := by
  have hAnc : ¬ A.Countable := fun hcnt ↦ by
    have hmeag : IsMeagre A := by
      rw [← Set.biUnion_of_singleton A]
      refine isMeagre_biUnion hcnt fun x _ ↦ IsNowhereDense.isMeagre ?_
      rw [IsNowhereDense, isClosed_singleton.closure_eq, interior_singleton]
    exact hnm hmeag
  have _ : PolishSpace A := hGδ.polishSpace
  have hUniv_nc : ¬ (Set.univ : Set A).Countable := fun hcnt ↦
    hAnc (by simpa using hcnt.image (Subtype.val : A → ℝ))
  let _ := upgradeIsCompletelyMetrizable A
  obtain ⟨φ, -, hφ_cont, hφ_inj⟩ :=
    (isClosed_univ : IsClosed (Set.univ : Set A)).exists_nat_bool_injection_of_not_countable
      hUniv_nc
  let g : (ℕ → Bool) → ℝ := fun s ↦ (φ s).1
  have hg_cont : Continuous g := continuous_subtype_val.comp hφ_cont
  have hg_inj : Function.Injective g := Subtype.val_injective.comp hφ_inj
  refine ⟨Set.range g, (isCompact_range hg_cont).isClosed, fun hcnt ↦ ?_, ?_⟩
  · have hucnt : (Set.univ : Set (ℕ → Bool)).Countable :=
      (mapsTo_image g Set.univ).countable_of_injOn hg_inj.injOn
        ((Set.image_univ (f := g)).symm ▸ hcnt)
    have hcard : #(ℕ → Bool) = 𝔠 := by
      rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.mk_nat,
        Cardinal.lift_id, Cardinal.lift_id, Cardinal.two_power_aleph0]
    have _ : Countable (ℕ → Bool) := Set.countable_univ_iff.mp hucnt
    exact not_lt_of_ge (hcard ▸ Cardinal.mk_le_aleph0) Cardinal.aleph0_lt_continuum
  · rintro _ ⟨s, rfl⟩; exact (φ s).2

/-- **Negative solution to Problem 3.11 (single-function form)**: for every nonmeagre $G_\delta$
subset `A ⊆ ℝ`, the
restriction of `bernsteinDiagIndicator` to `A ×ˢ Set.univ` is not Baire class 1. -/
theorem not_isBaireOne_domRestrict_bernsteinDiagIndicator {A : Set ℝ} (hGδ : IsGδ A)
    (hnm : ¬ IsMeagre A) :
    ¬ Descriptive.IsBaireOne ((A ×ˢ Set.univ).domRestrict bernsteinDiagIndicator) := by
  classical
  intro hB1
  obtain ⟨F, hFc, hFnc, hFA⟩ :=
    exists_isClosed_not_countable_subset_of_isGδ_not_isMeagre hGδ hnm
  let ι : F → (A ×ˢ Set.univ : Set (ℝ × ℝ)) := fun x ↦ ⟨(x.1, x.1), ⟨hFA x.2, mem_univ x.1⟩⟩
  have hι_cont : Continuous ι :=
    Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_subtype_val) _
  let g : F → ℝ := ((A ×ˢ Set.univ).domRestrict bernsteinDiagIndicator) ∘ ι
  have hg_b1 : Descriptive.IsBaireOne g := hB1.comp_continuous hι_cont
  have hg_val (x : F) : g x = if x.1 ∈ Descriptive.bernsteinSetReal then 1 else 0 := by
    dsimp only [g, ι, Function.comp_apply, domRestrict_apply]
    rw [bernsteinDiagIndicator_apply]; simp only [true_and]
  have hS1_eq : g ⁻¹' Set.Ioi (1 / 2 : ℝ) =
      (Subtype.val : F → ℝ) ⁻¹' Descriptive.bernsteinSetReal := by
    ext x; simp only [mem_preimage, mem_Ioi, hg_val]
    split_ifs with hx
    · simp only [hx, iff_true]; norm_num
    · simp only [hx, iff_false, not_lt]; norm_num
  have hS2_eq : g ⁻¹' Set.Iio (1 / 2 : ℝ) =
      (Subtype.val : F → ℝ) ⁻¹' Descriptive.bernsteinSetRealᶜ := by
    ext x; simp only [mem_preimage, mem_Iio, mem_compl_iff, hg_val]
    split_ifs with hx
    · simp only [hx, not_true_eq_false, iff_false, not_lt]; norm_num
    · simp only [hx, not_false_eq_true, iff_true]; norm_num
  have hS1_Fσ : PaperLib.Descriptive.IsBoldfaceSigma0 2
      ((Subtype.val : F → ℝ) ⁻¹' Descriptive.bernsteinSetReal) :=
    hS1_eq ▸ hg_b1 (Set.Ioi (1 / 2 : ℝ)) isOpen_Ioi
  have hS2_Fσ : PaperLib.Descriptive.IsBoldfaceSigma0 2
      ((Subtype.val : F → ℝ) ⁻¹' Descriptive.bernsteinSetRealᶜ) :=
    hS2_eq ▸ hg_b1 (Set.Iio (1 / 2 : ℝ)) isOpen_Iio
  obtain ⟨K₁, hK₁c, hK₁eq⟩ :=
    PaperLib.Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp hS1_Fσ
  obtain ⟨K₂, hK₂c, hK₂eq⟩ :=
    PaperLib.Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp hS2_Fσ
  have hC1_cnt (n : ℕ) : ((Subtype.val : F → ℝ) '' K₁ n).Countable := by
    refine Descriptive.countable_of_isClosed_subset_bernsteinSetReal
      (hFc.isClosedEmbedding_subtypeVal.isClosedMap (K₁ n) (hK₁c n)) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hK₁eq ▸ mem_iUnion.mpr ⟨n, hx⟩ :
      x ∈ (Subtype.val : F → ℝ) ⁻¹' Descriptive.bernsteinSetReal)
  have hC2_cnt (n : ℕ) : ((Subtype.val : F → ℝ) '' K₂ n).Countable := by
    refine Descriptive.isBernsteinSet_compl_bernsteinSetReal.countable_of_isClosed_of_subset
      (hFc.isClosedEmbedding_subtypeVal.isClosedMap (K₂ n) (hK₂c n)) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hK₂eq ▸ mem_iUnion.mpr ⟨n, hx⟩ :
      x ∈ (Subtype.val : F → ℝ) ⁻¹' Descriptive.bernsteinSetRealᶜ)
  have hF_cov : F ⊆ (⋃ n : ℕ, (Subtype.val : F → ℝ) '' K₁ n) ∪
      (⋃ n : ℕ, (Subtype.val : F → ℝ) '' K₂ n) := by
    intro x hxF
    by_cases hxB : x ∈ Descriptive.bernsteinSetReal
    · obtain ⟨n, hn⟩ := mem_iUnion.mp ((hK₁eq ▸ hxB : (⟨x, hxF⟩ : F) ∈ ⋃ n : ℕ, K₁ n))
      exact Or.inl (mem_iUnion.mpr ⟨n, ⟨⟨x, hxF⟩, hn, rfl⟩⟩)
    · obtain ⟨n, hn⟩ := mem_iUnion.mp ((hK₂eq ▸ hxB : (⟨x, hxF⟩ : F) ∈ ⋃ n : ℕ, K₂ n))
      exact Or.inr (mem_iUnion.mpr ⟨n, ⟨⟨x, hxF⟩, hn, rfl⟩⟩)
  exact hFnc (((Set.countable_iUnion hC1_cnt).union (Set.countable_iUnion hC2_cnt)).mono hF_cov)

/-- **Negative solution to Problem 3.11 (sequence form)**:
for every nonmeagre $G_\delta$ subset `A ⊆ ℝ`, the restricted sequence
`{(A ×ˢ Set.univ).domRestrict (bernsteinDiagSeq n) | n : ℕ}` is not equi-Baire 1. -/
theorem not_isEquiBaireOne_domRestrict_bernsteinDiagSeq {A : Set ℝ} (hGδ : IsGδ A)
    (hnm : ¬ IsMeagre A) :
    ¬ IsEquiBaireOne {(A ×ˢ Set.univ).domRestrict (bernsteinDiagSeq n) | n : ℕ} := by
  intro hEqui
  have hltz : HasLTZ ((A ×ˢ Set.univ).domRestrict bernsteinDiagIndicator) := fun ε hε ↦ by
    obtain ⟨δ, hδ_pos, hdist⟩ := hEqui ε hε
    exact ⟨δ, hδ_pos, fun x y hxy ↦ hdist x y hxy _ ⟨0, rfl⟩⟩
  exact not_isBaireOne_domRestrict_bernsteinDiagIndicator hGδ hnm hltz.hasGLP.isBaireOne

/-- **Counterexample to Problem 3.11**: `ℝ` is Polish, every `x`-section and every `y`-section of
`bernsteinDiagSeq` is equi-Baire 1, yet there is no nonmeagre (or comeager) $G_\delta$ set
`A ⊆ ℝ` on which `{(A ×ˢ Set.univ).domRestrict (bernsteinDiagSeq n) | n : ℕ}` is equi-Baire 1. -/
theorem problem_3_11_counterexample :
    PolishSpace ℝ ∧
      (∀ x : ℝ, IsEquiBaireOne {fun y : ℝ ↦ bernsteinDiagSeq n (x, y) | n : ℕ}) ∧
      (∀ y : ℝ, IsEquiBaireOne {fun x : ℝ ↦ bernsteinDiagSeq n (x, y) | n : ℕ}) ∧
      ¬ ∃ A : Set ℝ, IsGδ A ∧ ¬ IsMeagre A ∧
        IsEquiBaireOne {(A ×ˢ Set.univ).domRestrict (bernsteinDiagSeq n) | n : ℕ} :=
  ⟨inferInstance,
   isEquiBaireOne_bernsteinDiagSeq_sections.1,
   isEquiBaireOne_bernsteinDiagSeq_sections.2,
   fun ⟨_A, hGδ, hnm, hEqui⟩ ↦ not_isEquiBaireOne_domRestrict_bernsteinDiagSeq hGδ hnm hEqui⟩

/-- Comeager specialization of `not_isEquiBaireOne_domRestrict_bernsteinDiagSeq`: since `ℝ` is a
nonempty Baire space, every comeager subset `A ∈ residual ℝ` is nonmeagre. -/
theorem not_isEquiBaireOne_domRestrict_bernsteinDiagSeq_of_residual {A : Set ℝ}
    (hGδ : IsGδ A) (hres : A ∈ residual ℝ) :
    ¬ IsEquiBaireOne {(A ×ˢ Set.univ).domRestrict (bernsteinDiagSeq n) | n : ℕ} := by
  refine not_isEquiBaireOne_domRestrict_bernsteinDiagSeq hGδ fun hmeag ↦ ?_
  have hboth : (A ∩ Aᶜ) ∈ residual ℝ := inter_mem hres hmeag
  rw [inter_compl_self] at hboth
  exact (dense_of_mem_residual hboth).nonempty.ne_empty rfl

/-- **Counterexample to Problem 3.11 (comeager $G_\delta$ formulation)**: there is no comeager
$G_\delta$ set `A ⊆ ℝ` (`A ∈ residual ℝ`) on which
`{(A ×ˢ Set.univ).domRestrict (bernsteinDiagSeq n) | n : ℕ}` is equi-Baire 1. -/
theorem problem_3_11_counterexample_comeager :
    PolishSpace ℝ ∧
      (∀ x : ℝ, IsEquiBaireOne {fun y : ℝ ↦ bernsteinDiagSeq n (x, y) | n : ℕ}) ∧
      (∀ y : ℝ, IsEquiBaireOne {fun x : ℝ ↦ bernsteinDiagSeq n (x, y) | n : ℕ}) ∧
      ¬ ∃ A : Set ℝ, IsGδ A ∧ A ∈ residual ℝ ∧
        IsEquiBaireOne {(A ×ˢ Set.univ).domRestrict (bernsteinDiagSeq n) | n : ℕ} :=
  ⟨inferInstance,
   isEquiBaireOne_bernsteinDiagSeq_sections.1,
   isEquiBaireOne_bernsteinDiagSeq_sections.2,
   fun ⟨_A, hGδ, hres, hEqui⟩ ↦
     not_isEquiBaireOne_domRestrict_bernsteinDiagSeq_of_residual hGδ hres hEqui⟩

/-- **Remark 3.12**: the orbit map `fSharp : ℝ × ℝ → (ℕ → ℝ)` defined by
`fSharp p n = bernsteinDiagSeq n p` is separately Baire class 1 (`Descriptive.IsBaireOne`),
whereas its restriction `(A ×ˢ Set.univ).domRestrict fSharp` fails to be Baire class 1 for every
nonmeagre $G_\delta$ set `A ⊆ ℝ`. -/
theorem remark_3_12_orbit :
    let fSharp : ℝ × ℝ → (ℕ → ℝ) := fun p n ↦ bernsteinDiagSeq n p
    (∀ x : ℝ, Descriptive.IsBaireOne (fun y : ℝ ↦ fSharp (x, y))) ∧
      (∀ y : ℝ, Descriptive.IsBaireOne (fun x : ℝ ↦ fSharp (x, y))) ∧
      (∀ A : Set ℝ, IsGδ A → ¬ IsMeagre A →
        ¬ Descriptive.IsBaireOne ((A ×ˢ Set.univ).domRestrict fSharp)) := by
  intro fSharp
  let diag : ℝ → (ℕ → ℝ) := fun r _ ↦ r
  have hdiag_cont : Continuous diag := continuous_pi fun _ ↦ continuous_id
  have hdiag_emb : Topology.IsEmbedding diag :=
    Topology.IsEmbedding.of_leftInverse (f := fun s : ℕ → ℝ ↦ s 0) (fun _ ↦ rfl)
      (continuous_apply 0) hdiag_cont
  have hf_eq : fSharp = diag ∘ bernsteinDiagIndicator := rfl
  refine ⟨fun x ↦ hdiag_cont.comp_isBaireOne (isBaireOne_bernsteinDiagIndicator_fst x),
    fun y ↦ hdiag_cont.comp_isBaireOne (isBaireOne_bernsteinDiagIndicator_snd y),
    fun A hGδ hnm hB1 ↦ ?_⟩
  have hcomp : ((A ×ˢ Set.univ).domRestrict fSharp) =
      diag ∘ ((A ×ˢ Set.univ).domRestrict bernsteinDiagIndicator) := by
    ext ⟨x, hx⟩ n
    rfl
  rw [hcomp, hdiag_emb.isBaireOne_comp_iff] at hB1
  exact not_isBaireOne_domRestrict_bernsteinDiagIndicator hGδ hnm hB1

end Problem311Counterexample

/-! ### Borel class $\alpha$, `HasAlphaGLP`, Theorem 3.16, and
Corollary 3.17 -/

section BorelClassAlpha

/-- A map `f : X → Y` between topological spaces is of **Borel class `α`** (`IsBorelClass α f`,
for `1 ≤ α < ω₁`) if `f ⁻¹' U` belongs to Selivanov's additive class `1 + α` for every open
`U ⊆ Y`. -/
@[expose]
def IsBorelClass {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (α : Ordinal.{0}) (f : X → Y) : Prop :=
  ∀ U : Set Y, IsOpen U → Descriptive.IsSelivanovSigma0 (1 + α) (f ⁻¹' U)

lemma isBorelClass_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (α : Ordinal.{0}) (f : X → Y) :
    IsBorelClass α f =
      (∀ U : Set Y, IsOpen U → Descriptive.IsSelivanovSigma0 (1 + α) (f ⁻¹' U)) :=
  rfl

@[simp, grind =]
lemma isBorelClass_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {α : Ordinal.{0}} {f : X → Y} :
    IsBorelClass α f ↔
      ∀ U : Set Y, IsOpen U → Descriptive.IsSelivanovSigma0 (1 + α) (f ⁻¹' U) :=
  Iff.rfl

/-- For metric domains `X`, `IsBorelClass 1 f` coincides with `Descriptive.IsBaireOne f`. -/
theorem isBorelClass_one_iff_isBaireOne {X Y : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] {f : X → Y} :
    IsBorelClass 1 f ↔ Descriptive.IsBaireOne f := by
  have h12 : (1 : Ordinal.{0}) + 1 = ((2 : ℕ) : Ordinal.{0}) := by norm_num
  refine forall₂_congr fun U _ ↦ ?_; rw [h12]
  exact Descriptive.isSelivanovSigma0_natCast_iff_isBoldfaceSigma0 (n := 2) (by omega)

/-- A map `f : X → Y` from a topological space into a metric space has the **$\alpha$-generalized
Lebesgue property** (`HasAlphaGLP α f`) if for every `ε > 0` there is a
$\sigma$-discrete cover `𝒜` of `X` by `IsSelivanovSigma0 (1 + α)` sets with
`Metric.ediam (f '' A) ≤ ENNReal.ofReal ε` for all `A ∈ 𝒜`. -/
@[expose]
def HasAlphaGLP {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (α : Ordinal.{0}) (f : X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ 𝒜 : Set (Set X),
    IsSigmaDiscreteSetFamily 𝒜 ∧ (∀ A ∈ 𝒜, Descriptive.IsSelivanovSigma0 (1 + α) A) ∧
    ⋃₀ 𝒜 = Set.univ ∧ ∀ A ∈ 𝒜, Metric.ediam (f '' A) ≤ ENNReal.ofReal ε

lemma hasAlphaGLP_def {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (α : Ordinal.{0}) (f : X → Y) :
    HasAlphaGLP α f =
      (∀ ε : ℝ, 0 < ε → ∃ 𝒜 : Set (Set X),
        IsSigmaDiscreteSetFamily 𝒜 ∧ (∀ A ∈ 𝒜, Descriptive.IsSelivanovSigma0 (1 + α) A) ∧
        ⋃₀ 𝒜 = Set.univ ∧ ∀ A ∈ 𝒜, Metric.ediam (f '' A) ≤ ENNReal.ofReal ε) :=
  rfl

@[simp, grind =]
lemma hasAlphaGLP_iff {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {α : Ordinal.{0}} {f : X → Y} :
    HasAlphaGLP α f ↔
      ∀ ε : ℝ, 0 < ε → ∃ 𝒜 : Set (Set X),
        IsSigmaDiscreteSetFamily 𝒜 ∧ (∀ A ∈ 𝒜, Descriptive.IsSelivanovSigma0 (1 + α) A) ∧
        ⋃₀ 𝒜 = Set.univ ∧ ∀ A ∈ 𝒜, Metric.ediam (f '' A) ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- For metric domains `X`, `HasAlphaGLP 1 f` coincides with `HasGLP f`. -/
theorem hasAlphaGLP_one_iff_hasGLP {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} :
    HasAlphaGLP 1 f ↔ HasGLP f := by
  have h12 : (1 : Ordinal.{0}) + 1 = ((2 : ℕ) : Ordinal.{0}) := by norm_num
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨𝒜, h𝒜sd, h𝒜σ, h𝒜cov, h𝒜diam⟩ := h ε hε
    obtain ⟨ℬ, rfl, hℬdisc⟩ := isSigmaDiscreteSetFamily_iff.mp h𝒜sd
    have hFσ (A : (⋃ n : ℕ, ℬ n : Set (Set X))) :
        ∃ C : ℕ → Set X, (∀ k : ℕ, IsClosed (C k)) ∧ A.1 = ⋃ k : ℕ, C k := by
      have h2 : Descriptive.IsSelivanovSigma0 ((2 : ℕ) : Ordinal.{0}) A.1 :=
        h12 ▸ h𝒜σ A.1 A.2
      exact PaperLib.Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp
        ((Descriptive.isSelivanovSigma0_natCast_iff_isBoldfaceSigma0 (n := 2) (by omega)).mp h2)
    choose C hCc hCeq using hFσ
    let 𝒟 : ℕ × ℕ → Set (Set X) := fun p ↦
      {S : Set X | ∃ (A : Set X) (hA : A ∈ ℬ p.1), S = C ⟨A, mem_iUnion.mpr ⟨p.1, hA⟩⟩ p.2}
    have h𝒟_disc (p : ℕ × ℕ) : IsDiscreteSetFamily (𝒟 p) := by
      rw [isDiscreteSetFamily_iff]; intro x
      have hdisc := hℬdisc p.1
      rw [isDiscreteSetFamily_iff] at hdisc
      obtain ⟨V, hVo, hxV, hsub⟩ := hdisc x
      refine ⟨V, hVo, hxV, ?_⟩
      rintro _ ⟨⟨A₁, hA₁, rfl⟩, y₁, hy₁V, hy₁C⟩ _ ⟨⟨A₂, hA₂, rfl⟩, y₂, hy₂V, hy₂C⟩
      have hy₁A : y₁ ∈ A₁ := by
        change y₁ ∈ (⟨A₁, mem_iUnion.mpr ⟨p.1, hA₁⟩⟩ : (⋃ m : ℕ, ℬ m : Set (Set X))).1
        rw [hCeq]; exact mem_iUnion.mpr ⟨p.2, hy₁C⟩
      have hy₂A : y₂ ∈ A₂ := by
        change y₂ ∈ (⟨A₂, mem_iUnion.mpr ⟨p.1, hA₂⟩⟩ : (⋃ m : ℕ, ℬ m : Set (Set X))).1
        rw [hCeq]; exact mem_iUnion.mpr ⟨p.2, hy₂C⟩
      have hAeq : A₁ = A₂ := hsub ⟨hA₁, y₁, hy₁V, hy₁A⟩ ⟨hA₂, y₂, hy₂V, hy₂A⟩
      subst hAeq; rfl
    refine ⟨⋃ p : ℕ × ℕ, 𝒟 p,
      IsSigmaDiscreteSetFamily.iUnion fun p ↦ (h𝒟_disc p).isSigmaDiscreteSetFamily, ?_, ?_, ?_⟩
    · rintro _ hS; obtain ⟨p, A, hA, rfl⟩ := mem_iUnion.mp hS; exact hCc _ p.2
    · ext x; simp only [mem_sUnion, mem_iUnion, mem_univ, iff_true]
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp (h𝒜cov ▸ mem_univ x)
      obtain ⟨n, hn⟩ := mem_iUnion.mp hA
      have hxU : x ∈ ⋃ k : ℕ, C ⟨A, hA⟩ k := by
        change x ∈ (⟨A, hA⟩ : (⋃ m : ℕ, ℬ m : Set (Set X))).1 at hxA
        rwa [hCeq ⟨A, hA⟩] at hxA
      obtain ⟨k, hxk⟩ := mem_iUnion.mp hxU
      exact ⟨C ⟨A, hA⟩ k, ⟨(n, k), A, hn, rfl⟩, hxk⟩
    · rintro _ hS; obtain ⟨p, A, hA, rfl⟩ := mem_iUnion.mp hS
      have hsub : C ⟨A, mem_iUnion.mpr ⟨p.1, hA⟩⟩ p.2 ⊆ A := by
        change C ⟨A, mem_iUnion.mpr ⟨p.1, hA⟩⟩ p.2 ⊆
          (⟨A, mem_iUnion.mpr ⟨p.1, hA⟩⟩ : (⋃ m : ℕ, ℬ m : Set (Set X))).1
        rw [hCeq]; exact subset_iUnion _ _
      exact (Metric.ediam_mono (image_mono hsub)).trans (h𝒜diam A (mem_iUnion.mpr ⟨p.1, hA⟩))
  · obtain ⟨𝒜, h𝒜sd, h𝒜c, h𝒜cov, h𝒜diam⟩ := h ε hε
    refine ⟨𝒜, h𝒜sd, fun A hA ↦ ?_, h𝒜cov, h𝒜diam⟩
    rw [h12]; exact (h𝒜c A hA).isSelivanovSigma0_two

/-- A family `ℱ : Set (X → Y)` is **equi-$\alpha$-GLP** (`IsEquiAlphaGLP α ℱ`) if for every `ε > 0`
there is a $\sigma$-discrete cover `𝒜` of `X` by `IsSelivanovSigma0 (1 + α)` sets such that
`Metric.ediam (f '' A) ≤ ENNReal.ofReal ε` for all `A ∈ 𝒜` and all `f ∈ ℱ`. -/
@[expose]
def IsEquiAlphaGLP {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (α : Ordinal.{0}) (ℱ : Set (X → Y)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ 𝒜 : Set (Set X),
    IsSigmaDiscreteSetFamily 𝒜 ∧ (∀ A ∈ 𝒜, Descriptive.IsSelivanovSigma0 (1 + α) A) ∧
    ⋃₀ 𝒜 = Set.univ ∧ ∀ A ∈ 𝒜, ∀ f ∈ ℱ, Metric.ediam (f '' A) ≤ ENNReal.ofReal ε

lemma isEquiAlphaGLP_def {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (α : Ordinal.{0}) (ℱ : Set (X → Y)) :
    IsEquiAlphaGLP α ℱ =
      (∀ ε : ℝ, 0 < ε → ∃ 𝒜 : Set (Set X),
        IsSigmaDiscreteSetFamily 𝒜 ∧ (∀ A ∈ 𝒜, Descriptive.IsSelivanovSigma0 (1 + α) A) ∧
        ⋃₀ 𝒜 = Set.univ ∧ ∀ A ∈ 𝒜, ∀ f ∈ ℱ, Metric.ediam (f '' A) ≤ ENNReal.ofReal ε) :=
  rfl

@[simp, grind =]
lemma isEquiAlphaGLP_iff {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {α : Ordinal.{0}} {ℱ : Set (X → Y)} :
    IsEquiAlphaGLP α ℱ ↔
      ∀ ε : ℝ, 0 < ε → ∃ 𝒜 : Set (Set X),
        IsSigmaDiscreteSetFamily 𝒜 ∧ (∀ A ∈ 𝒜, Descriptive.IsSelivanovSigma0 (1 + α) A) ∧
        ⋃₀ 𝒜 = Set.univ ∧ ∀ A ∈ 𝒜, ∀ f ∈ ℱ, Metric.ediam (f '' A) ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- On a metric space `M`, every `Descriptive.IsSelivanovSigma0 γ S` (`2 ≤ γ`) is a countable
union of ambiguous `Descriptive.IsSelivanovDelta0 γ` sets. -/
theorem exists_isSelivanovDelta0_iUnion_of_isSelivanovSigma0 {M : Type*}
    [PseudoMetricSpace M] {γ : Ordinal.{0}} (hγ : 2 ≤ γ)
    {S : Set M} (hS : Descriptive.IsSelivanovSigma0 γ S) :
    ∃ P : ℕ → Set M, (∀ n : ℕ, Descriptive.IsSelivanovDelta0 γ (P n)) ∧ S = ⋃ n : ℕ, P n := by
  obtain ⟨β, P, hβ, hP, rfl⟩ :=
    (Descriptive.isSelivanovSigma0_iff_exists_isSelivanovPi0_iUnion hγ).mp hS
  exact ⟨P, fun n ↦ (hP n).isSelivanovDelta0_of_lt (hβ n).2, rfl⟩

/-- **Remark 3.15** (isolated and limit ordinal characterizations in `HasAlphaGLP`):
for any isolated ordinal `α = β + 1`, every `IsSelivanovSigma0 (1 + (β + 1))` set is
a countable union of `IsSelivanovPi0 (1 + β)` sets; and for any `1 ≤ α`, every
`IsSelivanovSigma0 (1 + α)` set in a metric space is a countable union of ambiguous
`IsSelivanovDelta0 (1 + α)` sets. -/
theorem remark_3_15_succ {M : Type*} [PseudoMetricSpace M] {β : Ordinal.{0}}
    {S : Set M} (hS : Descriptive.IsSelivanovSigma0 (1 + (β + 1)) S) :
    ∃ P : ℕ → Set M, (∀ n : ℕ, Descriptive.IsSelivanovPi0 (1 + β) (P n)) ∧
      S = ⋃ n : ℕ, P n := by
  have h2 : (2 : Ordinal.{0}) ≤ 1 + (β + 1) := by
    rw [← add_assoc]
    exact (one_add_one_eq_two : (1 : Ordinal.{0}) + 1 = 2) ▸
      add_le_add_left (le_self_add : (1 : Ordinal.{0}) ≤ 1 + β) 1
  obtain ⟨η, P, hη, hP, rfl⟩ :=
    (Descriptive.isSelivanovSigma0_iff_exists_isSelivanovPi0_iUnion h2).mp hS
  have heq : (1 : Ordinal.{0}) + (β + 1) = (1 + β) + 1 := (add_assoc 1 β 1).symm
  refine ⟨P, fun n ↦ (hP n).mono (Order.lt_add_one_iff.mp (heq ▸ (hη n).2)), rfl⟩

private lemma exists_sigmaDiscrete_refine_of_iUnion {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {P Q : Set X → Prop} {f : X → Y} {ε : ℝ}
    (hsplit : ∀ S : Set X, P S → ∃ C : ℕ → Set X, (∀ k : ℕ, Q (C k)) ∧ S = ⋃ k : ℕ, C k)
    {𝒜 : Set (Set X)} (h𝒜sd : IsSigmaDiscreteSetFamily 𝒜) (h𝒜P : ∀ A ∈ 𝒜, P A)
    (h𝒜cov : ⋃₀ 𝒜 = Set.univ) (h𝒜diam : ∀ A ∈ 𝒜, Metric.ediam (f '' A) ≤ ENNReal.ofReal ε) :
    ∃ 𝒜' : Set (Set X), IsSigmaDiscreteSetFamily 𝒜' ∧ (∀ A ∈ 𝒜', Q A) ∧
      ⋃₀ 𝒜' = Set.univ ∧ ∀ A ∈ 𝒜', Metric.ediam (f '' A) ≤ ENNReal.ofReal ε := by
  obtain ⟨ℬ, rfl, hℬdisc⟩ := isSigmaDiscreteSetFamily_iff.mp h𝒜sd
  have hC (A : (⋃ n : ℕ, ℬ n : Set (Set X))) :
      ∃ C : ℕ → Set X, (∀ k : ℕ, Q (C k)) ∧ A.1 = ⋃ k : ℕ, C k :=
    hsplit A.1 (h𝒜P A.1 A.2)
  choose C hCQ hCeq using hC
  let 𝒟 : ℕ × ℕ → Set (Set X) := fun p ↦
    {S : Set X | ∃ (A : Set X) (hA : A ∈ ℬ p.1), S = C ⟨A, mem_iUnion.mpr ⟨p.1, hA⟩⟩ p.2}
  have h𝒟_disc (p : ℕ × ℕ) : IsDiscreteSetFamily (𝒟 p) := by
    rw [isDiscreteSetFamily_iff]; intro x
    have hdisc := hℬdisc p.1
    rw [isDiscreteSetFamily_iff] at hdisc
    obtain ⟨V, hVo, hxV, hsub⟩ := hdisc x
    refine ⟨V, hVo, hxV, ?_⟩
    rintro _ ⟨⟨A₁, hA₁, rfl⟩, y₁, hy₁V, hy₁C⟩ _ ⟨⟨A₂, hA₂, rfl⟩, y₂, hy₂V, hy₂C⟩
    have hy₁A : y₁ ∈ A₁ := by
      change y₁ ∈ (⟨A₁, mem_iUnion.mpr ⟨p.1, hA₁⟩⟩ : (⋃ m : ℕ, ℬ m : Set (Set X))).1
      rw [hCeq]; exact mem_iUnion.mpr ⟨p.2, hy₁C⟩
    have hy₂A : y₂ ∈ A₂ := by
      change y₂ ∈ (⟨A₂, mem_iUnion.mpr ⟨p.1, hA₂⟩⟩ : (⋃ m : ℕ, ℬ m : Set (Set X))).1
      rw [hCeq]; exact mem_iUnion.mpr ⟨p.2, hy₂C⟩
    have hAeq : A₁ = A₂ := hsub ⟨hA₁, y₁, hy₁V, hy₁A⟩ ⟨hA₂, y₂, hy₂V, hy₂A⟩
    subst hAeq; rfl
  refine ⟨⋃ p : ℕ × ℕ, 𝒟 p,
    IsSigmaDiscreteSetFamily.iUnion fun p ↦ (h𝒟_disc p).isSigmaDiscreteSetFamily, ?_, ?_, ?_⟩
  · rintro _ hS; obtain ⟨p, A, hA, rfl⟩ := mem_iUnion.mp hS; exact hCQ _ p.2
  · ext x; simp only [mem_sUnion, mem_iUnion, mem_univ, iff_true]
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp (h𝒜cov ▸ mem_univ x)
    obtain ⟨n, hn⟩ := mem_iUnion.mp hA
    have hxU : x ∈ ⋃ k : ℕ, C ⟨A, hA⟩ k := by
      change x ∈ (⟨A, hA⟩ : (⋃ m : ℕ, ℬ m : Set (Set X))).1 at hxA
      rwa [hCeq ⟨A, hA⟩] at hxA
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hxU
    exact ⟨C ⟨A, hA⟩ k, ⟨(n, k), A, hn, rfl⟩, hxk⟩
  · rintro _ hS; obtain ⟨p, A, hA, rfl⟩ := mem_iUnion.mp hS
    have hsub : C ⟨A, mem_iUnion.mpr ⟨p.1, hA⟩⟩ p.2 ⊆ A := by
      change C ⟨A, mem_iUnion.mpr ⟨p.1, hA⟩⟩ p.2 ⊆
        (⟨A, mem_iUnion.mpr ⟨p.1, hA⟩⟩ : (⋃ m : ℕ, ℬ m : Set (Set X))).1
      rw [hCeq]; exact subset_iUnion _ _
    exact (Metric.ediam_mono (image_mono hsub)).trans (h𝒜diam A (mem_iUnion.mpr ⟨p.1, hA⟩))

/-- **Remark 3.15 (isolated-ordinal characterization)**: on a metric space `X`, for any ordinal
`β`, `HasAlphaGLP (β + 1) f` is equivalent to requiring the cover sets to belong to the
multiplicative class `IsSelivanovPi0 (1 + β)`. -/
theorem hasAlphaGLP_succ_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (β : Ordinal.{0}) {f : X → Y} :
    HasAlphaGLP (β + 1) f ↔
      ∀ ε : ℝ, 0 < ε → ∃ 𝒜 : Set (Set X),
        IsSigmaDiscreteSetFamily 𝒜 ∧
        (∀ A ∈ 𝒜, Descriptive.IsSelivanovPi0 (1 + β) A) ∧
        ⋃₀ 𝒜 = Set.univ ∧ ∀ A ∈ 𝒜, Metric.ediam (f '' A) ≤ ENNReal.ofReal ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨𝒜, h𝒜sd, h𝒜σ, h𝒜cov, h𝒜diam⟩ := h ε hε
    exact exists_sigmaDiscrete_refine_of_iUnion (fun _ hS ↦ remark_3_15_succ hS)
      h𝒜sd h𝒜σ h𝒜cov h𝒜diam
  · obtain ⟨𝒜, h𝒜sd, h𝒜π, h𝒜cov, h𝒜diam⟩ := h ε hε
    have hlt : (1 : Ordinal.{0}) + β < 1 + (β + 1) :=
      (add_assoc (1 : Ordinal.{0}) β 1).symm ▸ Order.lt_add_one_iff.mpr le_rfl
    exact ⟨𝒜, h𝒜sd, fun A hA ↦ (h𝒜π A hA).isSelivanovSigma0_of_lt hlt, h𝒜cov, h𝒜diam⟩

/-- **Remark 3.15 (ambiguous-set characterization)**: on a metric space `X`, for any `1 ≤ α`,
`HasAlphaGLP α f` is equivalent to substituting `IsSelivanovDelta0 (1 + α)` (ambiguous sets of
class `α`) for `IsSelivanovSigma0 (1 + α)` (additive sets of class `α`). -/
theorem hasAlphaGLP_iff_isSelivanovDelta0 {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {α : Ordinal.{0}} (hα1 : 1 ≤ α) {f : X → Y} :
    HasAlphaGLP α f ↔
      ∀ ε : ℝ, 0 < ε → ∃ 𝒜 : Set (Set X),
        IsSigmaDiscreteSetFamily 𝒜 ∧
        (∀ A ∈ 𝒜, Descriptive.IsSelivanovDelta0 (1 + α) A) ∧
        ⋃₀ 𝒜 = Set.univ ∧ ∀ A ∈ 𝒜, Metric.ediam (f '' A) ≤ ENNReal.ofReal ε := by
  have h2 : (2 : Ordinal.{0}) ≤ 1 + α :=
    (one_add_one_eq_two : (1 : Ordinal.{0}) + 1 = 2) ▸ add_le_add_right hα1 1
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨𝒜, h𝒜sd, h𝒜σ, h𝒜cov, h𝒜diam⟩ := h ε hε
    exact exists_sigmaDiscrete_refine_of_iUnion
      (fun _ hS ↦ exists_isSelivanovDelta0_iUnion_of_isSelivanovSigma0 h2 hS)
      h𝒜sd h𝒜σ h𝒜cov h𝒜diam
  · obtain ⟨𝒜, h𝒜sd, h𝒜δ, h𝒜cov, h𝒜diam⟩ := h ε hε
    exact ⟨𝒜, h𝒜sd, fun A hA ↦ (h𝒜δ A hA).1, h𝒜cov, h𝒜diam⟩

private lemma exists_isDiscreteFamily_isOpen_enlargement {M : Type*} [PseudoMetricSpace M]
    {ℱ : Set (Set M)} (hℱ : IsDiscreteSetFamily ℱ) :
    ∃ D : ℕ → ℱ → Set M,
      (∀ n (B : ℱ), IsOpen (D n B)) ∧
      (∀ n, IsDiscreteFamily (D n)) ∧
      (∀ B : ℱ, B.1 ⊆ ⋃ n : ℕ, D n B) := by
  rw [isDiscreteSetFamily_iff] at hℱ
  choose V hVo hxV hVsub using hℱ
  have hcov : ⋃₀ (Set.range V) = Set.univ :=
    eq_univ_of_forall fun x ↦ mem_sUnion.mpr ⟨V x, ⟨x, rfl⟩, hxV x⟩
  obtain ⟨𝒱, h𝒱sd, h𝒱o, h𝒱ref, h𝒱cov⟩ :=
    exists_isSigmaDiscreteSetFamily_isOpen_refinement (by rintro _ ⟨x, rfl⟩; exact hVo x) hcov
  obtain ⟨𝒲, rfl, h𝒲disc⟩ := isSigmaDiscreteSetFamily_iff.mp h𝒱sd
  let D : ℕ → ℱ → Set M := fun n B ↦ ⋃₀ {W ∈ 𝒲 n | (W ∩ B.1).Nonempty}
  refine ⟨D, fun n B ↦ isOpen_sUnion fun W hW ↦ h𝒱o W (mem_iUnion.mpr ⟨n, hW.1⟩), fun n x₀ ↦ ?_,
    fun B y hyB ↦ ?_⟩
  · have hdisc := h𝒲disc n
    rw [isDiscreteSetFamily_iff] at hdisc
    obtain ⟨U, hUo, hx₀U, hUsub⟩ := hdisc x₀
    refine ⟨U, hUo, hx₀U, fun B₁ ⟨y₁, hy₁U, W₁, ⟨hW₁𝒲, z₁, hz₁W, hz₁B⟩, hy₁W⟩
        B₂ ⟨y₂, hy₂U, W₂, ⟨hW₂𝒲, z₂, hz₂W, hz₂B⟩, hy₂W⟩ ↦ ?_⟩
    have hWeq : W₁ = W₂ := hUsub ⟨hW₁𝒲, y₁, hy₁U, hy₁W⟩ ⟨hW₂𝒲, y₂, hy₂U, hy₂W⟩
    subst hWeq
    obtain ⟨_, ⟨x, rfl⟩, hWV⟩ := h𝒱ref W₁ (mem_iUnion.mpr ⟨n, hW₁𝒲⟩)
    exact Subtype.ext (hVsub x ⟨B₁.2, z₁, hWV hz₁W, hz₁B⟩ ⟨B₂.2, z₂, hWV hz₂W, hz₂B⟩)
  · obtain ⟨W, hW, hyW⟩ := mem_sUnion.mp (h𝒱cov ▸ mem_univ y)
    obtain ⟨n, hWn⟩ := mem_iUnion.mp hW
    exact mem_iUnion.mpr ⟨n, W, ⟨hWn, y, hyW, hyB⟩, hyW⟩

/-- **Hansell's discrete union theorem for transfinite Borel classes**: on a metric space `M`, for
any ordinal `2 ≤ γ < Ordinal.omega 1`, the union of a discrete family of
`Descriptive.IsSelivanovSigma0 γ` sets belongs to `Descriptive.IsSelivanovSigma0 γ`. -/
theorem isSelivanovSigma0_sUnion_of_isDiscreteSetFamily {M : Type*}
    [PseudoMetricSpace M] {γ : Ordinal.{0}}
    (hγ2 : 2 ≤ γ) (hγω : γ < Ordinal.omega 1)
    {ℱ : Set (Set M)} (hℱ : IsDiscreteSetFamily ℱ)
    (hF : ∀ B ∈ ℱ, Descriptive.IsSelivanovSigma0 γ B) :
    Descriptive.IsSelivanovSigma0 γ (⋃₀ ℱ) := by
  classical
  induction γ using WellFoundedLT.induction generalizing ℱ with
  | ind γ ih =>
    rcases eq_or_lt_of_le hγ2 with rfl | hγgt
    · have h2 : ((2 : ℕ) : Ordinal.{0}) = 2 := by norm_num
      rw [← h2] at hF ⊢
      exact (Descriptive.isSelivanovSigma0_natCast_iff_isBoldfaceSigma0 (n := 2) (by omega)).mpr
        (hℱ.isBoldfaceSigma0_two_sUnion fun B hB ↦
          (Descriptive.isSelivanovSigma0_natCast_iff_isBoldfaceSigma0 (n := 2) (by omega)).mp
            (hF B hB))
    · obtain ⟨D, hDo, hDdisc, hDcov⟩ := exists_isDiscreteFamily_isOpen_enlargement hℱ
      have hunion_eq : ⋃₀ ℱ = ⋃ n : ℕ, ⋃ B : ℱ, (B.1 ∩ D n B) := by
        ext x; simp only [mem_sUnion, mem_iUnion, mem_inter_iff, Subtype.exists]
        refine ⟨fun ⟨B, hB, hxB⟩ ↦ ?_, fun ⟨_, B, hB, hxB, _⟩ ↦ ⟨B, hB, hxB⟩⟩
        obtain ⟨n, hxn⟩ := mem_iUnion.mp (hDcov ⟨B, hB⟩ hxB)
        exact ⟨n, B, hB, hxB, hxn⟩
      rw [hunion_eq]
      refine Descriptive.IsSelivanovSigma0.iUnion_nat fun n ↦ ?_
      have h1γ : (1 : Ordinal.{0}) ≤ γ := le_trans (by norm_num) hγ2
      let E : ℱ → Set M := fun B ↦ B.1 ∩ D n B
      have hEσ (B : ℱ) : Descriptive.IsSelivanovSigma0 γ (E B) :=
        (hF B.1 B.2).inter ((hDo n B).isSelivanovSigma0_one.mono h1γ)
      by_cases hsucc : ∃ δ : Ordinal.{0}, γ = δ + 1
      · obtain ⟨δ, rfl⟩ := hsucc
        have hδ2 : 2 ≤ δ := Order.lt_add_one_iff.mp hγgt
        have hδω : δ < Ordinal.omega 1 := lt_of_le_of_lt le_self_add hγω
        have h1δ : (1 : Ordinal.{0}) ≤ δ := le_trans (by norm_num) hδ2
        have hEpiece (B : ℱ) : ∃ P : ℕ → Set M,
            (∀ k : ℕ, Descriptive.IsSelivanovPi0 δ (P k)) ∧ E B = ⋃ k : ℕ, P k := by
          obtain ⟨β, P, hβ, hP, hEeq⟩ :=
            (Descriptive.isSelivanovSigma0_iff_exists_isSelivanovPi0_iUnion hγ2).mp (hEσ B)
          exact ⟨P, fun k ↦ (hP k).mono (Order.lt_add_one_iff.mp (hβ k).2), hEeq⟩
        choose P hP hPeq using hEpiece
        have hrew : (⋃ B : ℱ, E B) = ⋃ k : ℕ, ⋃ B : ℱ, P B k := by
          ext x; simp only [mem_iUnion]
          refine ⟨fun ⟨B, hx⟩ ↦ ?_, fun ⟨k, B, hx⟩ ↦ ⟨B, hPeq B ▸ mem_iUnion.mpr ⟨k, hx⟩⟩⟩
          obtain ⟨k, hxk⟩ := mem_iUnion.mp (hPeq B ▸ hx)
          exact ⟨k, B, hxk⟩
        rw [hrew]
        refine Descriptive.IsSelivanovSigma0.iUnion_nat fun k ↦
          Descriptive.IsSelivanovPi0.isSelivanovSigma0_of_lt ?_ (Order.lt_add_one_iff.mpr le_rfl)
        rw [Descriptive.isSelivanovPi0_iff]
        have hcompl_eq : (⋃ B : ℱ, P B k)ᶜ =
            (⋃ B : ℱ, D n B)ᶜ ∪ ⋃ B : ℱ, (D n B \ P B k) := by
          ext x; simp only [mem_compl_iff, mem_iUnion, mem_union, Set.mem_sdiff, not_exists]
          refine ⟨fun hnot ↦ ?_, fun h B hxP ↦ ?_⟩
          · by_cases hxD : ∃ B : ℱ, x ∈ D n B
            · obtain ⟨B, hxB⟩ := hxD; exact Or.inr ⟨B, hxB, hnot B⟩
            · exact Or.inl fun B hxB ↦ hxD ⟨B, hxB⟩
          · rcases h with hnoD | ⟨B', hxB', hnotP⟩
            · exact hnoD B (hPeq B ▸ mem_iUnion.mpr ⟨k, hxP⟩ : x ∈ E B).2
            · by_cases hBB' : B = B'
              · subst hBB'; exact hnotP hxP
              · exact Set.disjoint_left.mp ((hDdisc n).pairwise_disjoint hBB')
                  (hPeq B ▸ mem_iUnion.mpr ⟨k, hxP⟩ : x ∈ E B).2 hxB'
        rw [hcompl_eq]
        have hOpen : IsOpen (⋃ B : ℱ, D n B) := isOpen_iUnion fun B : ℱ ↦ hDo n B
        refine Descriptive.IsSelivanovSigma0.union ?_ ?_
        · exact Descriptive.IsSelivanovPi0.isSelivanovSigma0_of_lt (α := δ)
            hOpen.isClosed_compl.isSelivanovPi0_one (lt_of_lt_of_le (by norm_num) hδ2)
        · let 𝒢 : Set (Set M) := Set.range (fun B : ℱ ↦ D n B \ P B k)
          have h𝒢_disc : IsDiscreteSetFamily 𝒢 := by
            rw [isDiscreteSetFamily_iff]; intro x
            obtain ⟨V, hVo, hxV, hsub⟩ := hDdisc n x
            refine ⟨V, hVo, hxV, ?_⟩
            rintro _ ⟨⟨B₁, rfl⟩, y₁, hy₁V, hy₁D, -⟩ _ ⟨⟨B₂, rfl⟩, y₂, hy₂V, hy₂D, -⟩
            rw [hsub ⟨y₁, hy₁V, hy₁D⟩ ⟨y₂, hy₂V, hy₂D⟩]
          rw [← sUnion_range]
          refine ih δ (Order.lt_add_one_iff.mpr le_rfl) hδ2 hδω h𝒢_disc ?_
          rintro _ ⟨B, rfl⟩; dsimp only; rw [Set.sdiff_eq]
          exact ((hDo n B).isSelivanovSigma0_one.mono h1δ).inter
            (Descriptive.isSelivanovPi0_iff.mp (hP B k))
      · have hEpiece (B : ℱ) : ∃ (η : ℕ → Ordinal.{0}) (P : ℕ → Set M),
            (∀ k : ℕ, 2 ≤ η k ∧ η k < γ) ∧
            (∀ k : ℕ, Descriptive.IsSelivanovSigma0 (η k) (P k)) ∧ E B = ⋃ k : ℕ, P k := by
          obtain ⟨β, P, hβ, hP, hEeq⟩ :=
            (Descriptive.isSelivanovSigma0_iff_exists_isSelivanovPi0_iUnion hγ2).mp (hEσ B)
          refine ⟨fun k ↦ max 2 (β k + 1), P, fun k ↦ ⟨le_max_left 2 _, max_lt hγgt ?_⟩,
            fun k ↦ ((hP k).isSelivanovSigma0_of_lt (Order.lt_add_one_iff.mpr le_rfl)).mono
              (le_max_right _ _), hEeq⟩
          rcases lt_or_eq_of_le (Order.add_one_le_iff.mpr (hβ k).2) with hlt | heq
          · exact hlt
          · exact False.elim (hsucc ⟨β k, heq.symm⟩)
        choose η P hη hP hPeq using hEpiece
        let I := {ζ : Ordinal.{0} // 2 ≤ ζ ∧ ζ < γ}
        have hI_set : ({ζ : Ordinal.{0} | 2 ≤ ζ ∧ ζ < γ}).Countable :=
          (Cardinal.countable_Iio_of_lt_omega_one hγω).mono fun _ h ↦ h.2
        have hI_cnt : Countable I := hI_set.to_subtype
        let 𝒢 : I → ℕ → Set (Set M) := fun ζ k ↦
          {S : Set M | ∃ (B : ℱ), η B k = ζ.1 ∧ S = P B k}
        have h𝒢_disc (ζ : I) (k : ℕ) : IsDiscreteSetFamily (𝒢 ζ k) := by
          rw [isDiscreteSetFamily_iff]; intro x
          obtain ⟨V, hVo, hxV, hsub⟩ := hDdisc n x
          refine ⟨V, hVo, hxV, ?_⟩
          rintro _ ⟨⟨B₁, _, rfl⟩, y₁, hy₁V, hy₁P⟩ _ ⟨⟨B₂, _, rfl⟩, y₂, hy₂V, hy₂P⟩
          have hy₁D : y₁ ∈ D n B₁ := (hPeq B₁ ▸ mem_iUnion.mpr ⟨k, hy₁P⟩ : y₁ ∈ E B₁).2
          have hy₂D : y₂ ∈ D n B₂ := (hPeq B₂ ▸ mem_iUnion.mpr ⟨k, hy₂P⟩ : y₂ ∈ E B₂).2
          rw [hsub ⟨y₁, hy₁V, hy₁D⟩ ⟨y₂, hy₂V, hy₂D⟩]
        have hrew : (⋃ B : ℱ, E B) = ⋃ p : I × ℕ, ⋃₀ 𝒢 p.1 p.2 := by
          ext x; simp only [mem_iUnion, mem_sUnion]
          refine ⟨fun ⟨B, hx⟩ ↦ ?_, fun ⟨⟨ζ, k⟩, _, ⟨B, _, rfl⟩, hx⟩ ↦
            ⟨B, hPeq B ▸ mem_iUnion.mpr ⟨k, hx⟩⟩⟩
          obtain ⟨k, hxk⟩ := mem_iUnion.mp (hPeq B ▸ hx)
          exact ⟨(⟨η B k, hη B k⟩, k), P B k, ⟨B, rfl, rfl⟩, hxk⟩
        rw [hrew]
        refine Descriptive.IsSelivanovSigma0.iUnion h1γ fun ⟨ζ, k⟩ ↦ ?_
        refine (ih ζ.1 ζ.2.2 ζ.2.1 (ζ.2.2.trans hγω) (h𝒢_disc ζ k) ?_).mono ζ.2.2.le
        rintro _ ⟨B, hηeq, rfl⟩; exact hηeq ▸ hP B k

/-- **Hansell's ambiguous discrete union theorem**: on a metric space `M`, for any ordinal
`2 ≤ γ < Ordinal.omega 1`, the union of a discrete family of `Descriptive.IsSelivanovDelta0 γ`
sets belongs to `Descriptive.IsSelivanovDelta0 γ`. -/
theorem isSelivanovDelta0_sUnion_of_isDiscreteSetFamily {M : Type*}
    [PseudoMetricSpace M] {γ : Ordinal.{0}}
    (hγ2 : 2 ≤ γ) (hγω : γ < Ordinal.omega 1)
    {ℱ : Set (Set M)} (hℱ : IsDiscreteSetFamily ℱ)
    (hF : ∀ B ∈ ℱ, Descriptive.IsSelivanovDelta0 γ B) :
    Descriptive.IsSelivanovDelta0 γ (⋃₀ ℱ) := by
  classical
  refine ⟨isSelivanovSigma0_sUnion_of_isDiscreteSetFamily hγ2 hγω hℱ fun B hB ↦ (hF B hB).1, ?_⟩
  rw [Descriptive.isSelivanovPi0_iff]
  have h1γ : (1 : Ordinal.{0}) ≤ γ := le_trans (by norm_num) hγ2
  have hℱ' := hℱ
  rw [isDiscreteSetFamily_iff] at hℱ'
  choose V hVo hxV hVsub using hℱ'
  have hcov : ⋃₀ (Set.range V) = Set.univ :=
    eq_univ_of_forall fun x ↦ mem_sUnion.mpr ⟨V x, ⟨x, rfl⟩, hxV x⟩
  obtain ⟨𝒱, h𝒱sd, h𝒱o, h𝒱ref, h𝒱cov⟩ :=
    exists_isSigmaDiscreteSetFamily_isOpen_refinement (by rintro _ ⟨x, rfl⟩; exact hVo x) hcov
  obtain ⟨𝒲, rfl, h𝒲disc⟩ := isSigmaDiscreteSetFamily_iff.mp h𝒱sd
  have hcompl_eq : (⋃₀ ℱ)ᶜ = ⋃ n : ℕ, ⋃₀ (Set.range (fun W : 𝒲 n ↦ W.1 \ ⋃₀ ℱ)) := by
    ext x; simp only [mem_compl_iff, mem_iUnion, mem_sUnion, Set.mem_range]
    refine ⟨fun hx ↦ ?_, fun ⟨n, _, ⟨W, rfl⟩, _, hx⟩ ↦ hx⟩
    obtain ⟨W, hW, hxW⟩ := mem_sUnion.mp (h𝒱cov ▸ mem_univ x)
    obtain ⟨n, hWn⟩ := mem_iUnion.mp hW
    exact ⟨n, W \ ⋃₀ ℱ, ⟨⟨W, hWn⟩, rfl⟩, hxW, hx⟩
  rw [hcompl_eq]
  refine Descriptive.IsSelivanovSigma0.iUnion_nat fun n ↦ ?_
  let 𝒢 : Set (Set M) := Set.range (fun W : 𝒲 n ↦ W.1 \ ⋃₀ ℱ)
  have h𝒢_disc : IsDiscreteSetFamily 𝒢 := by
    rw [isDiscreteSetFamily_iff]; intro x
    have hdisc := h𝒲disc n
    rw [isDiscreteSetFamily_iff] at hdisc
    obtain ⟨U, hUo, hxU, hUsub⟩ := hdisc x
    refine ⟨U, hUo, hxU, ?_⟩
    rintro _ ⟨⟨W₁, rfl⟩, y₁, hy₁U, hy₁W, -⟩ _ ⟨⟨W₂, rfl⟩, y₂, hy₂U, hy₂W, -⟩
    have hWeq : W₁ = W₂ := Subtype.ext (hUsub ⟨W₁.2, y₁, hy₁U, hy₁W⟩ ⟨W₂.2, y₂, hy₂U, hy₂W⟩)
    subst hWeq; rfl
  refine isSelivanovSigma0_sUnion_of_isDiscreteSetFamily hγ2 hγω h𝒢_disc ?_
  rintro _ ⟨W, rfl⟩; dsimp only
  have hWo : IsOpen W.1 := h𝒱o W.1 (mem_iUnion.mpr ⟨n, W.2⟩)
  by_cases hex : ∃ B ∈ ℱ, (W.1 ∩ B).Nonempty
  · obtain ⟨B, hB, z, hzW, hzB⟩ := hex
    have hdiff_eq : W.1 \ ⋃₀ ℱ = W.1 \ B := by
      ext y; simp only [Set.mem_sdiff, mem_sUnion]; constructor
      · rintro ⟨hyW, hyF⟩; exact ⟨hyW, fun hyB ↦ hyF ⟨B, hB, hyB⟩⟩
      · rintro ⟨hyW, hyB⟩; refine ⟨hyW, fun ⟨B', hB', hyB'⟩ ↦ ?_⟩
        obtain ⟨_, ⟨x, rfl⟩, hWV⟩ := h𝒱ref W.1 (mem_iUnion.mpr ⟨n, W.2⟩)
        have hBeq : B = B' := hVsub x ⟨hB, z, hWV hzW, hzB⟩ ⟨hB', y, hWV hyW, hyB'⟩
        exact hyB (hBeq ▸ hyB')
    rw [hdiff_eq, Set.sdiff_eq]
    exact (hWo.isSelivanovSigma0_one.mono h1γ).inter (Descriptive.isSelivanovPi0_iff.mp (hF B hB).2)
  · have hdiff_eq : W.1 \ ⋃₀ ℱ = W.1 := by
      ext y; simp only [Set.mem_sdiff, mem_sUnion, and_iff_left_iff_imp]
      rintro hyW ⟨B, hB, hyB⟩; exact hex ⟨B, hB, y, hyW, hyB⟩
    rw [hdiff_eq]
    exact hWo.isSelivanovSigma0_one.mono h1γ

/-- Uniform-limit closure of `IsBorelClass α` for maps into any metric space `Z`. -/
theorem isBorelClass_of_tendstoUniformly {X Z : Type*} [TopologicalSpace X]
    [MetricSpace Z] {α : Ordinal.{0}}
    {g : ℕ → X → Z} {f : X → Z}
    (hg : ∀ n : ℕ, IsBorelClass α (g n))
    (hlim : TendstoUniformly g f Filter.atTop) :
    IsBorelClass α f := by
  intro U hU
  rcases eq_empty_or_nonempty Uᶜ with hUc | hUc
  · rw [compl_empty_iff.mp hUc, preimage_univ]
    exact Descriptive.IsSelivanovSigma0.univ le_self_add
  · let r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hr_pos (k : ℕ) : 0 < r k := by dsimp [r]; positivity
    have hN : ∀ k : ℕ, ∃ N : ℕ, ∀ x : X, dist (f x) (g N x) < r k / 2 := fun k ↦ by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformly_iff.mp hlim (r k / 2) (half_pos (hr_pos k)))
      exact ⟨N, fun x ↦ hN N le_rfl x⟩
    choose N hN using hN
    let W : ℕ → Set Z := fun k ↦ {z : Z | r k / 2 < Metric.infDist z Uᶜ}
    have hWo (k : ℕ) : IsOpen (W k) :=
      isOpen_lt continuous_const (Metric.continuous_infDist_pt Uᶜ)
    have heq : f ⁻¹' U = ⋃ k : ℕ, g (N k) ⁻¹' W k := by
      refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · have hpos : 0 < Metric.infDist (f x) Uᶜ :=
          (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mp (notMem_compl_iff.mpr hx)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        refine mem_iUnion.mpr ⟨k, ?_⟩
        simp only [W, mem_preimage, mem_ofPred_eq]
        have htri : Metric.infDist (f x) Uᶜ ≤
            Metric.infDist (g (N k) x) Uᶜ + dist (f x) (g (N k) x) :=
          Metric.infDist_le_infDist_add_dist
        have hrk : r k < Metric.infDist (f x) Uᶜ := hk
        have hd : dist (f x) (g (N k) x) < r k / 2 := hN k x
        linarith
      · obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
        simp only [W, mem_preimage, mem_ofPred_eq] at hxk
        have htri : Metric.infDist (g (N k) x) Uᶜ ≤
            Metric.infDist (f x) Uᶜ + dist (g (N k) x) (f x) :=
          Metric.infDist_le_infDist_add_dist
        rw [dist_comm] at htri
        have hd : dist (f x) (g (N k) x) < r k / 2 := hN k x
        have hpos : 0 < Metric.infDist (f x) Uᶜ := by linarith
        exact notMem_compl_iff.mp ((hU.isClosed_compl.notMem_iff_infDist_pos hUc).mpr hpos)
    rw [heq]
    exact Descriptive.IsSelivanovSigma0.iUnion_nat fun k ↦ hg (N k) (W k) (hWo k)

/-- **Theorem 3.16**: Let `X, Y, Z` be metric spaces and `1 ≤ α < ω₁`. If
`{fun y : Y ↦ f (x, y) | x : X}` is equi-`α`-GLP and every `y`-section `fun x : X ↦ f (x, y)` is
of Borel class `α`, then `f : X × Y → Z` is of Borel class `α`. -/
theorem theorem_3_16 {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [MetricSpace Z] {α : Ordinal.{0}} (hα1 : 1 ≤ α) (hαω : α < Ordinal.omega 1)
    {f : X × Y → Z}
    (hℱ : IsEquiAlphaGLP α {fun y : Y ↦ f (x, y) | x : X})
    (hy : ∀ y : Y, IsBorelClass α (fun x : X ↦ f (x, y))) :
    IsBorelClass α f := by
  classical
  let γ : Ordinal.{0} := 1 + α
  have hγ2 : 2 ≤ γ :=
    (show (2 : Ordinal.{0}) = 1 + 1 by norm_num) ▸ add_le_add_right hα1 1
  have h1γ : (1 : Ordinal.{0}) ≤ γ := le_trans (by norm_num) hγ2
  have hγω : γ < Ordinal.omega 1 :=
    Ordinal.isPrincipal_add_omega 1 (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one) hαω
  have happrox : ∀ ε : ℝ, 0 < ε → ∃ g : X × Y → Z,
      IsBorelClass α g ∧ ∀ p : X × Y, dist (f p) (g p) ≤ ε := by
    intro ε hε
    obtain ⟨𝒜₀, h𝒜₀sd, h𝒜₀σ, h𝒜₀cov, h𝒜₀diam⟩ := hℱ ε hε
    obtain ⟨ℬ₀, rfl, hℬ₀disc⟩ := isSigmaDiscreteSetFamily_iff.mp h𝒜₀sd
    have hP (A : (⋃ n : ℕ, ℬ₀ n : Set (Set Y))) :
        ∃ P : ℕ → Set Y, (∀ k : ℕ, Descriptive.IsSelivanovDelta0 γ (P k)) ∧ A.1 = ⋃ k : ℕ, P k :=
      exists_isSelivanovDelta0_iUnion_of_isSelivanovSigma0 hγ2 (h𝒜₀σ A.1 A.2)
    choose P hPδ hPeq using hP
    let 𝒜 : ℕ → Set (Set Y) := fun p ↦
      {S : Set Y | ∃ (A : Set Y) (hA : A ∈ ℬ₀ (Nat.unpair p).1),
        S = P ⟨A, mem_iUnion.mpr ⟨(Nat.unpair p).1, hA⟩⟩ (Nat.unpair p).2}
    have h𝒜_disc (p : ℕ) : IsDiscreteSetFamily (𝒜 p) := by
      rw [isDiscreteSetFamily_iff]; intro y
      have hdisc := hℬ₀disc (Nat.unpair p).1
      rw [isDiscreteSetFamily_iff] at hdisc
      obtain ⟨V, hVo, hyV, hsub⟩ := hdisc y
      refine ⟨V, hVo, hyV, ?_⟩
      rintro _ ⟨⟨A₁, hA₁, rfl⟩, z₁, hz₁V, hz₁P⟩ _ ⟨⟨A₂, hA₂, rfl⟩, z₂, hz₂V, hz₂P⟩
      have hz₁A : z₁ ∈ A₁ := by
        change z₁ ∈ (⟨A₁, mem_iUnion.mpr ⟨(Nat.unpair p).1, hA₁⟩⟩ :
          (⋃ m : ℕ, ℬ₀ m : Set (Set Y))).1
        rw [hPeq]; exact mem_iUnion.mpr ⟨(Nat.unpair p).2, hz₁P⟩
      have hz₂A : z₂ ∈ A₂ := by
        change z₂ ∈ (⟨A₂, mem_iUnion.mpr ⟨(Nat.unpair p).1, hA₂⟩⟩ :
          (⋃ m : ℕ, ℬ₀ m : Set (Set Y))).1
        rw [hPeq]; exact mem_iUnion.mpr ⟨(Nat.unpair p).2, hz₂P⟩
      have hAeq : A₁ = A₂ := hsub ⟨hA₁, z₁, hz₁V, hz₁A⟩ ⟨hA₂, z₂, hz₂V, hz₂A⟩
      subst hAeq; rfl
    have h𝒜_delta (p : ℕ) {A : Set Y} (hA : A ∈ 𝒜 p) : Descriptive.IsSelivanovDelta0 γ A := by
      obtain ⟨A₀, hA₀, rfl⟩ := hA; exact hPδ _ _
    have h𝒜_cov : (⋃ p : ℕ, ⋃₀ 𝒜 p) = Set.univ := by
      ext y; simp only [mem_iUnion, mem_sUnion, mem_univ, iff_true]
      obtain ⟨A₀, hA₀, hyA₀⟩ := mem_sUnion.mp (h𝒜₀cov ▸ mem_univ y)
      obtain ⟨n, hn⟩ := mem_iUnion.mp hA₀
      have hyU : y ∈ ⋃ k : ℕ, P ⟨A₀, hA₀⟩ k := by
        change y ∈ (⟨A₀, hA₀⟩ : (⋃ m : ℕ, ℬ₀ m : Set (Set Y))).1 at hyA₀
        rwa [hPeq ⟨A₀, hA₀⟩] at hyA₀
      obtain ⟨k, hyk⟩ := mem_iUnion.mp hyU
      refine ⟨Nat.pair n k, P ⟨A₀, hA₀⟩ k, ⟨A₀, ?_, ?_⟩, hyk⟩
      · simpa [Nat.unpair_pair] using hn
      · simp [Nat.unpair_pair]
    have h𝒜_diam (p : ℕ) {A : Set Y} (hA : A ∈ 𝒜 p) (x : X) :
        Metric.ediam ((fun y : Y ↦ f (x, y)) '' A) ≤ ENNReal.ofReal ε := by
      obtain ⟨A₀, hA₀, rfl⟩ := hA
      have hsub : P ⟨A₀, mem_iUnion.mpr ⟨(Nat.unpair p).1, hA₀⟩⟩ (Nat.unpair p).2 ⊆ A₀ := by
        change P ⟨A₀, mem_iUnion.mpr ⟨(Nat.unpair p).1, hA₀⟩⟩ (Nat.unpair p).2 ⊆
          (⟨A₀, mem_iUnion.mpr ⟨(Nat.unpair p).1, hA₀⟩⟩ : (⋃ m : ℕ, ℬ₀ m : Set (Set Y))).1
        rw [hPeq]; exact subset_iUnion _ _
      exact (Metric.ediam_mono (image_mono hsub)).trans
        (h𝒜₀diam A₀ (mem_iUnion.mpr ⟨(Nat.unpair p).1, hA₀⟩) _ ⟨x, rfl⟩)
    let U : ℕ → Set Y := fun n ↦ ⋃₀ 𝒜 n
    have hU_delta (n : ℕ) : Descriptive.IsSelivanovDelta0 γ (U n) :=
      isSelivanovDelta0_sUnion_of_isDiscreteSetFamily hγ2 hγω (h𝒜_disc n) fun A hA ↦ h𝒜_delta n hA
    let Prev : ℕ → Set Y := fun n ↦ ⋃ k ∈ Finset.range n, U k
    have hPrev_delta (n : ℕ) : Descriptive.IsSelivanovDelta0 γ (Prev n) := by
      induction n with
      | zero => simp [Prev, Descriptive.IsSelivanovDelta0.empty h1γ]
      | succ m ihm =>
        dsimp only [Prev]; rw [Finset.range_add_one, Finset.set_biUnion_insert]
        exact (hU_delta m).union ihm
    let ℬ : ℕ → Set (Set Y) := fun n ↦ {B : Set Y | B.Nonempty ∧ ∃ A ∈ 𝒜 n, B = A \ Prev n}
    have hℬ_disc (n : ℕ) : IsDiscreteSetFamily (ℬ n) :=
      ((h𝒜_disc n).image_diff (Prev n)).mono (by rintro _ ⟨_, A, hA, rfl⟩; exact ⟨A, hA, rfl⟩)
    have hℬ_delta (n : ℕ) {B : Set Y} (hB : B ∈ ℬ n) : Descriptive.IsSelivanovDelta0 γ B := by
      obtain ⟨_, A, hA, rfl⟩ := hB; exact (h𝒜_delta n hA).sdiff (hPrev_delta n)
    let Bn : ℕ → Set Y := fun n ↦ ⋃₀ ℬ n
    have hBn_eq (n : ℕ) : Bn n = U n \ Prev n := by
      ext y; simp only [Bn, ℬ, U, mem_sUnion, mem_ofPred_eq, Set.mem_sdiff]
      refine ⟨fun ⟨_, ⟨_, A, hA, rfl⟩, hy⟩ ↦ ⟨⟨A, hA, hy.1⟩, hy.2⟩, ?_⟩
      rintro ⟨⟨A, hA, hyA⟩, hyP⟩
      exact ⟨A \ Prev n, ⟨⟨y, hyA, hyP⟩, A, hA, rfl⟩, hyA, hyP⟩
    have hBn_disj : Pairwise (Disjoint on Bn) := by
      have hlt : ∀ {k n : ℕ}, k < n → Disjoint (Bn k) (Bn n) := fun {k n} hkn ↦ by
        rw [hBn_eq k, hBn_eq n, Set.disjoint_left]
        intro y hyk hyn; exact hyn.2 (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hkn, hyk.1⟩)
      intro k n hne; rcases lt_or_gt_of_ne hne with h | h
      · exact hlt h
      · exact (hlt h).symm
    have hBn_cov : (⋃ n : ℕ, Bn n) = Set.univ := by
      ext y; simp only [mem_iUnion, mem_univ, iff_true]
      have hex : ∃ n : ℕ, y ∈ U n := mem_iUnion.mp (h𝒜_cov ▸ mem_univ y)
      refine ⟨Nat.find hex, ?_⟩; rw [hBn_eq]
      exact ⟨Nat.find_spec hex, fun hyP ↦
        let ⟨k, hk, hyk⟩ := mem_iUnion₂.mp hyP
        Nat.find_min hex (Finset.mem_range.mp hk) hyk⟩
    let y0 : ∀ (n : ℕ) (B : ℬ n), Y := fun _ B ↦ B.2.1.some
    have hy0_mem (n : ℕ) (B : ℬ n) : y0 n B ∈ B.1 := B.2.1.some_mem
    have hex_n (y : Y) : ∃ n : ℕ, y ∈ Bn n := mem_iUnion.mp (hBn_cov ▸ mem_univ y)
    let ny : Y → ℕ := fun y ↦ Classical.choose (hex_n y)
    have hny_mem (y : Y) : y ∈ Bn (ny y) := Classical.choose_spec (hex_n y)
    let By : ∀ y : Y, ℬ (ny y) := fun y ↦ ⟨(hny_mem y).choose, (hny_mem y).choose_spec.1⟩
    have hy_mem_By (y : Y) : y ∈ (By y).1 := (hny_mem y).choose_spec.2
    have hny_unique {y : Y} {n : ℕ} (hyn : y ∈ Bn n) : ny y = n := by
      by_contra hne; exact Set.disjoint_left.mp (hBn_disj hne) (hny_mem y) hyn
    have hBy_unique {y : Y} {B : ℬ (ny y)} (hyB : y ∈ B.1) : By y = B :=
      Subtype.ext ((hℬ_disc (ny y)).pairwiseDisjoint.elim (By y).2 B.2
        (Set.not_disjoint_iff.mpr ⟨y, hy_mem_By y, hyB⟩))
    let g : X × Y → Z := fun p ↦ f (p.1, y0 (ny p.2) (By p.2))
    refine ⟨g, fun W hW ↦ ?_, fun ⟨x, y⟩ ↦ ?_⟩
    · have hpre : g ⁻¹' W = ⋃ n : ℕ, ⋃ B : ℬ n, ((fun x : X ↦ f (x, y0 n B)) ⁻¹' W) ×ˢ B.1 := by
        ext ⟨x, y⟩; simp only [g, mem_preimage, mem_iUnion, mem_prod]
        refine ⟨fun hgW ↦ ⟨ny y, By y, hgW, hy_mem_By y⟩, fun ⟨n, B, hfW, hyB⟩ ↦ ?_⟩
        have hneq : ny y = n := hny_unique (mem_sUnion.mpr ⟨B.1, B.2, hyB⟩)
        subst hneq
        have hBeq : By y = B := hBy_unique hyB
        rw [hBeq]; exact hfW
      rw [hpre]
      refine Descriptive.IsSelivanovSigma0.iUnion_nat fun n ↦ ?_
      let 𝒢 : Set (Set (X × Y)) :=
        Set.range (fun B : ℬ n ↦ ((fun x : X ↦ f (x, y0 n B)) ⁻¹' W) ×ˢ B.1)
      have h𝒢_disc : IsDiscreteSetFamily 𝒢 := by
        rw [isDiscreteSetFamily_iff]; rintro ⟨x, y⟩
        have hdisc := hℬ_disc n
        rw [isDiscreteSetFamily_iff] at hdisc
        obtain ⟨V, hVo, hyV, hsub⟩ := hdisc y
        refine ⟨Set.univ ×ˢ V, isOpen_univ.prod hVo, ⟨mem_univ x, hyV⟩, ?_⟩
        rintro _ ⟨⟨B₁, rfl⟩, ⟨x₁, y₁⟩, ⟨-, hy₁V⟩, -, hy₁B⟩
          _ ⟨⟨B₂, rfl⟩, ⟨x₂, y₂⟩, ⟨-, hy₂V⟩, -, hy₂B⟩
        have hBeq : B₁ = B₂ := Subtype.ext (hsub ⟨B₁.2, y₁, hy₁V, hy₁B⟩ ⟨B₂.2, y₂, hy₂V, hy₂B⟩)
        subst hBeq; rfl
      rw [← sUnion_range]
      refine isSelivanovSigma0_sUnion_of_isDiscreteSetFamily hγ2 hγω h𝒢_disc ?_
      rintro _ ⟨B, rfl⟩; exact (hy (y0 n B) W hW).prod (hℬ_delta n B.2).1
    · obtain ⟨_, A, hA, hBeq⟩ := (By y).2
      have hsub : (By y).1 ⊆ A := hBeq ▸ Set.sdiff_subset
      have hed : edist (f (x, y)) (g (x, y)) ≤ ENNReal.ofReal ε :=
        (Metric.edist_le_ediam_of_mem (mem_image_of_mem _ (hsub (hy_mem_By y)))
          (mem_image_of_mem _ (hsub (hy0_mem (ny y) (By y))))).trans (h𝒜_diam (ny y) hA x)
      rw [edist_dist] at hed; exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp hed
  choose g hg_borel hg_dist using fun k : ℕ ↦ happrox (1 / ((k : ℝ) + 1)) (by positivity)
  refine isBorelClass_of_tendstoUniformly hg_borel (Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn p ↦ ?_⟩
  have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  exact ((hg_dist n p).trans hle).trans_lt hN

/-- Every family with `(PECP)` is equi-fragmentable. -/
theorem HasPECP.isEquiFragmentable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {ℱ : Set (X → Y)} (hℱ : HasPECP ℱ) : IsEquiFragmentable ℱ := by
  intro ε hε F hFc hFne
  obtain ⟨x, hx⟩ := hℱ F hFc hFne
  obtain ⟨W, hWball, hWo, hxW⟩ :=
    _root_.eventually_nhds_iff.mp (Metric.equicontinuousAt_iff_right.mp hx (ε / 4) (by positivity))
  obtain ⟨U, hUo, hWeq⟩ := isOpen_induced_iff.mp hWo
  have hxU : x.1 ∈ U := (Set.ext_iff.mp hWeq x).mpr hxW
  refine ⟨U, hUo, ⟨x.1, hxU, x.2⟩, fun f hf ↦ ediam_lt_of_forall_dist_lt hε ?_⟩
  rintro _ ⟨y₁, ⟨hy₁U, hy₁F⟩, rfl⟩ _ ⟨y₂, ⟨hy₂U, hy₂F⟩, rfl⟩
  have hy₁W : (⟨y₁, hy₁F⟩ : F) ∈ W := (Set.ext_iff.mp hWeq ⟨y₁, hy₁F⟩).mp hy₁U
  have hy₂W : (⟨y₂, hy₂F⟩ : F) ∈ W := (Set.ext_iff.mp hWeq ⟨y₂, hy₂F⟩).mp hy₂U
  have h1 : dist (f x.1) (f y₁) < ε / 4 := hWball ⟨y₁, hy₁F⟩ hy₁W ⟨f, hf⟩
  have h2 : dist (f x.1) (f y₂) < ε / 4 := hWball ⟨y₂, hy₂F⟩ hy₂W ⟨f, hf⟩
  calc
    dist (f y₁) (f y₂) ≤ dist (f x.1) (f y₁) + dist (f x.1) (f y₂) := dist_triangle_left _ _ _
    _ < ε / 4 + ε / 4 := add_lt_add h1 h2
    _ = ε / 2 := by ring

/-- On metric domains `X`, every equi-fragmentable family is equi-Baire 1. -/
theorem IsEquiFragmentable.isEquiBaireOne {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ℱ : Set (X → Y)} (hℱ : IsEquiFragmentable ℱ) : IsEquiBaireOne ℱ := by
  rw [← isEquiWeaklySeparated_iff_isEquiBaireOne, ← isEquiWeaklySeparated_truncateFamily_iff,
    isEquiWeaklySeparated_iff_isWeaklySeparated_orbitFun]
  exact ((isEquiFragmentable_iff_isFragmentable_orbitFun _).mp
    ((isEquiFragmentable_truncateFamily_iff ℱ).mpr hℱ)).isWeaklySeparated

/-- On metric domains `X`, every equi-Baire 1 family is equi-GLP. -/
theorem IsEquiBaireOne.isEquiGLP {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ℱ : Set (X → Y)} (hℱ : IsEquiBaireOne ℱ) : IsEquiGLP ℱ := by
  rw [← isEquiGLP_truncateFamily_iff, isEquiGLP_iff_hasGLP_orbitFun]
  exact ((isEquiBaireOne_iff_hasLTZ_orbitFun _).mp
    ((isEquiBaireOne_truncateFamily_iff ℱ).mpr hℱ)).hasGLP

/-- Every equi-GLP family is equi-`α`-GLP for every `1 ≤ α`. -/
theorem IsEquiGLP.isEquiAlphaGLP {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {α : Ordinal.{0}} (hα1 : 1 ≤ α) {ℱ : Set (X → Y)} (hℱ : IsEquiGLP ℱ) :
    IsEquiAlphaGLP α ℱ := by
  have h2α : (2 : Ordinal.{0}) ≤ 1 + α :=
    (show (2 : Ordinal.{0}) = 1 + 1 by norm_num) ▸ add_le_add_right hα1 1
  intro ε hε
  obtain ⟨𝒜, h𝒜sd, h𝒜c, h𝒜cov, h𝒜diam⟩ := hℱ ε hε
  exact ⟨𝒜, h𝒜sd, fun A hA ↦ (h𝒜c A hA).isSelivanovSigma0_two.mono h2α, h𝒜cov, h𝒜diam⟩

/-- On metric domains `X`, every family with `(PECP)` is equi-`α`-GLP for every `1 ≤ α`. -/
theorem HasPECP.isEquiAlphaGLP {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {α : Ordinal.{0}} (hα1 : 1 ≤ α) {ℱ : Set (X → Y)} (hℱ : HasPECP ℱ) :
    IsEquiAlphaGLP α ℱ :=
  hℱ.isEquiFragmentable.isEquiBaireOne.isEquiGLP.isEquiAlphaGLP hα1

/-- **Corollary 3.17** (generalization of Grande's theorem): Let `X, Y, Z` be metric spaces and
`1 ≤ α < ω₁`. If `{fun y : Y ↦ f (x, y) | x : X}` has `(PECP)` and every `y`-section
`fun x : X ↦ f (x, y)` is of Borel class `α`, then `f : X × Y → Z` is of Borel class `α`
(generalizing Grande's theorem for separable metric spaces `Y`). -/
theorem corollary_3_17 {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [MetricSpace Z] {α : Ordinal.{0}} (hα1 : 1 ≤ α) (hαω : α < Ordinal.omega 1)
    {f : X × Y → Z}
    (hℱ : HasPECP {fun y : Y ↦ f (x, y) | x : X})
    (hy : ∀ y : Y, IsBorelClass α (fun x : X ↦ f (x, y))) :
    IsBorelClass α f :=
  theorem_3_16 hα1 hαω (hℱ.isEquiAlphaGLP hα1) hy

/-- Unconditional non-degenerate witness for `theorem_3_16` and `corollary_3_17`: the discontinuous
map `f (x, y) = Set.indicator {(0 : ℝ)} 1 x` on `ℝ × ℝ` has `(PECP)` on `x`-sections, Borel class
`1` on `y`-sections, and is therefore of Borel class `1` on `ℝ × ℝ`. -/
theorem twoVariables_nondegenerate_witness :
    let f : ℝ × ℝ → ℝ := fun p ↦ Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ) p.1
    HasPECP {fun y : ℝ ↦ f (x, y) | x : ℝ} ∧
      (∀ y : ℝ, IsBorelClass 1 (fun x : ℝ ↦ f (x, y))) ∧
      IsBorelClass 1 f ∧ ¬ Continuous f := by
  intro f
  have hℱ : HasPECP {fun y : ℝ ↦ f (x, y) | x : ℝ} := by
    intro F _ hFne
    refine ⟨⟨hFne.some, hFne.some_mem⟩, Metric.equicontinuousAt_iff_right.mpr fun ε hε ↦ ?_⟩
    refine Eventually.of_forall fun ⟨y, _⟩ ⟨_, hx⟩ ↦ ?_
    obtain ⟨x, rfl⟩ := hx
    simp [f, dist_self, hε]
  have hy : ∀ y : ℝ, IsBorelClass 1 (fun x : ℝ ↦ f (x, y)) := by
    intro y
    rw [isBorelClass_one_iff_isBaireOne]
    exact isBaireOne_indicator_singleton_real 0
  have hf1 : IsBorelClass 1 f :=
    corollary_3_17 le_rfl (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one) hℱ hy
  refine ⟨hℱ, hy, hf1, fun hcont ↦ ?_⟩
  have hcont0 : Continuous (Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ)) :=
    hcont.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))
  have ho : IsOpen ((Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ)) ⁻¹' Set.Ioi ((1 : ℝ) / 2)) :=
    isOpen_Ioi.preimage hcont0
  have hpre : (Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ)) ⁻¹' Set.Ioi ((1 : ℝ) / 2) = {0} := by
    ext x
    simp only [mem_preimage, Set.mem_Ioi, Set.indicator, mem_singleton_iff]
    split_ifs with hx
    · simp only [hx]; norm_num
    · simp only [hx, iff_false, not_lt]; norm_num
  rw [hpre] at ho
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho 0 (mem_singleton 0)
  have hmem : δ / 2 ∈ ({0} : Set ℝ) :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  linarith [mem_singleton_iff.mp hmem]

end BorelClassAlpha

end Papers.arxiv_2512_15912
