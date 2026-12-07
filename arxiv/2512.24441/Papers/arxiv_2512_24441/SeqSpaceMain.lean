module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander I. Bufetov, "Uniform Continuity
   in Distribution for Borel Transformations of Random Fields", arXiv:2512.24441,
   https://arxiv.org/abs/2512.24441. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24441.FiniteDimReduction

import Mathlib.Topology.MetricSpace.PiNat

/-!
# Uniform Continuity in Distribution on Sequence Space `ℂ^ℕ`

Formalization of Section 2 (Theorems/Propositions 2.3–2.5) and Section 3 (completion of
Theorem 2.3) of Bufetov's paper *Uniform Continuity in Distribution for Borel Transformations
of Random Fields* (`arXiv:2512.24441`).

## Main declarations

* `Papers.«arxiv-2512.24441».levyProkhorovDist_map_le_of_measure_dist_gt_le`:
  Lévy–Prokhorov distance bound `d_LP(f₁_* μ, f₂_* μ) ≤ ε` when `μ {x | ε < d(f₁ x, f₂ x)} ≤ ε`.
* `Papers.«arxiv-2512.24441».coordKernel`, `Papers.«arxiv-2512.24441».coordProbDist`,
  `Papers.«arxiv-2512.24441».coordKyFanDist`, and
  `Papers.«arxiv-2512.24441».coordProbPseudoMetricSpace`: the coordinatewise convergence in
  probability semimetric/pseudometric on `BorelKernelMap 𝔑 V (ℕ → ℂ)`
  (Section 2, line 247) and its uniform equivalence with `probPseudoMetricSpace`.
* `Papers.«arxiv-2512.24441».thm2_3_uniformContinuous` and
  `Papers.«arxiv-2512.24441».thm2_3_uniformContinuous_coord`: Theorem 2.3 (`thm:2.3`),
  uniform continuity of `g ↦ g_*` on $\mathscr{B}_{\widetilde{\mathfrak{N}}}(\mathfrak{N} \times V,
  \mathbb{C}^{\mathbb{N}})$.

## Source correspondence

* Section 2 (`coordProbDist`, `thm:2.3`, lines 229–285)
* Section 3 (conclusion of proof of `thm:2.3`, lines 370–378)

## Formalization notes

See `README.md#formalization-notes` regarding the $2$-relaxed triangle inequality of the
series distance `coordProbDist` on line 247.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2512_24441

attribute [local instance] seqComplexMetricSpace

/-! ### Lévy–Prokhorov pushforward bound under convergence in probability -/

/-- If two measurable maps `f₁, f₂ : Ω → Y` satisfy `μ.real {x | ε < dist (f₁ x) (f₂ x)} ≤ ε`
for `0 ≤ ε`, then `levyProkhorovDist (f₁_* μ) (f₂_* μ) ≤ ε`. -/
theorem levyProkhorovDist_map_le_of_measure_dist_gt_le {Ω Y : Type*}
    [MeasurableSpace Ω] {Y_inst : PseudoMetricSpace Y} [MeasurableSpace Y]
    [OpensMeasurableSpace Y]
    (μ : ProbabilityMeasure Ω) {f₁ f₂ : Ω → Y} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hprob : (μ : Measure Ω).real {x : Ω | ε < dist (f₁ x) (f₂ x)} ≤ ε) :
    levyProkhorovDist ((μ.map f₁ : ProbabilityMeasure Y) : Measure Y)
      ((μ.map f₂ : ProbabilityMeasure Y) : Measure Y) ≤ ε := by
  have henn : (μ : Measure Ω) {x : Ω | ε < dist (f₁ x) (f₂ x)} ≤ ENNReal.ofReal ε := by
    have h1 := ENNReal.ofReal_le_ofReal hprob
    rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
  unfold levyProkhorovDist
  refine ENNReal.toReal_le_of_le_ofReal hε ?_
  refine levyProkhorovEDist_le_of_forall _ _ _ fun δ B hδ _ hB ↦ ?_
  rcases eq_top_or_lt_top δ with rfl | htop
  · exact ⟨by simp only [add_top, le_top], by simp only [add_top, le_top]⟩
  have hδ_pos : 0 < δ.toReal :=
    ENNReal.toReal_pos (lt_of_le_of_lt bot_le hδ).ne' htop.ne
  have hε_lt_δ : ε < δ.toReal := by
    have h1 := hδ
    rwa [← ENNReal.ofReal_toReal htop.ne, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε] at h1
  have hstep : ∀ (g₁ g₂ : Ω → Y) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂),
      (∀ x, dist (g₁ x) (g₂ x) = dist (f₁ x) (f₂ x)) →
      ((μ.map g₁ : ProbabilityMeasure Y) : Measure Y) B ≤
        ((μ.map g₂ : ProbabilityMeasure Y) : Measure Y)
          (Metric.thickening δ.toReal B) + δ := by
    intro g₁ g₂ hg₁ hg₂ hdist_eq
    rw [ProbabilityMeasure.map_apply' _ hg₁.aemeasurable hB,
      ProbabilityMeasure.map_apply' _ hg₂.aemeasurable Metric.isOpen_thickening.measurableSet]
    have hsub : g₁ ⁻¹' B ⊆
        g₂ ⁻¹' (Metric.thickening δ.toReal B) ∪ {x : Ω | ε < dist (f₁ x) (f₂ x)} := by
      intro x hx
      by_cases hclose : ε < dist (f₁ x) (f₂ x)
      · exact Or.inr hclose
      · push Not at hclose
        refine Or.inl ?_
        rw [mem_preimage, Metric.mem_thickening_iff]
        refine ⟨g₁ x, hx, ?_⟩
        rw [dist_comm, hdist_eq x]
        exact hclose.trans_lt hε_lt_δ
    calc
      (μ : Measure Ω) (g₁ ⁻¹' B)
        ≤ (μ : Measure Ω) (g₂ ⁻¹' (Metric.thickening δ.toReal B) ∪
            {x : Ω | ε < dist (f₁ x) (f₂ x)}) := measure_mono hsub
      _ ≤ (μ : Measure Ω) (g₂ ⁻¹' (Metric.thickening δ.toReal B)) +
            (μ : Measure Ω) {x : Ω | ε < dist (f₁ x) (f₂ x)} := measure_union_le _ _
      _ ≤ (μ : Measure Ω) (g₂ ⁻¹' (Metric.thickening δ.toReal B)) + δ :=
          add_le_add_right (henn.trans hδ.le) _
  exact ⟨hstep f₁ f₂ hf₁ hf₂ (fun _ ↦ rfl), hstep f₂ f₁ hf₂ hf₁ (fun _ ↦ dist_comm _ _)⟩

/-! ### Coordinatewise convergence in probability on `ℬ(𝔑 × V, ℂ^ℕ)` -/

/-- Project a kernel `g ∈ ℬ(𝔑 × V, ℂ^ℕ)` onto its `k`-th coordinate `g^{(k)} ∈ ℬ(𝔑 × V, ℂ)`. -/
def coordKernel {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W}
    (k : ℕ) (g : BorelKernelMap 𝔑 V (ℕ → ℂ)) : BorelKernelMap 𝔑 V ℂ where
  toFun η v := g η v k
  measurable_toFun := (measurable_pi_apply k).comp g.measurable_toFun

/-- The coordinatewise series semimetric on $\mathscr{B}(\mathfrak{N} \times V,
\mathbb{C}^{\mathbb{N}})$ defined in Section 2 (line 247). -/
noncomputable def coordProbDist {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    (g₁ g₂ : BorelKernelMap 𝔑 V (ℕ → ℂ)) : ℝ :=
  ∑' l : ℕ, ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (l + 1) * (2 : ℝ)⁻¹ ^ (k + 1) *
    ratioOneAdd (probSupTail hV h𝔑V (coordKernel k g₁) (coordKernel k g₂) ((2 : ℝ)⁻¹ ^ (l + 1)))

lemma coordProbDist_inner_summable {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    (g₁ g₂ : BorelKernelMap 𝔑 V (ℕ → ℂ)) (l : ℕ) :
    Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (l + 1) * (2 : ℝ)⁻¹ ^ (k + 1) *
      ratioOneAdd (probSupTail hV h𝔑V (coordKernel k g₁) (coordKernel k g₂)
        ((2 : ℝ)⁻¹ ^ (l + 1)))) :=
  Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (by positivity)
      (ratioOneAdd_nonneg (probSupTail_nonneg hV h𝔑V _ _ _)))
    (fun k ↦ mul_le_of_le_one_right (by positivity)
      (ratioOneAdd_le_one (probSupTail_nonneg hV h𝔑V _ _ _)))
    (summable_half_pow_succ.mul_left _)

lemma coordProbDist_outer_summable {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    (g₁ g₂ : BorelKernelMap 𝔑 V (ℕ → ℂ)) :
    Summable (fun l : ℕ ↦ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (l + 1) * (2 : ℝ)⁻¹ ^ (k + 1) *
      ratioOneAdd (probSupTail hV h𝔑V (coordKernel k g₁) (coordKernel k g₂)
        ((2 : ℝ)⁻¹ ^ (l + 1)))) := by
  refine Summable.of_nonneg_of_le
    (fun l ↦ tsum_nonneg fun k ↦ mul_nonneg (by positivity)
      (ratioOneAdd_nonneg (probSupTail_nonneg hV h𝔑V _ _ _)))
    (fun l ↦ ?_) summable_half_pow_succ
  calc
    (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (l + 1) * (2 : ℝ)⁻¹ ^ (k + 1) *
        ratioOneAdd (probSupTail hV h𝔑V (coordKernel k g₁) (coordKernel k g₂)
          ((2 : ℝ)⁻¹ ^ (l + 1))))
      ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (l + 1) * (2 : ℝ)⁻¹ ^ (k + 1) :=
        (coordProbDist_inner_summable hV h𝔑V g₁ g₂ l).tsum_le_tsum
          (fun k ↦ mul_le_of_le_one_right (by positivity)
            (ratioOneAdd_le_one (probSupTail_nonneg hV h𝔑V _ _ _)))
          (summable_half_pow_succ.mul_left _)
    _ = (2 : ℝ)⁻¹ ^ (l + 1) * ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) := tsum_mul_left
    _ = (2 : ℝ)⁻¹ ^ (l + 1) := by rw [tsum_half_pow_succ, mul_one]

/-- `coordProbDist` satisfies the $2$-relaxed triangle inequality
`coordProbDist g₁ g₃ ≤ 2 * (coordProbDist g₁ g₂ + coordProbDist g₂ g₃)`. -/
theorem coordProbDist_triangle_two {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    (g₁ g₂ g₃ : BorelKernelMap 𝔑 V (ℕ → ℂ)) :
    coordProbDist hV h𝔑V g₁ g₃ ≤
      2 * (coordProbDist hV h𝔑V g₁ g₂ + coordProbDist hV h𝔑V g₂ g₃) := by
  let a12 : ℕ → ℝ := fun l ↦ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (l + 1) * (2 : ℝ)⁻¹ ^ (k + 1) *
    ratioOneAdd (probSupTail hV h𝔑V (coordKernel k g₁) (coordKernel k g₂) ((2 : ℝ)⁻¹ ^ (l + 1)))
  let a23 : ℕ → ℝ := fun l ↦ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (l + 1) * (2 : ℝ)⁻¹ ^ (k + 1) *
    ratioOneAdd (probSupTail hV h𝔑V (coordKernel k g₂) (coordKernel k g₃) ((2 : ℝ)⁻¹ ^ (l + 1)))
  let a13 : ℕ → ℝ := fun l ↦ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (l + 1) * (2 : ℝ)⁻¹ ^ (k + 1) *
    ratioOneAdd (probSupTail hV h𝔑V (coordKernel k g₁) (coordKernel k g₃) ((2 : ℝ)⁻¹ ^ (l + 1)))
  have hs12 := coordProbDist_outer_summable hV h𝔑V g₁ g₂
  have hs23 := coordProbDist_outer_summable hV h𝔑V g₂ g₃
  have hs13 := coordProbDist_outer_summable hV h𝔑V g₁ g₃
  have hterm : ∀ l : ℕ, a13 l ≤ 2 * (a12 (l + 1) + a23 (l + 1)) := by
    intro l
    have hpow : (2 : ℝ)⁻¹ ^ (l + 1 + 1) + (2 : ℝ)⁻¹ ^ (l + 1 + 1) = (2 : ℝ)⁻¹ ^ (l + 1) := by
      rw [pow_succ']; ring
    have hpow2 : (2 : ℝ)⁻¹ ^ (l + 1) = 2 * (2 : ℝ)⁻¹ ^ (l + 1 + 1) := by
      rw [pow_succ']; ring
    dsimp only [a12, a23, a13]
    rw [← (coordProbDist_inner_summable hV h𝔑V g₁ g₂ (l + 1)).tsum_add
      (coordProbDist_inner_summable hV h𝔑V g₂ g₃ (l + 1)), ← tsum_mul_left]
    refine (coordProbDist_inner_summable hV h𝔑V g₁ g₃ l).tsum_le_tsum (fun k ↦ ?_)
      (((coordProbDist_inner_summable hV h𝔑V g₁ g₂ (l + 1)).add
        (coordProbDist_inner_summable hV h𝔑V g₂ g₃ (l + 1))).mul_left 2)
    have htail : probSupTail hV h𝔑V (coordKernel k g₁) (coordKernel k g₃) ((2 : ℝ)⁻¹ ^ (l + 1)) ≤
        probSupTail hV h𝔑V (coordKernel k g₁) (coordKernel k g₂) ((2 : ℝ)⁻¹ ^ (l + 1 + 1)) +
          probSupTail hV h𝔑V (coordKernel k g₂) (coordKernel k g₃) ((2 : ℝ)⁻¹ ^ (l + 1 + 1)) := by
      rw [← hpow]
      exact probSupTail_triangle hV h𝔑V _ _ _ _ _
    have hrat := (ratioOneAdd_mono (probSupTail_nonneg hV h𝔑V _ _ _) htail).trans
      (ratioOneAdd_add_le (probSupTail_nonneg hV h𝔑V _ _ _) (probSupTail_nonneg hV h𝔑V _ _ _))
    calc
      (2 : ℝ)⁻¹ ^ (l + 1) * (2 : ℝ)⁻¹ ^ (k + 1) *
          ratioOneAdd (probSupTail hV h𝔑V (coordKernel k g₁) (coordKernel k g₃)
            ((2 : ℝ)⁻¹ ^ (l + 1)))
        ≤ (2 : ℝ)⁻¹ ^ (l + 1) * (2 : ℝ)⁻¹ ^ (k + 1) *
            (ratioOneAdd (probSupTail hV h𝔑V (coordKernel k g₁) (coordKernel k g₂)
              ((2 : ℝ)⁻¹ ^ (l + 1 + 1))) +
              ratioOneAdd (probSupTail hV h𝔑V (coordKernel k g₂) (coordKernel k g₃)
                ((2 : ℝ)⁻¹ ^ (l + 1 + 1)))) :=
          mul_le_mul_of_nonneg_left hrat (by positivity)
      _ = 2 * ((2 : ℝ)⁻¹ ^ (l + 1 + 1) * (2 : ℝ)⁻¹ ^ (k + 1) *
              ratioOneAdd (probSupTail hV h𝔑V (coordKernel k g₁) (coordKernel k g₂)
                ((2 : ℝ)⁻¹ ^ (l + 1 + 1))) +
            (2 : ℝ)⁻¹ ^ (l + 1 + 1) * (2 : ℝ)⁻¹ ^ (k + 1) *
              ratioOneAdd (probSupTail hV h𝔑V (coordKernel k g₂) (coordKernel k g₃)
                ((2 : ℝ)⁻¹ ^ (l + 1 + 1)))) := by
          rw [hpow2]; ring
  have hshift12 : ∑' l : ℕ, a12 (l + 1) ≤ ∑' l : ℕ, a12 l := by
    have h0 : 0 ≤ a12 0 := tsum_nonneg fun k ↦
      mul_nonneg (by positivity) (ratioOneAdd_nonneg (probSupTail_nonneg hV h𝔑V _ _ _))
    have hsum := hs12.tsum_eq_zero_add
    change ∑' l : ℕ, a12 l = a12 0 + ∑' l : ℕ, a12 (l + 1) at hsum
    linarith
  have hshift23 : ∑' l : ℕ, a23 (l + 1) ≤ ∑' l : ℕ, a23 l := by
    have h0 : 0 ≤ a23 0 := tsum_nonneg fun k ↦
      mul_nonneg (by positivity) (ratioOneAdd_nonneg (probSupTail_nonneg hV h𝔑V _ _ _))
    have hsum := hs23.tsum_eq_zero_add
    change ∑' l : ℕ, a23 l = a23 0 + ∑' l : ℕ, a23 (l + 1) at hsum
    linarith
  have hs12_shift : Summable fun l : ℕ ↦ a12 (l + 1) := hs12.comp_injective (add_left_injective 1)
  have hs23_shift : Summable fun l : ℕ ↦ a23 (l + 1) := hs23.comp_injective (add_left_injective 1)
  calc
    coordProbDist hV h𝔑V g₁ g₃ = ∑' l : ℕ, a13 l := rfl
    _ ≤ ∑' l : ℕ, 2 * (a12 (l + 1) + a23 (l + 1)) :=
        hs13.tsum_le_tsum hterm ((hs12_shift.add hs23_shift).mul_left 2)
    _ = 2 * ((∑' l : ℕ, a12 (l + 1)) + ∑' l : ℕ, a23 (l + 1)) := by
        rw [tsum_mul_left, hs12_shift.tsum_add hs23_shift]
    _ ≤ 2 * ((∑' l : ℕ, a12 l) + ∑' l : ℕ, a23 l) := by linarith

/-- Exact coordinatewise Ky Fan pseudometric on $\mathscr{B}(\mathfrak{N} \times V,
\mathbb{C}^{\mathbb{N}})$, inducing the topology of coordinatewise convergence in probability
uniform in $\eta \in \mathfrak{N}$. -/
noncomputable def coordKyFanDist {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    (g₁ g₂ : BorelKernelMap 𝔑 V (ℕ → ℂ)) : ℝ :=
  ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * kyFanDist hV h𝔑V (coordKernel k g₁) (coordKernel k g₂)

lemma kyFanDist_le_one {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (g₁ g₂ : BorelKernelMap 𝔑 V Y) :
    kyFanDist hV h𝔑V g₁ g₂ ≤ 1 :=
  csInf_le (kyFanDist_set_bddBelow hV h𝔑V g₁ g₂) ⟨zero_le_one, probSupTail_le_one hV h𝔑V g₁ g₂ 1⟩

lemma coordKyFanDist_summable {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    (g₁ g₂ : BorelKernelMap 𝔑 V (ℕ → ℂ)) :
    Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) *
      kyFanDist hV h𝔑V (coordKernel k g₁) (coordKernel k g₂)) :=
  Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (by positivity) (kyFanDist_nonneg hV h𝔑V _ _))
    (fun k ↦ mul_le_of_le_one_right (by positivity) (kyFanDist_le_one hV h𝔑V _ _))
    summable_half_pow_succ

lemma coordKyFanDist_nonneg {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    (g₁ g₂ : BorelKernelMap 𝔑 V (ℕ → ℂ)) :
    0 ≤ coordKyFanDist hV h𝔑V g₁ g₂ :=
  tsum_nonneg fun k ↦ mul_nonneg (by positivity) (kyFanDist_nonneg hV h𝔑V _ _)

@[simp]
lemma coordKyFanDist_self {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    (g : BorelKernelMap 𝔑 V (ℕ → ℂ)) :
    coordKyFanDist hV h𝔑V g g = 0 := by
  simp [coordKyFanDist, kyFanDist_self]

lemma coordKyFanDist_comm {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    (g₁ g₂ : BorelKernelMap 𝔑 V (ℕ → ℂ)) :
    coordKyFanDist hV h𝔑V g₁ g₂ = coordKyFanDist hV h𝔑V g₂ g₁ := by
  simp only [coordKyFanDist, kyFanDist_comm]

lemma coordKyFanDist_triangle {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    (g₁ g₂ g₃ : BorelKernelMap 𝔑 V (ℕ → ℂ)) :
    coordKyFanDist hV h𝔑V g₁ g₃ ≤
      coordKyFanDist hV h𝔑V g₁ g₂ + coordKyFanDist hV h𝔑V g₂ g₃ := by
  unfold coordKyFanDist
  rw [← (coordKyFanDist_summable hV h𝔑V g₁ g₂).tsum_add (coordKyFanDist_summable hV h𝔑V g₂ g₃)]
  refine (coordKyFanDist_summable hV h𝔑V g₁ g₃).tsum_le_tsum (fun k ↦ ?_)
    ((coordKyFanDist_summable hV h𝔑V g₁ g₂).add (coordKyFanDist_summable hV h𝔑V g₂ g₃))
  calc
    (2 : ℝ)⁻¹ ^ (k + 1) * kyFanDist hV h𝔑V (coordKernel k g₁) (coordKernel k g₃)
      ≤ (2 : ℝ)⁻¹ ^ (k + 1) *
          (kyFanDist hV h𝔑V (coordKernel k g₁) (coordKernel k g₂) +
            kyFanDist hV h𝔑V (coordKernel k g₂) (coordKernel k g₃)) :=
        mul_le_mul_of_nonneg_left (kyFanDist_triangle hV h𝔑V _ _ _) (by positivity)
    _ = (2 : ℝ)⁻¹ ^ (k + 1) * kyFanDist hV h𝔑V (coordKernel k g₁) (coordKernel k g₂) +
          (2 : ℝ)⁻¹ ^ (k + 1) * kyFanDist hV h𝔑V (coordKernel k g₂) (coordKernel k g₃) := by ring

lemma coordKyFanDist_coord_bound {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    (g₁ g₂ : BorelKernelMap 𝔑 V (ℕ → ℂ)) (k : ℕ) :
    (2 : ℝ)⁻¹ ^ (k + 1) * kyFanDist hV h𝔑V (coordKernel k g₁) (coordKernel k g₂) ≤
      coordKyFanDist hV h𝔑V g₁ g₂ :=
  (coordKyFanDist_summable hV h𝔑V g₁ g₂).le_tsum k
    (fun j _ ↦ mul_nonneg (by positivity) (kyFanDist_nonneg hV h𝔑V _ _))

/-- `PseudoMetricSpace` structure on `BorelKernelMap 𝔑 V (ℕ → ℂ)` induced by `coordKyFanDist`. -/
@[expose, instance_reducible]
noncomputable def coordProbPseudoMetricSpace {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1) :
    PseudoMetricSpace (BorelKernelMap 𝔑 V (ℕ → ℂ)) where
  dist := coordKyFanDist hV h𝔑V
  dist_self := coordKyFanDist_self hV h𝔑V
  dist_comm := coordKyFanDist_comm hV h𝔑V
  dist_triangle := coordKyFanDist_triangle hV h𝔑V

/-- Uniform equivalence between `coordProbPseudoMetricSpace` and `probPseudoMetricSpace` on
`BorelKernelMap 𝔑 V (ℕ → ℂ)`. -/
theorem uniformContinuous_id_coordProb_to_prob {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1) :
    @UniformContinuous (BorelKernelMap 𝔑 V (ℕ → ℂ)) (BorelKernelMap 𝔑 V (ℕ → ℂ))
      (coordProbPseudoMetricSpace hV h𝔑V).toUniformSpace
      (probPseudoMetricSpace hV h𝔑V).toUniformSpace id := by
  rw [@Metric.uniformContinuous_iff _ _
    (coordProbPseudoMetricSpace hV h𝔑V) (probPseudoMetricSpace hV h𝔑V)]
  intro r hr
  obtain ⟨L, hL⟩ : ∃ L : ℕ, (2 : ℝ)⁻¹ ^ L < r / 4 :=
    exists_pow_lt_of_lt_one (by linarith) (by norm_num)
  let η₀ : ℝ := r / (4 * (L + 1 : ℝ))
  have hη₀_pos : 0 < η₀ := div_pos hr (by positivity)
  let δ : ℝ := (2 : ℝ)⁻¹ ^ (L + 1) * min η₀ (r / (2 * (L + 1 : ℝ)))
  have hδ_pos : 0 < δ :=
    mul_pos (by positivity) (lt_min hη₀_pos (div_pos hr (by positivity)))
  refine ⟨δ, hδ_pos, fun {g₁ g₂} hg ↦ ?_⟩
  change coordKyFanDist hV h𝔑V g₁ g₂ < δ at hg
  have hcoord : ∀ k ∈ Finset.range L,
      probSupTail hV h𝔑V (coordKernel k g₁) (coordKernel k g₂) η₀ ≤ r / (2 * (L + 1 : ℝ)) := by
    intro k hk
    have hk_lt : k < L := Finset.mem_range.mp hk
    have hpow_le : (2 : ℝ)⁻¹ ^ (L + 1) ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hk_lt.le 1)
    let m0 : ℝ := min η₀ (r / (2 * (L + 1 : ℝ)))
    have hkf : kyFanDist hV h𝔑V (coordKernel k g₁) (coordKernel k g₂) < m0 := by
      have h1 : (2 : ℝ)⁻¹ ^ (L + 1) * kyFanDist hV h𝔑V (coordKernel k g₁) (coordKernel k g₂) <
          (2 : ℝ)⁻¹ ^ (L + 1) * m0 :=
        (mul_le_mul_of_nonneg_right hpow_le
          (kyFanDist_nonneg hV h𝔑V _ _)).trans_lt
          ((coordKyFanDist_coord_bound hV h𝔑V g₁ g₂ k).trans_lt hg)
      exact lt_of_mul_lt_mul_left h1 (by positivity)
    exact (probSupTail_anti hV h𝔑V _ _ (min_le_left η₀ (r / (2 * (L + 1 : ℝ))))).trans
      ((probSupTail_le_of_kyFanDist_lt hV h𝔑V hkf).trans
        (min_le_right η₀ (r / (2 * (L + 1 : ℝ)))))
  have hsup_r2 : probSupTail hV h𝔑V g₁ g₂ (r / 2) ≤ r / 2 := by
    rw [probSupTail_def]
    by_cases hne : Nonempty 𝔑
    · refine ciSup_le fun η ↦ ?_
      have hsub : {v : V | r / 2 < dist (g₁ η v) (g₂ η v)} ⊆
          ⋃ k ∈ Finset.range L,
            {v : V | η₀ < dist (coordKernel k g₁ η v) (coordKernel k g₂ η v)} := by
        intro v hv
        simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, coordKernel] at hv ⊢
        by_contra! hall
        have hsplit := (seqComplexDist_summable (g₁ η v) (g₂ η v)).sum_add_tsum_nat_add L
        have hdist_eq : dist (g₁ η v) (g₂ η v) = seqComplexDist (g₁ η v) (g₂ η v) := rfl
        rw [hdist_eq, seqComplexDist_def, ← hsplit] at hv
        have hhead : ∑ l ∈ Finset.range L, (2 : ℝ)⁻¹ ^ (l + 1) *
            ratioOneAdd ‖g₁ η v l - g₂ η v l‖ ≤ ∑ _l ∈ Finset.range L, η₀ := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          calc
            (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ‖g₁ η v l - g₂ η v l‖
              ≤ 1 * ‖g₁ η v l - g₂ η v l‖ :=
                mul_le_mul (pow_le_one₀ (by positivity) (by norm_num))
                  (ratioOneAdd_le_self (norm_nonneg _))
                  (ratioOneAdd_nonneg (norm_nonneg _)) zero_le_one
            _ = dist (g₁ η v l) (g₂ η v l) := by rw [one_mul, dist_eq_norm]
            _ ≤ η₀ := hall l (Finset.mem_range.mp hl)
        have hhead' : ∑ _l ∈ Finset.range L, η₀ < r / 4 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          calc
            (L : ℝ) * (r / (4 * (L + 1 : ℝ))) < (L + 1 : ℝ) * (r / (4 * (L + 1 : ℝ))) :=
              mul_lt_mul_of_pos_right (by linarith) hη₀_pos
            _ = r / 4 := by field_simp
        have htail : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + L + 1) *
            ratioOneAdd ‖g₁ η v (k + L) - g₂ η v (k + L)‖ ≤ (2 : ℝ)⁻¹ ^ L := by
          have hs : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ L * (2 : ℝ)⁻¹ ^ (k + 1)) :=
            summable_half_pow_succ.mul_left _
          calc
            ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + L + 1) *
                ratioOneAdd ‖g₁ η v (k + L) - g₂ η v (k + L)‖
              ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ L * (2 : ℝ)⁻¹ ^ (k + 1) := by
                refine ((seqComplexDist_summable (g₁ η v) (g₂ η v)).comp_injective
                  (add_left_injective L)).tsum_le_tsum (fun k ↦ ?_) hs
                have hpow : (2 : ℝ)⁻¹ ^ (k + L + 1) = (2 : ℝ)⁻¹ ^ L * (2 : ℝ)⁻¹ ^ (k + 1) := by
                  rw [← pow_add]; ring_nf
                rw [hpow, mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_of_le_one_right (by positivity) (ratioOneAdd_le_one (norm_nonneg _)))
                  (by positivity)
            _ = (2 : ℝ)⁻¹ ^ L * ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) := tsum_mul_left
            _ = (2 : ℝ)⁻¹ ^ L := by rw [tsum_half_pow_succ, mul_one]
        linarith [hhead.trans_lt hhead', htail.trans_lt hL]
      calc
        (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V).real
            {v : V | r / 2 < dist (g₁ η v) (g₂ η v)}
          ≤ (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V).real
              (⋃ k ∈ Finset.range L,
                {v : V | η₀ < dist (coordKernel k g₁ η v) (coordKernel k g₂ η v)}) :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ k ∈ Finset.range L, (restrictToSubtype hV η.1 (h𝔑V η.1 η.2) : Measure V).real
              {v : V | η₀ < dist (coordKernel k g₁ η v) (coordKernel k g₂ η v)} :=
            measureReal_biUnion_finset_le (Finset.range L) _
        _ ≤ ∑ k ∈ Finset.range L,
              probSupTail hV h𝔑V (coordKernel k g₁) (coordKernel k g₂) η₀ :=
            Finset.sum_le_sum fun k _ ↦ probSupTail_apply_le hV h𝔑V _ _ η₀ η
        _ ≤ ∑ _k ∈ Finset.range L, r / (2 * (L + 1 : ℝ)) :=
            Finset.sum_le_sum hcoord
        _ = (L : ℝ) * (r / (2 * (L + 1 : ℝ))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (L + 1 : ℝ) * (r / (2 * (L + 1 : ℝ))) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hr.le (by positivity))
        _ = r / 2 := by field_simp
    · rw [not_nonempty_iff] at hne
      simp [(half_pos hr).le]
  have hle : kyFanDist hV h𝔑V g₁ g₂ ≤ r / 2 :=
    csInf_le (kyFanDist_set_bddBelow hV h𝔑V g₁ g₂) ⟨(half_pos hr).le, hsup_r2⟩
  exact hle.trans_lt (half_lt_self hr)

theorem uniformContinuous_id_prob_to_coordProb {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1) :
    @UniformContinuous (BorelKernelMap 𝔑 V (ℕ → ℂ)) (BorelKernelMap 𝔑 V (ℕ → ℂ))
      (probPseudoMetricSpace hV h𝔑V).toUniformSpace
      (coordProbPseudoMetricSpace hV h𝔑V).toUniformSpace id := by
  rw [@Metric.uniformContinuous_iff _ _
    (probPseudoMetricSpace hV h𝔑V) (coordProbPseudoMetricSpace hV h𝔑V)]
  intro r hr
  obtain ⟨L, hL⟩ : ∃ L : ℕ, (2 : ℝ)⁻¹ ^ L < r / 4 :=
    exists_pow_lt_of_lt_one (by linarith) (by norm_num)
  let η₀ : ℝ := r / (4 * (L + 1 : ℝ))
  have hη₀_pos : 0 < η₀ := div_pos hr (by positivity)
  let δ : ℝ := (2 : ℝ)⁻¹ ^ (L + 1) * ratioOneAdd η₀
  have hδ_pos : 0 < δ := mul_pos (by positivity) (div_pos hη₀_pos (by linarith))
  refine ⟨δ, hδ_pos, fun {g₁ g₂} hg ↦ ?_⟩
  change kyFanDist hV h𝔑V g₁ g₂ < δ at hg
  have hsup_δ : probSupTail hV h𝔑V g₁ g₂ δ ≤ δ :=
    probSupTail_le_of_kyFanDist_lt hV h𝔑V hg
  have hcoord : ∀ k ∈ Finset.range L,
      kyFanDist hV h𝔑V (coordKernel k g₁) (coordKernel k g₂) ≤ η₀ := by
    intro k hk
    have hk_lt : k < L := Finset.mem_range.mp hk
    have hpow_le : (2 : ℝ)⁻¹ ^ (L + 1) ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hk_lt.le 1)
    have hsup_k : probSupTail hV h𝔑V (coordKernel k g₁) (coordKernel k g₂) η₀ ≤ η₀ := by
      rw [probSupTail_def]
      by_cases hne : Nonempty 𝔑
      · refine ciSup_le fun η ↦ ?_
        have hsub : {v : V | η₀ < dist (coordKernel k g₁ η v) (coordKernel k g₂ η v)} ⊆
            {v : V | δ < dist (g₁ η v) (g₂ η v)} := by
          intro v hv
          simp only [mem_ofPred_eq, coordKernel, dist_eq_norm] at hv
          have h1 : (2 : ℝ)⁻¹ ^ (L + 1) * ratioOneAdd η₀ <
              (2 : ℝ)⁻¹ ^ (k + 1) * ratioOneAdd ‖g₁ η v k - g₂ η v k‖ := by
            calc
              (2 : ℝ)⁻¹ ^ (L + 1) * ratioOneAdd η₀
                ≤ (2 : ℝ)⁻¹ ^ (k + 1) * ratioOneAdd η₀ :=
                  mul_le_mul_of_nonneg_right hpow_le (ratioOneAdd_nonneg hη₀_pos.le)
              _ < (2 : ℝ)⁻¹ ^ (k + 1) * ratioOneAdd ‖g₁ η v k - g₂ η v k‖ := by
                  refine mul_lt_mul_of_pos_left ?_ (by positivity)
                  rw [ratioOneAdd_def, ratioOneAdd_def]
                  have hd1 : 0 < 1 + η₀ := by linarith
                  have hd2 : 0 < 1 + ‖g₁ η v k - g₂ η v k‖ := by
                    linarith [norm_nonneg (g₁ η v k - g₂ η v k)]
                  rw [div_lt_div_iff₀ hd1 hd2]
                  nlinarith
          exact h1.trans_le (seqComplexDist_coord_bound k)
        have hδ_le_η₀ : δ ≤ η₀ := by
          calc
            δ = (2 : ℝ)⁻¹ ^ (L + 1) * ratioOneAdd η₀ := rfl
            _ ≤ 1 * η₀ := mul_le_mul (pow_le_one₀ (by positivity) (by norm_num))
                (ratioOneAdd_le_self hη₀_pos.le) (ratioOneAdd_nonneg hη₀_pos.le) zero_le_one
            _ = η₀ := one_mul _
        exact ((measureReal_mono hsub).trans (probSupTail_apply_le hV h𝔑V g₁ g₂ δ η)).trans
          (hsup_δ.trans hδ_le_η₀)
      · rw [not_nonempty_iff] at hne
        simp [hη₀_pos.le]
    exact csInf_le (kyFanDist_set_bddBelow hV h𝔑V _ _) ⟨hη₀_pos.le, hsup_k⟩
  change coordKyFanDist hV h𝔑V g₁ g₂ < r
  unfold coordKyFanDist
  rw [← (coordKyFanDist_summable hV h𝔑V g₁ g₂).sum_add_tsum_nat_add L]
  have hhead : ∑ k ∈ Finset.range L, (2 : ℝ)⁻¹ ^ (k + 1) *
      kyFanDist hV h𝔑V (coordKernel k g₁) (coordKernel k g₂) ≤ ∑ _k ∈ Finset.range L, η₀ := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    calc
      (2 : ℝ)⁻¹ ^ (k + 1) * kyFanDist hV h𝔑V (coordKernel k g₁) (coordKernel k g₂)
        ≤ 1 * η₀ := mul_le_mul (pow_le_one₀ (by positivity) (by norm_num))
            (hcoord k hk) (kyFanDist_nonneg hV h𝔑V _ _) zero_le_one
      _ = η₀ := one_mul _
  have hhead' : ∑ _k ∈ Finset.range L, η₀ < r / 4 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc
      (L : ℝ) * (r / (4 * (L + 1 : ℝ))) < (L + 1 : ℝ) * (r / (4 * (L + 1 : ℝ))) :=
        mul_lt_mul_of_pos_right (by linarith) hη₀_pos
      _ = r / 4 := by field_simp
  have htail : ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + L + 1) *
      kyFanDist hV h𝔑V (coordKernel (j + L) g₁) (coordKernel (j + L) g₂) ≤ (2 : ℝ)⁻¹ ^ L := by
    have hs : Summable (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ L * (2 : ℝ)⁻¹ ^ (j + 1)) :=
      summable_half_pow_succ.mul_left _
    calc
      ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + L + 1) *
          kyFanDist hV h𝔑V (coordKernel (j + L) g₁) (coordKernel (j + L) g₂)
        ≤ ∑' j : ℕ, (2 : ℝ)⁻¹ ^ L * (2 : ℝ)⁻¹ ^ (j + 1) := by
          refine ((coordKyFanDist_summable hV h𝔑V g₁ g₂).comp_injective
            (add_left_injective L)).tsum_le_tsum (fun j ↦ ?_) hs
          have hpow : (2 : ℝ)⁻¹ ^ (j + L + 1) = (2 : ℝ)⁻¹ ^ L * (2 : ℝ)⁻¹ ^ (j + 1) := by
            rw [← pow_add]; ring_nf
          rw [hpow, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (by positivity) (kyFanDist_le_one hV h𝔑V _ _))
            (by positivity)
      _ = (2 : ℝ)⁻¹ ^ L * ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) := tsum_mul_left
      _ = (2 : ℝ)⁻¹ ^ L := by rw [tsum_half_pow_succ, mul_one]
  linarith [hhead.trans_lt hhead', htail.trans_lt hL]

/-! ### Theorem 2.3 (`thm:2.3`) -/

/-- For every `l : ℕ`, the finite-dimensional marginal pushforward `g ↦ π_{l*} g_*` is
uniformly continuous on `BorelKernelMap 𝔑 V (ℕ → ℂ)`. -/
theorem uniformContinuous_finProj_pushforward {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1) (l : ℕ) :
    let _ : PseudoMetricSpace (BorelKernelMap 𝔑 V (ℕ → ℂ)) := probPseudoMetricSpace hV h𝔑V
    let _ : MetricSpace (BorelMeasureMap 𝔑 (Fin l → ℂ)) := borelMeasureMapMetricSpace
    UniformContinuous (fun g : BorelKernelMap 𝔑 V (ℕ → ℂ) ↦
      finProjBorelMap l (pushforwardBorelMap hV h𝔑V g)) := by
  let instK : PseudoMetricSpace (BorelKernelMap 𝔑 V (ℕ → ℂ)) := probPseudoMetricSpace hV h𝔑V
  let instM : MetricSpace (BorelMeasureMap 𝔑 (Fin l → ℂ)) := borelMeasureMapMetricSpace
  rw [@Metric.uniformContinuous_iff _ _ instK instM.toPseudoMetricSpace]
  intro ε hε
  let ε₀ : ℝ := min (ε / 2) (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hε) (by norm_num)
  let δ : ℝ := (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ε₀
  have hδ_pos : 0 < δ := mul_pos (by positivity) (div_pos hε₀_pos (by linarith))
  refine ⟨δ, hδ_pos, fun {g₁ g₂} hg ↦ ?_⟩
  change kyFanDist hV h𝔑V g₁ g₂ < δ at hg
  have hsup_δ : probSupTail hV h𝔑V g₁ g₂ δ ≤ δ :=
    probSupTail_le_of_kyFanDist_lt hV h𝔑V hg
  have hδ_le_ε₀ : δ ≤ ε₀ := by
    calc
      δ = (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ε₀ := rfl
      _ ≤ 1 * ε₀ := mul_le_mul (pow_le_one₀ (by positivity) (by norm_num))
          (ratioOneAdd_le_self hε₀_pos.le) (ratioOneAdd_nonneg hε₀_pos.le) zero_le_one
      _ = ε₀ := one_mul _
  have hcheb : chebyshevLPDist
      (finProjBorelMap l (pushforwardBorelMap hV h𝔑V g₁))
      (finProjBorelMap l (pushforwardBorelMap hV h𝔑V g₂)) ≤ ε₀ := by
    refine chebyshevLPDist_le_of_forall _ _ hε₀_pos.le fun η ↦ ?_
    let μV := restrictToSubtype hV η.1 (h𝔑V η.1 η.2)
    have hf₁ : Measurable (fun v : V ↦ finProj l (g₁ η v)) :=
      (measurable_finProj l).comp (g₁.measurable_toFun.comp measurable_prodMk_left)
    have hf₂ : Measurable (fun v : V ↦ finProj l (g₂ η v)) :=
      (measurable_finProj l).comp (g₂.measurable_toFun.comp measurable_prodMk_left)
    have hmap1 : finProjBorelMap l (pushforwardBorelMap hV h𝔑V g₁) η =
        μV.map (fun v : V ↦ finProj l (g₁ η v)) := by
      ext A hA
      have hg1 : Measurable (fun v : V ↦ g₁ η v) := g₁.measurable_toFun.comp measurable_prodMk_left
      rw [finProjBorelMap_apply, pushforwardBorelMap_apply, finProjMeasure_def,
        pushforwardMap_def,
        ProbabilityMeasure.map_apply' _ (measurable_finProj l).aemeasurable hA,
        ProbabilityMeasure.map_apply' _ hg1.aemeasurable ((measurable_finProj l) hA),
        ProbabilityMeasure.map_apply' _ hf₁.aemeasurable hA]
      rfl
    have hmap2 : finProjBorelMap l (pushforwardBorelMap hV h𝔑V g₂) η =
        μV.map (fun v : V ↦ finProj l (g₂ η v)) := by
      ext A hA
      have hg2 : Measurable (fun v : V ↦ g₂ η v) := g₂.measurable_toFun.comp measurable_prodMk_left
      rw [finProjBorelMap_apply, pushforwardBorelMap_apply, finProjMeasure_def,
        pushforwardMap_def,
        ProbabilityMeasure.map_apply' _ (measurable_finProj l).aemeasurable hA,
        ProbabilityMeasure.map_apply' _ hg2.aemeasurable ((measurable_finProj l) hA),
        ProbabilityMeasure.map_apply' _ hf₂.aemeasurable hA]
      rfl
    rw [hmap1, hmap2]
    refine levyProkhorovDist_map_le_of_measure_dist_gt_le μV hf₁ hf₂ hε₀_pos.le ?_
    have hsub : {v : V | ε₀ < dist (finProj l (g₁ η v)) (finProj l (g₂ η v))} ⊆
        {v : V | δ < dist (g₁ η v) (g₂ η v)} := by
      intro v hv
      simp only [mem_ofPred_eq] at hv
      have hex : ∃ i : Fin l, ε₀ < dist (finProj l (g₁ η v) i) (finProj l (g₂ η v) i) := by
        by_contra! hall
        have hle : dist (finProj l (g₁ η v)) (finProj l (g₂ η v)) ≤ ε₀ :=
          (dist_pi_le_iff hε₀_pos.le).mpr hall
        linarith
      obtain ⟨i, hi⟩ := hex
      simp only [finProj_apply, dist_eq_norm] at hi
      have hipow : (2 : ℝ)⁻¹ ^ (l + 1) ≤ (2 : ℝ)⁻¹ ^ (i.1 + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right i.2.le 1)
      have h1 : δ < (2 : ℝ)⁻¹ ^ (i.1 + 1) * ratioOneAdd ‖g₁ η v i.1 - g₂ η v i.1‖ := by
        calc
          δ = (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ε₀ := rfl
          _ ≤ (2 : ℝ)⁻¹ ^ (i.1 + 1) * ratioOneAdd ε₀ :=
              mul_le_mul_of_nonneg_right hipow (ratioOneAdd_nonneg hε₀_pos.le)
          _ < (2 : ℝ)⁻¹ ^ (i.1 + 1) * ratioOneAdd ‖g₁ η v i.1 - g₂ η v i.1‖ := by
              refine mul_lt_mul_of_pos_left ?_ (by positivity)
              rw [ratioOneAdd_def, ratioOneAdd_def]
              have hd1 : 0 < 1 + ε₀ := by linarith
              have hd2 : 0 < 1 + ‖g₁ η v i.1 - g₂ η v i.1‖ := by
                linarith [norm_nonneg (g₁ η v i.1 - g₂ η v i.1)]
              rw [div_lt_div_iff₀ hd1 hd2]
              nlinarith
      exact h1.trans_le (seqComplexDist_coord_bound i.1)
    exact ((measureReal_mono hsub).trans (probSupTail_apply_le hV h𝔑V g₁ g₂ δ η)).trans
      (hsup_δ.trans hδ_le_ε₀)
  exact hcheb.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))

/-- **Theorem 2.3 (`thm:2.3`)**: For a compact set $\widetilde{\mathfrak{N}} \subset
\mathfrak{M}_1(\mathbb{C}^{\mathbb{N}})$, the correspondence $g \mapsto g_*$ defines a
uniformly continuous map from $\mathscr{B}_{\widetilde{\mathfrak{N}}}(\mathfrak{N} \times V,
\mathbb{C}^{\mathbb{N}})$ (endowed with `probPseudoMetricSpace`) to
$\mathscr{B}(\mathfrak{N}, \widetilde{\mathfrak{N}})$ (endowed with `chebyshevLPDist`). -/
theorem thm2_3_uniformContinuous {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {K : Set (ProbabilityMeasure (ℕ → ℂ))} (hK : IsCompact K) :
    let _ : PseudoMetricSpace (BorelKernelMap 𝔑 V (ℕ → ℂ)) := probPseudoMetricSpace hV h𝔑V
    let _ : MetricSpace (BorelMeasureMap 𝔑 (ℕ → ℂ)) := borelMeasureMapMetricSpace
    UniformContinuous (fun g : BorelTargetKernelMap hV h𝔑V K ↦
      (⟨pushforwardBorelMap hV h𝔑V g.1, g.2⟩ : BorelTargetMeasureMap 𝔑 K)) := by
  let instK : PseudoMetricSpace (BorelKernelMap 𝔑 V (ℕ → ℂ)) := probPseudoMetricSpace hV h𝔑V
  let instSub : PseudoMetricSpace (BorelTargetKernelMap hV h𝔑V K) :=
    PseudoMetricSpace.induced Subtype.val instK
  let F : BorelTargetKernelMap hV h𝔑V K → BorelTargetMeasureMap 𝔑 K :=
    fun g ↦ ⟨pushforwardBorelMap hV h𝔑V g.1, g.2⟩
  refine @uniformContinuous_of_finProj_borel _ instSub _ _ _ _ _ hK F fun l ↦ ?_
  let instMl : MetricSpace (BorelMeasureMap 𝔑 (Fin l → ℂ)) := borelMeasureMapMetricSpace
  exact @UniformContinuous.comp _ _ _ instSub.toUniformSpace instK.toUniformSpace
    instMl.toUniformSpace _ _
    (uniformContinuous_finProj_pushforward hV h𝔑V l)
    (@uniformContinuous_subtype_val (BorelKernelMap 𝔑 V (ℕ → ℂ)) _ instK.toUniformSpace)

/-- **Theorem 2.3 (`thm:2.3`, coordinatewise metric formulation)**: Uniform continuity of
`g ↦ g_*` when $\mathscr{B}_{\widetilde{\mathfrak{N}}}(\mathfrak{N} \times V,
\mathbb{C}^{\mathbb{N}})$ is endowed with the coordinatewise convergence in probability metric
`coordProbPseudoMetricSpace` (Section 2, line 247). -/
theorem thm2_3_uniformContinuous_coord {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} {V : Set W} (hV : MeasurableSet V)
    (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    {K : Set (ProbabilityMeasure (ℕ → ℂ))} (hK : IsCompact K) :
    let _ : PseudoMetricSpace (BorelKernelMap 𝔑 V (ℕ → ℂ)) :=
      coordProbPseudoMetricSpace hV h𝔑V
    let _ : MetricSpace (BorelMeasureMap 𝔑 (ℕ → ℂ)) := borelMeasureMapMetricSpace
    UniformContinuous (fun g : BorelTargetKernelMap hV h𝔑V K ↦
      (⟨pushforwardBorelMap hV h𝔑V g.1, g.2⟩ : BorelTargetMeasureMap 𝔑 K)) := by
  let instCoord : PseudoMetricSpace (BorelKernelMap 𝔑 V (ℕ → ℂ)) :=
    coordProbPseudoMetricSpace hV h𝔑V
  let instProb : PseudoMetricSpace (BorelKernelMap 𝔑 V (ℕ → ℂ)) :=
    probPseudoMetricSpace hV h𝔑V
  let instBM : MetricSpace (BorelMeasureMap 𝔑 (ℕ → ℂ)) := borelMeasureMapMetricSpace
  let instSubCoord : PseudoMetricSpace (BorelTargetKernelMap hV h𝔑V K) :=
    PseudoMetricSpace.induced Subtype.val instCoord
  let instSubProb : PseudoMetricSpace (BorelTargetKernelMap hV h𝔑V K) :=
    PseudoMetricSpace.induced Subtype.val instProb
  let instSubBM : PseudoMetricSpace (BorelTargetMeasureMap 𝔑 K) :=
    PseudoMetricSpace.induced Subtype.val instBM.toPseudoMetricSpace
  have hid : @UniformContinuous (BorelTargetKernelMap hV h𝔑V K)
      (BorelTargetKernelMap hV h𝔑V K)
      instSubCoord.toUniformSpace instSubProb.toUniformSpace id := by
    rw [@Metric.uniformContinuous_iff _ _ instSubCoord instSubProb]
    intro r hr
    obtain ⟨δ, hδ, hstep⟩ :=
      (@Metric.uniformContinuous_iff _ _ instCoord instProb).mp
        (uniformContinuous_id_coordProb_to_prob hV h𝔑V) r hr
    exact ⟨δ, hδ, fun {g₁ g₂} hg ↦ hstep hg⟩
  exact @UniformContinuous.comp _ _ _ instSubCoord.toUniformSpace instSubProb.toUniformSpace
    instSubBM.toUniformSpace _ _
    (thm2_3_uniformContinuous hV h𝔑V hK) hid

end Papers.arxiv_2512_24441
