module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William De Deyn, Michael Herty, Giovanni
   Samaey, "Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based
   Optimization", arXiv:2511.21466 (v3), https://arxiv.org/abs/2511.21466. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21466.BarronNeuralNet

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Barron Space and the Barron Norm

This module formalizes the Barron norm and Barron space from Section 2 of De Deyn, Herty, and
Samaey, *Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based Optimization*
(`arXiv:2511.21466v3`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Barron norm and Barron space**: single-neuron cost `neuronBarronCost`, support supremum
   `barronMeasureCostENN` / `barronMeasureCost`, domain Barron norm `barronENormOn` /
   `barronNormOn`, membership predicate `MemBarronOn`, scale invariance, definiteness,
   homogeneity, triangle inequality, and finite-network membership.
2. **Closed unit cube $[0, 1]^d$**: `unitCube` and elementary coordinate bounds.

The Fourier representation upper bound on $[0, 1]^d$ lives in
`Papers.«arxiv-2511.21466».BarronFourierSynthesis` and
`Papers.«arxiv-2511.21466».BarronFourierBound`.

## Main declarations

* `neuronBarronCost`, `barronMeasureCostENN`, `barronMeasureCost`, `RepresentsOn`,
  `barronENormOn`, `barronNormOn`, `MemBarronOn`, `memBarronOn_iff`,
  `eqOn_zero_of_barronNormOn_eq_zero`, `barronNormOn_smul`, `barronNormOn_add_le`,
  `barronNormOn_finset_sum_le`, `memBarronOn_scaledTwoLayerNet`, `memBarronOn_twoLayerNet`.
* `unitCube`, `mem_unitCube`, `zero_mem_unitCube`, `unitCube_abs_le_one`.

## Source correspondence

* `main.tex`:
  * Section 2, `\eqref{intro:barron_norm}`: `neuronBarronCost`, `barronMeasureCostENN`,
    `barronMeasureCost`, `RepresentsOn`, `barronENormOn`, `barronNormOn`, `MemBarronOn`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2511_21466

/-! ### 1. The Barron Space and Barron Norm -/

section BarronNorm

/-- Single-neuron Barron cost $|c| (\|\bm{w}\|_1 + |b|)$ for $\theta = (\bm{w}, b, c)$. -/
def neuronBarronCost {d : ℕ} (θ : ParamSpace d) : ℝ :=
  |paramC θ| * ((∑ j : Fin d, |(paramW θ).ofLp j|) + |paramB θ|)

theorem neuronBarronCost_def {d : ℕ} (θ : ParamSpace d) :
    neuronBarronCost θ = |paramC θ| * ((∑ j : Fin d, |(paramW θ).ofLp j|) + |paramB θ|) := rfl

@[simp, grind =] theorem neuronBarronCost_paramMk {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) (b c : ℝ) :
    neuronBarronCost (paramMk w b c) = |c| * ((∑ j : Fin d, |w.ofLp j|) + |b|) := by
  simp [neuronBarronCost_def]

@[simp] theorem neuronBarronCost_zero (d : ℕ) : neuronBarronCost (0 : ParamSpace d) = 0 := by
  simp [neuronBarronCost_def]

theorem neuronBarronCost_nonneg {d : ℕ} (θ : ParamSpace d) : 0 ≤ neuronBarronCost θ :=
  mul_nonneg (abs_nonneg _)
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _))

@[fun_prop] theorem continuous_neuronBarronCost (d : ℕ) :
    Continuous (neuronBarronCost (d := d)) := by
  rw [show neuronBarronCost (d := d) =
    fun θ ↦ |paramC θ| * ((∑ j : Fin d, |(paramW θ).ofLp j|) + |paramB θ|) from rfl]
  refine (continuous_abs.comp (continuous_paramC d)).mul
    ((continuous_finsetSum Finset.univ fun j _ ↦ ?_).add
      (continuous_abs.comp (continuous_paramB d)))
  exact continuous_abs.comp ((continuous_apply j).comp
    ((PiLp.continuous_ofLp 2 _).comp (continuous_paramW d)))

theorem neuronEval_relu_scale {d : ℕ} {α : ℝ} (hα : 0 < α)
    (w : EuclideanSpace ℝ (Fin d)) (b c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    neuronEval Real.relu (paramMk (α⁻¹ • w) (α⁻¹ * b) (α * c)) x =
      neuronEval Real.relu (paramMk w b c) x := by
  simp only [neuronEval_paramMk, real_inner_smul_left]
  rw [show α⁻¹ * ⟪w, x⟫ + α⁻¹ * b = α⁻¹ * (⟪w, x⟫ + b) by ring,
    Real.relu_smul_of_nonneg (inv_nonneg.mpr hα.le),
    show (α * c) * (α⁻¹ * Real.relu (⟪w, x⟫ + b)) =
      (α * α⁻¹) * (c * Real.relu (⟪w, x⟫ + b)) by ring,
    mul_inv_cancel₀ hα.ne', one_mul]

theorem neuronBarronCost_scale {d : ℕ} {α : ℝ} (hα : 0 < α)
    (w : EuclideanSpace ℝ (Fin d)) (b c : ℝ) :
    neuronBarronCost (paramMk (α⁻¹ • w) (α⁻¹ * b) (α * c)) =
      neuronBarronCost (paramMk w b c) := by
  simp only [neuronBarronCost_paramMk, PiLp.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos hα, abs_of_pos (inv_pos.mpr hα), ← Finset.mul_sum]
  rw [show (α⁻¹ * ∑ j : Fin d, |w.ofLp j|) + α⁻¹ * |b| =
      α⁻¹ * ((∑ j : Fin d, |w.ofLp j|) + |b|) by ring,
    show α * |c| * (α⁻¹ * ((∑ j : Fin d, |w.ofLp j|) + |b|)) =
      (α * α⁻¹) * (|c| * ((∑ j : Fin d, |w.ofLp j|) + |b|)) by ring,
    mul_inv_cancel₀ hα.ne', one_mul]

theorem abs_neuronEval_relu_le_one_add_sum_mul_cost {d : ℕ} (θ : ParamSpace d)
    (x : EuclideanSpace ℝ (Fin d)) :
    |neuronEval Real.relu θ x| ≤ (1 + ∑ j : Fin d, |x.ofLp j|) * neuronBarronCost θ := by
  rw [neuronEval_def, neuronBarronCost_def, abs_mul]
  have hx0 : 0 ≤ ∑ j : Fin d, |x.ofLp j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hw0 : 0 ≤ ∑ j : Fin d, |(paramW θ).ofLp j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hinner :
      |⟪paramW θ, x⟫| ≤ (∑ j : Fin d, |(paramW θ).ofLp j|) * (∑ j : Fin d, |x.ofLp j|) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
    calc |∑ j : Fin d, x.ofLp j * (paramW θ).ofLp j|
        ≤ ∑ j : Fin d, |(paramW θ).ofLp j| * |x.ofLp j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, mul_comm])
      _ ≤ (∑ j : Fin d, |(paramW θ).ofLp j|) * (∑ k : Fin d, |x.ofLp k|) :=
          (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun k : Fin d ↦ |x.ofLp k|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)) (abs_nonneg _)).trans_eq
            (Finset.sum_mul _ _ _).symm
  have hrelu : |Real.relu (⟪paramW θ, x⟫ + paramB θ)| ≤
      (1 + ∑ j : Fin d, |x.ofLp j|) * ((∑ j : Fin d, |(paramW θ).ofLp j|) + |paramB θ|) := by
    rw [abs_of_nonneg (Real.relu_nonneg _)]
    calc Real.relu (⟪paramW θ, x⟫ + paramB θ)
        ≤ |⟪paramW θ, x⟫| + |paramB θ| := (Real.relu_le_abs _).trans (abs_add_le _ _)
      _ ≤ (1 + ∑ j : Fin d, |x.ofLp j|) * ((∑ j : Fin d, |(paramW θ).ofLp j|) + |paramB θ|) := by
          nlinarith [abs_nonneg (paramB θ)]
  nlinarith [abs_nonneg (paramC θ)]

theorem neuronEval_relu_eq_zero_of_cost_eq_zero {d : ℕ} {θ : ParamSpace d}
    (h : neuronBarronCost θ = 0) (x : EuclideanSpace ℝ (Fin d)) :
    neuronEval Real.relu θ x = 0 := by
  have habs := abs_neuronEval_relu_le_one_add_sum_mul_cost θ x
  rw [h, mul_zero] at habs; exact abs_nonpos_iff.mp habs

/-- Extended-real support supremum $\sup_{\theta \in \mathrm{supp}(\mu)}
|c|(\|\bm{w}\|_1 + |b|)$ for $\mu \in \mathcal{P}_2(\mathbb{R}^{d+2})$. -/
def barronMeasureCostENN {d : ℕ} (μ : TauCeti.WassersteinSpace 2 (ParamSpace d)) : ℝ≥0∞ :=
  sSup ((fun θ : ParamSpace d ↦ ENNReal.ofReal (neuronBarronCost θ)) ''
    ((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)).support)

theorem barronMeasureCostENN_def {d : ℕ} (μ : TauCeti.WassersteinSpace 2 (ParamSpace d)) :
    barronMeasureCostENN μ =
      sSup ((fun θ : ParamSpace d ↦ ENNReal.ofReal (neuronBarronCost θ)) ''
        ((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)).support) := rfl

/-- Real-valued support supremum of `neuronBarronCost` on `supp(μ)` (taking value `0` if
unbounded, guarded by `barronMeasureCostENN μ ≠ ⊤`). -/
def barronMeasureCost {d : ℕ} (μ : TauCeti.WassersteinSpace 2 (ParamSpace d)) : ℝ :=
  (barronMeasureCostENN μ).toReal

theorem barronMeasureCost_def {d : ℕ} (μ : TauCeti.WassersteinSpace 2 (ParamSpace d)) :
    barronMeasureCost μ = (barronMeasureCostENN μ).toReal := rfl

theorem barronMeasureCost_nonneg {d : ℕ} (μ : TauCeti.WassersteinSpace 2 (ParamSpace d)) :
    0 ≤ barronMeasureCost μ := ENNReal.toReal_nonneg

theorem barronMeasureCostENN_le_of_forall_support {d : ℕ}
    {μ : TauCeti.WassersteinSpace 2 (ParamSpace d)} {B : ℝ}
    (hB : ∀ θ ∈ ((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)).support,
      neuronBarronCost θ ≤ B) :
    barronMeasureCostENN μ ≤ ENNReal.ofReal B := by
  rw [barronMeasureCostENN_def]; refine sSup_le ?_
  rintro _ ⟨θ, hθ, rfl⟩; exact ENNReal.ofReal_le_ofReal (hB θ hθ)

theorem neuronBarronCost_le_barronMeasureCost {d : ℕ}
    {μ : TauCeti.WassersteinSpace 2 (ParamSpace d)} (hfin : barronMeasureCostENN μ ≠ ⊤)
    {θ : ParamSpace d}
    (hθ : θ ∈ ((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)).support) :
    neuronBarronCost θ ≤ barronMeasureCost μ := by
  rw [barronMeasureCost_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (le_sSup ⟨θ, hθ, rfl⟩)

/-- Exact support characterization of `MeasureTheory.empiricalMeasureP2 hM θs`:
its support is `Set.range θs`. -/
theorem support_empiricalMeasureP2 {d M : ℕ} (hM : 0 < M) (θs : Fin M → ParamSpace d) :
    ((MeasureTheory.empiricalMeasureP2 hM θs : ProbabilityMeasure (ParamSpace d)) :
      Measure (ParamSpace d)).support = Set.range θs := by
  classical
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.1 hM
  rw [MeasureTheory.empiricalMeasureP2_toMeasure]
  refine Set.Subset.antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed (Set.finite_range θs).isClosed ?_
    filter_upwards [MeasureTheory.finiteProbMeasure_ae_mem_image θs _] with θ hmem
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨m, _, rfl⟩; exact ⟨m, rfl⟩
  · rintro _ ⟨m, rfl⟩
    rw [Measure.mem_support_iff_forall]; intro U hU
    rw [MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    have hpos : 0 < ENNReal.ofReal ((Fintype.card (Fin M) : ℝ)⁻¹) * U.indicator 1 (θs m) := by
      rw [Set.indicator_of_mem (mem_of_mem_nhds hU), Pi.one_apply, mul_one,
        Fintype.card_fin, ENNReal.ofReal_pos]; positivity
    exact hpos.trans_le (Finset.single_le_sum
      (f := fun i : Fin M ↦ ENNReal.ofReal (↑(Fintype.card (Fin M)))⁻¹ * U.indicator 1 (θs i))
      (fun _ _ ↦ bot_le) (Finset.mem_univ m))

/-- `μ` represents `g` on `X` with activation `σ` if `meanFieldNet σ μ x = g x` for `x ∈ X`. -/
def RepresentsOn {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ → ℝ)
    (μ : TauCeti.WassersteinSpace 2 (ParamSpace d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x ∈ X, meanFieldNet σ μ x = g x

theorem representsOn_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ → ℝ)
    (μ : TauCeti.WassersteinSpace 2 (ParamSpace d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    RepresentsOn X σ μ g = (∀ x ∈ X, meanFieldNet σ μ x = g x) := rfl

@[simp, grind =] theorem representsOn_iff {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ → ℝ)
    (μ : TauCeti.WassersteinSpace 2 (ParamSpace d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    RepresentsOn X σ μ g ↔ ∀ x ∈ X, meanFieldNet σ μ x = g x := Iff.rfl

/-- Extended-real Barron norm $\|g\|_{\mathcal{B}} = \inf_\mu \sup_{\theta \in \mathrm{supp}(\mu)}
|c|(\|\bm{w}\|_1 + |b|)$ on `X` over $\mu \in \mathcal{P}_2(\mathbb{R}^{d+2})$. -/
def barronENormOn {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  sInf (barronMeasureCostENN '' {μ | RepresentsOn X Real.relu μ g})

theorem barronENormOn_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    barronENormOn X g = sInf (barronMeasureCostENN '' {μ | RepresentsOn X Real.relu μ g}) := rfl

/-- Real-valued Barron norm $\|g\|_{\mathcal{B}}$ on `X` (taking value `0` outside Barron space,
guarded by `MemBarronOn X g`). -/
def barronNormOn {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (barronENormOn X g).toReal

theorem barronNormOn_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : barronNormOn X g = (barronENormOn X g).toReal := rfl

/-- Membership in the Barron space $\mathcal{B}(X)$: `g` admits a representing measure
$\mu \in \mathcal{P}_2(\mathbb{R}^{d+2})$ with bounded support cost. -/
def MemBarronOn {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  barronENormOn X g ≠ ⊤

theorem memBarronOn_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : MemBarronOn X g = (barronENormOn X g ≠ ⊤) := rfl

theorem memBarronOn_iff {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    MemBarronOn X g ↔
      ∃ μ : TauCeti.WassersteinSpace 2 (ParamSpace d),
        RepresentsOn X Real.relu μ g ∧
          BddAbove (neuronBarronCost ''
            ((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)).support) := by
  rw [memBarronOn_def, barronENormOn_def]
  constructor
  · intro hne
    rcases sInf_lt_iff.mp (lt_top_iff_ne_top.mpr hne) with ⟨_, ⟨μ, hrep, rfl⟩, hμlt⟩
    exact ⟨μ, hrep, ⟨barronMeasureCost μ, by
      rintro _ ⟨θ, hθ, rfl⟩; exact neuronBarronCost_le_barronMeasureCost hμlt.ne hθ⟩⟩
  · rintro ⟨μ, hrep, ⟨B, hB⟩⟩
    have hμfin : barronMeasureCostENN μ ≠ ⊤ :=
      ((barronMeasureCostENN_le_of_forall_support
        fun θ hθ ↦ hB ⟨θ, hθ, rfl⟩).trans_lt ENNReal.ofReal_lt_top).ne
    exact ((sInf_le (Set.mem_image_of_mem _ hrep)).trans_lt (lt_top_iff_ne_top.mpr hμfin)).ne

theorem barronNormOn_nonneg {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ barronNormOn X g := ENNReal.toReal_nonneg

theorem barronENormOn_congr {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} (h : Set.EqOn g₁ g₂ X) :
    barronENormOn X g₁ = barronENormOn X g₂ := by
  have hset : {μ | RepresentsOn X Real.relu μ g₁} = {μ | RepresentsOn X Real.relu μ g₂} := by
    ext μ; simp only [Set.mem_ofPred_eq, representsOn_iff]
    exact ⟨fun h₁ x hx ↦ (h₁ x hx).trans (h hx), fun h₂ x hx ↦ (h₂ x hx).trans (h hx).symm⟩
  rw [barronENormOn_def, barronENormOn_def, hset]

theorem barronNormOn_congr {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} (h : Set.EqOn g₁ g₂ X) :
    barronNormOn X g₁ = barronNormOn X g₂ := by
  rw [barronNormOn_def, barronNormOn_def, barronENormOn_congr h]

theorem barronENormOn_le_of_representsOn {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {μ : TauCeti.WassersteinSpace 2 (ParamSpace d)}
    (hrep : RepresentsOn X Real.relu μ g) {B : ℝ}
    (hB : ∀ θ ∈ ((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)).support,
      neuronBarronCost θ ≤ B) :
    barronENormOn X g ≤ ENNReal.ofReal B :=
  (sInf_le (Set.mem_image_of_mem _ hrep)).trans (barronMeasureCostENN_le_of_forall_support hB)

theorem barronNormOn_le_of_representsOn {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {μ : TauCeti.WassersteinSpace 2 (ParamSpace d)}
    (hrep : RepresentsOn X Real.relu μ g) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ θ ∈ ((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)).support,
      neuronBarronCost θ ≤ B) :
    barronNormOn X g ≤ B :=
  ENNReal.toReal_le_of_le_ofReal hB0 (barronENormOn_le_of_representsOn hrep hB)

theorem memBarronOn_of_representsOn {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {μ : TauCeti.WassersteinSpace 2 (ParamSpace d)}
    (hrep : RepresentsOn X Real.relu μ g) {B : ℝ}
    (hB : ∀ θ ∈ ((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)).support,
      neuronBarronCost θ ≤ B) :
    MemBarronOn X g :=
  ((barronENormOn_le_of_representsOn hrep hB).trans_lt ENNReal.ofReal_lt_top).ne

@[simp] theorem barronENormOn_zero {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    barronENormOn X 0 = 0 := by
  refine le_antisymm ?_ bot_le
  rw [← ENNReal.ofReal_zero]
  refine barronENormOn_le_of_representsOn
    (μ := MeasureTheory.empiricalMeasureP2 zero_lt_one (fun _ : Fin 1 ↦ paramMk 0 0 0)) ?_ ?_
  · intro x _
    rw [← scaledTwoLayerNet_eq_meanFieldNet_empiricalMeasureP2 zero_lt_one Real.relu
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) x, scaledTwoLayerNet_def]; simp
  · intro θ hθ; rw [support_empiricalMeasureP2 zero_lt_one] at hθ; rcases hθ with ⟨_, rfl⟩; simp

@[simp] theorem barronNormOn_zero {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    barronNormOn X 0 = 0 := by simp [barronNormOn_def]

@[simp] theorem memBarronOn_zero {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    MemBarronOn X 0 := by simp [MemBarronOn]

private lemma ennreal_le_mul_of_inv_mul_le {a b r : ℝ≥0∞} (hr0 : r ≠ 0) (hrt : r ≠ ⊤)
    (h : r⁻¹ * a ≤ b) : a ≤ r * b := by
  calc a = (r * r⁻¹) * a := by rw [ENNReal.mul_inv_cancel hr0 hrt, one_mul]
    _ = r * (r⁻¹ * a) := mul_assoc _ _ _
    _ ≤ r * b := mul_le_mul_of_nonneg_left h bot_le

theorem abs_le_one_add_sum_mul_barronNormOn {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemBarronOn X g)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    |g x| ≤ (1 + ∑ j : Fin d, |x.ofLp j|) * barronNormOn X g := by
  have hsum0 : 0 ≤ ∑ j : Fin d, |x.ofLp j| :=
    Finset.sum_nonneg (s := Finset.univ) (f := fun j : Fin d ↦ |x.ofLp j|)
      (fun _ _ ↦ abs_nonneg _)
  have hx0 : 0 ≤ 1 + ∑ j : Fin d, |x.ofLp j| := add_nonneg zero_le_one hsum0
  have hx_pos : 0 < ENNReal.ofReal (1 + ∑ j : Fin d, |x.ofLp j|) :=
    ENNReal.ofReal_pos.mpr (by linarith)
  have h1 : ENNReal.ofReal |g x| ≤
      ENNReal.ofReal (1 + ∑ j : Fin d, |x.ofLp j|) * barronENormOn X g := by
    refine ennreal_le_mul_of_inv_mul_le hx_pos.ne' ENNReal.ofReal_ne_top ?_
    rw [barronENormOn_def]
    refine le_sInf (s := barronMeasureCostENN '' {μ | RepresentsOn X Real.relu μ g}) ?_
    rintro _ ⟨μ, hrep, rfl⟩
    by_cases hμfin : barronMeasureCostENN μ = ⊤
    · rw [hμfin]; exact le_top
    · rw [← ENNReal.ofReal_toReal hμfin, ← barronMeasureCost_def]
      refine (ENNReal.inv_mul_le_iff hx_pos.ne' ENNReal.ofReal_ne_top).mpr ?_
      rw [← ENNReal.ofReal_mul hx0]; refine ENNReal.ofReal_le_ofReal ?_
      rw [← hrep x hx, meanFieldNet_def]
      calc |∫ θ, neuronEval Real.relu θ x
              ∂((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d))|
          ≤ ∫ θ, |neuronEval Real.relu θ x|
              ∂((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)) := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun θ ↦ neuronEval Real.relu θ x)
        _ ≤ ∫ _, (1 + ∑ j : Fin d, |x.ofLp j|) * barronMeasureCost μ
              ∂((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)) := by
            refine integral_mono_ae (integrable_neuronEval_relu μ x).abs (integrable_const _) ?_
            filter_upwards [Measure.support_mem_ae] with θ hθ
            exact (abs_neuronEval_relu_le_one_add_sum_mul_cost θ x).trans
              (mul_le_mul_of_nonneg_left (neuronBarronCost_le_barronMeasureCost hμfin hθ) hx0)
        _ = (1 + ∑ j : Fin d, |x.ofLp j|) * barronMeasureCost μ := by
            rw [integral_const, probReal_univ, one_smul]
  rw [← ENNReal.ofReal_toReal hg, ← ENNReal.ofReal_mul hx0] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hx0 (barronNormOn_nonneg X g))).mp h1

theorem eqOn_zero_of_barronNormOn_eq_zero {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemBarronOn X g) (h0 : barronNormOn X g = 0) :
    Set.EqOn g 0 X := by
  intro x hx
  have habs := abs_le_one_add_sum_mul_barronNormOn hg hx
  rw [h0, mul_zero] at habs; exact abs_nonpos_iff.mp habs

private def scaleOutputMap (d : ℕ) (α : ℝ) (θ : ParamSpace d) : ParamSpace d :=
  paramMk (paramW θ) (paramB θ) (α * paramC θ)

private lemma lipschitzWith_scaleOutputMap (d : ℕ) (α : ℝ) :
    LipschitzWith (max 1 |α|).toNNReal (scaleOutputMap d α) := by
  have hmax : 0 ≤ max 1 |α| := le_trans zero_le_one (le_max_left 1 |α|)
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hmax]
  have hsub : scaleOutputMap d α θ₁ - scaleOutputMap d α θ₂ =
      paramMk (paramW (θ₁ - θ₂)) (paramB (θ₁ - θ₂)) (α * paramC (θ₁ - θ₂)) := by
    rw [← paramMk_paramW_paramB_paramC (scaleOutputMap d α θ₁ - scaleOutputMap d α θ₂)]
    simp only [scaleOutputMap, paramW_sub, paramB_sub, paramC_sub,
      paramW_paramMk, paramB_paramMk, paramC_paramMk, mul_sub]
  have hnorm := norm_sq_param_eq (θ₁ - θ₂)
  have hsq : ‖scaleOutputMap d α θ₁ - scaleOutputMap d α θ₂‖ ^ 2 ≤
      (max 1 |α| * ‖θ₁ - θ₂‖) ^ 2 := by
    rw [hsub, paramNormSq_eq, mul_pow, mul_pow, hnorm, ← sq_abs α, ← sq_abs (paramC (θ₁ - θ₂))]
    have h1 : (1 : ℝ) ≤ (max 1 |α|) ^ 2 := by
      have : (1 : ℝ) ≤ max 1 |α| := le_max_left 1 |α|; nlinarith
    have h2 : |α| ^ 2 ≤ (max 1 |α|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg α) (le_max_right 1 |α|) 2
    nlinarith [sq_nonneg ‖paramW (θ₁ - θ₂)‖, sq_nonneg (paramB (θ₁ - θ₂)),
      sq_nonneg |paramC (θ₁ - θ₂)|]
  nlinarith [norm_nonneg (scaleOutputMap d α θ₁ - scaleOutputMap d α θ₂),
    mul_nonneg hmax (norm_nonneg (θ₁ - θ₂))]

private def pushScaleOutput {d : ℕ} (α : ℝ)
    (μ : TauCeti.WassersteinSpace 2 (ParamSpace d)) :
    TauCeti.WassersteinSpace 2 (ParamSpace d) :=
  let m₀ : Measure (ParamSpace d) := (μ : ProbabilityMeasure (ParamSpace d))
  have hmeas : Measurable (scaleOutputMap d α) :=
    (lipschitzWith_scaleOutputMap d α).continuous.measurable
  TauCeti.WassersteinSpace.mk
    ⟨m₀.map (scaleOutputMap d α),
      (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance⟩
    (μ.hasFiniteMoment.map (fun _ ↦ measurable_edist_right) hmeas
      (lipschitzWith_scaleOutputMap d α))

private lemma pushScaleOutput_toMeasure {d : ℕ} (α : ℝ)
    (μ : TauCeti.WassersteinSpace 2 (ParamSpace d)) :
    ((pushScaleOutput α μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)) =
      ((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)).map
        (scaleOutputMap d α) :=
  (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (ProbabilityMeasure.coe_mk _ _)

private lemma meanFieldNet_pushScaleOutput {d : ℕ} (α : ℝ)
    (μ : TauCeti.WassersteinSpace 2 (ParamSpace d)) (x : EuclideanSpace ℝ (Fin d)) :
    meanFieldNet Real.relu (pushScaleOutput α μ) x = α * meanFieldNet Real.relu μ x := by
  have hmeas : Measurable (scaleOutputMap d α) :=
    (lipschitzWith_scaleOutputMap d α).continuous.measurable
  have hint := integrable_neuronEval_relu (pushScaleOutput α μ) x
  rw [pushScaleOutput_toMeasure] at hint
  rw [meanFieldNet_def, pushScaleOutput_toMeasure,
    integral_map hmeas.aemeasurable hint.aestronglyMeasurable]
  simp only [neuronEval_def, scaleOutputMap, paramW_paramMk, paramB_paramMk, paramC_paramMk,
    mul_assoc]
  rw [integral_const_mul]; rfl

private lemma support_pushScaleOutput_subset_bound {d : ℕ} (α : ℝ)
    {μ : TauCeti.WassersteinSpace 2 (ParamSpace d)} (hfin : barronMeasureCostENN μ ≠ ⊤) :
    ∀ θ ∈ ((pushScaleOutput α μ : ProbabilityMeasure (ParamSpace d)) :
      Measure (ParamSpace d)).support, neuronBarronCost θ ≤ |α| * barronMeasureCost μ := by
  have hmeas : Measurable (scaleOutputMap d α) :=
    (lipschitzWith_scaleOutputMap d α).continuous.measurable
  have hsub : ((pushScaleOutput α μ : ProbabilityMeasure (ParamSpace d)) :
      Measure (ParamSpace d)).support ⊆
      closure (scaleOutputMap d α ''
        ((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)).support) := by
    refine Measure.support_subset_of_isClosed isClosed_closure ?_
    rw [pushScaleOutput_toMeasure, mem_ae_iff,
      Measure.map_apply hmeas isClosed_closure.isOpen_compl.measurableSet]
    have hpre : scaleOutputMap d α ⁻¹' (closure (scaleOutputMap d α ''
        ((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)).support))ᶜ ⊆
        (((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)).support)ᶜ :=
      fun θ hθ hsupp ↦ hθ (subset_closure ⟨θ, hsupp, rfl⟩)
    exact measure_mono_null hpre Measure.measure_compl_support
  have hcl : closure (scaleOutputMap d α ''
      ((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)).support) ⊆
      {θ : ParamSpace d | neuronBarronCost θ ≤ |α| * barronMeasureCost μ} := by
    refine closure_minimal ?_ (isClosed_le (continuous_neuronBarronCost d) continuous_const)
    rintro _ ⟨θ₀, hθ₀, rfl⟩
    simp only [Set.mem_ofPred_eq, scaleOutputMap, neuronBarronCost_paramMk, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (neuronBarronCost_le_barronMeasureCost hfin hθ₀) (abs_nonneg α)
  exact fun θ hθ ↦ hcl (hsub hθ)

theorem barronENormOn_smul {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    barronENormOn X (fun x ↦ α * g x) = ENNReal.ofReal |α| * barronENormOn X g := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = 0 from rfl]
  · have hstep : ∀ (c : ℝ) (hc : c ≠ 0) (f : EuclideanSpace ℝ (Fin d) → ℝ),
        barronENormOn X (fun x ↦ c * f x) ≤ ENNReal.ofReal |c| * barronENormOn X f := by
      intro c hc f
      have hc_pos : 0 < ENNReal.ofReal |c| := ENNReal.ofReal_pos.mpr (abs_pos.mpr hc)
      refine ennreal_le_mul_of_inv_mul_le hc_pos.ne' ENNReal.ofReal_ne_top ?_
      rw [barronENormOn_def]
      refine le_sInf (s := barronMeasureCostENN '' {μ | RepresentsOn X Real.relu μ f}) ?_
      rintro _ ⟨μ, hrep, rfl⟩
      by_cases hμfin : barronMeasureCostENN μ = ⊤
      · rw [hμfin]; exact le_top
      · rw [← ENNReal.ofReal_toReal hμfin, ← barronMeasureCost_def]
        refine (ENNReal.inv_mul_le_iff hc_pos.ne' ENNReal.ofReal_ne_top).mpr ?_
        rw [← ENNReal.ofReal_mul (abs_nonneg c)]
        exact barronENormOn_le_of_representsOn (μ := pushScaleOutput c μ)
          (fun x hx ↦ by rw [meanFieldNet_pushScaleOutput, hrep x hx])
          (support_pushScaleOutput_subset_bound c hμfin)
    refine le_antisymm (hstep α hα g) ?_
    have hback := hstep α⁻¹ (inv_ne_zero hα) (fun x ↦ α * g x)
    have hfg : (fun x ↦ α⁻¹ * (α * g x)) = g := by
      ext x; rw [← mul_assoc, inv_mul_cancel₀ hα, one_mul]
    rw [hfg] at hback
    calc ENNReal.ofReal |α| * barronENormOn X g
        ≤ ENNReal.ofReal (|α| * |α⁻¹|) * barronENormOn X (fun x ↦ α * g x) := by
          rw [ENNReal.ofReal_mul (abs_nonneg α), mul_assoc]
          exact mul_le_mul_of_nonneg_left hback bot_le
      _ = barronENormOn X (fun x ↦ α * g x) := by
          rw [← abs_mul, mul_inv_cancel₀ hα, abs_one, ENNReal.ofReal_one, one_mul]

theorem barronNormOn_smul {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    barronNormOn X (fun x ↦ α * g x) = |α| * barronNormOn X g := by
  rw [barronNormOn_def, barronNormOn_def, barronENormOn_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg α)]

private lemma eqOn_zero_of_barronMeasureCost_eq_zero {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : TauCeti.WassersteinSpace 2 (ParamSpace d)}
    (hrep : RepresentsOn X Real.relu μ g) (h0 : barronMeasureCostENN μ = 0) :
    Set.EqOn g 0 X := by
  have hfin : barronMeasureCostENN μ ≠ ⊤ := by simp [h0]
  have hB0 : barronMeasureCost μ = 0 := by simp [barronMeasureCost_def, h0]
  intro x hx; rw [← hrep x hx, meanFieldNet_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Measure.support_mem_ae] with θ hθ
  exact neuronEval_relu_eq_zero_of_cost_eq_zero
    (le_antisymm ((neuronBarronCost_le_barronMeasureCost hfin hθ).trans hB0.le)
      (neuronBarronCost_nonneg θ)) x

theorem barronENormOn_add_le {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    barronENormOn X (g₁ + g₂) ≤ barronENormOn X g₁ + barronENormOn X g₂ := by
  rw [← tsub_le_iff_left, barronENormOn_def (X := X) g₂]
  refine le_sInf (s := barronMeasureCostENN '' {μ | RepresentsOn X Real.relu μ g₂}) ?_
  rintro _ ⟨μ₂, hrep₂, rfl⟩
  rw [tsub_le_iff_left, add_comm (barronENormOn X g₁), ← tsub_le_iff_left,
    barronENormOn_def (X := X) g₁]
  refine le_sInf (s := barronMeasureCostENN '' {μ | RepresentsOn X Real.relu μ g₁}) ?_
  rintro _ ⟨μ₁, hrep₁, rfl⟩
  rw [tsub_le_iff_left]
  by_cases h1 : barronMeasureCostENN μ₁ = ⊤
  · rw [h1, add_top]; exact le_top
  by_cases h2 : barronMeasureCostENN μ₂ = ⊤
  · rw [h2, top_add]; exact le_top
  rcases eq_zero_or_pos (barronMeasureCostENN μ₁) with h1z | h1pos
  · rw [barronENormOn_congr (g₂ := g₂) (fun x hx ↦ by
        simp [Pi.add_apply, eqOn_zero_of_barronMeasureCost_eq_zero hrep₁ h1z hx]), h1z, add_zero]
    exact sInf_le (Set.mem_image_of_mem _ hrep₂)
  rcases eq_zero_or_pos (barronMeasureCostENN μ₂) with h2z | h2pos
  · rw [barronENormOn_congr (g₂ := g₁) (fun x hx ↦ by
        simp [Pi.add_apply, eqOn_zero_of_barronMeasureCost_eq_zero hrep₂ h2z hx]), h2z, zero_add]
    exact sInf_le (Set.mem_image_of_mem _ hrep₁)
  set B₁ : ℝ := barronMeasureCost μ₁; set B₂ : ℝ := barronMeasureCost μ₂
  have hB₁pos : 0 < B₁ := ENNReal.toReal_pos h1pos.ne' h1
  have hB₂pos : 0 < B₂ := ENNReal.toReal_pos h2pos.ne' h2
  set B : ℝ := B₁ + B₂; have hBpos : 0 < B := add_pos hB₁pos hB₂pos
  set a : ℝ≥0∞ := ENNReal.ofReal (B₁ / B); set b : ℝ≥0∞ := ENNReal.ofReal (B₂ / B)
  have hab : a + b = 1 := by
    rw [← ENNReal.ofReal_add (div_nonneg hB₁pos.le hBpos.le) (div_nonneg hB₂pos.le hBpos.le),
      ← add_div, div_self hBpos.ne', ENNReal.ofReal_one]
  set ν₁ := pushScaleOutput (B / B₁) μ₁; set ν₂ := pushScaleOutput (B / B₂) μ₂
  obtain ⟨μ, hμ_coe⟩ := TauCeti.WassersteinSpace.exists_coe_eq_smul_add_smul hab ν₁ ν₂
  rw [← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal h2,
    ← barronMeasureCost_def, ← barronMeasureCost_def,
    add_comm (ENNReal.ofReal B₂), ← ENNReal.ofReal_add hB₁pos.le hB₂pos.le]
  refine barronENormOn_le_of_representsOn (μ := μ) ?_ ?_
  · intro x hx
    rw [meanFieldNet_def, hμ_coe,
      integral_add_measure ((integrable_neuronEval_relu ν₁ x).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_neuronEval_relu ν₂ x).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ← meanFieldNet_def, ← meanFieldNet_def,
      meanFieldNet_pushScaleOutput, meanFieldNet_pushScaleOutput, hrep₁ x hx, hrep₂ x hx]
    simp only [ENNReal.toReal_ofReal (div_nonneg hB₁pos.le hBpos.le),
      ENNReal.toReal_ofReal (div_nonneg hB₂pos.le hBpos.le), smul_eq_mul, Pi.add_apply]
    rw [show B₁ / B * (B / B₁ * g₁ x) = g₁ x by field_simp [hBpos.ne', hB₁pos.ne'],
      show B₂ / B * (B / B₂ * g₂ x) = g₂ x by field_simp [hBpos.ne', hB₂pos.ne']]
  · intro θ hθ; rw [hμ_coe] at hθ
    have hsupp_union : (a • ((ν₁ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)) +
        b • ((ν₂ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d))).support ⊆
        ((ν₁ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)).support ∪
          ((ν₂ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)).support := by
      rw [Measure.support_add]
      exact Set.union_subset_union
        (Measure.AbsolutelyContinuous.support_mono
          (Measure.absolutelyContinuous_of_le_smul le_rfl))
        (Measure.AbsolutelyContinuous.support_mono
          (Measure.absolutelyContinuous_of_le_smul le_rfl))
    rcases hsupp_union hθ with hθ₁ | hθ₂
    · exact (support_pushScaleOutput_subset_bound (B / B₁) h1 θ hθ₁).trans_eq
        (by rw [abs_of_pos (div_pos hBpos hB₁pos)]; exact div_mul_cancel₀ B hB₁pos.ne')
    · exact (support_pushScaleOutput_subset_bound (B / B₂) h2 θ hθ₂).trans_eq
        (by rw [abs_of_pos (div_pos hBpos hB₂pos)]; exact div_mul_cancel₀ B hB₂pos.ne')

theorem barronNormOn_add_le {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hg₁ : MemBarronOn X g₁) (hg₂ : MemBarronOn X g₂) :
    barronNormOn X (g₁ + g₂) ≤ barronNormOn X g₁ + barronNormOn X g₂ := by
  rw [barronNormOn_def, barronNormOn_def, barronNormOn_def, ← ENNReal.toReal_add hg₁ hg₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg₁, hg₂⟩) (barronENormOn_add_le X g₁ g₂)

theorem memBarronOn_smul {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemBarronOn X g) :
    MemBarronOn X (fun x ↦ α * g x) := by
  rw [memBarronOn_def, barronENormOn_smul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg

theorem memBarronOn_add {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hg₁ : MemBarronOn X g₁) (hg₂ : MemBarronOn X g₂) :
    MemBarronOn X (g₁ + g₂) := by
  rw [memBarronOn_def]
  exact ((barronENormOn_add_le X g₁ g₂).trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨hg₁, hg₂⟩))).ne

theorem barronNormOn_single_neuron_le {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) (b c : ℝ) :
    barronNormOn X (fun x ↦ c * Real.relu (⟪w, x⟫ + b)) ≤
      |c| * ((∑ j : Fin d, |w.ofLp j|) + |b|) := by
  refine barronNormOn_le_of_representsOn
    (μ := MeasureTheory.empiricalMeasureP2 zero_lt_one (fun _ : Fin 1 ↦ paramMk w b c)) ?_
    (mul_nonneg (abs_nonneg c)
      (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg b))) ?_
  · intro x _
    rw [← scaledTwoLayerNet_eq_meanFieldNet_empiricalMeasureP2 zero_lt_one Real.relu
      (fun _ ↦ w) (fun _ ↦ b) (fun _ ↦ c) x, scaledTwoLayerNet_def]; simp
  · intro θ hθ; rw [support_empiricalMeasureP2 zero_lt_one] at hθ; rcases hθ with ⟨_, rfl⟩; simp

theorem memBarronOn_single_neuron {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) (b c : ℝ) :
    MemBarronOn X (fun x ↦ c * Real.relu (⟪w, x⟫ + b)) := by
  refine memBarronOn_of_representsOn
    (μ := MeasureTheory.empiricalMeasureP2 zero_lt_one (fun _ : Fin 1 ↦ paramMk w b c))
    (B := |c| * ((∑ j : Fin d, |w.ofLp j|) + |b|)) ?_ ?_
  · intro x _
    rw [← scaledTwoLayerNet_eq_meanFieldNet_empiricalMeasureP2 zero_lt_one Real.relu
      (fun _ ↦ w) (fun _ ↦ b) (fun _ ↦ c) x, scaledTwoLayerNet_def]; simp
  · intro θ hθ; rw [support_empiricalMeasureP2 zero_lt_one] at hθ; rcases hθ with ⟨_, rfl⟩; simp

/-- Subadditivity of `MemBarronOn` and `barronNormOn` over finite sums. -/
theorem barronNormOn_finset_sum_le {d : ℕ} {ι : Type*} (X : Set (EuclideanSpace ℝ (Fin d)))
    (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ i ∈ s, MemBarronOn X (f i)) :
    MemBarronOn X (fun x ↦ ∑ i ∈ s, f i x) ∧
      barronNormOn X (fun x ↦ ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, barronNormOn X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨by change MemBarronOn X 0; exact memBarronOn_zero X,
        by change barronNormOn X 0 ≤ 0; exact (barronNormOn_zero X).le⟩
  | @insert a t ha ih =>
      have ha_mem : MemBarronOn X (f a) := hf a (Finset.mem_insert_self a t)
      obtain ⟨hsum_mem, hsum_le⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      have hfn : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + (fun x ↦ ∑ i ∈ t, f i x) := by
        ext x; simp [Finset.sum_insert ha]
      rw [hfn, Finset.sum_insert ha]
      exact ⟨memBarronOn_add X ha_mem hsum_mem,
        (barronNormOn_add_le X ha_mem hsum_mem).trans (by gcongr)⟩

theorem barronNormOn_scaledTwoLayerNet_le {d M : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ) :
    barronNormOn X (scaledTwoLayerNet Real.relu w b c) ≤
      (M : ℝ)⁻¹ * ∑ m : Fin M, |c m| * ((∑ j : Fin d, |(w m).ofLp j|) + |b m|) := by
  have hsum := (barronNormOn_finset_sum_le X Finset.univ
    (fun (m : Fin M) (x : EuclideanSpace ℝ (Fin d)) ↦ c m * Real.relu (⟪w m, x⟫ + b m))
    (fun m _ ↦ memBarronOn_single_neuron X (w m) (b m) (c m))).2
  rw [show scaledTwoLayerNet Real.relu w b c =
    fun x ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, c m * Real.relu (⟪w m, x⟫ + b m) from rfl,
    barronNormOn_smul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))]
  exact mul_le_mul_of_nonneg_left
    (hsum.trans (Finset.sum_le_sum fun m _ ↦ barronNormOn_single_neuron_le X (w m) (b m) (c m)))
    (inv_nonneg.mpr (Nat.cast_nonneg M))

theorem memBarronOn_scaledTwoLayerNet {d M : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ) :
    MemBarronOn X (scaledTwoLayerNet Real.relu w b c) := by
  have hsum := (barronNormOn_finset_sum_le X Finset.univ
    (fun (m : Fin M) (x : EuclideanSpace ℝ (Fin d)) ↦ c m * Real.relu (⟪w m, x⟫ + b m))
    (fun m _ ↦ memBarronOn_single_neuron X (w m) (b m) (c m))).1
  rw [show scaledTwoLayerNet Real.relu w b c =
    fun x ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, c m * Real.relu (⟪w m, x⟫ + b m) from rfl]
  exact memBarronOn_smul X (M : ℝ)⁻¹ hsum

theorem memBarronOn_twoLayerNet {d M : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ) :
    MemBarronOn X (twoLayerNet Real.relu w b c) :=
  (barronNormOn_finset_sum_le X Finset.univ
    (fun (m : Fin M) (x : EuclideanSpace ℝ (Fin d)) ↦ c m * Real.relu (⟪w m, x⟫ + b m))
    (fun m _ ↦ memBarronOn_single_neuron X (w m) (b m) (c m))).1

end BarronNorm

/-! ### 2. The Closed Unit Cube $[0, 1]^d$ -/

section UnitCube

/-- The closed unit cube $[0, 1]^d \subset \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x.ofLp j ∈ Icc (0 : ℝ) 1}

theorem unitCube_def (d : ℕ) : unitCube d = {x | ∀ j : Fin d, x.ofLp j ∈ Icc (0 : ℝ) 1} := rfl

@[simp, grind =] theorem mem_unitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ j : Fin d, x.ofLp j ∈ Icc (0 : ℝ) 1 := Iff.rfl

theorem zero_mem_unitCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

theorem unitCube_abs_le_one {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d)
    (j : Fin d) : |x.ofLp j| ≤ 1 := by
  rw [abs_of_nonneg (hx j).1]; exact (hx j).2

end UnitCube

end Papers.arxiv_2511_21466
