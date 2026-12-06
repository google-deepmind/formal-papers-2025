module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyue Cheng, Yalu Feng, "Concentration and
   relevant properties of Finsler metric measure manifolds", arXiv:2512.00703,
   https://arxiv.org/abs/2512.00703v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.ManifoldMetric
public import PaperLib.Geometry.Finsler.SmoothMeasure
public import Papers.arxiv_2512_00703.IrreversibleMetric
public import Papers.arxiv_2512_00703.MeanAndMomentConcentration

/-!
# Concentration and Isoperimetric Profile on Finsler Metric Measure Manifolds

This module formalizes mean-deviation and moment concentration on connected smooth `n`-dimensional
Finsler metric measure manifolds, the Finsler isoperimetric profile `I_𝔪` defined via forward and
backward exterior Minkowski boundary contents, and the differential comparison between `I_𝔪` and
the concentration function `α_{(M, F, 𝔪)}`, all under standard Lean axioms.

## Main declarations & source correspondence (`arXiv:2512.00703v1`)

* `finsler_hasNormalConcentration_iff_lipschitz_mean_tail`,
  `finsler_hasExponentialConcentration_iff_lipschitz_mean_tail` — Theorems 3.12–3.13 (§3.4).
* `finsler_hasMomentConcentration_two_of_hasNormalConcentration`,
  `finsler_hasMomentConcentration_one_of_hasExponentialConcentration` — Theorems 3.14–3.15 (§3.4).
* `finslerIsoperimetricProfile` — profile `I_𝔪` (§5.1, eqs. `\label{Mcontent}`).
* `finsler_forward_isoperimetric_comparison`,
  `finsler_forward_isoperimetric_comparison_of_reversibility`,
  `finsler_backward_isoperimetric_comparison`,
  `finsler_backward_isoperimetric_comparison_of_reversibility`,
  `finsler_min_isoperimetric_comparison`,
  `finsler_min_isoperimetric_comparison_of_reversibility` — repaired Lemma 5.1 (`\label{iso-I}`,
  §5.2) without compactness assumptions (together with compact convenience specializations).
* `finsler_concentrationFunction_le_of_isoperimetricProfile_on`,
  `finsler_concentrationFunction_le_of_isoperimetricProfile`,
  `finsler_concentrationFunction_le_of_isoperimetricProfile_on_of_reversibility`,
  `finsler_concentrationFunction_le_of_isoperimetricProfile_of_reversibility` — Lemma 5.2 (§5.2).

## Formalization Notes (`arXiv:2512.00703v1`)

In `arXiv:2512.00703v1`, Lemma 5.1 (`\label{iso-I}`, p. 11) states that for any `n`-dimensional
Finsler metric measure manifold `(M, F, 𝔪)` and strictly increasing differentiable
`φ : I ⊆ ℝ → [0, 𝔪(M)]` with `I_𝔪 ≥ φ' ∘ φ⁻¹`, every `E ⊆ M` and `r > 0` satisfy
`min {φ⁻¹(𝔪(B⁺(E, r))), φ⁻¹(𝔪(B⁻(E, r)))} ≥ φ⁻¹(𝔪(E)) + r` by dividing by `φ'(φ⁻¹(𝔪(B⁺(E, s))))`.
When `I = [-L, L]` is compact and `φ'(±L) = 0 = I_𝔪(0) = I_𝔪(𝔪(M))`, that division is invalid once
`𝔪(E) = 0` or `𝔪(B^{±}(E, r)) = 𝔪(M)`. See `Papers/arxiv_2512_00703/Counterexamples.lean`
(`lemma_5_1_unguarded_counterexample_unitCircle`) for a smooth strictly increasing `φ` on
`(S¹, riemannianFinsler 1)` with normalized volume refuting the unguarded inequality both for
`E = ∅` and for a semicircle of measure `1 / 2`, while `finsler_min_isoperimetric_comparison` and
`finsler_min_isoperimetric_comparison_of_reversibility` prove the sharp repaired statements on
open intervals under `0 < 𝔪.real E` and `𝔪.real (B^{±}(E, r)) < 𝔪.real Set.univ`, which suffice
for Lemma 5.2 (`finsler_concentrationFunction_le_of_isoperimetricProfile`).
-/

public section

namespace Papers.arxiv_2512_00703

open Set Filter Topology MeasureTheory FinslerGeometry
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

/-! ### 1. Finsler metric measure manifolds as irreversible metric measure spaces -/

section FinslerBallsBridge
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- Forward balls for `finslerDist n F` coincide with `finslerForwardBall n F`. -/
theorem forwardBall_finslerDist_eq (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    forwardBall (finslerDist n F) = finslerForwardBall n F := by
  ext; simp [forwardBall_def, finslerForwardBall_def]

/-- Backward balls for `finslerDist n F` coincide with `finslerBackwardBall n F`. -/
theorem backwardBall_finslerDist_eq (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    backwardBall (finslerDist n F) = finslerBackwardBall n F := by
  ext; simp [backwardBall_def, finslerBackwardBall_def]

/-- Forward thickenings for `finslerDist n F` coincide with `finslerForwardThickening n F`. -/
theorem forwardThickening_finslerDist_eq (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    forwardThickening (finslerDist n F) = finslerForwardThickening n F := by
  ext; simp [forwardThickening_def, finslerForwardThickening_def]

/-- Backward thickenings for `finslerDist n F` coincide with `finslerBackwardThickening n F`. -/
theorem backwardThickening_finslerDist_eq (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    backwardThickening (finslerDist n F) = finslerBackwardThickening n F := by
  ext; simp [backwardThickening_def, finslerBackwardThickening_def]

/-- On a connected Hausdorff smooth manifold, `finslerDist n F` is an irreversible metric. -/
theorem finslerDist_isIrreversibleMetric [T2Space M] [PreconnectedSpace M] [IsManifold (𝓡 n) ∞ M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) :
    IsIrreversibleMetric (finslerDist n F) :=
  isIrreversibleMetric_iff.mpr
    ⟨finslerDist_nonneg F, fun _ _ ↦ finslerDist_eq_zero_iff hF, finslerDist_triangle hF⟩
end FinslerBallsBridge

section FinslerConcentration
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- Connected Hausdorff smooth Finsler manifolds with Borel probability measures are irreversible
metric measure spaces. -/
theorem finslerManifold_isIrreversibleMetricMeasureSpace
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (𝔪 : MeasureTheory.Measure M) [IsProbabilityMeasure 𝔪] :
    IsIrreversibleMetricMeasureSpace (finslerDist n F) 𝔪 :=
  ⟨finslerDist_isIrreversibleMetric hF, continuous_finslerDist hF, inferInstance, inferInstance⟩

/-- Quantitative forward implication from normal concentration to Gaussian mean-deviation tail
bounds for `1`-Lipschitz functions on `(M, F, 𝔪)`. -/
theorem finsler_lipschitz_mean_tail_of_hasNormalConcentrationWith
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : MeasureTheory.Measure M} [IsProbabilityMeasure 𝔪] {C c : ℝ}
    (hconc : HasNormalConcentrationWith (finslerDist n F) 𝔪 C c)
    {f : M → ℝ} (hf : IsIrrevLipschitz (finslerDist n F) 1 f) :
    Integrable f 𝔪 ∧ ∀ r : ℝ, 0 < r → 𝔪.real {x : M | r ≤ |f x - ∫ y, f y ∂𝔪|} ≤
      max (2 * C) 1 * Real.exp (4 * Real.Gamma (3 / 2) ^ 2 * C ^ 2) *
        Real.exp (-(c / 2) * r ^ 2) :=
  lipschitz_mean_tail_of_hasNormalConcentrationWith
    (finslerManifold_isIrreversibleMetricMeasureSpace hF 𝔪) hconc hf

/-- Quantitative converse from Gaussian mean-deviation bounds to normal concentration. -/
theorem finsler_hasNormalConcentrationWith_of_lipschitz_mean_tail
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : MeasureTheory.Measure M} [IsProbabilityMeasure 𝔪] {C' c' : ℝ} (hC' : 0 < C')
    (hc' : 0 < c') (hmean : ∀ f : M → ℝ, IsIrrevLipschitz (finslerDist n F) 1 f → ∀ r : ℝ, 0 < r →
      𝔪.real {x : M | r ≤ |f x - ∫ y, f y ∂𝔪|} ≤ C' * Real.exp (-c' * r ^ 2)) :
    HasNormalConcentrationWith (finslerDist n F) 𝔪 C' (c' / 4) :=
  hasNormalConcentrationWith_of_lipschitz_mean_tail
    (finslerManifold_isIrreversibleMetricMeasureSpace hF 𝔪) hC' hc' hmean

/-- Normal concentration holds on `(M, F, 𝔪)` if and only if `1`-Lipschitz functions satisfy
uniform Gaussian mean-deviation tail bounds. -/
theorem finsler_hasNormalConcentration_iff_lipschitz_mean_tail
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (𝔪 : MeasureTheory.Measure M) [IsProbabilityMeasure 𝔪] :
    HasNormalConcentration (finslerDist n F) 𝔪 ↔
      ∃ C' > 0, ∃ c' > 0, ∀ f : M → ℝ, IsIrrevLipschitz (finslerDist n F) 1 f → ∀ r : ℝ, 0 < r →
        𝔪.real {x : M | r ≤ |f x - ∫ y, f y ∂𝔪|} ≤ C' * Real.exp (-c' * r ^ 2) :=
  hasNormalConcentration_iff_lipschitz_mean_tail
    (finslerManifold_isIrreversibleMetricMeasureSpace hF 𝔪)

/-- Quantitative forward implication from exponential concentration to exponential mean-deviation
bounds for `1`-Lipschitz functions on `(M, F, 𝔪)`. -/
theorem finsler_lipschitz_mean_tail_of_hasExponentialConcentrationWith
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : MeasureTheory.Measure M} [IsProbabilityMeasure 𝔪] {C c : ℝ}
    (hconc : HasExponentialConcentrationWith (finslerDist n F) 𝔪 C c)
    {f : M → ℝ} (hf : IsIrrevLipschitz (finslerDist n F) 1 f) :
    Integrable f 𝔪 ∧
      (∀ r : ℝ, 0 < r → 𝔪.real {x : M | r ≤ |f x - ∫ y, f y ∂𝔪|} ≤
        max (2 * C) 1 * Real.exp (2 * C) * Real.exp (-c * r)) ∧
      (∀ r : ℝ, 0 < r → 𝔪.real {x : M | r ≤ |f x - ∫ y, f y ∂𝔪|} ≤
        max (2 * C) 1 * Real.exp (2 * C) * Real.exp (-(c / 2) * r)) :=
  lipschitz_mean_tail_of_hasExponentialConcentrationWith
    (finslerManifold_isIrreversibleMetricMeasureSpace hF 𝔪) hconc hf

/-- Quantitative converse from exponential mean-deviation bounds to exponential concentration. -/
theorem finsler_hasExponentialConcentrationWith_of_lipschitz_mean_tail
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : MeasureTheory.Measure M} [IsProbabilityMeasure 𝔪] {C' c' : ℝ} (hC' : 0 < C')
    (hc' : 0 < c') (hmean : ∀ f : M → ℝ, IsIrrevLipschitz (finslerDist n F) 1 f → ∀ r : ℝ, 0 < r →
      𝔪.real {x : M | r ≤ |f x - ∫ y, f y ∂𝔪|} ≤ C' * Real.exp (-c' * r)) :
    HasExponentialConcentrationWith (finslerDist n F) 𝔪 C' (c' / 2) :=
  hasExponentialConcentrationWith_of_lipschitz_mean_tail
    (finslerManifold_isIrreversibleMetricMeasureSpace hF 𝔪) hC' hc' hmean

/-- Exponential concentration holds on `(M, F, 𝔪)` if and only if `1`-Lipschitz functions satisfy
uniform exponential mean-deviation tail bounds. -/
theorem finsler_hasExponentialConcentration_iff_lipschitz_mean_tail
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (𝔪 : MeasureTheory.Measure M) [IsProbabilityMeasure 𝔪] :
    HasExponentialConcentration (finslerDist n F) 𝔪 ↔
      ∃ C' > 0, ∃ c' > 0, ∀ f : M → ℝ, IsIrrevLipschitz (finslerDist n F) 1 f → ∀ r : ℝ, 0 < r →
        𝔪.real {x : M | r ≤ |f x - ∫ y, f y ∂𝔪|} ≤ C' * Real.exp (-c' * r) :=
  hasExponentialConcentration_iff_lipschitz_mean_tail
    (finslerManifold_isIrreversibleMetricMeasureSpace hF 𝔪)

/-- Normal concentration implies `(2, q)`-moment concentration with `C > 0` uniform in `1 ≤ q`. -/
theorem finsler_exists_hasMomentConcentrationWith_two_of_hasNormalConcentration
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : MeasureTheory.Measure M} [IsProbabilityMeasure 𝔪]
    (hconc : HasNormalConcentration (finslerDist n F) 𝔪) :
    ∃ C : ℝ, ∀ q : ℝ, 1 ≤ q → HasMomentConcentrationWith (finslerDist n F) 𝔪 2 q C :=
  exists_hasMomentConcentrationWith_two_of_hasNormalConcentration
    (finslerManifold_isIrreversibleMetricMeasureSpace hF 𝔪) hconc

/-- Normal concentration implies `(2, q)`-moment concentration (`1 ≤ q`) on `(M, F, 𝔪)`. -/
theorem finsler_hasMomentConcentration_two_of_hasNormalConcentration
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : MeasureTheory.Measure M} [IsProbabilityMeasure 𝔪] {q : ℝ} (hq : 1 ≤ q)
    (hconc : HasNormalConcentration (finslerDist n F) 𝔪) :
    HasMomentConcentration (finslerDist n F) 𝔪 2 q :=
  hasMomentConcentration_two_of_hasNormalConcentration
    (finslerManifold_isIrreversibleMetricMeasureSpace hF 𝔪) hq hconc

/-- Exponential concentration implies `(1, q)`-moment concentration with uniform `C > 0`. -/
theorem finsler_exists_hasMomentConcentrationWith_one_of_hasExponentialConcentration
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : MeasureTheory.Measure M} [IsProbabilityMeasure 𝔪]
    (hconc : HasExponentialConcentration (finslerDist n F) 𝔪) :
    ∃ C : ℝ, ∀ q : ℝ, 1 ≤ q → HasMomentConcentrationWith (finslerDist n F) 𝔪 1 q C :=
  exists_hasMomentConcentrationWith_one_of_hasExponentialConcentration
    (finslerManifold_isIrreversibleMetricMeasureSpace hF 𝔪) hconc

/-- Exponential concentration implies `(1, q)`-moment concentration (`1 ≤ q`) on `(M, F, 𝔪)`. -/
theorem finsler_hasMomentConcentration_one_of_hasExponentialConcentration
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : MeasureTheory.Measure M} [IsProbabilityMeasure 𝔪] {q : ℝ} (hq : 1 ≤ q)
    (hconc : HasExponentialConcentration (finslerDist n F) 𝔪) :
    HasMomentConcentration (finslerDist n F) 𝔪 1 q :=
  hasMomentConcentration_one_of_hasExponentialConcentration
    (finslerManifold_isIrreversibleMetricMeasureSpace hF 𝔪) hq hconc
end FinslerConcentration

/-! ### 2. Finsler isoperimetric profile and reversibility finiteness -/

/-- The **Finsler isoperimetric profile** `I_𝔪(t)` of `(M, F, 𝔪)`, defined as the infimum of
`min (𝔪⁺(E)) (𝔪⁻(E))` over Borel sets `E ⊆ M` with `𝔪.real E = t` and `𝔪⁺(E), 𝔪⁻(E) < ⊤`. -/
noncomputable def finslerIsoperimetricProfile (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : MeasureTheory.Measure M) (t : ℝ) : ℝ≥0∞ :=
  ⨅ (E : Set M) (_ : MeasurableSet E) (_ : 𝔪.real E = t)
    (_ : finslerForwardMinkowskiContent n F 𝔪 E < ⊤)
    (_ : finslerBackwardMinkowskiContent n F 𝔪 E < ⊤),
    min (finslerForwardMinkowskiContent n F 𝔪 E) (finslerBackwardMinkowskiContent n F 𝔪 E)

theorem finslerIsoperimetricProfile_def (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : MeasureTheory.Measure M) (t : ℝ) :
    finslerIsoperimetricProfile n F 𝔪 t = ⨅ (E : Set M) (_ : MeasurableSet E) (_ : 𝔪.real E = t)
      (_ : finslerForwardMinkowskiContent n F 𝔪 E < ⊤)
      (_ : finslerBackwardMinkowskiContent n F 𝔪 E < ⊤),
      min (finslerForwardMinkowskiContent n F 𝔪 E)
        (finslerBackwardMinkowskiContent n F 𝔪 E) := by rfl

@[simp, grind =]
theorem finslerIsoperimetricProfile_apply {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : MeasureTheory.Measure M) (t : ℝ) :
    finslerIsoperimetricProfile n F 𝔪 t = ⨅ (E : Set M) (_ : MeasurableSet E) (_ : 𝔪.real E = t)
      (_ : finslerForwardMinkowskiContent n F 𝔪 E < ⊤)
      (_ : finslerBackwardMinkowskiContent n F 𝔪 E < ⊤),
      min (finslerForwardMinkowskiContent n F 𝔪 E)
        (finslerBackwardMinkowskiContent n F 𝔪 E) := by rfl

section ProfileProperties
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M]

private lemma tendsto_mul_left_nhdsWithin_Ioi_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun ε hε ↦
    mul_pos hc (mem_Ioi.mp hε)⟩
  have h : Tendsto (fun ε : ℝ ↦ c * ε) (𝓝 0) (𝓝 (c * 0)) :=
    (continuous_const.mul continuous_id).tendsto 0
  rw [mul_zero] at h; exact h.mono_left nhdsWithin_le_nhds

private lemma map_mul_left_nhdsWithin_Ioi_zero {Λ : ℝ} (hΛ : 0 < Λ) :
    Filter.map (fun ε : ℝ ↦ Λ * ε) (𝓝[>] 0) = 𝓝[>] 0 := by
  refine le_antisymm (tendsto_mul_left_nhdsWithin_Ioi_zero hΛ) ?_
  have hfun : (fun ε : ℝ ↦ Λ * (Λ⁻¹ * ε)) = id := by
    ext ε; rw [← mul_assoc, mul_inv_cancel₀ hΛ.ne', one_mul, id]
  calc
    𝓝[>] (0 : ℝ) = Filter.map (fun ε : ℝ ↦ Λ * (Λ⁻¹ * ε)) (𝓝[>] 0) := by rw [hfun, Filter.map_id]
    _ = Filter.map (fun ε : ℝ ↦ Λ * ε) (Filter.map (fun ε : ℝ ↦ Λ⁻¹ * ε) (𝓝[>] 0)) := by
      rw [Filter.map_map]; rfl
    _ ≤ Filter.map (fun ε : ℝ ↦ Λ * ε) (𝓝[>] 0) :=
      Filter.map_mono (tendsto_mul_left_nhdsWithin_Ioi_zero (inv_pos.mpr hΛ))

private lemma liminf_const_mul_le {α : Type*} {l : Filter α} {a : ℝ≥0∞}
    (ha0 : a ≠ 0) (hat : a ≠ ⊤) (g : α → ℝ≥0∞) :
    Filter.liminf (fun x ↦ a * g x) l ≤ a * Filter.liminf g l := by
  rw [Filter.liminf_eq]; refine sSup_le fun c hc ↦ ?_
  have hle : a⁻¹ * c ≤ Filter.liminf g l := by
    rw [Filter.liminf_eq]; refine le_sSup ?_
    filter_upwards [hc] with x hx
    exact (mul_le_mul_of_nonneg_left hx zero_le).trans_eq (ENNReal.inv_mul_cancel_left ha0 hat)
  exact (ENNReal.mul_inv_cancel_left ha0 hat).symm.le.trans
    (mul_le_mul_of_nonneg_left hle zero_le)

/-- Under a global distance reversibility bound `d_F(x₂, x₁) ≤ Λ * d_F(x₁, x₂)` (`0 < Λ`), the
backward Minkowski content is bounded by `Λ` times the forward Minkowski content. -/
theorem finslerBackwardMinkowskiContent_le_of_reversibility_bound
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hrev : ∀ x₁ x₂ : M, finslerDist n F x₂ x₁ ≤ Λ * finslerDist n F x₁ x₂)
    (𝔪 : MeasureTheory.Measure M) (E : Set M) :
    finslerBackwardMinkowskiContent n F 𝔪 E ≤
      ENNReal.ofReal Λ * finslerForwardMinkowskiContent n F 𝔪 E := by
  let a : ℝ≥0∞ := ENNReal.ofReal Λ
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr hΛ).ne'
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  let q : ℝ → ℝ≥0∞ := fun ε ↦ (𝔪 (finslerForwardThickening n F E ε) - 𝔪 E) / ENNReal.ofReal ε
  have hsub : ∀ {ε : ℝ}, 0 < ε →
      finslerBackwardThickening n F E ε ⊆ finslerForwardThickening n F E (Λ * ε) := by
    intro ε _ x hx; obtain ⟨z, hzE, hxz⟩ := mem_finslerBackwardThickening_iff.mp hx
    exact mem_finslerForwardThickening_iff.mpr
      ⟨z, hzE, (hrev x z).trans_lt (mul_lt_mul_of_pos_left hxz hΛ)⟩
  have hpoint : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (𝔪 (finslerBackwardThickening n F E ε) - 𝔪 E) / ENNReal.ofReal ε ≤ a * q (Λ * ε) := by
    refine eventually_nhdsWithin_of_forall fun ε hε ↦ ?_
    have hnum : 𝔪 (finslerBackwardThickening n F E ε) - 𝔪 E ≤
        𝔪 (finslerForwardThickening n F E (Λ * ε)) - 𝔪 E :=
      tsub_le_tsub_right (measure_mono (hsub (mem_Ioi.mp hε))) (𝔪 E)
    refine (ENNReal.div_le_div_right hnum (ENNReal.ofReal ε)).trans_eq ?_
    dsimp [q, a]; rw [ENNReal.ofReal_mul hΛ.le, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl ha0) (Or.inl hat), mul_assoc (a⁻¹) _,
      ENNReal.mul_inv_cancel_left ha0 hat]
  rw [finslerBackwardMinkowskiContent_def, finslerForwardMinkowskiContent_def]
  calc
    Filter.liminf (fun ε : ℝ ↦ (𝔪 (finslerBackwardThickening n F E ε) - 𝔪 E) /
        ENNReal.ofReal ε) (𝓝[>] 0)
      ≤ Filter.liminf (fun ε : ℝ ↦ a * q (Λ * ε)) (𝓝[>] 0) := Filter.liminf_le_liminf hpoint
    _ ≤ a * Filter.liminf (fun ε : ℝ ↦ q (Λ * ε)) (𝓝[>] 0) := liminf_const_mul_le ha0 hat _
    _ = a * Filter.liminf q (Filter.map (fun ε : ℝ ↦ Λ * ε) (𝓝[>] 0)) := by
      simp only [Filter.liminf_eq, Filter.eventually_map]
    _ = a * Filter.liminf q (𝓝[>] 0) := by rw [map_mul_left_nhdsWithin_Ioi_zero hΛ]

/-- Under a global distance reversibility bound `d_F(x₂, x₁) ≤ Λ * d_F(x₁, x₂)` (`0 < Λ`), the
forward Minkowski content is bounded by `Λ` times the backward Minkowski content. -/
theorem finslerForwardMinkowskiContent_le_of_reversibility_bound [IsManifold (𝓡 n) 1 M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) {Λ : ℝ} (hΛ : 0 < Λ)
    (hrev : ∀ x₁ x₂ : M, finslerDist n F x₂ x₁ ≤ Λ * finslerDist n F x₁ x₂)
    (𝔪 : MeasureTheory.Measure M) (E : Set M) :
    finslerForwardMinkowskiContent n F 𝔪 E ≤
      ENNReal.ofReal Λ * finslerBackwardMinkowskiContent n F 𝔪 E := by
  have hrev' : ∀ x₁ x₂ : M,
      finslerDist n (reverseFinsler F) x₂ x₁ ≤ Λ * finslerDist n (reverseFinsler F) x₁ x₂ := by
    intro x₁ x₂
    rw [finslerDist_reverseFinsler hF, finslerDist_reverseFinsler hF]; exact hrev x₂ x₁
  have h := finslerBackwardMinkowskiContent_le_of_reversibility_bound hΛ hrev' 𝔪 E
  rw [finslerBackwardMinkowskiContent_def] at h
  simp_rw [show ∀ ε : ℝ, finslerBackwardThickening n (reverseFinsler F) E ε =
      finslerForwardThickening n F E ε from
    fun ε ↦ by ext; simp [finslerDist_reverseFinsler hF]] at h
  rwa [← finslerForwardMinkowskiContent_def,
    ← finslerBackwardMinkowskiContent_eq_forward_reverseFinsler hF] at h

/-- When `F` has a fiberwise reversibility bound `F x (-y) ≤ Λ * F x y` (`0 < Λ`), `d_F` obeys the
global distance reversibility bound `d_F(x₂, x₁) ≤ Λ * d_F(x₁, x₂)` and forward and backward
Minkowski contents are mutually comparable up to `Λ`. -/
theorem exists_finslerMinkowskiContent_reversibility_bound [IsManifold (𝓡 n) 1 M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {Λ : ℝ} (hΛ : 0 < Λ) (hrev : ∀ (x : M) (y : TangentSpace (𝓡 n) x), F x (-y) ≤ Λ * F x y)
    (𝔪 : MeasureTheory.Measure M) :
    (∀ E : Set M, finslerBackwardMinkowskiContent n F 𝔪 E ≤
      ENNReal.ofReal Λ * finslerForwardMinkowskiContent n F 𝔪 E) ∧
    (∀ E : Set M, finslerForwardMinkowskiContent n F 𝔪 E ≤
      ENNReal.ofReal Λ * finslerBackwardMinkowskiContent n F 𝔪 E) := by
  have hdist_rev := finslerDist_symm_le_of_reversibility_bound hF hΛ.le hrev
  exact ⟨finslerBackwardMinkowskiContent_le_of_reversibility_bound hΛ hdist_rev 𝔪,
    finslerForwardMinkowskiContent_le_of_reversibility_bound hF hΛ hdist_rev 𝔪⟩

/-- On a compact smooth Finsler manifold, forward and backward Minkowski contents are comparable
up to the finite reversibility constant `Λ ≥ 1`. -/
theorem exists_finslerMinkowskiContent_reversibility_bound_of_compact [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (𝔪 : MeasureTheory.Measure M) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧
      (∀ E : Set M, finslerBackwardMinkowskiContent n F 𝔪 E ≤
        ENNReal.ofReal Λ * finslerForwardMinkowskiContent n F 𝔪 E) ∧
      (∀ E : Set M, finslerForwardMinkowskiContent n F 𝔪 E ≤
        ENNReal.ofReal Λ * finslerBackwardMinkowskiContent n F 𝔪 E) := by
  obtain ⟨Λ, hΛ1, hrev⟩ := exists_finslerDist_reversibility_bound hF
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  exact ⟨Λ, hΛ1, finslerBackwardMinkowskiContent_le_of_reversibility_bound hΛ_pos hrev 𝔪,
    finslerForwardMinkowskiContent_le_of_reversibility_bound hF hΛ_pos hrev 𝔪⟩

/-- Under a uniform reversibility bound `F x (-y) ≤ Λ * F x y` (`0 < Λ`), `𝔪⁺(E) < ⊤` holds if
and only if `𝔪⁻(E) < ⊤`. -/
theorem finslerForwardMinkowskiContent_lt_top_iff_backward_of_reversibility [IsManifold (𝓡 n) 1 M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {Λ : ℝ} (hΛ : 0 < Λ) (hrev : ∀ (x : M) (y : TangentSpace (𝓡 n) x), F x (-y) ≤ Λ * F x y)
    (𝔪 : MeasureTheory.Measure M) (E : Set M) :
    finslerForwardMinkowskiContent n F 𝔪 E < ⊤ ↔
      finslerBackwardMinkowskiContent n F 𝔪 E < ⊤ := by
  obtain ⟨hb_le, hf_le⟩ := exists_finslerMinkowskiContent_reversibility_bound hF hΛ hrev 𝔪
  exact ⟨fun hf ↦ lt_of_le_of_lt (hb_le E) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf),
    fun hb ↦ lt_of_le_of_lt (hf_le E) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb)⟩

/-- On a compact smooth Finsler manifold, `𝔪⁺(E) < ⊤` holds if and only if `𝔪⁻(E) < ⊤`. -/
theorem finslerForwardMinkowskiContent_lt_top_iff_backward [CompactSpace M] [IsManifold (𝓡 n) ∞ M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (𝔪 : MeasureTheory.Measure M) (E : Set M) :
    finslerForwardMinkowskiContent n F 𝔪 E < ⊤ ↔
      finslerBackwardMinkowskiContent n F 𝔪 E < ⊤ := by
  obtain ⟨Λ, hΛ1, hrev⟩ := hF.exists_reversibility_bound
  exact finslerForwardMinkowskiContent_lt_top_iff_backward_of_reversibility
    hF (zero_lt_one.trans_le hΛ1) hrev 𝔪 E

/-- Whenever `F` admits a finite reversibility bound `F x (-y) ≤ Λ * F x y` (`0 < Λ`), the
finiteness side-conditions in `finslerIsoperimetricProfile` are redundant. -/
theorem finslerIsoperimetricProfile_eq_iInf_of_reversibility [IsManifold (𝓡 n) 1 M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {Λ : ℝ} (hΛ : 0 < Λ) (hrev : ∀ (x : M) (y : TangentSpace (𝓡 n) x), F x (-y) ≤ Λ * F x y)
    (𝔪 : MeasureTheory.Measure M) (t : ℝ) :
    finslerIsoperimetricProfile n F 𝔪 t =
      ⨅ (E : Set M) (_ : MeasurableSet E) (_ : 𝔪.real E = t),
        min (finslerForwardMinkowskiContent n F 𝔪 E)
          (finslerBackwardMinkowskiContent n F 𝔪 E) := by
  rw [finslerIsoperimetricProfile_def]; apply le_antisymm
  · refine le_iInf fun E ↦ le_iInf fun hE ↦ le_iInf fun ht ↦ ?_
    by_cases hf : finslerForwardMinkowskiContent n F 𝔪 E < ⊤
    · exact iInf_le_of_le E (iInf_le_of_le hE (iInf_le_of_le ht (iInf_le_of_le hf
        (iInf_le _
          ((finslerForwardMinkowskiContent_lt_top_iff_backward_of_reversibility
            hF hΛ hrev 𝔪 E).mp hf)))))
    · have hb := mt
        (finslerForwardMinkowskiContent_lt_top_iff_backward_of_reversibility hF hΛ hrev 𝔪 E).mpr hf
      rw [top_le_iff.mp (not_lt.mp hf), top_le_iff.mp (not_lt.mp hb), min_self]; exact le_top
  · exact iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦
      le_iInf fun _ ↦ le_iInf fun _ ↦ le_rfl

/-- On a compact smooth Finsler manifold, the finiteness side-conditions in
`finslerIsoperimetricProfile` are redundant. -/
theorem finslerIsoperimetricProfile_eq_iInf [CompactSpace M] [IsManifold (𝓡 n) ∞ M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (𝔪 : MeasureTheory.Measure M) (t : ℝ) :
    finslerIsoperimetricProfile n F 𝔪 t =
      ⨅ (E : Set M) (_ : MeasurableSet E) (_ : 𝔪.real E = t),
        min (finslerForwardMinkowskiContent n F 𝔪 E)
          (finslerBackwardMinkowskiContent n F 𝔪 E) := by
  obtain ⟨Λ, hΛ1, hrev⟩ := hF.exists_reversibility_bound
  exact finslerIsoperimetricProfile_eq_iInf_of_reversibility
    hF (zero_lt_one.trans_le hΛ1) hrev 𝔪 t

/-- Whenever `F` admits a finite reversibility bound `F x (-y) ≤ Λ * F x y` (`0 < Λ`),
`I_𝔪(𝔪.real E) ≤ min (𝔪⁺(E)) (𝔪⁻(E))` for every Borel set `E`. -/
theorem finslerIsoperimetricProfile_le_min_of_reversibility [IsManifold (𝓡 n) 1 M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {Λ : ℝ} (hΛ : 0 < Λ) (hrev : ∀ (x : M) (y : TangentSpace (𝓡 n) x), F x (-y) ≤ Λ * F x y)
    (𝔪 : MeasureTheory.Measure M) {E : Set M} (hE : MeasurableSet E) :
    finslerIsoperimetricProfile n F 𝔪 (𝔪.real E) ≤
      min (finslerForwardMinkowskiContent n F 𝔪 E) (finslerBackwardMinkowskiContent n F 𝔪 E) := by
  rw [finslerIsoperimetricProfile_eq_iInf_of_reversibility hF hΛ hrev]
  exact iInf_le_of_le E (iInf_le_of_le hE (iInf_le _ rfl))

/-- For any Borel set `E` whose forward and backward Minkowski contents are finite,
`I_𝔪(𝔪.real E) ≤ min (𝔪⁺(E)) (𝔪⁻(E))`. -/
theorem finslerIsoperimetricProfile_le_min_of_lt_top
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (𝔪 : MeasureTheory.Measure M)
    {E : Set M} (hE : MeasurableSet E)
    (hf : finslerForwardMinkowskiContent n F 𝔪 E < ⊤)
    (hb : finslerBackwardMinkowskiContent n F 𝔪 E < ⊤) :
    finslerIsoperimetricProfile n F 𝔪 (𝔪.real E) ≤
      min (finslerForwardMinkowskiContent n F 𝔪 E) (finslerBackwardMinkowskiContent n F 𝔪 E) := by
  rw [finslerIsoperimetricProfile_def]
  exact iInf_le_of_le E (iInf_le_of_le hE (iInf_le_of_le rfl (iInf_le_of_le hf (iInf_le _ hb))))

/-- On a compact smooth Finsler manifold, `I_𝔪(𝔪.real E) ≤ min (𝔪⁺(E)) (𝔪⁻(E))` for Borel `E`. -/
theorem finslerIsoperimetricProfile_le_min [CompactSpace M] [IsManifold (𝓡 n) ∞ M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (𝔪 : MeasureTheory.Measure M) {E : Set M} (hE : MeasurableSet E) :
    finslerIsoperimetricProfile n F 𝔪 (𝔪.real E) ≤
      min (finslerForwardMinkowskiContent n F 𝔪 E) (finslerBackwardMinkowskiContent n F 𝔪 E) := by
  obtain ⟨Λ, hΛ1, hrev⟩ := hF.exists_reversibility_bound
  exact finslerIsoperimetricProfile_le_min_of_reversibility
    hF (zero_lt_one.trans_le hΛ1) hrev 𝔪 hE

/-- Reversing the Finsler metric leaves `finslerIsoperimetricProfile` invariant. -/
theorem finslerIsoperimetricProfile_reverseFinsler [IsManifold (𝓡 n) 1 M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (𝔪 : MeasureTheory.Measure M) (t : ℝ) :
    finslerIsoperimetricProfile n (reverseFinsler F) 𝔪 t =
      finslerIsoperimetricProfile n F 𝔪 t := by
  have hrev_back : ∀ E : Set M, finslerBackwardMinkowskiContent n (reverseFinsler F) 𝔪 E =
      finslerForwardMinkowskiContent n F 𝔪 E := fun E ↦ by
    rw [finslerBackwardMinkowskiContent_def, finslerForwardMinkowskiContent_def]
    simp_rw [show ∀ ε : ℝ, finslerBackwardThickening n (reverseFinsler F) E ε =
      finslerForwardThickening n F E ε from fun ε ↦ by ext; simp [finslerDist_reverseFinsler hF]]
  rw [finslerIsoperimetricProfile_def, finslerIsoperimetricProfile_def]
  refine iInf_congr fun E ↦ iInf_congr fun _ ↦ iInf_congr fun _ ↦ ?_
  rw [← finslerBackwardMinkowskiContent_eq_forward_reverseFinsler hF, hrev_back E, min_comm]
  exact le_antisymm (le_iInf fun hf ↦ le_iInf fun hb ↦ iInf_le_of_le hb (iInf_le _ hf))
    (le_iInf fun hb ↦ le_iInf fun hf ↦ iInf_le_of_le hf (iInf_le _ hb))

private lemma finslerIsoperimetricProfile_eq_zero_of_thickening_subset
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : MeasureTheory.Measure M)
    {E : Set M} (hE : MeasurableSet E) (hsubf : ∀ ε : ℝ, finslerForwardThickening n F E ε ⊆ E)
    (hsubb : ∀ ε : ℝ, finslerBackwardThickening n F E ε ⊆ E) :
    finslerIsoperimetricProfile n F 𝔪 (𝔪.real E) = 0 := by
  have hf : finslerForwardMinkowskiContent n F 𝔪 E = 0 := by
    rw [finslerForwardMinkowskiContent_def]
    simp_rw [tsub_eq_zero_of_le (measure_mono (hsubf _)), ENNReal.zero_div]
    exact Filter.liminf_const 0
  have hb : finslerBackwardMinkowskiContent n F 𝔪 E = 0 := by
    rw [finslerBackwardMinkowskiContent_def]
    simp_rw [tsub_eq_zero_of_le (measure_mono (hsubb _)), ENNReal.zero_div]
    exact Filter.liminf_const 0
  rw [finslerIsoperimetricProfile_def, ← nonpos_iff_eq_zero]
  refine iInf_le_of_le E (iInf_le_of_le hE (iInf_le_of_le rfl ?_))
  rw [hf, hb, min_self]
  exact iInf_le_of_le ENNReal.zero_lt_top (iInf_le _ ENNReal.zero_lt_top)

/-- At `t = 0`, the Finsler isoperimetric profile vanishes (`E = ∅`). -/
theorem finslerIsoperimetricProfile_zero
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : MeasureTheory.Measure M) :
    finslerIsoperimetricProfile n F 𝔪 0 = 0 := by
  rw [← measureReal_empty (μ := 𝔪)]
  exact finslerIsoperimetricProfile_eq_zero_of_thickening_subset F 𝔪 MeasurableSet.empty
    (fun _ _ hx ↦ (mem_finslerForwardThickening_iff.mp hx).choose_spec.1)
    (fun _ _ hx ↦ (mem_finslerBackwardThickening_iff.mp hx).choose_spec.1)

/-- At `t = 𝔪.real Set.univ`, the Finsler isoperimetric profile vanishes (`E = Set.univ`). -/
theorem finslerIsoperimetricProfile_measureReal_univ
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : MeasureTheory.Measure M) :
    finslerIsoperimetricProfile n F 𝔪 (𝔪.real Set.univ) = 0 :=
  finslerIsoperimetricProfile_eq_zero_of_thickening_subset F 𝔪 MeasurableSet.univ
    (fun _ ↦ subset_univ _) (fun _ ↦ subset_univ _)
end ProfileProperties

/-! ### 3. Repaired isoperimetric differential comparison and concentration -/

private lemma le_add_of_monotoneOn_forall_exists_step {h : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hmono : MonotoneOn h (Icc 0 r))
    (hstep : ∀ s ∈ Ico 0 r, ∀ c : ℝ, 0 < c → c < 1 →
      ∃ ε ∈ Ioo 0 (r - s), h s + c * ε ≤ h (s + ε)) : h 0 + r ≤ h r := by
  have hc_bound : ∀ c : ℝ, 0 < c → c < 1 → h 0 + c * r ≤ h r := by
    intro c hc0 hc1
    let S : Set ℝ := {s ∈ Icc 0 r | h 0 + c * s ≤ h s}
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hr.le⟩, by ring_nf; exact le_rfl⟩
    have hbdd : BddAbove S := ⟨r, fun s hs ↦ hs.1.2⟩
    let sStar : ℝ := sSup S
    have hsStar_nn : 0 ≤ sStar := le_csSup hbdd h0S
    have hsStar_le : sStar ≤ r := csSup_le ⟨0, h0S⟩ fun s hs ↦ hs.1.2
    have hsStar_mem : sStar ∈ S := by
      refine ⟨⟨hsStar_nn, hsStar_le⟩, ?_⟩
      by_contra hlt; push Not at hlt
      let δ : ℝ := (h 0 + c * sStar - h sStar) / c
      obtain ⟨s, hsS, hs_gt⟩ :=
        (lt_csSup_iff hbdd ⟨0, h0S⟩).mp (sub_lt_self sStar (div_pos (sub_pos.mpr hlt) hc0))
      have hhs_le : h s ≤ h sStar := hmono hsS.1 ⟨hsStar_nn, hsStar_le⟩ (le_csSup hbdd hsS)
      have hmul : c * (sStar - s) < h 0 + c * sStar - h sStar :=
        (mul_lt_mul_of_pos_left (by linarith : sStar - s < δ) hc0).trans_eq
          (mul_div_cancel₀ _ hc0.ne')
      linarith [hsS.2]
    rcases hsStar_le.eq_or_lt with heq_r | hlt_r
    · simpa [heq_r] using hsStar_mem.2
    · obtain ⟨ε, ⟨hε_pos, hε_lt⟩, hε_step⟩ := hstep sStar ⟨hsStar_nn, hlt_r⟩ c hc0 hc1
      linarith [le_csSup hbdd (⟨⟨by linarith, by linarith⟩, by linarith [hsStar_mem.2]⟩ :
        sStar + ε ∈ S)]
  by_contra hlt; push Not at hlt
  have h0_le : h 0 ≤ h r := hmono ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr.le
  let c : ℝ := ((h r - h 0) / r + 1) / 2
  have hc0 : 0 < c := by dsimp [c]; linarith [div_nonneg (sub_nonneg.mpr h0_le) hr.le]
  have hc1 : c < 1 := by dsimp [c]; linarith [(div_lt_one hr).mpr (by linarith : h r - h 0 < r)]
  have hle := hc_bound c hc0 hc1
  have heq : h 0 + c * r = (h r + (h 0 + r)) / 2 := by dsimp [c]; field_simp [hr.ne']; ring
  linarith

section IsoperimetricComparison
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- Differential comparison for forward thickenings on any connected smooth finite-measure Finsler
manifold `(M, F, 𝔪)` (without `[CompactSpace M]`) admitting a finite reversibility bound
`F x (-y) ≤ Λ * F x y` (`0 < Λ`). -/
theorem finsler_forward_isoperimetric_comparison_of_reversibility
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {Λ : ℝ} (hΛ : 0 < Λ) (hrev : ∀ (x : M) (y : TangentSpace (𝓡 n) x), F x (-y) ≤ Λ * F x y)
    {𝔪 : MeasureTheory.Measure M} (hfin : IsFiniteMeasure 𝔪)
    {I : Set ℝ} (hI_open : IsOpen I) {φ φInv : ℝ → ℝ}
    (hφ_diff : DifferentiableOn ℝ φ I) (hφ_mono : StrictMonoOn φ I)
    (hφ_deriv_pos : ∀ t ∈ I, 0 < deriv φ t)
    (hφInv : ∀ u ∈ Ioo 0 (𝔪.real Set.univ), φInv u ∈ I ∧ φ (φInv u) = u)
    (hiso : ∀ u ∈ Ioo 0 (𝔪.real Set.univ),
      ENNReal.ofReal (deriv φ (φInv u)) ≤ finslerIsoperimetricProfile n F 𝔪 u)
    {E : Set M} (hE : MeasurableSet E) (hE_pos : 0 < 𝔪.real E) {r : ℝ} (hr : 0 < r)
    (hEr_lt : 𝔪.real (finslerForwardThickening n F E r) < 𝔪.real Set.univ) :
    φInv (𝔪.real E) + r ≤ φInv (𝔪.real (finslerForwardThickening n F E r)) := by
  let v : ℝ → ℝ := fun s ↦ if s ≤ 0 then 𝔪.real E else 𝔪.real (finslerForwardThickening n F E s)
  have hv0 : v 0 = 𝔪.real E := by simp [v]
  have hvr : v r = 𝔪.real (finslerForwardThickening n F E r) :=
    ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hr hle).elim
  have hv_mono : Monotone v := by
    intro s₁ s₂ hs; dsimp [v]; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact measureReal_mono (subset_finslerForwardThickening hF E (lt_of_not_ge h2))
    · exact False.elim (h1 (hs.trans h2))
    · refine measureReal_mono fun x hx ↦ ?_
      obtain ⟨z, hzE, hzx⟩ := mem_finslerForwardThickening_iff.mp hx
      exact mem_finslerForwardThickening_iff.mpr ⟨z, hzE, hzx.trans_le hs⟩
  have hv_mem : ∀ s ∈ Icc 0 r, v s ∈ Ioo 0 (𝔪.real Set.univ) := fun s hs ↦
    ⟨lt_of_lt_of_le hE_pos (hv0 ▸ hv_mono hs.1), lt_of_le_of_lt (hvr ▸ hv_mono hs.2) hEr_lt⟩
  have hφInv_mono : MonotoneOn φInv (Ioo 0 (𝔪.real Set.univ)) := by
    intro u₁ hu₁ u₂ hu₂ hu; by_contra hlt; push Not at hlt
    have h1 := hφ_mono (hφInv u₂ hu₂).1 (hφInv u₁ hu₁).1 hlt
    rw [(hφInv u₂ hu₂).2, (hφInv u₁ hu₁).2] at h1; linarith
  let h : ℝ → ℝ := fun s ↦ φInv (v s)
  have hh_mono : MonotoneOn h (Icc 0 r) := fun s₁ hs₁ s₂ hs₂ hs ↦
    hφInv_mono (hv_mem s₁ hs₁) (hv_mem s₂ hs₂) (hv_mono hs)
  have hliminf : ∀ s ∈ Ico 0 r, ENNReal.ofReal (deriv φ (h s)) ≤ Filter.liminf
      (fun ε : ℝ ↦ ENNReal.ofReal (v (s + ε) - v s) / ENNReal.ofReal ε) (𝓝[>] 0) := by
    intro s hs
    have hus : v s ∈ Ioo 0 (𝔪.real Set.univ) := hv_mem s ⟨hs.1, hs.2.le⟩
    let Es : Set M := if s = 0 then E else finslerForwardThickening n F E s
    have hEs_meas : MeasurableSet Es := by
      dsimp [Es]; split_ifs; exacts [hE, (isOpen_finslerForwardThickening hF E s).measurableSet]
    have hvs_eq : v s = 𝔪.real Es := by
      dsimp [v, Es]; split_ifs with h1 h2 h2
      exacts [rfl, False.elim (h2 (le_antisymm h1 hs.1)), False.elim (h1 (h2 ▸ le_rfl)), rfl]
    have hle_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (𝔪 (finslerForwardThickening n F Es ε) - 𝔪 Es) / ENNReal.ofReal ε ≤
          ENNReal.ofReal (v (s + ε) - v s) / ENNReal.ofReal ε := by
      refine eventually_nhdsWithin_of_forall fun ε hε ↦ ?_
      have hε_pos : 0 < ε := mem_Ioi.mp hε
      have hsε_pos : 0 < s + ε := add_pos_of_nonneg_of_pos hs.1 hε_pos
      have hsub2 : finslerForwardThickening n F Es ε ⊆
          finslerForwardThickening n F E (s + ε) := by
        dsimp [Es]; split_ifs with hs0
        · rw [hs0, zero_add]
        · exact finslerForwardThickening_finslerForwardThickening_subset hF E s ε
      have hsub1 : Es ⊆ finslerForwardThickening n F E (s + ε) :=
        (subset_finslerForwardThickening hF Es hε_pos).trans hsub2
      rw [show ENNReal.ofReal (v (s + ε) - v s) =
          𝔪 (finslerForwardThickening n F E (s + ε)) - 𝔪 Es by
        rw [hvs_eq, show v (s + ε) = 𝔪.real (finslerForwardThickening n F E (s + ε)) from
          ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hsε_pos hle).elim,
          measureReal_def, measureReal_def,
          ← ENNReal.toReal_sub_of_le (measure_mono hsub1) (measure_ne_top 𝔪 _),
          ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top 𝔪 _))]]
      exact ENNReal.div_le_div_right (tsub_le_tsub_right (measure_mono hsub2) _) _
    calc
      ENNReal.ofReal (deriv φ (h s)) ≤ finslerIsoperimetricProfile n F 𝔪 (v s) := hiso _ hus
      _ ≤ finslerForwardMinkowskiContent n F 𝔪 Es :=
        hvs_eq ▸ (finslerIsoperimetricProfile_le_min_of_reversibility hF hΛ hrev 𝔪 hEs_meas).trans
          (min_le_left _ _)
      _ ≤ Filter.liminf (fun ε : ℝ ↦ ENNReal.ofReal (v (s + ε) - v s) /
            ENNReal.ofReal ε) (𝓝[>] 0) :=
        finslerForwardMinkowskiContent_def F 𝔪 Es ▸ Filter.liminf_le_liminf hle_ev
  have hstep : ∀ s ∈ Ico 0 r, ∀ c : ℝ, 0 < c → c < 1 →
      ∃ ε ∈ Ioo 0 (r - s), h s + c * ε ≤ h (s + ε) := by
    intro s hs c hc0 hc1
    have hus : v s ∈ Ioo 0 (𝔪.real Set.univ) := hv_mem s ⟨hs.1, hs.2.le⟩
    let t : ℝ := h s; have htI : t ∈ I := (hφInv (v s) hus).1
    have hφt : φ t = v s := (hφInv (v s) hus).2
    let d : ℝ := deriv φ t; have hd_pos : 0 < d := hφ_deriv_pos t htI
    let c' : ℝ := (c + 1) / 2
    have hc_lt_c' : c < c' := by dsimp [c']; linarith
    have hc'_lt_1 : c' < 1 := by dsimp [c']; linarith
    have hc'_pos : 0 < c' := lt_trans hc0 hc_lt_c'
    have hderiv_t : HasDerivAt φ d (t + c * 0) := by
      rw [mul_zero, add_zero]
      exact ((hφ_diff t htI).differentiableAt (hI_open.mem_nhds htI)).hasDerivAt
    have hcomp_deriv : HasDerivAt (fun ε : ℝ ↦ φ (t + c * ε)) (d * c) 0 :=
      hderiv_t.comp 0 (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add t)
    have htend_slope : Tendsto (fun ε : ℝ ↦ (φ (t + c * ε) - φ t) / ε) (𝓝[>] 0) (𝓝 (c * d)) := by
      simpa [mul_comm d c, div_eq_inv_mul, smul_eq_mul, add_zero] using
        hcomp_deriv.tendsto_slope_zero_right
    have hev_phi : ∀ᶠ ε : ℝ in 𝓝[>] 0, φ (t + c * ε) - φ t < c' * d * ε := by
      filter_upwards [(tendsto_order.mp htend_slope).2 (c' * d)
        (mul_lt_mul_of_pos_right hc_lt_c' hd_pos), self_mem_nhdsWithin] with ε hε1 hε_pos
      exact (div_lt_iff₀ (mem_Ioi.mp hε_pos)).mp hε1
    have hev_in_I : ∀ᶠ ε : ℝ in 𝓝[>] 0, t + c * ε ∈ I :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0).mono_left
        nhdsWithin_le_nhds (hI_open.mem_nhds (by simpa using htI))
    have hlt_liminf := lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr (by nlinarith : c' * d < d)) (hliminf s hs)
    rw [Filter.liminf_eq, lt_sSup_iff] at hlt_liminf; obtain ⟨b, hb_ev, hb_gt⟩ := hlt_liminf
    have hev_v : ∀ᶠ ε : ℝ in 𝓝[>] 0, c' * d * ε ≤ v (s + ε) - v s := by
      filter_upwards [hb_ev, self_mem_nhdsWithin] with ε hεb hε_pos
      have h2 : ENNReal.ofReal (c' * d * ε) ≤ ENNReal.ofReal (v (s + ε) - v s) := by
        rw [ENNReal.ofReal_mul (mul_pos hc'_pos hd_pos).le]
        exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (mem_Ioi.mp hε_pos)).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mp (hb_gt.le.trans hεb)
      exact (ENNReal.ofReal_le_ofReal_iff
        (sub_nonneg.mpr (hv_mono (le_add_of_nonneg_right (mem_Ioi.mp hε_pos).le)))).mp h2
    have hev_all : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (r - s) ∧
        φ (t + c * ε) - φ t < c' * d * ε ∧ t + c * ε ∈ I ∧ c' * d * ε ≤ v (s + ε) - v s := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs.2), hev_phi, hev_in_I, hev_v] with
        ε h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    obtain ⟨ε, hε_Ioo, hε_phi, hε_I, hε_v⟩ := hev_all.exists
    refine ⟨ε, hε_Ioo, ?_⟩
    have husε := hv_mem (s + ε) ⟨by linarith [hs.1, hε_Ioo.1], by linarith [hε_Ioo.2]⟩
    have hφ_le : φ (t + c * ε) ≤ φ (h (s + ε)) := by rw [(hφInv _ husε).2]; linarith
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge hφ_le (hφ_mono (hφInv _ husε).1 hε_I hgt)
  simpa [h, hv0, hvr] using le_add_of_monotoneOn_forall_exists_step hr hh_mono hstep

/-- Differential comparison for forward thickenings on any connected smooth finite-measure Finsler
manifold `(M, F, 𝔪)` (without `[CompactSpace M]`), assuming that the profile lower bound
`I_𝔪(u) ≥ φ'(φInv(u))` holds directly against the forward Minkowski content `𝔪⁺(A)` for all
Borel thickenings `A` of measure `u` (or equivalently under any finite reversibility bound). -/
theorem finsler_forward_isoperimetric_comparison
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : MeasureTheory.Measure M} (hfin : IsFiniteMeasure 𝔪)
    {I : Set ℝ} (hI_open : IsOpen I) {φ φInv : ℝ → ℝ}
    (hφ_diff : DifferentiableOn ℝ φ I) (hφ_mono : StrictMonoOn φ I)
    (hφ_deriv_pos : ∀ t ∈ I, 0 < deriv φ t)
    (hφInv : ∀ u ∈ Ioo 0 (𝔪.real Set.univ), φInv u ∈ I ∧ φ (φInv u) = u)
    (hiso : ∀ u ∈ Ioo 0 (𝔪.real Set.univ),
      ENNReal.ofReal (deriv φ (φInv u)) ≤
        ⨅ (A : Set M) (_ : MeasurableSet A) (_ : 𝔪.real A = u),
          finslerForwardMinkowskiContent n F 𝔪 A)
    {E : Set M} (hE : MeasurableSet E) (hE_pos : 0 < 𝔪.real E) {r : ℝ} (hr : 0 < r)
    (hEr_lt : 𝔪.real (finslerForwardThickening n F E r) < 𝔪.real Set.univ) :
    φInv (𝔪.real E) + r ≤ φInv (𝔪.real (finslerForwardThickening n F E r)) := by
  let v : ℝ → ℝ := fun s ↦ if s ≤ 0 then 𝔪.real E else 𝔪.real (finslerForwardThickening n F E s)
  have hv0 : v 0 = 𝔪.real E := by simp [v]
  have hvr : v r = 𝔪.real (finslerForwardThickening n F E r) :=
    ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hr hle).elim
  have hv_mono : Monotone v := by
    intro s₁ s₂ hs; dsimp [v]; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact measureReal_mono (subset_finslerForwardThickening hF E (lt_of_not_ge h2))
    · exact False.elim (h1 (hs.trans h2))
    · refine measureReal_mono fun x hx ↦ ?_
      obtain ⟨z, hzE, hzx⟩ := mem_finslerForwardThickening_iff.mp hx
      exact mem_finslerForwardThickening_iff.mpr ⟨z, hzE, hzx.trans_le hs⟩
  have hv_mem : ∀ s ∈ Icc 0 r, v s ∈ Ioo 0 (𝔪.real Set.univ) := fun s hs ↦
    ⟨lt_of_lt_of_le hE_pos (hv0 ▸ hv_mono hs.1), lt_of_le_of_lt (hvr ▸ hv_mono hs.2) hEr_lt⟩
  have hφInv_mono : MonotoneOn φInv (Ioo 0 (𝔪.real Set.univ)) := by
    intro u₁ hu₁ u₂ hu₂ hu; by_contra hlt; push Not at hlt
    have h1 := hφ_mono (hφInv u₂ hu₂).1 (hφInv u₁ hu₁).1 hlt
    rw [(hφInv u₂ hu₂).2, (hφInv u₁ hu₁).2] at h1; linarith
  let h : ℝ → ℝ := fun s ↦ φInv (v s)
  have hh_mono : MonotoneOn h (Icc 0 r) := fun s₁ hs₁ s₂ hs₂ hs ↦
    hφInv_mono (hv_mem s₁ hs₁) (hv_mem s₂ hs₂) (hv_mono hs)
  have hliminf : ∀ s ∈ Ico 0 r, ENNReal.ofReal (deriv φ (h s)) ≤ Filter.liminf
      (fun ε : ℝ ↦ ENNReal.ofReal (v (s + ε) - v s) / ENNReal.ofReal ε) (𝓝[>] 0) := by
    intro s hs
    have hus : v s ∈ Ioo 0 (𝔪.real Set.univ) := hv_mem s ⟨hs.1, hs.2.le⟩
    let Es : Set M := if s = 0 then E else finslerForwardThickening n F E s
    have hEs_meas : MeasurableSet Es := by
      dsimp [Es]; split_ifs; exacts [hE, (isOpen_finslerForwardThickening hF E s).measurableSet]
    have hvs_eq : v s = 𝔪.real Es := by
      dsimp [v, Es]; split_ifs with h1 h2 h2
      exacts [rfl, False.elim (h2 (le_antisymm h1 hs.1)), False.elim (h1 (h2 ▸ le_rfl)), rfl]
    have hle_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (𝔪 (finslerForwardThickening n F Es ε) - 𝔪 Es) / ENNReal.ofReal ε ≤
          ENNReal.ofReal (v (s + ε) - v s) / ENNReal.ofReal ε := by
      refine eventually_nhdsWithin_of_forall fun ε hε ↦ ?_
      have hε_pos : 0 < ε := mem_Ioi.mp hε
      have hsε_pos : 0 < s + ε := add_pos_of_nonneg_of_pos hs.1 hε_pos
      have hsub2 : finslerForwardThickening n F Es ε ⊆
          finslerForwardThickening n F E (s + ε) := by
        dsimp [Es]; split_ifs with hs0
        · rw [hs0, zero_add]
        · exact finslerForwardThickening_finslerForwardThickening_subset hF E s ε
      have hsub1 : Es ⊆ finslerForwardThickening n F E (s + ε) :=
        (subset_finslerForwardThickening hF Es hε_pos).trans hsub2
      rw [show ENNReal.ofReal (v (s + ε) - v s) =
          𝔪 (finslerForwardThickening n F E (s + ε)) - 𝔪 Es by
        rw [hvs_eq, show v (s + ε) = 𝔪.real (finslerForwardThickening n F E (s + ε)) from
          ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hsε_pos hle).elim,
          measureReal_def, measureReal_def,
          ← ENNReal.toReal_sub_of_le (measure_mono hsub1) (measure_ne_top 𝔪 _),
          ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top 𝔪 _))]]
      exact ENNReal.div_le_div_right (tsub_le_tsub_right (measure_mono hsub2) _) _
    calc
      ENNReal.ofReal (deriv φ (h s))
          ≤ ⨅ (A : Set M) (_ : MeasurableSet A) (_ : 𝔪.real A = v s),
              finslerForwardMinkowskiContent n F 𝔪 A := hiso _ hus
      _ ≤ finslerForwardMinkowskiContent n F 𝔪 Es :=
        iInf_le_of_le Es (iInf_le_of_le hEs_meas (iInf_le _ hvs_eq.symm))
      _ ≤ Filter.liminf (fun ε : ℝ ↦ ENNReal.ofReal (v (s + ε) - v s) /
            ENNReal.ofReal ε) (𝓝[>] 0) :=
        finslerForwardMinkowskiContent_def F 𝔪 Es ▸ Filter.liminf_le_liminf hle_ev
  have hstep : ∀ s ∈ Ico 0 r, ∀ c : ℝ, 0 < c → c < 1 →
      ∃ ε ∈ Ioo 0 (r - s), h s + c * ε ≤ h (s + ε) := by
    intro s hs c hc0 hc1
    have hus : v s ∈ Ioo 0 (𝔪.real Set.univ) := hv_mem s ⟨hs.1, hs.2.le⟩
    let t : ℝ := h s; have htI : t ∈ I := (hφInv (v s) hus).1
    have hφt : φ t = v s := (hφInv (v s) hus).2
    let d : ℝ := deriv φ t; have hd_pos : 0 < d := hφ_deriv_pos t htI
    let c' : ℝ := (c + 1) / 2
    have hc_lt_c' : c < c' := by dsimp [c']; linarith
    have hc'_lt_1 : c' < 1 := by dsimp [c']; linarith
    have hc'_pos : 0 < c' := lt_trans hc0 hc_lt_c'
    have hderiv_t : HasDerivAt φ d (t + c * 0) := by
      rw [mul_zero, add_zero]
      exact ((hφ_diff t htI).differentiableAt (hI_open.mem_nhds htI)).hasDerivAt
    have hcomp_deriv : HasDerivAt (fun ε : ℝ ↦ φ (t + c * ε)) (d * c) 0 :=
      hderiv_t.comp 0 (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add t)
    have htend_slope : Tendsto (fun ε : ℝ ↦ (φ (t + c * ε) - φ t) / ε) (𝓝[>] 0) (𝓝 (c * d)) := by
      simpa [mul_comm d c, div_eq_inv_mul, smul_eq_mul, add_zero] using
        hcomp_deriv.tendsto_slope_zero_right
    have hev_phi : ∀ᶠ ε : ℝ in 𝓝[>] 0, φ (t + c * ε) - φ t < c' * d * ε := by
      filter_upwards [(tendsto_order.mp htend_slope).2 (c' * d)
        (mul_lt_mul_of_pos_right hc_lt_c' hd_pos), self_mem_nhdsWithin] with ε hε1 hε_pos
      exact (div_lt_iff₀ (mem_Ioi.mp hε_pos)).mp hε1
    have hev_in_I : ∀ᶠ ε : ℝ in 𝓝[>] 0, t + c * ε ∈ I :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0).mono_left
        nhdsWithin_le_nhds (hI_open.mem_nhds (by simpa using htI))
    have hlt_liminf := lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr (by nlinarith : c' * d < d)) (hliminf s hs)
    rw [Filter.liminf_eq, lt_sSup_iff] at hlt_liminf; obtain ⟨b, hb_ev, hb_gt⟩ := hlt_liminf
    have hev_v : ∀ᶠ ε : ℝ in 𝓝[>] 0, c' * d * ε ≤ v (s + ε) - v s := by
      filter_upwards [hb_ev, self_mem_nhdsWithin] with ε hεb hε_pos
      have h2 : ENNReal.ofReal (c' * d * ε) ≤ ENNReal.ofReal (v (s + ε) - v s) := by
        rw [ENNReal.ofReal_mul (mul_pos hc'_pos hd_pos).le]
        exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (mem_Ioi.mp hε_pos)).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mp (hb_gt.le.trans hεb)
      exact (ENNReal.ofReal_le_ofReal_iff
        (sub_nonneg.mpr (hv_mono (le_add_of_nonneg_right (mem_Ioi.mp hε_pos).le)))).mp h2
    have hev_all : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (r - s) ∧
        φ (t + c * ε) - φ t < c' * d * ε ∧ t + c * ε ∈ I ∧ c' * d * ε ≤ v (s + ε) - v s := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs.2), hev_phi, hev_in_I, hev_v] with
        ε h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    obtain ⟨ε, hε_Ioo, hε_phi, hε_I, hε_v⟩ := hev_all.exists
    refine ⟨ε, hε_Ioo, ?_⟩
    have husε := hv_mem (s + ε) ⟨by linarith [hs.1, hε_Ioo.1], by linarith [hε_Ioo.2]⟩
    have hφ_le : φ (t + c * ε) ≤ φ (h (s + ε)) := by rw [(hφInv _ husε).2]; linarith
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge hφ_le (hφ_mono (hφInv _ husε).1 hε_I hgt)
  simpa [h, hv0, hvr] using le_add_of_monotoneOn_forall_exists_step hr hh_mono hstep

/-- Differential comparison for forward thickenings on any connected smooth finite-measure Finsler
manifold (compact case). -/
theorem finsler_forward_isoperimetric_comparison_of_compact [CompactSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : MeasureTheory.Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪)
    {I : Set ℝ} (hI_open : IsOpen I) {φ φInv : ℝ → ℝ}
    (hφ_diff : DifferentiableOn ℝ φ I) (hφ_mono : StrictMonoOn φ I)
    (hφ_deriv_pos : ∀ t ∈ I, 0 < deriv φ t)
    (hφInv : ∀ u ∈ Ioo 0 (𝔪.real Set.univ), φInv u ∈ I ∧ φ (φInv u) = u)
    (hiso : ∀ u ∈ Ioo 0 (𝔪.real Set.univ),
      ENNReal.ofReal (deriv φ (φInv u)) ≤ finslerIsoperimetricProfile n F 𝔪 u)
    {E : Set M} (hE : MeasurableSet E) (hE_pos : 0 < 𝔪.real E) {r : ℝ} (hr : 0 < r)
    (hEr_lt : 𝔪.real (finslerForwardThickening n F E r) < 𝔪.real Set.univ) :
    φInv (𝔪.real E) + r ≤ φInv (𝔪.real (finslerForwardThickening n F E r)) := by
  obtain ⟨Λ, hΛ1, hrev⟩ := hF.exists_reversibility_bound
  exact finsler_forward_isoperimetric_comparison_of_reversibility hF (zero_lt_one.trans_le hΛ1)
    hrev ⟨h𝔪.measure_univ_lt_top⟩ hI_open hφ_diff hφ_mono hφ_deriv_pos hφInv hiso hE hE_pos hr
    hEr_lt

/-- Backward-thickening differential comparison on a connected smooth Finsler manifold (not
assumed compact) with finite reversibility `F x (-y) ≤ Λ * F x y` (`0 < Λ`). -/
theorem finsler_backward_isoperimetric_comparison_of_reversibility
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {Λ : ℝ} (hΛ : 0 < Λ) (hrev : ∀ (x : M) (y : TangentSpace (𝓡 n) x), F x (-y) ≤ Λ * F x y)
    {𝔪 : MeasureTheory.Measure M} (hfin : IsFiniteMeasure 𝔪)
    {I : Set ℝ} (hI_open : IsOpen I) {φ φInv : ℝ → ℝ} (hφ_diff : DifferentiableOn ℝ φ I)
    (hφ_mono : StrictMonoOn φ I) (hφ_deriv_pos : ∀ t ∈ I, 0 < deriv φ t)
    (hφInv : ∀ u ∈ Ioo 0 (𝔪.real Set.univ), φInv u ∈ I ∧ φ (φInv u) = u)
    (hiso : ∀ u ∈ Ioo 0 (𝔪.real Set.univ),
      ENNReal.ofReal (deriv φ (φInv u)) ≤ finslerIsoperimetricProfile n F 𝔪 u)
    {E : Set M} (hE : MeasurableSet E) (hE_pos : 0 < 𝔪.real E) {r : ℝ} (hr : 0 < r)
    (hEr_lt : 𝔪.real (finslerBackwardThickening n F E r) < 𝔪.real Set.univ) :
    φInv (𝔪.real E) + r ≤ φInv (𝔪.real (finslerBackwardThickening n F E r)) := by
  have hrev_rev : ∀ (x : M) (y : TangentSpace (𝓡 n) x),
      reverseFinsler F x (-y) ≤ Λ * reverseFinsler F x y := fun x y ↦ by
    simpa [reverseFinsler_apply] using hrev x (-y)
  rw [finslerBackwardThickening_eq_forwardThickening_reverseFinsler hF] at hEr_lt ⊢
  exact finsler_forward_isoperimetric_comparison_of_reversibility hF.reverse hΛ hrev_rev hfin
    hI_open hφ_diff hφ_mono hφ_deriv_pos hφInv (fun u hu ↦
      (finslerIsoperimetricProfile_reverseFinsler hF 𝔪 u).symm ▸ hiso u hu) hE hE_pos hr hEr_lt

/-- Differential comparison for backward thickenings on any connected smooth finite-measure Finsler
manifold (without `[CompactSpace M]`), assuming `I_𝔪(u) ≥ φ'(φInv(u))` against backward
Minkowski content `𝔪⁻(A)`. -/
theorem finsler_backward_isoperimetric_comparison
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : MeasureTheory.Measure M} (hfin : IsFiniteMeasure 𝔪)
    {I : Set ℝ} (hI_open : IsOpen I) {φ φInv : ℝ → ℝ} (hφ_diff : DifferentiableOn ℝ φ I)
    (hφ_mono : StrictMonoOn φ I) (hφ_deriv_pos : ∀ t ∈ I, 0 < deriv φ t)
    (hφInv : ∀ u ∈ Ioo 0 (𝔪.real Set.univ), φInv u ∈ I ∧ φ (φInv u) = u)
    (hiso : ∀ u ∈ Ioo 0 (𝔪.real Set.univ),
      ENNReal.ofReal (deriv φ (φInv u)) ≤
        ⨅ (A : Set M) (_ : MeasurableSet A) (_ : 𝔪.real A = u),
          finslerBackwardMinkowskiContent n F 𝔪 A)
    {E : Set M} (hE : MeasurableSet E) (hE_pos : 0 < 𝔪.real E) {r : ℝ} (hr : 0 < r)
    (hEr_lt : 𝔪.real (finslerBackwardThickening n F E r) < 𝔪.real Set.univ) :
    φInv (𝔪.real E) + r ≤ φInv (𝔪.real (finslerBackwardThickening n F E r)) := by
  have hiso' : ∀ u ∈ Ioo 0 (𝔪.real Set.univ),
      ENNReal.ofReal (deriv φ (φInv u)) ≤
        ⨅ (A : Set M) (_ : MeasurableSet A) (_ : 𝔪.real A = u),
          finslerForwardMinkowskiContent n (reverseFinsler F) 𝔪 A := fun u hu ↦ by
    simpa only [← finslerBackwardMinkowskiContent_eq_forward_reverseFinsler hF] using hiso u hu
  rw [finslerBackwardThickening_eq_forwardThickening_reverseFinsler hF] at hEr_lt ⊢
  exact finsler_forward_isoperimetric_comparison hF.reverse hfin hI_open hφ_diff hφ_mono
    hφ_deriv_pos hφInv hiso' hE hE_pos hr hEr_lt

/-- Backward-thickening differential comparison on a compact manifold over an open set `I ⊆ ℝ`
under `0 < 𝔪.real E` and `𝔪.real (B⁻(E, r)) < 𝔪.real Set.univ`. -/
theorem finsler_backward_isoperimetric_comparison_of_compact [CompactSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : MeasureTheory.Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) {I : Set ℝ}
    (hI_open : IsOpen I) {φ φInv : ℝ → ℝ} (hφ_diff : DifferentiableOn ℝ φ I)
    (hφ_mono : StrictMonoOn φ I) (hφ_deriv_pos : ∀ t ∈ I, 0 < deriv φ t)
    (hφInv : ∀ u ∈ Ioo 0 (𝔪.real Set.univ), φInv u ∈ I ∧ φ (φInv u) = u)
    (hiso : ∀ u ∈ Ioo 0 (𝔪.real Set.univ),
      ENNReal.ofReal (deriv φ (φInv u)) ≤ finslerIsoperimetricProfile n F 𝔪 u)
    {E : Set M} (hE : MeasurableSet E) (hE_pos : 0 < 𝔪.real E) {r : ℝ} (hr : 0 < r)
    (hEr_lt : 𝔪.real (finslerBackwardThickening n F E r) < 𝔪.real Set.univ) :
    φInv (𝔪.real E) + r ≤ φInv (𝔪.real (finslerBackwardThickening n F E r)) := by
  obtain ⟨Λ, hΛ1, hrev⟩ := hF.exists_reversibility_bound
  exact finsler_backward_isoperimetric_comparison_of_reversibility hF (zero_lt_one.trans_le hΛ1)
    hrev ⟨h𝔪.measure_univ_lt_top⟩ hI_open hφ_diff hφ_mono hφ_deriv_pos hφInv hiso hE hE_pos hr
    hEr_lt

/-- Combined forward and backward differential comparison (Lemma 5.1) on any
connected smooth finite-measure Finsler manifold (without `[CompactSpace M]`), assuming that
`φ'(φInv(u))` bounds both forward and backward Minkowski contents from below. Notice that on
non-compact non-reversible manifolds, the infimum defining `I_𝔪` restricts to sets with both
`𝔪⁺(E) < ⊤` and `𝔪⁻(E) < ⊤`; finite reversibility
(`finsler_min_isoperimetric_comparison_of_reversibility`) or compactness
(`finsler_min_isoperimetric_comparison_of_compact`) eliminates that asymmetry. -/
theorem finsler_min_isoperimetric_comparison
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : MeasureTheory.Measure M} (hfin : IsFiniteMeasure 𝔪)
    {I : Set ℝ} (hI_open : IsOpen I) {φ φInv : ℝ → ℝ} (hφ_diff : DifferentiableOn ℝ φ I)
    (hφ_mono : StrictMonoOn φ I) (hφ_deriv_pos : ∀ t ∈ I, 0 < deriv φ t)
    (hφInv : ∀ u ∈ Ioo 0 (𝔪.real Set.univ), φInv u ∈ I ∧ φ (φInv u) = u)
    (hiso_fwd : ∀ u ∈ Ioo 0 (𝔪.real Set.univ),
      ENNReal.ofReal (deriv φ (φInv u)) ≤
        ⨅ (A : Set M) (_ : MeasurableSet A) (_ : 𝔪.real A = u),
          finslerForwardMinkowskiContent n F 𝔪 A)
    (hiso_bwd : ∀ u ∈ Ioo 0 (𝔪.real Set.univ),
      ENNReal.ofReal (deriv φ (φInv u)) ≤
        ⨅ (A : Set M) (_ : MeasurableSet A) (_ : 𝔪.real A = u),
          finslerBackwardMinkowskiContent n F 𝔪 A)
    {E : Set M} (hE : MeasurableSet E) (hE_pos : 0 < 𝔪.real E) {r : ℝ} (hr : 0 < r)
    (hEf_lt : 𝔪.real (finslerForwardThickening n F E r) < 𝔪.real Set.univ)
    (hEb_lt : 𝔪.real (finslerBackwardThickening n F E r) < 𝔪.real Set.univ) :
    φInv (𝔪.real E) + r ≤ min (φInv (𝔪.real (finslerForwardThickening n F E r)))
      (φInv (𝔪.real (finslerBackwardThickening n F E r))) :=
  le_min (finsler_forward_isoperimetric_comparison hF hfin hI_open hφ_diff hφ_mono
      hφ_deriv_pos hφInv hiso_fwd hE hE_pos hr hEf_lt)
    (finsler_backward_isoperimetric_comparison hF hfin hI_open hφ_diff hφ_mono
      hφ_deriv_pos hφInv hiso_bwd hE hE_pos hr hEb_lt)

/-- Combined forward and backward differential comparison (Lemma 5.1) on any
connected smooth finite-measure Finsler manifold (not assumed compact) with finite reversibility
`F x (-y) ≤ Λ * F x y` (`0 < Λ`). -/
theorem finsler_min_isoperimetric_comparison_of_reversibility
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {Λ : ℝ} (hΛ : 0 < Λ) (hrev : ∀ (x : M) (y : TangentSpace (𝓡 n) x), F x (-y) ≤ Λ * F x y)
    {𝔪 : MeasureTheory.Measure M} (hfin : IsFiniteMeasure 𝔪)
    {I : Set ℝ} (hI_open : IsOpen I) {φ φInv : ℝ → ℝ} (hφ_diff : DifferentiableOn ℝ φ I)
    (hφ_mono : StrictMonoOn φ I) (hφ_deriv_pos : ∀ t ∈ I, 0 < deriv φ t)
    (hφInv : ∀ u ∈ Ioo 0 (𝔪.real Set.univ), φInv u ∈ I ∧ φ (φInv u) = u)
    (hiso : ∀ u ∈ Ioo 0 (𝔪.real Set.univ),
      ENNReal.ofReal (deriv φ (φInv u)) ≤ finslerIsoperimetricProfile n F 𝔪 u)
    {E : Set M} (hE : MeasurableSet E) (hE_pos : 0 < 𝔪.real E) {r : ℝ} (hr : 0 < r)
    (hEf_lt : 𝔪.real (finslerForwardThickening n F E r) < 𝔪.real Set.univ)
    (hEb_lt : 𝔪.real (finslerBackwardThickening n F E r) < 𝔪.real Set.univ) :
    φInv (𝔪.real E) + r ≤ min (φInv (𝔪.real (finslerForwardThickening n F E r)))
      (φInv (𝔪.real (finslerBackwardThickening n F E r))) :=
  le_min (finsler_forward_isoperimetric_comparison_of_reversibility hF hΛ hrev hfin hI_open
      hφ_diff hφ_mono hφ_deriv_pos hφInv hiso hE hE_pos hr hEf_lt)
    (finsler_backward_isoperimetric_comparison_of_reversibility hF hΛ hrev hfin hI_open
      hφ_diff hφ_mono hφ_deriv_pos hφInv hiso hE hE_pos hr hEb_lt)

/-- Combined forward and backward differential comparison on a compact manifold over an open set
`I ⊆ ℝ` under `0 < 𝔪.real E` and interior thickening bounds
`𝔪.real (B^{±}(E, r)) < 𝔪.real Set.univ`. -/
theorem finsler_min_isoperimetric_comparison_of_compact [CompactSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : MeasureTheory.Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) {I : Set ℝ}
    (hI_open : IsOpen I) {φ φInv : ℝ → ℝ} (hφ_diff : DifferentiableOn ℝ φ I)
    (hφ_mono : StrictMonoOn φ I) (hφ_deriv_pos : ∀ t ∈ I, 0 < deriv φ t)
    (hφInv : ∀ u ∈ Ioo 0 (𝔪.real Set.univ), φInv u ∈ I ∧ φ (φInv u) = u)
    (hiso : ∀ u ∈ Ioo 0 (𝔪.real Set.univ),
      ENNReal.ofReal (deriv φ (φInv u)) ≤ finslerIsoperimetricProfile n F 𝔪 u)
    {E : Set M} (hE : MeasurableSet E) (hE_pos : 0 < 𝔪.real E) {r : ℝ} (hr : 0 < r)
    (hEf_lt : 𝔪.real (finslerForwardThickening n F E r) < 𝔪.real Set.univ)
    (hEb_lt : 𝔪.real (finslerBackwardThickening n F E r) < 𝔪.real Set.univ) :
    φInv (𝔪.real E) + r ≤ min (φInv (𝔪.real (finslerForwardThickening n F E r)))
      (φInv (𝔪.real (finslerBackwardThickening n F E r))) :=
  le_min (finsler_forward_isoperimetric_comparison_of_compact hF h𝔪 hI_open hφ_diff hφ_mono
      hφ_deriv_pos hφInv hiso hE hE_pos hr hEf_lt)
    (finsler_backward_isoperimetric_comparison_of_compact hF h𝔪 hI_open hφ_diff hφ_mono
      hφ_deriv_pos hφInv hiso hE hE_pos hr hEb_lt)

/-- Upper bound `α_{(M, F, 𝔪)}(r) ≤ 1 - φ(φInv(1 / 2) + r)` for the concentration function on any
connected smooth Finsler probability manifold (without `[CompactSpace M]`) when `φ'(φInv(u))`
bounds both forward and backward Minkowski contents on `(0, 1)`. -/
theorem finsler_concentrationFunction_le_of_isoperimetricProfile_on
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : MeasureTheory.Measure M} [IsProbabilityMeasure 𝔪]
    {I : Set ℝ} (hI_open : IsOpen I) {φ φInv : ℝ → ℝ}
    (hφ_diff : DifferentiableOn ℝ φ I) (hφ_mono : StrictMonoOn φ I)
    (hφ_deriv_pos : ∀ t ∈ I, 0 < deriv φ t) (hφ_maps : ∀ t ∈ I, φ t ∈ Ioo (0 : ℝ) 1)
    (hφInv : ∀ u ∈ Ioo (0 : ℝ) 1, φInv u ∈ I ∧ φ (φInv u) = u)
    (hiso_fwd : ∀ u ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (deriv φ (φInv u)) ≤
        ⨅ (A : Set M) (_ : MeasurableSet A) (_ : 𝔪.real A = u),
          finslerForwardMinkowskiContent n F 𝔪 A)
    (hiso_bwd : ∀ u ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (deriv φ (φInv u)) ≤
        ⨅ (A : Set M) (_ : MeasurableSet A) (_ : 𝔪.real A = u),
          finslerBackwardMinkowskiContent n F 𝔪 A)
    {r : ℝ} (hr : 0 < r) (hrI : φInv (1 / 2) + r ∈ I) :
    concentrationFunction (finslerDist n F) 𝔪 r ≤ 1 - φ (φInv (1 / 2) + r) := by
  have huniv : 𝔪.real Set.univ = 1 := probReal_univ
  have hφInv' : ∀ u ∈ Ioo 0 (𝔪.real Set.univ), φInv u ∈ I ∧ φ (φInv u) = u := by rwa [huniv]
  have hφ_lt_one : φ (φInv (1 / 2) + r) < 1 := (hφ_maps _ hrI).2
  have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hφInv_mono : MonotoneOn φInv (Ioo 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hu; by_contra hlt; push Not at hlt
    have h1 := hφ_mono (hφInv u₂ hu₂).1 (hφInv u₁ hu₁).1 hlt
    rw [(hφInv u₂ hu₂).2, (hφInv u₁ hu₁).2] at h1; linarith
  rw [concentrationFunction_le_iff]; intro E hE hE_half
  rw [forwardThickening_finslerDist_eq, backwardThickening_finslerDist_eq]
  have hE_pos : 0 < 𝔪.real E := by linarith
  have hthick_ge : ∀ {F' : Π x : M, TangentSpace (𝓡 n) x → ℝ}, IsFinslerStructure n F' →
      (∀ u ∈ Ioo 0 (𝔪.real Set.univ),
        ENNReal.ofReal (deriv φ (φInv u)) ≤
          ⨅ (A : Set M) (_ : MeasurableSet A) (_ : 𝔪.real A = u),
            finslerForwardMinkowskiContent n F' 𝔪 A) →
      φ (φInv (1 / 2) + r) ≤ 𝔪.real (finslerForwardThickening n F' E r) := by
    intro F' hF' hisoF'
    rcases lt_or_ge (𝔪.real (finslerForwardThickening n F' E r)) 1 with hlt1 | hge1
    · have hsub : E ⊆ finslerForwardThickening n F' E r :=
        subset_finslerForwardThickening hF' E hr
      have hE_lt1 : 𝔪.real E < 1 := lt_of_le_of_lt (measureReal_mono hsub) hlt1
      have hcmp := finsler_forward_isoperimetric_comparison hF'
        (inferInstance : IsFiniteMeasure 𝔪) hI_open hφ_diff hφ_mono hφ_deriv_pos hφInv'
        hisoF' hE hE_pos hr (huniv.symm ▸ hlt1)
      have hle_arg : φInv (1 / 2) + r ≤ φInv (𝔪.real (finslerForwardThickening n F' E r)) := by
        linarith [hφInv_mono hhalf_mem ⟨hE_pos, hE_lt1⟩ hE_half, hcmp]
      have hmem_out : 𝔪.real (finslerForwardThickening n F' E r) ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le hE_pos (measureReal_mono hsub), hlt1⟩
      exact (hφ_mono.monotoneOn hrI (hφInv _ hmem_out).1 hle_arg).trans_eq (hφInv _ hmem_out).2
    · exact hφ_lt_one.le.trans hge1
  have hiso_fwd' : ∀ u ∈ Ioo 0 (𝔪.real Set.univ),
      ENNReal.ofReal (deriv φ (φInv u)) ≤
        ⨅ (A : Set M) (_ : MeasurableSet A) (_ : 𝔪.real A = u),
          finslerForwardMinkowskiContent n F 𝔪 A := by rwa [huniv]
  have hiso_bwd' : ∀ u ∈ Ioo 0 (𝔪.real Set.univ),
      ENNReal.ofReal (deriv φ (φInv u)) ≤
        ⨅ (A : Set M) (_ : MeasurableSet A) (_ : 𝔪.real A = u),
          finslerForwardMinkowskiContent n (reverseFinsler F) 𝔪 A := fun u hu ↦ by
    simpa only [← finslerBackwardMinkowskiContent_eq_forward_reverseFinsler hF] using
      hiso_bwd u (huniv ▸ hu)
  have hfwd_ge := hthick_ge hF hiso_fwd'
  have hback_ge : φ (φInv (1 / 2) + r) ≤ 𝔪.real (finslerBackwardThickening n F E r) := by
    rw [finslerBackwardThickening_eq_forwardThickening_reverseFinsler hF]
    exact hthick_ge hF.reverse hiso_bwd'
  linarith [le_min hfwd_ge hback_ge]

/-- Upper bound `α_{(M, F, 𝔪)}(r) ≤ 1 - φ(φInv(1 / 2) + r)` for the concentration function on any
connected smooth Finsler probability manifold (not assumed compact) with finite reversibility
`F x (-y) ≤ Λ * F x y` (`0 < Λ`), open `I ⊆ ℝ`, `I_𝔪 ≥ φ' ∘ φInv` on `(0, 1)`, and
`φInv(1 / 2) + r ∈ I`. -/
theorem finsler_concentrationFunction_le_of_isoperimetricProfile_on_of_reversibility
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {Λ : ℝ} (hΛ : 0 < Λ) (hrev : ∀ (x : M) (y : TangentSpace (𝓡 n) x), F x (-y) ≤ Λ * F x y)
    {𝔪 : MeasureTheory.Measure M} [IsProbabilityMeasure 𝔪]
    {I : Set ℝ} (hI_open : IsOpen I) {φ φInv : ℝ → ℝ}
    (hφ_diff : DifferentiableOn ℝ φ I) (hφ_mono : StrictMonoOn φ I)
    (hφ_deriv_pos : ∀ t ∈ I, 0 < deriv φ t) (hφ_maps : ∀ t ∈ I, φ t ∈ Ioo (0 : ℝ) 1)
    (hφInv : ∀ u ∈ Ioo (0 : ℝ) 1, φInv u ∈ I ∧ φ (φInv u) = u)
    (hiso : ∀ u ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (deriv φ (φInv u)) ≤ finslerIsoperimetricProfile n F 𝔪 u)
    {r : ℝ} (hr : 0 < r) (hrI : φInv (1 / 2) + r ∈ I) :
    concentrationFunction (finslerDist n F) 𝔪 r ≤ 1 - φ (φInv (1 / 2) + r) := by
  have huniv : 𝔪.real Set.univ = 1 := probReal_univ
  have hφInv' : ∀ u ∈ Ioo 0 (𝔪.real Set.univ), φInv u ∈ I ∧ φ (φInv u) = u := by rwa [huniv]
  have hφ_lt_one : φ (φInv (1 / 2) + r) < 1 := (hφ_maps _ hrI).2
  have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hφInv_mono : MonotoneOn φInv (Ioo 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hu; by_contra hlt; push Not at hlt
    have h1 := hφ_mono (hφInv u₂ hu₂).1 (hφInv u₁ hu₁).1 hlt
    rw [(hφInv u₂ hu₂).2, (hφInv u₁ hu₁).2] at h1; linarith
  rw [concentrationFunction_le_iff]; intro E hE hE_half
  rw [forwardThickening_finslerDist_eq, backwardThickening_finslerDist_eq]
  have hE_pos : 0 < 𝔪.real E := by linarith
  have hthick_ge : ∀ {F' : Π x : M, TangentSpace (𝓡 n) x → ℝ}, IsFinslerStructure n F' →
      (∀ (x : M) (y : TangentSpace (𝓡 n) x), F' x (-y) ≤ Λ * F' x y) →
      (∀ u ∈ Ioo 0 (𝔪.real Set.univ),
        ENNReal.ofReal (deriv φ (φInv u)) ≤ finslerIsoperimetricProfile n F' 𝔪 u) →
      φ (φInv (1 / 2) + r) ≤ 𝔪.real (finslerForwardThickening n F' E r) := by
    intro F' hF' hrev' hisoF'
    rcases lt_or_ge (𝔪.real (finslerForwardThickening n F' E r)) 1 with hlt1 | hge1
    · have hsub : E ⊆ finslerForwardThickening n F' E r :=
        subset_finslerForwardThickening hF' E hr
      have hE_lt1 : 𝔪.real E < 1 := lt_of_le_of_lt (measureReal_mono hsub) hlt1
      have hcmp := finsler_forward_isoperimetric_comparison_of_reversibility hF' hΛ hrev'
        (inferInstance : IsFiniteMeasure 𝔪) hI_open hφ_diff hφ_mono hφ_deriv_pos hφInv'
        hisoF' hE hE_pos hr (huniv.symm ▸ hlt1)
      have hle_arg : φInv (1 / 2) + r ≤ φInv (𝔪.real (finslerForwardThickening n F' E r)) := by
        linarith [hφInv_mono hhalf_mem ⟨hE_pos, hE_lt1⟩ hE_half, hcmp]
      have hmem_out : 𝔪.real (finslerForwardThickening n F' E r) ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le hE_pos (measureReal_mono hsub), hlt1⟩
      exact (hφ_mono.monotoneOn hrI (hφInv _ hmem_out).1 hle_arg).trans_eq (hφInv _ hmem_out).2
    · exact hφ_lt_one.le.trans hge1
  have hiso' : ∀ u ∈ Ioo 0 (𝔪.real Set.univ),
      ENNReal.ofReal (deriv φ (φInv u)) ≤ finslerIsoperimetricProfile n F 𝔪 u := by rwa [huniv]
  have hfwd_ge := hthick_ge hF hrev hiso'
  have hback_ge : φ (φInv (1 / 2) + r) ≤ 𝔪.real (finslerBackwardThickening n F E r) := by
    have hrev_rev : ∀ (x : M) (y : TangentSpace (𝓡 n) x),
        reverseFinsler F x (-y) ≤ Λ * reverseFinsler F x y := fun x y ↦ by
      simpa [reverseFinsler_apply] using hrev x (-y)
    rw [finslerBackwardThickening_eq_forwardThickening_reverseFinsler hF]
    exact hthick_ge hF.reverse hrev_rev fun u hu ↦
      (finslerIsoperimetricProfile_reverseFinsler hF 𝔪 u).symm ▸ hiso' u hu
  linarith [le_min hfwd_ge hback_ge]

/-- Upper bound `α_{(M, F, 𝔪)}(r) ≤ 1 - φ(φInv(1 / 2) + r)` for the concentration function on a
compact connected smooth Finsler probability manifold whenever `I_𝔪 ≥ φ' ∘ φInv` on `(0, 1)` and
`φInv(1 / 2) + r ∈ I`. -/
theorem finsler_concentrationFunction_le_of_isoperimetricProfile_on_of_compact [CompactSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : MeasureTheory.Measure M} [IsProbabilityMeasure 𝔪]
    {I : Set ℝ} (hI_open : IsOpen I) {φ φInv : ℝ → ℝ}
    (hφ_diff : DifferentiableOn ℝ φ I) (hφ_mono : StrictMonoOn φ I)
    (hφ_deriv_pos : ∀ t ∈ I, 0 < deriv φ t) (hφ_maps : ∀ t ∈ I, φ t ∈ Ioo (0 : ℝ) 1)
    (hφInv : ∀ u ∈ Ioo (0 : ℝ) 1, φInv u ∈ I ∧ φ (φInv u) = u)
    (hiso : ∀ u ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (deriv φ (φInv u)) ≤ finslerIsoperimetricProfile n F 𝔪 u)
    {r : ℝ} (hr : 0 < r) (hrI : φInv (1 / 2) + r ∈ I) :
    concentrationFunction (finslerDist n F) 𝔪 r ≤ 1 - φ (φInv (1 / 2) + r) := by
  obtain ⟨Λ, hΛ1, hrev⟩ := hF.exists_reversibility_bound
  exact finsler_concentrationFunction_le_of_isoperimetricProfile_on_of_reversibility
    hF (zero_lt_one.trans_le hΛ1) hrev hI_open hφ_diff hφ_mono hφ_deriv_pos hφ_maps hφInv hiso hr
    hrI

/-- Global upper bound `α_{(M, F, 𝔪)}(r) ≤ 1 - φ(φInv(1 / 2) + r)` for all `r > 0` on any
connected smooth Finsler probability manifold (without `[CompactSpace M]`) when `φ : ℝ → (0, 1)` is
differentiable and strictly increasing with `0 < φ'` and `φ'(φInv(u))` bounds both forward and
backward Minkowski contents on `(0, 1)`. -/
theorem finsler_concentrationFunction_le_of_isoperimetricProfile
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : MeasureTheory.Measure M} [IsProbabilityMeasure 𝔪]
    {φ φInv : ℝ → ℝ} (hφ_diff : Differentiable ℝ φ) (hφ_mono : StrictMono φ)
    (hφ_deriv_pos : ∀ t : ℝ, 0 < deriv φ t) (hφ_mem : ∀ t : ℝ, φ t ∈ Ioo (0 : ℝ) 1)
    (hφInv : ∀ u ∈ Ioo (0 : ℝ) 1, φ (φInv u) = u)
    (hiso_fwd : ∀ u ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (deriv φ (φInv u)) ≤
        ⨅ (A : Set M) (_ : MeasurableSet A) (_ : 𝔪.real A = u),
          finslerForwardMinkowskiContent n F 𝔪 A)
    (hiso_bwd : ∀ u ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (deriv φ (φInv u)) ≤
        ⨅ (A : Set M) (_ : MeasurableSet A) (_ : 𝔪.real A = u),
          finslerBackwardMinkowskiContent n F 𝔪 A)
    {r : ℝ} (hr : 0 < r) :
    concentrationFunction (finslerDist n F) 𝔪 r ≤ 1 - φ (φInv (1 / 2) + r) :=
  finsler_concentrationFunction_le_of_isoperimetricProfile_on hF isOpen_univ
    hφ_diff.differentiableOn (hφ_mono.strictMonoOn Set.univ) (fun t _ ↦ hφ_deriv_pos t)
    (fun t _ ↦ hφ_mem t) (fun u hu ↦ ⟨mem_univ _, hφInv u hu⟩) hiso_fwd hiso_bwd hr (mem_univ _)

/-- Global upper bound `α_{(M, F, 𝔪)}(r) ≤ 1 - φ(φInv(1 / 2) + r)` for all `r > 0` on any
connected smooth Finsler probability manifold (not assumed compact) with finite reversibility
`F x (-y) ≤ Λ * F x y` (`0 < Λ`), when `φ : ℝ → (0, 1)` is differentiable and strictly increasing
with `0 < φ'` and `I_𝔪 ≥ φ' ∘ φInv`. -/
theorem finsler_concentrationFunction_le_of_isoperimetricProfile_of_reversibility
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {Λ : ℝ} (hΛ : 0 < Λ) (hrev : ∀ (x : M) (y : TangentSpace (𝓡 n) x), F x (-y) ≤ Λ * F x y)
    {𝔪 : MeasureTheory.Measure M} [IsProbabilityMeasure 𝔪]
    {φ φInv : ℝ → ℝ} (hφ_diff : Differentiable ℝ φ) (hφ_mono : StrictMono φ)
    (hφ_deriv_pos : ∀ t : ℝ, 0 < deriv φ t) (hφ_mem : ∀ t : ℝ, φ t ∈ Ioo (0 : ℝ) 1)
    (hφInv : ∀ u ∈ Ioo (0 : ℝ) 1, φ (φInv u) = u)
    (hiso : ∀ u ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (deriv φ (φInv u)) ≤ finslerIsoperimetricProfile n F 𝔪 u)
    {r : ℝ} (hr : 0 < r) :
    concentrationFunction (finslerDist n F) 𝔪 r ≤ 1 - φ (φInv (1 / 2) + r) :=
  finsler_concentrationFunction_le_of_isoperimetricProfile_on_of_reversibility hF hΛ hrev
    isOpen_univ hφ_diff.differentiableOn (hφ_mono.strictMonoOn Set.univ)
    (fun t _ ↦ hφ_deriv_pos t) (fun t _ ↦ hφ_mem t) (fun u hu ↦ ⟨mem_univ _, hφInv u hu⟩) hiso hr
    (mem_univ _)

/-- Global upper bound `α_{(M, F, 𝔪)}(r) ≤ 1 - φ(φInv(1 / 2) + r)` for all `r > 0` on a compact
connected smooth Finsler probability manifold when `φ : ℝ → (0, 1)` is differentiable and strictly
increasing with `0 < φ'` and `I_𝔪 ≥ φ' ∘ φInv`. -/
theorem finsler_concentrationFunction_le_of_isoperimetricProfile_of_compact [CompactSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : MeasureTheory.Measure M} [IsProbabilityMeasure 𝔪]
    {φ φInv : ℝ → ℝ} (hφ_diff : Differentiable ℝ φ) (hφ_mono : StrictMono φ)
    (hφ_deriv_pos : ∀ t : ℝ, 0 < deriv φ t) (hφ_mem : ∀ t : ℝ, φ t ∈ Ioo (0 : ℝ) 1)
    (hφInv : ∀ u ∈ Ioo (0 : ℝ) 1, φ (φInv u) = u)
    (hiso : ∀ u ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (deriv φ (φInv u)) ≤ finslerIsoperimetricProfile n F 𝔪 u)
    {r : ℝ} (hr : 0 < r) :
    concentrationFunction (finslerDist n F) 𝔪 r ≤ 1 - φ (φInv (1 / 2) + r) :=
  finsler_concentrationFunction_le_of_isoperimetricProfile_on_of_compact hF isOpen_univ
    hφ_diff.differentiableOn (hφ_mono.strictMonoOn Set.univ) (fun t _ ↦ hφ_deriv_pos t)
    (fun t _ ↦ hφ_mem t) (fun u hu ↦ ⟨mem_univ _, hφInv u hu⟩) hiso hr (mem_univ _)
end IsoperimetricComparison

end Papers.arxiv_2512_00703
