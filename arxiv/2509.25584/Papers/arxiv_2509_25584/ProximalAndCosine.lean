module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Hartman, Vidhata Jayaraman, Moulik
   Choraria, Akhil Bhimaraju, Lav R. Varshney, "Skip-It? Theoretical Conditions for Layer
   Skipping in Vision-Language Models", arXiv:2509.25584 (v1), https://arxiv.org/abs/2509.25584.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2509_25584.Definitions

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Cosine-to-$L^2$ Identities, Proximal-to-Geometric Redundancy, and Sharpness Counterexamples

Formalization of the squared triangle and three-term norm inequalities, the unit-sphere identity
relating cosine distance to squared Euclidean distance, the layer-cake tail-integration bound
showing that proximal redundancy implies geometric redundancy, and concrete Euclidean-space
counterexamples witnessing the exact threshold and strictness hypotheses from Hartman, Jayaraman,
Choraria, Bhimaraju, and Varshney, "Skip-It? Theoretical Conditions for Layer Skipping in
Vision-Language Models" (`arXiv:2509.25584v1`).

## Main declarations

- `Papers.arxiv_2509_25584.dist_sq_le_two_mul_add_two_mul`,
  `Papers.arxiv_2509_25584.norm_sub_sq_le_two_mul_add_two_mul`: squared triangle inequality via
  AM–GM.
- `Papers.arxiv_2509_25584.norm_sub_sq_eq_two_mul_cosineDist`,
  `Papers.arxiv_2509_25584.aestronglyMeasurable_cosineDist`,
  `Papers.arxiv_2509_25584.integrable_cosineDist`,
  `Papers.arxiv_2509_25584.memLp_two_of_ae_norm_eq_one`,
  `Papers.arxiv_2509_25584.integral_norm_sub_sq_eq_two_mul_integral_cosineDist`,
  `Papers.arxiv_2509_25584.integral_norm_sub_sq_lt_of_geometricRedundant`: relating cosine
  distance on the unit sphere to squared $L^2$ distance.
- `Papers.arxiv_2509_25584.norm_add_three_sq_le`: three-term squared norm bound.
- `Papers.arxiv_2509_25584.integral_lt_of_prob_gt_lt`,
  `Papers.arxiv_2509_25584.isGeometricRedundant_of_prob_gt_lt`,
  `Papers.arxiv_2509_25584.isGeometricRedundant_of_isProximalRedundant`: tail-integration
  bound showing proximal redundancy implies geometric redundancy.
- `Papers.arxiv_2509_25584.prop_probgeo_counterexample_of_gt_one`,
  `Papers.arxiv_2509_25584.thm_copying_strict_counterexample_of_zero_lip`,
  `Papers.arxiv_2509_25584.thm_empcopy_strict_counterexample_of_zero_err_and_lip`: concrete
  counterexamples on `EuclideanSpace ℝ (Fin 2)` witnessing the threshold `t < 1` and positive
  Lipschitz / estimation-error conditions for strict inequalities.

## Source correspondence

- Lemma 1 (`example_paper.tex:633–638`): `dist_sq_le_two_mul_add_two_mul`,
  `norm_sub_sq_le_two_mul_add_two_mul`
- Lemma 2 (`example_paper.tex:639–649`): `norm_sub_sq_eq_two_mul_cosineDist`,
  `integral_norm_sub_sq_eq_two_mul_integral_cosineDist`,
  `integral_norm_sub_sq_lt_of_geometricRedundant`
- Lemma 3 (`example_paper.tex:651–656`): `norm_add_three_sq_le`
- Proposition 1 (`example_paper.tex:225–228`, Appendix A.2 `674–686`):
  `integral_lt_of_prob_gt_lt`, `isGeometricRedundant_of_prob_gt_lt`,
  `isGeometricRedundant_of_isProximalRedundant`

## Formalization notes

- In Proposition 1 (`example_paper.tex:225–228`, `arXiv:2509.25584v1`), the implication requires
  the threshold bound `t < 1` (`prop_probgeo_counterexample_of_gt_one` exhibits unit-norm random
  vectors on `EuclideanSpace ℝ (Fin 2)` with `t = 2 > 1` and `ε = 1/2 > 0` satisfying all stated
  assumptions while `E[ρ(X, Y)] = 1 ≥ ε`).
- In Theorems 1 and 2 (`example_paper.tex:190–208`, `arXiv:2509.25584v1`), the strict
  inequality `<` requires at least one nonzero Lipschitz constant or nonzero estimator MSE
  (`thm_copying_strict_counterexample_of_zero_lip` and
  `thm_empcopy_strict_counterexample_of_zero_err_and_lip` show that when `α = β = 0` and
  estimator errors vanish, both sides equal `0`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2509_25584

/-! ### Elementary norm and cosine-distance lemmas -/

section NormAndCosine

/-- Squared triangle inequality via AM–GM: `d(x, y)² ≤ 2 d(x, z)² + 2 d(z, y)²` in any
pseudometric space. -/
theorem dist_sq_le_two_mul_add_two_mul {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    dist x y ^ 2 ≤ 2 * dist x z ^ 2 + 2 * dist z y ^ 2 := by
  have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
  have hsq : 0 ≤ (dist x z - dist z y) ^ 2 := sq_nonneg _
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- Squared triangle inequality via AM–GM in a seminormed additive commutative group:
`‖x - y‖² ≤ 2 ‖x - z‖² + 2 ‖z - y‖²`. -/
theorem norm_sub_sq_le_two_mul_add_two_mul {X : Type*} [SeminormedAddCommGroup X] (x y z : X) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x - z‖ ^ 2 + 2 * ‖z - y‖ ^ 2 := by
  simpa only [dist_eq_norm] using dist_sq_le_two_mul_add_two_mul x y z

/-- On unit-norm vectors in a real inner product space, `‖x - y‖² = 2 · cosineDist x y`. -/
theorem norm_sub_sq_eq_two_mul_cosineDist {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ ^ 2 = 2 * cosineDist x y := by
  rw [norm_sub_sq_real, hx, hy, cosineDist_of_norm_one hx hy]
  ring

/-- Almost everywhere strongly measurable vectors have almost everywhere strongly measurable
cosine distance. -/
@[fun_prop]
theorem aestronglyMeasurable_cosineDist {Ω H : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω} {X Y : Ω → H}
    (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P) :
    AEStronglyMeasurable (fun ω ↦ cosineDist (X ω) (Y ω)) P := by
  have hinner : AEStronglyMeasurable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) P :=
    continuous_inner.comp_aestronglyMeasurable (hX.prodMk hY)
  have hnorm : AEStronglyMeasurable (fun ω ↦ ‖X ω‖ * ‖Y ω‖) P := hX.norm.mul hY.norm
  have hdiv : AEStronglyMeasurable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ / (‖X ω‖ * ‖Y ω‖)) P :=
    (hinner.aemeasurable.div hnorm.aemeasurable).aestronglyMeasurable
  have hsub : AEStronglyMeasurable (fun ω ↦ 1 - ⟪X ω, Y ω⟫_ℝ / (‖X ω‖ * ‖Y ω‖)) P :=
    ((continuous_const (y := (1 : ℝ))).sub continuous_id).comp_aestronglyMeasurable hdiv
  simpa only [cosineDist_def] using hsub

/-- On a finite measure space, the cosine distance of two almost everywhere strongly measurable
vectors is integrable. -/
theorem integrable_cosineDist {Ω H : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → H}
    (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P) :
    Integrable (fun ω ↦ cosineDist (X ω) (Y ω)) P := by
  refine Integrable.of_bound (aestronglyMeasurable_cosineDist hX hY) 2 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (cosineDist_nonneg (X ω) (Y ω))]
  exact cosineDist_le_two (X ω) (Y ω)

/-- On a finite measure space, an almost everywhere strongly measurable vector that has unit norm
almost everywhere belongs to $L^2(P)$. -/
theorem memLp_two_of_ae_norm_eq_one {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → H}
    (hX : AEStronglyMeasurable X P) (hX1 : ∀ᵐ ω ∂P, ‖X ω‖ = 1) :
    MemLp X 2 P := by
  refine MemLp.of_bound hX 1 ?_
  filter_upwards [hX1] with ω hω
  exact hω.le

/-- For almost everywhere strongly measurable unit-norm random vectors on a probability space,
`‖X - Y‖²` is integrable and `E[‖X - Y‖²] = 2 E[cosineDist X Y]`. -/
theorem integral_norm_sub_sq_eq_two_mul_integral_cosineDist {Ω H : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → H} (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P)
    (hX1 : ∀ᵐ ω ∂P, ‖X ω‖ = 1) (hY1 : ∀ᵐ ω ∂P, ‖Y ω‖ = 1) :
    Integrable (fun ω ↦ ‖X ω - Y ω‖ ^ 2) P ∧
      ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P = 2 * ∫ ω, cosineDist (X ω) (Y ω) ∂P := by
  have hae : (fun ω ↦ ‖X ω - Y ω‖ ^ 2) =ᵐ[P] fun ω ↦ 2 * cosineDist (X ω) (Y ω) := by
    filter_upwards [hX1, hY1] with ω hx hy
    exact norm_sub_sq_eq_two_mul_cosineDist hx hy
  refine ⟨((integrable_cosineDist hX hY).const_mul 2).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_const_mul]

/-- Geometric `(ε / 2)`-redundancy under cosine distance implies integrability of `‖X - Y‖²` and
`E[‖X - Y‖²] < ε` for almost everywhere unit-norm random vectors on a probability space. -/
theorem integral_norm_sub_sq_lt_of_geometricRedundant {Ω H : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → H} (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P) {ε : ℝ}
    (hX1 : ∀ᵐ ω ∂P, ‖X ω‖ = 1) (hY1 : ∀ᵐ ω ∂P, ‖Y ω‖ = 1)
    (hgeo : IsGeometricRedundant cosineDist X Y P (ε / 2)) :
    Integrable (fun ω ↦ ‖X ω - Y ω‖ ^ 2) P ∧ ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P < ε := by
  obtain ⟨hint, heq⟩ := integral_norm_sub_sq_eq_two_mul_integral_cosineDist hX hY hX1 hY1
  rw [isGeometricRedundant_iff] at hgeo
  exact ⟨hint, by linarith [hgeo.2]⟩

/-- Three-term squared norm inequality: `‖a + b + c‖² ≤ 3 (‖a‖² + ‖b‖² + ‖c‖²)` in any
seminormed additive commutative group. -/
theorem norm_add_three_sq_le {X : Type*} [SeminormedAddCommGroup X] (a b c : X) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
    linarith [norm_add_le (a + b) c, norm_add_le a b]
  nlinarith [norm_nonneg (a + b + c), sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖),
    sq_nonneg (‖c‖ - ‖a‖)]

end NormAndCosine

/-! ### Proximal redundancy implies geometric redundancy -/

section ProximalToGeometric

/-- Tail-integration bound on `[0, 1]`: for a bounded `[0, 1]`-valued random variable `ρ(X, Y)`
and `t < 1`, if `P[ρ(X, Y) > t] < (ε - t) / (1 - t)` then `E[ρ(X, Y)] < ε`. -/
theorem integral_lt_of_prob_gt_lt {Ω 𝓧 : Type*} [MeasurableSpace Ω] (ρ : 𝓧 → 𝓧 → ℝ)
    (X Y : Ω → 𝓧) (P : Measure Ω) [IsProbabilityMeasure P]
    (h_meas : AEMeasurable (fun ω ↦ ρ (X ω) (Y ω)) P)
    (h_bdd : ∀ x y, 0 ≤ ρ x y ∧ ρ x y ≤ 1) {t ε : ℝ} (ht : t < 1)
    (h_prob : P.real {ω | t < ρ (X ω) (Y ω)} < (ε - t) / (1 - t)) :
    ∫ ω, ρ (X ω) (Y ω) ∂P < ε := by
  let f : Ω → ℝ := fun ω ↦ ρ (X ω) (Y ω)
  have hf_int : Integrable f P := by
    refine Integrable.of_bound h_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (h_bdd (X ω) (Y ω)).1]
    exact (h_bdd (X ω) (Y ω)).2
  have ht_pos_denom : 0 < 1 - t := sub_pos.mpr ht
  by_cases ht0 : t < 0
  · have huniv : {ω | t < ρ (X ω) (Y ω)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact lt_of_lt_of_le ht0 (h_bdd (X ω) (Y ω)).1
    have h1_lt : 1 < (ε - t) / (1 - t) := by
      calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
        _ = P.real {ω | t < ρ (X ω) (Y ω)} := by rw [huniv]
        _ < (ε - t) / (1 - t) := h_prob
    have h1_lt_eps : 1 < ε := by
      have hmul := (lt_div_iff₀ ht_pos_denom).1 h1_lt
      linarith
    have hint_le : ∫ ω, f ω ∂P ≤ 1 := by
      calc ∫ ω, f ω ∂P
          ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
            integral_mono hf_int (integrable_const (1 : ℝ)) fun ω ↦ (h_bdd (X ω) (Y ω)).2
        _ = 1 := by simp
    exact lt_of_le_of_lt hint_le h1_lt_eps
  · have ht_nonneg : 0 ≤ t := not_lt.mp ht0
    have h_layer : ∫ ω, f ω ∂P = ∫ s in Set.Ioc 0 1, P.real {ω | s ≤ f ω} :=
      hf_int.integral_eq_integral_Ioc_meas_le (ae_of_all _ fun ω ↦ (h_bdd (X ω) (Y ω)).1)
        (ae_of_all _ fun ω ↦ (h_bdd (X ω) (Y ω)).2)
    have h_ae : (fun s ↦ P.real {ω | s ≤ f ω}) =ᵐ[volume.restrict (Set.Ioc 0 1)]
        fun s ↦ P.real {ω | s < f ω} := by
      have h0 := meas_le_ae_eq_meas_lt P (volume.restrict (Set.Ioc (0 : ℝ) 1)) f
      filter_upwards [h0] with s hs
      exact congrArg ENNReal.toReal hs
    let g : ℝ → ℝ := fun s ↦ P.real {ω | s < f ω}
    have hg_anti : Antitone g := fun s₁ s₂ hst ↦
      measureReal_mono fun ω hω ↦ lt_of_le_of_lt hst hω
    have hg_int : IntegrableOn g (Set.Ioc 0 1) volume := by
      have h_fin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) :=
        ⟨by simp⟩
      refine Integrable.of_bound hg_anti.measurable.aestronglyMeasurable 1 (ae_of_all _ fun s ↦ ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have h_eq_lt : ∫ ω, f ω ∂P = ∫ s in Set.Ioc 0 1, g s :=
      h_layer.trans (integral_congr_ae h_ae)
    have h_split : ∫ s in Set.Ioc 0 1, g s =
        (∫ s in Set.Ioc 0 t, g s) + ∫ s in Set.Ioc t 1, g s := by
      have hIoc_eq : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 t ∪ Set.Ioc t 1 :=
        (Set.Ioc_union_Ioc_eq_Ioc ht_nonneg ht.le).symm
      rw [hIoc_eq]
      exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hg_int.mono_set (Set.Ioc_subset_Ioc_right ht.le))
        (hg_int.mono_set (Set.Ioc_subset_Ioc_left ht_nonneg))
    have h_left : ∫ s in Set.Ioc 0 t, g s ≤ t := by
      calc ∫ s in Set.Ioc 0 t, g s
          ≤ ∫ _ in Set.Ioc 0 t, (1 : ℝ) :=
            setIntegral_mono_on (hg_int.mono_set (Set.Ioc_subset_Ioc_right ht.le))
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
              fun _ _ ↦ measureReal_le_one
        _ = t := by
          simp [Real.volume_real_Ioc, sub_zero, max_eq_left ht_nonneg]
    have h_right : ∫ s in Set.Ioc t 1, g s ≤ (1 - t) * g t := by
      calc ∫ s in Set.Ioc t 1, g s
          ≤ ∫ _ in Set.Ioc t 1, g t :=
            setIntegral_mono_on (hg_int.mono_set (Set.Ioc_subset_Ioc_left ht_nonneg))
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
              fun s hs ↦ hg_anti hs.1.le
        _ = (1 - t) * g t := by
          simp [Real.volume_real_Ioc, max_eq_left ht_pos_denom.le]
    have h_bound : ∫ ω, f ω ∂P ≤ t + (1 - t) * P.real {ω | t < f ω} := by
      rw [h_eq_lt, h_split]
      exact add_le_add h_left h_right
    have h_strict : t + (1 - t) * P.real {ω | t < f ω} < ε := by
      have hmul : (1 - t) * P.real {ω | t < f ω} < ε - t := by
        rw [mul_comm]
        exact (lt_div_iff₀ ht_pos_denom).1 h_prob
      linarith
    exact lt_of_le_of_lt h_bound h_strict

/-- Symmetric form of `integral_lt_of_prob_gt_lt` expressed in terms of `IsGeometricRedundant`. -/
theorem isGeometricRedundant_of_prob_gt_lt {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    (ρ : 𝓧 → 𝓧 → ℝ) (Xprev Xcurr : Ω → 𝓧) (P : Measure Ω) [IsProbabilityMeasure P]
    (h_meas : AEMeasurable (fun ω ↦ ρ (Xprev ω) (Xcurr ω)) P)
    (hsymm : ∀ x y, ρ x y = ρ y x)
    (h_bdd : ∀ x y, 0 ≤ ρ x y ∧ ρ x y ≤ 1)
    {t ε : ℝ} (ht : t < 1)
    (h_prob : P.real {ω | t < ρ (Xcurr ω) (Xprev ω)} < (ε - t) / (1 - t)) :
    IsGeometricRedundant ρ Xprev Xcurr P ε := by
  rw [isGeometricRedundant_iff]
  have hf_int : Integrable (fun ω ↦ ρ (Xprev ω) (Xcurr ω)) P := by
    refine Integrable.of_bound h_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (h_bdd (Xprev ω) (Xcurr ω)).1]
    exact (h_bdd (Xprev ω) (Xcurr ω)).2
  have h_prob' : P.real {ω | t < ρ (Xprev ω) (Xcurr ω)} < (ε - t) / (1 - t) := by
    have hset : {ω | t < ρ (Xprev ω) (Xcurr ω)} = {ω | t < ρ (Xcurr ω) (Xprev ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hsymm (Xprev ω) (Xcurr ω)]
    rwa [hset]
  exact ⟨hf_int, integral_lt_of_prob_gt_lt ρ Xprev Xcurr P h_meas h_bdd ht h_prob'⟩

/-- Proximal redundancy `IsProximalRedundant ρ Xprev Xcurr P t δ` with `t < 1` and
`δ < (ε - t) / (1 - t)` implies geometric redundancy `IsGeometricRedundant ρ Xprev Xcurr P ε`. -/
theorem isGeometricRedundant_of_isProximalRedundant {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    (ρ : 𝓧 → 𝓧 → ℝ) (Xprev Xcurr : Ω → 𝓧) (P : Measure Ω) [IsProbabilityMeasure P]
    (h_meas : AEMeasurable (fun ω ↦ ρ (Xprev ω) (Xcurr ω)) P)
    (hsymm : ∀ x y, ρ x y = ρ y x)
    (h_bdd : ∀ x y, 0 ≤ ρ x y ∧ ρ x y ≤ 1)
    {t δ ε : ℝ} (ht : t < 1) (hδ : δ < (ε - t) / (1 - t))
    (hprox : IsProximalRedundant ρ Xprev Xcurr P t δ) :
    IsGeometricRedundant ρ Xprev Xcurr P ε := by
  have h_aem : AEMeasurable (fun ω ↦ ρ (Xcurr ω) (Xprev ω)) P := by
    simpa only [hsymm] using h_meas
  have h_null : NullMeasurableSet {ω | ρ (Xcurr ω) (Xprev ω) < t} P :=
    h_aem.nullMeasurable measurableSet_Iio
  have h_le_compl : P.real {ω | t < ρ (Xcurr ω) (Xprev ω)} ≤
      P.real {ω | ρ (Xcurr ω) (Xprev ω) < t}ᶜ := by
    refine measureReal_mono fun ω hω ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact not_lt.mpr (le_of_lt hω)
  rw [probReal_compl_eq_one_sub₀ h_null] at h_le_compl
  rw [isProximalRedundant_iff] at hprox
  have h_prob : P.real {ω | t < ρ (Xcurr ω) (Xprev ω)} < (ε - t) / (1 - t) := by linarith
  exact isGeometricRedundant_of_prob_gt_lt ρ Xprev Xcurr P h_meas hsymm h_bdd ht h_prob

end ProximalToGeometric

/-! ### Boundary counterexamples for threshold and strictness hypotheses -/

section BoundaryCounterexamples

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 2)` showing that when `t > 1`, a symmetric
`[0, 1]`-valued normalized cosine distance `ρ(x, y) = 2⁻¹ · cosineDist x y` and unit-norm random
vectors `X, Y` can satisfy `P[ρ(X, Y) > t] < (ε - t) / (1 - t)` with `ε > 0` and `1 - t ≠ 0`
while failing `E[ρ(X, Y)] < ε` and `IsGeometricRedundant ρ X Y P ε`. -/
theorem prop_probgeo_counterexample_of_gt_one :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 2)))
      (ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (X Y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (t ε : ℝ),
      IsProbabilityMeasure P ∧
      Measurable X ∧ Measurable Y ∧
      AEMeasurable (fun ω ↦ ρ (X ω) (Y ω)) P ∧
      (∀ ω, ‖X ω‖ = 1) ∧ (∀ ω, ‖Y ω‖ = 1) ∧
      (∀ x y, ρ x y = ρ y x) ∧
      (∀ x y, 0 ≤ ρ x y ∧ ρ x y ≤ 1) ∧
      0 < ε ∧ 1 - t ≠ 0 ∧
      P.real {ω | t < ρ (X ω) (Y ω)} < (ε - t) / (1 - t) ∧
      ¬ (∫ ω, ρ (X ω) (Y ω) ∂P < ε) ∧
      ¬ IsGeometricRedundant ρ X Y P ε := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hne₀ : ‖-e₀‖ = 1 := by simp [norm_neg, he₀]
  have hcos_opp : cosineDist e₀ (-e₀) = 2 := by
    rw [cosineDist_of_norm_one he₀ hne₀, inner_neg_right, real_inner_self_eq_norm_sq, he₀]
    norm_num
  let P : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac e₀
  let ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x y ↦ 2⁻¹ * cosineDist x y
  let X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  let Y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -e₀
  have hρ_val : ∀ ω, ρ (X ω) (Y ω) = 1 := fun _ ↦ by
    dsimp [ρ, X, Y]
    rw [hcos_opp]
    norm_num
  refine ⟨P, ρ, X, Y, 2, 2⁻¹, inferInstance, measurable_const, measurable_const, ?_,
    fun _ ↦ he₀, fun _ ↦ hne₀, ?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact (measurable_const (a := (1 : ℝ))).aemeasurable.congr
      (ae_of_all _ fun ω ↦ (hρ_val ω).symm)
  · intro x y
    dsimp [ρ]
    rw [cosineDist_symm]
  · intro x y
    dsimp [ρ]
    exact ⟨by linarith [cosineDist_nonneg x y], by linarith [cosineDist_le_two x y]⟩
  · have hempty : {ω | (2 : ℝ) < ρ (X ω) (Y ω)} = ∅ := by
      ext ω
      simp [hρ_val ω]
    rw [hempty, measureReal_empty]
    norm_num
  · simp only [hρ_val, integral_const, probReal_univ, smul_eq_mul, mul_one]
    norm_num
  · rw [isGeometricRedundant_iff]
    rintro ⟨_, hlt⟩
    simp only [hρ_val, integral_const, probReal_univ, smul_eq_mul, mul_one] at hlt
    linarith

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 2)` showing that when both Lipschitz
constants vanish (`α = 0, β = 0`), unit-norm random vectors `Xprev, Xcurr` with `ε = 1 > 0` can
satisfy `IsGeometricRedundant cosineDist Xprev Xcurr P (ε / 2)` and all regularity hypotheses
for optimal conditional expectations while failing the strict bound
`E[‖E[Z | Xcurr] - E[Z | Xprev]‖²] < 2 (α² + β²) ε`. -/
theorem thm_copying_strict_counterexample_of_zero_lip :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 2)))
      (Xprev Xcurr Z : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (α β ε : ℝ),
      IsProbabilityMeasure P ∧
      Integrable Z P ∧
      Measurable Xprev ∧ Measurable Xcurr ∧
      (∀ᵐ ω ∂P, ‖Xprev ω‖ = 1) ∧ (∀ᵐ ω ∂P, ‖Xcurr ω‖ = 1) ∧
      ((fun ω ↦ h (Xcurr ω) (Xprev ω)) =ᵐ[P]
        P[Z | MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance]) ∧
      0 ≤ α ∧ 0 ≤ β ∧
      (∀ x₁ x₂ y, ‖h x₁ y - h x₂ y‖ ≤ α * ‖x₁ - x₂‖) ∧
      (∀ x y₁ y₂, ‖h x y₁ - h x y₂‖ ≤ β * ‖y₁ - y₂‖) ∧
      0 < ε ∧
      IsGeometricRedundant cosineDist Xprev Xcurr P (ε / 2) ∧
      ¬ (∫ ω, ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
        P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P <
        2 * (α ^ 2 + β ^ 2) * ε) ∧
      ¬ IsFunctionalRedundant Z Xprev Xcurr P (2 * (α ^ 2 + β ^ 2) * ε) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hcos_self : cosineDist e₀ e₀ = 0 := by
    rw [cosineDist_of_norm_one he₀ he₀, real_inner_self_eq_norm_sq, he₀]
    norm_num
  let P : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac e₀
  let X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  let Z : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
  let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ 0
  refine ⟨P, X, X, Z, h, 0, 0, 1, inferInstance, integrable_zero _ _ _,
    measurable_const, measurable_const, ae_of_all _ fun _ ↦ he₀, ae_of_all _ fun _ ↦ he₀,
    ?_, le_rfl, le_rfl, ?_, ?_, zero_lt_one, ?_, ?_, ?_⟩
  · simp only [Z, h, condExp_zero]
    rfl
  · intro _ _ _
    simp [h]
  · intro _ _ _
    simp [h]
  · rw [isGeometricRedundant_iff]
    refine ⟨?_, ?_⟩
    · simpa only [X, hcos_self] using (integrable_const (0 : ℝ) : Integrable (fun _ ↦ (0 : ℝ)) P)
    · simp [X, hcos_self]
  · simp [Z, condExp_zero]
  · rw [isFunctionalRedundant_iff]
    rintro ⟨_, _, hlt⟩
    simp [Z, condExp_zero] at hlt

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 2)` showing that when both Lipschitz
constants and finite-sample estimation errors vanish (`η_curr = η_prev = 0`, `α = β = 0`),
unit-norm random vectors `Xprev, Xcurr` with `ε = 1 > 0` satisfy
`IsGeometricRedundant cosineDist Xprev Xcurr P (ε / 2)` while failing the strict empirical bound
`E[‖fHatCurr(Xcurr) - fHatPrev(Xprev)‖²] < 3 η_curr + 3 η_prev + 6 (α² + β²) ε`. -/
theorem thm_empcopy_strict_counterexample_of_zero_err_and_lip :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 2)))
      (Xprev Xcurr Z : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fHatCurr fStarCurr fHatPrev fStarPrev :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (α β ε : ℝ),
      IsProbabilityMeasure P ∧
      Integrable Z P ∧
      Measurable Xprev ∧ Measurable Xcurr ∧
      (∀ᵐ ω ∂P, ‖Xprev ω‖ = 1) ∧ (∀ᵐ ω ∂P, ‖Xcurr ω‖ = 1) ∧
      ((fun ω ↦ h (Xcurr ω) (Xprev ω)) =ᵐ[P]
        P[Z | MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance]) ∧
      0 ≤ α ∧ 0 ≤ β ∧
      (∀ x₁ x₂ y, ‖h x₁ y - h x₂ y‖ ≤ α * ‖x₁ - x₂‖) ∧
      (∀ x y₁ y₂, ‖h x y₁ - h x y₂‖ ≤ β * ‖y₁ - y₂‖) ∧
      MemLp (fun ω ↦ fHatCurr (Xcurr ω)) 2 P ∧
      MemLp (fun ω ↦ fHatPrev (Xprev ω)) 2 P ∧
      ((fun ω ↦ fStarCurr (Xcurr ω)) =ᵐ[P] P[Z | MeasurableSpace.comap Xcurr inferInstance]) ∧
      ((fun ω ↦ fStarPrev (Xprev ω)) =ᵐ[P] P[Z | MeasurableSpace.comap Xprev inferInstance]) ∧
      0 < ε ∧
      IsGeometricRedundant cosineDist Xprev Xcurr P (ε / 2) ∧
      ¬ (∫ ω, ‖fHatCurr (Xcurr ω) - fHatPrev (Xprev ω)‖ ^ 2 ∂P <
        3 * (∫ ω, ‖fHatCurr (Xcurr ω) - fStarCurr (Xcurr ω)‖ ^ 2 ∂P) +
          3 * (∫ ω, ‖fHatPrev (Xprev ω) - fStarPrev (Xprev ω)‖ ^ 2 ∂P) +
          6 * (α ^ 2 + β ^ 2) * ε) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hcos_self : cosineDist e₀ e₀ = 0 := by
    rw [cosineDist_of_norm_one he₀ he₀, real_inner_self_eq_norm_sq, he₀]
    norm_num
  let P : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac e₀
  let X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  let Z : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
  let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ 0
  let f0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  refine ⟨P, X, X, Z, h, f0, f0, f0, f0, 0, 0, 1, inferInstance, integrable_zero _ _ _,
    measurable_const, measurable_const, ae_of_all _ fun _ ↦ he₀, ae_of_all _ fun _ ↦ he₀,
    ?_, le_rfl, le_rfl, ?_, ?_, MemLp.zero, MemLp.zero, ?_, ?_, zero_lt_one, ?_, ?_⟩
  · simp only [Z, h, condExp_zero]
    rfl
  · intro _ _ _
    simp [h]
  · intro _ _ _
    simp [h]
  · simp only [Z, f0, condExp_zero]
    rfl
  · simp only [Z, f0, condExp_zero]
    rfl
  · rw [isGeometricRedundant_iff]
    refine ⟨?_, ?_⟩
    · simpa only [X, hcos_self] using (integrable_const (0 : ℝ) : Integrable (fun _ ↦ (0 : ℝ)) P)
    · simp [X, hcos_self]
  · simp [f0]

end BoundaryCounterexamples

end Papers.arxiv_2509_25584
