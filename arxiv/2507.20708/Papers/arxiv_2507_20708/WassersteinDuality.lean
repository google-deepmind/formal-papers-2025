module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Lafargue, Adriana Laurindo
   Monteiro, Emmanuelle Claeys, Laurent Risser, Jean-Michel Loubes, "Exposing the Illusion of
   Fairness: Auditing Vulnerabilities to Distributional Manipulation Attacks", arXiv:2507.20708
   (v3), https://arxiv.org/abs/2507.20708. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20708.WassersteinProjection
public import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Necessary and Sufficient Kantorovich Duality for Fairness Projection

Sharp necessary and sufficient characterizations (`iff`) of $2$-Wasserstein fairness projection
minimizers on nonempty compact metric spaces via Kantorovich optimal plans concentrated on the
best-response argmin set, together with singleton Monge recovery, under standard Lean axioms.

## Source correspondence & errata

* Repaired `thm:empirical` (`main_all.tex:279-293`) and `remark_ineq` (`main_all.tex:296-300`):
  `wassersteinEq_minimizer_iff_kantorovichOpt`.
* Repaired `prop:extproje` (`main_all.tex:994-1008`, `1023-1067`):
  `wassersteinIneq_minimizer_iff_kantorovichOpt`.
* Monge map recovery when the inner argmin is single-valued almost everywhere:
  `isPushforward_of_isKantorovichFairnessOpt_unique`.
* Joint non-vacuity and non-pushforward witness on `ceCompactSet ⊆ ℝ²`:
  `kantorovichFairnessOpt_ceCompactSet_witness`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_20708

section KantorovichDefs

/-- Best-response argmin set `{(x, y) | dist x y ^ 2 - ∑ j, λ_j Φ_j(x) = inf_{x'} ...}`. -/
def kantorovichArgminSet {K : Type*} [PseudoMetricSpace K] {k : ℕ}
    (Φ : K → Fin k → ℝ) (lam : Fin k → ℝ) : Set (K × K) :=
  {z | dist z.1 z.2 ^ 2 - ∑ j, lam j * Φ z.1 j =
    ⨅ x' : K, (dist x' z.2 ^ 2 - ∑ j, lam j * Φ x' j)}

/-- Definitional equation for `kantorovichArgminSet`. -/
theorem kantorovichArgminSet_def {K : Type*} [PseudoMetricSpace K] {k : ℕ}
    (Φ : K → Fin k → ℝ) (lam : Fin k → ℝ) :
    kantorovichArgminSet Φ lam =
      {z | dist z.1 z.2 ^ 2 - ∑ j, lam j * Φ z.1 j =
        ⨅ x' : K, (dist x' z.2 ^ 2 - ∑ j, lam j * Φ x' j)} := by rfl

/-- Membership characterization for `kantorovichArgminSet`. -/
@[simp]
theorem mem_kantorovichArgminSet_iff {K : Type*} [PseudoMetricSpace K] {k : ℕ}
    {Φ : K → Fin k → ℝ} {lam : Fin k → ℝ} {z : K × K} :
    z ∈ kantorovichArgminSet Φ lam ↔
      dist z.1 z.2 ^ 2 - ∑ j, lam j * Φ z.1 j =
        ⨅ x' : K, (dist x' z.2 ^ 2 - ∑ j, lam j * Φ x' j) := by rfl

/-- Kantorovich optimality condition for multipliers `lam`: there exists an optimal `W_2`
coupling `π` between `P` and `Q` concentrated `π`-a.e. on `kantorovichArgminSet Φ lam`. -/
def IsKantorovichFairnessOpt {K : Type*} [PseudoMetricSpace K] [MeasurableSpace K] {k : ℕ}
    (P Q : Measure K) (Φ : K → Fin k → ℝ) (lam : Fin k → ℝ) : Prop :=
  ∃ π : Measure (K × K),
    TauCeti.IsOptimalCoupling (fun z : K × K ↦ edist z.1 z.2 ^ (2 : ℝ)) π P Q ∧
      ∀ᵐ z ∂π, z ∈ kantorovichArgminSet Φ lam

/-- Definitional equation for `IsKantorovichFairnessOpt`. -/
theorem isKantorovichFairnessOpt_def {K : Type*} [PseudoMetricSpace K] [MeasurableSpace K]
    {k : ℕ} (P Q : Measure K) (Φ : K → Fin k → ℝ) (lam : Fin k → ℝ) :
    IsKantorovichFairnessOpt P Q Φ lam =
      (∃ π : Measure (K × K),
        TauCeti.IsOptimalCoupling (fun z : K × K ↦ edist z.1 z.2 ^ (2 : ℝ)) π P Q ∧
          ∀ᵐ z ∂π, z ∈ kantorovichArgminSet Φ lam) := by rfl

/-- Characterization of `IsKantorovichFairnessOpt`. -/
@[simp]
theorem isKantorovichFairnessOpt_iff {K : Type*} [PseudoMetricSpace K] [MeasurableSpace K]
    {k : ℕ} {P Q : Measure K} {Φ : K → Fin k → ℝ} {lam : Fin k → ℝ} :
    IsKantorovichFairnessOpt P Q Φ lam ↔
      ∃ π : Measure (K × K),
        TauCeti.IsOptimalCoupling (fun z : K × K ↦ edist z.1 z.2 ^ (2 : ℝ)) π P Q ∧
          ∀ᵐ z ∂π, z ∈ kantorovichArgminSet Φ lam := by rfl

end KantorovichDefs

section DualityHelpers

private lemma edist_sq_ofReal {K : Type*} [PseudoMetricSpace K] (x y : K) :
    edist x y ^ (2 : ℝ) = ENNReal.ofReal (dist x y ^ 2) := by
  rw [edist_dist, ENNReal.ofReal_pow dist_nonneg, ← ENNReal.rpow_two]

private lemma compact_dist_sq_bound {K : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K] :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x y : K, dist x y ^ 2 ≤ D := by
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_univ : IsCompact (Set.univ : Set (K × K))).exists_isMaxOn
    Set.univ_nonempty (continuous_dist.pow 2).continuousOn
  refine ⟨max 1 (dist p₀.1 p₀.2 ^ 2), le_max_left _ _, fun x y ↦ ?_⟩
  exact (hp₀ (mem_univ (x, y))).trans (le_max_right _ _)

private lemma wassersteinEDist_two_compact_bound {K : Type*} [MetricSpace K] [CompactSpace K]
    [Nonempty K] [MeasurableSpace K] [BorelSpace K] (P Q : Measure K)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {D : ℝ}
    (hD : ∀ x y : K, dist x y ^ 2 ≤ D) :
    TauCeti.wassersteinEDist 2 P Q ≠ ⊤ ∧ (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 ≤ D := by
  have hPmom : TauCeti.HasFiniteMoment 2 P :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (Classical.arbitrary K)
      isCompact_univ.isBounded (.of_forall fun _ ↦ mem_univ _)
  have hQmom : TauCeti.HasFiniteMoment 2 Q :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (Classical.arbitrary K)
      isCompact_univ.isBounded (.of_forall fun _ ↦ mem_univ _)
  have hne : TauCeti.wassersteinEDist 2 P Q ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hPmom).1 hQmom
  have hprod := TauCeti.isCoupling_prod P Q
  have hprob : IsProbabilityMeasure (P.prod Q) := hprod.isProbabilityMeasure
  have hle : TauCeti.wassersteinEDist 2 P Q ^ (2 : ℝ) ≤ ENNReal.ofReal D := by
    calc
      TauCeti.wassersteinEDist 2 P Q ^ (2 : ℝ)
          ≤ ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(P.prod Q) := by
            simpa only [ENNReal.toReal_ofNat] using
              TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
                ENNReal.ofNat_ne_top hprod
      _ ≤ ∫⁻ _, ENNReal.ofReal D ∂(P.prod Q) :=
            lintegral_mono fun z ↦ by
              rw [edist_sq_ofReal]; exact ENNReal.ofReal_le_ofReal (hD z.1 z.2)
      _ = ENNReal.ofReal D := by simp [measure_univ]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.rpow_two, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ((sq_nonneg
      (dist (Classical.arbitrary K) (Classical.arbitrary K))).trans (hD _ _))] at hreal
  exact ⟨hne, hreal⟩

private lemma integrable_coord_compact {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {k : ℕ} {Φ : K → Fin k → ℝ} (hΦ : Continuous Φ)
    (P : Measure K) [IsProbabilityMeasure P] (j : Fin k) :
    Integrable (fun x ↦ Φ x j) P :=
  ((continuous_apply j).comp hΦ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma continuous_cost_fn {K : Type*} [MetricSpace K] {k : ℕ} {Φ : K → Fin k → ℝ}
    (hΦ : Continuous Φ) (lam : Fin k → ℝ) (y : K) :
    Continuous (fun x ↦ dist x y ^ 2 - ∑ j, lam j * Φ x j) :=
  ((continuous_id.dist continuous_const).pow 2).sub
    (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp hΦ))

private def minLagrangianCost {K : Type*} [PseudoMetricSpace K] {k : ℕ}
    (Φ : K → Fin k → ℝ) (lam : Fin k → ℝ) (y : K) : ℝ :=
  ⨅ x' : K, (dist x' y ^ 2 - ∑ j, lam j * Φ x' j)

private lemma exists_minLagrangianCost {K : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K]
    {k : ℕ} {Φ : K → Fin k → ℝ} (hΦ : Continuous Φ) (lam : Fin k → ℝ) (y : K) :
    ∃ x₀ : K, minLagrangianCost Φ lam y = dist x₀ y ^ 2 - ∑ j, lam j * Φ x₀ j ∧
      ∀ x : K, minLagrangianCost Φ lam y ≤ dist x y ^ 2 - ∑ j, lam j * Φ x j := by
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_univ : IsCompact (Set.univ : Set K)).exists_isMinOn
    Set.univ_nonempty (continuous_cost_fn hΦ lam y).continuousOn
  have hmin : ∀ x : K, dist x₀ y ^ 2 - ∑ j, lam j * Φ x₀ j ≤
      dist x y ^ 2 - ∑ j, lam j * Φ x j := fun x ↦ isMinOn_iff.mp hx₀ x (mem_univ x)
  have hle : minLagrangianCost Φ lam y ≤ dist x₀ y ^ 2 - ∑ j, lam j * Φ x₀ j :=
    ciInf_le ⟨dist x₀ y ^ 2 - ∑ j, lam j * Φ x₀ j, fun _ ⟨x, hx⟩ ↦ hx ▸ hmin x⟩ x₀
  have heq := le_antisymm hle (le_ciInf hmin)
  exact ⟨x₀, heq, fun x ↦ heq ▸ hmin x⟩

private lemma continuous_minLagrangianCost {K : Type*} [MetricSpace K] [CompactSpace K]
    [Nonempty K] {k : ℕ} {Φ : K → Fin k → ℝ} (hΦ : Continuous Φ) (lam : Fin k → ℝ) :
    Continuous (minLagrangianCost Φ lam) := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  have huc : UniformContinuous (fun p : K × K ↦ dist p.1 p.2 ^ 2) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_dist.pow 2)
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hpt : ∀ x : K, |dist x y ^ 2 - dist x y₀ ^ 2| < ε / 2 := fun x ↦ by
    have hpair : dist (x, y) (x, y₀) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hy
    simpa only [Real.dist_eq] using hδ_bound hpair
  obtain ⟨x₁, hx₁, _⟩ := exists_minLagrangianCost hΦ lam y
  obtain ⟨x₀, hx₀, _⟩ := exists_minLagrangianCost hΦ lam y₀
  have h1 : minLagrangianCost Φ lam y₀ ≤ dist x₁ y₀ ^ 2 - ∑ j, lam j * Φ x₁ j :=
    (exists_minLagrangianCost hΦ lam y₀).choose_spec.2 x₁
  have h2 : minLagrangianCost Φ lam y ≤ dist x₀ y ^ 2 - ∑ j, lam j * Φ x₀ j :=
    (exists_minLagrangianCost hΦ lam y).choose_spec.2 x₀
  have hdx1 := abs_lt.1 (hpt x₁); have hdx0 := abs_lt.1 (hpt x₀)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma wassersteinEDist_two_convex_combo {K : Type*} [MetricSpace K] [CompactSpace K]
    [Nonempty K] [MeasurableSpace K] [BorelSpace K] {k : ℕ} (Φ : K → Fin k → ℝ)
    (hΦ : Continuous Φ) (Q P₀ P₁ : Measure K) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    let P := ENNReal.ofReal a • P₀ + ENNReal.ofReal b • P₁
    IsProbabilityMeasure P ∧
      (∀ j, ∫ x, Φ x j ∂P = a * ∫ x, Φ x j ∂P₀ + b * ∫ x, Φ x j ∂P₁) ∧
      (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 ≤
        a * (TauCeti.wassersteinEDist 2 P₀ Q).toReal ^ 2 +
          b * (TauCeti.wassersteinEDist 2 P₁ Q).toReal ^ 2 := by
  intro P
  have hab' : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, hab']⟩
  have hint : ∀ j, ∫ x, Φ x j ∂P = a * ∫ x, Φ x j ∂P₀ + b * ∫ x, Φ x j ∂P₁ := fun j ↦ by
    have h0 := integrable_coord_compact hΦ P₀ j
    have h1 := integrable_coord_compact hΦ P₁ j
    rw [integral_add_measure (h0.smul_measure ENNReal.ofReal_ne_top)
        (h1.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
  obtain ⟨D, _, hD⟩ := compact_dist_sq_bound (K := K)
  have hfin0 := (wassersteinEDist_two_compact_bound P₀ Q hD).1
  have hfin1 := (wassersteinEDist_two_compact_bound P₁ Q hD).1
  have hmix := TauCeti.wassersteinEDist_smul_add_smul_rpow_le (p := (2 : ℝ≥0∞)) measurable_edist
    hab' Q P₀ P₁
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hmix
  rw [TauCeti.wassersteinEDist_comm measurable_edist 2 Q P,
    TauCeti.wassersteinEDist_comm measurable_edist 2 Q P₀,
    TauCeti.wassersteinEDist_comm measurable_edist 2 Q P₁] at hmix
  have htop_rhs : ENNReal.ofReal a * TauCeti.wassersteinEDist 2 P₀ Q ^ 2 +
      ENNReal.ofReal b * TauCeti.wassersteinEDist 2 P₁ Q ^ 2 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hfin0),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hfin1)⟩
  have hreal := ENNReal.toReal_mono htop_rhs hmix
  rw [ENNReal.toReal_pow, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hfin0))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hfin1)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb,
    ENNReal.toReal_pow, ENNReal.toReal_pow] at hreal
  exact ⟨hprob, hint, hreal⟩

private lemma convex_strict_combo {a b A B C D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hAB : A < B) (hCD : C < D) : a * A + b * C < a * B + b * D := by
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simpa [ha0, hb1] using hCD
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    linarith [mul_lt_mul_of_pos_left hAB ha_pos, mul_le_mul_of_nonneg_left hCD.le hb]

private lemma extract_linear_functional {k : ℕ} (f : (Fin k → ℝ) × ℝ →L[ℝ] ℝ) :
    let α : Fin k → ℝ := fun j ↦ f (Pi.single j 1, 0)
    let β : ℝ := f (0, 1)
    ∀ u r, f (u, r) = ∑ j, α j * u j + β * r := by
  intro α β u r
  have hu : u = ∑ j : Fin k, u j • Pi.single j (1 : ℝ) := by ext i; simp [Pi.single_apply]
  have hpair : (u, r) = (∑ j : Fin k, u j • (Pi.single j (1 : ℝ), (0 : ℝ))) + r • (0, 1) := by
    apply Prod.ext
    · simpa only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, add_zero] using hu
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_zero,
        Finset.sum_const_zero, zero_add, mul_one]
  rw [hpair, map_add, map_sum, map_smul, smul_eq_mul]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  · rw [mul_comm]

private lemma integrable_comp_measurable_compact {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {f : K → ℝ} (hf : Continuous f) {T : K → K}
    (hT : Measurable T) (Q : Measure K) [IsProbabilityMeasure Q] :
    Integrable (fun y ↦ f (T y)) Q :=
  have : IsProbabilityMeasure (Q.map T) :=
    ⟨by rw [Measure.map_apply hT MeasurableSet.univ, preimage_univ, measure_univ]⟩
  (integrable_map_measure hf.aestronglyMeasurable hT.aemeasurable).1
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private lemma optimalCoupling_lagrangian_eval {K : Type*} [MetricSpace K] [CompactSpace K]
    [Nonempty K] [MeasurableSpace K] [BorelSpace K] {k : ℕ} {μ Q : Measure K}
    [IsProbabilityMeasure μ] {Φ : K → Fin k → ℝ} (hΦ : Continuous Φ)
    (lam : Fin k → ℝ) {τ : Measure (K × K)}
    (hτ : TauCeti.IsOptimalCoupling (fun z : K × K ↦ edist z.1 z.2 ^ (2 : ℝ)) τ μ Q) :
    Integrable (fun z : K × K ↦ dist z.1 z.2 ^ 2 - ∑ j, lam j * Φ z.1 j) τ ∧
      Integrable (fun z : K × K ↦ minLagrangianCost Φ lam z.2) τ ∧
      ∫ z : K × K, (dist z.1 z.2 ^ 2 - ∑ j, lam j * Φ z.1 j) ∂τ =
        (TauCeti.wassersteinEDist 2 μ Q).toReal ^ 2 - ∑ j, lam j * ∫ x, Φ x j ∂μ := by
  have hτc := hτ.toIsCoupling
  have hτprob : IsProbabilityMeasure τ := hτc.isProbabilityMeasure
  have hint1 : Integrable (fun z : K × K ↦ dist z.1 z.2 ^ 2) τ :=
    (continuous_dist.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcoord : ∀ j, Integrable (fun z : K × K ↦ lam j * Φ z.1 j) τ := fun j ↦
    ((continuous_const.mul ((continuous_apply j).comp hΦ)).comp
      continuous_fst).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun z : K × K ↦ ∑ j, lam j * Φ z.1 j) τ :=
    integrable_finsetSum Finset.univ fun j _ ↦ hcoord j
  have hintg : Integrable (fun z : K × K ↦ minLagrangianCost Φ lam z.2) τ :=
    ((continuous_minLagrangianCost hΦ lam).comp continuous_snd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcost : ∫ z, dist z.1 z.2 ^ 2 ∂τ = (TauCeti.wassersteinEDist 2 μ Q).toReal ^ 2 := by
    have hl : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂τ = TauCeti.wassersteinEDist 2 μ Q ^ (2 : ℝ) := by
      simpa only [ENNReal.toReal_ofNat] using
        hτ.lintegral_edist_rpow_eq measurable_edist two_ne_zero ENNReal.ofNat_ne_top
    have hreal := congrArg ENNReal.toReal hl
    rw [ENNReal.rpow_two, ENNReal.toReal_pow] at hreal
    have hlint : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂τ =
        ENNReal.ofReal (∫ z, dist z.1 z.2 ^ 2 ∂τ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint1 (.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun z ↦ edist_sq_ofReal z.1 z.2
    rw [hlint, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hreal
    exact hreal
  refine ⟨hint1.sub hint2, hintg, ?_⟩
  rw [integral_sub hint1 hint2, integral_finsetSum Finset.univ fun j _ ↦ hcoord j, hcost]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, hτc.integral_comp_fst (f := fun x ↦ Φ x j)
    ((continuous_apply j).comp hΦ).aestronglyMeasurable]

private lemma isKantorovichFairnessOpt_of_lagrangian_ineq {K : Type*} [MetricSpace K]
    [CompactSpace K] [Nonempty K] [MeasurableSpace K] [BorelSpace K] {k : ℕ}
    {Popt Q : Measure K} [IsProbabilityMeasure Popt] [IsProbabilityMeasure Q]
    {Φ : K → Fin k → ℝ} (hΦ : Continuous Φ) (lam : Fin k → ℝ)
    (hvar : ∀ P : Measure K, IsProbabilityMeasure P →
      (TauCeti.wassersteinEDist 2 Popt Q).toReal ^ 2 - ∑ j, lam j * ∫ x, Φ x j ∂Popt ≤
        (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 - ∑ j, lam j * ∫ x, Φ x j ∂P) :
    IsKantorovichFairnessOpt Popt Q Φ lam := by
  classical
  have hle_int : (TauCeti.wassersteinEDist 2 Popt Q).toReal ^ 2 -
      ∑ j, lam j * ∫ x, Φ x j ∂Popt ≤ ∫ y, minLagrangianCost Φ lam y ∂Q := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have huc : UniformContinuous (fun p : K × K ↦ dist p.1 p.2 ^ 2) :=
      CompactSpace.uniformContinuous_of_continuous (continuous_dist.pow 2)
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (half_pos hε)
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y : K ↦ Metric.ball y δ)
      (fun _ ↦ Metric.isOpen_ball) (fun y _ ↦ mem_iUnion.2 ⟨y, Metric.mem_ball_self hδ⟩)
    let N := s.card
    let e := s.equivFin
    let c : Fin N → K := fun m ↦ (e.symm m).1
    have hcov : ∀ y : K, ∃ m : Fin N, y ∈ Metric.ball (c m) δ := fun y ↦ by
      obtain ⟨y₀, hy₀, hy_ball⟩ := mem_iUnion₂.1 (hs (mem_univ y))
      exact ⟨e ⟨y₀, hy₀⟩, by simpa only [c, Equiv.symm_apply_apply] using hy_ball⟩
    let xMin : Fin N → K := fun m ↦ (exists_minLagrangianCost hΦ lam (c m)).choose
    have hxMin : ∀ m, minLagrangianCost Φ lam (c m) =
        dist (xMin m) (c m) ^ 2 - ∑ j, lam j * Φ (xMin m) j :=
      fun m ↦ (exists_minLagrangianCost hΦ lam (c m)).choose_spec.1
    let idx : K → Fin N := fun y ↦ Fin.find (fun m ↦ y ∈ Metric.ball (c m) δ) (hcov y)
    have hidx_meas : Measurable idx := by
      refine measurable_to_countable' fun m ↦ ?_
      have hpre : idx ⁻¹' {m} =
          Metric.ball (c m) δ ∩ ⋂ (m' : Fin N) (_ : m' < m), (Metric.ball (c m') δ)ᶜ := by
        ext y
        simp only [mem_preimage, mem_singleton_iff, idx, Fin.find_eq_iff, mem_inter_iff,
          mem_iInter, mem_compl_iff]
      rw [hpre]
      exact Metric.isOpen_ball.measurableSet.inter
        (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
          Metric.isOpen_ball.measurableSet.compl)
    let Tε : K → K := fun y ↦ xMin (idx y)
    have hTε : Measurable Tε := (measurable_of_finite xMin).comp hidx_meas
    let Pε : Measure K := Q.map Tε
    have hPε : IsProbabilityMeasure Pε :=
      ⟨by rw [Measure.map_apply hTε MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hvarε := hvar Pε hPε
    have hint_dist : Integrable (fun y ↦ dist (Tε y) y ^ 2) Q := by
      obtain ⟨D, _, hD⟩ := compact_dist_sq_bound (K := K)
      refine Integrable.of_bound
        (((continuous_dist.pow 2).measurable.comp
          (hTε.prodMk measurable_id)).aestronglyMeasurable)
        D (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hD _ _)
    have hw_ub : (TauCeti.wassersteinEDist 2 Pε Q).toReal ^ 2 ≤ ∫ y, dist (Tε y) y ^ 2 ∂Q := by
      have hπ : TauCeti.IsCoupling (Q.map fun y ↦ (Tε y, y)) Pε Q :=
        TauCeti.isCoupling_map_prodMk_of_aemeasurable hTε.aemeasurable aemeasurable_id
          rfl Measure.map_id
      have hl : TauCeti.wassersteinEDist 2 Pε Q ^ (2 : ℝ) ≤
          ENNReal.ofReal (∫ y, dist (Tε y) y ^ 2 ∂Q) := by
        calc
          TauCeti.wassersteinEDist 2 Pε Q ^ (2 : ℝ)
              ≤ ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(Q.map fun y ↦ (Tε y, y)) := by
                simpa only [ENNReal.toReal_ofNat] using
                  TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
                    ENNReal.ofNat_ne_top hπ
          _ = ∫⁻ y, ENNReal.ofReal (dist (Tε y) y ^ 2) ∂Q := by
                have hf_meas : Measurable (fun z : K × K ↦ edist z.1 z.2 ^ (2 : ℝ)) := by
                  simpa only [← ENNReal.rpow_two] using measurable_edist.pow_const 2
                rw [lintegral_map hf_meas
                  (hTε.prodMk measurable_id : Measurable fun y ↦ (Tε y, y))]
                exact lintegral_congr fun y ↦ edist_sq_ofReal (Tε y) y
          _ = ENNReal.ofReal (∫ y, dist (Tε y) y ^ 2 ∂Q) :=
                (ofReal_integral_eq_lintegral_ofReal hint_dist
                  (.of_forall fun _ ↦ sq_nonneg _)).symm
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl
      rwa [ENNReal.rpow_two, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hreal
    have hmap_int : ∀ j, ∫ x, Φ x j ∂Pε = ∫ y, Φ (Tε y) j ∂Q := fun j ↦
      integral_map hTε.aemeasurable ((continuous_apply j).comp hΦ).aestronglyMeasurable
    have hpt_cost : ∀ y : K,
        dist (Tε y) y ^ 2 - ∑ j, lam j * Φ (Tε y) j ≤ minLagrangianCost Φ lam y + ε := by
      intro y
      have hy_ball : y ∈ Metric.ball (c (idx y)) δ := (Fin.find_eq_iff (hcov y)).1 rfl |>.1
      have hdist_pt : ∀ x : K, |dist x y ^ 2 - dist x (c (idx y)) ^ 2| < ε / 2 := fun x ↦ by
        have hpair : dist (x, y) (x, c (idx y)) < δ := by
          simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Metric.mem_ball]
            using hy_ball
        simpa only [Real.dist_eq] using hδ_bound hpair
      have hm_le : minLagrangianCost Φ lam (c (idx y)) ≤ minLagrangianCost Φ lam y + ε / 2 := by
        obtain ⟨xy, hxy, _⟩ := exists_minLagrangianCost hΦ lam y
        have hc_le := (exists_minLagrangianCost hΦ lam (c (idx y))).choose_spec.2 xy
        have hb := abs_lt.1 (hdist_pt xy)
        linarith
      have h1 := (abs_lt.1 (hdist_pt (Tε y))).2
      have hx := hxMin (idx y)
      change minLagrangianCost Φ lam (c (idx y)) =
        dist (Tε y) (c (idx y)) ^ 2 - ∑ j, lam j * Φ (Tε y) j at hx
      linarith
    have hcoord_int : ∀ j, Integrable (fun y ↦ lam j * Φ (Tε y) j) Q := fun j ↦
      (integrable_comp_measurable_compact ((continuous_apply j).comp hΦ) hTε Q).const_mul (lam j)
    have hint_sum : Integrable (fun y ↦ ∑ j, lam j * Φ (Tε y) j) Q :=
      integrable_finsetSum Finset.univ fun j _ ↦ hcoord_int j
    have hint_g : Integrable (minLagrangianCost Φ lam) Q :=
      (continuous_minLagrangianCost hΦ lam).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc
      (TauCeti.wassersteinEDist 2 Popt Q).toReal ^ 2 - ∑ j, lam j * ∫ x, Φ x j ∂Popt
          ≤ (TauCeti.wassersteinEDist 2 Pε Q).toReal ^ 2 - ∑ j, lam j * ∫ x, Φ x j ∂Pε := hvarε
      _ ≤ ∫ y, dist (Tε y) y ^ 2 ∂Q - ∑ j, lam j * ∫ y, Φ (Tε y) j ∂Q := by
            simp only [hmap_int]; linarith
      _ = ∫ y, (dist (Tε y) y ^ 2 - ∑ j, lam j * Φ (Tε y) j) ∂Q := by
            rw [integral_sub hint_dist hint_sum,
              integral_finsetSum Finset.univ fun j _ ↦ hcoord_int j]
            simp only [integral_const_mul]
      _ ≤ ∫ y, (minLagrangianCost Φ lam y + ε) ∂Q :=
            integral_mono (hint_dist.sub hint_sum) (hint_g.add (integrable_const ε)) hpt_cost
      _ = ∫ y, minLagrangianCost Φ lam y ∂Q + ε := by
            rw [integral_add hint_g (integrable_const ε), integral_const, Measure.real_def,
              measure_univ, ENNReal.toReal_one, one_smul]
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow Popt Q 2
  refine ⟨π, hπ, ?_⟩
  obtain ⟨hdiff_int, hg_int, hπ_eval⟩ := optimalCoupling_lagrangian_eval hΦ lam hπ
  have hπc := hπ.toIsCoupling
  have hnonneg : ∀ z : K × K, 0 ≤ dist z.1 z.2 ^ 2 - ∑ j, lam j * Φ z.1 j -
      minLagrangianCost Φ lam z.2 := fun z ↦
    sub_nonneg.2 ((exists_minLagrangianCost hΦ lam z.2).choose_spec.2 z.1)
  have hint_le_zero : ∫ z : K × K,
      (dist z.1 z.2 ^ 2 - ∑ j, lam j * Φ z.1 j - minLagrangianCost Φ lam z.2) ∂π ≤ 0 := by
    rw [integral_sub hdiff_int hg_int, hπ_eval,
      hπc.integral_comp_snd (continuous_minLagrangianCost hΦ lam).aestronglyMeasurable]
    linarith
  have hint_zero : ∫ z : K × K,
      (dist z.1 z.2 ^ 2 - ∑ j, lam j * Φ z.1 j - minLagrangianCost Φ lam z.2) ∂π = 0 :=
    le_antisymm hint_le_zero (integral_nonneg hnonneg)
  have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hnonneg)
    (hdiff_int.sub hg_int)).1 hint_zero
  filter_upwards [hae] with z hz
  rw [mem_kantorovichArgminSet_iff]; exact sub_eq_zero.1 hz

private lemma lagrangian_lower_bound_of_isKantorovichFairnessOpt {K : Type*} [MetricSpace K]
    [CompactSpace K] [Nonempty K] [MeasurableSpace K] [BorelSpace K] {k : ℕ}
    {Popt P Q : Measure K} [IsProbabilityMeasure Popt] [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {Φ : K → Fin k → ℝ} (hΦ : Continuous Φ) {lam : Fin k → ℝ}
    (hopt : IsKantorovichFairnessOpt Popt Q Φ lam) :
    (TauCeti.wassersteinEDist 2 Popt Q).toReal ^ 2 - ∑ j, lam j * ∫ x, Φ x j ∂Popt ≤
      (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 - ∑ j, lam j * ∫ x, Φ x j ∂P := by
  obtain ⟨π, hπ, hae⟩ := hopt
  obtain ⟨σ, hσ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow P Q 2
  obtain ⟨_, _, hπ_eval⟩ := optimalCoupling_lagrangian_eval hΦ lam hπ
  obtain ⟨hσ_diff, hσ_g, hσ_eval⟩ := optimalCoupling_lagrangian_eval hΦ lam hσ
  have hπ_eq : (TauCeti.wassersteinEDist 2 Popt Q).toReal ^ 2 - ∑ j, lam j * ∫ x, Φ x j ∂Popt =
      ∫ y, minLagrangianCost Φ lam y ∂Q := by
    rw [← hπ_eval, integral_congr_ae (by
      filter_upwards [hae] with z hz; exact mem_kantorovichArgminSet_iff.1 hz)]
    exact hπ.toIsCoupling.integral_comp_snd
      (continuous_minLagrangianCost hΦ lam).aestronglyMeasurable
  have hσ_le : ∫ y, minLagrangianCost Φ lam y ∂Q ≤
      (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 - ∑ j, lam j * ∫ x, Φ x j ∂P := by
    rw [← hσ_eval, ← hσ.toIsCoupling.integral_comp_snd
      (continuous_minLagrangianCost hΦ lam).aestronglyMeasurable]
    exact integral_mono hσ_g hσ_diff fun z ↦
      (exists_minLagrangianCost hΦ lam z.2).choose_spec.2 z.1
  exact hπ_eq.trans_le hσ_le

end DualityHelpers

section MainTheorems

/-- Sharp repaired necessary and sufficient Kantorovich characterization of `W_2` minimizers
under inequality moment constraints `momentIneqConstraintSet Φ t` and Slater's condition on a
nonempty compact metric space `K`. -/
theorem wassersteinIneq_minimizer_iff_kantorovichOpt {K : Type*} [MetricSpace K] [CompactSpace K]
    [Nonempty K] [MeasurableSpace K] [BorelSpace K] {k : ℕ} {Popt Q : Measure K}
    [IsProbabilityMeasure Q] {Φ : K → Fin k → ℝ} (hΦ : Continuous Φ) {t : Fin k → ℝ}
    (hPopt : Popt ∈ momentIneqConstraintSet Φ t)
    (hslater : ∃ P₀ : Measure K, IsProbabilityMeasure P₀ ∧ ∀ j, t j < ∫ x, Φ x j ∂P₀) :
    IsMinOn (fun P ↦ (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2)
        (momentIneqConstraintSet Φ t) Popt ↔
      ∃ lam : Fin k → ℝ, (∀ j, 0 ≤ lam j) ∧
        (∀ j, lam j * (t j - ∫ x, Φ x j ∂Popt) = 0) ∧
        IsKantorovichFairnessOpt Popt Q Φ lam := by
  have hPopt_mem := (mem_momentIneqConstraintSet_iff).1 hPopt
  have : IsProbabilityMeasure Popt := hPopt_mem.1
  constructor
  · intro hmin
    let vopt : ℝ := (TauCeti.wassersteinEDist 2 Popt Q).toReal ^ 2
    let S : Set ((Fin k → ℝ) × ℝ) := {p | ∃ P : Measure K, IsProbabilityMeasure P ∧
      (∀ j, t j - ∫ x, Φ x j ∂P < p.1 j) ∧
      (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 < p.2}
    have hS_conv : Convex ℝ S := by
      rintro ⟨u₁, r₁⟩ ⟨P₁, hP₁, hu₁, hr₁⟩ ⟨u₂, r₂⟩ ⟨P₂, hP₂, hu₂, hr₂⟩ a b ha hb hab
      obtain ⟨hPmix, hint, hwmix⟩ := wassersteinEDist_two_convex_combo Φ hΦ Q P₁ P₂ ha hb hab
      refine ⟨_, hPmix, fun j ↦ ?_, hwmix.trans_lt (convex_strict_combo ha hb hab hr₁ hr₂)⟩
      rw [hint j]
      have hsub : t j - (a * ∫ x, Φ x j ∂P₁ + b * ∫ x, Φ x j ∂P₂) =
          a * (t j - ∫ x, Φ x j ∂P₁) + b * (t j - ∫ x, Φ x j ∂P₂) := by
        calc t j - (a * ∫ x, Φ x j ∂P₁ + b * ∫ x, Φ x j ∂P₂)
            = (a + b) * t j - (a * ∫ x, Φ x j ∂P₁ + b * ∫ x, Φ x j ∂P₂) := by rw [hab, one_mul]
          _ = a * (t j - ∫ x, Φ x j ∂P₁) + b * (t j - ∫ x, Φ x j ∂P₂) := by ring
      rw [hsub]; exact convex_strict_combo ha hb hab (hu₁ j) (hu₂ j)
    have hS_open : IsOpen S := by
      rw [isOpen_iff_forall_mem_open]
      rintro ⟨u, r⟩ ⟨P, hP, hu, hr⟩
      let U : Set ((Fin k → ℝ) × ℝ) :=
        (Set.univ.pi fun j ↦ Ioi (t j - ∫ x, Φ x j ∂P)) ×ˢ
          Ioi ((TauCeti.wassersteinEDist 2 P Q).toReal ^ 2)
      refine ⟨U, fun ⟨u', r'⟩ ⟨hu', hr'⟩ ↦ ?_, ?_, ⟨fun j _ ↦ hu j, hr⟩⟩
      · exact ⟨P, hP, fun j ↦ hu' j (mem_univ j), hr'⟩
      · exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi).prod isOpen_Ioi
    have hnot : (0, vopt) ∉ S := by
      rintro ⟨P, hP, hu, hr⟩
      have hPfeas : P ∈ momentIneqConstraintSet Φ t :=
        (mem_momentIneqConstraintSet_iff).2 ⟨hP, integrable_coord_compact hΦ P, fun j ↦ by
          have hlt := hu j; dsimp only [Pi.zero_apply] at hlt; linarith⟩
      linarith [isMinOn_iff.mp hmin P hPfeas]
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hS_conv hS_open hnot
    let α : Fin k → ℝ := fun j ↦ f (Pi.single j 1, 0)
    let β : ℝ := f (0, 1)
    have hf_eq := extract_linear_functional f
    obtain ⟨P₀, hP₀, hP₀_slater⟩ := hslater
    have hα_nonpos : ∀ j, α j ≤ 0 := fun j ↦ by
      by_contra hpos
      have hαpos : 0 < α j := lt_of_not_ge hpos
      let r₀ : ℝ := (TauCeti.wassersteinEDist 2 P₀ Q).toReal ^ 2 + 1
      let M : ℝ := (|β * (vopt - r₀)| + 1) / α j
      have hM_nn : 0 ≤ M := by positivity
      have hmem : (Pi.single j M, r₀) ∈ S := by
        refine ⟨P₀, hP₀, fun i ↦ (sub_neg.mpr (hP₀_slater i)).trans_le
          (by by_cases hij : i = j <;> simp [hij, hM_nn]),
          by linarith [sq_nonneg (TauCeti.wassersteinEDist 2 P₀ Q).toReal]⟩
      have hlt := hf (Pi.single j M, r₀) hmem
      rw [hf_eq (Pi.single j M) r₀, hf_eq 0 vopt] at hlt
      simp only [Pi.single_apply, Pi.zero_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add] at hlt
      have hM_mul : α j * M = |β * (vopt - r₀)| + 1 := mul_div_cancel₀ _ hαpos.ne'
      linarith [le_abs_self (β * (vopt - r₀))]
    have hβ_neg : β < 0 := by
      let r₀ : ℝ := max ((TauCeti.wassersteinEDist 2 P₀ Q).toReal ^ 2) vopt + 1
      have hlt := hf (0, r₀) ⟨P₀, hP₀, fun j ↦ sub_neg.mpr (hP₀_slater j), by
        linarith [le_max_left ((TauCeti.wassersteinEDist 2 P₀ Q).toReal ^ 2) vopt]⟩
      rw [hf_eq 0 r₀, hf_eq 0 vopt] at hlt
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hlt
      have hr_gt : 0 < r₀ - vopt := by
        linarith [le_max_right ((TauCeti.wassersteinEDist 2 P₀ Q).toReal ^ 2) vopt]
      nlinarith
    let lam : Fin k → ℝ := fun j ↦ α j / β
    have hlam_nn : ∀ j, 0 ≤ lam j := fun j ↦ div_nonneg_of_nonpos (hα_nonpos j) hβ_neg.le
    have hineq_all : ∀ P : Measure K, IsProbabilityMeasure P →
        vopt ≤ (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 +
          ∑ j, lam j * (t j - ∫ x, Φ x j ∂P) := fun P hP ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hden_pos : 0 < 1 + ∑ j, lam j :=
        add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hlam_nn j)
      let δ : ℝ := ε / (1 + ∑ j, lam j)
      have hδ : 0 < δ := div_pos hε hden_pos
      let u : Fin k → ℝ := fun j ↦ t j - ∫ x, Φ x j ∂P + δ
      let r : ℝ := (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 + δ
      have hlt := hf (u, r) ⟨P, hP, fun j ↦ by simp [u, hδ], by simp [r, hδ]⟩
      rw [hf_eq u r, hf_eq 0 vopt] at hlt
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hlt
      have hlin : β * (r + ∑ j, lam j * u j) < β * vopt := by
        have hrew : ∑ j, α j * u j + β * r = β * (r + ∑ j, lam j * u j) := by
          symm; rw [mul_add, Finset.mul_sum, add_comm (β * r)]
          refine congrArg (· + β * r) (Finset.sum_congr rfl fun j _ ↦ ?_)
          dsimp only [lam]; rw [← mul_assoc, mul_div_cancel₀ _ hβ_neg.ne]
        linarith
      have hdiv : vopt < r + ∑ j, lam j * u j := by nlinarith
      have hsum_u : ∑ j, lam j * u j =
          ∑ j, lam j * (t j - ∫ x, Φ x j ∂P) + (∑ j, lam j) * δ := by
        simp only [u, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      have hδ_mul : δ * (1 + ∑ j, lam j) = ε := div_mul_cancel₀ ε hden_pos.ne'
      dsimp only [r] at hdiv; rw [hsum_u] at hdiv; linarith
    have hcs : ∀ j, lam j * (t j - ∫ x, Φ x j ∂Popt) = 0 := by
      have h0 := hineq_all Popt ‹_›
      have hterm : ∀ j, lam j * (t j - ∫ x, Φ x j ∂Popt) ≤ 0 := fun j ↦
        mul_nonpos_of_nonneg_of_nonpos (hlam_nn j) (sub_nonpos.mpr (hPopt_mem.2.2 j))
      intro j; by_contra hne
      have hsum_lt : ∑ i : Fin k, lam i * (t i - ∫ x, Φ x i ∂Popt) < ∑ _i : Fin k, (0 : ℝ) :=
        Finset.sum_lt_sum (fun i _ ↦ hterm i) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hterm j) hne⟩
      simp only [Finset.sum_const_zero] at hsum_lt; linarith
    have hvar : ∀ P : Measure K, IsProbabilityMeasure P →
        (TauCeti.wassersteinEDist 2 Popt Q).toReal ^ 2 - ∑ j, lam j * ∫ x, Φ x j ∂Popt ≤
          (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 - ∑ j, lam j * ∫ x, Φ x j ∂P := by
      intro P hP
      have h1 := hineq_all P hP
      have hcs_sum : ∑ j, lam j * t j = ∑ j, lam j * ∫ x, Φ x j ∂Popt :=
        Finset.sum_congr rfl fun j _ ↦ by have := hcs j; linarith
      have h2 : ∑ j, lam j * (t j - ∫ x, Φ x j ∂P) =
          ∑ j, lam j * t j - ∑ j, lam j * ∫ x, Φ x j ∂P := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      dsimp only [vopt] at h1; linarith
    exact ⟨lam, hlam_nn, hcs, isKantorovichFairnessOpt_of_lagrangian_ineq hΦ lam hvar⟩
  · rintro ⟨lam, hlam, hcs, hopt⟩
    refine isMinOn_iff.2 fun P hPfeas ↦ ?_
    have hPm := (mem_momentIneqConstraintSet_iff).1 hPfeas
    have : IsProbabilityMeasure P := hPm.1
    have hvar := lagrangian_lower_bound_of_isKantorovichFairnessOpt hΦ hopt (P := P)
    have hsum_le : ∑ j, lam j * ∫ x, Φ x j ∂Popt ≤ ∑ j, lam j * ∫ x, Φ x j ∂P := by
      rw [Finset.sum_congr rfl fun j _ ↦ show lam j * ∫ x, Φ x j ∂Popt = lam j * t j by
        have := hcs j; linarith]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hPm.2.2 j) (hlam j)
    linarith

/-- Sharp repaired necessary and sufficient Kantorovich characterization of `W_2` minimizers
under equality moment constraints `momentConstraintSet Φ t` and finite-dimensional moment
interiority on a nonempty compact metric space `K`. -/
theorem wassersteinEq_minimizer_iff_kantorovichOpt {K : Type*} [MetricSpace K] [CompactSpace K]
    [Nonempty K] [MeasurableSpace K] [BorelSpace K] {k : ℕ} {Popt Q : Measure K}
    [IsProbabilityMeasure Q] {Φ : K → Fin k → ℝ} (hΦ : Continuous Φ) {t : Fin k → ℝ}
    (hPopt : Popt ∈ momentConstraintSet Φ t)
    (hint : ∃ ρ > 0, ∀ v : Fin k → ℝ, ‖v‖ < ρ →
      ∃ P : Measure K, IsProbabilityMeasure P ∧ ∀ j, ∫ x, Φ x j ∂P = t j + v j) :
    IsMinOn (fun P ↦ (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2)
        (momentConstraintSet Φ t) Popt ↔
      ∃ lam : Fin k → ℝ, IsKantorovichFairnessOpt Popt Q Φ lam := by
  have hPopt_mem := (mem_momentConstraintSet_iff).1 hPopt
  have : IsProbabilityMeasure Popt := hPopt_mem.1
  constructor
  · intro hmin
    obtain ⟨ρ, hρ, hfeas⟩ := hint
    obtain ⟨D, hD1, hD⟩ := compact_dist_sq_bound (K := K)
    let vopt : ℝ := (TauCeti.wassersteinEDist 2 Popt Q).toReal ^ 2
    let S₀ : Set ((Fin k → ℝ) × ℝ) := {p | ‖p.1‖ < ρ ∧
      ∃ P : Measure K, IsProbabilityMeasure P ∧ (∀ j, ∫ x, Φ x j ∂P - t j = p.1 j) ∧
        (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 < p.2}
    have hS_conv : Convex ℝ S₀ := by
      rintro ⟨u₁, r₁⟩ ⟨hu₁n, P₁, hP₁, hu₁, hr₁⟩ ⟨u₂, r₂⟩ ⟨hu₂n, P₂, hP₂, hu₂, hr₂⟩
        a b ha hb hab
      obtain ⟨hPmix, hintm, hwmix⟩ := wassersteinEDist_two_convex_combo Φ hΦ Q P₁ P₂ ha hb hab
      refine ⟨?_, _, hPmix, fun j ↦ ?_, hwmix.trans_lt (convex_strict_combo ha hb hab hr₁ hr₂)⟩
      · calc ‖a • u₁ + b • u₂‖ ≤ ‖a • u₁‖ + ‖b • u₂‖ := norm_add_le _ _
          _ = a * ‖u₁‖ + b * ‖u₂‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ < a * ρ + b * ρ := convex_strict_combo ha hb hab hu₁n hu₂n
          _ = ρ := by rw [← add_mul, hab, one_mul]
      · rw [hintm j]
        calc a * ∫ x, Φ x j ∂P₁ + b * ∫ x, Φ x j ∂P₂ - t j
            = a * ∫ x, Φ x j ∂P₁ + b * ∫ x, Φ x j ∂P₂ - (a + b) * t j := by rw [hab, one_mul]
          _ = a * (∫ x, Φ x j ∂P₁ - t j) + b * (∫ x, Φ x j ∂P₂ - t j) := by ring
          _ = (a • u₁ + b • u₂) j := by simp [hu₁ j, hu₂ j]
    have hS_open : IsOpen S₀ := by
      rw [isOpen_iff_forall_mem_open]
      rintro ⟨u₀, r₀⟩ ⟨hu₀n, P₀, hP₀, hu₀, hr₀⟩
      let δ : ℝ := r₀ - (TauCeti.wassersteinEDist 2 P₀ Q).toReal ^ 2
      have hδ : 0 < δ := sub_pos.mpr hr₀
      let θ : ℝ := min (1 / 2) (δ / (2 * D))
      have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
      have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num))
      have hθD : θ * D ≤ δ / 2 := by
        have h := mul_le_mul_of_nonneg_right
          (min_le_right (1 / 2) (δ / (2 * D))) (by positivity : 0 ≤ D)
        have hDpos : (0 : ℝ) < D := by linarith
        calc θ * D ≤ (δ / (2 * D)) * D := h
          _ = δ / 2 := by field_simp
      let η : ℝ := min ((ρ - ‖u₀‖) * θ / 2) (ρ - ‖u₀‖)
      have hη : 0 < η := lt_min (by have := sub_pos.mpr hu₀n; positivity) (sub_pos.mpr hu₀n)
      refine ⟨Metric.ball u₀ η ×ˢ Ioi (r₀ - δ / 2), fun ⟨u, r⟩ ⟨hu, hr⟩ ↦ ?_,
        Metric.isOpen_ball.prod isOpen_Ioi,
        ⟨Metric.mem_ball_self hη, by simp only [mem_Ioi]; linarith⟩⟩
      rw [Metric.mem_ball, dist_eq_norm] at hu
      have hu_norm : ‖u‖ < ρ := by
        have := hu.trans_le (min_le_right _ _); linarith [norm_sub_norm_le u u₀]
      let w : Fin k → ℝ := u₀ + θ⁻¹ • (u - u₀)
      have hw_norm : ‖w‖ < ρ := by
        have h1 : ‖u - u₀‖ < (ρ - ‖u₀‖) * θ / 2 := hu.trans_le (min_le_left _ _)
        have h2 : θ⁻¹ * ‖u - u₀‖ < (ρ - ‖u₀‖) / 2 := by
          rw [← lt_div_iff₀' (inv_pos.mpr hθ_pos), div_inv_eq_mul]; linarith
        calc ‖w‖ ≤ ‖u₀‖ + ‖θ⁻¹ • (u - u₀)‖ := norm_add_le _ _
          _ = ‖u₀‖ + θ⁻¹ * ‖u - u₀‖ := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hθ_pos.le)]
          _ < ρ := by linarith [sub_pos.mpr hu₀n]
      obtain ⟨Pw, hPw, hPw_eq⟩ := hfeas w hw_norm
      obtain ⟨hPmix, hintm, hwmix⟩ :=
        wassersteinEDist_two_convex_combo Φ hΦ Q P₀ Pw h1θ hθ_pos.le (sub_add_cancel 1 θ)
      refine ⟨hu_norm, _, hPmix, fun j ↦ ?_, ?_⟩
      · rw [hintm j, hPw_eq j]
        have hu₀' : ∫ x, Φ x j ∂P₀ = t j + u₀ j := by linarith [hu₀ j]
        rw [hu₀', show w j = u₀ j + θ⁻¹ * (u j - u₀ j) from rfl]
        have hθ_ne := hθ_pos.ne'; field_simp; ring
      · have hw_bd := (wassersteinEDist_two_compact_bound Pw Q hD).2
        have h0_le : (1 - θ) * (TauCeti.wassersteinEDist 2 P₀ Q).toReal ^ 2 ≤
            (TauCeti.wassersteinEDist 2 P₀ Q).toReal ^ 2 :=
          mul_le_of_le_one_left (sq_nonneg _) (by linarith)
        have hP₀_eq : (TauCeti.wassersteinEDist 2 P₀ Q).toReal ^ 2 = r₀ - δ := by dsimp [δ]; ring
        rw [mem_Ioi] at hr; dsimp only at hr ⊢
        linarith [mul_le_mul_of_nonneg_left hw_bd hθ_pos.le]
    have hnot : (0, vopt) ∉ S₀ := by
      rintro ⟨_, P, hP, hu, hr⟩
      have hPfeas : P ∈ momentConstraintSet Φ t :=
        (mem_momentConstraintSet_iff).2 ⟨hP, integrable_coord_compact hΦ P, fun j ↦ by
          have := hu j; simp only [Pi.zero_apply] at this; linarith⟩
      linarith [isMinOn_iff.mp hmin P hPfeas]
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hS_conv hS_open hnot
    let α : Fin k → ℝ := fun j ↦ f (Pi.single j 1, 0)
    let β : ℝ := f (0, 1)
    have hf_eq := extract_linear_functional f
    have hβ_neg : β < 0 := by
      obtain ⟨P₀, hP₀, hP₀_eq⟩ := hfeas 0 (by simpa using hρ)
      let r₀ : ℝ := max ((TauCeti.wassersteinEDist 2 P₀ Q).toReal ^ 2) vopt + 1
      have hmem : (0, r₀) ∈ S₀ := ⟨by simpa using hρ, P₀, hP₀, fun j ↦ by simp [hP₀_eq j],
        by linarith [le_max_left ((TauCeti.wassersteinEDist 2 P₀ Q).toReal ^ 2) vopt]⟩
      have hlt := hf (0, r₀) hmem
      rw [hf_eq 0 r₀, hf_eq 0 vopt] at hlt
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hlt
      have hr_gt : 0 < r₀ - vopt := by
        linarith [le_max_right ((TauCeti.wassersteinEDist 2 P₀ Q).toReal ^ 2) vopt]
      nlinarith
    let lam : Fin k → ℝ := fun j ↦ -(α j / β)
    have hvar : ∀ P : Measure K, IsProbabilityMeasure P →
        (TauCeti.wassersteinEDist 2 Popt Q).toReal ^ 2 - ∑ j, lam j * ∫ x, Φ x j ∂Popt ≤
          (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 - ∑ j, lam j * ∫ x, Φ x j ∂P := by
      intro P hP
      let vP : Fin k → ℝ := fun j ↦ ∫ x, Φ x j ∂P - t j
      let θ : ℝ := min 1 ((ρ / 2) / (‖vP‖ + 1))
      have hθ_pos : 0 < θ := lt_min one_pos (by positivity)
      have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr (min_le_left _ _)
      have hθv : ‖θ • vP‖ < ρ := by
        rw [norm_smul, Real.norm_of_nonneg hθ_pos.le]
        have hle := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) ((ρ / 2) / (‖vP‖ + 1)))
          (norm_nonneg vP)
        have hlt2 : (ρ / 2) / (‖vP‖ + 1) * ‖vP‖ < ρ / 2 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith [norm_nonneg vP]
        linarith
      obtain ⟨hPmix, hintm, hwmix⟩ :=
        wassersteinEDist_two_convex_combo Φ hΦ Q Popt P h1θ hθ_pos.le (sub_add_cancel 1 θ)
      have hineq_eps : ∀ ε > 0,
          vopt ≤ (1 - θ) * vopt + θ * (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 -
            θ * ∑ j, lam j * vP j + ε := fun ε hε ↦ by
        let r : ℝ := (1 - θ) * vopt + θ * (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 + ε
        have hlt := hf (θ • vP, r) ⟨hθv, _, hPmix, fun j ↦ by
          rw [hintm j, hPopt_mem.2.2 j]; simp [vP]; ring, by dsimp [r]; linarith⟩
        rw [hf_eq (θ • vP) r, hf_eq 0 vopt] at hlt
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hlt
        have hα_eq : ∀ j, α j = -(β * lam j) := fun j ↦ by
          dsimp [lam]; rw [mul_neg, mul_div_cancel₀ _ hβ_neg.ne, neg_neg]
        have hlin : β * (r - ∑ j, lam j * (θ * vP j)) < β * vopt := by
          have hrew : ∑ j, α j * (θ • vP) j + β * r =
              β * (r - ∑ j, lam j * (θ * vP j)) := by
            rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, add_comm (β * r),
              ← Finset.sum_neg_distrib]
            refine congrArg (· + β * r) (Finset.sum_congr rfl fun j _ ↦ ?_)
            rw [hα_eq j, Pi.smul_apply, smul_eq_mul]; ring
          linarith
        have hdiv : vopt < r - ∑ j, lam j * (θ * vP j) := by nlinarith
        have hsum_θ : ∑ j, lam j * (θ * vP j) = θ * ∑ j, lam j * vP j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        dsimp only [r] at hdiv; rw [hsum_θ] at hdiv; linarith
      have hle0 := le_of_forall_pos_le_add hineq_eps
      have hdiv_θ := le_of_mul_le_mul_left (by linarith :
        θ * vopt ≤ θ * ((TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 - ∑ j, lam j * vP j)) hθ_pos
      have hsum_eq : ∑ j, lam j * vP j =
          ∑ j, lam j * ∫ x, Φ x j ∂P - ∑ j, lam j * ∫ x, Φ x j ∂Popt := by
        simp only [vP, mul_sub, Finset.sum_sub_distrib, hPopt_mem.2.2]
      dsimp only [vopt] at hdiv_θ; linarith
    exact ⟨lam, isKantorovichFairnessOpt_of_lagrangian_ineq hΦ lam hvar⟩
  · rintro ⟨lam, hopt⟩; refine isMinOn_iff.2 fun P hPfeas ↦ ?_
    have hPm := (mem_momentConstraintSet_iff).1 hPfeas
    have : IsProbabilityMeasure P := hPm.1
    have hvar := lagrangian_lower_bound_of_isKantorovichFairnessOpt hΦ hopt (P := P)
    have hsum_eq : ∑ j, lam j * ∫ x, Φ x j ∂Popt = ∑ j, lam j * ∫ x, Φ x j ∂P :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hPopt_mem.2.2 j, hPm.2.2 j]
    linarith

/-- Singleton Monge recovery: if `IsKantorovichFairnessOpt Popt Q Φ lam` holds and `T y` is the
`Q`-almost everywhere unique argmin in `kantorovichArgminSet Φ lam`, then `Popt = Q.map T`. -/
theorem isPushforward_of_isKantorovichFairnessOpt_unique {K : Type*} [PseudoMetricSpace K]
    [MeasurableSpace K] {k : ℕ} {Popt Q : Measure K} {Φ : K → Fin k → ℝ} {lam : Fin k → ℝ}
    {T : K → K} (hT : Measurable T) (hopt : IsKantorovichFairnessOpt Popt Q Φ lam)
    (huniq : ∀ᵐ y ∂Q, ∀ x : K, (x, y) ∈ kantorovichArgminSet Φ lam → x = T y) :
    Popt = Q.map T := by
  obtain ⟨π, hπ, hae⟩ := hopt
  have hπc := hπ.toIsCoupling
  have hae_uniq : ∀ᵐ z ∂π, z.1 = T z.2 := by
    filter_upwards [hae, hπc.measurePreserving_snd.quasiMeasurePreserving.ae huniq]
      with z hz hqz
    exact hqz z.1 hz
  calc Popt = π.map Prod.fst := hπc.measurePreserving_fst.map_eq.symm
    _ = π.map (T ∘ Prod.snd) := Measure.map_congr hae_uniq
    _ = (π.map Prod.snd).map T := (Measure.map_map hT measurable_snd).symm
    _ = Q.map T := by rw [hπc.measurePreserving_snd.map_eq]

end MainTheorems

section Witnesses

private lemma ceSplitWeights_isWeightVec_duality :
    IsWeightVec ![(1 / 4 : ℝ), 1 / 4, 1 / 2] := by
  rw [isWeightVec_iff]
  refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_three]; norm_num⟩
  fin_cases i <;> norm_num

/-- Joint non-vacuity witness for `wassersteinIneq_minimizer_iff_kantorovichOpt` and
`wassersteinEq_minimizer_iff_kantorovichOpt` on `ceCompactSet ⊆ ℝ²`: compactness, continuity,
moment feasibility, Slater's condition, finite-dimensional interiority, and minimality hold
jointly for the non-pushforward minimizer `PoptK`, yielding `IsKantorovichFairnessOpt`. -/
theorem kantorovichFairnessOpt_ceCompactSet_witness :
    let p₀ : ceCompactSet := ⟨!₂[(1 : ℝ), (-1 / 2 : ℝ)],
      mem_ceCompactSet_iff _ |>.2 fun j ↦ by fin_cases j <;> simp; norm_num⟩
    let p₁ : ceCompactSet := ⟨ceEmpPts 0, ce_slater_and_support.2.1 0⟩
    let p₂ : ceCompactSet := ⟨ceEmpPts 1, ce_slater_and_support.2.1 1⟩
    let QK : Measure ceCompactSet := uniformProbMeasure ![p₁, p₂]
    let PoptK : Measure ceCompactSet :=
      finiteProbMeasure ![p₀, p₁, p₂] ![(1 / 4 : ℝ), 1 / 4, 1 / 2]
    let ΦK : ceCompactSet → Fin 1 → ℝ := fun x j ↦ cePhi x.1 j
    IsProbabilityMeasure QK ∧
      PoptK ∈ momentConstraintSet ΦK ceTarget ∧
      PoptK ∈ momentIneqConstraintSet ΦK ceTarget ∧
      (∃ lam : Fin 1 → ℝ, (∀ j, 0 ≤ lam j) ∧
        (∀ j, lam j * (ceTarget j - ∫ x, ΦK x j ∂PoptK) = 0) ∧
        IsKantorovichFairnessOpt PoptK QK ΦK lam) ∧
      (∃ lam : Fin 1 → ℝ, IsKantorovichFairnessOpt PoptK QK ΦK lam) ∧
      (∀ T : ceCompactSet → ceCompactSet, PoptK ≠ QK.map T) := by
  intro p₀ p₁ p₂ QK PoptK ΦK
  have : CompactSpace ceCompactSet := isCompact_iff_compactSpace.1 ceCompactSet_properties.2.1
  have : Nonempty ceCompactSet := ceCompactSet_properties.1.to_subtype
  have hΦK : Continuous ΦK := continuous_pi fun j ↦ by
    have hce : (fun x : ceCompactSet ↦ ΦK x j) = (fun x ↦ cePhi x 0) ∘ Subtype.val :=
      funext fun x ↦ by simp [ΦK, cePhi_apply]
    exact hce ▸ cePhi_contDiff.continuous.comp continuous_subtype_val
  have hQK_prob : IsProbabilityMeasure QK := isProbabilityMeasure_uniformProbMeasure _
  have hPoptK_prob : IsProbabilityMeasure PoptK :=
    isProbabilityMeasure_finiteProbMeasure _ ceSplitWeights_isWeightVec_duality
  have hPoptK_eq : PoptK ∈ momentConstraintSet ΦK ceTarget := by
    rw [mem_momentConstraintSet_iff]
    refine ⟨hPoptK_prob, integrable_coord_compact hΦK PoptK, fun j ↦ ?_⟩
    rw [show PoptK = finiteProbMeasure ![p₀, p₁, p₂] ![(1 / 4 : ℝ), 1 / 4, 1 / 2] from rfl,
      integral_finiteProbMeasure _ ceSplitWeights_isWeightVec_duality.nonneg]
    simp [ΦK, Fin.sum_univ_three, p₀, p₁, p₂, ceEmpPts_zero, ceEmpPts_one]
  have hPoptK_ineq : PoptK ∈ momentIneqConstraintSet ΦK ceTarget :=
    momentConstraintSet_subset_momentIneqConstraintSet ΦK ceTarget hPoptK_eq
  let e10K : ceCompactSet := ⟨!₂[(1 : ℝ), (0 : ℝ)],
    (mem_ceCompactSet_iff _).2 fun j ↦ by fin_cases j <;> simp⟩
  let e00K : ceCompactSet := ⟨!₂[(0 : ℝ), (0 : ℝ)],
    (mem_ceCompactSet_iff _).2 fun j ↦ by fin_cases j <;> simp⟩
  have hslater : ∃ P₀ : Measure ceCompactSet, IsProbabilityMeasure P₀ ∧
      ∀ j, ceTarget j < ∫ x, ΦK x j ∂P₀ := by
    refine ⟨Measure.dirac e10K, inferInstance, fun j ↦ ?_⟩
    simp [ΦK, e10K]; norm_num
  have hint : ∃ ρ > 0, ∀ v : Fin 1 → ℝ, ‖v‖ < ρ →
      ∃ P : Measure ceCompactSet, IsProbabilityMeasure P ∧
        ∀ j, ∫ x, ΦK x j ∂P = ceTarget j + v j := by
    refine ⟨1 / 8, by norm_num, fun v hv ↦ ?_⟩
    let a : ℝ := 1 / 4 + v 0
    have hv0 : |v 0| < 1 / 8 := (norm_le_pi_norm v 0).trans_lt hv
    have ha0 : 0 ≤ a := by dsimp only [a]; linarith [(abs_lt.1 hv0).1]
    have ha1 : a ≤ 1 := by dsimp only [a]; linarith [(abs_lt.1 hv0).2]
    let Pv : Measure ceCompactSet :=
      ENNReal.ofReal a • Measure.dirac e10K + ENNReal.ofReal (1 - a) • Measure.dirac e00K
    have hPv_prob : IsProbabilityMeasure Pv := ⟨by
      simp only [Pv, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add ha0 (sub_nonneg.2 ha1), add_sub_cancel, ENNReal.ofReal_one]⟩
    refine ⟨Pv, hPv_prob, fun j ↦ ?_⟩
    have h0 : j = 0 := Subsingleton.elim j 0
    subst h0
    have hint1 : Integrable (fun x : ceCompactSet ↦ ΦK x 0) (Measure.dirac e10K) :=
      integrable_dirac (a := e10K) (f := fun x : ceCompactSet ↦ ΦK x 0) eNorm_lt_top
    have hint2 : Integrable (fun x : ceCompactSet ↦ ΦK x 0) (Measure.dirac e00K) :=
      integrable_dirac (a := e00K) (f := fun x : ceCompactSet ↦ ΦK x 0) eNorm_lt_top
    rw [integral_add_measure (hint1.smul_measure ENNReal.ofReal_ne_top)
        (hint2.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal (sub_nonneg.2 ha1)]
    simp [ΦK, e10K, e00K, a]
  have hPoptK_ub : (TauCeti.wassersteinEDist 2 PoptK QK).toReal ^ 2 ≤ 1 / 4 := by
    let x : Fin 3 → ceCompactSet := ![p₀, p₁, p₂]
    let w : Fin 3 → ℝ := ![(1 / 4 : ℝ), 1 / 4, 1 / 2]
    let v : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
    let W : Fin 3 → Fin 2 → ℝ := ![![1 / 4, 0], ![1 / 4, 0], ![0, 1 / 2]]
    have hW : IsDiscreteCoupling w v W := by
      rw [isDiscreteCoupling_iff]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [W]
      · fin_cases i <;> simp [W, w, Fin.sum_univ_two]
      · fin_cases j
        · simp [W, v, Fin.sum_univ_three]; norm_num
        · simp [W, v, Fin.sum_univ_three]
    have hub := wassersteinEDist_two_finiteProbMeasure_toReal_sq_le_of_isDiscreteCoupling
      x ![p₁, p₂] hW
    have hv : QK = finiteProbMeasure ![p₁, p₂] v := by
      rw [show QK = uniformProbMeasure ![p₁, p₂] from rfl, uniformProbMeasure_def]
      congr 1; ext i; fin_cases i <;> simp [v]
    have hcost : ∑ i, ∑ j, W i j * dist (x i) (![p₁, p₂] j) ^ 2 = 1 / 4 := by
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, Subtype.dist_eq,
        EuclideanSpace.dist_sq_eq, Real.dist_eq]
      simp [W, x, p₀, p₁, p₂, ceEmpPts_zero, ceEmpPts_one]
    rw [show PoptK = finiteProbMeasure x w from rfl, hv]
    exact hub.trans_eq hcost
  have hQK_map : QK.map Subtype.val = ceEmpMeasure := by
    rw [show QK = uniformProbMeasure ![p₁, p₂] from rfl,
      map_uniformProbMeasure _ measurable_subtype_coe, ceEmpMeasure_def]
    congr 1; ext i; fin_cases i <;> rfl
  have hlb : ∀ P ∈ momentIneqConstraintSet ΦK ceTarget,
      (1 / 4 : ℝ) ≤ (TauCeti.wassersteinEDist 2 P QK).toReal ^ 2 := by
    intro P hP
    have hPm := (mem_momentIneqConstraintSet_iff).1 hP
    have : IsProbabilityMeasure P := hPm.1
    let P' : Measure (EuclideanSpace ℝ (Fin 2)) := P.map Subtype.val
    have : IsProbabilityMeasure P' :=
      ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
        measure_univ]⟩
    have hP'_supp : P' ceCompactSetᶜ = 0 := by
      rw [Measure.map_apply measurable_subtype_coe ceCompactSet_properties.2.2.2.compl]
      have hpre : (Subtype.val ⁻¹' ceCompactSetᶜ : Set ceCompactSet) = ∅ := by
        ext ⟨x, hx⟩; simp
      rw [hpre, measure_empty]
    have hP'_feas : P' ∈ momentIneqConstraintSet cePhi ceTarget := by
      rw [mem_momentIneqConstraintSet_iff]
      refine ⟨inferInstance, fun j ↦ ?_, fun j ↦ ?_⟩
      · have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ cePhi x j) := by
          simpa [cePhi_apply] using cePhi_contDiff.continuous
        exact (integrable_map_measure hc.aestronglyMeasurable
          measurable_subtype_coe.aemeasurable).2 (hPm.2.1 j)
      · have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ cePhi x j) := by
          simpa [cePhi_apply] using cePhi_contDiff.continuous
        rw [integral_map measurable_subtype_coe.aemeasurable hc.aestronglyMeasurable]
        exact hPm.2.2 j
    have hce := ce_lower_bound hP'_feas hP'_supp
    have hw_le := wassersteinEDist_two_map_descriptor_le measurable_edist P QK
      measurable_subtype_coe isometry_subtype_coe.lipschitzWith
    rw [hQK_map, ENNReal.coe_one, one_mul] at hw_le
    obtain ⟨D, _, hD⟩ := compact_dist_sq_bound (K := ceCompactSet)
    have hne := (wassersteinEDist_two_compact_bound P QK hD).1
    have htoReal : (TauCeti.wassersteinEDist 2 P' ceEmpMeasure).toReal ≤
        (TauCeti.wassersteinEDist 2 P QK).toReal := ENNReal.toReal_mono hne hw_le
    nlinarith [ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 2 P' ceEmpMeasure),
      ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 2 P QK)]
  have hmin_ineq : IsMinOn (fun P ↦ (TauCeti.wassersteinEDist 2 P QK).toReal ^ 2)
      (momentIneqConstraintSet ΦK ceTarget) PoptK :=
    isMinOn_iff.2 fun P hP ↦ hPoptK_ub.trans (hlb P hP)
  have hmin_eq : IsMinOn (fun P ↦ (TauCeti.wassersteinEDist 2 P QK).toReal ^ 2)
      (momentConstraintSet ΦK ceTarget) PoptK :=
    isMinOn_iff.2 fun P hP ↦
      hPoptK_ub.trans (hlb P (momentConstraintSet_subset_momentIneqConstraintSet _ _ hP))
  have hnot_push : ∀ T : ceCompactSet → ceCompactSet, PoptK ≠ QK.map T := by
    intro T hTeq
    have hp01 : p₁ ≠ p₀ := fun h ↦ by
      have h0 := congrArg (fun z : ceCompactSet ↦ z.1 0) h
      simp [p₀, p₁, ceEmpPts_zero] at h0
    have hp02 : p₂ ≠ p₀ := fun h ↦ by
      have h0 := congrArg (fun z : ceCompactSet ↦ z.1 0) h
      simp [p₀, p₂, ceEmpPts_one] at h0
    have hp0_split : PoptK.real {p₀} = 1 / 4 := by
      rw [show PoptK = finiteProbMeasure ![p₀, p₁, p₂] ![(1 / 4 : ℝ), 1 / 4, 1 / 2] from rfl,
        Measure.real_def, finiteProbMeasure_apply_of_measurableSingletonClass]
      simp [Fin.sum_univ_three, hp01, hp02]
    have hp0_map : (QK.map T).real {p₀} =
        (Nat.card {i : Fin 2 | (![p₁, p₂] i) ∈ T ⁻¹' {p₀}} : ℝ) / 2 := by
      have hTm : AEMeasurable T QK := aemeasurable_finiteProbMeasure ![p₁, p₂] _ T
      rw [Measure.real_def, Measure.map_apply_of_aemeasurable hTm (measurableSet_singleton p₀),
        ← Measure.real_def, show QK = uniformProbMeasure ![p₁, p₂] from rfl,
        uniformProbMeasure_real_set]
      simp
    have hne : PoptK.real {p₀} ≠ (QK.map T).real {p₀} := by
      rw [hp0_split, hp0_map]
      intro h
      have hk : 2 * Nat.card {i : Fin 2 | (![p₁, p₂] i) ∈ T ⁻¹' {p₀}} = 1 := by
        exact_mod_cast (by linarith : (2 : ℝ) *
          (Nat.card {i : Fin 2 | (![p₁, p₂] i) ∈ T ⁻¹' {p₀}} : ℝ) = 1)
      omega
    exact hne (congrArg (fun μ : Measure ceCompactSet ↦ μ.real {p₀}) hTeq)
  exact ⟨hQK_prob, hPoptK_eq, hPoptK_ineq,
    (wassersteinIneq_minimizer_iff_kantorovichOpt hΦK hPoptK_ineq hslater).1 hmin_ineq,
    (wassersteinEq_minimizer_iff_kantorovichOpt hΦK hPoptK_eq hint).1 hmin_eq,
    hnot_push⟩

end Witnesses

end Papers.arxiv_2507_20708
