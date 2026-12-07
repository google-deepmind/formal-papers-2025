module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Figueiredo, Steven Adams, Peyman
   Mohajerin Esfahani, Luca Laurenti, "Efficient Uncertainty Propagation with Guarantees in
   Wasserstein Distance", arXiv:2506.08689 (v2), https://arxiv.org/abs/2506.08689. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Logic.Equiv.Fintype
public import Papers.arxiv_2506_08689.ErrorBounds

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Converging Quantization Operators and Convergence Rates

This module formalizes Subsection 6.2 and Appendix A.4–A.5 of *Efficient Uncertainty Propagation
with Guarantees in Wasserstein Distance* (`arXiv:2506.08689v2`). All results in this module are
proved under standard Lean axioms.

1. **Triangle-inequality stability of worst-case pushforward Wasserstein distances**:
   - Lemma 6.1 (`\label{prop:bound-on-convergence-problem-1}`, eq. (22)) and Appendix A.4
     (`\label{proof:prop:bound-on-convergence-problem-1}`): general stability bound
     `abs_worstCasePushforwardDist_sub_le` and Lipschitz specialization
     `abs_worstCasePushforwardDist_sub_le_of_lipschitz`.
2. **Uniform hypercube discretization and quantitative convergence rates**:
   - Theorem 6.2 (`\label{prop:convergence-algorithm-error-approx}`, eq. (23)) and Appendix A.5
     (`\label{proof:prop:convergence-algorithm-error-approx}`): explicit grid-index bijection
     `finPiEquiv`, one-dimensional cells `intervalUniformCell`, closed hypercubes
     `closedHypercube`, uniform partition `hypercubeUniformPart` and midpoints
     `hypercubeUniformCenter`, tail-augmented partition `hypercubeAugmentedPart` and centers
     `hypercubeAugmentedCenter`, partition verification
     `hypercubeAugmentedPart_isMeasurablePartitionOf`, quantitative convergence rates
     (`hypercubeConvergenceRate_of_radius`, `hypercubeConvergenceRate`,
     `hypercubeConvergenceRate_of_one_le`), and existential convergence on $\mathbb{R}^d$
     (`exists_solvesMainProblem_univ`).
3. **Normalizing-flow quantization and threshold resolution**:
   - Remark 4 (`\label{remark:algorithm-quantization-gaussian-cas}`, Footnote 7): pushforward
     Lipschitz quantization bound `normalizingFlow_quantizedDist_le` and Problem 1 resolution
     `solvesMainProblem_of_lipschitz_quantizationError_le` under
     $\mathcal{L}_f \theta_d \le \varepsilon$.

## Main declarations

- `Papers.«arxiv-2506.08689».abs_worstCasePushforwardDist_sub_le`,
  `Papers.«arxiv-2506.08689».abs_worstCasePushforwardDist_sub_le_of_lipschitz`.
- `Papers.«arxiv-2506.08689».finPiEquiv`,
  `Papers.«arxiv-2506.08689».intervalUniformCell`,
  `Papers.«arxiv-2506.08689».closedHypercube`,
  `Papers.«arxiv-2506.08689».hypercubeUniformPart`,
  `Papers.«arxiv-2506.08689».hypercubeUniformCenter`,
  `Papers.«arxiv-2506.08689».hypercubeAugmentedPart`,
  `Papers.«arxiv-2506.08689».hypercubeAugmentedCenter`,
  `Papers.«arxiv-2506.08689».hypercubeAugmentedPart_isMeasurablePartitionOf`,
  `Papers.«arxiv-2506.08689».hypercubeConvergenceRate_of_radius`,
  `Papers.«arxiv-2506.08689».hypercubeConvergenceRate`,
  `Papers.«arxiv-2506.08689».hypercubeConvergenceRate_of_one_le`,
  `Papers.«arxiv-2506.08689».exists_solvesMainProblem_univ`.
- `Papers.«arxiv-2506.08689».normalizingFlow_quantizedDist_le`,
  `Papers.«arxiv-2506.08689».solvesMainProblem_of_lipschitz_quantizationError_le`.

## Source correspondence

- `method_discretization.tex`: Subsection 6.2
  (`\label{section:constructing-converging-quant-operator}`), Lemma 6.1
  (`\label{prop:bound-on-convergence-problem-1}`, eq. (22)), Theorem 6.2
  (`\label{prop:convergence-algorithm-error-approx}`, eq. (23)), and Remark 4
  (`\label{remark:algorithm-quantization-gaussian-cas}`, Footnote 7).
- `appendix_proofs.tex`: Appendix A.4 (`\label{proof:prop:bound-on-convergence-problem-1}`) and
  Appendix A.5 (`\label{proof:prop:convergence-algorithm-error-approx}`).

## Formalization notes

None for the results in this module.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_08689

/-! ### 1. Triangle-Inequality Stability Bound (Lemma 6.1 & Appendix A.4) -/

section ConvergenceStability

private lemma wassersteinEDist_map_le_mul_on {E F : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [PseudoMetricSpace F] [MeasurableSpace F] [SecondCountableTopology F]
    [OpensMeasurableSpace F] (p : ℝ≥0∞) {X : Set E} {f : E → F} (hf : Measurable f) {L : ℝ}
    (hL : 0 ≤ L) (hLip : ∀ x ∈ X, ∀ y ∈ X, dist (f x) (f y) ≤ L * dist x y) (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμX : μ Xᶜ = 0) (hνX : ν Xᶜ = 0) :
    TauCeti.wassersteinEDist p (μ.map f) (ν.map f) ≤
      ENNReal.ofReal L * TauCeti.wassersteinEDist p μ ν := by
  let K : ℝ≥0 := ⟨L, hL⟩
  have hK : (K : ℝ≥0∞) = ENNReal.ofReal L := (ENNReal.ofReal_eq_coe_nnreal hL).symm
  have hmeas : Measurable fun z : E × E ↦ edist (f z.1) (f z.2) :=
    (measurable_edist (α := F)).comp (hf.prodMap hf)
  have h_eLp : ∀ π : Measure (E × E), TauCeti.IsCoupling π μ ν →
      eLpNorm (fun z : E × E ↦ edist (f z.1) (f z.2)) p π ≤
        (K : ℝ≥0∞) * eLpNorm (fun z : E × E ↦ edist z.1 z.2) p π := by
    intro π hπ
    have hae1 : ∀ᵐ z : E × E ∂π, z.1 ∈ X :=
      hπ.measurePreserving_fst.quasiMeasurePreserving.ae (mem_ae_iff.2 hμX)
    have hae2 : ∀ᵐ z : E × E ∂π, z.2 ∈ X :=
      hπ.measurePreserving_snd.quasiMeasurePreserving.ae (mem_ae_iff.2 hνX)
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' hmeas.aestronglyMeasurable ?_ p).trans_eq
      (ENNReal.smul_def K _)
    filter_upwards [hae1, hae2] with z hz1 hz2
    simpa only [eNorm_eq_self, ENNReal.smul_def, hK, edist_dist, ← ENNReal.ofReal_mul hL] using
      ENNReal.ofReal_le_ofReal (hLip z.1 hz1 z.2 hz2)
  rw [← hK]
  by_cases hK0 : K = 0
  · rw [hK0] at h_eLp ⊢
    simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero]
    exact nonpos_iff_eq_zero.1 ((TauCeti.wassersteinEDist_map_le_eLpNorm_of_measurable_edist
      (TauCeti.isCoupling_prod μ ν) (measurable_edist (α := F))
      hf.aemeasurable hf.aemeasurable).trans (by
      simpa using h_eLp (μ.prod ν) (TauCeti.isCoupling_prod μ ν)))
  · have hc0 : (K : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hK0
    have hc_top : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    rw [← ENNReal.inv_mul_le_iff hc0 hc_top]
    refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
    rw [ENNReal.inv_mul_le_iff hc0 hc_top]
    exact (TauCeti.wassersteinEDist_map_le_eLpNorm_of_measurable_edist hπ
      (measurable_edist (α := F)) hf.aemeasurable hf.aemeasurable).trans (h_eLp π hπ)

private lemma worstCasePushforwardDist_le_add_of_edist {E F : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [PseudoMetricSpace F] [MeasurableSpace F] [StandardBorelSpace F]
    [SecondCountableTopology F] [OpensMeasurableSpace F] {ρ : ℝ} (hp1 : 1 ≤ ENNReal.ofReal ρ)
    {X : Set E} {f : E → F} (μ ν₁ ν₂ : Measure E) [IsFiniteMeasure ν₂] (θ : ℝ)
    {w : ℝ} (hw_nonneg : 0 ≤ w)
    (hw_eq : ENNReal.ofReal w = TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (ν₂.map f) (ν₁.map f))
    (hfin2 : worstCasePushforwardEDist ρ X f μ ν₂ θ ≠ ⊤) :
    worstCasePushforwardDist ρ X f μ ν₁ θ ≤ worstCasePushforwardDist ρ X f μ ν₂ θ + w := by
  let _ : IsFiniteMeasure (ν₂.map f) := Measure.isFiniteMeasure_map ν₂ f
  have hed : worstCasePushforwardEDist ρ X f μ ν₁ θ ≤
      worstCasePushforwardEDist ρ X f μ ν₂ θ + ENNReal.ofReal w := by
    refine iSup₂_le fun Q hQ ↦ ?_
    obtain ⟨hQP, _, _⟩ := (mem_ambiguityBall_iff).1 hQ
    let _ : IsProbabilityMeasure Q := hQP
    calc TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (Q.map f) (ν₁.map f)
        ≤ TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (Q.map f) (ν₂.map f) +
          TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (ν₂.map f) (ν₁.map f) :=
          TauCeti.wassersteinEDist_triangle (X := F) measurable_edist hp1 _ _ _
      _ ≤ worstCasePushforwardEDist ρ X f μ ν₂ θ + ENNReal.ofReal w :=
          add_le_add (le_iSup₂ (f := fun Q' _ ↦
            TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (Q'.map f) (ν₂.map f)) Q hQ) hw_eq.symm.le
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin2, ENNReal.ofReal_ne_top⟩) hed
  rwa [ENNReal.toReal_add hfin2 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hw_nonneg] at hto

/-- Under finiteness of the two worst-case pushforward extended distances, the worst-case
pushforward Wasserstein distance with respect to `ν` differs from that with respect to `μ` by at
most `wassersteinDist ρ (μ.map f) (ν.map f)`. -/
theorem abs_worstCasePushforwardDist_sub_le {E F : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [PseudoMetricSpace F] [MeasurableSpace F] [StandardBorelSpace F]
    [SecondCountableTopology F] [OpensMeasurableSpace F] {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E}
    {f : E → F} {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (θ : ℝ)
    (hfin1 : worstCasePushforwardEDist ρ X f μ ν θ ≠ ⊤)
    (hfin2 : worstCasePushforwardEDist ρ X f μ μ θ ≠ ⊤) :
    |worstCasePushforwardDist ρ X f μ ν θ - worstCasePushforwardDist ρ X f μ μ θ| ≤
      wassersteinDist ρ (μ.map f) (ν.map f) := by
  have hp1 : 1 ≤ ENNReal.ofReal ρ := by simpa using ENNReal.ofReal_le_ofReal hρ
  let _ : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map μ f
  let _ : IsFiniteMeasure (ν.map f) := Measure.isFiniteMeasure_map ν f
  by_cases hne : (ambiguityBall ρ X μ θ).Nonempty
  · obtain ⟨Q₀, hQ₀⟩ := hne
    obtain ⟨hQ₀P, _, _⟩ := (mem_ambiguityBall_iff).1 hQ₀
    let _ : IsProbabilityMeasure Q₀ := hQ₀P
    have hW1 : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (Q₀.map f) (ν.map f) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin1 (le_iSup₂ (f := fun Q _ ↦
        TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (Q.map f) (ν.map f)) Q₀ hQ₀)
    have hW2 : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (μ.map f) (Q₀.map f) ≠ ⊤ := by
      rw [TauCeti.wassersteinEDist_comm measurable_edist]
      exact ne_top_of_le_ne_top hfin2 (le_iSup₂ (f := fun Q _ ↦
        TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (Q.map f) (μ.map f)) Q₀ hQ₀)
    have hW_fin : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (μ.map f) (ν.map f) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hW2, hW1⟩)
        (TauCeti.wassersteinEDist_triangle (X := F) measurable_edist hp1
          (μ.map f) (Q₀.map f) (ν.map f))
    let w : ℝ := wassersteinDist ρ (μ.map f) (ν.map f)
    have hw_eq : ENNReal.ofReal w =
        TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (μ.map f) (ν.map f) :=
      ofReal_wassersteinDist hW_fin
    have hw_comm : ENNReal.ofReal w =
        TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (ν.map f) (μ.map f) := by
      rw [hw_eq, TauCeti.wassersteinEDist_comm measurable_edist]
    have hreal1 := worstCasePushforwardDist_le_add_of_edist hp1 μ ν μ θ
      (wassersteinDist_nonneg _ _ _) hw_eq hfin2
    have hreal2 := worstCasePushforwardDist_le_add_of_edist hp1 μ μ ν θ
      (wassersteinDist_nonneg _ _ _) hw_comm hfin1
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    simp [worstCasePushforwardDist_def, worstCasePushforwardEDist_def, hne,
      wassersteinDist_nonneg]

private lemma worstCasePushforwardEDist_self_ne_top_of_lipschitz {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {ρ : ℝ} {X : Set E} {f : E → F} (hf : Measurable f)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x ∈ X, ∀ y ∈ X, ‖f x - f y‖ ≤ L * ‖x - y‖)
    {μ : Measure E} (hμ : IsFiniteMomentProb ρ X μ) (θ : ℝ) :
    worstCasePushforwardEDist ρ X f μ μ θ ≠ ⊤ := by
  let _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hLip_dist : ∀ x ∈ X, ∀ y ∈ X, dist (f x) (f y) ≤ L * dist x y := fun x hx y hy ↦ by
    simpa only [dist_eq_norm] using hLip x hx y hy
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal L * ENNReal.ofReal θ)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
  refine iSup₂_le fun Q hQ ↦ ?_
  obtain ⟨hQP, hQX, hWQ⟩ := (mem_ambiguityBall_iff).1 hQ
  let _ : IsProbabilityMeasure Q := hQP
  exact (wassersteinEDist_map_le_mul_on (ENNReal.ofReal ρ) hf hL hLip_dist Q μ
    hQX hμ.compl_eq_zero).trans (mul_le_mul_of_nonneg_left hWQ zero_le)

/-- When `f` is `L`-Lipschitz on `X` (`0 ≤ L`) and all quantization locations `c k` lie in `X`,
both worst-case pushforward extended distances are finite and their difference is bounded both by
`wassersteinDist ρ (μ.map f) ((quantizedDist μ R c).map f)` and by
`L * quantizationError ρ μ R c`. -/
theorem abs_worstCasePushforwardDist_sub_le_of_lipschitz {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [StandardBorelSpace F]
    [SecondCountableTopology F] {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E} {f : E → F} (hf : Measurable f)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x ∈ X, ∀ y ∈ X, ‖f x - f y‖ ≤ L * ‖x - y‖)
    {μ : Measure E} (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) {c : Fin N → E} (hc : ∀ k, c k ∈ X) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    |worstCasePushforwardDist ρ X f μ (quantizedDist μ R c) θ -
      worstCasePushforwardDist ρ X f μ μ θ| ≤
        wassersteinDist ρ (μ.map f) ((quantizedDist μ R c).map f) ∧
    |worstCasePushforwardDist ρ X f μ (quantizedDist μ R c) θ -
      worstCasePushforwardDist ρ X f μ μ θ| ≤ L * quantizationError ρ μ R c := by
  let _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let _ : IsProbabilityMeasure (quantizedDist μ R c) :=
    isProbabilityMeasure_quantizedDist hR.2 c μ
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hfin1 : worstCasePushforwardEDist ρ X f μ (quantizedDist μ R c) θ ≠ ⊤ :=
    worstCasePushforwardEDist_quantizedDist_ne_top_of_lipschitz hρ hf hL hLip hμ hR hc hθ
  have hfin2 : worstCasePushforwardEDist ρ X f μ μ θ ≠ ⊤ :=
    worstCasePushforwardEDist_self_ne_top_of_lipschitz hf hL hLip hμ θ
  have htri := abs_worstCasePushforwardDist_sub_le hρ θ hfin1 hfin2
  have hlocal : HasLocalNormLinearization ρ R f c (fun _ ↦ L ^ ρ) (fun _ ↦ 0) := by
    refine ⟨fun _ ↦ Real.rpow_nonneg hL ρ, fun _ ↦ le_rfl, fun k x hx ↦ ?_⟩
    rw [add_zero, ← Real.mul_rpow hL (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hLip x (hR.1.1 k hx) (c k) (hc k)) hρ_pos.le
  have hzero := zeroAmbiguity_pushforward_bound hρ hf hμ hR c hlocal
  simp only [mul_zero, Finset.sum_const_zero, add_zero, ← Finset.mul_sum] at hzero
  have hsum_nonneg : 0 ≤ ∑ k : Fin N, ∫ x in R k, ‖x - c k‖ ^ ρ ∂μ :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) ρ
  rw [Real.mul_rpow (Real.rpow_nonneg hL ρ) hsum_nonneg, ← Real.rpow_mul hL,
    mul_one_div_cancel hρ_pos.ne', Real.rpow_one, ← quantizationError_def] at hzero
  exact ⟨htri, htri.trans hzero⟩

end ConvergenceStability

/-! ### 2. Uniform Hypercube Quantization and Convergence Rate (Theorem 6.2, A.5 & Remark 4) -/

section HypercubeConvergence

private lemma piLp_norm_rpow_eq_sum {q : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (z : PiLp (ENNReal.ofReal ρ) (fun _ : Fin q ↦ ℝ)) :
    ‖z‖ ^ ρ = ∑ i : Fin q, |z i| ^ ρ := by
  have hp_pos : 0 < (ENNReal.ofReal ρ).toReal := by
    simpa [ENNReal.toReal_ofReal hρ.le] using hρ
  rw [PiLp.norm_eq_sum hp_pos, ENNReal.toReal_ofReal hρ.le,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) ρ),
    one_div_mul_cancel hρ.ne', Real.rpow_one]
  simp [Real.norm_eq_abs]

/-- Canonical equivalence `(Fin d → Fin M) ≃ Fin (M ^ d)` indexing uniform grid cells. -/
def finPiEquiv (d M : ℕ) : (Fin d → Fin M) ≃ Fin (M ^ d) :=
  Fintype.equivFinOfCardEq
    (Fintype.card_fun.trans (congrArg₂ (· ^ ·) (Fintype.card_fin M) (Fintype.card_fin d)))

/-- Definitional equation for `finPiEquiv`. -/
theorem finPiEquiv_def (d M : ℕ) :
    finPiEquiv d M = Fintype.equivFinOfCardEq
      (Fintype.card_fun.trans (congrArg₂ (· ^ ·) (Fintype.card_fin M) (Fintype.card_fin d))) :=
  rfl

/-- The `j`-th uniform subinterval of `[a, a + s]` when partitioned into `M` cells, half-open on
the right for `j + 1 < M` and closed at `a + s` for the final cell. -/
def intervalUniformCell (a s : ℝ) (M : ℕ) (j : Fin M) : Set ℝ :=
  if (j : ℕ) + 1 < M then
    Set.Ico (a + (j : ℝ) * (s / M)) (a + ((j : ℝ) + 1) * (s / M))
  else
    Set.Icc (a + (j : ℝ) * (s / M)) (a + s)

/-- Definitional equation for `intervalUniformCell`. -/
theorem intervalUniformCell_def (a s : ℝ) (M : ℕ) (j : Fin M) :
    intervalUniformCell a s M j =
      if (j : ℕ) + 1 < M then
        Set.Ico (a + (j : ℝ) * (s / M)) (a + ((j : ℝ) + 1) * (s / M))
      else
        Set.Icc (a + (j : ℝ) * (s / M)) (a + s) :=
  rfl

private lemma measurableSet_intervalUniformCell (a s : ℝ) (M : ℕ) (j : Fin M) :
    MeasurableSet (intervalUniformCell a s M j) := by
  dsimp only [intervalUniformCell]
  split_ifs <;> [exact measurableSet_Ico; exact measurableSet_Icc]

private lemma intervalUniformCell_subset_Icc (a : ℝ) {s : ℝ} (hs : 0 ≤ s) {M : ℕ} (hM : 0 < M)
    (j : Fin M) :
    intervalUniformCell a s M j ⊆ Set.Icc a (a + s) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hstep : 0 ≤ s / M := div_nonneg hs hM_pos.le
  have hlo : a ≤ a + (j : ℝ) * (s / M) :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hstep)
  have hj_le : ((j : ℝ) + 1) * (s / M) ≤ s :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt) hstep).trans_eq
      (mul_div_cancel₀ s hM_pos.ne')
  have hhi : a + ((j : ℝ) + 1) * (s / M) ≤ a + s := add_le_add_right hj_le a
  dsimp only [intervalUniformCell]; split_ifs
  · exact Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc hlo hhi)
  · exact Set.Icc_subset_Icc hlo le_rfl

private lemma pairwise_disjoint_intervalUniformCell (a : ℝ) {s : ℝ} (hs : 0 ≤ s) {M : ℕ}
    (hM : 0 < M) :
    Pairwise (Disjoint on intervalUniformCell a s M) := by
  have hstep : 0 ≤ s / M := div_nonneg hs (Nat.cast_pos.2 hM).le
  suffices hlt_disj : ∀ j₁ j₂ : Fin M, (j₁ : ℕ) < (j₂ : ℕ) →
      Disjoint (intervalUniformCell a s M j₁) (intervalUniformCell a s M j₂) by
    intro j₁ j₂ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hlt_disj j₁ j₂ hlt
    · exact (hlt_disj j₂ j₁ hlt).symm
  intro j₁ j₂ hlt
  have hj₁_lt : (j₁ : ℕ) + 1 < M := lt_of_le_of_lt hlt j₂.isLt
  have hle_step : ((j₁ : ℝ) + 1) * (s / M) ≤ (j₂ : ℝ) * (s / M) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hstep
  refine Set.disjoint_left.2 fun t ht₁ ht₂ ↦ ?_
  dsimp only [intervalUniformCell] at ht₁ ht₂; split_ifs at ht₁
  have ht₂_ge : a + (j₂ : ℝ) * (s / M) ≤ t := by split_ifs at ht₂ <;> exact ht₂.1
  linarith [ht₁.2]

private lemma iUnion_intervalUniformCell (a : ℝ) {s : ℝ} (hs : 0 ≤ s) {M : ℕ} (hM : 0 < M) :
    (⋃ j : Fin M, intervalUniformCell a s M j) = Set.Icc a (a + s) := by
  refine le_antisymm (Set.iUnion_subset fun j ↦ intervalUniformCell_subset_Icc a hs hM j) ?_
  intro t ⟨hat, htas⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  by_cases htop : t = a + s
  · let j : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
    refine Set.mem_iUnion.2 ⟨j, ?_⟩
    have hj_not : ¬ ((j : ℕ) + 1 < M) := by simp [j]; omega
    dsimp only [intervalUniformCell]; split_ifs
    have hj_le : (j : ℝ) ≤ M := by exact_mod_cast (j.isLt.le : (j : ℕ) ≤ M)
    have hlo : a + (j : ℝ) * (s / M) ≤ a + s :=
      (add_le_add_right (mul_le_mul_of_nonneg_right hj_le
        (div_nonneg hs hM_pos.le)) a).trans_eq (by rw [mul_div_cancel₀ s hM_pos.ne'])
    exact ⟨htop ▸ hlo, htop ▸ le_rfl⟩
  · have hlt : t < a + s := lt_of_le_of_ne htas htop
    have hs_pos : 0 < s := by linarith
    have hstep : 0 < s / M := div_pos hs_pos hM_pos
    let k : ℕ := Nat.floor ((t - a) / (s / M))
    have hk_le : (k : ℝ) ≤ (t - a) / (s / M) := Nat.floor_le (div_nonneg (by linarith) hstep.le)
    have hk_lt_add : (t - a) / (s / M) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_lt_M : k < M := Nat.cast_lt.1 (hk_le.trans_lt
      ((div_lt_div_of_pos_right (by linarith : t - a < s) hstep).trans_eq
        (div_div_cancel₀ hs_pos.ne')))
    let j : Fin M := ⟨k, hk_lt_M⟩
    refine Set.mem_iUnion.2 ⟨j, ?_⟩
    have hlo : a + (j : ℝ) * (s / M) ≤ t := by
      have hmul := (le_div_iff₀ hstep).1 hk_le; dsimp only [j]; linarith
    have hhi : t < a + ((j : ℝ) + 1) * (s / M) := by
      have hmul := (div_lt_iff₀ hstep).1 hk_lt_add; dsimp only [j]; linarith
    dsimp only [intervalUniformCell]; split_ifs <;> [exact ⟨hlo, hhi⟩; exact ⟨hlo, htas⟩]

private lemma abs_sub_midpoint_le_of_mem_intervalUniformCell (a s : ℝ)
    {M : ℕ} (hM : 0 < M) (j : Fin M) {t : ℝ} (ht : t ∈ intervalUniformCell a s M j) :
    |t - (a + (j : ℝ) * (s / M) + s / (2 * M))| ≤ s / (2 * M) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hlo : a + (j : ℝ) * (s / M) ≤ t := by
    dsimp only [intervalUniformCell] at ht; split_ifs at ht <;> exact ht.1
  have hhi : t ≤ a + ((j : ℝ) + 1) * (s / M) := by
    dsimp only [intervalUniformCell] at ht; split_ifs at ht with hj
    · exact ht.2.le
    · have hj_real : (j : ℝ) + 1 = M := by
        exact_mod_cast Nat.le_antisymm j.isLt (Nat.not_lt.1 hj)
      rw [hj_real, mul_div_cancel₀ s hM_pos.ne']; exact ht.2
  have h2 : s / (2 * M) + s / (2 * M) = s / M := by ring
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- Axis-aligned closed hypercube $\prod_{m=1}^d [a_m, a_m + s]$ in
`PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ)`. -/
def closedHypercube (ρ : ℝ) {d : ℕ} (a : Fin d → ℝ) (s : ℝ) :
    Set (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ)) :=
  {x | ∀ m : Fin d, x m ∈ Set.Icc (a m) (a m + s)}

/-- Definitional equation for `closedHypercube`. -/
theorem closedHypercube_def (ρ : ℝ) {d : ℕ} (a : Fin d → ℝ) (s : ℝ) :
    closedHypercube ρ a s = {x | ∀ m : Fin d, x m ∈ Set.Icc (a m) (a m + s)} :=
  rfl

/-- Coordinatewise membership characterization for `closedHypercube`. -/
@[simp]
theorem mem_closedHypercube_iff {ρ : ℝ} {d : ℕ} {a : Fin d → ℝ} {s : ℝ}
    {x : PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ)} :
    x ∈ closedHypercube ρ a s ↔ ∀ m : Fin d, a m ≤ x m ∧ x m ≤ a m + s :=
  Iff.rfl

private lemma measurableSet_closedHypercube (ρ : ℝ) {d : ℕ} (a : Fin d → ℝ) (s : ℝ) :
    MeasurableSet (closedHypercube ρ a s) := by
  have heq : closedHypercube ρ a s =
      ⋂ m : Fin d, (fun x : PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ) ↦ x m) ⁻¹'
        Set.Icc (a m) (a m + s) := by ext x; simp
  rw [heq]
  exact MeasurableSet.iInter fun m ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply _ _ m).measurable

/-- Uniform hypercubic partition of `closedHypercube ρ a s` into `M ^ d` cells along `d` axes. -/
def hypercubeUniformPart (ρ : ℝ) {d : ℕ} (a : Fin d → ℝ) (s : ℝ) (M : ℕ) :
    Fin (M ^ d) → Set (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ)) :=
  fun k ↦ {x | ∀ m : Fin d, x m ∈ intervalUniformCell (a m) s M ((finPiEquiv d M).symm k m)}

/-- Definitional equation for `hypercubeUniformPart`. -/
theorem hypercubeUniformPart_def (ρ : ℝ) {d : ℕ} (a : Fin d → ℝ) (s : ℝ) (M : ℕ) :
    hypercubeUniformPart ρ a s M = fun k ↦
      {x | ∀ m : Fin d, x m ∈ intervalUniformCell (a m) s M ((finPiEquiv d M).symm k m)} :=
  rfl

/-- Coordinatewise membership characterization for `hypercubeUniformPart`. -/
@[simp]
theorem mem_hypercubeUniformPart_iff {ρ : ℝ} {d : ℕ} {a : Fin d → ℝ} {s : ℝ} {M : ℕ}
    {k : Fin (M ^ d)} {x : PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ)} :
    x ∈ hypercubeUniformPart ρ a s M k ↔
      ∀ m : Fin d, x m ∈ intervalUniformCell (a m) s M ((finPiEquiv d M).symm k m) :=
  Iff.rfl

/-- Midpoint centers of the `M ^ d` cells of `hypercubeUniformPart ρ a s M`. -/
def hypercubeUniformCenter (ρ : ℝ) {d : ℕ} (a : Fin d → ℝ) (s : ℝ) (M : ℕ) :
    Fin (M ^ d) → PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ) :=
  fun k ↦ WithLp.toLp (ENNReal.ofReal ρ) fun m : Fin d ↦
    a m + ((finPiEquiv d M).symm k m : ℝ) * (s / M) + s / (2 * M)

/-- Definitional equation for `hypercubeUniformCenter`. -/
theorem hypercubeUniformCenter_def (ρ : ℝ) {d : ℕ} (a : Fin d → ℝ) (s : ℝ) (M : ℕ) :
    hypercubeUniformCenter ρ a s M = fun k ↦ WithLp.toLp (ENNReal.ofReal ρ) fun m : Fin d ↦
      a m + ((finPiEquiv d M).symm k m : ℝ) * (s / M) + s / (2 * M) :=
  rfl

/-- Coordinate evaluation of `hypercubeUniformCenter`. -/
@[simp]
theorem hypercubeUniformCenter_apply (ρ : ℝ) {d : ℕ} (a : Fin d → ℝ) (s : ℝ) (M : ℕ)
    (k : Fin (M ^ d)) (m : Fin d) :
    hypercubeUniformCenter ρ a s M k m =
      a m + ((finPiEquiv d M).symm k m : ℝ) * (s / M) + s / (2 * M) :=
  rfl

/-- Tail-augmented partition of `X` into `M ^ d` uniform sub-hypercubes of `closedHypercube ρ a s`
plus the `(M ^ d)`-th tail cell `X \ closedHypercube ρ a s`. -/
def hypercubeAugmentedPart (ρ : ℝ) {d : ℕ}
    (X : Set (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ))) (a : Fin d → ℝ) (s : ℝ) (M : ℕ) :
    Fin (M ^ d + 1) → Set (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ)) :=
  fun k ↦ if hk : (k : ℕ) < M ^ d then hypercubeUniformPart ρ a s M ⟨k, hk⟩
    else X \ closedHypercube ρ a s

/-- Definitional equation for `hypercubeAugmentedPart`. -/
theorem hypercubeAugmentedPart_def (ρ : ℝ) {d : ℕ}
    (X : Set (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ))) (a : Fin d → ℝ) (s : ℝ) (M : ℕ) :
    hypercubeAugmentedPart ρ X a s M = fun k : Fin (M ^ d + 1) ↦
      if hk : (k : ℕ) < M ^ d then hypercubeUniformPart ρ a s M ⟨k, hk⟩
      else X \ closedHypercube ρ a s :=
  rfl

/-- Centers for `hypercubeAugmentedPart`: the hypercube cell midpoints for indices `< M ^ d` and
`cBar` for the `(M ^ d)`-th tail region. -/
def hypercubeAugmentedCenter (ρ : ℝ) {d : ℕ} (a : Fin d → ℝ) (s : ℝ) (M : ℕ)
    (cBar : PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ)) :
    Fin (M ^ d + 1) → PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ) :=
  fun k ↦ if hk : (k : ℕ) < M ^ d then hypercubeUniformCenter ρ a s M ⟨k, hk⟩ else cBar

/-- Definitional equation for `hypercubeAugmentedCenter`. -/
theorem hypercubeAugmentedCenter_def (ρ : ℝ) {d : ℕ} (a : Fin d → ℝ) (s : ℝ) (M : ℕ)
    (cBar : PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ)) :
    hypercubeAugmentedCenter ρ a s M cBar = fun k : Fin (M ^ d + 1) ↦
      if hk : (k : ℕ) < M ^ d then hypercubeUniformCenter ρ a s M ⟨k, hk⟩ else cBar :=
  rfl

private lemma hypercubeUniformPart_isMeasurablePartitionOf (ρ : ℝ) {d : ℕ}
    (a : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s) {M : ℕ} (hM : 0 < M) :
    IsMeasurablePartitionOf (closedHypercube ρ a s) (hypercubeUniformPart ρ a s M) := by
  refine ⟨⟨fun k x hx m ↦ intervalUniformCell_subset_Icc (a m) hs hM _ (hx m), ?_, ?_⟩,
    fun k ↦ ?_⟩
  · refine le_antisymm
      (Set.iUnion_subset fun k x hx m ↦ intervalUniformCell_subset_Icc (a m) hs hM _ (hx m)) ?_
    intro x hx
    have hex : ∀ m : Fin d, ∃ j : Fin M, x m ∈ intervalUniformCell (a m) s M j := fun m ↦ by
      have hm : x m ∈ Set.Icc (a m) (a m + s) := hx m
      rw [← iUnion_intervalUniformCell (a m) hs hM] at hm
      exact Set.mem_iUnion.1 hm
    choose idx hidx using hex
    refine Set.mem_iUnion.2 ⟨finPiEquiv d M idx, ?_⟩
    simp [hidx]
  · intro k₁ k₂ hne
    have hidx_ne : (finPiEquiv d M).symm k₁ ≠ (finPiEquiv d M).symm k₂ :=
      fun h ↦ hne ((finPiEquiv d M).symm.injective h)
    obtain ⟨m, hm⟩ : ∃ m : Fin d, (finPiEquiv d M).symm k₁ m ≠ (finPiEquiv d M).symm k₂ m := by
      by_contra hall; push Not at hall; exact hidx_ne (funext hall)
    exact Set.disjoint_left.2 fun x hx₁ hx₂ ↦
      Set.disjoint_left.1 (pairwise_disjoint_intervalUniformCell (a m) hs hM hm) (hx₁ m) (hx₂ m)
  · have heq : hypercubeUniformPart ρ a s M k =
        ⋂ m : Fin d, (fun x : PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ) ↦ x m) ⁻¹'
          intervalUniformCell (a m) s M ((finPiEquiv d M).symm k m) := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun m ↦
      (measurableSet_intervalUniformCell _ _ _ _).preimage
        (PiLp.continuous_apply _ _ m).measurable

private lemma hypercubeUniformCenter_mem_closedHypercube (ρ : ℝ) {d : ℕ} (a : Fin d → ℝ)
    {s : ℝ} (hs : 0 ≤ s) {M : ℕ} (hM : 0 < M) (k : Fin (M ^ d)) :
    hypercubeUniformCenter ρ a s M k ∈ closedHypercube ρ a s := by
  rw [mem_closedHypercube_iff]
  intro m
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  let j : Fin M := (finPiEquiv d M).symm k m
  have hstep : 0 ≤ s / M := div_nonneg hs hM_pos.le
  have hlo : a m ≤ a m + (j : ℝ) * (s / M) + s / (2 * M) := by
    have h1 : 0 ≤ (j : ℝ) * (s / M) := mul_nonneg (Nat.cast_nonneg _) hstep
    have h2 : 0 ≤ s / (2 * M) := div_nonneg hs (by positivity)
    linarith
  have hhalf : s / (2 * M) ≤ s / M := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) hM_pos).2 (by linarith)) hs
  have hmul : (j : ℝ) * (s / M) + s / (2 * M) ≤ s :=
    (add_le_add_right hhalf _).trans ((by ring : (j : ℝ) * (s / M) + s / M =
      ((j : ℝ) + 1) * (s / M)).trans_le ((mul_le_mul_of_nonneg_right
        (by exact_mod_cast j.isLt) hstep).trans_eq (mul_div_cancel₀ s hM_pos.ne')))
  simpa only [hypercubeUniformCenter_apply] using ⟨hlo, by linarith⟩

/-- When `closedHypercube ρ a s ⊆ X`, `cBar ∈ X`, `MeasurableSet X`, `0 ≤ s`, and `0 < M`, the
tail-augmented hypercube family `hypercubeAugmentedPart` is a measurable partition of `X` and all
centers in `hypercubeAugmentedCenter` belong to `X`. -/
theorem hypercubeAugmentedPart_isMeasurablePartitionOf (ρ : ℝ) {d : ℕ}
    {X : Set (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ))} (hX : MeasurableSet X)
    (a : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s) {M : ℕ} (hM : 0 < M)
    (hXBar : closedHypercube ρ a s ⊆ X)
    {cBar : PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ)} (hcBar : cBar ∈ X) :
    IsMeasurablePartitionOf X (hypercubeAugmentedPart ρ X a s M) ∧
    ∀ i, hypercubeAugmentedCenter ρ a s M cBar i ∈ X := by
  have hUnif := hypercubeUniformPart_isMeasurablePartitionOf ρ a hs hM
  refine ⟨⟨⟨fun i ↦ ?_, ?_, ?_⟩, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · dsimp only [hypercubeAugmentedPart]; split_ifs with hi
    · exact (hUnif.1.1 ⟨i, hi⟩).trans hXBar
    · exact Set.sdiff_subset
  · refine le_antisymm (Set.iUnion_subset fun i ↦ ?_) ?_
    · dsimp only [hypercubeAugmentedPart]; split_ifs with hi
      · exact (hUnif.1.1 ⟨i, hi⟩).trans hXBar
      · exact Set.sdiff_subset
    · intro x hx
      by_cases hxBar : x ∈ closedHypercube ρ a s
      · rw [← hUnif.1.2.1] at hxBar
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hxBar
        exact Set.mem_iUnion.2 ⟨j.castSucc, by simpa [hypercubeAugmentedPart, j.isLt] using hj⟩
      · exact Set.mem_iUnion.2 ⟨Fin.last (M ^ d), by
          simp only [hypercubeAugmentedPart, Fin.val_last, lt_irrefl, ↓reduceDIte,
            Set.mem_sdiff]
          exact ⟨hx, hxBar⟩⟩
  · intro i₁ i₂ hne
    dsimp only [onFun]
    by_cases hi₁ : (i₁ : ℕ) < M ^ d <;> by_cases hi₂ : (i₂ : ℕ) < M ^ d
    · simp only [hypercubeAugmentedPart, hi₁, hi₂, ↓reduceDIte]
      exact hUnif.1.2.2 (fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h)))
    · simp only [hypercubeAugmentedPart, hi₁, hi₂, ↓reduceDIte]
      exact Set.disjoint_left.2 fun x hx₁ hx₂ ↦ hx₂.2 (hUnif.1.1 ⟨i₁, hi₁⟩ hx₁)
    · simp only [hypercubeAugmentedPart, hi₁, hi₂, ↓reduceDIte]
      exact Set.disjoint_left.2 fun x hx₁ hx₂ ↦ hx₁.2 (hUnif.1.1 ⟨i₂, hi₂⟩ hx₂)
    · exfalso; omega
  · dsimp only [hypercubeAugmentedPart]; split_ifs with hi
    · exact hUnif.2 ⟨i, hi⟩
    · exact hX.diff (measurableSet_closedHypercube ρ a s)
  · dsimp only [hypercubeAugmentedCenter]; split_ifs with hi
    · exact hXBar (hypercubeUniformCenter_mem_closedHypercube ρ a hs hM ⟨i, hi⟩)
    · exact hcBar

private lemma quantError_rpow_le_of_hypercube (ρ : ℝ) (hρ : 1 ≤ ρ) {d : ℕ}
    [Fact (1 ≤ ENNReal.ofReal ρ)]
    {X : Set (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ))}
    {μ : Measure (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ))}
    (hμ : IsFiniteMomentProb ρ X μ) (a : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s) {M : ℕ} (hM : 0 < M)
    (cBar : PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ)) :
    let RStar := hypercubeAugmentedPart ρ X a s M
    let cStar := hypercubeAugmentedCenter ρ a s M cBar
    quantizationError ρ μ RStar cStar ^ ρ ≤
      (d : ℝ) * (s / (2 * M)) ^ ρ + ∫ x in X \ closedHypercube ρ a s, ‖x - cBar‖ ^ ρ ∂μ := by
  intro RStar cStar
  let _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hUnif := hypercubeUniformPart_isMeasurablePartitionOf ρ a hs hM
  rw [quantizationError_rpow_eq_sum hρ_pos μ RStar cStar, Fin.sum_univ_castSucc]
  have hlast : RStar (Fin.last (M ^ d)) = X \ closedHypercube ρ a s ∧
      cStar (Fin.last (M ^ d)) = cBar := by
    simp [RStar, cStar, hypercubeAugmentedPart, hypercubeAugmentedCenter]
  rw [hlast.1, hlast.2]
  refine add_le_add ?_ le_rfl
  have hcell_pt : ∀ j : Fin (M ^ d), ∀ x ∈ hypercubeUniformPart ρ a s M j,
      ‖x - hypercubeUniformCenter ρ a s M j‖ ^ ρ ≤ (d : ℝ) * (s / (2 * M)) ^ ρ := by
    intro j x hx
    rw [mem_hypercubeUniformPart_iff] at hx
    have hdiff : x - hypercubeUniformCenter ρ a s M j =
        WithLp.toLp (ENNReal.ofReal ρ) fun m : Fin d ↦
          x m - (a m + ((finPiEquiv d M).symm j m : ℝ) * (s / M) + s / (2 * M)) := by
      ext m; simp
    rw [hdiff, piLp_norm_rpow_eq_sum hρ_pos]
    exact (Finset.sum_le_sum fun m _ ↦ Real.rpow_le_rpow (abs_nonneg _)
      (abs_sub_midpoint_le_of_mem_intervalUniformCell (a m) s hM _ (hx m)) hρ_pos.le).trans_eq
      (by simp)
  have hcell_int : ∀ j : Fin (M ^ d),
      ∫ x in RStar j.castSucc, ‖x - cStar j.castSucc‖ ^ ρ ∂μ ≤
        (d : ℝ) * (s / (2 * M)) ^ ρ * (μ (hypercubeUniformPart ρ a s M j)).toReal := by
    intro j
    have hj_eq : RStar j.castSucc = hypercubeUniformPart ρ a s M j ∧
        cStar j.castSucc = hypercubeUniformCenter ρ a s M j := by
      simp [RStar, cStar, hypercubeAugmentedPart, hypercubeAugmentedCenter, j.isLt]
    rw [hj_eq.1, hj_eq.2]
    have hmono := setIntegral_mono_on
      (integrable_norm_sub_rpow hρ hμ.hasFiniteMoment _).integrableOn
      (integrableOn_const (hs := measure_ne_top μ _)) (hUnif.2 j) (hcell_pt j)
    rwa [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm] at hmono
  have hsum_meas : (∑ j : Fin (M ^ d), (μ (hypercubeUniformPart ρ a s M j)).toReal) ≤ 1 := by
    have hunion : (∑ j : Fin (M ^ d), μ (hypercubeUniformPart ρ a s M j)) =
        μ (⋃ j : Fin (M ^ d), hypercubeUniformPart ρ a s M j) := by
      rw [measure_iUnion hUnif.1.2.2 hUnif.2, tsum_fintype]
    have hle_enn : (∑ j : Fin (M ^ d), μ (hypercubeUniformPart ρ a s M j)) ≤ 1 :=
      hunion.trans_le ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    rw [← ENNReal.toReal_sum (fun j _ ↦ measure_ne_top μ _)]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle_enn).trans_eq ENNReal.toReal_one
  have hconst_nonneg : 0 ≤ (d : ℝ) * (s / (2 * M)) ^ ρ :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (div_nonneg hs (by positivity)) ρ)
  calc ∑ j : Fin (M ^ d), ∫ x in RStar j.castSucc, ‖x - cStar j.castSucc‖ ^ ρ ∂μ
      ≤ ∑ j : Fin (M ^ d),
          (d : ℝ) * (s / (2 * M)) ^ ρ * (μ (hypercubeUniformPart ρ a s M j)).toReal :=
        Finset.sum_le_sum fun j _ ↦ hcell_int j
    _ = (d : ℝ) * (s / (2 * M)) ^ ρ *
          ∑ j : Fin (M ^ d), (μ (hypercubeUniformPart ρ a s M j)).toReal :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (d : ℝ) * (s / (2 * M)) ^ ρ * 1 := mul_le_mul_of_nonneg_left hsum_meas hconst_nonneg
    _ = (d : ℝ) * (s / (2 * M)) ^ ρ := mul_one _

private lemma lipschitz_mul_quantError_le_of_radius {d : ℕ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    [Fact (1 ≤ ENNReal.ofReal ρ)]
    {X : Set (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ))}
    {μ : Measure (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ))}
    (hμ : IsFiniteMomentProb ρ X μ) {L ε r : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) (hr : 0 ≤ r)
    (a : Fin d → ℝ) {M : ℕ} (hM : 0 < M)
    (cBar : PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ))
    (hTail : ∫ x in X \ closedHypercube ρ a (2 * r), ‖x - cBar‖ ^ ρ ∂μ ≤ ε ^ ρ / (2 * L ^ ρ))
    (hN : ((M ^ d : ℕ) : ℝ) ≥ (2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) * r / ε) ^ d) :
    let RStar := hypercubeAugmentedPart ρ X a (2 * r) M
    let cStar := hypercubeAugmentedCenter ρ a (2 * r) M cBar
    L * quantizationError ρ μ RStar cStar ≤ ε := by
  intro RStar cStar
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hs_eq : (2 * r) / (2 * M) = r / M := by ring
  have hGrid : L ^ ρ * ((d : ℝ) * (r / M) ^ ρ) ≤ ε ^ ρ / 2 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [CharP.cast_eq_zero, zero_mul, mul_zero]; positivity
    · have hAM : 2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) * r / ε ≤ M :=
        le_of_pow_le_pow_left₀ hd.ne' hM_pos.le (by simpa [Nat.cast_pow] using hN)
      have h1 : 2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) * r ≤ ε * M := by
        simpa [mul_comm (M : ℝ) ε] using (div_le_iff₀ hε).1 hAM
      have hstep_le : 2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) * (r / M) ≤ ε :=
        (by ring : 2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) * (r / M) =
          (2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) * r) / M).trans_le ((div_le_iff₀ hM_pos).2 h1)
      have hrpow_le : (2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) * (r / M)) ^ ρ ≤ ε ^ ρ :=
        Real.rpow_le_rpow (by positivity) hstep_le hρ_pos.le
      have hrpow_eq : (2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) * (r / M)) ^ ρ =
          2 * (L ^ ρ * ((d : ℝ) * (r / M) ^ ρ)) := by
        rw [Real.mul_rpow (by positivity) (div_nonneg hr hM_pos.le),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
          Real.mul_rpow (by positivity) hL,
          ← Real.rpow_mul zero_le_two, one_div_mul_cancel hρ_pos.ne', Real.rpow_one,
          ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hρ_pos.ne', Real.rpow_one]
        ring
      rw [hrpow_eq] at hrpow_le; linarith
  have hTail_le : L ^ ρ * ∫ x in X \ closedHypercube ρ a (2 * r), ‖x - cBar‖ ^ ρ ∂μ ≤
      ε ^ ρ / 2 := by
    by_cases hL0 : L = 0
    · rw [hL0, Real.zero_rpow hρ_pos.ne', zero_mul]; positivity
    · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
      exact (mul_le_mul_of_nonneg_left hTail (Real.rpow_nonneg hL ρ)).trans_eq (by field_simp)
  have hq_rpow := quantError_rpow_le_of_hypercube ρ hρ hμ a (by linarith : 0 ≤ 2 * r) hM cBar
  dsimp only at hq_rpow; rw [hs_eq] at hq_rpow
  have hprod_rpow : (L * quantizationError ρ μ RStar cStar) ^ ρ ≤ ε ^ ρ := by
    rw [Real.mul_rpow hL (quantizationError_nonneg _ _ _ _)]
    calc L ^ ρ * quantizationError ρ μ RStar cStar ^ ρ
        ≤ L ^ ρ * ((d : ℝ) * (r / M) ^ ρ +
            ∫ x in X \ closedHypercube ρ a (2 * r), ‖x - cBar‖ ^ ρ ∂μ) :=
          mul_le_mul_of_nonneg_left hq_rpow (Real.rpow_nonneg hL ρ)
      _ = L ^ ρ * ((d : ℝ) * (r / M) ^ ρ) +
          L ^ ρ * ∫ x in X \ closedHypercube ρ a (2 * r), ‖x - cBar‖ ^ ρ ∂μ := by ring
      _ ≤ ε ^ ρ / 2 + ε ^ ρ / 2 := add_le_add hGrid hTail_le
      _ = ε ^ ρ := by ring
  have hprod_nonneg : 0 ≤ L * quantizationError ρ μ RStar cStar :=
    mul_nonneg hL (quantizationError_nonneg _ _ _ _)
  calc L * quantizationError ρ μ RStar cStar
      = ((L * quantizationError ρ μ RStar cStar) ^ ρ) ^ (1 / ρ) := by
        rw [← Real.rpow_mul hprod_nonneg, mul_one_div_cancel hρ_pos.ne', Real.rpow_one]
    _ ≤ (ε ^ ρ) ^ (1 / ρ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hprod_nonneg ρ) hprod_rpow (by positivity)
    _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hρ_pos.ne', Real.rpow_one]

/-- For a hypercube `closedHypercube ρ a (2 * r) ⊆ X` of half-side-length `r ≥ 0` (side length
`2 * r`) partitioned into `N = M ^ d` uniform sub-hypercubes and augmented with the complement
`X \ closedHypercube ρ a (2 * r)` around `cBar ∈ X`, if `0 < L`, the tail integral is at most
`ε ^ ρ / (2 * L ^ ρ)`, and `(N : ℝ) ≥ (2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) * r / ε) ^ d`, then the
worst-case pushforward Wasserstein approximation error is at most `ε` and `(RStar, cStar)` with
bound `L * θ + ε` satisfies `SolvesMainProblem`. -/
theorem hypercubeConvergenceRate_of_radius {d : ℕ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    [Fact (1 ≤ ENNReal.ofReal ρ)] {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] [StandardBorelSpace F] [SecondCountableTopology F]
    {X : Set (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ))} (hX : MeasurableSet X)
    {f : PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ) → F} (hf : Measurable f)
    {L : ℝ} (hL : 0 < L) (hLip : ∀ x ∈ X, ∀ y ∈ X, ‖f x - f y‖ ≤ L * ‖x - y‖)
    {μ : Measure (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ))}
    (hμ : IsFiniteMomentProb ρ X μ) {θ ε : ℝ} (hθ : 0 ≤ θ) (hε : 0 < ε)
    (a : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) {M : ℕ} (hM : 0 < M)
    (hXBar : closedHypercube ρ a (2 * r) ⊆ X)
    {cBar : PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ)} (hcBar : cBar ∈ X)
    (hTail : ∫ x in X \ closedHypercube ρ a (2 * r), ‖x - cBar‖ ^ ρ ∂μ ≤ ε ^ ρ / (2 * L ^ ρ))
    (hN : ((M ^ d : ℕ) : ℝ) ≥ (2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) * r / ε) ^ d) :
    let RStar := hypercubeAugmentedPart ρ X a (2 * r) M
    let cStar := hypercubeAugmentedCenter ρ a (2 * r) M cBar
    |worstCasePushforwardDist ρ X f μ (quantizedDist μ RStar cStar) θ -
      worstCasePushforwardDist ρ X f μ μ θ| ≤ ε ∧
    SolvesMainProblem ρ X f μ θ ε (L * θ + ε) RStar cStar := by
  intro RStar cStar
  obtain ⟨hRStar, hcStar⟩ :=
    hypercubeAugmentedPart_isMeasurablePartitionOf ρ hX a (by linarith) hM hXBar hcBar
  have hconv : |worstCasePushforwardDist ρ X f μ (quantizedDist μ RStar cStar) θ -
      worstCasePushforwardDist ρ X f μ μ θ| ≤ ε :=
    (abs_worstCasePushforwardDist_sub_le_of_lipschitz hρ hf hL.le hLip hμ hRStar hcStar hθ).2.trans
      (lipschitz_mul_quantError_le_of_radius hρ hμ hL.le hε hr a hM cBar hTail hN)
  have hbound : worstCasePushforwardDist ρ X f μ (quantizedDist μ RStar cStar) θ ≤ L * θ + ε := by
    have h1 := ambiguityBall_pushforward_bound_of_lipschitz hρ hf hL.le hLip hμ hRStar hcStar hθ
    have h2 := lipschitz_mul_quantError_le_of_radius hρ hμ hL.le hε hr a hM cBar hTail hN
    linarith
  have hfin_q : worstCasePushforwardEDist ρ X f μ (quantizedDist μ RStar cStar) θ ≠ ⊤ :=
    worstCasePushforwardEDist_quantizedDist_ne_top_of_lipschitz hρ hf hL.le hLip hμ hRStar hcStar
      hθ
  have hfin_s : worstCasePushforwardEDist ρ X f μ μ θ ≠ ⊤ :=
    worstCasePushforwardEDist_self_ne_top_of_lipschitz hf hL.le hLip hμ θ
  exact ⟨hconv, hρ, hμ, hθ, hε, hRStar, hcStar, by positivity, hfin_q, hfin_s, hconv, hbound⟩

/-- For a hypercube `closedHypercube ρ a s ⊆ X` of side length `s ≥ 0` partitioned into
`N = M ^ d` uniform sub-hypercubes and augmented with `X \ closedHypercube ρ a s` around
`cBar ∈ X`, if `0 < L`, the tail integral is at most `ε ^ ρ / (2 * L ^ ρ)`, and
`(N : ℝ) ≥ (2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) * s / ε) ^ d`, then the worst-case pushforward
Wasserstein approximation error is at most `ε` and `(RStar, cStar)` with bound `L * θ + ε`
satisfies `SolvesMainProblem`. -/
theorem hypercubeConvergenceRate {d : ℕ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    [Fact (1 ≤ ENNReal.ofReal ρ)] {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] [StandardBorelSpace F] [SecondCountableTopology F]
    {X : Set (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ))} (hX : MeasurableSet X)
    {f : PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ) → F} (hf : Measurable f)
    {L : ℝ} (hL : 0 < L) (hLip : ∀ x ∈ X, ∀ y ∈ X, ‖f x - f y‖ ≤ L * ‖x - y‖)
    {μ : Measure (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ))}
    (hμ : IsFiniteMomentProb ρ X μ) {θ ε : ℝ} (hθ : 0 ≤ θ) (hε : 0 < ε)
    (a : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s) {M : ℕ} (hM : 0 < M)
    (hXBar : closedHypercube ρ a s ⊆ X)
    {cBar : PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ)} (hcBar : cBar ∈ X)
    (hTail : ∫ x in X \ closedHypercube ρ a s, ‖x - cBar‖ ^ ρ ∂μ ≤ ε ^ ρ / (2 * L ^ ρ))
    (hN : ((M ^ d : ℕ) : ℝ) ≥ (2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) * s / ε) ^ d) :
    let RStar := hypercubeAugmentedPart ρ X a s M
    let cStar := hypercubeAugmentedCenter ρ a s M cBar
    |worstCasePushforwardDist ρ X f μ (quantizedDist μ RStar cStar) θ -
      worstCasePushforwardDist ρ X f μ μ θ| ≤ ε ∧
    SolvesMainProblem ρ X f μ θ ε (L * θ + ε) RStar cStar := by
  have hs_eq : 2 * (s / 2) = s := by ring
  have hN_half : ((M ^ d : ℕ) : ℝ) ≥
      (2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) * (s / 2) / ε) ^ d := by
    have hbase : 2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) * (s / 2) / ε ≤
        2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) * s / ε := by
      have hnonneg : 0 ≤ 2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) / ε := by positivity
      calc 2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) * (s / 2) / ε
          = (2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) / ε) * (s / 2) := by ring
        _ ≤ (2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) / ε) * s :=
            mul_le_mul_of_nonneg_left (by linarith) hnonneg
        _ = 2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) * s / ε := by ring
    exact (pow_le_pow_left₀ (by positivity) hbase d).trans hN
  have hres := hypercubeConvergenceRate_of_radius hρ hX hf hL hLip hμ hθ hε a
    (by linarith : 0 ≤ s / 2) hM (by rwa [hs_eq]) hcBar (by rwa [hs_eq]) hN_half
  simpa only [hs_eq] using hres

/-- When `1 ≤ L`, the additive upper bound `L * θ + ε` in `hypercubeConvergenceRate` yields the
multiplicative upper bound `L * (θ + ε)` in `SolvesMainProblem`. -/
theorem hypercubeConvergenceRate_of_one_le {d : ℕ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    [Fact (1 ≤ ENNReal.ofReal ρ)] {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] [StandardBorelSpace F] [SecondCountableTopology F]
    {X : Set (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ))} (hX : MeasurableSet X)
    {f : PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ) → F} (hf : Measurable f)
    {L : ℝ} (hL : 1 ≤ L) (hLip : ∀ x ∈ X, ∀ y ∈ X, ‖f x - f y‖ ≤ L * ‖x - y‖)
    {μ : Measure (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ))}
    (hμ : IsFiniteMomentProb ρ X μ) {θ ε : ℝ} (hθ : 0 ≤ θ) (hε : 0 < ε)
    (a : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s) {M : ℕ} (hM : 0 < M)
    (hXBar : closedHypercube ρ a s ⊆ X)
    {cBar : PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ)} (hcBar : cBar ∈ X)
    (hTail : ∫ x in X \ closedHypercube ρ a s, ‖x - cBar‖ ^ ρ ∂μ ≤ ε ^ ρ / (2 * L ^ ρ))
    (hN : ((M ^ d : ℕ) : ℝ) ≥ (2 ^ (1 / ρ) * L * (d : ℝ) ^ (1 / ρ) * s / ε) ^ d) :
    let RStar := hypercubeAugmentedPart ρ X a s M
    let cStar := hypercubeAugmentedCenter ρ a s M cBar
    |worstCasePushforwardDist ρ X f μ (quantizedDist μ RStar cStar) θ -
      worstCasePushforwardDist ρ X f μ μ θ| ≤ ε ∧
    SolvesMainProblem ρ X f μ θ ε (L * (θ + ε)) RStar cStar := by
  intro RStar cStar
  obtain ⟨hconv, hρ', hμ', hθ', hε', hRStar, hcStar, _, hfin_q, hfin_s, _, hbound⟩ :=
    hypercubeConvergenceRate hρ hX hf (zero_lt_one.trans_le hL) hLip hμ hθ hε a hs hM hXBar hcBar
      hTail hN
  exact ⟨hconv, hρ', hμ', hθ', hε', hRStar, hcStar, by positivity, hfin_q, hfin_s, hconv,
    hbound.trans (by nlinarith)⟩

/-- For every dimension `d : ℕ`, exponent `1 ≤ ρ`, measurable globally `L`-Lipschitz map `f`
(`0 ≤ L`), probability measure `μ` on `PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ)` with finite
`ρ`-th moment, ambiguity radius `0 ≤ θ`, and accuracy threshold `0 < ε`, there exist `N > 0`, a
measurable partition `R` of `Set.univ`, locations `c`, and a bound `W ≥ 0` satisfying
`SolvesMainProblem`. -/
theorem exists_solvesMainProblem_univ {d : ℕ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    [Fact (1 ≤ ENNReal.ofReal ρ)] {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] [StandardBorelSpace F] [SecondCountableTopology F]
    {f : PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ) → F} (hf : Measurable f)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖)
    {μ : Measure (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ))}
    (hμ : IsFiniteMomentProb ρ Set.univ μ) {θ ε : ℝ} (hθ : 0 ≤ θ) (hε : 0 < ε) :
    ∃ (N : ℕ) (_ : 0 < N)
      (R : Fin N → Set (PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ)))
      (c : Fin N → PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ)) (W : ℝ),
      0 ≤ W ∧ SolvesMainProblem ρ Set.univ f μ θ ε W R c := by
  let E := PiLp (ENNReal.ofReal ρ) (fun _ : Fin d ↦ ℝ)
  let _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let L' : ℝ := max L 1
  have hL'1 : 1 ≤ L' := le_max_right L 1
  have hL'_pos : 0 < L' := zero_lt_one.trans_le hL'1
  have hint : Integrable (fun x : E ↦ ‖x - 0‖ ^ ρ) μ :=
    integrable_norm_sub_rpow hρ hμ.hasFiniteMoment (0 : E)
  let tailSet : ℕ → Set E := fun n ↦
    Set.univ \ closedHypercube ρ (fun _ ↦ -(n : ℝ)) (2 * (n : ℝ))
  have htailSet_meas : ∀ n : ℕ, MeasurableSet (tailSet n) := fun n ↦
    MeasurableSet.univ.diff (measurableSet_closedHypercube ρ _ _)
  let g : ℕ → E → ℝ := fun n ↦ (tailSet n).indicator (fun x : E ↦ ‖x - 0‖ ^ ρ)
  have hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ g n x) atTop (𝓝 0) := by
    refine ae_of_all μ fun x ↦ ?_
    let N_x : ℕ := Finset.univ.sup fun m : Fin d ↦ Nat.ceil |x m|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N_x] with n hn
    have hx_mem : x ∈ closedHypercube ρ (fun _ ↦ -(n : ℝ)) (2 * (n : ℝ)) := by
      rw [mem_closedHypercube_iff]
      intro m
      have hm_le : |x m| ≤ (n : ℝ) := (Nat.le_ceil |x m|).trans (by exact_mod_cast
        (Finset.le_sup (f := fun m : Fin d ↦ Nat.ceil |x m|) (Finset.mem_univ m)).trans hn)
      exact ⟨(abs_le.1 hm_le).1, by linarith [(abs_le.1 hm_le).2]⟩
    exact (indicator_of_notMem (by simp [tailSet, hx_mem] : x ∉ tailSet n) _).symm
  have htend : Tendsto (fun n : ℕ ↦ ∫ x, g n x ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (α := E) (G := ℝ)]
    exact tendsto_integral_filter_of_dominated_convergence (fun x : E ↦ ‖x - 0‖ ^ ρ)
      (Filter.Eventually.of_forall fun n ↦ hint.aestronglyMeasurable.indicator (htailSet_meas n))
      (Filter.Eventually.of_forall fun n ↦ ae_of_all μ fun x ↦
        (norm_indicator_le_norm_self _ _).trans_eq
          (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) ρ))) hint hg_lim
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 htend (ε ^ ρ / (2 * L' ^ ρ)) (by positivity)
  let n : ℕ := max N₀ 1
  have hTail : ∫ x in tailSet n, ‖x - (0 : E)‖ ^ ρ ∂μ ≤ ε ^ ρ / (2 * L' ^ ρ) := by
    rw [← integral_indicator (htailSet_meas n)]
    have hdist := hN₀ n (le_max_left N₀ 1)
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans hdist.le
  let r : ℝ := (n : ℝ)
  let M : ℕ := max 1 (Nat.ceil (2 ^ (1 / ρ) * L' * (d : ℝ) ^ (1 / ρ) * r / ε))
  have hM : 0 < M := Nat.lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hN_grid : ((M ^ d : ℕ) : ℝ) ≥ (2 ^ (1 / ρ) * L' * (d : ℝ) ^ (1 / ρ) * r / ε) ^ d := by
    have hceil : 2 ^ (1 / ρ) * L' * (d : ℝ) ^ (1 / ρ) * r / ε ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    simpa [Nat.cast_pow] using pow_le_pow_left₀ (by positivity) hceil d
  let RStar : Fin (M ^ d + 1) → Set E :=
    hypercubeAugmentedPart ρ (Set.univ : Set E) (fun _ : Fin d ↦ -r) (2 * r) M
  let cStar : Fin (M ^ d + 1) → E :=
    hypercubeAugmentedCenter ρ (fun _ : Fin d ↦ -r) (2 * r) M (0 : E)
  obtain ⟨hRStar, hcStar⟩ : IsMeasurablePartitionOf (Set.univ : Set E) RStar ∧
      ∀ i, cStar i ∈ (Set.univ : Set E) :=
    hypercubeAugmentedPart_isMeasurablePartitionOf ρ
      (MeasurableSet.univ : MeasurableSet (Set.univ : Set E)) (fun _ : Fin d ↦ -r)
      (by positivity) hM (Set.subset_univ _) (Set.mem_univ (0 : E))
  have hL'θd : L' * quantizationError ρ μ RStar cStar ≤ ε :=
    lipschitz_mul_quantError_le_of_radius hρ hμ hL'_pos.le hε (Nat.cast_nonneg n)
      (fun _ : Fin d ↦ -r) hM (0 : E) hTail hN_grid
  have hθd_le : quantizationError ρ μ RStar cStar ≤ ε := by
    have h1 : 1 * quantizationError ρ μ RStar cStar ≤ L' * quantizationError ρ μ RStar cStar :=
      mul_le_mul_of_nonneg_right hL'1 (quantizationError_nonneg _ _ _ _)
    linarith
  have hLip_univ : ∀ x ∈ (Set.univ : Set E), ∀ y ∈ (Set.univ : Set E),
      ‖f x - f y‖ ≤ L * ‖x - y‖ := fun x _ y _ ↦ hLip x y
  have hLθd : L * quantizationError ρ μ RStar cStar ≤ ε :=
    (mul_le_mul_of_nonneg_right (le_max_left L 1) (quantizationError_nonneg _ _ _ _)).trans hL'θd
  have hconv :
      |worstCasePushforwardDist ρ (Set.univ : Set E) f μ (quantizedDist μ RStar cStar) θ -
        worstCasePushforwardDist ρ (Set.univ : Set E) f μ μ θ| ≤ ε :=
    (abs_worstCasePushforwardDist_sub_le_of_lipschitz hρ hf hL hLip_univ hμ hRStar hcStar
      hθ).2.trans hLθd
  have hbound :
      worstCasePushforwardDist ρ (Set.univ : Set E) f μ (quantizedDist μ RStar cStar) θ ≤
        L * (θ + ε) :=
    (ambiguityBall_pushforward_bound_of_lipschitz hρ hf hL hLip_univ hμ hRStar hcStar hθ).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hθd_le θ) hL)
  have hW_nonneg : 0 ≤ L * (θ + ε) := mul_nonneg hL (by positivity)
  have hfin_q : worstCasePushforwardEDist ρ (Set.univ : Set E) f μ
      (quantizedDist μ RStar cStar) θ ≠ ⊤ :=
    worstCasePushforwardEDist_quantizedDist_ne_top_of_lipschitz hρ hf hL hLip_univ hμ hRStar
      hcStar hθ
  have hfin_s : worstCasePushforwardEDist ρ (Set.univ : Set E) f μ μ θ ≠ ⊤ :=
    worstCasePushforwardEDist_self_ne_top_of_lipschitz hf hL hLip_univ hμ θ
  exact ⟨M ^ d + 1, Nat.succ_pos _, RStar, cStar, L * (θ + ε), hW_nonneg,
    hρ, hμ, hθ, hε, hRStar, hcStar, hW_nonneg, hfin_q, hfin_s, hconv, hbound⟩

/-- When `μ = ν.map g` is the pushforward of a latent distribution `ν` through a measurable map
`g` that is `L_g`-Lipschitz on `Y`, quantizing `ν` by `(R, c)` induces a pushforward Wasserstein
discretization error bounded both by `L_g * wassersteinDist ρ ν (quantizedDist ν R c)` and by
`L_g * quantizationError ρ ν R c`. -/
theorem normalizingFlow_quantizedDist_le {Z E : Type*} [NormedAddCommGroup Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {ρ : ℝ} (hρ : 1 ≤ ρ)
    {Y : Set Z} {g : Z → E} (hg : Measurable g) {L_g : ℝ} (hL_g : 0 ≤ L_g)
    (hLip_g : ∀ z₁ ∈ Y, ∀ z₂ ∈ Y, ‖g z₁ - g z₂‖ ≤ L_g * ‖z₁ - z₂‖) {ν : Measure Z}
    (hν : IsFiniteMomentProb ρ Y ν) {N : ℕ} {R : Fin N → Set Z}
    (hR : IsMeasurablePartitionOf Y R) {c : Fin N → Z} (hc : ∀ k, c k ∈ Y) :
    wassersteinDist ρ (ν.map g) ((quantizedDist ν R c).map g) ≤
      L_g * wassersteinDist ρ ν (quantizedDist ν R c) ∧
    wassersteinDist ρ (ν.map g) ((quantizedDist ν R c).map g) ≤
      L_g * quantizationError ρ ν R c := by
  let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let _ : IsProbabilityMeasure (quantizedDist ν R c) :=
    isProbabilityMeasure_quantizedDist hR.2 c ν
  have hW_fin : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) ν (quantizedDist ν R c) ≠ ⊤ :=
    wassersteinEDist_ne_top_of_hasFiniteMoment hν.hasFiniteMoment
      (hasFiniteMoment_quantizedDist hR c (ENNReal.ofReal ρ) hν.compl_eq_zero)
  have hLip_dist : ∀ z₁ ∈ Y, ∀ z₂ ∈ Y, dist (g z₁) (g z₂) ≤ L_g * dist z₁ z₂ :=
    fun z₁ hz₁ z₂ hz₂ ↦ by simpa only [dist_eq_norm] using hLip_g z₁ hz₁ z₂ hz₂
  have hed := wassersteinEDist_map_le_mul_on (ENNReal.ofReal ρ) hg hL_g hLip_dist ν
    (quantizedDist ν R c) hν.compl_eq_zero (quantizedDist_compl_eq_zero hR hc hν.compl_eq_zero)
  rw [← ofReal_wassersteinDist hW_fin, ← ENNReal.ofReal_mul hL_g] at hed
  have hreal : wassersteinDist ρ (ν.map g) ((quantizedDist ν R c).map g) ≤
      L_g * wassersteinDist ρ ν (quantizedDist ν R c) := by
    rw [wassersteinDist_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hL_g (wassersteinDist_nonneg _ _ _)))
  exact ⟨hreal, hreal.trans (mul_le_mul_of_nonneg_left
    (wassersteinDist_quantizedDist_le hρ hν hR c) hL_g)⟩

/-- Whenever `f` is `L_f`-Lipschitz on `X` (`0 ≤ L_f`), every quantization location `c k` lies in
`X`, `0 < ε`, and `L_f * quantizationError ρ μ R c ≤ ε`, the partition `(R, c)` together with the
upper bound `L_f * (θ + quantizationError ρ μ R c)` satisfies `SolvesMainProblem`. -/
theorem solvesMainProblem_of_lipschitz_quantizationError_le {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [StandardBorelSpace F]
    [SecondCountableTopology F] {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E} {f : E → F} (hf : Measurable f)
    {L_f : ℝ} (hL_f : 0 ≤ L_f) (hLip : ∀ x ∈ X, ∀ y ∈ X, ‖f x - f y‖ ≤ L_f * ‖x - y‖)
    {μ : Measure E} (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) {c : Fin N → E} (hc : ∀ k, c k ∈ X) {θ ε : ℝ}
    (hθ : 0 ≤ θ) (hε_pos : 0 < ε) (hε : L_f * quantizationError ρ μ R c ≤ ε) :
    SolvesMainProblem ρ X f μ θ ε (L_f * (θ + quantizationError ρ μ R c)) R c :=
  ⟨hρ, hμ, hθ, hε_pos, hR, hc, mul_nonneg hL_f (add_nonneg hθ (quantizationError_nonneg _ _ _ _)),
    worstCasePushforwardEDist_quantizedDist_ne_top_of_lipschitz hρ hf hL_f hLip hμ hR hc hθ,
    worstCasePushforwardEDist_self_ne_top_of_lipschitz hf hL_f hLip hμ θ,
    (abs_worstCasePushforwardDist_sub_le_of_lipschitz hρ hf hL_f hLip hμ hR hc hθ).2.trans hε,
    ambiguityBall_pushforward_bound_of_lipschitz hρ hf hL_f hLip hμ hR hc hθ⟩

end HypercubeConvergence

end Papers.arxiv_2506_08689
