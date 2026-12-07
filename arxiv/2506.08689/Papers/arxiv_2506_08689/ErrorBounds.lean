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
public import Papers.arxiv_2506_08689.Quantization

/-!
# Ambiguity-Set Error Bounds and Conservatism Analysis

This module formalizes Section 5 and Appendix A.2–A.3 of
*Efficient Uncertainty Propagation with Guarantees in Wasserstein Distance* (`arXiv:2506.08689v2`):

1. **Worst-case coupling relaxation and Lagrangian duality**: `worstCaseCouplingSet`
   ($S_\theta(\mathbb{T})$), the Appendix A.2 coupling-set relaxation, and Proposition A.2.
2. **Ambiguity-set propagation bounds (Theorem 5.1 & Remark 3)**: global norm linearization
   `HasGlobalNormLinearization` and global/Lipschitz/affine propagation bounds.
3. **Zero-ambiguity propagation (Subsection 5.1, Theorem 5.2)**: local norm linearization
   `HasLocalNormLinearization` and `zeroAmbiguity_pushforward_bound`.
4. **Conservatism under ambiguity (Subsection 5.2 & Footnote 5)**: right-continuity as
   $\theta \downarrow 0$ for maps Lipschitz on $\mathcal{X}$, repaired $\theta = 0$ coupling
   bounds, coupling membership, and the 2D $L_\rho$ strict conservatism-gap witness.

## Main declarations

- `Papers.«arxiv-2506.08689».worstCaseCouplingSet`,
  `Papers.«arxiv-2506.08689».lagrangianInnerSupEDist`,
  `Papers.«arxiv-2506.08689».lagrangianDualObjectiveEDist`,
  `Papers.«arxiv-2506.08689».worstCasePushforwardEDist_rpow_le_iSup_worstCaseCouplingSet`,
  `Papers.«arxiv-2506.08689».iSup_worstCaseCouplingSet_le_lagrangianDualObjectiveEDist`,
  `Papers.«arxiv-2506.08689».lagrangianDualityBound_edist`,
  `Papers.«arxiv-2506.08689».lagrangianDualityBound`,
  `Papers.«arxiv-2506.08689».lagrangianDualityBound_sInf`.
- `Papers.«arxiv-2506.08689».HasGlobalNormLinearization`,
  `Papers.«arxiv-2506.08689».ambiguityBall_pushforward_bound_edist`,
  `Papers.«arxiv-2506.08689».ambiguityBall_pushforward_bound`,
  `Papers.«arxiv-2506.08689».worstCasePushforwardEDist_quantizedDist_ne_top_of_lipschitz`,
  `Papers.«arxiv-2506.08689».ambiguityBall_pushforward_bound_of_lipschitz`,
  `Papers.«arxiv-2506.08689».ambiguityBall_pushforward_bound_of_affine`.
- `Papers.«arxiv-2506.08689».HasLocalNormLinearization`,
  `Papers.«arxiv-2506.08689».zeroAmbiguity_pushforward_bound`.
- `Papers.«arxiv-2506.08689».tendsto_worstCasePushforwardDist_nhdsWithin_zero`,
  `Papers.«arxiv-2506.08689».wassersteinEDist_map_le_iSup_worstCaseCouplingSet`,
  `Papers.«arxiv-2506.08689».wassersteinDist_map_le_integral_quantizeCoupling`,
  `Papers.«arxiv-2506.08689».quantizeCoupling_mem_worstCaseCouplingSet`,
  `Papers.«arxiv-2506.08689».conservatism_gap_2d_witness`.

## Source correspondence

- `method_error_bounds.tex`: Section 5 Theorem 5.1 (`\label{th:bound}`, eqs. (9)–(11)), Remark 3
  (`\label{rem:linearSyst}`, eqs. (12)–(13), Footnote 4), Subsection 5.1 Theorem 5.2
  (`\label{th:bound-zero-ball}`, eqs. (14)–(15)), and Subsection 5.2
  (`\label{remark:ImprovedBoundTheta0}`, eqs. (16)–(17) `\label{eq:bound-analysis-thm4}`,
  `\label{eq:bound-analysis-thm6}`, Footnote 5).
- `appendix_proofs.tex`: Proposition A.2 (`\label{proposition:lagrangian-duality}`,
  `\label{ineq:s-space}`) and Appendix A.3 (`\label{proof:th:bound-zero-ball}`, eq. (34)
  `\label{eq:36}`).

## Formalization notes

See `Papers/arxiv-2506.08689/README.md` (`## Formalization Notes`) for:
1. Remark 3 Footnote 4 (`method_error_bounds.tex:27`): global Lipschitz specialization chooses
   $\alpha_j = \mathcal{L}_f^\rho$ rather than $\alpha_j = \mathcal{L}_f$.
2. Subsection 5.2 eqs. (16)–(17) (`method_error_bounds.tex:75-87`): missing outer $1/\rho$
   exponent on the $\rho$-th power pushforward transport integrals, plus Footnote 5
   (`method_error_bounds.tex:90`) swapped product coordinates in
   $\tilde{\gamma} = \delta_{((\theta_d, \theta_d), (0, \theta_d))}$.
3. Appendix A.3 (`appendix_proofs.tex:122`): Voronoi optimality of $\gamma^*$ on $\mathcal{X}$
   does not force equality in the pushforward inequality under arbitrary nonlinear $f$.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_08689

/-! ### 1. Worst-Case Coupling Relaxation and Lagrangian Duality (Proposition A.2) -/

section LagrangianDuality

/-- Nonemptiness of the index count `N` for any partition of the support of a probability measure.
-/
theorem pos_of_isFiniteMomentProb_isPartitionOf {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] {ρ : ℝ} {X : Set E} {μ : Measure E} (hμ : IsFiniteMomentProb ρ X μ)
    {N : ℕ} {R : Fin N → Set E} (hR : IsPartitionOf X R) : 0 < N := by
  by_contra hN
  have h0 : N = 0 := Nat.eq_zero_of_not_pos hN
  subst h0
  have hX_empty : X = ∅ := by rw [← hR.2.1]; simp
  have h1 : μ univ = 0 := by simpa [hX_empty] using hμ.compl_eq_zero
  exact one_ne_zero (hμ.isProbabilityMeasure.measure_univ.symm.trans h1)

/-- Worst-case coupling set
$S_\theta(\mathbb{T}) = \{ \gamma \in \mathcal{P}(\mathcal{X} \times \mathcal{X}) :
\int \|x_1 - x_2\|^\rho d\gamma \le \theta^\rho,\ \mathrm{proj}_2 \# \gamma = \mathbb{T} \}$. -/
def worstCaseCouplingSet {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (ρ : ℝ)
    (X : Set E) (ν : Measure E) (θ : ℝ) : Set (Measure (E × E)) :=
  {γ | IsProbabilityMeasure γ ∧ γ (X ×ˢ X)ᶜ = 0 ∧ γ.snd = ν ∧
    ∫⁻ z : E × E, edist z.1 z.2 ^ ρ ∂γ ≤ ENNReal.ofReal (θ ^ ρ)}

/-- Definitional equation for `worstCaseCouplingSet`. -/
theorem worstCaseCouplingSet_def {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (ρ : ℝ)
    (X : Set E) (ν : Measure E) (θ : ℝ) :
    worstCaseCouplingSet ρ X ν θ =
      {γ | IsProbabilityMeasure γ ∧ γ (X ×ˢ X)ᶜ = 0 ∧ γ.snd = ν ∧
        ∫⁻ z : E × E, edist z.1 z.2 ^ ρ ∂γ ≤ ENNReal.ofReal (θ ^ ρ)} :=
  rfl

/-- Membership characterization for `worstCaseCouplingSet` in terms of real transport cost. -/
theorem mem_worstCaseCouplingSet_iff_real {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E}
    {ν : Measure E} {θ : ℝ} (hθ : 0 ≤ θ) {γ : Measure (E × E)} :
    γ ∈ worstCaseCouplingSet ρ X ν θ ↔
      IsProbabilityMeasure γ ∧ γ (X ×ˢ X)ᶜ = 0 ∧ γ.snd = ν ∧
        Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ ρ) γ ∧
        ∫ z : E × E, ‖z.1 - z.2‖ ^ ρ ∂γ ≤ θ ^ ρ := by
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  have hlin_eq (hint : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ ρ) γ) :
      ∫⁻ z : E × E, edist z.1 z.2 ^ ρ ∂γ = ENNReal.ofReal (∫ z : E × E, ‖z.1 - z.2‖ ^ ρ ∂γ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg _) ρ)]
    exact lintegral_congr fun z ↦ by
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ0]
  change (IsProbabilityMeasure γ ∧ γ (X ×ˢ X)ᶜ = 0 ∧ γ.snd = ν ∧
    ∫⁻ z : E × E, edist z.1 z.2 ^ ρ ∂γ ≤ ENNReal.ofReal (θ ^ ρ)) ↔ _
  constructor
  · rintro ⟨hγP, hγX, hγsnd, hlin⟩
    have hint : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ ρ) γ := by
      refine ⟨(by fun_prop : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ ^ ρ).aestronglyMeasurable, ?_⟩
      have heq : ∫⁻ z : E × E, ‖‖z.1 - z.2‖ ^ ρ‖ₑ ∂γ = ∫⁻ z : E × E, edist z.1 z.2 ^ ρ ∂γ :=
        lintegral_congr fun z ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) ρ),
            edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ0]
      rw [HasFiniteIntegral, heq]
      exact hlin.trans_lt ENNReal.ofReal_lt_top
    rw [hlin_eq hint] at hlin
    exact ⟨hγP, hγX, hγsnd, hint, (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hθ ρ)).1 hlin⟩
  · rintro ⟨hγP, hγX, hγsnd, hint, hreal⟩
    exact ⟨hγP, hγX, hγsnd, (hlin_eq hint).trans_le (ENNReal.ofReal_le_ofReal hreal)⟩

/-- Extended-real inner supremum in the Lagrangian relaxation:
$\sup_{\xi \in \mathcal{X}} \mathrm{ofReal}(\|f(\xi) - f(y)\|^\rho - \lambda \|\xi - y\|^\rho)$. -/
def lagrangianInnerSupEDist {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (ρ : ℝ)
    (X : Set E) (f : E → F) (lam : ℝ) (y : E) : ℝ≥0∞ :=
  ⨆ ξ ∈ X, ENNReal.ofReal (‖f ξ - f y‖ ^ ρ - lam * ‖ξ - y‖ ^ ρ)

/-- Definitional equation for `lagrangianInnerSupEDist`. -/
theorem lagrangianInnerSupEDist_def {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (ρ : ℝ) (X : Set E) (f : E → F) (lam : ℝ) (y : E) :
    lagrangianInnerSupEDist ρ X f lam y =
      ⨆ ξ ∈ X, ENNReal.ofReal (‖f ξ - f y‖ ^ ρ - lam * ‖ξ - y‖ ^ ρ) :=
  rfl

/-- Extended-real Lagrangian dual objective:
$\lambda (\theta + \theta_d)^\rho + \sum_{j=1}^N \mathbb{P}(\mathcal{R}_j)
\sup_{\xi \in \mathcal{X}} (\|f(\xi) - f(c_j)\|^\rho - \lambda \|\xi - c_j\|^\rho)$. -/
def lagrangianDualObjectiveEDist {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] (ρ : ℝ) (X : Set E) (f : E → F) (μ : Measure E) {N : ℕ}
    (R : Fin N → Set E) (c : Fin N → E) (θ lam : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (lam * (θ + quantizationError ρ μ R c) ^ ρ) +
    ∑ j : Fin N, μ (R j) * lagrangianInnerSupEDist ρ X f lam (c j)

/-- Definitional equation for `lagrangianDualObjectiveEDist`. -/
theorem lagrangianDualObjectiveEDist_def {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] (ρ : ℝ) (X : Set E) (f : E → F) (μ : Measure E) {N : ℕ}
    (R : Fin N → Set E) (c : Fin N → E) (θ lam : ℝ) :
    lagrangianDualObjectiveEDist ρ X f μ R c θ lam =
      ENNReal.ofReal (lam * (θ + quantizationError ρ μ R c) ^ ρ) +
        ∑ j : Fin N, μ (R j) * lagrangianInnerSupEDist ρ X f lam (c j) :=
  rfl

private lemma edist_map_rpow_le_mul_add_lagrangianInnerSupEDist {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {ρ : ℝ} (hρ : 0 ≤ ρ) {X : Set E}
    (f : E → F) {lam : ℝ} (hlam : 0 ≤ lam) {x : E} (hx : x ∈ X) (y : E) :
    edist (f x) (f y) ^ ρ ≤
      ENNReal.ofReal lam * edist x y ^ ρ + lagrangianInnerSupEDist ρ X f lam y := by
  have hreal : ‖f x - f y‖ ^ ρ ≤
      lam * ‖x - y‖ ^ ρ + max (‖f x - f y‖ ^ ρ - lam * ‖x - y‖ ^ ρ) 0 := by
    linarith [le_max_left (‖f x - f y‖ ^ ρ - lam * ‖x - y‖ ^ ρ) 0]
  have h1 : edist (f x) (f y) ^ ρ = ENNReal.ofReal (‖f x - f y‖ ^ ρ) := by
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ]
  have h2 : ENNReal.ofReal (lam * ‖x - y‖ ^ ρ) = ENNReal.ofReal lam * edist x y ^ ρ := by
    rw [ENNReal.ofReal_mul hlam, edist_dist, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ]
  have h3 : ENNReal.ofReal (max (‖f x - f y‖ ^ ρ - lam * ‖x - y‖ ^ ρ) 0) ≤
      lagrangianInnerSupEDist ρ X f lam y := by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
    exact le_iSup₂ (f := fun ξ _ ↦
      ENNReal.ofReal (‖f ξ - f y‖ ^ ρ - lam * ‖ξ - y‖ ^ ρ)) x hx
  rw [h1]
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_add (mul_nonneg hlam (Real.rpow_nonneg (norm_nonneg _) ρ)) (le_max_right _ _)]
  exact add_le_add h2.le h3

private lemma eLpNorm_edist_map_rpow_eq {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {ρ : ℝ} (hρ : 0 < ρ)
    {f : E → F} (hf : Measurable f) (γ : Measure (E × E)) :
    eLpNorm (fun z : E × E ↦ edist (f z.1) (f z.2)) (ENNReal.ofReal ρ) γ ^ ρ =
      ∫⁻ z : E × E, edist (f z.1) (f z.2) ^ ρ ∂γ := by
  have h := TauCeti.eLpNorm_rpow_eq_lintegral (α := F × F)
    (f := fun p : F × F ↦ edist p.1 p.2) (μ := γ.map (Prod.map f f))
    (ENNReal.ofReal_pos.2 hρ).ne' ENNReal.ofReal_ne_top measurable_edist.aemeasurable
  rw [ENNReal.toReal_ofReal hρ.le,
    eLpNorm_map_measure measurable_edist.aestronglyMeasurable (hf.prodMap hf).aemeasurable,
    lintegral_map (measurable_edist.pow_const ρ) (hf.prodMap hf)] at h
  exact h

/-- **Worst-case coupling relaxation**: on a Polish Borel normed space `E`, for `1 ≤ ρ`, `0 ≤ θ`,
and measurable `f : E → F`, the `ρ`-th power of `worstCasePushforwardEDist` over
`ambiguityBall ρ X μ θ` is bounded by the supremum of `∫⁻ edist (f z.1) (f z.2) ^ ρ dγ` over all
couplings `γ ∈ worstCaseCouplingSet ρ X (quantizedDist μ R c) (θ + quantizationError ρ μ R c)`. -/
theorem worstCasePushforwardEDist_rpow_le_iSup_worstCaseCouplingSet {E F : Type*}
    [NormedAddCommGroup E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E} {f : E → F} (hf : Measurable f) {μ : Measure E}
    (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) {c : Fin N → E} (hc : ∀ k, c k ∈ X) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    worstCasePushforwardEDist ρ X f μ (quantizedDist μ R c) θ ^ ρ ≤
      ⨆ γ ∈ worstCaseCouplingSet ρ X (quantizedDist μ R c)
          (θ + quantizationError ρ μ R c),
        ∫⁻ z : E × E, edist (f z.1) (f z.2) ^ ρ ∂γ := by
  let _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let _ : IsFiniteMeasure μ := inferInstance
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hp1 : 1 ≤ ENNReal.ofReal ρ := by simpa using ENNReal.ofReal_le_ofReal hρ
  have hp0 : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.2 hρ_pos).ne'
  have hp_top : ENNReal.ofReal ρ ≠ ∞ := ENNReal.ofReal_ne_top
  have hX : MeasurableSet X := hR.1.2.1 ▸ MeasurableSet.iUnion hR.2
  let ν : Measure E := quantizedDist μ R c
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_quantizedDist hR.2 c μ
  let _ : IsFiniteMeasure ν := inferInstance
  have hνX : ν Xᶜ = 0 := quantizedDist_compl_eq_zero hR hc hμ.compl_eq_zero
  have hW_μν : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) μ ν ≤
      ENNReal.ofReal (quantizationError ρ μ R c) := by
    rw [← ofReal_wassersteinDist (wassersteinEDist_ne_top_of_hasFiniteMoment hμ.hasFiniteMoment
      (hasFiniteMoment_quantizedDist hR c (ENNReal.ofReal ρ) hμ.compl_eq_zero))]
    exact ENNReal.ofReal_le_ofReal (wassersteinDist_quantizedDist_le hρ hμ hR c)
  rw [worstCasePushforwardEDist_def]; simp_rw [ENNReal.iSup_rpow_of_pos hρ_pos]
  refine iSup₂_le fun Q hQ ↦ ?_
  rcases mem_ambiguityBall_iff.1 hQ with ⟨hQP, hQX, hWQμ⟩
  let _ : IsProbabilityMeasure Q := hQP
  let _ : IsFiniteMeasure Q := inferInstance
  have hWQν : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) Q ν ≤
      ENNReal.ofReal (θ + quantizationError ρ μ R c) :=
    (TauCeti.wassersteinEDist_triangle (X := E) measurable_edist hp1 Q μ ν).trans
      ((add_le_add hWQμ hW_μν).trans_eq
        (ENNReal.ofReal_add hθ (quantizationError_nonneg _ _ _ _)).symm)
  obtain ⟨γ, hγ_coup, hγ_eq⟩ :=
    TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist hp0 hp_top Q ν
      ⟨Q.prod ν, TauCeti.isCoupling_prod Q ν⟩
  have hγ_mem : γ ∈ worstCaseCouplingSet ρ X ν (θ + quantizationError ρ μ R c) := by
    refine ⟨hγ_coup.isProbabilityMeasure, ?_, hγ_coup.snd_eq, ?_⟩
    · have hsub : (X ×ˢ X : Set (E × E))ᶜ ⊆ (Xᶜ ×ˢ univ) ∪ (univ ×ˢ Xᶜ) := fun z hz ↦ by
        simp only [mem_compl_iff, mem_prod, not_and_or, mem_union, mem_univ, and_true,
          true_and] at hz ⊢
        exact hz
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [hγ_coup.measure_prod_univ hX.compl, hQX]
      · rw [hγ_coup.measure_univ_prod hX.compl, hνX]
    · have heLp := eLpNorm_edist_map_rpow_eq hρ_pos measurable_id γ
      dsimp only [id_eq] at heLp
      have hθ_sum : 0 ≤ θ + quantizationError ρ μ R c :=
        add_nonneg hθ (quantizationError_nonneg _ _ _ _)
      rw [← heLp, hγ_eq, ← ENNReal.ofReal_rpow_of_nonneg hθ_sum hρ_pos.le]
      exact ENNReal.rpow_le_rpow hWQν hρ_pos.le
  have hrpow := ENNReal.rpow_le_rpow
    (TauCeti.wassersteinEDist_map_le_eLpNorm_of_measurable_edist
      (p := ENNReal.ofReal ρ) hγ_coup (measurable_edist (α := F)) hf.aemeasurable hf.aemeasurable)
    hρ_pos.le
  rw [eLpNorm_edist_map_rpow_eq hρ_pos hf γ] at hrpow
  exact hrpow.trans (le_iSup₂ (f := fun γ' _ ↦
    ∫⁻ z : E × E, edist (f z.1) (f z.2) ^ ρ ∂γ') γ hγ_mem)

private lemma lintegral_edist_map_rpow_le_lagrangian {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] {ρ : ℝ} (hρ0 : 0 ≤ ρ) {X : Set E} (f : E → F) {μ : Measure E}
    (hμX : μ Xᶜ = 0) {N : ℕ} {R : Fin N → Set E} (hR : IsMeasurablePartitionOf X R)
    (c : Fin N → E) {lam : ℝ} (hlam : 0 ≤ lam) {γ : Measure (E × E)}
    (hae_fst : ∀ᵐ z : E × E ∂γ, z.1 ∈ X) (hγsnd : γ.snd = quantizedDist μ R c) :
    ∫⁻ z : E × E, edist (f z.1) (f z.2) ^ ρ ∂γ ≤
      ENNReal.ofReal lam * ∫⁻ z : E × E, edist z.1 z.2 ^ ρ ∂γ +
        ∑ j : Fin N, μ (R j) * lagrangianInnerSupEDist ρ X f lam (c j) := by
  let ν : Measure E := quantizedDist μ R c
  have hν_range : ν (Set.range c)ᶜ = 0 := by
    dsimp only [ν]
    rw [quantizedDist_eq_sum_dirac hR c hμX]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Measure.dirac_apply' (c j) (Set.finite_range c).measurableSet.compl,
      indicator_of_notMem (by simp), mul_zero]
  let g : E → ℝ≥0∞ := fun y ↦
    ⨆ j : Fin N, ({c j} : Set E).indicator (fun _ ↦ lagrangianInnerSupEDist ρ X f lam (c j)) y
  have hg_meas : Measurable g :=
    Measurable.iSup fun j ↦ measurable_const.indicator (measurableSet_singleton (c j))
  have hg_eq : ∀ j : Fin N, g (c j) = lagrangianInnerSupEDist ρ X f lam (c j) := fun j ↦ by
    refine le_antisymm (iSup_le fun i ↦ ?_) ?_
    · by_cases hij : c j = c i
      · rw [hij, indicator_of_mem (mem_singleton (c i))]
      · rw [indicator_of_notMem hij]; exact zero_le
    · refine le_iSup_of_le j ?_; rw [indicator_of_mem (mem_singleton (c j))]
  have hlin_g : ∫⁻ y : E, g y ∂ν =
      ∑ j : Fin N, μ (R j) * lagrangianInnerSupEDist ρ X f lam (c j) := by
    dsimp only [ν]
    rw [quantizedDist_eq_sum_dirac hR c hμX, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ hg_meas, smul_eq_mul, hg_eq j]
  have hae_snd : ∀ᵐ z : E × E ∂γ, z.2 ∈ Set.range c := by
    rw [eventually_iff, mem_ae_iff]
    have hpre : {z : E × E | z.2 ∈ Set.range c}ᶜ = Prod.snd ⁻¹' (Set.range c)ᶜ := rfl
    rw [hpre, ← Measure.map_apply measurable_snd (Set.finite_range c).measurableSet.compl,
      ← Measure.snd, hγsnd, hν_range]
  have hpt : ∀ᵐ z : E × E ∂γ,
      edist (f z.1) (f z.2) ^ ρ ≤ ENNReal.ofReal lam * edist z.1 z.2 ^ ρ + g z.2 := by
    filter_upwards [hae_fst, hae_snd] with z hzX ⟨j, hj⟩
    have hsup := edist_map_rpow_le_mul_add_lagrangianInnerSupEDist hρ0 f hlam hzX (c j)
    rwa [← hj, hg_eq j]
  have hint_mono : ∫⁻ z : E × E, edist (f z.1) (f z.2) ^ ρ ∂γ ≤
      ∫⁻ z : E × E, (ENNReal.ofReal lam * edist z.1 z.2 ^ ρ + g z.2) ∂γ :=
    lintegral_mono_ae hpt
  have hsnd_int : ∫⁻ z : E × E, g z.2 ∂γ = ∫⁻ y : E, g y ∂ν := by
    dsimp only [ν]
    rw [← hγsnd, Measure.snd, lintegral_map hg_meas measurable_snd]
  rwa [lintegral_add_left ((measurable_edist.pow_const ρ).const_mul _) _,
    lintegral_const_mul _ (measurable_edist.pow_const ρ), hsnd_int, hlin_g] at hint_mono

/-- **Lagrangian weak duality on `worstCaseCouplingSet`**: for `1 ≤ ρ`, the supremum of
`∫⁻ edist (f z.1) (f z.2) ^ ρ dγ` over
`γ ∈ worstCaseCouplingSet ρ X (quantizedDist μ R c) (θ + quantizationError ρ μ R c)` is bounded
by `⨅ lam ≥ 0, lagrangianDualObjectiveEDist ρ X f μ R c θ lam`. -/
theorem iSup_worstCaseCouplingSet_le_lagrangianDualObjectiveEDist {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E} (f : E → F) {μ : Measure E}
    (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) (c : Fin N → E) (θ : ℝ) :
    (⨆ γ ∈ worstCaseCouplingSet ρ X (quantizedDist μ R c) (θ + quantizationError ρ μ R c),
      ∫⁻ z : E × E, edist (f z.1) (f z.2) ^ ρ ∂γ) ≤
      ⨅ (lam : ℝ) (_ : 0 ≤ lam), lagrangianDualObjectiveEDist ρ X f μ R c θ lam := by
  refine iSup₂_le fun γ ⟨_, hγX, hγsnd, hγcost⟩ ↦ le_iInf₂ fun lam hlam ↦ ?_
  have hae_prod : ∀ᵐ z : E × E ∂γ, z ∈ X ×ˢ X := by rwa [eventually_iff, mem_ae_iff]
  refine (lintegral_edist_map_rpow_le_lagrangian (zero_le_one.trans hρ) f hμ.compl_eq_zero hR c
    hlam (hae_prod.mono fun _ hz ↦ hz.1) hγsnd).trans ?_
  rw [lagrangianDualObjectiveEDist_def, ENNReal.ofReal_mul hlam]
  exact add_le_add (mul_le_mul_of_nonneg_left hγcost zero_le) le_rfl

/-- **Extended-real Lagrangian relaxation bound**: for `1 ≤ ρ`, `0 ≤ θ`, and measurable
`f : E → F`, the worst-case pushforward `W_ρ` distance over `ambiguityBall ρ X μ θ` is
upper-bounded by the `(1 / ρ)`-th power of `⨅ lam ≥ 0, lagrangianDualObjectiveEDist`. -/
theorem lagrangianDualityBound_edist {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [StandardBorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {ρ : ℝ} (hρ : 1 ≤ ρ)
    {X : Set E} {f : E → F} (hf : Measurable f) {μ : Measure E} (hμ : IsFiniteMomentProb ρ X μ)
    {N : ℕ} {R : Fin N → Set E} (hR : IsMeasurablePartitionOf X R) (c : Fin N → E) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    worstCasePushforwardEDist ρ X f μ (quantizedDist μ R c) θ ≤
      (⨅ (lam : ℝ) (_ : 0 ≤ lam), lagrangianDualObjectiveEDist ρ X f μ R c θ lam) ^ (1 / ρ) := by
  let _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let _ : IsFiniteMeasure μ := inferInstance
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hp1 : 1 ≤ ENNReal.ofReal ρ := by simpa using ENNReal.ofReal_le_ofReal hρ
  have hp0 : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.2 hρ_pos).ne'
  have hp_top : ENNReal.ofReal ρ ≠ ∞ := ENNReal.ofReal_ne_top
  let ν : Measure E := quantizedDist μ R c
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_quantizedDist hR.2 c μ
  have hW_μν : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) μ ν ≤
      ENNReal.ofReal (quantizationError ρ μ R c) := by
    rw [← ofReal_wassersteinDist (wassersteinEDist_ne_top_of_hasFiniteMoment hμ.hasFiniteMoment
      (hasFiniteMoment_quantizedDist hR c (ENNReal.ofReal ρ) hμ.compl_eq_zero))]
    exact ENNReal.ofReal_le_ofReal (wassersteinDist_quantizedDist_le hρ hμ hR c)
  suffices hpow : worstCasePushforwardEDist ρ X f μ ν θ ^ ρ ≤
      ⨅ (lam : ℝ) (_ : 0 ≤ lam), lagrangianDualObjectiveEDist ρ X f μ R c θ lam by
    have h1 := ENNReal.rpow_le_rpow hpow (by positivity : 0 ≤ 1 / ρ)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hρ_pos.ne', ENNReal.rpow_one] at h1
  rw [worstCasePushforwardEDist_def]; simp_rw [ENNReal.iSup_rpow_of_pos hρ_pos]
  refine iSup₂_le fun Q hQ ↦ le_iInf₂ fun lam hlam ↦ ?_
  rcases mem_ambiguityBall_iff.1 hQ with ⟨hQP, hQX, hWQμ⟩
  have hWQν : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) Q ν ≤
      ENNReal.ofReal (θ + quantizationError ρ μ R c) :=
    (TauCeti.wassersteinEDist_triangle (X := E) measurable_edist hp1 Q μ ν).trans
      ((add_le_add hWQμ hW_μν).trans_eq
        (ENNReal.ofReal_add hθ (quantizationError_nonneg _ _ _ _)).symm)
  have haeQ : ∀ᵐ x : E ∂Q, x ∈ X := by rwa [eventually_iff, mem_ae_iff]
  have hle_iInf : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (Q.map f) (ν.map f) ^ ρ ≤
      ⨅ (γ : Measure (E × E)) (_ : TauCeti.IsCoupling γ Q ν),
        ENNReal.ofReal lam * ∫⁻ z : E × E, edist z.1 z.2 ^ ρ ∂γ +
          ∑ j : Fin N, μ (R j) * lagrangianInnerSupEDist ρ X f lam (c j) := by
    refine le_iInf₂ fun γ hγ ↦ ?_
    have hrpow := ENNReal.rpow_le_rpow
      (TauCeti.wassersteinEDist_map_le_eLpNorm_of_measurable_edist
        (p := ENNReal.ofReal ρ) hγ (measurable_edist (α := F)) hf.aemeasurable hf.aemeasurable)
      hρ_pos.le
    rw [eLpNorm_edist_map_rpow_eq hρ_pos hf γ] at hrpow
    exact hrpow.trans (lintegral_edist_map_rpow_le_lagrangian hρ_pos.le f hμ.compl_eq_zero hR c
      hlam (hγ.measurePreserving_fst.quasiMeasurePreserving.ae haeQ) hγ.snd_eq)
  have hW_rpow : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) Q ν ^ ρ =
      ⨅ (γ : Measure (E × E)) (_ : TauCeti.IsCoupling γ Q ν),
        ∫⁻ z : E × E, edist z.1 z.2 ^ ρ ∂γ := by
    have h := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp_top Q ν
    rwa [ENNReal.toReal_ofReal hρ_pos.le, TauCeti.transportCost_def] at h
  set C : ℝ≥0∞ := ∑ j : Fin N, μ (R j) * lagrangianInnerSupEDist ρ X f lam (c j)
  have hpull :
      (⨅ (γ : Measure (E × E)) (_ : TauCeti.IsCoupling γ Q ν),
        ENNReal.ofReal lam * ∫⁻ z : E × E, edist z.1 z.2 ^ ρ ∂γ + C) ≤
      ENNReal.ofReal lam * TauCeti.wassersteinEDist (ENNReal.ofReal ρ) Q ν ^ ρ + C := by
    rw [hW_rpow]
    by_cases hC : C = ⊤
    · simp [hC]
    · by_cases hlam0 : ENNReal.ofReal lam = 0
      · rw [hlam0, zero_mul, zero_add]
        exact (iInf₂_le (Q.prod ν) (TauCeti.isCoupling_prod Q ν)).trans_eq (by simp)
      · refine tsub_le_iff_right.1 ?_
        rw [mul_comm]
        exact (ENNReal.div_le_iff hlam0 ENNReal.ofReal_ne_top).1
          (le_iInf₂ fun γ hγ ↦ ENNReal.div_le_of_le_mul' (tsub_le_iff_right.2 (iInf₂_le γ hγ)))
  refine (hle_iInf.trans hpull).trans ?_
  rw [lagrangianDualObjectiveEDist_def]
  refine add_le_add ?_ le_rfl
  have hθ_sum : 0 ≤ θ + quantizationError ρ μ R c :=
    add_nonneg hθ (quantizationError_nonneg _ _ _ _)
  rw [ENNReal.ofReal_mul hlam, ← ENNReal.ofReal_rpow_of_nonneg hθ_sum hρ_pos.le]
  exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hWQν hρ_pos.le) zero_le

/-- **Real-valued Lagrangian relaxation bound**: for `1 ≤ ρ`, `0 ≤ θ`, measurable `f : E → F`,
and any `λ ≥ 0` for which the inner suprema over `X` are bounded above,
`worstCasePushforwardDist` is bounded by the `(1 / ρ)`-th power of the Lagrangian objective. -/
theorem lagrangianDualityBound {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [StandardBorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {ρ : ℝ} (hρ : 1 ≤ ρ)
    {X : Set E} {f : E → F} (hf : Measurable f) {μ : Measure E} (hμ : IsFiniteMomentProb ρ X μ)
    {N : ℕ} {R : Fin N → Set E} (hR : IsMeasurablePartitionOf X R) (c : Fin N → E) {θ : ℝ}
    (hθ : 0 ≤ θ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hbdd : ∀ j : Fin N,
      BddAbove {v : ℝ | ∃ ξ ∈ X, v = ‖f ξ - f (c j)‖ ^ ρ - lam * ‖ξ - c j‖ ^ ρ})
    (hcX : ∀ j : Fin N, c j ∈ X) :
    worstCasePushforwardDist ρ X f μ (quantizedDist μ R c) θ ≤
      (lam * (θ + quantizationError ρ μ R c) ^ ρ +
        ∑ j : Fin N, (μ (R j)).toReal *
          sSup {v : ℝ | ∃ ξ ∈ X, v = ‖f ξ - f (c j)‖ ^ ρ - lam * ‖ξ - c j‖ ^ ρ}) ^ (1 / ρ) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  let s : Fin N → ℝ := fun j ↦
    sSup {v : ℝ | ∃ ξ ∈ X, v = ‖f ξ - f (c j)‖ ^ ρ - lam * ‖ξ - c j‖ ^ ρ}
  change worstCasePushforwardDist ρ X f μ (quantizedDist μ R c) θ ≤
    (lam * (θ + quantizationError ρ μ R c) ^ ρ + ∑ j : Fin N, (μ (R j)).toReal * s j) ^ (1 / ρ)
  have hsup_eq : ∀ j : Fin N, lagrangianInnerSupEDist ρ X f lam (c j) = ENNReal.ofReal (s j) := by
    intro j
    let Sj : Set ℝ := {v : ℝ | ∃ ξ ∈ X, v = ‖f ξ - f (c j)‖ ^ ρ - lam * ‖ξ - c j‖ ^ ρ}
    have hSj_ne : Sj.Nonempty := ⟨0, c j, hcX j, by simp [hρ_pos.ne']⟩
    refine le_antisymm
      (iSup₂_le fun ξ hξ ↦ ENNReal.ofReal_le_ofReal (le_csSup (hbdd j) ⟨ξ, hξ, rfl⟩)) ?_
    have hsup_ne_top : lagrangianInnerSupEDist ρ X f lam (c j) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := s j))
        (iSup₂_le fun ξ hξ ↦ ENNReal.ofReal_le_ofReal (le_csSup (hbdd j) ⟨ξ, hξ, rfl⟩))
    rw [← ENNReal.ofReal_toReal hsup_ne_top, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
    refine csSup_le hSj_ne ?_
    rintro v ⟨ξ, hξ, rfl⟩
    have hmax : ENNReal.ofReal (max (‖f ξ - f (c j)‖ ^ ρ - lam * ‖ξ - c j‖ ^ ρ) 0) ≤
        lagrangianInnerSupEDist ρ X f lam (c j) := by
      rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
      exact le_iSup₂ (f := fun ξ' _ ↦
        ENNReal.ofReal (‖f ξ' - f (c j)‖ ^ ρ - lam * ‖ξ' - c j‖ ^ ρ)) ξ hξ
    have htoReal := ENNReal.toReal_mono hsup_ne_top hmax
    rw [ENNReal.toReal_ofReal (le_max_right _ _)] at htoReal
    exact le_trans (le_max_left _ 0) htoReal
  let _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let _ : IsFiniteMeasure μ := inferInstance
  have h0_mem : ∀ j : Fin N, 0 ≤ s j := fun j ↦ le_csSup (hbdd j) ⟨c j, hcX j, by simp [hρ_pos.ne']⟩
  have hobj_eq : lagrangianDualObjectiveEDist ρ X f μ R c θ lam =
      ENNReal.ofReal (lam * (θ + quantizationError ρ μ R c) ^ ρ +
        ∑ j : Fin N, (μ (R j)).toReal * s j) := by
    rw [lagrangianDualObjectiveEDist_def]; simp_rw [hsup_eq]
    have hterm : ∀ j : Fin N, μ (R j) * ENNReal.ofReal (s j) =
        ENNReal.ofReal ((μ (R j)).toReal * s j) := fun j ↦ by
      conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top μ (R j))]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    simp_rw [hterm]
    have hnonneg_j : ∀ j : Fin N, 0 ≤ (μ (R j)).toReal * s j := fun j ↦
      mul_nonneg ENNReal.toReal_nonneg (h0_mem j)
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnonneg_j j,
      ← ENNReal.ofReal_add (mul_nonneg hlam (Real.rpow_nonneg
        (add_nonneg hθ (quantizationError_nonneg _ _ _ _)) ρ))
        (Finset.sum_nonneg fun j _ ↦ hnonneg_j j)]
  have hle_lam : worstCasePushforwardEDist ρ X f μ (quantizedDist μ R c) θ ≤
      lagrangianDualObjectiveEDist ρ X f μ R c θ lam ^ (1 / ρ) :=
    (lagrangianDualityBound_edist hρ hf hμ hR c hθ).trans
      (ENNReal.rpow_le_rpow (iInf₂_le lam hlam) (by positivity))
  have hobj_nonneg : 0 ≤ lam * (θ + quantizationError ρ μ R c) ^ ρ +
      ∑ j : Fin N, (μ (R j)).toReal * s j :=
    add_nonneg (mul_nonneg hlam (Real.rpow_nonneg
      (add_nonneg hθ (quantizationError_nonneg _ _ _ _)) ρ))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg (h0_mem j))
  rw [hobj_eq, ENNReal.ofReal_rpow_of_nonneg hobj_nonneg (by positivity)] at hle_lam
  rw [worstCasePushforwardDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_lam).trans_eq
    (ENNReal.toReal_ofReal (Real.rpow_nonneg hobj_nonneg _))

/-- **Real-valued Lagrangian infimum bound**: when the feasible dual set of multipliers `lam ≥ 0`
with bounded inner suprema is nonempty, `worstCasePushforwardDist` is bounded by the `(1 / ρ)`-th
power of the infimum of the dual objective over all feasible `lam ≥ 0`. -/
theorem lagrangianDualityBound_sInf {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [StandardBorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {ρ : ℝ} (hρ : 1 ≤ ρ)
    {X : Set E} {f : E → F} (hf : Measurable f) {μ : Measure E} (hμ : IsFiniteMomentProb ρ X μ)
    {N : ℕ} {R : Fin N → Set E} (hR : IsMeasurablePartitionOf X R) {c : Fin N → E}
    (hcX : ∀ j : Fin N, c j ∈ X) {θ : ℝ} (hθ : 0 ≤ θ)
    (hfeas : ∃ lam : ℝ, 0 ≤ lam ∧ ∀ j : Fin N,
      BddAbove {v : ℝ | ∃ ξ ∈ X, v = ‖f ξ - f (c j)‖ ^ ρ - lam * ‖ξ - c j‖ ^ ρ}) :
    worstCasePushforwardDist ρ X f μ (quantizedDist μ R c) θ ≤
      (sInf {w : ℝ | ∃ lam : ℝ, 0 ≤ lam ∧
        (∀ j : Fin N, BddAbove {v : ℝ | ∃ ξ ∈ X,
          v = ‖f ξ - f (c j)‖ ^ ρ - lam * ‖ξ - c j‖ ^ ρ}) ∧
        w = lam * (θ + quantizationError ρ μ R c) ^ ρ +
          ∑ j : Fin N, (μ (R j)).toReal *
            sSup {v : ℝ | ∃ ξ ∈ X, v = ‖f ξ - f (c j)‖ ^ ρ - lam * ‖ξ - c j‖ ^ ρ}}) ^
        (1 / ρ) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  let obj (lam : ℝ) : ℝ := lam * (θ + quantizationError ρ μ R c) ^ ρ +
    ∑ j : Fin N, (μ (R j)).toReal *
      sSup {v : ℝ | ∃ ξ ∈ X, v = ‖f ξ - f (c j)‖ ^ ρ - lam * ‖ξ - c j‖ ^ ρ}
  let S : Set ℝ := {w : ℝ | ∃ lam : ℝ, 0 ≤ lam ∧
    (∀ j : Fin N, BddAbove {v : ℝ | ∃ ξ ∈ X,
      v = ‖f ξ - f (c j)‖ ^ ρ - lam * ‖ξ - c j‖ ^ ρ}) ∧ w = obj lam}
  obtain ⟨lam₀, hlam₀, hbdd₀⟩ := hfeas
  have hpow_le : worstCasePushforwardDist ρ X f μ (quantizedDist μ R c) θ ^ ρ ≤ sInf S := by
    refine le_csInf ⟨_, lam₀, hlam₀, hbdd₀, rfl⟩ ?_
    rintro w ⟨lam, hlam, hbdd, rfl⟩
    have h0_mem : ∀ j : Fin N,
        0 ≤ sSup {v : ℝ | ∃ ξ ∈ X, v = ‖f ξ - f (c j)‖ ^ ρ - lam * ‖ξ - c j‖ ^ ρ} := fun j ↦
      le_csSup (hbdd j) ⟨c j, hcX j, by simp [hρ_pos.ne']⟩
    have hnonneg : 0 ≤ obj lam :=
      add_nonneg (mul_nonneg hlam (Real.rpow_nonneg
        (add_nonneg hθ (quantizationError_nonneg _ _ _ _)) ρ))
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg (h0_mem j))
    have hle := Real.rpow_le_rpow (worstCasePushforwardDist_nonneg _ _ _ _ _ _)
      (lagrangianDualityBound hρ hf hμ hR c hθ hlam hbdd hcX) hρ_pos.le
    change worstCasePushforwardDist ρ X f μ (quantizedDist μ R c) θ ^ ρ ≤
      (obj lam ^ (1 / ρ)) ^ ρ at hle
    rwa [← Real.rpow_mul hnonneg, one_div_mul_cancel hρ_pos.ne', Real.rpow_one] at hle
  have hroot := Real.rpow_le_rpow
    (Real.rpow_nonneg (worstCasePushforwardDist_nonneg _ _ _ _ _ _) ρ) hpow_le
    (by positivity : 0 ≤ 1 / ρ)
  rwa [← Real.rpow_mul (worstCasePushforwardDist_nonneg _ _ _ _ _ _),
    mul_one_div_cancel hρ_pos.ne', Real.rpow_one] at hroot

end LagrangianDuality

/-! ### 2. Ambiguity-Set Propagation Bounds (Theorem 5.1 & Remark 3) -/

section AmbiguityPropagation

/-- Global norm-linearization certificate:
$\|f(x) - f(c_k)\|^\rho \le \alpha_k \|x - c_k\|^\rho + \beta_k$ for all $x \in \mathcal{X}$
with $\alpha_k, \beta_k \ge 0$. -/
def HasGlobalNormLinearization {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (ρ : ℝ) (X : Set E) (f : E → F) {N : ℕ} (c : Fin N → E) (α β : Fin N → ℝ) : Prop :=
  (∀ k, 0 ≤ α k) ∧ (∀ k, 0 ≤ β k) ∧
    ∀ k, ∀ x ∈ X, ‖f x - f (c k)‖ ^ ρ ≤ α k * ‖x - c k‖ ^ ρ + β k

/-- Definitional characterization of `HasGlobalNormLinearization`. -/
theorem hasGlobalNormLinearization_def {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (ρ : ℝ) (X : Set E) (f : E → F) {N : ℕ} (c : Fin N → E)
    (α β : Fin N → ℝ) :
    HasGlobalNormLinearization ρ X f c α β ↔
      (∀ k, 0 ≤ α k) ∧ (∀ k, 0 ≤ β k) ∧
        ∀ k, ∀ x ∈ X, ‖f x - f (c k)‖ ^ ρ ≤ α k * ‖x - c k‖ ^ ρ + β k :=
  Iff.rfl

/-- **Extended-real ambiguity-set propagation bound**: under global norm linearizations `(α, β)`
on `X`, `worstCasePushforwardEDist` is finite and bounded by
$\left(\alpha_{\max}(\theta + \theta_d)^\rho + \sum_{k=1}^N \pi^{(k)} \beta_k\right)^{1/\rho}$. -/
theorem ambiguityBall_pushforward_bound_edist {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E} {f : E → F} (hf : Measurable f) {μ : Measure E}
    (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) (c : Fin N → E) {α β : Fin N → ℝ}
    (hlin : HasGlobalNormLinearization ρ X f c α β) {θ : ℝ} (hθ : 0 ≤ θ) :
    have hN : 0 < N := pos_of_isFiniteMomentProb_isPartitionOf hμ hR.1
    let αMax : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ α
    worstCasePushforwardEDist ρ X f μ (quantizedDist μ R c) θ ≤
      ENNReal.ofReal ((αMax * (θ + quantizationError ρ μ R c) ^ ρ +
        ∑ k : Fin N, (μ (R k)).toReal * β k) ^ (1 / ρ)) := by
  intro hN αMax
  let _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let _ : IsFiniteMeasure μ := inferInstance
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hαMax_nonneg : 0 ≤ αMax :=
    le_trans (hlin.1 ⟨0, hN⟩) (Finset.le_sup' α (Finset.mem_univ _))
  have hle_αMax : ∀ k : Fin N, α k ≤ αMax := fun k ↦
    Finset.le_sup' α (Finset.mem_univ k)
  have hsup_le : ∀ j : Fin N,
      lagrangianInnerSupEDist ρ X f αMax (c j) ≤ ENNReal.ofReal (β j) := by
    intro j
    refine iSup₂_le fun ξ hξ ↦ ENNReal.ofReal_le_ofReal ?_
    have hlin_j := hlin.2.2 j ξ hξ
    have hmul : α j * ‖ξ - c j‖ ^ ρ ≤ αMax * ‖ξ - c j‖ ^ ρ :=
      mul_le_mul_of_nonneg_right (hle_αMax j) (Real.rpow_nonneg (norm_nonneg _) ρ)
    linarith
  have hsum_nonneg : 0 ≤ ∑ k : Fin N, (μ (R k)).toReal * β k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg (hlin.2.1 k)
  have hfirst_nonneg : 0 ≤ αMax * (θ + quantizationError ρ μ R c) ^ ρ :=
    mul_nonneg hαMax_nonneg (Real.rpow_nonneg
      (add_nonneg hθ (quantizationError_nonneg _ _ _ _)) ρ)
  have hdual_le : lagrangianDualObjectiveEDist ρ X f μ R c θ αMax ≤
      ENNReal.ofReal (αMax * (θ + quantizationError ρ μ R c) ^ ρ +
        ∑ k : Fin N, (μ (R k)).toReal * β k) := by
    rw [lagrangianDualObjectiveEDist_def]
    have hsum_le : ∑ j : Fin N, μ (R j) * lagrangianInnerSupEDist ρ X f αMax (c j) ≤
        ENNReal.ofReal (∑ k : Fin N, (μ (R k)).toReal * β k) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg (hlin.2.1 k)]
      refine Finset.sum_le_sum fun j _ ↦ (mul_le_mul_of_nonneg_left (hsup_le j) zero_le).trans_eq ?_
      conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top μ (R j))]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    rw [ENNReal.ofReal_add hfirst_nonneg hsum_nonneg]
    exact add_le_add le_rfl hsum_le
  have hed := lagrangianDualityBound_edist hρ hf hμ hR c hθ
  have hpow := (hed.trans (ENNReal.rpow_le_rpow (iInf₂_le αMax hαMax_nonneg)
    (by positivity))).trans (ENNReal.rpow_le_rpow hdual_le (by positivity))
  exact hpow.trans_eq
    (ENNReal.ofReal_rpow_of_nonneg (add_nonneg hfirst_nonneg hsum_nonneg) (by positivity))

/-- **Ambiguity-set uncertainty propagation bound**: under global norm linearizations `(α, β)` on
`X`,
$\sup_{\mathbb{Q} \in \mathbb{B}_\theta(\mathbb{P})}
\mathbb{W}_\rho(f\#\mathbb{Q}, f\#\Delta_{\bm{\mathcal{R}}, \bm{\mathcal{C}}}\#\mathbb{P})
\le \left(\alpha_{\max}(\theta + \theta_d)^\rho +
\sum_{k=1}^N \pi^{(k)} \beta_k\right)^{1/\rho}$. -/
theorem ambiguityBall_pushforward_bound {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [StandardBorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {ρ : ℝ} (hρ : 1 ≤ ρ)
    {X : Set E} {f : E → F} (hf : Measurable f) {μ : Measure E} (hμ : IsFiniteMomentProb ρ X μ)
    {N : ℕ} {R : Fin N → Set E} (hR : IsMeasurablePartitionOf X R) (c : Fin N → E)
    {α β : Fin N → ℝ} (hlin : HasGlobalNormLinearization ρ X f c α β) {θ : ℝ} (hθ : 0 ≤ θ) :
    have hN : 0 < N := pos_of_isFiniteMomentProb_isPartitionOf hμ hR.1
    let αMax : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ α
    worstCasePushforwardDist ρ X f μ (quantizedDist μ R c) θ ≤
      (αMax * (θ + quantizationError ρ μ R c) ^ ρ +
        ∑ k : Fin N, (μ (R k)).toReal * β k) ^ (1 / ρ) := by
  intro hN αMax
  have hed := ambiguityBall_pushforward_bound_edist hρ hf hμ hR c hlin hθ
  have hαMax_nonneg : 0 ≤ αMax :=
    le_trans (hlin.1 ⟨0, hN⟩) (Finset.le_sup' α (Finset.mem_univ _))
  have hnonneg : 0 ≤ αMax * (θ + quantizationError ρ μ R c) ^ ρ +
      ∑ k : Fin N, (μ (R k)).toReal * β k :=
    add_nonneg (mul_nonneg hαMax_nonneg (Real.rpow_nonneg
      (add_nonneg hθ (quantizationError_nonneg _ _ _ _)) ρ))
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg (hlin.2.1 k))
  rw [worstCasePushforwardDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
    (ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _))

/-- When `f` is `L`-Lipschitz on `X` (`0 ≤ L`), `μ` satisfies `IsFiniteMomentProb ρ X μ`, `1 ≤ ρ`,
`0 ≤ θ`, and every `c k ∈ X`, the extended worst-case pushforward Wasserstein distance to
`quantizedDist μ R c` is finite. -/
theorem worstCasePushforwardEDist_quantizedDist_ne_top_of_lipschitz {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E} {f : E → F} (hf : Measurable f)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x ∈ X, ∀ y ∈ X, ‖f x - f y‖ ≤ L * ‖x - y‖)
    {μ : Measure E} (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) {c : Fin N → E} (hc : ∀ k, c k ∈ X) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    worstCasePushforwardEDist ρ X f μ (quantizedDist μ R c) θ ≠ ⊤ := by
  have hlin : HasGlobalNormLinearization ρ X f c (fun _ ↦ L ^ ρ) (fun _ ↦ 0) := by
    refine ⟨fun _ ↦ Real.rpow_nonneg hL ρ, fun _ ↦ le_rfl, fun k x hx ↦ ?_⟩
    rw [add_zero, ← Real.mul_rpow hL (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hLip x hx (c k) (hc k)) (zero_le_one.trans hρ)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (ambiguityBall_pushforward_bound_edist hρ hf hμ hR c hlin hθ)

/-- **Global Lipschitz specialization of the ambiguity-set bound**: if `f` has Lipschitz constant
`L ≥ 0` on `X`, then
$\sup_{\mathbb{Q} \in \mathbb{B}_\theta(\mathbb{P})}
\mathbb{W}_\rho(f\#\mathbb{Q}, f\#\Delta_{\bm{\mathcal{R}}, \bm{\mathcal{C}}}\#\mathbb{P})
\le L (\theta + \theta_d)$. -/
theorem ambiguityBall_pushforward_bound_of_lipschitz {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E} {f : E → F} (hf : Measurable f) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ‖f x - f y‖ ≤ L * ‖x - y‖) {μ : Measure E}
    (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) {c : Fin N → E} (hc : ∀ k, c k ∈ X) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    worstCasePushforwardDist ρ X f μ (quantizedDist μ R c) θ ≤
      L * (θ + quantizationError ρ μ R c) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hlin : HasGlobalNormLinearization ρ X f c (fun _ ↦ L ^ ρ) (fun _ ↦ 0) := by
    refine ⟨fun _ ↦ Real.rpow_nonneg hL ρ, fun _ ↦ le_rfl, fun k x hx ↦ ?_⟩
    rw [add_zero, ← Real.mul_rpow hL (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hLip x hx (c k) (hc k)) hρ_pos.le
  have hthm := ambiguityBall_pushforward_bound hρ hf hμ hR c hlin hθ
  dsimp only at hthm
  have hN : 0 < N := pos_of_isFiniteMomentProb_isPartitionOf hμ hR.1
  have hsup : Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun _ : Fin N ↦ L ^ ρ) = L ^ ρ :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : Fin N ↦ L ^ ρ) (Finset.mem_univ ⟨0, hN⟩))
  rw [hsup] at hthm
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at hthm
  have hθ_sum : 0 ≤ θ + quantizationError ρ μ R c :=
    add_nonneg hθ (quantizationError_nonneg _ _ _ _)
  rwa [Real.mul_rpow (Real.rpow_nonneg hL ρ) (Real.rpow_nonneg hθ_sum ρ),
    ← Real.rpow_mul hL, mul_one_div_cancel hρ_pos.ne', Real.rpow_one,
    ← Real.rpow_mul hθ_sum, mul_one_div_cancel hρ_pos.ne', Real.rpow_one] at hthm

/-- **Continuous affine specialization of the ambiguity-set bound**: for an affine map
`f x = A x + b` with continuous linear map `A : E →L[ℝ] F` and arbitrary locations `c : Fin N → E`,
the ambiguity-set bound reduces to `‖A‖ * (θ + quantizationError ρ μ R c)`. -/
theorem ambiguityBall_pushforward_bound_of_affine {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E}
    (A : E →L[ℝ] F) (b : F) {μ : Measure E} (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ}
    {R : Fin N → Set E} (hR : IsMeasurablePartitionOf X R) (c : Fin N → E)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    worstCasePushforwardDist ρ X (fun x ↦ A x + b) μ (quantizedDist μ R c) θ ≤
      ‖A‖ * (θ + quantizationError ρ μ R c) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hlin : HasGlobalNormLinearization ρ X (fun x ↦ A x + b) c
      (fun _ ↦ ‖A‖ ^ ρ) (fun _ ↦ 0) := by
    refine ⟨fun _ ↦ Real.rpow_nonneg (norm_nonneg A) ρ, fun _ ↦ le_rfl, fun k x _ ↦ ?_⟩
    rw [add_zero, ← Real.mul_rpow (norm_nonneg A) (norm_nonneg _)]
    have hsub : (A x + b) - (A (c k) + b) = A (x - c k) := by rw [map_sub]; abel
    exact Real.rpow_le_rpow (norm_nonneg _) (hsub ▸ A.le_opNorm (x - c k)) hρ_pos.le
  have hthm := ambiguityBall_pushforward_bound hρ (by fun_prop) hμ hR c hlin hθ
  dsimp only at hthm
  have hN : 0 < N := pos_of_isFiniteMomentProb_isPartitionOf hμ hR.1
  have hsup : Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun _ : Fin N ↦ ‖A‖ ^ ρ) =
      ‖A‖ ^ ρ :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : Fin N ↦ ‖A‖ ^ ρ) (Finset.mem_univ ⟨0, hN⟩))
  rw [hsup] at hthm
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at hthm
  have hθ_sum : 0 ≤ θ + quantizationError ρ μ R c :=
    add_nonneg hθ (quantizationError_nonneg _ _ _ _)
  rwa [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg A) ρ) (Real.rpow_nonneg hθ_sum ρ),
    ← Real.rpow_mul (norm_nonneg A), mul_one_div_cancel hρ_pos.ne', Real.rpow_one,
    ← Real.rpow_mul hθ_sum, mul_one_div_cancel hρ_pos.ne', Real.rpow_one] at hthm

end AmbiguityPropagation

/-! ### 3. Zero-Ambiguity Case: $\theta = 0$ (Subsection 5.1, Theorem 5.2) -/

section ZeroAmbiguity

/-- Local norm-linearization certificate:
$\|f(x) - f(c_k)\|^\rho \le \alpha_k \|x - c_k\|^\rho + \beta_k$ for all $x \in \mathcal{R}_k$
with $\alpha_k, \beta_k \ge 0$. -/
def HasLocalNormLinearization {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (ρ : ℝ) {N : ℕ} (R : Fin N → Set E) (f : E → F) (c : Fin N → E) (α β : Fin N → ℝ) : Prop :=
  (∀ k, 0 ≤ α k) ∧ (∀ k, 0 ≤ β k) ∧
    ∀ k, ∀ x ∈ R k, ‖f x - f (c k)‖ ^ ρ ≤ α k * ‖x - c k‖ ^ ρ + β k

/-- Definitional characterization of `HasLocalNormLinearization`. -/
theorem hasLocalNormLinearization_def {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (ρ : ℝ) {N : ℕ} (R : Fin N → Set E) (f : E → F) (c : Fin N → E) (α β : Fin N → ℝ) :
    HasLocalNormLinearization ρ R f c α β ↔
      (∀ k, 0 ≤ α k) ∧ (∀ k, 0 ≤ β k) ∧
        ∀ k, ∀ x ∈ R k, ‖f x - f (c k)‖ ^ ρ ≤ α k * ‖x - c k‖ ^ ρ + β k :=
  Iff.rfl

/-- **Uncertainty propagation under zero ambiguity**: local norm linearizations over each partition
cell `R k` yield
$\mathbb{W}_\rho(f\#\mathbb{P}, f\#\Delta_{\bm{\mathcal{R}}, \bm{\mathcal{C}}}\#\mathbb{P})
\le \left(\sum_{k=1}^N \alpha_k \int_{\mathcal{R}_k} \|x - c_k\|^\rho d\mathbb{P}(x) +
\sum_{k=1}^N \pi^{(k)} \beta_k\right)^{1/\rho}$. -/
theorem zeroAmbiguity_pushforward_bound {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableAdd₂ E] [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E} {f : E → F} (hf : Measurable f)
    {μ : Measure E} (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) (c : Fin N → E) {α β : Fin N → ℝ}
    (hlin : HasLocalNormLinearization ρ R f c α β) :
    wassersteinDist ρ (μ.map f) ((quantizedDist μ R c).map f) ≤
      (∑ k : Fin N, α k * (∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) +
        ∑ k : Fin N, (μ (R k)).toReal * β k) ^ (1 / ρ) := by
  let _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let _ : IsFiniteMeasure μ := inferInstance
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hcoup := isCoupling_quantizeCoupling hR c hμ.compl_eq_zero
  have hrpow := ENNReal.rpow_le_rpow
    (TauCeti.wassersteinEDist_map_le_eLpNorm_of_measurable_edist
      (p := ENNReal.ofReal ρ) hcoup (measurable_edist (α := F)) hf.aemeasurable hf.aemeasurable)
    hρ_pos.le
  rw [eLpNorm_edist_map_rpow_eq hρ_pos hf (quantizeCoupling μ R c)] at hrpow
  have hlin_cost :
      ∫⁻ z : E × E, edist (f z.1) (f z.2) ^ ρ ∂(quantizeCoupling μ R c) =
        ∑ k : Fin N, ∫⁻ x in R k, edist (f x) (f (c k)) ^ ρ ∂μ := by
    rw [quantizeCoupling_def, MeasureTheory.quantizationCoupling_def, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hphi : Measurable fun x : E ↦ (x, c k) := measurable_id.prodMk measurable_const
    have hmeas_f : Measurable fun z : E × E ↦ edist (f z.1) (f z.2) ^ ρ :=
      ((measurable_edist (α := F)).comp (hf.prodMap hf)).pow_const ρ
    rw [lintegral_map hmeas_f hphi]
  rw [hlin_cost] at hrpow
  have hcell_le : ∀ k : Fin N,
      ∫⁻ x in R k, edist (f x) (f (c k)) ^ ρ ∂μ ≤
        ENNReal.ofReal (α k * (∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) + (μ (R k)).toReal * β k) := by
    intro k
    have hint_k : IntegrableOn (fun x : E ↦ ‖x - c k‖ ^ ρ) (R k) μ :=
      (integrable_norm_sub_rpow hρ hμ.hasFiniteMoment (c k)).integrableOn
    have hpt : ∀ x ∈ R k,
        edist (f x) (f (c k)) ^ ρ ≤ ENNReal.ofReal (α k * ‖x - c k‖ ^ ρ + β k) := fun x hx ↦ by
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ_pos.le]
      exact ENNReal.ofReal_le_ofReal (hlin.2.2 k x hx)
    have hmono : ∫⁻ x in R k, edist (f x) (f (c k)) ^ ρ ∂μ ≤
        ∫⁻ x in R k, ENNReal.ofReal (α k * ‖x - c k‖ ^ ρ + β k) ∂μ :=
      setLIntegral_mono_ae (by fun_prop) (ae_of_all μ fun x hx ↦ hpt x hx)
    have hint_rhs : IntegrableOn (fun x : E ↦ α k * ‖x - c k‖ ^ ρ + β k) (R k) μ :=
      (hint_k.const_mul (α k)).add (integrableOn_const (hs := measure_ne_top μ (R k)))
    have hnonneg_rhs : ∀ᵐ x ∂(μ.restrict (R k)), 0 ≤ α k * ‖x - c k‖ ^ ρ + β k :=
      ae_of_all _ fun x ↦ add_nonneg
        (mul_nonneg (hlin.1 k) (Real.rpow_nonneg (norm_nonneg _) ρ)) (hlin.2.1 k)
    have hofReal : ∫⁻ x in R k, ENNReal.ofReal (α k * ‖x - c k‖ ^ ρ + β k) ∂μ =
        ENNReal.ofReal (∫ x in R k, (α k * ‖x - c k‖ ^ ρ + β k) ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hint_rhs hnonneg_rhs).symm
    have hint_eval : ∫ x in R k, (α k * ‖x - c k‖ ^ ρ + β k) ∂μ =
        α k * (∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) + (μ (R k)).toReal * β k := by
      rw [integral_add (hint_k.const_mul (α k))
        (integrableOn_const (hs := measure_ne_top μ (R k))),
        integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def]
    exact hmono.trans_eq (hofReal.trans (congrArg ENNReal.ofReal hint_eval))
  have hsum_nonneg : ∀ k : Fin N,
      0 ≤ α k * (∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) + (μ (R k)).toReal * β k := fun k ↦
    add_nonneg (mul_nonneg (hlin.1 k)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) ρ))
      (mul_nonneg ENNReal.toReal_nonneg (hlin.2.1 k))
  have htot_le : TauCeti.wassersteinEDist (ENNReal.ofReal ρ)
      (μ.map f) ((quantizedDist μ R c).map f) ^ ρ ≤
      ENNReal.ofReal (∑ k : Fin N, α k * (∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) +
        ∑ k : Fin N, (μ (R k)).toReal * β k) := by
    refine hrpow.trans ((Finset.sum_le_sum fun k _ ↦ hcell_le k).trans_eq ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hsum_nonneg k]
    simp_rw [Finset.sum_add_distrib]
  have htot_nonneg : 0 ≤ ∑ k : Fin N, α k * (∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) +
      ∑ k : Fin N, (μ (R k)).toReal * β k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun k _ ↦ hsum_nonneg k
  have hrpow_root : TauCeti.wassersteinEDist (ENNReal.ofReal ρ)
      (μ.map f) ((quantizedDist μ R c).map f) ≤
      ENNReal.ofReal ((∑ k : Fin N, α k * (∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) +
        ∑ k : Fin N, (μ (R k)).toReal * β k) ^ (1 / ρ)) := by
    have h1 := ENNReal.rpow_le_rpow htot_le (by positivity : 0 ≤ 1 / ρ)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hρ_pos.ne', ENNReal.rpow_one] at h1
    exact h1.trans_eq (ENNReal.ofReal_rpow_of_nonneg htot_nonneg (by positivity))
  rw [wassersteinDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hrpow_root).trans_eq
    (ENNReal.toReal_ofReal (Real.rpow_nonneg htot_nonneg _))

end ZeroAmbiguity

/-! ### 4. Conservatism Under Ambiguity (Subsection 5.2 & Footnote 5) -/

section ConservatismAnalysis

private lemma hasFiniteMoment_map_of_lipschitzOn {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E} {f : E → F} (hf : Measurable f) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ‖f x - f y‖ ≤ L * ‖x - y‖) {η : Measure E}
    (hη : IsFiniteMomentProb ρ X η) :
    TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) (η.map f) := by
  let _ : IsProbabilityMeasure η := hη.isProbabilityMeasure
  let _ : IsFiniteMeasure (η.map f) := Measure.isFiniteMeasure_map η f
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hp0 : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.2 hρ_pos).ne'
  have hp_top : ENNReal.ofReal ρ ≠ ∞ := ENNReal.ofReal_ne_top
  have hX_ne : X.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    have h1 : η univ = 0 := by simpa using hη.compl_eq_zero
    exact one_ne_zero ((measure_univ (μ := η)).symm.trans h1)
  obtain ⟨x₀, hx₀⟩ := hX_ne
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp_top (f x₀) (η.map f),
    lintegral_map ((measurable_edist_right (x := f x₀)).pow_const _) hf,
    ENNReal.toReal_ofReal hρ_pos.le]
  have hae : ∀ᵐ y : E ∂η, y ∈ X := by have h := hη.compl_eq_zero; rwa [eventually_iff, mem_ae_iff]
  have hpt : ∀ᵐ y ∂η, edist (f x₀) (f y) ^ ρ ≤
      ENNReal.ofReal L ^ ρ * edist x₀ y ^ (ENNReal.ofReal ρ).toReal := by
    filter_upwards [hae] with y hy
    rw [ENNReal.toReal_ofReal hρ_pos.le, edist_dist, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ_pos.le, edist_dist, dist_eq_norm,
      ← ENNReal.mul_rpow_of_nonneg _ _ hρ_pos.le, ← ENNReal.ofReal_mul hL,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hL (norm_nonneg _)) hρ_pos.le]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (norm_nonneg _) (hLip x₀ hx₀ y hy) hρ_pos.le)
  exact ne_top_of_le_ne_top
    (hη.hasFiniteMoment.lintegral_const_mul_edist_rpow_ne_top hp0 hp_top x₀
      (ENNReal.rpow_ne_top_of_nonneg hρ_pos.le ENNReal.ofReal_ne_top))
    (lintegral_mono_ae hpt)

private lemma wassersteinEDist_map_le_mul_on {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {ρ : ℝ} (hρ : 1 ≤ ρ)
    {X : Set E} {f : E → F} (hf : Measurable f) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ‖f x - f y‖ ≤ L * ‖x - y‖) {Q μ : Measure E}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure μ] (hQX : Q Xᶜ = 0) (hμX : μ Xᶜ = 0) :
    TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (Q.map f) (μ.map f) ≤
      ENNReal.ofReal L * TauCeti.wassersteinEDist (ENNReal.ofReal ρ) Q μ := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hp0 : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.2 hρ_pos).ne'
  have hp_top : ENNReal.ofReal ρ ≠ ∞ := ENNReal.ofReal_ne_top
  suffices hpow : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (Q.map f) (μ.map f) ^ ρ ≤
      (ENNReal.ofReal L * TauCeti.wassersteinEDist (ENNReal.ofReal ρ) Q μ) ^ ρ by
    have h1 := ENNReal.rpow_le_rpow hpow (by positivity : 0 ≤ 1 / ρ)
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hρ_pos.ne',
      ENNReal.rpow_one, ENNReal.rpow_one] at h1
  have haeQ : ∀ᵐ x : E ∂Q, x ∈ X := by rwa [eventually_iff, mem_ae_iff]
  have haeμ : ∀ᵐ x : E ∂μ, x ∈ X := by rwa [eventually_iff, mem_ae_iff]
  have hcoup_le : ∀ γ : Measure (E × E), TauCeti.IsCoupling γ Q μ →
      TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (Q.map f) (μ.map f) ^ ρ ≤
        ENNReal.ofReal L ^ ρ * ∫⁻ z : E × E, edist z.1 z.2 ^ ρ ∂γ := fun γ hγ ↦ by
    have hrpow := ENNReal.rpow_le_rpow
      (TauCeti.wassersteinEDist_map_le_eLpNorm_of_measurable_edist
        (p := ENNReal.ofReal ρ) hγ (measurable_edist (α := F)) hf.aemeasurable hf.aemeasurable)
      hρ_pos.le
    rw [eLpNorm_edist_map_rpow_eq hρ_pos hf γ] at hrpow
    have hpt : ∀ᵐ z : E × E ∂γ,
        edist (f z.1) (f z.2) ^ ρ ≤ ENNReal.ofReal L ^ ρ * edist z.1 z.2 ^ ρ := by
      filter_upwards [hγ.measurePreserving_fst.quasiMeasurePreserving.ae haeQ,
        hγ.measurePreserving_snd.quasiMeasurePreserving.ae haeμ] with z hz1 hz2
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ_pos.le,
        edist_dist, dist_eq_norm, ← ENNReal.mul_rpow_of_nonneg _ _ hρ_pos.le,
        ← ENNReal.ofReal_mul hL,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hL (norm_nonneg _)) hρ_pos.le]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (norm_nonneg _) (hLip z.1 hz1 z.2 hz2) hρ_pos.le)
    exact hrpow.trans ((lintegral_mono_ae hpt).trans_eq
      (lintegral_const_mul _ (measurable_edist.pow_const ρ)))
  rw [ENNReal.mul_rpow_of_nonneg _ _ hρ_pos.le]
  have hW_rpow : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) Q μ ^ ρ =
      ⨅ (γ : Measure (E × E)) (_ : TauCeti.IsCoupling γ Q μ),
        ∫⁻ z : E × E, edist z.1 z.2 ^ ρ ∂γ := by
    have h := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp_top Q μ
    rwa [ENNReal.toReal_ofReal hρ_pos.le, TauCeti.transportCost_def] at h
  rw [hW_rpow]
  by_cases hc0 : ENNReal.ofReal L ^ ρ = 0
  · rw [hc0, zero_mul]
    simpa [hc0] using hcoup_le (Q.prod μ) (TauCeti.isCoupling_prod Q μ)
  · have hc_top : ENNReal.ofReal L ^ ρ ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hρ_pos.le ENNReal.ofReal_ne_top
    rw [mul_comm]
    exact (ENNReal.div_le_iff hc0 hc_top).1
      (le_iInf₂ fun γ hγ ↦ ENNReal.div_le_of_le_mul' (hcoup_le γ hγ))

/-- Right-continuity of `worstCasePushforwardDist ρ X f μ ν θ` as `θ ↓ 0` for measurable `f : E → F`
that is `L`-Lipschitz on `X`. -/
theorem tendsto_worstCasePushforwardDist_nhdsWithin_zero {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [StandardBorelSpace F]
    [SecondCountableTopology F] {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E} {f : E → F}
    (hf : Measurable f) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ‖f x - f y‖ ≤ L * ‖x - y‖)
    {μ ν : Measure E} (hμ : IsFiniteMomentProb ρ X μ) (hν : IsFiniteMomentProb ρ X ν) :
    Tendsto (fun θ : ℝ ↦ worstCasePushforwardDist ρ X f μ ν θ) (𝓝[≥] 0)
      (𝓝 (wassersteinDist ρ (μ.map f) (ν.map f))) := by
  let _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let _ : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map μ f
  let _ : IsFiniteMeasure (ν.map f) := Measure.isFiniteMeasure_map ν f
  have hp1 : 1 ≤ ENNReal.ofReal ρ := by simpa using ENNReal.ofReal_le_ofReal hρ
  have hμf : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) (μ.map f) :=
    hasFiniteMoment_map_of_lipschitzOn hρ hf hL hLip hμ
  have hνf : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) (ν.map f) :=
    hasFiniteMoment_map_of_lipschitzOn hρ hf hL hLip hν
  have hW_μν_fin : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (μ.map f) (ν.map f) ≠ ⊤ :=
    wassersteinEDist_ne_top_of_hasFiniteMoment hμf hνf
  have hQ_bound : ∀ θ : ℝ, ∀ Q ∈ ambiguityBall ρ X μ θ,
      TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (Q.map f) (ν.map f) ≤
        ENNReal.ofReal L * ENNReal.ofReal θ +
          TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (μ.map f) (ν.map f) := by
    intro θ Q hQ
    rcases mem_ambiguityBall_iff.1 hQ with ⟨hQP, hQX, hWQ⟩
    let _ : IsProbabilityMeasure Q := hQP
    exact (TauCeti.wassersteinEDist_triangle (X := F) measurable_edist hp1 _ _ _).trans
      ((add_le_add (wassersteinEDist_map_le_mul_on hρ hf hL hLip hQX hμ.compl_eq_zero) le_rfl).trans
        (add_le_add (mul_le_mul_of_nonneg_left hWQ zero_le) le_rfl))
  have hlower : ∀ᶠ θ : ℝ in 𝓝[≥] 0,
      wassersteinDist ρ (μ.map f) (ν.map f) ≤ worstCasePushforwardDist ρ X f μ ν θ := by
    filter_upwards [self_mem_nhdsWithin] with θ _
    have hfin : worstCasePushforwardEDist ρ X f μ ν θ ≠ ⊤ :=
      ne_top_of_le_ne_top
        (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          hW_μν_fin⟩)
        (iSup₂_le (hQ_bound θ))
    exact wassersteinDist_map_le_worstCasePushforwardDist hfin
      (self_mem_ambiguityBall ρ X μ θ hμ.compl_eq_zero)
  have hupper : ∀ᶠ θ : ℝ in 𝓝[≥] 0,
      worstCasePushforwardDist ρ X f μ ν θ ≤
        wassersteinDist ρ (μ.map f) (ν.map f) + L * θ := by
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hed_le : worstCasePushforwardEDist ρ X f μ ν θ ≤
        ENNReal.ofReal (wassersteinDist ρ (μ.map f) (ν.map f) + L * θ) := by
      refine (iSup₂_le (hQ_bound θ)).trans_eq ?_
      rw [← ofReal_wassersteinDist hW_μν_fin, ← ENNReal.ofReal_mul hL,
        ← ENNReal.ofReal_add (mul_nonneg hL hθ) (wassersteinDist_nonneg _ _ _), add_comm]
    rw [worstCasePushforwardDist_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed_le).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg (wassersteinDist_nonneg _ _ _) (mul_nonneg hL hθ)))
  have hlim_upper : Tendsto (fun θ : ℝ ↦ wassersteinDist ρ (μ.map f) (ν.map f) + L * θ)
      (𝓝[≥] 0) (𝓝 (wassersteinDist ρ (μ.map f) (ν.map f))) := by
    have h0 : Tendsto (fun θ : ℝ ↦ wassersteinDist ρ (μ.map f) (ν.map f) + L * θ)
        (𝓝 0) (𝓝 (wassersteinDist ρ (μ.map f) (ν.map f) + L * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
    simpa using h0.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upper hlower hupper

/-- At zero ambiguity radius, the extended pushforward Wasserstein distance between `μ` and
`quantizedDist μ R c` is bounded by the `(1 / ρ)`-th power of the supremum transport cost over
`worstCaseCouplingSet ρ X (quantizedDist μ R c) (quantizationError ρ μ R c)`. -/
theorem wassersteinEDist_map_le_iSup_worstCaseCouplingSet {E F : Type*}
    [NormedAddCommGroup E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E} {f : E → F} (hf : Measurable f) {μ : Measure E}
    (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) {c : Fin N → E} (hc : ∀ k, c k ∈ X) :
    TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (μ.map f) ((quantizedDist μ R c).map f) ≤
      (⨆ γ ∈ worstCaseCouplingSet ρ X (quantizedDist μ R c) (quantizationError ρ μ R c),
        ∫⁻ z : E × E, edist (f z.1) (f z.2) ^ ρ ∂γ) ^ (1 / ρ) := by
  let _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have h := worstCasePushforwardEDist_rpow_le_iSup_worstCaseCouplingSet hρ hf hμ hR hc le_rfl
  rw [worstCasePushforwardEDist_zero_eq hρ_pos f hμ.compl_eq_zero, zero_add] at h
  have h1 := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1 / ρ)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hρ_pos.ne', ENNReal.rpow_one] at h1

/-- Direct pushforward Wasserstein bound induced by the quantization coupling `quantizeCoupling`:
when `z ↦ ‖f z.1 - f z.2‖ ^ ρ` is integrable under `quantizeCoupling μ R c`,
`wassersteinDist ρ (μ.map f) ((quantizedDist μ R c).map f)` is bounded by the `(1 / ρ)`-th power
of `∫ ‖f z.1 - f z.2‖ ^ ρ d(quantizeCoupling μ R c)`. -/
theorem wassersteinDist_map_le_integral_quantizeCoupling {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E} {f : E → F} (hf : Measurable f) {μ : Measure E}
    (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) (c : Fin N → E)
    (hint : Integrable (fun z : E × E ↦ ‖f z.1 - f z.2‖ ^ ρ) (quantizeCoupling μ R c)) :
    wassersteinDist ρ (μ.map f) ((quantizedDist μ R c).map f) ≤
      (∫ z : E × E, ‖f z.1 - f z.2‖ ^ ρ ∂(quantizeCoupling μ R c)) ^ (1 / ρ) := by
  let _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let _ : IsFiniteMeasure μ := inferInstance
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hcoup := isCoupling_quantizeCoupling hR c hμ.compl_eq_zero
  have hrpow := ENNReal.rpow_le_rpow
    (TauCeti.wassersteinEDist_map_le_eLpNorm_of_measurable_edist
      (p := ENNReal.ofReal ρ) hcoup (measurable_edist (α := F)) hf.aemeasurable hf.aemeasurable)
    hρ_pos.le
  rw [eLpNorm_edist_map_rpow_eq hρ_pos hf (quantizeCoupling μ R c)] at hrpow
  have hlin_eq : ∫⁻ z : E × E, edist (f z.1) (f z.2) ^ ρ ∂(quantizeCoupling μ R c) =
      ENNReal.ofReal (∫ z : E × E, ‖f z.1 - f z.2‖ ^ ρ ∂(quantizeCoupling μ R c)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) ρ)]
    exact lintegral_congr fun z ↦ by
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ_pos.le]
  rw [hlin_eq] at hrpow
  have hnonneg : 0 ≤ ∫ z : E × E, ‖f z.1 - f z.2‖ ^ ρ ∂(quantizeCoupling μ R c) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) ρ
  have h1 := ENNReal.rpow_le_rpow hrpow (by positivity : 0 ≤ 1 / ρ)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hρ_pos.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hnonneg (by positivity)] at h1
  rw [wassersteinDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
    (ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _))

/-- The quantization coupling `quantizeCoupling` belongs to
`worstCaseCouplingSet ρ X (quantizedDist μ R c) (quantizationError ρ μ R c)`, whereas elements of
`worstCaseCouplingSet` need not have `μ` as their first marginal. -/
theorem quantizeCoupling_mem_worstCaseCouplingSet {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {ρ : ℝ} (hρ : 1 ≤ ρ)
    {X : Set E} (hX : MeasurableSet X) {μ : Measure E} (hμ : IsFiniteMomentProb ρ X μ)
    {N : ℕ} {R : Fin N → Set E} (hR : IsMeasurablePartitionOf X R) {c : Fin N → E}
    (hc : ∀ k, c k ∈ X) :
    quantizeCoupling μ R c ∈
      worstCaseCouplingSet ρ X (quantizedDist μ R c) (quantizationError ρ μ R c) := by
  let _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let _ : IsFiniteMeasure μ := inferInstance
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hcoup := isCoupling_quantizeCoupling hR c hμ.compl_eq_zero
  have hsupp : quantizeCoupling μ R c (X ×ˢ X)ᶜ = 0 := by
    have hsub : (X ×ˢ X : Set (E × E))ᶜ ⊆ (Xᶜ ×ˢ univ) ∪ (univ ×ˢ Xᶜ) := fun z hz ↦ by
      simp only [mem_compl_iff, mem_prod, not_and_or, mem_union, mem_univ, and_true, true_and]
        at hz ⊢
      exact hz
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [hcoup.measure_prod_univ hX.compl, hμ.compl_eq_zero]
    · rw [hcoup.measure_univ_prod hX.compl, quantizedDist_compl_eq_zero hR hc hμ.compl_eq_zero]
  have hlin : ∫⁻ z : E × E, edist z.1 z.2 ^ ρ ∂(quantizeCoupling μ R c) ≤
      ENNReal.ofReal (quantizationError ρ μ R c ^ ρ) := by
    rw [quantizationError_rpow_eq_sum hρ_pos μ R c,
      quantizeCoupling_def, MeasureTheory.quantizationCoupling_def, lintegral_finsetSum_measure,
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) ρ]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hphi : Measurable fun x : E ↦ (x, c k) := measurable_id.prodMk measurable_const
    rw [lintegral_map (measurable_edist.pow_const ρ) hphi,
      ofReal_integral_eq_lintegral_ofReal
        (integrable_norm_sub_rpow hρ hμ.hasFiniteMoment (c k)).integrableOn
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) ρ)]
    refine le_of_eq (setLIntegral_congr_fun (hR.2 k) fun x _ ↦ ?_)
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ_pos.le]
  exact ⟨hcoup.isProbabilityMeasure, hsupp, hcoup.snd_eq, hlin⟩

private lemma piLp2_sub_norm_rpow_eq {ρ : ℝ} (hρ : 0 < ρ)
    (x y : PiLp (ENNReal.ofReal ρ) (fun _ : Fin 2 ↦ ℝ)) :
    ‖x - y‖ ^ ρ = |x 0 - y 0| ^ ρ + |x 1 - y 1| ^ ρ := by
  have hp_pos : 0 < (ENNReal.ofReal ρ).toReal := by simpa [ENNReal.toReal_ofReal hρ.le] using hρ
  rw [PiLp.norm_eq_sum hp_pos, ENNReal.toReal_ofReal hρ.le,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) ρ),
    one_div_mul_cancel hρ.ne', Real.rpow_one, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

/-- **Strict conservatism gap at $\theta = 0$ on $(\mathbb{R}^2, \lVert \cdot \rVert_\rho)$**: for
$\mathbb{P} = \delta_{(0,0)}$, $\bm{\mathcal{R}} = \{\mathbb{R}^2\}$,
$\bm{\mathcal{C}} = \{(0, \theta_d)\}$ ($\theta_d > 0$), and $f(x_1, x_2) = (2 x_1, 0.1 x_2)$,
$\tilde{\gamma} = \delta_{((\theta_d, \theta_d), (0, \theta_d))}$ belongs to
$S_{\theta_d}(\Delta_{\bm{\mathcal{R}}, \bm{\mathcal{C}}}\#\mathbb{P})$ (with first marginal
$\delta_{(\theta_d, \theta_d)} \neq \mathbb{P}$) and yields pushforward transport cost
$2^\rho \theta_d^\rho$, strictly exceeding $\gamma^* = \delta_{((0,0), (0, \theta_d))}$'s cost
$0.1^\rho \theta_d^\rho$. -/
theorem conservatism_gap_2d_witness {ρ θ_d : ℝ} (hρ : 1 ≤ ρ) [Fact (1 ≤ ENNReal.ofReal ρ)]
    (hθ : 0 < θ_d) :
    let E := PiLp (ENNReal.ofReal ρ) (fun _ : Fin 2 ↦ ℝ)
    let p0 : E := WithLp.toLp (ENNReal.ofReal ρ) ![0, 0]
    let c0 : E := WithLp.toLp (ENNReal.ofReal ρ) ![0, θ_d]
    let p1 : E := WithLp.toLp (ENNReal.ofReal ρ) ![θ_d, θ_d]
    let μ : Measure E := Measure.dirac p0
    let R : Fin 1 → Set E := fun _ ↦ Set.univ
    let c : Fin 1 → E := fun _ ↦ c0
    let f : E → E := fun x ↦ WithLp.toLp (ENNReal.ofReal ρ) ![2 * x 0, (1 / 10 : ℝ) * x 1]
    let γ_tilde : Measure (E × E) := Measure.dirac (p1, c0)
    quantizeCoupling μ R c ∈ worstCaseCouplingSet ρ Set.univ (quantizedDist μ R c) θ_d ∧
    γ_tilde ∈ worstCaseCouplingSet ρ Set.univ (quantizedDist μ R c) θ_d ∧
    γ_tilde.fst ≠ μ ∧
    ∫ z : E × E, ‖f z.1 - f z.2‖ ^ ρ ∂(quantizeCoupling μ R c) = (1 / 10 : ℝ) ^ ρ * θ_d ^ ρ ∧
    ∫ z : E × E, ‖f z.1 - f z.2‖ ^ ρ ∂γ_tilde = (2 : ℝ) ^ ρ * θ_d ^ ρ ∧
    ∫ z : E × E, ‖f z.1 - f z.2‖ ^ ρ ∂(quantizeCoupling μ R c) <
      ∫ z : E × E, ‖f z.1 - f z.2‖ ^ ρ ∂γ_tilde := by
  intro E p0 c0 p1 μ R c f γ_tilde
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hμ_prob : IsFiniteMomentProb ρ Set.univ μ :=
    ⟨Measure.dirac.isProbabilityMeasure, by simp, TauCeti.hasFiniteMoment_dirac _ _⟩
  have hR_part : IsMeasurablePartitionOf Set.univ R :=
    ⟨⟨fun _ _ _ ↦ trivial, by ext x; simp [R], fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩,
      fun _ ↦ MeasurableSet.univ⟩
  have hq_eq : quantizedDist μ R c = Measure.dirac c0 := by
    rw [quantizedDist_eq_sum_dirac hR_part c hμ_prob.compl_eq_zero]; simp [R, c]
  have hstar_eq : quantizeCoupling μ R c = Measure.dirac (p0, c0) := by
    rw [quantizeCoupling_def, MeasureTheory.quantizationCoupling_def]; simp [R, c, μ]
  have hnorm_p0_c0 : ‖p0 - c0‖ ^ ρ = θ_d ^ ρ := by
    rw [piLp2_sub_norm_rpow_eq hρ_pos]
    simp [p0, c0, Real.zero_rpow hρ_pos.ne', abs_of_pos hθ]
  have hnorm_p1_c0 : ‖p1 - c0‖ ^ ρ = θ_d ^ ρ := by
    rw [piLp2_sub_norm_rpow_eq hρ_pos]
    simp [p1, c0, Real.zero_rpow hρ_pos.ne', abs_of_pos hθ]
  have herr_eq : quantizationError ρ μ R c = θ_d := by
    rw [quantizationError_def]
    simp only [R, c, μ, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      setIntegral_univ, integral_dirac, hnorm_p0_c0]
    rw [← Real.rpow_mul hθ.le, mul_one_div_cancel hρ_pos.ne', Real.rpow_one]
  have hstar_mem :
      quantizeCoupling μ R c ∈ worstCaseCouplingSet ρ Set.univ (quantizedDist μ R c) θ_d := by
    have hmem := quantizeCoupling_mem_worstCaseCouplingSet hρ MeasurableSet.univ hμ_prob hR_part
      (c := c) (fun _ ↦ trivial)
    rwa [herr_eq] at hmem
  have htilde_mem :
      γ_tilde ∈ worstCaseCouplingSet ρ Set.univ (quantizedDist μ R c) θ_d := by
    refine ⟨Measure.dirac.isProbabilityMeasure, by simp, ?_, ?_⟩
    · change (Measure.dirac (p1, c0)).map Prod.snd = quantizedDist μ R c
      rw [Measure.map_dirac' measurable_snd, hq_eq]
    · rw [lintegral_dirac' _ (measurable_edist.pow_const ρ), edist_dist, dist_eq_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ_pos.le, hnorm_p1_c0]
  have hfst_ne : γ_tilde.fst ≠ μ := by
    have hfst : γ_tilde.fst = Measure.dirac p1 := by
      change (Measure.dirac (p1, c0)).map Prod.fst = Measure.dirac p1
      rw [Measure.map_dirac' measurable_fst]
    rw [hfst]
    intro heq
    have hne : p0 ≠ p1 := fun h ↦ by
      have h1 := congrArg (fun v : E ↦ v 0) h
      simp only [p0, p1, Matrix.cons_val_zero] at h1; linarith
    have hdir0 : (Measure.dirac p1) {p0} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton p0)]; simp [hne.symm]
    have hdir1 : μ {p0} = 1 := by simp [μ]
    rw [← heq, hdir0] at hdir1
    exact one_ne_zero hdir1.symm
  have hint_star :
      ∫ z : E × E, ‖f z.1 - f z.2‖ ^ ρ ∂(quantizeCoupling μ R c) = (1 / 10 : ℝ) ^ ρ * θ_d ^ ρ := by
    rw [hstar_eq, integral_dirac, piLp2_sub_norm_rpow_eq hρ_pos]
    have h0 : |f p0 0 - f c0 0| ^ ρ = 0 := by
      simp [f, p0, c0, Real.zero_rpow hρ_pos.ne']
    have h1 : |f p0 1 - f c0 1| = (1 / 10 : ℝ) * θ_d := by
      have hval : f p0 1 - f c0 1 = -((1 / 10 : ℝ) * θ_d) := by
        simp only [f, p0, c0, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
      rw [hval, abs_neg, abs_of_pos (by positivity)]
    rw [h0, zero_add, h1, Real.mul_rpow (by positivity) hθ.le]
  have hint_tilde :
      ∫ z : E × E, ‖f z.1 - f z.2‖ ^ ρ ∂γ_tilde = (2 : ℝ) ^ ρ * θ_d ^ ρ := by
    rw [integral_dirac, piLp2_sub_norm_rpow_eq hρ_pos]
    have h0 : |f p1 0 - f c0 0| = 2 * θ_d := by
      have hval : f p1 0 - f c0 0 = 2 * θ_d := by
        simp only [f, p1, c0, Matrix.cons_val_zero]; ring
      rw [hval, abs_of_pos (by positivity)]
    have h1 : |f p1 1 - f c0 1| ^ ρ = 0 := by
      simp [f, p1, c0, Real.zero_rpow hρ_pos.ne']
    rw [h1, add_zero, h0, Real.mul_rpow (by positivity) hθ.le]
  have hlt : ∫ z : E × E, ‖f z.1 - f z.2‖ ^ ρ ∂(quantizeCoupling μ R c) <
      ∫ z : E × E, ‖f z.1 - f z.2‖ ^ ρ ∂γ_tilde := by
    rw [hint_star, hint_tilde]
    exact mul_lt_mul_of_pos_right
      (Real.rpow_lt_rpow (by positivity) (by norm_num) hρ_pos) (Real.rpow_pos_of_pos hθ ρ)
  exact ⟨hstar_mem, htilde_mem, hfst_ne, hint_star, hint_tilde, hlt⟩

end ConservatismAnalysis

end Papers.arxiv_2506_08689
