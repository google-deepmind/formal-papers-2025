module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifan Wang, Georgios Pantazis, Sergio
   Grammatico, Michael M. Zavlanos, Karl H. Johansson, "Wasserstein Distributionally Robust Nash
   Equilibrium Seeking with Heterogeneous Data: A Lagrangian Approach", arXiv:2511.14048,
   https://arxiv.org/abs/2511.14048. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ConcaveGame
public import PaperLib.Optimization.WassersteinDRO.Duality
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Heterogeneous Wasserstein Distributionally Robust Games

This module formalizes the primal problem formulation in Section 2 of Zifan Wang, Georgios
Pantazis, Sergio Grammatico, Michael M. Zavlanos, and Karl H. Johansson, *Wasserstein
Distributionally Robust Nash Equilibrium Seeking with Heterogeneous Data: A Lagrangian Approach*
(`arXiv:2511.14048v2`), in Lean with standard axioms (see `DualSaddleGame` for the $\ell^1$
Kantorovich–Rubinstein dual saddle game):

1. **Multi-agent decision and empirical uncertainty carriers**: individual decisions
   `DecisionVec n`, joint profiles `JointDecision N n` in the $\ell^2$ direct sum `PiLp 2`,
   unilateral updates `updateDecision`, product feasible sets `jointStrategySet`, individual
   empirical distributions `empiricalDist`, and total sample counts `totalSamples`.
2. **Wasserstein ambiguity sets and distributionally robust Nash equilibria**: optimal-transport
   cost `otDiscrepancy`, power-order $p$-Wasserstein cost distance `wassersteinCostDist`, Borel
   probability ambiguity balls `wassersteinAmbiguitySet`, extended-real worst-case expectations
   `worstCaseCostEReal`, and distributionally robust Nash equilibria `IsWassersteinDRNE`.

## Main declarations

- `Papers.arxiv_2511_14048.DecisionVec`, `Papers.arxiv_2511_14048.JointDecision`,
  `Papers.arxiv_2511_14048.UncertaintyVec`, `Papers.arxiv_2511_14048.updateDecision`,
  `Papers.arxiv_2511_14048.jointStrategySet`, `Papers.arxiv_2511_14048.empiricalDist`,
  `Papers.arxiv_2511_14048.totalSamples`.
- `Papers.arxiv_2511_14048.otDiscrepancy`, `Papers.arxiv_2511_14048.wassersteinCostDist`,
  `Papers.arxiv_2511_14048.wassersteinAmbiguitySet`,
  `Papers.arxiv_2511_14048.worstCaseCostEReal`, `Papers.arxiv_2511_14048.IsWassersteinDRNE`,
  `Papers.arxiv_2511_14048.isWassersteinDRNE_iff_sSup`.

## Source correspondence

Source file: `ifacconf.tex` (`\label{sec:1_problem}`, lines
132–186, 225):

- Empirical distribution, Wasserstein distance, ambiguity set, total sample count, and game
  `\label{DRGNEP}`: `empiricalDist`, `totalSamples`, `otDiscrepancy`, `wassersteinCostDist`,
  `wassersteinAmbiguitySet`.
- `\label{def:DRNE}` and `\label{DRNE_def}`: `worstCaseCostEReal`, `IsWassersteinDRNE`,
  `isWassersteinDRNE_iff_sSup`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2511_14048

/-! ### 1. Multi-Agent Decision Profiles, Strategy Sets, and Empirical Distributions -/

/-- Individual decision space $\mathbb{R}^n$ of a single agent, modeled as
`EuclideanSpace ℝ (Fin n)`. -/
abbrev DecisionVec (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Joint decision profile space $\prod_{i=1}^N \mathbb{R}^n$ of $N$ agents equipped with the
$\ell^2$ product inner product structure `PiLp 2`. -/
abbrev JointDecision (N n : ℕ) : Type := PiLp 2 (fun _ : Fin N ↦ DecisionVec n)

/-- Individual uncertainty realization space $\mathbb{R}^m$, modeled as
`EuclideanSpace ℝ (Fin m)`. -/
abbrev UncertaintyVec (m : ℕ) : Type := EuclideanSpace ℝ (Fin m)

/-- Unilateral profile update $(x_i', x_{-i})$ replacing player `i`'s decision in `x` by `x_i`. -/
def updateDecision {N n : ℕ} (x : JointDecision N n) (i : Fin N) (x_i : DecisionVec n) :
    JointDecision N n :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp x) i x_i)

/-- Definitional unfolding of `updateDecision`. -/
theorem updateDecision_def {N n : ℕ} (x : JointDecision N n) (i : Fin N) (x_i : DecisionVec n) :
    updateDecision x i x_i = WithLp.toLp 2 (Function.update (WithLp.ofLp x) i x_i) :=
  rfl

@[simp, grind =]
theorem ofLp_updateDecision {N n : ℕ} (x : JointDecision N n) (i : Fin N) (x_i : DecisionVec n) :
    WithLp.ofLp (updateDecision x i x_i) = Function.update (WithLp.ofLp x) i x_i :=
  rfl

@[simp, grind =]
theorem updateDecision_self {N n : ℕ} (x : JointDecision N n) (i : Fin N) (x_i : DecisionVec n) :
    updateDecision x i x_i i = x_i := by
  change Function.update (WithLp.ofLp x) i x_i i = x_i
  exact Function.update_self i x_i (WithLp.ofLp x)

@[simp, grind =]
theorem updateDecision_ne {N n : ℕ} (x : JointDecision N n) {i j : Fin N} (x_i : DecisionVec n)
    (hij : j ≠ i) :
    updateDecision x i x_i j = x j := by
  change Function.update (WithLp.ofLp x) i x_i j = WithLp.ofLp x j
  exact Function.update_of_ne hij x_i (WithLp.ofLp x)

@[simp, grind =]
theorem updateDecision_eq_self {N n : ℕ} (x : JointDecision N n) (i : Fin N) :
    updateDecision x i (x i) = x := by
  ext j
  by_cases hji : j = i
  · subst hji; simp only [updateDecision_self]
  · simp only [updateDecision_ne _ _ hji]

@[simp, grind =]
theorem updateDecision_updateDecision {N n : ℕ} (x : JointDecision N n) (i : Fin N)
    (y_i z_i : DecisionVec n) :
    updateDecision (updateDecision x i y_i) i z_i = updateDecision x i z_i := by
  ext j
  by_cases hji : j = i
  · subst hji; simp only [updateDecision_self]
  · simp only [updateDecision_ne _ _ hji]

/-- The $\ell^2$ norm of the difference of two unilateral updates at coordinate `i` equals the
norm of the difference of the updated components. -/
@[simp, grind =]
theorem norm_updateDecision_sub_updateDecision {N n : ℕ} (x : JointDecision N n) (i : Fin N)
    (y_i z_i : DecisionVec n) :
    ‖updateDecision x i y_i - updateDecision x i z_i‖ = ‖y_i - z_i‖ := by
  have hsq : ‖updateDecision x i y_i - updateDecision x i z_i‖ ^ 2 = ‖y_i - z_i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
    · simp only [PiLp.sub_apply, updateDecision_self]
    · intro j _ hji
      simp only [PiLp.sub_apply, updateDecision_ne _ _ hji, sub_self, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Product joint strategy set $X = \prod_{i=1}^N X_i$ inside `JointDecision N n`. -/
def jointStrategySet {N n : ℕ} (X : Fin N → Set (DecisionVec n)) : Set (JointDecision N n) :=
  GameTheory.piLpStrategySet X

/-- Definitional unfolding of `jointStrategySet`. -/
theorem jointStrategySet_def {N n : ℕ} (X : Fin N → Set (DecisionVec n)) :
    jointStrategySet X = GameTheory.piLpStrategySet X :=
  rfl

@[simp, grind =]
theorem mem_jointStrategySet_iff {N n : ℕ} {X : Fin N → Set (DecisionVec n)}
    {x : JointDecision N n} :
    x ∈ jointStrategySet X ↔ ∀ i, x i ∈ X i := by
  rw [jointStrategySet_def, GameTheory.mem_piLpStrategySet_iff]

/-- Updating player `i`'s decision in a feasible profile `x ∈ jointStrategySet X` to `x_i ∈ X i`
preserves joint feasibility. -/
theorem updateDecision_mem_jointStrategySet {N n : ℕ} {X : Fin N → Set (DecisionVec n)}
    {x : JointDecision N n} (hx : x ∈ jointStrategySet X) {i : Fin N} {x_i : DecisionVec n}
    (hxi : x_i ∈ X i) :
    updateDecision x i x_i ∈ jointStrategySet X := by
  rw [mem_jointStrategySet_iff] at hx ⊢
  intro j
  by_cases hji : j = i
  · subst hji; simpa only [updateDecision_self] using hxi
  · simpa only [updateDecision_ne _ _ hji] using hx j

/-- Nonemptiness of `jointStrategySet X` when every individual strategy set `X i` is nonempty. -/
theorem nonempty_jointStrategySet {N n : ℕ} {X : Fin N → Set (DecisionVec n)}
    (hne : ∀ i, (X i).Nonempty) :
    (jointStrategySet X).Nonempty :=
  GameTheory.nonempty_piLpStrategySet hne

/-- Convexity of `jointStrategySet X` when every individual strategy set `X i` is convex. -/
theorem convex_jointStrategySet {N n : ℕ} {X : Fin N → Set (DecisionVec n)}
    (hconv : ∀ i, Convex ℝ (X i)) :
    Convex ℝ (jointStrategySet X) :=
  GameTheory.convex_piLpStrategySet hconv

/-- Closedness of `jointStrategySet X` when every individual strategy set `X i` is closed. -/
theorem isClosed_jointStrategySet {N n : ℕ} {X : Fin N → Set (DecisionVec n)}
    (hclosed : ∀ i, IsClosed (X i)) :
    IsClosed (jointStrategySet X) :=
  GameTheory.isClosed_piLpStrategySet hclosed

/-- Completeness of `jointStrategySet X` when every individual strategy set `X i` is closed. -/
theorem isComplete_jointStrategySet {N n : ℕ} {X : Fin N → Set (DecisionVec n)}
    (hclosed : ∀ i, IsClosed (X i)) :
    IsComplete (jointStrategySet X) :=
  GameTheory.isComplete_piLpStrategySet hclosed

/-- Compactness of `jointStrategySet X` when every individual strategy set `X i` is compact. -/
theorem isCompact_jointStrategySet {N n : ℕ} {X : Fin N → Set (DecisionVec n)}
    (hcomp : ∀ i, IsCompact (X i)) :
    IsCompact (jointStrategySet X) :=
  GameTheory.isCompact_piLpStrategySet hcomp

/-- Agent `i`'s empirical distribution $\hat{\mathbb{P}}_{K_i} = \frac{1}{K_i} \sum_{k=1}^{K_i}
\delta_{\xi_i^{(k)}}$ constructed from `K i` samples `ξSample i`. -/
def empiricalDist {N m : ℕ} {K : Fin N → ℕ} (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (i : Fin N) : Measure (UncertaintyVec m) :=
  MeasureTheory.uniformProbMeasure (ξSample i)

/-- Definitional unfolding of `empiricalDist`. -/
theorem empiricalDist_def {N m : ℕ} {K : Fin N → ℕ}
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) (i : Fin N) :
    empiricalDist ξSample i = MeasureTheory.uniformProbMeasure (ξSample i) :=
  rfl

/-- Representation of `empiricalDist` as a `finiteProbMeasure` with uniform weights
`(K i : ℝ)⁻¹`. -/
theorem empiricalDist_eq_finiteProbMeasure {N m : ℕ} {K : Fin N → ℕ}
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) (i : Fin N) :
    empiricalDist ξSample i =
      MeasureTheory.finiteProbMeasure (ξSample i) (fun _ ↦ (K i : ℝ)⁻¹) := by
  rw [empiricalDist_def, MeasureTheory.uniformProbMeasure_def, Fintype.card_fin]

@[simp, grind =]
theorem empiricalDist_apply {N m : ℕ} {K : Fin N → ℕ}
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) (i : Fin N)
    (s : Set (UncertaintyVec m)) :
    empiricalDist ξSample i s =
      ∑ k : Fin (K i), ENNReal.ofReal (K i : ℝ)⁻¹ * s.indicator 1 (ξSample i k) := by
  rw [empiricalDist_eq_finiteProbMeasure,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]

/-- Every `empiricalDist` is a finite measure. -/
instance instIsFiniteMeasureEmpiricalDist {N m : ℕ} {K : Fin N → ℕ}
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) (i : Fin N) :
    IsFiniteMeasure (empiricalDist ξSample i) := by
  rw [empiricalDist_def]
  infer_instance

/-- When `0 < K i`, the uniform vector `(K i : ℝ)⁻¹` on `Fin (K i)` is a valid weight vector. -/
theorem isWeightVec_empirical {K_i : ℕ} (hK : 0 < K_i) :
    MeasureTheory.IsWeightVec (fun _ : Fin K_i ↦ (K_i : ℝ)⁻¹) := by
  have : Nonempty (Fin K_i) := Fin.pos_iff_nonempty.mp hK
  simpa only [Fintype.card_fin] using (MeasureTheory.isWeightVec_uniform (ι := Fin K_i))

/-- When agent `i` has at least one sample (`0 < K i`), `empiricalDist ξSample i` is a Borel
probability measure. -/
theorem isProbabilityMeasure_empiricalDist {N m : ℕ} {K : Fin N → ℕ}
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) {i : Fin N} (hK : 0 < K i) :
    IsProbabilityMeasure (empiricalDist ξSample i) := by
  have : Nonempty (Fin (K i)) := Fin.pos_iff_nonempty.mp hK
  rw [empiricalDist_def]
  exact MeasureTheory.isProbabilityMeasure_uniformProbMeasure (ξSample i)

/-- Every vector-valued function is integrable against `empiricalDist`. -/
@[simp, fun_prop]
theorem integrable_empiricalDist {N m : ℕ} {K : Fin N → ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) (i : Fin N)
    (g : UncertaintyVec m → E) :
    Integrable g (empiricalDist ξSample i) := by
  rw [empiricalDist_eq_finiteProbMeasure]
  exact MeasureTheory.integrable_finiteProbMeasure _ _ g

/-- Bochner expectation against `empiricalDist` reduces to the sample average
`(K i : ℝ)⁻¹ • ∑ k, g (ξSample i k)`. -/
@[simp, grind =]
theorem integral_empiricalDist {N m : ℕ} {K : Fin N → ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) (i : Fin N)
    (g : UncertaintyVec m → E) :
    ∫ ξ, g ξ ∂empiricalDist ξSample i = (K i : ℝ)⁻¹ • ∑ k : Fin (K i), g (ξSample i k) := by
  rw [empiricalDist_def, MeasureTheory.integral_uniformProbMeasure, Fintype.card_fin]

/-- If all samples `ξSample i k` lie in `Ξ_i`, then `empiricalDist ξSample i` assigns zero mass to
`Ξ_iᶜ`. -/
theorem empiricalDist_compl_eq_zero {N m : ℕ} {K : Fin N → ℕ}
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) {i : Fin N}
    {Ξ_i : Set (UncertaintyVec m)} (hξ : ∀ k, ξSample i k ∈ Ξ_i) :
    empiricalDist ξSample i Ξ_iᶜ = 0 := by
  rw [empiricalDist_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp [Set.indicator_of_notMem, hξ k]

/-- Almost-everywhere membership of `empiricalDist ξSample i` in the finite sample image. -/
theorem empiricalDist_ae_mem_range {N m : ℕ} {K : Fin N → ℕ}
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) (i : Fin N) :
    ∀ᵐ ξ ∂empiricalDist ξSample i, ∃ k : Fin (K i), ξSample i k = ξ := by
  classical
  rw [empiricalDist_eq_finiteProbMeasure]
  filter_upwards [MeasureTheory.finiteProbMeasure_ae_mem_image (ξSample i)
    (fun _ ↦ (K i : ℝ)⁻¹)] with ξ hξ
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hξ
  exact ⟨k, hk⟩

/-- Total sample count $K = \sum_{i=1}^N K_i$ across all agents. -/
def totalSamples {N : ℕ} (K : Fin N → ℕ) : ℕ :=
  ∑ i : Fin N, K i

/-- Definitional unfolding of `totalSamples`. -/
theorem totalSamples_def {N : ℕ} (K : Fin N → ℕ) :
    totalSamples K = ∑ i : Fin N, K i :=
  rfl

@[simp, grind =]
theorem totalSamples_apply {N : ℕ} (K : Fin N → ℕ) :
    totalSamples K = ∑ i : Fin N, K i :=
  rfl

/-! ### 2. Wasserstein Ambiguity Sets, Primal DRNE, and Dual Saddle Reformulation -/

/-- Optimal-transport discrepancy $\inf_{\pi \in \Pi(Q_1, Q_2)} \int c(\xi, \zeta)\,\mathrm{d}\pi$
on `UncertaintyVec m` valued in `ℝ≥0∞`. -/
def otDiscrepancy {m : ℕ} (c : UncertaintyVec m → UncertaintyVec m → ℝ)
    (Q₁ Q₂ : Measure (UncertaintyVec m)) : ℝ≥0∞ :=
  TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z.1 z.2)) Q₁ Q₂

/-- Definitional unfolding of `otDiscrepancy`. -/
theorem otDiscrepancy_def {m : ℕ} (c : UncertaintyVec m → UncertaintyVec m → ℝ)
    (Q₁ Q₂ : Measure (UncertaintyVec m)) :
    otDiscrepancy c Q₁ Q₂ = TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z.1 z.2)) Q₁ Q₂ :=
  rfl

@[simp, grind =]
theorem otDiscrepancy_apply {m : ℕ} (c : UncertaintyVec m → UncertaintyVec m → ℝ)
    (Q₁ Q₂ : Measure (UncertaintyVec m)) :
    otDiscrepancy c Q₁ Q₂ = TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z.1 z.2)) Q₁ Q₂ :=
  rfl

/-- Symmetry of `otDiscrepancy` under a symmetric ground cost `c`. -/
theorem otDiscrepancy_comm {m : ℕ} {c : UncertaintyVec m → UncertaintyVec m → ℝ}
    (hsymm : ∀ x y, c x y = c y x) (Q₁ Q₂ : Measure (UncertaintyVec m)) :
    otDiscrepancy c Q₁ Q₂ = otDiscrepancy c Q₂ Q₁ := by
  rw [otDiscrepancy_def, otDiscrepancy_def]
  exact TauCeti.transportCost_comm (fun x y ↦ by simp only [hsymm x y]) Q₁ Q₂

/-- Vanishing of `otDiscrepancy c Q Q` for any probability measure `Q` when `c` is measurable and
vanishes on the diagonal. -/
theorem otDiscrepancy_self {m : ℕ} {c : UncertaintyVec m → UncertaintyVec m → ℝ}
    (hc : Measurable (Function.uncurry c)) (hc0 : ∀ x, c x x = 0)
    (Q : Measure (UncertaintyVec m)) [IsProbabilityMeasure Q] :
    otDiscrepancy c Q Q = 0 := by
  have hmem := Optimization.self_mem_transportAmbiguityBall
    (c := fun z : UncertaintyVec m × UncertaintyVec m ↦ ENNReal.ofReal (c z.1 z.2))
    (ENNReal.continuous_ofReal.measurable.comp hc)
    (fun x ↦ by simp [hc0 x]) Set.univ Q (by simp) 0
  rw [Optimization.mem_transportAmbiguityBall_iff, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hmem
  exact hmem.2.2

/-- Power-order $p$-Wasserstein cost distance $\left(\inf_{\pi \in \Pi(Q_1, Q_2)}
\int c(\xi, \zeta)^p\,\mathrm{d}\pi\right)^{1/p}$ on `UncertaintyVec m`. -/
def wassersteinCostDist {m : ℕ} (c : UncertaintyVec m → UncertaintyVec m → ℝ) (p : ℝ)
    (Q₁ Q₂ : Measure (UncertaintyVec m)) : ℝ≥0∞ :=
  (TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z.1 z.2 ^ p)) Q₁ Q₂) ^ (1 / p)

/-- Definitional unfolding of `wassersteinCostDist`. -/
theorem wassersteinCostDist_def {m : ℕ} (c : UncertaintyVec m → UncertaintyVec m → ℝ) (p : ℝ)
    (Q₁ Q₂ : Measure (UncertaintyVec m)) :
    wassersteinCostDist c p Q₁ Q₂ =
      (TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z.1 z.2 ^ p)) Q₁ Q₂) ^ (1 / p) :=
  rfl

@[simp, grind =]
theorem wassersteinCostDist_apply {m : ℕ} (c : UncertaintyVec m → UncertaintyVec m → ℝ) (p : ℝ)
    (Q₁ Q₂ : Measure (UncertaintyVec m)) :
    wassersteinCostDist c p Q₁ Q₂ =
      (TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z.1 z.2 ^ p)) Q₁ Q₂) ^ (1 / p) :=
  rfl

/-- At exponent `p = 1`, `wassersteinCostDist c 1` coincides identically with `otDiscrepancy c`. -/
@[grind =]
theorem wassersteinCostDist_one {m : ℕ} (c : UncertaintyVec m → UncertaintyVec m → ℝ)
    (Q₁ Q₂ : Measure (UncertaintyVec m)) :
    wassersteinCostDist c 1 Q₁ Q₂ = otDiscrepancy c Q₁ Q₂ := by
  simp only [wassersteinCostDist_def, otDiscrepancy_def, Real.rpow_one, div_one, ENNReal.rpow_one]

/-- Symmetry of `wassersteinCostDist` under a symmetric ground cost `c`. -/
theorem wassersteinCostDist_comm {m : ℕ} {c : UncertaintyVec m → UncertaintyVec m → ℝ}
    (hsymm : ∀ x y, c x y = c y x) (p : ℝ) (Q₁ Q₂ : Measure (UncertaintyVec m)) :
    wassersteinCostDist c p Q₁ Q₂ = wassersteinCostDist c p Q₂ Q₁ := by
  rw [wassersteinCostDist_def, wassersteinCostDist_def,
    TauCeti.transportCost_comm (fun x y ↦ by simp only [hsymm x y]) Q₁ Q₂]

/-- Vanishing of `wassersteinCostDist c p Q Q` for `0 < p` and any probability measure `Q` when
`c` is measurable and vanishes on the diagonal. -/
theorem wassersteinCostDist_self {m : ℕ} {c : UncertaintyVec m → UncertaintyVec m → ℝ}
    (hc : Measurable (Function.uncurry c)) (hc0 : ∀ x, c x x = 0) {p : ℝ} (hp : 0 < p)
    (Q : Measure (UncertaintyVec m)) [IsProbabilityMeasure Q] :
    wassersteinCostDist c p Q Q = 0 := by
  have hc_p : Measurable (Function.uncurry fun x y ↦ c x y ^ p) :=
    hc.pow_const p
  have h0 : otDiscrepancy (fun x y ↦ c x y ^ p) Q Q = 0 :=
    otDiscrepancy_self hc_p (fun x ↦ by rw [hc0 x, Real.zero_rpow hp.ne']) Q
  rw [otDiscrepancy_def] at h0
  rw [wassersteinCostDist_def, h0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]

/-- Bridge between `wassersteinCostDist` for the Euclidean metric `dist` (`0 < p`) and
`TauCeti.wassersteinEDist (ENNReal.ofReal p)`. -/
theorem wassersteinCostDist_dist_eq_wassersteinEDist {m : ℕ} {p : ℝ} (hp : 0 < p)
    (Q₁ Q₂ : Measure (UncertaintyVec m)) :
    wassersteinCostDist dist p Q₁ Q₂ = TauCeti.wassersteinEDist (ENNReal.ofReal p) Q₁ Q₂ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [TauCeti.wassersteinEDist_eq_transportCost_rpow measurable_edist hp0 hptop Q₁ Q₂,
    ENNReal.toReal_ofReal hp.le, wassersteinCostDist_def, one_div]
  congr 2
  funext z
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]

/-- Same bridge written with the norm ground cost `fun x y ↦ ‖x - y‖` (`0 < p`). -/
theorem wassersteinCostDist_norm_sub_eq_wassersteinEDist {m : ℕ} {p : ℝ} (hp : 0 < p)
    (Q₁ Q₂ : Measure (UncertaintyVec m)) :
    wassersteinCostDist (fun x y ↦ ‖x - y‖) p Q₁ Q₂ =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) Q₁ Q₂ := by
  have hdist : (fun x y : UncertaintyVec m ↦ ‖x - y‖) = dist := by
    funext x y; exact (dist_eq_norm x y).symm
  rw [hdist, wassersteinCostDist_dist_eq_wassersteinEDist hp]

/-- Agent `i`'s $p$-Wasserstein ambiguity ball $\mathcal{P}_i = \{Q \in \mathcal{M}(\Xi_i) :
W_p(Q, \hat{P}) \le \varepsilon_i\}$ of Borel probability measures supported on `Ξ_i`. -/
def wassersteinAmbiguitySet {m : ℕ} (c : UncertaintyVec m → UncertaintyVec m → ℝ) (p : ℝ)
    (Ξ_i : Set (UncertaintyVec m)) (P_hat : Measure (UncertaintyVec m)) (ε_i : ℝ) :
    Set (Measure (UncertaintyVec m)) :=
  {Q | IsProbabilityMeasure Q ∧ Q Ξ_iᶜ = 0 ∧ wassersteinCostDist c p Q P_hat ≤ ENNReal.ofReal ε_i}

/-- Definitional unfolding of `wassersteinAmbiguitySet`. -/
theorem wassersteinAmbiguitySet_def {m : ℕ} (c : UncertaintyVec m → UncertaintyVec m → ℝ) (p : ℝ)
    (Ξ_i : Set (UncertaintyVec m)) (P_hat : Measure (UncertaintyVec m)) (ε_i : ℝ) :
    wassersteinAmbiguitySet c p Ξ_i P_hat ε_i =
      {Q | IsProbabilityMeasure Q ∧ Q Ξ_iᶜ = 0 ∧
        wassersteinCostDist c p Q P_hat ≤ ENNReal.ofReal ε_i} :=
  rfl

@[simp, grind =]
theorem mem_wassersteinAmbiguitySet_iff {m : ℕ} {c : UncertaintyVec m → UncertaintyVec m → ℝ}
    {p : ℝ} {Ξ_i : Set (UncertaintyVec m)} {P_hat : Measure (UncertaintyVec m)} {ε_i : ℝ}
    {Q : Measure (UncertaintyVec m)} :
    Q ∈ wassersteinAmbiguitySet c p Ξ_i P_hat ε_i ↔
      IsProbabilityMeasure Q ∧ Q Ξ_iᶜ = 0 ∧
        wassersteinCostDist c p Q P_hat ≤ ENNReal.ofReal ε_i :=
  Iff.rfl

/-- Any probability measure `P_hat` supported on `Ξ_i` lies in its own ambiguity set whenever
`0 < p` and `c` is measurable with zero diagonal. -/
theorem mem_wassersteinAmbiguitySet_self {m : ℕ} {c : UncertaintyVec m → UncertaintyVec m → ℝ}
    (hc : Measurable (Function.uncurry c)) (hc0 : ∀ x, c x x = 0) {p : ℝ} (hp : 0 < p)
    {Ξ_i : Set (UncertaintyVec m)} (P_hat : Measure (UncertaintyVec m)) [IsProbabilityMeasure P_hat]
    (hsupp : P_hat Ξ_iᶜ = 0) (ε_i : ℝ) :
    P_hat ∈ wassersteinAmbiguitySet c p Ξ_i P_hat ε_i :=
  ⟨inferInstance, hsupp, (wassersteinCostDist_self hc hc0 hp P_hat).trans_le zero_le⟩

/-- Exact equivalence between `wassersteinAmbiguitySet` for `c x y = ‖x - y‖` at `p = 1` and
`ChanceConstrained.wassersteinAmbiguityBall 1`. -/
theorem wassersteinAmbiguitySet_norm_sub_one_eq_ball {m : ℕ} (Ξ_i : Set (UncertaintyVec m))
    (P_hat : Measure (UncertaintyVec m)) (ε_i : ℝ) :
    wassersteinAmbiguitySet (fun x y ↦ ‖x - y‖) 1 Ξ_i P_hat ε_i =
      ChanceConstrained.wassersteinAmbiguityBall 1 Ξ_i P_hat ε_i := by
  ext Q
  simp only [mem_wassersteinAmbiguitySet_iff, ChanceConstrained.mem_wassersteinAmbiguityBall_iff,
    wassersteinCostDist_norm_sub_eq_wassersteinEDist zero_lt_one, ENNReal.ofReal_one]

/-- Exact equivalence between `wassersteinAmbiguitySet dist 1` and
`ChanceConstrained.wassersteinAmbiguityBall 1`. -/
theorem wassersteinAmbiguitySet_dist_one_eq_ball {m : ℕ} (Ξ_i : Set (UncertaintyVec m))
    (P_hat : Measure (UncertaintyVec m)) (ε_i : ℝ) :
    wassersteinAmbiguitySet dist 1 Ξ_i P_hat ε_i =
      ChanceConstrained.wassersteinAmbiguityBall 1 Ξ_i P_hat ε_i := by
  ext Q
  simp only [mem_wassersteinAmbiguitySet_iff, ChanceConstrained.mem_wassersteinAmbiguityBall_iff,
    wassersteinCostDist_dist_eq_wassersteinEDist zero_lt_one, ENNReal.ofReal_one]

/-- Extended-real worst-case expected cost $\sup_{\mathbb{P}_i \in \mathcal{P}_i}
\mathbb{E}_{\xi_i \sim \mathbb{P}_i}[f_i(x, \xi_i)] \in [-\infty, +\infty]$ of agent `i` at joint
decision `x`. Using `EReal` avoids totalized `sSup` junk values when the set of expectations is
unbounded above. -/
def worstCaseCostEReal {N n m : ℕ} (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (P_amb : Fin N → Set (Measure (UncertaintyVec m))) (i : Fin N) (x : JointDecision N n) :
    EReal :=
  ⨆ Q ∈ P_amb i, ((∫ ξ, f i x ξ ∂Q : ℝ) : EReal)

/-- Definitional unfolding of `worstCaseCostEReal`. -/
theorem worstCaseCostEReal_def {N n m : ℕ} (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (P_amb : Fin N → Set (Measure (UncertaintyVec m))) (i : Fin N) (x : JointDecision N n) :
    worstCaseCostEReal f P_amb i x = ⨆ Q ∈ P_amb i, ((∫ ξ, f i x ξ ∂Q : ℝ) : EReal) :=
  rfl

@[simp, grind =]
theorem worstCaseCostEReal_apply {N n m : ℕ} (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (P_amb : Fin N → Set (Measure (UncertaintyVec m))) (i : Fin N) (x : JointDecision N n) :
    worstCaseCostEReal f P_amb i x = ⨆ Q ∈ P_amb i, ((∫ ξ, f i x ξ ∂Q : ℝ) : EReal) :=
  rfl

/-- Coercion bridge from `worstCaseCostEReal` to the real supremum `sSup` whenever `P_amb i` is
nonempty and the set of expectations is bounded above. -/
theorem worstCaseCostEReal_eq_coe_sSup {N n m : ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {P_amb : Fin N → Set (Measure (UncertaintyVec m))} {i : Fin N} {x : JointDecision N n}
    (hne : (P_amb i).Nonempty)
    (hbdd : BddAbove ((fun Q ↦ ∫ ξ, f i x ξ ∂Q) '' P_amb i)) :
    worstCaseCostEReal f P_amb i x =
      ((sSup ((fun Q ↦ ∫ ξ, f i x ξ ∂Q) '' P_amb i) : ℝ) : EReal) := by
  rw [worstCaseCostEReal_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun Q hQ ↦ EReal.coe_le_coe_iff.mpr ?_
    exact le_csSup hbdd ⟨Q, hQ, rfl⟩
  · obtain ⟨Q₀, hQ₀⟩ := hne
    have hle : ∀ r ∈ (fun Q ↦ ∫ ξ, f i x ξ ∂Q) '' P_amb i,
        (r : EReal) ≤ ⨆ Q ∈ P_amb i, ((∫ ξ, f i x ξ ∂Q : ℝ) : EReal) := by
      rintro _ ⟨Q, hQ, rfl⟩
      exact le_iSup₂ (f := fun Q (_ : Q ∈ P_amb i) ↦ ((∫ ξ, f i x ξ ∂Q : ℝ) : EReal)) Q hQ
    by_cases htop : (⨆ Q ∈ P_amb i, ((∫ ξ, f i x ξ ∂Q : ℝ) : EReal)) = ⊤
    · rw [htop]; exact le_top
    · have hbot : (⨆ Q ∈ P_amb i, ((∫ ξ, f i x ξ ∂Q : ℝ) : EReal)) ≠ ⊥ := by
        intro hb
        have h1 : ((∫ ξ, f i x ξ ∂Q₀ : ℝ) : EReal) ≤ ⊥ :=
          hb ▸ le_iSup₂ (f := fun Q (_ : Q ∈ P_amb i) ↦ ((∫ ξ, f i x ξ ∂Q : ℝ) : EReal)) Q₀ hQ₀
        exact EReal.coe_ne_bot _ (le_bot_iff.mp h1)
      lift (⨆ Q ∈ P_amb i, ((∫ ξ, f i x ξ ∂Q : ℝ) : EReal)) to ℝ using ⟨htop, hbot⟩ with u hu
      rw [EReal.coe_le_coe_iff]
      exact csSup_le ⟨_, ⟨Q₀, hQ₀, rfl⟩⟩ fun r hr ↦ EReal.coe_le_coe_iff.mp (hu ▸ hle r hr)

/-- Distributionally robust Nash equilibrium (DRNE) of the Wasserstein distributionally robust
game $(G)$: a feasible profile `xStar ∈ jointStrategySet X` at which no player `i` can strictly
reduce their worst-case expected cost `worstCaseCostEReal` by unilateral deviation in `X i`. -/
def IsWassersteinDRNE {N n m : ℕ} (X : Fin N → Set (DecisionVec n))
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (P_amb : Fin N → Set (Measure (UncertaintyVec m))) (xStar : JointDecision N n) : Prop :=
  xStar ∈ jointStrategySet X ∧
    ∀ i : Fin N, ∀ x_i ∈ X i,
      worstCaseCostEReal f P_amb i xStar ≤
        worstCaseCostEReal f P_amb i (updateDecision xStar i x_i)

/-- Definitional unfolding of `IsWassersteinDRNE`. -/
theorem isWassersteinDRNE_def {N n m : ℕ} (X : Fin N → Set (DecisionVec n))
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (P_amb : Fin N → Set (Measure (UncertaintyVec m))) (xStar : JointDecision N n) :
    IsWassersteinDRNE X f P_amb xStar =
      (xStar ∈ jointStrategySet X ∧
        ∀ i : Fin N, ∀ x_i ∈ X i,
          worstCaseCostEReal f P_amb i xStar ≤
            worstCaseCostEReal f P_amb i (updateDecision xStar i x_i)) :=
  rfl

@[simp, grind =]
theorem isWassersteinDRNE_iff {N n m : ℕ} {X : Fin N → Set (DecisionVec n)}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {P_amb : Fin N → Set (Measure (UncertaintyVec m))} {xStar : JointDecision N n} :
    IsWassersteinDRNE X f P_amb xStar ↔
      xStar ∈ jointStrategySet X ∧
        ∀ i : Fin N, ∀ x_i ∈ X i,
          worstCaseCostEReal f P_amb i xStar ≤
            worstCaseCostEReal f P_amb i (updateDecision xStar i x_i) :=
  Iff.rfl

/-- Real-valued `sSup` characterization of `IsWassersteinDRNE` when every ambiguity set `P_amb i`
is nonempty and every unilateral expectation set is bounded above. -/
theorem isWassersteinDRNE_iff_sSup {N n m : ℕ} {X : Fin N → Set (DecisionVec n)}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {P_amb : Fin N → Set (Measure (UncertaintyVec m))} {xStar : JointDecision N n}
    (hne : ∀ i, (P_amb i).Nonempty)
    (hbdd : ∀ i, ∀ x_i ∈ X i,
      BddAbove ((fun Q ↦ ∫ ξ, f i (updateDecision xStar i x_i) ξ ∂Q) '' P_amb i)) :
    IsWassersteinDRNE X f P_amb xStar ↔
      xStar ∈ jointStrategySet X ∧
        ∀ i : Fin N, ∀ x_i ∈ X i,
          sSup ((fun Q ↦ ∫ ξ, f i xStar ξ ∂Q) '' P_amb i) ≤
            sSup ((fun Q ↦ ∫ ξ, f i (updateDecision xStar i x_i) ξ ∂Q) '' P_amb i) := by
  rw [isWassersteinDRNE_iff]
  refine and_congr_right fun hxStar ↦ forall_congr' fun i ↦ forall₂_congr fun x_i hxi ↦ ?_
  have hbdd_star : BddAbove ((fun Q ↦ ∫ ξ, f i xStar ξ ∂Q) '' P_amb i) := by
    simpa only [updateDecision_eq_self] using
      hbdd i (xStar i) (mem_jointStrategySet_iff.mp hxStar i)
  rw [worstCaseCostEReal_eq_coe_sSup (hne i) hbdd_star,
    worstCaseCostEReal_eq_coe_sSup (hne i) (hbdd i x_i hxi), EReal.coe_le_coe_iff]

end Papers.arxiv_2511_14048
