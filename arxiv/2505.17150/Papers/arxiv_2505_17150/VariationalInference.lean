module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rembert Daems, Manfred Opper, Guillaume Crevecoeur, and Tolga Birdal, "Efficient Training of
Neural SDEs Using Stochastic Optimal Control", arXiv:2505.17150 (v1),
https://arxiv.org/abs/2505.17150 (ESANN 2025, pp. 693-698,
https://doi.org/10.14428/esann/2025.es2025-182). Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import PaperLib.Probability.StochasticCalculus.MultiGirsanov.Entropy
public import PaperLib.Probability.StochasticCalculus.MultiGirsanov.Novikov
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.InformationTheory.KullbackLeibler.Tilted
public import TauCeti.InformationTheory.KullbackLeibler.Variational
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto

/-!
# Variational Inference for Stochastic Differential Equations Driven by Brownian Motion

This module formalizes Section 2 of Rembert Daems, Manfred Opper,
Guillaume Crevecoeur, and Tolga Birdal, *Efficient Training of Neural SDEs Using Stochastic
Optimal Control* (`arXiv:2505.17150v1`), under standard Lean axioms:

1. **Definition 1**:
   An `EuclideanSpace ℝ D`-valued latent process `X : ℝ≥0 → Ω → EuclideanSpace ℝ D` driven by an
   independent `B`-channel filtered Brownian motion `W : B → ℝ≥0 → Ω → ℝ` satisfying the Itô
   stochastic differential equation
   $$\mathrm{d}X(t) = b_\theta(X(t), t)\,\mathrm{d}t + \sigma_\theta(X(t), t)\,\mathrm{d}B(t)$$
   (`Papers.arxiv_2505_17150.IsPriorBMSDE`), together with discrete-time conditionally
   independent observation likelihoods `p_θ(O_i | X(t_i))`
   (`Papers.arxiv_2505_17150.bmsdeJointLikelihood`,
   `Papers.arxiv_2505_17150.bmsdeLogLikelihoodSum`).
2. **Definition 2**:
   The controlled variational posterior SDE
   $$\mathrm{d}\tilde{X}(t) = \bigl(b_\theta(\tilde{X}(t), t) +
     \sigma_\theta(\tilde{X}(t), t)\,u(\tilde{X}(t), t)\bigr)\,\mathrm{d}t +
     \sigma_\theta(\tilde{X}(t), t)\,\mathrm{d}B(t)$$
   steered by a control `u : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B`
   (`Papers.arxiv_2505_17150.bmsdePosteriorDrift`,
   `Papers.arxiv_2505_17150.IsPosteriorBMSDE`), its reduction to the prior SDE under zero
   control, and the pathwise quadratic control cost
   $\int_0^T \frac{1}{2}\|u_\phi(\tilde{X}(t), t)\|^2\,\mathrm{d}t$
   (`Papers.arxiv_2505_17150.bmsdeControlEnergy`).
3. **Proposition 1**:
   The Evidence Lower Bound (`Papers.arxiv_2505_17150.bmsdeELBO`) for variational inference of
   Brownian motion SDEs. We prove both the general measure-theoretic ELBO inequality and exact
   Bayes-tilted posterior KL gap identity (for any upper-bounded log-likelihood sum, including
   Gaussian observation densities with peak $> 1$), and their genuine path-space derivations on
   `MultiWienerSpace B` via the multi-dimensional Girsanov relative entropy identity
   `toReal_klDiv_multiGirsanovMeasure_eq` under Novikov's condition with zero bridge hypotheses.
4. **Source discrepancy counterexample and genuine non-vacuity witness**:
   An explicit counterexample on `MultiWienerSpace (Fin 1)` with unit Gaussian observation
   likelihoods at distinct times `t_1 = 1 < t_2 = 2` and nonzero constant control `u_φ = 4` on
   `[0, 2]` refuting the literal factorized LHS $\sum_{i=1}^M \log p(O_i \mid \theta)$ in
   Equation (2) (`main.tex:152`) while simultaneously verifying the repaired joint marginal
   log-likelihood ELBO inequality (`exists_counterexample_sum_log_marginal_elbo`,
   `exists_wiener_bmsdeELBO_witness`).

## Main declarations

- `Papers.arxiv_2505_17150.bmsdeDiffusionColumn`,
  `Papers.arxiv_2505_17150.isFilteredIndepPreBrownian_of_subsingleton`,
  `Papers.arxiv_2505_17150.IsPriorBMSDE`,
  `Papers.arxiv_2505_17150.bmsdeJointLikelihood`,
  `Papers.arxiv_2505_17150.bmsdeLogLikelihoodSum`.
- `Papers.arxiv_2505_17150.bmsdePosteriorDrift`,
  `Papers.arxiv_2505_17150.IsPosteriorBMSDE`,
  `Papers.arxiv_2505_17150.isPosteriorBMSDE_zero_control_iff`.
- `Papers.arxiv_2505_17150.bmsdeControlEnergy`,
  `Papers.arxiv_2505_17150.bmsdeELBO`,
  `Papers.arxiv_2505_17150.bmsdeELBO_le_log_marginalLikelihood`,
  `Papers.arxiv_2505_17150.bmsdeELBO_eq_log_marginalLikelihood_sub_klDiv`.
- `Papers.arxiv_2505_17150.bmsdeControlEnergy_eq_half_multiQuadVar`,
  `Papers.arxiv_2505_17150.toReal_klDiv_multiGirsanovMeasure_eq_integral_bmsdeControlEnergy`,
  `Papers.arxiv_2505_17150.bmsdeELBO_le_log_marginalLikelihood_multiGirsanov`,
  `Papers.arxiv_2505_17150.bmsdeELBO_eq_log_marginalLikelihood_sub_klDiv_multiGirsanov`.
- `Papers.arxiv_2505_17150.exists_counterexample_sum_log_marginal_elbo`,
  `Papers.arxiv_2505_17150.exists_wiener_bmsdeELBO_witness`.

## Source correspondence

- `main.tex`:
  - Definition 1:
    `bmsdeDiffusionColumn`, `IsPriorBMSDE`, `isPriorBMSDE_iff`, `bmsdeJointLikelihood`,
    `bmsdeLogLikelihoodSum`.
  - Definition 2:
    `bmsdePosteriorDrift`, `IsPosteriorBMSDE`, `isPosteriorBMSDE_iff`,
    `isPosteriorBMSDE_zero_control_iff`.
  - Proposition 1:
    `bmsdeControlEnergy`, `bmsdeELBO`, `bmsdeELBO_le_log_marginalLikelihood`,
    `bmsdeELBO_eq_log_marginalLikelihood_sub_klDiv`,
    `bmsdeControlEnergy_eq_half_multiQuadVar`,
    `toReal_klDiv_multiGirsanovMeasure_eq_integral_bmsdeControlEnergy`,
    `bmsdeELBO_le_log_marginalLikelihood_multiGirsanov`,
    `bmsdeELBO_eq_log_marginalLikelihood_sub_klDiv_multiGirsanov`,
    `exists_counterexample_sum_log_marginal_elbo`,
    `exists_wiener_bmsdeELBO_witness`.

## Formalization Notes

- **Proposition 1 (Eq. (2), `main.tex:152`, `arXiv:2505.17150v1`)**:
  The displayed LHS $\sum_{i=1}^M \log p(O_i \mid \theta)$ sums individual marginal
  log-likelihoods rather than taking the joint marginal log-likelihood
  $\log p(O_1, \dots, O_M \mid \theta) = \log \mathbb{E}_P\bigl[\prod_{i=1}^M
  p_\theta(O_i \mid X(t_i))\bigr]$.
  Because $X(t_1), \dots, X(t_M)$ are temporally correlated along the latent SDE path, the literal
  inequality fails (`exists_counterexample_sum_log_marginal_elbo`), while the repaired inequality
  with the joint log marginal likelihood holds
  (`bmsdeELBO_le_log_marginalLikelihood_multiGirsanov`,
  `bmsdeELBO_eq_log_marginalLikelihood_sub_klDiv_multiGirsanov`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Finset Matrix TauCeti
  TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix RealInnerProductSpace

namespace Papers.arxiv_2505_17150

/-! ### 1. Definition 1: Prior SDE Driven by Brownian Motion (BMSDE) -/

section PriorBMSDE

variable {Ω D B ι : Type*} {mΩ : MeasurableSpace Ω}

/-- Column `k : B` of a diffusion matrix `σ(x, t) : Matrix D B ℝ`, viewed as a vector in
`EuclideanSpace ℝ D`. In the multi-channel Itô differential `σ_θ(X(t), t) dW(t)`, channel `k`
acts along `bmsdeDiffusionColumn σ k (X t ω) t`. -/
def bmsdeDiffusionColumn (σ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ)
    (k : B) (x : EuclideanSpace ℝ D) (t : ℝ≥0) : EuclideanSpace ℝ D :=
  WithLp.toLp 2 (fun i : D ↦ σ x t i k)

/-- Definitional unfolding of `Papers.arxiv_2505_17150.bmsdeDiffusionColumn`. -/
theorem bmsdeDiffusionColumn_def (σ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ)
    (k : B) (x : EuclideanSpace ℝ D) (t : ℝ≥0) :
    bmsdeDiffusionColumn σ k x t = WithLp.toLp 2 (fun i : D ↦ σ x t i k) := by
  rfl

@[simp]
theorem bmsdeDiffusionColumn_ofLp (σ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ)
    (k : B) (x : EuclideanSpace ℝ D) (t : ℝ≥0) (i : D) :
    (bmsdeDiffusionColumn σ k x t).ofLp i = σ x t i k := by
  rfl

/-- Any `Subsingleton`-indexed family of filtered pre-Brownian motions on a probability space
automatically satisfies `IsFilteredIndepPreBrownian` (used for 1-channel models `B = Fin 1`). -/
theorem isFilteredIndepPreBrownian_of_subsingleton {ι Ω : Type*} [Subsingleton ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hP : IsProbabilityMeasure P) (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P) :
    IsFilteredIndepPreBrownian ℱ W P := by
  refine ⟨hP, fun i ↦ (hW i).toIsPreBrownianReal, fun i ↦ (hW i).adapted, fun s t hst ↦ ⟨?_, ?_⟩⟩
  · exact ProbabilityTheory.iIndepFun.of_subsingleton
  · by_cases hne : Nonempty ι
    · obtain ⟨k₀⟩ := hne
      have hm_le : MeasurableSpace.comap (fun ω (i : ι) ↦ W i t ω - W i s ω) inferInstance ≤
          MeasurableSpace.comap (fun ω ↦ W k₀ t ω - W k₀ s ω) inferInstance := by
        have hcomp : (fun ω (i : ι) ↦ W i t ω - W i s ω) =
            (fun r (_ : ι) ↦ r) ∘ (fun ω ↦ W k₀ t ω - W k₀ s ω) := by
          ext ω i; simp [Subsingleton.elim i k₀]
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_pi_iff.mpr fun _ ↦ measurable_id).comap_le
      exact indep_of_indep_of_le_left ((hW k₀).indep_sub hst) hm_le
    · have _ : IsEmpty ι := not_nonempty_iff.mp hne
      have hbot : MeasurableSpace.comap (fun ω (i : ι) ↦ W i t ω - W i s ω) inferInstance = ⊥ := by
        apply le_antisymm _ bot_le
        intro A hA
        rcases hA with ⟨S, _, rfl⟩
        have hS : S = ∅ ∨ S = Set.univ := by
          by_cases hneS : S.Nonempty
          · right
            rcases hneS with ⟨f₀, hf₀⟩
            exact Set.eq_univ_of_forall fun f ↦ Subsingleton.elim f f₀ ▸ hf₀
          · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hneS)
        rcases hS with rfl | rfl <;> simp
      rw [hbot]
      exact indep_bot_left (ℱ s)

/-- **Definition 1**:
A latent process `X : ℝ≥0 → Ω → EuclideanSpace ℝ D` satisfies the prior Brownian-motion SDE
$$\mathrm{d}X(t) = b_\theta(X(t), t)\,\mathrm{d}t + \sigma_\theta(X(t), t)\,\mathrm{d}W(t),
  \qquad X(0) = X_0,$$
with drift `b_θ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ D` and diffusion matrix
`σ_θ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ` relative to a `B`-channel independent filtered
Brownian motion `hW : IsFilteredIndepPreBrownian ℱ W P` when `X` is a vector multi-Brownian Itô
process (`ProbabilityTheory.IsVectorMultiItoProcess`) with drift `t ω ↦ b_θ (X t ω) t` and
channel-`k` diffusion `t ω ↦ bmsdeDiffusionColumn σ_θ k (X t ω) t`. -/
def IsPriorBMSDE [Fintype B] (ℱ : Filtration ℝ≥0 mΩ) (W : B → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (b_θ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ D)
    (σ_θ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ D) (X₀ : Ω → EuclideanSpace ℝ D) : Prop :=
  IsVectorMultiItoProcess ℱ W P hW.coord_isFilteredPreBrownianReal X X₀
    (fun t ω ↦ b_θ (X t ω) t)
    (fun k t ω ↦ bmsdeDiffusionColumn σ_θ k (X t ω) t)

/-- Definitional unfolding of `Papers.arxiv_2505_17150.IsPriorBMSDE`. -/
theorem isPriorBMSDE_def [Fintype B] (ℱ : Filtration ℝ≥0 mΩ) (W : B → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (b_θ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ D)
    (σ_θ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ D) (X₀ : Ω → EuclideanSpace ℝ D) :
    IsPriorBMSDE ℱ W P hW b_θ σ_θ X X₀ =
      IsVectorMultiItoProcess ℱ W P hW.coord_isFilteredPreBrownianReal X X₀
        (fun t ω ↦ b_θ (X t ω) t)
        (fun k t ω ↦ bmsdeDiffusionColumn σ_θ k (X t ω) t) := by
  rfl

/-- Coordinatewise `IsMultiItoProcess` characterization of
`Papers.arxiv_2505_17150.IsPriorBMSDE`. -/
theorem isPriorBMSDE_iff [Fintype B] {ℱ : Filtration ℝ≥0 mΩ} {W : B → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    {b_θ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ D}
    {σ_θ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ D} {X₀ : Ω → EuclideanSpace ℝ D} :
    IsPriorBMSDE ℱ W P hW b_θ σ_θ X X₀ ↔
      ∀ i : D, IsMultiItoProcess ℱ W P hW.coord_isFilteredPreBrownianReal
        (fun t ω ↦ (X t ω).ofLp i)
        (fun ω ↦ (X₀ ω).ofLp i)
        (fun s ω ↦ (b_θ (X s ω) s).ofLp i)
        (fun k s ω ↦ σ_θ (X s ω) s i k) := by
  rfl

/-- Almost-sure sample-path continuity of a prior BMSDE solution. -/
theorem IsPriorBMSDE.ae_continuous [Countable D] [Fintype B]
    {ℱ : Filtration ℝ≥0 mΩ} {W : B → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    {b_θ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ D}
    {σ_θ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ D} {X₀ : Ω → EuclideanSpace ℝ D}
    (hX : IsPriorBMSDE ℱ W P hW b_θ σ_θ X X₀) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) :=
  IsVectorMultiItoProcess.ae_continuous hX

/-- At every time `t : ℝ≥0`, a prior BMSDE solution belongs to `L²(P; EuclideanSpace ℝ D)`. -/
theorem IsPriorBMSDE.memLp [Fintype D] [Fintype B]
    {ℱ : Filtration ℝ≥0 mΩ} {W : B → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    {b_θ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ D}
    {σ_θ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ D} {X₀ : Ω → EuclideanSpace ℝ D}
    (hX : IsPriorBMSDE ℱ W P hW b_θ σ_θ X X₀) (t : ℝ≥0) :
    MemLp (X t) 2 P :=
  IsVectorMultiItoProcess.memLp hX t

/-- **Conditionally independent discrete-time observation joint likelihood**:
for a finite index set `ι` of observations (representing `{1, ..., M}`), observation times
`t_obs : ι → ℝ≥0`, and per-observation likelihoods `lik i : EuclideanSpace ℝ D → ℝ`
(representing `x ↦ p_θ(O_i | x)`), the joint conditional likelihood along a sample path `ω` is
$$\prod_{i \in \iota} p_\theta\bigl(O_i \mid X(t_i, \omega)\bigr).$$ -/
def bmsdeJointLikelihood [Fintype ι] (t_obs : ι → ℝ≥0)
    (lik : ι → EuclideanSpace ℝ D → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ D) (ω : Ω) : ℝ :=
  ∏ i : ι, lik i (X (t_obs i) ω)

/-- Definitional unfolding of `Papers.arxiv_2505_17150.bmsdeJointLikelihood`. -/
theorem bmsdeJointLikelihood_def [Fintype ι] (t_obs : ι → ℝ≥0)
    (lik : ι → EuclideanSpace ℝ D → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ D) :
    bmsdeJointLikelihood t_obs lik X = fun ω ↦ ∏ i : ι, lik i (X (t_obs i) ω) := by
  rfl

@[simp]
theorem bmsdeJointLikelihood_apply [Fintype ι] (t_obs : ι → ℝ≥0)
    (lik : ι → EuclideanSpace ℝ D → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ D) (ω : Ω) :
    bmsdeJointLikelihood t_obs lik X ω = ∏ i : ι, lik i (X (t_obs i) ω) := by
  rfl

/-- **Sum of observation log-likelihoods**:
$$\sum_{i \in \iota} \log p_\theta\bigl(O_i \mid X(t_i, \omega)\bigr).$$ -/
def bmsdeLogLikelihoodSum [Fintype ι] (t_obs : ι → ℝ≥0)
    (lik : ι → EuclideanSpace ℝ D → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ D) (ω : Ω) : ℝ :=
  ∑ i : ι, Real.log (lik i (X (t_obs i) ω))

/-- Definitional unfolding of `Papers.arxiv_2505_17150.bmsdeLogLikelihoodSum`. -/
theorem bmsdeLogLikelihoodSum_def [Fintype ι] (t_obs : ι → ℝ≥0)
    (lik : ι → EuclideanSpace ℝ D → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ D) :
    bmsdeLogLikelihoodSum t_obs lik X = fun ω ↦ ∑ i : ι, Real.log (lik i (X (t_obs i) ω)) := by
  rfl

@[simp]
theorem bmsdeLogLikelihoodSum_apply [Fintype ι] (t_obs : ι → ℝ≥0)
    (lik : ι → EuclideanSpace ℝ D → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ D) (ω : Ω) :
    bmsdeLogLikelihoodSum t_obs lik X ω = ∑ i : ι, Real.log (lik i (X (t_obs i) ω)) := by
  rfl

/-- When every observation likelihood `p_θ(O_i | X(t_i, ω))` is strictly positive, the sum of
observation log-likelihoods equals the logarithm of the joint conditional likelihood product. -/
theorem bmsdeLogLikelihoodSum_eq_log_jointLikelihood [Fintype ι]
    (t_obs : ι → ℝ≥0) (lik : ι → EuclideanSpace ℝ D → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ D) (ω : Ω)
    (hpos : ∀ i : ι, 0 < lik i (X (t_obs i) ω)) :
    bmsdeLogLikelihoodSum t_obs lik X ω = Real.log (bmsdeJointLikelihood t_obs lik X ω) := by
  rw [bmsdeLogLikelihoodSum_apply, bmsdeJointLikelihood_apply,
    Real.log_prod fun i _ ↦ (hpos i).ne']

/-- Exponential of `bmsdeLogLikelihoodSum` recovers `bmsdeJointLikelihood` when all observation
likelihoods are strictly positive. -/
theorem exp_bmsdeLogLikelihoodSum_eq_jointLikelihood [Fintype ι]
    (t_obs : ι → ℝ≥0) (lik : ι → EuclideanSpace ℝ D → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ D) (ω : Ω)
    (hpos : ∀ i : ι, 0 < lik i (X (t_obs i) ω)) :
    Real.exp (bmsdeLogLikelihoodSum t_obs lik X ω) = bmsdeJointLikelihood t_obs lik X ω := by
  rw [bmsdeLogLikelihoodSum_eq_log_jointLikelihood t_obs lik X ω hpos]
  exact Real.exp_log (by rw [bmsdeJointLikelihood_apply]; exact Finset.prod_pos fun i _ ↦ hpos i)

end PriorBMSDE

/-! ### 2. Definition 2: Controlled Posterior SDE -/

section PosteriorBMSDE

variable {Ω D B : Type*} [Fintype B] {mΩ : MeasurableSpace Ω}

/-- **Controlled posterior drift**:
for prior drift `b_θ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ D`, diffusion matrix
`σ_θ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ`, and control function
`u : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B`, the steered posterior drift is
$$b_\theta(x, t) + \sigma_\theta(x, t)\,u(x, t) \in \mathbb{R}^D.$$ -/
def bmsdePosteriorDrift (b_θ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ D)
    (σ_θ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ)
    (u : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B)
    (x : EuclideanSpace ℝ D) (t : ℝ≥0) : EuclideanSpace ℝ D :=
  b_θ x t + WithLp.toLp 2 ((σ_θ x t).mulVec (u x t).ofLp)

/-- Definitional unfolding of `Papers.arxiv_2505_17150.bmsdePosteriorDrift`. -/
theorem bmsdePosteriorDrift_def (b_θ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ D)
    (σ_θ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ)
    (u : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B) :
    bmsdePosteriorDrift b_θ σ_θ u =
      fun x t ↦ b_θ x t + WithLp.toLp 2 ((σ_θ x t).mulVec (u x t).ofLp) := by
  rfl

@[simp]
theorem bmsdePosteriorDrift_apply (b_θ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ D)
    (σ_θ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ)
    (u : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B)
    (x : EuclideanSpace ℝ D) (t : ℝ≥0) :
    bmsdePosteriorDrift b_θ σ_θ u x t =
      b_θ x t + WithLp.toLp 2 ((σ_θ x t).mulVec (u x t).ofLp) := by
  rfl

/-- Coordinatewise formula for the controlled posterior drift:
`(bmsdePosteriorDrift b_θ σ_θ u x t)_i = (b_θ x t)_i + ∑ k, σ_θ x t i k * (u x t)_k`. -/
theorem bmsdePosteriorDrift_ofLp (b_θ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ D)
    (σ_θ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ)
    (u : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B)
    (x : EuclideanSpace ℝ D) (t : ℝ≥0) (i : D) :
    (bmsdePosteriorDrift b_θ σ_θ u x t).ofLp i =
      (b_θ x t).ofLp i + ∑ k : B, σ_θ x t i k * (u x t).ofLp k := by
  rfl

/-- Zero control leaves the prior drift unchanged. -/
@[simp]
theorem bmsdePosteriorDrift_zero_control (b_θ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ D)
    (σ_θ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ) :
    bmsdePosteriorDrift b_θ σ_θ 0 = b_θ := by
  ext x t i
  simp

/-- **Definition 2**:
A controlled variational posterior process `X̃ : ℝ≥0 → Ω → EuclideanSpace ℝ D` satisfies the
posterior SDE
$$\mathrm{d}\tilde{X}(t) = \bigl(b_\theta(\tilde{X}(t), t) +
  \sigma_\theta(\tilde{X}(t), t)\,u(\tilde{X}(t), t)\bigr)\,\mathrm{d}t +
  \sigma_\theta(\tilde{X}(t), t)\,\mathrm{d}B(t), \qquad \tilde{X}(0) = X_0,$$
when `X̃` is a vector multi-Brownian Itô process with drift
`t ω ↦ bmsdePosteriorDrift b_θ σ_θ u (X̃ t ω) t` and diffusion `σ_θ`. -/
def IsPosteriorBMSDE (ℱ : Filtration ℝ≥0 mΩ) (W : B → ℝ≥0 → Ω → ℝ) (Q : Measure Ω)
    (hW : IsFilteredIndepPreBrownian ℱ W Q)
    (b_θ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ D)
    (σ_θ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ)
    (u : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B)
    (X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ D) (X₀ : Ω → EuclideanSpace ℝ D) : Prop :=
  IsPriorBMSDE ℱ W Q hW (bmsdePosteriorDrift b_θ σ_θ u) σ_θ X_tilde X₀

/-- Definitional unfolding of `Papers.arxiv_2505_17150.IsPosteriorBMSDE`. -/
theorem isPosteriorBMSDE_def (ℱ : Filtration ℝ≥0 mΩ) (W : B → ℝ≥0 → Ω → ℝ) (Q : Measure Ω)
    (hW : IsFilteredIndepPreBrownian ℱ W Q)
    (b_θ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ D)
    (σ_θ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ)
    (u : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B)
    (X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ D) (X₀ : Ω → EuclideanSpace ℝ D) :
    IsPosteriorBMSDE ℱ W Q hW b_θ σ_θ u X_tilde X₀ =
      IsVectorMultiItoProcess ℱ W Q hW.coord_isFilteredPreBrownianReal X_tilde X₀
        (fun t ω ↦ bmsdePosteriorDrift b_θ σ_θ u (X_tilde t ω) t)
        (fun k t ω ↦ bmsdeDiffusionColumn σ_θ k (X_tilde t ω) t) := by
  rfl

/-- Coordinatewise `IsMultiItoProcess` characterization of
`Papers.arxiv_2505_17150.IsPosteriorBMSDE`. -/
theorem isPosteriorBMSDE_iff {ℱ : Filtration ℝ≥0 mΩ} {W : B → ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W Q}
    {b_θ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ D}
    {σ_θ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ}
    {u : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B}
    {X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ D} {X₀ : Ω → EuclideanSpace ℝ D} :
    IsPosteriorBMSDE ℱ W Q hW b_θ σ_θ u X_tilde X₀ ↔
      ∀ i : D, IsMultiItoProcess ℱ W Q hW.coord_isFilteredPreBrownianReal
        (fun t ω ↦ (X_tilde t ω).ofLp i)
        (fun ω ↦ (X₀ ω).ofLp i)
        (fun s ω ↦ (b_θ (X_tilde s ω) s).ofLp i +
          ∑ k : B, σ_θ (X_tilde s ω) s i k * (u (X_tilde s ω) s).ofLp k)
        (fun k s ω ↦ σ_θ (X_tilde s ω) s i k) := by
  simp only [IsPosteriorBMSDE, isPriorBMSDE_iff, bmsdePosteriorDrift_ofLp]

/-- When the control term `u` is identically zero, the posterior SDE
coincides with the prior SDE. -/
@[simp]
theorem isPosteriorBMSDE_zero_control_iff
    {ℱ : Filtration ℝ≥0 mΩ} {W : B → ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W Q}
    {b_θ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ D}
    {σ_θ : EuclideanSpace ℝ D → ℝ≥0 → Matrix D B ℝ}
    {X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ D} {X₀ : Ω → EuclideanSpace ℝ D} :
    IsPosteriorBMSDE ℱ W Q hW b_θ σ_θ 0 X_tilde X₀ ↔
      IsPriorBMSDE ℱ W Q hW b_θ σ_θ X_tilde X₀ := by
  rw [IsPosteriorBMSDE, bmsdePosteriorDrift_zero_control]

end PosteriorBMSDE

/-! ### 3. Proposition 1: Variational Inference and Evidence Lower Bound (ELBO) for BMSDE -/

section VariationalInferenceELBO

variable {Ω D B ι : Type*} [Fintype B] [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- **Pathwise quadratic control energy**:
for a parametric control `u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B`, a posterior process
`X̃ : ℝ≥0 → Ω → EuclideanSpace ℝ D`, and a time horizon `T : ℝ≥0`, the quadratic control penalty
along sample path `ω` is
$$\int_0^T \frac{1}{2}\bigl\|u_\phi(\tilde{X}(t, \omega), t)\bigr\|^2\,\mathrm{d}t.$$ -/
def bmsdeControlEnergy (u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B)
    (X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ D) (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ t : ℝ≥0, (1 / 2 : ℝ) * ‖u_φ (X_tilde t ω) t‖ ^ 2 ∂(timeMeasure T)

/-- Definitional unfolding of `Papers.arxiv_2505_17150.bmsdeControlEnergy`. -/
theorem bmsdeControlEnergy_def (u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B)
    (X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ D) (T : ℝ≥0) :
    bmsdeControlEnergy u_φ X_tilde T =
      fun ω ↦ ∫ t : ℝ≥0, (1 / 2 : ℝ) * ‖u_φ (X_tilde t ω) t‖ ^ 2 ∂(timeMeasure T) := by
  rfl

@[simp]
theorem bmsdeControlEnergy_apply (u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B)
    (X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ D) (T : ℝ≥0) (ω : Ω) :
    bmsdeControlEnergy u_φ X_tilde T ω =
      ∫ t : ℝ≥0, (1 / 2 : ℝ) * ‖u_φ (X_tilde t ω) t‖ ^ 2 ∂(timeMeasure T) := by
  rfl

/-- Pathwise quadratic control energy is always nonnegative. -/
theorem bmsdeControlEnergy_nonneg (u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B)
    (X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ D) (T : ℝ≥0) (ω : Ω) :
    0 ≤ bmsdeControlEnergy u_φ X_tilde T ω :=
  integral_nonneg fun _ ↦ by positivity

/-- Zero control produces zero quadratic control energy. -/
theorem bmsdeControlEnergy_zero_control (X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ D)
    (T : ℝ≥0) (ω : Ω) :
    bmsdeControlEnergy (0 : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B) X_tilde T ω = 0 := by
  simp [bmsdeControlEnergy]

/-- At horizon `T = 0`, the quadratic control energy vanishes. -/
theorem bmsdeControlEnergy_zero_horizon (u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B)
    (X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ D) (ω : Ω) :
    bmsdeControlEnergy u_φ X_tilde 0 ω = 0 := by
  simp [bmsdeControlEnergy, timeMeasure_def]

/-- **Evidence Lower Bound (`bmsdeELBO`)**:
the expected variational objective over random paths of the controlled posterior process `X̃` under
measure `Q`:
$$\mathbb{E}_Q\left[\sum_{i=1}^M \log p_\theta\bigl(O_i \mid \tilde{X}(t_i)\bigr)
  - \int_0^T \frac{1}{2}\bigl\|u_\phi(\tilde{X}(t), t)\bigr\|^2\,\mathrm{d}t\right].$$ -/
def bmsdeELBO (Q : Measure Ω) (t_obs : ι → ℝ≥0) (lik : ι → EuclideanSpace ℝ D → ℝ)
    (u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B)
    (X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ D) (T : ℝ≥0) : ℝ :=
  ∫ ω, (bmsdeLogLikelihoodSum t_obs lik X_tilde ω -
    bmsdeControlEnergy u_φ X_tilde T ω) ∂Q

@[simp]
theorem bmsdeELBO_apply (Q : Measure Ω) (t_obs : ι → ℝ≥0) (lik : ι → EuclideanSpace ℝ D → ℝ)
    (u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B)
    (X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ D) (T : ℝ≥0) :
    bmsdeELBO Q t_obs lik u_φ X_tilde T =
      ∫ ω, (bmsdeLogLikelihoodSum t_obs lik X_tilde ω -
        bmsdeControlEnergy u_φ X_tilde T ω) ∂Q := by
  rfl

/-- Linearity of expectation splits `bmsdeELBO` into the expected observation log-likelihood minus
the expected quadratic control energy whenever both terms are `Q`-integrable. -/
theorem bmsdeELBO_eq_sub {Q : Measure Ω} {t_obs : ι → ℝ≥0} {lik : ι → EuclideanSpace ℝ D → ℝ}
    {u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B}
    {X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ D} {T : ℝ≥0}
    (hlik_int : Integrable (bmsdeLogLikelihoodSum t_obs lik X_tilde) Q)
    (hctrl_int : Integrable (bmsdeControlEnergy u_φ X_tilde T) Q) :
    bmsdeELBO Q t_obs lik u_φ X_tilde T =
      (∫ ω, bmsdeLogLikelihoodSum t_obs lik X_tilde ω ∂Q) -
        (∫ ω, bmsdeControlEnergy u_φ X_tilde T ω ∂Q) :=
  integral_sub hlik_int hctrl_int

/-- **Proposition 1 (Equation 2, abstract measure-theoretic form)**:
Let `P` (prior law) and `Q` (variational posterior law) be probability measures on `(Ω, mΩ)` along
the canonical process `X̃ : ℝ≥0 → Ω → EuclideanSpace ℝ D`. If the relative entropy `klDiv Q P` is
finite and equals the expected quadratic control energy
`(klDiv Q P).toReal = ∫ ω, bmsdeControlEnergy u_φ X̃ T ω ∂Q`, and the observation likelihoods
`p_θ(O_i | X̃(t_i))` are `P`-a.e. strictly positive with integrable log-sum under `Q` and
integrable joint likelihood under `P`, then the joint log marginal likelihood is lower-bounded by
the Evidence Lower Bound:
$$\log \mathbb{E}_P\left[\prod_{i=1}^M p_\theta\bigl(O_i \mid X(t_i)\bigr)\right] \ge
  \mathbb{E}_Q\left[\sum_{i=1}^M \log p_\theta\bigl(O_i \mid \tilde{X}(t_i)\bigr)
    - \int_0^T \frac{1}{2}\bigl\|u_\phi(\tilde{X}(t), t)\bigr\|^2\,\mathrm{d}t\right].$$ -/
theorem bmsdeELBO_le_log_marginalLikelihood {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {t_obs : ι → ℝ≥0} {lik : ι → EuclideanSpace ℝ D → ℝ}
    {u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B}
    {X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ D} {T : ℝ≥0}
    (hkl_fin : klDiv Q P ≠ ⊤)
    (hkl_eq : (klDiv Q P).toReal = ∫ ω, bmsdeControlEnergy u_φ X_tilde T ω ∂Q)
    (hpos : ∀ᵐ ω ∂P, ∀ i : ι, 0 < lik i (X_tilde (t_obs i) ω))
    (hlog_int : Integrable (bmsdeLogLikelihoodSum t_obs lik X_tilde) Q)
    (hctrl_int : Integrable (bmsdeControlEnergy u_φ X_tilde T) Q)
    (hlik_int : Integrable (bmsdeJointLikelihood t_obs lik X_tilde) P) :
    bmsdeELBO Q t_obs lik u_φ X_tilde T ≤
      Real.log (∫ ω, bmsdeJointLikelihood t_obs lik X_tilde ω ∂P) := by
  have hexp_ae : (fun ω ↦ Real.exp (bmsdeLogLikelihoodSum t_obs lik X_tilde ω)) =ᵐ[P]
      bmsdeJointLikelihood t_obs lik X_tilde := by
    filter_upwards [hpos] with ω hω
    exact exp_bmsdeLogLikelihoodSum_eq_jointLikelihood t_obs lik X_tilde ω hω
  have hexp_int : Integrable (fun ω ↦ Real.exp (bmsdeLogLikelihoodSum t_obs lik X_tilde ω)) P :=
    hlik_int.congr hexp_ae.symm
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := Q) (ν := P)
    hlog_int hexp_int
  have hdv_real : ∫ ω, bmsdeLogLikelihoodSum t_obs lik X_tilde ω ∂Q -
      Real.log (∫ ω, Real.exp (bmsdeLogLikelihoodSum t_obs lik X_tilde ω) ∂P) ≤
      (klDiv Q P).toReal := by
    by_cases hnonneg : 0 ≤ ∫ ω, bmsdeLogLikelihoodSum t_obs lik X_tilde ω ∂Q -
        Real.log (∫ ω, Real.exp (bmsdeLogLikelihoodSum t_obs lik X_tilde ω) ∂P)
    · rw [← ENNReal.ofReal_le_iff_le_toReal hkl_fin]
      exact hdv
    · push Not at hnonneg
      exact hnonneg.le.trans ENNReal.toReal_nonneg
  rw [integral_congr_ae hexp_ae] at hdv_real
  rw [bmsdeELBO_eq_sub hlog_int hctrl_int, ← hkl_eq]
  linarith

private lemma tilted_add_const {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (V : α → ℝ) (c : ℝ) : μ.tilted (fun x ↦ V x + c) = μ.tilted V := by
  ext s hs
  rw [tilted_apply, tilted_apply]
  refine setLIntegral_congr_fun hs fun a _ ↦ ?_
  have hexp : (fun x ↦ Real.exp (V x + c)) = fun x ↦ Real.exp c * Real.exp (V x) := by
    ext x; rw [Real.exp_add, mul_comm]
  rw [hexp, Real.exp_add, mul_comm (Real.exp (V a)), integral_const_mul,
    mul_div_mul_left _ _ (Real.exp_ne_zero c)]

/-- **Exact variational gap identity for BMSDE**:
For any `P`-a.e. upper-bounded log-likelihood sum
`∃ C : ℝ, ∀ᵐ ω ∂P, bmsdeLogLikelihoodSum t_obs lik X_tilde ω ≤ C` (covering in particular all
Gaussian observation likelihoods with arbitrary variance), the difference between the joint log
marginal likelihood and the Evidence Lower Bound equals the Kullback–Leibler divergence
`klDiv Q (P.tilted (bmsdeLogLikelihoodSum t_obs lik X_tilde))` between the variational posterior `Q`
and the exact Bayes posterior `P.tilted (bmsdeLogLikelihoodSum t_obs lik X_tilde)`:
$$\mathrm{ELBO}(Q) + \mathrm{KL}\bigl(Q \;\|\; P_{\mathrm{Bayes}}\bigr)
  = \log \mathbb{E}_P\left[\prod_{i=1}^M p_\theta\bigl(O_i \mid X(t_i)\bigr)\right].$$ -/
theorem bmsdeELBO_eq_log_marginalLikelihood_sub_klDiv {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {t_obs : ι → ℝ≥0} {lik : ι → EuclideanSpace ℝ D → ℝ}
    {u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B}
    {X_tilde : ℝ≥0 → Ω → EuclideanSpace ℝ D} {T : ℝ≥0}
    (hkl_fin : klDiv Q P ≠ ⊤)
    (hkl_eq : (klDiv Q P).toReal = ∫ ω, bmsdeControlEnergy u_φ X_tilde T ω ∂Q)
    (hpos : ∀ᵐ ω ∂P, ∀ i : ι, 0 < lik i (X_tilde (t_obs i) ω))
    (hbdd : ∃ C : ℝ, ∀ᵐ ω ∂P, bmsdeLogLikelihoodSum t_obs lik X_tilde ω ≤ C)
    (hlog_meas : AEMeasurable (bmsdeLogLikelihoodSum t_obs lik X_tilde) P)
    (hlog_int : Integrable (bmsdeLogLikelihoodSum t_obs lik X_tilde) Q)
    (hctrl_int : Integrable (bmsdeControlEnergy u_φ X_tilde T) Q) :
    bmsdeELBO Q t_obs lik u_φ X_tilde T =
      Real.log (∫ ω, bmsdeJointLikelihood t_obs lik X_tilde ω ∂P) -
        (klDiv Q (P.tilted (bmsdeLogLikelihoodSum t_obs lik X_tilde))).toReal := by
  obtain ⟨C, hC⟩ := hbdd
  let g : Ω → ℝ := bmsdeLogLikelihoodSum t_obs lik X_tilde
  let f : Ω → ℝ := fun ω ↦ C - g ω
  have hf_meas : AEMeasurable f P := aemeasurable_const.sub hlog_meas
  have hf_nn : 0 ≤ᵐ[P] f := by
    filter_upwards [hC] with ω hω
    exact sub_nonneg.mpr hω
  have hQ_ac : Q ≪ P := (klDiv_ne_top_iff.mp hkl_fin).1
  have hf_nn_Q : 0 ≤ᵐ[Q] f := hQ_ac.ae_le hf_nn
  have hf_int_Q : Integrable f Q := (integrable_const C).sub hlog_int
  have htilted := TauCeti.klDiv_tilted_neg_add_ofReal_neg_log (μ := Q) (ν := P) hf_meas hf_nn
  have hneg_f : (fun ω ↦ -f ω) = fun ω ↦ g ω + (-C) := by
    ext ω; dsimp only [f]; ring
  have htilt_eq : P.tilted (fun ω ↦ -f ω) = P.tilted g := by
    rw [hneg_f, tilted_add_const]
  have hexp_ae : (fun ω ↦ Real.exp (g ω)) =ᵐ[P] bmsdeJointLikelihood t_obs lik X_tilde := by
    filter_upwards [hpos] with ω hω
    exact exp_bmsdeLogLikelihoodSum_eq_jointLikelihood t_obs lik X_tilde ω hω
  have hexp_neg_f : (fun ω ↦ Real.exp (-f ω)) = fun ω ↦ Real.exp (-C) * Real.exp (g ω) := by
    ext ω; rw [show -f ω = -C + g ω by dsimp only [f]; ring, Real.exp_add]
  have hexp_neg_f_le : ∀ᵐ ω ∂P, Real.exp (-f ω) ≤ 1 := by
    filter_upwards [hf_nn] with ω hω
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hω)
  have hexp_neg_f_int : Integrable (fun ω ↦ Real.exp (-f ω)) P :=
    (integrable_const 1).mono' hf_meas.neg.exp.aestronglyMeasurable
      (by simpa [Real.abs_exp] using hexp_neg_f_le)
  have hZ_shift_pos : 0 < ∫ ω, Real.exp (-f ω) ∂P := integral_exp_pos hexp_neg_f_int
  have hZ_shift_le : ∫ ω, Real.exp (-f ω) ∂P ≤ 1 :=
    (integral_mono_ae hexp_neg_f_int (integrable_const 1) hexp_neg_f_le).trans_eq (by simp)
  have hZ_shift_eq : ∫ ω, Real.exp (-f ω) ∂P =
      Real.exp (-C) * ∫ ω, bmsdeJointLikelihood t_obs lik X_tilde ω ∂P := by
    rw [hexp_neg_f, integral_const_mul, integral_congr_ae hexp_ae]
  have hZ_pos : 0 < ∫ ω, bmsdeJointLikelihood t_obs lik X_tilde ω ∂P := by
    have hmul : 0 < Real.exp (-C) * ∫ ω, bmsdeJointLikelihood t_obs lik X_tilde ω ∂P := by
      rwa [← hZ_shift_eq]
    exact pos_of_mul_pos_right hmul (Real.exp_pos (-C)).le
  have hlog_shift : Real.log (∫ ω, Real.exp (-f ω) ∂P) =
      -C + Real.log (∫ ω, bmsdeJointLikelihood t_obs lik X_tilde ω ∂P) := by
    rw [hZ_shift_eq, Real.log_mul (Real.exp_ne_zero _) hZ_pos.ne', Real.log_exp]
  have hlog_shift_nonpos : Real.log (∫ ω, Real.exp (-f ω) ∂P) ≤ 0 :=
    Real.log_nonpos hZ_shift_pos.le hZ_shift_le
  have hlint : ∫⁻ ω, ENNReal.ofReal (f ω) ∂Q = ENNReal.ofReal (∫ ω, f ω ∂Q) :=
    (ofReal_integral_eq_lintegral_ofReal hf_int_Q hf_nn_Q).symm
  rw [htilt_eq, hlint] at htilted
  have hf_int_nonneg : 0 ≤ ∫ ω, f ω ∂Q := integral_nonneg_of_ae hf_nn_Q
  have hrhs_ne_top : ENNReal.ofReal (∫ ω, f ω ∂Q) + klDiv Q P ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hkl_fin⟩
  have hlhs_ne_top : klDiv Q (P.tilted g) ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at htilted
    exact hrhs_ne_top htilted.symm
  have htoReal := congrArg ENNReal.toReal htilted
  rw [ENNReal.toReal_add hlhs_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hkl_fin,
    ENNReal.toReal_ofReal (neg_nonneg.mpr hlog_shift_nonpos),
    ENNReal.toReal_ofReal hf_int_nonneg, hlog_shift] at htoReal
  have hf_eq : ∫ ω, f ω ∂Q = C - ∫ ω, g ω ∂Q := by
    dsimp only [f]
    rw [integral_sub (integrable_const C) hlog_int, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  rw [bmsdeELBO_eq_sub hlog_int hctrl_int, ← hkl_eq]
  change (∫ ω, g ω ∂Q) - (klDiv Q P).toReal =
    Real.log (∫ ω, bmsdeJointLikelihood t_obs lik X_tilde ω ∂P) - (klDiv Q (P.tilted g)).toReal
  linarith

/-! #### Path-Space Multi-Dimensional Girsanov Derivation on `MultiWienerSpace B` -/

/-- Pathwise identification between the BMSDE quadratic control energy and half the
multi-dimensional quadratic variation `multiQuadVar` along `H k s ω = (u_φ (X̃ s ω) s)_k`. -/
theorem bmsdeControlEnergy_eq_half_multiQuadVar
    {u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B}
    {X_tilde : ℝ≥0 → MultiWienerSpace B → EuclideanSpace ℝ D} {T : ℝ≥0}
    (ω : MultiWienerSpace B)
    (hsq : ∀ k : B, Integrable (fun s ↦ ((u_φ (X_tilde s ω) s).ofLp k) ^ 2) (timeMeasure T)) :
    bmsdeControlEnergy u_φ X_tilde T ω =
      (1 / 2 : ℝ) * multiQuadVar (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T ω := by
  classical
  rw [bmsdeControlEnergy_apply, integral_const_mul, multiQuadVar_apply]
  congr 1
  have hnorm : (fun t : ℝ≥0 ↦ ‖u_φ (X_tilde t ω) t‖ ^ 2) =
      fun t : ℝ≥0 ↦ ∑ k : B, ((u_φ (X_tilde t ω) t).ofLp k) ^ 2 := by
    ext t
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hsum : ∀ s : Finset B,
      Integrable (fun t : ℝ≥0 ↦ ∑ k ∈ s, ((u_φ (X_tilde t ω) t).ofLp k) ^ 2) (timeMeasure T) ∧
      ∫ t : ℝ≥0, (∑ k ∈ s, ((u_φ (X_tilde t ω) t).ofLp k) ^ 2) ∂(timeMeasure T) =
        ∑ k ∈ s, ∫ t : ℝ≥0, ((u_φ (X_tilde t ω) t).ofLp k) ^ 2 ∂(timeMeasure T) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hsq a).add ih.1, by rw [integral_add (hsq a) ih.1, ih.2]⟩
  rw [hnorm, (hsum Finset.univ).2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [itoQuadVar_apply, timeMeasure_def, nnvolume_def]

private lemma bmsdeControlEnergy_ae_eq_half_multiQuadVar
    {u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B}
    {X_tilde : ℝ≥0 → MultiWienerSpace B → EuclideanSpace ℝ D} {T : ℝ≥0}
    (hH : ∀ k : B, LocallyBrownianIntegrable (multiWienerFiltration B)
      (multiWienerMeasure B) (fun s ω ↦ (u_φ (X_tilde s ω) s).ofLp k)) :
    bmsdeControlEnergy u_φ X_tilde T =ᵐ[
        multiGirsanovMeasure (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T]
      fun ω ↦ (1 / 2 : ℝ) *
        multiQuadVar (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T ω := by
  have hae_P : ∀ᵐ ω ∂(multiWienerMeasure B),
      bmsdeControlEnergy u_φ X_tilde T ω =
        (1 / 2 : ℝ) * multiQuadVar (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T ω := by
    have hall : ∀ᵐ ω ∂(multiWienerMeasure B), ∀ k : B,
        MemLp (fun s ↦ (u_φ (X_tilde s ω) s).ofLp k) 2
          ((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) :=
      ae_all_iff.mpr fun k ↦ (hH k).ae_memLp.mono fun ω hω ↦ hω T
    filter_upwards [hall] with ω hω
    refine bmsdeControlEnergy_eq_half_multiQuadVar ω fun k ↦ ?_
    have hmem : MemLp (fun s ↦ (u_φ (X_tilde s ω) s).ofLp k) 2 (timeMeasure T) := by
      have hm := hω k
      rwa [NNReal.comap_volume_restrict_Ioc T, ← timeMeasure_def] at hm
    exact hmem.integrable_sq
  exact (multiGirsanovMeasure_absolutelyContinuous _ T).ae_eq hae_P

private lemma integrable_multiQuadVar_of_integrable_bmsdeControlEnergy
    {u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B}
    {X_tilde : ℝ≥0 → MultiWienerSpace B → EuclideanSpace ℝ D} {T : ℝ≥0}
    (hH : ∀ k : B, LocallyBrownianIntegrable (multiWienerFiltration B)
      (multiWienerMeasure B) (fun s ω ↦ (u_φ (X_tilde s ω) s).ofLp k))
    (hctrl_int : Integrable (bmsdeControlEnergy u_φ X_tilde T)
      (multiGirsanovMeasure (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T)) :
    Integrable (multiQuadVar (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T)
      (multiGirsanovMeasure (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T) := by
  have hhalf := hctrl_int.congr (bmsdeControlEnergy_ae_eq_half_multiQuadVar (T := T) hH)
  exact (hhalf.const_mul 2).congr (.of_forall fun ω ↦ by dsimp only; ring)

/-- **Girsanov relative entropy equals expected BMSDE quadratic control energy**:
on `MultiWienerSpace B`, under local Brownian integrability of the control channels
`H k s ω = (u_φ (X̃ s ω) s)_k`, Novikov's condition at horizon `T`, and `Q`-integrability of the
control energy, the path-space KL divergence between `Q = multiGirsanovMeasure H T` and the
canonical Wiener prior `P = multiWienerMeasure B` equals the expected quadratic control energy
with zero bridge hypotheses. -/
theorem toReal_klDiv_multiGirsanovMeasure_eq_integral_bmsdeControlEnergy
    {u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B}
    {X_tilde : ℝ≥0 → MultiWienerSpace B → EuclideanSpace ℝ D} {T : ℝ≥0}
    (hH : ∀ k : B, LocallyBrownianIntegrable (multiWienerFiltration B)
      (multiWienerMeasure B) (fun s ω ↦ (u_φ (X_tilde s ω) s).ofLp k))
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) *
      multiQuadVar (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T ω))
      (multiWienerMeasure B))
    (hctrl_int : Integrable (bmsdeControlEnergy u_φ X_tilde T)
      (multiGirsanovMeasure (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T)) :
    (klDiv (multiGirsanovMeasure (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T)
      (multiWienerMeasure B)).toReal =
      ∫ ω, bmsdeControlEnergy u_φ X_tilde T ω
        ∂(multiGirsanovMeasure (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T) := by
  have hqv_int := integrable_multiQuadVar_of_integrable_bmsdeControlEnergy hH hctrl_int
  rw [toReal_klDiv_multiGirsanovMeasure_eq hH hNov hqv_int, ← integral_const_mul]
  exact integral_congr_ae (bmsdeControlEnergy_ae_eq_half_multiQuadVar (T := T) hH).symm

/-- **Proposition 1 (Equation 2, genuine path-space MultiGirsanov derivation)**:
on `MultiWienerSpace B`, under local Brownian integrability of the control channels, Novikov's
condition at horizon `T`, `P`-a.e. positivity of the observation likelihoods, and integrability
of the log-likelihood sum, control energy, and joint likelihood, the Evidence Lower Bound
lower-bounds the joint log marginal likelihood directly from multi-dimensional Girsanov relative
entropy without any bridge hypothesis. -/
theorem bmsdeELBO_le_log_marginalLikelihood_multiGirsanov
    {t_obs : ι → ℝ≥0} {lik : ι → EuclideanSpace ℝ D → ℝ}
    {u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B}
    {X_tilde : ℝ≥0 → MultiWienerSpace B → EuclideanSpace ℝ D} {T : ℝ≥0}
    (hH : ∀ k : B, LocallyBrownianIntegrable (multiWienerFiltration B)
      (multiWienerMeasure B) (fun s ω ↦ (u_φ (X_tilde s ω) s).ofLp k))
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) *
      multiQuadVar (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T ω))
      (multiWienerMeasure B))
    (hpos : ∀ᵐ ω ∂(multiWienerMeasure B), ∀ i : ι, 0 < lik i (X_tilde (t_obs i) ω))
    (hlog_int : Integrable (bmsdeLogLikelihoodSum t_obs lik X_tilde)
      (multiGirsanovMeasure (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T))
    (hctrl_int : Integrable (bmsdeControlEnergy u_φ X_tilde T)
      (multiGirsanovMeasure (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T))
    (hlik_int : Integrable (bmsdeJointLikelihood t_obs lik X_tilde) (multiWienerMeasure B)) :
    bmsdeELBO (multiGirsanovMeasure (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T)
        t_obs lik u_φ X_tilde T ≤
      Real.log (∫ ω, bmsdeJointLikelihood t_obs lik X_tilde ω ∂(multiWienerMeasure B)) := by
  have := isProbabilityMeasure_multiGirsanovMeasure_of_novikov hH hNov
  have hkl_fin := (klDiv_multiGirsanovMeasure_ne_top_iff hH hNov).mpr
    (integrable_multiQuadVar_of_integrable_bmsdeControlEnergy hH hctrl_int)
  have hkl_eq := toReal_klDiv_multiGirsanovMeasure_eq_integral_bmsdeControlEnergy hH hNov hctrl_int
  exact bmsdeELBO_le_log_marginalLikelihood hkl_fin hkl_eq hpos hlog_int hctrl_int hlik_int

/-- **Exact variational gap identity on `MultiWienerSpace B` (zero bridge hypotheses)**:
combining `toReal_klDiv_multiGirsanovMeasure_eq_integral_bmsdeControlEnergy` with
`bmsdeELBO_eq_log_marginalLikelihood_sub_klDiv` gives the exact Bayes-posterior KL gap identity
for the multi-dimensional Girsanov variational posterior under Novikov's condition. -/
theorem bmsdeELBO_eq_log_marginalLikelihood_sub_klDiv_multiGirsanov
    {t_obs : ι → ℝ≥0} {lik : ι → EuclideanSpace ℝ D → ℝ}
    {u_φ : EuclideanSpace ℝ D → ℝ≥0 → EuclideanSpace ℝ B}
    {X_tilde : ℝ≥0 → MultiWienerSpace B → EuclideanSpace ℝ D} {T : ℝ≥0}
    (hH : ∀ k : B, LocallyBrownianIntegrable (multiWienerFiltration B)
      (multiWienerMeasure B) (fun s ω ↦ (u_φ (X_tilde s ω) s).ofLp k))
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) *
      multiQuadVar (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T ω))
      (multiWienerMeasure B))
    (hpos : ∀ᵐ ω ∂(multiWienerMeasure B), ∀ i : ι, 0 < lik i (X_tilde (t_obs i) ω))
    (hbdd : ∃ C : ℝ, ∀ᵐ ω ∂(multiWienerMeasure B),
      bmsdeLogLikelihoodSum t_obs lik X_tilde ω ≤ C)
    (hlog_meas : AEMeasurable (bmsdeLogLikelihoodSum t_obs lik X_tilde) (multiWienerMeasure B))
    (hlog_int : Integrable (bmsdeLogLikelihoodSum t_obs lik X_tilde)
      (multiGirsanovMeasure (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T))
    (hctrl_int : Integrable (bmsdeControlEnergy u_φ X_tilde T)
      (multiGirsanovMeasure (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T)) :
    bmsdeELBO (multiGirsanovMeasure (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T)
        t_obs lik u_φ X_tilde T =
      Real.log (∫ ω, bmsdeJointLikelihood t_obs lik X_tilde ω ∂(multiWienerMeasure B)) -
        (klDiv (multiGirsanovMeasure (fun k s ω' ↦ (u_φ (X_tilde s ω') s).ofLp k) T)
          ((multiWienerMeasure B).tilted (bmsdeLogLikelihoodSum t_obs lik X_tilde))).toReal := by
  have := isProbabilityMeasure_multiGirsanovMeasure_of_novikov hH hNov
  have hkl_fin := (klDiv_multiGirsanovMeasure_ne_top_iff hH hNov).mpr
    (integrable_multiQuadVar_of_integrable_bmsdeControlEnergy hH hctrl_int)
  have hkl_eq := toReal_klDiv_multiGirsanovMeasure_eq_integral_bmsdeControlEnergy hH hNov hctrl_int
  exact bmsdeELBO_eq_log_marginalLikelihood_sub_klDiv
    hkl_fin hkl_eq hpos hbdd hlog_meas hlog_int hctrl_int

/-! ### 4. Formalization Note 1 Counterexample and Genuine MultiWiener Non-Vacuity Witness -/

private lemma integral_gaussianPDFReal_conv_one (v : ℝ≥0) (hv : v ≠ 0) (y : ℝ) :
    ∫ x, gaussianPDFReal x 1 y ∂(gaussianReal 0 v) = gaussianPDFReal 0 (v + 1) y := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hv1_pos : (0 : ℝ) < (v : ℝ) + 1 := by linarith
  let v' : ℝ≥0 := ⟨(v : ℝ) / ((v : ℝ) + 1), by positivity⟩
  have hv'_coe : (v' : ℝ) = (v : ℝ) / ((v : ℝ) + 1) := rfl
  have hv'_ne : v' ≠ 0 := by
    intro h
    have h0 : (v' : ℝ) = 0 := congrArg NNReal.toReal h
    rw [hv'_coe] at h0
    have hpos : (0 : ℝ) < (v : ℝ) / ((v : ℝ) + 1) := div_pos hv_pos hv1_pos
    linarith
  let m' : ℝ := (v : ℝ) * y / ((v : ℝ) + 1)
  rw [integral_gaussianReal_eq_integral_smul hv]
  have hpoint (x : ℝ) :
      gaussianPDFReal 0 v x • gaussianPDFReal x 1 y =
        gaussianPDFReal 0 (v + 1) y * gaussianPDFReal m' v' x := by
    simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, NNReal.coe_add, sub_zero]
    have hconst : (√(2 * Real.pi * (v : ℝ)))⁻¹ * (√(2 * Real.pi * 1))⁻¹ =
        (√(2 * Real.pi * ((v : ℝ) + 1)))⁻¹ * (√(2 * Real.pi * (v' : ℝ)))⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 2
      rw [hv'_coe]
      field_simp
    have hexp : -(x ^ 2) / (2 * (v : ℝ)) + -((y - x) ^ 2) / (2 * 1) =
        -(y ^ 2) / (2 * ((v : ℝ) + 1)) + -((x - m') ^ 2) / (2 * (v' : ℝ)) := by
      rw [hv'_coe]
      dsimp only [m']
      field_simp
      ring
    calc (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x ^ 2) / (2 * (v : ℝ))) *
            ((√(2 * Real.pi * 1))⁻¹ * Real.exp (-((y - x) ^ 2) / (2 * 1)))
        = ((√(2 * Real.pi * (v : ℝ)))⁻¹ * (√(2 * Real.pi * 1))⁻¹) *
            Real.exp (-(x ^ 2) / (2 * (v : ℝ)) + -((y - x) ^ 2) / (2 * 1)) := by
          rw [Real.exp_add]; ring
      _ = ((√(2 * Real.pi * ((v : ℝ) + 1)))⁻¹ * (√(2 * Real.pi * (v' : ℝ)))⁻¹) *
            Real.exp (-(y ^ 2) / (2 * ((v : ℝ) + 1)) + -((x - m') ^ 2) / (2 * (v' : ℝ))) := by
          rw [hconst, hexp]
      _ = (√(2 * Real.pi * ((v : ℝ) + 1)))⁻¹ * Real.exp (-(y ^ 2) / (2 * ((v : ℝ) + 1))) *
            ((√(2 * Real.pi * (v' : ℝ)))⁻¹ * Real.exp (-((x - m') ^ 2) / (2 * (v' : ℝ)))) := by
          rw [Real.exp_add]; ring
  simp_rw [hpoint]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one m' hv'_ne, mul_one]

private lemma integrable_sq_sub_of_hasLaw_gaussianReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {Y : α → ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (gaussianReal 0 v) μ) (c : ℝ) :
    Integrable (fun ω ↦ (c - Y ω) ^ 2) μ := by
  have hmem : MemLp Y 2 μ := by
    have hmap : MemLp id 2 (μ.map Y) := by
      rw [hY.map_eq]; exact memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff hmap.aestronglyMeasurable hY.aemeasurable).mp hmap
  exact ((memLp_const c).sub hmem).integrable_sq

private lemma integral_sq_sub_of_hasLaw_gaussianReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {Y : α → ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (gaussianReal 0 v) μ) (c : ℝ) :
    ∫ ω, (c - Y ω) ^ 2 ∂μ = c ^ 2 + (v : ℝ) := by
  have hmem : MemLp Y 2 μ := by
    have hmap : MemLp id 2 (μ.map Y) := by
      rw [hY.map_eq]; exact memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff hmap.aestronglyMeasurable hY.aemeasurable).mp hmap
  have hY_int : Integrable Y μ := hmem.integrable one_le_two
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) μ := hmem.integrable_sq
  have hmean : ∫ ω, Y ω ∂μ = 0 := by
    have h := integral_map hY.aemeasurable (aestronglyMeasurable_id (μ := μ.map Y))
    dsimp only [id] at h
    rw [hY.map_eq, integral_id_gaussianReal] at h
    exact h.symm
  have hvar : ∫ ω, Y ω ^ 2 ∂μ = (v : ℝ) := by
    have hv := variance_eq_integral hY.aemeasurable
    rw [hmean] at hv
    simp only [sub_zero] at hv
    rw [← hv, hY.variance_eq, variance_id_gaussianReal]
  have hsub_int : Integrable (fun ω ↦ c ^ 2 - 2 * c * Y ω) μ :=
    (integrable_const (c ^ 2)).sub (hY_int.const_mul (2 * c))
  have hexpand : (fun ω ↦ (c - Y ω) ^ 2) = fun ω ↦ (c ^ 2 - 2 * c * Y ω) + Y ω ^ 2 := by
    ext ω; ring
  rw [hexpand, integral_add hsub_int hY2_int,
    integral_sub (integrable_const (c ^ 2)) (hY_int.const_mul (2 * c)),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hmean, hvar]
  ring

private lemma log_gaussianPDFReal_one (x y : ℝ) :
    Real.log (gaussianPDFReal x 1 y) = -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - (y - x) ^ 2 / 2 := by
  rw [gaussianPDFReal_def, NNReal.coe_one, mul_one,
    Real.log_mul (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))) (Real.exp_ne_zero _),
    Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
  ring

/-- **Proposition 1 counterexample (Equation 2, `main.tex:152`)**:
On canonical 1-channel Wiener space `MultiWienerSpace (Fin 1)` with prior Brownian motion `X = W`
(`b = 0`, `σ = 1`), distinct observation times `t_1 = 1 < t_2 = 2`, unit-variance Gaussian
observation likelihoods `p_θ(O_i | x) = gaussianPDFReal x 1 10` (`O_1 = O_2 = 10`), and nonzero
control `u_φ(x, t) = 4 · 1_{t ≤ 2}` yielding the Girsanov posterior measure `Q ≠ P` and driving
Brownian motion `B_Q`, all prior/posterior BMSDE hypotheses hold simultaneously while the literal
displayed LHS $\sum_{i=1}^2 \log p(O_i \mid \theta)$ of Equation (2) is **strictly
smaller** than the ELBO (by $\frac{25}{6} + \frac{1}{2}\log 6 > 0$), whereas the repaired joint
marginal log-likelihood inequality $\mathrm{ELBO} \le \log \mathbb{E}_P[\prod_{i=1}^2
p_\theta(O_i \mid X(t_i))]$ holds. -/
theorem exists_counterexample_sum_log_marginal_elbo :
    let ℱ := multiWienerFiltration (Fin 1)
    let P := multiWienerMeasure (Fin 1)
    let W := multiWienerCoord (κ := Fin 1)
    ∃ (Q : Measure (MultiWienerSpace (Fin 1)))
      (B_Q : Fin 1 → ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ)
      (t_obs : Fin 2 → ℝ≥0)
      (lik : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (u_φ : EuclideanSpace ℝ (Fin 1) → ℝ≥0 → EuclideanSpace ℝ (Fin 1))
      (X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure Q ∧
      (∃ hBQ : IsFilteredIndepPreBrownian ℱ B_Q Q,
        IsPriorBMSDE ℱ W P (isFilteredIndepPreBrownian_multiWiener (Fin 1))
          0 (fun _ _ ↦ 1) X 0 ∧
        IsPosteriorBMSDE ℱ B_Q Q hBQ 0 (fun _ _ ↦ 1) u_φ X 0) ∧
      u_φ ≠ 0 ∧ Q ≠ P ∧
      (∀ i x, lik i x = gaussianPDFReal (x.ofLp 0) 1 10) ∧
      (t_obs 0 < t_obs 1 ∧ t_obs 1 ≤ 2) ∧
      (∀ ω i, 0 < lik i (X (t_obs i) ω)) ∧
      ∑ i : Fin 2, Real.log (∫ ω, lik i (X (t_obs i) ω) ∂P) <
        bmsdeELBO Q t_obs lik u_φ X 2 ∧
      bmsdeELBO Q t_obs lik u_φ X 2 ≤
        Real.log (∫ ω, bmsdeJointLikelihood t_obs lik X ω ∂P) := by
  let ℱ := multiWienerFiltration (Fin 1)
  let P := multiWienerMeasure (Fin 1)
  let W := multiWienerCoord (κ := Fin 1)
  let hW_indep : IsFilteredIndepPreBrownian ℱ W P := isFilteredIndepPreBrownian_multiWiener (Fin 1)
  let hdet : ℝ≥0 → ℝ := fun t ↦ if t ≤ 2 then (4 : ℝ) else 0
  let H : Fin 1 → ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ := fun _ s _ ↦ hdet s
  let Q : Measure (MultiWienerSpace (Fin 1)) := multiGirsanovMeasure H 2
  let B_Q : Fin 1 → ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ := multiGirsanovDrift H 2
  let t_obs : Fin 2 → ℝ≥0 := ![1, 2]
  let lik : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ gaussianPDFReal (x.ofLp 0) 1 10
  let u_φ : EuclideanSpace ℝ (Fin 1) → ℝ≥0 → EuclideanSpace ℝ (Fin 1) :=
    fun _ t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ hdet t)
  let X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun t ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ W 0 t ω)
  have hhdet_meas : Measurable hdet :=
    measurable_const.ite (measurableSet_Iic (a := (2 : ℝ≥0))) measurable_const
  have hhdet_L2 (t : ℝ≥0) : MemLp hdet 2 (timeMeasure t) :=
    MemLp.of_bound hhdet_meas.aestronglyMeasurable 4 (.of_forall fun s ↦ by
      dsimp only [hdet]; split_ifs <;> norm_num)
  have hH_bi (k : Fin 1) : BrownianIntegrable ℱ P (H k) :=
    brownianIntegrable_deterministic hhdet_meas hhdet_L2
  have hH_loc (k : Fin 1) : LocallyBrownianIntegrable ℱ P (H k) :=
    (hH_bi k).locallyBrownianIntegrable
  have hbdd : ∀ k : Fin 1, ∀ s ∈ Set.Ioc (0 : ℝ≥0) 2, ∀ ω, |H k s ω| ≤ 4 := by
    intro k s hs ω
    simp [H, hdet, hs.2]
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_multiGirsanovMeasure hH_loc hbdd
  have hBQ_all (k : Fin 1) :=
    isFilteredPreBrownianReal_multiGirsanovDrift_of_bdd_on_Ioc hH_loc hbdd k
  have hBQ : ∀ k : Fin 1, IsFilteredPreBrownianReal ℱ (B_Q k) Q := fun k ↦ (hBQ_all k).1
  have hBQ_indep : IsFilteredIndepPreBrownian ℱ B_Q Q :=
    isFilteredIndepPreBrownian_of_subsingleton hQ_prob hBQ
  have hBQ_cont (k : Fin 1) : ∀ᵐ ω ∂Q, Continuous (fun t ↦ B_Q k t ω) :=
    .of_forall (continuous_multiGirsanovDrift_of_bdd_on_Ioc
      (fun j ↦ (hH_loc j).isStronglyPredictable) hbdd k)
  have hH_eq : (fun k s ω ↦ (u_φ (X s ω) s).ofLp k) = H := rfl
  -- Step 1: Integral of `hdet` on `(0, t]` equals `4 * min t 2`.
  have hmin_int (t : ℝ≥0) :
      ∫ s in Set.Ioc (0 : ℝ≥0) (min t 2), hdet s ∂nnvolume = 4 * ((min t 2 : ℝ≥0) : ℝ) := by
    have hcongr : ∫ s in Set.Ioc 0 (min t 2), hdet s ∂nnvolume =
        ∫ _ in Set.Ioc 0 (min t 2), (4 : ℝ) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        dsimp only [hdet]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (hs.2.trans (min_le_right t 2)) h]
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal, mul_comm]
  have hint_hdet (t : ℝ≥0) :
      ∫ s in Set.Ioc (0 : ℝ≥0) t, hdet s ∂nnvolume = 4 * ((min t 2 : ℝ≥0) : ℝ) := by
    have hsplit : Set.Ioc (0 : ℝ≥0) t = Set.Ioc 0 (min t 2) ∪ Set.Ioc (min t 2) t :=
      (Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := min t 2)) (min_le_left t 2)).symm
    have hint_on : IntegrableOn hdet (Set.Ioc 0 t) nnvolume :=
      IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
        hhdet_meas.aestronglyMeasurable 4 (.of_forall fun s ↦ by
          dsimp only [hdet]; split_ifs <;> norm_num)
    rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_on.mono_set (Set.Ioc_subset_Ioc_right (min_le_left t 2)))
      (hint_on.mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := min t 2)))), hmin_int t]
    have h2 : ∫ s in Set.Ioc (min t 2) t, hdet s ∂nnvolume = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        dsimp only [hdet]
        rw [ite_eq_right_iff.mpr fun hle ↦ absurd (le_min hs.2 hle) hs.1.not_ge]
    rw [h2, add_zero]
  have hW_eq_BQ (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) :
      W 0 t ω = B_Q 0 t ω + 4 * ((min t 2 : ℝ≥0) : ℝ) := by
    have hdef : B_Q 0 t ω = W 0 t ω - ∫ s in Set.Ioc 0 (min t 2), hdet s ∂nnvolume :=
      multiGirsanovDrift_apply H 2 0 t ω
    rw [hmin_int t] at hdef
    linarith
  -- Step 2: `IsPriorBMSDE` under `P` and `IsPosteriorBMSDE` under `Q`.
  have hW_sa : StronglyAdapted ℱ (W 0) :=
    fun t ↦ (adapted_multiWienerCoord (κ := Fin 1) 0 t).stronglyMeasurable
  have hW_pred : IsStronglyPredictable ℱ (W 0) :=
    hW_sa.isStronglyPredictable_of_continuous (continuous_multiWienerCoord 0)
  have hprior : IsPriorBMSDE ℱ W P hW_indep 0 (fun _ _ ↦ 1) X 0 := by
    rw [isPriorBMSDE_iff]
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [isMultiItoProcess_iff]
    have hW_memLp (t : ℝ≥0) : MemLp (W 0 t) 2 P := by
      have hlaw := (hW_indep.coord_isFilteredPreBrownianReal 0).hasLaw_eval t
      have hmap : MemLp id 2 (P.map (W 0 t)) := by
        rw [hlaw.map_eq]; exact memLp_id_gaussianReal 2
      exact (memLp_map_measure_iff hmap.aestronglyMeasurable hlaw.aemeasurable).mp hmap
    have hbi0 : BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
      brownianIntegrable_deterministic measurable_const fun _ ↦ memLp_const 0
    have hbi1 : BrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
      brownianIntegrable_deterministic measurable_const fun _ ↦ memLp_const 1
    have hito1 :=
      (hW_indep.coord_isFilteredPreBrownianReal 0).itoIntegral_const_indist
        (.of_forall (continuous_multiWienerCoord 0))
        (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] fun _ ↦ (1 : ℝ)) (memLp_const 1)
    refine ⟨stronglyMeasurable_const, memLp_const 0, hW_pred,
      .of_forall (continuous_multiWienerCoord 0), hW_memLp, hbi0, fun j ↦ ?_, fun t ↦ ?_⟩
    · have hj : j = 0 := Subsingleton.elim j 0; subst hj; simpa using hbi1
    · filter_upwards [hito1] with ω hω
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq,
        Pi.zero_apply]
      have hW0 : W 0 0 ω = 0 := multiWienerCoord_zero 0 ω
      simpa [X, one_mul, hW0] using (hω t).symm
  have hpost : IsPosteriorBMSDE ℱ B_Q Q hBQ_indep 0 (fun _ _ ↦ 1) u_φ X 0 := by
    rw [isPosteriorBMSDE_iff]
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [isMultiItoProcess_iff]
    have hW_memLp_Q (t : ℝ≥0) : MemLp (W 0 t) 2 Q := by
      have hlaw := (hBQ_indep.coord_isFilteredPreBrownianReal 0).hasLaw_eval t
      have hmap : MemLp id 2 (Q.map (B_Q 0 t)) := by
        rw [hlaw.map_eq]; exact memLp_id_gaussianReal 2
      have hBQ_mem : MemLp (B_Q 0 t) 2 Q :=
        (memLp_map_measure_iff hmap.aestronglyMeasurable hlaw.aemeasurable).mp hmap
      have heq : W 0 t = fun ω ↦ B_Q 0 t ω + 4 * ((min t 2 : ℝ≥0) : ℝ) := funext (hW_eq_BQ t)
      rw [heq]
      exact hBQ_mem.add (memLp_const _)
    have hbi_drift : BrownianIntegrable ℱ Q (fun s _ ↦ (0 : ℝ) +
        ∑ k : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 k * hdet s) := by
      have heq : (fun s (_ : MultiWienerSpace (Fin 1)) ↦ (0 : ℝ) +
          ∑ k : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 k * hdet s) = fun s _ ↦ hdet s := by
        ext s ω; simp
      rw [heq]
      exact brownianIntegrable_deterministic hhdet_meas hhdet_L2
    have hbi1_Q : BrownianIntegrable ℱ Q (fun _ _ ↦ (1 : ℝ)) :=
      brownianIntegrable_deterministic measurable_const fun _ ↦ memLp_const 1
    have hito1 :=
      (hBQ_indep.coord_isFilteredPreBrownianReal 0).itoIntegral_const_indist (hBQ_cont 0)
        (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] fun _ ↦ (1 : ℝ)) (memLp_const 1)
    refine ⟨stronglyMeasurable_const, memLp_const 0, hW_pred,
      .of_forall (continuous_multiWienerCoord 0), hW_memLp_Q, hbi_drift, fun j ↦ ?_, fun t ↦ ?_⟩
    · have hj : j = 0 := Subsingleton.elim j 0; subst hj; simpa using hbi1_Q
    · filter_upwards [hito1] with ω hω
      dsimp only [X, u_φ]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq,
        Pi.zero_apply, WithLp.ofLp_zero, one_mul, zero_add]
      rw [hint_hdet t, hω t, one_mul, show B_Q 0 0 ω = 0 from multiGirsanovDrift_zero H 2 0 ω,
        sub_zero, hW_eq_BQ t ω, add_comm]
  -- Step 3: Control energy = 16 everywhere, Novikov condition, and `u_φ ≠ 0 ∧ Q ≠ P`.
  have hqv_eq (ω : MultiWienerSpace (Fin 1)) : multiQuadVar H 2 ω = 32 := by
    rw [multiQuadVar_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      itoQuadVar_apply]
    have hcongr : ∫ s in Set.Ioc (0 : ℝ≥0) 2, (H 0 s ω) ^ 2 ∂nnvolume =
        ∫ _ in Set.Ioc (0 : ℝ≥0) 2, (16 : ℝ) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp only [H, hdet, ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]; norm_num
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal]
    norm_num
  have hctrl_eq (ω : MultiWienerSpace (Fin 1)) : bmsdeControlEnergy u_φ X 2 ω = 16 := by
    have hsq (k : Fin 1) : Integrable (fun s ↦ ((u_φ (X s ω) s).ofLp k) ^ 2) (timeMeasure 2) :=
      (hhdet_L2 2).integrable_sq
    rw [bmsdeControlEnergy_eq_half_multiQuadVar ω hsq, hH_eq, hqv_eq ω]
    norm_num
  have hNov : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * multiQuadVar H 2 ω)) P :=
    (integrable_const (Real.exp 16)).congr (.of_forall fun ω ↦ by
      dsimp only; rw [hqv_eq ω]; norm_num)
  have hctrl_int : Integrable (bmsdeControlEnergy u_φ X 2) Q :=
    (integrable_const (16 : ℝ)).congr (.of_forall fun ω ↦ (hctrl_eq ω).symm)
  have hu_ne : u_φ ≠ 0 := by
    intro h0
    have hval := congrArg (fun f ↦ (f 0 0).ofLp 0) h0
    simp [u_φ, hdet] at hval
  have hQ_ne_P : Q ≠ P := by
    intro hQP
    have hkl := toReal_klDiv_multiGirsanovMeasure_eq_integral_bmsdeControlEnergy
      (u_φ := u_φ) (X_tilde := X) (T := 2) hH_loc hNov hctrl_int
    change (klDiv Q P).toReal = ∫ ω, bmsdeControlEnergy u_φ X 2 ω ∂Q at hkl
    rw [hQP, klDiv_self, ENNReal.toReal_zero] at hkl
    simp_rw [hctrl_eq] at hkl
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hkl
    norm_num at hkl
  -- Step 4: Compute `bmsdeELBO Q t_obs lik u_φ X 2 = -log (2 * π) - 75 / 2`.
  have hlog_eq (ω : MultiWienerSpace (Fin 1)) :
      bmsdeLogLikelihoodSum t_obs lik X ω =
        (-Real.log (2 * Real.pi) - (6 - B_Q 0 1 ω) ^ 2 / 2) - (2 - B_Q 0 2 ω) ^ 2 / 2 := by
    rw [bmsdeLogLikelihoodSum_apply, Fin.sum_univ_two]
    dsimp only [lik, X, t_obs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      log_gaussianPDFReal_one, hW_eq_BQ 1 ω, hW_eq_BQ 2 ω]
    have hm1 : ((min (1 : ℝ≥0) 2 : ℝ≥0) : ℝ) = 1 := by norm_num
    have hm2 : ((min (2 : ℝ≥0) 2 : ℝ≥0) : ℝ) = 2 := by norm_num
    rw [hm1, hm2]
    ring
  have hsq1_int : Integrable (fun ω ↦ (6 - B_Q 0 1 ω) ^ 2) Q :=
    integrable_sq_sub_of_hasLaw_gaussianReal ((hBQ 0).hasLaw_eval 1) 6
  have hsq2_int : Integrable (fun ω ↦ (2 - B_Q 0 2 ω) ^ 2) Q :=
    integrable_sq_sub_of_hasLaw_gaussianReal ((hBQ 0).hasLaw_eval 2) 2
  have hlog1_int : Integrable (fun ω ↦ -Real.log (2 * Real.pi) - (6 - B_Q 0 1 ω) ^ 2 / 2) Q :=
    (integrable_const _).sub (hsq1_int.div_const 2)
  have hlog_int : Integrable (bmsdeLogLikelihoodSum t_obs lik X) Q := by
    rw [show bmsdeLogLikelihoodSum t_obs lik X = fun ω ↦
        (-Real.log (2 * Real.pi) - (6 - B_Q 0 1 ω) ^ 2 / 2) - (2 - B_Q 0 2 ω) ^ 2 / 2
      from funext hlog_eq]
    exact hlog1_int.sub (hsq2_int.div_const 2)
  have helbo_val : bmsdeELBO Q t_obs lik u_φ X 2 = -Real.log (2 * Real.pi) - 75 / 2 := by
    rw [bmsdeELBO_eq_sub hlog_int hctrl_int]
    have hint_ctrl : ∫ ω, bmsdeControlEnergy u_φ X 2 ω ∂Q = 16 := by
      simp_rw [hctrl_eq]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hint_log : ∫ ω, bmsdeLogLikelihoodSum t_obs lik X ω ∂Q =
        -Real.log (2 * Real.pi) - 43 / 2 := by
      simp_rw [hlog_eq]
      rw [integral_sub hlog1_int (hsq2_int.div_const 2),
        integral_sub (integrable_const _) (hsq1_int.div_const 2),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div, integral_div,
        integral_sq_sub_of_hasLaw_gaussianReal ((hBQ 0).hasLaw_eval 1) 6,
        integral_sq_sub_of_hasLaw_gaussianReal ((hBQ 0).hasLaw_eval 2) 2]
      push_cast
      ring
    rw [hint_log, hint_ctrl]
    ring
  -- Step 5: Compute the literal factorized LHS `∑ i, log (∫ ω, lik i (X (t_obs i) ω) ∂P)`.
  have hmarg (t : ℝ≥0) (ht : t ≠ 0) :
      ∫ ω, gaussianPDFReal (W 0 t ω) 1 10 ∂P = gaussianPDFReal 0 (t + 1) 10 := by
    have hlaw := (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1) 0).hasLaw_eval t
    have hcont : Continuous (fun x : ℝ ↦ gaussianPDFReal x 1 10) := by
      have heq : (fun x : ℝ ↦ gaussianPDFReal x 1 10) =
          fun x ↦ (√(2 * Real.pi * 1))⁻¹ * Real.exp (-((10 - x) ^ 2) / (2 * 1)) := by
        ext x; simp [gaussianPDFReal_def]
      rw [heq]
      fun_prop
    have h := integral_map hlaw.aemeasurable hcont.aestronglyMeasurable
    rw [hlaw.map_eq] at h
    rw [← h, integral_gaussianPDFReal_conv_one t ht 10]
  have hlhs_val : ∑ i : Fin 2, Real.log (∫ ω, lik i (X (t_obs i) ω) ∂P) =
      -Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log 6 - 125 / 3 := by
    rw [Fin.sum_univ_two]
    dsimp only [lik, X, t_obs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hmarg 1 one_ne_zero, hmarg 2 two_ne_zero]
    have hlog_g (v : ℝ≥0) (hv : (0 : ℝ) < (v : ℝ)) :
        Real.log (gaussianPDFReal 0 v 10) =
          -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log (v : ℝ) -
            50 / (v : ℝ) := by
      rw [gaussianPDFReal_def]
      dsimp only
      rw [sub_zero,
        Real.log_mul (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))) (Real.exp_ne_zero _),
        Real.log_inv, Real.log_sqrt (by positivity),
        Real.log_mul (by positivity) hv.ne', Real.log_exp]
      ring
    rw [hlog_g (1 + 1) (by norm_num), hlog_g (2 + 1) (by norm_num)]
    have h23 : (1 / 2 : ℝ) * Real.log (2 : ℝ) + (1 / 2 : ℝ) * Real.log (3 : ℝ) =
        (1 / 2 : ℝ) * Real.log 6 := by
      rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    push_cast
    norm_num
    linarith
  -- Step 6: Strict failure of the literal LHS and validity of the repaired joint ELBO bound.
  have hstrict : ∑ i : Fin 2, Real.log (∫ ω, lik i (X (t_obs i) ω) ∂P) <
      bmsdeELBO Q t_obs lik u_φ X 2 := by
    rw [hlhs_val, helbo_val]
    have hlog6 : (0 : ℝ) < Real.log 6 := Real.log_pos (by norm_num)
    linarith
  have hlik_int : Integrable (bmsdeJointLikelihood t_obs lik X) P := by
    have hmeas_one (t : ℝ≥0) : Measurable (fun ω : MultiWienerSpace (Fin 1) ↦
        gaussianPDFReal (W 0 t ω) 1 10) := by
      have hcont : Continuous (fun x : ℝ ↦ gaussianPDFReal x 1 10) := by
        have heq : (fun x : ℝ ↦ gaussianPDFReal x 1 10) =
            fun x ↦ (√(2 * Real.pi * 1))⁻¹ * Real.exp (-((10 - x) ^ 2) / (2 * 1)) := by
          ext x; simp [gaussianPDFReal_def]
        rw [heq]; fun_prop
      exact hcont.measurable.comp ((adapted_multiWienerCoord 0 t).mono (ℱ.le t) le_rfl)
    have hmeas : Measurable (bmsdeJointLikelihood t_obs lik X) := by
      have hfun : bmsdeJointLikelihood t_obs lik X = fun ω ↦
          gaussianPDFReal (W 0 1 ω) 1 10 * gaussianPDFReal (W 0 2 ω) 1 10 := by
        ext ω; simp [bmsdeJointLikelihood_apply, Fin.prod_univ_two, lik, X, t_obs]
      rw [hfun]
      exact (hmeas_one 1).mul (hmeas_one 2)
    have hpdf_le (x : ℝ) : gaussianPDFReal x 1 10 ≤ (√(2 * Real.pi))⁻¹ := by
      rw [gaussianPDFReal_def]
      dsimp only
      rw [NNReal.coe_one, mul_one, mul_one]
      have hexp_le : Real.exp (-((10 - x) ^ 2) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (10 - x)])
      exact (mul_le_mul_of_nonneg_left hexp_le
        (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (mul_one _)
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((√(2 * Real.pi))⁻¹ ^ 2)
      (.of_forall fun ω ↦ ?_)
    rw [bmsdeJointLikelihood_apply, Fin.prod_univ_two, Real.norm_eq_abs, abs_of_pos
      (mul_pos (gaussianPDFReal_pos _ 1 10 one_ne_zero) (gaussianPDFReal_pos _ 1 10 one_ne_zero)),
      sq]
    exact mul_le_mul (hpdf_le _) (hpdf_le _) (gaussianPDFReal_nonneg _ _ _)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hrepaired : bmsdeELBO Q t_obs lik u_φ X 2 ≤
      Real.log (∫ ω, bmsdeJointLikelihood t_obs lik X ω ∂P) :=
    bmsdeELBO_le_log_marginalLikelihood_multiGirsanov
      (u_φ := u_φ) (X_tilde := X) (T := 2) hH_loc hNov
      (.of_forall fun _ _ ↦ gaussianPDFReal_pos _ 1 10 one_ne_zero) hlog_int hctrl_int hlik_int
  refine ⟨Q, B_Q, t_obs, lik, u_φ, X, hQ_prob, ⟨hBQ_indep, hprior, hpost⟩, hu_ne, hQ_ne_P,
    fun _ _ ↦ rfl, ⟨by norm_num [t_obs], by norm_num [t_obs]⟩,
    fun _ _ ↦ gaussianPDFReal_pos _ 1 10 one_ne_zero, hstrict, hrepaired⟩

/-- **Non-vacuity witness on canonical Wiener space**:
There exists a genuine non-degenerate BMSDE variational inference system on
`MultiWienerSpace (Fin 1)` with nonzero control `u_φ ≠ 0`, distinct Girsanov posterior law
`Q ≠ P`, prior and posterior BMSDE solutions `IsPriorBMSDE` and `IsPosteriorBMSDE`,
state-dependent Gaussian observation likelihoods, and finite ELBO lower-bounding the joint log
marginal likelihood. -/
theorem exists_wiener_bmsdeELBO_witness :
    let ℱ := multiWienerFiltration (Fin 1)
    let P := multiWienerMeasure (Fin 1)
    let W := multiWienerCoord (κ := Fin 1)
    ∃ (Q : Measure (MultiWienerSpace (Fin 1)))
      (B_Q : Fin 1 → ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ)
      (t_obs : Fin 2 → ℝ≥0)
      (lik : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (u_φ : EuclideanSpace ℝ (Fin 1) → ℝ≥0 → EuclideanSpace ℝ (Fin 1))
      (X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure Q ∧
      (∃ hBQ : IsFilteredIndepPreBrownian ℱ B_Q Q,
        IsPriorBMSDE ℱ W P (isFilteredIndepPreBrownian_multiWiener (Fin 1))
          0 (fun _ _ ↦ 1) X 0 ∧
        IsPosteriorBMSDE ℱ B_Q Q hBQ 0 (fun _ _ ↦ 1) u_φ X 0) ∧
      u_φ ≠ 0 ∧ Q ≠ P ∧
      (∀ i x, lik i x = gaussianPDFReal (x.ofLp 0) 1 10) ∧
      (∀ ω i, 0 < lik i (X (t_obs i) ω)) ∧
      bmsdeELBO Q t_obs lik u_φ X 2 ≤
        Real.log (∫ ω, bmsdeJointLikelihood t_obs lik X ω ∂P) := by
  obtain ⟨Q, B_Q, t_obs, lik, u_φ, X, hQ, hBMSDE, hu, hQP, hlik, _, hpos, _, hrepaired⟩ :=
    exists_counterexample_sum_log_marginal_elbo
  exact ⟨Q, B_Q, t_obs, lik, u_φ, X, hQ, hBMSDE, hu, hQP, hlik, hpos, hrepaired⟩

end VariationalInferenceELBO

end Papers.arxiv_2505_17150
