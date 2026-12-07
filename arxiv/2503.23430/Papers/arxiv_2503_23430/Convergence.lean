module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngjun Song, Youngsik Hwang, Jonghun Lee,
   Heechang Lee, Dong-Young Lim, "DGSAM: Domain Generalization via Individual Sharpness-Aware
   Minimization", arXiv:2503.23430 (v2), https://arxiv.org/abs/2503.23430. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23430.DGSAMAlgorithm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.MarkovChain.DensityContraction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic Trajectory Space and Stationarity Convergence of DGSAM

Formalization of the stochastic trajectory measure, Fubini step-peeling identity, Hilbert-space
moment and loss integrability, conditional descent recursion, and repaired finite-horizon
$\varepsilon$-stationarity guarantees for Decreased-overhead Gradual Sharpness-Aware Minimization
(DGSAM) from Song, Hwang, Lee, Lee, and Lim,
*DGSAM: Domain Generalization via Individual Sharpness-Aware Minimization*, `arXiv:2503.23430v2`,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_23430.trajMeasure`, `Papers.arxiv_2503_23430.dgsamTraj`,
  `Papers.arxiv_2503_23430.dgsamFinTraj`: infinite product trajectory probability measure on
  `ℕ → Equiv.Perm (Fin S) × (∀ r, ℬ r)`, full DGSAM iterate sequence, and finite-prefix iterate
  representation.
* `Papers.arxiv_2503_23430.integral_trajMeasure_step_peel`: Fubini step-peeling identity
  splitting step-`t` randomness from the prefix trajectory `(ω 0, …, ω (t - 1))`.
* `Papers.arxiv_2503_23430.aestronglyMeasurable_dgsamTraj`,
  `Papers.arxiv_2503_23430.integrable_dgsamTraj_sub_norm_sq`,
  `Papers.arxiv_2503_23430.integrable_dgsamTraj_totalDomLoss`,
  `Papers.arxiv_2503_23430.integrable_dgsamTraj_totalDomGrad_norm`,
  `Papers.arxiv_2503_23430.integrable_dgsamTraj_totalDomGrad_norm_sq`: strong measurability and
  moment/loss/gradient integrability on general complete real inner product spaces.
* `Papers.arxiv_2503_23430.dgsamStep_expected_descent`,
  `Papers.arxiv_2503_23430.dgsamStep_grad_sq_le`,
  `Papers.arxiv_2503_23430.dgsamTraj_expected_grad_sq_rec`,
  `Papers.arxiv_2503_23430.dgsamTraj_min_expected_grad_sq_le_pow`,
  `Papers.arxiv_2503_23430.dgsamTraj_min_expected_grad_sq_le`: one-step conditional descent,
  trajectory expectation recursion, and finite-horizon minimum-gradient-norm-squared bounds.
* `Papers.arxiv_2503_23430.dgsamRhoMax`, `Papers.arxiv_2503_23430.dgsamGammaMax`,
  `Papers.arxiv_2503_23430.dgsamTMin`,
  `Papers.arxiv_2503_23430.theorem_dgsam_stationary_repaired`,
  `Papers.arxiv_2503_23430.theorem_dgsam_stationary_at_gammaMax`: repaired step-size/horizon
  thresholds and $\varepsilon$-stationarity bounds in both $L^2$ and $L^1$.
* `Papers.arxiv_2503_23430.exists_dgsam_stationary_witness_2d`: concrete two-domain
  two-dimensional Euclidean non-vacuity witness satisfying all stationarity hypotheses jointly.

## Source correspondence

Formalizes Section 4.2 (the unlabelled $\varepsilon$-stationarity theorem) and Appendix D.3
(`thm:stationary`, `eq:fnormineq`, `eq:expectation_ineq`, `eq:T_ineq`) of `arXiv:2503.23430v2`.

## Formalization Notes

In `thm:stationary` (Appendix D.3), three algebraic constants in the step-size, perturbation
radius, and iteration-count thresholds omit factors of $S$ or $\varepsilon^{-2}$:
1. Substituting Expected Residual into $L S^2 \gamma^2 \mathbb{E}\|g^{\mathcal{Q}}(\theta_t)\|^2$
   produces $M_2 L S^2 \gamma^2 \|\nabla \mathcal{L}_s(\theta_t)\|^2$ rather than
   $M_2 L S \gamma^2 \|\nabla \mathcal{L}_s(\theta_t)\|^2$, requiring
   $\gamma \le (4 M_2 S L)^{-1}$ (and $4 M_2 S L$ in $T_{\min}$) when $M_2 > 0$.
2. Bounding $2 S^3 L^3 \gamma \rho^2 \le \varepsilon^2 / 6$ under $\gamma \le 1$ requires
   $\rho \le (S L)^{-1} \cdot \varepsilon / (2 \sqrt{3 S L})$ rather than
   $(S L)^{-1} \cdot \varepsilon / (2 \sqrt{6 L})$.
3. Substituting $\gamma \le \varepsilon^2 / (12 M_3 S L)$ into
   $T \ge 12 M_4 / (\varepsilon^2 S \gamma)$ requires the factor $12 M_3 S L / \varepsilon^2$
   inside $T_{\min}$ rather than $12 M_3 S L$.
In addition, `dgsamGammaMax` guards $M_1 = 0$, $M_2 = 0$, and $M_3 = 0$ inside `min 1 …` so that
strict positivity $0 < \overline{\gamma}$ holds uniformly even when $M_2 = 0$ (as produced by
`cor:ER` / `expectedResidual_of_batchLSmooth_boundedBelow`).
-/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2503_23430

/-! ### Infinite trajectory probability space and Fubini step peeling -/

section TrajectorySpace

/-- Infinite product probability measure on independent DGSAM step draws `(σ_t, b_t)_{t ∈ ℕ}`,
with each step distributed according to `stepMeasure Q`. -/
def trajMeasure {S : ℕ} {ℬ : Fin S → Type*} [∀ r, MeasurableSpace (ℬ r)]
    [MeasurableSpace (Equiv.Perm (Fin S))] (Q : ∀ r, Measure (ℬ r)) :
    Measure (ℕ → Equiv.Perm (Fin S) × (∀ r, ℬ r)) :=
  Measure.infinitePi (fun _ : ℕ ↦ stepMeasure Q)

/-- Defining equation for `trajMeasure`. -/
theorem trajMeasure_def {S : ℕ} {ℬ : Fin S → Type*} [∀ r, MeasurableSpace (ℬ r)]
    [MeasurableSpace (Equiv.Perm (Fin S))] (Q : ∀ r, Measure (ℬ r)) :
    trajMeasure Q = Measure.infinitePi (fun _ : ℕ ↦ stepMeasure Q) := by rfl

/-- `trajMeasure Q` is a probability measure whenever each domain minibatch law `Q r` is a
probability measure. -/
instance instIsProbabilityMeasureTrajMeasure {S : ℕ} {ℬ : Fin S → Type*}
    [∀ r, MeasurableSpace (ℬ r)] [MeasurableSpace (Equiv.Perm (Fin S))]
    (Q : ∀ r, Measure (ℬ r)) [∀ r, IsProbabilityMeasure (Q r)] :
    IsProbabilityMeasure (trajMeasure Q) := by rw [trajMeasure_def]; infer_instance

/-- Stochastic parameter trajectory `(θ_t)_{t ∈ ℕ}` generated by DGSAM from initial parameter
`θ₀` along a sample path `ω : ℕ → Equiv.Perm (Fin S) × (∀ r, ℬ r)`. -/
def dgsamTraj {S : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℬ : Fin S → Type*} (hS : 0 < S) (batchGrad : ∀ r, ℬ r → E → E) (ρ γ : ℝ) (θ₀ : E)
    (ω : ℕ → Equiv.Perm (Fin S) × (∀ r, ℬ r)) : ℕ → E
  | 0 => θ₀
  | t + 1 => dgsamStep hS batchGrad ρ γ (dgsamTraj hS batchGrad ρ γ θ₀ ω t) (ω t).1 (ω t).2

/-- Initial iterate of `dgsamTraj`. -/
@[simp] theorem dgsamTraj_zero {S : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℬ : Fin S → Type*} (hS : 0 < S) (batchGrad : ∀ r, ℬ r → E → E) (ρ γ : ℝ) (θ₀ : E)
    (ω : ℕ → Equiv.Perm (Fin S) × (∀ r, ℬ r)) :
    dgsamTraj hS batchGrad ρ γ θ₀ ω 0 = θ₀ := by rfl

/-- One-step recursion for `dgsamTraj`. -/
@[simp] theorem dgsamTraj_succ {S : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℬ : Fin S → Type*} (hS : 0 < S) (batchGrad : ∀ r, ℬ r → E → E) (ρ γ : ℝ) (θ₀ : E)
    (ω : ℕ → Equiv.Perm (Fin S) × (∀ r, ℬ r)) (t : ℕ) :
    dgsamTraj hS batchGrad ρ γ θ₀ ω (t + 1) =
      dgsamStep hS batchGrad ρ γ (dgsamTraj hS batchGrad ρ γ θ₀ ω t) (ω t).1 (ω t).2 := by rfl

/-- Finite-prefix representation of the `t`-th DGSAM iterate on `Fin t → …`, showing that `θ_t`
depends only on the first `t` step draws `(ω 0, …, ω (t - 1))`. -/
def dgsamFinTraj {S : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℬ : Fin S → Type*} (hS : 0 < S) (batchGrad : ∀ r, ℬ r → E → E) (ρ γ : ℝ) (θ₀ : E) :
    ∀ t : ℕ, (Fin t → Equiv.Perm (Fin S) × (∀ r, ℬ r)) → E
  | 0, _ => θ₀
  | t + 1, u =>
    dgsamStep hS batchGrad ρ γ (dgsamFinTraj hS batchGrad ρ γ θ₀ t (Fin.init u))
      (u (Fin.last t)).1 (u (Fin.last t)).2

/-- Initial value of `dgsamFinTraj`. -/
@[simp] theorem dgsamFinTraj_zero {S : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℬ : Fin S → Type*} (hS : 0 < S) (batchGrad : ∀ r, ℬ r → E → E) (ρ γ : ℝ) (θ₀ : E)
    (u : Fin 0 → Equiv.Perm (Fin S) × (∀ r, ℬ r)) :
    dgsamFinTraj hS batchGrad ρ γ θ₀ 0 u = θ₀ := by rfl

/-- Successor recursion of `dgsamFinTraj`. -/
@[simp] theorem dgsamFinTraj_succ {S : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℬ : Fin S → Type*} (hS : 0 < S) (batchGrad : ∀ r, ℬ r → E → E) (ρ γ : ℝ) (θ₀ : E)
    (t : ℕ) (u : Fin (t + 1) → Equiv.Perm (Fin S) × (∀ r, ℬ r)) :
    dgsamFinTraj hS batchGrad ρ γ θ₀ (t + 1) u =
      dgsamStep hS batchGrad ρ γ (dgsamFinTraj hS batchGrad ρ γ θ₀ t (Fin.init u))
        (u (Fin.last t)).1 (u (Fin.last t)).2 := by rfl

private def prefixProj {α : Type*} (t : ℕ) (ω : ℕ → α) : Fin t → α := fun i ↦ ω i.1

private lemma measurable_prefixProj {α : Type*} [MeasurableSpace α] (t : ℕ) :
    Measurable (prefixProj (α := α) t) :=
  measurable_pi_iff.2 fun i : Fin t ↦ measurable_pi_apply i.1

private lemma dgsamTraj_eq_dgsamFinTraj {S : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ℬ : Fin S → Type*} (hS : 0 < S) (batchGrad : ∀ r, ℬ r → E → E)
    (ρ γ : ℝ) (θ₀ : E) (ω : ℕ → Equiv.Perm (Fin S) × (∀ r, ℬ r)) (t : ℕ) :
    dgsamTraj hS batchGrad ρ γ θ₀ ω t = dgsamFinTraj hS batchGrad ρ γ θ₀ t (prefixProj t ω) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [dgsamTraj_succ, ih, dgsamFinTraj_succ]; rfl

private lemma measurePreserving_trajEval {S : ℕ} {ℬ : Fin S → Type*} [∀ r, MeasurableSpace (ℬ r)]
    [MeasurableSpace (Equiv.Perm (Fin S))] (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] (t : ℕ) :
    MeasurePreserving (Function.eval t) (trajMeasure Q) (stepMeasure Q) := by
  rw [trajMeasure_def]; exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stepMeasure Q) t

private lemma measurePreserving_prefixProj {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (t : ℕ) :
    MeasurePreserving (prefixProj t) (Measure.infinitePi fun _ : ℕ ↦ μ)
      (Measure.pi fun _ : Fin t ↦ μ) := by
  refine ⟨measurable_prefixProj t, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_prefixProj t) (MeasurableSet.univ_pi hs)]
  let s' : ℕ → Set α := fun n ↦ if hn : n < t then s ⟨n, hn⟩ else Set.univ
  have hpre : prefixProj t ⁻¹' Set.univ.pi s = Set.pi (Finset.range t) s' := by
    ext ω; constructor
    · intro h n hn
      have hnt : n < t := Finset.mem_range.mp hn
      simpa [prefixProj, s', hnt] using h ⟨n, hnt⟩ (Set.mem_univ _)
    · intro h i _
      simpa [prefixProj, s', i.2] using h i.1 (Finset.mem_range.mpr i.2)
  have hs' : ∀ n ∈ Finset.range t, MeasurableSet (s' n) := fun n hn ↦ by
    have hnt : n < t := Finset.mem_range.mp hn; simpa [s', hnt] using hs ⟨n, hnt⟩
  rw [hpre, Measure.infinitePi_pi (fun _ : ℕ ↦ μ) hs', ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [s', i.2]

private lemma measurePreserving_stepAndPrefix {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (t : ℕ) :
    MeasurePreserving (fun ω : ℕ → α ↦ (ω t, prefixProj t ω))
      (Measure.infinitePi fun _ : ℕ ↦ μ) (μ.prod (Measure.pi fun _ : Fin t ↦ μ)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ α) (Fin.last t)
  have hmp : MeasurePreserving (e ∘ prefixProj (t + 1))
      (Measure.infinitePi fun _ : ℕ ↦ μ) (μ.prod (Measure.pi fun _ : Fin t ↦ μ)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ μ) (Fin.last t)).comp
      (measurePreserving_prefixProj μ (t + 1))
  convert hmp using 1; ext ω : 1
  exact Prod.ext (by simp [e, prefixProj]) (by ext j; simp [e, prefixProj]; rfl)

/-- **Fubini step-peeling identity**: because step draw `ω t` is independent of the prefix
`(ω 0, …, ω (t - 1))` determining `dgsamTraj … ω t`, integrating `Φ (ω t, dgsamTraj … ω t)`
against `trajMeasure Q` equals iterating the conditional `stepMeasure Q` expectation inside the
outer `trajMeasure Q` expectation. -/
theorem integral_trajMeasure_step_peel {S : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ℬ : Fin S → Type*} [∀ r, MeasurableSpace (ℬ r)]
    [MeasurableSpace (Equiv.Perm (Fin S))] (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] (batchGrad : ∀ r, ℬ r → E → E) (ρ γ : ℝ) (θ₀ : E) (t : ℕ)
    {Φ : (Equiv.Perm (Fin S) × (∀ r, ℬ r)) × E → ℝ}
    (hΦ_meas : AEStronglyMeasurable
      (fun q : (Equiv.Perm (Fin S) × (∀ r, ℬ r)) ×
          (Fin t → Equiv.Perm (Fin S) × (∀ r, ℬ r)) ↦
        Φ (q.1, dgsamFinTraj hS batchGrad ρ γ θ₀ t q.2))
      ((stepMeasure Q).prod (Measure.pi fun _ : Fin t ↦ stepMeasure Q)))
    (hΦ_int : Integrable (fun ω ↦ Φ (ω t, dgsamTraj hS batchGrad ρ γ θ₀ ω t)) (trajMeasure Q)) :
    Integrable
        (fun ω ↦ ∫ p, Φ (p, dgsamTraj hS batchGrad ρ γ θ₀ ω t) ∂(stepMeasure Q))
        (trajMeasure Q) ∧
      ∫ ω, Φ (ω t, dgsamTraj hS batchGrad ρ γ θ₀ ω t) ∂(trajMeasure Q) =
        ∫ ω, (∫ p, Φ (p, dgsamTraj hS batchGrad ρ γ θ₀ ω t) ∂(stepMeasure Q))
          ∂(trajMeasure Q) := by
  let α := Equiv.Perm (Fin S) × (∀ r, ℬ r)
  let πt : Measure (Fin t → α) := Measure.pi fun _ : Fin t ↦ stepMeasure Q
  let ψ : α × (Fin t → α) → ℝ := fun q ↦ Φ (q.1, dgsamFinTraj hS batchGrad ρ γ θ₀ t q.2)
  have hmp1 : MeasurePreserving (fun ω : ℕ → α ↦ (ω t, prefixProj t ω))
      (trajMeasure Q) ((stepMeasure Q).prod πt) := by
    rw [trajMeasure_def]; exact measurePreserving_stepAndPrefix (stepMeasure Q) t
  have hmp0 : MeasurePreserving (prefixProj t) (trajMeasure Q) πt := by
    rw [trajMeasure_def]; exact measurePreserving_prefixProj (stepMeasure Q) t
  have hcomp_eq : (fun ω ↦ Φ (ω t, dgsamTraj hS batchGrad ρ γ θ₀ ω t)) =
      ψ ∘ fun ω ↦ (ω t, prefixProj t ω) := by ext ω; simp [ψ, dgsamTraj_eq_dgsamFinTraj]
  have hψ_int : Integrable ψ ((stepMeasure Q).prod πt) := by
    rw [← hmp1.map_eq]
    exact (integrable_map_measure (hmp1.map_eq.symm ▸ hΦ_meas)
      hmp1.measurable.aemeasurable).mpr (hcomp_eq ▸ hΦ_int)
  have houter_int : Integrable (fun u : Fin t → α ↦ ∫ p, ψ (p, u) ∂(stepMeasure Q)) πt :=
    hψ_int.integral_prod_right
  have htraj_int : Integrable
      (fun ω ↦ ∫ p, Φ (p, dgsamTraj hS batchGrad ρ γ θ₀ ω t) ∂(stepMeasure Q))
      (trajMeasure Q) := by
    rw [show (fun ω ↦ ∫ p, Φ (p, dgsamTraj hS batchGrad ρ γ θ₀ ω t) ∂(stepMeasure Q)) =
        (fun u : Fin t → α ↦ ∫ p, ψ (p, u) ∂(stepMeasure Q)) ∘ prefixProj t from by
      ext ω; simp [ψ, dgsamTraj_eq_dgsamFinTraj]]
    exact hmp0.integrable_comp_of_integrable houter_int
  refine ⟨htraj_int, ?_⟩
  calc
    ∫ ω, Φ (ω t, dgsamTraj hS batchGrad ρ γ θ₀ ω t) ∂(trajMeasure Q)
      = ∫ ω, ψ (ω t, prefixProj t ω) ∂(trajMeasure Q) := by simp [ψ, dgsamTraj_eq_dgsamFinTraj]
    _ = ∫ q, ψ q ∂((stepMeasure Q).prod πt) := by
        rw [← hmp1.map_eq,
          integral_map hmp1.measurable.aemeasurable (hmp1.map_eq.symm ▸ hΦ_meas)]
    _ = ∫ u, (∫ p, ψ (p, u) ∂(stepMeasure Q)) ∂πt := integral_prod_symm ψ hψ_int
    _ = ∫ ω, (∫ p, ψ (p, prefixProj t ω) ∂(stepMeasure Q)) ∂(trajMeasure Q) := by
        rw [← hmp0.map_eq, integral_map hmp0.measurable.aemeasurable
          (hmp0.map_eq.symm ▸ houter_int.aestronglyMeasurable)]
    _ = ∫ ω, (∫ p, Φ (p, dgsamTraj hS batchGrad ρ γ θ₀ ω t) ∂(stepMeasure Q))
          ∂(trajMeasure Q) := by simp [ψ, dgsamTraj_eq_dgsamFinTraj]

end TrajectorySpace

/-! ### Hilbert-space moment, loss, and gradient integrability of `dgsamTraj` -/

section TrajectoryIntegrability

variable {S : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ℬ : Fin S → Type*} [∀ r, MeasurableSpace (ℬ r)]
  [MeasurableSpace (Equiv.Perm (Fin S))] [MeasurableSingletonClass (Equiv.Perm (Fin S))]

private lemma aestronglyMeasurable_dgsamFinTraj (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ} (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (hIntGrad : ∀ r θ, Integrable (fun b ↦ batchGrad r b θ) (Q r)) (ρ γ : ℝ) (θ₀ : E) (t : ℕ) :
    AEStronglyMeasurable (dgsamFinTraj hS batchGrad ρ γ θ₀ t)
      (Measure.pi fun _ : Fin t ↦ stepMeasure Q) := by
  induction t with
  | zero => exact aestronglyMeasurable_const
  | succ t ih =>
    have hprod := aestronglyMeasurable_dgsamStep_prod hS Q hsmooth hIntGrad ih ρ γ
    have hcomp := hprod.comp_quasiMeasurePreserving
      (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ stepMeasure Q)
        (Fin.last t)).quasiMeasurePreserving
    refine hcomp.congr (Eventually.of_forall fun u ↦ ?_)
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply, dgsamFinTraj_succ]
    congr 2; ext j : 1; simp [Fin.init]

/-- Strong measurability of the `t`-th DGSAM iterate `ω ↦ dgsamTraj … ω t` on general real inner
product spaces under `trajMeasure Q`. -/
theorem aestronglyMeasurable_dgsamTraj (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ} (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (hIntGrad : ∀ r θ, Integrable (fun b ↦ batchGrad r b θ) (Q r)) (ρ γ : ℝ) (θ₀ : E) (t : ℕ) :
    AEStronglyMeasurable (fun ω ↦ dgsamTraj hS batchGrad ρ γ θ₀ ω t) (trajMeasure Q) := by
  induction t with
  | zero => exact aestronglyMeasurable_const
  | succ t ih =>
    exact aestronglyMeasurable_dgsamStep_comp hS Q hsmooth hIntGrad
      (measurePreserving_trajEval Q t).quasiMeasurePreserving ih ρ γ

omit [MeasurableSingletonClass (Equiv.Perm (Fin S))] in
private lemma measurePreserving_trajBatchEval (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] (t : ℕ) (r : Fin S) :
    MeasurePreserving (fun ω : ℕ → Equiv.Perm (Fin S) × (∀ r', ℬ r') ↦ (ω t).2 r)
      (trajMeasure Q) (Q r) := by
  have hstep : MeasurePreserving (fun p : Equiv.Perm (Fin S) × (∀ r', ℬ r') ↦ p.2 r)
      (stepMeasure Q) (Q r) := by
    rw [stepMeasure_def]; exact (measurePreserving_eval Q r).comp measurePreserving_snd
  exact hstep.comp (measurePreserving_trajEval Q t)

omit [∀ r, MeasurableSpace (ℬ r)] [MeasurableSpace (Equiv.Perm (Fin S))]
  [MeasurableSingletonClass (Equiv.Perm (Fin S))] in
private lemma norm_dgsamGrad_sq_le_at_base (hS : 0 < S) {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ} (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (σ : Equiv.Perm (Fin S)) (b : ∀ r, ℬ r) (ρ : ℝ) (θ₀ θ : E) (j : Fin (S + 1)) :
    ‖dgsamGrad hS batchGrad σ b ρ θ j‖ ^ 2 ≤
      2 * (∑ r : Fin S, ‖batchGrad r (b r) θ₀‖ ^ 2) +
        4 * (L * ((S : ℝ) * |ρ|)) ^ 2 + 4 * L ^ 2 * ‖θ - θ₀‖ ^ 2 := by
  let r := σ (stepDomainIdx hS j)
  let θp := dgsamPerturb batchGrad σ b ρ θ j.1
  have hs := batchLSmooth_iff.mp hsmooth r (b r)
  have hp_sq : ‖θp - θ‖ ^ 2 ≤ ((S : ℝ) * |ρ|) ^ 2 := by
    simpa [mul_pow, sq_abs] using norm_dgsamPerturb_sub_sq_le batchGrad σ b ρ θ j.1
  have hp_norm : ‖θp - θ‖ ≤ (S : ℝ) * |ρ| := by
    have hnn : 0 ≤ (S : ℝ) * |ρ| := mul_nonneg (Nat.cast_nonneg S) (abs_nonneg ρ)
    nlinarith [norm_nonneg (θp - θ)]
  have htri_p : ‖θp - θ₀‖ ≤ (S : ℝ) * |ρ| + ‖θ - θ₀‖ := by
    have htri := norm_add_le (θp - θ) (θ - θ₀)
    rw [sub_add_sub_cancel] at htri; linarith
  have hlip : ‖dgsamGrad hS batchGrad σ b ρ θ j - batchGrad r (b r) θ₀‖ ≤
      L * ((S : ℝ) * |ρ| + ‖θ - θ₀‖) := by
    rw [dgsamGrad_apply]
    exact (hs.lipschitz θp θ₀).trans (mul_le_mul_of_nonneg_left htri_p hs.nonneg)
  have hg_sq : ‖dgsamGrad hS batchGrad σ b ρ θ j‖ ^ 2 ≤
      2 * ‖batchGrad r (b r) θ₀‖ ^ 2 +
        2 * ‖dgsamGrad hS batchGrad σ b ρ θ j - batchGrad r (b r) θ₀‖ ^ 2 := by
    simpa [add_sub_cancel] using norm_add_sq_le_two_mul_sq_add (batchGrad r (b r) θ₀)
      (dgsamGrad hS batchGrad σ b ρ θ j - batchGrad r (b r) θ₀)
  have hdiff_sq : ‖dgsamGrad hS batchGrad σ b ρ θ j - batchGrad r (b r) θ₀‖ ^ 2 ≤
      2 * (L * ((S : ℝ) * |ρ|)) ^ 2 + 2 * (L ^ 2 * ‖θ - θ₀‖ ^ 2) := by
    have h1 : ‖dgsamGrad hS batchGrad σ b ρ θ j - batchGrad r (b r) θ₀‖ ^ 2 ≤
        (L * ((S : ℝ) * |ρ|) + L * ‖θ - θ₀‖) ^ 2 := by
      simpa [mul_add] using pow_le_pow_left₀ (norm_nonneg _) hlip 2
    nlinarith [sq_nonneg (L * ((S : ℝ) * |ρ|) - L * ‖θ - θ₀‖)]
  have hr_le : ‖batchGrad r (b r) θ₀‖ ^ 2 ≤ ∑ r' : Fin S, ‖batchGrad r' (b r') θ₀‖ ^ 2 :=
    Finset.single_le_sum (f := fun r' ↦ ‖batchGrad r' (b r') θ₀‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
  linarith

/-- Second-moment displacement integrability `Integrable (fun ω ↦ ‖dgsamTraj … ω t - θ₀‖ ^ 2)`
under `trajMeasure Q` for every iterate `t : ℕ`. -/
theorem integrable_dgsamTraj_sub_norm_sq (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ} (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (hIntGrad : ∀ r θ, Integrable (fun b ↦ batchGrad r b θ) (Q r))
    (hIntGradSq : ∀ r θ, Integrable (fun b ↦ ‖batchGrad r b θ‖ ^ 2) (Q r))
    (ρ γ : ℝ) (θ₀ : E) (t : ℕ) :
    Integrable (fun ω ↦ ‖dgsamTraj hS batchGrad ρ γ θ₀ ω t - θ₀‖ ^ 2) (trajMeasure Q) := by
  induction t with
  | zero => simp
  | succ t ih =>
    let c : ℝ := γ * ((S : ℝ) / ((S : ℝ) + 1))
    have hsumSq_int : Integrable
        (fun ω ↦ ∑ r : Fin S, ‖batchGrad r ((ω t).2 r) θ₀‖ ^ 2) (trajMeasure Q) :=
      integrable_finsetSum Finset.univ fun r _ ↦
        (measurePreserving_trajBatchEval Q t r).integrable_comp_of_integrable (hIntGradSq r θ₀)
    let B : (ℕ → Equiv.Perm (Fin S) × (∀ r, ℬ r)) → ℝ := fun ω ↦
      2 * (∑ r : Fin S, ‖batchGrad r ((ω t).2 r) θ₀‖ ^ 2) +
        4 * (L * ((S : ℝ) * |ρ|)) ^ 2 +
        4 * L ^ 2 * ‖dgsamTraj hS batchGrad ρ γ θ₀ ω t - θ₀‖ ^ 2
    have hB_int : Integrable B (trajMeasure Q) :=
      ((hsumSq_int.const_mul 2).add (integrable_const _)).add (ih.const_mul (4 * L ^ 2))
    have hdom_int : Integrable
        (fun ω ↦ 2 * ‖dgsamTraj hS batchGrad ρ γ θ₀ ω t - θ₀‖ ^ 2 +
          2 * c ^ 2 * ((S + 1 : ℕ) : ℝ) ^ 2 * B ω) (trajMeasure Q) :=
      (ih.const_mul 2).add (hB_int.const_mul (2 * c ^ 2 * ((S + 1 : ℕ) : ℝ) ^ 2))
    have hasm : AEStronglyMeasurable
        (fun ω ↦ ‖dgsamTraj hS batchGrad ρ γ θ₀ ω (t + 1) - θ₀‖ ^ 2) (trajMeasure Q) :=
      (((aestronglyMeasurable_dgsamTraj hS Q hsmooth hIntGrad ρ γ θ₀ (t + 1)).sub
        aestronglyMeasurable_const).norm.aemeasurable.pow_const 2).aestronglyMeasurable
    refine hdom_int.mono' hasm (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), dgsamTraj_succ, dgsamStep_apply]
    let d := dgsamTraj hS batchGrad ρ γ θ₀ ω t - θ₀
    let s := ∑ j : Fin (S + 1),
      dgsamGrad hS batchGrad (ω t).1 (ω t).2 ρ (dgsamTraj hS batchGrad ρ γ θ₀ ω t) j
    have hsub_eq : dgsamTraj hS batchGrad ρ γ θ₀ ω t - c • s - θ₀ = d + -(c • s) := by
      dsimp [d]; abel
    have h1 : ‖d + -(c • s)‖ ^ 2 ≤ 2 * ‖d‖ ^ 2 + 2 * (c ^ 2 * ‖s‖ ^ 2) :=
      (norm_add_sq_le_two_mul_sq_add d (-(c • s))).trans_eq
        (by rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs])
    have hs_sq : ‖s‖ ^ 2 ≤ ((S + 1 : ℕ) : ℝ) ^ 2 * B ω := by
      refine (norm_sum_sq_le_card_mul_sum_sq Finset.univ _).trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
      refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ norm_dgsamGrad_sq_le_at_base hS hsmooth
          (ω t).1 (ω t).2 ρ θ₀ (dgsamTraj hS batchGrad ρ γ θ₀ ω t) j)
        (Nat.cast_nonneg (S + 1))).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← sq]
    change ‖dgsamTraj hS batchGrad ρ γ θ₀ ω t - c • s - θ₀‖ ^ 2 ≤ _
    rw [hsub_eq]; nlinarith [sq_nonneg c]

/-- Integrability of the total expected domain loss `totalDomLoss Q batchLoss` along the DGSAM
trajectory `dgsamTraj` on any complete real inner product space. -/
theorem integrable_dgsamTraj_totalDomLoss [CompleteSpace E] (hS : 0 < S)
    (Q : ∀ r, Measure (ℬ r)) [∀ r, IsProbabilityMeasure (Q r)]
    {batchLoss : ∀ r, ℬ r → E → ℝ} {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ}
    (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (hIntLoss : ∀ r θ, Integrable (fun b ↦ batchLoss r b θ) (Q r))
    (hIntGrad : ∀ r θ, Integrable (fun b ↦ batchGrad r b θ) (Q r))
    (hIntGradSq : ∀ r θ, Integrable (fun b ↦ ‖batchGrad r b θ‖ ^ 2) (Q r))
    (ρ γ : ℝ) (θ₀ : E) (t : ℕ) :
    Integrable (fun ω ↦ totalDomLoss Q batchLoss (dgsamTraj hS batchGrad ρ γ θ₀ ω t))
      (trajMeasure Q) := by
  have hTot := hsmooth.totalDomLoss hS Q hIntLoss hIntGrad
  have hDisp := integrable_dgsamTraj_sub_norm_sq hS Q hsmooth hIntGrad hIntGradSq ρ γ θ₀ t
  let f := totalDomLoss Q batchLoss
  let g₀ := totalDomGrad Q batchGrad θ₀
  have hdom : Integrable
      (fun ω ↦ |f θ₀| + ‖g₀‖ * (1 + ‖dgsamTraj hS batchGrad ρ γ θ₀ ω t - θ₀‖ ^ 2) +
        L / 2 * ‖dgsamTraj hS batchGrad ρ γ θ₀ ω t - θ₀‖ ^ 2) (trajMeasure Q) :=
    ((integrable_const _).add (((integrable_const 1).add hDisp).const_mul ‖g₀‖)).add
      (hDisp.const_mul (L / 2))
  have hasm := hTot.continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_dgsamTraj hS Q hsmooth hIntGrad ρ γ θ₀ t)
  refine hdom.mono' hasm (Eventually.of_forall fun ω ↦ ?_)
  let θ := dgsamTraj hS batchGrad ρ γ θ₀ ω t
  rw [Real.norm_eq_abs]
  have hquad := hTot.abs_sub_sub_inner_le θ₀ θ
  have hcs : |⟪g₀, θ - θ₀⟫| ≤ ‖g₀‖ * ‖θ - θ₀‖ := abs_real_inner_le_norm g₀ (θ - θ₀)
  have h1 : ‖θ - θ₀‖ ≤ 1 + ‖θ - θ₀‖ ^ 2 := by
    nlinarith [sq_nonneg (‖θ - θ₀‖ - 1), norm_nonneg (θ - θ₀)]
  have hmul : ‖g₀‖ * ‖θ - θ₀‖ ≤ ‖g₀‖ * (1 + ‖θ - θ₀‖ ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (norm_nonneg g₀)
  have habs : |f θ| ≤ |f θ₀| + |⟪g₀, θ - θ₀⟫| + |f θ - f θ₀ - ⟪g₀, θ - θ₀⟫| := by
    have hsplit : f θ = (f θ₀ + ⟪g₀, θ - θ₀⟫) + (f θ - f θ₀ - ⟪g₀, θ - θ₀⟫) := by ring
    have ha1 := abs_add_le (f θ₀ + ⟪g₀, θ - θ₀⟫) (f θ - f θ₀ - ⟪g₀, θ - θ₀⟫)
    have ha2 := abs_add_le (f θ₀) ⟪g₀, θ - θ₀⟫
    rw [← hsplit] at ha1; linarith
  change |f θ| ≤ |f θ₀| + ‖g₀‖ * (1 + ‖θ - θ₀‖ ^ 2) + L / 2 * ‖θ - θ₀‖ ^ 2
  linarith

/-- Second-moment integrability `Integrable (fun ω ↦ ‖totalDomGrad … (dgsamTraj … ω t)‖ ^ 2)`
along the DGSAM trajectory on any complete real inner product space. -/
theorem integrable_dgsamTraj_totalDomGrad_norm_sq [CompleteSpace E] (hS : 0 < S)
    (Q : ∀ r, Measure (ℬ r)) [∀ r, IsProbabilityMeasure (Q r)]
    {batchLoss : ∀ r, ℬ r → E → ℝ} {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ}
    (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (hIntLoss : ∀ r θ, Integrable (fun b ↦ batchLoss r b θ) (Q r))
    (hIntGrad : ∀ r θ, Integrable (fun b ↦ batchGrad r b θ) (Q r))
    (hIntGradSq : ∀ r θ, Integrable (fun b ↦ ‖batchGrad r b θ‖ ^ 2) (Q r))
    (ρ γ : ℝ) (θ₀ : E) (t : ℕ) :
    Integrable (fun ω ↦ ‖totalDomGrad Q batchGrad (dgsamTraj hS batchGrad ρ γ θ₀ ω t)‖ ^ 2)
      (trajMeasure Q) := by
  have hTot := hsmooth.totalDomLoss hS Q hIntLoss hIntGrad
  have hDisp := integrable_dgsamTraj_sub_norm_sq hS Q hsmooth hIntGrad hIntGradSq ρ γ θ₀ t
  let g := totalDomGrad Q batchGrad
  have hdom : Integrable
      (fun ω ↦ 2 * ‖g θ₀‖ ^ 2 + 2 * L ^ 2 * ‖dgsamTraj hS batchGrad ρ γ θ₀ ω t - θ₀‖ ^ 2)
      (trajMeasure Q) := (integrable_const _).add (hDisp.const_mul (2 * L ^ 2))
  have hasm := ((hTot.continuous_grad.comp_aestronglyMeasurable
    (aestronglyMeasurable_dgsamTraj hS Q hsmooth hIntGrad ρ γ θ₀ t)).norm.aemeasurable.pow_const
      2).aestronglyMeasurable
  refine hdom.mono' hasm (Eventually.of_forall fun ω ↦ ?_)
  let θ := dgsamTraj hS batchGrad ρ γ θ₀ ω t
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖g θ‖ ^ 2 ≤ 2 * ‖g θ₀‖ ^ 2 + 2 * ‖g θ - g θ₀‖ ^ 2 := by
    have h := norm_add_sq_le_two_mul_sq_add (g θ₀) (g θ - g θ₀)
    rwa [add_sub_cancel] at h
  have h2 : ‖g θ - g θ₀‖ ^ 2 ≤ L ^ 2 * ‖θ - θ₀‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hTot.lipschitz θ θ₀) 2
  change ‖g θ‖ ^ 2 ≤ 2 * ‖g θ₀‖ ^ 2 + 2 * L ^ 2 * ‖θ - θ₀‖ ^ 2
  linarith

/-- First-moment integrability `Integrable (fun ω ↦ ‖totalDomGrad … (dgsamTraj … ω t)‖)` along
the DGSAM trajectory on any complete real inner product space. -/
theorem integrable_dgsamTraj_totalDomGrad_norm [CompleteSpace E] (hS : 0 < S)
    (Q : ∀ r, Measure (ℬ r)) [∀ r, IsProbabilityMeasure (Q r)]
    {batchLoss : ∀ r, ℬ r → E → ℝ} {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ}
    (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (hIntLoss : ∀ r θ, Integrable (fun b ↦ batchLoss r b θ) (Q r))
    (hIntGrad : ∀ r θ, Integrable (fun b ↦ batchGrad r b θ) (Q r))
    (hIntGradSq : ∀ r θ, Integrable (fun b ↦ ‖batchGrad r b θ‖ ^ 2) (Q r))
    (ρ γ : ℝ) (θ₀ : E) (t : ℕ) :
    Integrable (fun ω ↦ ‖totalDomGrad Q batchGrad (dgsamTraj hS batchGrad ρ γ θ₀ ω t)‖)
      (trajMeasure Q) := by
  have hTot := hsmooth.totalDomLoss hS Q hIntLoss hIntGrad
  have hSq := integrable_dgsamTraj_totalDomGrad_norm_sq hS Q hsmooth hIntLoss hIntGrad
    hIntGradSq ρ γ θ₀ t
  have hasm := (hTot.continuous_grad.comp_aestronglyMeasurable
    (aestronglyMeasurable_dgsamTraj hS Q hsmooth hIntGrad ρ γ θ₀ t)).norm
  refine ((integrable_const 1).add hSq).mono' hasm (Eventually.of_forall fun ω ↦ ?_)
  let v := ‖totalDomGrad Q batchGrad (dgsamTraj hS batchGrad ρ γ θ₀ ω t)‖
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  change v ≤ 1 + v ^ 2; nlinarith [sq_nonneg (v - 1)]

end TrajectoryIntegrability

/-! ### Conditional descent, trajectory expectation recursion, and finite-horizon rate bounds
(`Appendix D.3`, `eq:fnormineq`, `eq:expectation_ineq`) -/

section ConditionalDescentAndRecursion

variable {S : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℬ : Fin S → Type*} [∀ r, MeasurableSpace (ℬ r)]
  [MeasurableSpace (Equiv.Perm (Fin S))] [MeasurableSingletonClass (Equiv.Perm (Fin S))]

private lemma integrable_step_totalDomLoss_sub (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ} (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (hIntLoss : ∀ r θ, Integrable (fun b ↦ batchLoss r b θ) (Q r))
    (hIntGrad : ∀ r θ, Integrable (fun b ↦ batchGrad r b θ) (Q r))
    (hIntGradSq : ∀ r θ, Integrable (fun b ↦ ‖batchGrad r b θ‖ ^ 2) (Q r))
    (ρ γ : ℝ) (θ θ_star : E) :
    Integrable
      (fun p ↦ totalDomLoss Q batchLoss (dgsamStep hS batchGrad ρ γ θ p.1 p.2) -
        totalDomLoss Q batchLoss θ_star) (stepMeasure Q) := by
  have hTot := hsmooth.totalDomLoss hS Q hIntLoss hIntGrad
  let c : ℝ := γ * ((S : ℝ) / ((S : ℝ) + 1))
  let f := totalDomLoss Q batchLoss
  let G := totalDomGrad Q batchGrad θ
  have hsumSq : Integrable
      (fun p ↦ ∑ j : Fin (S + 1), ‖dgsamGrad hS batchGrad p.1 p.2 ρ θ j‖ ^ 2) (stepMeasure Q) :=
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_dgsamGrad_norm_sq hS Q hsmooth hIntGrad (fun r ↦ hIntGradSq r θ) ρ j
  let dispSq : Equiv.Perm (Fin S) × (∀ r, ℬ r) → ℝ := fun p ↦
    c ^ 2 * ((S + 1 : ℕ) : ℝ) * ∑ j : Fin (S + 1), ‖dgsamGrad hS batchGrad p.1 p.2 ρ θ j‖ ^ 2
  have hdisp_int : Integrable dispSq (stepMeasure Q) :=
    hsumSq.const_mul (c ^ 2 * ((S + 1 : ℕ) : ℝ))
  have hdom : Integrable
      (fun p ↦ |f θ - f θ_star| + ‖G‖ * (1 + dispSq p) + L / 2 * dispSq p) (stepMeasure Q) :=
    ((integrable_const _).add (((integrable_const 1).add hdisp_int).const_mul ‖G‖)).add
      (hdisp_int.const_mul (L / 2))
  have hstep_asm : AEStronglyMeasurable
      (fun p : Equiv.Perm (Fin S) × (∀ r, ℬ r) ↦ dgsamStep hS batchGrad ρ γ θ p.1 p.2)
      (stepMeasure Q) :=
    aestronglyMeasurable_dgsamStep_comp hS Q hsmooth hIntGrad
      (QuasiMeasurePreserving.id (stepMeasure Q)) (aestronglyMeasurable_const (b := θ)) ρ γ
  have hasm := (hTot.continuous.comp_aestronglyMeasurable hstep_asm).sub
    (aestronglyMeasurable_const (b := f θ_star))
  refine hdom.mono' hasm (Eventually.of_forall fun p ↦ ?_)
  let θ' := dgsamStep hS batchGrad ρ γ θ p.1 p.2
  rw [Real.norm_eq_abs]
  have hd_sq : ‖θ' - θ‖ ^ 2 ≤ dispSq p := by
    dsimp [θ', dispSq]
    rw [dgsamStep_apply, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
    simpa using norm_sum_sq_le_card_mul_sum_sq Finset.univ
      (fun j : Fin (S + 1) ↦ dgsamGrad hS batchGrad p.1 p.2 ρ θ j)
  have h1 : ‖θ' - θ‖ ≤ 1 + dispSq p := by
    nlinarith [sq_nonneg (‖θ' - θ‖ - 1), norm_nonneg (θ' - θ)]
  have hquad := hTot.abs_sub_sub_inner_le θ θ'
  have hcs : |⟪G, θ' - θ⟫| ≤ ‖G‖ * (1 + dispSq p) :=
    (abs_real_inner_le_norm G (θ' - θ)).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg G))
  have hL2 : L / 2 * ‖θ' - θ‖ ^ 2 ≤ L / 2 * dispSq p :=
    mul_le_mul_of_nonneg_left hd_sq (div_nonneg hTot.nonneg zero_le_two)
  have habs : |f θ' - f θ_star| ≤
      |f θ - f θ_star| + |⟪G, θ' - θ⟫| + |f θ' - f θ - ⟪G, θ' - θ⟫| := by
    have hsplit : f θ' - f θ_star =
        (f θ - f θ_star + ⟪G, θ' - θ⟫) + (f θ' - f θ - ⟪G, θ' - θ⟫) := by ring
    have ha1 := abs_add_le (f θ - f θ_star + ⟪G, θ' - θ⟫) (f θ' - f θ - ⟪G, θ' - θ⟫)
    have ha2 := abs_add_le (f θ - f θ_star) ⟪G, θ' - θ⟫
    rw [← hsplit] at ha1; linarith
  change |f θ' - f θ_star| ≤ |f θ - f θ_star| + ‖G‖ * (1 + dispSq p) + L / 2 * dispSq p
  linarith

/-- **One-step conditional expected descent of DGSAM**: under batch `L`-smoothness and the
Expected Residual condition, a single DGSAM step from `θ` with `0 ≤ ρ` and `0 ≤ γ` satisfies the
one-step expected optimality-gap bound with exact `M₂ * S * L * γ` gradient-norm coupling. -/
theorem dgsamStep_expected_descent (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L ρ γ M₁ M₂ M₃ : ℝ} {θ_star : E}
    (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (her : ExpectedResidual Q batchLoss batchGrad θ_star M₁ M₂ M₃)
    (hIntLoss : ∀ r θ, Integrable (fun b ↦ batchLoss r b θ) (Q r))
    (hIntGrad : ∀ r θ, Integrable (fun b ↦ batchGrad r b θ) (Q r))
    (hIntGradSq : ∀ r θ, Integrable (fun b ↦ ‖batchGrad r b θ‖ ^ 2) (Q r))
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (θ : E) :
    ∫ p, (totalDomLoss Q batchLoss (dgsamStep hS batchGrad ρ γ θ p.1 p.2) -
        totalDomLoss Q batchLoss θ_star) ∂(stepMeasure Q) -
      (totalDomLoss Q batchLoss θ - totalDomLoss Q batchLoss θ_star) ≤
      -(S : ℝ) * γ * (1 - (S : ℝ) * L * ρ / 4 - M₂ * (S : ℝ) * L * γ) *
          ‖totalDomGrad Q batchGrad θ‖ ^ 2 +
        2 * M₁ * L * (S : ℝ) ^ 2 * γ ^ 2 *
          (totalDomLoss Q batchLoss θ - totalDomLoss Q batchLoss θ_star) +
        (S : ℝ) ^ 2 * L * γ * (ρ + (S : ℝ) ^ 2 * L ^ 2 * γ * ρ ^ 2 + M₃ * γ) := by
  have hTot := hsmooth.totalDomLoss hS Q hIntLoss hIntGrad
  have hL : 0 ≤ L := hTot.nonneg
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hS1pos : (0 : ℝ) < (S : ℝ) + 1 := by linarith
  let α : ℝ := γ * ((S : ℝ) / ((S : ℝ) + 1))
  have hα : 0 ≤ α := mul_nonneg hγ (div_nonneg hSpos.le hS1pos.le)
  let f := totalDomLoss Q batchLoss
  let G := totalDomGrad Q batchGrad θ
  have hIntL := integrable_step_totalDomLoss_sub hS Q hsmooth hIntLoss hIntGrad hIntGradSq
    ρ γ θ θ_star
  have hIntInner (j : Fin (S + 1)) : Integrable
      (fun p ↦ ⟪dgsamGrad hS batchGrad p.1 p.2 ρ θ j, G⟫) (stepMeasure Q) := by
    simpa [innerSL_apply_apply ℝ, real_inner_comm] using
      (innerSL ℝ G).integrable_comp (integrable_dgsamGrad hS Q hsmooth hIntGrad ρ θ j)
  have hIntSq (j : Fin (S + 1)) : Integrable
      (fun p ↦ ‖dgsamGrad hS batchGrad p.1 p.2 ρ θ j‖ ^ 2) (stepMeasure Q) :=
    integrable_dgsamGrad_norm_sq hS Q hsmooth hIntGrad (fun r ↦ hIntGradSq r θ) ρ j
  have hIntSumInner : Integrable
      (fun p ↦ ∑ j : Fin (S + 1), ⟪dgsamGrad hS batchGrad p.1 p.2 ρ θ j, G⟫) (stepMeasure Q) :=
    integrable_finsetSum Finset.univ fun j _ ↦ hIntInner j
  have hIntSumSq : Integrable
      (fun p ↦ ∑ j : Fin (S + 1), ‖dgsamGrad hS batchGrad p.1 p.2 ρ θ j‖ ^ 2) (stepMeasure Q) :=
    integrable_finsetSum Finset.univ fun j _ ↦ hIntSq j
  let c₂ : ℝ := L / 2 * α ^ 2 * ((S : ℝ) + 1)
  have hc₂ : 0 ≤ c₂ :=
    mul_nonneg (mul_nonneg (div_nonneg hL zero_le_two) (sq_nonneg α)) hS1pos.le
  have hInt1 : Integrable (fun _ : Equiv.Perm (Fin S) × (∀ r, ℬ r) ↦ f θ - f θ_star)
      (stepMeasure Q) := integrable_const _
  have hInt2 : Integrable
      (fun p ↦ α * ∑ j : Fin (S + 1), ⟪dgsamGrad hS batchGrad p.1 p.2 ρ θ j, G⟫)
      (stepMeasure Q) := hIntSumInner.const_mul α
  have hInt12 : Integrable
      (fun p ↦ (f θ - f θ_star) -
        α * ∑ j : Fin (S + 1), ⟪dgsamGrad hS batchGrad p.1 p.2 ρ θ j, G⟫)
      (stepMeasure Q) := hInt1.sub hInt2
  have hInt3 : Integrable
      (fun p ↦ c₂ * ∑ j : Fin (S + 1), ‖dgsamGrad hS batchGrad p.1 p.2 ρ θ j‖ ^ 2)
      (stepMeasure Q) := hIntSumSq.const_mul c₂
  have hIntR : Integrable
      (fun p ↦ (f θ - f θ_star) -
        α * ∑ j : Fin (S + 1), ⟪dgsamGrad hS batchGrad p.1 p.2 ρ θ j, G⟫ +
        c₂ * ∑ j : Fin (S + 1), ‖dgsamGrad hS batchGrad p.1 p.2 ρ θ j‖ ^ 2)
      (stepMeasure Q) := hInt12.add hInt3
  have hpt (p : Equiv.Perm (Fin S) × (∀ r, ℬ r)) :
      f (dgsamStep hS batchGrad ρ γ θ p.1 p.2) - f θ_star ≤
        (f θ - f θ_star) -
          α * (∑ j : Fin (S + 1), ⟪dgsamGrad hS batchGrad p.1 p.2 ρ θ j, G⟫) +
          c₂ * (∑ j : Fin (S + 1), ‖dgsamGrad hS batchGrad p.1 p.2 ρ θ j‖ ^ 2) := by
    let s := ∑ j : Fin (S + 1), dgsamGrad hS batchGrad p.1 p.2 ρ θ j
    have hsub : dgsamStep hS batchGrad ρ γ θ p.1 p.2 - θ = -(α • s) := by
      rw [dgsamStep_apply, sub_sub_cancel_left]
    have hsm := hTot.apply_le_add_inner_add_div_norm_sq θ (dgsamStep hS batchGrad ρ γ θ p.1 p.2)
    rw [hsub] at hsm
    have hinner : ⟪G, -(α • s)⟫ =
        -(α * ∑ j : Fin (S + 1), ⟪dgsamGrad hS batchGrad p.1 p.2 ρ θ j, G⟫) := by
      rw [inner_neg_right, inner_smul_right, real_inner_comm, sum_inner]
    have hnsq : L / 2 * ‖-(α • s)‖ ^ 2 ≤
        c₂ * ∑ j : Fin (S + 1), ‖dgsamGrad hS batchGrad p.1 p.2 ρ θ j‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hα, mul_pow, ← mul_assoc]
      refine (mul_le_mul_of_nonneg_left (norm_sum_sq_le_card_mul_sum_sq Finset.univ _)
        (mul_nonneg (div_nonneg hL zero_le_two) (sq_nonneg α))).trans_eq ?_
      simp [c₂, Nat.cast_add, Nat.cast_one, mul_assoc]
    change f (dgsamStep hS batchGrad ρ γ θ p.1 p.2) ≤ f θ + ⟪G, -(α • s)⟫ + L / 2 * ‖-(α • s)‖ ^ 2
      at hsm
    linarith
  have hint_le := integral_mono hIntL hIntR hpt
  rw [integral_add hInt12 hInt3, integral_sub hInt1 hInt2, integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ (fun j _ ↦ hIntInner j),
    integral_finsetSum Finset.univ (fun j _ ↦ hIntSq j)] at hint_le
  have hcard : ∀ c : ℝ, (∑ _ : Fin (S + 1), c) = ((S : ℝ) + 1) * c := fun c ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
  have hsum_inner : ((S : ℝ) + 1) *
      (-(S : ℝ) * L * ρ + (1 - (S : ℝ) * L * ρ / 4) * ‖G‖ ^ 2) ≤
      ∑ j : Fin (S + 1), ∫ p, ⟪dgsamGrad hS batchGrad p.1 p.2 ρ θ j, G⟫ ∂(stepMeasure Q) :=
    (hcard _).symm.le.trans
      (Finset.sum_le_sum fun j _ ↦ lemma_dgsam_grad_inner_lower hS Q hsmooth hρ hIntGrad θ j)
  have hsum_sq : ∑ j : Fin (S + 1),
      (∫ p, ‖dgsamGrad hS batchGrad p.1 p.2 ρ θ j‖ ^ 2 ∂(stepMeasure Q)) ≤
      ((S : ℝ) + 1) * (2 * (S : ℝ) ^ 2 * L ^ 2 * ρ ^ 2 +
        2 * (2 * M₁ * (f θ - f θ_star) + M₂ * ‖G‖ ^ 2 + M₃)) := by
    have her_θ := (expectedResidual_iff.mp her).2.2.2.2 θ
    refine (Finset.sum_le_sum fun j _ ↦
      (lemma_dgsam_grad_sq_bound hS Q hsmooth hIntGrad (fun r ↦ hIntGradSq r θ) ρ j).trans
        (by dsimp only [f, G]; linarith)).trans_eq (hcard _)
  have hα_mul : α * ((S : ℝ) + 1) = (S : ℝ) * γ := by dsimp [α]; field_simp [hS1pos.ne']
  have hc₂_mul : c₂ * ((S : ℝ) + 1) = L * (S : ℝ) ^ 2 * γ ^ 2 / 2 := by
    dsimp [c₂, α]; field_simp [hS1pos.ne']
  have hterm1 : -(α * ∑ j : Fin (S + 1),
        ∫ p, ⟪dgsamGrad hS batchGrad p.1 p.2 ρ θ j, G⟫ ∂(stepMeasure Q)) ≤
      -(S : ℝ) * γ * (-(S : ℝ) * L * ρ + (1 - (S : ℝ) * L * ρ / 4) * ‖G‖ ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hsum_inner hα
    rw [← mul_assoc, hα_mul] at hm
    exact (neg_le_neg hm).trans_eq (by ring)
  have hterm2 : c₂ * ∑ j : Fin (S + 1),
      (∫ p, ‖dgsamGrad hS batchGrad p.1 p.2 ρ θ j‖ ^ 2 ∂(stepMeasure Q)) ≤
      L * (S : ℝ) ^ 2 * γ ^ 2 * ((S : ℝ) ^ 2 * L ^ 2 * ρ ^ 2 +
        2 * M₁ * (f θ - f θ_star) + M₂ * ‖G‖ ^ 2 + M₃) := by
    have hm := mul_le_mul_of_nonneg_left hsum_sq hc₂
    rw [← mul_assoc, hc₂_mul] at hm
    exact hm.trans_eq (by ring)
  have hcomb : -(S : ℝ) * γ * (-(S : ℝ) * L * ρ + (1 - (S : ℝ) * L * ρ / 4) * ‖G‖ ^ 2) +
      L * (S : ℝ) ^ 2 * γ ^ 2 * ((S : ℝ) ^ 2 * L ^ 2 * ρ ^ 2 +
        2 * M₁ * (f θ - f θ_star) + M₂ * ‖G‖ ^ 2 + M₃) =
      -(S : ℝ) * γ * (1 - (S : ℝ) * L * ρ / 4 - M₂ * (S : ℝ) * L * γ) * ‖G‖ ^ 2 +
        2 * M₁ * L * (S : ℝ) ^ 2 * γ ^ 2 * (f θ - f θ_star) +
        (S : ℝ) ^ 2 * L * γ * (ρ + (S : ℝ) ^ 2 * L ^ 2 * γ * ρ ^ 2 + M₃ * γ) := by ring
  dsimp only [f, G] at hint_le hterm1 hterm2 hcomb
  linarith

/-- **One-step gradient-norm-squared bound**: when `(S : ℝ) * L * ρ ≤ 1` and
`M₂ * (S : ℝ) * L * γ ≤ 1 / 4`, the coefficient `1 - S * L * ρ / 4 - M₂ * S * L * γ` is at least
`1 / 2`, yielding the one-step conditional inequality on `(S * γ / 2) * ‖∇ L_s(θ)‖ ^ 2`. -/
theorem dgsamStep_grad_sq_le (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L ρ γ M₁ M₂ M₃ : ℝ} {θ_star : E}
    (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (her : ExpectedResidual Q batchLoss batchGrad θ_star M₁ M₂ M₃)
    (hIntLoss : ∀ r θ, Integrable (fun b ↦ batchLoss r b θ) (Q r))
    (hIntGrad : ∀ r θ, Integrable (fun b ↦ batchGrad r b θ) (Q r))
    (hIntGradSq : ∀ r θ, Integrable (fun b ↦ ‖batchGrad r b θ‖ ^ 2) (Q r))
    (hρ : 0 ≤ ρ) (hρ_le : (S : ℝ) * L * ρ ≤ 1)
    (hγ : 0 ≤ γ) (hγ_le : M₂ * (S : ℝ) * L * γ ≤ 1 / 4) (θ : E) :
    (S : ℝ) * γ / 2 * ‖totalDomGrad Q batchGrad θ‖ ^ 2 ≤
      (1 + 2 * M₁ * L * (S : ℝ) ^ 2 * γ ^ 2) *
          (totalDomLoss Q batchLoss θ - totalDomLoss Q batchLoss θ_star) -
        ∫ p, (totalDomLoss Q batchLoss (dgsamStep hS batchGrad ρ γ θ p.1 p.2) -
          totalDomLoss Q batchLoss θ_star) ∂(stepMeasure Q) +
        (S : ℝ) ^ 2 * L * γ * (ρ + (S : ℝ) ^ 2 * L ^ 2 * γ * ρ ^ 2 + M₃ * γ) := by
  have hdesc := dgsamStep_expected_descent hS Q hsmooth her hIntLoss hIntGrad hIntGradSq hρ hγ θ
  have hcoef : 1 / 2 ≤ 1 - (S : ℝ) * L * ρ / 4 - M₂ * (S : ℝ) * L * γ := by linarith
  have hnonneg : 0 ≤ (S : ℝ) * γ * ‖totalDomGrad Q batchGrad θ‖ ^ 2 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg S) hγ) (sq_nonneg _)
  have hmul : (S : ℝ) * γ / 2 * ‖totalDomGrad Q batchGrad θ‖ ^ 2 ≤
      (S : ℝ) * γ * (1 - (S : ℝ) * L * ρ / 4 - M₂ * (S : ℝ) * L * γ) *
        ‖totalDomGrad Q batchGrad θ‖ ^ 2 := by nlinarith
  linarith

/-- **Trajectory expectation recursion**: integrating the one-step conditional inequality over
`trajMeasure Q` via Fubini step peeling and dividing by `S * γ / 2` yields the full-expectation
one-step recursion on `∫ ω, ‖totalDomGrad … (dgsamTraj … ω t)‖ ^ 2 ∂(trajMeasure Q)`. -/
theorem dgsamTraj_expected_grad_sq_rec (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L ρ γ M₁ M₂ M₃ : ℝ} {θ₀ θ_star : E}
    (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (her : ExpectedResidual Q batchLoss batchGrad θ_star M₁ M₂ M₃)
    (hIntLoss : ∀ r θ, Integrable (fun b ↦ batchLoss r b θ) (Q r))
    (hIntGrad : ∀ r θ, Integrable (fun b ↦ batchGrad r b θ) (Q r))
    (hIntGradSq : ∀ r θ, Integrable (fun b ↦ ‖batchGrad r b θ‖ ^ 2) (Q r))
    (hρ : 0 ≤ ρ) (hρ_le : (S : ℝ) * L * ρ ≤ 1)
    (hγ : 0 < γ) (hγ_le : M₂ * (S : ℝ) * L * γ ≤ 1 / 4) (t : ℕ) :
    ∫ ω, ‖totalDomGrad Q batchGrad (dgsamTraj hS batchGrad ρ γ θ₀ ω t)‖ ^ 2 ∂(trajMeasure Q) ≤
      (1 + 2 * M₁ * L * (S : ℝ) ^ 2 * γ ^ 2) *
          (2 / ((S : ℝ) * γ) *
            ∫ ω, (totalDomLoss Q batchLoss (dgsamTraj hS batchGrad ρ γ θ₀ ω t) -
              totalDomLoss Q batchLoss θ_star) ∂(trajMeasure Q)) -
        2 / ((S : ℝ) * γ) *
          ∫ ω, (totalDomLoss Q batchLoss (dgsamTraj hS batchGrad ρ γ θ₀ ω (t + 1)) -
            totalDomLoss Q batchLoss θ_star) ∂(trajMeasure Q) +
        2 * (S : ℝ) * L * (ρ + (S : ℝ) ^ 2 * L ^ 2 * γ * ρ ^ 2 + M₃ * γ) := by
  have hTot := hsmooth.totalDomLoss hS Q hIntLoss hIntGrad
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hSγ : 0 < (S : ℝ) * γ := mul_pos hSpos hγ
  let f := totalDomLoss Q batchLoss
  let Φ : (Equiv.Perm (Fin S) × (∀ r, ℬ r)) × E → ℝ :=
    fun q ↦ f (dgsamStep hS batchGrad ρ γ q.2 q.1.1 q.1.2) - f θ_star
  have hΦ_meas : AEStronglyMeasurable
      (fun q : (Equiv.Perm (Fin S) × (∀ r, ℬ r)) ×
          (Fin t → Equiv.Perm (Fin S) × (∀ r, ℬ r)) ↦
        Φ (q.1, dgsamFinTraj hS batchGrad ρ γ θ₀ t q.2))
      ((stepMeasure Q).prod (Measure.pi fun _ : Fin t ↦ stepMeasure Q)) :=
    (hTot.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_dgsamStep_prod hS Q hsmooth hIntGrad
        (aestronglyMeasurable_dgsamFinTraj hS Q hsmooth hIntGrad ρ γ θ₀ t) ρ γ)).sub
      (aestronglyMeasurable_const (b := f θ_star))
  have hIntGap_t : Integrable
      (fun ω ↦ f (dgsamTraj hS batchGrad ρ γ θ₀ ω t) - f θ_star) (trajMeasure Q) :=
    (integrable_dgsamTraj_totalDomLoss hS Q hsmooth hIntLoss hIntGrad hIntGradSq
      ρ γ θ₀ t).sub (integrable_const _)
  have hIntGap_succ : Integrable
      (fun ω ↦ f (dgsamTraj hS batchGrad ρ γ θ₀ ω (t + 1)) - f θ_star) (trajMeasure Q) :=
    (integrable_dgsamTraj_totalDomLoss hS Q hsmooth hIntLoss hIntGrad hIntGradSq
      ρ γ θ₀ (t + 1)).sub (integrable_const _)
  have hpeel := integral_trajMeasure_step_peel hS Q batchGrad ρ γ θ₀ t hΦ_meas
    (by simpa [Φ] using hIntGap_succ)
  have hIntGradSq_t := integrable_dgsamTraj_totalDomGrad_norm_sq hS Q hsmooth hIntLoss hIntGrad
    hIntGradSq ρ γ θ₀ t
  let gCoef : ℝ := 1 + 2 * M₁ * L * (S : ℝ) ^ 2 * γ ^ 2
  let noise : ℝ := (S : ℝ) ^ 2 * L * γ * (ρ + (S : ℝ) ^ 2 * L ^ 2 * γ * ρ ^ 2 + M₃ * γ)
  have hIntL : Integrable
      (fun ω ↦ (S : ℝ) * γ / 2 *
        ‖totalDomGrad Q batchGrad (dgsamTraj hS batchGrad ρ γ θ₀ ω t)‖ ^ 2) (trajMeasure Q) :=
    hIntGradSq_t.const_mul ((S : ℝ) * γ / 2)
  have hInt1 : Integrable
      (fun ω ↦ gCoef * (f (dgsamTraj hS batchGrad ρ γ θ₀ ω t) - f θ_star)) (trajMeasure Q) :=
    hIntGap_t.const_mul gCoef
  have hInt12 : Integrable
      (fun ω ↦ gCoef * (f (dgsamTraj hS batchGrad ρ γ θ₀ ω t) - f θ_star) -
        ∫ p, Φ (p, dgsamTraj hS batchGrad ρ γ θ₀ ω t) ∂(stepMeasure Q))
      (trajMeasure Q) := hInt1.sub hpeel.1
  have hInt3 : Integrable (fun _ : ℕ → Equiv.Perm (Fin S) × (∀ r, ℬ r) ↦ noise)
      (trajMeasure Q) := integrable_const noise
  have hIntR : Integrable
      (fun ω ↦ gCoef * (f (dgsamTraj hS batchGrad ρ γ θ₀ ω t) - f θ_star) -
        (∫ p, Φ (p, dgsamTraj hS batchGrad ρ γ θ₀ ω t) ∂(stepMeasure Q)) + noise)
      (trajMeasure Q) := hInt12.add hInt3
  have hint := integral_mono hIntL hIntR fun ω ↦
    dgsamStep_grad_sq_le hS Q hsmooth her hIntLoss hIntGrad hIntGradSq hρ hρ_le hγ.le hγ_le
      (dgsamTraj hS batchGrad ρ γ θ₀ ω t)
  rw [integral_const_mul, integral_add hInt12 hInt3, integral_sub hInt1 hpeel.1,
    integral_const_mul, integral_const, probReal_univ, one_smul, ← hpeel.2] at hint
  have hmul := mul_le_mul_of_nonneg_left hint (div_pos two_pos hSγ).le
  refine (le_of_eq ?_).trans (hmul.trans_eq ?_)
  · field_simp [hSpos.ne', hγ.ne']
  · dsimp [gCoef, noise, Φ, f]; simp only [dgsamTraj_succ]; field_simp [hSpos.ne', hγ.ne']

/-- **Exponential-factor finite-horizon rate bound**: applying the weighted telescoping recursion
lemma across `T > 0` steps bounds the minimum expected squared gradient norm by
`2 * (1 + 2 * M₁ * L * S ^ 2 * γ ^ 2) ^ T * (L_s(θ₀) - L_s(θ_*)) / (T * S * γ)` plus the
perturbation/variance floor. -/
theorem dgsamTraj_min_expected_grad_sq_le_pow (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L ρ γ M₁ M₂ M₃ : ℝ} {θ₀ θ_star : E} {T : ℕ}
    (hT : 0 < T) (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (her : ExpectedResidual Q batchLoss batchGrad θ_star M₁ M₂ M₃)
    (hIntLoss : ∀ r θ, Integrable (fun b ↦ batchLoss r b θ) (Q r))
    (hIntGrad : ∀ r θ, Integrable (fun b ↦ batchGrad r b θ) (Q r))
    (hIntGradSq : ∀ r θ, Integrable (fun b ↦ ‖batchGrad r b θ‖ ^ 2) (Q r))
    (hρ : 0 ≤ ρ) (hρ_le : (S : ℝ) * L * ρ ≤ 1)
    (hγ : 0 < γ) (hγ_le : M₂ * (S : ℝ) * L * γ ≤ 1 / 4) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t ↦ ∫ ω, ‖totalDomGrad Q batchGrad (dgsamTraj hS batchGrad ρ γ θ₀ ω t)‖ ^ 2
          ∂(trajMeasure Q)) ≤
      2 * (1 + 2 * M₁ * L * (S : ℝ) ^ 2 * γ ^ 2) ^ T *
          (totalDomLoss Q batchLoss θ₀ - totalDomLoss Q batchLoss θ_star) /
          ((T : ℝ) * (S : ℝ) * γ) +
        2 * (S : ℝ) * L * (ρ + (S : ℝ) ^ 2 * L ^ 2 * γ * ρ ^ 2 + M₃ * γ) := by
  have hTot := hsmooth.totalDomLoss hS Q hIntLoss hIntGrad
  obtain ⟨hM₁, _, _, hmin, _⟩ := expectedResidual_iff.mp her
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let r : ℕ → ℝ := fun t ↦
    ∫ ω, ‖totalDomGrad Q batchGrad (dgsamTraj hS batchGrad ρ γ θ₀ ω t)‖ ^ 2 ∂(trajMeasure Q)
  let δ : ℕ → ℝ := fun t ↦ 2 / ((S : ℝ) * γ) * ∫ ω,
    (totalDomLoss Q batchLoss (dgsamTraj hS batchGrad ρ γ θ₀ ω t) -
      totalDomLoss Q batchLoss θ_star) ∂(trajMeasure Q)
  let g : ℝ := 1 + 2 * M₁ * L * (S : ℝ) ^ 2 * γ ^ 2
  let N : ℝ := 2 * (S : ℝ) * L * (ρ + (S : ℝ) ^ 2 * L ^ 2 * γ * ρ ^ 2 + M₃ * γ)
  have hg : 1 ≤ g := by dsimp [g]; have hL := hTot.nonneg; linarith [show 0 ≤ 2 * M₁ * L *
    (S : ℝ) ^ 2 * γ ^ 2 by positivity]
  have hδ (t : ℕ) : 0 ≤ δ t := mul_nonneg (div_nonneg zero_le_two (mul_pos hSpos hγ).le)
    (integral_nonneg fun _ ↦ sub_nonneg.mpr (hmin (Set.mem_univ _)))
  have hrec := lemma_rec_min_bound (r := r) (δ := δ) (g := g) (N := N) hT hg hδ fun t _ ↦
    dgsamTraj_expected_grad_sq_rec hS Q hsmooth her hIntLoss hIntGrad hIntGradSq
      hρ hρ_le hγ hγ_le t
  have hδ0 : δ 0 = 2 / ((S : ℝ) * γ) *
      (totalDomLoss Q batchLoss θ₀ - totalDomLoss Q batchLoss θ_star) := by simp [δ]
  refine hrec.trans_eq ?_
  rw [hδ0]; dsimp [g, N]; field_simp [hTpos.ne', hSpos.ne', hγ.ne']

/-- **Constant-6 finite-horizon rate bound**: when additionally
`2 * T * M₁ * L * S ^ 2 * γ ^ 2 ≤ 1`, `(1 + 2 * M₁ * L * S ^ 2 * γ ^ 2) ^ T ≤ exp 1 ≤ 3`, yielding
the explicit `6 * (L_s(θ₀) - L_s(θ_*)) / (T * S * γ)` rate plus perturbation/variance floor. -/
theorem dgsamTraj_min_expected_grad_sq_le (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L ρ γ M₁ M₂ M₃ : ℝ} {θ₀ θ_star : E} {T : ℕ}
    (hT : 0 < T) (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (her : ExpectedResidual Q batchLoss batchGrad θ_star M₁ M₂ M₃)
    (hIntLoss : ∀ r θ, Integrable (fun b ↦ batchLoss r b θ) (Q r))
    (hIntGrad : ∀ r θ, Integrable (fun b ↦ batchGrad r b θ) (Q r))
    (hIntGradSq : ∀ r θ, Integrable (fun b ↦ ‖batchGrad r b θ‖ ^ 2) (Q r))
    (hρ : 0 ≤ ρ) (hρ_le : (S : ℝ) * L * ρ ≤ 1)
    (hγ : 0 < γ) (hγ_le : M₂ * (S : ℝ) * L * γ ≤ 1 / 4)
    (hγT : 2 * (T : ℝ) * M₁ * L * (S : ℝ) ^ 2 * γ ^ 2 ≤ 1) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t ↦ ∫ ω, ‖totalDomGrad Q batchGrad (dgsamTraj hS batchGrad ρ γ θ₀ ω t)‖ ^ 2
          ∂(trajMeasure Q)) ≤
      6 * (totalDomLoss Q batchLoss θ₀ - totalDomLoss Q batchLoss θ_star) /
          ((T : ℝ) * (S : ℝ) * γ) +
        2 * (S : ℝ) * L * (ρ + (S : ℝ) ^ 2 * L ^ 2 * γ * ρ ^ 2 + M₃ * γ) := by
  have hpow := dgsamTraj_min_expected_grad_sq_le_pow (θ₀ := θ₀) hS Q hT hsmooth her hIntLoss
    hIntGrad hIntGradSq hρ hρ_le hγ hγ_le
  have hTot := hsmooth.totalDomLoss hS Q hIntLoss hIntGrad
  obtain ⟨hM₁, _, _, hmin, _⟩ := expectedResidual_iff.mp her
  let x : ℝ := 2 * M₁ * L * (S : ℝ) ^ 2 * γ ^ 2
  have hx0 : 0 ≤ x := by dsimp [x]; have hL := hTot.nonneg; positivity
  have hpow_le_three : (1 + x) ^ T ≤ 3 := by
    have h2 : (1 + x) ^ T ≤ (Real.exp x) ^ T :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) T
    rw [← Real.exp_nat_mul] at h2
    have h3 : Real.exp ((T : ℝ) * x) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (by dsimp [x]; linarith)
    linarith [Real.exp_one_lt_d9]
  have hM4 : 0 ≤ totalDomLoss Q batchLoss θ₀ - totalDomLoss Q batchLoss θ_star :=
    sub_nonneg.mpr (hmin (Set.mem_univ θ₀))
  have hden : 0 < (T : ℝ) * (S : ℝ) * γ :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr hS)) hγ
  have hdiv : 2 * (1 + x) ^ T *
      (totalDomLoss Q batchLoss θ₀ - totalDomLoss Q batchLoss θ_star) /
      ((T : ℝ) * (S : ℝ) * γ) ≤
      6 * (totalDomLoss Q batchLoss θ₀ - totalDomLoss Q batchLoss θ_star) /
      ((T : ℝ) * (S : ℝ) * γ) := div_le_div_of_nonneg_right (by nlinarith) hden.le
  exact hpow.trans (by dsimp [x] at hdiv; linarith)

end ConditionalDescentAndRecursion

/-! ### Repaired step-size/horizon thresholds and $\varepsilon$-stationarity theorems
(`Section 4.2` and `thm:stationary` / `Appendix D.3`) -/

section StationarityTheorems

/-- Repaired upper threshold on the perturbation radius `ρ`:
`((S : ℝ) * L)⁻¹ * min 1 (min (ε ^ 2 / 12) (ε / (2 * √(3 * S * L))))`. -/
def dgsamRhoMax (S : ℕ) (L ε : ℝ) : ℝ :=
  ((S : ℝ) * L)⁻¹ * min 1 (min (ε ^ 2 / 12) (ε / (2 * Real.sqrt (3 * (S : ℝ) * L))))

/-- Defining equation for `dgsamRhoMax`. -/
theorem dgsamRhoMax_def (S : ℕ) (L ε : ℝ) :
    dgsamRhoMax S L ε =
      ((S : ℝ) * L)⁻¹ * min 1 (min (ε ^ 2 / 12) (ε / (2 * Real.sqrt (3 * (S : ℝ) * L)))) := by rfl

/-- `dgsamRhoMax S L ε` is strictly positive whenever `0 < S`, `0 < L`, and `0 < ε`. -/
theorem dgsamRhoMax_pos {S : ℕ} {L ε : ℝ} (hS : 0 < S) (hL : 0 < L) (hε : 0 < ε) :
    0 < dgsamRhoMax S L ε := by
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [dgsamRhoMax_def]
  refine mul_pos (inv_pos.mpr (mul_pos hSpos hL)) (lt_min one_pos (lt_min (by positivity) ?_))
  exact div_pos hε (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity)))

/-- Repaired upper threshold on the step size `γ` for horizon `T`, guarding `M₁ = 0`, `M₂ = 0`,
and `M₃ = 0` inside `min 1 …` so that `0 < dgsamGammaMax` holds uniformly across boundary cases. -/
def dgsamGammaMax (S : ℕ) (L M₁ M₂ M₃ ε : ℝ) (T : ℕ) : ℝ :=
  min (min 1 (if 0 < M₁ then ((S : ℝ) * Real.sqrt (2 * M₁ * L * (T : ℝ)))⁻¹ else 1))
    (min (if 0 < M₂ then (4 * M₂ * (S : ℝ) * L)⁻¹ else 1)
      (if 0 < M₃ then ε ^ 2 / (12 * M₃ * (S : ℝ) * L) else 1))

/-- Defining equation for `dgsamGammaMax`. -/
theorem dgsamGammaMax_def (S : ℕ) (L M₁ M₂ M₃ ε : ℝ) (T : ℕ) :
    dgsamGammaMax S L M₁ M₂ M₃ ε T =
      min (min 1 (if 0 < M₁ then ((S : ℝ) * Real.sqrt (2 * M₁ * L * (T : ℝ)))⁻¹ else 1))
        (min (if 0 < M₂ then (4 * M₂ * (S : ℝ) * L)⁻¹ else 1)
          (if 0 < M₃ then ε ^ 2 / (12 * M₃ * (S : ℝ) * L) else 1)) := by rfl

/-- `dgsamGammaMax S L M₁ M₂ M₃ ε T` is strictly positive whenever `0 < S`, `0 < L`, `0 < ε`, and
`0 < T` (regardless of whether any of `M₁, M₂, M₃` vanish). -/
theorem dgsamGammaMax_pos {S : ℕ} {L M₁ M₂ M₃ ε : ℝ} {T : ℕ}
    (hS : 0 < S) (hL : 0 < L) (hε : 0 < ε) (hT : 0 < T) :
    0 < dgsamGammaMax S L M₁ M₂ M₃ ε T := by
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [dgsamGammaMax_def]
  refine lt_min (lt_min one_pos ?_) (lt_min ?_ ?_)
  · split_ifs with hM₁
    · exact inv_pos.mpr (mul_pos hSpos (Real.sqrt_pos.mpr (by positivity)))
    · exact one_pos
  · split_ifs with hM₂
    · exact inv_pos.mpr (by positivity)
    · exact one_pos
  · split_ifs with hM₃
    · exact div_pos (sq_pos_of_pos hε) (by positivity)
    · exact one_pos

/-- When `0 < M₁`, `0 < M₂`, and `0 < M₃`, `dgsamGammaMax` simplifies to the unguarded four-way
minimum. -/
theorem dgsamGammaMax_of_pos (S : ℕ) (L : ℝ) {M₁ M₂ M₃ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hM₃ : 0 < M₃) (ε : ℝ) (T : ℕ) :
    dgsamGammaMax S L M₁ M₂ M₃ ε T =
      min (min 1 (((S : ℝ) * Real.sqrt (2 * M₁ * L * (T : ℝ)))⁻¹))
        (min ((4 * M₂ * (S : ℝ) * L)⁻¹) (ε ^ 2 / (12 * M₃ * (S : ℝ) * L))) := by
  rw [dgsamGammaMax_def, ite_eq_left_iff.mpr fun h ↦ (h hM₁).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hM₂).elim, ite_eq_left_iff.mpr fun h ↦ (h hM₃).elim]

/-- Repaired lower threshold on the iteration count `T` in terms of `M₄ = L_s(θ₀) - L_s(θ_*)`. -/
def dgsamTMin (S : ℕ) (L M₁ M₂ M₃ M₄ ε : ℝ) : ℝ :=
  (12 * M₄ / (ε ^ 2 * (S : ℝ))) *
    max (max 1 (24 * M₁ * M₄ * (S : ℝ) * L / ε ^ 2))
      (max (4 * M₂ * (S : ℝ) * L) (12 * M₃ * (S : ℝ) * L / ε ^ 2))

/-- Defining equation for `dgsamTMin`. -/
theorem dgsamTMin_def (S : ℕ) (L M₁ M₂ M₃ M₄ ε : ℝ) :
    dgsamTMin S L M₁ M₂ M₃ M₄ ε =
      (12 * M₄ / (ε ^ 2 * (S : ℝ))) *
        max (max 1 (24 * M₁ * M₄ * (S : ℝ) * L / ε ^ 2))
          (max (4 * M₂ * (S : ℝ) * L) (12 * M₃ * (S : ℝ) * L / ε ^ 2)) := by rfl

variable {S : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℬ : Fin S → Type*} [∀ r, MeasurableSpace (ℬ r)]
  [MeasurableSpace (Equiv.Perm (Fin S))] [MeasurableSingletonClass (Equiv.Perm (Fin S))]

/-- **General step-size $\varepsilon$-stationarity of DGSAM**: under batch `L`-smoothness and the
Expected Residual condition, for any `0 ≤ ρ ≤ dgsamRhoMax S L ε`,
`0 < γ ≤ dgsamGammaMax S L M₁ M₂ M₃ ε T`, and `T ≥ 12 * (L_s(θ₀) - L_s(θ_*)) / (ε ^ 2 * S * γ)`
(`0 < T`), the DGSAM trajectory achieves `min_{t < T} E[‖∇ L_s(θ_t)‖ ^ 2] ≤ ε ^ 2` and
`min_{t < T} E[‖∇ L_s(θ_t)‖] ≤ ε`. -/
theorem theorem_dgsam_stationary_repaired (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L ρ γ M₁ M₂ M₃ ε : ℝ} {θ₀ θ_star : E} {T : ℕ}
    (hL : 0 < L) (hε : 0 < ε) (hT : 0 < T)
    (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (her : ExpectedResidual Q batchLoss batchGrad θ_star M₁ M₂ M₃)
    (hIntLoss : ∀ r θ, Integrable (fun b ↦ batchLoss r b θ) (Q r))
    (hIntGrad : ∀ r θ, Integrable (fun b ↦ batchGrad r b θ) (Q r))
    (hIntGradSq : ∀ r θ, Integrable (fun b ↦ ‖batchGrad r b θ‖ ^ 2) (Q r))
    (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ dgsamRhoMax S L ε)
    (hγ₀ : 0 < γ) (hγ : γ ≤ dgsamGammaMax S L M₁ M₂ M₃ ε T)
    (hT_lb : 12 * (totalDomLoss Q batchLoss θ₀ - totalDomLoss Q batchLoss θ_star) /
      (ε ^ 2 * (S : ℝ) * γ) ≤ (T : ℝ)) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t ↦ ∫ ω, ‖totalDomGrad Q batchGrad (dgsamTraj hS batchGrad ρ γ θ₀ ω t)‖ ^ 2
          ∂(trajMeasure Q)) ≤ ε ^ 2 ∧
      (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t ↦ ∫ ω, ‖totalDomGrad Q batchGrad (dgsamTraj hS batchGrad ρ γ θ₀ ω t)‖
          ∂(trajMeasure Q)) ≤ ε := by
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hSL : 0 < (S : ℝ) * L := mul_pos hSpos hL
  obtain ⟨hM₁, hM₂, hM₃, _, _⟩ := expectedResidual_iff.mp her
  have hSLρ_min : (S : ℝ) * L * ρ ≤
      min 1 (min (ε ^ 2 / 12) (ε / (2 * Real.sqrt (3 * (S : ℝ) * L)))) := by
    have hm := mul_le_mul_of_nonneg_left hρ hSL.le
    rwa [dgsamRhoMax_def, ← mul_assoc, mul_inv_cancel₀ hSL.ne', one_mul] at hm
  have hρ_le1 : (S : ℝ) * L * ρ ≤ 1 := hSLρ_min.trans (min_le_left _ _)
  have hρ_le2 : (S : ℝ) * L * ρ ≤ ε ^ 2 / 12 :=
    (hSLρ_min.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ_le3 : (S : ℝ) * L * ρ ≤ ε / (2 * Real.sqrt (3 * (S : ℝ) * L)) :=
    (hSLρ_min.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hγ_le1 : γ ≤ 1 :=
    (hγ.trans (by rw [dgsamGammaMax_def]; exact min_le_left _ _)).trans (min_le_left _ _)
  have hγ_M₁ : γ ≤ if 0 < M₁ then ((S : ℝ) * Real.sqrt (2 * M₁ * L * (T : ℝ)))⁻¹ else 1 :=
    (hγ.trans (by rw [dgsamGammaMax_def]; exact min_le_left _ _)).trans (min_le_right _ _)
  have hγ_M₂ : γ ≤ if 0 < M₂ then (4 * M₂ * (S : ℝ) * L)⁻¹ else 1 :=
    (hγ.trans (by rw [dgsamGammaMax_def]; exact min_le_right _ _)).trans (min_le_left _ _)
  have hγ_M₃ : γ ≤ if 0 < M₃ then ε ^ 2 / (12 * M₃ * (S : ℝ) * L) else 1 :=
    (hγ.trans (by rw [dgsamGammaMax_def]; exact min_le_right _ _)).trans (min_le_right _ _)
  have hM₂_cond : M₂ * (S : ℝ) * L * γ ≤ 1 / 4 := by
    rcases eq_or_lt_of_le hM₂ with rfl | hM₂_pos
    · norm_num
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hM₂_pos).elim] at hγ_M₂
      refine (mul_le_mul_of_nonneg_left hγ_M₂ (by positivity)).trans_eq ?_
      field_simp [hM₂_pos.ne', hSpos.ne', hL.ne']
  have hγT_cond : 2 * (T : ℝ) * M₁ * L * (S : ℝ) ^ 2 * γ ^ 2 ≤ 1 := by
    rcases eq_or_lt_of_le hM₁ with rfl | hM₁_pos
    · norm_num
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hM₁_pos).elim] at hγ_M₁
      have hrad : 0 < 2 * M₁ * L * (T : ℝ) := by positivity
      have hden : 0 < (S : ℝ) * Real.sqrt (2 * M₁ * L * (T : ℝ)) :=
        mul_pos hSpos (Real.sqrt_pos.mpr hrad)
      have hmul : ((S : ℝ) * Real.sqrt (2 * M₁ * L * (T : ℝ)) * γ) ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          ((mul_le_mul_of_nonneg_left hγ_M₁ hden.le).trans_eq (mul_inv_cancel₀ hden.ne')) 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hrad.le, one_pow] at hmul; linarith
  have hrate := dgsamTraj_min_expected_grad_sq_le (θ₀ := θ₀) hS Q hT hsmooth her hIntLoss
    hIntGrad hIntGradSq hρ₀ hρ_le1 hγ₀ hM₂_cond hγT_cond
  have hterm_first :
      6 * (totalDomLoss Q batchLoss θ₀ - totalDomLoss Q batchLoss θ_star) /
        ((T : ℝ) * (S : ℝ) * γ) ≤ ε ^ 2 / 2 := by
    have h12 := (div_le_iff₀ (by positivity : 0 < ε ^ 2 * (S : ℝ) * γ)).mp hT_lb
    rw [div_le_iff₀ (by positivity : 0 < (T : ℝ) * (S : ℝ) * γ)]; linarith
  have hpart1 : 2 * (S : ℝ) * L * ρ ≤ ε ^ 2 / 6 := by linarith
  have hpart2 : 2 * (S : ℝ) * L * ((S : ℝ) ^ 2 * L ^ 2 * γ * ρ ^ 2) ≤ ε ^ 2 / 6 := by
    have h3SL : 0 < 3 * (S : ℝ) * L := by positivity
    have hsq : ((S : ℝ) * L * ρ) ^ 2 ≤ (ε / (2 * Real.sqrt (3 * (S : ℝ) * L))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hSL.le hρ₀) hρ_le3 2
    rw [div_pow, mul_pow 2, Real.sq_sqrt h3SL.le] at hsq
    have hsq' : (S : ℝ) ^ 2 * L ^ 2 * ρ ^ 2 ≤ ε ^ 2 / (12 * (S : ℝ) * L) :=
      (by ring : (S : ℝ) ^ 2 * L ^ 2 * ρ ^ 2 = ((S : ℝ) * L * ρ) ^ 2).trans_le
        (hsq.trans_eq (by ring))
    have hγ_drop : (S : ℝ) ^ 2 * L ^ 2 * γ * ρ ^ 2 ≤ (S : ℝ) ^ 2 * L ^ 2 * ρ ^ 2 := by
      nlinarith [show 0 ≤ (S : ℝ) ^ 2 * L ^ 2 * ρ ^ 2 by positivity]
    refine (mul_le_mul_of_nonneg_left (hγ_drop.trans hsq') (by positivity)).trans_eq ?_
    field_simp [hSpos.ne', hL.ne']; ring
  have hpart3 : 2 * (S : ℝ) * L * (M₃ * γ) ≤ ε ^ 2 / 6 := by
    rcases eq_or_lt_of_le hM₃ with rfl | hM₃_pos
    · simp only [zero_mul, mul_zero]; positivity
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hM₃_pos).elim] at hγ_M₃
      calc
        2 * (S : ℝ) * L * (M₃ * γ) = 2 * M₃ * (S : ℝ) * L * γ := by ring
        _ ≤ 2 * M₃ * (S : ℝ) * L * (ε ^ 2 / (12 * M₃ * (S : ℝ) * L)) :=
          mul_le_mul_of_nonneg_left hγ_M₃ (by positivity)
        _ = ε ^ 2 / 6 := by field_simp [hM₃_pos.ne', hSpos.ne', hL.ne']; ring
  have hsq_bound :
      (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t ↦ ∫ ω, ‖totalDomGrad Q batchGrad (dgsamTraj hS batchGrad ρ γ θ₀ ω t)‖ ^ 2
          ∂(trajMeasure Q)) ≤ ε ^ 2 := by linarith
  refine ⟨hsq_bound, ?_⟩
  have hne := Finset.nonempty_range_iff.mpr hT.ne'
  obtain ⟨t₀, ht₀, hmin_eq⟩ := Finset.exists_mem_eq_inf' hne
    (fun t ↦ ∫ ω, ‖totalDomGrad Q batchGrad (dgsamTraj hS batchGrad ρ γ θ₀ ω t)‖ ^ 2
      ∂(trajMeasure Q))
  have hjensen := PaperLib.MeasureTheory.sq_integral_le_integral_sq
    (integrable_dgsamTraj_totalDomGrad_norm hS Q hsmooth hIntLoss hIntGrad hIntGradSq ρ γ θ₀ t₀)
    (integrable_dgsamTraj_totalDomGrad_norm_sq hS Q hsmooth hIntLoss hIntGrad hIntGradSq ρ γ θ₀ t₀)
  have hsq_le : (∫ ω, ‖totalDomGrad Q batchGrad (dgsamTraj hS batchGrad ρ γ θ₀ ω t₀)‖
      ∂(trajMeasure Q)) ^ 2 ≤ ε ^ 2 := hjensen.trans (hmin_eq ▸ hsq_bound)
  have hint_nn : 0 ≤ ∫ ω, ‖totalDomGrad Q batchGrad (dgsamTraj hS batchGrad ρ γ θ₀ ω t₀)‖
      ∂(trajMeasure Q) := integral_nonneg fun _ ↦ norm_nonneg _
  exact (Finset.inf'_le
    (fun t ↦ ∫ ω, ‖totalDomGrad Q batchGrad (dgsamTraj hS batchGrad ρ γ θ₀ ω t)‖
      ∂(trajMeasure Q)) ht₀).trans (by nlinarith)

/-- **Canonical schedule $\varepsilon$-stationarity of DGSAM**: setting
`γ := dgsamGammaMax S L M₁ M₂ M₃ ε T` and choosing any horizon `T > 0` with
`dgsamTMin S L M₁ M₂ M₃ (L_s(θ₀) - L_s(θ_*)) ε ≤ T` and `0 ≤ ρ ≤ dgsamRhoMax S L ε` guarantees
both `min_{t < T} E[‖∇ L_s(θ_t)‖ ^ 2] ≤ ε ^ 2` and `min_{t < T} E[‖∇ L_s(θ_t)‖] ≤ ε`. -/
theorem theorem_dgsam_stationary_at_gammaMax (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L ρ M₁ M₂ M₃ ε : ℝ} {θ₀ θ_star : E} {T : ℕ}
    (hL : 0 < L) (hε : 0 < ε) (hT : 0 < T)
    (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (her : ExpectedResidual Q batchLoss batchGrad θ_star M₁ M₂ M₃)
    (hIntLoss : ∀ r θ, Integrable (fun b ↦ batchLoss r b θ) (Q r))
    (hIntGrad : ∀ r θ, Integrable (fun b ↦ batchGrad r b θ) (Q r))
    (hIntGradSq : ∀ r θ, Integrable (fun b ↦ ‖batchGrad r b θ‖ ^ 2) (Q r))
    (hT_min : dgsamTMin S L M₁ M₂ M₃
      (totalDomLoss Q batchLoss θ₀ - totalDomLoss Q batchLoss θ_star) ε ≤ (T : ℝ))
    (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ dgsamRhoMax S L ε) :
    let γ := dgsamGammaMax S L M₁ M₂ M₃ ε T
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t ↦ ∫ ω, ‖totalDomGrad Q batchGrad (dgsamTraj hS batchGrad ρ γ θ₀ ω t)‖ ^ 2
          ∂(trajMeasure Q)) ≤ ε ^ 2 ∧
      (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t ↦ ∫ ω, ‖totalDomGrad Q batchGrad (dgsamTraj hS batchGrad ρ γ θ₀ ω t)‖
          ∂(trajMeasure Q)) ≤ ε := by
  let γ := dgsamGammaMax S L M₁ M₂ M₃ ε T
  refine theorem_dgsam_stationary_repaired hS Q hL hε hT hsmooth her hIntLoss hIntGrad hIntGradSq
    hρ₀ hρ (dgsamGammaMax_pos hS hL hε hT) le_rfl ?_
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  obtain ⟨_, _, _, hmin, _⟩ := expectedResidual_iff.mp her
  let M₄ := totalDomLoss Q batchLoss θ₀ - totalDomLoss Q batchLoss θ_star
  have hM₄ : 0 ≤ M₄ := sub_nonneg.mpr (hmin (Set.mem_univ θ₀))
  let c : ℝ := 12 * M₄ / (ε ^ 2 * (S : ℝ))
  have hc : 0 ≤ c := by positivity
  rw [dgsamTMin_def] at hT_min
  change c * max (max 1 (24 * M₁ * M₄ * (S : ℝ) * L / ε ^ 2))
      (max (4 * M₂ * (S : ℝ) * L) (12 * M₃ * (S : ℝ) * L / ε ^ 2)) ≤ (T : ℝ) at hT_min
  have hb0 : c * 1 ≤ (T : ℝ) :=
    (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _)) hc).trans hT_min
  have hb1 : c * (24 * M₁ * M₄ * (S : ℝ) * L / ε ^ 2) ≤ (T : ℝ) :=
    (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_left _ _)) hc).trans hT_min
  have hb2 : c * (4 * M₂ * (S : ℝ) * L) ≤ (T : ℝ) :=
    (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hc).trans hT_min
  have hb3 : c * (12 * M₃ * (S : ℝ) * L / ε ^ 2) ≤ (T : ℝ) :=
    (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hc).trans hT_min
  have hc_le_Tγ : c ≤ (T : ℝ) * γ := by
    dsimp [γ]
    rw [dgsamGammaMax_def, mul_min_of_nonneg _ _ hTpos.le, mul_min_of_nonneg _ _ hTpos.le,
      mul_min_of_nonneg _ _ hTpos.le]
    refine le_min (le_min (by linarith) ?_) (le_min ?_ ?_)
    · split_ifs with hM₁_pos
      · have hrad : 0 < 2 * M₁ * L * (T : ℝ) := by positivity
        have hden : 0 < (S : ℝ) * Real.sqrt (2 * M₁ * L * (T : ℝ)) :=
          mul_pos hSpos (Real.sqrt_pos.mpr hrad)
        have hsq_id : 2 * M₁ * L * (S : ℝ) ^ 2 * c ^ 2 =
            c * (24 * M₁ * M₄ * (S : ℝ) * L / ε ^ 2) := by
          dsimp [c]; field_simp [hε.ne', hSpos.ne']; ring
        have hsq : (c * ((S : ℝ) * Real.sqrt (2 * M₁ * L * (T : ℝ)))) ^ 2 ≤ (T : ℝ) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hrad.le]; nlinarith [hb1, hsq_id]
        have hlin : c * ((S : ℝ) * Real.sqrt (2 * M₁ * L * (T : ℝ))) ≤ (T : ℝ) := by
          nlinarith [mul_nonneg hc hden.le]
        exact ((le_div_iff₀ hden).mpr hlin).trans_eq (div_eq_mul_inv _ _)
      · linarith
    · split_ifs with hM₂_pos
      · exact ((le_div_iff₀ (by positivity : 0 < 4 * M₂ * (S : ℝ) * L)).mpr hb2).trans_eq
          (div_eq_mul_inv _ _)
      · linarith
    · split_ifs with hM₃_pos
      · have h1 : c * (12 * M₃ * (S : ℝ) * L) ≤ (T : ℝ) * ε ^ 2 := by
          have hm := mul_le_mul_of_nonneg_right hb3 (sq_nonneg ε)
          rwa [mul_assoc, div_mul_cancel₀ _ (sq_pos_of_pos hε).ne'] at hm
        exact ((le_div_iff₀ (by positivity : 0 < 12 * M₃ * (S : ℝ) * L)).mpr h1).trans_eq
          (mul_div_assoc (T : ℝ) (ε ^ 2) _)
      · linarith
  have hγ_pos : 0 < γ := dgsamGammaMax_pos hS hL hε hT
  rw [div_le_iff₀ (by positivity : 0 < ε ^ 2 * (S : ℝ) * γ)]
  have hm := mul_le_mul_of_nonneg_right hc_le_Tγ (mul_pos (sq_pos_of_pos hε) hSpos).le
  have hcancel : c * (ε ^ 2 * (S : ℝ)) = 12 * M₄ := by dsimp [c]; field_simp [hε.ne', hSpos.ne']
  rw [hcancel] at hm
  change 12 * M₄ ≤ (T : ℝ) * (ε ^ 2 * (S : ℝ) * γ); linarith

end StationarityTheorems

/-! ### Concrete two-domain two-dimensional Euclidean joint non-vacuity witness -/

section NonVacuityWitness

/-- Discrete measurable space on two-domain permutations for the concrete non-vacuity witness. -/
local instance instMeasurableSpacePermFin2 : MeasurableSpace (Equiv.Perm (Fin 2)) := ⊤

local instance instMeasurableSingletonClassPermFin2 :
    MeasurableSingletonClass (Equiv.Perm (Fin 2)) := ⟨fun _ ↦ trivial⟩

local instance instIsProbabilityMeasureMinibatch21 :
    IsProbabilityMeasure (minibatchMeasure 2 1) :=
  isProbabilityMeasure_minibatchMeasure (by decide)

private def witnessCenter2D (r k : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if r = 0 then EuclideanSpace.single k 1 else -EuclideanSpace.single k 1

private lemma integral_minibatch21_eq {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [CompleteSpace F'] (g : Finset (Fin 2) → F') :
    ∫ B, g B ∂(minibatchMeasure 2 1) = (2 : ℝ)⁻¹ • (g {0} + g {1}) := by
  have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  have hdisj : ({0} : Finset (Fin 2)) ∉ ({{1}} : Finset (Finset (Fin 2))) := by decide
  have hint : ∀ B ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1,
      Integrable g (((((Finset.univ : Finset (Fin 2)).powersetCard 1).card : ℝ≥0∞)⁻¹) •
        Measure.dirac B) := fun B _ ↦
    (integrable_dirac (by simp)).smul_measure (by rw [hpc]; simp)
  rw [minibatchMeasure_def, Measure.uniformOfFinset, integral_finsetSum_measure hint, hpc]
  simp [Finset.sum_insert hdisj, smul_add]

private lemma norm_sub_sq_add_norm_add_sq_div_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (θ v : E) :
    ‖θ - v‖ ^ 2 / 2 + ‖θ - -v‖ ^ 2 / 2 = ‖θ‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [sub_neg_eq_add, norm_sub_sq_real, norm_add_sq_real]; ring

/-- Concrete two-domain (`S = 2`), equal-domain-size (`m = 2`, minibatch `τ = 1`) witness on
`EuclideanSpace ℝ (Fin 2)` with four pairwise distinct 2D quadratic sample centers
`(1, 0), (0, 1), (-1, 0), (0, -1)` simultaneously satisfying all hypotheses of
`theorem_dgsam_stationary_at_gammaMax` with `0 < ρ`, `0 < γ`, and explicit horizon `T = 288`. -/
theorem exists_dgsam_stationary_witness_2d :
    ∃ (c : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (batchLoss : Fin 2 → Finset (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (batchGrad : Fin 2 → Finset (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (θ₀ θ_star : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ),
      let Q : Fin 2 → Measure (Finset (Fin 2)) := fun _ ↦ minibatchMeasure 2 1
      let γ : ℝ := dgsamGammaMax 2 2 2 0 2 1 288
      Function.Injective (fun p : Fin 2 × Fin 2 ↦ c p.1 p.2) ∧
        (∀ r B θ, batchLoss r B θ = ∑ k ∈ B, ‖θ - c r k‖ ^ 2 / 2) ∧
        0 < ρ ∧ ρ ≤ dgsamRhoMax 2 2 1 ∧ 0 < γ ∧ θ₀ ≠ θ_star ∧
        BatchLSmooth batchLoss batchGrad 2 ∧
        ExpectedResidual Q batchLoss batchGrad θ_star 2 0 2 ∧
        dgsamTMin 2 2 2 0 2 (totalDomLoss Q batchLoss θ₀ - totalDomLoss Q batchLoss θ_star) 1 ≤
          (288 : ℕ) ∧
        (Finset.range 288).inf' (by simp)
          (fun t ↦ ∫ ω, ‖totalDomGrad Q batchGrad
              (dgsamTraj (by decide : 0 < 2) batchGrad ρ γ θ₀ ω t)‖ ^ 2
            ∂(trajMeasure Q)) ≤ 1 ∧
        (Finset.range 288).inf' (by simp)
          (fun t ↦ ∫ ω, ‖totalDomGrad Q batchGrad
              (dgsamTraj (by decide : 0 < 2) batchGrad ρ γ θ₀ ω t)‖
            ∂(trajMeasure Q)) ≤ 1 := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let Q : Fin 2 → Measure (Finset (Fin 2)) := fun _ ↦ minibatchMeasure 2 1
  let bL : Fin 2 → Finset (Fin 2) → E2 → ℝ :=
    fun r B θ ↦ ∑ k ∈ B, ‖θ - witnessCenter2D r k‖ ^ 2 / 2
  let bG : Fin 2 → Finset (Fin 2) → E2 → E2 :=
    fun r B θ ↦ ∑ k ∈ B, (θ - witnessCenter2D r k)
  let θ₀ : E2 := EuclideanSpace.single 0 1
  let θ_star : E2 := 0
  let ρ : ℝ := dgsamRhoMax 2 2 1 / 2
  have hinj : Function.Injective (fun p : Fin 2 × Fin 2 ↦ witnessCenter2D p.1 p.2) := by
    rintro ⟨r₁, k₁⟩ ⟨r₂, k₂⟩ h
    have h0 := congrArg (fun v : E2 ↦ v.ofLp 0) h
    have h1 := congrArg (fun v : E2 ↦ v.ofLp 1) h
    fin_cases r₁ <;> fin_cases k₁ <;> fin_cases r₂ <;> fin_cases k₂ <;>
      simp [witnessCenter2D] at h0 h1 ⊢ <;> norm_num at *
  have hsmooth : BatchLSmooth bL bG 2 := by
    rw [batchLSmooth_iff]; intro r B; rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, fun θ ↦ ?_, fun θ θ' ↦ ?_⟩
    · have hder (k : Fin 2) : HasFDerivAt (fun x : E2 ↦ ‖x - witnessCenter2D r k‖ ^ 2 / 2)
          (innerSL ℝ (θ - witnessCenter2D r k)) θ := by
        have hhalf := (TauCeti.hasLipschitzGrad_half_norm_sq (E := E2)).hasFDerivAt
          (θ - witnessCenter2D r k)
        have hcomp := hhalf.comp θ ((hasFDerivAt_id θ).sub_const (witnessCenter2D r k))
        exact hcomp.congr_fderiv (by ext v; simp [innerSL_apply_apply ℝ])
      exact (HasFDerivAt.fun_sum fun k _ ↦ hder k).congr_fderiv
        (by ext v; simp [bG, innerSL_apply_apply ℝ])
    · have hdiff : bG r B θ - bG r B θ' = (B.card : ℝ) • (θ - θ') := by
        simp only [bG, ← Finset.sum_sub_distrib, sub_sub_sub_cancel_right, Finset.sum_const,
          Nat.cast_smul_eq_nsmul]
      rw [hdiff, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_univ B).trans (by simp)) (norm_nonneg _)
  have hnorm0 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by simp
  have hnorm1 : ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ = 1 := by simp
  have htotEq (θ : E2) : totalDomLoss Q bL θ = ‖θ‖ ^ 2 / 2 + 1 / 2 := by
    rw [totalDomLoss_apply, Fin.sum_univ_two, domLoss_apply, domLoss_apply,
      integral_minibatch21_eq, integral_minibatch21_eq]
    have hc00 : witnessCenter2D 0 0 = EuclideanSpace.single 0 1 := rfl
    have hc01 : witnessCenter2D 0 1 = EuclideanSpace.single 1 1 := rfl
    have hc10 : witnessCenter2D 1 0 = -EuclideanSpace.single 0 1 := rfl
    have hc11 : witnessCenter2D 1 1 = -EuclideanSpace.single 1 1 := rfl
    simp only [bL, Finset.sum_singleton, hc00, hc01, hc10, hc11, smul_eq_mul]
    have h0 := norm_sub_sq_add_norm_add_sq_div_two θ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have h1 := norm_sub_sq_add_norm_add_sq_div_two θ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    rw [hnorm0] at h0; rw [hnorm1] at h1; linarith
  have hmin : IsMinOn (totalDomLoss Q bL) Set.univ θ_star := fun θ _ ↦ by
    change totalDomLoss Q bL 0 ≤ totalDomLoss Q bL θ
    rw [htotEq, htotEq, norm_zero]; nlinarith [sq_nonneg ‖θ‖]
  have hIntL : ∀ r θ, Integrable (fun B ↦ bL r B θ) (Q r) := fun _ _ ↦ Integrable.of_finite
  have hIntG : ∀ r θ, Integrable (fun B ↦ bG r B θ) (Q r) := fun _ _ ↦ Integrable.of_finite
  have hIntGSq : ∀ r θ, Integrable (fun B ↦ ‖bG r B θ‖ ^ 2) (Q r) :=
    fun _ _ ↦ Integrable.of_finite
  have her0 := expectedResidual_of_batchLSmooth_boundedBelow (by decide : 0 < 2) Q
    (by norm_num : (0 : ℝ) < 2) hsmooth hmin (fun _ _ ↦ 0)
    (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) zero_le_two)
    (fun _ ↦ Integrable.of_finite) hIntL hIntGSq
  have her : ExpectedResidual Q bL bG θ_star 2 0 2 := by
    convert her0 using 1
    change (2 : ℝ) = 2 * 2 * (totalDomLoss Q bL 0 - (2 : ℝ)⁻¹ * ∑ r : Fin 2, ∫ _, 0 ∂(Q r))
    rw [htotEq]; simp
  have hgap : totalDomLoss Q bL θ₀ - totalDomLoss Q bL θ_star = 1 / 2 := by
    dsimp [θ₀, θ_star]; rw [htotEq, htotEq, hnorm0, norm_zero]; norm_num
  have hT_min : dgsamTMin 2 2 2 0 2 (totalDomLoss Q bL θ₀ - totalDomLoss Q bL θ_star) 1 ≤
      ((288 : ℕ) : ℝ) := by rw [hgap, dgsamTMin_def]; norm_num
  have hρ_max_pos : 0 < dgsamRhoMax 2 2 1 :=
    dgsamRhoMax_pos (by decide) (by norm_num) (by norm_num)
  have hρ₀ : 0 < ρ := half_pos hρ_max_pos
  have hρ_le : ρ ≤ dgsamRhoMax 2 2 1 := half_le_self hρ_max_pos.le
  have hγ_pos : 0 < dgsamGammaMax 2 2 2 0 2 1 288 :=
    dgsamGammaMax_pos (by decide) (by norm_num) (by norm_num) (by decide)
  have hne : θ₀ ≠ θ_star := by
    intro h; have hn := congrArg norm h
    dsimp [θ₀, θ_star] at hn; rw [hnorm0, norm_zero] at hn; norm_num at hn
  have hstat := theorem_dgsam_stationary_at_gammaMax (by decide : 0 < 2) Q
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1) (by decide : 0 < 288)
    hsmooth her hIntL hIntG hIntGSq hT_min hρ₀.le hρ_le
  exact ⟨witnessCenter2D, bL, bG, θ₀, θ_star, ρ, hinj, fun _ _ _ ↦ rfl, hρ₀, hρ_le, hγ_pos, hne,
    hsmooth, her, hT_min, by simpa using hstat.1, by simpa using hstat.2⟩

end NonVacuityWitness

end Papers.arxiv_2503_23430
