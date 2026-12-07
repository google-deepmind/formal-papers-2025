module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Hoppe, Léo Baty, Louis Bouvier, Axel
   Parmentier, Maximilian Schiffer, "Structured Reinforcement Learning for Combinatorial
   Decision-Making", arXiv:2505.19053 (v2), https://arxiv.org/abs/2505.19053. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19053.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Data.EReal.Operations

/-!
# Sparse Perturbation Smoothing, Conjugate Duality, and Gaussian Sampling Law (`arXiv:2505.19053v2`)

Variational analysis, Gaussian smoothing differentiability, boundary score extension invariance,
and Monte Carlo sampling-law equivalence for the sparse perturbation regularizers in
*Structured Reinforcement Learning for Combinatorial Decision-Making* (`arXiv:2505.19053v2`):

1. **Simplex–moment-polytope duality and Gaussian integrability**: adjointness of `scoreLiftOp`
   and `actionMatrixOp`, simplex parameterization of `momentPolytope`, simplex-max representation
   (`perturbedMax_eq_sSup_probSimplex`, `sparsePerturbPotential_eq_integral_sSup`), Gaussian
   integrability (`integrable_norm_stdGaussian`, `integrable_perturbedMax_stdGaussian`), convexity
   (`convexOn_sparsePerturbPotential`), and $1$-Lipschitz continuity
   (`lipschitzWith_one_sparsePerturbPotential`).
2. **Conjugate duality, effective domains, and subdifferentials**: $\Gamma_0$ membership and
   biconjugation (`inGamma0_sparsePerturbSimplexReg`, `fenchelConjugate_sparsePerturbSimplexReg`,
   `fenchelConjugate_sparsePerturbMomentReg`, `inGamma0_sparsePerturbMomentReg`), effective domains
   (`sparsePerturbSimplexReg_ne_top_iff`, `sparsePerturbMomentReg_ne_top_iff`), Fenchel–Young loss
   decomposition (`fenchelYoungLoss_sparsePerturbMomentReg_eq`), and subdifferential nonemptiness
   (`subdifferential_sparsePerturbMomentReg_nonempty_of_pos_weights`).
3. **Almost-sure uniqueness, Berthet gradient, sampling law, and $-\infty$ invariance**:
   almost-sure injectivity (`ae_stdGaussian_injective_perturbedScore`), Fréchet gradient of
   `sparsePerturbPotential` (`hasGradientAt_sparsePerturbPotential`,
   `gradient_toReal_fenchelConjugate_sparsePerturbSimplexReg`), pushforward and i.i.d. product
   Gaussian sampling-law equivalence (`perturbedArgmaxDist_scoreLiftOp_apply`,
   `map_coLayer_stdGaussian_real_singleton`, `pi_stdGaussian_real_coLayer_eq_prod_gradient`),
   and $-\infty$ boundary extension invariance
   (`iSup_add_perturbedScore_eq_sup'_restrictScoreToSupport`,
   `add_perturbedScore_lt_iSup_of_eq_bot`).

## Main declarations

- `Papers.«arxiv-2505.19053».integrable_norm_stdGaussian`,
  `Papers.«arxiv-2505.19053».integrable_perturbedMax_stdGaussian`,
  `Papers.«arxiv-2505.19053».perturbedMax_eq_sSup_probSimplex`,
  `Papers.«arxiv-2505.19053».sparsePerturbPotential_eq_integral_sSup`,
  `Papers.«arxiv-2505.19053».convexOn_sparsePerturbPotential`,
  `Papers.«arxiv-2505.19053».lipschitzWith_one_sparsePerturbPotential`.
- `Papers.«arxiv-2505.19053».inGamma0_sparsePerturbSimplexReg`,
  `Papers.«arxiv-2505.19053».fenchelConjugate_sparsePerturbSimplexReg`,
  `Papers.«arxiv-2505.19053».sparsePerturbSimplexReg_ne_top_iff`,
  `Papers.«arxiv-2505.19053».fenchelConjugate_sparsePerturbMomentReg`,
  `Papers.«arxiv-2505.19053».sparsePerturbMomentReg_ne_top_iff`,
  `Papers.«arxiv-2505.19053».inGamma0_sparsePerturbMomentReg`,
  `Papers.«arxiv-2505.19053».subdifferential_sparsePerturbMomentReg_nonempty_of_pos_weights`.
- `Papers.«arxiv-2505.19053».ae_stdGaussian_injective_perturbedScore`,
  `Papers.«arxiv-2505.19053».perturbedArgmaxDist`,
  `Papers.«arxiv-2505.19053».perturbedArgmaxDist_eq_integral`,
  `Papers.«arxiv-2505.19053».hasGradientAt_sparsePerturbPotential`,
  `Papers.«arxiv-2505.19053».perturbedArgmaxDist_scoreLiftOp_apply`,
  `Papers.«arxiv-2505.19053».map_coLayer_stdGaussian_real_singleton`,
  `Papers.«arxiv-2505.19053».pi_stdGaussian_real_coLayer_eq_prod_gradient`,
  `Papers.«arxiv-2505.19053».iSup_add_perturbedScore_eq_sup'_restrictScoreToSupport`,
  `Papers.«arxiv-2505.19053».add_perturbedScore_lt_iSup_of_eq_bot`.

## Source correspondence

Anchored to `neurips_2025.tex` (`arXiv:2505.19053v2`):
- `\label{subsec:SRL}`, `\label{eq:FYloss_def}` (lines 409–417):
  `fenchelConjugate_sparsePerturbMomentReg`, `fenchelYoungLoss_sparsePerturbMomentReg_eq`.
- `\label{subsec:theory}`, `\label{prop:relation_primal_dual_static}`,
  `\label{eq:primal_dual_sampling}`, `\label{eq:primal_dual_dual}` (lines 480–494, 647–656):
  `subdifferential_sparsePerturbMomentReg_nonempty_of_pos_weights`,
  `perturbedArgmaxDist_scoreLiftOp_apply`, `map_coLayer_stdGaussian_real_singleton`,
  `pi_stdGaussian_real_coLayer_eq_prod_gradient`.
- `\label{app:proofs}`, `\label{eq:gradient_sparse_pert}`, `\label{eq:extension_nabla}`
  (lines 615–625): `perturbedMax_eq_sSup_probSimplex`, `sparsePerturbPotential_eq_integral_sSup`,
  `ae_stdGaussian_injective_perturbedScore`, `perturbedArgmaxDist_eq_integral`,
  `hasGradientAt_sparsePerturbPotential`, `iSup_add_perturbedScore_eq_sup'_restrictScoreToSupport`,
  `add_perturbedScore_lt_iSup_of_eq_bot`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti (fenchelConjugate subdifferential)
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2505_19053

/-! ### 1. Simplex–Moment Operators, Simplex-Max Duality, and $-\infty$ Score Invariance -/

section InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma single_mem_probSimplex {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    EuclideanSpace.single i (1 : ℝ) ∈ Convex.probSimplex ι := by
  rw [Convex.mem_probSimplex_iff]
  refine ⟨fun j ↦ by by_cases h : j = i <;> simp [EuclideanSpace.single, h], ?_⟩
  simp [EuclideanSpace.single]

private lemma inner_scoreLiftOp_eq_inner_actionMatrixOp (𝒜 : Finset E) (θ : E)
    (q : EuclideanSpace ℝ 𝒜) :
    ⟪scoreLiftOp 𝒜 θ, q⟫_ℝ = ⟪θ, actionMatrixOp 𝒜 q⟫_ℝ := by
  rw [actionMatrixOp_apply, inner_sum, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [scoreLiftOp_apply, real_inner_smul_right, RCLike.inner_apply, conj_trivial]

private lemma momentPolytope_eq_image_probSimplex (𝒜 : Finset E) :
    momentPolytope 𝒜 = actionMatrixOp 𝒜 '' Convex.probSimplex 𝒜 := by
  classical
  rw [momentPolytope_def]
  refine Subset.antisymm (convexHull_min ?_
    ((Convex.convex_probSimplex 𝒜).linear_image (actionMatrixOp 𝒜).toLinearMap)) ?_
  · intro x hx
    exact ⟨EuclideanSpace.single (⟨x, hx⟩ : 𝒜) (1 : ℝ),
      single_mem_probSimplex (⟨x, hx⟩ : 𝒜),
      by simp [actionMatrixOp_apply, EuclideanSpace.single]⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [Convex.mem_probSimplex_iff] at hq
    rw [actionMatrixOp_apply]
    exact (convex_convexHull ℝ (𝒜 : Set E)).sum_mem (fun a _ ↦ hq.1 a) hq.2
      fun a _ ↦ subset_convexHull ℝ (𝒜 : Set E) a.2

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma isGreatest_inner_probSimplex {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty)
    (u : EuclideanSpace ℝ 𝒜) :
    IsGreatest ((fun q : EuclideanSpace ℝ 𝒜 ↦ ⟪u, q⟫_ℝ) '' Convex.probSimplex 𝒜)
      ((Finset.univ : Finset 𝒜).sup' (Finset.univ_nonempty_iff.mpr h𝒜.to_subtype)
        (fun a : 𝒜 ↦ u a)) := by
  classical
  set hne := Finset.univ_nonempty_iff.mpr h𝒜.to_subtype
  obtain ⟨aStar, _, haStar⟩ := (Finset.univ : Finset 𝒜).exists_mem_eq_sup' hne (fun a : 𝒜 ↦ u a)
  refine ⟨⟨EuclideanSpace.single aStar (1 : ℝ), single_mem_probSimplex aStar, ?_⟩, ?_⟩
  · rw [haStar]; simp [PiLp.inner_apply, EuclideanSpace.single]
  · rintro _ ⟨q, hq, rfl⟩
    rw [Convex.mem_probSimplex_iff] at hq
    calc ⟪u, q⟫_ℝ = ∑ a : 𝒜, q a * u a := by simp [PiLp.inner_apply]
      _ ≤ ∑ a : 𝒜, q a * (Finset.univ : Finset 𝒜).sup' hne (fun b : 𝒜 ↦ u b) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun b : 𝒜 ↦ u b) (Finset.mem_univ a)) (hq.1 a)
      _ = (Finset.univ : Finset 𝒜).sup' hne (fun b : 𝒜 ↦ u b) := by
          rw [← Finset.sum_mul, hq.2, one_mul]

/-- The finite maximum of perturbed scores over $\mathcal{A}$ coincides with the supremum of
$\langle \gamma + \varepsilon A^\top z, q \rangle$ over $q \in \Delta^{\mathcal{A}}$. -/
theorem perturbedMax_eq_sSup_probSimplex (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (γ : EuclideanSpace ℝ 𝒜) (z : E) :
    (Finset.univ : Finset 𝒜).sup' (Finset.univ_nonempty_iff.mpr h𝒜.to_subtype)
        (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ) =
      sSup ((fun q : EuclideanSpace ℝ 𝒜 ↦ ⟪γ + ε • scoreLiftOp 𝒜 z, q⟫_ℝ) ''
        Convex.probSimplex 𝒜) := by
  simpa [scoreLiftOp_apply] using
    (isGreatest_inner_probSimplex h𝒜 (γ + ε • scoreLiftOp 𝒜 z)).csSup_eq.symm

private lemma abs_perturbedMax_sub_le {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (γ₁ γ₂ : EuclideanSpace ℝ 𝒜) (z : E) :
    |(Finset.univ : Finset 𝒜).sup' (Finset.univ_nonempty_iff.mpr h𝒜.to_subtype)
        (fun a : 𝒜 ↦ γ₁ a + ε * ⟪z, (a : E)⟫_ℝ) -
      (Finset.univ : Finset 𝒜).sup' (Finset.univ_nonempty_iff.mpr h𝒜.to_subtype)
        (fun a : 𝒜 ↦ γ₂ a + ε * ⟪z, (a : E)⟫_ℝ)| ≤ ‖γ₁ - γ₂‖ := by
  set hne := Finset.univ_nonempty_iff.mpr h𝒜.to_subtype
  have hhalf (u v : EuclideanSpace ℝ 𝒜) :
      (Finset.univ : Finset 𝒜).sup' hne (fun a : 𝒜 ↦ u a + ε * ⟪z, (a : E)⟫_ℝ) -
        (Finset.univ : Finset 𝒜).sup' hne (fun a : 𝒜 ↦ v a + ε * ⟪z, (a : E)⟫_ℝ) ≤ ‖u - v‖ := by
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun a _ ↦ ?_
    have hcoord : u a - v a ≤ ‖u - v‖ := (le_abs_self _).trans (PiLp.norm_apply_le (u - v) a)
    linarith [Finset.le_sup' (fun b : 𝒜 ↦ v b + ε * ⟪z, (b : E)⟫_ℝ) (Finset.mem_univ a)]
  exact abs_sub_le_iff.mpr ⟨hhalf γ₁ γ₂, norm_sub_rev γ₁ γ₂ ▸ hhalf γ₂ γ₁⟩

/-- Canonical Dirac simplex maximizer $\delta_{a^*(z)} \in \Delta^{\mathcal{A}}$ attaining
$\max_{q \in \Delta^{\mathcal{A}}} \langle \gamma + \varepsilon A^\top z, q \rangle$. -/
noncomputable def perturbedSimplexArgmax (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (γ : EuclideanSpace ℝ 𝒜) (z : E) : EuclideanSpace ℝ 𝒜 :=
  by
    classical
    exact EuclideanSpace.single
      (((Finset.univ : Finset 𝒜).exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr h𝒜.to_subtype)
        (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ)).choose) (1 : ℝ)

lemma perturbedSimplexArgmax_def (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (γ : EuclideanSpace ℝ 𝒜) (z : E) :
    perturbedSimplexArgmax 𝒜 h𝒜 ε γ z =
      (by
        classical
        exact EuclideanSpace.single
          (((Finset.univ : Finset 𝒜).exists_mem_eq_sup'
            (Finset.univ_nonempty_iff.mpr h𝒜.to_subtype)
            (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ)).choose) (1 : ℝ)) := by rfl

/-- For every `z`, `perturbedSimplexArgmax` lies in `Convex.probSimplex 𝒜` and maximizes
`q ↦ ⟪γ + ε • scoreLiftOp 𝒜 z, q⟫_ℝ` over `Convex.probSimplex 𝒜`. -/
lemma isMaxOn_perturbedSimplexArgmax (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (γ : EuclideanSpace ℝ 𝒜) (z : E) :
    perturbedSimplexArgmax 𝒜 h𝒜 ε γ z ∈ Convex.probSimplex 𝒜 ∧
      IsMaxOn (fun q : EuclideanSpace ℝ 𝒜 ↦ ⟪γ + ε • scoreLiftOp 𝒜 z, q⟫_ℝ)
        (Convex.probSimplex 𝒜) (perturbedSimplexArgmax 𝒜 h𝒜 ε γ z) := by
  classical
  set hne := Finset.univ_nonempty_iff.mpr h𝒜.to_subtype
  set aStar := ((Finset.univ : Finset 𝒜).exists_mem_eq_sup' hne
    (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ)).choose
  have haStar : (Finset.univ : Finset 𝒜).sup' hne (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ) =
      γ aStar + ε * ⟪z, (aStar : E)⟫_ℝ :=
    ((Finset.univ : Finset 𝒜).exists_mem_eq_sup' hne
      (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ)).choose_spec.2
  have hps : perturbedSimplexArgmax 𝒜 h𝒜 ε γ z = EuclideanSpace.single aStar (1 : ℝ) := by
    rw [perturbedSimplexArgmax_def]
  refine ⟨hps ▸ single_mem_probSimplex aStar, fun q hq ↦ ?_⟩
  change ⟪γ + ε • scoreLiftOp 𝒜 z, q⟫_ℝ ≤
    ⟪γ + ε • scoreLiftOp 𝒜 z, perturbedSimplexArgmax 𝒜 h𝒜 ε γ z⟫_ℝ
  have hval : ⟪γ + ε • scoreLiftOp 𝒜 z, perturbedSimplexArgmax 𝒜 h𝒜 ε γ z⟫_ℝ =
      (Finset.univ : Finset 𝒜).sup' hne (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ) := by
    rw [hps, haStar]; simp [PiLp.inner_apply, EuclideanSpace.single]
  rw [hval]
  simpa [scoreLiftOp_apply] using
    (isGreatest_inner_probSimplex h𝒜 (γ + ε • scoreLiftOp 𝒜 z)).2 ⟨q, hq, rfl⟩

private lemma fenchelConjugate_momentPolytopeReg_of_eq_top (𝒜 : Finset E)
    {Ω : EuclideanSpace ℝ 𝒜 → EReal} (hΩ : ∀ q ∉ Convex.probSimplex 𝒜, Ω q = ⊤) (θ : E) :
    fenchelConjugate (innerₗ E) (momentPolytopeReg 𝒜 Ω) θ =
      fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜)) Ω (scoreLiftOp 𝒜 θ) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun μ ↦ ?_)
    (TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ 𝒜)) fun q ↦ ?_)
  · rw [momentPolytopeReg_def, innerₗ_apply_apply]
    refine EReal.coe_sub_le_comm.mpr (le_iInf₂ fun q hq ↦ EReal.coe_sub_le_comm.mpr ?_)
    rw [← hq.2, real_inner_comm, ← inner_scoreLiftOp_eq_inner_actionMatrixOp, real_inner_comm]
    exact TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜)) Ω q (scoreLiftOp 𝒜 θ)
  · by_cases hq : q ∈ Convex.probSimplex 𝒜
    · rw [innerₗ_apply_apply, real_inner_comm, inner_scoreLiftOp_eq_inner_actionMatrixOp,
        real_inner_comm]
      refine (EReal.sub_le_sub le_rfl ?_).trans
        (TauCeti.sub_le_fenchelConjugate (innerₗ E) (momentPolytopeReg 𝒜 Ω)
          (actionMatrixOp 𝒜 q) θ)
      rw [momentPolytopeReg_def]; exact iInf₂_le q ⟨hq, rfl⟩
    · rw [hΩ q hq, EReal.sub_top]; exact bot_le

/-- Boundary $-\infty$ score invariance: for $\gamma : \mathcal{A} \to \mathrm{EReal}$ with nonempty
effective support $\hat{\mathcal{A}}(\gamma)$ and no $+\infty$ entries, the perturbed supremum over
$\mathcal{A}$ equals the finite maximum over $\hat{\mathcal{A}}(\gamma)$. -/
theorem iSup_add_perturbedScore_eq_sup'_restrictScoreToSupport (𝒜 : Finset E) (ε : ℝ)
    {γ : 𝒜 → EReal} (hS : (effectiveActionFinset 𝒜 γ).Nonempty) (hntop : ∀ a : 𝒜, γ a ≠ ⊤)
    (z : E) :
    (⨆ a : 𝒜, (γ a + ((ε * ⟪z, (a : E)⟫_ℝ : ℝ) : EReal))) =
      (((Finset.univ : Finset (effectiveActionFinset 𝒜 γ)).sup'
        (Finset.univ_nonempty_iff.mpr hS.to_subtype)
        (fun b ↦ restrictScoreToSupport 𝒜 γ b + ε * ⟪z, (b : E)⟫_ℝ) : ℝ) : EReal) := by
  set hne := Finset.univ_nonempty_iff.mpr hS.to_subtype
  refine le_antisymm (iSup_le fun a ↦ ?_) ?_
  · by_cases ha : (a : E) ∈ effectiveActionFinset 𝒜 γ
    · have hbot : γ a ≠ ⊥ := (mem_effectiveActionFinset_iff.mp ha).2.ne'
      rw [← EReal.coe_toReal (hntop a) hbot, ← EReal.coe_add, EReal.coe_le_coe_iff]
      simpa [restrictScoreToSupport_apply] using Finset.le_sup'
        (f := fun b : effectiveActionFinset 𝒜 γ ↦ restrictScoreToSupport 𝒜 γ b + ε * ⟪z, (b : E)⟫_ℝ)
        (Finset.mem_univ ⟨a.1, ha⟩)
    · have hbot : γ a = ⊥ := by
        by_contra hnb; exact ha (mem_effectiveActionFinset_iff.mpr ⟨a.2, bot_lt_iff_ne_bot.mpr hnb⟩)
      rw [hbot, EReal.bot_add]; exact bot_le
  · obtain ⟨b₀, _, hb₀⟩ := (Finset.univ : Finset (effectiveActionFinset 𝒜 γ)).exists_mem_eq_sup' hne
      (fun b ↦ restrictScoreToSupport 𝒜 γ b + ε * ⟪z, (b : E)⟫_ℝ)
    obtain ⟨hb₀_mem, hb₀_gt⟩ := mem_effectiveActionFinset_iff.mp b₀.2
    rw [hb₀, restrictScoreToSupport_apply]
    refine le_trans ?_ (le_iSup (fun a : 𝒜 ↦ γ a + ((ε * ⟪z, (a : E)⟫_ℝ : ℝ) : EReal))
      ⟨b₀.1, hb₀_mem⟩)
    rw [EReal.coe_add, EReal.coe_toReal (hntop ⟨b₀.1, hb₀_mem⟩) hb₀_gt.ne']

/-- No action $a \in \mathcal{A}$ with $\gamma_a = -\infty$ ever attains the perturbed score
supremum when $\hat{\mathcal{A}}(\gamma)$ is nonempty and $\gamma$ has no $+\infty$ entries. -/
theorem add_perturbedScore_lt_iSup_of_eq_bot (𝒜 : Finset E) (ε : ℝ) {γ : 𝒜 → EReal}
    (hS : (effectiveActionFinset 𝒜 γ).Nonempty) (hntop : ∀ a : 𝒜, γ a ≠ ⊤) {a : 𝒜}
    (ha : γ a = ⊥) (z : E) :
    γ a + ((ε * ⟪z, (a : E)⟫_ℝ : ℝ) : EReal) <
      ⨆ b : 𝒜, (γ b + ((ε * ⟪z, (b : E)⟫_ℝ : ℝ) : EReal)) := by
  rw [ha, EReal.bot_add, iSup_add_perturbedScore_eq_sup'_restrictScoreToSupport 𝒜 ε hS hntop z]
  exact EReal.bot_lt_coe _

end InnerProductGeometry

/-! ### 2. Perturbed Argmax Distributions and Potential Identities -/

section PerturbedArgmaxDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Perturbed argmax simplex distribution
$(\mathbb{P}_Z(\forall b \in \mathcal{A},\; \gamma_b + \varepsilon \langle Z, b \rangle \le
\gamma_a + \varepsilon \langle Z, a \rangle))_{a \in \mathcal{A}}$ under $Z \sim \mathcal{N}(0, I)$.
-/
noncomputable def perturbedArgmaxDist (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (γ : EuclideanSpace ℝ 𝒜) : EuclideanSpace ℝ 𝒜 :=
  WithLp.toLp 2 (fun a : 𝒜 ↦ (stdGaussian E).real
    {z : E | (Finset.univ : Finset 𝒜).sup' (Finset.univ_nonempty_iff.mpr h𝒜.to_subtype)
      (fun b : 𝒜 ↦ γ b + ε * ⟪z, (b : E)⟫_ℝ) ≤ γ a + ε * ⟪z, (a : E)⟫_ℝ})

lemma perturbedArgmaxDist_def (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (γ : EuclideanSpace ℝ 𝒜) :
    perturbedArgmaxDist 𝒜 h𝒜 ε γ =
      WithLp.toLp 2 (fun a : 𝒜 ↦ (stdGaussian E).real
        {z : E | (Finset.univ : Finset 𝒜).sup' (Finset.univ_nonempty_iff.mpr h𝒜.to_subtype)
          (fun b : 𝒜 ↦ γ b + ε * ⟪z, (b : E)⟫_ℝ) ≤ γ a + ε * ⟪z, (a : E)⟫_ℝ}) := by rfl

@[simp, grind =]
lemma perturbedArgmaxDist_apply (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (γ : EuclideanSpace ℝ 𝒜) (a : 𝒜) :
    perturbedArgmaxDist 𝒜 h𝒜 ε γ a =
      (stdGaussian E).real
        {z : E | ∀ b : 𝒜, γ b + ε * ⟪z, (b : E)⟫_ℝ ≤ γ a + ε * ⟪z, (a : E)⟫_ℝ} := by
  simp only [perturbedArgmaxDist, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

/-- Simplex-maximum integral formula for `sparsePerturbPotential`:
$F_{\varepsilon, \Delta}(\gamma) = \mathbb{E}_Z[\sup_{q \in \Delta^{\mathcal{A}}}
\langle \gamma + \varepsilon A^\top Z, q \rangle]$. -/
theorem sparsePerturbPotential_eq_integral_sSup (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (γ : EuclideanSpace ℝ 𝒜) :
    sparsePerturbPotential 𝒜 h𝒜 ε γ =
      ∫ z, sSup ((fun q : EuclideanSpace ℝ 𝒜 ↦ ⟪γ + ε • scoreLiftOp 𝒜 z, q⟫_ℝ) ''
        Convex.probSimplex 𝒜) ∂(stdGaussian E) := by
  rw [sparsePerturbPotential_def]
  congr 1 with z
  exact perturbedMax_eq_sSup_probSimplex 𝒜 h𝒜 ε γ z

/-- Evaluating `sparsePerturbPotential` on lifted scores $A^\top \theta$ yields
$\mathbb{E}_Z[\max_{a \in \mathcal{A}} \langle \theta + \varepsilon Z, a \rangle]$. -/
theorem sparsePerturbPotential_scoreLiftOp (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) (θ : E) :
    sparsePerturbPotential 𝒜 h𝒜 ε (scoreLiftOp 𝒜 θ) =
      ∫ z, 𝒜.sup' h𝒜 (fun a ↦ ⟪θ + ε • z, a⟫_ℝ) ∂(stdGaussian E) := by
  rw [sparsePerturbPotential_def]
  congr 1 with z
  refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) (Finset.sup'_le _ _ fun a ha ↦ ?_)
  · rw [scoreLiftOp_apply, ← real_inner_smul_left, ← inner_add_left]
    exact Finset.le_sup' (fun b ↦ ⟪θ + ε • z, b⟫_ℝ) a.2
  · have hle := Finset.le_sup'
      (f := fun b : 𝒜 ↦ scoreLiftOp 𝒜 θ b + ε * ⟪z, (b : E)⟫_ℝ) (Finset.mem_univ ⟨a, ha⟩)
    rwa [scoreLiftOp_apply, ← real_inner_smul_left, ← inner_add_left] at hle

end PerturbedArgmaxDefs

/-! ### 3. Gaussian Integrability, Convexity, and Conjugate Duality -/

section SparsePerturbationDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Euclidean norm $z \mapsto \|z\|$ is integrable under `ProbabilityTheory.stdGaussian E`. -/
theorem integrable_norm_stdGaussian : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) :=
  (IsGaussian.integrable_id (μ := stdGaussian E)).norm

/-- For every nonempty finite action set $\mathcal{A}$, noise scale $\varepsilon \in \mathbb{R}$,
and $\gamma \in \mathbb{R}^{\mathcal{A}}$, the perturbed maximum is integrable under
`stdGaussian E`. -/
theorem integrable_perturbedMax_stdGaussian (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (γ : EuclideanSpace ℝ 𝒜) :
    Integrable (fun z : E ↦
      (Finset.univ : Finset 𝒜).sup' (Finset.univ_nonempty_iff.mpr h𝒜.to_subtype)
        (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ)) (stdGaussian E) := by
  set hne := Finset.univ_nonempty_iff.mpr h𝒜.to_subtype
  set M₁ : ℝ := (Finset.univ : Finset 𝒜).sup' hne (fun a : 𝒜 ↦ |γ a|)
  set M₂ : ℝ := (Finset.univ : Finset 𝒜).sup' hne (fun a : 𝒜 ↦ ‖(a : E)‖)
  have hcont : Continuous (fun z : E ↦ (Finset.univ : Finset 𝒜).sup' hne
      (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ)) :=
    Continuous.finset_sup'_apply _ fun a _ ↦
      continuous_const.add (continuous_const.mul (continuous_id.inner continuous_const))
  refine ((integrable_const M₁).add (integrable_norm_stdGaussian.const_mul (|ε| * M₂))).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  obtain ⟨a₀, _, ha₀⟩ := (Finset.univ : Finset 𝒜).exists_mem_eq_sup' hne
    (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ)
  rw [Real.norm_eq_abs, ha₀]
  change |γ a₀ + ε * ⟪z, (a₀ : E)⟫_ℝ| ≤ M₁ + |ε| * M₂ * ‖z‖
  have hγ : |γ a₀| ≤ M₁ := Finset.le_sup' (fun a : 𝒜 ↦ |γ a|) (Finset.mem_univ a₀)
  have ha : ‖z‖ * ‖(a₀ : E)‖ ≤ M₂ * ‖z‖ := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun a : 𝒜 ↦ ‖(a : E)‖) (Finset.mem_univ a₀)) (norm_nonneg z)
  have htri : |γ a₀ + ε * ⟪z, (a₀ : E)⟫_ℝ| ≤ |γ a₀| + |ε| * (‖z‖ * ‖(a₀ : E)‖) :=
    ((abs_add_le _ _).trans_eq (by rw [abs_mul])).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z _) (abs_nonneg ε)))
  linarith [mul_le_mul_of_nonneg_left ha (abs_nonneg ε)]

/-- Constant-shift equivariance of `sparsePerturbPotential`: adding $c \mathbf{1}$ shifts
$F_{\varepsilon, \Delta}$ by $c$. -/
theorem sparsePerturbPotential_add_const (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (γ : EuclideanSpace ℝ 𝒜) (c : ℝ) :
    sparsePerturbPotential 𝒜 h𝒜 ε (γ + WithLp.toLp 2 (fun _ : 𝒜 ↦ c)) =
      sparsePerturbPotential 𝒜 h𝒜 ε γ + c := by
  set hne := Finset.univ_nonempty_iff.mpr h𝒜.to_subtype
  have hpt (z : E) : (Finset.univ : Finset 𝒜).sup' hne
        (fun a : 𝒜 ↦ (γ + WithLp.toLp 2 (fun _ : 𝒜 ↦ c)) a + ε * ⟪z, (a : E)⟫_ℝ) =
      (Finset.univ : Finset 𝒜).sup' hne (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ) + c := by
    refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) ?_
    · change (γ a + c) + ε * ⟪z, (a : E)⟫_ℝ ≤ _
      linarith [Finset.le_sup' (fun b : 𝒜 ↦ γ b + ε * ⟪z, (b : E)⟫_ℝ) (Finset.mem_univ a)]
    · rw [← le_sub_iff_add_le]
      refine Finset.sup'_le _ _ fun a _ ↦ ?_
      have hle := Finset.le_sup'
        (f := fun b : 𝒜 ↦ (γ + WithLp.toLp 2 (fun _ : 𝒜 ↦ c)) b + ε * ⟪z, (b : E)⟫_ℝ)
        (Finset.mem_univ a)
      change (γ a + c) + ε * ⟪z, (a : E)⟫_ℝ ≤ _ at hle
      linarith
  simp_rw [sparsePerturbPotential_def, hpt]
  rw [integral_add (integrable_perturbedMax_stdGaussian 𝒜 h𝒜 ε γ) (integrable_const c),
    integral_const]
  simp

/-- Jensen lower bound: for every $q \in \Delta^{\mathcal{A}}$ and
$\gamma \in \mathbb{R}^{\mathcal{A}}$,
$\langle \gamma, q \rangle \le F_{\varepsilon, \Delta}(\gamma)$. -/
theorem inner_le_sparsePerturbPotential {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (γ : EuclideanSpace ℝ 𝒜) {q : EuclideanSpace ℝ 𝒜} (hq : q ∈ Convex.probSimplex 𝒜) :
    ⟪γ, q⟫_ℝ ≤ sparsePerturbPotential 𝒜 h𝒜 ε γ := by
  let L : StrongDual ℝ E := innerSL ℝ (actionMatrixOp 𝒜 q)
  have hintL : Integrable (fun z : E ↦ ε * L z) (stdGaussian E) :=
    (IsGaussian.integrable_dual (stdGaussian E) L).const_mul ε
  have hle : ∀ z : E, ⟪γ, q⟫_ℝ + ε * L z ≤
      (Finset.univ : Finset 𝒜).sup' (Finset.univ_nonempty_iff.mpr h𝒜.to_subtype)
        (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ) := fun z ↦ by
    have heq : ⟪γ, q⟫_ℝ + ε * L z = ⟪γ + ε • scoreLiftOp 𝒜 z, q⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left, inner_scoreLiftOp_eq_inner_actionMatrixOp]
      simp only [L, innerSL_apply_apply, real_inner_comm z (actionMatrixOp 𝒜 q)]
    rw [heq]
    simpa [scoreLiftOp_apply] using
      (isGreatest_inner_probSimplex h𝒜 (γ + ε • scoreLiftOp 𝒜 z)).2 ⟨q, hq, rfl⟩
  have hint_eq : ∫ z, (⟪γ, q⟫_ℝ + ε * L z) ∂(stdGaussian E) = ⟪γ, q⟫_ℝ := by
    rw [integral_add (integrable_const _) hintL, integral_const, integral_const_mul,
      integral_strongDual_stdGaussian]
    simp
  rw [← hint_eq, sparsePerturbPotential_def]
  exact integral_mono ((integrable_const _).add hintL)
    (integrable_perturbedMax_stdGaussian 𝒜 h𝒜 ε γ) hle

/-- Global convexity of `sparsePerturbPotential` on $\mathbb{R}^{\mathcal{A}}$. -/
theorem convexOn_sparsePerturbPotential (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) :
    ConvexOn ℝ Set.univ (sparsePerturbPotential 𝒜 h𝒜 ε) := by
  refine ⟨convex_univ, fun γ₁ _ γ₂ _ t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  simp only [sparsePerturbPotential_def, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrable_perturbedMax_stdGaussian 𝒜 h𝒜 ε γ₁).const_mul t₁)
    ((integrable_perturbedMax_stdGaussian 𝒜 h𝒜 ε γ₂).const_mul t₂)]
  refine integral_mono (integrable_perturbedMax_stdGaussian 𝒜 h𝒜 ε (t₁ • γ₁ + t₂ • γ₂))
    (((integrable_perturbedMax_stdGaussian 𝒜 h𝒜 ε γ₁).const_mul t₁).add
      ((integrable_perturbedMax_stdGaussian 𝒜 h𝒜 ε γ₂).const_mul t₂)) fun z ↦
    Finset.sup'_le _ _ fun a _ ↦ ?_
  have h1 := Finset.le_sup' (fun b : 𝒜 ↦ γ₁ b + ε * ⟪z, (b : E)⟫_ℝ) (Finset.mem_univ a)
  have h2 := Finset.le_sup' (fun b : 𝒜 ↦ γ₂ b + ε * ⟪z, (b : E)⟫_ℝ) (Finset.mem_univ a)
  have hlin : (t₁ • γ₁ + t₂ • γ₂) a + ε * ⟪z, (a : E)⟫_ℝ =
      t₁ * (γ₁ a + ε * ⟪z, (a : E)⟫_ℝ) + t₂ * (γ₂ a + ε * ⟪z, (a : E)⟫_ℝ) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination ε * ⟪z, (a : E)⟫_ℝ * ht.symm
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ht₁) (mul_le_mul_of_nonneg_left h2 ht₂)

/-- `sparsePerturbPotential` is $1$-Lipschitz on `EuclideanSpace ℝ 𝒜`. -/
theorem lipschitzWith_one_sparsePerturbPotential (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) :
    LipschitzWith 1 (sparsePerturbPotential 𝒜 h𝒜 ε) := by
  set hne := Finset.univ_nonempty_iff.mpr h𝒜.to_subtype
  refine LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, sparsePerturbPotential_def,
    sparsePerturbPotential_def, ← integral_sub (integrable_perturbedMax_stdGaussian 𝒜 h𝒜 ε γ₁)
      (integrable_perturbedMax_stdGaussian 𝒜 h𝒜 ε γ₂)]
  refine (norm_integral_le_integral_norm fun z : E ↦
    (Finset.univ : Finset 𝒜).sup' hne (fun a : 𝒜 ↦ γ₁ a + ε * ⟪z, (a : E)⟫_ℝ) -
      (Finset.univ : Finset 𝒜).sup' hne (fun a : 𝒜 ↦ γ₂ a + ε * ⟪z, (a : E)⟫_ℝ)).trans ?_
  have hle := integral_mono ((integrable_perturbedMax_stdGaussian 𝒜 h𝒜 ε γ₁).sub
      (integrable_perturbedMax_stdGaussian 𝒜 h𝒜 ε γ₂)).norm (integrable_const ‖γ₁ - γ₂‖)
    fun z ↦ by simpa [Real.norm_eq_abs] using abs_perturbedMax_sub_le h𝒜 ε γ₁ γ₂ z
  simpa using hle

/-- Continuity of `sparsePerturbPotential` on `EuclideanSpace ℝ 𝒜`. -/
theorem continuous_sparsePerturbPotential (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) :
    Continuous (sparsePerturbPotential 𝒜 h𝒜 ε) :=
  (lipschitzWith_one_sparsePerturbPotential 𝒜 h𝒜 ε).continuous

private lemma inGamma0_coe_sparsePerturbPotential (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) :
    VariationalAnalysis.InGamma0 (fun γ ↦ (sparsePerturbPotential 𝒜 h𝒜 ε γ : EReal)) :=
  VariationalAnalysis.inGamma0_coe_of_convexOn (convexOn_sparsePerturbPotential 𝒜 h𝒜 ε)
    (continuous_sparsePerturbPotential 𝒜 h𝒜 ε)

/-- The sparse perturbation simplex regularizer $\Omega_{\varepsilon, \Delta}$ belongs to
$\Gamma_0(\mathbb{R}^{\mathcal{A}})$. -/
theorem inGamma0_sparsePerturbSimplexReg (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) :
    VariationalAnalysis.InGamma0 (sparsePerturbSimplexReg 𝒜 h𝒜 ε) := by
  rw [sparsePerturbSimplexReg_def]
  exact (inGamma0_coe_sparsePerturbPotential 𝒜 h𝒜 ε).fenchelConjugate

/-- Fenchel–Moreau biconjugate recovery $\Omega_{\varepsilon, \Delta}^*(\gamma) =
F_{\varepsilon, \Delta}(\gamma)$. -/
@[simp, grind =]
theorem fenchelConjugate_sparsePerturbSimplexReg (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (γ : EuclideanSpace ℝ 𝒜) :
    fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜)) (sparsePerturbSimplexReg 𝒜 h𝒜 ε) γ =
      (sparsePerturbPotential 𝒜 h𝒜 ε γ : EReal) := by
  rw [sparsePerturbSimplexReg_def]
  exact congrFun (inGamma0_coe_sparsePerturbPotential 𝒜 h𝒜 ε).biconjugate_eq γ

/-- On $\Delta^{\mathcal{A}}$, $\Omega_{\varepsilon, \Delta}(q) \le 0$. -/
theorem sparsePerturbSimplexReg_le_zero_of_mem_probSimplex {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty)
    (ε : ℝ) {q : EuclideanSpace ℝ 𝒜} (hq : q ∈ Convex.probSimplex 𝒜) :
    sparsePerturbSimplexReg 𝒜 h𝒜 ε q ≤ 0 := by
  rw [sparsePerturbSimplexReg_def]
  refine TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ 𝒜)) fun γ ↦ ?_
  rw [innerₗ_apply_apply, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff, sub_nonpos]
  exact inner_le_sparsePerturbPotential h𝒜 ε γ hq

private lemma ereal_eq_top_of_forall_coe_le {x : EReal} (h : ∀ M : ℝ, (M : EReal) ≤ x) :
    x = ⊤ := by
  induction x with
  | top => rfl
  | bot => exact absurd (h 0) (not_le_of_gt (EReal.bot_lt_coe 0))
  | coe r => linarith [EReal.coe_le_coe_iff.mp (h (r + 1))]

/-- Outside $\Delta^{\mathcal{A}}$, $\Omega_{\varepsilon, \Delta}(q) = +\infty$. -/
theorem sparsePerturbSimplexReg_eq_top_of_notMem_probSimplex {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty)
    (ε : ℝ) {q : EuclideanSpace ℝ 𝒜} (hq : q ∉ Convex.probSimplex 𝒜) :
    sparsePerturbSimplexReg 𝒜 h𝒜 ε q = ⊤ := by
  classical
  rw [Convex.mem_probSimplex_iff, not_and_or] at hq
  refine ereal_eq_top_of_forall_coe_le fun M ↦ ?_
  set F0 := sparsePerturbPotential 𝒜 h𝒜 ε 0
  rcases hq with hneg | hsum
  · push Not at hneg
    obtain ⟨a₀, ha₀⟩ := hneg
    have hpos : 0 < -q a₀ := neg_pos.mpr ha₀
    set t : ℝ := max 0 ((M + F0) / (-q a₀))
    have ht : 0 ≤ t := le_max_left _ _
    set γ : EuclideanSpace ℝ 𝒜 := -(t • EuclideanSpace.single a₀ (1 : ℝ))
    have hF_le : sparsePerturbPotential 𝒜 h𝒜 ε γ ≤ F0 := by
      simp only [sparsePerturbPotential_def, F0]
      refine integral_mono (integrable_perturbedMax_stdGaussian 𝒜 h𝒜 ε γ)
        (integrable_perturbedMax_stdGaussian 𝒜 h𝒜 ε 0) fun z ↦ Finset.sup'_le _ _ fun b _ ↦ ?_
      have hγb : γ b ≤ (0 : EuclideanSpace ℝ 𝒜) b := by
        by_cases hb : b = a₀ <;> simp [γ, EuclideanSpace.single, hb, ht]
      linarith [Finset.le_sup'
        (f := fun c : 𝒜 ↦ (0 : EuclideanSpace ℝ 𝒜) c + ε * ⟪z, (c : E)⟫_ℝ) (Finset.mem_univ b)]
    have hinner : ⟪γ, q⟫_ℝ = t * (-q a₀) := by
      simp [γ, PiLp.inner_apply, EuclideanSpace.single, mul_comm]
    have ht_mul : M + F0 ≤ t * (-q a₀) :=
      (div_le_iff₀ hpos).mp (le_max_right 0 ((M + F0) / (-q a₀)))
    rw [sparsePerturbSimplexReg_def]
    refine le_trans (EReal.coe_le_coe_iff.mpr (show M ≤ ⟪γ, q⟫_ℝ - sparsePerturbPotential 𝒜 h𝒜 ε γ
      by linarith)) ?_
    simpa [innerₗ_apply_apply, EReal.coe_sub] using
      TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜))
        (fun u ↦ (sparsePerturbPotential 𝒜 h𝒜 ε u : EReal)) γ q
  · have hs : ∑ a : 𝒜, q a - 1 ≠ 0 := sub_ne_zero.mpr hsum
    set c : ℝ := (M + F0) / (∑ a : 𝒜, q a - 1)
    set γ : EuclideanSpace ℝ 𝒜 := WithLp.toLp 2 (fun _ : 𝒜 ↦ c)
    have hF_eq : sparsePerturbPotential 𝒜 h𝒜 ε γ = F0 + c := by
      simpa [γ, F0] using sparsePerturbPotential_add_const 𝒜 h𝒜 ε 0 c
    have hinner : ⟪γ, q⟫_ℝ = c * ∑ a : 𝒜, q a := by
      simp [γ, PiLp.inner_apply, Finset.sum_mul, mul_comm]
    have hM : M = ⟪γ, q⟫_ℝ - sparsePerturbPotential 𝒜 h𝒜 ε γ := by
      rw [hinner, hF_eq, show c * ∑ a : 𝒜, q a - (F0 + c) = c * (∑ a : 𝒜, q a - 1) - F0 by ring,
        div_mul_cancel₀ _ hs, add_sub_cancel_right]
    rw [sparsePerturbSimplexReg_def, hM]
    simpa [innerₗ_apply_apply, EReal.coe_sub] using
      TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜))
        (fun u ↦ (sparsePerturbPotential 𝒜 h𝒜 ε u : EReal)) γ q

/-- Exact effective domain of $\Omega_{\varepsilon, \Delta}$:
$\Omega_{\varepsilon, \Delta}(q) \ne +\infty \iff q \in \Delta^{\mathcal{A}}$. -/
@[simp, grind =]
theorem sparsePerturbSimplexReg_ne_top_iff {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    {q : EuclideanSpace ℝ 𝒜} :
    sparsePerturbSimplexReg 𝒜 h𝒜 ε q ≠ ⊤ ↔ q ∈ Convex.probSimplex 𝒜 :=
  ⟨fun h ↦ by
      by_contra hnq
      exact h (sparsePerturbSimplexReg_eq_top_of_notMem_probSimplex h𝒜 ε hnq),
    fun hq ↦ ne_top_of_le_ne_top (EReal.coe_ne_top (0 : ℝ))
      (by simpa using sparsePerturbSimplexReg_le_zero_of_mem_probSimplex h𝒜 ε hq)⟩

/-- Fenchel conjugate of the moment-polytope sparse perturbation regularizer:
$\Omega_{\varepsilon, \mathcal{C}}^*(\theta) =
\mathbb{E}_Z[\max_{a \in \mathcal{A}} \langle \theta + \varepsilon Z, a \rangle]$. -/
theorem fenchelConjugate_sparsePerturbMomentReg (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (θ : E) :
    fenchelConjugate (innerₗ E) (sparsePerturbMomentReg 𝒜 h𝒜 ε) θ =
      ((∫ z, 𝒜.sup' h𝒜 (fun a ↦ ⟪θ + ε • z, a⟫_ℝ) ∂(stdGaussian E) : ℝ) : EReal) := by
  rw [sparsePerturbMomentReg_def, fenchelConjugate_momentPolytopeReg_of_eq_top 𝒜
    (fun _ hq ↦ sparsePerturbSimplexReg_eq_top_of_notMem_probSimplex h𝒜 ε hq),
    fenchelConjugate_sparsePerturbSimplexReg, sparsePerturbPotential_scoreLiftOp]

/-- Exact effective domain of $\Omega_{\varepsilon, \mathcal{C}}$:
$\Omega_{\varepsilon, \mathcal{C}}(\mu) \ne +\infty \iff \mu \in \mathcal{C}$. -/
@[simp, grind =]
theorem sparsePerturbMomentReg_ne_top_iff {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty) (ε : ℝ) {μ : E} :
    sparsePerturbMomentReg 𝒜 h𝒜 ε μ ≠ ⊤ ↔ μ ∈ momentPolytope 𝒜 := by
  rw [sparsePerturbMomentReg_def, momentPolytopeReg_def, momentPolytope_eq_image_probSimplex]
  refine ⟨fun hntop ↦ by
      by_contra hnot
      exact hntop (eq_top_iff.mpr (le_iInf₂ fun q hq ↦ False.elim (hnot ⟨q, hq.1, hq.2⟩))), ?_⟩
  rintro ⟨q, hq, rfl⟩
  exact ne_top_of_le_ne_top (EReal.coe_ne_top (0 : ℝ))
    ((iInf₂_le q ⟨hq, rfl⟩).trans
      (by simpa using sparsePerturbSimplexReg_le_zero_of_mem_probSimplex h𝒜 ε hq))

private lemma exists_mem_probSimplex_eq_sparsePerturbMomentReg {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty)
    (ε : ℝ) {μ : E} (hμ : μ ∈ momentPolytope 𝒜) :
    ∃ q ∈ Convex.probSimplex 𝒜, actionMatrixOp 𝒜 q = μ ∧
      sparsePerturbSimplexReg 𝒜 h𝒜 ε q = sparsePerturbMomentReg 𝒜 h𝒜 ε μ := by
  set K : Set (EuclideanSpace ℝ 𝒜) := {q ∈ Convex.probSimplex 𝒜 | actionMatrixOp 𝒜 q = μ}
  have hKne : K.Nonempty := by
    rw [momentPolytope_eq_image_probSimplex] at hμ
    rcases hμ with ⟨q, hq, hAq⟩; exact ⟨q, hq, hAq⟩
  have hKcomp : IsCompact K := (Convex.isCompact_probSimplex 𝒜).inter_right
    (isClosed_eq (actionMatrixOp 𝒜).continuous continuous_const)
  have hlsc := (inGamma0_sparsePerturbSimplexReg 𝒜 h𝒜 ε).lowerSemicontinuous
  obtain ⟨q₀, hq₀K, hmin⟩ := (hlsc.lowerSemicontinuousOn K).exists_isMinOn hKne hKcomp
  refine ⟨q₀, hq₀K.1, hq₀K.2, le_antisymm ?_ ?_⟩
  · rw [sparsePerturbMomentReg_def, momentPolytopeReg_def]; exact le_iInf₂ fun q hq ↦ hmin hq
  · rw [sparsePerturbMomentReg_def, momentPolytopeReg_def]; exact iInf₂_le q₀ hq₀K

/-- The induced moment-polytope regularizer $\Omega_{\varepsilon, \mathcal{C}}$ belongs to
$\Gamma_0(E)$. -/
theorem inGamma0_sparsePerturbMomentReg (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) :
    VariationalAnalysis.InGamma0 (sparsePerturbMomentReg 𝒜 h𝒜 ε) := by
  set Ω := sparsePerturbSimplexReg 𝒜 h𝒜 ε
  have hΩ : VariationalAnalysis.InGamma0 Ω := inGamma0_sparsePerturbSimplexReg 𝒜 h𝒜 ε
  have hbot_lb : ∀ q : EuclideanSpace ℝ 𝒜,
      ((-sparsePerturbPotential 𝒜 h𝒜 ε 0 : ℝ) : EReal) ≤ Ω q := fun q ↦ by
    rw [show Ω q = sparsePerturbSimplexReg 𝒜 h𝒜 ε q from rfl, sparsePerturbSimplexReg_def]
    simpa [innerₗ_apply_apply] using TauCeti.sub_le_fenchelConjugate
      (innerₗ (EuclideanSpace ℝ 𝒜)) (fun u ↦ (sparsePerturbPotential 𝒜 h𝒜 ε u : EReal)) 0 q
  have hne_bot : ∀ μ : E, sparsePerturbMomentReg 𝒜 h𝒜 ε μ ≠ ⊥ := fun μ ↦ by
    refine ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe (-sparsePerturbPotential 𝒜 h𝒜 ε 0)) ?_)
    rw [sparsePerturbMomentReg_def, momentPolytopeReg_def]
    exact le_iInf₂ fun q _ ↦ hbot_lb q
  obtain ⟨a₀, ha₀⟩ := id h𝒜
  have ha₀_mem : a₀ ∈ momentPolytope 𝒜 := by
    rw [momentPolytope_def]; exact subset_convexHull ℝ (𝒜 : Set E) ha₀
  refine ⟨⟨hne_bot, a₀, (sparsePerturbMomentReg_ne_top_iff h𝒜 ε).mpr ha₀_mem⟩, ?_, ?_⟩
  · rw [lowerSemicontinuous_iff_isClosed_preimage]; intro t
    induction t with
    | top => convert isClosed_univ using 1; ext μ; simp
    | bot =>
      convert isClosed_empty using 1; ext μ
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact bot_lt_iff_ne_bot.mpr (hne_bot μ)
    | coe r =>
      have heq : (sparsePerturbMomentReg 𝒜 h𝒜 ε ⁻¹' Iic (r : EReal)) =
          actionMatrixOp 𝒜 '' (Convex.probSimplex 𝒜 ∩ (Ω ⁻¹' Iic (r : EReal))) := by
        ext μ; simp only [mem_preimage, mem_Iic, mem_image, mem_inter_iff]
        refine ⟨fun hle ↦ ?_, fun ⟨q, ⟨hq, hqr⟩, hAq⟩ ↦ ?_⟩
        · obtain ⟨q, hq, hAq, hq_eq⟩ := exists_mem_probSimplex_eq_sparsePerturbMomentReg h𝒜 ε
            ((sparsePerturbMomentReg_ne_top_iff h𝒜 ε).mp
              (ne_top_of_le_ne_top (EReal.coe_ne_top r) hle))
          exact ⟨q, ⟨hq, hq_eq.trans_le hle⟩, hAq⟩
        · rw [← hAq, sparsePerturbMomentReg_def, momentPolytopeReg_def]
          exact (iInf₂_le q ⟨hq, rfl⟩).trans hqr
      rw [heq]
      exact (((Convex.isCompact_probSimplex 𝒜).inter_right
        ((lowerSemicontinuous_iff_isClosed_preimage.mp hΩ.lowerSemicontinuous)
          (r : EReal))).image (actionMatrixOp 𝒜).continuous).isClosed
  · rintro ⟨μ₁, r₁⟩ h₁ ⟨μ₂, r₂⟩ h₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
    obtain ⟨q₁, hq₁, hAq₁, hq₁_eq⟩ := exists_mem_probSimplex_eq_sparsePerturbMomentReg h𝒜 ε
      ((sparsePerturbMomentReg_ne_top_iff h𝒜 ε).mp (ne_top_of_le_ne_top (EReal.coe_ne_top r₁) h₁))
    obtain ⟨q₂, hq₂, hAq₂, hq₂_eq⟩ := exists_mem_probSimplex_eq_sparsePerturbMomentReg h𝒜 ε
      ((sparsePerturbMomentReg_ne_top_iff h𝒜 ε).mp (ne_top_of_le_ne_top (EReal.coe_ne_top r₂) h₂))
    have hconv := hΩ.convex_epigraph (x := (q₁, r₁)) (y := (q₂, r₂))
      (hq₁_eq.trans_le h₁) (hq₂_eq.trans_le h₂) ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv
    rw [sparsePerturbMomentReg_def, momentPolytopeReg_def]
    refine (iInf₂_le (a • q₁ + b • q₂) ⟨Convex.convex_probSimplex 𝒜 hq₁ hq₂ ha hb hab, ?_⟩).trans
      hconv
    rw [map_add, map_smul, map_smul, hAq₁, hAq₂]

/-- Perturbed Fenchel–Young loss decomposition separating the Gaussian-smoothed expected maximum
objective from the $\theta$-independent constant $\Omega_{\varepsilon, \mathcal{C}}(\widehat{a})$.
-/
theorem fenchelYoungLoss_sparsePerturbMomentReg_eq (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (θ aHat : E) :
    fenchelYoungLoss (sparsePerturbMomentReg 𝒜 h𝒜 ε) θ aHat =
      sparsePerturbMomentReg 𝒜 h𝒜 ε aHat +
        (((∫ z, 𝒜.sup' h𝒜 (fun a ↦ ⟪θ + ε • z, a⟫_ℝ) ∂(stdGaussian E)) - ⟪θ, aHat⟫_ℝ : ℝ) :
          EReal) := by
  set r : ℝ := ∫ z, 𝒜.sup' h𝒜 (fun a ↦ ⟪θ + ε • z, a⟫_ℝ) ∂(stdGaussian E)
  rw [fenchelYoungLoss_def, VariationalAnalysis.fenchelYoungGap_def,
    fenchelConjugate_sparsePerturbMomentReg, innerₗ_apply_apply, real_inner_comm θ aHat]
  change sparsePerturbMomentReg 𝒜 h𝒜 ε aHat + (r : EReal) - (⟪θ, aHat⟫_ℝ : EReal) =
    sparsePerturbMomentReg 𝒜 h𝒜 ε aHat + ((r - ⟪θ, aHat⟫_ℝ : ℝ) : EReal)
  have hxbot := (inGamma0_sparsePerturbMomentReg 𝒜 h𝒜 ε).ne_bot aHat
  generalize hx : sparsePerturbMomentReg 𝒜 h𝒜 ε aHat = x at hxbot ⊢
  induction x with
  | bot => exact absurd rfl hxbot
  | top => rw [EReal.top_add_coe, EReal.top_sub_coe, EReal.top_add_coe]
  | coe s => simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring

/-- At any strictly positive convex combination $\mu = \sum_{a \in \mathcal{A}} w_a a$ ($w_a > 0$,
$\sum_a w_a = 1$), the subdifferential $\partial \Omega_{\varepsilon, \mathcal{C}}(\mu)$ is
nonempty. -/
theorem subdifferential_sparsePerturbMomentReg_nonempty_of_pos_weights {𝒜 : Finset E}
    (h𝒜 : 𝒜.Nonempty) (ε : ℝ) {w : 𝒜 → ℝ} (hw_pos : ∀ a : 𝒜, 0 < w a)
    (hw_sum : ∑ a : 𝒜, w a = 1) {μ : E} (hμ : μ = ∑ a : 𝒜, w a • (a : E)) :
    (subdifferential (innerₗ E) (sparsePerturbMomentReg 𝒜 h𝒜 ε) μ).Nonempty := by
  set hne := Finset.univ_nonempty_iff.mpr h𝒜.to_subtype
  set g : E → ℝ := fun θ ↦ sparsePerturbPotential 𝒜 h𝒜 ε (scoreLiftOp 𝒜 θ) - ⟪θ, μ⟫_ℝ
  set V : Submodule ℝ E := Submodule.span ℝ (Set.range fun a : 𝒜 ↦ (a : E) - μ)
  have hg_orth : ∀ (θ : E) {u : E}, u ∈ Vᗮ → g (θ + u) = g θ := fun θ {u} hu ↦ by
    have hu_eq : ∀ a : 𝒜, ⟪u, (a : E)⟫_ℝ = ⟪u, μ⟫_ℝ := fun a ↦ by
      have h0 : ⟪u, (a : E) - μ⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal' V u).mp hu _ (Submodule.subset_span ⟨a, rfl⟩)
      rwa [inner_sub_right, sub_eq_zero] at h0
    have hlift : scoreLiftOp 𝒜 (θ + u) =
        scoreLiftOp 𝒜 θ + WithLp.toLp 2 (fun _ : 𝒜 ↦ ⟪u, μ⟫_ℝ) := by
      ext a
      change scoreLiftOp 𝒜 (θ + u) a = scoreLiftOp 𝒜 θ a + ⟪u, μ⟫_ℝ
      rw [scoreLiftOp_apply, scoreLiftOp_apply, inner_add_left, hu_eq a]
    simp only [g, hlift, sparsePerturbPotential_add_const, inner_add_left]; ring
  have hg_cont : Continuous g :=
    ((continuous_sparsePerturbPotential 𝒜 h𝒜 ε).comp (scoreLiftOp 𝒜).continuous).sub
      (continuous_id.inner continuous_const)
  set h : V → ℝ := fun v ↦ (Finset.univ : Finset 𝒜).sup' hne (fun a : 𝒜 ↦ ⟪(v : E), (a : E) - μ⟫_ℝ)
  have hh_le : ∀ v : V, h v ≤ g (v : E) := fun v ↦ Finset.sup'_le _ _ fun a _ ↦ by
    classical
    have hle := inner_le_sparsePerturbPotential h𝒜 ε (scoreLiftOp 𝒜 (v : E))
      (single_mem_probSimplex a)
    have hsingle : ⟪scoreLiftOp 𝒜 (v : E), EuclideanSpace.single a (1 : ℝ)⟫_ℝ =
        ⟪(v : E), (a : E)⟫_ℝ := by simp [PiLp.inner_apply, EuclideanSpace.single]
    simp only [g, inner_sub_right]; linarith
  have hv_min : ∃ vStar : V, ∀ v : V, g (vStar : E) ≤ g (v : E) := by
    by_cases hsub : Subsingleton V
    · exact ⟨0, fun v ↦ by rw [Subsingleton.elim v 0]⟩
    · have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
      have hh_cont : Continuous h := Continuous.finset_sup'_apply _ fun a _ ↦
        (V.subtypeL.continuous.inner continuous_const)
      obtain ⟨u₀, hu₀S, hu₀_min⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn
        (NormedSpace.sphere_nonempty.mpr zero_le_one) hh_cont.continuousOn
      have hh_pos_sphere : ∀ u ∈ Metric.sphere (0 : V) 1, 0 < h u := fun u hu ↦ by
        have hu_norm : ‖(u : E)‖ = 1 := by simpa [Metric.mem_sphere] using hu
        have hsum_zero : ∑ a : 𝒜, w a * ⟪(u : E), (a : E) - μ⟫_ℝ = 0 := by
          have hvec : ∑ a : 𝒜, w a • ((a : E) - μ) = 0 := by
            simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul, hμ,
              sub_self]
          calc ∑ a : 𝒜, w a * ⟪(u : E), (a : E) - μ⟫_ℝ
              = ⟪(u : E), ∑ a : 𝒜, w a • ((a : E) - μ)⟫_ℝ := by
                rw [inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (real_inner_smul_right ..).symm
            _ = 0 := by rw [hvec, inner_zero_right]
        by_contra! hle0
        have hall_le : ∀ a : 𝒜, ⟪(u : E), (a : E) - μ⟫_ℝ ≤ 0 := fun a ↦
          (Finset.le_sup' (fun b : 𝒜 ↦ ⟪(u : E), (b : E) - μ⟫_ℝ) (Finset.mem_univ a)).trans hle0
        have h0 : ∑ a : 𝒜, w a * (-⟪(u : E), (a : E) - μ⟫_ℝ) = 0 := by
          simpa [mul_neg, Finset.sum_neg_distrib] using hsum_zero
        have h_each := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          mul_nonneg (hw_pos a).le (neg_nonneg.mpr (hall_le a))).mp h0
        have hu_orth : (u : E) ∈ Vᗮ := by
          have hle_orth : V ≤ (Submodule.span ℝ {(u : E)})ᗮ := by
            rw [Submodule.span_le]
            rintro x ⟨a, rfl⟩
            rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
              real_inner_comm]
            exact neg_eq_zero.mp
              ((mul_eq_zero.mp (h_each a (Finset.mem_univ a))).resolve_left (hw_pos a).ne')
          rw [Submodule.mem_orthogonal']
          intro v hv
          have hvu : v ∈ (Submodule.span ℝ {(u : E)})ᗮ := hle_orth hv
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm] at hvu
          exact hvu
        have hu_zero : (u : E) = 0 := inner_self_eq_zero.mp
          ((Submodule.mem_orthogonal' V _).mp hu_orth (u : E) u.2)
        simp [hu_zero] at hu_norm
      set δ : ℝ := h u₀
      have hδ : 0 < δ := hh_pos_sphere u₀ hu₀S
      have hcoerc : ∀ v : V, δ * ‖v‖ ≤ g (v : E) := fun v ↦ by
        by_cases hv0 : v = 0
        · subst hv0; simpa [h] using hh_le 0
        · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          set u : V := ‖v‖⁻¹ • v
          have huS : u ∈ Metric.sphere (0 : V) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
          have hv_eq : (v : E) = ‖v‖ • (u : E) := by
            change (v : E) = ‖v‖ • (‖v‖⁻¹ • (v : E))
            rw [smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
          have hhom : h v = ‖v‖ * h u := by
            simp only [h, hv_eq, real_inner_smul_left]
            refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun b : 𝒜 ↦ ⟪(u : E), (b : E) - μ⟫_ℝ) (Finset.mem_univ a)) hnv.le) ?_
            obtain ⟨a₀, _, ha₀⟩ := (Finset.univ : Finset 𝒜).exists_mem_eq_sup' hne
              (fun b : 𝒜 ↦ ⟪(u : E), (b : E) - μ⟫_ℝ)
            rw [ha₀]
            exact Finset.le_sup' (fun b : 𝒜 ↦ ‖v‖ * ⟪(u : E), (b : E) - μ⟫_ℝ) (Finset.mem_univ a₀)
          exact (mul_le_mul_of_nonneg_right (hu₀_min huS) hnv.le).trans
            (by rw [mul_comm, ← hhom]; exact hh_le v)
      have hg0 : 0 ≤ g 0 := by simpa [h] using hh_le 0
      set R : ℝ := (g 0 + 1) / δ
      have hR : 0 ≤ R := div_nonneg (by linarith) hδ.le
      obtain ⟨vStar, _, hvStar_min⟩ := (isCompact_closedBall (0 : V) R).exists_isMinOn
        ⟨0, Metric.mem_closedBall_self hR⟩ (hg_cont.comp V.subtypeL.continuous).continuousOn
      refine ⟨vStar, fun v ↦ ?_⟩
      by_cases hvB : v ∈ Metric.closedBall (0 : V) R
      · exact hvStar_min hvB
      · have hgt : R < ‖v‖ := by simpa [Metric.mem_closedBall] using hvB
        have hR_mul : g 0 + 1 < δ * ‖v‖ := by
          simpa [R, mul_div_cancel₀ _ hδ.ne'] using mul_lt_mul_of_pos_left hgt hδ
        have hv0_le : g (vStar : E) ≤ g 0 := hvStar_min (Metric.mem_closedBall_self hR)
        linarith [hcoerc v]
  obtain ⟨vStar, hvStar⟩ := hv_min
  refine ⟨(vStar : E),
    (inGamma0_sparsePerturbMomentReg 𝒜 h𝒜 ε).mem_subdifferential_fenchelConjugate_iff.mp ?_⟩
  have hconj_eq : fenchelConjugate (innerₗ E) (sparsePerturbMomentReg 𝒜 h𝒜 ε) =
      fun θ ↦ (sparsePerturbPotential 𝒜 h𝒜 ε (scoreLiftOp 𝒜 θ) : EReal) := by
    ext θ; rw [fenchelConjugate_sparsePerturbMomentReg, sparsePerturbPotential_scoreLiftOp]
  rw [hconj_eq, TauCeti.mem_subdifferential_coe_iff_isMinOn_sub, isMinOn_univ_iff]
  intro θ
  change g (vStar : E) ≤ g θ
  rw [show θ = V.starProjection θ + (θ - V.starProjection θ) from (add_sub_cancel _ _).symm,
    hg_orth (V.starProjection θ) (V.sub_starProjection_mem_orthogonal θ)]
  exact hvStar ⟨V.starProjection θ, V.starProjection_apply_mem θ⟩

end SparsePerturbationDuality

/-! ### 4. Almost-Sure Uniqueness, Berthet Gradient Formula, and Gaussian Sampling Law -/

section GradientAndSamplingLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For $\varepsilon \ne 0$, $a \mapsto \gamma_a + \varepsilon \langle Z, a \rangle$ is almost
surely injective on $\mathcal{A}$ under `stdGaussian E`. -/
theorem ae_stdGaussian_injective_perturbedScore (𝒜 : Finset E) {ε : ℝ} (hε : ε ≠ 0)
    (γ : EuclideanSpace ℝ 𝒜) :
    ∀ᵐ z ∂(stdGaussian E), Function.Injective (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ) := by
  have hall : ∀ a₁ : 𝒜, ∀ a₂ : 𝒜,
      ∀ᵐ z ∂(stdGaussian E), a₁ ≠ a₂ →
        γ a₁ + ε * ⟪z, (a₁ : E)⟫_ℝ ≠ γ a₂ + ε * ⟪z, (a₂ : E)⟫_ℝ := fun a₁ a₂ ↦ by
    by_cases hne : a₁ = a₂
    · exact ae_of_all _ fun _ h ↦ absurd hne h
    · rw [eventually_iff, MeasureTheory.mem_ae_iff]
      set v : E := ε • ((a₁ : E) - (a₂ : E))
      have hv_ne : v ≠ 0 := smul_ne_zero hε (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne))
      let L : StrongDual ℝ E := innerSL ℝ v
      have hLv : L v = ‖v‖ ^ 2 := by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
      have hL_ne : L ≠ 0 := fun h0 ↦ hv_ne
        (norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa [h0] using hLv.symm)))
      have hvar_ne : (Var[L; stdGaussian E]).toNNReal ≠ 0 := by
        rw [variance_dual_stdGaussian]
        exact (Real.toNNReal_pos.mpr (pow_pos (norm_pos_iff.mpr hL_ne) 2)).ne'
      have hsub : {z : E | a₁ ≠ a₂ →
          γ a₁ + ε * ⟪z, (a₁ : E)⟫_ℝ ≠ γ a₂ + ε * ⟪z, (a₂ : E)⟫_ℝ}ᶜ ⊆
            L ⁻¹' {γ a₂ - γ a₁} := fun z hz ↦ by
        simp only [mem_compl_iff, mem_ofPred_eq, not_imp, Classical.not_not] at hz
        simp only [mem_preimage, mem_singleton_iff, L, v, innerSL_apply_apply,
          real_inner_smul_left, inner_sub_left]
        rw [real_inner_comm z (a₁ : E), real_inner_comm z (a₂ : E)]
        linarith [hz.2]
      refine measure_mono_null hsub ?_
      rw [← Measure.map_apply L.continuous.measurable (measurableSet_singleton _),
        IsGaussian.map_eq_gaussianReal L]
      have := nullSingletonClass_gaussianReal (μ := (stdGaussian E)[L]) hvar_ne
      exact measure_singleton (γ a₂ - γ a₁)
  filter_upwards [ae_all_iff.mpr fun a₁ ↦ ae_all_iff.mpr (hall a₁)] with z hz a₁ a₂ heq
  by_contra hne
  exact hz a₁ a₂ hne heq

omit [FiniteDimensional ℝ E] in
private lemma measurableSet_argmaxRegion (𝒜 : Finset E) (ε : ℝ) (γ : EuclideanSpace ℝ 𝒜)
    (a : 𝒜) :
    MeasurableSet {z : E | ∀ b : 𝒜, γ b + ε * ⟪z, (b : E)⟫_ℝ ≤ γ a + ε * ⟪z, (a : E)⟫_ℝ} := by
  rw [show {z : E | ∀ b : 𝒜, γ b + ε * ⟪z, (b : E)⟫_ℝ ≤ γ a + ε * ⟪z, (a : E)⟫_ℝ} =
      ⋂ b : 𝒜, {z : E | γ b + ε * ⟪z, (b : E)⟫_ℝ ≤ γ a + ε * ⟪z, (a : E)⟫_ℝ} by ext; simp]
  exact (isClosed_iInter fun b ↦ isClosed_le
    (continuous_const.add (continuous_const.mul (continuous_id.inner continuous_const)))
    (continuous_const.add (continuous_const.mul
      (continuous_id.inner continuous_const)))).measurableSet

private noncomputable def argmaxIndicator (𝒜 : Finset E) (ε : ℝ) (γ : EuclideanSpace ℝ 𝒜)
    (a : 𝒜) : E → ℝ :=
  by
    classical
    exact {w : E | ∀ b : 𝒜, γ b + ε * ⟪w, (b : E)⟫_ℝ ≤ γ a + ε * ⟪w, (a : E)⟫_ℝ}.indicator
      (fun _ : E ↦ (1 : ℝ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma argmaxIndicator_of_mem {𝒜 : Finset E} {ε : ℝ} {γ : EuclideanSpace ℝ 𝒜} {a : 𝒜}
    {z : E} (hz : ∀ b : 𝒜, γ b + ε * ⟪z, (b : E)⟫_ℝ ≤ γ a + ε * ⟪z, (a : E)⟫_ℝ) :
    argmaxIndicator 𝒜 ε γ a z = 1 := by
  classical
  exact Set.indicator_of_mem hz (fun _ : E ↦ (1 : ℝ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma argmaxIndicator_of_notMem {𝒜 : Finset E} {ε : ℝ} {γ : EuclideanSpace ℝ 𝒜} {a : 𝒜}
    {z : E} (hz : ¬(∀ b : 𝒜, γ b + ε * ⟪z, (b : E)⟫_ℝ ≤ γ a + ε * ⟪z, (a : E)⟫_ℝ)) :
    argmaxIndicator 𝒜 ε γ a z = 0 := by
  classical
  exact Set.indicator_of_notMem hz (fun _ : E ↦ (1 : ℝ))

omit [FiniteDimensional ℝ E] in
private lemma measurable_argmaxIndicator (𝒜 : Finset E) (ε : ℝ) (γ : EuclideanSpace ℝ 𝒜)
    (a : 𝒜) :
    Measurable (argmaxIndicator 𝒜 ε γ a) := by
  classical
  exact measurable_const.indicator (measurableSet_argmaxRegion 𝒜 ε γ a)

private lemma integral_argmaxIndicator (𝒜 : Finset E) (ε : ℝ) (γ : EuclideanSpace ℝ 𝒜) (a : 𝒜) :
    ∫ z, argmaxIndicator 𝒜 ε γ a z ∂(stdGaussian E) =
      (stdGaussian E).real
        {z : E | ∀ b : 𝒜, γ b + ε * ⟪z, (b : E)⟫_ℝ ≤ γ a + ε * ⟪z, (a : E)⟫_ℝ} := by
  classical
  exact integral_indicator_one (measurableSet_argmaxRegion 𝒜 ε γ a)

private noncomputable def measurableArgmaxIndicatorVec (𝒜 : Finset E) (ε : ℝ)
    (γ : EuclideanSpace ℝ 𝒜) (z : E) : EuclideanSpace ℝ 𝒜 :=
  WithLp.toLp 2 fun a : 𝒜 ↦ argmaxIndicator 𝒜 ε γ a z

omit [FiniteDimensional ℝ E] in
private lemma measurable_measurableArgmaxIndicatorVec (𝒜 : Finset E) (ε : ℝ)
    (γ : EuclideanSpace ℝ 𝒜) :
    Measurable (measurableArgmaxIndicatorVec 𝒜 ε γ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : 𝒜 ↦ ℝ)).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun a ↦ measurable_argmaxIndicator 𝒜 ε γ a)

private lemma integrable_measurableArgmaxIndicatorVec (𝒜 : Finset E) (ε : ℝ)
    (γ : EuclideanSpace ℝ 𝒜) :
    Integrable (measurableArgmaxIndicatorVec 𝒜 ε γ) (stdGaussian E) := by
  refine Integrable.of_bound (measurable_measurableArgmaxIndicatorVec 𝒜 ε γ).aestronglyMeasurable
    (Real.sqrt (𝒜.card : ℝ)) (ae_of_all _ fun z ↦ ?_)
  rw [← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hcoord : ∀ a : 𝒜, ‖(measurableArgmaxIndicatorVec 𝒜 ε γ z) a‖ ^ 2 ≤ (1 : ℝ) := fun a ↦ by
    change ‖argmaxIndicator 𝒜 ε γ a z‖ ^ 2 ≤ 1
    by_cases hz : ∀ b : 𝒜, γ b + ε * ⟪z, (b : E)⟫_ℝ ≤ γ a + ε * ⟪z, (a : E)⟫_ℝ
    · rw [argmaxIndicator_of_mem hz]; norm_num
    · rw [argmaxIndicator_of_notMem hz]; norm_num
  exact (Finset.sum_le_sum fun a _ ↦ hcoord a).trans (by simp)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma perturbedSimplexArgmax_eq_indicatorVec_of_injective {𝒜 : Finset E}
    (h𝒜 : 𝒜.Nonempty) (ε : ℝ) (γ : EuclideanSpace ℝ 𝒜) {z : E}
    (hinj : Function.Injective (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ)) :
    perturbedSimplexArgmax 𝒜 h𝒜 ε γ z = measurableArgmaxIndicatorVec 𝒜 ε γ z := by
  classical
  set hne := Finset.univ_nonempty_iff.mpr h𝒜.to_subtype
  set aStar := ((Finset.univ : Finset 𝒜).exists_mem_eq_sup' hne
    (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ)).choose
  have haStar : (Finset.univ : Finset 𝒜).sup' hne (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ) =
      γ aStar + ε * ⟪z, (aStar : E)⟫_ℝ :=
    ((Finset.univ : Finset 𝒜).exists_mem_eq_sup' hne
      (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ)).choose_spec.2
  rw [perturbedSimplexArgmax_def]
  change EuclideanSpace.single aStar (1 : ℝ) = _
  ext a
  change (EuclideanSpace.single aStar (1 : ℝ) : EuclideanSpace ℝ 𝒜) a =
    argmaxIndicator 𝒜 ε γ a z
  rcases eq_or_ne a aStar with rfl | ha
  · have hz : ∀ b : 𝒜, γ b + ε * ⟪z, (b : E)⟫_ℝ ≤ γ aStar + ε * ⟪z, (aStar : E)⟫_ℝ := fun b ↦ by
      rw [← haStar]; exact Finset.le_sup' (fun c : 𝒜 ↦ γ c + ε * ⟪z, (c : E)⟫_ℝ) (Finset.mem_univ b)
    rw [argmaxIndicator_of_mem hz]; simp [EuclideanSpace.single]
  · have hz : ¬(∀ b : 𝒜, γ b + ε * ⟪z, (b : E)⟫_ℝ ≤ γ a + ε * ⟪z, (a : E)⟫_ℝ) := fun hmax ↦ by
      have hle1 : γ a + ε * ⟪z, (a : E)⟫_ℝ ≤ γ aStar + ε * ⟪z, (aStar : E)⟫_ℝ := by
        rw [← haStar]
        exact Finset.le_sup' (fun c : 𝒜 ↦ γ c + ε * ⟪z, (c : E)⟫_ℝ) (Finset.mem_univ a)
      exact ha (hinj (le_antisymm hle1 (hmax aStar)))
    rw [argmaxIndicator_of_notMem hz]; simp [EuclideanSpace.single, ha]

private lemma integral_measurableArgmaxIndicatorVec (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (γ : EuclideanSpace ℝ 𝒜) :
    ∫ z, measurableArgmaxIndicatorVec 𝒜 ε γ z ∂(stdGaussian E) =
      perturbedArgmaxDist 𝒜 h𝒜 ε γ := by
  have hint := integrable_measurableArgmaxIndicatorVec 𝒜 ε γ
  ext a
  have hproj := (EuclideanSpace.proj a).integral_comp_comm hint
  change ∫ z, argmaxIndicator 𝒜 ε γ a z ∂(stdGaussian E) =
    (∫ z, measurableArgmaxIndicatorVec 𝒜 ε γ z ∂(stdGaussian E)) a at hproj
  rw [← hproj, perturbedArgmaxDist_apply]
  exact integral_argmaxIndicator 𝒜 ε γ a

/-- For $\varepsilon \ne 0$, the expectation of `perturbedSimplexArgmax` under `stdGaussian E`
equals `perturbedArgmaxDist`: $\nabla F_{\varepsilon, \Delta}(\gamma) =
\mathbb{E}_Z[\arg\max_{q \in \Delta^{\mathcal{A}}}
\langle \gamma + \varepsilon A^\top Z, q \rangle]$. -/
theorem perturbedArgmaxDist_eq_integral (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) {ε : ℝ} (hε : ε ≠ 0)
    (γ : EuclideanSpace ℝ 𝒜) :
    perturbedArgmaxDist 𝒜 h𝒜 ε γ =
      ∫ z, perturbedSimplexArgmax 𝒜 h𝒜 ε γ z ∂(stdGaussian E) := by
  rw [← integral_measurableArgmaxIndicatorVec 𝒜 h𝒜 ε γ]
  refine integral_congr_ae ?_
  filter_upwards [ae_stdGaussian_injective_perturbedScore 𝒜 hε γ] with z hz
  exact (perturbedSimplexArgmax_eq_indicatorVec_of_injective h𝒜 ε γ hz).symm

/-- For $\varepsilon \ne 0$, `perturbedArgmaxDist` lies in $\Delta^{\mathcal{A}}$. -/
theorem perturbedArgmaxDist_mem_probSimplex (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) {ε : ℝ}
    (hε : ε ≠ 0) (γ : EuclideanSpace ℝ 𝒜) :
    perturbedArgmaxDist 𝒜 h𝒜 ε γ ∈ Convex.probSimplex 𝒜 := by
  rw [Convex.mem_probSimplex_iff]
  refine ⟨fun a ↦ by rw [perturbedArgmaxDist_apply]; exact ENNReal.toReal_nonneg, ?_⟩
  have hint := integrable_measurableArgmaxIndicatorVec 𝒜 ε γ
  have hsum_int : ∑ a : 𝒜, perturbedArgmaxDist 𝒜 h𝒜 ε γ a =
      ∫ z, ∑ a : 𝒜, (measurableArgmaxIndicatorVec 𝒜 ε γ z) a ∂(stdGaussian E) := by
    have hint_coord : ∀ a : 𝒜,
        Integrable (fun z ↦ (measurableArgmaxIndicatorVec 𝒜 ε γ z) a) (stdGaussian E) :=
      fun a ↦ (EuclideanSpace.proj a : EuclideanSpace ℝ 𝒜 →L[ℝ] ℝ).integrable_comp hint
    rw [← integral_measurableArgmaxIndicatorVec 𝒜 h𝒜 ε γ,
      integral_finsetSum Finset.univ fun a _ ↦ hint_coord a]
    exact Finset.sum_congr rfl fun a _ ↦
      by simpa using ((EuclideanSpace.proj a).integral_comp_comm hint).symm
  have hone : ∀ᵐ z ∂(stdGaussian E),
      ∑ a : 𝒜, (measurableArgmaxIndicatorVec 𝒜 ε γ z) a = 1 := by
    filter_upwards [ae_stdGaussian_injective_perturbedScore 𝒜 hε γ] with z hz
    rw [← perturbedSimplexArgmax_eq_indicatorVec_of_injective h𝒜 ε γ hz]
    exact (Convex.mem_probSimplex_iff.mp (isMaxOn_perturbedSimplexArgmax 𝒜 h𝒜 ε γ z).1).2
  rw [hsum_int, integral_congr_ae hone, integral_const]; simp

/-- **Berthet–Bouvier gradient formula**: for $\varepsilon \ne 0$, `sparsePerturbPotential` has
Fréchet gradient `perturbedArgmaxDist 𝒜 h𝒜 ε γ` at every $\gamma \in \mathbb{R}^{\mathcal{A}}$. -/
theorem hasGradientAt_sparsePerturbPotential (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) {ε : ℝ}
    (hε : ε ≠ 0) (γ : EuclideanSpace ℝ 𝒜) :
    HasGradientAt (sparsePerturbPotential 𝒜 h𝒜 ε) (perturbedArgmaxDist 𝒜 h𝒜 ε γ) γ := by
  classical
  set hne := Finset.univ_nonempty_iff.mpr h𝒜.to_subtype
  set m : EuclideanSpace ℝ 𝒜 → E → ℝ := fun u z ↦
    (Finset.univ : Finset 𝒜).sup' hne (fun a : 𝒜 ↦ u a + ε * ⟪z, (a : E)⟫_ℝ)
  set gVec : E → EuclideanSpace ℝ 𝒜 := measurableArgmaxIndicatorVec 𝒜 ε γ
  set Φ : EuclideanSpace ℝ 𝒜 → E → ℝ := fun h z ↦ ‖h‖⁻¹ * (m (γ + h) z - m γ z - ⟪gVec z, h⟫_ℝ)
  have hint_g := integrable_measurableArgmaxIndicatorVec 𝒜 ε γ
  have hint_eq : ∀ h : EuclideanSpace ℝ 𝒜, ∫ z, Φ h z ∂(stdGaussian E) =
      ‖h‖⁻¹ * (sparsePerturbPotential 𝒜 h𝒜 ε (γ + h) - sparsePerturbPotential 𝒜 h𝒜 ε γ -
        ⟪perturbedArgmaxDist 𝒜 h𝒜 ε γ, h⟫_ℝ) := fun h ↦ by
    simp only [Φ, integral_const_mul]; congr 1
    have h1 : Integrable (m (γ + h)) (stdGaussian E) :=
      integrable_perturbedMax_stdGaussian 𝒜 h𝒜 ε (γ + h)
    have h2 : Integrable (m γ) (stdGaussian E) := integrable_perturbedMax_stdGaussian 𝒜 h𝒜 ε γ
    have h3 : Integrable (fun z ↦ ⟪gVec z, h⟫_ℝ) (stdGaussian E) := by
      simpa [innerSL_apply_apply, real_inner_comm] using (innerSL ℝ h).integrable_comp hint_g
    have hinner : ∫ z, ⟪gVec z, h⟫_ℝ ∂(stdGaussian E) =
        ⟪perturbedArgmaxDist 𝒜 h𝒜 ε γ, h⟫_ℝ := by
      rw [← integral_measurableArgmaxIndicatorVec 𝒜 h𝒜 ε γ]
      simpa [innerSL_apply_apply, real_inner_comm] using (innerSL ℝ h).integral_comp_comm hint_g
    have hsub1 := integral_sub (h1.sub h2) h3
    have hsub2 := integral_sub h1 h2
    simp only [Pi.sub_apply] at hsub1 hsub2
    rw [hsub1, hsub2, hinner, sparsePerturbPotential_def, sparsePerturbPotential_def]
  have hmeas : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ 𝒜), AEStronglyMeasurable (Φ h) (stdGaussian E) :=
    Eventually.of_forall fun h ↦ by
      have hm_aux : ∀ u : EuclideanSpace ℝ 𝒜, Measurable (m u) := fun u ↦
        (Continuous.finset_sup'_apply _ fun a _ ↦
          continuous_const.add (continuous_const.mul
            (continuous_id.inner continuous_const))).measurable
      have hm3 : Measurable (fun z : E ↦ ⟪gVec z, h⟫_ℝ) :=
        (continuous_id.inner continuous_const).measurable.comp
          (measurable_measurableArgmaxIndicatorVec 𝒜 ε γ)
      exact (measurable_const.mul (((hm_aux (γ + h)).sub (hm_aux γ)).sub hm3)).aestronglyMeasurable
  have hbound : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ 𝒜), ∀ᵐ z ∂(stdGaussian E), ‖Φ h z‖ ≤ 2 :=
    Eventually.of_forall fun h ↦ by
      filter_upwards [ae_stdGaussian_injective_perturbedScore 𝒜 hε γ] with z hz
      by_cases hh0 : h = 0
      · simp [Φ, hh0]
      · have hnh : 0 < ‖h‖ := norm_pos_iff.mpr hh0
        have hg_norm : ‖gVec z‖ = 1 := by
          rw [show gVec z = perturbedSimplexArgmax 𝒜 h𝒜 ε γ z from
            (perturbedSimplexArgmax_eq_indicatorVec_of_injective h𝒜 ε γ hz).symm,
            perturbedSimplexArgmax_def]; simp
        have hm_diff : |m (γ + h) z - m γ z| ≤ ‖h‖ := by
          simpa [m, add_sub_cancel_left] using abs_perturbedMax_sub_le h𝒜 ε (γ + h) γ z
        have hgh : |⟪gVec z, h⟫_ℝ| ≤ ‖h‖ :=
          (abs_real_inner_le_norm (gVec z) h).trans (by rw [hg_norm, one_mul])
        have hnum : |m (γ + h) z - m γ z - ⟪gVec z, h⟫_ℝ| ≤ 2 * ‖h‖ :=
          (abs_sub _ _).trans (by linarith)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hnh)]
        exact (mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hnh.le)).trans_eq
          (by field_simp [hnh.ne'])
  have hlim : ∀ᵐ z ∂(stdGaussian E), Tendsto (fun h ↦ Φ h z) (𝓝 0) (𝓝 0) := by
    filter_upwards [ae_stdGaussian_injective_perturbedScore 𝒜 hε γ] with z hz
    set a₀ := ((Finset.univ : Finset 𝒜).exists_mem_eq_sup' hne
      (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ)).choose
    have ha₀ : m γ z = γ a₀ + ε * ⟪z, (a₀ : E)⟫_ℝ :=
      ((Finset.univ : Finset 𝒜).exists_mem_eq_sup' hne
        (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ)).choose_spec.2
    have hg_eq : ∀ h : EuclideanSpace ℝ 𝒜, ⟪gVec z, h⟫_ℝ = h a₀ := fun h ↦ by
      rw [show gVec z = perturbedSimplexArgmax 𝒜 h𝒜 ε γ z from
        (perturbedSimplexArgmax_eq_indicatorVec_of_injective h𝒜 ε γ hz).symm,
        perturbedSimplexArgmax_def]
      change ⟪EuclideanSpace.single a₀ (1 : ℝ), h⟫_ℝ = h a₀
      simp [PiLp.inner_apply, EuclideanSpace.single]
    by_cases herase : ((Finset.univ : Finset 𝒜).erase a₀).Nonempty
    · set δ : ℝ := (γ a₀ + ε * ⟪z, (a₀ : E)⟫_ℝ) -
        ((Finset.univ : Finset 𝒜).erase a₀).sup' herase (fun b ↦ γ b + ε * ⟪z, (b : E)⟫_ℝ)
      have hδ_pos : 0 < δ := by
        rw [sub_pos, Finset.sup'_lt_iff]; intro b hb
        have hle_b : γ b + ε * ⟪z, (b : E)⟫_ℝ ≤ γ a₀ + ε * ⟪z, (a₀ : E)⟫_ℝ := by
          rw [← ha₀]
          exact Finset.le_sup' (fun c : 𝒜 ↦ γ c + ε * ⟪z, (c : E)⟫_ℝ) (Finset.mem_univ b)
        exact lt_of_le_of_ne hle_b (fun heq ↦ Finset.ne_of_mem_erase hb (hz heq))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ 𝒜) (half_pos hδ_pos)] with h hh
      have hnorm : ‖h‖ < δ / 2 := by simpa [Metric.mem_ball] using hh
      have hm_add : m (γ + h) z = (γ a₀ + h a₀) + ε * ⟪z, (a₀ : E)⟫_ℝ := by
        refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_) ?_
        · by_cases hba : b = a₀
          · subst hba; simp
          · have hb_le := Finset.le_sup' (fun c : 𝒜 ↦ γ c + ε * ⟪z, (c : E)⟫_ℝ)
              (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)
            have hhb : |h b| < δ / 2 := (PiLp.norm_apply_le h b).trans_lt hnorm
            have hha : |h a₀| < δ / 2 := (PiLp.norm_apply_le h a₀).trans_lt hnorm
            simp only [PiLp.add_apply]
            linarith [le_abs_self (h b), neg_le_of_abs_le hha.le]
        · exact Finset.le_sup' (f := fun c : 𝒜 ↦ (γ + h) c + ε * ⟪z, (c : E)⟫_ℝ)
            (Finset.mem_univ a₀)
      simp only [Φ, hm_add, ha₀, hg_eq h]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at herase
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun h ↦ ?_)
      have hall : ∀ b : 𝒜, b = a₀ := fun b ↦ by
        by_contra hb
        exact Finset.notMem_empty b (herase ▸ Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)
      have hm_add : m (γ + h) z = (γ a₀ + h a₀) + ε * ⟪z, (a₀ : E)⟫_ℝ :=
        le_antisymm (Finset.sup'_le _ _ fun b _ ↦ by rw [hall b]; simp)
          (Finset.le_sup' (f := fun c : 𝒜 ↦ (γ + h) c + ε * ⟪z, (c : E)⟫_ℝ) (Finset.mem_univ a₀))
      simp only [Φ, hm_add, ha₀, hg_eq h]; ring
  have htend0 := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ : E ↦ (2 : ℝ)) hmeas hbound (integrable_const 2) hlim
  simp only [integral_zero, hint_eq] at htend0
  have htend_abs : Tendsto (fun h : EuclideanSpace ℝ 𝒜 ↦
      ‖h‖⁻¹ * ‖sparsePerturbPotential 𝒜 h𝒜 ε (γ + h) - sparsePerturbPotential 𝒜 h𝒜 ε γ -
        ⟪perturbedArgmaxDist 𝒜 h𝒜 ε γ, h⟫_ℝ‖) (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto (abs ∘ fun h : EuclideanSpace ℝ 𝒜 ↦
        ‖h‖⁻¹ * (sparsePerturbPotential 𝒜 h𝒜 ε (γ + h) - sparsePerturbPotential 𝒜 h𝒜 ε γ -
          ⟪perturbedArgmaxDist 𝒜 h𝒜 ε γ, h⟫_ℝ)) (𝓝 0) (𝓝 |(0 : ℝ)|) :=
      (continuous_abs.tendsto 0).comp htend0
    rw [abs_zero] at h0
    refine h0.congr fun h ↦ ?_
    simp only [Function.comp_apply, abs_mul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg h))]
  have hsub_tend : Tendsto (fun γ' : EuclideanSpace ℝ 𝒜 ↦ γ' - γ) (𝓝 γ) (𝓝 0) := by
    have h1 : Tendsto (fun γ' : EuclideanSpace ℝ 𝒜 ↦ γ' - γ) (𝓝 γ) (𝓝 (γ - γ)) :=
      (continuous_id.sub continuous_const).tendsto γ
    rwa [sub_self] at h1
  rw [hasGradientAt_iff_tendsto]
  refine (htend_abs.comp hsub_tend).congr fun γ' ↦ ?_
  simp [Function.comp_apply, add_sub_cancel]

/-- Gradient identity $\nabla F_{\varepsilon, \Delta}(\gamma) = \text{perturbedArgmaxDist}$ for
$\varepsilon \ne 0$. -/
theorem gradient_sparsePerturbPotential (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) {ε : ℝ} (hε : ε ≠ 0)
    (γ : EuclideanSpace ℝ 𝒜) :
    gradient (sparsePerturbPotential 𝒜 h𝒜 ε) γ = perturbedArgmaxDist 𝒜 h𝒜 ε γ :=
  (hasGradientAt_sparsePerturbPotential 𝒜 h𝒜 hε γ).gradient

/-- Gradient of $\gamma \mapsto (\Omega_{\varepsilon, \Delta}^*(\gamma)).\mathrm{toReal}$ for
$\varepsilon \ne 0$. -/
theorem gradient_toReal_fenchelConjugate_sparsePerturbSimplexReg (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty)
    {ε : ℝ} (hε : ε ≠ 0) (γ : EuclideanSpace ℝ 𝒜) :
    gradient
        (fun u ↦ (fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜))
          (sparsePerturbSimplexReg 𝒜 h𝒜 ε) u).toReal) γ =
      perturbedArgmaxDist 𝒜 h𝒜 ε γ := by
  have heq : (fun u ↦ (fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜))
      (sparsePerturbSimplexReg 𝒜 h𝒜 ε) u).toReal) = sparsePerturbPotential 𝒜 h𝒜 ε := by
    ext u; simp
  rw [heq, gradient_sparsePerturbPotential 𝒜 h𝒜 hε γ]

private lemma ae_coLayer_eq_iff_forall_le (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) {ε : ℝ} (hε : ε ≠ 0)
    (θ : E) (a : 𝒜) :
    ∀ᵐ z ∂(stdGaussian E),
      (coLayer 𝒜 h𝒜 (θ + ε • z) = (a : E)) ↔
        ∀ b : 𝒜, ⟪θ, (b : E)⟫_ℝ + ε * ⟪z, (b : E)⟫_ℝ ≤ ⟪θ, (a : E)⟫_ℝ + ε * ⟪z, (a : E)⟫_ℝ := by
  filter_upwards [ae_stdGaussian_injective_perturbedScore 𝒜 hε (scoreLiftOp 𝒜 θ)] with z hz
  refine ⟨fun hco b ↦ ?_, fun hmax ↦ ?_⟩
  · have hsup := inner_coLayer_eq_sup' 𝒜 h𝒜 (θ + ε • z)
    rw [hco] at hsup
    have h1 : ⟪θ + ε • z, (b : E)⟫_ℝ ≤ ⟪θ + ε • z, (a : E)⟫_ℝ := by
      rw [hsup]; exact Finset.le_sup' (fun c ↦ ⟪θ + ε • z, c⟫_ℝ) b.2
    simpa [inner_add_left, real_inner_smul_left] using h1
  · set c : 𝒜 := ⟨coLayer 𝒜 h𝒜 (θ + ε • z), coLayer_mem 𝒜 h𝒜 (θ + ε • z)⟩
    have hc_eq := inner_coLayer_eq_sup' 𝒜 h𝒜 (θ + ε • z)
    have h1 : ⟪θ + ε • z, (a : E)⟫_ℝ ≤ ⟪θ + ε • z, (c : E)⟫_ℝ := by
      change ⟪θ + ε • z, (a : E)⟫_ℝ ≤ ⟪θ + ε • z, coLayer 𝒜 h𝒜 (θ + ε • z)⟫_ℝ
      rw [hc_eq]; exact Finset.le_sup' (fun d ↦ ⟪θ + ε • z, d⟫_ℝ) a.2
    have ha_le : scoreLiftOp 𝒜 θ a + ε * ⟪z, (a : E)⟫_ℝ ≤
        scoreLiftOp 𝒜 θ c + ε * ⟪z, (c : E)⟫_ℝ := by
      simpa [scoreLiftOp_apply, inner_add_left, real_inner_smul_left] using h1
    have hc_le : scoreLiftOp 𝒜 θ c + ε * ⟪z, (c : E)⟫_ℝ ≤
        scoreLiftOp 𝒜 θ a + ε * ⟪z, (a : E)⟫_ℝ := by simpa [scoreLiftOp_apply] using hmax c
    exact congrArg Subtype.val (hz (le_antisymm hc_le ha_le))

/-- **Perturbed CO-layer probability formula**: for $\varepsilon \ne 0$, coordinate `a` of
`perturbedArgmaxDist 𝒜 h𝒜 ε (scoreLiftOp 𝒜 θ)` equals the Gaussian probability that
`coLayer 𝒜 h𝒜 (θ + ε • z) = a`. -/
theorem perturbedArgmaxDist_scoreLiftOp_apply (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) {ε : ℝ}
    (hε : ε ≠ 0) (θ : E) (a : 𝒜) :
    perturbedArgmaxDist 𝒜 h𝒜 ε (scoreLiftOp 𝒜 θ) a =
      (stdGaussian E).real {z : E | coLayer 𝒜 h𝒜 (θ + ε • z) = (a : E)} := by
  rw [perturbedArgmaxDist_apply, Measure.real, Measure.real]
  congr 1
  refine (measure_congr ?_).symm
  filter_upwards [ae_coLayer_eq_iff_forall_le 𝒜 h𝒜 hε θ a] with z hz
  exact hz.trans (forall_congr' fun b ↦ by
    rw [show ((scoreLiftOp 𝒜) θ).ofLp b = ⟪θ, (b : E)⟫_ℝ from scoreLiftOp_apply 𝒜 θ b,
      show ((scoreLiftOp 𝒜) θ).ofLp a = ⟪θ, (a : E)⟫_ℝ from scoreLiftOp_apply 𝒜 θ a])

private lemma aemeasurable_coLayer_perturbed (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) {ε : ℝ}
    (hε : ε ≠ 0) (θ : E) :
    AEMeasurable (fun z : E ↦ coLayer 𝒜 h𝒜 (θ + ε • z)) (stdGaussian E) := by
  let gMeas : E → E := fun z ↦
    actionMatrixOp 𝒜 (measurableArgmaxIndicatorVec 𝒜 ε (scoreLiftOp 𝒜 θ) z)
  refine ⟨gMeas, (actionMatrixOp 𝒜).continuous.measurable.comp
    (measurable_measurableArgmaxIndicatorVec 𝒜 ε (scoreLiftOp 𝒜 θ)), ?_⟩
  filter_upwards [ae_stdGaussian_injective_perturbedScore 𝒜 hε (scoreLiftOp 𝒜 θ),
    ae_all_iff.mpr (ae_coLayer_eq_iff_forall_le 𝒜 h𝒜 hε θ)] with z hz hiff
  classical
  set c : 𝒜 := ⟨coLayer 𝒜 h𝒜 (θ + ε • z), coLayer_mem 𝒜 h𝒜 (θ + ε • z)⟩
  have hvec : measurableArgmaxIndicatorVec 𝒜 ε (scoreLiftOp 𝒜 θ) z =
      EuclideanSpace.single c (1 : ℝ) := by
    ext a
    change argmaxIndicator 𝒜 ε (scoreLiftOp 𝒜 θ) a z =
      (EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ 𝒜) a
    rcases eq_or_ne a c with rfl | hac
    · have hzc : ∀ b : 𝒜, scoreLiftOp 𝒜 θ b + ε * ⟪z, (b : E)⟫_ℝ ≤
          scoreLiftOp 𝒜 θ c + ε * ⟪z, (c : E)⟫_ℝ := fun b ↦ by
        simpa [scoreLiftOp_apply] using (hiff c).mp rfl b
      rw [argmaxIndicator_of_mem hzc]; simp [EuclideanSpace.single]
    · have hza : ¬(∀ b : 𝒜, scoreLiftOp 𝒜 θ b + ε * ⟪z, (b : E)⟫_ℝ ≤
          scoreLiftOp 𝒜 θ a + ε * ⟪z, (a : E)⟫_ℝ) := fun hmax ↦
        hac (Subtype.ext ((hiff a).mpr (fun b ↦ by simpa [scoreLiftOp_apply] using hmax b)).symm)
      rw [argmaxIndicator_of_notMem hza]; simp [EuclideanSpace.single, hac]
  simp [gMeas, hvec, actionMatrixOp_apply, EuclideanSpace.single, c]

/-- **Single-draw pushforward sampling law**: for $\varepsilon \ne 0$, pushing `stdGaussian E`
forward along $z \mapsto f(\theta + \varepsilon z)$ assigns mass
$\nabla \Omega_{\varepsilon, \Delta}^*(A^\top \theta)_a$ to each singleton $\{(a : E)\}$. -/
theorem map_coLayer_stdGaussian_real_singleton (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) {ε : ℝ}
    (hε : ε ≠ 0) (θ : E) (a : 𝒜) :
    ((stdGaussian E).map (fun z ↦ coLayer 𝒜 h𝒜 (θ + ε • z))).real {(a : E)} =
      gradient
        (fun γ ↦ (fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜))
          (sparsePerturbSimplexReg 𝒜 h𝒜 ε) γ).toReal) (scoreLiftOp 𝒜 θ) a := by
  rw [gradient_toReal_fenchelConjugate_sparsePerturbSimplexReg 𝒜 h𝒜 hε,
    perturbedArgmaxDist_scoreLiftOp_apply 𝒜 h𝒜 hε θ a, Measure.real, Measure.real,
    Measure.map_apply_of_aemeasurable (aemeasurable_coLayer_perturbed 𝒜 h𝒜 hε θ)
      (measurableSet_singleton (a : E))]
  rfl

/-- **Product Gaussian i.i.d. sampling-law equivalence**: for $\varepsilon \ne 0$,
$m \in \mathbb{N}$, and any tuple `as : Fin m → 𝒜`, the probability under $m$ independent
standard Gaussian draws $(Z_i)_{i \in [m]}$ that $f(\theta + \varepsilon Z_i) = a_i$ for all $i$
equals $\prod_{i=1}^m \nabla \Omega_{\varepsilon, \Delta}^*(A^\top \theta)_{a_i}$. -/
theorem pi_stdGaussian_real_coLayer_eq_prod_gradient (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) {ε : ℝ}
    (hε : ε ≠ 0) (θ : E) {m : ℕ} (as : Fin m → 𝒜) :
    (Measure.pi (fun _ : Fin m ↦ stdGaussian E)).real
        {z : Fin m → E | ∀ i : Fin m, coLayer 𝒜 h𝒜 (θ + ε • z i) = (as i : E)} =
      ∏ i : Fin m, gradient
        (fun γ ↦ (fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜))
          (sparsePerturbSimplexReg 𝒜 h𝒜 ε) γ).toReal) (scoreLiftOp 𝒜 θ) (as i) := by
  have hpi : {z : Fin m → E | ∀ i : Fin m, coLayer 𝒜 h𝒜 (θ + ε • z i) = (as i : E)} =
      Set.univ.pi (fun i : Fin m ↦ {z : E | coLayer 𝒜 h𝒜 (θ + ε • z) = (as i : E)}) := by
    ext z; simp
  rw [Measure.real, hpi, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [gradient_toReal_fenchelConjugate_sparsePerturbSimplexReg 𝒜 h𝒜 hε,
    perturbedArgmaxDist_scoreLiftOp_apply 𝒜 h𝒜 hε θ (as i), Measure.real]

end GradientAndSamplingLaw

end Papers.arxiv_2505_19053
