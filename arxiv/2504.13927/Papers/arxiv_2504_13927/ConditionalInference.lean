module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Herrera, U. A. Rozikov, M. V. Velasco,
   "Ising Models with Hidden Markov Structure: Applications to Probabilistic Inference in
   Machine Learning", arXiv:2504.13927 (v2), https://arxiv.org/abs/2504.13927. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_13927.SymmetricBifurcation
public import Papers.arxiv_2504_13927.TreeRecursion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SGM Multiplicity Regimes and Bayesian Hidden-State Inference

This module formalizes Theorem 2 (Section 4.1) and Subsection 5.1 of F. Herrera, U. A. Rozikov, and
M. V. Velasco, *Ising Models with Hidden Markov Structure: Applications to Probabilistic Inference
in Machine Learning* (`arXiv:2504.13927v2`), together with machine-checked counterexamples
documenting all three source discrepancies:

1. **Splitting Gibbs measure multiplicity regimes (`exists_tiSplittingGibbsMeasure_regimes`)**:
   combining `exists_tiFixedPoint_regimes` with `tiSplittingGibbsMeasure` and
   `tiSplittingGibbsMeasure_ne_of_ne` on `cayleyTreeGraph k` for $k \ge 2$ and uniform emission
   channels ($a = b = c = 1$) to prove existence of at least one SGM for all $\theta > 0$ and at
   least three distinct SGMs on $\theta \in (0, \frac{k-1}{k+1}) \cup (\frac{k+1}{k-1}, \infty)$
   (Theorem 2, line 440).
2. **Finite-volume posterior conditional distribution (`finiteVolumeObsMarginal`,
   `condHiddenProb`, `condHiddenProb_eq_factorized`)**: exact Bayesian posterior
   $\mu_n(s_n \mid \sigma_n)$ of hidden spin configurations given observed spins on $V_n$,
   factoring into hidden-spin interaction $\theta^{s(x)s(y)/2}$, emission likelihoods
   $\exp(\beta p(\sigma(x) \mid s(x)))$, and boundary ratios $z_{s(x), \sigma(x), x}$
   (`\label{ms}`, lines 597–610).
3. **Single-edge posterior distributions (`edgeCondWeight`, `edgeCondProb`,
   `edgeCondProb_mu0`, `edgeCondProb_mu1_true_true`, `edgeCondProb_mu2_true_true`,
   `edgeCondProb_k1_obs_true_true`, `edgeCondProb_k1_obs_false_true`)**: exact edge posteriors
   for $\mu_0$, $\mu_1$, $\mu_2$, and the unique
   $k = 1, a = b, c = 1$ Gibbs measure $\mu^*$.
4. **Verified source discrepancies (`erratum_thm1_root_compatibility`, `erratum_thm1_channel_swap`,
   `erratum_thm2_closed_endpoints`, `erratum_sec5_edge_posterior_ona`,
   `erratum_sec5_edge_posterior_ota`)**: compiling counterexamples on genuine carriers for every
   discrepancy listed in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2504_13927.exists_tiSplittingGibbsMeasure_regimes`.
* `Papers.arxiv_2504_13927.finiteVolumeObsMarginal`,
  `Papers.arxiv_2504_13927.condHiddenProb`,
  `Papers.arxiv_2504_13927.condHiddenProb_eq_factorized`.
* `Papers.arxiv_2504_13927.edgeCondWeight`,
  `Papers.arxiv_2504_13927.edgeCondProb`,
  `Papers.arxiv_2504_13927.edgeCondProb_mu0`,
  `Papers.arxiv_2504_13927.edgeCondProb_mu1_true_true`,
  `Papers.arxiv_2504_13927.edgeCondProb_mu2_true_true`,
  `Papers.arxiv_2504_13927.edgeCondProb_k1_obs_true_true`,
  `Papers.arxiv_2504_13927.edgeCondProb_k1_obs_false_true`.
* `Papers.arxiv_2504_13927.erratum_thm1_root_compatibility`,
  `Papers.arxiv_2504_13927.erratum_thm1_channel_swap`,
  `Papers.arxiv_2504_13927.erratum_thm2_closed_endpoints`,
  `Papers.arxiv_2504_13927.erratum_sec5_edge_posterior_ona`,
  `Papers.arxiv_2504_13927.erratum_sec5_edge_posterior_ota`.

## Source correspondence

Compiled source `HRV-GibbsML-revised.tex` (`arXiv:2504.13927v2`):
* Theorem 2 (line 440): `exists_tiSplittingGibbsMeasure_regimes`.
* Subsection 5.1 (`\label{ms}`, lines 588–676): `finiteVolumeObsMarginal`,
  `condHiddenProb`, `condHiddenProb_eq_factorized`, `edgeCondProb`, `edgeCondProb_mu0`,
  `edgeCondProb_mu1_true_true`, `edgeCondProb_mu2_true_true`,
  `edgeCondProb_k1_obs_true_true`, `edgeCondProb_k1_obs_false_true`.

## Formalization Notes

See `README.md#formalization-notes` for all three documented source discrepancies and the
compiling counterexamples formalized at the end of this module.
-/

@[expose] public section

namespace Papers.arxiv_2504_13927

open Finset MeasureTheory SimpleGraph ProbabilityTheory

section SGMMultiplicity

/-- Uniform emission channel predicate $p(-1 \mid -1) = p(1 \mid -1) = p(-1 \mid 1) = p(1 \mid
1)$, yielding $a = b = c = 1$ for every inverse temperature $\beta$. -/
def IsUniformChannel (p : Bool → Bool → ℝ) : Prop :=
  p false false = p false true ∧ p false false = p true false ∧ p false false = p true true

theorem IsUniformChannel.channelParams_eq_one {p : Bool → Bool → ℝ}
    (hp : IsUniformChannel p) (β : ℝ) :
    channelParamA β p = 1 ∧ channelParamB β p = 1 ∧ channelParamC β p = 1 := by
  rcases hp with ⟨h1, h2, h3⟩
  rw [channelParamA_def, channelParamB_def, channelParamC_def, ← h1, ← h2, ← h3]
  simp

/-- **Theorem 2 (Section 4.1, line 440)**: For $k \ge 2$ and uniform emission channels
($a = b = c = 1$), there exists at least one splitting Gibbs measure on $\Gamma^k$ for every
$\theta = \exp(2 J \beta) > 0$, and at least three pairwise distinct splitting Gibbs measures
whenever $\theta \in (0, \frac{k-1}{k+1}) \cup (\frac{k+1}{k-1}, \infty)$. -/
theorem exists_tiSplittingGibbsMeasure_regimes {k : ℕ} (hk : 2 ≤ k) (β J : ℝ)
    {p : Bool → Bool → ℝ} (hp : IsUniformChannel p) :
    (∃ μ : Measure (Group.InvolutionFreeProduct (Fin (k + 1)) → Bool × Bool),
      IsProbabilityMeasure μ ∧
      IsProjectiveLimit μ
        (jointMarginalFamily (cayleyTree_isTree k) 1 β J p (tiBoundaryField k β J p 1 1 1))) ∧
    ((Real.exp (2 * J * β) < ((k : ℝ) - 1) / ((k : ℝ) + 1) ∨
        ((k : ℝ) + 1) / ((k : ℝ) - 1) < Real.exp (2 * J * β)) →
      ∃ (h₁ h₂ h₃ : Group.InvolutionFreeProduct (Fin (k + 1)) → Bool → Bool → ℝ)
        (hc₁ : AreMeasuresCompatible (cayleyTree_isTree k) 1 β J p h₁)
        (hc₂ : AreMeasuresCompatible (cayleyTree_isTree k) 1 β J p h₂)
        (hc₃ : AreMeasuresCompatible (cayleyTree_isTree k) 1 β J p h₃),
        let μ₁ := splittingGibbsMeasure (cayleyTree_isTree k) 1 β J p h₁ hc₁
        let μ₂ := splittingGibbsMeasure (cayleyTree_isTree k) 1 β J p h₂ hc₂
        let μ₃ := splittingGibbsMeasure (cayleyTree_isTree k) 1 β J p h₃ hc₃
        μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃) := by
  set θ : ℝ := Real.exp (2 * J * β)
  have hθ : 0 < θ := Real.exp_pos _
  obtain ⟨ha, hb, hc⟩ := hp.channelParams_eq_one β
  obtain ⟨hone, hthree⟩ := exists_tiFixedPoint_regimes hk hθ
  have hone' :
      IsTIFixedPoint k θ (channelParamA β p) (channelParamB β p) (channelParamC β p) 1 1 1 := by
    rw [ha, hb, hc]
    exact hone
  refine ⟨⟨tiSplittingGibbsMeasure k β J p zero_lt_one zero_lt_one zero_lt_one hone',
    instIsProbabilityMeasureSplittingGibbsMeasure _ _ _ _ _ _ _,
    isProjectiveLimit_projectiveLimit_extension _ _⟩, ?_⟩
  intro hreg
  obtain ⟨t₁, t₂, t₃, ht₁_pos, ht₂_pos, ht₃_pos, hne₁₂, hne₁₃, hne₂₃, hf₁, hf₂, hf₃⟩ :=
    hthree hreg
  have hf₁' :
      IsTIFixedPoint k θ (channelParamA β p) (channelParamB β p) (channelParamC β p)
        t₁.1 t₁.2.1 t₁.2.2 := by
    rw [ha, hb, hc]; exact hf₁
  have hf₂' :
      IsTIFixedPoint k θ (channelParamA β p) (channelParamB β p) (channelParamC β p)
        t₂.1 t₂.2.1 t₂.2.2 := by
    rw [ha, hb, hc]; exact hf₂
  have hf₃' :
      IsTIFixedPoint k θ (channelParamA β p) (channelParamB β p) (channelParamC β p)
        t₃.1 t₃.2.1 t₃.2.2 := by
    rw [ha, hb, hc]; exact hf₃
  refine ⟨tiBoundaryField k β J p t₁.1 t₁.2.1 t₁.2.2,
    tiBoundaryField k β J p t₂.1 t₂.2.1 t₂.2.2,
    tiBoundaryField k β J p t₃.1 t₃.2.1 t₃.2.2,
    tiBoundaryField_compatible k β J p ht₁_pos.1 ht₁_pos.2.1 ht₁_pos.2.2 hf₁',
    tiBoundaryField_compatible k β J p ht₂_pos.1 ht₂_pos.2.1 ht₂_pos.2.2 hf₂',
    tiBoundaryField_compatible k β J p ht₃_pos.1 ht₃_pos.2.1 ht₃_pos.2.2 hf₃',
    tiSplittingGibbsMeasure_ne_of_ne k β J p
      ht₁_pos.1 ht₁_pos.2.1 ht₁_pos.2.2 ht₂_pos.1 ht₂_pos.2.1 ht₂_pos.2.2 hf₁' hf₂' hne₁₂,
    tiSplittingGibbsMeasure_ne_of_ne k β J p
      ht₁_pos.1 ht₁_pos.2.1 ht₁_pos.2.2 ht₃_pos.1 ht₃_pos.2.1 ht₃_pos.2.2 hf₁' hf₃' hne₁₃,
    tiSplittingGibbsMeasure_ne_of_ne k β J p
      ht₂_pos.1 ht₂_pos.2.1 ht₂_pos.2.2 ht₃_pos.1 ht₃_pos.2.1 ht₃_pos.2.2 hf₂' hf₃' hne₂₃⟩

end SGMMultiplicity

section PosteriorInference

variable {V : Type*} {G : SimpleGraph V}

/-- Finite-volume observed marginal $\mu_n(\sigma_n) = \sum_{s_n} \mu_n(s_n, \sigma_n)$ on $V_n$. -/
noncomputable def finiteVolumeObsMarginal (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (σ : volumeBall hG x₀ n → Bool) : ℝ :=
  ∑ s : volumeBall hG x₀ n → Bool, finiteVolumeProb hG x₀ β J p h n s σ

theorem finiteVolumeObsMarginal_pos (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (σ : volumeBall hG x₀ n → Bool) :
    0 < finiteVolumeObsMarginal hG x₀ β J p h n σ :=
  Finset.sum_pos (fun s _ ↦ finiteVolumeProb_pos hG x₀ β J p h n s σ) Finset.univ_nonempty

/-- Finite-volume conditional probability $\mu_n(s_n \mid \sigma_n) =
\mu_n(s_n, \sigma_n) / \mu_n(\sigma_n)$ of hidden spins $s_n$ given observed spins $\sigma_n$. -/
noncomputable def condHiddenProb (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (s σ : volumeBall hG x₀ n → Bool) : ℝ :=
  finiteVolumeProb hG x₀ β J p h n s σ / finiteVolumeObsMarginal hG x₀ β J p h n σ

theorem condHiddenProb_pos (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (s σ : volumeBall hG x₀ n → Bool) :
    0 < condHiddenProb hG x₀ β J p h n s σ :=
  div_pos (finiteVolumeProb_pos hG x₀ β J p h n s σ)
    (finiteVolumeObsMarginal_pos hG x₀ β J p h n σ)

theorem sum_condHiddenProb (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (σ : volumeBall hG x₀ n → Bool) :
    (∑ s : volumeBall hG x₀ n → Bool, condHiddenProb hG x₀ β J p h n s σ) = 1 := by
  unfold condHiddenProb
  rw [← Finset.sum_div]
  exact div_self (finiteVolumeObsMarginal_pos hG x₀ β J p h n σ).ne'

/-- Unnormalized conditional weight of hidden configuration $s_n$ given $\sigma_n$ in formula
with gauge $h_{-1, -1, x} \equiv 0$:
$\prod_{\langle x, y \rangle} \theta^{s(x)s(y)/2}
\prod_{x \in V_n} \exp(\beta p(s(x), \sigma(x)))
\prod_{x \in W_n} z_{s(x), \sigma(x), x}$. -/
noncomputable def condHiddenFactorizedWeight (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (s σ : volumeBall hG x₀ n → Bool) : ℝ :=
  let θ : ℝ := Real.exp (2 * J * β)
  (∏ x : volumeBall hG x₀ n,
    ∏ y ∈ directSuccessors hG x₀ x.1,
      if hy : y ∈ volumeBall hG x₀ n then
        θ ^ (isingSpin (s x) * isingSpin (s ⟨y, hy⟩) / 2)
      else 1) *
  (∏ x : volumeBall hG x₀ n, Real.exp (β * p (s x) (σ x))) *
  (∏ x ∈ boundarySphere hG x₀ n,
    if hx : x ∈ volumeBall hG x₀ n then
      boundaryRatio h x (s ⟨x, hx⟩) (σ ⟨x, hx⟩)
    else 1)

/-- **Posterior factorization formula**: under the gauge
$h_{-1, -1, x} \equiv 0$, the observed-spin coupling cancels between numerator and
denominator, yielding $\mu_n(s_n \mid \sigma_n) = w_{\mathrm{cond}}(s_n \mid \sigma_n) /
\sum_{s'_n} w_{\mathrm{cond}}(s'_n \mid \sigma_n)$. -/
theorem condHiddenProb_eq_factorized (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ)
    (hgauge : ∀ x : V, h x false false = 0) (n : ℕ)
    (s σ : volumeBall hG x₀ n → Bool) :
    condHiddenProb hG x₀ β J p h n s σ =
      condHiddenFactorizedWeight hG x₀ β J p h n s σ /
        ∑ s' : volumeBall hG x₀ n → Bool,
          condHiddenFactorizedWeight hG x₀ β J p h n s' σ := by
  let Cσ : ℝ :=
    Real.exp (-(β * J * ∑ x : volumeBall hG x₀ n,
      ∑ y ∈ directSuccessors hG x₀ x.1,
        if hy : y ∈ volumeBall hG x₀ n then
          isingSpin (σ x) * isingSpin (σ ⟨y, hy⟩)
        else 0))
  have hCσ_pos : 0 < Cσ := Real.exp_pos _
  have hweight_rel :
      ∀ s' : volumeBall hG x₀ n → Bool,
        finiteVolumeWeight hG x₀ β J p h n s' σ =
          Cσ * condHiddenFactorizedWeight hG x₀ β J p h n s' σ := by
    intro s'
    rw [finiteVolumeWeight_def, bilayerHamiltonian_def, generalBilayerHamiltonian_def]
    unfold condHiddenFactorizedWeight
    dsimp only [Cσ]
    have h1 :
        (∏ x : volumeBall hG x₀ n,
          ∏ y ∈ directSuccessors hG x₀ x.1,
            if hy : y ∈ volumeBall hG x₀ n then
              (Real.exp (2 * J * β)) ^ (isingSpin (s' x) * isingSpin (s' ⟨y, hy⟩) / 2)
            else 1) =
        Real.exp (β * J * ∑ x : volumeBall hG x₀ n,
          ∑ y ∈ directSuccessors hG x₀ x.1,
            if hy : y ∈ volumeBall hG x₀ n then
              isingSpin (s' x) * isingSpin (s' ⟨y, hy⟩)
            else 0) := by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun y _ ↦ ?_
      split_ifs with hy
      · rw [← Real.exp_mul]
        congr 1
        ring
      · simp
    have h2 :
        (∏ x : volumeBall hG x₀ n, Real.exp (β * p (s' x) (σ x))) =
          Real.exp (β * ∑ x : volumeBall hG x₀ n, p (s' x) (σ x)) := by
      rw [← Real.exp_sum, Finset.mul_sum]
    have h3 :
        (∏ x ∈ boundarySphere hG x₀ n,
          if hx : x ∈ volumeBall hG x₀ n then
            boundaryRatio h x (s' ⟨x, hx⟩) (σ ⟨x, hx⟩)
          else 1) =
        Real.exp (∑ x ∈ boundarySphere hG x₀ n,
          if hx : x ∈ volumeBall hG x₀ n then h x (s' ⟨x, hx⟩) (σ ⟨x, hx⟩) else 0) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      split_ifs with hx
      · rw [boundaryRatio_def, hgauge x, sub_zero]
      · simp
    rw [h1, h2, h3, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hsplit :
        (∑ x : volumeBall hG x₀ n,
          ∑ y ∈ directSuccessors hG x₀ x.1,
            if hy : y ∈ volumeBall hG x₀ n then
              J * isingSpin (s' x) * isingSpin (s' ⟨y, hy⟩) -
                J * isingSpin (σ x) * isingSpin (σ ⟨y, hy⟩)
            else 0) =
        (∑ x : volumeBall hG x₀ n,
          ∑ y ∈ directSuccessors hG x₀ x.1,
            if hy : y ∈ volumeBall hG x₀ n then
              J * isingSpin (s' x) * isingSpin (s' ⟨y, hy⟩)
            else 0) -
        (∑ x : volumeBall hG x₀ n,
          ∑ y ∈ directSuccessors hG x₀ x.1,
            if hy : y ∈ volumeBall hG x₀ n then
              J * isingSpin (σ x) * isingSpin (σ ⟨y, hy⟩)
            else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit]
    have hJ :
        (∑ x : volumeBall hG x₀ n,
          ∑ y ∈ directSuccessors hG x₀ x.1,
            if hy : y ∈ volumeBall hG x₀ n then
              J * isingSpin (σ x) * isingSpin (σ ⟨y, hy⟩)
            else 0) =
        J * ∑ x : volumeBall hG x₀ n,
          ∑ y ∈ directSuccessors hG x₀ x.1,
            if hy : y ∈ volumeBall hG x₀ n then
              isingSpin (σ x) * isingSpin (σ ⟨y, hy⟩)
            else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> ring
    have hJs :
        (∑ x : volumeBall hG x₀ n,
          ∑ y ∈ directSuccessors hG x₀ x.1,
            if hy : y ∈ volumeBall hG x₀ n then
              J * isingSpin (s' x) * isingSpin (s' ⟨y, hy⟩)
            else 0) =
        J * ∑ x : volumeBall hG x₀ n,
          ∑ y ∈ directSuccessors hG x₀ x.1,
            if hy : y ∈ volumeBall hG x₀ n then
              isingSpin (s' x) * isingSpin (s' ⟨y, hy⟩)
            else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> ring
    rw [hJ, hJs]
    ring
  unfold condHiddenProb finiteVolumeObsMarginal
  rw [finiteVolumeProb_def]
  simp_rw [finiteVolumeProb_def]
  rw [← Finset.sum_div,
    div_div_div_cancel_right₀ (finiteVolumePartition_pos hG x₀ β J p h n).ne']
  simp_rw [hweight_rel]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hCσ_pos.ne']

end PosteriorInference

section EdgePosteriorsAndErrata

/-- Normalized single-site emission likelihood ratio $\exp(\beta(p(\sigma \mid s) - p(-1 \mid -1)))$
in terms of $(a, b, c)$. -/
def channelLikelihood (a b c : ℝ) (s σ : Bool) : ℝ :=
  match s, σ with
  | false, false => 1
  | false, true => a
  | true, false => b
  | true, true => c

/-- Unnormalized two-site edge conditional weight
$\theta^{(1 + s_1 s_2)/2} \tilde{p}(\sigma_1 \mid s_1) \tilde{p}(\sigma_2 \mid s_2)
z_{s_1, \sigma_1} z_{s_2, \sigma_2}$. -/
def edgeCondWeight (θ a b c : ℝ) (z : Bool → Bool → ℝ) (s₁ s₂ σ₁ σ₂ : Bool) : ℝ :=
  (if s₁ = s₂ then θ else 1) *
    channelLikelihood a b c s₁ σ₁ * channelLikelihood a b c s₂ σ₂ *
    z s₁ σ₁ * z s₂ σ₂

/-- Single-edge Bayesian posterior probability $\mu(s_{\ell_0} \mid \sigma_{\ell_0})$ on
$\ell_0 = \langle x, y \rangle$. -/
noncomputable def edgeCondProb (θ a b c : ℝ) (z : Bool → Bool → ℝ) (s₁ s₂ σ₁ σ₂ : Bool) : ℝ :=
  edgeCondWeight θ a b c z s₁ s₂ σ₁ σ₂ /
    ∑ p : Bool × Bool, edgeCondWeight θ a b c z p.1 p.2 σ₁ σ₂

/-- **Formula (`\label{M0}`, line 622)**: for $\mu_0$ ($a = b = c = 1$, $z \equiv 1$), the edge
posterior does not depend on $(\sigma_1, \sigma_2)$ and equals
$\frac{\theta^{(1 + s(x)s(y))/2}}{2(1 + \theta)}$. -/
theorem edgeCondProb_mu0 {θ : ℝ} (_hθ : 0 < θ) (s₁ s₂ σ₁ σ₂ : Bool) :
    edgeCondProb θ 1 1 1 (fun _ _ ↦ 1) s₁ s₂ σ₁ σ₂ =
      (if s₁ = s₂ then θ else 1) / (2 * (1 + θ)) := by
  unfold edgeCondProb
  have hnorm :
      (∑ p : Bool × Bool, edgeCondWeight θ 1 1 1 (fun _ _ ↦ 1) p.1 p.2 σ₁ σ₂) =
        2 * (1 + θ) := by
    cases σ₁ <;> cases σ₂ <;>
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, edgeCondWeight, channelLikelihood,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_one]
      ring
  rw [hnorm]
  cases s₁ <;> cases s₂ <;> cases σ₁ <;> cases σ₂ <;>
    simp only [edgeCondWeight, channelLikelihood, mul_one]

/-- Boundary ratio table $z_{\epsilon, \delta}$ on the first invariant plane $I_1$ for
$(1, v, v)$ ($a = b = c = 1$). -/
def zPlane1 (v : ℝ) (s _σ : Bool) : ℝ :=
  if s then v else 1

/-- **Formulas (`\label{M1}`, lines 627–635)**: for $\mu_i$ corresponding to
$(1, v_i, v_i)$ on $I_1$ ($a = b = c = 1$), $\mu_i((1, 1) \mid \sigma_{\ell_0}) =
\frac{\theta v_i^2}{\theta v_i^2 + 2 v_i + \theta}$ for every observed pair $\sigma_{\ell_0}$. -/
theorem edgeCondProb_plane1_true_true (θ v : ℝ) (σ₁ σ₂ : Bool) :
    edgeCondProb θ 1 1 1 (zPlane1 v) true true σ₁ σ₂ =
      θ * v ^ 2 / (θ * v ^ 2 + 2 * v + θ) := by
  unfold edgeCondProb
  have hnorm :
      (∑ p : Bool × Bool, edgeCondWeight θ 1 1 1 (zPlane1 v) p.1 p.2 σ₁ σ₂) =
        θ * v ^ 2 + 2 * v + θ := by
    cases σ₁ <;> cases σ₂ <;>
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, edgeCondWeight, channelLikelihood,
        zPlane1, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_one, one_mul]
      ring
  rw [hnorm]
  cases σ₁ <;> cases σ₂ <;>
  · simp only [edgeCondWeight, channelLikelihood, zPlane1, ↓reduceIte]
    ring

/-- Boundary ratio table $z_{\epsilon, \delta}$ for the unique $k = 1, a = b, c = 1$ solution
$(u_1, u_1, 1)$. -/
noncomputable def zSymmK1 (a u₁ : ℝ) (s σ : Bool) : ℝ :=
  match s, σ with
  | false, false => 1
  | false, true => u₁ / a
  | true, false => u₁ / a
  | true, true => 1

/-- **Exact formulas (`\label{ona}`, lines 658–661)** for $\mu^*$ ($k = 1, a = b > 0, c = 1$)
conditioned on $\sigma_{\ell_0} = (1, 1)$:
$(\mu^*((1, 1) \mid (1, 1)), \mu^*((-1, 1) \mid (1, 1)),
\mu^*((1, -1) \mid (1, 1)), \mu^*((-1, -1) \mid (1, 1))) =
\frac{1}{\theta + 2u_1 + \theta u_1^2}(\theta, u_1, u_1, \theta u_1^2)$. -/
theorem edgeCondProb_k1_obs_true_true (θ : ℝ) {a : ℝ} (ha : a ≠ 0) (u₁ : ℝ) :
    let D := θ + 2 * u₁ + θ * u₁ ^ 2
    edgeCondProb θ a a 1 (zSymmK1 a u₁) true true true true = θ / D ∧
    edgeCondProb θ a a 1 (zSymmK1 a u₁) false true true true = u₁ / D ∧
    edgeCondProb θ a a 1 (zSymmK1 a u₁) true false true true = u₁ / D ∧
    edgeCondProb θ a a 1 (zSymmK1 a u₁) false false true true = (θ * u₁ ^ 2) / D := by
  dsimp only
  have hnorm :
      (∑ p : Bool × Bool, edgeCondWeight θ a a 1 (zSymmK1 a u₁) p.1 p.2 true true) =
        θ + 2 * u₁ + θ * u₁ ^ 2 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, edgeCondWeight, channelLikelihood,
      zSymmK1, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    field_simp [ha]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold edgeCondProb
    rw [hnorm]
    simp only [edgeCondWeight, channelLikelihood, zSymmK1, ↓reduceIte, mul_one]
  · unfold edgeCondProb
    rw [hnorm]
    simp only [edgeCondWeight, channelLikelihood, zSymmK1, Bool.false_eq_true, ite_false,
      mul_one]
    field_simp [ha]
  · unfold edgeCondProb
    rw [hnorm]
    simp only [edgeCondWeight, channelLikelihood, zSymmK1, Bool.true_eq_false, ite_false,
      mul_one]
    field_simp [ha]
  · unfold edgeCondProb
    rw [hnorm]
    simp only [edgeCondWeight, channelLikelihood, zSymmK1, ↓reduceIte]
    field_simp [ha]

/-- **Exact formulas (`\label{ota}`, lines 663–666)** for $\mu^*$ ($k = 1, a = b > 0, c = 1$)
conditioned on $\sigma_{\ell_0} = (-1, 1)$:
$(\mu^*((1, 1) \mid (-1, 1)), \mu^*((-1, 1) \mid (-1, 1)),
\mu^*((1, -1) \mid (-1, 1)), \mu^*((-1, -1) \mid (-1, 1))) =
\frac{1}{1 + 2\theta u_1 + u_1^2}(\theta u_1, 1, u_1^2, \theta u_1)$. -/
theorem edgeCondProb_k1_obs_false_true (θ : ℝ) {a : ℝ} (ha : a ≠ 0) (u₁ : ℝ) :
    let D := 1 + 2 * θ * u₁ + u₁ ^ 2
    edgeCondProb θ a a 1 (zSymmK1 a u₁) true true false true = (θ * u₁) / D ∧
    edgeCondProb θ a a 1 (zSymmK1 a u₁) false true false true = 1 / D ∧
    edgeCondProb θ a a 1 (zSymmK1 a u₁) true false false true = (u₁ ^ 2) / D ∧
    edgeCondProb θ a a 1 (zSymmK1 a u₁) false false false true = (θ * u₁) / D := by
  dsimp only
  have hnorm :
      (∑ p : Bool × Bool, edgeCondWeight θ a a 1 (zSymmK1 a u₁) p.1 p.2 false true) =
        1 + 2 * θ * u₁ + u₁ ^ 2 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, edgeCondWeight, channelLikelihood,
      zSymmK1, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    field_simp [ha]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold edgeCondProb
    rw [hnorm]
    simp only [edgeCondWeight, channelLikelihood, zSymmK1, ↓reduceIte, mul_one]
    field_simp [ha]
  · unfold edgeCondProb
    rw [hnorm]
    simp only [edgeCondWeight, channelLikelihood, zSymmK1, Bool.false_eq_true, ite_false,
      mul_one]
  · unfold edgeCondProb
    rw [hnorm]
    simp only [edgeCondWeight, channelLikelihood, zSymmK1, Bool.true_eq_false, ite_false]
    field_simp [ha]
  · unfold edgeCondProb
    rw [hnorm]
    simp only [edgeCondWeight, channelLikelihood, zSymmK1, ↓reduceIte, mul_one]
    field_simp [ha]

/-- **Erratum 1(a) counterexample (Theorem 1, line 256)**: on $\Gamma^2$ ($k = 2$) with
$\theta = 4$ ($J = \frac{1}{2}\log 4$, $\beta = 1$) and $p \equiv 0$ ($a = b = c = 1$), the
constant-ratio boundary field $h_{\mathrm{const}}(x) = \log(1, v_1(4), v_1(4))$ satisfies
(\ref{p***})–(\ref{zu}) at every $x \ne 1$ (so $\mu_{n+1} \to \mu_n$ is compatible for all
$n \ge 1$), yet fails (\ref{p***})–(\ref{zu}) at the root $1$ (so $\mu_1 \to \mu_0$ fails). -/
theorem erratum_thm1_root_compatibility :
    let J : ℝ := Real.log 4 / 2
    let p : Bool → Bool → ℝ := fun _ _ ↦ 0
    let v₁ : ℝ := k2BranchMinus 4
    let hconst : Group.InvolutionFreeProduct (Fin 3) → Bool → Bool → ℝ :=
      fun _ ε δ ↦
        match ε, δ with
        | false, false => 0
        | false, true => 0
        | true, false => Real.log v₁
        | true, true => Real.log v₁
    (∀ n : ℕ, 1 ≤ n → AreMeasuresCompatibleAt (cayleyTree_isTree 2) 1 1 J p hconst n) ∧
      ¬ AreMeasuresCompatible (cayleyTree_isTree 2) 1 1 J p hconst := by
  dsimp only
  set J : ℝ := Real.log 4 / 2
  set p : Bool → Bool → ℝ := fun _ _ ↦ 0
  set v₁ : ℝ := k2BranchMinus 4
  set hconst : Group.InvolutionFreeProduct (Fin 3) → Bool → Bool → ℝ :=
    fun _ ε δ ↦
      match ε, δ with
      | false, false => 0
      | false, true => 0
      | true, false => Real.log v₁
      | true, true => Real.log v₁
  have hθ : Real.exp (2 * J * 1) = 4 := by
    have : 2 * J * 1 = Real.log 4 := by
      dsimp [J]
      ring
    rw [this, Real.exp_log (by norm_num)]
  have habc : channelParamA 1 p = 1 ∧ channelParamB 1 p = 1 ∧ channelParamC 1 p = 1 := by
    rw [channelParamA_def, channelParamB_def, channelParamC_def]
    simp [p]
  obtain ⟨hv₁_pos, hv₁_lt_one, _, _⟩ := k2Branch_bounds (θ := 4) (by norm_num)
  have hexp : Real.exp (Real.log v₁) = v₁ := Real.exp_log hv₁_pos
  have hv₁_fix : oneDimRecursionMap 2 4 v₁ = v₁ := k2BranchMinus_fixedPoint (by norm_num)
  have hnonroot :
      ∀ x : Group.InvolutionFreeProduct (Fin 3), x ≠ 1 →
        SatisfiesCompatibilityEqAt (cayleyTree_isTree 2) 1 1 J p hconst x := by
    intro x hx
    have hcard : (directSuccessors (cayleyTree_isTree 2) 1 x).card = 2 :=
      card_directSuccessors_cayleyTree_ne_root 2 hx
    rw [satisfiesCompatibilityEqAt_def]
    dsimp only
    rw [hθ, habc.1, habc.2.1, habc.2.2]
    simp only [boundaryRatio_def, hconst, sub_zero, Real.exp_zero, hexp, one_mul, mul_one,
      Finset.prod_const, hcard]
    have hfix1 : ((1 + 4 * v₁) / (4 + v₁)) ^ 2 = v₁ := by
      rw [oneDimRecursionMap_def] at hv₁_fix
      exact hv₁_fix
    have h1 : ((4 + 1 + v₁ + 4⁻¹ * v₁) / tiDenom 4 1 v₁ v₁) ^ 2 = 1 := by
      have hD : 0 < tiDenom 4 1 v₁ v₁ := tiDenom_pos (by norm_num) zero_lt_one hv₁_pos hv₁_pos
      have hq : (4 + 1 + v₁ + 4⁻¹ * v₁) / tiDenom 4 1 v₁ v₁ = 1 := by
        rw [div_eq_one_iff_eq hD.ne', tiDenom_def]
        ring
      rw [hq, one_pow]
    have h2 : ((4⁻¹ + 1 + v₁ + 4 * v₁) / tiDenom 4 1 v₁ v₁) ^ 2 = v₁ := by
      have hD : 0 < tiDenom 4 1 v₁ v₁ := tiDenom_pos (by norm_num) zero_lt_one hv₁_pos hv₁_pos
      have hden : 0 < 4 + v₁ := by linarith
      have hq : (4⁻¹ + 1 + v₁ + 4 * v₁) / tiDenom 4 1 v₁ v₁ = (1 + 4 * v₁) / (4 + v₁) := by
        rw [div_eq_div_iff hD.ne' hden.ne', tiDenom_def]
        ring
      rw [hq, hfix1]
    have h3 : ((1 + 4⁻¹ + 4 * v₁ + v₁) / tiDenom 4 1 v₁ v₁) ^ 2 = v₁ := by
      have hD : 0 < tiDenom 4 1 v₁ v₁ := tiDenom_pos (by norm_num) zero_lt_one hv₁_pos hv₁_pos
      have hden : 0 < 4 + v₁ := by linarith
      have hq : (1 + 4⁻¹ + 4 * v₁ + v₁) / tiDenom 4 1 v₁ v₁ = (1 + 4 * v₁) / (4 + v₁) := by
        rw [div_eq_div_iff hD.ne' hden.ne', tiDenom_def]
        ring
      rw [hq, hfix1]
    exact ⟨h1.symm, h2.symm, h3.symm⟩
  refine ⟨(areMeasuresCompatible_from_one_iff (cayleyTree_isTree 2) 1 1 J p hconst).mpr hnonroot,
    ?_⟩
  intro hcompat
  have hroot := ((areMeasuresCompatible_iff (cayleyTree_isTree 2) 1 1 J p hconst).mp hcompat) 1
  have hcard : (directSuccessors (cayleyTree_isTree 2) 1 1).card = 3 :=
    card_directSuccessors_cayleyTree_root 2
  rw [satisfiesCompatibilityEqAt_def] at hroot
  dsimp only at hroot
  rw [hθ, habc.1, habc.2.1, habc.2.2] at hroot
  simp only [boundaryRatio_def, hconst, sub_zero, Real.exp_zero, hexp, one_mul, mul_one,
    Finset.prod_const, hcard] at hroot
  rcases hroot with ⟨_, h2, _⟩
  have hD : 0 < tiDenom 4 1 v₁ v₁ := tiDenom_pos (by norm_num) zero_lt_one hv₁_pos hv₁_pos
  have hden : 0 < 4 + v₁ := by linarith
  have hq : (4⁻¹ + 1 + v₁ + 4 * v₁) / tiDenom 4 1 v₁ v₁ = (1 + 4 * v₁) / (4 + v₁) := by
    rw [div_eq_div_iff hD.ne' hden.ne', tiDenom_def]
    ring
  rw [hq] at h2
  have hfix1 : ((1 + 4 * v₁) / (4 + v₁)) ^ 2 = v₁ := by
    rw [oneDimRecursionMap_def] at hv₁_fix
    exact hv₁_fix
  have hpow3 : ((1 + 4 * v₁) / (4 + v₁)) ^ 3 = v₁ * ((1 + 4 * v₁) / (4 + v₁)) := by
    rw [pow_succ', hfix1, mul_comm]
  rw [hpow3] at h2
  have hrat_eq : (1 + 4 * v₁) / (4 + v₁) = 1 := by
    have : v₁ * 1 = v₁ * ((1 + 4 * v₁) / (4 + v₁)) := by simpa using h2
    exact (mul_left_cancel₀ hv₁_pos.ne' this).symm
  rw [div_eq_one_iff_eq hden.ne'] at hrat_eq
  linarith

/-- **Erratum 1(b) counterexample (Theorem 1, lines 272–273)**: when $p(1 \mid -1) = 1$ and
$p(-1 \mid -1) = p(-1 \mid 1) = p(1 \mid 1) = 0$ at $\beta = 1$, the true coefficient $a$ of
$z_{-1, 1, y}$ is $e^1 \ne 1 = \exp(1 \cdot (p(-1 \mid 1) - p(-1 \mid -1)))$. -/
theorem erratum_thm1_channel_swap :
    let p : Bool → Bool → ℝ := fun s σ ↦ if !s && σ then 1 else 0
    channelParamA 1 p ≠ Real.exp (1 * (p true false - p false false)) := by
  dsimp only
  rw [channelParamA_def]
  simp

/-- **Erratum 2 counterexample (Theorem 2, line 440)**: for $k = 2$, at the closed endpoints
$\theta = 3 = \frac{2+1}{2-1}$ and $\theta = \frac{1}{3} = \frac{2-1}{2+1}$, the union
$I_1 \cup I_2 \cup I_3$ contains only the single fixed point $(1, 1, 1)$, not three fixed points. -/
theorem erratum_thm2_closed_endpoints :
    ∀ θ ∈ ({3, (1 : ℝ) / 3} : Set ℝ),
      ∀ t ∈ invariantPlane1 ∪ invariantPlane2 ∪ invariantPlane3,
        tiRecursionOp 2 θ t = t ↔ t = (1, 1, 1) := by
  rintro θ (rfl | hmem) t ht
  · have h3_le : (3 : ℝ) ≤ ((2 : ℕ) + 1) / ((2 : ℕ) - 1) := by norm_num
    have h3_ge : ((2 : ℕ) - 1) / ((2 : ℕ) + 1) ≤ (3 : ℝ) := by norm_num
    rcases ht with (ht1 | ht2) | ht3
    · exact (fixedPoints_invariantPlane1 (le_refl 2) (by norm_num)).1 h3_le t ht1
    · exact (fixedPoints_invariantPlane2 (le_refl 2) (by norm_num)).1 h3_ge t ht2
    · exact fixedPoints_invariantPlane3 (le_refl 2) (by norm_num) ht3
  · have hθ : θ = 1 / 3 := Set.mem_singleton_iff.mp hmem
    subst hθ
    have h13_le : ((1 : ℝ) / 3) ≤ ((2 : ℕ) + 1) / ((2 : ℕ) - 1) := by norm_num
    have h13_ge : ((2 : ℕ) - 1) / ((2 : ℕ) + 1) ≤ ((1 : ℝ) / 3) := by norm_num
    rcases ht with (ht1 | ht2) | ht3
    · exact (fixedPoints_invariantPlane1 (le_refl 2) (by norm_num)).1 h13_le t ht1
    · exact (fixedPoints_invariantPlane2 (le_refl 2) (by norm_num)).1 h13_ge t ht2
    · exact fixedPoints_invariantPlane3 (le_refl 2) (by norm_num) ht3

/-- **Erratum 3(a) counterexample (Subsection 5.1, lines 658–661)**: at
$\theta = 2, a = 1$ ($u_1 = 1$), $\mu^*((1, -1) \mid (1, 1)) = \frac{1}{6} \ne \frac{1}{3} =
\frac{\theta}{2\theta + u_1 + u_1^2}$. -/
theorem erratum_sec5_edge_posterior_ona :
    edgeCondProb 2 1 1 1 (zSymmK1 1 1) true false true true ≠
      2 / (2 * 2 + 1 + 1 ^ 2) := by
  have h := (edgeCondProb_k1_obs_true_true 2 one_ne_zero 1).2.2.1
  rw [h]
  norm_num

/-- **Erratum 3(b) counterexample (Subsection 5.1, lines 663–666)**: at
$\theta = 2, a = 1$ ($u_1 = 1$), $\mu^*((-1, 1) \mid (-1, 1)) = \frac{1}{6} \ne \frac{1}{3} =
\frac{\theta}{\theta + (1 + \theta)u_1 + u_1^2}$. -/
theorem erratum_sec5_edge_posterior_ota :
    edgeCondProb 2 1 1 1 (zSymmK1 1 1) false true false true ≠
      2 / (2 + (1 + 2) * 1 + 1 ^ 2) := by
  have h := (edgeCondProb_k1_obs_false_true 2 one_ne_zero 1).2.1
  rw [h]
  norm_num

end EdgePosteriorsAndErrata

end Papers.arxiv_2504_13927
