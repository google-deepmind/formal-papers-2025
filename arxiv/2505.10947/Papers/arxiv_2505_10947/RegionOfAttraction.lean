module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kehan Long, Jorge Cortés, Nikolay Atanasov,
   "Certifying Stability of Reinforcement Learning Policies using Generalized Lyapunov
   Functions", arXiv:2505.10947 (v4), https://arxiv.org/abs/2505.10947. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Papers.arxiv_2505_10947.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Region of Attraction Certification via Generalized Lyapunov Functions

This module formalizes the region-of-attraction inner-approximation theory, formal verification
criterion, training stability loss characterization, and a concrete two-dimensional non-monotonic
witness from Section 6 and Appendix E of *Certifying Stability of Reinforcement Learning Policies
using Generalized Lyapunov Functions* (`arXiv:2505.10947v4`).

Unlike classical one-step Lyapunov decrease, the generalized $M$-step weighted residual inequality
$F(x) \le 0$ does not render the sublevel set $\mathcal{S} = \{x \mid V(x) \le \rho\}$ forward
invariant: trajectories starting in $\mathcal{S}$ may temporarily exit $\mathcal{S}$ at
intermediate steps before returning at a strictly smaller sublevel value within at most $M$ steps.
We formalize two sharp sufficient regimes certifying $\mathcal{S} \subseteq \mathcal{R}$ and
discrete-time asymptotic stability relative to $\mathcal{S}$:

1. **Compact / bounded sublevel set regime**: when $\mathcal{S}$ is compact (or bounded in a
   proper normed space with continuous $V$) and $g$ is continuous at the origin with $g(0) = 0$,
   return times $0 = k_0 < k_1 < \dots$ with $k_{j+1} - k_j \le M$ remain in $\mathcal{S}$ with
   exponentially decaying Lyapunov values $V(g^{k_j}(x_0)) \le (1 - \bar{\alpha})^j V(x_0)$,
   driving $g^{k_j}(x_0) \to 0$ by compactness and $g^k(x_0) \to 0$ by continuity of $g$ at $0$.
2. **Radially unbounded uniform-weight regime**: when $V$ is continuous and coercive (`cocompact`
   limit $+\infty$) and the weights satisfy $\sigma_i(x) \ge \underline{\sigma} > 0$ on
   $\mathcal{S}$, every intermediate iterate satisfies
   $V(g^{i+1}(y)) \le \frac{M(1 - \bar{\alpha})}{\underline{\sigma}} V(y)$, yielding both
   attractivity $\mathcal{S} \subseteq \mathcal{R}$ and Lyapunov stability without requiring
   continuity of $g$.
3. **Formal verification condition and stability loss**: the verifier disjunction on a compact
   domain $\mathcal{X}$ certifies $\{x \in \mathcal{X} \mid V(x) < \rho\} \subseteq \mathcal{R}$,
   and vanishing of the ReLU-based training stability loss across a box domain
   $\mathcal{X} = [x_{\mathrm{lo}}, x_{\mathrm{up}}]$ is equivalent to the verifier condition.
4. **Non-vacuity witness**: a two-dimensional linear map with non-monotonic Euclidean norm
   trajectory ($V(g(0, 1)) = 4 > 1 = V(0, 1)$) that fails to admit $V(x) = \|x\|^2$ as a classical
   Lyapunov function yet satisfies every hypothesis of both generalized sublevel-set theorems with
   horizon $M = 2$, weights $(1/5, 9/5)$, and decay rate $\bar{\alpha} = 3/8$.

## Main declarations

- `sublevelSet_subset_discreteBasin_of_isCompact`
- `sublevelSet_subset_discreteBasin_of_isBounded`
- `isDiscreteLocallyAsymptoticallyStable_of_isCompact_sublevelSet`
- `isDiscreteGloballyAsymptoticallyStableIn_sublevelSet_of_isCompact`
- `sublevelSet_subset_discreteBasin_of_radiallyUnbounded_uniformWeight`
- `isDiscreteLocallyAsymptoticallyStable_of_radiallyUnbounded_uniformWeight`
- `isDiscreteGloballyAsymptoticallyStableIn_sublevelSet_of_radiallyUnbounded_uniformWeight`
- `verifierCondition`
- `strictSublevel_inter_subset_discreteBasin_of_verifierCondition`
- `isDiscreteGloballyAsymptoticallyStableIn_of_verifierCondition`
- `boxViolationPenalty`
- `stabilityLoss`
- `forall_stabilityLoss_eq_zero_iff_verifierCondition`
- `nonMonotonicTwoStepMap`
- `not_isLyapunovFunction_nonMonotonicTwoStepMap`
- `isGeneralizedLyapunovFunction_nonMonotonicTwoStepMap`
- `nonMonotonicTwoStepMap_sublevel_certification`

## Source correspondence

Compiled source `main.tex` (`arXiv:2505.10947v4`):
- Definition 6.1: reused canonical `Dynamics.discreteBasin`
  (`PaperLib.Dynamics.FixedPoint.MonotoneMap.OrthantOrder`).
- Theorem 6.2 (Eqs. (17a)–(17c), Eq. (18)): `sublevelSet_subset_discreteBasin_of_isCompact`,
  `sublevelSet_subset_discreteBasin_of_isBounded`,
  `isDiscreteLocallyAsymptoticallyStable_of_isCompact_sublevelSet`,
  `isDiscreteGloballyAsymptoticallyStableIn_sublevelSet_of_isCompact`.
- Appendix E (Eqs. (56)–(62)):
  `sublevelSet_subset_discreteBasin_of_radiallyUnbounded_uniformWeight`,
  `isDiscreteLocallyAsymptoticallyStable_of_radiallyUnbounded_uniformWeight`,
  `isDiscreteGloballyAsymptoticallyStableIn_sublevelSet_of_radiallyUnbounded_uniformWeight`.
- Eqs. (19), (20): `verifierCondition`,
  `strictSublevel_inter_subset_discreteBasin_of_verifierCondition`,
  `isDiscreteGloballyAsymptoticallyStableIn_of_verifierCondition`, `boxViolationPenalty`,
  `stabilityLoss`, `forall_stabilityLoss_eq_zero_iff_verifierCondition`.

## Formalization Notes

In Theorem 6.2 and Appendix E, an unbounded sublevel set
$\mathcal{S} = \{x \mid V(x) \le \rho\}$ of a positive-definite function whose values decay toward
$0$ at infinity can fail $\mathcal{S} \subseteq \mathcal{R}$ even when $F(x) \le 0$ holds with
uniform positive weights; compactness/boundedness of $\mathcal{S}$ or radial unboundedness of $V$
repairs both attractivity and Lyapunov stability. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_10947

open Filter Topology PaperLib

/-! ### Multi-step return-time and compactness helpers -/

section Helpers

private lemma continuousAt_iterate_zero {E : Type*} [TopologicalSpace E] [Zero E]
    {g : E → E} (hg0 : g 0 = 0) (hg_cont : ContinuousAt g 0) (k : ℕ) :
    ContinuousAt (g^[k]) 0 := by
  induction k with
  | zero => exact continuousAt_id
  | succ k ih =>
    rw [Function.iterate_succ']
    have hk0 : g^[k] 0 = 0 := iterate_zero_of_map_zero hg0 k
    have hg_at : ContinuousAt g (g^[k] 0) := hk0.symm ▸ hg_cont
    exact hg_at.comp ih

private lemma exists_radius_iterate_norm_lt {E : Type*} [NormedAddCommGroup E]
    {g : E → E} (hg0 : g 0 = 0) (hg_cont : ContinuousAt g 0) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ y : E, ‖y‖ < r → ∀ d ≤ M, ‖g^[d] y‖ < ε := by
  have hev : ∀ᶠ y in 𝓝 (0 : E), ∀ d : Fin (M + 1), ‖g^[d.1] y‖ < ε := by
    rw [Filter.eventually_all]
    intro d
    have hcont : ContinuousAt (fun y : E ↦ ‖g^[d.1] y‖) 0 :=
      (continuousAt_iterate_zero hg0 hg_cont d.1).norm
    have h0 : ‖g^[d.1] (0 : E)‖ < ε := by
      simpa [iterate_zero_of_map_zero hg0 d.1] using hε
    exact hcont.eventually (gt_mem_nhds h0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨r, hr, fun y hy d hd ↦ ?_⟩
  have hdist : dist y 0 < r := by simpa [dist_zero_right] using hy
  exact hball hdist ⟨d, Nat.lt_succ_of_le hd⟩

private lemma exists_pos_lt_norm_of_isCompact {E : Type*} [NormedAddCommGroup E]
    {K : Set E} (hK : IsCompact K) {V : E → ℝ} (hV_cont : ContinuousOn V K)
    (hV_pos : ∀ x ∈ K, x ≠ 0 → 0 < V x) {ε : ℝ} (hε : 0 < ε) :
    ∃ m > (0 : ℝ), ∀ x ∈ K, V x < m → ‖x‖ < ε := by
  let A : Set E := K ∩ (Metric.ball (0 : E) ε)ᶜ
  have hA_compact : IsCompact A := hK.inter_right Metric.isOpen_ball.isClosed_compl
  by_cases hAne : A.Nonempty
  · obtain ⟨z, hzA, hzmin⟩ :=
      hA_compact.exists_isMinOn hAne (hV_cont.mono Set.inter_subset_left)
    have hz0 : z ≠ 0 := by
      intro h0
      subst h0
      exact hzA.2 (Metric.mem_ball_self hε)
    refine ⟨V z, hV_pos z hzA.1 hz0, fun x hxK hVx ↦ ?_⟩
    by_contra hx
    have hxA : x ∈ A := ⟨hxK, by simpa [Metric.mem_ball, dist_zero_right] using hx⟩
    exact not_le_of_gt hVx (hzmin hxA)
  · refine ⟨1, zero_lt_one, fun x hxK _ ↦ ?_⟩
    by_contra hx
    exact hAne ⟨x, hxK, by simpa [Metric.mem_ball, dist_zero_right] using hx⟩

private lemma nonneg_of_zero_and_pos {E : Type*} [Zero E] {K : Set E} {V : E → ℝ}
    (hV0 : V 0 = 0) (hV_pos : ∀ x ∈ K, x ≠ 0 → 0 < V x) {x : E} (hx : x ∈ K) :
    0 ≤ V x := by
  by_cases hx0 : x = 0
  · subst hx0; exact le_of_eq hV0.symm
  · exact (hV_pos x hx hx0).le

private lemma exists_min_step_le {E : Type*} {g : E → E} {M : ℕ} (hM : 0 < M)
    {σ : E → Fin M → ℝ} {V : E → ℝ} {αbar : ℝ} {y : E}
    (hσ_nn : ∀ i : Fin M, 0 ≤ σ y i) (hσ_sum : (M : ℝ) ≤ ∑ i : Fin M, σ y i)
    (hV_nn : ∀ i : Fin M, 0 ≤ V (g^[i.1 + 1] y))
    (hres : generalizedResidual g M σ V αbar y ≤ 0) :
    ∃ i : Fin M, V (g^[i.1 + 1] y) ≤ (1 - αbar) * V y := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_min_image Finset.univ (fun i : Fin M ↦ V (g^[i.1 + 1] y)) hne
  refine ⟨i₀, ?_⟩
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hres' : (∑ i : Fin M, σ y i * V (g^[i.1 + 1] y)) / (M : ℝ) ≤ (1 - αbar) * V y := by
    have h := hres
    rw [generalizedResidual_apply] at h
    linarith
  have hsum_le : ∑ i : Fin M, σ y i * V (g^[i.1 + 1] y) ≤ (M : ℝ) * ((1 - αbar) * V y) := by
    rw [div_le_iff₀ hMpos] at hres'
    linarith
  have hlow : (M : ℝ) * V (g^[i₀.1 + 1] y) ≤ ∑ i : Fin M, σ y i * V (g^[i.1 + 1] y) := by
    calc
      (M : ℝ) * V (g^[i₀.1 + 1] y)
          ≤ (∑ i : Fin M, σ y i) * V (g^[i₀.1 + 1] y) :=
            mul_le_mul_of_nonneg_right hσ_sum (hV_nn i₀)
      _ = ∑ i : Fin M, σ y i * V (g^[i₀.1 + 1] y) := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin M, σ y i * V (g^[i.1 + 1] y) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ i)) (hσ_nn i)
  exact le_of_mul_le_mul_left (hlow.trans hsum_le) hMpos

private lemma exists_return_times {E : Type*} {g : E → E} {K : Set E} {M : ℕ} (hM : 0 < M)
    {V : E → ℝ} {q : ℝ}
    (hstep : ∀ y ∈ K, ∃ i : Fin M, g^[i.1 + 1] y ∈ K ∧ V (g^[i.1 + 1] y) ≤ q * V y)
    (hq_nn : 0 ≤ q) {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ τ : ℕ → ℕ,
      τ 0 = 0 ∧
      (∀ j : ℕ, τ j < τ (j + 1) ∧ τ (j + 1) ≤ τ j + M) ∧
      (∀ j : ℕ, g^[τ j] x₀ ∈ K ∧ V (g^[τ j] x₀) ≤ q ^ j * V x₀) := by
  classical
  let nextIdx : E → Fin M := fun y ↦
    if hy : y ∈ K then (hstep y hy).choose else ⟨0, hM⟩
  let τ : ℕ → ℕ := Nat.rec 0 (fun j t ↦ t + (nextIdx (g^[t] x₀)).1 + 1)
  have hτ_succ : ∀ j : ℕ, τ (j + 1) = τ j + (nextIdx (g^[τ j] x₀)).1 + 1 := fun _ ↦ rfl
  refine ⟨τ, rfl, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [hτ_succ]
    have hlt : (nextIdx (g^[τ j] x₀)).1 < M := (nextIdx (g^[τ j] x₀)).2
    omega
  · induction j with
    | zero =>
      change g^[0] x₀ ∈ K ∧ V (g^[0] x₀) ≤ q ^ 0 * V x₀
      simpa using hx₀
    | succ j ih =>
      have hspec :
          g^[(nextIdx (g^[τ j] x₀)).1 + 1] (g^[τ j] x₀) ∈ K ∧
            V (g^[(nextIdx (g^[τ j] x₀)).1 + 1] (g^[τ j] x₀)) ≤ q * V (g^[τ j] x₀) := by
        dsimp [nextIdx]
        split_ifs with h
        · exact (hstep (g^[τ j] x₀) ih.1).choose_spec
        · exact absurd ih.1 h
      have hit :
          g^[τ (j + 1)] x₀ = g^[(nextIdx (g^[τ j] x₀)).1 + 1] (g^[τ j] x₀) := by
        rw [hτ_succ, Nat.add_assoc, add_comm (τ j), Function.iterate_add_apply]
      rw [hit]
      refine ⟨hspec.1, ?_⟩
      calc
        V (g^[(nextIdx (g^[τ j] x₀)).1 + 1] (g^[τ j] x₀))
            ≤ q * V (g^[τ j] x₀) := hspec.2
        _ ≤ q * (q ^ j * V x₀) := mul_le_mul_of_nonneg_left ih.2 hq_nn
        _ = q ^ (j + 1) * V x₀ := by rw [pow_succ', mul_assoc]

private lemma return_times_properties {M : ℕ} {τ : ℕ → ℕ}
    (h0 : τ 0 = 0) (hstep : ∀ j : ℕ, τ j < τ (j + 1) ∧ τ (j + 1) ≤ τ j + M) :
    StrictMono τ ∧ (∀ j : ℕ, τ j ≤ j * M) ∧
      (∀ k : ℕ, ∃ j : ℕ, τ j ≤ k ∧ k < τ (j + 1)) := by
  have hmono : StrictMono τ := strictMono_nat_of_lt_succ fun j ↦ (hstep j).1
  have hub : ∀ j : ℕ, τ j ≤ j * M := by
    intro j
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      calc
        τ (j + 1) ≤ τ j + M := (hstep j).2
        _ ≤ j * M + M := Nat.add_le_add_right ih M
        _ = (j + 1) * M := by ring
  refine ⟨hmono, hub, fun k ↦ ?_⟩
  induction k with
  | zero =>
    have h1 := (hstep 0).1
    exact ⟨0, by omega, by omega⟩
  | succ k ih =>
    obtain ⟨j, hle, hlt⟩ := ih
    by_cases hk : k + 1 < τ (j + 1)
    · exact ⟨j, Nat.le_succ_of_le hle, hk⟩
    · have hnext := (hstep (j + 1)).1
      exact ⟨j + 1, by omega, by omega⟩

private lemma subset_discreteBasin_of_isCompact_step {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {K : Set E} {M : ℕ} {V : E → ℝ} {αbar : ℝ}
    (hK : IsCompact K) (hg0 : g 0 = 0) (hg_cont : ContinuousAt g 0)
    (hV_cont : ContinuousOn V K) (hV_pos : ∀ x ∈ K, x ≠ 0 → 0 < V x)
    (hM : 0 < M) (hα : αbar ∈ Set.Ioo (0 : ℝ) 1)
    (hstep : ∀ y ∈ K, ∃ i : Fin M, g^[i.1 + 1] y ∈ K ∧ V (g^[i.1 + 1] y) ≤ (1 - αbar) * V y) :
    K ⊆ Dynamics.discreteBasin g 0 := by
  intro x₀ hx₀
  rw [Dynamics.discreteBasin_def, Set.mem_ofPred_eq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr, hr_iter⟩ := exists_radius_iterate_norm_lt hg0 hg_cont M hε
  obtain ⟨m, hm, hm_norm⟩ := exists_pos_lt_norm_of_isCompact hK hV_cont hV_pos hr
  have hq0 : 0 ≤ 1 - αbar := sub_nonneg.mpr hα.2.le
  have hq1 : 1 - αbar < 1 := sub_lt_self 1 hα.1
  obtain ⟨τ, hτ0, hτstep, hτval⟩ := exists_return_times hM hstep hq0 hx₀
  obtain ⟨hmono, _, hcov⟩ := return_times_properties hτ0 hτstep
  have hpow : Tendsto (fun j : ℕ ↦ (1 - αbar) ^ j * V x₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (V x₀)
  have hev : ∀ᶠ j : ℕ in atTop, (1 - αbar) ^ j * V x₀ < m :=
    hpow.eventually (gt_mem_nhds hm)
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp hev
  refine ⟨τ J, fun k hk ↦ ?_⟩
  obtain ⟨j, hle, hlt⟩ := hcov k
  have hJj : J ≤ j := by
    have hlt_τ : τ J < τ (j + 1) := lt_of_le_of_lt hk hlt
    exact Nat.lt_succ_iff.mp (hmono.lt_iff_lt.mp hlt_τ)
  have hVj : V (g^[τ j] x₀) < m := lt_of_le_of_lt (hτval j).2 (hJ j hJj)
  have hnorm_j : ‖g^[τ j] x₀‖ < r := hm_norm (g^[τ j] x₀) (hτval j).1 hVj
  have hd_le : k - τ j ≤ M := by
    have h1 := (hτstep j).2
    omega
  have hk_eq : g^[k] x₀ = g^[k - τ j] (g^[τ j] x₀) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  rw [dist_zero_right, hk_eq]
  exact hr_iter (g^[τ j] x₀) hnorm_j (k - τ j) hd_le

end Helpers

/-! ### Compact and bounded sublevel-set stability certification -/

section CompactSublevel

/-- If the sublevel set $\mathcal{S} = \{x \mid V(x) \le \rho\}$ is compact, $g(0) = 0$, $g$ is
continuous at $0$, $V$ is continuous and positive definite on $\mathcal{S}$, the weights satisfy
$\sigma_i(x) \ge 0$ and $\sum_i \sigma_i(x) \ge M$, the $M$-step lookahead values of $V$ are
non-negative on $\mathcal{S}$, and the generalized residual satisfies $F(x) \le 0$ on
$\mathcal{S}$, then every trajectory starting in $\mathcal{S}$ converges to the origin. -/
theorem sublevelSet_subset_discreteBasin_of_isCompact
    {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {V : E → ℝ} {ρ : ℝ} {M : ℕ} {σ : E → Fin M → ℝ} {αbar : ℝ}
    (hg0 : g 0 = 0) (hg_cont : ContinuousAt g 0)
    (hS_compact : IsCompact (sublevelSet V ρ))
    (hV_cont : ContinuousOn V (sublevelSet V ρ))
    (hV0 : V 0 = 0) (hV_pos : ∀ x ∈ sublevelSet V ρ, x ≠ 0 → 0 < V x)
    (hM : 0 < M) (hα : αbar ∈ Set.Ioo (0 : ℝ) 1)
    (hσ : ∀ x ∈ sublevelSet V ρ, (∀ i : Fin M, 0 ≤ σ x i) ∧ (M : ℝ) ≤ ∑ i : Fin M, σ x i)
    (hV_step_nonneg : ∀ x ∈ sublevelSet V ρ, ∀ i : Fin M, 0 ≤ V (g^[i.1 + 1] x))
    (hres : ∀ x ∈ sublevelSet V ρ, generalizedResidual g M σ V αbar x ≤ 0) :
    sublevelSet V ρ ⊆ Dynamics.discreteBasin g 0 := by
  refine subset_discreteBasin_of_isCompact_step hS_compact hg0 hg_cont hV_cont hV_pos
    hM hα fun y hy ↦ ?_
  obtain ⟨i₀, hi₀⟩ := exists_min_step_le hM (hσ y hy).1 (hσ y hy).2
    (hV_step_nonneg y hy) (hres y hy)
  have hVy_nn : 0 ≤ V y := nonneg_of_zero_and_pos hV0 hV_pos hy
  refine ⟨i₀, ?_, hi₀⟩
  rw [mem_sublevelSet_iff] at hy ⊢
  have hle_Vy : (1 - αbar) * V y ≤ V y := by nlinarith [hα.1]
  exact hi₀.trans (hle_Vy.trans hy)

/-- In a proper normed space, a bounded sublevel set $\mathcal{S} = \{x \mid V(x) \le \rho\}$ of a
continuous function $V$ is compact and hence contained in the region of attraction under the
generalized multi-step residual condition. -/
theorem sublevelSet_subset_discreteBasin_of_isBounded
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {g : E → E} {V : E → ℝ} {ρ : ℝ} {M : ℕ} {σ : E → Fin M → ℝ} {αbar : ℝ}
    (hg0 : g 0 = 0) (hg_cont : ContinuousAt g 0)
    (hS_bdd : Bornology.IsBounded (sublevelSet V ρ))
    (hV_cont : Continuous V)
    (hV0 : V 0 = 0) (hV_pos : ∀ x ∈ sublevelSet V ρ, x ≠ 0 → 0 < V x)
    (hM : 0 < M) (hα : αbar ∈ Set.Ioo (0 : ℝ) 1)
    (hσ : ∀ x ∈ sublevelSet V ρ, (∀ i : Fin M, 0 ≤ σ x i) ∧ (M : ℝ) ≤ ∑ i : Fin M, σ x i)
    (hV_step_nonneg : ∀ x ∈ sublevelSet V ρ, ∀ i : Fin M, 0 ≤ V (g^[i.1 + 1] x))
    (hres : ∀ x ∈ sublevelSet V ρ, generalizedResidual g M σ V αbar x ≤ 0) :
    sublevelSet V ρ ⊆ Dynamics.discreteBasin g 0 := by
  have hclosed : IsClosed (sublevelSet V ρ) := by
    rw [sublevelSet_def]
    exact isClosed_Iic.preimage hV_cont
  have hcompact : IsCompact (sublevelSet V ρ) :=
    Metric.isCompact_of_isClosed_isBounded hclosed hS_bdd
  exact sublevelSet_subset_discreteBasin_of_isCompact hg0 hg_cont hcompact
    hV_cont.continuousOn hV0 hV_pos hM hα hσ hV_step_nonneg hres

/-- When $\rho > 0$ and $V$ is also continuous at $0$, the compact sublevel-set generalized
residual condition implies unrestricted discrete-time local asymptotic stability of the origin. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_isCompact_sublevelSet
    {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {V : E → ℝ} {ρ : ℝ} {M : ℕ} {σ : E → Fin M → ℝ} {αbar : ℝ}
    (hg0 : g 0 = 0) (hg_cont : ContinuousAt g 0)
    (hS_compact : IsCompact (sublevelSet V ρ))
    (hV_cont : ContinuousOn V (sublevelSet V ρ)) (hV_cont0 : ContinuousAt V 0)
    (hV0 : V 0 = 0) (hV_pos : ∀ x ∈ sublevelSet V ρ, x ≠ 0 → 0 < V x)
    (hρ : 0 < ρ) (hM : 0 < M) (hα : αbar ∈ Set.Ioo (0 : ℝ) 1)
    (hσ : ∀ x ∈ sublevelSet V ρ, (∀ i : Fin M, 0 ≤ σ x i) ∧ (M : ℝ) ≤ ∑ i : Fin M, σ x i)
    (hV_step_nonneg : ∀ x ∈ sublevelSet V ρ, ∀ i : Fin M, 0 ≤ V (g^[i.1 + 1] x))
    (hres : ∀ x ∈ sublevelSet V ρ, generalizedResidual g M σ V αbar x ≤ 0) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable g 0 := by
  have hstep : ∀ y ∈ sublevelSet V ρ,
      ∃ i : Fin M, g^[i.1 + 1] y ∈ sublevelSet V ρ ∧ V (g^[i.1 + 1] y) ≤ (1 - αbar) * V y := by
    intro y hy
    obtain ⟨i₀, hi₀⟩ := exists_min_step_le hM (hσ y hy).1 (hσ y hy).2
      (hV_step_nonneg y hy) (hres y hy)
    have hVy_nn : 0 ≤ V y := nonneg_of_zero_and_pos hV0 hV_pos hy
    refine ⟨i₀, ?_, hi₀⟩
    rw [mem_sublevelSet_iff] at hy ⊢
    have hle_Vy : (1 - αbar) * V y ≤ V y := by nlinarith [hα.1]
    exact hi₀.trans (hle_Vy.trans hy)
  have hroa := sublevelSet_subset_discreteBasin_of_isCompact hg0 hg_cont hS_compact
    hV_cont hV0 hV_pos hM hα hσ hV_step_nonneg hres
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_norm]
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨r, hr, hr_iter⟩ := exists_radius_iterate_norm_lt hg0 hg_cont M hε
    obtain ⟨m, hm, hm_norm⟩ := exists_pos_lt_norm_of_isCompact hS_compact hV_cont hV_pos hr
    have hc : 0 < min ρ m := lt_min hρ hm
    have hev : ∀ᶠ x : E in 𝓝 0, V x < min ρ m :=
      hV_cont0.eventually (gt_mem_nhds (hV0.symm ▸ hc))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ, hδ, fun x hx k ↦ ?_⟩
    have hdist : dist x 0 < δ := by simpa [sub_zero, dist_zero_right] using hx
    have hVx_lt : V x < min ρ m := hball hdist
    have hxS : x ∈ sublevelSet V ρ := mem_sublevelSet_iff.mpr (le_of_lt (lt_of_lt_of_le hVx_lt
      (min_le_left _ _)))
    have hVx_m : V x < m := lt_of_lt_of_le hVx_lt (min_le_right _ _)
    have hq0 : 0 ≤ 1 - αbar := sub_nonneg.mpr hα.2.le
    have hq1 : 1 - αbar ≤ 1 := sub_le_self 1 hα.1.le
    obtain ⟨τ, hτ0, hτstep, hτval⟩ := exists_return_times hM hstep hq0 hxS
    obtain ⟨_, _, hcov⟩ := return_times_properties hτ0 hτstep
    obtain ⟨j, hle, hlt⟩ := hcov k
    have hVx_nn : 0 ≤ V x := nonneg_of_zero_and_pos hV0 hV_pos hxS
    have hpow_le : (1 - αbar) ^ j * V x ≤ V x := by
      calc
        (1 - αbar) ^ j * V x ≤ 1 * V x :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1) hVx_nn
        _ = V x := one_mul _
    have hVj_m : V (g^[τ j] x) < m := lt_of_le_of_lt ((hτval j).2.trans hpow_le) hVx_m
    have hnorm_j : ‖g^[τ j] x‖ < r := hm_norm (g^[τ j] x) (hτval j).1 hVj_m
    have hd_le : k - τ j ≤ M := by
      have h1 := (hτstep j).2
      omega
    have hk_eq : g^[k] x = g^[k - τ j] (g^[τ j] x) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
    simpa only [sub_zero, hk_eq] using hr_iter (g^[τ j] x) hnorm_j (k - τ j) hd_le
  · have hev : ∀ᶠ x : E in 𝓝 0, V x < ρ :=
      hV_cont0.eventually (gt_mem_nhds (hV0.symm ▸ hρ))
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ₀, hδ₀, fun x hx ↦ ?_⟩
    have hdist : dist x 0 < δ₀ := by simpa [sub_zero, dist_zero_right] using hx
    have hxS : x ∈ sublevelSet V ρ := mem_sublevelSet_iff.mpr (hball hdist).le
    have hlim : Tendsto (fun k : ℕ ↦ g^[k] x) atTop (𝓝 0) := by
      have h := hroa hxS
      rwa [Dynamics.discreteBasin_def] at h
    simpa [sub_zero] using hlim.norm

/-- When $\rho > 0$ and $V$ is continuous at $0$, the compact sublevel-set generalized residual
condition implies global discrete-time asymptotic stability of the origin relative to
$\mathcal{S} = \{x \mid V(x) \le \rho\}$. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_sublevelSet_of_isCompact
    {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {V : E → ℝ} {ρ : ℝ} {M : ℕ} {σ : E → Fin M → ℝ} {αbar : ℝ}
    (hg0 : g 0 = 0) (hg_cont : ContinuousAt g 0)
    (hS_compact : IsCompact (sublevelSet V ρ))
    (hV_cont : ContinuousOn V (sublevelSet V ρ)) (hV_cont0 : ContinuousAt V 0)
    (hV0 : V 0 = 0) (hV_pos : ∀ x ∈ sublevelSet V ρ, x ≠ 0 → 0 < V x)
    (hρ : 0 < ρ) (hM : 0 < M) (hα : αbar ∈ Set.Ioo (0 : ℝ) 1)
    (hσ : ∀ x ∈ sublevelSet V ρ, (∀ i : Fin M, 0 ≤ σ x i) ∧ (M : ℝ) ≤ ∑ i : Fin M, σ x i)
    (hV_step_nonneg : ∀ x ∈ sublevelSet V ρ, ∀ i : Fin M, 0 ≤ V (g^[i.1 + 1] x))
    (hres : ∀ x ∈ sublevelSet V ρ, generalizedResidual g M σ V αbar x ≤ 0) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn g (sublevelSet V ρ) 0 := by
  have hloc := isDiscreteLocallyAsymptoticallyStable_of_isCompact_sublevelSet hg0 hg_cont
    hS_compact hV_cont hV_cont0 hV0 hV_pos hρ hM hα hσ hV_step_nonneg hres
  have hroa := sublevelSet_subset_discreteBasin_of_isCompact hg0 hg_cont hS_compact
    hV_cont hV0 hV_pos hM hα hσ hV_step_nonneg hres
  rw [Dynamics.isDiscreteGloballyAsymptoticallyStableIn_def]
  exact ⟨hloc.isDiscreteLyapunovStable.isDiscreteLyapunovStableIn (sublevelSet V ρ),
    fun x hx ↦ by have h := hroa hx; rwa [Dynamics.discreteBasin_def] at h⟩

end CompactSublevel

/-! ### Radially unbounded uniform-weight sublevel-set certification -/

section RadiallyUnboundedUniformWeight

private lemma isCompact_sublevelSet_of_cocompact {E : Type*} [TopologicalSpace E]
    {V : E → ℝ} (hV_cont : Continuous V) (hV_rad : Tendsto V (cocompact E) atTop) (c : ℝ) :
    IsCompact (sublevelSet V c) := by
  have hcocomp : {x : E | c + 1 ≤ V x} ∈ cocompact E :=
    Filter.tendsto_atTop.mp hV_rad (c + 1)
  obtain ⟨K, hK, hKc⟩ := Filter.mem_cocompact.mp hcocomp
  have hclosed : IsClosed (sublevelSet V c) := by
    rw [sublevelSet_def]
    exact isClosed_Iic.preimage hV_cont
  refine hK.of_isClosed_subset hclosed fun x hx ↦ ?_
  rw [mem_sublevelSet_iff] at hx
  by_contra hxK
  have hge : c + 1 ≤ V x := hKc hxK
  linarith

private lemma exists_pos_lt_norm_of_cocompact {E : Type*} [NormedAddCommGroup E]
    {V : E → ℝ} (hV_cont : Continuous V) (hV_pos : ∀ x : E, x ≠ 0 → 0 < V x)
    (hV_rad : Tendsto V (cocompact E) atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ m > (0 : ℝ), ∀ x : E, V x < m → ‖x‖ < ε := by
  have hK : IsCompact (sublevelSet V 1) := isCompact_sublevelSet_of_cocompact hV_cont hV_rad 1
  obtain ⟨m₁, hm₁, hm₁_norm⟩ := exists_pos_lt_norm_of_isCompact hK hV_cont.continuousOn
    (fun x _ hx0 ↦ hV_pos x hx0) hε
  refine ⟨min 1 m₁, lt_min zero_lt_one hm₁, fun x hVx ↦ ?_⟩
  have hx1 : x ∈ sublevelSet V 1 :=
    mem_sublevelSet_iff.mpr (lt_of_lt_of_le hVx (min_le_left _ _)).le
  exact hm₁_norm x hx1 (lt_of_lt_of_le hVx (min_le_right _ _))

private lemma step_bound_of_uniformWeight {E : Type*} [Zero E]
    {g : E → E} {V : E → ℝ} {M : ℕ} {σ : E → Fin M → ℝ} {αbar σMin : ℝ}
    (hV0 : V 0 = 0) (hV_pos : ∀ x : E, x ≠ 0 → 0 < V x) (hσMin : 0 < σMin)
    {y : E} (hσ_low : ∀ i : Fin M, σMin ≤ σ y i)
    (hres : generalizedResidual g M σ V αbar y ≤ 0) (i : Fin M) :
    V (g^[i.1 + 1] y) ≤ ((M : ℝ) * (1 - αbar) / σMin) * V y := by
  have hV_nn : ∀ z : E, 0 ≤ V z :=
    fun z ↦ nonneg_of_zero_and_pos hV0 (fun w _ hw ↦ hV_pos w hw) (Set.mem_univ z)
  by_cases hM0 : M = 0
  · subst hM0; exact Fin.elim0 i
  · have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
    have hres' : (∑ j : Fin M, σ y j * V (g^[j.1 + 1] y)) / (M : ℝ) ≤ (1 - αbar) * V y := by
      have h := hres
      rw [generalizedResidual_apply] at h
      linarith
    have hsum_le : ∑ j : Fin M, σ y j * V (g^[j.1 + 1] y) ≤ (M : ℝ) * (1 - αbar) * V y := by
      rw [div_le_iff₀ hMpos] at hres'
      linarith
    have hsingle : σMin * V (g^[i.1 + 1] y) ≤ ∑ j : Fin M, σ y j * V (g^[j.1 + 1] y) := by
      calc
        σMin * V (g^[i.1 + 1] y)
            ≤ σ y i * V (g^[i.1 + 1] y) :=
              mul_le_mul_of_nonneg_right (hσ_low i) (hV_nn (g^[i.1 + 1] y))
        _ ≤ ∑ j : Fin M, σ y j * V (g^[j.1 + 1] y) :=
              Finset.single_le_sum
                (fun j _ ↦ mul_nonneg (hσMin.le.trans (hσ_low j)) (hV_nn (g^[j.1 + 1] y)))
                (Finset.mem_univ i)
    have hmul : σMin * V (g^[i.1 + 1] y) ≤ (M : ℝ) * (1 - αbar) * V y :=
      hsingle.trans hsum_le
    rw [div_mul_eq_mul_div, le_div_iff₀ hσMin]
    linarith

/-- Under radial unboundedness (`Tendsto V (cocompact E) atTop`) and a uniform positive lower bound
$\sigma_i(x) \ge \underline{\sigma} > 0$ on the weights over
$\mathcal{S} = \{x \mid V(x) \le \rho\}$, every trajectory starting in $\mathcal{S}$ converges to
the origin without requiring continuity of $g$. -/
theorem sublevelSet_subset_discreteBasin_of_radiallyUnbounded_uniformWeight
    {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {V : E → ℝ} {ρ : ℝ} {M : ℕ} {σ : E → Fin M → ℝ} {αbar σMin : ℝ}
    (hg0 : g 0 = 0) (hV_cont : Continuous V)
    (hV0 : V 0 = 0) (hV_pos : ∀ x : E, x ≠ 0 → 0 < V x)
    (hV_rad : Tendsto V (cocompact E) atTop)
    (hM : 0 < M) (hα : αbar ∈ Set.Ioo (0 : ℝ) 1) (hσMin : 0 < σMin)
    (hσ : ∀ x ∈ sublevelSet V ρ, (∀ i : Fin M, σMin ≤ σ x i) ∧ (M : ℝ) ≤ ∑ i : Fin M, σ x i)
    (hres : ∀ x ∈ sublevelSet V ρ, generalizedResidual g M σ V αbar x ≤ 0) :
    sublevelSet V ρ ⊆ Dynamics.discreteBasin g 0 := by
  have hV_nn : ∀ z : E, 0 ≤ V z :=
    fun z ↦ nonneg_of_zero_and_pos hV0 (fun w _ hw ↦ hV_pos w hw) (Set.mem_univ z)
  have hstep : ∀ y ∈ sublevelSet V ρ,
      ∃ i : Fin M, g^[i.1 + 1] y ∈ sublevelSet V ρ ∧ V (g^[i.1 + 1] y) ≤ (1 - αbar) * V y := by
    intro y hy
    obtain ⟨i₀, hi₀⟩ := exists_min_step_le hM
      (fun i ↦ hσMin.le.trans ((hσ y hy).1 i)) (hσ y hy).2
      (fun i ↦ hV_nn _) (hres y hy)
    refine ⟨i₀, ?_, hi₀⟩
    rw [mem_sublevelSet_iff] at hy ⊢
    have hVy_nn : 0 ≤ V y := hV_nn y
    have hle_Vy : (1 - αbar) * V y ≤ V y := by nlinarith [hα.1]
    exact hi₀.trans (hle_Vy.trans hy)
  intro x₀ hx₀
  by_cases hx0 : x₀ = 0
  · subst hx0
    exact Dynamics.mem_discreteBasin_of_isFixedPt hg0
  · rw [Dynamics.discreteBasin_def, Set.mem_ofPred_eq, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm, hm_norm⟩ := exists_pos_lt_norm_of_cocompact hV_cont hV_pos hV_rad hε
    have hq0 : 0 ≤ 1 - αbar := sub_nonneg.mpr hα.2.le
    have hq1 : 1 - αbar < 1 := sub_lt_self 1 hα.1
    obtain ⟨τ, hτ0, hτstep, hτval⟩ := exists_return_times hM hstep hq0 hx₀
    obtain ⟨_, hub, hcov⟩ := return_times_properties hτ0 hτstep
    let c : ℝ := (M : ℝ) * (1 - αbar) / σMin
    have hc_pos : 0 < c :=
      div_pos (mul_pos (Nat.cast_pos.mpr hM) (sub_pos.mpr hα.2)) hσMin
    have hpow : Tendsto (fun j : ℕ ↦ c * ((1 - αbar) ^ j * V x₀)) atTop (𝓝 0) := by
      simpa using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (V x₀)).const_mul c
    obtain ⟨J, hJ⟩ :=
      Filter.eventually_atTop.mp (hpow.eventually (gt_mem_nhds hm))
    refine ⟨J * M + 1, fun k hk ↦ ?_⟩
    obtain ⟨j, hle, hlt⟩ := hcov (k - 1)
    have hk_pos : 1 ≤ k := by omega
    have hlt_k : τ j < k := by omega
    have hle_k : k ≤ τ (j + 1) := by omega
    have hJM_lt : J * M < (j + 1) * M :=
      lt_of_le_of_lt (by omega : J * M ≤ k - 1) (lt_of_lt_of_le hlt (hub (j + 1)))
    have hJj : J ≤ j := Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_right hM).mp hJM_lt)
    let i : Fin M := ⟨k - τ j - 1, by
      have h1 := (hτstep j).2
      omega⟩
    have hk_eq : g^[k] x₀ = g^[i.1 + 1] (g^[τ j] x₀) := by
      have hadd : (i.1 + 1) + τ j = k := by
        dsimp [i]
        omega
      rw [← hadd, Function.iterate_add_apply]
    have hVk : V (g^[k] x₀) < m := by
      rw [hk_eq]
      calc
        V (g^[i.1 + 1] (g^[τ j] x₀))
            ≤ c * V (g^[τ j] x₀) :=
              step_bound_of_uniformWeight hV0 hV_pos hσMin
                ((hσ _ (hτval j).1).1) (hres _ (hτval j).1) i
        _ ≤ c * ((1 - αbar) ^ j * V x₀) :=
              mul_le_mul_of_nonneg_left (hτval j).2 hc_pos.le
        _ < m := hJ j hJj
    rw [dist_zero_right]
    exact hm_norm (g^[k] x₀) hVk

/-- Under radial unboundedness of $V$, $\rho > 0$, and a uniform positive lower bound
$\sigma_i(x) \ge \underline{\sigma} > 0$ on $\mathcal{S} = \{x \mid V(x) \le \rho\}$, the origin is
locally asymptotically stable without requiring continuity of $g$. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_radiallyUnbounded_uniformWeight
    {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {V : E → ℝ} {ρ : ℝ} {M : ℕ} {σ : E → Fin M → ℝ} {αbar σMin : ℝ}
    (hg0 : g 0 = 0) (hV_cont : Continuous V)
    (hV0 : V 0 = 0) (hV_pos : ∀ x : E, x ≠ 0 → 0 < V x)
    (hV_rad : Tendsto V (cocompact E) atTop)
    (hρ : 0 < ρ) (hM : 0 < M) (hα : αbar ∈ Set.Ioo (0 : ℝ) 1) (hσMin : 0 < σMin)
    (hσ : ∀ x ∈ sublevelSet V ρ, (∀ i : Fin M, σMin ≤ σ x i) ∧ (M : ℝ) ≤ ∑ i : Fin M, σ x i)
    (hres : ∀ x ∈ sublevelSet V ρ, generalizedResidual g M σ V αbar x ≤ 0) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable g 0 := by
  have hV_nn : ∀ z : E, 0 ≤ V z :=
    fun z ↦ nonneg_of_zero_and_pos hV0 (fun w _ hw ↦ hV_pos w hw) (Set.mem_univ z)
  have hstep : ∀ y ∈ sublevelSet V ρ,
      ∃ i : Fin M, g^[i.1 + 1] y ∈ sublevelSet V ρ ∧ V (g^[i.1 + 1] y) ≤ (1 - αbar) * V y := by
    intro y hy
    obtain ⟨i₀, hi₀⟩ := exists_min_step_le hM
      (fun i ↦ hσMin.le.trans ((hσ y hy).1 i)) (hσ y hy).2
      (fun i ↦ hV_nn _) (hres y hy)
    refine ⟨i₀, ?_, hi₀⟩
    rw [mem_sublevelSet_iff] at hy ⊢
    have hVy_nn : 0 ≤ V y := hV_nn y
    have hle_Vy : (1 - αbar) * V y ≤ V y := by nlinarith [hα.1]
    exact hi₀.trans (hle_Vy.trans hy)
  have hroa := sublevelSet_subset_discreteBasin_of_radiallyUnbounded_uniformWeight
    hg0 hV_cont hV0 hV_pos hV_rad hM hα hσMin hσ hres
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_norm]
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨m, hm, hm_norm⟩ := exists_pos_lt_norm_of_cocompact hV_cont hV_pos hV_rad hε
    let c : ℝ := max 1 ((M : ℝ) * (1 - αbar) / σMin)
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hthresh : 0 < min ρ (m / c) := lt_min hρ (div_pos hm hc_pos)
    have hev : ∀ᶠ x : E in 𝓝 0, V x < min ρ (m / c) :=
      hV_cont.continuousAt.eventually (gt_mem_nhds (hV0.symm ▸ hthresh))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ, hδ, fun x hx k ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0
      simpa [iterate_zero_of_map_zero hg0 k] using hε
    · have hdist : dist x 0 < δ := by simpa [sub_zero, dist_zero_right] using hx
      have hVx_lt : V x < min ρ (m / c) := hball hdist
      have hxS : x ∈ sublevelSet V ρ :=
        mem_sublevelSet_iff.mpr (lt_of_lt_of_le hVx_lt (min_le_left _ _)).le
      have hVx_mc : V x < m / c := lt_of_lt_of_le hVx_lt (min_le_right _ _)
      have hcVx : c * V x < m := by
        rw [lt_div_iff₀ hc_pos] at hVx_mc
        linarith
      by_cases hk0 : k = 0
      · subst hk0
        have hV0_lt : V x < m :=
          lt_of_le_of_lt (le_mul_of_one_le_left (hV_nn x) (le_max_left _ _)) hcVx
        simpa [sub_zero] using hm_norm x hV0_lt
      · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hq0 : 0 ≤ 1 - αbar := sub_nonneg.mpr hα.2.le
        have hq1 : 1 - αbar ≤ 1 := sub_le_self 1 hα.1.le
        obtain ⟨τ, hτ0, hτstep, hτval⟩ := exists_return_times hM hstep hq0 hxS
        obtain ⟨_, _, hcov⟩ := return_times_properties hτ0 hτstep
        obtain ⟨j, hle, hlt⟩ := hcov (k - 1)
        let i : Fin M := ⟨k - τ j - 1, by
          have h1 := (hτstep j).2
          omega⟩
        have hk_eq : g^[k] x = g^[i.1 + 1] (g^[τ j] x) := by
          have hadd : (i.1 + 1) + τ j = k := by
            dsimp [i]
            omega
          rw [← hadd, Function.iterate_add_apply]
        have hpow_le : (1 - αbar) ^ j * V x ≤ V x := by
          calc
            (1 - αbar) ^ j * V x ≤ 1 * V x :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1) (hV_nn x)
            _ = V x := one_mul _
        have hVk : V (g^[k] x) < m := by
          rw [hk_eq]
          calc
            V (g^[i.1 + 1] (g^[τ j] x))
                ≤ ((M : ℝ) * (1 - αbar) / σMin) * V (g^[τ j] x) :=
                  step_bound_of_uniformWeight hV0 hV_pos hσMin
                    ((hσ _ (hτval j).1).1) (hres _ (hτval j).1) i
            _ ≤ c * V (g^[τ j] x) :=
                  mul_le_mul_of_nonneg_right (le_max_right _ _) (hV_nn _)
            _ ≤ c * V x :=
                  mul_le_mul_of_nonneg_left ((hτval j).2.trans hpow_le) hc_pos.le
            _ < m := hcVx
        simpa [sub_zero] using hm_norm (g^[k] x) hVk
  · have hev : ∀ᶠ x : E in 𝓝 0, V x < ρ :=
      hV_cont.continuousAt.eventually (gt_mem_nhds (hV0.symm ▸ hρ))
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ₀, hδ₀, fun x hx ↦ ?_⟩
    have hdist : dist x 0 < δ₀ := by simpa [sub_zero, dist_zero_right] using hx
    have hxS : x ∈ sublevelSet V ρ := mem_sublevelSet_iff.mpr (hball hdist).le
    have hlim : Tendsto (fun k : ℕ ↦ g^[k] x) atTop (𝓝 0) := by
      have h := hroa hxS
      rwa [Dynamics.discreteBasin_def] at h
    simpa [sub_zero] using hlim.norm

/-- Under radial unboundedness (`Tendsto V (cocompact E) atTop`), $\rho > 0$, and uniform positive
weight lower bound $\sigma_i(x) \ge \underline{\sigma} > 0$ on
$\mathcal{S} = \{x \mid V(x) \le \rho\}$, the origin is globally asymptotically stable relative to
$\mathcal{S}$ without requiring continuity of $g$. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_sublevelSet_of_radiallyUnbounded_uniformWeight
    {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {V : E → ℝ} {ρ : ℝ} {M : ℕ} {σ : E → Fin M → ℝ} {αbar σMin : ℝ}
    (hg0 : g 0 = 0) (hV_cont : Continuous V)
    (hV0 : V 0 = 0) (hV_pos : ∀ x : E, x ≠ 0 → 0 < V x)
    (hV_rad : Tendsto V (cocompact E) atTop)
    (hρ : 0 < ρ) (hM : 0 < M) (hα : αbar ∈ Set.Ioo (0 : ℝ) 1) (hσMin : 0 < σMin)
    (hσ : ∀ x ∈ sublevelSet V ρ, (∀ i : Fin M, σMin ≤ σ x i) ∧ (M : ℝ) ≤ ∑ i : Fin M, σ x i)
    (hres : ∀ x ∈ sublevelSet V ρ, generalizedResidual g M σ V αbar x ≤ 0) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn g (sublevelSet V ρ) 0 := by
  have hloc := isDiscreteLocallyAsymptoticallyStable_of_radiallyUnbounded_uniformWeight
    hg0 hV_cont hV0 hV_pos hV_rad hρ hM hα hσMin hσ hres
  have hroa := sublevelSet_subset_discreteBasin_of_radiallyUnbounded_uniformWeight
    hg0 hV_cont hV0 hV_pos hV_rad hM hα hσMin hσ hres
  rw [Dynamics.isDiscreteGloballyAsymptoticallyStableIn_def]
  exact ⟨hloc.isDiscreteLyapunovStable.isDiscreteLyapunovStableIn (sublevelSet V ρ),
    fun x hx ↦ by have h := hroa hx; rwa [Dynamics.discreteBasin_def] at h⟩

end RadiallyUnboundedUniformWeight

/-! ### Formal verification condition and training stability loss -/

section VerificationAndLoss

/-- Formal verification condition on a domain `X`: every state `x ∈ X` either satisfies the
generalized $M$-step decrease inequality with all $M$ forward steps remaining in `X`, or lies
outside the strict $\rho$-sublevel region (`ρ ≤ V x`). -/
def verifierCondition {E : Type*} (g : E → E) (X : Set E) (M : ℕ) (σ : E → Fin M → ℝ)
    (V : E → ℝ) (αbar ρ : ℝ) : Prop :=
  ∀ x ∈ X,
    (generalizedResidual g M σ V αbar x ≤ 0 ∧ ∀ i : Fin M, g^[i.1 + 1] x ∈ X) ∨ ρ ≤ V x

/-- Definitional unfolding of `verifierCondition`. -/
theorem verifierCondition_def {E : Type*} (g : E → E) (X : Set E) (M : ℕ) (σ : E → Fin M → ℝ)
    (V : E → ℝ) (αbar ρ : ℝ) :
    verifierCondition g X M σ V αbar ρ =
      (∀ x ∈ X,
        (generalizedResidual g M σ V αbar x ≤ 0 ∧ ∀ i : Fin M, g^[i.1 + 1] x ∈ X) ∨ ρ ≤ V x) := by
  rfl

@[simp]
theorem verifierCondition_iff {E : Type*} {g : E → E} {X : Set E} {M : ℕ} {σ : E → Fin M → ℝ}
    {V : E → ℝ} {αbar ρ : ℝ} :
    verifierCondition g X M σ V αbar ρ ↔
      ∀ x ∈ X,
        (generalizedResidual g M σ V αbar x ≤ 0 ∧ ∀ i : Fin M, g^[i.1 + 1] x ∈ X) ∨ ρ ≤ V x := by
  exact Iff.rfl

/-- If `X` is compact, `g 0 = 0`, `g` is continuous at `0`, `V` is continuous and positive definite
on `X`, the weights satisfy `0 ≤ σ x i` and `M ≤ ∑ i, σ x i` on `X`, and `verifierCondition` holds
on `X`, then `{x ∈ X | V x < ρ}` is contained in the region of attraction of `0`. -/
theorem strictSublevel_inter_subset_discreteBasin_of_verifierCondition
    {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {X : Set E} {M : ℕ} {σ : E → Fin M → ℝ} {V : E → ℝ} {αbar ρ : ℝ}
    (hX_compact : IsCompact X) (hg0 : g 0 = 0) (hg_cont : ContinuousAt g 0)
    (hV_cont : ContinuousOn V X) (hV0 : V 0 = 0) (hV_pos : ∀ x ∈ X, x ≠ 0 → 0 < V x)
    (hM : 0 < M) (hα : αbar ∈ Set.Ioo (0 : ℝ) 1)
    (hσ : ∀ x ∈ X, (∀ i : Fin M, 0 ≤ σ x i) ∧ (M : ℝ) ≤ ∑ i : Fin M, σ x i)
    (hver : verifierCondition g X M σ V αbar ρ) :
    {x ∈ X | V x < ρ} ⊆ Dynamics.discreteBasin g 0 := by
  intro x₀ hx₀
  let K₀ : Set E := X ∩ V ⁻¹' Set.Iic (V x₀)
  have hK₀_closed : IsClosed K₀ :=
    hV_cont.preimage_isClosed_of_isClosed hX_compact.isClosed isClosed_Iic
  have hK₀_compact : IsCompact K₀ :=
    hX_compact.of_isClosed_subset hK₀_closed Set.inter_subset_left
  have hV_nn_X : ∀ z ∈ X, 0 ≤ V z := fun _ hz ↦ nonneg_of_zero_and_pos hV0 hV_pos hz
  have hstep : ∀ y ∈ K₀,
      ∃ i : Fin M, g^[i.1 + 1] y ∈ K₀ ∧ V (g^[i.1 + 1] y) ≤ (1 - αbar) * V y := by
    intro y hy
    have hy_lt : V y < ρ := lt_of_le_of_lt hy.2 hx₀.2
    have hleft : generalizedResidual g M σ V αbar y ≤ 0 ∧ ∀ i : Fin M, g^[i.1 + 1] y ∈ X := by
      rcases hver y hy.1 with h | hge
      · exact h
      · exact absurd hy_lt (not_lt.mpr hge)
    obtain ⟨i₀, hi₀⟩ := exists_min_step_le hM (hσ y hy.1).1 (hσ y hy.1).2
      (fun i ↦ hV_nn_X _ (hleft.2 i)) hleft.1
    refine ⟨i₀, ⟨hleft.2 i₀, ?_⟩, hi₀⟩
    have hVy_nn : 0 ≤ V y := hV_nn_X y hy.1
    have hle_Vy : (1 - αbar) * V y ≤ V y := by nlinarith [hα.1]
    exact hi₀.trans (hle_Vy.trans hy.2)
  have hsub := subset_discreteBasin_of_isCompact_step hK₀_compact hg0 hg_cont
    (hV_cont.mono Set.inter_subset_left) (fun z hz ↦ hV_pos z hz.1) hM hα hstep
  exact hsub ⟨hx₀.1, le_rfl⟩

/-- When `X` is a compact neighborhood of `0` and `0 < ρ`, `verifierCondition` certifies global
asymptotic stability of `0` relative to `{x ∈ X | V x < ρ}`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_of_verifierCondition
    {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {X : Set E} {M : ℕ} {σ : E → Fin M → ℝ} {V : E → ℝ} {αbar ρ : ℝ}
    (hX_compact : IsCompact X) (hX_nhds : X ∈ 𝓝 (0 : E))
    (hg0 : g 0 = 0) (hg_cont : ContinuousAt g 0)
    (hV_cont : ContinuousOn V X) (hV0 : V 0 = 0) (hV_pos : ∀ x ∈ X, x ≠ 0 → 0 < V x)
    (hρ : 0 < ρ) (hM : 0 < M) (hα : αbar ∈ Set.Ioo (0 : ℝ) 1)
    (hσ : ∀ x ∈ X, (∀ i : Fin M, 0 ≤ σ x i) ∧ (M : ℝ) ≤ ∑ i : Fin M, σ x i)
    (hver : verifierCondition g X M σ V αbar ρ) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn g {x ∈ X | V x < ρ} 0 := by
  have hroa := strictSublevel_inter_subset_discreteBasin_of_verifierCondition
    hX_compact hg0 hg_cont hV_cont hV0 hV_pos hM hα hσ hver
  have hV_cont0 : ContinuousAt V 0 := hV_cont.continuousAt hX_nhds
  have hV_nn_X : ∀ z ∈ X, 0 ≤ V z := fun _ hz ↦ nonneg_of_zero_and_pos hV0 hV_pos hz
  rw [Dynamics.isDiscreteGloballyAsymptoticallyStableIn_iff_norm]
  refine ⟨fun ε hε ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨r, hr, hr_iter⟩ := exists_radius_iterate_norm_lt hg0 hg_cont M hε
    obtain ⟨m, hm, hm_norm⟩ := exists_pos_lt_norm_of_isCompact hX_compact hV_cont hV_pos hr
    have hc : 0 < min ρ m := lt_min hρ hm
    have hev : ∀ᶠ x : E in 𝓝 0, x ∈ X ∧ V x < min ρ m :=
      Filter.eventually_and.mpr ⟨hX_nhds, hV_cont0.eventually (gt_mem_nhds (hV0.symm ▸ hc))⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ, hδ, fun x hxS hx k ↦ ?_⟩
    have hdist : dist x 0 < δ := by simpa [sub_zero, dist_zero_right] using hx
    have hVx_lt : V x < min ρ m := (hball hdist).2
    have hVx_m : V x < m := lt_of_lt_of_le hVx_lt (min_le_right _ _)
    let K₀ : Set E := X ∩ V ⁻¹' Set.Iic (V x)
    have hstep : ∀ y ∈ K₀,
        ∃ i : Fin M, g^[i.1 + 1] y ∈ K₀ ∧ V (g^[i.1 + 1] y) ≤ (1 - αbar) * V y := by
      intro y hy
      have hy_lt : V y < ρ := lt_of_le_of_lt hy.2 hxS.2
      have hleft : generalizedResidual g M σ V αbar y ≤ 0 ∧ ∀ i : Fin M, g^[i.1 + 1] y ∈ X := by
        rcases hver y hy.1 with h | hge
        · exact h
        · exact absurd hy_lt (not_lt.mpr hge)
      obtain ⟨i₀, hi₀⟩ := exists_min_step_le hM (hσ y hy.1).1 (hσ y hy.1).2
        (fun i ↦ hV_nn_X _ (hleft.2 i)) hleft.1
      refine ⟨i₀, ⟨hleft.2 i₀, ?_⟩, hi₀⟩
      have hVy_nn : 0 ≤ V y := hV_nn_X y hy.1
      have hle_Vy : (1 - αbar) * V y ≤ V y := by nlinarith [hα.1]
      exact hi₀.trans (hle_Vy.trans hy.2)
    have hq0 : 0 ≤ 1 - αbar := sub_nonneg.mpr hα.2.le
    have hq1 : 1 - αbar ≤ 1 := sub_le_self 1 hα.1.le
    obtain ⟨τ, hτ0, hτstep, hτval⟩ :=
      exists_return_times hM hstep hq0 (⟨hxS.1, le_rfl⟩ : x ∈ K₀)
    obtain ⟨_, _, hcov⟩ := return_times_properties hτ0 hτstep
    obtain ⟨j, hle, _⟩ := hcov k
    have hpow_le : (1 - αbar) ^ j * V x ≤ V x := by
      calc
        (1 - αbar) ^ j * V x ≤ 1 * V x :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1) (hV_nn_X x hxS.1)
        _ = V x := one_mul _
    have hVj_m : V (g^[τ j] x) < m := lt_of_le_of_lt ((hτval j).2.trans hpow_le) hVx_m
    have hnorm_j : ‖g^[τ j] x‖ < r := hm_norm (g^[τ j] x) (hτval j).1.1 hVj_m
    have hd_le : k - τ j ≤ M := by
      have h1 := (hτstep j).2
      omega
    have hk_eq : g^[k] x = g^[k - τ j] (g^[τ j] x) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
    simpa only [sub_zero, hk_eq] using hr_iter (g^[τ j] x) hnorm_j (k - τ j) hd_le
  · have hlim : Tendsto (fun k : ℕ ↦ g^[k] x) atTop (𝓝 0) := by
      have h := hroa hx
      rwa [Dynamics.discreteBasin_def] at h
    simpa [sub_zero] using hlim.norm

/-- Multi-step $\ell_1$ box-domain violation penalty
$\mathcal{H}(x) = \sum_{i=1}^M \|\max(g^i(x) - x_{\mathrm{up}}, 0)
+ \max(x_{\mathrm{lo}} - g^i(x), 0)\|_1$ on `ι → ℝ`. -/
noncomputable def boxViolationPenalty {ι : Type*} [Fintype ι]
    (g : (ι → ℝ) → (ι → ℝ)) (x_lo x_up : ι → ℝ) (M : ℕ) (x : ι → ℝ) : ℝ :=
  ∑ i : Fin M, ∑ j : ι,
    |max (g^[i.1 + 1] x j - x_up j) 0 + max (x_lo j - g^[i.1 + 1] x j) 0|

/-- Definitional unfolding of `boxViolationPenalty`. -/
theorem boxViolationPenalty_def {ι : Type*} [Fintype ι]
    (g : (ι → ℝ) → (ι → ℝ)) (x_lo x_up : ι → ℝ) (M : ℕ) :
    boxViolationPenalty g x_lo x_up M =
      fun x ↦ ∑ i : Fin M, ∑ j : ι,
        |max (g^[i.1 + 1] x j - x_up j) 0 + max (x_lo j - g^[i.1 + 1] x j) 0| := by
  rfl

@[simp]
theorem boxViolationPenalty_apply {ι : Type*} [Fintype ι]
    (g : (ι → ℝ) → (ι → ℝ)) (x_lo x_up : ι → ℝ) (M : ℕ) (x : ι → ℝ) :
    boxViolationPenalty g x_lo x_up M x =
      ∑ i : Fin M, ∑ j : ι,
        |max (g^[i.1 + 1] x j - x_up j) 0 + max (x_lo j - g^[i.1 + 1] x j) 0| := by
  rfl

/-- The box-violation penalty is always non-negative. -/
theorem boxViolationPenalty_nonneg {ι : Type*} [Fintype ι]
    (g : (ι → ℝ) → (ι → ℝ)) (x_lo x_up : ι → ℝ) (M : ℕ) (x : ι → ℝ) :
    0 ≤ boxViolationPenalty g x_lo x_up M x := by
  rw [boxViolationPenalty_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The box-violation penalty vanishes at `x` if and only if all $M$ forward iterates remain in the
box `Set.Icc x_lo x_up`. -/
theorem boxViolationPenalty_eq_zero_iff {ι : Type*} [Fintype ι]
    {g : (ι → ℝ) → (ι → ℝ)} {x_lo x_up : ι → ℝ} {M : ℕ} {x : ι → ℝ} :
    boxViolationPenalty g x_lo x_up M x = 0 ↔
      ∀ i : Fin M, g^[i.1 + 1] x ∈ Set.Icc x_lo x_up := by
  rw [boxViolationPenalty_apply]
  constructor
  · intro h i
    have hi : ∑ j : ι,
        |max (g^[i.1 + 1] x j - x_up j) 0 + max (x_lo j - g^[i.1 + 1] x j) 0| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp h i (Finset.mem_univ i)
    refine Set.mem_Icc.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · have hj : |max (g^[i.1 + 1] x j - x_up j) 0 + max (x_lo j - g^[i.1 + 1] x j) 0| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hi j (Finset.mem_univ j)
      rw [abs_eq_zero] at hj
      have h1 : 0 ≤ max (g^[i.1 + 1] x j - x_up j) 0 := le_max_right _ _
      have h2 : x_lo j - g^[i.1 + 1] x j ≤ max (x_lo j - g^[i.1 + 1] x j) 0 := le_max_left _ _
      linarith
    · have hj : |max (g^[i.1 + 1] x j - x_up j) 0 + max (x_lo j - g^[i.1 + 1] x j) 0| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hi j (Finset.mem_univ j)
      rw [abs_eq_zero] at hj
      have h1 : g^[i.1 + 1] x j - x_up j ≤ max (g^[i.1 + 1] x j - x_up j) 0 := le_max_left _ _
      have h2 : 0 ≤ max (x_lo j - g^[i.1 + 1] x j) 0 := le_max_right _ _
      linarith
  · intro h
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    obtain ⟨hlo, hup⟩ := Set.mem_Icc.mp (h i)
    rw [max_eq_right (sub_nonpos.mpr (hup j)), max_eq_right (sub_nonpos.mpr (hlo j)),
      add_zero, abs_zero]

/-- ReLU-based training stability loss
$\mathcal{L}_{\mathrm{stab}}(x) = \max(\min(\max(F(x), 0) + c_0 \mathcal{H}(x), \rho - V(x)), 0)$
penalizing residual and box-domain violations inside the $\rho$-sublevel set. -/
noncomputable def stabilityLoss {ι : Type*} [Fintype ι]
    (g : (ι → ℝ) → (ι → ℝ)) (x_lo x_up : ι → ℝ) (M : ℕ) (σ : (ι → ℝ) → Fin M → ℝ)
    (V : (ι → ℝ) → ℝ) (αbar ρ c₀ : ℝ) (x : ι → ℝ) : ℝ :=
  max (min (max (generalizedResidual g M σ V αbar x) 0 +
    c₀ * boxViolationPenalty g x_lo x_up M x) (ρ - V x)) 0

/-- Definitional unfolding of `stabilityLoss`. -/
theorem stabilityLoss_def {ι : Type*} [Fintype ι]
    (g : (ι → ℝ) → (ι → ℝ)) (x_lo x_up : ι → ℝ) (M : ℕ) (σ : (ι → ℝ) → Fin M → ℝ)
    (V : (ι → ℝ) → ℝ) (αbar ρ c₀ : ℝ) :
    stabilityLoss g x_lo x_up M σ V αbar ρ c₀ =
      fun x ↦ max (min (max (generalizedResidual g M σ V αbar x) 0 +
        c₀ * boxViolationPenalty g x_lo x_up M x) (ρ - V x)) 0 := by
  rfl

@[simp]
theorem stabilityLoss_apply {ι : Type*} [Fintype ι]
    (g : (ι → ℝ) → (ι → ℝ)) (x_lo x_up : ι → ℝ) (M : ℕ) (σ : (ι → ℝ) → Fin M → ℝ)
    (V : (ι → ℝ) → ℝ) (αbar ρ c₀ : ℝ) (x : ι → ℝ) :
    stabilityLoss g x_lo x_up M σ V αbar ρ c₀ x =
      max (min (max (generalizedResidual g M σ V αbar x) 0 +
        c₀ * boxViolationPenalty g x_lo x_up M x) (ρ - V x)) 0 := by
  rfl

/-- The training stability loss is non-negative at every state. -/
theorem stabilityLoss_nonneg {ι : Type*} [Fintype ι]
    (g : (ι → ℝ) → (ι → ℝ)) (x_lo x_up : ι → ℝ) (M : ℕ) (σ : (ι → ℝ) → Fin M → ℝ)
    (V : (ι → ℝ) → ℝ) (αbar ρ c₀ : ℝ) (x : ι → ℝ) :
    0 ≤ stabilityLoss g x_lo x_up M σ V αbar ρ c₀ x := by
  rw [stabilityLoss_apply]
  exact le_max_right _ _

/-- For `0 < c₀`, vanishing of `stabilityLoss` across the box domain `Set.Icc x_lo x_up` is
equivalent to `verifierCondition` on `Set.Icc x_lo x_up`. -/
theorem forall_stabilityLoss_eq_zero_iff_verifierCondition {ι : Type*} [Fintype ι]
    {g : (ι → ℝ) → (ι → ℝ)} {x_lo x_up : ι → ℝ} {M : ℕ} {σ : (ι → ℝ) → Fin M → ℝ}
    {V : (ι → ℝ) → ℝ} {αbar ρ c₀ : ℝ} (hc₀ : 0 < c₀) :
    (∀ x ∈ Set.Icc x_lo x_up, stabilityLoss g x_lo x_up M σ V αbar ρ c₀ x = 0) ↔
      verifierCondition g (Set.Icc x_lo x_up) M σ V αbar ρ := by
  rw [verifierCondition_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [stabilityLoss_apply, max_eq_right_iff, min_le_iff, sub_nonpos,
    ← boxViolationPenalty_eq_zero_iff]
  refine or_congr ?_ Iff.rfl
  have hH_nn : 0 ≤ boxViolationPenalty g x_lo x_up M x :=
    boxViolationPenalty_nonneg g x_lo x_up M x
  have hF_nn : 0 ≤ max (generalizedResidual g M σ V αbar x) 0 := le_max_right _ _
  constructor
  · intro hle
    have hcH : 0 ≤ c₀ * boxViolationPenalty g x_lo x_up M x := mul_nonneg hc₀.le hH_nn
    have hF0 : max (generalizedResidual g M σ V αbar x) 0 ≤ 0 := by linarith
    have hcH0 : c₀ * boxViolationPenalty g x_lo x_up M x = 0 := by linarith
    refine ⟨(le_max_left _ _).trans hF0, ?_⟩
    exact (mul_eq_zero.mp hcH0).resolve_left hc₀.ne'
  · rintro ⟨hF, hH⟩
    rw [max_eq_right hF, hH, mul_zero, add_zero]

end VerificationAndLoss

/-! ### Genuine two-dimensional non-monotonic witness -/

section NonVacuityWitness

/-- Two-dimensional linear discrete-time map $(x_0, x_1) \mapsto (2 x_1, \frac{1}{4} x_0)$ on
`EuclideanSpace ℝ (Fin 2)` whose Euclidean norm squared increases on the first step from $(0, 1)$
yet contracts every two steps. -/
noncomputable def nonMonotonicTwoStepMap (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * x.ofLp 1, (1 / 4 : ℝ) * x.ofLp 0]

/-- Definitional unfolding of `nonMonotonicTwoStepMap`. -/
theorem nonMonotonicTwoStepMap_def :
    nonMonotonicTwoStepMap =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![2 * x.ofLp 1, (1 / 4 : ℝ) * x.ofLp 0] := by
  rfl

@[simp]
theorem nonMonotonicTwoStepMap_apply (x : EuclideanSpace ℝ (Fin 2)) :
    nonMonotonicTwoStepMap x =
      WithLp.toLp 2 ![2 * x.ofLp 1, (1 / 4 : ℝ) * x.ofLp 0] := by
  rfl

private lemma norm_sq_euclidean_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_nonMonotonicTwoStepMap_one (x : EuclideanSpace ℝ (Fin 2)) :
    ‖nonMonotonicTwoStepMap x‖ ^ 2 =
      4 * (x.ofLp 1) ^ 2 + (1 / 16 : ℝ) * (x.ofLp 0) ^ 2 := by
  rw [norm_sq_euclidean_fin2, nonMonotonicTwoStepMap_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  generalize x.ofLp 0 = a, x.ofLp 1 = b
  ring

private lemma norm_sq_nonMonotonicTwoStepMap_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖nonMonotonicTwoStepMap (nonMonotonicTwoStepMap x)‖ ^ 2 =
      (1 / 4 : ℝ) * (x.ofLp 0) ^ 2 + (1 / 4 : ℝ) * (x.ofLp 1) ^ 2 := by
  rw [norm_sq_nonMonotonicTwoStepMap_one, nonMonotonicTwoStepMap_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  generalize x.ofLp 0 = a, x.ofLp 1 = b
  ring

private lemma weighted_sum_nonMonotonicTwoStepMap (x : EuclideanSpace ℝ (Fin 2)) :
    (∑ i : Fin 2,
        ![(1 / 5 : ℝ), 9 / 5] i * ‖nonMonotonicTwoStepMap^[i.1 + 1] x‖ ^ 2) / ((2 : ℕ) : ℝ) =
      (37 / 160 : ℝ) * (x.ofLp 0) ^ 2 + (5 / 8 : ℝ) * (x.ofLp 1) ^ 2 := by
  rw [Fin.sum_univ_two, Nat.cast_ofNat]
  have h0 : ![(1 / 5 : ℝ), 9 / 5] 0 * ‖nonMonotonicTwoStepMap^[(0 : Fin 2).1 + 1] x‖ ^ 2 =
      (1 / 5 : ℝ) * (4 * (x.ofLp 1) ^ 2 + (1 / 16 : ℝ) * (x.ofLp 0) ^ 2) := by
    rw [Fin.val_zero, Nat.zero_add, Function.iterate_one, norm_sq_nonMonotonicTwoStepMap_one]
    simp
  have h1 : ![(1 / 5 : ℝ), 9 / 5] 1 * ‖nonMonotonicTwoStepMap^[(1 : Fin 2).1 + 1] x‖ ^ 2 =
      (9 / 5 : ℝ) * ((1 / 4 : ℝ) * (x.ofLp 0) ^ 2 + (1 / 4 : ℝ) * (x.ofLp 1) ^ 2) := by
    rw [Fin.val_one, Function.iterate_succ_apply', Function.iterate_one,
      norm_sq_nonMonotonicTwoStepMap_two]
    simp
  rw [h0, h1]
  generalize (x.ofLp 0) ^ 2 = a, (x.ofLp 1) ^ 2 = b
  ring

private lemma continuous_nonMonotonicTwoStepMap : Continuous nonMonotonicTwoStepMap := by
  rw [nonMonotonicTwoStepMap_def]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_const.mul ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))
  · exact continuous_const.mul ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))

/-- The quadratic function $V(x) = \|x\|^2$ is **not** a classical one-step Lyapunov function for
`nonMonotonicTwoStepMap` on `Set.univ` (nor on any positive sublevel set), since
$V(g(0, r)) = 4 r^2 > r^2 = V(0, r)$ for $r > 0$. -/
theorem not_isLyapunovFunction_nonMonotonicTwoStepMap :
    ¬ IsLyapunovFunction nonMonotonicTwoStepMap Set.univ
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
  rw [isLyapunovFunction_iff]
  rintro ⟨_, _, _, hdec⟩
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have h1 : e₁.ofLp 1 = 0 := by simp [h0]
    norm_num [e₁] at h1
  have hlt := hdec e₁ (Set.mem_univ e₁) he₁_ne
  rw [norm_sq_nonMonotonicTwoStepMap_one, norm_sq_euclidean_fin2] at hlt
  norm_num [e₁] at hlt

/-- The quadratic function $V(x) = \|x\|^2$ **is** a two-step generalized Lyapunov function for
`nonMonotonicTwoStepMap` on `Set.univ` with uniformly positive constant weights
$\sigma = (1/5, 9/5)$. -/
theorem isGeneralizedLyapunovFunction_nonMonotonicTwoStepMap :
    IsGeneralizedLyapunovFunction nonMonotonicTwoStepMap Set.univ 2
      (fun _ ↦ ![(1 / 5 : ℝ), 9 / 5])
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
  rw [isGeneralizedLyapunovFunction_iff]
  refine ⟨by decide, (continuous_norm.pow 2).continuousOn, by simp, ?_, ?_, ?_, ?_⟩
  · intro x _ hx0
    exact sq_pos_of_pos (norm_pos_iff.mpr hx0)
  · intro _ _ i
    fin_cases i <;> norm_num
  · intro _ _
    rw [Fin.sum_univ_two]
    norm_num
  · intro x _ hx0
    have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    rw [weighted_sum_nonMonotonicTwoStepMap, norm_sq_euclidean_fin2]
    rw [norm_sq_euclidean_fin2] at hpos
    have ha : 0 ≤ (x.ofLp 0) ^ 2 := sq_nonneg _
    have hb : 0 ≤ (x.ofLp 1) ^ 2 := sq_nonneg _
    linarith only [hpos, ha, hb]

private lemma nonMonotonicTwoStepMap_zero : nonMonotonicTwoStepMap 0 = 0 := by
  ext i
  fin_cases i <;> simp [nonMonotonicTwoStepMap_apply]

private lemma generalizedResidual_nonMonotonicTwoStepMap_nonpos
    (x : EuclideanSpace ℝ (Fin 2)) :
    generalizedResidual nonMonotonicTwoStepMap 2 (fun _ ↦ ![(1 / 5 : ℝ), 9 / 5])
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) (3 / 8) x ≤ 0 := by
  rw [generalizedResidual_apply, weighted_sum_nonMonotonicTwoStepMap, norm_sq_euclidean_fin2]
  have ha : 0 ≤ (x.ofLp 0) ^ 2 := sq_nonneg _
  linarith only [ha]

private lemma not_isLyapunovFunction_nonMonotonicTwoStepMap_sublevelSet {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ IsLyapunovFunction nonMonotonicTwoStepMap
        (sublevelSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) ρ)
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
  rw [isLyapunovFunction_iff]
  rintro ⟨_, _, _, hdec⟩
  let r : ℝ := Real.sqrt ρ
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, r]
  have hp_mem : p ∈ sublevelSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) ρ := by
    rw [mem_sublevelSet_iff, norm_sq_euclidean_fin2]
    simp [p, r, Real.sq_sqrt hρ.le]
  have hp_ne : p ≠ 0 := by
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hρ
    intro h0
    have h1 : p.ofLp 1 = 0 := by simp [h0]
    simp only [p, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    linarith only [hr_pos, h1]
  have hlt := hdec p hp_mem hp_ne
  rw [norm_sq_nonMonotonicTwoStepMap_one, norm_sq_euclidean_fin2] at hlt
  simp only [p, r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.sq_sqrt hρ.le] at hlt
  linarith only [hρ, hlt]

private lemma weights_nonMonotonicTwoStepMap_unif :
    (∀ i : Fin 2, (1 / 5 : ℝ) ≤ ![(1 / 5 : ℝ), 9 / 5] i) ∧
      ((2 : ℕ) : ℝ) ≤ ∑ i : Fin 2, ![(1 / 5 : ℝ), 9 / 5] i := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  rw [Fin.sum_univ_two, Nat.cast_ofNat]
  norm_num

/-- Joint non-vacuity certification for every $\rho > 0$: `nonMonotonicTwoStepMap` and
$V(x) = \|x\|^2$ with $M = 2$, weights $(1/5, 9/5)$, lower bound $\underline{\sigma} = 1/5$, and
decay parameter $\bar{\alpha} = 3/8$ satisfy all hypotheses of both the compact-sublevel-set and
radially-unbounded uniform-weight theorems, certifying both
$\mathcal{S} \subseteq \mathcal{R}$ and global asymptotic stability relative to $\mathcal{S}$ while
rejecting classical one-step Lyapunov decrease on $\mathcal{S}$. -/
theorem nonMonotonicTwoStepMap_sublevel_certification {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ IsLyapunovFunction nonMonotonicTwoStepMap
        (sublevelSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) ρ)
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) ∧
      IsCompact (sublevelSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) ρ) ∧
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
        (cocompact (EuclideanSpace ℝ (Fin 2))) atTop ∧
      (∀ x ∈ sublevelSet (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ρ,
        generalizedResidual nonMonotonicTwoStepMap 2 (fun _ ↦ ![(1 / 5 : ℝ), 9 / 5])
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) (3 / 8) x ≤ 0) ∧
      sublevelSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) ρ ⊆
        Dynamics.discreteBasin nonMonotonicTwoStepMap 0 ∧
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn nonMonotonicTwoStepMap
        (sublevelSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) ρ) 0 := by
  have hV_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) :=
    continuous_norm.pow 2
  have hV0 : (‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 : ℝ) = 0 := by
    rw [norm_zero, zero_pow (by decide)]
  have hV_pos : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → 0 < ‖x‖ ^ 2 :=
    fun x hx ↦ sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hV_rad : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
      (cocompact (EuclideanSpace ℝ (Fin 2))) atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_norm_cocompact_atTop
  have hS_compact : IsCompact (sublevelSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) ρ) :=
    isCompact_sublevelSet_of_cocompact hV_cont hV_rad ρ
  have hres : ∀ x ∈ sublevelSet (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ρ,
      generalizedResidual nonMonotonicTwoStepMap 2 (fun _ ↦ ![(1 / 5 : ℝ), 9 / 5])
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) (3 / 8) x ≤ 0 :=
    fun x _ ↦ generalizedResidual_nonMonotonicTwoStepMap_nonpos x
  have hα : (3 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hσ_nn : ∀ x ∈ sublevelSet (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ρ,
      (∀ i : Fin 2, 0 ≤ ![(1 / 5 : ℝ), 9 / 5] i) ∧
        ((2 : ℕ) : ℝ) ≤ ∑ i : Fin 2, ![(1 / 5 : ℝ), 9 / 5] i :=
    fun _ _ ↦ ⟨fun i ↦ (by norm_num : (0 : ℝ) ≤ 1 / 5).trans
      (weights_nonMonotonicTwoStepMap_unif.1 i), weights_nonMonotonicTwoStepMap_unif.2⟩
  have hroa := sublevelSet_subset_discreteBasin_of_isCompact
    nonMonotonicTwoStepMap_zero continuous_nonMonotonicTwoStepMap.continuousAt
    hS_compact hV_cont.continuousOn hV0 (fun x _ hx ↦ hV_pos x hx)
    (by decide : 0 < 2) hα hσ_nn (fun _ _ _ ↦ sq_nonneg _) hres
  have hgas :=
    isDiscreteGloballyAsymptoticallyStableIn_sublevelSet_of_radiallyUnbounded_uniformWeight
      nonMonotonicTwoStepMap_zero hV_cont hV0 hV_pos hV_rad hρ (by decide : 0 < 2) hα
      (by norm_num : (0 : ℝ) < 1 / 5) (fun _ _ ↦ weights_nonMonotonicTwoStepMap_unif) hres
  exact ⟨not_isLyapunovFunction_nonMonotonicTwoStepMap_sublevelSet hρ,
    hS_compact, hV_rad, hres, hroa, hgas⟩

end NonVacuityWitness

end Papers.arxiv_2505_10947
