module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai A. Shirokov, Andrei V. Vasin, "On
   harmonic approximation of Lipschitz functions on compacts in $\mathbb{R}^d$",
   arXiv:2508.02798, https://arxiv.org/abs/2508.02798v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02798.Approximation

/-!
# Main Result: Jackson–Bernstein Harmonic Approximation Characterization (Theorem 2)

This module formalizes the main theorem (`\ref{t2}`, `AP_RD.tex:145-156`) of Shirokov and Vasin,
*"On harmonic approximation of Lipschitz functions on compacts in $\mathbb{R}^d$"*
(`arXiv:2508.02798`):
- **Necessity (`theorem_t2_necessity`)**: if $K \subseteq \mathbb{R}^d$ ($d \ge 3$) is a porous
  compact set, then there exist constants $C_1, C_2 \ge 0$ depending only on $(d, K)$ such that
  every modulus of continuity $\omega$ and every $f \in \mathrm{Lip}_\omega(K)$ satisfy
  `HasHarmonicApproxWith (C₁ * lipOmegaSeminormOn ω f K) (C₂ * lipOmegaSeminormOn ω f K) ω K f`.
- **Full characterization (`theorem_t2`)**: conjunction of the uniform-constant necessity
  statement (`C₁, C₂` independent of $\omega, f, \delta$) and the uncircular per-function
  equivalence for any non-trivial modulus of continuity $\omega$ (`IsPositiveContinuityModulus ω`,
  so the difference quotient $|f(x) - f(y)| / \omega(|x - y|)$ in Definition `\ref{df1}` is
  well-defined) and any continuous function $f$ on $K$:
  $$f \in \mathrm{Lip}_\omega(K) \iff
    \exists M_1, M_2 \ge 0,\ \text{HasHarmonicApproxWith}\ M_1\ M_2\ \omega\ K\ f.$$

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2508_02798

/-- **Necessity direction of Theorem 2** (`AP_RD.tex:145-156`): for $d \ge 3$ and a porous
compact set $K \subseteq \mathbb{R}^d$, there exist constants $C_1, C_2 \ge 0$ depending only on
$(d, K)$ such that for every continuity modulus $\omega$ and every
$f \in \mathrm{Lip}_\omega(K)$,
`HasHarmonicApproxWith (C₁ * lipOmegaSeminormOn ω f K) (C₂ * lipOmegaSeminormOn ω f K) ω K f`
holds. -/
theorem theorem_t2_necessity {d : ℕ} (hd : 3 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsPorousCompact K) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (ω : ℝ → ℝ), IsContinuityModulus ω →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), IsLipOmegaOn ω f K →
        HasHarmonicApproxWith
          (C₁ * lipOmegaSeminormOn ω f K) (C₂ * lipOmegaSeminormOn ω f K) ω K f := by
  obtain ⟨C_pr1, δ₁, hC_pr1, hδ₁, hpr1⟩ := proposition_pr1_ball hd hK
  exact hasHarmonicApproxWith_of_small_scale_smooth_approx hK
    fun _R _hR _hKU ↦ ⟨C_pr1, δ₁, hC_pr1.le, hδ₁, fun ω hω g hg hcg _ δ hδ hδ_lt ↦
      hpr1 ω hω g hg hcg δ hδ hδ_lt⟩

/-- **Theorem 2** (`AP_RD.tex:145-156`): let $K \subseteq \mathbb{R}^d$ ($d \ge 3$) be a porous
compact set. Then:
1. There exist constants $C_1, C_2 \ge 0$ independent of $\omega$, $f$, and $\delta$ such that
   every continuity modulus $\omega$ and every $f \in \mathrm{Lip}_\omega(K)$ satisfy
   `HasHarmonicApproxWith (C₁ * lipOmegaSeminormOn ω f K) (C₂ * lipOmegaSeminormOn ω f K) ω K f`;
2. For every non-trivial modulus of continuity $\omega$ ($\omega(t) > 0$ for $t > 0$, as required
   for Definition `\ref{df1}`'s difference quotient) and every function $f : \mathbb{R}^d \to
   \mathbb{R}$ continuous on $K$, $f \in \mathrm{Lip}_\omega(K)$ if and only if there exist
   $M_1, M_2 \ge 0$ such that `HasHarmonicApproxWith M₁ M₂ ω K f` holds. -/
theorem theorem_t2 {d : ℕ} (hd : 3 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsPorousCompact K) :
    (∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (ω : ℝ → ℝ), IsContinuityModulus ω →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), IsLipOmegaOn ω f K →
        HasHarmonicApproxWith
          (C₁ * lipOmegaSeminormOn ω f K) (C₂ * lipOmegaSeminormOn ω f K) ω K f) ∧
    (∀ (ω : ℝ → ℝ), IsPositiveContinuityModulus ω →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), ContinuousOn f K →
        (IsLipOmegaOn ω f K ↔ ∃ M₁ M₂ : ℝ, HasHarmonicApproxWith M₁ M₂ ω K f)) := by
  have hnec := theorem_t2_necessity hd hK
  refine ⟨hnec, fun ω hω f hf_cont ↦ ⟨fun hf_lip ↦ ?_, fun ⟨M₁, M₂, happrox⟩ ↦ ?_⟩⟩
  · obtain ⟨C₁, C₂, _, _, happrox⟩ := hnec
    exact ⟨C₁ * lipOmegaSeminormOn ω f K, C₂ * lipOmegaSeminormOn ω f K,
      happrox ω hω.isContinuityModulus f hf_lip⟩
  · exact happrox.isLipOmegaOn hω hK.1 hf_cont

end Papers.arxiv_2508_02798
