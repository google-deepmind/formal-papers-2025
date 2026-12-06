module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Nilsson, Anton Åkerman, Pontus Giselsson,
   "Extending Douglas-Rachford Splitting for Convex Optimization", arXiv:2511.19637 (v2),
   https://arxiv.org/abs/2511.19637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19637.Foundations
public import Papers.arxiv_2511_19637.RyuCharacterization
public import Papers.arxiv_2511_19637.LyapunovIdentities
public import Papers.arxiv_2511_19637.LyapunovConvergence
public import Papers.arxiv_2511_19637.ErgodicRates
public import Papers.arxiv_2511_19637.ChambollePock
public import Papers.arxiv_2511_19637.Applications
public import Papers.arxiv_2511_19637.ParallelSplitting
public import Papers.arxiv_2511_19637.GeneralizedAlternatingProjections
public import Papers.arxiv_2511_19637.ConicComposition
public import Papers.arxiv_2511_19637.FeasibilityExample

/-!
# Extending Douglas–Rachford Splitting for Convex Optimization (`arXiv:2511.19637v2`)

Formalization under standard Lean axioms of Max Nilsson, Anton Åkerman, and Pontus Giselsson,
*"Extending Douglas-Rachford Splitting for Convex Optimization"*, `arXiv:2511.19637v2` (2025-12-12),
together with the conic-composition and 2D feasibility material from Section 7 of `v1` (commented
out in `main.tex` of `v2`).

All proved results in Sections 2–7 and Appendix A are established under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`); Conjecture 7.1 is stated as a
`Prop` definition (`ReversedMixedUnconditionalConvergenceConjecture`).

## Module Organization and Source Correspondence

- `Papers.arxiv_2511_19637.Foundations`:
  - Section 2: operator and convex-function
    classes $\mathcal{A}$, $\mathcal{F}$, $\partial\mathcal{F}$, and Bregman-type distances $D_f$.
  - Section 3: extended Douglas–Rachford iteration (`edrStep`, `edrZSeq`,
    `edrX1Seq`, `edrX2Seq`), fixed-point characterization (`extendedDRFix`), and unconditional
    convergence regions (`uncondConvRegion`, `paramRegionS1`, `paramRegionS2`,
    `ryuMonotoneRegion`).
  - Section 7: open conjecture `ReversedMixedUnconditionalConvergenceConjecture`
    for $S(\mathcal{A} \times \partial\mathcal{F})$.
- `Papers.arxiv_2511_19637.RyuCharacterization`:
  - Section 3: equivalence of frugal,
    no-lifting fixed-point-encoding two-resolvent schemes with extended Douglas–Rachford splitting
    up to invertible scalar state rescaling, and exact characterization
    $S(\mathcal{A} \times \mathcal{A}) = \mathbb{R}_{++}\{(1, 1)\} \times (0, 2)$ for
    $\dim \mathcal{H} \ge 2$.
- `Papers.arxiv_2511_19637.LyapunovIdentities`:
  - Section 4.1 and Appendix A: auxiliary subgradient sequences, Lyapunov and
    residual functionals $V_k^{(i)}, R_k^{(i)}, I_k$, $5 \times 5$ matrix identities, and the
    one-step Lyapunov equality on $S^{(1)}$ and $S^{(2)}$.
- `Papers.arxiv_2511_19637.LyapunovConvergence`:
  - Sections 3 and 4:
    summability, boundedness, weak convergence over $\partial\mathcal{F} \times \mathcal{A}$ on
    $S^{(1)} \cup S^{(2)}$, tightness counterexamples over $\partial\mathcal{F} \times
    \partial\mathcal{F}$, exact characterization $S(\partial\mathcal{F} \times \partial\mathcal{F})
    = \{(\alpha, \beta, \theta) \in \mathbb{R}_{++}^3 \mid \theta < \min(2, 2\alpha/\beta)\}$, and
    one-dimensional corollary $S(\mathcal{A} \times \mathcal{A}) = S(\partial\mathcal{F} \times
    \partial\mathcal{F})$ when $\dim \mathcal{H} = 1$.
- `Papers.arxiv_2511_19637.ErgodicRates`:
  - Section 5: Fenchel Lagrangians, primal-dual gap functions,
    ergodic iterates, and $\mathcal{O}(1/K)$ ergodic primal-dual gap convergence rate.
- `Papers.arxiv_2511_19637.ChambollePock`:
  - Section 6.2: O'Connor–Vandenberghe lifting, doubly relaxed Chambolle–Pock
    equivalence with extended Douglas–Rachford, weak and finite-dimensional strong convergence,
    and $2 \times 2$ spectral tightness outside the step-size bounds.
- `Papers.arxiv_2511_19637.Applications`:
  - Section 6.1: extended ADMM (dual reformulation,
    Hilbert-space and finite-dimensional relative-interior proximal-argmin identities, equivalence
    with extended Douglas–Rachford, and weak and finite-dimensional strong convergence).
- `Papers.arxiv_2511_19637.ParallelSplitting`:
  - Section 6.3:
    extended parallel splitting on product consensus spaces, exact equivalence with extended
    Douglas–Rachford, and weak and finite-dimensional strong convergence.
- `Papers.arxiv_2511_19637.GeneralizedAlternatingProjections`:
  - Section 6.4 (Algorithm 6): extended generalized alternating projections via squared-distance
    penalties, proximal and relaxed-projection calculus, exact reduction to extended
    Douglas–Rachford, and weak and finite-dimensional strong convergence.
- `Papers.arxiv_2511_19637.ConicComposition`:
  - Section 7 (`v1`): $\lambda$-conic and
    averaged operators, conic composition rules, relaxed-resolvent averaging representation
    (`extendedDROp`), three-way conic trichotomy, and averagedness characterization.
- `Papers.arxiv_2511_19637.FeasibilityExample`:
  - Section 7 (`v1`): two-dimensional
    convex feasibility problem on intersecting lines, Friedrichs rate $2/\sqrt{5}$ for classical
    Douglas–Rachford, optimal parameter families with $\sigma = 9 - 4\sqrt{5}$ achieving strict
    spectral-radius improvement while having operator norm $> 1$ (hence neither nonexpansive nor
    averaged).

## Formalization Notes

See `README.md#formalization-notes` for two statement notes:
1. Fact 7.1(iii) and the three-way conic trichotomy (`v1` Section 7) require
   $\dim \mathcal{H} \ge 2$ (`not_fact_conic_composition_dim_one` and
   `not_three_way_conic_trichotomy_dim_one` vs. `exists_isConic_comp_not_isConic` and
   `three_way_conic_trichotomy`).
2. Algorithm 3 (`sections/6_ADMM_and_CP.tex`, line 71) writes
   $L_\alpha(\theta x^{k+1}, y, u^k)$ including $f(\theta x^{k+1})$, whereas the derivation omits
   $f(\theta x^{k+1})$ (`exists_literalExtADMM_vacuous_counterexample` vs. `IsExtADMMNext`).
-/

public section

namespace Papers.arxiv_2511_19637

/-- Pointwise agreement between the relaxed-resolvent form `extendedDROp` and the single-step
update `edrStep`. -/
@[simp] theorem extendedDROp_eq_edrStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A B : H → Set H) (α β θ : ℝ) :
    extendedDROp A B α β θ = edrStep A B α β θ :=
  rfl

/-- Agreement between iterates of `extendedDROp` and the state sequence `edrZSeq`. -/
theorem iterate_extendedDROp_eq_edrZSeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) :
    (extendedDROp A B α β θ)^[k] z₀ = edrZSeq A B z₀ α β θ k :=
  rfl

end Papers.arxiv_2511_19637
