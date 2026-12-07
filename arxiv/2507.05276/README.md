# Formalization of `arXiv:2507.05276` (*A Study of Kirk's Asymptotic Contractions via Leader Contractions*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`module` system) formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Hassan Khandani, *A Study of Kirk's Asymptotic Contractions
via Leader Contractions* (`arXiv:2507.05276v1`, compiled source
`manuscript.tex`).

## Formalization Notes

The items below document statement discrepancies encountered while formalizing Hassan Khandani,
*A Study of Kirk's Asymptotic Contractions via Leader Contractions* (`arXiv:2507.05276v1`, compiled
source `manuscript.tex`). For each discrepancy, the repository
includes both a Lean 4 counterexample verifying that the literal compiled statement fails as
written and a proved theorem under the sharp strengthened hypotheses.

### 1. $b$-Metric Triangle Constant $s = 1$ in Leader and Asymptotic Kirk Convergence

- **Compiled source**: `manuscript.tex` (`arXiv:2507.05276v1`), Leader's Fixed Point Theorem
  (Theorem 2.10, lines 208–210), Lemma 3.2 (lines 247–261),
  Corollary 3.4 (lines 299–301), and Theorem 3.11 (lines 488–504).
- **Note**: Those results are stated on an arbitrary $b$-metric space $(X, \Delta)$ without
  restricting the triangle constant to $s = 1$ (an ordinary metric space). The proof of Leader's
  theorem relies on the metric triangle inequality (Cauchy iterates do not follow from a relaxed
  triangle inequality with $s > 1$).
- **Counterexample**: In `Papers/arxiv_2507_05276/BMetricCounterexample.lean` and
  `Papers/arxiv_2507_05276/KirkLeader.lean`, $(\mathbb{N}, \mathrm{harmonicBMetric})$ is a
  complete $b$-metric space with constant $s = 8 / 3 > 1$ (and fails $s = 1$,
  `not_isBMetric_one_harmonicBMetric`), while the successor shift `shiftNat` is continuous, has a
  sequentially closed graph (`shiftNat_complete_graph` / `hasClosedGraph_harmonicBMetric_shiftNat`)
  and complete graph (`hasCompleteGraph_harmonicBMetric_shiftNat`), is a Leader contraction
  (`shiftNat_leader_contraction`), and satisfies the constant-sequence asymptotic Kirk contraction
  condition with right-continuous control `harmonicControlPhi` (`harmonicControlPhi 0 = 0`). Yet
  every Picard orbit is unbounded (`not_isBoundedSet_orbit_shiftNat`) and fails to converge
  (`not_exists_convergesTo_orbit_shiftNat`), and `shiftNat` has no fixed point
  (`not_isFixedPt_shiftNat`, bundled in `bMetric_kirkLeader_counterexample`).
- **Amended formalization**: Restricting to metric spaces ($s = 1$, `MetricSpace X`) yields
  Cauchy Picard orbits (`IsLeaderContraction.cauchySeq_iterate`), convergence under completeness
  (`IsLeaderContraction.exists_tendsto_iterate`,
  `IsAsymptoticKirkContraction.exists_tendsto_iterate`), and the three cases of Theorem 3.11
  (`IsAsymptoticKirkContraction.main_theorem_*`).

### 2. MK-Leader $\implies$ Leader Without Non-Expansiveness

- **Compiled source**: `manuscript.tex` (`arXiv:2507.05276v1`), Lemma 3.1
  (lines 218–244).
- **Note**: Step 2 of the proof applies equation (3.1) ($\Delta(T^r x, T^r y) < \Delta(x, y)$)
  using the fixed iterate exponent $r$ chosen for $\varepsilon$ in equation (3.2), whereas the
  exponent $r$ produced by equation (3.1) depends on $(x, y)$. Without non-expansiveness of $T$ (or
  of positive iterates), an MK-Leader contraction need not be a Leader contraction.
- **Counterexample**: In `Papers/arxiv_2507_05276/LeaderContractions.lean`, `dyadicShiftMap` on the
  nonempty compact metric space `DyadicShiftSpace` ($\{0\} \cup \{2^{-k}: k \in \mathbb{N}\}
  \subseteq [0, 1]$) satisfies `isMKLeaderContraction_dyadicShiftMap` while failing
  `not_isLeaderContraction_dyadicShiftMap`.
- **Amended formalization**: Adding non-expansiveness (`IsNonExpansive d T`, or non-expansiveness
  of positive iterates) restores the implication on every $b$-metric space
  (`IsMKLeaderContraction.isLeaderContraction_of_isNonExpansive`).

### 3. Completeness Hypothesis in Boyd–Wong, Reich–Zaslavski, Leader, and Kirk Convergence Theorems

- **Compiled source**: `manuscript.tex` (`arXiv:2507.05276v1`), Theorem 2.1 (lines
  119–125), Theorem 2.5 (lines 146–163), Theorem 2.10 (lines
  208–210), Lemma 3.2 part (2) (line 260), Corollary 3.4 (lines 299–301), Corollary 3.10
  (lines 478–484), and Theorem 3.11 (lines 488–504, branches (2)–(3)).
- **Note**: None of Theorem 2.1, Theorem 2.5, sentence 1 of
  Theorem 2.10 (Picard orbit convergence), Lemma 3.2 part (2),
  Corollary 3.4, Corollary 3.10, or branches (2)–(3) of Theorem 3.11 assumes completeness of
  $(X, \Delta)$ (nor does sentence 2 of Theorem 2.10 add a closed/complete-graph or continuity
  hypothesis for $T$, as already demonstrated on the compact complete space $[0, 1]$ by
  `jachymski_example_summary` for Example 4.1). On an incomplete metric space, Picard orbits are
  Cauchy but need not converge.
- **Counterexamples**:
  - `halfIocMap` ($x \mapsto x / 2$) on the nonempty incomplete metric space $(0, 1] \subseteq
    \mathbb{R}$ (`LeaderContractions.lean`, `AsymptoticExtensions.lean`) satisfies the Boyd–Wong
    contraction condition (`isBoydWongContraction_halfIocMap`), the Leader contraction condition
    (`isLeaderContraction_halfIocMap`), the constant-sequence asymptotic Kirk contraction condition
    (`isAsymptoticKirkContraction_halfIocMap`), continuity of $T$, and every stated hypothesis of
    Theorem 2.5 (`reichZaslavski_incomplete_counterexample`), yet has no fixed
    point (`not_isFixedPt_halfIocMap`) and no convergent Picard orbit
    (`not_exists_tendsto_iterate_halfIocMap`).
  - `jachymskiCounterMap` on complete $[0, 1]$ (`AsymptoticExtensions.lean`, `jachymski_example_summary`)
    satisfies `IsLeaderContraction` yet has no fixed point, giving a counterexample to sentence 2 of
    Theorem 2.10 without a graph/continuity hypothesis on $T$.
- **Amended formalization**: Assuming `[CompleteSpace X]` (together with `HasCompleteGraph dist T`
  or `HasClosedGraph dist T` on complete $X$ for fixed-point existence) yields Boyd–Wong's theorem
  (`IsBoydWongContraction.existsUnique_fixedPt`), Leader's theorem
  (`IsLeaderContraction.exists_tendsto_iterate`,
  `IsLeaderContraction.existsUnique_contractiveFixedPt_of_hasCompleteGraph`,
  `IsLeaderContraction.existsUnique_contractiveFixedPt_of_hasClosedGraph`), asymptotic Kirk
  orbit convergence (`IsAsymptoticKirkContraction.exists_tendsto_iterate`), and branches (2)–(3) of
  Theorem 3.11 (`IsAsymptoticKirkContraction.main_theorem_upperSemicontinuous_phi_nStar`,
  `IsAsymptoticKirkContraction.main_theorem_continuous_iterate`); adding both
  `[CompleteSpace X]` and `UpperSemicontinuousOn φ (Set.Ioi 0)` (see Item 5) restores
  Theorem 2.5 (`reichZaslavski_complete_of_upperSemicontinuousOn`) together with
  Corollary 3.10 (`reichZaslavski_corollary_complete_of_upperSemicontinuousOn`).

### 4. Right-Lower Semicontinuity on Compact Intervals

- **Compiled source**: `manuscript.tex` (`arXiv:2507.05276v1`), Lemma 3.8 (lines 427–464).
- **Note**: The proof covers $[a, b]$ by half-open intervals $U_t = [t, t + \delta_t) \cap
  [a, b]$, which are open in the right-limit (Sorgenfrey) topology rather than the Euclidean
  topology on $[a, b]$. Right-lower semicontinuity and strict positivity on $[a, b]$ do not imply
  a positive infimum.
- **Counterexample**: In `Papers/arxiv_2507_05276/LeaderContractions.lean`,
  `rightLSCCounterexampleFun` ($f(t) = 2 - t$ for $t < 2$, $f(t) = 1$ for $t \ge 2$) is strictly
  positive and right-continuous (hence right-lower semicontinuous,
  `isRightLSCOn_rightLSCCounterexampleFun`) on $[1, 2]$, yet satisfies
  `sInf (rightLSCCounterexampleFun '' Set.Icc 1 2) = 0`
  (`sInf_image_Icc_rightLSCCounterexampleFun`).
- **Amended formalization**: Assuming full lower semicontinuity `LowerSemicontinuousOn f
  (Set.Icc a b)` gives `0 < sInf (f '' Set.Icc a b)` (`pos_sInf_image_Icc_of_lowerSemicontinuousOn`)
  and the corresponding positive lower bound on $t - \varphi(t)$ under `UpperSemicontinuousOn φ
  (Set.Icc a b)` (`exists_pos_le_sub_Icc_of_upperSemicontinuousOn`).

### 5. Right-Upper Semicontinuity vs. Upper Semicontinuity in Leader Reduction, Ball Invariance, Reich–Zaslavski, and Uniform Convergence

- **Compiled source**: `manuscript.tex` (`arXiv:2507.05276v1`), Theorem 2.5 (lines
  146–163), Lemma 3.2 (lines 247–294), Corollary 3.4 (lines 299–305),
  Lemma 3.5 (lines 308–348), Corollary 3.9 (lines 468–474),
  Corollary 3.10 (lines 478–484), and the uniform-convergence conclusion of
  Theorem 3.11 (lines 488–523, including Branch 2 at line 501).
- **Note**:
  1. In Lemma 3.2, line 293 passes via Lemma 3.1 from MK-Leader
     to `IsLeaderContraction`, which fails under right-upper semicontinuity alone without
     non-expansiveness or upper semicontinuity from the left.
  2. In Lemma 3.5, line 335 deduces $\varphi_{n_k}(\Delta(x_{n_k}, z)) \to \varphi(t)$
     from $\Delta(x_{n_k}, z) \to t \in [0, \varepsilon]$ and uniform convergence $\varphi_n \to
     \varphi$, which requires upper semicontinuity from below on $(0, \varepsilon]$ (not merely
     from the right) when $\Delta(x_{n_k}, z) \uparrow \varepsilon$.
  3. In Theorem 2.5 (which states no continuity hypothesis on $\varphi$),
     Corollary 3.9, Corollary 3.10 (lines 478–484), and Theorem 3.11 (line 522, even under
     Branch 2 at line 501), uniform finite-step retraction and uniform convergence on bounded sets
     rely on Lemma 3.8 applied to $t \mapsto t - \varphi(t)$ and on Lemma 3.5, both of
     which fail under right-upper semicontinuity alone.
- **Counterexamples**:
  - `KirkLeaderCounterSpace` and `kirkLeaderCounterMap` (`KirkLeader.lean`) form a nonempty
    complete metric space satisfying `IsAsymptoticKirkContraction` with right-continuous control
    `kirkLeaderCounterPhi` and a unique contractive fixed point, yet `kirkLeaderCounterMap` is
    not a Leader contraction (`not_isLeaderContraction_kirkLeaderCounterMap`) and fails open unit
    ball invariance at every iterate $n \ge 1$ (`not_mapsTo_ball_kirkLeaderCounterMap`).
  - `InvariantGadgetSpace` and `invariantGadgetShiftMap` (`RightUSCCounterexample.lean`) provide
    a second complete bounded example with $\varphi(0) = 0$ and right-continuous limit control
    failing both `IsLeaderContraction` (`not_isLeaderContraction_invariantGadgetShiftMap`) and
    eventual open-ball invariance (`not_exists_eventually_mapsTo_ball_invariantGadgetShiftMap`).
  - `GadgetSpace` and `gadgetShiftMap` (`RightUSCCounterexample.lean`, `AsymptoticExtensions.lean`)
    satisfy even the one-step Boyd–Wong contraction condition
    (`isBoydWongContraction_gadgetShiftMap`), all six hypotheses of Theorem 2.5
    (`reichZaslavski_rightUSC_counterexample`), and Branch 2 of Theorem 3.11
    (`main_theorem_branch2_rightUSC_counterexample`, with continuous $\varphi_1(t) = 3 \max(t, 0)$,
    $\varphi_1(0) = 0$, and $\varphi_n = \mathrm{rightUSCPhi}$ for $n \ge 2$) with right-continuous
    limit control `rightUSCPhi`, a unique contractive fixed point, and closed graph, yet fail
    both uniform finite-step retraction into $B(\mathrm{base}, 1/2)$
    (`not_exists_retract_bound_gadgetShiftMap`) and uniform convergence on $B(\mathrm{base}, 1)$
    (`not_tendstoUniformlyOn_ball_gadgetShiftMap`).
- **Amended formalization**: For full-sequence asymptotic Kirk contractions on complete metric
  spaces, Picard orbit convergence still holds under right-upper semicontinuity directly
  (`IsAsymptoticKirkContraction.exists_tendsto_iterate`, via a diagonal Cauchy argument bypassing
  `IsLeaderContraction`). Assuming `UpperSemicontinuousOn φ (Set.Ioi 0)` (or `Set.Ioc 0 ε` for
  fixed-radius invariance) restores `IsLeaderContraction`
  (`IsSubseqAsymptoticKirkContraction.isLeaderContraction_of_upperSemicontinuousOn`), eventual
  open-ball invariance
  (`IsAsymptoticKirkContraction.eventually_mapsTo_ball_of_upperSemicontinuousOn`), finite-time ball
  retraction (`IsAsymptoticKirkContraction.exists_iterate_mem_ball_of_upperSemicontinuousOn`),
  uniform convergence on bounded sets
  (`IsAsymptoticKirkContraction.tendstoUniformlyOn_bounded_of_upperSemicontinuousOn`,
  `IsAsymptoticKirkContraction.existsUnique_limit_and_tendstoUniformlyOn_bounded`),
  Reich–Zaslavski's theorem and corollary (Theorem 2.5 and Corollary 3.10:
  `reichZaslavski_complete_of_upperSemicontinuousOn`,
  `reichZaslavski_corollary_complete_of_upperSemicontinuousOn`), and the uniform-convergence
  statements of Theorem 3.11.

## Source & Attribution

- **Title**: *A Study of Kirk's Asymptotic Contractions via Leader Contractions*
- **Author(s)**: Hassan Khandani
- **Copyright**: Copyright © 2025 Hassan Khandani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.05276 (`arXiv:2507.05276v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All definitions, preliminaries, theorems, lemmas, corollaries, and examples from the
  compiled manuscript (`manuscript.tex`, Sections 1–4) are formalized inside
  `namespace Papers.arxiv_2507_05276` on canonical Mathlib metric spaces (`MetricSpace`) and
  Bakhtin–Czerwik $b$-metric spaces (`BMetric.IsBMetric`).
- **Statement Clarification (Theorem 2.2, Theorem 2.3, Theorem 2.4)**: Item 1
  of Theorem 2.2 literally specifies $\varphi_n(t) < t$ for every $n \in \mathbb{N}$ and
  $t > 0$ rather than $\varphi(t) < t$ on the uniform limit $\varphi$. Under that literal
  condition, Theorem 2.2 holds already at $n = 1$ via Boyd–Wong's theorem, and
  Theorem 2.3 and Theorem 2.4 hold even without $\varphi(t) < t$. Both the literal
  versions (`kirk_theorem_continuous_phiOne`, `chen_theorem_of_phiSeq_lt`,
  `arav_theorem_of_phiSeq_lt`) and the standard asymptotic $\varphi(t) < t$ versions
  (`kirk_theorem_uniform`, `chen_theorem`, `arav_theorem`) are formalized.
- **Discrepancies & Repairs**: Several statements in `manuscript.tex` require strengthened
  hypotheses—ordinary metric spaces ($s = 1$) rather than arbitrary $b$-metric spaces with $s > 1$,
  non-expansiveness or upper semicontinuity from both sides for Meir–Keeler–Leader to Leader
  reductions, completeness of $(X, \Delta)$, and full upper/lower semicontinuity rather than
  one-sided right semicontinuity for compact infima, open-ball invariance, and uniform orbit
  convergence. Both explicit counterexamples under the original statements and proved theorems under
  the amended hypotheses are provided; see `## Formalization Notes`.

## Section-to-Module Mapping

| Manuscript Section / Result | Source Lines | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Boyd–Wong (Theorem 2.1) | `119–125` | `LeaderContractions.lean` | `IsBoydWongContraction`, `existsUnique_fixedPt`, `isBoydWongContraction_halfIocMap` |
| Kirk (Theorem 2.2) | `127–136` | `AsymptoticExtensions.lean` | `kirk_theorem_continuous_phiOne`, `kirk_theorem_uniform` |
| Chen (Theorem 2.3) | `138–140` | `AsymptoticExtensions.lean` | `chen_theorem`, `chen_theorem_of_phiSeq_lt` |
| Arav et al. (Theorem 2.4) | `142–144` | `AsymptoticExtensions.lean` | `arav_theorem`, `arav_theorem_of_phiSeq_lt` |
| Reich–Zaslavski (Theorem 2.5) | `146–163` | `AsymptoticExtensions.lean` | `reichZaslavski_complete_of_upperSemicontinuousOn`, `reichZaslavski_incomplete_counterexample`, `isAsymptoticKirkContraction_halfIocMap` |
| Preliminaries (`\mathcal{O}(x)`, MK-Leader, Leader, contractive fixed point) | `169–206` | `LeaderContractions.lean` | `picardOrbit`, `IsMKLeaderContraction`, `IsLeaderContraction`, `IsContractiveFixedPt`, `HasClosedGraph`, `HasCompleteGraph` |
| Leader's Fixed Point Theorem (Theorem 2.10) | `208–210` | `LeaderContractions.lean` | `IsLeaderContraction.cauchySeq_iterate`, `IsLeaderContraction.exists_tendsto_iterate`, `existsUnique_contractiveFixedPt_of_hasCompleteGraph`, `existsUnique_contractiveFixedPt_of_hasClosedGraph` |
| MK-Leader $\implies$ Leader (Lemma 3.1) | `218–244` | `LeaderContractions.lean` | `isLeaderContraction_of_isNonExpansive`, `isMKLeaderContraction_dyadicShiftMap`, `not_isLeaderContraction_dyadicShiftMap` |
| $b$-Metric Counterexample ($s = 8/3 > 1$) | `208–210`, `247–261`, `488–504` | `BMetricCounterexample.lean`, `KirkLeader.lean` | `harmonicBMetric`, `shiftNat`, `harmonicControlPhi`, `hasClosedGraph_harmonicBMetric_shiftNat`, `hasCompleteGraph_harmonicBMetric_shiftNat`, `bMetric_kirkLeader_counterexample` |
| Kirk $\implies$ Leader & Orbit Convergence (Lemma 3.2, Corollary 3.4) | `247–305` | `KirkLeader.lean`, `RightUSCCounterexample.lean` | `IsAsymptoticKirkContraction`, `isLeaderContraction_of_upperSemicontinuousOn`, `exists_tendsto_iterate`, `not_isLeaderContraction_kirkLeaderCounterMap` |
| Ball Invariance (Lemma 3.5), Retraction (Lemma 3.6), Uniform Convergence (Theorem 3.7) | `308–423` | `KirkLeader.lean`, `AsymptoticExtensions.lean`, `RightUSCCounterexample.lean` | `eventually_mapsTo_ball_of_upperSemicontinuousOn`, `exists_iterate_mem_ball_of_upperSemicontinuousOn`, `tendstoUniformlyOn_bounded_of_upperSemicontinuousOn`, `existsUnique_limit_and_tendstoUniformlyOn_bounded`, `not_mapsTo_ball_kirkLeaderCounterMap` |
| Compact Positive Infimum (Lemma 3.8) | `427–464` | `LeaderContractions.lean` | `pos_sInf_image_Icc_of_lowerSemicontinuousOn`, `isRightLSCOn_rightLSCCounterexampleFun`, `sInf_image_Icc_rightLSCCounterexampleFun` |
| Right-USC Uniform Convergence Corollary (Corollary 3.9) & Reich–Zaslavski Corollary (Corollary 3.10) | `468–484` | `RightUSCCounterexample.lean`, `AsymptoticExtensions.lean` | `GadgetSpace`, `gadgetShiftMap`, `not_tendstoUniformlyOn_ball_gadgetShiftMap`, `reichZaslavski_rightUSC_counterexample`, `reichZaslavski_corollary_complete_of_upperSemicontinuousOn` |
| Main Theorem (Theorem 3.11) | `488–523` | `AsymptoticExtensions.lean` | `main_theorem_hasCompleteGraph`, `main_theorem_upperSemicontinuous_phi_nStar`, `main_theorem_continuous_iterate`, `main_theorem_uniform_*`, `main_theorem_branch2_rightUSC_counterexample` |
| Jachymski–Jóźwik Example 4.1 | `528–534` | `AsymptoticExtensions.lean` | `jachymskiCounterMap`, `isAsymptoticKirkContraction_jachymskiCounterMap`, `not_isFixedPt_jachymskiCounterMap`, `jachymski_example_summary` |
