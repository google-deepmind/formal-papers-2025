# Computing Lower and Upper Hitting Probabilities for Imprecise Markov Chains

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint:

- **Marco Sangalli, Rick Reubsaet, Erik Quaeghebeur, and Thomas Krak**,
  *Computing Lower and Upper Hitting Probabilities for Imprecise Markov Chains*,
  `arXiv:2512.16696v2` (2026-03-17), <https://arxiv.org/abs/2512.16696>.

All formalized definitions, theorems, propositions, lemmas, corollaries, analytical models, and
counterexample witnesses live in `namespace Papers.arxiv_2512_16696` and are verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

The notes below document the statement refinement made for `arXiv:2512.16696v2` (dated
2026-03-17) in Proposition 4.3 together with clarifying remarks on four related subtleties in
the manuscript (Example 3.7, Proposition 3.15, Corollary 5.1, and Example 6.1) and their
machine-checked Lean 4 witnesses under standard Lean axioms.

---

### 1. Compatibility Between Relative-Interior Initialization and Extreme-Point Tiebreaking

- **Source location**: Section 4.2, Proposition 4.3, and Section 5.2.2 in `arXiv:2512.16696v2`.
- **Note**: Section 5.2.2 constructs the initial matrix $T_1 \in \mathcal{T}$ for Proposition 4.3
  by choosing each row $T_1(x, \cdot)$ in the relative interior of $\mathcal{T}_x$ so that
  $\mathcal{C}_{T_1} = \mathscr{W}_{\mathcal{T}}$, while Proposition 4.3 simultaneously requires
  $T_2$ to be an extreme point of $\mathcal{T}$ and to satisfy row-wise tiebreaking
  $T_2(x, \cdot) = T_1(x, \cdot)$ whenever $[T_1 p_1](x) = [\overline{T} p_1](x)$. If a
  non-extreme relative-interior row $T_1(x, \cdot)$ already attains $[\overline{T} p_1](x)$,
  tiebreaking forces $T_2(x, \cdot) = T_1(x, \cdot)$, which is not an extreme point of
  $\mathcal{T}_x$, so no extreme point $T_2 \in \mathrm{ext}(\mathcal{T})$ can satisfy both
  conditions simultaneously.
- **Lean witness**: `Papers.arxiv_2512_16696.interiorInitCredal`,
  `Papers.arxiv_2512_16696.isCredalMarkovSet_interiorInitCredal`, and
  `Papers.arxiv_2512_16696.exists_credal_interior_no_extremePoint_tiebreak` in
  `Papers/arxiv-2512.16696/UpperAlgorithm.lean`.
- **Formalized statements**:
  1. Initializing at *any* $T_1 \in \mathcal{T}$ with
     $\mathcal{C}_{T_1} = \mathscr{W}_{\mathcal{T}}$ (including relative-interior matrices from
     `Papers.arxiv_2512_16696.IsCredalMarkovSet.exists_mem_pos_iff_upperTransOp_pos`) and
     choosing subsequent iterates in $\mathcal{T}$ via row-wise tiebreaking (choosing extreme rows
     on all strictly improved coordinates while keeping optimal rows) guarantees
     $\mathcal{C}_{T_n} = \mathscr{W}_{\mathcal{T}}$, monotonicity, and convergence to
     $\overline{p}^{\mathcal{T}}$:
     `Papers.arxiv_2512_16696.IsCredalMarkovSet.exists_isUpperAlgoSeq` and
     `Papers.arxiv_2512_16696.IsUpperAlgoSeq.tendsto_upperHitProb` in
     `Papers/arxiv-2512.16696/UpperAlgorithm.lean`.
  2. Every credal Markov set also admits an *extreme-point* starting matrix
     $T_1 \in \mathrm{ext}(\mathcal{T})$ with $\mathcal{C}_{T_1} = \mathscr{W}_{\mathcal{T}}$,
     from which every subsequent iterate $T_{n+1}$ remains an extreme point of $\mathcal{T}$ under
     row-wise tiebreaking:
     `Papers.arxiv_2512_16696.IsCredalMarkovSet.exists_mem_extremePoints_nonReachSet_eq_nonUpperReach`
     and `Papers.arxiv_2512_16696.IsCredalMarkovSet.exists_isUpperExtremeAlgoSeq_of_credal` in
     `Papers/arxiv-2512.16696/UpperHitting.lean` and
     `Papers/arxiv-2512.16696/UpperAlgorithm.lean`.

---

### 2. Step Index in the Three-State Example Separating `(LR2)` from `(LR3)`

- **Source location**: Section 3.1, Example 3.7 in `arXiv:2512.16696v2`.
- **Note**: In `arXiv:2512.16696v2`, Example 3.7 uses the uniform step count $n = 5$, for which
  every $q \in [0, 1]$ satisfies $T^5(1, 3) = (1 - q)^2 + q^3 > 0$, establishing `(LR2)` while
  `(LR3)` fails (`Papers.arxiv_2512_16696.crisisMatrix_pow_five_pos`,
  `Papers.arxiv_2512_16696.lowerReachesLR2_crisisCredal`,
  `Papers.arxiv_2512_16696.not_lowerReachesLR3_crisisCredal` in
  `Papers/arxiv-2512.16696/Reachability.lean`). Note that $n = 6$ would not work because at the
  extreme parameters $q = 0$ and $q = 1$, $T^6(1, 3) = 0$
  (`Papers.arxiv_2512_16696.crisisMatrix_zero_pow_six_eq_zero`,
  `Papers.arxiv_2512_16696.crisisMatrix_one_pow_six_eq_zero`).

---

### 3. Boundary-Value Uniqueness in the Upper Bellman Fixed-Point Equation

- **Source location**: Section 3.3, Proposition 3.15 in `arXiv:2512.16696v2`.
- **Note**: In `arXiv:2512.16696v2`, Proposition 3.15 assumes $\mathscr{W}_{\mathcal{T}} =
  \mathcal{A}_{\mathcal{T}}$ (equivalently $\mathcal{C}_T = \mathscr{W}_{\mathcal{T}}$ for all
  $T \in \mathcal{T}$), under which boundary-value uniqueness holds
  (`Papers.arxiv_2512_16696.IsCredalMarkovSet.eq_upperHitProb_of_bellman_of_forall_nonReachSet_eq`
  in `Papers/arxiv-2512.16696/UpperHitting.lean`). Without this hypothesis,
  $\overline{p}^{\mathcal{T}}$ is still the minimal nonnegative solution
  (`Papers.arxiv_2512_16696.IsCredalMarkovSet.upperHitProb_eq_bellman`,
  `Papers.arxiv_2512_16696.IsCredalMarkovSet.isLeast_upperHitProb`), whereas non-minimal
  solutions can exist when a matrix in $\mathcal{T}$ traps an interior state outside $A$
  (`Papers.arxiv_2512_16696.upperBellmanCounterexampleCredal`,
  `Papers.arxiv_2512_16696.exists_credal_ne_upperHitProb_of_bellman`).

---

### 4. Vector-Order Strict Monotonicity Before Stabilization

- **Source location**: Section 5.3, Corollary 5.1 in `arXiv:2512.16696v2`.
- **Note**: Section 5.3 defines a vector sequence $(p_n)_{n \in \mathbb{N}}$ to be *strictly
  decreasing* if $p_{n+1} \le p_n$ and $p_{n+1} \ne p_n$ (and *strictly increasing* if
  $p_{n+1} \ge p_n$ and $p_{n+1} \ne p_n$), under which Corollary 5.1 holds
  (`Papers.arxiv_2512_16696.IsLowerAlgoSeq.strictAnti_or_eventually_eq` in
  `Papers/arxiv-2512.16696/LowerAlgorithm.lean`,
  `Papers.arxiv_2512_16696.IsUpperAlgoSeq.strictMono_or_eventually_eq` and
  `Papers.arxiv_2512_16696.IsUpperExtremeAlgoSeq.strictMono_or_eventually_eq` in
  `Papers/arxiv-2512.16696/UpperAlgorithm.lean`). Because $p_n(x) = 1$ is constant on $A \ne
  \emptyset$, "strictly decreasing/increasing everywhere" refers to this product-order relation
  rather than simultaneous strict change at every coordinate
  (`Papers.arxiv_2512_16696.exists_isUpperExtremeAlgoSeq_not_coordStrictMono_and_not_eventually_eq`).

---

### 5. Initialization Condition in the Backward Propagation Example

- **Source location**: Section 6.2, Example 6.1 in `arXiv:2512.16696v2`.
- **Note**: In `arXiv:2512.16696v2`, Example 6.1 specifies $0 < q_2 < 1/2$ and $q_3 = b$ (with
  $p_3(3) = b^2 + (1 - b)/2$). For $N \ge 5$, the remaining initial parameters $q_4, \dots, q_N$
  are left unconstrained in the text; if $q_3 = 0$ and $q_4 = \dots = q_N = b$ at $N = 4$,
  row-wise tiebreaking keeps $q_4 = b$ and the algorithm converges in $3 < N$ iterations
  (`Papers.arxiv_2512_16696.infoPropCounterexample_stabilizes_early` in
  `Papers/arxiv-2512.16696/ContaminationExamples.lean`). Exact $N$-iteration propagation holds
  whenever $0 < q_2 < 1/2$ and no zero parameter precedes a positive parameter on
  $\{3, \dots, N\}$ — in particular whenever $q_x \in (0, b]$ for all $x \in \{3, \dots, N\}$ or
  $q_x = 0$ for all $x \in \{3, \dots, N\}$:
  `Papers.arxiv_2512_16696.infoProp_backward_propagation_of_zero_suffix`,
  `Papers.arxiv_2512_16696.infoProp_backward_propagation`, and
  `Papers.arxiv_2512_16696.infoProp_backward_propagation_of_eq_zero`.

## Source & Attribution

- **Title**: *Computing Lower and Upper Hitting Probabilities for Imprecise Markov Chains*
- **Authors**: Marco Sangalli, Rick Reubsaet, Erik Quaeghebeur, and Thomas Krak (Eindhoven
  University of Technology)
- **Source**: <https://arxiv.org/abs/2512.16696> (formalized version: `arXiv:2512.16696v2`,
  dated 2026-03-17)
- **Original Copyright**: Copyright © 2025–2026 Marco Sangalli, Rick Reubsaet, Erik Quaeghebeur,
  and Thomas Krak, retained under the Creative Commons Attribution 4.0 International license
  (Elsevier `elsarticle` document-class template header copyright 2007–2025 Elsevier Ltd under
  LPPL v1.3+)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary <https://creativecommons.org/licenses/by/4.0/> and full legal code
  <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: The original preprint is provided "as-is" and without warranties
  of any kind, as set forth in Section 5 of `CC BY 4.0`
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2512.16696/`,
  the umbrella module `Papers/arxiv-2512.16696.lean`, and the companion documentation files
  `Papers/arxiv-2512.16696/README.md` constitute an
  AI-generated formalization adapted from `arXiv:2512.16696v2` by translating and mechanizing its
  mathematical definitions, statements, examples, and proofs in Lean 4 (with minor statement
  adjustments documented in `## Formalization Notes`). No endorsement by, or
  affiliation with, the original authors or Eindhoven University of Technology is implied.

## Mathematical Scope

This formalization covers all formalizable mathematical content of `arXiv:2512.16696v2`
(Sections 2–6 and Appendix A) under standard Lean axioms:

- **Homogeneous Markov chains and closed-form hitting probabilities (Sections 2.1–2.4 &
  Appendix A)**: sample paths `ℕ → X` on finite discrete state spaces, coordinate projections,
  elementary Markov and time-homogeneity properties, canonical path measures `markovMeasure` and
  `markovStartMeasure`, simple-path reachability (`SimpleReaches`) and its equivalence with
  positive `n`-step conditional probability and matrix-power positivity (`tfae_simpleReaches`),
  hitting indicators and hitting probabilities, the minimal nonnegative Bellman system
  (`hitProb_eq_bellman`, `isLeast_hitProb`), subspace restriction/extension operators, `ℓ_∞`
  operator-norm contraction of restricted submatrices (`linftyMatrixCLM`,
  `exists_pow_norm_linftyMatrixCLM_matRestrict_lt_one`), Neumann-series fundamental matrices
  (`inv_one_sub_matRestrict_eq_tsum`), closed-form hitting probabilities
  (`vecRestrict_hitProb_eq_inv_one_sub_mulVec`), and monotone simple paths to the target set
  (`exists_simplePath_hitProb_monotone`).
- **Imprecise Markov chains, transition operators, and credal sets (Section 2.5)**: lower and
  upper conditional expectations and probabilities (`lowerCondExpect`, `upperCondExpect`,
  `lowerCondProb`, `upperCondProb`), abstract lower and upper transition operators
  (`IsLowerTransitionOp`, `IsUpperTransitionOp`), conjugacy `U f = -L (-f)` (`conjugateOp`),
  iterated monotonicity, super- and subadditivity, and sup-norm nonexpansiveness, lower and upper
  envelope operators (`lowerTransOp`, `upperTransOp`), separately specified rows
  (`HasSeparatelySpecifiedRows`), credal Markov sets (`IsCredalMarkovSet`), and extreme-point
  attainment with row-wise tiebreaking.
- **Lower and upper reachability (Sections 3.1 & 3.4)**: upper reachability (`UpperReaches`) and
  its single-matrix characterization under convexity, the four literature definitions `(LR0)`,
  `(LR1)`, `(LR2)`, and `(LR3)` of lower reachability, equivalence `(LR0) ⇔ (LR1)` on credal
  Markov sets (`IsCredalMarkovSet.lowerReachesLR0_iff_lowerReachesLR1`), the implication chain
  `(LR3) ⇒ (LR2) ⇒ (LR1) ⇔ (LR0)`, four-state and three-state credal counterexamples separating
  `(LR0)` from `(LR2)` and `(LR2)` from `(LR3)`, four-way equivalence under closed target sets
  (`IsCredalMarkovSet.tfae_lowerReaches_of_isClosedTarget`), and equivalences with positive lower
  and upper hitting probabilities (`IsCredalMarkovSet.lowerReachesLR0_iff_lowerReachesHP`,
  `IsCredalMarkovSet.upperReaches_iff_upperHitProb_pos`).
- **Bellman characterizations of lower and upper hitting probabilities (Sections 3.2–3.3)**:
  decomposition of non-reaching sets `nonLowerReach 𝒯 A = ⋃_{T ∈ 𝒯} nonReachSet T A` and
  `nonUpperReach 𝒯 A = ⋂_{T ∈ 𝒯} nonReachSet T A`, nonlinear Bellman fixed-point equations and
  minimal nonnegative solution characterizations for `lowerHitProb` and `upperHitProb`,
  boundary-value uniqueness for `lowerHitProb`
  (`IsCredalMarkovSet.eq_lowerHitProb_of_bellman`), and uniform-non-reachability uniqueness for
  `upperHitProb` (`IsCredalMarkovSet.eq_upperHitProb_of_bellman_of_forall_nonReachSet_eq`) paired
  with a three-state credal counterexample when an interior state can self-loop
  (`exists_credal_ne_upperHitProb_of_bellman`).
- **Policy-iteration algorithms, starting points, iteration bounds, and analytical examples
  (Sections 4–6)**: iterative extreme-point algorithms for `lowerHitProb` (`IsLowerAlgoSeq`) and
  `upperHitProb` with row-wise tiebreaking (`IsUpperAlgoSeq`, `IsUpperExtremeAlgoSeq`), starting
  matrix constructions via backward `(LR1)` stabilization, relative interiors
  (`intrinsicInterior`), and extreme-point breadth-first layers, monotone convergence to
  `lowerHitProb` and `upperHitProb`, necessity of tiebreaking (`tiebreakCounterexampleCredal`),
  strict vector monotonicity vs. finite stabilization (`strictAnti_or_eventually_eq`,
  `strictMono_or_eventually_eq`), finite stabilization in strictly fewer than
  `(𝒯.extremePoints ℝ).ncard` iterations (`exists_lt_ncard_extremePoints_eq`), exact `m`-step
  worst-case tightness on parabolic credal sets (`worstCaseCredal`) for both upper and lower
  algorithms, interval characterization and two-iteration convergence of `ε`-contamination models
  (`epsContamination`, `epsSinkContamination`), and `N`-iteration backward information propagation
  on `(N + 2)`-state sparse chains (`infoPropCredal`).

Empirical Monte Carlo runtime plots and random Erdős–Rényi simulation histograms in Sections 5.1
and 6.1–6.2 (Figures 2–4, reporting average iteration counts over 1,000 simulated instances and
asymptotic matrix-multiplication exponents) are numerical observations rather than mathematical
theorems; every mathematical model, analytical identity, and concrete example in Sections 5 and 6
is formalized.

## Module Layout

| Paper Section (`arXiv:2512.16696v2`) | Lean Module | Key Contents |
|:--- |:--- |:--- |
| §§2.1–2.4 & Appendix A | `Papers/arxiv-2512.16696/PreciseChain.lean` | Path measures, `SimpleReaches`, `hitProb`, subspace restrictions, `linftyMatrixCLM`, Neumann series, closed-form `hitProb`, monotone simple paths |
| §2.5 | `Papers/arxiv-2512.16696/TransitionOperator.lean` | `lowerCondExpect`/`upperCondExpect`, `IsLowerTransitionOp`/`IsUpperTransitionOp`, `conjugateOp`, `lowerTransOp`/`upperTransOp`, `HasSeparatelySpecifiedRows`, `IsCredalMarkovSet`, extreme-point attainment & tiebreaking |
| §3.1 | `Papers/arxiv-2512.16696/Reachability.lean` | `UpperReaches`, `LowerReachesLR0`–`LowerReachesLR3`, `(LR0) ⇔ (LR1)`, separating credal examples, closed-target four-way `TFAE` |
| §§3.2 & 3.4 | `Papers/arxiv-2512.16696/LowerHitting.lean` | `lowerHitProb`, `nonLowerReach`, lower Bellman fixed-point & uniqueness, `LowerReachesHP` equivalence |
| §§4.1, 5.2.1 & 5.3 | `Papers/arxiv-2512.16696/LowerAlgorithm.lean` | `IsLowerAlgoSeq`, `(LR1)` starting matrix, `nonReachSet` invariance, antitone convergence, strict-decrease dichotomy, `< (𝒯.extremePoints ℝ).ncard` bound |
| §§3.3, 3.4 & 5.2.2 | `Papers/arxiv-2512.16696/UpperHitting.lean` | `upperHitProb`, `nonUpperReach`, relative-interior & extreme-point starting matrices, upper Bellman fixed-point, minimal solution, repaired uniqueness & counterexample |
| §§4.2, 4.2.1 & 5.3 | `Papers/arxiv-2512.16696/UpperAlgorithm.lean` | `IsUpperAlgoSeq`, `IsUpperExtremeAlgoSeq`, `nonReachSet` invariance, monotone convergence, tiebreaking & relative-interior counterexamples, `< (𝒯.extremePoints ℝ).ncard` bound |
| §5.3 | `Papers/arxiv-2512.16696/WorstCaseExamples.lean` | `worstCaseCredal` `m`-extreme-point parabolic credal set, upper and lower worst-case trajectory uniqueness and `(m - 1)`-step stabilization tightness |
| §§6.1–6.2 | `Papers/arxiv-2512.16696/ContaminationExamples.lean` | `epsContamination` & `epsSinkContamination` interval characterization and two-iteration convergence, `infoPropCredal` `N`-iteration backward propagation |
| Umbrella | `Papers/arxiv-2512.16696.lean` | Public re-export of all nine modules |
