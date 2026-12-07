# Equivalence of Halting Problem to Convergence of Power Series (`arXiv:2509.16270v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains the Lean 4 formalization of Antonio Joaquim Fernandes, *Equivalence of
Halting Problem to Convergence of Power Series* (`arXiv:2509.16270v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). **Note:** **Theorems 4, 5, and 6** of
`arXiv:2509.16270v1` are irreparably false as stated under the paper's standing assumptions; this
formalization proves all sound definitions, constructions, and results (Sections 2–3 and the
logically independent Corollary 3) and commits standard-Lean-axioms disproofs of Theorems 4, 5, and
6 together with standing-hypothesis non-vacuity witnesses (see `## Formalization Notes` below).

## Source & Attribution

- **Title**: *Equivalence of Halting Problem to Convergence of Power Series*
- **Author(s)**: Antonio Joaquim Fernandes
- **Copyright**: Copyright © 2025 Antonio Joaquim Fernandes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.16270 (`arXiv:2509.16270v1`); arXiv cs.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Three central theorems in Sections 4 and 5 of `arXiv:2509.16270v1` (Theorems 4, 5, and 6) are
false under all standing and local hypotheses of the paper and are formally disproved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All remaining compiled results
in `arXiv:2509.16270v1` are formalized in full (zero downstream omissions): Theorem 6 (whose proof
cites Theorem 5) is itself directly disproved, and Corollary 3 (`main.tex:383–385`, undecidability
of convergence of arbitrary computable power series) is logically independent of Theorems 4–6 and is
proved directly from Section 3.

### 1. Section 2.3, Definition 9(3) and Theorem 2 (`main.tex:143–166`, `arXiv:2509.16270v1`)

In Type-2 computable analysis, a total computable function $\mathbb{N} \times \mathbb{R} \to \mathbb{N}$
must be constant in the real argument on any connected domain $[0, R)$. Accordingly, Definition 9(3)
and Theorem 2 are formalized in `Papers.arxiv_2509_16270.Preliminaries` via both the pointwise rate
predicate `HasDiskConvergenceRate` ($N : \mathbb{N} \to \mathbb{R} \to \mathbb{N}$, matching
Algorithm 1 `effectivePartialSum`) and the uniformly computable rational-radius convergence rate
`HasComputableRatDiskConvergenceRate` ($N : \mathbb{N} \times \mathbb{Q} \to. \mathbb{N}$),
proved in `theorem2_exists_computable_rat_convergence_rate` whenever $R > 0$ is computable and
$M : \mathbb{N} \to \mathbb{N}$ is computable (covering every compact $K \subset \{|z| < R\}$ by a
rational closed disk $|z| \le q < R$).

### 2. Section 4.1, Theorem 4 (`main.tex:280–299`, `arXiv:2509.16270v1`)

- **Source claim**: For a computable real power series $S(z) = \sum_{n=0}^{\infty} a_n z^n$
  evaluated at $z = 1$, program $Q$ iterates over $N = 1, 2, 3, \ldots$, computes
  $S_N(1) = \sum_{n=0}^{N} a_n$, and halts if $|S_N(1)| > N$. Theorem 4 (`main.tex:291–299`)
  claims: *"If $S(1)$ diverges, then $Q$ halts. If $S(1)$ converges, then $Q$ may not halt."* The
  proof (`main.tex:296`) argues: *"If $S(1)$ diverges, the partial sums $S_N(1)$ are unbounded.
  Thus, eventually $|S_N(1)| > N$ for some $N$, causing $Q$ to halt."*
- **Mathematical analysis**:
  1. A divergent computable series need not have unbounded partial sums: for $a_n = (-1)^n$,
     $S(1)$ diverges while $|S_N(1)| \le 1 \le N$ for all $N \ge 1$, so $Q$ never halts.
  2. Even when $S(1)$ diverges with unbounded partial sums $S_N(1) \to \infty$, its partial sums
     need not exceed the linear threshold $N$: for $a_0 = 0$ and $a_n = 1/2$ ($n \ge 1$),
     $S_N(1) = N / 2 \to \infty$, yet $|S_N(1)| = N / 2 \le N$ for all $N \ge 1$, so $Q$ never
     halts.
  3. Conversely, a convergent computable series can still trigger $Q$: for $a_0 = 2$ and $a_n = 0$
     ($n \ge 1$), $S(1) = 2$ converges while $|S_1(1)| = 2 > 1$, so $Q$ halts at $N = 1$.
- **Lean 4 formalization** (`Papers/arxiv_2509_16270/PowerSeriesToHalting.lean`):
  - Sound parts: `theorem4_converges_partialSums_bounded`,
    `theorem4_converges_eventually_not_triggers`, and `theorem4_converges_may_not_halt`.
  - Disproofs and counterexamples:
    `Papers.arxiv_2509_16270.refute_theorem4_divergent_implies_programQ_halts`,
    `Papers.arxiv_2509_16270.refute_theorem4_unbounded_implies_programQ_halts`,
    `Papers.arxiv_2509_16270.refute_theorem4_program_form`,
    `Papers.arxiv_2509_16270.counterexample_theorem4_diverges_bounded_not_halts`,
    `Papers.arxiv_2509_16270.counterexample_theorem4_diverges_unbounded_not_halts`, and
    `Papers.arxiv_2509_16270.counterexample_theorem4_converges_but_halts`, with standing-hypothesis
    non-vacuity `Papers.arxiv_2509_16270.nonvacuity_section4_computable_real_series`.

### 3. Section 4.1, Theorem 5 (`main.tex:303–361`, `arXiv:2509.16270v1`)

- **Source claims**:
  1. Theorem 5 (`main.tex:303–309`) asserts the existence of a computable transformation taking any
     computable power series $S(z)$ to a program $P_S$ such that $S(1)$ converges iff $P_S$ does
     not halt, and $S(1)$ diverges iff $P_S$ halts.
  2. Step 2(b)–(c) (`main.tex:334–343`) defines $P_S$ by checking, for $k = 1, 2, 3, \ldots$,
     whether there exists $N \le k$ such that $|S_m(1) - S_n(1)| < 2^{-k}$ for all $m, n$ with
     $N \le m, n \le k$, and halting if no such $N$ exists.
  3. Steps 1 and 4 (`main.tex:317–321` and `main.tex:355–358`) assert that the convergence condition
     $\forall \epsilon > 0\,\exists N \in \mathbb{N}\,\forall m, n \ge N,\,|S_m(1) - S_n(1)| < \epsilon$
     is $\Pi_2$, concluding that $\{\text{convergent power series at } z = 1\} \in \Pi_2$ and
     $\{\text{divergent power series at } z = 1\} \in \Sigma_2$.
- **Mathematical analysis**:
  1. **Impossibility of Theorem 5**: For any program $P$ and input $x$, the uniformly computable
     flipped halting series $b_{P, x}(n) = 1 - f_{P, x}(n) \in \{0, 1\}$ converges at $z = 1$ iff
     $P(x)\downarrow$. Composing this with a computable (or partial computable on valid series codes)
     transformation $T$ satisfying Theorem 5 would yield a many-one reduction from the complement of
     the Halting Problem $\overline{K}$ to the Halting Problem $K$, contradicting that $\overline{K}$
     is not recursively enumerable. Reversing the halting polarity fails symmetrically via the
     Section 3 halting series $a_{P, x}(n) = f_{P, x}(n) \cdot n!$, which converges at $z = 1$ iff
     $P(x)\uparrow$.
  2. **Failure of the literal Step 2(b) algorithm**: Taking $N = k \le k$ restricts $N \le m, n \le k$
     to $m = n = k$, where $|S_k(1) - S_k(1)| = 0 < 2^{-k}$ holds unconditionally for every series
     and every $k \ge 1$; hence the literal algorithm never halts on any input.
  3. **Arithmetical-hierarchy misclassification (Steps 1 & 4)**: The Cauchy criterion has three
     alternating unbounded quantifiers ($\forall \exists \forall$, i.e., $\Pi^0_3$). By constructing
     a uniform computable reduction from $\emptyset''$ (`Set.jump^[2] ∅`, which is
     $\Sigma^0_2$-complete) to convergence of computable power series at $z = 1$, convergence at
     $z = 1$ is $\Sigma^0_2$-hard and therefore not $\Pi^0_2$ (and not $\Delta^0_2$), and
     divergence at $z = 1$ is not $\Sigma^0_2$.
- **Lean 4 formalization** (`PowerSeriesToHalting.lean`, `Sigma2Reduction.lean`,
  `EquivalenceAndUndecidability.lean`):
  - Impossibility of Theorem 5: `Papers.arxiv_2509_16270.refute_theorem5_no_computable_reduction`,
    `Papers.arxiv_2509_16270.refute_theorem5_no_partrec_reduction`,
    `Papers.arxiv_2509_16270.refute_theorem5_opposite_polarity`,
    `Papers.arxiv_2509_16270.refute_theorem5_no_computable_reduction_complex`, and
    `Papers.arxiv_2509_16270.refute_theorem5_no_partrec_reduction_complex`.
  - Literal Step 2(b) disproof: `Papers.arxiv_2509_16270.counterexample_theorem5_step2_literal_never_halts`.
  - Steps 1 & 4 hierarchy disproofs: `exists_sigma2_series_reduction`,
    `Papers.arxiv_2509_16270.refute_theorem5_step4_not_pi2_sigma2`, and
    `Papers.arxiv_2509_16270.refute_theorem5_step4_canonical_not_pi2_sigma2`, with
    standing-hypothesis non-vacuity
    `Papers.arxiv_2509_16270.nonvacuity_section4_computable_real_series` and
    `Papers.arxiv_2509_16270.nonvacuity_section5_code_sets`.

### 4. Section 5, Theorem 6 (`main.tex:365–381`, `arXiv:2509.16270v1`)

- **Source claim**: Theorem 6 (`main.tex:365–381`) asserts that (1) the Halting Problem,
  (2) determining whether an arbitrary power series converges at $z \neq 0$, and (3) determining
  whether an arbitrary power series converges at $z = 1$ are equivalent in computational difficulty,
  citing the reductions of Sections 3 and 4 (with a minor cross-reference numbering shift in
  `main.tex:375–378` citing "Sections 4 and 5" instead of Sections 3 and 4).
- **Mathematical analysis**: Because the reverse reduction of Theorem 5 does not exist—and indeed
  $\emptyset''$ many-one reduces simultaneously to computable power series convergence at $z = 1$,
  at any fixed $z_0 \neq 0$, at some $z \neq 0$, and everywhere on $\mathbb{C}$—each of these
  convergence problems has Turing degree strictly above the Halting Problem ($\emptyset' <_T
  \emptyset'' \le_T \text{Conv}$), whereas the Halting Problem has Turing degree $\emptyset'$. Thus
  none of these convergence problems is equivalent to the Halting Problem under either Turing
  reducibility (`≤ᵀ`) or many-one reducibility (`≤₀`). By contrast, Corollary 3 (`main.tex:383–385`,
  undecidability of convergence for arbitrary computable power series) is true and logically
  independent of Theorems 4–6, following directly from the valid Section 3 reduction.
- **Lean 4 formalization** (`EquivalenceAndUndecidability.lean`):
  - Disproofs of Theorem 6:
    `Papers.arxiv_2509_16270.refute_theorem6_not_turingEquivalent_haltingProblem`,
    `Papers.arxiv_2509_16270.theorem6_strict_turing_hierarchy`,
    `Papers.arxiv_2509_16270.refute_theorem6_fixed_nonzero`, and
    `Papers.arxiv_2509_16270.refute_theorem6_everywhere`, with standing-hypothesis non-vacuity
    `Papers.arxiv_2509_16270.nonvacuity_section5_code_sets`.
  - Sound & independent Corollary 3: `corollary3_undecidable_arbitrary_real_series_at_one`,
    `corollary3_undecidable_arbitrary_complex_series_at_one`,
    `corollary3_undecidable_arbitrary_complex_series_nonzero`,
    `corollary3_undecidable_convergentRealSeriesAtOneCodes`,
    `corollary3_undecidable_convergentComplexSeriesAtOneCodes`,
    `corollary3_undecidable_convergentComplexSeriesNonzeroCodes`, and
    `corollary3_undecidable_convergentComplexSeriesEverywhereCodes`.

## Overview & Scope

1. **Section 2 (Preliminaries)**:
   - Formalizes the Gödel numbering of programs (`Nat.Partrec.Code`), the universal interpreter,
     recursive enumerability of all programs, halting ($P(x)\downarrow$) and divergence
     ($P(x)\uparrow$), the Halting Problem (`HaltingProblem`), and Turing's undecidability theorem
     (**Theorem 1**, `turing_halting_problem_undecidable`).
   - Formalizes complex power series, the Cauchy–Hadamard radius of convergence, computable real and
     complex numbers via `Computability.cauchyRepReal` and `Computability.cauchyRepComplex`,
     effective pointwise and uniform convergence, **Theorem 2** (including the uniform partial
     recursive rational-radius convergence rate `theorem2_exists_computable_rat_convergence_rate`),
     and **Algorithm 1** (`effectivePartialSum`).
2. **Canonical Series Codes (`SeriesCodes.lean`)**:
   - Defines Gödel-numbered `Nat.Partrec.Code` encodings `IsRealSeriesCode` and
     `IsComplexSeriesCode` characterizing `(Representation.natRep, cauchyRepReal)`- and
     `(Representation.natRep, cauchyRepComplex)`-computable coefficient sequences, with uniform s-m-n
     code builders for computable rational families and standing-hypothesis non-vacuity witnesses.
3. **Section 3 (From Halting to Power Series)**:
   - Formalizes the primitive recursive step-bounded execution tracker $f(n) \in \{0, 1\}$ via
     `Nat.Partrec.Code.evaln` and the factorial-weighted coefficients $a_n = f(n) \cdot n!$.
   - Proves **Theorem 3** (`theorem3_halting_power_series_dichotomy`): if $P(x)\uparrow$, then
     $S(z) = 0$ converges everywhere ($R = \infty$); if $P(x)\downarrow$, then $S(z)$ converges only
     at $z = 0$ and diverges for all $z \neq 0$ via the ratio test ($R = 0$).
   - Proves **Corollaries 1 and 2**: convergence of $S(z)$ at some $z \neq 0$ (or at $z = 1$) is
     equivalent to $P(x)\uparrow$ and is undecidable.
4. **Sections 4 & 5 (From Power Series to Halting, Disproofs of Theorems 4–6, and Corollary 3)**:
   - Formalizes the sound definitions and valid intermediate facts of Section 4 (program $Q$,
     boundedness of convergent partial sums, Cauchy criteria) and proves the literal disproofs of
     **Theorem 4**, **Theorem 5** (including Step 2(b) and Steps 1 & 4), and **Theorem 6**.
   - Proves the sound, logically independent **Corollary 3** (undecidability of convergence for
     arbitrary computable real and complex power series at $z = 1$, at some $z \neq 0$, and
     everywhere on $\mathbb{C}$) directly from Section 3.

## Module Structure

| Paper Section | Lean 4 Module | Main Declarations |
| :--- | :--- | :--- |
| General computable complex power series | `PaperLib.Computability.ComputableAnalysis.PowerSeries` | `cauchyRepComplex`, `powerSeriesPartialSum`, `PowerSeriesConvergesAt`, `EffectivelyConvergesTo`, `EffectivelyUniformlyConvergesOn`, `effective_powerSeries_uniformConvergence_closedBall`, `effective_powerSeries_uniformConvergence_of_isCompact` |
| Section 2 (Preliminaries, Definitions 1–9, Theorems 1–2, Algorithm 1) | `Papers.arxiv_2509_16270.Preliminaries` | `programEncode`, `programDecode`, `exists_universal_program`, `rePred_programSet`, `ProgramHalts`, `ProgramDiverges`, `HaltingProblem`, `turing_halting_problem_undecidable`, `powerSeriesSum`, `powerSeriesRadius`, `powerSeriesRadius_inv_eq_limsup`, `IsComputableReal`, `IsEffectivelyComputablePowerSeriesOn`, `HasDiskConvergenceRate`, `HasComputableRatDiskConvergenceRate`, `theorem2_effective_convergence_criterion`, `theorem2_hasDiskConvergenceRate`, `theorem2_exists_computable_rat_convergence_rate`, `effectivePartialSum`, `norm_effectivePartialSum_sub_powerSeriesSum_lt` |
| Canonical Gödel-numbered series codes & Section 2.3 witness | `Papers.arxiv_2509_16270.SeriesCodes` | `IsRealSeriesCode`, `isRealSeriesCode_unique`, `exists_isRealSeriesCode_iff`, `IsComplexSeriesCode`, `isComplexSeriesCode_unique`, `exists_isComplexSeriesCode_iff`, `exists_computable_realSeriesCode_of_rat`, `exists_computable_complexSeriesCode_of_rat`, `nonvacuity_computable_series_codes`, `nonvacuity_section2_theorem2_and_algorithm1` |
| Section 3 (From Halting to Power Series, Theorem 3, Corollaries 1–2) | `Papers.arxiv_2509_16270.HaltingToPowerSeries` | `haltedByStep`, `executionTracker`, `primrec_executionTracker`, `firstHaltingStep`, `haltingSeriesCoeffNat`, `haltingSeriesCoeff`, `exists_haltingSeriesRealCode`, `exists_haltingSeriesComplexCode`, `haltingPowerSeries`, `theorem3_nonhalting_sum_eq_zero_and_converges_everywhere`, `theorem3_halting_ratio_identity`, `theorem3_halting_ratio_tendsto_atTop`, `theorem3_halting_radius_eq_zero`, `theorem3_halting_converges_iff_eq_zero`, `theorem3_halting_power_series_dichotomy`, `corollary1_converges_some_nonzero_iff_programDiverges`, `corollary1_converges_at_one_iff_programDiverges`, `corollary1_manyOneEquiv_programDiverges`, `corollary1_decidability_equivalence`, `corollary2_undecidable_converges_some_nonzero` |
| Section 4 (Program $Q$, Cauchy Criterion, Disproofs of Theorems 4 & 5) | `Papers.arxiv_2509_16270.PowerSeriesToHalting` | `realSeriesPartialSum`, `RealSeriesConvergesAtOne`, `ProgramQHalts`, `exists_programQ_code`, `exists_computable_programQ_code`, `theorem4_converges_partialSums_bounded`, `theorem4_converges_eventually_not_triggers`, `theorem4_converges_may_not_halt`, `counterexample_theorem4_diverges_bounded_not_halts`, `counterexample_theorem4_diverges_unbounded_not_halts`, `counterexample_theorem4_converges_but_halts`, `nonvacuity_section4_computable_real_series`, `refute_theorem4_divergent_implies_programQ_halts`, `refute_theorem4_unbounded_implies_programQ_halts`, `refute_theorem4_program_form`, `realSeriesConvergesAtOne_iff_eps_cauchy`, `realSeriesConvergesAtOne_iff_dyadic_cauchy`, `counterexample_theorem5_step2_literal_never_halts`, `flippedHaltingSeries`, `refute_theorem5_no_computable_reduction`, `refute_theorem5_no_partrec_reduction`, `refute_theorem5_opposite_polarity`, `refute_theorem5_no_computable_reduction_complex`, `refute_theorem5_no_partrec_reduction_complex` |
| Section 5, Part 1 (Canonical Code Sets & $\emptyset''$-Reduction) | `Papers.arxiv_2509_16270.Sigma2Reduction` | `ConvergentRealSeriesAtOneCodes`, `ConvergentComplexSeriesAtOneCodes`, `ConvergentComplexSeriesNonzeroCodes`, `ConvergentComplexSeriesEverywhereCodes`, `encodedCodeSet`, `haltingProblemNat`, `oneOneEquiv_haltingProblemNat_haltingProblem`, `manyOneEquiv_haltingProblemNat_jump`, `turingEquivalent_haltingProblemNat_jump`, `exists_sigma2_series_reduction` |
| Section 5, Part 2 (Disproof of Theorem 5 Step 4 & Theorem 6, Corollary 3) | `Papers.arxiv_2509_16270.EquivalenceAndUndecidability` | `refute_theorem5_step4_not_pi2_sigma2`, `refute_theorem5_step4_canonical_not_pi2_sigma2`, `refute_theorem6_not_turingEquivalent_haltingProblem`, `theorem6_strict_turing_hierarchy`, `refute_theorem6_fixed_nonzero`, `refute_theorem6_everywhere`, `corollary3_undecidable_arbitrary_real_series_at_one`, `corollary3_undecidable_arbitrary_complex_series_at_one`, `corollary3_undecidable_arbitrary_complex_series_nonzero`, `corollary3_undecidable_convergentRealSeriesAtOneCodes`, `corollary3_undecidable_convergentComplexSeriesAtOneCodes`, `corollary3_undecidable_convergentComplexSeriesNonzeroCodes`, `corollary3_undecidable_convergentComplexSeriesEverywhereCodes`, `nonvacuity_section5_code_sets` |
| Root export | `Papers.arxiv_2509_16270` | Re-exports `Preliminaries`, `SeriesCodes`, `HaltingToPowerSeries`, `PowerSeriesToHalting`, `Sigma2Reduction`, and `EquivalenceAndUndecidability` |
