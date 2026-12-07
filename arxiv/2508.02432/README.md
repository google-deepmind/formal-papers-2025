# Descent Sets of Cyclic Permutations in Types B and D

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kevin Liu, *Descent sets of cyclic permutations in types B and D* (`arXiv:2508.02432`).

## Formalization Notes

The following four items record minor statement discrepancies identified in the compiled preprint `main.tex` of Kevin Liu, *Descent sets of cyclic permutations in types B and D* (`arXiv:2508.02432`), together with the formally verified counterexamples and amended statements in `Papers/arxiv-2508.02432/`.

### 1. Variance of the descent statistic on $B_1$ (Theorem 2.8, `main.tex:246-248`)

- **Compiled statement**: Theorem 2.8 states that the descent statistic on $B_n$ has variance $\sigma_n^2 = (n + 1)/12$ without restricting to $n \ge 2$.
- **Counterexample**: At $n = 1$, $B_1 = \{[1], [-1]\}$ has $\mathrm{des}([1]) = 0$ and $\mathrm{des}([-1]) = 1$, so the exact variance is $1/4 \ne (1 + 1)/12 = 1/6$. Verified in `Papers.arxiv_2508_02432.variance_desStat_signedPerm_one_ne` (`BackgroundStats.lean`).
- **Formalization**: The variance formula $\sigma_n^2 = (n + 1)/12$ holds for all $n \ge 2$, formalized in `Papers.arxiv_2508_02432.variance_desStat_signedPerm`. The asymptotic normality conclusion is unaffected.

### 2. Mean of the flag major index on $B_n$ (Theorem 2.9, `main.tex:250-252`, and proof of Theorem 5.2, `main.tex:1131-1134`)

- **Compiled statement**: Theorem 2.9 states that the flag major index on $B_n$ has mean $\mu_n = n^2/4$. The proof of Theorem 5.2 (`main.tex:1131, 1134`) repeats $\mu_n = n^2/4$ and writes $(\mu_{n - 1} - \mu_n)/\sigma_n = -3(2n - 1)/\sqrt{4n^3 + 6n^2 - n}$.
- **Counterexample**: By the Carlitz bijection $\mathrm{fmaj}(\sigma) \sim \sum_{k=1}^{n} U_k$ with independent $U_k \sim \mathrm{Unif}\{0, 1, \dots, 2k - 1\}$ (specializing Chow–Mansour [CM2012, Theorem 4.1] at $r = 2$: $(rn(n+1) - 2n)/4 = n^2/2$), the true expectation is $\mu_n = n^2/2$. In particular, for $n = 1$ the expectation is $1/2 \ne 1/4$, and for $n = 2$ it is $2 \ne 1$. Verified in `Papers.arxiv_2508_02432.mean_fmajStat_signedPerm_ne_quarter` (`BackgroundStats.lean`).
- **Formalization**: The exact mean $\mu_n = n^2/2$ is proved for all $n$ in `Papers.arxiv_2508_02432.mean_fmajStat_signedPerm` (`BackgroundStats.lean`). With the corrected mean, $(\mu_{n - 1} - \mu_n)/\sigma_n = -((2n - 1)/2) / (\sqrt{4n^3 + 6n^2 - n}/6) = -3(2n - 1)/\sqrt{4n^3 + 6n^2 - n} \to 0$ as $n \to \infty$ (the ratio printed in `main.tex:1134` already matches the true mean $\mu_n = n^2/2$ rather than the misprinted $n^2/4$, which would give half that value), so both the CLT on $B_n$ (`tendstoInDistribution_fmajStat_signedPerm`) and Theorem 5.2 (`thm_CLTfmaj` in `AsymptoticNormality.lean`) hold as stated.

### 3. Position $0$ in Corollary 3.26 (`main.tex:716-718`)

- **Compiled statement**: Corollary 3.26 states that for $\pi \in \mathfrak{C}_{B, n + 1}^+$, $\mathrm{Des}(\pi) \cap [n - 1] = \mathrm{Des}(\phi(\pi))$, omitting the intersection $\cap [n - 1]$ on the right-hand side.
- **Counterexample**: Position $0$ can belong to $\mathrm{Des}(\phi(\pi))$ while $0 \notin [n - 1]$. On Example 3.4 (`main.tex:349-355`), $\pi = [2, 5, -6, -1, -3, 7, -4] \in \mathfrak{C}_{B, 7}^+$, one has $\mathrm{Des}(\pi) \cap \{1, \dots, 5\} = \{2, 4\}$ whereas $\mathrm{Des}(\phi(\pi)) = \{0, 2, 4\}$. Verified in `Papers.arxiv_2508_02432.lem_descents_preserved_literal_counterexample` (`DescentPreservation.lean`).
- **Formalization**: The positive-descent equality $\mathrm{Des}(\pi) \cap \{1, \dots, n - 1\} = \mathrm{Des}(\phi(\pi)) \cap \{1, \dots, n - 1\}$ holds for all $\pi \in \mathfrak{C}_{B, n + 1}^+$, formalized in `Papers.arxiv_2508_02432.descentSet_phi_inter_Icc` (`DescentPreservation.lean`), which suffices for Theorem 3.35 and Theorem 1.2.

### 4. Position $n$ in Theorem B.1 (`main.tex:1234-1240`)

- **Compiled statement**: Theorem B.1 part (a) states that for every $n, r \ge 1$ there exists $\Phi : \mathfrak{C}_{S, n + 1, r} \to S_{n, r}$ such that $\mathrm{Des}(\omega, \tau) \cap \{1, 2, \dots, n - 1\} = \mathrm{Des}(\Phi(\omega, \tau))$ for all $(\omega, \tau) \in \mathfrak{C}_{S, n + 1, r}$, while part (b) requires the restriction of $\Phi$ to each fixed color to be a bijection.
- **Counterexample**: In $S_{n, r}$ with $r \ge 2$, any element $(\omega', \tau')$ with $\tau'(n) \ne 0$ satisfies $n \in \mathrm{Des}(\omega', \tau')$. Because every fixed-color restriction of $\Phi$ is surjective onto $S_{n, r}$, no map satisfying part (b) can satisfy literal part (a) when $r \ge 2$ and $n \ge 1$ (as also noted in Remark B.2, `main.tex:1258-1260`, for the constructed map). General impossibility is verified in `Papers.arxiv_2508_02432.thm_Snr_literal_counterexample` and an explicit witness at $r = 2, n = 2$ in `Papers.arxiv_2508_02432.thm_Snr_literal_counterexample_witness` (`ColoredPermutations.lean`).
- **Formalization**: Intersecting the right-hand side with $\{1, \dots, n - 1\}$ yields $\mathrm{Des}(\omega, \tau) \cap \{1, \dots, n - 1\} = \mathrm{Des}(\Phi(\omega, \tau)) \cap \{1, \dots, n - 1\}$, matching the proof in `main.tex:1243-1248` and proved in `Papers.arxiv_2508_02432.thm_Snr_repaired` (`ColoredPermutations.lean`).

## Source & Attribution

- **Title**: *Descent sets of cyclic permutations in types B and D*
- **Author(s)**: Kevin Liu
- **Copyright**: Copyright © 2025 Kevin Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.02432 (`arXiv:2508.02432v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algorithms, examples, lemmas, propositions, theorems, corollaries, and appendices of `arXiv:2508.02432` are formalized inside `namespace Papers.arxiv_2508_02432` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or unproved hypotheses. Four minor statement discrepancies identified in the preprint are documented with verified counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Key Contents |
|---|---|---|
| `Defs.lean` | §2.1–2.2 | Type-$B$/$D$ statistics (`descentSet`, `desStat`, `majStat`, `negStat`, `fmajStat`), cyclic sets $\mathfrak{C}_{B,n}, \mathfrak{C}_{D,n}, \overline{\mathfrak{C}_{D,n}}$, cardinalities, Examples 2.1, 2.2, 2.5 |
| `CycleNotation.lean` | §2.1 | Signed cycle decompositions, `swapAbsVal`, `swapEntries`, `cycleDecompToSignedPerm`, Example 2.3 |
| `CanonicalCycles.lean` | §2.1, §3.1 | `singleCycleWithLastMax`, `IsCanonicalCycleDecomp`, `canonicalCycleDecomp`, `ltrMaximaSplit`, Example 2.4 |
| `AlgorithmDefs.lean` | §3.1–3.3, §4.1–4.2 | Algorithms 1 and 2 (`phi`, `Phi`, `psi`, `PsiD`, `PsiDCompl`), `OrderProperties`, `SwapProperties`, Examples 3.4, 3.5, 3.33, 3.34 |
| `InitialCycleProps.lean` | §3.1–3.2 | Initial cycle properties and base cases (`lem:algstart`, `cor:algstart`, `lem:basecase`, `lem:no_swaps`) |
| `SwapStructural.lean` | §3.2 | Structural swap invariants (`lem:continued_swaps`, `lem:SPOP1`, `lem:plus1`, `cor:plus1`, `lem:SPOP2`, `lem:SP3`, `lem:OP3`) |
| `SwapDescents.lean` | §3.2 | Descent-tracking swap invariants (`lem:removeddescent`, `lem:epsilon_orders`, `lem:removeddescent2`, `lem:removeddescent3`, `lem:SP4`, `lem:OP4`) |
| `DescentPreservation.lean` | §3.2–3.3 | Inductive order/swap theorem (`thm:order_swap`), repaired `lem:descents_preserved` + counterexample, `cor:canonical`, position-0 lemmas (`lem:nodescent0preserved`, `lem:descent0`), `thm:descents_preserved` |
| `InverseAlgorithm.lean` | §4.1 | Algorithm 2 start and reversal lemmas (`lem:alg2start`, `lem:alg2_concatenation`, `lem:sigma_false`, `lem:phi_iteration`, `lem:phi_iteration2`, `thm:inverses_no_n`, `phiEquiv`) |
| `InverseBijection.lean` | §4.2, §1 | Pre-image classification (`lem:preimages_1`, `lem:preimages_2`, `cor:preimages_2`), Type-$D$/complement inverses (`lem:inverses`), `main_thm` (`thm:main_thm`), `main_cor` (`thm:main_cor`) |
| `EulerianAndUniformCLT.lean` | §2.2 | Uniform finset/type probability measures, colored Eulerian polynomials and real-rootedness CLT, independent uniform-block sum CLT |
| `BackgroundStats.lean` | §2.2 | Convergence in probability and distribution, Slutsky's theorem (`thm:Slutsky`), exact means/variances and CLTs for `des` and `fmaj` on $B_n$ (`thm:CM`, `thm:CM2`, with $n=1$ and mean counterexamples) |
| `CyclicPatterns.lean` | §2.2 | Consecutive-pattern averages and marginal uniformity on cyclic permutations |
| `CyclicMoments.lean` | §2.2, App. B | Exact first and second moment agreement on cyclic sets for $n \ge 5$ (`thm:CLLSY`, `thm:CLLSY2`, and colored cyclic moments) |
| `ColoredEulerianCLT.lean` | §2.2, App. B | Colored permutations $S_{n, r} = \mathbb{Z}_r \wr S_n$, colored statistics, colored Carlitz bijection, exact means/variances and CLTs on $S_{n, r}$ |
| `AsymptoticNormality.lean` | §5, §1 | Pushforward laws of `Phi` and asymptotic normality of `des` and `fmaj` on $\mathfrak{C}_{B,n}, \mathfrak{C}_{D,n}, \overline{\mathfrak{C}_{D,n}}$ (`thm_CLTdes`, `thm_CLTfmaj`, `thm_CLT`) |
| `ReductionToElizalde.lean` | App. A, §1 | Positive-entry reductions (`obs_reduction1`, `obs_reduction2`, `obs_reduction3`), unsigned Algorithm 3 (`elizaldePhi`), and Elizalde's bijection (`thm_elizalde`) |
| `ColoredPermutations.lean` | App. B | Colored cyclic bijection (`phiColored`, `thm_Snr_repaired` + counterexamples), Remark B.2 difference bounds, and colored cyclic CLT (`thm_coloredCLT`) |
