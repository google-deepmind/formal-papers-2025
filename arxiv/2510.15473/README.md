# (Almost) Perfect Discrete Iterative Load Balancing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"(Almost) Perfect Discrete Iterative Load Balancing"* by Petra Berenbrink,
Robert Elsässer, Tom Friedetzky, Hamed Hosseinpour, Dominik Kaaser, Peter Kling, and Thomas
Sauerwald (`arXiv:2510.15473v1`, `Camera-Ready-arXiv-long.tex`).

## Formalization Notes

The items below document factual discrepancies verified against the compiled LaTeX source
`Camera-Ready-arXiv-long.tex` (`arXiv:2510.15473v1`). All
formalized counterexamples and amended theorems use standard Lean axioms only (`propext`,
`Classical.choice`, `Quot.sound`).

1. **Omitted condition $\kappa \le \delta$ in Lemma 6 (`Camera-Ready-arXiv-long.tex:1098-1108`, `arXiv:2510.15473v1`)**:
   The stated inequality asserts
   $$
   \mathbb{P}\!\left[\left|\sum_{w \in V} a_w X_w^{(t)} - \overline{x}\right| \ge \delta \;\middle|\; (\mathbf{M}^{(s)})_{s=1}^t\right]
   \le 2 \exp\!\left(-\frac{(\delta - \kappa)^2}{4 \|a\|_2^2}\right)
   $$
   for every $\delta > 0$ and any $(K, \kappa)$-smoothing sequence with $K > \kappa$. However, when
   $0 < \delta < \kappa$, $(\delta - \kappa)^2$ increases as $\delta \to 0^+$ rather than remaining
   monotone, causing the bound to fail even on a finite connected graph.
   - **Disproof & Counterexample (`Papers/arxiv_2510_15473/Errata.lean`)**: On the connected
     complete graph `(⊤ : SimpleGraph (Fin 3))` with $K = 20$, $\kappa = 10$, $t = 2$, initial
     load vector $x^{(0)} = (20, 20, 0)$, stochastic weights $a = (1, 0, 0)$, $\delta = 1$,
     matchings $\{0, 2\}$ in round $1$ and $\{1, 2\}$ in round $2$, and the fair infinite-product
     coin measure `cexCoinMeasure`, every realization yields $X^{(2)} = (10, 15, 15)$ (all matched
     load sums are even), so $|X_0^{(2)} - 40/3| = 10/3 \ge 1$ holds with probability
     $1 > 2 \exp(-81/4)$. Formalized by:
     - `Papers.arxiv_2510_15473.chernoffBound_unguarded_counterexample` (concrete witness
       satisfying all standing and local hypotheses without $\kappa \le \delta$),
     - `Papers.arxiv_2510_15473.chernoffBound_unguarded_false` (negation of the literal
       unguarded universal statement), and
     - `Papers.arxiv_2510_15473.chernoffBound_hypotheses_inhabited` (joint satisfiability witness
       including $\kappa \le \delta$).
   - **Repair (`Papers/arxiv_2510_15473/Concentration.lean`)**: Adding the hypothesis `κ ≤ δ`
     repairs the lemma (`Papers.arxiv_2510_15473.chernoffBound_standard` and
     `Papers.arxiv_2510_15473.chernoffBound_hs`), and all downstream applications in the paper
     satisfy $\kappa \le \delta$ (in Section 3, line 805, $\kappa = 1/(2n) \le 1/4$ renders the
     right-hand side $> 1$ for $\delta < \kappa$).

2. **Missing diagonal case in the definition of $\mathbf{M}^{(t)}$ (`Camera-Ready-arXiv-long.tex:683`, `arXiv:2510.15473v1`)**:
   Line 683 specifies $\mathbf{M}_{u,v}^{(t)} := 1/2$ for $u \neq v$ matched, $\mathbf{M}_{u,v}^{(t)} := 0$
   for $u \neq v$ unmatched, and $\mathbf{M}_{u,u}^{(t)} := 1$ for $u$ unmatched, omitting the
   diagonal entry $\mathbf{M}_{u,u}^{(t)} := 1/2$ when $u$ is matched. This entry is required for
   $\mathbf{M}^{(t)}$ to be doubly stochastic and is used in lines 1022, 1183, and 2379. We include
   $\mathbf{M}_{u,u}^{(t)} = 1/2$ for matched $u$ in `Papers.arxiv_2510_15473.balancingMatrix`
   (`Papers/arxiv_2510_15473/Model.lean`).

3. **Index typo in $\mathcal{G}_2$ (`Camera-Ready-arXiv-long.tex:2243`, `arXiv:2510.15473v1`)**:
   Line 2243 writes $\mathcal{G}_2 := \{\mathrm{discr}(X^{(t_1)}) \le 4\}$, whereas lines 2241 and
   2244–2246 define $t_2$ and apply Lemma 17 to obtain $\mathrm{discr}(X^{(t_2)}) \le 4$.
   The formalization uses $X^{(t_2)}$ in `Papers.arxiv_2510_15473.mainResult_discr4_standard`
   (`Papers/arxiv_2510_15473/MainResults.lean`).

4. **Intermediate sign/threshold slips in proofs (`Camera-Ready-arXiv-long.tex:1110, 2258, 2545`, `arXiv:2510.15473v1`)**:
   - Line 2545 (proof of the second-norm expansion observation in Appendix A) writes $-1/n^2$ inside the
     expanded sum before recovering $+1/n$ on line 2546 (`rowDistSqUniform_eq_rowNormSq_sub_inv` in
     `Papers/arxiv_2510_15473/ProcessProperties.lean`).
   - Line 1110 (derivation of Corollary 1) writes $\delta = \sqrt{12 \log n}$
     even though the statement has $\sqrt{48 \log n} + 1$; taking $\delta = \sqrt{12 \log n} + 1/2$
     satisfies $\kappa = 1 \le \delta$ and $(\delta - 1)^2 \ge 8 \log n$ for all $n \ge 2$
     (`disc32_standard` in `Papers/arxiv_2510_15473/Concentration.lean`).
   - Line 2258 (proof of Theorem 2.1) sets $\delta := c/2$ when invoking
     Lemma 18, which requires $\delta < 1/2$; setting
     $\delta := \min(c/4, 1/4)$ handles arbitrary $c > 0$ uniformly while obtaining the stated
     exponent $1 - c$ (`mainResult_standard` in `Papers/arxiv_2510_15473/MainResults.lean`).

5. **Roundwise independence in $(\tau_g, \tau_l)$-good matching sequences (`Definition 2` & `Theorem 2.1`, `Camera-Ready-arXiv-long.tex:703-710, 723-747, 1885, 2236-2263`, `arXiv:2510.15473v1`)**:
   Equations `(2.1)`–`(2.2)` in Definition 2 (`Camera-Ready-arXiv-long.tex:703-710`) state only marginal mixing bounds on every window of length $\tau_g$ or $\tau_l$, which are formalized literally by `Papers.arxiv_2510_15473.IsMarginallyGoodMatchingSeq` (`Papers/arxiv_2510_15473/Model.lean:838-845`). However, the paper's proofs explicitly rely on independence across disjoint time intervals: Claim 2 (`Camera-Ready-arXiv-long.tex:1885`) equates $\mathbf{Pr}^{(e(k-1))}[\overline{\Gamma_\ell^{(e(k))}(u)} \mid \Gamma_g^{(e(k-1))}]$ with $\mathbf{Pr}^{(e(k-1))}[\overline{\Gamma_\ell^{(e(k))}(u)}]$ because the two events concern disjoint intervals, and the proof of Theorem 2.1 (`Camera-Ready-arXiv-long.tex:2236-2263`) restarts Lemmas 16–18 at $t_0, t_1, t_2$ conditional on past events $\mathcal{G}_0, \mathcal{G}_1, \mathcal{G}_2$. Accordingly, `Papers.arxiv_2510_15473.IsGoodMatchingSeq` (`Papers/arxiv_2510_15473/Model.lean:864-870`, used in `MainResults.lean`, `LinearTokens.lean`, `PhaseBounds.lean`, and `ConstantDiscrepancy.lean`) adds mutual roundwise independence (`iIndepFun M P`), matching validity, and measurability on top of `IsMarginallyGoodMatchingSeq`. All three concrete models in Section 2.3—deterministic balancing circuits (`IsBalancingCircuitModel`), mutually independent random matchings (`IsRandomMatchingModel`), and asynchronous single-edge matchings (`IsAsyncModel`)—satisfy `IsGoodMatchingSeq`, while Lemma 19 (`tauGlobalSmoothing_prob_ge_marginal` in `MainResults.lean`) is proved from `IsMarginallyGoodMatchingSeq` alone without `iIndepFun M P`.

6. **Explicit $1 \le K$ and large-$n$ thresholds (`Theorem 2.1` & `Corollaries 2–3`, `Camera-Ready-arXiv-long.tex:723-740, 2277-2347`, `arXiv:2510.15473v1`)**:
   Theorem 2.1 and Corollaries 2–3 state asymptotic $O(\cdot)$ round bounds for large $n$ and initial discrepancy $K$. In the formalization, `mainResult_standard` and `mainResult_hs` (`Papers/arxiv_2510_15473/MainResults.lean:972-1061`), together with `corBC_*`, `corRM_*`, and `corAsync_*` (`ConcreteModels.lean`, `RandomAsyncModels.lean`), make explicit the condition $1 \le K$ (ensuring $\log(Kn)/\log n \ge 1$ so the round-count upper bound is positive and dominates $\tau_g$, whereas $\log(Kn) < 0$ when $K < 1/n$) and explicit large-$n$ thresholds ($10^{14} \le \log n$, $\min(c/4, 1/4)\log\log n \ge 20$, and $32\log\log n \le (\log n)^{\min(c/4, 1/4)}$); the existential theorems `exists_mainResult_standard`, `exists_mainResult_hs`, `exists_corBC_*`, `exists_corRM_*`, and `exists_corAsync_*` discharge these thresholds asymptotically for all $n \ge n_0(c)$.

## Source & Attribution

- **Title**: *(Almost) Perfect Discrete Iterative Load Balancing*
- **Author(s)**: Petra Berenbrink, Robert Elsässer, Tom Friedetzky, Hamed Hosseinpour, Dominik Kaaser, Peter Kling, Thomas Sauerwald
- **Copyright**: Copyright © 2025 Petra Berenbrink, Robert Elsässer, Tom Friedetzky, Hamed Hosseinpour, Dominik Kaaser, Peter Kling, Thomas Sauerwald (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.15473 (`arXiv:2510.15473v1`); arXiv cs.DC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Axioms**: Every declaration across all 21 modules in `Papers/arxiv_2510_15473/` is proved
  with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
  building on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (such as `SimpleGraph`,
  `Subgraph.IsMatching`, `doublyStochastic`, `Measure.infinitePi`, `CourantFischer`, `Azuma`, and
  `VanRyzin`).
- **Discrepancy Formalization notes & Repairs**: Lemma 6 (`Camera-Ready-arXiv-long.tex:1098-1108`)
  omits the lower guard $\kappa \le \delta$; we formalize a concrete `Fin 3` counterexample and
  disproof of the unguarded statement in `Papers/arxiv_2510_15473/Errata.lean` and prove the
  amended inequality requiring $\kappa \le \delta$ in `Papers/arxiv_2510_15473/Concentration.lean`.
  See `## Formalization Notes` for all verified source discrepancies, including roundwise
  independence in `IsGoodMatchingSeq` and the explicit $1 \le K$ and large-$n$ thresholds.
- **Conditioning Convention for $\mathcal{L}^{(e(k))}(u)$**: In the definition of the good event $\mathcal{L}^{(e(k))}(u)$
  (`Camera-Ready-arXiv-long.tex:1537-1551`), $\mathcal{L}^{(e(k))}(u)$ conditions on the
  round-$e(k-1)$ configuration and $\Gamma_\ell^{(e(k))}(u)$ for every token located at $u$ at
  round $e(k-1)$, keeping $\mathcal{L}^{(e(k))}(u)$ $\mathfrak{F}^{(e(k-1))}$-measurable so that
  Claim 1, Lemma 12, and Claim 3
  hold unconditionally as stated.
- **Coverage**: All formalizable definitions, lemmas, propositions, theorems, and corollaries in
  Sections 2 and 4–7 and Appendix A of `Camera-Ready-arXiv-long.tex` are proved for both the
  standard discrete load balancing process (`standardRun`) and the height-sensitive token process
  (`hsRun`), including Section 2.3 corollaries for the balancing circuit, random matching, and
  asynchronous (single-edge) models (with both explicit large-$n$ thresholds and existential
  $O(\cdot)$ formulations, plus concrete non-degenerate `Measure.infinitePi` joint witnesses in
  `Witnesses.lean`). Simplified overview versions in Section 3 are covered by the full results
  in Sections 4–5; literature survey comparisons (Section 1, Table 1) and open problems
  (Section 4) are prose discussion.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2510_15473` across the 21 leaf modules in
`Papers/arxiv_2510_15473/`:

1. `Model.lean` — Load vectors, `discr`/`natDiscr`, `avgLoad`, matching `balancingMatrix`,
   `matrixProd`, `standardRun`, `hsRun`, `(K, ε)`-smoothing (`IsSmoothingSeq`), marginal and
   roundwise-independent `(τ_g, τ_l)`-good matching sequences (`IsMarginallyGoodMatchingSeq`,
   `IsGoodMatchingSeq`), spectral parameters (`symSpectralParam`, `matrixSpectralParam`),
   `diffusionMatrix`, and the balancing circuit / random matching / asynchronous models.
2. `ProcessProperties.lean` — Appendix A tools (Theorem 9.1,
   Lemma 21, subadditivity, flip symmetry, upper/lower discrepancy relation,
   second-norm expansion and intermediate bounds, monotonicity, and the $\tau_g$-to-smoothing relation).
3. `Errata.lean` — `Fin 3` counterexample (`chernoffBound_unguarded_counterexample`,
   `chernoffBound_unguarded_false`) and joint satisfiability witness
   (`chernoffBound_hypotheses_inhabited`) for unguarded Lemma 6.
4. `HeightProcess.lean` — Section 2.1 & Appendix A.1 (Lemma 20: non-increasing
   token height and single-token random walk transition matrix).
5. `SpectralModels.lean` — Section 2.3 & Appendix A.3 spectral decay and smoothing bounds
   (Lemma 22, Lemma 23, Theorem 9.2,
   asynchronous-to-random-matching reduction).
6. `ProcessCoupling.lean` — Canonical `Measure.infinitePi` coin spaces (`fairCoinPi`,
   `fairStdCoinPi`) and equal-law coupling between `hsRun` and `standardRun`.
7. `ProcessShift.lean` — Semigroup restart, shift invariance, and equal-law process transfer.
8. `NegativeAssociation.lean` — Section 4.1 (Lemma 5: height-sensitive negative
   association via product-weight supermartingales).
9. `ErrorMartingale.lean` — Section 4.3 discrete-vs-continuous rounding error decomposition
   and edgewise Azuma–Hoeffding bound (Lemma 7).
10. `Concentration.lean` — Sections 4.2–4.3 (Lemma 8, repaired
    Lemma 6 with `κ ≤ δ`, and Corollary 1).
11. `ExcessTokens.lean` — Section 4.4 (Lemma 9: reducing excess tokens above the
    average load to at most $16n$).
12. `CollisionEvents.lean` — Section 5.1 Part 1: epoch milestones `e(k)`, mixing events
    `Γ_g`, `Γ_ℓ` (Definition 2, Lemma 10), and token collision
    expectation bounds (Lemma 11).
13. `GoodEvents.lean` — Section 5.1 Part 2 (good event definitions `goodEventL`, `goodEventEAt`,
    `goodEventE`, `avgCollisionWeight`, and filtration measurability).
14. `CrucialFirstStatement.lean` — Section 5.1 Part 3 (Claim 1 and
    Lemma 12).
15. `LinearTokens.lean` — Section 5.2 Part 1 (Claim 2, Claim 3,
    Lemma 13: expected drop in high-token count `Y^{(e(k))}`).
16. `PhaseBounds.lean` — Section 5.2 Part 2 (Lemma 14,
    Lemma 15, Proposition 2).
17. `ConstantDiscrepancy.lean` — Section 6 (Lemma 16, Lemma 17,
    Lemma 18: reducing discrepancy from $O(n)$ tokens to $38 \to 4 \to 3$).
18. `MainResults.lean` — Section 7 (Lemma 19, including `tauGlobalSmoothing_prob_ge_marginal`,
    and Theorem 2.1 for both `standardRun` and `hsRun`).
19. `ConcreteModels.lean` — Spectral gap bounds on connected graphs and Balancing Circuit
    corollaries (Corollary 2, Eq. (2.3)).
20. `RandomAsyncModels.lean` — Random matching (Corollary 3, Eq. (2.4))
    and asynchronous single-edge model corollaries (Section 2.3).
21. `Witnesses.lean` — Joint non-vacuity witnesses on $C_4$ and `(⊤ : SimpleGraph (Fin N))` with
    `Measure.infinitePi` probability spaces.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2510_15473.MainResults Papers.arxiv_2510_15473.Witnesses Papers.arxiv_2510_15473.Errata
lake exe axioms --module Papers.arxiv_2510_15473.MainResults
```
