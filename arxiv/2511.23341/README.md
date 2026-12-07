# Bounds for Hypergraph Universality (`arXiv:2511.23341`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Allen, Julia Böttcher, and Jasmin Katz, *Bounds for Hypergraph Universality* (`arXiv:2511.23341`).

## Source & Attribution

- **Title**: *Bounds for Hypergraph Universality*
- **Author(s)**: Peter Allen, Julia Böttcher, Jasmin Katz
- **Copyright**: Copyright © 2025 Peter Allen, Julia Böttcher, Jasmin Katz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.23341 (`arXiv:2511.23341v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with zero external axioms and zero `sorry`s, stated directly on `TauCeti.UniformHypergraph` and the shared `PaperLib` hypergraph API (`Uniform`, `Degeneracy`, and `Factorization`, reusing canonical `TauCeti.UniformHypergraph.IsDegenerate` and `TauCeti.UniformHypergraph.IsConnected`).

- **Theorem 1.1 (`thm_main`)**, **Observation 2.1 (`obs_vtxdeg`)**, **Theorems 2.2–2.3**, **Definition 4.1**, **Proposition 4.2(a)–(b)**, **Definition 4.3**, **Definition 4.4**, **Lemma 4.5 (`lem_pseudorandom`)**, and **Lemma 5.1 (`lem_cand_for_some`)** are proved verbatim.
- Two constant discrepancies in the source preprint — the constant in **Proposition 4.2(c)** and the `r`-dependence of the constant in **Theorem 1.2** (Section 3) — are documented with formal Lean counterexamples and repaired general theorems in [Formalization Notes](#formalization-notes). Theorem 1.1 itself holds verbatim because its constant $C = C(D, r)$ is existential.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1–2: Definitions, Obs. 2.1, Thm. 2.2 (Stirling), Thm. 2.3 (Chernoff) | `Papers/arxiv_2511_23341/Defs.lean` | `log2`, `link`, `backLink`, `IsDegenerateOrdering`, `isDegenerate_iff_exists_backLink_ordering`, `isConnected_iff_reflTransGen`, `IsUniversalFor`, `DegenerateClass`, `BoundedDegDegenerateClass`, `obs_vtxdeg`, `stirling_limit`, `choose_lower_bound`, `choose_upper_bound`, `chernoff_upper`, `chernoff_lower` |
| Section 3: Lower bound counting proof & Thm. 1.2 | `Papers/arxiv_2511_23341/LowerBound.lean` | `thm_lower_bd_nonvacuous`, `eq_lower_bd_s_false`, `thm_lower_bd_two` (literal `r = 2`), `thm_lower_bd_repaired` (general `r ≥ 2, D ≥ 1`) |
| Section 3: Disproof of literal Thm. 1.2 for `r = 500, D = 1` | `Papers/arxiv_2511_23341/LowerBoundCounterexample.lean` | `thm_lower_bd_counterexample_at_500`, `thm_lower_bd_false` |
| Section 4: Def. 4.1 (`Γ(r, n, D)`) & Def. 4.4 (well-behaved multi-sets) | `Papers/arxiv_2511_23341/RandomBlockModel.lean` | `inhomRandomMeasure`, `numBlocks`, `delta`, `blockSize`, `BlockVertex`, `blockSet`, `numSubBlocks`, `subBlockSet`, `interPattern`, `pStar`, `edgeProb`, `randomBlockMeasure`, `IsWellBehaved` |
| Section 4: Prop. 4.2 (properties of the model) | `Papers/arxiv_2511_23341/ModelProps.lean` | `modelprops_a`, `modelprops_b`, `card_blockVertex_le_eventually`, `subBlockSet_card_ge_eventually`, `modelprops_c_repaired`, `modelprops_c_literal_false` |
| Section 4: Def. 4.3 (embedding strategy) & deterministic embedding | `Papers/arxiv_2511_23341/EmbeddingStrategy.lean` | `IsPseudorandom`, `targetBlock`, `embeddedBackLink`, `IsCandidate`, `IsAvailableCandidate`, `embeddingStrategy`, `subBlockLimit`, `isUniversalFor_of_isPseudorandom` |
| Section 5: Lemma 5.1 (candidate probability for a single vertex) | `Papers/arxiv_2511_23341/CandidateLemma.lean` | `edgeProb_eq_one_of_mem_first_block`, `lem_cand_for_some` |
| Section 4–5: Lemma 4.5 (pseudorandomness of `Γ(r, n, D)`) | `Papers/arxiv_2511_23341/PseudorandomLemma.lean` | `lem_pseudorandom` |
| Section 1 & 4: Theorem 1.1 (`thm:main`) | `Papers/arxiv_2511_23341/MainTheorem.lean` | `thm_main` |
| Umbrella re-export | `Papers/arxiv_2511_23341.lean` | Re-exports all modules above |

## Formalization Notes

This file records two mathematical discrepancies encountered in the compiled source of Peter Allen, Julia Böttcher, and Jasmin Katz, *Bounds for Hypergraph Universality* (`arXiv:2511.23341`, `main.tex`), together with formal Lean counterexamples and repaired statements proved under standard Lean axioms.

### 1. Theorem 1.2 and Section 3 lower-bound constant (`main.tex:122-124, 189-197`)

- **Source location**: Theorem 1.2 (`\label{thm:lower_bd}`, `main.tex:122-124`) and Section 3 (`\label{eq:lower_bd_s}`, `main.tex:189-197`).
- **Discrepancy**: In the sequential counting bound (`main.tex:189-191`), the quantity
  $$\left(\frac{i-1}{(r-1)(rD+1)}\right)^{r-1}$$
  is bounded below by $\frac{1}{2r^2 D} i^{r-1}$, omitting the exponent $r - 1$ on the denominator factor $(r - 1)(rD + 1)$.
  1. As a result, the intermediate lower bound $s \ge 10^{-Dn} (rD)^{-2Dn} n^{(r-1)Dn}$ (`eq:lower_bd_s`, `main.tex:195-197`) does not hold for $D = 1$ and $r \ge 7$, since the total number of $r$-uniform hypergraphs on $n$ vertices with at most $n$ edges is already strictly smaller for sufficiently large $n$.
  2. Moreover, the literal constant in Theorem 1.2 — $e(\Gamma) \ge \frac{1}{100 r^2 D} n^{r - 1/D}$ — does not hold for $D = 1$ and sufficiently large $r$. At $r = 500$ and $D = 1$, every $H \in \mathcal{H}^{(500)}_{501}(n, 1)$ contains a rooted forest of maximum out-degree at most $501$ whose parent-child pairs hit every hyperedge. Binarizing this forest (expanding the vertex count to at most $3n$ with parent-child distances at most $10$), embedding the binary forest into a $30$-regular $5$-expander on $120 n$ vertices via the Friedman–Pippenger algorithm (built from $15$ random permutations), and lifting to all $500$-element vertex subsets containing a pair at graph distance at most $10$ produces an $\mathcal{H}^{(500)}_{501}(n, 1)$-universal $500$-uniform hypergraph on $120 n$ vertices with at most $31^{10} \cdot 120 n \cdot \binom{120 n}{498} < \frac{1}{100 \cdot 500^2 \cdot 1} n^{499}$ edges for every $n \ge 500$.
- **Lean counterexamples**:
  - `Papers.arxiv_2511_23341.eq_lower_bd_s_false` (`Papers/arxiv_2511_23341/LowerBound.lean`): proves that for every $r \ge 7$ and sufficiently large $n$, $|s| < 10^{-n} r^{-2n} n^{(r-1)n}$.
  - `Papers.arxiv_2511_23341.thm_lower_bd_counterexample_at_500` and `Papers.arxiv_2511_23341.thm_lower_bd_false` (`Papers/arxiv_2511_23341/LowerBoundCounterexample.lean`): constructs an explicit $\mathcal{H}^{(500)}_{501}(n, 1)$-universal $500$-uniform hypergraph with strictly fewer than $\frac{1}{100 \cdot 500^2 \cdot 1} n^{500 - 1}$ edges for every $n \ge 500$.
- **Repaired statements**:
  - `Papers.arxiv_2511_23341.thm_lower_bd_two` (`Papers/arxiv_2511_23341/LowerBound.lean`): proves the literal bound $e(\Gamma) \ge \frac{1}{100 \cdot 2^2 D} n^{2 - 1/D}$ for graphs ($r = 2$) and all $D \ge 1$.
  - `Papers.arxiv_2511_23341.thm_lower_bd_repaired` (`Papers/arxiv_2511_23341/LowerBound.lean`): retaining the exponent $r - 1$ in the counting argument yields $e(\Gamma) \ge \frac{1}{100 (r^2 D)^r} n^{r - 1/D}$ for all $r \ge 2$, $D \ge 1$, and sufficiently large $n$ (preserving the $\Omega_{r, D}(n^{r - 1/D})$ order of magnitude).

### 2. Proposition 4.2(c) edge-count constant (`main.tex:252, 265-269`)

- **Source location**: Proposition 4.2(c) (`\label{props3_edges}`, `main.tex:252`) and its proof (`main.tex:265-269`).
- **Discrepancy**: In the product over $\ell = 1, \dots, r$ (`main.tex:265-266`),
  $$p^* \prod_{\ell=1}^r \Delta_{i_\ell} \cdot \frac{100 \cdot 3^D r n}{\Delta_{i_\ell}},$$
  the factor $100$ is factored out as $100$ rather than $100^r$, yielding the stated upper bound $2(20 \cdot 3^D r)^r (\log_2 \log_2 n)^{2r+1} (\log_2 n)^{2/D} n^{r - 1/D}$. When $r = 2$ and $D = 2$, the expected number of edges of $\Gamma(2, n, 2)$ satisfies $\mathbb{E}[|E(\Gamma)|] \ge 720000 (\log_2 \log_2 n)^5 (\log_2 n) n^{3/2}$ for large $n$, whereas the literal bound equals $259200 (\log_2 \log_2 n)^5 (\log_2 n) n^{3/2}$; by the lower multiplicative Chernoff bound, $|E(\Gamma(2, n, 2))|$ asymptotically almost surely strictly exceeds the literal bound.
- **Lean counterexample**: `Papers.arxiv_2511_23341.modelprops_c_literal_false` (`Papers/arxiv_2511_23341/ModelProps.lean`).
- **Repaired statement**: `Papers.arxiv_2511_23341.modelprops_c_repaired` (`Papers/arxiv_2511_23341/ModelProps.lean`) proves the corresponding upper bound with $20$ replaced by $400$: asymptotically almost surely
  $$|E(\Gamma(r, n, D))| \le 2(400 \cdot 3^D r)^r (\log_2 \log_2 n)^{2r+1} (\log_2 n)^{2/D} n^{r - 1/D}.$$
  Theorem 1.1 (`thm_main`) is unaffected because its leading constant $C = C(D, r)$ is existential.
