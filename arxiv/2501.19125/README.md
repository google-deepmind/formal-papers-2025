# Upper Bounds on the Minimum Distance of Structured LDPC Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Upper Bounds on the Minimum Distance of Structured LDPC Codes* (`arXiv:2501.19125v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below use the compiled numbering of `main.tex` in `arXiv:2501.19125v1` (where propositions and lemmas share the `theorem` counter: Theorem 1, Proposition 2, Lemmas 3–6, and Equations (1)–(4)). Neither discrepancy affects the truth of Theorem 1; both are resolved by minor finite-regime refinements that leave the asymptotic argument intact.

### 1. Metric-Ball Lower Bound (Lemma 5, `main.tex:109, 137–142`)

- **Statement in `arXiv:2501.19125v1`**: On line 109, $B_{\tilde{\mathbf{v}}, t}$ is defined as the set of vectors $\mathbf{u} \in V_c$ admitting a pairing $P_{\tilde{\mathbf{v}}, \mathbf{u}}$ of width *strictly less than* $t/2$, and Lemma 5 (line 139) states $|B_{\tilde{\mathbf{v}}, t}| \ge \frac{t^c}{c!}$ without an upper bound on $t$.
- **Note**:
  1. *Strict vs. non-strict width bound ($< t/2$ vs. $\le t/2$)*: When $t = 2$, $c = 1$, and $m = 3$, taking $\tilde{\mathbf{v}} = (1, 0, 0) \in V_1$, any pairing of width strictly less than $t/2 = 1$ must have width $0$, so $B_{\tilde{\mathbf{v}}, 2} = \{\tilde{\mathbf{v}}\}$ has size $1 < 2 = 2^1 / 1!$ (`Papers.arxiv_2501_19125.erratum_lem_B_v_t_strict_half_counterexample` in `Errata.lean`).
  2. *Upper bound $t \le m$*: Even when the width threshold is relaxed to $\le t/2$ (`pairingBall`), $B_{\tilde{\mathbf{v}}, t}^{\le} \subseteq V_c$ has cardinality at most $|V_c| = \binom{m + c - 1}{c}$. For $m = 3$, $c = 1$, and $t = 4$, $|B_{\tilde{\mathbf{v}}, 4}^{\le}| \le |V_1| = 3 < 4 = 4^1 / 1!$ (`Papers.arxiv_2501_19125.erratum_lem_B_v_t_t_gt_m_counterexample` in `Errata.lean`).
- **Formalized statement**: Defining $B_{\tilde{\mathbf{v}}, t}^{\le}$ (`pairingBall`) with pairing width $\le t/2$ and requiring $t \le m$ yields $|B_{\tilde{\mathbf{v}}, t}^{\le}| \ge \binom{t + c - 1}{c} \ge \frac{t^c}{c!}$ (`lem_B_v_t_choose`, `lem_B_v_t`), while Lemma 3 (`lem_metric_argument_of_subsets`) remains valid because $\lfloor t/2 \rfloor + \lfloor t/2 \rfloor \le t$.

### 2. Lower Bound on $|M_k|$ (Lemma 6, `main.tex:109, 146–152`)

- **Statement in `arXiv:2501.19125v1`**: On line 109, $M_k \subset \mathbb{Z}_{\ge 0}^m$ is defined as the set of $\mathbb{Z}$-sums of $k + 1$ distinct columns of $\mathbf{M}$ having at least $k$ built-in quasi-colliding pairs, and Lemma 6 (line 148) states that if $t > 2k$, then $|M_k| > \frac{n - m}{(k + 1)!} t^k$.
- **Note**:
  1. *Strict inequality at $k = 0$*: For the genuine $(4, 3, 3)$-structured LDPC matrix $\mathbf{M} = \mathbf{1}_{3 \times 1}$ and $k = 0, t = 1$ (so $t = 1 > 0 = 2k$), $|M_0| = 1 = \frac{4 - 3}{(0 + 1)!} 1^0$, so strict inequality fails (`Papers.arxiv_2501_19125.erratum_lem_M_k_k_zero_counterexample` in `Errata.lean`).
  2. *Collisions among distinct column subsets and range bound $t + k \le n - m$*: Two distinct $(k + 1)$-subsets of columns of $\mathbf{M}$ can yield the same $\mathbb{Z}_{\ge 0}^m$-sum (for example, if $\mathbf{M}$ has repeated columns), and the sequential column-selection step in the proof requires at least $t + k$ columns in $\mathbf{M}$. For the genuine $(5, 3, 3)$-structured LDPC matrix $\mathbf{M} = \mathbf{1}_{3 \times 2}$ ($m = 3 \ge 3 = r$, $(n - m)r = 6 \ge 3 = m$) with $k = 1$ and $t = 3 > 2 = 2k$, there is only $\binom{2}{2} = 1$ subset of $2$ columns, so $|M_1| = 1$ while $\frac{5 - 3}{(1 + 1)!} 3^1 = 3 > 1$ (`Papers.arxiv_2501_19125.erratum_lem_M_k_subset_collision_counterexample` in `Errata.lean`).
- **Formalized statement**: Counting $(k + 1)$-element column subsets `goodSubsets M t k` rather than collapsed integer sums, assuming $k = 0 \lor t + k \le n - m$, and replacing strict $>$ with $\ge$ gives $(n - m) t^k \le (k + 1)! \, |\mathrm{goodSubsets}(\mathbf{M}, t, k)|$ (`lem_M_k_subset`), which suffices for the packing step in Equation (2).

## Source & Attribution

- **Title**: *Upper Bounds on the Minimum Distance of Structured LDPC Codes*
- **Author(s)**: François Arnault, Philippe Gaborit, Wouter Rozendaal, Nicolas Saussay, Gilles Zémor
- **Copyright**: Copyright © 2025 François Arnault, Philippe Gaborit, Wouter Rozendaal, Nicolas Saussay, Gilles Zémor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.19125 (`arXiv:2501.19125v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, and theorems in `arXiv:2501.19125v1` (`main.tex`) under standard Lean axioms:

- **Structured LDPC ensemble & Tanner graph** (`Basic.lean`): binary parity-check matrices $\mathbf{H} = [\mathbf{C} \mid \mathbf{M}]$ over `ZMod 2`, where $\mathbf{C}$ is the $m \times m$ circulant matrix of column weight $2$ and $\mathbf{M}$ is an $m \times (n - m)$ binary matrix with no zero rows and constant column weight $r \ge 3$, represented as `TauCeti.LinearCode (ZMod 2) (Fin n)`. Includes the existence characterization $r \ge 3$, $m \ge r$, $(n - m)r \ge m$ (Equation (1)) and the bipartite Tanner graph characterization (check degrees $\ge 3$, $m$ degree-$2$ variable nodes lying on a single $2m$-cycle, and $n - m$ variable nodes of degree $r$).
- **Circular distance & Proposition 2** (`Basic.lean`): circular coordinate distance $\ell(i - j)$ on `Fin m`, realization of $e_i + e_j$ by $\ell(i - j)$ consecutive columns of $\mathbf{C}$, and Proposition 2 bounding $d_{\min} \le |S| + t \lfloor |S|r / 2 \rfloor$ from a quasi-colliding partition of tolerance $t$.
- **Multisupports, pairings & metric balls** (`Pairings.lean`): $\mathbb{Z}_{\ge 0}^m$ column sums, multisupports, weight shells $V_c$ (Lemma 4, $|V_c| = \binom{m + c - 1}{c} \le \frac{(m + c)^c}{c!}$), pairings of bounded circular width, built-in quasi-collision reductions $\tilde{\mathbf{v}}$, Lemma 3 (metric argument), and the amended Lemma 5 (metric-ball lower bound) for pairing width $\le t/2$ and $t \le m$.
- **Quasi-colliding column subsets & finite-blocklength packing** (`CodewordBound.lean`): repaired subset lower bound (Lemma 6, $(n - m) t^k \le (k + 1)! \, |\mathrm{goodSubsets}(\mathbf{M}, t, k)|$ for $t > 2k$ and $k = 0 \lor t + k \le n - m$) and the finite-blocklength packing inequalities (Equations (2)–(4)).
- **Asymptotic upper bound** (`MainTheorem.lean`): tolerance selection $t = \max(2k + 1, \lceil (r(k + 1)!(m + c)^c / m)^{1/(k + c)} \rceil)$, the exact exponent decomposition $\frac{c - 1}{k + c} = \frac{r - 2}{r - 1} + \frac{1}{(r - 1)(k(r - 1) + r)}$, uniform handling of bounded-$m$ codes via the parity-check Singleton bound $d_{\min} \le m + 1$, and Theorem 1: $d_{\min} = O(n^{\frac{r-2}{r-1} + \epsilon})$ for every fixed $r \ge 3$ and $\epsilon > 0$.
- **Source discrepancies** (`Errata.lean`, `## Formalization Notes`): finite counterexamples on genuine $(n, m, r)$-structured LDPC matrices and weight-shell vectors for the literal statements of Lemma 5 and Lemma 6 in `arXiv:2501.19125v1`.

## Section-to-Module Map

| Source section / item (`arXiv:2501.19125v1`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2, Equation (1) (existence condition) | `Papers/arxiv_2501_19125/Basic.lean` | `circulantTwoMatrix`, `parityCheckMatrix`, `structuredLDPCCode`, `IsStructuredLDPCMatrix`, `IsStructuredLDPCCode`, `existence_condition_iff`, `exists_structuredLDPCCode_iff` |
| Section 2, Tanner graph | `Papers/arxiv_2501_19125/Basic.lean` | `tannerGraph`, `tannerGraph_check_degree_ge`, `tannerGraph_left_var_degree`, `tannerGraph_right_var_degree`, `tannerGraph_exists_cycle` |
| Section 3, Proposition 2 | `Papers/arxiv_2501_19125/Basic.lean` | `circDist`, `circDist_mulVec_circulantTwoMatrix`, `HasQuasiCollidingPartition`, `prop_idea_of_proof`, `prop_idea_of_proof_real` |
| Section 4, Lemma 3 (metric argument) | `Papers/arxiv_2501_19125/Pairings.lean` | `IsPairing`, `HasBoundedPairing`, `HasBuiltinPairs`, `reducedTuple`, `pairingBall`, `lem_metric_argument_of_subsets`, `lem_metric_argument` |
| Section 4, Lemma 4 (bound on $\|V_c\|$) | `Papers/arxiv_2501_19125/Pairings.lean` | `weightSet`, `lem_V_c_card`, `lem_V_c`, `lem_V_c_real`, `lem_V_c_lt` |
| Section 4, Lemma 5 (repaired bound on $\|B_{\tilde{\mathbf{v}}, t}\|$) | `Papers/arxiv_2501_19125/Pairings.lean` | `lem_B_v_t_choose`, `lem_B_v_t`, `lem_B_v_t_real` |
| Section 4, Lemma 6 (repaired bound on $\|M_k\|$) | `Papers/arxiv_2501_19125/CodewordBound.lean` | `paperMk`, `goodSubsets`, `lem_M_k_subset`, `lem_M_k_subset_real` |
| Section 4, Equations (2)–(4) (packing conditions) | `Papers/arxiv_2501_19125/CodewordBound.lean` | `codeword_bound_of_packing_condition`, `hammingMinDist_le_of_packing` |
| Section 2 & 4, Theorem 1 (classical upper bound) | `Papers/arxiv_2501_19125/MainTheorem.lean` | `optimalTolerance`, `exponent_eq_add_eps`, `thm_classical_upper_bound_explicit_k`, `thm_classical_upper_bound`, `thm_classical_upper_bound_isBigO` |
| Counterexamples for Lemma 5 & Lemma 6 | `Papers/arxiv_2501_19125/Errata.lean` | `erratum_lem_B_v_t_strict_half_counterexample`, `erratum_lem_B_v_t_t_gt_m_counterexample`, `erratum_lem_M_k_k_zero_counterexample`, `erratum_lem_M_k_subset_collision_counterexample` |
