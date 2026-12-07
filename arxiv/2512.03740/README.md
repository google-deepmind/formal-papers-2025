# Quantum Max Cut for Complete Tripartite Graphs (`arXiv:2512.03740v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies were found between the compiled preprint `swaps2.tex` (`arXiv:2512.03740v1`) and the verified Lean 4 formalization. Each discrepancy is accompanied by a compiling Lean counterexample on the exact mathematical objects under all standing assumptions of the paper.

### 1. Qubit ($d = 2$) eigenvalue formulas for $p < q + r$

- **Source location**: Theorem 1.3(a)(ii)–(iii) (`swaps2.tex:293-294`) and Theorem 2.8(a)(ii) (`swaps2.tex:567`).
- **Note**: For $p \ge q \ge r > 0$ with $n = p + q + r$ and $p < q + r$, the optimal partition tuple proved in Subsection 3.1 is the balanced height-2 partition $\lambda = (\lceil n / 2 \rceil, \lfloor n / 2 \rfloor)$ with $\mu = (p)$, $\nu = (q)$, $\zeta = (r)$. Evaluating Proposition 2.1 gives
  $$\Xi(\lambda, (p), (q), (r)) = \eta_\lambda = n^2 + 1 - \lceil n / 2 \rceil^2 - (\lfloor n / 2 \rfloor - 1)^2 = \begin{cases} 2k(k + 1) & \text{if } n = 2k, \\ 2k(k + 2) & \text{if } n = 2k + 1. \end{cases}$$
  The printed preprint instead writes $4k^2 - 1$ for $n = 2k$ and $4k(k + 1) - 3$ for $n = 2k + 1$, both of which differ from $\eta_\lambda$ and are odd integers (whereas every eigenvalue $\Xi(\lambda, \mu, \nu, \zeta)$ is even).
- **Counterexamples**:
  - Even case ($p = q = r = 2$, $n = 6 = 2 \cdot 3$): `Papers.arxiv_2512_03740.counterexample_qubit_even_K222` proves `qmcMaxEigenvalue 2 (completeTripartiteGraph 2 2 2) = 24`, while $4 \cdot 3^2 - 1 = 35 \neq 24$ and $35$ is not an eigenvalue of $H_{K_{2,2,2}}^2$.
  - Odd case ($p = q = r = 1$, $n = 3 = 2 \cdot 1 + 1$): `Papers.arxiv_2512_03740.counterexample_qubit_odd_K111` proves `qmcMaxEigenvalue 2 (completeTripartiteGraph 1 1 1) = 6`, while $4 \cdot 1 \cdot (1 + 1) - 3 = 5 \neq 6$ and $5$ is not an eigenvalue of $H_{K_{1,1,1}}^2$.
- **Formalized resolution**: `isGreatest_qmcHamiltonian_two_completeTripartiteGraph_of_lt_even`, `qmcMaxEigenvalue_two_completeTripartiteGraph_of_lt_even`, `isGreatest_qmcHamiltonian_two_completeTripartiteGraph_of_lt_odd`, `qmcMaxEigenvalue_two_completeTripartiteGraph_of_lt_odd`, and `qubitTripartite_solution` in `Papers/arxiv_2512_03740/TripartiteMaxCut.lean` formalize the sharp values $2k(k + 1)$ and $2k(k + 2)$.

### 2. Missing factor of $2$ in the contents formula for $\Xi$

- **Source location**: Proposition 2.6 and Eq. (2.5) (`swaps2.tex:529-537`).
- **Note**: Substituting $\eta(\sigma) = m^2 - m - 2\Sigma(\sigma)$ (Eq. (2.6), `swaps2.tex:543`) into $\Xi(\lambda, \mu, \nu, \zeta) = \eta_\lambda - \eta_\mu - \eta_\nu - \eta_\zeta$ yields
  $$\Xi(\lambda, \mu, \nu, \zeta) = 2\big(n(p + q) - p^2 - pq - q^2\big) - 2\Sigma(\lambda) + 2\Sigma(\mu) + 2\Sigma(\nu) + 2\Sigma(\zeta).$$
  Eq. (2.5) (`swaps2.tex:532`) omits the factor of $2$ before $\Sigma(\mu)$, $\Sigma(\nu)$, and $\Sigma(\zeta)$.
- **Counterexample**: For $p = q = r = 2$ ($n = 6$), $\lambda = (3, 3)$, and $\mu = \nu = \zeta = (2)$, `Papers.arxiv_2512_03740.counterexample_prop_eq_Xi_unscaled` in `MinimalTableau.lean` proves that $(\lambda, \mu, \nu, \zeta)$ is a valid LR tuple of subpartitions with $\Xi(\lambda, \mu, \nu, \zeta) = 24$, whereas the unscaled display gives $21 \neq 24$.
- **Formalized resolution**: `Papers.arxiv_2512_03740.xiValue_eq_contents_formula` proves the exact identity with factor $2$ on all four total-content terms.

### 3. Middle Young diagram in Example 2.4

- **Source location**: Example 2.4 (`swaps2.tex:492-514`, middle diagram at lines 502–506).
- **Note**: For $p = q = 3$, $r = 2$, $\lambda = (3, 3, 2)$, and $\mu = \nu = (2, 1)$, choosing $\zeta = (1, 1)$ indeed gives a valid partition tuple ($c^{(3,3,2)}_{(2,1),(2,1),(1,1)} \neq 0$, witnessed via the intermediate partition $\tau = (3, 2, 1)$). However, the middle diagram in `swaps2.tex:502-506` keeps $\lambda/\lambda[\zeta] = (3, 3)$ and fills the single-row skew shape $(3, 3, 2)/(3, 3)$ with $(1, 2)$; its reversed row reading word is `2, 1`, which violates the lattice-word condition (`swaps2.tex:481`).
- **Counterexample & resolution**: `Papers.arxiv_2512_03740.example_2_4_isEmpty_middle_skew` in `MinimalTableau.lean` proves `IsEmpty (TauCeti.LRTableau (ofPartition (3, 3)) (ofPartition (3, 3, 2)) (ofPartition (1, 1)))`, while `Papers.arxiv_2512_03740.example_2_4_valid_ones` constructs a valid LR enumeration of $((3, 3, 2), (2, 1), (2, 1), (1, 1))$ using $\tau = (3, 2, 1)$.

## Source & Attribution

- **Title**: *Quantum Max Cut for complete tripartite graphs*
- **Author(s)**: Tea Štrekelj
- **Copyright**: Copyright © 2025 Tea Štrekelj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.03740 (`arXiv:2512.03740v1`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes **every compiled definition, lemma, proposition, theorem, remark, example, and proof** in `swaps2.tex` (`arXiv:2512.03740v1`) strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms or external `megatheorem`s.

- Background algebraic/representation-theoretic results cited in the paper—including the Schur–Weyl decomposition of the $d$-swap algebra (Theorem 1.4), the complete-graph eigenvalue identity $\eta_\lambda$ (Proposition 2.1), Frobenius's transposition character formula (used in the proof of Proposition 2.6), and the 3-fold Littlewood–Richardson branching rule Eq. (2.3)—are proved from `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms.
- For three minor statement discrepancies in `arXiv:2512.03740v1` (the printed $d = 2$ eigenvalue expressions when $p < q + r$, a missing factor of $2$ in the contents display Eq. (2.5), and the middle tableau in Example 2.4), this formalization proves the amended theorems alongside compiling counterexamples documented in `## Formalization Notes`.

## Module Map

| Module | Contents | Source coverage (`swaps2.tex`) |
|:--- |:--- |:--- |
| [`Papers.arxiv_2512_03740.Defs`](Papers/arxiv_2512_03740/Defs.lean) | Qudit swap operators, $d$-swap algebra, $H_G^d$, Hermitian spectrum, $K_{p,q,r}$, $\eta_\lambda$, $c^\lambda_{\mu\nu\zeta}$, $\Xi$ | §1.1–1.2, Def. 1.1, Def. 1.2, §2 (Eq. (2.1), Eq. (2.4)), Def. 2.3 |
| [`Papers.arxiv_2512_03740.SwapAlgebra`](Papers/arxiv_2512_03740/SwapAlgebra.lean) | $d$-swap algebra decomposition, $\eta_\lambda$ row formula, 3-fold LR branching, $d = 1$ solution | Theorem 1.4, Prop. 2.1, Eq. (2.2), Eq. (2.3), Prop. 2.2, Remark 2.7 |
| [`Papers.arxiv_2512_03740.MinimalTableau`](Papers/arxiv_2512_03740/MinimalTableau.lean) | Subpartition necessity, minimal LR tableaux, dominance bound, 3-row API, contents formula, Example 2.4 | Def. 2.3, Example 2.4, Remark 2.5, Prop. 2.6, Eq. (2.5), Eq. (2.6) |
| [`Papers.arxiv_2512_03740.QubitTripartite`](Papers/arxiv_2512_03740/QubitTripartite.lean) | Maximal-height reduction ($d \in \{2, 3\}$) and Robin Hood Stages (a)–(b) for $d = 2$ | Lemma 3.1, §3.1 |
| [`Papers.arxiv_2512_03740.QutritTripartite`](Papers/arxiv_2512_03740/QutritTripartite.lean) | Robin Hood Stages (a)–(e) and global $\Xi$-maximization for $d = 3$ | §3.2 |
| [`Papers.arxiv_2512_03740.TripartiteMaxCut`](Papers/arxiv_2512_03740/TripartiteMaxCut.lean) | Main $d = 2, 3$ theorems, `completeMultipartiteGraph` corollaries, $K_{2,3,3} \simeq K_{3,3,2}$, witnesses & counterexamples | Theorem 1.3, Theorem 2.8, §2 TikZ diagram |
| [`Papers.arxiv_2512_03740`](Papers/arxiv_2512_03740/) | Umbrella re-exporting all six modules | Full compiled paper |

## Main Declarations

- **Theorem 1.3 & Theorem 2.8 ($d = 2$)**: `qubitTripartite_solution`, `isGreatest_qmcHamiltonian_two_completeTripartiteGraph_of_ge`, `isGreatest_qmcHamiltonian_two_completeTripartiteGraph_of_lt_even`, `isGreatest_qmcHamiltonian_two_completeTripartiteGraph_of_lt_odd`, and corresponding `qmcMaxEigenvalue_two_*` equalities (showing $2(n - p)(p + 1)$ for $p \ge q + r$, $2k(k + 1)$ for $p < q + r$, $n = 2k$, and $2k(k + 2)$ for $p < q + r$, $n = 2k + 1$).
- **Theorem 1.3 & Theorem 2.8 ($d = 3$)**: `qutritTripartite_solution`, `isGreatest_qmcHamiltonian_three_completeTripartiteGraph`, `qmcMaxEigenvalue_three_completeTripartiteGraph` (attaining $2n(2 + p + q) - 2(p^2 + q + q^2 + p(2 + q))$ at $((p, q, r), (p), (q), (r))$).
- **Coordinate-free & diagram corollaries**: `qmcMaxEigenvalue_one_of_iso_completeMultipartiteGraph`, `qmcMaxEigenvalue_two_of_iso_completeMultipartiteGraph_*`, `qmcMaxEigenvalue_three_of_iso_completeMultipartiteGraph`, and `completeTripartiteGraph_two_three_three_iso`.
- **Non-vacuity witnesses**: `witness_K332`, `witness_K421`, and `witness_K221` verify joint satisfiability of the hypotheses and exact eigenvalues across all regimes.
