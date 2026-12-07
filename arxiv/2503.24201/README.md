# An Elementary Question of Erdős and Graham (`arXiv:2503.24201v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Norbert Hegyvári, *"An elementary question of Erdős and Graham"*, `arXiv:2503.24201v1` (`math.HO`, `math.CO`).

## Scope

This formalization covers all definitions, intermediate lemmas, propositions, theorems, and corollaries in Sections 1–4 of `arXiv:2503.24201v1`:

- **Sections 1–3 (`Papers/arxiv_2503_24201/Intersection.lean`)**:
  - The symmetric-product sets $A_k = \{r(k - r) : 1 \le r < k\}$ (`Papers.arxiv_2503_24201.A`) and cardinality formula $|A_k| = \lfloor k / 2 \rfloor$ (`card_A_eq_div_two`).
  - The restricted divisor-pair set $T_{m,n}$ (`T`) and count $\tau_{m,n} = |T_{m,n}|$ (`tau`), divisor-function upper bound $\tau_{m,n} \le d(m^2 - n^2)$ (`tau_le_card_divisors`), and concrete separation witness $\tau_{13,11} = 3 > 1 = |A_{11} \cap A_{13}|$ (`tau_13_11`, `card_inter_A_11_13_lt_tau`).
  - **Theorem 1.1** (`card_inter_A_le_tau`, `card_inter_A_eq_tau_of_even_of_odd`): $|A_n \cap A_m| \le \tau_{m,n}$ for $n < m$, with equality when $m$ is even and $n$ is odd.
  - **Corollary 1.2 & Question 1 upper bound** (`card_inter_A_lt_rpow`, `card_inter_A_lt_mul_rpow`, `card_inter_A_lt_mul_rpow_of_mul_ge`): for every $\varepsilon > 0$ and sufficiently large $n < m$,
    $$|A_n \cap A_m| < m^{(2 + \varepsilon)\log 2 / \log\log m}.$$
- **Sections 1 & 3 (`Papers/arxiv_2503_24201/Unbounded.lean`)**:
  - **Theorem 1.3 & Question 1 unboundedness** (`exists_pair_gt_card_inter_A_eq`, `exists_seq_card_inter_A_eq`, `unbounded_card_inter_A`): for every $t \in \mathbb{N}$ (and any threshold $N_0$), there exist infinitely many disjoint pairs $n_1 < m_1 < n_2 < m_2 < \cdots$ with $|A_{n_k} \cap A_{m_k}| = t$, hence $\limsup_{n < m} |A_n \cap A_m| = \infty$.
- **Section 4 (`Papers/arxiv_2503_24201/SumProduct.lean`)**:
  - **Lemma 4.2** (`hypergraph_order_bound`, `hypergraph_order_div_bound`, `card_vertexSet_ge_of_pair_inter_le`): for a nonempty finite hypergraph $H = (V, E)$ in which every edge has size at least $R$ and any two distinct edges intersect in at most $k$ vertices,
    $$|V| \ge \frac{|E| R^2}{R + (|E| - 1) k}.$$
  - **Statement 4.1** (`conditional_sum_product_nat`, `conditional_sum_product_int`, `exists_const_conditional_sum_product_int`): for every $0 < c < 1$ and sufficiently large finite $A \subseteq [1, |A|^{(\log\log |A|)^c}]$,
    $$\max(|A + A|, |A \cdot A|) \ge \frac{1}{32}\, |A|^{\frac{4}{3} - \frac{3}{(\log\log |A|)^{1 - c}}}.$$

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

## Source Text Clarifications

- **Theorem 1.3 index chain**: In `arXiv:2503.24201v1` (Section 1, p. 2, and Section 3, p. 4), the sequence of indices is printed with a repeated `< n_1` as $\{n_1 < m_1 < n_1 < n_2 < m_2 < \dots\}$. The intended strictly increasing sequence $n_0 < m_0 < n_1 < m_1 < \dots$ (`n k < m k` and `m k < n (k + 1)`) is formalized in `exists_seq_card_inter_A_eq`.
- **Statement 4.1 leading constant**: In Section 4 (p. 5), applying $|B_k| \le 2|C_k|$ to heavy sums $|B_k| > \frac{1}{2} n^{2/3 - 2/\log\log n}$ yields $|C_k| \ge \frac{1}{4} n^{2/3 - 2/\log\log n}$ (printed as $0.5$ in the source's intermediate step), which changes only the implicit constant in the $\gg$ bound of Statement 4.1 (explicitly realized as $\frac{1}{32}$ in `conditional_sum_product_nat`).

## Section-to-Module Map

| Paper Section | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Sections 1–3 (`A_k`, `T_{m,n}`, `\tau_{m,n}`, Thm 1.1, Cor 1.2, Q1 upper bound) | `Papers/arxiv_2503_24201/Intersection.lean` | `A`, `T`, `tau`, `card_inter_A_le_tau`, `card_inter_A_eq_tau_of_even_of_odd`, `card_inter_A_lt_rpow` |
| Sections 1 & 3 (Thm 1.3, Q1 unboundedness) | `Papers/arxiv_2503_24201/Unbounded.lean` | `exists_pair_gt_card_inter_A_eq`, `exists_seq_card_inter_A_eq`, `unbounded_card_inter_A` |
| Section 4 (Lemma 4.2, Statement 4.1) | `Papers/arxiv_2503_24201/SumProduct.lean` | `hypergraph_order_bound`, `hypergraph_order_div_bound`, `sumFiber`, `heavySums`, `prodFiber`, `conditional_sum_product_nat`, `conditional_sum_product_int` |
| Umbrella re-export | `Papers/arxiv_2503_24201.lean` | Re-exports all three submodules |

## Source & Attribution

- **Title**: *An elementary question of Erdős and Graham*
- **Author**: Norbert Hegyvári
- **Identifier**: `arXiv:2503.24201v1` (<https://arxiv.org/abs/2503.24201>)
- **License**: CC0 1.0 Universal (Public Domain Dedication, <https://creativecommons.org/publicdomain/zero/1.0/>; legal code at <https://creativecommons.org/publicdomain/zero/1.0/legalcode>), provided without warranties.
- **Modifications**: Formalized in Lean 4; no endorsement by the original author is implied.
