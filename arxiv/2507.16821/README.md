# Imbalance Prime Sieving (`arXiv:2507.16821v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Paul Alexander Bilokon, *Imbalance Prime Sieving: Every Prime Gap Is a Result of a Möbius Imbalance Obstruction* (`arXiv:2507.16821v1`).

## Formalization Notes

The items below record minor statement discrepancies identified while formalizing `main.tex` (`arXiv:2507.16821v1`). Machine-checked counterexamples for each item are proved in `Papers/arxiv_2507_16821/Errata.lean`.

### 1. Theorem 2 (`main.tex:120, 155`): Typographical LHS, Rational vs. Integer Multipliers, Swap Symmetry, and Zero Boundary

- **Source statement (`main.tex:120`)**:
  > For all $x, y, u, v \in \mathbb{Z}^{\ge 0}$, $(x, y) = (u, v)$ iff $(x, y) = \alpha (u, v)$ for some $\alpha \in \mathbb{Z}^{\ge 0}$.
- **Discrepancies**:
  1. **Typographical slip on the left-hand side**: The left-hand side reads $(x, y) = (u, v)$ where the proof (`main.tex:123`) assumes $\delta(x, y) = \delta(u, v)$.
  2. **Rational rather than integer scaling factor**: The proof (`main.tex:153-155`) deduces $x / u = y / v = \alpha \in \mathbb{Q}_{>0}$ and concludes $\alpha \in \mathbb{Z}_{>0}$. In general $\alpha$ need only lie in $\mathbb{Q}_{>0}$: for $(x, y) = (6, 4)$ and $(u, v) = (9, 6)$, we have $\delta(6, 4) = 1/5 = \delta(9, 6)$ with $(6, 4) = \frac{2}{3}(9, 6)$, and neither pair is an integer multiple of the other (`errata_injectivity_non_integral_counterexample`).
  3. **Swap symmetry**: Because $\delta(x, y) = \delta(y, x)$, swapped pairs such as $(5, 3)$ and $(3, 5)$ satisfy $\delta(5, 3) = 1/4 = \delta(3, 5)$ without $(5, 3)$ being a positive scalar multiple of $(3, 5)$ (`errata_injectivity_symmetry_counterexample`).
  4. **Zero coordinates and $\alpha = 0$**: At $(0, 0)$ the expression $|0 - 0| / (0 + 0)$ is indeterminate (denominator $0$), and taking $\alpha = 0 \in \mathbb{Z}_{\ge 0}$ gives $(0, 0) = 0 \cdot (2, 1)$ even though $\delta(0, 0) \neq \delta(2, 1)$ (`errata_injectivity_zero_pair_counterexample`). On nonzero boundary pairs such as $(0, 1)$ and $(0, 2)$, we have $\delta(0, 1) = 1 = \delta(0, 2)$ and $(0, 1) = \frac{1}{2}(0, 2)$ over $\mathbb{Q}_{>0}$, though $(0, 1)$ is not an integer multiple of $(0, 2)$ (`errata_injectivity_zero_counterexample`).
- **Formalized statement**: For all nonzero pairs $(x, y), (u, v) \in \mathbb{Z}_{\ge 0}^2$ (i.e., $x + y > 0$ and $u + v > 0$), `imbalanceNat_eq_iff` proves that $\delta(x, y) = \delta(u, v)$ holds if and only if $(x, y) = \alpha(u, v)$ or $(x, y) = \alpha(v, u)$ for some $\alpha \in \mathbb{Q}_{>0}$ (and uniquely $(x, y) = \alpha(u, v)$ with $\alpha \in \mathbb{Q}_{>0}$ when $0 \le y \le x$, $x > 0$, $0 \le v \le u$, and $u > 0$ in `imbalanceNat_eq_iff_of_le`).

### 2. Euclidean-Plane Norm and Induced $\mathbb{P}^2$ Metric Remark (`main.tex:85-91`)

- **Source remark (`main.tex:85-91`)**:
  > Clearly, $\|\cdot\|_{\delta_{\mathbb{R}}}: \mathbb{R}^2 \rightarrow [0, 1) \subseteq \mathbb{R}$, $\|(x, y)\| = \frac{|x - y|}{x + y}$ is a norm on $\mathbb{R}^2$... and the metric induced by this ``norm'' via $d(x, y) = \|y - x\|$ is still a metric on $\mathbb{P}^2$.
- **Note**: As a function on all of $\mathbb{R}^2$, $(x, y) \mapsto |x - y| / (x + y)$ is scale-invariant rather than positively homogeneous of degree $1$ (scaling $(1, 1/2)$ by $2$ yields $\delta_{\mathbb{R}}(2, 1) = 1/3 \neq 2 \cdot (1/3)$, formalized in `errata_real_plane_not_norm_counterexample`), vanishes along the diagonal $x = y$ (`errata_real_plane_not_norm_definite_counterexample`), and has denominator $x + y = 0$ on the antidiagonal (and negative values when $x + y < 0$). Consequently, the difference formula $d((p_1, q_1), (p_2, q_2)) = \|(p_2 - p_1, q_2 - q_1)\|$ from `main.tex:91` is not a metric on $\mathbb{P}^2$ either: $d((2, 2), (3, 3)) = 0$ for distinct prime pairs, and $d((5, 3), (2, 2)) = -1/2 < 0$ (`errata_primes_prod_naive_dist_counterexample`). Meanwhile, the two-variable imbalance $\delta$ genuinely induces `MetricSpace` structures on $\mathbb{R}_{>0}$ (`imbalancePosRealMetricSpace`) and on $\mathbb{P}$ (`imbalancePrimesMetricSpace`), and `imbalancePrimesProdMetricSpace` equips $\mathbb{P}^2 = \mathbb{P} \times \mathbb{P}$ with the genuine product metric (`Prod.metricSpaceMax`) induced by `imbalancePrimesMetricSpace` on each coordinate.

## Source & Attribution

- **Title**: *Imbalance Prime Sieving: Every Prime Gap Is a Result of a Möbius Imbalance Obstruction*
- **Author(s)**: Paul Alexander Bilokon
- **Copyright**: Copyright © 2025 Paul Alexander Bilokon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.16821 (`arXiv:2507.16821v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalized Results

All mathematical definitions, theorems, propositions, corollaries, examples, and sieve algorithms from `main.tex` (`arXiv:2507.16821v1`) are proved unconditionally under standard Lean axioms:

1. **Imbalance and Möbius Conjugate (`Papers/arxiv_2507_16821/Defs.lean`)**:
   - Definitions of the imbalance $\delta(p, q) = |p - q| / (p + q)$ on $\mathbb{R}$, $\mathbb{Q}$, $\mathbb{N}$, and `Nat.Primes` (Definition 1).
   - Definitions of the Möbius conjugate $\mu(\delta) = (1 - \delta) / (1 + \delta)$, involutivity, and bijectivity on $(0, 1)$ (Definition 2).
   - Scale invariance $\delta(\alpha x, \alpha y) = \delta(x, y)$ for $\alpha > 0$ (Proposition 1) and the semiprime triangle identity $\delta(pq, q^2) = \delta(p^2, pq) = \delta(p, q)$.

2. **Metric Space Structure (`Papers/arxiv_2507_16821/MetricSpace.lean`)**:
   - Hyperbolic pullback identity $\delta(x, y) = \tanh(|\ln x - \ln y| / 2)$ on $(0, \infty)$ and the resulting `MetricSpace` structures on $\mathbb{R}_{>0}$, `Nat.Primes`, and the genuine product metric on `Nat.Primes × Nat.Primes` (Theorem 1; see `## Formalization Notes` regarding `main.tex:85-91`).
   - Non-closure of $\mathbb{P}^2$ under scalar multiplication via $5 \cdot (11, 5) = (55, 25)$ (Example 1).

3. **Projective Ratio Characterization and Conjugate Intersection (`Papers/arxiv_2507_16821/InjectivityAndOverlap.lean`)**:
   - Exact projective ratio characterization of equal imbalances $\delta(x, y) = \delta(u, v)$ over $\mathbb{Q}_{>0}$ for all nonzero pairs in $\mathbb{Z}_{\ge 0}^2$ (Theorem 2; see `## Formalization Notes` for minor statement adjustments).
   - Unconditional proof across all primes that $\mathcal{I} \cap \mu(\mathcal{I}) = \{2/5, 3/7\}$ (Proposition 2, upgrading the preprint's $N \le 200$ check and conjecture to a complete theorem) and the resulting non-primality criterion (Corollary 1).

4. **Imbalance Prime Sieve and Prime Gaps (`Papers/arxiv_2507_16821/SieveAlgorithm.lean`)**:
   - Formalization of Algorithm 1 and the computable sequential sieve `imbalanceSieve`.
   - Complete proof of sieve correctness (`sieveRetains_iff_prime` and `mem_imbalanceSieve_iff_prime`): an integer $p \ge 2$ generates exclusively novel Möbius conjugates $\mu(\delta(p, q))$ ($1 \le q < p$) if and only if $p$ is prime.
   - Prime-gap obstruction characterization (`prime_gap_obstruction_characterization`): every composite integer in a prime gap $(p_1, p_2)$ encounters a Möbius conjugate collision, and $p_2$ is the least obstruction-free integer above $p_1$.

5. **Statement Discrepancy Counterexamples (`Papers/arxiv_2507_16821/Errata.lean` and `## Formalization Notes`)**:
   - Machine-checked counterexamples accompanying the formalization notes in `## Formalization Notes`.
