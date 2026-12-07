# A $p$-adic criterion for Lehmer's conjecture (`arXiv:2507.20141`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Anup B. Dixit and Sushant Kala, *A $p$-adic criterion for Lehmer's
conjecture* (`arXiv:2507.20141`, source file `p-adic.tex`,
submitted 2025-07-27).

## Formalization Notes

The following discrepancies were identified while formalizing Anup B. Dixit and Sushant Kala,
*A $p$-adic criterion for Lehmer's conjecture* (`arXiv:2507.20141`,
`p-adic.tex`, submitted 2025-07-27), under standard Lean axioms.
All counterexamples below satisfy all standing assumptions of the paper (nonzero algebraic integer
not a root of unity).

### 1. Overlapping $\mathcal{S}_K(\alpha)$ across $\mathcal{Q}_{p,\alpha}$ (`p-adic.tex`, line 465)

In the proof of Theorem `\ref{Main Theorem 3}`, the paper states
$$d = \sum_{K \in \mathcal{Q}_{p,\alpha}} |\mathcal{S}_K(\alpha)|,$$
where $\mathcal{S}_K(\alpha) = \{ \alpha_i : i_p(\alpha_i) \in K \}$. When $\mathcal{Q}_{p,\alpha}$
contains comparable fields $K_0 \subsetneq K$, conjugates generating $K_0$ also belong to
$\mathcal{S}_K(\alpha)$, so the sets $\mathcal{S}_K(\alpha)$ are not pairwise disjoint.

- **Counterexample (`Papers.arxiv_2507_20141.erratum_sum_inLocalFieldSet_ne_natDegree` in
  `Errata.lean`)**: For $\alpha = 2^{1/3}$ (`minpoly ℚ α = X^3 - 2`, $d = 3$) at $p = 5$, one root
  lies in $\mathbb{Q}_5$ and the remaining two generate a quadratic extension $K_2 / \mathbb{Q}_5$,
  giving $\mathcal{Q}_{5,\alpha} = \{\mathbb{Q}_5, K_2\}$, $|\mathcal{S}_{\mathbb{Q}_5}(\alpha)| = 1$,
  $|\mathcal{S}_{K_2}(\alpha)| = 3$, and sum $4 \neq 3$.
- **Formalization**: Partition conjugates by their exact generated local field
  $E_K(\alpha) = \{\alpha_i : \mathbb{Q}_p(i_p(\alpha_i)) = K\}$ (`exactLocalFiber`), giving
  $\sum_{K \in \mathcal{Q}_{p,\alpha}} |E_K(\alpha)| = d$ (`sum_card_exactLocalFiber_eq_natDegree`).
  Because $|E_K(\alpha)| \le |\mathcal{S}_K(\alpha)|$ has a negative sign in Theorem
  `\ref{Main Theorem 3}` (and the denominator satisfies $\sum_K e_K q_K \ge \dots$ only with the
  exact partition), Theorem `\ref{Main Theorem 3}` itself holds verbatim (`absLogHeight₁_ge_multiPrime`
  and `absLogHeight₁_ge_multiPrime_tsum` in `MultiPrime.lean`).

### 2. Double-counting in $\operatorname{ord}_p(D(m_\alpha))$ across $\mathcal{Q}_{p,\alpha}$ (`p-adic.tex`, line 442)

In the proof of Theorem `\ref{Main Theorem 3}`, the paper writes
$$\operatorname{ord}_p(D(m_\alpha)) = \sum_p \sum_{K \in \mathcal{Q}_{p,\alpha}} \nu_K(D(m_\alpha)),$$
which both carries an extraneous outer sum over $p$ and sums $\nu_K(D(m_\alpha))$ over every field
$K \in \mathcal{Q}_{p,\alpha}$ even when $|\mathcal{Q}_{p,\alpha}| > 1$ (and for $\nu_K$ extending
$\operatorname{ord}_p$ on $\mathbb{Q}_p$, each rational integer has $\nu_K(D(m_\alpha)) =
\operatorname{ord}_p(D(m_\alpha))$).

- **Counterexample (`Papers.arxiv_2507_20141.erratum_padicValInt_discr_ne_sum_generatedLocalFields`
  in `Errata.lean`)**: For $\alpha = 2^{1/3}$ (`D(m_\alpha) = -108`), the outer-sum right-hand side
  over $P = \{2, 3, 5\}$ is at least $6 \neq 0 = \operatorname{ord}_5(-108)$, and even at the
  single prime $p = 2$, all three roots generate distinct totally ramified cubic extensions, so
  $|\mathcal{Q}_{2,\alpha}| = 3$ and $\sum_{K \in \mathcal{Q}_{2,\alpha}} \nu_2(-108) = 6 \neq 2 =
  \operatorname{ord}_2(-108)$.
- **Formalization**: Summing pairwise valuations over disjoint ordered conjugate pairs grouped by exact
  generating fibers $E_K(\alpha)$ yields a valid bound for $\operatorname{ord}_p(D(m_\alpha))$ for
  each prime $p$ (`padicValInt_discr_primitiveMinpoly_ge_multi_fiber` in `DiscriminantBound.lean`).

### 3. Over-counting in `\eqref{disc-inequality}` (`p-adic.tex`, lines 450–452 and 502)

Using $\mathcal{S}_K(\alpha)$ rather than $E_K(\alpha)$ in
$$N_{K,x} = \#\{\alpha_i \in \mathcal{S}_K(\alpha) : \alpha_i \equiv x \text{ in } \mathbb{F}_{q_K}\}$$
counts residue-class collisions among conjugates in a proper subfield $K_0 \subset K$ once for every
overfield $K \in \mathcal{Q}_{p,\alpha}$. When many fields in $\mathcal{Q}_{p,\alpha}$ share a
large common subfield such as $\mathbb{Q}_5$, the resulting sum can exceed $\log |D(m_\alpha)|$.

- **Counterexample (`Papers.arxiv_2507_20141.not_disc_inequality_inLocalFieldSet` and
  `not_disc_inequality_inLocalFieldSet_tsum` in `ErrataCorollaryOne.lean`)**: Construct the degree
  $d = 71519$ polynomial `corOnePolyPert`, a $2$-Eisenstein perturbation modulo $5^{30200}$ of
  $\prod_{j=1}^{60000} (X - j) \prod_{n \in N} (X^n - 5)$ where
  $N = \{n \in [3, 239] : 2 \nmid n,\ 5 \nmid n\}$ ($|N| = 95$, $\sum_{n \in N} n = 11519$). Any root
  $\alpha$ is a nonzero non-torsion algebraic integer with $60000$ conjugates in $\mathbb{Q}_5$ and
  $n$ conjugates generating each of the $n$ distinct totally ramified fields $\mathbb{Q}_5(5^{1/n})$
  ($e_K = n$, $q_K = 5$), while $\sum_{K \in T} 1/e_K = 95$. At $p = 5$ alone, Cauchy–Schwarz gives a
  sum strictly exceeding $95 \cdot (60000^2/5 - 60000) \log 5 > \log |D(m_\alpha)|$ (contradicting
  both finite-prime-set sums containing $5$ and the full sum $\sum'_p$).
- **Formalization**: Restrict $N_{K,x}$ to conjugates in $E_K(\alpha)$ (`exactLocalFiber`), as proved in
  `padicValInt_discr_primitiveMinpoly_ge_multi_fiber` (`DiscriminantBound.lean`).

### 4. Literal $\mathcal{S}_K(\alpha)$ form of Corollary `\ref{corollary 1}` (`p-adic.tex`, lines 232–237)

Corollary `\ref{corollary 1}` states
$$h(\alpha) \geq \frac{1}{2} \sum_p \max \left\{0, \frac{1}{d^2} \sum_{K \in \mathcal{Q}_{p,\alpha}}
\left(\frac{|\mathcal{S}_K(\alpha)|^2}{q_K} - |\mathcal{S}_K(\alpha)|\right)
\frac{\log q_K}{n_K}\right\} - \frac{\log d}{2d}$$
for all nonzero algebraic integers $\alpha \in \overline{\mathbb{Q}} \setminus \mu_\infty$. Because
the same over-counting occurs when $\mathcal{S}_K(\alpha) \neq E_K(\alpha)$, this literal
statement also fails in general.

- **Counterexample (`Papers.arxiv_2507_20141.not_literal_corollary_one` and
  `not_literal_corollary_one_tsum` in `ErrataCorollaryOne.lean`)**: For the same degree-$71519$
  algebraic integer $\alpha$ as above, the upper bound on $\log M(\alpha)$ shows that $h(\alpha)$ is
  strictly less than the right-hand side of literal Corollary `\ref{corollary 1}`, both for every
  finite prime set $P$ containing $5$ and for the full $\sum'_p$.
- **Repairs (`MultiPrime.lean`)**:
  1. Replacing $\mathcal{S}_K(\alpha)$ by the exact generating fiber $E_K(\alpha)$ yields an
     unconditional theorem (`absLogHeight₁_ge_multiPrime_fiber` and
     `absLogHeight₁_ge_multiPrime_fiber_tsum`).
  2. Keeping $\mathcal{S}_K(\alpha)$ verbatim holds under the additional hypothesis
     $\mathcal{S}_K(\alpha) = E_K(\alpha)$ for every $K \in \mathcal{Q}_{p,\alpha}$
     (`absLogHeight₁_ge_multiPrime_literal_of_eq`), for instance when no field in
     $\mathcal{Q}_{p,\alpha}$ strictly contains another.

## Source & Attribution

- **Title**: *A p-adic criterion for Lehmer's conjecture*
- **Author(s)**: Anup B. Dixit, Sushant Kala
- **Copyright**: Copyright © 2025 Anup B. Dixit, Sushant Kala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.20141 (`arXiv:2507.20141v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved unconditionally **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

- **Single-local-field results (Section 1 & Section 3)**: Northcott's finiteness theorem,
  Mahler's discriminant inequality $|D(m_\alpha)| \le d^d M(\alpha)^{2d-2}$, the discriminant
  lower bound on $h(\alpha)$, the $p$-adic valuation lower bound for conjugates in $K/\mathbb{Q}_p$,
  Equation (6), Theorem `\ref{Main Theorem}`, Proposition `\ref{Main Theorem 2}`, Equation (7)
  (`\eqref{equation-1}`), and Corollary `\ref{corollary I}` are formalized verbatim and verified on
  explicit degree-$64$ $2$-adic witnesses.
- **Multi-prime & totally $p$-adic results (Section 1 & Section 3)**: Theorem `\ref{Main Theorem 3}`
  (summable over primes with explicit finite-support cutoff $p < d^2$), equivalence of
  `IsTotallyPadic` with embeddings into $\overline{\mathbb{Q}_p}$ and $\mathbb{C}_p$, and the
  Remark establishing $\liminf_{\alpha \in \mathcal{O}_{\mathbb{Q}^{tp}}} h(\alpha) \ge
  \frac{\log p}{2p}$ are formalized verbatim.
- **Source statement discrepancies (`## Formalization Notes`)**: In the proof of Theorem `\ref{Main Theorem 3}`
  and in the literal statement of Corollary `\ref{corollary 1}`, the conjugate subsets
  $\mathcal{S}_K(\alpha) = \{\alpha_i : i_p(\alpha_i) \in K\}$ need not be pairwise disjoint
  across $K \in \mathcal{Q}_{p,\alpha}$. Explicit algebraic integer counterexamples (at $d = 3$
  and $d = 71519$) are formalized under standard Lean axioms in `Errata.lean` and
  `ErrataCorollaryOne.lean`, while `MultiPrime.lean` provides the repaired fiber-corrected form of
  Corollary `\ref{corollary 1}` using the disjoint fibers $E_K(\alpha) = \{\alpha_i:
  \mathbb{Q}_p(i_p(\alpha_i)) = K\}$ (`absLogHeight₁_ge_multiPrime_fiber_tsum`) and recovers the
  literal statement whenever $\mathcal{S}_K(\alpha) = E_K(\alpha)$
  (`absLogHeight₁_ge_multiPrime_literal_of_eq`).

## Module Map

- **`PaperLib.NumberTheory.Height.LehmerConjecture`**: Paper-independent definition of
  `NumberField.LehmerConjectureOn` and `NumberField.LehmerConjecture`, closure properties,
  Northcott asymptotic criterion (`lehmerConjectureOn_of_tendsto_mul_absLogHeight₁`), and
  unconditional bounds on non-integral and rational elements.
- **`Papers.arxiv-2507.20141` (`Papers/arxiv_2507_20141.lean`)**: Top-level re-export umbrella.
- **`Papers/arxiv_2507_20141/Defs.lean`**: Galois conjugate finset `conjugateSet`, local invariants
  (`localDegree`, `localRamificationIndex`, `localInertiaDegree`, `localResidueCard`),
  $\mathcal{S}_K(\alpha)$ (`inLocalFieldSet`), $\mathcal{Q}_{p,\alpha}$ (`generatedLocalFields`),
  exact partition fibers $E_K(\alpha)$ (`exactLocalFiber`), and `IsTotallyPadic`.
- **`Papers/arxiv_2507_20141/ArchimedeanDiscriminant.lean`**: Northcott's finiteness theorem,
  nonvanishing of $D(m_\alpha)$, Mahler's discriminant inequality, and Equation `(3)`.
- **`Papers/arxiv_2507_20141/PadicValuation.lean`**: Spectral additive $p$-adic valuation
  `padicValAlgCl` on $\overline{\mathbb{Q}_p}$, agreement with `padicValInt` and the normalized
  local valuation, $1/e_K$ residue separation, and the ultrametric Gauss identity on
  `TauCeti.primitiveMinpoly`.
- **`Papers/arxiv_2507_20141/DiscriminantBound.lean`**: $p$-adic discriminant lower bounds for
  single local fields, disjoint fibers across $\mathcal{Q}_{p,\alpha}$, and multi-prime finite sums
  (with vanishing for $p \ge d^2$).
- **`Papers/arxiv_2507_20141/SingleLocalField.lean`**: Equation (6), Theorem `\ref{Main Theorem}`,
  Proposition `\ref{Main Theorem 2}`, Equation `\eqref{equation-1}`, Corollary `\ref{corollary I}`,
  and explicit degree-$64$ $2$-adic witnesses.
- **`Papers/arxiv_2507_20141/MultiPrime.lean`**: Totally $p$-adic invariance across $\overline{\mathbb{Q}_p}$
  and $\mathbb{C}_p$, Theorem `\ref{Main Theorem 3}`, the $\liminf$ remark on
  $\mathcal{O}_{\mathbb{Q}^{tp}}$, fiber-corrected Corollary `\ref{corollary 1}`, and explicit
  non-vacuity checks.
- **`Papers/arxiv_2507_20141/Errata.lean`**, **`ErrataPoly.lean`**, **`ErrataRoots.lean`**,
  **`ErrataCorollaryOne.lean`**: Henselian local-ring and Eisenstein lifting infrastructure,
  $\alpha = 2^{1/3}$ overlap counterexamples (`p-adic.tex` lines 442 and 465), and the degree-$71519$
  $5$-adic counterexample disproving literal `\eqref{disc-inequality}` and literal Corollary
  `\ref{corollary 1}`.
