# Formalization of `arXiv:2504.00571v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Ramesh Prasad Panda's paper on cyclic
separability and the equality of vertex connectivity and cyclic vertex connectivity for power
graphs of finite $p$-groups, cyclic groups, dihedral groups, and dicyclic groups.

## Source & Attribution

- **Title**: *On finite groups whose power graphs satisfy certain connectivity conditions*
- **Author(s)**: Ramesh Prasad Panda
- **Copyright**: Copyright © 2025 Ramesh Prasad Panda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.00571 (`arXiv:2504.00571v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are
  an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All declarations are placed inside `namespace Papers.arxiv_2504_00571` and proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems, using
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Group.powerGraph`,
`SimpleGraph.vertexConnectivity`, `SimpleGraph.IsCyclicallySeparable`,
`SimpleGraph.cyclicVertexConnectivity`, `Multiplicative (ZMod n)`, `DihedralGroup`, and
`QuaternionGroup`).

Every compiled definition, lemma, proposition, and theorem in `main.tex`
(`arXiv:2504.00571v1`) is formalized. Four local statement discrepancies in the source preprint
are witnessed by concrete counterexamples on finite groups and replaced by their exact sharp
characterizations (detailed below in `## Formalization Notes`).

## Formalization Notes

Four compiled statements in Ramesh Prasad Panda, *"On finite groups whose power graphs satisfy
certain connectivity conditions"* (`arXiv:2504.00571v1`, `main.tex`)
require local refinements; in each case we formalize concrete counterexamples alongside the sharp
repaired theorem in `namespace Papers.arxiv_2504_00571`:

1. **Section 1, reduced power-graph cutset equivalence** (`main.tex:112–113`, `arXiv:2504.00571v1`):
   - *Compiled statement*: "$X$ is a cutset $\mathcal{P}(C_n)$ if and only if $X \setminus
     (O_n \cup O_1)$ is a cutset of $\mathcal{P}'(C_n)$" (and analogously for cyclic cutsets).
   - *Note*: The reverse implications require the containment $O_n \cup O_1 \subseteq X$ from
     Lemma 1.1. Taking $X = \emptyset$ gives $X \setminus (O_n \cup O_1) = \emptyset$, which is a
     vertex cutset of $\mathcal{P}'(C_6)$ and a cyclic vertex cutset of $\mathcal{P}'(C_{35})$,
     whereas $\emptyset$ is never a cutset of the connected graph $\mathcal{P}(C_n)$.
   - *Counterexamples & sharp repair* (`Papers/arxiv_2504_00571/CyclicSeparability.lean`):
     `Papers.arxiv_2504_00571.isVertexCutset_properPowerGraph_empty_zmod_six`,
     `Papers.arxiv_2504_00571.isCyclicVertexCutset_properPowerGraph_empty_zmod_thirtyFive`,
     `Papers.arxiv_2504_00571.isVertexCutset_powerGraph_iff_properPowerGraph`, and
     `Papers.arxiv_2504_00571.isCyclicVertexCutset_powerGraph_iff_properPowerGraph`.

2. **Section 2.1, Proposition 2.8** (`main.tex:297–342`, `arXiv:2504.00571v1`):
   - *Compiled statement*: "For any $x \in C_n$ of order $p_k^{\beta}$, $1 \leq k \leq r$,
     $N([x])$ is a minimum cutset of $\mathcal{P}(C_n)$ if and only if $\beta = \alpha_k$, and
     $\alpha_k = 2$ or $n$ is a product of two distinct primes."
   - *Note*: The literal equivalence fails in both directions: (i) $\alpha_k = 2$ is a misprint
     for $p_k = 2$ (line 341) and still fails when $r \ge 3$ because $Y_k$ need not be a minimum
     cutset ($C_{60}$ with $\mathrm{o}(x) = 4$ has $\beta = \alpha_1 = 2$ yet
     $|N([x])| = 30 > 24 = \alpha(60)$); (ii) on $C_{24}$ with $\mathrm{o}(x) = 8$, $N([x])$ is a
     minimum cutset of size $12$ although $\alpha_1 = 3 \neq 2$ and $24$ is not a product of two
     distinct primes; and (iii) lines 330–331 factor $\prod_{i \neq k} p_i^{\alpha_i - 1}$ out of
     $-p_k^{\beta - 1}(p_k - 2)$, omitting that $n / p_k^{\alpha_k}$ must be prime when $p_k > 2$
     ($C_{12}$ with $\mathrm{o}(x) = 3$ has $|N([x])| = 7 > 6 = \kappa(\mathcal{P}(C_{12}))$).
     With $m = n / p_k^{\alpha_k}$, $|N([x])| = |Y_k|$ holds iff $\beta = \alpha_k$ and ($p_k = 2$
     or $m$ is prime), and $N([x])$ is a minimum cutset iff $\beta = \alpha_k$, $\omega(n) = 2$,
     and ($p_k = 2$ or $m$ is prime).
   - *Counterexamples & sharp repair* (`Papers/arxiv_2504_00571/CyclicCutsets.lean`):
     `Papers.arxiv_2504_00571.not_isMinimumVertexCutset_externalNeighborSet_zmod_sixty`,
     `Papers.arxiv_2504_00571.isMinimumVertexCutset_externalNeighborSet_zmod_twentyFour`,
     `Papers.arxiv_2504_00571.not_isMinimumVertexCutset_externalNeighborSet_zmod_twelve`,
     `Papers.arxiv_2504_00571.ncard_externalNeighborSet_prime_pow_eq_cyclicPrimeCutsetSize_iff`,
     and `Papers.arxiv_2504_00571.isMinimumVertexCutset_externalNeighborSet_prime_pow_iff`.

3. **Section 2.1, Theorem 2.10** (`main.tex:381–388`, Case 4 at `main.tex:521–555`,
   `arXiv:2504.00571v1`):
   - *Compiled statement*: States $\kappa(\mathcal{P}(C_n)) = c\kappa(\mathcal{P}(C_n))$ if and
     only if (i) $n$ has at least two prime factors, (ii) $n \neq p_1 p_2$ for primes $p_1 < p_2$
     with $p_1 \leq 3$, and (iii) $n \neq 4 p$ for any odd prime $p$.
   - *Note*: In Case 4 ($\mathrm{o}(x) = 6$, $r \ge 3$), line 546 requires
     $(2^{\alpha_1} - 1)(3^{\alpha_2} - 1) > \phi(2^{\alpha_1} 3^{\alpha_2})$, which fails at
     $\alpha_1 = \alpha_2 = 1$. Every $n = 6 p^k$ ($p \ge 5$ prime, $k \ge 1$) satisfies (i)–(iii)
     yet has $\kappa(\mathcal{P}(C_n)) \neq c\kappa(\mathcal{P}(C_n))$ (for instance,
     $\kappa(\mathcal{P}(C_{30})) = 12 \neq 14 = c\kappa(\mathcal{P}(C_{30}))$). In addition,
     Lemma 2.9 (`\label{lem3}`, `main.tex:347`) writes "$n$ is a prime factor" for "$n$ is a
     prime power" (and $n$ having fewer than two prime factors, covering $n = 1$).
   - *Counterexamples & sharp repair* (`Papers/arxiv_2504_00571/CyclicConnectivityEqualityCases.lean`
     and `Papers/arxiv_2504_00571/CyclicConnectivityEquality.lean`):
     `Papers.arxiv_2504_00571.vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_six_mul_prime_pow`,
     `Papers.arxiv_2504_00571.vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_zmod_thirty`,
     `Papers.arxiv_2504_00571.not_literal_cyclic_connectivity_equality_zmod_thirty`,
     `Papers.arxiv_2504_00571.vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_iff_of_isCyclic`,
     and `Papers.arxiv_2504_00571.vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_zmod_iff`
     (adding condition (iv) $n \neq 6 p^k$ for prime $p \ge 5$, $k \ge 1$).

4. **Section 2.2, Theorem 2.12** (`main.tex:640–665`, `arXiv:2504.00571v1`):
   - *Compiled statement*: Asserts that for $n \ge 3$, $\mathcal{P}(Q_{4n})$ is cyclically separable
     if and only if (i) $n$ is not a power of $2$, (ii) $n$ is not a prime number, and
     (iii) $n \neq 6$.
   - *Note*: Line 662 treats the involution $a^n$ as adjacent to all vertices of $\mathcal{P}(Q_{4n})$,
     whereas $a^n$ is non-adjacent to rotations of odd order greater than $1$. Thus for every
     prime $p \ge 5$, the $(p - 1)$-clique $O_p \subseteq \langle a \rangle$ and the $3$-clique
     $\{a^p, b, a^p b\}$ have no edges between them, so $\mathcal{P}(Q_{4p})$ is cyclically
     separable (e.g., $Q_{20}$ at $n = 5$). Replacing condition (ii) by "$n \neq 3$" yields the
     exact characterization.
   - *Counterexamples & sharp repair* (`Papers/arxiv_2504_00571/DicyclicConnectivity.lean`):
     `Papers.arxiv_2504_00571.isCyclicallySeparable_powerGraph_quaternionGroup_five`,
     `Papers.arxiv_2504_00571.not_literal_thmdicyclic`, and
     `Papers.arxiv_2504_00571.isCyclicallySeparable_powerGraph_quaternionGroup_iff`.

## Module Map

- **`Papers/arxiv_2504_00571.lean`**: umbrella entry point re-exporting all eight modules below.
- **`Papers/arxiv_2504_00571/CyclicSeparability.lean`**: generator classes $[x]$, order sets $O_d$,
  subgroups $H_d$, Lemma 1.1 (`orderSet_card_union_one_subset_of_isVertexCutset`), reduced power
  graph $\mathcal{P}'(C_n)$ equivalences with $C_6$/$C_{35}$ counterexamples, Lemma 2.1
  (`isCyclicallySeparable_iff_of_iso`), and Theorem 2.4
  (`isCyclicallySeparable_powerGraph_iff_of_isCyclic`, `isCyclicallySeparable_powerGraph_zmod_iff`).
- **`Papers/arxiv_2504_00571/CyclicNeighborhoods.lean`**: Equation (1) vertex degree formula
  (`degree_powerGraph_of_isCyclic`), Lemma 2.5 (`ncard_externalNeighborSet_generatorSet`),
  Lemma 2.6 (`ncard_externalNeighborSet_prime_pow`), Lemma 2.7
  (`ncard_externalNeighborSet_lt_of_prime_pow_lt`), and $\{2, 3\}$-order neighborhood and cutset
  lemmas.
- **`Papers/arxiv_2504_00571/CyclicCutsets.lean`**: Lemma 1.2
  (`isMinimalVertexCutset_cyclicPrimeCutset`, `ncard_cyclicPrimeCutset`), Lemma 1.3
  (`vertexConnectivity_powerGraph_le_cyclicAlpha`), Lemma 1.4
  (`isMinimumVertexCutset_cyclicPrimeCutset_of_two_primes`,
  `vertexConnectivity_powerGraph_of_two_primes`), and repaired Proposition 2.8
  (`isMinimumVertexCutset_externalNeighborSet_prime_pow_iff`) with $C_{60}$, $C_{24}$, and $C_{12}$
  counterexamples.
- **`Papers/arxiv_2504_00571/CyclicConnectivityEqualityCases.lean`**: exact connectivities for
  $n = 4 p$ (`vertexConnectivity_powerGraph_four_mul_prime`,
  `cyclicVertexConnectivity_powerGraph_four_mul_prime`), Lemma 2.9
  (`vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_of_lem3`), the $n = 6 p^k$ family
  (`vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_six_mul_prime_pow`), and the $C_{30}$
  counterexample (`not_literal_cyclic_connectivity_equality_zmod_thirty`).
- **`Papers/arxiv_2504_00571/CyclicConnectivityEquality.lean`**: complete converse case analysis
  and sharp repaired Theorem 2.10
  (`vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_iff_of_isCyclic`,
  `vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_zmod_iff`), plus concrete witnesses on
  $C_{18}$ and $C_{20}$.
- **`Papers/arxiv_2504_00571/PGroupConnectivity.lean`**: finite $p$-group power-graph
  characterizations — Theorem 2.2 (`isCyclicallySeparable_powerGraph_iff_of_isPGroup`) and
  Theorem 2.3 (`vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_iff_of_isPGroup`), plus
  concrete witnesses on $C_5 \times C_5$, $C_4 \times C_4$, and $Q_8$.
- **`Papers/arxiv_2504_00571/DihedralConnectivity.lean`**: dihedral power-graph decomposition
  (`dihedralPowerGraphComplOneIso`), Theorem 2.11 (`isCyclicallySeparable_powerGraph_dihedralGroup_iff`),
  $\kappa(\mathcal{P}(D_{2n})) = 1 \neq c\kappa(\mathcal{P}(D_{2n}))$ (Theorem 2.13, dihedral
  case), and witness on $D_{36}$.
- **`Papers/arxiv_2504_00571/DicyclicConnectivity.lean`**: dicyclic subgroup structure, $Q_{20}$
  counterexample (`isCyclicallySeparable_powerGraph_quaternionGroup_five`, `not_literal_thmdicyclic`),
  repaired Theorem 2.12 (`isCyclicallySeparable_powerGraph_quaternionGroup_iff`),
  $\kappa(\mathcal{P}(Q_{4n})) = 2 \neq c\kappa(\mathcal{P}(Q_{4n}))$ (Theorem 2.13, dicyclic
  case), and witnesses on $Q_{12}$, $Q_{16}$, $Q_{24}$, and $Q_{36}$.
- **Shared library infrastructure**: `PaperLib.Combinatorics.SimpleGraph.CyclicConnectivity`
  (`SimpleGraph.IsCyclicVertexCutset`, `SimpleGraph.IsCyclicallySeparable`,
  `SimpleGraph.cyclicVertexConnectivity`, `SimpleGraph.Iso.isCyclicallySeparable_iff`) and
  `PaperLib.Combinatorics.SimpleGraph.VertexCutset` (vertex cutsets, minimal/minimum cutsets,
  dominating-set deletion reduction, twin-clique saturation, and connectivity comparison criteria).
