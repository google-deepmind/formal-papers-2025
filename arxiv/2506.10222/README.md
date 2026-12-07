# Ordinarization Numbers of Numerical Semigroups (`arXiv:2506.10222v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Ordinarization numbers of numerical semigroups* by Sogol Cyrusian and Nathan Kaplan (`arXiv:2506.10222v2`, *Communications in Algebra* (2026) 1–24, DOI: `10.1080/00927872.2026.2615092`).

## Formalization Notes

Source: Sogol Cyrusian and Nathan Kaplan, *"Ordinarization numbers of numerical semigroups"*, `arXiv:2506.10222v2` (`Cyrusian_Kaplan_Ordinarization_Numbers_of_Numerical_Semigroups_arXiv_v2.tex`).

Below we record statement discrepancies in `arXiv:2506.10222v2` encountered during formalization, each verified by a compiling counterexample on canonical carriers together with the corresponding amended statement.

### 1. Proposition 1.6(2) (line 165): Omitted $g \notin \{3, 5\}$ Hypothesis

- **Compiled statement (`arXiv:2506.10222v2`, line 165)**:
  *"Let $g \ge 1$. The unique numerical semigroup of genus $g$ and ordinarization number $\lfloor \frac{g}{2} \rfloor$ is $\{0, 2, 4, \ldots, 2g, 2g+1, 2g+2, \ldots\}$."*
- **Observation**: In the cited source (M. Bras-Amorós, *J. Pure Appl. Algebra* 216 (2012), no. 11, 2507–2518, Lemma 4), uniqueness is stated for $g \notin \{3, 5\}$.
  - At $g = 3$, $\lfloor 3 / 2 \rfloor = 1$, and $\langle 3, 4 \rangle = \{0, 3, 4, 6, 7, \ldots\}$ has genus $3$ and ordinarization number $1$, distinct from $\langle 2, 7 \rangle = \{0, 2, 4, 6, 7, \ldots\}$ (indeed $n_{3, 1} = 3$ by Proposition 2.1).
  - At $g = 5$, $\lfloor 5 / 2 \rfloor = 2$, and $\langle 4, 5, 11 \rangle = \{0, 4, 5, 8, 9, 10, 11, \ldots\}$ has genus $5$ and ordinarization number $2$, distinct from $\langle 2, 11 \rangle$ (indeed $n_{5, 2} = 2$ by Theorem 3.5).
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2506_10222.exists_ne_closure_two_odd_genus_three`, `Papers.arxiv_2506_10222.exists_ne_closure_two_odd_genus_five`, and `Papers.arxiv_2506_10222.not_forall_unique_ordinarizationNumber_eq_half` (`Papers/arxiv-2506.10222/OrdinarizationTree.lean`).
  - Amended statement (for $1 \le g$ with $g \neq 3$ and $g \neq 5$): `AddSubmonoid.eq_closure_two_odd_of_ordinarizationNumber_eq_half` and `AddSubmonoid.ordinarizationNumber_closure_two_odd` (`PaperLib/NumberTheory/NumericalSemigroup/Ordinarization.lean`).

### 2. Proposition 5.4 (lines 840–845): Display Writes $\langle a_i, b_i, c_i \rangle$ in Place of $\langle b_i c_i, a_i c_i, a_i b_i \rangle$

- **Compiled statement (`arXiv:2506.10222v2`, lines 840–845)**: For an infinite sequence of pairwise relatively prime triples $(a_i, b_i, c_i)$ with $2 \le a_i < b_i < c_i$ and $a_1 < a_2 < \cdots$, the displayed limit reads
  $$\lim_{i \to \infty} \frac{r(\langle a_i, b_i, c_i \rangle)}{g(\langle a_i, b_i, c_i \rangle)} = \frac{1}{6}.$$
- **Observation**: As indicated by the opening sentence of the proof (line 848: *"let $S = \langle bc, ac, ab \rangle$ be the supersymmetric numerical semigroup corresponding to $a, b, c$"*) and the preceding sentence (line 839), the intended semigroup in the display is the supersymmetric numerical semigroup $S_i = \langle b_i c_i, a_i c_i, a_i b_i \rangle$. For the literal non-supersymmetric closure $\langle a_i, b_i, c_i \rangle$, taking the pairwise coprime triples $(a_i, b_i, c_i) = (4i + 3, 4i + 4, 4i + 5)$ yields the interval semigroup $\langle 4i + 3, 4i + 4, 4i + 5 \rangle$, which for every $i \ge 1$ has $g(S_i) = (2i + 1)(2i + 2)$ and $r(S_i) = i(i + 2)$ by Theorem 6.2, giving
  $$\lim_{i \to \infty} \frac{r(\langle 4i + 3, 4i + 4, 4i + 5 \rangle)}{g(\langle 4i + 3, 4i + 4, 4i + 5 \rangle)} = \frac{1}{4} \neq \frac{1}{6}.$$
- **Lean counterexamples and repair** (`Papers/arxiv-2506.10222/Supersymmetric.lean`):
  - Counterexample and negation of literal display: `Papers.arxiv_2506_10222.tendsto_ordinarizationNumber_div_genus_counterexample` and `Papers.arxiv_2506_10222.not_tripleClosureLimitOneSixth`.
  - Amended statement for $S_i = \langle b_i c_i, a_i c_i, a_i b_i \rangle$: `Papers.arxiv_2506_10222.tendsto_ordinarizationNumber_div_genus_supersymmetric_three` and `Papers.arxiv_2506_10222.tendsto_ordinarizationNumber_div_genus_supersymmetric_three_of_strictMono`.

### 3. Definition 3.9 (line 379) and Proof Displays for Proposition 2.1 (lines 460–466)

- **Ehrhart series constant term (`arXiv:2506.10222v2`, Definition 3.9, line 379)**: The display writes $1 + \sum_{n=0}^\infty i(P, n) z^n$ for the Ehrhart series of a rational polytope $P \subset \mathbb{R}^d$. Because $0 \in 0 \cdot P$ implies $i(P, 0) = 1$ for every nonempty $P$, adding a leading $1$ produces constant term $2$ rather than $1$; the standard Ehrhart series is $\sum_{n=0}^\infty i(P, n) z^n = 1 + \sum_{n=1}^\infty i(P, n) z^n$. Formalized in `Papers.arxiv_2506_10222.constantCoeff_one_add_mk_ehrCount_ne_ehrhartSeries` and `Papers.arxiv_2506_10222.IsRationalPolytope.ehrhartSeries_eq_one_add` (`Papers/arxiv-2506.10222/FixedOrdinarization.lean`).
- **Intermediate $g = 0$ evaluation in the proof of Proposition 2.1 (`arXiv:2506.10222v2`, lines 460–466)**: Proposition 2.1 is stated for all nonnegative integers $g \ge 0$, whereas the intermediate polytope counts in its proof, $N_1(g) = \frac{3}{8}(g + 2)(g - \frac{4}{3})$ (for even $g$) and $N_2(g) = \lfloor \frac{g - 1}{2} \rfloor$, both evaluate to $-1$ at $g = 0$ while $P_1(0) = P_2(0) = \emptyset$ gives $N_1(0) = N_2(0) = 0$. Since $(-1) - (-1) = 0$, Proposition 2.1 itself holds for all $g \ge 0$ (`Papers.arxiv_2506_10222.ordinarizationCount_one_rat`); the intermediate counts are formalized with $g = 0$ boundary witness `Papers.arxiv_2506_10222.ordOneCount1_zero_and_ordOneCount2_zero` and sharp domain guards $g \ge 2$ (`ordOneCount1_even_rat`) and $g \ge 1$ (`ordOneCount2_eq`, `ordOneCount2_int_floor`).

## Source & Attribution

- **Title**: *Ordinarization numbers of numerical semigroups*
- **Author(s)**: Sogol Cyrusian, Nathan Kaplan
- **Copyright**: Copyright © 2026 Sogol Cyrusian, Nathan Kaplan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.10222 (`arXiv:2506.10222v2`); DOI: https://doi.org/10.1080/00927872.2026.2615092; *Comm. Algebra* (2026) 1–24
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2506.10222v2`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, corollaries, and worked examples in `arXiv:2506.10222v2` (Sections 1–6) are formalized inside `namespace Papers.arxiv_2506_10222`:

- **Ordinarization tree and effective generators (Sections 1–2)**: characterization $r(S) = \lvert S \cap \{1, \ldots, g\}\rvert$, extremal bound $r(S) \le \lfloor g / 2 \rfloor$ and characterization of equality for $g \notin \{3, 5\}$, strict decrease of effectivity $h(S') < h(S)$ along edges of $\mathcal{T}_g$ (Theorem 2.5, Lemma 2.6, Corollary 2.7), the upper bound $\lfloor m(S) / 2 \rfloor$ on children with $h(S') = 0$ (Theorem 2.8, Lemma 2.9) and its sharpness on $\langle 7, 8, 10, 11, 12, 13 \rangle$, the infinite Kunz-coordinate family of numerical semigroups with $h(S) = 4$ and at least one child in $\mathcal{T}_g$ (Proposition 2.10), and the cited background genus/effectivity asymptotics of Zhai (2013) and O'Dorney (2013) (Theorems 1.1 and 2.3, via `PaperLib.NumberTheory.NumericalSemigroup.ZhaiAsymptotics`, independent of the paper's new results in Sections 2–6).
- **Semigroups with fixed ordinarization number (Sections 2–3)**: closed-form period-$2$ degree-$2$ quasi-polynomial formula and monotonicity for $n_{g, 1}$ (Proposition 2.1, Example 3.3), eventual quasi-polynomiality of $g \mapsto n_{g, r}$ of exact degree $2r$ for every fixed $r \ge 1$ via parametric Presburger lattice-point enumeration (Theorem 3.4, Proposition 3.8), and the exact period-$12$ degree-$4$ quasi-polynomial formula for $n_{g, 2}$ together with $n_{g, 2} \le n_{g+1, 2}$ for all $g$ (Theorem 3.5, Corollary 3.6).
- **Embedding dimension $2$ (Sections 4–5)**: Frobenius number and genus (Proposition 4.1), minimal-generator factorizations, smallest Betti element, and right-angled simplex point count (Lemmas 4.3 and 4.4, Corollary 4.5), horizontal-line floor sum (Proposition 4.6), sharp rational bounds on $r(\langle a, b \rangle)$ (Theorem 4.7), linear quasi-polynomial representation in $b$ of period dividing $a$ (odd $a$) or $2a$ (even $a$) and explicit formulas for $2 \le a \le 6$ (Proposition 4.8, Example 4.9), the Barlow–Popoviciu formula (Remark 4.10, Theorem 4.11), and the asymptotic limit $r(\langle a_i, b_i \rangle) / g(\langle a_i, b_i \rangle) \to 1 / 4$.
- **Supersymmetric numerical semigroups (Section 5)**: symmetric and supersymmetric characterizations, Frobenius number and genus (Proposition 5.3), smallest Betti element $\prod_{i=1}^n a_i$, binomial factorization-count formula (Proposition 5.5), nested floor-minimum ordinarization sum (Proposition 5.6), explicit invariants $g = 1290, r = 228$ for $(3, 5, 7, 11)$ (Example 5.7), and the embedding-dimension-$3$ supersymmetric limit $r(\langle b_i c_i, a_i c_i, a_i b_i \rangle) / g(\langle b_i c_i, a_i c_i, a_i b_i \rangle) \to 1 / 6$ (Proposition 5.4; see `## Formalization Notes` for the literal display $\langle a_i, b_i, c_i \rangle$).
- **Interval numerical semigroups (Section 6)**: Frobenius number and genus of $\langle a, a + 1, \ldots, a + x \rangle$ (Lemma 6.1), parity-split closed-form formulas for $r(\langle a, a + 1, \ldots, a + x \rangle)$ (Theorem 6.2), specializations for $x = 1$, $(a - 1)/2 \le x < a - 1$ (Example 6.3), and $(a - 1)/3 \le x < (a - 1)/2$ (Example 6.4), plus concrete benchmark invariants for $\langle 7, 8, 9 \rangle$ and $\langle 8, 9, 10 \rangle$.

### Open Conjecture Hypotheses

- Conjectures 1.2, 1.3, and 1.5 of Bras-Amorós are formalized as `Prop` definitions `AddSubmonoid.BrasAmorosFibonacciConjecture`, `AddSubmonoid.BrasAmorosMonotoneConjecture`, and `AddSubmonoid.BrasAmorosOrdinarizationConjecture` in `PaperLib.NumberTheory.NumericalSemigroup.Ordinarization`, with their implications (`AddSubmonoid.brasAmorosMonotoneConjecture_of_fibonacci`, `AddSubmonoid.brasAmorosMonotoneConjecture_of_ordinarization`, and `AddSubmonoid.brasAmorosMonotoneConjecture_iff_sum_effectivity`) proved conditionally under standard Lean axioms.

## Module Layout

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2506.10222.lean` | Top-level umbrella re-exporting all seven paper modules |
| `Papers/arxiv-2506.10222/OrdinarizationTree.lean` | Sections 1–2: ordinarization tree $\mathcal{T}_g$, effective generators, $h = 0$ child bound, $h = 4$ Kunz family, and Zhai/O'Dorney asymptotic corollaries |
| `Papers/arxiv-2506.10222/Factorizations.lean` | Sections 3–4: $F(S) \le 2g(S) - 1$, minimal-generator factorizations, multi-factorization elements, smallest Betti element, and right-angled simplex lattice bijection |
| `Papers/arxiv-2506.10222/FixedOrdinarization.lean` | Sections 2–3: canonical rational polyhedra/polytopes, Ehrhart series, $n_{g, 1}$ formula, and eventual quasi-polynomiality of $n_{g, r}$ of degree $2r$ |
| `Papers/arxiv-2506.10222/OrdinarizationTwo.lean` | Section 3: exact period-$12$ degree-$4$ quasi-polynomial for $n_{g, 2}$, rational polytopes $P^*(g)$ and $\mathrm{PolyEx}(g)$, and $n_{g, 2} \le n_{g+1, 2}$ |
| `Papers/arxiv-2506.10222/EmbeddingDimTwo.lean` | Sections 4–5: embedding-dimension-$2$ Frobenius/genus, floor-sum formula, rational bounds, linear quasi-polynomials, Barlow–Popoviciu formula, and $1 / 4$ ratio limit |
| `Papers/arxiv-2506.10222/Supersymmetric.lean` | Section 5: symmetric and supersymmetric semigroups, binomial factorization counts, nested ordinarization sum, $(3, 5, 7, 11)$ example, and $1 / 6$ ratio limit |
| `Papers/arxiv-2506.10222/IntervalSemigroup.lean` | Section 6: interval numerical semigroups $\langle a, \ldots, a + x \rangle$, Frobenius/genus, parity-split ordinarization formulas, and worked examples |

Supporting general prerequisites live in `PaperLib.NumberTheory.NumericalSemigroup.Ordinarization`, `PaperLib.NumberTheory.NumericalSemigroup.ZhaiAsymptotics`, `PaperLib.Combinatorics.Enumerative.QuasiPolynomialDegree`, and `PaperLib.Combinatorics.Enumerative.ParametricPresburger`. Statement discrepancies in `arXiv:2506.10222v2` are documented in `## Formalization Notes`.
