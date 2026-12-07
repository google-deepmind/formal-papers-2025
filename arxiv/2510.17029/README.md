# On the Algebraic Properties of the Böröczky Configuration

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jake Kettinger and Shahriyar Roshan-Zamir, *On the algebraic properties of the Böröczky configuration* (`arXiv:2510.17029`).

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and the Elliptified Böröczky containment counterexample in `main.tex` (`arXiv:2510.17029`), proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s and no additional axioms.

- **Section 2 (Action of $D_6$ on $\mathbb{P}^2$)**: skew-invariant characterization (`pPoly_dvd_of_isSkewInvariant`, `isSkewInvariant_iff_exists_mul_pPoly`), invariant ring $S = \mathbb{C}[z, u, v]$ and its regularity (`invariantSubalgebra_eq_adjoin`, `isRegularRing_invariantSubalgebra`), Hilbert function of $S_d$ (`finrank_invariantGrade_eq_floor`), $D_6$-orbit cardinalities in the affine chart $U_2$ (`card_d6ProjOrbit_of_mem_U2`), action observations (`rmk: Action Facts`), the scheme morphism $\mathbb{P}^2 \to \mathbb{P}(1, 2, 3)$ (`projMapP2ToP123`, `projMapP2ToP123_base_affineProjPoint_eq_iff`), Engheta's multiplicity equality lemma (`engheta_eq_of_isHeightUnmixed`), and complete-intersection defining ideals of size-$6$ (and size-$3$) $D_6$-orbits in $U_2$ (`single6_complete_intersection`, `single6_complete_intersection_real`, `setIdeal_orbit_three_generated_by_three_quadrics`).
- **Section 3 (The Böröczky construction)**: concurrency criterion $n \mid i + j + k$ (`lines_concurrent_iff`), absence of $4$-fold points (`lineMultiplicity_eq_three_of_mem_boroczkyTriplePoints`), cardinality $|\mathcal{B}_n| = \lfloor n(n - 3)/6 \rfloor + 1$ (`card_boroczkyTriplePoints_floor`), $D_6$-action on $\mathcal{B}_n$ and skew-invariance of $\prod L_j$ (`d6ProjEquiv_mem_boroczkyTriplePoints`, `isSkewInvariant_boroczkyLineProduct`), and exact counts of size-$1$, size-$3$, and size-$6$ orbits for $3 \mid n$ and $6 \mid n$ (`card_boroczkyOrbitsOfSize_one`, `card_boroczkyOrbitsOfSize_three`, `card_boroczkyOrbitsOfSize_six_rat`, `card_boroczkyOrbitsOfSize_three_of_six_dvd`, `card_boroczkyOrbitsOfSize_six_of_six_dvd`).
- **Section 4 (Main results)**: lower bounds on triple points per line (`card_triplePointsOnLine_ge_div_three`, `card_triplePointsOnLine_ge_div_three_add_one`), Waldschmidt constant $\widehat{\alpha}(I_n) = n/3$ (`waldschmidtConstant_boroczkyIdeal`, `tendsto_initialDegree_boroczkyIdeal_div`), smallest skew-invariant element in $I_n$ and degree bounds $\lceil n/3 \rceil \le \alpha(I_n) \le d + 3$ (`smallest_skewInvariant_in_boroczkyIdeal`, `boroczkyIdeal_initialDegree_bounds`), $\alpha(I_{12}) = 5$ (`initialDegree_boroczkyIdeal_twelve`), and $\alpha(I_n^{(3)}) = n$ with $1$-dimensional alternating-sign degree-$n$ component spanned by $\prod L_j$ (`initialDegree_boroczkyIdeal_minimalSymbolicPow_three`, `boroczkyLineProduct_unique_in_symbolicPow_three`).
- **Section 5 & Appendix A (Elliptified Böröczky)**: coordinate ring $\mathbb{Z}[s, t]$, number field $\mathbb{Q}(s, t) \hookrightarrow \mathbb{C}$, $6$-torsion group law on $x^3 + y^3 + z^3 = 0$ (`e6Point_groupLaw`), $18$ unique lines (`card_e6Lines_eq_18`), $57$ double+ points, $48$ triple points, no quadruple points, disjointness from the curve (`card_e6InterPoints`, `card_e6TriplePoints`, `e6_no_quadruple_points`, `e6TriplePoints_disjoint_fermatCubic`), $S_3$-orbit decomposition into $13$ orbits (`e6TriplePoints_eq_biUnion_orbits`, `card_e6Orbit`), non-equivalence with planar $\mathcal{B}_n$ (`no_planar_boroczky_48`), statement of the concluding conjecture (`ElliptifiedBoroczkyConjecture`), and the containment failure $F_{E6} \in I_{E6}^{(3)} \setminus I_{E6}^2$ and $I_{E6}^{(3)} \not\subseteq I_{E6}^2$ over $\mathbb{Q}(s, t)$ and $\mathbb{C}$ (`e6LineProd_mem_minimalSymbolicPow_three`, `e6LineProd_not_mem_sq`, `e6Ideal_sub_minimalSymbolicPow_three_not_le_sq`, `e6Ideal_complex_minimalSymbolicPow_three_not_le_sq`).

Non-theorem items: the empirical Macaulay2 table of minimal generator degrees for $n \in \{18, 24, 30, 36\}$ in Remark `rmk: data min degrees gens` and the Section 6 open problems are computational observations/open questions rather than proved theorems (the $n = 12$ case $\alpha(I_{12}) = 5$ is formally proved). Three literal statement discrepancies in Section 2 where an implicit hypothesis was omitted in the preprint are documented with machine-checked counterexamples and corrected statements in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2510_17029.lean`](Papers/arxiv_2510_17029/): top-level umbrella importing all modules below.
- [`Defs.lean`](Papers/arxiv_2510_17029/Defs.lean): shared carriers, $D_6$-action on $\mathbb{C}[x, y, z]$ and $\mathbb{P}^2_{\mathbb{C}}$, invariant generators $u, v$ and skew-invariant $p$, weighted projective plane $\mathbb{P}(1, 2, 3)$, Böröczky lines $\mathcal{L}_n$, triple points $\mathcal{B}_n$, and ideal $I_n$.
- [`D6Invariants.lean`](Papers/arxiv_2510_17029/D6Invariants.lean): skew-invariants, invariant ring $S = \mathbb{C}[z, u, v]$, Hilbert function of $S_d$, $D_6$-orbit sizes in $U_2$, action properties, and the quotient morphism $\mathbb{P}^2 \to \mathbb{P}(1, 2, 3)$.
- [`D6OrbitIdeals.lean`](Papers/arxiv_2510_17029/D6OrbitIdeals.lean): Engheta's multiplicity equality lemma and complete-intersection defining ideals for size-$6$ (and size-$3$) $D_6$-orbits in $U_2$.
- [`BoroczkyGeometry.lean`](Papers/arxiv_2510_17029/BoroczkyGeometry.lean): concurrency of lines $\mathcal{L}_n$, absence of $4$-fold points, $|\mathcal{B}_n| = \lfloor n(n - 3)/6 \rfloor + 1$, $D_6$-action on $\mathcal{B}_n$, and skew-invariance of $\prod L_j$.
- [`BoroczkyOrbits.lean`](Papers/arxiv_2510_17029/BoroczkyOrbits.lean): orbit-size counts of $\mathcal{B}_n$ under $D_6$ ($3 \mid n$ and $6 \mid n$) and lower bounds on triple points per line of $\mathcal{L}_n$.
- [`MainResults.lean`](Papers/arxiv_2510_17029/MainResults.lean): Waldschmidt constant $\widehat{\alpha}(I_n) = n/3$, skew-invariant degree upper bound on $\alpha(I_n)$, $\alpha(I_{12}) = 5$, and $\alpha(I_n^{(3)}) = n$ with uniqueness of $\prod L_j$.
- [`ElliptifiedBoroczky.lean`](Papers/arxiv_2510_17029/ElliptifiedBoroczky.lean): coordinate ring $\mathbb{Z}[s, t]$, number field $\mathbb{Q}(s, t) \hookrightarrow \mathbb{C}$, and the $E[6]$ group law on $x^3 + y^3 + z^3 = 0$.
- [`ElliptifiedIncidence.lean`](Papers/arxiv_2510_17029/ElliptifiedIncidence.lean): $18$ unique lines, $57$ double+ / $48$ triple / $0$ quadruple points, curve disjointness, $13$ $S_3$-orbits, non-equivalence with $\mathcal{B}_n$, and `ElliptifiedBoroczkyConjecture`.
- [`ElliptifiedCerts.lean`](Papers/arxiv_2510_17029/ElliptifiedCerts.lean): modulo-$31$ full-rank determinant certificates for the $S_3$-isotypic evaluation matrices in degrees $7$–$10$ and the $5 \times 5$ alternating certificate in degree $18$.
- [`ElliptifiedIsotypic.lean`](Papers/arxiv_2510_17029/ElliptifiedIsotypic.lean): defining ideal $I_{E6}$, line product $F_{E6} \in I_{E6}^{(3)}$, $S_3$-isotypic projectors, dimension upper bounds, and vanishing of $(I_{E6})_d$ for $d \le 7$.
- [`ElliptifiedContainment.lean`](Papers/arxiv_2510_17029/ElliptifiedContainment.lean): degree-$8$ generators, exact spans of $(I_{E6})_d$ for $d = 8, 9, 10$, alternating projection, and $I_{E6}^{(3)} \not\subseteq I_{E6}^2$ over $\mathbb{Q}(s, t)$ and $\mathbb{C}$.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2510_17029/ErrataCounterexamples.lean): machine-checked counterexamples for the three literal statement discrepancies recorded in `## Formalization Notes`.

Reusable library support added for this formalization:

- `PaperLib.RingTheory.Ideal.Waldschmidt`: initial degree $\alpha(I)$, Waldschmidt constant $\widehat{\alpha}(I)$, symbolic-power membership via vanishing orders at projective points, and divisibility by linear forms.

## Formalization Notes

The notes below record discrepancies encountered in the compiled LaTeX source `main.tex` of Jake Kettinger and Shahriyar Roshan-Zamir, *On the algebraic properties of the Böröczky configuration* (`arXiv:2510.17029`), where the literal printed statement fails over the stated ambient ring or complex projective plane $\mathbb{P}^2_{\mathbb{C}}$ because an intended hypothesis from the surrounding discussion was omitted. Each entry is accompanied by a machine-checked counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2510_17029/ErrataCounterexamples.lean) and the corrected statement proved in [`D6Invariants.lean`](Papers/arxiv_2510_17029/D6Invariants.lean) or [`D6OrbitIdeals.lean`](Papers/arxiv_2510_17029/D6OrbitIdeals.lean).

---

### 1. Definition of skew-invariance in Remark `rmk: p generates skw-inv` (`main.tex:339–341`)

- **Compiled source statement**: Remark `rmk: p generates skw-inv` defines an element $f \in R = \mathbb{C}[x,y,z]$ to be *skew-invariant* under $D_6$ if for every $g \in D_6$, either $g \cdot f = f$ or $g \cdot f = -f$ (citing Kane, p. 214), and asserts that if $h \in R$ is skew-invariant then $p = y(y - \sqrt{3}x)(y + \sqrt{3}x)$ divides $h$.
- **Counterexample**: Under the literal disjunction $\forall g \in D_6,\ g \cdot h = h \vee g \cdot h = -h$, every $D_6$-invariant polynomial—in particular the constant polynomial $h = 1$—satisfies the condition, yet $p \nmid 1$. Formalized in `Papers.arxiv_2510_17029.rmk_skewInvariant_literal_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2510_17029/ErrataCounterexamples.lean)).
- **Corrected statement**: Using the alternating-sign character definition from Kane (p. 214), $g \cdot h = \det(g)\, h$ for all $g \in D_6$ (`IsSkewInvariant h`), we have $p \mid h$ (and in fact $h$ is skew-invariant if and only if $h = p \cdot s$ for some $s \in R^{D_6}$). Formalized in `Papers.arxiv_2510_17029.pPoly_dvd_of_isSkewInvariant` and `Papers.arxiv_2510_17029.isSkewInvariant_iff_exists_mul_pPoly` ([`D6Invariants.lean`](Papers/arxiv_2510_17029/D6Invariants.lean)). Moreover, `Papers.arxiv_2510_17029.pm_action_iff_invariant_or_skewInvariant` shows that a nonzero polynomial satisfies $\forall g \in D_6,\ g \cdot h = h \vee g \cdot h = -h$ if and only if it is either invariant or skew-invariant.

---

### 2. Complex orbits on the line at infinity in Proposition `prop: Orbitsize` (`main.tex:350–357`)

- **Compiled source statement**: With $k = \mathbb{C}$ fixed at the start of Section 2 (`main.tex:297`) and $D_6$ acting on $\mathbb{P}^2_{\mathbb{C}}$ via $g \cdot [a : b : c] = [g(a,b) : c]$, Proposition `prop: Orbitsize` states without restricting to the affine chart $U_2 = \{z \neq 0\}$ that every $D_6$-orbit $O$ has cardinality $1$, $3$, or $6$.
- **Counterexample**: On the line at infinity $z = 0$ in $\mathbb{P}^2_{\mathbb{C}}$, the circular point $P = [1 : i : 0]$ is fixed by every rotation in $D_6$ (since $(1, i)$ is an eigenvector of the $2\pi/3$ rotation with eigenvalue $e^{-2\pi i/3}$) and exchanged with $[1 : -i : 0]$ by the reflections, yielding the orbit $\{[1 : i : 0], [1 : -i : 0]\}$ of cardinality $2$. Formalized in `Papers.arxiv_2510_17029.prop_orbitSize_literal_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2510_17029/ErrataCounterexamples.lean)).
- **Corrected statement**: For every point $P \in U_2 = \{[a : b : c] \in \mathbb{P}^2_{\mathbb{C}} \mid c \neq 0\}$ (which is the domain used in Remark `rmk: Action Facts` and all subsequent sections), the $D_6$-orbit of $P$ has cardinality $1$, $3$, or $6$. Formalized in `Papers.arxiv_2510_17029.card_d6ProjOrbit_of_mem_U2` ([`D6Invariants.lean`](Papers/arxiv_2510_17029/D6Invariants.lean)).

---

### 3. Orbits of size $6$ on the line at infinity in Proposition `Single6` (`main.tex:407–414`)

- **Compiled source statement**: Proposition `Single6` states without restricting to $U_2$ that the homogeneous defining ideal of any $D_6$-orbit of size $6$ in $\mathbb{P}^2_{\mathbb{C}}$ is a complete intersection generated by two invariant forms of degrees $2$ and $3$. (Its proof uses $z(a) = 1$ from the affine embedding $\mathbb{A}^2 \hookrightarrow U_2 \subset \mathbb{P}^2$.)
- **Counterexample**: On the line at infinity $z = 0$, the point $P = [1 : 2 : 0] \in \mathbb{P}^2_{\mathbb{C}}$ has a $D_6$-orbit of cardinality $6$, yet the linear form $z$ vanishes on the entire orbit. Hence $z \in I(D_6 \cdot P)$, so $\alpha(I(D_6 \cdot P)) = 1$, and $I(D_6 \cdot P)$ cannot be generated by two forms of degrees $2$ and $3$. Formalized in `Papers.arxiv_2510_17029.prop_single6_literal_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2510_17029/ErrataCounterexamples.lean)).
- **Corrected statement**: For every $P \in U_2$ whose $D_6$-orbit has cardinality $6$, the homogeneous defining ideal $I(D_6 \cdot P) \subset \mathbb{C}[x,y,z]$ is a complete intersection generated by the regular sequence $(u - c_2 z^2,\, v - c_3 z^3)$ of two $D_6$-invariant forms of degrees $2$ and $3$ (with $c_2 = u(a) \in \mathbb{C}$, $c_3 = v(a) \in \mathbb{C}$ for $a = (p_0/p_2, p_1/p_2)$, which also covers complex orbits in $U_2$ with $u(a) = 0$ such as $[1 : i : 1]$). For real orbits $w \in \mathbb{R}^2$, $c_2 = r^2$ with $r > 0$. Formalized in `Papers.arxiv_2510_17029.single6_complete_intersection` and `Papers.arxiv_2510_17029.single6_complete_intersection_real` ([`D6OrbitIdeals.lean`](Papers/arxiv_2510_17029/D6OrbitIdeals.lean)).

---

### 4. Prose reference to $\mathcal{B}_{E6}$ in Section 5 (`main.tex:747, 758`)

- In `main.tex:747` and Table `tab:my_label` (`main.tex:758`), the prose refers to "The 48 points of $E[6]$" and "orbits of $E[6]$" where $\mathcal{B}_{E6}$ (the $48$ triple intersection points of $\mathcal{L}$, rather than the $36$ torsion points of $E[6]$) is intended. The formalization proves all orbit-decomposition and ideal-containment results faithfully for $\mathcal{B}_{E6}$ (`Papers.arxiv_2510_17029.e6TriplePoints` in [`ElliptifiedIncidence.lean`](Papers/arxiv_2510_17029/ElliptifiedIncidence.lean)).

## Source & Attribution

- **Title**: *On the algebraic properties of the Böröczky configuration*
- **Author(s)**: Jake Kettinger, Shahriyar Roshan-Zamir
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2510.17029 (`arXiv:2510.17029v1`); arXiv math.AC (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
