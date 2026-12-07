# Elliptic Virtual Structure Constants and Gromov–Witten Invariants for Complete Intersections in Weighted Projective Space

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Jinzenji and K. Kuwata, *"Elliptic Virtual Structure Constants and Gromov–Witten Invariants for Complete Intersections in Weighted Projective Space"*, *SIGMA* **22** (2026), 023, `arXiv:2504.14273v5`, DOI `10.3842/SIGMA.2026.023`.

## Source & Attribution

- **Title**: *Elliptic Virtual Structure Constants and Gromov–Witten Invariants for Complete Intersections in Weighted Projective Space*
- **Author(s)**: Masao Jinzenji, Ken Kuwata
- **Copyright**: Copyright © 2026 Masao Jinzenji, Ken Kuwata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.14273 (`arXiv:2504.14273v5`); DOI: https://doi.org/10.3842/SIGMA.2026.023; SIGMA 22 (2026), 023, 24 pages
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint/published paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Conjectures 3.1 and 3.2**: Following Section 3 (`sigma26-023.tex`, lines 246–250 and 283–287), the genus-$0$ and genus-$1$ mirror identities are formalized as explicit `Prop` predicates (`GenusZeroMirrorIdentity` in `GenusZeroMirrorMap.lean` and `EllipticMirrorIdentity` in `EllipticMirrorBCOV.lean`), together with proved bidirectional characterizations (`genusZeroMirrorIdentity_iff`, `ellipticMirrorIdentity_iff`) and mirror-extracted Gromov–Witten realizations (`mirrorGWZero`, `mirrorGWOne`, `genusZeroMirrorIdentity_mirrorGWZero`, `ellipticMirrorIdentity_mirrorGWOne`).
- **General Theory vs. Section 5 Numerical Examples**: Sections 2–4 and Proposition 5.1 (Appendix A) are formalized in full generality for arbitrary ambient weights $a : \mathrm{Fin}\,N \to \mathbb{N}$ and degrees $k : \mathrm{Fin}\,m \to \mathbb{N}$. For the numerical tests in Section 5, every model is equipped with an explicit `WeightedCompleteIntersection` carrier and cone quasi-smoothness proof (`IsQuasiSmoothOnCone`), and the mirror-map, B-model/A-model generating series, Gromov–Witten, BCOV, and Getzler checks are proved up to degree $d \le 2$ for $P(1,1,1,2\mid 4)$, $P(1,1,1,1,2\mid 6)$, $P(1,1,1,1,4\mid 8)$, $P(1,1,1,2,5\mid 10)$, $(2,2)_5$, $(2,2,2)_6$, $(2,2,3)_7$, and $P(1,1,1,1,2\mid 2,2)$, and at degree $d = 1$ for $P(1,1,1,1,2\mid 2)$, $P(1,1,1,1,2\mid 4)$, $(2,2,2)_7$, and $P(1,1,1,1,1,2\mid 2,2)$. Higher-degree rows ($d \in \{3, 4, 5\}$) printed in the paper's computer-generated Tables 1–9 go beyond these fixed-degree verifications, while all general definitions, selection rules, and mirror-extraction identities hold for all $d \in \mathbb{N}$.
- **Formalization Notes**: Seven proved source discrepancies (each witnessed by a formal counterexample and repaired in the formalization) and three minor notational clarifications are documented in [Formalization Notes](#formalization-notes).

## Module Map

All declarations live in `namespace Papers.arxiv_2504_14273` and are exported via `Papers/arxiv_2504_14273.lean`:

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| [`WeightedCompleteIntersection.lean`](Papers/arxiv_2504_14273/WeightedCompleteIntersection.lean) | §2, §3 | Weighted projective orbit space & scheme, toric polytope $\Delta^*$ & singular locus ($P(1,1,1,2)$ and $P(1,1,1,2,5)$), $CH^1$ exact sequence, `WeightedCompleteIntersection`, `IsQuasiSmoothOnCone`, total Chern series, GW selection rules |
| [`ResidueFoundations.lean`](Papers/arxiv_2504_14273/ResidueFoundations.lean) | §3, §4.1–4.2 | Partitions `partitionSym`, polynomials `polyE`/`polyW`/`polyQ`, sequential chain/arm/loop residue operators, complex scaling homogeneity vanishing theorems |
| [`GenusZeroVirtualConstants.lean`](Papers/arxiv_2504_14273/GenusZeroVirtualConstants.lean) | §3 | Genus-$0$ integrand and virtual structure constants `genusZeroVirtualConst`, selection rule, string/divisor laws, degree-$1$ univariate reduction, $P(1,1,1,1,2\mid 6)$ check |
| [`GenusZeroMirrorSeries.lean`](Papers/arxiv_2504_14273/GenusZeroMirrorSeries.lean) | §3 | `perturbedTwoPointB`, mirror coordinates `mirrorCoordSeries`, Novikov substitution `mirrorSubstMap`, order-agreement & truncation theory |
| [`GenusZeroMirrorMap.lean`](Papers/arxiv_2504_14273/GenusZeroMirrorMap.lean) | §3, §5.2 | Constructive inverse `mirrorInvSubstMap`, two-sided composition inverses, `GenusZeroMirrorIdentity` (Conjecture 3.1), rational curve counts $n_d$ |
| [`EllipticVirtualConstants.lean`](Papers/arxiv_2504_14273/EllipticVirtualConstants.lean) | §4.1–4.2 | `topChernPoly`, `symmetricFactorR`, Type (i)–(iv) graph integrands & residues (`resTypeI`–`resTypeIV`), `ellipticVirtualConst`, Type (iv) closed form |
| [`EllipticVirtualStructureProperties.lean`](Papers/arxiv_2504_14273/EllipticVirtualStructureProperties.lean) | §3, §5.2, App. A | Genus-$1$ selection rules, string/divisor/degree-$1$ laws, complete Appendix A proof of Proposition 5.1 (`resTypeIII_eq_zero_of_isCalabiYau`) |
| [`EllipticMirrorBCOV.lean`](Papers/arxiv_2504_14273/EllipticMirrorBCOV.lean) | §3, §5.2 | `ellipticBSeries` ($F_1^B$), `mirrorEllipticASeries` ($F_1^A$), `EllipticMirrorIdentity` (Conjecture 3.2), BCOV bijection & formal log identity (Eq. (5.5)) |
| [`MirrorTruncationEngine.lean`](Papers/arxiv_2504_14273/MirrorTruncationEngine.lean) | §3, §4.2, §5 | Degree-$K$ polynomial truncation engine for mirror inversion and degree $1$–$3$ partition/residue reduction lemmas |
| [`DegreeTwoResidueReductions.lean`](Papers/arxiv_2504_14273/DegreeTwoResidueReductions.lean) | §3, §4.2, §5 | Bézout/Taylor residue helpers and $d = 2$ univariate/bivariate residue reductions for genus-$0$ and Type (i)–(iii) elliptic constants |
| [`DegreeTwoReductions.lean`](Papers/arxiv_2504_14273/DegreeTwoReductions.lean) | §3, §5 | Closed-form $d \le 1$ and Calabi–Yau $d = 2$ formulas for mirror inversions, `mirrorGWZero`, and `mirrorGWOne` |
| [`FanoHypersurfaceExamples.lean`](Papers/arxiv_2504_14273/FanoHypersurfaceExamples.lean) | §5.1 | Quasi-smooth realizations and numerical checks for $P(1,1,1,2\mid 4)$ ($d \le 2$), $P(1,1,1,1,2\mid 2)$ ($d = 1$), and $P(1,1,1,1,2\mid 4)$ ($d = 1$) |
| [`CalabiYauHypersurfaceExamples.lean`](Papers/arxiv_2504_14273/CalabiYauHypersurfaceExamples.lean) | §5.2 | Numerical checks up to $d = 2$ ($F_1^B$, $F_1^A$, $n_d$, $m_d$) for $P(1,1,1,1,2\mid 6)$, $P(1,1,1,1,4\mid 8)$, and $P(1,1,1,2,5\mid 10)$ |
| [`ProjectiveCompleteIntersectionExamples.lean`](Papers/arxiv_2504_14273/ProjectiveCompleteIntersectionExamples.lean) | §5.3 | Quasi-smooth models and numerical checks up to $d = 2$ for $(2,2)_5$ (Table 5) and the $K3$ surface $(2,2,2)_6$ |
| [`ProjectiveCompleteIntersectionThreefolds.lean`](Papers/arxiv_2504_14273/ProjectiveCompleteIntersectionThreefolds.lean) | §5.3 | Quasi-smooth models and numerical checks for $(2,2,2)_7$ ($d = 1$, Table 6) and $(2,2,3)_7$ ($d \le 2$, Table 7) |
| [`WeightedCompleteIntersectionExamples.lean`](Papers/arxiv_2504_14273/WeightedCompleteIntersectionExamples.lean) | §5.4 | Numerical checks for $P(1,1,1,1,2\mid 2,2)$ ($d \le 2$, Table 8) and quasi-smooth model & $d = 1$ checks for $P(1,1,1,1,1,2\mid 2,2)$ (Table 9) |

## Formalization Notes

This section documents mathematical discrepancies observed while formalizing
`sigma26-023.tex` (`arXiv:2504.14273v5`,
*SIGMA* 22 (2026), 023, DOI `10.3842/SIGMA.2026.023`). All items below are
repairable typographical or indexing slips in the source manuscript (none
invalidates the paper's virtual structure constant framework or numerical tables);
each discrepancy is proved explicitly via a genuine counterexample on canonical
carriers and repaired under standard Lean axioms in `Papers.arxiv_2504_14273`.

1. **Singular locus of weighted projective space $P(1, 1, 1, 2, 5)$ (`sigma26-023.tex`, Section 2, line 120; `arXiv:2504.14273v5`)**
   - *Source text*: Line 120 states: *"The singular locus of the weighted projective spaces treated in this paper is always a single point."*
   - *Mathematical issue*: For $P(1, 1, 1, 2, 5)$ (introduced on line 143 and studied in Section 5.2), toric singularity criterion (i) (line 113) identifies two distinct $0$-dimensional singular strata: $(0 : 0 : 0 : 1 : 0)$ and $(0 : 0 : 0 : 0 : 1)$ (corresponding to codimension-$4$ cones omitting $v_4$ and $v_5$, respectively).
   - *Lean verification and resolution*: `Papers.arxiv_2504_14273.singPtP11125_four_ne_five`, `Papers.arxiv_2504_14273.toricSingularLocus_weightsP11125`, and `Papers.arxiv_2504_14273.not_subsingleton_toricSingularLocus_weightsP11125` in `Papers/arxiv_2504_14273/WeightedCompleteIntersection.lean` prove that `toricSingularLocus weightsP11125` consists of precisely two distinct points. The explicit decic Calabi–Yau hypersurface `cyP11125_10` avoids both points (`disjoint_orbitZeroLocus_cyP11125_10_singularLocus`).

2. **Moduli space dimension and genus-$0$ / genus-$1$ selection rules (`sigma26-023.tex`, Section 3, lines 165, 170–171 (Equation (3.1)), and line 227; `arXiv:2504.14273v5`)**
   - *Source text*: Lines 165 and 170–171 write $N - m - 1 + (\sum a_i - \sum k_j) d + (3g - 3) + \sum_{a=2}^{N-m-1} n_a$ (missing the factor $(1 - g)$ multiplying $N - m - 1$), while line 227 prints $(\sum a_i - \sum k_j) d + N - m - 2 = \sum_{j=0}^{N-m-1} n_j (j - 1)$ at $g = 0$ (missing the $-2$ from $3g - 3 + 1$ when shifting the summation lower limit from $j = 2$ to $j = 0$).
   - *Mathematical issue*: At $g = 1$, the unscaled formula retains $(N - m - 1)$ instead of vanishing, whereas line 228 correctly omits $N - m - 1$; at $g = 0$, substituting $(3 \cdot 0 - 3) + (1 - 0)(N - m - 1) = N - m - 4$ yields $+ (N - m - 4)$ rather than $+ (N - m - 2)$ (matching line 197 for the two-point virtual structure constants after the $a + b$ insertions).
   - *Lean verification and resolution*: `Papers.arxiv_2504_14273.unscaledEq21SelectionRule_one_iff_of_satisfies`, `Papers.arxiv_2504_14273.erratum2a_counterexample_P11112_2`, `Papers.arxiv_2504_14273.not_shiftedLine227GenusZeroRule_of_satisfies`, and `Papers.arxiv_2504_14273.erratum2b_counterexample_P11112_2` in `Papers/arxiv_2504_14273/WeightedCompleteIntersection.lean` prove both discrepancies on $P(1, 1, 1, 1, 2 \mid 2)$ at $d = 1$, $n = (0, 0, 0, 2)$. `SatisfiesGWSelectionRule` implements the exact virtual dimension $(N - m - 1)(1 - g) + c_1 d + (3g - 3)$ via `AlgebraicGeometry.expectedVirtualDim`.

3. **Spurious $j = d$ propagator in the genus-$0$ virtual structure constant integrand (`sigma26-023.tex`, Section 3, line 188; `arXiv:2504.14273v5`)**
   - *Source text*: Line 188 multiplies over $j = 1, \dots, d$ the factor $\frac{\prod_{p=1}^m e_{k_p}(z_{j-1}, z_j)}{(\prod_{p=1}^m k_p z_j)(2 z_j - z_{j-1} - z_{j+1})}$ followed by $(\prod_{p=1}^m k_p z_d)$, which cancels only $\prod_{p=1}^m k_p z_d$ at $j = d$ and leaves a stray $2 z_d - z_{d-1}$ denominator (with $z_{d+1} = 0$).
   - *Mathematical issue*: The true terminal factor at $j = d$ omits both $\prod_{p=1}^m k_p z_d$ and $2 z_d - z_{d-1} - z_{d+1}$ (so the propagator product runs over $1 \le j \le d - 1$); retaining $2 z_d - z_{d-1}$ shifts the homogeneity degree by $-1$ and causes the $d = 1$ residue on $P(1, 1, 1, 1, 2 \mid 6)$ with $(\alpha, \beta) = (2, 0)$ to vanish instead of giving $8316$.
   - *Lean verification and resolution*: `Papers.arxiv_2504_14273.genusZeroPrintedSpuriousIntegrand_homog`, `Papers.arxiv_2504_14273.genusZeroPrintedSpurious_one_eq_zero`, and `Papers.arxiv_2504_14273.genusZeroVirtualConst_P11112_6_two_zero_one` in `Papers/arxiv_2504_14273/GenusZeroVirtualConstants.lean`.

4. **Superscript coordinate index vs. exponent in classical $d = 0$ two-point terms (`sigma26-023.tex`, Section 3, lines 216 and 222; `arXiv:2504.14273v5`)**
   - *Source text*: Lines 216 and 222 print $\frac{\prod_{l=1}^m k_l}{\prod_{i=1}^N a_i} (x^1)^{N - m - 1 - a - b}$ and $\frac{\prod_{l=1}^m k_l}{\prod_{i=1}^N a_i} (t^1)^{N - m - 1 - a - b}$, respectively.
   - *Mathematical issue*: By line 206 ($\delta_{a+b+c, N-m-1}$) and line 236 ($t^p(x^*) = x^p + O(q)$), the classical $d = 0$ term is linear in the coordinate variable $x^{N - m - 1 - a - b}$ (resp. $t^{N - m - 1 - a - b}$), where the superscript is the coordinate index rather than a power of $x^1$ (resp. $t^1$).
   - *Lean verification and resolution*: `Papers.arxiv_2504_14273.perturbedTwoPointB_classical_sum` and `Papers.arxiv_2504_14273.perturbedTwoPointB_classical_p1112_4_ne_sq` in `Papers/arxiv_2504_14273/GenusZeroMirrorSeries.lean` (and `perturbedTwoPointA` in `Papers/arxiv_2504_14273/GenusZeroMirrorMap.lean`) witness this on $P(1, 1, 1, 2 \mid 4)$ at $\alpha = \beta = 0$.

5. **Top Chern monomial $c_T(z)$ in Type (i) elliptic integrands (`sigma26-023.tex`, Section 4.2, line 349; `arXiv:2504.14273v5`)**
   - *Source text*: Line 349 defines $c_T(z) := c_{N - m - 1} z$.
   - *Mathematical issue*: For $f_\Gamma$ in line 354–359 to satisfy the genus-$1$ homogeneity / selection rule in arbitrary dimension $D = N - m - 1$, $c_T(z)$ must have degree $N - m - 1$, i.e., $c_T(z) = c_{N - m - 1} z^{N - m - 1}$ (which agrees with line 349 only when $N - m - 1 = 1$, i.e., curves). On the $K3$ complete intersection $(2, 2, 2)_6$ ($N - m - 1 = 2$) at $d = 1$, using $c_2 z$ gives $\mathrm{Res}_{\mathrm{type\,(i)}} = 0$, failing to cancel $\mathrm{Res}_{\mathrm{type\,(iv)}} = -8$.
   - *Lean verification and resolution*: `Papers.arxiv_2504_14273.topChernPoly_eq_printed_of_dim_eq_one` and `Papers.arxiv_2504_14273.erratum5_counterexample_K3_222_6` in `Papers/arxiv_2504_14273/EllipticVirtualConstants.lean`.

6. **Product upper bound in partition symmetry factor $\mathrm{Sym}(\sigma)$ (`sigma26-023.tex`, Section 4.1, line 309; `arXiv:2504.14273v5`)**
   - *Source text*: Line 309 prints $\mathrm{Sym}(\sigma) = \frac{(l(\sigma) - 1)!}{\prod_{i=1}^{l(\sigma)} \mathrm{mul}(\sigma, i)!}$, whereas line 311 defines $\mathrm{mul}(\sigma, i)$ for $1 \le i \le d$.
   - *Mathematical issue*: Since parts $i$ with $l(\sigma) < i \le d$ can occur with multiplicity $\ge 2$ starting at $d = 6$ (namely $\sigma = (3, 3)$, where $l(\sigma) = 2$ and $\mathrm{mul}(\sigma, 3) = 2$), the product in the denominator must run over $1 \le i \le d$.
   - *Lean verification and resolution*: `Papers.arxiv_2504_14273.partitionSym_eq_partitionSymPrinted_of_le_five` (showing agreement for all $d \le 5$) and `Papers.arxiv_2504_14273.partitionSym_ne_partitionSymPrinted_partition33` (showing $1/2 \neq 1$ at $\sigma = (3, 3) \in P_6$) in `Papers/arxiv_2504_14273/ResidueFoundations.lean`.

7. **Sign in the sequential residue pole location for Type (i), (ii), (iii) graphs (`sigma26-023.tex`, Section 4.2, lines 387 and 389; `arXiv:2504.14273v5`)**
   - *Source text*: Line 387 writes $z_{i,j} = \frac{z_{i,j+1} - z_{i,j-1}}{2}$ and line 389 writes $z_i = \frac{z_{i+1} - z_{i-1}}{2}$.
   - *Mathematical issue*: The integrands in lines 358, 363, and 371 contain the propagator factor $2 z - z_{\mathrm{prev}} - z_{\mathrm{next}}$, whose zero locus is the *plus*-sign average $\frac{z_{\mathrm{prev}} + z_{\mathrm{next}}}{2}$ (matching line 193 in the genus-$0$ definition), not the difference.
   - *Lean verification and resolution*: `Papers.arxiv_2504_14273.residue_loopTwoTestIntegrand_truePole_ne_zero` and `Papers.arxiv_2504_14273.chainStepTwoPropagator_printed_ne_zero` in `Papers/arxiv_2504_14273/ResidueFoundations.lean`.

### Minor Notational Clarifications

- **Section 5.1, line 427**: Line 427 writes $\langle (\mathcal{O}_{h^2})^2 \rangle_{1, 1} = 4$ and $\langle (\mathcal{O}_{h^2})^3 \rangle_{1, 1} = 448$ (with subscript $1, 1$ instead of $1, 2$ and $1, 3$) immediately below $\langle (\mathcal{O}_{h^2})^d \rangle_{1, d}$ on line 426; formalized at the intended curve degree $d = 2$ in `Papers.arxiv_2504_14273.p1112_4_ellipticASeries_and_gw_up_to_d2`.
- **Section 5.4, line 864**: Prose before Table 9 writes $m_d = \langle (\mathcal{O}_{h^2})^a (\mathcal{O}_{h^3})^b \rangle_{1, d}$ while Table 9 itself labels the column $N^1_{d, a, b}$.
- **Appendix A, line 1001**: Prints $\sum_{j=1}^m k_m$ in place of $\sum_{j=1}^m k_j$; the Calabi–Yau condition is $\sum_{i=1}^N a_i = \sum_{j=1}^m k_j$ (`IsCalabiYauWCI`), matching line 1038 ($\sum_{i=1}^m k_i$).
