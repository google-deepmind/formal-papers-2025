# Triangular Isomonodromic Solutions to a Fuchsian System from Superelliptic Curves (`arXiv:2507.10692v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Triangular isomonodromic solutions to a Fuchsian system from
superelliptic curves* by Anwar Al Ghabra, Benjamin Piché, and Vasilisa Shramchenko
(`arXiv:2507.10692v3`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

This document records mathematical inaccuracies found in compiled statements of Anwar Al Ghabra,
Benjamin Piché, and Vasilisa Shramchenko, *Triangular isomonodromic solutions to a Fuchsian system
from superelliptic curves*, `arXiv:2507.10692v3` (`TriangularRHa.tex`).

### 1. Section 3, Example 6 (Eq. (19))

- **Location**: `TriangularRHa.tex`, Section 3, Example 6, Eq. (19) (lines 463–466).
- **Source claim**: When taking $\gamma_j$ to be a small contour encircling $t$ points
  $P_z^{(1)}, \dots, P_z^{(t)}$ in the fiber above $z$, the paper writes
  $$\kappa_j(z) = -\frac{2\pi i m}{jn}\sum_{r=1}^t \epsilon_r \prod_{i=1}^N (z - a_i)^{jn/m}$$
  and states that $\epsilon_r$ ($r = 1, \dots, t$) are *different* $m$-th roots of unity (independent
  of $j$).
- **Issue**: Evaluating $w(P_z^{(r)})^{jn}$ at the $t$ distinct fiber points above $z$ yields
  $\zeta_r^{jn} \prod_{i=1}^N (z - a_i)^{jn/m}$, where $\zeta_1, \dots, \zeta_t$ are distinct $m$-th
  roots of unity corresponding to the sheets of the covering. The powers $\zeta_r^{jn}$ are $m$-th
  roots of unity, but they depend on $j$ and need not be distinct whenever $\gcd(j, m) > 1$.
- **Counterexample**: On the superelliptic curve $w^3 = \zeta - a_1$ ($m = 3$, $N = 1$, $n = 1$,
  $a_1 = 0$) with $j = 3$ and $t = 2$, any two distinct fiber points $P_z^{(1)}, P_z^{(2)}$ above
  $z \neq 0$ satisfy $w(P_z^{(1)})^3 = z = w(P_z^{(2)})^3$, so their residue coefficients satisfy
  $\zeta_1^{3 \cdot 1} = 1 = \zeta_2^{3 \cdot 1}$ and cannot be distinct $3$rd roots of unity.
  Formalized in `Papers.arxiv_2507_10692.example_residues_distinct_roots_counterexample`.
- **Formalization**: Express the residue sum with $\zeta_r^{jn}$ for distinct $m$-th roots of unity
  $\zeta_1, \dots, \zeta_t$ (so $\epsilon_r^{(j)} = \zeta_r^{jn}$ depends on $j$, and equals $1$ for
  all $r$ when $m \mid j$). Formalized in `Papers.arxiv_2507_10692.example_residues_case2`.

### 2. Section 5.1, Eq. (31) (`\nu_{jn\alpha}`)

- **Location**: `TriangularRHa.tex`, Section 5.1, Eq. (31) (lines 899–900).
- **Source claim**: For $n > 0$ with $\gcd(n, m) = 1$, $s = \gcd(m, N)$, $m_1 = m/s$, $N_1 = N/s$,
  and $m_1 \mid j$, the paper writes the prefactor in the residue of $\Omega_i^{(j)}$ at
  $\infty_\alpha$ ($\alpha \in \{1, \dots, s\}$) as
  $$\nu_{jn\alpha} = -m_1 e^{2\pi i j n (\alpha - 1)/s}.$$
- **Issue**: Near $\infty_\alpha$, the local coordinate $\xi_\alpha$ satisfies
  $\zeta = \xi_\alpha^{-m_1}$ and $w(\xi_\alpha) = e^{2\pi i (\alpha - 1)/m} \xi_\alpha^{-N_1} (1 + O(\xi_\alpha^{m_1}))$.
  Raising $w$ to the power $jn$ produces the root-of-unity factor $e^{2\pi i j n (\alpha - 1)/m}$
  with denominator $m$, not $s = \gcd(m, N)$. When $m_1 \mid j$, writing $j = q m_1$, the exponent
  simplifies to $2\pi i q n (\alpha - 1)/s$, which differs from $2\pi i j n (\alpha - 1)/s$ whenever
  $m_1 \not\equiv 1 \pmod s$.
- **Counterexample**: On $w^4 = (\zeta - 0)(\zeta - 1)$ ($m = 4$, $N = 2$, $s = 2$, $m_1 = 2$,
  $N_1 = 1$) with $n = 1$, $j = 2$, $i = 2$ (0-indexed `1`), and $\alpha = 2$ (0-indexed `1`), the
  true residue of $\Omega_2^{(2)}$ at $\infty_2$ is $1$ (using $e^{2\pi i \cdot 2 \cdot 1 / 4} = -1$,
  giving $\nu_{2,1,2} = -2(-1) = 2$), whereas the $1/s$ formula gives
  $-2 e^{2\pi i \cdot 2 \cdot 1 / 2} = -2$ and predicts residue $-1 \neq 1$.
  Formalized in `Papers.arxiv_2507_10692.omegab_prefactor_counterexample`.
- **Formalization**: Replace the prefactor with $-m_1 e^{2\pi i j n (\alpha - 1)/m}$ (implemented in
  `RiemannSurface.inftyResidueFactor` and proved in
  `Papers.arxiv_2507_10692.residue_omegaDiff_inftyPt_of_dvd`). Because the contour coefficient
  divides by this same factor, it cancels completely in Eq. (32) and Corollary 10
  (`Papers.arxiv_2507_10692.residue_omegaDiff_inftyPt_div_factor_indep_alpha`), leaving all
  subsequent formulas in Section 5.1 unaffected.

## Source & Attribution

- **Title**: *Triangular isomonodromic solutions to a Fuchsian system from superelliptic curves*
- **Author(s)**: Anwar Al Ghabra, Benjamin Piché, Vasilisa Shramchenko
- **Copyright**: Copyright © 2026 Anwar Al Ghabra, Benjamin Piché, Vasilisa Shramchenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.10692 (`arXiv:2507.10692v3`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

Every definition, lemma, theorem, corollary, and worked example in `arXiv:2507.10692v3` is
formalized under standard Lean axioms without `sorry` or custom axioms, built on genuine compact
Riemann surface carriers (`TauCeti.PunctureFilling`, `TauCeti.RiemannSurface.OneForm`,
`TauCeti.IsAnalyticContinuationAlong`, and `Nat.Partition`).

Two minor inaccuracies in `arXiv:2507.10692v3` (the `j`-independence/distinctness claim for the
roots of unity $\epsilon_r$ in Example 6, Eq. (19), and the denominator $s$ instead of $m$ in
$\nu_{jn\alpha}$ in Section 5.1, Eq. (31)) are documented with formal counterexamples and adjusted
formulations in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers/arxiv-2507.10692/`)

- `Papers/arxiv-2507.10692.lean`: umbrella export importing all paper modules.
- `Papers/arxiv-2507.10692/PartitionMatrix.lean`: partition-weighted exponential sums
  `partitionWeight`, upper-triangular unipotent Toeplitz matrix `upperTriangularM`, diagonal matrix
  `diagonalD`, multiplication/inversion laws, and the logarithmic-derivative identities
  `upperTriangularMDeriv_mul_inv` and `upperTriangularM_conj_diagonalDDeriv_mul_inv`.
- `Papers/arxiv-2507.10692/Schlesinger.lean`: Fuchsian and Schlesinger systems
  (`IsFuchsianSolution`, `IsFundamentalFuchsianSolution`, `IsSchlesingerSolution`), meromorphic
  differentials `omegaDiff`, holomorphic deformations of affine `1`-cycles (`deformClosedCurve`,
  `deformComplexCycle`), Theorem 1 (`schlesingerMatrix_isSchlesingerSolution`), and diagonal sum at
  infinity (`neg_sum_schlesingerMatrix_eq_diagonal`).
- `Papers/arxiv-2507.10692/MainTheorem.lean`: Section 3 — Definition 2 (`kappaIntegral`,
  `kappaIntegralDeriv`), Lemma 3 (`neg_mul_kappaIntegral_add_deriv`), Theorem 4
  (`isFundamentalFuchsianSolution_fuchsianSolutionMatrix`,
  `exists_nhds_isFundamentalFuchsianSolution`), Example 5 (`schlesingerMatrix_five_eq`,
  `fuchsianSolutionMatrix_five_eq`), Example 6 (`fuchsianSolutionMatrix_zero_cycles`,
  `example_residues_case2`, `example_residues_distinct_roots_counterexample`), and Lemma 7
  (`matrix_MD_deriv_and_inv`).
- `Papers/arxiv-2507.10692/Monodromy.lean`: Section 4 — monodromy matrices `monodromyDiag`,
  `monodromyHat`, `monodromyMatrix`, analytic continuation of logarithmic branches and `κ_r`,
  Example 8 (`example_contours_two_sheeted`), Theorem 9 (`monodromy_fuchsianSolutionMatrix`,
  `monodromy_of_any_analyticContinuation`), isomonodromy under branch-point deformations
  (`monodromy_isomonodromic_on_deformBall`), and non-resonant conjugacy to `exp(2πi B^{(i)})` and
  `exp(2πi B^{(\infty)})`.
- `Papers/arxiv-2507.10692/PolynomialSolutions.lean`: Section 5.1 (positive `n`) — residues at
  `∞_α`, counterexample `omegab_prefactor_counterexample`, polynomial Schlesinger solutions
  `polySchlesingerMatrix` and `isSchlesingerSolution_polySchlesingerMatrix`, Corollary 10 (`polyR`,
  `isFundamentalFuchsianSolution_polyR`), and Example 11.
- `Papers/arxiv-2507.10692/RationalSolutions.lean`: Section 5.2 (negative `n`) — residues at finite
  branch points `P_{a_ν}`, vanishing residue sums (`sum_residue_omegaDiff_finiteBranchPt_eq_zero`),
  rational Schlesinger solutions `ratSchlesingerMatrix` and
  `isSchlesingerSolution_ratSchlesingerMatrix`, Corollary 12 (`ratS`,
  `isFundamentalFuchsianSolution_ratS`), and Example 13.

### Reusable Library Modules (`PaperLib/Analysis/Complex/`)

- `PaperLib/Analysis/Complex/RiemannSurfaceIntegral.lean`: piecewise-$C^1$ closed curves and
  complex `1`-cycles on Riemann surfaces, integration of `1`-forms, exact differentials, Cauchy
  residue integration on small chart circles, and differentiation under contour integrals.
- `PaperLib/Analysis/Complex/SuperellipticCurve.lean`: compact superelliptic Riemann surfaces
  $w^m = \prod_{i=1}^N (\zeta - a_i)$ constructed via puncture filling, meromorphic projections
  `zeta` and `wFun`, local charts at finite branch points and points at infinity, and exact
  identities for superelliptic meromorphic differentials.
- `PaperLib/Analysis/Complex/SuperellipticResidue.lean`: explicit residue formulas for
  superelliptic differentials at finite branch points and points at infinity using generalized
  binomial sums over simplexes, plus small-circle integration helpers.
