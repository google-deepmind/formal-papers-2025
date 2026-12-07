# Formalization of `arXiv:2507.12340v1`: *Dimension sequences of modular forms*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all definitions, dimension and trace formulas, multiplicative bounds,
kernel-verified finite-range and primorial certificates, main theorems, tables, discussion
counterexamples, and conjecture bridges in Erick Ross, *Dimension sequences of modular forms*
(`main.tex`, `arXiv:2507.12340v1`).

## Formalization Notes

The notes below record the mathematical statement discrepancy identified while formalizing Erick Ross,
*Dimension sequences of modular forms*, `arXiv:2507.12340v1`
(https://arxiv.org/abs/2507.12340; *Research in Number Theory* 11, Article 74, 2025,
DOI: https://doi.org/10.1007/s40993-025-00659-1; CC BY 4.0).

---

### 1. Sign of prime and prime-square values in the prose newspace Dirichlet convolution kernel $\beta$ (Section 2, `main.tex` lines 241–244)

- **Source location**: `main.tex` (`arXiv:2507.12340v1`),
  Section 2, lines 241–244 (immediately preceding Formula 2.2):
  > *"Let $\beta$ be the multiplicative function satisfying $\beta(p) = 2$, $\beta(p^2) = -1$, and
  > $\beta(p^r) = 0$ for $r \ge 3$. Then the dimension of $S_{2k}^{\mathrm{new}}(N)$ can be
  > obtained as a convolution of $\beta$ with $\dim S_{2k}(N)$ [Cohen–Strömberg, Corollary 13.3.7]:
  > $$\dim S_{2k}^{\mathrm{new}}(N) = \sum_{M \mid N} \beta(N / M) \dim S_{2k}(M).$$"*

- **Mathematical analysis**: By Atkin–Lehner–Li theory, the full-space and newspace dimensions are
  related by Dirichlet convolution with the divisor-counting function
  $d(m) = \sum_{e \mid m} 1 = (\zeta * \zeta)(m)$:
  $$\dim_{\mathbb{C}} S_{2k}(\Gamma_0(N))
    = \sum_{M \mid N} d(N / M) \dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(M)).$$
  Dirichlet inversion replaces $d = \zeta * \zeta$ by its Dirichlet inverse $\mu * \mu$, which is
  multiplicative with prime-power values
  $$(\mu * \mu)(p) = -2, \qquad (\mu * \mu)(p^2) = 1, \qquad (\mu * \mu)(p^r) = 0 \quad (r \ge 3).$$
  In lines 241–244 of `arXiv:2507.12340v1`, the prime and prime-square signs of $\beta$ are negated
  ($\beta(p) = +2$ and $\beta(p^2) = -1$ instead of $-2$ and $+1$). At level $N = 2 \ge 1$ and
  $k = 6 \ge 1$ (weight $2k = 12$), the positive divisors of $2$ are $M \in \{1, 2\}$,
  $\dim_{\mathbb{C}} S_{12}(\Gamma_0(1)) = 1$, and
  $S_{12}^{\mathrm{new}}(\Gamma_0(2)) \subseteq S_{12}(\Gamma_0(2))$ satisfies
  $\dim_{\mathbb{C}} S_{12}^{\mathrm{new}}(\Gamma_0(2)) \le \dim_{\mathbb{C}} S_{12}(\Gamma_0(2))$.
  Evaluating the literal prose sum with $\beta(2) = 2$ and $\beta(1) = 1$ yields
  $$\sum_{M \mid 2} \beta(2 / M) \dim_{\mathbb{C}} S_{12}(\Gamma_0(M))
    = \beta(2) \dim_{\mathbb{C}} S_{12}(\Gamma_0(1)) + \beta(1) \dim_{\mathbb{C}} S_{12}(\Gamma_0(2))
    = 2 + \dim_{\mathbb{C}} S_{12}(\Gamma_0(2))
    > \dim_{\mathbb{C}} S_{12}^{\mathrm{new}}(\Gamma_0(2)).$$
  Displayed Formula 2.2 (lines 246–278) is unaffected because its multiplicative
  invariants $\psi', \nu'_\infty, \nu'_2, \nu'_3, \mu$ were derived from $(\mu * \mu)$ (for example,
  $\psi'(p) = \psi(p) - 2\psi(1) = (p + 1) - 2 = p - 1$).

- **Lean 4 counterexample (under standard Lean axioms)**:
  - `Papers.arxiv_2507_12340.rossLiteralBeta` (`Papers/arxiv_2507_12340/DimensionFormulas.lean`),
    defining the literal multiplicative function $\beta$ of line 241.
  - `Papers.arxiv_2507_12340.finrank_cuspFormsNewGamma0_ne_sum_rossLiteralBeta`
    (`Papers/arxiv_2507_12340/DimensionFormulas.lean`), disproving the literal convolution at
    $(N, k) = (2, 6)$ under standard Lean axioms.

- **Amended Lean theorems (under standard Lean axioms)**:
  - `Papers.arxiv_2507_12340.finrank_cuspFormsNewGamma0_eq_sum_moebius_sq_of_pos`
    (`Papers/arxiv_2507_12340/DimensionFormulas.lean`), proving
    $\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(N)) = \sum_{M \mid N} (\mu * \mu)(N / M) \dim_{\mathbb{C}} S_{2k}(\Gamma_0(M))$
    for all $N \ge 1$ and $k \in \mathbb{N}$.
  - `ModularForm.finrank_cuspFormsNewGamma0_eq_sum_moebius_sq`
    (`PaperLib/NumberTheory/ModularForms/DimensionTrace/AtkinLehnerLi.lean`), proving the
    general integer-weight convolution for all $N \neq 0$ and $k \in \mathbb{Z}$.
  - `PaperLib.ModularForm.martinNewCuspDimRat_eq_sum_moebius_sq`
    (`PaperLib/NumberTheory/ModularForms/DimensionTrace/ShimuraTraceFormulas.lean`), proving the
    algebraic convolution identity matching Formula 2.2 to
    $(\mu * \mu) * \text{Formula 2.1}$.

---

### Minor Typographical Notes (Non-Mathematical)

The following LaTeX typographical slips in `main.tex`
(`arXiv:2507.12340v1`) are purely notational and require no hypothesis adjustments:

- **Formula 2.2 (lines 249, 267, 273)**: line 249 writes $c_3 \nu'_3(N)$ for
  $c_3(k) \nu'_3(N)$, line 267 writes $\nu_2(4) = -1$ inside the defining list for $\nu'_2$
  (meaning $\nu'_2(4) = -1$), and line 273 writes $\nu_3(9) = -1$ inside the defining list for
  $\nu'_3$ (meaning $\nu'_3(9) = -1$).
- **Proof of Theorem 1.1 (line 370)**: the final sentence of the newspace
  paragraph writes *"For every other value of $k \ge 1$, $\{\dim S_{2k}(N)\}_{N \ge 1}$ omits $0$"*
  where context refers to $\{\dim S_{2k}^{\mathrm{new}}(N)\}_{N \ge 1}$.

## Source & Attribution

- **Title**: *Dimension sequences of modular forms*
- **Author(s)**: Erick Ross
- **Copyright**: Copyright © 2025 Erick Ross (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.12340 (`arXiv:2507.12340v1`); DOI: https://doi.org/10.1007/s40993-025-00659-1; *Research in Number Theory* 11, Article 74 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

Every declaration in `Papers/arxiv_2507_12340/` lives strictly inside
`namespace Papers.arxiv_2507_12340` and compiles with zero `sorry`s on the canonical
`CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) (2 * (k : ℤ))`
carrier together with its reusable newspace, Atkin–Lehner sign-pattern eigenspace, and
asymptotic-density infrastructure in `PaperLib/`.

- **Conditional conjecture**: Section 6 (`main.tex` lines 592–594) states Greg Martin's open
  conjecture that $\{\dim_{\mathbb{C}} S_2^{\mathrm{new}}(\Gamma_0(N))\}_{N \ge 1}$ has asymptotic
  density $0$. This is formalized as `ModularForm.MartinNewspaceDimensionDensityConjecture` in
  `PaperLib/NumberTheory/ModularForms/DimensionTrace/NewspaceDensityConjecture.lean` and
  passed explicitly as a hypothesis binder to
  `Papers.arxiv_2507_12340.infinite_omitted_finrank_cuspFormsNewGamma0_weight_two_of_conjecture`.
- **Note**: Section 2 prose (`main.tex` lines 241–244) writes $\beta(p) = +2$,
  $\beta(p^2) = -1$ instead of $(\mu * \mu)(p) = -2$, $(\mu * \mu)(p^2) = +1$ before displaying
  Formula 2.2. Both the Lean counterexample at $(N, k) = (2, 6)$ and the
  repaired $(\mu * \mu)$ Dirichlet-convolution theorem are formalized under standard Lean axioms;
  see `## Formalization Notes`.
- **Build & verification command**:
  `lake build`

---

## Module Architecture

### Paper Modules (`Papers/arxiv-2507.12340/` and `Papers/arxiv-2507.12340.lean`)

| File | Contents |
|:--- |:--- |
| [`../arxiv-2507.12340.lean`](Papers/arxiv_2507_12340/) | Umbrella module re-exporting all 12 submodules |
| [`PeriodicDensity.lean`](Papers/arxiv_2507_12340/PeriodicDensity.lean) | `HasMultisetDensity`, bounded/periodic linear density, Lemma 4.1, and unique-attainment closed forms |
| [`DimensionFormulas.lean`](Papers/arxiv_2507_12340/DimensionFormulas.lean) | `FiniteDimensional ℂ` guards, Formula 2.1, Formula 2.2, prose $\beta$ formalization note disproof & repair, Formula 2.3, Lemma 2.4 |
| [`PeriodicReductions.lean`](Papers/arxiv_2507_12340/PeriodicReductions.lean) | Linear-plus-$12$-periodic decompositions, $2^{\omega(N)}$ slope divisibilities, computable finite-window covering equivalences, Lemma 5.1 |
| [`MultiplicativeBounds.lean`](Papers/arxiv_2507_12340/MultiplicativeBounds.lean) | Prime product $\pi(N)$, Lemma 3.1, component bounds, $B_k(N)$ and $B'_k(N)$ with strict monotonicity on $N \ge 240000$ and $N \ge 4000$ |
| [`LevelIndexedFull.lean`](Papers/arxiv_2507_12340/LevelIndexedFull.lean) | Level-indexed full-space omission theorem (Theorem 1.1, full half) and exact `IsLeast` values `omittedCuspDim` ($150, 23, 2, 4, 4, 0, 1, \dots$) |
| [`NewspaceInvariantsCert.lean`](Papers/arxiv_2507_12340/NewspaceInvariantsCert.lean) | Integer-scaled $12 \cdot \dim S_{2k}^{\mathrm{new}}(\Gamma_0(N))$ evaluator, prime-power invariants, `ordCompl` descent, and small-prime tree checker |
| [`NewspaceOmissionCert.lean`](Papers/arxiv_2507_12340/NewspaceOmissionCert.lean) | Large-prime branching certificate and omission proofs for $1 \le k \le 7$ at $67846, 101, 31, 16, 19, 7, 4$ |
| [`WeightTwoLeastCert.lean`](Papers/arxiv_2507_12340/WeightTwoLeastCert.lean) | Primorial-887 primality certificate (`< 907^2`), 33-multiplier affine congruence table, exception $27722$, and constructive weight-$2$ coverage for $0 \le m < 67846$ |
| [`LevelIndexedNew.lean`](Papers/arxiv_2507_12340/LevelIndexedNew.lean) | Level-indexed newspace omission theorem (Theorem 1.1, new half), general $k \ge 1$ `IsLeast` theorem `isLeast_omitted_finrank_cuspFormsNewGamma0`, $a_k = \alpha k + o(k)$ density, and Section 6 conjecture bridges |
| [`WeightIndexed.lean`](Papers/arxiv_2507_12340/WeightIndexed.lean) | Weight-indexed full-space & newspace classifications (Theorem 1.2) and unit-density counterexamples ($N = 5$ full, $N = 7$ new) |
| [`SignPatternClassification.lean`](Papers/arxiv_2507_12340/SignPatternClassification.lean) | Sorted prime-sign sequences, 30-entry Table 5.3, and squarefree sign-pattern classification (Theorem 1.3) |
| [`SignPatternBijections.lean`](Papers/arxiv_2507_12340/SignPatternBijections.lean) | Ten closed-form sequences at $N \in \{11, 14, 15\}$, unique-attainment equivalence (Corollary 1.4), and Section 6 $N = 13$ newspace unit-density counterexample |

### Reusable Upstream Modules (`PaperLib/`)

| Module | Key Declarations Used |
|:--- |:--- |
| [`AtkinLehnerLi.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ModularForms/DimensionTrace/AtkinLehnerLi.lean) | `cuspFormsOldGamma0`, `cuspFormsNewGamma0`, `AtkinLehnerSignPattern`, `cuspFormsSignPattern`, `cuspFormsNewSignPattern`, `normalizedAtkinLehnerNewEnd`, `finrank_cuspFormsNewGamma0_eq_sum_moebius_sq` |
| [`ShimuraTraceFormulas.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ModularForms/DimensionTrace/ShimuraTraceFormulas.lean) | `gamma0Psi`, `gamma0PsiNew`, `shimuraCuspDimRat`, `martinNewCuspDimRat`, `fastAtkinLehnerCuspTraceRat`, `finrank_cuspForm_gamma0`, `trace_normalizedAtkinLehnerOperatorCusp_of_squarefree` |
| [`NewspaceDensityConjecture.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ModularForms/DimensionTrace/NewspaceDensityConjecture.lean) | `newspaceWeightTwoDimensionSet`, `MartinNewspaceDimensionDensityConjecture` |

---

## Theorem Correspondence with `main.tex` (`arXiv:2507.12340v1`)

| Paper Reference (`main.tex`) | Formalized Lean Declaration(s) (`Papers.arxiv_2507_12340.*`) |
|:--- |:--- |
| Section 1 multiset density & $a_k = \alpha k + o(k)$ (lines 177–186, 432–436) | `HasMultisetDensity`, `hasMultisetDensity_of_tendsto_div`, `hasMultisetDensity_of_isLittleO` |
| Formula 2.1 (lines 209–238) | `finrank_cuspForm_gamma0_eq_formula`, `finrank_cuspForm_gamma0_eq_cuspDimNat` |
| Prose newspace convolution (lines 241–244; see `## Formalization Notes`) | Disproved by `finrank_cuspFormsNewGamma0_ne_sum_rossLiteralBeta`; repaired by `finrank_cuspFormsNewGamma0_eq_sum_moebius_sq_of_pos` |
| Formula 2.2 (lines 246–278) | `finrank_cuspFormsNewGamma0_eq_formula`, `finrank_cuspFormsNewGamma0_eq_newCuspDimNat` |
| Formula 2.3 (lines 282–288) | `finrank_cuspFormsSignPattern_eq_fastSignPatternDimNat`, `finrank_cuspFormsNewSignPattern_eq_fastNewSignPatternDimNat` |
| Lemma 2.4 (lines 292–294) | `trace_normalizedAtkinLehnerOperatorCusp_add_twelve_of_squarefree`, `trace_normalizedAtkinLehnerNewEnd_add_twelve` |
| Lemma 3.1 (lines 303–328) | `rossPiProd`, `mult_bound` (`two_pow_primeFactors_card_le`, `rossPiProd_le`) |
| Theorem 1.1 & least omitted values (lines 119, 122–125, 335–371) | `exists_omitted_finrank_cuspForm_gamma0`, `isLeast_omitted_finrank_cuspForm_gamma0`, `exists_omitted_finrank_cuspFormsNewGamma0`, `isLeast_omitted_finrank_cuspFormsNewGamma0`, `finrank_cuspFormsNewGamma0_ne_sixtySevenThousandEightHundredFortySix` |
| Lemma 4.1 (lines 381–400) | `forall_exists_eq_iff_Icc_of_linear_add_periodic_rat`, `forall_lt_two_mul_exists_Icc_eq_iff_all_any` |
| Theorem 1.2 (lines 132–137, 405–423) | `forall_exists_finrank_cuspForm_gamma0_iff`, `forall_exists_finrank_cuspFormsNewGamma0_iff`, `forall_exists_finrank_cuspForm_and_new_iff` |
| Lemma 5.1 (lines 438–462) | `hasMultisetDensity_finrank_cuspFormsSignPattern`, `hasMultisetDensity_finrank_cuspFormsNewSignPattern`, `hasMultisetDensity_finrank_cuspForm_gamma0`, `hasMultisetDensity_finrank_cuspFormsNewGamma0` |
| Table 5.3 (lines 489–514) | `sporadicNewSignPatterns`, `card_sporadicNewSignPatterns` (30 pairs) |
| Theorem 1.3 (lines 161–169, 467–485) | `forall_exists_finrank_cuspFormsSignPattern_iff`, `forall_exists_finrank_cuspFormsNewSignPattern_iff`, `forall_exists_finrank_cuspFormsSignPattern_and_new_iff` |
| Corollary 1.4 & 10 identities (lines 188–204, 523–562) | `forall_existsUnique_finrank_cuspFormsSignPattern_iff_hasMultisetDensity_one` and `finrank_cuspFormsSignPattern_{eleven,fourteen,fifteen}_*` |
| Section 6 unit-density counterexamples (lines 194–195, 567–568) | `hasMultisetDensity_finrank_cuspForm_gamma0_five` / `not_forall_exists_finrank_cuspForm_gamma0_five`, `hasMultisetDensity_finrank_cuspFormsNewGamma0_seven` / `not_forall_exists_finrank_cuspFormsNewGamma0_seven`, `cuspFormsNewSignPattern_thirteen_density_one_not_forall_exists` |
| Section 6 Conjecture (lines 591–595) | `sixtySevenThousandEightHundredFortySix_notMem_newspaceWeightTwoDimensionSet`, `newspaceWeightTwoDimensionSet_ne_univ`, `infinite_omitted_finrank_cuspFormsNewGamma0_weight_two_of_conjecture` |
