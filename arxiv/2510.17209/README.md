# On Bilateral Multiple Sums and Rogers–Ramanujan Type Identities (`arXiv:2510.17209v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dandan Chen and Tianjian Xu, *"On Bilateral Multiple Sums and
Rogers–Ramanujan Type Identities"*, *SIGMA* **22** (2026), 038, 12 pages
([`arXiv:2510.17209v5`](https://arxiv.org/abs/2510.17209v5);
DOI: [`10.3842/SIGMA.2026.038`](https://doi.org/10.3842/SIGMA.2026.038)).

## Formalization Notes

- **Paper**: Dandan Chen and Tianjian Xu, *"On Bilateral Multiple Sums and Rogers–Ramanujan Type
  Identities"*, *SIGMA* **22** (2026), 038, 12 pages (`arXiv:2510.17209v5`;
  DOI: `10.3842/SIGMA.2026.038`).

### 1. Theorem 2.2(ii) (`sigma26-038.tex`, lines 249–257)

- **Location**: Section 2.2, Theorem 2.2(ii) (`sigma26-038.tex:253-255`
  in `arXiv:2510.17209v5`).
- **Note**: Theorem 2.2(ii) describes a complete set of inequivalent cusps
  $\mathcal{S} = \{y_{c, j} / x_{c, j}\}$ of $\Gamma_1(N)$ indexed by positive divisors
  $0 < c \mid N$ and unit classes $0 < s_{c, i}, a_{c, j} \le N$ with
  $\gcd(s_{c, i}, N) = \gcd(a_{c, j}, N) = 1$, where $x_{c, i} \equiv c s_{c, i} \pmod N$,
  $y_{c, j} \equiv a_{c, j} \pmod N$, $\gcd(x_{c, i}, y_{c, j}) = 1$, and
  $s_{c, i} = s_{c, i'} \iff s_{c, i} \equiv \pm s_{c, i'} \pmod{N / c}$ (note also the minor
  printed subscript slips $x_{c, j}$ for $x_{c, i}$ and $s_{c, 1}, s_{c', i'}$ for
  $s_{c, i}, s_{c, i'}$). On lines 253–255, the printed equivalence condition on $a_{c, j}$ repeats
  the $\pm$ sign in both branches:
  $$a_{c, j} = a_{c, j'} \iff \begin{cases} a_{c, j} \equiv \pm a_{c, j'} \pmod c, & \text{if } c = N / 2 \text{ or } N,\\ a_{c, j} \equiv \pm a_{c, j'} \pmod c, & \text{otherwise.} \end{cases}$$
  In the `otherwise` branch ($c \ne N / 2$ and $c \ne N$), the extra $\pm$ sign erroneously
  identifies $a_{c, j}$ and $-a_{c, j} \pmod c$. Because $N / c > 2$ whenever
  $c \notin \{N / 2, N\}$, one has $-s \not\equiv s \pmod{N / c}$ for every unit
  $s \in (\mathbb{Z} / (N / c)\mathbb{Z})^\times$, so choosing a representative of $s \pmod{N / c}$
  up to sign already fixes the $\pm$ sign in Theorem 2.2(i) and leaves $a_{c, j}$ classified
  modulo $c$ without sign identification. For example, at $N = 12$ and $c = 3 \notin \{6, 12\}$,
  the cusps $1 / 3$ and $5 / 3$ satisfy $\gcd(1, 12) = \gcd(5, 12) = 1$ and $5 \equiv -1 \pmod 3$,
  yet lie in distinct $\Gamma_1(12)$-cusp orbits; applying the literal $\pm$ in the `otherwise`
  branch collapses inequivalent cusps at $c = 3$ and $c = 4$, giving only $8$ classes instead of
  the $10$ cusps of $\Gamma_1(12)$.
- **Standard literature formulation and Lean formalization**: In the cited reference B. Cho, J. K.
  Koo, and Y. K. Park, *"Arithmetic of the Ramanujan–Göllnitz–Gordon continued fraction"*,
  *J. Number Theory* **129** (2009), 922–947, Corollary 4, the `otherwise` branch is
  $a_{c, j} \equiv a_{c, j'} \pmod c$ (with no $\pm$). In
  `Papers/arxiv_2510_17209/ModularCusps.lean` (all proved under standard Lean axioms):
  - `Papers.arxiv_2510_17209.choKooPark_literal_counterexample_twelve` proves that at $N = 12$
    and $c = 3$, there exist $\gamma_1, \gamma_2 \in \mathrm{SL}_2(\mathbb{Z})$ with first columns
    $(1, 3)^T$ and $(5, 3)^T$ (representing cusps $1 / 3$ and $5 / 3$) satisfying
    $\gcd(1, 12) = \gcd(5, 12) = 1$ and $5 \equiv -1 \pmod 3$ whose $\Gamma_1(12)$-cusp orbits are
    distinct.
  - `Papers.arxiv_2510_17209.card_cuspOrbit_Gamma1_twelve` proves that $\Gamma_1(12)$ has
    exact cusp count $10$ (`Nat.card ((Gamma1 12).map sl2zToPSL2R).CuspOrbit = 10`).
  - `Papers.arxiv_2510_17209.ChoKooParkCuspIndex` defines the repaired index type
    $\Sigma\, c \in N.\mathrm{divisors},\,
    ((\mathbb{Z} / (N / c)\mathbb{Z})^\times / \{\pm 1\}) \times
    ((\mathbb{Z} / c\mathbb{Z})^\times / \sim_{N, c})$, where `unitSignSetoid (N / c)` mods out
    by $\pm 1$ and `choKooParkASetoid N c` identifies $a' \equiv \pm a \pmod c$ if $2 c = N$ or
    $c = N$ and $a' \equiv a \pmod c$ otherwise.
  - `Papers.arxiv_2510_17209.choKooParkCuspMap_bijective` proves that `choKooParkCuspMap N` is a
    bijection onto the cusp orbits of $\Gamma_1(N)$ for every $N \ge 1$, and
    `Papers.arxiv_2510_17209.choKooParkCuspMap_exists_rep` produces explicit integer
    representatives $0 < s_0, a_0 \le N$ with $\gcd(s_0, N) = \gcd(a_0, N) = 1$ and
    $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ with $\gamma_{1, 0} \equiv c s_0 \pmod N$ and
    $\gamma_{0, 0} \equiv a_0 \pmod N$ realizing each orbit.
- **Downstream impact**: None. Theorem 2.2(ii) appears in Section 2.2 as part of the modular-curve
  preliminaries; all main identities (Theorem 1.1 and Corollary 1.2) are unaffected and proved in
  full.

## Source & Attribution

- **Title**: On Bilateral Multiple Sums and Rogers-Ramanujan Type Identities
- **Author(s)**: Dandan Chen, Tianjian Xu
- **Copyright**: Copyright (c) 2026 Dandan Chen, Tianjian Xu (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2510.17209 (`arXiv:2510.17209v5`) (SIGMA 22 (2026), 038, 12 pages; DOI: https://doi.org/10.3842/SIGMA.2026.038 (10.3842/SIGMA.2026.038))
- **Source Paper License**: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0; https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying `README.md` are an AI-generated formalization adapted from the source e-print; mathematical statements and proofs were translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations reside in `namespace Papers.arxiv_2510_17209` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), exported through the root module
`Papers/arxiv_2510_17209.lean`.

The formalization covers:

1. **Bilateral $q$-series and contour integration (Sections 1 and 2.1)**:
   - Integer-indexed $q$-Pochhammer symbols $(a; q)_k$ (`QCalculus.qPochhammerZ`) and pole-cleared
     reciprocals (`invQPochhammerZ`) for $k \in \mathbb{Z}$, Ramanujan's ${}_1\psi_1$ summation
     formula (equation (1.5)), the asymptotic limit
     $\lim_{a \to \infty} (a; q)_n a^{-n} = (-1)^n q^{\binom{n}{2}}$, Jacobi's triple product
     identity, the bilateral Euler summation formula (equation (2.1)), and its circle contour
     specializations (equations (2.2)–(2.3)).
   - Multivariable quadratic theta series $\Theta_a(x_1, \dots, x_a; q)$ (`thetaA`), the
     product-splitting identity (equation (3.1), `qPochhammerInf_div_base_pow`), and constant-term
     extraction by circle contour integration (`circleParam`, `integral_circleParam_zpow`,
     `integral_tsum_circle`).
2. **Modular functions on $\Gamma_1(N)$ and generalized Dedekind eta-products (Section 2.2)**:
   - Action of $M_2^+(\mathbb{Z})$ on the upper half-plane $\mathbb{H}$, weight-$0$ slash operator,
     and the congruence subgroup $\Gamma_1(N)$.
   - Cho–Koo–Park cusp equivalence (Theorem 2.2(i)), cusp-representative parameterization
     (Theorem 2.2(ii), including both a counterexample at $N = 12$ to the printed `otherwise`
     branch and the repaired bijection; see `## Formalization Notes`), cusp fan widths
     (Theorem 2.2(iii)), and the Frye–Garvan modular-curve valence bound on $X_1(N)$ (Theorem 2.4
     and equation (2.6)).
   - Generalized Dedekind eta functions $\eta_{\delta, g}(\tau)$ (equation (2.4), following
     Robins's two-branch product $(q^g; q^\delta)_\infty (q^{\delta - g}; q^\delta)_\infty$ for all
     $0 < g < \delta$, `ModularForm.generalizedEta`), level-$N$ generalized eta-products
     (equation (2.5)), Robins's modularity theorem on $\Gamma_1(N)$ (Theorem 2.1), Robins's
     cusp-order formula (Theorem 2.3), meromorphic descent to the compactified modular curve
     $X_1(N)$, and the level-$12$ / level-$24$ product identities (equations (3.4)–(3.5)).
3. **Bilateral double sums and multi-sum Rogers–Ramanujan type identities (Sections 1 and 3)**:
   - **Theorem 1.1**: the general bilateral double-sum identity for all $a \ge 1$ (equation (1.7))
     in both pole-cleared (`main_theorem_general`) and pole-guarded (`main_theorem_general_qPochhammerZ`)
     forms, together with the specializations at $a = 1$ (equation (1.8)), $a = 2$ (equations (3.2)
     and (1.9)), and $x = y = 1$ (equations (3.3) and (1.10)).
   - **Corollary 1.2**: all six multi-sum Rogers–Ramanujan type identities on the open unit disk
     $\lVert q \rVert < 1$ — double sum of index $(1, 1)$ (equation (1.11)), Andrews's reciprocal
     product expansion and triple sum of index $(1, 1, 1)$ (equation (1.12)), general $\ell$-fold
     sum for every $\ell \ge 4$ (equation (1.13)), and double sums of indices $(2, 2)$, $(3, 3)$,
     and $(5, 5)$ (equations (1.14)–(1.16)) together with the triple theta evaluation (equation
     (3.6)) and concrete non-vacuity witnesses.

## Module Overview & Source Correspondence

| Module | Paper Section / Result | Key Lean Declarations |
|:--- |:--- |:--- |
| `BilateralEuler.lean` | Sec. 1 eq. (1.5); Sec. 2.1 eqs. (2.1)–(2.3) | `QCalculus.qPochhammerZ`, `invQPochhammerZ`, `ramanujan_psi11_sum`, `tendsto_qPochhammer_mul_inv_pow`, `jacobi_triple_product`, `bilateral_euler_sum`, `bilateral_euler_circle_one`, `bilateral_euler_circle_two` |
| `ModularCusps.lean` | Sec. 2.2 Thm. 2.2(i)–(iii), Thm. 2.4 eq. (2.6) | `Mat2PosZ`, `slashWeightZeroMat`, `cuspOrbitOfSL2Z_Gamma1_eq_iff_cuspEquivGamma1`, `choKooPark_literal_counterexample_twelve`, `choKooParkCuspMap_bijective`, `cuspDatum_width_eq_cuspFanWidth`, `frye_garvan_zero_iff` |
| `GeneralizedEta.lean` | Sec. 2.2 eqs. (2.4)–(2.5), Thm. 2.3 | `ModularForm.generalizedEta`, `etaM`, `generalizedEtaHalf`, `generalizedEtaProduct`, `generalizedEtaCuspOrder`, `tendsto_log_norm_generalizedEta_cusp`, `RobinsModularityCond` |
| `RobinsModularity.lean` | Sec. 2.2 Thm. 2.1 | `generalizedEtaProduct_smul_eq`, `slashWeightZero_generalizedEtaProduct` |
| `ModularEtaProducts.lean` | Sec. 2.2 Thms. 2.1 & 2.3 on $X_1(N)$; Sec. 3 eqs. (3.4)–(3.5) | `generalizedEtaMeromorphic`, `order_generalizedEtaMeromorphic_ofQuotient`, `order_generalizedEtaMeromorphic_ofCusp`, `qpochhammer_dissection_level12`, `generalized_eta_identity_level24`, `robinsModularityCond_level24_first`, `robinsModularityCond_level24_second` |
| `IntegralMethod.lean` | Sec. 2.1 contour method; Sec. 3 eq. (3.1) | `thetaA`, `thetaAArgs`, `QCalculus.qPochhammerInf_eq_prod_range`, `qPochhammerInf_div_base_pow`, `circleParam`, `integral_circleParam_zpow`, `integral_tsum_circle` |
| `MainTheoremGeneral.lean` | Sec. 1 Thm. 1.1 eq. (1.7); Sec. 3 proof | `main_theorem_general`, `main_theorem_general_qPochhammerZ`, `main_theorem_general_of_norm_le_one` |
| `ThetaSpecializations.lean` | Sec. 1 Thm. 1.1 eqs. (1.8)–(1.10); Sec. 3 eqs. (3.2)–(3.3) | `main_theorem_a_eq_one`, `thetaA_two_jacobi_split`, `main_theorem_a_eq_two`, `main_theorem_thetaA_unit`, `wang_double_sum_specialization` |
| `RogersRamanujanCorollaries.lean` | Sec. 1 Cor. 1.2 eqs. (1.11)–(1.16); Sec. 3 eq. (3.6) | `cor_double_sum_one_one`, `andrews_inv_qPochhammer_mul`, `cor_triple_sum_one_one_one`, `multiSumQuadForm`, `cor_multi_sum_general`, `cor_double_sum_two_two`, `cor_double_sum_three_three`, `thetaA_three_unit_eq`, `cor_double_sum_five_five` |
