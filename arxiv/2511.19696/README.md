# Formalization of *On the de Rham cohomology of cyclic covers* (`arXiv:2511.19696`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the de Rham cohomology of cyclic covers*
- **Author(s)**: Aristides Kontogeorgis, Orestis Lygdas
- **Copyright**: Copyright © 2025 Aristides Kontogeorgis, Orestis Lygdas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.19696v1 (`arXiv:2511.19696v1`); arXiv math.AG (dated 2025-11-24 in `SOURCE_LICENSE.txt`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, divisor computations, Serre duality pairings, Hodge–de Rham exact sequence proofs, and cohomology basis constructions of `DeRhamCohomologyCyclicCovers-Part1.tex` (§1–§3, compiled through `\end{document}` at line 951; the source contains no mathematical diagrams, only funding-acknowledgement logos at lines 296–298). All declarations live in `namespace Papers.arxiv_2511_19696` and are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture axioms.

Three literal statement discrepancies in the source preprint (§2.3 `Kummer_basis` truncation degree and `+ω_∞` sign; §3.1 `(y)_0 = (f(x))_0`; §3.2–3.3 Artin–Schreier `μ`-index bounds and `+ω_∞` sign) are disproved as public theorems under standard Lean axioms and repaired sharply so that all basis theorems hold unconditionally on the genuine geometric carriers. See [Formalization Notes](#formalization-notes) for full details.

## Module Architecture

| Module | Contents & Key Declarations |
| :--- | :--- |
| [`Papers/arxiv-2511.19696.lean`](Papers/arxiv_2511_19696/) | Public entry point re-exporting all ten leaf modules below. |
| [`Residues.lean`](Papers/arxiv_2511_19696/Residues.lean) | Serre residue rules (`kaehlerResidue_eq_zero_of_mem_range_map`, `kaehlerResidue_D`, `kaehlerResidue_inv_mul_D`, `kaehlerResidue_infty_zpow_mul_D_X`), Kähler trace-residue formula (`finsum_kaehlerResidueOfPerfectField_eq_kaehlerTrace`), Kummer/Artin–Schreier field-trace formulas (`trace_zpow_eq_zero_of_kummer`, `trace_pow_eq_of_artinSchreier`), and polynomial degree truncations (`polyTruncLE`, `polyTruncGT`, `polyTruncLT`, `polyTruncGE`). |
| [`TwoChartSections.lean`](Papers/arxiv_2511_19696/TwoChartSections.lean) | Two-chart affine open cover `U₀ = chartZero`, `U_∞ = chartInfty`, `U₀ ⊓ U_∞ = chartOverlap` on `TauCeti.AlgebraicGeometry.twoChartModel`, chart `H¹` acyclicity, and exact identifications `functionOfSection` / `kaehlerOfDiffSection` between scheme sections and regular rational functions / Kähler differentials. |
| [`DeRhamCohomology.lean`](Papers/arxiv_2511_19696/DeRhamCohomology.lean) | Čech cohomology `CechH1O` (`cechH1OEquivCohomologyOne`, `finrank_cechH1O`), Čech first de Rham cohomology `DeRhamCocycle` / `DeRhamH1`, Hodge–de Rham maps `hodgeDeRhamI` and `hodgeDeRhamP`, injectivity (`hodgeDeRhamI_injective`), and exactness `range i = ker p` (`range_hodgeDeRhamI_eq_ker_hodgeDeRhamP`). |
| [`SerreDuality.lean`](Papers/arxiv_2511_19696/SerreDuality.lean) | Surjectivity of `hodgeDeRhamP` (`hodgeDeRhamP_surjective`), dimension `dim_k H¹_dR(X/k) = 2g` (`finrank_deRhamH1`), Serre residue pairing (`serreResiduePairing`), and dual-basis extraction (`bases_of_serreResiduePairing`). |
| [`KummerDivisors.lean`](Papers/arxiv_2511_19696/KummerDivisors.lean) | Normalized Kummer covers `KummerCover` (`y^n = ∏ (x - ρ_i)^{l_i}`), ramification/splitting arithmetic, principal divisors `(x)`, `(y)`, `(y^μ / g_μ(x))`, and chart regularity lemmas. |
| [`KummerDifferentials.lean`](Papers/arxiv_2511_19696/KummerDifferentials.lean) | Divisor of `dx` (`weilDifferentialDivisor_D_x_eq`), holomorphic differentials `KummerCover.omegaDiff`, Boseck's genus formula (`KummerCover.genus_eq_sum_tCoeff_sub_one`), and non-vacuity witness `cubicKummerCover` (`exists_kummerCover`). |
| [`KummerCohomology.lean`](Papers/arxiv_2511_19696/KummerCohomology.lean) | Index set `KummerIndex` of size `genus k F` (`card_kummerIndex`), Kummer Serre duality (`serreResiduePairing_kummerOmegaDiff_kummerH1O`), differential identity `D_zpow_neg_mul_extraEl_eq_psiPoly`, sharp repaired de Rham basis (`kummer_bases`), and Erratum #1 refutation (`kummer_basis_literal_false`). |
| [`ArtinSchreierDivisors.lean`](Papers/arxiv_2511_19696/ArtinSchreierDivisors.lean) | Normalized Artin–Schreier covers `ArtinSchreierCover` (`y^p - y = f(x) / ∏ (x - ρ_i)^{l_i}`), wild/unramified splitting (`gZero`, `card_fiberFinset_zero`), principal divisors (`principal_x_eq`, `principal_y_eq`, `principal_denomPoly_eq`, `principal_yPowSubOne_eq`), Erratum #2 repair (`zeros_f_eq_zeros_y_add_zeros_yPowSubOne`), refutation (`zeros_y_ne_zeros_f`), and non-vacuity (`exists_artinSchreierCover`). |
| [`ArtinSchreierDifferentials.lean`](Papers/arxiv_2511_19696/ArtinSchreierDifferentials.lean) | Divisors of `dx` and `y^μ dx` (`weilDifferentialDivisor_dx_eq`, `weilDifferentialDivisor_y_pow_dx_eq`), parameter arithmetic `mCoeff`, `upsilonCoeff`, `gPoly`, `tCoeff` extended to `0 ≤ μ ≤ p - 1`, differential/function regularity, and Boseck-type genus formulas (`genus_eq_sum_tCoeff_sub_one`, `genus_eq_sum_filter_range`, `genus_eq_sum_filter_Icc`). |
| [`ArtinSchreierCohomology.lean`](Papers/arxiv_2511_19696/ArtinSchreierCohomology.lean) | Corrected index sets `ArtinSchreierOmegaIndex` (`0 ≤ μ ≤ p - 2`) and `ArtinSchreierH1OIndex` (`2 ≤ μ ≤ p`), Artin–Schreier Serre duality (`serreResiduePairing_artinSchreierOmegaDiff_artinSchreierH1O`), `kaehlerD_y`, `kaehlerD_tildeH`, vanishing `coeff_varphiPoly_p`, sharp repaired de Rham basis (`artinSchreier_bases`), and Erratum #3 refutations (`artinSchreier_literal_index_empty`, `artinSchreier_literal_cocycle_false`). |

## Formalization Notes

This file records the three literal statement discrepancies identified while formalizing Aristides Kontogeorgis and Orestis Lygdas, *On the de Rham cohomology of cyclic covers* (`DeRhamCohomologyCyclicCovers-Part1.tex`, `arXiv:2511.19696`), together with public disproofs and sharp repaired theorems proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Kummer de Rham cocycle truncation degree and `ω_∞` sign (§2.3 `Kummer_basis`)

- **Source location**: `DeRhamCohomologyCyclicCovers-Part1.tex:538` and `:618` (Theorem `Kummer_basis`, §2.3, `arXiv:2511.19696`).
- **Literal source statement**: Defines the `U₀` and `U_∞` differential components of $a_{\mu,\nu}$ (for $1 \le \mu \le n - 1$, $t^{(\mu)} \ge 2$, $1 \le \nu \le t^{(\mu)} - 1$) as
  $$\omega_0^{\mathrm{lit}} = \frac{\psi_{\mu,\nu}^{\le \nu+1}(x)}{n x^{\nu+1}} \omega_{n-\mu,1}, \qquad \omega_\infty^{\mathrm{lit}} = +\frac{\psi_{\mu,\nu}^{> \nu+1}(x)}{n x^{\nu+1}} \omega_{n-\mu,1},$$
  asserting $\omega_0^{\mathrm{lit}} \in \Omega_X(U_0)$ and $d(y^\mu / (x^\nu g_\mu(x))) = \omega_0^{\mathrm{lit}} - \omega_\infty^{\mathrm{lit}}$.
- **Discrepancy**:
  1. Since $\omega_{n-\mu,1} = (g_{n-\mu}(x) / y^{n-\mu})\,dx$ has valuation $t^{(n-\mu)} - 2$ at every place above $\infty$, any degree-$(\nu + 1)$ term in $\psi_{\mu,\nu}^{\le \nu+1}(x)$ contributes valuation $(\nu + 1) - (\nu + 1) + (t^{(n-\mu)} - 2) = t^{(n-\mu)} - 2$ at $\infty$. When $t^{(n-\mu)} = 1$, this leaves a pole of order $1$ at every place above $\infty \in U_0$, so $\omega_0^{\mathrm{lit}} \notin \Omega_X(U_0)$.
  2. By definition $\psi_{\mu,\nu} = \psi_{\mu,\nu}^{\le \nu+1} + \psi_{\mu,\nu}^{>\nu+1}$, so $d(x^{-\nu} y^\mu / g_\mu(x)) = \omega_0^{\mathrm{lit}} + \omega_\infty^{\mathrm{lit}}$, which differs from $\omega_0^{\mathrm{lit}} - \omega_\infty^{\mathrm{lit}}$ whenever $2\,\omega_\infty^{\mathrm{lit}} \ne 0$.
- **Formal refutation**: `Papers.arxiv_2511_19696.cubicKummerCover_two_one_mem` and `Papers.arxiv_2511_19696.kummer_basis_literal_false` in [`KummerCohomology.lean`](Papers/arxiv_2511_19696/KummerCohomology.lean) construct the Kummer cover $y^3 = (x - 1)(x - 2)(x - 3)$ over $\overline{\mathbb{F}_5}$ (satisfying all §2 hypotheses, with genus $1$ and $t^{(2)} = 2$, $t^{(1)} = 1$) and prove at $(\mu,\nu) = (2,1)$ both $\omega_0^{\mathrm{lit}} \notin \Omega_X(U_0)$ and $\omega_0^{\mathrm{lit}} - \omega_\infty^{\mathrm{lit}} \ne d(x^{-1} y^2 / g_2(x))$.
- **Sharp repair**: Partition $\psi_{\mu,\nu}$ at degree $\nu$ (`polyTruncLE ... ν` and `-polyTruncGT ... ν`, so that $\omega_\infty = -(\psi_{\mu,\nu}^{> \nu}(x) / (n x^{\nu+1}))\,\omega_{n-\mu,1}$). Verified in `Papers.arxiv_2511_19696.kummerOmegaZero_mem_range_chartZero`, `kummerOmegaInfty_mem_range_chartInfty`, `kummerOmegaZero_sub_kummerOmegaInfty`, and `kummer_bases` ([`KummerCohomology.lean`](Papers/arxiv_2511_19696/KummerCohomology.lean)).

---

### 2. Artin–Schreier zero-divisor identity `(y)₀ = (f(x))₀` (§3.1)

- **Source location**: `DeRhamCohomologyCyclicCovers-Part1.tex:644`, `:646`, and `:681` (§3.1, `arXiv:2511.19696`).
- **Literal source statement**: Writes $(y) = (y)_0 - \sum_{i=1}^r l_i P_i = (f(x))_0 - \sum_{i=1}^r l_i P_i$ with $(y)_0 = (f(x))_0$, and writes $(\mu - 1)(f(x))_0$ in $(g_{p-\mu}(x) y^{\mu-1})$ at line 681.
- **Discrepancy**: The defining equation $y(y^{p-1} - 1) = f(x) / \prod_{i=1}^r (x - \rho_i)^{l_i}$ implies $(f(x))_0 = (y)_0 + (y^{p-1} - 1)_0$ away from the branch locus $\{P_i\}$ and $\infty$. Because $y^{p-1} - 1$ has poles of total degree $(p - 1)\sum_{i=1}^r l_i > 0$ at the branch places (since $p \ge 3$ and $r > 0$), its zero divisor $(y^{p-1} - 1)_0$ is strictly positive, so $(y)_0 \ne (f(x))_0$. (Lines 658 and 676 of the source already use $(y)_0$.)
- **Formal refutation & non-vacuity**: `Papers.arxiv_2511_19696.ArtinSchreierCover.zeros_y_ne_zeros_f` (disproved for every `ArtinSchreierCover`) and `Papers.arxiv_2511_19696.exists_artinSchreierCover` in [`ArtinSchreierDivisors.lean`](Papers/arxiv_2511_19696/ArtinSchreierDivisors.lean).
- **Sharp repair**: `Papers.arxiv_2511_19696.ArtinSchreierCover.zeros_f_eq_zeros_y_add_zeros_yPowSubOne` ([`ArtinSchreierDivisors.lean`](Papers/arxiv_2511_19696/ArtinSchreierDivisors.lean)) and `Papers.arxiv_2511_19696.ArtinSchreierCover.principal_gPoly_mul_y_pow_eq` ([`ArtinSchreierDifferentials.lean`](Papers/arxiv_2511_19696/ArtinSchreierDifferentials.lean)), using $(\mu - 1)(y)_0$.

---

### 3. Artin–Schreier basis range `1 ≤ μ ≤ p - 1` and `+ω_∞` sign (§3.1–3.3)

- **Source location**: `DeRhamCohomologyCyclicCovers-Part1.tex:660`, `:666`, `:694`, `:707`, `:711`, `:715`, `:796`, `:800`, `:804`–`806`, `:811`, and `:835`–`836` (§3.1–3.3, `arXiv:2511.19696`).
- **Literal source statements**:
  1. Defines $m_i^{(\mu)}, \upsilon_i^{(\mu)}, g_\mu(x)$ only for $1 \le \mu \le p - 1$ (L660, L666) and indexes all three basis families $\omega_{\mu,\nu}$ (L707, L811), $h_{\mu,\nu}$ (L694, L711), and $a_{\mu,\nu}$ (L796, L800, L806) by $1 \le \mu \le p - 1$. In fact, $t^{(p-1)} = 0$ leaves only $0 \le \mu \le p - 2$ for $\omega_{\mu,\nu}$ (note L822–824 itself uses $\omega_{\mu-1,1} = \omega_{0,1}$ when $\mu = 1$) and $2 \le \mu \le p$ for $h_{\mu,\nu}$ and $a_{\mu,\nu}$ (via duality $\mu \mapsto p - \mu$). Using $1 \le \mu \le p - 1$ drops the $\mu = 0$ holomorphic differentials and the $\mu = p$ Čech classes.
  2. Defines the $U_\infty$ component of $a_{\mu,\nu}$ with a `+` sign (L804–805), whereas $d\tilde{h}_{\mu,\nu} = \omega_0^{\mathrm{lit}} + \omega_\infty^{\mathrm{lit}}$ (L834) requires $-\,\omega_\infty^{\mathrm{lit}}$ for the Čech cocycle identity $d f_{0\infty} = \omega_0|_{U_0 \cap U_\infty} - \omega_\infty|_{U_0 \cap U_\infty}$.
- **Formal refutations**:
  1. `Papers.arxiv_2511_19696.artinSchreier_literal_index_empty` in [`ArtinSchreierCohomology.lean`](Papers/arxiv_2511_19696/ArtinSchreierCohomology.lean) exhibits $y^3 - y = (x^2 + 1)/(x - 1)^2$ over $\overline{\mathbb{F}_3}$ ($g = 1$, $\dim H^0(\Omega_X) = 1$, $\dim H^1(\mathcal{O}_X) = 1$, $\dim H^1_{\mathrm{dR}}(X/k) = 2$), where both literal $1 \le \mu \le p - 1$ index sets are empty and cannot span $H^0(\Omega_X)$ or $H^1(\mathcal{O}_X)$.
  2. `Papers.arxiv_2511_19696.artinSchreier_literal_cocycle_false` in [`ArtinSchreierCohomology.lean`](Papers/arxiv_2511_19696/ArtinSchreierCohomology.lean) exhibits $y^5 - y = (x^2 + 1)/(x - 1)^2$ over $\overline{\mathbb{F}_5}$ at $\mu = 4, \nu = 1$ (where $1 \le 4 \le p - 1$ and $t^{(p-4)} = 2 \ge 2$), proving $d(\tilde{h}_{4,1}) \ne \omega_0^{\mathrm{lit}} - \omega_\infty^{\mathrm{lit}}$.
- **Sharp repair**: Extend $m_i^{(\mu)}, \upsilon_i^{(\mu)}, g_\mu, t^{(\mu)}$ to $0 \le \mu \le p - 1$, index $\omega_{\mu,\nu}$ by `0 ≤ μ < p - 1` (`ArtinSchreierOmegaIndex`) and $h_{\mu,\nu}, a_{\mu,\nu}$ by `2 ≤ μ ≤ p` (`ArtinSchreierH1OIndex`), and take $-\,\omega_\infty^{\mathrm{lit}}$ as the $U_\infty$ component of $a_{\mu,\nu}$. At $\mu = p$ (where $t^{(p-1)} = 0$), the $x^\nu$-coefficient of $\varphi_{p,\nu}$ vanishes identically (`ArtinSchreierCover.coeff_varphiPoly_p`), so $\varphi_{p,\nu}^{< \nu + 1} = \varphi_{p,\nu}^{< \nu}$ preserves regularity of $a_{p,\nu}$ on $U_0$. Verified in [`ArtinSchreierDifferentials.lean`](Papers/arxiv_2511_19696/ArtinSchreierDifferentials.lean) (`genus_eq_sum_filter_range`, `genus_eq_sum_filter_Icc`) and [`ArtinSchreierCohomology.lean`](Papers/arxiv_2511_19696/ArtinSchreierCohomology.lean) (`artinSchreier_bases`).

*(Minor expositional note: `DeRhamCohomologyCyclicCovers-Part1.tex:839` omits a minus sign in $v_{P_{\infty,m}}(\prod (x-\rho_i)^{l_i+1})$ in the symbolic line, though line 840 immediately substitutes the correct value $+\sum_{i=1}^r (l_i + 1)$.)*
