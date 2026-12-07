# Some Topological Genera and Jacobi Forms (`arXiv:2502.02432`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tewodros Amdeberhan, Michael Griffin, and Ken Ono,
*Some topological genera and Jacobi forms* (`arXiv:2502.02432`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source
`GenusJacobi_Revision.tex` (`arXiv:2502.02432`).
Counterexamples, disproofs, and sharp repaired statements are verified under standard Lean axioms
in `Papers/arxiv_2502_02432/Errata.lean` and `Papers/arxiv_2502_02432/RamanujanTwist.lean`.

### 1. Sign Discrepancy in Equation `(1.20)` for $E_{2j}(\tau)$

- **Source location**: Section 1, equation `(1.20)` (`GenusJacobi_Revision.tex:468`).
- **Note**: Equation `(1.10)` (line 340) defines
  $$G_{2j}(\tau) := -\frac{B_{2j}}{2j} + 2 \sum_{n=1}^{\infty} \sigma_{2j-1}(n) q^n,$$
  and equation `(1.20)` writes
  $$E_{2j}(\tau) := \frac{2j}{B_{2j}} \cdot G_{2j}(\tau) = 1 - \frac{4j}{B_{2j}} \sum_{n=1}^{\infty} \sigma_{2j-1}(n) q^n.$$
  Substituting `(1.10)` into $\frac{2j}{B_{2j}} G_{2j}(\tau)$ actually yields
  $$-1 + \frac{4j}{B_{2j}} \sum_{n=1}^{\infty} \sigma_{2j-1}(n) q^n = -E_{2j}^{\mathrm{std}}(\tau),$$
  so the middle expression $\frac{2j}{B_{2j}} G_{2j}(\tau)$ and the right-hand side
  $1 - \frac{4j}{B_{2j}} \sum_{n=1}^{\infty} \sigma_{2j-1}(n) q^n$ differ by an overall minus sign.
- **Formalization & counterexample**:
  - `Papers.arxiv_2502_02432.eisensteinE` defines the canonical standard normalized Eisenstein
    series $E_{2j}(\tau) = 1 - \frac{4j}{B_{2j}} \sum_{n=1}^{\infty} \sigma_{2j-1}(n) q^n = -\frac{2j}{B_{2j}} G_{2j}(\tau)$
    (matching Mathlib's `EisensteinSeries.E2` at $j = 1$ via `eisensteinE_one_eq_E2` and
    `ModularForm.E` at $j \ge 2$ via `eisensteinE_eq_E`).
  - `Papers.arxiv_2502_02432.eisensteinE_lhs` encodes the middle expression
    $\frac{2j}{B_{2j}} G_{2j}(\tau)$; `Papers.arxiv_2502_02432.errata_eisensteinE_lhs_eq_neg`
    proves `eisensteinE_lhs j τ = -eisensteinE j τ` for all $j \ge 1$ and $\tau \in \mathbb{H}$,
    and `Papers.arxiv_2502_02432.errata_eisensteinE_lhs_one_ne` separates them at $j = 1, \tau = i$.

### 2. Sign Inconsistency Between Theorem 1.5(1) and Theorem 1.5(2)

- **Source location**: Section 1, Theorem 1.5 (`GenusJacobi_Revision.tex:489-501`), Two Remarks
  (`GenusJacobi_Revision.tex:504-508`), Example (`GenusJacobi_Revision.tex:510-529`), and Section 3.3
  (`GenusJacobi_Revision.tex:820-828`).
- **Note**: Because `(1.20)` omits the minus sign in $G_{2j}(\tau) = -\frac{B_{2j}}{2j} E_{2j}(\tau)$,
  parts (1) and (2) of Theorem 1.5 are mutually inconsistent under every possible choice of
  $E_{2j}(\tau)$:
  - Theorem 1.5(1) ($U_{2k}(q) = 4^k (2k+1)! \cdot \mathrm{Tr}_k^{(E)}(\phi_U; \tau)$) and the
    examples $U_2 = E_2$, $U_4 = \frac{1}{3}(5E_2^2 - 2E_4)$,
    $U_6 = \frac{1}{9}(35E_2^3 - 42E_2 E_4 + 16E_6)$ hold verbatim for the standard normalized series
    $E_{2j}(\tau) = -\frac{2j}{B_{2j}} G_{2j}(\tau)$ (forcing $E_2(i) = U_2(e^{-2\pi}) = 3/\pi$).
  - By contrast, Section 3.3 (line 822) substitutes $G_{2j} = +\frac{B_{2j}}{2j} E_{2j}$ into
    Theorem 1.4, producing Theorem 1.5(2)
    $\widehat{\mathcal{A}}_k(\tau) = (-1)^k \mathrm{Tr}_k^{(E)}(|\phi_U|; \tau)$ and the
    uniform-sign displays $\widehat{\mathcal{A}}_1 = -E_2/24, \dots, \widehat{\mathcal{A}}_5$
    (lines 514 and 522–526), which require $E_{2j} = +\frac{2j}{B_{2j}} G_{2j} = -E_{2j}^{\mathrm{std}}$
    (forcing $E_2(i) = -3/\pi$).
  - Under the canonical standard normalization `eisensteinE`, Theorem 1.5(1) holds verbatim, while
    $\widehat{\mathcal{A}}_k(\tau)$ satisfies the sharp identities
    $$\widehat{\mathcal{A}}_k(\tau) = \mathrm{Tr}_k^{(E)}(\phi_U; \tau) = \frac{U_{2k}(q)}{4^k (2k+1)!} = (-1)^k \sum_{\lambda \vdash k} (-1)^{\ell(\lambda)} |\phi_U(\lambda)| E_\lambda(\tau) = (-1)^k \mathrm{Tr}_k^{(-E)}(|\phi_U|; \tau).$$
  - Consequently, Two Remarks (1)–(2) (`GenusJacobi_Revision.tex:504-508`)—that all monomials of
    $\widehat{\mathcal{A}}_k(\tau)$ carry the uniform sign $(-1)^k$ (Remark (1)) and differ in sign
    from $U_{2k}(q)$ precisely on partitions of odd length (Remark (2))—hold when
    $\widehat{\mathcal{A}}_k(\tau)$ is written in terms of
    $-E_{2j}(\tau) = \frac{2j}{B_{2j}} G_{2j}(\tau)$ (`thm_1_5_aHat_eq_twist_phiU_negE`,
    equivalently `thm_1_5_aHat_eq_signed_abs_phiU`), whereas in canonical $E_{2j}(\tau)$
    coordinates the signs of $\widehat{\mathcal{A}}_k(\tau)$ match those of $U_{2k}(q)$
    (`thm_1_5_aHat_eq_partitionTraceE`).
- **Formalization, disproof & sharp repair**:
  - `Papers.arxiv_2502_02432.thm_1_5_ramanujanU_eq` proves Theorem 1.5(1) verbatim on canonical
    `partitionTraceE`.
  - `Papers.arxiv_2502_02432.thm_1_5_part2_disproof_at_one_I` and
    `Papers.arxiv_2502_02432.thm_1_5_part2_disproof` disprove the printed Theorem 1.5(2) on
    canonical `eisensteinE` at $k = 1, \tau = i$.
  - `Papers.arxiv_2502_02432.thm_1_5_joint_inconsistency` proves (convention-independently) that
    no function $E : \mathbb{N} \to \mathbb{H} \to \mathbb{C}$ simultaneously satisfies parts (1)
    and (2) of Theorem 1.5, alongside the standing-hypothesis non-vacuity witness
    `Papers.arxiv_2502_02432.thm_1_5_standing_hypotheses_nonvacuous`.
  - `Papers.arxiv_2502_02432.thm_1_5_aHat_eq_partitionTraceE`,
    `Papers.arxiv_2502_02432.thm_1_5_aHat_eq_div_ramanujanU`,
    `Papers.arxiv_2502_02432.thm_1_5_aHat_eq_signed_abs_phiU`, and
    `Papers.arxiv_2502_02432.thm_1_5_aHat_eq_twist_phiU_negE` prove all four sharp repaired forms.
  - `Papers/arxiv_2502_02432/Examples.lean` proves all five explicit displays
    $\widehat{\mathcal{A}}_1(\tau), \dots, \widehat{\mathcal{A}}_5(\tau)$ both in canonical
    `eisensteinE` (`aHatQuasimodular_{one,two,three,four,five}_E_eq`) and in `-eisensteinE`
    (`aHatQuasimodular_{one,two,three,four,five}_negE_eq`, reproducing the uniform-sign numerators
    of lines 514 and 522–526).

### 3. Exponent Discrepancy in Equation `(1.18)` for $\phi_L(\lambda)$

- **Source location**: Section 1, equation `(1.18)` (`GenusJacobi_Revision.tex:423`).
- **Note**: For a partition $\lambda = (1^{m_1}, 2^{m_2}, \dots, k^{m_k}) \vdash k$,
  equation `(1.18)` prints
  $$\phi_L(\lambda) := \prod_{j=1}^k \frac{1}{m_j!} \left(\frac{4^j(4^j - 2)}{(2j)!}\right)^{m_k},$$
  with exponent $m_k$ instead of $m_j$ (compare equation `(1.17)` immediately above, which uses
  exponent $m_j$). In Section 3.2 (lines 806–811), Pólya's cycle index formula produces exponent
  $m_j$ on the $j$-th factor.
- **Formalization & counterexample**:
  - `Papers.arxiv_2502_02432.phiL` uses the intended exponent $m_j$, and
    `Papers.arxiv_2502_02432.bernoulliModifiedCoeff_formalLSeries` proves
    $\beta_L^\star(\lambda) = \phi_L(\lambda)$.
  - `Papers.arxiv_2502_02432.errata_phiL_literal_ne` evaluates the literal formula
    `phiL_literal` at $k = 2$ and $\lambda = (1, 1) \vdash 2$ (where $m_1 = 2, m_2 = 0$), giving
    $1/2 \neq 8 = \beta_L^\star((1, 1))$.

### 4. Quadratic $q$-Exponent Discrepancy in Section 2.1 for $\theta(z; \tau)$

- **Source location**: Section 2.1 (`GenusJacobi_Revision.tex:571`).
- **Note**: Section 1 (line 267) defines the Jacobi theta function as
  $$\theta(z; \tau) := \sum_{n \in \mathbb{Z}} u^n q^{n^2/2},$$
  whereas Section 2.1 (line 571) restates it as $\theta(z; \tau) = \sum_{n \in \mathbb{Z}} u^n q^{n^2}$.
  With $q^{n^2}$ in place of $q^{n^2/2}$, the function would have index $1$ rather than $1/2$ and
  would fail to vanish at $z = \frac{\tau}{2} + \frac{1}{2}$ in Proposition 2.1(1) (line 586).
- **Formalization & counterexample**:
  - `Papers.arxiv_2502_02432.jacobiThetaStd` uses the Section 1 definition
    $\sum_{n \in \mathbb{Z}} u^n q^{n^2/2}$, satisfying Proposition 2.1 (`prop_2_1_theta_eq`).
  - `Papers.arxiv_2502_02432.errata_jacobiTheta_sq_ne` proves that at $z = 0$ and $\tau = i$,
    the $q^{n^2}$ series `jacobiThetaSq 0 i` is strictly smaller than `jacobiThetaStd 0 i`.

## Source & Attribution

- **Title**: Some topological genera and Jacobi forms
- **Authors**: Tewodros Amdeberhan, Michael Griffin, Ken Ono
- **Copyright**: Copyright © 2025 the author(s), retained under CC BY 4.0.
- **Source**: <https://arxiv.org/abs/2502.02432> (`arXiv:2502.02432v4`, `arXiv math.NT (2025)`,
  published 2025-07-22; compiled source `GenusJacobi_Revision.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/>
  (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work is provided by its authors without warranties or
  representations of any kind under Section 5 of CC BY 4.0.
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2502_02432.lean` and
  `Papers/arxiv_2502_02432/*.lean`, together with `README.md`) is an AI-generated
  Lean 4 formalization adapted from the preprint above. Mathematical definitions, statements, and
  proofs have been translated and formalized in Lean 4, with four discrepancies in
  equations `(1.18)`, `(1.20)`, Theorem 1.5(2), and Section 2.1 documented, verified by
  counterexample/disproof, and repaired (see `## Formalization Notes`). No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and
displayed examples of `GenusJacobi_Revision.tex` (`arXiv:2502.02432`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Analytic theta-product limits (Section 1 & Section 2)**:
  - **Definition of holomorphic Jacobi forms (Section 2.1)** (`IsJacobiForm`,
    `IsJacobiForm.to_isWeakJacobiFormZero`, `isJacobiForm_const`,
    `exists_nontrivial_isJacobiForm`, and the non-constant weight-$4$ witness
    `exists_nonconstant_isJacobiForm` via `ModularForm.E₄`).
  - **Proposition 2.1** (`prop_2_1_theta_eq`, `prop_2_1_thetaMod_eq`): Jacobi triple-product
    identities relating $\Theta(z; \tau)$, $\widetilde{\Theta}(z; \tau)$, Dedekind's $\eta(\tau)$,
    and Jacobi's theta function $\theta(z; \tau)$.
  - **Proposition 2.2** (`prop_2_2_weierstrassSigma_eq`): connection between the Weierstrass
    $\sigma$-function $\sigma(z; \tau)$, the weight $2$ Eisenstein series $G_2(\tau)$, and
    $\Theta(z; \tau)$.
  - **Lemma 2.3** (`lemma_2_3_G2Star_limit`, `lemma_2_3_posCoprime_limit`,
    `lemma_2_3_xRaySet_limit`): Hecke-regularized coprime-ray limit formula for the nonholomorphic
    weight $2$ Eisenstein series $G_2^\star(\tau)$.
  - **Theorem 1.1** (`thm_1_1_aHat_limit`):
    $\lim_{s \to 0^+} \widehat{A}(X_\tau(s); (2\pi i z)^2) = 2\pi i z \cdot \widetilde{\Theta}(z; \tau)^{-1}$
    for $\tau \in \mathbb{H}$ and $z \in \mathbb{C} \setminus \Lambda_\tau$.
  - **Theorem 1.2** (`thm_1_2_lGenus_limit`):
    $\lim_{s \to 0^+} L(X_\tau(s); (\pi i z)^2) = \pi i z \cdot \widetilde{\Theta}(2z; \tau) / \widetilde{\Theta}(z; \tau)^2$
    for $\tau \in \mathbb{H}$ and $z \in \mathbb{C} \setminus \Lambda_\tau$ (including half-periods
    $2z \in \Lambda_\tau$).
  - **Corollary 1.3** (`cor_1_3_witten_corollary`): factorization of the $\widehat{A}$ limit in
    terms of the nonholomorphic $G_2^\star(\tau)$ exponential factor and the Witten genus
    characteristic series $Q_W(z)$ for all $\lVert z \rVert < r$ (including $z = 0$).
- **Quasimodular partition Eisenstein traces and Ramanujan's $U$-series (Section 1 & Section 3)**:
  - **Non-circular characteristic series & exponential generating functions** (`formalAHatSeries`,
    `formalLSeries`, `formalAHatSeries_eq_subst_exp`, `formalLSeries_eq_subst_exp`).
  - **Lemma 3.1** (`lemma_3_1_polya_gen_function`, `symmCycleIndex_one_eq`–`symmCycleIndex_three_eq`):
    Pólya's exponential generating function for symmetric-group cycle index polynomials.
  - **Theorem 1.4** (`thm_1_4_quasimodular_genera`, `thm_1_4_quasimodular_genera_aHat`,
    `thm_1_4_quasimodular_genera_lGenus`): Pólya cycle-index derivation expressing the
    quasimodular avatars $\widehat{\mathcal{A}}_k(\tau)$ and $\mathcal{L}_k(\tau)$ as partition
    Eisenstein traces $\mathrm{Tr}_k(\phi_{\widehat{A}}; \tau)$ and
    $\mathrm{Tr}_k(\phi_L; \tau)$.
  - **Theorem 1.5** (`thm_1_5_ramanujanU_eq`, `thm_1_5_aHat_eq_partitionTraceE`,
    `thm_1_5_aHat_eq_div_ramanujanU`, `thm_1_5_aHat_eq_signed_abs_phiU`,
    `thm_1_5_aHat_eq_twist_phiU_negE`, plus disproofs `thm_1_5_part2_disproof` and
    `thm_1_5_joint_inconsistency`): canonical $E$-normalized partition Eisenstein trace formula
    for Ramanujan's $q$-series $U_{2k}(q)$ and sharp repaired identities relating
    $\widehat{\mathcal{A}}_k(\tau)$ to $U_{2k}(q)$ and $|\phi_U|$.
  - **Explicit polynomial & quasimodular examples (Section 1)**: exact formulas
    for $\widehat{A}_k(p_1, \dots, p_k)$ ($0 \le k \le 4$), $L_k(p_1, \dots, p_k)$ ($0 \le k \le 3$),
    $U_{2k}(q)$ ($0 \le k \le 3$), and $\widehat{\mathcal{A}}_k(\tau)$ ($1 \le k \le 5$) in
    $G$-basis, canonical $E$-basis, and $(-E)$-basis forms.

## Module Overview

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2502_02432.lean` | Umbrella | Re-exports all modules of the formalization |
| `Papers/arxiv_2502_02432/Defs.lean` | Sec. 1 (`(1.1)`–`(1.3)`, `(1.5)`–`(1.9)`, `(1.14)`, `(1.16)`) | Non-circular characteristic power series $Q_{\widehat{A}}, Q_L$, universal genera in `TauCeti.SymmetricFunction ℚ` and `MvPolynomial ℕ ℚ`, coefficients $\beta_F(\lambda), \beta_F^\star(\lambda)$, coprime rays $X_\tau(s)$, analytic genera |
| `Papers/arxiv_2502_02432/ModularDefs.lean` | Sec. 1 & Sec. 2.1 (`(1.4)`, `(1.10)`–`(1.13)`, `(1.15)`, `(1.17)`–`(1.22)`, `(2.1)`) | Jacobi theta $\theta(z; \tau)$, $\Theta(z; \tau)$, $\widetilde{\Theta}(z; \tau)$, Jacobi form predicate with non-vacuity witnesses (`exists_nonconstant_isJacobiForm` via `ModularForm.E₄`), Eisenstein series $G_{2j}, E_{2j}, G_2^\star$, Witten series $Q_W$, partition traces, Ramanujan's $U_{2k}$ |
| `Papers/arxiv_2502_02432/CycleIndex.lean` | Sec. 3.1 (`(3.1)`, Lemma 3.1) | Symmetric-group cycle index polynomials and Pólya's exponential generating function |
| `Papers/arxiv_2502_02432/ThetaTripleBridge.lean` | Sec. 2.1 (Props. 2.1–2.2) | Jacobi triple product, Weierstrass quasi-periods, $\sigma$-function product formula, $\tau = i$ benchmarks |
| `Papers/arxiv_2502_02432/HeckeLimit.lean` | Sec. 2.1 (Lemma 2.3) | Hecke-regularized weight-$2$ Eisenstein series limit and coprime-ray factorization |
| `Papers/arxiv_2502_02432/SigmaProduct.lean` | Sec. 2.2–2.4 (Thm. 1.1, Cor. 1.3) | Exponential Eisenstein expansion and half-lattice / coprime-ray $\sigma$-product representations |
| `Papers/arxiv_2502_02432/EisensteinBridge.lean` | Sec. 1 & Sec. 2.1 (Lemma 2.3) | Bridges to Mathlib Eisenstein series and proof of Lemma 2.3 |
| `Papers/arxiv_2502_02432/QuasimodularGenera.lean` | Sec. 1 & Sec. 3.1–3.2 (Theorem 1.4) | Exponential identity `(3.2)` and unnumbered displays (lines 804–807), Pólya cycle-index identities, Theorem 1.4, and explicit polynomials $\widehat{A}_0, \dots, \widehat{A}_4$ and $L_0, \dots, L_3$ |
| `Papers/arxiv_2502_02432/ThetaProducts.lean` | Sec. 1 & Sec. 2.1–2.4 (Props. 2.1–2.2, Thms. 1.1–1.2, Cor. 1.3) | Triple-product and Weierstrass $\sigma$ identities, uniform Weierstrass product limits, Theorems 1.1–1.2 (for all $z \notin \Lambda_\tau$), Corollary 1.3 (for all $\lVert z \rVert < r$) |
| `Papers/arxiv_2502_02432/RamanujanTwist.lean` | Sec. 1 (`(1.19)`–`(1.22)`) & Sec. 3.3 (Theorem 1.5) | Generating-function derivation of $U_{2k}(q)$, canonical Theorem 1.5(1), and sharp repaired Theorem 1.5(2) identities |
| `Papers/arxiv_2502_02432/Examples.lean` | Sec. 1 | Explicit quasimodular formulas for $U_0, \dots, U_6$ and $\widehat{\mathcal{A}}_1, \dots, \widehat{\mathcal{A}}_5$ |
| `Papers/arxiv_2502_02432/Errata.lean` | Sec. 1 (`(1.10)`, `(1.18)`, `(1.20)`, Thm. 1.5) & Sec. 2.1 | Compiling counterexamples and disproofs for the four discrepancies in `GenusJacobi_Revision.tex` |

Supporting reusable library modules imported by this formalization:
- `PaperLib.Analysis.SpecialFunctions.WeierstrassSigma`: Weierstrass $\sigma$-function,
  period pairs, and lattice symmetries.
- `PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiForm`: weak Jacobi expansion predicate and
  basic API.
- `PaperLib.Analysis.SpecialFunctions.LogCosine`: logarithmic cosine / Bernoulli power-series
  expansions.
- `PaperLib.NumberTheory.QSeries.ThetaAsymptotics`: Jacobi cube series and theta-series
  identities.
- `PaperLib.Analysis.Asymptotics.IntegrableEulerMaclaurin`: first-order Euler–Maclaurin
  summation formulas.
