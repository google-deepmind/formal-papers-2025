# Formalization of *Modular Units on $X_{1}(p)$ and Quotients of the Cuspidal Group* (`arXiv:2502.04084v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all compiled definitions, lemmas, propositions, theorems, and corollaries of Elvira Lupoian, *"Modular Units on $X_{1}(p)$ and Quotients of the Cuspidal Group"* (`arXiv:2502.04084v1`), together with reusable `PaperLib` infrastructure on anti-circulant spectral theory, Siegel modular units, Kubert–Lang product representations, and the cuspidal subgroup of $J_1(p)$.

## Formalization Notes

The notes below record the five mathematical statement and normalization discrepancies identified in version 1 of Elvira Lupoian, *"Modular Units on $X_{1}(p)$ and Quotients of the Cuspidal Group"* (`arXiv:2502.04084v1`), together with their machine-checked counterexamples on genuine carriers in `Papers/arxiv_2502_04084/Errata.lean` (supported by `KubertLangCosets35.lean` and `KubertLangCounterexample35.lean`, and proved using **only** the standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` with zero megatheorem dependencies) and the corresponding sharp amended theorems proved across the formalization.

---

### Note 1: Galois Conjugacy of Cusps with Fixed $\pm y \pmod{N}$ (Proposition 4, `main.tex:523-528`)

- **Paper statement**: In Section 2 (Proposition 4, `main.tex:523-528`, citing [Ogg, Propositions 1 and 2]), the paper states that for $X_1(N)$, cusps with a fixed value of $\pm y \pmod{N}$ are conjugate under the action of $\operatorname{Gal}(\mathbb{Q}(\zeta_N)/\mathbb{Q})$ (i.e., form a single Galois orbit).
- **Discrepancy and counterexample**: On $X_1(N)$, $\sigma_d \in \operatorname{Gal}(\mathbb{Q}(\zeta_N)/\mathbb{Q})$ ($d \in (\mathbb{Z}/N\mathbb{Z})^\times$) acts on standard cusp coordinates $\begin{bmatrix} x \\ y \end{bmatrix}$ by scaling $y \mapsto d y \pmod{N}$ while preserving $x \bmod \gcd(y, N)$, rather than permuting $x$ transitively when $\gcd(y, N) > 1$. Specializing to prime level $N = p \ge 5$, the $n = (p - 1)/2 \ge 2$ infinity cusps $P_0, \dots, P_{n-1}$ represented by $\gamma_{P_i} = \begin{pmatrix} \alpha^i & a_i \\ p & b_i \end{pmatrix}$ all share bottom-row coordinate $y = p \equiv 0 \pmod{p}$ (so $\pm y \equiv 0 \pmod{p}$ is identical for all $P_i$), yet every $P_i$ is individually fixed by $\operatorname{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})$ (`PrimeData.galActCusp_P`).
  - **Disproofs in `Errata.lean`**:
    - `Papers.arxiv_2502_04084.erratum1_not_cuspsX1p_fixed_pm_y_conjugate`: for every prime $p \ge 5$, $P_0 \ne P_1$ satisfy $\gamma_{P_0}(1,0) \equiv \gamma_{P_1}(1,0) \equiv 0 \pmod{p}$, yet no $\sigma \in \operatorname{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})$ maps $P_0$ to $P_1$.
    - `Papers.arxiv_2502_04084.erratum1_eleven_witness`: concrete instantiation at $p = 11$ ($\alpha = 2$).
- **Formalization**: On $X_1(p)$ ($p \ge 5$ prime), the $2n = p - 1$ cusps partition into:
  1. $n$ cusps $P_0, \dots, P_{n-1}$ ($p \mid y$), each individually $\mathbb{Q}$-rational (`PrimeData.galActCusp_P` in `Papers/arxiv_2502_04084/Cusps.lean`); and
  2. $n$ cusps $Q_0, \dots, Q_{n-1}$ ($p \nmid y$, represented with $x = p$ and $y = \alpha^i$), which form a single transitive $\operatorname{Gal}(\mathbb{Q}(\zeta_p)^+/\mathbb{Q})$-orbit (`PrimeData.galActCusp_Q_shift`, `PrimeData.galActCusp_Q_mem_range`, and `PrimeData.galActCusp_Q_transitive` in `Papers/arxiv_2502_04084/Cusps.lean`).

---

### Note 2: Normalization and Sign of $\det(N)$ (Lemma 16, `main.tex:804-814`)

- **Paper statement**: For $a_i = \frac{p}{2} B_2(\{\alpha^i/p\})$ and the $n \times n$ anti-circulant matrix $N = \operatorname{Circ}(a_0 - \frac{1}{12}, \dots, a_{n-1} - \frac{1}{12})$, Lemma 16 (`main.tex:804-814`) states:
  $$\det(N) = \frac{-n}{24} \prod_{\chi \ne \chi_0} B_{2,\chi},$$
  where the product runs over nontrivial even Dirichlet characters modulo $p$.
- **Discrepancy and counterexample**: Three factors in the Fourier determinant expansion are misstated:
  1. Relating the anti-circulant matrix $\operatorname{Circ}(c)$ to the standard row-circulant matrix $\operatorname{Circ}'(c)$ via $\operatorname{Circ}'(c) = J \operatorname{Circ}(c)$ introduces $\det(J) = (-1)^{\lfloor(n-1)/2\rfloor}$;
  2. By Lemma 15 ($\sum_{i=0}^{n-1} a_i = -\frac{n}{12}$), the principal eigenvalue ($\chi = \chi_0$) of $N$ is $\sum_{i=0}^{n-1} \left(a_i - \frac{1}{12}\right) = -\frac{n}{12} - \frac{n}{12} = -\frac{n}{6}$, not $-\frac{n}{24}$;
  3. Because $\{ \pm \alpha^k : 0 \le k < n \}$ double-covers $(\mathbb{Z}/p\mathbb{Z})^\times$ and $B_2(\{-x\}) = B_2(\{x\})$, each non-principal eigenvalue ($\chi \ne \chi_0$ even) equals $\frac{1}{4} B_{2,\chi}$, not $B_{2,\chi}$.
  At $p = 7, \alpha = 3$ ($n = 3$), $\det(N) = \frac{1}{14}$, whereas the literal formula evaluates to $-\frac{2}{7}$.
  - **Disproofs in `Errata.lean`**:
    - `Papers.arxiv_2502_04084.erratum2_seven_det_matN_and_literal`: at $p = 7, \alpha = 3$, $\det(N) = \frac{1}{14}$ whereas the literal formula evaluates to $-\frac{2}{7} \ne \frac{1}{14}$.
    - `Papers.arxiv_2502_04084.erratum2_not_dets_literal_of_seven_le`: for every prime $p \ge 7$, $\det(N)$ differs from the literal formula (`detsLiteralFormula d`).
- **Formalization**: `PrimeData.det_matN` in `Papers/arxiv_2502_04084/DivisorMatrix.lean` proves for all primes $p \ge 5$:
  $$\det(N) = (-1)^{\lfloor(n-1)/2\rfloor} \left(-\frac{n}{6}\right) \prod_{\substack{\chi \ne 1 \\ \chi\text{ even}}} \left(\frac{1}{4} B_{2,\chi}\right).$$
  Combined with the exact row/column reduction $\det(\operatorname{diag}(N, N)) = (-1)^n \frac{n^2}{3} \det(B)$ (`PrimeData.det_J_eq_mul_det_matB`) and $\det(A) = 12 p^2$ (`PrimeData.det_matA`), the factors of $n$ and $12$ cancel to recover the paper's main index identity $|\det(\mathrm{matDiv})| = p^2 \prod_{\chi \ne 1\text{ even}} |\frac{1}{4} B_{2,\chi}|^2 = h_1(p)$ (`PrimeData.det_matDiv_natAbs`).

---

### Note 3: Duplicated $-p\beta(n-1)$ Term in Exponent Sum $D$ (Section 5, `main.tex:940`)

- **Paper statement**: When expressing $\prod_{i=0}^{n-2} G_i(\tau) H_i(\tau) = C_1 G_{n-1}(\tau)^{C_2} H_{n-1}(\tau)^{C_3}$ (`main.tex:935-950`), line `940` defines the total exponent $D$ of $F_{n-1}$ (plus $1$ from $\prod_{i=0}^{n-1} E_i F_i$) as:
  $$D_{\mathrm{lit}} = -p\beta(n - 1) + \sum_{i=0}^{n-2} \bigl(p(\alpha^{2i+2} - 1) - \alpha^{2i+2} + p\beta(\alpha^{2i+2} - 1)\bigr),$$
  and claims $C_3 = \frac{\beta(C - 1) + D - 1}{12p} \in \mathbb{Z}$.
- **Discrepancy and counterexample**: For $0 \le i \le n - 2$, $G_i$ contributes $p(\alpha^{2i+2} - 1)$ and $H_i$ contributes $-\alpha^{2i+2} + p\beta(\alpha^{2i+2} - 1)$ to the exponent of $F_{n-1}$. The $-p\beta$ inside each summand $p\beta(\alpha^{2i+2} - 1)$ already accounts for $-p\beta(n - 1)$; subtracting $p\beta(n - 1)$ a second time outside the sum shifts $\beta(C - 1) + D - 1$ by $-p\beta(n - 1)$, which breaks divisibility by $12p$. At $p = 5, \alpha = 2$ ($n = 2, \beta = 5, C = -4$), $D_{\mathrm{lit}} = 61$ yields $\beta(C - 1) + D_{\mathrm{lit}} - 1 = 35 \not\equiv 0 \pmod{60}$, whereas the true sum $D = 86$ gives $60 \equiv 0 \pmod{60}$.
  - **Disproof in `Errata.lean`**:
    - `Papers.arxiv_2502_04084.erratum3_not_constDLiteral_divisible`: proves $C = -4$, $D_{\mathrm{lit}} = 61$, $D_{\mathrm{rep}} = 86$, $60 \nmid (\beta(C - 1) + D_{\mathrm{lit}} - 1)$, and $60 \mid (\beta(C - 1) + D_{\mathrm{rep}} - 1)$.
- **Formalization**: Omitting the duplicated prefix term gives $D = \sum_{i=0}^{n-2} [p(\alpha^{2i+2} - 1) - \alpha^{2i+2} + p\beta(\alpha^{2i+2} - 1)]$ (`PrimeData.constD`), for which $12p \mid \beta(C - 1) + D - 1$ (`PrimeData.twelve_mul_p_dvd_constD_rel`) and $\prod_{i=0}^{n-2} G_i H_i = C_1 G_{n-1}^{C_2} H_{n-1}^{C_3}$ (`PrimeData.prod_unitG_mul_unitH_eq` in `Papers/arxiv_2502_04084/Basis.lean`) hold for all primes $p \ge 5$.

---

### Note 4: Rational Exponent Formula for $D = P_0 - Q_0$ (Section 8.3, Proposition 28, `main.tex:1478-1496`)

- **Paper statement**: In the final proposition (Proposition 28, `main.tex:1478-1496`), to compute the order of $[P_0 - Q_0]$ in $J_1(p)$, the paper states that the unique rational vector $(e_0, \dots, e_{n-1}, f_0, \dots, f_{n-1})$ with $f_0 = 0$ solving $\operatorname{Bl}(M, \frac{1}{12})(e, f)^T = (1, 0, \dots, 0, -1, 0, \dots, 0)^T$ is:
  $$e_i = -\frac{6}{n^2} + b_i \quad (0 \le i \le n - 1), \qquad f_0 = 0, \qquad f_i = b_{n-1} - b_{i-1} \quad (1 \le i \le n - 1),$$
  where $M^{-1} = \operatorname{Circ}(b_0, b_{n-1}, \dots, b_1)$.
- **Discrepancy and counterexample**: Because $M^{-1} = \operatorname{Circ}(b_0, b_{n-1}, \dots, b_1)$ has $(i, 0)$-entry $b_{-i \bmod n}$ and row/column sum $\sum_{j=0}^{n-1} b_j = -\frac{12}{n}$, both the constant offset $-\frac{6}{n^2}$ and the index shifts on $b$ in `main.tex:1478-1481` fail the linear system. At $p = 5, \alpha = 2$ ($n = 2$), $M = \operatorname{Circ}(\frac{1}{60}, -\frac{11}{60})$ has inverse $M^{-1} = \operatorname{Circ}(-\frac{1}{2}, -\frac{11}{2})$ (so $b_0 = -\frac{1}{2}, b_1 = -\frac{11}{2}$), and the literal formulas `expEP0Q0Literal`, `expFP0Q0Literal` evaluate to $(e_0, e_1, f_0, f_1) = (-2, -7, 0, -5)$. Applying $\operatorname{Bl}(M, \frac{1}{12})$ yields $\frac{5}{6} \ne 1$ in row $P_0$, and their $12$-divisibility congruence sum equals `-50` (not divisible by `12`), failing the congruence criterion and requiring multiplier $N = 6$ instead of the true order $1$.
  - **Disproof in `Errata.lean`**:
    - `Papers.arxiv_2502_04084.erratum4_not_order_P0_sub_Q0_literal_exponents`: proves at $p = 5, \alpha = 2$ that the literal exponents evaluate to `((-2, -7), (0, -5))`, yield `5/6 ≠ 1` in row `Sum.inl 0`, fail `Bl(M, 1/12) *ᵥ (e, f) = (δ_{P_0}, -δ_{Q_0})`, and fail `12 ∣ ∑ (5 e_i + f_i)`.
- **Formalization**: Defining $e_i = \frac{12}{n^2} + b_0 + b_{-i}$ (`PrimeData.expEP0Q0`) and $f_i = b_0 - b_{-i}$ (`PrimeData.expFP0Q0`) satisfies $f_0 = 0$ (`PrimeData.expFP0Q0_zero`) and solves $\operatorname{Bl}(M, \frac{1}{12})(e, f)^T = (\delta_{P_0}, -\delta_{Q_0})^T$ identically for every prime $p \ge 5$ (`PrimeData.matBl_mulVec_expP0Q0`), yielding the exact order formula $\operatorname{ord}([P_0 - Q_0]) = \frac{p}{\gcd(n_1, n_2)} \cdot \frac{12}{\gcd(n_3, 12)} \cdot L$ in both $C_1(p)$ and $\operatorname{Pic}^0(X_1(p))$ (`PrimeData.addOrderOf_divisorD_eq` in `Papers/arxiv_2502_04084/CuspidalOrders.lean`; at $p = 5$ this evaluates to $1$).

---

### Note 5: Omitted Prime-Power Hypothesis in the Kubert–Lang Converse Theorem (Theorem 8, `main.tex:579-593`)

- **Paper statement**: In Section 3.2 (Theorem 8, `main.tex:579-593`), the paper states Kubert–Lang's converse theorem (Kubert–Lang, *Modular Units*, Ch. 4, Thm. 1.3) for every positive integer $N$ coprime to $6$, omitting the prime-power hypothesis (`N = 1 ∨ IsPrimePow N`) before specializing to prime level $p \ge 5$ at `main.tex:595`.
- **Discrepancy and counterexample**: At composite level $N = 35 = 5 \cdot 7$ ($\gcd(35, 6) = 1$, $N \ne 1$ and $N$ not a prime power), there exists a holomorphic, nowhere-vanishing square-root modular unit `KL35.klCounterexample` on $X(35)$ (`Papers/arxiv_2502_04084/KubertLangCounterexample35.lean`) built from weight-`2` torsion Eisenstein $G_2$-antiderivatives, whose $\Gamma(35)$-invariance is proved across all $192$ cosets of $\langle T, D_{11}, -I \rangle$ in $\operatorname{SL}_2(\mathbb{Z}/35\mathbb{Z})$ (`Papers/arxiv_2502_04084/KubertLangCosets35.lean`). By comparing its cusp orders along the $12$ cusps $\pm(0, c)$ ($1 \le c \le 17$, $\gcd(c, 35) = 1$) of $\Gamma(35)$ with top entry divisible by $35$ against any level-$35$ Siegel product $\prod_{a \ne 0} g_{a/35}^{m(a)}$, we obtain $840 k_c = \mathrm{cuspOrder}_{840}(c)$ with $\sum_c k_c = 3$, whereas $35 \sum_c k_c = \sum_a m(a) + \sum_{a} m(a) \sum_c q(a_1 c)$ is forced to be even (`2 ∣ 35 * 3`), a contradiction.
  - **Disproofs in `Errata.lean`**:
    - `Papers.arxiv_2502_04084.erratum5_not_KLthm_thirtyfive`: `Nat.Coprime 35 6 ∧ ¬ (35 = 1 ∨ IsPrimePow 35)`, with explicit witness `KL35.klCounterexample` satisfying `ModularForm.IsModularUnit (CongruenceSubgroup.Gamma 35) KL35.klCounterexample` that is not a constant multiple of any level-`35` Siegel product.
    - `Papers.arxiv_2502_04084.erratum5_not_KLthm_literal`: direct refutation of the literal universally quantified Theorem 8 statement without `(hNpp : N = 1 ∨ IsPrimePow N)`.
- **Formalization**: `PaperLib.ModularForm.kubertLang_modularUnit_representation` (`PaperLib/NumberTheory/ModularForms/KubertLangConverse.lean`) and `KLthm_iff` (`Papers/arxiv_2502_04084/SiegelUnits.lean`) include the sharp hypothesis `(hNpp : N = 1 ∨ IsPrimePow N)`, while `KLthm_iff_Xp`, `exists_siegelProd_eq_of_isModularUnit_X1`, and every $X_1(p)$ theorem for prime $p \ge 5$ hold verbatim without modification.

## Source & Attribution

- **Title**: *Modular Units on $X_{1}( p)$ and Quotients of the Cuspidal Group*
- **Author(s)**: Elvira Lupoian
- **Copyright**: Copyright © 2025 Elvira Lupoian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04084 (`arXiv:2502.04084v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Layout

### `PaperLib/` Infrastructure

| Module | Description |
|:--- |:--- |
| `PaperLib/LinearAlgebra/Matrix/AntiCirculant.lean` | Anti-circulant matrices $\operatorname{Circ}(c)$, row-circulant permutation $J$, coupled block matrices $\operatorname{Bl}(M, a)$, eigenvalues, eigenbases, determinants, and explicit inverse $\operatorname{Circ}(b_0, b_{k-1}, \dots, b_1)$. |
| `PaperLib/NumberTheory/ModularForms/ModularUnits.lean` | Subgroup $\mathcal{F}(H)$ of modular units on compactified modular curves $X_H$, cuspidal divisor homomorphism $\operatorname{div} : \mathcal{F}(H) \to \operatorname{Div}_c^0(X_H)$ with kernel $\mathbb{C}^\times$, Siegel cusp-order formula $\operatorname{ord}_q(g_a) = \frac{1}{2} B_2(\{a_1\})$, and forward Kubert–Lang invariance. |
| `PaperLib/NumberTheory/ModularForms/KubertLangConverse.lean` | Converse Kubert–Lang Siegel-product representation theorem (`PaperLib.ModularForm.kubertLang_modularUnit_representation`, for $\gcd(N, 6) = 1$ with $N = 1$ or $N$ a prime power), descent to congruence subgroups containing $\Gamma(N)$, unconditional level-$1$ base case, level-$5$ / $25$ / $35$ prime-power boundary and non-constant unit witnesses, and level-$2$ / level-$5$ sharpness counterexamples. |
| `PaperLib/AlgebraicGeometry/ModularCurve/CuspidalGroup.lean` | Cuspidal group $\operatorname{cuspidalGroup}(H) \hookrightarrow \operatorname{Pic}^0(X_H)$, lattice index / determinant theorem, nonvanishing $B_{2,\chi} \ne 0$ for nontrivial even $\chi$ mod $p$, unconditional Manin–Drinfeld finiteness for $\Gamma_1(p)$, and unconditional $p = 3, 5, 7$ evaluations. |
| `PaperLib/AlgebraicGeometry/ModularCurve/CuspidalClassNumber.lean` | Takagi's cuspidal class number formula on $X_1(p)$ ($p \ge 5$ prime, proved unconditionally under standard Lean axioms), principal-divisor generation criterion from matching cusp-order determinant, unconditional $p = 5$ proof, and $p = 3$ sharpness witness. |

### `Papers/arxiv_2502_04084/` Formalization Modules (`namespace Papers.arxiv_2502_04084`)

| Module | Paper Sections Covered |
|:--- |:--- |
| `Papers/arxiv_2502_04084/Defs.lean` | §1–§5 core definitions: `PrimeData` ($p \ge 5$ prime, primitive root $\alpha$, $n = (p-1)/2$, $\beta \equiv p \pmod{12}$, $\gamma = \alpha^{p-2}$), cusps $P_i, Q_j$, Siegel quotients $E_i, F_i$, candidate basis units $G_i, H_j, I_k$, Bernoulli constants $a_i$, matrices $N, M, \operatorname{Bl}(M, \frac{1}{12}), A, B, \mathrm{matDiv}$, and groups $\operatorname{Div}_c(p), \mathcal{F}(p), C_1(p)$. |
| `Papers/arxiv_2502_04084/Cusps.lean` | §2 & §4.1: Classification of the $2n = p - 1$ cusps of $X_1(p)$, widths $w(P_i) = 1$ and $w(Q_j) = p$, explicit $\operatorname{SL}_2(\mathbb{Z})$ lifts $\gamma_{P_i}, \gamma_{Q_j}$, projection to $X_0(p)$, and $\operatorname{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})$-action fixing $P_i$ and permuting $Q_j$ transitively. |
| `Papers/arxiv_2502_04084/DivisorMatrix.lean` | §5.1–§5.2: Bernoulli sum $\sum a_i = -n/12$ (Lemma 15), Fourier eigenvalues and repaired determinant of $N$ (Lemma 16), determinants of $J, B, A, \mathrm{matDiv}$, unconditional $|\det(\mathrm{matDiv})| = \mathrm{takagiCuspidalFormula}(p)$, and rational inverse $M^{-1} = \operatorname{Circ}(b_0, b_{n-1}, \dots, b_1)$. |
| `Papers/arxiv_2502_04084/SiegelUnits.lean` | §3 & §4.2–§4.3: Siegel transformation laws (Proposition 6), cusp vanishing orders (Proposition 7), level-$p$ Kubert–Lang theorem (Theorem 8), cosets of $\Gamma_1(p)/\Gamma(p)$ (Lemma 10), $E_i/F_j$ transformation (Proposition 11), necessary and sufficient $\Gamma_1(p)$-unit congruences (Proposition 9), and cusp orders on $X_1(p)$ (Lemma 12 & Proposition 13). |
| `Papers/arxiv_2502_04084/Basis.lean` | §1 & §5: Free $\mathbb{Z}$-rank $p - 2$ of $\operatorname{Div}_c(p)$ and $\mathcal{F}(p)/\mathbb{C}^\times$, **Theorem 1** ($\mathbb{Z}$-basis $G_0, \dots, G_{n-1}, H_1, \dots, H_{n-1}$ of $\mathcal{F}(p)/\mathbb{C}^\times$), product relation $\prod_{i=0}^{n-2} G_i H_i = C_1 G_{n-1}^{C_2} H_{n-1}^{C_3}$, and **Corollary 17**. |
| `Papers/arxiv_2502_04084/InftyUnits.lean` | §1 & §6.1: Subgroups $\operatorname{Div}_c^\infty(p), \operatorname{Div}_c^\mathbb{Q}(p), \mathcal{F}^\infty(p), \mathcal{F}^\mathbb{Q}(p)$, quotients $C_1^\infty(p), C_1^\mathbb{Q}(p)$, **Theorem 2** ($\mathbb{Z}$-basis $I_1, \dots, I_{n-1}$ of $\mathcal{F}^\infty(p)/\mathbb{C}^\times$), infinity divisor matrix $\mathrm{matDivInfty}$, and $h_1(p) = (h_1^\infty(p))^2$. |
| `Papers/arxiv_2502_04084/SubgroupsGalois.lean` | §1 & §6.2–§6.3: **Theorem 3** ($\mathbb{Z}$-basis $I_1, \dots, I_n$ of $\mathcal{F}^\mathbb{Q}(p)/\mathbb{C}^\times$), isomorphism $C_1^\infty(p) \simeq C_1^\mathbb{Q}(p)$ (Corollary 18), explicit cyclic Galois cohomology vanishing $H^1 = 0$, and **Proposition 19** ($C_1^\infty(p) \simeq C_1^\mathbb{Q}(p) \simeq C_1(p)(\mathbb{Q})$). |
| `Papers/arxiv_2502_04084/CuspidalOrders.lean` | §8: Circulant & two-block diagonalization (Proposition 20, Proposition 21), rational exponent congruence criterion (Proposition 23), least-integer order characterizations and closed-form order formulas for $[P_0 - P_{n-1}]$ (`addOrderOf_divisorDPrime_eq`), general cuspidal divisors, and repaired $[P_0 - Q_0]$ (`addOrderOf_divisorD_eq`). |
| `Papers/arxiv_2502_04084/CokernelCert.lean` | §7 infrastructure: Unimodular integer reductions `matDivModExplicit` and `matDivInftyExplicit`, transparent cokernel presentation of $C_1(p)$, and general Smith/Bezout cokernel certificate isomorphisms (`cokerEquivOfCert`). |
| `Papers/arxiv_2502_04084/ComputationalExamples.lean` | §7 (Tables 1–2, `main.tex:1089-1248`): Kernel-verified `decide` presentations and explicit divisor generators of $C_1(p)$ and $C_1(p)(\mathbb{Q})$ for $p \in \{5, 7, 11, 13, 17, 19\}$. |
| `Papers/arxiv_2502_04084/KubertLangCosets35.lean` | Explicit $192$-coset table of $\langle T, D_{11}, -I \rangle$ in $\operatorname{SL}_2(\mathbb{Z}/35\mathbb{Z})$ and torsion-$G_2$ coboundary reduction modulo $117600$. |
| `Papers/arxiv_2502_04084/KubertLangCounterexample35.lean` | Holomorphic square-root unit `KL35.klCounterexample` on $X(35)$, exact $\Gamma(35)$-invariance, and cusp-order asymptotics (`ModularForm.IsModularUnit`). |
| `Papers/arxiv_2502_04084/Errata.lean` | Machine-checked counterexamples on genuine carriers (under standard Lean axioms only) for all five formalization notes documented in `## Formalization Notes`. |

## Paper-to-Lean Mapping Table

| Paper Item (`main.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| **Theorem 1** (`main.tex:404-419`) | `PrimeData.basisUnitsModConstBasis`, `PrimeData.basisx1p2`, `PrimeData.basisx1p2_fn` | `Basis.lean` |
| **Theorem 2** (`main.tex:421-442`) | `PrimeData.unitIModConstBasis`, `PrimeData.basis2`, `PrimeData.basis2_fn` | `InftyUnits.lean` |
| **Theorem 3** (`main.tex:444-452`) | `PrimeData.unitIQModConstBasis`, `PrimeData.basis3`, `PrimeData.basis3_fn` | `SubgroupsGalois.lean` |
| **Propositions 4–5 & §4.1** (cusps of $X_1(p)$ & $X_0(p)$, Galois action, widths, `main.tex:523-534, 713-722`) | `PrimeData.cuspOrbit_Gamma1_eq_P_or_Q`, `PrimeData.cuspIndexMap_bijective`, `PrimeData.cuspTranslationOrbitWidth_P`, `PrimeData.cuspTranslationOrbitWidth_Q`, `PrimeData.galActCusp_P`, `PrimeData.galActCusp_Q_shift`, `PrimeData.galActCusp_Q_transitive` (+ `erratum1_not_cuspsX1p_fixed_pm_y_conjugate`) | `Cusps.lean`, `Errata.lean` |
| **Proposition 6** (`main.tex:555-563`) | `siegelFunction_neg`, `siegelFunction_add_int`, `siegelFunction_smul_SL2Z` | `SiegelUnits.lean` |
| **Proposition 7** (`main.tex:569-575`) | `ordga` | `SiegelUnits.lean` |
| **Theorem 8** (`main.tex:579-593`; sharp `N = 1 ∨ IsPrimePow N` in `KLthm_iff`, prime $p \ge 5$ verbatim, composite $N = 35$ counterexample) | `KLthm_forward`, `KLthm_iff`, `KLthm_forward_Xp`, `KLthm_iff_Xp`, `exists_siegelProd_eq_of_isModularUnit_X1` (+ `KL35.klCounterexample_isModularUnit`, `erratum5_not_KLthm_thirtyfive`, `erratum5_not_KLthm_literal`) | `SiegelUnits.lean`, `KubertLangCounterexample35.lean`, `Errata.lean` |
| **Proposition 9** (`main.tex:606-711`) | `PrimeData.X1pcongs`, `PrimeData.exists_ef_eq_of_mem_F_p` | `SiegelUnits.lean`, `Basis.lean` |
| **Lemma 10** (`main.tex:633-637`) | `PrimeData.cosetG1pGp_exhaust`, `PrimeData.cosetG1pGp_disjoint` | `SiegelUnits.lean` |
| **Proposition 11** (`main.tex:645-652`) | `PrimeData.transFE` | `SiegelUnits.lean` |
| **Lemma 12** (Divisor of a Siegel product on $X_1(p)$, `main.tex:725-745`) | `PrimeData.coeff_div_siegelProd_X1` | `SiegelUnits.lean` |
| **Proposition 13** (Cusp orders of $\prod E_i^{e_i} F_i^{f_i}$ on $X_1(p)$, `main.tex:725-745`) | `PrimeData.ordsvansX1` | `SiegelUnits.lean` |
| **Theorem 14** (`main.tex:765-778`) | `PrimeData.cuspidalClassNumber_X1p`, `PrimeData.natCard_C_1_infty_eq_det` | `Basis.lean`, `InftyUnits.lean` |
| **Lemma 15** (`main.tex:794-802`) | `PrimeData.sum_bernA` | `DivisorMatrix.lean` |
| **Lemma 16** (repaired, `main.tex:804-933`) | `PrimeData.det_matN`, `PrimeData.det_J_eq_mul_det_matB`, `PrimeData.det_matA`, `PrimeData.det_matDiv_natAbs` (+ `erratum2_seven_det_matN_and_literal`, `erratum2_not_dets_literal_of_seven_le`) | `DivisorMatrix.lean`, `Errata.lean` |
| **Section 5 Relation & Corollary 17** (`main.tex:935-953`) | `PrimeData.prod_unitG_mul_unitH_eq`, `PrimeData.allGHModConst_injective`, `PrimeData.altbasis` (+ `erratum3_not_constDLiteral_divisible`) | `Basis.lean`, `Errata.lean` |
| **Corollary 18** ($C_1^\infty(p) = C_1^\mathbb{Q}(p)$, `main.tex:1050-1085`) | `PrimeData.C_1_infty_equiv_C_1_Q`, `PrimeData.bijective_C_1_infty_to_C_1_Q`, `PrimeData.c1inf_subgroups_eq` | `SubgroupsGalois.lean` |
| **Proposition 19** ($C_1^\mathbb{Q}(p) = C_1(p)(\mathbb{Q})$, `main.tex:1050-1085`) | `PrimeData.bijective_C_1_Q_to_C_1_rat`, `PrimeData.C_1_Q_equiv_C_1_rat`, `PrimeData.C_1_infty_equiv_C_1_rat`, `PrimeData.c1inf_subgroups_eq` | `SubgroupsGalois.lean` |
| **Section 7 Tables 1–2 & Explicit Generators** (`main.tex:1089-1248`) | `natCard_C_1_five`, `C_1_five_equiv`, `C_1_rat_five_equiv`, `natCard_C_1_seven`, `C_1_seven_equiv`, `C_1_rat_seven_equiv`, `C_1_eleven_equiv`, `C_1_eleven_equiv_one`, `C_1_rat_eleven_equiv_one`, `C_1_thirteen_equiv`, `C_1_thirteen_equiv_gens`, `C_1_rat_thirteen_equiv_one`, `C_1_seventeen_equiv`, `C_1_seventeen_equiv_gens`, `C_1_rat_seventeen_equiv_one`, `C_1_nineteen_equiv`, `C_1_nineteen_equiv_gens`, `C_1_rat_nineteen_equiv_one` | `ComputationalExamples.lean` |
| **Propositions 20–22 & $M^{-1}$** (`main.tex:1285-1368`) | `prop_evals`, `prop_diagbl_mulVec`, `prop_diagbl_basis_apply`, `PrimeData.inv_matM` | `CuspidalOrders.lean`, `DivisorMatrix.lean` |
| **Proposition 23** (`main.tex:1370-1379`) | `PrimeData.X1pcongs2` | `CuspidalOrders.lean` |
| **Propositions 24–25 (Section 8.2)** (Order of $[P_0 - P_{n-1}]$, `main.tex:1390-1409`) | `PrimeData.isLeast_addOrderOf_C_1_infty`, `PrimeData.addOrderOf_divisorDPrime_eq` | `CuspidalOrders.lean` |
| **Lemma 26, Corollary 27 & Proposition 28 (Section 8.3)** (Basis conversion, general cuspidal order & repaired order of $[P_0 - Q_0]$, `main.tex:1415-1496`) | `PrimeData.prod_siegelEF_eq_prod_GH`, `PrimeData.isLeast_addOrderOf_C_1`, `PrimeData.matBl_mulVec_expP0Q0`, `PrimeData.addOrderOf_divisorD_eq` (+ `erratum4_not_order_P0_sub_Q0_literal_exponents`) | `CuspidalOrders.lean`, `Errata.lean` |
