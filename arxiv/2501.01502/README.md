# Block Components of Generalized Quaternion Group Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nadja Willenborg, *"Block components of generalized quaternion group codes"* (`arXiv:2501.01502v1`).

## Formalization Notes

The notes below record six mathematical discrepancies identified in the compiled LaTeX source (`CBCrypto_the_really_current_filenew.tex`) of Nadja Willenborg, *"Block components of generalized quaternion group codes"* (`arXiv:2501.01502v1`), together with compiling Lean 4 counterexamples on genuine group algebras and amended theorems in [`Papers/arxiv_2501_01502/Errata.lean`](Papers/arxiv_2501_01502/Errata.lean).

---

### 1. Generating Idempotent Formula in Equation `(1.1)`

- **Source location**: `arXiv:2501.01502v1`, Section 1, Equation (1.1) (`CBCrypto_the_really_current_filenew.tex`, line 237).
- **Note**: For a monic divisor $g(x) \mid x^{2n} - 1$ over $\mathbb{F}_q$ with $\gcd(4n, q) = 1$, Equation (1.1) defines the generating idempotent of $((x^{2n} - 1)/g(x)) \subseteq \mathbb{F}_q[x]/(x^{2n} - 1)$ as
  $$e_g(x) = -\frac{[(g(x)^*)']^*}{2n} \cdot \frac{x^{2n} - 1}{g(x)},$$
  where $h^*(x) = h(0)^{-1} x^{\deg h} h(x^{-1})$ is the monic reciprocal polynomial (defined on line 246 for polynomials with $h(0) \neq 0$).
  1. For $n = 1$, $q = 3$ ($\gcd(4, 3) = 1$), and $g(x) = x - 1 \mid x^2 - 1$, we have $g^*(x) = x - 1$, $(g^*)'(x) = 1$, $[(g^*)']^*(x) = 1$, and $-\frac{1}{2} \equiv 1 \pmod 3$, so Equation (1.1) evaluates to $x + 1 \bmod (x^2 - 1)$, whose square is $(x + 1)^2 \equiv 2x + 2 \not\equiv x + 1 \pmod{x^2 - 1}$.
  2. For $n = 2$, $q = 5$ ($\gcd(8, 5) = 1$), and $g(x) = x^2 + 1 \mid x^4 - 1$, we have $g^*(x) = x^2 + 1$ and $(g^*)'(x) = 2x$, whose constant term $(g^*)'(0) = 0$ vanishes (so $[(g^*)']^*$ is outside the domain $h(0) \neq 0$, and the totalized reciprocal yields $0$, generating the zero ideal rather than $((x^4 - 1)/(x^2 + 1))$).
- **Lean counterexamples**:
  - `Papers.arxiv_2501_01502.erratum1_not_idempotent_zmod3` in [`Errata.lean`](Papers/arxiv_2501_01502/Errata.lean)
  - `Papers.arxiv_2501_01502.erratum1_degenerate_zmod5` in [`Errata.lean`](Papers/arxiv_2501_01502/Errata.lean)
- **Amended formalization**: `Papers.arxiv_2501_01502.genIdem` in [`Defs.lean`](Papers/arxiv_2501_01502/Defs.lean) uses the standard derivative formula
  $$e_g(x) = \frac{x g'(x)}{m} \cdot \frac{x^m - 1}{g(x)} \bmod (x^m - 1),$$
  proved idempotent in `Papers.arxiv_2501_01502.genIdem_isIdempotentElem` and shown to generate $((x^m - 1)/g(x))$ in `Papers.arxiv_2501_01502.ideal_span_genIdem` (re-exported via `Papers.arxiv_2501_01502.erratum1_repaired`).

---

### 2. Linear $B$-Blocks $B_i$ for $1 \le i \le \mu(n)$ When $q \equiv 3 \pmod 4$

- **Source location**: `arXiv:2501.01502v1`, Section 1, display for $B_i$ (`CBCrypto_the_really_current_filenew.tex`, line 320).
- **Note**: Line 320 sets $B_i = \mathbb{F}_q \oplus \mathbb{F}_q$ for all $1 \le i \le \mu(n)$. When $n$ is odd ($\mu(n) = 1$, $g_1(x) = x + 1$) and $q \equiv 3 \pmod 4$, $-1$ is not a square in $\mathbb{F}_q$, so the polynomial $y^2 + 1$ is irreducible over $\mathbb{F}_q$ and the Wedderburn component $B_1 \simeq \mathbb{F}_q[Q_{4n}] e_{g_1}(x)$ is isomorphic to the quadratic extension field $\mathbb{F}_q[y]/(y^2 + 1)$ of order $q^2$, which admits no ring homomorphism (and hence no $\mathbb{F}_q$-algebra isomorphism) to $\mathbb{F}_q \oplus \mathbb{F}_q$. (In Section 2, lines 386–391, Theorem 2.1 `(iv)` implicitly treats $B_i$ as a field when $q \equiv 3 \pmod 4$ by listing only the two possibilities $C'_i \in \{0, B_i\}$.)
- **Lean counterexamples**:
  - `Papers.arxiv_2501_01502.erratum2_no_ringHom_to_prod` in [`Errata.lean`](Papers/arxiv_2501_01502/Errata.lean)
  - `Papers.arxiv_2501_01502.erratum2_counterexample_zmod7_three` in [`Errata.lean`](Papers/arxiv_2501_01502/Errata.lean) (instantiated on $\mathbb{F}_7[Q_{12}]$, $n = 3$, $q = 7$)
- **Amended formalization**: `Papers.arxiv_2501_01502.BlockAlgB` in [`CyclotomicSplit.lean`](Papers/arxiv_2501_01502/CyclotomicSplit.lean) defines $B_i$ as $\mathbb{F}_q \times \mathbb{F}_q$ when $-1 \in (\mathbb{F}_q^\times)^2$ and as `Papers.arxiv_2501_01502.QuadNegOneField F` ($\mathbb{F}_q[y]/(y^2 + 1)$) when $-1 \notin (\mathbb{F}_q^\times)^2$, equipped with the canonical $\mathbb{F}_q$-algebra isomorphism `Papers.arxiv_2501_01502.blockAlgBEquivQuad` (re-exported via `Papers.arxiv_2501_01502.erratum2_repaired`) and full Wedderburn isomorphism `Papers.arxiv_2501_01502.wedderburnEquiv`.

---

### 3. Signs and Missing Idempotent Factors in the Partition of Unity and Theorem 2.1 `(iv)`–`(v)`

- **Source location**: `arXiv:2501.01502v1`, Section 2, Theorem 2.1 `(iv)`–`(v)` and proof (`CBCrypto_the_really_current_filenew.tex`, lines 377–397 and 412).
- **Note**:
  1. Line 412 writes the partition of unity in $\mathbb{F}_q[Q_{4n}]$ with minus signs before the $g_i$ and $g_i^*$ sums:
     $$\sum_{j=1}^r e_{f_j} + \sum_{j=r+1}^{r+s} (e_{f_j} + e_{f_j^*}) - \sum_{i=1}^t e_{g_i} - \sum_{i=t+1}^{t+k} (e_{g_i} + e_{g_i^*}) = 1.$$
     Because the primitive central idempotents of $\mathbb{F}_q[Q_{4n}]$ are mutually orthogonal and sum to $1$, the signs before both sums must be $+$; the alternating combination equals $1 - 2\bigl(\sum_{i=1}^t e_{g_i} + \sum_{i=t+1}^{t+k}(e_{g_i} + e_{g_i^*})\bigr) \neq 1$ whenever $t + k \ge 1$.
  2. Propagating those minus signs, Theorem 2.1 `(iv)` (lines 383 and 390) and `(v)` (line 396) state $C'_i = B_i$ if $\psi_i = -e_{g_i}(x)$. Since $\psi_i = \lambda e_{g_i}(x)$ and $e_{g_i}(x)^2 = e_{g_i}(x)$, the full-block condition is $\psi_i = +e_{g_i}(x)$ (for $\lambda = 1$ in $\mathbb{F}_5[Q_4]$, $C'_1 = B_1$ while $\psi_1 = e_{g_1}(x) \neq -e_{g_1}(x)$).
  3. In Theorem 2.1 `(iv)` for $q \equiv 1 \pmod 4$ (lines 380–381), the conditions for $J_i(1, 0)$ and $J_i(0, 1)$ are written as $\psi_i = -\bigl(\frac{e_{g_i}(x) \mp \sqrt{-1}\, y}{2}\bigr)$, omitting the factor $e_{g_i}(x)$ multiplying $y$ (as well as having an overall minus sign). Without multiplying $y$ by $e_{g_i}(x)$, the element $-\bigl(\frac{e_{g_i}(x) \mp \sqrt{-1}\, y}{2}\bigr)$ is not idempotent and has nonzero projections in the $A_j$-blocks ($\tau_j \neq 0$), whereas every $\psi_i = \lambda e_{g_i}(x)$ satisfies $\tau_j(\psi_i) = 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2501_01502.erratum3_sign_counterexample_zmod5_one` in [`Errata.lean`](Papers/arxiv_2501_01502/Errata.lean)
  - `Papers.arxiv_2501_01502.erratum3_missing_idem_factor_zmod5_one` in [`Errata.lean`](Papers/arxiv_2501_01502/Errata.lean)
- **Amended formalization**: `Papers.arxiv_2501_01502.sum_idem_eq_one` in [`GroupAlgebra.lean`](Papers/arxiv_2501_01502/GroupAlgebra.lean) proves the $+$ partition of unity; `Papers.arxiv_2501_01502.main_theorem_part4_of_isSquare`, `Papers.arxiv_2501_01502.main_theorem_part4_of_not_isSquare`, and `Papers.arxiv_2501_01502.main_theorem_part5` in [`MainTheorem.lean`](Papers/arxiv_2501_01502/MainTheorem.lean) give the exact conditions $\psi_i = \frac{1 \mp \sqrt{-1}\, y}{2}\, e_{g_i}(x)$ and $\psi_i = +e_{g_i}(x)$ (re-exported via `Papers.arxiv_2501_01502.erratum3_repaired`).

---

### 4. Rank-1 Idempotent Blocks in Theorem 2.1 `(ii)` and `(v)`

- **Source location**: `arXiv:2501.01502v1`, Section 2, Theorem 2.1 `(ii)` and `(v)` (`CBCrypto_the_really_current_filenew.tex`, lines 363–367 and 393–397).
- **Note**: For $\delta(n) + 1 \le j \le r$ (self-reciprocal factors $f_j$ of degree $\ge 2$) and $\mu(n) + 1 \le i \le t$ (self-reciprocal factors $g_i$ of degree $\ge 2$), the Wedderburn components $A_j \simeq \mathrm{Mat}_2(F_j)$ and $B_i \simeq \mathrm{Mat}_2(L_i)$ are $2 \times 2$ matrix algebras over $F_j$ and $L_i$, respectively. Theorem 2.1 `(ii)` and `(v)` list only $C_j \in \{0, A_j\}$ and $C'_i \in \{0, B_i\}$, omitting all rank-$1$ idempotents in $\mathrm{Mat}_2(F_j)$ and $\mathrm{Mat}_2(L_i)$, for which $\det \tau_j(\lambda) = 0$ (resp. $\det \eta_i(\lambda) = 0$) and $C_j$ (resp. $C'_i$) is a $2$-dimensional proper nonzero left ideal $I_j(b_j, -a_j)$ or $I_j(d_j, -c_j)$ (resp. $J_i(b'_i, -a'_i)$ or $J_i(d'_i, -c'_i)$). For example, in $\mathbb{F}_5[Q_{12}]$ ($n = 3$, $q = 5$, $\delta(3) = \mu(3) = 1$), $x^3 - 1 = (x - 1)(x^2 + x + 1)$ and $x^3 + 1 = (x + 1)(x^2 - x + 1)$ give $r = t = 2$, and lifting $\mathrm{diag}(1, 0)$ yields idempotents $\lambda_A, \lambda_B \in \mathbb{F}_5[Q_{12}]$ with $C_2 \notin \{0, A_2\}$ and $C'_2 \notin \{0, B_2\}$.
- **Lean counterexample**: `Papers.arxiv_2501_01502.erratum4_rank1_counterexample_zmod5_three` in [`Errata.lean`](Papers/arxiv_2501_01502/Errata.lean).
- **Amended formalization**: `Papers.arxiv_2501_01502.main_theorem_part2` and `Papers.arxiv_2501_01502.main_theorem_part5` in [`MainTheorem.lean`](Papers/arxiv_2501_01502/MainTheorem.lean) classify all rank-$0$, rank-$1$, and rank-$2$ idempotent components for $\delta(n) + 1 \le j \le r$ and $\mu(n) + 1 \le i \le t$ (re-exported via `Papers.arxiv_2501_01502.erratum4_repaired`).

---

### 5. Determinant Condition, Matrix Entry Sign, and Reciprocal Index in Theorem 2.1 `(iii)` and `(vi)`

- **Source location**: `arXiv:2501.01502v1`, Section 2, Theorem 2.1 `(iii)`, `(vi)`, proof lines 434–437, and Remark 2.2 (`CBCrypto_the_really_current_filenew.tex`, lines 368–376, 398–407, 434–437, 449).
- **Note**: Three distinct issues affect the non-self-reciprocal pair cases $r + 1 \le j \le r + s$ and $t + 1 \le i \le t + k$:
  1. **Missing $\det = 0$ condition in the first branch**: Lines 371 and 402 state $C_j = I_j(\tilde{v}_j(\alpha_j^{-1}), -u_j(\alpha_j))$ whenever $(\tilde{v}_j(\alpha_j^{-1}), u_j(\alpha_j)) \neq (0, 0)$ (and analogously for $C'_i$). However, for $\lambda = 1$ (where $C_j = A_j$ and $C'_i = B_i$), we have $v_j = \tilde{v}_j = 0$ and $u_j(\alpha_j) = \tilde{u}_j(\alpha_j^{-1}) = 1$ (and $u_i(\beta_i) = \tilde{u}_i(\beta_i^{-1}) = 1$), so $(\tilde{v}_i(\beta_i^{-1}), u_i(\beta_i)) = (0, 1) \neq (0, 0)$ while $\det \eta_i(\lambda) = 1 \neq 0$ and $C'_i = B_i \neq J_i(0, -1)$. The first branch requires $\det \tau_j(\lambda) = 0$ (resp. $\det \eta_i(\lambda) = 0$).
  2. **Sign discrepancy on the $(0, 1)$-entry of $\lambda'_i$ in `(vi)`**: Under the homomorphism $\eta_i(y) = \bigl(\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\bigr)$ (corresponding to $y^2 = x^n = -1$ at roots of $x^n + 1$), multiplying $\bigl(\begin{smallmatrix} \tilde{u}_i(\beta_i) & 0 \\ 0 & \tilde{u}_i(\beta_i^{-1}) \end{smallmatrix}\bigr) + \bigl(\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\bigr)\bigl(\begin{smallmatrix} \tilde{v}_i(\beta_i) & 0 \\ 0 & \tilde{v}_i(\beta_i^{-1}) \end{smallmatrix}\bigr)$ on the right by $\bigl(\begin{smallmatrix} 0 & 0 \\ 0 & 1 \end{smallmatrix}\bigr)$ yields $\bigl(\begin{smallmatrix} 0 & -\tilde{v}_i(\beta_i^{-1}) \\ 0 & \tilde{u}_i(\beta_i^{-1}) \end{smallmatrix}\bigr)$, so
     $$\lambda'_i = \begin{pmatrix} u_i(\beta_i) & -\tilde{v}_i(\beta_i^{-1}) \\ v_i(\beta_i) & \tilde{u}_i(\beta_i^{-1}) \end{pmatrix}$$
     rather than $+\tilde{v}_i(\beta_i^{-1})$ in the $(0, 1)$-entry (line 435). Consequently, when $\det \lambda'_i = u_i(\beta_i)\tilde{u}_i(\beta_i^{-1}) + \tilde{v}_i(\beta_i^{-1})v_i(\beta_i) = 0$ and $(\tilde{v}_i(\beta_i^{-1}), u_i(\beta_i)) \neq (0, 0)$, the first row $(u_i(\beta_i), -\tilde{v}_i(\beta_i^{-1}))$ generates the left ideal $J_i(\tilde{v}_i(\beta_i^{-1}), +u_i(\beta_i))$, which differs from $J_i(\tilde{v}_i(\beta_i^{-1}), -u_i(\beta_i))$ whenever both $u_i(\beta_i) \neq 0$ and $\tilde{v}_i(\beta_i^{-1}) \neq 0$.
  3. **Reciprocal index in the fourth branch**: Lines 374 and 405 write $u_j(x) = e_{f_j}(x) \wedge \tilde{u}_j(x) = e_{f_j}(x)$ and $u_i(x) = e_{g_i}(x) \wedge \tilde{u}_i(x) = e_{g_i}(x)$ (and Remark 2.2 on line 449 writes $e_{\tilde{f}_j}(x), e_{\tilde{g}_i}(x)$); since $f_j \neq f_j^*$ and $g_i \neq g_i^*$, the full-block condition requires $\tilde{\phi}_j = e_{f_j^*}(x)$ and $\tilde{\psi}_i = e_{g_i^*}(x)$.
- **Lean counterexamples**:
  - `Papers.arxiv_2501_01502.erratum5_det_and_typo_counterexample_zmod5_two` in [`Errata.lean`](Papers/arxiv_2501_01502/Errata.lean)
  - `Papers.arxiv_2501_01502.erratum5_eta_sign_counterexample_zmod5_two` in [`Errata.lean`](Papers/arxiv_2501_01502/Errata.lean)
- **Amended formalization**: `Papers.arxiv_2501_01502.main_theorem_part3`, `Papers.arxiv_2501_01502.main_theorem_part6`, `Papers.arxiv_2501_01502.full_blockA_iff_pair_eq_idem`, and `Papers.arxiv_2501_01502.full_blockB_iff_pair_eq_idem` in [`MainTheorem.lean`](Papers/arxiv_2501_01502/MainTheorem.lean) (re-exported via `Papers.arxiv_2501_01502.erratum5_repaired`).

---

### 6. Reciprocal $\hat{g}_i^*$ Divisibility Predicate in Lemma 3.1 Item 4

- **Source location**: `arXiv:2501.01502v1`, Section 3, Lemma 3.1 item 4 (`CBCrypto_the_really_current_filenew.tex`, lines 491–492).
- **Note**: For $\hat{t} + 1 \le i \le \hat{t} + \hat{k}$ (the non-self-reciprocal $\hat{g}$-pair factors $\hat{g}_i \neq \hat{g}_i^*$ of $\hat{x}^{2n/\ell} - 1$), the first display of Lemma 3.1 item 4 expands $\hat{e}_{\hat{g}_i}(x^\ell)$ as a sum over $f_j, f_j^*, g_j, g_j^*$ dividing $\hat{g}_i(x^\ell)$, while the second display (lines 491–492) writes
  $$\hat{e}_{\hat{g}_i^*}(x^\ell) = \sum_{\substack{j = r + 1 \\ f_j \mid \hat{g}_i^*(x^\ell)}}^{r + s} e_{f_j^*}(x) + \sum_{\substack{j = r + 1 \\ f_j^* \mid \hat{g}_i^*(x^\ell)}}^{r + s} e_{f_j}(x) + \sum_{\substack{j = t + 1 \\ g_j \mid \hat{g}_i^*(x^\ell)}}^{t + k} e_{g_j^*}(x) + \sum_{\substack{j = t + 1 \\ g_j^* \mid \hat{g}_i^*(x^\ell)}}^{t + k} e_{g_j}(x).$$
  Because $h(x) \mid \hat{g}_i^*(x^\ell) \iff h^*(x) \mid \hat{g}_i(x^\ell)$, simultaneously swapping $e_{f_j} \leftrightarrow e_{f_j^*}$ and $e_{g_j} \leftrightarrow e_{g_j^*}$ while also replacing $\hat{g}_i(x^\ell)$ by $\hat{g}_i^*(x^\ell)$ in the divisibility conditions cancels out the reciprocal involution and evaluates back to $\hat{e}_{\hat{g}_i}(x^\ell) \neq \hat{e}_{\hat{g}_i^*}(x^\ell)$ (contrast Lemma 3.1 item 2 on lines 470–479, which keeps $\hat{f}_j(x^\ell)$ in the divisibility conditions when swapping $e \leftrightarrow e^*$). For example, over $\mathbb{F}_5$ with $n = 2$ and $\ell = 1$ ($\mathbb{F}_5[Q_8]$, $\gcd(8, 5) = 1$), $x^2 + 1 = (x - 2)(x - 3)$ has $\hat{t} = 0$, $\hat{k} = 1$, and $\hat{g}_1 \neq \hat{g}_1^*$, so $\hat{e}_{\hat{g}_1^*}(x) = e_{g_1^*}(x) \neq e_{g_1}(x)$.
- **Lean counterexample**: `Papers.arxiv_2501_01502.erratum6_lem_idem_g_pair_counterexample_zmod5_two` in [`Errata.lean`](Papers/arxiv_2501_01502/Errata.lean).
- **Amended formalization**: `Papers.arxiv_2501_01502.lem_idem_g_pair` in [`InducedCodes.lean`](Papers/arxiv_2501_01502/InducedCodes.lean) tests divisibility against $\hat{g}_i(x^\ell)$ when summing the reciprocal idempotents (re-exported via `Papers.arxiv_2501_01502.erratum6_repaired`).

## Source & Attribution

- **Title**: *Block components of generalized quaternion group codes*
- **Author / Creator**: Nadja Willenborg (University of St. Gallen, Switzerland)
- **Source Preprint**: https://arxiv.org/abs/2501.01502 (`arXiv:2501.01502v1`; arXiv cs.IT, submitted 2025-01-02)
- **Copyright**: Copyright © 2025 Nadja Willenborg (retained under CC BY 4.0)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode#s5).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2501_01502.lean` and `Papers/arxiv_2501_01502/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2501.01502v1` (with mathematical corrections to six source formulas documented in `## Formalization Notes`).
- **Non-Endorsement**: No endorsement by or affiliation with the original author or copyright holder is implied.

## Overview & Scope

Let $\mathbb{F}_q$ be a finite field of characteristic coprime to $4n$ ($n \ge 1$), and let
$$Q_{4n} = \langle x, y \mid x^{2n} = 1,\; y^2 = x^n,\; y x y^{-1} = x^{-1} \rangle$$
be the generalized quaternion group of order $4n$. By Maschke's theorem, the group algebra $\mathbb{F}_q[Q_{4n}]$ is semisimple and decomposes via the Wedderburn isomorphism
$$\rho : \mathbb{F}_q[Q_{4n}] \xrightarrow{\;\sim\;} \left(\bigoplus_{j=1}^{r+s} A_j\right) \oplus \left(\bigoplus_{i=1}^{t+k} B_i\right)$$
into simple matrix algebras over extension fields and $2$-dimensional commutative or quadratic field blocks determined by the reciprocal factorization of $X^n - 1$ and $X^n + 1$ over $\mathbb{F}_q$. Every left ideal (code) $C \subseteq \mathbb{F}_q[Q_{4n}]$ is generated by an idempotent $\lambda \in \mathbb{F}_q[Q_{4n}]$ and decomposes as $C \cong \bigoplus_{j=1}^{r+s} C_j \oplus \bigoplus_{i=1}^{t+k} C'_i$.

This formalization covers all definitions, lemmas, theorems, and remarks from Sections 1–3 of `arXiv:2501.01502v1` in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Preliminaries & Wedderburn Decomposition)**: parity counts $\delta(n), \mu(n)$, reciprocal polynomials $g^*$ and self-reciprocity, cyclic quotient algebras $F[X]/(X^m - 1)$ and generating idempotents $e_g(x)$, constructive reciprocal cyclotomic splitting of $X^n - 1$ and $X^n + 1$, extension fields $F_j, L_i$, Wedderburn components $A_j, B_i$, canonical left ideals $I_j(x, y)$ and $J_i(x, y)$, component homomorphisms $\tau_j$ and $\eta_i$, and the full Wedderburn algebra isomorphism $\rho$.
- **Section 2 (Main Result — Theorem 2.1 & Remark 2.2)**: existence of an idempotent generator $\lambda \in \mathbb{F}_q[Q_{4n}]$ for every left ideal $C \subseteq \mathbb{F}_q[Q_{4n}]$, block decomposition $C \simeq_F \bigoplus_j C_j \oplus \bigoplus_i C'_i$, and case-by-case determination of $C_j$ and $C'_i$ from $\phi_j = \lambda e_{f_j}(x)$, $\tilde{\phi}_j = \lambda e_{f_j^*}(x)$, $\psi_i = \lambda e_{g_i}(x)$, and $\tilde{\psi}_i = \lambda e_{g_i^*}(x)$.
- **Section 3 (Application to Induced Codes — Lemma 3.1 & Theorem 3.2)**: injectivity of the cyclic subgroup embedding $\Omega : F[\hat{x}]/(\hat{x}^{2n/\ell} - 1) \hookrightarrow F[Q_{4n}]$ ($\hat{x} \mapsto x^\ell$ for $\ell \mid 2n$), compatibility with generating idempotents, expansion of $\hat{e}_{\hat{f}_j}(x^\ell), \hat{e}_{\hat{f}_j^*}(x^\ell), \hat{e}_{\hat{g}_i}(x^\ell), \hat{e}_{\hat{g}_i^*}(x^\ell)$, and block decomposition of cyclic-induced codes $C = F[Q_{4n}]\Omega(\hat{C}_h)$.

### Upfront Disclosure of Repaired Source Formulas

Six statements/formulas in `arXiv:2501.01502v1` require mathematical corrections so that the results hold across all parameter regimes (`n` odd/even, $q \equiv 1$ vs. $3 \pmod 4$, rank-1 matrix idempotents, and reciprocal $g$-pair idempotent expansions). Each discrepancy is documented in `## Formalization Notes` with compiling counterexamples on genuine group algebras and amended theorems in [`Papers/arxiv_2501_01502/Errata.lean`](Papers/arxiv_2501_01502/Errata.lean):

1. **Generating idempotent formula** (Section 1, Eq. `(1.1)`): `Papers.arxiv_2501_01502.genIdem` uses $e_g(x) = \frac{x g'(x)}{m} \cdot \frac{x^m - 1}{g(x)} \bmod (x^m - 1)$ rather than $-\frac{[(g(x)^*)']^*}{2n} \cdot \frac{x^{2n}-1}{g(x)}$.
2. **Inert linear $B$-blocks** (Section 1, line 320): for $1 \le i \le \mu(n)$ when $n$ is odd and $q \equiv 3 \pmod 4$, `Papers.arxiv_2501_01502.BlockAlgB` models $B_i \simeq \mathbb{F}_q[y]/(y^2 + 1)$ (`Papers.arxiv_2501_01502.QuadNegOneField`) rather than $\mathbb{F}_q \oplus \mathbb{F}_q$.
3. **Partition-of-unity and Theorem 2.1 `(iv)`–`(v)` signs and idempotent factors** (Section 2, lines 377–397 and 412): `Papers.arxiv_2501_01502.sum_idem_eq_one` uses $+$ signs before the $g_i$ and $g_i^*$ sums, and `Papers.arxiv_2501_01502.main_theorem_part4_of_isSquare` / `main_theorem_part4_of_not_isSquare` / `main_theorem_part5` use $\psi_i = +e_{g_i}(x)$ and $\frac{1 \mp \sqrt{-1}\, y}{2} e_{g_i}(x)$.
4. **Rank-1 idempotents in Theorem 2.1 `(ii)` and `(v)`** (Section 2, lines 363–367 and 393–397): `Papers.arxiv_2501_01502.main_theorem_part2` and `Papers.arxiv_2501_01502.main_theorem_part5` include the rank-1 left-ideal cases $I_j(b_j, -a_j)$ / $I_j(d_j, -c_j)$ and $J_i(b'_i, -a'_i)$ / $J_i(d'_i, -c'_i)$ when $\det = 0$ and $\phi_j \notin \{0, e_{f_j}(x)\}$ (resp. $\psi_i \notin \{0, e_{g_i}(x)\}$).
5. **Determinant-zero guard, $(0, 1)$-entry sign, and reciprocal index in Theorem 2.1 `(iii)` and `(vi)`** (Section 2, lines 368–376, 398–407, 434–437): `Papers.arxiv_2501_01502.main_theorem_part3` and `Papers.arxiv_2501_01502.main_theorem_part6` require $\det = 0$ in the first branch, use $J_i(\tilde{v}_i(\beta_i^{-1}), +u_i(\beta_i))$ in `(vi)` under $\eta_i(y) = \bigl(\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\bigr)$, and require $\tilde{u}_j(x) = e_{f_j^*}(x)$ and $\tilde{u}_i(x) = e_{g_i^*}(x)$ in the fourth branch.
6. **Reciprocal $\hat{g}_i^*$ divisibility predicate in Lemma 3.1 item 4** (Section 3, lines 491–492): the second conjunct of `Papers.arxiv_2501_01502.lem_idem_g_pair` tests divisibility against $\hat{g}_i(x^\ell)$ rather than $\hat{g}_i^*(x^\ell)$ when swapping $e_{f_j} \leftrightarrow e_{f_j^*}$ and $e_{g_j} \leftrightarrow e_{g_j^*}$.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2501_01502.*`) |
|---|---|---|
| Root export | [`Papers/arxiv_2501_01502.lean`](Papers/arxiv_2501_01502/) | Re-exports all modules below |
| Sec. 1: $\delta(n), \mu(n)$, reciprocals $g^*$, $F[X]/(X^m - 1)$, $e_g(x)$ | [`Defs.lean`](Papers/arxiv_2501_01502/Defs.lean) | `delta`, `mu`, `reciprocal`, `IsSelfReciprocal`, `CyclicQuotAlgebra`, `genIdem`, `genIdem_isIdempotentElem`, `ideal_span_genIdem`, `genIdem_mul`, `cyclicRevHom` |
| Sec. 1: Cyclotomic splitting, fields $F_j, L_i$, blocks $A_j, B_i$, ideals $I_j, J_i$ | [`CyclotomicSplit.lean`](Papers/arxiv_2501_01502/CyclotomicSplit.lean) | `ReciprocalCyclotomicSplit`, `nonempty_reciprocalCyclotomicSplit`, `blockFieldF`, `blockFieldL`, `BlockAlgA`, `BlockAlgB`, `leftIdealI`, `leftIdealJ` |
| Sec. 1–2: $F[Q_{4n}]$, cyclotomic & central idempotents, partition of unity | [`GroupAlgebra.lean`](Papers/arxiv_2501_01502/GroupAlgebra.lean) | `QGroupAlg`, `qRot`, `qRef`, `idemF`, `idemFRec`, `idemG`, `idemGRec`, `blockIdemA`, `blockIdemB`, `sum_idem_eq_one` |
| Sec. 1: $2 \times 2$ block matrices & finite-field norm-$-1$ witnesses | [`BlockMatrices.lean`](Papers/arxiv_2501_01502/BlockMatrices.lean) | `unitOfDetNeZero`, `companionMat`, `swapMat`, `skewSwapMat`, `skewCompMat`, `diagMat`, `exists_norm_eq_neg_one_of_finite` |
| Sec. 1: Block homomorphisms $\tau_j : F[Q_{4n}] \to A_j$ | [`BlockHomA.lean`](Papers/arxiv_2501_01502/BlockHomA.lean) | `rootCoeffA`, `tauProdHom`, `tauMatSelfHom`, `tauMatPairHom` |
| Sec. 1: Block homomorphisms $\eta_i : F[Q_{4n}] \to B_i$ | [`BlockHomB.lean`](Papers/arxiv_2501_01502/BlockHomB.lean) | `sqrtNegOne`, `normNegOneWitness`, `etaProdHom`, `etaQuadHom`, `etaMatSelfHom`, `etaMatPairHom` |
| Sec. 1: Wedderburn isomorphism $\rho$ | [`Wedderburn.lean`](Papers/arxiv_2501_01502/Wedderburn.lean) | `wedderburnTau`, `wedderburnEta`, `wedderburnHom`, `wedderburnEquiv`, `wedderburnEquiv_symm_single_left`, `wedderburnEquiv_symm_single_right` |
| Sec. 2: Idempotent ideal spans in $F \times F$, fields, and $\mathrm{Mat}_2(K)$ | [`IdealSpan.lean`](Papers/arxiv_2501_01502/IdealSpan.lean) | `exists_idempotent_span_prod`, `exists_idempotent_span_field`, `exists_idempotent_span_mat2`, `ideal_span_idempotent_mat2`, `ideal_span_idempotent_prod_iff` |
| Sec. 2: Code decomposition, Theorem 2.1, Remark 2.2 | [`MainTheorem.lean`](Papers/arxiv_2501_01502/MainTheorem.lean) | `codeBlockA`, `codeBlockB`, `code_wedderburn_decomp`, `exists_idempotent_generator`, `main_theorem`, `main_theorem_part1` .. `main_theorem_part6`, `full_blockA_iff_pair_eq_idem`, `full_blockB_iff_pair_eq_idem` |
| Sec. 3: Embedding $\Omega$ & reciprocal splitting of $\hat{x}^m - 1$ | [`CyclicEmbed.lean`](Papers/arxiv_2501_01502/CyclicEmbed.lean) | `cyclicEmbedHom`, `cyclicEmbedHom_injective`, `cyclicEmbedHom_genIdem`, `cyclicToQAlg_genIdem_eq_sum`, `CyclicReciprocalSplit`, `nonempty_cyclicReciprocalSplit`, `CyclicReciprocalSplit.ofReciprocalCyclotomicSplit` |
| Sec. 3: Lemma 3.1 & Theorem 3.2 | [`InducedCodes.lean`](Papers/arxiv_2501_01502/InducedCodes.lean) | `lem_idem_f_self`, `lem_idem_f_pair`, `lem_idem_g_self`, `lem_idem_g_pair`, `inducedCyclicCode`, `inducedS1` .. `inducedS6`, `induced_code_theorem` |
| Sec. 1–3: Formalization notes counterexamples & amended statements | [`Errata.lean`](Papers/arxiv_2501_01502/Errata.lean) | `erratum1_not_idempotent_zmod3`, `erratum1_degenerate_zmod5`, `erratum2_counterexample_zmod7_three`, `erratum3_sign_counterexample_zmod5_one`, `erratum4_rank1_counterexample_zmod5_three`, `erratum5_det_and_typo_counterexample_zmod5_two`, `erratum5_eta_sign_counterexample_zmod5_two`, `erratum6_lem_idem_g_pair_counterexample_zmod5_two` |
