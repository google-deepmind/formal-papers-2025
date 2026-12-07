# The Structure and Degrees of Polynomials Computing Square Roots $\bmod p$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, and
corollaries of Foivos Chnaras and Noah Kupinsky, *"The Structure and Degrees of Polynomials
Computing Square Roots $\mod p$"* (`arXiv:2511.22881v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor boundary conditions and typographical slips identified while formalizing
Foivos Chnaras and Noah Kupinsky, *"The Structure and Degrees of Polynomials Computing Square
Roots $\mod p$"* (`arXiv:2511.22881v1`), together with compiling counterexamples on genuine
carriers (`ZMod p` and `(ZMod p)[X]`) and the corresponding sharp statements proved in Lean.

---

### 1. Singleton cosets ($q = 1$, Fermat primes) in Section 1 (`main.tex:51`), Theorem 3.1 (`th: minimal f_k that compute S_k`, `main.tex:329–366`), and Corollary 3.1 (`cor: min deg f for 3 mod 4`, `main.tex:418–424`)

- **Compiled source location (`arXiv:2511.22881v1`)**: `main.tex:51` (trivial lower bound
  $\frac{p - 1}{4} \le \deg f$), `main.tex:329–337` (Theorem 3.1 `th: minimal f_k that compute S_k`,
  proof at `main.tex:358–366`), and `main.tex:418–424` (Corollary 3.1
  `cor: min deg f for 3 mod 4`).
- **Observation**: In the proof of Theorem 3.1 (`main.tex:358`), the lower bound
  $2 \deg f = \deg(f^2 - X) \ge q$ explicitly assumes that $f$ is nonconstant. When $q \ge 3$ (since
  $q$ is odd), $|S_k| = q \ge 3$, so no constant polynomial can satisfy $c^2 = a$ on all $a \in S_k$,
  forcing $\deg f \ge 1$ and $\deg f \ge \frac{q + 1}{2}$. When $q = 1$ (so $p = 2^s + 1$ is a
  Fermat prime, e.g. $p = 3$ with $s = 1$, or $p = 5$ with $s = 2$), each coset $S_k = \{\zeta^k\}$
  is a singleton, so the constant polynomial $f(X) = \tau^k$ computes square roots on $S_k$ with
  $\deg f = 0 < 1 = \frac{q + 1}{2}$. In particular, at $p = 3 \equiv 3 \pmod 4$, $S = \{1\}$ and
  $f(X) = 1$ satisfies $\deg f = 0 < \frac{3 - 1}{4}$ and $\deg f = 0 < 1 = \frac{3 + 1}{4}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2511_22881.counterexample_minimalCosetPoly_q_eq_one_p3` and
    `Papers.arxiv_2511_22881.counterexample_three_mod_four_p3` (`TonelliShanks.lean`): at
    $p = 3$ ($s = 1, q = 1$), $f(X) = 1 \in \mathbb{F}_3[X]$ computes square roots on $S_0 = S = \{1\}$
    with `f.natDegree = 0 < (1 + 1) / 2`.
  - `Papers.arxiv_2511_22881.counterexample_minimalCosetPoly_q_eq_one_p5` (`TonelliShanks.lean`):
    at $p = 5 \equiv 1 \pmod 4$ ($s = 2, q = 1$), $f(X) = 1 \in \mathbb{F}_5[X]$ computes square
    roots on $S_0 = \{1\}$ with `f.natDegree = 0 < (1 + 1) / 2`.
- **Amended statements proved**:
  - `sub_one_le_four_mul_natDegree` (`Defs.lean`): $p - 1 \le 4 \cdot \deg f$ for all odd primes
    $p \ge 5$.
  - `minimalCosetPoly_natDegree_le_of_natDegree_pos` (for all $q$ when $\deg f > 0$) and
    `minimalCosetPoly_natDegree_le_of_three_le` (for all odd $q \ge 3$)
    (`TonelliShanks.lean`).
  - `natDegree_ge_add_one_div_four_of_seven_le` (for all primes $p \equiv 3 \pmod 4$ with
    $p \ge 7$) (`TonelliShanks.lean`).

---

### 2. Unsubtracted top-coefficient count in Corollary 1.1 (`main.tex:109–113`) vs. Corollary 6.1 (`main.tex:1510–1516`)

- **Compiled source location (`arXiv:2511.22881v1`)**: `main.tex:109–113` (Corollary 1.1 in
  Section 1.1) vs. `main.tex:1510–1527` (Corollary 6.1 at the end of Section 6.1).
- **Observation**: For $p - 1 = 2^s q$ with $q$ odd and $3 \nmid q$, Corollary 6.1
  (`main.tex:1510–1516`) states the count of canonical square-root polynomials of maximum degree
  $r - 1$ as
  $$\#\{f \in \mathcal{F} : \deg f = r - 1\} = 2^r - \frac{1}{p}\left(2^r + (p - 1)\Bigl(\frac{2}{p}\Bigr)\right),$$
  whereas the summary statement in Section 1.1 (Corollary 1.1, `main.tex:111–112`) omits the leading
  $2^r -$ and displays $\frac{1}{p}\bigl(2^r + (p - 1)\bigl(\frac{2}{p}\bigr)\bigr)$, which is
  $|V_{r, 4-p}|$, the number of canonical square-root polynomials whose top coefficient $c_{r - 1}$
  *vanishes* (i.e. $\deg f < r - 1$).
- **Lean counterexample**:
  - `Papers.arxiv_2511_22881.counterexample_intro_corollary_top_degree_p5`
    (`CountingSolutions.lean`): at $p = 5$ ($5 - 1 = 2^2 \cdot 1$, $3 \nmid 1$, $r = 2$), all four
    canonical square-root polynomials in `reducedSquareRootPolys 5` have degree $r - 1 = 1$, while
    $\frac{1}{5}\bigl(2^2 + 4 \cdot \bigl(\frac{2}{5}\bigr)\bigr) = 0 \ne 4$.
- **Amended statements proved**:
  - `card_reducedSquareRootPolys_coeff_eq_zero_rat` (`CountingSolutions.lean`) proves the unsubtracted
    formula for $\{f \in \mathrm{reducedSquareRootPolys}\ p : f.\mathrm{coeff}\ k = 0\}$, and
  - `card_reducedSquareRootPolys_natDegree_eq_sub_one` (`CountingSolutions.lean`) proves the
    subtracted formula $2^r - \frac{1}{p}\bigl(2^r + (p - 1)\bigl(\frac{2}{p}\bigr)\bigr)$ for
    $\{f \in \mathrm{reducedSquareRootPolys}\ p : f.\mathrm{natDegree} = r - 1\}$.

---

### 3. Exponent range $0 \le \frac{q + 1}{2} + d < q$ in Corollary 4.1 (`cor:fourier-F0`, `main.tex:574–587`)

- **Compiled source location (`arXiv:2511.22881v1`)**: `main.tex:574–587` (Corollary 4.1
  `cor:fourier-F0`, cf. `main.tex:602`).
- **Observation**: For the canonical representative $f_0 \in F_0$ of degree $< q$, the right-hand
  side $\frac{1}{q} \sum_{n=0}^{q-1} \varepsilon_n \zeta_q^{-nd}$ is periodic of period $q$ in
  $d \in \mathbb{Z}$, whereas the polynomial coefficient $[x^{(q+1)/2 + d}] f_0$ vanishes outside
  $0 \le \frac{q + 1}{2} + d \le q - 1$ (the range explicitly specified in the immediately
  following Theorem 4.2 at `main.tex:602`). For arbitrary $d \in \mathbb{Z}$, the Fourier sum
  equals $[x^{((q+1)/2 + d) \bmod q}] f_0$.
- **Lean counterexample**:
  - `Papers.arxiv_2511_22881.counterexample_coeff_add_shift_unreduced_p7`
    (`FourierInterpolation.lean`): at $p = 7$ ($s = 1, q = 3, \zeta_3 = 2$), for $\varepsilon =
    (1, 1, 1)$ we have $f_0(X) = X^2$, so at $d = 3$ ($k = 2 + 3 = 5 \ge q$), $[X^5] f_0 = 0$ while
    $\frac{1}{3} \sum_{n=0}^2 \zeta_3^{-3n} = 1 \ne 0$.
- **Amended statements proved**:
  - `coeff_add_shift_fourierSquareRootPoly_S0` (`FourierInterpolation.lean`): proves the exact
    unreduced coefficient identity for all $d \in \mathbb{Z}$ with $0 \le \frac{q + 1}{2} + d < q$.
  - `coeff_emod_add_shift_fourierSquareRootPoly_S0` (`FourierInterpolation.lean`): proves the
    modulo-$q$ exponent identity $[X^{((q+1)/2 + d) \bmod q}] f_0$ for all $d \in \mathbb{Z}$.

---

### 4. Parity and minimality of $M \mid D$ in Theorem 5.2 (`thm:orthogonality_criterion`, `main.tex:1097–1202`)

- **Compiled source location (`arXiv:2511.22881v1`)**: `main.tex:1097–1115` and proof lines
  `main.tex:1126–1200` (`thm:orthogonality_criterion`).
- **Observation**: Theorem 5.2 proves both directions between vanishing of $H_{r,k}(\varepsilon)$
  outside a single residue class of odd $k$ modulo $M \mid D$ ($D = r / d$) and alternating
  periodicity of $\varepsilon$. In the converse (`main.tex:1126–1200`), two boundary cases arise if
  $M$ is only assumed to divide $D$: (a) if $M$ is even (when $D$ is even), a single residue class
  of odd $k$ modulo $M$ can arise from an odd divisor of $M / 2$ even though $D$ is even (for
  example $M = 2$, where every odd $k$ already lies in $1 \bmod 2$); and (b) if $1 < M < D$ is a
  proper odd divisor without assuming minimality of $d$ (such as $d = a(\varepsilon)$), vanishing
  of the outer sum outside $k \equiv 0 \pmod M$ forces alternating periodicity of order $r / M > d$
  rather than of order $d$ ($M = D$).
- **Lean counterexamples**:
  - `Papers.arxiv_2511_22881.counterexample_orthogonality_criterion_even_modulus_p13`
    (`Orthogonality.lean`): at $p = 13$ ($r = 6, d = 1, D = 6, M = 6$), an alternating-periodic
    sign vector of order $2$ has $H_{6,k}$ supported on the single odd class $k \equiv 3 \pmod 6$,
    yet $D = 6$ is even.
  - `Papers.arxiv_2511_22881.counterexample_orthogonality_criterion_proper_divisor_p19`
    (`Orthogonality.lean`): at $p = 19$ ($r = 9, d = 1, D = 9, M = 3$), an alternating-periodic
    sign vector of order $3$ ($1$-periodic up to sign) has $H_{9,k}$ vanishing outside
    $k \equiv 0 \pmod 3$, with $M = 3 \ne 9 = D$.
- **Amended statements proved**:
  - `isAlternatingPeriodic_div_of_vanishing_outside_odd_class` (`Orthogonality.lean`): for any odd
    divisor $M \mid D$ with non-identically-zero $H_{r,k}(\varepsilon)$, vanishing outside one odd
    residue class modulo $M$ implies $\varepsilon$ is alternating periodic of order $r / M$.
  - `isAlternatingPeriodic_of_vanishing_outside_odd_class` and `orthogonality_criterion_iff`
    (`Orthogonality.lean`): exact equivalence for $M = D$ odd (and hence $M = D$ whenever
    $d = a(\varepsilon)$).

---

### 5. Exponent scaling $k / D$ in Definition 5.6 & Proposition 5.6 of Section 5.4 (`main.tex:1204–1220`)

- **Compiled source location (`arXiv:2511.22881v1`)**: `main.tex:1204–1214` (Definition 5.6 of
  reducing to a $(d, k)$ signed half sum) and `main.tex:1218–1220` (Proposition 5.6 that
  $H_{r,k}(\varepsilon)$ reduces to an $(a(\varepsilon), k)$ signed half sum).
- **Observation**: By Theorem 5.2 (`thm:orthogonality_criterion`, `main.tex:1097–1115`), for
  $\varepsilon \in E_r$ of alternating order $d = a(\varepsilon)$ with $D = r / d$ odd and a
  primitive $2r$-th root $\zeta$, $H_{r,k}^{(\zeta)}(\varepsilon)$ vanishes for odd
  $k \not\equiv 0 \pmod D$, and for $k = D m$ ($m$ odd) equals $D \sum_{y=0}^{d-1} \varepsilon_y \zeta^{y D m}
  = D H_{d, m}^{(\zeta^D)}(\varepsilon|_{[0, d)})$, which is a $(d, k / D)$-signed half sum with
  respect to the primitive $2d$-th root $\eta = \zeta^D$. Writing $H_{d, k}^{(\eta)}(\varepsilon')$
  with the unscaled index $k$ rather than $k / D$ fails whenever $\gcd(d, D) > 1$: for instance,
  when $3 \mid d$ and $3 \mid D$, any primitive $2d$-th root $\eta$ has $(\eta^3)^{2(d/3)} = 1$;
  at $d = D = 3$ ($r = 9$, $p = 19$), $\eta^3 = -1$ so $\eta^k = -1$ for all odd multiples
  $k \in \{3, 9, 15\}$, making $H_{3, k}^{(\eta)}(\varepsilon')$ independent of $k \in \{3, 9, 15\}$
  while $H_{9, k}^{(\zeta)}(\varepsilon)$ varies with $k$. In addition, minimality of $d \mid r$ in
  `main.tex:1205` requires $r / d$ to be odd (as guaranteed by Theorem 5.1): if $r / d = 2$ were
  allowed (when $r$ is even), every odd $k$ already lies in the single residue class
  $k \equiv 1 \pmod 2$.
- **Lean counterexample**:
  - `Papers.arxiv_2511_22881.counterexample_reducesToSignedHalfSumLiteral_p19`
    (`Orthogonality.lean`): at $p = 19$ ($r = 9$, $\zeta = 2$), the sign vector
    $\varepsilon = (-1, -1, -1, 1, 1, 1, -1, -1, -1) \in E_9$ has $a(\varepsilon) = 3$, yet no
    primitive $6$-th root $\eta \in \mathbb{F}_{19}^\times$, scalar $\beta \in \mathbb{F}_{19}^\times$,
    and $\varepsilon' \in E_3$ satisfy $H_{9, k}^{(2)}(\varepsilon) = \beta H_{3, k}^{(\eta)}(\varepsilon')$
    for $k \in \{3, 9, 15\}$.
- **Amended statement proved**:
  - `reducesToScaledSignedHalfSum_alternatingOrder` (`Orthogonality.lean`): for every odd prime $p$
    and every $\varepsilon \in E_r$, $a(\varepsilon)$ is the least positive divisor $d \mid r$ with
    $r / d$ odd such that $H_{r, k}^{(\zeta)}(\varepsilon)$ reduces to $\beta H_{d, k / (r / d)}^{(\eta)}(\varepsilon')$
    on a single residue class modulo $r / d$.

---

### 6. Reduction modulo $X^r - 1$ for $q = 1$ in Proposition 5.7 (`main.tex:1226–1297`)

- **Compiled source location (`arXiv:2511.22881v1`)**: `main.tex:1226–1236` (Proposition 5.7) and
  proof line `main.tex:1296`.
- **Observation**: The proof in `main.tex:1296` concludes equality between the canonical degree-$< r$
  polynomial $f_\varepsilon$ and the glued Tonelli–Shanks polynomial $f_{\mathrm{TS}}$ by stating
  that both have degree $< r$ and agree on $\mu_r$. By Corollary 3.2 (`cor: deg f_TS`),
  $\deg f_{\mathrm{TS}} \le r - \frac{q - 1}{2}$, which is strictly less than $r$ whenever
  $q \ge 3$. When $q = 1$ (e.g. $p = 5$ with $s = 2, r = 2$, or $p = 17$ with $s = 4, r = 8$),
  $r - \frac{q - 1}{2} = r$, and the unreduced gluing polynomial $f_{\mathrm{TS}}$ has degree $r$
  whenever its leading term $c_r X^r$ is nonzero (as also visible in Table 2 at `main.tex:1802`:
  `17 | 4 | 1 | { deg 7: 16, deg 8: 240 }`), whereas $f_\varepsilon = f_{\mathrm{TS}} \bmod (X^r - 1)$
  has degree $< r$.
- **Lean counterexample**:
  - `Papers.arxiv_2511_22881.counterexample_tonelliShanks_unreduced_q_eq_one_p5`
    (`AlternatingFamilies.lean`): at $p = 5$ ($s = 2, q = 1, r = 2, \gamma = 2$),
    `tonelliShanksPoly 2 1 2 (fun _ ↦ 1) = 4 * X ^ 2 + 2 * X` has degree $2 = r$, so it is congruent
    modulo $X^2 - 1$ (not equal in $\mathbb{F}_5[X]$) to its degree-$1$ Fourier representative
    $2 X + 4$.
- **Amended statements proved**:
  - `mem_tonelliShanksPolys_fourierSquareRootPoly_iff` (`AlternatingFamilies.lean`): exact equality
    in $\mathbb{F}_p[X]$ for all odd $q \ge 3$.
  - `exists_tonelliShanksPoly_mod_eq_iff_alternatingOrder` (`AlternatingFamilies.lean`): exact
    equivalence modulo $X^r - 1$ for all odd $q \ge 1$ (including $q = 1$).

---

### 7. Boundary case $M_k = 2$ ($p = 5$, or $k = 1, q = 1$) in Theorem A.2 (`main.tex:1931–1988`) and Equation (1.2) (`main.tex:66`)

- **Compiled source location (`arXiv:2511.22881v1`)**: `main.tex:64–67` (`eq: Kedlaya bounds`) and
  `main.tex:1931–1988` (Theorem A.2 in Appendix A.1, proof step `main.tex:1960` and `main.tex:1983`).
- **Observation**: For $p - 1 = 2^s q$ ($s \ge 2$, $q$ odd) and $1 \le k \le s - 1$, let
  $M_k = 2^k q$. In `main.tex:1960`, writing $f^2 - X = (X^{M_k} - 1) A$ and $B = X - A$, the bound
  $\deg B \le 2d - M_k$ requires $2d - M_k \ge 1$. When $M_k = 2$ (which occurs when $q = 1$ and
  $k = 1$, e.g. $p = 5$ at $k = 1 = s - 1$, or $p = 17$ at $k = 1$), linear polynomials of degree
  $d = 1$ satisfy $2d = M_1 = 2$ and $\deg f = 1 < \frac{4}{3} = \frac{2 M_1}{3}$ (matching the
  exact bound $\deg f \ge \frac{p - 2}{3}$ of Kedlaya–Kopparty at $p = 5$). Whenever $M_k \ge 3$
  (equivalently $M_k \ge 4$, i.e. $q \ge 3$ or $k \ge 2$, and in particular for $F_S = F_0^{s - 1}$
  at every prime $p \equiv 1 \pmod 4$ with $p \ge 13$), the $2d = M_k$ case is ruled out because
  $f^2 = c X^{2d} + X - c$ with $d \ge 2$ forces the middle coefficients of $f$ to vanish and gives
  $[X^1] f^2 = 0 \ne 1$, so $\deg f \ge \frac{2 M_k}{3}$ holds strictly as stated. (Also note that
  the upper bound $\deg f < M_k$ in `main.tex:1933, 2068` applies to the canonical coordinate-ring
  representatives modulo $X^{M_k} - \zeta^{2^k i}$.)
- **Lean counterexamples**:
  - `Papers.arxiv_2511_22881.counterexample_tree_lower_bound_p5` (`TreeConstruction.lean`): at
    $p = 5$ ($s = 2, q = 1, k = 1, M_1 = 2$), $f(X) = X + 3 \in \mathbb{F}_5[X]$ computes square
    roots on $S_0^1 = S = \{1, 4\}$ with $3 \cdot \deg f = 3 < 4 = 2 M_1 = p - 1$.
  - `Papers.arxiv_2511_22881.counterexample_tree_lower_bound_p17_k1` (`TreeConstruction.lean`): at
    $p = 17$ ($s = 4, q = 1, k = 1, M_1 = 2$), $f(X) = 7 X + 11 \in \mathbb{F}_{17}[X]$ computes
    square roots on $S_0^1 = \{1, 16\}$ with $3 \cdot \deg f = 3 < 4 = 2 M_1$.
- **Amended statements proved**:
  - `two_mul_treeSize_le_three_mul_natDegree` (`TreeConstruction.lean`): proves
    $2 (2^k q) \le 3 \cdot \deg f$ for all $1 \le k \le s - 1$ with $2^k q \ge 3$ (closing the
    $2d = M_k$ case for all $d \ge 2$).
  - `sub_one_le_three_mul_natDegree_of_one_mod_four` (`TreeConstruction.lean`): proves
    $p - 1 \le 3 \cdot \deg f$ for all primes $p \equiv 1 \pmod 4$ with $p \ge 13$.

## Source & Attribution

- **Title**: *The Structure and Degrees of Polynomials Computing Square Roots $\mod p$*
- **Author(s)**: Foivos Chnaras, Noah Kupinsky
- **Copyright**: Copyright © 2025 Foivos Chnaras, Noah Kupinsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.22881 (`arXiv:2511.22881v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For an odd prime $p$ with $p - 1 = 2^s q$ ($q$ odd) and $r = \frac{p - 1}{2}$, a polynomial
$f \in \mathbb{F}_p[X]$ (`(ZMod p)[X]`) *computes square roots* if $f(a)^2 = a$ for every nonzero
quadratic residue $a \in S \subset \mathbb{F}_p^\times$ (`FiniteField.quadraticResidues (ZMod p)`).
All declarations live inside `namespace Papers.arxiv_2511_22881` and are verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external axioms or
megatheorems.

- **Proved under standard Lean axioms**: every mathematical definition, lemma, proposition,
  theorem, corollary, and worked prime example across Sections 1–6 and Appendix A (with minor
  Fermat-prime $q = 1$ / $M_k = 2$ boundary conditions, exponent range and scaling conditions in
  Sections 4 and 5.4, and the $2^r -$ complement in the Section 1.1 display documented with
  compiling counterexamples in `## Formalization Notes`).
- **Heuristic conjectures & numerical tables**: Conjecture 6.1 (`(H_1)`–`(H_2)`) and the naive
  independence model `(H')` in Section 6.2 (`main.tex:1534–1565`) are heuristic probabilistic
  models (which the authors note in Remark 6.2(2) do not hold literally as exact independence);
  they are stated as explicit `Prop` predicates (`HeuristicH1`, `HeuristicH2`,
  `NaiveHeuristicHPrime`), accompanied by the proved special case for $\gcd(1 - 2k, p - 1) = 1$
  (`prob_coeff_eq_zero_sub_inv_le`) and a concrete proof of non-independence at $p = 11$
  (`not_independent_coeff_eq_zero_p11`), while empirical tables in Section 6.2–6.3 and asymptotic
  C++ runtime prose in Appendix A.2 are not treated as theorem targets (the mathematical
  tree-gluing identities and degree bounds underlying the algorithm are proved in
  `TreeConstruction.lean`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 1 (`main.tex:37–140`) | `Defs.lean`, `AlternatingFamilies.lean`, `CountingSolutions.lean` | Canonical nonzero squares $S$ (`FiniteField.quadraticResidues (ZMod p)`) and $\mathcal{F}$ (`ComputesSquareRoots`), nodal polynomial $\prod_{a \in S} (X - a) = X^r - 1$ (`nodal_quadraticResidues_zmod`), trivial lower bound (`sub_one_le_four_mul_natDegree`), Tonelli–Shanks summary theorem (`tonelliShanks_main_theorem`), signed half-sum solution count (`card_signedHalfSumZeroSet_of_coprime`), and degree-$(r - 1)$ polynomial count (`card_reducedSquareRootPolys_natDegree_eq_sub_one`). |
| Section 2 (`main.tex:56–59, 141–254`) | `MonomialSquare.lean` | Nonvanishing of Catalan numbers $C_n \not\equiv 0 \pmod p$ for $2n < p$ (`catalan_natCast_ne_zero_mod_prime`), Catalan coefficient recurrence (`catalan_coeff_of_normalized_sparse_sq`), and monomial theorem for $f(X)^2 = b_0 + b_1 X + b_{2n-1} X^{2n-1} + b_{2n} X^{2n}$ (`exists_monomial_of_sq_eq_four_monomials`). |
| Section 3 (`main.tex:257–490`) | `TonelliShanks.lean` | Partition $S = \bigsqcup_i S_i$ (`biUnion_cosetSquares`, `card_cosetSquares`), Lagrange-type coset gluing (`computesSquareRoots_gluingPoly`), coset translation bijections $F_0 \simeq F_i$ (`cosetSquareRootPolysEquiv`), minimal polynomials on $S_k$ and uniqueness up to sign for $q \ge 5$ (`minimalCosetPoly_natDegree_le_of_three_le`, `eq_pm_minimalCosetPoly_of_five_le`), $p \equiv 3 \pmod 4$ corollary (`eq_pm_pow_add_one_div_four_of_eleven_le`), cardinality $2^{2^{s-1}}$ (`card_tonelliShanksPolys`), degree bound (`natDegree_tonelliShanksPoly_le`), and strict-majority attainment of maximum degree (`majority_tonelliShanksPolys_max_natDegree`). |
| Section 4 (`main.tex:492–665`) | `FourierInterpolation.lean` | Subgroup Lagrange interpolation bijection (`fourierSquareRootPolyEquiv`, `card_reducedSquareRootPolys`), discrete Fourier inversion on $H \le S$ (`coeff_fourierSquareRootPoly`, `coeff_fourierSquareRootPoly_eq_signedHalfSum`), canonical square root $a^{(q+1)/2}$ and Fourier inversion on $S_0$ (`coeff_add_shift_fourierSquareRootPoly_S0`), degree and support bounds for $N$-periodic sign patterns (`card_support_le_of_periodic_sign`, `natDegree_le_of_periodic_sign`), and the $3 \mid q$ square-root polynomial (`computesSquareRootsOn_periodThreeSqrtPoly`). |
| Sections 5.1–5.3 (`main.tex:702–791, 825–1048`) | `SignedHalfSums.lean` | Signed coordinate-permutation invariance of $H_{d,k}^{(\zeta)}$ (`exists_perm_signedHalfSum_eq`, `card_signedHalfSumJointZeroSet_eq`), flip-shift group of order $2d$ (`flipShiftPerm_zpow_apply`, `orderOf_flipShiftPerm`), flip-shift invariance of $V_{d,k}$ (`mem_signedHalfSumZeroSet_flipShift_iff`), properties of $o(\varepsilon)$ and $a(\varepsilon)$ (`isLeast_flipShiftOrder`, `isLeast_alternatingOrder`, `alternatingOrder_dvd`), orbit divisibility (`dvd_card_signedHalfSumJointZeroSet_filter_flipShiftOrder`), and alternating-periodicity characterization (`isLeast_alternatingOrder_isAlternatingPeriodic`). |
| Sections 5.1 & 5.4 (`main.tex:794–823, 1049–1221`) | `Orthogonality.lean` | Degree-bound characterization via $V_{r, K_d}$ (`natDegree_fourierSquareRootPoly_le_iff`), periodic-up-to-sign factorization (`signedHalfSum_eq_prefixSignedSum_mul`), orthogonality criterion (`signedHalfSum_of_isAlternatingPeriodic`, `isAlternatingPeriodic_of_vanishing_outside_odd_class`), and scaled half-sum reduction (`reducesToScaledSignedHalfSum_alternatingOrder`). |
| Sections 5.5 & 6.2–6.3 (`main.tex:1222–1386, 1534–1627, 1776–1778`) | `AlternatingFamilies.lean` | Tonelli–Shanks characterization $a(\varepsilon) = 2^{s-1}$ (`mem_tonelliShanksPolys_fourierSquareRootPoly_iff`, `exists_tonelliShanksPoly_mod_eq_iff_alternatingOrder`), admissible exponents and degree drops (`tonelliShanksPoly_eq_sum_admissible`), divisor-sum and lower bound on $N(d)$ (`sum_divisors_altOrderCount`, `altOrderCount_ge`), and admissible degree progressions for $\mathcal{F}_d$ (`exists_natDegree_eq_of_mem_altOrderFamily`). |
| Section 6.1 (`main.tex:1390–1566`) | `CountingSolutions.lean` | Cyclotomic cosine product $\prod_{k=1}^{(p-1)/2}(\zeta_p^k + \zeta_p^{-k}) = \bigl(\frac{2}{p}\bigr)$ (`prod_primitiveRoot_add_inv_eq_legendreSym`), general additive-character expansion (`card_signedHalfSumZeroSet_eq_sum_stdAddChar`), exact count $|V_{r,\ell}|$ for $\gcd(\ell, p - 1) = 1$ (`card_signedHalfSumZeroSet_of_coprime`), coefficient vanishing probability bound (`prob_coeff_eq_zero_sub_inv_le`), and exact count of degree-$(r - 1)$ polynomials when $3 \nmid q$ (`card_reducedSquareRootPolys_natDegree_eq_sub_one`). |
| Appendix A (`main.tex:1855–2220`) | `TreeConstruction.lean` | Coordinate-ring decomposition $F_A \simeq \prod_i F_{A_i}$ (`quotientSquareRootPolysEquivPi`), dyadic tree gluing isomorphism and degree identity $\deg f = 2^k q + \deg(f_i - f_j)$ (`oneLevelGluingEquiv`, `natDegree_oneLevelGluing`), generalized Kedlaya–Kopparty lower bound $\deg f \ge \frac{2 M_k}{3}$ on $F_i^k$ for $M_k \ge 3$ (`two_mul_treeSize_le_three_mul_natDegree`), and verification of the degree-$17$ minimal polynomial modulo $p = 41$ (`computesSquareRoots_example41MinPoly`, `natDegree_example41MinPoly`). |
