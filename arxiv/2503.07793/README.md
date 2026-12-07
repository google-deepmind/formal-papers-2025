# On the Largest Prime Divisor of Polynomial and Related Problem (`arXiv:2503.07793`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical definitions, lemmas, propositions, theorems, corollaries, and proofs in Thanh Nguyen Cung and Son Duong Hong, *On the largest prime divisor of polynomial and related problem* (`arXiv:2503.07793v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Thanh Nguyen Cung and Son Duong Hong, *On the largest prime divisor of polynomial and related problem* (`arXiv:2503.07793v1`, compiled `main.tex`). Each item is accompanied by a compiling counterexample theorem in `Papers/arxiv_2503_07793/ErrataCounterexamples.lean` and the corresponding amended statement in `Papers/arxiv_2503_07793/`.

### 1. Chebyshev Recurrence Missing Factor of $2$ in Section 2 (`main.tex`, line 77)

- **Source statement**: Section 2 defines the Chebyshev polynomials of the first kind by $T_0(x) = 1$, $T_1(x) = x$, and
  $$T_{n+1}(x) = x T_n(x) - T_{n-1}(x).$$
- **Note**: The recurrence $C_{n+1}(x) = x C_n(x) - C_{n-1}(x)$ with $C_0(x) = 1, C_1(x) = x$ produces $C_2(x) = x^2 - 1$ rather than $T_2(x) = 2x^2 - 1$, which is incompatible with the factorization $2 T_n(x/2) = \prod_{d \mid n,\, n/d \text{ odd}} \psi_{4d}(x)$ on line 82 (at $n = 2$, $2 C_2(x/2) = x^2/2 - 2 \notin \mathbb{Z}[x]$ whereas $\psi_8(x) = x^2 - 2$). The standard recurrence for Chebyshev polynomials of the first kind is $T_{n+1}(x) = 2x T_n(x) - T_{n-1}(x)$.
- **Formalized counterexamples & repair**:
  - `Papers.arxiv_2503_07793.chebyshev_paper_recurrence_eval_ne` and `Papers.arxiv_2503_07793.chebyshev_paper_recurrence_poly_ne` (`Papers/arxiv_2503_07793/ErrataCounterexamples.lean`) verify $T_2(1) = 1 \ne 0 = 1 \cdot T_1(1) - T_0(1)$ and $T_2(X) \ne X \cdot T_1(X) - T_0(X)$ in $\mathbb{Z}[X]$.
  - Repaired factorization on `Polynomial.Chebyshev.T ℤ`: `Papers.arxiv_2503_07793.two_mul_chebyshevT_eq_prod_invCyclotomicPoly` (`Papers/arxiv_2503_07793/Preliminaries.lean`).

### 2. Missing $2a$-Scaling in the Cubic Factor $R(x)$ in Section 3.2 (`main.tex`, lines 167–176)

- **Source statement**: For $P(x) = a x^3 + b x^2 + c x + d$ and $Q(x) = a_r x^2 + b_r x + 2k$ with
  $$a_r = 16 a^4 k^3 + 8 a^3 b k^2 + 16 a^3 c k - 4 a^2 b^2 k - 16 a^3 d + 8 a^2 b c - 2 a b^3, \qquad b_r = -(12 a^2 k^2 + 4 a b k + 4 a c - b^2),$$
  lines 167–176 display
  $$R(x) = a_r x^3 + b_r x^2 + (3k + 2ab) x - 1$$
  and state $\tau(P(Q(x))) = R(x) S(x)$ for some $S(x) \in \mathbb{Z}[x]$.
- **Note**: Substituting $Q(x)$ into $P(x)$ requires scaling the $x^3$, $x^2$, and $x$ coefficients by $4a^2$, $4a^2$, and $2a$ (with linear coefficient $2a(6ak + b)$ rather than $3k + 2ab$). Without this scaling, $R(x)$ does not divide $P(Q(x))$ in $\mathbb{Z}[x]$ or even in $\mathbb{Q}[x]$ (so no rational scalar $r \in \mathbb{Q}$ in $\tau$ yields a factorization).
- **Formalized counterexamples & repair**:
  - `Papers.arxiv_2503_07793.cubic_paper_factor_not_dvd` and `Papers.arxiv_2503_07793.cubic_paper_factor_not_dvd_rat` (`Papers/arxiv_2503_07793/ErrataCounterexamples.lean`) show that for $P(x) = x^3 + x^2 + x + 1$ ($a = b = c = d = 1$) and $k = 1$, $Q(x) = 26x^2 - 19x + 2$ gives $P(Q(1)) = 820$, whereas the unscaled cubic $R_{\text{paper}}(x) = 26x^3 - 19x^2 + 5x - 1$ satisfies $R_{\text{paper}}(1) = 11 \nmid 820$ and fails to divide $P(Q(x))$ in $\mathbb{Q}[x]$.
  - Repaired exact factorization in $\mathbb{Z}[X]$: `Papers.arxiv_2503_07793.cubicSchinzelFactor` ($R(X) = 4a^2 a_r X^3 + 4a^2 b_r X^2 + 2a(6ak + b)X - 1$) and `Papers.arxiv_2503_07793.cubic_comp_schinzel_eq_mul` (`Papers/arxiv_2503_07793/DivisibilityLemmas.lean`).

### 3. Discriminant Formula and Derivative Sign in Section 3.2 (`main.tex`, lines 184–185 and 196)

- **Source statement**: For $A(l)' = 48 a_r^4 l^2 + 16 a_r^3 b_r l + 4 a_r^2(4 a_r c_r - b_r^2)$, line 184 writes
  $$\Delta'_{A'(l)} = 64 a_r^6 b_r^2 - 192 a_r^6(4 a_r c_r - b_r^2) = 64 a_r^6(4 b_r^2 - 12 a_r c_r) = 256(b_r^2 - 3 a_r c_r),$$
  line 185 concludes $b_r^2 - 3 a_r c_r < 0$ and $A'(l) > 0$ for all $l$, and line 196 deduces from $A(l) C(l) = E(l)^2$ ($\deg A = \deg C = 3$) that $A(l) = A_1(l) A_2(l)^2$ with linear factors, contradicting $A'(l) > 0$.
- **Note**:
  1. Line 184 drops the factor $a_r^6$ in $64 a_r^6(4 b_r^2 - 12 a_r c_r) = 256 a_r^6(b_r^2 - 3 a_r c_r)$.
  2. With the scaled cubic factor $R(x) = 4a^2 a_r x^3 + 4a^2 b_r x^2 + 2a(6ak + b)x - 1$, $b_R^2 - 3 a_R c_R$ is quadratic in $k$ with leading coefficient $-256 a^6(3ac - b^2)$, which is strictly positive whenever $b^2 > 3ac$, causing $A'(l)$ to take negative values for all $k \in \mathbb{N}$. Moreover, $A(l) C(l) = E(l)^2$ in $\mathbb{Q}[l]$ with $\deg A = \deg C = 3$ allows $\gcd(A, C)$ of degree $3$ (proportional cubics) without forcing $A(l)$ to have a squared linear factor.
- **Formalized counterexamples & repair**:
  - `Papers.arxiv_2503_07793.cubic_discriminant_dropped_lead_pow_ne` (`Papers/arxiv_2503_07793/ErrataCounterexamples.lean`) verifies the dropped $a_r^6$ factor ($16384 \ne 256$ at $a_r = 2, b_r = 1, c_r = 0$).
  - `Papers.arxiv_2503_07793.cubicSchinzelFactor_discriminant_quad_eq`, `Papers.arxiv_2503_07793.cubicSchinzelFactor_discriminant_pos_counterexample`, and `Papers.arxiv_2503_07793.cubicSchinzelFactor_deriv_neg_counterexample` (`Papers/arxiv_2503_07793/ErrataCounterexamples.lean`) prove that for $P(x) = x^3 + 3x^2 + x + 1$, $b_R^2 - 3 a_R c_R = 1536 k^2 + 6144 k + 3712 > 0$ for all $k \in \mathbb{N}$ and $A'(-b_R / (6 a_R)) < 0$ for all $k \in \mathbb{N}$ (with $A'(0) < 0$ at $k = 2$).
  - Repaired non-square construction: `Papers.arxiv_2503_07793.exists_cubic_schinzel_nonSquare` (`Papers/arxiv_2503_07793/CubicNonSquare.lean`) evaluates the rescaled $k$-polynomials at $3 / (16 a^2 k) \in \mathbb{Q}$ to establish opposite signs for $A$ and $C$ and rule out $A(l) C(l) = E(l)^2$ directly.

### 4. Quartic Case 1 and Case 2 Formula and Substitution Discrepancies in Section 3.3 (`main.tex`, lines 235, 256, 262–266, and 279–280)

- **Source statements**:
  1. **Case 1 modulus (line 235)**: sets $p = e P(2k) + f$ when proving $p \mid e Q(g(u)) + f$ via $g(0) = 2k$.
  2. **Case 2 constant-term normalization (line 256)**: replaces $n$ by $(n + m) c_1$ with $m$ large to obtain $P_1((n + m) c_1) = c_1(a c_1 (n + m)^2 + b(n + m) + 1) = c_1 P_3(n)$ with constant term $1$.
  3. **Case 2 equation (3.6) (lines 262–266)**: sets $k + f + l f Q(k + f) = u + v R(u)$ for $R(x) = a x^2 + b x + 1$ and $Q(x) = d x^2 + e x + f$, writing
     $$a l f k^2 + (2 a l f + l f b + 1)k + l f Q(f) + f = d v u^2 + (e v + 1)u + v f.$$
  4. **Case 2 factors $Q_2, R_2$ and constant-term inequality (lines 279–280)**: writes $Q_2(x) = a l f x^2 + (2 a l f^2 + l f b + 1)x + l f(1 + b l + a f^2) + f$ and $R_2(x) = x + v R(x)$, and states that the constant terms $c_q, c_r$ of $Q_2, R_2$ are always greater than their leading coefficients.
- **Note**:
  1. Because $g(0) = 2k$, $e Q(g(0)) + f = e Q(2k) + f$ rather than $e P(2k) + f$.
  2. Expanding $P_1((n + m)c_1) / c_1 = a_1 c_1 (n + m)^2 + b_1(n + m) + 1$ yields constant term $a_1 c_1 m^2 + b_1 m + 1 > 1$ whenever $m \ge 1$; setting $n = c_1 z$ directly ($m = 0$) gives constant term $1$.
  3. In lines 262–266, the coefficients $(a, b)$ of $R$ and $(d, e)$ of $Q$ are swapped between the two sides, and the right-hand side of line 262 omits $f$ ($u + v f R(u)$ matches $d l f k^2 + (2 d l f^2 + e l f + 1)k + l f Q(f) + f = a v f u^2 + (b v f + 1)u + v f$).
  4. In lines 279–280, $Q_2$ and $R_2 = x + v R(x)$ fail to divide $Q(x + f + l f Q(x + f))$ and $R(x + v R(x))$ respectively; the true cofactors for $n = (k + f) + l f Q(k + f) = u + v f R(u)$ are $Q_2(x) = 1 + l f(2 d(x + f) + e) + d l^2 f^2 Q(x + f)$ and $R_2(x) = 1 + v f(2 a x + b) + a v^2 f^2 R(x)$, and even for the repaired $R_2(x)$ one can have $c_r = R_2(0) < \mathrm{lc}(R_2)$ when $f = 1$ and $a > 1$.
- **Formalized counterexamples & repair**:
  - `Papers.arxiv_2503_07793.quartic_case1_wrong_mod_counterexample`, `Papers.arxiv_2503_07793.quartic_case2_shift_const_term_gt_one`, `Papers.arxiv_2503_07793.quartic_case2_eq_3_6_counterexample`, and `Papers.arxiv_2503_07793.quartic_case2_Q2_R2_counterexamples` (`Papers/arxiv_2503_07793/ErrataCounterexamples.lean`).
  - Repaired quartic proof: `Papers.arxiv_2503_07793.reducible_quartic_inFactorialSet` and `Papers.arxiv_2503_07793.reducible_quartic_maxPrimeFac_lt` (`Papers/arxiv_2503_07793/Quartic.lean`), using the exact identities with $l \ge 6$, $v = l Q(f) + 1 \ge 7$, and prime-valuation bounds avoiding $c_r > \mathrm{lc}(R_2)$.

### 5. Missing Factor of $2$ in Theorem 3.9 Product Display (`main.tex`, line 335)

- **Source statement**: In the proof of Theorem 3.9, line 335 writes
  $$T(n) = \frac{1}{2^k} \prod_{1 \le i \le k} \prod_{\substack{d \mid P_i \\ P_i / d : \text{odd}}} \psi_{4d}(m)$$
  for $n = T_{p_1 \cdots p_t}(m)$ and $P_i = m_i p_1 \cdots p_t$.
- **Note**: By the factorization $2 T_N(x) = \prod_{d \mid N,\, N/d \text{ odd}} \psi_{4d}(2x)$ (line 82, and used with $2x$ on lines 314 and 341), evaluating at $m$ requires $\psi_{4d}(2m)$ rather than $\psi_{4d}(m)$.
- **Formalized counterexample & repair**:
  - `Papers.arxiv_2503_07793.chebyshev_prod_missing_two_counterexample` (`Papers/arxiv_2503_07793/ErrataCounterexamples.lean`) verifies at $P_1 = 6$ ($m_1 = 2, p_1 = 3$) and $m = 2$ that $\prod_{d \mid 6,\, \mathrm{Odd}(6/d)} \psi_{4d}(2) = 2 \ne 2702 = 2 T_2(T_3(2)) = \prod_{d \mid 6,\, \mathrm{Odd}(6/d)} \psi_{4d}(4)$.
  - Amended Theorem 3.9 proof: `Papers.arxiv_2503_07793.prod_chebyshevT_inFactorialSet` and `Papers.arxiv_2503_07793.prod_chebyshevT_maxPrimeFac_lt_rpow` (`Papers/arxiv_2503_07793/Chebyshev.lean`).

## Source & Attribution

- **Title**: *On the largest prime divisor of polynomial and related problem*
- **Author(s)**: Thanh Nguyen Cung, Son Duong Hong
- **Copyright**: Copyright © 2025 Thanh Nguyen Cung, Son Duong Hong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.07793 (`arXiv:2503.07793v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled definitions, intermediate lemmas, propositions, theorems, corollaries, and concluding remarks in `arXiv:2503.07793v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including a constructive proof of Schinzel's composition reducibility theorem (`Polynomial.schinzel_lemma_ten` / `Polynomial.exists_comp_dvd_of_two_lt_natDegree`):

1. **Core Definitions and Positive-Coefficient Shift Reduction (Sections 1 and 3)**:
   - The polynomial family $\mathcal{P} = \{P(x) \in \mathbb{Z}[x] : P(n) \mid n! \text{ for infinitely many } n \in \mathbb{N}\}$ (`InFactorialSet`) and the largest prime factor $P^+(m)$ (`Nat.maxPrimeFac`), together with closure under negation, divisibility, and integer shifts $x \mapsto x + y$, plus the implication $P \in \mathcal{P} \implies P^+(|P(n)|) \le n$ infinitely often.
   - Taylor shift normalization (`exists_shift_hasPositiveCoeffs`) rendering all coefficients of $P(x + y)$ strictly positive for sufficiently large $y \in \mathbb{N}$ whenever $\mathrm{lc}(P) > 0$.
2. **Number-Theoretic and Polynomial Preliminaries (Section 2)**:
   - **Theorem 2.1 (Schur)**: every nonconstant integer polynomial $f(x) \in \mathbb{Z}[x]$ has infinitely many prime divisors (`exists_infinite_prime_divisors_poly`).
   - **Theorem 2.2 (Legendre)**: $p$-adic valuation $\nu_p(n!) = \sum_{i=1}^{\infty} \lfloor n/p^i \rfloor$ (`factorization_factorial_eq_sum`, `padicValNat_factorial_eq_tsum`).
   - **Cyclotomic & Chebyshev Properties**: $\deg \Phi_n = \varphi(n)$, monicity over $\mathbb{Z}$, $x^n - 1 = \prod_{d \mid n} \Phi_d(x)$, self-reciprocity of $\Phi_n$, Chebyshev composition $T_{mn}(x) = T_m(T_n(x))$, and existence, uniqueness, and factorization $2 T_n(X) = \prod_{d \mid n,\, \mathrm{Odd}(n/d)} \psi_{4d}(2X)$ via reciprocal-cyclotomic polynomials $\psi_k \in \mathbb{Z}[X]$ (`invCyclotomicPoly`).
   - **Theorem 2.3 & Corollary 2.4 (Mertens)**: $\lim_{n \to \infty} \log n \prod_{p \le n} (1 - 1/p) = e^{-\gamma}$ and divergence $\lim_{n \to \infty} \prod_{i=m}^n \frac{p_i}{p_i - 1} = \infty$.
3. **Divisibility, Square-Valued Polynomials, Schinzel Composition, and Pell Periodicity (Section 3)**:
   - **Lemma 3.1**: if $P_1, \dots, P_m \in \mathbb{Z}[x]$ have degrees $\le d$ and $Q \in \mathbb{Z}[x]$ has positive leading coefficient and degree $\ge d + 1$, then $P_1(n) \cdots P_m(n) \mid Q(n)!$ for all sufficiently large $n$ (together with sequence-based variants).
   - **Lemma 3.2 (Schinzel)**: constructive proof that any $f \in \mathbb{Z}[x]$ of degree $d > 2$ with positive leading coefficient admits $h \in \mathbb{Z}[x]$ of degree $d - 1$ ($\mathrm{lc}(h) > 0$) and $g \in \mathbb{Z}[x]$ of degree $d$ with $g \mid f \circ h$ (`Polynomial.schinzel_lemma_ten`, `schinzel_lemma_ten_paper`).
   - **Lemma 3.5**: any nonconstant polynomial $P \in \mathbb{Z}[x]$ taking perfect-square values $P(n) = y_n^2$ for all sufficiently large $n \in \mathbb{N}$ is the square of a polynomial in $\mathbb{Z}[x]$ (`exists_sq_of_eventually_isSquare_eval`).
   - **Pell Solution Sequences**: recurrence, growth, and pigeonhole modular periodicity $M \mid s_n$ infinitely often for Pell solutions $r_n^2 - D s_n^2 = 1$ (`exists_infinite_pellS_dvd`).
4. **Main Polynomial Families in $\mathcal{P}$ and $P^+$ Bounds (Sections 3.1–3.5)**:
   - **Proposition 3.3 (Quadratic)**: every quadratic polynomial $P \in \mathbb{Z}[x]$ belongs to $\mathcal{P}$ and satisfies $P^+(|P(n)|) < n$ infinitely often (`quadratic_inFactorialSet`, `quadratic_maxPrimeFac_lt`).
   - **Theorem 3.4 (Cubic)**: every cubic polynomial $P \in \mathbb{Z}[x]$ belongs to $\mathcal{P}$, satisfies $P^+(|P(n)|) < n^{3/4 + \varepsilon}$ infinitely often for every $\varepsilon > 0$, and satisfies $P^m \in \mathcal{P}$ for every integer $m \ge 1$ (`cubic_inFactorialSet`, `cubic_maxPrimeFac_lt_rpow`, `cubic_pow_inFactorialSet`).
   - **Theorem 3.6 (Reducible Quartic)**: every quartic polynomial $P \in \mathbb{Z}[x]$ reducible over $\mathbb{Q}$ belongs to $\mathcal{P}$ and satisfies $P^+(|P(n)|) < n$ infinitely often (`reducible_quartic_inFactorialSet`, `reducible_quartic_maxPrimeFac_lt`).
   - **Proposition 3.7 (Binomials & Cyclotomic)**: for every integer $m \ge 1$, $x^m - 1 \in \mathcal{P}$ and $\Phi_m(x) \in \mathcal{P}$, with $P^+(|f(n)|) < n^\varepsilon$ infinitely often for every $\varepsilon > 0$ (`X_pow_sub_one_inFactorialSet`, `cyclotomic_inFactorialSet`, `cyclotomic_maxPrimeFac_lt_rpow`).
   - **Theorems 3.8 & 3.9 and Kinds 2–4 (Chebyshev)**: Chebyshev polynomials of the first kind $T_m(x)$, finite products $\prod_{i=1}^k T_{m_i}(x)$, and Chebyshev polynomials of the second, third, and fourth kinds ($U_m, V_m, W_m$) all belong to $\mathcal{P}$ and satisfy $P^+(|T(n)|) < n^\varepsilon$ infinitely often (`chebyshevT_inFactorialSet`, `prod_chebyshevT_inFactorialSet`, `chebyshevU_inFactorialSet`, `chebyshevV_inFactorialSet`, `chebyshevW_inFactorialSet`).

## Module Map

- **`Papers/arxiv_2503_07793.lean`**: Root umbrella exporting all modules under `namespace Papers.arxiv_2503_07793`.
- **`Papers/arxiv_2503_07793/Defs.lean`**: Definitions of `InFactorialSet` ($\mathcal{P}$), `HasPositiveCoeffs`, `Nat.maxPrimeFac` bridges, and shift reductions.
- **`Papers/arxiv_2503_07793/Preliminaries.lean`**: Schur's theorem, Legendre's formula, cyclotomic properties, reciprocal-cyclotomic Chebyshev factorization, and Mertens's third theorem.
- **`Papers/arxiv_2503_07793/DivisibilityLemmas.lean`**: Lemma 3.1 (`prod_eval_dvd_eval_factorial_of_natDegree_le`), Lemma 3.5 (`exists_sq_of_eventually_isSquare_eval`), and the exact degree-$3$ Schinzel composition identity.
- **`Papers/arxiv_2503_07793/PellDivisibility.lean`**: Sequence-based factorial divisibility and Pell solution sequences with modular periodicity.
- **`Papers/arxiv_2503_07793/Quadratic.lean`**: Section 2 exact bridges, Lemma 3.2 wrapper (`schinzel_lemma_ten_paper`), and Proposition 3.3 (`quadratic_inFactorialSet`).
- **`Papers/arxiv_2503_07793/CubicNonSquare.lean`**: Non-square discriminant parameter selection (`exists_cubic_schinzel_nonSquare`) for the iterated cubic Schinzel construction.
- **`Papers/arxiv_2503_07793/Cubic.lean`**: Theorem 3.4 (`cubic_inFactorialSet`), $P^+(|P(n)|) < n^{3/4 + \varepsilon}$, and $P^m \in \mathcal{P}$.
- **`Papers/arxiv_2503_07793/QuarticCaseOne.lean`**: Cubic-times-linear quartic witness construction (`quartic_cubic_linear_posCoeffs_witnesses`).
- **`Papers/arxiv_2503_07793/QuarticCaseTwo.lean`**: Quadratic-times-quadratic quartic witness construction (`quartic_quad_pair_posCoeffs_witnesses`).
- **`Papers/arxiv_2503_07793/Quartic.lean`**: Theorem 3.6 (`reducible_quartic_inFactorialSet`) and $P^+(|P(n)|) < n$ for reducible quartics.
- **`Papers/arxiv_2503_07793/Cyclotomic.lean`**: Proposition 3.7 (`X_pow_sub_one_inFactorialSet`, `cyclotomic_inFactorialSet`) and $n^\varepsilon$ prime bounds.
- **`Papers/arxiv_2503_07793/Chebyshev.lean`**: Theorems 3.8–3.9 (`chebyshevT_inFactorialSet`, `prod_chebyshevT_inFactorialSet`) and Chebyshev polynomials of kinds 2, 3, and 4 (`U_m, V_m, W_m`).
- **`Papers/arxiv_2503_07793/ErrataCounterexamples.lean`**: Compiling counterexamples and repairs for compiled-source formula discrepancies.
- **Reusable Algebra Module (`PaperLib/Algebra/Polynomial/`)**:
  - `PaperLib.Algebra.Polynomial.SchinzelComposition`: Constructive proof of Schinzel's degree-$d > 2$ composition reducibility theorem (`Polynomial.schinzel_lemma_ten`, `Polynomial.exists_comp_dvd_of_two_lt_natDegree`), Taylor coefficient-positivity shifts, and degree-$1, 2$ sharpness counterexamples.

## Building

```bash
lake build
```
