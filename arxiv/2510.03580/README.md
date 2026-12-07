# Formalization of arXiv:2510.03580 — *Pinnacles for Complex Reflection Groups*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Statement discrepancies and formalization notes observed in `Arxiv.tex`
(*Pinnacles for Complex Reflection Groups*, Aaron Burnham-Schmidt and Nicolle González,
`arXiv:2510.03580`) are recorded below with exact source locations, mathematical explanations,
compiling Lean 4 counterexamples in `namespace Papers.arxiv_2510_03580`, and sharp repaired
theorems.

---

### 1. Root-exponent wrap-around and second witness in Example 2.8 and Example 2.15 (Section 2, lines 305–318, 404–414)

1. **Source location**: `Arxiv.tex` (`arXiv:2510.03580`), Section 2, Example 2.8 (lines 305–318) and the continuation Example 2.15 (lines 404–414).
2. **Mathematical explanation**: Line 312 states $P = \{\xi^4(3) \prec \xi^3(5) \prec \xi^2(2)\} \in \APS_3(4, 10)$ with witnesses $w, \sigma \in \Z_4 \wr S_{10}$ (and line 407 writes $\omega_P \in \Z_4 \wr S_{10}$). In $I_{10}^4$, $\xi^4 = 1 = \xi^0$ wraps modulo $4$, reversing the order to $\xi^2(2) \prec \xi^3(5) \prec \xi^0(3)$, and in $w = \xi^4(7)\,\xi^2(2)\,\xi^4(6)\,\xi^4(3)\,\xi^4(4)\,\xi^3(5)\,\xi^4(1)\,\xi^4(8)\,\xi^4(9)\,\xi^4(10)$ over $\Z_4 \wr S_{10}$, the entry $\xi^2(2)$ has neighbor $\xi^4(6) = \xi^0(6) \succ \xi^2(2)$ and is not a pinnacle. Shifting to $\Z_5 \wr S_{10}$ ($m = 5$) restores $\xi^4(3) \prec \xi^3(5) \prec \xi^2(2)$ and makes $w$ and $\omega_P$ valid witnesses for $P \in \APS_3(5, 10)$, whereas the second permutation $\sigma$ (line 316) ends with $\dots\,\xi^4(3)\,\xi^4(1)\,\xi^1(7)$ where $\xi^4(3) \prec \xi^4(1) \prec \xi^1(7)$, giving $\Pin(\sigma) = \{\xi^3(5), \xi^2(2)\} \ne P$.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2510.03580/ColoredPinnacles.lean`):
   - `Papers.arxiv_2510_03580.example_witness_four_ten_wraps`
   - `Papers.arxiv_2510_03580.example_witness_five_ten`
4. **Sharp amended statement** (`Papers/arxiv-2510.03580/ColoredPinnacles.lean`):
   - `Papers.arxiv_2510_03580.example_witness_five_ten` ($w, \omega_P \in \Z_5 \wr S_{10}$ realizing $P \in \APS_3(5, 10)$)

---

### 2. Boundary condition $n \ge 3$ for strictness in Corollary 2.28 (Section 2.1, lines 641–646)

1. **Source location**: `Arxiv.tex` (`arXiv:2510.03580`), Section 2.1, Corollary 2.28 (lines 641–646).
2. **Mathematical explanation**: Corollary 2.28 states that for any positive integers $m, n, k, d$,
   $$\Psi_{m-1}(\APS_d(1, n)) \subset \Psi_{m-2}(\APS_d(2, n)) \subset \dots \subset \Psi_1(\APS_d(m - 1, n)) \subset \APS_d(m, n).$$
   Read as non-strict inclusion ($\subseteq$), this holds for all positive $m, n, k, d$ (`psiFinset_image_apsFinset_subset`). Read as strict containment ($\subsetneq$), whenever $n \in \{1, 2\}$ (for instance at positive $(m, n, k, d) = (2, 2, 1, 1)$), every admissible pinnacle set has cardinality at most $\lfloor (n - 1)/2 \rfloor = 0$, so every term in the chain equals $\{\emptyset\}$. For $d \ge 1$ and $n \ge 3$, strict containment holds at every step $0 < m_1 < m_2 \le M$, witnessed by $\{\zeta_M^{M - m_2}(1)\} \in \Psi_{M - m_2}(\APS_d(m_2, n)) \setminus \Psi_{M - m_1}(\APS_d(m_1, n))$.
3. **Compiling Lean counterexample** (`Papers/arxiv-2510.03580/PsiShift.lean`):
   - `Papers.arxiv_2510_03580.source_erratum_apsFiltrationM_n_le_two`
4. **Sharp amended theorems** (`Papers/arxiv-2510.03580/PsiShift.lean`):
   - `Papers.arxiv_2510_03580.psiFinset_image_apsFinset_subset` (non-strict inclusion for all $m, n, k, d$)
   - `Papers.arxiv_2510_03580.psiFinsetLe_image_apsFinset_ssubset` ($0 < m_1 < m_2 \le M$, $1 \le d$, $3 \le n$)
   - `Papers.arxiv_2510_03580.psiFinset_image_apsFinset_ssubset` ($0 < m$, $k \in \mathbb{N}$, $1 \le d$, $3 \le n$)

---

### 3. Domain and slice-disjointness conditions in Theorem 2.29 (Section 2.1, lines 656–664)

1. **Source location**: `Arxiv.tex` (`arXiv:2510.03580`), Section 2.1, Theorem 2.29 (lines 656–664).
2. **Mathematical explanation**:
   - **(3a) Unconstrained $d > \lfloor (n-1)/2 \rfloor$**: Placing $d \le \lfloor (n-1)/2 \rfloor$ on the right-hand side of $P \in \APS_d(m, n) \leftrightarrow \dots$ rather than as a standing hypothesis (or $\#P \le d \land \#P \le \lfloor (n-1)/2 \rfloor$) makes the forward implication fail when $d > \lfloor (n-1)/2 \rfloor$: at $(m, n, d) = (2, 5, 3)$, $\emptyset \in \APS_3(2, 5)$ while $\neg(3 \le \lfloor (5-1)/2 \rfloor = 2)$.
   - **(3b) Slice $i = 0$ omitted from disjointness**: Condition (2) writes $|\pi_i(P)| \cap |\pi_j(P)| = \emptyset\ \forall j \ne i \in [m-1]$, where $[m-1] = \{1, \dots, m-1\}$ (line 174) omits $i = 0$. At $(m, n, d) = (2, 5, 2)$, $P = \{\xi^0(2), \xi^1(2)\}$ satisfies conditions (1)–(3) vacuously over $[1] = \{1\}$, yet repeats coordinate $2$ and therefore lies outside $\APS_2(2, 5)$.
   - **(3c) Base case $m \ge 2$ and coordinate standardization**: At $m = 1$, $m - 1 = 0$ leaves $\APS_1(0, 3) = \emptyset$, so $P = \emptyset \in \APS_1(1, 3)$ does not satisfy condition (3). Moreover, as noted in the proof (lines 669–670) via Equation (2.4), condition (3) identifies $[n] \setminus |\pi_0(P)|$ with $[n - \#\pi_0(P)]$ by its unique order-preserving bijection (`standardizeFinset`) and requires $\#\pi_0(P) \le d$ (implied by $\#P \le d$) so $d - \#\pi_0(P) \ge 0$; without coordinate standardization, $P = \{\xi^0(1), \xi^1(3)\} \in \APS_2(2, 5)$ has $P \setminus \pi_0(P) = \{\xi^1(3)\} \notin \Psi_1(\APS_1(1, 4))$.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2510.03580/SliceCounterexamples.lean`):
   - `Papers.arxiv_2510_03580.source_erratum_pinCharacter_empty_d_gt`
   - `Papers.arxiv_2510_03580.source_erratum_pinCharacter_index_zero_collision`
   - `Papers.arxiv_2510_03580.source_erratum_pinCharacter_m_one`
   - `Papers.arxiv_2510_03580.source_erratum_pinCharacter_standardize_needed`
4. **Sharp amended theorems** (`Papers/arxiv-2510.03580/RecursiveCharacterization.lean`):
   - `Papers.arxiv_2510_03580.mem_apsFinset_iff_zeroSlice` ($2 \le m$, unrestricted $d$, $\#P \le d \land \#P \le (n-1)/2$, pairwise slice disjointness across `Fin m`, explicit `standardizeFinset` on $[n] \setminus |\pi_0(P)|$)
   - `Papers.arxiv_2510_03580.mem_apsFinset_iff_zeroSlice_of_le` ($2 \le m$, $d \le (n-1)/2$)
   - `Papers.arxiv_2510_03580.apsFinsetZeroSliceEquiv` ($\pi_0$-fiber bijection)

---

### 4. Omitted $\#P \le d$ bound and slice conditions in Corollary 2.30 (Section 2.1, lines 694–702)

1. **Source location**: `Arxiv.tex` (`arXiv:2510.03580`), Section 2.1, Corollary 2.30 (lines 694–702).
2. **Mathematical explanation**:
   - **(4a) Missing $\#P \le d$**: Condition (3) only constrains $\pi_{m-1}(P)$, leaving total cardinality $\#P$ unconstrained by $d$. At $(m, n, d) = (2, 7, 2)$, $P = \{\xi^0(1), \xi^0(2), \xi^0(3)\}$ satisfies $d = 2 \le \lfloor (7-1)/2 \rfloor = 3$, pairwise disjoint slices, and $\pi_1(P) = \emptyset \in \Psi_1(\APS_0(1, 4))$, yet $\#P = 3 > 2$ so $P \notin \APS_2(2, 7)$.
   - **(4b–d) Companion slice and standardization conditions**: Placing $d \le \lfloor (n-1)/2 \rfloor$ inside the `iff` fails on $\emptyset \in \APS_3(2, 5)$; omitting $i = 0$ from $[m-1]$ disjointness fails on $\{\xi^0(2), \xi^1(2)\} \notin \APS_2(2, 5)$; and $\pi_{m-1}(P)$ is standardized onto $[n] \setminus \bigcup_{j \ne m-1} |\pi_j(P)|$ via Equation (2.4).
3. **Compiling Lean counterexamples** (`Papers/arxiv-2510.03580/SliceCounterexamples.lean`):
   - `Papers.arxiv_2510_03580.source_erratum_corPinCharacter_missing_card_bound`
   - `Papers.arxiv_2510_03580.source_erratum_corPinCharacter_empty_d_gt`
   - `Papers.arxiv_2510_03580.source_erratum_corPinCharacter_index_zero_collision`
   - `Papers.arxiv_2510_03580.source_erratum_corPinCharacter_standardize_needed`
4. **Sharp amended theorems** (`Papers/arxiv-2510.03580/RecursiveCharacterization.lean`):
   - `Papers.arxiv_2510_03580.mem_apsFinset_iff_topSlice` ($0 < m$, $\#P \le d \land \#P \le (n-1)/2$, pairwise slice disjointness across `Fin m`, explicit `standardizeFinset` on $\pi_{m-1}(P)$)
   - `Papers.arxiv_2510_03580.mem_apsFinset_iff_topSlice_of_le` ($0 < m$, $d \le (n-1)/2$)

---

### 5. Base-case hypothesis $m \ge 2$ in Theorem 2.32 (Section 2.2, lines 738–747)

1. **Source location**: `Arxiv.tex` (`arXiv:2510.03580`), Section 2.2, Theorem 2.32 (lines 738–747).
2. **Mathematical explanation**: Theorem 2.32 states the summation recurrence
   $$\p_{m, n}(d) = \sum_{i=0}^d \binom{n}{i} \p_{m-1, n-i}(d-i)$$
   "For any $m, n \ge 1$". At $m = 1$, $m - 1 = 0$ leaves $\APS_{d-i}(0, n - i) = \emptyset$, so at $(m, n, d) = (1, 3, 1)$ we have $\p_{1, 3}(1) = \binom{2}{1} = 2$ whereas $\sum_{i=0}^1 \binom{3}{i}\,\#\APS_{1-i}(0, 3 - i) = 0 \ne 2$. The summation recurrence holds for all $m \ge 2$, while $m = 1$ serves as the separate base formula $\p_{1, n}(d) = \binom{n-1}{d}$.
3. **Compiling Lean counterexample** (`Papers/arxiv-2510.03580/Enumeration.lean`):
   - `Papers.arxiv_2510_03580.source_erratum_recursion_m_one_counterexample`
4. **Sharp amended theorems** (`Papers/arxiv-2510.03580/Enumeration.lean`):
   - `Papers.arxiv_2510_03580.card_apsFinset_recursion` ($2 \le m$, $0 < n$, $d \le (n-1)/2$)
   - `Papers.arxiv_2510_03580.pCount_recursion` ($2 \le m$, $0 < n$, $d \le (n-1)/2$)
   - `Papers.arxiv_2510_03580.pCount_one` ($m = 1$ base formula, $0 < n$, $d \le n / 2$)

---

### 6. Typographical digit swap in Table 1: `#\APS(8, 3) = 32` vs. `23` (Section 2.2, line 790)

1. **Source location**: `Arxiv.tex` (`arXiv:2510.03580`), Section 2.2, Table 1, row `#\APS(8, n)`, column $n = 3$ (line 790).
2. **Mathematical explanation**: Table 1 prints `#\APS(8, 3) = 32` (all other 99 entries in Table 1 agree with Corollary 2.34). Since $\lfloor (3 - 1)/2 \rfloor = 1$, Corollary 2.34 yields
   $$\#\APS(8, 3) = \binom{2}{1} + 7 \binom{3}{1} \binom{1}{0} = 2 + 21 = 23 \ne 32$$
   (consistent with the column-$3$ progression $3m - 1 = 2, 5, 8, 11, 14, 17, 20, \mathbf{23}, 26, 29$).
3. **Compiling Lean counterexamples** (`Papers/arxiv-2510.03580/{BinomialFormula,Enumeration}.lean`):
   - `Papers.arxiv_2510_03580.source_erratum_table1_eight_three`
   - `Papers.arxiv_2510_03580.source_erratum_table1_card_apsAllFinset_eight_three`
4. **Sharp amended theorem** (`Papers/arxiv-2510.03580/Enumeration.lean`):
   - `Papers.arxiv_2510_03580.card_apsAllFinset_eq_apsPositiveSum`

---

### 7. Odd-length top boundary $d = \lfloor (n - 1)/2 \rfloor$ in Theorem 2.36 (Section 2.2, lines 890–895)

1. **Source location**: `Arxiv.tex` (`arXiv:2510.03580`), Section 2.2, Theorem 2.36, Equation (2.10) (lines 890–895) and proof (lines 898–906).
2. **Mathematical explanation**: Theorem 2.36 states that for positive integers $m, n$ and $d \le \lfloor (n - 1)/2 \rfloor$,
   $$\p_{m, n}(d) = m\,\p_{m, n-1}(d - 1) + \p_{m, n-1}(d).$$
   When $n = 2r + 1$ ($r \ge 1$) is odd, $d = r = \lfloor (n - 1)/2 \rfloor$, and $m \ge 2$, the term $\p_{m, n-1}(d) = \p_{m, 2r}(r)$ has $d = r > r - 1 = \lfloor (2r - 1)/2 \rfloor$, lying outside the bound $d \le \lfloor (n - 1)/2 \rfloor$ of Theorem 2.33 invoked on line 900: by Lemma 2.12, `#\APS_r(m, 2r) = #\APS_{r-1}(m, 2r)` differs from the algebraic sum `apsAltSum m (2r) r`. Concretely, at $(m, n, d) = (2, 3, 1)$ (where $m, n, n - 1 \ge 1$ and $d - 1 = 0 \ge 0$), $1 \le \lfloor (3 - 1)/2 \rfloor = 1$, yet `#\APS_1(2, 3) = 5` whereas `#\APS_0(2, 2) = 1` and `#\APS_1(2, 2) = 1`, giving $5 \ne 2 \cdot 1 + 1 = 3$. For pinnacle counts `#\APS_d(m, n)` with $m \ge 2$, the recurrence holds on the sharp domain $1 \le d \le \lfloor (n - 2)/2 \rfloor$ (`2 * d + 2 ≤ n`); meanwhile, the algebraic closed form `apsAltSum 2 n d` (OEIS A119258) satisfies Equation (2.10) unconditionally for all $n, d \ge 1$ and agrees with `#\APS_d(2, n)` for all $d \le \lfloor (n - 1)/2 \rfloor$, confirming Conjecture 5.1 of González et al. (2023) (`[PinSignedPermutations]`).
3. **Compiling Lean counterexample** (`Papers/arxiv-2510.03580/Enumeration.lean`):
   - `Papers.arxiv_2510_03580.source_erratum_recursion2_odd_top_counterexample`
4. **Sharp amended theorems** (`Papers/arxiv-2510.03580/Enumeration.lean`):
   - `Papers.arxiv_2510_03580.card_apsFinset_pascal_recurrence` ($0 < m$, $1 \le d$, $2d + 2 \le n$)
   - `Papers.arxiv_2510_03580.pCount_pascal_recurrence` ($0 < m$, $1 \le d$, $2d + 2 \le n$)
   - `Papers.arxiv_2510_03580.card_apsFinset_one_pascal_recurrence` ($m = 1$, $2 \le n$, $1 \le d \le \lfloor (n - 1)/2 \rfloor$)
   - `Papers.arxiv_2510_03580.apsAltSum_two_oeis_a119258_recurrence` ($1 \le n$, $1 \le d$)

---

### 8. Reversed divisibility inclusions in Equations (3.1) and (3.2) (Section 3, lines 921–924, 934–937)

1. **Source location**: `Arxiv.tex` (`arXiv:2510.03580`), Section 3, Equations (3.1) (lines 921–924) and (3.2) (lines 934–937).
2. **Mathematical explanation**: Equations (3.1) and (3.2) write that for $q \mid p \mid m$,
   $$G(m, q, n) \subseteq G(m, p, n) \qquad \text{and} \qquad \APS_d(m, q, n) \subseteq \APS_d(m, p, n).$$
   Because $G(m, p, n)$ is defined by $\varepsilon_w \equiv 0 \pmod{p}$, a larger divisor $p$ imposes a stronger congruence ($p \mid \varepsilon_w \implies q \mid \varepsilon_w$), reversing both inclusions to
   $$G(m, p, n) \subseteq G(m, q, n) \qquad \text{and} \qquad \APS_d(m, p, n) \subseteq \APS_d(m, q, n).$$
   Concretely, for $m = 4, q = 2, p = 4$:
   - In $G(4, 2, 1)$, sending $1 \mapsto \xi^2(1)$ has $\varepsilon_w = 2$, divisible by $2$ but not by $4$, so $G(4, 2, 1) \not\subseteq G(4, 4, 1)$.
   - In $\Z_4 \wr S_5$, $P = \{\xi^2(1), \xi^3(3)\}$ is witnessed by $w_0 = \xi^3(2)\,\xi^2(1)\,\xi^3(4)\,\xi^3(3)\,\xi^3(5)$ with $\varepsilon_{w_0} = 14 \equiv 0 \pmod 2$, whereas every witness $w'$ of $P$ satisfies $\varepsilon_{w'} \in \{13, 14\}$ so $4 \nmid \varepsilon_{w'}$; hence $P \in \APS_2(4, 2, 5) \setminus \APS_2(4, 4, 5)$.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2510.03580/ComplexReflectionAPS.lean`):
   - `Papers.arxiv_2510_03580.source_erratum_nestedgroups_counterexample`
   - `Papers.arxiv_2510_03580.source_erratum_APSinclusion_counterexample`
4. **Sharp amended theorems** (`Papers/arxiv-2510.03580/ComplexReflectionAPS.lean`):
   - `Papers.arxiv_2510_03580.imprimitiveGroupG_anti_dvd`
   - `Papers.arxiv_2510_03580.imprimitiveWreathSubgroup_anti_dvd`
   - `Papers.arxiv_2510_03580.apsComplexFinset_anti_dvd`
   - `Papers.arxiv_2510_03580.apsComplexAllFinset_anti_dvd`

---

### Formalization & Standing-Assumption Notes

The following standing-assumption and proof-level notes do not affect the truth of the corresponding theorem statements under the paper's standing conventions:

1. **Section 3 standing divisibility $p \mid m$ in Proposition 3.9 and Theorem 3.10 (`Arxiv.tex` lines 927, 1001–1035)**: Remark 3.2 of the source paper (line 927) establishes the standing assumption $m, n, p > 0$ with $p \mid m$ throughout Section 3 (used on line 1008 via $m = p\ell$). Both `exists_psiFinsetLe_eq_of_mem_sdiff_odd` and `image_psiFinsetLe_sdiff_odd` include this standing `p ∣ m` hypothesis explicitly, and `odd_reduction_not_dvd_counterexample` verifies that `p ∣ m` is essential ($p = 2, m = 3, r = 1$).
2. **Proposition 2.18 and Example 2.19 (`Arxiv.tex` lines 532–536, 542)**: In the proof of Proposition 2.18, $\ell = \min(p_1, \dots, p_d)$ is intended as $\ell = \max(p_1, \dots, p_d)$ (with $\ell = 0$ on $\emptyset$), "$a > m - 1$" as "$a < m - 1$", and "$N - d \le \ell + 1$" as "$N - d \ge \ell + 1$"; line 542 prints $\Z_5 \wr S_{13}$ for $P \subseteq \I_6^4$ where $\Z_4 \wr S_{13}$ is intended. The proposition statement holds for all colored subsets (`exists_liftFinset_mem_apsAllFinset_of_isColored`).
3. **Corollary 2.20 (`Arxiv.tex` line 553)**: Stated for $1 \le i < m - 1$, while the proof applies identically for $0 \le i < m - 1$ (`mem_apsFinset_of_subset_expOf`).
4. **Definition 2.21 / Remark 2.22 (`Arxiv.tex` line 583)**: Omits modulo-$m$ vs. modulo-$(m + k)$ reduction on exponents when expanding $(w \circ \sigma)(j)$; non-homomorphism holds for all $m, n, k > 0$ (`psiPerm_not_mul_hom`).
5. **Corollary 2.27 (`Arxiv.tex` line 630)**: Writes $\I_n^{m+k} \setminus \I_n^k$ informally for elements of $\I_n^{m+k}$ with primitive-root exponent in $\{k, \dots, m + k - 1\}$, formalized on `WreathElem (m + k) n` via `k ≤ z.expOf.val` (`image_apsFinset_psiFinset`).
6. **Theorem 2.32 proof (`Arxiv.tex` line 765)**: Writes $\sum_{i=0}^d$ (matching $\p_{m,n}(d)$) where $\sum_{i=1}^d$ counts $\APS_d(m, n) \setminus \Psi_1(\APS_d(m - 1, n))$.
7. **Theorem 2.33 proof (`Arxiv.tex` lines 817, 821)**: Omits $(-1)^{d+k+a}$ in Equation (2.6) and prints $\binom{n-(j+a)}{j}$ for $\binom{n-(j+a)}{k}$ on line 821; proved algebraically in `BinomialFormula.lean`.
8. **Corollary 2.35 (`Arxiv.tex` line 877)** and **Corollary 3.11 (`Arxiv.tex` line 1040)**: Hold down to $n = 1$ ($r = 0$) as well (`card_apsAllFinset_eq_apsPositiveSum`, `card_apsComplexAllFinset_odd_mul_int_eq_altSum`).
9. **Section 3 root-exponent sum (`Arxiv.tex` line 913)**: Writes $e_i \in \{1, \dots, m - 1\}$ omitting $e_i = 0$ (whereas Section 2 line 173 has $0 \le i \le m - 1$).
10. **Lemma 3.4 proof (`Arxiv.tex` line 948)**: Replacing arbitrary subsets of non-peak exponents independently can create a peak at an adjacent non-peak; the lemma statement holds as stated and is proved in `EpsilonRange.lean` via a one-step V-shaped non-peak interval adjustment (`exists_witness_epsilonSum_eq_add_one`).
11. **Lemma 3.8 proof (`Arxiv.tex` line 994)**: Writes "$a_1 < a_j$" (in $\xi^{a_1}(p_1) \prec \dots \prec \xi^{a_d}(p_d)$ the smallest exponent is $a_d \le a_j$) and "$\varepsilon_{\omega_P} - \varepsilon_w = p$" for $(m - 1) - (m - p) = p - 1$; proved directly in `SubmaximalEquality.lean` (`mem_apsComplexAllFinset_odd_of_exists_expOf_lt`) by lowering the trailing non-peak exponent by $\varepsilon_{\omega_P} \bmod p$.

## Source & Attribution

- **Title**: *Pinnacles for complex reflection groups*
- **Author(s)**: Aaron Burnham-Schmidt, Nicolle González
- **Copyright**: Copyright © 2025–2026 Aaron Burnham-Schmidt, Nicolle González (2025 arXiv preprint; 2026 journal publication, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.03580 (`arXiv:2510.03580v1`); DOI: https://doi.org/10.1016/j.disc.2026.115222; Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Root umbrella**: `Papers/arxiv-2510.03580.lean` (`namespace Papers.arxiv_2510_03580`)
- **Axioms**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses.
- **Shared carriers reused**:
  - `PaperLib.GroupTheory.ComplexReflectionGroup.Monomial` (`imprimitiveGroupG1`, `imprimitiveGroupG`, `primRootUnits`, monomial matrices)
  - `PaperLib.Combinatorics.SignedPermutation.Basic` (`SignedPerm`, type $B_n$ signed permutations)
  - `PaperLib.Combinatorics.PermutationPattern.TopStatistics` (`Equiv.Perm.IsPeakAt`, `Equiv.Perm.peakValSet`, `Equiv.Perm.ofWord`)
  - `TauCeti.GroupTheory.SpecificGroups.{Dihedral.Basic,KleinFour}` (`DihedralGroup`, `IsKleinFour`)

## Mathematical Overview

1. **Complex Wreath Alphabet, Equivariant Groups & Type $A$ Foundations (`WreathAlphabet.lean`, `EquivariantWreath.lean`, `WreathPinnacles.lean`, `TypeAPinnacles.lean`, `OrderInvariance.lean`)**:
   - Models the complex wreath alphabet $I_n^m = \{\xi_m^a (x + 1) \in \mathbb{C}\}$ (`WreathElem m n`) with reverse-lexicographic total order $\xi^{m-1}(n) \prec \dots \prec 1$, Euclidean norm projection `wNormSet` ($|P|$), root-exponent slices `piSlice`, and equivariant wreath permutations `EquivariantWreathPerm m n` equipped with canonical `MulEquiv`s to `imprimitiveGroupG1` ($G(m, 1, n)$), `imprimitiveGroupG` ($G(de, e, n)$), `Equiv.Perm (Fin n)`, and `SignedPerm n`.
   - Proves from first principles the Type $A$ ballot characterization (`isPeakValSet_iff_ballot`, `mem_apsTypeFinset_iff_ballot`), explicit witness realization via `Equiv.Perm.ofWord`, the Type $A$ enumeration `#\APS_d(1, n) = \binom{n - 1}{d}` (`card_apsFinset_one_eq_choose`), arbitrary finite linear-order invariance (`apsOrderFinsetEquivApsFinsetOne`, Eq. (2.4)), and order-preserving sub-alphabet standardization (`standardizeFinset`, `apsOrderFinsetSubAlphabetEquiv`, `apsOrderFinsetSliceSubAlphabetEquiv`).
2. **Multiplicity, Maximum Length, Canonical Witnesses & Colored Sets (`MaxLength.lean`, `Witness.lean`, `ColoredPinnacles.lean`)**:
   - Proves norm multiplicity (`injOn_coordOf_of_mem_apsAllFinset`, Lemma 2.11), the sharp maximum pinnacle bound `#\Pin(w) \le \lfloor (n - 1) / 2 \rfloor` and filtration stabilization (`EquivariantWreathPerm.card_pin_le`, `apsFinset_floor_eq_apsAllFinset`, Lemma 2.12), explicit canonical witness construction `canonicalWitness` with $\Pin(\omega_P) = P$ (`pin_canonicalWitness`, Def. 2.13 / Lemma 2.16), and admissibility of colored sets (`exists_liftFinset_mem_apsAllFinset_of_isColored`, `mem_apsFinset_of_subset_expOf`, Prop. 2.18, Cor. 2.20), along with Figures 1–2 and Example 2.8.
3. **Shift Embeddings & Recursive Slice Characterizations (`PsiMap.lean`, `PsiShift.lean`, `RecursiveCharacterization.lean`, `SliceCounterexamples.lean`)**:
   - Develops the shift maps $\Psi_k$ (`psiFinset`) and $\psi_k$ (`EquivariantWreathPerm.psiPerm`, Def. 2.21), their injectivity (Lemma 2.24), non-homomorphism (`psiPerm_not_mul_hom`), canonical witness preservation (`psiPerm_canonicalWitness`, Thm. 2.25), exact image (`image_apsFinset_psiFinset`, Cor. 2.27), non-strict filtration (`psiFinset_image_apsFinset_subset`), and sharp strict filtration for $1 \le d$, $3 \le n$ (`psiFinsetLe_image_apsFinset_ssubset`, `psiFinset_image_apsFinset_ssubset`, Cor. 2.28).
   - Establishes the repaired $\pi_0$-slice and $\pi_{m-1}$-slice characterizations (`mem_apsFinset_iff_zeroSlice`, `apsFinsetZeroSliceEquiv`, `mem_apsFinset_iff_topSlice`) together with compiling Lean counterexamples in `SliceCounterexamples.lean` for Thm. 2.29 and Cor. 2.30.
4. **Enumerations, Polynomial/Exponential Growth & OEIS A119258 (`BinomialFormula.lean`, `Enumeration.lean`)**:
   - Proves the $\pi_0$-slice recursion (`card_apsFinset_recursion`, Thm. 2.32, for $2 \le m$ with an $m = 1$ counterexample), the alternating closed formula (`card_apsFinset_eq_apsAltSum`, Thm. 2.33), the positive closed formula (`card_apsFinset_eq_apsPositiveSum`, Cor. 2.34), total enumeration `#\APS(m, n)` with exact degree-$\lfloor (n - 1)/2 \rfloor$ polynomial growth in $m$ and $2^{\lfloor (n - 1)/2 \rfloor}$ exponential lower bound in $n$ (Cor. 2.35), recovery of `[PinSignedPermutations]` ($m = 1, 2$), the Pascal-type second recursion (`card_apsFinset_pascal_recurrence`, Thm. 2.36), verification of OEIS A119258 / Conjecture 5.1 of González et al. (2023) (`[PinSignedPermutations]`) (`apsAltSum_two_oeis_a119258_recurrence`), and Table 1 checks (`source_erratum_table1_card_apsAllFinset_eight_three`).
5. **Complex Reflection Groups, $\varepsilon$-Range, Odd Reduction & Section 1 Specializations (`ComplexReflectionAPS.lean`, `EpsilonRange.lean`, `SubmaximalEquality.lean`, `OddReduction.lean`, `ClassicalSpecializations.lean`)**:
   - Formalizes $\APS_d(m, p, n)$ (`apsComplexFinset`), normality of $G(m, p, n)$, anti-monotonicity under divisibility (`imprimitiveGroupG_anti_dvd`, `apsComplexFinset_anti_dvd`, correcting Eqs. (3.1) and (3.2)), the intermediate-value theorem for witness root-exponent sums (`exists_witness_epsilonSum_eq_of_lt`, Lemma 3.4), complement characterization, and equality $\APS_d(m, p, n) = \APS_d(m, 1, n)$ for $d < \lceil (n - 1)/2 \rceil$ and all even $n = 2r$ (`apsComplexFinset_eq_apsFinset`, `apsComplexAllFinset_two_mul_eq_apsAllFinset`).
   - Proves the odd-length complement criterion (`mem_apsComplexAllFinset_odd_of_exists_expOf_lt`, Lemma 3.8), surjectivity and bijectivity of $\Psi_{m-p}$ on odd-length complements under Section 3's standing divisibility $p \mid m$ (`image_psiFinsetLe_sdiff_odd`, Prop. 3.9, Thm. 3.10), and the alternating-sum cardinal reduction (`card_apsComplexAllFinset_odd_int_eq_altSum`, `card_apsComplexAllFinset_odd_mul_int_eq_altSum`, Cor. 3.11), plus $|G(m, p, n)| = m^n n! / p$ and all Section 1 classical group specializations ($S_n$, $B_n$, $D_n$, dihedral $D_m$, Klein four-group $V_4$).

## Source-to-Lean Correspondence

| Paper Item (`Arxiv.tex`) | Lean Module(s) | Key Declarations (`Papers.arxiv_2510_03580`) |
|:--- |:--- |:--- |
| Sec. 1 classical specializations & order $|G(m, p, n)| = m^n n!/p$ (lines 101–111) | `EquivariantWreath.lean`, `ClassicalSpecializations.lean` | `natCard_imprimitiveGroupG_of_dvd`, `imprimitiveGroupGOneOneMulEquivPerm`, `imprimitiveGroupGTwoOneMulEquivSignedPerm`, `imprimitiveGroupGTwoTwoMulEquivEvenSign`, `dihedralGroupMulEquivImprimitiveGroupG`, `isKleinFour_imprimitiveGroupG_two_two_two` |
| Sec. 1 summary equations (lines 134–162) | `Enumeration.lean`, `SubmaximalEquality.lean`, `OddReduction.lean` | `card_apsFinset_recursion`, `card_apsFinset_eq_apsAltSum`, `card_apsFinset_eq_apsPositiveSum`, `apsAltSum_two_oeis_a119258_recurrence`, `apsComplexFinset_eq_apsFinset`, `card_apsComplexFinset_odd_int_eq_altSum` |
| Sec. 2 definitions, $\I_n^m$, $|P|$, $\Pin(w)$, $\APS_d(m, n)$ (lines 171–220) | `WreathAlphabet.lean`, `EquivariantWreath.lean`, `WreathPinnacles.lean` | `wreathBaseElem`, `WreathElem`, `instLinearOrderWreathElem`, `wNormSet`, `EquivariantWreathPerm`, `imprimitiveGroupG1MulEquiv`, `EquivariantWreathPerm.pin`, `apsFinset`, `apsAllFinset` |
| Sec. 2 examples & Figs. 1–2 (Examples 2.7–2.10) | `PsiShift.lean`, `ColoredPinnacles.lean` | `example_wreath_word_three_six`, `example_canonicalWitness_three_ten`, `example_witness_five_ten`, `example_witness_four_ten_wraps`, `empty_mem_apsAllFinset_witness`, `example_inadmissible_not_mem_apsAllFinset` |
| Sec. 2.1 Lemma 2.11 & slice decomposition (lines 331–344) | `WreathAlphabet.lean`, `MaxLength.lean` | `piSlice`, `injOn_coordOf_of_mem_apsAllFinset`, `disjoint_wNormSet_piSlice_of_mem_apsAllFinset` |
| Sec. 2.1 Lemma 2.12 & Eq. (2.3) (lines 350–371) | `MaxLength.lean` | `EquivariantWreathPerm.card_pin_le`, `EquivariantWreathPerm.exists_card_pin_eq`, `apsFinset_floor_eq_apsAllFinset`, `apsFinset_ssubset_succ` |
| Sec. 2.1 Def. 2.13 & Lemma 2.16 (lines 375–518) | `Witness.lean` | `canonicalWitness`, `pin_canonicalWitness`, `epsilonSum_canonicalWitness`, `isPeakAt_canonicalWitness_iff` |
| Sec. 2.1 colored sets Prop. 2.18 & Cor. 2.20 (lines 523–557) | `ColoredPinnacles.lean` | `IsColored`, `liftFinset`, `exists_liftFinset_mem_apsAllFinset_of_isColored`, `mem_apsFinset_of_subset_expOf`, `example_colored_lift_six_thirteen`, `example_signed_sharpness_not_mem_apsAllFinset` |
| Sec. 2.1 Def. 2.21, Lemma 2.23, Lemma 2.24, Thm. 2.25, Cor. 2.27, Cor. 2.28 (lines 561–646) | `PsiMap.lean`, `PsiShift.lean` | `WreathElem.psiEmb`, `psiFinset`, `card_psiFinset`, `psiFinset_injective`, `EquivariantWreathPerm.psiPerm`, `psiPerm_not_mul_hom`, `psiPerm_canonicalWitness`, `image_apsFinset_psiFinset`, `psiFinset_image_apsFinset_subset`, `psiFinsetLe_image_apsFinset_ssubset`, `psiFinset_image_apsFinset_ssubset`, `source_erratum_apsFiltrationM_n_le_two` |
| Sec. 2.1 Eq. (2.4), Thm. 2.29, Cor. 2.30 (lines 648–725) | `TypeAPinnacles.lean`, `OrderInvariance.lean`, `RecursiveCharacterization.lean`, `SliceCounterexamples.lean` | `apsOrderFinsetEquivApsFinsetOne`, `mem_apsTypeFinset_iff_ballot`, `mem_apsFinset_iff_zeroSlice`, `apsFinsetZeroSliceEquiv`, `mem_apsFinset_iff_topSlice`, `source_erratum_{pinCharacter,corPinCharacter}_*` |
| Sec. 2.2 Thm. 2.32, Table 1, Thm. 2.33, Cor. 2.34, Cor. 2.35, Thm. 2.36 (lines 731–906) | `BinomialFormula.lean`, `Enumeration.lean` | `pCount`, `card_apsFinset_recursion`, `source_erratum_recursion_m_one_counterexample`, `source_erratum_table1_card_apsAllFinset_eight_three`, `card_apsFinset_eq_apsAltSum`, `card_apsFinset_eq_apsPositiveSum`, `card_apsAllFinset_polynomial_growth`, `two_pow_le_card_apsAllFinset_of_pos`, `card_apsFinset_pascal_recurrence`, `apsAltSum_two_oeis_a119258_recurrence`, `source_erratum_recursion2_odd_top_counterexample` |
| Sec. 3 Def. 3.3, Eq. (3.1), Eq. (3.2), Lemma 3.4, Cor. 3.5, Thm. 3.6, Cor. 3.7 (lines 912–984) | `EquivariantWreath.lean`, `ComplexReflectionAPS.lean`, `EpsilonRange.lean`, `SubmaximalEquality.lean` | `epsilonSum`, `apsComplexFinset`, `apsComplexAllFinset`, `instNormalImprimitiveWreathSubgroup`, `imprimitiveGroupG_anti_dvd`, `apsComplexFinset_anti_dvd`, `source_erratum_{nestedgroups,APSinclusion}_counterexample`, `epsilonSum_le_epsilonSum_canonicalWitness`, `exists_witness_epsilonSum_eq_of_lt`, `mem_apsAllFinset_sdiff_apsComplexAllFinset_iff`, `apsComplexFinset_eq_apsFinset`, `apsComplexAllFinset_two_mul_eq_apsAllFinset` |
| Sec. 3 Lemma 3.8, Prop. 3.9, Thm. 3.10, Cor. 3.11 (lines 989–1050) | `SubmaximalEquality.lean`, `OddReduction.lean` | `mem_apsComplexAllFinset_odd_of_exists_expOf_lt`, `expOf_ge_sub_of_mem_sdiff_odd`, `exists_psiFinsetLe_eq_of_mem_sdiff_odd`, `image_psiFinsetLe_sdiff_odd`, `image_psiFinset_sdiff_odd`, `card_apsComplexAllFinset_odd_int_eq_altSum`, `card_apsComplexAllFinset_odd_mul_int_eq_altSum`, `odd_reduction_not_dvd_counterexample` |

## Formalization Notes & Notes

Eight statement discrepancies (Example 2.8 / Example 2.15, strictness in Corollary 2.28 for $n \le 2$, Theorem 2.29, Corollary 2.30, Theorem 2.32 at $m = 1$, Table 1 at $(8, 3)$, Theorem 2.36 at the odd-length top boundary $d = \lfloor (n-1)/2 \rfloor$, and reversed inclusions Equations (3.1)/(3.2)) together with formalization notes are documented with compiling Lean 4 counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv-2510.03580/WreathAlphabet.lean` | 419 |
| `Papers/arxiv-2510.03580/EquivariantWreath.lean` | 641 |
| `Papers/arxiv-2510.03580/WreathPinnacles.lean` | 482 |
| `Papers/arxiv-2510.03580/TypeAPinnacles.lean` | 574 |
| `Papers/arxiv-2510.03580/OrderInvariance.lean` | 717 |
| `Papers/arxiv-2510.03580/MaxLength.lean` | 380 |
| `Papers/arxiv-2510.03580/Witness.lean` | 626 |
| `Papers/arxiv-2510.03580/ColoredPinnacles.lean` | 555 |
| `Papers/arxiv-2510.03580/PsiMap.lean` | 422 |
| `Papers/arxiv-2510.03580/PsiShift.lean` | 543 |
| `Papers/arxiv-2510.03580/RecursiveCharacterization.lean` | 690 |
| `Papers/arxiv-2510.03580/SliceCounterexamples.lean` | 345 |
| `Papers/arxiv-2510.03580/BinomialFormula.lean` | 498 |
| `Papers/arxiv-2510.03580/Enumeration.lean` | 423 |
| `Papers/arxiv-2510.03580/ComplexReflectionAPS.lean` | 590 |
| `Papers/arxiv-2510.03580/EpsilonRange.lean` | 701 |
| `Papers/arxiv-2510.03580/SubmaximalEquality.lean` | 419 |
| `Papers/arxiv-2510.03580/OddReduction.lean` | 457 |
| `Papers/arxiv-2510.03580/ClassicalSpecializations.lean` | 460 |
| `Papers/arxiv-2510.03580.lean` | 109 |
| **Total (`Papers/arxiv-2510.03580*`)** | **10,051** |
