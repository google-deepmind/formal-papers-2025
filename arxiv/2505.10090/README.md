# Formalization of *Sombor index of clean graphs* (`arXiv:2505.10090`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies and implicit hypotheses identified while formalizing M. Badie, R. Nikandish, and M. Pirniia, *"Sombor index of clean graphs"*, `arXiv:2505.10090` (staged TeX source `sombor_index_clean_graph.tex`, dated `2025-06-09`).

---

### 1. Small Exponents $\alpha \in \{1, 2\}$ in Lemma 2.4 ($n = 2^\alpha$)

- **Source location (`arXiv:2505.10090`, `sombor_index_clean_graph.tex`)**:
  - Section 2, Lemma 2.4 (lines 198–204; note that the source TeX reuses the same internal label for both Lemma 2.4 and Lemma 2.5): *"Let $n = 2^\alpha$, where $\alpha$ is a positive integer. Then $SO(Cl_2(\mathbb{Z}_n)) = \frac{\phi(n) - 4}{2}\sqrt{2}$."*
- **Mathematical note**:
  The proof begins with *"If $\alpha = 1, 2$, then there is nothing to prove. So let $\alpha \ge 3$,"* and then applies $|U'(\mathbb{Z}_{2^\alpha})| = 4$, which by Lemma 2.2 (lines 156–165) holds when $\alpha \ge 3$. For $\alpha = 1$ ($n = 2$) and $\alpha = 2$ ($n = 4$), every unit of $\mathbb{Z}_n$ is self-inverse ($|U'(\mathbb{Z}_2)| = 1 = \phi(2)$ and $|U'(\mathbb{Z}_4)| = 2 = \phi(4)$), so $Cl_2(\mathbb{Z}_n)$ has empty edge set and $SO(Cl_2(\mathbb{Z}_n)) = 0$. However, in real arithmetic the expression $\frac{\phi(n) - 4}{2}\sqrt{2}$ evaluates to $-\frac{3}{2}\sqrt{2} < 0$ at $\alpha = 1$ and to $-\sqrt{2} < 0$ at $\alpha = 2$. (At $\alpha = 1$, $Cl_2(\mathbb{Z}_2) \cong K_1$ has a single vertex $(1, 1)$ and is also connected.)
- **Counterexamples in Lean (`Papers/arxiv_2505_10090/PrimePowerSombor.lean`)**:
  - `Papers.arxiv_2505_10090.connected_cleanGraph₂_zmod_two`, `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_two_eq_zero`, and `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_two_ne_formula` verify on `ZMod 2` ($\alpha = 1$) that $Cl_2(\mathbb{Z}_2)$ is connected, $SO(Cl_2(\mathbb{Z}_2)) = 0$, and $SO(Cl_2(\mathbb{Z}_{2^1})) \ne \frac{\phi(2^1) - 4}{2}\sqrt{2}$.
  - `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_four_eq_zero` and `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_four_ne_formula` verify the analogous discrepancy on `ZMod 4` ($\alpha = 2$).
- **Amended statements (`Papers/arxiv_2505_10090/PrimePowerSombor.lean`)**:
  - `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_two_pow_of_three_le` and `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_eq_two_pow_of_three_le` prove $SO(Cl_2(\mathbb{Z}_{2^\alpha})) = \frac{\phi(2^\alpha) - 4}{2}\sqrt{2}$ for all $\alpha \ge 3$.
  - `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_two_pow` and `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_two_pow_eq_max` prove for all $\alpha \ge 1$ that $SO(Cl_2(\mathbb{Z}_{2^\alpha})) = 0$ if $\alpha \le 2$ and $\frac{\phi(2^\alpha) - 4}{2}\sqrt{2}$ if $\alpha \ge 3$ (equivalently $\max\!\left(0, \frac{\phi(2^\alpha) - 4}{2}\sqrt{2}\right)$, and uniformly $\frac{\phi(p^\alpha) - |U'(\mathbb{Z}_{p^\alpha})|}{2}\sqrt{2}$ across all prime powers via `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_prime_pow`).

---

### 2. Support-Dependent Idempotent Orthogonality and Fiber-Internal Edges in Theorem 2.1 and Example 2.2

- **Source location (`arXiv:2505.10090`, `sombor_index_clean_graph.tex`)**:
  - Section 2, Theorem 2.1 (lines 375–581, including Table 2 on lines 399–512 and the degree list on line 520).
  - Section 2, Example 2.2 (lines 584–598, evaluating $n = 30$).
- **Mathematical note**:
  Under the Chinese Remainder isomorphism $\mathbb{Z}_n \cong \prod_{i=1}^k \mathbb{Z}_{p_i^{\alpha_i}}$ ($k \ge 2$, distinct primes $p_i$, positive exponents $\alpha_i$), nonzero idempotents $e_A \in Id^*(\mathbb{Z}_n)$ correspond bijectively to nonempty subsets $\emptyset \ne A \subseteq \{1, \dots, k\}$, with $e_A e_B = 0$ if and only if $A \cap B = \emptyset$. Two discrepancies arise in the proof and formula of Theorem 2.1:
  1. **Internal edges within non-identity fibers ($k \ge 2$)**: Cases (1)–(4) in the proof of Theorem 2.1 (lines 524–560) sum the edges inside $V_1$ and the edges between distinct fibers $V_i \ne V_j$, omitting the $\frac{\phi(n) - r}{2}$ edges *inside* each non-identity fiber $V_i$ ($2 \le i \le 2^k - 1$). When $k = 2$, Lemma 2.5 (lines 231–354, Cases (4)–(5)) includes those internal edges and is exact for all $n = p^\alpha q^\beta$ ($p \ne q$), whereas Theorem 2.1 agrees with Lemma 2.5 when $\phi(n) = r$ (namely $n \in \{6, 12, 24\}$, including Example 2.1) and falls short by $\sqrt{2}(\phi(n) - r)(2 + \phi(n))$ whenever $\phi(n) > r$.
  2. **Orthogonal-idempotent multiplicities for $k \ge 3$**: Table 2 and Cases (3)–(4) partition $V_2, \dots, V_{2^k - 1}$ into $2^{k-1} - 1$ complementary pairs $(e, 1 - e)$ and treat every other pair of fibers as having $e_i e_j \ne 0$, asserting on line 520 that $\deg(v) \in \{2^k - 2, 2^k - 1, 2^k - 3 + \phi(n), 2^k - 2 + \phi(n)\}$. When $k \ge 3$, an idempotent $e_A$ of support cardinality $|A| = t \in \{1, \dots, k\}$ is orthogonal to $2^{k - t} - 1$ nonzero idempotents (the nonempty subsets of $\{1, \dots, k\} \setminus A$), which exceeds $1$ whenever $1 \le t \le k - 2$. Consequently, the degree of $(e_A, u)$ is
     \[
       d_t' = (2^{k - t} - 1)(\phi(n) - 1) + 2^k - 2 \quad (u \in U'(\mathbb{Z}_n)),
       \qquad
       d_t'' = (2^{k - t} - 1)(\phi(n) - 1) + 2^k - 1 \quad (u \in U''(\mathbb{Z}_n)).
     \]
     In Example 2.2 ($n = 30 = 2 \cdot 3 \cdot 5$, $k = 3$, $\phi(30) = 8$, $r = 4$; note line 585 writes $r = 8$ before substituting $r = 4$ on line 588, and line 596 simplifies $24\sqrt{245}$ as $28\sqrt{5}$ rather than $168\sqrt{5}$), the idempotent $6 \in Id^*(\mathbb{Z}_{30})$ ($t = 1$) satisfies $6 \cdot 10 \equiv 6 \cdot 15 \equiv 6 \cdot 25 \equiv 0 \pmod{30}$ and gives vertices of degrees $27$ and $28$ outside $\{6, 7, 13, 14\}$.
- **Counterexamples in Lean (`Papers/arxiv_2505_10090/GeneralSombor.lean`)**:
  - For $k = 2$ ($n = 10 = 2 \cdot 5$, $\phi(10) = 4$, $r = 2$): `Papers.arxiv_2505_10090.connected_cleanGraph₂_zmod_ten`, `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_ten`, and `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_ten_ne_paperTheoremFormula` show that $Cl_2(\mathbb{Z}_{10})$ is connected and $SO(Cl_2(\mathbb{Z}_{10})) = 59\sqrt{2} + 12\sqrt{5} + 4\sqrt{29} + 8\sqrt{61}$, exceeding the stated Theorem 2.1 expression by $12\sqrt{2}$.
  - For $k = 3$ ($n = 30 = 2 \cdot 3 \cdot 5$, $\phi(30) = 8$, $r = 4$): `Papers.arxiv_2505_10090.connected_cleanGraph₂_zmod_thirty`, `Papers.arxiv_2505_10090.exists_degree_cleanGraph₂_zmod_thirty_eq_twentySeven`, `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_thirty_ne_paperTheoremFormula`, and `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_thirty_ne_example_display` verify that $Cl_2(\mathbb{Z}_{30})$ is connected, contains a vertex of degree $27 \notin \{6, 7, 13, 14\}$, and has Sombor index strictly distinct from both the stated Theorem 2.1 formula and the displayed value in Example 2.2.
- **Amended statements (`Papers/arxiv_2505_10090/GeneralSombor.lean`)**:
  - `Papers.arxiv_2505_10090.degree_cleanGraph₂_zmod` proves the exact support-cardinality degree formula for every vertex of $Cl_2(\mathbb{Z}_n)$.
  - `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod`, `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_prod_prime_pow`, and `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_two_pow_mul_prod_odd_prime_pow` prove the exact closed-form formula (`Papers.arxiv_2505_10090.cleanGraph₂SomborClosedForm`) for $SO(Cl_2(\mathbb{Z}_n))$ across all prime-power factorizations.
  - `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_eq_paperTheoremFormula_add_of_card_eq_two` and `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_eq_paperTheoremFormula_of_totient_eq` prove the exact $k = 2$ difference identity and confirm equality with the stated Theorem 2.1 expression whenever $k = 2$ and $\phi(n) = r$.
  - `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_thirty` proves the exact radical evaluation for Example 2.2:
    \[
      SO(Cl_2(\mathbb{Z}_{30})) = 3230\sqrt{2} + 1092\sqrt{5} + 84\sqrt{17} + 240\sqrt{37} + 36\sqrt{85} + 12\sqrt{205} + 72\sqrt{898} + 48\sqrt{953} + 96\sqrt{1513}.
    \]

---

### 3. Implicit Factorization Hypotheses in Lemmas 2.1, 2.2, 2.5, and Theorem 2.1

- **Positive exponents (`0 < α i`) and distinct primes (`Function.Injective p`)**: The paragraph introducing Section 2 states that $n = \prod_{i=1}^k p_i^{\alpha_i}$ with distinct primes $p_i$ and *"non-negative integers"* $\alpha_i$. Because a zero exponent ($\alpha_i = 0$) contributes a trivial factor $p_i^0 = 1$ rather than a distinct prime factor of $n$, the counts $|Id(\mathbb{Z}_n)| = 2^k$ (Lemma 2.1), $|U'(\mathbb{Z}_n)| \in \{2^k, 2^{k+1}, 2^{k+2}\}$ (Lemma 2.2), and the general formula in Theorem 2.1 require positive exponents $\alpha_i > 0$ (in addition to `Function.Injective p` for distinctness). The Lean formalization makes `hα : ∀ i, 0 < α i` and `hinj : Function.Injective p` explicit in the prime-power product statements (while also providing unconditional `Nat.primeFactors`-based statements for arbitrary `n ≠ 0`).
- **Distinct primes (`p ≠ q`) in Lemma 2.5**: Lemma 2.5 states its six-term formula for $n = p^\alpha q^\beta$ with primes $p, q$ and positive integers $\alpha, \beta$, implicitly assuming $p \ne q$ so that $|Id^*(\mathbb{Z}_n)| = 2^2 - 1 = 3$ (when $p = q$, $n = p^{\alpha + \beta}$ is a single prime power with $|Id^*(\mathbb{Z}_n)| = 1$). The Lean formalization (`Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_mul_prime_pow`, `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_prime_pow_mul_prime_pow`) records `hpq : p ≠ q` explicitly.

## Source & Attribution

- **Title**: Sombor index of clean graphs
- **Authors**: M. Badie, R. Nikandish, and M. Pirniia
- **Copyright**: Copyright © 2025 M. Badie, R. Nikandish, and M. Pirniia (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2505.10090 (`arXiv:2505.10090v2`, staged TeX source `sombor_index_clean_graph.tex`, dated `2025-06-09`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original source work is provided under CC BY 4.0 without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2505_10090.lean` and `Papers/arxiv_2505_10090/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from the source preprint, translating its mathematical definitions, lemmas, theorems, examples, and proofs into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, lemmas, theorems, and worked examples of Badie, Nikandish, and Pirniia (`arXiv:2505.10090`, `sombor_index_clean_graph.tex`, dated `2025-06-09`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using no external megatheorem axioms and assuming no open conjectures:

1. **Clean Graphs of Commutative Rings (Section 1)**: On arbitrary commutative rings and semirings $R$, we formalize the subsets $Id(R)$, $Id^*(R) = Id(R) \setminus \{0\}$, $U(R)$, $U'(R) = \{u \in R : u^2 = 1\}$, and $U''(R) = U(R) \setminus U'(R)$, the clean graph $Cl(R)$ (`Papers.arxiv_2505_10090.cleanGraph`), the nonzero-idempotent clean graph $Cl_2(R)$ (`Papers.arxiv_2505_10090.cleanGraph₂`), its canonical isomorphism with the induced subgraph of $Cl(R)$ on $Id^*(R) \times U(R)$ (`Papers.arxiv_2505_10090.cleanGraph₂IsoInduce`), ring-isomorphism functoriality (`cleanGraphIso`, `cleanGraph₂Iso`), and the Sombor index $SO(G) = \sum_{uv \in E(G)} \sqrt{\deg(u)^2 + \deg(v)^2}$ (`SimpleGraph.somborIndex` from `PaperLib.Combinatorics.TopologicalIndex.Degree`).
2. **Idempotent and Self-Inverse Counts in $\mathbb{Z}_n$ (Section 2, Lemmas 2.1–2.2)**: Using a finite-product Chinese Remainder isomorphism (`Papers.arxiv_2505_10090.primePowPiRingEquiv`), we prove that $|Id(\mathbb{Z}_n)| = 2^k$ for $n = \prod_{i=1}^k p_i^{\alpha_i}$ (`Papers.arxiv_2505_10090.zmod_card_idempotents`, `Papers.arxiv_2505_10090.zmod_card_idempotents_of_eq_prod_prime_pow`) and establish the three-branch formula $|U'(\mathbb{Z}_n)| \in \{2^k, 2^{k+1}, 2^{k+2}\}$ for $n = 2^m \prod_{i=1}^k p_i^{\alpha_i}$ (`Papers.arxiv_2505_10090.zmod_card_selfInverseSet`, `Papers.arxiv_2505_10090.zmod_card_selfInverseSet_of_eq_two_pow_mul_prod_odd_prime_pow`).
3. **Prime-Power and Two-Prime-Power Sombor Indices (Section 2, Lemmas 2.3–2.5 & Example 2.1)**: We prove $SO(Cl_2(\mathbb{Z}_{p^\alpha})) = \frac{\phi(n) - 2}{2}\sqrt{2}$ for odd primes $p$ (`Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_odd_prime_pow`), prove $SO(Cl_2(\mathbb{Z}_{2^\alpha})) = \frac{\phi(n) - 4}{2}\sqrt{2}$ for $\alpha \ge 3$ together with the $\alpha \in \{1, 2\}$ boundary evaluation $SO(Cl_2(\mathbb{Z}_{2^\alpha})) = 0$ (`Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_two_pow`), establish the exact six-term formula for $SO(Cl_2(\mathbb{Z}_{p^\alpha q^\beta}))$ for distinct primes $p \ne q$ (`Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_mul_prime_pow`), and verify $SO(Cl_2(\mathbb{Z}_{24})) = 16\sqrt{85} + 576\sqrt{2}$ (`Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_twentyFour`).
4. **General Modulus Sombor Index Formula & $n = 30$ Evaluation (Section 2, Theorem 2.1 & Example 2.2)**: Accounting for the support cardinality $t = |\mathrm{supp}(e)| \in \{1, \dots, k\}$ of each nonzero idempotent $e \in Id^*(\mathbb{Z}_n)$—which is orthogonal to $2^{k - t} - 1$ nonzero idempotents—and for internal edges within every idempotent fiber, we prove the exact closed-form formula for $SO(Cl_2(\mathbb{Z}_n))$ for all positive integers $n = \prod_{i=1}^k p_i^{\alpha_i}$ (`Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod`, `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_prod_prime_pow`, `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_two_pow_mul_prod_odd_prime_pow`) and evaluate $SO(Cl_2(\mathbb{Z}_{30}))$ in simplified radical form (`Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_thirty`). Statement discrepancies in Lemma 2.4 (at $\alpha \in \{1, 2\}$) and in Theorem 2.1 / Example 2.2 are documented with machine-checked counterexamples in `## Formalization Notes`.

## Module Structure & Source Correspondence

| Module | Source Location (`sombor_index_clean_graph.tex`) | Principal Lean Declarations (inside `Papers.arxiv_2505_10090`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2505_10090/CleanGraph.lean` | §1 definitions (lines 134–141) & functoriality | `idempotents`, `nonzeroIdempotents`, `unitSet`, `selfInverseSet`, `nonSelfInverseUnits`, `cleanGraph`, `cleanGraph₂`, `cleanGraph₂IsoInduce`, `cleanGraphIso`, `cleanGraph₂Iso`, `somborIndex_cleanGraph_eq`, `somborIndex_cleanGraph₂_eq` |
| `Papers/arxiv_2505_10090/ProductCleanGraph.lean` | §2 product-of-local-rings structure, degrees & connectedness | `piIdempotentsEquivFinset`, `pi_card_idempotents`, `piNonzeroIdempotentsEquivNonemptyFinset`, `pi_card_nonzeroIdempotents`, `piSelfInverseSetEquiv`, `pi_card_selfInverseSet`, `cleanDegreeSelfInv`, `cleanDegreeNonSelfInv`, `degree_cleanGraph₂_pi`, `connected_cleanGraph₂_pi` |
| `Papers/arxiv_2505_10090/ProductSombor.lean` | §2 block-partition master Sombor index formula | `somborIndex_cleanGraph₂_pi` |
| `Papers/arxiv_2505_10090/PrimePowerArithmetic.lean` | §2 Chinese Remainder & self-inverse arithmetic underlying Lemmas 2.1–2.4 & Theorem 2.1 | `chineseRemainderFinset`, `chineseRemainderFin`, `primePowPiRingEquiv`, `primePowFinRingEquiv`, `mul_self_eq_one_iff_of_odd_prime_pow`, `mul_self_eq_one_iff_two_pow_of_three_le`, `card_mul_self_eq_one_two_pow`, `selfInverseCount`, `card_mul_self_eq_one`, `natCard_mul_self_eq_one_two_pow_mul_prod_odd_prime_pow` |
| `Papers/arxiv_2505_10090/PrimePowerSombor.lean` | §2 Lemmas 2.1–2.5 & Example 2.1 (lines 149–373) | `zmod_card_idempotents`, `zmod_card_idempotents_of_eq_prod_prime_pow`, `zmod_card_selfInverseSet`, `zmod_card_selfInverseSet_of_eq_two_pow_mul_prod_odd_prime_pow`, `somborIndex_cleanGraph₂_zmod_odd_prime_pow`, `somborIndex_cleanGraph₂_zmod_two_pow_of_three_le`, `somborIndex_cleanGraph₂_zmod_two_pow`, `somborIndex_cleanGraph₂_zmod_mul_prime_pow`, `somborIndex_cleanGraph₂_zmod_twentyFour` |
| `Papers/arxiv_2505_10090/GeneralSombor.lean` | §2 Theorem 2.1 & Example 2.2 (lines 374–598) | `connected_cleanGraph₂_zmod`, `degree_cleanGraph₂_zmod`, `cleanGraph₂SomborClosedForm`, `somborIndex_cleanGraph₂_zmod`, `somborIndex_cleanGraph₂_zmod_prod_prime_pow`, `somborIndex_cleanGraph₂_zmod_two_pow_mul_prod_odd_prime_pow`, `paperTheoremFormula`, `somborIndex_cleanGraph₂_zmod_ten`, `somborIndex_cleanGraph₂_zmod_thirty` |
| `Papers/arxiv_2505_10090.lean` | Paper umbrella re-exporting all 6 modules | Re-exports all modules above |
