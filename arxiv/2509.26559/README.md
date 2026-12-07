# Congruences Relating Regular Partition Functions, a Generalized Tau Function, and Partition Function Weighted Composition Sums

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a Generalized Tau Function and Partition Function Weighted Composition Sums*, `arXiv:2509.26559`.

## Source & Attribution

- **Title**: *Congruences Relating Regular Partition Functions, a Generalized Tau Function and Partition Function Weighted Composition Sums*
- **Author(s)**: S. Sriram, A. David Christopher
- **Copyright**: Copyright © 2025 S. Sriram, A. David Christopher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.26559 (`arXiv:2509.26559v1`); INTEGERS Vol 24 (2024) #A39
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, theorem, proposition, lemma, remark identity, and corollary in Sections 1–4 of `arXiv:2509.26559` — including the classical congruences of Ramanujan, Mordell, Ewell, Wilton, and Glaisher invoked in the paper's proofs — is formalized inside `namespace Papers.arxiv_2509_26559` and exported through [`Papers/arxiv-2509.26559.lean`](Papers/arxiv_2509_26559/).

Four minor statement discrepancies in the compiled preprint (three modulus/residue pairings in Proposition 2.5 and a $+1$ generating-series index shift in Theorems 3.19–3.21, Theorems 3.26/3.28/3.29 & Corollary 3.27, and Theorem 4.2) are accompanied by compiling counterexamples and repaired theorems; see `## Formalization Notes` below for full details.

## Module Overview

| Module | Paper Coverage | Main Formalized Content |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2509_26559/Defs.lean) | Section 1 & shared carriers | Euler's pentagonal coefficients `eulerOmega`; generalized tau function `tauGen k n` via units in $\mathbb{Z}\llbracket X \rrbracket^\times$ (`tauGen 24 n = ModularForm.ramanujanTau n`); formal logarithmic derivatives; $t$-regular partition counts `Nat.Partition.regularPartitionCount` and generating series; frequency-restricted (`freqRestrictedCount`) and distinct (`Nat.Partition.distincts`) partition counts; weak compositions `Finset.CountingToolbox.weakCompositions`; `intModRemainder`; `padicValNat`; Frobenius `expand` identities in $(\mathbb{Z}/p\mathbb{Z})\llbracket X \rrbracket$. |
| [`LogDeriv.lean`](Papers/arxiv_2509_26559/LogDeriv.lean) | Section 2 (Subsections 2.1–2.2) | Pentagonal convolution and $\sigma_1$-recurrence for $n\,\tau_k(n + 1)$; prime-$(k-1)$ pentagonal-avoidance divisibility (Proposition 2.1), Remark 2.2 ($\tau(5) \equiv 0 \pmod{23}$), and Mordell's congruence $\tau(23n + m) \equiv 0 \pmod{23}$; divisor congruences $n\,\tau_k(n + 1) \equiv 0 \pmod{\lvert k \rvert}$ and $\tau_k(\lvert k \rvert m + dr + 1) \equiv 0 \pmod{\lvert k \rvert / d}$ (Propositions 2.3–2.4); $k = 24$ congruences for $\tau(n)$ (Proposition 2.5, including $\tau(8k + 7) \equiv 0 \pmod{8}$, counterexamples to items (2), (4), (5), and sharp repaired congruences). |
| [`BinomialParity.lean`](Papers/arxiv_2509_26559/BinomialParity.lean) | Section 3 intro & Subsection 3.1 | Binomial-coefficient partition-sum representations of $\tau_k(n + 1)$ and $\tau_{-k}(n + 1)$ (Theorem 3.3); general parity criterion $\tau_k(n + 1) \equiv F_A(n) \pmod{2}$ (Theorem 3.5); parity of $R_4(n)$ via triangular numbers and Ewell's odd-square characterization `Odd (ModularForm.ramanujanTau n) ↔ ∃ m, n = (2 * m + 1) ^ 2` (Theorem 3.6, Remarks 3.7–3.8); parity congruences for $\tau_{2k}(2n)$, $\tau_{14}(2n + 1)$, and $\tau_6(2n + 1)$ (Remark 3.9, Theorem 3.10); Glaisher's binomial parity and $R_{2^s}(n) \equiv \tau_{2^s - 1}(n + 1) \pmod{2}$ (Theorem 3.11). |
| [`TauModuli.lean`](Papers/arxiv_2509_26559/TauModuli.lean) | Subsection 3.2 & Subsection 3.4 ($R_9$) | Proofs of $\tau(n) \equiv n\,\sigma_1(n) \pmod{3}$, $\tau(4n) \equiv \tau(n) \pmod{3}$, and $\tau(n) \equiv n\,\sigma_1(n) \pmod{5}$; congruences for $\tau(n + 1)$ modulo $3, 5, 7, 11, 13, 17, 19, 23, 25$ and divisor-sum corollaries for $R_9(n)$ and $R_{25}(n)$ (Theorems 3.12–3.23, with counterexamples at $n = 1$ and repaired statements for Theorems 3.19–3.21); recursive congruence $R_9(4n + 1) \equiv R_9(n) \pmod{3}$ and closed-form geometric progressions (Theorem 3.30, Corollary 3.31). |
| [`PrimeModuli.lean`](Papers/arxiv_2509_26559/PrimeModuli.lean) | Subsection 3.3 & Subsection 3.4 ($R_p$) | Prime-power congruence $\tau_{p^s}(n + 1) \pmod{p}$ (Theorem 3.24); $p$-adic valuations and congruences modulo $p$ for $\tau_{2p}(n + 1)$, $\tau_{2p + 1}(n + 1)$, and $\tau_{p^2 + 1}(n + 1)$ plus the $p \nmid n$ vanishing corollary (Theorems 3.26, 3.28, 3.29 and Corollary 3.27, with counterexamples at $p = 3$ to the unshifted $n + 1$ formulations); prime-regular partition congruence $R_p(n) \equiv \tau_{p - 1}(n + 1) \pmod{p}$ (Theorem 3.32). |
| [`CompositionSums.lean`](Papers/arxiv_2509_26559/CompositionSums.lean) | Section 4 | Prime-modulus congruence for $\binom{n + k}{k}$ (Lemma 4.1); prime-modulus congruences for $\tau_{-k}(n + 1)$ and $k$-part partition-weighted weak composition sums $\sum_{a_1 + \cdots + a_k = n} p(a_1) \cdots p(a_k)$ (Theorem 4.2, with counterexamples at $(k, l, n) = (2, 3, 1)$ and both equivalent repaired forms); modulo-$3$ two-part partition convolution (Corollary 4.3); vanishing criterion for $(l - 3)$-part sums modulo primes $l \ge 5$ (Corollary 4.4); Ramanujan's congruence $\tau(7n) \equiv 0 \pmod{7}$ (Corollary 4.5); concrete non-vacuity checks at $l = 7$, $l = 11$, and powers of $7$. |

## Formalization Notes

During formalization in Lean 4, four minor statement discrepancies were identified in the compiled LaTeX source (`manuscript-new.tex`, `arXiv:2509.26559`). In each case, the underlying generating-series proof in the paper is sound, and we formalize both an explicit counterexample to the printed indexing or modulus pairing (under all standing and local assumptions of the statement) and the sharp repaired theorem corresponding to the proof.

### 1. Proposition 2.5, Items (2), (4), and (5) (`manuscript-new.tex`, lines 210–219)

- **Source location**: Section 2, Subsection 2.2, Proposition 2.5 (`manuscript-new.tex:210`–219) for $k = 24$.
- **Printed statements**:
  - Item (2) (`manuscript-new.tex:214`): for every integer $m \ge 0$, $\tau(24m + r + 1) \equiv 0 \pmod{12}$ for each $r \in \{4, 20\}$.
  - Item (4) (`manuscript-new.tex:216`): for every integer $m \ge 0$, $\tau(24m + r + 1) \equiv 0 \pmod{6}$ for each $r \in \{8, 16\}$.
  - Item (5) (`manuscript-new.tex:217`): for every integer $m \ge 0$, $\tau(24m + 13) \equiv 0 \pmod{4}$.
  (Note that Item (1) on line 213 and Item (3) on line 215 hold verbatim as printed, including $r = 6$ in Item (3) since $\tau(8k + 7) \equiv 0 \pmod{8}$.)
- **Explanation**: The general divisor congruence for $k = 24$ gives $\tau_{24}(24m + dr + 1) \equiv 0 \pmod{24/d}$ when $d \mid 24$, $1 \le d < 24$, and $\gcd(r, 24/d) = 1$. Items (2), (4), and (5) pair the residue classes $dr$ for $d = 4, 8, 12$ with the moduli $24/d'$ for $d' = 2, 4, 6$:
  - At $m = 0, r = 4$, $\tau(5) = 4830 \equiv 6 \not\equiv 0 \pmod{12}$.
  - At $m = 0, r = 8$, $\tau(9) = -113643 \equiv 3 \not\equiv 0 \pmod{6}$.
  - At $m = 0$, $\tau(13) = -577738 \equiv 2 \not\equiv 0 \pmod{4}$.
- **Lean counterexamples** (`Papers/arxiv-2509.26559/LogDeriv.lean`):
  - `Papers.arxiv_2509_26559.not_ramanujanTau_mod_twelve_prop25_two` (via `ramanujanTau_five`)
  - `Papers.arxiv_2509_26559.not_ramanujanTau_mod_six_prop25_four` (via `ramanujanTau_nine`)
  - `Papers.arxiv_2509_26559.not_ramanujanTau_mod_four_prop25_five` (via `ramanujanTau_thirteen`)
- **Lean repaired statements** (`Papers/arxiv-2509.26559/LogDeriv.lean`):
  - Divisor $d = 2$ (modulus $12$, $dr \in \{2, 10, 14, 22\}$): `Papers.arxiv_2509_26559.ramanujanTau_twentyFour_mul_add_one_mod_twelve`
  - Divisor $d = 4$ (modulus $6$, $dr \in \{4, 20\}$): `Papers.arxiv_2509_26559.ramanujanTau_twentyFour_mul_add_one_mod_six`
  - Divisor $d = 6$ (modulus $4$, $dr \in \{6, 18\}$): `Papers.arxiv_2509_26559.ramanujanTau_twentyFour_mul_add_one_mod_four`
  - Divisor $d = 8$ (modulus $3$, $dr \in \{8, 16\}$): `Papers.arxiv_2509_26559.ramanujanTau_twentyFour_mul_add_one_mod_three`
  - Divisor $d = 12$ (modulus $2$, $dr = 12$): `Papers.arxiv_2509_26559.ramanujanTau_twentyFour_mul_add_thirteen_mod_two`

### 2. Theorems 3.19, 3.20, and 3.21 Modulo $13$, $17$, and $19$ (`manuscript-new.tex`, lines 611–689)

- **Source location**: Section 3, Subsection 3.2, Theorem 3.19 (`manuscript-new.tex:611`–636), Theorem 3.20 (`manuscript-new.tex:637`–662), and Theorem 3.21 (`manuscript-new.tex:663`–689) in `arXiv:2509.26559`.
- **Printed statements**: For a positive integer $n$ and $(p, k) \in \{(13, 11), (17, 7), (19, 5)\}$,
  $$\tau(n + 1) \equiv \sum_{n = p\,\frac{3r^2 \pm r}{2} + s} (-1)^r \tau_k(s) \pmod{p}.$$
- **Explanation**: Definition 1.1 (`manuscript-new.tex:122`–127) includes a leading factor of $q$:
  $$q \prod_{m=1}^{\infty} (1 - q^m)^k = \sum_{s=1}^{\infty} \tau_k(s) q^s, \qquad \prod_{m=1}^{\infty} (1 - q^m)^k = \sum_{s=0}^{\infty} \tau_k(s + 1) q^s.$$
  Consequently, extracting the $q^n$-coefficient of $\prod_{m=1}^{\infty} (1 - q^m)^k (1 - q^{pm})$ yields $\tau_k(s + 1)$ (rather than $\tau_k(s)$) over $p\,\frac{3r^2 \pm r}{2} + s = n$, or equivalently $\tau_k(s)$ over $p\,\frac{3r^2 \pm r}{2} + s = n + 1$. At the positive integer $n = 1$, $\tau(2) = -24$, whereas the unshifted sum has the single nonzero term $(r, s) = (0, 1)$ giving $(-1)^0 \tau_k(1) = 1$, and $-24 \not\equiv 1 \pmod{p}$ for $p \in \{13, 17, 19\}$ since $p \nmid 25$.
- **Lean counterexamples** (`Papers/arxiv-2509.26559/TauModuli.lean`):
  - `Papers.arxiv_2509_26559.not_ramanujanTau_succ_modEq_thirteen_unshifted`
  - `Papers.arxiv_2509_26559.not_ramanujanTau_succ_modEq_seventeen_unshifted`
  - `Papers.arxiv_2509_26559.not_ramanujanTau_succ_modEq_nineteen_unshifted`
- **Lean repaired statements** (`Papers/arxiv-2509.26559/TauModuli.lean`, in both equivalent indexings):
  - `Papers.arxiv_2509_26559.ramanujanTau_succ_modEq_thirteen` and `Papers.arxiv_2509_26559.ramanujanTau_succ_modEq_thirteen_shifted_sum`
  - `Papers.arxiv_2509_26559.ramanujanTau_succ_modEq_seventeen` and `Papers.arxiv_2509_26559.ramanujanTau_succ_modEq_seventeen_shifted_sum`
  - `Papers.arxiv_2509_26559.ramanujanTau_succ_modEq_nineteen` and `Papers.arxiv_2509_26559.ramanujanTau_succ_modEq_nineteen_shifted_sum`

### 3. Theorems 3.26, 3.28, 3.29 and Corollary 3.27 (`manuscript-new.tex`, lines 799–905)

- **Source location**: Section 3, Subsection 3.3, Theorem 3.26 (`manuscript-new.tex:799`–828), Corollary 3.27 (`manuscript-new.tex:829`–833), Theorem 3.28 (`manuscript-new.tex:834`–873), and Theorem 3.29 (`manuscript-new.tex:874`–905) in `arXiv:2509.26559`.
- **Printed statements**: For an odd prime $p$, the displayed equations on lines 801, 837, and 877 index the right-hand sums for $\tau_{2p}(n + 1)$, $\tau_{2p + 1}(n + 1)$, and $\tau_{p^2 + 1}(n + 1)$ modulo $p$ by $n + 1 = \dots$, and Corollary 3.27 (lines 830–832) assumes $p \nmid n + 1$.
- **Explanation**: Each proof expands $\sum_{n=0}^{\infty} \tau_k(n + 1) q^n = \prod_{m=1}^{\infty} (1 - q^m)^k$ modulo $p$, so the $q^n$-coefficient on the left is $\tau_k(n + 1)$ while the $q^n$-coefficient of the Euler product on the right is indexed by $n = \dots$ (as written explicitly in the proofs on lines 870 and 902), and Corollary 3.27 requires $p \nmid n$. At the odd prime $p = 3$:
  - For $n = 3$ ($3 \nmid n + 1 = 4$), $\tau_6(4) = 10 \equiv 1 \not\equiv 0 \pmod{3}$, whereas the sum over $3(\mathrm{pentagonal}(r) + \mathrm{pentagonal}(s)) = 4$ is empty ($0$).
  - For $n = 2$, $\tau_7(3) = 14 \equiv 2 \pmod{3}$, whereas the sum over $\mathrm{pentagonal}(r) + 3(\mathrm{pentagonal}(s) + \mathrm{pentagonal}(t)) = 3$ is congruent modulo $3$ to $\tau_7(4) = 7 \equiv 1 \pmod{3}$.
  - For $n = 2$, $\tau_{10}(3) = 35 \equiv 2 \pmod{3}$, whereas the sum over $\mathrm{pentagonal}(r) + 9\,\mathrm{pentagonal}(s) = 3$ is $0 \equiv \tau_{10}(4) = -30 \pmod{3}$.
- **Lean counterexamples** (`Papers/arxiv-2509.26559/PrimeModuli.lean`):
  - `Papers.arxiv_2509_26559.not_tauGen_two_mul_prime_succ_unshifted`
  - `Papers.arxiv_2509_26559.not_tauGen_two_mul_prime_corollary_unshifted`
  - `Papers.arxiv_2509_26559.not_tauGen_two_mul_prime_add_one_succ_unshifted`
  - `Papers.arxiv_2509_26559.not_tauGen_prime_sq_add_one_succ_unshifted`
- **Lean repaired statements** (`Papers/arxiv-2509.26559/PrimeModuli.lean`, generalized to all primes $p$):
  - `Papers.arxiv_2509_26559.tauGen_two_mul_prime_succ_modEq`
  - `Papers.arxiv_2509_26559.tauGen_two_mul_prime_succ_modEq_zero`
  - `Papers.arxiv_2509_26559.tauGen_two_mul_prime_add_one_succ_modEq`
  - `Papers.arxiv_2509_26559.tauGen_prime_sq_add_one_succ_modEq`

### 4. Theorem 4.2 (`manuscript-new.tex`, lines 1024–1033)

- **Source location**: Section 4, Theorem 4.2 (`manuscript-new.tex:1024`–1033; see also the introductory display on line 985) in `arXiv:2509.26559`.
- **Printed statement**: For integers $k \ge 2$, an odd prime $l > k$, and $n \ge 1$,
  $$\tau_{-k}(n + 1) = \sum_{\substack{n = a_1 + \cdots + a_k \\ a_i \in \mathbb{N} \cup \{0\}}} p(a_1) \cdots p(a_k) \equiv \sum_{n = t + ls} \tau_{l-k}(t) p(s) \pmod{l}.$$
- **Explanation**: On lines 1042–1044, the proof establishes $\prod_{m=1}^{\infty} (1 - q^m)^{-k} \equiv \prod_{m=1}^{\infty} (1 - q^m)^{l-k} (1 - q^{lm})^{-1} \pmod{l}$. Because $\prod_{m=1}^{\infty} (1 - q^m)^{l-k} = \sum_{t=0}^{\infty} \tau_{l-k}(t + 1) q^t$, the $q^n$-coefficient on the right is $\sum_{n = t + ls} \tau_{l-k}(t + 1) p(s)$ (equivalently $\sum_{n + 1 = t + ls} \tau_{l-k}(t) p(s)$). At $k = 2$, odd prime $l = 3 > 2$, and $n = 1$, the left-hand side is $\tau_{-2}(2) = p(0)p(1) + p(1)p(0) = 2$, whereas the unshifted sum has only $(t, s) = (1, 0)$ giving $\tau_1(1) p(0) = 1 \not\equiv 2 \pmod{3}$. (Note that Corollaries 4.3, 4.4, and 4.5 on lines 1048–1113 hold verbatim as printed because the proofs of Corollaries 4.3 and 4.4 apply the complementary unshifted identifications $\tau_1(t) = \omega(t)$ and $\tau_3(t) = (-1)^j (2j + 1)$ for $t = j(j + 1)/2$, canceling the $+1$ shift.)
- **Lean counterexamples** (`Papers/arxiv-2509.26559/CompositionSums.lean`):
  - `Papers.arxiv_2509_26559.not_tauGen_neg_succ_modEq_unshifted`
  - `Papers.arxiv_2509_26559.not_weakCompositions_sum_modEq_unshifted`
- **Lean repaired statements** (`Papers/arxiv-2509.26559/CompositionSums.lean`, generalized to all primes $l \ge k$ in both equivalent indexings):
  - `Papers.arxiv_2509_26559.tauGen_neg_natCast_succ_modEq_prime` and `Papers.arxiv_2509_26559.sum_weakCompositions_partition_modEq_prime`
  - `Papers.arxiv_2509_26559.tauGen_neg_natCast_succ_modEq_prime_shifted_index` and `Papers.arxiv_2509_26559.sum_weakCompositions_partition_modEq_prime_shifted_index`
