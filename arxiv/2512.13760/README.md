# Counting the Collatz Numbers (`arXiv:2512.13760v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chunlei Liu, *Counting the Collatz numbers* (`arXiv:2512.13760v2`).

**Scope and Refutation Notice:** Three intermediate statements in `arXiv:2512.13760v2`—the unshifted Section 4 Lemma 4.4 (Partition Bound, `collaz.tex:221–223`), the $O(1)$ remainder bound in Section 4's Lemma 4.1 (`collaz.tex:207–210`), and uniqueness in Section 3's Lemma 3.1 (`collaz.tex:166–169`)—are formally disproved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) (`## Formalization Notes`). Replacing the unshifted Partition Bound by our repaired $2^{l-1}$-branching Partition Bound (`collatzLevelCount_ge_repaired_partition_bound`) at level ratio $t = 307/1000$ yields asymptotic exponent `optimalRepairedExponent > 0.324 > paperClaimedExponent > 0.3227`, proving the paper's full literal Section 1 Theorem 1.5 ($\pi(x) \ge (1 + o(1)) x^{\frac{1}{3}H_2(\frac{1}{2+\frac{2}{3}\log_4 3})}$ and $\pi(x) \ge x^{0.3227}$ as $x \to +\infty$) unconditionally under standard Lean axioms (`main_theorem`, `main_theorem_numeric`) with zero `sorry`s and zero omitted theorems.

## Formalization Notes

All notes below refer to the compiled LaTeX source `collaz.tex` of Chunlei Liu, *Counting the Collatz numbers* (`arXiv:2512.13760v2`). Every discrepancy has an explicit machine-checked counterexample proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Zero omitted paper theorems**: Although Section 4's proof text (`collaz.tex:238–250`) relies on the refuted unshifted Partition Bound and omits a $(\log x)^{-1/2}$ Stirling prefactor, substituting the repaired $2^{l-1}$-branching Partition Bound (`Papers.arxiv_2512_13760.collatzLevelCount_ge_repaired_partition_bound`) at level ratio $t = 307/1000$ yields asymptotic exponent `optimalRepairedExponent > 0.324 > paperClaimedExponent > 0.3227`, proving the paper's full literal Section 1 Theorem 1.5 (`collaz.tex:85–89`) unconditionally under standard Lean axioms (`Papers.arxiv_2512_13760.main_theorem`, `Papers.arxiv_2512_13760.main_theorem_numeric`, `Papers.arxiv_2512_13760.main_theorem_const_mul`, `Papers.arxiv_2512_13760.main_theorem_littleo`, `Papers.arxiv_2512_13760.main_theorem_optimal`).

### 1. Section 3, Lemma 3.1: Non-Uniqueness of Congruence Solutions (`collaz.tex:166–204`)

- **Source statement**: For any $l$-tuple $(u_1, \dots, u_l)$ of numbers prime to $3$, there is a *unique* solution $(v_1, \dots, v_l)$ of the $(2,3)$-primary congruence equation of level $l$ satisfying $\lfloor (v_j + 1)/6 \rfloor = u_j - 1$ for $j = 1, \dots, l$.
- **Note**: Uniqueness does not hold; each inductive step modulo $9$ admits two valid residues in $\{1, \dots, 6\}$, producing $2^{l-1}$ distinct solutions with $v_1 > 2$ (and $2^l$ without restricting $v_1 > 2$). In addition, the proof text contains four typographical slips:
  - Line 186 writes $4^{w_l} 2^{r_l} a \not\equiv 1 \pmod 3$, which is never satisfied when $2^{r_l} \equiv a \pmod 3$ (modulus $3^2 = 9$ was intended).
  - Line 188 writes $v_l = 6u_1 - 2w_l - r_l$ instead of $6u_l - 2w_l - r_l$.
  - Line 190 writes $2^{v_1} a \not\equiv 1 \pmod{3^2}$ instead of $2^{v_l} a \not\equiv 1 \pmod{3^2}$.
  - Line 199 writes $\not\equiv 0 \pmod{3^l}$ instead of $\not\equiv 0 \pmod{3^{l+1}}$.
- **Machine-checked counterexample & repair (`BranchingAndPartitions.lean`)**:
  - `Papers.arxiv_2512_13760.lemma_3_1_nonunique_counterexample` and `Papers.arxiv_2512_13760.lemma_3_1_not_unique`: At $l = 1$ and $u = (2)$ (coprime to $3$), both $v_1 = (8)$ and $v_2 = (10)$ solve the level-$1$ $(2,3)$-primary congruence equation with $v_1 > 2$ and $\lfloor (v_j + 1)/6 \rfloor = u_j - 1$.
  - `Papers.arxiv_2512_13760.lemma_3_1_proof_mod_three_erratum`: Proves $4^w 2^r a \equiv 1 \pmod 3$ whenever $2^r \equiv a \pmod 3$.
  - `exists_primaryCongruenceSol_paperInterval`: Proves existence of solutions satisfying $\lfloor (v_j + 1)/6 \rfloor = u_j - 1$ for every $l \ge 1$ and every tuple $u$ of positive integers (without requiring $\gcd(u_j, 3) = 1$).
  - `branchSol`, `isPrimaryCongruenceSol_branchSol`, `branchSol_inj`: Constructs an injective family of $2^{l-1}$ solutions indexed by $\varepsilon \in \{\mathrm{false}, \mathrm{true}\}^{l-1}$ with $v_1 > 2$ and $6(u_j - 1) + 1 \le v_j \le 6 u_j$.

### 2. Section 4, Lemma 4.1: Remainder Order in $\log_2 \binom{n}{l}$ (`collaz.tex:207–212`)

- **Source statement**: For $n, l \in \mathbb{N}$ with $\alpha n \le l \le n$ ($\alpha > 0$ constant), $\log_2 \binom{n}{l} = H_2(l/n) n + O(1)$ as $n \to +\infty$.
- **Note**: By Stirling's formula, the subleading term is $-\frac{1}{2}\log_2 n + O(1) = O(\log n)$ rather than $O(1)$.
- **Machine-checked counterexample & repair (`MainTheorem.lean`)**:
  - `Papers.arxiv_2512_13760.lemma_4_1_not_isBigO_one`: Proves that along $n = 2m, l = m$ (which satisfies $\frac{1}{2} n \le l \le n$), $\log_2 \binom{2m}{m} - 2m H_2(1/2) \le -\frac{1}{2}\log_2(2m + 1) \to -\infty$, giving a counterexample to the $O(1)$ remainder claim.
  - `abs_logb_two_choose_sub_mul_paperBinaryEntropy_le` and `tendsto_logb_two_choose_div_of_tendsto`: Proves $0 \le n H_2(l/n) - \log_2 \binom{n}{l} \le \log_2(n + 1)$ for all $0 < n$ and $l \le n$, and $\frac{1}{n}\log_2 \binom{n}{l_n} \to H_2(\rho)$ whenever $l_n / n \to \rho \in (0, 1)$.

### 3. Section 4, Lemma 4.4 (Partition Bound): Omitted $64^l$ Factor (`collaz.tex:221–234`)

- **Source statement**: For $x > 0$ and $l \in \mathbb{N}$, $\pi(x, l) \ge \omega(\frac{1}{3}\log_4 x + l(1 + \frac{1}{3}\log_4 3), l)$.
- **Note**: On line 231, the proof estimates $B(v_1, \dots, v_l) \le 3^{-l} 2^{v_1 + \dots + v_l} \le (192)^{-l} 4^{3(u_1 + \dots + u_l)}$. However, $\lfloor (v_j + 1)/6 \rfloor = u_j - 1$ only yields $v_j \le 6 u_j - 2 < 6 u_j$ (not $6(u_j - 1)$), so $2^{\sum v_j} \le 4^{3 \sum u_j}$ without the extra factor $64^{-l}$ ($192 = 3 \cdot 64$). Consequently, the $+l$ shift inside $\omega(\cdot, l)$ does not hold in general.
- **Identifier naming note**: Because Definitions 4.2 and 4.3 share the `theorem` counter in `collaz.tex`, the Partition Bound compiles as **Lemma 4.4**; the Lean declarations `Papers.arxiv_2512_13760.lemma_4_3_counterexample` and `Papers.arxiv_2512_13760.lemma_4_3_counterexample_forall` refute compiled Lemma 4.4.
- **Machine-checked counterexamples & repair (`BranchingAndPartitions.lean`)**:
  - `Papers.arxiv_2512_13760.lemma_4_3_counterexample`: At $(x, l) = (2, 2)$, $\pi(2, 2) = 0$ whereas $\omega(\frac{1}{3}\log_4 2 + 2(1 + \frac{1}{3}\log_4 3), 2) \ge 1$.
  - `Papers.arxiv_2512_13760.lemma_4_3_counterexample_forall`: For every $x \in \mathbb{R}$, the unshifted inequality fails for some $l \ge 1$ (and all sufficiently large $l$).
  - `Papers.arxiv_2512_13760.not_unshifted_partition_bound`: Explicit negation of the universal unshifted Partition Bound over $x > 0$ and $l \ge 1$.
  - `collatzLevelCount_ge_repaired_partition_bound`: Incorporating the $2^{l-1}$-fold branching multiplicity of `branchSol` establishes $2^{l-1} \omega(\frac{1}{3}\log_4 x + \frac{l}{3}\log_4 3, l) \le \pi(x, l)$ for all $x \ge 1$ and $l \ge 1$.

### 4. Section 1, Theorem 1.5 and Section 4 Proof (`collaz.tex:85–89, 238–250`)

- **Source statement**: There is a positive constant $c$ such that $\pi(x) \ge (1 + o(1)) x^{\frac{1}{3} H_2(\frac{1}{2 + \frac{2}{3}\log_4 3})}$ as $x \to +\infty$, and in particular $\pi(x) \ge x^{0.3227}$ as $x \to +\infty$.
- **Proof-text discrepancies (statement itself holds unconditionally)**:
  - Line 85 introduces an unused positive constant $c$ (omitted from the display on line 86).
  - Line 245 prints $\omega(\frac{1}{3}\log_4 x, l)$ instead of $\omega(\frac{1}{3}\log_4 x + l(1 + \frac{1}{3}\log_4 3), l)$, and line 247 omits the Stirling $(\log x)^{-1/2}$ prefactor in $\binom{n}{l}$.
  - Line 240 picks $l = \lfloor \frac{\log_4 x}{3 + \log_4 3} \rfloor$ and relies on the refuted unshifted Partition Bound. Using the repaired $2^{l-1}$-branching Partition Bound `collatzLevelCount_ge_repaired_partition_bound` instead, the asymptotic exponent at ratio $l \sim t \log_4 x$ is $\frac{1}{2}(t + (\frac{1}{3} + \frac{t}{3}\log_4 3) H_2(\frac{t}{1/3 + (t/3)\log_4 3}))$. Specializing at $t = 307 / 1000$ gives `optimalRepairedExponent > 0.324 > 0.3228 > paperClaimedExponent > 0.3227`, so the positive exponent gap absorbs every constant factor $c$ and $(1 + o(1))$ prefactor cleanly.
- **Machine-checked results (`MainTheorem.lean`)**:
  - `paperClaimedExponent_gt`, `paperClaimedExponent_lt`: Proves $0.3227 < \frac{1}{3} H_2(\frac{1}{2 + \frac{2}{3}\log_4 3}) < 0.3228$.
  - `optimalRepairedExponent_gt`, `paperClaimedExponent_lt_optimalRepairedExponent`: Proves `0.324 < optimalRepairedExponent` and `paperClaimedExponent < optimalRepairedExponent`.
  - `main_theorem_optimal`, `main_theorem_const_mul`, `main_theorem_littleo`, `main_theorem`, `main_theorem_numeric`: Proves unconditionally under standard Lean axioms that $\pi(x) \ge (1 + o(1)) x^{\mathrm{paperClaimedExponent}}$, $\pi(x) \ge c \cdot x^{\mathrm{paperClaimedExponent}}$ for every $c : \mathbb{R}$, and $\pi(x) \ge x^{0.3227}$ as $x \to +\infty$ (alongside the $t = 414/1000$ sample bounds `paperRepairedExponent_gt`, `main_theorem_repaired`, `main_theorem_repaired_numeric`).

## Source & Attribution

- **Title**: *Counting the Collatz numbers*
- **Author**: Chunlei Liu
- **Copyright / Public Domain Dedication**: Dedicated to the public domain under CC0 1.0 Universal (`CC0-1.0`); no copyright is claimed on the source preprint.
- **Source**: <https://arxiv.org/abs/2512.13760> (formalized version: `arXiv:2512.13760v2`, compiled source `collaz.tex`)
- **Source Paper License**: CC0 1.0 Universal (<https://creativecommons.org/publicdomain/zero/1.0/>; full legal code at <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: See Section 4(b) of CC0 1.0 (<https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 formalization (`Papers/arxiv_2512_13760.lean` and `Papers/arxiv_2512_13760/*.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2512.13760v2`. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

All declarations in this formalization are proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms:

1. **Collatz numbers, levels, and counters (`Definitions.lean`)**:
   - Formalizes the Syracuse map via `Nat.collatzSyracuseStep`, Collatz numbers (`IsCollatzNumber`), equivalence with `Nat.CollatzConjecture` (`forall_odd_isCollatzNumber_iff`), minimal hitting level (`collatzLevel`), the counting function $\pi(x)$ (`collatzCount`), and the fixed-level counter $\pi(x, l)$ (`collatzLevelCount`).
2. **The $(2,3)$-primary congruence equation (`Congruence.lean`)**:
   - Formalizes the level-$l$ $(2,3)$-primary congruence system (`IsPrimaryCongruenceSol`), the inverse orbit map $B(v_1, \dots, v_l)$ (`primaryCongruenceB`), and both Section 2 lemmas (Lemmas 2.3 and 2.4) establishing the bijection between prime-to-3 Collatz numbers of level $l$ and congruence solutions with $v_1 > 2$ (`isPrimaryCongruenceSol_of_collatzNumber`, `collatzNumber_of_isPrimaryCongruenceSol`, `primaryCongruenceB_injOn`).
3. **Congruence branching, ordered partitions, and repaired partition bound (`BranchingAndPartitions.lean`)**:
   - Refutes Section 3 Lemma 3.1 uniqueness (`lemma_3_1_nonunique_counterexample`, `lemma_3_1_not_unique`, `lemma_3_1_proof_mod_three_erratum`), proves existence on $\lfloor (v_j + 1)/6 \rfloor = u_j - 1$ (`exists_primaryCongruenceSol_paperInterval`), and constructs an injective $2^{l-1}$-branching family (`branchSol`, `isPrimaryCongruenceSol_branchSol`, `branchSol_inj`).
   - Proves $\omega(y, l) = \binom{\lfloor y \rfloor}{l}$ (`orderedPartitionCount_eq_choose`).
   - Refutes Section 4's unshifted Lemma 4.4 (Partition Bound; `lemma_4_3_counterexample`, `lemma_4_3_counterexample_forall`, `not_unshifted_partition_bound`) and proves the amended bound $2^{l-1} \omega(\frac{1}{3}\log_4 x + \frac{l}{3}\log_4 3, l) \le \pi(x, l)$ (`collatzLevelCount_ge_repaired_partition_bound`).
4. **Entropy estimates, Theorem 1.5, and concrete witnesses (`MainTheorem.lean`)**:
   - Formalizes base-2 binary entropy (`paperBinaryEntropy`), proves `0.3227 < paperClaimedExponent < 0.3228` (`paperClaimedExponent_gt`, `paperClaimedExponent_lt`), `0.324 < optimalRepairedExponent` (`optimalRepairedExponent_gt`), and `0.2816 < paperRepairedExponent` (`paperRepairedExponent_gt`), refutes the $O(1)$ remainder in Section 4's Lemma 4.1 (`lemma_4_1_not_isBigO_one`), and proves the sharp $O(\log n)$ bound (`abs_logb_two_choose_sub_mul_paperBinaryEntropy_le`).
   - Proves the full literal Section 1 Theorem 1.5: $\pi(x) \ge (1 + o(1)) x^{\mathrm{paperClaimedExponent}}$ and $\pi(x) \ge x^{0.3227}$ (`main_theorem`, `main_theorem_numeric`), together with arbitrary constant multiples (`main_theorem_const_mul`), arbitrary $o(1)$ perturbations (`main_theorem_littleo`), the $t = 307/1000$ exponent family (`main_theorem_optimal`), and the earlier $t = 414/1000$ sample bounds (`main_theorem_repaired`, `main_theorem_repaired_numeric`).
   - Includes concrete non-vacuity checks (`collatzNumber_witness_five`, `collatzNumber_witness_level_two`, `partition_bound_witness`).

## Module Guide

- `Papers/arxiv_2512_13760.lean` — Top-level umbrella module re-exporting the four submodules.
- `Papers/arxiv_2512_13760/Definitions.lean` — Section 1 definitions (`IsCollatzNumber`, `collatzLevel`, `collatzCount`) and Section 4 fixed-level counter (`collatzLevelCount`).
- `Papers/arxiv_2512_13760/Congruence.lean` — Section 2 $(2,3)$-primary congruence equation, $B(v)$, forward/backward orbit correspondence, and injectivity.
- `Papers/arxiv_2512_13760/BranchingAndPartitions.lean` — Section 3 counterexamples, interval existence, $2^{l-1}$-branching family, $\omega(y, l) = \binom{\lfloor y \rfloor}{l}$, and Section 4 Lemma 4.4 (Partition Bound) disproofs and repair.
- `Papers/arxiv_2512_13760/MainTheorem.lean` — Base-2 binary entropy, Section 4 Lemma 4.1 disproof/repair, unconditional Theorem 1.5 ($\pi(x) \ge (1 + o(1)) x^{\mathrm{paperClaimedExponent}}$ and $\pi(x) \ge x^{0.3227}$), and concrete witnesses.
- `## Formalization Notes` — Detailed formalization notes, refuted statements, and amended theorems for `arXiv:2512.13760v2`.
