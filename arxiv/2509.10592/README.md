# The Modular Energy Function: Exact Identities and a Primality Equivalence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Es-said En-naoui, *"The Modular Energy Function: the Sum of Remainders $E_m(n)=\sum_{k=1}^m (n\bmod k)$"* (`arXiv:2509.10592v1`).

## Scope

- **Target module**: `Papers.arxiv_2509_10592` (`Papers/arxiv_2509_10592.lean`)
- **Coverage**: Formalizes every definition, numerical example, proposition, theorem, and corollary across Sections 2–9 of the compiled source `Modular_energy_function.tex` (`arXiv:2509.10592v1`). Section 10 discusses open directions for future analytic and distributional work rather than formal theorem statements. Three discrepancies in the source preprint (in the Section 6.1 numerical table, Proposition `prop:ngtm`, and Proposition `prop:mprime`) are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2509_10592.lean` — Root module re-exporting all submodules below.
- `Papers/arxiv_2509_10592/Defs.lean` — Definitions of $E_m(n)$ on $\mathbb{N}$ and $\mathbb{Z}$, bridges to floor division in linearly ordered floor fields, trivial upper bound remark, numerical examples $E_5(12) = 2$ and $E_6(7) = 8$, floor-sum identity (`prop:floor-sum`), divisor-sum identity (`prop_floor_sum`), and quotient–residue grouping (`prop:quotient-grouping`) (Sections 2–3).
- `Papers/arxiv_2509_10592/BoundsAndDiagonal.lean` — Sharp bounds and extremal characterizations via $L_m = \operatorname{lcm}(1, \dots, m)$ (`prop:bounds-extremal`), complementary symmetry (`prop:complementary`), diagonal divisor-sum identity (`prop:diagonal`), three-way primality equivalence (`thm:primality`), verified diagonal table for $1 \le n \le 20$ (Section 6.1), and the $2\sqrt{n}$ distinct-quotient bound and $O(\sqrt{n})$ quotient-grouping evaluation algorithm (Section 6.2) (Sections 4–6).
- `Papers/arxiv_2509_10592/CongruencesAndRecursions.lean` — Residue-block counts $N_{r,t}(m; n)$ and multiple counts $M_t(m) = \lfloor m / t \rfloor$, congruences from multiples (`prop:multiples-congruence`), residue-block congruence decomposition (`prop:residue-block`), finite-difference recursion in $n$ (`prop:recursion-n`), additivity in $m$ (`prop:additivity-m`), and block recursion for $n = qm + r$ (`prop:block-recursion`) (Sections 7–8).
- `Papers/arxiv_2509_10592/RegimesAndLcm.lean` — Linear tail identity for $n < m$ (`prop:nlessm`), repaired quotient decomposition for $n > m$ (`prop:ngtm`), simple block recursion (`cor:blocksimple`), prime argument and prime cutoff identities (`prop:nprime`, `prop:mprime`), periodicity modulo $L_m$ (`prop:periodicity-lcm`), monotonicity of $L_m$ (`prop:lcm-monotone`), and extremal class compatibility (`cor:extremal-compat`) (Section 9).
- `## Formalization Notes` — Detailed documentation of the three verified source discrepancies, their Lean counterexamples, and their amended statements.

## Formalization Notes

The following discrepancies in `Modular_energy_function.tex` (`arXiv:2509.10592v1`) were identified during formalization and verified with compiling counterexamples and amended theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 6.1, Numerical table (diagonal values) (`Modular_energy_function.tex`, lines 275–292)**
   - **Source statement**: Lists diagonal values $E_n(n)$ for $1 \le n \le 20$ as $0, 0, 1, 4, 8, 18, 24, 40, 54, 80, 110, 168, 156, 180, 216, 256, 272, 378, 342, 520$.
   - **Note**: While the entries for $n = 1, 2, 3$ ($0, 0, 1$) match Definition 2.1, all 17 entries for $4 \le n \le 20$ disagree with $E_n(n) = \sum_{k=1}^n (n \bmod k) = n^2 - \sum_{d=1}^n \sigma(d)$, whose true values are $1, 4, 3, 8, 8, 12, 13, 22, 17, 28, 31, 36, 36, 51, 47, 64, 61$. In particular, the reported entries for $6 \le n \le 20$ exceed the trivial upper bound $\frac{n(n-1)}{2}$ (Proposition `prop:bounds-extremal`), and the reported entries at $n = 4$ ($4$) and $n = 5$ ($8$) violate Theorem `thm:primality` for the prime $n = 5$ ($8 - 4 = 4 \ne 3 = 5 - 2$).
   - **Lean verification & repair** (`Papers/arxiv_2509_10592/BoundsAndDiagonal.lean`):
     - Counterexamples: `paper_table_disagrees_from_four`, `paper_table_exceeds_upper_bound`, `paper_table_violates_primality_five`.
     - Repair: `diagonal_table_true_values` proves the exact values of $E_n(n)$ for $1 \le n \le 20$ from the defining sum.

2. **Section 9, Proposition `prop:ngtm` (`Modular_energy_function.tex`, lines 533–546)**
   - **Source statement**: For $n > m$ and $Q = \lfloor n/m \rfloor$, states
     $$E_m(n) = mn - \sum_{q=1}^{Q} q \sum_{\substack{1 \le k \le m \\ \lfloor n/k \rfloor = q}} k,$$
     reasoning in the proof that $\lfloor n/k \rfloor \ge 1$ for $1 \le k \le m < n$ places the nonempty quotient level sets $K_q = \{1 \le k \le m : \lfloor n/k \rfloor = q\}$ in $1 \le q \le Q$.
   - **Note**: Since $1 \le k \le m$ implies $\lfloor n/k \rfloor \ge \lfloor n/m \rfloor = Q$ (with $\lfloor n/1 \rfloor = n$), the nonempty quotient level sets lie in $Q \le q \le n$ rather than $1 \le q \le Q$ (indeed $K_q = \emptyset$ whenever $q < Q$). At $(m, n) = (2, 3)$, $Q = \lfloor 3/2 \rfloor = 1$ and $E_2(3) = (3 \bmod 1) + (3 \bmod 2) = 1$, whereas $2 \cdot 3 - \sum_{q=1}^{1} q \sum_{1 \le k \le 2,\, \lfloor 3/k \rfloor = q} k = 6 - 1 \cdot 2 = 4$; more generally, for every $2 \le m < n$, omitting $k = 1 \in K_n$ makes the stated right-hand side strictly larger than $E_m(n)$.
   - **Lean verification & repair** (`Papers/arxiv_2509_10592/RegimesAndLcm.lean`):
     - Counterexamples: `paper_prop_ngtm_counterexample` (at $(m, n) = (2, 3)$) and `paper_prop_ngtm_strict_gt` (for all $2 \le m < n$).
     - Repair: `quotientLevelSet_eq_empty_of_lt_div` ($K_q = \emptyset$ for $q < \lfloor n/m \rfloor$) and `quotient_grouping_of_pos` ($E_m(n) = mn - \sum_{q = \lfloor n/m \rfloor}^{n} q \sum_{k \in K_q} k$ for all $m \ge 1$).

3. **Section 9, Proposition `prop:mprime` (`Modular_energy_function.tex`, lines 588–606)**
   - **Source statement**: For every prime $p$ and integer $n \ge 1$, states that if $n \equiv 0 \pmod p$ (i.e., $p \mid n$), then $E_p(n) \equiv 0 \pmod p$.
   - **Note**: While the first identity $E_p(n) = pn - \sum_{k=1}^p k \lfloor n/k \rfloor$ holds, the congruence $E_p(n) \equiv 0 \pmod p$ fails at $(p, n) = (3, 3)$, where $3$ is prime and $3 \mid 3$, yet $E_3(3) = (3 \bmod 1) + (3 \bmod 2) + (3 \bmod 3) = 1 \not\equiv 0 \pmod 3$. More generally, for every odd prime $p$, setting $L_p = \operatorname{lcm}(1, \dots, p)$ yields two positive multiples $n_1 = p$ and $n_2 = L_p - p$ of $p$ satisfying $E_p(p) + E_p(L_p - p) = \frac{p(p-1)}{2} - 1 \equiv -1 \pmod p$, so at least one of $n_1, n_2$ violates $E_p(n) \equiv 0 \pmod p$; $p = 2$ is the unique prime for which $p \mid n \implies E_p(n) \equiv 0 \pmod p$ holds for all $n \ge 1$.
   - **Lean verification & repair** (`Papers/arxiv_2509_10592/RegimesAndLcm.lean`):
     - Counterexamples: `paper_prop_mprime_counterexample_three` (at $(p, n) = (3, 3)$) and `paper_prop_mprime_false_for_all_odd_primes` (for every odd prime $p$).
     - Repair: `modularEnergy_prime_left_floor_sum` (unconditional floor-sum identity for $E_p(n)$), `modularEnergy_prime_left_eq_pred_of_dvd` and `modularEnergy_prime_left_modEq_of_dvd` ($E_p(n) = E_{p-1}(n) \equiv \sum_{k=1}^{p-1} (n \bmod k) \pmod p$ whenever $p \mid n$), and `modularEnergy_two_modEq_zero_of_dvd` (the exact case $p = 2$).

## Source & Attribution

- **Title**: *The Modular Energy Function: Exact Identities and a Primality Equivalence*
- **Author(s)**: Es-said En-naoui
- **Copyright**: Copyright © 2025 Es-said En-naoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.10592 (`arXiv:2509.10592v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
