# Efficient Lifting of Discrete Logarithms Modulo Prime Powers

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giovanni Viglietta and Yasuyuki Kachi, *Efficient Lifting of Discrete
Logarithms Modulo Prime Powers* (`arXiv:2505.07434v2`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All main results and algorithms introduced by Viglietta and Kachi in `arXiv:2505.07434v2`
(`dlp.tex` — Listings 1–3, Lemmas 1–3, Theorem 4,
the worst-case modular multiplication bounds, and the Section 5 minimal-solution variant) hold as
stated. One typographical slip in the background summary of Bach's 1984 algorithm is recorded
below together with a counterexample and amended statement.

### 1. Reduction Modulus in the Summary of Bach's Lifting Formula (Section 4, p. 6, line 356)

- **Compiled source location (`arXiv:2505.07434v2`)**: `dlp.tex`,
  Section 4 (*Optimizations and Performance Analysis*, paragraph *Performance of Bach's
  algorithm*), p. 6, lines 351–356 (summarizing Eric Bach, *Discrete Logarithms and Factoring*,
  Technical Report UCB/CSD-84-186, University of California, Berkeley, 1984).
- **Note**: For an odd prime $p \neq 2$, $k \geq 1$, $p \nmid a$, and
  $a^z \equiv b \pmod p$, after defining
  $$\theta(x) = \frac{x^{(p-1)p^{k-1}} - 1}{p^k} \bmod p^{k-1}$$
  (`\label{e:theta}`, line 353) and solving $\theta(a) y \equiv \theta(b) \pmod{p^{k-1}}$
  (line 355), line 356 writes the returned exponent as
  $$x = \bigl((z - y) p^{k-1} + y\bigr) \bmod p^{(p-1)p^{k-1}},$$
  placing $(p - 1) p^{k-1}$ in the exponent of $p$ rather than as the modulus
  $(p - 1) p^{k-1} = \varphi(p^k)$. Because $(z - y) p^{k-1} + y$ is the Chinese Remainder Theorem
  lift satisfying $x \equiv z \pmod{p - 1}$ (using $p^{k-1} \equiv 1 \pmod{p - 1}$) and
  $x \equiv y \pmod{p^{k-1}}$, reducing a negative value $(z - y) p^{k-1} + y$ (when $z < y$)
  modulo the odd prime power $p^{(p-1)p^{k-1}}$ shifts the exponent by an integer not divisible by
  $p - 1$, altering its residue modulo $\mathrm{ord}_p(a)$ whenever $\mathrm{ord}_p(a) > 1$.
- **Counterexample (`Papers.arxiv_2505_07434.bach_printed_modulus_counterexample` in
  `Papers/arxiv_2505_07434/BachComparison.lean`)**: Take $p = 3$ (odd prime), $k = 2 \geq 1$,
  primitive root $a = 2$ modulo $9$ ($3 \nmid 2$, $\mathrm{ord}_9(2) = 6$), $b = 5$, and normalized
  discrete logarithm $z = 1 \in [0, p - 1)$ satisfying $2^1 = 2 \equiv 5 \pmod 3$. Then
  $\theta(2) = 1$ and $\theta(5) = 2$, so $y = 2$ is the unique residue in $\{0, 1, 2\}$ solving
  $\theta(2) y \equiv \theta(5) \pmod 3$. Under the printed modulus
  $3^{(3-1)\cdot 3^{2-1}} = 3^6 = 729$,
  $$x_{\mathrm{printed}} = \bigl((1 - 2) \cdot 3^1 + 2\bigr) \bmod 729 = (-1) \bmod 729 = 728,$$
  for which $2^{728} \equiv 2^2 = 4 \not\equiv 5 \pmod 9$.
- **Amended statement (`Papers.arxiv_2505_07434.bachReconstruct`,
  `Papers.arxiv_2505_07434.bach_repaired_lift_modEq`, and
  `Papers.arxiv_2505_07434.bach_solvable_iff` in `Papers/arxiv_2505_07434/BachComparison.lean`)**:
  Replacing the modulus $p^{(p-1)p^{k-1}}$ by $(p - 1) p^{k-1}$ (`bachReconstruct p k z y`), i.e.,
  $$x = \bigl((z - y) p^{k-1} + y\bigr) \bmod \bigl((p - 1) p^{k-1}\bigr),$$
  yields $0 \leq x < (p - 1) p^{k-1}$ satisfying $a^x \equiv b \pmod{p^k}$ for every odd prime
  $p$, $k \geq 1$, $p \nmid a$, $a^z \equiv b \pmod p$, and $y \in \mathbb{Z}$ with
  $\theta(a) y \equiv \theta(b) \pmod{p^{k-1}}$ (in the example above, $(-1) \bmod 6 = 5$ and
  $2^5 = 32 \equiv 5 \pmod 9$).

## Source & Attribution

- **Title**: *Efficient Lifting of Discrete Logarithms Modulo Prime Powers*
- **Author(s)**: Giovanni Viglietta, Yasuyuki Kachi
- **Copyright**: Copyright © 2025 Giovanni Viglietta, Yasuyuki Kachi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.07434 (`arXiv:2505.07434v2`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical result, algorithm, complexity bound, and structural characterization in the
compiled source `dlp.tex` (`arXiv:2505.07434v2`) is formalized
inside `namespace Papers.arxiv_2505_07434` under standard Lean axioms:

- Section 1 notation, multiplicative orders in `ZMod m`, and Fermat's Little Theorem bridges;
- Section 2 Listing 1 (`\label{alg:1}`, `discrete_log_lift`), including the special case $p = 2$;
- Section 3 Lemmas 1–3 and Theorem 4,
  together with the intermediate odd-prime uniqueness result;
- Section 4 repeated-squaring bounds, Bach's lifting homomorphism $\theta$,
  linear and quadratic binomial truncations, Listing 2 (`\label{alg:2}`,
  `pow_dual`), Listing 3 (`\label{alg:3}`, optimized main loop), exact modular-multiplication
  bounds for both Listings 1 and 3, and the super-linear factor-of-8 comparison
  with Bach's algorithm;
- Section 5 solution-set periodicity modulo $\mathrm{ord}_{p^k}(a)$ and minimality of the returned
  nonnegative discrete logarithm (both for primitive roots modulo $p$ and for the
  $\mathrm{ord}_p(a)$ variant).

Non-theorem empirical timing remarks (the experimental evaluation over $p < 10^3, k < 10^4$ in
Section 4, line 453, and the empirically chosen fallback threshold `15` noted in Listing 2) are
outside formal proof scope; the mathematical $3 \lceil \log_2 b_2 \rceil$ multiplication bound at
`threshold = 15` is proved formally. One typographical slip in the Section 4 summary of Bach's 1984
reconstruction modulus (line 356) is documented with a verified counterexample and repaired
statement in `## Formalization Notes`.

## Module Map

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2505_07434.lean` | Umbrella module re-exporting all seven submodules. |
| `Papers/arxiv_2505_07434/PrimePowerOrder.lean` | Multiplicative-order bridges, Lemmas 1–3 (`\label{l:1}`–`\label{l:3}`), and exact prime-power order formulas for odd primes and $p = 2$. |
| `Papers/arxiv_2505_07434/DualPow.lean` | Linear and quadratic binomial truncations, repeated squaring (`modPow`), Listing 2 (`powDual`), and exact modular-multiplication counters and bounds. |
| `Papers/arxiv_2505_07434/BachComparison.lean` | Bach's homomorphism $\theta$, counterexample (`bach_printed_modulus_counterexample`) and repaired CRT lift (`bachReconstruct`, `bach_solvable_iff`), Bach's complexity identity, and the factor-of-8 comparison for super-linear multiplication costs. |
| `Papers/arxiv_2505_07434/Algorithm.lean` | Executable formalizations of the truncated $p$-adic valuation loop (`valuationLoop`), Listing 1 (`discreteLogLift`), Listing 3 (`discreteLogLiftOpt`), Section 5 order variants (`discreteLogLiftOrder`, `discreteLogLiftOptOrder`), and exact modular-multiplication counters. |
| `Papers/arxiv_2505_07434/LiftLoop.lean` | Single-step agreement between Listings 1 and 3 (`liftStepPairOpt_eq_liftStepPair`), unified main-loop invariant (`liftLoop_spec`), and $p$-adic valuation invariance (`emultiplicity_pow_sub_one_eq`). |
| `Papers/arxiv_2505_07434/Correctness.lean` | Unified core specification (`discreteLogLiftCore_spec`), odd-prime quotient uniqueness (`existsUnique_lift_quotient_odd`), Theorem 4 for Listings 1 and 3 and their Section 5 variants, and concrete evaluation witnesses (`discreteLogLift_examples`). |
| `Papers/arxiv_2505_07434/ComplexityAndMinSolution.lean` | End-to-end worst-case modular-multiplication bounds (`discreteLogLiftMulCount_le`, `discreteLogLiftOptMulCount_le`, `discreteLogLiftOptMulCount_overhead_isBigO_log`), early-exit bound, solution-set dichotomy (`solutionSet_empty_or_infinite`), and Section 5 minimal-solution theorems (`discreteLogLiftOrder_isLeast`, `discreteLogLift_isLeast_of_orderOf_eq_sub_one`, `discreteLogLift_isLeast_quotient`). |

## Source-to-Lean Correspondence

| Compiled source (`dlp.tex`) | Primary Lean declarations (`Papers.arxiv_2505_07434`) |
|:--- |:--- |
| Lemma 1 (`\label{l:1}`, lines 184–200) | `orderOf_intCast_prime_pow_succ_mem`, `orderOf_intCast_prime_pow_succ_eq_or`, `exists_orderOf_intCast_prime_pow_eq` |
| Lemma 2 (`\label{l:2}`, lines 202–225) | `pow_prime_pow_modEq_one_add`, `pow_prime_pow_modEq_one_add_div` |
| Lemma 3 (`\label{l:3}`, lines 227–255) | `pow_two_pow_succ_modEq_one_add`, `pow_two_pow_succ_modEq_one_add_div` |
| Listing 1 (`\label{alg:1}`, lines 93–133) | `valuationLoop`, `liftLoop`, `discreteLogLift` |
| Theorem 4 (`\label{t:1}`, lines 267–337) | `discreteLogLift_correct`, `discreteLogLift_sound`, `discreteLogLift_eq_none_iff`, `discreteLogLift_isSome_iff`, `existsUnique_lift_quotient_odd` |
| Bach's lifting algorithm (`\label{e:theta}`, lines 351–366) | `bachTheta`, `bach_printed_modulus_counterexample`, `bachReconstruct`, `bach_repaired_lift_modEq`, `bach_solvable_iff`, `bach_complexity_eq`, `bach_exp_mulCount_le` |
| Listing 1 complexity & linear truncation (`\label{e:opt}`, lines 371–387) | `pow_modEq_one_add_mul_of_two_mul_ge`, `liftLoopMulCount_le`, `discreteLogLiftMulCount_le` |
| Quadratic truncation & Listing 2 (`\label{alg:2}`, lines 392–423) | `pow_modEq_one_add_quad_of_three_mul_ge`, `powDual`, `powDual_eq_pow_emod_pair`, `powDualMulCount_default_le_three_mul_clog` |
| Listing 3 (`\label{alg:3}`, lines 425–442) | `liftLoopOpt`, `discreteLogLiftOpt`, `discreteLogLiftOpt_eq_discreteLogLift`, `discreteLogLiftOpt_correct` |
| Optimized complexity & factor-of-8 speedup (`\label{e:new2}`, lines 445–453) | `liftLoopOptMulCount_le`, `discreteLogLiftOptMulCount_le`, `discreteLogLiftOptMulCount_none_le`, `discreteLogLiftOptMulCount_overhead_isBigO_log`, `eventually_bach_to_opt_ratio_ge`, `bach_to_opt_sq_ratio_gt_eight` |
| Conclusion: periodicity & minimal solutions (`\label{s:5}`, lines 455–459) | `pow_modEq_add_mul_orderOf`, `solutionSet_empty_or_infinite`, `discreteLogLiftOrder_lt_orderOf`, `discreteLogLiftOrder_isLeast`, `discreteLogLiftOptOrder_isLeast`, `discreteLogLift_isLeast_of_orderOf_eq_sub_one`, `discreteLogLift_isLeast_quotient` |
