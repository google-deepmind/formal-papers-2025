# Formalization of *A $2$-Regular Sequence That Counts The Divisors of $n^2 + 1$* (`arXiv:2510.22805v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Anton Shakov, *"A $2$-Regular Sequence That Counts The Divisors of $n^2 + 1$"*,
> *Journal of Integer Sequences* **28** (2025), Article 25.6.2, `arXiv:2510.22805v1` (2025-10-26),
> `main.tex`.

## Formalization Notes

# Source Discrepancies (`arXiv:2510.22805v1`)

Formalization notes for Anton Shakov, *"A $2$-Regular Sequence That Counts The Divisors of
$n^2 + 1$"*, *Journal of Integer Sequences* **28** (2025), Article 25.6.2 (`arXiv:2510.22805v1`,
2025-10-26; compiled source `main.tex`).

## Source & Attribution

- **Title**: *A $2$-Regular Sequence That Counts The Divisors of $n^2 + 1$*
- **Author**: Anton Shakov (Department of Mathematics and Statistics, Queen's University)
- **Source**: https://arxiv.org/abs/2510.22805 (`arXiv:2510.22805v1`, 2025-10-26; published in
  *Journal of Integer Sequences* **28** (2025), Article 25.6.2)
- **Copyright**: Copyright © 2025 Anton Shakov (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties (Section 5 of CC BY 4.0).
- **Modifications & Non-Endorsement**: This Lean 4 formalization (`Papers/arxiv_2510_22805.lean`
  and `Papers/arxiv_2510_22805/*.lean`) and accompanying documentation (`README.md`)
  are an AI-generated formalization adapted from the source preprint; no endorsement by or
  affiliation with the original author is implied.

## Scope & Formalization Notes

- **Complete compiled coverage**: Formalizes every definition, example, lemma, proposition,
  theorem, corollary, and mathematical tree/path diagram in Sections 1–2 of
  `main.tex` (`arXiv:2510.22805v1`): Definition 1 ($(R, k)$-regular
  sequences), Example 2 ($2$-adic valuation, OEIS A007814), Example 3 (Cantor $1$-free ternary
  sequence, OEIS A005823), Theorem 4 (OEIS A383066 divisor-counting bijection and formal power
  series generating function, together with Figures 2–5), Lemmas 5 and 6 (integer pair tree divisor
  invariance, unique occurrence, and Figure 1), Proposition 7 (row-sum linear recurrence and Binet
  row-average formula), Proposition 8 (primality characterization of $n^2 + 1$), Proposition 9
  (four-direction Fibonacci tree walk and Figures 7–9), Corollary 10 (compositeness of
  $F_n^2 + 1$ for $n > 4$ and Cassini factorizations), and Corollary 11 (row maxima along
  alternating zigzag paths). Figure 6 (`sequence_plot.png`, referenced on line 383) is an
  empirical line plot of $s(n)$ for $n \in [1, 63]$ and is not a mathematical theorem.
- **Formalization notes**: Three minor index/boundary discrepancies in Section 2 (the $n = 0$ edge
  case in Proposition 8, $1$-indexed vs $0$-indexed Fibonacci parity in the post-Corollary 10
  Cassini remark, and $F_{2n + 1}$ vs $F_{2n}$ in Corollary 11) are documented with compiling
  standard-Lean-axioms counterexamples and sharp amended theorems in `## Formalization Notes`.

## Canonical Carriers Reused

- $k$-kernels, automatic sequences, and shift/decimation operators (`TauCeti.kernel`,
  `TauCeti.IsAutomatic`, `TauCeti.shiftRightPad`):
  `TauCeti.Computability.AutomaticSequence.Kernel` and
  `PaperLib.Computability.AutomaticSequence.Decimation`
- $(R, k)$-regular sequences, bounded $k$-kernels, Noetherian submodule closure, and dyadic block
  recurrences (`TauCeti.IsKRegular`, `TauCeti.boundedKernel`, `TauCeti.regularSubmodule`,
  `TauCeti.isKRegular_of_dyadic_recurrence`):
  `PaperLib.Computability.RegularSequence.{Basic,Closure,Convolution,ModularReduction}`
- Arithmetic divisor function $\sigma_0$ / $\tau$ (`ArithmeticFunction.sigma`, `Nat.divisors`),
  base-$b$ expansions (`Nat.digits`), $p$-adic multiplicity (`multiplicity`), and Fibonacci / Lucas
  sequences (`Nat.fib`, `LinearRecurrence.lucasU`): `Mathlib.NumberTheory.ArithmeticFunction.Misc`,
  `Mathlib.Data.Nat.Digits.Defs`, `Mathlib.RingTheory.Multiplicity`, `Mathlib.Data.Nat.Fib.Basic`,
  and `PaperLib.Algebra.LinearRecurrence.Lucas`
- Formal power series with coefficientwise product topology (`PowerSeries`,
  `PowerSeries.WithPiTopology`, `HasSum`, `tsum`): `Mathlib.RingTheory.PowerSeries.PiTopology`

## Module Architecture & Source Correspondence

| Module | Source items (`main.tex`, `arXiv:2510.22805v1`) | Main Lean declarations (`Papers.arxiv_2510_22805`) |
|:--- |:--- |:--- |
| `PaperLib.Computability.RegularSequence.{Basic,Closure,Convolution,ModularReduction}` | Section 1, Definition 1 & remark (`lines 83–92`) | `TauCeti.boundedKernel`, `TauCeti.IsKRegular`, `TauCeti.isKRegular_iff_exists_boundedKernel`, `TauCeti.isKRegular_iff_exists_linearCombination`, `TauCeti.isKRegular_iff_exists_submodule_fg`, `TauCeti.regularSubmodule`, `TauCeti.isKRegular_comp_add_iff`, `TauCeti.isKRegular_shiftRightPad_iff`, `TauCeti.isKRegular_of_dyadic_recurrence` |
| [PairTree.lean](Papers/arxiv_2510_22805/PairTree.lean) | Section 1, Definition 1 recall (`lines 83–92`), Examples 2–3 (`lines 93–113`), tree maps & Figure 1 (`lines 137–204`), Lemma 5 (`only_div_pairs`, `lines 205–216`), Lemma 6 (`unique_lemma`, `lines 218–232`) | `isKRegular_iff_linearCombination`, `shakovVal2`, `shakovVal2_eq_sSup`, `isKRegular_two_shakovVal2`, `cantorNoOnes`, `image_Ici_one_cantorNoOnes`, `isKRegular_two_cantorNoOnes`, `shakovLeft`, `shakovRight`, `shakovReflect`, `shakovRight_eq_reflect_left_reflect`, `shakovTreeWalk_map_not`, `shakovTreeWalk_div_pair`, `existsUnique_shakovTreeWalk`, `existsUnique_shakovTreeNode` |
| [Sequence.lean](Papers/arxiv_2510_22805/Sequence.lean) | Section 1, Theorem 4 (`main`, `lines 117–135`), second-component tree & Figures 2–5 (`lines 233–360`) | `shakovSeq`, `isKRegular_two_shakovSeq`, `shakovSeq_eq_treeNode_snd`, `shakovSeq_row_symm`, `shakovSeqFiberEquivDivisors`, `ncard_shakovSeq_eq_sigma_zero`, `ncard_shakovSeq_int_eq_sigma_zero`, `hasSum_shakovSeq_X_pow`, `tsum_sigma_zero_eq_tsum_shakovSeq`, `tsum_sigma_zero_eq_tsum_shakovSeq_int` |
| [Properties.lean](Papers/arxiv_2510_22805/Properties.lean) | Section 2, row-sum recurrence (`line 364`), Proposition 7 (`lines 365–370`), Proposition 8 (`lines 372–380`) | `shakovRowSum`, `shakovRowSum_add_two`, `shakovRowSum_rec_sub`, `shakovRowAvg_eq`, `shakovSeq_two_pow`, `shakovSeq_two_pow_succ_sub_one`, `not_iff_prime_sq_add_one_zero`, `prime_sq_add_one_iff_shakovSeq_fiber`, `prime_sq_add_one_iff_shakovSeq_set_eq`, `prime_sq_add_one_iff_pos_and_fiber` |
| [Fibonacci.lean](Papers/arxiv_2510_22805/Fibonacci.lean) | Section 2, Figures 7–9 (`lines 388–509`), Proposition 9 (`fibonacci_prop`, `lines 511–534`), Corollary 10 & Cassini remark (`lines 536–544`), Corollary 11 (`lines 546–552`) | `shakovFib`, `shakovFibIndex`, `posToTreePath_shakovFibIndex_cycle`, `shakovFib_children_cases`, `shakovSeq_shakovFibIndex`, `composite_shakovFib_sq_add_one`, `not_cassini_unshifted_shakovFib`, `cassini_shakovFib`, `odd_sq_add_one_shakovFib`, `even_sq_add_one_shakovFib`, `not_isGreatest_shakovSeq_row_two`, `shakovZigzagPath`, `snd_shakovTreeWalk_shakovZigzagPath`, `isGreatest_shakovSeq_row`, `isGreatest_shakovSeq_oneIndexedRow` |

## Verification Commands

- `lake build --no-ansi -q PaperLib.Computability.RegularSequence.Basic PaperLib.Computability.RegularSequence.Closure PaperLib.Computability.RegularSequence.Convolution PaperLib.Computability.RegularSequence.ModularReduction 'Papers.arxiv_2510_22805'`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system 'Papers.arxiv_2510_22805'`

## 1. Proposition 8 boundary case at $n = 0$ (`main.tex`, lines 372–380, `arXiv:2510.22805v1`)

- **Source location**: Section 2, Proposition 8 and its proof (`main.tex`, lines 372–380).
- **Note**: Proposition 8 states without a positivity restriction on $n$ that the
  integer $n^2 + 1$ is prime if and only if $\{m : s(m) = n\} = \{2^n, 2^{n+1} - 1\}$, and the first
  line of the proof notes $s(2^n) = s(2^{n+1} - 1) = n$ for all $n \ge 0$. At $n = 0$, the two
  endpoints $2^0 = 1$ and $2^{0 + 1} - 1 = 1$ coincide, so $\{2^0, 2^1 - 1\} = \{1\}$ equals the
  unique occurrence $\{m \ge 1 : s(m) = 0\} = \{1\}$, whereas $0^2 + 1 = 1$ is a unit (neither
  prime nor composite; the converse step in line 379 treats $\neg\text{prime}(n^2 + 1)$ as
  composite with $\tau(n^2 + 1) > 2$). Similarly, for negative integers $n \le -1$, $s(m) \ge 0$
  gives $\{m \ge 1 : s(m) = n\} = \emptyset$ even when $n^2 + 1$ is prime (e.g. $n = -1$).
- **Lean counterexample** (`Papers/arxiv_2510_22805/Properties.lean`):
  - `Papers.arxiv_2510_22805.not_iff_prime_sq_add_one_zero`: proves that at $n = 0$,
    $\{m \in \mathbb{N} \mid 1 \le m \wedge s(m) = 0\} = \{2^0, 2^{0+1} - 1\}$ holds while
    $\mathrm{Nat.Prime}(0^2 + 1)$ fails.
- **Amended statements** (`Papers/arxiv_2510_22805/Properties.lean`):
  - `Papers.arxiv_2510_22805.prime_sq_add_one_iff_shakovSeq_fiber` and
    `Papers.arxiv_2510_22805.prime_sq_add_one_iff_shakovSeq_set_eq`: prove the equivalence for all
    integers $n \ge 1$ (and `Papers.arxiv_2510_22805.prime_sq_add_one_iff_int_fiber` over
    $\mathbb{Z}$ for $1 \le n$).
  - `Papers.arxiv_2510_22805.prime_sq_add_one_iff_pos_and_fiber`: proves across all $n \in
    \mathbb{N}$ that $n^2 + 1$ is prime if and only if $1 \le n$ and
    $\{m \ge 1 \mid s(m) = n\} = \{2^n, 2^{n+1} - 1\}$.

## 2. Post-Corollary 10 Cassini parity under $1$-indexed Fibonacci numbers (`main.tex`, line 544, `arXiv:2510.22805v1`)

- **Source location**: Section 2, paragraph following Corollary 10 (`main.tex`, line 544), relative
  to the Fibonacci indexing convention on line 511.
- **Note**: Line 511 defines the Fibonacci sequence by $F_{n+1} = F_n + F_{n-1}$
  with $1$-indexed initial values $F_1 = 0, F_2 = 1$ (so $F_n = f_{n-1}$ relative to the standard
  $0$-indexed sequence $f_0 = 0, f_1 = 1$). Line 544 then cites the $0$-indexed parity identities
  $F_{n-1} F_{n+1} - F_n^2 = (-1)^n$ (applied to $n = 2k$) and $F_{2k-1} F_{2k+3} - F_{2k+1}^2 = 1$
  (applied to $n = 2k + 1$) to factor $F_n^2 + 1$. Under $F_1 = 0, F_2 = 1$, the $+1$ index shift
  reverses the sign of $(-1)^n$: for instance, at $n = 6 > 4$ ($k = 3$), $F_5 F_7 - F_6^2 =
  3 \cdot 8 - 5^2 = -1 \ne (-1)^6$, and at $n = 7 > 4$ ($k = 3$),
  $F_5 F_9 - F_7^2 = 3 \cdot 21 - 8^2 = -1 \ne 1$.
- **Lean counterexample** (`Papers/arxiv_2510_22805/Fibonacci.lean`):
  - `Papers.arxiv_2510_22805.not_cassini_unshifted_shakovFib`: refutes both printed parity
    specializations under $F_1 = 0, F_2 = 1$ at $n = 6$ and $n = 7$.
- **Amended statements** (`Papers/arxiv_2510_22805/Fibonacci.lean`):
  - `Papers.arxiv_2510_22805.cassini_shakovFib`: proves $F_{n-1} F_{n+1} - F_n^2 = (-1)^{n-1}$
    for all $n \ge 2$.
  - `Papers.arxiv_2510_22805.odd_sq_add_one_shakovFib` and
    `Papers.arxiv_2510_22805.even_sq_add_one_shakovFib`: prove the resulting factorizations
    $F_{2k+1}^2 + 1 = F_{2k} F_{2k+2}$ ($k \ge 1$) and $F_{2k}^2 + 1 = F_{2k-2} F_{2k+2}$
    ($k \ge 2$).

## 3. Corollary 11 Fibonacci index of row maxima (`main.tex`, lines 546–552, `arXiv:2510.22805v1`)

- **Source location**: Section 2, Corollary 11 (`main.tex`, lines 546–552).
- **Note**: Section 2 indexes rows of the second-component tree by $n \ge 0$ via
  $2^n \le t < 2^{n+1}$ (`line 364` and `line 378`) and defines $F_1 = 0, F_2 = 1, F_3 = 1,
  F_4 = 2, F_5 = 3, \dots$ (`line 511`). Corollary 11 states that the largest integer on row
  $n \ge 1$ is $F_{2n}$ (matching $0$-indexed $f_{2n}$, which agrees accidentally at $n = 1$ since
  $F_2 = 1 = F_3$). On row $n = 2$ ($4 \le t < 8$, entries $2, 3, 3, 2$), the maximum is
  $3 = F_5 \ne F_4 = 2$; likewise, if rows were $1$-indexed ($2^{m-1} \le t < 2^m$), the second row
  ($2 \le t < 4$, entries $1, 1$) has maximum $1 = F_3 \ne F_4 = 2$.
- **Lean counterexample** (`Papers/arxiv_2510_22805/Fibonacci.lean`):
  - `Papers.arxiv_2510_22805.not_isGreatest_shakovSeq_row_two`: proves at $n = 2$ that $F_{2 \cdot
    2} = 2$ is neither the greatest element of row $2^2 \le t < 2^3$ nor the greatest element of
    the $1$-indexed second row $2^1 \le t < 2^2$.
- **Amended statements** (`Papers/arxiv_2510_22805/Fibonacci.lean`):
  - `Papers.arxiv_2510_22805.isGreatest_shakovSeq_row` and
    `Papers.arxiv_2510_22805.sup'_shakovSeq_row_eq_shakovFib`: prove that for every $0$-indexed
    row $n \ge 0$ ($2^n \le t < 2^{n+1}$), the largest integer on row $n$ is $F_{2n + 1}$ ($=
    \mathrm{Nat.fib}(2n)$), attained along both alternating zigzag paths of length $n$
    (`Papers.arxiv_2510_22805.snd_shakovTreeWalk_shakovZigzagPath`,
    `Papers.arxiv_2510_22805.shakovSeq_treePathToPos_shakovZigzagPath`).
  - `Papers.arxiv_2510_22805.isGreatest_shakovSeq_oneIndexedRow`: proves that on the $m$-th
    $1$-indexed row ($2^{m-1} \le t < 2^m$, $m \ge 1$), the largest integer is $F_{2m - 1}$.
