# Nontrivial Solutions to a Cubic Identity and the Factorization of $n^2+n+1$

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Hajrudin Fejzić, *"Nontrivial Solutions to a Cubic Identity and the Factorization of $n^2+n+1$"* (`arXiv:2508.14937v4`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Nontrivial Solutions to a Cubic Identity and the Factorization of $n^2+n+1$*
- **Author(s)**: Hajrudin Fejzić
- **Copyright**: Copyright © 2026 Hajrudin Fejzić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.14937 (`arXiv:2508.14937v4`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Module Structure

The paper investigates positive nontrivial integer solutions $(k, x)$ to the modified Nicomachus cubic identity
\[
  \sum_{j=1}^{n} j^3 + x^3 - k^3 = \left(\sum_{j=1}^{n} j + x - k\right)^2,
\]
showing via the change of variables $k = a - 1$, $x = b + 1$ that nontrivial positive solutions correspond to positive representations $(a, b) \in \mathbb{Z}_{>0}^2$ of $a^2 + ab + b^2 = n^2 + n + 1$ outside the trivial families, and characterizing their existence in terms of the prime factorization of $N = n^2 + n + 1$ in the Eisenstein integers $\mathbb{Z}[\omega]$.

- **[`Papers/arxiv_2508_14937.lean`](Papers/arxiv_2508_14937/)**: Root module re-exporting all paper formalization modules under `namespace Papers.arxiv_2508_14937`.
- **[`Papers/arxiv_2508_14937/CubicIdentity.lean`](Papers/arxiv_2508_14937/CubicIdentity.lean)**:
  - `sigma`, `sigma_def`, `sigmaCube`, `sigmaCube_def`, `two_mul_sigma`, and `nicomachus_identity` ($\sigma^3(n) = (\sigma(n))^2$).
  - `IsCubicIdentitySol`, trivial solution families (`trivial_sol_diag`, `trivial_sol_sub_one_two`, `trivial_sol_zero_succ`), and algebraic reductions `isCubicIdentitySol_iff_quad` and `isCubicIdentitySol_sub_one_add_one_iff`.
  - `IsNontrivialPositiveSol`, `IsNontrivialQuadSol`, coordinate-wise constraint equivalences (`isNontrivialPositiveSol_iff_coord_ne`, `isNontrivialQuadSol_iff_coord_ne`), their bijection `isNontrivialPositiveSol_iff_quadSol`, and concrete non-vacuity witnesses (`nontrivialPositiveSol_nine`, `nontrivialPositiveSol_twenty_two`).
  - Concrete errata counterexamples `counterexample_omitted_trivial_sol` and `counterexample_zero_corollary`.
- **[`Papers/arxiv_2508_14937/Main.lean`](Papers/arxiv_2508_14937/Main.lean)**:
  - `representation_by_norm_iff`, `representation_by_norm_exists_iff`, and `representation_by_norm_count` (Theorem 1: Euler–Gauss representation count $6 \prod_{p \mid n,\, p \equiv 1 \pmod 3} (v_p(n) + 1)$).
  - `prime_dvd_quadFormN`, `factorization_three_quadFormN_le_one`, and `factorization_three_quadFormN_eq_one` (Lemma 2: prime divisors of $n^2 + n + 1$ are $3$ or $\equiv 1 \pmod 3$, with $v_3(n^2 + n + 1) \le 1$).
  - `quadFormN_not_isSquare`, `orbit_existsUnique_positive_sol` (Lemma 1: unique positive representative in each unit orbit, with non-vacuity witness `orbit_existsUnique_positive_sol_witness`), `six_mul_posRepCount_eq_normRepCount`, and `posRepCount_eq`.
  - `exists_nontrivialPositiveSol_iff_two_prime_factors_mod_three_eq_one` and `exists_nontrivialQuadSol_iff_two_prime_factors_mod_three_eq_one` (Theorem 2: nontrivial positive solutions exist iff $n^2 + n + 1$ has at least two prime factors $\equiv 1 \pmod 3$, counted with multiplicity).
  - `exists_nontrivialPositiveSol_iff_ne_prime_and_ne_three_mul_prime` (Corollary 1: for $n \ge 1$, nontrivial positive solutions exist iff $n^2 + n + 1$ is neither prime nor $3p$ for a prime $p$).
  - Direct disproofs `not_literal_th2_without_one_n` and `not_literal_corollary_without_one_le` for the two source discrepancies.
- **Supporting Library Modules**:
  - [`PaperLib/NumberTheory/Zsqrtd/EisensteinPrimes.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Zsqrtd/EisensteinPrimes.lean): Ring arithmetic, $6$-element unit group, unit orbits, Euclidean division, unique factorization, and prime classification in `QuadraticAlgebra.EisensteinInt` ($\mathbb{Z}[\omega]$).
  - [`PaperLib/NumberTheory/Zsqrtd/EisensteinNormRepresentation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Zsqrtd/EisensteinNormRepresentation.lean): Euler–Gauss representation count for $a^2 + ab + b^2 = n$.

## Scope & Statement Notes

All theorems in this formalization are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two minor boundary conditions left implicit in the preprint's statements are made explicit in the formalized statements and documented with concrete counterexamples and disproofs in [Formalization Notes](#formalization-notes).

## Formalization Notes

### Statement Notes and Errata for `arXiv:2508.14937v4`

Formalization notes for Hajrudin Fejzić, *"Nontrivial Solutions to a Cubic Identity and the Factorization of $n^2+n+1$"*, `arXiv:2508.14937v4` (`mladen7.tex`).

### 1. Exclusion of the Trivial Solution $(k, x) = (0, n + 1)$ (`mladen7.tex`, Section 2 & Section 4)

- **Compiled source location**: `mladen7.tex`, lines 68, 85, and 174 (Section 2 and Theorem 2 restatement).
- **Statement discrepancy**: Section 2 imposes the nontriviality constraints $x \ne k$, $x \ne 2$, and $k \ne n - 1$ (equivalently $a \ne b + 2$, $b \ne 1$, and $a \ne n$ under $k = a - 1$, $x = b + 1$), and line 174 restates Theorem 2 as requiring positive solutions with $a \ne b + 2$ and $(a, b) \ne (n, 1)$. This omits the trivial solution $(k, x) = (0, n + 1)$ (equivalently $(a, b) = (1, n)$, corresponding to Nicomachus's identity at $n + 1$: $\sigma^3(n) + (n + 1)^3 - 0^3 = (\sigma(n) + n + 1)^2$), even though the proof of Theorem 2 on line 211 explicitly excludes both $(n, 1)$ and $(1, n)$ as trivial.
- **Counterexample**: At $n = 2$, $N = 2^2 + 2 + 1 = 7$ is prime (having only one prime factor $\equiv 1 \pmod 3$), yet $(k, x) = (0, 3)$ (i.e., $(a, b) = (1, 2)$) satisfies $\sigma^3(2) + 3^3 - 0^3 = (\sigma(2) + 3 - 0)^2$, $a = 1 > 0$, $b = 2 > 0$, $a \ne b + 2$, $b \ne 1$, and $a \ne 2$. Verified in `Papers.arxiv_2508_14937.counterexample_omitted_trivial_sol` (`Papers/arxiv_2508_14937/CubicIdentity.lean`) and as a direct disproof of the literal Section 2 / line 174 equivalence in `Papers.arxiv_2508_14937.not_literal_th2_without_one_n` (`Papers/arxiv_2508_14937/Main.lean`).
- **Resolution in formalization**: `Papers.arxiv_2508_14937.IsNontrivialPositiveSol` and `Papers.arxiv_2508_14937.IsNontrivialQuadSol` exclude both $(k, x) = (n - 1, 2)$ and $(k, x) = (0, n + 1)$ (equivalently $(a, b) = (n, 1)$ and $(a, b) = (1, n)$, and equivalently the coordinate-wise constraints $b \ne 1, a \ne n, a \ne 1, b \ne n$ as proved in `isNontrivialQuadSol_iff_coord_ne` and `isNontrivialPositiveSol_iff_coord_ne`), matching the proof in Section 4.

### 2. Assumption $n \ge 1$ in Corollary 1 (`mladen7.tex`, Section 5)

- **Compiled source location**: `mladen7.tex`, lines 249–255 (`Corollary \ref{c}`).
- **Statement discrepancy**: Corollary 1 states without restricting $n \ge 1$ that $\sigma^3(n) + x^3 - k^3 = (\sigma(n) + x - k)^2$ has a nontrivial solution $(k, x, n)$ if and only if $N = n^2 + n + 1$ is neither prime nor three times a prime.
- **Counterexample**: At $n = 0$, $N = 0^2 + 0 + 1 = 1$ is neither prime nor $3p$ for any prime $p$, yet $a^2 + ab + b^2 = 1$ has no solutions with $a > 0$ and $b > 0$ (since $a, b \ge 1 \implies a^2 + ab + b^2 \ge 3$), so no nontrivial positive solution exists. Verified in `Papers.arxiv_2508_14937.counterexample_zero_corollary` (`Papers/arxiv_2508_14937/CubicIdentity.lean`) and as a direct disproof in `Papers.arxiv_2508_14937.not_literal_corollary_without_one_le` (`Papers/arxiv_2508_14937/Main.lean`).
- **Resolution in formalization**: `Papers.arxiv_2508_14937.exists_nontrivialPositiveSol_iff_ne_prime_and_ne_three_mul_prime` includes the hypothesis `1 ≤ n`.
