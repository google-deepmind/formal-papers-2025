# On the Integral Representations of the $k$-Pell and $k$-Pell-Lucas Numbers (`arXiv:2501.12577`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Achariya Nilsrakoo and Weerayuth Nilsrakoo, *On the Integral Representations of the $k$-Pell and $k$-Pell-Lucas Numbers* (`arXiv:2501.12577`, Thai Journal of Mathematics 23 No. 1 (2025) 9–19).

## Source & Attribution

- **Title**: *On the Integral Representations of the $k$-Pell and $k$-Pell-Lucas Numbers*
- **Author(s)**: Achariya Nilsrakoo, Weerayuth Nilsrakoo
- **Copyright**: Copyright © 2025 Achariya Nilsrakoo, Weerayuth Nilsrakoo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.12577 (`arXiv:2501.12577v1`); Thai Journal of Mathematics 23 No. 1 (2025) 9-19
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every definition, lemma, theorem, and corollary from `arXiv:2501.12577` is formalized and proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Preliminaries)**: Defines the $k$-Pell numbers $P_{k,n}$ (`kPell`) and $k$-Pell-Lucas numbers $Q_{k,n}$ (`kPellLucas`), connects them to the canonical Lucas sequences `LinearRecurrence.lucasU` and `LinearRecurrence.lucasV` over any commutative ring as well as the classical Pell (`pell`), Pell-Lucas (`pellLucas`), Fibonacci (`Nat.fib`), and Lucas (`lucas`) sequences, establishes Binet's formulas, and proves Lemmas 2.1 and 2.2.
- **Section 3 (Main Results)**: Proves the definite integral representations over $[-1, 1]$ for $P_{k,\ell n}$ (Theorem 3.1), $P_{k,2n}$ and $P_{k,2n+1}$ (Corollary 3.2), $Q_{k,\ell n}$ (Theorem 3.5), $P_{k,\ell n+r}$ (Theorem 3.8), and $Q_{k,\ell n+r}$ (Theorem 3.11) using fundamental theorem of calculus and integration by parts, together with all specializations to Pell, Pell-Lucas, Fibonacci, and Lucas numbers at $k = 1$ and $k = 4$ (Corollaries 3.3, 3.4, 3.6, 3.7, 3.9, 3.10, 3.12, and 3.13).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Preliminaries, Lemmas 2.1–2.2) | `Papers/arxiv_2501_12577/Binet.lean` | `kPell`, `kPellLucas`, `pell`, `pellLucas`, `lucas`, `phiK`, `deltaK`, `kPell_binet`, `kPellLucas_binet`, `kPellLucas_add_two_mul_sqrt_mul_kPell`, `kPellLucas_sub_two_mul_sqrt_mul_kPell`, `kPellLucas_sq_sub_four_mul_kPell_sq`, `two_mul_kPell_add`, `two_mul_kPellLucas_add` |
| Section 3 (Theorems 3.1, 3.5; Corollaries 3.2–3.4, 3.6–3.7) | `Papers/arxiv_2501_12577/IntegralRepresentations.lean` | `kPell_mul_eq_integral`, `kPell_two_mul_eq_integral`, `kPell_two_mul_add_one_eq_integral`, `pell_mul_eq_integral`, `fib_mul_eq_integral`, `kPellLucas_mul_eq_integral`, `pellLucas_mul_eq_integral`, `lucas_mul_eq_integral` |
| Section 3 (Theorems 3.8, 3.11; Corollaries 3.9–3.10, 3.12–3.13) | `Papers/arxiv_2501_12577/ShiftedRepresentations.lean` | `kPell_mul_add_eq_integral`, `pell_mul_add_eq_integral`, `fib_mul_add_eq_integral`, `kPellLucas_mul_add_eq_integral`, `pellLucas_mul_add_eq_integral`, `lucas_mul_add_eq_integral` |
| Umbrella export | `Papers/arxiv_2501_12577.lean` | Re-exports all modules in `Papers.arxiv_2501_12577` |
