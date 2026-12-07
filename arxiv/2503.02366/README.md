# On $7^k$-Regular Partitions Modulo Powers of $7$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On $7^k$-regular partitions modulo powers of $7$*
- **Author(s)**: D. S. Gireesh, HemanthKumar B
- **Copyright**: Copyright © 2025 D. S. Gireesh, HemanthKumar B (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.02366 (`arXiv:2503.02366v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

This formalization covers the entire mathematical content of `main.tex` (`arXiv:2503.02366`, dated 2025-03-04), including complete algebraic proofs of the cited preliminary results of Garvan and Watson alongside every generating-function identity, $7$-adic valuation lemma, and Ramanujan-type congruence in the paper.

All definitions and theorems are checked in Lean 4 using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Module Overview

- [`Papers.arxiv_2503_02366.Defs`](Papers/arxiv_2503_02366/Defs.lean):
  - `etaProd`: infinite $q$-Pochhammer product $f_r = (q^r; q^r)_\infty$, unit criterion, expansion law, and reciprocity `partitionSeries_mul_etaProd_one` with `Nat.Partition.partitionSeries`.
  - `regPartitionCount`, `regPartitionSeries`: $\ell$-regular partition function $b_\ell(n)$ (`Fintype.card (Nat.Partition.restricted n (¬ l ∣ ·))`) and generating-function identity $b_\ell(q) = f_\ell / f_1$ (`regPartitionSeries_mul_etaProd_one`, `regPartitionSeries_eq_etaProd_mul_partitionSeries`).
  - `lambdaRecip`: explicit modular inverse $\lambda_m$ of $24$ modulo $7^m$, uniqueness (`eq_lambdaRecip_of_mod`), and progression-shift identities.
  - `garvanM`, `garvanX`, `coeffYOdd`, `coeffYEven`: Garvan's transition matrix $M = (m_{i, j})$ (Tables 1–2 and the $10$-term recurrence) and coefficient arrays $x_{k, j}$, $y^{(2k-1)}_{\beta, j}$, $y^{(2k)}_{\beta, j}$ with finite-support bounds.
  - `pi7`, `garvanM_pi7_ge`: $7$-adic valuation $\pi : \mathbb{Z} \to \mathbb{N} \cup \{\infty\}$ and Garvan's lower bounds on $\pi(m_{i,j})$, $\pi(m_{4i-1, i+j-1})$, $\pi(m_{4i-3, i+j-1})$, and $\pi(m_{4i, i+j})$.

- [`Papers.arxiv_2503_02366.ModularEquation`](Papers/arxiv_2503_02366/ModularEquation.lean):
  - $7$-dissection of Euler's pentagonal series (`pentagonalSeries_seven_dissection`) and Jacobi's cube series, yielding the four cubic relations among the dissection components and $S_3 + 8 q F_2^4 = -f_1^4$ (`pentagonalSeries_dissect_S3_identity`).
  - `xiUnit`, `garvanTUnit`, `xiSeries`, `xiInv`, `garvanT`, `garvanTInv`, `garvan_modular_equation`, and `xiInv_pow_seven_eq`: Garvan's degree-$7$ modular equation and monic degree-$7$ relation for $\xi^{-1}$ over $\mathbb{Z}[T^{-1}]$ in `ℤ⸨X⸩`.

- [`Papers.arxiv_2503_02366.Preliminaries`](Papers/arxiv_2503_02366/Preliminaries.lean):
  - `huff7`: modulo-$7$ huffing operator $H$ on `R⸨X⸩`, $7$-invariant linearity (`huff7_mul_of_left`, `huff7_mul_of_right`), and `PowerSeries.dissect 7` extraction (`huff7_single_mul_coe`).
  - `huff7_xiInv_pow`, `huff7_xiInv_four_mul_pow`: algebraic proofs of Garvan's huffing formulas for $\xi^{-i}$ and $\xi^{-4i}$ via the $7 \times 7$ multiplication matrix and Newton's identities.

- [`Papers.arxiv_2503_02366.GarvanGenFuns`](Papers/arxiv_2503_02366/GarvanGenFuns.lean):
  - `etaUnit`, `etaLaurent`: unit wrappers for $f_r$, $7$-invariance of `etaLaurent (7 * m) ^ z`, and un-expanded `PowerSeries.dissect 7` identities (`dissect_seven_one_X_pow_mul_eta_four_mul_sub_one`, `dissect_seven_five_X_pow_mul_eta_four_mul_sub_three`, `dissect_seven_six_X_pow_mul_eta_four_mul`, `dissect_seven_four_X_pow_mul_eta_four_mul_add_one`).
  - `partitionProgOdd`, `partitionProgEven`, `garvan_partition_genfun_odd`, `garvan_partition_genfun_even`: Garvan's partition generating functions for $p(7^{2k-1} n + \lambda_{2k-1})$ and $p(7^{2k} n + \lambda_{2k})$.

- [`Papers.arxiv_2503_02366.Valuations`](Papers/arxiv_2503_02366/Valuations.lean):
  - `pi7_garvanX_odd`, `pi7_garvanX_even`, `pi7_garvanX_two_mul_sub_one`: $7$-adic valuation bounds for Garvan's vectors $x_{k, j}$.
  - `pi7_coeffYOdd_odd`, `pi7_coeffYOdd_even`, `pi7_coeffYEven`: inductive $7$-adic valuation bounds for $y^{(2k-1)}_{\beta, j}$ and $y^{(2k)}_{\beta, j}$.
  - `garvanX_three_one_mod`, `not_pow_dvd_garvanX_three_one`: exact residue $x_{3, 1} \equiv 245 \pmod{343}$.

- [`Papers.arxiv_2503_02366.Congruences`](Papers/arxiv_2503_02366/Congruences.lean):
  - `regPartitionProgOddA`, `regPartitionProgOddB`, `regPartitionProgEven`, `regPartition_genfun_odd_evenStep`, `regPartition_genfun_odd_oddStep`, `regPartition_genfun_even`: arithmetic-progression generating functions for $b_{7^{2k-1}}$ and $b_{7^{2k}}$.
  - `watson_congruence_odd`, `watson_congruence_even`, `chowla_counterexample_243`: Watson's congruences for $p(n)$ and Chowla's counterexample $7^3 \nmid p(243)$.
  - `regPartition_seven_pow_odd_congruence`, `regPartition_seven_pow_even_congruence`: main congruences modulo $7^{k+\beta}$ for $b_{7^{2k-1}}$ and $b_{7^{2k}}$.
  - `wang_seven_regular_congruence`, `adiga_dasappa_fortyNine_regular_congruence`: $k = 1$ specializations to $7$- and $49$-regular partitions.
  - `card_partition_five`, `regPartitionCount_seven_five`, `regPartitionCount_fortyNine_five`: concrete benchmark evaluations.
  - Umbrella export: [`Papers.arxiv_2503_02366`](Papers/arxiv_2503_02366/).

## Source Mapping

- **Section 1 (Introduction)**:
  - Partition generating functions and $b_\ell(n)$: `Defs.lean` (`etaProd`, `regPartitionCount`, `regPartitionSeries_mul_etaProd_one`)
  - Chowla's counterexample $7^3 \nmid p(243)$: `Congruences.lean` (`chowla_counterexample_243`)
  - Watson's congruences and Garvan's generating functions: `GarvanGenFuns.lean` (`garvan_partition_genfun_odd`, `garvan_partition_genfun_even`) and `Congruences.lean` (`watson_congruence_odd`, `watson_congruence_even`)
  - Tables 1–2 and recurrence for $m_{i, j}$: `Defs.lean` (`garvanMBase`, `garvanM`, `garvanM_rec`)
  - Main Theorem (`regPartition_seven_pow_odd_congruence`, `regPartition_seven_pow_even_congruence`) and $k = 1$ specializations (`wang_seven_regular_congruence`, `adiga_dasappa_fortyNine_regular_congruence`): `Congruences.lean`
- **Section 2 (Preliminaries)**:
  - Degree-$7$ modular equation and $7$-dissections: `ModularEquation.lean`
  - Huffing operator $H$ and Garvan's formulas for $\xi^{-i}$ and $\xi^{-4i}$: `Preliminaries.lean`
  - $\eta$-quotient huffing lemmas: `GarvanGenFuns.lean` (`huff7_eta_four_mul_sub_one`, `huff7_eta_four_mul_sub_three`, `huff7_eta_four_mul`)
- **Section 3 (Generating Functions)**:
  - Generating functions for $b_{7^{2k-1}}$ and $b_{7^{2k}}$: `Congruences.lean` (`regPartition_genfun_odd_evenStep`, `regPartition_genfun_odd_oddStep`, `regPartition_genfun_even`)
- **Section 4 (Proof of Congruences)**:
  - $7$-adic valuation lemmas for $m_{i, j}$, $x_{k, j}$, $y^{(2k-1)}_{\beta, j}$, and $y^{(2k)}_{\beta, j}$: `Defs.lean` (`garvanM_pi7_ge`) and `Valuations.lean`
  - Proof of the main congruences: `Congruences.lean`
