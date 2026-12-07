# Formalization of *Proofs Of Three Geode Conjectures*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Proofs Of Three Geode Conjectures*
- **Author(s)**: Tewodros Amdeberhan, Doron Zeilberger
- **Copyright**: Copyright © 2025 Tewodros Amdeberhan, Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.17862 (`arXiv:2506.17862v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

This project provides a complete, `sorry`-free Lean 4 formalization of every theorem, proof ingredient, example, and closing remark in `geode.tex` (`arXiv:2506.17862v1`, compiled through `\end{document}` at line 466), proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). All paper-specific definitions, lemmas, and theorems live inside `namespace Papers.arxiv_2506_17862` and build directly on the reusable multivariate Hyper-Catalan, Lagrange inversion, and Geode series infrastructure in `PaperLib.Combinatorics.Enumerative.HyperCatalan.Defs`, `PaperLib.Combinatorics.Enumerative.HyperCatalan.ClosedForm`, and `PaperLib.Combinatorics.Enumerative.HyperCatalan.Geode`, as well as Mathlib's `Nat.Partition`.

## Notation & Index Conventions

In Section 1 of the paper, the defining equation is written in shifted 1-based form
$$0 = 1 - \alpha + \sum_{k \ge 1} t_k \alpha^{k+1},$$
so variable $t_k$ has exponent $k + 1$ (e.g., $t_1, t_2$ have exponents $2, 3$ in Theorem 1.1, $t_s, t_t$ have exponents $s + 1, t + 1$ in the third closing remark, compiled Remark 3.4, and $2, 3, \dots, 2a + 1$ in Theorem 3.1 and the fourth closing remark, compiled Remark 3.5). In Section 2, the text temporarily switches to unshifted exponents $\alpha^a, \alpha^{a+1}$ for $t_a, t_{a+1}$ (with minor typographical slips `t_2+t_3` at line 221 and `m_2, m_3` at lines 252 and 257). The formalization preserves both conventions faithfully:

- `conj1` (`G12 m₁ m₂`) and `conj1_geode` (`geode (single 1 m₁ + single 2 m₂)`) match Theorem 1.1 on exponents $(2, 3)$.
- `conj2` matches Theorem 2.1 verbatim on `Nat.geode ![a, a + 1]` for $a \ge 1$, `conj2_geode_unshifted` gives the 1-based `geode` entry with $a - 2$ leading zeros for $a \ge 2$, and `conj2_shifted` / `conj2_geode` give the shifted 1-based formula for $a - 1$ leading zeros (exponents $(a + 1, a + 2)$).

## Section-to-Module Mapping

| Source Section (`geode.tex`) | Mathematical Content | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| §1 (`194–220`) | Shifted series `S = 1 + S₁ G`, Lagrange inversion, `n = 3, 4` examples | [`Defs.lean`](Papers/arxiv_2506_17862/Defs.lean) | `geodeArity`, `hyperCatalanSeries`, `geodeSeries`, `C2_eq_div`, `C12_eq_rat`, `polyP`, `polyP_one_two_three`, `polyP_one_two_four` |
| §1 (`221–243`) | WZ telescoping pair `(F, H)` and Theorem 1.1 (`conj1`) | [`ConjectureOneTwo.lean`](Papers/arxiv_2506_17862/ConjectureOneTwo.lean) | `wzF`, `wzH`, `wzF_eq_wzH_sub`, `polyP_neg_self`, `polyP_eq_add_mul`, `polyP_two_eq_add_mul_G12`, `conj1`, `conj1_geode` |
| §2 (`250–284`) | Consecutive arity WZ proof and Theorem 2.1 (`conj2`) | [`ConjectureOneTwo.lean`](Papers/arxiv_2506_17862/ConjectureOneTwo.lean) | `geode_consecutive_factorial_mul`, `conj2`, `conj2_shifted`, `conj2_geode`, `conj2_geode_unshifted` |
| §3 (`293–308`) | Theorem 3.1 (`conj3`) and $2a$-variate Lagrange inversion | [`ConjectureThree.lean`](Papers/arxiv_2506_17862/ConjectureThree.lean) | `conj3`, `conj3_diag`, `conj3_geodeSeries`, `hyperCatalan_twoA_eq_rat`, `hyperCatalan_twoA_eq_multinomial_rat`, `hyperCatalan_twoA_signed_eq_multinomial_rat` |
| §3 (`309–312`) | $a = 1$ Wilf–Zeilberger certificate `R(n, m)` and Geode sum | [`ConjectureThreeCaseOne.lean`](Papers/arxiv_2506_17862/ConjectureThreeCaseOne.lean) | `fThree`, `wzCertR`, `gThree`, `conj3_a_eq_one_wz_step`, `conj3_a_eq_one_wz_cert_step`, `conj3_a_eq_one_wz_sum`, `G12_alt_eq_fThree`, `conj3_a_eq_one_geode_sum` |
| §3 (`336–415`) | Bounded-partition equivalence (`Nat.Partition`) and Claims 1–2 via constant-term extraction | [`ConjectureThreePartitions.lean`](Papers/arxiv_2506_17862/ConjectureThreePartitions.lean) | `boundedPartitionFinset`, `boundedPartitionEquiv`, `partFinset`, `claim2_eval`, `claim2`, `claim1`, `conj3_claim_star`, `conj3_claim_star_star`, `conj3_claim`, `conj3_claim_partition` |
| §3 (`313–342`) | $a > 1$ polynomial division by $t_{2a} - f$ bridging Lagrange inversion to `\eqref{conj3claim}` | [`ConjectureThreeBridge.lean`](Papers/arxiv_2506_17862/ConjectureThreeBridge.lean) | `polyTwoAAlt`, `polyTwoAAlt_self_eq_zero`, `polyTwoAAlt_eq_sub_mul_geode`, `polyTwoAAlt_eq_sub_mul_double_sum`, `geode_twoA_alt_sum_eq_conj3_claim_lhs`, `geode_twoA_alt_sum_eq_pow` |
| §3 closing remarks, compiled Remarks 3.2–3.5 (`418–438`) | Fuss–Catalan single-axis reduction, `G[m₁-1,m₂]+G[m₁,m₂-1]=C[m₁,m₂]`, non-consecutive two-variable sum, generalized $2a$-variate geometric collapse | [`Remarks.lean`](Papers/arxiv_2506_17862/Remarks.lean) | `remark_3_1`, `remark_3_1_leading_zeros`, `remark_3_2_C12`, `remark_3_2_C2`, `conj1_of_recurrence`, `remark_3_3`, `remark_3_3_G2`, `genAltCoeff`, `remark_3_4`, `remark_3_4_diag`, `remark_3_4_geodeSeries` |

## Formalization Notes

None.
