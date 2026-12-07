# Extending Hridaya Kolam to Multiple Loops: A Study of Non-Coprime Dot--Arm Structures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, algorithm, sequence tables,
and examples from Atanu Manna and Suvra Kanti Chakraborty, *Extending Hridaya Kolam to Multiple
Loops: A Study of Non-Coprime Dot--Arm Structures* (`arXiv:2510.18907v1`).

## Source & Attribution

- **Title**: *Extending Hridaya Kolam to Multiple Loops: A Study of Non-Coprime Dot--Arm Structures*
- **Author(s)**: Atanu Manna, Suvra Kanti Chakraborty
- **Copyright**: Copyright © 2025 Atanu Manna, Suvra Kanti Chakraborty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.18907 (`arXiv:2510.18907v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Section-to-Module Map

| Source section | Mathematical content | Lean module & declarations |
|:--- |:--- |:--- |
| Section 2.1 | Modular sequences $a_k^{(r)}$, cycle length $\ell = m / \gcd(m, n)$, truncated cycles $S^{(r)}$, closed cycles, and periodicity | [`Papers/arxiv_2510_18907/Basic.lean`](Papers/arxiv_2510_18907/Basic.lean) (`kolamModDot`, `kolamResDot`, `kolamCycleLen`, `kolamFirstCycle`, `kolamClosedCycle`, `kolamModDot_eq_iff`, `kolamFirstCycle_nodup`) |
| Section 2.1 (Examples 1–2) | Worked sequences and 2-loop dot partitions for $(m, n) = (4, 6)$ and $(6, 4)$ | [`Papers/arxiv_2510_18907/MultiLoopPartition.lean`](Papers/arxiv_2510_18907/MultiLoopPartition.lean) (`example1_m4_n6`, `example2_m6_n4`) |
| Section 2.2 (Proposition 1) | Partition of $\{0, \dots, m - 1\}$ and $\{1, \dots, m\}$ into $d = \gcd(m, n)$ disjoint loops of size $m / d$ | [`Papers/arxiv_2510_18907/MultiLoopPartition.lean`](Papers/arxiv_2510_18907/MultiLoopPartition.lean) (`prop1_residue_partition`, `prop1_dotLevel_partition`, `prop1_disjoint_loop_count`) |
| Section 2.2 (Remarks 1–2) | Non-degeneracy ($m \nmid n$, $\ell \ge 2$) vs. constant-level degeneracy ($m \mid n$, $\ell = 1$) | [`Papers/arxiv_2510_18907/MultiLoopPartition.lean`](Papers/arxiv_2510_18907/MultiLoopPartition.lean) (`remark1_not_divides_nondegenerate`, `remark2_divides_degenerate`) |
| Section 3 (Algorithm 1) | Radial-arm `while`-loop construction, termination at $L = \mathrm{lcm}(m / d, n)$, and polar-to-Cartesian embedding in $\mathbb{R}^2$ | [`Papers/arxiv_2510_18907/PolarAlgorithm.lean`](Papers/arxiv_2510_18907/PolarAlgorithm.lean) (`kolamDotArm`, `kolamLoopLen`, `algo1Run_eq_algo1Coords`, `armAngle`, `polarToPlane`, `polarToPlane_injOn`) |
| Section 3.1 (Table & Proposition 2) | Total visited count $N = \frac{m n}{\gcd(m / d, n)}$, exhaustive coverage iff $\gcd(m / d, n) = 1$, and all 25 table rows ($2 < m, n \le 12$) | [`Papers/arxiv_2510_18907/ExhaustiveCoverage.lean`](Papers/arxiv_2510_18907/ExhaustiveCoverage.lean) (`card_total_dotArm_visited`, `prop2_exhaustive_coverage_iff`, `table_sec3_1_generated_sequences`) |
| Section 3.1 (Example 3) & Section 4 | Decomposition of $(6, 4)$ into two $3 \times 4$ loops, 13 exhaustive pairs (Section 4.1), and 11 partial pairs (Section 4.2) | [`Papers/arxiv_2510_18907/ExhaustiveCoverage.lean`](Papers/arxiv_2510_18907/ExhaustiveCoverage.lean) (`example3_m6_n4_decomposition`, `section4_1_exhaustive_pairs`, `section4_2_partial_pairs`) |
