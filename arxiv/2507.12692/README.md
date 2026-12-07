# Classification of Three-Dimensional Nijenhuis Leibniz Algebras (`arXiv:2507.12692v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tianshui Ma and Chan Zhao, *"Classification of three-dimensional Nijenhuis
Leibniz algebras"*, `arXiv:2507.12692v1`
(`NijOperatorsOn3-DLeibAlgs.tex`).

## Scope

This formalization covers all thirteen three-dimensional real left Leibniz algebras from the Ayupov–
Omirov–Rakhimov classification, the Nijenhuis operator predicate via
`LeftLeibnizAlgebra.IsNijenhuisOp` (`PaperLib.Algebra.NonAssociative.Leibniz.Nijenhuis`), the
complete classification of Nijenhuis operators across all thirteen types (`thm_3nb1` through
`thm_3nb13`, Theorems 2.1–2.13), and the Section 3 Nijenhuis Leibniz bialgebra
compatibility, co-Nijenhuis operator, $S$-admissibility, classical Leibniz Yang–Baxter equation,
and triangular cobracket definitions (`IsNijenhuisLeibnizBialgebraCompat`, `IsCoNijenhuisOp`,
`IsSAdmissible`, `IsCLYBeSolution`, `triangularCobracket`) together with an unconditional
non-degenerate witness (`alg5_triangular_section3_witness`).

## Formalization Notes

Three minor typographical discrepancies between displayed theorem matrices and their derivations in
the compiled source `NijOperatorsOn3-DLeibAlgs.tex`
(`arXiv:2507.12692v1`) are repaired in the main classification theorems and accompanied by formal
counterexamples and sharp repair proofs in `Papers/arxiv_2507_12692/Errata.lean`:

1. **Theorem 2.1 (`\label{thm:3nb1}`, `NijOperatorsOn3-DLeibAlgs.tex:277–283` vs. proof Case (IIA) at
   lines `354` and `371`)**: In Case (3) ($p_1 \neq 0$), the theorem display prints the $(3,3)$
   matrix entry as $\frac{p_2^2}{2 p_1} - k_1$, whereas proof Case (IIA) derives
   $p_3 = \frac{p_2^2}{2 p_1} + k_1$. `Papers.arxiv_2507_12692.erratum_thm_3nb1_case3_counterexample`
   refutes the printed sign at $(k_1, p_1, p_2) = (1, 1, 0)$ on `Alg1`, and
   `Papers.arxiv_2507_12692.erratum_thm_3nb1_case3_repaired` (together with `thm_3nb1`) proves the
   repaired formula $\frac{p_2^2}{2 p_1} + k_1$ for all $p_1 \neq 0$.
2. **Theorem 2.2 (`\label{thm:3nb2}`, `NijOperatorsOn3-DLeibAlgs.tex:415–421` vs. proof Case (IA2) at
   lines `495–510`)**: In Case (2) ($\ell_2 \neq k_1$), the theorem display prints row 3 as
   $(\ell_2 - k_1,\; 0,\; \ell_2)$, whereas proof Case (IA2) derives
   $N(g) = (k_1 - \ell_2) e + p_2 f + \ell_2 g$ with arbitrary $p_2 \in \mathbb{R}$.
   `Papers.arxiv_2507_12692.erratum_thm_3nb2_case2_not_sufficient` refutes sufficiency at
   $(k_1, \ell_2) = (0, 1)$, `Papers.arxiv_2507_12692.erratum_thm_3nb2_case2_not_necessary`
   exhibits a valid Nijenhuis operator with $p_2 = 1$ omitted by all printed cases of Theorem 2.2,
   and `Papers.arxiv_2507_12692.erratum_thm_3nb2_case2_repaired` (together with `thm_3nb2`) proves
   the repaired row $(k_1 - \ell_2,\; p_2,\; \ell_2)$.
3. **Theorem 2.9 (`\label{thm:3nb9}`, `NijOperatorsOn3-DLeibAlgs.tex:1404–1410` vs. proof Case (IIB2)
   at lines `1651` and `1661`)**: In Case (9) ($k_2 \neq 0$, $k_1 \neq \ell_2$), the theorem display
   prints the $(3,3)$ matrix entry as $k_1 + \ell_2$, whereas proof Case (IIB2) derives
   $p_3 = k_2 + \ell_2$. `Papers.arxiv_2507_12692.erratum_thm_3nb9_case9_counterexample` refutes
   the printed entry at $(k_1, k_2, \ell_2, p_1) = (0, 1, 1, 1)$ on `Alg9`, and
   `Papers.arxiv_2507_12692.erratum_thm_3nb9_case9_repaired` (together with `thm_3nb9`) proves the
   repaired entry $k_2 + \ell_2$.

In Section 3 (`\label{de:yy}`, `NijOperatorsOn3-DLeibAlgs.tex:2440–2473`),
`IsNijenhuisLeibnizBialgebraCompat`, `IsCoNijenhuisOp`, `IsSAdmissible`, `IsCLYBeSolution`, and
`triangularCobracket` formalize condition (2) (`IsNijenhuisOp N`), the co-Nijenhuis operator
equation dual to (2), the four explicit compatibility equations (4), the $S$-admissibility equations, and the classical Leibniz Yang–Baxter equation, while conditions (1) and (3) are cited from the external manuscript `[MSZ]`
without displayed axioms in `arXiv:2507.12692v1`.

## Module Overview

- `Papers/arxiv_2507_12692.lean`: top-level umbrella re-exporting all paper modules.
- `Papers/arxiv_2507_12692/Defs.lean`: Nijenhuis operator recall (`IsNijenhuisOp`), the thirteen
  three-dimensional real left Leibniz algebras (`Leibniz3D`, `Alg1`–`Alg13`) with `LeftLeibnizRing`
  and `LeftLeibnizAlgebra ℝ` instances, basis coordinate parameterization (`NParams`, `opEquivParams`,
  `opEquivMatrix`), and Section 3 definitions (`IsNijenhuisLeibnizBialgebraCompat`,
  `IsCoNijenhuisOp`, `IsSAdmissible`, `IsCLYBeSolution`, `triangularCobracket`) with the
  unconditional witness `alg5_triangular_section3_witness`.
- `Papers/arxiv_2507_12692/Types1To4.lean`: Nijenhuis operator classifications `thm_3nb1`–`thm_3nb4`
  (Theorems 2.1–2.4) on `Alg1`–`Alg4`.
- `Papers/arxiv_2507_12692/Types5To8.lean`: Nijenhuis operator classifications `thm_3nb5`–`thm_3nb8`
  (Theorems 2.5–2.8) on `Alg5`–`Alg8`.
- `Papers/arxiv_2507_12692/Types9To10.lean`: Nijenhuis operator classifications
  `thm_3nb9`–`thm_3nb10` (Theorems 2.9–2.10) on `Alg9`–`Alg10`.
- `Papers/arxiv_2507_12692/Types11To13.lean`: Nijenhuis operator classifications
  `thm_3nb11`–`thm_3nb13` (Theorems 2.11–2.13) on `Alg11`–`Alg13`.
- `Papers/arxiv_2507_12692/Errata.lean`: formal counterexamples on `Alg1`, `Alg2`, and `Alg9`
  refuting the un-repaired printed formulas in Theorems 2.1, 2.2, and 2.9, together with proofs
  of the repaired formulas.

## Source & Attribution

- **Title**: *Classification of three-dimensional Nijenhuis Leibniz algebras*
- **Author(s)**: Tianshui Ma, Chan Zhao
- **Copyright**: Copyright © 2025 Tianshui Ma, Chan Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.12692 (`arXiv:2507.12692v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
