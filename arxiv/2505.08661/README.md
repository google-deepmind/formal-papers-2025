# Composition Operators on $H^{p,q,s}(B_n)$ of $\mathbb{C}^n$ (`arXiv:2505.08661`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hongxin Chen and Xuejun Zhang, *"Composition Operators on $H^{p,q,s}(B_n)$ of $\mathbb{C}^n$"*, proving all definitions, Section 2 preliminary estimates, Theorem 3.1(1)–(6), and Theorem 3.2 completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero megatheorems.

## Source & Attribution

- **Title**: *Composition Operators on $\bf H^{p,q,s}(B_{n})$ of $\bf \mathbb{C}^{n}$*
- **Author(s)**: Hongxin Chen, Xuejun Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2505.08661 (`arXiv:2505.08661v1`); arXiv math.CV (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Formalization License**: Apache License, Version 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0) for the Lean 4 formalization code.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All formal mathematical definitions (Definitions 1.1–1.5), Section 2 lemmas (Lemmas 2.1–2.5, with the textbook Forelli–Rudin, two-point Forelli–Rudin, subharmonic interpolation, and Zhu $A^p_\beta \to A^1_\alpha$ results formalized directly in `PaperLib.Analysis.SeveralComplexVariables`), and all parts of Theorems 3.1 and 3.2 are formalized and proved on `EuclideanSpace ℂ (Fin n)`, `Metric.ball 0 1`, `Metric.sphere 0 1`, `Complex.unitBallVolume`, `Complex.unitSphereMeasure`, and `Complex.ballAutomorphism`. Expository background remarks in Section 1 comparing $H^{p,q,s}(B_n)$ to Bloch-type and weighted Hardy spaces when $s \ge n$ or $s = 0$ are contextual prose outside the numbered theorems.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2505_08661.lean`](Papers/arxiv_2505_08661/) | Root module importing all paper modules |
| [`Spaces.lean`](Papers/arxiv_2505_08661/Spaces.lean) | Definitions 1.1–1.4 (`H^\infty_p`, `H^p_q`, `H^p`, `A^p_\beta`, `L^{p,q,s}`, `H^{p,q,s}`) and `s = 0` specializations |
| [`SpaceNorms.lean`](Papers/arxiv_2505_08661/SpaceNorms.lean) | Slice continuity/integrability, homogeneity, Minkowski / quasi-triangle inequalities, and Möbius identity |
| [`Operators.lean`](Papers/arxiv_2505_08661/Operators.lean) | Definition 1.5 (`C_\varphi`), boundedness/compactness predicates, `symbolSupNorm`, `(3.1)`, and `(3.3)` |
| [`Lemmas.lean`](Papers/arxiv_2505_08661/Lemmas.lean) | Lemma 2.1 (`hpqs_pointwise_eval_bound`), slice weight bound, and Lemma 2.2 Bergman reproducing/inclusions |
| [`Compactness.lean`](Papers/arxiv_2505_08661/Compactness.lean) | Montel sequential compactness criteria on `H^{p,q,s}` and `H^{p'} \to H^{p,q,s}` |
| [`Theorem31Necessary.lean`](Papers/arxiv_2505_08661/Theorem31Necessary.lean) | Normalized test kernels `testKernel` and Theorem 3.1(2)–(4) |
| [`Theorem31Sufficient.lean`](Papers/arxiv_2505_08661/Theorem31Sufficient.lean) | Carleson kernel boundedness and compactness sufficiency: Theorem 3.1(5)–(6) |
| [`Theorem31Automorphism.lean`](Papers/arxiv_2505_08661/Theorem31Automorphism.lean) | Automorphism boundedness (Theorem 3.1(1)) and joint `B_2` non-vacuity and sharpness checks |
| [`Theorem32.lean`](Papers/arxiv_2505_08661/Theorem32.lean) | `H^{pn/(q+n)} \hookrightarrow H^{p,q,s}` embedding, Theorem 3.2, and `B_2` non-vacuity checks |

### Supporting Upstream Modules (`PaperLib.Analysis.SeveralComplexVariables`)

* `UnitBallMeasure`, `UnitBallAutomorphism`, `ForelliRudin` (Lemma 2.3), `KoranyiBall`, `KoranyiShells`, `ShieldsWilliams`, `UnitBallHolomorphic` (Lemma 2.2 reproducing formula, Lemma 2.5 subharmonic interpolation, Schwarz–Pick, Montel), `BilinearForelliRudin` (Lemma 2.4 across all six exponent regimes), and `ZhuBergmanLp` (Zhu GTM 226 Theorem 2.15 for `0 < p \le 1`).

## Source Correspondence

- **Definitions 1.1–1.5**: `MemHoloGrowthSpace`, `MemWeightedHardySpace`, `MemHardySpace`, `MemWeightedBergmanSpace`, `MemLpqsSpace`, `MemHpqsSpace`, `compOp`, `CompactBoundaryCondition` `(3.1)`, `HpqsKernelCondition` `(3.3)`.
- **Lemmas 2.1–2.5**: `hpqs_pointwise_eval_bound` (2.1), `weightedBergman_reproducing_of_memWeightedBergmanSpace` / `memWeightedBergmanSpace_div_one_sub_inner` (2.2), `Complex.forelliRudin_sphere_pos` / `Complex.forelliRudin_ball_pos` (2.3), `Complex.twoPointForelliRudin_sphere_*` (2.4), `Complex.unitSphereMeasure_rpow_sq_mul_le_rpow` (2.5).
- **Theorem 3.1(1)–(6)**: `theorem_3_1_part1` through `theorem_3_1_part6`, jointly inhabited and checked for boundary sharpness on $B_2$ by `theorem_3_1_nonvacuity_joint`.
- **Theorem 3.2**: `hpqsNorm_le_hardyNorm_of_memHardySpace`, `theorem_3_2_part1`, and `theorem_3_2_part2`, jointly inhabited on $B_2$ by `theorem_3_2_nonvacuity_joint`.

## Formalization Notes

Source: Hongxin Chen, Xuejun Zhang, *"Composition Operators on $H^{p,q,s}(B_n)$ of $\mathbb{C}^n$"*, `arXiv:2505.08661v1` (`Composition_Operators.tex`).
