# Formalization of `arXiv:2510.13717`: Algebraic Constructions of Universal Cycles on Grassmannians $G_q(2,n)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of every definition, theorem, structural property, remark, and explicit finite-field example in Chen-Yu Chi, Ming Hsuan Kang, and Yu Hsuan Hsieh, *Algebraic Constructions of Universal Cycles on Grassmannians $G_q(2,n)$* (`arXiv:2510.13717v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. All declarations live inside `namespace Papers.arxiv_2510_13717` and are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *Algebraic Constructions of Universal Cycles on Grassmannians G_q(2,n)*
- **Author(s)**: Chen-Yu Chi, Ming Hsuan Kang, Yu Hsuan Hsieh
- **Copyright**: Copyright © 2025 Chen-Yu Chi, Ming Hsuan Kang, Yu Hsuan Hsieh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.13717v1 (`arXiv:2510.13717v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Axiom profile**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); no additional axioms or megatheorems are used.
- **Non-degeneracy condition**: For $G_q(2, n)$ to be nonempty, the base extension degree $n = [E : F]$ must satisfy $n \ge 2$ (hence $n \ge 3$ when $n$ is odd); this tacit assumption (`1 < Module.finrank F E`) is explicit in `universalCycle_of_odd` and `exists_universalCycle_of_odd`.
- **Formalization notes**: See `## Formalization Notes` (`None.`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2510.13717.lean` | Top-level module re-exporting all submodules below. |
| `Papers/arxiv-2510.13717/Basic.lean` | Canonical Grassmannian wrappers (`Grassmannian F k E`), cardinality duality `card_grassmannian_dual`, quotient group `GammaGroup F E`, identifications with $\mathbb{P}_F(E)$ and $G_q(1, n)$, scaling actions, $\mathrm{PGL}_2(F)$ Möbius action `pglMobius` (bridged to `OnePoint.instMulActionPGL`), orbit quotient `RatioOrbit F E`, and linear-dependence characterization. |
| `Papers/arxiv-2510.13717/ProjectiveRatio.lean` | Well-defined projective-ratio projection `ratioProj`, fiber = $\Gamma$-orbit characterization `ratioProj_eq_iff_exists_scale`, odd-$n$ absence of quadratic elements and freeness, exact counts $|\mathcal{C}|$ and $|\Phi^{-1}([c])| = |\Gamma|$, and the even-$n$ subfield-plane stabilizer obstruction (`subfieldPlane_stabilizer_card_of_even`). |
| `Papers/arxiv-2510.13717/ProductSystem.lean` | Commuting Galois/Frobenius and Möbius actions, `collapseDegree`, `IsNonCollapsing`, coprime commuting orbit transversality (`isNonCollapsing_of_coprime`), Galois-orbit product in $F^\times$, shift witness $g_1 = (\alpha - 1)^{-1}$, and Section 3 representative system `section3Representatives`. |
| `Papers/arxiv-2510.13717/TraceDual.lean` | Trace-orthogonal complement `traceOrthogonal`, Grassmannian duality `traceDualGrassmannian` and `traceDualOfAdd`, $\Gamma$-equivariance, and finite-field $5$-dimensional duality `traceDualThreeToTwo`. |
| `Papers/arxiv-2510.13717/UniversalCycle.lean` | Cyclic product sequence `betaSeq`, $2$-plane sequence `cyclePlane`, `IsUniversalCycle`, main theorems `universalCycle_of_odd` and `exists_universalCycle_of_odd`, `uniformity_cyclePlane`, `permutation_invariance_cyclePlane`, strict-period rescaling `exists_strictPeriod_rescaling`, and the $n = 5$ trace-dual universality criterion `isUniversalCycle_cycleThreePlane_iff`. |
| `Papers/arxiv-2510.13717/ExampleTwoFive.lean` | Irreducibility of $x^5 + x^2 + 1 \in \mathbb{F}_2[x]$, $\mathrm{PGL}_2(\mathbb{F}_2)$-orbits and cyclic Frobenius action, explicit period-$155$ universal cycle for $G_2(2, 5)$ (`exampleTwoFive_universalCycle`), dual universality of `(1, 4, 8, 16, 3)` and `(1, 16, 8, 4, 3)`, and exact uniqueness (`dualUniversal_2_5_iff`, `exampleTwoFive_dualUniversal_unique`). |
| `Papers/arxiv-2510.13717/ExampleThreeFive.lean` | Irreducibility of $1 + 2x + x^5 \in \mathbb{F}_3[x]$, two Frobenius orbits `{1, 3, 9, 27, 81}` and `{2, 6, 18, 54, 162}`, Möbius equivalence $[\alpha^{81}] = [\alpha^{82}]$, strict $1210$-periodicity of `betaSeq`, and simultaneous universality of `(1, 54, 82, 18, 2, 3, 9, 162, 6, 27)` on $G_3(2, 5)$ and $G_3(3, 5)$ (`exampleThreeFive_dualUniversal`). |
| `## Formalization Notes` | Formalization notes record (`None.`). |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2510_13717'
lake exe axioms --module 'Papers.arxiv_2510_13717'
```
