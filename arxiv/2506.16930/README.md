# Bounded Variation Separates Weak and Strong Average Lipschitz

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ariel Elperin and Aryeh Kontorovich, *"Bounded variation separates weak and strong average Lipschitz"* (`arXiv:2506.16930v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Bounded variation separates weak and strong average Lipschitz*
- **Author(s)**: Ariel Elperin, Aryeh Kontorovich
- **Copyright**: Copyright © 2025 Ariel Elperin, Aryeh Kontorovich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.16930 (`arXiv:2506.16930v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, preliminary identities, lemmas, theorems, tightness witnesses, and remarks in `Ariel-aa.tex` (`arXiv:2506.16930v1`) are formalized under standard Lean axioms inside `namespace Papers.arxiv_2506_16930`:

- **Theorem 1.1 (`theorem_main`)**: Strict separation of function classes on $[0, 1]$:
  $$\overline{\mathrm{Lip}}^{\mathsf{s}} \subsetneq \mathrm{BV} \subsetneq \overline{\mathrm{Lip}}^{\mathsf{w}}.$$
- **Theorem 1.2 (`theorem_containment`)**: Quantitative comparison between weak average smoothness, total variation, and strong average smoothness for every function $f : [0, 1] \to \mathbb{R}$:
  $$\frac{1}{2} \|f\|_{\mathrm{W}} \le V(f) \le \|f\|_{\mathrm{S}},$$
  together with tightness witnesses $f(x) = \mathbf{1}_{[x > 1/2]}$ (`half_weakAvgSmoothness_stepHalf_eq_variation`) and $f(x) = x$ (`variation_coe_eq_strongAvgSmoothness_coe`).
- **Theorem 1.3 (`theorem_averages_fat` and `theorem_averages_fat_sup`)**: Scale-sensitive $\gamma$-fat-shattering complexity of the weak and strong average smoothness balls $F_{\mathrm{W}}(L) = \{f : [0, 1] \to \mathbb{R} \mid \|f\|_{\mathrm{W}} \le L\}$ and $F_{\mathrm{S}}(L) = \{f : [0, 1] \to \mathbb{R} \mid \|f\|_{\mathrm{S}} \le L\}$ for $L > 0$:
  1. $\mathrm{fat}_\gamma(F_{\mathrm{W}}(L)) = \infty$ whenever $0 < \gamma \le L / 6$ (witnessed by $\gamma$-fat-shattering the infinite dyadic set $\{2^{-n} : n \ge 1\}$);
  2. $\mathrm{fat}_\gamma(F_{\mathrm{S}}(L)) = 1 + \lfloor L / (2\gamma) \rfloor$ for all $\gamma > 0$.

Supporting general definitions and inequalities for metric-measure average Lipschitz seminorms and scale-sensitive fat-shattering dimensions are established in `PaperLib/Analysis/AverageLipschitz/Basic.lean` and `PaperLib/Probability/EmpiricalProcess/FatShattering.lean`.

## Module Structure & Source Mapping

| Source Item (`Ariel-aa.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2506_16930`) |
|:--- |:--- |:--- |
| Section 1 (`\label{eq:lamdef}`–`\label{eq:gamma-shatter}`): local slope $\Lambda_f$, seminorms $\|\cdot\|_{\mathrm{S}}, \|\cdot\|_{\mathrm{W}}, \|\cdot\|_{\mathrm{Lip}}$, variation $V_a^b, V$, classes $\mathrm{Lip}, \mathrm{BV}, \overline{\mathrm{Lip}}^{\mathsf{s}}, \overline{\mathrm{Lip}}^{\mathsf{w}}$, preliminary containments | `Papers/arxiv_2506_16930/Defs.lean` | `localSlope`, `strongAvgSmoothness`, `weakAvgSmoothness`, `lipschitzConst`, `variationOnIcc`, `variation`, `lipschitzClass`, `boundedVariationClass`, `strongAvgLipschitzClass`, `weakAvgLipschitzClass`, `weakAvgSmoothnessBall`, `strongAvgSmoothnessBall`, `stepHalf`, `stepHalfRight`, `supFatShatteringDim_eq_sSup_fin_unitInterval` |
| Lemma 1: finite closed-interval covering lemma with disjoint subfamily of half total length | `Papers/arxiv_2506_16930/CoveringAndContainment.lean` | `exists_pairwiseDisjoint_subfamily_measure_ge`, `exists_pairwiseDisjoint_subfamily_half_measure_le` |
| Lemma 2: reduction to monotone right-continuous functions and tightness of bounds | `Papers/arxiv_2506_16930/CoveringAndContainment.lean` | `cumVariation`, `realCumVariation`, `weakAvgSmoothness_le_two_mul_variation_of_monotone_rightContinuous_reduction`, `half_weakAvgSmoothness_stepHalf_eq_variation`, `variation_coe_eq_strongAvgSmoothness_coe` |
| Theorem 1.2: $\frac{1}{2}\|f\|_{\mathrm{W}} \le V(f) \le \|f\|_{\mathrm{S}}$ | `Papers/arxiv_2506_16930/CoveringAndContainment.lean` | `half_weakAvgSmoothness_le_variation`, `variation_le_strongAvgSmoothness`, `theorem_containment` |
| Lemma 3, Remark ($x \sin(1/x)$), and Theorem 1.1 separation witnesses | `Papers/arxiv_2506_16930/Separation.lean` | `strongAvgSmoothness_stepHalf`, `altHarmonicPiecewise`, `lemma_strict`, `strict_separation_witnesses`, `xSinInv`, `variation_xSinInv`, `weakAvgSmoothness_xSinInv_lt_top` |
| Theorem 1.3: $\mathrm{fat}_\gamma(F_{\mathrm{W}}) = \infty$ for $0 < \gamma \le L/6$ and $\mathrm{fat}_\gamma(F_{\mathrm{S}}) = 1 + \lfloor L / (2\gamma) \rfloor$ | `Papers/arxiv_2506_16930/FatShatteringBounds.lean` | `dyadicShatterSet`, `dyadicPiecewise`, `fatShattersInfinite_weakAvgSmoothnessBall`, `fatShatteringDim_weakAvgSmoothnessBall_eq_top`, `fatShatteringDim_strongAvgSmoothnessBall_eq_of_le` |
| Main theorems entry point (Theorems 1.1 and 1.3, tightness witnesses) | `Papers/arxiv_2506_16930.lean` | `theorem_main`, `strongAvgLipschitzClass_ssubset_weakAvgLipschitzClass`, `tightness_witnesses`, `fatShatteringDim_strongAvgSmoothnessBall_eq`, `supFatShatteringDim_strongAvgSmoothnessBall_eq`, `theorem_averages_fat`, `theorem_averages_fat_sup` |

## Verification

```bash
lake build PaperLib.Analysis.AverageLipschitz.Basic PaperLib.Probability.EmpiricalProcess.FatShattering
lake exe runLinter --no-build PaperLib.Analysis.AverageLipschitz.Basic PaperLib.Probability.EmpiricalProcess.FatShattering
lake env .lake/build/bin/module-system 'Papers.arxiv_2506_16930' PaperLib.Analysis.AverageLipschitz.Basic PaperLib.Probability.EmpiricalProcess.FatShattering
```
