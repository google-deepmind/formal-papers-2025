# Locally Optimal Functional Quantization (`arXiv:2504.08681`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Harald Luschgy and Gilles Pagès, *Locally Optimal Functional Quantization* (`arXiv:2504.08681`).

## Source & Attribution

- **Title**: *Locally Optimal Functional Quantization*
- **Author(s)**: Harald Luschgy, Gilles Pagès
- **Copyright**: Copyright © 2025 Harald Luschgy, Gilles Pagès (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.08681 (`arXiv:2504.08681v2`; 2025-04-22, arXiv math.PR)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: Covers every definition, proposition, theorem, and example in the active compiled text of `main.tex` (`arXiv:2504.08681`, compiled lines 96–307 together with active bibliography item `LuPag23` on lines 1685–1688; `%`-commented draft lines 317–1684 and 1690–1733 do not appear in the compiled article and are excluded).
- **Explicit standing assumptions and generalizations**:
  - Tacit standing domain assumptions are recorded explicitly in Lean signatures: positive codebook level `0 < n` (matching the preprint's $1 \le \mathrm{card}(\Gamma) \le n$), nontriviality `[Nontrivial E]` when $n \ge 2$ in the Hilbert-space distinctness/stationarity/admissibility corollaries, and `r = 1 → P {a_i} = 0` at $r = 1$.
  - In the Hilbert setting (Theorem 2.2), interior support membership (`mem_interior_support_of_isStrictLocalMin`) is proved for all $r \ge 1$ assuming $P(\{a_i\}) = 0$ only when $r = 1$, strictly generalizing the preprint's $r \ge 2$ statement and removing the extra $P(\{a_i\}) = 0$ assumption for $r > 2$ (`mem_interior_support_of_isStrictLocalMin_of_two_le`).
  - Concrete $U([-1, 1])$ examples on $\mathbb{R}$ verify both the non-strict local minimizers $(0, 3)$ ($n = 2$) and $(0, 3, 3)$ ($n = 3$) for all $r > 0$ and the strict local minimizer $(-(1 / 2), 1 / 2)$ ($n = 2$) satisfying all Hilbert-space hypotheses for $r \ge 1$.

## Section-to-Module Map

| Source section (`main.tex` lines) | Module | Key Lean declarations (`Papers.arxiv_2504_08681`) |
|:--- |:--- |:--- |
| §1 Setup, Quantization Error, Voronoi Partitions, Distortion & Admissibility (108–187) | [`VoronoiAndDistortion.lean`](Papers/arxiv_2504_08681/VoronoiAndDistortion.lean) | `quantizerError`, `quantizationError`, `IsOptimalQuantizer`, `optimalQuantizers`, `IsVoronoiPartition`, `exists_isVoronoiPartition`, `voronoiProj`, `distortion`, `lipschitzWith_distortion_rpow`, `continuous_distortion`, `convexOn_distortion_one`, `IsAdmissible`, `IsAdmissibleTuple`, `norm_gateauxDeriv_norm_eq_one` |
| §1 Proposition 1.3 & Definition 1.4 (188–207) | [`Stationarity.lean`](Papers/arxiv_2504_08681/Stationarity.lean) | `normDerivIntegrand`, `normDerivIntegrand_isWeakStarScalarlyIntegrable`, `distortionGradComponent`, `distortionGrad`, `hasGateauxDerivAt_distortion`, `hasGateauxDerivAt_distortion_of_one_lt`, `hasGateauxDerivAt_distortion_one`, `hasGateauxDerivAt_distortion_one_point`, `IsStationaryQuantizer`, `isStationaryQuantizer_iff_forall_integral_eq_zero`, `isStationaryQuantizer_of_isLocalMin_of_isAdmissible` |
| §2 Theorem 2.1 (`thm:1.3.4`) & `U([-1, 1])` non-strict examples (209–271) | [`LocalMinima.lean`](Papers/arxiv_2504_08681/LocalMinima.lean) | `IsStrictLocalMin`, `injective_of_isLocalMin_of_accPt_support`, `distortion_one_le_cond_of_isLocalMin_of_accPt_support`, `isOptimalQuantizer_singleton_cond_of_isLocalMin_of_accPt_support`, `isStationaryQuantizer_of_isLocalMin_of_accPt_support`, `isAdmissible_of_isLocalMin_of_strictConvexSpace`, `isAdmissibleTuple_of_isLocalMin_of_strictConvexSpace`, `isLocalMin_uniform_neg_one_one_two`, `not_isStrictLocalMin_uniform_neg_one_one_two`, `isLocalMin_uniform_neg_one_one_three`, `not_isStrictLocalMin_uniform_neg_one_one_three` |
| §2 Theorem 2.2 (`prop:1.3.5`) & Hilbert witness (272–307) | [`HilbertLocalMinima.lean`](Papers/arxiv_2504_08681/HilbertLocalMinima.lean) | `mem_support_of_isStrictLocalMin`, `accPt_support_of_isStrictLocalMin`, `injective_of_isStrictLocalMin`, `distortion_one_le_cond_of_isStrictLocalMin`, `isOptimalQuantizer_singleton_cond_of_isStrictLocalMin`, `isStationaryQuantizer_of_isStrictLocalMin`, `isAdmissible_of_isStrictLocalMin`, `isAdmissibleTuple_of_isStrictLocalMin`, `mem_interior_support_of_isStrictLocalMin`, `mem_interior_support_of_isStrictLocalMin_of_two_le`, `isStrictLocalMin_uniform_neg_one_one_half`, `hilbert_uniform_neg_one_one_half_witness` |
| Umbrella export | [`../arxiv-2504.08681.lean`](Papers/arxiv_2504_08681/) | Re-exports all four paper modules |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2504_08681'
lake exe axioms --module 'Papers.arxiv_2504_08681'
```
