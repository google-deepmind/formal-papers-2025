# Formalization of `arXiv:2501.10953`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms of Adeel Mahmood and Aaron B. Wagner, *"Channel Coding for Gaussian Channels With Mean and Variance Constraints"* (`main.tex`, `arXiv:2501.10953`).

## Formalization Notes

None.

Every formalizable compiled definition, lemma, theorem, and corollary statement in `main.tex` (`arXiv:2501.10953`) holds as stated and is formalized faithfully under standard Lean axioms with zero added repair hypotheses.

## Source & Attribution

- **Title**: *Channel Coding for Gaussian Channels With Mean and Variance Constraints*
- **Author(s)**: Adeel Mahmood, Aaron B. Wagner
- **Copyright**: Copyright © 2025 Adeel Mahmood, Aaron B. Wagner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.10953v3 (`arXiv:2501.10953v3`); DOI: https://doi.org/10.1109/tit.2025.3614670; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Reusable Infrastructure (`PaperLib/`)

- `PaperLib.Analysis.SpecialFunctions.ModifiedBessel.UniformLargeOrder`: uniform large-order Debye asymptotic bounds for `Real.besselI ν (ν * z)` on compact intervals `z ∈ Icc a b ⊂ (0, ∞)` (lower, upper, logarithmic error, and sharpness/evaluation witnesses).
- `PaperLib.InformationTheory.ChannelCoding.BasicExt`: general measurable random channel codes, tie-breaking ML decoder, and Feinstein's random-coding bound.
- `PaperLib.InformationTheory.ChannelCoding.Gaussian`: univariate and vector AWGN transition kernels, product factorization, Gaussian channel capacity–cost theorem, and standard Gaussian CDF convexity/concavity.
- `PaperLib.InformationTheory.ChannelCoding.MetaConverse`: minimum Type II testing error, Neyman–Pearson threshold inequalities, and the Polyanskiy–Poor–Verdú meta-converse.

### Paper Formalization (`Papers/arxiv-2501.10953/`)

All paper declarations live inside `namespace Papers.«arxiv-2501.10953»`.

| Module | Source Correspondence (`main.tex`) | Key Formalized Results |
|:--- |:--- |:--- |
| `KFunction` | Section II Def. 4, Lemma 3 (Properties 1–6), Cor. 2, Appendix B | `KFun`, 3-point attainment, joint continuity, strict monotonicity in `r`, strict antitonicity in `V`, unique inversion, `KFun < Φ`, support `∈ {2, 3}`, relaxed-mean formula |
| `Preliminaries` | Section II capacity–cost definition, Def. 1, Lemma 1, Lemma 2, Cor. 1, Defs. 2–3, Appendix A | `quadCost`, `blockCost`, `awgnCapacityCost`, `awgnInfoDensity`, `awgnDispersion`, noncentral `χ²` & i.i.d. Berry–Esseen spherical symmetry, `IsMVCostInputDist`, `IsMVCostCode`, `infAvgErrorProb`, `maxCodeSize` |
| `SphereOutputDensity` | Section III Lemma 5 (Appendix C), Remark 4 & lines 938–940 | `sphereUniformMeasure`, `qccMeasure`, `qccDensity`, `qStarDensity`, Bessel PDF formula (`n ≥ 1`), `typicalOutputSet` moments & uniform Chebyshev concentration |
| `SphereOutputAsymptotics` | Section III Def. 5, Lemma 6 (Appendix D), Lemma 7 (Appendix E) | `IsMultiBigO`, uniform `O(log n, n ε², n Δ², n ε Δ)` sphere-ratio bound, uniform `O(log n, n Δ²)` `Q^{cc}/Q^*` bound |
| `Achievability` | Section III Lemma 4, Theorem 1 | `aaron_feinstein_bound`, `aaron_socr_of_limsup_lt`, `isBoundedUnder_normRateSeq`, `achievability_rate_liminf_ge`, `achievability_errorProb_limsup_le` (`V ≥ 0`) |
| `ConverseBounds` | Section IV Lemma 8 + Remark, cost partition & Lemma 9, variance envelopes & joint tail bound | `metaConverseSupInf`, `mostgenconv_mul`, `mostgenconv`, `measureReal_typicalInputHighSet_le`, uniform Chebyshev & Berry–Esseen tail bounds |
| `Converse` | Section IV uniform `K`-function tail bound and Theorem 2 | `exists_metaConverseSupInf_awgn_tail_le`, `converse_rate_eventually_le`, `converse_rate_limsup_le_of_bounded`, `converse_errorProb_ge` (`V ≥ 0`) |
| `MainResults` | Section I first-order rate expansion, Theorems 1–2 synthesis, Remark 5 & line 870 benchmark | Unconditional `converse_rate_limsup_le`, `tendsto_normMaxCodeSize`, `tendsto_infAvgErrorProb`, `tendsto_firstOrderMaxRate`, `isBigO_maxRate_sub_awgnCapacityCost`, `V = 0` reduction, strict monotonicity in `V`, `N = 1, Γ = 2, V = 1` witnesses |

Entrypoint module: `Papers.«arxiv-2501.10953»` (`Papers/arxiv-2501.10953.lean`).
Formalization notes status: `## Formalization Notes`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.«arxiv-2501.10953»'
```
