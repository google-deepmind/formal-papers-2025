# Denseness in Total Variation and Rational-Infinitely Divisible Distributions (`arXiv:2510.24219`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexey Khartov, *"Denseness in total variation and the class of rational-infinitely divisible distributions"* (`arXiv:2510.24219v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Denseness in total variation and the class of rational-infinitely divisible distributions*
- **Author(s)**: Alexey Khartov
- **Copyright**: Copyright © 2026 Alexey Khartov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.24219 (`arXiv:2510.24219v2`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This package formalizes all definitions, facts, lemmas, theorems, and corollaries of `arXiv:2510.24219v2` (`DensenessQ_Arxiv_v2.tex`) under standard Lean axioms:

- **Section 1 & Preliminaries (`Defs.lean`)**: Cumulative distribution functions `DF` on `ℝ` and their canonical Lebesgue–Stieltjes probability measures `cdfMeasure`, characteristic functions `cdfCharFun`, convolutions `cdfConv`, degenerate distribution functions `diracCdf`, support `cdfSupp` and extremes (`lext`, `rext`, `cext`), symmetry and shift-symmetry (`IsSymmetricCdf`, `IsShiftSymmetricCdf`), distribution subclasses (`DFabs`, `DFcont`, `DFdisc`, `DFdiscLat`, `DFdiscNL`, `DFabsOn`, `DFdiscOn`, `mixClass`), infinitely divisible (`ID`) and rational-infinitely divisible (`RID`, `RIDabs`, `RIDabsOn`, `RIDsing`, `RIDdisc`, `RIDdiscOn`, `RIDdiscLat`, `RIDdiscNL`, `RIDmixDiscAbs`, `RIDmixLatAbs`, `RIDmixDiscAbsOn`) classes, $\tau$-neighborhoods (`posTauNbh`, `negTauNbh`), total variation `totalVar`, and denseness in total variation `DenseInVariation`.
- **Section 2 Auxiliary Tools (`MainTools.lean`, `TrigObstruction.lean`, `DiscretePartSeparation.lean`, `DiscreteGeneralCriterion.lean`)**:
  - `fact_discL`: Lindner–Pan–Sato nonvanishing criterion for `DFdiscLat`.
  - `fact_discLabs`: Berger's nonvanishing criterion for convex combinations of `DFdiscLat` and `DFabs`.
  - `fact_disc`: Alexeev–Khartov general criterion `F ∈ RID ↔ 0 < ⨅ t : ℝ, ‖cdfCharFun F t‖` for `F ∈ DFdisc`.
  - `lm_key`: Khartov's refinement of Ibragimov's lemma showing countability of exceptional mixing weights for bounded-support distributions mixed with a point mass away from the center of symmetry.
  - `lm_Kutlu`: Kutlu's two-variable trigonometric zero-free uniform approximation obstruction for `kutluPhi`.
  - `lm_fdsep0`: Separation from zero `0 < ⨅ t : ℝ, ‖cdfCharFun F_d t‖` of the discrete component of any rational-infinitely divisible mixture `F = c_d * F_d + (1 - c_d) * F_c` with `c_d > 0`.
- **Section 3 Positive Results (`PositiveResultsAbs.lean`, `PositiveResultsDiscMix.lean`)**:
  - `th_AbsTV` and `co_th_AbsTV`: Denseness in total variation of `RIDabsOn (posTauNbh S τ)` and `RIDabsOn (negTauNbh S τ)` in `DFabsOn S`, and global denseness of `RIDabs` in `DFabs`.
  - `th_DiscLTV` and `co_th_DiscLTV`: Denseness in total variation of `RIDdiscOn L` in `DFdiscOn L` for nonempty lattice subsets `L`, and of `RIDdiscLat` in `DFdiscLat`.
  - `th_Mixdabs` and `co_th_Mixdabs`: Denseness in total variation of `RIDmixDiscAbsOn L S` in `mixClass (DFdiscOn L) (DFabsOn S)` and of `RIDmixLatAbs` in `mixClass DFdiscLat DFabs`.
- **Section 4 Negative Results (`NegativeResults.lean`)**:
  - `th_DiscreteTV` and `co_th_DiscreteTV`: Neither `RIDdisc` nor `RIDdiscNL` is dense in total variation in `DFdiscNL`.
  - `th_QFdNL` and `th_QF`: `RID` is not dense in total variation in `DFdiscNL`, and hence `RID` is not dense in total variation in `DF`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2510_24219` | Top-level entry point re-exporting all submodules |
| `Papers.arxiv_2510_24219.Defs` | Distribution classes, Stieltjes measure bridge, support extremes, symmetry, and `totalVar` / `DenseInVariation` API |
| `Papers.arxiv_2510_24219.MainTools` | `fact_discL`, `fact_discLabs`, and `lm_key` |
| `Papers.arxiv_2510_24219.TrigObstruction` | `kutluPhi`, `lm_Kutlu`, and Kronecker multi-periodic diagonal value-density |
| `Papers.arxiv_2510_24219.DiscretePartSeparation` | Bohr almost-period intervals, Wiener mean-square decay, and `lm_fdsep0` |
| `Papers.arxiv_2510_24219.DiscreteGeneralCriterion` | `ℚ`-basis integer-combination extension, multi-torus winding-logarithm decomposition, and `fact_disc` |
| `Papers.arxiv_2510_24219.PositiveResultsAbs` | Continuous Bernoulli mollification and `th_AbsTV`, `co_th_AbsTV` |
| `Papers.arxiv_2510_24219.PositiveResultsDiscMix` | Discrete lattice and mixed approximation theorems `th_DiscLTV`, `co_th_DiscLTV`, `th_Mixdabs`, `co_th_Mixdabs` |
| `Papers.arxiv_2510_24219.NegativeResults` | Discrete-continuous decomposition and negative theorems `th_DiscreteTV`, `co_th_DiscreteTV`, `th_QFdNL`, `th_QF` |

Reusable harmonic-analysis and probability foundations developed in `PaperLib`:

- `PaperLib.Analysis.Fourier.UnitalL1Log`: Banach-algebra logarithm for `ℂ ⊕ L¹(ℝ, ℂ)` elements with nonvanishing zero-tending Fourier transform.
- `PaperLib.Analysis.Fourier.WienerAlgebraLog`: Wiener–Lévy logarithm and integer winding decomposition on `ℓ¹(ℤ, ℂ)`.
- `PaperLib.Probability.LevyProcess.QuasiInfinitelyDivisibleExt`: `IsConvQuasiInfinitelyDivisible`, continuous Bernoulli laws, and Lévy–Khintchine bounded-step modulus lower bounds.
- `PaperLib.Probability.LevyProcess.DiscreteQuasiPillar`: Lindner–Pan–Sato nonvanishing criterion for lattice probability measures on `ℝ`.
- `PaperLib.Probability.LevyProcess.MixtureQuasiCriteria`: Berger's nonvanishing criterion for mixtures of lattice and absolutely continuous probability measures on `ℝ`.

## Source-to-Lean Correspondence

| Source Item (`DensenessQ_Arxiv_v2.tex`) | Lean Declaration (`Papers.arxiv_2510_24219`) | Module |
| :--- | :--- | :--- |
| Fact 1 (`fact_discL`, L151) | `fact_discL` | `MainTools.lean` |
| Fact 2 (`fact_discLabs`, L155) | `fact_discLabs` | `MainTools.lean` |
| Fact 3 (`fact_disc`, L159) | `fact_disc` | `DiscreteGeneralCriterion.lean` |
| Lemma 1 (`lm_key`, L191) | `lm_key` | `MainTools.lean` |
| Lemma 2 (`lm_Kutlu`, L220) | `lm_Kutlu` | `TrigObstruction.lean` |
| Lemma 3 (`lm_fdsep0`, L231) | `lm_fdsep0` | `DiscretePartSeparation.lean` |
| Theorem 1 (`th_AbsTV`, L268) | `th_AbsTV` | `PositiveResultsAbs.lean` |
| Corollary 1 (`co_th_AbsTV`, L273) | `co_th_AbsTV` | `PositiveResultsAbs.lean` |
| Theorem 2 (`th_DiscLTV`, L395) | `th_DiscLTV` | `PositiveResultsDiscMix.lean` |
| Corollary 2 (`co_th_DiscLTV`, L399) | `co_th_DiscLTV` | `PositiveResultsDiscMix.lean` |
| Theorem 3 (`th_Mixdabs`, L458) | `th_Mixdabs` | `PositiveResultsDiscMix.lean` |
| Corollary after Theorem 3 (L462) | `co_th_Mixdabs` | `PositiveResultsDiscMix.lean` |
| Theorem 4 (`th_DiscreteTV`, L581) | `th_DiscreteTV` | `NegativeResults.lean` |
| Corollary after Theorem 4 (L585) | `co_th_DiscreteTV` | `NegativeResults.lean` |
| Theorem 5 (`th_QFdNL`, L677) | `th_QFdNL` | `NegativeResults.lean` |
| Theorem 6 (`th_QF`, L703) | `th_QF` | `NegativeResults.lean` |
