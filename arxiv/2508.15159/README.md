# Spectrality of Product Sets with a Perturbed Interval Factor (`arXiv:2508.15159`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aditya Ramabadran and Johannes van Vliet, *"Spectrality of Product Sets with a Perturbed Interval Factor"* (`arXiv:2508.15159`, `2025-09-07`), proving every definition, conjecture predicate, literature prerequisite, intermediate lemma, proposition, sharpness/footnote example, and the main theorem **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *Spectrality of Product Sets with a Perturbed Interval Factor*
- **Author(s)**: Aditya Ramabadran, Johannes van Vliet
- **Copyright**: Copyright © 2025 Aditya Ramabadran, Johannes van Vliet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.15159 (`arXiv:2508.15159v2`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Full coverage**: All compiled mathematical content in `paper.tex` is formalized in Lean 4 under `namespace Papers.arxiv_2508_15159`, including the five cited literature theorems from Section 2 (`[KL02]`, `[K99]`, `[K16]`/`[GL20]`, `[LM22]`, `[KLM]`) and both parts of Theorem 1.2 (`[KL02]`).
- **Non-vacuity**: `Papers.arxiv_2508_15159.thm_main_nonvacuous` explicitly verifies that in every dimension `n : ℕ`, `E = Set.Ico 0 1`, `F = unitCubeIco n`, and `ε = 1 / 4` jointly satisfy every hypothesis of `thm_main`.

## Module Architecture

### Reusable Infrastructure (`PaperLib/`)

- `PaperLib.Analysis.TranslationalTiling.PackingTilingEquiv`: functional packings, automatic countability of positive-integral packings, Kolountzakis's packing–tiling equivalence (`[K99]`), and unit-interval tiling rigidity (`MeasureTheory.eq_int_of_zero_mem_of_unitInterval_tiles`).
- `PaperLib.Analysis.Fourier.SpectralMeasure.WeakTiling`: weak tiling of complements in `EuclideanSpace ℝ (Fin d)` and `ℝ`, Fuglede's lattice tiling theorem (`[Fug74]`, `MeasureTheory.isSpectralPairReal_of_tilesAtLevelAEReal_int`), and positive/negative witnesses.
- `PaperLib.Analysis.Fourier.SpectralMeasure.ProductSpectrality`: isometric product equivalence `prodEuclideanEquiv`, `prodEuclideanSet`, `ProductSpectralityConjecture`, products of spectral sets (`[Kol24]`), and product weak tiling characterization (`[KLM]`).
- `PaperLib.Analysis.Fourier.SpectralMeasure.ProductSpectrumProjection`: product spectrum projection and difference-avoiding volume obstruction (`[K16]`, `[GL20]`).
- `PaperLib.Analysis.Fourier.SpectralMeasure.SpectralPackingDensity`: uniform separation, packing density bounds, and Plancherel normalization for spectral measures.
- `PaperLib.Analysis.Fourier.SpectralMeasure.FejerWeakTiling`: Fejér kernel density measures and mollified Parseval estimates for bounded spectral sets.
- `PaperLib.Analysis.Fourier.SpectralMeasure.SpectralWeakTiling`: Lev–Matolcsi weak tiling theorem for bounded spectral sets (`[LM22]`).

### Paper Formalization (`Papers/arxiv_2508_15159/`)

- `Papers.arxiv_2508_15159.NearIntervalOverlap`: `ℝ ↔ EuclideanSpace ℝ (Fin 1)` bridges (`finOne`, `IsTranslationalTileByReal`, `IsTranslationalTileReal`, `IsSpectralSetReal`, `IsSpectrumOfReal`), Lemma 2.1 (`lemma_2_1`), Theorem 1.2(a) (`thm_KL_a`, `thm_KL_a_byReal`), and the critical $L = 3/2$ counterexample (`sharpExampleSet`, `sharpExampleLambda`, `sharpExample_properties`).
- `Papers.arxiv_2508_15159.LatticeWeakTiling`: Section 3.1 essential extrema normalization (`essSupSet`, `essInfSet`, `exists_ae_eq_subset_essSup_essInf`) and weak-tiling lattice rigidity (`prop_3_1`, `prop_3_1_tiles_int`, `prop_3_1_eq_count`).
- `Papers.arxiv_2508_15159.SecondFactorSpectrality`: Section 3.2 entire Fourier–Laplace extension (`hatChar`), Jensen zero-counting bound (`hatChar_jensen_le`), low-frequency nonvanishing (`lemma_3_2`), and second-factor spectrality (`prop_3_3`).
- `Papers.arxiv_2508_15159.WienerLocalInversion`: symmetric tent functions (`tentFun`, `fourier_tentFun`), Wiener algebra lifting on `AddCircle 4`, and the Wiener local inversion `sinc²` spectral identity (`wiener_sinc_sq_spectral_sum`).
- `Papers.arxiv_2508_15159.NearIntervalSpectrum`: `[KL02]` spectrum rigidity (`thm_KL_b`, `discreteTopology_of_isSpectrumOfReal_nearInterval`), combined Theorem 1.2 (`thm_KL`), and the Footnote 1 example (`footnote1ExampleSet`, `footnote1Example_properties`).
- `Papers.arxiv_2508_15159.MainTheorem`: Conjecture 1.1 (`conjecture_1_1`), Section 1 & Section 2 literature theorems (`kolountzakis_product_spectral_of_factors`, `thm_2_2`, `thm_2_3`, `thm_2_4`, `thm_2_5`), and Section 4 main results (`thm_main`, `thm_main_iff`, `thm_main_nonvacuous`).
- `Papers.arxiv_2508_15159` (`Papers/arxiv-2508.15159.lean`): top-level entry module exporting all six paper modules.

## Source Correspondence

| Source Result (`paper.tex`) | Lean Declaration(s) | Notes |
| :--- | :--- | :--- |
| Abstract (`paper.tex:98–100`) | `Papers.arxiv_2508_15159.thm_main_iff` | Biconditional for $E \times F$ spectrality |
| Conjecture 1.1 (`paper.tex:109–111`) | `Papers.arxiv_2508_15159.conjecture_1_1` | Wraps `MeasureTheory.ProductSpectralityConjecture` |
| Product of spectral sets `[Kol24]` (`paper.tex:107`) | `Papers.arxiv_2508_15159.kolountzakis_product_spectral_of_factors`, `_real` | Converse direction of Conjecture 1.1 |
| Theorem 1.2(a) (`paper.tex:119–126`) | `Papers.arxiv_2508_15159.thm_KL_a`, `thm_KL_a_byReal` | Generalizes `[KL02]` by deriving discreteness (`discreteTopology_of_tilesAtLevelAEReal_nearInterval`) |
| Theorem 1.2(b) (`paper.tex:119–126`) | `Papers.arxiv_2508_15159.thm_KL_b`, `thm_KL` | Generalizes `[KL02]` by deriving discreteness (`discreteTopology_of_isSpectrumOfReal_nearInterval`) |
| Sharpness at $L = 3/2$ (`paper.tex:128`) | `Papers.arxiv_2508_15159.sharpExample_properties` | `E = [0, 1/2) ∪ [1, 3/2]` tiles and has spectrum `{0, 1/2} + 2ℤ` |
| Theorem 1.3 (`paper.tex:132–135`, `275–276`) | `Papers.arxiv_2508_15159.thm_main`, `thm_main_iff`, `thm_main_nonvacuous` | Main theorem with explicit witness |
| Lemma 2.1 (`paper.tex:152–154`) | `Papers.arxiv_2508_15159.lemma_2_1` | Near-interval overlap `m(E ∩ (E + t)) > 0` |
| Theorem 2.2 `[K99]` (`paper.tex:159–161`) | `Papers.arxiv_2508_15159.thm_2_2`, `thm_2_2_real` | Packing–tiling equivalence |
| Theorem 2.3 `[K16]`/`[GL20]` (`paper.tex:165–175`) | `Papers.arxiv_2508_15159.thm_2_3` | Product spectrum projection & volume obstruction |
| Theorem 2.4 `[LM22]` (`paper.tex:179–181`) | `Papers.arxiv_2508_15159.thm_2_4`, `thm_2_4_real` | Bounded spectral sets weakly tile their complements |
| Theorem 2.5 `[KLM]` (`paper.tex:183–185`) | `Papers.arxiv_2508_15159.thm_2_5` | Product weak-tiling characterization |
| Proposition 3.1 (`paper.tex:198–200`) | `Papers.arxiv_2508_15159.prop_3_1`, `prop_3_1_tiles_int`, `prop_3_1_eq_count` | Lattice weak-tiling measure characterization |
| Lemma 3.2 (`paper.tex:237–239`) | `Papers.arxiv_2508_15159.lemma_3_2` | Nonvanishing of $\widehat{\mathbf{1}_E}$ on $[-1/2, 1/2]$ |
| Footnote 1 (`paper.tex:254`) | `Papers.arxiv_2508_15159.footnote1Example_properties` | `E = [0, 1/2] ∪ [3/4, 5/4]` vanishes at `2/3 ∈ (-1, 1)` |
| Proposition 3.3 (`paper.tex:249–251`) | `Papers.arxiv_2508_15159.prop_3_3` | Second-factor spectrality via Jensen's formula |

## Formalization Notes

All 11 theorem-like statements in `paper.tex` (`arXiv:2508.15159`, `2025-09-07`) are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no substantive adjustments or omitted hypotheses. Two minor generalizations are noted in the module docstrings: `thm_KL_a` and `thm_KL_b` derive `DiscreteTopology ↥Λ` rather than assuming it, and `thm_2_3` does not require `D` to be bounded.
