# Formalization of `arXiv:2511.13355`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Damian Sobota, *"A small remark on small-dimensional normed barrelled spaces"* (`arXiv:2511.13355`, `main-rev-02.tex`).

## Scope

Every compiled mathematical definition, proposition, theorem, corollary, and question in `main-rev-02.tex` is formalized inside `namespace Papers.arxiv_2511_13355` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

- **Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only:**
  - Definition of property $(\dagger')$ (`SatisfiesDaggerPrime` and `IsIntervalPartition`).
  - Proposition `prop:daggerprim` (`prop_daggerprim`, `satisfiesDaggerPrime_lp_two`) via Dvoretzky's theorem (`PaperLib.Analysis.BanachLocalTheory.Dvoretzky`), generalized to all infinite-dimensional normed spaces over `ℝ` or `ℂ`.
  - Mixed-radix product measure space (`IntervalProd`, `intervalProdMeasure`), pushforward identification from Lebesgue measure on `[0, 1]` (`[Kec95, Theorem 17.41]`), and the barrelled dual-sequence lemma `[BS24, Lemma 4.1]` (`exists_unbounded_mem_of_barrelledSpace_span`).
  - Theorem `thm:main` literal counterexample (`thm_main_literal_false`), dense-span repair (`thm_main_dense`), widest infinite-dimensional-span repair (`thm_main`), and non-vacuity witness (`thm_main_nonvacuity`).
  - Corollary `cor:covN` (`cor_covN`, `covLebesgueNull_le_normBarrelledDim`), the sandwich `covLebesgueNull_le_normBarrelledDim_le_nonMeager`, affirmative resolution of Question 1 (`question_one_affirmative`), Corollary `cor:y_covN` (`cor_y_covN`, $\max(\mathfrak{b}, \mathrm{cov}(\mathcal{N})) \le \mathfrak{y} \le \mathrm{non}(\mathcal{M})$), and Corollary `cor:b_covN_y` (`cor_b_covN_y_of_bounding_lt_cov`, `cor_b_covN_y_of_cov_lt_bounding`, `cor_b_covN_y`), via `NormedSpace.boundingNumber_le_normBarrelledDim`, `NormedSpace.boundingNumber_le_rank_of_barrelledSpace`, and `NormedSpace.josefson_nissenzweig`.
  - Recall of `[SRS95, Theorem 6]` (`srs95_theorem_6`, proved in `PaperLib.Analysis.LocallyConvex.MetrizableBarrelledDimension`) and the final unnumbered Corollary (`cor_metrizable_lt_normed_of_bounding_lt_cov`, `cor_metrizable_lt_normBarrelledDim_of_bounding_lt_cov`).

## Modules

- `Papers/arxiv_2511_13355.lean`: root re-export module (`Papers.arxiv_2511_13355`).
- `Papers/arxiv_2511_13355/Defs.lean`: `IsIntervalPartition`, `SatisfiesDaggerPrime`, and cardinal characteristic abbreviations (`covLebesgueNull`, `nonMeager`, `boundingNumber`).
- `Papers/arxiv_2511_13355/DaggerPrime.lean`: proof of Proposition `prop:daggerprim` (`prop_daggerprim`).
- `Papers/arxiv_2511_13355/MixedRadixProduct.lean`: `IntervalProd`, `intervalProdMeasure`, pushforward from Lebesgue measure on `[0, 1]`, `[BS24, Lemma 4.1]`, `thm_main_of_daggerPrime_dense`, and `thm_main_literal_false`.
- `Papers/arxiv_2511_13355/BarrelledCorollaries.lean`: `satisfiesDaggerPrime_lp_two`, `thm_main_dense`, `cor_covN`, `thm_main`, `thm_main_nonvacuity`, `cor_covN_nonvacuity`, `covLebesgueNull_le_normBarrelledDim`, `cor_y_covN`, `question_one_affirmative`, `cor_b_covN_y_of_bounding_lt_cov`, `cor_b_covN_y_of_cov_lt_bounding`, `cor_b_covN_y`, and `NormBarrelledDimEqNonMeagerQuestion`.
- `Papers/arxiv_2511_13355/MetrizableComparison.lean`: recall of `[SRS95, Theorem 6]` (`srs95_theorem_6`) and proofs of the final unnumbered Corollary (`cor_metrizable_lt_normed_of_bounding_lt_cov`, `cor_metrizable_lt_normBarrelledDim_of_bounding_lt_cov`).

Supporting reusable `PaperLib/` leaves:
- `PaperLib/SetTheory/Cardinal/NullCovering.lean` (`MeasureTheory.Measure.covNull`, `Cardinal.covLebesgueNull`)
- `PaperLib/SetTheory/Cardinal/PolishMeagerUniformity.lean` (`TopologicalSpace.exists_dense_isGDelta_homeomorph_baire`, `TopologicalSpace.exists_not_isMeagre_card_le_nonMeager_of_polish`, building on upstream `PaperLib/SetTheory/Cardinal/MeagerUniformity.lean`)
- `PaperLib/Analysis/BanachLocalTheory/JosefsonNissenzweig.lean` (`NormedSpace.IsWeakStarNullUnitDualSeq`, separable case, finite-dimensional sharpness, and `NormedSpace.josefson_nissenzweig`)
- `PaperLib/Analysis/LocallyConvex/BarrelledDimension.lean` (`NormedSpace.normBarrelledDim`, `NormedSpace.normBarrelledDim_le_nonMeager`, `NormedSpace.boundingNumber_le_normBarrelledDim`)
- `PaperLib/Analysis/LocallyConvex/MetrizableBarrelledDimension.lean` (`NormedSpace.exists_metrizable_barrelledSpace_rank_eq_boundingNumber`, `NormedSpace.exists_locallyConvex_metrizable_barrelledSpace_rank_eq_boundingNumber`, `NormedSpace.not_barrelledSpace_finiteSupport_pi_nat`)

## Source Mapping

| Source item | Compiled location | Lean 4 declaration(s) |
|---|---|---|
| Problem / Question 1 (`[BS24, Question 4.13]`) | `main-rev-02.tex:270-272` | `Papers.arxiv_2511_13355.question_one_affirmative` |
| Property $(\dagger')$ | `main-rev-02.tex:279-283` | `Papers.arxiv_2511_13355.SatisfiesDaggerPrime` |
| Proposition `prop:daggerprim` | `main-rev-02.tex:292-294` | `Papers.arxiv_2511_13355.prop_daggerprim`, `satisfiesDaggerPrime_lp_two` |
| Theorem `thm:main` (literal counterexample & repairs) | `main-rev-02.tex:325-327` | `Papers.arxiv_2511_13355.thm_main_literal_false`, `thm_main_dense`, `thm_main` |
| Remark `rem:on_proofs` | `main-rev-02.tex:357-360` | Documented in `MixedRadixProduct.lean` / `BarrelledCorollaries.lean` |
| Corollary `cor:covN` | `main-rev-02.tex:364-366` | `Papers.arxiv_2511_13355.cor_covN`, `covLebesgueNull_le_normBarrelledDim` |
| Corollary `cor:y_covN` | `main-rev-02.tex:371-373` | `Papers.arxiv_2511_13355.cor_y_covN` |
| Corollary `cor:b_covN_y` | `main-rev-02.tex:377-379` | `Papers.arxiv_2511_13355.cor_b_covN_y_of_bounding_lt_cov`, `cor_b_covN_y_of_cov_lt_bounding`, `cor_b_covN_y` |
| Unnumbered Corollary (`[SRS95, Theorem 6]` + `cor:covN`) | `main-rev-02.tex:383-385` | `Papers.arxiv_2511_13355.srs95_theorem_6`, `cor_metrizable_lt_normed_of_bounding_lt_cov`, `cor_metrizable_lt_normBarrelledDim_of_bounding_lt_cov` |
| Unnumbered Question ($\mathfrak{y} = \mathrm{non}(\mathcal{M})$) | `main-rev-02.tex:389-391` | `Papers.arxiv_2511_13355.NormBarrelledDimEqNonMeagerQuestion` |

## Formalization Notes

1. **Tacit infinite-dimensionality / density hypothesis in `thm:main` (`main-rev-02.tex:325-327`, `arXiv:2511.13355`)**:
   - The literal statement of `thm:main` assumes only that $A$ is a subset of an infinite-dimensional Banach space $E$ with $\mathrm{span}\,A$ barrelled, without requiring $\mathrm{span}\,A$ to be infinite-dimensional or dense in $E$. Because every finite-dimensional normed space is barrelled, the literal statement fails for finite sets such as the singleton $A = \{e_0\}$ in $\ell^2(\mathbb{N})$ (`Papers.arxiv_2511_13355.thm_main_literal_false`, proved under standard Lean axioms).
   - Furthermore, the proof at `main-rev-02.tex:354` invokes `[BS24, Lemma 4.1]` on functionals $y_{g,m}^* \in E^*$ constructed on all of $E$, which uses density of $\mathrm{span}\,A$ in $E$ (otherwise functionals supported on a complement could remain bounded on $A$).
   - `Papers.arxiv_2511_13355.thm_main_dense` formalizes the paper's proof under `Dense (Submodule.span 𝕜 A : Set E)`, and `Papers.arxiv_2511_13355.thm_main` provides the widest sharp repair assuming only `¬ FiniteDimensional 𝕜 (Submodule.span 𝕜 A)`. Question 1 (`main-rev-02.tex:270-272`) likewise implicitly refers to infinite-dimensional barrelled subspaces (`question_one_affirmative`).
2. **Consistency formulations (`cor:b_covN_y` at `main-rev-02.tex:377-379` and unnumbered Corollary at `main-rev-02.tex:383-385`)**:
   - In `cor:b_covN_y`, the relative consistency with $\mathrm{ZFC}$ of $\mathfrak{b} < \mathrm{cov}(\mathcal{N})$ and $\mathrm{cov}(\mathcal{N}) < \mathfrak{b}$ is cited from Bartoszyński–Judah (1995, Sections 7.5–7.6). Because Lean's ambient type theory proves theorems valid across models of $\mathrm{ZFC}$, `cor_b_covN_y` (and `cor_metrizable_lt_normed_of_bounding_lt_cov`) formalizes the exact $\mathrm{ZFC}$ deductions conditional on `boundingNumber < covLebesgueNull` and `covLebesgueNull < boundingNumber` without formalizing random-real / Hechler forcing models and functional analysis inside first-order set theory.
   - Note that since $\aleph_1 \le \mathfrak{b}$ and $\aleph_1 \le \mathrm{cov}(\mathcal{N})$, any subspace of dimension $\mathfrak{b}$ or $\mathrm{cov}(\mathcal{N})$ is automatically infinite-dimensional, so no extra infinite-dimensionality assumption on $Y$ is needed in `cor_b_covN_y`.
3. **Open question (`main-rev-02.tex:389-391`)**:
   - The unnumbered Question asking whether $\mathfrak{y} = \mathrm{non}(\mathcal{M})$ in $\mathrm{ZFC}$ is formalized as the open proposition `Papers.arxiv_2511_13355.NormBarrelledDimEqNonMeagerQuestion`.

## Source & Attribution

- **Title**: *A small remark on small-dimensional normed barrelled spaces*
- **Author(s)**: Damian Sobota
- **Copyright**: Copyright © 2026 Damian Sobota (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.13355 (`arXiv:2511.13355v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
