# Corrections to Friis Noise Factor Formulas for Cascade Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, derivations, analytical comparisons, and
stochastic staircase avalanche photodiode (APD) correlation from Ankitha E. Bangera,
*Corrections to Friis noise factor formulas for cascade networks* (`arXiv:2506.09900v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record one boundary-condition discrepancy in the compiled manuscript
Ankitha E. Bangera, *Corrections to Friis noise factor formulas for cascade networks*,
`arXiv:2506.09900v1` (`Manuscript_ArXiv_Ankitha_Friis_Noise_Factor_Corrections.tex`).

### 1. Stage-wise equality condition for higher stages when internal noises vanish (`Section 3.1`)

- **Source location**: `Section 3.1` (`\label{subsec3_1}`,
  `Manuscript_ArXiv_Ankitha_Friis_Noise_Factor_Corrections.tex`, line 185).
- **Source statement**: Neglecting internally generated stage-wise noises (`N_{\mathrm{int}(x)} = 0`),
  the manuscript states that for higher stages (`x \ge 2` in 1-indexed stage numbering),
  `F_x^{\mathrm{Bang}}` (`Eq. (6)`) is unequal to `F_x^{\mathrm{Friis}}` (`Eq. (3)`) *"except when
  there are no externally added or internally generated stage-wise noises resulting in unity
  stage-wise noise factors."*
- **Mathematical analysis**: Under `N_{\mathrm{int}(x)} = 0`, `N_{\mathrm{i}} > 0`, `G_x > 0`,
  `G_j \ge 1` for preceding stages `j < x`, and `N_{\mathrm{ext}(j)} \ge 0`, comparing
  \[
    F_x^{\mathrm{Bang}} = 1 + \frac{N_{\mathrm{ext}(x)}}{N_{\mathrm{i}(x)} G_x}
    \quad\text{and}\quad
    F_x^{\mathrm{Friis}} = 1 + \frac{N_{\mathrm{ext}(x)}}{N_{\mathrm{i}} G_x}
  \]
  shows that `F_x^{\mathrm{Bang}} = F_x^{\mathrm{Friis}}` holds not only when
  `N_{\mathrm{ext}(x)} = 0` (yielding `F_x^{\mathrm{Bang}} = F_x^{\mathrm{Friis}} = 1`), but also
  whenever `N_{\mathrm{i}(x)} = N_{\mathrm{i}}` while `N_{\mathrm{ext}(x)} > 0` — specifically,
  when every preceding stage `j < x` has unit power gain (`G_j = 1`) and zero added noise
  (`N_{\mathrm{ext}(j)} = 0`). In that regime, stage `x` receives unamplified, uncorrupted input
  noise `N_{\mathrm{i}(x)} = N_{\mathrm{i}}`, and both formulas evaluate to
  `1 + N_{\mathrm{ext}(x)} / (N_{\mathrm{i}} G_x) > 1`.
- **Counterexample in Lean**:
  `Papers.arxiv_2506_09900.sec3_1_equality_with_nonzero_external_noise_counterexample` in
  `Papers/arxiv_2506_09900/Comparison.lean` instantiates a two-stage cascade (`0`-indexed stages
  `0, 1`, corresponding to 1-indexed stages `1, 2`) with `Nᵢ = 1`, `G 0 = 1`, `G 1 = 2`,
  `Nint = 0`, `Next 0 = 0`, and `Next 1 = 1 > 0`, satisfying all standing positivity and gain
  assumptions (`0 < Nᵢ`, `∀ j, 1 ≤ G j`, `∀ j, Nint j = 0`, `∀ j, 0 ≤ Next j`, `0 < Next 1`), and
  proves
  `bangStageNoiseFactor Nᵢ G Nint Next 1 = friisStageNoiseFactor Nᵢ G Next 1 = 3 / 2 ≠ 1`.
- **Amended theorem in Lean**:
  `Papers.arxiv_2506_09900.bangStageNoiseFactor_eq_friis_iff` proves the exact equivalence
  `bangStageNoiseFactor Nᵢ G Nint Next x = friisStageNoiseFactor Nᵢ G Next x ↔
  Next x = 0 ∨ ∀ j < x, G j = 1 ∧ Next j = 0`, and
  `bangStageNoiseFactor_lt_friis_of_gain_gt_one` / `bangStageNoiseFactor_lt_friis_of_noise_pos`
  establish strict inequality `F_x^{\mathrm{Bang}} < F_x^{\mathrm{Friis}}` whenever `0 < Next x`
  and at least one preceding stage satisfies `1 < G j` or `0 < Next j`.

## Source & Attribution

- **Title**: *Corrections to Friis noise factor formulas for cascade networks*
- **Author(s)**: Ankitha E Bangera
- **Copyright**: Copyright © 2025 Ankitha E Bangera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.09900 (`arXiv:2506.09900v1`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, and theorems in `Papers.arxiv_2506_09900` are proved
unconditionally under standard Lean axioms with zero external megatheorems or unproved
conjecture hypotheses.

- **Indexing convention**: Stages are `0`-indexed in Lean (`x : ℕ`, where `x = 0` corresponds to
  the `1`-st stage in the manuscript), and stage boundaries are indexed by `k : ℕ` (`k = 0` is
  the cascade input and `k = n` is the output after `n` stages).
- **Staircase APD random-process model (`Section 3.3`, `Table 1`)**: Although reference `[33]` in
  the manuscript is an unpublished companion note, the complete stochastic derivation for an
  `n`-step staircase APD with independent Bernoulli impact-ionization steps (`M_x ∈ {1, 2}` with
  ionization probability `p_x ∈ [0, 1]`) is formalized from first principles on Mathlib's
  `ProbabilityTheory.bernoulliMeasure`, `MeasureTheory.Measure.pi`, `ProbabilityTheory.iIndepFun`,
  and `ProbabilityTheory.variance`.
- **Statement discrepancy (`## Formalization Notes`)**: One boundary-condition overstatement in `Section 3.1`
  regarding stage-wise equality `F_x^{\mathrm{Bang}} = F_x^{\mathrm{Friis}}` for higher stages
  when internal noises vanish is documented with a concrete two-stage counterexample and sharp
  necessary-and-sufficient characterization in `## Formalization Notes`.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_2506_09900/Basic.lean` | Cascade signal power `stageSignal`, boundary noise power `stageNoise` and closed-form expansion (`Section 2`, `Fig. 1`, `Eq. (7)`), `stageSNR`, classical Friis single-stage (`Eq. (1)`), stage-wise (`Eq. (3)`), and total (`Eqs. (2), (4)`) noise factor formulas, and the `Appendix A` derivation (`Eqs. (A.1)–(A.2)`). |
| `Papers/arxiv_2506_09900/CascadeNoiseFactor.lean` | Corrected stage-wise noise factor `bangStageNoiseFactor` (`Eqs. (5)–(6)`), product total noise factor `bangTotalNoiseFactor` (`Eq. (9)`), closed-form total noise factor `bangTotalNoiseFactorClosed` (`Eq. (8)`), and the `Appendix B` telescoping product derivation (`Eqs. (B.1)–(B.3)`). |
| `Papers/arxiv_2506_09900/StaircaseAPD.lean` | Single-step Bernoulli gain law `staircaseStepMeasure`, moments `⟨M_x⟩ = 1 + p_x`, `⟨M_x^2⟩ = 1 + 3 p_x`, variance `var(M_x) = p_x (1 - p_x)`, stepwise excess noise factor `staircaseStepExcessNoiseFactor`, multistep product factorization `staircaseTotalExcessNoiseFactor_eq_prod` under `iIndepFun`, and canonical `Measure.pi` instantiation (`Section 3.3`, `Table 1`). |
| `Papers/arxiv_2506_09900/Comparison.lean` | Signal amplitude-gain identities (`G_x = M_x^2`), `Section 3.1` & `Appendix C` comparisons (`Eqs. (C.1)–(C.2)`, `Fig. 2a–c`), sharp equality theorem `bangStageNoiseFactor_eq_friis_iff` and counterexample, `Section 3.2` internal-noise-only comparisons and constant-ratio regime (`Fig. 3a–b`), and `Section 3.3` / `Table 1` correlation theorems (`bangStageNoiseFactor_eq_staircaseStepExcessNoiseFactor`, `bangTotalNoiseFactor_eq_staircaseTotalExcessNoiseFactor`). |
| `Papers/arxiv_2506_09900.lean` | Top-level umbrella module re-exporting all four leaf modules. |
