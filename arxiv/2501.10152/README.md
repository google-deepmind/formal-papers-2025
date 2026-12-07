# Quantum Advantage in Locally Differentially Private Hypothesis Testing

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Quantum Advantage in Locally Differentially Private Hypothesis Testing* by Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon Lee, and Joonwoo Bae (`arXiv:2501.10152v4`).

## Source & Attribution

- **Title**: *Quantum Advantage in Locally Differentially Private Hypothesis Testing*
- **Author(s)**: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon Lee, Joonwoo Bae
- **Copyright**: Copyright © 2026 Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon Lee, Joonwoo Bae (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.10152 (`arXiv:2501.10152v4`); arXiv quant-ph (2025; v4, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This formalization covers all formal definitions, lemmas, propositions, corollaries, and the main theorem of `final_paper.tex` (`arXiv:2501.10152v4`) in Lean 4 using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. All paper-specific definitions, lemmas, theorems, and local instances live inside `namespace Papers.arxiv_2501_10152`.

- **Included**:
  - Quantum and classical local differential privacy (`ε`-QLDP and `ε`-LDP) mechanisms, Loewner-order characterization, and diagonal classical-to-quantum channel embeddings (Definitions 1 and 2).
  - Quantum and classical Chernoff information and Umegaki/Kullback–Leibler relative entropy, privacy-induced upper bounds, and classical data-processing inequalities.
  - Smoothed point-mass and uniform hypotheses, output state ensembles, symmetric and asymmetric error-exponent utilities, and optimal privacy-utility trade-offs (PUTs) $S^\eta_{\mathrm{Q}}(v, \epsilon)$, $A^\eta_{\mathrm{Q}}(v, \epsilon)$, $S^\eta_{\mathrm{C}}(v, \epsilon)$, and $A^\eta_{\mathrm{C}}(v, \epsilon)$.
  - Depolarized pure-state QLDP mechanisms, exact depolarizing-parameter characterization (Proposition 2), small-$\epsilon$ optimal pure-state overlap analysis (Proposition 3), explicit constructions of symmetric, informationally complete (SIC) state families in dimensions $d = 2$ (tetrahedral SIC) and $d = 3$ (Hesse SIC) (Definition 3), and closed-form utilities for the proposed SIC-based mechanism $T^*$ (Proposition 4).
  - Classical data-processing inequality, extremal $\epsilon$-LDP mechanism factorization (Definitions 4 and 5, Lemma 6), symmetric and asymmetric converse bounds (Lemma 8 and Proposition 5 converse), regular uniform pairwise balanced incomplete block designs (BIBDs) and block-design LDP mechanisms (Definitions 6 and 7), and exact achievability of $\overline{S^1_{\mathrm{C}}}(v, \epsilon)$ and $A^\eta_{\mathrm{C}}(v, \epsilon)$ (Proposition 5 achievability).
  - Small-$\epsilon$ asymptotic expansions and limiting quantum-to-classical utility ratios at $\eta = 1$ (Corollary 7), as well as strict finite-$\epsilon$, finite-$\eta$ quantum advantage for $v \in \{4, 9\}$ (both symmetric and asymmetric testing) and $3 \leq v \leq 9$ at $\eta = 1$ (symmetric testing) (Theorem 1).
- **Scope boundaries**:
  - Following Section II.C of the paper (Equations (5)–(6) and (11)–(12)), the symmetric and asymmetric error-exponent utilities are defined directly via their single-letter information-theoretic formulas (pairwise minimum Chernoff information and minimum relative entropy) rather than via the multi-letter $n$-copy POVM asymptotic limits cited from prior literature.
  - Numerical plots (Figure 1) and open future-work discussions (Section IX) are outside the scope of this formalization.

## Formalization Notes

The following formalization choices and minor clarifications ensure full logical soundness in Lean 4 while faithfully preserving all theorems of `arXiv:2501.10152v4`:

1. **Distinct pure states in the small-$\epsilon$ asymptotic of Proposition 3 (`asymptoticsApprox_opt_depolarizedPureMech`)**:
   In `SICMechanism.lean`, the exact maximization of $S^1(T)$ over the $\epsilon$-QLDP depolarizing interval (`max_quantumSymmUtility_depolarizedPureMech`) is proved unconditionally for all unit-vector families $\{\ket{\psi_x}\}_{x \in [v]}$. For the small-$\epsilon$ asymptotic equivalence, upper bound, and equality characterization (`asymptoticsApprox_opt_depolarizedPureMech`), we include the explicit hypothesis `hc_max : maxPureOverlap ψ < 1` (meaning the pure states are pairwise distinct up to global phase, so $c^* < 1$). This avoids the $0/0$ degeneracy in $(1 - c^*)/(4d(1 - c_*))$ and in the asymptotic ratio $\lim_{\epsilon \to 0^+} f(\epsilon)/g(\epsilon) = 1$ when two pure states coincide up to phase ($c^* = 1$), as well as the degeneracy of the equality-iff characterization when $c_* = c^* = 1$.
2. **Explicit SIC-state parameterization for general $v$ in Proposition 4 and Corollary 7 (`IsSICSubset` / `IsSICStates`)**:
   Because the existence of SIC states in arbitrary finite dimension $d$ is Zauner's open conjecture, the general-$v$ and general-$d$ statements of Proposition 4 (`quantumSymmUtility_proposedQLDPMech_one`, `quantumSymmUtility_proposedQLDPMech_sq`, `quantumAsymmUtility_proposedQLDPMech_sq`) and Corollary 7 (`tendsto_quantumSymmUtility_proposedQLDPMech_div_classicalPUT_one`, `tendsto_quantumAsymmUtility_proposedQLDPMech_div_classicalPUT_one`, `corollary_one_symm`, `corollary_one_asymm`) are parameterized by an explicit `IsSICSubset` or `IsSICStates` hypothesis. For all $2 \leq v \leq 9$, this hypothesis is discharged unconditionally via explicit verified constructions of the $d = 2$ tetrahedral SIC (`tetrahedralSIC`, `isSICStates_tetrahedralSIC`) and $d = 3$ Hesse SIC (`hesseSIC`, `isSICStates_hesseSIC`, `exists_sicSubset_of_le_nine`). Consequently, Theorem 1 (`quantum_advantage_main`, `quantum_advantage_symm_and_asymm`, `quantum_advantage_symm_one`) is proved completely unconditionally with no unproved conjectures.
3. **Classical symmetric data-processing inequality restricted to $\epsilon$-LDP mechanisms (`classicalSymmUtility_mul_le_of_isLDP`)**:
   Because `classicalChernoff` (like `quantumChernoff`) is formalized as a real-valued function using Lean's convention `-Real.log 0 = 0`, distributions with disjoint supports evaluate to `0` rather than $+\infty$, so the unrestricted `SatisfiesClassicalDPI` predicate does not hold for `classicalSymmUtility` on arbitrary row-stochastic matrices. Accordingly, `classicalSymmUtility_mul_le_of_isLDP` is stated under an explicit `IsLDP` hypothesis, which guarantees strictly positive support overlap across all output distributions. Every application in the classical converse proof (Proposition 5) applies to $\epsilon$-LDP and extremal $\epsilon$-LDP mechanisms, so no proof enters the disjoint-support branch.

## Module Architecture & Source Correspondence

| Paper Section / Statement | Lean Module | Key Declarations (`Papers.arxiv_2501_10152.*`) |
|:--- |:--- |:--- |
| Section II.A–B (Definitions 1–2) | `Preliminaries.lean` | `AsymptoticsApprox`, `rankOneMat`, `cfc_smul_proj_add_smul_one_sub`, `IsPOVM`, `IsCQChannel`, `IsQLDP`, `isQLDP_iff_loewner`, `IsRowStochastic`, `IsLDP`, `isLDP_iff_isPureDP`, `diagChannel`, `isQLDP_diagChannel_iff` |
| Section II.C (Chernoff information & relative entropy) | `Divergences.lean` | `matRpow`, `quantumChernoff`, `classicalChernoff`, `classicalRelEnt`, `quantumChernoff_diagState`, `relativeEntropy_diagState`, `quantumChernoff_le_of_loewner`, `relativeEntropy_toReal_le_of_loewner`, `classicalChernoff_mul_le`, `classicalRelEnt_mul_le` |
| Section III (Problem formulation) | `ProblemFormulation.lean` | `smoothedPointMass`, `uniformDist`, `ensembleState`, `classicalOutput`, `quantumSymmUtility`, `quantumAsymmUtility`, `classicalSymmUtility`, `classicalAsymmUtility`, `quantumSymmPUT`, `quantumAsymmPUT`, `classicalSymmPUT`, `classicalAsymmPUT`, `classicalSymmPUT_le_quantumSymmPUT`, `classicalAsymmPUT_le_quantumAsymmPUT` |
| Section VI.B & VIII.E (Definitions 6–7, Eq. (54), Proposition 5 achievability) | `ClassicalAchievability.lean` | `IsRegularUniformPairwiseBIBD`, `exists_bibd_for_k`, `blockDesignMech`, `isLDP_blockDesignMech`, `classicalSymmUtility_blockDesignMech_one`, `classicalAsymmUtility_blockDesignMech`, `classicalSymmUpperBound_le_PUT_one`, `classicalAsymmFormula_le_PUT` |
| Section VI.A (Definitions 4–5, Lemma 6) | `ExtremalLDP.lean` | `SatisfiesClassicalDPI`, `classicalSymmUtility_mul_le_of_isLDP`, `classicalAsymmUtility_mul_le_of_isLDP`, `binMat`, `extremalPatternMat`, `IsExtremalLDP`, `exists_convex_comb_extremalPatternMat`, `exists_extremalLDP_factorization` |
| Section VIII.D (Lemma 8, Proposition 5 converse) | `ClassicalConverse.lean` | `patternPairSet`, `sum_theta_patternPairSet_eq`, `classicalSymmUtility_extremal_le`, `classicalSymmPUT_le_upperBound`, `classicalAsymmUtility_extremal_le`, `classicalAsymmPUT_le_formula` |
| Section V.A & VIII.A (Proposition 2, Footnote 1) | `DepolarizedMechanism.lean` | `depolarizedPureState`, `depolarizedPureMech`, `isCQChannel_depolarizedPureMech_iff`, `pureOverlap`, `minPureOverlap`, `maxPureOverlap`, `minDepolarizingParam`, `maxDepolarizingParam`, `isQLDP_depolarizedPureMech_iff` |
| Section V.B–C & VIII.B–C (Propositions 3–4, Definition 3) | `SICMechanism.lean` | `depolarizedOverlapG`, `quantumChernoff_depolarizedPureState`, `quantumSymmUtility_depolarizedPureMech`, `max_quantumSymmUtility_depolarizedPureMech`, `asymptoticsApprox_opt_depolarizedPureMech`, `IsSICStates`, `tetrahedralSIC`, `isSICStates_tetrahedralSIC`, `hesseSIC`, `isSICStates_hesseSIC`, `IsSICSubset`, `exists_sicSubset_of_le_nine`, `proposedQLDPMech`, `isQLDP_proposedQLDPMech`, `quantumSymmUtility_proposedQLDPMech_one`, `quantumSymmUtility_proposedQLDPMech_sq`, `quantumAsymmUtility_proposedQLDPMech_sq` |
| Section VI & VII (Proposition 5, Corollary 7) | `AsymptoticAdvantage.lean` | `classicalSymmPUT_one_eq_upperBound`, `classicalAsymmPUT_eq_formula`, `asymptoticsApprox_classicalSymmPUT_one`, `asymptoticsApprox_classicalAsymmPUT_one`, `asymptoticsApprox_quantumSymmUtility_proposedQLDPMech_one`, `asymptoticsApprox_quantumAsymmUtility_proposedQLDPMech_one`, `tendsto_quantumSymmUtility_proposedQLDPMech_div_classicalPUT_one`, `tendsto_quantumAsymmUtility_proposedQLDPMech_div_classicalPUT_one`, `corollary_one_symm`, `corollary_one_asymm` |
| Section IV (Theorem 1) | `QuantumAdvantage.lean` | `quantum_advantage_symm_and_asymm`, `quantum_advantage_symm_one`, `quantum_advantage_main` |
| Umbrella export | `Papers/arxiv_2501_10152.lean` | Re-exports all 10 submodules above |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2501_10152
lake exe axioms --module Papers.arxiv_2501_10152
```
