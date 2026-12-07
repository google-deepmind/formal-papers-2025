# Formalization of Cai, Dick, and Goda (arXiv:2511.09071)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A lattice algorithm with multiple shifts for function approximation in Korobov spaces*
- **Author(s)**: Mou Cai, Josef Dick, Takashi Goda
- **Copyright**: Copyright © 2025 Mou Cai, Josef Dick, Takashi Goda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.09071 (`arXiv:2511.09071v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory formalizes the mathematical theory of Mou Cai, Josef Dick, and Takashi Goda, *"A lattice algorithm with multiple shifts for function approximation in Korobov spaces"* (`Lat_Approx2.tex`), using canonical Fourier-analytic, quasi-Monte Carlo, matrix-analysis, and concentration-inequality carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

All Lean 4 declarations reside strictly inside `namespace Papers.arxiv_2511_09071` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with no external axiom extensions (see [Formalization Notes](#formalization-notes)).

Section 5 of the paper presents empirical numerical experiments (histograms of maximal fiber lengths, empirical $L_\infty$ and $L_2$ approximation error curves, and runtime/complexity remarks), and Section 6 provides a qualitative conclusion and outlook; those empirical plots and discussion sections contain no formal mathematical theorems beyond the proved bounds in Sections 2–4.

## Module Structure

- `Papers/arxiv_2511_09071.lean`: top-level re-export of all six submodules.
- `Papers/arxiv_2511_09071/Defs.lean`: weighted Korobov Hilbert space `KorobovSpace` realized on `UnitAddTorus.WeightedFourierSpace`, product weights `rWeight` and `korobovSqWeight`, hyperbolic cross `hypCross`, radius optimization `chosenRadius`, rank-1 lattice fibers and partitions, least-squares matrices `fiberMatrix` and `fiberGram`, component-by-component (CBC) construction `cbcGenVec` (Algorithm 2), deterministic and randomized approximation algorithms `approxAlgDet` and `approxAlgRand` (Algorithm 1), and error functionals `worstCaseLInfError` and `randCaseL2Error`.
- `Papers/arxiv_2511_09071/HyperbolicCross.lean`: hyperbolic cross cardinality bound (Lemma 1), continuity and attainment of `chosenRadius`, cardinality bounds at the optimal radius, and the tail-sum bound outside the hyperbolic cross (Lemma 7).
- `Papers/arxiv_2511_09071/LatticeFibers.lean`: shifted lattice Fourier aliasing, least-squares normal equations and uniqueness, random generating-vector figure-of-merit probability bounds (Lemmas 2 and 3), DKP22 CBC bounds via Bernoulli polynomials, and the dyadic fiber-length bound (Lemma 4, both random and CBC branches).
- `Papers/arxiv_2511_09071/ShiftConditioning.lean`: Hermitian Gram matrix conditioning via Gershgorin diagonal dominance, Hilbert-space Hoeffding concentration for off-diagonal Gram entries (Lemma 5), shift-conditioning probability and existence (Lemma 6), and total evaluation point-count bounds (Eqs. (3.11)–(3.12)).
- `Papers/arxiv_2511_09071/ErrorBounds.lean`: algorithm Fourier-sum identities, concrete CBC bounds instantiated on `cbcGenVec`, and finite-$N$ deterministic $L_\infty$ (`worstCaseLInfError_le`) and randomized $L_2$ (`randCaseL2Error_le`) error bounds.
- `Papers/arxiv_2511_09071/Convergence.lean`: asymptotic threshold helpers, two-stage joint probability bound for random generating vectors and shifts, deterministic $L_\infty$ convergence rate (Theorem 1, random and CBC), randomized $L_2$ convergence rate (Theorem 2, random and CBC), and concrete non-vacuity witnesses on the 2D Korobov space $\mathcal{K}_{2,1,(1,1)}$.

## Paper-to-Lean Correspondence

| Paper Result (`Lat_Approx2.tex`) | Lean Declaration (`Papers.arxiv_2511_09071`) | Module |
| --- | --- | --- |
| Korobov space $\mathcal{K}_{d,\alpha,\boldsymbol{\gamma}}$, hyperbolic cross $A_{\alpha,\boldsymbol{\gamma},M}$ (Sec. 2) | `KorobovSpace`, `hypCross`, `chosenRadius` | `Defs.lean` |
| Lemma 1 | `card_hypCross_le`, `card_hypCross_le_of_chosenRadius` | `HyperbolicCross.lean` |
| Algorithms 1 & 2 (Eqs. (3.2)–(3.3), Sec. 3.1–3.5) | `approxAlgDet`, `approxAlgRand`, `cbcGenVec` | `Defs.lean`, `ErrorBounds.lean` |
| Least-squares optimality & aliasing (Sec. 3.1–3.2) | `discreteFourierCoeff_eq_tsum`, `fiberCoeffRand_isUniqueMinimizer` | `LatticeFibers.lean` |
| Lemma 2 | `measureReal_unifGenVec_le_meritRho` | `LatticeFibers.lean` |
| Lemma 3 | `measureReal_unifGenVec_dvd_intDot_le` | `LatticeFibers.lean` |
| CBC figure-of-merit bound (Sec. 3.5, Eq. (3.5)) | `korobovP_cbcGenVec_rpow_le`, `chosenRadius_lt_meritRho_cbcGenVec` | `ErrorBounds.lean` |
| Lemma 4 (Eq. (3.6)) | `maxFiberLength_le_of_le_meritRho`, `measureReal_unifGenVec_fiberLength_le`, `cbcGenVec_fiberLength_le` | `LatticeFibers.lean`, `ErrorBounds.lean` |
| Lemma 5 | `measureReal_unifShifts_goodOffDiag_ge` | `ShiftConditioning.lean` |
| Lemma 6 | `measureReal_goodShifts_ge`, `exists_goodShifts` | `ShiftConditioning.lean` |
| Point-count bounds (Eqs. (3.11)–(3.12)) | `lt_pointCount`, `pointCount_le`, `div_pointCountConst_log_pow_le` | `ShiftConditioning.lean` |
| Lemma 7 | `tsum_compl_hypCross_inv_sq_le` | `HyperbolicCross.lean` |
| Finite-$N$ $L_\infty$ & randomized $L_2$ error bounds (Sec. 4.1–4.2) | `worstCaseLInfError_le`, `randCaseL2Error_le` | `ErrorBounds.lean` |
| Theorem 1 (Eq. (4.1)) | `theorem_worstCaseLInf_random`, `theorem_worstCaseLInf_cbc` | `Convergence.lean` |
| Theorem 2 | `theorem_randCaseL2_random`, `theorem_randCaseL2_cbc` | `Convergence.lean` |
| Concrete non-vacuity witness | `nonvacuity_korobovSpace_and_main_theorems` | `Convergence.lean` |

## Formalization Notes

All seven lemmas and both main theorems (in both the random generating-vector and CBC branches) are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In Lemma 6 (`measureReal_goodShifts_ge` and `exists_goodShifts`), the formalization explicitly records the nonemptiness hypothesis `(hypCross d α γ M).Nonempty`—which holds automatically whenever $M > 1$ as in Theorems 1 and 2—ensuring $R \ge 1$ and $S \ge 1$ so that $1/S \le 1$ is well-defined without degeneracy.
