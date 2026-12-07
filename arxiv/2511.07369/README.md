# Decoherence from Universal Tomographic Measurements (`arXiv:2511.07369v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Decoherence from universal tomographic measurements*
- **Author(s)**: Dorje C. Brody, Rishindra Melanathuru
- **Copyright**: Copyright © 2025 Dorje C. Brody, Rishindra Melanathuru (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.07369 (`arXiv:2511.07369v1`); DOI: https://doi.org/10.1103/19m2-bq8x; Phys. Rev. Research 8, L012042 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes in Lean 4 all mathematical definitions, derivations, identities, and
positivity/timescale theorems of `arXiv:2511.07369v1` (*Decoherence from universal tomographic
measurements*, `Tomography_5_Nov.tex`) inside
`namespace Papers.arxiv_2511_07369`. Every declaration is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

For an $(n + 1)$-dimensional complex Hilbert space $\mathbb{C}^{n+1}$ ($N = n + 1$), pure-state
rays are represented on `TauCeti.ComplexProjectiveSpace n` with rank-one density matrices
`TauCeti.ComplexProjectiveSpace.pureStateMatrix` and the dimension-scaled $U(N)$-invariant
Fubini–Study measure `MeasureTheory.fubiniStudyMeasure n` (constructed and proved unique in
`PaperLib.MeasureTheory.Geometric.FubiniStudyMeasure`), while $\mathfrak{su}(N)$ generator bases
and generalized Gell-Mann matrices are formalized in `PaperLib.LinearAlgebra.Matrix.GellMann`.
Plot-only illustrations in Figure 1 have their exact analytical threshold and phase-boundary
equations formalized (`swMinValue_nonneg_iff`, `swMinValue_neg_iff`, `effectiveOrder_le_neg_one_iff`).

## Module Map

| Module | Contents & Source Correspondence (`Tomography_5_Nov.tex`) |
| :--- | :--- |
| `Papers/arxiv_2511_07369/Defs.lean` | Core definitions: `maximallyMixedState`, `husimiQ`, `tomographicEffect`, `tomographicOutcomeProb`, `tomographicUpdate` (`eq:1x`), `tomographicIter` (`eq:5`), `blochCoord` (`eq:2`), `swKernel` (`eq:6`), `swQuasiprobability` (`eq:7`), `swDiscreteIter`, `discreteClassicalityThreshold` (`eq:nstar`), `lindbladGenerator` (`eq:17`), `lindbladEvolution` (`eq:23`), `interpolationTime`, `swTimeEvolution` (`eq:27`), `swMinValue` (`eq:32`), `decoherenceTimescale` (`eq:tstar`), and `effectiveOrder` (`eq:33`). |
| `Papers/arxiv_2511_07369/DiscreteTomography.lean` | Generalized Bloch expansion (`eq:2`), tomographic POVM resolution of the identity and Husimi probability distribution (lines 130–145), closed-form update $\hat{\rho}^{(1)} = \frac{1}{N+1}(\mathds{1}+\hat{\rho})$ (`eq:4`), CPTP quantum channel property (`isQuantumChannel_tomographicChannel`), $k$-step contraction (`eq:5`), convergence and unique fixed point (lines 213–215), Stratonovich–Weyl resolution of the identity and normalization, affine update (`eq:W_affine_update`), order-parameter shift $W_k^{(\sigma)} = W_0^{(\sigma - 2k)}$ (`eq:14`), and sharp discrete positivity threshold $k^*(\sigma) = \max\{0, \lceil(\sigma + 1)/2\rceil\}$ (`eq:nstar`). |
| `Papers/arxiv_2511_07369/LindbladDynamics.lean` | Isotropic $\mathfrak{su}(N)$ Lindblad generator reduction (`eq:17`–`eq:18`), unique matrix ODE trajectory $\hat{\rho}(t)$ (`eq:23`), density-matrix preservation, exact discrete interpolation at $t_k = \frac{\ln(N + 1)}{2\gamma N}k$ (line 355), Hilbert–Schmidt trace self-adjointness of $\mathcal{L}$, and quasiprobability ODE solution $W_t^{(\sigma)}(\psi)$ (`eq:27`) with convergence to $1/N$. |
| `Papers/arxiv_2511_07369/DecoherenceTimescale.lean` | Husimi Bloch expansion (`eq:30`), universal lower bound $W_{\min}^{(\sigma)}$ and attainment on pure states (`eq:32`), physical time-to-classicality $t^*(\sigma) = \frac{(\sigma + 1)\ln(N + 1)}{4N\gamma}$ and iff characterization (`eq:tstar`), strict decrease in dimension $N$ with $N^{-1}\ln N$ asymptotic scaling, and linear effective-order shift $W_t^{(\sigma)} = W_0^{(\sigma_{\mathrm{eff}}(t))}$ (`eq:33`) and Figure 1 phase boundary. |
| `Papers/arxiv_2511_07369.lean` | Public umbrella module re-exporting all submodules. |

## Formalization Notes

- **Paper**: Dorje C. Brody, Rishindra Melanathuru, *Decoherence from universal tomographic measurements*, `arXiv:2511.07369v1` (*Phys. Rev. Research* **8**, L012042 (2026)).
