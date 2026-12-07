# The First Positive Position of a Lattice Random Walk (`arXiv:2510.17329v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Claude Godrèche and Jean-Marc Luck, *The first positive position of a lattice random walk*, [`arXiv:2510.17329v1`](https://arxiv.org/abs/2510.17329) (*J. Stat. Mech.* (2026) 013202, DOI [`10.1088/1742-5468/ae2ed2`](https://doi.org/10.1088/1742-5468/ae2ed2)), compiled from `paper.tex`.

All declarations live in `namespace Papers.arxiv_2510_17329` and are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The first positive position of a lattice random walk*
- **Author(s)**: Claude Godrèche, Jean-Marc Luck
- **Copyright**: Copyright © 2025 Claude Godrèche, Jean-Marc Luck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.17329 (`arXiv:2510.17329v1`); DOI: https://doi.org/10.1088/1742-5468/ae2ed2; J. Stat. Mech. (2026) 013202
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Standing assumptions**: Symmetric finite-range lattice random walks (`IsSymmFiniteRangeStepDist K ρ`) with range `K ≥ 1`, unit-step positivity `ρ 1 > 0`, and maximal-range positivity `ρ K > 0`, launched from `0` under the canonical path-space Markov law `walkLaw`.
- **Coverage**: All analytical theorems, identities, contour formulas, asymptotic expansions, renewal identities, multiplicity limit laws, and explicit examples (`K = 1, 2` and discrete uniform `K = 1, 2, 3`, plus large-`K` scaling) across Sections 1–5 and Appendices A–B of `paper.tex` (`arXiv:2510.17329v1`) are formalized.
- **Range-`2` boundary (`a = 0`)**: Because `IsSymmFiniteRangeStepDist K ρ` enforces strict range `K` (`0 < ρ K`), `rangeTwoStepDist a` has strict range `2` for `0 < a < 1`, while the degenerate boundary `a = 0` is formalized via `rangeTwoStepDist_zero_eq : rangeTwoStepDist 0 = simpleStepDist (1 / 2)` together with the `a → 0⁺` and `a → 1⁻` limits of `z₁`, `ℰ`, and `V`.
- **Empirical plots & background analogies**: Numerical plots (Figures 1–3) and expository comparisons with continuous or heavy-tailed walks (e.g. `H_c`, `f_c`, `Z = min(H_1, H_2)`) are background prose; the continuous uniform scaling constants `omegaCont` and `ellCont` and the large-`K` asymptotic expansions connecting the discrete uniform family to those continuous limits are proved in full.
- **Formalization notes**: `None.` (see `## Formalization Notes`).

## Module Map

- [`Papers/arxiv-2510.17329.lean`](Papers/arxiv_2510_17329/): Top-level module exporting all 19 leaf modules below.
- [`Defs.lean`](Papers/arxiv_2510_17329/Defs.lean): Standing assumptions (`IsSymmFiniteRangeStepDist`), `walkLaw`, `renewalLaw`, characteristic Laurent/polynomial objects, `RootFactorization`, `enhancementFactor`, `extrapolationLength`, `homWienerHopfSeq`, survival and first-positive observables, renewal observables, explicit step families (`simpleStepDist`, `rangeTwoStepDist`, `uniformStepDist`), and continuous scaling constants (`omegaCont`, `ellCont`).
- [`Factorization.lean`](Papers/arxiv_2510_17329/Factorization.lean): Section 2.1 (`(2.1)`–`(2.8)`) — unit-circle positivity, diffusion coefficient positivity, existence and conjugate symmetry of `RootFactorization`, real root for even `K`, and characteristic factorizations `(2.6)`–`(2.8)`.
- [`Enhancement.lean`](Papers/arxiv_2510_17329/Enhancement.lean): Section 2.2 & Remark 2 — return-to-origin Fourier integral, `ℰ ≥ 1`, integral formula `(2.14)`, root product formulas `(2.16)`–`(2.17)`, and lazy-dilution invariance of `ℰ √D` and `RootFactorization`.
- [`WienerHopf.lean`](Papers/arxiv_2510_17329/WienerHopf.lean) & [`WienerHopfUniqueness.lean`](Papers/arxiv_2510_17329/WienerHopfUniqueness.lean): Section 2.3 & Appendix A.1 — rational generating function `(2.20)` for `homWienerHopfSeq`, exponential linear asymptotic `(2.22)` with extrapolation length `(2.23)`, and existence/uniqueness of `IsHomWienerHopfSol` `(2.18)`.
- [`Survival.lean`](Papers/arxiv_2510_17329/Survival.lean): Section 2.4 & Appendix A.2 — step-indexed survival recursions `(2.26)`–`(2.27)`, uniqueness among bounded inhomogeneous Wiener–Hopf solutions, `ĝ(z)` `(2.29)`, `g_k = ℰ^2 (G_k - G_{k-1})` `(2.31)`–`(2.33)`, exponential convergence `g_k → ℰ / √D`, and Wiener–Hopf factorization `(2.34)`.
- [`PollaczekSpitzer.lean`](Papers/arxiv_2510_17329/PollaczekSpitzer.lean): Section 2.4 (`(2.35)`–`(2.40)`) — Cauchy contour residue sum `(2.36)` and discrete Pollaczek–Spitzer contour integral formulas `(2.38)` and `(2.40)` for `ĝ(z)` and `Ĝ(z)`.
- [`FirstPositive.lean`](Papers/arxiv_2510_17329/FirstPositive.lean): Section 2.5 & Appendix A.3 — almost sure positivity hitting (`hitsPos`), recursions `(2.44)`–`(2.45)`, generating function identities `(2.47)`–`(2.48)`, elementary symmetric polynomial formula `f_k = S_{k-1} - S_k` `(2.50)`–`(2.53)`, and quadratic sum rules `(2.54)`–`(2.56)`.
- [`FirstPositiveMoments.lean`](Papers/arxiv_2510_17329/FirstPositiveMoments.lean): Equation `(2.49)`, Section 2.6 (`(2.57)`–`(2.63)`), and Remark 2 — contour formula for `f̂(z)`, factorial cumulant exponential series `(2.59)`, moments `m = 1, 2, 3, 4` (`(2.58)`, `(2.62)`), reduced variance `(2.63)`, inequality `ℰ √D ≤ 2 ℓ - 1` `(2.63)`, root-multiset uniqueness, and full lazy-dilution invariance.
- [`Renewal.lean`](Papers/arxiv_2510_17329/Renewal.lean) & [`HeightRenewal.lean`](Papers/arxiv_2510_17329/HeightRenewal.lean): Section 2.7 (`(2.64)`–`(2.74)`) & Appendix B — general integer renewal process double generating functions `L_N`, `L_B`, `L_E`, specialization to `firstPosPMF`, `G_k = 1 + ⟨N_k⟩` `(2.69)` and its exponential asymptotic `(B.10)`, exact finite-`x` backward/forward distributions and pointwise equilibrium limits, equilibrium PGF `(2.72)`, and moments `(2.74)`.
- [`ExamplesFirst.lean`](Papers/arxiv_2510_17329/ExamplesFirst.lean): Section 3 — explicit results for range `K = 1` lazy simple walks and the Pólya walk (`(3.1)`–`(3.5)`), and range `K = 2` walks (`(3.6)`–`(3.13)`), including monotonicity, boundary limits, and extrema of `ℰ` and `V`.
- [`UniformScaling.lean`](Papers/arxiv_2510_17329/UniformScaling.lean), [`ExtrapIntegral.lean`](Papers/arxiv_2510_17329/ExtrapIntegral.lean), [`UniformExtrapBounds.lean`](Papers/arxiv_2510_17329/UniformExtrapBounds.lean), [`UniformExtrapAsymp.lean`](Papers/arxiv_2510_17329/UniformExtrapAsymp.lean), [`UniformMomentsAsymp.lean`](Papers/arxiv_2510_17329/UniformMomentsAsymp.lean), & [`ExamplesUniform.lean`](Papers/arxiv_2510_17329/ExamplesUniform.lean): Section 4 — general discrete uniform walk (`D = K(K+1)/6`, self-reciprocal `P_K`, `(4.1)`–`(4.5)`), explicit `K = 1, 2, 3` formulas (`(4.6)`–`(4.15)`), improper integral identities for `omegaCont` and `ellCont` (`(4.20)`, `(4.26)`–`(4.27)`), Fejér integral formula for `ℓ(K)`, and large-`K` asymptotics with `1 / K` corrections for `ℰ`, `ℓ`, `⟨H⟩`, `⟨H^2⟩`, and `V` (`(4.22)`–`(4.28)`).
- [`Multiplicity.lean`](Papers/arxiv_2510_17329/Multiplicity.lean): Section 5 (`(5.2)`–`(5.4)`) — non-negative return probability `q = 1 - 1 / ℰ^2`, convergence in distribution of running-maximum multiplicity `maxMultiplicityAt` to the shifted geometric law `maxMultiplicityLaw q`, mean multiplicity `⟨ν⟩ = ℰ^2`, and Pólya walk value `⟨ν⟩ = 2`.

## Verification

Build the entire paper package via:

```bash
lake build
```

All exported declarations depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
