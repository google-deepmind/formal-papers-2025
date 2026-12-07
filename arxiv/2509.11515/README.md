# Solvability of Some Integro-Differential Equations with the Bi-Laplacian and Transport

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Vitali Vougalter's paper *"Solvability of some integro-differential equations with the bi-Laplacian and transport"* (`arXiv:2509.11515`, DOI: `10.1007/s44007-026-00194-0`). All definitions, intermediate lemmas, propositions, and main theorems (Theorems 1–4, Remarks 1–3, and Appendix Lemmas A1–A4) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or unproved placeholders.

## Formalization Notes

- **Title**: *Solvability of some integro-differential equations with the bi-Laplacian and transport*
- **Author**: Vitali Vougalter
- **Source**: `arXiv:2509.11515v1` (https://arxiv.org/abs/2509.11515; DOI: https://doi.org/10.1007/s44007-026-00194-0)

None.

## Source & Attribution

- **Title**: *Solvability of some integro-differential equations with the bi-Laplacian and transport*
- **Author(s)**: Vitali Vougalter
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2509.11515 (`arXiv:2509.11515`); DOI: https://doi.org/10.1007/s44007-026-00194-0; *La Matematica*
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled TeX Source**: `nfnldbi.tex` (`arXiv:2509.11515`, 1,904 lines).
- **Generalizations**: Theorems 3–4 omit the unused boundary condition $F(u, 0) = F(u, 2\pi)$ (only $G$ is extended $2\pi$-periodically in the nonlocal convolution), Lemma A3 omits the unused condition $G(0) = G(2\pi)$, and Lemmas A2, A4 and Theorems 2, 4 require only $\varepsilon > 0$ (since $0 \le 2\sqrt{\pi}\mathcal{N}l \le 1 - \varepsilon$ forces $\varepsilon \le 1$). Remark 3 (continuous kernel dependence) is realized directly by Theorems 2 and 4.
- **Canonical Spaces Used**:
  - Whole-line Sobolev space $H^4(\mathbb{R})$ is modeled on `TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 4`.
  - Periodic interval Sobolev spaces $H^4(I)$ and $H^4_0(I)$ on $I = [0, 2\pi]$ are modeled as closed submodules `periodicH4Submodule` and `periodicH4ZeroMeanSubmodule` of `TauCeti.Wkp (volume : Measure ℝ) openIntervalI 2 4`.
  - Whole-line $L^2(\mathbb{R})$ Fourier analysis uses `MeasureTheory.bochnerFourier` and `MeasureTheory.Lp.bochnerPlancherelEquivReal` together with Young's convolution inequality and Fourier convolution lemmas.
  - Periodic Fourier synthesis uses `AddCircle (2 * Real.pi)` (`fourierCoeff`) and `TauCeti.CircleSobolev 4 ℂ`.
- **Formalization notes**: None (`## Formalization Notes`).

## Module Architecture

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2509_11515.lean` | Public root umbrella importing all formalization modules |
| `Papers/arxiv_2509_11515/Defs.lean` | Assumption 1 (`IsCaratheodoryLipschitz`), Nemytskii $L^2(\Omega)$ operator, 1D fourth-order weak derivatives, whole-line $H^4(\mathbb{R})$ operators and predicates |
| `Papers/arxiv_2509_11515/IntervalDefs.lean` | Periodic Sobolev submodules $H^4(I)$ and $H^4_0(I)$ on $I = [0, 2\pi]$, discrete Fourier coefficients, multiplier norm $\mathcal{N}_{a,b}$, periodic equation predicates |
| `Papers/arxiv_2509_11515/AppendixRealLine.lean` | Whole-line Fourier multiplier bounds and sequence stability (Lemmas A1 and A2) |
| `Papers/arxiv_2509_11515/AppendixInterval.lean` | Periodic Fourier multiplier bounds, `AddCircle` lift continuity, and sequence stability (Lemmas A3 and A4) |
| `Papers/arxiv_2509_11515/RealLineFourier.lean` | Plancherel derivative characterization of $H^4(\mathbb{R})$, conjugate symmetry (Remark 2), kernel triviality, graph-norm equivalence, inverse multiplier synthesis, and Young/Plancherel convolution |
| `Papers/arxiv_2509_11515/IntervalFourier.lean` | Parseval's identity on $[0, 2\pi]$, Fourier characterization of $H^4(I)$ and $H^4_0(I)$, kernel triviality (Remark 1), inverse `CircleSobolev` synthesis, and periodic convolution formula |
| `Papers/arxiv_2509_11515/WholeRealLine.lean` | Auxiliary contraction $t_{a,b}$, Banach fixed-point existence/uniqueness (Theorem 1), continuous $H^4(\mathbb{R})$ dependence (Theorem 2), and nontriviality |
| `Papers/arxiv_2509_11515/FiniteInterval.lean` | Auxiliary contractions $\tau_{a,b}$ and $\tau_{0,b}$, periodic existence/uniqueness (Theorem 3), continuous $H^4(I)$/$H^4_0(I)$ dependence (Theorem 4), and nontriviality |
| `Papers/arxiv_2509_11515/RealLineExamples.lean` | Joint intended-domain non-vacuity witnesses for Theorems 1–2 (Cases I & II, nonzero solutions) and sharpness of Lemma A1(b) |
| `Papers/arxiv_2509_11515/IntervalExamples.lean` | Joint intended-domain non-vacuity witnesses for Theorems 3–4 (Cases I & II, nonzero solutions) and sharpness of Lemma A3(b) |
