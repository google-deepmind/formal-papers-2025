# Formalization of `arXiv:2503.06811`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Messoud Efendiev and Vitali Vougalter, *"On the well-posedness of a certain model with the bi-Laplacian appearing in the Mathematical Biology"* (`arXiv:2503.06811`).

## Source & Attribution

- **Title**: *On the well-posedness of a certain model with the bi-Laplacian appearing in the Mathematical Biology*
- **Author(s)**: Messoud Efendiev, Vitali Vougalter
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2503.06811 (`arXiv:2503.06811v1`); arXiv math.AP (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization establishes every section, function space, analytical estimate, and theorem of `main.tex` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

All declarations live inside `namespace Papers.arxiv_2503_06811`, built directly over canonical `Mathlib`, `TauCeti` (`TauCeti.Wkp` for $W^{4,1}(\mathbb{R})$ and $H^4(\mathbb{R})$), and `PaperLib` (`PaperLib.Analysis.Fourier.BochnerPlancherel`, `PaperLib.Analysis.Sobolev.FourierPlancherel`) carriers.

### Note on Corollary 1.4 (`W^{1,(4,2)}_{loc}`)

In `main.tex` (lines 397–398, 1065–1066; also Abstract, line 104), Corollary 1.4 states global well-posedness in $W^{1,(4,2)}(\mathbb{R} \times \mathbb{R}^+)$. Under the standing hypotheses of Theorem 1.3 and Corollary 1.4—which permit $G \ast F(0, \cdot) \neq 0$ in $L^2(\mathbb{R})$—literal global $L^2(\mathbb{R} \times (0, \infty))$ membership (`GlobalParabolicW142`) fails in general, as proved by the explicit Gaussian counterexample `errata_no_globalParabolicW142_solution` in [`WitnessesAndErrata.lean`](Papers/arxiv_2503_06811/WitnessesAndErrata.lean). The paper's time-stepping argument instead establishes unique global well-posedness and nontriviality in the coherent local-in-time parabolic Sobolev space `ParabolicW142Loc` ($W^{1,(4,2)}_{\mathrm{loc}}(\mathbb{R} \times [0, \infty))$), formalized in [`GlobalWellPosedness.lean`](Papers/arxiv_2503_06811/GlobalWellPosedness.lean). See [Formalization Notes](#formalization-notes) for details.

## Module Map

| File | Mathematical Contents | Paper Reference |
| :--- | :--- | :--- |
| [`../arxiv-2503.06811.lean`](Papers/arxiv_2503_06811/) | Public umbrella re-exporting all paper modules | `main.tex` |
| [`FourierKernel.lean`](Papers/arxiv_2503_06811/FourierKernel.lean) | Angular-frequency Fourier transform, $L^1 \to L^\infty$ & Young bounds, $W^{4,1}(\mathbb{R})$ kernel assumptions | §1, Eqs. (1.3)–(1.5), Assumption 1.1, Eq. (1.6) |
| [`SpatialSobolev.lean`](Papers/arxiv_2503_06811/SpatialSobolev.lean) | Spatial Sobolev space `SpaceH4` ($H^4(\mathbb{R})$), `h4Norm`, and Fourier Plancherel characterization | §1, Eqs. (1.7)–(1.8) |
| [`SobolevSpaces.lean`](Papers/arxiv_2503_06811/SobolevSpaces.lean) | Finite-horizon parabolic Banach space `ParabolicW142` ($W^{1,(4,2)}(\mathbb{R} \times [0, T])$) & completeness | §1, Eqs. (1.9)–(1.10) |
| [`ReactionDuhamel.lean`](Papers/arxiv_2503_06811/ReactionDuhamel.lean) | `ReactionAssumptions`, Bochner space-time equivalence, `realFourierLp`, nonlocal reaction operator | §1–2, Assumption 1.2, Eqs. (1.11)–(1.12), (2.3), (2.25) |
| [`ParabolicCalculus.lean`](Papers/arxiv_2503_06811/ParabolicCalculus.lean) | Bochner slices, $p^4$ Fourier multiplier law, spatial drift derivative `parabolicDx1` & interpolation | §1–2, Eq. (1.1), Eqs. (2.13), (2.16) |
| [`ParabolicTrace.lean`](Papers/arxiv_2503_06811/ParabolicTrace.lean) | Temporal trace in $C([0, T]; L^2(\mathbb{R}))$, `HasInitialCondition`, `parabolicW142OfBochner`, `IsBiLaplacianSolution`, restriction | §1–2, Eqs. (1.1)–(1.2) |
| [`BiLaplacianSemigroup.lean`](Papers/arxiv_2503_06811/BiLaplacianSemigroup.lean) | Symbol `-p^4 + i b p + a`, `contractionConst`, linear semigroup `semigroupCLM`, `nonlocalReactionDx4Lp` | §1–2, Eqs. (1.13), (1.17), (2.31), (2.40) |
| [`CutoffCalculus.lean`](Papers/arxiv_2503_06811/CutoffCalculus.lean) | Compact frequency-band cutoffs, semigroup differentiation FTC, low/high-frequency drift splitting | §1–2, Eqs. (1.13), (1.15), (2.16) |
| [`DuhamelCalculus.lean`](Papers/arxiv_2503_06811/DuhamelCalculus.lean) | Nonlocal slice integrability, Duhamel integral continuity, cutoff Fubini identity, Lipschitz bounds | §2, Eqs. (1.15)–(1.16), (2.29), (2.33) |
| [`DuhamelOperator.lean`](Papers/arxiv_2503_06811/DuhamelOperator.lean) | Duhamel curves `tauValCurve`/`tauDx4Curve`, fixed-point operator `tauMap`, trace & auxiliary PDE identity | §1–2, Eqs. (1.15)–(1.16) |
| [`LocalWellPosedness.lean`](Papers/arxiv_2503_06811/LocalWellPosedness.lean) | Space-time contraction bounds, PDE–fixed-point equivalence, **Theorem 1.3** (`theorem_1_3_contraction_and_wellPosedness`) | §1–2, Theorem 1.3, Eqs. (1.17), (2.40) |
| [`ParabolicGluing.lean`](Papers/arxiv_2503_06811/ParabolicGluing.lean) | Restriction coherence, `H^4(ℝ)` trace regularity `traceH4`, gluing/shifting, arbitrary finite-horizon uniqueness | §2, Corollary 1.4 |
| [`WitnessesAndErrata.lean`](Papers/arxiv_2503_06811/WitnessesAndErrata.lean) | Joint Gaussian witnesses (`intended_domain_witness_check`) and literal global-$L^2$ counterexample (`errata_no_globalParabolicW142_solution`) | §1–2, Corollary 1.4 |
| [`GlobalWellPosedness.lean`](Papers/arxiv_2503_06811/GlobalWellPosedness.lean) | Coherent `ParabolicW142Loc`, Fourier-overlap nontriviality, **Corollary 1.4** (`corollary_1_4_global_wellPosedness`), `intended_domain_global_witness` | §1–2, Corollary 1.4 |

## Key Formalized Results

1. **Spatial and Parabolic Function Spaces**:
   - `SpaceH4` aliases `TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 4`, equipped with the paper's norm `h4Norm` and Fourier Plancherel equivalence (`SpatialSobolev.lean`).
   - `ParabolicW142 T` models $W^{1,(4,2)}(\mathbb{R} \times [0, T])$ with exact norm `(‖u.dt‖² + ‖u.dx4‖² + ‖u.val‖²)^(1/2)` and proven completeness (`ParabolicW142.instCompleteSpace`, `SobolevSpaces.lean`), continuous $L^2(\mathbb{R})$ temporal trace `parabolicTrace` (`ParabolicTrace.lean`), and spatial first weak derivative `parabolicDx1` (`ParabolicCalculus.lean`).
2. **Duhamel Contraction & Theorem 1.3**:
   - `tauMap` maps `ParabolicW142 T` to itself, solving the auxiliary linear PDE (`tauMap_aux_pde`) with initial datum `u₀` (`hasInitialCondition_tauMap`).
   - `isBiLaplacianSolution_iff_fixedPoint` proves equivalence between PDE solutions (`IsBiLaplacianSolution`) and fixed points of `tauMap`.
   - `theorem_1_3_contraction_and_wellPosedness` proves strict contractivity under `contractionConst G l T a b < 1` and existence and uniqueness of the solution in `ParabolicW142 T`.
3. **Time-Stepping & Corollary 1.4**:
   - `ParabolicGluing.exists_unique_isBiLaplacianSolution_of_pos` propagates unique solutions from step horizon `T` to arbitrary finite horizons `S > 0` via `H^4(\mathbb{R})` trace regularity (`traceH4`), gluing (`glueParabolicW142`), and time-shifting (`shiftParabolicW142`).
   - `GlobalWellPosedness.corollary_1_4_global_wellPosedness` packages coherent global well-posedness in `ParabolicW142Loc` together with strict nontriviality whenever $\operatorname{meas}(\operatorname{supp} \widehat{F(0, \cdot)} \cap \operatorname{supp} \widehat{G}) \neq 0$.
4. **Non-Vacuous Intended-Domain Witnesses**:
   - `intended_domain_witness_check`, `exists_intended_domain_witness`, and `intended_domain_global_witness` exhibit explicit smooth Gaussian initial data (`gaussianH4`), kernel (`gaussianKernel`), and nonlinear Carathéodory reaction (`witnessReaction`) simultaneously satisfying all standing, contraction, and Fourier-overlap hypotheses.

## Formalization Notes

Formalization notes for Messoud Efendiev and Vitali Vougalter, *"On the well-posedness of a certain model with the bi-Laplacian appearing in the Mathematical Biology"* (`arXiv:2503.06811`, `main.tex`).

### 1. Global Space in Corollary 1.4: $W^{1,(4,2)}(\mathbb{R} \times \mathbb{R}^+)$ vs. $W^{1,(4,2)}_{\mathrm{loc}}(\mathbb{R} \times [0, \infty))$

- **Source location**: `main.tex`, Corollary 1.4 (lines 395–401) and its proof (lines 1062–1070); also stated in the Abstract (line 104).
- **Discrepancy**: Corollary 1.4 asserts that under the hypotheses of Theorem 1.3, problem `(1.1)`–`(1.2)` possesses a unique solution $w(x, t) \in W^{1,(4,2)}(\mathbb{R} \times \mathbb{R}^+)$, where $W^{1,(4,2)}(\mathbb{R} \times [0, T])$ is defined in `(1.9)`–`(1.10)` (`main.tex:266-289`) by global $L^2$-integrability of $u$, $\partial_x^4 u$, and $\partial_t u$.
- **Why literal global $L^2(\mathbb{R} \times (0, \infty))$ fails under the standing assumptions**: Assumption 1.2 (`main.tex:298-313`) assumes only the linear growth bound $|F(u, x)| \le k |u| + h(x)$ with $h \in L^2(\mathbb{R})$ and Lipschitz continuity in $u$; it does not require $F(0, \cdot) = 0$ (indeed, the nontriviality hypothesis of Corollary 1.4 explicitly assumes $\operatorname{supp} \widehat{F(0, \cdot)} \cap \operatorname{supp} \widehat{G}$ has positive Lebesgue measure). Whenever $(G \ast F(0, \cdot)) \in L^2(\mathbb{R})$ is nonzero—for instance when $F(u, x) = F_0(x)$ is independent of $u$—any solution $w$ at $a = 0, b = 0$ satisfies
  $$\partial_t w(x, t) + \partial_x^4 w(x, t) = \int_{-\infty}^{\infty} G(x - y) F_0(y)\,dy = (G \ast F_0)(x) \neq 0,$$
  so the spatial $L^2(\mathbb{R})$ norm of $(\partial_t w + \partial_x^4 w)(\cdot, t)$ equals the strictly positive $t$-independent constant $\|G \ast F_0\|_{L^2(\mathbb{R})} > 0$ for a.e. $t > 0$. Consequently $\partial_t w + \partial_x^4 w \notin L^2(\mathbb{R} \times (0, \infty))$, precluding both $\partial_t w \in L^2(\mathbb{R} \times (0, \infty))$ and $\partial_x^4 w \in L^2(\mathbb{R} \times (0, \infty))$ simultaneously.
- **Formalized counterexample** (`Papers/arxiv-2503.06811/WitnessesAndErrata.lean`):
  - `GlobalParabolicW142` models the literal global space $W^{1,(4,2)}(\mathbb{R} \times (0, \infty))$ with product measure `globalSpaceTimeMeasure` (`dx ⊗ dt` on $\mathbb{R} \times (0, \infty)$); `globalParabolicW142_nontrivial` verifies that `GlobalParabolicW142` is non-degenerate via $(x, t) \mapsto e^{-x^2/2} e^{-t}$.
  - `errata_no_globalParabolicW142_solution` fixes $a = 0$, $b = 0$, $T = 1$, $u_0 = 0$, $G(x) = e^{-x^2/2}$ (`gaussianKernel`), $F(u, x) = e^{-x^2/2}$ (`constGaussianReaction`), $k = 1$, $h(x) = e^{-x^2/2}$, and $l = (2 g \sqrt{5})^{-1}$ (`errataLipschitzConst`). It proves simultaneously that:
    1. `KernelAssumptions gaussianKernel`, `ReactionAssumptions constGaussianReaction 1 errataLipschitzConst stdGaussian`, the contraction condition `(1.17)` (`contractionConst < 1`), and positive-measure Fourier-support overlap all hold; and
    2. No `w : GlobalParabolicW142` satisfies the PDE `(1.1)` either `globalSpaceTimeMeasure`-a.e. or slicewise a.e. for $t \in (0, \infty)$ and $x \in \mathbb{R}$.
- **Formal repair** (`Papers/arxiv-2503.06811/ParabolicGluing.lean`, `Papers/arxiv-2503.06811/GlobalWellPosedness.lean`):
  - Iterating Theorem 1.3 step-by-step on intervals $[0, T], [T, 2T], \dots$ (matching the paper's proof on lines 1062–1064) produces coherent finite-horizon solutions $w|_{[0, S]} \in W^{1,(4,2)}(\mathbb{R} \times [0, S])$ for every $S > 0$, i.e. a unique solution in the projective local-in-time space `ParabolicW142Loc` ($W^{1,(4,2)}_{\mathrm{loc}}(\mathbb{R} \times [0, \infty))$). This sharp statement is proved in `Papers.arxiv_2503_06811.corollary_1_4_global_wellPosedness`, and jointly instantiated with a nonlinear Carathéodory reaction in `intended_domain_global_witness`.
