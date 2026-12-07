# Formalization of `arXiv:2502.08641v3`: Constructing Optimal Wannier Functions via Potential Theory

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Constructing optimal Wannier functions via potential theory: isolated single band for matrix models*
- **Author(s)**: Hanwen Zhang
- **Copyright**: Copyright © 2025 Hanwen Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.08641 (`arXiv:2502.08641v3`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of every mathematical
definition, construction, lemma, proposition, theorem, corollary, numerical-analysis convergence
bound, and tight-binding model in Hanwen Zhang, *"Constructing optimal Wannier functions via
potential theory: isolated single band for matrix models"* (`arXiv:2502.08641v3`,
`main.tex`).

All theorems in `Papers.arxiv_2502_08641` and its supporting `PaperLib` modules are proved
exclusively under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Scope & Boundaries

- **Mathematical content formalized**: Sections 2–7, all three analytical tight-binding models in
  Section 8 (`sec:eg1`, `sec:trivial`, `sec:ntrivial`), and Appendix Sections 10.1–10.2 are fully
  formalized in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.
- **Empirical / numerical software measurements outside formal scope**: MATLAB R2023b runtime
  timings (`t_para`, `t_div`), floating-point error tables (`tab:eg1`, `tab:eg1twist`, `tab:var1`,
  `tab:eg2`, `tab:var2`, `tab:eg3`), and numerical plots (`fig:eg1*`, `fig:eg2*`) in Section 8 are
  empirical benchmark outputs rather than mathematical theorems; the mathematical theorems behind
  them (RK4 stability, `O(h^6)` Richardson accuracy, spectral/quadrature exponential convergence,
  and the exact invariants/frames of Examples 1–3) are proved rigorously.
- **Compiled source discrepancies**: Eight statement discrepancies in `arXiv:2502.08641v3` (in
  particular, the omitted orientation sign `sgn(det(a₁, a₂))` in `eq:chernt`, under which
  Example 3's left-handed honeycomb basis `haldaneLattice.det = -√3/2 < 0` yields
  `firstChernNumber12 example3Model = 1` in `(κ₁, κ₂)` coordinates versus
  `firstChernNumberReal example3Model = -1` and `firstChernNumber example3Model = -1` in Cartesian
  coordinates) are documented with formal counterexamples and repairs under
  [Formalization Notes](#formalization-notes).

## Module Map (`Papers.arxiv_2502_08641`)

Umbrella module: [`Papers/arxiv_2502_08641.lean`](Papers/arxiv_2502_08641/).

### Core Theory & Analytical Apparatus (Sections 2, 3, 5, 10.2)
- [`Defs.lean`](Papers/arxiv_2502_08641/Defs.lean): `BlochBandModel`, `HasTRS`, Kato spectral projector `BlochBandModel.projector` and real-analyticity, Fourier coefficients `uCoeff`, Wannier moments/variance/orbitals, Bloch frames, Berry connection/curvature, Chern numbers, gauge transforms, and Berry parallel-transport equations.
- [`AnalyticApparatus.lean`](Papers/arxiv_2502_08641/AnalyticApparatus.lean): Projector derivative identities, time-reversal symmetries, Hellmann–Feynman & pseudoinverse formulas, and local Berry-connection/curvature identities (Section 5.1, `sec:para`).
- [`BerryCurve.lean`](Papers/arxiv_2502_08641/BerryCurve.lean): Curve Berry-phase equivalence linking Kato parallel transport and `HasBerryTransport` (`eq:oden`, `eq:odekn1`, Section 3.5).
- [`BerryIntegrability.lean`](Papers/arxiv_2502_08641/BerryIntegrability.lean): Global existence and uniqueness up to a scalar phase for `HasBerryTransport` on simply connected domains (`thm:intecond`, Section 5.2).
- [`GaugeChern.lean`](Papers/arxiv_2502_08641/GaugeChern.lean): Gauge transformation covariance (`sec:gt`), reciprocal-coordinate Berry formulas, `firstChernNumber12_eq_signed_firstChernNumberReal`, Green's line-integral Chern formula (`eq:lineint`), and vanishing of the Chern number under time-reversal symmetry (`rmk:trsp`, Section 5.4).
- [`OptimalWannier.lean`](Papers/arxiv_2502_08641/OptimalWannier.lean): Exponential Fourier decay, Parseval identities for Wannier center/second moment (`sec:wannier`), Helmholtz–Hodge variance decomposition (`lem:var`, Appendix 10.2), admissible gauge phase classification (`lem:phi`), and global optimality/uniqueness (`thm:opt`, Section 5.5).

### Numerical Preliminaries & Discrete Algorithms (Sections 4, 7)
- [`TrapezoidalRule.lean`](Papers/arxiv_2502_08641/TrapezoidalRule.lean): 1D and 2D periodic trapezoidal quadrature rules and uniform exponential convergence (`thm:trapz`, Section 4.1).
- [`DiscreteFourier.lean`](Papers/arxiv_2502_08641/DiscreteFourier.lean): Centered `N × N` grid, 1D/2D DFT and inverse DFT exact inversions, and exponential Fourier convergence (`sec:dft`, Section 4.2).
- [`SpectralDiff.lean`](Papers/arxiv_2502_08641/SpectralDiff.lean): 1D and 2D spectral differentiation operators and uniform exponential convergence (`eq:zpfour`, `eq:ddftg`, Section 4.2).
- [`TwistedTransport.lean`](Papers/arxiv_2502_08641/TwistedTransport.lean): Phase-aligned discrete twisted parallel transport, `O(|h|^3)` local / `O(h^2)` global error bounds (`rmk:twist`), and discrete TRS preservation (`eq:ntrs`, Section 7).
- [`RungeKuttaAlgo.lean`](Papers/arxiv_2502_08641/RungeKuttaAlgo.lean): RK4 stability, two-step Richardson extrapolation `O(h^6)` (`eq:richard`, Section 4.3), Algorithm 1A SVD/spectral equivalence (`rmk:svd`), Rayleigh quotient quadratic accuracy, discrete Chern number convergence, and discrete Stage 1–3 grid operators (Section 7).
- [`DiscreteMoments.lean`](Papers/arxiv_2502_08641/DiscreteMoments.lean): Discrete Cartesian derivatives and exponential convergence of trapezoidal quadrature for Wannier centers and second moments (`rmk:var`, Section 7).

### Constructive Three-Stage Algorithm & Time-Reversal Realty (Section 6)
- [`Stage12Chern.lean`](Papers/arxiv_2502_08641/Stage12Chern.lean): Stage 1 periodic line assignment (`lem:stage1`), Stage 2 analytic family and logarithmic phase lift (`lem:stage21`, `lem:topo`, `thm:stage2`), winding-number Chern integrality, topological obstruction theorem `exists_periodicAnalyticBlochFrame_iff_firstChernNumber_eq_zero` (`thm:chern`), and zero-curvature Stage-2 optimality (`rmk:hwann`).
- [`Stage3Realty.lean`](Papers/arxiv_2502_08641/Stage3Realty.lean): Stage 3 divergence-eliminating optimal frame (`stage3Assignment_spec`, Section 6.3), real corner eigenvector existence (`lem:realv`), evenness of `stage2PhaseLift` (`lem:even`), and time-reversal symmetry / real Wannier functions for Stage 2 and Stage 3 (`thm:real`, Section 6.4).

### Appendix Method 2 (Section 10.1)
- [`AppendixMethod2.lean`](Papers/arxiv_2502_08641/AppendixMethod2.lean): Berry curvature pseudoinverse representation and periodicity, periodic Poisson potential `F` solvable iff `firstChernNumberReal M = 0`, divergence-free connection `\mathbf{A} = \nabla_\perp F`, global Pfaffian Berry transport solution, rectangle holonomy constancy, harmonic shift `method2HarmonicVec`, global optimal periodic assignment, and time-reversal realty (`sec:method2`).

### Tight-Binding Models & Counterexamples (Section 8 & Statement Discrepancies)
- [`Examples.lean`](Papers/arxiv_2502_08641/Examples.lean): Example 1 (`sec:eg1`), the `\pi/4`-rotated square lattice and `3 × 3` TRS matrix model (`example1Model`), vanishing Chern number, and explicit optimal Wannier gauge.
- [`ExamplesHaldane.lean`](Papers/arxiv_2502_08641/ExamplesHaldane.lean): Shared honeycomb Bravais lattice `haldaneLattice` (`det = -√3/2`), generic `2 × 2` Haldane family `haldaneMatrix`, simplicity criterion `haldane_isSimple`, and Example 2 (`sec:trivial`, `example2Model`) trivial TRS model with optimal real Wannier gauge.
- [`ExamplesHaldaneTopo.lean`](Papers/arxiv_2502_08641/ExamplesHaldaneTopo.lean): Example 3 (`sec:ntrivial`, `example3Model`) topological Haldane model, uniform spectral gap, broken time-reversal symmetry (`example3_not_hasTRS`), and explicit two-patch analytic periodic Bloch frames `ex3UMinusFrame` and `ex3UPlusFrame`.
- [`ExamplesHaldaneChern.lean`](Papers/arxiv_2502_08641/ExamplesHaldaneChern.lean): Exact evaluation `example3_chern_eq` (`firstChernNumber12 = 1`, `firstChernNumberReal = -1`, `firstChernNumber = -1`) and topological non-existence of a global real-analytic periodic Bloch frame (`example3_no_periodicAnalyticBlochFrame`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2502_08641/ErrataCounterexamples.lean): Formalized counterexamples on concrete domain carriers for the statement discrepancies cataloged under [Formalization Notes](#formalization-notes).

## Formalization Notes

During formalization of `arXiv:2502.08641v3` (`main.tex`), eight minor repairable statement discrepancies were identified, verified via formalized counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2502_08641/ErrataCounterexamples.lean) and [`ExamplesHaldaneChern.lean`](Papers/arxiv_2502_08641/ExamplesHaldaneChern.lean) under standard Lean axioms, and repaired in the main formalization:

1. **Inverted Brillouin-zone volume prefactor in Wannier orbital definition** (`main.tex:453`, Section 3.2 `sec:wannier`): The printed prefactor `(2π)^2 / V_puc` is inverted relative to the Parseval/Fourier normalization `V_bz = (2π)^2 / V_puc` used in `eq:copy` and `eq:wannn` (`main.tex:464, 469`). Counterexample: `Papers.arxiv_2502_08641.erratum_wannier_prefactor`; repaired in `wannierFunction_def` (`Defs.lean`) using `V_puc / (2π)^2`.
2. **Repeated index typo in the 2D discrete Fourier transform** (`eq:dft`, `main.tex:979`, Section 4.2 `sec:dft`): The second exponential repeats `m_1 j_1` instead of `m_2 j_2`, making the transform independent of `m_2` and non-invertible. Counterexample: `Papers.arxiv_2502_08641.erratum_dft2d_index_typo`; repaired in `dft2D_def` and `idft2D_dft2D` (`DiscreteFourier.lean`).
3. **Missing lattice-orientation sign in reciprocal Chern number change of variables** (`eq:chernt`, `main.tex:1349`, Section 5.4 `sec:chern`; `sec:ntrivial`, `main.tex:2869`, `tab:eg3` at `main.tex:2903`): Changing variables from `(κ_1, κ_2)` to `(k_x, k_y)` multiplies by `sgn(det[a_1, a_2])`. On the honeycomb lattice in Examples 2–3 (`main.tex:2722`), `det[a_1, a_2] = -√3/2 < 0`, so the `(κ_1, κ_2)`-integral gives `1` while the Cartesian integral `eq:chern` gives `-1`. Counterexample: `Papers.arxiv_2502_08641.example3_chern_eq` with `haldaneLattice_det`; repaired in `firstChernNumber12_eq_signed_firstChernNumberReal` (`GaugeChern.lean`).
4. **Missing boundary Zak phase in the integral formula for `φ_2(κ_1)`** (`eq:phi2int`, Lemma `lem:even`, `main.tex:1949`, Section 6.4 `sec:real`): Integrating `φ_2'(s)` from `-1/2` to `κ_1` omits the boundary term `φ_2(-1/2) = -i log z(-1/2)` (which can be `π` under time-reversal symmetry even when `Ω_{12} ≡ 0`). Lemma `lem:even` itself remains true and is proved directly. Counterexample: `Papers.arxiv_2502_08641.erratum_phi2int_missing_boundary_phase`; repaired in `stage2PhaseLift_def` (`Stage12Chern.lean`) and `stage2PhaseLift_even` (`Stage3Realty.lean`).
5. **Omitted imaginary unit `i` in the discrete reciprocal Berry connection** (`eq:na12`, `main.tex:2215`, Section 7.4 `sec:nbc`): The leading factor `i` from `eq:bckform` is omitted in `A_1^{(j_1, j_2)}` and `A_2^{(j_1, j_2)}`. Counterexample: `Papers.arxiv_2502_08641.erratum_discrete_berry_conn_missing_I`; repaired in `discreteBerryConn1_def` and `discreteBerryConn2_def` (`RungeKuttaAlgo.lean`).
6. **Missing minus sign in Step 4 of Algorithm 1A** (`main.tex:2409`, Section 7.7 `sec:algo`): Differentiating `(H - E) u = 0` yields `- (H - E)^+ q` (matching `eq:evecpert`). Counterexample: `Papers.arxiv_2502_08641.erratum_algo1A_step4_sign`; repaired in `algo1Adu_def` and `algo1Adu_eq_truncated_svd` (`RungeKuttaAlgo.lean`).
7. **Boundary phase sign and harmonic shift scaling in Appendix Method 2** (`main.tex:3042`, `eq:h1diff` at `main.tex:3066`, `eq:h2diff` at `main.tex:3095`, Section 10.1 `sec:method2`): Periodicity with `e^{-i h_j κ_j}` requires `ũ(1/2) = e^{i h_j} ũ(-1/2)`, and `(h_x, h_y) = (h_1 / 2π) a_1 + (h_2 / 2π) a_2` rather than `h_1 b_1 + h_2 b_2`. Counterexample: `Papers.arxiv_2502_08641.erratum_method2_phase_sign_and_harmonic_scale`; repaired in `method2RawAssignment_holonomy_spec` and `method2HarmonicVec_def` (`AppendixMethod2.lean`).
8. **Erroneous leading minus sign in the Helmholtz stream potential `F`** (`eq:F`, `main.tex:691`, Section 3.8): The printed formula for `F(k)` includes an extraneous leading minus sign, which negates `(∂F/∂k_y, -∂F/∂k_x)` in `eq:hhd` and flips the sign in `eq:poif` (`Δ F = -curl f`). Counterexample: `Papers.arxiv_2502_08641.erratum_helmholtz_F_sign`; repaired in `Fourier.helmholtzDivFreePotential_def` (`TorusHelmholtzDecomp.lean`) and `laplacian2D_divFreePotential_eq_neg_berryCurvatureXY` (`OptimalWannier.lean`) by omitting the leading minus sign so both `eq:hhd` and `eq:poif`/`eq:divless` hold simultaneously.

## Supporting Reusable Library Modules (`PaperLib`)

Paper-independent analytical foundations added in `PaperLib/`:
- `PaperLib.Analysis.Fourier.PeriodicTrapezoidal`: 1D/2D analytic periodic trapezoidal rule and exponential convergence.
- `PaperLib.Analysis.Fourier.TorusHelmholtzHodge` & `PaperLib.Analysis.Fourier.TorusHelmholtzDecomp`: `Lattice2D` reciprocal duality, Fourier series on the 2-torus, Poisson solvability, and Helmholtz–Hodge decomposition.
- `PaperLib.Analysis.Matrix.KatoEigenprojector` & `PaperLib.Analysis.Matrix.KatoParallelTransport`: Hermitian simple-eigenvalue Kato projector, real-analyticity, Hellmann–Feynman derivative, and Kato parallel-transport ODE.
- `PaperLib.Analysis.ODE.ParametricAnalytic`, `PaperLib.Analysis.ODE.PfaffianSystem`, & `PaperLib.Analysis.ODE.PfaffianHolonomy`: real-analytic parametric linear ODEs, local Frobenius integrability of Pfaffian systems, and path-lifting/monodromy on simply connected domains.

Reused upstream: `PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour` and `TauCeti.Analysis.Convex.SimplyConnected`.
