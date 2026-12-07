# Formalization of `arXiv:2512.09860v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Aaron Welters, *Effective Operators in the Theory of Composites: Hilbert Space Framework* (`arXiv:2512.09860v1`).

## Source & Attribution

- **Title**: *Effective Operators in the Theory of Composites: Hilbert Space Framework*
- **Author(s)**: Aaron Welters
- **Copyright**: Copyright © 2025 Aaron Welters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.09860 (`arXiv:2512.09860v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem in `Papers/arxiv-2512.09860/` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.

- **Compiled-source coverage**: Formalizes every definition, lemma, proposition, theorem, and corollary across Sections 2–3 of `AWeltersEffectiveOperatorsTheoryCompositesHilbertSpaceFramework.tex` (`arXiv:2512.09860v1`). Section 1 (Introduction) introduces motivating notation recovered in Sections 2–3, and Section 4 (Conclusion) contains prose discussion with no separate formal claims.
- **Concrete non-vacuity witnesses**: Explicit non-degenerate witnesses inhabit `(H1) \ (H2)`, the abstract Keller–Dykhne–Mendelson hypotheses, multiphase `Z(n)`-subspace collections, non-diagonal normalized positive semidefinite Bessmertnyĭ operator pencils, periodic Hodge conductivity operators, and 2-phase measurable partitions of the 2-torus.

## Formalization Notes

- **Thomson Minimization Principle — dual minimizer formula (`ThmClassicalThomMinPrin`, `AWeltersEffectiveOperatorsTheoryCompositesHilbertSpaceFramework.tex:304`, `arXiv:2512.09860v1`)**:
  - *Compiled statement discrepancy*: Corollary `ThmClassicalThomMinPrin` (`L297–315`) states that under hypothesis `(H2)` (`L^* = L ≥ 0` and `L` invertible), for each `J₀ ∈ U`, the unique minimizer in `J` of `(J₀ + J, L⁻¹ (J₀ + J))` is `J = -L₂₂⁻¹ L₂₀ J₀`.
  - *Mathematical explanation*: Applying the Dirichlet minimization principle (`ThmClassicalDiriMinPrin`, `L277–294`) to the dual $Z$-problem `(H, U, J, E, L⁻¹)` (`DefDualZProb`, `cor:FundThmOnDualityZProbs`) replaces `L` with `L⁻¹` and swaps blocks `1` and `2`, giving the unique minimizer `J = -[(L⁻¹)₂₂]⁻¹ (L⁻¹)₂₀ J₀`. Because of off-diagonal block coupling with `U` and `E`, `(L⁻¹)₂₂⁻¹ (L⁻¹)₂₀` differs from `L₂₂⁻¹ L₂₀` in general.
  - *Formal counterexample (`Papers.arxiv_2512_09860.thomson_literal_minimizer_counterexample`, standard Lean axioms)*: On `H = EuclideanSpace ℝ (Fin 3)` with standard coordinate triple `U = span {e₀}`, `E = span {e₁}`, `J = span {e₂}` and symmetric positive-definite operator `L = [[2, 0, 1], [0, 2, 1], [1, 1, 2]]` satisfying `(H2)`, taking `J₀ = e₀ ∈ U` yields literal dual energy `3/2` at `J_lit = -L₂₂⁻¹ L₂₀ J₀ = -(1/2) e₂` versus minimum dual energy `1/2` at `J_true = -[(L⁻¹)₂₂]⁻¹ (L⁻¹)₂₀ J₀ = +(1/2) e₂`, so `J_lit` fails to attain the minimum.
  - *Repaired theorem (`Papers.arxiv_2512_09860.thm_thomsonMinimizationPrinciple`)*: Proves the full Thomson minimization principle under `(H2)` with the corrected unique minimizer `J = -[(L⁻¹)₂₂]⁻¹ (L⁻¹)₂₀ J₀`, uniqueness of `(L_*)⁻¹`, and the two-sided bounds `0 ≤ [(L⁻¹)₀₀]⁻¹ ≤ L_* ≤ L₀₀`, together with all downstream results.

## Module Overview

- [`Papers.arxiv_2512_09860.ZProblemCore`](Papers/arxiv_2512_09860/ZProblemCore.lean): Orthogonal triple decompositions `H = U ⊕⊥ E ⊕⊥ J`, `3 × 3` block operators, $Z$-problems and effective operators (`DefZProbMain`), hypotheses `(H0)`–`(H2)` and `(LM)`, unique solvability and Schur complement representation (`ThmMainClassicalZProbEffOp`), dual $Z$-problems and duality (`DefDualZProb`, `cor:FundThmOnDualityZProbs`), and abstract Keller–Dykhne–Mendelson duality (`cor:AbstractKellerDykhneMendelsonDuality`).
- [`Papers.arxiv_2512_09860.VariationalPrinciples`](Papers/arxiv_2512_09860/VariationalPrinciples.lean): Loewner order antitonicity for operator inverses, Dirichlet minimization principle (`ThmClassicalDiriMinPrin`), counterexample and repaired Thomson minimization principle (`ThmClassicalThomMinPrin`), monotonicity and concavity of `L ↦ L_*` (`prop:EffOpMonotConvavity`), and abstract non-vacuity witnesses.
- [`Papers.arxiv_2512_09860.MultiphaseBessmertnyi`](Papers/arxiv_2512_09860/MultiphaseBessmertnyi.lean): Orthogonal `Z(n)`-subspace collections (`def:SubspCollMultiphasComposite`), rotated upper-half polyplane domain `D`, Bessmertnyĭ realization (`prop:EffOpBessRealization`), multiphase Keller–Dykhne–Mendelson duality (`cor:AbstractMultiPhaseKellerDykhneMendelsonDuality`), abstract Wiener bounds and monotonicity (`cor:AbstWienerBounds`), unitary range restriction (`lem:TUnitaryTransRestrV`), and Bessmertnyĭ Schur-complement characterization (`thm:BessNHPSDPCharViaEffOp`).
- [`Papers.arxiv_2512_09860.PeriodicHodge`](Papers/arxiv_2512_09860/PeriodicHodge.lean): Periodic square-integrable vector fields `[L^2_#(Ω)]^d` on `UnitAddTorus (Fin d)`, basis-free Parseval identity over `RCLike 𝕜`, weak curl-free and divergence-free subspaces, weak periodic potential characterization `E = ∇u`, periodic Hodge triple `periodicHodgeTriple`, and spatial averaging projection `Γ₀`.
- [`Papers.arxiv_2512_09860.PeriodicOperators`](Papers/arxiv_2512_09860/PeriodicOperators.lean): Multiplication operators from `L^∞_#(Ω)` and `[L^∞_#(Ω)]^{d×d}`, canonical identification `L(U) ≃ 𝕜^{d×d}`, effective conductivity tensor `σ_*`, and the cell-average constitutive relation `J₀ = ⟨L(E₀ + E)⟩ = L_* E₀`.
- [`Papers.arxiv_2512_09860.PeriodicConductivity`](Papers/arxiv_2512_09860/PeriodicConductivity.lean): Measurable `n`-phase periodic partitions `PeriodicPhasePartition`, phase projections `Λᵢ = L_{χᵢ}` and `periodicPhaseCollection`, 2D Keller–Dykhne–Mendelson duality for effective conductivity tensors, classical Wiener bounds and monotonicity (`WienerBdsOpVer`), and a concrete 2-phase 2-torus witness.
- [`Papers.arxiv_2512_09860`](Papers/arxiv_2512_09860/): Umbrella module importing all six modules.

## Verification

Build, lint, module-system, and axiom checks for `arXiv:2512.09860v1`:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2512_09860'
```
