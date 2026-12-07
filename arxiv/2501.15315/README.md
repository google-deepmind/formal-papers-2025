# Lipschitz Conditions on Bounded Harmonic Functions on the Upper Half-Space (`arXiv:2501.15315v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, unconditional Lean 4 formalization of **Marijan Marković**,
*"Lipschitz conditions on bounded harmonic functions on the upper half-space"* (`arXiv:2501.15315v1`).

## Source & Attribution

- **Title**: *Lipschitz conditions on bounded harmonic functions on the upper half-space*
- **Author**: Marijan Marković
- **Copyright**: Copyright © 2025 Marijan Marković, retained under the Creative Commons Attribution
  4.0 International license
- **Source**: https://arxiv.org/abs/2501.15315v1 (`arXiv:2501.15315v1`; published in *Illinois Journal
  of Mathematics* **68** (2024), 741–754)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code at
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as
  set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2501.15315.lean` and
  `Papers/arxiv-2501.15315/*.lean` together with `README.md` constitute an
  AI-generated formalization adapted from the source preprint by translating its mathematical
  definitions, statements, and proofs into Lean 4. No endorsement by or affiliation with the
  original author or copyright holders is implied.

## Scope & Verification Summary

Every formalizable definition, proposition, lemma, remark, and theorem of `arXiv:2501.15315v1` —
including the cited harmonic-analysis results of Pavlović (unit-ball modulus Hölder equivalences),
Liu (sharp unit-ball Khavinson gradient estimate), Kresin–Maz'ya (half-space Khavinson gradient
estimate), and Axler–Bourdon–Ramey (harmonic Schwarz lemma at the origin) — is proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s and zero custom or external pillar axioms.

Vector-valued bounded harmonic functions in Theorem 1.5 are formalized at full
normed-space generality (`{F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]`, without finite
dimensionality assumptions on the target space `F`) via Hahn–Banach scalarization. Non-constant
intended-domain witnesses (`shiftedPoissonWitness` on the upper half-space and
`unitBallCoordWitness` on the unit ball) verify joint satisfiability of all main theorem hypotheses.

## Module Structure & Source Correspondence

All modules are re-exported by the top-level umbrella `Papers/arxiv-2501.15315.lean`:

| Module | Mathematical Contents & Source Correspondence (`arXiv:2501.15315v1`) |
|:--- |:--- |
| `Papers/arxiv_2501_15315/Defs.lean` | Euclidean half-space coordinates `(x', xₙ)` (`upperHalfSpace`, `closedUpperHalfSpace`, `halfSpacePoint`, `halfSpaceSplitEquiv`, `boundaryHyperplaneEquiv`), Hölder class `MemHolderClass` (`Λ^α(E)`), quantity equivalence `AreEquivalentQuantities`, half-space Hölder seminorms `halfSpaceHolderSeminorm1`–`halfSpaceHolderSeminorm4`, sharp gradient constants (`harmonicSchwarzConst`, `khavinsonHalfSpaceConst`, `liuGradientFactor`), and the two-sided Gautschi inequality (`gautschi_inequality`, `harmonicSchwarzConst_le_sqrt`; Section 1 & Section 2, Remark 2.5). |
| `Papers/arxiv_2501_15315/SchwarzInterior.lean` | Harmonic Schwarz lemma at the origin (Proposition 2.3), interior gradient and directional-derivative bounds on proper open domains `D ≠ ℝⁿ` (Lemma 2.4), vertical-to-full gradient decay on `ℝⁿ₊` (Lemma 2.6), and Gehring–Martio gradient-to-Hölder regularity with continuous extension to `closure(ℝⁿ₊)` (Lemma 2.7). |
| `Papers/arxiv_2501_15315/KhavinsonBall.lean` | Liu's sharp unit-ball Khavinson directional, radial, and gradient estimates (`liu_unitBall_directional_estimate`, `liu_unitBall_radial_estimate`, `liu_unitBall_gradient_estimate`; Section 2, Proposition 2.2). |
| `Papers/arxiv_2501_15315/KhavinsonHalfSpace.lean` | 1D bounded harmonic constancy on `ℝ¹₊`, boundary radial limit of `liuGradientFactor`, sharp surface-area Kresin–Maz'ya half-space bounds, and Proposition 2.1 (`kresin_mazya_halfSpace_estimates`). |
| `Papers/arxiv_2501_15315/PavlovicBallPoisson.lean` | Boundary radial-limit extensions `(B1) → (B2)` and `(B1) → (B3)`, 1D unit-interval harmonic shortcut, modulus-to-signed Hölder lifting on `𝕊ⁿ⁻¹`, and ball Poisson integral radial Hölder bound `(B2) → (B3)` (Section 1, Proposition 1.1). |
| `Papers/arxiv_2501_15315/PavlovicBall.lean` | Radial modulus lifting, harmonicity of the Euler derivative `x ↦ Df(x)(x)`, exponential radial Taylor bootstrap, radial ODE gradient bound, unit-ball Gehring–Martio estimate `(B3) → (B1)`, full Pavlović equivalence `pavlovic_unitBall_holder_equivalences` (Section 1, Proposition 1.1), and non-constant witness `unitBallCoordWitness`. |
| `Papers/arxiv_2501_15315/BoundaryHolder.lean` | Half-space Poisson integral representation via Schwarz odd reflection and Liouville uniqueness (`eq_halfSpacePoissonIntegral_of_harmonicOnNhd`), vertical differentiation under the integral sign, Japanese-bracket radial moment bounds, and Theorem 1.3 (`holder_estimates_of_boundary_holder`). |
| `Papers/arxiv_2501_15315/VerticalHolder.lean` | One-sided vertical Hölder Taylor bootstrap and Theorem 1.4 (`holder_estimates_of_vertical_holder`), boundary and vertical modulus-to-signed lifting, Abstract theorem (`holder_upperHalfSpace_of_vertical_modulus_holder`), and non-constant witness `shiftedPoissonWitness` (`joint_nonvacuity_shiftedPoissonWitness`). |
| `Papers/arxiv_2501_15315/MainEquivalences.lean` | Three-way modulus Hölder equivalence `(H1) ↔ (H2) ↔ (H3)` on `ℝⁿ₊` (Theorem 1.2, `halfSpace_modulus_holder_equivalences`) and equivalence of vector-valued Hölder seminorms `‖U‖₁`, `‖U‖₂`, `‖U‖₃`, `‖U‖₄` on `boundedHarmonicHalfSpaceClass n F` (Theorem 1.5, `areEquivalentQuantities_halfSpaceHolderSeminorms`). |

## Formalization Notes

- **Explicit dimension preconditions (`2 ≤ n`)**: Theorem 1.3 (`holder_estimates_of_boundary_holder`) and Proposition 2.2 (`liu_unitBall_gradient_estimate`) explicitly state the paper's implicit `2 ≤ n` assumption (ensuring a nontrivial boundary hyperplane `ℝⁿ⁻¹` in Theorem 1.3 and convergence of the integral defining `liuGradientFactor` in Proposition 2.2).
- **Regularized supremum in Theorem 1.4**: `abs_vertical_deriv_le_harmonicSchwarzConst_of_vertical_holder` uses a `δ`-regularized supremum (`δ → 0+`) with a second-order vertical Taylor bootstrap, avoiding boundary-shift ambiguities.
- **Three-segment path in Lemma 2.7**: `abs_sub_le_of_norm_gradient_le_upperHalfSpace` proves the Gehring–Martio `α`-Hölder bound using a three-segment vertical–horizontal–vertical path in `upperHalfSpace n`.
