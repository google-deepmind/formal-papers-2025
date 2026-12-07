# Structural properties of $2$-$C$-normal operators (`arXiv:2510.06883`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Messaoud Guesba, Ismail Lakehal, and Sid Ahmed Ould Ahmed Mahmoud,
*Structural properties of $2$-$C$-normal operators* (`arXiv:2510.06883`), carried out in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Source & Attribution

- **Title**: *Structural properties of 2-C-normal operators*
- **Author(s)**: Messaoud Guesba, Ismail Lakehal, Sid Ahmed Ould Ahmed Mahmoud
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2510.06883 (`arXiv:2510.06883v1`); arXiv math.FA (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, propositions, corollaries, remarks, and
concrete examples from `example.tex` (`arXiv:2510.06883`) in Lean
with standard Lean axioms. Background Hilbert-space machinery for bounded antilinear adjoints
(`ContinuousLinearMap.antilinearAdjoint`), antilinear normality (`IsAntilinearNormal`),
$C$-normality (`IsCNormal`), and $2$-normality (`IsTwoNormal`) is provided by the reusable modules
`PaperLib.Analysis.CNormal.Basic` and
`PaperLib.Analysis.ComplexSymmetric.AntilinearAdjoint`.

General Hilbert-space theorems are stated over arbitrary complete complex inner product spaces
(`NormedAddCommGroup H`, `InnerProductSpace ℂ H`, `CompleteSpace H`), omitting separability and
requiring `[Nontrivial H]` only in Proposition 2.21(ii) (`Pro1`), where nontriviality is
mathematically necessary. Verified statement discrepancies in Examples 2.3 and 2.4 are
documented, refuted, and repaired in [Formalization Notes](#formalization-notes).

## Module Overview

| Module | Contents | Source correspondence (`example.tex`) |
| :--- | :--- | :--- |
| [`../arxiv-2510.06883.lean`](Papers/arxiv_2510_06883/) | Top-level umbrella re-exporting all paper modules | All of `arXiv:2510.06883` |
| [`Basic.lean`](Papers/arxiv_2510_06883/Basic.lean) | `IsAntilinearTwoNormal`, `IsTwoCNormalWith`, `IsTwoCNormal`, normality of $(SC)^2$, adjoint characterization `TH1`, self-adjoint commutation with $CS^2C$ | Section 2, Definitions 2.1, 2.7, Remark 2.2, Propositions 2.6, 2.8, 2.11, Theorem 2.9 (`TH1`) |
| [`Structure.lean`](Papers/arxiv_2510_06883/Structure.lean) | Inverses (`TH2`), unitaries, unitary equivalence (`TH3` and powers), $2$-normality equivalence (`TH4`), `TH5`, `Pro1` | Section 2, Theorems 2.13, 2.15, 2.18, 2.20 (`TH2`–`TH5`), Proposition 2.21 (`Pro1`), Propositions 2.14, 2.16 |
| [`PolarSpectral.lean`](Papers/arxiv_2510_06883/PolarSpectral.lean) | Polar decomposition criteria, normality criterion (`TH6`), isometry/unitarity TFAE (`TH7`), $C$-conjugation stability (`TH8` and corollary), norm closedness, kernels (`TH9`), boundedness below | Section 2, Theorems 2.26, 2.27, 2.28, 2.31 (`TH6`–`TH9`), Propositions 2.22, 2.30, 2.32, 2.33, Remark 2.23, Corollary 2.29 |
| [`FiniteExamples.lean`](Papers/arxiv_2510_06883/FiniteExamples.lean) | Matrix examples and families on `EuclideanSpace ℂ (Fin n)`, Example 2.3 erratum counterexample and repair | Section 2, Examples 2.3, 2.12, Propositions 2.10, 2.17, Remark 2.19 |
| [`WeightedShiftExamples.lean`](Papers/arxiv_2510_06883/WeightedShiftExamples.lean) | Unilateral weighted shifts on `ℓ²(ℕ, ℂ)`, exact characterizations, Example 2.4 erratum counterexample and boundary repair | Section 2, Example 2.4 |
| [`MultiplierExamples.lean`](Papers/arxiv_2510_06883/MultiplierExamples.lean) | Multiplication operators on `Lp ℂ 2 μ` and `L²([0, 2π], ℂ)`, unitary transport | Section 2, Example 2.5, Proposition 2.24, Remark 2.25 |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2510_06883'
lake exe axioms --module 'Papers.arxiv_2510_06883'
```

## Formalization Notes

Source checked: `example.tex` (`arXiv:2510.06883`).

1. **Example 2.3 (`example.tex`, lines 221–240): $2 \times 2$ counterexample to $C$-normality**
   - *Source statement*: The paper states that
     $$S = \begin{pmatrix} 3 & 5 \\ 1 & 3 \end{pmatrix} \quad \text{on } \mathbb{C}^2$$
     with conjugation $C(z_1, z_2) = (\overline{z_2}, \overline{z_1})$ is $2$-$C$-normal without
     being $C$-normal.
   - *Discrepancy*: A direct calculation gives $S^* = \begin{pmatrix} 3 & 1 \\ 5 & 3 \end{pmatrix}$
     and $(C S^* C)(z_1, z_2) = (3 z_1 + 5 z_2, z_1 + 3 z_2) = S(z_1, z_2)$, so $S$ is in fact
     $C$-symmetric and therefore $C$-normal (as well as $2$-$C$-normal).
   - *Formal disproof*: `Papers.arxiv_2510_06883.isCSymmetric_flipConjTwo_exampleOneClaimedOp` and
     `Papers.arxiv_2510_06883.isCNormal_flipConjTwo_exampleOneClaimedOp` in
     `Papers/arxiv_2510_06883/FiniteExamples.lean`.
   - *Repaired separating witness*: Replacing $S$ with $\mathrm{diag}(1, 2)$ (`diagTwoOneTwoOp`)
     under the same flip conjugation yields a $2$-$C$-normal operator that fails $C$-normality
     (`Papers.arxiv_2510_06883.exists_twoCNormalWith_not_isCNormal_finTwo`).

2. **Example 2.4 (`example.tex`, lines 242–269): unilateral weighted shift criterion**
   - *Source statement*: For an orthonormal basis $(e_k)_{k \ge 1}$ with canonical conjugation
     $C(\sum_{k=1}^\infty \omega_k e_k) = \sum_{k=1}^\infty \overline{\omega_k} e_k$, the paper
     states that a bounded unilateral weighted shift $T e_k = \omega_k e_{k+1}$ ($k \ge 1$) satisfying
     $|\omega_{k_0}| \ne |\omega_{k_0 - 1}|$ for some $k_0$ and $|\omega_{k+1}| = |\omega_{k-1}|$
     for all $k \ge 2$ is $2$-$C$-normal while failing to be $C$-normal.
   - *Discrepancy*: By Theorem 2.9 and the boundary relation $T^* e_1 = 0$, evaluating
     $(C T T^* C T^* - T^* C T^* T C) e_2$ yields $-|\omega_2|^2 \overline{\omega_1} e_1$, which
     vanishes if and only if $\omega_1 = 0$ or $\omega_2 = 0$. In general, $T$ is $2$-$C$-normal
     with respect to $C$ if and only if $\omega_k = 0 \lor \omega_{k+1} = 0$ for all $k \ge 1$
     (equivalently, $\omega_1 = 0 \lor \omega_2 = 0$ together with $\omega_k = 0 \lor |\omega_{k+1}|
     = |\omega_{k-1}|$ for all $k \ge 2$; in the $0$-based `ℕ` indexing of
     `WeightedShiftExamples.lean`, `ω 0 = 0 ∨ ω 1 = 0` and
     `∀ m, ω (m + 1) = 0 ∨ ‖ω (m + 2)‖ = ‖ω m‖`). (In addition, line 263 of `example.tex` writes
     $(CT)^2$ where $(TC)^2$ appears in the definition of $2$-$C$-normality.) Consequently, the
     bounded alternating sequence $\omega = (1, 2, 1, 2, \dots)$ satisfies the paper's stated norm
     conditions yet fails $2$-$C$-normality for $C$.
   - *Formal disproof*:
     `Papers.arxiv_2510_06883.not_isTwoCNormalWith_l2CoordConj_weightedShift_altOneTwo`
     (together with `bddAbove_altOneTwoWeights`, `norm_altOneTwoWeights_one_ne_zero`, and
     `norm_altOneTwoWeights_add_two`) in `Papers/arxiv_2510_06883/WeightedShiftExamples.lean`.
   - *Repaired statement and witness*: Adding the boundary hypothesis $\omega_1 = 0 \lor \omega_2 = 0$
     (`ω 0 = 0 ∨ ω 1 = 0` in $0$-based indexing) restores $2$-$C$-normality
     (`Papers.arxiv_2510_06883.isTwoCNormalWith_l2CoordConj_weightedShift_of_boundary`), and the
     alternating sequence $\omega = (0, 1, 0, 1, \dots)$ (`altZeroOneWeights`) gives a separating
     example (`Papers.arxiv_2510_06883.isTwoCNormalWith_l2CoordConj_weightedShift_altZeroOne` and
     `Papers.arxiv_2510_06883.not_isCNormal_l2CoordConj_weightedShift_altZeroOne`).
