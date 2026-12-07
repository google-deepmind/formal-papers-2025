# Weak Separability and Partial Fermi Isospectrality of Discrete Periodic Schrödinger Operators (`arXiv:2511.03940v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Jifeng Chu, Kang Lyu, and Chuan-Fu
Yang, *Weak separability and partial Fermi isospectrality of discrete periodic Schrödinger
operators* (`arXiv:2511.03940v1`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with the extracted root-of-unity determinant library in
`PaperLib.RingTheory.RootsOfUnity.CoprimeDeterminant`.

## Formalization Notes

All theorem and lemma references below refer to the compiled LaTeX source
`cly-Fermi-final.tex` (`arXiv:2511.03940v1`).

### 1. Lemma 3.1 (lines 279–287): Unitary Equivalence Off the Unit Torus

- **Compiled claim**: Lemma 3.1 states without hypothesis on
  `z = (z_1, ..., z_d) \in \mathbb{C}^d` that the rescaled Floquet matrix
  `\tilde{\mathcal{D}}_V(z)` is unitarily equivalent to `A_z + B_V`.
- **Note**:
  1. When any coordinate satisfies `z_j = 0`, `A_z` is undefined because `(\rho^j_{n_j} z_j)^{-1}`
     divides by zero.
  2. When all coordinates satisfy `z_j \neq 0` but `|z_j| \neq 1` for at least one `j`, the discrete
     Floquet transform `P_z` is invertible rather than unitary, so `\tilde{\mathcal{D}}_V(z)` is
     in general *similar* to `A_z + B_V` rather than *unitarily equivalent* to `A_z + B_V`. In
     particular, their Frobenius norms can differ strictly.
- **Formalized counterexample**: In `Papers/arxiv-2511.03940/Errata.lean`,
  `Papers.arxiv_2511_03940.not_unitarily_equivalent_rescaledFloquetMatrix_off_unit_torus` and
  `Papers.arxiv_2511_03940.not_unitarily_equivalent_rescaledFloquetMatrix_explicit` prove under all
  standing periodicity assumptions (`d = 1`, `q = (2)`, `V = 0`, `z = (2)` with `z_0 \neq 0` and
  `\|z_0\| = 2 \neq 1`) that `\tilde{\mathcal{D}}_0(2)` has squared Frobenius norm `425/16`
  whereas `A_2 + B_0 = \mathrm{diag}(5/2, -5/2)` has squared Frobenius norm `25/2`, so no unitary
  matrix `U` satisfies `U^* \tilde{\mathcal{D}}_0(2) U = A_2 + B_0`.
- **Formalized sharp versions**: `Papers.arxiv_2511_03940.lemunitary_unitary_on_torus` proves
  unitary equivalence on the unit torus `\|z_j\| = 1`, and
  `Papers.arxiv_2511_03940.lemunitary_similar_and_det_on_nonzero` proves similarity via `P_z` and
  the characteristic polynomial identity `\det(\tilde{\mathcal{D}}_V(z) - \lambda I) = \det(A_z +
  B_V - \lambda I)` across `(ℂˣ)^d`, which is all that subsequent sections use.

## Source & Attribution

- **Title**: *Weak separability and partial Fermi isospectrality of discrete periodic Schrödinger operators*
- **Author(s)**: Jifeng Chu, Kang Lyu, Chuan-Fu Yang
- **Copyright**: Copyright © 2025 Jifeng Chu, Kang Lyu, Chuan-Fu Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03940 (`arXiv:2511.03940v1`); arXiv math.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, propositions, lemmas, theorems, and corollaries compiled in
  `cly-Fermi-final.tex` (`arXiv:2511.03940v1`) are formalized under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.
- For Lemma 3.1, unitary equivalence holds on the unit torus `|z_j| = 1`, while
  similarity and the characteristic polynomial identity hold across all `(ℂˣ)^d` (`z_j ≠ 0`). See
  `## Formalization Notes` for a counterexample showing unitary equivalence can fail when
  `|z_j| ≠ 1`.

## Module Map

- `PaperLib/RingTheory/RootsOfUnity/CoprimeDeterminant.lean`: three-row unit-determinant
  classification for roots of unity of pairwise coprime positive orders (Lemma 3.3,
  W. Liu, *Comm. Pure Appl. Math.* 77 (2024)) and cofactor hyperplane separation, proved under
  standard Lean axioms.
- `Papers/arxiv-2511.03940/Defs.lean`: period lattices, fundamental domains, discrete Fourier
  transform and inversion, `(s, t)`-separability, `(d₁, ..., d_{r-1}) ⊕ dᵣ`-separability,
  `(d₁, ..., dᵣ)`-separability (Lemma 2.1, Theorem 2.1, Theorem 2.2), Floquet-Bloch matrices,
  discrete Floquet transform, and partial/generalized Fermi and Floquet isospectrality
  (Definition 3.1).
- `Papers/arxiv-2511.03940/Errata.lean`: Frobenius norm counterexample showing Lemma 3.1's unitary
  equivalence fails off the unit torus (`d = 1`, `q = (2)`, `V = 0`, `z = (2)`), plus the sharp
  unit-torus and `(ℂˣ)^d` similarity/determinant forms.
- `Papers/arxiv-2511.03940/FourierSquareIdentity.lean`: analytic continuation from real
  quasi-momenta to `(ℂˣ)^S`, equal shifted cell averages (Theorem 3.1), and
  the polynomial/rational Fourier-square identity (Lemma 3.2, eq. (3.5)).
- `Papers/arxiv-2511.03940/PartialFermiSeparability.lean`: transfer of `(s, t)`-separability
  (Theorem 3.2), `(d₁, ..., dᵣ)`-separability (Theorem 3.3),
  `(d₁, ..., d_{r-1}) ⊕ dᵣ`-separability (Theorem 3.4), and complete separability
  (Corollary 3.1), with an explicit non-vacuity witness.
- `Papers/arxiv-2511.03940/Ambarzumian.lean`: Ambarzumian-type rigidity (Theorem 3.6), zero-potential
  corollary (Corollary 3.2), and Part I of Liu's Fermi isospectrality theorem (Theorem 1.1 (I)).
- `Papers/arxiv-2511.03940/SubblockFloquet.lean`: asymptotic determinant extraction over `≥ 2` free
  directions and partial lattice-averaging transport preserving periodicity, zero cell average, and
  subblock Fourier coefficients.
- `Papers/arxiv-2511.03940/ComponentFloquet.lean`: component-wise Floquet isospectrality up to
  `Γᵣ`-periodic shifts (Theorem 3.5) and the `d - d_m ≥ 2` case of Part II
  of Liu's theorem (Theorem 1.1 (II)).
- `Papers/arxiv-2511.03940/BlockKroneckerSplit.lean`: `(d - 1, 1)` coordinate-split
  combinatorics, fundamental-domain product equivalence `splitOneDimFundDomEquiv`, periodicity and
  lattice-average splitting, and the Kronecker-sum decomposition of `floquetMatrix`.
- `Papers/arxiv-2511.03940/CoprimeRootsFactor.lean`: Gershgorin characteristic-polynomial root
  extraction, matrix similarity invariance, coprime root-of-unity polynomial cancellation, and
  asymptotic evaluation injectivity for `exp r + (exp r)⁻¹`.
- `Papers/arxiv-2511.03940/OneDimFloquetShift.lean`: exact 1D Floquet determinant shift identity
  for nonzero multipliers, extension of generalized Fermi isospectrality to `(ℂˣ)^d`, and
  coordinate-by-coordinate continuation from sequentially large Floquet multipliers.
- `Papers/arxiv-2511.03940/OneDimComplement.lean`: the `d - d_m = 1` (`(d - 1, 1)` two-block)
  branch of Part II of Liu's theorem (`component_floquetIsospectral_oneDim_complement`) and the
  unrestricted theorem `liu_cpam_part2` covering all blocks `m : Fin r` (Theorem 1.1 (II)).
- `Papers/arxiv-2511.03940.lean`: top-level umbrella re-exporting all modules of the paper.
