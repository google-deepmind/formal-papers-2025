# Zero-energy Edge States of Tight-Binding Models for Generalized Honeycomb-Structured Materials

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Borui Miao and Yi Zhu, *Zero-energy Edge States of Tight-Binding Models for
Generalized Honeycomb-Structured Materials* (`arXiv:2504.09565v2`).

## Source & Attribution

- **Title**: *Zero-energy Edge States of Tight-Binding Models for Generalized Honeycomb-Structured Materials*
- **Author(s)**: Borui Miao, Yi Zhu
- **Copyright**: Copyright © 2026 Borui Miao, Yi Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.09565 (`arXiv:2504.09565v2`); arXiv math.SP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all mathematical definitions, propositions, lemmas, remarks, and theorems
of `arXiv:2504.09565v2` (`Manuscript_rev2.tex`), including:
- **Section 2 (Problem Formulation):** the generalized honeycomb lattice, nearest-neighbor
  tight-binding Hamiltonians on $\ell^2(\mathbb{Z}^2; \mathbb{C}^6)$, Type I and Type II
  interface configurations, and the 1D Floquet–Bloch operators $\widehat{H}_{\mathrm{I}}(k)$ and
  $\widehat{H}_{\mathrm{II}}(k)$ on $\ell^2(\mathbb{Z}; \mathbb{C}^6)$.
- **Section 3 (Type I Interface):** intrinsic time-reversal and chiral symmetries, even
  multiplicity of the zero-energy eigenspace, asymptotic propagation-matrix analysis, exact
  existence criterion at $k = 0$ (matching condition, unique interface coupling $c^*_{\mathrm{I}}$,
  and the identical-bulk example), Weyl-sequence essential-gap isolation in $(-g_{\mathrm{ess}},
  g_{\mathrm{ess}})$, and non-tangential linear crossing $E_{\mathrm{I},\pm}(k) =
  \pm E^{(1)}_{\mathrm{I}} |k| + \mathcal{O}(k^2)$ near $k = 0$.
- **Section 4 (Type II Interface):** intrinsic symmetries, $v$-reduction and $3 \times 3$
  propagation-matrix matching, spectral analysis of $Q(b,\varepsilon,0)$, topological dichotomy at
  $k = 0$ (two-fold zero eigenvalue for $\delta_+ \delta_- < 0$ vs. $0 \notin
  \sigma(\widehat{H}_{\mathrm{II}}(0))$ for $\delta_+ \delta_- > 0$), explicit zero-mode sign
  structure, and non-tangential linear crossing $E_{\mathrm{II},\pm}(k) =
  \pm E^{(1)}_{\mathrm{II}} |k| + \mathcal{O}(k^2)$ near $k = 0$.
- **Appendix A (Bulk Properties):** bulk spectrum bandgap $\lambda_j(\mathbf{k}) \le -|\varepsilon|$
  ($j \le 3$) and $\lambda_l(\mathbf{k}) \ge |\varepsilon|$ ($l \ge 4$), explicit $\Gamma$-point
  eigenvalues $\lambda_1(\mathbf{0}) = -(3b + \varepsilon)$ and $\lambda_6(\mathbf{0}) = 3b +
  \varepsilon$, double Dirac cone $\pm \frac{b}{2} |\mathbf{k}| + \mathcal{O}(|\mathbf{k}|^2)$ at
  $\varepsilon = 0$, and band inversion of the $\Gamma$-point eigenvectors across $\varepsilon = 0$.

Section 5 (`Manuscript_rev2.tex:1486–1706`, *Numerical Illustration*) contains numerical spectral
and local-defect wave-packet dynamics plots only and no mathematical theorems.

## Modules

All declarations live in `namespace Papers.arxiv_2504_09565` and are re-exported through the
umbrella module `Papers/arxiv-2504.09565.lean`:

- `Papers/arxiv-2504.09565/Lattice.lean`: lattice vectors, generalized honeycomb lattice,
  nearest-neighbor structure, full 2D tight-binding Hamiltonian on `FullState`, and self-adjointness.
- `Papers/arxiv-2504.09565/InterfaceConfig.lean`: Type I and Type II coordinate equivalences,
  half-space domains, interior/boundary sites, and hopping coefficients.
- `Papers/arxiv-2504.09565/FloquetBloch.lean`: 1D Floquet–Bloch operators `hamI` and `hamII`,
  analyticity, first derivatives `hamIDeriv0` / `hamIIDeriv0`, and Floquet–Bloch reduction from the
  full 2D interface Hamiltonians.
- `Papers/arxiv-2504.09565/BulkGap.lean`: uniform sum-of-squares coercivity, bulk operator
  `bulkOp`, ascending eigenvalues `bulkEigenvaluesAsc`, bandgap bounds, and Appendix A Proposition 1
  (`approp:bulk_gap`).
- `Papers/arxiv-2504.09565/BulkDiracInversion.lean`: Appendix A Theorem (double Dirac cone at
  $\varepsilon = 0$) and Appendix A Proposition 2 ($\Gamma$-point band inversion and explicit
  printed eigenvectors).
- `Papers/arxiv-2504.09565/EdgeCoercivity.lean`: 1D tail coercivity and finite-core compactness
  proving Weyl-sequence exclusion and eigenvalue isolation in $(-g_{\mathrm{ess}}, g_{\mathrm{ess}})$
  for all $k \in \mathbb{R}$ (`rmk:spectral_isolation`), isolation of $0$ in
  $\sigma(\widehat{H}_{\mathrm{I}}(0))$ and $\sigma(\widehat{H}_{\mathrm{II}}(0))$, and Fredholm
  invertibility (`IsUnit`) from trivial kernel.
- `Papers/arxiv-2504.09565/SpectralSplitting.lean`: Kato–Rellich analytic reduction of an isolated
  two-fold zero eigenvalue of an analytic self-adjoint family via `HolomorphicProjection`.
- `Papers/arxiv-2504.09565/TypeISymmetry.lean`: Type I time-reversal `typeITimeRev`, chiral
  operator `edgeChiralV`, symmetry proposition `prop_typeISymmetry`, sublattice kernel decomposition,
  and $2 \times 2$ propagation matrix `propMatI`.
- `Papers/arxiv-2504.09565/TypeIAsymptotics.lean`: decoupled zero-mode equations, `prop:TwoFold`
  (`even_finrank_ker_hamI`), `lem:PropagationMat`, and `thm:PropagationMat` (`propMatI_eigenvalues`).
- `Papers/arxiv-2504.09565/TypeIZeroStates.lean`: `thm:ZeroEigenvalueI`, `lem:MatElementForm`,
  `thm:PMatrixEigV`, `thm:MatchingZero`, unique $c^*_{\mathrm{I}}$, identical-bulk example
  (`rmk:TypeI`), and real orthonormal zero-mode basis.
- `Papers/arxiv-2504.09565/TypeICrossing.lean`: Section 3.4 product-sign proof, off-diagonal
  velocity matrix element, `thm:CrossingCurveI`, and non-vacuity witness.
- `Papers/arxiv-2504.09565/TypeIISymmetry.lean`: Type II time-reversal `typeIITimeRev`, chiral
  operator `edgeSiteChiralV`, symmetry proposition `prop_typeIISymmetry`, and interface flip
  symmetry `unitaryFlipII`.
- `Papers/arxiv-2504.09565/TypeIIReduction.lean`: sublattice kernel splitting, $v$-reduction,
  $3 \times 3$ propagation matrices `qMat`, `qMatA`, `qMatB`, and singularity at $k = -\pi$.
- `Papers/arxiv-2504.09565/TypeIIMatching.lean`: $\chi/\xi$ sequences, reconstruction maps, and
  `thm:ZeroEigenvalueII` (`thm_ZeroEigenvalueII_A`, `thm_ZeroEigenvalueII_B`).
- `Papers/arxiv-2504.09565/TypeIIEigenvalues.lean`: `lem:PropMatEigII`, basis expansion, interface
  product matrices, and $\ell^2$-summability characterizations at $k = 0$.
- `Papers/arxiv-2504.09565/TypeIIZeroStates.lean`: canonical zero states for $\delta_+ \delta_- < 0$
  and `thm:ZeroEigenvalueExistenceII` parts (i) and (ii).
- `Papers/arxiv-2504.09565/TypeIICrossing.lean`: repaired `lem:EigenvecFormII` (both sign cases +
  counterexample), `thm:CrossingCurveII`, and non-vacuity witness.

## Statement Mapping

| Paper Reference (`Manuscript_rev2.tex`, `arXiv:2504.09565v2`) | Lean Declaration (`Papers.arxiv_2504_09565.*`) |
|---|---|
| Section 2.1–2.2: Lattice & full Hamiltonian (`L158–241`) | `fullHamiltonian`, `isSelfAdjoint_fullHamiltonian` (`Lattice.lean`) |
| Section 2.3: Type I/II configs & Floquet–Bloch (`L244–382`) | `hamI`, `hamII`, `fullHamiltonian_typeI_floquet`, `fullHamiltonian_typeII_floquet` (`InterfaceConfig.lean`, `FloquetBloch.lean`) |
| Section 3 Proposition (`L420–428`): Type I symmetries | `prop_typeISymmetry`, `hamI_eigen_typeITimeRev`, `hamI_eigen_edgeChiralV` (`TypeISymmetry.lean`) |
| Section 3 Proposition `prop:TwoFold` (`L435–437`) | `even_finrank_ker_hamI` (`TypeIAsymptotics.lean`) |
| Section 3 Lemma `lem:PropagationMat` (`L494–553`) | `decoupled_step_*`, `decoupled_back_step_*`, `decoupled_prop_pos`, `decoupled_prop_neg` (`TypeIAsymptotics.lean`) |
| Section 3 Theorem `thm:PropagationMat` (`L555–560`) | `propMatI_eigenvalues`, `propMatI_l2_decay_iff` (`TypeIAsymptotics.lean`) |
| Section 3 Theorem `thm:ZeroEigenvalueI` (`L649–670`) | `thm_ZeroEigenvalueI` (`TypeIZeroStates.lean`) |
| Section 3 Lemma `lem:MatElementForm` (`L674–682`) | `lem_MatElementForm` (`TypeIZeroStates.lean`) |
| Section 3 Theorem `thm:PMatrixEigV` (`L684–698`) | `thm_PMatrixEigV` (`TypeIZeroStates.lean`) |
| Section 3 Theorem `thm:MatchingZero` (`L744–750`) | `thm_MatchingZero`, `existsUnique_cStarI` (`TypeIZeroStates.lean`) |
| Section 3 Remark `rmk:TypeI` (`L751–757`): Identical-bulk example | `rmk_TypeI_identical_bulks_example` (`TypeIZeroStates.lean`) |
| Section 3 Remark `rmk:spectral_isolation` (`L770–814`, `L1276–1278`) | `no_weyl_sequence_in_bulk_gap_hamI`, `no_distinct_eigenvalues_tendsto_in_bulk_gap_hamI`, `exists_pos_ball_inter_spectrum_subset_hamI_of_lt_gap`, `infDist_zero_spectrum_hamI_zero_pos` (and `_hamII` analogues) (`EdgeCoercivity.lean`) |
| Section 3 Theorem `thm:CrossingCurveI` (`L817–823`) | `thm_CrossingCurveI`, `thm_CrossingCurveI_of_basis`, `thm_CrossingCurveI_witness` (`TypeICrossing.lean`) |
| Section 4 Proposition (`L988–996`): Type II symmetries | `prop_typeIISymmetry`, `hamII_eigen_typeIITimeRev`, `hamII_eigen_siteChiralV` (`TypeIISymmetry.lean`) |
| Section 4 Theorem `thm:ZeroEigenvalueII` (`L1105–1152`) | `thm_ZeroEigenvalueII_A`, `thm_ZeroEigenvalueII_B` (`TypeIIMatching.lean`); endpoint counterexample `not_isUnit_qMat_neg_pi` (`TypeIIReduction.lean`) |
| Section 4 Lemma `lem:PropMatEigII` (`L1157–1183`) | `lem_PropMatEigII`, `lem_PropMatEigII_eps_zero` (`TypeIIEigenvalues.lean`) |
| Section 4 Theorem `thm:ZeroEigenvalueExistenceII` (`L1188–1194`) | `thm_ZeroEigenvalueExistenceII_part1`, `thm_ZeroEigenvalueExistenceII_part2` (`TypeIIZeroStates.lean`) |
| Section 4 Theorem `thm:CrossingCurveII` (`L1279–1285`) | `thm_CrossingCurveII`, `thm_CrossingCurveII_witness` (`TypeIICrossing.lean`) |
| Section 4 Lemma `lem:EigenvecFormII` (`L1287–1293`) | `lem_EigenvecFormII_pos_neg`, `lem_EigenvecFormII_neg_pos`, `lem_EigenvecFormII_neg_pos_counterexample` (`TypeIICrossing.lean`) |
| Appendix A Proposition 1 `approp:bulk_gap` (`L1732–1737`) | `bulkEigenvaluesAsc_le_neg_abs`, `abs_le_bulkEigenvaluesAsc`, `bulkEigenvaluesAsc_zero_eq` (`BulkGap.lean`) |
| Appendix A Theorem (`L1739–1747`): Double Dirac cone | `bulk_double_dirac_cone`, `bulk_double_dirac_cone_at_half` (`BulkDiracInversion.lean`) |
| Appendix A Proposition 2 (`L1769–1784`): Band inversion | `bulkOp_zero_band_inversion`, `bulkOp_zero_printed_eigenvectors` (`BulkDiracInversion.lean`) |

## Formalization Notes

Two boundary/orientation issues occur in `Manuscript_rev2.tex` (`arXiv:2504.09565v2`). For each
item below, we formalize both a concrete counterexample to the printed wording and the
mathematically intended sharp statement (and prove all downstream results):

1. **Brillouin-zone endpoint $k = -\pi$ in `thm:ZeroEigenvalueII` (Section 4.1,
   `Manuscript_rev2.tex:1045, 1070, 1073, 1096, 1105–1152`, `arXiv:2504.09565v2`):** The inverse
   propagation recurrence for the $A$-sublattice sequence uses $Q(b,\varepsilon,k)^{-1}$ and
   $Q_{A,n}(k)^{-1}$ for $k \in [-\pi, \pi)$, but $\det Q(b,\varepsilon,k) = -2\cos(k/2)$ vanishes
   at the endpoint $k = -\pi \in [-\pi, \pi)$, where $Q(b,\varepsilon,-\pi)$ is singular
   (`not_isUnit_qMat_neg_pi` in `TypeIIReduction.lean`). Requiring $\cos(k/2) \ne 0$ (which holds
   on $(-\pi, \pi)$ via `cos_half_ne_zero_of_mem_Ioo`, and in particular at $k = 0$) yields the
   sharp equivalence `thm_ZeroEigenvalueII_A` (`TypeIIMatching.lean`).
2. **Sublattice orientation in `lem:EigenvecFormII` (Section 4.3, `Manuscript_rev2.tex:1287–1293`,
   `arXiv:2504.09565v2`):** The lemma states that for all $\delta_+\delta_- < 0$, the zero-energy
   eigenvectors take the form $\mathbf{w}^A = \{(0,0,0,\mathrm{i}x_n,0,-\mathrm{i}x_n)^T\}$
   ($x_n > 0$) and $\mathbf{w}^B = \{(y_n,z_n,y_n,0,0,0)^T\}$ ($y_n < 0$). As shown in the paper's
   proof, this sublattice assignment holds when $\delta_+ > 0, \delta_- < 0$
   (`lem_EigenvecFormII_pos_neg`), whereas when $\delta_+ < 0, \delta_- > 0$ the interface flip
   symmetry `unitaryFlipII` swaps the two patterns so that $\mathbf{w}^A \in \ker_{\mathrm{II},A}(0)$
   (supported on sites $4,5,6$) takes the form $(0, 0, 0, y'_n, z'_n, y'_n)^T$ with $y'_n < 0$ and
   $\mathbf{w}^B \in \ker_{\mathrm{II},B}(0)$ (supported on sites $1,2,3$) takes
   $(-\mathrm{i}x'_n, 0, \mathrm{i}x'_n, 0, 0, 0)^T$ with $x'_n > 0$ (`lem_EigenvecFormII_neg_pos`).
   In particular, at $b_\pm = 60, \delta_+ = -30, \delta_- = 30, c = 50$, every nonzero
   $\mathbf{w}^A \in \ker_{\mathrm{II},A}(0)$ satisfies $w^A_{5,-1} \ne 0$
   (`lem_EigenvecFormII_neg_pos_counterexample`). We also note that in the crossing calculation
   (`Manuscript_rev2.tex:1464–1465`, `L1479`), the text writes the unphased expression
   $\sum_{n \in \mathbb{Z}} \mathrm{i} c_{n-1,\mathrm{II}} y_{n-1} x_n$, antisymmetric
   off-diagonal relation, and eigenvalues $\pm\mathrm{i}(\mathbf{w}^A, \widehat{H}_{\mathrm{II}}^{(1)}\mathbf{w}^B)$
   (omitting complex conjugation on $\mathrm{i}$ in $\mathbf{w}^A$); the true Hermitian inner
   product is strictly negative real (`inner_wA_hamIIDeriv0_wB_re_neg`, hence nonzero in
   `inner_wA_hamIIDeriv0_wB_ne_zero`), $(\mathbf{w}^B, \widehat{H}_{\mathrm{II}}^{(1)}\mathbf{w}^A)
   = (\mathbf{w}^A, \widehat{H}_{\mathrm{II}}^{(1)}\mathbf{w}^B)$, the eigenvalues of
   $\mathbf{M}_{0,\mathrm{II}}$ are $\pm|(\mathbf{w}^A, \widehat{H}_{\mathrm{II}}^{(1)}\mathbf{w}^B)|$,
   and the crossing curve theorem `thm_CrossingCurveII` holds for all $\delta_+\delta_- < 0$.
