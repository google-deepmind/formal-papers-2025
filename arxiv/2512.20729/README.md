# Shifted Partial Derivative Polynomial Rank and Codimension (`arXiv:2512.20729`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Darren J. Edwards, *Shifted Partial Derivative Polynomial Rank and
Codimension* (`arXiv:2512.20729v1`), proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Shifted Partial Derivative Polynomial Rank and Codimension*
- **Author(s)**: Darren J. Edwards
- **Copyright**: Copyright © 2025 Darren J. Edwards (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.20729 (`arXiv:2512.20729v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: The Lean 4 formalization code is licensed under the Apache License, Version 2.0 (Apache-2.0) (https://www.apache.org/licenses/LICENSE-2.0).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theoretical definition, lemma, proposition, theorem, corollary, worked example, and
mathematical scope remark in Sections 3–12 of `main.tex` is
formalized inside `namespace Papers.arxiv_2512_20729`. Section 13 (*Computational sanity
checks*) reports empirical numerical benchmark tables rather than mathematical theorems and is not
formalized as Lean theorems.

## Module Structure

- `Papers/arxiv_2512_20729.lean` — Root re-export module for `Papers.arxiv_2512_20729`.
- `Papers/arxiv_2512_20729/Defs.lean` — Boolean-to-polynomial representations, unique multilinear
  reduction modulo the Boolean ideal `⟨xᵢ² - xᵢ⟩` (reusing
  `CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient`), squarefree mixed partial
  derivatives `∂_S`, ambient space `W_{κ,ℓ}(p)`, canonical basis `B_{κ,ℓ}`, SPDP generating family
  `G_{κ,ℓ}(p)`, SPDP space `V_{κ,ℓ}(p)`, explicit coefficient matrix `M_{κ,ℓ}(p)`, SPDP rank
  `Γ_{κ,ℓ}(p)`, SPDP codimension `codim_{κ,ℓ}(p)`, cumulative (`|S| ≤ κ`), unquotiented classical
  SPD (reusing `CslibFrontier.Foundations.Data.MvPolynomial.PartialDerivatives`), and blocked
  variants.
- `Papers/arxiv_2512_20729/Foundational.lean` — Submatrix monotonicity, blocked-rank monotonicity,
  parameter monotonicity in shift degree `ℓ` and cumulative derivative order `κ`, basis and
  variable-permutation invariance of SPDP rank and codimension (including the explicit coordinate
  identity `M = M' * Tᵀ`), the Boolean-ideal affine-invariance counterexample witness, dual
  codimension lower bound, and the Section 11 worked example `p(x₁, x₂, x₃) = x₁ x₂ + x₂ x₃`.
- `Papers/arxiv_2512_20729/LocalWidth.lean` — Local-width computation model, bounded-length local
  update words `WordLe`, interface-anonymous profile histograms (`ProfileHistogram`,
  `ExactProfileHistogram`), within-block Khatri–Rao permutation invariance (reusing
  `PaperLib.LinearAlgebra.Matrix.CrossApproximation`), constant local change budget and
  unconditional finite-monoid diameter bound, stars-and-bars profile compression and constant-type
  profile bounds, monomial/coordinate budget, and ordered `κ`-step transition counts.
- `Papers/arxiv_2512_20729/WidthToRank.lean` — Permutation-invariant symmetric tensor spaces
  (`symTensorSpace`, `blockSymTensorSpace`) with exact orbit-basis dimension
  `∏ σ, choose(h(σ) + d_σ - 1, d_σ - 1)`, profile-subspace dimension bound, vertical-stacking rank
  subadditivity, polynomial Width⇒Rank theorem (`poly_width_rank`), fixed-`ℓ` corollary
  (`poly_rank_fixed_ell`), profile-subspace compression upgrade (`upgrade_width_rank`), and an
  unconditional non-degenerate intended-domain joint-hypothesis witness
  (`localWidthDiagonalModel_nonvacuity`).
- `Papers/arxiv_2512_20729/CircuitAndPermanent.lean` — General arithmetic-circuit SPDP rank upper
  bound on `Cslib.Circuits.Circuit (arithSignature K) n 1` (proved unconditionally over all fields
  and characteristics via the formal gate-to-gate sensitivity algebra), logarithmic and constant
  parameter corollaries, and the `choose(n, ⌊n/2⌋)` high-order partial-derivative lower bound for
  the permanent (including equivalence with `Cslib.Circuits.Arithmetic.genericMatrix`).

## Upstream Declarations Reused

- `CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient`: `Cslib.BitString.boolIdeal`,
  `Cslib.BitString.restrictDegreeOneQuotientEquiv`, `Cslib.BitString.multilinearExtension`,
  `Cslib.BitString.bitPoint`, `Cslib.BitString.bitVal`,
  `Cslib.BitString.mem_boolIdeal_iff_forall_eval_bitPoint`.
- `CslibFrontier.Foundations.Data.MvPolynomial.PartialDerivatives`:
  `MvPolynomial.iteratedPDeriv`, `MvPolynomial.partialDerivatives`,
  `MvPolynomial.range_partialDerivatives`.
- `Cslib.Computability.Circuit.Basic`, `Cslib.Computability.Circuit.Program`,
  `Cslib.Computability.Circuit.Wire`, `CslibFrontier.Computability.Circuit.Arithmetic`,
  `CslibFrontier.Computability.Circuit.Arithmetic.VP`,
  `CslibFrontier.Computability.Circuit.Arithmetic.Determinant`:
  `Cslib.Circuits.Circuit`, `Cslib.Circuits.arithSignature`, `Cslib.Circuits.Circuit.polynomial`,
  `Cslib.Circuits.Arithmetic.genericMatrix`,
  `Cslib.Circuits.Arithmetic.genericMatrix_eq_map_rename`.
- `PaperLib.LinearAlgebra.Matrix.CrossApproximation`: `Matrix.khatriRao`, `Matrix.piKhatriRao`.
- `Mathlib`: `MvPolynomial.pderiv`, `MvPolynomial.restrictDegree`,
  `MvPolynomial.restrictTotalDegree`, `Matrix.permanent`, `Matrix.rank`, `Sym`,
  `Sym.card_sym_eq_choose`.

## Source-to-Lean Correspondence

All Lean declarations below live in `namespace Papers.arxiv_2512_20729`.

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Def. Boolean-to-poly rep (`def:spdp-boolean`, L191–197) | `IsPolyRep`, `IsMultilinearPoly`, `boolMultilinearRep`, `isPolyRep_boolMultilinearRep`, `isMultilinearPoly_boolMultilinearRep`, `existsUnique_multilinear_isPolyRep` | `Defs` |
| Rem. Non-multilinear reduction (`rem:non-multilinear`, L199–204) | `multilinearReduce`, `sub_multilinearReduce_mem_boolIdeal`, `multilinearReduce_eq_self` | `Defs` |
| Sec. 5.1 Ambient space, basis & dimension (`subsec:ambient-basis`, L354–380) | `ambientDeg`, `mlAmbientSpace`, `mlBasisIdx`, `mlAmbientBasis`, `spdpAmbientDim`, `spdpAmbientDim_eq_sum_choose` | `Defs` |
| Def. SPDP generating family (`def:spdp-generators`, L392–402) | `SPDPRowIdx`, `spdpGen`, `spdpGenFamily` | `Defs` |
| Def. SPDP space (`def:Vkl`, L404–410) | `spdpSpace`, `spdpSpace_le_ambient` | `Defs` |
| Def. SPDP matrix (`def:spdp-matrix`, L413–426) | `spdpMatrix`, `spdpMatrixInBasis`, `spdpMatrix_eq_inBasis` | `Defs` |
| Def. SPDP rank (`def:spdp-rank`, L434–441) | `spdpRank`, `spdpRank_eq_finrank_spdpSpace`, `stdSPDPSpace`, `stdSPDPRank`, `spdpRank_le_stdSPDPRank` | `Defs` |
| Def. SPDP codimension (`def:spdp-codim`, L443–450) | `spdpCodim`, `spdpRank_le_ambientDim`, `spdpRank_add_spdpCodim` | `Defs` |
| Sec. 5.6 Blocked SPDP variant (`subsec:blocked-spdp-compat`, L500–512) | `blockSupport`, `blockedSPDPMatrix`, `blockedSPDPRank` | `Defs` |
| Prop. Blocked rank monotonicity (`prop:blocked-rank-monotone`, L514–520) | `blocked_rank_monotone` | `Foundational` |
| Lem. Submatrix monotonicity (`lem:submatrix-monotonicity`, L536–543) | `submatrix_monotonicity` | `Foundational` |
| Prop. Parameter monotonicity (`prop:monotonicity-params`, L575–597) | `spdpRank_mono_shift`, `stdSPDPRank_mono_shift`, `cumSPDPRank_mono_deriv` | `Foundational` |
| Prop. Basis & perm invariance (`prop:basis-and-perm-invariance`, L667–683) | `spdpMatrix_eq_mul_toMatrix_transpose`, `spdpRank_basis_invariant`, `spdpCodim_basis_invariant`, `spdpRank_perm_invariant`, `spdpCodim_perm_invariant`, `stdSPDPRank_perm_invariant` | `Foundational` |
| Rem. Affine-map scope (`rem:affine-scope`, L776–781, L2001–2018) | `affine_not_preserve_boolIdeal` | `Foundational` |
| Defs. Local-width model & profiles (`subsec:model-defs`, `def:interface-anonymous-profile`, L822–922) | `LocalWidthComputation`, `LocalWidthComputation.width`, `WordLe`, `card_wordLe`, `ProfileHistogram`, `ExactProfileHistogram`, `windowProfile`, `windowExactProfile` | `LocalWidth` |
| Lem. Within-block perm invariance (`lem:block-perm-invariance`, L924–940) | `khatriRao_submatrix_right`, `piKhatriRao_submatrix_perm`, `block_perm_invariance` | `LocalWidth` |
| Lem. Constant local change budget (`lem:constant-local-change-budget`, L1041–1046) | `localTypeChanges`, `LocalNormalFormSystem`, `finite_monoid_word_bound`, `constant_local_change_budget` | `LocalWidth` |
| Lem. Profile compression (`lem:profile-compression-removes-kappa`, L1125–1151) | `card_exactProfileHistogram`, `profile_compression_removes_kappa` | `LocalWidth` |
| Cor. Polynomially many profiles (`cor:poly-many-profiles`, L1184–1189) | `card_profileHistogram`, `poly_many_profiles` | `LocalWidth` |
| Lem. Constant-type profile bound (`lem:constant-type-profile-bound`, L1195–1212) | `constant_type_profile_bound` | `LocalWidth` |
| Lem. Monomial/coordinate budget (`lem:monomial-coordinate-budget`, L1286–1292) | `monomial_coordinate_budget_exact`, `monomial_coordinate_budget` | `LocalWidth` |
| Lem. Counting `κ`-step profiles (`lem:counting-kappa-step-profiles`, L1386–1400) | `SingleStepUpdate`, `card_singleStepUpdate_le`, `counting_kappa_step_profiles`, `log_rpow_kappa_le_exp_log_loglog` | `LocalWidth` |
| Lem. Profile subspace dimension (`lem:profile-subspace-dim`, L1451–1460) | `symTensorSpace`, `blockSymTensorSpace`, `finrank_symTensorSpace`, `finrank_blockSymTensorSpace`, `profile_subspace_dim_exact`, `profile_subspace_dim` | `WidthToRank` |
| Thm. Width⇒Rank polynomial bound (`thm:poly-width-rank`, L1501–1511) | `LocalWidthDiagonalModel`, `rank_le_sum_finrank_of_row_mem`, `poly_width_rank_exact`, `poly_width_rank`, `localWidthDiagonalModel_nonvacuity` | `WidthToRank` |
| Cor. Fixed `ℓ`: polynomial rank (`cor:poly-rank-fixed-ell`, L1617–1625) | `poly_rank_fixed_ell` | `WidthToRank` |
| Cor. Codimension form (`cor:codim-template`, L1684–1690) | `codim_lower_bound_of_rank_upper_bound`, `codim_lower_bound_of_rank_upper_bound_int` | `Foundational` |
| Lem. Circuit upper bound (`lem:circuit-ub`, L1706–1712) | `finrank_partialDerivatives_circuit_le`, `stdSPDPRank_circuit_le`, `spdpRank_circuit_le`, `spdpRank_circuit_le_size_pow` | `CircuitAndPermanent` |
| Cor. Logarithmic parameters (`cor:circuit-log-params`, L1739–1745) | `circuit_log_params` | `CircuitAndPermanent` |
| Cor. Constant parameters (`cor:circuit-const-params`, L1753–1759) | `circuit_const_params` | `CircuitAndPermanent` |
| Lem. Permanent derivative rank (`lem:perm-high-order-der-rank`, L1775–1786) | `permPoly`, `permPoly_isMultilinear`, `linearIndependent_diag_setPDeriv_permPoly`, `perm_high_order_der_rank_general`, `perm_high_order_der_rank`, `stdSPDPRank_perm_ge`, `perm_genericMatrix_high_order_der_rank` | `CircuitAndPermanent` |
| Ex. Worked toy SPDP matrix (Sec. 11, L1917–1932) | `toyExamplePoly`, `toyExamplePoly_ambientDim`, `toyExamplePoly_spdpRank`, `toyExamplePoly_spdpCodim` | `Foundational` |
| Rem. Rank comparison (`rem:rank-comparison`, L1981–1992) | `blocked_rank_eq_of_trivial` | `Foundational` |
| Prop. Upgrade under subspace compression (`prop:upgrade-width-rank`, L2034–2053) | `upgrade_width_rank_exact`, `upgrade_width_rank` | `WidthToRank` |
