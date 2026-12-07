# Algebraic Interpretation of Discrete Families of Matrix-Valued Orthogonal Polynomials

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Quentin Labriet, Lucia Morey, and Luc Vinet,
> *Algebraic interpretation of discrete families of matrix valued orthogonal polynomials*,
> `arXiv:2510.25948v2` (compiled source: `MVOP_algebrav4.tex`,
> lines 149–1149).

All declarations live in `namespace Papers.arxiv_2510_25948` and are re-exported by
`Papers/arxiv_2510_25948.lean`. Every theorem is proved in Lean under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or
postulates. **Important scope note:** while all sound definitions, theorems, block Vandermonde
results, and repaired identities across Sections 2–6.1 are formalized in full, certain compiled
claims in `arXiv:2510.25948v2` do not hold as stated—notably the §4.2 second $2 \times 2$
Krawtchouk block-tridiagonal actions for $P^2, H^2$, the §4.2 claim that $\theta_j$ satisfies the
Vandermonde condition, and the resulting §4.2 MVOP polynomiality, $k = 0$ three-term recurrence,
and difference equation (due to degree-$N+1$ alternant rows and an irreducible boundary corner
coupling $E_0 \neq 0$), as well as the countable-rank claim of Corollary 2.10 in §2.2—and are
formally disproved on canonical carriers (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Algebraic interpretation of discrete families of matrix valued orthogonal polynomials*
- **Author(s)**: Quentin Labriet, Lucia Morey, Luc Vinet
- **Copyright**: Copyright © 2026 Quentin Labriet, Lucia Morey, Luc Vinet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.25948 (`arXiv:2510.25948`, formalized from `arXiv:2510.25948v2`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every formal mathematical definition, sound lemma, proposition,
corollary, block Vandermonde theorem, weight-inequivalence proof, and valid discrete MVOP family
across **Sections 2–6.1** (`lines 184–1130`, including the §3 representation-transfer diagram at
`lines 368–370`, the §3 block Vandermonde theory at `lines 417–648`, and the §4.2 weight
inequivalence remark at `lines 859–861`) on canonical `Mathlib` (including
`Mathlib.RingTheory.Polynomial.Chebyshev`), `TauCeti` (`TauCeti.RingTheory.Morita.Matrix`,
`TauCeti.Analysis.Normed.Module.Dual.ClosedRangeCounterexample`,
`TauCeti.Probability.Distributions.NegativeBinomial.Basic`), and `PaperLib`
(`PaperLib.LinearAlgebra.Matrix.Diagonalizable`,
`PaperLib.Combinatorics.Krawtchouk.{Basic, Orthogonality}`) carriers:

- Where statements, indices, signs, inversion factors, or specializations in `arXiv:2510.25948v2`
  contain statement or typographical discrepancies, the formalization provides a compiling Lean
  counterexample on canonical mathematical objects and—where reparable—the repaired theorem
  (cataloged in [Formalization Notes](#formalization-notes)).
- Three purely informal prose remarks/literature pointers without standalone theorem statements
  remain informal discussion in the source:
  1. Section 3 Remarks (`lines 532–541`) sketching $q(P)$, $(2n+1)$-diagonal, and Karlin–McGregor
     generalizations;
  2. Section 6.1 Remark (`lines 1127–1130`) noting symbolic evidence and citing external literature
     (Tirao–Zurrián, Koelink–Román) for weight-matrix irreducibility;
  3. Section 7 Outlook (`lines 1135–1136`) on MVOP classification and generalized Leonard pairs.

## Section-to-Module Guide

### Section 2 — Hermitian $M_n(\mathbb{C})$-Modules and Free Bases
- `HermitianModule.lean` (§2.1, `lines 185–279`, plus §3 diagram `lines 368–370`):
  `MatrixInner`, `IsHermitianMatrixModule`, unitary Morita functors $G(V) = V^n$ and $F(M) = e_{00} M$
  over `TauCeti.RingTheory.Morita.Matrix`, round-trip identities, adjoint/self-adjoint/unitary
  preservation (`isMatAdjoint_iff_cornerOp`, `isMatSelfAdjoint_iff_isSymmetric_cornerOp`,
  `isMatUnitary_iff_cornerOp`), and representation-diagram functoriality (`moritaRep_diagram`,
  `moritaRep_unitary_diagram`, `cornerOp_comp`, `cornerOp_lieBracket`, `cornerOp_deformedBracket`).
- `FreeModule.lean` (§2.2, `lines 285–325`): $M_n(\mathbb{C})$-bases vs $\mathbb{C}$-bases
  (`moduleBasisToComplexBasis`, `complexBasisToModuleBasis`, `complexNatBasisToModuleBasis`),
  rank divisibility (`nonempty_finModuleBasis_iff_dvd_finrank`, Corollary 2.5),
  non-uniqueness by component permutation, and orthogonal/orthonormal frame characterizations
  (`isMatOrthogonal_and_diag_iff_orthogonal_components`,
  `exists_isMatOrthogonal_not_orthogonal_components`,
  `isMatOrthonormal_moduleBasisToComplexBasis_iff`).
- `SpectralTheorem.lean` (§2.2, `lines 326–358`): `IsMatEigenbasis`, Morita diagonalisability via
  `Matrix.IsDiagonalizable` (`isDiagonalisable_mapMatrixModule_iff`), finite-rank spectral theorem
  (`exists_isMatOrthonormal_eigenbasis_of_isMatSelfAdjoint_finite`), and countably infinite rank
  counterexample (`exists_countableRank_isMatSelfAdjoint_not_diagonalisable` on
  `Fin n → TauCeti.finiteSupportL2 ℂ`).

### Section 3 — General Construction for MVOPs
- `TridiagonalOperators.lean` (`lines 378–396`): finite-rank and countable-rank tridiagonal
  self-adjointness characterizations under `IsMatOrthonormal` (`isMatSelfAdjoint_of_tridiagonalFin`,
  `tridiagonalFin_of_isMatSelfAdjoint`, `isMatSelfAdjoint_of_tridiagonalNat`,
  `tridiagonalNat_of_isMatSelfAdjoint`) and orthogonal-only counterexample
  (`exists_isMatOrthogonal_tridiagonal_counterexample`).
- `GeneralMVOP.lean` (`lines 398–494`): `mvopPoly`, three-term recurrence, uniqueness, degree and
  invertible leading coefficient (`mvopPoly_recurrence`, `mvopPoly_unique`,
  `mvopPoly_natDegree_and_leadingCoeff`), finite/countable Parseval and MVOP orthogonality
  (`mvopPoly_orthogonality_fin`, `mvopPoly_orthogonality_nat`), repaired difference equation
  (`mvopPoly_diff_eq_of_dual_tridiag`, `mvopPoly_diff_eq_fin`), diagonal gauge covariance
  (`gauge_covariance_of_diagonal_change`, `gauge_orthogonality_repaired`), and weight-formula
  counterexample (`exists_gauge_inv_weight_counterexample`).
- `BlockPowerMVOP.lean` (`lines 496–549`): support bounds and corner entries for tridiagonal powers
  (`tridiagonal_pow_support_and_lower_corner`), block-$n$ operator actions on finite/countable
  bases (`action_pow_on_block_bases_fin`, `action_pow_on_block_bases_nat`), and weak-eigenvector
  transition recurrence (`matInner_pow_nat_recurrence`).
- `AlternantMVOP.lean` (`lines 550–648`): `alternantL`, `diagW`, `alternantR`, finite and countable
  alternant factorizations (`alternant_factorization_fin`, `alternant_factorization_nat`),
  general `spectralTheta` conjugation and MVOP evaluation (`spectralTheta_eq_alternantL_conj`,
  `spectralTheta_eq_alternantL_conj_nat`, `mvopPoly_eval_spectralTheta_eq_alternantR_mul_inv`),
  and $R_k$ orthogonality (`alternantR_orthogonality_fin`, `alternantR_orthogonality_nat`).
- `BlockVandermonde.lean` (`lines 417–648`): `blockVandermonde`, `SatisfiesBlockVandermonde`
  (Definition 3.2), distinctness and converse counterexample (`blockVandermonde_pairwise_ne`,
  `exists_pairwise_ne_not_blockVandermonde`), monic matrix polynomial interpolation
  (`monicMatrixPoly_interpolation`, Proposition 3.3), uniqueness from Vandermonde condition
  (`mvopPoly_unique_eval_of_blockVandermonde`, `mvopPoly_existsUnique_of_blockVandermonde`),
  alternant determinant and Vandermonde condition (`alternantL_det_of_poly`,
  `alternantL_isUnit_of_poly`, `alternant_blockVandermonde_isUnit`,
  `alternant_satisfiesBlockVandermonde`, `alternant_spectralTheta_blockVandermonde_isUnit`,
  `alternant_spectralTheta_satisfiesBlockVandermonde`, Proposition 3.11 items 1–2), and non-constancy of
  $R_0$ (`alternantR_zero_nonconstant_of_deg_one`, `line 648`).

### Section 4 — $\mathfrak{su}(2)$ and Matrix Krawtchouk Polynomials
- `KrawtchoukScalar.lean` (§4, `lines 658–695`): $\mathfrak{su}(2)$ unitary representation on
  $\mathbb{C}^{m+1}$ (`krawtchoukH`, `krawtchoukLPlus`, `krawtchoukLMinus`, `krawtchoukP`),
  scalar Krawtchouk overlaps (`scalarKrawtchoukPoly`), repaired eigenvalues/dual actions
  (`krawtchoukP_phi`, `krawtchoukH_phi`), and counterexamples (`krawtchoukP_phi_paper_counterexample`,
  `krawtchoukH_phi_unnegated_counterexample`).
- `KrawtchoukMatrix.lean` (§4.1, `lines 703–746`): general $n \times n$ Krawtchouk MVOPs,
  Vandermonde alternant determinant and invertibility from Proposition 3.11
  (`krawtchoukAlternantL_det`, `krawtchoukAlternantL_isUnit`),
  orthogonality (`krawtchoukMVOP_orthogonality`), repaired difference equation
  (`krawtchoukMVOP_diff_eq`), and counterexamples (`krawtchoukDiffEq_paper_uninverted_counterexample`,
  `krawtchoukDiffEq_paper_sign_counterexample`).
- `KrawtchoukMatrix2x2.lean` (§4.1, `lines 748–787`): explicit $2 \times 2$ expressions
  (`krawtchoukAlternantL_two_eq`, `krawtchoukAlternantL_two_inv_eq`, `krawtchoukWeightMat_two_eq`,
  `krawtchoukA_two_eq`, `krawtchoukB_two_eq`, `krawtchoukAlternantR_two_eq`,
  `krawtchoukMVOP_two_eval_eq`, `krawtchoukTheta_two_eq`, `krawtchoukTheta_two_eq_lambda_sq`).
- `KrawtchoukSecond2x2.lean` (§4.2, `lines 795–858`): split $2 \times 2$ construction, exact $P, H$
  actions with corner coupling (`krawtchoukSecondP_action`, `krawtchoukSecondH_action`), action
  counterexamples (`krawtchoukSecond_action_paper_counterexamples`), alternant determinant
  polynomial (`krawtchoukSecondDetPoly_eval`, `krawtchoukSecondL_singular_witness`,
  `krawtchoukSecondL_nonsingular_pi_div_two`), and orthogonality (`krawtchoukSecond_orthogonality`).
- `KrawtchoukWeightInequiv.lean` (§4.2, `lines 843–861`): counterexamples for $k = 0$ three-term
  recurrence, degree-1 polynomiality, and difference equation
  (`krawtchoukSecond_threeTerm_zero_counterexample`, `krawtchoukSecond_not_deg1_poly_counterexample`,
  `krawtchoukSecond_diffEq_counterexample`), plus weight inequivalence between §4.1 and §4.2
  (`krawtchouk_weights_inequivalent`).
- `FamilyVandermonde.lean` (§4.1, §4.2, §5, §6): block Vandermonde verification across Krawtchouk
  (`krawtchoukTheta_eq_alternantL_conj`, `krawtchoukTheta_satisfiesBlockVandermonde`), discrete
  Chebyshev (`soq3Theta_satisfiesBlockVandermonde`), and Meixner
  (`meixnerTheta_satisfiesBlockVandermonde`), plus §4.2 singular parameter finiteness
  (`krawtchoukSecondL_finite_singular_p`), top-level invertibility
  (`krawtchoukSecond_topBlockVandermonde_isUnit`), §4.2 Vandermonde condition refutation
  (`krawtchoukSecond_vandermonde_counterexample`), and $N = 2, a = \pi/2$ witness
  (`krawtchoukSecond_vandermonde_pi_div_two_holds`).

### Section 5 — $\mathfrak{so}_q(3)$ and Discrete Chebyshev MVOPs
- `QultrasphericalScalar.lean` (§5, `lines 870–918`): root-of-unity parameters ($\omega = \pi/N$,
  $\beta = (N - d)/2$), monic $q$-ultraspherical polynomials `qUltrasphericalPoly`, and
  trigonometric hypergeometric expansion (`qUltraspherical_trig_sum`).
- `QultrasphericalWeights.lean` (§5, `lines 898–918`): root vanishing (`qUltrasphericalPoly_eval_root`),
  discrete weights and norms (`soq3Weight`, `soq3Norm`), and $\beta = 1$ Chebyshev specialization via
  `Mathlib.RingTheory.Polynomial.Chebyshev` (`qUltrasphericalPoly_chebyshev_eq_U`,
  `soq3Rho_chebyshev`, `soq3Rho_chebyshev_counterexample`).
- `Soq3Representation.lean` (§5, `lines 870–890`): $\mathfrak{so}_q(3)$ cyclic $q$-commutator
  relations (`soq3_bracket_K0_K1`, `soq3_bracket_K1_K2`, repaired `soq3_bracket_K2_K0`, and
  `soq3_bracket_K0_K2_counterexample`).
- `Soq3Eigenbasis.lean` (§5, `lines 890–901`): eigenbasis `{|φ_j⟩}`, dual tridiagonal action of
  $K_0$, and $q$-ultraspherical overlaps (`soq3K1_apply_phi`, `soq3P_apply_phi`, `soq3K0_apply_phi`,
  `soq3_ket_inner_phi`).
- `DiscreteChebyshevMatrix.lean` (§5.1, `lines 919–1003`): general block-$n$ $q$-ultraspherical
  MVOPs (`soq3P_pow_action`, `soq3H_pow_action`, `det_soq3AlternantL`, `isUnit_soq3AlternantL`,
  `soq3Poly_recurrence`, `soq3Poly_orthogonality`, `soq3Poly_diff_eq`).
- `DiscreteChebyshev2x2.lean` (§5.1, `lines 919–1003`): explicit $2 \times 2$ blocks, boundary-aware
  $\beta = 1$ Chebyshev blocks (`soq3A_chebyshev_two_eq`, `soq3B_chebyshev_*_two_eq`), adjugated
  `L(j)⁻¹` (`soq3AlternantL_two_inv_eq`), and `soq3Poly_two_eval_eq`.
- `DiscreteChebyshevErrata.lean` (§5.1, `lines 919–1003`): compiling counterexamples for the
  printed §5.1 formulas (`soq3LambdaBlock_index_counterexample`, `soq3H_dual_tridiag_counterexample`,
  `soq3_chebyshev_AB_counterexample`, `soq3AlternantL_inv_counterexample`,
  `soq3Poly_orthogonality_range_counterexample`, `soq3Poly_diff_eq_counterexample`).

### Section 6 — $\mathfrak{su}(1,1)$ and Matrix Meixner Polynomials
- `MeixnerScalar.lean` (§6, `lines 1008–1044`): $\mathfrak{su}(1,1)$ discrete series on
  `TauCeti.finiteSupportL2 ℂ` / $\ell^2(\mathbb{N})$ (`meixnerH`, `meixnerLPlus`, `meixnerLMinus`,
  `meixnerP`), negative-binomial weight bridge (`meixnerWeight_mul_eq_negativeBinomialWeightReal`),
  generating-function and orthogonality identities (`hasSum_scalarMeixnerPoly_gen`,
  `hasSum_scalarMeixnerPoly_mul`), orthonormal Hilbert bases (`meixnerKetHilbertBasis`,
  `meixnerPhiHilbertBasis`), and overlap identities (`scalarMeixnerPoly_eq_inner_meixnerPhiVec`).
- `MeixnerMatrix.lean` (§6.1, `lines 1051–1130`): block-$n$ $\mathfrak{su}(1,1)$ actions,
  Vandermonde alternant invertibility (`det_meixnerAlternantL`, `isUnit_meixnerAlternantL`),
  recurrence, orthogonality, repaired difference equation (`meixnerPoly_orthogonality`,
  `meixnerPoly_diff_eq`), un-inverted difference-equation counterexample
  (`meixner_diff_eq_uninverted_counterexample`), and explicit $2 \times 2$ formulas.

## Verification

```bash
lake build
lake env .lake/build/bin/module-system Papers.arxiv_2510_25948
```

## Formalization Notes

All references below cite compiled line numbers and theorem/equation numbers in
`MVOP_algebrav4.tex` (`arXiv:2510.25948v2`, `lines 149–1149`). Every
discrepancy is accompanied by a compiling Lean counterexample on canonical mathematical objects and a
repaired theorem inside `namespace Papers.arxiv_2510_25948`. Note that `arXiv:2510.25948v2`
resolved the earlier §4.1 $2 \times 2$ spectral parameter discrepancy (`line 787` now defines
$\theta_j = L(j)\operatorname{diag}(\mu_{2j}^2, \mu_{2j+1}^2)L(j)^{-1}$), swapped the ordering of
the discrete Chebyshev (§5) and Meixner (§6) sections, and added the Section 3 block Vandermonde
development (`lines 417–648`) together with the Section 4.2 Vandermonde claim (`lines 841–843`).

### Section 2.2 — Free Modules

1. **Diagonalisability of self-adjoint operators in countably infinite rank**
   (Corollary 2.10, `MVOP_algebrav4.tex:352-354`, `arXiv:2510.25948v2`):
   - *Compiled statement*: States that on a free Hermitian $M_n(\mathbb{C})$-module $V^n$ of
     countable rank, every self-adjoint operator admits an orthonormal $M_n(\mathbb{C})$-eigenbasis.
   - *Discrepancy*: While valid in finite rank
     (`Papers.arxiv_2510_25948.exists_isMatOrthonormal_eigenbasis_of_isMatSelfAdjoint_finite`),
     self-adjoint operators on countably infinite rank inner product spaces need not admit any
     eigenvector or eigenbasis.
   - *Lean witness and repair* (`SpectralTheorem.lean`):
     `Papers.arxiv_2510_25948.exists_countableRank_isMatSelfAdjoint_not_diagonalisable` exhibits,
     for every $n \ge 1$, the countable-rank free Hermitian module
     `Fin n → TauCeti.finiteSupportL2 ℂ` with orthonormal basis
     `complexNatBasisToModuleBasis finiteSupportBasis` and self-adjoint operator
     `jacobiShift.mapMatrixModule (Fin n)` admitting no $M_n(\mathbb{C})$-eigenbasis. Downstream
     results not formalized (depend on the countable-rank claim of Corollary 2.10): None — §6
     directly constructs the Meixner `HilbertBasis` in $\ell^2(\mathbb{N})$
     (`Papers.arxiv_2510_25948.meixnerPhiHilbertBasis`) without invoking Corollary 2.10.

### Section 3 — General MVOP Construction

2. **Orthonormality vs. orthogonality in tridiagonal self-adjointness**
   (Proposition 3.1, `lines 378–386`):
   - *Compiled statement*: Assumes $(e_k)_k$ is merely an *orthogonal* $M_n(\mathbb{C})$-basis and
     asserts equivalence between self-adjointness of a tridiagonal operator $P$ and the block form
     $P \cdot e_k = A_{k+1}^* e_{k+1} + B_k e_k + A_k e_{k-1}$ with $B_k = B_k^*$.
   - *Discrepancy*: Both implications fail when $(e_k, e_k) \neq I_n$ because $B_k(e_k, e_k)$ need
     not equal $(e_k, e_k) B_k^*$.
   - *Lean witness and repair* (`TridiagonalOperators.lean`):
     `exists_isMatOrthogonal_tridiagonal_counterexample` constructs an orthogonal $M_2(\mathbb{C})$-basis
     with `(e 0, e 0) = diag(1, 4)`, showing both a Hermitian `B₁` whose operator is not self-adjoint
     and a non-Hermitian `B₂` whose operator is self-adjoint. Repaired forward and converse theorems
     under `IsMatOrthonormal` are proved as `isMatSelfAdjoint_of_tridiagonalFin`,
     `isMatSelfAdjoint_of_tridiagonalNat`, `tridiagonalFin_of_isMatSelfAdjoint`, and
     `tridiagonalNat_of_isMatSelfAdjoint`.

3. **Block Vandermonde interpolation proof indices and orthogonality upper bound**
   (Propositions 3.3 and 3.4, `lines 437–449, 458, 471`):
   - *Typographical notes*: The proof of Proposition 3.3 (`lines 437–449`)
     contains minor off-by-one/variable typos ($\theta_{n-1}$, $\theta_0^k$ in place of $\theta_1^k$,
     $i = 0, \dots, k$, and $V(\theta_0, \dots, \theta_k)$), while the statement (`lines 431–435`,
     $i = 0, \dots, k - 1$ and $V(\theta_0, \dots, \theta_{k-1})$) is exact and formalized in
     `BlockVandermonde.monicMatrixPoly_interpolation`. Similarly, Proposition 3.4 (`lines 451–474`)
     writes $\sum_{j=0}^{N+1}$ on `lines 458, 471` whereas the finite-rank bases $(e_k), (\phi_j)$
     are indexed over $j = 0, \dots, N$ (`GeneralMVOP.mvopPoly_orthogonality_fin`,
     `BlockVandermonde.mvopPoly_existsUnique_of_blockVandermonde`). Note also that `line 419` frames
     $\theta_j$ as rational in $j$; `BlockVandermonde.SatisfiesBlockVandermonde` applies without
     restricting $\theta_j$ to rational functions of $j$.

4. **Diagonal gauge transformation weight formula**
   (Remark 3.5, `lines 476–494`):
   - *Compiled statement*: Prints $W'(j) = P_0 W(j) P_0^{-1}$ on `line 493` (with $\Lambda$ missing
     index $i$ on `line 479`).
   - *Discrepancy*: Under $f_k = P_k e_k$, $(f_0, \Psi_j) = P_0 (e_0, \phi_j) Q_j^*$, so the weight
     transforms by congruence $W'(j) = P_0 W(j) P_0^*$ when $Q_j$ is unitary rather than similarity
     $P_0 W(j) P_0^{-1}$.
   - *Lean witness and repair* (`GeneralMVOP.lean`):
     `exists_gauge_inv_weight_counterexample` refutes $W'(0) = P_0 W(0) P_0^{-1}$ with `P₀ = 2 • 1`;
     the exact congruence orthogonality is proved in `gauge_orthogonality_repaired` (and
     `gauge_covariance_of_diagonal_change`).

### Section 4 and Section 4.1 — Scalar and Matrix Krawtchouk MVOPs

5. **Eigenvalues of $P$ and signs in the dual tridiagonal action of $H$**
   (equation (4.6), `lines 674–681`):
   - *Compiled statement*: Prints $P \ket{\phi_j} = (2j - m) \ket{\phi_j}$ (`line 676`) and omits
     the overall minus sign in $H \ket{\phi_j}$ (`line 680`).
   - *Discrepancy*: With $P = \cos(a) H + \sin(a)(L^+ + L^-)$ and
     $K_k(j; p, m) = \bra{k}\ket{\phi_j} h_k^{1/2} w_j^{-1/2}$ ($p = \frac{1}{2}(1 + \cos a)$),
     symmetry $\langle k \mid \phi_j \rangle = \langle j \mid \phi_k \rangle$ forces $P \ket{\phi_j} =
     (m - 2j)\ket{\phi_j}$ and $H \ket{\phi_j} = -\sin(a)\rho_j^+ \ket{\phi_{j+1}} - \cos(a)\lambda_j
     \ket{\phi_j} - \sin(a)\rho_j^- \ket{\phi_{j-1}}$.
   - *Lean witnesses and repairs* (`KrawtchoukScalar.lean`): `krawtchoukP_phi` and
     `krawtchoukH_phi` prove the signed formulas, while `krawtchoukP_phi_paper_counterexample` and
     `krawtchoukH_phi_unnegated_counterexample` refute the printed forms at $m = 1, a = \pi/2, j = 0$.

6. **$n \times n$ Krawtchouk difference equation right factor and parity sign** (`lines 744–746`):
   - *Compiled statement*: Prints $(e_0, \Phi_j)$ (un-inverted) on the right of each RHS term and omits
     the parity sign $(-1)^n$ on $(A_{j+1}, B_j, A_j^*)$ from $H^n$. (On `lines 773, 775`,
     `\rho_m^{-2}` denotes $(\rho_m^-)^2$ rather than $(\rho_m^-)^{-2}$.)
   - *Lean witnesses and repair* (`KrawtchoukMatrix.lean`):
     `krawtchoukDiffEq_paper_uninverted_counterexample` ($n = 2, N = 1, a = \pi/2$) and
     `krawtchoukDiffEq_paper_sign_counterexample` ($n = 1, N = 1, a = \pi/2$) refute both omissions;
     the repaired identity is proved in `krawtchoukMVOP_diff_eq`.

### Section 4.2 — Second $2 \times 2$ Krawtchouk Family

7. **Block Vandermonde condition on $\theta_j = L(j)\alpha_j L(j)^{-1}$**
   (`MVOP_algebrav4.tex:841-843`, `arXiv:2510.25948v2`):
   - *Compiled statement*: Claims that $\theta_j = L(j)\operatorname{diag}(\mu_j, \mu_{j+N+1})L(j)^{-1}$
     satisfies the block Vandermonde condition of Definition 3.2 whenever $L(j)$
     is invertible, invoking an argument analogous to Proposition 3.11.
   - *Discrepancy*: Unlike Proposition 3.11 (where the rows of $L(j)$ have degrees
     $0, 1$ and $\alpha_j$ contains $\mu^2$), here the second row of $L(j)$ uses $K_{N+1}$ of
     degree $N + 1$ while $\alpha_j$ is linear in $\mu$. Thus the top block Vandermonde matrix
     $V(\theta_0, \dots, \theta_N)$ is indeed always invertible when every $L(j)$ is invertible
     (`Papers.arxiv_2510_25948.krawtchoukSecond_topBlockVandermonde_isUnit`), and every $L(j)$ is
     invertible outside a finite exceptional set of parameters $p$
     (`Papers.arxiv_2510_25948.krawtchoukSecondL_finite_singular_p`), **yet** intermediate block
     Vandermonde matrices $V(\theta_0, \dots, \theta_k)$ ($1 \le k < N$) can still fail to be
     invertible.
   - *Lean witness and non-vacuity* (`FamilyVandermonde.lean`):
     `Papers.arxiv_2510_25948.krawtchoukSecond_vandermonde_counterexample` proves at $N = 2$ and
     $1/p = (27 + 3\sqrt{41})/4 > 6$ ($a = \arccos(2p - 1) \in (0, \pi)$) that all $L(0), L(1), L(2)$,
     all overlaps $(f_0, \Phi'_j)$, and $V(\theta_0, \theta_1, \theta_2)$ are invertible, whereas
     $\det V(\theta_0, \theta_1) = 0$ for both `krawtchoukSecondTheta` and the printed paper sign
     convention $\theta_j = L(j)\operatorname{diag}(\mu_j, \mu_{j+N+1})L(j)^{-1}$. Conversely,
     `Papers.arxiv_2510_25948.krawtchoukSecond_vandermonde_pi_div_two_holds` verifies that
     `SatisfiesBlockVandermonde 2` holds at $N = 2, a = \pi/2$. Downstream results not formalized
     (depend on the §4.2 Vandermonde condition): none beyond the §4.2 polynomiality, three-term
     recurrence, and difference-equation claims below.

8. **Block actions, recurrence, polynomiality, and difference equation**
   (`MVOP_algebrav4.tex:808-814`, `MVOP_algebrav4.tex:843-851`, `arXiv:2510.25948v2`):
   - *Compiled statement*: Prints $A_k = \operatorname{diag}(\rho_k^-, \rho_{k+N+1}^-)$ and
     $B_k = \operatorname{diag}(\lambda_k, \lambda_{k+N+1})$ for $P^2$ and $H^2$
     (`MVOP_algebrav4.tex:808-814`), and asserts degree-1 polynomiality in $\theta_j$
     (`MVOP_algebrav4.tex:843-848`, printed $\theta'_j$), a three-term recurrence
     (`MVOP_algebrav4.tex:845`), and a difference equation with un-inverted $(f_0, \Phi_j)$
     (`MVOP_algebrav4.tex:849-851`).
   - *Discrepancies*:
     - The diagonal formulas on `MVOP_algebrav4.tex:810-814` correspond to the first-power operators $P$ and $H$
       only after restoring the $\sin a$ and $\cos a$ factors and adding the $k = 0$ corner coupling
       $E_0 = \begin{pmatrix} 0 & 0 \\ \sin(a)\rho_{N+1}^- & 0 \end{pmatrix}$ linking $f_0$ and $f_N$
       (`Papers.arxiv_2510_25948.krawtchoukSecondP_action`,
       `Papers.arxiv_2510_25948.krawtchoukSecondH_action`).
     - Because $E_0 \neq 0$, the $k = 0$ three-term recurrence, degree-1 polynomiality in
       $\theta_j$, and the difference equation fail even when $L(j)$ is nonsingular, whereas
       matrix orthogonality and the corner-modified $k = 0$ relation hold
       (`Papers.arxiv_2510_25948.krawtchoukSecond_orthogonality`; note also the singular point
       witness `Papers.arxiv_2510_25948.krawtchoukSecondL_singular_witness` at $N = 1, a = 2\pi/3$
       and nonsingular witness `Papers.arxiv_2510_25948.krawtchoukSecondL_nonsingular_pi_div_two`).
   - *Lean witnesses* (`KrawtchoukSecond2x2.lean`, `KrawtchoukWeightInequiv.lean`):
     `Papers.arxiv_2510_25948.krawtchoukSecond_action_paper_counterexamples`,
     `Papers.arxiv_2510_25948.krawtchoukSecond_threeTerm_zero_counterexample`,
     `Papers.arxiv_2510_25948.krawtchoukSecond_not_deg1_poly_counterexample`, and
     `Papers.arxiv_2510_25948.krawtchoukSecond_diffEq_counterexample`. Downstream results not
     formalized (depend on the §4.2 block-tridiagonal / MVOP claims): None — every sound §4.2
     result (alternant factorization, finiteness of singular parameters
     `krawtchoukSecondL_finite_singular_p`, top-level Vandermonde invertibility
     `krawtchoukSecond_topBlockVandermonde_isUnit`, singularity/nonsingularity witnesses
     `krawtchoukSecondL_singular_witness` and `krawtchoukSecondL_nonsingular_pi_div_two`, matrix
     orthogonality and corner-modified recurrence `krawtchoukSecond_orthogonality`, and weight
     inequivalence `krawtchouk_weights_inequivalent`) is formalized in full.

### Section 5 and Section 5.1 — $\mathfrak{so}_q(3)$ and Discrete Chebyshev MVOPs

9. **$\mathfrak{so}_q(3)$ cyclic relation and $\beta = 1$ scalar coupling** (`lines 874, 910`, plus
   index typos `lines 892, 905`):
   - *Discrepancies*: `line 874` prints $[K_0, K_2]_\omega = K_1$ with reversed bracket order (the
     exact cyclic relation is $[K_2, K_0]_\omega = -K_1$, repaired in `soq3_bracket_K2_K0` and refuted
     in `Soq3Representation.soq3_bracket_K0_K2_counterexample`); `line 910` specializes $\rho_k$ at
     $\beta = 1$ to $\frac{1}{2}$ instead of $\frac{1}{2\sin\omega}$ (repaired in `soq3Rho_chebyshev`
     and refuted in `QultrasphericalWeights.soq3Rho_chebyshev_counterexample` at $N = 3, d = 1, k = 1$).
     (Minor index typos: `line 892` writes $k = 0, \dots, d$ for $j$, and `line 905` writes
     $s = 0, \dots, d$ for $j$.)

10. **§5.1 $2 \times 2$ discrete Chebyshev / $q$-ultraspherical block formulas and MVOP equations**
    (`lines 929, 932, 934–957, 976–983, 991, 994–996`):
    - *Discrepancies*:
      1. `line 929`: $\Lambda_k$ prints index $2j, 2j+1$ instead of $2k, 2k+1$
         (`DiscreteChebyshevErrata.soq3LambdaBlock_index_counterexample`), and prints $\theta'_j$ for $\alpha_j$.
      2. `line 932`: $H^2 \cdot \Phi_j$ uses the $P^2$-coefficients $A, B$ (with nonzero $b$) and an
         unshifted $\Phi_j$ (`soq3H_dual_tridiag_counterexample`); the dual action of $H^2 = K_0^2$
         uses the $b = 0$ blocks $A^{(H)}, B^{(H)}$ (`soq3H_pow_action`).
      3. `lines 934, 940, 946, 991`: Upper index and summation limits print $N$ instead of $m$ where
         $d + 1 = 2(m + 1)$ (`soq3Poly_orthogonality_range_counterexample`, showing $m < N$ and
         summing up to $N = 3$ gives $(0,0)$-entry $3 \neq 1$).
      4. `lines 948–957`: At $\beta = 1$, the printed $A, B$ omit $\sin\omega$ denominators, flip
         the off-diagonal sign in $B_k$ (printing $-b$ instead of $+b / \sin\omega$), and omit
         the boundary variations at $k = 0$ and $k = m$ (`soq3A_chebyshev_two_eq`,
         `soq3B_chebyshev_*_two_eq`, refuted in `soq3_chebyshev_AB_counterexample`).
      5. `lines 976–983`: $L(j)^{-1}$ is printed without adjugation and with $h_0^{-1/2}, h_1^{-1/2}$
         instead of $h_0^{1/2}, h_1^{1/2}$ (`soq3AlternantL_two_inv_eq`, refuted in
         `soq3AlternantL_inv_counterexample`).
      6. `lines 994–996`: The difference equation uses $A, B$ instead of $A^{(H)}, B^{(H)}$ and
         omits $(e_0, \Phi_j)^{-1}$ (`soq3Poly_diff_eq`, refuted in `soq3Poly_diff_eq_counterexample`).

### Section 6 and Section 6.1 — $\mathfrak{su}(1,1)$ and Matrix Meixner Polynomials

11. **Infinite-dimensional scope, parameter signs, parameter ordering, and $n \times n$ difference equation**
    (`lines 1009, 1019, 1034, 1061, 1066, 1082–1085, 1090, 1096–1097, 1111, 1113, 1121–1122`):
    - *Scope note* (`line 1009`): Although the paper notes that rigorous treatment of the
      $\mathfrak{su}(1,1)$ discrete-series example lies beyond the finite-dimensional framework via
      unbounded operators, `MeixnerScalar.lean` and `MeixnerMatrix.lean` formalize the algebra
      rigorously on the dense finite-support core `TauCeti.finiteSupportL2 ℂ` inside
      $\ell^2(\mathbb{N})$.
    - *Typographical notes*: `line 1019` quantifies $a, b \in \mathbb{R}$ ($b$ is unused; $0 < c < 1$
      holds for $a \neq 0$, while $a > 0$ is needed for $\sinh a > 0$ matching the positive-root
      normalization in `line 1038` and equation (6.6)); `lines 1061, 1066, 1090, 1096–1097,
      1121–1122` swap $(\beta, c)$ to $(c, \beta)$ or $(c, \nu)$; `line 1082` cross-references
      equation (4.13) instead of equation (6.13); `lines 1111, 1113`
      print `\rho_m^{-2}` for $(\rho_m^-)^2$.
    - *Difference equation discrepancy* (`lines 1083–1085`): Writes $(e_0, \Phi_j)$ instead of
      $(e_0, \Phi_j)^{-1}$ on the right of each RHS term.
    - *Lean witness and repair* (`MeixnerMatrix.lean`): `meixnerPoly_diff_eq` proves the repaired
      identity, and `meixner_diff_eq_uninverted_counterexample` refutes the un-inverted equation at
      $n = 2, \beta = 1, a = 1, k = 0, j = 0$.
