# Formalization of `arXiv:2502.21021v1` — *On counterexamples to the Mertens conjecture*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Note 1: Half-Integer Leaf Ties in Algorithm 1 (`arXiv:2502.21021v1`)

1. **Exact source location**: `main.tex` (`arXiv:2502.21021v1`), Section 3.1, Algorithm 1, `\ENSURE` specification (lines 477–480) vs. leaf assignment and backtracking steps (lines 492, 502–504, and 522).
2. **Mathematical explanation**:
   - The `\REQUIRE` clause of Algorithm 1 accepts a linearly independent reduced basis $B = (\mathbf{b}_1, \dots, \mathbf{b}_m)$ of a lattice $L$, a target vector $\mathbf{t} = \sum_{i=1}^m t_i \mathbf{b}_i$ (with $\mathbf{t} \in \mathbb{Q}^n$ explicitly allowed in Section 3.1, line 438), and a monotone bounding sequence $R_1^2 \le \dots \le R_m^2$.
   - The `\ENSURE` clause states that Algorithm 1 outputs the basis coefficients of **all** $\mathbf{v} \in L$ satisfying the cylinder-pruning bounds $\|\pi_{m+1-k}(\mathbf{v} - \mathbf{t})\| \le R_k$ ($1 \le k \le m$) together with the coset-minimality condition that there is no $x \in \mathbb{Z}$ with $\|\mathbf{v} + x \mathbf{b}_1 - \mathbf{t}\| < \|\mathbf{v} - \mathbf{t}\|$.
   - At leaf level $k = 1$, Algorithm 1 sets $v_1 \leftarrow \lfloor c_1 \rceil = \lfloor c_1 + \tfrac{1}{2} \rfloor$ (lines 492 and 522) and backtracks upward via $k \leftarrow k + 1$ upon checking $\rho_1 \le R_m^2$ (lines 502–504) without also testing $v_1 - 1$. Whenever a cylinder-pruned suffix $(v_2, \dots, v_m)$ produces a half-integer leaf center $c_1 = n + \tfrac{1}{2}$ ($n \in \mathbb{Z}$), both $v_1 = n$ and $v_1 = n + 1$ satisfy $|v_1 - c_1| = \tfrac{1}{2}$ and hence minimize $\|\mathbf{v} + x \mathbf{b}_1 - \mathbf{t}\|$ over $x \in \mathbb{Z}$, while Algorithm 1 emits the upper tie partner $v_1 = n + 1$ and omits $v_1 = n$ when $v_1 = n$ also satisfies $\rho_1 \le R_m^2$.
   - Concrete counterexample ($m = 1$, standard basis $\mathbf{b}_1 = \mathbf{e}_1 \in \mathbb{R}^1$, rational target $\mathbf{t} = \tfrac{1}{2}\mathbf{b}_1$, positive radius $R_1 = 1$): both $\mathbf{0}$ and $\mathbf{b}_1$ lie at distance $\tfrac{1}{2} \le R_1$ from $\mathbf{t}$ and minimize distance along $\mathbb{Z}\mathbf{b}_1$, so $(0)$ belongs to the `\ENSURE` set, while Algorithm 1 sets $v_1 = \lfloor \tfrac{1}{2} \rceil = 1$ and outputs $\{(1)\}$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2502_21021.exists_prunedEnumAlgSet_ne_prunedBddEnsureSet` in `Papers/arxiv_2502_21021/PrunedEnumeration.lean` (verifying `LinearIndependent ℝ b`, `IsLovaszReduced (3 / 4) b`, `Monotone (fun i ↦ R i ^ 2)`, `∀ i, 0 < R i`, `(fun _ ↦ 0) ∈ prunedBddEnsureSet b t R`, `(fun _ ↦ 0) ∉ prunedEnumAlgSet b t R`, and `prunedEnumAlgSet b t R ≠ prunedBddEnsureSet b t R` under standard Lean axioms).
4. **Sharp amended theorems**:
   - **Soundness and $\mathbb{Z}\mathbf{b}_1$-coset completeness** (`Papers.arxiv_2502_21021.prunedEnumAlgSet_subset_prunedBddEnsureSet`, `Papers.arxiv_2502_21021.update_roundHalfUp_mem_prunedEnumAlgSet`, `Papers.arxiv_2502_21021.exists_mem_prunedEnumAlgSet_coset_of_mem_prunedBddEnsureSet` in `Papers/arxiv_2502_21021/PrunedEnumeration.lean`): every vector emitted by Algorithm 1 belongs to `prunedBddEnsureSet b t R`, and for every `v ∈ prunedBddEnsureSet b t R` the half-up update `Function.update v 0 (roundHalfUp (enumCenter b t v 0))` belongs to `prunedEnumAlgSet b t R`, lies in the same $\mathbb{Z}\mathbf{b}_1$-coset (`v' 0 - v 0 ∈ {0, 1}`), and has identical Euclidean distance to `t`.
   - **Necessary and sufficient set-equality condition & tie-free exactness** (`Papers.arxiv_2502_21021.prunedEnumAlgSet_eq_prunedBddEnsureSet_iff` and `Papers.arxiv_2502_21021.prunedEnumAlgSet_eq_prunedBddEnsureSet_of_no_tie` in `Papers/arxiv_2502_21021/PrunedEnumeration.lean`): `prunedEnumAlgSet b t R = prunedBddEnsureSet b t R` holds if and only if no `v ∈ cylinderPruningSet b t R` with `enumCenter b t v 0 = n + 1 / 2` has `Function.update v 0 n ∈ cylinderPruningSet b t R`, and in particular holds whenever `enumCenter b t v 0 ∉ ℤ + 1 / 2` on `cylinderPruningSet b t R`.

### Note 2: External Arb Numerical Witness Evaluations in Section 3.4 (`arXiv:2502.21021v1`)

- In Section 3.4 of `arXiv:2502.21021v1`, the multi-day progressive BKZ-83/BKZ-88 reduction (`fplll`), pruned enumeration runs (`NTL`), and 300-digit `Arb` interval-arithmetic evaluations $h_P(y_{\mathrm{P}}) \approx -1.012 < -1.01$ (summing over all nontrivial zeta zeros with $0 < \gamma < 14000$) and $h_{\mathrm{StR}}(y_{\mathrm{StR}}) \approx -1.007 < -1.006$ (summing over all nontrivial zeta zeros with $0 < \gamma < 74000$) are external software computations whose data is archived on Zenodo rather than proved symbolically in the paper.
- Rather than recomputing ~103,000 nontrivial zeros of `riemannZeta` to $>25$-digit precision inside Lean or introducing unallowlisted custom axioms, `Papers/arxiv_2502_21021/MainResults.lean` proves `pintzWitnessY ∈ [e^7, e^{50000}]` and `saouterTeRieleWitnessY ∈ [e^7, e^{100}]` unconditionally under standard Lean axioms and states the concrete witness upper bounds with explicit numerical evaluation hypotheses `(hP : pintzSum y < -(101 / 100 : ℝ))`, `(hStR : saouterTeRieleSum y < -(1006 / 1000 : ℝ))`, and `(hStR_le : |saouterTeRieleSum y| ≤ (11 / 10 : ℝ))`.
- Because Tables 1 and 2 display the dyadic candidate ordinates $y = x \cdot 2^{\nu_y - \nu}$ ($\nu = 130, \nu_y = 100$) rounded to six decimal places (`pintzWitnessY` and `saouterTeRieleWitnessY`), `MainResults.lean` provides both the sharp neighborhood theorems (`smallestMertensCounterexample_lt_exp_table2_sharp_of_abs_sub_le` and `smallestMertensCounterexample_lt_exp_table1_sharp_of_abs_sub_le`, valid for any real $y$ within distance $1$ of the Table 1/2 display values and therefore covering both the 6-decimal representatives and the exact unrounded dyadic witnesses) and their specializations at `saouterTeRieleWitnessY` and `pintzWitnessY`.

## Axioms

All declarations in `Papers/arxiv_2502_21021/PrunedEnumeration.lean` and `Papers/arxiv_2502_21021/MertensLattice.lean` (as well as the analytic bridges, Odlyzko–te Riele lattice theory, Kotnik–van de Lune calibration, shift-persistence inequalities, iterated-logarithm hierarchy, and ordinate linear-independence theorems) depend only on Lean's three standard foundational axioms:

- `propext`
- `Classical.choice`
- `Quot.sound`

The effective counterexample upper-bound and asymptotic oscillation deductions in `Papers/arxiv_2502_21021/PreviousWorks.lean` and `Papers/arxiv_2502_21021/MainResults.lean` additionally depend on three allowlisted peer-reviewed `PaperLib` `@[megatheorem]` declarations in `PaperLib.NumberTheory.ArithmeticFunction.Mertens.EffectiveDisproof`:

1. `PaperLib.ArithmeticFunction.pintz_effective_mertens`
   - Underlying axiom: `_private.PaperLib.NumberTheory.ArithmeticFunction.Mertens.EffectiveDisproof.0.PaperLib.ArithmeticFunction.pintz_effective_mertens.megatheoremAx`
   - Reference: János Pintz, *An effective disproof of the Mertens conjecture*, Astérisque 147–148 (1987), 325–333.
2. `PaperLib.ArithmeticFunction.saouter_teRiele_effective_mertens`
   - Underlying axiom: `_private.PaperLib.NumberTheory.ArithmeticFunction.Mertens.EffectiveDisproof.0.PaperLib.ArithmeticFunction.saouter_teRiele_effective_mertens.megatheoremAx`
   - Reference: Yannick Saouter and Herman te Riele, *Improved results on the Mertens conjecture*, Math. Comp. 83 (2014), 421–433.
3. `PaperLib.ArithmeticFunction.hurst_mertensQuotient_oscillation_bounds`
   - Underlying axiom: `_private.PaperLib.NumberTheory.ArithmeticFunction.Mertens.EffectiveDisproof.0.PaperLib.ArithmeticFunction.hurst_mertensQuotient_oscillation_bounds.megatheoremAx`
   - Reference: Greg Hurst, *Computations of the Mertens function and improved bounds on the Mertens conjecture*, Math. Comp. 87 (2018), 1013–1028.

## Source & Attribution

- **Title**: *On counterexamples to the Mertens conjecture*
- **Author(s)**: Seungki Kim, Phong Q. Nguyen
- **Copyright**: Copyright © 2024 Seungki Kim, Phong Q. Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.21021 (`arXiv:2502.21021v1`); DOI: https://doi.org/10.1007/s40993-024-00603-9; *Research in Number Theory*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conditional Hypotheses

All declarations for this paper live inside `namespace Papers.arxiv_2502_21021` across the four modules in `Papers/arxiv_2502_21021/` (`PreviousWorks.lean`, `PrunedEnumeration.lean`, `MertensLattice.lean`, and `MainResults.lean`).

- **Formalized results**:
  - `PaperLib.NumberTheory.GeometryOfNumbers.LatticeEnumeration` and `Papers.arxiv_2502_21021.PrunedEnumeration` (Section 3.1: cylinder pruning regions, lazy synchronization recurrences, Schnorr–Euchner zig-zag traversal, explicit `Finset` enumeration tree, $\mathbf{b}_1$-coset soundness/completeness, half-integer tie characterization, and the exact spherical $\mathrm{Beta}(i/2, (n - i)/2)$ pruning law).
  - `PaperLib.NumberTheory.ArithmeticFunction.Mertens.{Basic,ZetaZeros}` and `Papers.arxiv_2502_21021.MertensLattice` (Sections 1, 2.1, 3.2, and 3.3: Mertens function $M(x)$, normalized quotient $q(x) = M(x)x^{-1/2}$, finite verification up to $2500$, squarefree attainment of $\mathfrak{x}$, $0.99\alpha x^{1/2}$ shift persistence, Cahen abscissa zero-free half-planes, direct proof of `RiemannHypothesis` and simplicity of all nontrivial zeros of `riemannZeta` under `MertensConjecture`, $(N + 1) \times (N + 1)$ unbalanced Mertens lattice, centered-modulo Diophantine phase bounds, floor-rounding discrepancy bounds, Lipschitz continuity of `pintzSum` and `saouterTeRieleSum`, and Gaussian heuristic scaling laws).
  - Odlyzko–te Riele lattice and analytic theorems in `Papers.arxiv_2502_21021.PreviousWorks`, Kotnik–van de Lune root calibration, damping-window comparisons, iterated-logarithm conjecture implications, and ordinate linear-relation equivalences in `Papers.arxiv_2502_21021.MainResults`, and applications of the effective Gaussian-kernel explicit-formula criteria of Pintz (1987) and Saouter–te Riele (2014) and Hurst's (2018) oscillation bounds from `PaperLib.NumberTheory.ArithmeticFunction.Mertens.EffectiveDisproof` (yielding `not_mertensConjecture`, `2500 < smallestMertensCounterexample`, squarefree attainment of $\mathfrak{x}$, and `EReal` `limsup`/`liminf` bounds).
- **Numerical witness evaluations in Section 3.4**:
  See [Note 2](#note-2-external-arb-numerical-witness-evaluations-in-section-34-arxiv250221021v1) above. The witness upper-bound theorems (`smallestMertensCounterexample_lt_exp_table2_sharp_of_abs_sub_le`, `smallestMertensCounterexample_lt_exp_table1_sharp_of_abs_sub_le`, `smallestMertensCounterexample_lt_exp_table2_sharp`, `smallestMertensCounterexample_lt_exp_table1_sharp`, `smallestMertensCounterexample_lt_kotnik_vanDeLune_exact`, `smallestMertensCounterexample_lt_kotnik_vanDeLune_and_ratio`, `kim_nguyen_strictly_improves_prior_bounds`, `exists_nat_squarefree_smallestMertensCounterexample_lt`, and `smallestMertensCounterexample_lt_tightened_at_kim_nguyen_witness`) take the external `Arb` evaluation inequalities as explicit hypotheses `(hP : ...)`, `(hStR : ...)`, and `(hStR_le : ...)`.
- **Canonical open conjectures**:
  `RiemannHypothesis` (`Mathlib.NumberTheory.LSeries.RiemannZeta`), `PaperLib.ArithmeticFunction.MertensIteratedLogGrowth` (`PaperLib.NumberTheory.ArithmeticFunction.Mertens.Basic`), and `ArithmeticFunction.RiemannZetaOrdinateLinearIndependence` (`PaperLib.NumberTheory.ArithmeticFunction.Mertens.ZetaZeros`) are `Prop` predicates assumed only as explicit hypotheses on conditional theorems in Section 4 (`mertensIteratedLogGrowth_gonek_kaczorowski_kotnik_chain`, `ordinate_linear_relations_and_kronecker_oscillation`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2502.21021v1`) | Lean Module(s) | Key Declarations (`Papers.arxiv_2502_21021`) |
|:--- |:--- |:--- |
| Sec. 1, Mertens function, zero-free half-plane bridge, Kotnik–van de Lune calibration, historical bounds | `PreviousWorks.lean`, `MainResults.lean` | `otr_riemannZeta_ne_zero_of_mertens_isBigO`, `kotnik_vanDeLune_threshold_calibration`, `smallestMertensCounterexample_lt_kotnik_vanDeLune_and_ratio`, `kim_nguyen_strictly_improves_prior_bounds` |
| Sec. 2.1, `RiemannHypothesis` & simple zeros under `MertensConjecture`, quadratic cosine bounds, Odlyzko–te Riele lattice & aCVP | `PreviousWorks.lean` | `otr_mertensConjecture_implies_rh_and_simple_zeros`, `mertensTrigSumAt`, `le_mertensTrigSumAt`, `mertensTrigSumAt_le`, `otrMatrix`, `det_otrMatrix`, `otrRowLattice`, `otr_basis_eq_otrCandidateVec_or_neg_of_norm_lt`, `exists_mem_otrCvpRowLattice_norm_sq_eq`, `otr_witness_joint_nonvacuity` |
| Sec. 2.2, Pintz & Saouter–te Riele effective criteria | `PreviousWorks.lean` | `pintz_theorem_exists`, `smallestMertensCounterexample_lt_of_exists_pintzSum`, `zetaZeroDampedAlpha_pintz_lt_saouterTeRiele`, `saouterTeRiele_theorem_of_mem_Icc` |
| Sec. 3.1, Cylinder pruning, pruned BDD enumeration, & spherical Beta pruning profile | `PrunedEnumeration.lean` | `cylinderPruningRegion`, `enumSigma`, `add_enumSigma_succ_eq_enumCenter`, `prunedEnumTreeFinset`, `prunedBddEnsureSet`, `prunedEnumAlgSet`, `prunedEnumAlgSet_subset_prunedBddEnsureSet`, `exists_mem_prunedEnumAlgSet_coset_of_mem_prunedBddEnsureSet`, `prunedEnumAlgSet_eq_prunedBddEnsureSet_iff`, `kimNguyenPruningSq_eq_spherical_mean_add_two_stdDev` |
| Secs. 3.2 & 3.3, Unbalanced Mertens lattice, Diophantine phase bounds, coset multiplicity, Lipschitz stability, & heuristic scaling | `MertensLattice.lean` | `mertensLatticeMatrix`, `det_mertensLatticeMatrix`, `mertensLattice`, `mertensPosTarget`, `mertensNegTarget`, `mertensCandidateDiffVec`, `exists_mem_mertensLattice_norm_sub_lt_iff`, `sum_centeredModZ_sq_lt_and_abs_mul_lt_of_norm_lt`, `sqrt_mul_abs_centeredModTwoPi_mertensCandidateOrdinate_le_of_norm_lt`, `sqrt_mul_abs_centeredModTwoPi_mertensCandidateOrdinate_le_gaussianHeuristicRadius`, `abs_mertensGaussianSum_sub_le`, `gaussianHeuristicRadius_ordinate_scale_eq` |
| Secs. 3.4 & 3.5, Candidate ordinates, Gaussian damping windows, & $0.99\alpha$ persistence tightening | `MainResults.lean` | `pintzWitnessY_mem_Icc`, `saouterTeRieleWitnessY_mem_Icc`, `smallestMertensCounterexample_lt_exp_table2_sharp_of_abs_sub_le`, `smallestMertensCounterexample_lt_exp_table1_sharp_of_abs_sub_le`, `smallestMertensCounterexample_lt_exp_table2_sharp`, `smallestMertensCounterexample_lt_exp_table1_sharp`, `exp_add_two_mul_sqrt_damping_lt_exp_add_sqrt`, `mertensQuotient_shift_and_persistence`, `smallestMertensCounterexample_lt_tightened_at_kim_nguyen_witness` |
| Sec. 4, Iterated-log growth hierarchy, Hurst/Best–Trudgian `limsup`/`liminf` bounds, & ordinate linear relations | `MainResults.lean` | `mertensIteratedLogGrowth_iff_limsup_ereal_pos`, `mertensIteratedLogGrowth_gonek_kaczorowski_kotnik_chain`, `hurst_limsup_and_liminf_ereal_mertensQuotient`, `best_trudgian_limsup_ereal_abs_mertensQuotient`, `not_hasNoBoundedOrdinateRelation_iff`, `ordinate_linear_relations_and_kronecker_oscillation` |
