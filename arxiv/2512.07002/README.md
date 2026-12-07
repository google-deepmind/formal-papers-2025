# On Formal Deformations and Degenerations of Evolution Algebras (`arXiv:2512.07002v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On formal deformations and degenerations of evolution algebras*
- **Author(s)**: Abdenacer Makhlouf, Andrés Pérez-Rodríguez
- **Copyright**: Copyright © 2025 Abdenacer Makhlouf, Andrés Pérez-Rodríguez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.07002 (`arXiv:2512.07002v1`); arXiv `math.RA` (2025-12-07)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements, proofs, counterexamples, and sharp repaired characterizations are translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in `Papers/arxiv_2512_07002/` (and upstream `PaperLib.Algebra.EvolutionAlgebra.UpperAnnihilating`) are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture hypotheses. The formalization builds directly on canonical evolution-algebra and derivation Lie algebra carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

Every compiled definition, proposition, lemma, theorem, corollary, example, remark, table, and diagram from `arXiv:2512.07002v1` is formalized faithfully; three source claims that fail literally under the stated hypotheses are documented collegially with verified Lean 4 counterexamples and sharp repaired characterizations under [Formalization Notes](#formalization-notes) below (all downstream results in the paper remain unaffected and are fully formalized).

## Formalization Notes

Three claims in `deformation_evolution.tex` (`arXiv:2512.07002v1`) require minor hypotheses or qualification when stated literally, and are formalized with explicit verified counterexamples and sharp repaired characterizations under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

### 1. Rigidity in dimension one for regular (perfect) evolution algebras

- **Compiled source location**: `deformation_evolution.tex` (`arXiv:2512.07002v1`), **Theorem 3.14** (`\label{th:nonrigid}`, lines 448–492), **Corollary 3.15** (`\label{rem:inf_def}`, lines 494–496), and **Corollary 4.4** (lines 516–518).
- **Observation**: In Case 1 of the proof of Theorem 3.14 (line 466), after solving $\xi_{ij} = 0$ ($i \ne j$) and $\xi_{ii} = -\rho_{ii}^1/\omega_{ii}$, the argument picks an entry $\rho_{ik}^1$ violating $\rho_{ik}^1 = \omega_{ik}(\xi_{kk} - 2\xi_{ii})$. This implicitly requires an off-diagonal index $k \ne i$ (i.e., $\dim V \ge 2$). For the $1$-dimensional regular (perfect) evolution algebra $\mathcal{E} = \mathrm{OfMatrix}(1)$ ($e_1^2 = e_1$) over any field $K$, $\dim_K \mathcal{Z}^2 = 1 = \dim_K \mathcal{B}^2$, every formal deformation $\nu_t(e_1, e_1) = f(t)e_1$ ($f(0) = 1$) is trivial via $\phi_t(e_1) = f(t)e_1$, every infinitesimal deformation is trivial, and $\mathcal{H}^2(\mathcal{E}) = 0$.
- **Verified counterexamples** (`Papers/arxiv_2512_07002/Deformations.lean`):
  - `Papers.arxiv_2512_07002.isTrivialDeformation_ofMatrix_one_fin1` (generalized to arbitrary 1D perfect evolution algebras in `Papers.arxiv_2512_07002.isTrivialDeformation_of_card_one_isPerfect`) and literal refutation `Papers.arxiv_2512_07002.not_forall_firstOrder_nontrivial`
  - `Papers.arxiv_2512_07002.isTrivialInfDef_ofMatrix_one_fin1` (`Papers.arxiv_2512_07002.isTrivialInfDef_of_card_one_isPerfect`) and `Papers.arxiv_2512_07002.not_forall_infDef_nontrivial`
  - `Papers.arxiv_2512_07002.subsingleton_secondCohomology_ofMatrix_one_fin1` (`Papers.arxiv_2512_07002.subsingleton_secondCohomology_of_card_one_isPerfect`) and `Papers.arxiv_2512_07002.not_forall_secondCohomology_nontrivial`
- **Sharp repaired characterizations** (`Papers/arxiv_2512_07002/Deformations.lean`):
  All three properties hold for a finite-dimensional evolution algebra with natural basis $b$ over $K$ if and only if `¬ (Fintype.card ι = 1 ∧ NonAssocAlgebra.IsPerfect K A)`—in particular for every evolution algebra of dimension $\ge 2$ and every non-perfect evolution algebra (`Papers.arxiv_2512_07002.exists_firstOrder_nontrivial_iff`, `Papers.arxiv_2512_07002.exists_order_one_nontrivial_iff`, `Papers.arxiv_2512_07002.exists_nontrivial_infDef_iff`, `Papers.arxiv_2512_07002.nontrivial_secondCohomology_iff`, `Papers.arxiv_2512_07002.exists_firstOrder_nontrivial_of_two_le_card`, `Papers.arxiv_2512_07002.exists_firstOrder_nontrivial_of_not_isPerfect`, `Papers.arxiv_2512_07002.nontrivial_secondCohomology_of_two_le_card`, `Papers.arxiv_2512_07002.nontrivial_secondCohomology_of_not_isPerfect`). No downstream results in the paper rely on the unguarded 1-dimensional regular case.

### 2. Two-dimensional cohomology table omissions (`μ_{2,1}` and `1 - a_2 a_3 ≠ 0`)

- **Compiled source location**: `deformation_evolution.tex` (`arXiv:2512.07002v1`), **Theorem 4.5** and **Table 2** (`\label{th:cohom_2}`, lines 522–605; cf. Appendix A, line 1186).
- **Observation**:
  1. Following `[CLOR_14, Theorem 4.1]` (which classifies non-abelian $2$-dimensional complex evolution algebras with $\mathcal{E}^2 \ne 0$), Table 2 omits the $2$-dimensional abelian evolution algebra $\mu_{2,1}$ ($e_1^2 = e_2^2 = 0$), which has $\mathcal{B}^2(\mu_{2,1}) = 0$ and $\dim_{\mathbb{C}} \mathcal{H}^2(\mu_{2,1}) = 4$.
  2. Table 2 omits the non-degeneracy constraint $1 - a_2 a_3 \ne 0$ for $\mathcal{E}_5(a_2, a_3)$ (recorded in Appendix A, line 1186). On the locus $a_2 a_3 = 1$—for instance $\mathcal{E}_5(1, 1)$—off-diagonal endomorphisms with $\xi_{21} = -a_2 \xi_{12}$ satisfy $\delta_\mu \varphi \in \mathcal{Z}^2$, producing a third generator of $\mathcal{B}^2(\mathcal{E}_5(1, 1))$, so $\dim_{\mathbb{C}} \mathcal{B}^2(\mathcal{E}_5(1, 1)) = 3 \ne 2$ and $\dim_{\mathbb{C}} \mathcal{H}^2(\mathcal{E}_5(1, 1)) = 1 \ne 2$. (Minor source typos in Appendix A—e.g., $\mathcal{E}_4$'s constant matrix written as $\left(\begin{smallmatrix} 1 & 0 \\ 1 & 0 \end{smallmatrix}\right)$ at line 1178 rather than Table 2's $\left(\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\right)$, and $e_3$ for $a_3$ at line 1186—follow Table 2.)
- **Verified Lean witnesses and repaired classification** (`Papers/arxiv_2512_07002/TwoDimClassification.lean`, `Papers/arxiv_2512_07002/TwoDimCohomology.lean`):
  - `Papers.arxiv_2512_07002.twoDim_abelian_iff_iso_mu2_1`, `Papers.arxiv_2512_07002.not_iso_table2_nonabelian_mu2_1`, `Papers.arxiv_2512_07002.twoDim_complex_matrix_classification`, `Papers.arxiv_2512_07002.twoDim_complex_classification`.
  - Complete $\mu_{2,1}$ cohomology and normal forms: `Papers.arxiv_2512_07002.coboundaryMatrixSubmodule_mu2_1`, `Papers.arxiv_2512_07002.finrank_coboundarySubmodule_mu2_1` (`= 0`), `Papers.arxiv_2512_07002.finrank_secondCohomology_mu2_1` (`= 4`), `Papers.arxiv_2512_07002.existsUnique_infDefEquiv_mu2_1`.
  - Full Theorem 4.5 computation under `1 - a₂ * a₃ ≠ 0` (`Papers.arxiv_2512_07002.theorem4_5_twoDim_cohomology`, `Papers.arxiv_2512_07002.coboundaryMatrixSubmodule_matE5`, `Papers.arxiv_2512_07002.finrank_coboundarySubmodule_matE5`, `Papers.arxiv_2512_07002.finrank_secondCohomology_matE5`), plus the $a_2 a_3 = 1$ boundary span (`Papers.arxiv_2512_07002.coboundaryMatrixSubmodule_matE5_of_mul_eq_one`) and $\mathcal{E}_5(1, 1)$ witness (`Papers.arxiv_2512_07002.finrank_coboundarySubmodule_matE5_one_one` (`= 3`), `Papers.arxiv_2512_07002.finrank_secondCohomology_matE5_one_one` (`= 1`)).

### 3. Failure of literal semicontinuity for `dim B^2` and `dim H^2` under degenerations

- **Compiled source location**: `deformation_evolution.tex` (`arXiv:2512.07002v1`), **Proposition 5.7(iv) and (v)** (`\label{prop:dim}`, lines 689–698, proof lines 718–732).
- **Observation**: In the proof of Proposition 5.7(iv) (lines 720–723), for $\theta = \delta_\lambda \varphi \in \mathcal{B}^2(\lambda)$, the approximating bilinear maps $\theta_t \coloneqq \delta_{g_t \cdot \mu} \varphi$ converge to $\theta$ as $t \to 0^+$ and lie in $\mathrm{im}(\delta_{g_t \cdot \mu})$, but need not vanish on distinct basis vectors $(f_i, f_j)$ ($i \ne j$) for $t \in (0, 1]$, so $\theta_t$ need not belong to $\mathcal{B}^2(g_t \cdot \mu)$. Both inequalities (iv) and (v) fail on diagonal complex evolution algebras: for $\mu = \mathrm{OfMatrix}(I_3)$ and $\lambda = \mathrm{OfMatrix}(\mathrm{diag}(0, 1, 1))$, the continuous natural basis change $g_t = \mathrm{diag}(t^{-1}, 1, 1)$ yields $\mu \to \lambda$, yet $\dim_{\mathbb{C}} \mathcal{B}^2(\mu) = 3 < 4 = \dim_{\mathbb{C}} \mathcal{B}^2(\lambda)$ and $\dim_{\mathbb{C}} \mathcal{H}^2(\mu) = 6 > 5 = \dim_{\mathbb{C}} \mathcal{H}^2(\lambda)$.
- **Verified counterexamples** (`Papers/arxiv_2512_07002/Degenerations.lean`):
  - `Papers.arxiv_2512_07002.counterexampleMu` ($I_3$), `Papers.arxiv_2512_07002.counterexampleLam` ($\mathrm{diag}(0, 1, 1)$), `Papers.arxiv_2512_07002.matrixDegeneratesTo_counterexample`, `Papers.arxiv_2512_07002.formalDegeneration_counterexample`, `Papers.arxiv_2512_07002.finrank_coboundarySubmodule_counterexampleMu` (`= 3`), `Papers.arxiv_2512_07002.finrank_coboundarySubmodule_counterexampleLam` (`= 4`), `Papers.arxiv_2512_07002.finrank_secondCohomology_counterexampleMu` (`= 6`), `Papers.arxiv_2512_07002.finrank_secondCohomology_counterexampleLam` (`= 5`), `Papers.arxiv_2512_07002.counterexample_prop5_7_iv_v`, and literal refutations `Papers.arxiv_2512_07002.not_forall_finrank_coboundarySubmodule_antitone` and `Papers.arxiv_2512_07002.not_forall_finrank_secondCohomology_mono`.
- **Sharp repaired bounds** (`Papers/arxiv_2512_07002/Degenerations.lean`):
  - Unconditional semicontinuity holds for the full coboundary operator image and derivation Lie algebra: `Papers.arxiv_2512_07002.finrank_range_coboundaryMap_le_of_degeneration` ($\dim_K \mathrm{im}(\delta_\lambda) \le \dim_K \mathrm{im}(\delta_\mu)$) and `Papers.arxiv_2512_07002.finrank_derivation_le_of_degeneration` ($\dim_K \mathrm{Der}_K(\mu) \le \dim_K \mathrm{Der}_K(\lambda)$).
  - Using the rank–nullity decomposition $\dim_K \mathcal{B}^2(A) + \dim_K \mathrm{Der}_K(A) = \dim_K \{\varphi \in \mathrm{End}_K(A) \mid \delta_A \varphi \in \mathcal{Z}^2\}$ (`Papers.arxiv_2512_07002.finrank_coboundarySubmodule_add_finrank_derivation`), Proposition 5.7(iv)–(v) hold whenever the cocycle-domain dimension does not increase (`Papers.arxiv_2512_07002.finrank_coboundarySubmodule_le_of_matrixDegeneratesTo`, `Papers.arxiv_2512_07002.finrank_secondCohomology_le_of_matrixDegeneratesTo`), instantiated non-trivially on $\mathcal{E}_2 \to \mathcal{E}_1$ (`Papers.arxiv_2512_07002.matE2ToMatE1_degeneration_and_dom`, where domain dimension stays $3 \le 3$ while $\dim \mathcal{B}^2$ drops $3 \to 2$ and $\dim \mathcal{H}^2$ rises $1 \to 2$). All downstream nilpotent Hasse-diagram proofs use Proposition 5.7(i)–(iii) and derivation-dimension monotonicity (`finrank_derivation_le_of_degeneration`).

## Module Map

| Module | Contents | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2512_07002.CohomologyDefs` | 2-cocycles $\mathcal{Z}^2(V)$, coboundary map $\delta_\mu$, $\mathcal{B}^2(\mathcal{E})$, $\mathcal{H}^2(\mathcal{E})$, formal power-series modules $V[[t]]$ | `cocycleSubmodule`, `cocycleMatrixEquiv`, `coboundaryMap`, `coboundarySubmodule`, `SecondCohomology`, `formalBasis`, `tensorPowerSeriesEquiv` |
| `Papers.arxiv_2512_07002.InfinitesimalDefs` | Dual-number extension $V \otimes R[t]/(t^2)$, infinitesimal deformations, deformed algebra $A[\varepsilon]$, and equivalence | `DualExt`, `InfinitesimalDeformation`, `InfinitesimalDeformedAlgebra`, `isEvolutionAlgebra_infinitesimalDeformedAlgebra`, `infDefEquivCocycle`, `InfDefEquiv`, `InfDefQuot`, `IsTrivialInfDef` |
| `Papers.arxiv_2512_07002.Defs` | Formal evolution deformations over $A[[t]]$, formal isomorphisms, order truncation, and triviality | `FormalDeformation`, `formalBracket_natural_iff`, `DeformedAlgebra`, `FormalIso`, `DeformationEquiv`, `IsTrivialDeformation`, `FormalDeformation.isOfOrder_one_of_isFirstOrder_not_trivial` |
| `Papers.arxiv_2512_07002.Deformations` | Sections 3 & 4.0: Markov deformation, equivalence conditions, 1D counterexample, sharp non-rigidity, cohomology bijection | `markovFormalDeformation`, `exists_endomorphism_of_deformationEquiv`, `exists_firstOrder_nontrivial_iff`, `infDefQuotEquivSecondCohomology`, `nontrivial_secondCohomology_iff` |
| `Papers.arxiv_2512_07002.DegenerationDefs` | Section 5 basis changes, formal/transitive degenerations, Laurent families, rigidity, Table 1 & Table 2 matrices | `IsNaturalBasisChange`, `basisChangeMatrix`, `FormalDegeneration`, `LaurentBasisChange`, `TransitiveDegenerationNilpotent`, `IsRigidInNilpotent`, `isRigidInNilpotent_iff_transitive`, `mu1_1`, `mu2_1`, `mu2_2`, `mu3`, `mu4`, `matE1`–`matE6` |
| `Papers.arxiv_2512_07002.TwoDimClassification` | Complete 2D complex evolution algebra classification (including abelian $\mu_{2,1}$) | `twoDim_abelian_iff_iso_mu2_1`, `not_iso_table2_nonabelian_mu2_1`, `twoDim_complex_matrix_classification`, `twoDim_complex_classification` |
| `Papers.arxiv_2512_07002.TwoDimCohomology` | Section 4.1, Theorem 4.5, Table 2, Appendix A, and $a_2 a_3 = 1$ boundary witness | `theorem4_5_twoDim_cohomology`, `finrank_secondCohomology_mu2_1`, `finrank_secondCohomology_matE5_one_one`, `existsUnique_infDefEquiv_matE1`–`matE6` |
| `Papers.arxiv_2512_07002.Degenerations` | Sections 5.0–5.1: Proposition 5.6, Proposition 5.7(i)–(iii), $I_3 \to \mathrm{diag}(0,1,1)$ counterexample & repairs, Example 5.8, Remark 5.9 | `LaurentBasisChange.toFormalDeformation`, `annihilatingType_lex_le_of_degeneration`, `finrank_squareSubmodule_le_of_degeneration`, `finrank_derivation_le_of_degeneration`, `counterexample_prop5_7_iv_v`, `not_transitive_formalDegeneration` |
| `Papers.arxiv_2512_07002.NilpotentInvariants` | Nilpotency, upper annihilating types, square dimensions, $\mathrm{Der}$ dimensions, pairwise separation for Table 1 | `isNilpotentEvoAlg_mu1_1`–`mu4`, `annihilatingType_mu1_1`–`mu4`, `finrank_squareSubmodule_mu1_1`–`mu4`, `finrank_derivation_mu4_6`–`11`, `pairwise_not_algEquiv_mu3`, `pairwise_not_algEquiv_mu4` |
| `Papers.arxiv_2512_07002.NilpotentHasseEdges` | Explicit degenerations for $\mathcal{N}_2(\mathbb{C})$, Table 3 / Appendix B, Table 4 / Appendix C, and Remark 5.16 | `degen_mu2_2_to_mu2_1`, `degen_mu3_3_to_mu3_2`–`degen_mu3_to_mu3_0`, `degen_mu4_11_to_10`–`degen_mu4_1_to_0`, `remark5_16_nonempty_algEquiv_ne_zero` |
| `Papers.arxiv_2512_07002.NilpotentClassification` | Completeness and uniqueness of Table 1 across $\mathcal{N}_1(\mathbb{C})$–$\mathcal{N}_4(\mathbb{C})$ | `exists_iso_mu1`, `exists_unique_iso_mu2`, `exists_unique_iso_mu3`, `exists_unique_iso_mu4` |
| `Papers.arxiv_2512_07002.NilpotentHasse` | Transitive monotonicity, Section 5.1.1, Theorem 5.12, Corollaries 5.13–5.14, Proposition 5.15 & Figure 1, Corollary 5.17 | `unique_rigid_mu2`, `theorem5_12_mu3`, `corollary5_13_unique_rigid_mu3`, `corollary5_14_transitive_iff_formalDegeneration_mu3`, `proposition5_15_grey_ellipse_iff`, `proposition5_15_fig1`, `corollary5_17_unique_rigid_mu4` |

## Source Correspondence

- `deformation_evolution.tex` (`arXiv:2512.07002v1`):
  - **Section 2 & Table 1**: `CohomologyDefs`, `DegenerationDefs`, `NilpotentInvariants`, `NilpotentClassification`.
  - **Section 3** (Definitions 3.1–3.10, Remarks 3.2, 3.7, 3.12, Example 3.3, Proposition 3.8, Theorem 3.9, Corollary 3.11, Lemma 3.13, Theorem 3.14 & Corollary 3.15 with 1D regular counterexample and sharp repair): `Defs`, `InfinitesimalDefs`, `Deformations`.
  - **Section 4, Table 2, & Appendix A** (Definition 4.1, Corollaries 4.2–4.4, Theorem 4.5): `CohomologyDefs`, `Deformations`, `TwoDimClassification`, `TwoDimCohomology`.
  - **Section 5, Tables 3–4, Figure 1, & Appendices B–C** (Definitions 5.1–5.10, Remarks 5.2, 5.4, 5.9, 5.16, Examples 5.5, 5.8, Propositions 5.6–5.7 with counterexample and sharp repairs, Theorem 5.12, Corollaries 5.13–5.14, Proposition 5.15, Corollary 5.17): `DegenerationDefs`, `Degenerations`, `NilpotentHasseEdges`, `NilpotentHasse`.

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2512_07002'
```
