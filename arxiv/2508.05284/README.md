# Formalization of `arXiv:2508.05284v1`: Simultaneous Rational Function Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Matteo Abbondati,
Eleonora Guerrini, and Romain Lebreton, *"Simultaneous Rational Function Codes: Improved Analysis
Beyond Half the Minimum Distance with Multiplicities and Poles"* (`arXiv:2508.05284v1`).

All paper-specific declarations live in `namespace Papers.arxiv_2508_05284` (under
`Papers/arxiv_2508_05284/`) and are proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems. Seven locally
repairable source discrepancies observed during formalization are documented with formally
verified counterexamples and sharp repairs in [Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *Simultaneous Rational Function Codes: Improved Analysis Beyond Half the Minimum Distance with Multiplicities and Poles*
- **Author(s)**: Matteo Abbondati, Eleonora Guerrini, Romain Lebreton
- **Copyright**: Copyright © 2025 Matteo Abbondati, Eleonora Guerrini, Romain Lebreton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.05284 (`arXiv:2508.05284v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

### Paper Modules (`Papers/arxiv_2508_05284/`)

| Module | Paper Section | Key Contents |
|---|---|---|
| `Defs.lean` | §1.1, §2.1 | `SrfWord`, `nodalModulus`, `srfErrorLocator`, `srfTruthLocator`, `srfDist`, `srfEval`, `IsReducedTuple`, `srfCode`, Problem 1.2 (`IsSrfrweSolution`), and minimum-distance bound (Lemma 2.4, `lt_srfDist_of_mem_srfCode`). |
| `KeyEquationDecode.lean` | §2.1–2.2, §2.5.1 | `srfRowInterp`, `srfKeyEqSpace`, Algorithm 1 (`srfDecode`), Lemma 2.3 (`not_mem_span_of_srfDecode_eq_none`), Constraint 2.12 (`srfParamB < 0`), Lemma 2.13 (`BaseLemmaRN`, `srfKeyEqSpace_subset_span_of_srfBadSet_eq_zero`), and unique decoding up to half the minimum distance (Remark 2.14, `srfDecode_eq_some_of_unicity_bound`). |
| `ErrorModels.lean` | §2.3 | Random error Models 1 and 2 (`srfErrModel1Set`, `srfErrModel2Set`), quotient-tuple bijection (`bijOn_srfErrModel1QuotMap`), and disjoint decomposition (`srfErrModel2Set_eq_biUnion`). |
| `DivisorBounds.lean` | §2.4 | Lemma 2.6 (`lm:EulerFormula`), Lemma 2.15 (`lm:probagpe`), Lemma 2.16 (`lm:sumOverDivisorsPOLY`, `sum_monicDivisors_prod_roots_eq`, `sum_monicDivisors_model2_weight_le`), decoding radius `srfTmax`, Lemma 2.10 root-product bound (`rootProd_le_inv_one_sub`) + counterexample (`rootProd_bound_counterexample`), and Remark 2.11 (`remark_example_parameters`). |
| `FailureAnalysis.lean` | §2.4 | Bad-multiplier probability bound (Lemma 2.17, `prob_srfBadSet_ne_zero_model1_le`) and decoding failure-probability theorems for Models 1 and 2 (Theorem 2.8 `srfDecode_failProb_model1_le`, Theorem 2.9 `srfDecode_failProb_model2_le`). |
| `HybridDecoding.lean` | §3 | Hybrid adversarial-plus-random error models (`srfHybModel1Set`, `srfHybModel2Set`), uniform quotient pushforward (Lemma 3.1, `map_srfHybModel1QuotMap_uniformOfFinset`), hybrid radius `srfHybTmax`, Constraint 3.5 (`srfParamB_add_lt_zero_of_le_srfHybTmax`), Lemma 3.6 (`srfKeyEqSpace_subset_span_of_srfHybBadSet_eq_zero`), Lemma 3.7 (`prob_srfHybBadSet_ne_zero_le`), Theorems 3.2–3.3 (`srfDecode_failProb_hybModel1_le`, `srfDecode_failProb_hybModel2_le`), Example 3.4 (`hybrid_example_parameters`), and joint non-vacuity witness (`srf_decoding_joint_nonvacuous`). |
| `PoleAmbient.lean` | §4 | Multi-precision raw words `PoleRawWord` (Def. 4.1), local evaluation `multiPrecLocalEval`, injective encoding (Prop. 4.2, `ratFunc_eq_of_multiPrecEval_eq`), canonical reduction `reducePoleRaw`, quotient ambient space `PoleWord` (Def. 4.3, Prop. 4.4), non-transitivity of raw cross-multiplication (`poleEquiv_not_transitive`), and pole-aware code `srfPoleCode`. |
| `PoleMinDist.lean` | §4 | Relative and shifted error columns (`poleRelErrorCol`, `poleShiftedErrorCol`), error valuation `poleErrorVal`, pole distance `poleDist` (Def. 4.6), valuation/evaluation error supports (Def. 4.8), Remark 4.9 (`poleShiftedErrorCol_eq_gStar_mul_relError`, `poleShiftedErrorCol_modEq_gStar_mul_relError`, `poleShiftedErrorCol_eq_gStar_mul_relError_counterexample`, `vecTruncVal_poleShiftedErrorCol_eq`), and minimum-distance bound (Lemma 4.10, `lt_poleDist_of_mem_srfPoleCode`). |
| `PoleTightness.lean` | §4 | Subset-sum threshold `SubsetSumThresholdPoles` (Constraint 4.11), non-uniform non-vacuity witness (`subsetSumThresholdPoles_nondegenerate_witness`), tightness construction (Lemma 4.12, `exists_srfPoleCode_poleDist_eq`), Remark 4.13 (`subsetSumThresholdPoles_of_lam_eq_one`), Corollary 4.14 counterexample (`corollary_unrepaired_counterexample`), and sharp uniform-multiplicity corollary (`subsetSumThresholdPoles_of_uniform`). |
| `PoleKeyDecode.lean` | §4.1–4.3 | Pole denominator modulus `poleDenomModulus`, key equation `srfPoleKeyEqSpace`, reduced key equation equivalence (`srfPoleKeyEqLinearEquivRed`), Algorithm 2 (`srfPoleDecode`), unguarded counterexample (`srfPoleDecodeRaw_counterexample`), repaired Lemma 4.15 (`srfPoleDecodeStep_spec`), and unique decoding up to half the minimum distance (Prop. 4.16, `srfPoleDecode_eq_some_of_unicity_bound`). |
| `PoleErrorModels.lean` | §4.4 | Hybrid adversarial-valuation and random-evaluation pole error models (`poleHybModel1Set`, `poleHybModel2Set`), quotient-tuple bijection (`bijOn_poleHybModel1QuotMap`), uniform pushforward (Lemma 4.17, `map_poleHybModel1QuotMap_uniformOfFinset`), boundary counterexample (`poleHybModel1_boundary_counterexample`), and Model 2 decomposition (`poleHybModel2Set_eq_biUnion`). |
| `PoleFailureAnalysis.lean` | §4.5–4.7 | Pole hybrid radius `poleHybTmax`, Constraint 4.21 (`srfParamB_add_lt_zero_of_le_poleHybTmax`), unit CRT multiplier `poleUnitCrtPoly`, bad-multiplier set `srfPoleBadSet`, Lemma 4.22 (`srfPoleKeyEqSpace_subset_span_of_srfPoleBadSet_eq_zero`), Remark 4.23 (`srfPoleBadSet_eq_zero_of_unicity`), Theorems 4.18–4.19 (`srfPoleDecode_failProb_hybModel1_le`, `srfPoleDecode_failProb_hybModel2_le`), and joint non-vacuity witness (`pole_hybrid_decoding_joint_nonvacuous`). |

### Supporting Library Modules (`PaperLib/InformationTheory/Coding/RationalFunction/`)

- `PolynomialQuotient.lean`: truncated $(X - \alpha)$-adic valuations on polynomials and quotients,
  Chinese Remainder equivalences, canonical remainders `quotRem`, degree-bounded residue spaces
  `polyModDegLe`, and finite cardinality formulas.
- `SplitPolynomial.lean`: split polynomials `splitPoly`, monic divisor enumeration and root-product
  sums, and real product inequalities.
- `CoprimeTupleCount.lean`: coprime residue tuple sets `coprimeTupleSet` and exact cardinality
  formulas over finite fields.

## Main Results Correspondence

| Paper Result (`arXiv:2508.05284v1`) | Lean Declaration (`Papers.arxiv_2508_05284.*`) |
|---|---|
| Def. 1.1 & Problem 1.2 (`def:PolyDistance`, `SRFRwE_Problem`) | `SrfWord`, `srfDist`, `IsSrfrweSolution`, `isSrfrweSolution_iff_mem_srfCode_and_dist_le` |
| Def. 2.1, Prop. / injective encoding (`def:SRF`) | `srfEval`, `srfCode`, `ratFunc_eq_of_srfEval_eq`, `unit_smul_of_srfEval_eq` |
| Algorithm 1 & Lemma 2.3 (`algoSRF`, `lm:algofailureconditionPOLY`) | `srfDecode`, `not_mem_span_of_srfDecode_eq_none` |
| Lemma 2.4 minimum distance (`lm:minDistSRFcode`) | `lt_srfDist_of_mem_srfCode`, `le_srfDist_add_of_mem_srfCode` |
| Lemma 2.6 Euler product (`lm:EulerFormula`) | `ncard_coprimeTupleSet_divisor`, `real_ncard_coprimeTupleSet_divisor` |
| Theorem 2.8 Model 1 failure bound (`thm:main1`) | `srfDecode_failProb_model1_le` |
| Theorem 2.9 Model 2 failure bound (`thm:main2`) | `srfDecode_failProb_model2_le` |
| Lemma 2.10 root-product bound & counterexample (§2.4) | `rootProd_le_inv_one_sub`, `rootProd_bound_counterexample` |
| Remark 2.11 numerical parameters (§2.4) | `remark_example_parameters` |
| Constraint 2.12, Lemma 2.13, Remark 2.14 (`c_3`, `BaseLemmaRN`, `rmk:unicity`) | `srfParamB`, `srfKeyEqSpace_subset_span_of_srfBadSet_eq_zero`, `srfDecode_eq_some_of_unicity_bound` |
| Lemmas 2.15, 2.16, 2.17 (`lm:probagpe`, `lm:sumOverDivisorsPOLY`, `lm:boundfailureprobability`) | `prob_coprimeTupleSet_mul_mem_polyModDegLe_le`, `sum_monicDivisors_prod_roots_eq`, `prob_srfBadSet_ne_zero_model1_le` |
| Lemma 3.1 hybrid uniformity (`lm:randomuniform`) | `map_srfHybModel1QuotMap_uniformOfFinset` |
| Theorems 3.2 & 3.3 hybrid failure bounds (`thm:main1hyb`, `thm:main2hyb`) | `srfDecode_failProb_hybModel1_le`, `srfDecode_failProb_hybModel2_le`, `srf_decoding_joint_nonvacuous` |
| Example 3.4 (`example`) | `hybrid_example_parameters` |
| Constraint 3.5, Lemma 3.6, Lemma 3.7 (`cst: ParamHybridVers`, `BaseLemmaRNHybrid`, `lm:boundfailureprobabilityhybrid`) | `srfParamB_add_lt_zero_of_le_srfHybTmax`, `srfKeyEqSpace_subset_span_of_srfHybBadSet_eq_zero`, `prob_srfHybBadSet_ne_zero_le` |
| Def. 4.1 & Prop. 4.2 (`def:MultiprecisionEncoding`, `prop:InjectiveEncodingpoles`) | `PoleRawWord`, `multiPrecEval`, `ratFunc_eq_of_multiPrecEval_eq` |
| Def. 4.3 & Prop. 4.4 (`def:ambientspecebadprimes`) | `PoleWord`, `poleRawSetoid`, `PoleWord.rep`, `poleEquiv_not_transitive` |
| Defs. 4.6, 4.8, Remark 4.9, Lemma 4.10 (pole distance, `lm: MinDistSRFpoles`) | `poleDist`, `poleErrorSupport`, `poleShiftedErrorCol_modEq_gStar_mul_relError`, `poleShiftedErrorCol_eq_gStar_mul_relError_counterexample`, `vecTruncVal_poleShiftedErrorCol_eq`, `lt_poleDist_of_mem_srfPoleCode` |
| Constraint 4.11, Lemma 4.12, Remark 4.13, Corollary 4.14 (tightness, `lm: MinDistSRFpolesTight`) | `SubsetSumThresholdPoles`, `subsetSumThresholdPoles_nondegenerate_witness`, `exists_srfPoleCode_poleDist_eq`, `subsetSumThresholdPoles_of_lam_eq_one`, `corollary_unrepaired_counterexample`, `subsetSumThresholdPoles_of_uniform` |
| Algorithm 2, Lemma 4.15, Prop. 4.16 (`algoSRFpoles`, `lm:succeedsImpliesCorrectbad primes`, `Unicity`) | `srfPoleDecode`, `srfPoleDecodeRaw_counterexample`, `srfPoleDecodeStep_spec`, `srfPoleDecode_eq_some_of_unicity_bound` |
| Lemma 4.17 pole hybrid uniformity (`lm:randombad primesuniform`) | `map_poleHybModel1QuotMap_uniformOfFinset`, `poleHybModel1_boundary_counterexample` |
| Theorems 4.18 & 4.19 pole failure bounds (`thm:main1poles`, `thm:main2poles`) | `srfPoleDecode_failProb_hybModel1_le`, `srfPoleDecode_failProb_hybModel2_le`, `pole_hybrid_decoding_joint_nonvacuous` |
| Constraint 4.21, Lemma 4.22, Remark 4.23 (`cst: Param polesVers`, `lm:SE_bad primes`) | `poleHybTmax`, `srfPoleKeyEqSpace_subset_span_of_srfPoleBadSet_eq_zero`, `srfPoleBadSet_eq_zero_of_unicity` |

## Formalization Notes

During formalization of `arXiv:2508.05284v1`, seven locally repairable discrepancies were observed; each has a formally verified counterexample and sharp repair under standard Lean axioms, from which all downstream results follow:

1. **Root-product upper bound in Lemma 2.10 (`main.tex:817–829`, `arXiv:2508.05284v1`)**:
   - *Observation*: Lemma 2.10 omits the hypothesis $n < q^{f(\ell)}$, so for $n \ge q^{f(\ell)}$ the upper bound $(1 - n / q^{f(\ell)})^{-1}$ is negative or undefined while the left-hand side product is positive.
   - *Formal verification*: `Papers.arxiv_2508_05284.rootProd_bound_counterexample` (`DivisorBounds.lean`) constructs a counterexample over `ZMod 3` with $n = 3$, $\ell = 1$, and $f(1) = 1/2$.
   - *Sharp repair*: `Papers.arxiv_2508_05284.rootProd_le_inv_one_sub` proves the bound under the exact hypothesis $n < q^{f(\ell)}$.

2. **Arithmetic typo in Example 3.4 (`main.tex:1443–1452`, `arXiv:2508.05284v1`)**:
   - *Observation*: Under Eq. (9) ($t = t_i + t_u$), Example 3.4 has $t_u = 50$ and writes "the parameter $t = 134$ (thus $t_i = 74$)" (`main.tex:1448`), whereas $50 + 74 = 124 \neq 134$.
   - *Formal verification*: `Papers.arxiv_2508_05284.hybrid_example_parameters` (`HybridDecoding.lean`) verifies the example's radius calculations and confirms `50 + 74 = 124 ∧ 50 + 74 ≠ 134`.

3. **Non-transitivity of raw cross-multiplication in Definition 4.3 (`main.tex:1705–1724`, `arXiv:2508.05284v1`)**:
   - *Observation*: The raw coordinatewise cross-multiplication relation relates any two pairs to the unreduced element $(\lambda_j, \mathbf{0})$, so it fails transitivity whenever $\lambda_j \ge 1$.
   - *Formal verification*: `Papers.arxiv_2508_05284.poleEquiv_not_transitive` (`PoleAmbient.lean`) proves non-transitivity of `PoleEquiv` over any field `F`.
   - *Sharp repair*: `Papers.arxiv_2508_05284.poleRawSetoid` defines equivalence via canonical reduction `reducePoleRaw`, which agrees with `PoleEquiv` on all reduced representatives (`poleEquiv_iff_coord_of_isReducedPoleRaw`) and yields the intended quotient `PoleWord`.

4. **Shifted error rewriting identity in Remark 4.9 (`main.tex:1827–1843`, `arXiv:2508.05284v1`)**:
   - *Observation*: Remark 4.9 states that multiplying $\mathbf{e}_j$ by $g / (x - \alpha_j)^{\nu_{\alpha_j}(g)}$ equals $(x - \alpha_j)^{v_j} \mathbf{f} - g \mathbf{r}_j \bmod (x - \alpha_j)^{\lambda_j}$ without restricting $v_j$, which fails when $v_j < \min(\nu_{\alpha_j}(g), \lambda_j)$.
   - *Formal verification*: `Papers.arxiv_2508_05284.poleShiftedErrorCol_eq_gStar_mul_relError_counterexample` (`PoleMinDist.lean`) constructs a counterexample over any field `F` with $\lambda_0 = 3$, $f = X + 1$, $g = X^2$, and $R = (0, 0)$ at $j = 0$.
   - *Sharp repair*: `Papers.arxiv_2508_05284.poleShiftedErrorCol_eq_gStar_mul_relError` proves the full modulo-$(x - \alpha_j)^{\lambda_j}$ equality under $\min(\nu_{\alpha_j}(g), \lambda_j) \le v_j$, while `Papers.arxiv_2508_05284.poleShiftedErrorCol_modEq_gStar_mul_relError` proves congruence modulo $(x - \alpha_j)^{v_j + \lambda_j - \min(\nu_{\alpha_j}(g), \lambda_j)}$ for $v_j < \min(\nu_{\alpha_j}(g), \lambda_j)$, and `Papers.arxiv_2508_05284.vecTruncVal_poleShiftedErrorCol_eq` confirms identical truncated valuations when $(\mathbf{f}, g)$ is reduced.

5. **Uniform-multiplicity tightness Corollary 4.14 (`main.tex:1967–1981`, `arXiv:2508.05284v1`)**:
   - *Observation*: When both $(d_f - 1) \bmod \lambda > 0$ and $(d_g - 1) \bmod \lambda > 0$, constructing disjoint index supports together with distinct remainder positions $\eta \neq \gamma$ requires $\lfloor (d_f - 1)/\lambda \rfloor + \lfloor (d_g - 1)/\lambda \rfloor + 2 \le n$, so $q_0 + q_\infty + 1 \le n$ alone is insufficient.
   - *Formal verification*: `Papers.arxiv_2508_05284.corollary_unrepaired_counterexample` (`PoleTightness.lean`) gives an explicit counterexample with $n = 3$, $\lambda_j = 3$, $d_f = d_g = 5$.
   - *Sharp repair*: `Papers.arxiv_2508_05284.subsetSumThresholdPoles_of_uniform` proves `SubsetSumThresholdPoles` under the sharp condition `(d_f - 1) / k + (d_g - 1) / k + 2 ≤ Fintype.card ι` when both remainders are positive.

6. **Missing non-zero denominator guard in Algorithm 2 and Lemma 4.15 (`main.tex:2055–2090`, `arXiv:2508.05284v1`)**:
   - *Observation*: Algorithm 2 checks $\partial(\eta) \le t$, $\partial(\varphi') < d_g$, and $\partial(\boldsymbol{\psi}') < d_f$ without checking $\varphi' \neq 0$, allowing `0.degree = ⊥ < d_g` to pass with $\varphi' = 0$.
   - *Formal verification*: `Papers.arxiv_2508_05284.srfPoleDecodeRaw_counterexample` (`PoleKeyDecode.lean`) refutes the unguarded Lemma 4.15 over `ZMod 2` ($n = 1$, $\lambda = (1)$, $d_f = d_g = 1$, $t = 0$).
   - *Sharp repair*: `Papers.arxiv_2508_05284.srfPoleDecode` and `Papers.arxiv_2508_05284.srfPoleDecodeStep_spec` add the guard $\varphi' \neq 0$, restoring Lemma 4.15 and all downstream decoding results.

7. **Strict valuation inequality $\nu_{\alpha_j}(g) < \mu_j$ at pole evaluation-error positions (Section 4.4, Lemma 4.17, Theorems 4.18–4.19, `main.tex:2177, 2214–2316`, `arXiv:2508.05284v1`)**:
   - *Observation*: At an evaluation-error position $j \in \xi_e$ where $\nu_{\alpha_j}(g) > 0$, requiring only $\nu_{\alpha_j}(g) \le \mu_j$ includes the boundary $\mu_j = \nu_{\alpha_j}(g)$, where the reduced-representative requirement $\mathbf{r}_j(\alpha_j) \neq \mathbf{0}$ removes one of the $q^\ell - 1$ leading vectors and reduces the fiber count from $(q^\ell - 1) q^{\ell(\lambda_j - \mu_j - 1)}$ to $(q^\ell - 2) q^{\ell(\lambda_j - \mu_j - 1)}$.
   - *Formal verification*: `Papers.arxiv_2508_05284.poleHybModel1_boundary_counterexample` (`PoleErrorModels.lean`) over `ZMod 3` proves that at $\mu_j = \nu_{\alpha_j}(g) = 1 > 0$ no bijection onto $\mathcal{U}(\Lambda_e, 1, \ell)$ exists.
   - *Sharp repair*: Strengthening the condition at pole positions $\nu_{\alpha_j}(g) > 0$ to $\nu_{\alpha_j}(g) < \mu_j$ (keeping $0 \le \mu_j$ at non-pole positions $\nu_{\alpha_j}(g) = 0$) restores the exact bijection (`bijOn_poleHybModel1QuotMap`), uniformity (Lemma 4.17, `map_poleHybModel1QuotMap_uniformOfFinset`), Lemma 4.22 (`srfPoleKeyEqSpace_subset_span_of_srfPoleBadSet_eq_zero`), and Theorems 4.18–4.19 (`srfPoleDecode_failProb_hybModel1_le`, `srfPoleDecode_failProb_hybModel2_le`), jointly witnessed on a code with poles in both $\Lambda_v$ and $\Lambda_e$ by `pole_hybrid_decoding_joint_nonvacuous`.
