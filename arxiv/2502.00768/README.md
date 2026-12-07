# On the Algebraic Independence of $E$- and $G$-Functions, I: A $p$-adic Criterion

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Vargas-Montoya, *On the Algebraic Independence of $E$- and $G$-Functions, I: A $p$-adic Criterion* (`arXiv:2502.00768v3`).

## Formalization Notes

- **Paper**: Daniel Vargas-Montoya, *On the Algebraic Independence of $E$- and $G$-Functions, I: A $p$-adic Criterion*, `arXiv:2502.00768v3` (`https://arxiv.org/abs/2502.00768`).
- **Source file**: `V4._A_criterion_of_Algebraic_Independence_I.tex`.

---

### 1. Lemma 5.3 (`V4._A_criterion_of_Algebraic_Independence_I.tex:707-717`) — Inverted Gauge Factor Order

#### Source Statement vs. Proof and Downstream Use

In `V4._A_criterion_of_Algebraic_Independence_I.tex` lines 707–717 (`arXiv:2502.00768v3`), Lemma 5.3 states that for $A \in \mathcal{M}_K$ with $\lvert A \rvert_{\mathcal{G}} \le 1$, the matrix

$$H_0 = Y_A \bigl(\Lambda_p(Y_A)(z^p)\bigr)^{-1}$$

belongs to $\mathrm{GL}_n(E_{0, K})$ with $\|H_0\| = 1 = \|H_0^{-1}\|$, and there exists $F \in M_n(E_{0, K})$ such that

$$\delta H_0 = p F(z^p) H_0 - H_0 A.$$

In the proof immediately following (`V4._A_criterion_of_Algebraic_Independence_I.tex:720-773`), the matrix expanded as a convergent Christol series over $E_{0, K}$ is the inverse product

$$G_0 = \Lambda_p(Y_A)(z^p)\, Y_A^{-1},$$

which satisfies $\delta G_0 = p F(z^p) G_0 - G_0 A$ (`V4._A_criterion_of_Algebraic_Independence_I.tex:749,773`). Passing to the inverse $H_0 = G_0^{-1} = Y_A \bigl(\Lambda_p(Y_A)(z^p)\bigr)^{-1}$ reverses the multiplication order in the differential gauge relation, giving

$$\delta H_0 = A H_0 - p H_0 F(z^p).$$

This dual equation $\delta H_0 = A H_0 - p H_0 F(z^p)$ is the exact gauge relation used downstream in Proposition 5.4(d) (`V4._A_criterion_of_Algebraic_Independence_I.tex:800`, where $\widetilde{H}_1 = H_0 D_p$ satisfies $\delta \widetilde{H}_1 = A \widetilde{H}_1 - p \widetilde{H}_1 A_1(z^p)$), Corollary 5.5(d) (`V4._A_criterion_of_Algebraic_Independence_I.tex:1008`), and Lemma 6.3 (`V4._A_criterion_of_Algebraic_Independence_I.tex:1235-1254`).

#### Concrete Counterexample to the Literal Equation for $H_0$

Take $n = 1$ over any complete intermediate field $K \subseteq \mathbb{C}_p$ (in particular over the Frobenius field $K = \mathbb{Q}_p$) and consider

$$A = \begin{pmatrix} \dfrac{p z}{1 + p z} \end{pmatrix} \in M_1(E_{0, K}).$$

Then $\|A\| \le 1$, $A(0) = 0$ is nilpotent, and $u(z) = 1 + p z \in \mathrm{GL}_1(E_{0, K})$ satisfies $\delta(u / u(z^p)) = A (u / u(z^p)) - p (u / u(z^p)) A(z^p)$, so $A \in \mathcal{M}_K$. The uniform part at zero is $Y_A = (1 + p z)$, whose residue-zero Cartier image is $\Lambda_p(1 + p z) = 1$ since $p \ge 2$. Thus $H_0 = Y_A (\Lambda_p(Y_A)(z^p))^{-1} = (1 + p z)$, and any $F = (f_0) \in M_1(K\llbracket z \rrbracket)$ satisfying $\delta H_0 = p F(z^p) H_0 - H_0 A$ would satisfy

$$p f_0(z^p)(1 + p z) = \delta(1 + p z) + (1 + p z)\frac{p z}{1 + p z} = 2 p z$$

in $K\llbracket z \rrbracket$. Comparing constant terms forces $p f_0(0) = 0$, hence $f_0(0) = 0$; since $p \ge 2$, the $z^1$-coefficient of $p f_0(z^p)(1 + p z)$ then vanishes, contradicting $2 p \ne 0$ in $K$.

#### Lean 4 Formalization (`Papers/arxiv_2502_00768/Antecedent.lean`)

- **Counterexample theorem (standard Lean axioms only)**: `Papers.arxiv_2502_00768.not_exists_frobBase_literal_lemm_paso_0` proves that `lemmPaso0CounterexampleMat p K` satisfies `MemMK p K` and `matNorm ≤ 1`, while no matrix $F \in M_1(K\llbracket X \rrbracket)$ satisfies $\delta H_0 = p F(z^p) H_0 - H_0 A$ for $H_0 = Y_A (\Lambda_p(Y_A)(z^p))^{-1}$.
- **Joint-hypothesis witness over $K = \mathbb{Q}_p$ (standard Lean axioms only)**: `Papers.arxiv_2502_00768.exists_lemm_paso_0_hypotheses_and_literal_false` witnesses joint satisfiability of `IsFrobeniusField`, `MemMK`, and `matNorm ≤ 1` alongside the failure of the literal equation.
- **Amended Lemma 5.3**: `Papers.arxiv_2502_00768.exists_frobBase_and_gauges_of_memMK` proves that both $G_0 = \Lambda_p(Y_A)(z^p) Y_A^{-1}$ and $H_0 = Y_A (\Lambda_p(Y_A)(z^p))^{-1}$ belong to $\mathrm{GL}_n(E_{0, K})$ with Gauss norm at most $1$, and constructs $F \in M_n(E_{0, K})$ satisfying both $\delta G_0 = p F(z^p) G_0 - G_0 A$ and $\delta H_0 = A H_0 - p H_0 F(z^p)$, enabling the full formalization of Proposition 5.4, Corollary 5.5, and all subsequent results in Sections 5–6 and 1–3.

## Source & Attribution

- **Title**: *On the Algebraic Independence of $E$- and $G$-Functions, I: A $p$-adic Criterion*
- **Author(s)**: Daniel Vargas-Montoya
- **Copyright**: Copyright © 2025 Daniel Vargas-Montoya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.00768 (`arXiv:2502.00768v3`); arXiv math.NT (2025/2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes Sections 1–6 of `arXiv:2502.00768v3` (target `Papers_arxiv_2502_00768`, namespace `Papers.arxiv_2502_00768`), covering the algebraic, analytic-element, Dwork-exponential, Kolchin, generic-disc transfer, antecedent, Cartier-congruence, rational-congruence, analytic-ratio, and main algebraic-independence developments (`FrobeniusField`, `UniformPart`, `GenericDisc`, `FrobeniusTransfer`, `CompanionBound`, `Antecedent`, `CartierCongruence`, `RationalCongruence`, `AnalyticRatio`, `Defs`, `Examples`, and `MainTheorems`), including Christol's regular-singular disc transfer equivalence (`LaurentSeries.DiscAnalyticElement.hasGenericDiscSolution_iff_exists_onOpenDisc_uniformPart`, proved under standard Lean axioms in `PaperLib.RingTheory.LaurentSeries.ChristolTransfer`, used in Proposition 5.4(c)) and Christol's transfer regularity criterion (`LaurentSeries.DiscAnalyticElement.mem_of_eulerDeriv_eq_mul_sub_mul`, Christol 1984, *Astérisque* **119–120**, 151–168; 1986, *Pacific J. Math.* **125**(1), 1–37, Proposition 4.3, in `PaperLib.RingTheory.LaurentSeries.ChristolTransfer`, used in Proposition 6.5).

In Lemma 5.3, the source statement writes $\delta H_0 = p F(z^p) H_0 - H_0 A$ for $H_0 = Y_A (\Lambda_p(Y_A)(z^p))^{-1}$, whereas $G_0 = \Lambda_p(Y_A)(z^p) Y_A^{-1}$ satisfies that equation and $H_0 = G_0^{-1}$ satisfies $\delta H_0 = A H_0 - p H_0 F(z^p)$. Both a $1 \times 1$ counterexample refuting the literal equation and the repaired two-sided Lemma 5.3 are formalized in `Antecedent.lean`; see `## Formalization Notes`.

## Module Architecture

All 12 modules live in `Papers/arxiv_2502_00768/` under `namespace Papers.arxiv_2502_00768`:

- `Papers/arxiv_2502_00768/FrobeniusField.lean`: Frobenius endomorphisms (`IsFrobeniusEnd`), Frobenius fields and total ramification (`IsFrobeniusField`, `IsTotallyRamifiedPadic`, `isFrobeniusField_iff_isTotallyRamifiedPadic`), $\mathbb{Q}_p$ and $\mathbb{Q}_p(\pi_p)$ (`isFrobeniusField_bot`, `IsDworkConstant`, `isFrobeniusField_adjoin_dworkConstant`), uniformizers (`IsUniformizer`, `exists_isUniformizer`), Ingleton's ultrametric Hahn-Banach $\mathrm{GL}_n(\mathbb{C}_p) \to \mathrm{GL}_n(K)$ descent (`exists_continuousLinearMap_isUnit_det_map`), and Christol's $p$-th roots of unity falling-factorial identities (`tsum_christolCoeffK_smul_nilpotentFallingFactorial`).
- `Papers/arxiv_2502_00768/UniformPart.lean`: Formal Euler differential systems (`psEulerDeriv`, `matEulerDeriv`, `eulerCompanion`, `eulerDiffEval`), MOM operators (`IsMomAtZero`), nilpotent uniform parts $Y_A \in \mathrm{GL}_n(K\llbracket X \rrbracket)$ (`uniformPart`, `matEulerDeriv_uniformPart`, Remark 5.2), formal Frobenius base and antecedent operators (`frobBaseMat`, `frobAntecedentCoeff`), and the formal-power-series identity of Lemma 6.2 (`minorProdMat`, `constantCoeff_minorProdMat_zero_zero`, `exists_inv_minorProdMat_zero_zero_mem_range_expand`, `natCast_pow_dvd_minorProdMat_minor`).
- `Papers/arxiv_2502_00768/GenericDisc.lean`: Scaled Hasse-Taylor generic-disc homomorphism $E_L \hookrightarrow E_L\llbracket T \rrbracket$ (`genericDiscHom`), generic-disc solvability (`HasGenericDiscSolution`), and the matrix class $\mathcal{M}_K$ (`MemMK`, Definition 5.1).
- `Papers/arxiv_2502_00768/FrobeniusTransfer.lean`: Dwork-Christol Frobenius-contraction transfer (`hasGenericDiscSolution_of_frobeniusEquiv`, Section 5 after Definition 5.1).
- `Papers/arxiv_2502_00768/CompanionBound.lean`: Gauss-norm bound $\lVert A \rVert \le 1$ on companion matrices admitting a generic-disc solution (`norm_eulerCompanion_le_one_of_hasGenericDiscSolution`, Proposition 5.4(c)).
- `Papers/arxiv_2502_00768/Defs.lean`: Analytic-element carriers (`AmiceK`, `AmiceP`, `EK`, `Ep`, `K0Subalgebra`, `E0K`, `E0p`), embeddings (`ekInclusion`, `ekToEp`, `ratFuncPadicToEK`, `ratFuncRatToEK`, `e0kToPS`, Remark 2.1), rational approximation modulo $\pi^m \mathcal{O}_K\llbracket z \rrbracket$ (`exists_K0Subalgebra_norm_one_congr`, Remark 6.6), continuous descent $E_p \to E_K$ (`amiceDescend`, `analyticDescend`, `mem_range_ekToEp_iff`, Remark 6.7), strong Frobenius structures (`IsEpEquivalent`, `IsEKEquivalent`, `HasStrongFrobeniusPeriod`, `HasStrongFrobeniusIdPeriod`), and the class $\mathcal{M}\mathcal{F}(K)$ (`MemMF`, `MemMFWith`, Definition 2.2).
- `Papers/arxiv_2502_00768/Examples.lean`: Overconvergent criteria (`exists_E0K_of_tendsto_coeff_zero`), lacunary $E_p$ non-analyticity (`not_mem_closure_ofRatFunc_of_lacunary_gaps`), and Dwork's exponential $E$-function $\exp(\pi_p z) \in \mathcal{M}\mathcal{F}(\mathbb{Q}_p(\pi_p))$ with $\exp(\pi_p z)^p \in E_{0, \mathbb{Q}_p(\pi_p)}$ and $\exp(\pi_p z) \notin E_p$ (`dworkExpSeries`, `dworkExpSeries_memMF`, `dworkExpSeries_pow_prime_mem_range_e0kToPS`, `dworkExpSeries_notMem_Ep`).
- `Papers/arxiv_2502_00768/Antecedent.lean`: Generic-disc transfer for $\mathcal{M}_K$ (`memMK_iff_onOpenDisc_uniformPart`), Lemma 5.3 counterexample and amended theorem (`not_exists_frobBase_literal_lemm_paso_0`, `exists_frobBase_and_gauges_of_memMK`), and single-step Frobenius antecedents (`frobAntecedentE0K`, `frobPassageE0K`, `frobAntecedent_step`, Proposition 5.4).
- `Papers/arxiv_2502_00768/CartierCongruence.lean`: Iterated Frobenius antecedents and composite $m$-step passage matrices (`compPassageE0K`, `compPassageE0K_props`, `iterFrobAntecedent_props`, Corollary 5.5 including part (d) $E_K$-equivalence and differential gauge identity), $\mathcal{O}_K$-integrality of $\mathcal{M}\mathcal{F}(K)$ (`inOneAddZInt_of_memMF`, Theorem 3.1(i)), Cartier uniform-part gauges (`levelGaugeE0K`, `levelGaugeE0K_props`, `exists_cartier_uniformPart_gauge`, Lemma 6.1), and top-left minor factorization (`minorProdE0K`, `compPassageE0K_eq_mul_minorProdE0K`, `minorProdE0K_props`, Lemma 6.2).
- `Papers/arxiv_2502_00768/RationalCongruence.lean`: Rational congruences modulo $\pi^m \mathcal{O}_K\llbracket z \rrbracket$ (`exists_K0Subalgebra_cartier_congr`, Lemma 6.3), Cartier-ratio analyticity (`cartier_ratio_mem_E0K`, `iter_cartier_ratio_mem_E0K`, Corollary 6.4), discrete Gauss-norm attainment on $\mathcal{A}_K$ (`exists_norm_coeff_eq_norm_amiceK`), and iterated rational congruences (`exists_K0Subalgebra_iter_cartier_div_congr`, Proposition 6.5).
- `Papers/arxiv_2502_00768/AnalyticRatio.lean`: Mahler-to-logarithmic-derivative reduction (`logDeriv_mem_E0K_of_frobenius_ratio_mem_E0K`, Section 6.2) and Theorem 3.1 (`frobenius_ratio_mem_E0K_of_strongFrobeniusIdPeriod`, `memMF_analytic_props`).
- `Papers/arxiv_2502_00768/MainTheorems.lean`: Algebraic-independence descent $E_p \leftrightarrow E_K$ (`algebraicIndependent_ep_iff_ek`), Kolchin's theorem (`kolchin_exponential_units`, `kolchin_amiceK_units`, Theorem 3.3), Theorem 2.3 (`not_algebraicIndependent_EK_iff_of_memMF`), Lemma 3.4 (`memMF_div_iterate_derivative_mem_EK`), Theorem 2.4 (`memMF_derivatives_tfae_EK`), Theorem 1.1 (`memMF_weak_analytic_Ep`), Theorem 1.2 (`not_algebraicIndependent_Ep_iff_of_memMF`, `not_algebraicIndependent_Ep_iff_forall_iter_deriv_of_memMF`, `memMF_main_Ep`), and Dwork's exponential specialization (`not_algebraicIndependent_Ep_iterate_derivative_dworkExpSeries`).

Supporting general-purpose modules in `PaperLib/`:
- `PaperLib/RingTheory/LaurentSeries/AmiceRing.lean`
- `PaperLib/RingTheory/LaurentSeries/AnalyticElement.lean`
- `PaperLib/RingTheory/LaurentSeries/ChristolTransfer.lean`

## TeX-to-Lean Correspondence (`V4._A_criterion_of_Algebraic_Independence_I.tex`)

| Source item (`arXiv:2502.00768v3`) | Source lines | Lean declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Theorem 1.1 | 130–136 | `memMF_weak_analytic_Ep` | `MainTheorems.lean` |
| Theorem 1.2 | 142–151 | `not_algebraicIndependent_Ep_iff_of_memMF`, `not_algebraicIndependent_Ep_iff_forall_iter_deriv_of_memMF`, `memMF_main_Ep` | `MainTheorems.lean` |
| Section 2.1 carriers & Remark 2.1 | 246–267 | `AmiceK`, `AmiceP`, `EK`, `Ep`, `K0Subalgebra`, `E0K`, `E0p`, `ekInclusion`, `ekToEp`, `ratFuncPadicToEK`, `ratFuncRatToEK`, `e0kToPS` | `Defs.lean` |
| Section 2.2 Frobenius & MOM | 271–304 | `IsFrobeniusEnd`, `IsFrobeniusField`, `isFrobeniusField_iff_isTotallyRamifiedPadic`, `isFrobeniusField_bot`, `IsDworkConstant`, `isFrobeniusField_adjoin_dworkConstant`, `IsEpEquivalent`, `IsEKEquivalent`, `HasStrongFrobeniusPeriod`, `HasStrongFrobeniusIdPeriod`, `IsMomAtZero` | `FrobeniusField.lean`, `UniformPart.lean`, `Defs.lean` |
| Definition 2.2 ($\mathcal{M}\mathcal{F}(K)$) | 309–320 | `MemMF`, `MemMFWith` | `Defs.lean` |
| Theorem 2.3 | 324–329 | `not_algebraicIndependent_EK_iff_of_memMF`, `algebraicIndependent_EK_iff_of_memMF` | `MainTheorems.lean` |
| Theorem 2.4 | 333–340 | `memMF_derivatives_tfae_EK` | `MainTheorems.lean` |
| Section 2.4 Dwork exponential | 428–432 | `dworkExpSeries`, `dworkExpSeries_memMF`, `dworkExpSeries_pow_prime_mem_range_e0kToPS`, `dworkExpSeries_notMem_Ep`, `not_algebraicIndependent_Ep_iterate_derivative_dworkExpSeries` | `Examples.lean`, `MainTheorems.lean` |
| Theorem 3.1 | 448–455 | `inOneAddZInt_of_memMF`, `frobenius_ratio_mem_E0K_of_strongFrobeniusIdPeriod`, `memMF_analytic_props` | `CartierCongruence.lean`, `AnalyticRatio.lean` |
| Theorem 3.3 (Kolchin) | 469–474 | `kolchin_exponential_units`, `kolchin_amiceK_units` | `MainTheorems.lean` |
| Lemma 3.4 | 488–490 | `exists_e0k_iterate_derivative_eq_mul`, `memMF_div_iterate_derivative_mem_EK` | `MainTheorems.lean` |
| Definition 5.1 ($\mathcal{M}_K$) | 664–671 | `MemMK`, `HasGenericDiscSolution` | `GenericDisc.lean` |
| Section 5 transfer & Remark 5.2 | 673–690 | `hasGenericDiscSolution_of_frobeniusEquiv`, `existsUnique_uniformPart`, `exists_eq_smul_of_mom_solution`, `memMK_iff_onOpenDisc_uniformPart`, `norm_eulerCompanion_le_one_of_hasGenericDiscSolution` | `FrobeniusTransfer.lean`, `UniformPart.lean`, `Antecedent.lean`, `CompanionBound.lean` |
| Lemma 5.3 (repaired + counterexample) | 707–782 | `exists_frobBase_and_gauges_of_memMK`, `not_exists_frobBase_literal_lemm_paso_0`, `exists_lemm_paso_0_hypotheses_and_literal_false` | `Antecedent.lean` |
| Proposition 5.4 | 786–808 | `frobAntecedentE0K`, `frobPassageE0K`, `frobAntecedent_step` | `Antecedent.lean` |
| Corollary 5.5 | 994–1016 | `compPassageE0K`, `compPassageE0K_props`, `iterFrobAntecedent_props` | `CartierCongruence.lean` |
| Remark 5.6 | 1073–1079 | `eulerDiffEval_sum_firstRow_eq_zero` | `UniformPart.lean` |
| Lemma 6.1 | 1127–1133 | `levelGaugeE0K`, `levelGaugeE0K_props`, `exists_cartier_uniformPart_gauge` | `CartierCongruence.lean` |
| Lemma 6.2 | 1145–1159 | `minorProdMat`, `natCast_pow_dvd_minorProdMat_minor`, `minorProdE0K`, `compPassageE0K_eq_mul_minorProdE0K`, `minorProdE0K_props` | `UniformPart.lean`, `CartierCongruence.lean` |
| Lemma 6.3 | 1227–1230 | `exists_K0Subalgebra_cartier_congr` | `RationalCongruence.lean` |
| Corollary 6.4 | 1321–1323 | `cartier_ratio_mem_E0K`, `iter_cartier_ratio_mem_E0K` | `RationalCongruence.lean` |
| Proposition 6.5 | 1339–1345 | `exists_K0Subalgebra_iter_cartier_div_congr` | `RationalCongruence.lean` |
| Remark 6.6 | 1348–1350 | `mem_intSubring_coeff_of_mem_K0Subalgebra` | `Defs.lean` |
| Remark 6.7 | 1352–1354 | `ekToEp_mem_E0p_iff`, `mem_range_ekToEp_iff`, `mem_range_e0kToPS_iff_psToAmiceP_mem_Ep` | `Defs.lean` |
| Section 6.2 (Theorem 3.1(ii) $\Rightarrow$ (iii)) | 1480–1488 | `logDeriv_mem_E0K_of_frobenius_ratio_mem_E0K` | `AnalyticRatio.lean` |
