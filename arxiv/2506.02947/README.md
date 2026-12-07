# Formalization of *Real and finite field versions of Chebotarëv's theorem* (`arXiv:2506.02947`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tarek Emmrich and Stefan Kunis, *Real and finite field versions of Chebotarëv's theorem* (`arXiv:2506.02947`, version dated `2025-09-30`).

## Formalization Notes

Discrepancies observed between Tarek Emmrich and Stefan Kunis, *Real and finite field versions of Chebotarëv's theorem* (`arXiv:2506.02947`, version dated `2025-09-30`, compiled source `main.tex`) and the formalized Lean 4 statements in `Papers.arxiv_2506_02947`. All supporting counterexamples and witnesses compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Missing odd-prime hypothesis (`p ≠ 2`) in `\label{evaluationCosineMinPoly}` (`main.tex` lines 414–416)

- **Compiled statement**: Lemma `\label{evaluationCosineMinPoly}` states: "Let `p` be a prime. The minimal polynomial `P(X)` of `2 cos(2π/p)` has the evaluation `P(2) = p`." (In contrast, line 359 of Section 3 restricts to `p > 3`, while Corollary `\label{VandermondeCosine}` is vacuous at `p = 2` because `(p - 1)/2 = 0`.)
- **Note**: For the prime `p = 2`, `2 cos(2π/2) = -2`, whose minimal polynomial over `ℚ` is `P(X) = X + 2`, so `P(2) = 4 ≠ 2`.
- **Formalization resolution**: `eval_two_realCyclotomicMinpoly` and `eval_two_minpoly_int_realCyclotomicGen` in [`RealCosineMinpoly.lean`](Papers/arxiv_2506_02947/RealCosineMinpoly.lean) require `hp2 : p ≠ 2`, and the `p = 2` counterexample is proved in `realCyclotomicMinpoly_two`, `eval_two_minpoly_two_ne_two` ([`RealCosineMinpoly.lean`](Papers/arxiv_2506_02947/RealCosineMinpoly.lean)), and `erratum_evaluationCosineMinPoly_p_eq_two` ([`FiniteFieldExamplesAndErrata.lean`](Papers/arxiv_2506_02947/FiniteFieldExamplesAndErrata.lean)).

---

### 2. Table 1 entry `q = 2` at `p = 3` (`\label{tab:my_label}`, `main.tex` lines 764–772)

- **Compiled statement**: For `p = 3`, Table 1 lists `q = 2` as the first prime `q` yielded by Corollary `\label{FourierfiniteGreater}`, the preprint `PfCaLeMa25`, and Zhang's Theorem A (`\cite[Theorem A]{Zhang}`).
- **Note**: At `p = 3`, exact computation gives both
  $$\max_{\#A = \#B \subseteq \{0,1,2\}} |m_{A,B} \cdot 3 - s_A(1)| = 2, \qquad \Gamma(3) = 2$$
  (attained at `A = B = ∅` and at `A = {0, 2}`, `B = {1, 2}`, where `m_{A,B} = 0` and `s_A(1) = 2`). Hence `q = 2` fails the strict inequality `q > 2` in both Corollary `\label{FourierfiniteGreater}` (`maxSchurModDiff 3 < q`) and Zhang's Theorem A (`zhangGamma 3 < q`), and also fails the divisibility hypothesis `q ∤ (m_{A,B} · 3 - s_A(1))` of Theorem `\label{FourierFiniteFixedSets}` since `2 ∣ -2`. (Because Theorem `\label{FourierFiniteFixedSets}` is a sufficient condition rather than necessary, every square minor of `F_3` over `𝔽_4` is nevertheless nonzero; the actual first prime satisfying Corollary `\label{FourierfiniteGreater}` and Zhang's Theorem A at `p = 3` is `q = 5`.)
- **Formalization resolution**: Verified in [`TableOneBounds.lean`](Papers/arxiv_2506_02947/TableOneBounds.lean) and [`FiniteFieldExamplesAndErrata.lean`](Papers/arxiv_2506_02947/FiniteFieldExamplesAndErrata.lean) by `maxSchurModDiff_three` (`= 2`), `zhangGamma_three` (`= 2`), `isLeast_chebotarev_prime_three` (`5`), `isLeast_zhang_prime_three` (`5`), `det_submatrix_fourierThree_f4_ne_zero`, and `erratum_table_one_p_eq_three_q_eq_two`.

---

### 3. Table 1 entry `q = 1619` at `p = 13` (`\label{tab:my_label}`, `main.tex` lines 764–772)

- **Compiled statement**: For `p = 13`, Table 1 prints `q = 1619` as the first prime `q` yielded by Corollary `\label{FourierfiniteGreater}` (`q > maxSchurModDiff 13` with `ord_13(q) = 12`).
- **Note**: Choosing `A = {0, 2, 4, 6, 8, 10}` and `B = {4, 5, 6, 7, 8, 9}` in `{0, …, 12}` yields `m_{A,B} = 2392` and `s_A(1) = 32768`, giving
  $$|m_{A,B} \cdot 13 - s_A(1)| = |2392 \cdot 13 - 32768| = |-1672| = 1672 > 1619.$$
  Hence `maxSchurModDiff 13 ≥ 1672` and `¬ maxSchurModDiff 13 < 1619`, so `q = 1619` does not satisfy the threshold inequality of Corollary `\label{FourierfiniteGreater}`. The least prime exceeding `1672` with `ord_13(q) = 12` is `q = 1697`.
- **Formalization resolution**: Verified in [`TableOneBounds.lean`](Papers/arxiv_2506_02947/TableOneBounds.lean) and [`FiniteFieldExamplesAndErrata.lean`](Papers/arxiv_2506_02947/FiniteFieldExamplesAndErrata.lean) by `maxSchurModDiff_thirteen_witness`, `isLeast_chebotarev_prime_thirteen_above_1672`, and `erratum_table_one_p_eq_thirteen_q_eq_1619`.

---

### 4. Trace vs. subleading minimal-polynomial coefficient sign in Section 4.1 (`\label{lemmanonprim}`, `main.tex` lines 844, 867, 894–896, 919)

- **Compiled statement**: Line 844 defines `L_{(X^i)}` simultaneously as "the trace of the element `X^i`, i.e., the coefficient of the second highest monomial in the minimal polynomial of `X^i` over `𝔽_q[X]`". Line 867 states Lemma `\label{lemmanonprim}` with `- ∑_{i=1}^{(p-1)/r} m^{(n_i)}_{A,B} L_{(X^{n_i})}`, lines 894–896 write `∑_{l=0}^{r-1} (X^i)^{q^l} = - L_{(X^i)}` from `∏_{l=0}^{r-1} (Y - (X^i)^{q^l})`, and line 919 states that for `ord_p(q) = p - 1`, "the trace is `1`".
- **Note**: For any `i` with `p ∤ i`, the minimal polynomial `∏_{l=0}^{r-1} (Y - (X^i)^{q^l})` has subleading coefficient (`nextCoeff`) equal to `- ∑_{l=0}^{r-1} (X^i)^{q^l} = - \mathrm{Tr}_{\mathbb{F}_{q^r}/\mathbb{F}_q}(X^i)`, not `+\mathrm{Tr}(X^i)`. In characteristic `2` (such as Example `p = 7, q = 2` on lines 850–856), `-1 = 1` hides the sign difference; in odd characteristic (`p = 7, q = 11`, `Pbar = X^3 + 7 X^2 + 6 X + 10`, `A = {1}`, `B = {1}`), `nextCoeff = 7 ≠ 4 = Algebra.trace` in `𝔽_{11}`, and Lemma `\label{lemmanonprim}` holds with `- nonprimTraceCoeff` (`+ Algebra.trace`) while failing if `+ Algebra.trace` is substituted into `- ∑_c m^{(c)} L_{(X^c)}`. Similarly, in the primitive case `ord_p(q) = p - 1`, `nextCoeff(Φ_p) = 1` and `Tr(X^i) = -1`.
- **Formalization resolution**: Formalized `nonprimTraceCoeff` as `(minpoly (ZMod q) (x ^ i)).nextCoeff`, proved `nonprimTraceCoeff_eq_neg_trace` and both the `- nonprimTraceCoeff` and `+ Algebra.trace` forms of `\label{lemmanonprim}` (`sum_substPowAlgHom_adjoinRoot_nonprimitive`, `sum_substPowAlgHom_adjoinRoot_nonprimitive_trace`) in [`FiniteFieldNonprimitive.lean`](Papers/arxiv_2506_02947/FiniteFieldNonprimitive.lean), and proved the `p = 7, q = 11` counterexample against the `+ trace` reading in `sign_convention_witness_seven_eleven` ([`FiniteFieldNonprimitive.lean`](Papers/arxiv_2506_02947/FiniteFieldNonprimitive.lean)) and `erratum_sec4_1_trace_sign_disproof` ([`FiniteFieldExamplesAndErrata.lean`](Papers/arxiv_2506_02947/FiniteFieldExamplesAndErrata.lean)).

---

### 5. Minor typographic sign and index discrepancies in examples (`main.tex` lines 471 and 548)

- **Compiled statement (line 548, `p = 7, q = 11`)**: Displays `X^4 = -X^2 - X - 4` in `𝔽_{11^3} = 𝔽_{11}[X]/(X^3 + 7 X^2 - 6 X + 10)` (whereas lines 518, 544, and 546 write `+6X`).
- **Discrepancy (line 548)**: In `𝔽_{11}[X]/(X^3 + 7 X^2 + 6 X + 10)`, `X^4 = -X^2 - X + 4 ≠ -X^2 - X - 4`, and `X^3 + 7 X^2 - 6 X + 10` evaluates to `0` at `X = 10` whereas `Φ_7(10) = 1 ≠ 0` in `𝔽_{11}`, so `X^3 + 7 X^2 - 6 X + 10 ∤ Φ_7`. Verified in `adjoinRoot_seven_eleven_powers` ([`FiniteFieldCyclotomic.lean`](Papers/arxiv_2506_02947/FiniteFieldCyclotomic.lean)) and `erratum_example_seven_eleven_x_pow_four` ([`FiniteFieldExamplesAndErrata.lean`](Papers/arxiv_2506_02947/FiniteFieldExamplesAndErrata.lean)).
- **Compiled statement (line 471, `p = 7`)**: The top-right entry of the displayed `3 × 3` Vandermonde matrix reads `t_2^2` instead of `t_1^2` (where `t_1 = cos(2π/7)` and `t_2 = cos(4π/7)`).
- **Discrepancy (line 471)**: The literally printed matrix with `(0, 2)` entry `t_2^2` has a vanishing `2 × 2` minor on rows `{0, 1}` and columns `{0, 2}` (`1 · t_2^2 - 1 · t_2^2 = 0`), whereas the intended Vandermonde matrix uses `(1, t_1, t_1^2)` in row 1 (`t_1 > t_2` by `strictAntiOn_two_mul_cos_Icc` in [`RealCyclotomicGalois.lean`](Papers/arxiv_2506_02947/RealCyclotomicGalois.lean)). Verified by `witness_cosVandermonde_seven_not_totally_positive` ([`RealChebotarev.lean`](Papers/arxiv_2506_02947/RealChebotarev.lean)) and the compiling disproof `erratum_example_cosVandermonde_seven_t2_sq` ([`FiniteFieldExamplesAndErrata.lean`](Papers/arxiv_2506_02947/FiniteFieldExamplesAndErrata.lean)).

---

### 6. Missing nonzero condition (`g ≠ 0`) in Example `\label{ex:F5}` (`main.tex` lines 805–808)

- **Compiled statement**: Example `\label{ex:F5}` states the uncertainty inequality `‖g‖₀ + ‖F_5 g‖₀ ≥ 6` "for all `g ∈ ℝ^5`".
- **Note**: At `g = 0 ∈ ℝ^5`, `‖0‖₀ + ‖F_5 0‖₀ = 0 + 0 = 0 < 6`.
- **Formalization resolution**: Formalized the uncertainty bound for all `g ≠ 0` on `(Function.support g).ncard` (and Mathlib/TauCeti `hammingNorm`) in `uncertainty_of_all_minors_ne_zero`, `uncertainty_of_all_minors_ne_zero_hammingNorm`, `uncertainty_fourierFiveReal`, and `uncertainty_fourierFiveReal_hammingNorm`, and proved the `g = 0` counterexample in `erratum_ex_F5_zero_vector_disproof` ([`FiniteFieldExamplesAndErrata.lean`](Papers/arxiv_2506_02947/FiniteFieldExamplesAndErrata.lean)).

## Source & Attribution

- **Title**: *Real and finite field versions of Chebotarëv's theorem*
- **Author(s)**: Tarek Emmrich, Stefan Kunis
- **Copyright**: Copyright © 2025 Tarek Emmrich, Stefan Kunis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.02947 (`arXiv:2506.02947v2`, version dated `2025-09-30`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage & Table 1 boundary**: Covers all formalizable compiled definitions, lemmas, propositions, theorems, corollaries, examples, and remarks in `main.tex` (Sections 1–4.1, lines `172–936`), strictly isolated inside `namespace Papers.arxiv_2506_02947`. In Table 1 (`\label{tab:my_label}`, `main.tex` lines `761–772`):
  - Exact `zhangGamma p` (`1, 2, 8, 75, 105840, 11708928`) and `IsLeast` Zhang primes (`3, 5, 13, 89, 105871, 11709007`) are proved for all six primes `p ∈ {2, 3, 5, 7, 11, 13}`.
  - Exact `maxSchurModDiff p` (`1, 2, 4, 8`) and `IsLeast` Corollary `\label{FourierfiniteGreater}` primes (`3, 5, 7, 17`) are proved exhaustively for `p ∈ {2, 3, 5, 7}`.
  - For `p = 11`, the witness lower bound `186 ≤ maxSchurModDiff 11` (`A = {0,2,4,6,8}`, `B = {0,1,2,9,10}`) and least primitive prime `193` exceeding `186` are proved; for `p = 13`, the witness lower bound `1672 ≤ maxSchurModDiff 13` (`A = {0,2,4,6,8,10}`, `B = {4,5,6,7,8,9}`) is proved—refuting Table 1's `q = 1619` entry for Corollary `\label{FourierfiniteGreater}`—alongside least primitive prime `1697` exceeding `1672`. Exhaustive upper-bound searches for `maxSchurModDiff 11` and `maxSchurModDiff 13` (`24,170` and `1.1e7` `≤ 11 × 11` minor evaluations) are omitted as too large for standard kernel reduction.
  - The comparison row citing `[PfCaLeMa25]` (`arXiv:2505.24326` / personal communication) states external results whose bound formula is not defined in `main.tex` and is omitted.
- **Upfront source discrepancies (`## Formalization Notes`)**: Six verified statement/typographic discrepancies from the `2025-09-30` preprint are formalized with explicit hypotheses/corrections and compiling witnesses/counterexamples (see `## Formalization Notes`):
  1. Odd-prime condition `p ≠ 2` required for `P(2) = p` in `\label{evaluationCosineMinPoly}` (`p = 2` gives `P_2(2) = 4 ≠ 2`).
  2. Table 1 entry for `p = 3` prints `q = 2` under Corollary `\label{FourierfiniteGreater}` and Zhang's Theorem A, whereas `maxSchurModDiff 3 = 2` and `zhangGamma 3 = 2` require `q > 2` (least valid prime is `q = 5`).
  3. Table 1 entry for `p = 13` prints `q = 1619` under Corollary `\label{FourierfiniteGreater}`, whereas `A = {0,2,4,6,8,10}`, `B = {4,5,6,7,8,9}` attains `|2392 · 13 - 32768| = 1672 > 1619` (`¬ maxSchurModDiff 13 < 1619`; least valid prime exceeding `1672` is `q = 1697`).
  4. Section 4.1 defines `L_{(X^i)}` simultaneously as trace and as subleading minimal-polynomial coefficient (`nextCoeff = -trace`); Lemma `\label{lemmanonprim}` requires `nextCoeff = -trace` (verified on `p = 7, q = 11`).
  5. Sign/index typos in the `p = 7, q = 11` example (`X^4 = -X^2 - X + 4`, modulus `X^3 + 7 X^2 + 6 X + 10`) and the `p = 7` real Vandermonde matrix (`(0, 2)` entry printed as `t_2^2` instead of `t_1^2`).
  6. Nonzero hypothesis `g ≠ 0` required in Example `\label{ex:F5}` (`‖0‖₀ + ‖F_5 0‖₀ = 0 < 6`).

## Modules

| Module | Source scope | Main contents |
|:--- |:--- |:--- |
| [`SchurPrerequisites.lean`](Papers/arxiv_2506_02947/SchurPrerequisites.lean) | Sec. 1–2 (`Chebotarev`, `Schurevaluation`, `CommutingSchurDiagramm`) | `fourierMatrix`, `genVandermondeCols`, `schurOfOrderEmb`, all-ones quotient `eval_one_schurOfOrderEmb_int_eq_ediv`, `substPowAlgHom`, Evans–Isaacs Chebotarëv proof, `p = 3` and `n = 4` witnesses |
| [`RealCyclotomicGalois.lean`](Papers/arxiv_2506_02947/RealCyclotomicGalois.lean) | Sec. 3 (`lines 359–373`) | `realCyclotomicGen` (`2 cos(2π/p)`), `realCyclotomicMinpoly`, `realCyclotomicSubfield`, Galois quotient `(ZMod p)ˣ / {±1} ≅ ℤ/(p-1)/2`, real conjugate factorization |
| [`RealCosineMinpoly.lean`](Papers/arxiv_2506_02947/RealCosineMinpoly.lean) | Sec. 3 (`lines 374–437`, `Galoisgroupcosine`, `evaluationCosineMinPoly`) | Chebyshev polynomials `cosinePhi`, `C_p(X) - 2 = P(X)^2 (X - 2)`, `P(2) = p` (`p ≠ 2`), Vieta–Fibonacci & binomial formulas, `p = 2` sharpness witness |
| [`RealChebotarev.lean`](Papers/arxiv_2506_02947/RealChebotarev.lean) | Sec. 1 & 3 (`th:introReal`, `VandermondeCosine`, `rem:Cos`, phase retrieval) | `substChebAlgHom`, `realChebotarevVandermonde`, `cosVandermonde`, `cosineTransformMatrix`, real & cosine-transform Chebotarëv theorems, `p = 7` example, complement property & real phase retrieval |
| [`FiniteFieldCyclotomic.lean`](Papers/arxiv_2506_02947/FiniteFieldCyclotomic.lean) | Sec. 4 (`def:FourierFiniteField`, `fig:CyclotomicFinite`, `thm:CommutingDiagrams`, `fig:CyclotomicFiniteSmallOrder`) | Splitting of `Φ_p` in `(ZMod q)[X]`, `liftZModPoly`, `finiteFieldFourierMatrix`, commuting reduction diagrams & kernels, `p = 7, q = 11` example, `scaleFin`, `schurZeroModCount` (`m_{A,B}`) |
| [`FiniteFieldChebotarev.lean`](Papers/arxiv_2506_02947/FiniteFieldChebotarev.lean) | Sec. 1 & 4 (`shiftIndicesCharq`, `EvaluationSumOfSchur`, `remarkProof`, `FourierFiniteFixedSets`, `FourierfiniteGreater`, `th:introFiniteF`, Zhang Thm. A) | Frobenius shifts, averaged cyclotomic sum, alternative Chebotarëv proof in `ℤ[X]/(Φ_p)`, fixed-set and uniform `maxSchurModDiff` finite-field Chebotarëv theorems, elementary proof of Zhang's Theorem A (`zhangGamma`) |
| [`FiniteFieldNonprimitive.lean`](Papers/arxiv_2506_02947/FiniteFieldNonprimitive.lean) | Sec. 4.1 (`lemmanonprim`, `lines 813–924`) | `frobeniusSubgroup`, coset quotient `(ZMod p)ˣ ⧸ ⟨q⟩`, `nonprimTraceCoeff` (`-trace`), `schurCosetCount`, `sum_substPowAlgHom_adjoinRoot_nonprimitive`, primitive specialization, `p = 7, q = 2` example, `p = 7, q = 11` sign witness |
| [`TableOneBounds.lean`](Papers/arxiv_2506_02947/TableOneBounds.lean) | Sec. 4 (`tab:my_label`, Ex. `p = 7`) | Modular determinant engine `natDetMod`, exact `zhangGamma` and `IsLeast` Zhang primes (`p ∈ {2, 3, 5, 7, 11, 13}`), exact `maxSchurModDiff` and `IsLeast` Corollary `\label{FourierfiniteGreater}` primes (`p ∈ {2, 3, 5, 7}`), `p = 11, 13` witnesses (`186`, `1672`) & primes (`193`, `1697`), `p = 7, q = 17` all-minors theorem |
| [`FiniteFieldExamplesAndErrata.lean`](Papers/arxiv_2506_02947/FiniteFieldExamplesAndErrata.lean) | Sec. 1, 3, & 4 (`ex:F5`, uncertainty, formalization notes) | `uncertainty_of_all_minors_ne_zero` on `(Function.support g).ncard` + `hammingNorm`, `det_submatrix_real_ne_zero_of_zmod`, `p = 5, q = 11` (`F_5`) minors & uncertainty principle, all formalization notes disproofs (`p = 2`, `p = 3` at `q = 2`, `p = 13` at `q = 1619`, Sec. 4.1 sign, `p = 7, q = 11` typos, `p = 7` `t_2^2` minor, `g = 0`) |

## Canonical Shared Carriers Reused

- `TauCeti.diagramSchurPoly`, `TauCeti.weylDimension`, `TauCeti.det_pow_orderEmb_eq_det_vandermonde_mul_eval_diagramSchurPoly`, `TauCeti.hammingNorm_eq_ncard_support`, and `TauCeti.FiniteField.map_minpoly_eq_prod_orbit`
- `Mathlib.InformationTheory.Hamming.hammingNorm`, `Set.ncard` / `Function.support`, `IsCyclotomicExtension.twoCosIntegralPowerBasis`, `Polynomial.Chebyshev.{C, S, T}`, `Polynomial.cyclotomic`, `AdjoinRoot`, `GaloisField`, `ZMod`, `Algebra.trace`
- `PaperLib.Analysis.Fourier.PrimeUncertainty` (`IsPrimitiveRoot.det_pow_mul_ne_zero`, `ZMod.tao_uncertainty_prime`)
- `PaperLib.NumberTheory.Cyclotomic.FrobeniusRamanujan` (`Polynomial.irreducible_cyclotomic_prime_iff_orderOf_eq_sub_one`, `FiniteField.natDegree_minpoly_of_isPrimitiveRoot`)
- `PaperLib.NumberTheory.Cyclotomic.Coset` (`ZMod.cyclotomicCoset`, `ZMod.map_minpoly_pow_val_eq_prod_cyclotomicCoset`)
- `PaperLib.FieldTheory.Minpoly.Charpoly` (`Algebra.trace_eq_neg_finrank_adjoin_mul_coeff_minpoly`)

## Source-to-Lean Correspondence

| Compiled source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2506_02947` |
|:--- |:--- |
| Fourier matrix `F_p` (`L204–216`) | `fourierMatrix`, `finiteFieldFourierMatrix` |
| Theorem `\label{Chebotarev}` (`L219–223`) & Sec. 2 proof (`L310–353`) | `det_submatrix_fourierMatrix_ne_zero_of_evansIsaacs`, `chebotarev_complex_fourierMatrix`, `det_submatrix_fourierMatrix_ne_zero_via_cyclotomic_sum` |
| Theorem `\label{th:introReal}` (`L225–237`) | `det_submatrix_realChebotarevVandermonde_ne_zero`, `det_submatrix_complexRealVandermonde_ne_zero` |
| Theorem `\label{th:introFiniteF}` (`L239–242`) | `chebotarev_finiteField_sufficiently_large`, `chebotarev_finiteField_sufficiently_large_field` |
| Generalized Vandermonde & Schur `s_A`, `\label{Schurevaluation}` (`L282–306`) | `genVandermondeCols`, `schurOfOrderEmb`, `det_genVandermondeCols_eq_vandermonde_mul_schur`, `eval_one_schurOfOrderEmb_rat`, `eval_one_schurOfOrderEmb_int_eq_ediv`, `not_prime_dvd_eval_one_schurOfOrderEmb_int` |
| Real cyclotomic Galois correspondence (`L359–378`) | `realCyclotomicSubfield`, `realCyclotomicGalEquivQuot`, `nonempty_mulEquiv_gal_realCyclotomicSubfield`, `map_realCyclotomicMinpoly_eq_prod`, `realCyclotomicMinpoly_eq_sum_choose` |
| Lemma `\label{Galoisgroupcosine}` (`L383–410`) | `cosinePhi`, `eval_two_cosinePhi`, `aeval_cosinePhi_realCyclotomicGen`, `roots_map_adjoinRoot_realCyclotomicMinpoly` |
| Lemma `\label{evaluationCosineMinPoly}` (`L414–437`) | `chebyshevC_sub_two_eq_minpoly_sq_mul`, `eval_two_realCyclotomicMinpoly`, `eval_two_minpoly_two_ne_two` |
| Theorem `\label{VandermondeCosine}` (`L441–465`) & Ex. `p = 7` (`L467–477`) | `det_genVandermondeCols_two_mul_cos_ne_zero`, `det_submatrix_cosVandermonde_ne_zero`, `det_submatrix_cosVandermondeZero_ne_zero`, `witness_cosVandermonde_seven_not_totally_positive`, `erratum_example_cosVandermonde_seven_t2_sq` |
| Remark `\label{rem:Cos}` (`L479–497`) & real phase retrieval (`L499`) | `cosineTransformMatrix`, `det_submatrix_cosineTransformMatrix_ne_zero`, `complementProperty_of_all_minors_ne_zero`, `realPhaseRetrieval_iff_complementProperty`, `realPhaseRetrieval_cosVandermonde`, `realPhaseRetrieval_chebyshev_cosine` |
| Finite-field cyclotomic splitting (`L504–513`), Ex. `p = 7, q = 11` (`L515–520, 543–549`) | `irreducible_cyclotomic_zmod_iff`, `card_normalizedFactors_cyclotomic_zmod`, `roots_map_cyclotomicFactor_eq_frobenius`, `splits_cyclotomic_zmod_galoisField`, `cyclotomic_seven_zmod_eleven_factorization`, `adjoinRoot_seven_eleven_powers` |
| Zhang's Theorem A (`L522–538`) | `zhangGamma`, `zhangGamma_eq_sup_div`, `not_cyclotomic_zmod_dvd_substPowAlgHom_of_zhangGamma_lt`, `zhang_theorem_A`, `zhang_theorem_A_galoisField` |
| Lemma `\label{shiftIndicesCharq}` (`L554–570`) | `det_submatrix_fourierMatrix_scaleFin_pow`, `det_submatrix_finiteFieldFourierMatrix_eq_zero_iff_forall_range`, `det_submatrix_finiteFieldFourierMatrix_eq_zero_iff_forall_Ico` |
| Diagrams `\label{fig:CyclotomicFinite}`, Lemma `\label{thm:CommutingDiagrams}` (`L572–584, 687–699, 905–916`) | `cyclotomicDiagram_comm`, `ker_comp_zmodPolyToQuot`, `ker_cyclotomicIntToFiniteFactor`, `ker_comp_zmodPolyToQuot_primitive`, `ker_cyclotomicIntToFiniteFactor_primitive` |
| Lemma `\label{EvaluationSumOfSchur}` (`L605–668`) & Remark `\label{remarkProof}` (`L670–683`) | `schurZeroModCount`, `schurZeroModCount_comp_perm`, `sum_Ico_mk_substPowAlgHom_schurOfOrderEmb`, `sum_Ico_mk_substPowAlgHom_schurOfOrderEmb_ediv`, `not_cyclotomic_dvd_substPowAlgHom_via_sum` |
| Theorem `\label{FourierFiniteFixedSets}` (`L701–724`) | `not_cyclotomic_zmod_dvd_substPowAlgHom_of_not_dvd`, `det_submatrix_finiteFieldFourierMatrix_ne_zero_of_not_dvd`, `det_submatrix_fourierMatrix_ne_zero_of_not_dvd`, `det_submatrix_galoisField_fourierMatrix_ne_zero_of_not_dvd` |
| Corollary `\label{FourierfiniteGreater}` (`L730–746`), Ex. `p = 7` (`L754–760`), Table 1 (`L761–772`) | `maxSchurModDiff`, `det_submatrix_fourierMatrix_ne_zero_of_maxSchurModDiff_lt`, `maxSchurModDiff_{two,three,five,seven}`, `zhangGamma_{two,three,five,seven,eleven,thirteen}`, `isLeast_chebotarev_prime_*`, `isLeast_zhang_prime_*`, `maxSchurModDiff_{eleven,thirteen}_witness`, `fourierMatrix_seven_char_seventeen_all_minors_ne_zero`, `erratum_table_one_p_eq_thirteen_q_eq_1619` |
| Example `\label{ex:F5}` (`L779–810`) & uncertainty principle (`L273`) | `fourierFiveInt`, `det_submatrix_fourierFive_zmod_eleven_ne_zero`, `det_submatrix_fourierFiveReal_ne_zero`, `uncertainty_of_all_minors_ne_zero`, `uncertainty_of_all_minors_ne_zero_hammingNorm`, `uncertainty_fourierFiveReal` |
| Sec. 4.1 cosets, `m^{(c)}_{A,B}`, Lemma `\label{lemmanonprim}` (`L843–920`), Ex. `p = 7, q = 2` (`L850–856`) | `frobeniusSubgroup`, `card_quot_frobeniusSubgroup`, `nonprimTraceCoeff`, `nonprimTraceCoeff_eq_neg_trace`, `schurCosetCount`, `sum_substPowAlgHom_adjoinRoot_nonprimitive`, `sum_substPowAlgHom_adjoinRoot_primitive_specialization`, `example_seven_two_schur_and_traces` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2506_02947'
lake exe axioms --module 'Papers.arxiv_2506_02947'
```
