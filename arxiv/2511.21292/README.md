# Automorphism Groups of the Abdón–Torres Function Field and Its Algebraic Geometry Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xubin Hu and Liming Ma, *"The automorphism groups of a maximal function field with the second largest genus and its algebraic geometry codes"* (`arXiv:2511.21292v1`, `Automorphism_group_of_Abdon-Torres_curve.tex`).

## Source & Attribution

- **Title**: *The automorphism groups of a maximal function field with the second largest genus and its algebraic geometry codes*
- **Author(s)**: Xubin Hu, Liming Ma
- **Copyright**: Copyright © 2025 Xubin Hu, Liming Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.21292 (`arXiv:2511.21292v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Structure

- **Exact formalized version**: `arXiv:2511.21292v1` (`Automorphism_group_of_Abdon-Torres_curve.tex`, lines 1–1410 up to `\end{document}`).

### Reusable Background Modules (`PaperLib/FieldTheory/FunctionField/`)

- `Maximal.lean`: Hasse–Weil maximality `FunctionField.IsMaximal`, Hasse–Weil upper and lower rational-place bounds, genus-$0$ maximality, the $L$-polynomial / class-number characterization of maximal function fields, and an elliptic genus-$1$ witness under standard Lean axioms.
- `ZetaDivisibility.lean`: Kleiman–Serre $L$-polynomial divisibility (`FunctionField.kleiman_serre_zetaPolynomial_dvd`) and its maximality-inheritance corollaries (proved unconditionally under standard Lean axioms), together with genus-$0$ base cases and non-subextension sharpness counterexamples.
- `GoppaCodeAut.lean`: coordinate-permutation subgroups `LinearCode.codePermSubgroup`, trivial and all-ones repetition-code automorphism groups, joint divisor stabilizer `TauCeti.Divisor.autStabilizer`, homomorphism `goppaCodeAutHom` and injectivity (Stichtenoth, Proposition 8.2.3), and Stichtenoth's rational code rigidity theorem (Stichtenoth 1990, Lemma 3.5).
- `Wesemeyer.lean`: weighted monomial bases `TauCeti.Place.HasWeightedMonomialBasis`, Wesemeyer's bijectivity theorem (`TauCeti.Divisor.goppaCodeAutHom_bijective_of_wesemeyer`) and group isomorphism `goppaCodePermutationAutEquivOfWesemeyer` (proved unconditionally under standard Lean axioms via `WeightedMonomialCurve.lean`), plus Reed–Solomon base-case and $m = 0$ sharpness witnesses.

### Paper Modules (`Papers/arxiv_2511_21292/`)

| Module | Paper Section / Content | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Sec. 2.3 (Proposition 2.1(1)–(5)), Hermitian witness, rational places, $(x-a)$ and $(y-b)$ | `abdonTorresPoly`, `IsAbdonTorresCoordinates`, `hermitianFixedField_isAbdonTorresCoordinates`, `exists_isAbdonTorresCoordinates`, `inftyPlace`, `affinePlace`, `genus_eq`, `rationalPlaceCard_eq` |
| `WeierstrassSemigroup.lean` | Sec. 2.3 (Proposition 2.1(4)), Sec. 3.1–3.3 (Lemmas 3.2–3.4, Propositions 3.5–3.6, Theorem 3.7) | `isMaximal`, `weierstrassSemigroup_inftyPlace`, `hasWeightedMonomialBasis_inftyPlace`, `principal_tangentLineFun`, `principal_affinePrincipalFun`, `weierstrassSemigroup_classification`, `orbit_inftyPlace`, `stabilizer_inftyPlace` |
| `ExplicitAutomorphisms.lean` | Sec. 2.1, Sec. 3.3 (Proposition 3.8), Sec. 4.1 (Proposition 4.1 jumps, Proposition 4.2) | `autOfTriple`, `cyclicAutSubgroup`, `translationAutSubgroup`, `verticalAutSubgroup`, `explicitAutSubgroup`, `exists_galoisField_two_four_translationAutSubgroup_counterexample`, `abelianConductor_adjoin_x` |
| `AutomorphismGroup.lean` | Sec. 3.1 (Proposition 3.1), Sec. 3.3 (Proposition 3.8, Remark 3.9) | `stabilizer_inftyPlace_eq_explicitAutSubgroup`, `explicitAutSubgroup_eq_top`, `natCard_aut`, `semidirectProductEquivAut`, `eight_mul_genus_sq_lt_natCard_aut` |
| `FullAutFixedField.lean` | Sec. 4.1 (Proposition 4.1), Hilbert different at $P_\infty$ | `verticalAutSubgroup_le_center`, `differentExponent_fixedField_inftyPlace`, `genus_fullAutFixedField_eq_zero`, `nonempty_ratFuncEquiv_fullAutFixedField`, `different_fullAutFixedField` |
| `SubfieldGenus.lean` | Sec. 4.1 (Theorem 4.4) | `exists_fixedField_card_params`, `isMaximal_fixedField`, `int_genus_fixedField_eq`, `genus_fixedField_eq`, `rat_genus_fixedField_eq` |
| `GaloisSubfields.lean` | Sec. 4.2 (Proposition 4.5, Theorem 4.6, Corollaries 4.7–4.8 + counterexamples) | `frobeniusPolyAct`, `productAutSubgroup`, `fixedField_productAutSubgroup`, `genus_fixedField_productAutSubgroup`, `fixedField_cyclicSubgroupOfOrder`, `fixedField_verticalKernelSubgroup`, three finite-field genus counterexamples |
| `BlockAffineCode.lean` | Sec. 5 (wreath-product block-affine codes for Theorem 5.2(2)) | `AffinePerm1`, `blockAffineAction`, `blockAffineCode1`, `blockAffineCode2`, `permutationAutBlockAffineCode1Equiv`, `permutationAutBlockAffineCode2Equiv` |
| `CodeDuality.lean` | Sec. 5 ($C_m^\perp = C_{M-m}$, Lemma 5.3, Proposition 5.4, Lemma 5.6) | `dualParam`, `abdonTorresCode`, `euclideanDual_onePointCode`, `permutationAut_onePointCode_dual`, `picZeroMap_sum_of_goppaEvalCode_eq`, `principal_shiftedY_sub_C_of_mem_fiber`, `principal_shiftedY_sub_C_of_mem_sdiff` |
| `CodePlaceX.lean` | Sec. 5 ($x$-coordinate map and fiber counts) | `placeX`, `placeX_spec`, `placeX_eq_iff`, `card_filter_placeX_eq` |
| `CodeComparison.lean` | Sec. 5 (Lemma 5.5) | `picZeroMap_fiber_sum_eq_zero`, `exists_perm_fiber_x_eq` |
| `CodeRigidity.lean` | Sec. 5 (Lemma 5.7) | `eq_of_eval_add_eq_on_fibers`, `conform_rigidity_of_eval_abdonTorresPoly` |
| `CodeAutomorphismsLow.lean` | Sec. 5 (Lemma 5.1, Theorem 5.2(1)–(3)) | `wesemeyer_goppaCodePermutationAutEquiv`, `abdonTorresCode_permutationAutEquiv_perm`, `abdonTorresCode_permutationAutEquiv_blockAffine`, `abdonTorresCode_permutationAutEquiv_aut_easy` |
| `CodeAutomorphisms.lean` | Sec. 5 (Theorem 5.8, concluding upper-bound repair at line 1225 + counterexample, complete trichotomy) | `abdonTorresCode_permutationAutEquiv_aut_mid`, `abdonTorresCode_permutationAutEquiv_aut`, `not_nonempty_abdonTorresCode_permutationAutEquiv_L1225`, `exists_abdonTorresCode_counterexample_L1225`, `abdonTorresCode_permutationAut_classification` |

## Formalization Notes

All line numbers below refer to the compiled LaTeX source `Automorphism_group_of_Abdon-Torres_curve.tex` (`arXiv:2511.21292v1`, lines 1–1410). Each statement discrepancy below is repairable; we formalize both a standard-Lean-axioms counterexample to the literal printed claim and a proof of the repaired statement together with all downstream results.

1. **Translation subgroup $N$ in Proposition 3.8 (`Automorphism_group_of_Abdon-Torres_curve.tex:559`, `arXiv:2511.21292v1`)**:
   The printed statement describes $N = \{[1, b, c] : b, c \in \mathbb{F}_{q^2},\; h(c) = b^{q+1}\}$ as an elementary abelian $2$-group of order $q^3/2$ (and writes $C \ltimes N$ rather than $N \rtimes C$). From the composition law at line 565, $[1, b, c]^2 = [1, 0, (b^{q+1})^2 + b^{q+1}]$ is nontrivial whenever $b^{q+1} \notin \mathbb{F}_2$, and commutators are nontrivial whenever $b_2 b_1^q + b_1 b_2^q \notin \mathbb{F}_2$; hence for every $n \ge 2$ ($q = 2^n \ge 4$), $N$ is a non-abelian $2$-group of exponent $4$.
   - Repaired statements: `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.semidirectProductEquivAut` ($(N \rtimes C) \simeq^* (F \simeqₐ[k] F)$) and `pow_four_eq_one_of_mem_translationAutSubgroup`.
   - Standard-Lean-axioms counterexamples: `IsAbdonTorresCoordinates.exists_mem_translationAutSubgroup_sq_ne_one`, `IsAbdonTorresCoordinates.exists_mem_translationAutSubgroup_mul_ne_mul`, and the explicit $\mathbb{F}_{16}$ witness `Papers.arxiv_2511_21292.exists_galoisField_two_four_translationAutSubgroup_counterexample` (`ExplicitAutomorphisms.lean`).

2. **Corollary 4.7 (first specialization corollary after Theorem 4.6, `Automorphism_group_of_Abdon-Torres_curve.tex:748-753`, `arXiv:2511.21292v1`)**:
   For $m \mid (q + 1)$, the printed corollary gives the equation $z^{q/2} + z^{q/4} + \cdots + z = w^{(q+1)/m}$ with genus $g(F) = 2^{n-1}(2^{n-1-d} - 1)$ (leaving $d$ unbound and $m$ absent, swapped with the next corollary). Specializing Theorem 4.6 at $p(T) = 1$ ($d = 0$, $G = C_m$) gives $g(F^{C_m}) = \frac{q + 1 - m}{2m}(2^{n-1} - 1)$.
   - Repaired statements: `IsAbdonTorresCoordinates.fixedField_cyclicSubgroupOfOrder`, `genus_adjoin_pow_y`, and `genus_fixedField_cyclicSubgroupOfOrder` (`GaloisSubfields.lean`).
   - Standard-Lean-axioms counterexample: `Papers.arxiv_2511_21292.exists_galoisField_two_six_cyclicFixedField_genus_counterexample` over $\mathbb{F}_{64}$ ($n = 3, m = 3$), where $g(\mathbb{F}_{64}(x^3, y)) = 3 \neq 2^{3-1}(2^{3-1-d} - 1)$ for every $d \in \mathbb{N}$.

3. **Corollary 4.8 (second specialization corollary after Theorem 4.6, `Automorphism_group_of_Abdon-Torres_curve.tex:755-760`, `arXiv:2511.21292v1`)**:
   For a divisor $p(T) \mid H(T)$ of degree $d$, the printed corollary writes the defining equation $z^{H(T)/p(T)} = w$ (omitting the exponent $q + 1$ on $w$, which yields the rational function field $\mathbb{F}_{q^2}(z)$ of genus $0$) and gives the genus formula $\frac{q + 1 - m}{2m}(2^{n-1} - 1)$ with $m$ unbound and $d$ absent. Specializing Theorem 4.6 at $m = 1$ ($G = N_p$) gives $z^{H(T)/p(T)} = x^{q+1}$ with genus $g(F^{N_p}) = 2^{n-1}(2^{n-1-d} - 1)$.
   - Repaired statements: `IsAbdonTorresCoordinates.fixedField_verticalKernelSubgroup`, `genus_adjoin_x_frobeniusPolyAct`, `genus_fixedField_verticalKernelSubgroup`, and `genus_adjoin_pow_succ_frobeniusPolyAct` (`GaloisSubfields.lean`).
   - Standard-Lean-axioms counterexamples: `Papers.arxiv_2511_21292.exists_galoisField_two_six_literalEq_genus_counterexample` over $\mathbb{F}_{64}$ (literal equation $z^{H(T)} = w$ has genus $0$) and `Papers.arxiv_2511_21292.exists_galoisField_two_eight_verticalFixedField_genus_counterexample` over $\mathbb{F}_{256}$ ($n = 4, p(T) = T + 1, d = 1$, where $g(F^{N_{T+1}}) = 24 \neq \frac{17 - m}{2m}(2^3 - 1)$ for all $m \in \mathbb{N}$).

4. **Combined upper bound after Theorem 5.8 (`Automorphism_group_of_Abdon-Torres_curve.tex:1225`, `arXiv:2511.21292v1`)**:
   The concluding summary claims $\mathrm{Aut}(C_m) \cong \mathrm{Aut}(Y_2 / \mathbb{F}_{q^2})$ for $q + 1 \le m \le (q^3 + q^2 - 4q - 2)/2$. However, Theorem 5.2(2) (lines 814–818) shows that for $(q^3 + q^2 - 4q - 4)/2 \le m \le (q^3 + q^2 - 3q - 4)/2$ (which contains $m_0 = (q^3 + q^2 - 4q - 2)/2$ for every $q \ge 4$), $\mathrm{Aut}(C_m) \cong \mathrm{Aff}_1(\mathbb{F}_{q^2}) \rtimes (S_{q/2})^{q^2}$, whose order strictly exceeds $|\mathrm{Aut}(Y_2 / \mathbb{F}_{q^2})| = (q + 1) q^3 / 2$. The sharp combined range is $q + 1 \le m \le (q^3 + q^2 - 4q - 6)/2$ (matching Theorem 5.2(3) at line 819).
   - Repaired statements: `IsAbdonTorresCoordinates.abdonTorresCode_permutationAutEquiv_aut` and the complete classification `IsAbdonTorresCoordinates.abdonTorresCode_permutationAut_classification` (`CodeAutomorphisms.lean`).
   - Standard-Lean-axioms counterexamples: `IsAbdonTorresCoordinates.not_nonempty_abdonTorresCode_permutationAutEquiv_L1225` (for all $n \ge 2$ at $m_0 = (q^3 + q^2 - 4q - 2)/2$) and the explicit $\mathbb{F}_{16}$ witness `Papers.arxiv_2511_21292.exists_abdonTorresCode_counterexample_L1225` at $m_0 = 31$ ($|\mathrm{Aut}(F / \mathbb{F}_{16})| = 160 < 15\,728\,640 = |\mathrm{Aut}(C_{31})|$).

5. **Proof adjustments where the printed statements remain valid**:
   - **Lemma 5.5 (`Automorphism_group_of_Abdon-Torres_curve.tex:993`)**: Case 1 of the proof claims $0 \le s \le q^2 - q - 2$ across the entire interval $q + 1 \le m \le (q^3 - 3q - 2)/2$, which fails near the upper endpoint (e.g., $q = 4, m = 24$ gives $s = 12 > 10$). The lemma statement holds on the full claimed interval: `CodeComparison.lean` proves Case 1 on $q + 1 \le m \le (q^3 - q^2 - 2q)/2$ directly and covers the remaining upper subinterval via Euclidean duality $C_m^\perp = C_{M-m}$.
   - **Lemma 5.7(1) (`Automorphism_group_of_Abdon-Torres_curve.tex:1088`)**: The printed statement says "degree less than $3$" while the proof (lines 1108–1110) and Theorem 5.8 (lines 1174, 1198) use degree $\le 3$. `CodeRigidity.lean` (`eq_of_eval_add_eq_on_fibers`) proves the strictly stronger hypothesis `p₁.natDegree ≤ 3` and `p₂.natDegree ≤ 3`.
   - **Theorem 5.8 (`Automorphism_group_of_Abdon-Torres_curve.tex:1159,1184,1189`)**: The proof assumes $|I| = \lfloor (m - q - 1)/(q/2) \rfloor > 0$ (which is $0$ for $q + 1 \le m \le 3q/2$) and writes a looser numerator in the complement bound at line 1189; `CodeAutomorphisms.lean` handles all $|I| \ge 0$ uniformly and verifies $|[q^2] \setminus (I \cup J)| \ge 4$ directly across the full stated interval $q + 1 \le m \le (q^3 - 3q - 2)/2$.
   - **Proposition 4.1 (`Automorphism_group_of_Abdon-Torres_curve.tex:615`) and Theorem 5.2(3) (`Automorphism_group_of_Abdon-Torres_curve.tex:866`)**: Minor omitted/misprinted algebraic terms inside the proofs ($b^2 y$ at line 615, which has valuation strictly larger than $-2q$ for $q \ge 4$, and $m + A - 1$ for $m - A + 1$ at line 866) do not affect the validity of either statement and are handled rigorously in `ExplicitAutomorphisms.lean`, `FullAutFixedField.lean`, and `CodeAutomorphismsLow.lean`.
