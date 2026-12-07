# Formalization of `arXiv:2509.09220v2`: *On the annihilator condition for skew PBW extensions*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, main theorems,
and Section 4 example families from Herrera, Higuera, and Rubiano, *On the annihilator condition
for skew PBW extensions* (`arXiv:2509.09220v2`), together with formal refutations and sharp
repairs for the statement discrepancies documented in [## Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On the annihilator condition for skew PBW extensions*
- **Author(s)**: Karol Herrera, Sebastián Higuera, Andrés Rubiano
- **Copyright**: Copyright © 2025 Karol Herrera, Sebastián Higuera, Andrés Rubiano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.09220 (`arXiv:2509.09220v2`); arXiv math.RA (2025), submitted 2025-09-13, updated 2025-09-16
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Golovashkin–Maximov algebras `Q(a, b, c)` as skew polynomial rings (§4 Example 1,
   `main.tex:455`, `arXiv:2509.09220v2`)**:
   - At `main.tex:455`, for coefficients $a, b, c \in \Bbbk$ ($\operatorname{char}(\Bbbk) = 0$) not
     all zero, the source text states that $Q(a, b, c)$ is neither a skew polynomial ring of
     $\Bbbk$, $\Bbbk[x]$, nor $\Bbbk[y]$.
   - When $a = 0$, $c = 0$, and $b \neq 0$, the relation $yx = bxy$ presents $Q(0, b, 0)$ as the
     pure skew polynomial ring $\Bbbk[x][y; \sigma]$ for the $\Bbbk$-algebra automorphism
     $\sigma(p(x)) = p(bx)$ (and more generally, whenever $c = 0$ and $b \neq 0$, $Q(a, b, 0)$ is
     isomorphic to the Ore extension $\Bbbk[x][y; \sigma, \delta]$ with
     $\delta(x^m) = a (\sum_{j=0}^{m-1} b^j) x^{m+1}$, formalized in
     `Papers.arxiv_2509_09220.gmOreEquiv` and `Papers.arxiv_2509_09220.gmZeroOreEquiv`).
   - Taking $\Bbbk = \mathbb{Q}$ and $(a, b, c) = (0, 2, 0)$ yields an explicit counterexample
     (`Papers.arxiv_2509_09220.gmAlgebra_zero_two_zero_equiv_oreExtension`) and formal
     refutations (`Papers.arxiv_2509_09220.not_gmAlgebra_never_skewPolynomial`,
     `Papers.arxiv_2509_09220.not_gmAlgebra_never_skewPolynomial_ring`,
     `Papers.arxiv_2509_09220.not_gmAlgebra_never_oreExtension`) under standard Lean axioms. All
     downstream Property `(a.c.)` assertions for $c = 0, b \neq 0$ (`main.tex:455–462`) remain true
     and are proved in `Papers.arxiv_2509_09220.gmSPBW`,
     `Papers.arxiv_2509_09220.gmAlgebra_hasRightAnnihilatorCondition`,
     `Papers.arxiv_2509_09220.gmAlgebra_hasLeftAnnihilatorCondition`, and their Theorem
     3.2/3.4/3.5 companions.

2. **Sharp hypotheses for skew bi-quadratic algebras as SPBW extensions (§4 Example 3,
   `main.tex:497, 502`, `arXiv:2509.09220v2`)**:
   - At `main.tex:497`, immediately after defining Bavula's skew bi-quadratic algebras
     $R[x_1,\dots,x_n; \sigma, \delta, Q, \mathbb{A}, \mathbb{B}]$ and their PBW basis condition
     (`main.tex:488–495`), the text states without extra conditions that
     $R[x_1,\dots,x_n; \sigma, \delta, Q, \mathbb{A}, \mathbb{B}] \cong \sigma(R)\langle x_1,\dots,x_n\rangle$.
   - Satisfying Definition 2.1 with base ring $R$ and variables
     $x_1,\dots,x_n$ requires three additional hypotheses: (1) existence of a PBW basis
     (`Papers.arxiv_2509_09220.HasPBWBasis`), (2) injectivity of every endomorphism $\sigma_i$,
     and (3) invertibility of every $q_{ij}$ for $j < i$. Even when a PBW basis exists, $\sigma$
     pairwise commutes, and $q_{ij} \in Z(R) \setminus \{0\}$, the unguarded identification fails:
     - `Papers.arxiv_2509_09220.not_exists_spbw_of_noninjective_sigma`: over
       $R = \mathbb{Z} \times \mathbb{Z}$ with $n = 1$ and $\sigma_0(u, v) = (u, u)$, `SBQAlgebra`
       has a PBW basis (`Papers.arxiv_2509_09220.pairCollapse_sbqa_hasPBWBasis`) yet admits no
       `SkewPBWExtension` structure on `(sbqaRingHom, sbqaVar)`.
     - `Papers.arxiv_2509_09220.not_exists_spbw_of_nonunit_q`: over $R = \mathbb{Z}$ with
       $n = 2$, $\sigma = (\mathrm{id}, \mathrm{id})$, $\delta = 0$,
       $q_{1,0} = 2 \in Z(\mathbb{Z}) \setminus \{0\}$, and $\mathbb{A} = \mathbb{B} = 0$,
       `SBQAlgebra` has a PBW basis and bijective endomorphisms
       (`Papers.arxiv_2509_09220.twoStepDouble_sbqa_hypotheses`), yet admits no
       `SkewPBWExtension` structure because $2$ is not invertible in $\mathbb{Z}$.
   - Additionally, applying Theorem 3.5 at `main.tex:502–504` requires
     bijectivity of each $\sigma_i$ (together with invertibility of $q_{ij}$ for $j < i$).
   - `Papers.arxiv_2509_09220.sbqaSPBW` constructs the canonical `SkewPBWExtension` under these
     sharp hypotheses, and `Papers.arxiv_2509_09220.sbqa_abelianNIppTheorem_right`,
     `Papers.arxiv_2509_09220.sbqa_abelianNIppTheorem_left`,
     `Papers.arxiv_2509_09220.sbqa_sigmaRigidPPTheorem_right`,
     `Papers.arxiv_2509_09220.sbqa_sigmaRigidPPTheorem_left`,
     `Papers.arxiv_2509_09220.sbqa_bijectiveSPBWppTheorem_right`,
     `Papers.arxiv_2509_09220.sbqa_bijectiveSPBWppTheorem_left`,
     `Papers.arxiv_2509_09220.sbqa_pqBaerTheorem_right`, and
     `Papers.arxiv_2509_09220.sbqa_pqBaerTheorem_left` prove all Property `(a.c.)` conclusions.

3. **Notation and hypothesis clarifications (`main.tex:380–403`, `main.tex:474–482`)**:
   - In §4 Example 2 (`main.tex:474–482`), $R$ denotes the ambiskew polynomial ring
     $R(B, \sigma, c, p)$ at `main.tex:469` and is subsequently written for the base ring $B$ in
     the applications of Theorems 3.2–3.5; `Papers/arxiv_2509_09220/Examples/AmbiskewExamples.lean`
     states these applications for the intended base ring $B$
     (`Papers.arxiv_2509_09220.ambiskewRing_hasRightAnnihilatorCondition_of_isBaer` and
     companions).
   - In Theorems 3.3 and 3.4 (`main.tex:380–403`), any abelian right (or left) p.p.-ring is
     reduced (`Ring.IsRightPP.isReduced_of_isIdempotentCentral`,
     `Ring.IsLeftPP.isReduced_of_isIdempotentCentral`) and hence `NI`
     (`Papers.arxiv_2509_09220.isNI_of_isRightPP_of_isIdempotentCentral`,
     `Papers.arxiv_2509_09220.isNI_of_isLeftPP_of_isIdempotentCentral`);
     `Papers.arxiv_2509_09220.abelianNIppTheorem_right`/`_left` and
     `Papers.arxiv_2509_09220.bijectiveSPBWppTheorem_right`/`_left` omit the redundant `NI`
     assumption, and `Papers.arxiv_2509_09220.sigmaRigidPPTheorem_right`/`_left` additionally
     captures the non-bijective deduction at `main.tex:398–403`.

## Scope & Coverage

Every compiled definition, proposition, theorem, and Section 4 example claim in
`main.tex` (Sections 2–4) is formalized under standard Lean axioms:

1. **Section 2 preliminaries** (`Papers/arxiv_2509_09220/Preliminaries.lean`, built on reusable
   `PaperLib` library modules `PaperLib.Algebra.OreExtension.SkewPBW.*` and
   `PaperLib.RingTheory.{Idempotents,Nilpotent,QuasiFrobenius}.*`):
   skew PBW extensions (`SPBWExtension`), quasi-commutative, bijective, derivation-type, and
   endomorphism-type extensions, graded lexicographic monomial order, Gallego–Lezama normal-form
   characterization (`spbwOfNormalForm`, Propositions 2.4–2.5), Reyes–Suárez compatibility and
   rigidity hierarchy (Definition 2.6, Proposition 2.7), `(SA1)` (Definition 3.1), and
   Baer / p.p. / p.q.-Baer / Property `(a.c.)` classes.
2. **Section 3 main theorems** (`Papers/arxiv_2509_09220/MainResults.lean`): Theorems 3.2–3.5
   (right and left variants), `NI` derivation from abelian p.p., plus domain (`A₁(ℚ)`) and
   non-domain reduced (`(ℚ[X] × ℚ[X])[Y; id, (d/dX, 0)]`) joint non-vacuity witnesses.
3. **Section 4 examples** (`Papers/arxiv_2509_09220/Examples/*.lean`):
   - `Examples/GolovashkinMaximov.lean`: Golovashkin–Maximov quadratic algebras `Q(a, b, c)`, Ore
     and SPBW realization for `c = 0, b ≠ 0`, Property `(a.c.)` results via Theorems 3.2–3.5,
     noncommutative witness `Q(1, 2, 0)`, and the `Q(0, 2, 0)` counterexamples to `main.tex:455`.
   - `Examples/Ambiskew.lean` & `Examples/AmbiskewExamples.lean`: Jordan's ambiskew polynomial
     rings `R(B, σ, c, p)`, alternate iterated Ore presentation `B[y; σ][x; σ⁻¹, δ']`,
     generalized Weyl algebra realization `R(B, σ, c, p) ≃ₐ[k] B[w](σ, w)` (and factor GWA
     quotient map), 2-variable SPBW structure `σ(B)⟨y, x⟩`, Property `(a.c.)` applications, and
     concrete witness `R(ℚ[X], X ↦ 2X, X, 2)`.
   - `Examples/SkewBiQuadratic.lean` & `Examples/SkewBiQuadraticExamples.lean`: Bavula's skew
     bi-quadratic algebras `SBQAlgebra` and bi-quadratic algebras `BQAlgebra`, sharp SPBW
     realization `sbqaSPBW` and `bqaSPBW`, explicit counterexamples
     (`not_exists_spbw_of_noninjective_sigma`, `not_exists_spbw_of_nonunit_q`), Property `(a.c.)`
     applications for Theorems 3.3–3.5, and a concrete noncommutative 2-generator witness over `ℚ[X]`.

## Module Inventory

| Module | Source Coverage | Summary |
| :--- | :--- | :--- |
| `Papers/arxiv_2509_09220.lean` | Paper root export | Re-exports `Preliminaries`, `MainResults`, and all `Examples` modules |
| `Papers/arxiv_2509_09220/Preliminaries.lean` | §2 & Def. 3.1 (`main.tex:208–351`) | Definitions 2.1–2.2, Remark 2.3, Propositions 2.4–2.7, Definition 3.1 |
| `Papers/arxiv_2509_09220/MainResults.lean` | §3 (`main.tex:340–425`) | Theorems 3.2–3.5 (right & left), `NI` derivation, domain & non-domain witnesses |
| `Papers/arxiv_2509_09220/Examples/GolovashkinMaximov.lean` | §4 Ex. 1 (`main.tex:447–463`) | `GMAlgebra`, `gmOreEquiv`, `gmSPBW`, `Q(0, 2, 0)` counterexample, `Q(1, 2, 0)` witness |
| `Papers/arxiv_2509_09220/Examples/Ambiskew.lean` | §4 Ex. 2 (`main.tex:465–474`) | `AmbiskewRing`, `ambiskewAltEquiv`, `ambiskewGWAEndo`, `ambiskewRingEquivGWA`, `ambiskewQuotEquivGWA` |
| `Papers/arxiv_2509_09220/Examples/AmbiskewExamples.lean` | §4 Ex. 2 (`main.tex:474–483`) | `ambiskewSPBW`, Property `(a.c.)` applications, `ℚ[X]` witness |
| `Papers/arxiv_2509_09220/Examples/SkewBiQuadratic.lean` | §4 Ex. 3 (`main.tex:485–505`) | `SBQAlgebra`, `BQAlgebra`, `sbqaSPBW`, `bqaSPBW`, Property `(a.c.)` theorems |
| `Papers/arxiv_2509_09220/Examples/SkewBiQuadraticExamples.lean` | §4 Ex. 3 (`main.tex:497`) | `not_exists_spbw_of_noninjective_sigma`, `not_exists_spbw_of_nonunit_q`, `ℚ[X]` witness |

## Selected Declaration Correspondence

- Definition 2.1 (`\label{gpbwextension}`, `main.tex:210–239`) → `Papers.arxiv_2509_09220.SPBWExtension`, `spbw_sigma`, `spbw_delta`, `spbwMonomialBasis`, `spbwCommCoeff`
- Definition 2.2 (`\label{quasicommutative}`, `main.tex:241–254`) → `Papers.arxiv_2509_09220.IsQuasiCommutativeSPBW`, `IsBijectiveSPBW`, `IsDerivationTypeSPBW`, `IsEndomorphismTypeSPBW`
- Remark 2.3 (`\label{definitioncoefficients}`, `main.tex:256–272`) → `Papers.arxiv_2509_09220.spbwSigmaPow`, `spbwDeltaPow`, `spbwTotalDeg`, `spbwGrLexOrder`, `spbwLm`, `spbwLc`, `spbwLt`, `spbwExp`, `spbwDeg`
- Proposition 2.4 (`\label{coefficientes}`, `main.tex:274–284`) → `Papers.arxiv_2509_09220.proposition_2_4_scalar`, `proposition_2_4_scalar_left_inv`, `proposition_2_4_monomial`, `spbwOfNormalForm`
- Proposition 2.5 (`\label{Reyes2015Proposition2.9}`, `main.tex:286–306`) → `Papers.arxiv_2509_09220.proposition_2_5_part1`, `proposition_2_5_part2`
- Definition 2.6 (`\label{Definition3.52008}`, `main.tex:308–314`) → `Papers.arxiv_2509_09220.IsSigmaRigidSPBW`, `IsSigmaCompatibleSPBW`, `IsDeltaCompatibleSPBW`, `IsSigmaDeltaCompatibleSPBW`
- Proposition 2.7 (`\label{colosss}`, `main.tex:318–330`) → `Papers.arxiv_2509_09220.proposition_2_7_part1_right`, `proposition_2_7_part1_left`, `proposition_2_7_part2`, `proposition_2_7_part3_sigma_delta`, `proposition_2_7_part3_delta_sigma`, `isSigmaRigid_iff_isSigmaDeltaCompatible_of_isReduced`, `isReduced_of_isSigmaRigid`
- Definition 3.1 (`main.tex:346–351`) → `Papers.arxiv_2509_09220.IsSA1SPBW`
- Theorem 3.2 (`\label{BaerSA1Theorem}`, `main.tex:359–362`) → `Papers.arxiv_2509_09220.baerSA1Theorem`, `baerSA1Theorem_left`
- Theorem 3.3 (`\label{AbelianNIppTheorem}`, `main.tex:380–384`) → `Papers.arxiv_2509_09220.abelianNIppTheorem_right`, `abelianNIppTheorem_left`
- Theorem 3.4 (`\label{BijectiveSPBWppTheorem}`, `main.tex:392–396`) → `Papers.arxiv_2509_09220.bijectiveSPBWppTheorem_right`, `bijectiveSPBWppTheorem_left`, `sigmaRigidPPTheorem_right`, `sigmaRigidPPTheorem_left`
- Theorem 3.5 (`\label{pqBaerTheorem}`, `main.tex:418–422`) → `Papers.arxiv_2509_09220.pqBaerTheorem_right`, `pqBaerTheorem_left`
- §4 Ex. 1 (`main.tex:447–463`) → `GMAlgebra`, `gmOreEquiv`, `not_gmAlgebra_never_skewPolynomial`, `gmSPBW`, `gmAlgebra_hasRightAnnihilatorCondition`, `gmAlgebra_hasLeftAnnihilatorCondition`
- §4 Ex. 2 (`main.tex:465–483`) → `AmbiskewRing`, `ambiskewAltEquiv`, `ambiskewGWAEndo`, `ambiskewRingEquivGWA`, `ambiskewQuotEquivGWA`, `ambiskewSPBW`, `ambiskewRing_hasRightAnnihilatorCondition_of_isBaer`, etc.
- §4 Ex. 3 (`main.tex:485–505`) → `SBQAlgebra`, `BQAlgebra`, `sbqaSPBW`, `bqaSPBW`, `not_exists_spbw_of_noninjective_sigma`, `not_exists_spbw_of_nonunit_q`, `sbqa_abelianNIppTheorem_*`, `sbqa_bijectiveSPBWppTheorem_*`, `sbqa_pqBaerTheorem_*`
