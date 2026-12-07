# On gcd-graphs over finite rings (`arXiv:2503.04086`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source file: `generalized_gcd_graphs_new.tex` (`arXiv:2503.04086`, lines 1–651 before `\end{document}`).

### 1. Lemma 3.3(2) (lines 387–395 and proof line 401)

- **Compiled source statement**: Let $\Phi : R \to R'$ be a surjective ring homomorphism, $D = \{\mathcal{I}_1, \dots, \mathcal{I}_k\}$ a set of principal ideals in $R$, and $D' = \{\Phi(\mathcal{I}_1), \dots, \Phi(\mathcal{I}_k)\}$ with $\Phi(\mathcal{I}_i)$ removed whenever $\Phi(\mathcal{I}_i) = 0$. Part (2) states: *"Let $S'$ be the generating set in $R'$ associated with $D'$ as described in Proposition 2.5. Then $\Phi(S) \subseteq S'$. Consequently, $\Phi : G_R(D) \to G_{R'}(D')$ is a graph morphism."*
- **Note**: By Definition 2.1 and Proposition 2.5, $0 \notin S'$. Whenever some $\mathcal{I}_i \in D$ satisfies $\Phi(\mathcal{I}_i) = 0$ (the case explicitly removed from $D'$ on line 389), any generator $s \in S$ with $Rs = \mathcal{I}_i$ satisfies $\Phi(s) = 0 \notin S'$, so $\Phi(S) \not\subseteq S'$. Correspondingly, adjacent vertices $x, y \in R$ with $x - y \in \ker \Phi$ map to the same vertex $\Phi(x) = \Phi(y)$ rather than adjacent vertices in $G_{R'}(D')$.
- **Compiling Lean counterexample**: `Papers.arxiv_2503_04086.counterexample_quotient_image_not_subset` in [Connectivity.lean](Papers/arxiv_2503_04086/Connectivity.lean) instantiates $R = \mathbb{Z}/6\mathbb{Z}$, $R' = \mathbb{Z}/2\mathbb{Z}$, the canonical projection $\Phi : \mathbb{Z}/6\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$, and $D = \{(1), (2)\}$, showing $2 \in S$ while $\Phi(2) = 0 \notin S'$.
- **Amended formalization**:
  - Unconditionally, $\Phi(S) \subseteq S' \cup \{0\}$ (`image_gcdGeneratingSet_subset_insert_zero`), adjacent vertices in $G_R(D)$ map either to equal vertices or to adjacent vertices in $G_{R'}(D')$ (`adj_quotient_of_adj`), and connectedness is preserved (`connected_gcdGraphOfIdeals_quotient`, Lemma 3.3(3)).
  - Under the sharp hypothesis $\Phi(\mathcal{I}) \neq 0$ for all $\mathcal{I} \in D$, both $\Phi(S) \subseteq S'$ (`image_gcdGeneratingSet_subset_of_map_ne_bot`) and strict adjacency preservation `SimpleGraph.Hom` (`gcdGraphOfIdeals_hom_of_surjective`) hold.

### 2. Note on Remark 3.7 (line 449)

- Remark 3.7 notes in the context of the proof of Theorem 3.6 that $G_R(D)$ and $G_{\mathbb{F}_2^r}(D')$ have the same number of connected components. That equality relies on Condition (1) of Theorem 3.6 ($\mathcal{I}_1 + \cdots + \mathcal{I}_k = R$), under which `connectedComponentEquiv_f2Quotient` in [Connectivity.lean](Papers/arxiv_2503_04086/Connectivity.lean) establishes an explicit bijection between the connected components of $G_R(D)$ and $G_{\mathbb{F}_2^r}(D')$. (When $\mathcal{I}_1 + \cdots + \mathcal{I}_k \neq R$, the component counts can differ; e.g. for $R = \mathbb{Z}/6\mathbb{Z}$ and $D = \{(3)\}$, $G_R(D)$ has $3$ components whereas $G_{\mathbb{F}_2^1}(D')$ has $1$.)

## Source & Attribution

- **Title**: *On gcd-graphs over finite rings*
- **Author(s)**: Tung T. Nguyen, Nguyễn Duy Tân
- **Copyright**: Copyright © 2025 Tung T. Nguyen, Nguyễn Duy Tân (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.04086 (`arXiv:2503.04086v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of the compiled mathematical content of Tung T. Nguyen and Nguyễn Duy Tân, *On gcd-graphs over finite rings* (`arXiv:2503.04086`, `generalized_gcd_graphs_new.tex`, lines 1–651 before `\end{document}`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside `namespace Papers.arxiv_2503_04086`.

A minor boundary condition in Lemma 3.3(2) when a quotient homomorphism annihilates an ideal in `D` is documented with a compiling Lean counterexample and sharp amended statements in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Main Formalized Results |
|:--- |:--- |:--- |
| [Basic.lean](Papers/arxiv_2503_04086/Basic.lean) | Section 2 (Gcd-graphs over a finite ring) | Artinian local product decomposition (`artinianLocalRingEquivPi`), Kaplansky's lemma (`kaplansky_lemma`), surjectivity of quotient unit maps (`unitsMap_quotient_surjective`), Cayley and gcd-graphs (`cayleyGraph`, `unitaryCayleyGraph`, `IsGcdGraph`, `gcdGraphOfIdeals`), finite-ring characterizations (`isGcdGraph_iff_exists_finset_principal_ideals`, `isGcdGraph_iff_exists_injective_principal_ideals`), unique unit-coset representation (`exists_unique_unit_quotient_annihilator`, `gcdGeneratingSetEquiv`), Dedekind-domain and global-field principal ideal ring quotients (`isPrincipalIdealRing_quotient_of_ne_bot`, `isPrincipalIdealRing_quotient_ringOfIntegers_numberField`, `isPrincipalIdealRing_quotient_ringOfIntegers_functionField`), and algebraic integrality of adjacency eigenvalues (`isIntegral_eigenvalue_adjMatrix`). |
| [Connectivity.lean](Papers/arxiv_2503_04086/Connectivity.lean) | Section 3 (Connectivity of gcd-graphs) | Connectivity criterion when `unitaryCayleyGraph R` is connected (`connected_gcdGraphOfIdeals_iff_of_connected_unitaryCayleyGraph`), diameter bounds via `unitaryCayleyGraph R` (`diam_gcdGraphOfIdeals_le_card_mul_diam_unitaryCayleyGraph`, `diam_unitaryCayleyGraph_le_three`), quotient functoriality and boundary witness (`quotientIdealSet`, `image_gcdGeneratingSet_subset_insert_zero`, `gcdGraphOfIdeals_hom_of_surjective`, `counterexample_quotient_image_not_subset`, `connected_gcdGraphOfIdeals_quotient`), sums of two units off `𝔽₂`-residue factors (`exists_add_units_of_not_card_residueField_eq_two`, `exists_add_units_of_mem_ker_f2QuotientHom`), main connectivity criterion and sharp diameter bounds `t ≤ diam(G_R(D)) ≤ 2t + diam(G_{𝔽₂^r}(D'))` (`connected_gcdGraphOfIdeals_iff`, `minSpanningIdealCard_le_diam_gcdGraphOfIdeals`, `diam_gcdGraphOfIdeals_le`), component bijection (`connectedComponentEquiv_f2Quotient`), sharpness witness on `(𝔽₃[x]/(x²)) × 𝔽₂` (`sharpness_witness_F3x2_prod_F2`), and `r ≤ 1` specialization (`diam_gcdGraphOfIdeals_le_two_mul_add_one_of_f2FactorCount_le_one`). |
| [SymmetricAlgebra.lean](Papers/arxiv_2503_04086/SymmetricAlgebra.lean) | Section 4, Part 1 (Spectrum of $G_R(D)$, lines 470–524) | Non-degenerate `ZMod n`-linear functionals and symmetric `ZMod n`-algebras (`IsNonDegenerateFunctional`, `IsSymmetricZModAlgebra`, bridge to `LinearMap.IsSymmetricFrobeniusFunctional`), bijection `R ≃ AddChar R ℂ` (`addCharOfFunctional`, `bijective_addCharOfFunctional`), character sum vanishing (`char_sum_eq_zero_of_ne_zero`), induced non-degenerate functional on `R ⧸ (Ideal.span {x}).annihilator` (`quotientFunctional`, `isNonDegenerateFunctional_quotientFunctional`), non-heredity counterexample `𝔽_p[x,y]/(x,y)²` (`not_isSymmetricZModAlgebra_mvPolynomial_quot_max_sq`), closure under monic polynomial extensions and Galois rings (`isSymmetricZModAlgebra_adjoinRoot`, `isSymmetricZModAlgebra_galoisRing`), and realization of every finite commutative ring as a quotient of a finite symmetric `ZMod n`-algebra (`exists_symmetricZModAlgebra_surjective`). |
| [Spectrum.lean](Papers/arxiv_2503_04086/Spectrum.lean) | Section 4, Part 2 (Spectrum of $G_R(D)$, lines 525–645) | Generalized Ramanujan sums (`genRamanujanSum`), ring Euler totient `φ(T)` and Möbius function `μ(T)` (`ringTotient`, `ringMoebius`, product rules `ringTotient_prod`, `ringMoebius_prod`, Dedekind-domain quotients `ringMoebius_dedekind_quotient`), Lamprecht product factorization and evaluation at `1` (`genRamanujanSum_one_pi`, `genRamanujanSum_one`), evaluation at arbitrary `g` (`genRamanujanSum_eq_totient_div_mul_moebius`), iterated annihilator quotients (`quotientAnnihilatorMulEquiv`, `genRamanujanSum_quotientFunctional_eq`), explicit eigenvalues and characteristic polynomial factorization of `gcdGraphOfIdeals D` (`gcdGraphEigenvalue`, `adjMatrix_mulVec_addChar`, `charpoly_adjMatrix_gcdGraphOfIdeals`, `eigenvalues_adjMatrix_gcdGraphOfIdeals`), eigenvalue integrality (`gcdGraphEigenvalue_mem_range_intCast`), and unit-scaling invariance (`gcdGraphEigenvalue_units_mul`). |
| [../arxiv_2503_04086.lean](Papers/arxiv_2503_04086/) | Root export | Publicly re-exports all four modules above. |
