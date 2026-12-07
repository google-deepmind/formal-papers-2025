# On Generalized Rickart $*$-rings (`arXiv:2508.20842v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anil Khairnar and Sanjay More, *"On Generalized Rickart $*$-rings"* (`arXiv:2508.20842v1`).

## Formalization Notes

**Paper**: Anil Khairnar and Sanjay More, *"On Generalized Rickart $*$-rings"*, `arXiv:2508.20842v1` (`OnGeneralizedRickartrings.tex`).

Below we record the statement discrepancies encountered while formalizing `arXiv:2508.20842v1` in Lean 4 under standard Lean axioms, together with the corresponding verified counterexamples and amended statements in `namespace Papers.arxiv_2508_20842`.

---

### 1. Section 2, Example 2.1(ii) (`OnGeneralizedRickartrings.tex`, lines 110–111): Nilpotency Index of $\mathrm{rad}(\mathbb{F}_p G)$

- **Compiled statement**: For a finite abelian $p$-group $G$, the modular group algebra $T = \mathbb{F}_p G$ is a finite commutative local ring whose unique maximal ideal $\mathrm{rad}(T)$ is stated to have index of nilpotency $|G|$.
- **Analysis & counterexample**: While the upper bound $\mathrm{rad}(\mathbb{F}_p G)^{|G|} = 0$ holds for every finite abelian $p$-group $G$, the exact index of nilpotency of the augmentation ideal of $\mathbb{F}_p G$ for $G \cong \prod_i \mathbb{Z}_{p^{e_i}}$ is $1 + \sum_i (p^{e_i} - 1)$, which is strictly smaller than $|G|$ whenever $G$ is non-cyclic. On the Klein four-group $G = \mathbb{Z}_2 \times \mathbb{Z}_2$ ($|G| = 4$) over $\mathbb{F}_2$, every $y \in \mathrm{rad}(\mathbb{F}_2 G)$ satisfies $y^2 = 0$ and $\mathrm{rad}(\mathbb{F}_2 G)^3 = 0$ (`maximalIdeal_pow_three_eq_bot_kleinFour` in `LocalGroupExamples.lean`).
- **Amended formalization**: `LocalGroupExamples.lean` proves locality (`isLocalRing_groupAlgebra`), characterization of the maximal ideal (`maximalIdeal_groupAlgebra_eq`), the general vanishing bound $\mathrm{rad}(\mathbb{F}_p G)^{|G|} = 0$ (`maximalIdeal_pow_card_eq_bot_groupAlgebra`), and that $\mathbb{F}_p G$ is a generalized Rickart $*$-ring (`isGenRickartStarRing_groupAlgebra`) and not a Rickart $*$-ring when $G$ is nontrivial (`not_isRickartStarRing_groupAlgebra`).

---

### 2. Section 2, Proposition 2.3 & Example 2.4 (`OnGeneralizedRickartrings.tex`, lines 118–134): Dimension Threshold $n \ge 4$ for $B_n(R)$

- **Compiled statement**: Definition 2.2 (citing Ahmadi–Golestani–Moussavi 2020, Definition 5.1) defines the triangular matrix $*$-rings $S_n(R), A_n(R), B_n(R), U_n(R), V_n(R)$ for every integer $n \ge 2$, and Proposition 2.3 and Example 2.4 (citing Ahmadi–Moussavi 2021, Theorem 4.6 and Example 4.7) state that $B_n(A)$, $B_n(\mathbb{C})$, and $A \oplus B_n(\mathbb{C})$ are generalized Rickart $*$-rings.
- **Analysis & counterexample**: In the defining formula
  $$B_n(R) = R I_n + \sum_{l=3}^{\lfloor n/2 \rfloor} R V_n^{l-2} + \sum_{i=1}^{\lfloor (n+1)/2 \rfloor + 1} \sum_{j = \lfloor n/2 \rfloor + i - 1}^{n} R E_{i,j},$$
  when $n \in \{2, 3\}$ we have $\lfloor n/2 \rfloor = 1 < 3$ and $\lfloor n/2 \rfloor + i - 1 = i$, so $B_n(R)$ contains every diagonal matrix unit $E_{i,i}$ independently and coincides with the full upper-triangular matrix ring $T_n(R)$. Under the anti-diagonal conjugate-transpose involution $(M^*)_{i,j} = (M_{n+1-j, n+1-i})^*$, the idempotent $E_{0,0} \in B_n(R)$ ($n \in \{2, 3\}$, $0$-indexed) satisfies $E_{0,0} E_{0,0}^* = E_{0,0} E_{n-1,n-1} = 0$ while $E_{0,0}^m = E_{0,0} \ne 0$ for every $m \ge 1$. Consequently, for $n \in \{2, 3\}$ and any nontrivial unital $*$-ring $R$ (in particular $R = \mathbb{C}$), $B_n(R)$ is neither weakly proper nor a generalized Rickart $*$-ring (`not_isGenRickartStarRing_matrixBn_of_le_three`, `not_isGenRickartStarRing_matrixBn_two_complex`, `not_isGenRickartStarRing_matrixBn_three_complex` in `TriangularExamples.lean`).
- **Amended formalization**: For $n \ge 4$, $\lfloor n/2 \rfloor - 1 \ge 1$ forces constant diagonal entries ($B_n(R) \subseteq S_n(R)$), and `isGenRickartStarRing_matrixBn`, `isGenRickartStarRing_prod_matrixBn_complex`, and `vonNeumann_prod_matrixBn_banach` hold for all $n \ge 4$ (while $S_n, V_n, A_n, U_n$ hold for all $n \ge 2$).

---

### 3. Section 2, Proposition 2.14(2) (`OnGeneralizedRickartrings.tex`, line 209): Fixed-Exponent Minimality of $\mathrm{GRP}(x)$

- **Compiled statement**: Proposition 2.14(2) states that in a generalized Rickart $*$-ring $R$, if $\mathrm{GRP}(x) = e$, then $e$ is the smallest projection such that $x^n e = x^n$ *"for some $n \in \mathbb{N}$"*.
- **Analysis & counterexample**: Unlike the classical index-$1$ right projection $\mathrm{RP}(x)$, generalized right projections can vary with the exponent $n$: if $x \ne 0$ is nilpotent with $x^2 = 0$, $x$ can admit a nonzero generalized right projection $e$ at $n = 1$ while also admitting $\mathrm{GRP}(x) = 0$ at $n = 2$. In the generalized Rickart $*$-ring $M_2(\mathbb{Z}/3\mathbb{Z})$ with transpose involution (`isGenRickartStarRing_matrix_fin_two_zmod_three`), $x = E_{0,1}$ satisfies `IsGenRightProjAt x 1 E_{1,1}` (hence `IsGenRightProj x E_{1,1}`), whereas the projection $f = 0$ satisfies $x^2 f = 0 = x^2$ at exponent $m = 2$ with $E_{1,1} \not\le 0$ (`exists_not_projLE_of_isGenRightProj_ppow_mul_eq` in `WeaklyGeneralized.lean`).
- **Amended formalization**: Matching the paper's proof on lines 217–219, fixing the witness exponent $n$ for `IsGenRightProjAt x n e` gives $e \le f$ for every projection $f$ satisfying $x^n f = x^n$ (`IsGenRightProjAt.projLE_of_ppow_mul_eq`), uniqueness at each fixed exponent (`IsGenRightProjAt.eq_of_same_exp` in `Defs.lean`), and antitonicity $e_n \le e_m$ for $m \le n$ (`IsGenRightProjAt.projLE_of_le` in `Defs.lean`).

---

### 4. Section 2, Proposition 2.25 (`OnGeneralizedRickartrings.tex`, lines 356–375): Non-Unital Characterization Requires $l(R) = \{0\}$

- **Compiled statement**: For a (not necessarily unital) $*$-ring $R$, $R$ is a generalized weakly Rickart $*$-ring if and only if $*$ is weakly proper and for every $x \in R$ there exist $n \in \mathbb{N}$ and a projection $e \in R$ such that $r(x^n) = r(e)$.
- **Analysis & counterexample**: In the proof of $(2) \Rightarrow (1)$ (lines 371–372), the deduction $e(1 - e) = 0 \implies 1 - e \in r(x^n) \implies x^n(1 - e) = 0 \implies x^n = x^n e$ uses a multiplicative identity $1 \in R$. When the left annihilator of the ring $l(R) = \{a \in R \mid a R = 0\}$ is nontrivial, $r(x^n) = r(e)$ no longer forces $x^n e = x^n$: on the non-unital $*$-subring `antiDiagBlockSubring` $\subseteq M_3(\mathbb{Z})$ of matrices vanishing in column $0$ and row $2$ (supported on entries $(0,1), (0,2), (1,1), (1,2)$ under anti-diagonal transpose), $*$ is weakly proper and every element satisfies $r(x^2) = r(e)$ for $e = 0$ or $e = E_{1,1}$, yet $x = 2 E_{1,1} + E_{1,2}$ satisfies $(x^n e)_{1,2} = 2^n e_{1,2} \ne 2^{n-1} = (x^n)_{1,2}$ over $\mathbb{Z}$ for all $n \ge 1$ and admits no generalized right projection (`not_isGenWeaklyRickartStarRing_antiDiagBlockSubring` in `WeaklyGeneralized.lean`).
- **Amended formalization**: Direction $(1) \Rightarrow (2)$ holds unconditionally (`IsGenWeaklyRickartStarRing.weaklyProper_and_exists_rightAnnElem_eq`), and the equivalence $(1) \Leftrightarrow (2)$ holds sharply under $l(R) = \{0\}$ (`isGenWeaklyRickartStarRing_iff_of_leftAnn_univ_eq_zero`), which automatically includes all unital $*$-rings.

---

### 5. Section 3, Theorem 3.6 (`OnGeneralizedRickartrings.tex`, lines 500–551): Nilpotent Torsion in Generalized Unitification

- **Compiled statement**: Theorem 3.6 states that a generalized weakly Rickart $*$-ring $R$ can be embedded into a generalized Rickart $*$-ring whenever there exists an involutory integral domain $K$ such that $R$ is a $*$-algebra over $K$ and for every nonzero $\lambda \in K$ there exists a projection $e_\lambda \in R$ such that $\lambda x = 0 \implies \mathrm{GRP}(x) \le e_\lambda$.
- **Analysis & counterexample**: In the classical weakly Rickart setting of Thakare–Waphare (Theorem 3.2), $\mathrm{RP}(x) = 0 \iff x = 0$, so bounding $\mathrm{LP}(x)$ (or $\mathrm{RP}(x)$) on $\lambda$-torsion elements controls all $\lambda$-torsion. In the generalized setting, however, every nilpotent element $x \in R$ satisfies $\mathrm{GRP}(x) = 0 \le 0$ automatically, so condition (3) places no bound on nilpotent $\lambda$-torsion of unbounded nilpotency index. Further, the proof on lines 516–517 equates powers of $a$ to deduce $\lambda m (k e - k) = 0 \implies \lambda (k e - k) = 0$ and writes $(k e - k)^n = \pm (k e - k)$ when $k$ and $e$ need not commute. Concretely, the commutative non-unital $*$-algebra $R_0 = \bigoplus_{k \ge 1} \mathbb{Z}/2^k\mathbb{Z}$ (`DyadicTorsionDirectSum`) with identity involution over $K = \mathbb{Z}$ is a generalized weakly Rickart $*$-ring satisfying condition (3) (`dyadicTorsion_grp_upperBound`), yet $R_0$ admits no injective non-unital ring homomorphism into any generalized Rickart $*$-ring (`not_exists_embedding_genRickartStarRing_of_dyadicTorsion`), and `Unitization ℤ DyadicTorsionDirectSum` is not a generalized Rickart $*$-ring (`not_isGenRickartStarRing_unitization_dyadicTorsion` in `Unitification.lean`).
- **Amended formalization**: Under torsion-freeness of $R$ over $K$ together with local projection corners (`∀ a : R, ∃ e : R, IsStarProjection e ∧ e * a = a ∧ a * e = a`), `Unitization K R` is a generalized Rickart $*$-ring and the canonical embedding $R \hookrightarrow \mathrm{Unitization}(K, R)$ preserves and reflects generalized right projections (`isGenRickartStarRing_unitization_of_exists_corner`, `unitification_genWeaklyRickart_of_exists_corner`), instantiated on both reduced (`finSuppComplexSeq`) and non-reduced non-proper (`FinitelySupportedComplexDualSeq`) non-unital witnesses.

---

### 6. Section 4, Propositions 4.1, 4.2, and 4.6, and Example 4.5 (`OnGeneralizedRickartrings.tex`, lines 558–584, 628–650): Lattice Formulas and Nilpotent Products

- **Compiled statements**:
  1. Proposition 4.1: If $R$ is a generalized Rickart $*$-ring with $\mathrm{GLP}(x) \sim \mathrm{GRP}(x)$ for all $x \in R$, then $R$ satisfies the parallelogram law.
  2. Proposition 4.2: Projections $e, f \in R$ are in position $p'$ if and only if $\mathrm{GLP}(e f) = e$ and $\mathrm{GRP}(e f) = f$.
  3. Proposition 4.6: If $R$ is a generalized Rickart $*$-ring with $\mathrm{GRP}(x) \sim \mathrm{GLP}(x)$ for all $x \in R$, then $R$ has partial comparability (PC).
  4. Example 4.5: Cites $2, 6 \in \mathbb{Z}_{12}$ as orthogonal projections that are not very orthogonal.
- **Analysis & counterexamples**:
  - In Propositions 4.1, 4.2 (`(1) => (2)`), and 4.6, the proofs replace the Rickart index-$1$ identities $e \vee f = f + \mathrm{RP}(e(1 - f))$ and $e \wedge f = e - \mathrm{LP}(e(1 - f))$ by $\mathrm{GRP}$ and $\mathrm{GLP}$, and in Proposition 4.6 assume that $x = e a f \ne 0$ forces $\mathrm{GRP}(x) \ne 0$. When $e(1 - f)$, $e f$, or $e a f$ is nonzero nilpotent of square zero, both $\mathrm{GRP}$ and $\mathrm{GLP}$ vanish at $n = 2$. The $6$-dimensional $\mathbb{Q}$-$*$-subalgebra `R6Subalgebra` $\subseteq M_2(\mathbb{Q}[\varepsilon])$ (`DualNumber ℚ` with transpose involution) is a unital generalized Rickart $*$-ring in which every element satisfies $\mathrm{GLP}(x) \sim \mathrm{GRP}(x)$ (`r6Subalgebra_genLeftProj_equiv_genRightProj`), yet `R6Subalgebra` fails the parallelogram law (`counterexample_parallelogramLaw_genRickart`), possesses projections $e, f$ in position $p'$ with $\mathrm{GLP}(e f) = \mathrm{GRP}(e f) = 0$ (`counterexample_inPositionPPrime_genProj_genRickart`), and fails partial comparability (`counterexample_partialComparability_genRickart` in `Comparability.lean`).
  - In Example 4.5, $2, 6 \in \mathbb{Z}_{12}$ satisfy $2 \cdot 6 = 0$ and admit no separating central projection (`zmod12_two_six_no_central_proj`), but neither $2$ nor $6$ is idempotent ($2^2 = 4$, $6^2 = 0$), and in every abelian unital $*$-ring orthogonal projections are automatically very orthogonal via $h = e$ (`areVeryOrthogonal_of_orthogonal_of_isIdempotentCentral`).
- **Amended formalization**: Proposition 4.3 (`hasParallelogramLaw_iff_inPositionPPrime`) and direction `(2) => (1)` of Proposition 4.2 (`inPositionPPrime_of_isGenLeftProj_isGenRightProj`) hold unconditionally; Propositions 4.1, 4.2, and 4.6 hold for all Rickart $*$-rings and all abelian unital $*$-rings (`hasParallelogramLaw_of_isRickartStarRing`, `inPositionPPrime_iff_isLeftProj_isRightProj`, `inPositionPPrime_iff_of_isIdempotentCentral`, `hasPartialComparability_of_isRickartStarRing`, `hasPartialComparability_of_isIdempotentCentral`); and $E_{11}, E_{22} \in M_2(\mathbb{Z}_3)$ provides a genuine projection witness of orthogonal projections that are not very orthogonal (`zmod3Matrix_orthogonal_not_veryOrthogonal`).

---

### 7. Section 4, Proposition 4.9 (`OnGeneralizedRickartrings.tex`, lines 732–740): Orthogonal Projection Decomposition

- **Compiled statement**: In a generalized Rickart $*$-ring $R$ satisfying the parallelogram law, every pair of projections $e, f \in R$ admits an orthogonal decomposition $e = e' + e''$, $f = f' + f''$ with $e' \sim f'$ and $e f'' = f e'' = 0$.
- **Analysis & counterexample**: The proof sets $e' = \mathrm{GLP}(e f)$ and $f' = \mathrm{GRP}(e f)$ and writes $e f = e' f'$ and $(e - e') e f = 0$; when $e f \ne 0$ satisfies $(e f)^2 = 0$, $e' = f' = 0$ at exponent $n = 2$, so $(e - e') f = e f \ne 0$. Moreover, the statement itself requires binary projection meets or index-$1$ projections: the trivial square-zero extension `CantorTrivExt` of locally constant $\mathbb{Q}$-valued functions on $\{0, 1\}^{\mathbb{N}}$ by finitely supported rational kernels is a unital generalized Rickart $*$-ring (with exponent $n = 2$ for every element) satisfying `HasParallelogramLaw` (`hasParallelogramLaw_cantorTrivExt`), yet its projections `cantorProjE` and `cantorProjF` admit no orthogonal projection decomposition (`not_hasOrthogonalProjDecomp_cantorProjE_cantorProjF`, `counterexample_orthogonalProjDecomp_genRickart` in `OrthogonalDecomposition.lean`).
- **Amended formalization**: Orthogonal decompositions hold in any unital $*$-ring satisfying `HasParallelogramLaw` whenever the binary projection meets $e \wedge (1 - f)$ and $(1 - e) \wedge f$ exist (`hasOrthogonalProjDecomp_of_isGLB`, `hasOrthogonalProjDecomp_of_forall_exists_isGLB`), whenever $\mathrm{LP}(e f)$ and $\mathrm{RP}(e f)$ exist at exponent $n = 1$ (`hasOrthogonalProjDecomp_of_isLeftProj_isRightProj`)—and hence in every Rickart $*$-ring (`IsRickartStarRing.hasOrthogonalProjDecomp`) and every reduced generalized Rickart $*$-ring (`IsGenRickartStarRing.hasOrthogonalProjDecomp_of_isReduced`)—as well as unconditionally in every abelian unital $*$-ring (`hasOrthogonalProjDecomp_of_isIdempotentCentral`).

## Source & Attribution

- **Title**: *On Generalized Rickart $*$-rings*
- **Author(s)**: Anil Khairnar, Sanjay More
- **Copyright**: Copyright © 2025 Anil Khairnar, Sanjay More (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.20842 (`arXiv:2508.20842v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, proposition, lemma, theorem, corollary, remark, and example in `OnGeneralizedRickartrings.tex` (`arXiv:2508.20842v1`) is formalized in Lean 4 inside `namespace Papers.arxiv_2508_20842` and verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture hypotheses.

General (possibly non-unital) $*$-rings are modeled on `[NonUnitalRing R] [StarRing R]` so that non-unital generalized weakly Rickart $*$-rings (such as finitely supported complex sequences and unitification inputs) inhabit the classes directly and unitality of generalized Rickart $*$-rings is proved non-vacuously. Where compiled claims in `arXiv:2508.20842v1` require refined hypotheses—such as $n \ge 4$ for the triangular matrix algebra $B_n(R)$, fixed-exponent minimality for generalized right projections, trivial left ring annihilator $l(R) = \{0\}$ in non-unital characterizations, torsion-freeness with local projection corners in generalized unitification, and index-$1$ or binary-meet hypotheses for projection lattice formulas—both concrete compiling counterexamples to the unamended statements and sharp amended theorems are proved; see `## Formalization Notes` for details.

## Module Map

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2508_20842/Defs.lean` | Section 1 (lines 53–98) & core definitions | Right/left annihilators (`rightAnn`, `leftAnn`, `rightAnnElem`, `leftAnnElem`), commutants, bicommutants, Peirce corners (`StarProjection.Corner`), bundled $*$-projections (`StarProjection`, `ProjLE`), generalized right/left projections (`IsGenRightProjAt`, `IsGenRightProj`, `IsGenLeftProjAt`, `IsGenLeftProj`), $*$-ring hierarchy (`IsBaerStarRing`, `IsRickartStarRing`, `IsWeaklyRickartStarRing`, `IsGenRickartStarRing`, `IsGenWeaklyRickartStarRing`), proper and weakly proper involutions, Murray–von Neumann equivalence (`ProjEquiv`), `HasParallelogramLaw`, `InPositionPPrime`, `AreVeryOrthogonal`, `HasPartialComparability`, and `HasGenComparability`. |
| `Papers/arxiv_2508_20842/WeaklyGeneralized.lean` | Section 2 (lines 136–410) | Unitality and existence of $\mathrm{GRP}/\mathrm{GLP}$ in generalized Rickart $*$-rings (`exists_unity_of_isGenRickartStarRing`, `exists_isGenRightProjAt_of_isGenRickartStarRing`), orthogonality $\mathrm{GRP}(x)\mathrm{GLP}(y) = 0$ when $xy = 0$, fixed-exponent minimality and $M_2(\mathbb{Z}/3\mathbb{Z})$ cross-exponent witness, $*$-subring, bicommutant, center, Peirce corner, and commutant permanence, weakly proper involution, characterizations (`isGenWeaklyRickartStarRing_iff_of_leftAnn_univ_eq_zero`), finite examples ($\mathbb{Z}/4\mathbb{Z}$, $\mathbb{Z}/12\mathbb{Z}$, $M_4(\mathbb{Z}/4\mathbb{Z})$), finitely supported complex sequences (`finSuppComplexSeq`), and the non-unital $3 \times 3$ anti-diagonal counterexample (`antiDiagBlockSubring`). |
| `Papers/arxiv_2508_20842/LocalGroupExamples.lean` | Section 2, Example 2.1 (lines 107–115) | Unit-or-nilpotent local $*$-ring criterion, exponent stabilization under commutativity, product permanence, complex polynomial quotients $\mathbb{C}[x, y]/(x, y)^n$ (`ComplexPolyQuot`), modular abelian $p$-group algebras $\mathbb{F}_p[G]$ with $\mathrm{rad}(\mathbb{F}_p[G])^{|G|} = 0$ and the Klein four-group witness $\mathrm{rad}(\mathbb{F}_2[\mathbb{Z}_2 \times \mathbb{Z}_2])^3 = 0$, triple direct products $S \oplus T \oplus \mathbb{Z}/p^n\mathbb{Z}$, and Hamilton quaternions over $\mathbb{Z}/2\mathbb{Z}$ (`Quaternion (ZMod 2)`). |
| `Papers/arxiv_2508_20842/TriangularExamples.lean` | Section 2, Definition 2.2, Proposition 2.3 & Example 2.4 (lines 117–135) | Anti-diagonal conjugate-transpose matrix algebra `AntiDiagMatrix n R` equipped with $\ell^1$ Banach $*$-algebra norm and completeness, the five triangular $*$-subalgebras $S_n(R), A_n(R), B_n(R), U_n(R), V_n(R)$ with generator-sum characterizations and norm-closed completeness, generalized Rickart and non-Rickart theorems ($n \ge 2$, and $n \ge 4$ for $B_n$ with $B_2, B_3$ counterexamples), proof that every `VonNeumannAlgebra H` is a Baer $*$-ring (hence Rickart), and infinite-dimensional commutative von Neumann max-norm Banach $*$-algebra direct sums (`vonNeumann_prod_matrixSn_banach`, `groupVonNeumann_int_prod_matrixSn_witness`). |
| `Papers/arxiv_2508_20842/Unitification.lean` | Section 3 (lines 412–551) | Positive power and binomial formulas on `Unitization K R` (`inr_pow_pnat`, `inl_add_inr_pow_pnat`), preservation of proper and weakly proper involutions (`instIsWeaklyProperStarUnitization`), Berberian and Thakare–Waphare unitification theorems for weakly Rickart $*$-rings (`berberian_unitification`, `thakare_waphare_unitification`), the dyadic torsion direct-sum counterexample $\bigoplus_{k \ge 1} \mathbb{Z}/2^k\mathbb{Z}$ (`DyadicTorsionDirectSum`), and the sharp repaired generalized unitification theorem (`unitification_genWeaklyRickart_of_exists_corner`) instantiated on reduced and non-reduced non-unital witnesses. |
| `Papers/arxiv_2508_20842/Comparability.lean` | Section 4 (lines 554–731) | Unconditional equivalence between `HasParallelogramLaw` and equivalence of projections in position $p'$ (`hasParallelogramLaw_iff_inPositionPPrime`), unconditional $(2) \Rightarrow (1)$ of Proposition 4.2, properties of very orthogonal projections, repaired index-$1$ and abelian comparability theorems, $M_2(\mathbb{Z}/3\mathbb{Z})$ non-equivalence and incomparability witnesses, and the $6$-dimensional $\mathbb{Q}$-$*$-subalgebra `R6Subalgebra` $\subseteq M_2(\mathbb{Q}[\varepsilon])$ counterexamples. |
| `Papers/arxiv_2508_20842/OrthogonalDecomposition.lean` | Section 4 (lines 732–740) | Orthogonal projection decomposition predicates (`IsOrthogonalProjDecomp`, `HasOrthogonalProjDecomp`), sharp repaired decomposition theorems under binary meets (`hasOrthogonalProjDecomp_of_isGLB`), index-$1$ projections, Rickart $*$-rings (`IsRickartStarRing.hasOrthogonalProjDecomp`), reduced generalized Rickart $*$-rings, and abelian $*$-rings, plus the Cantor trivial square-zero extension counterexample (`CantorTrivExt`, `counterexample_orthogonalProjDecomp_genRickart`). |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2508_20842
lake exe axioms --module Papers.arxiv_2508_20842
```
