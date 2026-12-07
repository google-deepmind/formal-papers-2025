# Moerdijk Hopf Algebras of Decorated Rooted Forests (`arXiv:2508.18658v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Loïc Foissy, Xiao-Song Peng, Yunzhou Xie, and Yi Zhang, *"Moerdijk Hopf algebras of decorated rooted forests: an operated algebra approach"*, [`arXiv:2508.18658v1`](https://arxiv.org/abs/2508.18658) (`MHopfalgebra-26Aug26.tex`).

## Source & Attribution

- **Title**: *Moerdijk Hopf algebras of decorated rooted forests: an operated algebra approach*
- **Author(s)**: Loïc Foissy, Xiao-Song Peng, Yunzhou Xie, Yi Zhang
- **Copyright**: Copyright © 2025 Loïc Foissy, Xiao-Song Peng, Yunzhou Xie, Yi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.18658 (`arXiv:2508.18658v1`); arXiv math.RA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations in `Papers.arxiv_2508_18658` are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No extra axioms or external literature axioms are introduced.
- Every compiled definition, construction, lemma, proposition, theorem, corollary, remark, and worked example in `MHopfalgebra-26Aug26.tex` (`arXiv:2508.18658v1`) is formalized cleanly in `Papers/arxiv_2508_18658/` (excluding purely expository literature citations such as Remark 2.5(b) on Moerdijk's Hopf operads).
- Ten source statement/example discrepancies—covering the induced-subforest count in Remark 2.12(b), example matrices/sums in Section 2.5, nilpotent nonzero parameters in Remark 3.4, single-operator ranges vs. $\Omega$-operated coideals in Proposition 4.5, the omitted $\varepsilon_H(f(x)) = 0$ hypothesis in Theorem 4.6(1), and the $X = \emptyset$ case in Remark 4.10—are formalized with explicit counterexamples, sharp characterizations, and repaired theorems; see [Formalization Notes](#formalization-notes).

## Module Architecture

The fifteen modules of `Papers.arxiv_2508_18658` reside under [`Papers/arxiv_2508_18658/`](Papers/arxiv_2508_18658/):

- [`DecoratedForests.lean`](Papers/arxiv_2508_18658/DecoratedForests.lean) — decorated planar rooted trees `DecoratedTree` (`IsInternalOmegaTree`, equivalence to `PaperLib`'s `OrderedTree`), free concatenation monoid `DecoratedForest`, depth filtration, weight grading, free algebra `MoerdijkBialg R μ X Ω`, grafting operators `graftOp`, and universal operated evaluators (`evalForestMonoid`, `evalForestAlg`).
- [`OperatedHopf.lean`](Papers/arxiv_2508_18658/OperatedHopf.lean) — Cartier–Quillen, symmetric, and Connes–Kreimer 1-cocycles (with note on expository Remark 2.5(b)); Goncharov Rota–Baxter operators on cocommutative Hopf algebras (proving the antipode is a Rota–Baxter operator); `OperatedMonoid`, `OperatedAlgebra`, `OperatedBialgHom`, `OperatedBialgEquiv`, and `IsCocycleBialgebra` (with `R[X]` witness and `IsSingleOperatedCoideal` vs. `IsOmegaOperatedCoideal` coideal results).
- [`CocycleBialgebra.lean`](Papers/arxiv_2508_18658/CocycleBialgebra.lean) — free operated monoid/algebra equivalences on forests, recursive deformed coproduct $\Delta_\mu$ (`comulMoerdijkAlgHom`) and counit $\varepsilon_{\mathrm{RT}}$ (`counitMoerdijkAlgHom`), cocommutative $\Omega$-cocycle bialgebra structure on `MoerdijkBialg`, all four coproduct examples, and Proposition 4.5 counterexamples (`not_isOmegaOperatedCoideal_range_graftOp`, `counterexample_range_op_not_omegaOperatedCoideal`).
- [`InducedSubforests.lean`](Papers/arxiv_2508_18658/InducedSubforests.lean) — depth-first pre-order vertex decorations `forestVertexDecor`, $X$-leaf vertex sets `xVertices`, induced subforests $F_I$ (`inducedSubforest`), strictly monotone embeddings `subforestVertexEmb`, vertex-leaf preservation (`IsLeafVertex`, `isLeafVertex_inducedSubforest`), and the Remark 2.12(b) subset cardinality and distinct-subforest counterexample.
- [`SubforestTransitivity.lean`](Papers/arxiv_2508_18658/SubforestTransitivity.lean) — decoration preservation (`forestVertexDecor_inducedSubforest`) and transitivity $(F_I)_J = F_{\iota_I(J)}$ (`inducedSubforest_inducedSubforest`).
- [`CombinatorialCoproduct.lean`](Papers/arxiv_2508_18658/CombinatorialCoproduct.lean) — combinatorial expansion of $\Delta_\mu(F)$ (`comul_basisForest_eq_sum`) and $\Delta_0(F)$ (`comul_zero_basisForest_eq_sum`), full 16-entry four-vertex induced-subforest table, and Section 2.4 expansion examples.
- [`ForestMatrices.lean`](Papers/arxiv_2508_18658/ForestMatrices.lean) — relation symbol alphabet `ForestRelSym`, forest-representable matrices $\mathcal{FM}(X, \Omega)$ (`IsForestRepresentable`, `ForestRepMatrixN`, `ForestRepMatrix`) with forbidden-pattern characterization, planar vertex posets $\le_h$ and $\le_r$ (with reflexivity, antisymmetry, transitivity, and total-order decomposition), and recursive matrix construction `toForestMatrixN`.
- [`ForestMatrixShuffles.lean`](Papers/arxiv_2508_18658/ForestMatrixShuffles.lean) — constructive inverse `ofForestMatrixN` and bijection `forestEquivMatrix`, $(k, l)$-shuffles `shuffles` ($\binom{k+l}{k}$ cardinality), shuffle matrix sets $\mathcal{FM}_\sigma(A, B)$, and $(k, l)$-quasi-shuffles `QuasiShuffle` with `quasiShuffleMatrices`.
- [`ForestMatrixSubforests.lean`](Papers/arxiv_2508_18658/ForestMatrixSubforests.lean) — induced-subforest / submatrix correspondence and descendant-free leaf characterization (`isLeafVertex_iff_forall_isAncestorVertex`), bijections between vertex-subset splits and shuffle/quasi-shuffle matches, plus Section 2.1 tree/grafting examples and Section 2.5 14-forest total-order and 5-matrix examples.
- [`DualProduct.lean`](Papers/arxiv_2508_18658/DualProduct.lean) — symmetric graded dual pairing `forestPairing`, undeformed dual product `dualMul` ($\star$), shuffle-matrix presentation (`dualMul_basisForest_eq_sum_shuffles`) and duality with $\Delta_0$, and deformed quasi-shuffle product `deformedDualMul` ($\star_\mu$) with duality to $\Delta_\mu$.
- [`DualProductExamples.lean`](Papers/arxiv_2508_18658/DualProductExamples.lean) — explicit enumerations of $\mathrm{Sh}(1, 2)$, $\mathrm{Sh}(2, 2)$, and $\mathrm{QSh}(1, 2)$, together with complete $(1, 2)$-shuffle matrix and dual-product verifications (`example_dualMul_leafΩ_graft_leafΩ`, `example_dualMul_leafX_graft_leafΩ`) and the `(123)` erratum disproof.
- [`DualProductTwoTwoExamples.lean`](Papers/arxiv_2508_18658/DualProductTwoTwoExamples.lean) — complete $(2, 2)$-shuffle matrix verifications across all six shuffles (`1 + 1 + 4 + 1 + 5 + 6 = 18` matrices), corrected 18-term dual product expansion for $\bullet_\alpha \bullet_x \star B_\beta^+(\bullet_\gamma)$, and disproofs for the Section 2.5 `(2, 2)` errata.
- [`QuasiShuffleExamples.lean`](Papers/arxiv_2508_18658/QuasiShuffleExamples.lean) — explicit quasi-shuffle matrix calculations in $\mathrm{QSh}(1, 2)$, 5-term deformed dual product $\bullet_x \star_\mu B_\alpha^+(\bullet_x)$, and disproofs of the invalid internal-$X$ tree and `(312)`-matrix claims in Remark 2.24.
- [`MoerdijkHopf.lean`](Papers/arxiv_2508_18658/MoerdijkHopf.lean) — connected graded cocommutative Hopf algebra structure on `MoerdijkBialg R 0 X Ω`, combinatorial ordered-partition antipode (`antipode_basisForest_zero_eq_sum`) and three-vertex examples, sharp `IsEmpty X ∨ IsNilpotent μ` Hopf-existence iff with `ZMod 4` counterexample, and Goncharov Rota–Baxter property of the antipode.
- [`FreeCocycle.lean`](Papers/arxiv_2508_18658/FreeCocycle.lean) — `IsFreeCocycleBialgebra` and `IsFreeCocycleHopfAlgebra`, counit equation `c * (1 + μ * c) = 0`, sharp freeness characterization (`freecocycle_bialgebra_iff`), `ℤ`-counterexample (`counterexample_freecocycle_bialgebra_nonzero`), repaired counit-zero universal property (`freecocycle_bialgebra_of_counit_zero`), unconditional `μ = 0` freeness, initial objects (`X = ∅` and undecorated specializations), scaling morphism `phiScale`, and `IsEmpty X ∨ IsUnit s` bijectivity characterization.

## Formalization Notes

This document records the statement discrepancies observed while formalizing Loïc Foissy, Xiao-Song Peng, Yunzhou Xie, and Yi Zhang, *"Moerdijk Hopf algebras of decorated rooted forests: an operated algebra approach"*, [`arXiv:2508.18658v1`](https://arxiv.org/abs/2508.18658) (`MHopfalgebra-26Aug26.tex`). Every counterexample and repaired statement below is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Invalid matrix entry in Example 2.19 (`MHopfalgebra-26Aug26.tex:1405`, `arXiv:2508.18658v1`)

- **Compiled claim**: In Section 2.5 (Example 2.19), the second matrix listed for $\mathcal{FM}_{(123)}(M(\bullet_\alpha), M(B_\beta^+(\bullet_\gamma)))$ prints row 1 as $(\alpha, =, r, h)$ (line 1405), alongside rows $(\beta, 0, =, h)$ and $(\gamma, 0, 0, =)$.
- **Discrepancy**: The pattern $(r, h, =, h)$ violates planar forest-representability (`rightR_right`): if $v_0 <_r v_1$ and $v_1 <_h v_2$, then necessarily $v_0 <_r v_2$, so the $(1, 3)$-entry must be $r$. The actual matrix representing $\bullet_\alpha B_\beta^+(\bullet_\gamma)$ has row 1 equal to $(\alpha, =, r, r)$.
- **Lean verification**: `Papers.arxiv_2508_18658.example_shuffleMatrices_one_two_omega` (`DualProductExamples.lean`) proves `¬ IsForestRepresentable bad123` for the printed matrix and establishes the exact 2-element set for $\mathcal{FM}_{(123)}$.

### 2. Wrong entry in $M(\bullet_\alpha \bullet_x)$ in Example 2.21 (`MHopfalgebra-26Aug26.tex:1535`, `arXiv:2508.18658v1`)

- **Compiled claim**: In Section 2.5 (Example 2.21), the matrix $A = M(\bullet_\alpha \bullet_x)$ is printed at lines 1534–1537 with row 1 equal to $(\alpha, =, h)$.
- **Discrepancy**: In the concatenation forest $\bullet_\alpha \bullet_x$, the two roots satisfy $v_1 \le_r v_2$ rather than $v_1 \le_h v_2$, so the $(1, 2)$-entry of $M(\bullet_\alpha \bullet_x)$ is $r$ (the symbol `h` corresponds instead to $B_\alpha^+(\bullet_x)$). Subsequent matrices in Example 2.21 implicitly use $A_{1, 2} = r$.
- **Lean verification**: `Papers.arxiv_2508_18658.example_forestMatrix_leafΩ_mul_leafX_relAt` (`DualProductTwoTwoExamples.lean`) proves `relAt A 0 1 = .rightR` and `relAt A 0 1 ≠ .ancH`.

### 3. Omitted fifth matrix and mislabeled trees for $\mathcal{FM}_{(2413)}$ in Example 2.21 (`MHopfalgebra-26Aug26.tex:1593-1621`, `arXiv:2508.18658v1`)

- **Compiled claim**: In Section 2.5 (Example 2.21), $\mathcal{FM}_{(2413)}(A, B)$ is presented as having 4 matrices (lines 1593–1615) matched to 4 trees (lines 1616–1621).
- **Discrepancy**: There are **5** forest-representable matrices in $\mathcal{FM}_{(2413)}(A, B)$:
  1. The fifth matrix—representing $B_\beta^+(\bullet_\alpha B_\gamma^+(\bullet_x))$ with `h` in entries $(1, 4)$ and $(3, 4)$—is omitted from the matrix list at lines 1593–1615.
  2. Matrix 2 (lines 1599–1604) represents $B_\beta^+(B_\alpha^+(\bullet_\gamma)\bullet_x)$ (`\tdquatredeux{$\beta$}{$x$}{$\alpha$}{$\gamma$}`), whereas line 1618 prints `\tdquatretrois{$\beta$}{$\gamma$}{$x$}{$\alpha$}` (which corresponds to the omitted Matrix 5).
  3. Matrix 3 (lines 1605–1609) represents $B_\beta^+(\bullet_\alpha \bullet_\gamma)\bullet_x$, whereas line 1619 prints `\tdquatredeux{$\beta$}{$x$}{$\alpha$}{$\gamma$}` (Matrix 2).
- **Lean verification**: `Papers.arxiv_2508_18658.example_shuffleMatrices_two_two_2413` (`DualProductTwoTwoExamples.lean`) proves the exact 5-element characterization of `shuffleMatrices perm2413 A B` together with `(shuffleMatrices perm2413 A B).card = 5` and `≠ 4`.

### 4. Missing term in the $(2, 2)$ dual product example in Example 2.23 (`MHopfalgebra-26Aug26.tex:1726-1740`, `arXiv:2508.18658v1`)

- **Compiled claim**: The third displayed expansion in Example 2.23 (lines 1726–1740) writes $\bullet_\alpha \bullet_x \star B_\beta^+(\bullet_\gamma)$ as a 17-term sum (also omitting `+` between lines 1728 and 1729).
- **Discrepancy**: Carrying over the omission of Matrix 3's forest from Example 2.21, the term $B_\beta^+(\bullet_\alpha \bullet_\gamma) \bullet_x$ is omitted. The true expansion has $1 + 1 + 4 + 1 + 5 + 6 = 18$ terms.
- **Lean verification**: `Papers.arxiv_2508_18658.example_dualMul_leafΩ_mul_leafX_graft_leafΩ` (`DualProductTwoTwoExamples.lean`) proves the 18-term expansion, and `Papers.arxiv_2508_18658.example_dualMul_two_two_erratum_ne` proves over every nontrivial commutative ring that the 17-term sum differs from `dualMul`.

### 5. Invalid internal-$X$ tree in the Remark 2.24 quasi-shuffle example (`MHopfalgebra-26Aug26.tex:1760-1769`, `arXiv:2508.18658v1`)

- **Compiled claim**: In Section 2.5, the final Remark computes $\bullet_x \star_\lambda B_\alpha^+(\bullet_x)$ and includes the 3-vertex chain `\tdtroisdeux{$\alpha$}{$x$}{$x$}` (lines 1764 and 1767), giving 6 terms counting multiplicity at $\lambda = 1$.
- **Discrepancy**: By definition of $\mathcal{T}(X, \Omega)$ (Section 2.1, line 684), internal vertices must be decorated exclusively by $\Omega$ and $X \cap \Omega = \emptyset$, so $x \in X$ cannot be an internal vertex (`leafX_rightR` rules out the corresponding `(312)`-matrix `[[α, =, h, h], [x, 0, =, h], [x, 0, 0, =]]`). Thus $\mathcal{FM}_{(312)}(M(\bullet_x), M(B_\alpha^+(\bullet_x)))$ has cardinality `2` (not `3`), and the true expansion is the 5-term sum $\bullet_x B_\alpha^+(\bullet_x) + 2 B_\alpha^+(\bullet_x \bullet_x) + B_\alpha^+(\bullet_x)\bullet_x + \lambda B_\alpha^+(\bullet_x)$.
- **Lean verification**: `Papers.arxiv_2508_18658.example_deformedDualMul_leafX_graft_leafX`, `example_quasiShuffle_erratum_not_internal_omega`, `example_quasiShuffle_erratum_matrix_card`, and `example_quasiShuffle_erratum_ne` (`QuasiShuffleExamples.lean`).

### 6. Nilpotent nonzero scalars in Remark 3.4 (`MHopfalgebra-26Aug26.tex:1884-1888`, `arXiv:2508.18658v1`)

- **Compiled claim**: Under the paper's standing assumption that $\mathbf{k}$ is a commutative ring (line 655), Remark 3.4 states that whenever $\lambda \neq 0$ and $X$ is nonempty, $1 + \lambda \bullet_x$ is non-invertible and hence $\mathcal{H}_{\mathrm{RT}}(X, \Omega)$ is not a Hopf algebra.
- **Discrepancy and repair**: When $\lambda \neq 0$ is nilpotent in $\mathbf{k}$, $(1 + \lambda \bullet_x)$ is invertible because $\lambda \bullet_x$ is nilpotent, and $\mathcal{H}_{\mathrm{RT}}(X, \Omega)$ is Takeuchi-conilpotent and admits a Hopf algebra structure. Over any commutative ring `R`, `1 + μ • jX R μ x` is a unit iff `IsNilpotent μ`, and `MoerdijkBialg R μ X Ω` admits a compatible Hopf algebra structure iff `IsEmpty X ∨ IsNilpotent μ`.
- **Lean verification**: `Papers.arxiv_2508_18658.isUnit_one_add_smul_jX_iff`, `exists_hopfAlgebra_moerdijkBialg_iff`, and `counterexample_remark_nonzero_nilpotent_hopf` (`MoerdijkHopf.lean`, concrete witness at `R = ZMod 4`, `μ = 2`).

### 7. Missing counit condition $\varepsilon_H(f(x)) = 0$ in Theorem 4.6(1) (`MHopfalgebra-26Aug26.tex:2054, 2078, 2094-2101`, `arXiv:2508.18658v1`)

- **Compiled claim**: Theorem 4.6(1) (read with Definition 4.4(b), lines 2005–2010) asserts that $(\mathcal{H}_{\mathrm{RT}}(X, \Omega), m_{\mathrm{RT}}, 1, \Delta_\lambda, \varepsilon_{\mathrm{RT}}, (B_\omega^+)_{\omega \in \Omega})$ is the free $\Omega$-cocycle bialgebra on $X$ for arbitrary $\lambda \in \mathbf{k}$, requiring only $\Delta_H(f(x)) = 1_H \otimes f(x) + f(x) \otimes 1_H + \lambda f(x) \otimes f(x)$.
- **Discrepancy and repair**: Lines 2078 and 2094 omit the $+\lambda f(x) \otimes f(x)$ term from `eq:condition`. Retrying line 2096 with that term gives $(\varepsilon_H \otimes \mathrm{id})\Delta_H(f(x)) = 1_{\mathbf{k}} \otimes f(x) + \varepsilon_H(f(x))(1_H + \lambda f(x))$, which implies $\varepsilon_H(f(x))(1_H + \lambda f(x)) = 0$, not $\varepsilon_H(f(x)) = 0$. Taking counit yields $c(1 + \lambda c) = 0$ for $c = \varepsilon_H(f(x))$ (`counit_eq_zero_mul_add_one`), which admits nonzero solutions whenever $\lambda$ has a nonzero element with $1 + \lambda c = 0$ (e.g., $R = \mathbb{Z}$, $\lambda = 1$, $H = \mathbb{Z}$, $f(*) = -1$, where $\varepsilon_H(f(*)) = -1 \neq 0 = \varepsilon_{\mathrm{RT}}(\bullet_*)$ prevents any bialgebra map). Under Definition 4.4(b), freeness holds iff `IsEmpty X ∨ ∀ c : R, c * (1 + μ * c) = 0 → c = 0` (`freecocycle_bialgebra_iff`). Adding the explicit hypothesis `∀ x, counit (f x) = 0` repairs the universal property for every $\lambda \in \mathbf{k}$ (`freecocycle_bialgebra_of_counit_zero`), and the $\lambda = 0$ assertions (`freecocycle_bialgebra_zero`, `freecocycle_hopfAlgebra`) hold unconditionally because $c(1 + 0 \cdot c) = c = 0$.
- **Lean verification**: `Papers.arxiv_2508_18658.counit_eq_zero_mul_add_one`, `freecocycle_bialgebra_iff`, `freecocycle_bialgebra_of_counit_zero`, `counterexample_freecocycle_bialgebra_nonzero`, `freecocycle_bialgebra_zero`, and `freecocycle_hopfAlgebra` (`FreeCocycle.lean`).

### 8. Empty vertex-decoration set $X = \emptyset$ in Remark 4.10 (`MHopfalgebra-26Aug26.tex:2170-2172`, `arXiv:2508.18658v1`)

- **Compiled claim**: Remark 4.10 asserts that the scaling morphism $\phi_\lambda(F) = \lambda^{d_X(F)} F$ (Corollary 4.9) is an isomorphism if and only if $\lambda$ is invertible in $\mathbf{k}$.
- **Discrepancy and repair**: When $X = \emptyset$, every forest $F \in \mathcal{F}(\emptyset, \Omega)$ satisfies $d_X(F) = 0$, so $\phi_\lambda = \mathrm{id}$ is an $\Omega$-operated bialgebra isomorphism for every scalar $\lambda \in \mathbf{k}$, including $\lambda = 0$. The exact criterion is `IsEmpty X ∨ IsUnit s`.
- **Lean verification**: `Papers.arxiv_2508_18658.bijective_phiScale_iff`, `phiScaleEquivOfIsEmpty`, and `counterexample_remark_phiScale_isEmpty` (`FreeCocycle.lean`).

### 9. Distinct induced-subforest count in Remark 2.12(b) (`MHopfalgebra-26Aug26.tex:1064`, `arXiv:2508.18658v1`)

- **Compiled claim**: Remark 2.12(b) states: *"Since there are $2^{|V(F)|}$ subsets of $T_0$, there are $2^{|V(F)|}$ induced forests of $T$."*
- **Discrepancy and repair**: Alongside the typographical variable slips ($T_0$ and $T$ for $V(F)$ and $F$), $2^{|V(F)|}$ counts the indexed family of subsets `I : Finset (Fin F.weight)` (`card_finset_fin_weight`), whereas the set of distinct induced subforests $F_I$ generally has strictly smaller cardinality. Even for the single three-vertex tree $T = B_\omega^+(\bullet_x \bullet_x)$, the distinct subsets $\{1\}$ and $\{2\}$ induce the same subforest $\bullet_x$, so `inducedSubforest T` is not injective and its image has cardinality $6 < 8 = 2^3$.
- **Lean verification**: `Papers.arxiv_2508_18658.card_finset_fin_weight`, `not_injective_inducedSubforest_graft_leafX_mul`, `card_image_inducedSubforest_graft_leafX_mul_lt`, and `counterexample_remark_distinct_inducedSubforests` (`InducedSubforests.lean`).

### 10. Single-operator ranges and $\Omega$-operated coideals in Proposition 4.5 (`MHopfalgebra-26Aug26.tex:2014-2048`, `arXiv:2508.18658v1`)

- **Compiled claim**: Proposition 4.5 asserts that for any $\Omega$-cocycle bialgebra $(H, m, 1_H, \Delta, \varepsilon, (P_\omega)_{\omega \in \Omega})$ and every $\omega \in \Omega$, the subspace $P_\omega(H) := \{P_\omega(h) \mid h \in H\}$ *"is an operated coideal of $H$."* (The notion of `"operated coideal"` is not defined in the compiled text; the proof verifies only that $P_\omega(H)$ is a coalgebra coideal.)
- **Discrepancy and repair**: Every single-operator image $P_\omega(H)$ is unconditionally a coalgebra coideal (`isCoideal_range_op`) and invariant under $P_\omega$ itself (`isSingleOperatedCoideal_range_op`). Full $\Omega$-invariance (`IsOmegaOperatedCoideal`) holds for the joint supremum $\bigvee_{\omega \in \Omega} P_\omega(H)$ (`isOmegaOperatedCoideal_iSup_range_op`) and for individual images $P_\omega(H)$ when `Subsingleton Ω` (`isOmegaOperatedCoideal_range_op_of_subsingleton`), but fails when $|\Omega| \ge 2$: on `MoerdijkBialg R μ X Ω` over any nontrivial commutative ring `R` with distinct labels `ω₁ ≠ ω₂ : Ω`, `P_{ω₁}(P_{ω₂}(1)) = B_{ω₁}^+(\bullet_{ω₂}) \notin P_{ω₂}(H)`.
- **Lean verification**: `Papers.arxiv_2508_18658.isCoideal_range_op`, `isSingleOperatedCoideal_range_op`, `isOmegaOperatedCoideal_iSup_range_op`, `isOmegaOperatedCoideal_range_op_of_subsingleton` (`OperatedHopf.lean`), and `Papers.arxiv_2508_18658.not_isOmegaOperatedCoideal_range_graftOp`, `counterexample_range_op_not_omegaOperatedCoideal` (`CocycleBialgebra.lean`).

### Additional Typographical Notes

Three minor typographical slips in the compiled text of Section 2.5 are corrected silently in the corresponding Lean theorems:
- `MHopfalgebra-26Aug26.tex:1502` (Example 2.20) prints `\sigma=(311)` as a typo for `\sigma=(312)` (`perm312` in `example_shuffleMatrices_one_two_leafX`).
- `MHopfalgebra-26Aug26.tex:1622` (Example 2.21) prints `\mathcal{FM}_{()}(A,B)` with an empty subscript for $\sigma = (3412)$ (`perm3412` in `example_shuffleMatrices_two_two_3412`).
- `MHopfalgebra-26Aug26.tex:1728-1729` omits `+` between `\tdquatreun{$\beta$}{$\gamma$}{$x$}{$\alpha$}` and `\tdtroisdeux{$\beta$}{$\alpha$}{$\gamma$}\tdun{$x$}`.
