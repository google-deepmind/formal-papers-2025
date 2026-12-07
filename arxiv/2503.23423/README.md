# `arxiv-2503.23423` — Construction of Graph-Directed Invariant Sets of Weak Contractions on Semi-Metric Spaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of:

> Kazuki Okamura, *Construction of graph-directed invariant sets of weak contractions on semi-metric spaces*, *Aequationes Mathematicae* **99** (2025), no. 6, 2631–2656, DOI `10.1007/s00010-025-01189-y` (`arXiv:2503.23423v2`).

## Formalization Notes

Source formalized:

> Kazuki Okamura, *Construction of graph-directed invariant sets of weak contractions on semi-metric spaces*, *Aequationes Mathematicae* **99** (2025), no. 6, 2631–2656 (`arXiv:2503.23423v2`, `gdset-arXiv-v2.tex`).

The main theorem (Theorem 1.1) and all results and examples in Sections 3, 4, and 5 hold under their stated standing assumptions (`complete`, `regular`, and `normal` semi-metric spaces). In Section 2 (*Preliminaries*), where individual preliminary lemmas isolate subsets of these three hypotheses, three statements omit a hypothesis that is present in the cited source paper or subsection header and used in the accompanying proof. Each item below records the compiled location in `arXiv:2503.23423v2`, a brief mathematical explanation, a compiling counterexample under standard Lean axioms, and the amended statement.

---

### 1. Regularity Hypothesis in Theorem 2.4

1. **Compiled source location (`gdset-arXiv-v2.tex`, Section 2.2, lines 291–298, `arXiv:2503.23423v2`)**:
   > We now state some consequences of the regular property.
   >
   > **Theorem 2.4** (Bessenyei and Páles, *J. Nonlinear Convex Anal.* **18** (2017), Theorem 1). Let $(X,d)$ be a complete semi-metric space. Let $\phi$ be a comparison function. Let $T : X \to X$ be a $\phi$-contraction. Then, there exists a unique fixed point of $T$.

2. **Explanation**:
   As indicated by the introductory sentence on line 291, by Theorem 1 of Bessenyei and Páles (*J. Nonlinear Convex Anal.* **18** (2017), 515–524), and by lines 319–320, 345, and 351 of the proof, $(X, d)$ is intended to be a complete **regular** semi-metric space. Without the regular property, a $\phi$-contraction on a nonempty complete (and normal) semi-metric space need not admit a fixed point: Cauchy orbits can converge simultaneously to distinct limits or fail to be fixed by $T$ when $\Phi_d$ is discontinuous at $(0, 0)$.

3. **Compiling counterexample (`Papers/arxiv-2503.23423/SemimetricPreliminaries.lean`)**:
   On the nonempty type `Option ℕ`, `Metric.nonRegularOptionDist` defines $d(x, x) = 0$, $d(\mathrm{some}\;n, \mathrm{some}\;m) = 2^{-\max(n, m)}$ for $n \ne m$, and $d(\mathrm{none}, \mathrm{some}\;n) = d(\mathrm{some}\;n, \mathrm{none}) = 2^{-n}$, while `Metric.nonRegularOptionShift` maps $\mathrm{none} \mapsto \mathrm{some}\;0$ and $\mathrm{some}\;n \mapsto \mathrm{some}\;(n + 1)$:
   - `Metric.isSemimetric_nonRegularOptionDist`, `Metric.isNormalSemimetric_nonRegularOptionDist`, and `Metric.isSemimetricComplete_nonRegularOptionDist` establish that `(Option ℕ, nonRegularOptionDist)` is a complete normal semi-metric space (failing `Metric.IsRegularSemimetric`, `Metric.not_isRegularSemimetric_nonRegularOptionDist`).
   - `Metric.isRightContComparison_max_zero_half`, `Metric.isSemimetricPhiContraction_nonRegularOptionShift`, and `Metric.not_exists_fixedPt_nonRegularOptionShift` prove that `nonRegularOptionShift` is a right-continuous $(1/2)$-contraction with no fixed point.

4. **Amended statement (`Papers/arxiv-2503.23423/SemimetricPreliminaries.lean`)**:
   - `Metric.existsUnique_fixedPt_of_isSemimetricPhiContraction` (with `Metric.IsRegularSemimetric d` and `Metric.IsSemimetricComplete d`) and `Metric.tendsto_iterate_fixedPt_of_isSemimetricPhiContraction`.

---

### 2. Completeness Hypothesis in the Forward Direction of Lemma 2.7

1. **Compiled source location (`gdset-arXiv-v2.tex`, Section 2.3, lines 405–409, `arXiv:2503.23423v2`)**:
   > **Lemma 2.7** (Bessenyei and Pénzes, *Nonlinear Anal.* **220** (2022), Lemma 2). Assume that $(X,d)$ is regular. Let $H \subset X$. Then, $\chi(H) = 0$ if and only if $H$ is a relatively compact subset in $X$.

2. **Explanation**:
   Subsection 2.3 (`line 371`) assumes only that $(X, d)$ is a semi-metric space, whereas Lemma 2 of Bessenyei and Pénzes (*Nonlinear Anal.* **220** (2022), 112853) assumes that $(X, d)$ is a **complete** regular semi-metric space (completeness is also explicitly invoked when Lemma 2.7 is applied in the proof of Lemma 3.5 on line 735). On an incomplete regular normal metric space, a totally bounded subset $H$ satisfies $\chi(H) = 0$ while its closure in $X$ need not be compact. Conversely, relative compactness of $H$ implies $\chi(H) = 0$ on every regular semi-metric space without completeness.

3. **Compiling counterexample (`Papers/arxiv-2503.23423/SemimetricPreliminaries.lean`)**:
   On $X = (0, 1) \subset \mathbb{R}$ (`Set.Ioo (0 : ℝ) 1`) with the Euclidean metric `dist`:
   - `Metric.isRegularSemimetric_dist_Ioo_zero_one` and `Metric.isNormalSemimetric_dist_Ioo_zero_one` verify that $(X, \mathrm{dist})$ is a regular normal semi-metric space.
   - `Metric.semimetricKuratowski_univ_Ioo_zero_one` and `Metric.not_isSemimetricRelCompact_univ_Ioo_zero_one` prove that $H = X$ satisfies $\chi(H) = 0$ while $\overline{H} = X$ is not compact.

4. **Amended statements (`Papers/arxiv-2503.23423/SemimetricPreliminaries.lean`)**:
   - `Metric.semimetricKuratowski_eq_zero_of_isSemimetricRelCompact`: unconditional reverse implication under `Metric.IsRegularSemimetric d`.
   - `Metric.semimetricKuratowski_eq_zero_iff_isSemimetricRelCompact`: full equivalence under `Metric.IsRegularSemimetric d` and `Metric.IsSemimetricComplete d`.

---

### 3. Normality Hypothesis in Lemma 2.9 and Lemma 2.13(i)

1. **Compiled source locations (`gdset-arXiv-v2.tex`, Sections 2.4–2.5, lines 475–483 and 589–593, `arXiv:2503.23423v2`)**:
   - Lemma 2.9 (`lines 475–483`):
     > **Lemma 2.9.** Let $(X,d)$ be a semi-metric space. Let $\phi_i, 1 \le i \le n$, be right-continuous comparison functions on $X$. Let $\phi := \max_{1 \le i \le n} \phi_i$. Let $f_i$ be a $\phi_i$-contraction on $X$. Then, $\bigcup_{i=1}^{n} f_i ( \mathcal{F}(X)) \subset \mathcal{F}(X)$, $d_{HP}\!\left( \bigcup_{i=1}^{n} f_i (A), \bigcup_{i=1}^{n} f_i (B) \right) \le \phi\left( d_{HP}(A, B) \right), \ A, B \in \mathcal{F}(X)$, and $\phi$ is a right-continuous comparison function.
   - Lemma 2.13(i) (`lines 589–590`):
     > **Lemma 2.13(i).** If $(X,d)$ is a semi-metric space, then, $d_{HP}^{\infty}$ is a symmetric pre-metric on $\mathcal{F}(X)^q$.

2. **Explanation**:
   Subsection 2.4 introduces $\mathcal{F}(X)$ and $d_{HP}$ under the subsection assumption that $(X, d)$ is a normal, regular semi-metric space (`line 414`), and the proof of Lemma 2.8(i) (`lines 434–443`) uses normality of $(X, d)$ to show $d_{HP}(A, B) < \infty$ for $A, B \in \mathcal{F}(X)$. Likewise, the proof of Lemma 2.9 (`lines 487, 494–496`) invokes Lemma 2.1 and Lemma 2.2(iii), both of which assume normality of $(X, d)$. When $(X, d)$ is not normal—even if it is complete and regular—two nonempty bounded subsets in $\mathcal{F}(X)$ can have infinite Hausdorff–Pompeiu distance ($d_{HP}(A_1, A_2) = \infty$), and the union $f_1(A_0) \cup f_2(A_0)$ of two contraction images of a nonempty bounded set $A_0 \in \mathcal{F}(X)$ need not be bounded.

3. **Compiling counterexample (`Papers/arxiv-2503.23423/HyperspaceAndProducts.lean`)**:
   On `Metric.ThreeBlock := Fin 3 × ℕ`, `Metric.threeBlockDist` assigns distance $2$ between distinct points in block $0$, distance $1$ between distinct points within block $1$ or within block $2$, and distance $j + k + 4$ between `(b₁, j)` and `(b₂, k)` from distinct blocks $b_1 \ne b_2$:
   - `Metric.isRegularSemimetric_threeBlockDist` and `Metric.isSemimetricComplete_threeBlockDist` prove that `threeBlockDist` is a complete regular semi-metric (failing `Metric.IsNormalSemimetric`, `Metric.not_isNormalSemimetric_threeBlockDist`).
   - `Metric.isSemimetricPhiContraction_threeBlockMaps` and `Metric.not_isSemimetricBounded_threeBlock_union` show that $A_0 = \{0\} \times \mathbb{N}$ is nonempty and bounded and `threeBlockMap₁`, `threeBlockMap₂` are right-continuous $(1/2)$-contractions, yet $f_1(A_0) \cup f_2(A_0)$ is unbounded in `ThreeBlock`.
   - `Metric.semimetricHausdorffEDist_threeBlock_eq_top` shows that the nonempty bounded sets $A_1 = \{1\} \times \mathbb{N}$ and $A_2 = \{2\} \times \mathbb{N}$ satisfy $d_{HP}(A_1, A_2) = \infty$.

4. **Amended statements (`Papers/arxiv-2503.23423/HyperspaceAndProducts.lean`)**:
   - `Metric.nonempty_and_bounded_iUnion_image` and `Metric.semimetricHausdorffDist_iUnion_image_le` (under `Metric.IsNormalSemimetric d` and `[NeZero n]`).
   - `Metric.isSymmetricPremetric_piMaxHausdorffDist` (under `Metric.IsNormalSemimetric d` and `[NeZero q]`).

## Source & Attribution

- **Title**: *Construction of graph-directed invariant sets of weak contractions on semi-metric spaces*
- **Author(s)**: Kazuki Okamura
- **Copyright**: Copyright © 2025 Kazuki Okamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.23423 (`arXiv:2503.23423`); DOI: https://doi.org/10.1007/s00010-025-01189-y; Aequationes Math. 99 (2025), no.6, 2631-2656
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, numbered equations, remark counterexamples, and concrete examples in Sections 1–5 of `arXiv:2503.23423v2` (`gdset-arXiv-v2.tex`) are formalized under standard Lean axioms, with no additional axioms or unproven assumptions:

- **Sections 1.1 & 2.1–2.3 (`SemimetricPreliminaries.lean`)**: symmetric pre-metrics, semi-metrics, open-ball topology, basic triangle sets $\mathcal{I}(u, v)$ and basic triangle functions $\Phi_d(u, v) \in [0, \infty]$, regular and normal properties, boundedness via finite diameter, right-continuous Matkowski–Rus comparison functions, the Bessenyei–Páles fixed-point theorem, Cauchy bounded orbits on regular normal symmetric pre-metrics, Kuratowski's measure of non-compactness $\chi(H)$, the condensing property of weak contractions, and the characterization of relative compactness via $\chi(H) = 0$.
- **Sections 2.4–2.5 (`HyperspaceAndProducts.lean`)**: the hyperspaces $\mathcal{F}(X)$, $\overline{\mathcal{F}}(X)$, and $\mathcal{K}(X)$, the Hausdorff–Pompeiu distance $d_{HP}$ and its normal regular symmetric pre-metric structure on $\mathcal{F}(X)$ and semi-metric structure on $\overline{\mathcal{F}}(X)$, the incomplete-space closed-set counterexample on $(0, \infty) \setminus \{1\}$, the $\ell^\infty$ product spaces $(X^q, d_\infty)$ and $(\mathcal{F}(X)^q, d_{HP}^\infty)$, and weak contractivity of the graph-directed operator $T$.
- **Sections 1.1 & 3 (`GraphDirectedInvariantSet.lean`)**: construction of a $T$-subinvariant singleton vector via fixed points on $(X^q, d_\infty)$, $T$-invariance and boundedness of the countable orbit union $\bigcup_{n \ge 0} T^n(\mathbf{H}_0)$, vanishing of the product Kuratowski measure $\chi^\infty(\mathbf{H}) = 0$, compactness and $T$-invariance of $\overline{\mathbf{H}}$, uniqueness in $\overline{\mathcal{F}}(X)^q$, the main existence, uniqueness, and singleton-orbit approximation theorem (Theorem 1.1), and its $q = 1$ Hutchinson self-similar specialization.
- **Section 4 (`SemimetricTransformer.lean`, `GraphDirectedExamples.lean`)**: semi-metric transformers $\Psi : [0, \infty) \to [0, \infty)$, uniform equivalence and topological invariance of $\Psi \circ d$, generalized inverses $\Psi^{(-1)}$, permanence of normality, regularity, and completeness, concrete transformer families ($t^\alpha$, $\min\{t^\alpha, 1\}$, $(t/(1+t))^\alpha$ including the Dung–Hang Euclidean semi-metric at $\alpha = 4$, and the Cantor–Lebesgue function `TauCeti.cantorFunction`), and the three two-vertex graph-directed examples on $[0, 1]$ (affine base-$7$ Cantor system on $([0, 1], |x-y|^\alpha)$, non-affine rational-quadratic weak contractions, and full-interval overlapping rational maps).
- **Section 5 (`CompatibleDeRhamCore.lean`, `DeRhamGraphAttractor.lean`)**: compatible contraction families on $[0, 1]$, division sets $D^h_{i, n}$ and cylinder intervals $I^h_i(i_1, \dots, i_n)$, coding uniqueness off $D^h_i$, existence, continuity, strict monotonicity, order-isomorphism structure, and uniqueness of the solution pair $(\varphi_1, \varphi_2)$ to the graph-directed de Rham functional equation $g_{i, j} \circ \varphi_j = \varphi_i \circ f_{i, j}$, realization of the planar graph-directed compact attractor as the pair of function graphs $K_i = \{(x, \varphi_i(x)) \mid x \in [0, 1]\}$, and both the affine and Minkowski question-mark-type examples.

Three omitted hypotheses in Section 2 preliminary statements are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Architecture

| Module | Source Coverage (`gdset-arXiv-v2.tex`) | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv-2503.23423.lean` | Umbrella (`Sections 1–5`) | Re-exports all seven leaf modules. |
| `SemimetricPreliminaries.lean` | Section 1.1 (`lines 101–141`), Subsections 2.1–2.3 (`lines 189–411`) | Pre-metrics, basic triangle functions, boundedness (Lemmas 2.1–2.2), comparison functions (Lemma 2.3), Bessenyei–Páles fixed point (Theorem 2.4, Lemma 2.5), and Kuratowski non-compactness (Lemmas 2.6–2.7). |
| `HyperspaceAndProducts.lean` | Section 1.1 (`lines 143–172`), Subsections 2.4–2.5 (`lines 412–623`) | Hyperspaces $\mathcal{F}(X)$, $\overline{\mathcal{F}}(X)$, $\mathcal{K}(X)$, Hausdorff–Pompeiu pre-metric (Lemmas 2.8–2.9, Remark 2.10, Lemma 2.11), product spaces, and graph-directed operator $T$ (Lemmas 2.12–2.14). |
| `GraphDirectedInvariantSet.lean` | Section 1.1 (`lines 173–180`), Section 3 (`lines 625–781`) | Subinvariant singletons, bounded invariant orbit unions, Kuratowski vanishing, closure compactness, uniqueness (Lemmas 3.1–3.2, 3.4–3.6), Theorem 1.1, and $q = 1$ Hutchinson attractors. |
| `SemimetricTransformer.lean` | Section 4 (`lines 785–912`) | Semi-metric transformers $\Psi$, topological invariance (Lemma 4.1), power, Dung–Hang, and Cantor–Lebesgue examples (Example 4.2), generalized inverse $\Psi^{(-1)}$, and permanence (Lemma 4.3, Remark 4.4). |
| `GraphDirectedExamples.lean` | Section 4 (`lines 914–1028`) | Affine base-$7$ Cantor example on $([0, 1], |x-y|^\alpha)$ (Example 4.5), non-affine Matkowski–Rus weak contractions (Example 4.6), and overlapping full-interval example (Example 4.7). |
| `CompatibleDeRhamCore.lean` | Section 5 (`lines 1030–1202`) | Compatible families on $[0, 1]$, division sets, cylinder intervals, well-definedness, and Proposition 5.1 (monotonicity, strict monotonicity, continuity, and functional equation for $(\varphi_1, \varphi_2)$). |
| `DeRhamGraphAttractor.lean` | Section 5 (`lines 1203–1289`) | Planar graph-directed operator on $[0, 1]^2$, iterated division sets $T^n(\mathbf{H}_0) = \mathbf{D}_{n-1}$, graph identity $K_i = \{(x, \varphi_i(x)) \mid x \in [0, 1]\}$, and affine and Minkowski-type examples (Example 5.2). |

## Source Correspondence

| Compiled Source Item (`gdset-arXiv-v2.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1.1, Eq. (1.1) (`lines 158–171`) | `Dynamics.gdSetOp`, `Dynamics.IsGDSubinvariant`, `Dynamics.IsGDInvariant`, `Metric.SemimetricCompactSet` |
| Theorem 1.1 (`lines 174–177`) | `Dynamics.existsUnique_compact_gdInvariant_and_singleton_approx`, `Dynamics.existsUnique_compact_gdInvariant`, `Dynamics.existsUnique_fixedPt_gdCompactOp`, `Dynamics.gdAttractor`, `Dynamics.gdAttractor_eq_closure_iUnion_of_subinvariant` |
| Section 2.1 (`lines 191–210`) | `Metric.isSemimetric_iff_isSymmetricPremetric`, `Metric.basicTriangleSet`, `Metric.basicTriangleFun`, `Metric.basicTriangleFun_eq_semimetricTriangleModulus`, `Metric.IsRegularPremetric`, `Metric.IsNormalPremetric`, `Metric.IsNormalSemimetric`, `Metric.IsSemimetricBounded`, `Metric.semimetricDiam` |
| Lemma 2.1 (`lines 212–215`) | `Metric.isSemimetricBounded_iff_semimetricDiam_lt_top` |
| Lemma 2.2 (`lines 220–228`) | `Metric.isSemimetricBounded_range_of_isSemimetricCauchy`, `Metric.isSemimetricBounded_semimetricThickening`, `Metric.isSemimetricBounded_union` |
| Lemma 2.3 (`lines 264–267`) | `isComparisonFunction_zero_and_apply_lt_self`, `IsRightContComparison.sup`, `IsRightContComparison.finsetSup'` |
| Theorem 2.4 (`lines 293–298`) | `Metric.existsUnique_fixedPt_of_isSemimetricPhiContraction`, `Metric.not_exists_fixedPt_nonRegularOptionShift` |
| Lemma 2.5 (`lines 361–366`) | `Metric.isSemimetricCauchy_and_bounded_iterate` |
| Eq. (2.1) (`lines 373–384`) | `Metric.semimetricKuratowski`, `Metric.semimetricKuratowski_lt_top_of_bounded`, `Metric.semimetricKuratowski_union_le` |
| Lemma 2.6 (`lines 386–391`) | `Metric.semimetricKuratowski_image_lt` |
| Lemma 2.7 (`lines 405–409`) | `Metric.semimetricKuratowski_eq_zero_iff_isSemimetricRelCompact`, `Metric.semimetricKuratowski_eq_zero_of_isSemimetricRelCompact`, `Metric.not_isSemimetricRelCompact_univ_Ioo_zero_one` |
| Lemma 2.8 (`lines 423–426`) | `Metric.isSymmetricPremetric_semimetricHausdorffDist`, `Metric.isNormalPremetric_semimetricHausdorffDist`, `Metric.isRegularPremetric_semimetricHausdorffDist` |
| Lemma 2.9 (`lines 475–483`) | `Metric.nonempty_and_bounded_iUnion_image`, `Metric.semimetricHausdorffDist_iUnion_image_le`, `Metric.not_isSemimetricBounded_threeBlock_union` |
| Remark 2.10 (`lines 510–520`) | `Metric.PosNeOneReal`, `Metric.posNeOneLtOneSet`, `Metric.not_isClosed_image_posNeOneLtOneSet` |
| Lemma 2.11 (`lines 522–525`) | `Metric.isSemimetric_semimetricHausdorffDist`, `Metric.semimetricHausdorffDist_eq_zero_iff_eq` |
| Lemma 2.12 (`lines 554–558`) | `Metric.IsSemimetric.piMax`, `Metric.IsNormalSemimetric.piMax`, `Metric.IsRegularSemimetric.piMax`, `Metric.IsSemimetricComplete.piMax` |
| Lemma 2.13 (`lines 589–593`) | `Metric.isSymmetricPremetric_piMaxHausdorffDist`, `Metric.isNormalPremetric_piMaxHausdorffDist`, `Metric.isRegularPremetric_piMaxHausdorffDist`, `Metric.semimetricHausdorffEDist_threeBlock_eq_top` |
| Lemma 2.14 (`lines 613–622`) | `Dynamics.gdBoundedOp`, `Dynamics.isSemimetricPhiContraction_gdBoundedOp`, `Dynamics.isRightContComparison_gdMaxComparison`, `Dynamics.gdSetOp_preserves_compact` |
| Lemma 3.1 (`lines 630–632`) | `Dynamics.exists_singleton_gdSubinvariant`, `Dynamics.exists_bounded_gdSubinvariant` |
| Lemma 3.2 (`lines 663–665`) | `Dynamics.isBounded_and_gdInvariant_iUnion_iterate_of_subinvariant`, `Dynamics.exists_bounded_gdInvariant` |
| Lemma 3.4 (`lines 710–712`) | `Dynamics.piMaxKuratowski_eq_zero_of_gdInvariant` |
| Lemma 3.5 (`lines 725–729`) | `Dynamics.isCompact_and_gdInvariant_semimetricClosure` |
| Lemma 3.6 (`lines 762–764`) | `Dynamics.eq_of_closedBounded_gdInvariant`, `Dynamics.eq_of_semimetricClosedBoundedSet_gdInvariant` |
| Lemma 4.1 (`lines 795–799`) | `Metric.IsSemimetric.comp_transformer`, `Metric.semimetricTopology_comp_transformer` |
| Example 4.2 (`lines 828–835`) | `Metric.isSemimetricTransformer_rpow`, `Metric.isSemimetricTransformer_min_rpow_one`, `Metric.isSemimetricTransformer_div_one_add_rpow`, `Metric.dungHangSemimetric`, `Metric.isSemimetricTransformer_cantorFunction` |
| Lemma 4.3, Eqs. (4.1)–(4.2), Remark 4.4 (`lines 838–911`) | `Metric.semimetricTriangleModulus_comp_transformer_le`, `Metric.IsSemimetricTransformer.tendsto_transformerGenInv_zero`, `Metric.isNormalSemimetric_comp_of_monotone_pos`, `Metric.IsNormalSemimetric.comp_transformer`, `Metric.IsRegularSemimetric.comp_transformer`, `Metric.IsSemimetricComplete.comp_transformer`, `Metric.areUniformlyEquiv_comp_transformer` |
| Example 4.5 (`lines 914–980`) | `Dynamics.ex1F`, `Dynamics.symm_image_ex1SeqA`, `Dynamics.iterate_gdSetOp_ex1F`, `Dynamics.gdAttractor_ex1_eq`, `Dynamics.coe_image_ex1CantorSet_eq_base7Series`, `Dynamics.disjoint_ex1K₁_ex1K₂`, `Dynamics.ex1K₁_union_ex1K₂_ssubset_cantor` |
| Example 4.6 (`lines 987–1011`) | `Dynamics.ex2F`, `Dynamics.isSemimetricPhiContraction_ex2F`, `Dynamics.not_exists_banach_ex2F00`, `Dynamics.gdAttractor_ex2_eq`, `Dynamics.disjoint_ex2K₁_ex2K₂`, `Dynamics.ex2K₁_union_ex2K₂_ssubset_cantor` |
| Example 4.7 (`lines 1015–1024`) | `Dynamics.ex3F`, `Dynamics.range_ex3F`, `Dynamics.gdAttractor_ex3_eq_univ`, `Dynamics.hutchinsonAttractor_ex3_eq_univ` |
| Section 5 setup, Eqs. (5.1)–(5.5) (`lines 1037–1125`) | `Dynamics.IsCompatibleDeRhamFamily`, `Dynamics.gdDeRhamInterval_split`, `Dynamics.existsUnique_mem_gdDeRhamInterval_prefix_of_notMem`, `Dynamics.tendsto_gdDeRhamMaxLen`, `Dynamics.dense_gdDeRhamDivSet`, `Dynamics.gdDeRhamWordMap_eq_of_eq`, `Dynamics.gdDeRhamSol` |
| Proposition 5.1 (`lines 1128–1201`) | `Dynamics.monotone_gdDeRhamSol`, `Dynamics.strictMono_gdDeRhamSol`, `Dynamics.continuous_gdDeRhamSol`, `Dynamics.comp_gdDeRhamSol_eq`, `Dynamics.gdDeRhamSol_four_equations`, `Dynamics.eq_gdDeRhamSol_of_comp_eq` |
| Section 5 graph realization, Eq. (5.9) (`lines 1203–1240`) | `Dynamics.gdDeRhamGraphOp`, `Dynamics.isGDSubinvariant_gdDeRhamInitSet`, `Dynamics.iterate_gdDeRhamGraphOp_initSet_of_two_le`, `Dynamics.gdDeRhamGraphSet_eq_gdAttractor`, `Dynamics.gdDeRhamGraphSet_eq_graph_gdDeRhamSol` |
| Example 5.2 (`lines 1243–1289`) | `Dynamics.ex5AffineF`, `Dynamics.ex5AffineG`, `Dynamics.ex5Affine_piecewise_le_half`, `Dynamics.ex5Affine_piecewise_half_le`, `Dynamics.gdAttractor_ex5Affine_eq_range`, `Dynamics.ex5MinkowskiG`, `Dynamics.ex5Minkowski_piecewise_le_half`, `Dynamics.ex5Minkowski_piecewise_half_le`, `Dynamics.gdAttractor_ex5Minkowski_eq_range` |
