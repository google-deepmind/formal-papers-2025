# Affine Equivalence of Subsets of $\mathbb{F}_2^n$ via Venn Diagrams and Applications to Sidon Sets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Kariane Calta, Sarah Covey, Timothy E. Goldberg, Lauren L. Rose, and Daniel Rose-Levine**, *"Affine Equivalence of Subsets of $\mathbb{F}_2^n$ via Venn Diagrams and Applications to Sidon Sets"*, `arXiv:2509.00556v1` (`arXiv:2509.00556`, submitted 2025-08-30).

All definitions, intermediate lemmas, propositions, theorems, corollaries, concrete examples, Venn cardinality figures, and enumeration tables across Sections 1–7 of `arXiv:2509.00556v1` are formalized inside `namespace Papers.arxiv_2509_00556` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conjecture hypotheses.

## Formalization Notes

The notes below record minor statement discrepancies and typographical notes identified while formalizing Kariane Calta, Sarah Covey, Timothy E. Goldberg, Lauren L. Rose, and Daniel Rose-Levine, *"Affine Equivalence of Subsets of $\mathbb{F}_2^n$ via Venn Diagrams and Applications to Sidon Sets"*, `arXiv:2509.00556v1` (`venn_diagram_method_Aug2025.tex`). None of these items affects the main theorems or applications in Sections 4–7.

### 1. Section 2, line 271 — Cardinality of a $d$-dimensional flat in $\mathbb{F}_2^n$

- **Source text** (`venn_diagram_method_Aug2025.tex`, line 271):
  > *"Moreover, if $F \subseteq \mathbb{F}_2^n$ is a flat of dimension $d$, then $|F| = 2^{d+1}$."*
- **Note**: A $d$-dimensional flat (nonempty affine subspace) $F \subseteq \mathbb{F}_2^n$ is a translate of a $d$-dimensional $\mathbb{F}_2$-linear subspace, so its cardinality is $2^d$ rather than $2^{d+1}$ (an affine basis of $F$ has $d + 1$ points, as used later in Corollary 5.4, line 1765). For instance, a $0$-dimensional flat $\{x\} \subseteq \mathbb{F}_2^n$ has $|F| = 1 = 2^0 \neq 2^1$, and the full space $\mathbb{F}_2^1$ ($d = 1$) has $|\mathbb{F}_2^1| = 2 = 2^1 \neq 2^2$.
- **Formal counterexample and repair** (`Papers/arxiv_2509_00556/AffineZeroSum.lean`):
  - Counterexample: `Papers.arxiv_2509_00556.ncard_coe_affineSpan_zmod_two_ne_two_pow_add_one` shows that for every nonempty $S \subseteq \mathbb{F}_2^n$, the flat $F = \mathrm{aff}(S)$ of affine dimension $d = \mathrm{affineDim}(\mathbb{F}_2, S)$ satisfies $|F| \neq 2^{d+1}$.
  - Exact formula: `Papers.arxiv_2509_00556.ncard_coe_affineSpan_zmod_two` proves $|F| = 2^d$.

### 2. Section 2, Proposition 2.5 (lines 367–369) — Forward direction requires injectivity

- **Source text** (`venn_diagram_method_Aug2025.tex`, lines 367–369):
  > *"A function $f \colon \mathbb{F}_2^n \to \mathbb{F}_2^m$ is affine if and only if $f_*(E(\mathbb{F}_2^n)) \subseteq E(\mathbb{F}_2^m)$."*
- **Note**: In lines 383–385 of the proof, the set image $f_*(\{y, x_1, \dots, x_{2\ell+1}\}) = \{f(y), f(x_1), \dots, f(x_{2\ell+1})\}$ is treated as having distinct elements so that its set sum equals $f(y) + f(x_1) + \dots + f(x_{2\ell+1})$ and its cardinality remains even. When $n \ge 2$ and $f$ is not injective, distinct vectors in an even zero-sum subset can collide under $f$: for the affine coordinate projection $f \colon \mathbb{F}_2^2 \to \mathbb{F}_2^1$, $(x_1, x_2) \mapsto x_1$, the set $X = \mathbb{F}_2^2$ lies in $E(\mathbb{F}_2^2)$ ($|X| = 4$, sum $(0,0) + (0,1) + (1,0) + (1,1) = (0,0)$), whereas $f_*(X) = \mathbb{F}_2^1$ has sum $0 + 1 = 1 \neq 0$ and so $f_*(X) \notin E(\mathbb{F}_2^1)$. Subsequent uses in Theorem 2.6 (line 403) apply Proposition 2.5 exclusively to affine automorphisms $f$ and $f^{-1}$, which are injective, so all downstream results hold unchanged.
- **Formal counterexample and repair** (`Papers/arxiv_2509_00556/AffineZeroSum.lean`):
  - Counterexample: `Papers.arxiv_2509_00556.exists_isAffineMap_not_image_evenZeroSumSets_subset` constructs an affine map $f \colon \mathbb{F}_2^2 \to \mathbb{F}_2^1$ with $f_*(E(\mathbb{F}_2^2)) \not\subseteq E(\mathbb{F}_2^1)$.
  - Reverse direction (unconditional): `Papers.arxiv_2509_00556.isAffineMap_of_image_evenZeroSumSets_subset` proves that $f_*(E(\mathbb{F}_2^n)) \subseteq E(\mathbb{F}_2^m)$ implies $f$ is affine for arbitrary $f$.
  - Repaired equivalence: `Papers.arxiv_2509_00556.isAffineMap_iff_image_evenZeroSumSets_subset` proves the equivalence for injective $f$, and `Papers.arxiv_2509_00556.image_evenZeroSumSets_subset_iff` characterizes $f_*(E(\mathbb{F}_2^n)) \subseteq E(\mathbb{F}_2^m)$ for arbitrary $f$ as "`f` is affine, and either $n \le 1$ or `f` is injective".

### 3. Section 3, Corollary 3.14 (line 1114) — Formal vs. nonempty Venn regions contained in $X \in \mathcal{V}$

- **Source text** (`venn_diagram_method_Aug2025.tex`, line 1114):
  > *"Also each nonempty element of $\mathcal{V}$ contains exactly $2^{r-1}$ nonempty Venn regions."*
- **Note**: In lines 1144–1148 of the proof, for nonempty $X = z_{\mathscr{X}}(\boldsymbol{b}) \in \mathcal{V}$ ($\boldsymbol{b} \neq \boldsymbol{0}$), the proof counts all coordinate vectors $\boldsymbol{a} \in \mathbb{F}_2^r$ satisfying $\boldsymbol{a} \cdot \boldsymbol{b} = 1$, obtaining $2^{r-1}$. Each such $\boldsymbol{a}$ indexes a distinct *formal* Venn region $v_{\mathscr{X}}(\boldsymbol{a}) \in \mathrm{Venn}(S, \mathcal{V})$ (Remark 3.11(4)), but some of these formal regions may be empty as subsets of $S$. For example, on $S = \{0, 1\}$ with $\mathcal{V} = \mathcal{P}(S)$ ($r = 2$) and basis $X_1 = \{0\}$, $X_2 = \{1\}$, the region $v_{\mathscr{X}}(11) = X_1 \cap X_2 = \varnothing$ is empty, so $X_1 = \{0\} \in \mathcal{V}$ contains only $1 \neq 2^{2-1} = 2$ nonempty Venn region (namely $v_{\mathscr{X}}(10) = \{0\}$). Note that the first two sentences of Corollary 3.14 (each nonempty Venn region, and hence each point of $S$, lies in $0$ or $2^{r-1}$ sets in $\mathcal{V}$) hold without modification and are the only parts used later (in Proposition 3.15, lines 1169 and 1178).
- **Formal counterexample and repair** (`Papers/arxiv_2509_00556/VennRegions.lean`):
  - Counterexample: `Papers.arxiv_2509_00556.exists_nonempty_mem_subspace_nonempty_vennRegions_ne` exhibits a finite set $S$, a $2$-dimensional subspace $\mathcal{V} \le \mathcal{P}(S)$, and a nonempty $X \in \mathcal{V}$ containing $1 \neq 2^{2-1}$ nonempty Venn region.
  - Exact formal count: `Papers.arxiv_2509_00556.ncard_vennRegions_toDual_eq_one` proves that every nonzero $X \in \mathcal{V}$ pairs to $1$ with exactly $2^{r-1}$ formal Venn regions in $\mathrm{Venn}(S, \mathcal{V})$.
  - Sharp nonempty bound: `Papers.arxiv_2509_00556.ncard_nonempty_vennRegions_subset_le` and `Papers.arxiv_2509_00556.ncard_nonempty_vennRegions_subset_eq_iff` prove the upper bound $\le 2^{r-1}$ on nonempty Venn regions contained in $X$ together with the necessary and sufficient condition for equality.

### 4. Section 3, Example 3.18 (line 1299) — Bitstring indices for $\{\boldsymbol{a}_4\}$

- **Source text** (`venn_diagram_method_Aug2025.tex`, line 1299):
  > *"$v_{\mathscr{X}}(001) = v_{\mathscr{Y}}(111) = \{\boldsymbol{a}_4\}$."*
- **Note**: In the eight-row display on lines 1285–1300, line 1289 already records $v_{\mathscr{X}}(010) = v_{\mathscr{Y}}(111) = \{\boldsymbol{w}_2, \boldsymbol{a}_9, \boldsymbol{a}_{10}\}$ and line 1291 already records $v_{\mathscr{X}}(001) = v_{\mathscr{Y}}(011) = \{\boldsymbol{w}_3\}$, while the eighth region $\{\boldsymbol{a}_4\} = X_1 \cap X_2 \cap X_3 = Y_1^{\mathsf{c}} \cap Y_2^{\mathsf{c}} \cap Y_3$ (computed in Example 3.9, line 870, and Table 1, line 1056) has bitstring coordinates $v_{\mathscr{X}}(111) = v_{\mathscr{Y}}(001) = \{\boldsymbol{a}_4\}$, with the indices $111$ and $001$ transposed on line 1299. This agrees with $(M^T)^{-1}(111) = 001$ on lines 1307–1312.
- **Formal counterexample and repair** (`Papers/arxiv_2509_00556/RunningExamples.lean`):
  - Disproof of transposed indices: `Papers.arxiv_2509_00556.carrier_vennCoord_runningBasisX_001_and_runningBasisY_111_ne_a4` verifies $v_{\mathscr{X}}(001) \neq \{\boldsymbol{a}_4\}$ and $v_{\mathscr{Y}}(111) \neq \{\boldsymbol{a}_4\}$.
  - Amended identity: `Papers.arxiv_2509_00556.vennCoord_runningBasisX_111_eq_runningBasisY_001` and `Papers.arxiv_2509_00556.vennCoord_runningBasisX_pairs` verify $v_{\mathscr{X}}(111) = v_{\mathscr{Y}}(001)$ with underlying set $\{\boldsymbol{a}_4\}$.

## Source & Attribution

- **Title**: *Affine Equivalence of Subsets of $\mathbb{F}_2^n$ via Venn Diagrams and Applications to Sidon Sets*
- **Author(s)**: Kariane Calta, Sarah Covey, Timothy E. Goldberg, Lauren L. Rose, Daniel Rose-Levine
- **Copyright**: Copyright © 2025 Kariane Calta, Sarah Covey, Timothy E. Goldberg, Lauren L. Rose, Daniel Rose-Levine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.00556 (`arXiv:2509.00556`, formalized from `arXiv:2509.00556v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

- **Ambient spaces and affine geometry**: Subsets $S \subseteq V$ of `ZMod 2`-modules (and concretely `Fin n → ZMod 2` for $\mathbb{F}_2^n$), with affine spans, affine independence, and bundled affine equivalences `V ≃ᵃ[ZMod 2] V` from Mathlib (`affineSpan`, `vectorSpan`, `AffineIndependent`, `AffineMap`, `AffineEquiv`) and flat cardinality via `PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality`.
- **Boolean power-set algebra and formal Venn regions**: Power sets $\mathcal{P}(S)$ carry their canonical Boolean ring structure `AsBoolRing (Set α)` under symmetric difference `∆` and intersection, equipped with a scoped `Module (ZMod 2) (AsBoolRing β)` structure. For any $\mathbb{F}_2$-subspace $\mathcal{V} \le \mathcal{P}(S)$, the basis-independent $\mathbb{F}_2$-vector space of formal Venn regions $\mathrm{Venn}(S, \mathcal{V})$ is modeled via the dual module `Module.Dual (ZMod 2) V`, avoiding coordinate-dependent quotient wrappers while distinguishing multiple empty formal regions and matching nonempty regions bijectively with the equivalence classes $S / {\sim_{\mathcal{V}}}$.
- **7-dimensional cap classifications**: In addition to verifying all extended-basis-type templates, Venn cardinality tables, and coordinate permutation matrices $A, B$ in Section 7 (`CapTemplates.lean`), `CapUniqueness.lean` proves directly from $\mathbb{F}_2$-hyperplane double-counting and Hadamard inversion on Venn region cardinalities that any two $7$-dimensional $11$-caps in $\mathbb{F}_2^n$ are affinely equivalent and any two $7$-dimensional $12$-caps in $\mathbb{F}_2^n$ are affinely equivalent under standard Lean axioms.

## Module Map

| Module | Paper Section(s) | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2509_00556.lean` | Umbrella | Re-exports all eight formalization modules. |
| `Papers/arxiv_2509_00556/AffineZeroSum.lean` | Sec. 1, Sec. 2 | `IsAffineBasis`, `affineDim`, `AffinelyEquivalent`, `IsZeroSumSet`, `IsEvenZeroSumSet`, `evenZeroSumSets`, `IsQuad`, `IsQuadCap`, `runningExampleSet` (Example 2.4), non-injective counterexample and injective repair for Proposition 2.5 (`isAffineMap_iff_image_evenZeroSumSets_subset`), and Theorem 2.6 (`affinelyEquivalent_iff_exists_bijOn_evenZeroSumSets`). |
| `Papers/arxiv_2509_00556/VennRegions.lean` | Sec. 3 | Lemma 3.1, Lemma 3.2, singleton basis Proposition 3.3 (`BoolSet.singletonBasis`), Venn regions and bitstring coordinates (Figure 1), Lemma 3.6, Lemma 3.8, `VennRegion`, `zeroSumCoord`, `vennCoord`, Lemma 3.13, Corollary 3.14, Proposition 3.15, Theorem 3.16 (`vennCoord_eq_vennCoord_transpose_inv_mulVec`), and Corollary 3.17. |
| `Papers/arxiv_2509_00556/VennMaps.lean` | Sec. 4 | `IsSubspaceIso`, Proposition 4.3 (`IsSubspaceIso.vennLinearEquiv`, `IsSubspaceIso.isCardPreserving_vennLinearEquiv`), `vennCardMultiset` invariance (Corollary 4.4), and Theorem 4.5 (`exists_isSubspaceIso_iff_exists_isCardPreserving_linearEquiv`). |
| `Papers/arxiv_2509_00556/ZeroSumSubspace.lean` | Sec. 5 | Proposition 5.1 (`evenZeroSumSubmodule`), `dependentZeroSumSet` and `sumsetMap` (Definition 5.2), Lemma 5.3 (`sumsetLinearEquiv`), Corollary 5.4 (`dependentZeroSumBasis`, `finrank_evenZeroSumSubmodule`), Theorem 5.6, Theorem 5.7 (`affinelyEquivalent_iff_exists_isCardPreserving_vennLinearEquiv`), and the Venn hyperplane-sum cap criterion (`isQuadCap_iff_forall_ne_zero_six_le_sum_vennCoord`). |
| `Papers/arxiv_2509_00556/RunningExamples.lean` | Secs. 3 & 5 Examples | Concrete $\mathbb{F}_2^9$ verifications of Example 5.5, Example 3.9 (Figure 2), Example 3.12 (Table 1), Example 3.18, and the Section 5 Venn-count equivalence example (Table 2: $S_1 \sim S_2$ and $S_1, S_2 \not\sim S_3$). |
| `Papers/arxiv_2509_00556/DiffThreeCaps.lean` | Sec. 6 | Theorem 6.1 (`affinelyEquivalent_iff_vennCardMultiset_and_isolated_of_diff_three`), Lemma 6.2 (`isQuadCap_iff_six_le_pairwise_sums_of_diff_three`), Theorem 6.3 (`exists_quadCap_diff_three_in_ambient_iff`), bijection `diffThreeCapQuotientEquivTriples`, and exact equivalence-class counts in Table 3 (`natCard_diffThreeCapQuotient_table`, $8 \le k \le 27$). |
| `Papers/arxiv_2509_00556/CapUniqueness.lean` | Sec. 7 | $\mathbb{F}_2$-hyperplane fiber identities, Hadamard inversion on Venn region cardinalities, and affine uniqueness of all $7$-dimensional $11$-caps (`affinelyEquivalent_of_isQuadCap_eleven_dim_seven`) and $12$-caps (`affinelyEquivalent_of_isQuadCap_twelve_dim_seven`) in $\mathbb{F}_2^n$. |
| `Papers/arxiv_2509_00556/CapTemplates.lean` | Sec. 7 | Standard basis `dim7StdBasis`, zero-padded embedding `embedFinSeven`, all $10$-cap, $11$-cap, and $12$-cap templates, their Venn cardinality diagrams and tables, matrices $A, B$, and pairwise equivalences and non-equivalences. |
