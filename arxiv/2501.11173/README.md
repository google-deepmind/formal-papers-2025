# How Many Cards Should You Lay Out in Quad-128: A Classification of Caps in $\mathrm{AG}(7, 2)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Karianne Calta, Timothy E. Goldberg, and Lauren L. Rose, *"How Many Cards Should You Lay Out in Quad-128: A Classification of Caps in $\mathrm{AG}(7, 2)$"* (`arXiv:2501.11173v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Karianne Calta, Timothy E. Goldberg, and Lauren L. Rose, *"How Many Cards Should You Lay Out in Quad-128: A Classification of Caps in $\mathrm{AG}(7,2)$"*, `arXiv:2501.11173v1` (submitted 2025-01-19).

All mathematical arguments and main classification results of `arXiv:2501.11173v1` hold under standard Lean axioms. During formalization against `main.tex`, four statement-level discrepancies were identified, accompanied below by compiling counterexamples on the canonical carrier `AG2 7 := Fin 7 → ZMod 2` and sharp amended statements.

---

### 1. Proposition 3.5(2) (`\label{smallD-caps}`, `main.tex` line 516): $k = m$ vs. $k = m + 2$

- **Compiled statement (`arXiv:2501.11173v1`, Section 3, Proposition 3.5(2))**:
  > Let $C$ be an $m$-dimensional $k$-cap in $\mathbb{Z}_2^n$. [...] (2) If $k = m$, then $C = B \cup \{x\}$, where $B$ is independent, and $x$ is the sum of an odd number $r$ of elements of $B$. There is an equivalence class of caps of this form for each odd number $5 \leq r \leq m + 1$.
- **Note**: Every $m$-dimensional subset $C \subseteq \mathbb{Z}_2^n$ possesses an affine basis $B \subseteq C$ of cardinality $|B| = m + 1$ (Remark 2.5, `HasAffineDim.card_ge_add_one`), so $|C| \geq m + 1$ and no $m$-dimensional cap can have cardinality $k = m$. Proposition 3.5 cites Theorem 6.1 of Crager et al., *La Matematica* 2 (2023), 382–419, which classifies caps with $|D| = 1$ dependent element and hence cardinality $k = |B| + 1 = m + 2$.
- **Verified disproof and amended statement (`QuadsAndSmallCaps.lean`)**:
  - Disproof of $k = m$: `Papers.arxiv_2501_11173.not_exists_cap_card_eq_dim` (and in $\mathrm{AG}(7, 2)$ specifically, `Papers.arxiv_2501_11173.not_exists_dim7_cap_card_eq_seven`).
  - Repaired $k = m + 2$ decomposition and equivalence-class classification: `Papers.arxiv_2501_11173.exists_basis_and_odd_five_le_of_card_eq_dim_add_two`, `Papers.arxiv_2501_11173.not_affinelyEquivalent_of_hasBasisType_singleton_ne`, and `Papers.arxiv_2501_11173.natCard_quotient_caps_card_eq_dim_add_two_of_type`.

---

### 2. Theorem 6.5 (`\label{twotypes11caps}`, `main.tex` lines 945–947): converse for extended type $5\text{-}5\text{-}5\text{-}(3,3,3)$

- **Compiled statement (`arXiv:2501.11173v1`, Section 6, Theorem 6.5)**:
  > Let $C \subseteq \mathbb{Z}_2^n$ be a subset of size $11$ and dimension $7$. Then $C$ is a cap if and only if it has a basis of extended type $5\text{-}5\text{-}5\text{-}(3,3,3)$ or $5\text{-}5\text{-}5\text{-}(3,3,2)$.
- **Note**: In the converse ("if") direction (`main.tex` lines 955–957), when $C$ has a basis $B = \{a_0, \ldots, a_7\}$ of extended type $5\text{-}5\text{-}5\text{-}(3,3,3)$, the proof applies Lemma 6.3 (`\label{tripintersect}`, $|B_{123}| = |B_{12}| + |B_{13}| + |B_{23}| - 7$) before establishing that $C$ is a cap. However, Lemma 6.3 uses Lemma 4.3 (`\label{sumiseight}`, $|B_1 \cup B_2 \cup B_3| = 8$), which requires $C$ to be quad-free. Taking three $5$-element subsets of the $8$-element basis $B$ contained in a $7$-element subset — specifically $B_1 = \{a_0, a_1, a_2, a_3, a_4\}$, $B_2 = \{a_0, a_1, a_2, a_5, a_6\}$, and $B_3 = \{a_0, a_3, a_4, a_5, a_6\}$ (`badTemplate11_555_333`) — gives $|B_i| = 5$ and $|B_{ij}| = 3$ for all $1 \leq i < j \leq 3$, so $B$ has extended type $5\text{-}5\text{-}5\text{-}(3,3,3)$, while $|B_1 \cup B_2 \cup B_3| = 7$, $|B_{123}| = 1$, and $B_1 \mathbin{\triangle} B_2 \mathbin{\triangle} B_3 = \{a_0\}$. Consequently $a_0 + x_1 + x_2 + x_3 = 0$, forming a $4$-element quad inside $C$. (By contrast, for extended type $5\text{-}5\text{-}5\text{-}(3,3,2)$, $|B_{23}| = 2$ immediately forces $|B_2 \cup B_3| = 5 + 5 - 2 = 8$, so $|B_1 \cup B_2 \cup B_3| = 8$ holds without assuming $C$ is a cap.)
- **Counterexample and amended statements (`CapsSize11.lean`)**:
  - Counterexample in $\mathrm{AG}(7, 2)$: `Papers.arxiv_2501_11173.counterexample11_555_333` (`Papers.arxiv_2501_11173.counterexample11_555_333_props`), exhibiting a $7$-dimensional $11$-element subset of `AG2 7` with standard basis of extended type `[5, 5, 5]` / `[3, 3, 3]` that fails `IsCap`.
  - Repaired two-branch characterization (including $|B_1 \cup B_2 \cup B_3| = 8$ on the $5\text{-}5\text{-}5\text{-}(3,3,3)$ branch): `Papers.arxiv_2501_11173.isCap_iff_of_dim7_card_eleven`.
  - Unconditional single-type characterization (via Proposition 6.8): `Papers.arxiv_2501_11173.isCap_iff_exists_basis_555_332`, proving without auxiliary union hypotheses that a $7$-dimensional $11$-element subset of `AG2 n` is a cap if and only if it possesses a basis of extended type $5\text{-}5\text{-}5\text{-}(3,3,2)$.

---

### 3. Theorem 7.4 (`\label{two12caps-v2}`, `main.tex` lines 1254–1256): converse for extended type $5\text{-}5\text{-}5\text{-}5\text{-}(2,3,3,3,3,3)$

- **Compiled statement (`arXiv:2501.11173v1`, Section 7, Theorem 7.4)**:
  > Let $C \subseteq \mathbb{Z}_2^n$ be a subset of size $12$ and dimension $7$. Then $C$ is a cap if and only if it has a basis of extended type $5\text{-}5\text{-}5\text{-}5\text{-}(2,3,3,3,3,3)$ or $5\text{-}5\text{-}5\text{-}5\text{-}(2,3,3,3,3,2)$, up to rearranging the elements of $D$.
- **Note**: In the converse argument for extended type $5\text{-}5\text{-}5\text{-}5\text{-}(2,3,3,3,3,3)$ (`main.tex` lines 1265–1286), the proof applies Theorem 6.5 to $B \cup \{x_2, x_3, x_4\}$ (which has extended type $5\text{-}5\text{-}5\text{-}(3,3,3)$) and invokes Lemma 4.3 before knowing $C$ is a cap. Choosing $B_0 = \{a_0, a_1, a_2, a_3, a_7\}$, $B_1 = \{a_0, a_4, a_5, a_6, a_7\}$, $B_2 = \{a_1, a_2, a_4, a_5, a_7\}$, and $B_3 = \{a_1, a_3, a_4, a_6, a_7\}$ (`badTemplate12_233333`) produces a $7$-dimensional $12$-element subset of $\mathrm{AG}(7, 2)$ whose basis has extended type $5\text{-}5\text{-}5\text{-}5\text{-}(2,3,3,3,3,3)$, yet $|B_1 \cup B_2 \cup B_3| = 7$ and $B_1 \mathbin{\triangle} B_2 \mathbin{\triangle} B_3 = \{a_7\}$, so $\{a_7, x_1, x_2, x_3\}$ is a quad in $C$. (For extended type $5\text{-}5\text{-}5\text{-}5\text{-}(2,3,3,3,3,2)$, the two disjoint pairs $|B_{01}| = |B_{23}| = 2$ force $B_0 \cup B_1 = B_2 \cup B_3 = B$, so every $3$-element union automatically has size $8$.)
- **Counterexample and amended statements (`CapsSize12.lean`)**:
  - Counterexample in $\mathrm{AG}(7, 2)$: `Papers.arxiv_2501_11173.counterexample12_233333` (`Papers.arxiv_2501_11173.counterexample12_233333_props`).
  - Repaired two-branch characterization (with $3$-element support unions of size $8$ on the $5\text{-}5\text{-}5\text{-}5\text{-}(2,3,3,3,3,3)$ branch): `Papers.arxiv_2501_11173.isCap_iff_of_dim7_card_twelve`.
  - Unconditional single-type characterization: `Papers.arxiv_2501_11173.isCap_iff_exists_basis_233332`, proving without auxiliary union hypotheses that a $7$-dimensional $12$-element subset of `AG2 n` is a cap if and only if it possesses a basis of extended type $5\text{-}5\text{-}5\text{-}5\text{-}(2,3,3,3,3,2)$.

---

### 4. Corollary 1.3(2) (`main.tex` line 186) vs. Definition 3.1 (`main.tex` line 472): ambient maximality vs. span-relative completeness

- **Compiled statements (`arXiv:2501.11173v1`)**:
  - Section 1 (`main.tex` line 146) introduces a *complete cap* in $\mathbb{Z}_2^n$ as "a maximal quad-free set, but not necessarily of maximum size", and Corollary 1.3(2) (`main.tex` line 186) states: *"A cap in $\mathrm{AG}(7,2)$ is complete if and only if it has size $12$."*
  - Section 3, Definition 3.1 (`main.tex` line 472) defines a cap $C$ to be *complete* if "it is a maximal quad-free subset of $\mathrm{aff}(C)$, or equivalently if $\mathrm{QC}_1(C) = \mathrm{aff}(C)$", and Corollary 8.3(2) (`main.tex` line 1538) states: *"Every complete cap of dimension $7$ has size $12$."*
- **Note**: For full-dimensional caps ($\dim(C) = 7$) in $\mathrm{AG}(7, 2)$, the two notions coincide (`isMaximalCap_iff_hasAffineDim_and_isCompleteCap`). For caps lying in a proper flat of $\mathrm{AG}(7, 2)$, however, Definition 3.1's intrinsic condition $\mathrm{QC}_1(C) = \mathrm{aff}(C)$ (`IsCompleteCap`) can hold with $|C| < 12$: any $6$-dimensional $9$-cap $C \subseteq \mathrm{AG}(7, 2)$ lies in a $6$-dimensional hyperplane $\mathrm{aff}(C)$ in which no $10$-cap exists (Proposition 3.3), so $\mathrm{QC}_1(C) = \mathrm{aff}(C)$ even though $|C| = 9 \neq 12$.
- **Counterexample and both characterizations (`CapsSize13AndMain.lean`)**:
  - Ambient maximality (`IsMaximalCap`, matching Section 1 line 146): `Papers.arxiv_2501_11173.isMaximalCap_iff_card_eq_twelve_ag2_7`, proving unconditionally for every cap $C \subseteq \mathrm{AG}(7, 2)$ that `IsMaximalCap C ↔ C.card = 12`.
  - Span-relative completeness (`IsCompleteCap`, matching Definition 3.1 and Corollary 8.3(2)): `Papers.arxiv_2501_11173.isCompleteCap_iff_card_eq_twelve_of_dim7`, proving for every $7$-dimensional cap $C \subseteq \mathrm{AG}(n, 2)$ that `IsCompleteCap C ↔ C.card = 12`.
  - Proper-flat witness in $\mathrm{AG}(7, 2)$: `Papers.arxiv_2501_11173.counterexample9_dim6_complete_in_span_ag2_7` (`Papers.arxiv_2501_11173.counterexample9_dim6_complete_in_span_ag2_7_props`), a $6$-dimensional $9$-cap in `AG2 7` satisfying `IsCompleteCap` and `¬IsMaximalCap`.

## Source & Attribution

- **Title**: *How Many Cards Should You Lay Out in Quad-128: A Classification of Caps in AG(7,2)*
- **Author(s)**: Karianne Calta, Timothy E. Goldberg, Lauren L. Rose
- **Copyright**: Copyright © 2025 Karianne Calta, Timothy E. Goldberg, Lauren L. Rose (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.11173 (`arXiv:2501.11173v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope and Foundations

Every theorem, proposition, lemma, corollary, definition, example, and remark of `arXiv:2501.11173v1` (`main.tex`) is formalized inside `namespace Papers.arxiv_2501_11173` under standard Lean axioms, with no external axioms or unproven hypotheses.

- **Canonical affine geometry carrier**: $\mathrm{AG}(n, 2)$ is modeled as `AG2 n := Fin n → ZMod 2` using Mathlib's affine subspace and independence API (`affineSpan (ZMod 2)`, `AffineIndependent (ZMod 2)`, `Module.finrank (ZMod 2)`, and ambient affine equivalences `AG2 n ≃ᵃ[ZMod 2] AG2 n`).
- **Card-game models**: Standard $m$-attribute Quads decks (`QuadCard m := Fin m → Fin 4`) and Quad-128 decks (`Quad128Card := (Fin 3 → Fin 4) × ZMod 2`) are linked via explicit bijections `quadCardEquiv` and `quad128CardEquiv` to `AG2 (2 * m)` and `AG2 7`, proving the zero-sum quad characterizations (`isQuadCard_iff_sum_eq_zero`, `isQuad128_iff_sum_eq_zero`) and the exact $13$-card threshold forcing a quad in Quad-128 (`min_cards_forcing_quad128`).
- **Equivalence-class quotients**: Affine equivalence classes of caps satisfying a property `P` are represented as genuine quotients `Quotient (capClassSetoid P)` by `AffinelyEquivalent` and counted via `Nat.card`.

## Module Overview

Umbrella entry point: `Papers/arxiv_2501_11173.lean` (`Papers.arxiv_2501_11173`).

1. **`Papers/arxiv_2501_11173/AffineFoundations.lean`** (Sections 1–2):
   - Quads and Quad-128 attribute patterns, vector encodings `quadCardEquiv` and `quad128CardEquiv`, and Theorem 1.1 (`isQuadCard_iff_sum_eq_zero`, `isQuad128_iff_sum_eq_zero`).
   - Odd-sum characterization of affine combinations over $\mathbb{Z}_2$ (`mem_affineSpan_iff_odd_finset_sum`, `mem_affineSpan_iff_odd_tuple_sum`), `AffinelyEquivalent`, `IsAffineDepRel`, invariance of affine dependence relations (`affineDepRelEquiv`, `card_activeInDepRel_eq_of_affinelyEquivalent`), `affineDim`, `HasAffineDim`, `IsSetBasis`, unique odd basis supports `basisSupport`, and symmetric-difference decomposition `isAffineDepRel_iff_exists_depSymmDiff`.
   - Basis types `HasBasisType`, ordered and unordered extended types `HasOrderedExtendedType` and `HasBasisExtendedType`, dependent-set templates `FitsTemplate` and `realizeTemplate` (Lemma 2.12, `affinelyEquivalent_of_fitsTemplate`), the dimension-$8$ non-equivalence example (Example 2.14, `exists_higherDim_same_extendedType_not_affinelyEquivalent`), and the Affine Basis Exchange Theorem (Theorem 2.15, `affineBasisExchange`).
2. **`Papers/arxiv_2501_11173/SetSystemTemplates.lean`** (Combinatorial inclusion-exclusion & Tables 1–3):
   - $2$-, $3$-, $4$-, and $5$-set inclusion-exclusion and symmetric-difference cardinality formulas, `IsCapTemplate`, Venn-atom bijections (`vennAtom`), explicit templates for sizes $9$–$12$, template-matching bijections (`match_template*`), and the five-set impossibility theorem (`not_exists_five_sets_55555_disjoint_pairs_perm`).
3. **`Papers/arxiv_2501_11173/QuadsAndSmallCaps.lean`** (Sections 3–4 & Lemma 5.1):
   - `IsQuad`, `IsCap`, `IsKCap`, general-position characterization `isCap_iff_forall_four_affineIndependent`, first quad closure `firstQuadClosure`, intrinsic completeness `IsCompleteCap`, ambient maximality `IsMaximalCap`, Lemma 3.2 (`odd_and_five_le_card_basisSupport_of_isCap`), Proposition 3.3 (`seven_le_and_card_le_nine_of_dim6_cap`, `natCard_quotient_dim6_{7,8,9}caps`), Proposition 3.5 (`natCard_quotient_caps_card_eq_dim_add_one`, `natCard_quotient_caps_card_eq_dim_add_two_of_type`), Lemma 5.1 (`seven_le_affineDim_of_isCap_of_ten_le_card`, `hasAffineDim_seven_of_isCap_ag2_7`), and Section 4 Lemmas 4.1–4.4 (`eq_of_card_basisSupport_eq_seven`, `card_inter_basisSupport_eq_two_or_three`, `card_union_three_basisSupport_eq_eight`, `card_inter_basisSupport_eq_four_of_seven_five`).
4. **`Papers/arxiv_2501_11173/CapsSize10.lean`** (Section 5):
   - Remark 5.2 (`hasBasisExtendedType_of_dim7_10cap`), Theorem 5.3 (`exists_basis_552_of_754`, `exists_basis_754_of_552`), Theorem 5.4 (`isCap_iff_exists_basis_552_or_553`), and Corollary 5.5 (`not_affinelyEquivalent_of_basis_552_of_basis_553`, `natCard_quotient_dim7_10caps`, `natCard_quotient_10caps_ag2_7`, with explicit representatives `rep10_552` and `rep10_553`).
5. **`Papers/arxiv_2501_11173/CapsSize11.lean`** (Section 6):
   - Theorem 6.1 (`hasBasisExtendedType_755_443_of_hasBasisType_755`), Theorem 6.2 (`exists_hasBasisType_555_of_dim7_11cap`), Lemma 6.3 (`card_inter_three_of_dim7_11cap_ordered_555`), Theorem 6.4 (`forbiddenTriples_of_dim7_11cap`), Theorem 6.5 (`isCap_iff_of_dim7_card_eleven`, `isCap_iff_exists_basis_555_332`, and counterexample `counterexample11_555_333`), Corollary 6.6 (`card_inter_three_of_dim7_cap_ordered_555`), Proposition 6.8 (`exists_hasBasisExtendedType_555_332_of_dim7_11cap`), and Corollary 6.9 (`affinelyEquivalent_of_dim7_11cap`, `natCard_quotient_dim7_11caps`, `natCard_quotient_11caps_ag2_7`, representative `rep11_555_332`).
6. **`Papers/arxiv_2501_11173/CapsSize12.lean`** (Corollary 6.7 & Section 7):
   - Corollary 6.7 (`exists_dim7_11cap_superset_of_dim7_10cap`, `not_isCompleteCap_of_isKCap_ten`), Theorem 7.1 (`exists_hasBasisType_5555_of_dim7_12cap`), Lemma 7.2 (`not_hasBasisExtendedType_5555_all_three_of_dim7_12cap`), Proposition 7.3 (`ordered_extendedType_structure_of_dim7_12cap_5555`), Theorem 7.4 (`isCap_iff_of_dim7_card_twelve`, `isCap_iff_exists_basis_233332`, and counterexample `counterexample12_233333`), Corollary 7.5 (`card_inter_four_of_four_five_in_dim7_cap`), Corollary 7.6 (`exists_dim7_12cap_superset_of_dim7_11cap`, `not_isCompleteCap_of_isKCap_eleven`), Proposition 7.7 (`exists_hasBasisExtendedType_233333_of_dim7_12cap`), and Corollary 7.8 (`affinelyEquivalent_of_dim7_12cap`, `natCard_quotient_dim7_12caps`, `natCard_quotient_12caps_ag2_7`, representative `rep12_233333`).
7. **`Papers/arxiv_2501_11173/CapsSize13AndMain.lean`** (Section 8, Section 1 synthesis, & Remark 2.13):
   - Theorem 8.1 (`basisType_and_disjoint_pairs_of_dim7_13cap`), Theorem 8.2 (`not_exists_dim7_13cap`, `card_le_twelve_of_dim7_cap`, `card_le_twelve_of_isCap_ag2_7`), Corollary 8.3 (`max_cap_size_ag2_7`, `sSup_cap_card_ag2_7`, `isCompleteCap_iff_card_eq_twelve_of_dim7`), Theorem 1.2 (`classification_of_large_caps_ag2_7`), Corollary 1.3 (`isMaximalCap_iff_card_eq_twelve_ag2_7`, `not_isCompleteCap_of_card_ten_or_eleven`, `not_isMaximalCap_of_card_ten_or_eleven`), Remark 1.4 (`exists_quad128_of_thirteen_le_card`, `min_cards_forcing_quad128`), Remark 2.13 (`affinelyEquivalent_dim7_caps_iff_exists_same_extendedType`), and joint representative verification `ag2_7_representatives_joint_witness`.
