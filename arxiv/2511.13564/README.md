# Any fully graphic region of degree sequences can be sampled rapidly

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, *Any fully graphic region of degree sequences can be sampled rapidly* (`arXiv:2511.13564v1`).

All declarations in `Papers/arxiv_2511_13564/` live inside `namespace Papers.arxiv_2511_13564` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on the Erdős–Gallai theorem and degree-sequence machinery in [`PaperLib/Combinatorics/SimpleGraph/ErdosGallai.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/ErdosGallai.lean) and [`PaperLib/Combinatorics/SimpleGraph/DegreeSequence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/DegreeSequence.lean).

## Formalization Notes

Statement discrepancies and typographical notes observed while formalizing Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, *Any fully graphic region of degree sequences can be sampled rapidly*, `p-stable-final.tex` (`arXiv:2511.13564v1`), all under standard Lean axioms. Every main theorem of the paper (Theorems 1.1, 1.3, 1.6, 2.3, 2.22, and Corollary 1.4) remains valid and is proved unconditionally under standard Lean axioms using the adjusted formulation noted in Item 1.

### 1. Lemma 2.12 (`\label{lm:Ysingleton}`, `p-stable-final.tex:596–602`)

- **Statement in source**: Assumes `(a, b)` is an edge in $R_i$ for some $1 \le i \le k$ and asserts $|\Gamma_G(v_i) \cap Y| = 1$.
- **Note**: In the case $p = q$ (`v_p = v_q`), $X = \Gamma_G(v_p)$ can force $Y = \emptyset$ and $v_i \in X$, yielding $|\Gamma_G(v_i) \cap Y| = 0$ even when all standing assumptions of Lemma 2.6 hold.
- **Formal disproof (standard Lean axioms)**: [`Papers.arxiv_2511_13564.erratum_lm_Ysingleton_fin6_counterexample`](Papers/arxiv_2511_13564/RefinedStructure.lean) constructs an explicit graph on `Fin 6` realizing `perturbSeq ![1, 3, 5, 5, 3, 3] 0 0` (`p = q = 0`) with `![1, 3, 5, 5, 3, 3] ∈ simpleRegion 6 20 5 1`, no $11$-witness trail between $0$ and $0$, $1 \in K$, $4, 5 \in R_1$, and edge $(4, 5)$, where $|\Gamma_G(1) \cap Y| = 0 \ne 1$.
- **Adjusted formulation and downstream impact**: Formalized sharply as $|\Gamma_G(v_i) \cap Y| \le 1$ (`card_inter_jmsY_le_one_of_adj_refinedRi` in `RefinedStructure.lean`), together with the exact conditional equalities `card_inter_jmsY_eq_one_of_adj_refinedRi_of_mem_jmsZ` (when $v_i \in Z$) and `card_inter_jmsY_eq_one_of_adj_refinedRi_of_ne` (when $p \ne q$). Case II (`CaseTwoUpward.lean`) uses only the upper bound $|\Gamma_G(v_i) \cap Y| \le 1$, so Lemma 2.18 and all downstream results hold verbatim.

### 2. Formula and Index Typos (`\label{eq:localP}` and Section 3.2)

- **Diagonal perturbation index in `\label{eq:localP}` (`p-stable-final.tex:194`)**: The display formula writes $\sum_{1 \le i < j \le n}$, whereas line 196 ("we do not assume that $i$ and $j$ are different") and line 337 ($1 \le i \le j \le n$ in the proof of Theorem 1.3) explicitly include diagonal $i = j$. `Defs.lean` defines both `partialPP` (over $p \le q$) and `partialPPStrict` (over $p < q$), proving `partialPPStrict_le_partialPP` so upper bounds on `partialPP` apply to both conventions and lower bounds proved for `partialPPStrict` lift to `partialPP`.
- **Sign of $4r$ in $Q(r)$ and factor of $2$ on $x_{\min}(r)$ (`p-stable-final.tex:1387,1396,1403`)**: Line 1387 defines $Q(r) := (c_1 - c_2 - r)^2 - 4c_2(n - 1 - c_1) + 4r$ with `+ 4r` instead of the `- 4r` inside the radical on lines 1378 and 1384, and line 1403 propagates the sign as `- 4r` in the numerator of $Q - Q(r)$. Line 1396 also omits a factor of `2` on $x_{\min}(r)$ in $2r + x_{\min}(r) - (c_1 + c_2 + 1)$ (cf. line 1371). Using the corrected `overlapDiscriminant n r c₁ c₂ = (c₁ - c₂ - r)^2 - 4 c₂ (n - 1 - c₁) - 4r` (giving `+ 4r` in $Q - Q(r)$) and `2 r + 2 x_{\min}(r)` (`SigmaBound.lean`), the upper estimate on lines 1404–1406 holds verbatim whenever $3(r + 3) \le c_1 - c_2$.

### 3. Minor Proof-Text Clarifications (Sections 2.1, 2.3–2.5)

- **Section 2.1 (`p-stable-final.tex:342`, proof of `\label{tm:main}`)**: When $\Gamma_{G'}(v_i) \ne \Gamma_{G'}(v_j)$ and $v_i v_j \in E(G')$ with $\Gamma_{G'}(v_i) \setminus \{v_j\} = \Gamma_{G'}(v_j) \setminus \{v_i\}$, no $2$-step alternating trail $v_i v_m v_j$ exists; the $1$-witness trail $[v_i, v_j]$ directly reduces the degree sequence to $D$. Handled by an explicit adjacency split in `MainStability.lean`.
- **Section 2.4 (`\label{lm:R00}`, `p-stable-final.tex:741`, and `\label{lm:hinge1}`, `p-stable-final.tex:717,726`)**: Lemma 2.16 omits the self-exclusion $z \ne r$ in $R_0 \subseteq \Gamma_m(r)$, formalized as `((refinedR0 G p q).erase r : Set (Fin n)) ⊆ G_m.neighborSet r` (`CaseOneHostile.lean`); line 717 exchanges the $v_i, v_j$ roles relative to $R_N$ and line 726 omits the `- 1` term from $z_\ell \notin \Gamma_{G_m}(z_\ell) \cap R_0$, both handled directly in `caseOne_depressSeq_mem_simpleRegion`.
- **Section 2.5 (`\label{lm:marad}`, `p-stable-final.tex:1061,1069,1072`)**: Lines 1061 and 1069 write $R_0$ in place of $R_0^\star$ and line 1072 writes $(v_j, z_\ell)$ in place of $(v_j, d)$; handled directly in `caseTwo_depressSeq_mem_simpleRegion_of_inv` (`CaseTwoHostile.lean`).

## Source & Attribution

- **Title**: *Any fully graphic region of degree sequences can be sampled rapidly*
- **Author(s)**: Péter L. Erdős, Gábor Lippner, Na'ama Nevo, Lajos Soukup
- **Copyright**: Copyright © 2025 Péter L. Erdős, Gábor Lippner, Na'ama Nevo, Lajos Soukup (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.13564 (`arXiv:2511.13564v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All definitions, constructions, lemmas, propositions, claims, theorems, corollaries, and remarks in `p-stable-final.tex` (`arXiv:2511.13564v1`) are formalized under standard Lean axioms, with concrete `[Nontrivial]` non-vacuity witnesses on finite vertex sets and explicit repair notes in [Formalization Notes](#formalization-notes):

- **Main $P$-stability theorem (Theorem 1.3, Corollary 1.4, Theorem 1.1)**:
  - `partialPP_le_three_mul_pow_thirteen_of_isFullyGraphic_simpleRegion` and `partialPP_le_pow_thirteen_of_isFullyGraphic_simpleRegion`: every degree sequence $D$ in a fully graphic simple region $\mathbb{D}(n, \Sigma, c_1, c_2)$ satisfies $\partial^{++}(D) \le n^{13} \le 3 n^{13}$ (`MainStability.lean`).
  - `maximalFullyGraphicSimpleRegion`, `isPolyStable_maximalFullyGraphicSimpleRegion`, `isPStable_maximalFullyGraphicSimpleRegion`: the maximal fully graphic simple region is $3 n^{13}$-stable and $P$-stable.
  - `partialPP_le_pow_nine_of_isFullyGraphic_verySimpleRegion`, `maximalFullyGraphicVerySimpleRegion`, `isPolyStable_maximalFullyGraphicVerySimpleRegion`, `isPStable_maximalFullyGraphicVerySimpleRegion`: every fully graphic very simple region is $n^9$-stable and $P$-stable (re-proved via the $7$-witness warm-up method).
- **Key structural lemmas and $11$-witness trail existence (Section 2)**:
  - Proposition 2.2 (`exists_isWitnessTrail_of_realizations`), Lemma 2.5 (`not_isGraphical_of_isHostileConfiguration`), Lemma 2.6 (`exists_hostileConfiguration_of_not_witnessTrail`), and Theorem 2.3 (`exists_isWitnessTrail_eleven_of_isFullyGraphic_simpleRegion`).
  - JMS initial partition and refined partition $(R_0, R_v, R_\infty)$ (Lemmas 2.7, 2.9–2.13), including a `Fin 6` counterexample (`erratum_lm_Ysingleton_fin6_counterexample`) and adjusted formulation `|\Gamma_G(v_i) \cap Y| \le 1` (`card_inter_jmsY_le_one_of_adj_refinedRi`, plus conditional equality for $p \ne q$ or $v_i \in Z$) for Lemma 2.12; this adjusted formulation suffices for all downstream results without qualification.
  - Case I downward twist (Lemmas 2.15–2.17) and Case II two-step BFS upward + downward twist (Lemmas 2.18–2.21).
- **Strengthened Greenhill–Sfragara region (Theorem 2.22, Section 2.6)**:
  - `not_isFullyGraphic_greenhillSfragaraPlus_bound`, `isFullyGraphic_greenhillSfragaraPlus`, `greenhillSfragaraPlusRegion`, and `isPStable_greenhillSfragaraPlus`: $\mathbb{D}[\varphi_{GS+}]$ is fully graphic and $P$-stable for every $\varepsilon > 0$.
- **Converse non-$P$-stability direction (Lemma 1.5, Theorem 1.6, Remark 1.7, Section 3)**:
  - Extremal sequence $\mathrm{LEG}(n, \Sigma, c_1, c_2)$ characterization (`isFullyGraphic_simpleRegion_iff_isGraphical_legSeq`, Lemma 3.1) and discriminant/concentration bounds (`not_isFullyGraphic_simpleRegion_bounds`, Lemma 1.5).
  - Half-graph realization uniqueness and exponential boundary quotient $\partial^{++}(\mathbf{h}_k) \ge 2^{(2k + 1)/2}$ (`two_rpow_odd_le_partialPP_halfGraphSeq`), balanced bipartite realizations (Lemma 3.2), Tyshkevich split-half-graph rigidity (`partialPPStrict_halfGraphSeq_le_splitHalfGraph`), achievable degree-sum intervals $I^x$ (Definition 3.3, Corollary 3.4), overlap quadratic (Claim 3.5), quantitative threshold $\partial^{++}(D) \ge 2^{r/2}$ (`exists_large_partialPP_of_sigma_bound`, Theorem 1.6), and super-polynomial non-$P$-stability (`not_isPStable_of_sigma_bound`, Remark 1.7, witnessed along $r(n) = \lfloor \log_2 n \rfloor^2$).

*Scope notes on background literature summaries and future directions*:
- Historical background items `(P1)`–`(P4)` and the literature summary placeholder Theorem 1.2 in Section 1.2 (`p-stable-final.tex:209–229`, where the source explicitly refers to Erdős–Miklós–Soukup `[fully]` for the exact formulation) are external survey summaries rather than proved claims of the paper (note that Theorem 1.1 is re-proved in Section 2.2 and formalized directly in `MainStability.lean`).
- Section 4 (*Future directions*, `p-stable-final.tex:1413–1415`) consists of informal remarks about bipartite and directed degree sequences without formal statements.

## Module Inventory

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2511_13564`](Papers/arxiv_2511_13564/) | Root re-export module for the full formalization |
| [`Defs.lean`](Papers/arxiv_2511_13564/Defs.lean) | Degree sequences, `realizations`, `perturbSeq`/`depressSeq`, simple/very simple regions, `partialPP`/`partialPPStrict`, `IsPolyStable`/`IsPStable`, alternating/witness/pre-witness trails, `IsHostileConfiguration`, `hingeFlip` |
| [`WitnessTrail.lean`](Papers/arxiv_2511_13564/WitnessTrail.lean) | Trail reversal, `flipTrail` polarity and degree equations, witness-trail existence (Proposition 2.2) |
| [`HostileConfig.lean`](Papers/arxiv_2511_13564/HostileConfig.lean) | Non-graphicality from hostile configurations (Lemma 2.5), JMS initial partition (Lemma 2.7), warm-up $7$-witness lemma |
| [`RefinedStructure.lean`](Papers/arxiv_2511_13564/RefinedStructure.lean) | Pre-witness trail obstructions (Lemma 2.9), refined $R$-partition (Lemmas 2.10–2.13), `Fin 6` counterexample and adjusted formulation for Lemma 2.12, Case I / Case II dichotomy |
| [`ExtremalSequence.lean`](Papers/arxiv_2511_13564/ExtremalSequence.lean) | Extremal sequence `legSeq`, floor/fract identities, prefix-sum majorization, full graphicality equivalence (Lemma 3.1) |
| [`RegionDiscriminant.lean`](Papers/arxiv_2511_13564/RegionDiscriminant.lean) | Discriminant `regionDiscriminant` and Erdős–Gallai failure bounds for non-fully-graphic regions (Lemma 1.5) |
| [`HalfGraph.lean`](Papers/arxiv_2511_13564/HalfGraph.lean) | Universal non-edge lower bound on $\partial^{++}$, half-graph sequence $\mathbf{h}_k$ and unique realization |
| [`HalfGraphBoundary.lean`](Papers/arxiv_2511_13564/HalfGraphBoundary.lean) | Exponential perturbation-quotient lower bounds $2^k$ and $2^{(2k + 1)/2}$ on $\mathbf{h}_k$ |
| [`SplitHalfGraph.lean`](Papers/arxiv_2511_13564/SplitHalfGraph.lean) | Balanced bipartite realizations (Lemma 3.2), split-half-graph Tyshkevich rigidity and boundary monotonicity |
| [`SigmaInterval.lean`](Papers/arxiv_2511_13564/SigmaInterval.lean) | Achievable degree-sum intervals $I^x$ (Definition 3.3) and non-$P$-stability corollary (Corollary 3.4) |
| [`SigmaBound.lean`](Papers/arxiv_2511_13564/SigmaBound.lean) | Overlap quadratic (Claim 3.5), extremal endpoints $\Sigma_{\min}, \Sigma_{\max}$, Theorem 1.6, and Remark 1.7 |
| [`CaseOneHostile.lean`](Papers/arxiv_2511_13564/CaseOneHostile.lean) | Case I downward twist, degree-sequence preservation (Lemma 2.15), terminal completeness (Lemma 2.16), hostile configuration (Lemma 2.17) |
| [`CaseTwoUpward.lean`](Papers/arxiv_2511_13564/CaseTwoUpward.lean) | Case II Step 1 BFS parent forest and upward twist $G^\star$, Lemma 2.18 |
| [`CaseTwoHostile.lean`](Papers/arxiv_2511_13564/CaseTwoHostile.lean) | Case II Step 2 downward twist invariant, Lemma 2.19, $R_K$ completeness (Lemma 2.20), hostile configuration (Lemma 2.21) |
| [`MainStability.lean`](Papers/arxiv_2511_13564/MainStability.lean) | Lemma 2.6, Theorem 2.3, general $(2k - 1)$-witness bound $\partial^{++}(D) \le n^{2k + 1}$, Theorem 1.3, Corollary 1.4, Theorem 1.1 |
| [`GreenhillSfragaraPlus.lean`](Papers/arxiv_2511_13564/GreenhillSfragaraPlus.lean) | Strengthened Greenhill–Sfragara region $\mathbb{D}[\varphi_{GS+}]$ full graphicality and $P$-stability (Theorem 2.22) |
