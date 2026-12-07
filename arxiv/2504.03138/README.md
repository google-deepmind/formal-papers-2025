# Generalized Erdős–Rogers Problems for Hypergraphs (`arXiv:2504.03138v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex` of Xiaoyu He and Jiaxi Nie, *Generalized Erdős-Rogers problems for hypergraphs*, `arXiv:2504.03138v1` (submitted 2025-04-04, corresponding to `arXiv:2504.03138v1`). None of these items affect the validity of the paper's main theorems, propositions, or corollaries.

---

### 1. Theorem 4.1 (`main.tex`, lines 277–290): Factor of $1/2$ in the Extended Janson Exponent

- **Compiled source statement** (`\label{theorem:Extended Janson}`, `main.tex:286–289`, citing Alon–Spencer, *The Probabilistic Method*, 4th ed., 2016, Theorem 8.1.2):
  > If $\Delta \ge \mu$, then $\Pr[\bigcap_{i \in I} \overline{B_i}] \le \exp(-\mu^2 / \Delta)$,
  where $\Delta = \sum_{i \sim j} \Pr[B_i \cap B_j]$ sums over **ordered** pairs $(i, j)$ with $i \ne j$ and $A_i \cap A_j \ne \emptyset$ (`main.tex:280–282`).
- **Literature convention & proof usage in `main.tex`**:
  In Alon and Spencer (2016, Theorem 8.1.2), $\Delta$ is defined over *unordered* pairs $\{i, j\}$ (half the ordered-pair sum), where $\exp(-\mu^2 / (2\Delta_{\mathrm{unordered}}))$ or $\exp(-\mu^2 / \Delta_{\mathrm{ordered}})$ depends on the convention by a factor of $2$; under the ordered-pair convention $\Delta = \sum_{i \sim j} \Pr[B_i \cap B_j]$ stated at `main.tex:280–282`, the standard bound has a factor of $2$ in the denominator:
  $$\Pr\!\left[\bigcap_{i \in I} \overline{B_i}\right] \le \exp\!\left(-\frac{\mu^2}{2\Delta}\right).$$
  Indeed, when applying Theorem 4.1 inside the proof of Claim 4.2 (`main.tex:317`), the authors write the corrected exponent $\exp(-\mu^2 / (2\Delta))$ directly, so Claim 4.2 and Theorem 1.5 are completely unaffected.
- **Formalized repair & compiling counterexample**:
  - Amended statement: `Papers.arxiv_2504_03138.extended_janson_inequality` (`ExtendedJansonAndShadow.lean`), specialized from `ProbabilityTheory.prodJanson_exp_sq_div_two_delta_le` (`PaperLib/Probability/Combinatorics/SetBernoulli/HeterogeneousJanson.lean`).
  - Counterexample to the unhalved bound: `Papers.arxiv_2504_03138.exists_extended_janson_without_half_counterexample` (`ExtendedJansonAndShadow.lean`), on $\Omega = \mathrm{Fin}\, 4$ with independent probabilities $p_0 = 1/2$, $p_1 = p_2 = p_3 = 9/10$, and the $3$-set family $A_0 = \{0, 1\}$, $A_1 = \{0, 2\}$, $A_2 = \{0, 3\}$. Here $\mu = 27/20 = 1.35$, ordered-pair $\Delta = 243/100 = 2.43 \ge \mu > 0$, and
    $$\Pr\!\left[\bigcap_{i=0}^2 \overline{B_i}\right] = \frac{1}{2} + \frac{1}{2}\left(1 - \frac{9}{10}\right)^3 = \frac{1001}{2000} > \frac{1}{2} > \exp(-3/4) = \exp(-\mu^2 / \Delta).$$

---

### 2. Monotonicity of $k$-Shadow Homomorphisms (`main.tex`, line 168): Positivity Guard $1 \le k_2$

- **Compiled source remark** (`main.tex:168`):
  > "it is also not hard to check that for any $k_1 > k_2$, if $F$ is $k_2$-shadow-homomorphic to $G$, then $F$ is $k_1$-shadow-homomorphic to $G$."
- **Boundary behavior at $k_2 = 0$**:
  Throughout the paper, shadow parameters $k$ are positive integers ($k = 1$ in the immediately preceding clause of `main.tex:168`, and $r > k \ge 2$ in Theorem 1.5). At the degenerate value $k_2 = 0$, $\partial_0 F = \{\emptyset\}$ carries only the unique empty bijection $\emptyset \to \emptyset$, which imposes no vertex-agreement constraint across distinct edges sharing a vertex: any $r$-graph $F$ is $0$-shadow-homomorphic to any $r$-graph $G$ with $E(G) \ne \emptyset$, whereas $1$-shadow-homomorphisms coincide with hypergraph homomorphisms.
- **Formalized statement & compiling counterexample**:
  - Guarded monotonicity theorem: `Papers.arxiv_2504_03138.isShadowHomomorphic_mono` (`ShadowDefs.lean`), assuming $1 \le k_2$ and $k_2 \le k_1$.
  - Compiling boundary witness at $k_2 = 0, k_1 = 1$: `Papers.arxiv_2504_03138.exists_zero_shadowHomomorphic_not_one_witness` (`ShadowApplications.lean`), verifying that $K^2_3$ is $0$-shadow-homomorphic to $K^2_2$ (`complete 2 (Fin 3)` to `complete 2 (Fin 2)`) while admitting no $1$-shadow homomorphism to $K^2_2$.

## Source & Attribution

- **Title**: *Generalized Erdős-Rogers problems for hypergraphs*
- **Author(s)**: Xiaoyu He, Jiaxi Nie
- **Copyright**: Copyright © 2025 Xiaoyu He, Jiaxi Nie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.03138 (`arXiv:2504.03138v1`, submitted 2025-04-04, corresponding to `arXiv:2504.03138v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the definitions, intermediate claims, propositions, theorems, corollaries, figure examples, and concluding-remarks results of He and Nie (`arXiv:2504.03138v1` / `arXiv:2504.03138v1`) inside `namespace Papers.arxiv_2504_03138` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero megatheorems** and **zero unproven assumptions** on any proved theorem.

The two cited probabilistic prerequisites — Janson–Łuczak–Ruciński's upper tail bound for subgraph containment in $G(n, p)$ (Theorem 3.9 of *Random Graphs*) and Alon–Spencer's heterogeneous Janson inequality on independent non-identical Bernoulli product spaces (Theorem 8.1.2 of *The Probabilistic Method*) — are proved from first principles under standard Lean axioms in `PaperLib.Probability.Combinatorics.BinomialRandomGraph.SubgraphContainment` and `PaperLib.Probability.Combinatorics.SetBernoulli.HeterogeneousJanson`.

Open conjectures and open problems posed or highlighted in the paper (Conjecture 1.3 [citing Conjecture 1.1 of Conlon et al.], Conjecture 1.4, Conjecture 4.7 on $\beta_F$, and Problems 4.8 and 4.9 on $f^3_{H^3_2, H^3_3}(n)$ and $f_{K^4_s, K^4_{s+1}}(n)$) are formalized as explicit `Prop` definitions in `Papers/arxiv_2504_03138/Conjectures.lean`. Minor statement discrepancies noted during formalization (such as the missing factor of $1/2$ in the display of Theorem 4.1 at `main.tex:288`, which the paper's own proof already restores at `main.tex:317`) are documented with self-contained Lean counterexamples in `## Formalization Notes`.

## File & Result Inventory

| File | Main Formalized Content | Key Declarations (`Papers.arxiv_2504_03138`) |
|:--- |:--- |:--- |
| `Defs.lean` | Generalized Erdős–Rogers function $f_{F, G}(n)$, monotonicity/isomorphism API, vertex blowup $H(v, t)$, insertion blowup $H(v, F)$ (Definition 1), and iterated blowups | `erdosRogersNumber`, `vertexBlowup`, `blowupInsert`, `IsCanonIteratedBlowup`, `IsIteratedBlowup`, `IsSubgraphOfIteratedBlowup` |
| `ShadowDefs.lean` | $k$-tight connectivity, $k$-shadow $\partial_k H$, $2$-shadow simple graph, density exponents $\alpha_F$ and $\beta_F$, and $k$-shadow homomorphisms (Definition 2, $k = 1$ characterization, monotonicity in $k$) | `IsTightlyConnected`, `shadowK`, `shadowGraph`, `alphaExp`, `betaExp`, `betaExp_lt_alphaExp`, `ShadowHomomorphism`, `IsShadowHomomorphic`, `isShadowHomomorphic_one_iff_exists_isHom`, `isShadowHomomorphic_mono` |
| `Conjectures.lean` | Simplex hypergraph $H^r_t$ and uniqueness up to isomorphism, Figure 1 ($K^3_3(v, K^3_3)$) and Figure 2 ($5$-vertex $2$-shadow-homomorphic non-homomorphic witness), Conjectures 1.3, 1.4 & 4.7, and Problems 4.8 & 4.9 | `simplexHypergraph`, `isIso_simplexHypergraph_of_card`, `figBlowupK33`, `figShadowSource`, `isShadowHomomorphic_two_figShadowSource`, `not_exists_isHom_figShadowSource`, `ConlonEtAlRamseyConjecture`, `GeneralIteratedBlowupConjecture`, `TightlyConnectedUpperConjecture`, `IsExactOrderSimplex32`, `CliqueFourSubpolyProblem` |
| `LowerBounds.lean` | Theorem 1.1 (polynomial lower bound $f_{F, G}(n) \ge n^c$ via supersaturation and double counting), rank-$2$ universality remark, and $2$-tightly connected non-homomorphism obstruction | `erdosRogersNumber_ge_pow_of_isSubgraphOfIteratedBlowup`, `isSubgraphOfIteratedBlowup_of_rank_two`, `not_isSubgraphOfIteratedBlowup_of_tightlyConnected` |
| `UpperTailNotHom.lean` | Theorem 3.1 (JLR subgraph containment upper tail), Claim 3.2 (edge-coloring $\partial_2 F$ containment), and Theorem 1.2 ($f_{F, G}(n) \le c (\log n)^{\alpha_F}$) | `jlr_subgraphContainment_upper_tail`, `colorGraph`, `exists_edge_coloring_shadow_contained`, `erdosRogersNumber_le_log_pow_alphaExp` |
| `ExtendedJansonAndShadow.lean` | Theorem 4.1 (repaired Extended Janson inequality + missing-$1/2$ counterexample), random $k$-shadow gluing hypergraph, Claim 4.2 (transversal avoidance), and Theorem 1.5 ($f^r_{F, G}(n) \le c (\log n)^{1/(k-1)}$) | `extended_janson_inequality`, `exists_extended_janson_without_half_counterexample`, `randomShadowHypergraph`, `transversal_shadow_avoidance_prob_le`, `erdosRogersNumber_le_log_pow_of_not_shadowHomomorphic` |
| `ShadowApplications.lean` | Lemma 4.3 (edge-triple injectivity), Propositions 4.4 & 4.5 ($K^r_{s+1}$ vs $K^r_s$ and $H^r_{t+1}$ vs $H^r_t$), Equation (2) (Dudek–Mubayi clique bound), and Corollary 1.6 (simplex upper bound) | `shadowHomomorphism_injective_of_triple`, `not_isShadowHomomorphic_complete_succ`, `dudek_mubayi_clique_upper`, `not_isShadowHomomorphic_simplex_succ`, `erdosRogersNumber_simplex_succ_upper` |
| `IteratedBlowupAndCorrelation.lean` | Confirmation of Conjecture 1.4 for $2$-tightly connected hypergraphs (`main.tex` L146) and Weierstrass negative correlation for uniform finite edge-colorings | `isSubgraphOfIteratedBlowup_of_isHom`, `generalIteratedBlowupConjecture_of_isTightlyConnected`, `finiteColoring_neg_corr_prod` |
| `TightlyConnectedRemarks.lean` | Theorem 4.6 (Concluding Remarks: $f_{F, G}(n) \le c (\log n)^{e(\partial_2 F)/(v(F)-1)}$ under balanced $2$-shadow density), strict exponent comparison against $\alpha_F$, and Equation (1) ($(\log n)^{3/2}$ bound for $F = K^3_3$) | `erdosRogersNumber_le_log_pow_shadowRatio_of_tightlyConnected`, `shadowRatio_eq_betaExp_of_balanced`, `shadowRatio_lt_alphaExp_of_balanced`, `conlon_et_al_ramsey_upper` |
| `ConcludingRemarks.lean` | Problems 4.8 & 4.9 ($H^3_3$ Ramsey stepping-up lower bound $\Omega(\log n / \log \log n)$, two-sided sandwich for $f^3_{H^3_2, H^3_3}(n)$, $K^4_s$ clique specialization), and joint intended-domain non-vacuity check | `fox_he_H33_ramsey_lower`, `erdosRogersNumber_H33_comparison`, `erdosRogersNumber_H32_H33_bounds`, `dudek_mubayi_clique_four_upper`, `joint_main_theorems_nonvacuity` |
