# Friedman's $\mathsf{WD}$ is Not Parameter-Free Sequential

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Juvenal Murwanashyaka, *Friedman's $\mathsf{WD}$ is not parameter-free sequential* (`arXiv:2509.14222`), proving under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that $\mathsf{WD} + \mathsf{EXT} + \mathsf{BU} + \mathsf{BI}$ admits a countable homogeneous model $\mathcal{V}^\star$ and hence that $\mathsf{WD} + \mathsf{EXT} + \mathsf{BU} + \mathsf{BI}$, $\mathsf{WD} + \mathsf{EXT}$, and $\mathsf{WD}$ are not parameter-free sequential (answering a question of Albert Visser).

## Formalization Notes

Every theorem, lemma, and corollary statement in Juvenal Murwanashyaka, *Friedman's $\mathsf{WD}$ is not parameter-free sequential* (`friedman_wd.tex`, `arXiv:2509.14222`), is mathematically true and formalized unconditionally under standard Lean axioms. Below we record three minor gaps inside the informal proof of Lemma 8 (together with compiling counterexamples on `ForcingCond` in `Papers/arxiv_2509_14222/GoodDelta.lean` and the repairs used in `zerothLemmaGood`), followed by minor typographical slips in the source TeX.

### 1. Proof-Step Discrepancies in Lemma 8 (`friedman_wd.tex`, lines 774–936)

While the statement of Lemma 8 (lines 767–773) holds unconditionally and is proved in `Papers.arxiv_2509_14222.zerothLemmaGood`, three intermediate claims in its proof require adjustment:

1. **Omitted intermediate region $y \in \bigcup \sigma[\mathrm{dom}(\sigma)] \setminus (\mathrm{dom}(\sigma) \cup \bigcap \sigma[\mathrm{dom}(\sigma)])$ (`friedman_wd.tex`, lines 793–809)**:
   - *Source text*: Having chosen infinite sets $C \subseteq \bigcap \sigma[\mathrm{dom}(\sigma)] \setminus \mathrm{dom}(\sigma)$ and $D \subseteq V^\star \setminus \bigcup \sigma[\mathrm{dom}(\sigma)]$, the proof states: *"We assume also that $y \in \mathrm{dom}(\sigma) \cup C \cup D$."*
   - *Discrepancy*: For a condition $\sigma \in \mathbb{P}$ with $|\mathrm{dom}(\sigma)| \ge 2$, an element $y \in V^\star \setminus \mathrm{dom}(\sigma)$ may lie in $\sigma(u_1) \setminus \sigma(u_2)$ for two distinct $u_1, u_2 \in \mathrm{dom}(\sigma)$. Such a $y$ belongs to $\bigcup \sigma[\mathrm{dom}(\sigma)] \setminus \bigcap \sigma[\mathrm{dom}(\sigma)]$ and therefore cannot lie in $\mathrm{dom}(\sigma) \cup C \cup D$ for any choice of $C$ and $D$.
   - *Counterexample*: `Papers.arxiv_2509_14222.errata_zerothLemmaGood_y_not_in_dom_union_CD` (`Papers/arxiv_2509_14222/GoodDelta.lean`) exhibits $\sigma \in \mathbb{P}$ with $\mathrm{dom}(\sigma) = \{\mathsf{c}_0, \mathsf{c}_1\}$, $\sigma(\mathsf{c}_0) = X_0 \cup \{\mathsf{c}_0\}$, and $\sigma(\mathsf{c}_1) = X_0 \cup \{\mathsf{c}_{-1}, \mathsf{c}_1\}$, and proves that $y = \mathsf{c}_{-1} \notin \mathrm{dom}(\sigma) \cup C \cup D$ for all $C \subseteq \bigcap \sigma[\mathrm{dom}(\sigma)] \setminus \mathrm{dom}(\sigma)$ and $D \subseteq V^\star \setminus \bigcup \sigma[\mathrm{dom}(\sigma)]$.
   - *Repair*: When $y \notin \mathrm{dom}(\sigma)$, `zerothLemmaGood` first adjoins $y$ to $\sigma$ via a single-point extension (`ForcingCond.extendSingle`) using a fresh element $w \in V^\star \setminus \bigcup \sigma[\mathrm{dom}(\sigma)]$, and then applies `zerothLemmaGood_of_mem_dom` to the resulting condition whose domain already contains $y$.

2. **Empty-domain base case in the construction of $\tau_0$ (`friedman_wd.tex`, lines 894–904)**:
   - *Source text*: In the case $y \notin \mathrm{dom}(\sigma)$, the proof states: *"Pick $u_y \in \mathrm{dom}(\sigma)$ and $z_y \in D_0$ and define $\tau_0(y) := \sigma(u_y) \cup \{z_y, y\}$."*
   - *Discrepancy*: The empty partial map $\top$ belongs to $\mathbb{P}$ (its common intersection is $V^\star$ and its union is $\emptyset$, both infinite), and for $\sigma = \top$ we have $y \notin \mathrm{dom}(\sigma)$ while $\mathrm{dom}(\sigma) = \emptyset$, so no $u_y \in \mathrm{dom}(\sigma)$ exists.
   - *Counterexample*: `Papers.arxiv_2509_14222.errata_zerothLemmaGood_empty_dom` (`Papers/arxiv_2509_14222/GoodDelta.lean`) verifies that $\top \in \mathbb{P}$ satisfies $\mathsf{c}_0 \notin \mathrm{dom}(\top)$ and $\neg \exists u \in \mathrm{dom}(\top)$.
   - *Repair*: Defining $\tau_0(y) := X_0 \cup \{w, y\}$ directly from the base set $X_0 = \{\mathsf{c}_k : k \ge 0\}$ and a fresh witness $w \in V^\star \setminus \bigcup \sigma[\mathrm{dom}(\sigma)]$ (`ForcingCond.extendSingle`) extends $\sigma$ within $\mathbb{P}$ uniformly whether $\mathrm{dom}(\sigma)$ is empty or nonempty.

3. **Inductive invariant (5) for $\bigcap \tau_n[\mathrm{dom}(\tau_n)]$ (`friedman_wd.tex`, lines 862–867 and 926–933)**:
   - *Source text*: Inductive invariant (5) requires $\bigcap \tau_n[\mathrm{dom}(\tau_n)] \supseteq \bigcap \sigma[\mathrm{dom}(\sigma)] \setminus \bigcup_{i \le n} C_i$, while step (2) in the definition of $\tau_{n+1}$ sets $\tau_{n+1}(w_X) := X = (\tau_n(u) \setminus A) \cup B$ for arbitrary finite subsets $A, B \subseteq \mathrm{dom}(\tau_n)$.
   - *Discrepancy*: Elements of $\mathrm{dom}(\sigma)$ can lie inside $\bigcap \sigma[\mathrm{dom}(\sigma)]$ (for example, $u \in \sigma(u)$ when $\mathrm{dom}(\sigma) = \{u\}$), whereas $C \subseteq \bigcap \sigma[\mathrm{dom}(\sigma)] \setminus \mathrm{dom}(\sigma)$ is disjoint from $\mathrm{dom}(\sigma)$. Taking $A \subseteq \mathrm{dom}(\sigma)$ removes such elements from $X = \tau_{n+1}(w_X)$, violating invariant (5) as stated.
   - *Counterexample*: `Papers.arxiv_2509_14222.errata_zerothLemmaGood_inter_without_dom` (`Papers/arxiv_2509_14222/GoodDelta.lean`) takes $\sigma \in \mathbb{P}$ with $\mathrm{dom}(\sigma) = \{\mathsf{c}_0\}$ and $\sigma(\mathsf{c}_0) = X_0$, and $X = X_0 \setminus \{\mathsf{c}_0\}$, proving $\mathsf{c}_0 \in \bigcap \sigma[\mathrm{dom}(\sigma)]$, $\mathsf{c}_0 \notin C$ for every $C \subseteq \bigcap \sigma[\mathrm{dom}(\sigma)] \setminus \mathrm{dom}(\sigma)$, and $\mathsf{c}_0 \notin X$.
   - *Repair*: Restrict invariant (5) to points outside $\mathrm{dom}(\sigma)$, i.e., $(\bigcap \sigma[\mathrm{dom}(\sigma)] \setminus \mathrm{dom}(\sigma)) \setminus \bigcup_{i \le n} C_i \subseteq \bigcap \tau_n[\mathrm{dom}(\tau_n)]$ (`StageApprox.inter_sup` in `GoodDelta.lean`), which preserves infiniteness of $(\bigcap \tau[\mathrm{dom}(\tau)]) \setminus \mathrm{dom}(\tau)$.

### 2. Harmless Typographical Slips in `friedman_wd.tex`

- **Line 351 (Lemma 3)**: The quantifier reads *"For all $i, j \in \mathbb{Z}$"* while the displayed definition uses indices $\mathsf{c}_j \in^\star \mathsf{c}_k \Leftrightarrow_{\mathsf{def}} \mathsf{c}_j \in \mathsf{c}_k^\star$.
- **Line 1487 (Lemma 11)**: The codomain sequence is written $b_0, \ldots, g_m, g(a_{m+1})$ in place of $b_0, \ldots, b_m, g(a_{m+1})$.
- **Line 1609**: The proof writes $\mathcal{G}((a_0, b_0), \ldots, (b_m, b_m); a_{m+1}) \in \mathcal{G}_2$ for $\mathcal{G}((a_0, b_0), \ldots, (a_m, b_m); a_{m+1}) \in \mathcal{G}$.
- **Line 1721**: The domain and codomain closures are written $\Delta(\tau; \vec{x})$ and $\Delta(\tau; \vec{y})$ in place of $\Delta(\sigma_n; \vec{x})$ and $\Delta(\sigma_n; \vec{y})$.
- **Line 1735**: The displayed set comprehension for $\in^{\sigma_n}$ writes $u \in \sigma_n(u)$ in place of $u \in \sigma_n(v)$.
- **Line 1773**: The filter compatibility step writes $\sigma_0 \in D$ in place of $\sigma_0 \in G$.

## Source & Attribution

- **Title**: *Friedman's $ \mathsf{WD} $ is not parameter-free sequential*
- **Author(s)**: Juvenal Murwanashyaka
- **Copyright**: Copyright © 2025 Juvenal Murwanashyaka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.14222 (`arXiv:2509.14222v1`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, theorems, and corollaries of `friedman_wd.tex` (Sections 1–3) completely and `sorry`-free under standard Lean axioms:

1. **Weak Set Theories, Sequentiality, and the Automorphism Obstruction** (`Papers/arxiv_2509_14222/Theories.lean`):
   - Syntactic sentences and theories in `FirstOrder.Language.setTheory`: adjunctive set theory $\mathsf{AS} = \{\mathsf{AS}_1, \mathsf{AS}_2\}$ (`as1Sentence`, `as2Sentence`, `asTheory`), Friedman's widening-deletion theory $\mathsf{WD} = \{\mathsf{W}, \mathsf{D}\}$ (`wSentence`, `dSentence`, `wdTheory`), extensionality $\mathsf{EXT}$ (`extSentence`), binary union $\mathsf{BU}$ (`buSentence`), binary intersection $\mathsf{BI}$ (`biSentence`), $\mathsf{WD} + \mathsf{EXT}$ (`wdExtTheory`), and $\mathsf{WD} + \mathsf{EXT} + \mathsf{BU} + \mathsf{BI}$ (`wdExtBuBiTheory`).
   - Parametric $1$-direct interpretability of $\mathsf{AS}$ (`IsDirectSequential`) and parameter-free sequentiality (`IsParameterFreeSequential`), with the intended-domain non-vacuity witness `isParameterFreeSequential_asTheory` ($\mathsf{AS}$ is parameter-free sequential).
   - Soundness of $(V_\omega, \in) \models \mathsf{AS}$ (`hereditarilyFinite_models_asTheory`), preservation of hereditarily finite realizations (`RealizesHF`) under automorphisms (`RealizesHF.map_equiv`), rigidity of $(V_\omega, \in)$ (`equiv_eq_refl_stageSubstructure_omega0`), Friedman's parametric sequentiality of $\mathsf{WD}$, $\mathsf{WD} + \mathsf{EXT}$, and $\mathsf{WD} + \mathsf{EXT} + \mathsf{BU} + \mathsf{BI}$ (`isDirectSequential_wdTheory`, `isDirectSequential_wdExtTheory`, `isDirectSequential_wdExtBuBiTheory`), the self-membership dichotomy for homogeneous $L_\in$-structures (`homogeneous_self_mem_or_not_self_mem`), and the homogeneity obstruction (`not_isParameterFreeSequential_of_homogeneous_model`).
2. **Universe $V^\star$, Family $\mathcal{X}$, and the Forcing Partial Order $\mathbb{P}$** (`Papers/arxiv_2509_14222/ForcingPoset.lean`):
   - Countable domain $V^\star = \{\mathsf{c}_k : k \in \mathbb{Z}\}$ (`VStar`, `c`), base set $X_0 = \{\mathsf{c}_k : k \ge 0\}$ (`xZero`), and countable family $\mathcal{X}$ (`IsInXFamily`, `XFamily`) of subsets having finite symmetric difference with $X_0$.
   - Proof that any bijection $V^\star \to \mathcal{X}$ induces a model of $\mathsf{WD} + \mathsf{EXT} + \mathsf{BU} + \mathsf{BI}$ (`firstBasicLemma`, Lemma 3).
   - The forcing partial order $(\mathbb{P}, \subseteq)$ (`ForcingCond`) of partial injections $\sigma : V^\star \rightharpoonup \mathcal{X}$ with $u \in \sigma(u)$ on $\mathrm{dom}(\sigma)$ and infinite $(\bigcap \sigma[\mathrm{dom}(\sigma)]) \setminus \mathrm{dom}(\sigma)$ and $V^\star \setminus \bigcup \sigma[\mathrm{dom}(\sigma)]$.
   - Countability and density of $\mathcal{T} = \{T_k : k \in \mathbb{Z}\}$ and $\mathcal{S} = \{S_X : X \in \mathcal{X}\}$, and extraction of the generic bijection $\bigcup G : V^\star \simeq \mathcal{X}$ (`secondBasicLemma_countable_dense`, `unionStarEquiv`, `secondBasicLemma_bijection`, Lemma 4).
3. **Closure $\Delta$, Goodness Predicates, and Extension Lemmas** (`Papers/arxiv_2509_14222/GoodDelta.lean`, `Papers/arxiv_2509_14222/SecondLemmaGood.lean`, `Papers/arxiv_2509_14222/GoodExtensions.lean`):
   - Inductive closure $\Delta(\sigma; S)$ (`DeltaMem`, `Delta`, `DeltaList`), partial membership $\in^\sigma$ (`sigmaMem`), and goodness predicates $\mathsf{Good}_1(\sigma)$ (`Good1`) and $\mathsf{Good}_2(\sigma)$ (`Good2`).
   - Extension to $\mathsf{Good}_1$-closed conditions (`zerothLemmaGood`, Lemma 8), persistence along extensions (`firstLemmaGood_good1`, `firstLemmaGood_good2`, Lemma 9), stratified singleton equivalence (`secondLemmaGood`, Lemma 10), one-step sequence extension (`sectionWDExtensionLemma`, Lemma 11), countability and density of $\mathcal{G}$ (`countable_gFamily`, `isDense_gSet`, `gFamily_countable_dense`), and existence of a $\mathcal{D}$-generic filter (`exists_generic_dFamily`).
4. **Generic Model $\mathcal{V}^\star$, Automorphisms, and Main Results** (`Papers/arxiv_2509_14222/MainModel.lean`):
   - Back-and-forth automorphisms $F^k_\ell : \mathcal{V}^\star \simeq[L_\in] \mathcal{V}^\star$ mapping $\mathsf{c}_k \mapsto \mathsf{c}_\ell$ (`genericAutomorphism`, `genericAutomorphism_apply_c`).
   - Generic model theorem (`sec3Theorem`) and self-membership (`sec3Theorem_self_mem`), existence of a countable homogeneous model of $\mathsf{WD} + \mathsf{EXT} + \mathsf{BU} + \mathsf{BI}$ (`maintheorem`, Theorem 1), and non-parameter-free sequentiality of $\mathsf{WD} + \mathsf{EXT} + \mathsf{BU} + \mathsf{BI}$, $\mathsf{WD} + \mathsf{EXT}$, and $\mathsf{WD}$ (`not_isParameterFreeSequential_wdExtBuBi`, `not_isParameterFreeSequential_wdExt`, `not_isParameterFreeSequential_wd`).

## Module Map & Source Correspondence

| Module | Source (`friedman_wd.tex`) | Key Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2509_14222.lean` | Root export module | Re-exports all six submodules |
| `Papers/arxiv_2509_14222/Theories.lean` | Section 1 (Introduction) & Section 2 (L295–298) | `asTheory`, `wdTheory`, `wdExtTheory`, `wdExtBuBiTheory`, `IsDirectSequential`, `IsParameterFreeSequential`, `isParameterFreeSequential_asTheory`, `hereditarilyFinite_models_asTheory`, `equiv_eq_refl_stageSubstructure_omega0`, `isDirectSequential_wdTheory`, `isDirectSequential_wdExtTheory`, `isDirectSequential_wdExtBuBiTheory`, `homogeneous_self_mem_or_not_self_mem`, `not_isParameterFreeSequential_of_homogeneous_model` |
| `Papers/arxiv_2509_14222/ForcingPoset.lean` | Section 2, Lemma 3, Lemma 4 | `VStar`, `c`, `xZero`, `IsInXFamily`, `XFamily`, `firstBasicLemma`, `ForcingCond`, `tSet`, `tFamily`, `sSet`, `sFamily`, `secondBasicLemma_countable_dense`, `unionStarEquiv`, `secondBasicLemma_bijection` |
| `Papers/arxiv_2509_14222/GoodDelta.lean` | Section 2, Definitions 5–7, Lemma 8, Lemma 9 | `DeltaMem`, `Delta`, `DeltaList`, `Good1`, `sigmaMem`, `Good2`, `zerothLemmaGood`, `firstLemmaGood_good1`, `firstLemmaGood_good2`, plus proof-step counterexamples |
| `Papers/arxiv_2509_14222/SecondLemmaGood.lean` | Section 2, Lemma 10 | `deltaStrat`, `deltaStrat_claim1`–`deltaStrat_claim4`, `deltaList_singleton_eq_iUnion_deltaStrat`, `secondLemmaGood` |
| `Papers/arxiv_2509_14222/GoodExtensions.lean` | Section 2, Lemma 11, Lemma 12 (L1604) | `sectionWDExtensionLemma`, `gSet`, `gFamily`, `countable_gFamily`, `isDense_gSet`, `gFamily_countable_dense`, `dFamily`, `exists_generic_dFamily` |
| `Papers/arxiv_2509_14222/MainModel.lean` | Section 3 (Theorem 13, L1675) & Section 1 (Theorem 1, Corollary 2, L245) | `genericAutomorphism`, `genericAutomorphism_apply_c`, `sec3Theorem`, `sec3Theorem_self_mem`, `maintheorem`, `not_isParameterFreeSequential_wdExtBuBi`, `not_isParameterFreeSequential_wdExt`, `not_isParameterFreeSequential_wd` |
