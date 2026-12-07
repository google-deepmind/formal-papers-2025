# On the Weight Distribution of Linear Sets with Complementary Weights and Related Constructions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the weight distribution of linear sets with complementary weights and related constructions*
- **Author(s)**: Geertrui Van de Voorde, Ferdinando Zullo
- **Copyright**: Copyright © 2025 Geertrui Van de Voorde, Ferdinando Zullo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.20057 (`arXiv:2511.20057v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This project formalizes all compiled definitions, propositions, lemmas, theorems, corollaries,
remarks, and explicit constructions in Sections 1–5 of `arXiv:2511.20057v1` in Lean 4
(`Papers/arxiv_2511_20057/`), together with reusable finite-field linearized-kernel theory in
`PaperLib.FieldTheory.Finite.LinearizedKernel` and canonical rank-metric weight
`RankMetric.rankWeight` from `PaperLib.InformationTheory.Coding.LinearizedGabidulin`. Section 6
consists purely of open problems and has no formalizable theorems.

Every declaration across both `Papers.arxiv_2511_20057` and
`PaperLib.FieldTheory.Finite.LinearizedKernel` is proved strictly **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s. Three statement-level
discrepancies in the source preprint are repaired sharply and accompanied by standard-Lean-axioms
counterexamples under `## Formalization Notes` below; three further results (`cor:UasUST`,
`prop:tracextrace`, and `thm:bigfromsmall`) are formalized in strictly stronger generality by
dropping unused hypotheses.

## Module Map

### Reusable Finite-Field Library (`PaperLib/`)

| Module | Contents |
| :--- | :--- |
| `PaperLib.FieldTheory.Finite.LinearizedKernel` | Gow–Quinlan kernel bound (`AlgEquiv.finrank_ker_sigmaCombLinearMap_le`, `FiniteField.finrank_ker_frobeniusPowComb_le`) and Csajbók–Marino–Polverino–Zullo relative norm criterion (`AlgEquiv.norm_eq_of_finrank_ker_sigmaCombLinearMap_eq`, `FiniteField.norm_eq_of_finrank_ker_frobeniusPowComb_eq`) with positive and sharpness witnesses (`FiniteField.finrank_ker_frobeniusPowComb_witness_three_two`, `FiniteField.finrank_ker_frobeniusPowComb_lt_witness_three_three`, `FiniteField.finrank_ker_frobeniusPowComb_not_le_of_leading_zero`). |

### Paper Formalization (`Papers.arxiv_2511_20057`)

| Module | Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2511_20057.Defs` | §1 | `ptInfty`, `ptZero`, `ptOne`, `ptSlash`, `HasComplementaryWeights`, `prodSubmoduleEquiv`, `offsetGraphMap`, `offsetGraphSubmodule`, `exists_notMem_range_and_eq_offsetGraphSubmodule`, `linearSetWeightEnum`. |
| `Papers.arxiv_2511_20057.ComplementaryWeights` | §2 | `linearSetWeight_prod_ptOne`, `pglEquiv_prod_of_hasComplementaryWeights` (NPSZ22 Prop. 3.2), `setOf_ptOne_weight_eq_prod` & `ncard_setOf_ptOne_weight_eq_prod` (`thm:numberopointsr`), `exists_submodule_no_weight_r_of_finrank_le` (Prop. 2.2), `finrank_le_half_of_only_two_gt_one` (`cor:UasUST`, without assuming $k \le n$), `exists_eq_offsetGraphSubmodule_prod_and_weight_le_one_iff` & `exists_eq_offsetGraphSubmodule_prod_qLinearized_and_weight_le_one_iff` (`th:relationfandg`). |
| `Papers.arxiv_2511_20057.WeightCriteria` | §3 | `submodulesOfFinrank`, `preimageInterSet`, `setOf_weight_ge_prod` (`thm:weightSxT`), `setOf_weight_eq_prod` (`cor:preciseThm3.2`), `prodRankCodeGenMatrix`, `rankWeight_vecMul_one_neg_prodRankCodeGenMatrix`, `ncard_rankCode_weight_eq` (Remark 3.4, repaired, using canonical `RankMetric.rankWeight`), `only_two_weight_ge_two_iff` & `setOf_weight_ge_two_eq_pair_iff` (`weg`, repaired), `linearSetWeight_prod_ptSlash` (`prop:weightpointSalphaT`), `offsetWeightMap`, `linearSetWeight_offsetGraphSubmodule_prod_ptSlash` (`cor:weightscomplpoli`), `linearSetWeight_offsetGraphSubmodule_self_prod_ptSlash` (`eta=xi`), plus `remark_rankCode_weight_eq_counterexample` and `weg_rank_one_counterexample`. |
| `Papers.arxiv_2511_20057.ExplicitFamilies` | §4 | `traceEndo`, `linearSetWeight_offsetGraphSubmodule_traceEndo_le` & `_algebraMap` (`prop:tracewithf`), `_le_one_of_bijective` (`lem:tracewithinvertible`), `linearSetWeight_traceEndo_prod_ptSlash` (`prop:tracextrace`, without odd-`q`), `linearSetWeight_frobenius_traceEndo_prod_le` (`lem:tracewithxq`), `linearSetWeight_frobeniusPow_self_prod` & `_eq_one_of_norm_ne` (`prop:powerqxpowerq`), `lpMap` & `linearSetWeight_lpMap_self_prod` (`prop:LPxLP`), `linearSetWeight_offsetGraphSubmodule_self_prod_bounds` (`prop:fxf`), and joint non-vacuity witnesses (`tracextrace_nonvacuity`, `powerqxpowerq_norm_ne_nonvacuity`, `lpMap_self_prod_nonvacuity`). |
| `Papers.arxiv_2511_20057.IterativeConstruction` | §5.1–§5.2 | `iteratedLiftSubmodule`, `finrank_iteratedLiftSubmodule`, `linearSetWeight_iteratedLiftSubmodule_ptZero_ptInfty`, `linearSetWeight_iteratedLiftSubmodule_ptSlash`, `linearSetWeightEnum_iteratedLiftSubmodule`, `thm_bigfromsmall` (`thm:bigfromsmall`, without $\langle(1,0)\rangle \notin L_f$), `linearSetWeightEnum_rankFourLift` & `exists_rankFourLift_frobenius` (rank-$4$ example), `exists_iteratedLinearSet` & `exists_iteratedLinearSet_graph` (`cor:iterating`), `exists_manyWeights_zmod_two` (`cor:manyweights`), and `rankFourLift_zmod_two_witness`. |
| `Papers.arxiv_2511_20057.EvenTypeSets` | §5.3 | `IsEvenTypeSet`, `lineXZero`, `translationAffineSet`, `translationInfinitySet`, `translationEvenSet`, `translationEvenSet_isEvenType_and_sizes` (`lem:translationset`, repaired `x : K`), `lem_translationset_kstar_counterexample`, `exists_evenTypeSet_fewWeights` (`cor:evensetfewweights`), `exists_evenTypeSet_manyWeights` (`cor:evenset`), and joint non-vacuity witnesses (`translationset_nonvacuity`, `evensetfewweights_r_two_witness`, `evenset_m_two_witness`). |
| `Papers.arxiv_2511_20057` | — | Root umbrella exporting all six paper modules. |

---

## Formalization Notes

Three compiled statements in `arXiv:2511.20057v1` require minor boundary or indexing adjustments to
hold as stated; each literal statement is refuted by a concrete standard-Lean-axioms counterexample
and proved in its sharp repaired form:

1. **Remark 3.4 (`main.tex` lines 311–312, `arXiv:2511.20057v1`)**:
   - *Source statement*: For a $2$-dimensional $E$-linear rank-metric code $\mathcal{C} \subseteq E^k$
     with generator matrix $G = \mathrm{diag}(s_1, \dots, s_{k-r} \mid t_1, \dots, t_r)$ spanning
     $S$ ($\dim_F S = m = k - r$) and $T$ ($\dim_F T = r$), Remark 3.4 states that the number of
     codewords of rank weight $n - i$ equals
     $\lvert\{\alpha(\xi, 1) \mid \xi \in \mathcal{I}_i(S, T) \setminus \mathcal{I}_{i+1}(S, T),\; \alpha \in E\}\rvert$.
   - *Adjustment*: First, by $\mathrm{rk}_q((1, -\xi)G) = k - w_{L_{S \times T}}(\langle(\xi, 1)\rangle)$
     (`main.tex` line 310), the target rank weight is $k - i$ rather than $n - i$ ($k$ need not
     equal $n$). Second, allowing $\alpha = 0$ collapses all $\xi$ to $(0, 0)$ (rank weight
     $0 \ne k - i$), contributing $1$ instead of multiplying by $|E| - 1$; restricting to
     $\alpha \in E^\times$ also requires adding the $|E| - 1$ nonzero multiples $\alpha(0, 1)G$
     when $i = k - r = m$ (since $\mathrm{rk}_F((0, 1)G) = r = (m + r) - m$).
   - *Counterexample & sharp repair*: Over $F = \mathbb{F}_2$, $E = \mathbb{F}_8$ ($n = 3$),
     $S = T = \mathbb{F}_2 \cdot 1$ ($m = r = 1$, $k = 2 \le n$), and $i = 1$, the literal set has
     size $15$, whereas $\mathcal{C}$ has $21$ codewords of rank weight $k - 1 = 1$ and $42$ of
     rank weight $n - 1 = 2$, and $(|E| - 1)\lvert\mathcal{I}_1 \setminus \mathcal{I}_2\rvert = 14 \ne 21$
     (`Papers.arxiv_2511_20057.remark_rankCode_weight_eq_counterexample`). For $1 \le m$,
     $1 \le r$, and $1 \le i \le r$, `Papers.arxiv_2511_20057.ncard_rankCode_weight_eq` proves
     the exact count $(|E| - 1)\lvert\mathcal{I}_i(S, T) \setminus \mathcal{I}_{i+1}(S, T)\rvert +
     (\text{if } i = m \text{ then } |E| - 1 \text{ else } 0)$.

2. **Corollary 3.5 (`weg`, `main.tex` lines 321–326, `arXiv:2511.20057v1`)**:
   - *Source statement*: For $U = S \times T$ with $\dim_F S = k - r$, $\dim_F T = r$, and
     $r \le k - r$, $L_U$ has only two points of weight at least $2$ iff $\dim_F(a_1 S \cap a_2 S) = 0$
     for all $F$-linearly independent $a_1, a_2 \in T$.
   - *Adjustment*: Requires $r \ge 2$. When $r = 1$, no $F$-linearly independent pair $a_1, a_2 \in T$
     exists, so the intersection condition holds vacuously, whereas $\langle(0, 1)\rangle$ has
     weight $r = 1 < 2$ and every $\langle(\xi, 1)\rangle$ has weight at most $\dim_F T = 1$, so
     $L_{S \times T}$ has at most one point of weight $\ge 2$.
   - *Counterexample & sharp repair*: Over $F = \mathbb{F}_2$, $E = \mathbb{F}_8$ ($n = 3$) with
     $\dim_F S = 2$ and $\dim_F T = 1$ ($r = 1 \le 2 = k - r$, $k = 3 \le n$), the pair condition
     holds vacuously while $L_{S \times T}$ has only one point of weight $\ge 2$
     (`Papers.arxiv_2511_20057.weg_rank_one_counterexample`). Under $2 \le r \le k - r$,
     `Papers.arxiv_2511_20057.only_two_weight_ge_two_iff` and
     `Papers.arxiv_2511_20057.setOf_weight_ge_two_eq_pair_iff` prove the exact equivalence.

3. **Lemma 5.6 (`lem:translationset`, `main.tex` line 691, `arXiv:2511.20057v1`)**:
   - *Source statement*: Defines $\mathcal{S} = \{\langle(1, x, g(x))\rangle \mid x \in \mathbb{F}_q^*\}$
     and $\mathcal{S}_\infty = (X = 0) \setminus \{\langle(0, x, g(x))\rangle \mid x \in \mathbb{F}_q^*\}$,
     concluding that $\overline{\mathcal{S}} = \mathcal{S} \cup \mathcal{S}_\infty$ is a set of
     even type in $\mathrm{PG}(2, q)$ of size $2q + 1 - |L_g|$ with line intersection sizes
     $0, 2^{w_1}, \dots, 2^{w_k}$ and $q + 1 - |L_g|$.
   - *Adjustment*: Omitting $x = 0$ removes $\langle(1, 0, 0)\rangle$ from $\mathcal{S}$ (whereas
     the proof at line 694 invokes $|\mathcal{S}| = q$, which requires $x \in \mathbb{F}_q$), reducing
     $|\overline{\mathcal{S}}|$ to $2q - |L_g|$ and breaking evenness on lines through
     $\langle(1, 0, 0)\rangle$; also, lines with direction in $\mathcal{S}_\infty$ meet
     $\overline{\mathcal{S}}$ in $2$ points whenever $L_g \ne \mathrm{PG}(1, q)$ (as noted in the
     proof at line 694 and used in Corollaries 5.7 and 5.8).
   - *Counterexample & sharp repair*: Over $K = \mathbb{F}_4$ with $g = 0$ ($|L_g| = 1$), the
     $\mathbb{F}_4^*$-restricted set has cardinality $7 \ne 8$ and meets $Y = 0$ in the single point
     $\langle(0, 0, 1)\rangle$ (`Papers.arxiv_2511_20057.lem_translationset_kstar_counterexample`).
     Defining $\mathcal{S}$ over all $x \in K$ yields an even-type set of size $2q + 1 - |L_g|$
     with exact intersection spectrum $\{0, q + 1 - |L_g|\} \cup (\{2\} \text{ if } L_g \ne \mathrm{PG}(1, q)) \cup \{2^{w_{L_g}(P)} \mid P \in L_g\}$
     (`Papers.arxiv_2511_20057.translationEvenSet_isEvenType_and_sizes`).
