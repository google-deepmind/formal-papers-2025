# Embedding polynomial systems into vertically parametrised families: A case study on ODEbase (`arXiv:2501.00156v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Oliver Daisey, Yue Ren, and Yuvraj Singh,
*Embedding polynomial systems into vertically parametrised families: A case study on ODEbase*,
`arXiv:2501.00156v1` (2024-12-30), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2501.00156v1`) during Lean 4 formalization, together with formalized counterexamples and corrected statements under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section 2.2, Lemma 2.8 (label `lem:degree`, `main.tex:423-429`)

- **Compiled statement (`arXiv:2501.00156v1`)**: Let $I \subseteq K[x^\pm]$ be a complete intersection of codimension $r$, and let $F = \{f_1, \dots, f_r\}$ and $G = \{g_1, \dots, g_r\}$ be two generating sets of $I$. Let $\mathcal{I}_F, \mathcal{I}_G \subseteq K[a][x^\pm]$ be the vertically parametrised ideals induced by $F$ and $G$, respectively. Suppose $\mathrm{Supp}(f_i) \subseteq \mathrm{Supp}(g_i)$ for all $i \in [r]$. Then $\ell_{\mathcal{I}_F, K(a)} \le \ell_{\mathcal{I}_G, K(a)}$.
- **Issue**: As stated, the hypothesis $\mathrm{Supp}(f_i) \subseteq \mathrm{Supp}(g_i)$ does not imply $\ell_{\mathcal{I}_F, K(a)} \le \ell_{\mathcal{I}_G, K(a)}$ for minimal vertical ideals $\mathcal{I}_F$ and $\mathcal{I}_G$, even though it does hold for independently parametrised ("horizontal") systems (`[HelminckRen2022, Lemma 5.2]`). In a minimal vertical family, a monomial $x^{\alpha_j}$ shared across two equations receives the same parameter $a_j$; removing $x^{\alpha_j}$ from one equation while leaving it in another breaks that vertical coupling and can increase the generic root count.
- **Formalized counterexample (`Papers/arxiv-2501.00156/DegreeMonotonicity.lean`)**: Over any field $K$ with $2 \neq 0$, take $n = r = 2$ and
  $$F = \{ x_1^2 + x_1 x_2 + x_2 - 3,\; x_1 + x_2 - 2 \}, \qquad G = \{ x_1^2 + x_1 x_2 + x_2 - 3,\; x_1^2 + x_1 x_2 + x_1 + x_2 - 4 \}.$$
  Both `counterexSysF K` and `counterexSysG K` generate the codimension-$2$ complete intersection ideal $\langle x_1 - 1, x_2 - 1 \rangle \subseteq K[x_1^\pm, x_2^\pm]$ (`span_range_counterexSysF_eq`, `span_range_counterexSysG_eq`, `isCompleteIntersection_counterex`) and satisfy $\mathrm{Supp}(f_i) \subseteq \mathrm{Supp}(g_i)$ for all $i \in \{1, 2\}$ (`counterex_support_subset`), yet (`lemma_degree_counterexample`):
  $$\ell_{\mathcal{I}_F, K(a)} = 2 > 1 = \ell_{\mathcal{I}_G, K(a)}.$$
  Concretely, in $\mathcal{I}_{G, K(a)}$, $g_1$ and $g_2$ share $a_1 x_1^2 + a_2 x_1 x_2 + a_3 x_2$, so $g_2 - g_1 = a_4 x_1 - a_5$ solves $x_1$ uniquely ($x_1 = a_5/a_4$) and then $g_1$ solves $x_2$ linearly, giving generic root count $1$; in $\mathcal{I}_{F, K(a)}$, eliminating $x_2$ between $f_1$ and $f_2$ (which share $a_3 x_2$, and also $a_5$ when $3 \neq 0$) leaves a quadratic equation in $x_1$ and generic root count $2$ over every field $K$ with $2 \neq 0$.
- **Amended monotonicity (`Papers/arxiv-2501.00156/DegreeMonotonicity.lean`)**: Monotonicity holds when replacing entrywise support inclusion $\mathrm{Supp}(f_i) \subseteq \mathrm{Supp}(g_i)$ by support inclusion with agreeing shared coefficients (equivalently, restricting columns of a vertical system by setting a subset of the shared vertical parameters $a_j$ to zero):
  - `genericRootCount_minimalVerticalIdeal_le_of_support_subset` (sharp multi-monomial repair directly on minimal vertical ideals: whenever `systemSupport F ⊆ systemSupport G`, `(F i).coeff α = (G i).coeff α` for all `α ∈ systemSupport F`, and `F` generates a complete intersection of codimension $r$, we have `genericRootCount (minimalVerticalIdeal F) ≤ genericRootCount (minimalVerticalIdeal G)`),
  - `genericRootCount_verticalIdeal_castSucc_le` and `genericRootCount_verticalIdeal_castAdd_le` (arbitrary column restriction under the incidence-domain assumption),
  - `genericRootCount_verticalIdeal_castAdd_le_of_closedFiber` (closed-fibre criterion via Lemma 2.7 dominance),
  - `genericRootCount_minimalVerticalIdeal_le_of_dropLast` (single-column restriction when $G$ is a complete intersection).

### 2. Section 3.1, Example 3.2 (label `ex:embeddingScores`, `main.tex:497-504`)

- **Compiled statement (`arXiv:2501.00156v1`)**: For $F = \{x_1^2 + x_2^2 + x_1,\; x_1^2 + x_2^2 + 1\}$ with Macaulay matrix
  $$\mathrm{Mac}(F) = \begin{pmatrix} 1 & 1 & 1 & 0 \\ 1 & 1 & 0 & 1 \end{pmatrix},$$
  the score table reports $M(F) = \binom{4}{2} = 6$, $M_0(F) = 1$, $M_0^{\mathrm{nt}}(F) = 1$, $R_0(F) = \frac{1}{6}$, and $R_0^{\mathrm{nt}}(F) = 1$.
- **Issue**: All six $2 \times 2$ column pairs $J \in \binom{\{1, 2, 3, 4\}}{2}$ give nontrivial minors of $\mathrm{Mac}(F)$: for every $J$, there is a bijection matching row $1$ (supported in $\{1,2,3\}$) and row $2$ (supported in $\{1,2,4\}$) to nonzero entries. Hence $M^{\mathrm{nt}}(F) = 6$, while $M_0^{\mathrm{nt}}(F) = 1$ (from $J = \{1, 2\}$), so
  $$R_0^{\mathrm{nt}}(F) = \frac{M_0^{\mathrm{nt}}(F)}{M^{\mathrm{nt}}(F)} = \frac{1}{6} \neq 1.$$
  (The table entry $R_0^{\mathrm{nt}}(F) = 1$ appears to evaluate $M_0^{\mathrm{nt}}(F) / M_0(F) = 1/1$ instead of $M_0^{\mathrm{nt}}(F) / M^{\mathrm{nt}}(F)$.)
- **Formalized proof (`Papers/arxiv-2501.00156/MacaulayMatrix.lean`)**: Over any nontrivial commutative ring `K` (in particular over `ℂ` and `ℚ`):
  - `macaulayMatrix_embeddingSysF : macaulayMatrix embeddingSuppF (embeddingSysF K) = exMacF K`
  - `numMinors_exMacF : numMinors (exMacF K) = 6`
  - `numNontrivialMinors_exMacF : numNontrivialMinors (exMacF K) = 6`
  - `numNontrivialZeroMinors_exMacF : numNontrivialZeroMinors (exMacF K) = 1`
  - `scoreR0Nt_exMacF : scoreR0Nt (exMacF K) = 1 / 6`
  - `scoreR0Nt_exMacF_ne_one : scoreR0Nt (exMacF K) ≠ 1`.

### 3. Section 4, Example 4.4 and Figure 2 (labels `ex:greedyNotOptimal`, `fig:greedyNotOptimal`, `main.tex:668-755`)

- **Compiled statement (`arXiv:2501.00156v1`)**: The text of Example 4.4 defines
  $$f_1 \coloneqq 1 + x + xy, \qquad f_2 \coloneqq y + x + xy, \qquad f_3 \coloneqq x + y + x^2y + y^2x,$$
  and states that Figure 2 shows the supports of these polynomials together with their optimal alignment and a non-optimal greedy alignment. However, Figure 2 (`main.tex:682-699`) plots
  $$S_1^{\mathrm{fig}} = \{(0,0), (0,1), (1,1)\}, \qquad S_2^{\mathrm{fig}} = \{(0,0), (1,0), (1,1)\}, \qquad S_3^{\mathrm{fig}} = \{(1,0), (0,1), (1,2), (2,1)\}.$$
- **Issue**:
  1. **Support mismatch**: In the text, $\mathrm{Supp}(f_1) = \{(0,0), (1,0), (1,1)\}$ and $\mathrm{Supp}(f_2) = \{(0,1), (1,0), (1,1)\}$. In Figure 2, $S_2^{\mathrm{fig}}$ equals $\mathrm{Supp}(f_1)$, while $S_1^{\mathrm{fig}} = \{(0,0), (0,1), (1,1)\}$ differs from $\mathrm{Supp}(f_1)$ (`exampleSupportOneText_ne_fig`), and $\mathrm{Supp}(f_2)$ equals neither $S_2^{\mathrm{fig}}$ (`exampleSupportTwoText_ne_fig`) nor any translate of either $S_1^{\mathrm{fig}}$ or $S_2^{\mathrm{fig}}$ (`not_exists_vadd_exampleSupportTwoText_eq_fig`).
  2. **Greedy alignment tie-breaking**: For both the text supports and the Figure 2 supports, the optimal alignment cost is $5$ (`alignmentCost_exampleSupportsText_optimal`, `isOptimalAlignment_exampleSupportsText`, `alignmentCost_exampleSupportsFig_optimal`, `isOptimalAlignment_exampleSupportsFig`). However, on the Figure 2 supports $(S_1^{\mathrm{fig}}, S_2^{\mathrm{fig}}, S_3^{\mathrm{fig}})$, every greedy alignment produced by `GreedyAlignment` has union cardinality $6$ (`alignmentCost_eq_six_of_isGreedyAlignment_exampleSupportsFig`, `not_isOptimalAlignment_of_isGreedyAlignment_exampleSupportsFig`), matching Figure 2's bottom-right panel, whereas on the literal text supports $(\mathrm{Supp}(f_1), \mathrm{Supp}(f_2), \mathrm{Supp}(f_3))$, different step-1 greedy tie-breaking choices yield both cost $6$ at `(0, (0, 0), (0, 0))` (`isGreedyAlignment_exampleSupportsText_nonoptimal`, `alignmentCost_exampleSupportsText_nonoptimal`, `not_isOptimalAlignment_exampleSupportsText_nonoptimal`) and optimal cost $5$ at `(0, (0, -1), (0, -1))` (`isGreedyAlignment_exampleSupportsText_optimal`), so the text example only produces a suboptimal greedy alignment under a specific tie-breaking choice.
- **Formalized verification (`Papers/arxiv-2501.00156/AlignmentExamples.lean`)**: Both the literal text polynomial supports (`exampleSupportsText`) and the Figure 2 TikZ point sets (`exampleSupportsFig`) are formalized alongside `exampleSupportOneText_ne_fig`, `exampleSupportTwoText_ne_fig`, `not_exists_vadd_exampleSupportTwoText_eq_fig`, optimal-cost proofs, and exact classifications of greedy alignments for both variants.

## Source & Attribution

- **Title**: *Embedding polynomial systems into vertically parametrised families: A case study on ODEbase*
- **Author(s)**: Oliver Daisey, Yue Ren, Yuvraj Singh
- **Copyright**: Copyright © 2024 Oliver Daisey, Yue Ren, Yuvraj Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00156 (`arXiv:2501.00156v1`); arXiv math.AG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live inside `namespace Papers.arxiv_2501_00156`.
- **Mathematical coverage**: All compiled definitions, lemmas, propositions, explicit examples, and exact case-study claims in Sections 2–4 (`main.tex`, `arXiv:2501.00156v1`) are formalized:
  - **§2.1 (Convention 2.1, Definitions 2.2–2.3)**: Multivariate Laurent rings `K[x₁±, ..., xₙ±]`, parametrised rings `K[a][x±]`, parameter specialisations, generic specialisations `K(a)[x±]`, generic dimension, generic root count, and generic degree (`MvLaurent.lean`, `LaurentSystem.lean`).
  - **§2.2 (Definitions 2.4–2.5, Example 2.6, Lemmas 2.7–2.8)**: Vertically parametrised systems and ideals, minimal vertical systems and ideals, permutation invariance, complete-intersection incidence dimension and dominance (`VerticalIncidence.lean`, `VerticalDimension.lean`, Lemma 2.7), full worked comparison of Example 2.6 over arbitrary fields `K` with `2 ≠ 0` and over `ℂ` (`EmbeddingExamples.lean`), and Lemma 2.8 support-inclusion/column-drop monotonicity (`genericRootCount_minimalVerticalIdeal_le_of_support_subset`, `genericRootCount_minimalVerticalIdeal_le_of_dropLast`) together with a complete counterexample to unmodified literal support inclusion (`TorsionFreeSpecialisation.lean`, `DegreeMonotonicity.lean`; see `## Formalization Notes`).
  - **§2.3 & §3.1 (Definition 2.9, Lemma 2.10, Definitions 3.1 & 3.4, Example 3.2)**: Macaulay matrices, trivial and nontrivial minors, vanishing of trivial minors (Lemma 2.10), minor-based scores `S`, `S₀`, `S₀^{nt}`, `R₀`, `R₀^{nt}`, positivity of `M(F)` and `M^{nt}(F)` for full-row-rank systems and complete intersections, exact score table for Example 3.2 over any nontrivial commutative ring `K` (including `ℂ` and `ℚ`) with the corrected `R₀^{nt}(F) = 1/6 ≠ 1` (`MacaulayMatrix.lean`; see `## Formalization Notes`), and monomial perturbations (`Perturbations.lean`).
  - **§3.2 (`exp:features`)**: Formal verification of the explicit mathematical claims for `BIOMD0000000629` (the three linear conservation constraints uniquely determining `x₁, x₂, x₄` from `x₃, x₅` for `κ₁ ≠ 0`, ideal reduction `⟨f₁, …, f₅⟩ = ⟨f₃, f₅⟩` with and without constraints, and strict improvement of `S` under `{x₄ ⋅ f₃, f₅}`) and `BIOMD0000000405` (invariance of `S` when multiplying `f₂` by `x₃`, `x₄`, or `x₅`) (`Perturbations.lean`).
  - **§4 (Problem 4.1, Algorithm 4.3, Example 4.4, Figure 2)**: Optimal translation alignment, `GreedyAlignment` algorithm and optimality of each greedy step, and full enumeration of optimal (cost `5`) and greedy alignments for both the text supports (`cost 5` and `cost 6`) and Figure 2 supports (`cost 6` on all greedy choices) (`GreedyAlignment.lean`, `AlignmentExamples.lean`; see `## Formalization Notes`).
- **Non-theorem prose / empirical / software boundaries**: Historical and literature surveys (Remark 3.3 tropical intersection intuition illustrated in Figure 1; Remark 4.2 polytope-alignment complexity survey), empirical dataset runs across 31/70 ODEbase models in Section 3.2 and Experiment 4.5 (Figure 3 / `graph.tex`), and the Julia interface documentation in Section 5 (`OscarODEbase.jl`) are experimental/software exposition rather than mathematical theorems.

## Module Map

| Module | Source correspondence (`arXiv:2501.00156v1`) | Main contents |
|:--- |:--- |:--- |
| [Papers/arxiv-2501.00156.lean](Papers/arxiv_2501_00156/) | Umbrella export | Re-exports all 11 modules below |
| [MvLaurent.lean](Papers/arxiv_2501_00156/MvLaurent.lean) | §2.1 Convention 2.1 | `MvLaurent`, torus evaluation, localization isomorphism away from `∏ Xᵢ`, finite type, Noetherianity, domain, `ringKrullDim = n` |
| [LaurentSystem.lean](Papers/arxiv_2501_00156/LaurentSystem.lean) | §2.1–§2.2 Conv. 2.1, Defs. 2.2–2.5 | `ParamLaurent`, `specializeAt`, `GenericLaurent`, `genericDim`, `genericRootCount`, `genericDegree`, `verticalSystem`, `minimalVerticalIdeal`, `IsCompleteIntersection` |
| [VerticalIncidence.lean](Papers/arxiv_2501_00156/VerticalIncidence.lean) | §2.2 Lemma 2.7 (incidence) | Row linear independence for complete intersections, incidence ring isomorphism, irreducibility and Krull dimension `m + n - r` |
| [VerticalDimension.lean](Papers/arxiv_2501_00156/VerticalDimension.lean) | §2.2 Lemma 2.7 | Dominance of `K[a] → K[a][x±] / verticalIdeal`, `genericDim_minimalVerticalIdeal_eq_of_isCompleteIntersection` |
| [TorsionFreeSpecialisation.lean](Papers/arxiv_2501_00156/TorsionFreeSpecialisation.lean) | §2.2 Lemma 2.8 (algebraic engine) | Special-fibre `finrank` inequality for torsion-free `L[X]`-modules, last-parameter specialisation `aₘ ↦ 0` |
| [MacaulayMatrix.lean](Papers/arxiv_2501_00156/MacaulayMatrix.lean) | §2.3 Def. 2.9, Lemma 2.10; §3.1 Def. 3.1, Ex. 3.2 | `macaulayMatrix`, `minorDet`, `IsNontrivialMinor`, Lemma 2.10, scores `S`/`S₀`/`S₀^{nt}`/`R₀`/`R₀^{nt}`, full-rank positivity, polymorphic Example 3.2 formalization note |
| [EmbeddingExamples.lean](Papers/arxiv_2501_00156/EmbeddingExamples.lean) | §2.2 Ex. 2.6; §3.1 Def. 3.1 | Complete-intersection minor positivity, 2-variable Laurent `finrank` lemmas, `ℓ_I = ℓ_{I_F, K(a)} = 2 < 4 = ℓ_{I_G, K(b)}` |
| [DegreeMonotonicity.lean](Papers/arxiv_2501_00156/DegreeMonotonicity.lean) | §2.2 Lemma 2.8 | Multi-monomial support-subset and column-drop monotonicity (`genericRootCount_minimalVerticalIdeal_le_of_support_subset`, `genericRootCount_verticalIdeal_castSucc_le`, `genericRootCount_minimalVerticalIdeal_le_of_dropLast`) and counterexample to literal support inclusion |
| [Perturbations.lean](Papers/arxiv_2501_00156/Perturbations.lean) | §3.1 Def. 3.4; §3.2 `exp:features` | `perturbSystem`, `IsPerturbation`, `embeddingSysG_eq_perturb_embeddingSysF`, `BIOMD0000000629` conservation constraints & ideal reduction, and `BIOMD0000000405` proofs |
| [GreedyAlignment.lean](Papers/arxiv_2501_00156/GreedyAlignment.lean) | §4 Problem 4.1, Algorithm 4.3 | `alignedUnion`, `alignmentCost`, `IsOptimalAlignment`, `greedyStep`, `IsGreedyAlignment`, `greedyAlignment` |
| [AlignmentExamples.lean](Papers/arxiv_2501_00156/AlignmentExamples.lean) | §4 Example 4.4, Figure 2 | Text vs Figure 2 support mismatch proof, optimal alignment (cost `5`), and greedy alignment costs (`5`/`6` vs `6`) |
