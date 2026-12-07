# Common Fixed Points via Rational $\varphi$-Contractive Conditions in Orbitally Complete Metric Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Common Fixed Points via Rational $\varphi$-Contractive Conditions in Orbitally Complete Metric Spaces* (`arXiv:2509.06960v1`).

## Formalization Notes

The following statement adjustments and discrepancies in `Orbitally_complete_metric_spaces.tex` (`arXiv:2509.06960v1`) are documented and resolved in the formalization:

1. **Squared denominator in Jaggi's Theorems 1.1 and 2.5 (equations (1.1) and (2.2))**:
   - *Discrepancy*: Equations `(1.1)` in Theorem 1.1 and `(2.2)` in Theorem 2.5 print a squared denominator $d(x, y)^2$ in the rational terms $\alpha \frac{d(x, Sx)\,d(y, Ty)}{d(x, y)^2}$ and $\alpha \frac{d(x, S_n x)\,d(y, S_n y)}{d(x, y)^2}$.
   - *Resolution*: `jaggi_thm_1_1` (`Papers/arxiv_2509_06960/MainResults.lean`) and `jaggi_thm_1_7` (`Papers/arxiv_2509_06960/Convergence.lean`) repair this to the dimensionally homogeneous single denominator $d(x, y)$ from Jaggi (1975), with non-coincidence $x_{n+1} \ne x_{n+2}$ in `jaggi_thm_1_1`, and deduce the full equivalence and uniqueness in `jaggi_thm_1_7` without boundedness via coercivity of $t - (\alpha + \beta)t$.

2. **Missing second numerator factors in the rational contractive expressions (Definition 2.11, equations (2.3)–(2.5), Corollary 4.1, equation (4.1))**:
   - *Discrepancy*: Equations `(2.3)`, `(2.4)`, `(2.5)`, and `(4.1)` omit the second numerator factor in the rational terms (printing $\frac{d(Ax, Sx)}{d(Ax, Ay)}$ and $\frac{d(Ax, Ty)}{d(Ax, Ay)}$ instead of $\frac{d(Ax, Sx)\,d(Ay, Ty)}{d(Ax, Ay)}$ and $\frac{d(Ax, Ty)\,d(Ay, Sx)}{d(Ax, Ay)}$).
   - *Counterexample*: `singleNumerator_not_commonFixedPt` (`Papers/arxiv_2509_06960/MainResults.lean`) constructs continuous commuting selfmaps $A = \mathrm{id}$ and $S = T$ swapping $0$ and $1/10$ on the compact metric space $X = \{0, 1/10\} \subset \mathbb{R}$ with $\varphi(t) = \frac{1}{2} t$ that satisfy both the single-numerator inequality for $Ax \ne Ay$ and the coincidence clause $d(Ax, Ay) = 0 \implies d(Sx, Ty) = 0$, yet admit no common fixed point.
   - *Resolution*: `rationalContractiveExpr` (`Papers/arxiv_2509_06960/Defs.lean`) uses the symmetric products $d(Ax, Sx)\,d(Ay, Ty) / d(Ax, Ay)$ and $d(Ax, Ty)\,d(Ay, Sx) / d(Ax, Ay)$ used throughout the paper's proofs (e.g. Lemma 3.1, Theorem 3.3, Note 4.9, and Theorem 5.1).

3. **Duplicate `(A, S)` pair typo in Theorem 3.2 and Corollary 4.1**:
   - *Discrepancy*: Condition `(3.2.2)` of Theorem 3.2 states that "the pairs $(A, S)$ and $(A, S)$ are reciprocal continuous", and Corollary 4.1 states that "the pairs of mappings $(A, S)$ and $(A, S)$ are weakly commuting", omitting $(A, T)$ in both places.
   - *Resolution*: `IsRationalPhiContractive.existsUnique_commonFixedPt_of_compatible` and `IsRationalPhiContractive.tendsto_orbit_commonFixedPt_of_compatible` (`Papers/arxiv_2509_06960/MainResults.lean`) require `IsReciprocalContinuous A S` and `IsReciprocalContinuous A T`; `corollary_3_1` (`Papers/arxiv_2509_06960/CorollariesExamples.lean`) requires `IsWeaklyCommuting A S` and `IsWeaklyCommuting A T`.

4. **Coincidence side condition on flat regions of $A$ and orbit existence (Examples 4.4–4.8)**:
   - *Discrepancy*: Examples 4.4, 4.5, 4.6, and 4.8 assert that $S, T, A$ satisfy the full contractive condition `(2.3)` with $\varphi(t) = \frac{1}{2} t$; while the inequality holds whenever $Ax \ne Ay$, the coincidence clause $d(Ax, Ay) = 0 \implies d(Sx, Ty) = 0$ fails on the flat regions of $A$ where $S$ and $T$ take distinct values (at $x = y = 1$ in Example 4.4, $x = y = 2$ in Example 4.5, $x = 1/2, y = 1$ in Example 4.6, and $x = 0, y = 1/3$ in Example 4.8). Moreover, in Examples 4.7 and 4.8, no $(S, T, A)$-orbit exists for any starting point $x_0$ because $1/3 \notin \mathrm{range}(A)$ (Example 4.7) and $1/4 \notin \mathrm{range}(A)$ (Example 4.8) block the orbit recurrence.
   - *Counterexamples*: `ex33_not_isRationalPhiContractive`, `ex34_not_isRationalPhiContractive`, `ex35_not_isRationalPhiContractive`, and `ex37_not_isRationalPhiContractive` (`Papers/arxiv_2509_06960/CorollariesExamples.lean`) prove that the coincidence clause fails at those points while `ex33_contractive_of_ne`, `ex34_contractive_of_ne`, `ex35_contractive_of_ne`, and `ex37_contractive_of_ne` verify the inequality for all pairs with $Ax \ne Ay$; `ex36_not_exists_isSTAOrbit`, `ex37_not_exists_isSTAOrbit`, `ex36_isSTAOrbitallyComplete`, and `ex37_isSTAOrbitallyComplete` prove non-existence of $(S, T, A)$-orbits (and completeness of `staOrbitSet` Cauchy sequences) in Examples 4.7–4.8.

5. **Closure bar omitted in Remark 3.4 and Example 4.5**:
   - *Discrepancy*: Remark 3.4 states $u \in \mathcal{O}_{STA}(x_0)$, and Example 4.5 writes "$1 \in \mathcal{O}_{STA}(x_0)$" immediately after noting $1 \notin \mathcal{O}_{STA}(x_0)$.
   - *Counterexample & Resolution*: `ex34_one_not_mem_orbitSet` and `ex34_one_mem_closure_orbitSet` (`Papers/arxiv_2509_06960/CorollariesExamples.lean`) verify $1 \notin \mathcal{O}_{STA}(x_0)$ and $1 \in \overline{\mathcal{O}_{STA}(x_0)}$, matching Remark 3.4 (`u ∈ closure (staOrbitSet A x)`).

6. **Boundedness and coercivity hypothesis in Theorem 5.1**:
   - *Discrepancy*: The converse of Theorem 5.1 in the manuscript assumes $S_n \to S$ pointwise and $Su = Au = u$ without boundedness of $(u_n)$ or coercivity of $t - \varphi(t)$, under which $u_n \to u$ need not hold.
   - *Counterexample & Resolution*: `thm_4_1_unbounded_counterexample` (`Papers/arxiv_2509_06960/Convergence.lean`) constructs a star-metric space with $\varphi(t) = t^3 / (1 + t^2) \in \Phi$ and continuous $A$ satisfying every literal hypothesis of Theorem 5.1 where $(u_n)$ diverges from $u$. `tendsto_of_commonFixedPt_of_isBounded` and `tendsto_commonFixedPt_iff_of_isBounded` (`Papers/arxiv_2509_06960/Convergence.lean`) add `Bornology.IsBounded (range u)` as an explicit hypothesis, while `tendsto_of_commonFixedPt_of_tendsto_sub_atTop` proves the converse without boundedness under the coercivity hypothesis `Tendsto (fun t ↦ t - φ t) atTop atTop`.

7. **Coincidence side condition in the product-form note (Note 4.9)**:
   - *Discrepancy*: Note 4.9 states that replacing `(2.3)` by the product inequality `(4.2)` for all $x, y \in X$ preserves Lemma 3.1 without the condition $Ax \ne Ay$, omitting the coincidence clause $d(Ax, Ay) = 0 \implies d(Sx, Ty) = 0$.
   - *Counterexample & Resolution*: `note_3_8_counterexample` (`Papers/arxiv_2509_06960/MainResults.lean`) gives a three-point example with $\varphi(t) = \frac{1}{2}t$ satisfying the product inequality everywhere that has a non-Cauchy $(S, T, A)$-orbit. Retaining the coincidence clause restores Lemma 3.1 for arbitrary $\varphi \in \Phi$ without linearity or subhomogeneity (`IsRationalPhiContractiveProd.cauchySeq_orbit` in `Papers/arxiv_2509_06960/MainResults.lean`), and `IsRationalPhiContractive.isRationalPhiContractiveProd` / `IsRationalPhiContractiveProd.isRationalPhiContractive` (`Papers/arxiv_2509_06960/CorollariesExamples.lean`) formalize the super-/sub-homogeneous comparison.

8. **Linear majorant constant in Note 4.10**:
   - *Discrepancy*: Note 4.10 takes $\lambda = \alpha + \max\{\beta, \gamma\}$, which need not bound the sum of all three rational terms when both $\beta, \gamma > 0$.
   - *Resolution*: `isRationalPhiContractive_of_linear_rational` (`Papers/arxiv_2509_06960/CorollariesExamples.lean`) uses $\alpha + \beta + \gamma < 1$, while Phaneendra–Swatmaram's Theorem 1.2 (`phaneendra_swatmaram_thm_1_5` in `Papers/arxiv_2509_06960/MainResults.lean`) is proved directly under $\alpha + \beta < 1$ and $\alpha + \gamma < 1$.

## Source & Attribution

- **Title**: *Common Fixed Points via Rational $\varphi$-Contractive Conditions in Orbitally Complete Metric Spaces*
- **Author(s)**: Babu G.V.R, Alemayehu G. Negash, M. L. Sandhya, Meaza F. Bogale
- **Copyright**: Copyright © 2025 Babu G.V.R, Alemayehu G. Negash, M. L. Sandhya, Meaza F. Bogale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.06960 (`arXiv:2509.06960v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2509_06960/Defs.lean` | Control functions $\Phi$ (`IsControlFunction`), Singh–Meade iterate convergence (`IsControlFunction.tendsto_iterate_of_pos`), $(S, T, A)$-orbits (`IsSTAOrbit`, `staOrbitSet`), orbital completeness (`IsSTAOrbitallyComplete`), weak commutativity (`IsWeaklyCommuting`), compatibility (`IsCompatible`), compatibility of type $(A)$ (`IsCompatibleTypeA`), coincidence commutativity, reciprocal continuity (`IsReciprocalContinuous`), and rational $\varphi$-contractive predicates (`IsRationalPhiContractive`, `IsRationalPhiContractive₂`, `IsRationalPhiContractive₁`, `IsRationalPhiContractiveProd`) |
| `Papers/arxiv_2509_06960/MainResults.lean` | Cauchy orbit lemmas (`IsRationalPhiContractive.cauchySeq_orbit`, `IsRationalPhiContractiveProd.cauchySeq_orbit`), main three-map common fixed point theorems (`IsRationalPhiContractive.existsUnique_commonFixedPt_of_compatible`, `IsRationalPhiContractive.existsUnique_commonFixedPt_of_compatibleTypeA`), orbit limit membership (`IsRationalPhiContractive.tendsto_orbit_commonFixedPt_of_compatible`, `IsRationalPhiContractive.tendsto_orbit_commonFixedPt_of_compatibleTypeA`), two-map and sequence corollaries (`IsRationalPhiContractive₂.existsUnique_commonFixedPt`, `IsRationalPhiContractive.existsUnique_commonFixedPt_seq`), background theorems (`phaneendra_swatmaram_thm_1_5`, `jaggi_thm_1_1`), and discrepancy counterexamples (`singleNumerator_not_commonFixedPt`, `note_3_8_counterexample`) |
| `Papers/arxiv_2509_06960/CorollariesExamples.lean` | Linear-contraction corollary (`corollary_3_1`), separating examples on $\{0, 1\}$, $\mathbb{R}_+$, $(0, 1]$, $(0, 2]$, and $[0, 1/2]$ (`Ex14Space`–`Ex37Space`, including `ex36_not_exists_isSTAOrbit`, `ex37_not_exists_isSTAOrbit`), and product-form / linear-majorant notes |
| `Papers/arxiv_2509_06960/Convergence.lean` | Convergence of common fixed points for sequences of rational $\varphi$-contractive maps (`tendsto_commonFixedPt_imp`, `tendsto_of_commonFixedPt_of_isBounded`, `tendsto_of_commonFixedPt_of_tendsto_sub_atTop`, `tendsto_commonFixedPt_iff_of_isBounded`), divergence counterexample without boundedness or coercivity (`thm_4_1_unbounded_counterexample`), and Jaggi's convergence theorem (`jaggi_thm_1_7`) |

## Statement Notes

See `## Formalization Notes` for minor typographical discrepancies in `arXiv:2509.06960v1` resolved in the formalization (with compiling counterexamples).
