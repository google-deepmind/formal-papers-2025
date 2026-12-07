# The Arboricity Polynomial

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`module` system) formalization of Felix Breuer and Caroline J. Klivans, *The Arboricity Polynomial* (`arXiv:2505.02822`, dated 2025-05-07), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled text of `Arborarxiv.tex`
(Felix Breuer and Caroline J. Klivans, *The Arboricity Polynomial*, `arXiv:2505.02822`, dated
2025-05-07), stopping before `\end{document}` (line 709).

### 1. Section 3, Example 3.2 (line 389): `(2, 3, 2, 2, 1)` listed as a non-solution

- **Source text**: For the $5$-item scheduling problem
  $S = (x_3 \le x_4) \land (x_5 \le x_1) \land (x_4 \le x_3)$ and $k = 3$, Example 3.2 lists
  $(2, 3, 2, 2, 1)$ among the tuples that do not satisfy $S$.
- **Note**: For $\omega = (2, 3, 2, 2, 1)$ (0-based `![1, 2, 1, 1, 0] : Fin 5 → Fin 3`),
  all three conjuncts hold: $x_3 = 2 \le 2 = x_4$, $x_5 = 1 \le 2 = x_1$, and $x_4 = 2 \le 2 = x_3$.
  Hence `(2, 3, 2, 2, 1)` is a valid $3$-schedule for $S$. The remaining three tuples listed on
  line 389 (`(3, 2, 2, 3, 2)`, `(1, 2, 3, 2, 3)`, and `(1, 1, 2, 1, 1)`) do fail $S$.
- **Lean counterexample & verification**:
  - `Papers.arxiv_2505_02822.exFiveSchedule_evalFin_two_three_two_two_one` (`Scheduling.lean`)
    verifies `exFiveSchedule.evalFin (![1, 2, 1, 1, 0] : Fin 5 → Fin 3)`.
  - `Papers.arxiv_2505_02822.exFiveSchedule_evalFin_three_neg` (`Scheduling.lean`) verifies the
    failure of the three remaining tuples together with an invalid example `![0, 2, 1, 1, 1]`.

### 2. Section 4, Proposition `aprop`, item (1) (lines 564, 571): empty ground set edge case

- **Source text**: Proposition `aprop`(1) states without restriction that the constant term of
  $\mathcal{A}_{\mathcal{M}}(k)$ equals $0$ (equivalently $k \mid \mathcal{A}_{\mathcal{M}}(k)$),
  arguing that there are no independent covers of size $0$.
- **Note**: When the ground set $E$ is empty ($|E| = 0$), the unique empty function
  $g : \emptyset \to [0]$ is vacuously an independent cover (every color fiber is $\emptyset$,
  which is independent). Thus $\mathcal{A}_M(k) = 1$ for all $k$, whose constant term is $1 \ne 0$.
- **Lean counterexample & amended statements**:
  - `Papers.arxiv_2505_02822.arboricityPoly_emptyOn_zero` (`ArboricityPoly.lean`) constructs
    `M := Matroid.freeOn ∅ : Matroid (Fin 0)` and proves `arboricityPoly M = 1`,
    `(arboricityPoly M).eval 0 = 1`, `(arboricityPoly M).coeff 0 ≠ 0`, and
    `¬ Polynomial.X ∣ arboricityPoly M`.
  - Under the explicit nonempty ground-set hypothesis `hE : M.E.Nonempty`,
    `arboricityPoly_eval_zero`, `arboricityPoly_coeff_zero`, and `X_dvd_arboricityPoly`
    (`ArboricityPoly.lean`) prove the stated vanishing of the constant term and divisibility by
    $X$.

### 3. Section 4, Proposition `aprop`, item (3) (lines 566, 573): looplessness hypothesis

- **Source text**: Proposition `aprop`(3) states without assuming looplessness that
  $\mathcal{A}_{\mathcal{M}}(k)$ is monic of degree $|E|$, arguing that all $n!$ ordered
  partitions of $E$ into $n$ singleton blocks yield independent covers.
- **Note**: If $\mathcal{M}$ contains a loop $e \in E$, then $\{e\}$ is dependent, so no
  subset containing $e$ is independent and no independent cover exists for any $k$ (including
  singleton partitions). Therefore $\mathcal{A}_{\mathcal{M}}(k) = 0$, which is not monic and has
  degree $0 \ne |E|$ whenever $E \ne \emptyset$.
- **Lean counterexample & amended statements**:
  - `Papers.arxiv_2505_02822.arboricityPoly_loopyOn_two` (`ArboricityPoly.lean`) proves on
    `M := Matroid.loopyOn Set.univ : Matroid (Fin 2)` that `arboricityPoly M = 0`,
    `¬ (arboricityPoly M).Monic`, and `(arboricityPoly M).natDegree ≠ M.E.ncard`.
  - Under `[M.Loopless]`, `monic_arboricityPoly_of_loopless` and
    `natDegree_arboricityPoly_of_loopless` (`ArboricityPoly.lean`) establish monicity and exact
    degree `M.E.ncard`.

### 4. Section 4.2 (`sec:condel`, lines 638–639): swapped $k = 3$ values for $C_4 - e$ and $C_4 / e$

- **Source text**: Immediately after explaining in prose that $C_4 - e$ is a $3$-edge path with
  $3^3 = 27$ covers and $C_4 / e \cong C_3$ has $3^3 - 3 = 24$ covers (lines 635–636), the
  displayed equations on lines 638–639 print $\mathcal{A}_{(C_4 - e)}(3) = 24$ and
  $\mathcal{A}_{(C_4 / e)}(3) = 27$.
- **Note**: The two numerical values on lines 638–639 are transposed: deleting an edge from
  $C_4$ gives a forest on $3$ edges with $27$ independent $3$-covers, and contracting an edge gives
  $C_3$ with $24$ independent $3$-covers.
- **Lean counterexample & amended statements**:
  - `Papers.arxiv_2505_02822.arboricityPoly_cycleGraph_four_errata_witness` (`Examples.lean`)
    proves `(arboricityPoly M(C_4 - e)).eval 3 = 27 ≠ 24` and
    `(arboricityPoly M(C_4 / e)).eval 3 = 24 ≠ 27`.
  - `arboricityPoly_cycleGraph_four_eval_three` and `arboricityCount_cycleGraph_four_eval_three`
    (`Examples.lean`) prove the exact values `78`, `27`, and `24` at both polynomial and counting
    levels.

### 5. Section 4.2 (`sec:condel`, lines 646, 650): $k^n$ misprint for $\mathcal{A}_{M(C_n - e)}(k)$

- **Source text**: Line 646 writes $\mathcal{A}_{(C_n - e)}(k) = k^n$, and line 650 writes
  *"For $k \neq 2$, $(k^n - k) \neq k^n \pm (k^{n-1} - k)$."*
- **Note**: Deleting one edge from $C_n$ ($n \ge 3$) yields an acyclic graph on $n - 1$ edges,
  whose cycle matroid is free on $n - 1$ elements, so $\mathcal{A}_{M(C_n - e)}(k) = k^{n - 1}$
  rather than $k^n$. With the corrected polynomial $k^{n - 1}$, the pointwise non-equality
  $(k^n - k) \neq k^{n-1} \pm (k^{n-1} - k)$ holds for all integers $k \ge 1$ with $k \neq 2$ (at
  $k = 2$, $2^n - 2 = 2^{n-1} + (2^{n-1} - 2)$, matching the exclusion $k \neq 2$; at $k = 0$ all
  terms vanish, outside the paper's convention $k \ge 1$).
- **Lean counterexample & amended statements**:
  - `Papers.arxiv_2505_02822.arboricityPoly_cycleGraph_deleteEdges_ne_pow` (`Examples.lean`)
    proves for every `n ≥ 3` and edge `e` of `C_n` that
    `arboricityPoly M(C_n - e) ≠ Polynomial.X ^ n`, and `(arboricityPoly M(C_n - e)).eval k ≠ k ^ n`
    for all integers `k ≠ 0, 1` (in particular every `k ≥ 2`).
  - `arboricityPoly_cycleGraph_deleteEdges` (`Examples.lean`) proves
    `arboricityPoly M(C_n - e) = Polynomial.X ^ (n - 1)`.
  - `arboricityPoly_cycleGraph_eval_ne_add_or_sub` (`Examples.lean`) proves the corrected
    pointwise non-equality for all integers `k ≥ 1` with `k ≠ 2`, while
    `arboricityPoly_cycleGraph_eval_two_add_eq` witnesses the equality at `k = 2`.

## Source & Attribution

- **Title**: *The Arboricity Polynomial*
- **Author(s)**: Felix Breuer, Caroline J Klivans
- **Copyright**: Copyright © 2025 Felix Breuer, Caroline J Klivans (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02822 (`arXiv:2505.02822v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**:
  - **Section 2 (Arboricity, independent covers, and Nash–Williams/Edmonds)**: Formalized in full for simple graphs (`SimpleGraph`), multigraphs (`Graph`), and matroids (`Matroid`), including graphical-to-matroid equivalence bridges (`a(M(G)) = a(G)`), the Nash–Williams/Edmonds rank-ceiling min-max formula, the counting function `arboricityCount`, isomorphism invariance, and free/acyclic examples. Survey remarks citing external literature on star arboricity and the linear arboricity conjecture are background commentary rather than paper claims.
  - **Section 3 (Scheduling problems, braid arrangement, and `NCQSym`)**: Formalized combinatorially, geometrically via the real braid arrangement `HyperplaneArrangement.braidArrangement n`, graphical arrangements, and graphical zonotopes, and algebraically via the ordered-set-partition standardization map $\Delta(a)$ and monomial noncommutative quasisymmetric functions $\mathcal{M}_\Phi$ in `TauCeti.WordSeries` / `FreeAlgebra`, yielding the $f$-basis polynomiality theorem `schedulingPoly`. As noted in the preprint (*"We will not give a full treatment here and refer the reader to [Bergeron–Zabrocki]"*), the review prose summarizing Ehrhart theory and the full Hopf-algebraic structure of $\mathrm{NCQSym}$ from Breuer–Klivans (2016) is scoped to the combinatorial/braid-arrangement $f$-basis theorem (`schedulingPoly`) and $\mathbf{1}^k$ monomial specialization, while polyhedral geometry of matroid base polytopes is formalized directly in Section 4.3.
  - **Section 4 (The arboricity polynomial, examples, deletion–contraction, and non-valuativity)**: Formalized in full (`arboricitySchedule`, `arboricityPoly M ∈ ℤ[X]`, degree bound, direct-sum multiplicativity $\mathcal{A}_{M \oplus N} = \mathcal{A}_M \mathcal{A}_N$, basic properties with explicit nonempty/loopless hypotheses and boundary counterexamples, $M(C_n)$ formula and Stirling/`NCQSym` expansions, deletion/contraction failure on $C_3$, $C_4$, and general $C_n$, uniform matroids $U_{2,3}, U_{2,4}, U_{2,5}$ and non-graphicness of $U_{2,4}, U_{2,5}$, and the octahedron `Matroid.basePolytope` subdivision establishing non-valuativity at both counting and `ℤ[X]` polynomial levels).
  - **External figure files**: Four external figure files referenced in `Arborarxiv.tex` (`arborexample.eps`, `picschedule2.pdf`, `zonotope.pdf`, `Valuationboth.eps`) are not included in the source archive; the cycle-of-arboricity-2 illustration in Section 2 is witnessed by `SimpleGraph.cycleGraph 3`, and the braid-cone and octahedron subdivisions of Sections 3 and 4.3 are formalized directly from the paper's explicit definitions and inequalities.
- **Discrepancies**: Five statement discrepancies discovered during formalization are documented with Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Structure & Section Mapping

Umbrella module: [`Papers/arxiv_2505_02822.lean`](Papers/arxiv_2505_02822/) (`Papers.arxiv_2505_02822`).

| Module | Source section(s) | Key declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2505_02822/Defs.lean) | Sec. 2 | `IsGraphIndepCover`, `IsMultigraphIndepCover`, `IsIndepCover`, `graphArboricity`, `matroidArboricity`, `matroidArboricity_cycleMatroid_eq`, `matroidArboricity_eq_sup_ceil`, `arboricityCount`, `arboricityCount_freeOn`, `arboricityCount_cycleMatroid_of_isAcyclic`, `graphArboricity_cycleGraph_three` |
| [`Scheduling.lean`](Papers/arxiv_2505_02822/Scheduling.lean) | Sec. 3 (`\label{sec:schedule}`, Ex. 3.2, Ex. 3.4, Thm. `\ref{fbasis}`) | `SchedulingProblem`, `SchedulingProblem.eval`, `SchedulingProblem.evalFin`, `SchedulingProblem.evalFace`, `SchedulingProblem.evalFace_iff_evalSurj`, `braidConeFourOneTwoThree`, `exFiveSchedule`, `coloringSchedule`, `graphicalArrangement`, `graphicalZonotope`, `eval_coloringSchedule_tfae`, `fCoeff`, `schedulingPoly`, `eval_schedulingPoly_natCast`, `natDegree_schedulingPoly_le` |
| [`NCQSym.lean`](Papers/arxiv_2505_02822/NCQSym.lean) | Sec. 3 (`\label{sec:schedule}`, Eq. `\ref{eqn:fbasis}`) | `orderedSetPartition`, `hasOrderedPartition`, `hasOrderedPartition_iff_const_and_lt`, `hasOrderedPartition_iff_orderedSetPartition_eq`, `ncMonomialSeries`, `ncMonomialTrunc`, `evalOnes`, `evalOnes_ncMonomialTrunc`, `schedulingCount_eq_sum_evalOnes_ncMonomialTrunc` |
| [`ArboricityPoly.lean`](Papers/arxiv_2505_02822/ArboricityPoly.lean) | Sec. 4 (`\label{sec:main}`, Eq. `eq:Arbor`, Thm. `thm:apoly`, Prop. `aprop`, direct sum) | `arboricitySchedule`, `arboricityCount_eq_schedulingCount`, `arboricityPoly`, `eval_arboricityPoly_natCast`, `map_arboricityPoly_eq_schedulingPoly`, `factorial_dvd_fCoeff_arboricitySchedule`, `arboricityPoly_sum`, `X_dvd_arboricityPoly`, `arboricityPoly_eval_one_eq_one_iff`, `monic_arboricityPoly_of_loopless`, `natDegree_arboricityPoly_of_loopless`, `arboricityPoly_emptyOn_zero`, `arboricityPoly_loopyOn_two` |
| [`Examples.lean`](Papers/arxiv_2505_02822/Examples.lean) | Sec. 2 (Ex. 2.5–2.7), Sec. 4.1 (`prop:cycles`), Sec. 4.2 (`sec:condel`) | `arboricityPoly_cycleMatroid_of_isAcyclic`, `stirling_descPochhammer_Icc_two`, `arboricityCount_cycleGraph_three_fCoeff`, `arboricityPoly_cycleGraph`, `arboricityPoly_cycleGraph_deleteEdges`, `arboricityPoly_cycleGraph_contractEdges`, `arboricityPoly_cycleGraph_three`, `arboricityPoly_cycleGraph_four_eval_three`, `arboricityPoly_cycleGraph_ne_linearComb`, `arboricityPoly_cycleGraph_eval_ne_add_or_sub`, `arboricityPoly_unif_two_three`, `arboricityPoly_unif_two_four`, `arboricityPoly_unif_two_five`, `unif_two_three_isIso_cycleGraph_three`, `not_isGraphic_unif_two_four`, `not_isGraphic_unif_two_five` |
| [`Subdivision.lean`](Papers/arxiv_2505_02822/Subdivision.lean) | Sec. 4.3 (`\label{value}`, matroid polytope subdivision) | `pyramidGraph1`, `matroidM1`, `matroidM2`, `middleGraph`, `matroidMPrime`, `matroidM1_isIso_matroidM2`, `matroidMPrime_isIso_unif_sum`, `matroidMPrime_isIso_oneSum_banana`, `basePolytope_matroidM1_eq`, `basePolytope_matroidM2_eq`, `basePolytope_matroidMPrime_eq`, `basePolytope_unif_two_four_eq_union`, `basePolytope_matroidM1_inter_matroidM2`, `indicator_basePolytope_subdivision` |
| [`NonValuative.lean`](Papers/arxiv_2505_02822/NonValuative.lean) | Sec. 4.3 (`\label{value}`, counting & polynomial non-valuativity) | `arboricityCount_unif_two_four`, `arboricityCount_matroidMPrime`, `arboricityCount_matroidM1`, `arboricityCount_matroidM2`, `arboricityCount_not_valuative`, `arboricityPoly_unif_one_two`, `arboricityPoly_matroidMPrime`, `arboricityPoly_matroidM1`, `arboricityPoly_matroidM2`, `arboricityPoly_not_valuative`, `arboricityPoly_not_valuative_two_mul` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2505_02822'
lake exe axioms --module 'Papers.arxiv_2505_02822'
```
