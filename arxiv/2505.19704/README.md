# Existence Results for Tzitzéica Equation via Topological Degree Method on Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Kaizhe Chen and Heng Zhang**, *"Existence results for Tzitzéica equation
via topological degree method on graphs"* (`arXiv:2505.19704v1`).

## Formalization Notes

All numbered definitions, lemmas (Lemmas 1–8), and main theorems (Theorems 1–3) of Kaizhe Chen and
Heng Zhang, *"Existence results for Tzitzéica equation via topological degree method on graphs"*
(`arXiv:2505.19704v1`), hold as stated and are formalized without modification. We record one
minor typographical discrepancy in a prose remark in Section 1.

### 1. Prose Nonexistence Remark Following Theorem 1 (`main.tex`, line 234, `arXiv:2505.19704v1`)

- **Source location**: Section 1, `main.tex`, line 234 (second
  sentence of the paragraph immediately following Theorem 1 in
  `arXiv:2505.19704v1`):
  > *"From the process of proving Lemma 4, we have that if $\max_V h_2(x) > 0$,
  > then the Tzitzéica equation has no solutions."*
- **Note**: In Theorem 1 (line 229) and Lemma 4 (lines 350–355), the
  assumption under which integrating $-\Delta u + h_1(x) e^{Au} + h_2(x) e^{-Bu} = 0$ against $\mu$
  yields a strictly positive left-hand side is $\min_V h_2(x) > 0$ (more generally,
  $\min_V h_2(x) \ge 0$, i.e., $h_2(x) \ge 0$ for all $x \in V$). Writing $\max_V h_2(x) > 0$ in
  line 234 permits sign-changing potentials $h_2$ for which solutions do exist on connected finite
  graphs.
- **Counterexample on genuine carriers**: On the connected two-vertex complete graph
  $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`) with unit symmetric edge weight $w_{01} = w_{10} = 1$, unit
  vertex measure $\mu \equiv 1$, parameters $A = B = 1 > 0$, positive potential
  $h_1 = (\tfrac{1}{2}, 1) > 0$, and sign-changing potential
  $h_2 = (\tfrac{1}{2}, -e(1 + e))$, all standing assumptions hold and $\max_V h_2 = \tfrac{1}{2} > 0$,
  yet $u = (0, 1)$ satisfies $-\Delta u + h_1 e^{Au} + h_2 e^{-Bu} = 0$ at both vertices:
  - at $x = 0$: $-(1 - 0) + \tfrac{1}{2} e^0 + \tfrac{1}{2} e^0 = -1 + 1 = 0$;
  - at $x = 1$: $-(0 - 1) + 1 \cdot e^1 - e(1 + e) e^{-1} = 1 + e - (1 + e) = 0$.
  This is formalized in `Papers.arxiv_2505_19704.exists_tzitzeicaMap_eq_zero_with_vertexSup_pos_fin_two`
  (`Papers/arxiv-2505.19704/DegreeResults.lean`).
- **Formalized statement**: Replacing $\max_V h_2(x) > 0$ by $\min_V h_2(x) > 0$ (or the sharp
  condition $\min_V h_2(x) \ge 0$) restores nonexistence of solutions via the integration argument
  of Lemma 4, formalized in `Papers.arxiv_2505_19704.not_exists_tzitzeicaMap_eq_zero_of_vertexInf_pos` and
  `Papers.arxiv_2505_19704.not_exists_tzitzeicaMap_eq_zero_of_vertexInf_nonneg`
  (`Papers/arxiv-2505.19704/DegreeResults.lean`).

## Source & Attribution

- **Title**: *Existence results for Tzitzéica equation via topological degree method on graphs*
- **Authors**: Kaizhe Chen and Heng Zhang
- **Source**: [https://arxiv.org/abs/2505.19704](https://arxiv.org/abs/2505.19704) (formalized version: `arXiv:2505.19704v1`, dated 2025-05-26)
- **Public-Domain Dedication / License**: Dedicated to the public domain by the authors via the [CC0 1.0 Universal (CC0 1.0) Public Domain Dedication](https://creativecommons.org/publicdomain/zero/1.0/) ([full legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Section 4 (Disclaimer of Warranties and Limitation of Liability) of the [CC0 1.0 legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Adaptation Notice**: The Lean 4 formalization modules under `Papers/arxiv-2505.19704/` (and `Papers/arxiv-2505.19704.lean`) together with this `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2505.19704v1`.
- **Non-Endorsement**: Neither the authors of `arXiv:2505.19704v1` nor arXiv endorse this formalization or any modifications herein.

## Scope & Verification Status

Every compiled definition, lemma, and theorem of `arXiv:2505.19704v1` is formalized unconditionally
in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`
declarations, zero external megatheorems, and zero conditional conjecture hypotheses.

The formalization builds directly on:
- Finite connected simple graphs `SimpleGraph V` equipped with positive symmetric edge weights
  `SimpleGraph.IsPosEdgeWeight w`, positive vertex measures $\mu : V \to (0, +\infty)$, the
  discrete weighted Laplacian `SimpleGraph.weightedLaplacian`, and Bakry–Émery $\Gamma$-calculus
  `SimpleGraph.gammaBilin` / `SimpleGraph.gamma`;
- Euclidean Brouwer degree `TauCeti.brouwerDegree` on bounded open subsets of finite-dimensional
  real normed spaces (via singular local homology), Chang's singular-homology critical groups
  `TauCeti.criticalGroup` / `TauCeti.criticalLocalGroup`, and Amann's isolated-local-minimum
  gradient degree theorem (`PaperLib.Analysis.BrouwerDegree`);
- Smooth Banach Palais–Smale compactness `TauCeti.IsPalaisSmale` (`PaperLib.Analysis.Variational.Ekeland`).

## Mathematical Summary & Module Mapping

Let $G = (V, E)$ be a finite connected simple graph with positive symmetric edge weights $w_{xy}$
and positive vertex measure $\mu : V \to (0, +\infty)$, let $A, B > 0$, and let $h_1, h_2 : V \to \mathbb{R}$
with $h_1 > 0$. On the finite-dimensional Banach space $L^\infty(V) = (V \to \mathbb{R})$ with
supremum norm $\|u\|_\infty = \max_{x \in V} |u(x)|$, define:

$$\mathcal{F}_{h_1, h_2}(u)(x) = -\Delta u(x) + h_1(x) e^{A u(x)} + h_2(x) e^{-B u(x)},$$

$$\mathcal{G}_{h_1, h_2}(u)(x) = -\Delta u(x) + h_1(x) e^{A u(x)}(e^{A u(x)} - 1) + h_2(x) e^{-B u(x)}(e^{-B u(x)} - 1).$$

| Paper Section (`arXiv:2505.19704v1`) | Source Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Setup) & Section 2 (Elliptic Estimate) | Definitions of $\Delta u$, $\Gamma(u, v)$, $\lvert \nabla u \rvert$, $\int_V u\,d\mu$, $\overline{u}$, $\mathrm{Vol}(G)$, $\mathcal{F}_{h_1, h_2}$, $\mathcal{G}_{h_1, h_2}$; Lemma 1 (`ellestimate`) | `Papers/arxiv-2505.19704/GraphCalculus.lean` | `Papers.arxiv_2505_19704.gradNorm`, `Papers.arxiv_2505_19704.muIntegral`, `Papers.arxiv_2505_19704.graphVol`, `Papers.arxiv_2505_19704.muAverage`, `Papers.arxiv_2505_19704.tzitzeicaMap`, `Papers.arxiv_2505_19704.genTzitzeicaMap`, `Papers.arxiv_2505_19704.det_negWeightedLaplacianCLM_add_smul_id_pos`, `Papers.arxiv_2505_19704.exists_oscillation_le_norm_weightedLaplacian` |
| Sections 1–2 (Tzitzéica Degree & Existence) | Definition of $\mathbf{d}_{h_1, h_2}$; Lemma 2 (`priori1`), Lemma 3 (`thm1part1`), Lemma 4 (`thm1part2`), Theorem 1 (`deg:T1`), Kronecker existence & nonexistence corollaries | `Papers/arxiv-2505.19704/DegreeResults.lean` | `Papers.arxiv_2505_19704.tzitzeicaDegree`, `Papers.arxiv_2505_19704.exists_abs_le_of_tzitzeicaMap_eq_zero`, `Papers.arxiv_2505_19704.tzitzeicaDegree_eq_one_of_neg`, `Papers.arxiv_2505_19704.tzitzeicaDegree_eq_zero_of_pos`, `Papers.arxiv_2505_19704.tzitzeicaDegree_cases`, `Papers.arxiv_2505_19704.exists_tzitzeicaMap_eq_zero_of_vertexSup_neg`, `Papers.arxiv_2505_19704.not_exists_tzitzeicaMap_eq_zero_of_vertexInf_pos` |
| Section 3 (Generalized Tzitzéica Degree) | Definition of $\mathbf{\tilde{d}}_{h_1, h_2}$; Lemma 5 (`priori3`), Lemma 6 (`priori2`), Lemma 7 (`pri:defor:T2`), Theorem 2 (`deg:T2`) | `Papers/arxiv-2505.19704/DegreeResults.lean` | `Papers.arxiv_2505_19704.genTzitzeicaDegree`, `Papers.arxiv_2505_19704.exists_abs_le_of_genTzitzeicaDeform_eq_zero`, `Papers.arxiv_2505_19704.exists_abs_le_of_genTzitzeicaMap_eq_zero`, `Papers.arxiv_2505_19704.genTzitzeicaDegree_eq_zero` |
| Section 4 (Variational Method & Palais–Smale) | Energy functional $J$ (`energyfunc`), $C^2$ regularity, $DJ = \mathcal{G}_{h_1, h_2}$, Lemma 8 (variational existence via ordered box minimization), Palais–Smale condition | `Papers/arxiv-2505.19704/Variational.lean` | `Papers.arxiv_2505_19704.genTzitzeicaEnergy`, `Papers.arxiv_2505_19704.muBilin`, `Papers.arxiv_2505_19704.fderiv_genTzitzeicaEnergy_apply`, `Papers.arxiv_2505_19704.exists_isLocalMin_genTzitzeicaEnergy`, `Papers.arxiv_2505_19704.exists_genTzitzeicaMap_eq_zero`, `Papers.arxiv_2505_19704.isPalaisSmale_genTzitzeicaEnergy` |
| Section 4 (Critical Groups & Multiplicity) | Singular-homology critical groups $\mathsf{C}_q(J, \tilde{u})$ (`group`, `cri`), isolated-local-minimum degree identity, Theorem 3 (`multisolutions`), multi-vertex benchmarks | `Papers/arxiv-2505.19704/Multiplicity.lean` | `Papers.arxiv_2505_19704.genTzitzeicaEnergyCriticalLocalGroupCongrIso`, `Papers.arxiv_2505_19704.genTzitzeicaEnergyCriticalGroupZeroLinearEquiv`, `Papers.arxiv_2505_19704.genTzitzeicaEnergy_isZero_criticalGroup_succ`, `Papers.arxiv_2505_19704.genTzitzeicaDegree_eq_one_of_unique_isLocalMin`, `Papers.arxiv_2505_19704.exists_two_solutions_genTzitzeica` |

See `## Formalization Notes` for a formalization note on the prose nonexistence remark
following Theorem 1 on line 234 of `main.tex`.
