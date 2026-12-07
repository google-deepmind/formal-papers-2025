# Sensitivity and Hamming graphs (`arXiv:2505.08951`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sara Asensio, Yuval Filmus, Ignacio García-Marco, and Kolja Knauer,
*Sensitivity and Hamming graphs* (`arXiv:2505.08951v1`, *Journal of Graph Theory*, 2026), proving
every compiled definition, construction, lemma, proposition, observation, and theorem of Sections
1–4 unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with zero external megatheorem axioms or open-conjecture hypotheses.

Two minor boundary and integer-rounding discrepancies in `main2.tex` (`arXiv:2505.08951v1`)
— the $d \ge n$ branch of Theorem 1.1 and the density range and integer rounding of
Observation 3.1 — are documented below in `## Formalization Notes` together with compiling
counterexamples under standard Lean axioms and exact repaired theorems. Section 5 discusses open
asymptotic gaps between the upper and lower bounds established in Sections 3–4 and contains no
theorem statements.

## Source & Attribution

- **Title**: *Sensitivity and Hamming graphs*
- **Author(s)**: Sara Asensio, Yuval Filmus, Ignacio García-Marco, Kolja Knauer
- **Copyright**: Copyright © 2026 Sara Asensio, Yuval Filmus, Ignacio García-Marco, Kolja Knauer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.08951v1 (`arXiv:2505.08951v1`, submitted 2026-03-30); DOI: https://doi.org/10.1002/jgt.70034
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2505_08951/Defs.lean) | Graph sensitivity $\sigma(G)$, $\sigma(Q_n) = \lceil \sqrt{n} \rceil$, `HammingPartition`, maximum degree $\Delta(\Pi)$, imbalance $\iota(\Pi)$, and coordinate-block summation lifts |
| [`Partitions.lean`](Papers/arxiv_2505_08951/Partitions.lean) | Exact $\sigma(H(n, m))$, degree-$1$ partition construction, Figure 1 ($H(3, 4)$) verification, complete-graph partitions, lifting lemma, Theorem 1.1 (`thm_imbalancedPartitions`), and $d \ge n$ rounding counterexamples |
| [`LargeSubgraphs.lean`](Papers/arxiv_2505_08951/LargeSubgraphs.lean) | Lifted low-degree subgraphs, repaired density-degree upper bound (`obs_ub`) and counterexamples, $K_m$-fiber supersaturation (`prop_lb`), Potechin–Tsang bound (`obs_potechin_tsang`), and Rodemich domination bound (`obs_rodemich`, `obs_rodemich_one`) |
| [`SensitivityDegree.lean`](Papers/arxiv_2505_08951/SensitivityDegree.lean) | Cartesian-grid polynomial representation, uniqueness/minimality, Hamming sensitivity on $A^n \to B$, general real-grid & $m$-ary Sensitivity Theorems (`thm_sensitivityConjecture`, `thm_mArySensitivityConjecture`), and lifted square-tribes sharpness (`prop_ub`) |

The formalization reuses upstream declarations from `Mathlib`, `Cslib`, `CslibFrontier`, and
`PaperLib`:

- `Mathlib.Combinatorics.Nullstellensatz`: Alon's Combinatorial Nullstellensatz for Cartesian-grid vanishing and uniqueness.
- `Cslib.Computability.QueryComplexity.Measures` and `CslibFrontier` (`BooleanAnalysis.{Hypercube,MultilinearExtension}`, `Computability.QueryComplexity.{Degree,Huang}`, `Combinatorics.SimpleGraph.{DominatingSet,IndepNum}`): Boolean sensitivity, multilinear extension, polynomial degree, Huang's hypercube induced-subgraph bound (`Cslib.BitString.exists_mem_sqrt_card_le_card_update_mem`) and Sensitivity Theorem (`Cslib.QueryComplexity.degree_le_sensitivity_sq`), graph dominating sets (`SimpleGraph.IsDominatingSet`), and independence-number isomorphism invariance (`SimpleGraph.Iso.indepNum_eq`).
- `PaperLib.Combinatorics.SimpleGraph.HammingGraph`: uniform and generalized Hamming graphs (`SimpleGraph.uniformHammingGraph`, `SimpleGraph.hammingGraph`, `SimpleGraph.piHammingGraph`) and hypercube/complete-graph isomorphisms.
- `PaperLib.Combinatorics.SimpleGraph.Domination.Hamming`: domination number (`PaperLib.SimpleGraph.dominationNumber`), independence numbers $\alpha(H(n, m)) = m^{n-1}$ and $\alpha(Q_n) = 2^{n-1}$, and Rodemich's (1970) rook-domain domination bound (`PaperLib.SimpleGraph.maxDegree_induce_uniformHammingGraph_eq_of_sub_max_lt_card`).
- `PaperLib.Combinatorics.SimpleGraph.CayleyInducedSubgraph`: the Potechin–Tsang (2020) abelian Cayley induced-subgraph bound (`PaperLib.SimpleGraph.sqrt_le_maxDegree_induce_uniformHammingGraph_of_half_lt`).
- `PaperLib.RingTheory.MvPolynomial.GridInterpolation`: multivariate Cartesian Lagrange interpolation (`PaperLib.MvPolynomial.gridInterpPoly`), uniqueness, total-degree minimality, uniform-grid support extraction, and two-point Boolean subcube multilinear reduction.
- `PaperLib.Combinatorics.BooleanFunction.Tribes`: multilinear extension uniqueness and degree bridge, exact polynomial degree and sensitivity of general disjoint-block and uniform tribes functions (`PaperLib.BooleanFunction.blockTribes`), and the Chung–Füredi–Graham–Seymour (1988) balanced tribes construction.

## Source-to-Lean Correspondence

| Source Reference (`main2.tex`) | Lean Declaration(s) in `Papers.arxiv_2505_08951` | Notes |
| :--- | :--- | :--- |
| Section 1: $\sigma(G)$, $\sigma(Q_n) = \lceil \sqrt{n} \rceil$ (`main2.tex:67`) | `graphSensitivity`, `graphSensitivity_hypercubeGraph` | Combines Huang's bound with the CFGS parity-twisted tribes subgraph |
| Section 1: $\sigma(H(n, m))$ (`main2.tex:72-76`) | `graphSensitivity_uniformHammingGraph` | $\lceil \sqrt{n} \rceil$ for $m = 2$, $1$ for $m \ge 3$ |
| Section 1: $\Pi, \Delta(\Pi), \iota(\Pi)$ (`main2.tex:80-82`) | `HammingPartition`, `HammingPartition.maxDegree`, `HammingPartition.imbalance`, `HammingPartition.graphSensitivity_le_maxDegree_of_imbalance_pos` | Includes $m$-coloring equivalence `equivColoring` and global ceiling `imbalance_le_two_mul_pred_mul_pow` |
| Theorem 1.1 (restated in Section 2; `main2.tex:86-90, 348-354`) | `thm_imbalancedPartitions`, `thm_imbalancedPartitions_even`, `thm_imbalancedPartitions_odd`, `thm_imbalancedPartitions_of_ge`, `thm_imbalancedPartitions_of_ge_exact` | Sharp $d \ge n$ branch + exact divisibility corollary; see `## Formalization Notes` |
| Theorem 1.2 (restated in Section 4; `main2.tex:109-111, 572-608`) | `gridDegree_le_pred_card_mul_sq_gridSensitivity`, `thm_sensitivityConjecture`, `thm_mArySensitivityConjecture` | Quadratic bound for all finite $A, B \subseteq \mathbb{R}$, radical bound for $\lvert A \rvert \ge 2$, and $m$-ary specialization for $m \ge 2$ |
| Proposition 2.1 (`main2.tex:127-178`) | `firstConstructionColor`, `firstConstructionPartition`, `prop_firstConstruction`, `prop_firstConstruction_even`, `prop_firstConstruction_odd` | Exact part cardinalities and exact imbalance proved |
| Figure 1 (`main2.tex:143-145, 182-186`) | `firstConstruction_three_four_witness` | Exact $H(3, 4)$ check (parts of sizes $16, 17, 16, 15$, $\Delta = 1$, $\iota = 2$) |
| Lemma 2.2 (`main2.tex:304-314`) | `completePartition`, `lm_complete`, `lm_complete_top` | Stated both on `HammingPartition 1 m` and on `(⊤ : SimpleGraph (Fin m))` |
| Lemma 2.3 (`main2.tex:320-333`) | `hammingLiftMap`, `liftPartition`, `lm_lifting`, `imbalance_liftPartition` | Coordinate-block summation surjection $\sigma : H(n, m) \to H(n', m)$ |
| Section 3 lifted subgraphs (`main2.tex:380-382, 391`) | `exists_liftSubgraph_card_and_maxDegree_le`, `exists_induce_uniformHammingGraph_of_lt`, `exists_induce_uniformHammingGraph_of_ge` | Cardinality and maximum degree for both $1 \le d < n$ and $n \le d \le (m - 1) n$ |
| Observation 3.1 (`main2.tex:383-387`) | `obs_ub`, `obs_ub_exact_pow` | Sharp bound with $\varepsilon \le \frac{m - 1}{m}$ and $\lceil n / \lfloor \log_m(1/\varepsilon) \rfloor \rceil$; see `## Formalization Notes` |
| Proposition 3.2 (`main2.tex:434-459`) | `prop_lb` | Supersaturation double-counting over $K_m$-fibers |
| Observation 3.3 (Potechin–Tsang, `main2.tex:465-467`) | `obs_potechin_tsang` | Abelian Cayley induced-subgraph lower bound for all $m \ge 3$ and $n \in \mathbb{N}$ |
| Observation 3.4 (Rodemich, `main2.tex:470-472`) | `obs_rodemich`, `obs_rodemich_one` | Full-degree threshold for $n \ge 2$ plus division-free $n = 1$ companion ($\gamma(K_m) = 1$) |
| Section 4 Definitions 4.1–4.2 (`main2.tex:546-568`) | `RepresentsOnGrid`, `gridPoly`, `gridDegree`, `gridLocalSensitivity`, `gridSensitivity` | Includes uniqueness (`existsUnique_poly_degreeOf_le_representsOnGrid`), total-degree minimality, and graph-distance bridges |
| Proposition 4.3 (`main2.tex:614-628`) | `liftedSquareTribes`, `gridDegree_liftedSquareTribes`, `gridSensitivity_liftedSquareTribes`, `exists_gridFunction_deg_and_sensitivity_eq`, `prop_ub`, `prop_ub_of_nonempty` | Sharpness $\deg(F) = (\lvert A \rvert - 1) s^2$, $s(F) = (\lvert A \rvert - 1) s$, plus ternary witness `ternary_four_sensitivity_degree_witness` |

## Formalization Notes

1. **Theorem 1.1 (restated in Section 2; `main2.tex:86-90, 348-354`, `arXiv:2505.08951v1`):**
   In the $d \ge n$ branch, lifting Lemma 2.2 (which gives imbalance
   $2 \lfloor \frac{k m}{k + 1} \rfloor$ for $k = \min(m - 1, \lfloor d / n \rfloor)$) from
   $n' = 1$ to $n$ yields imbalance $2 m^{n - 1} \lfloor \frac{k m}{k + 1} \rfloor$. The printed
   display $2 m^n \frac{\lfloor d / n \rfloor}{\lfloor d / n \rfloor + 1}$ drops the inner integer
   floor and omits clamping $\lfloor d / n \rfloor$ at $m - 1$ (since every $m$-part partition of
   $H(n, m)$ satisfies $\iota(\Pi) \le 2 (m - 1) m^{n - 1}$, proved in
   `Papers.arxiv_2505_08951.HammingPartition.imbalance_le_two_mul_pred_mul_pow`). At
   $(m, n, d) = (3, 1, 1)$ (where $n \le d < (m - 1) n$) and $(m, n, d) = (3, 1, 3)$ (where
   $d \ge m n$), the unrounded printed bound is disproved under standard Lean axioms by
   `Papers.arxiv_2505_08951.not_exists_hammingPartition_printed_ge_three_one_one` and
   `Papers.arxiv_2505_08951.not_exists_hammingPartition_printed_ge_three_one_three`. The sharp
   lifted formula is proved in `Papers.arxiv_2505_08951.thm_imbalancedPartitions` and
   `Papers.arxiv_2505_08951.thm_imbalancedPartitions_of_ge`, and the literal printed expression
   is proved whenever $(\lfloor d / n \rfloor + 1) \mid m$ and $d < m n$ in
   `Papers.arxiv_2505_08951.thm_imbalancedPartitions_of_ge_exact`.

2. **Observation 3.1 (`main2.tex:383-387`, `arXiv:2505.08951v1`):**
   A vertex subset of $H(n, m)$ of size at least $(\frac{1}{m} + \varepsilon) m^n$ exists only when
   $\varepsilon \le \frac{m - 1}{m}$ (refuted for $(m, n, \varepsilon) = (3, 1, 1)$ by
   `Papers.arxiv_2505_08951.not_exists_induce_uniformHammingGraph_density_three_one_one`), and in
   the discrete substitution $m^{n - 1} + m^{\lfloor (d - 1) n / d \rfloor} \ge (\frac{1}{m} +
   \varepsilon) m^n$ for $0 < \varepsilon < \frac{1}{m}$ the unrounded upper bound
   $\frac{n}{\log_m(1 / \varepsilon)}$ requires integer rounding to
   $\lceil n / \lfloor \log_m(1 / \varepsilon) \rfloor \rceil$ (refuted at
   $(m, n, \varepsilon) = (3, 1, \frac{1}{4})$ and $(m, n, \varepsilon) = (3, 2, \frac{1}{6})$
   under standard Lean axioms by
   `Papers.arxiv_2505_08951.not_exists_induce_uniformHammingGraph_printed_ub_three_one_quarter`
   and
   `Papers.arxiv_2505_08951.not_exists_induce_uniformHammingGraph_printed_ub_three_two_sixth`).
   The sharp statement for all $m \ge 3$, $n \ge 1$, and $0 < \varepsilon \le \frac{m - 1}{m}$ is
   proved in `Papers.arxiv_2505_08951.obs_ub` (with joint non-vacuity witness
   `Papers.arxiv_2505_08951.largeSubgraphs_two_three_witness`), and the literal unrounded formula
   for exact negative powers $\varepsilon = m^{-k}$ with $k \mid n$ is proved in
   `Papers.arxiv_2505_08951.obs_ub_exact_pow`.
