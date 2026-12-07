# Random Walk on Hyperbolic Groups and Proper Powers (`arXiv:2508.05438v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Mikael de la Salle, *Random walk on hyperbolic groups and proper powers* (`arXiv:2508.05438v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

Source: Mikael de la Salle, *Random walk on hyperbolic groups and proper powers*, `arXiv:2508.05438v1` (`RW_hyperbolic.tex`, submitted 2025-08-07, updated 2025-08-08).

### 1. Edge case $n = 1$ in Lemma 2.1

- **Location**: Section 2, Lemma 2.1 (lines 258–263 of `RW_hyperbolic.tex`).
- **Stated claim**: For $K, k \ge 2$, there exist a polynomial $P$ and a constant $C$ such that for every $h_1, \dots, h_k \in \Gamma$ satisfying $|h_1| + \dots + |h_k| \le |h_1 \dots h_k| + K$,
  $$
  \mathbf{P}(g_n = h_1 \dots h_k) \le P(n) \sum_{n_1 + \dots + n_k = n + \lfloor C \log n \rfloor} \prod_{i=1}^k \mathbf{P}(g_{n_i} = h_i).
  $$
- **Issue**: As stated without an explicit $n \ge 2$ restriction (or a positive floor such as $\log(\max(n, 2))$), the inequality fails at $n = 1$ because $\log 1 = 0$, which forces $n + \lfloor C \log n \rfloor = 1$ independently of $C$. In the proof, $a_0 = \lfloor K/2 + \delta (\log n + 1) \rfloor \ge 1$ is strictly positive even at $n = 1$, so $2 a_0 \ge 2$ cannot be bounded above by $\lfloor C \log 1 \rfloor = 0$ for any real constant $C$.
- **Counterexample** (`Papers.arxiv_2508_05438.counterexample_lem_geodesic1_at_one` in `Papers/arxiv_2508_05438/Discussion.lean`): Take the rank-2 free group $\Gamma = F_2$ with the lazy uniform symmetric step measure $\mu = \frac{1}{2}\delta_1 + \frac{1}{2}\mu_{\mathrm{unif}}$ (which satisfies all standing assumptions of the paper), $K = 2$, $k = 2$, $h_1 = a$, and $h_2 = a^{-1}$ where $a$ is a free generator. Then $|h_1| + |h_2| = 2 \le 0 + 2 = |h_1 h_2| + 2$ and $\mathbf{P}(g_1 = h_1 h_2) = \mathbf{P}(g_1 = 1) = \frac{1}{2} > 0$, whereas every composition $(n_1, n_2)$ of $1 + \lfloor C \log 1 \rfloor = 1$ has $n_1 = 0$ or $n_2 = 0$, forcing $\mathbf{P}(g_{n_1} = a)\mathbf{P}(g_{n_2} = a^{-1}) = 0$ and making the right-hand side vanish identically for every polynomial $P$ and every constant $C \in \mathbb{R}$.
- **Formalization**: Both of the following formulations hold and are proved unconditionally in `Papers/arxiv_2508_05438/WalkSplicingMulti.lean`:
  1. For all $n \in \mathbb{N}$, replacing $\log n$ with $\log(\max(n, 2))$ (`walkLaw_real_mulRandomWalk_finProd_le`).
  2. For all $n \ge 2$, keeping the literal shift $n + \lfloor C \log n \rfloor$ (`walkLaw_real_mulRandomWalk_finProd_le_ge_two`).

  This edge case does not affect the proofs of Lemma 2.4 or Theorem 0.1, where $n = 0$ and $n = 1$ are absorbed into the constant term of the bounding polynomial.

## Source & Attribution

- **Title**: *Random walk on hyperbolic groups and proper powers*
- **Author(s)**: Mikael de la Salle
- **Copyright**: Copyright © 2025 Mikael de la Salle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.05438v1 (`arXiv:2508.05438v1`, submitted 2025-08-07, updated 2025-08-08); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All definitions, propositions, lemmas, theorems, equations, and Section 3 mathematical remarks in `RW_hyperbolic.tex` (`arXiv:2508.05438v1`, submitted 2025-08-07, updated 2025-08-08) are formalized inside `namespace Papers.arxiv_2508_05438` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Canonical carriers**: word-hyperbolic groups (`TauCeti.IsWordHyperbolicGroup`), finite symmetric generating sets and Cayley word length (`Group.IsFiniteSymmGenSet`, `Group.cayleyWordLength`, `SimpleGraph.mulCayley`), proper powers (`Group.IsProperPower`), conjugacy classes (`ConjClasses`), symmetric finitely supported probability measures and Markov convolution operators (`MonoidAlgebra.IsSymmetricProb`, `MonoidAlgebra.markovAlgHom`), product-measure random walks (`Group.mulRandomWalk`, `Measure.infinitePi`), and Følner amenability (`TauCeti.HasFoelnerSets`).
- **Cited background proved unconditionally**: Bridson–Haefliger Theorem III.H.1.13 (local-to-global geodesic stability in Gromov-hyperbolic spaces) and Bridson–Haefliger Proposition III.$\Gamma$.3.15 (linear growth of conjugacy-class lengths of powers via acylindricity and stable translation length) are proved directly under standard Lean axioms.
- **Non-vacuity witness**: `nondegenerate_hyperbolic_walk_witness` verifies that all hypotheses of Theorem 0.1 hold jointly on the rank-2 free group `FreeGroup (Fin 2)` equipped with the lazy uniform symmetric walk `lazyUniformFreeWalk2`, with strict spectral gap $0 < \rho < 1$.
- **Note**: Lemma 2.1 has a minor edge-case failure at $n = 1$ (where $\log 1 = 0$); see `## Formalization Notes` for the compiling counterexample `counterexample_lem_geodesic1_at_one` and the adjusted formulations (`walkLaw_real_mulRandomWalk_finProd_le` for all $n$ with $\max(n, 2)$, and `walkLaw_real_mulRandomWalk_finProd_le_ge_two` with literal $\log n$ for $n \ge 2$).

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| [`HyperbolicFacts.lean`](Papers/arxiv_2508_05438/HyperbolicFacts.lean) | §1 Prop. 1.1, Lemma 1.2, BH III.H.1.13 | `IsHyperbolicConst`, `exists_isHyperbolicConst_ge_two`, `dist_add_dist_add_dist_le_of_gromovProduct`, `IsLocalGeodesic`, `localGeodesic_dist_to_geodesic_le`, `geodesic_dist_to_localGeodesic_le` |
| [`WalkProbability.lean`](Papers/arxiv_2508_05438/WalkProbability.lean) | §0 Eq. `(0.1)`, Kesten's theorem | `stepMeasure`, `walkLaw`, `coeff_pow_eq_inner_markovAlgHom`, `walkLaw_real_mulRandomWalk_eq_le`, `tendsto_returnProb_rpow`, `finWordProd`, `coeff_pow_eq_sum_fin` |
| [`EdgeChainGeodesics.lean`](Papers/arxiv_2508_05438/EdgeChainGeodesics.lean) | §2 Cayley geodesic setup | `exists_edgeChainCurve`, `exists_edgeChain_geodesicSegment`, `exists_point_on_geodesic_dist_source_le_of_gromovProduct_gt`, `exists_word_geodesicSegment` |
| [`WalkSplicing.lean`](Papers/arxiv_2508_05438/WalkSplicing.lean) | §2 Lemma 2.1 ($k = 2$) | `compositionsFin`, `walkLaw_real_mulRandomWalk_mul_le` |
| [`WalkSplicingMulti.lean`](Papers/arxiv_2508_05438/WalkSplicingMulti.lean) | §2 Lemma 2.1 (general $k$) | `walkLaw_real_mulRandomWalk_finProd_le`, `walkLaw_real_mulRandomWalk_finProd_le_ge_two` |
| [`ConjugacyLengths.lean`](Papers/arxiv_2508_05438/ConjugacyLengths.lean) | §2 Lemma 2.2 | `conjLength`, `exists_conjPiece_subset_le_card` |
| [`PowerConjugacyLengths.lean`](Papers/arxiv_2508_05438/PowerConjugacyLengths.lean) | §2 Eq. `(2.1)`, Lemma 2.3, BH III.$\Gamma$.3.15 | `cayleyWordLength_pow_bounds_of_minimal`, `exists_conj_pow_decomp_le`, `conjLength_pow_dichotomy_of_isHyperbolic`, `exists_card_small_conjClass_pows_le` |
| [`MainTheorem.lean`](Papers/arxiv_2508_05438/MainTheorem.lean) | §2 Lemma 2.4, Eq. `(2.2)`, §0 Theorem 0.1, Abstract | `sum_conjClass_mul_eq_jointProb`, `walkLaw_real_mulRandomWalk_mem_conjClass_le`, `walkLaw_real_mulRandomWalk_isProperPower_le`, `tendsto_walkLaw_real_mulRandomWalk_isProperPower_rpow` |
| [`Discussion.lean`](Papers/arxiv_2508_05438/Discussion.lean) | §3.1–3.2 remarks, non-vacuity witness, formalization note | `walkLaw_real_mulRandomWalk_isProperPower_le_of_aperiodic`, `walkLaw_real_mulRandomWalk_isProperPower_le_of_hasFoelnerSets`, `amenable_nonHyperbolic_witness`, `isProperPower_of_isOfFinOrder`, `tendsto_walkLaw_real_mulRandomWalk_isProperPower_rpow_eq_one_of_torsion_by_amenable`, `nondegenerate_hyperbolic_walk_witness`, `counterexample_lem_geodesic1_at_one` |

## Theorem Correspondence

| Paper Reference (`RW_hyperbolic.tex`) | Lean Declaration (`Papers.arxiv_2508_05438`) |
| --- | --- |
| Eq. `(0.1)` | `coeff_pow_eq_inner_markovAlgHom`, `walkLaw_real_mulRandomWalk_eq_le` |
| Kesten's theorem (unnumbered, §0) | `tendsto_returnProb_rpow` |
| Theorem 0.1 | `walkLaw_real_mulRandomWalk_isProperPower_le` |
| Abstract exponential-rate corollary | `tendsto_walkLaw_real_mulRandomWalk_isProperPower_rpow` |
| Proposition 1.1 | `IsHyperbolicConst`, `exists_isHyperbolicConst_ge_two` |
| Lemma 1.2 | `dist_add_dist_add_dist_le_of_gromovProduct` |
| Lemma 2.1 | `walkLaw_real_mulRandomWalk_finProd_le`, `walkLaw_real_mulRandomWalk_finProd_le_ge_two` |
| Lemma 2.2 | `exists_conjPiece_subset_le_card` |
| Eq. `(2.1)` | `cayleyWordLength_pow_bounds_of_minimal` |
| Lemma 2.3 | `exists_conj_pow_decomp_le` |
| Lemma 2.4 | `walkLaw_real_mulRandomWalk_mem_conjClass_le` |
| Eq. `(2.2)` | `sum_conjClass_mul_eq_jointProb` |
| §3.1 Aperiodic extension ($\exists m\text{ odd},\ \mu^{*m}(e) > 0$) | `walkLaw_real_mulRandomWalk_isProperPower_le_of_aperiodic` |
| §3.2 Amenable groups ($\rho = 1$) & non-hyperbolic witness ($\mathbb{Z}^2$) | `walkLaw_real_mulRandomWalk_isProperPower_le_of_hasFoelnerSets`, `amenable_nonHyperbolic_witness` |
| §3.2 Torsion elements are proper powers & torsion-by-amenable limit | `isProperPower_of_isOfFinOrder`, `tendsto_walkLaw_real_mulRandomWalk_isProperPower_rpow_eq_one_of_torsion_by_amenable` |
