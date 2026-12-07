# The Densest SWAMP Problem (`arXiv:2506.12998`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **The Densest SWAMP problem: subhypergraphs with arbitrary monotonic partial edge rewards**, by Vedangi Bengali, Nikolaj Tatti, Iiro Kumpulainen, Florian Adriaens, and Nate Veldt (`arXiv:2506.12998`).

All definitions, algorithms, approximation theorems, exact ILP equivalence, complete polynomial-time / NP-hardness complexity dichotomy, and non-degenerate witnesses are formalized and kernel-verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2506_12998`.

## Source & Attribution

- **Title**: *The Densest SWAMP problem: subhypergraphs with arbitrary monotonic partial edge rewards*
- **Author(s)**: Vedangi Bengali, Nikolaj Tatti, Iiro Kumpulainen, Florian Adriaens, Nate Veldt
- **Copyright**: Copyright © 2025 Vedangi Bengali, Nikolaj Tatti, Iiro Kumpulainen, Florian Adriaens, Nate Veldt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.12998 (`arXiv:2506.12998v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2506_12998` | Root umbrella re-exporting all submodules |
| `Papers.arxiv_2506_12998.Defs` | `IsMonotoneReward`, `IsConvexReward`, `SwampHypergraph`, `FairPartition`, Theorem `thr:corner`, Section 4 ILP equivalence |
| `Papers.arxiv_2506_12998.Peeling` | Algorithm 1 (`algo:peeling`), Lemma `lem:intermed`, Theorem `thr:peel`, Theorem `thm:max_se` (`PeelZero`, `PeelMax`) |
| `Papers.arxiv_2506_12998.Projection` | Propositions `prop:hat` and `eq:propk`/`eq:propkapp` with tightness, `k!`-integrality scaling, projection approximation |
| `Papers.arxiv_2506_12998.Constrained` | Hypergraph contraction, Algorithm 2 (`algo:card`), Theorem `thr:card` (`CARD-SWAMP`), Theorem `thr:fair` (`FAIR-SWAMP`) |
| `Papers.arxiv_2506_12998.Complexity.Defs` | Binary Turing-machine encoding `SwampInstance`, `SwampDecision`, exact bridge to `SwampHypergraph.density` |
| `Papers.arxiv_2506_12998.Complexity.CornerPoly` | Polynomial-time decision procedure for corner rewards (`swampDecision_mem_P_of_corner`) |
| `Papers.arxiv_2506_12998.Complexity.ConvexNetwork` | Convex-reward min-cut flow network and Word-RAM-to-TM Edmonds–Karp polynomial-time verifier |
| `Papers.arxiv_2506_12998.Complexity.ConvexPoly` | Min-cut equivalence and Theorem `thr:poly` (`swampDecision_mem_P_of_convex`) |
| `Papers.arxiv_2506_12998.Complexity.CubicIndepSet` | `CubicGraphInstance`, `CubicIndependentSet`, and degree-padding gadget `padToCubic` |
| `Papers.arxiv_2506_12998.Complexity.CubicIndepSetReduction` | Polynomial-time reduction from `ThreeSATThree` proving `cubicIndependentSet_npHard` |
| `Papers.arxiv_2506_12998.Complexity.NPHardnessMath` | Lemmas `lem:frac`, `lem:opt`, `lem:f1` counterexample and sharp repair, and Appendix A parameter inequalities |
| `Papers.arxiv_2506_12998.Complexity.NPHardnessHypergraph` | Appendix A hypergraph construction `swampOfCubic`, Lemma `lem:enough`, and Lemma `lem:bound` |
| `Papers.arxiv_2506_12998.Complexity.NPHardnessProof` | Lemma `S ⊆ O`, Lemma `lem:ind`, and exact threshold equivalence `npHard_exact_equivalence` |
| `Papers.arxiv_2506_12998.Complexity.NPHardnessPolyTime` | Polynomial-time reduction `cubicToSwamp`, Theorem `prop:nphard` (`swampDecision_npHard`), and `swampDecision_dichotomy` |
| `Papers.arxiv_2506_12998.Witnesses` | Non-degenerate intended-domain joint-hypothesis witnesses for all headline theorems |

## Statement Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2506_12998` |
| :--- | :--- |
| Problem `pr:gdsh`, Eq. `eq:gdsh` (`main.tex:261–267`) | `SwampHypergraph`, `SwampHypergraph.score`, `SwampHypergraph.density`, `SwampHypergraph.IsOptimal`, `SwampHypergraph.IsApprox`, `SwampHypergraph.exists_isOptimal` |
| `CARD-SWAMP` & Problem `pr:fair` (`main.tex:274–285`) | `SwampHypergraph.IsCardFeasible`, `SwampHypergraph.IsCardApprox`, `FairPartition`, `SwampHypergraph.IsFairFeasible`, `SwampHypergraph.IsFairApprox` |
| Theorem `thr:poly` (`main.tex:292–295`) | `swampDecision_mem_P_of_convex` (proved unconditionally via `convexMinCutVal` and `minCut_lt_iff_mem_swampDecision`) |
| Theorem `thr:corner` (`main.tex:299–313`) | `SwampHypergraph.exists_singleton_isOptimal_of_corner`, `swampDecision_mem_P_of_corner` |
| Theorem (`main.tex:316–319`) / Theorem `prop:nphard` (`main.tex:700–704`) | `swampDecision_npHard`, `swampDecision_dichotomy`, `cubicIndependentSet_npHard`, `cubicToSwamp_mem_iff`, `computableInPolyTime_cubicToSwamp` |
| Section 4 ILP `eq:maxecc` (`main.tex:322–363`) | `SwampHypergraph.ILPFeasible`, `SwampHypergraph.ilpObj`, `SwampHypergraph.ilpObj_indicator_eq`, `SwampHypergraph.ilpObj_le_score_sub`, `SwampHypergraph.exists_density_gt_iff_exists_ilpObj_pos` |
| Algorithm `algo:peeling` (`main.tex:383–398`) | `SwampHypergraph.peelPriority`, `SwampHypergraph.peelingLoop`, `SwampHypergraph.peelingRun` |
| Theorem `thr:peel` (`main.tex:402–406`) | `SwampHypergraph.IsValidPeelBound`, `SwampHypergraph.peelingLoop_isApprox`, `SwampHypergraph.peelingRun_isApprox` |
| Lemma `lem:intermed` (`main.tex:409–429`) | `SwampHypergraph.density_le_marginal_of_isOptimal` |
| Theorem `thm:max_se` (`main.tex:454–488`) | `SwampHypergraph.peelZero`, `SwampHypergraph.peelMax`, `SwampHypergraph.isValidPeelBound_peelZero`, `SwampHypergraph.isValidPeelBound_peelMax`, `SwampHypergraph.peelZero_le_and_le_peelMax`, `SwampHypergraph.peelMax_eq_reward_of_convex`, `SwampHypergraph.peelZero_isApprox`, `SwampHypergraph.peelMax_isApprox` |
| Proposition `prop:hat` & tightness (`main.tex:497–510`) | `SwampHypergraph.maxRewardRatio`, `SwampHypergraph.density_le_and_le_mul_maxRewardRatio`, `prop_hat_tight` |
| Proposition `eq:propk` / `eq:propkapp`, tightness & `k!`-scaling (`main.tex:521–530, 978–1025`) | `lowerConvexHull`, `exists_convex_projection`, `convex_projection_tight`, `lowerConvexHull_factorial_int` |
| Theorem (`main.tex:527–529`) | `SwampHypergraph.projectConvex`, `SwampHypergraph.approx_of_projected_approx`, `SwampHypergraph.approx_of_projectConvex_approx` |
| Algorithm `algo:card` (`main.tex:543–562`) | `SwampHypergraph.contract`, `SwampHypergraph.score_contract`, `SwampHypergraph.cardSwampLoop`, `SwampHypergraph.cardSwampAlgo` |
| Theorem `thr:card` (`main.tex:566–569, 1029–1097`) | `SwampHypergraph.cardSwampAlgo_isCardApprox`, `SwampHypergraph.cardSwamp_peeling_isCardApprox` |
| Theorem `thr:fair` (`main.tex:573–578`) | `SwampHypergraph.fairSwampPad`, `SwampHypergraph.fairSwampPad_isFairApprox`, `SwampHypergraph.fairSwamp_peeling_isFairApprox` |
| Lemma `lem:frac` (`main.tex:748–769`) | `mediant_le_iff`, `linearFrac_le_iff` |
| Lemma `lem:opt` (`main.tex:771–799`) | `SwampHypergraph.sub_marginal_ge_density_of_isOptimal`, `SwampHypergraph.add_marginal_le_density_of_isOptimal` |
| Lemma `lem:enough` (`main.tex:801–821`) | `lem_enough` |
| Lemma `lem:bound` (`main.tex:823–842`) | `lem_bound` |
| Lemma `lem:f1` (`main.tex:844–865`) | `lem_f1_tightness_counterexample`, `score1Complete_le_repaired`, `score1Complete_eq_repaired_univ` (see Formalization Notes) |
| Lemma `S ⊆ O` (`main.tex:868–928`) | `subset_S_of_isOptimal` |
| Lemma `lem:ind` (`main.tex:930–946`) | `isIndep_projW_of_isOptimal`, `swampOfCubic_density_union_indep`, `npHard_exact_equivalence` |

## Formalization Notes

During formalization of Appendix A of `arXiv:2506.12998`, we identified and repaired a missing factor of `1 / i` in Lemma `lem:f1` (`main.tex:844–865`) and a companion inequality reversal in Eq. `eq:beta` (`main.tex:914–915`). All headline results—including Theorem `prop:nphard` and the full complexity dichotomy—hold unconditionally after this local repair:

1. **Missing `1 / i` factor in Lemma `lem:f1` (`main.tex:844–865`, `arXiv:2506.12998`)**: The source states that for nonempty `X ⊆ S` with `θ = r(i) - i r(1) > 0`,
   `f₁(X) ≤ |X| · r(1) · C(ℓ - 1, i - 1) + |X| · θ · C(|X| - 1, i - 1)`
   is *tight if `X = S`*. In fact, `∑_{e ∈ (S choose i), e ⊆ X} θ = θ · C(|X|, i) = (θ / i) · |X| · C(|X| - 1, i - 1)`, so at `X = S` the exact value is `f₁(S) = C(ℓ, i) r(i) = ℓ r(1) C(ℓ - 1, i - 1) + (θ / i) ℓ C(ℓ - 1, i - 1)`, which is strictly smaller than the stated RHS whenever `i ≥ 2` and `θ > 0`.
   - **Verified counterexample**: `Papers.arxiv_2506_12998.lem_f1_tightness_counterexample` exhibits `ℓ = 4`, `i = 2`, `r = (0, 0, 1)` (`θ = 1`), where `f₁(S) = 6 < 12`.
   - **Sharp repair**: `Papers.arxiv_2506_12998.score1Complete_le_repaired` and `score1Complete_eq_repaired_univ` prove the sharp bound with `θ / i`, matching `f₁(S)` with equality at `X = S`.

2. **Downstream parameter adjustment in Lemma `S ⊆ O` (`main.tex:711–717, 914–915`, `arXiv:2506.12998`)**:
   - Replacing `θ` by `θ / i` in `lem:f1` introduces a harmless factor of `1 / i` into the coefficient `θ β / (2 r(i))` (where `α = β i / (C(ℓ - 1, i - 1) r(i))`). Increasing the fixed construction constant `K` from `⌈4 R / η + 6 R / θ⌉` to `K = ⌈4 R / η + 6 i R / θ⌉` (still independent of the input graph) restores `R (3 + b) < θ β / (2 r(i))` (`NPHardParams.maxReward_mul_lt_theta_beta`).
   - Eq. `eq:beta` (`main.tex:914–915`) also uses the reversed comparison `r(1) ≥ r(i) / i` in bounding `b δ(i) > 3 r(1)`; using the actual choice of `i` (`r(i) / i > r(1)` and `r(i) / i < δ(i)`, proved in `NPHardParams.delta_i_gt_div`) yields `(b - 1) δ(i) > 3 r(1)` directly, keeping `subset_S_of_isOptimal` and Theorem `prop:nphard` completely intact.
   - Finally, `main.tex:717` writes `ℓ = k(m(j - 1) + k b n (i - 1))` with an extra factor of `k` relative to the disjoint vertex allocation `m k (j - 1) + n k b (i - 1)` used at `main.tex:731–733`; our `NPHardParams.ell n m = K (m (j - 1) + b n (i - 1))` matches `main.tex:731–733` exactly.
