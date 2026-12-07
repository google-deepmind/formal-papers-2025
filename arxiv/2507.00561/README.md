# Stochastic Graphon Games with Interventions (`arXiv:2507.00561`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eyal Neuman and Sturmius Tuschmann, *Stochastic Graphon Games with
Interventions* (`arXiv:2507.00561`).

## Source & Attribution

- **Title**: *Stochastic Graphon Games with Interventions*
- **Author(s)**: Eyal Neuman, Sturmius Tuschmann
- **Copyright**: Copyright © 2025 Eyal Neuman, Sturmius Tuschmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.00561 (`arXiv:2507.00561v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all sound definitions, assumptions, lemmas, propositions, theorems, and
corollaries of *Stochastic Graphon Games with Interventions* (`arXiv:2507.00561`) inside
`namespace Papers.arxiv_2507_00561`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (progressive $L^2([0, T] \times \Omega)$ stochastic action spaces,
`TauCeti.DenseGraphLimits.Graphon` and `SymmKernel`, cut norm, `PaperLib` Hilbert variational
inequalities, cosine similarity, and intrinsic Matrix Bernstein concentration).

**Important mathematical finding (Theorem 3.2 refutation):** Under all standing and local
hypotheses of Theorem 3.2 (`thm:intervention-existence`, `main_arxiv-2.tex:471-474`,
`arXiv:2507.00561`), both uniqueness and existence of an optimal graphon intervention are false.
This package commits zero-`sorry` standard-Lean-axioms disproofs of both conclusions on
`ActionSpace boolConstFiltration boolUniformMeasure 1` together with a standing-hypothesis
non-vacuity witness (see `## Formalization Notes` below). No
downstream result in the paper depends on Theorem 3.2: Theorem 3.4
(`thm:intervention-convergence`), Corollary 3.5 (`cor:intervention-convergence-sampled`), and
Remark 3.6 (`eq:int-convergence3`) assume the existence of an optimal graphon intervention
explicitly, and Section 4 constructs the unique optimal linear-quadratic intervention directly via
spectral decomposition.

## Formalization Notes

1. **Theorem 3.2 (`thm:intervention-existence`, `main_arxiv-2.tex:471-474`, `arXiv:2507.00561`) —
   failure of existence and uniqueness:**
   In Section 6 (`main_arxiv-2.tex:1185-1263`), Assumption 3.1 (`assum:U2`) guarantees that the
   simultaneous best-response operator $\boldsymbol{P}(\hat\theta, a) = (\boldsymbol{T}(a),
   \boldsymbol{B}(\theta + \hat\theta))$ is a contraction and therefore has a unique fixed point
   (formalized as `Papers.arxiv_2507_00561.lemma_C_z` and
   `Papers.arxiv_2507_00561.existsUnique_simultaneous_intervention_fixedPoint`). However, a
   fixed point of $\boldsymbol{P}$ is a simultaneous Nash-style best response rather than a
   Stackelberg optimal intervention for the bilevel welfare objective
   $\hat\theta \mapsto \int_0^1 U(a(\hat\theta)^x, (\boldsymbol{W} a(\hat\theta))^x,
   \theta^x + \hat\theta^x)\,dx$, because changing $\hat\theta$ shifts the equilibrium aggregate
   $z = \boldsymbol{W} a(\hat\theta)$ and `assum:U2` places no concavity or Lipschitz restriction
   on $z \mapsto U(a, z, \tilde\theta)$ beyond a uniform upper bound on $\mathcal{A}_M \times
   \mathcal{A}_M \times \mathcal{A}$. Taking
   $U(a, z, \tilde\theta) = -\tfrac{1}{2}\|a\|^2 + \tfrac{1}{2}\langle a, \tilde\theta\rangle -
   \tfrac{1}{2}\|\tilde\theta\|^2 + Q(z)$ with $Q(z) = 10\|z\|^2$ (for non-uniqueness) and
   $Q(z) = 10 \sum_{n=0}^\infty (1 - (n + 2)^{-1}) \langle z, e_n \rangle^2$ along an explicit
   dyadic orthonormal sequence $(e_n)$ in the infinite-dimensional progressive space
   `ActionSpace boolConstFiltration boolUniformMeasure 1` (for non-existence) satisfies every
   standing and local hypothesis of Theorem 3.2 (homogeneous closed bounded unit-ball action
   sets, constant-$1$ graphon, $C_B = 1$, and strict contraction inequality $1/2 < 1$, witnessed
   jointly by `Papers.arxiv_2507_00561.witness_thm_intervention_existence_hypotheses`) while
   disproving both uniqueness (`Papers.arxiv_2507_00561.disproof_thm_intervention_existence_uniqueness`)
   and existence (`Papers.arxiv_2507_00561.disproof_thm_intervention_existence_existence`). No
   downstream results in Sections 3–7 depend on Theorem 3.2 (every subsequent result is proved
   independently of Theorem 3.2).

2. **Theorem 2.9 (`thm:NE`, `main_arxiv-2.tex:307-313`, `arXiv:2507.00561`) — measurability of
   heterogeneous action sets:**
   For heterogeneous player action sets $(\mathcal{A}^x)_{x \in [0, 1]}$, Assumption 2.8
   (`assum:graphon`, `main_arxiv-2.tex:300-303`) specifies pointwise nonemptiness, closedness, and
   convexity but does not require measurability of $x \mapsto \mathcal{A}^x$. Using a
   non-Lebesgue-measurable Vitali set $V \subset [0, 1]$ with $\mathcal{A}^x = \{0\}$ for
   $x \in V$ and $\mathcal{A}^x = \mathcal{A}_1$ for $x \notin V$,
   `Papers.arxiv_2507_00561.counterexample_nonmeasurable_heterogeneous_actionSets` proves on
   every nontrivial real Hilbert space (in particular `ActionSpace`) that all stated hypotheses of
   Theorem 2.9 hold while no $L^2([0, 1]; H)$ Nash equilibrium exists. We prove the homogeneous
   case with zero extra hypotheses (`Papers.arxiv_2507_00561.thm_ne_homogeneous`) and the
   heterogeneous case under the sharp measurability condition on the pointwise best-response map
   (`Papers.arxiv_2507_00561.thm_ne_of_bestRespMeasurable`,
   `Papers.arxiv_2507_00561.thm_ne`, with heterogeneous witness
   `Papers.arxiv_2507_00561.witness_thm_ne_heterogeneous`).

3. **Lemma 5.5 (`lemma:avella`, `eq:rho(N)`, `main_arxiv-2.tex:1057-1066`, `arXiv:2507.00561`) —
   finite-sample domain of the weighted radicand:**
   In the weighted operator-norm bound $\rho(N) = 2\sqrt{(L^2 - K^2) d_N^2 + K d_N}$, when
   $K \ge 1$ and $2 K d_N > 1$ the literal radicand $(L^2 - K^2) d_N^2 + K d_N$ can be strictly
   negative even for $N e^{-N/5} < \delta < e^{-1}$.
   `Papers.arxiv_2507_00561.counterexample_literal_lemma_avella_weighted` proves this on the
   two-block graphon $W = \mathbf{1}_{[0, 1/2)^2}$ ($L = 0$, $K = 1$) at $N = 25$ and
   $\delta = 1/3$, where the radicand is negative while the operator-norm error is strictly
   positive for every sample. Under the sharp finite-sample condition $2 K d_N(\delta) \le 1$
   (which holds automatically for all sufficiently large $N$), `lemma_avella_weighted`,
   `lemma_avella`, and `thm_convergence_sampled` all hold.

4. **Lemma 6.2, Theorem 3.4, Corollary 3.5, and Remark 3.6 (`lemma:U-Lipschitz`,
   `thm:intervention-convergence`, `cor:intervention-convergence-sampled`, `eq:int-convergence3`,
   `main_arxiv-2.tex:500-541, 1266-1271`, `arXiv:2507.00561`) — domain of joint Lipschitz
   continuity:**
   `Papers.arxiv_2507_00561.not_assumptionU_and_isJointlyLipschitzUtility` proves that global
   strong concavity in $a$ (`AssumptionU`) and global joint Lipschitz continuity on
   $H \times H \times H$ (`IsJointlyLipschitzUtility`) are mutually incompatible on every
   nontrivial real inner product space (quadratic decay contradicts linear growth as
   $\|a\| \to \infty$). Because admissible actions lie in $\mathcal{A}_M$ from Assumption 2.13
   (`assum:Ax`) and equilibrium aggregates lie in $\mathcal{A}_M$ (dense graphs) or
   $\mathcal{A}_{2M}$ (sparse rescaled graphs with high probability), restricting joint Lipschitz
   continuity to $\mathcal{A}_M \times \mathcal{A}_M \times H$ (`IsJointlyLipschitzUtilityOn M`)
   or $\mathcal{A}_M \times \mathcal{A}_{2M} \times H$ (`IsJointlyLipschitzUtilityOnBalls M (2*M)`)
   is the sharp repair that is jointly satisfiable with `AssumptionU` (witnessed by
   `witness_thm_intervention_convergence`, `witness_cor_intervention_convergence_sampled`, and
   `witness_cor_intervention_convergence_sampled_sparse`). Lemma 6.2 itself does not assume
   `AssumptionU`, so both the domain-restricted (`lemma_U_lipschitz_on`,
   `lemma_U_lipschitz_on_balls`) and literal global (`lemma_U_lipschitz`) forms are proved, while
   Theorem 3.4, Corollary 3.5, and Remark 3.6 are formalized on the non-vacuous domain-restricted
   hypotheses (`thm_intervention_convergence`, `cor_intervention_convergence_sampled`,
   `cor_intervention_convergence_sampled_sparse`,
   `cor_intervention_convergence_sampled_heterogeneity`, and
   `cor_intervention_convergence_sampled_sparse_heterogeneity`).

5. **Assumptions 4.1 and 4.7 (`assum:spectral-radius`, `assum:spectral-radius-graphon`,
   `main_arxiv-2.tex:585-587, 703-705`, `arXiv:2507.00561`) — spectral condition for strategic
   substitutes ($\beta < 0$):**
   The text states $\beta \lambda_1(G^N) < N$ and $\beta \lambda_1(\boldsymbol{W}) < 1$ in terms
   of only the largest eigenvalue $\lambda_1$. When $\beta < 0$, symmetric adjacency matrices and
   graphons can have negative eigenvalues $\lambda < 0$ satisfying $\beta \lambda \ge N$ (resp.
   $\beta \lambda \ge 1$) even while $\beta \lambda_1 < N$ (resp. $\beta \lambda_1 < 1$), making
   $I - (\beta / N) G^N$ or $I - \beta \boldsymbol{W}$ singular. This is demonstrated by
   `Papers.arxiv_2507_00561.counterexample_literal_assum_spectral_radius_network` and
   `Papers.arxiv_2507_00561.counterexample_literal_assum_spectral_radius_graphon` (both on the
   two-node bipartite matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and its two-block step
   graphon with $\beta = -2$). The sharp repair requires $\beta \lambda < N$ for every eigenvalue
   $\lambda$ of $G^N$ (`AssumptionSpectralRadiusNetwork`) and $\beta \lambda < 1$ for every
   $\lambda \in \sigma(\boldsymbol{W})$ (`AssumptionSpectralRadiusGraphon`), which reduces to
   $\beta \lambda_1 < N$ (resp. $1$) for $\beta \ge 0$ and $\beta \lambda_{\min} < N$ (resp. $1$)
   for $\beta < 0$.

6. **Theorem 4.11 and Corollary 4.13 (`thm:LQ-graphon`, `corollary:similarity-ratio-graphon`,
   `main_arxiv-2.tex:793-820`, `arXiv:2507.00561`) — attainment of maximum spectral amplification
   for strategic substitutes ($\beta < 0$, $w > 0$):**
   For a compact self-adjoint graphon operator with infinitely many strictly positive eigenvalues
   accumulating at $0 \in \sigma(\boldsymbol{W})$ and $\ker \boldsymbol{W} = \{0\}$ (such as
   $W(x, y) = \min(x, y)$, `minGraphon`), when $\beta < 0$ and $w = \tilde w + 1/2 > 0$, the
   maximum weighted amplification $w \alpha_\lambda$ is approached as $\lambda \to 0^+$ without
   being attained at any eigenvalue. As a result, the budget function remains bounded above as
   $\mu \downarrow w \alpha_0$, and for budgets exceeding that supremum neither a shadow-price
   multiplier $\mu$ nor an optimal intervention exists. This is proved in
   `Papers.arxiv_2507_00561.counterexample_literal_thm_lq_graphon_unattained` (on `minGraphon`
   with $\beta = -1$, $P_{\mathrm{ext}} = 0$, $\tilde w = 0$, $C_B = 2$). The sharp repair
   `HasAttainedMaxAmplification` is used in `thm_lq_graphon` and
   `corollary_similarity_ratio_graphon`, and holds automatically whenever $\beta \ge 0$ or
   $\tilde w < -1/2$ (formalized unconditionally without `HasAttainedMaxAmplification` in
   `thm_lq_graphon_of_nonneg_beta`, `thm_lq_graphon_of_neg_w`,
   `corollary_similarity_ratio_graphon_of_nonneg_beta`, and
   `corollary_similarity_ratio_graphon_of_neg_w`).

7. **Proposition 4.14 (ii) (`prop:convergence-graphon`, `main_arxiv-2.tex:823-829`,
   `arXiv:2507.00561`) — sign of $\tilde w + 1/2$ in the large-budget limit:**
   The large-budget limit $C_B \to \infty$ requires $\tilde w > -1/2$ ($w > 0$), because when
   $\tilde w < -1/2$ the second clause of Assumption 4.8 (`assum:property-graphon`) demands
   $C_B < \|\theta\|_{\mathcal{A}^\infty}^2$; for all $C_B \ge \|\theta\|_{\mathcal{A}^\infty}^2$,
   the unique optimal intervention is the trivial cancellation $\bar\theta = -\theta$, whose
   alignment $|\rho(\bar\theta, e_{\lambda_1, 1})| < 1$ stays strictly below $1$. This is proved
   in `Papers.arxiv_2507_00561.counterexample_prop_convergence_graphon_large_budget_neg_w`. We
   prove the large-budget limits under the sharp condition $\tilde w > -1/2$
   (`prop_convergence_graphon_large_budget_complements`,
   `prop_convergence_graphon_large_budget_substitutes`), and the small-budget limit
   (`prop_convergence_graphon_small_budget`) for all $\tilde w \ne -1/2$ without
   `HasAttainedMaxAmplification`.

8. **Proposition 4.16 (`prop:convergence-rate-graphon`, `main_arxiv-2.tex:855-861`,
   `arXiv:2507.00561`) — cosine similarity argument in the alignment rate:**
   The statement in `main_arxiv-2.tex:858-859` writes
   $\rho(\|\bar\theta\|_{\mathcal{A}}, c^\pm e_{\lambda, 1}) > \sqrt{1 - \delta}$ with an inner
   norm $\|\cdot\|_{\mathcal{A}}$ on $\bar\theta$ (which is both type-mismatched with the
   process-valued simple intervention $c^\pm e_{\lambda, 1}$ and false even when compared to
   $e_{\lambda, 1}$ in $L^2([0, 1]; \mathbb{R})$). For the two-block bipartite step graphon with
   $\beta = -1 < 0$ and $\delta = 1/2$, the bottom eigenfunction $e_{\lambda_s, 1}$ has constant
   modulus $|e_{\lambda_s, 1}| \equiv 1$ orthogonal to $e_{\lambda_s, 1}$, so the pointwise norm
   $x \mapsto \|\bar\theta^x\|_{\mathcal{A}}$ approaches a constant and has cosine similarity with
   $e_{\lambda_s, 1}$ strictly below $\sqrt{1 - \delta}$
   (`Papers.arxiv_2507_00561.counterexample_literal_prop_convergence_rate_norm_cosine`). The
   repaired Hilbert-space cosine similarity $\rho(\bar\theta, c^\pm e_{\lambda, 1})$ in
   `ActionProfileSpace` satisfies the stated $\sqrt{1 - \delta}$ bound in
   `prop_convergence_rate_graphon_complements` and `prop_convergence_rate_graphon_substitutes`.

## Module Structure and Paper Mapping

| Module | Paper Items Formalized |
| --- | --- |
| `CoreProg.lean` | Progressive measurable space $\mathcal{P}$ on $[0, T] \times \Omega$, measurability characterization, and time-product measure |
| `CoreKernelOp.lean` | Hilbert–Schmidt symmetric kernel integral operators on $L^2([0, 1]; \mathbb{R})$ and $L^2([0, 1]; H)$, compactness, self-adjointness, largest eigenvalue $\lambda_1(\boldsymbol{W})$ |
| `CoreGame.lean` | Uniform partition cells, step profiles, network/graphon Nash equilibrium definitions (Definitions 2.1, 2.4, 2.5: `def:Nash-finite-player`, `def:action-profile`, `def:Nash-infinite-player`), and network/graphon welfare |
| `Defs.lean` | Standing assumptions (Assumptions 2.7, 2.8, 2.10, 2.13, 2.19, 3.1: `assum:U`, `assum:graphon`, `assum:network`, `assum:Ax`, `assum:Lipschitz-graphon`, `assum:U2`), intervention problems, approximate network interventions (`eq:approx-intervention`), and LQ definitions |
| `Defs_Sampling.lean` | Random weighted `(P1)` and simple `(P2)` graphon sampling (Definition 2.16: `def:sampling`) and sparse density decay condition |
| `Prelims.lean` | Shared inner-product/norm identities, LQ utility strong concavity/Gâteaux derivative, and non-vacuity witnesses for standing assumptions |
| `Defs_LQ.lean` | Network spectral decomposition, graphon eigenspaces/multiplicities/mode projections, simple graphon interventions (Definition 4.15), and cosine similarity ratio (Definitions 4.4, 4.10) |
| `CutOperatorNorm.lean` | Lemma 5.4 (`lemma:relation-cut-op`: $\|W\|_\Box \le \|\boldsymbol{W}\|_{\mathrm{op}} \le \sqrt{8 \|W\|_\Box}$) and step-graphon operator/eigenvalue identities |
| `SamplingConcentration.lean` | Order-statistic uniform deviation bounds and intrinsic Matrix Bernstein concentration for sampled simple graphs |
| `UnderlyingGameExamples.lean` | Example 2.2 (`example:U`, `eq:Xi-Zi`, `eq:Xi-Zi-resolved`): running-cost and Volterra linear-quadratic state-elimination utility functionals |
| `UnderlyingGame.lean` | Proposition 2.6 (`prop:correspondence`), Lemma 5.1 (`lemma:VI`), Lemma 5.2 (`lemma:B_theta`), Theorem 2.9 (`thm:NE` + counterexample + heterogeneous witness), Corollary 2.11 (`cor:NE-network`), Proposition 5.3 (`prop:continuity`), Theorem 2.14 (`thm:convergence`) |
| `SampledAvella.lean` | Lemma 5.5 (`lemma:avella`, `eq:rho(N)`, `eq:rho'(N)`) and finite-sample literal-bound counterexample (`counterexample_literal_lemma_avella_weighted`) |
| `SampledConvergence.lean` | Lemma 5.6 (`lemma:aux-eigenvalues`), Theorem 2.20 (`thm:convergence-sampled`), and non-constant sparse non-vacuity witness (`witness_thm_convergence_sampled`) |
| `InterventionsCore.lean` | Lemma 6.1 (`lemma:C_z`), simultaneous best-response fixed point (`eq:P`–`eq:prod-norm`), Lemma 6.2 (`lemma:U-Lipschitz` + incompatibility proof `not_assumptionU_and_isJointlyLipschitzUtility`) |
| `InterventionsDisproof.lean` | Refutation of Theorem 3.2 (`thm:intervention-existence`: uniqueness, existence, and non-vacuity witness on `ActionSpace boolConstFiltration boolUniformMeasure 1`) |
| `InterventionsConvergence.lean` | Theorem 3.4 (`thm:intervention-convergence`) + nontrivial coupled non-vacuity witness |
| `InterventionsSampled.lean` | Corollary 3.5 (`cor:intervention-convergence-sampled`) and sparse Remark 3.6 (`eq:int-convergence3`) with uniform-in-$\delta$ rate constants |
| `InterventionsSampledRemark.lean` | Sampled-heterogeneity extensions of Remark 3.6 / Remark 2.21 (`rem:sampling-option`) and dense/sparse non-vacuity witnesses |
| `LQNetwork.lean` | Theorem 4.5 (`thm:LQ`), Remark 4.3 (`rem:property`), literal spectral counterexample, and non-vacuity witness |
| `LQGraphon.lean` | Theorem 4.11 (`thm:LQ-graphon`), Remark 4.9 (`rem:property-graphon`), Corollary 4.13 (`corollary:similarity-ratio-graphon`), and non-vacuity witness |
| `LQGraphonCounterexamples.lean` | Unconditional $\beta \ge 0$ and $\tilde w < -1/2$ corollaries of Theorem 4.11 / Corollary 4.13 and unattained-amplification counterexample on $W(x, y) = \min(x, y)$ |
| `LQGraphonAsymptotics.lean` | Proposition 4.14 (`prop:convergence-graphon`, small-budget and large-budget limits), uniqueness of simple interventions, and $\tilde w < -1/2$ large-budget counterexample |
| `LQGraphonRates.lean` | Proposition 4.16 (`prop:convergence-rate-graphon`, quantitative welfare and alignment rates), literal spectral and pointwise-norm cosine counterexamples, and complements/substitutes witnesses |
