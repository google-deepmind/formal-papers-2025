# Clarke Differentials and the Envelope Theorem in Dynamic Programming (`arXiv:2509.17103v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuhki Hosoya, *Clarke Differentials and the Envelope Theorem in Dynamic
Programming* (`sagara2.tex`, `arXiv:2509.17103v4`; published in
*Commun. Optim. Theory* 2027 (2027) 1, DOI `10.23952/cot.2027.1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorem axioms.

Every definition, lemma, proposition, theorem, corollary, and Ramsey–Cass–Koopmans (RCK)
economic application in `sagara2.tex` is formalized under standard Lean axioms, together with
public zero-`sorry` disproof theorems and sharp repaired statements for every source claim whose
unguarded formulation fails under its stated hypotheses (see `## Formalization Notes` below).

## Source & Attribution

- **Title**: *Clarke Differentials and the Envelope Theorem in Dynamic Programming*
- **Author(s)**: Yuhki Hosoya
- **Copyright**: Copyright © 2025 Yuhki Hosoya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.17103v4 (`arXiv:2509.17103v4`); DOI: https://doi.org/10.23952/cot.2027.1; Commun. Optim. Theory 2027 (2027) 1
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- **Nonsmooth and variational calculus foundations** (`Preliminaries.lean`, together with
  `PaperLib.Topology.Semicontinuity.BergeMaximum` and
  `PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity`): locally Lipschitz maps on
  metric and proper spaces, Clarke generalized directional derivatives and generalized gradients,
  weak-* compactness via Banach–Alaoglu, Clarke superdifferential coincidence, open-convex
  subdifferential coincidence (carrying the domain guard `x + v ∈ U` on totalized ambient functions
  `f : X → ℝ`, reducing to `convexSubdiffOn_univ` on `Set.univ`), the `x² sin(1/x)`
  strong-differentiability counterexample, the Gâteaux/Hadamard/Fréchet/strong differentiability
  hierarchy, continuous Gâteaux upgrades, and Clarke regularity for convex functions vs.
  superregularity and counterexample for concave functions (without requiring unused `CompleteSpace`
  hypotheses).
- **Deterministic reduced-form dynamic programming** (`Defs.lean`): `ℝ ∪ {-∞}`-valued rewards in
  `EReal`, feasible trajectories `Π(x)` (fixing `x_0 = x` as in (2) and `sagara2.tex:371`),
  infinite-horizon discounted utility, the Bellman equation, value function, policy correspondence,
  partial Clarke differentials `∂°_x w(x, y)`, and both directions of the principle of optimality.
- **Envelope theorems in dynamic programming** (`EnvelopeTheorem.lean`): open-domain Clarke
  envelope theorems (`clarke_envelope_weakStarClosure_convexHull`,
  `clarke_envelope_of_singleton_closure_policyCorr`), strong and Hadamard differentiability
  corollaries (`strongDeriv_and_hadamardDeriv_of_singleton_policyCorr`,
  `hadamardDeriv_mem_partialClarkeSubdiffX`), topological barrier criterion
  (`neighborhood_policy_subset_of_continuous_barrier`), Benveniste–Scheinkman `C¹` envelope theorem
  (`benveniste_scheinkman_envelope`), Mordukhovich–Sagara bounded continuous envelope theorems
  (`mordukhovich_sagara_envelope_hull`, `mordukhovich_sagara_envelope_singleton`), and multi-policy
  / missing-UHC counterexamples (without requiring unused `CompleteSpace` or `SeparableSpace`
  hypotheses).
- **Ramsey–Cass–Koopmans (RCK) models and applications** (`EconomicModels.lean`,
  `EconomicApplications.lean`, `GovernmentRCK.lean`): reduced-form RCK primitives, CRRA utility and
  its relative risk aversion ODE, Cobb–Douglas and AK technologies, Proposition 8 existence and
  value continuity, upper hemicontinuity of `G`, concavity and interior optimality under
  `u(0) = -∞` or Inada conditions, smooth concave Benveniste–Scheinkman and Clarke envelope
  theorems, nonsmooth concave Clarke envelope theorems (without Clarke regularity of `w`),
  non-convex RCK models with government expenditure rules `g(k)`, and end-to-end concrete
  witnesses.
- **Additional disproof witnesses and Section 3.1 identities** (`ErrataWitnesses.lean`):
  self-contained multi-policy Corollary 2 counterexample, boundary-closure Theorem
  3 hull and regularity counterexamples, Mordukhovich–Sagara and Hadamard envelope
  witnesses, RCK original vs. reduced-form trajectory equivalence, and CRRA relative risk aversion
  ODE uniqueness.

All paper-specific declarations are isolated inside `namespace Papers.arxiv_2509_17103` and
re-exported by `Papers/arxiv_2509_17103.lean`.

## Formalization Notes

All references below are to `sagara2.tex` (`arXiv:2509.17103v4`):

1. **Concave branch of Proposition 7 (`sagara2.tex:249-251`, Appendix A.7 `sagara2.tex:679-696`)**:
   Proposition 7 states that a locally Lipschitz convex or concave function `f : U → ℝ`
   on a nonempty open convex subset `U ⊆ X` of a Banach space is Clarke regular (`f°(x; v) = f'(x; v)`).
   While the convex branch holds (`isClarkeRegularAt_of_locallyLipschitzOn_convexOn`), when `f` is
   concave `-f` is convex and regular, which yields `f*(x; v) = -(-f)°(x; v) = f'(x; v)` (equality
   with the lower Clarke directional derivative; proved in `clarkeSuperDirDeriv_eq_rightDirDeriv_of_concaveOn`)
   rather than `f°(x; v) = f'(x; v)`. For `U = ℝ` and `f(x) = -|x|`, `f` is globally `1`-Lipschitz
   and concave, yet `f'(0; 1) = -1 ≠ 1 = f°(0; 1)` (`propx_concave_counterexample`).

2. **Multi-valued policy and boundary-closure hypotheses in Theorems 2 and 3 (`sagara2.tex:335-365`, `404-425`)**:
   - In the proof of Theorem 3 (`sagara2.tex:404-425`), `\bar{y} ∈ cl G(\bar{x})` is
     extracted as a subsequential limit of `y_n ∈ G(x_n + t_n v) ∩ Γ(x_n)` and therefore depends on
     the direction `v ∈ X`. When `G(\bar{x})` is not a singleton, different directions can select
     different maximizers, so `∂° V̄(\bar{x}) ⊆ ∂°_x w(\bar{x}, \bar{y})` can fail for every
     `\bar{y} ∈ cl G(\bar{x})` even when all hypotheses of Theorems 2 and 3
     hold (witnessed by `X = ℝ`, `W = ℝ`, `Γ(x) = [-1, 1]`, `δ = 1/2`, `w(x, y) = sin x * sin y`,
     `\bar{x} = 0`, `G(0) = {-1, 1}` in `thm2_thm3_multi_policy_counterexample`). In general,
     `∂° V̄(\bar{x})` lies in the weak-* closed convex hull of
     `⋃_{\bar{y} ∈ cl G(\bar{x})} ∂°_x w(\bar{x}, \bar{y})`
     (`clarke_envelope_weakStarClosure_convexHull`, `mordukhovich_sagara_envelope_hull`), which
     collapses to `∂°_x w(\bar{x}, \bar{y})` when `cl G(\bar{x}) = {\bar{y}}`
     (`clarke_envelope_of_singleton_closure_policyCorr`, `mordukhovich_sagara_envelope_singleton`).
   - Additionally, condition (iii) of Theorem 3 (`sagara2.tex:359`) assumes Clarke
     regularity of `w` only on `cl G(\bar{x}) ∩ W`, whereas line 416 invokes regularity at the
     subsequential limit `\bar{y} ∈ cl G(\bar{x})`. Even when `G(\bar{x}) ⊆ W` and `w` is globally
     Lipschitz and Clarke regular on `{ \bar{x} } × (cl G(\bar{x}) ∩ W)`, non-regularity at a
     boundary point `\bar{y} ∈ cl G(\bar{x}) \ W` can cause both Clarke regularity at `(x̄, ȳ)`
     (`thm3_boundary_closure_regularity_counterexample`) and both the single-policy and weak-*
     closed convex hull envelope inclusions to fail (`thm3_boundary_closure_envelope_counterexample`).
     Assuming `closure (G xBar) ⊆ W` (automatic whenever `G(x̄) = {ȳ}` is a singleton in `W`)
     ensures regularity at all limit points `\bar{y} ∈ cl G(\bar{x})`.

3. **Multi-valued policy and proof inequality direction in Corollary 2 (`sagara2.tex:443-466`)**:
   - The first sentence of Corollary 2 asserts strong and Hadamard differentiability of
     `V̄` at `\bar{x}` whenever `w_{\bar{y}}` is strongly differentiable at `\bar{x}` for the
     `\bar{y}` from Theorem 3. On the same `w(x, y) = sin x * sin y`, `Γ(x) = [-1, 1]`,
     `δ = 1/2` model at `\bar{x} = 0`, `w_{\bar{y}}` is smooth (hence strongly differentiable) for
     every `\bar{y} ∈ cl G(0)`, yet `V̄(x) = (sin 1)|sin x| + sin² 1` fails Gâteaux, Hadamard, and
     strong differentiability at `0` (`cor3_multi_policy_counterexample`). Under singleton closure
     `cl G(\bar{x}) = {\bar{y}}`, both strong and Hadamard differentiability hold
     (`strongDeriv_and_hadamardDeriv_of_singleton_policyCorr`).
   - In the second part of Corollary 2 (`sagara2.tex:455-458`), negating
     `V̄(\bar{x}) - V̄(\bar{x} + t_n v) ≤ w(\bar{x}, y) - w(\bar{x} + t_n v, y)` reverses the
     inequality direction; evaluating the Bellman inequality at `\bar{x} - t v` (`t ↓ 0`) avoids
     negation and proves `D_H V̄(\bar{x}) ∈ ∂°_x w(\bar{x}, y)` directly without requiring Clarke
     regularity of `w` (`hadamardDeriv_mem_partialClarkeSubdiffX`).

4. **Missing upper hemicontinuity hypothesis in Lemma 1 (`sagara2.tex:470-476`)**:
   Lemma 1 assumes only that `Γ : \bar{W} ⇉ \bar{W}` is nonempty-valued and
   compact-valued on `W`, while its proof (`sagara2.tex:475`) invokes Berge's Maximum Theorem to
   deduce upper hemicontinuity of `G`. Without upper hemicontinuity of `Γ` at `\bar{x}`, `G` can
   fail to be upper hemicontinuous and `G(x) ⊆ Γ(x')` can fail on every neighborhood of `\bar{x}`
   (`lem1_missing_uhc_counterexample` on `W = (-2, 2)`, `Γ(0) = [-1/2, 1/2]`, `Γ(x) = [-1, 1]` for
   `x ≠ 0`). Adding `UpperHemicontinuousAt Γ xBar` yields the full barrier inclusion conclusion
   (`neighborhood_policy_subset_of_continuous_barrier`).

5. **Product-topology continuity of discounted utility in Appendix A.8 (`sagara2.tex:708-743`)**:
   Step 2 of the proof of Proposition 8 asserts that `U((k_t)) = ∑_{t=0}^∞ δ^t u(F(k_t) - k_{t+1})`
   is continuous on `Π*` in the product topology whenever `u : ℝ_+ → ℝ ∪ {-∞}` is continuous and
   increasing. When `u(0) = -∞` (e.g. `u(c) = log c`), `U` is only upper semicontinuous on `Π*`
   (`rck_discountedUtility_not_continuousOn_log_cobbDouglas`). Proposition 8 itself
   holds unconditionally (`rck_prop7`): upper semicontinuity of `U` on compact `Π(k)` gives optimal
   paths and upper semicontinuity of `V̄`, while lower semicontinuity of `V̄` follows directly.

6. **Nonsmooth concave RCK Clarke regularity (`sagara2.tex:519-520`) and backward policy-to-path optimality (`sagara2.tex:315`)**:
   - In Section 3.3 (`sagara2.tex:519`), dropping `C¹` smoothness from concave `u` and `F` need not
     make `w(k, k') = u(F(k) - k')` Clarke regular on `interior T`
     (`rck_nonsmooth_concave_reward_not_clarkeRegular_example` exhibits a piecewise-linear concave
     RCK model where `w` fails Clarke regularity at `(1, k')` for every optimal `k' ∈ G(1)`).
     Nevertheless, the Clarke envelope inclusions still hold unconditionally via concavity of `V̄`
     and `w` (`rck_nonsmooth_concave_satisfies_clarke_envelope`).
   - In Section 3.2 (`sagara2.tex:315`), the backward claim that `x_{t+1} ∈ G(x_t)` for all
     `t ≥ 0` implies optimality of `(x_t)` fails without a transversality or upper-boundedness
     condition: on `W = (0, ∞)`, `Γ(x) = [0, 2x]`, `w(x, y) = 2x - y`, and `δ = 1/2`, the value
     function is `V̄(x) = 2x` and `G(x) = [0, 2x]`, so `x_t = 2^t` satisfies `x_{t+1} ∈ G(x_t)` for
     every `t` yet achieves zero discounted utility (`bellman_policy_not_optimal_without_transversality`).
     Adding transversality `δ^N V̄(x_N) → 0` (`isOptimalPath_of_forall_mem_policyCorr`) or an
     upper bound `V̄ ≤ C` with `0 < δ < 1` (`isOptimalPath_of_forall_mem_policyCorr_of_bddAbove`)
     restores optimality.

## Module Mapping

| Source Location (`sagara2.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2.1 ((1), Proposition 1, $C^1$ & convex remarks, App. A.1) | `Papers/arxiv_2509_17103/Preliminaries.lean` | `locallyLipschitzOn_iff_forall_ball_pos`, `locallyLipschitzOn_imp_lipschitzOn_compact`, `locallyLipschitzOn_euclidean_iff_forall_compact`, `contDiffOn_one_and_locallyLipschitzOn_of_hasFDerivAt_continuousOn`, `locallyLipschitzOn_of_convexOn_or_concaveOn_finiteDimensional` |
| Section 2.2 (Propositions 2–4, Corollary 1, App. A.2–A.4) | `Papers/arxiv_2509_17103/Preliminaries.lean` | `clarkeDirDeriv_wellDefined_and_sublinear`, `clarkeSubdiff_nonempty_convex_weakStarCompact`, `neg_clarkeSubdiff_eq_clarkeSubdiff_neg`, `zero_mem_clarkeSubdiff_of_localExtrOn_open`, `clarkeSuperdiff_eq_clarkeSubdiff_on_open`, `convexSubdiffOn`, `convexSubdiffOn_eq_clarkeSubdiff` |
| Section 2.3 (Propositions 5–7, App. A.5–A.7) | `Papers/arxiv_2509_17103/Preliminaries.lean` | `xSqSinInv_counterexample`, `clarke_differentiability_hierarchy_on_open`, `hasFDerivAt_and_hasStrongDerivAt_of_continuousWithinAt_gateauxDeriv`, `isClarkeRegularAt_of_locallyLipschitzOn_convexOn`, `clarkeSuperDirDeriv_eq_rightDirDeriv_of_concaveOn`, `propx_concave_counterexample` |
| Section 3.1–3.2 ((2), (4), Bellman & partial Clarke calculus) | `Papers/arxiv_2509_17103/Defs.lean` | `toEReal`, `feasiblePaths`, `discountedUtility`, `bellmanRHS`, `valueFunction`, `valueFunctionReal`, `policyCorr`, `IsOptimalPath`, `valueFunction_eq_bellmanRHS`, `partialClarkeDirDerivX`, `partialClarkeSubdiffX` |
| Section 3.2 (Theorems 1–3, Corollary 2, Lemma 1) | `Papers/arxiv_2509_17103/EnvelopeTheorem.lean` | `clarke_envelope_weakStarClosure_convexHull`, `clarke_envelope_of_singleton_closure_policyCorr`, `strongDeriv_and_hadamardDeriv_of_singleton_policyCorr`, `hadamardDeriv_mem_partialClarkeSubdiffX`, `neighborhood_policy_subset_of_continuous_barrier`, `benveniste_scheinkman_envelope`, `mordukhovich_sagara_envelope_hull`, `mordukhovich_sagara_envelope_singleton`, `thm2_thm3_multi_policy_counterexample`, `lem1_missing_uhc_counterexample` |
| Section 3.1 & 3.3 ((5), Proposition 8, App. A.8, RCK witnesses) | `Papers/arxiv_2509_17103/EconomicModels.lean` | `crraUtilityEReal`, `crraUtility_rra_ode`, `cobbDouglas`, `akTech`, `rck_prop7`, `rck_policyCorr_nonempty_compact_uhc`, `rck_discountedUtility_not_continuousOn_log_cobbDouglas`, `rck_valueFunction_concaveOn`, `rckBarrier`, `rck_interior_barrier_lt_zero`, `crra_log_cobbDouglas_prop7_witness`, `crra_sqrt_cobbDouglas_prop7_witness` |
| Section 3.3 Concave RCK Applications (lines 484–520) | `Papers/arxiv_2509_17103/EconomicApplications.lean` | `akTech_rckProduction_prop7_hypotheses`, `rckProduction_prop7_hypotheses_of_f`, `rck_smooth_concave_satisfies_benveniste_scheinkman`, `rck_smooth_concave_value_deriv_eq`, `rck_smooth_concave_satisfies_clarke_envelope`, `rck_smooth_concave_singleton_policy_and_strongDeriv`, `rck_nonsmooth_concave_satisfies_clarke_envelope`, `rck_nonsmooth_concave_reward_not_clarkeRegular_example`, `crra_log_cobbDouglas_envelope_witness` |
| Section 3.3 Government Expenditure RCK Applications (lines 521–525) | `Papers/arxiv_2509_17103/GovernmentRCK.lean` | `rckProductionWithGov`, `rck_gov_expenditure_clarke_envelope_without_convexity`, `rck_gov_expenditure_of_f_g_clarke_envelope`, `rck_gov_expenditure_clarke_envelope_of_inada`, `rck_gov_expenditure_clarke_envelope_smooth`, `rck_gov_expenditure_nonconvex_witness`, `rck_gov_expenditure_inada_nonconvex_witness` |
| Section 3.1–3.2 Disproof Witnesses & Verification Identities | `Papers/arxiv_2509_17103/ErrataWitnesses.lean` | `cor3_multi_policy_counterexample`, `thm3_boundary_closure_regularity_counterexample`, `thm3_boundary_closure_envelope_counterexample`, `rck_original_problem_equiv_reduced`, `crraUtility_rra_ode_unique` |
| Shared topological & variational foundations | `PaperLib/Topology/Semicontinuity/BergeMaximum.lean`, `PaperLib/Optimization/VariationalAnalysis/ClarkeRegularity.lean`, `PaperLib/Optimization/VariationalAnalysis/WeakStarCone.lean` | `upperSemicontinuousWithinAt_correspondenceSup`, `continuousOn_correspondenceSup`, `upperHemicontinuousWithinAt_correspondenceArgmax`, `VariationalAnalysis.clarkeSuperdiff_eq_clarkeSubdiff`, `VariationalAnalysis.isClarkeRegularAt_of_convexOn`, `VariationalAnalysis.weakStarClosure` |
