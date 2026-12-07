# Computing Optimal Transport Plans via Min-Max Gradient Flows (`arXiv:2504.16890`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, valid variational/ODE theorems, and
formal counterexample refutations for:

> Lauren Conger, Franca Hoffmann, Ricardo Baptista, Eric Mazumdar,  
> *Computing Optimal Transport Plans via Min-Max Gradient Flows*,  
> `arXiv:2504.16890` (`math.OC`, 2025-05-27).

All Lean 4 theorems and counterexamples in `Papers/arxiv_2504_16890/` are exported in
`namespace Papers.arxiv_2504_16890` and verified strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero `axiom` declarations, and
zero external `megatheorem` axioms.

**Scope notice:** Several central claims asserted in Section 3 of `arXiv:2504.16890` do not hold
under the paper's stated assumptions. Rather than omitting or weakly patching those claims, this
formalization proves explicit public disproofs under all standing and local hypotheses alongside
joint non-vacuity witnesses for the standing assumptions, omits positive proofs of the disproved
assertions and their strictly dependent downstream statements, and proves all sound results in
Sections 3.2–3.3 unconditionally via repaired proofs (without relying on any of the disproved
intermediate lemmas). Details appear in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Computing Optimal Transport Plans via Min-Max Gradient Flows*
- **Author(s)**: Lauren Conger, Franca Hoffmann, Ricardo Baptista, Eric Mazumdar
- **Copyright**: Copyright © 2025 Lauren Conger, Franca Hoffmann, Ricardo Baptista, Eric Mazumdar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.16890 (`arXiv:2504.16890v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Proved Sound Results and Repaired Arguments

Under the paper's valid Section 3.2–3.3 standing assumptions (`AssumpAdmissible`, and
`AssumpUniqueMinimizer` where stated), the following compiled results are proved in full under
standard Lean axioms:

- **Standing-assumption non-vacuity**: `Papers.arxiv_2504_16890.nonvacuity_standing_assumptions`
  (`Defs.lean`) and `Papers.arxiv_2504_16890.stdQuadCost_stdGauss1D_{admissible,convex,uniqueMinimizer}`
  (`GaussianMarginalErrata.lean`) show that `AssumpAdmissible`, `AssumpConvex`, and
  `AssumpUniqueMinimizer` are jointly inhabited on genuine Euclidean/Gaussian data.
- **Section 3.2 (`GammaAndContinuity.lean`)**:
  - `prop:gamma_cv`: `prop_gamma_cv_prob` (narrow) and `prop_gamma_cv` (`WassersteinSpace 2`)
    using `TauCeti.TendstoGamma`.
  - Repaired narrow continuity of `b[\Lambda]` (`lem:continuity_b(rho)` in narrow topology):
    `entropicEnergyProb_ball_truncation`, `iInf_entropicEnergyProb_eq_dualEnergyENN`,
    `tendsto_bestResponse_probabilityMeasure`, and `continuousOn_bestResponse_probabilityMeasure`.
  - Repaired `lem:continuity_V` (`lem_continuity_V`), supergradient inequality
    (`dualEnergy_le_add_sub_mul_klResidual`), antitonicity (`klResidual_antitoneOn`), and
    continuity of `E_d` (`continuousOn_dualEnergy`).
  - Repaired `thm:danskin` (`thm_danskin`, `deriv_dualEnergy_eq_klResidual`):
    `HasDerivAt (dualEnergy c μ ν) (klResidual c μ ν huniq lam) lam`.
- **Section 3.3 (`LongTimeFlow.lean`)**:
  - `thm:Lambda-upper`: `monotoneOn_of_isBestResponseODECurve`, `thm_Lambda_upper_explicit`, and
    `thm_Lambda_upper` (`\Lambda(t) \le \sqrt{2(c^* t + c_0)}`).
  - Repaired `prop:Lambda-properties` (`eqOn_of_isBestResponseODECurve`,
    `exists_isBestResponseODECurve`, `tendsto_klResidual_comp_of_isBestResponseODECurve`,
    `prop_Lambda_properties`) proved without `lem:dV_dLambda` or `lem:V-Lip` via antitonicity of
    `V` and separation of variables.
  - Sound clauses of the final Corollary: `dualEnergy_comp_hasDerivWithinAt`
    (`dE_d/dt = V(\Lambda)^2`), `isCompact_closure_bestResponse_image`,
    `exists_clusterPt_bestResponse`, `isOptimalOTPlan_of_clusterPt_bestResponse`,
    `cor_narrow_cluster_optimal_of_seq`, and `tendsto_dualEnergy_comp_otCost` (`E_d(\Lambda(t)) \to c^*`).

## Module Map

| File | Contents |
| :--- | :--- |
| [Papers/arxiv_2504_16890.lean](Papers/arxiv_2504_16890/) | Top-level entrypoint exporting all nine formalization modules |
| [Defs.lean](Papers/arxiv_2504_16890/Defs.lean) | Canonical `WassersteinSpace 2` / `klDiv` / `boltzmannEntropy` carriers, assumptions, ODE predicate, and non-vacuity witness |
| [ConvexityErrata.lean](Papers/arxiv_2504_16890/ConvexityErrata.lean) | Disproofs of `lem:entropy_displ_cvx`, `thm:displacement_convexity_E`, and `thm:cv` |
| [GaussianMarginalErrata.lean](Papers/arxiv_2504_16890/GaussianMarginalErrata.lean) | Partition bounds (`Z, Z₁, Z₂`) and disproofs of `lem:best-response-marginals`, `lem:dV_dLambda`, and `lem:V-Lip` |
| [GammaAndContinuity.lean](Papers/arxiv_2504_16890/GammaAndContinuity.lean) | `prop:gamma_cv`, ball truncation, narrow continuity of `b[\Lambda]`, repaired `lem:continuity_V` and `thm:danskin` |
| [LongTimeFlow.lean](Papers/arxiv_2504_16890/LongTimeFlow.lean) | `thm:Lambda-upper`, repaired `prop:Lambda-properties`, `dE_d/dt = V^2`, `E_d(\Lambda(t)) \to c^*`, narrow cluster optimality |
| [BlockGrid.lean](Papers/arxiv_2504_16890/BlockGrid.lean) | Countable 3-state block counterexample grid `(blockCost, blockMu βstar, blockNu)` and `AssumpAdmissible` |
| [BlockWeights.lean](Papers/arxiv_2504_16890/BlockWeights.lean) | Explicit Gibbs weights `blockR`, `blockBestCoupling`, KL and Euler–Lagrange potential identities |
| [BlockBestResponse.lean](Papers/arxiv_2504_16890/BlockBestResponse.lean) | Optimality, Assumption 3.3 verification, second-moment lower bound, and `V(\Lambda) > 0` on the block grid |
| [SecondMomentErrata.lean](Papers/arxiv_2504_16890/SecondMomentErrata.lean) | Disproofs of `lem:cv_second_moments`, `lem:continuity_b(rho)` in `W₂`, and the `W₂`-convergence clause of the final Corollary |

## Additional Source Scope Notes

- **Section 4 (`Numeric Implementation`, `arxiv.tex:564-640`)**: Describes a particle binning
  algorithm, numerical comparisons against kernel density estimation (Figures 1–4, Table 1), and
  experimental observations on forward vs. reverse KL; it contains no theorem-level mathematical
  claims.
- **Draft/commented TeX environments**: Commented-out statements in `arxiv.tex` (such as
  `lem:uniformly_bounded_second_moments` at lines `269-290` and the commented corollary at lines
  `510-560`) are not compiled in the paper and are outside the formalized scope.

## Formalization Notes

### Mathematical Notes and Counterexamples (`arXiv:2504.16890`)

Formalization notes for Lauren Conger, Franca Hoffmann, Ricardo Baptista, and Eric Mazumdar,
*Computing Optimal Transport Plans via Min-Max Gradient Flows*, `arXiv:2504.16890`
(`2025-05-27`), referencing compiled source locations in `arxiv.tex`.

Because several claims in Section 3 do not hold under the paper's stated hypotheses, the
formalization provides explicit Lean 4 counterexamples (`namespace Papers.arxiv_2504_16890`,
formally disproved under all standing and local assumptions of each section—`AssumpAdmissible`,
`AssumpConvex`, `AssumpUniqueMinimizer`, as applicable—and verified under standard Lean axioms)
alongside repaired proofs of the valid variational, envelope, and long-time convergence results.

### 1. Definition Discrepancy: `def:displacement_convexity` (`arxiv.tex:97-104`)

- **Compiled text (`arxiv.tex:97-104`, `arXiv:2504.16890`)**:
  `G(\rho_s) \le (1-s) G(\rho_0) + s G(\rho_1) + \frac{\lambda}{2}\mathcal{W}_2(\rho_0,\rho_1)^2`
  over atomless `(\rho_0, \rho_1)`, omitting `s \in [0, 1]` and carrying `+(\lambda/2)\mathcal{W}_2^2`
  without the `s(1-s)` factor (and with `+` instead of `-` for `\lambda > 0`).
- **Formalization**: Both the literal printed predicate (`IsDisplacementConvexPaper`) and standard
  McCann `\lambda`-displacement convexity (`IsDisplacementConvex`) are defined in `Defs.lean`. All
  Section 3.1 refutations in `ConvexityErrata.lean` prove the failure of **both** formulations.

### 2. Section 3.1: `lem:entropy_displ_cvx` (`arxiv.tex:203-205`)

- **Claimed statement (`arxiv.tex:203-205`, `arXiv:2504.16890`)**: `\mathcal{H}_1` and
  `\mathcal{H}_2` are `0`-displacement convex on absolutely continuous joint probability measures
  `\mathcal{P}^{\mathrm{ac}}`.
- **Mathematical discrepancy**: The proof (`arxiv.tex:207-225`) assumes that the first-marginal
  pushforward `(\pi_1, \pi_1')_\# \gamma` of a joint `\mathcal{W}_2`-optimal coupling `\gamma`
  between `\rho` and `\tilde\rho` coincides with a `\mathcal{W}_2`-optimal coupling of their
  marginals `\rho_1, \tilde\rho_1`, so `\rho_s` need not interpolate along a McCann geodesic in the
  marginal space. A horizontal two-rectangle swap on `ℝ × ℝ` transporting two disjoint vertical
  strips horizontally swaps `x`-coordinates and compresses two strips of density `1` into
  overlapping `x`-intervals, raising the first-marginal entropy `\mathcal{H}_1` by `\log 2` at the
  McCann midpoint `s = 1/2`.
- **Lean disproofs (`ConvexityErrata.lean`)**:
  The literal statement as formalized is negated in
  `Papers.arxiv_2504_16890.lem_entropy_displ_cvx_fst_ac_false`,
  `Papers.arxiv_2504_16890.lem_entropy_displ_cvx_snd_ac_false`, and
  `Papers.arxiv_2504_16890.lem_entropy_displ_cvx_false`.
- **Downstream results not formalized**: `thm:displacement_convexity_E` (`arxiv.tex:227-229`) and
  `thm:cv` (`arxiv.tex:238-243`), each of which is itself formally disproved below.

### 3. Section 3.1: `thm:displacement_convexity_E` (`arxiv.tex:227-229`)

- **Claimed statement (`arxiv.tex:227-229`, `arXiv:2504.16890`)**: Under Assumptions 3.1 and 3.2
  (`assump:c_mu_nu_nice_enough`, `assump:c_mu_nu_convex`), `E(\cdot, \Lambda; \mu, \nu)` is
  `(\tilde\lambda + \Lambda\lambda)`-displacement convex.
- **Mathematical discrepancy**: Because `\mathcal{H}_1` and `\mathcal{H}_2` are not
  `0`-displacement convex on joint distributions, the `+\log 2` entropy jump at `s = 1/2` outweighs
  the `O(10^{-2})` Gaussian potential and quadratic Wasserstein terms even for `c = 0`,
  `\mu = \nu = \mathcal{N}(0, 1)`, `\Lambda = 1`, `\tilde\lambda = 0`, `\lambda = 1`.
- **Lean disproofs (`ConvexityErrata.lean`)**:
  Both the literal printed inequality (`IsDisplacementConvexPaper`) and standard McCann displacement
  convexity (`IsDisplacementConvex`) are negated in
  `Papers.arxiv_2504_16890.thm_displacement_convexity_E_concrete_false` (rules out
  `IsDisplacementConvexPaper lam'` for all `lam' \le 10` and `IsDisplacementConvex lam'` for all
  `lam' \ge 0`) and `Papers.arxiv_2504_16890.thm_displacement_convexity_E_false`.
- **Downstream results not formalized**: `thm:cv` (`arxiv.tex:238-243`), which is itself formally
  disproved below.

### 4. Section 3.1: `thm:cv` (`arxiv.tex:238-243`)

- **Claimed statement (`arxiv.tex:238-243`, `arXiv:2504.16890`)**: Under Assumptions 3.1–3.2 with
  `\tilde\lambda + \Lambda\lambda > 0`, `E(\cdot, \Lambda)` has a unique minimizer `\bar\rho` and
  every solution `\rho(t)` to `\partial_t \rho = -\nabla_{\mathcal{W}_2,\rho} E` satisfies
  `\mathcal{W}_2(\rho(t), \bar\rho) \le e^{-(\tilde\lambda + \Lambda\lambda)t} \mathcal{W}_2(\rho(t), \rho(0))`.
- **Mathematical discrepancy**:
  1. When `c(x, y) = (\|x\|^2 + \|y\|^2)/2` and `\mu = \nu = \mathcal{N}(0, 1)` (satisfying
     Assumptions 3.1 and 3.2 with `\tilde\lambda = 1`, `\lambda = 1`, `\Lambda = 1`), the objective
     `E(\rho, 1)` depends on `\rho` solely through its marginals `\rho_1, \rho_2`, so every
     coupling of `(\eta, \eta)` with `\eta = \mathcal{N}(0, 1/2)` minimizes `E`. Both
     `\rho_0 = \eta \otimes \eta` and `\bar\rho = \mathrm{diag}(\eta)` are global minimizers, and
     the constant stationary Gaussian curve `t \mapsto \rho_0` solves the continuity equation,
     curve of maximal slope, and `0`-EVI without converging to `\bar\rho`.
  2. Independently, the printed bound evaluates at `t = 0` to
     `\mathcal{W}_2(\rho(0), \bar\rho) \le \mathcal{W}_2(\rho(0), \rho(0)) = 0`, forcing
     `\rho(0) = \bar\rho`. (A standard contraction bound would compare against
     `\mathcal{W}_2(\rho(0), \bar\rho)`, though even that fails here due to non-uniqueness.)
- **Lean disproofs (`ConvexityErrata.lean`)**:
  Negated in three independent ways by
  `Papers.arxiv_2504_16890.thm_cv_unique_minimizer_false` (non-uniqueness of minimizers),
  `Papers.arxiv_2504_16890.thm_cv_literal_bound_false` (the printed `t = 0` bound collapses to
  `\mathcal{W}_2(\rho(0), \bar\rho) \le 0`), and
  `Papers.arxiv_2504_16890.thm_cv_stationary_contraction_false` (stationary Gaussian solution).
- **Downstream results not formalized**: none (Section 3.1 ends at `thm:cv`; Sections 3.2–3.3
  assume Assumptions 3.1 and 3.3 instead of Assumption 3.2 per `arxiv.tex:226`).

### 5. Section 3.2: `lem:best-response-marginals` (`arxiv.tex:291-329`)

- **Claimed statements (`arxiv.tex:291-302`, `\eqref{eq:EL}` at `294-295`, `\eqref{eq:Z}` at `299`,
  line `320`, and `\eqref{eq:best-response-marginal-mu}`–`\eqref{eq:best-response-marginal-nu}` at
  `324-329`, `arXiv:2504.16890`)**:
  `b_1[\Lambda](x) b_2[\Lambda](y) = Z[\Lambda]^{-1} e^{-c(x,y)/\Lambda}\mu(x)\nu(y) =: \sigma[\Lambda](x,y)`,
  `0 < e^{-c^*/\Lambda} \le Z[\Lambda] \le 1`, `-\Lambda \log Z[\Lambda] = E_d(\Lambda) \le c^*`,
  and the resulting closed-form marginal formulas for `b_1[\Lambda]` and `b_2[\Lambda]`.
- **Mathematical discrepancy**: Minimizing `E(\cdot, \Lambda)` over joint couplings `\rho` yields
  an Euler–Lagrange condition linking `\rho` (not the product `b_1 \otimes b_2`) to the marginal
  Radon–Nikodym derivatives `(b_1[\Lambda]/\mu)(x) (b_2[\Lambda]/\nu)(y)`. On the canonical
  1D Gaussian witness `c(x, y) = \|x - y\|^2`, `\mu = \nu = \mathcal{N}(0, 1)` (which satisfies
  Assumptions 3.1, 3.2 with `\tilde\lambda = 0, \lambda = 1`, and 3.3), the best response is
  `b[\Lambda] = \mathrm{diag}(\mu)` for every `\Lambda > 0`, giving `c^* = 0`, `E_d(\Lambda) = 0`,
  and `e^{-c^*/\Lambda} = 1`, whereas `Z[1] = 1/\sqrt{5} < 1`, `-\log Z[1] = \frac{1}{2}\log 5 \neq 0`,
  and `b_1[1] \otimes b_2[1] = \mu \otimes \mu \neq \sigma[1]`.
- **Sound parts vs. Lean disproofs (`GaussianMarginalErrata.lean`, `LongTimeFlow.lean`)**:
  The bounds `0 < Z[\Lambda] \le 1` (`normConstZ_pos`, `normConstZ_le_one`) and `E_d(\Lambda) \le c^*`
  (`dualEnergy_le_otCost`) hold unconditionally and are proved. All five equality/lower-bound claims
  of `lem:best-response-marginals` are negated under Assumptions 3.1, 3.2, and 3.3 by
  `Papers.arxiv_2504_16890.lem_best_response_marginals_EL_false`,
  `Papers.arxiv_2504_16890.lem_best_response_marginals_Z_lower_false`,
  `Papers.arxiv_2504_16890.lem_best_response_marginals_Ed_eq_false`,
  `Papers.arxiv_2504_16890.lem_best_response_marginal_mu_false`, and
  `Papers.arxiv_2504_16890.lem_best_response_marginal_nu_false`.
- **Downstream results not formalized**: none; all sound downstream claims (`lem:continuity_V`,
  `thm:danskin`, `thm:Lambda-upper`, `prop:Lambda-properties`, and the sound clauses of the final
  Corollary) are proved unconditionally without `lem:best-response-marginals`.

### 6. Section 3.2: `lem:cv_second_moments` and `\mathcal{W}_2` Continuity in `lem:continuity_b(rho)` (`arxiv.tex:330-332, 373-375`)

- **Claimed statements (`arxiv.tex:330-332, 373-375`, `arXiv:2504.16890`)**: For any positive
  sequence `\Lambda_n \to \bar\Lambda > 0` under Assumptions 3.1 and 3.3 (`AssumpAdmissible`,
  `AssumpUniqueMinimizer`), second moments converge
  `\int \|z\|^2\,db[\Lambda_n](z) \to \int \|z\|^2\,db[\bar\Lambda](z)` (`lem:cv_second_moments`),
  and `b[\Lambda_n] \to b[\bar\Lambda]` in `\mathcal{W}_2` (`lem:continuity_b(rho)`).
- **Mathematical discrepancy**: Both arguments rely on `lem:best-response-marginals` (`\eqref{eq:EL}`
  and `\eqref{eq:Z}`). Under Assumptions 3.1 and 3.3 alone (`arxiv.tex:226`), a countable
  3-state-per-block family `(blockCost, blockMu betaStarConstLimit, blockNu)` with
  `\beta^*_k = 1 + 1/(k+1) \to 1` has `\Lambda_k = (\beta^*_k)^{-1} \to 1 > 0` while placing
  divergent second-moment mass `(k+1)` at distant vertices, so
  `\int \|z\|^2\,db[\Lambda_k](z) \to +\infty` even though `b[\Lambda_k] \to b[1]` narrowly.
  Consequently, convergence fails in `TauCeti.WassersteinSpace 2`.
- **Repair and Lean disproofs (`GammaAndContinuity.lean`, `SecondMomentErrata.lean`)**:
  Narrow continuity of `b[\Lambda]` is proved unconditionally without second-moment convergence via
  ball truncation and `\Gamma`-convergence (`prop_gamma_cv_prob`,
  `entropicEnergyProb_ball_truncation`,
  `Papers.arxiv_2504_16890.tendsto_bestResponse_probabilityMeasure`), which suffices for Danskin's
  theorem (`thm_danskin`). Second-moment convergence and `\mathcal{W}_2` continuity are negated in
  `Papers.arxiv_2504_16890.blockConstLimit_cv_second_moments_false`,
  `Papers.arxiv_2504_16890.lem_cv_second_moments_false`, and
  `Papers.arxiv_2504_16890.lem_continuity_b_W2_false`.
- **Downstream results not formalized**: the `\mathcal{W}_2`-convergence assertion of
  `lem:continuity_b(rho)` (`arxiv.tex:373-375`) and the `\mathcal{W}_2`-convergence clause of the
  final Corollary (`arxiv.tex:497-499`), both formally disproved (`thm:danskin` and narrow cluster
  optimality are proved unconditionally from narrow continuity).

### 7. Section 3.3: `lem:dV_dLambda` (`arxiv.tex:437-443`)

- **Claimed statement (`arxiv.tex:437-443`, `arXiv:2504.16890`)**:
  `V(\Lambda) = -2\log Z[\Lambda] + \mathbb{E}_{\sigma[\Lambda]}[\log(Z_1 Z_2)]` and
  `V'(\Lambda) = \Lambda^{-2}\mathrm{Cov}_{\sigma[\Lambda]}(c, \log(Z_1 Z_2))`.
- **Mathematical discrepancy**: The formulas are derived by substituting the unverified expressions
  `\eqref{eq:best-response-marginal-mu}`–`\eqref{eq:best-response-marginal-nu}` into `V`. On the 1D
  standard Gaussian witness `c(x, y) = \|x - y\|^2`, `\mu = \nu = \mathcal{N}(0, 1)` at
  `\Lambda = 1`, `b[\Lambda] = \mathrm{diag}(\mu)` has `V(\Lambda) = 0` identically, so `V(1) = 0`
  and `V'(1) = 0`, whereas `-2\log Z[1] + \mathbb{E}_{\sigma[1]}[\log(Z_1 Z_2)] = \log(5/3) - 2/5 > 0`
  and `\mathrm{Cov}_{\sigma[1]}(c, \log(Z_1 Z_2)) = -4/75 \neq 0`.
- **Lean disproofs (`GaussianMarginalErrata.lean`)**:
  Negated under Assumptions 3.1, 3.2, and 3.3 in
  `Papers.arxiv_2504_16890.lem_dV_dLambda_formula_false` and
  `Papers.arxiv_2504_16890.lem_dV_dLambda_deriv_false`.
- **Downstream results not formalized**: `lem:V-Lip` (`arxiv.tex:454-459`), which is itself formally
  disproved below (`prop:Lambda-properties` is proved unconditionally without `lem:dV_dLambda` or
  `lem:V-Lip`).

### 8. Section 3.3: `lem:V-Lip` (`arxiv.tex:454-459`)

- **Claimed statement (`arxiv.tex:454-459`, `arXiv:2504.16890`)**: There exists `0 < c_0 < \infty`
  such that `\sup_{\Lambda \in [0, \infty)} |dV/d\Lambda(\Lambda)| < c_0` (implying global
  Lipschitz continuity of `V`).
- **Mathematical discrepancy**: Even when `V` is smooth on `(0, \infty)`, `V(\Lambda)` can diverge
  as `\Lambda \to 0^+`. Under Assumptions 3.1 and 3.3 for `c(x,y) = \|x - y\|^2`,
  `\mu = \mathcal{N}(0, 1)`, `\nu = \delta_0`, the best response has explicit closed form giving
  `V(\Lambda) = \frac{1}{2}(\frac{\Lambda}{\Lambda+2} - 1 - \log\frac{\Lambda}{\Lambda+2}) \to +\infty`
  as `\Lambda \to 0^+` and `V'(\Lambda) = -\frac{2}{\Lambda(\Lambda+2)^2}`, which is unbounded on
  `(0, \infty)`.
- **Repair and Lean disproofs (`LongTimeFlow.lean`, `GaussianMarginalErrata.lean`)**:
  `prop:Lambda-properties` (`prop_Lambda_properties`) does not require Lipschitzness of `V`; global
  existence and uniqueness of `\dot\Lambda = V(\Lambda)` on `[0, \infty)` are proved in
  `LongTimeFlow.lean` using antitonicity of `V` (`klResidual_antitoneOn`) and separation of
  variables. Unboundedness and non-Lipschitzness of `V` are negated in
  `Papers.arxiv_2504_16890.lem_V_Lip_unbounded_false` and
  `Papers.arxiv_2504_16890.lem_V_Lip_false`.
- **Downstream results not formalized**: none (`prop:Lambda-properties` is proved unconditionally via
  antitonicity of `V` and separation of variables).

### 9. Section 3.3: `\mathcal{W}_2`-Convergence Clause of Final Corollary (`Convergence of OT Cost and Minimizer`, `arxiv.tex:497-508`)

- **Claimed statement (`arxiv.tex:497-499, 497-508`, `arXiv:2504.16890`)**: Along solutions
  `\Lambda(t)` to `\dot\Lambda = V(\Lambda)`, `b[\Lambda(t)] \to \rho^*` in `\mathcal{W}_2` for
  an optimal OT plan `\rho^* \in \Gamma^*(\mu, \nu)`, and `E_d(\Lambda(t)) \to c^*`.
- **Mathematical discrepancy**: Under Assumptions 3.1 and 3.3, on the countable 3-state-per-block
  family `betaStarZeroLimit` (`\beta^*_k = 1/(k+1)`), the unique ODE solution with `\Lambda(0) = 1`
  diverges to `+\infty` and therefore passes through `(\beta^*_k)^{-1} = k + 1` at times
  `t_k \to \infty`, where the second moments `\int \|z\|^2\,db[\Lambda(t_k)](z)` diverge to
  `+\infty`. Hence even along a global ODE curve starting at `\Lambda(0) = 1` for which
  `E_d(\Lambda(t)) \to c^*` and all narrow cluster points are optimal OT plans, `b[\Lambda(t)]`
  fails to converge in `TauCeti.WassersteinSpace 2` to any limit `\rho^*`.
- **Repair and Lean disproofs (`LongTimeFlow.lean`, `SecondMomentErrata.lean`)**:
  The sound clauses (`dE_d/dt = V^2`, `(E_d \circ \Lambda)' = V^2`, `E_d(\Lambda(t)) \to c^*`,
  narrow precompactness, and Kantorovich optimality in `\Gamma^*(\mu, \nu)` of all narrow cluster
  points) are proved in `LongTimeFlow.lean`. The `\mathcal{W}_2`-convergence clause is negated in
  `Papers.arxiv_2504_16890.blockZeroLimit_ode_not_tendsto_W2`,
  `Papers.arxiv_2504_16890.cor_W2_convergence_any_limit_false`, and
  `Papers.arxiv_2504_16890.cor_W2_convergence_false`.
- **Downstream results not formalized**: none.
