# Distributional Surgery for Language Model Activations (`arXiv:2501.15758v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework and theoretical results from Bao Nguyen,
Binh Nguyen, Duy Nguyen, and Viet Anh Nguyen, *Distributional Surgery for Language Model
Activations* (`arXiv:2501.15758v2`, RADIANT).

## Formalization Notes

The notes below record a boundary-condition discrepancy observed during the Lean 4 formalization of
Bao Nguyen, Binh Nguyen, Duy Nguyen, and Viet Anh Nguyen, *Distributional Surgery for Language
Model Activations* (`arXiv:2501.15758v2`, `acl.tex`).

### 1. Strict vs. Closed Classifier Halfspace in Theorem 1

- **Source location (`arXiv:2501.15758v2`)**:
  - `acl.tex`, Section 2 (`\label{sec:probe}`, lines 128–137):
    headwise classifier definition assigning desirable label `0` strictly when
    `ϑ_{ℓh} + θ_{ℓh}ᵀ a_{ℓh} < 0`.
  - Section 3 (`\label{sec:OT-intervene}`, lines 171–199): chance-constrained program
    `\eqref{eq:intervention}` requiring `ℚ_{ℓh}(tilde a classified by C_{ℓh} as 0) ≥ 1 - γ`,
    Theorem 1, and semidefinite program `\eqref{eq:sdp}`.
  - Appendix D (`\label{sec:proof}`, lines 1039–1053), Proof of Theorem 1 citing A. Prékopa,
    *Stochastic Programming* (1995), Theorem 10.4.1.

- **Note**:
  In Section 2 and again at the start of Appendix D (`acl.tex`, line 1039), the headwise
  classifier outputs label `0` strictly on the open halfspace `ϑ_{ℓh} + θ_{ℓh}ᵀ a < 0`
  (`headClassifier_eq_zero_iff`). The proof of Theorem 1 then invokes Prékopa (1995),
  Theorem 10.4.1 to equate the chance constraint `ℚ_{ℓh}(ϑ_{ℓh} + θ_{ℓh}ᵀ a < 0) ≥ 1 - γ`
  with the second-order cone inequality
  $$
    ϑ_{ℓh} + θ_{ℓh}ᵀ μ + Φ^{-1}(1 - γ) \sqrt{θ_{ℓh}ᵀ Σ θ_{ℓh}} \le 0.
  $$
  For a general positive-semidefinite covariance `Σ = S²`, this inequality characterizes the
  **closed** halfspace `ℚ_{ℓh}(ϑ_{ℓh} + θ_{ℓh}ᵀ a ≤ 0) ≥ 1 - γ` rather than the **open**
  halfspace. When a Gaussian law degenerates along the classifier normal (`S θ_{ℓh} = 0`) and its
  mean lies on the boundary hyperplane (`ϑ_{ℓh} + θ_{ℓh}ᵀ μ = 0`), the pushforward projects to
  the Dirac mass at `0`: the closed halfspace has probability `1 ≥ 1 - γ`, whereas the strict
  desirable event `{a | C_{ℓh}(a) = 0}` has probability `0 < 1 - γ`.

- **Counterexample (`Errata.lean` and `Intervention.lean`)**:
  On the two-dimensional Euclidean activation space `EuclideanSpace ℝ (Fin 2)` with positive-definite
  initial covariance `Shat = I₂`, `θ = e₀`, `ϑ = 0`, undesirable initial mean `μhat = e₀`
  (`headClassifier θ ϑ μhat = 1`), and tolerance `γ = 1 / 25 ∈ (0, 1 / 2)`:
  1. [`one_lt_gaussianReliabilityIndex_one_div_25`](Papers/arxiv_2501_15758/Errata.lean) proves `1 < Φ⁻¹(24 / 25)`.
  2. [`counterexample_unique_sdp_minimizer`](Papers/arxiv_2501_15758/Errata.lean) proves that `(μ⋆, S⋆, t⋆) =
     (0, diag(0, 1), 0)` is SDP feasible, attains objective value `2`, and is the **unique**
     global minimizer of `\eqref{eq:sdp}`.
  3. [`counterexample_strict_infeasible`](Papers/arxiv_2501_15758/Errata.lean) proves that the closed-form affine map
     `(G⋆, g⋆)` pushes `N(e₀, I₂)` forward to `N(0, diag(0, 1))`, assigning probability `0`
     (hence `< 24 / 25`) to `{a | headClassifier θ ϑ a = 0}`, so `(G⋆, g⋆)` is not feasible for
     the strict-event problem `\eqref{eq:intervention}`; furthermore, every strictly feasible affine
     map incurs moment divergence strictly greater than `2`.
  4. [`counterexample_strict_program_inf_eq_two`](Papers/arxiv_2501_15758/Errata.lean) exhibits the strictly feasible
     sequence `(Gₙ, gₙ) = (diag(0, 1), -((n + 1)⁻¹) • e₀)` whose divergence `(1 + (n + 1)⁻¹)² + 1`
     converges to `2`, establishing that the infimum `2` of the strict-event problem is unattained.
  (See also `exists_sdpMin_not_strictFeasible_fin_two` in [`Intervention.lean`](Papers/arxiv_2501_15758/Intervention.lean)
  for the boundary case `γ = 1 - Φ(1)`.)

- **Amended statements formalized (`Intervention.lean`)**:
  - [`optimalIntervention_isMin_closed`](Papers/arxiv_2501_15758/Intervention.lean): establishes the Theorem 1 equivalence
    and global optimality unconditionally (under invertible initial covariance `Shat.PosDef`) when
    the chance constraint uses the closed halfspace `{a | ϑ + ⟨θ, a⟩ ≤ 0}`.
  - [`optimalIntervention_isMin_strict`](Papers/arxiv_2501_15758/Intervention.lean): establishes Theorem 1 for the strict
    classifier event `{a | headClassifier θ ϑ a = 0}` under the nondegeneracy guard
    `S⋆ θ ≠ 0 ∨ ϑ + ⟨θ, μ⋆⟩ < 0`.
  - [`optimalIntervention_remark_trick_isMin_strict`](Papers/arxiv_2501_15758/Intervention.lean): proves that the Loewner
    covariance lower bound `S ⪰ Σ₀^{1/2}` suggested in Remark 1
    automatically prevents collapse (`S⋆ θ ≠ 0`) whenever `Σ₀ θ ≠ 0`, yielding strict-event
    optimality among Loewner-constrained interventions.

## Source & Attribution

- **Title**: *Distributional Surgery for Language Model Activations*
- **Author(s)**: Bao Nguyen, Binh Nguyen, Duy Nguyen, Viet Anh Nguyen
- **Copyright**: Copyright © 2025 Bao Nguyen, Binh Nguyen, Duy Nguyen, Viet Anh Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.15758 (`arXiv:2501.15758v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Exact formalized version**: `arXiv:2501.15758v2` (`acl.tex`,
  lines 1–1060 strictly prior to `\end{document}`).
- **Theoretical vs. empirical scope**: All formalizable mathematical definitions, constructions,
  analytic properties, optimal transport identities, chance-constrained semidefinite
  equivalences, and ablation loss comparisons from Sections 1–3 and Appendices A.2.2, A.2.3, and D
  are formalized. Empirical LLM evaluations, hyperparameter grid searches, runtime tables, and
  benchmark figures (Section 4, Appendices A.1, A.2.1, A.3–C, and post-`\end{document}`
  qualitative examples) are experimental measurements and are outside the formal theorem scope.
- **Boundary condition on Theorem 1**: As documented in `## Formalization Notes` and verified in
  [`Errata.lean`](Papers/arxiv_2501_15758/Errata.lean), the unguarded strict classifier event `{a | ϑ + ⟨θ, a⟩ < 0}`
  in Problem (2) differs from the closed-halfspace event `{a | ϑ + ⟨θ, a⟩ ≤ 0}` encoded by the
  SDP when `S⋆ θ = 0` and `ϑ + ⟨θ, μ⋆⟩ = 0`. Both the exact closed-halfspace theorem
  (`optimalIntervention_isMin_closed`) and the guarded strict-event theorem
  (`optimalIntervention_isMin_strict`, satisfied unconditionally under Remark 1's Loewner lower
  bound `S ⪰ Σ₀^{1/2}` with `Σ₀ θ ≠ 0` via `optimalIntervention_remark_trick_isMin_strict`) are
  formalized, under the standard invertibility requirement `Shat.PosDef` for `Σhat⁻¹/²`.

## Module Overview & Source Correspondence

| Module | Source Section(s) | Key Formalized Content |
|:--- |:--- |:--- |
| [`Papers/arxiv_2501_15758.lean`](Papers/arxiv_2501_15758/) | Umbrella | Re-exports all four paper modules |
| [`Architecture.lean`](Papers/arxiv_2501_15758/Architecture.lean) | Sections 1, 1.1, 3 | Head concatenation isometry `headConcatEquiv`, transformer layer recursion `(1)` (`transformerOrbit`), single-layer invariance (`intervenedTransformerOrbit_eq_of_le`), affine head maps `affineHeadIntervention`, shift magnitude identities, and Llama-2 dimension sanity check (`llama2_architecture_check`) |
| [`Probes.lean`](Papers/arxiv_2501_15758/Probes.lean) | Section 2, Appendices A.2.2 (`ssec:loss-function-comparison`) & A.2.3 (`sec:analysis_hype`) | Headwise logistic classifier `headClassifier`, smooth surrogates `surrogateFPR`, `surrogateFNR`, `riskAwareLoss`, `ContDiff ℝ ⊤` regularity, Fréchet derivatives & gradients, `α` Pareto monotonicity (`fnr_antitone_of_isMinOn_riskAwareLoss`, `fpr_mono_of_isMinOn_riskAwareLoss`), trivial-classifier limits as `ϑ → ±∞`, `weightedNLL` convexity and boundary blowup, pointwise domination `riskAwareLoss_lt_weightedNLL`, and layerwise voting `layerClassifier` |
| [`Intervention.lean`](Papers/arxiv_2501_15758/Intervention.lean) | Section 3 (`thm:intervene`, `remark: exp_trick`), Appendix D (`sec:proof`) | Empirical undesirable measure `empiricalUndesirableMeasure`, `gaussianMomentDivergence`, `sdpObjective`, `IsSDPFeasible`, closed-form optimal transport map `(optimalInterventionMatrix, optimalInterventionBias)` and Kantorovich optimality, Gaussian halfspace bridges, closed and guarded-strict intervention optimality (`optimalIntervention_isMin_closed`, `optimalIntervention_isMin_strict`), Loewner lower-bound collapse prevention (`optimalIntervention_remark_trick_isMin_strict`), `Γ` reparameterization (`gamma_of_gammaParam`), selective layer editing (`selectiveLayerIntervention`), and non-degenerate witness |
| [`Errata.lean`](Papers/arxiv_2501_15758/Errata.lean) | Section 3 (`thm:intervene`), Appendix D (`sec:proof`) | Formal counterexample on `EuclideanSpace ℝ (Fin 2)` at `γ = 1 / 25` proving `1 < Φ⁻¹(24 / 25)`, unique global SDP minimality of `(0, diag(0, 1), 0)` at objective `2`, strict classifier-event infeasibility (`0 < 24 / 25`), and unattained strict infimum `2` |
