# Efficient Preparation of Quantum States via Randomized Truncation (`arXiv:2510.12247`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Efficient Preparation of Quantum States via Randomized Truncation* (compiled TeX title: *Faster State Preparation with Randomization*) by Yue Wang, Xiao-Ming Zhang, Xiao Yuan, and Qi Zhao (`arXiv:2510.12247`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Efficient Preparation of Quantum States via Randomized Truncation*
- **Author(s)**: Yue Wang, Xiao-Ming Zhang, Xiao Yuan, Qi Zhao
- **Copyright**: Copyright © 2025 Yue Wang, Xiao-Ming Zhang, Xiao Yuan, Qi Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.12247 (`arXiv:2510.12247v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, lemmas, theorems, decay-regime analyses, resource-savings scaling laws, and perturbation bounds in `main.tex` (`arXiv:2510.12247`) on canonical `Mathlib` and `CslibFrontier` finite-dimensional quantum state carriers (`EuclideanSpace ℂ ι`, `Cslib.Quantum.ket`, `Cslib.Quantum.pureState`, `Cslib.Quantum.IsDensityMatrix`, `Matrix.traceNorm`, `Cslib.Quantum.traceDistance`, `Matrix.toEuclideanCLM`, and `riemannZeta`).

The empirical numerical simulations and figures in the source preprint (LiH STO-3G full configuration interaction, 11-qubit transverse-field Ising ground state, and CIFAR-10 ResNet weight vector; `main.tex`, L326–371 and L697–703) are classical computational demonstrations and are not formalized; instead, non-degenerate concrete 2-qubit (`Fin (2 ^ 2)`) joint-hypothesis witnesses (`witness_two_qubit_randomized_truncation` and `witness_ci_perturbation_bound`) are formally proved in Lean.

## Module Structure

- [`Papers/arxiv_2510_12247.lean`](Papers/arxiv_2510_12247/) — top-level package re-export.
- [`Defs.lean`](Papers/arxiv_2510_12247/Defs.lean) — rank-1 outer products, large- and small-amplitude threshold partitions (`largeSet`, `smallSet`), Algorithm 1 ensemble states (`unnormSampleState`, `normFactor`, `normSampleState`), and mixed density matrices (`mixedDensityMatrix`, `randomizedMixture`).
- [`MixingLemma.lean`](Papers/arxiv_2510_12247/MixingLemma.lean) — rank-1 and PSD trace-norm identities, exact pure-state trace-norm formula, deterministic truncation error bounds, Lemma 1 (`lem:mix` / Appendix A), and the matrix Hölder inequality `‖Tr(A O)‖ ≤ ‖A‖₁ ‖O‖`.
- [`ErrorBound.lean`](Papers/arxiv_2510_12247/ErrorBound.lean) — exact sample normalization and density-matrix validity, unbiased reconstruction, sharp non-asymptotic sample deviation and mean bias bounds, Theorem 1 (`thm: error_bound` / Appendix B) in complex, real, and `n`-qubit forms, and observable expectation error bounds.
- [`DecayAndSavings.lean`](Papers/arxiv_2510_12247/DecayAndSavings.lean) — Cauchy–Schwarz bound and sharpness (`eq:cs`), counterexamples to one-sided decay bounds, sharp geometric and power-law `ℓ¹`-smallness repairs (`eq:geom`, `eq:power`) across all three regimes (`r > 1`, `r = 1`, `1/2 < r < 1`), and exponential/power-law resource-savings scaling laws.
- [`PerturbationAndCI.lean`](Papers/arxiv_2510_12247/PerturbationAndCI.lean) — Appendix C block-partitioned CI ensemble, Rayleigh–Schrödinger first-order and exact FCI eigenstate tail-weight bounds, and concrete non-degenerate 2-qubit joint-hypothesis witnesses.

## Main Results Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2510_12247.*`) |
| :--- | :--- |
| Pure-state trace norm & cutoff error (L237–238) | `traceNorm_pureState_sub_pureState`, `cutoff_overlap_sq`, `cutoff_traceNorm_eq`, `cutoff_unnorm_traceNorm_le` |
| Algorithm 1 (`alg:randomized_state_prep`, L245–268) & Appendix B Def. (L482–493) | `largeSet`, `smallSet`, `sampleProb`, `unnormSampleState`, `normFactor`, `normSampleState`, `randomizedMixture`, `isDensityMatrix_randomizedMixture` |
| Lemma 1 (`lem:mix`, L272–282) & Appendix A Lemma (L402–476) | `mixedDensityMatrix_sub_pureState`, `state_mixing_traceNorm_le`, `state_mixing_traceDistance_le` |
| Theorem 1 (`thm: error_bound`, L286–309) & Appendix B Theorem (L496–581) | `norm_unnormSampleState`, `sum_smul_unnormSampleState`, `norm_normSampleState_sub_le`, `mean_bias_le`, `randomized_truncation_error_bound_complex`, `randomized_truncation_error_bound`, `randomized_truncation_error_bound_qubits` |
| Observable accuracy bound (L311–313) | `norm_trace_mul_le_traceNorm_mul_opNorm`, `randomized_truncation_observable_error_le`, `randomized_truncation_observable_error_ofReal_le` |
| Resource savings: exponential & power-law decay (L315–323) | `powerLaw_tailL2Sq_bounds`, `geometric_continuous_savings_ratio`, `geometric_resource_savings_tendsto_two`, `powerLaw_resource_savings_bounds` |
| Cauchy–Schwarz bound & tightness (`eq:cs`, L584–590) | `tailL1_le_sqrt_card_mul_tailL2`, `tailL1_div_tailL2_const_eq_sqrt_card` |
| Geometric decay `ℓ¹`-smallness (`eq:geom`, L597–609) | `counterexample_one_sided_geometric_decay`, `exists_one_sided_geometric_ratio_gt`, `geometric_l1_l2_ratio_eq`, `geometric_l1_l2_ratio_le`, `l1_le_sqrt_ratio_mul_l2_of_ratio_decay`, `l1_le_of_two_sided_geometric_decay` |
| Power-law decay dichotomy (`eq:power`, L611–629) | `exists_one_sided_power_law_ratio_gt`, `realZeta_eq_riemannZeta_re`, `powerLaw_l1_l2_ratio_le_zeta`, `tendsto_powerLaw_l1_l2_ratio_zeta`, `l1_le_of_two_sided_powerLaw_decay`, `tendsto_powerLaw_one_div_log`, `tendsto_powerLaw_subcritical_div_rpow` |
| Appendix C block-partitioned CI ensemble (L656–673) | `blockTailL1_le_tailL1`, `block_randomized_truncation_error_bound` |
| Rayleigh–Schrödinger & CI tail-weight bounds (L343, L688–709) | `norm_perturbation_matrixElement_le`, `norm_rsFirstOrderCoeff_le`, `sum_sq_rsFirstOrderCoeff_le`, `ci_eigenstate_tail_weight_le`, `ci_ground_state_tail_weight_le` |
| Joint non-vacuity witnesses | `witness_two_qubit_randomized_truncation`, `witness_ci_perturbation_bound` |

## Formalization Notes

1. **One-sided vs. strengthened decay assumptions in Appendix B (`main.tex:599-628`, `arXiv:2510.12247`, `eq:geom`, `eq:power`).**
   In Appendix B, the source states one-sided upper bounds $|\alpha|_{(k)} \le C r^{k-1}$ ($0 < r < 1$, `main.tex:599`) and $|\alpha|_{(k)} \le C k^{-r}$ ($r > 1/2$, `main.tex:614`) and substitutes the upper bound into both numerator and denominator of $S / \varepsilon$. A one-sided upper bound alone does not yield a dimension-free bound on $S / \varepsilon$: for any $K \ge 1$, a flat positive nonincreasing tail $|\alpha|_{(k)} = C r^{K-1}$ (respectively $C K^{-r}$) satisfies the upper bound yet attains $S / \varepsilon = \sqrt{K}$. This discrepancy is witnessed under standard Lean axioms by:
   - `Papers.arxiv_2510_12247.counterexample_one_sided_geometric_decay` (concrete `K = 4`, `r = 1/2`, `C = 1`, `a_k = 1/8` yielding `S / ε = 2 > √3`),
   - `Papers.arxiv_2510_12247.exists_one_sided_geometric_ratio_gt` (arbitrarily large `S / ε` for any `0 < r < 1`, `C > 0`), and
   - `Papers.arxiv_2510_12247.exists_one_sided_power_law_ratio_gt` (arbitrarily large `S / ε` for any `r > 0`, `C > 0`).

   We formalize three sharp repairs that recover the exact stated constants:
   - **Exact decay**: `geometric_l1_l2_ratio_eq` and `geometric_l1_l2_ratio_le` for $|\alpha|_{(k)} = C r^{k-1}$; `powerLaw_l1_l2_ratio_le_zeta`, `tendsto_powerLaw_l1_l2_ratio_zeta`, `tendsto_powerLaw_one_div_log`, and `tendsto_powerLaw_subcritical_div_rpow` for $|\alpha|_{(k)} = C k^{-r}$ across `r > 1`, `r = 1`, and `1/2 < r < 1`.
   - **Consecutive geometric ratio decay**: `l1_le_sqrt_ratio_mul_l2_of_ratio_decay` shows that $|\alpha|_{(k+1)} \le r |\alpha|_{(k)}$ ($0 \le r < 1$) implies $S \le \sqrt{(1 + r) / (1 - r)}\,\varepsilon$ with no pointwise lower bound.
   - **Two-sided decay**: `l1_le_of_two_sided_geometric_decay` and `l1_le_of_two_sided_powerLaw_decay` establish dimension-free bounds with factor $c_2 / c_1$ whenever $c_1 r^{k-1} \le |\alpha|_{(k)} \le c_2 r^{k-1}$ or $c_1 k^{-r} \le |\alpha|_{(k)} \le c_2 k^{-r}$ ($r > 1$).

2. **Clarified conventions and non-asymptotic strengthening.**
   - *Magnitude threshold & nonzero tail*: `main.tex:231` and `main.tex:249` write `α_i ≥ t`, whereas Appendix B (`main.tex:489`) and Appendix C (`main.tex:658`) write `|α_i| ≥ t` and assume nonzero amplitudes (`main.tex:483`). The formalization adopts `t ≤ ‖α i‖` and requires `B.Nonempty` with `∀ j ∈ B, α j ≠ 0` so `S > 0` and `p_m = ‖α m‖ / S > 0` are well-defined.
   - *Normalization factor convention*: Algorithm 1 (`main.tex:260-262`) denotes the inverse norm by `Γ_m = ‖ψ_m‖⁻¹`, whereas Theorem 1 (`main.tex:295-296`, `main.tex:519-521`) denotes the norm by `Γ = ‖ψ_m‖ = √(1 - ε² + S²)` and writes `|ψ̃_m⟩ = Γ⁻¹ |ψ_m⟩`. We adopt Theorem 1's convention (`normFactor`).
   - *Non-asymptotic Theorem 1 bounds*: Exploiting orthogonality of `|ψ_A⟩` and `|m⟩` together with `Γ ≥ 1` (since `ε² ≤ S²`), `randomized_truncation_error_bound_complex` and `randomized_truncation_error_bound` establish the exact non-asymptotic bounds `a ≤ √(c² + 1) ε ≤ (c + 1) ε ≤ (c + 2) ε`, `b = 1 - Γ⁻¹ ≤ (c² / 2) ε²`, and `‖ρ_approx - ρ‖₁ ≤ a² + 2b ≤ 2 c² ε²`, simultaneously covering both the `(c + 1) ε` bound of main-text Theorem 1 (`main.tex:301`) and the `(c + 2) ε` bound of Appendix B (`main.tex:525`) without asymptotic remainders.
   - *Trace norm vs. trace distance*: The source uses the Schatten-1 trace norm `‖ρ - σ‖₁` (`Matrix.traceNorm`), which equals `2 * Cslib.Quantum.traceDistance ρ σ`. Main results are stated directly in `Matrix.traceNorm` to match the source constants verbatim, with `traceDistance` corollaries (`state_mixing_traceDistance_le`, `randomized_truncation_traceDistance_le`).
   - *Normalized vs. unnormalized deterministic cutoff (`main.tex:237-238`)*: The exact overlap `|⟨ψ|ψ̃_A⟩|² = ∑_{i ∈ A} |α_i|²` and trace-norm distance `2 ε` hold for the normalized truncated state `|ψ̃_A⟩ = ‖ψ_A‖⁻¹ |ψ_A⟩` (`cutoff_overlap_sq`, `cutoff_traceNorm_eq`), while the unnormalized truncation `|ψ_A⟩` also satisfies `‖|ψ⟩⟨ψ| - |ψ_A⟩⟨ψ_A|‖₁ ≤ 2 ε` (`cutoff_unnorm_traceNorm_le`).
