# Formalization of `arXiv:2511.03983v1` (*TwIST*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory formalizes the mathematical results of `arXiv:2511.03983v1` (*TwIST: Rigging the
Lottery in Transformers with Independent Subnetwork Training*) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), proving all sound architectural, combinatorial, resource, and
squared-moment results while formally refuting three key claims in Appendix A
(`thm:ffn_scale_factor`, `lma:attn_variance`, and `thm:attn_scale_factor`) and omitting the
un-squared identity in Section 3.4 (`submission.tex:345`) that depends on them.

## Source & Attribution

- **Title**: *TwIST: Rigging the Lottery in Transformers with Independent Subnetwork Training*
- **Author(s)**: Michael Menezes, Barbara Su, Xinze Feng, Yehya Farhat, Hamza Shili, Anastasios Kyrillidis
- **Copyright**: Copyright © 2025 Michael Menezes, Barbara Su, Xinze Feng, Yehya Farhat, Hamza Shili, Anastasios Kyrillidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03983 (`arXiv:2511.03983v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **FFN Expected-Norm Scale Factor (`thm:ffn_scale_factor`, `submission.tex:830-867`, `arXiv:2511.03983v1`)**:
   - *Source statement*: Under i.i.d. zero-mean unit-variance inputs `x ∈ ℝ^{d_model}` and
     He-initialized zero-bias two-layer FFN weights (`fc1 ~ N(0, 2 / d_model)`,
     `fc2 ~ N(0, 1 / d_inner)`), pruning `d_inner` hidden neurons to `d'_inner ≤ d_inner` yields
     `E[‖y'_ffn‖] = √(d'_inner / d_inner) * E[‖y_ffn‖]` for sufficiently large `d_model`.
   - *Mathematical analysis*: The squared-norm relation
     `E[‖y'_ffn‖²] = (d'_inner / d_inner) * E[‖y_ffn‖²]` (`thm:ffn_squared_scale_factor`) holds
     identically for all dimensions (`Papers.arxiv_2511_03983.ffn_squared_scale_factor`).
     However, the proof (`submission.tex:844-867`) replaces `E[‖y‖]` by `√(E[‖y‖²])` for large
     `d_model` by treating the coordinates of `y_ffn` as asymptotically independent. Because all
     output coordinates share the same low-dimensional hidden ReLU vector `z = relu(W x) ∈ ℝ^{d_inner}`,
     the Euclidean norm `‖y_ffn‖` does not concentrate around `√(E[‖y_ffn‖²])` as `d_model → ∞`.
     Specifically, when `d_inner = 2` and `d'_inner = 1`, conditioning on `(W, x)` and using
     rotational invariance over the Gaussian columns of `C^{ffn}` yields
     `E[‖y_ffn‖] = E[√(z₀² + z₁²)] · E[‖c₀‖]` and `E[‖y'_ffn‖] = E[z₀] · E[‖c₀‖]`, leaving a
     strict Jensen gap `E[√((z₀² + z₁²) / 2) - (z₀ + z₁) / 2] ≥ 1 / 3072` scaled by
     `E[‖c₀‖] ≥ (1 / 24) √d_model`.
   - *Formalization*: `Papers.arxiv_2511_03983.ffn_scale_factor_exact_gap_every_dim` establishes
     `(1 / 80000) * √d_model ≤ √(1 / 2) * E[‖y_ffn‖] - E[‖y'_ffn‖]` for every `d_model ≥ 1` on
     `FFNSample d_model 2` (with `Papers.arxiv_2511_03983.ffn_subnet_zero_prob_ge_half` showing
     `P(y'_ffn = 0) ≥ 1 / 2`), and `Papers.arxiv_2511_03983.not_thm_ffn_scale_factor` /
     `Papers.arxiv_2511_03983.not_thm_ffn_scale_factor_general` refute the claim for every
     dimension threshold `D : ℕ`. The exact squared-norm scaling and second-moment preservation
     under `scaleVecOutput` are proved in `Papers.arxiv_2511_03983.ffn_squared_scale_factor` and
     `Papers.arxiv_2511_03983.ffnSubnet_scaleVecOutput_expected_norm_sq`.

2. **Attention Component Variance (`lma:attn_variance`, `submission.tex:913-929`, `arXiv:2511.03983v1`)**:
   - *Source statement*: For `X ∈ ℝ^{N × d_model}` with i.i.d. `N(0, 1)` entries and an independent
     He-initialized zero-bias multi-head attention layer (`W_Q, W_K, W_V ~ N(0, 1 / d_model)`,
     `C_attn ~ N(0, 1 / (H * d_head))`), `Var([Y_attn]_{ij}) = 1 / N` for sufficiently large
     `d_model`.
   - *Mathematical analysis*: The relative variance scaling `lma:attn_subset_out`
     (`Var([Y'_attn]_{ij}) = (H' / H) Var([Y_attn]_{ij})`) holds identically without any uniform
     softmax approximation (`Papers.arxiv_2511_03983.attn_subset_out_variance`). However, the
     proof of `lma:attn_variance` (`submission.tex:922-929`) approximates the softmax attention
     weights by the uniform distribution `1 / N`. At `N = 2` (where `1 / N = 1 / 2`), decomposing
     `w₀ xᵢ + w₁ x_{i'}` shows
     `Var([Y_attn]_{ij}) = 1 / 2 + (1 / (4 d_model)) E[(w₀ - w₁)² ‖x₀ - x₁‖²]`, and the
     non-degeneracy of the scaled dot-product scores keeps `(w₀ - w₁)²` bounded away from `0` on
     an event of uniform positive probability independent of `d_model`, yielding
     `Var([Y_attn]_{ij}) ≥ 1 / 2 + 1 / 4000000` for every `H ≥ 1`, `d_head ≥ 1`, and `d_model ≥ 1`.
   - *Formalization*: `Papers.arxiv_2511_03983.attn_variance_exact_gap_N2` proves this uniform
     lower bound on `AttnSample H 2 d_model d_head`, and
     `Papers.arxiv_2511_03983.not_lma_attn_variance` /
     `Papers.arxiv_2511_03983.not_lma_attn_variance_forall_heads` formally refute `lma:attn_variance`.

3. **Multi-Head Attention Expected-Norm Scale Factor (`thm:attn_scale_factor`, `submission.tex:931-945`, `arXiv:2511.03983v1`)**:
   - *Source statement*: For `X ~ N(0, I)` and an `H`-head attention layer reduced to `H' ≤ H`
     heads, `E[‖[Y'_attn]_i‖] = √(H' / H) * E[‖[Y_attn]_i‖]`.
   - *Mathematical analysis*: While the squared-norm relation
     `E[‖[Y'_attn]_i‖²] = (H' / H) * E[‖[Y_attn]_i‖²]` (`thm:attn_squared_scale_factor`) holds
     identically (`Papers.arxiv_2511_03983.attn_squared_scale_factor`), the un-squared norm claim
     again invokes `E[‖·‖] ≈ √(E[‖·‖²])` for large `d_model` (`submission.tex:938-945`). At
     `N = 2`, `H = 2`, `H' = 1`, `d_head = 1`, and every `d_model ≥ 1`, the scalar head outputs
     `A₀, A₁` remain non-concentrated as `d_model → ∞` with
     `P(|A₀| ≥ 1 ∧ |A₁| ≤ 1 / 5) ≥ 1 / 46080000`, producing a strict Jensen gap
     `√(1 / 2) E[‖[Y_attn]_i‖] - E[‖[Y'_attn]_i‖] ≥ (1 / 12000000000) √d_model`.
   - *Formalization*: `Papers.arxiv_2511_03983.attn_scale_factor_exact_gap_every_dim` proves this
     linear-in-`√d_model` separation on `AttnSample 2 2 d_model 1`, and
     `Papers.arxiv_2511_03983.not_thm_attn_scale_factor` /
     `Papers.arxiv_2511_03983.not_thm_attn_scale_factor_castLE` formally refute
     `thm:attn_scale_factor`. The exact squared-norm scaling and second-moment preservation under
     `scaleSubnetOutput` are proved in `Papers.arxiv_2511_03983.attn_squared_scale_factor` and
     `Papers.arxiv_2511_03983.mhaSubnet_scaleSubnetOutput_expected_norm_sq`.

4. **Exact Proofs of `lma:ffn_variance` and `lma:attn_subset_out` Without Asymptotic Approximations**:
   - In `submission.tex:823`, the proof of `lma:ffn_variance` invokes the Central Limit Theorem for
     large `d_model` to treat pre-activations as Gaussian. Because the He-initialized first-layer
     weights `W^{ffn}` are already i.i.d. centered Gaussians independent of `x`, each pre-activation
     has an exact sign-symmetric distribution (`Papers.arxiv_2511_03983.identDistrib_neg_sum_mul`),
     so `Papers.arxiv_2511_03983.ffn_variance` establishes `Var([y_ffn]_i) = 1` identically for
     every `d_model ≥ 1` and `d_inner ≥ 1`.
   - Similarly, `Papers.arxiv_2511_03983.attn_subset_out_variance` establishes
     `Var([Y'_attn]_{ij}) = (H' / H) Var([Y_attn]_{ij})` identically across all dimensions by
     exchangeability of the `H` i.i.d. attention heads, without the uniform-softmax approximation
     used in `submission.tex:899`.

5. **Architecture, Joint Non-Vacuity Witnesses, Diagrams, and Scope**:
   - All declarations live inside `namespace Papers.arxiv_2511_03983` on canonical
     `PaperLib.NumericalAnalysis.Transformer.{Architecture,Diffusion}`,
     `PaperLib.NumericalAnalysis.NeuralNetwork.Operations`, `TauCeti`, and `Mathlib` carriers.
   - Joint satisfiability of all standing hypotheses is established on canonical product Gaussian
     spaces via `Papers.arxiv_2511_03983.exists_ffn_he_init_nonvacuous`,
     `Papers.arxiv_2511_03983.exists_mha_he_init_nonvacuous`, and the concrete layer witness
     `Papers.arxiv_2511_03983.exists_preLNTransformerLayer_nonvacuous`.
   - Downstream results not formalized (depending on `thm:ffn_scale_factor`, `lma:attn_variance`,
     and `thm:attn_scale_factor`): the un-squared expected-norm identity
     `E[‖y'‖] = √(N_sub / N_full) E[‖y‖]` in Section 3.4 ("Correcting Activation Shift",
     `submission.tex:345`). The valid squared-norm counterparts under activation scaling are proved in
     `Papers.arxiv_2511_03983.ffnSubnet_scaleVecOutput_expected_norm_sq` and
     `Papers.arxiv_2511_03983.mhaSubnet_scaleSubnetOutput_expected_norm_sq`.
   - Figure 1 (`_images/TwIST_Systems_Diagram.png`) and Figure 3 (`_images/TwISTVariants.pdf`) were
     inspected alongside Sections 3–4; empirical evaluation sections (`sec:experiments`,
     `sec:additional_experiments`, Figures 2 and 4–10) contain experimental benchmarks and plots
     with no formal mathematical claims.

## Module Map

| Module | Contents & Correspondence (`submission.tex`, `arXiv:2511.03983v1`) |
| :--- | :--- |
| [Papers/arxiv-2511.03983.lean](Papers/arxiv_2511_03983/) | Public root re-exporting all seven modules in `Papers.arxiv_2511_03983` |
| [Defs.lean](Papers/arxiv_2511_03983/Defs.lean) | `PreLNTransformerLayer`, `ffnSubnet`, `mhaSubnet`, `scaleSubnetOutput`, `scaleVecOutput`, He initialization & input predicates (`sec:notation`, `sec:subnet_generator`, `sec:twist_variants`) |
| [SubnetBlueprint.lean](Papers/arxiv_2511_03983/SubnetBlueprint.lean) | Algorithm 1 (`alg:gen_subnet`, `submission.tex:268-301`), aggregator (`submission.tex:329-333`), memory ratio (`submission.tex:360-361`), Masked TwIST equivalence (`submission.tex:380-390`), Appendix C param/memory/comm formulas (`submission.tex:997-1007`) |
| [RandomMoments.lean](Papers/arxiv_2511_03983/RandomMoments.lean) | `lma:pre_activation` (`submission.tex:719-740`), `lma:post_activation` (`submission.tex:742-756`), Gaussian linear-combination laws, ReLU symmetry, Paley-Zygmund & tail tools |
| [FFNScaling.lean](Papers/arxiv_2511_03983/FFNScaling.lean) | `thm:ffn_squared_scale_factor` (`submission.tex:758-777`), `lma:ffn_subset_out` (`submission.tex:779-799`), `lma:ffn_variance` (`submission.tex:801-828`), `ffnSubnet_scaleVecOutput_expected_norm_sq`, non-vacuity (`exists_ffn_he_init_nonvacuous`), and refutation of `thm:ffn_scale_factor` |
| [AttentionScaling.lean](Papers/arxiv_2511_03983/AttentionScaling.lean) | `thm:attn_squared_scale_factor` (`submission.tex:869-888`), `lma:attn_subset_out` (`submission.tex:890-911`, proved identically without uniform-softmax approximation), `mhaSubnet_scaleSubnetOutput_expected_norm_sq`, and joint non-vacuity witnesses (`exists_mha_he_init_nonvacuous`, `exists_preLNTransformerLayer_nonvacuous`) |
| [AttentionCounterexamples.lean](Papers/arxiv_2511_03983/AttentionCounterexamples.lean) | Quantitative two-token variance excess `attn_variance_exact_gap_N2` and formal refutation `not_lma_attn_variance` / `not_lma_attn_variance_forall_heads` (`lma:attn_variance`, `submission.tex:913-929`) |
| [AttentionNormCounterexample.lean](Papers/arxiv_2511_03983/AttentionNormCounterexample.lean) | Quantitative norm gap `attn_scale_factor_exact_gap_every_dim` and formal refutation `not_thm_attn_scale_factor` / `not_thm_attn_scale_factor_castLE` (`thm:attn_scale_factor`, `submission.tex:931-945`) |
