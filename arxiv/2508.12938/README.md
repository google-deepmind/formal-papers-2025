# Modified Security Analysis of DIQKD with Random Key Basis (`arXiv:2508.12938v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Sawan Bhattacharyya, Turbasu Chatterjee, Pankaj Agrawal, and Prasenjit Deb, *Modified security analysis of device-independent quantum key distribution with random key basis* ([arXiv:2508.12938](https://arxiv.org/abs/2508.12938), version `arXiv:2508.12938v1`, compiled source `DIQKD_RKB.tex`, 2,510 lines).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external `megatheorem` axioms, and zero open-conjecture hypotheses. Where the compiled source contains statement-level discrepancies, the amended theorems are proved in the core modules and genuine-carrier counterexamples to the unedited source statements are verified in [`Counterexamples.lean`](Papers/arxiv_2508_12938/Counterexamples.lean) and documented in `## Formalization Notes`.

## Formalization Notes

The notes below record nine mathematical discrepancies identified in the compiled source `DIQKD_RKB.tex` (`arXiv:2508.12938v1`), together with compiling genuine-carrier counterexamples and the amended statements formalized under standard Lean axioms.

### Summary

1. **Pinching Property 7 (`DIQKD_RKB.tex`, lines 683–691)**: `f(Λ[ρ]) = Λ[f(ρ)]` fails for `f(t) = t²` on `ρ = |+⟩⟨+|` under computational-basis pinching; repaired via `f(Λ[ρ]) = Λ[f(Λ[ρ])]`.
2. **Negative-CHSH Score Symmetry (`DIQKD_RKB.tex`, line 967)**: `C*_{ℂ^{4×4}}(S) = 0 ∀ S ≤ 0` fails on `[-2√2, -2)` because `C*_{ℂ^{4×4}}(-S) = C*_{ℂ^{4×4}}(S)`; repaired in the Jordan block reduction via the excess-score bound `max(0, S - 2) ≤ ∑ η_{ij} max(0, S_{ij} - 2)`.
3. **First-Quadrant Symmetry (`DIQKD_RKB.tex`, lines 1042–1058, Eq. (C.31))**: Reflecting `φ_B ↦ π - φ_B` alters `twoQubitCHSH` and lowers the fixed-angle optimum at `λ = 0`; the full `[0, π]²` optimum satisfies `cStarTwoQubitFull 𝕜 λ S = min (cStarTwoQubit 𝕜 λ S) (cStarTwoQubit 𝕜 (1 - λ) S)`.
4. **Negated-Maximization SDP Signs (`DIQKD_RKB.tex`, Section 3, Eqs. (3.6) and (3.8); Appendix E–F, lines 1199–1207, 1355–1391)**: Writing `n*(S) = -maximize ...` reverses the sign on positive objectives, and maximizing `λ t₀ + (1 - λ) t₁ + (μ / 2) t₂` over Schur-complement epigraphs is unbounded above.
5. **Gradient-Norm Estimate and Theorem 2 Lipschitz Rate (`DIQKD_RKB.tex`, lines 1259–1331, Eq. (F.14))**: `∇_x g` being `L_φ`-Lipschitz in `φ` does not bound `|g(x, φ₁) - g(x, φ₂)|`, and `μ ‖f(φ₁) - f(φ₂)‖² ≤ 2 L_φ M ‖φ₁ - φ₂‖` does not imply Lipschitz constant `√(2 L_φ M / μ)`; repaired rate is `L_f = L_φ / μ`.
6. **Lemma 8 Unconstrained Gradient Identity (`DIQKD_RKB.tex`, lines 1470–1476)**: `∇_ρ n(ρ) ≠ 0` for every density matrix `ρ` when `μ > 0`; repaired by the constrained variational inequality `0 ≤ Re ⟪∇_ρ n(ρ*), ρ - ρ*⟫`.
7. **Theorem 3 Strict Monotonicity and Linear Taylor Truncation (`DIQKD_RKB.tex`, lines 1564–1585, 1629–1639, Eq. (F.44))**: Fixed-angle optima can be constant rather than strictly monotone (`nStarFrobFixed ℝ 1 μ φ_A 0 0 = μ / 8`), and truncating Taylor series at the midpoint derivative `f'(c)` underestimates convex deviations; repaired via `MonotoneOn`/`AntitoneOn` and the Mean Value Theorem bound `sup |f'| · ε₀`.
8. **Joint CHSH Perturbation and `supp(ρ) ⊆ ran(P₀)` Assumption (`DIQKD_RKB.tex`, Section 3, Eq. (3.23); Appendix F, lines 1783–1830, 2321–2434)**: Joint angle perturbation exceeds `2 t` on `[0, π/2]²` (repaired to `2|ε_A| + 2|ε_B|`, `(2 + √2) ε₀`), and `supp(ρ) ⊆ ran(Q(φ_A) ⊗ I)` implies `|Re Tr(ρ CHSH)| ≤ 2` (repaired unconditionally with `(1 - λ) |ε|`).
9. **Theorem 6 Shift, Logarithm Factor, and Strong-Convexity Modulus (`DIQKD_RKB.tex`, lines 419–450, 2460–2495)**: Unshifted `nStarFrob` exceeds `cStarTwoQubit` when `μ > 16` or `S = 0, μ > 0`, and the exact fixed-angle modulus in `S` is `μ / 16` rather than `μ`; repaired to `(log 2)⁻¹ (nStarFrob 𝕜 λ μ S - μ / 2) ≤ cStarTwoQubit 𝕜 λ S`.

---

### 1. Pinching Property 7 (`DIQKD_RKB.tex`, lines 683–691)

- **Source statement**: Property 7 claims `f(Λ[ρ]) = Λ[f(ρ)]` for any measurable function `f` and state `ρ` (Eqs. (B.17)–(B.18)).
- **Note**: The pinching channel `Λ` commutes with diagonalization in its own projector basis `{P_i}` rather than the eigenbasis of `ρ`, so functional calculus commutes with `Λ` only after pinching: `f(Λ[ρ]) = Λ[f(Λ[ρ])]`.
- **Counterexample**: [`erratum_property7_cfc_pinching_ne`](Papers/arxiv_2508_12938/Counterexamples.lean) takes `ρ = angleProj ℝ (π / 2)` (`|+⟩⟨+|`), computational-basis pinching `P = ![angleProj ℝ 0, 1 - angleProj ℝ 0]`, and `f(t) = t²`, proving `cfc (fun t ↦ t ^ 2) (pinchingChannel P ρ) ≠ pinchingChannel P (cfc (fun t ↦ t ^ 2) ρ)` (`(1/4) • I ≠ (1/2) • I`).
- **Amended formalization**: [`pinchingChannel_cfc_pinchingChannel`](Papers/arxiv_2508_12938/PinchingEntropy.lean), [`re_trace_mul_cfc_pinchingChannel`](Papers/arxiv_2508_12938/PinchingEntropy.lean), and [`relativeEntropyBits_pinchingChannel_eq_sub`](Papers/arxiv_2508_12938/PinchingEntropy.lean) (`eqnB.23`).

### 2. Negative-CHSH Score Symmetry (`DIQKD_RKB.tex`, line 967)

- **Source statement**: Line 967 (Eq. (C.23)) states `C*_{ℂ^{4×4}}(S_{ij}) = 0 ∀ S_{ij} ≤ 0`, while Eq. (C.22) restricts the two-qubit block integral to `S' ∈ [2, 2√2]`.
- **Note**: Local Alice conjugation by `Y ⊗ I` (where `Y = [[0, 1], [-1, 0]]`) negates `twoQubitCHSH 𝕜 φ_A φ_B` while preserving `relEntPinchingCost` via exchanging `Q(θ)` and `I - Q(θ)`. Consequently, `cStarTwoQubit 𝕜 λ (-S) = cStarTwoQubit 𝕜 λ S`, so `cStarTwoQubit 𝕜 λ S` is strictly positive on `[-2√2, -2)`. For the block-pinching lower bound, `|Re Tr(ρ_comm CHSH)| ≤ 2` yields the sub-probability excess-score bound `max(0, S - 2) ≤ ∑_{ij} η_{ij} max(0, S_{ij} - 2)`.
- **Counterexamples**: [`cStarTwoQubit_neg`](Papers/arxiv_2508_12938/Counterexamples.lean) and [`erratum_eqn967_cStar_neg_tsirelson_pos`](Papers/arxiv_2508_12938/Counterexamples.lean), showing `0 < (-S - 2)² / (16 log 2) ≤ cStarTwoQubit 𝕜 λ S` for all `S ∈ [-2√2, -2)`.
- **Amended formalization**: [`excess_score_le_sum_pos_two`](Papers/arxiv_2508_12938/JordanBlockReduction.lean), [`exists_subprob_measure_jordan_reduction`](Papers/arxiv_2508_12938/JordanBlockReduction.lean), and [`le_relEntPinchingCost_of_convex_lower_bound`](Papers/arxiv_2508_12938/JordanBlockReduction.lean).

### 3. First-Quadrant Symmetry (`DIQKD_RKB.tex`, lines 1042–1058, Eq. (C.31))

- **Source statement**: Lines 1042–1044 assert that restricting `φ_A^i, φ_B^j` from `[0, π]` to `[0, π/2]` leaves `CHSH` unchanged in Eq. (C.26) and yields Eq. (C.31).
- **Note**: Reflections such as `φ_B ↦ π - φ_B` flip signs inside `twoQubitCHSH` (for instance `twoQubitCHSH ℝ (π / 2) (π - π / 4) ≠ twoQubitCHSH ℝ (π / 2) (π / 4)`). Moreover, at `λ ≠ 1 / 2`, the fixed-angle optimum `cStarTwoQubitForAngles` can vanish in one quadrant (`φ_B = π`) while remaining strictly positive in the first quadrant (`φ_B = 0`). Over all `(φ_A, φ_B) ∈ [0, π]²`, reflections swap `λ` and `1 - λ`, giving `cStarTwoQubitFull 𝕜 λ S = min (cStarTwoQubit 𝕜 λ S) (cStarTwoQubit 𝕜 (1 - λ) S)`, which coincides with `cStarTwoQubit 𝕜 (1/2) S` at `λ = 1/2`.
- **Counterexample**: [`erratum_eqn102_angle_asymmetry`](Papers/arxiv_2508_12938/Counterexamples.lean).
- **Amended formalization**: [`cStarTwoQubitFull_eq_min`](Papers/arxiv_2508_12938/TwoQubitSymmetry.lean) and [`cStarTwoQubitFull_two_inv`](Papers/arxiv_2508_12938/TwoQubitSymmetry.lean).

### 4. Negated-Maximization SDP Signs (`DIQKD_RKB.tex`, lines 1199–1207, 1355–1391)

- **Source statement**: The negated-maximization SDP formulations (`DIQKD_RKB.tex`, Appendix E, lines 1199–1207; Section 3, Eqs. (3.6) and (3.8); Appendix F, lines 1355–1391) rewrite the infima `n*(S_{ij})` as `-maximize ...` over nonnegative objectives and Schur-complement epigraphs `t_k ≥ ‖ρ_k‖_F²`.
- **Note**: Negating a supremum of a strictly positive quantity yields a negative number (`< 0 < n*(S)`), and maximizing `λ t₀ + (1 - λ) t₁ + (μ / 2) t₂` over `t_k` satisfying lower-bound LMIs `[[t_k, vec(ρ_k)ᴴ], [vec(ρ_k), 1]] ⪰ 0` is unbounded above (`∀ M : ℝ, ...`).
- **Counterexample**: [`erratum_sdp_negated_max_false`](Papers/arxiv_2508_12938/Counterexamples.lean).
- **Amended formalization**: [`nStarTraceNormFixed_eq_sdp`](Papers/arxiv_2508_12938/PinskerFrobenius.lean) and [`nStarFrob_eq_sdp`](Papers/arxiv_2508_12938/PinskerFrobenius.lean).

### 5. Gradient-Norm Estimate Eq. (F.14) and Theorem 2 Lipschitz Rate (`DIQKD_RKB.tex`, lines 1259–1331)

- **Source statement**: Lines 1313–1317 (Eq. (F.14)) claim `|g(f(φ₁), φ₂) - g(f(φ₁), φ₁)| ≤ L_φ ‖f(φ₁)‖ ‖φ₂ - φ₁‖` from `‖∇_x g(x, φ₁) - ∇_x g(x, φ₂)‖ ≤ L_φ ‖φ₁ - φ₂‖`, assume unconstrained interior criticality `∇_x g(f(φ), φ) = 0`, and conclude `L_f = √(2 L_φ M / μ)` (line 1329) from `μ ‖f(φ₁) - f(φ₂)‖² ≤ 2 L_φ M ‖φ₁ - φ₂‖`.
- **Note**: Adding a `φ`-only term `100 φ` leaves `∇_x g` invariant (`L_φ = 0`) while violating Eq. (F.14). Moreover, `μ ‖Δx*‖² ≤ C ‖Δφ‖` yields Hölder-`1/2` continuity rather than Lipschitz continuity with constant `√(2 L_φ M / μ)`, which fails already for `g(x, φ) = x²/2 - 4 φ x` on `K = [-1, 1]` at `φ₁ = 0, φ₂ = 1/4`. Using the variational inequalities directly with strong monotonicity of `∇_x g` yields the exact constrained Lipschitz constant `L_f = L_φ / μ`.
- **Counterexample**: [`erratum_theorem2_and_eqn11_counterexamples`](Papers/arxiv_2508_12938/Counterexamples.lean).
- **Amended formalization**: [`theorem2_minimizer_lipschitz`](Papers/arxiv_2508_12938/OptimizationLipschitz.lean) (`L_f = L_φ / μ`), [`theorem2_minimizer_lipschitz_of_strongConvex_firstOrder`](Papers/arxiv_2508_12938/OptimizationLipschitz.lean), and [`frobPinchingMinimizer_lipschitz_angle`](Papers/arxiv_2508_12938/OptimizationLipschitz.lean).

### 6. Lemma 8 Unconstrained Gradient Identity (`DIQKD_RKB.tex`, lines 1470–1476)

- **Source statement**: Lemma 8 states `∇_ρ n(n*(S_{ij}), (φ_A^i)) = 0` at the optimal density matrix.
- **Note**: Because the feasible set `K` enforces `Tr(ρ) = 1` (and `Tr(ρ CHSH) = S_{ij}`, `ρ ⪰ 0`), every density matrix satisfies `Re ⟪frobPinchingGrad lam mu P0 P1 ρ, ρ⟫_𝕜 ≥ μ / card(dA × dB) > 0` for `μ > 0`, so the gradient never vanishes anywhere on `K`. The first-order optimality condition is the constrained variational inequality `0 ≤ Re ⟪∇_ρ n(ρ*), ρ - ρ*⟫` for all `ρ ∈ K`.
- **Counterexample**: [`erratum_lemma8_grad_ne_zero`](Papers/arxiv_2508_12938/Counterexamples.lean).
- **Amended formalization**: [`lemma8_variational_ineq`](Papers/arxiv_2508_12938/OptimizationLipschitz.lean) and [`lemma8_grad_eq_zero_of_mem_interior`](Papers/arxiv_2508_12938/OptimizationLipschitz.lean).

### 7. Theorem 3 Strict Monotonicity and Linear Taylor Truncation Eq. (F.44) (`DIQKD_RKB.tex`, lines 1564–1585, 1629–1639)

- **Source statement**: Theorem 3 asserts strict monotonicity on segments so interior deviations are strictly less than endpoint deviations, and Eq. (F.44) (cf. Section 3, Eq. (3.19)) bounds `|f(φ) - f(φ_k)|` by `|f'(φ_k)| |φ - φ_k|`.
- **Note**: At `λ = 1, φ_B = 0, S = 0`, `φ_A ↦ nStarFrobFixed ℝ 1 μ φ_A 0 0` equals the constant `μ / 8`, which is not strictly monotone; non-strict monotonicity yields endpoint attainment (`≤`). Furthermore, single-point first-order truncation `|f'(c)| |φ - c|` underestimates convex functions (`f(x) = x²` on `[1/2, 3/2]` gives `|2| · (1/2) = 1 < 5/4 = |9/4 - 1|`); replacing `|f'(c)|` by `sup |f'|` via the Mean Value Theorem gives a valid bound.
- **Counterexample**: [`erratum_theorem3_and_eqn5_56n_counterexamples`](Papers/arxiv_2508_12938/Counterexamples.lean).
- **Amended formalization**: [`theorem3_monotone_sup_deviation_eq_endpoints`](Papers/arxiv_2508_12938/OptimizationLipschitz.lean) and [`pessimistic_error_le_sup_abs_deriv`](Papers/arxiv_2508_12938/OptimizationLipschitz.lean).

### 8. Joint CHSH Perturbation and `supp(ρ) ⊆ ran(P₀)` Assumption (`DIQKD_RKB.tex`, lines 369–385, 1783–1830, 2321–2434)

- **Source statements**: Appendix F (lines 1783–1830; cf. Section 3, Eq. (3.23)) omits the linear joint terms in `CHSH(φ_A + ε_A, φ_B + ε_B) - CHSH(φ_A, φ_B)` and claims `δ_p ≤ 2 ε₀`. Separately, lines 2321–2419 assume `supp(ρ) ⊆ ran(Q(φ_A) ⊗ I)` to deduce `Tr(A₀) = Tr(B₀) = 0` and the resulting Alice-angle Lipschitz bound (lines 2425–2434).
- **Discrepancies**: (a) For `t ∈ (0, 1/2]`, `‖twoQubitCHSH 𝕜 0 (π / 2 - t) - twoQubitCHSH 𝕜 t (π / 2)‖ > 2 t` within `[0, π/2]²`; the valid joint bound is `2|ε_A| + 2|ε_B|` globally and `√2 |ε_A| + 2 |ε_B| ≤ (2 + √2) ε₀` for `φ_B ∈ [0, π/2]`. (b) Any density matrix satisfying `(Q(φ_A) ⊗ I) ρ = ρ` is invariant under the pinching channel `Λ₁`, forcing `|Re Tr(ρ CHSH(φ_A, φ_B))| ≤ 2` (incompatible with CHSH violation `S > 2`). Expressing `‖ρ - Λ_θ[ρ]‖_F²` directly in terms of unitary involutions `(2 Q(θ) - 1) ⊗ I` proves the unconditional bound `|aliceAnglePinchingTerm lam φA ρ - aliceAnglePinchingTerm lam (φA + ε) ρ| ≤ (1 - lam) |ε|`.
- **Counterexamples**: [`l2_opNorm_twoQubitCHSH_joint_counterexample`](Papers/arxiv_2508_12938/AnglePerturbation.lean) and [`erratum_eqnF145_supp_incompatible`](Papers/arxiv_2508_12938/Counterexamples.lean).
- **Amended formalization**: [`l2_opNorm_twoQubitCHSH_sub_joint`](Papers/arxiv_2508_12938/AnglePerturbation.lean), [`abs_re_trace_pinched_twoQubitCHSH_le_two`](Papers/arxiv_2508_12938/ConvexLowerBound.lean), [`abs_aliceAnglePinchingTerm_sub_le`](Papers/arxiv_2508_12938/AnglePerturbation.lean), and [`repaired_epsNet_nStarFrob_ge`](Papers/arxiv_2508_12938/AnglePerturbation.lean).

### 9. Theorem 6 Shift, Logarithm Factor, and Strong-Convexity Modulus (`DIQKD_RKB.tex`, lines 419–450, 2460–2495)

- **Source statement**: Theorem 6 asserts `n*(S)` is `μ`-strongly convex in `S` (line 2476), writes Jensen's inequality with remainder `(μ / 2) Var_η(S')` (line 2484), and concludes `C*(S) ≥ n*(S)` (line 2492).
- **Discrepancies**: (a) On every density matrix `ρ`, `(μ / 2) ‖ρ‖_F² ≤ μ / 2`, whereas `cStarTwoQubit 𝕜 λ S ≤ 2` and `cStarTwoQubit 𝕜 λ 0 = 0`; hence `cStarTwoQubit 𝕜 λ S < nStarFrob 𝕜 λ μ S` whenever `μ > 16` (or `S = 0, μ > 0`). Including both the regularization offset `- μ / 2` and the natural-to-binary logarithm factor `(log 2)⁻¹` gives the sound bound `(Real.log 2)⁻¹ * (nStarFrob 𝕜 lam mu S - mu / 2) ≤ cStarTwoQubit 𝕜 lam S` (and hence `nStarFrob 𝕜 lam mu S - mu / 2 ≤ cStarTwoQubit 𝕜 lam S`). (b) Since `‖twoQubitCHSH 𝕜 φ_A φ_B‖_F = 4`, the fixed-angle optimal value `nStarFrobFixed 𝕜 lam mu φ_A φ_B S` is `(μ / 16)`-strongly convex in `S` (giving remainder `(μ / 32) Var`), not `μ`-strongly convex. At `(0, 0)`, `nStarFrobFixed ℝ λ μ 0 0 S = μ / 8 + (μ / 32) S²` on `[-2, 2]`, confirming `μ / 16` is sharp.
- **Counterexamples**: [`exists_theorem6_unshifted_counterexample`](Papers/arxiv_2508_12938/ConvexLowerBound.lean) and [`erratum_theorem6_exact_modulus_and_jensen`](Papers/arxiv_2508_12938/Counterexamples.lean).
- **Amended formalization**: [`strongConvexOn_nStarFrobFixed`](Papers/arxiv_2508_12938/ConvexLowerBound.lean), [`strongConvexOn_jensen_sum`](Papers/arxiv_2508_12938/ConvexLowerBound.lean), and [`theorem6_cStarTwoQubit_ge_nStarFrob_sub`](Papers/arxiv_2508_12938/ConvexLowerBound.lean).

## Source & Attribution

- **Title**: *Modified security analysis of device-independent quantum key distribution with random key basis*
- **Author(s)**: Sawan Bhattacharyya, Turbasu Chatterjee, Pankaj Agrawal, Prasenjit Deb
- **Copyright**: Copyright © 2025 Sawan Bhattacharyya, Turbasu Chatterjee, Pankaj Agrawal, Prasenjit Deb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.12938 (`arXiv:2508.12938v1`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Normalizations

- **Finite-dimensional registers**: Alice's, Bob's, and Eve's quantum registers are modeled over finite index types (`Fintype`) on `Matrix` density operators (`Matrix.IsDensityMatrix`) and partial traces (`partialTraceLeft`, `partialTraceRight`).
- **Bit-unit entropies**: Upstream `Real.binEntropy`, `Matrix.vonNeumannEntropy`, and `Matrix.relativeEntropy` use natural logarithms; the bit-unit wrappers `binEntropyBits`, `vonNeumannEntropyBits`, and `relativeEntropyBits` divide by `Real.log 2` (`binEntropyBits (1/2) = 1`).
- **Amended statements**: Several source formulas (including Pinching Property 7, negative-CHSH score symmetry, quadrant symmetry on `[0, π]²`, SDP maximization signs, Theorem 2's Lipschitz constant `L_φ / μ`, Lemma 8's constrained variational inequality, Theorem 3 / Taylor truncation, joint angle CHSH perturbation and `supp(ρ) ⊆ ran(P₀)` incompatibility in Appendix F lines 2321–2434, and Theorem 6's `- μ / 2` shift, `(log 2)⁻¹` factor, and `μ / 16` strong-convexity modulus) are proved in their sound amended forms; see `## Formalization Notes`.

## Module Map

| File | Mathematical scope | Key declarations |
|:--- |:--- |:--- |
| [`../arxiv-2508.12938.lean`](Papers/arxiv_2508_12938/) | Top-level module re-export | Imports all 13 submodules |
| [`Protocol.lean`](Papers/arxiv_2508_12938/Protocol.lean) | Protocol parameters, CHSH observable, purification entropy (`Sec. 2`, `App. Sec. 1`) | `asymptoticKeyRate`, `secretFraction`, `generalCHSH`, `condEntropyBits_coherentMeas_eq_delta` |
| [`PinchingChannel.lean`](Papers/arxiv_2508_12938/PinchingChannel.lean) | Pinching channel algebraic & norm properties (`App. Sec. 2`, `Props 1–4`) | `pinchingChannel`, `bipartitePinchingProj`, `traceNorm_pinchingChannel_le` |
| [`PinchingEntropy.lean`](Papers/arxiv_2508_12938/PinchingEntropy.lean) | Repaired Property 7, `eqnB.23`, majorization, DPI (`App. Sec. 2`, `Props 5–6`) | `pinchingChannel_cfc_pinchingChannel`, `relativeEntropyBits_pinchingChannel_eq_sub`, `relativeEntropyBits_pinchingChannel_le`, `IsBinaryProjMeas` |
| [`TwoQubitCHSH.lean`](Papers/arxiv_2508_12938/TwoQubitCHSH.lean) | Angle projectors, Lemma 1 bijection, two-qubit CHSH matrix & norm (`App. Sec. 3`) | `angleProj`, `lemma1_bijOn_Icc`, `twoQubitCHSH`, `l2_opNorm_twoQubitCHSH`, `exists_isDensityMatrix_twoQubitCHSH_eq` |
| [`TwoQubitSymmetry.lean`](Papers/arxiv_2508_12938/TwoQubitSymmetry.lean) | Relative-entropy cost `C*(S)` and `[0, π]² → [0, π/2]²` reduction (`App. Sec. 3`) | `relEntPinchingCost`, `cStar`, `cStarTwoQubit`, `cStarTwoQubitFull_eq_min` |
| [`JordanDecomposition.lean`](Papers/arxiv_2508_12938/JordanDecomposition.lean) | Commuting CHSH bound `≤ 2` and two-projector Jordan decomposition (`eqn45`) | `abs_re_trace_mul_generalCHSH_le_two_of_commute`, `jordan_two_projector_decomp` |
| [`JordanBlockReduction.lean`](Papers/arxiv_2508_12938/JordanBlockReduction.lean) | Bipartite block-pinching reduction (`eqn81`–`eqn89`) and convex lower bound | `exists_subprob_measure_jordan_reduction`, `le_relEntPinchingCost_of_convex_lower_bound`, `cStar_ge_of_convex_lower_bound` |
| [`PinskerFrobenius.lean`](Papers/arxiv_2508_12938/PinskerFrobenius.lean) | Theorem 1 Pinsker, Jensen `eqnD.6`, trace/Frobenius SDPs, Theorem 4, Lemma 10 | `theorem1_modified_pinsker`, `nStarTraceNormFixed_eq_sdp`, `theorem4_frobenius_dual_norm`, `nStarFrob_eq_sdp` |
| [`FrobeniusCalculus.lean`](Papers/arxiv_2508_12938/FrobeniusCalculus.lean) | Smoothness, `μ`-strong convexity, gradient `eqn5.32`, compactness, Lipschitz `∇_ρ n` (`Lemmas 4–7`) | `frobPinchingGrad`, `lemma4_contDiff_frobPinchingObj`, `lemma5_strongConvexOn_frobPinchingObj`, `lemma6_isCompact_chshSlice`, `lemma7_frobPinchingGrad_lipschitz_angle_of_isDensityMatrix` |
| [`OptimizationLipschitz.lean`](Papers/arxiv_2508_12938/OptimizationLipschitz.lean) | Optimality, secant line, amended Theorem 2, Theorem 3, MVT (`Lemmas 8–9`) | `lemma8_variational_ineq`, `lemma9_convex_le_secant`, `theorem2_minimizer_lipschitz`, `frobPinchingMinimizer_lipschitz_angle`, `theorem3_monotone_sup_deviation_eq_endpoints` |
| [`AnglePerturbation.lean`](Papers/arxiv_2508_12938/AnglePerturbation.lean) | CHSH angle perturbation, `Q'(θ)`, repaired `ε`-net error (`Sec. 3.3–3.5`, `App. Sec. 6`) | `l2_opNorm_twoQubitCHSH_sub_joint`, `angleProjDeriv`, `abs_aliceAnglePinchingTerm_sub_le`, `repaired_epsNet_nStarFrob_ge` |
| [`ConvexLowerBound.lean`](Papers/arxiv_2508_12938/ConvexLowerBound.lean) | Fixed-angle `(μ/16)`-strong convexity, amended Theorem 6, analytic key-rate bound (`Sec. 3.6`, `App. Sec. 7`) | `feasibleScores_twoQubitCHSH_eq_Icc`, `strongConvexOn_nStarFrobFixed`, `theorem6_cStarTwoQubit_ge_nStarFrob_sub`, `analyticPinchingLowerBound`, `asymptoticKeyRate_ge_analytic` |
| [`Counterexamples.lean`](Papers/arxiv_2508_12938/Counterexamples.lean) | Disproofs for all 9 `## Formalization Notes` entries & joint Bell-state non-vacuity checks | `erratum_property7_cfc_pinching_ne` through `erratum_theorem6_exact_modulus_and_jensen`, `nonvacuous_bellState_asymptoticKeyRate_pos` |
