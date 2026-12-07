# Formalization of `arXiv:2510.22421v1`: *Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer strictly to the compiled LaTeX body of Sayantan Choudhury and Nicolas Loizou, *Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems*, `arXiv:2510.22421v1` (`main.tex`, lines 1–2116). Each numbered item below pairs a discrepancy in a stated formula or proof inequality with a compiling Lean 4 counterexample on genuine intended-domain operators and a proved amended theorem in `namespace Papers.arxiv_2510_22421`.

### Statement and Proof-Step Discrepancies

#### 1. Corollary 3.3 (`\label{corollary:1symm_strongmonotone}`, `main.tex` lines 446–453; Appendix D.2 lines 1545–1601)

- **Note**: Equation `\eqref{corollary:1symm_strongmonotone_eq1}` omits outer `max 0` and integer ceiling `⌈·⌉` brackets, omits handling of the `L₁ = 0` regime (where `log(0)` arises), and in Term II writes `2 L₁ ‖x₀ - x_*‖² / (ζ² L₀)` instead of `2 L₁² ‖x₀ - x_*‖² / (ζ² L₀²)`. In Appendix D.2, line 1581 writes `‖F(x_k)‖² ≤ L₀ / L₁` where `‖F(x_k)‖ ≤ L₀ / L₁` (i.e. `‖F(x_k)‖² ≤ L₀² / L₁²`) is required in line 1588 so that `γ_k = ν / (L₀ + L₁ ‖F(x_k)‖) ≥ ν / (2 L₀)`.
- **Lean counterexample (`Papers.arxiv_2510_22421.corStrongMono1_literal_disproof` in `StronglyMonotoneCor.lean`)**: Take `E = ℝ`, `F(x) = L₀ x` (`x_* = 0`), `L₁ = 1`, `x₀ = 20`, `A = 1 + 20 exp(20)`, `L₀ = (ν² / (800 A²)) exp(ν / A)` (with `μ = L₀ > 0` and `1 - 4ν - 2ν² exp(2ν) = 0`), and `ε = 400 exp(-ν)`. All hypotheses of Corollary 3.3 hold, and the literal Term I + Term II expression equals `K = 3` (`2 + 1`), yet `‖x_4 - 0‖² > ε`.
- **Amended formalization (`Papers.arxiv_2510_22421.strongMono_alpha1_iter_complexity` in `StronglyMonotoneCor.lean`)**: Proves `‖x_{K+1} - x_*‖² ≤ ε` with `kPrime = if L₁ = 0 then 0 else Nat.ceil (max 0 (log ((2 L₁² ‖x₀ - x_*‖²) / (ζ² L₀²)) / (ζ μ)))` and `K = Nat.ceil (max 0 ((2 L₀ / (ν μ)) log (‖x₀ - x_*‖² / ε))) + kPrime`.

#### 2. Theorem 3.6 (`\label{theorem:1symm_monotone_noexp}`, `main.tex` lines 482–489; Appendix D.3 lines 1739–1781)

- **Note**: The iteration threshold is stated non-strictly as `K + 1 ≥ 2 L₁² ‖x₀ - x_*‖² / ν²`. When equality holds, the denominator `ν √(K + 1) - √2 L₁ ‖x₀ - x_*‖` equals zero, so the displayed quotient is undefined classically (and evaluates to `0` under Lean's totalized division while `‖F(x_k)‖` remains strictly positive).
- **Lean witness (`Papers.arxiv_2510_22421.thmMono1Noexp_eq_denominator_zero` in `Monotone.lean`)**: Take `E = ℝ`, `F = id`, `L₀ = 1`, `L₁ = 1`, `x_* = 0`, `x₀ = ν / √2` (where `ν exp(ν) = 1 / √2`), and `K = 0`. Equality `K + 1 = 2 L₁² ‖x₀ - x_*‖² / ν²` holds, the denominator vanishes, and `0 < min_{0 ≤ k ≤ K} ‖F(x_k)‖`.
- **Amended formalizations (`Monotone.lean`)**: `Papers.arxiv_2510_22421.mono_alpha1_noexp_mul_rate` proves the cleared-product inequality `(ν √(K + 1) - √2 L₁ ‖x₀ - x_*‖) * min_{0 ≤ k ≤ K} ‖F(x_k)‖ ≤ √2 L₀ ‖x₀ - x_*‖` under `≥`, and `Papers.arxiv_2510_22421.mono_alpha1_noexp_rate` proves the division bound under the strict assumption `2 L₁² ‖x₀ - x_*‖² / ν² < K + 1`.

#### 3. Theorem 3.7 proof step (`\label{theorem:alpha01}`, Appendix D.3 line 1830 of `main.tex`)

- **Note**: In the lower bound for `γ_k` at `main.tex` line 1830, factoring out `2 √2` from `2^(3(1 - α) / 2)` yields `2^(-3α / 2)`, which is written in the manuscript as `2^(-3 / 2)` (dropping `α`). Because `2^(-3α / 2) > 2^(-3 / 2)` whenever `α < 1`, the literal intermediate lower bound on `γ_k` does not hold in general.
- **Lean counterexample (`Papers.arxiv_2510_22421.mono_alpha01_step_bound_disproof` in `Mono01Disproof.lean`)**: Take `E = ℝ`, `α = 1 / 10`, `L₀ = 0`, `L₁ = 1`, `F(y) = (9 / 10)^(10 / 9) |y|^(1 / 9) y`, `x_* = 0`, and `x₀ = 1`. Then `F` is monotone and `(1 / 10)`-symmetric `(0, 1)`-Lipschitz with `F(0) = 0`, yet `stepMono01 F α L₀ L₁ x₀ < 1 / claimedMono01Denom α L₀ L₁ ‖x₀ - x_*‖`.
- **Amended and partial literal formalizations (`Monotone.lean`)**: `Papers.arxiv_2510_22421.mono_alpha01_rate` proves Theorem 3.7 for all `α ∈ (0, 1)` with `2^(-3α / 2)` (together with the sharper coefficient `64 / 7` instead of `16` in `mono_alpha01_rate_sharp`). Moreover, because `(8 / √7) 2^(-3α / 2) ≤ 4 · 2^(-3 / 2)` holds for `3 / 4 ≤ α < 1`, the literal convergence bound printed in Theorem 3.7 (`main.tex` lines 495–498) holds verbatim on `[3 / 4, 1)` (`Papers.arxiv_2510_22421.mono_alpha01_rate_claimed_of_ge`). No claim is made here regarding whether a monotone operator with `α < 3 / 4` violates the final `16`-coefficient convergence inequality of Theorem 3.7.

#### 4. Theorem 3.9 (`\label{theorem:weak_minty_alpha01}`, `\eqref{eq:restriction_rho_alpha}`, `main.tex` lines 520–529; Appendix D.4 lines 1898–1954)

- **Note**: The literal statement of Theorem 3.9 has two missing factors:
  1. Both `\eqref{eq:restriction_rho_alpha}` and the convergence numerator write `2^(-3 / 2)` instead of `2^(-3α / 2)` in front of `K₂^(1 - α)`.
  2. The convergence numerator writes `4 * (...) * ‖x₀ - x_*‖²` instead of `8 √2 * (...) * ‖x₀ - x_*‖²` (in Appendix D.4, line 1928 writes `2` rather than `2 √2` in `γ_k`, line 1938 writes `2 ‖x₀ - x_*‖²` on the right-hand side instead of `4 ‖x₀ - x_*‖²` after clearing `γ_k Δ / 4`, and line 1952 drops the `2 √2` factor arising from `1 / (γ Δ)`).
- **Lean counterexample (`Papers.arxiv_2510_22421.weakMinty_alpha01_literal_disproof` in `WeakMinty01Disproof.lean` and `WeakMinty01Op.lean`)**: Take `E = EuclideanSpace ℝ (Fin 2)`, `F(x) = (‖x‖² / (‖x‖⁴ + 1)) • J x` where `J(x₁, x₂) = (-x₂, x₁)`, `α = 1 / 100`, `L₀ = 0`, `L₁ = 1`, `ρ = 0`, `x_* = 0`, and `x₀ = (2, 0)`. All hypotheses of Theorem 3.9 hold (`IsAlphaSymL0L1`, `IsWeakMinty 0 0 F`, and positive literal `Δ_α`), yet at `K = 400`, `min_{0 ≤ k ≤ 400} ‖F(x̂_k)‖² ≥ 218 / 1000 > 215 / 1000` strictly exceeds the literal displayed upper bound.
- **Amended formalizations (`WeakMinty.lean`)**: `Papers.arxiv_2510_22421.weakMinty_alpha01_rate_repaired` and `Papers.arxiv_2510_22421.weakMinty_alpha01_rate` prove the exact inequality with `2^(-3α / 2)` in both `repairedWeakMinty01Delta` and the numerator `8 √2 (K₀ + (K₁ + 2^(-3α / 2) K₂^(1 - α)) M_α) ‖x₀ - x_*‖² / (Δ_α (K + 1))` for all `α ∈ (0, 1)`.

### Minor Typographical Notes (Non-Falsifying)

- **Table 1 (`main.tex` line 296)**: Footnote tag `(2)` is attached to the `α ∈ (0, 1)` strongly monotone row, matching the general note `(2)` about `K₀, K₁, K₂`, while `(1)` labels the convergence measure.
- **Appendix C, Example 3 (`main.tex` lines 1110, 1145–1146, 1250–1251, 1257) and Example 4 (line 1295)**:
  - Lines 1145–1146 swap `B w₂` and `-Bᵀ w₁` in the rightmost column vector (`B w₁`, `-Bᵀ w₂`); the preceding vector and subsequent equations use the correct order.
  - Line 1110 (and Section 2.2 line 399) writes exponent `(2p² - 1) / p²`, whereas the proof at lines 1250–1251 obtains `(2p² - 1) / (2p²)` (both are valid since `2^((2p² - 1)/(2p²)) ≤ 2^((2p² - 1)/p²)`, and our formalization proves the sharp `(2p - 1) / (2p)` bound as well as `(2p² - 1) / p²`).
  - Lines 1257 and 1295 write `(1 / (p + 1)) · (t^(p+1) / t)` when evaluating `‖F(tw₁, 0) - F(0, 0)‖ / ‖(tw₁, 0)‖ = t^p / t = t^(p - 1)`, which still tends to `∞` as `t → ∞` for `p > 1`.
- **Appendix C, Example 5 (`main.tex` line 1347)**: Missing `\nabla` on `g(w₂) - g(v₂)` inside the norm; subsequent lines retain `∇g`.
- **Appendix D.4 (`main.tex` lines 1923, 1928, 1938, 1952)**: Line 1923 cites `\eqref{eq:alpha=1}` instead of `\eqref{eq:alpha(0,1)}`; line 1928 writes `2` instead of `2√2`; line 1938 has factor `2` in `2‖x₀ - x_*‖² / (K + 1)`; line 1952 writes `‖F(x_k)‖²` instead of `‖F(x̂_k)‖²`.

## Source & Attribution

- **Title**: *Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems*
- **Author(s)**: Sayantan Choudhury, Nicolas Loizou
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2510.22421 (`arXiv:2510.22421v1`, 2025-10-25); arXiv math.OC (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory provides a Lean 4 (`v4.36.0`, `module` system) formalization of Sayantan Choudhury and Nicolas Loizou, *Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems* (`arXiv:2510.22421v1`, `main.tex`). All definitions, theorems, examples, counterexamples, and non-vacuity witnesses live inside `namespace Papers.arxiv_2510_22421` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

**Scope notes**:
- All theoretical content of Sections 1–3 and Appendices B–F is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`IsMonotoneOperator`, `IsStronglyMonotoneOperator`, `MonotoneEquation.saddleOperator`, `MonotoneEquation.minPrefixVal`, `TauCeti.hasFDerivAt_norm_rpow_of_ne`, `LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero`, `TauCeti.le_mul_exp_of_le_add_mul_integral`).
- Four compiled statements/proof steps in `arXiv:2510.22421v1` require repairs for literal truth (Corollary 3.3, Theorem 3.6 boundary `=`, Theorem 3.7 proof line 1830, and Theorem 3.9). Each has a compiling counterexample on genuine intended-domain operators and a proved amended theorem; see `## Formalization Notes`.
- Section 5 empirical plots, step-size grid searches, and runtime trajectory measurements (`Figures 1–5`) are numerical benchmark runs outside theorem-proving scope, while the underlying analytical min-max models (`\eqref{eq:min_max_cubic_Rd}` and `\eqref{eq:globalforsaken}`) and their convexity/monotonicity/Nash properties (Appendix F) are formalized in `CubicSaddleRd.lean`.

## Module Structure & Source Correspondence

Root entry point: [Papers/arxiv_2510_22421.lean](Papers/arxiv_2510_22421/).

| Paper location | Mathematical content | Lean module | Main declarations |
|:--- |:--- |:--- |:--- |
| Sec. 1, Assumptions 1–3, `\eqref{eq:extragradient}`, Prop. 3.1 constants | `IsAlphaSymL0L1On`, `IsAlphaSymL0L1`, `IsWeakMinty`, EG iterations, `K₀/K₁/K₂`, step rules, root existence | `Defs.lean` | `IsAlphaSymL0L1`, `IsAlphaSymL0L1On`, `IsWeakMinty`, `extragradientIter`, `propK0`, `propK1`, `propK2`, `alphaNormBound`, `stepAlpha1`, `stepStrongMono01`, `stepMono01`, `exists_root_*` |
| App. B | Inner-product/AM-GM identities, 2×2 max eigenvalue, quadratic Jacobian norm, power-gradient `C¹` + `(τ₀, τ₁)`-smoothness, `L_q` norm equivalence | `TechLemmas.lean` | `two_mul_inner_eq`, `neg_norm_sq_le_neg_half_add_sq`, `add_le_sqrt_two_mul_sqrt_sq_add_sq`, `symm2x2_maxEigenvalue_eq`, `quadSaddleJacobian_opNorm`, `norm_fderiv_grad_rpow_le`, `contDiff_rpow_smul_self`, `lpNorm_le_*`, `rpow_add_rpow_le_*` |
| App. B `\label{lemma:reform_integration}` | Segment-wise Lipschitz/integrability & integral equivalence `\eqref{eq:reform_integration}` | `SegmentIntegral.lean` | `IsAlphaSymL0L1.lipschitzOn_line`, `IsAlphaSymL0L1.intervalIntegrable_line`, `isAlphaSymL0L1_iff_integral` |
| Sec. 3, Prop. 3.1 | Exponential bound (`α = 1`, `\eqref{eq:alpha=1}`) & `α ∈ (0, 1)` bound (`\eqref{eq:alpha(0,1)}`) | `PropEquiv.lean` | `IsAlphaSymL0L1.norm_sub_le_exp`, `IsAlphaSymL0L1.norm_sub_le_exp_right`, `IsAlphaSymL0L1.norm_sub_le_alpha` |
| App. D.2–D.4 one-step machinery | `μ ≤ L₀ + L₁ ‖F x‖^α`, `μ ≤ L₀`, one-step EG lemmas (`\eqref{eq:strong_monotone_EG}`, `\eqref{eq:monotone_EG}`, weak Minty), step-size Lipschitz control | `OneStep.lean` | `mu_le_L0_add_mul_rpow_of_isAlphaSymL0L1`, `mu_le_L0_of_eq_zero`, `extragradient_strongMono_oneStep`, `extragradient_mono_oneStep`, `extragradient_weakMinty_oneStep`, `stepAlpha1_sq_norm_sub_le`, `stepMono01_sq_norm_sub_le` |
| Sec. 2.1, Thm. 2.1, `\eqref{eq:jacobian}` | Equivalence with `‖J(x)‖ ≤ L₀ + L₁ ‖F(x)‖^α` and 2×2 block saddle Jacobian | `EquivFormulation.lean` | `isAlphaSymL0L1_iff_norm_fderiv_le`, `norm_fderiv_eq_singularValues_zero`, `isAlphaSymL0L1_saddleOperator_iff_norm_fderiv_le`, `saddleGradientOp`, `fderiv_saddleGradientOp_apply` |
| Sec. 2.2 & App. C, Examples 1, 2, 4 | Logistic regression, `(u₁², u₂²)`, and decoupled power min-max | `ExamplesPower.lean` | `logisticLoss`, `logisticGrad`, `isAlphaSymL0L1_logisticGrad`, `sqPairOp`, `isAlphaSymL0L1_sqPairOp`, `powerDecoupledSaddleOp`, `isAlphaSymL0L1_powerDecoupledSaddleOp`, `not_lipschitz_*` |
| Sec. 2.2 & App. C, Examples 3, 5, 6 | Coupled power min-max, bilinearly coupled bounded-domain saddle, `N`-player game | `ExamplesGames.lean` | `skewBlockCLM`, `powerCoupledSaddleOp`, `isAlphaSymL0L1_powerCoupledSaddleOp_sharp`, `isAlphaSymL0L1_powerCoupledSaddleOp`, `bilinearDomain`, `bilinearSaddleOp`, `isAlphaSymL0L1On_bilinearSaddleOp`, `multiplayerGradOp`, `isAlphaSymL0L1_multiplayerGradOp` |
| Sec. 1 `\eqref{eq:min_max_cubic}` & App. E.2 | Exact 2D cubic saddle Jacobian spectral norm and `(10, 10)`-Lipschitzness | `CubicSaddle.lean` | `cubicSaddleOp`, `cubicSaddleOp_hasFDerivAt`, `cubicSaddleOp_norm_fderiv_eq`, `cubicSaddleOp_norm_fderiv_le`, `isAlphaSymL0L1_cubicSaddleOp`, `not_lipschitz_cubicSaddleOp` |
| Sec. 3.1, Thms. 3.2 & 3.4 | Strongly monotone linear convergence (`α = 1` and `α ∈ (0, 1)`) | `StronglyMonotone.lean` | `strongMono_alpha1_rate`, `strongMono_alpha01_rate` |
| Sec. 3.1, Cor. 3.3 | Repaired iteration complexity eliminating `exp(L₁ ‖x₀ - x_*‖)` + literal counterexample | `StronglyMonotoneCor.lean` | `strongMono_alpha1_iter_complexity`, `corStrongMono1_literal_disproof` |
| Sec. 3.2, Thms. 3.5, 3.6, 3.7 | Monotone sublinear convergence (`α = 1`, no-exp mul/div forms & `=` witness, repaired `α ∈ (0, 1)` & `[3/4, 1)` bound) | `Monotone.lean` | `mono_alpha1_rate`, `mono_alpha1_noexp_mul_rate`, `mono_alpha1_noexp_rate`, `thmMono1Noexp_eq_denominator_zero`, `mono_alpha01_rate_sharp`, `mono_alpha01_rate`, `mono_alpha01_rate_claimed_of_ge` |
| App. D.3, line 1830 | Counterexample to Theorem 3.7 proof step-size denominator lower bound | `Mono01Disproof.lean` | `mono_alpha01_step_bound_disproof` |
| Sec. 3.3, Thms. 3.8 & 3.9 | Local convergence for weak Minty operators (`α = 1` and repaired `α ∈ (0, 1)`) | `WeakMinty.lean` | `weakMinty_alpha1_rate`, `weakMinty_alpha01_rate_repaired`, `weakMinty_alpha01_rate` |
| Sec. 3.3, Thm. 3.9 counterexample | Planar radial rotation operator and literal Theorem 3.9 counterexample at `K = 400` | `WeakMinty01Op.lean`, `WeakMinty01Disproof.lean` | `wmCounterExOp`, `wmCounterExOp_isAlphaSymL0L1`, `wmCounterExOp_weakMinty`, `weakMinty_alpha01_literal_disproof` |
| Sec. 5 & App. F (`\eqref{eq:min_max_cubic_Rd}`, `\eqref{eq:globalforsaken}`) | Hilbert cubic saddle convexity-concavity/monotonicity/unique equilibrium & GlobalForsaken Nash equilibrium/non-monotonicity | `CubicSaddleRd.lean` | `cubicSaddleRdObj`, `cubicSaddleRdOp`, `convexOn_cubicSaddleRdObj`, `concaveOn_cubicSaddleRdObj`, `isMonotoneOperator_cubicSaddleRdOp`, `cubicSaddleRdOp_eq_zero_iff`, `globalForsaken_isGlobalNash`, `not_isMonotoneOperator_globalForsakenOp` |
| Sec. 3 joint non-vacuity | Concrete `ℝ²` intended-domain joint witnesses for Theorems 3.2–3.9 and Corollary 3.3 | `JointWitnesses.lean` | `thmStrongMono1_joint_witness`, `corStrongMono1_joint_witness`, `thmStrongMono01_joint_witness`, `thmMono1_and_noexp_joint_witness`, `thmMono01_joint_witness`, `thmWeakMinty1_joint_witness`, `thmWeakMinty01_joint_witness` |
