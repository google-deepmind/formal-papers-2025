# Formalization of `arXiv:2510.24489v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file documents mathematical discrepancies found in the compiled LaTeX source of
`arXiv:2510.24489v2` (*"Nonlinear forward-backward-half forward splitting with momentum for
monotone inclusions"* by Liqian Qin, Yuchao Tang, and Jigen Peng; file
`nonlinearFBHF20251028_1_.tex`). Each error below is accompanied
by a machine-checked counterexample satisfying the source paper's standing assumptions and by
the corresponding amended theorem formalized in `Papers.arxiv_2510_24489`.

---

### 1. Theorem 3.2 (L564–571) and Eq. (42) (L632): Missing Uniform Positivity `t > 0`, `0 ≤ κ + ν`, Step-Size Condition `γ β / 2 ≤ 1 - L_k`, and Subscript/Star Typos

- **Compiled Location**: `nonlinearFBHF20251028_1_.tex`, Theorem 3.2 (L564–571), Eq. (42) (L632),
  and Eq. (43) (L638).
- **Issue**:
  1. Theorem 3.2 omits the positivity and sign hypotheses `0 < t`, `0 ≤ κ + ν` (when paired with
     `γ_k ≥ γ`, `0 ≤ κ + ν` implies `γ β / 2 ≤ 1 - L_k`, yielding uniform
     `(1 - L_k) ‖x_{k+1} - x*‖_S^2` coercivity). Without `0 < t` and `0 ≤ κ + ν`, Assumption 3.1,
     `ρ`-strong monotonicity of `A` w.r.t. `S`, and `γ_k < ε_1⁻¹` can all hold while `{x_k}`
     diverges exponentially.
  2. In Theorem 3.2's statement (L568), `m` appears in place of `ρ`, and in Eqs. (42) and (43)
     (L632, L638), `x` appears in place of `x^*`.
- **Counterexample**: [`counterexample_unrepaired_thm_3_2`](Papers/arxiv_2510_24489/DeterministicConvergence.lean) on
  `H = ℝ` with `S = Id`, `A x = {x / 10}` (`ρ = 1 / 10`), `B = 0` (`μ = 1`), `C x = 10 x`
  (`β = 10`), `M_k x = x`, `γ_k = 1`, `L_k = 1 / 2`, `ε_1 = 1 / 2`, `ε_2 = 1`, `x_0 = 1`,
  `u_0 = 0`: every hypothesis of un-amended Theorem 3.2 holds, `zer(A + B + C) = {0}`, yet
  `x_k = (-90 / 11)^k`, which diverges and does not converge to `0`.
- **Formalization**: [`detX_rLinear_convergence_of_stronglyMonotone_A`](Papers/arxiv_2510_24489/DeterministicConvergence.lean)
  explicitly includes `0 < t` and the per-step bounds `0 ≤ κ + ν`,
  `t * (1 + L_k / ε₂) ≤ 2 γ_k ρ (1 - γ_k ε₁)`, and `t * (L_k (ε₂ + 1)) ≤ κ + ν`, deriving
  `γ β / 2 ≤ 1 - L_k` and proving both the exact `S`-norm decay bound and standard-norm
  `R`-linear convergence with factor `1 / √(1 + t)`.

---

### 2. Section 3.2 Metric Shift (L561–562): `ρ Id` Shift Fails When `S ≠ Id` (Must Be `ρ S`)

- **Compiled Location**: `nonlinearFBHF20251028_1_.tex`, Section 3.2 remark (`L561–562`).
- **Issue**: Line 561–562 claims that when `B` is `ρ`-strongly monotone w.r.t. `S`, one may
  equivalently shift the operator sum by a multiple of the identity,
  `A + B = (A + ρ Id) + (B - ρ Id)`, without affecting maximal monotonicity or monotonicity of
  `B - ρ Id`. When `S ≠ Id`, `B` can be `ρ`-strongly monotone w.r.t. `S` while `B - ρ Id` is
  not monotone (and `A + ρ Id` need not be `ρ`-strongly monotone w.r.t. `S`).
- **Counterexample**: [`counterexample_unrepaired_sec_3_2_shift`](Papers/arxiv_2510_24489/DeterministicConvergence.lean)
  on `H = ℝ` with `S = (1 / 2) • Id ≠ Id`, `B x = (1 / 2) x`, and `ρ = 1`: `S ∈ 𝒫(H)` and `B`
  is `1`-strongly monotone w.r.t. `S` (since `⟨B x - B y, x - y⟩ = (1 / 2) (x - y)^2 =
  1 · ‖x - y‖_S^2`), yet `B - 1 • Id = -(1 / 2) Id` violates monotonicity (`⟨-(1/2) 1, 1⟩ < 0`).
- **Formalization**: [`threeOpSum_shift_metric`](Papers/arxiv_2510_24489/DeterministicConvergence.lean),
  [`isMaximalMonotone_opAdd_smul_metric`](Papers/arxiv_2510_24489/DeterministicConvergence.lean),
  [`isStronglyMonotoneWrt_opAdd_smul_metric`](Papers/arxiv_2510_24489/DeterministicConvergence.lean),
  [`isMonotoneOperator_sub_smul_metric`](Papers/arxiv_2510_24489/DeterministicConvergence.lean), and
  [`detX_rLinear_convergence_of_stronglyMonotone_B`](Papers/arxiv_2510_24489/DeterministicConvergence.lean) shift
  by `ρ • S` instead of `ρ • Id`, preserving maximal monotonicity of `A + ρ S`, `ρ`-strong
  monotonicity w.r.t. `S` of `A + ρ S`, monotonicity and `(μ + ρ)`-Lipschitzness w.r.t. `S` of
  `B - ρ S`, and `R`-linear convergence.

---

### 3. Lemma 4.1 (Eq. (47), L720–734, L737) and Theorem 4.1 (Eq. (64), L875–905): `λ ≥ 0` Must Be `0 ≤ λ ≤ 1`, Misplaced `-γ L_k θ` Coefficient, and Supermartingale Failure Under Eq. (64)

- **Compiled Location**: `nonlinearFBHF20251028_1_.tex`, Lemma 4.1 (L720–734), Eq. (47) (L727–730),
  proof line L737, and Theorem 4.1 (Eq. (64), L875–905).
- **Issue**:
  1. Lemma 4.1 assumes only `λ ≥ 0` (L724) together with `p ∈ (0, 1]`. When `λ > 1`, the
     convexity identity in Eq. (52) / Eq. (62) fails and the conditional Lyapunov descent
     inequality (Eq. (47)) can be strictly violated with positive probability.
  2. Even when `0 ≤ λ ≤ 1`, Eq. (47) (L729–730) places `-γ L_k θ` on
     `‖y_k - x_k‖_S^2` instead of on `‖y_k - ω_k‖_S^2`. In the proof (Eqs. (53)–(56)), the
     term `-2 γ ⟨u_{k+1}, S⁻¹ B_{ξ_k} y_k - S⁻¹ B_{ξ_k} ω_k⟩` comes from
     `x_{k+1} - y_k = γ S⁻¹ (B_{ξ_k} ω_k - B_{ξ_k} y_k)`, whose expectation is bounded by
     `γ L_k θ (‖y_k - x̄_k‖_S^2 + ‖y_k - ω_k‖_S^2) ≤ γ L_k θ (λ ‖y_k - x_k‖_S^2 + (2 - λ) ‖y_k - ω_k‖_S^2)`.
     Placing the extra `γ L_k θ` on `‖y_k - x_k‖_S^2` rather than `‖y_k - ω_k‖_S^2` admits counterexamples to
     Eq. (47) even for `λ ∈ [0, 1]`.
  3. Theorem 4.1 (L884–885) retains the un-repaired coefficients from
     Eq. (47) as Eq. (64) and asserts at L905 that Lemma 4.1 plus
     Eq. (64) make `Γ_k(x*)` satisfy Lemma 2.4, i.e., the
     almost-supermartingale inequality `E_k[Γ_{k+1}(x*)] ≤ Γ_k(x*)` (with descent terms).
     Under Eq. (64) alone (without the repaired `γ L_k θ` subtraction in `c₂`),
     even `E_1[Γ_2(0)] ≤ Γ_1(0)` is false with positive probability, so the proof of Theorem 4.1
     via `Γ_k` fails (while whether weak a.s. convergence `x_k ⇀ x̄ ∈ Ω*` still holds under
     exact Eq. (64) via an alternative multi-step Lyapunov construction remains open).
  4. Line L737 also writes `(B + C) x_k` instead of `(B + C) ω_k`, whereas Algorithm 4.1 (L666)
     and Eq. (48) (L740) correctly use `(B + C) ω_k`.
- **Counterexamples**:
  - [`counterexample_unrepaired_lemma_4_1_lam_gt_one`](Papers/arxiv_2510_24489/StochasticCounterexamples.lean): on
    `(H = ℝ, StochSampleSpace 1)` with `p = 1 / 2` and `λ = 2 > 1`, `E_1[Γ_2(0)]` strictly
    exceeds the right-hand side of Eq. (47) on the positive-probability event
    `δ_0 = false` (`P{δ_0 = false} = 1 / 2 > 0`).
  - [`counterexample_unrepaired_lemma_4_1_lam_in_Icc`](Papers/arxiv_2510_24489/StochasticCounterexamples.lean): on
    `(H = ℝ, StochSampleSpace 1)` with `λ = 1 / 4 ∈ [0, 1]`, Eq. (47) as stated
    strictly fails on the positive-probability event `δ_0 = false`.
  - [`counterexample_unrepaired_thm_4_1_lyapunov`](Papers/arxiv_2510_24489/StochasticThm41Counterexample.lean): on
    `(H = WithLp 2 (ℝ × ℝ), StochSampleSpace 1)` with `S = Id`, `A = N_K` (half-space),
    `B = (39 / 50) J`, `C = 0`, `M_0 = Id`, `M_{k+1} = Id - (1 / 10) J` (`L_0 = 0`,
    `L_{k+1} = 1 / 10`), `p = 1 / 2`, `λ = 6 / 25 ∈ [0, 1]`, `γ = 1`, `β = 1 / 1000`, all
    hypotheses of Assumption 4.1 and exact Eq. (64) hold uniformly (`c₁_paper(k) ≥
    241 / 12500 > 1 / 100 = ε` and `c₂_paper(k) = 791 / 50000 > 1 / 100 = ε` for all `k ≥ 1`),
    yet on `δ_0 = false` (`P{δ_0 = false} = 1 / 2 > 0`), `E_1[Γ_2(0)] > Γ_1(0)` strictly
    (`3163233 / 282031250 > 0`), giving a counterexample to the supermartingale claim invoked at L905.
- **Formalization**: [`stochLyapunov_condExp_succ_le`](Papers/arxiv_2510_24489/StochasticConvergence.lean) and
  [`stochX_weak_ae_convergence`](Papers/arxiv_2510_24489/StochasticConvergence.lean) assume `0 ≤ λ ≤ 1` and the
  repaired step-size condition placing `-γ L_k θ` on `‖y_k - ω_k‖_S^2`:
  `λ - L_{k-1} - λ (γ L_k θ + L_k) ≥ ε` and
  `1 - λ - γ^2 θ^2 - γ β / 2 - γ L_k θ - (1 - λ) (γ L_k θ + L_k) ≥ ε`.

---

### 4. Theorem 4.2 (Eq. (66), Eqs. (68)–(79), L920–1105): Missing `_S` Subscript in Eq. (66), Non-Strict / Zero-Boundary Degeneracy in Step-Size Parameters, and `ρ` vs `μ` Mismatch

- **Compiled Location**: `nonlinearFBHF20251028_1_.tex`, Theorem 4.2 (L920–938), Eq. (66) (L928),
  and Eqs. (68)–(79) (L941–1104).
- **Issue**:
  1. Eq. (66) (L928) asserts `(1 - p - L_k) E‖x_{k+1} - x*‖^2 ≤ ...` using the
     unweighted Hilbert norm `‖·‖` rather than the `S`-induced metric norm `‖·‖_S` (also missing
     the `_S` subscript in Eq. (71) at L969 and `*` on `x` in the subsequent convergence-rate
     inequalities at L1091, L1098). When `S` is a scalar multiple smaller than `Id` (for instance `S = (1 / 10) Id`),
     the weighted residual `(1 - p - L_k) E‖x_{k+1} - x*‖_S^2` satisfies the bound while the
     unweighted `(1 - p - L_k) E‖x_{k+1} - x*‖^2` exceeds `E[Γ_1(x*)] / (1 + c / (2 L))^k`.
  2. Theorem 4.2 (L924) allows boundary values `L_k ≥ 0`, `α ≥ 0`, and
     `L_k + α ≤ (1 - √p) / 4`, while dividing by `L_k` in `γ = min {√p / (2 θ), p / β, α / (L_k θ)}`
     and in the second branch of `c` (L933); when `α = 0` (`γ = 0`) Assumption 4.1(v) fails and
     `c = 0`; and at the upper boundary `L_k + α = (1 - √p) / 4`, `c = 0` so the contraction
     factor `1 / (1 + c / (2 L))` equals `1` (giving no `R`-linear decay `< 1` and failing
     convergence of the bound to `0` on nonzero solutions). Moreover, `L_k` must be uniformly
     bounded by `L_0` (`0 < L_0`, `L_k ≤ L_0`) so `γ` and `c` are `k`-independent constants.
  3. Theorem 4.2 states "`B` is `ρ`-strongly monotone" (L924) while using `μ` in `c` (L933) and
     throughout Eq. (68) and the subsequent proof inequalities (L941–1046). (Note: the paper's third branch
     `L p (1 - √p - 4 (L_0 + α)) / (2 (1 - p) (4 + p) + 2 p L_0 (ε_3 + 1))` equals
     `2 L (p (1 - √p) / 4 - p (L_0 + α)) / ((1 - p) (4 + p) + p L_0 (ε_3 + 1))` algebraically
     and holds verbatim in the repaired proof under the strict interior assumption
     `0 < L_0`, `0 < α`, `L_0 + α < (1 - √p) / 4`.)
- **Counterexamples**:
  - [`counterexample_unrepaired_thm_4_2_norm`](Papers/arxiv_2510_24489/StochasticCounterexamples.lean): on
    `(H = ℝ, StochSampleSpace 1)` with `S = (1 / 10) • Id`, `p = 1 / 4`, `L_0 = 1 / 100`,
    `α = 1 / 100`, `L = 2`, `ε_3 = 1`, `γ = 5 / 2`, all amended hypotheses hold with `c > 0`,
    yet `(1 - p - L_0) E‖x_2 - x*‖^2 > 1 / 3 > 1 / 6 ≥ E[Γ_1(x*)] / (1 + c / (2 L))`.
  - [`counterexample_unrepaired_thm_4_2_rate`](Papers/arxiv_2510_24489/StochasticCounterexamples.lean): genuine
    probability-space boundary witnesses on `(H = ℝ, StochSampleSpace 1)` showing `c = 0` and
    `(1 + c / (2 L))⁻¹ = 1` at `L_0 + α = (1 - √p) / 4` (with `StochAssumption4_1`, `L_0 > 0`,
    `α > 0`, and positive initial energy `0 < E[Γ_1(0)]`) and `γ = 0` at `α = 0`.
- **Formalization**: [`stochX_rLinear_convergence`](Papers/arxiv_2510_24489/StochasticLinearConvergence.lean) assumes uniform
  bound `L_k ≤ L_0` with `0 < L_0`, `0 < α`, strict interior bound `L_0 + α < (1 - √p) / 4`,
  `ε_3 > 0`, `L ≥ (3 - p) / 2`, and `γ = min (√p / (2 θ)) (min (p / β) (α / (L_0 θ)))`, uses
  consistent `ρ` and the exact third branch `c > 0` from L933–934, and proves both
  `(1 - p - L_0) E‖x_{k+1} - x*‖_S^2 ≤ E[Γ_1(x*)] / (1 + c / (2 L))^k` and geometric `L²(P)` +
  `P`-a.s. strong convergence of `x_k` to the unique solution `x*`.

---

### 5. Implicit Well-Posedness and Expectation Clarifications (Assumption 4.1(v) and Theorem 4.2, Eq. (66))

- **Compiled Location**: `nonlinearFBHF20251028_1_.tex`, Assumption 4.1(v) (L715) and Theorem 4.2
  (Eq. (66), L928).
- **Clarification**:
  1. Assumption 4.1(v) states `L_k ≥ 0` whereas Assumption 3.1(v) states `L_k ∈ [0, 1)`. The
     formalization (`StochAssumption4_1`) includes `L_k < 1` (matching Assumption 3.1(v)) so that
     `(M_k + A)^{-1}` is globally single-valued and well-posed for every `k`.
  2. Eq. (66) (L928) omits the outer expectation `E[...]` around the random numerator
     `(1 - p)‖x_1 - x*‖_S^2 + ‖ω_1 - x*‖_S^2 + d_1 = Γ_1(x*)`. The formalization
     (`stochX_rLinear_convergence`) writes `E[Γ_1(x*)]` explicitly.

## Source & Attribution

- **Title**: *Nonlinear forward-backward-half forward splitting with momentum for monotone inclusions*
- **Author(s)**: Liqian Qin, Yuchao Tang, Jigen Peng
- **Copyright**: Copyright © 2025 Liqian Qin, Yuchao Tang, Jigen Peng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.24489 (`arXiv:2510.24489`, pinned version `arXiv:2510.24489v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, remarks,
and operator-splitting applications of Liqian Qin, Yuchao Tang, and Jigen Peng, *"Nonlinear
forward-backward-half forward splitting with momentum for monotone inclusions"* (`arXiv:2510.24489v2`,
compiled source `nonlinearFBHF20251028_1_.tex`).

- **Namespace**: `Papers.arxiv_2510_24489`
- **Scope**:
  - **Sections 1–4**: All definitions, metric-operator and warped-resolvent preliminaries,
    Combettes–Pesquet stochastic quasi-Fejér lemma (Lemma 2.4), Proposition 3.1, Algorithms 3.1 and
    4.1, Remarks 3.1(i)–(iv) and 4.1(i)–(ii), Lemma 3.1, Theorem 3.1, Amended Theorem 3.2 (with
    the Section 3.2 metric-shift counterexample and repair), Amended Lemma 4.1, Repaired
    Theorem 4.1, and Amended Theorem 4.2 are formalized with full proofs, along with canonical
    infinite-product measure constructions and genuine-carrier counterexamples/repairs for all
    compiled mathematical discrepancies documented in `## Formalization Notes`.
  - **Section 5**: All mathematical operator properties of the primal-dual saddle-point
    formulations (Sections 5.1–5.2: maximal monotonicity of `∂ f × N_K`, `N_{C₁} × N_K`, and
    `A + B₁`; monotonicity, Lipschitz constants, and half-splittings of `saddleSkewOp` and
    `affineSaddleSkewOp`; cocoercivity of `leastSquaresPrimalOp` and `covariancePrimalOp`) are
    formalized together with non-degenerate joint witnesses. MATLAB implementation benchmarks,
    timing/iteration tables (`Table 1`, `Table 2`), and empirical portfolio sparsity plots
    (`Figure 1`) in Section 5 are experimental observations outside the scope of mathematical
    theorem proving.

## Module Map

| File | Contents & Compiled Paper Locations |
|:--- |:--- |
| `Papers/arxiv_2510_24489.lean` | Root module re-exporting all 11 submodules |
| `Papers/arxiv_2510_24489/Defs.lean` | Metric operators `𝒫(ℋ)`, `S⁻¹`, generalized Cauchy–Schwarz (Eq. (11)), three-point identity (Eq. (12)), parallel-sum primal-dual reduction (Eqs. (2)–(3)), Definitions 2.1–2.3, Lemmas 2.1–2.3 |
| `Papers/arxiv_2510_24489/WarpedResolvent.lean` | Structured sum `A + B + C`, maximal monotonicity (`isMaximalMonotone_threeOpSum`), Assumption 3.1, Proposition 3.1, warped resolvent `(M_k + A)⁻¹`, Algorithm 3.1 (Eq. (15)) |
| `Papers/arxiv_2510_24489/DeterministicConvergence.lean` | Lyapunov function `Φ_k` (Eq. (16)), Lemma 3.1, Theorem 3.1, Remark 3.1(i)–(iv) (Eq. (33)), counterexample to un-amended Theorem 3.2, Amended Theorem 3.2, Section 3.2 metric-shift counterexample and repair (`ρ S` vs `ρ Id`) |
| `Papers/arxiv_2510_24489/SaddlePointApplications.lean` | Section 5.1–5.2 primal-dual operator theory (constrained optimization and portfolio optimization saddle-point formulations) and non-degenerate deterministic witnesses |
| `Papers/arxiv_2510_24489/StochasticPreliminaries.lean` | Warped-resolvent continuity, separable simultaneous convergence, Combettes–Pesquet Lemma 2.4, finite-sum inclusion (Eq. (9)), Remark 4.1(i)–(ii), Algorithm 4.1 (Eq. (44)), Assumption 4.1, Lyapunov `Γ_k` (Eq. (46)) |
| `Papers/arxiv_2510_24489/StochasticRegularity.lean` | Jensen Lipschitzness of `B`, strong adaptedness and `L²(P)` integrability of Algorithm 4.1 iterates, conditional variance/Bernoulli identities (Eqs. (59)–(60)), `Γ_k` lower bound (Eq. (65)) |
| `Papers/arxiv_2510_24489/StochasticProductSpace.lean` | Infinite-product probability space (`ℕ → Fin N × Bool`), `StochAssumption4_1.of_finiteSum`, non-degenerate stochastic witnesses (`exists_joint_stoch_thm_4_1_and_4_2_witness`) |
| `Papers/arxiv_2510_24489/StochasticConvergence.lean` | Amended Lemma 4.1 (Eq. (47)), strongly monotone Eq. (69), Amended Theorem 4.1 |
| `Papers/arxiv_2510_24489/StochasticCounterexamples.lean` | Counterexamples to un-amended Lemma 4.1 (`λ > 1` and `λ ∈ [0, 1]` misplaced `γ L_k θ`) and un-amended Theorem 4.2 (`‖·‖²` vs `‖·‖_S²` and boundary `c = 0` rate) |
| `Papers/arxiv_2510_24489/StochasticThm41Counterexample.lean` | Counterexample to un-amended Theorem 4.1 Lyapunov supermartingale descent (`E_1[Γ_2(0)] > Γ_1(0)` under exact Eq. (64)) |
| `Papers/arxiv_2510_24489/StochasticLinearConvergence.lean` | Amended Theorem 4.2 (Eq. (66)) with exact third branch `c > 0` |
| `## Formalization Notes` | Compiled `arXiv:2510.24489v2` formalization notes, disproofs, and amended theorem statements |
