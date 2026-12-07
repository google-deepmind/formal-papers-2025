# Traveling-Wave Solutions for a Higher-Order Boussinesq System (`arXiv:2502.15106`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the traveling-wave existence theory, variational ground-state analysis, and spectral discretization identities for the one-dimensional fifth-order Boussinesq system, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Traveling-wave solutions for a higher-order Boussinesq system: existence and numerical analysis*
- **Author(s)**: Roberto de A. Capistrano-Filho, Juan Carlos Muñoz, José R. Quintero
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2502.15106 (`arXiv:2502.15106v3`, compiled TeX `5-KdV-existence-numerics-R2.tex`, posted 2025-11-15)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2502_15106/` reside in `namespace Papers.arxiv_2502_15106` on canonical Sobolev and Hilbert space carriers (`H2R := TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2` and `EnergySpace := WithLp 2 (H2R × H2R)`):

- **Main existence result (Theorem 1.1)**: For `a, c < 0`, `b, a₂, b₂, c₂ > 0`, `0 < |ω| < min {1, -a/b, -c/b, a₂/b₂, c₂/b₂}`, and `C²` potentials `F : ℝ⁴ → ℝ` satisfying conditions `(a)`–`(c)`, every minimizing sequence on the Nehari manifold `M_ω = {u ≠ 0 : P_ω(u) = 0}` admits a translated subsequence converging strongly in `H²(ℝ) × H²(ℝ)` to a nontrivial ground-state traveling wave (`theorem_1_1_existence`, `nonempty_groundStateSet`).
- **Variational & concentration-compactness chain (Section 2)**: Potential estimates (Lemma 2.1), model nonlinearities Examples `(a)`–`(c)`, quadratic energy coercivity and Nehari infimum characterization (Remark 2.2, Lemma 2.3, Remark 2.4), constrained critical-point Euler–Lagrange theorem (Theorem 2.5), minimizing sequence bounds (Lemma 2.6), exclusion of vanishing via 1D Lions vanishing and Agmon's inequality (Lemma 2.7), smooth cutoff splitting (Lemma 2.8), exclusion of dichotomy via strict subadditivity `S(ω) < S^λ(ω) + S^{1-λ}(ω)` (Lemma 2.9), and ground-state dependence on `ω` (Lemma 2.10).
- **Spectral scheme identities (Section 3)**: Exact Fourier symbol matrix invertibility and Cramer's rule, homogeneous Petviashvili stabilizing factors, Crank–Nicolson/θ-scheme denominator positivity and algebraic elimination, and the non-homogeneous example `F(q, r, s, t) = (q⁴ + s⁴)/4 + q r² + s t²`.
- **Statement discrepancies**: Five compiled statement discrepancies in `5-KdV-existence-numerics-R2.tex` (`arXiv:2502.15106`) are documented under `## Formalization Notes` below and proved via compiling counterexamples on `H²(ℝ) × H²(ℝ)` in `Papers/arxiv_2502_15106/Errata.lean` and `Papers/arxiv_2502_15106/ErrataExamples.lean`, alongside repaired theorems in `ModelExamples.lean`, `QuadraticAndInfimum.lean`, and `GroundStateProperties.lean`.
- **Numerical experiments**: Discrete FFT grid simulations, the finite-mode cosine-collocation / Newton-iteration numerical setup (Subsection 3.2), and empirical solitary-wave profile plots in Section 3 (Figures 1–10) are computational experiments outside the analytical theorem statements.

## Formalization Notes

All references below are to the compiled LaTeX source `5-KdV-existence-numerics-R2.tex` (`arXiv:2502.15106`, posted 2025-11-15). Each item is accompanied by a compiling counterexample on `EnergySpace = H²(ℝ) × H²(ℝ)` in `Papers/arxiv_2502_15106/Errata.lean` or `Papers/arxiv_2502_15106/ErrataExamples.lean` and a repaired statement proved in the main formalization modules.

1. **Remark 2.2 (`5-KdV-existence-numerics-R2.tex:416`) — Swapped `|a|` and `|c|` in the second sum of squares**:
   - *Printed statement*: The second sum-of-squares decomposition of `I_ω(ψ, v)` prints `(√|c| v' - (b ω / √|c|) ψ')² + (|a| - b² ω² / |c|) (ψ')²`, placing `|a|` and `|c|` in the positions matching `(v')²` and `(ψ')²` from line 409 rather than swapped to match `I_ω(ψ, v) = ∫ [ ... - c (ψ')² - a (v')² - 2 ω b ψ' v' ... ] dx`.
   - *Counterexample*: For admissible parameters `a = -1`, `b = 1`, `c = -2`, `a₂ = b₂ = c₂ = 1`, and `ω = 1/2` (satisfying `0 < |ω| < omegaMax = 1`, `|ω| < √(ac)/b`, and `|ω| < √(a₂c₂)/b₂`), on `u = (e^{-x²}, 0) ∈ H²(ℝ) × H²(ℝ)` the printed line-416 integral equals `‖e^{-x²}‖_{H²}²`, whereas `I_ω(u) = ‖e^{-x²}‖_{H²}² + ∫ (∂_x e^{-x²})² dx > ‖e^{-x²}‖_{H²}²` (`Papers.arxiv_2502_15106.printedRemark22SecondRHS`, `Papers.arxiv_2502_15106.erratum_remark_2_2_second_counterexample`).
   - *Repaired formulation*: Swapping `|a|` and `|c|` in the first-derivative terms yields an exact identity equal to `I_ω(ψ, v)` (`Papers.arxiv_2502_15106.remark_2_2_second_repaired` in `Papers/arxiv_2502_15106/QuadraticAndInfimum.lean`).

2. **Remark 2.4 (`5-KdV-existence-numerics-R2.tex:513`) — Unshifted action `J_ω` in the homogeneous infimum characterization**:
   - *Printed statement*: Remark 2.4 writes `S(ω) = inf { J_ω(Ψ) ; Ψ ≠ 0, P_ω(Ψ) ≤ 0 }` using the unshifted functional `J_ω(Ψ) = (1/2) I_ω(Ψ) - K(Ψ)`, immediately noting `J_ω(Ψ) = (p / (2(p + 2))) I_ω(Ψ)` (which holds where `P_ω(Ψ) = 0`, whereas `J_{ω,p}(Ψ) = J_ω(Ψ) - (1/(p+2)) P_ω(Ψ) = (p / (2(p + 2))) I_ω(Ψ)` holds identically in the homogeneous case).
   - *Counterexample*: For `a = -2`, `b = 2`, `c = -2`, `a₂ = b₂ = c₂ = 2`, `ω = 1/2`, and the `4`-homogeneous potential `F(q, r, s, t) = (q⁴ + s⁴)/4` (`p = 2`), we have `S(ω) > 0`, while scaling `t • u` as `t → ∞` drives `J_ω(t • u) = (t²/2) I_ω(u) - t⁴ K(u) → -∞` inside `{Ψ ≠ 0 : P_ω(Ψ) ≤ 0}` (`Papers.arxiv_2502_15106.erratum_remark_2_4_unbounded_below`).
   - *Repaired formulation*: Replacing `J_ω` by `J_{ω,p}` yields `S(ω) = inf { (p / (2(p + 2))) I_ω(Ψ) ; Ψ ≠ 0, P_ω(Ψ) ≤ 0 }` (`Papers.arxiv_2502_15106.lemma_2_3_ii`, `Papers.arxiv_2502_15106.remark_2_4_Sω_eq_inf_Iω` in `Papers/arxiv_2502_15106/QuadraticAndInfimum.lean`).

3. **Lemma 2.10 (ii) (`5-KdV-existence-numerics-R2.tex:844`) — Wave-speed interval `[ω₁, ω₂] ⊂ (0, 1)` exceeding `omegaMax`**:
   - *Printed statement*: Item (ii) states that if `0 < ω₁ < ω₂ < 1` and `(ψ, v) ∈ G_ω`, then `I_{2,ω}(ψ, v)` is uniformly bounded on `[ω₁, ω₂]` (and line 854 similarly writes `0 < ω < 1`), omitting the standing upper threshold `omegaMax = min {1, -a/b, -c/b, a₂/b₂, c₂/b₂}`.
   - *Counterexample*: For `a = -1`, `b = 2`, `c = -1`, `a₂ = 1`, `b₂ = 2`, `c₂ = 1`, we have `omegaMax = 1/2 < 1`. On `[1/4, 3/4] ⊂ (0, 1)`, at `ω = 3/4 > omegaMax` the quadratic form `I_{3/4}` loses coercivity (`I_{3/4}(φ, φ) < 0` for `φ(x) = e^{-x²}`) and `J_{3/4, p}` is unbounded below on `{u ≠ 0 : P_{3/4}(u) ≤ 0}` (`Papers.arxiv_2502_15106.erratum_lemma_2_10_ii_outside_omegaMax`).
   - *Repaired formulation*: Restricting to `0 < ω₁ < ω₂ < omegaMax` preserves uniform coercivity `M₁(ω₂)` on `[ω₁, ω₂]` (since `M₁(ω)` is antitone in `|ω|`, rather than `M₁(ω₁)`) and yields the uniform bound on `|I_{2,ω}(ψ, v)|` (`Papers.arxiv_2502_15106.lemma_2_10_ii_abs_le`, `Papers.arxiv_2502_15106.lemma_2_10_ii_repaired` in `Papers/arxiv_2502_15106/GroundStateProperties.lean`).

4. **Lemma 2.10 (iii) (`5-KdV-existence-numerics-R2.tex:846`, `908–920`) — Differentiability of `S(ω)` and uniqueness of `I₂(ψ, v)` on `G_ω`**:
   - *Printed statement*: Item (iii) asserts that for every `(u, v) ∈ G_ω`, `S'(ω) = -I₂(u, v)`, deducing from one-sided envelope bounds at `ω₁ < ω₂` that `(S')⁻(ω₂) ≥ -I₂(u^{ω₂}, v^{ω₂})` and `(S')⁺(ω₁) ≤ -I₂(u^{ω₁}, v^{ω₁})` without assuming differentiability of `S` at `ω` or showing that `I₂` is single-valued across `G_ω`.
   - *Counterexample*: For `a = c = -1`, `b = a₂ = b₂ = c₂ = 1`, `ω = 1/2` (satisfying `0 < |ω| < omegaMax = 1`), and the asymmetric `4`-homogeneous potential `F(q, r, s, t) = ((q + s)⁴ + 9 (q - s)⁴)/4` (`p = 2`), the ground-state set `G_{1/2}` contains two ground states `u₁ = (3/√2) diagPlus(g₀)` and `u₂ = √(3/2) diagMinus(g₀)` with `I₂(u₁) = c₀ > 0` and `I₂(u₂) = -(1/3) c₀ ≠ c₀` (where `c₀ = 9 S(0) > 0`), so `ω' ↦ S(ω')` is not differentiable at `ω = 1/2` (`Papers.arxiv_2502_15106.quarticAsymF`, `Papers.arxiv_2502_15106.erratum_lemma_2_10_iii_nondifferentiable`).
   - *Repaired formulation*: The envelope inequality `S(ω₁) ≤ S(ω₂) + (ω₂ - ω₁) I₂(u₂) + o(|ω₂ - ω₁|)` holds for every ground state `u₂ ∈ G_{ω₂}` (`Papers.arxiv_2502_15106.lemma_2_10_iii_envelope_upper` in `Papers/arxiv_2502_15106/GroundStateProperties.lean`), and whenever `ω' ↦ S(ω')` is differentiable at `ω`, `HasDerivAt (fun ω' ↦ Sω ... ω' F) (-I₂ b b₂ u) ω` holds for every `u ∈ G_ω` (`Papers.arxiv_2502_15106.lemma_2_10_iii_hasDerivAt_of_differentiableAt`, `Papers.arxiv_2502_15106.lemma_2_10_iii_deriv_of_differentiableAt`).

5. **Section 2 Example (c) (`5-KdV-existence-numerics-R2.tex:401`) — Homogeneity exponents `(p + 1)`, `(q + 1)`, and omitted regularity/sign hypotheses**:
   - *Printed statement*: Example (c) writes `F(u, ∂_x u, v, ∂_x v) = F_1(u, ∂_x u) + F_1(v, ∂_x v)` with `F_1 = F_2 + F_3`, taking `F_2` to be `(p + 1)`-homogeneous and `F_3` to be `(q + 1)`-homogeneous for `0 < p < q` (without explicitly stating `C²` regularity or sign/nontriviality assumptions on `F_2, F_3`), and asserts that `F` satisfies the structural assumptions `(a)`–`(c)`.
   - *Counterexamples*:
     - Under `(p + 1)`/`(q + 1)` homogeneity, taking `p = 1`, `q = 3`, `F₂(z₀, z₁) = z₀²`, and `F₃(z₀, z₁) = z₀⁴` gives `F(w) = w₀² + w₀⁴ + w₂² + w₂⁴`, which is `C²`, vanishes at `0`, and satisfies `(c)`, yet fails both `(a)` (for every `p' > 0`, as `t → 0⁺` along `(t, 0, 0, 0)`) and `(b)` (at `w = 0`, where `D²F(0)(e₀, e₀) = 2 > 0`) (`Papers.arxiv_2502_15106.erratum_example_c_deg_one_plus_p`).
     - Even with `(p + 2)`/`(q + 2)` homogeneity (`p = 2`, `q = 4`), omitting `0 ≤ F₃` allows `F₂(z) = z₀⁴`, `F₃(z) = -z₀⁶`, which is `C²` and satisfies `(b)` and `(c)` (for small `t > 0`) yet fails `(a)` for every `p' > 0` (`Papers.arxiv_2502_15106.erratum_example_c_deg_two_plus_p_neg_F3`).
     - Likewise, with `(p + 2)`/`(q + 2)` homogeneity and `0 ≤ F₃`, omitting nontrivial positivity allows `F₂(z) = -z₀⁴`, `F₃(z) = 0`, which is `C²` and satisfies `(a)` and `(b)` yet violates `(c)` (`K(u) ≤ 0` everywhere; `Papers.arxiv_2502_15106.erratum_example_c_deg_two_plus_p_nonpos`).
   - *Repaired formulation*: Shifting the homogeneity exponents to `(p + 2)` and `(q + 2)` (matching line 387's `(p + 2)`-homogeneous remark and Esfahani–Levandosky [2021]) and adding `ContDiff ℝ 2` on `F₂, F₃`, `0 ≤ F₃`, and nontriviality `(∃ z₀, 0 < F₃ z₀) ∨ ((∀ z, 0 ≤ F₂ z) ∧ ∃ z₀, 0 < F₂ z₀)` recovers `ContDiff ℝ 2 F`, `F 0 = 0`, and assumptions `(a)`–`(c)` (`Papers.arxiv_2502_15106.F_exC_satisfies_assumptions` and witness `Papers.arxiv_2502_15106.example_c_nonvacuity_witness` in `Papers/arxiv_2502_15106/ModelExamples.lean`).

## Module Map

- `Papers/arxiv_2502_15106.lean` — Root export module re-exporting all submodules below.
- `Papers/arxiv_2502_15106/Defs.lean` — Sobolev carriers, `omegaMax`, `jet1`, `radialDeriv`, energy densities `sigmaDensity` and `rhoDensity`, `energyMeasure`, functionals `I₁`, `I₂`, `I₂ω`, `Iω`, `Bω`, `K`, `N`, `Jω`, `Pω`, `Jωp`, `constraintManifold`, `Sω`, `groundStateSet`, translations, and variational derivatives.
- `Papers/arxiv_2502_15106/SobolevTools.lean` — Weak sequential compactness of `H²(ℝ) × H²(ℝ)`, local Rellich compactness on bounded intervals, 1D Agmon and Lions vanishing inequalities, smooth compact cutoff multiplication, and translation invariance.
- `Papers/arxiv_2502_15106/PotentialCalculus.lean` — Pointwise Lemma 2.1 (items (i)–(iii)) estimates for `F` and `G(w) = w · ∇F(w)`, radial monotonicity, and `C^∞` Fréchet calculus for `I_ω` and `B_ω`.
- `Papers/arxiv_2502_15106/Nonlinearity.lean` — Lemma 2.1 (items (iv)–(vii)), `C¹` Fréchet calculus for `K`, `N`, `Iω`, `Jω`, `Pω`, and weak-to-classical Euler–Lagrange equivalence.
- `Papers/arxiv_2502_15106/ExampleA.lean` — Verification that model nonlinearity Example `(a)` satisfies `ContDiff ℝ 2`, `F 0 = 0`, and structural assumptions `(a)`–`(c)` (`F_exA_satisfies_assumptions`).
- `Papers/arxiv_2502_15106/ModelExamples.lean` — Verification that model nonlinearities Example `(b)` and repaired Example `(c)` satisfy `ContDiff ℝ 2`, `F 0 = 0`, and structural assumptions `(a)`–`(c)` (including `example_c_nonvacuity_witness`).
- `Papers/arxiv_2502_15106/QuadraticAndInfimum.lean` — Remark 2.2, Lemma 2.3 (Eqs. (2.1)–(2.2)), positivity of `S(ω)`, and Remark 2.4.
- `Papers/arxiv_2502_15106/VariationalCritical.lean` — Banach Lagrange multiplier theorem, Theorem 2.5 (minimizers are weak traveling waves), and Lemma 2.6.
- `Papers/arxiv_2502_15106/ConcentrationExclusion.lean` — Lemma 2.7 (no vanishing), Lemma 2.8 (energy splitting), and Lemma 2.9 (no dichotomy).
- `Papers/arxiv_2502_15106/Existence.lean` — Theorem 1.1 (existence of traveling waves via Lions' concentration-compactness principle), `nonempty_groundStateSet`, and unconditional joint non-vacuity witness `theorem_1_1_nonvacuity_witness`.
- `Papers/arxiv_2502_15106/GroundStateProperties.lean` — Lemma 2.10 (items (i)–(iii)) uniform bounds on `S(ω)` and `I_{2,ω}`, envelope inequalities, and derivative formula `S'(ω) = -I₂(ψ, v)` at differentiability points.
- `Papers/arxiv_2502_15106/SpectralSchemes.lean` — Section 3 Fourier symbol matrix, Cramer's rule, stabilizing factors, θ-scheme elimination, and non-homogeneous model verification.
- `Papers/arxiv_2502_15106/Errata.lean` — Genuine-carrier counterexamples for Remark 2.2, Remark 2.4, and Lemma 2.10 (ii)–(iii).
- `Papers/arxiv_2502_15106/ErrataExamples.lean` — Genuine-carrier counterexamples for Section 2 Example (c) (`line 401`).
- `PaperLib/MeasureTheory/Measure/ConcentrationCompactness.lean` — Reusable Lions concentration-compactness trichotomy (`MeasureTheory.lions_concentration_compactness_trichotomy`) and tightness extraction (`MeasureTheory.eventually_mass_closedBall_ge_of_compactness`) for bounded sequences of finite Borel measures on pseudometric spaces (with regime witnesses on `ℝ`).
