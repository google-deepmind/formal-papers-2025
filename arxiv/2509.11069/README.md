# Formalization of `arXiv:2509.11069v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

> Diego Jaure and Christopher Maulén, *Existence and uniqueness of Remotely Almost Periodic solutions of differential equations and applications*, `arXiv:2509.11069v1` (`math.DS`, 2025).

All declarations reside strictly inside `namespace Papers.arxiv_2509_11069` and export cleanly through `Papers/arxiv_2509_11069.lean`. No custom axioms or external `megatheorem` declarations are introduced.

## Scope & Verified Corrections

All compiled mathematical definitions, lemmas, propositions, theorems, and corollaries of `main.tex` (`arXiv:2509.11069v1`) are formalized with full proofs. Five source-text discrepancies discovered during formal verification are documented with counterexamples and proved adjusted formulations in `## Formalization Notes`:

1. **Roughness kernel claim (Lemma 1.1)**: On `ℝ`, the perturbed whole-line projection `Q` is unique and conjugate to `P` (`ker Q ≃L[ℝ] ker P`) rather than satisfying `ker Q = ker P` in general.
2. **Forced-matrix continuity (Corollary 2.2)**: Parameter continuity of `ν ↦ ψ_ν` on `[0, ν₀]` requires continuity of `ν ↦ A_ν` at `ν > 0` in addition to uniform convergence `A_ν ⇉ A_0` as `ν → 0⁺` and uniform continuity of `g_ν`.
3. **Delayed parameter overloading & nonlinear delayed hypotheses (Section 2)**: The discrete state delay `τ` is separated from the dichotomy exponent `α`; `(H.2'')` and `(H.3)` are shown to be mutually inconsistent on nontrivial complete normed spaces, and uniform `RAP` of `f(t, x)` in `t` is shown necessary and restored in `delayed_nonlinear_rap_existence_uniqueness`.
4. **Symmetric ergodic mean normalization (Section 3)**: Universal ergodicity fails for `RAP` functions under both the `(2T)⁻¹`-normalized mean and the unnormalized integral `∫₀ᵀ f(t) dt`; the averaging proof uses the `(2T)⁻¹` normalization of equation (3.3).
5. **Averaging parameter limit & hyperbolicity (Section 3)**: `AveragingSetup` enforces `f_ν → f_0` and `D_x f_ν → D_x f_0` uniformly as `ν → 0⁺` (rather than convergence to `0`), and `counterexample_averaging_nonhyperbolic` witnesses necessity of hyperbolicity of `D_x f_avg(x_0)` in Theorem 3.3.

## Module Map

| Module | Summary of formalized content |
| --- | --- |
| `Papers/arxiv_2509_11069.lean` | Public umbrella importing all 12 modules below. |
| `Papers/arxiv_2509_11069/RemotelyAlmostPeriodic.lean` | `IsRelativelyDense`, Bohr `AP` (`ODE.IsBohrAlmostPeriodic`), `BUC`, `SO`, `RAP`, Bochner asymptotic total-boundedness characterization, Banach submodule `rapSubmodule`, common remote-translation vectors, `IsUniformlyRAPOn`, and `AP ⊊ RAP ⊊ BUC` separation witnesses. |
| `Papers/arxiv_2509_11069/ExponentialDichotomy.lean` | `fundamentalOp`, `HasExpDichotomy`, `greenKernel`, `1 ≤ K` and `α ≤ M` bounds, uniqueness of `P`, variation-of-constants characterization of bounded solutions, and Green resolvent identity. |
| `Papers/arxiv_2509_11069/DichotomyRoughness.lean` | Coppel's Roughness Theorem (`roughness_expDichotomy`, Kato intertwiner conjugation) and `2 × 2` whole-line counterexample (`counterexample_roughness_same_ker`). |
| `Papers/arxiv_2509_11069/GreenBiRAP.lean` | `IsIntegrableBiRAP`, automatic bi-RAP Green kernels (`isIntegrableBiRAP_greenKernel_of_rap`), linear `RAP` variation of constants, and Green-integral Banach contraction. |
| `Papers/arxiv_2509_11069/PerturbedSystems.lean` | `(H.1)`–`(H.4)`, `(H.1')`, uniqueness of bounded solutions, Theorem 2.1, linear-in-`ν` Remark, Corollary 2.2 (`perturbed_rap_forced_matrix`), `A_ν` discontinuity counterexample, and 2D non-vacuity witness. |
| `Papers/arxiv_2509_11069/DelayedSystems.lean` | `(H.4')`, `(H.2'')`, `HypothesisH3Smooth`, Theorem 2.3 (`delayed_linear_rap_of_rap_forcing`), amended Theorem 2.4 (`delayed_nonlinear_rap_existence_uniqueness`), `(H.2'')`–`(H.3)` inconsistency and missing-`RAP` counterexamples, and 2D witness. |
| `Papers/arxiv_2509_11069/ErgodicExponential.lean` | `HasErgodicMean`, `IsErgodic`, `HasUniformMeanOn`, automatic `C¹` regularity of uniform means, `rapNonErgodicWitness`, and exponential-filter Laplace-modulus estimates (Lemma 3.1). |
| `Papers/arxiv_2509_11069/AveragingMollifier.lean` | `AveragingSetup`, automatic `C¹` and `RAP` regularity of `f_avg`, radial ball retraction, scaled smooth convolution calculus, Neumann operator inversion `(1 + T)⁻¹`, and 2D benchmark witness. |
| `Papers/arxiv_2509_11069/AveragingField.lean` | Mollified exponential-filter corrector `U(t, x, ν)`, homological defect `G(t, x, ν)`, `C^∞` spatial regularity, derivative bounds, and uniform `G, D_x G → 0` convergence (`averaging_field_exists`). |
| `Papers/arxiv_2509_11069/AveragingTransform.lean` | Bogolyubov–Mitropolsky transformation `x = y + ν U(t, y, ν)`, bi-Lipschitz global inverse `Y_inv`, reduced perturbation field `F_red`, `RAP` equivalence, and ODE equivalence (`averaging_transformation`). |
| `Papers/arxiv_2509_11069/HyperbolicDichotomy.lean` | Whole-line exponential dichotomy `hasExpDichotomy_const_of_isSpectrallyHyperbolic` and `(H.1)` verification `hypothesisH1_const_of_isSpectrallyHyperbolic` from canonical `ContinuousLinearMap.IsSpectrallyHyperbolic`. |
| `Papers/arxiv_2509_11069/AveragingTheorem.lean` | Theorem 3.3 (`averaging_rap_existence_uniqueness`) with joint `(t, ν)` continuity, non-hyperbolic counterexample, and 2D non-vacuity witness (`nonvacuity_averaging_2d`). |

## Formalization Notes

The notes below record verified mathematical discrepancies found during the Lean 4 formalization of Diego Jaure and Christopher Maulén, *Existence and uniqueness of Remotely Almost Periodic solutions of differential equations and applications*, `arXiv:2509.11069v1` (`main.tex`). All line citations refer to `main.tex` of `arXiv:2509.11069v1`.

---

### 1. Lemma 1.1 (Roughness, lines 253–254): Null space of the perturbed whole-line projection

- **Claim in source**: Lines 253–254 state that under `δ = sup_{t ∈ ℝ} ‖B(t)‖ < α / (4 K²)`, the perturbed dichotomy projection `Q` on `ℝ` satisfies `ker Q = ker P` ("the projection `Q` has the same null space of the projection `P`").
- **Details**: On a half-line `[0, ∞)` the dichotomy projection is non-unique and can be chosen with prescribed kernel `ker Q = ker P`, whereas on the whole line `ℝ` both `ran Q` and `ker Q` are uniquely determined by forward and backward boundedness. Tilting the vector field mixes stable and unstable subspaces, changing `ker Q` while leaving `Q` conjugate to `P`.
- **Lean counterexample**: `Papers.arxiv_2509_11069.counterexample_roughness_same_ker` in `Papers/arxiv_2509_11069/DichotomyRoughness.lean` exhibits `A(t) = diag(-1, 1)` on `EuclideanSpace ℝ (Fin 2)` with `(1, 1, P)`-dichotomy (`P(x₀, x₁) = (x₀, 0)`) and constant perturbation `B(t)(x₀, x₁) = ((1/8) x₁, 0)` satisfying `‖B(t)‖ = 1/8 < 1/4 = α / (4 K²)`, proving that for every exponential dichotomy projection `Q` of `A + B`, `LinearMap.ker Q ≠ LinearMap.ker P`.
- **Formalized statement**: `Papers.arxiv_2509_11069.roughness_expDichotomy` establishes existence and uniqueness of `Q` together with Kato's continuous linear equivalence `J : E ≃L[ℝ] E` such that `Q = J ∘ P ∘ J⁻¹` (hence `ker Q ≃L[ℝ] ker P`).

---

### 2. Corollary 2.2 (lines 488–494): Missing parameter continuity of `ν ↦ A_ν` at `ν > 0`

- **Claim in source**: Assuming `(H.1')` (lines 483–485: `A_ν` is `RAP` for each `ν ∈ [0, ν₀]` and `A_ν ⇉ A_0` uniformly on `ℝ` as `ν → 0`) together with `(H.2)`–`(H.4)` and uniform continuity of `g_ν` on `ℝ × B[0, r] × [0, ν₀]`, lines 493–494 conclude that `ψ_ν` is continuous in `ν ∈ [0, ν₀]`.
- **Details**: Uniform convergence `A_ν ⇉ A_0` as `ν → 0` controls `ν = 0` only; `(H.1')` imposes no continuity on `ν ↦ A_ν(t)` at `ν > 0`, so `ν ↦ ψ_ν` can be discontinuous everywhere on `(0, ν₁]` even when `g_ν(t, x) = ν` is globally uniformly continuous.
- **Lean counterexample**: `Papers.arxiv_2509_11069.counterexample_forced_matrix_discontinuous_in_nu` in `Papers/arxiv_2509_11069/PerturbedSystems.lean` takes `A_ν(t) = -(1 + 1_ℚ(ν) ν²) id`, `A₀(t) = -id`, `f = 0`, `g(t, x, ν) = ν`, and `ξ = 0` on `ℝ`; all hypotheses `(H.1')`, `(H.2)`–`(H.4)`, and uniform continuity of `g_ν` hold, yet `ν ↦ ψ_ν(0)` fails to be continuous on `[0, ν₁]` for every `r > 0` and `ν₁ ∈ (0, 1]`.
- **Formalized statement**: `Papers.arxiv_2509_11069.perturbed_rap_forced_matrix` proves continuity in `ν ∈ [0, ν₁]` assuming joint uniform continuity in `ν` of `(t, x, ν) ↦ A_ν(t) x + g(t, x, ν)` on `ℝ × closedBall 0 r × [0, ν₁]`.

---

### 3. Section 2 Delayed Systems (lines 541, 599, 610–628): Parameter overloading, inconsistency of `(H.2'')` with `(H.3)`, and missing uniform `RAP` of `f`

- **Overloaded notation**: Lines 541 and 599 reuse `α > 0` for the discrete state delay `y(t - α)`, colliding with the exponential dichotomy decay rate `α` in `(H.1)` and `(H.2'')`. The formalization uses an independent delay `τ : ℝ` (specializing to `τ = α > 0`).
- **Mutual inconsistency of `(H.2'')` and `(H.3)`**: Line 611 assumes both `(H.2'')` (that `z' = D_x f(t, ξ(t)) z` has an `(α, K, P)`-exponential dichotomy) and `(H.3)` (which requires `⨆ t, ‖D_x f(t, ξ(t))‖ < α / (4 K²)`). On every nontrivial complete normed space, an `(α, K, P)`-dichotomy of `B(t)` forces `1 ≤ K` and `α ≤ ⨆ t, ‖B(t)‖`, contradicting `⨆ t, ‖B(t)‖ < α / (4 K²)`. This is proved in `Papers.arxiv_2509_11069.not_hypothesisH2DoublePrime_and_hypothesisH3` (`Papers/arxiv_2509_11069/DelayedSystems.lean`); `exists_hypothesisH2DoublePrime_not_hypothesisH3` witnesses joint satisfiability once the `< α / (4 K²)` clause is dropped (`HypothesisH3Smooth f`).
- **Omitted uniform `RAP` of `f(t, x)`**: Line 611 invokes `(H.1)` (unused in the nonlinear delayed system at lines 598–599) while omitting uniform `RAP` of `f(t, x)` in `t` from `(H.2)`. Without uniform `RAP` of `f(t, x)`, a solution `ξ` of `z' = f(t, z)` can still be `RAP` (e.g., `ξ = 0` for `f(t, x) = -x + (1/4) tentSquares(t) sin² x`), yet for `g ≡ 1` no delayed `RAP` solution exists for arbitrarily small `ν > 0`. This is proved in `Papers.arxiv_2509_11069.counterexample_delayed_nonlinear_missing_rap`.
- **Formalized statement**: `Papers.arxiv_2509_11069.delayed_nonlinear_rap_existence_uniqueness` proves the theorem cleanly under `HypothesisH2DoublePrime`, uniform `RAP` of `f` on every closed ball, `HypothesisH3Smooth f`, and `HypothesisH4Prime g`.

---

### 4. Section 3 Definition of Ergodicity & Proposition 2.4 citation (lines 675–682)

- **Claim in source**: Lines 675–680 define ergodicity of `f` as existence of `M(f) := lim_{T → ∞} ∫₀ᵀ f(t) dt` (omitting the averaging normalization `1 / T` or `1 / (2T)`), and line 681 states that every `f ∈ RAP(ℝ, ℝⁿ)` is ergodic.
- **Details**:
  1. For `rapNonErgodicWitness t = Real.sin (Real.log (1 + |t|))` (bounded, Lipschitz, slowly oscillating, hence `RAP`), both the symmetric ergodic average `(2T)⁻¹ ∫_{-T}^T f(t) dt` (`not_isErgodic_rapNonErgodicWitness`, `counterexample_rap_not_ergodic`) and the unnormalized integral `∫₀ᵀ f(t) dt` (`not_tendsto_integral_zero_rapNonErgodicWitness`) diverge as `T → ∞`, proved in `Papers/arxiv_2509_11069/ErgodicExponential.lean`.
  2. Furthermore, equation (3.3) (line 652) and all subsequent proofs in Section 3 (lines 742, 746, 787) actually use the symmetric average `(2T)⁻¹ ∫_{-T}^T f(t) dt`, which requires an explicit ergodicity / uniform-mean assumption in the averaging setup (`HasUniformMeanOn` in `AveragingSetup`).

---

### 5. Section 3 Standing Limit Assumption & Hyperbolicity Hypothesis (lines 635, 940–976)

- **Line 635 typo (`→ 0` vs `→ f_0`)**: Line 635 writes `f_ν(t, x) → 0` and `(∂f_ν/∂x)(t, x) → 0` as `ν → 0`, whereas lines 651–653 and 910–911 (and Theorem 3.3, where `f_avg(x₀) = 0` and `D_x f_avg(x₀)` is hyperbolic) require uniform convergence `f_ν(t, x) → f_0(t, x)` and `(∂f_ν/∂x)(t, x) → (∂f_0/∂x)(t, x)` as `ν → 0⁺`, together with uniform ergodic convergence of `f_0(t, x)` to `f_avg(x)`. `AveragingSetup` in `Papers/arxiv_2509_11069/AveragingMollifier.lean` formalizes this amended hypothesis.
- **Theorem 3.3 (lines 942–943) minor notational & hyperbolicity note**: Line 942 writes `∂f/∂x(x_0)` for `∂f_0/∂x(x_0)` ("eigenvalues with nonzero real part"); `Papers.arxiv_2509_11069.counterexample_averaging_nonhyperbolic` in `Papers/arxiv_2509_11069/AveragingTheorem.lean` confirms the necessity of this spectral hyperbolicity condition (`(fderiv ℝ f_avg x₀).IsSpectrallyHyperbolic`).

## Source & Attribution

- **Title**: *Existence and uniqueness of Remotely Almost Periodic solutions of differential equations and applications*
- **Authors / Creators**: Diego Jaure, Christopher Maulen
- **Copyright**: Copyright © 2025 Diego Jaure, Christopher Maulen (retained under CC BY 4.0).
- **Source**: [arXiv:2509.11069](https://arxiv.org/abs/2509.11069) (`arXiv:2509.11069v1`, `arXiv math.DS (2025)`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: The original source material and this adapted formalization are provided as-is without warranties of any kind (see CC BY 4.0 Section 5).
- **Modification & Non-Endorsement Notice**: This directory contains an AI-generated Lean 4 translation and formalization adapted from `arXiv:2509.11069v1`, including explicit formal repairs of five source discrepancies documented in `## Formalization Notes`. No endorsement by the original authors is implied.
