# Convolutions and Gaussians in Renormalization (`arXiv:2511.10663v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Raymond Puzio and Sam McCrosson, *Convolutions and Gaussians in Renormalization* (`arXiv:2511.10663v1`), placed entirely under `namespace Papers.arxiv_2511_10663` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All discrepancies below refer strictly to the compiled text of `main.tex` (`arXiv:2511.10663v1`). Explicit Lean counterexamples on `V = ℝ`, `μ = MeasureTheory.volume`, and `errataP = rankOneSym (1 : ℝ)` are formalized in `Papers/arxiv-2511.10663/ErrataCounterexamples.lean`.

### 1. Missing Free-Gaussian Normalization in `def:generatingFunction` vs. `GenAsConvo` and `lem:rescaling`

- **Compiled location (`arXiv:2511.10663v1`)**: Section 1.3, `def:generatingFunction` (`main.tex` lines 185–189) vs. Section 3, `GenAsConvo` (lines 830–833, 857–881) and `lem:rescaling` (lines 959–962).
- **Issue**: Line 185 defines `Z[P, I](J)` without the free-Gaussian normalization denominator `∫_V exp(-½ φ Q φ) dφ` later inserted in the proof of `GenAsConvo` (lines 858–864). For the unnormalized `Zunnorm` / `Wunnorm` of line 185, `GenAsConvo` omits `log Z₀(P)`, and `lem:rescaling` part 2 omits the Jacobian shift `-log |det M|` (which contributes to `Wunnorm(actSym M⁻¹ P)` via `Z₀(actSym M⁻¹ P) = |det M⁻¹| · Z₀(P)`).
- **Counterexamples (`ErrataCounterexamples.lean`)**: `erratum_unnormalized_GenAsConvo` (`Wunnorm volume errataP errataP_posDef 0 0 = (1/2) * log(2π) ≠ 0`) and `erratum_unnormalized_rescaling` (`Wunnorm` at `P = errataP` differs from `Wunnorm` at `actSym twoGL⁻¹ errataP` by `log 2 ≠ 0`).
- **Repair (`GeneratingFunctions.lean`)**: `Znorm` and `Wnorm` incorporate `gaussianNormConst μ P hP`, validating `Wnorm_eq_add_Wtilde` and `Wnorm_comp_gl_inv`, while `Wunnorm_eq_add_Wtilde_add_log` and `Wunnorm_comp_gl_inv` record the exact `Real.log (gaussianNormConst μ P hP)` and `-Real.log |LinearMap.det (M : V →ₗ[ℝ] V)|` offsets for the unnormalized integral.

### 2. Omitted Absolute Value on `det(M)` in `def:ActFun`, `lem:ConvAct1`, and `lem:ActGaus`

- **Compiled location (`arXiv:2511.10663v1`)**: Section 2.2, `def:ActFun` (`main.tex` line 502); Section 2.2.1, `lem:ConvAct1` (lines 623–625, 642); Section 2.3, `lem:ActGaus` (`eq:ActGaus`, lines 775, 795–799).
- **Issue**: All three statements write `det(M)` in place of `|det(M)|` when changing variables `y = M y'` in the Haar integral over `V`. Whenever `M ∈ GL(V)` is orientation-reversing (`det(M) < 0`), the unweighted Haar change-of-variables Jacobian is `|det(M)|`, not `det(M)`.
- **Counterexamples (`ErrataCounterexamples.lean`)**: With `negIdGL = (-1 : ℝ) • id` (`det = -1`), `erratum_actFunPaper_neg_det` shows `actFunPaper negIdGL (gaussianDensity ...) 0 < 0` while the target Gaussian density is strictly positive; `erratum_convAct1_neg_det` shows `oscAct (conv gP gP) ⟨negIdGL, 0, 0, 0⟩ 0 > 0` while `det(negIdGL) * (oscAct gP ... ⋆ oscAct gP ...) 0 < 0`.
- **Repair (`OscillatorAction.lean`, `GaussianCharacterization.lean`)**: `actFun`, `oscAct_conv_gl_dual`, and `actFun_gaussianDensity` use `|LinearMap.det (M : V →ₗ[ℝ] V)|` unconditionally (`integral_comp_gl`), and `actFun_eq_actFunPaper_of_pos`, `oscAct_conv_gl_dual_of_pos_det`, and `actFunPaper_gaussianDensity_of_pos` isolate the signed `det(M)` formulas under `0 < det(M)`.

### 3. Action Direction Mismatch Between `lem:ActGaus` and `eq:ActCom`

- **Compiled location (`arXiv:2511.10663v1`)**: Section 2.3, `lem:ActGaus` (`main.tex` line 773) vs. `eq:ActCom` (lines 805–817) and Section 4 (lines 1122–1125).
- **Issue**: Because `ActFun(M, f) = |det(M)| · (f ∘ M)` is a **right** action (`ActFun(LM, f) = ActFun(M, ActFun(L, f))`), `lem:ActGaus` correctly yields `ActFun(M, 𝒩(C)) = 𝒩(ActSym(M⁻¹, C))` (with `M⁻¹`), whereas `ActSym(M, C)` is a **left** action. Consequently, the square `eq:ActCom` placing `ActSym(M, -)` opposite `ActFun(M, -)` does not commute when `M ≠ M⁻¹`.
- **Counterexample (`ErrataCounterexamples.lean`)**: `erratum_actCom_direction` proves for `twoGL = 2 • id` that `actFun twoGL (gaussianDensity volume errataP _) 0 = 2 / √(2π)`, whereas `gaussianDensity volume (actSym twoGL errataP) _ 0 = 1 / (2 * √(2π))`.
- **Repair (`OscillatorAction.lean`, `GaussianCharacterization.lean`, `Renormalization.lean`)**: The left pushforward `actFunPush M f = actFun M⁻¹ f` satisfies `actFunPush_mul` (`left action`), `actFunPush_conv`, and `actFunPush_gaussianDensity`, making the square `conclusions_left_square` / `eq:ActCom` commute for all `M ∈ GL(V)` (and with `actFunPushConj` on the right square `conclusions_right_square_end`).

### 4. Spurious `ActFun` / `|det(M)|` Factor in `Cgrl` (`eq:WAction`)

- **Compiled location (`arXiv:2511.10663v1`)**: Section 3, `main.tex` lines 1006–1017 (`eq:WAction`).
- **Issue**: Line 1016 defines `Cgrl(M, P)(I) = ActFun(M, Wtilde[P, I])`, inserting a `det(M)` (or `|det(M)|`) factor outside the log-partition functional `Wtilde` (in contrast to `eq:renormAction` on line 1032, which precomposes by `T_c` without a determinant prefactor). Because `Wtilde[P, ·]` is nonlinear (`log` of an integral against `exp ∘ I`), multiplying its output by `|det(M)| ≠ 1` breaks both the diagram at line 1008 and the semidirect-product semigroup law on `GL(V) ⋉ Sym₂⁺(V)`.
- **Counterexamples (`ErrataCounterexamples.lean`)**: For `cgrlPaper μ M P hP I = actFun M (Wtilde μ P hP I)` with `I(x) = -½ x²`, `erratum_cgrlPaper_diagram_eq_1008` shows `cgrlPaper ... 0 = -log 2` vs. `-(1/2) log 33`, while `erratum_cgrlPaper_not_semigroup` and `erratum_cgrlPaper_not_left_semigroup` show `cgrlPaper` fails both the right- and left-semigroup laws (`-(1/2) log 20 ≠ -log 6` and `-log 3 ≠ -log 6`).
- **Repair (`Renormalization.lean`)**: `cgrl μ (M, P) I = Wtilde μ P I ∘ M` removes the spurious determinant factor and satisfies the exact right semigroup action law `cgrl_mul`, matching `eq:renormAction` and factoring `renormTransform` (`renormActionHom`); `cgrlLeft` provides the matching left semigroup action.

### 5. `Ur` Not Valued in `Sym₂⁺(V)`, `Sym₂⁺(V)` Not a Monoid, and Singularity at `c = 1`

- **Compiled location (`arXiv:2511.10663v1`)**: Section 3, `rmk:CgAction` (`main.tex` line 941), `eq:renormAction` (line 1031), `eq:RenormSummary` (lines 1043, 1110), and `Ur` (lines 1046–1058).
- **Issue**: Zero is not positive definite (`0 ∉ Sym₂⁺(V)`), so `(Sym₂⁺(V), +)` is a semigroup rather than a monoid (`rmk:CgAction`). Likewise, `Ur(C)(M) = (M, C - ActSym(M, C))` need not have positive-definite second component (`0` at `M = id`, negative definite when `ActSym(M, C) ≥ C`), and at scale `c = 1` the coarse-graining difference `P_{L₀} - P_{1 · L₀} = 0` lies outside `Sym₂⁺(V)` so no Lebesgue Gaussian density `𝒩(0)` exists.
- **Counterexamples (`ErrataCounterexamples.lean`)**: `erratum_ur_one_not_posDef`, `erratum_ur_two_not_posDef`, and `erratum_renorm_one_not_posDef` witness `¬ IsPosDef` for `errataP - actSym 1 errataP`, `errataP - actSym twoGL errataP`, and `stdHeatKernelCutoff.prop 1 - stdHeatKernelCutoff.prop (1 * 1)`.
- **Repair (`GeneratingFunctions.lean`, `Renormalization.lean`)**: `cgActionHom` and `renormTransform` (`renormActionHom`) act via the semigroups `Sym2PosDef V` and `ScaleGtOne` (`c > 1`), `urSection` maps into the group `GL(V) ⋉ Sym2Tensor V` (restricting to `GLSymPosDef V` in `scaleToGLSymPosDef` for `c > 1`), and `renormMeasureTransform` extends `renormTransform` to a genuine `ScaleGeOne` (`c ≥ 1`) monoid action by assigning `Measure.dirac 0` at `c = 1`.

### 6. Missing `n = 0` Term in the Moment Expansion

- **Compiled location (`arXiv:2511.10663v1`)**: Section 1.3, Remark following `def:generatingFunction` (`main.tex` lines 199–200).
- **Issue**: Line 200 writes `Z[P, I](J) / Z[P, I](0) = ∑_{n=1}^∞ (1/n!) J^{⊗n}(⟨φ^{⊗n}⟩)` starting at `n = 1` rather than `n = 0`. Evaluating at `J = 0` makes the sum vanish (`0`), whereas the left-hand side equals `1`.
- **Counterexample (`ErrataCounterexamples.lean`)**: `erratum_remark_obs_sum_from_one` proves the `n ≥ 1` series at `J = 0` evaluates to `0 ≠ 1 = Znorm volume errataP _ 0 0 / Znorm volume errataP _ 0 0`.
- **Repair (`GeneratingFunctions.lean`)**: `Znorm_div_Znorm_zero` (`= 1`) and `expectation_const_one` (`= 1`) explicitly supply the `n = 0` constant term, while `iteratedDeriv_Znorm_smul_div` and `hasSum_Znorm_div_Znorm_zero` prove the corrected `n ≥ 0` moment recovery and Taylor series expansion.

### 7. Universal Conjugacy Claim for `An(C)` and `An(C')` in `Osc(V)`

- **Compiled location (`arXiv:2511.10663v1`)**: Section 2.2, prose sentence immediately following `lem:conjugation` (`main.tex` line 549).
- **Issue**: Line 549 states unconditionally for all `C, C' ∈ Sym₂(V)` that `An(C)` and `An(C')` are conjugate in `Osc(V)`. Conjugation by `(M, 0, 0, 0)` relates `An(C)` to `An(ActSym(M, C))`, so conjugacy holds within `GL(V)`-orbits (and in particular fails when `C` and `C'` have different ranks/signatures).
- **Counterexample (`ErrataCounterexamples.lean`)**: `erratum_anOsc_not_conjugate` shows that every `Osc ℝ`-conjugate of `anOsc 0 k` has `vec = 0`, whereas `anOsc errataP` takes value `vec = 1 ≠ 0`, so `(anOsc 0).range` and `(anOsc errataP).range` are not conjugate subgroups in `Osc ℝ`.
- **Repair (`AnnihilationSubgroups.lean`)**: `anOsc_actSym_eq_conj` and `anOsc_range_conj` prove the sharp conjugacy theorem relating `(anOsc C).range` to `(anOsc (actSym M C)).range` for every `M ∈ GL(V)`.

## Source & Attribution

- **Title**: *Convolutions and Gaussians in Renormalization*
- **Author(s)**: Raymond Puzio, Sam McCrosson
- **Copyright**: Copyright © 2025 Raymond Puzio, Sam McCrosson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.10663 (`arXiv:2511.10663v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv-2511.10663.lean` | Barrel | Re-exports all ten submodules of the formalization. |
| `SymmetricTensors.lean` | §1.2, §2.2 (`def:ActSymSec`) | Symmetric 2-tensors `Sym2Tensor V` via `TauCeti.symmetricTensors`, contractions `contractTensor`/`contractRight`/`contractLeft`, `comp_eq_contractTensor` (Remark L288), bilinear form equivalences, `actSym`. |
| `SymmetricPosDef.lean` | §1.2 (`eq:inverseForms`) | Positive-definite `Sym2PosDef V` via `LinearMap.IsPosDef`, inverse operators/forms `invLin`/`invBilin`/`invTensor`, square-completion identities, `GL(V)` invariance, finite-basis `Matrix` bridges. |
| `OscillatorGroup.lean` | §2.1.1 (`eq:OscGpOper`) | `ILin V`, `IGL V`, `Heis V`, `Osc V`, semidirect product equivalences (`SemidirectProduct`), and `Heis ℝ ≃* TauCeti.HeisenbergGroup ℝ`. |
| `OscillatorSubgroups.lean` | §2.1.1 (`subgroups`, end of §2.1.1) | Subgroup lattice (joins, meets, normality), `Subgroup.center (Osc V)`, faithful `(n + 2) × (n + 2)` block-matrix representations, `IsEmpty (Osc V ≃* GL(V × ℝ))`. |
| `AnnihilationSubgroups.lean` | §2.2 (`eq:aconds`–`eq:naturality`) | `anHeis`/`anOsc` sections, `ProjSection V` (`Γ(proj)`), `anSection` isomorphism onto its image (`lem:HomImg`), `actSec` conjugation action (`lem:ActSecAutomorphism`, `lem:conjugation`), `GL(V) ⋉ Sym₂(V) →* GL(V) ⋉ Γ(proj)`. |
| `OscillatorAction.lean` | §2.2 (`def:ActFun`), §2.2.1 | Right action `oscAct` (`σ`) and `ContDiff ℝ n` preservation, `actFun` (`|det M|`), `actFunPaper` (`det M`), `actFunPush`, convolution via `ContinuousLinearMap.lsmul ℝ ℝ`, Haar change-of-variables `integral_comp_gl`, `lem:ConvAct1`, `lem:ConvAct2`. |
| `GaussianCharacterization.lean` | §2.3 (`thm:GaussChar`–`eq:ActCom`) | Centered Gaussian densities `gaussianDensity μ C hC`, bridge to `TauCeti.Probability.multivariateGaussianPDFReal`, Haar integrability/positivity, `gaussian_characterization_iff`, `conv_gaussianDensity`, `actFun_gaussianDensity`, `actFunPush_gaussianDensity`. |
| `GeneratingFunctions.lean` | §1.3, §3 (`GenAsConvo`–`lem:rescaling`) | `Zunnorm`, `Wunnorm`, `Znorm`, `Wnorm`, `Wtilde`, bounded-above measurable closure & continuity, `Znorm_eq_exp_mul_conv`, `Wnorm_eq_add_Wtilde`, `Wtilde_add` (`eq:PIadj`), `Wtilde_coarseGrain`, `Wtilde_comp_gl`/`Wnorm_comp_gl_inv`/`Wunnorm_comp_gl_inv`, arbitrary-order observable moment recovery (`iteratedDeriv_Znorm_smul_div`, `hasSum_Znorm_div_Znorm_zero`, `eq:ObsZ`). |
| `Renormalization.lean` | §1.1, §3–§4 (`eq:WAction`–`sec:conclusions`) | `RegPropagatorFamily` (with 1D `stdHeatKernelCutoff` witness), `GLSymPosDef V`, `cgrl`/`cgrlLeft`, `urSection`, `renormTransform` (`c > 1`), `Wnorm_coarseGrain_rescale`, `c ≥ 1` measure-level monoid `renormMeasureTransform`, Section 4 commuting diagram & semidirect-product compatibility `glSymPosDefToGLConv`. |
| `ErrataCounterexamples.lean` | §1.3–§3 | Concrete 1D (`V = ℝ`, `volume`, `rankOneSym 1`) counterexamples for all seven compiled-source discrepancies. |

## Scope & Standing Hypotheses

- **Analytic domain hypotheses**: Theorems involving integration and logarithms of effective interactions (`Wnorm_eq_add_Wtilde`, `Wtilde_add`, `iteratedDeriv_Znorm_smul_div`, `hasSum_Znorm_div_Znorm_zero`, `cgrl_mul`, `renormTransform_mul`, `renormMeasureTransform_mul`) assume `Measurable I` and `BddAbove (Set.range I)`, a class closed under `Wtilde`, `cgrl`, `renormTransform`, and `GL(V)` precomposition (covering both `I = 0` and standard Euclidean `-λ‖φ‖⁴` interactions), ensuring finiteness of integrals and strict positivity inside `Real.log`.
- **Source repairs**: Where statements in `arXiv:2511.10663v1` contain algebraic, sign, normalization, or boundary mismatches (detailed in `## Formalization Notes` and formally refuted in `ErrataCounterexamples.lean`), both the sharpened/amended theorems and explicit counterexamples to the unadjusted formulations are provided.
