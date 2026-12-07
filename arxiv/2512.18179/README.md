# Formalization of `arXiv:2512.18179v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ben Bakary Junior Siriki and Adama Coulibaly, *"Boundary Stabilization of a Degenerate Euler-Bernoulli Beam under Axial Force and Time Delay"* (`arXiv:2512.18179v1`, `a2.tex`).

## Scope

- All definitions, lemmas, propositions, and theorems in `a2.tex` (Sections 1–4) are formalized faithfully. Four locally repairable source discrepancies (`eq:14`, `eq:22` / Proposition 1, Proposition 4 / `eq:60a`, and `eq:69` in Lemma 1) are accompanied by explicit compiling counterexamples and sharp repaired statements documented in `## Formalization Notes` below. Proposition 2, Proposition 3, Theorem 1 (on the repaired operator domain), Lemma 2 (with unmodified `C₀`), Lemma 3, and Theorem 2 (with unmodified `M_{κ_b,κ_r}`) hold and are proved in full, together with joint non-vacuity witnesses for both weakly degenerate `(WD)` and strongly degenerate `(SD)` beams.
- **Narrative sections & figures**: Section 5 (*Conclusion*, `a2.tex:1803–1811`) is narrative summary and planned future numerical work containing no mathematical statements; `a2.tex` contains no figures.

## Source & Attribution

- **Title**: *Boundary Stabilization of a Degenerate Euler-Bernoulli Beam under Axial Force and Time Delay*
- **Author(s)**: Ben Bakary Junior Siriki, Adama Coulibaly
- **Copyright**: Copyright © 2025 Ben Bakary Junior Siriki, Adama Coulibaly (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.18179 (`arXiv:2512.18179v1`, submitted 2025-12-20); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Analysis/ODE/KomornikDecay.lean`: Komornik integral decay inequality, uniform exponential decay `E(t) ≤ E(0) exp(1 - t / M)`, tail-integral decay, `L¹([0, ∞))` integrability, `E(t) → 0`, and non-vacuity/sharpness witnesses (`ODE.komornik_exp_decay_zero_of_integral_le`).
- `PaperLib/Analysis/Sobolev/DegenerateWeight.lean`: Weakly (`WD`) and strongly (`SD`) degenerate rigidity weight predicates (`IsDegenerateWeight`, `IsWeaklyDegenerate`, `IsStronglyDegenerate`, `degPowerWeight`) and Hardy-type weighted monotonicity inequalities.
- `PaperLib/Analysis/Sobolev/DegenerateInterval.lean`: Weighted second-order Sobolev spaces `V_σ^2(0, 1)` (`DegenerateH2`) and pinned subspace `H_σ^2(0, 1)` (`DegenerateH2Pinned`, `degenerateH2PinnedSubmodule`).
- `PaperLib/Analysis/Sobolev/DegenerateTrace.lean`: Endpoint and interior traces, `C¹((0, 1])` regularity, and Hardy–Poincaré trace estimates on `DegenerateH2` (`DegenerateH2.derivZeroWL`, etc.).
- `PaperLib/Analysis/Sobolev/DegenerateClamped.lean`: Left-clamped weighted space `H_{σ,0}^2(0, 1)` (`DegenerateH2Clamped`) and continuous trace/derivative/curvature operators.
- `PaperLib/Analysis/Sobolev/DegenerateRellich.lean`: Sharp Gauss–Green integration by parts and spatial Rellich multiplier identities on `DegenerateH2` and `DegenerateH2Clamped`.

### Paper Modules (`Papers.arxiv_2512_18179`)

Umbrella module: [Papers/arxiv_2512_18179.lean](Papers/arxiv_2512_18179/). All paper declarations live in `namespace Papers.arxiv_2512_18179`:

1. [Papers/arxiv_2512_18179/TransportDelay.lean](Papers/arxiv_2512_18179/TransportDelay.lean): Gain admissibility (`IsAdmissibleControlGains`, `eq:4`, `eq:24a`), dissipation constant `dissipationConst` (`eq:41`), `H¹(0, 1)` transport resolvent ODE (`eq:28`–`eq:31`), and Hermite cubic distributional helpers.
2. [Papers/arxiv_2512_18179/AxialForce.lean](Papers/arxiv_2512_18179/AxialForce.lean): Admissible axial force `q ∈ W^{1,∞}(0, 1)` (`IsAdmissibleAxialForce`, `eq:5`), coupled stabilization index `upsilonConst` (`Υ_{σ,q}`, `eq:49`), multiplier inequalities (`eq:82`), and concrete affine/constant witnesses.
3. [Papers/arxiv_2512_18179/StabilizationConstants.lean](Papers/arxiv_2512_18179/StabilizationConstants.lean): Equivalence constants (`eq:51`–`eq:52`), auxiliary elliptic trace constants (`eq:59`), multiplier coefficients and unmodified `C₀` absorption bounds (`multiplierBoundaryForm_add_delay_le_C0`, `lyapunov_deriv_boundary_le_C0`), observability constants `obsConstC2` / `obsConstC3` (`eq:99`, `eq:108`), and Komornik constant `decayConstM` (`eq:123`).
4. [Papers/arxiv_2512_18179/FunctionalSpaces.lean](Papers/arxiv_2512_18179/FunctionalSpaces.lean): Paper spaces `BeamV2`, `BeamH2`, `BeamH2Zero`, Remark 1 (`eq:11`–`eq:12`), sharp Gauss–Green identities (`gauss_green_of_isWeaklyDegenerate`, `gauss_green_of_isStronglyDegenerate`), counterexamples to literal `eq:14` (`gauss_green_eq14_disproof_sd`, `gauss_green_eq14_disproof_wd`), and the repaired axial-flux space `InQSigmaQZero` (`Q_{σ,q,0}(0, 1)`).
5. [Papers/arxiv_2512_18179/EnergySpace.lean](Papers/arxiv_2512_18179/EnergySpace.lean): Coupled Hilbert energy space `BeamEnergySpace` (`ℋ`, `eq:20`–`eq:21`), triple norm equivalence (`eq:56`, `eq:60a`–`eq:60b`, `tripleNormSq_le_norm_sq`, `norm_sq_le_tripleNormSq`), counterexample to literal `eq:60a` (`tripleNormSq_eq60a_disproof`), and `𝓓(0, 1)` density in `L²(0, 1)`.
6. [Papers/arxiv_2512_18179/SemigroupSetup.lean](Papers/arxiv_2512_18179/SemigroupSetup.lean): Repaired operator domain `beamOperatorDomain` (`InQSigmaQZero`), generator `beamOperator` (`eq:22`–`eq:23`), dissipativity (`eq:26`–`eq:27`), Lax–Milgram resolvent (`eq:28`–`eq:38`), `m`-dissipativity (`isMDissipative_beamOperator`, Proposition 1), and domain density (`dense_beamOperatorDomain`).
7. [Papers/arxiv_2512_18179/ResolventDisproof.lean](Papers/arxiv_2512_18179/ResolventDisproof.lean): Forward resolvent variational equivalence (`resolventBilin_eq_resolventRHS_of_id_sub_eq`) and explicit `(WD)` counterexamples showing literal `Q_{σ,0}(0, 1)` fails for `(I - 𝔸) U = F` when `q > 0` (`prop1_literal_surjectivity_disproof_at`, `prop1_literal_qsigma_disproof`, `prop1_literal_surjectivity_disproof`).
8. [Papers/arxiv_2512_18179/WellPosedness.lean](Papers/arxiv_2512_18179/WellPosedness.lean): Contraction semigroup generation via Lumer–Phillips / Hille–Yosida (`beamSemigroup`, `beamOrbit`), mild and classical well-posedness (`beam_theorem1`, `beam_theorem1_of_isWeaklyDegenerate`, `beam_theorem1_of_isStronglyDegenerate`), and `(WD)`/`(SD)` non-vacuity witnesses (`beam_wellPosedness_nonvacuous_wd`, `beam_wellPosedness_nonvacuous_sd`).
9. [Papers/arxiv_2512_18179/AuxiliaryBVP.lean](Papers/arxiv_2512_18179/AuxiliaryBVP.lean): Auxiliary elliptic problem (`auxBVP`, `auxBVPL`, `eq:56`–`eq:68`), `L²` and boundary estimates (`eq:58`–`eq:59`), repaired `Q_{σ,q,0}` regularity (`auxBVP_inQSigmaQZero`, `auxBVP_exists_moment_h2_subinterval`), and `(WD)` counterexample to literal `Q_{σ,0}` regularity (`prop4_literal_qsigma_disproof`).
10. [Papers/arxiv_2512_18179/EnergyLyapunov.lean](Papers/arxiv_2512_18179/EnergyLyapunov.lean): Energy functional `beamEnergy` (`eq:39`), exact differentiation and dissipation (`Proposition 2`, `eq:40`–`eq:46`, `beamEnergy_hasDerivWithinAt_le_of_isClassicalSolution`, `beamEnergy_antitoneOn_of_isMildSolution`), and perturbed Lyapunov functional `lyapunovL = E + ε G` (`eq:47`–`eq:55`, `Proposition 3`, `lyapunovL_equiv`).
11. [Papers/arxiv_2512_18179/MultiplierEstimate.lean](Papers/arxiv_2512_18179/MultiplierEstimate.lean): Spatial multiplier identities (`eq:72`–`eq:81`), exact derivative `lyapunovG_hasDerivWithinAt_eq`, sharp repaired Lemma 1 (`lyapunovG_hasDerivWithinAt_le`), and unmodified Lemma 2 (`integral_beamEnergy_le_lyapunovL`, `eq:91`–`eq:92`).
12. [Papers/arxiv_2512_18179/MultiplierDisproof.lean](Papers/arxiv_2512_18179/MultiplierDisproof.lean): Strong `(WD)` counterexamples refuting literal `eq:69` in Lemma 1 (`lemma1_literal_eq69_disproof_pos`, `lemma1_literal_eq69_disproof`) under all Lemma 1 hypotheses (`0 < κ_b`, `0 < κ_r`, `0 < t`), with joint non-vacuity (`lemma1_hypotheses_nonvacuous`).
13. [Papers/arxiv_2512_18179/ObservabilityEstimate.lean](Papers/arxiv_2512_18179/ObservabilityEstimate.lean): PDE–BVP duality (`inner_beamOperator_v_auxSolCLM`, `obs_boundary_identity`) and boundary observability estimate (`Lemma 3`, `eq:97a`–`eq:117`, `observability_estimate_of_isClassicalSolution`, `observability_estimate_Ioo`).
14. [Papers/arxiv_2512_18179/ExponentialStability.lean](Papers/arxiv_2512_18179/ExponentialStability.lean): Uniform exponential energy decay (`Theorem 2`, `eq:119`–`eq:123`, `beam_theorem2`, `beam_theorem2_of_isWeaklyDegenerate`, `beam_theorem2_of_isStronglyDegenerate`), mild-solution density extension, `E(U t) → 0`, and `(WD)`/`(SD)` non-vacuity witnesses (`beam_theorem2_nonvacuous_wd`, `beam_theorem2_nonvacuous_sd`).

## Summary of Main Results & Fidelity

| Paper Item (`a2.tex`) | Status | Primary Lean Declaration(s) |
| --- | --- | --- |
| Gain/Force assumptions (`eq:4`, `eq:5`, `eq:24a`) | Formalized | `IsAdmissibleControlGains`, `IsAdmissibleAxialForce` |
| Weighted spaces & Remark 1 (`eq:6`–`eq:15`) | Formalized | `BeamV2`, `BeamH2`, `BeamH2Zero`, `BeamH2.norm_valueL_sq_le_div_q0` |
| Gauss–Green (`eq:14`) | Repaired + Refuted | `gauss_green_of_isWeaklyDegenerate`, `gauss_green_eq14_disproof_{sd,wd}` |
| Proposition 1 (`eq:22`–`eq:38`) | Repaired + Refuted | `isMDissipative_beamOperator`, `prop1_literal_surjectivity_disproof` |
| Theorem 1 (`eq:24`) | Formalized (repaired domain) | `beam_theorem1`, `beam_wellPosedness_nonvacuous_{wd,sd}` |
| Proposition 2 (`eq:40`–`eq:46`) | Formalized (fixed `(WS)` typo) | `beamEnergy_hasDerivWithinAt_le_of_isClassicalSolution`, `beamEnergy_antitoneOn_of_isMildSolution` |
| Proposition 3 (`eq:50`–`eq:55`) | Formalized | `abs_lyapunovG_le`, `lyapunovL_equiv` |
| Proposition 4 (`eq:56`–`eq:68`, `eq:60a`) | Repaired + Refuted | `auxBVP_existsUnique`, `auxBVP_inQSigmaQZero`, `tripleNormSq_eq60a_disproof`, `prop4_literal_qsigma_disproof` |
| Lemma 1 (`eq:69`–`eq:90`) | Repaired + Refuted | `lyapunovG_hasDerivWithinAt_le`, `lemma1_literal_eq69_disproof_pos` |
| Lemma 2 (`eq:91`–`eq:97`) | Formalized (unmodified `C₀`) | `integral_beamEnergy_le_lyapunovL` |
| Lemma 3 (`eq:97a`–`eq:117`) | Formalized | `observability_estimate_of_isClassicalSolution`, `observability_estimate_Ioo` |
| Theorem 2 (`eq:119`–`eq:123`) | Formalized (unmodified `M_{κ_b,κ_r}`) | `beam_theorem2`, `beam_theorem2_nonvacuous_{wd,sd}` |

## Formalization Notes

During formalization of `arXiv:2512.18179v1` (`a2.tex`), four locally repairable discrepancies were identified and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Each literal claim is refuted by an explicit compiling counterexample inside `namespace Papers.arxiv_2512_18179` and paired with a sharp repair; all downstream results—Proposition 2, Proposition 3, Theorem 1 (on the repaired operator domain), Lemma 2 (with unmodified `C₀`), Lemma 3, and Theorem 2 (with unmodified `M_{κ_b,κ_r}`)—are formally proved in full.

1. **Missing right-endpoint boundary term in the Gauss–Green identity (`eq:14`, `a2.tex:254–255`, `arXiv:2512.18179v1`)**:
   - The printed identity omits the right-endpoint shear term `+(σ u'')'(1) v(1)` when `v ∈ H_σ^2(0, 1)` satisfies only `v(0) = 0` (and not `v(1) = 0`).
   - Verified counterexamples: `Papers.arxiv_2512_18179.gauss_green_eq14_disproof_sd` (`σ(x) = x`, `u(x) = x^2`, `v(x) = x`, yielding `0 ≠ -2`) and `Papers.arxiv_2512_18179.gauss_green_eq14_disproof_wd` (`σ(x) = x^{1/2}`, `u(x) = x^4`, `v(x) = x`, yielding `18 ≠ -12`) in `Papers/arxiv_2512_18179/FunctionalSpaces.lean`.
   - Sharp repair: `Papers.arxiv_2512_18179.gauss_green_of_isWeaklyDegenerate` and `Papers.arxiv_2512_18179.gauss_green_of_isStronglyDegenerate` restore `+(σ u'')'(1) v(1)` (and prove the left-endpoint term vanishes automatically under `(SD)`).

2. **Missing `q₁` factor in `eq:60a` (`a2.tex:905–906`, `arXiv:2512.18179v1`)**:
   - Line 905 bounds `|||y|||^2` using `‖√q y'‖^2`, while line 906 (`eq:60a`) drops the upper axial-tension factor `q₁ = ‖q‖_{L^∞(0, 1)}` when estimating `‖√q y'‖^2 ≤ q₁ ‖y'‖^2` in terms of `‖y‖_{2,σ}^2`.
   - Verified counterexample: `Papers.arxiv_2512_18179.tripleNormSq_eq60a_disproof` (`σ(x) = x`, `q ≡ 4`, `κ_b = κ_r = 0`, `y(x) = x^2`) in `Papers/arxiv_2512_18179/EnergySpace.lean`.
   - Sharp repair: `Papers.arxiv_2512_18179.tripleNormSq_le_norm_sq` (`Papers/arxiv_2512_18179/EnergySpace.lean`) restores the `q₁` factor, yielding full norm equivalence `Papers.arxiv_2512_18179.prop4_norm_equivalence` (`Papers/arxiv_2512_18179/AuxiliaryBVP.lean`).

3. **Global `Q_{σ,0}(0, 1)` regularity vs. axial-flux regularity `Q_{σ,q,0}(0, 1)` (`eq:22`, Proposition 1 at `a2.tex:361, 391, 620–640`, and Proposition 4, `eq:60` at `a2.tex:890, 984, 1024`, `arXiv:2512.18179v1`)**:
   - The distributional resolvent and auxiliary BVP equations establish `(σ u'')' - q u' ∈ H^1(0, 1)`. Under weak degeneracy `(WD)` with `q > 0`, boundary-driven solutions can have `(σ u'')(0) ≠ 0`, so `u''(x) ∼ (σ u'')(0)/σ(x)` fails to lie in `L^2(0, 1)` (for instance when `σ(x) = 4 x^{1/2}` and `q ≡ 1`), preventing `σ u'' ∈ H^2(0, 1)`. Consequently, literal `I - 𝔸` on `Q_{σ,0}(0, 1)` is not surjective onto `ℋ` for any admissible gains, and the auxiliary BVP solution need not lie in `Q_{σ,0}(0, 1)`.
   - Verified counterexamples: `Papers.arxiv_2512_18179.prop1_literal_surjectivity_disproof_at`, `Papers.arxiv_2512_18179.prop1_literal_qsigma_disproof`, and `Papers.arxiv_2512_18179.prop1_literal_surjectivity_disproof` (`Papers/arxiv_2512_18179/ResolventDisproof.lean`); and `Papers.arxiv_2512_18179.prop4_literal_qsigma_disproof` (`Papers/arxiv_2512_18179/AuxiliaryBVP.lean`).
   - Sharp repair: `Papers.arxiv_2512_18179.InQSigmaQZero` (`Q_{σ,q,0}(0, 1)`: `σ u'' ∈ H^1(0, 1)`, `(σ u'')' - q u' ∈ H^1(0, 1)`, and `(σ u'')(0) = 0` under `(SD)`) retains full interior regularity `σ u'' ∈ H^2(a, 1)` for every `0 < a < 1` (`InQSigmaQZero.exists_moment_h2_subinterval`, `auxBVP_exists_moment_h2_subinterval`), yields `m`-dissipativity and density of `beamOperator` (`isMDissipative_beamOperator`, `dense_beamOperatorDomain`), establishes Theorem 1 (`beam_theorem1`) and Proposition 4 (`auxBVP_inQSigmaQZero`), and supports every integration-by-parts and multiplier step in Proposition 2, Lemmas 1–3, and Theorem 2.

4. **Missing boundary energy term in Lemma 1 (`eq:69`, `a2.tex:1035–1039, 1256–1265`, `arXiv:2512.18179v1`)**:
   - Substituting `2 E(t)` (`eq:39`) into `eq:90` (`a2.tex:1256–1264`) introduces the boundary correction `+(α₀/2)(κ_b u(1, t)^2 + κ_r u_x(1, t)^2)` where `α₀ = min(2 - Υ_{σ,q}, 4 e^{-2τ})`, which is absent from `eq:69` (`a2.tex:1035–1039`).
   - Verified counterexamples: `Papers.arxiv_2512_18179.lemma1_literal_eq69_disproof_pos` and `Papers.arxiv_2512_18179.lemma1_literal_eq69_disproof` (along with joint non-vacuity `Papers.arxiv_2512_18179.lemma1_hypotheses_nonvacuous`) in `Papers/arxiv_2512_18179/MultiplierDisproof.lean`, refuting literal `eq:69` under all standing and local hypotheses (`0 < κ_b`, `0 < κ_r`, `0 < t`).
   - Sharp repair and preservation of Lemma 2 & Theorem 2: `Papers.arxiv_2512_18179.lyapunovG_hasDerivWithinAt_le` (`Papers/arxiv_2512_18179/MultiplierEstimate.lean`) includes `+(α₀/2)(κ_b u(1, t)^2 + κ_r u_x(1, t)^2)`. Working directly from `eq:90` (`lyapunovG_hasDerivWithinAt_le_boundaryForm`) and the Proposition 2 damping, `multiplierBoundaryForm_add_delay_le_C0` and `lyapunov_deriv_boundary_le_C0` (`Papers/arxiv_2512_18179/StabilizationConstants.lean`) show that Lemma 2 (`integral_beamEnergy_le_lyapunovL`) and Theorem 2 (`beam_theorem2`) hold verbatim with the unmodified paper constants `C₀` (`lyapunovBoundaryConstC0`) and `M_{κ_b,κ_r}` (`canonicalDecayConstM`).

5. **Minor typographical slips (`arXiv:2512.18179v1`)**:
   - `eq:31` (`a2.tex:472–473`) prints `e^{-r}` instead of `e^{-τ}` in `Λ₁` and `Λ₃(f, h)`; formalized with `e^{-τ}` (`resolventLambda3` in `Papers/arxiv_2512_18179/SemigroupSetup.lean`).
   - Proposition 2 (`a2.tex:684`) prints `(WS)` instead of `(WD)`; formalized for both `(WD)` and `(SD)` (`beamEnergy_hasDerivWithinAt_le_of_isClassicalSolution` in `Papers/arxiv_2512_18179/EnergyLyapunov.lean`).

## Verification

Build the umbrella module and verify the axiom profile:

```bash
lake build
lake exe runLinter --no-build
```
