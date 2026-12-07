# On the Complexity of Horizontal Unitracks (`arXiv:2510.10388v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ivan Molodyk, *On the Complexity of Bicycle Unitracks* (compiled LaTeX title: *On the Complexity of Horizontal Unitracks.*), [`arXiv:2510.10388v1`](https://arxiv.org/abs/2510.10388).

## Source & Attribution

- **Title**: *On the Complexity of Bicycle Unitracks* (compiled LaTeX title: *On the Complexity of Horizontal Unitracks.*)
- **Author(s)**: Ivan Molodyk
- **Copyright**: Copyright © 2025 Ivan Molodyk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.10388 (`arXiv:2510.10388v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, propositions, lemmas, corollaries, and theorems from `main.tex` (lines 1–710, `arXiv:2510.10388v1`) are formalized inside `namespace Papers.arxiv_2510_10388` on canonical `EuclideanSpace ℝ (Fin 2)` planar carriers and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The three open problems posed in Sections 1 and 4 (Conjectures 4.5 / E, 4.6 / E', and 4.4 / G) are formalized as canonical `Prop` definitions (`ConjectureIterateSelfIntersects`, `ConjectureUnitrackSelfIntersects`, `ConjectureVertAmplUnbounded`), together with the implication `ConjectureIterateSelfIntersects → ConjectureUnitrackSelfIntersects`.

## Module Map

| Module | Source section / theorems | Contents |
| :--- | :--- | :--- |
| [`Curves.lean`](Papers/arxiv_2510_10388/Curves.lean) | Sec. 2 (Lemma 2.1, Proposition 2.2) | Immersed planar curves `X` (`ImmersedPlanarCurve`), unit tangent `unitTangent`, arc length `curveLength`, bicycle map `φ : X → X` (`bicycleMap`), Lemma 2.1, repaired Proposition 2.2 (`maxY_lt_bicycleMap_of_left_lt`), non-vacuity witness `locMaxWitnessCurve`, and counterexample `locMaxCounterexample_witness` / `not_prop_loc_maximum` |
| [`NaturalParam.lean`](Papers/arxiv_2510_10388/NaturalParam.lean) | Sec. 2–3 (Lemma 2.1) | Arc-length function `arcLength`, smooth inverse `arcLengthInv`, natural parametrization `naturalParam`, curvature integral formula `curveLength_bicycleMap_eq_integral_sqrt_one_add_curvature_sq`, straight-line characterization, higher-order endpoint flatness equivalence, and the space `Y` of horizontal unitrack seeds (`HorizontalUnitrack`) |
| [`HorizontalUnitrack.lean`](Papers/arxiv_2510_10388/HorizontalUnitrack.lean) | Sec. 3–4 (Proposition 3.1, Theorems A, F) | Modified bicycle map `φ : Y → Y` (`unitrackMap`), iterates `γ_n` (`unitrackIter`), Proposition 3.1 (`isHorizontalUnitrack_unitrackMap`), trivial unitracks (`straightUnitrack`), **Theorem A** (`curveLength_unitrackIter_strictMono`, `curveLength_unitrackIter_monotone`), amplitudes `H`/`V`, and **Theorem F** (`verticalAmplitude_unitrackIter_strictMono`) |
| [`OrientedArea.lean`](Papers/arxiv_2510_10388/OrientedArea.lean) | Sec. 1, 4 (Theorem C) | Oriented area `orientedArea`, exact change formula `orientedArea_unitrackMap_sub`, smooth turning angle lifting `exists_turningAngle`, `-π k` turning-number formula `exists_turningNumber_orientedArea_unitrackIter`, all-iterate invariance for zero turning / `x' > 0` graphs (`orientedArea_unitrackIter_eq_of_x_deriv_pos`), `bumpGraphUnitrack` witness, and unit-turning loop witness `loopUnitrack` / `not_forall_orientedArea_unitrackMap_eq` |
| [`UnitrackRay.lean`](Papers/arxiv_2510_10388/UnitrackRay.lean) | Sec. 1, 3, 4 (Fig. 1, Conjectures 4.4–4.6 / E, E', G) | Explicit non-trivial Finn/Wagon witness `finnExample` (`finnFun_eq_of_mem_Ioo`), `C^∞` unit-speed immersed glued unitrack ray `unitrackRay` on `[0, ∞)` (`contDiffOn_unitrackRay`, `norm_derivWithin_unitrackRay_eq_one`), front-track containment `unitrackRay_front_image_eq`, and open Conjectures 4.4 (G), 4.5 (E), and 4.6 (E') |
| [`Zeros.lean`](Papers/arxiv_2510_10388/Zeros.lean) | Sec. 1, 4 (Proposition 4.1, Theorem D) | Zero sets `zeroSet`, integrating factor `y(t) exp(s(t))`, **Proposition 4.1 (Theorem D)** (`exists_strictMono_zeros_unitrackMap`, `zeroSet_encard_ge_unitrackMap`, `zeroSet_ncard_lt_unitrackMap`, `zeroSet_ncard_unitrackIter_ge`), and non-vacuity witness `unitrackMap_finnExample_zeroSet_finite` / `unitrackMap_finnExample_zeroSet_ncard` |
| [`GraphsTheorem.lean`](Papers/arxiv_2510_10388/GraphsTheorem.lean) | Sec. 4–5 (Theorem 4.2 / Theorem I, Propositions 5.1–5.2, Corollaries 5.3–5.5, Lemmas 5.6–5.7, Propositions 5.8–5.9) | Smooth graph condition `IsSmoothGraphOnUnitInterval`, displacement `s_n` (`horizontalStep`), Propositions 5.1–5.2, Corollary 5.3 (`limitX`), Corollaries 5.4–5.5, Lemmas 5.6–5.7, Propositions 5.8–5.9, and **Theorem 4.2 (Theorem I)** (`isTrivial_of_forall_isSmoothGraph`, `forall_eq_zero_of_forall_isSmoothGraph`, `exists_not_isSmoothGraph_of_not_isTrivial`, `isTrivial_of_forall_isSmoothGraph_univ`) |
| [`HorizontalAmplitude.lean`](Papers/arxiv_2510_10388/HorizontalAmplitude.lean) | Sec. 1, 4, 6 (Theorem 4.3 / Theorems B, H, Propositions 6.1–6.2, Corollary 6.3, Proposition 6.4) | Leftmost/rightmost coordinates `l_n`, `r_n`, Proposition 6.1, vertical tangencies at the first non-graph iterate and leftmost points (Proposition 6.2, `exists_index_forall_leftMost_hasVerticalTangent`), Corollary 6.3, Proposition 6.4, **Theorem 4.3 (Theorem H)** (`horizontalAmplitude_unitrackIter_bounds`, `horizontalAmplitude_unitrackIter_tendsto_atTop`, `horizontalAmplitude_unitrackIter_monotone_from`, `horizontalAmplitude_unitrackIter_monotone_of_rightMostX_eq_one`), and **Theorem B** (`curveLength_unitrackIter_tendsto_atTop`, `curveLength_unitrackIter_unbounded`) |
| [`AmplitudeCounterexamples.lean`](Papers/arxiv_2510_10388/AmplitudeCounterexamples.lean) | Sec. 4, 6 (Theorem 4.3) | Counterexamples `largeRightUnitrack` and `nonMonotoneHorAmplUnitrack` with disproofs `largeRightUnitrack_not_exists_pos_c2`, `largeRightUnitrack_not_exists_pos_c2_ge_one`, `not_theorem_hor_ampl_pos_c2`, `horizontalAmplitude_unitrackIter_one_lt_zero`, and `not_theorem_hor_ampl_monotone` |

## Formalization Notes

Three minor hypothesis refinements identified against `main.tex` (`arXiv:2510.10388v1`) are resolved with explicit Lean 4 counterexamples, disproof theorems under standard Lean axioms, and sharp repaired theorems covering all downstream results:

1. **Endpoint strictness in Proposition 2.2 (Section 2, `main.tex:190-193`, `arXiv:2510.10388v1`)**:
   - Attaining the global maximum of `y` at an interior point `t₀ ∈ (a, b)` does not preclude also attaining the same maximum at the left endpoint `a`. For `γ(t) = (t, -expNegInvGlue (t - 1/2))` on `[0, 1]` (`Curves.lean`: `locMaxCounterexampleCurve`, `locMaxCounterexample_witness`, `not_prop_loc_maximum`), `y` is non-constant, attains its maximum `0` on `[0, 1/2]` (hence in `(0, 1)`), and satisfies `(bicycleMap γ).1.maxY = 0 = γ.1.maxY`.
   - Adding the natural boundary-strictness hypothesis `γ.y γ.a < γ.1.maxY` (or `γ.y γ.a < γ.1.maxY ∧ γ.y γ.b < γ.1.maxY`) yields the sharp repairs `maxY_lt_bicycleMap_of_left_lt`, `maxY_lt_bicycleMap_of_strict_interior`, and dual `bicycleMap_minY_lt_of_lt_left` (`Curves.lean`), under which Theorem F (`HorizontalUnitrack.lean`) holds unconditionally for every non-trivial horizontal unitrack.

2. **Zero turning-number hypothesis in Theorem C (Section 1, `main.tex:134`, `arXiv:2510.10388v1`)**:
   - Every horizontal unitrack `γ ∈ Y` admits a smooth turning angle `θ` with `γ.unitTangent t = (cos (θ t), sin (θ t))` and `θ(b) - θ(a) = 2π k` for an integer turning number `k : ℤ` (`OrientedArea.lean`: `exists_turningAngle`, `exists_turningNumber_orientedArea_unitrackIter`), and the exact area change per iteration is `-(θ(b) - θ(a)) / 2 = -π k` (`orientedArea_unitrackMap_of_turning_angle`).
   - Consequently, oriented area invariance requires turning number `k = 0` (which holds automatically for graphs and any curve with `x'(t) > 0`, propagated to all iterates in `orientedArea_unitrackIter_eq_of_x_deriv_pos`). For the unit-turning `C^∞` loop `loopUnitrack ∈ Y` with `θ(1) - θ(0) = 2π` (`OrientedArea.lean`), `orientedArea (unitrackMap loopUnitrack) = orientedArea loopUnitrack - π`, formalized in `orientedArea_unitrackMap_loopUnitrack` and `not_forall_orientedArea_unitrackMap_eq`.

3. **Constant `c_2` sign and monotonicity index range in Theorem 4.3 / Theorem H (Section 4, `main.tex:268-274`, and Section 6.3, `main.tex:662`, `arXiv:2510.10388v1`)**:
   - *Sign of `c_2`*: For `largeRightUnitrack(t) = (t + 200 β(t), β(t))` (`AmplitudeCounterexamples.lean`), `r_0 = max x_0 > 4`, so `H(γ_0) > 4` and `H(γ_1) > 3`, precluding `c_2 > 0` in `H(γ_n) ≤ 2n - c_2` for all `n ≥ 0` or even `n ≥ 1` (`largeRightUnitrack_not_exists_pos_c2`, `largeRightUnitrack_not_exists_pos_c2_ge_one`, `not_theorem_hor_ampl_pos_c2`). Allowing `c_2 : ℝ` (`c_1 > 0`), `horizontalAmplitude_unitrackIter_bounds` holds for all `n ∈ ℕ` and every non-trivial `γ_0 ∈ Y`.
   - *Monotonicity threshold*: Section 6.3 establishes `l_{n+1} ≤ l_n - 1` for `n ≥ N + 1` once a vertical tangency with `x_N(t_v) < 1` appears, yielding `H(γ_n) ≤ H(γ_{n+1})` for all `n ≥ N + 1` (`horizontalAmplitude_unitrackIter_monotone_from`) and globally for all `n ≥ 0` whenever `r_0 = 1` (`horizontalAmplitude_unitrackIter_monotone_of_rightMostX_eq_one`, which includes all smooth graphs). When `r_0 > 1`, the first step can strictly decrease horizontal amplitude: `nonMonotoneHorAmplUnitrack ∈ Y` (`AmplitudeCounterexamples.lean`) satisfies `H(γ_1) < H(γ_0)` (`horizontalAmplitude_unitrackIter_one_lt_zero`, `not_theorem_hor_ampl_monotone`). Downstream **Theorem B** (`curveLength_unitrackIter_tendsto_atTop`, `curveLength_unitrackIter_unbounded`) depends only on `H(γ_n) → +∞` and holds unconditionally.

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2510_10388
```
