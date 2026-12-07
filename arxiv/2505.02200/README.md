# Formalization of `arXiv:2505.02200v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eduard Emelyanov, *Automatic boundedness of some operators between ordered and topological vector spaces* (`arXiv:2505.02200v2`).

## Formalization Notes

Formalization notes for Eduard Emelyanov, *Automatic boundedness of some operators between ordered and topological vector spaces* (`arXiv:2505.02200v2`, `autho-cont-in-OBS-arXiv-11-03-2026.tex`).

### 1. Closedness of the Positive Cone in Proposition 2.15 and Corollary 2.16

- **Source location**: `autho-cont-in-OBS-arXiv-11-03-2026.tex` (`arXiv:2505.02200v2`), Proposition 2.15 (lines 336–351) and Corollary 2.16 (lines 353–355).
- **Note**: Both results assume only that `X` is a *normal* ordered Banach space (`IsNormalCone X`) without assuming that its positive cone `X_+` is closed (`IsClosed {x : X | 0 ≤ x}`). In line 346 of the proof of Proposition 2.15, the source invokes Aliprantis–Tourky (*Cones and Duality*, Theorem 2.23) to deduce `y_n ↓ 0` (`IsGLB (Set.range y) 0`) from `0 ≤ y_0 ≤ y_n` and `‖2^{1-n} u‖ → 0`; Theorem 2.23 of Aliprantis–Tourky requires the positive cone to be closed so that arbitrary lower bounds `w` of `{y_n}` satisfy `w ≤ 0`.
- **Counterexample (`exists_normal_obs_isOrderToTopContinuous_not_isOrderToTopBounded`)**: Equip the Banach space `X = lp (fun _ : ℕ ↦ ℝ) 1` with the pointed convex cone `K = {0} ∪ {x : X | ∀ n : ℕ, 0 < x n}`. For `0 ≤_K x ≤_K y`, coordinatewise monotonicity `0 ≤ x n ≤ y n` gives `‖x‖ ≤ ‖y‖`, so `X` is a normal ordered Banach space (`IsNormalCone X` holds with constant `1`), while `K` is not closed (since `e_0 + 2^{-k} u → e_0 ∉ K` where `u n = 2^{-n}`). In `(X, ≤_K)`, every nonempty set with greatest lower bound `0` contains `0` (otherwise `w = -e_0` is a lower bound not below `0`), so every order-convergent net to `0` is eventually `0`. Consequently, every `ℝ`-linear functional `T : X →ₗ[ℝ] ℝ` into the Banach space `ℝ` is both order-to-norm continuous (`IsOrderToTopContinuous T`) and order-to-weak continuous into `WeakSpace ℝ ℝ` (`IsOrderToTopContinuous ((toWeakSpace ℝ ℝ).toLinearMap.comp T)`). However, the order interval `[0, u]` contains the infinite linearly independent sequence `v_k = (1/2) u + 2^{-(k+2)} e_k`, so extending `{v_k}` to a Hamel basis produces an `ℝ`-linear functional `T : X →ₗ[ℝ] ℝ` with `T(v_k) = k`, which is not order-to-norm bounded (`¬ IsOrderToTopBounded T`).
- **Resolution**: Proposition 2.15 (`isOrderToTopBounded_of_isOrderToTopContinuous_of_dualTopology`, along with `isOrderToTopBounded_of_isOrderToWeakContinuous` and `isOrderToTopBounded_of_isOrderToWeakStarContinuous`) and Corollary 2.16 are formalized with the additional hypothesis `IsClosed {x : X | 0 ≤ x}`. Corollary 2.17 (lines 360–362) already assumes a closed generating normal cone and holds as stated.

## Source & Attribution

- **Title**: *Automatic boundedness of some operators between ordered and topological vector spaces*
- **Author(s)**: Eduard Emelyanov
- **Copyright**: Copyright © 2026 Eduard Emelyanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02200 (`arXiv:2505.02200v2`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, propositions, corollaries, sharpness examples, and formalization notes counterexamples from `autho-cont-in-OBS-arXiv-11-03-2026.tex` (`arXiv:2505.02200v2`) are formalized in `Papers/arxiv_2505_02200/` inside `namespace Papers.arxiv_2505_02200` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In Proposition 2.15 and Corollary 2.16, closedness of the positive cone `X_+` of the normal ordered Banach space `X` is required in addition to normality; both amended theorems and a counterexample without closedness are included (see `## Formalization Notes`).

## Module Map

- `Papers/arxiv_2505_02200/Convergence.lean`: net order convergence (`OrderTendsto`), relative uniform convergence (`RuTendsto`), collective convergences (`CollRuTendsto`, `CollOrderTendsto`, `CollTopTendsto`), sequential (`σ`) versions, and Archimedean ordered real vector spaces (`IsArchimedeanOVS`).
- `Papers/arxiv_2505_02200/OperatorClasses.lean`: single-operator classes (Definition 1.1) and collective operator-set classes (Definition 1.2), universe-polymorphic net bridges, and singleton equivalences.
- `Papers/arxiv_2505_02200/RuToTopContinuity.lean`: coincidence of collectively order-to-topology bounded and collectively `ru`-to-topology continuous operator sets (Theorem 2.1, Corollary 2.2), and order-to-topology boundedness of order-to-topology continuous operators on Archimedean OVSs with generating cones (Theorem 2.3, Corollary 2.4).
- `Papers/arxiv_2505_02200/AutomaticBoundedness.lean`: collective boundedness of collectively order-to-topology bounded sets (Theorem 2.5), uniform boundedness, automatic norm boundedness, continuity of order-bounded and order-to-weak compact operators, power boundedness, and semigroup equicontinuity (Corollaries 2.6–2.11), and coincidence of operator classes on OBSs with closed generating normal cones (Proposition 2.12, Corollaries 2.13–2.14).
- `Papers/arxiv_2505_02200/Sharpness.lean`: the three sharpness examples following Theorem 2.5 (`autho-cont-in-OBS-arXiv-11-03-2026.tex`, lines 264–267) on `c_{00} = WithLp ⊤ (ℕ →₀ ℝ)` (incompleteness), `ℓ²` with trivial cone `{0}` (non-generating cone), and `ℓ²` with `{0} ∪ {x | 0 < φ x}` (non-closed cone).
- `Papers/arxiv_2505_02200/DualTopologyBoundedness.lean`: automatic order-to-norm boundedness and norm boundedness of order-to-topology continuous operators into Banach spaces equipped with dual topologies (Proposition 2.15, Corollary 2.16, and Corollary 2.17), together with the counterexample on `lp (fun _ : ℕ ↦ ℝ) 1` (`exists_normal_obs_isOrderToTopContinuous_not_isOrderToTopBounded`, witnessing both norm and weak `σ(ℝ, ℝ*)` continuity) showing that closedness of the normal cone is essential in Proposition 2.15 and Corollary 2.16.
