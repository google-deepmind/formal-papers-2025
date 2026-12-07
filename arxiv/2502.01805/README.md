# Incidence Gain Graphs and Generalized Quadrangles (`arXiv:2502.01805v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ryan McCulloch, *"Incidence Gain Graphs and Generalized Quadrangles"* (`arXiv:2502.01805v1`, Feb 3, 2025; `main.tex`).

## Source & Attribution

- **Title**: *Incidence Gain Graphs and Generalized Quadrangles*
- **Author(s)**: Ryan McCulloch
- **Copyright**: Copyright © 2025 Ryan McCulloch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.01805 (`arXiv:2502.01805v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Coverage (`arXiv:2502.01805v1`, `main.tex:1-399`)**:
  - Formalizes all definitions, constructions, propositions, lemmas, and theorems across Sections 1 and 2, together with finite-order generalized quadrangle parameters `GQ(q + 1, q - 1)` and concrete non-vacuity witnesses over `ZMod 2` (firm, non-thick `GQ(3, 1)`), `ZMod 3` (thick `GQ(4, 2)`), and `ℚ` (infinite thick generalized quadrangle).
  - **Conjecture and open problems at end of Section 2 (`main.tex:381-389`)**: The unproved computer-checked conjecture that the finite `GQ(q + 1, q - 1)` from Theorem 7 is isomorphic to the dual of the Payne generalized quadrangle `P(W(q), x)`, as well as open research Problems 1 and 2, are open research questions in the source paper rather than proved claims; none of the paper's theorems depend on them.

## Formalization Notes

1. **Lemma 4 (`main.tex:173-189`, `arXiv:2502.01805v1`) — literal `d(u, v) ≤ 2` at `u = v` and sharp `d(u, v) = 2` repair:**
   - The compiled statement of Lemma 4 (`main.tex:173-175`) assumes that same-type elements `u, v` satisfy `d(u, v) ≤ 2` and concludes that there is a unique `2`-chain from `u` to `v`.
   - Under all standing hypotheses on linear spaces, gain groups, and nonempty `Λ`, the literal implication fails when `u = v` (`d(u, v) = 0 ≤ 2`):
     - At `u = v = z_{p, λ}` (`main.tex:178-182`), picking any line `b` incident with `p` yields two distinct `2`-chains `(z_{p, λ}, x_p, z_{p, λ})` and `(z_{p, λ}, y_{b, φ(bp)⁻¹ • λ}, z_{p, λ})`.
     - At `u = x_p, v = x_q` (`main.tex:184`), the proof yields `p = q` and `d(u, v) = 0` (unique `0`-chain rather than a `2`-chain, and distinct `2`-chains when `|Λ| ≥ 2`).
     - At `u = y_{b, λ}, v = y_{b', μ}` (`main.tex:188`), uniqueness of the common point `p` uses `b ≠ b'`, which requires `u ≠ v`.
   - Formalized under standard Lean axioms in [`Distances.lean`](Papers/arxiv_2502_01805/Distances.lean):
     - `Papers.arxiv_2502_01805.lemma4_literal_counterexample_general` (every linear space, gain group, nonempty `G`-set `Λ`, and gain `φ`) and `Papers.arxiv_2502_01805.lemma4_literal_counterexample` (closed existential witness on the `3`-point linear space over `Fin 3`).
     - `Papers.arxiv_2502_01805.lemma4_case2` preserving the Case 2 implication (`d(x_p, x_q) ≤ 2 → p = q ∧ d(x_p, x_q) = 0`).
     - Sharp repair `Papers.arxiv_2502_01805.lemma4` (`d(u, v) = 2`) and `Papers.arxiv_2502_01805.lemma4_of_ne_of_le` (`u ≠ v` and `d(u, v) ≤ 2`). Because Theorem 5 (`main.tex:207`) only requires uniqueness of `k`-chains when `d(u, v) = k < 4` (and `0`-chains are trivially unique), all downstream results (Theorem 5, Proposition 6, and Theorem 7) are proved cleanly without modification.
2. **Proposition 2 (`main.tex:130-134`) — chain length `k : ℕ`:**
   - Proposition 2 restricts `k ≥ 1`. The formalized equivalence `Papers.arxiv_2502_01805.chain_lift_iff` and walk-gain identity `Papers.arxiv_2502_01805.chain_lift_label_eq` hold for all `k : ℕ` including `k = 0`.

## Module Architecture

| Module | Source Coverage (`main.tex`) | Key Declarations (`Papers.arxiv_2502_01805.*`) |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2502_01805/Defs.lean) | §1.1 (`main.tex:38-86`) | `IsIncidenceStructure`, `IncidenceEdge`, `walkWord`, `walkGain`, `switchGainFun`, `conjElem`, `toGainGraph`, `ofGainGraph`, `gainGraphEquiv`, `IsWeakGeneralizedPolygon` (extending `IsIncidenceStructure`), `IsWeakGeneralizedQuadrangle`, `IsFirm`, `IsThick`, `IsOvoid`, `IsLinearSpace`, `IsSteinerSystem`, bridges to `Configuration.IsGeneralizedQuadrangle`, `Configuration.IsGeneralizedPolygon`, and `Configuration.IsSteinerTwoDesign` |
| [`Construction.lean`](Papers/arxiv_2502_01805/Construction.lean) | §1.2 (`main.tex:89-151`) | `MPoint`, `MLine`, `instMembershipMLine`, `instIsIncidenceStructureM`, `switchingIso` (Proposition 1), `liftVertex`, `liftWalk`, `IsChain`, `chain_lift_iff`, `chain_lift_label_eq` (Proposition 2), `rho`, `rhoAct` |
| [`Distances.lean`](Papers/arxiv_2502_01805/Distances.lean) | §1.2 (`main.tex:153-189`) | `lemma3_item1`–`lemma3_item4` (Lemma 3), `lemma4_literal_counterexample_general`, `lemma4_literal_counterexample`, `lemma4_case2`, `lemma4`, `lemma4_of_ne_of_le` (Lemma 4) |
| [`MainTheorem.lean`](Papers/arxiv_2502_01805/MainTheorem.lean) | §1.2 (`main.tex:193-258`) | `theorem5_iff`, `isOvoid_range_x`, `theorem5_item2_equiv`, `theorem5_item2_card_lift`, `theorem5_item2_card`, `theorem5_item2_steiner_exists`, `theorem5_item2_steiner`, `theorem5_item3_finite` (Theorem 5); `prop6_injective_iff`, `prop6_surjective_iff`, `prop6_bijective_iff` (Proposition 6) |
| [`AffinePlane.lean`](Papers/arxiv_2502_01805/AffinePlane.lean) | §2 (`main.tex:260-382`) | `affinePlaneToIsLinearSpace`, `instIsLinearSpaceAffinePlane`, `verticalLine`, `nonverticalLine`, `affinePlaneLineEquiv`, `affineGainFun`, `rho_affine_bijective`, `theorem7_isWeakGeneralizedQuadrangle`, `theorem7_toIsGeneralizedQuadrangle`, `theorem7_finite_params`, `theorem7_zmodTwo_firm_not_thick`, `theorem7_zmodThree_thick_gq`, `theorem7_rat_infinite` |
| [`../arxiv-2502.01805.lean`](Papers/arxiv_2502_01805/) | Umbrella | Re-exports all five submodules |

## Canonical Shared Carriers Reused

- Incidence structures, Levi incidence graphs, isomorphisms, partial linear / nondegenerate configurations, tactical parameters, and Steiner 2-designs: `(P L : Type*) [Membership P L]`, `Configuration.leviGraph`, `Configuration.Iso`, `Configuration.PartialLinear`, `Configuration.Nondegenerate`, `Configuration.IsSteinerTwoDesign` (`Mathlib.Combinatorics.Configuration` and `PaperLib.Combinatorics.Configuration.{Tactical,BlockDesign,LeviGraph}`).
- Gain graphs on `Configuration.leviGraph`: `SimpleGraph.GainGraph` (`PaperLib.Combinatorics.SpectralGraph.GainSwitching`), bridged via `gainGraphEquiv`, `op_walkGain_eq_gainGraph_walkGain`, and `walkGain_eq_gainGraph_walkGain`.
- Thick generalized polygons and quadrangles: `Configuration.IsGeneralizedPolygon`, `Configuration.IsGeneralizedQuadrangle` (`PaperLib.Geometry.GeneralizedPolygon.Basic`, `PaperLib.Geometry.Incidence.GeneralizedQuadrangle.Basic`).
- Coordinate affine planes over fields: `Configuration.AffinePlane`, `Configuration.AffinePlaneLine K`, `Configuration.instAffinePlaneCoord K` (`PaperLib.Combinatorics.Configuration.AffinePlane`).
- Free groups, free/regular group actions, and cardinals: `FreeGroup`, `IsCancelSMul`, `MulAction.IsPretransitive`, `Multiplicative`, `Cardinal.mk`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2502_01805'
```
