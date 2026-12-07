# A Surrogate Value Function Formulation for Bilevel Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, and Meiqi
Ma, *"A Surrogate Value Function Formulation for Bilevel Optimization"* (`arXiv:2510.16818v1`,
2025-10-19).

## Formalization Notes

The notes below record two minor statement discrepancies identified while formalizing
Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, and Meiqi Ma, *"A Surrogate Value Function Formulation for
Bilevel Optimization"*, `arXiv:2510.16818v1` (`SPALapproxVP-251019.tex`),
together with their Lean counterexamples and amended statements.

---

### 1. Proposition 2.1(ii) — Fixed Subscript `W_{y^*}(x^*)` Inside `\bigcup_{y \in S(x^*)}`

- **Source location**: `SPALapproxVP-251019.tex`,
  Proposition 2.1(ii), line 724 (`arXiv:2510.16818v1`).
- **Statement note**: Under uniform boundedness of `Y(x)` around `x^*` and lower-level MFCQ at every
  `y \in S(x^*)`, line 724 displays
  \[
    \partial^c V(x^*) \subseteq \mathrm{co} \bigcup_{y \in S(x^*)} W_{y^*}(x^*).
  \]
  Unlike parts (i) and (iii), part (ii) does not fix a distinguished point `y^* \in S(x^*)`; when
  `S(x^*)` has multiple minimizers contributing distinct sensitivity slopes, fixing any single
  `y^* \in S(x^*)` makes `\mathrm{co}\, W_{y^*}(x^*)` strictly smaller than `\partial^c V(x^*)`. The
  intended union in Mordukhovich (2006, Corollary 1.109) varies the subscript `y` across the
  solution set:
  \[
    \partial^c V(x^*) \subseteq \mathrm{co} \bigcup_{y \in S(x^*)} W_y(x^*).
  \]
- **Lean counterexample**: `Papers.arxiv_2510_16818.prop2_1_ii_fixed_subscript_counterexample` in
  `Papers/arxiv_2510_16818/ValueSubdiff.lean` constructs a smooth bilevel program
  `P : BilevelProgram 1 1 2` (`f(x, y) = (y^2 - 1)^2 + x y`, `g_0(x, y) = y - 1 \le 0`,
  `g_1(x, y) = -y - 1 \le 0`, so `Y(x) = [-1, 1]` is compact and uniformly bounded and lower-level
  MFCQ holds at every `y \in S(0) = \{-1, 1\}`) where `\partial^c V(0) = [-1, 1]`, while for each
  fixed `y^* \in S(0)` the set `\mathrm{co}\, W_{y^*}(0) = \{y^*\}` is a singleton not containing
  `\partial^c V(0)`.
- **Amended Lean theorem**:
  `Papers.arxiv_2510_16818.BilevelProgram.isLocallyLipschitzAt_and_clarkeSubdiff_subset_of_uniformlyBounded`
  in `Papers/arxiv_2510_16818/ValueSubdiff.lean` proves local Lipschitz continuity of `V` at `x^*`
  and `\partial^c V(x^*) \subseteq \mathrm{convexHull}\,\mathbb{R}\,(\bigcup_{y \in S(x^*)} W_y(x^*))`.

---

### 2. Theorem 3.6(ii) — Implicit Lower-Level Feasibility `\bar{u} \in Y(\bar{x})`

- **Source location**: `SPALapproxVP-251019.tex`,
  Theorem 3.6(ii), lines 1405–1413 (`arXiv:2510.16818v1`).
- **Statement note**: Theorem 3.6(ii) states that if `(\bar{x}, \bar{y})` is a stationary point of
  `(VP)`, `f(x, y)` is jointly convex, `g(x, y)` is jointly quasiconvex, and
  `M(\bar{x}, \bar{u}) = \{\bar{s}\}`, then `(\bar{x}, \bar{y}, \bar{u}, \bar{s})` is an
  S-stationary point of `(SVF)`. However, the multiplier set `M(x^*, y)` defined in
  Proposition 2.1(i) (`SPALapproxVP-251019.tex`, lines 716–721) imposes only
  `0 = \nabla_2 f(x^*, y) + s \nabla_2 g(x^*, y)`, `s \ge 0`, and `\langle g(x^*, y), s \rangle = 0`,
  without requiring `g(x^*, y) \le 0`. Consequently, an infeasible unconstrained critical point
  `\bar{u} \notin Y(\bar{x})` (`g(\bar{x}, \bar{u}) > 0`) can satisfy `M(\bar{x}, \bar{u}) = \{0\}`
  while violating the complementarity feasibility condition `g(\bar{x}, \bar{u}) \le 0` of `(SVF)`.
  Notice that the proof on line 1437 uses `\bar{u} \in S(\bar{x})`, which holds once
  `\bar{u} \in Y(\bar{x})` is included.
- **Lean counterexample**: `Papers.arxiv_2510_16818.thm3_6_ii_infeasible_uBar_counterexample` in
  `Papers/arxiv_2510_16818/StationarityRelations.lean` exhibits a smooth convex bilevel program
  `P : BilevelProgram 1 1 1` (`F(x, y) = x^2 + y^2`, `f(x, y) = (y - 1)^2`, `g_0(x, y) = y \le 0`)
  where `(\bar{x}, \bar{y}) = (0, 0)` is the global optimal solution and a stationary point of
  `(VP)`, and `\bar{u} = 1` satisfies `M(0, 1) = \{0\}`, yet `g_0(0, 1) = 1 > 0` so `(0, 0, 1, 0)` is
  neither feasible nor S-stationary for `(SVF)`.
- **Amended Lean theorems**:
  `Papers.arxiv_2510_16818.BilevelProgram.IsVPStationary.isSStationarySVF` in
  `Papers/arxiv_2510_16818/StationarityRelations.lean` adds the explicit lower-level feasibility
  hypothesis `P.IsLowerFeasible xBar uBar` (`\bar{u} \in Y(\bar{x})`), and
  `Papers.arxiv_2510_16818.BilevelProgram.IsVPStationary.isSStationarySVF_of_hasLowerLICQ`
  formalizes the companion Figure 2 implication assuming `uBar \in P.lowerSolSet xBar` and
  `P.HasLowerLICQ xBar uBar`.

## Source & Attribution

- **Title**: *A Surrogate Value Function Formulation for Bilevel Optimization*
- **Author(s)**: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Meiqi Ma
- **Copyright**: Copyright © 2025 Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Meiqi Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16818 (`arXiv:2510.16818v1`); arXiv math.OC (2025-10-19)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All deductive definitions, propositions, lemmas, theorems, corollaries, counterexample derivations,
and schematic relationships across Sections 1–5 of `arXiv:2510.16818v1` (including the cited
variational-analysis value-function results in Proposition 2.1(i)–(iii) and the smooth
finite-dimensional MPEC Fritz-John / Mordukhovich stationarity theorem of Ye (2005), Corollary 2.1)
are proved in Lean 4 inside `namespace Papers.arxiv_2510_16818` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms or unproved
conjecture hypotheses.

Section 5.3's floating-point numerical solver runs, summary table, and empirical plots (Table 1, and the four-panel performance-profile figure, on BOLIB and Mirrlees benchmark instances) are empirical
computational evaluations outside deductive scope; the mathematical Dolan–Moré performance-profile
definitions and basic properties from Section 5.2 are formalized in `Smoothing.lean`. Two minor
statement discrepancies in Proposition 2.1(ii) and Theorem 3.6(ii) of `arXiv:2510.16818v1` are
documented with smooth counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | File | Key Formalized Results |
|:--- |:--- |:--- |
| Sections 1 & 2 (Formulations `(BP)`, `(VP)`, `(KP)`, `(CP)`, `(SVF)`) | `Defs.lean` | `BilevelProgram`, `lowerFeasibleSet`, `lowerSolSet`, `lowerValue`, `lowerMultiplierSet`, `IsLowerKKTPair`, `bpFeasibleSet`, `IsBPGlobalSol`, `IsBPLocalSol`, `IsVPFeasible`, `IsKPFeasible`, `IsCPFeasible`, `IsSVFFeasible`, `svfFeasibleSet`, `svfSolSet`, `IsSVFGlobalSol`, `IsSVFLocalSol` |
| Sections 2.1, 3.1 & 3.2 (Definitions 2.1 & 3.1; Assumption 3.1; inline stationarity & partial calmness) | `Stationarity.lean` | `activeSet`, `indexIg`, `indexI0`, `indexIs`, `IsWStationarySVF`, `IsCStationarySVF`, `IsMStationarySVF`, `IsSStationarySVF`, `IsSStationaryKP`, `IsVPStationary`, `IsSStationaryCP`, `MPECProgram` (`HasMPECNNAMCQ`, `IsFritzJohnMStationary`, `IsMStationary`), `HasPseudoconvexLagrangian`, `IsVPPartiallyCalmAt`, `IsSVFPartiallyCalmAt` |
| Section 2.1 (Proposition 2.1(i)–(iii)) | `ValueSubdiff.lean` | `toLowerNLP`, `toJointLowerNLP`, `HasLowerMFCQ`, `HasLowerLICQ`, `HasJointLowerAbadieCQ`, `IsInnerSemicontinuousAt`, `IsUniformlyBoundedAround`, `isLocallyLipschitzAt_and_clarkeSubdiff_subset_of_innerSemicontinuous`, `isLocallyLipschitzAt_and_clarkeSubdiff_subset_of_uniformlyBounded`, `prop2_1_ii_fixed_subscript_counterexample`, `convexOn_and_clarkeSubdiffVec_eq_of_jointQuasiconvex_abadie`, `clarkeSubdiffVec_lowerValue_eq_singleton_of_unique_multiplier` |
| Section 2.2 (Example 2.1 & Figure 1) | `Counterexample.lean` | `ex2_1Program`, `ex2_1_lowerSolSet_zero`, `ex2_1_lowerSolSet_neg`, `ex2_1_lowerSolSet_pos`, `ex2_1_strictGlobalOpt`, `ex2_1_bouligandSubdiff_zero`, `ex2_1_clarkeSubdiffVec_zero`, `ex2_1_not_isVPStationary`, `ex2_1_not_vpKKT_with_upperCon`, `ex2_1_not_isKPFeasible`, `ex2_1_isWStationarySVF`, `ex2_1_not_isCStationarySVF` |
| Section 3.1 (Ye 2005 Cor. 2.1; Theorems 3.1–3.4) | `Optimality.lean` | `MPECProgram.isFritzJohnMStationary_of_isLocalMinOn`, `MPECProgram.isMStationary_of_isLocalMinOn_of_hasMPECNNAMCQ`, `isSVFGlobalSol_of_isBPGlobalSol`, `isSVFLocalSol_of_isBPLocalSol`, `isBPLocalSol_of_isSVFSolOn`, `not_toSVFMPEC_hasMPECNNAMCQ`, `isSVFPartiallyCalmAt_of_isVPPartiallyCalmAt`, `isMStationarySVF_of_isSVFLocalSol` |
| Sections 3.2 & 5.1 (Theorems 3.5–3.7; Figure 2; Algorithm 5.1 convergence; joint non-vacuity) | `StationarityRelations.lean` | `IsSStationarySVF.isSStationaryKP`, `IsMStationarySVF.isVPStationary`, `IsVPStationary.isSStationarySVF`, `IsVPStationary.isSStationarySVF_of_hasLowerLICQ`, `thm3_6_ii_infeasible_uBar_counterexample`, `IsSStationarySVF.isSStationaryCP`, `IsMStationarySVF.isVPStationary_of_jointQuasiconvex_abadie`, `IsSStationarySVF.isSStationaryCP_of_jointQuasiconvex_abadie`, `isCStationarySVF_of_sbalAlgorithmSeq`, `exists_bilevelProgram_joint_nonvacuity` |
| Sections 4 & 5 (SBAL smoothing, Lemma 4.1, Theorem 4.1, Algorithm 5.1, Section 5.2 metrics) | `Smoothing.lean` | `sbalAugLag`, `sbalSlack`, `sbalKappa`, `sbalReducedAugLag`, `sbalPhi`, `sbalPsi`, `IsSVFSmoothFeasible`, `svfSmoothSolSet`, `IsSVFSmoothStationary`, `limsup_svfSmoothSolSet_subset_svfSolSet`, `sbalRSeq`, `sbalRhoSeq`, `tendsto_sbalRSeq_zero`, `tendsto_sbalRhoSeq`, `compositeError`, `perfRatioError`, `perfRatioTime`, `perfProfile` |
| Section 4 (Smooth NLP KKT bridge & Theorem 4.2) | `SmoothingStationarity.lean` | `toSVFSmoothNLP`, `toSVFSmoothNLP_isKKTPoint_iff_isSVFSmoothStationary`, `isCStationarySVF_of_tendsto_isSVFSmoothStationary` |
