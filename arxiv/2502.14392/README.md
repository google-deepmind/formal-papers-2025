# Orientation-Reversing Crystallographic Rigidity (`arXiv:2502.14392`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Orientation-Reversing Crystallographic Rigidity*
- **Author(s)**: Jack Esson, Eleftherios Kastis, Bernd Schulze
- **Copyright**: Copyright © 2026 Jack Esson, Eleftherios Kastis, Bernd Schulze (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.14392 (`arXiv:2502.14392v1`); DOI: https://doi.org/10.1007/s00454-026-00873-3; Discrete & Computational Geometry
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, and theorems of `main.tex` (`arXiv:2502.14392`, sections 1–5; section 6 discusses future open directions only). All proofs compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero megatheorems, and zero `sorry`s.

Reused domain foundations are defined upstream in `PaperLib/Combinatorics/RigiditySymmetricFrameworks/` (`TightMultigraph`, `GainGraph/Multigraph`, `OrbitRigidity/AffineMatrix`, `GainGraph/LabelledReduction`), while all paper-specific wallpaper group models, proofs, and characterizations live in `Papers.arxiv_2502_14392`.

## Module Map

- [Papers/arxiv_2502_14392.lean](Papers/arxiv_2502_14392/): root entrypoint exporting all modules.
- [WallpaperGroups.lean](Papers/arxiv_2502_14392/WallpaperGroups.lean): planar isometries `pmElem`, wallpaper subgroups `pmGroup`, `cmGroup`, `pgGroup`, reflection-sign homomorphisms, `pg` horizontal-parity invariant, and 1D trivial symmetric flex space.
- [Defs.lean](Papers/arxiv_2502_14392/Defs.lean): `IsPurelyPeriodic`, `IsWallpaperTight`, `IsPmTight`, `IsCmTight`, `IsPgTight`, $K_1^1$ base graphs (`IsK11GainGraph`), and gained $0$-, $1$-, and loop-$1$-extensions/reductions.
- [Blockers.lean](Papers/arxiv_2502_14392/Blockers.lean): union/intersection edge counts, `(k, l)`-tight connectivity, candidate $1$-reductions (`candidateOneRedLabelled`, `candidateOneRed`), star reattachment `attachStar3`, and `(2, 1)`-tight, periodic, and balanced blockers.
- [Necessity.lean](Papers/arxiv_2502_14392/Necessity.lean): subgroup-containment switching (`lemma:swicth`) and necessity of wallpaper-tightness for minimal orbit rigidity across `pm`, `cm`, and `pg`.
- [ExtensionsAux.lean](Papers/arxiv_2502_14392/ExtensionsAux.lean) & [Extensions.lean](Papers/arxiv_2502_14392/Extensions.lean): minimal orbit rigidity of tight $K_1^1$ base graphs and preservation under gained $0$-, $1$-, and loop-$1$-extensions (including the parallel-triple loop-$1$-extension construction and the `pg` parity obstruction).
- [ReductionsStraight.lean](Papers/arxiv_2502_14392/ReductionsStraight.lean): split-tightness preservation under extensions and gained reductions at degree-$2$, degree-$3$-loop, and loopless $1$-neighbour degree-$3$ vertices.
- [ReductionsTwoNbr.lean](Papers/arxiv_2502_14392/ReductionsTwoNbr.lean): gained $1$-reductions at loopless degree-$3$ vertices with $2$ distinct neighbours.
- [ReductionsThreeNbrAux.lean](Papers/arxiv_2502_14392/ReductionsThreeNbrAux.lean) & [ReductionsThreeNbr.lean](Papers/arxiv_2502_14392/ReductionsThreeNbr.lean): lattice/union counting, gain-space gluing across connected and $1$-vertex intersections, and gained $1$-reductions at loopless degree-$3$ vertices with $3$ distinct neighbours.
- [MainTheorems.lean](Papers/arxiv_2502_14392/MainTheorems.lean): inductive constructibility from $K_1^1$ (`isSplitTight_iff_isConstructibleFromK11With`, `isPmTight_iff_isConstructibleFromK11`), unified and group-specific minimal orbit rigidity characterizations (`isOrbitMinimallyRigid_pmGroup_iff_isPmTight`, `isOrbitMinimallyRigid_cmGroup_iff_isCmTight`, `isOrbitMinimallyRigid_pgGroup_iff_isPgTight`, `isOrbitMinimallyRigid_iff_isWallpaperTight_of_mem_pm_cm_pg`), and concrete multi-vertex positive and sharpness witnesses.
- `## Formalization Notes`: formalization notes (`None.`).

## Key Formalized Statements

| Source Reference | Lean Declaration | Module |
| --- | --- | --- |
| Lemma `\ref{lemma:swicth}` | `exists_isSwitchingEquiv_gain_mem_subgroup`, `exists_reflTransGen_switchVertex_gain_mem_subgroup` | `Necessity.lean` |
| Definition `\ref{DefReflective}` | `IsPurelyPeriodic`, `IsPmTight`, `IsCmTight`, `IsPgTight`, `IsWallpaperTight` | `Defs.lean` |
| Lemma `\ref{NecessityReflective}` | `isWallpaperTight_of_isOrbitMinimallyRigid`, `isPmTight_of_isOrbitMinimallyRigid` | `Necessity.lean` |
| Propositions `\ref{ZeroExt}`, `\ref{OneExt}`, `\ref{LoopOneExt}` | `IsGainedZeroExt.isOrbitMinimallyRigid`, `IsGainedOneExt.isOrbitMinimallyRigid`, `IsGainedLoopOneExt.isOrbitMinimallyRigid` | `Extensions.lean` |
| Propositions `\ref{Degree2}`, `\ref{Degree3Loop}`, `\ref{Degree3Neighbour1}` | `exists_isGainedZeroRedAt_of_degree_two`, `exists_isGainedLoopOneRedAtWith_of_degree_three_loop`, `exists_isGainedOneRedAt_of_degree_three_one_neighbour` | `ReductionsStraight.lean` |
| Proposition `\ref{Degree3Neighbour2}` | `exists_isGainedOneRedAt_of_degree_three_two_neighbours` | `ReductionsTwoNbr.lean` |
| Proposition `\ref{Degree3Neighbour3}` | `exists_isGainedOneRedAt_of_degree_three_three_neighbours` | `ReductionsThreeNbr.lean` |
| Theorem `\ref{Induction}` | `isSplitTight_iff_isConstructibleFromK11With`, `isPmTight_iff_isConstructibleFromK11` | `MainTheorems.lean` |
| Theorem `\ref{Reflective}` | `isOrbitMinimallyRigid_pmGroup_iff_isPmTight` | `MainTheorems.lean` |
| Section 5 Main Theorem (`\Gamma \in \{pm, cm, pg\}`) | `isOrbitMinimallyRigid_iff_isWallpaperTight_of_mem_pm_cm_pg`, `isOrbitMinimallyRigid_cmGroup_iff_isCmTight`, `isOrbitMinimallyRigid_pgGroup_iff_isPgTight` | `MainTheorems.lean` |
