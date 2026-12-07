# Existence of 2-EFX Allocations of Chores

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jugal Garg and Aniket Murhekar, *"Existence of 2-EFX Allocations of Chores"* (`arXiv:2507.19461v1`, July 2025), proving every compiled definition, proposition, lemma, algorithm, and theorem unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2507_19461`.

## Source & Attribution

- **Title**: *Existence of 2-EFX Allocations of Chores*
- **Author(s)**: Jugal Garg, Aniket Murhekar
- **Preprint Date**: July 2025
- **Copyright**: Copyright © 2025 Jugal Garg, Aniket Murhekar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.19461v1 (`arXiv:2507.19461v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`) for the Lean 4 formalization code and documentation, adapted with attribution from the CC BY 4.0 source preprint.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All external literature results invoked by the paper—Mahara (2025) on integral MPB + pEF1 allocations, Garg–Murhekar–Qin (2025) on earning-restricted competitive equilibrium existence and rounding, and Ebadian–Peters–Shah (2022) / Garg–Murhekar–Qin (2022) on `{1, k}`-priced integral MPB + pEF1 allocations for bivalued chores—are proved from first principles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing upstream `Mathlib`, `Cslib`, and `CslibFrontier` theorems.

## Upstream Reuse

- `Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation` (`Cslib.GameTheory.FairDivision.Indivisible.Basic`): canonical integral allocation carrier (`bundle`, `pairwiseDisjoint`, `IsComplete`, `ofAssignment`).
- `Cslib.Brouwer.exists_mem_iInter_of_kkmCover` (`CslibFrontier.Foundations.Analysis.Brouwer.KKMS`): KKM lemma used to prove integral MPB + pEF1 existence (`MPBExistence.lean`).
- `Cslib.Brouwer.exists_isFixedPt_pi_simplex` (`CslibFrontier.Foundations.Analysis.Brouwer.Simplex`): Brouwer fixed-point theorem on the standard simplex used to prove Theorem 1 on earning-restricted competitive equilibria (`EREquilibrium.lean`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2507_19461.lean` | Public re-export umbrella for the package. |
| `Papers/arxiv_2507_19461/Defs.lean` | `ChoreInstance`, integral/fractional allocations, `λ`-EFX, `λ`-EF`k`, `PO`/`fPO`, bivalued instances, MPB, CE, ER equilibrium, `α`-pEF`k`/`α`-pEFX/`pEF1` (Def. 1), `λ`-EFX-friendly & weakly `λ`-EFX-friendly allocations (Defs. 2 & 4), and `choreSwap` (Def. 3). |
| `Papers/arxiv_2507_19461/Prelims.lean` | First Welfare Theorem (Prop. 1), MPB + `α`-pEF`k`/`α`-pEFX implies `α`-EF`k`/`α`-EFX + `fPO` (Lemma 1), MPB ratio API, and `m ≤ n` exact EFX existence. |
| `Papers/arxiv_2507_19461/Framework.lean` | Algorithm 1 (`algMain`), Phase 2 loop invariants (Lemma 2), `λ`-EFX-friendly framework theorem (Theorem 2), ordered prefix-minimum framework theorem, and weakly `λ`-EFX-friendly framework theorem (Theorem 3). |
| `Papers/arxiv_2507_19461/MPBExistence.lean` | Unconditional proof of integral MPB + pEF1 existence (Mahara 2025) via non-degeneracy perturbation, KKM fixed point, bipartite forest parent orientation, and compactness. |
| `Papers/arxiv_2507_19461/EREquilibrium.lean` | Existence characterization of earning-restricted equilibria (Theorem 1, GMQ25) and acyclic-flow integral rounding (`round_er_equilibrium`). |
| `Papers/arxiv_2507_19461/BivaluedMPB.lean` | Unconditional proof of `{1, k}`-priced integral MPB + pEF1 existence for `{1, k}`-bivalued instances (EPS22 / GMQ22). |
| `Papers/arxiv_2507_19461/Bivalued.lean` | Weak `(2 - 1/k)`-EFX-friendliness (Lemma 4), MPB preservation across Algorithm 1 swaps, and `(2 - 1/k)`-EFX + `fPO`/`PO` existence for `{1, k}`- and `{a, b}`-bivalued instances (Theorem 6). |
| `Papers/arxiv_2507_19461/Applications.lean` | `2`-EFX-friendliness of MPB + pEF1 (Lemma 3), `2`-EFX existence (Theorem 4), `4`-EFX existence from ER equilibrium and unconditionally (Theorem 5), exact EFX for `m ≤ 2n` (Theorem 7), and concrete non-vacuity witnesses. |

## Paper-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2507_19461`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2 model: additive chore instances, `λ`-EFX, `λ`-EF`k`, `PO`, `fPO`, MPB, CE, ER equilibrium | `ChoreInstance`, `ChoreInstance.IsLambdaEFX`, `ChoreInstance.IsEFX`, `ChoreInstance.IsLambdaEFk`, `ChoreInstance.IsEF1`, `ChoreInstance.IsPO`, `ChoreInstance.IsFPOFrac`, `ChoreInstance.IsFPO`, `ChoreInstance.IsMPBFrac`, `ChoreInstance.IsMPB`, `ChoreInstance.IsCE`, `ChoreInstance.IsEREquilibrium` |
| Proposition 1 (First Welfare Theorem) | `ChoreInstance.first_welfare_theorem`, `ChoreInstance.first_welfare_theorem_integral`, `ChoreInstance.isPO_of_isFPO` |
| Definition 1 (`α`-pEF`k`, `α`-pEFX, `pEF1`) | `IsAlphaPEFk`, `IsAlphaPEFX`, `IsPEF1` |
| Lemma 1 (MPB + `α`-pEF`k`/`α`-pEFX → `α`-EF`k`/`α`-EFX + `fPO`) | `ChoreInstance.mpb_pefk_implies_efk_fpo`, `ChoreInstance.mpb_pefx_implies_efx_fpo` |
| Theorem 1 (ER equilibrium existence characterization) | `ChoreInstance.exists_er_equilibrium_iff` |
| Definition 2 (`λ`-EFX-friendly allocation) | `ChoreInstance.IsEFXFriendlyWith`, `ChoreInstance.IsEFXFriendly` |
| Definition 3 (chore swap) | `choreSwap`, `isComplete_choreSwap` |
| Algorithm 1 (two-phase framework algorithm) | `ChoreInstance.phase1Alloc`, `ChoreInstance.phase2Step`, `ChoreInstance.phase2State`, `ChoreInstance.algMain`, `ChoreInstance.algMain_iterations_le` |
| Lemma 2 (Phase 2 loop invariants) | `ChoreInstance.phase2_invariants` |
| Theorem 2 (`λ`-EFX-friendly → `λ`-EFX) | `ChoreInstance.framework_theorem`, `ChoreInstance.exists_lambdaEFX_of_isEFXFriendly` |
| Definition 4 (weakly `λ`-EFX-friendly) | `ChoreInstance.IsLowestChore`, `ChoreInstance.IsWeaklyEFXFriendlyWith`, `ChoreInstance.IsWeaklyEFXFriendly` |
| Theorem 3 (weakly `λ`-EFX-friendly → `λ`-EFX) | `ChoreInstance.strong_framework_theorem`, `ChoreInstance.exists_lambdaEFX_of_isWeaklyEFXFriendly` |
| Theorem 4 (existence of `2`-EFX allocations) | `ChoreInstance.exists_two_efx` |
| Cited MPB + pEF1 existence (Section 4.1, Mahara 2025) | `ChoreInstance.exists_mpb_pef1` |
| Lemma 3 (MPB + pEF1 → `2`-EFX-friendly) | `ChoreInstance.mpb_pef1_is_two_efx_friendly` |
| Theorem 5 (`4`-EFX from ER equilibrium and unconditionally) | `ChoreInstance.round_er_equilibrium`, `ChoreInstance.four_efx_from_er_equilibrium`, `ChoreInstance.exists_four_efx` |
| Theorem 6 (`(2 - 1/k)`-EFX and `PO`/`fPO` for bivalued chores) | `ChoreInstance.exists_bivalued_mpb_pef1`, `ChoreInstance.exists_bivalued_efx_po`, `ChoreInstance.exists_bivalued_efx_po_general` |
| Lemma 4 (bivalued MPB + pEF1 → weakly `(2 - 1/k)`-EFX-friendly) | `ChoreInstance.bivalued_pef1_is_weakly_efx_friendly` |
| Theorem 7 (exact EFX for `m ≤ 2n`) | `ChoreInstance.exists_efx_small_chores`, `ChoreInstance.exists_efx_small_chores_keeping_singletons` |

## Modeling and Proof Architecture

- **Standing assumptions**: In accordance with Section 2, a `ChoreInstance n m` carries strictly positive additive disutilities `0 < d_{ij}` for `n` agents and `m` chores, and existence theorems explicitly carry the non-empty agent set hypothesis `0 < n` (and `n ≤ m` in `mpb_pef1_is_two_efx_friendly` and `bivalued_pef1_is_weakly_efx_friendly` where Definitions 2 and 4 require nonempty bundles `|X_i| ≥ 1`).
- **Ordered prefix-minimum framework refinement**: In `Framework.lean`, `ChoreInstance.ordered_weak_framework_theorem` establishes the Algorithm 1 invariant under the ordered prefix-minimum condition `IsOrderedWeaklyEFXFriendlyWith`, simultaneously covering both literal weakly `λ`-EFX-friendly inputs (Theorem 3) and the two-phase reverse/forward round-robin allocation for `n < m ≤ 2n` (Theorem 7) while tracking singleton-bundle preservation for agents with empty low bundles (used in the `|H| > n` case of Theorem 5).
- **Iteration complexity**: Algorithm 1 (`ChoreInstance.algMain`) executes `|N_H|` Phase 1 picks and `|N_H|` Phase 2 iterations (`2 * |N_H| ≤ 2 * n`, recorded in `ChoreInstance.algMain_iterations_le`). Formalizing Turing-machine polynomial-time complexity bounds is out of scope for the real-valued mathematical model; all existential and algorithmic correctness guarantees are proved directly on `ChoreInstance.algMain`.
