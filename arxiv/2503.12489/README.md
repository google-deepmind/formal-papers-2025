# Formalization of "A new perspective on Willems' fundamental lemma: Universality of persistently exciting inputs"

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **arXiv ID**: `arXiv:2503.12489v2` (`https://arxiv.org/abs/2503.12489`)
- **DOI**: `10.1109/LCSYS.2025.3576276`
- **Authors**: Amir Shakouri, Henk J. van Waarde, M. Kanat Camlibel
- **Formalized Version**: `arXiv:2503.12489v2` (compiled TeX source `root.tex`)
- **Namespace**: `Papers.arxiv_2503_12489`
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Formalization Notes

- **Canonical carriers**: Built directly on `PaperLib.Optimization.BehavioralControl.Willems` (`Matrix.IsControllable`, `Matrix.controlTrajectory`, `Matrix.ltiOutput`, `Matrix.ltiBehavior`, `Matrix.hankelMatrix`, `Matrix.IsPersistentlyExciting`, `Matrix.ioHankelMatrix`, `Matrix.ioHankelSpan`, `Matrix.stateInputMatrix`).
- **Indexing alignment**: The paper indexes the backward matrix recursion from `E_{k-1} = 0` down to `B = E_{-1}` and sets `x(0) = -∑_{i=0}^{k-2} E_i u(i)`. In Lean (`ℕ`-indexed), `backwardMatrixSeq A ζ η i` shifts indices by `+1` so `backwardMatrixSeq A ζ η k = 0`, `backwardMatrixSeq A ζ η 0 = B`, and `specialInitialState k (fun i ↦ E (i + 1)) u` matches `-∑_{i=0}^{k-2} E_{i+1} u(i)` identically.

No mathematical discrepancies were found in the compiled LaTeX source `root.tex` (`arXiv:2503.12489v2`).

### Minor Notation & Indexing Alignments

1. **Negative index `-1` in the backward matrix recursion**:
   - In `arXiv:2503.12489v2`, the backward recurrence is indexed over `i ∈ {-1, 0, …, k - 1}` with terminal condition `E_{k-1} = 0`, step `E_i = A E_{i+1} + ζ η_{i+1}ᵀ`, input matrix `B = E_{-1}`, and initial state `x(0) = -∑_{i=0}^{k-2} E_i u(i)`.
   - In Lean (`ℕ`-indexed), `backwardMatrixSeq A ζ η` shifts indices by `+1` (`E_lean(i) = E_paper(i - 1)`), so `E_lean(k) = 0`, `E_lean(0) = B`, `E_lean(i) = A * E_lean(i + 1) + outerVecMat ζ (η i)` for `i < k`, and `specialInitialState k (fun i ↦ E_lean (i + 1)) u` equals `-∑_{i=0}^{k-2} E_lean(i + 1) *ᵥ u(i)`. All mathematical statements and proofs are identical under this `ℕ`-index shift.
2. **Dimensional positivity hypotheses**:
   - In `arXiv:2503.12489v2`, `n, m, p, L, T ∈ ℕ` denote positive dimensions and horizons (`n ≥ 1`, `m ≥ 1`, `p ≥ 1`, `L ≥ 1`, `L ≤ T`). In Lean, `ℕ` includes `0`, so the hypotheses `(hn1 : 1 ≤ n)`, `(hm1 : 1 ≤ m)`, `(hp1 : 1 ≤ p)`, and `(hL1 : 1 ≤ L)` are stated explicitly where needed (e.g. so `Fin n` and `Fin m` are nonempty, `lastCoordVec n hn1` exists, and output dimension `p ≥ 1` allows embedding `wᵀ` into the first row of `C : Matrix (Fin p) (Fin n) ℝ` in Theorem `\label{th:2}`).

## Source & Attribution

- **Title**: *A new perspective on Willems' fundamental lemma: Universality of persistently exciting inputs*
- **Author(s)**: Amir Shakouri, Henk J. van Waarde, M. Kanat Camlibel
- **Copyright**: Copyright © 2025 Amir Shakouri, Henk J. van Waarde, M. Kanat Camlibel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.12489 (`arXiv:2503.12489v2`); DOI: https://doi.org/10.1109/LCSYS.2025.3576276; arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture & Paper Correspondence

| Lean Module | Paper Sections & Labels | Main Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2503_12489.Defs` | Sec. I–III | `stateInputHankelMatrix`, `rank_stateInputHankelMatrix_of_isControllable`, `ioHankelSpan_le_ltiBehavior_paper`, `willems_fundamental_lemma_paper`, `IsUniversalInput`, `complexSpectrum`, `polyRootSet`, `backwardMatrixSeq`, `backwardMatrixSeq_step`, `specialInitialState` |
| `Papers.arxiv_2503_12489.CyclicConstruction` | Sec. III, Sec. IV-B | `jordanShiftMatrix`, `lastCoordVec`, `firstCoordVec`, `isControllable_jordanShiftMatrix`, `firstCoordVec_dotProduct_pow_mulVec_eq_zero`, `finite_polyRootSet`, `exists_real_not_mem_polyRootSet`, `isControllable_jordanShiftMatrix_of_not_mem_polyRootSet`, `isUnit_aeval_of_disjoint_complexSpectrum` |
| `Papers.arxiv_2503_12489.TrajectoryRollout` | Sec. III (`\label{eq:ker2}`, `\label{eq:final_arg1}`–`\label{eq:final_arg3}`) | `kernel_sum_eq_zero`, `controlTrajectory_phase1`, `controlTrajectory_phase2`, `left_orth_trajectory_identity` |
| `Papers.arxiv_2503_12489.MainResults` | Sec. III, Sec. IV-A (`\label{prop:cor}`, Corollary 5), Sec. IV-B | `exists_rank_deficient_state_of_not_isPersistentlyExciting`, `isUniversalInput_iff_isPersistentlyExciting`, `rank_stateHankel_eq_of_isPersistentlyExciting`, `forall_isControllable_rank_stateHankel_eq_iff_isPersistentlyExciting`, `exists_rank_deficient_state_of_disjoint_complexSpectrum` |
| `Papers.arxiv_2503_12489.Examples` | Sec. II, Sec. V (`\label{ex:sec:V-2}`, Tables 1–2, Fig. 1) | `example1_isControllable`, `example1_ioHankelSpan_eq_ltiBehavior`, `example1_not_isPersistentlyExciting`, `exampleV2_not_isPersistentlyExciting`, `exampleV2_exists_rank_deficient_trajectory`, `exampleV1_not_isPersistentlyExciting`, `exampleV1_redDot_isControllable`, `exampleV1_exists_rank_deficient_trajectory`, `exampleV1_full_rank_witness` |
| `Papers.arxiv_2503_12489` | Barrel export | Re-exports all modules above |
