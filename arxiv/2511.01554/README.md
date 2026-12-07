# Learning What to Say and How Precisely: Efficient Communication via Differentiable Discrete Communication Learning (`arXiv:2511.01554v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, derivations, and algorithms in `arXiv:2511.01554v1`.

## Formalization Notes

The notes below record a notation discrepancy in `arXiv:2511.01554v1` encountered during Lean 4 formalization, together with its counterexample and unified resolution in `namespace Papers.arxiv_2511_01554`.

### 1. Quantization Rule and Bin-Center Pairing in Appendix A.1 (`iclr2026_conference.tex:355-358`)

- **Compiled source text (`arXiv:2511.01554v1`, `iclr2026_conference.tex:355-358` and Theorem A.1 at `iclr2026_conference.tex:374-377`)**:
  Section A.1 defines the integer message via nearest-grid rounding in Eq. (2),
  `m = ⌊z' / δ + 1 / 2⌋` (as also used in Appendix B Eq. (21) at lines 650–657), and on line 358
  writes the reconstruction center as `C(m) = (m + 1 / 2) * δ` (whereas Step 1 of the proof of
  Theorem A.1 on lines 445–446 pairs `C(m) = (m + 1 / 2) * δ` with floor truncation
  `m = ⌊z' / δ⌋`). Theorem A.1 states that for the procedure of Section A.1, the reconstruction
  error `e = ẑ - z` follows `U(-δ / 2, δ / 2)`.
- **Note**:
  The rounding rule `m = ⌊z' / δ + 1 / 2⌋` partitions `ℝ` into half-open bins
  `[(m - 1 / 2) * δ, (m + 1 / 2) * δ)` whose midpoint is `m * δ`, whereas `(m + 1 / 2) * δ` is the
  midpoint of `[m * δ, (m + 1) * δ)` corresponding to floor truncation `m = ⌊z' / δ⌋`. Combining
  `m = ⌊(z + ε) / δ + 1 / 2⌋` simultaneously with `C(m) = (m + 1 / 2) * δ` shifts the
  reconstruction by `+δ / 2`, so for every `δ > 0` and all `z, ε ∈ ℝ`, the resulting error
  `e = C(m) - ε - z` lies strictly in `(0, δ]` with expectation `δ / 2 ≠ 0` rather than
  `U(-δ / 2, δ / 2)`.
- **Counterexample in Lean**:
  In `Papers/arxiv-2511.01554/ErrataAndChecks.lean`:
  - `mismatchedReconstruct_error_mem_Ioc` proves `mismatchedReconstruct δ z ε - z ∈ Set.Ioc 0 δ`
    for all `δ > 0` and `z, ε : ℝ`.
  - `mismatchedReconstruct_integral_error` and `mismatchedReconstruct_error_not_isUniform` prove
    on any probability space carrying `ε ~ U(-δ / 2, δ / 2)` that the error has mean `δ / 2` and
    is not uniformly distributed on `(-δ / 2, δ / 2)`.
- **Formalization resolution**:
  `UniformQuantizerGrid` (`Papers/arxiv-2511.01554/Quantization.lean`) pairs any uniform bin
  partition `[offset + m * δ, offset + (m + 1) * δ)` with its true bin midpoint
  `offset + (m + 1 / 2) * δ`. Theorems A.1 and A.2 are proved in full generality for any
  `UniformQuantizerGrid` in `Papers/arxiv-2511.01554/ErrorIndependence.lean` and specialized to
  both consistent conventions: `nearestGrid` (`offset = -δ / 2`, `m = ⌊z' / δ + 1 / 2⌋`,
  `C(m) = m * δ`, matching Eq. (2), Figure 3, and Appendix B) and `truncGrid` (`offset = 0`,
  `m = ⌊z' / δ⌋`, `C(m) = (m + 1 / 2) * δ`, matching lines 445–446 of the proof of Theorem A.1).

## Source & Attribution

- **Title**: *Learning What to Say and How Precisely: Efficient Communication via Differentiable Discrete Communication Learning*
- **Author(s)**: Aditya Kapoor, Yash Bhisikar, Benjamin Freed, Jan Peters, Mingfei Sun
- **Copyright**: Copyright © 2025 Aditya Kapoor, Yash Bhisikar, Benjamin Freed, Jan Peters, Mingfei Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.01554 (`arXiv:2511.01554v1`); arXiv cs.MA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every mathematical theorem, derivation step, and algorithmic specification in `arXiv:2511.01554v1` is formalized inside `namespace Papers.arxiv_2511_01554` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved conjecture hypotheses:

- **Unbounded DDCL quantization & reconstruction** (Section 2.2, Section 4, Appendix A.1, Figure 3): uniform quantization grids `UniformQuantizerGrid` on `ℝ` and coordinatewise vector quantization on `EuclideanSpace ℝ (Fin d)`, instantiated for both nearest-grid rounding (`nearestGrid`, `m = ⌊z' / δ + 1 / 2⌋`, `C(m) = m * δ`) and floor truncation (`truncGrid`, `m = ⌊z' / δ⌋`, `C(m) = (m + 1 / 2) * δ`).
- **Statistical independence & uniform distribution of reconstruction error** (Appendix A, Theorems A.1 and A.2): both complementary proofs in Appendix A are formalized independently—the geometric periodic-lattice intersection proof (`map_reconstruct_error_geometric`, `reconstructError_isUniform`, `reconstructError_indepFun_signal`) and the two-bin analytical marginalization proof (`map_reconstruct_error_twoBin`, `reconstructError_isUniform_twoBin`, `reconstructError_indepFun_signal_twoBin`)—establishing `e ~ U(-δ/2, δ/2)` and `e ⊥⊥ Z`, together with zero-mean unbiasedness (`condExp_reconstruct_eq_signal`), variance `δ² / 12`, unbiased reparameterization gradients for `C¹` receiver objectives (`hasDerivAt_expected_reconstruct_comp`), and `d`-dimensional vector independence (`vecQuantError_indepFun_signal`).
- **Differentiable communication cost for unbounded signed signals** (Section 4.1, Section 4.2, Section 5.1, Appendix B, Appendix D, Appendix I): lossless ZigZag + bijective binary variable-length encoding `signedVarlenCode : ℤ ≃ List Bool` with `signedVarlenCode 0 = []` and `length ≤ log₂(2|m| + 1)`, exact expected message `𝔼[m | z] = z / δ` and magnitude `𝔼[|m| | z] = |z| / δ` under `nearestGrid`, Jensen's inequality upper bound for `scalarCommLoss` and the multi-agent graph objective `totalCommLoss`, analytical and differentiability properties, discrete Shannon gap (`shannonGap`, `pmfShannonEntropyBits_le_logb_card`), and regularization trade-off monotonicity (`regularizedObjective_rate_le_of_lt`).
- **Partially observable Markov games & fake quantization baseline** (Section 2.1, Section 5.1, Appendix F Algorithm 1): Markov-kernel game formulation `POMGWithCommunication` with broadcast observation augmentation (`POMGWithCommunication.augmentedObs`, `POMGWithCommunication.commJointAction`, instantiated on the cooperative `8 × 8` `CommunicatingGoalEnv` grid-world `communicatingGoalPOMG`, `communicatingGoalPOMG_comm_reaches_goal`, and its six-goal distribution `toyGoalPMF` with `0 < H(toyGoalPMF) < 6`) and deterministic `B`-bit affine fake quantization (`fakeQuantize`).

Empirical multi-agent reinforcement learning training curves, confidence-interval tables, and hyperparameter sweep plots (Section 5 and Appendices C, D, E, G, H, I) report experimental evaluations rather than mathematical theorems.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv-2511.01554/Quantization.lean` | `UniformQuantizerGrid`, `nearestGrid`, `truncGrid`, error periodicity, lattice hit uniqueness, two-bin interval split, raw vs. reparameterized derivatives, `EuclideanSpace ℝ (Fin d)` quantization, `POMGWithCommunication` (`augmentedObs`, `commJointAction`), and `fakeQuantize` (Algorithm 1). |
| `Papers/arxiv-2511.01554/ErrorIndependence.lean` | Geometric proof (Theorem A.1) and two-bin analytical proof (Theorem A.2) of `e ~ U(-δ/2, δ/2)` and `e ⊥⊥ Z`, unbiased conditional expectation, variance `δ² / 12`, `C¹` reparameterization gradient theorem, and `ℝ^d` vector independence. |
| `Papers/arxiv-2511.01554/CommunicationLoss.lean` | `zigZagEquiv`, `signedVarlenCode`, exact `𝔼[m | z] = z / δ` and `𝔼[|m| | z] = |z| / δ`, concavity of `log₂` and Jensen bound, `scalarCommLoss` and `totalCommLoss` (Eq. 1), differentiability, `shannonGap`, and regularization monotonicity. |
| `Papers/arxiv-2511.01554/ErrataAndChecks.lean` | Formalization note counterexample for the Section A.1 bin-center pairing, `truncGrid` vs. `nearestGrid` contrast at `z = 0`, random-signal Fubini bit-length bound, `communicatingGoalPOMG` and `toyGoalPMF` instantiations, and 3D vector non-vacuity checks. |
| `Papers/arxiv-2511.01554.lean` | Top-level umbrella module exporting all four modules. |
