# Formalization of *Frames for source recovery from non-uniform dynamical samples* (`arXiv:2501.16949v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ruchi and Lalit Kumar Vashisht, *"Frames for source recovery from non-uniform dynamical samples"*, `arXiv:2501.16949v1` (2025), inside `namespace Papers.arxiv_2501_16949` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below use the compiled numbering of `main.tex` (`arXiv:2501.16949v1`), where all theorem-like environments in Section 3 share a single `[section]` counter (`main.tex:16–26`).

### 1. Theorem 3.14 (`main.tex:663–666`): Subspace quantifier `w ∈ W` vs. `w ∈ H`

- **Note**: The statement of Theorem 3.14 asserts that for any closed subspace `W`, the source term `w ∈ W` can be stably recovered from `D(x_0, x_{-2}, w)` in finitely many iterations for some `1 ≤ |[2K]| < ∞` if and only if `{g_j}_{j ∈ Λ}` is a frame for the ambient Hilbert space `H`. Both the Subsection 3.3 (`main.tex:518`) opening prose and the proof (`main.tex:673, 680, 770`) take `w` ranging over all of `H` (`W = H`). When `W ⊂neq H` is a proper closed subspace, `{g_j}` can stably recover every `w ∈ W` in finitely many iterations without being a frame for `H`.
- **Counterexample (`FiniteExamples.lean`)**: `errata_th312_proper_subspace_counterexample` constructs `H = ℓ²(Λ)` (under any `IsNonuniformParam N r`), proper closed subspace `W = ℂ ∙ e₀` (`th312ErrataSubmodule`), `A = 0`, and `1`-Bessel family `g₀ = e₀`, `g_j = 0` for `j ≠ 0` (`th312ErrataSample`), proving `IsStablyRecoverableFinite h 0 (th312ErrataSubmodule N r) (th312ErrataSample_isBesselFamily N r) 1` while `¬ ∃ α β, IsHilbertFrame ℂ (th312ErrataSample N r) α β`.
- **Amended Statement (`FiniteRecovery.lean`)**: `isStablyRecoverableFinite_iff_exists_isHilbertFrame` and `exists_isStablyRecoverableFinite_iff_exists_isHilbertFrame` state the characterization for unconstrained sources `W = ⊤` (`w ∈ H`).

### 2. Example 3.20 (`main.tex:1375–1407`): Unclosed span, operator branches, divergent linear dynamics, and adjoint formula

- **Discrepancies**:
  1. Line 1376 writes `W = span {e_j : j ∈ Λ, j ≠ 0, -2}` (the finite algebraic span, which is not closed in `ℓ²(Λ)`), whereas Theorem 3.19 assumes `W` is a closed subspace of `H`.
  2. Line 1377 defines `A e_j = e_j` for `j ≠ 0, -2` and `2 e_j` for `j ∈ Λ \ {0, -2}`, duplicating `j ∉ {0, -2}` instead of `j ∈ {0, -2}` for the first branch (needed for `ρ(A) = 2` on line 1379).
  3. Line 1380 takes `S(w) = (I - A) w = -w` and writes that Eq. (3.3) holds; however, under the linear dynamical system `x_{n+1} = A x_n + w` with `A e_j = 2 e_j` on `W`, the trajectory from `x₀ = x_{-2} = 0` with `w = e_{r/N} ∈ W` satisfies `‖x_{posRay n}‖ = 2 ^ n - 1 → ∞` and fails property (iii) of Definition 3.5.
  4. Lines 1385–1394 write `S^*(g_j) = 0` for `j ≠ 0, -2` and `-e_j` otherwise (and similarly for the canonical dual), reversing the two branches: for `S(w) = -w` on `W = (span {e₀, e_{-2}})ᗮ`, `S^* e_j = P_W(-e_j)` vanishes on `{0, -2}` and equals `-e_j` on `Λ \ {0, -2}`.
- **Counterexamples (`InfiniteExamples.lean`)**:
  - `errata_ex318_rawSpan_not_closed` proves `¬ IsClosed (ex318RawSpan N r : Set (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2))` using the limit vector `w = ∑_{n ≥ 0} 2^{-n} e_{2n + r/N}`.
  - `errata_ex318_adjoint_and_linear_diverge` proves both `(ex318Evolution h).stationaryOp.adjoint e₀ = 0` and `(ex318Evolution h).stationaryOp.adjoint e_{r/N} = -e_{r/N}`, together with `‖nonuniformState (ex318Op N r) 0 0 e_{r/N} (posRay N r n)‖ = 2 ^ n - 1` and `¬ Tendsto (nonuniformState (ex318Op N r) 0 0 e_{r/N}) cofinite (𝓝 (-e_{r/N}))`.
- **Amended Example (`InfiniteExamples.lean`)**: Using `W = ex318Submodule N r = (span {e₀, e_{-2}})ᗮ`, `ex318Op` (`spectralRadius_ex318Op`), and the contractive generalized evolution `ex318Evolution` (`F(hist, w) = (1/2) • hist_last + (1/2) • (1 - A) w`), `ex318_projected_isHilbertFrame` and `ex318_isStablyRecoverableInfinite` verify Theorem 3.19 cleanly.

### 3. Theorem 3.21 proof (`main.tex:1464–1467`): Intermediate lower bound `‖(I - A) w‖ ≥ ‖w‖`

- **Note**: In the proof of Theorem 3.21, the chain `‖(I - A) w‖ = ‖I w - A w‖ ≥ |‖w‖ - ‖A w‖| ≥ ‖w‖` is asserted to deduce bounded invertibility of `I - A`. The second inequality `|‖w‖ - ‖A w‖| ≥ ‖w‖` does not hold in general when `ρ(A) < 1` (for example, whenever `0 < ‖A‖ < 1`).
- **Counterexample (`InfiniteExamples.lean`)**: `errata_th319_norm_lower_bound` proves for `A = (1 / 4 : ℂ) • id` and `w = e₀ ∈ ℓ²(Λ)` that `spectralRadius ℂ A < 1` while `‖(1 - A) w‖ = 3 / 4 < 1 = ‖w‖`.
- **Amended Proof (`GeneralizedSystem.lean`, `InfiniteRecovery.lean`)**: Bounded invertibility of `I - A` follows directly from `spectralRadius ℂ A < 1` via `isUnit_one_sub_of_spectralRadius_lt_one`, leaving the statement of Theorem 3.21 (`isStablyRecoverableLinearInfinite_iff_exists_isHilbertFrame`) unaffected.

## Source & Attribution

- **Title**: *Frames for source recovery from non-uniform dynamical samples*
- **Author(s)**: Ruchi, Lalit Kumar Vashisht
- **Copyright**: Copyright © 2025 Ruchi, Lalit Kumar Vashisht (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.16949 (`arXiv:2501.16949`, formalized version `arXiv:2501.16949v1`); DOI: https://doi.org/10.1142/S0219691325500456; International Journal of Wavelets, Multiresolution and Information Process 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Carriers**: Built directly on shared Hilbert frame and Bessel family APIs (`InnerProductSpace.IsBesselFamily`, `IsHilbertFrame`, `IsTightFrame`, `IsParsevalFrame`) from `PaperLib.Analysis.SeipSamplingInterpolation.{HilbertFrame,FrameSynthesis}`, Lebesgue spectral pairs (`MeasureTheory.IsLebesgueSpectralPair`) from `PaperLib.Analysis.Gabor.LiuWang`, and Mathlib's `lp ... 2`, `lp ... ⊤`, `PiLp 1`, `Submodule.orthogonalProjectionOnto`, `spectrum`, `spectralRadius`, `gelfandRadius`, and `Matrix.vandermonde`.
- **Generality**: Section 2 frame results (`Frames.lean`) hold over arbitrary `[RCLike 𝕜]` (`ℝ` or `ℂ`); ambient Hilbert-space theorems in Section 3 are stated over general complex Hilbert spaces `H` (`[NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]`, matching the paper's complex measurement spaces `ℓ²(Λ)`, `ℓ^∞(Λ)`, and `ℂ^{[2K]}`) without requiring unused separability or infinite-dimensionality hypotheses (with Remark 3.7 and Lemma 3.8 also proved for a fixed infinite-dimensional `H` under `¬ FiniteDimensional ℂ H`); Theorem 3.19 (`isStablyRecoverableInfinite_iff_exists_isHilbertFrame_adjoint`) likewise omits the unused linearity assumption on the generalized step functionals.
- **Formalization notes**: Three compiled-source discrepancies in `arXiv:2501.16949v1` (Theorem 3.14 closed-subspace quantifier, Example 3.20 subspace closure / dynamics / adjoint branches, and an intermediate norm inequality in Theorem 3.21) are documented with amended statements and compiling counterexamples in `## Formalization Notes`.

## Module Overview

| Module | Paper Section | Key Formalized Contents |
|:--- |:--- |:--- |
| `Frames.lean` | §2.1 (Lemma 2.1, Eqs. (2.1)–(2.2)) | Optimal Bessel bounds, dual frames, Lemma 2.1 (`norm_sq_tsum_eq_dual_add_sub`, `tsum_enorm_sq_eq_dual_add_sub`), adjoint helpers |
| `Spectrum.lean` | §2.2 (Definition 2.4); §3 | `IsNonuniformParam`, `nonuniformSet`, `NonuniformIdx`, `posRay`/`negRay`, `comap_abs_eq_cofinite`, `finWindow` (`[2K]`) |
| `SpectralPair.lean` | §2.2 (Definition 2.2, Example 2.3) | `gabardoNashedSet` and `isLebesgueSpectralPair_gabardoNashed` |
| `MeasurementSpace.lean` | §3 (Definitions 3.2–3.3); §3.2 (Lemma 3.6) | `FiniteRowSpace`, `finiteRowSpaceOpEquiv`, `opRow`, Lemma 3.6 (`opNorm_eq_iSup_norm_opRow`), `boundedRowOpOfRows`, `diagL2Op` |
| `StrongRowConvergence.lean` | §3 (Definition 3.4); §3.2 (Remark 3.7, Lemma 3.8, Corollary 3.9, Theorem 3.10, Example 3.11) | `strongRowConvSubmodule`, `rowLimitCLM`, fixed-`H` and universal Bessel characterizations, closedness/completeness, `limitSynthesisCLM`, Example 3.11 |
| `DynamicalSystem.lean` | §3 (Definition 3.1, Eq. (3.1)); §3.2; §3.3 (Lemma 3.12); §3.4 (Lemma 3.18) | `affineOrbit`, `nonuniformState`, uniqueness, `finiteDataCLM`, Lemma 3.12, `IsStablyRecoverableFinite`, `dataMatrixOfSeq` |
| `GeneralizedSystem.lean` | §3.1 (Definition 3.5, Eq. (3.3)); §3.2; §3.4 (Lemma 3.18, Theorem 3.21 setup) | `rayTraj`, `evolutionTraj`, `GeneralizedEvolution`, `IsStablyRecoverableInfinite`, `linearEvolution` (`ρ(A) < 1`) |
| `FiniteRecovery.lean` | §3.3 (Proposition 3.13, Theorem 3.14, Theorem 3.16) | Closed range (Proposition 3.13), unconstrained characterization (Theorem 3.14), closed-subspace necessary condition (Theorem 3.16) |
| `FiniteExamples.lean` | §3.3 (Example 3.15, Example 3.17, Theorem 3.14 note) | Theorem 3.14 counterexample, Example 3.15 two-row reconstruction, Example 3.17 Vandermonde counterexample |
| `InfiniteRecovery.lean` | §3.4 (Theorem 3.19, Theorem 3.21) | Generalized recovery characterization (Theorem 3.19), contractive linear recovery characterization (Theorem 3.21) |
| `InfiniteExamples.lean` | §3.4 (Example 3.20, Example 3.22, formalization notes) | Example 3.20 witnesses + repaired evolution, Theorem 3.21 proof-step counterexample, Example 3.22 |
