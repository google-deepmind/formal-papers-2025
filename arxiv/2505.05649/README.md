# Cowen-Douglas Operators and Analytic Continuation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Paweł Pietrzycki's preprint *"Cowen-Douglas operators and analytic continuation"* (`arXiv:2505.05649v1`), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Formalization Notes

All source citations below refer to `Pietrzycki_analytic_continuation.tex` (`arXiv:2505.05649v1`, dated 2025-05-08).

### 1. Theorem 3.2 (Bezout Property vs. Spectrum of `L`)

- **Source location**: Section 3, Theorem 3.2 (`Pietrzycki_analytic_continuation.tex`, lines 333–375).
- **Note**: The literal statement is quantified over arbitrary left-invertible `Mz ∈ B(B)` and left inverse `L ∈ B(B)` without assuming the Section 2 standing hypotheses (`IsBanachAnalyticSpace`, `IsMultiplicationOp`, finite dimensionality of `ker L`, and `σ(Mz) = closure Ω`) or injectivity of `I - λ L`. When `0 ∉ closure Ω`, the Bezout property on `Ω` is equivalent to surjectivity of `I - λ L` (`bezout_at_iff_surjective` in `Defs.lean`) and does not prevent `1 / λ` from being an eigenvalue of `L`. In addition, lines 355–370 of the proof decompose `Mz f` (written `z f` at line 369) as `(Mz - λ) g + h` and treat `g` as uniquely determined so that `R_λ` is well-defined, linear, and satisfies `R_λ((I - λ L) g) = g`, implicitly assuming injectivity of `I - λ L` without using `0 ∈ closure Ω` or the Section 2 hypotheses. Also, when `0 ∈ Ω`, writing `1 / λ ∉ σ(L)` requires the tacit guard `λ ≠ 0` (the intended operator condition at `λ = 0` is invertibility of `I - λ L = I`).
- **Lean counterexample**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2505_05649/ErrataCounterexamples.lean), `errata_section3_standalone_counterexample` and `errata_section3_standalone_not_forall` take `B = TauCeti.HardySpace`, `Ω = Metric.ball (2 / 3 : ℂ) (1 / 4)`, `section3Mz = (1 / 3) • S`, and `section3L = 3 • S*`. Here `L ∘L Mz = 1`, `Module.rank ℂ (ker L) = 1`, and `HasBezoutProperty Ω Mz L` holds (via right inverses to `1 - λ • L`), yet `(2 / 3)⁻¹ = 3 / 2 ∈ spectrum ℂ L`, witnessed by the Szegő reproducing kernel at `1 / 2`.
- **Amended statements**: In [`Defs.lean`](Papers/arxiv_2505_05649/Defs.lean), `bezout_and_ker_eq_bot_iff_isUnit_one_sub_smul` (and `bezout_and_ker_eq_bot_iff_inv_notMem_spectrum` for `λ ≠ 0`) establishes the exact general equivalence by adding `LinearMap.ker (1 - λ • L) = ⊥`. Moreover, under the Section 2 hypotheses (`IsOpen Ω`, `IsConnected Ω`, `IsBanachAnalyticSpace`, `IsMultiplicationOp`, `L ∘L Mz = 1`, `FiniteDimensional ℂ (ker L)`, and `spectrum ℂ Mz = closure Ω`, or simply `(0 : ℂ) ∈ closure Ω`), `hasBezoutProperty_iff_forall_isUnit_one_sub_smul` and `IsSection2Space.inv_notMem_spectrum` prove the equivalence unconditionally via Fredholm index constancy on `Ω`.

### 2. Lemma 3.4 (Polynomial Span vs. Full Resolvent Span)

- **Source location**: Section 3, Lemma 3.4 (`Pietrzycki_analytic_continuation.tex`, lines 393–436).
- **Note**: The first conclusion literally asserts `P = S`, where `P = ⋁ {Mz^k h : h ∈ ker L, k ∈ ℤ_+}` and `S = ⋁ {(Mz - λ)⁻¹ h : λ ∈ ℂ \ σ(Mz), h ∈ ker L}`. The proof (lines 400–427) expands `(Mz - λ)⁻¹` near `∞` and invokes analytic continuation from `{|λ| > ‖Mz‖}`, which identifies `P` with the span `S_∞` over the unbounded connected component of `ℂ \ σ(Mz)`. When `ℂ \ σ(Mz)` has a bounded connected component (for instance an annular hole), `(Mz - λ)⁻¹ h` for `λ` inside that hole need not belong to `P`.
- **Lean counterexample**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2505_05649/ErrataCounterexamples.lean), `annulus_isSection2Space`, `errata_rpps_counterexample`, and `errata_rpps_not_forall` construct a complete `n = 1` Section 2 space `annulusB = H^∞(A)` on the open annulus `A = {z ∈ ℂ : 1 < ‖z - 2‖ < 3}` with coordinate multiplication `annulusMz` and difference quotient `annulusL = dslope · 0`. Every vector in `polySpan annulusMz annulusL` has zero contour integral along `C(2, 2)`, whereas `(annulusMz - 2 • 1)⁻¹ 1 ∈ resolventSpan annulusMz annulusL` integrates to `2πi ≠ 0`.
- **Amended statements**: In [`SpectralAndCowenDouglas.lean`](Papers/arxiv_2505_05649/SpectralAndCowenDouglas.lean), `polySpan_eq_unboundedResolventSpan` proves `P = S_∞` unconditionally on any complex Banach space, `polySpan_le_resolventSpan` proves `P ≤ S`, and `polySpan_eq_resolventSpan_of_isPreconnected` proves `P = S` when `(spectrum ℂ Mz)ᶜ` is preconnected. Under the strong operator convergence condition `(Mz ^ k) ∘L (L ^ k) → 0`, `polySpan_eq_top_of_sot_tendsto_zero`, `unboundedResolventSpan_eq_top_of_sot_tendsto_zero`, `resolventSpan_eq_top_of_sot_tendsto_zero`, and `IsSection2Space.isConnected_compl_spectrum_of_sot` establish connectedness of `(spectrum ℂ Mz)ᶜ` and `B = P = S_∞ = S`.

### 3. Theorem 2.3 (Boundary Analytic Continuation and Spectral Characterization)

- **Source location**: Section 2, Theorem 2.3 (`Pietrzycki_analytic_continuation.tex`, lines 247–270) and Section 3 proof (lines 444–473).
- **Statement discrepancies**:
  1. *Typographical discrepancies in the extra hypothesis* (lines 251–254): the text writes `f ∈ B(B)` instead of `f ∈ M` (or `f ∈ B`), `ξ ∈ ∂σ(T)` instead of `ξ ∈ ∂σ(Mz)`, and `(Mz - λ) h_n = z f - λ_n c_{λ_n}(f)` instead of `(Mz - λ_n) h_n = Mz f - λ_n c_{λ_n}(f)`.
  2. *Norm divergence instead of norm convergence* (line 256): the theorem states `Then h_n → ∞`, whereas the proof (lines 456–459) uses norm convergence `h_n → h` in `B` (specifically, norm convergence of the resolvents `(1 - u_k • L|_M)⁻¹ f` along a sequence `u_k → ξ` in `Ω`) so that the closed subspace `M` contains the limit.
  3. *Boundary inversion in the set equality* (lines 266–268): the displayed formula writes
     `σ(L|_M) ∩ ∂σ(Mz) = ∂σ(Mz) \ {1/ξ ∈ σ(Mz) : every f ∈ M extends analytically near ξ}`,
     intersecting `σ(L|_M)` with `∂σ(Mz)` rather than `(∂σ(Mz) \ {0})⁻¹`. When `∂σ(Mz)` is not invariant under `z ↦ z⁻¹` (unlike the unit circle `𝕋`), the two sides differ.
- **Lean counterexample**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2505_05649/ErrataCounterexamples.lean), `half_isSection2Space`, `halfInvariantSubmodule_hconv`, and `errata_brzeg_counterexample` model `TauCeti.HardySpace` on `Metric.ball (0 : ℂ) (1 / 2)` via `halfToFun f z = (2 - z)⁻¹ * f.diskFunction (2 * z)`, `halfMz = (1 / 2) • S`, `halfL = 2 • S*`, and closed invariant subspace `M = ℂ ∙ e₀`. All 9 Section 2 axioms and the repaired norm-convergence condition hold (`halfInvariantSubmodule_hconv`), and `not_exists_connected_analyticOnNhd_hardyBasis_zero_at_two` shows `e₀` does not extend analytically across `2`. Yet `spectrum ℂ (L|_M) = {0}` and `∂σ(halfMz) = sphere 0 (1 / 2)`, so `1 / 2` lies in the literal right-hand side while `σ(L|_M) ∩ ∂σ(halfMz) = ∅`.
- **Amended statements**: In [`AnalyticContinuation.lean`](Papers/arxiv_2505_05649/AnalyticContinuation.lean), `exists_analyticOnNhd_of_inv_notMem_spectrum` proves the unconditional forward boundary extension, `inv_notMem_spectrum_iff_forall_analytic_at_frontier` and `inv_mem_spectrum_iff_not_forall_analytic_at_frontier` establish the pointwise equivalence at every nonzero `ξ ∈ frontier (spectrum ℂ Mz)` under norm convergence `hconv` (with injectivity of `1 - ξ • L|_M` derived directly from `hconv`), `spectrum_inter_inv_frontier_eq` states the corrected boundary set equality over `(∂σ(Mz) \ {0})⁻¹`, and `spectrum_inter_frontier_eq_of_inv_frontier` recovers the literal boundary set equality whenever `frontier (spectrum ℂ Mz)` avoids `0` and is closed under inversion.

## Source & Attribution

- **Title**: *Cowen-Douglas operators and analytic continuation*
- **Author(s)**: Paweł Pietrzycki
- **Copyright**: Copyright © 2025 Paweł Pietrzycki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.05649 (`arXiv:2505.05649v1`, dated 2025-05-08; arXiv math.FA (2025))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs are translated and formalized in Lean 4, with statement clarifications and counterexamples documented in `## Formalization Notes`. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

All results in this development are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms.

- **Exact formalized source**: `Pietrzycki_analytic_continuation.tex` (`arXiv:2505.05649v1`, dated 2025-05-08; no separate `arxiv_metadata.json` is present in the source bundle).
- **Mathematical scope**: Covers all formalizable definitions, lemmas, and theorems of `Pietrzycki_analytic_continuation.tex`: the Banach-space Cowen–Douglas class `B_n(Ω)` (`IsCowenDouglas`), the Section 2 analytic function space setup (`IsSection2Space`), the left-inverse resolvent identities and `c_λ(f)` defect (Lemma 3.1), the spectral inversion lemma for non-invertible left-invertible operators (Lemma 3.3), the Section 3 Bezout-to-invertibility equivalence (Theorem 3.2), the polynomial/resolvent span lemma (Lemma 3.4), the approximate-point and point-spectrum characterization on invariant subspaces (Theorem 2.2), the Cowen–Douglas classification theorem under strong operator convergence `(Mz ^ k) ∘L (L ^ k) → 0` (Theorem 2.1), the analytic continuation construction (`analyticContinuation`), and the boundary analytic-continuation spectral theorem (Theorem 2.3).
- **Expository background in the source**: The introductory summary of Aleman–Richter–Ross `[ARR98]` and Cowen–Douglas holomorphic vector bundles (Section 1), as well as the concluding Section 2 remark citing `[ja3]` for Laurent expansions on an annulus, are expository context in the preprint and are not restated as theorems of the paper.
- **Statement clarifications and counterexamples**: Three statements in the preprint (Theorem 3.2, Lemma 3.4, and Theorem 2.3) have counterexamples under their literal stated hypotheses and are both disproved on canonical analytic function spaces and proved in their sharp amended forms; see `## Formalization Notes`.
- **Intended-domain witnesses**: Concrete `n = 1` (`TauCeti.HardySpace`) and `n = 2` (`PiLp 2 (fun _ : Fin 2 ↦ TauCeti.HardySpace)` over `EuclideanSpace ℂ (Fin 2)`) realizations jointly inhabit `IsSection2Space`, `IsCowenDouglas`, `dopel`, and the boundary spectral theorem in `HardyWitnesses.lean`.

## Source-to-Module Mapping

| Source item | Primary Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1: Cowen–Douglas class `B_n(Ω)` | `IsCowenDouglas`, `isCowenDouglas_def`, `isCowenDouglas_iff` | [Defs.lean](Papers/arxiv_2505_05649/Defs.lean) |
| Section 2: Analytic space setup | `IsBanachAnalyticSpace`, `IsMultiplicationOp`, `IsKerAnalyticNearClosure`, `HasBezoutProperty`, `IsSection2Space`, `IsSection2Space.pos` | [Defs.lean](Papers/arxiv_2505_05649/Defs.lean) |
| Section 2: Resolvent & `c_λ(f)` | `restrictInvariant`, `leftInvResolvent`, `cCoeff`, `cCoeff_mem_ker` | [Defs.lean](Papers/arxiv_2505_05649/Defs.lean) |
| Lemma 3.1 `(i)` & `(ii)` | `sub_smul_leftInvResolvent_eq`, `eq_leftInvResolvent_comp_of_eq_add` | [Defs.lean](Papers/arxiv_2505_05649/Defs.lean) |
| Lemma 3.3 | `inv_mem_spectrum_of_isLeftInverse_of_not_isUnit` | [Defs.lean](Papers/arxiv_2505_05649/Defs.lean) |
| Theorem 3.2 (repaired) | `bezout_and_ker_eq_bot_iff_isUnit_one_sub_smul`, `hasBezoutProperty_iff_forall_isUnit_one_sub_smul` | [Defs.lean](Papers/arxiv_2505_05649/Defs.lean) |
| Lemma 3.4 (repaired & SOT density) | `polySpan`, `resolventSpan`, `unboundedResolventSpan`, `polySpan_eq_unboundedResolventSpan`, `polySpan_eq_resolventSpan_of_isPreconnected`, `polySpan_eq_top_of_sot_tendsto_zero`, `resolventSpan_eq_top_of_sot_tendsto_zero` | [SpectralAndCowenDouglas.lean](Papers/arxiv_2505_05649/SpectralAndCowenDouglas.lean) |
| Theorem 2.2 | `invResComplement`, `approximatePointSpectrum_restrictInvariant_inter_eq`, `hasEigenvalue_restrictInvariant_inter_eq`, `dopel`, `IsSection2Space.dopel` | [SpectralAndCowenDouglas.lean](Papers/arxiv_2505_05649/SpectralAndCowenDouglas.lean) |
| Theorem 2.1 | `kerEquivKerSubInv`, `IsSection2Space.isConnected_compl_spectrum_of_sot`, `IsSection2Space.isCowenDouglas_of_sot_tendsto_zero` | [SpectralAndCowenDouglas.lean](Papers/arxiv_2505_05649/SpectralAndCowenDouglas.lean) |
| Section 2–3: Resolvent invariance & `\tilde{f}` | `IsSection2Space.leftInvResolvent_mem_of_mem`, `kerAnalyticNbhd`, `kerAnalyticExt`, `analyticContinuation`, `analyticContinuation_eq_toFun_of_mem`, `analyticOnNhd_analyticContinuation` | [AnalyticContinuation.lean](Papers/arxiv_2505_05649/AnalyticContinuation.lean) |
| Theorem 2.3 (forward & repaired) | `exists_analyticOnNhd_of_inv_notMem_spectrum`, `inv_notMem_spectrum_iff_forall_analytic_at_frontier`, `spectrum_inter_inv_frontier_eq`, `spectrum_inter_frontier_eq_of_inv_frontier` | [AnalyticContinuation.lean](Papers/arxiv_2505_05649/AnalyticContinuation.lean) |
| Concrete `n = 1` & `n = 2` witnesses | `hardy_isSection2Space`, `hardy_isCowenDouglas`, `hardySub2_dopel`, `hardySub2_spectrum_inter_frontier_eq_empty`, `hardy2_isSection2Space`, `hardy2_isCowenDouglas`, `hardy2Sub3_inv_notMem_spectrum_iff` | [HardyWitnesses.lean](Papers/arxiv_2505_05649/HardyWitnesses.lean) |
| Counterexamples to literal statements | `errata_section3_standalone_not_forall`, `errata_rpps_not_forall`, `errata_brzeg_counterexample` | [ErrataCounterexamples.lean](Papers/arxiv_2505_05649/ErrataCounterexamples.lean) |
| Umbrella export | Imports and re-exports all modules above | [../arxiv_2505_05649.lean](Papers/arxiv_2505_05649/) |
