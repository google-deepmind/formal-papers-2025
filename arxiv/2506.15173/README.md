# Analytic Schur multipliers (`arXiv:2506.15173`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Analytic Schur multipliers*
- **Author(s)**: Aleksei Aleksandrov, Vladimir Peller
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2506.15173 (`arXiv:2506.15173v1`); arXiv math.FA (June 2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, observations, lemmas, and theorems in `AnalMult.tex` (lines 1–849, excluding commented-out blocks). Every declaration is formalized in Lean 4 strictly inside `namespace Papers.arxiv_2506_15173` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero megatheorems.

One literal statement discrepancy (`AnalMult.tex:152`) and one closed-boundary diagonal-convergence proof gap (`AnalMult.tex:676, 724`) identified in the compiled LaTeX source are documented and accompanied by formal counterexamples in [`Errata.lean`](Papers/arxiv_2506_15173/Errata.lean) and [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2506_15173.lean`](Papers/arxiv_2506_15173/): Top-level import module.
- [`UpperHalfPlaneSpaces.lean`](Papers/arxiv_2506_15173/UpperHalfPlaneSpaces.lean): Double operator integrals (Equation (1.1), Definition 1), Haagerup tensor products (Definition 2, Equations (1.2)–(1.3)), real-line Borel/matrix Schur multipliers (Definition 4), bounded continuous and one-point compactification characterizations on ℝ (Section 1), analytic upper half-plane function spaces (Definition 3, Equation (1.4)), and a non-trivial analytic Schur witness.
- [`UpperHalfPlaneSchur.lean`](Papers/arxiv_2506_15173/UpperHalfPlaneSchur.lean): Theorems 2.1, 2.2, and 3.1 and Lemma 3.2 characterizing analytic Schur multipliers on the closed upper half-plane product (cl ℂ₊)² via H^∞_r(ℂ₊), C_{A,∞}(ℂ₊), and C_A(ℂ₊).
- [`BidiscSchur.lean`](Papers/arxiv_2506_15173/BidiscSchur.lean): Bidisc function spaces, Theorems 4.1 and 4.3, Lemma 4.2, and a non-trivial bidisc witness.
- [`Errata.lean`](Papers/arxiv_2506_15173/Errata.lean): Counterexamples on ℓ²(ℕ) and (cl 𝔻)² / (cl ℂ₊)² resolving the duality index discrepancy (`AnalMult.tex:152`) and illustrating the closed-boundary diagonal-convergence gap (`AnalMult.tex:676, 724`).

## Source Correspondence

| Compiled Source (`AnalMult.tex`) | Lean Declaration(s) in `Papers.arxiv_2506_15173` | Summary |
| :--- | :--- | :--- |
| Equation (1.1), Def. 1 (lines 122–156) | `doiHS`, `IsSchurMultiplier`, `schurMultiplierNorm`, `isSchurMultiplier_iff_transpose`, `doiOp`, `norm_doiOp` | Hilbert–Schmidt double operator integrals, M_{E₁,E₂}, transpose duality (Φᵀ ∈ M_{E₂,E₁}), bounded transformer on B(H). |
| Def. 2, Equations (1.2)–(1.3) (lines 160–209) | `IsBorelSchurMultiplierReal`, `borelSchurNormReal`, `borelSchur_of_hasSum_mul`, `borelSchur_boundedContinuous_real_mem_haagerup`, `borelSchur_continuousLimit_real_mem_haagerup` | Universal Borel Schur multipliers M(ℝ²), Haagerup tensor products, C_b(ℝ) and C(ℝ̂) characterizations. |
| Def. 3, Equation (1.4) (lines 211–281) | `uhpRadialOneSet`, `uhpContBoundaryOneSet`, `uhpVanishingOneSet`, `IsAnalyticSchurMultiplierUHP`, `analyticSchurNormUHP`, `witness_invAddITwoProd_isAnalyticSchurMultiplierUHP` | UHP radial-limit, boundary-continuous, vanishing, and slice algebras, plus M_A(ℂ₊²). |
| Def. 4 (lines 302–324) | `IsDiscreteSchurMultiplier`, `discreteSchurNorm`, `isDiscreteSchurMultiplier_and_norm_le_of_borelReal` | Discrete Schur multipliers M_d(S × T) and contractive embedding M(ℝ²) ⊆ M_d(ℝ²). |
| Theorem 2.1 (lines 325–397) | `analyticSchur_sliceContBoundary_iff_haagerup`, `haagerupNorm_uhpContBoundary_eq` | Isometric identification M_A(ℂ₊²) ∩ C^S_{A,∞}(ℂ₊²) = C_{A,∞}(ℂ₊) ⊗_h C_{A,∞}(ℂ₊). |
| Theorem 2.2 (lines 406–451) | `analyticSchur_sliceVanishing_iff_haagerup`, `haagerupNorm_uhpVanishing_eq` | Isometric identification M_A(ℂ₊²) ∩ C^S_A(ℂ₊²) = C_A(ℂ₊) ⊗_h C_A(ℂ₊). |
| Theorem 3.1 (lines 467–559) | `isAnalyticSchurMultiplierUHP_iff_haagerup`, `haagerupNorm_uhpRadial_eq` | Isometric identification M_A(ℂ₊²) = H^∞_r(ℂ₊) ⊗_h H^∞_r(ℂ₊). |
| Lemma 3.2 (lines 480–497) | `isDiscreteSchurMultiplier_openUHP_of_analyticSchur`, `discreteSchurNorm_openUHP_le_real` | Open-UHP bound Φ ∈ M_d(ℂ₊²) with ‖Φ‖_{M_d(ℂ₊²)} ≤ ‖Φ‖_{M_d(ℝ²)}. |
| Theorem 4.1 (lines 606–617) | `analyticSchurBidisc_sliceDiskAlg_iff_haagerup`, `haagerupNorm_bidisc_diskAlg_eq` | Isometric identification M_A(𝔻²) ∩ C^S_A(𝔻²) = C_A ⊗_h C_A. |
| Lemma 4.2 (lines 656–676) | `isDiscreteSchurMultiplier_openBidisc_of_analyticSchur`, `discreteSchurNorm_openBidisc_le_circle` | Open-bidisc bound Φ ∈ M_d(𝔻²) with ‖Φ‖_{M_d(𝔻²)} ≤ ‖Φ‖_{M_d(𝕋²)}. |
| Theorem 4.3 (lines 701–763) | `isAnalyticSchurMultiplierBidisc_iff_haagerup`, `haagerupNorm_diskRadial_eq` | Isometric identification M_A(𝔻²) = H^∞_r(𝔻) ⊗_h H^∞_r(𝔻). |
| Formalization notes (`AnalMult.tex:152, 676, 724`) | `dualityCounterexample_not_exists_bounded_transformer`, `bidiscDiagFailKernel_not_tendsto_discreteSchurNorm_closed`, `uhpDiagFailKernel_not_tendsto_discreteSchurNorm_closed` | Counterexample refuting Φ ∈ M_{E₂,E₁} duality at line 152 and failure of closed-boundary diagonal convergence justifying why open bidomains are needed at lines 676 and 724. |

## Formalization Notes

All references below are to the compiled text (lines 1–849) of `AnalMult.tex`.

### 1. Duality Index Order for Bounded Operator Integrals (`AnalMult.tex:152`)

- **Compiled statement**: Lines 152–156 state that if Φ ∈ M_{E₂,E₁}, then one can define by duality the double operator integral Q ↦ ∬ Φ dE₁ Q dE₂ as a bounded linear transformer on B(H).
- **Mathematical discrepancy**: Under the convention pairing ∬ Φ dE₁ Q dE₂ with R ∈ S₁ via tr((∬ Φ dE₁ Q dE₂) R) = tr(Q (∬ Φᵀ dE₂ R dE₁)) (with the spectral measures swapped in the adjoint double operator integral), the predual transformer acts on S₁ with (E₂, E₁) and transposed symbol (y, x) ↦ Φ(x, y). Requiring Φ ∈ M_{E₂,E₁} instead of Φᵀ ∈ M_{E₂,E₁} (equivalently Φ ∈ M_{E₁,E₂}) reverses the index order whenever E₁ ≠ E₂.
- **Formal counterexample** ([`Errata.lean`](Papers/arxiv_2506_15173/Errata.lean)): On H = ℓ²(ℕ, ℂ) with atomic diagonal projection-valued measures `E₁ = atomicDiagPVM nonnegSeqPts` (n ↦ n) and `E₂ = atomicDiagPVM negSeqPts` (n ↦ -n - 1), the bounded Borel symbol `dualityCounterexampleSymbol x y := if 0 ≤ x ∧ y < 0 then livshitsBlockKernel ⌊x⌋ ⌊-y - 1⌋ else 0` satisfies Φ ∈ M_{E₂,E₁} with `schurMultiplierNorm E₂ E₁ Φ = 0` (`dualityCounterexample_isSchurMultiplier_rev`), while Φ ∉ M_{E₁,E₂} and no bounded operator T : B(H) → B(H) extends the Hilbert–Schmidt double operator integral Q ↦ ∬ Φ dE₁ Q dE₂ (`dualityCounterexample_not_exists_bounded_transformer`).
- **Resolution in formalization**: `Papers.arxiv_2506_15173.doiOp` uses the mathematically valid transpose condition `IsSchurMultiplier E_2 E_1 (fun y x ↦ Φ x y)` (equivalently `IsSchurMultiplier E_1 E_2 Φ` by `isSchurMultiplier_iff_transpose`).

### 2. Closed-Boundary Diagonal Convergence Gap (`AnalMult.tex:676, 724`)

- **Compiled statements**:
  - In Lemma 4.2 (`AnalMult.tex:676`), after estimating ‖Φ_r‖_{M_d((cl 𝔻)²)} ≤ ‖Φ‖_{M_d(𝕋²)} for r ∈ [0, 1), the proof writes: *"It remains to observe that ‖Φ‖_{M_d((cl 𝔻)²)} = lim_{r → 1⁻} ‖Φ_r‖_{M_d((cl 𝔻)²)}."* At `AnalMult.tex:724` (proof of Theorem 4.3), the text cites Lemma 4.2 as giving ‖Φ‖_{M_d((cl 𝔻)²)} = ‖Φ‖_{M_d(𝕋²)}. (By contrast, Lemma 3.2 at `AnalMult.tex:497` states ‖Φ‖_{M_d(ℂ₊²)} = lim_{t → 0⁺} ‖Φ_t‖_{M_d((cl ℂ₊)²)} with the open bidomain ℂ₊² on the left-hand side, which holds directly by joint continuity on ℂ₊², and Lemma 4.2's statement at `AnalMult.tex:659` is likewise formulated on the open bidisc 𝔻².)
- **Mathematical note**: A function Φ ∈ M_A(𝔻²) (even in C_A(𝔻) ⊗_h C_A(𝔻)) only has coordinatewise radial limits (r ↦ Φ(rz, w)) → Φ(z, w) and (r ↦ Φ(z, rw)) → Φ(z, w) for each fixed z, w ∈ cl 𝔻, not joint diagonal radial limits lim_{r → 1⁻} Φ(rz, rw) = Φ(z, w) on the closed boundary (cl 𝔻)² (and similarly Φ_t(z, w) = Φ(z + it, w + it) need not converge to Φ(z, w) on (cl ℂ₊)²). Consequently, the closed-boundary equality at `AnalMult.tex:676` does not follow from pointwise convergence on (cl 𝔻)² (nor from strong norm convergence ‖Φ - Φ_r‖_{M_d((cl 𝔻)²)} → 0). Instead, passing to the open bidomains ℂ₊² and 𝔻²—where diagonal convergence holds by joint continuity of holomorphic functions—proves the open-bidomain bounds ‖Φ‖_{M_d(ℂ₊²)} ≤ ‖Φ‖_{M_d(ℝ²)} (`discreteSchurNorm_openUHP_le_real`) and ‖Φ‖_{M_d(𝔻²)} ≤ ‖Φ‖_{M_d(𝕋²)} (`discreteSchurNorm_openBidisc_le_circle`) actually needed for Pisier's theorem in Theorems 3.1 and 4.3. A posteriori, once Theorem 4.3 establishes Φ ∈ H^∞_r(𝔻) ⊗_h H^∞_r(𝔻), the scalar equalities ‖Φ‖_{M_d((cl 𝔻)²)} = ‖Φ‖_{M_d(𝕋²)} (`AnalMult.tex:724`) and ‖Φ‖_{M_d((cl 𝔻)²)} = lim_{r → 1⁻} ‖Φ_r‖_{M_d((cl 𝔻)²)} (`AnalMult.tex:676`) do hold for every Φ ∈ M_A(𝔻²) via ‖Φ|_{𝕋²}‖ ≤ ‖Φ|_{𝔻²}‖ ≤ ‖Φ|_{(cl 𝔻)²}‖ ≤ ‖Φ‖_{H^∞_r ⊗_h H^∞_r} = ‖Φ‖_{M_d(𝕋²)} and ‖Φ_r‖_{M_d((cl 𝔻)²)} ≤ ‖Φ‖_{M_d(𝔻²)} for r ∈ [0, 1).
- **Formal counterexamples** ([`Errata.lean`](Papers/arxiv_2506_15173/Errata.lean)):
  - On (cl 𝔻)², `bidiscDiagFailKernel (z, w) = ∑_{n=0}^∞ φ_n(z) φ_n(w)` with `φ_n(z) = (1/10) (f_{n+1}(z) - f_n(z))` and `f_n(z) = (1 - z) / (1 - (1 - 2^{-(n+1)}) z)` belongs to C_A(𝔻) ⊗_h C_A(𝔻) ⊆ M_A(𝔻²) (`bidiscDiagFailKernel_mem_haagerup_diskAlg`, `bidiscDiagFailKernel_isAnalyticSchurMultiplier`), vanishes at (1, 1), yet satisfies Re Φ(r_m, r_m) ≥ 1/25600 along r_m = 1 - 2^{-(m+1)} → 1⁻. Hence neither Φ(r, r) → Φ(1, 1) (`bidiscDiagFailKernel_not_tendsto_diagonal_one`) nor ‖Φ - Φ_r‖_{M_d((cl 𝔻)²)} → 0 (`bidiscDiagFailKernel_not_tendsto_discreteSchurNorm_closed`).
  - Pulling back by the Cayley map z ↦ -(z - i)/(z + i) produces `uhpDiagFailKernel` in C_A(ℂ₊) ⊗_h C_A(ℂ₊) ⊆ M_A(ℂ₊²) (`uhpDiagFailKernel_mem_haagerup_vanishing`, `uhpDiagFailKernel_isAnalyticSchurMultiplier`), vanishing at (0, 0), yet failing diagonal shift convergence at (0, 0) (`uhpDiagFailKernel_not_tendsto_boundary`, `uhpDiagFailKernel_not_tendsto_discreteSchurNorm_closed`), illustrating why Lemma 3.2 (`AnalMult.tex:497`) similarly relies on open ℂ₊².

### 3. Minor Source Typographical Notes (`AnalMult.tex`)

Several typographical slips in the compiled TeX are naturally standardized in the formalization:

- `AnalMult.tex:246–247`: writes "bounded analytic function in ℂ₊² (or in ℂ₊²)" where the second occurrence refers to ℂ₊.
- `AnalMult.tex:345`: writes "see see [BSh1] than" (for "see [BSh1] that").
- `AnalMult.tex:530, 536, 738`: indexes the family `{v_w}` by `z ∈ ℂ₊` instead of `w ∈ ℂ₊`, and states "weakly continuous in ℂ₊" (also omitting the separability justification when extending to boundary points by weak limits on bounded balls).
- `AnalMult.tex:592–594, 654`: writes 𝔻₊² and cl 𝔻₊ instead of 𝔻² and cl 𝔻 (formalized on the open/closed unit disc `Metric.ball 0 1` and `closedUnitDisk`).
- `AnalMult.tex:718`: writes H^∞_r(𝔻²) ⊂ H^∞_r(𝔻) ⊗_h H^∞_r(𝔻) where M_A(𝔻²) ⊂ H^∞_r(𝔻) ⊗_h H^∞_r(𝔻) is intended.
- `AnalMult.tex:744`: writes "for all z ∈ ℂ₊" where the context is z ∈ 𝕋, w ∈ 𝔻.
