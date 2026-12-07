# A Parameterized Block-Splitting Preconditioner for Indefinite Least Squares Problems (`arXiv:2507.16938v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Davod Khojasteh Salkuyeh's *A parameterized block-splitting preconditioner for indefinite least squares problem*.

## Source & Attribution

- **Title**: *A parameterized block-splitting preconditioner for indefinite least squares problem*
- **Author(s)**: Davod Khojasteh Salkuyeh (Faculty of Mathematical Sciences, University of Guilan, Rasht, Iran)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (see `SOURCE_LICENSE.txt`; no separate copyright line appears in `IndLS-Revised.tex`).
- **Source**: <https://arxiv.org/abs/2507.16938> (`arXiv:2507.16938v3`, staged from `IndLS-Revised.tex`, submitted `2025-12-12`, updated `2025-12-15`); arXiv math.NA (2025).
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules ([`../arxiv-2507.16938.lean`](Papers/arxiv_2507_16938/) and the modules in this directory) along with `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All core theoretical statements in `IndLS-Revised.tex` (`arXiv:2507.16938v3`)—Lemmas 1–2, Theorems 1–2, Remark 1, the Section 3 eigenpair characterization theorem (Theorem 3), and Example 1—are formalized faithfully with no gaps. We record the following structural clarifications and sensitivity checks:

1. **Degenerate `A₂ = 0` case and standing `α > 0` convention in Theorem 1**:
   - When `A₂ = 0` (the classical least-squares limit), `pbsMuMax A₁ 0 = 0`, so `1 + 1 / μ_max` is not finite. We separate this case explicitly in `Papers.arxiv_2507_16938.spectralRadius_pbsIterMatrix_eq_zero_of_zero` and `Papers.arxiv_2507_16938.forall_tendsto_pbsStep_iterate_of_zero`, proving that the spectral radius is `0` and the PBS iteration converges for every `α : ℝ`.
   - Under `A₂ ≠ 0`, `Papers.arxiv_2507_16938.spectralRadius_pbsIterMatrix_lt_one_iff` establishes the unrestricted convergence interval `1 / 2 - 1 / (2 * μ_max) < α < 1 + 1 / μ_max` (showing in particular that `α = 0` also gives `spectralRadius < 1` in `Papers.arxiv_2507_16938.spectralRadius_pbsIterMatrix_zero_lt_one`), while `Papers.arxiv_2507_16938.spectralRadius_pbsIterMatrix_lt_one_iff_of_pos` recovers the paper's `0 < α < 1 + 1 / μ_max` under the standing `α > 0` assumption.

2. **Algebraic sensitivity witnesses in `Errata.lean` (historical v1 notes)**:
   - In `IndLS-Revised.tex` (`arXiv:2507.16938v3`), both Eq. (15) (`x^(k+1) = P⁻¹(-δ̂₁^(k) + b̂₁)`) and Theorem 2's proof (`μ ≠ 0` and `μ α² - 4 α + 4 = 0`) are stated in their exact mathematically valid forms, matching `Papers.arxiv_2507_16938.pbsStep_eq_threeStep` and `Papers.arxiv_2507_16938.pbsDiscriminant_eq_zero_iff`.
   - [`Errata.lean`](Papers/arxiv_2507_16938/Errata.lean) retains perturbation counterexamples on Example 1 (`Papers.arxiv_2507_16938.ex1_misprintedPbsStep_zero_ne_pbsStep`, `Papers.arxiv_2507_16938.ex1_misprintedPbsStep_sol_ne_and_not_tendsto`, and `Papers.arxiv_2507_16938.ex1_thm2_printed_quadratic_ne_zero`) documenting why the sign of `b̂₁` in Eq. (15) and the linear-in-`μ` exponent in Theorem 2's tangent equation (which appeared with typos in an earlier preprint version) are essential.

## Mathematical Scope

- **Axiomatic foundation**: All declarations in `Papers.arxiv_2507_16938` are proved in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.
- **Included mathematical content**: All definitions, equations, lemmas, theorems, remarks, eigenpair characterizations, and Example 1 (Table 1) across Sections 1–4 of `IndLS-Revised.tex`:
  - Indefinite least squares (Eqs. (1)–(5)), normal-equation/Hessian SPD equivalence, and classical least-squares reductions when `p = 0` or `q = 0`;
  - Xin–Meng block system (Eq. (6)), block splittings (Eqs. (7)–(9)), and unconditional convergence;
  - Song reformulation (Eq. (11)), premultiplied system (Eq. (12)), PBS splitting (Eq. (13)), stationary iteration (Eq. (14)), and three-step recurrence (Eq. (15));
  - Quadratic unit-disk root criterion (Lemma 1), spectrum localization `0 ≤ μ < 1` (Lemma 2), sharp convergence region (Theorem 1 and Remark 1), and exact optimal parameter `α_opt` and convergence factor (Theorem 2);
  - Left-preconditioned system (Eqs. (18)–(19)), shifted-disk clustering `‖λ - 1‖ < 1`, finite GMRES termination (including two-step termination in the `A₂ = 0` classical least-squares limit), and complete eigenpair classification (Eq. (20), Section 3 Theorem `(i)`–`(iii)`);
  - Complete symbolic/interval verification of Example 1 (Table 1), plus an indefinite-Hessian sharpness counterexample.
- **Numerical benchmarks and illustrative figure**:
  - The large-scale MATLAB numerical timing benchmarks in Section 4 — Example 2 (Tables 2–3, Matrix Market Tolosa matrices `TOLS340`, `TOLS1090`, `TOLS2000`, `TOLS4000`) and Example 3 (Table 4, finite-difference PDE discretizations up to size `24200 × 12100`) — are empirical CPU-time experiments on external/large-scale matrices rather than mathematical theorems (with the structural convergence, optimal-parameter, and preconditioning guarantees for `A₂ = c I_n` covered by the general theorems).
  - Figure 1, illustrating the tangent intersection of `f(λ) = λ² / μ` and `g_α(λ) = α λ + (1 - α)` in Theorem 2, is absent from the staged source directory; its mathematical content is verified analytically in [`OptimalParameter.lean`](Papers/arxiv_2507_16938/OptimalParameter.lean).
- **Routine notation disambiguations**: Minor typographical slips in `IndLS-Revised.tex` that do not affect mathematical theorems are resolved quietly to the mathematically intended forms: `(p + q + n) × (n + q + p)` dimensions for Song's unpremultiplied system Eq. (11) (vs. `n = 2n + q`, which is the square dimension of the premultiplied system Eq. (12)), `δ̂₁ = A₁ᵀ δ₁` and `b̂₁ = A₁ᵀ b₁` (printed `Aᵀ δ₁` and `A₁ᵀ b` before Eq. (12)), `|α μ| < 1 + (α - 1) μ` in Theorem 1's proof (where `|·|` on `α μ` is omitted in print), and cross-reference labels for Tables 3 and 4.

## Section-to-Module Map

| Source section / label (`IndLS-Revised.tex`) | Module | Summary of formalized results |
| :--- | :--- | :--- |
| Section 1 (Eqs. (1)–(9)), Section 2 (Eqs. (11)–(15)) | [`IndefiniteLeastSquares.lean`](Papers/arxiv_2507_16938/IndefiniteLeastSquares.lean) | Signature matrix `J`, `ilsObjective`, unique minimization iff `(Aᵀ J A).PosDef` (general and `fromRows` forms), normal equations, classical least-squares reductions for `p = 0` or `q = 0`, Xin–Meng block system & splittings, Song system, premultiplied block system, PBS splitting `(pbsM, pbsN)`, forward substitution, and three-step recurrence `pbsStep_eq_threeStep`. |
| Section 2 (Lemmas 1–2, Theorem 1, Remark 1), Section 1 (Eqs. (7)–(9) convergence) | [`Convergence.lean`](Papers/arxiv_2507_16938/Convergence.lean) | Unit-disk quadratic criterion, congruence proof that eigenvalues of `Q = P⁻¹(A₂ᵀ A₂)` lie in `[0, 1)`, global convergence iff `0 < α < 1 + 1 / μ_max` (and all `α` when `A₂ = 0`), unconditional convergence at `α = 1`, sharpness at `α = 0`, and Xin–Meng splitting convergence. |
| Section 2 (Theorem 2, Figure 1) | [`OptimalParameter.lean`](Papers/arxiv_2507_16938/OptimalParameter.lean) | Optimal parameter `pbsAlphaOpt = 2 / (1 + √(1 - μ_max))`, optimal convergence factor `pbsOptimalRadius = μ_max / (1 + √(1 - μ_max))`, parabola-line tangency, out-of-interval exclusion of `α₋`, strict global optimality for `α ≠ α_opt`, and `IsLeast` spectral-radius minimization. |
| Section 3 (Eqs. (18)–(20), eigenpair theorem `(i)`–`(iii)`) | [`Preconditioner.lean`](Papers/arxiv_2507_16938/Preconditioner.lean) | Left-preconditioned operator `ℳ_α⁻¹ 𝒜 = 1 - 𝒢_α`, three-step preconditioner solve, shifted open-disk clustering `‖λ - 1‖ < 1` and right-half-plane localization `0 < λ.re`, finite GMRES termination (≤ `2` steps when `A₂ = 0`), and full eigenpair characterization for `λ ≠ 1`, `α = λ = 1`, and `α ≠ 1, λ = 1`. |
| Section 4 (Example 1, Table 1) & sharpness | [`ExampleWitness.lean`](Papers/arxiv_2507_16938/ExampleWitness.lean) | Exact Example 1 Hessian, SPD and full-rank verification, exact quadratic spectrum of `Q` (`μ_max = (4009 + √8108397) / 13778`), certified 4-decimal enclosures, Table 1 convergence and `α = 3.1` divergence, GMRES & eigenpair witnesses, and `Fin 1` indefinite-Hessian counterexample. |
| Sensitivity witnesses (Eq. (15) & Theorem 2) | [`Errata.lean`](Papers/arxiv_2507_16938/Errata.lean) | Example 1 perturbation witnesses (`misprintedPbsStep` and `α² μ² - 4 α + 4 = 0`) and exact algebraic equivalences. |
| Umbrella re-export | [`../arxiv-2507.16938.lean`](Papers/arxiv_2507_16938/) | Public re-export of all six modules in `namespace Papers.arxiv_2507_16938`. |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2507_16938'
```
