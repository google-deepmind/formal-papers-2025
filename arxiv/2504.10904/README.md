# A Pseudorandom Generator for Functions of Low-Degree Polynomial Threshold Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Pseudorandom Generator for Functions of Low-Degree Polynomial Threshold
Functions* by Penghui Yao and Mingnan Zhao (`arXiv:2504.10904v2`).

All definitions, intermediate lemmas, main theorems (Theorem 3.1, Lemma 4.1, Theorem 4.2,
Theorem 1.3), and formalization-note counterexamples are proved **unconditionally under standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom
axioms, and zero megatheorem dependencies. All declarations reside in
`namespace Papers.arxiv_2504_10904`.

## Source & Attribution

- **Title**: *A Pseudorandom Generator for Functions of Low-Degree Polynomial Threshold Functions*
- **Author(s)**: Penghui Yao, Mingnan Zhao
- **Copyright**: Copyright © 2025 Penghui Yao, Mingnan Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.10904 (`arXiv:2504.10904v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

The formalization builds directly on canonical `Mathlib`, `TauCeti`, and `CslibFrontier` carriers:

- **Gaussian space & polynomials**: `MeasureTheory.Measure.pi`, `ProbabilityTheory.gaussianReal`,
  `ProbabilityTheory.stdGaussian`, `MvPolynomial (Fin n) ℝ`, and `Polynomial.hermite`.
- **Log-concavity**: `TauCeti.LogConcave` and `TauCeti.LogConcave.convolution_product` (Prékopa–Leindler
  marginal log-concavity) for the 1D and `n`-dimensional Carbery–Wright anticoncentration proofs.
- **Explicit `k`-wise independent hashing**: `Cslib.Probability.trinomialPolyHash`,
  `Cslib.Probability.isKWiseIndependentHash_trinomialPolyHash`, and
  `Cslib.Probability.trinomialDeg` from `CslibFrontier.Probability.KWiseIndependent.Trinomial`
  for the explicit bit-level Box–Muller PRG construction.

### Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2504_10904.lean` | Public umbrella re-exporting all submodules |
| `Papers/arxiv_2504_10904/Defs.lean` | Gaussian space, PTF families, moment-matching Gaussians, PRGs, smooth derivatives |
| `Papers/arxiv_2504_10904/HermitePolynomials.lean` | Multivariate Hermite orthonormality, `lem_expanding`, `lem_close` |
| `Papers/arxiv_2504_10904/BumpAndTaylor.lean` | `C^∞` bump functions (`bumpPsi`, `smoothRho`), Taylor theorem, `fact_deri1`, `fact_deri2`, `fact_deri_repaired` |
| `Papers/arxiv_2504_10904/GaussianHypercontractivity.lean` | Ornstein–Uhlenbeck operator and Gaussian hypercontractivity (`thm_hc`) |
| `Papers/arxiv_2504_10904/DerivativeRatioBound.lean` | Good-point gradient ratio event bound (`lem_good_event`) |
| `Papers/arxiv_2504_10904/DerivativeConcentration.lean` | Higher-order gradient concentration (`lem_concentrate`) |
| `Papers/arxiv_2504_10904/CarberyWright1D.lean` | 1D log-concave Carbery–Wright anticoncentration (`carbery_wright_1d`) |
| `Papers/arxiv_2504_10904/CarberyWright.lean` | `n`-dimensional Gaussian Carbery–Wright via Lovász–Simonovits localization (`lem_anti`) |
| `Papers/arxiv_2504_10904/MollifierTaylor.lean` | Mollifier smoothness, multi-index Leibniz rule, and Taylor expansion bounds |
| `Papers/arxiv_2504_10904/FoolingMollifier.lean` | Mollifier invariance lemma (`lem_molli`) |
| `Papers/arxiv_2504_10904/FoolingContinuous.lean` | Hybrid step (`lem_hybrid`), `thm_cont`, and `thm_cont_informal` |
| `Papers/arxiv_2504_10904/BoxMullerHash.lean` | Exact 2D Box–Muller Gaussian law, Lipschitz truncation stability, and trinomial hash blocks |
| `Papers/arxiv_2504_10904/Discretization.lean` | Gaussian tail bound, `lem_discrete_two_k`, `lem_discrete`, `lem_discrete_informal` |
| `Papers/arxiv_2504_10904/MainPRG.lean` | Explicit PRG `explicitGaussianPRG`, `thm_main_formal`, `thm_main`, `main_theorems_nonvacuous` |

## Main Results

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Definition 1.1 (`intro.tex:9-18`) | `Papers.arxiv_2504_10904.IsGaussianPRG`, `Papers.arxiv_2504_10904.bitExpect` | Family `ℱ` of functions `(Fin n → ℝ) → Bool`, accuracy `ε : ℝ`, generator `G : (Fin r → Bool) → (Fin n → ℝ)`. Matches source 1:1. | `∀ F ∈ ℱ, \lvert 𝔼_s[F(G(s))] - 𝔼_{y ∼ 𝒩(0,1)^n}[F(y)] \rvert ≤ ε`. Matches source 1:1. | `stdGaussPi`, `boolToReal`, `bitExpect`, `Measure.pi`, `gaussianReal 0 1`. | Genuine uniform `{0,1}^r` expectation and standard Gaussian product measure; inhabited by `main_theorems_nonvacuous`. | `FAITHFUL` |
| Definition 1.2 (`intro.tex:56-61`) | `Papers.arxiv_2504_10904.funcOfPTFs`, `Papers.arxiv_2504_10904.funcOfPTFsFamily`, `Papers.arxiv_2504_10904.IsFuncOfPTFs` | `k` degree-`≤ d` polynomials `p : Fin k → MvPolynomial (Fin n) ℝ` and arbitrary Boolean combiner `f : (Fin k → Bool) → Bool`. Matches source 1:1. | `F(x) = f(sign(p_1(x)), ..., sign(p_k(x)))` with `sign(t) = (0 ≤ t)`. Matches source 1:1. | `MvPolynomial`, `MvPolynomial.eval`, `MvPolynomial.totalDegree`, `sign01`. | Canonical `MvPolynomial` carrier; non-constant quadratic witness in `main_theorems_nonvacuous`. | `FAITHFUL` |
| Theorem 1.3 (`intro.tex:142-146`) | `Papers.arxiv_2504_10904.thm_main` | `2 ≤ n`, `1 ≤ k`, `1 ≤ d`, `0 < ε < 1` (requiring `n ≥ 2` so `log n > 0`). Matches source 1:1. | Exists explicit `G : (Fin r → Bool) → (Fin n → ℝ)` `ε`-fooling `funcOfPTFsFamily n k d` with `r ≤ C · (k^4 d^{11}/ε^2) · (log(16kd/ε)+9)^{16} · (log(4kd/ε)+12) · log n = poly(k,d,1/ε) · log n`. | `IsGaussianPRG`, `funcOfPTFsFamily`, `explicitGaussianPRG`. | Explicit bit-level PRG wired end-to-end from `thm_main_formal`; jointly non-vacuous via `main_theorems_nonvacuous`. | `FAITHFUL` |
| Theorem 1.4 (`intro.tex:157-160`) | `Papers.arxiv_2504_10904.thm_cont_informal` | `1 ≤ k`, `1 ≤ d`, `0 < ε < 1`. Matches source 1:1. | Exists `R = O(log(kd/ε))` and `L = O((k^4 d^9 / ε^2) (log(kd/ε))^{15})` such that normalized sums of `L` independent `(2dR)`-moment-matching Gaussians `ε`-fool `funcOfPTFsFamily n k d`. | `IsMomentMatchingGaussian`, `normalizedSumMeasure`, `funcOfPTFsFamily`. | Explicit constants wired directly from `thm_cont`; no smuggled binders. | `FAITHFUL` |
| Lemma 1.5 (`intro.tex:171-173`) | `Papers.arxiv_2504_10904.lem_discrete_informal` | `1 ≤ d`, `1 ≤ L`, `0 < ε`, measurable `X_blk, Y_blk` with `𝒩(0,1)` marginals for `Y_blk`. Matches source 1:1. | Exists `δ ∈ (0, 1)` such that if `Y` `(ε/(2(k+1)))`-fools `funcOfPTFsFamily n k d` and `Pr[\lvert X_{i,j} - Y_{i,j} \rvert > δ] ≤ δ`, then `X` `ε`-fools `funcOfPTFsFamily n k d`. | `normSumMap`, `funcOfPTFsFamily`, `stdGaussPi`, `gaussianReal`. | Directly instantiated from `lem_discrete` with explicit `δ`; zero hidden assumptions. | `FAITHFUL` |
| Theorem 2.1 (`preliminary.tex:15-22`) | `Papers.arxiv_2504_10904.multidim_taylor_fderiv`, `Papers.arxiv_2504_10904.taylor_vector_counterexample` | Scalar `f : (Fin n → ℝ) → ℝ` with `ContDiff ℝ (d + 1) f` (vector-valued `ℝ^n → ℝ^n` single-point Lagrange remainder disproved by `taylor_vector_counterexample`). | Exact degree-`d` Taylor polynomial plus `(d+1)`-st derivative remainder at a single interior point `c ∈ (0, 1)`. | `ContDiff`, `iteratedFDeriv`, `Set.Ioo`. | Disproof and scalar repair both proved under standard Lean axioms; matches all downstream scalar uses. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Fact 2.2 (`preliminary.tex:34-36`) | `Papers.arxiv_2504_10904.fact_deri1`, `Papers.arxiv_2504_10904.fact_deri1_explicit` | `bumpPsi(x) = exp(1/(x^2 - 1))` on `\lvert x \rvert < 1` and `0` outside. Matches source 1:1. | `\lvert Ψ^{(t)}(x) \rvert ≤ t^{(3 + o(1))t}` (with `o(1) → 0` as `t → ∞`), plus explicit `80^t · t^{3t}` for all `t ∈ ℕ`. | `bumpPsi`, `iteratedDeriv`, `Filter.Tendsto`. | Canonical `C^∞` bump proved via explicit rational derivative polynomial recurrence. | `FAITHFUL` |
| Fact 2.3 (`preliminary.tex:48-50`) | `Papers.arxiv_2504_10904.fact_deri2`, `Papers.arxiv_2504_10904.fact_deri2_explicit`, `Papers.arxiv_2504_10904.rhoLit_not_differentiableAt_deriv_one` | Normalized `C^∞` integral transition `smoothRho` of `bumpPsi` (literal formula `rhoLit` is not `C^2` at `x = 1`, proved in `rhoLit_not_differentiableAt_deriv_one`). | `\lvert ρ^{(t)}(x) \rvert ≤ t^{(3 + o(1))t}` and explicit `160^t · t^{3t}` for all `t ∈ ℕ`, with `ρ = 0` on `(-∞, 0]` and `ρ = 1` on `[1, ∞)`. | `smoothRho`, `rhoLit`, `iteratedDeriv`. | Disproof of literal piecewise formula and full `C^∞` repair proved under standard Lean axioms. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Fact 2.4 (`preliminary.tex:52-55`, `app.tex:53-72`) | `Papers.arxiv_2504_10904.fact_deri_repaired`, `Papers.arxiv_2504_10904.fact_deri_eventually`, `Papers.arxiv_2504_10904.fact_deri_one_zero_false` | `u > 0`, `v > 0`, `n, m ∈ ℕ`, `c ∈ ℝ` (constant-free bound fails at `(1, 0)` for every `C^1` transition `ρ`, proved in `fact_deri_one_zero_false`). | `\lvert ∂_u^n ∂_v^m r(u,v) \rvert ≤ 160^{n+m} (n+m)^{4(n+m)} / (\lvert u \rvert^n \lvert v \rvert^m)` for all `n, m`, and `≤ (n+m)^{6(n+m)} / (\lvert u \rvert^n \lvert v \rvert^m)` for `n + m = 0` or `n + m ≥ 13`. | `smoothLogRatio`, `mixedDerivLogRatio`, `stirlingCoeff`. | Disproof at `(1, 0)` plus sharp universal and asymptotic repairs under standard Lean axioms. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma 2.5 (`preliminary.tex:89-96`) | `Papers.arxiv_2504_10904.lem_expanding` | `p : MvPolynomial (Fin n) ℝ` of degree `≤ d`, `x, y : Fin n → ℝ`, `0 ≤ λ`. Matches source 1:1. | `p(x + √λ y) = ∑_{\lvert α \rvert ≤ d} (∂^α φ(x) / √(α!)) λ^{\lvert α \rvert / 2} h_α(y)` where `φ = smoothedPoly λ p`. | `multiHermite`, `mvPolyPDeriv`, `smoothedPoly`, `multiIndicesLe`. | Exact Hermite expansion on canonical `MvPolynomial` and `Polynomial.hermite`. | `FAITHFUL` |
| Theorem 2.6 (`preliminary.tex:104-106`) | `Papers.arxiv_2504_10904.thm_hc` | `p : MvPolynomial (Fin n) ℝ` and `2 ≤ q`. (Specialized to polynomial functions, matching all uses in the paper.) | `\Vert p \Vert_q ≤ \Vert U_{\sqrt{q-1}} p \Vert_2` over `stdGaussPi n` (plus explicit `≤ (q-1)^{d/2} \Vert p \Vert_2`). | `polyNoiseOp`, `stdGaussPi`, `gaussL2Norm`, `MeasureTheory.eLpNorm`. | Proved from scratch via CLT/Bonami–Beckner two-point induction under standard Lean axioms. | `FAITHFUL` |
| Lemma 2.7 (`preliminary.tex:113-118`) | `Papers.arxiv_2504_10904.lem_anti` | `1 ≤ d`, `p : MvPolynomial (Fin n) ℝ` with `p.totalDegree ≤ d`, `gaussL2Norm p = 1`, `0 < ε`. Matches source 1:1. | `Pr_{y ∼ 𝒩(0,1)^n}[\lvert p(y) \rvert ≤ ε] ≤ 500000 · d · ε^{1/d}`. | `stdGaussPi`, `gaussL2Norm`, `TauCeti.LogConcave`. | Full Carbery–Wright proof via 1D log-concave anticoncentration + Lovász–Simonovits bisection localization; zero axioms. | `FAITHFUL` |
| Lemma 2.8 (`preliminary.tex:121-126`) | `Papers.arxiv_2504_10904.lem_close` | `p : MvPolynomial (Fin n) ℝ` of degree `≤ d`, `0 < δ`, `0 ≤ λ`, `x, y : Fin n → ℝ`, `0 < \Vert ∇^t p(x) \Vert`. Matches source 1:1. | Gaussian moment / closeness relation between `p(x + √λ y)` and `smoothedPoly λ p` derivatives. | `smoothedPoly`, `polyGradNorm`, `stdGaussPi`. | Proved unconditionally from multivariate Hermite orthonormality. | `FAITHFUL` |
| Lemma 2.9 (`preliminary.tex:129-136`) | `Papers.arxiv_2504_10904.lem_good_event` | `1 ≤ d`, `0 < ε`, `0 ≤ λ`, `p : MvPolynomial (Fin n) ℝ` of degree `≤ d`. Matches source 1:1. | `Pr_{y ∼ 𝒩(0,1)^n}[∃ t < d, \Vert ∇^t p(y) \Vert < ε \Vert ∇^{t+1} p(y) \Vert]` bounded by `O(d · ε)` (explicit constant). | `polyGradNorm`, `stdGaussPi`, `mvPolyPDeriv`. | Proved unconditionally via Gaussian integration by parts and hypercontractivity. | `FAITHFUL` |
| Lemma 2.10 (`preliminary.tex:141-147`) | `Papers.arxiv_2504_10904.lem_concentrate` | `0 ≤ λ`, `p : MvPolynomial (Fin n) ℝ` of degree `≤ d`, `x : Fin n → ℝ`, `t ≤ d`, `1 ≤ q`. Matches source 1:1. | `(𝔼_y[\Vert ∇^t p(x + √λ y) - ∇^t φ(x) \Vert^q])^{1/q} ≤ (∑_{j=t+1}^d (λ d q)^{j-t} \Vert ∇^j φ(x) \Vert^2)^{1/2}`. | `polyGradDiffNorm`, `polyGradSq`, `smoothedPoly`, `stdGaussPi`. | Direct consequence of `lem_expanding` and `thm_hc`; zero extra hypotheses. | `FAITHFUL` |
| Theorem 3.1 (`fool.tex:2-21`) | `Papers.arxiv_2504_10904.thm_cont` | `1 ≤ d`, `0 < ε < 1`, `R, L ≥ 1` satisfying explicit parameter conditions, `L` independent `(2dR)`-moment-matching Gaussian vectors `X_1, ..., X_L`. Matches source 1:1. | `\lvert 𝔼[F(L^{-1/2} ∑ X_i)] - 𝔼[F(y)] \rvert ≤ C_1 k d ε + C_2 (k d R^4 / √L)^R + ...` for every `F ∈ funcOfPTFsFamily n k d`. | `IsMomentMatchingGaussian`, `normalizedSumMeasure`, `funcOfPTFsFamily`. | Full hybrid telescoping via `lem_hybrid` and `lem_molli` with explicit constants. | `FAITHFUL` |
| Lemma 3.2 (`fool.tex:171-195`) | `Papers.arxiv_2504_10904.lem_molli` | `1 ≤ d`, `0 < ε`, `0 < λ < 1`, `R ≥ 1`, good point `x`, `(2dR)`-moment-matching `X`. Matches source 1:1. | `\lvert 𝔼[G(x + √λ X)] - 𝔼[G(x + √λ y)] \rvert` bounded by explicit degree-`R` Taylor remainder. | `mollifierG`, `IsGoodPoint`, `IsMomentMatchingGaussian`. | Proved via exact multi-index Taylor expansion (`MollifierTaylor`) and `lem_concentrate`. | `FAITHFUL` |
| Lemma 3.3 (`fool.tex:481-505`) | `Papers.arxiv_2504_10904.lem_hybrid` | `1 ≤ d`, `0 < ε`, `0 < λ < 1`, `R ≥ 1`, `(2dR)`-moment-matching `X`, independent `Z` of bounded variance. Matches source 1:1. | Single hybrid replacement error `\lvert 𝔼[F(√(1-λ) Z + √λ X)] - 𝔼[F(√(1-λ) Z + √λ y)] \rvert` bounded via `lem_molli` + `lem_good_event`. | `funcOfPTFs`, `IsMomentMatchingGaussian`, `mollifierG`. | Full hybrid proof matching `fool.tex:507-683` with explicit constants. | `FAITHFUL` |
| Lemma 4.1 (`discrete.tex:7-48`) | `Papers.arxiv_2504_10904.lem_discrete`, `Papers.arxiv_2504_10904.lem_discrete_two_k`, `Papers.arxiv_2504_10904.multilinear_negative_coeff_counterexample` | `1 ≤ d`, `1 ≤ L`, `0 < ε`, `0 < δ < 1`, measurable `X_blk, Y_blk` with `Y_{i,j} ∼ 𝒩(0,1)`, `Pr[\lvert X_{i,j} - Y_{i,j} \rvert > δ] ≤ δ`, and `Y` `ε`-fooling `funcOfPTFsFamily n k d` (or `2k` in `lem_discrete_two_k`). Matches source 1:1. | `\lvert 𝔼[F(X)] - 𝔼[F(y)] \rvert ≤ (k+1)ε + 6000000 k d δ^{1/d} √(nL)(log(1/δ)+2) + 2nLδ` (and `1·ε + ...` in `lem_discrete_two_k`, avoiding `2^{2k}` blowup). | `normSumMap`, `funcOfPTFsFamily`, `stdGaussPi`, `lem_anti`. | Multilinear sign reversal documented by `multilinear_negative_coeff_counterexample`; repaired directly without `2^{2k}` loss. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Theorem 4.2 (`discrete.tex:234-239`) | `Papers.arxiv_2504_10904.thm_main_formal`, `Papers.arxiv_2504_10904.seed_length_omitted_polylog_disproof`, `Papers.arxiv_2504_10904.main_theorems_nonvacuous` | `1 ≤ n`, `1 ≤ k`, `1 ≤ d`, `0 < ε < 1`. Matches source 1:1. | Explicit PRG `explicitGaussianPRG` `ε`-fooling `funcOfPTFsFamily n k d` with seed length `r ≤ 10^{63} (k^4 d^{11}/ε^2) (log(16kd/ε)+9)^{16} (log(4kdn/ε)+12)` (retaining the `(log(kd/ε))^{16}` factor from `L d R M`, proved necessary by `seed_length_omitted_polylog_disproof`). | `explicitGaussianPRG`, `IsGaussianPRG`, `Cslib.Probability.trinomialPolyHash`, `boxMuller`. | Explicit seed-length disproof + sharper `k^4` repaired bound; jointly inhabited by `main_theorems_nonvacuous`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |

## Formalization Notes

During formalization of `arXiv:2504.10904v2`, five technical discrepancies in the preprint were
identified, verified with compiling counterexamples under standard Lean axioms, and repaired so
that the entire proof chain and main theorem (Theorem 1.3) go through unconditionally:

1. **Vector-valued codomain in Theorem 2.1 (`preliminary.tex:15-22`, `arXiv:2504.10904v2`)**:
   The statement writes $f : \mathbb{R}^n \to \mathbb{R}^n$ with a single intermediate point
   $z = c x + (1-c) y$ ($c \in (0, 1)$) for the Lagrange remainder. As is classical for
   vector-valued functions, a common intermediate point need not exist across multiple coordinates
   (witnessed for $f(t) = (\cos t, \sin t)$ on $[0, 2\pi]$ in
   `Papers.arxiv_2504_10904.taylor_vector_counterexample`). Every application in the paper is
   scalar-valued ($f : \mathbb{R}^n \to \mathbb{R}$), which is formalized and proved in
   `Papers.arxiv_2504_10904.multidim_taylor_fderiv`.

2. **Piecewise formula for the transition bump $\rho$ (`preliminary.tex:38-44`, Fact 2.3, `preliminary.tex:48-50`, `arXiv:2504.10904v2`)**:
   In addition to a variable typo `t - 1` for `x - 1`, the displayed piecewise formula
   $\rho_{\mathrm{lit}}(x) = e \cdot \exp(1 / ((x-1)^2 - 1))$ on $(0, 1)$ with $1$ on $[1, \infty)$
   has $\lim_{x \to 1^-} \rho_{\mathrm{lit}}''(x) = -2 \neq 0 = \lim_{x \to 1^+} \rho_{\mathrm{lit}}''(x)$,
   so $\rho_{\mathrm{lit}}$ is not $C^2$ at $x = 1$ (proved in
   `Papers.arxiv_2504_10904.rhoLit_not_differentiableAt_deriv_one`). The formalization replaces it
   with the standard $C^\infty$ normalized antiderivative `Papers.arxiv_2504_10904.smoothRho` of
   `bumpPsi`, which satisfies all required support, monotonicity, and derivative bounds
   (`Papers.arxiv_2504_10904.fact_deri2`, `Papers.arxiv_2504_10904.fact_deri2_explicit`).

3. **Constant-free bound in Fact 2.4 (`preliminary.tex:52-55`, `app.tex:53-72`, `arXiv:2504.10904v2`)**:
   The stated bound $|\partial_u^n \partial_v^m r(u, v)| \le (n+m)^{6(n+m)} / (|u|^n |v|^m)$ fails at
   $(n, m) = (1, 0)$ for *every* $C^1$ transition function $\rho$ satisfying $\rho|_{(-\infty,0]} = 0$
   and $\rho|_{[1,\infty)} = 1$, because $\rho'(0) = 0$ and $\int_0^1 \rho' = 1$ force
   $\sup \rho' > 1 = 1^6$ (proved in `Papers.arxiv_2504_10904.fact_deri_one_zero_false`). The
   formalization proves both the universal bound
   $160^{n+m} (n+m)^{4(n+m)} / (|u|^n |v|^m)$ for all $n, m \in \mathbb{N}$
   (`Papers.arxiv_2504_10904.fact_deri_repaired`) and the literal $(n+m)^{6(n+m)}$ bound for
   $n + m = 0$ or $n + m \ge 13$ (`Papers.arxiv_2504_10904.fact_deri_eventually`).

4. **Sign reversal in the multilinear expansion step of Lemma 4.1 (`discrete.tex:140-147`, `arXiv:2504.10904v2`)**:
   The proof expands an arbitrary Boolean function $f : \{0, 1\}^k \to \{0, 1\}$ as a multilinear
   polynomial $\sum_S c_S \prod_{j \in S} z_j$ and replaces each monomial by its shifted upper
   bound; however, negative coefficients $c_S < 0$ reverse the direction of the inequality (witnessed
   for $f(z_0, z_1) = z_0 + z_1 - z_0 z_1$ in
   `Papers.arxiv_2504_10904.multilinear_negative_coeff_counterexample`). The formalization avoids
   multilinear expansion altogether: `Papers.arxiv_2504_10904.lem_discrete` proves the coupling
   directly under the exact $k$-PTF hypothesis via 2-PTF band indicators (giving $(k+1)\varepsilon$
   instead of $2^{2k} \varepsilon$), and `Papers.arxiv_2504_10904.lem_discrete_two_k` constructs a
   direct $2k$-PTF upper envelope giving $1 \cdot \varepsilon$ and zero exponential dependence on $k$.

5. **Omitted polylogarithmic factor in Theorem 4.2 (`discrete.tex:234-239`, `discrete.tex:284-285`, `arXiv:2504.10904v2`)**:
   In the proof of Theorem 4.2 (`discrete.tex:284-285`), the parameters
   $L = \Theta((k^4 d^9 / \varepsilon^2) \log^{15}(kd/\varepsilon))$,
   $R = \Theta(\log(kd/\varepsilon))$, and $M = \Theta(k d \log(kdn/\varepsilon))$ multiply to
   $L d R M = \Theta((k^5 d^{11} / \varepsilon^2) \log^{16}(kd/\varepsilon) \log(kdn/\varepsilon))$,
   whereas the displayed final bound omits the $\log^{16}(kd/\varepsilon)$ factor. Because
   $\log^{16}(kd/\varepsilon)$ is unbounded even at $n = 1$, no constant multiple of
   $(k^5 d^{11}/\varepsilon^2)\log(kdn/\varepsilon)$ uniformly dominates $L d R M$ (proved in
   `Papers.arxiv_2504_10904.seed_length_omitted_polylog_disproof`). Using `lem_discrete_two_k`
   (which eliminates a factor of $k$ in $M$), `Papers.arxiv_2504_10904.thm_main_formal` establishes
   the explicit seed-length bound
   $10^{63} (k^4 d^{11} / \varepsilon^2) (\log(16kd/\varepsilon) + 9)^{16} (\log(4kdn/\varepsilon) + 12)$,
   which still yields the verbatim informal seed length $\mathrm{poly}(k, d, 1/\varepsilon) \cdot \log n$
   of Theorem 1.3 (`Papers.arxiv_2504_10904.thm_main`).
