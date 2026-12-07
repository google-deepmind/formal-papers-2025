# Formalization of `arxiv-2510.16237`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: *Applications of AAA rational approximation* — Yuji Nakatsukasa and Lloyd N. Trefethen
(Acta Numerica survey, `p.tex`).

## Formalization Notes

*Applications of AAA rational approximation* — Yuji Nakatsukasa and Lloyd N. Trefethen
(`p.tex`).

Genuine mathematical discrepancies in `p.tex` are justified in Notes 1–5 below with compiling Lean disproofs under standard Lean axioms in `Papers/arxiv_2510_16237/Errata.lean`, while Note 6 records the sharp boundary-collar condition for Theorem 10.2 when $E \subseteq \partial\Omega$.

---

### Note 1: Algebraic typo in the forward Möbius transform of Theorem 21.1

1. **Source location**: `p.tex`, Section 21, Theorem 21.1, lines 4531–4537:
   $$\hat r_n(z) = \gamma_n \frac{r_n^*(z) - \sigma_n}{r_n^*(z) + \sigma_n}, \qquad
     r_n^*(z) = \sqrt{\sigma_n} \frac{\gamma_n + \hat r_n(z)}{\gamma_n - \hat r_n(z)}, \qquad
     \gamma_n = \frac{1 - \sigma_n}{1 + \sigma_n}.$$
2. **Counterexample**: For every $\sigma_n \in (0, 1)$, the inverse of
   $h(u) = \sqrt{\sigma_n} \frac{\gamma_n + u}{\gamma_n - u}$ is
   $u = \gamma_n \frac{w - \sqrt{\sigma_n}}{w + \sqrt{\sigma_n}}$, **not**
   $g(w) = \gamma_n \frac{w - \sigma_n}{w + \sigma_n}$. Evaluating at $u = 0$ gives
   $h(0) = \sqrt{\sigma_n}$ and
   $g(h(0)) = \gamma_n \frac{\sqrt{\sigma_n} - \sigma_n}{\sqrt{\sigma_n} + \sigma_n} \ne 0$.
   On the paper's own two-circle/two-disk benchmark ($E = \partial B(-5/4, 1)$,
   $F = \partial B(5/4, 1)$) at degree $n = 1$ ($\sigma_1 = 1/4$, $\gamma_1 = 3/5$, $\tau_1 = 4/5$),
   the Istace–Thiran ratio solution $r_1^*(z) = \frac{1}{2} \frac{z + 3/4}{z - 3/4}$ satisfies
   $r_1^*(-1/4) = -1/4$ at $-1/4 \in E$, so the literal formula
   $\gamma_1 \frac{r_1^*(z) - 1/4}{r_1^*(z) + 1/4}$ has a **pole directly on $E$** at $z = -1/4$
   and attains error $1 > 4/5 = \tau_1$ at $z = -9/4 \in E$.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2510_16237.Errata.erratum_zolo2_relation_not_inverse` (`Papers/arxiv_2510_16237/Errata.lean`)
   - `Papers.arxiv_2510_16237.Errata.erratum_zolo2_twoCircle_deg1_typo` (`Papers/arxiv_2510_16237/Errata.lean`)
4. **Sharp amended theorem**:
   - Istace–Thiran normalization (replacing $\sigma_n$ by $\sqrt{\sigma_n}$):
     `Papers.arxiv_2510_16237.Zolotarev.isIstaceThiranRatioSolution_iff_isZolotarevSignSolution`
     (`Papers/arxiv_2510_16237/Zolotarev.lean`).

---

### Note 2: Normalization mismatch in Theorem 21.1

1. **Source location**: `p.tex`, Section 21, lines
   4504–4508 (symmetric normalization condition) and lines 4525–4553 (Theorem 21.1, Möbius
   relation and extremal sets).
2. **Counterexample**: The normalization equation on lines 4504–4508 specifies the **symmetric
   normalization** $\min_{z \in F} |r_n^*(z)| = 1 / \max_{z \in E} |r_n^*(z)|$, under which
   $\max_{z \in E} |r_n^*(z)| = \sqrt{\sigma_n}$ and $\min_{z \in F} |r_n^*(z)| = 1/\sqrt{\sigma_n}$.
   However, Theorem 21.1 asserts under this normalization that
   $r_n^*(z) = \sqrt{\sigma_n} \frac{\gamma_n + \hat r_n(z)}{\gamma_n - \hat r_n(z)}$ and
   $M = M_1 \cup M_2$ with $M_1 = \{z \in E : |r_n^*(z)| = \sigma_n\}$ and
   $M_2 = \{z \in F : |r_n^*(z)| = 1\}$ — formulas that belong to the Istace–Thiran normalization
   $\min_{z \in F} |r_n^*(z)| = 1$ (and contradict the paper's own MATLAB implementation on line
   4612, `rstar = @(z) (gamma+rhat(z))./(gamma-rhat(z))`). On the paper's two-circle benchmark at
   $n = 1$ ($\sigma_1 = 1/4$, $\tau_1 = 4/5$, $\gamma_1 = 3/5$), the optimal symmetric-normalized
   solution $r_1^*(z) = (z + 3/4)/(z - 3/4)$ has $|r_1^*| \equiv 1/2$ on $E$ and $|r_1^*| \equiv 2$
   on $F$, so both stated extremal sets $M_1 = \{|r_1^*| = 1/4\}$ and $M_2 = \{|r_1^*| = 1\}$ are
   **empty**, whereas the sign extremal set $M$ is all of $E \cup F$; conversely,
   $\sqrt{\sigma_1} \frac{\gamma_1 + \hat r_1}{\gamma_1 - \hat r_1}$ has $\min_F = 1$ and
   $\max_E = 1/4$, violating the symmetric normalization ($1 \ne 4$).
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2510_16237.Errata.erratum_zolo2_normalization_mismatch` (`Papers/arxiv_2510_16237/Errata.lean`)
4. **Sharp amended theorem**:
   - Symmetric normalization, with
     $\hat r_n = \gamma_n \frac{r_n^* - 1}{r_n^* + 1}$,
     $r_n^* = \frac{\gamma_n + \hat r_n}{\gamma_n - \hat r_n}$,
     $M_1 = \{z \in E : |r_n^*(z)| = \sqrt{\sigma_n}\}$,
     $M_2 = \{z \in F : |r_n^*(z)| = 1/\sqrt{\sigma_n}\}$:
     `Papers.arxiv_2510_16237.Zolotarev.isSymmetricRatioSolution_iff_isZolotarevSignSolution`
     (`Papers/arxiv_2510_16237/Zolotarev.lean`).

---

### Note 3: Degree $n = 0$ degeneracy in Theorem 21.1

1. **Source location**: `p.tex`, Section 20, line 4218
   ("let $n \ge 0$ be an integer") and Section 21, Theorem 21.1, line 4535.
2. **Counterexample**: At $n = 0$ on $E = \partial B(-5/4, 1)$, $F = \partial B(5/4, 1)$, every
   degree-$0$ rational function is constant, so $\sigma_0 = 1$, $\tau_0 = 1$, $\gamma_0 = 0$,
   $\hat r_0 \equiv 0$ solves the sign problem, and $r_0^* \equiv 1$ solves the symmetric-normalized
   ratio problem. However, the Möbius inverse formula
   $\sqrt{\sigma_0} \frac{\gamma_0 + \hat r_0(z)}{\gamma_0 - \hat r_0(z)}$ degenerates identically
   to $0/0$ (not ratio-admissible; evaluates to $0 \ne 1$ under totalized division). The Möbius
   correspondence requires the non-degeneracy hypothesis $0 < \sigma_n < 1$ (equivalently
   $0 < \tau_n < 1$).
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2510_16237.Errata.erratum_zolo2_deg_zero_degenerate` (`Papers/arxiv_2510_16237/Errata.lean`)
4. **Sharp amended theorem**:
   - `Papers.arxiv_2510_16237.Zolotarev.isSymmetricRatioSolution_iff_isZolotarevSignSolution` and
     `Papers.arxiv_2510_16237.Zolotarev.isIstaceThiranRatioSolution_iff_isZolotarevSignSolution`
     (assuming `σ ∈ Set.Ioo (0 : ℝ) 1`, equivalently `τ ∈ Set.Ioo (0 : ℝ) 1`).

---

### Note 4: Missing non-pole guard $z \notin \{\pi_1, \dots, \pi_n\}$ in Theorem 12.1

1. **Source location**: `p.tex`, Section 12,
   Theorem 12.1, lines 2804–2823 ("Then for any $z \in \Omega$,
   $f(z) - r(z) = \frac{1}{2\pi i} \int_\Gamma \frac{\phi(z)}{\phi(t)} \frac{f(t)}{t - z} \, dt$").
2. **Counterexample**: The statement does not require the finite poles $\pi_1, \dots, \pi_n$ of $r$
   to lie outside $\Omega$, nor does it exclude $z \in \{\pi_1, \dots, \pi_n\}$. Take $n = 1$,
   $\Omega = B(0, 2)$, $\pi_1 = 1/2 \in \Omega$, $r(z) = 1/(z - 1/2)$, interpolation nodes
   $\zeta_0 = 0, \zeta_1 = 1, \zeta_2 = -1 \in \Omega$, and the entire quadratic polynomial
   $f(z) = \frac{8}{3} z^2 + \frac{4}{3} z - 2$ which satisfies $f(\zeta_k) = r(\zeta_k)$ for all
   $k = 0, 1, 2$. At $z = \pi_1 = 1/2 \in \Omega$, $f(z) - r(z)$ has a simple pole (so
   $|f(z) - r(z)| \to \infty$ as $z \to 1/2$), while under totalized division $\phi(1/2) = 0$ makes
   the right-hand contour integral $0$ whereas $f(1/2) - r(1/2) = -2/3 \ne 0$.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2510_16237.Errata.erratum_hermite_pole_inside_domain` (`Papers/arxiv_2510_16237/Errata.lean`)
4. **Sharp amended theorem**:
   - `Papers.arxiv_2510_16237.PotentialAndHarmonic.hermiteIntegralTwoNPlusOneSimple` and
     `Papers.arxiv_2510_16237.PotentialAndHarmonic.hermiteIntegralTwoNPlusOneConfluent`
     (`Papers/arxiv_2510_16237/PotentialAndHarmonic.lean`), adding the sharp non-pole guard
     `∀ k, z ≠ poles k` (poles $\pi_k \in \Omega \setminus \{z\}$ and even $\pi_k \in \Gamma$ remain
     fully permitted!).

---

### Note 5: Missing non-vanishing denominator condition in the proof remark of Theorem 2.1

1. **Source location**: `p.tex`, Section 2, proof remark
   immediately following Theorem 2.1, lines 439–440:
   "This will happen at the latest at step $n = \lfloor m/2 \rfloor$ if all the barycentric weights
   are nonzero at that step."
2. **Counterexample**: Take $m = 3$ sample points $Z = (-1, 1, 0)$ with values $F = (1, 1, 0)$ and
   step $n = \lfloor 3/2 \rfloor = 1$ with support points $t = (-1, 1)$, $f_t = (1, 1)$ and
   remaining point $z_0 = 0$, $F_0 = 0$. The $1 \times 2$ Loewner matrix is $A = [-1, 1]$, whose
   unit nullvector $\beta = (1/\sqrt{2}, 1/\sqrt{2})$ satisfies $A \beta = 0$ and has **all
   barycentric weights nonzero** ($\beta_0, \beta_1 \ne 0$). Yet at $z_0 = 0$, both
   $D(0) = \sum \beta_k / (0 - t_k) = 0$ and $N(0) = \sum \beta_k f_{t_k} / (0 - t_k) = 0$ vanish
   simultaneously (a Froissart cancellation / unattainable point), and the reduced rational
   function is identically $r(z) \equiv 1 \ne 0 = F_0$. (Theorem 2.1 itself remains completely true
   because the iteration can proceed to $n = m - 1$ where all sample points are support points.)
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2510_16237.Errata.erratum_aaa_halfway_unattainable_point` (`Papers/arxiv_2510_16237/Errata.lean`)
   - `Complex.unattainable_loewner_nullvector_witness` (`PaperLib/Analysis/Complex/BarycentricRational.lean`)
4. **Sharp amended theorem**:
    - `Papers.arxiv_2510_16237.AAA.aaa_exact_convergence` (full Theorem 2.1 via termination at some $n \le m - 1$)
      and `Papers.arxiv_2510_16237.AAA.aaa_halfway_exact_interpolation` (adding the sharp non-vanishing
      denominator hypothesis `barycentricDen t β (Z i) ≠ 0` at non-support points,
      `Papers/arxiv_2510_16237/AAA.lean`).

---

### Note 6: Sharp accessibility condition for boundary continua in Theorem 10.2

1. **Source location**: `p.tex`, Section 10, Theorem 10.2, lines 2180–2192
   ("Let $E$ be a bounded continuum with piecewise smooth boundary in $\operatorname{clos}\Omega$...").
2. **Mathematical scope**: When $E \subseteq \Omega$, `IsPiecewiseSmoothContinuum E` automatically ensures either a nonempty interior or an interior regular $C^1$ arc, so conditional Hölder stability holds unconditionally for every `f` differentiable on `Ω` (`theorem_9_2_of_subset`). However, when $E \subseteq \partial\Omega$ sits behind infinitely narrow domain bottlenecks (zero harmonic measure on $E$), a function analytic on $\Omega \cup E$ can remain small on $E$ while failing Hölder continuation to $z \in \Omega \setminus \operatorname{clos} E$.
3. **Formalized statement**:
   - `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.theorem_9_2` adds the sharp accessibility disjunction `(E ∩ Ω).Nonempty ∨ Complex.HasOneSidedC1Collar Ω E` on `E ⊆ closure Ω`.
   - `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.theorem_9_2_of_subset` gives the pure interior statement under `E ⊆ Ω` with no collar assumption (`AnalyticContinuationAndSchwarz.lean`).

## Source & Attribution

- **Title**: *Applications of AAA rational approximation*
- **Author(s)**: Yuji Nakatsukasa and Lloyd N. Trefethen
- **Source**: [https://arxiv.org/abs/2510.16237](https://arxiv.org/abs/2510.16237) (latest arXiv record: [`arXiv:2510.16237v1`](https://arxiv.org/abs/2510.16237v1), 2025-10-17); DOI: [10.1017/S0962492925100263](https://doi.org/10.1017/S0962492925100263); Journal reference: Acta Numerica 35 (2026) 459-601
- **Copyright**: Copyright © 2025 Yuji Nakatsukasa and Lloyd N. Trefethen (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2510_16237/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and formalization notes recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Reusable Infrastructure in `PaperLib` (`PaperLib/Analysis/Complex/`)

1. `PaperLib.Analysis.Complex.BarycentricRational` (`PaperLib/Analysis/Complex/BarycentricRational`):
   Barycentric rational evaluation, removable-singularity limits, type `(n, n)` polynomial quotient
   representation, Loewner matrix identity and rank-nullity kernel, `(n + 2) × (n + 2)` arrowhead
   generalized eigenvalue pencil determinant, and Schneider–Werner barycentric derivative formulas.
2. `PaperLib.Analysis.Complex.HermiteRationalIntegral` (`PaperLib/Analysis/Complex/HermiteRationalIntegral`):
   Generalized rational Hermite contour integral formula via `TauCeti.Contour.Cycle` homology and
   `PaperLib.Analysis.Contour.ResidueAtInfty`, specializing to `(n + 1)`-point, Stahl's
   `(2n + 1)`-point squared-denominator formula, and arbitrary degree-`n` companion polynomials.
3. `PaperLib.Analysis.Complex.LogarithmicConjugation` (`PaperLib/Analysis/Complex/LogarithmicConjugation`):
   Axler's Logarithmic Conjugation Theorem for harmonic functions on finitely connected planar
   domains, proved via cycle homology (`TauCeti.Contour.Cycle.homologyCauchyTheorem`), real-part
   vanishing of closed Wirtinger periods, finite-dimensional `ℚ`-basis flux extraction, and
   `TauCeti.Contour.Primitive`.
4. `PaperLib.Analysis.Complex.SchwarzFunction` (`PaperLib/Analysis/Complex/SchwarzFunction`):
   Regular analytic curves/arcs (bridged to injective holomorphic images of the unit circle and
   open arcs/intervals), reflection domains with holomorphic Schwarz function `S`, Schwarz
   reflection across analytic curves via local conformal straightening + identity theorem +
   `TauCeti.differentiableOn_schwarzReflection_of_symmetric`, and real-axis / unit-circle
   benchmarks.
5. `PaperLib.Analysis.Complex.AnalyticContinuationStability` (`PaperLib/Analysis/Complex/AnalyticContinuationStability`):
   Runge peak-polynomial ill-posedness of unbounded analytic continuation, Hadamard three-circles
   clopen chain propagation on connected open domains, explicit holomorphic logarithmic two-constants
   barrier on one-sided collars and interior `C¹` arcs, and the exact annulus falloff bound.

## Theorem-by-Theorem Fidelity Table

| Source Item | Location (`p.tex`) | Lean Declaration | Module | Status | Axioms | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Theorem 2.1 (AAA exact convergence) | Sec 2, ll. 354–357, 433–436 | `Papers.arxiv_2510_16237.AAA.aaa_exact_convergence` | `Papers.arxiv_2510_16237.AAA` | Proved | Standard Lean axioms | Exact greedy AAA convergence (`IsAAAGreedySeq` starting from `r := 0`, maximizing `‖F i‖`) at step `n ≤ m - 1`; sharp `n = ⌊m/2⌋` lemma in `aaa_halfway_exact_interpolation` (Note 5). |
| Arrowhead pole/zero pencil | Sec 4, ll. 834–857 | `Papers.arxiv_2510_16237.AAA.poles_iff_arrowhead_det_zero`, `zeros_iff_arrowhead_det_zero` | `Papers.arxiv_2510_16237.AAA` | Proved | Standard Lean axioms | Exact determinant identity `(-1)^(n+1) * eval λ (barycentricDenPoly t β)`. |
| Schneider–Werner derivative formulas | Sec 5, ll. 1265–1295 | `Papers.arxiv_2510_16237.AAA.barycentric_deriv_off_support`, `barycentric_deriv_at_support` | `Papers.arxiv_2510_16237.AAA` | Proved | Standard Lean axioms | Schneider–Werner barycentric derivative formulas off and at support points. |
| Theorem 10.1 (Unbounded continuation ill-posedness) | Sec 10, ll. 2161–2170 | `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.theorem_9_1_value`, `theorem_9_1_bound` | `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz` | Proved | Standard Lean axioms | Entire polynomial witness attaining arbitrary value `c` / bound `M` while `‖f‖_E ≤ ε`, plus joint non-vacuity witness `analcont_thm1_witness`. |
| Theorem 10.2 (Conditional Hölder stability) | Sec 10, ll. 2180–2192 | `theorem_9_2`, `theorem_9_2_of_subset` | `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz` | Proved | Standard Lean axioms | Unified piecewise-smooth continuum `IsPiecewiseSmoothContinuum` theorem (`theorem_9_2` on `closure Ω` with `(E ∩ Ω).Nonempty ∨ HasOneSidedC1Collar`, `theorem_9_2_of_subset` on `E ⊆ Ω`, witness `analcont_thm2_witness`; Note 6), backed by regime lemmas `theorem_9_2_nonemptyInterior`, `theorem_9_2_interiorC1Arc`, `theorem_9_2_boundaryC1Arc`. |
| Annulus falloff exponent | Sec 10, ll. 2198–2205 | `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.annulus_falloff_exponent` | `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz` | Proved | Standard Lean axioms | Exact Hadamard exponent `1 - log(‖z‖/r₁)/log(r₂/r₁) ∈ (0, 1)` + sharpness witness. |
| Theorem 11.1 (Real-axis Schwarz reflection) | Sec 11, ll. 2373–2382 | `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.theorem_10_1` | `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz` | Proved | Standard Lean axioms | Real-axis Schwarz reflection existence, formula `F(z̄) = F(z)̄`, and uniqueness. |
| Theorem 11.2 (Analytic-curve Schwarz reflection) | Sec 11, ll. 2455–2468 | `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.theorem_10_2`, `theorem_10_2_unique` | `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz` | Proved | Standard Lean axioms | Reflection across regular analytic curves via Schwarz function `S` + unit-circle benchmark `S(z) = z⁻¹`. |
| Theorem 12.1 (Stahl `(2n+1)`-point Hermite integral) | Sec 12, ll. 2804–2823 | `hermiteIntegralTwoNPlusOneSimple`, `hermiteIntegralTwoNPlusOneConfluent` | `Papers.arxiv_2510_16237.PotentialAndHarmonic` | Repaired (Note 4) | Standard Lean axioms | Adds sharp non-pole guard `∀ k, z ≠ poles k` (Note 4); includes `(n+1)`-point & companion-polynomial forms + `n = 1` witness. |
| Theorem 21.1 (Zolotarev Möbius equivalence) | Sec 21, ll. 4525–4553 | `isSymmetricRatioSolution_iff_isZolotarevSignSolution`, `isIstaceThiranRatioSolution_iff_isZolotarevSignSolution` | `Papers.arxiv_2510_16237.Zolotarev` | Repaired (Notes 1–3) | Standard Lean axioms | Proved in both symmetric and Istace–Thiran normalizations for `σ ∈ (0, 1)`; compiling disproofs of differences from the source text in `Errata.lean`. |
| Two-disk/two-circle exact Zolotarev benchmark | Sec 21, ll. 4624–4632 | `twoDisk_isSymmetricRatioSolution`, `twoDisk_isZolotarevSignSolution`, `twoDisk_deg30_ratio_and_sign` | `Papers.arxiv_2510_16237.Zolotarev` | Proved | Standard Lean axioms | Complete optimality (under standard Lean axioms) for all `n` (`σ_n = 2^{-2n}`, `τ_n = 2^{-(n-1)}/(1+2^{-2n})`) on both circles and closed disks. |
| Cauchy-transform quadrature | Sec 22, ll. 4775–4826 | `quadrature_fubini_identity`, `quadrature_residue_formula`, `quadrature_error_bound`, `quadrature_interval_error_bound` | `Papers.arxiv_2510_16237.PotentialAndHarmonic` | Proved | Standard Lean axioms | Dual Fubini identity `∫ w(x) f(x) dx = ∫_γ f(s) C(s) ds` via `cauchyTransformInterval`, residue quadrature formula, and end-to-end interval error bound `|I - Iₙ| ≤ ε |γ| ‖f‖_γ`. |
| Theorem 24.1 (Logarithmic Conjugation) | Sec 24, ll. 5211–5223 | `Papers.arxiv_2510_16237.PotentialAndHarmonic.logarithmic_conjugation_theorem` | `Papers.arxiv_2510_16237.PotentialAndHarmonic` | Proved | Standard Lean axioms | Full Axler 1986 theorem on finitely connected domains + `N = 0` corollary + annulus witness. |
| Rational Wiener–Hopf splitting & Hilbert transform | Sec 28, ll. 6213, 6250–6268 | `Papers.arxiv_2510_16237.PotentialAndHarmonic.rational_wienerHopf_real_symmetry`, `rational_wienerHopf_witness` | `Papers.arxiv_2510_16237.PotentialAndHarmonic` | Proved | Standard Lean axioms | Rational Wiener–Hopf conjugate symmetry, `(r₊(t) - r₋(t))/i = 2 Im(r₊(t))`, pointwise principal-value Hilbert transform `Complex.hilbertTransformPV r s = 2 Im(r₊(s))`, and concrete witness. |
| Type `(1, 1)` `r(∞) = 0` ill-posedness | Type `(m, n)` section, ll. 6932–6949 | `Papers.arxiv_2510_16237.AAA.type01_approx_error_gt_one`, `exists_type01_approx_error_lt` | `Papers.arxiv_2510_16237.AAA` | Proved | Standard Lean axioms | Unattained infimum error `1` for `f(x) = 2x e^{1 - x}` on `[0, ∞)`. |
