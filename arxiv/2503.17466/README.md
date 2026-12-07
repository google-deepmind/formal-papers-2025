# Global Hypoellipticity and Solvability with Loss of Derivatives on the Torus

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of André Kowacs and Alexandre Kirilov,
*Global Hypoellipticity and Solvability with Loss of Derivatives on the Torus* (`arXiv:2503.17466v3`,
staged source `main_v2.tex`).

## Source & Attribution

- **Title**: *Global hypoellipticity and solvability with loss of derivatives on the torus*
- **Author(s)**: André Kowacs, Alexandre Kirilov
- **Copyright**: Copyright © 2025 André Kowacs, Alexandre Kirilov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.17466v3 (`arXiv:2503.17466v3`, staged `main_v2.tex`); DOI: https://doi.org/10.1016/j.jfa.2025.111231; Journal of Functional Analysis
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, proposition, lemma, corollary, and core example in `main_v2.tex` is formalized in
`namespace Papers.arxiv_2503_17466` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), reusing canonical upstream carriers and results:

- Periodic distributions $\mathscr{D}'(\mathbb{T}^n)$ and smooth functions $C^\infty(\mathbb{T}^n)$
  via `TorusDistribution` and `SmoothTorusFun` (`PaperLib.Analysis.PeriodicDistribution`).
- Sobolev Hilbert spaces $H^k(\mathbb{T}^n)$ and Sobolev embeddings $H^s(\mathbb{T}^n) \hookrightarrow C^k(\mathbb{T}^n)$ via `TorusElliptic.TorusSobolev` (`PaperLib.Analysis.TorusElliptic.Embedding`).
- Irrationality measure $\mu(\alpha)$, full-measure $\mu(\alpha) = 2$, and Roth's theorem via
  `TauCeti.irrationalityExponent`, `TauCeti.ae_irrationalityExponent_eq_two`, and
  `TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem` /
  `PaperLib.NumberTheory.DiophantineApproximation.Roth`.
- Sums of two, three, and four squares via `Mathlib.NumberTheory.SumTwoSquares`,
  `PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre`, and
  `Mathlib.NumberTheory.SumFourSquares`.

Illustrative remarks citing external irrationality bounds in Example 4.11(2)–(3) (Amou 1991 for
Champernowne constants $C_b$ and Waldschmidt 2008 for $\Gamma(1/4)$) are captured via their
general irrationality-measure corollaries `vectorField_indices_of_irrationalityExponent_eq` and
`vectorField_regularity_of_irrationalityExponent_le`, while the Euler's number $e$ and $e^2$
applications in Examples 4.11(1) and 5.6 are proved unconditionally via an elementary
Hermite–Padé proof of $\mu(e^k) = 2$ for every positive integer $k$.

Four statement/proof discrepancies found in `main_v2.tex` (the domain direction in the proof of
Theorem 3.10, the $n = 3$ case of Theorem 5.2(ii), the global hypoellipticity equivalence in
Corollary 5.3, and the prime-parameter admissibility and $n = 3, \lambda \equiv 7 \pmod 8$
regularity claims in Example 5.5) are documented in [Formalization Notes](#formalization-notes) with public
counterexample theorems and sharp repairs proved under standard Lean axioms.

## Module Overview

- [`Papers/arxiv_2503_17466.lean`](Papers/arxiv_2503_17466/): top-level umbrella importing all modules.
- [`Papers/arxiv_2503_17466/Defs.lean`](Papers/arxiv_2503_17466/Defs.lean): discrete $\ell^1$/$\ell^2$ frequency norms and
  weight comparison inequality, Sobolev-distribution bridge `toTorusDist` / `MemSobolev`, symbol
  classes $S^m(\mathbb{Z}^n)$ and intrinsic order $S^{[m]}(\mathbb{Z}^n)$, Fourier multipliers
  $p(D)$, formal transpose ${}^t p(D)$ and duality, Bessel potentials $\Lambda^s$, differential
  operators ($\partial_{x_j}$, $\Delta_{\mathbb{T}^n}$, heat, vector field, wave), and GH-$r$,
  $\mathrm{ind}_{GH}$, GS-$r$, $\mathrm{ind}_{GS}$, and `sobolevRange`.
- [`Papers/arxiv_2503_17466/Hypoellipticity.lean`](Papers/arxiv_2503_17466/Hypoellipticity.lean): Section 2 —
  Theorem 2.4 (`theoGH`), Corollary 2.5 (`coroGH`), Theorem 2.6 (`theoGHindex`), Remark 2.7
  (`elliptic_is_GH-0`), Examples 2.8–2.11 (logarithmic multiplier, Laplacian, $\partial_x$, heat
  operator with $C^k \to C^{k'}$ regularity, rational wave operator), Theorem 2.13
  (Greenfield–Wallach `theoGW`), Corollary 2.14 (`coro_GH_equiv` / Intro Theorem 1.1),
  Proposition 2.15 (`prop_single_sobolev_order`), and Corollary 2.16 (`coro_ind_gr_char`).
- [`Papers/arxiv_2503_17466/DiophantineHelpers.lean`](Papers/arxiv_2503_17466/DiophantineHelpers.lean): equivalence between
  Definition 4.6's irrationality measure and `TauCeti.irrationalityExponent`, Liouville's
  approximation bound for algebraic irrationals of degree $d$, Eisenstein irreducibility for
  $\sqrt[d]{\lambda}$ ($\lambda$ prime), and Hermite–Padé proof of
  `irrationalityExponent_exp_nat` ($\mu(e^k) = 2$ for $k > 0$).
- [`Papers/arxiv_2503_17466/Solvability.lean`](Papers/arxiv_2503_17466/Solvability.lean): Section 3 —
  Lemma 3.3 (`equivalence_ker0`), Theorem 3.4 (`theoGS`), Corollary 3.5 (`coroGHimpliesGS`),
  Example 3.6 and Remark 3.2, Corollary 3.7 (`coroGS1`), Theorem 3.8 (`theoGSindex`),
  Proposition 3.9 (`prop_single_sobolev_order_GS`), Theorem 3.10 (`teoGS-closed` / Intro
  Theorem 1.2) plus `heatOp_not_maps_all_sobolev_to_sobolev`, and Corollary 3.11 (`coro-GS2`).
- [`Papers/arxiv_2503_17466/VectorFields.lean`](Papers/arxiv_2503_17466/VectorFields.lean): Section 4 & Intro Theorem 1.3
  for $\partial_{x_1} - \alpha \partial_{x_2}$ on $\mathbb{T}^2$ — elliptic/rational/algebraic
  degree-$d$ summary and $\sqrt[d]{\lambda}$ example, Theorem 4.3 (Roth 1955), Proposition 4.4
  (`Thm2-GHr-vf-T2`), Proposition 4.8 (`Thm-irrational-measure`), Proposition 4.9
  (`Lebesgue-measure`), Theorem 4.10 (`Thm-GHr-GSr-characterization`), Theorem 1.3
  (`Thm-GHr-introduction`), and Example 4.11 (including unconditional $\alpha = e$).
- [`Papers/arxiv_2503_17466/WaveOperator.lean`](Papers/arxiv_2503_17466/WaveOperator.lean): Section 5 —
  Theorem 5.1 (`thm-wave-n=2`) on $\mathbb{T}^2$, Theorem 5.2 (`theo-wave-n+1`) on
  $\mathbb{T}^1 \times \mathbb{T}^n$ with the $n = 3$ counterexample and Gauss–Legendre sharp
  repair, Corollary 5.3 with true bounds, two counterexamples, and sharp repairs, and Remark 5.4
  (Bergamasco–Zani on $\mathbb{T}^2$).
- [`Papers/arxiv_2503_17466/WaveExamples.lean`](Papers/arxiv_2503_17466/WaveExamples.lean): Examples 5.5–5.6 —
  admissibility counterexamples and sharp prime-parameter $C^k$ solvability/regularity/low-regularity
  characterizations for $\partial_{x_1}^2 - \lambda \Delta_{\mathbb{T}^n}$, plus unconditional
  bounds for $\eta = e$ and algebraic irrational $\eta$.

## Formalization Notes

This section records verified statement and proof discrepancies identified in the staged source
`main_v2.tex` (`arXiv:2503.17466v3`, André Kowacs and
Alexandre Kirilov, *Global Hypoellipticity and Solvability with Loss of Derivatives on the Torus*).
Each discrepancy is accompanied by a public counterexample theorem and a sharp repaired theorem
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 5.2(ii) (`theo-wave-n+1`, `main_v2.tex:1551–1583, 1674–1678`): the case $n = 3$

- **Compiled statement**: For $\eta > 0$ with $\eta \notin \mathbb{Q}$ and
  $\eta^2 = a/b \in \mathbb{Q}$ ($\gcd(a, b) = 1$), item (ii) states that if $n \ge 3$ then
  $\mathrm{ind}_{GH}(p(D)) = \infty$ for $p(D) = \partial_{x_1}^2 - \eta^2 \Delta_{\mathbb{T}^n}$
  on $\mathbb{T}^1 \times \mathbb{T}^n$.
- **Discrepancy**: In the proof for $n = 3$ (`main_v2.tex:1556–1568`), substituting
  $j = 2(2k + 1)$ into $\lambda j^2 = 4(8\ell_2 + 7)$ yields $\lambda j^2 \equiv 4 \pmod{8}$, not
  $3 \pmod{8}$. When $ab$ (equivalently $bd$, where $a = c^2 d$ with $d$ square-free) is of the
  three-square-exceptional form $4^\ell(8m + 7)$, the product $bd j^2$ remains of the form
  $4^{\ell'}(8m' + 7)$ for every nonzero integer $j$, so by Legendre's three-square theorem the
  symbol $p(\xi) = -\xi_1^2 + \frac{a}{b}(\xi_2^2 + \xi_3^2 + \xi_4^2)$ vanishes only at $\xi = 0$
  and satisfies $|p(\xi)| \ge b^{-1} = b^{-1} |\xi|^{2-2}$ for all $\xi \neq 0$. Consequently,
  $p(D)$ is GH-$2$ with $\mathrm{ind}_{GH}(p(D)) = 2 \neq \infty$.
- **Counterexample theorem**: `Papers.arxiv_2503_17466.wave_dim3_sqrt_seven_counterexample`
  (`Papers/arxiv_2503_17466/WaveOperator.lean`) proves for $n = 3$ and $\eta = \sqrt{7}$
  ($a = 7, b = 1$) that $p(D)$ is GH-$2$ and $\mathrm{ind}_{GH}(p(D)) = 2 \neq \infty$.
- **Sharp repair**:
  - For $n \ge 4$, `Papers.arxiv_2503_17466.indGH_wave_eq_top_of_four_le` confirms
    $\mathrm{ind}_{GH}(p(D)) = \infty$ unconditionally via Lagrange's four-square theorem.
  - For $n = 3$, `Papers.arxiv_2503_17466.wave_dim3_sq_rat_char` proves the exact dichotomy:
    if $ab = 4^\ell(8m + 7)$ for some $\ell, m \in \mathbb{N}$, then $p(D)$ is GH-$2$ and
    $\mathrm{ind}_{GH}(p(D)) = 2$; otherwise $\mathrm{ind}_{GH}(p(D)) = \infty$.

### 2. Corollary 5.3 (`main_v2.tex:1684–1691`): global hypoellipticity equivalence for the wave operator

- **Compiled statement**: For $\eta > 0$, the corollary asserts that
  $p(D) = \partial_{x_1}^2 - \eta^2 \Delta_{\mathbb{T}^n}$ is not globally hypoelliptic if and
  only if either (i) $\eta \in \mathbb{Q}$, or (ii) $\eta \notin \mathbb{Q}$, $\eta^2 = a/b \in \mathbb{Q}$,
  and either $n \ge 3$ or ($n = 2$ and neither $a$ nor $b$ has an odd-exponent prime factor
  $q \equiv 3 \pmod{4}$).
- **Discrepancies**: The "if and only if" fails in both directions (while the inequalities
  $\mu(\eta) \le \mathrm{ind}_{GS}(p(D)) \le 2\mu(\eta^2)$ and, when globally hypoelliptic,
  $\mu(\eta) \le \mathrm{ind}_{GH}(p(D)) \le 2\mu(\eta^2)$ hold unconditionally and are proved in
  `wave_indGS_bounds` and `wave_indGH_bounds_of_isGloballyHypoelliptic`):
  1. **($\Rightarrow$) fails for Liouville $\eta$**: If $\eta > 0$ is a Liouville number, then
     $\eta$ is transcendental (so $\eta, \eta^2 \notin \mathbb{Q}$, violating both (i) and (ii)),
     yet $\mathrm{ind}_{GH}(p(D)) \ge \mu(\eta) = \infty$, so $p(D)$ is not globally
     hypoelliptic.
     - Counterexample theorem:
       `Papers.arxiv_2503_17466.wave_liouville_not_isGloballyHypoelliptic_counterexample`
       (`Papers/arxiv_2503_17466/WaveOperator.lean`) using `liouvilleNumber 2` for every $n \ge 1$.
  2. **($\Leftarrow$) fails at $n = 3, \eta = \sqrt{7}$**: Condition (ii) holds for $n = 3$ and
     $\eta = \sqrt{7}$, yet $p(D)$ is GH-$2$ and hence globally hypoelliptic.
     - Counterexample theorem:
       `Papers.arxiv_2503_17466.wave_dim3_sqrt_seven_isGloballyHypoelliptic_counterexample`
       (`Papers/arxiv_2503_17466/WaveOperator.lean`).
- **Sharp repair**: Proved in `Papers/arxiv_2503_17466/WaveOperator.lean` via:
  - `not_isGloballyHypoelliptic_waveOp_of_rat` ($\eta \in \mathbb{Q}$),
  - `isGloballyHypoelliptic_waveOp_iff_of_irrational_sq_rat` (exact iff for
    $\eta \notin \mathbb{Q}, \eta^2 = a/b \in \mathbb{Q}$ across all $n \ge 1$),
  - `isGloballyHypoelliptic_waveOp_of_sq_irrational_of_lt_top` ($\mu(\eta^2) < \infty \implies$ GH)
    and `not_isGloballyHypoelliptic_waveOp_of_liouville` ($\mathrm{Liouville}(\eta) \implies \neg$ GH)
    for $\eta, \eta^2 \notin \mathbb{Q}$,
  - `isGloballyHypoelliptic_waveOp_dim1_iff` (exact iff for $n = 1$: GH $\iff \eta \notin \mathbb{Q} \land \neg\mathrm{Liouville}(\eta)$).

### 3. Theorem 3.10 proof (`teoGS-closed`, `main_v2.tex:942`): Sobolev inclusion direction

- **Compiled proof remark**: In the proof of Theorem 3.10, `main_v2.tex:942` writes that for
  $m' > m$, $H^{k + m - r}(\mathbb{T}^n) \subset H^{k + m'}(\mathbb{T}^n)$ so that
  $p(D) : H^{k + m - r}(\mathbb{T}^n) \to H^k(\mathbb{T}^n)$ is everywhere defined.
- **Discrepancy**: For $r \ge 0$ and $m' > m$, $k + m - r < k + m'$, so the Sobolev inclusion runs
  in the opposite direction: $H^{k + m'}(\mathbb{T}^n) \subset H^{k + m - r}(\mathbb{T}^n)$.
  In general, $p(D)$ does not map all of $H^{k + m - r}(\mathbb{T}^n)$ into $H^k(\mathbb{T}^n)$ when
  $r > 0$.
- **Counterexample theorem**:
  `Papers.arxiv_2503_17466.heatOp_not_maps_all_sobolev_to_sobolev`
  (`Papers/arxiv_2503_17466/Solvability.lean`) shows that for the heat operator on $\mathbb{T}^2$
  ($m = 2$, GS-$1$, $r = 1$) and every $k \in \mathbb{R}$, there exists
  $u \in H^{k + 1}(\mathbb{T}^2)$ with $(\partial_{x_1} - \partial_{x_2}^2) u \notin H^k(\mathbb{T}^2)$.
- **Repaired formalization**: Theorem 3.10 (`isGS_iff_forall_isClosed_sobolevRange`) and
  Corollary 3.11 hold as stated when $p(D) : H^{k + m - r}(\mathbb{T}^n) \to H^k(\mathbb{T}^n)$ is
  interpreted as the standard densely defined unbounded operator with natural domain
  $\{ u \in H^{k + m - r}(\mathbb{T}^n) : p(D) u \in H^k(\mathbb{T}^n) \}$, whose range in
  $H^k(\mathbb{T}^n)$ is `sobolevRange p hp m r k`.

### 4. Example 5.5 (`main_v2.tex:1695–1697`): prime parameter $\lambda$ admissibility and $n = 3$ regularity

- **Compiled statement**: For a prime $\lambda > 0$ and $k > (n + 1)/2$, Example 5.5 claims that
  $\partial_{x_1}^2 u - \lambda \Delta_{\mathbb{T}^n} u = f \in C^k(\mathbb{T}^{n+1})$ admits a
  solution in $C^{k - \lceil n/2 \rceil - 1}(\mathbb{T}^{n+1})$ for every $f$ satisfying
  $\widehat{f}(0) = 0$, that every solution lies in $C^{k-2}(\mathbb{T}^{n+1})$ iff $n = 1$ or
  ($n = 2$ and $\lambda \equiv 3 \pmod{4}$), and that for $n \ge 3$ solutions can exhibit
  arbitrarily low regularity regardless of the smoothness of $f$.
- **Discrepancies**:
  1. **Admissibility fails whenever the symbol has nonzero zeros**: $\widehat{f}(0) = 0$ is
     sufficient for admissibility iff $n = 1$, $(n = 2 \land \lambda \equiv 3 \pmod{4})$, or
     $(n = 3 \land \lambda \equiv 7 \pmod{8})$. In every remaining prime case (already at
     $n = 2, \lambda = 2$ via $\xi = (2, 1, 1)$, at $n = 3, \lambda = 2$ via
     $\xi = (2, 1, 1, 0)$, and for all $n \ge 4$), the symbol vanishes at nonzero frequencies and
     there exists a smooth zero-mean $f$ for which the equation has no distributional solution.
  2. **Regularity at $n = 3, \lambda \equiv 7 \pmod{8}$**: For $n = 3$ and any prime
     $\lambda \equiv 7 \pmod{8}$ (e.g. $\lambda = 7$),
     $\partial_{x_1}^2 - \lambda \Delta_{\mathbb{T}^3}$ is GH-$2$ and globally hypoelliptic, so
     solutions for $f \in C^k(\mathbb{T}^4)$ ($k > 2$) necessarily lie in $C^{k-3}(\mathbb{T}^4)$
     and cannot exhibit arbitrarily low regularity when $f$ is smooth.
- **Counterexample theorems**:
  - `Papers.arxiv_2503_17466.wave_dim3_sqrt_two_admissibility_counterexample` and
    `Papers.arxiv_2503_17466.exists_smooth_zero_mean_unsolvable_waveOp_prime`
    (`Papers/arxiv_2503_17466/WaveExamples.lean`) construct smooth zero-mean right-hand sides $f$
    with no distributional solution at $n = 3, \lambda = 2$ and in every remaining prime case
    $(n = 2 \land \lambda \not\equiv 3 \pmod{4}) \lor (n = 3 \land \lambda \not\equiv 7 \pmod{8}) \lor n \ge 4$.
  - `Papers.arxiv_2503_17466.wave_dim3_sqrt_seven_counterexample` and
    `Papers.arxiv_2503_17466.wave_dim3_sqrt_seven_isGloballyHypoelliptic_counterexample`
    (`Papers/arxiv_2503_17466/WaveOperator.lean`) refute the $n \ge 3$ arbitrarily-low-regularity
    claim at $n = 3, \lambda = 7$.
- **Sharp repair**: Proved in `Papers/arxiv_2503_17466/WaveExamples.lean` via:
  - `Papers.arxiv_2503_17466.waveSymbol_prime_zero_iff_eq_zero`: exact classification of when
    `waveSymbol n (Real.sqrt lam)` vanishes only at the origin ($n = 1$,
    $n = 2 \land \lambda \equiv 3 \pmod{4}$, or $n = 3 \land \lambda \equiv 7 \pmod{8}$).
  - `Papers.arxiv_2503_17466.exists_contDiff_sol_waveOp_prime` and
    `Papers.arxiv_2503_17466.exists_contDiff_sol_waveOp_prime_of_zero_mean`:
    $C^k \to C^{k - \lceil n/2 \rceil - 1}$ solvability for all $n \ge 1$, prime $\lambda$, and
    $k > (n+1)/2$ under exact admissibility, and under $\widehat{f}(0) = 0$ in the three
    zero-only-at-origin regimes.
  - `Papers.arxiv_2503_17466.contDiff_evalTorus_waveOp_prime_dim1_or_dim2` ($C^k \to C^{k-2}$
    for $n = 1$ or $n = 2 \land \lambda \equiv 3 \pmod{4}$),
    `Papers.arxiv_2503_17466.contDiff_evalTorus_waveOp_prime_dim3` ($C^k \to C^{k-3}$ for
    $n = 3 \land \lambda \equiv 7 \pmod{8}$), and
    `Papers.arxiv_2503_17466.exists_kernel_not_memSobolev_waveOp_prime` (failure of global
    hypoellipticity and existence of homogeneous solutions $u \notin H^s(\mathbb{T}^{n+1})$ for
    every $s \in \mathbb{R}$ in all remaining prime cases).
