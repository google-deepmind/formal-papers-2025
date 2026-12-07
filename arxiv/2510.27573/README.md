# Sárközy's Theorem in $\mathbf{F}_2[x]$ (`arXiv:2510.27573v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Sárközy's theorem in $\mathbf{F}_2[x]$*
- **Author(s)**: Aleksandra Kowalska
- **Copyright**: Copyright © 2025 Aleksandra Kowalska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.27573v1 (`arXiv:2510.27573v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, and theorems of Aleksandra Kowalska, *"Sárközy's theorem in $\mathbf{F}_2[x]$"* (`arXiv:2510.27573v1`, compiled source `main.tex`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with two formalization notes documented in [Formalization Notes](#formalization-notes). Every declaration in this project lives inside `namespace Papers.arxiv_2510_27573`.

The main theorem is `Papers.arxiv_2510_27573.sarkozy_f2_poly` (Theorem 1.1): for every $\varepsilon > 0$, there exists $C > 0$ such that for all $N \in \mathbb{N}$ and every subset $A \subseteq G_N = \{f \in \mathbf{F}_2[x] : \deg f < N\}$ whose difference set $A - A$ contains no polynomial of the form $r - 1$ with $r \in \mathbf{F}_2[x]$ irreducible,
$$|A| \le C \cdot 2^{(\frac{7}{8} + \varepsilon) N}.$$

Hayes's prime polynomial exponential sum bound (`hayes_prime_exp_sum_bound`, Lemma 6.2; Hayes 1966 Theorem 5.3 / Lemma 7.1) is proved unconditionally from the Riemann hypothesis for curves over finite fields (`CurveRiemannHypothesis`) via explicit Carlitz cyclotomic and ray-class field extensions over $\mathbf{F}_2(x)$.

## Mathematical Carriers

- Polynomials and rational functions: `(ZMod 2)[X]`, `F[X]` (for finite fields `F`), and `RatFunc (ZMod 2)`
- Completion at infinity: `LaurentSeries (ZMod 2)` via `RatFunc.toLaurentInf (ZMod 2)`
- Polynomial arithmetic functions: `UniqueFactorizationMonoid.moebius`, `Polynomial.polyNorm`, `Polynomial.polyTotient`, `Polynomial.monicDivisors`, and `Polynomial.polyDivisorCount`

## Module Structure & Source Correspondence

| Module | Paper Section(s) | Key Formalized Results |
| :--- | :--- | :--- |
| [`FourierDefs.lean`](Papers/arxiv_2510_27573/FourierDefs.lean) | Section 2 | `polyDegreeLt` ($G_N$), `vonMangoldtDeg` ($\Lambda'$), Möbius identities (`sum_moebius_dvd`, `abs_moebius_le_one`), `torusInf` ($\mathbf{T}$), `addCharInf` ($e$), `sum_addCharInf_polyDegreeLt_mul_inv_eq` (Lemma 2.1), `fourierMod_inversion` (Lemma 2.2), `sum_polyDegreeLt_addCharInf` (Lemma 2.3), `infNorm_frac_sub_ge_of_ne` |
| [`AppendixArith.lean`](Papers/arxiv_2510_27573/AppendixArith.lean) | Appendix A, Section 5 | General finite-field (`F`) results `exists_dirichlet_approx`, `exists_dirichlet_approx_neg` (Lemma A.1), `exists_polyDivisorCount_le_rpow` (Lemma A.2), `exists_sum_polyDivisorCount_pow_le` (Lemma A.3), `norm_ramanujanSum_le` (Lemma A.4), plus $\mathbf{F}_2[x]$ `ramanujanSumReal` and `card_irreducible_natDegree_le_div` |
| [`LocalWeights.lean`](Papers/arxiv_2510_27573/LocalWeights.lean) | Section 4 | `lambdaPrimeMod`, `tauSqMod`, `lambdaTilde` (Eq. 4.7), `hTilde` (Eq. 4.8), `alphaCoeff` (Eq. 4.9), `alphaPrimeCoeff` (Eq. 4.10), `lambdaTrunc` (Eq. 4.11), `hTrunc` (Eq. 4.12), `psiFun` (Eq. 4.13), `psiPrimeFun` (Eq. 4.14) |
| [`FourierBounds.lean`](Papers/arxiv_2510_27573/FourierBounds.lean) | Sections 4–5 | `betaTrunc` (Eq. 4.15), `betaCoeff` (Eq. 4.16), `InFourierClass` ($\mathcal{C}_B(X)$), `fourierConv_inFourierClass` (Lemma 5.1), `betaTrunc_inFourierClass` |
| [`HayesPrimeSum.lean`](Papers/arxiv_2510_27573/HayesPrimeSum.lean) | Section 6 | `cTail` (Lemma 6.2), `sum_two_pow_mul_cTail` (Eq. 6.4), `RayGroup`, `rayLPoly` |
| [`HayesCyclotomic.lean`](Papers/arxiv_2510_27573/HayesCyclotomic.lean) | Section 6 | Carlitz cyclotomic extensions `cField`, infinity involution `cInfField`, ray-class compositum `rField`, Frobenius and ramification structure |
| [`HayesCurveBound.lean`](Papers/arxiv_2510_27573/HayesCurveBound.lean) | Section 6 | `norm_monicTraceSum_rayWeight_le`, `hayes_prime_exp_sum_bound` (Lemma 6.2) |
| [`CongruenceCharSum.lean`](Papers/arxiv_2510_27573/CongruenceCharSum.lean) | Section 9 | CRT congruence character sum bound `abs_sum_addCharInf_congr_le` (Lemma 9.1) |
| [`MajorMinorArcs.lean`](Papers/arxiv_2510_27573/MajorMinorArcs.lean) | Sections 7–10 | `exists_majorArc_of_large_expSum` (Proposition 4.2), `sum_psiPrimeFun_addCharInf_eq_majorArc` (Proposition 4.3), `abs_betaTrunc_sub_betaCoeff_le` (Proposition 4.4), `betaCoeff_nonneg` & `one_le_betaCoeff_zero_one` (Proposition 4.5) |
| [`SarkozyTheorem.lean`](Papers/arxiv_2510_27573/SarkozyTheorem.lean) | Sections 1, 3, 6 | `abs_sum_psiFun_sub_psiPrimeFun_le_of_sup` & `abs_sum_psiFun_sub_psiPrimeFun_le_of_uniform` (Lemma 6.1), `abs_sum_psiFun_sub_psiPrimeFun_le` (Proposition 4.1), `exists_vanDerCorput_weight` (Theorem 3.1), `sarkozy_of_vanDerCorput`, `sarkozy_f2_poly` (Theorem 1.1) |
| [`ErrataExamples.lean`](Papers/arxiv_2510_27573/ErrataExamples.lean) | Section 9 | Verified counterexample `main_lemma_for_34_step_counterexample` |

## Formalization Notes

Below are the two source-to-Lean adjustments identified in the compiled preprint (`main.tex`, `arXiv:2510.27573v1`):

### 1. Section 6, Lemma 6.1 (`main.tex`, Section 6, lines 434–449)

- **Source statement**: Lemma 6.1 is stated pointwise ("If for some $\theta$ and $0 < c < 1$ we have $\bigl|\sum_{f \in G_N} (\Lambda'(f) - \Lambda_R(f)) e(f\theta)\bigr| \lessapprox 2^{cN}$, then $\bigl|\sum_{f \in G_N} (\Psi(f) - \Psi'(f)) e(f\theta)\bigr| \lessapprox 2^{cN + Q}$").
- **Adjustment**: The proof in `main.tex` (lines 445–447) expands $H_Q(f)$ into its Fourier series and evaluates the $(\Lambda' - \Lambda_R)$ exponential sum at all shifted frequencies $\theta + \lambda$ with $\lambda = t/s$, $s \in G_Q$, $t \in (\mathbf{F}_2[x]/(s))^\times$, and the paper immediately applies Lemma 6.1 uniformly for all $\theta \in \mathbf{T}$ (line 452). A bound at a single frequency $\theta$ does not control the shifted sums.
- **Formalization**: [`abs_sum_psiFun_sub_psiPrimeFun_le_of_sup`](Papers/arxiv_2510_27573/SarkozyTheorem.lean) and [`abs_sum_psiFun_sub_psiPrimeFun_le_of_uniform`](Papers/arxiv_2510_27573/SarkozyTheorem.lean) take the uniform shifted-frequency bound over $s \in G_Q$, $t \in (\mathbf{F}_2[x]/(s))^\times$ as hypothesis, yielding the $C \cdot B \cdot 2^Q \cdot Q^k$ bound (via Lemma A.3) used to prove Proposition 4.1 (`abs_sum_psiFun_sub_psiPrimeFun_le`).

### 2. Section 9, Proof Step in Lemma 9.1 (`main.tex`, Section 9, line 578)

- **Source statement**: In the proof of Lemma 9.1, line 578 asserts
  $$\sum_{f \in \mathbf{F}_2[x]/(d)} 2^{\deg((f + f^2 r' q_1', d))} \le 2 \sum_{f \in \mathbf{F}_2[x]/(d)} 2^{\deg((f, d))},$$
  justifying the factor of $2$ by stating that the second sum contains all terms of the first.
- **Discrepancy**: Although the statement of Lemma 9.1 itself ($|S| \ll \tau(r)$) holds, the intermediate inequality on line 578 does not hold when $d$ has multiple irreducible divisors: modulo each prime factor $p \mid d$, $f(1 + f r' q_1')$ vanishes at two residue classes independently across prime factors via the Chinese Remainder Theorem. For $d = x(x+1)(x^2+x+1)$ and $r' = q_1' = 1$,
  $$2 \sum_{f \in G_4} 2^{\deg((f, d))} = 126 < 160 = \sum_{f \in G_4} 2^{\deg((f + f^2 r' q_1', d))}.$$
- **Verified Lean counterexample**: [`main_lemma_for_34_step_counterexample`](Papers/arxiv_2510_27573/ErrataExamples.lean).
- **Repaired formalization**: [`Papers.arxiv_2510_27573.abs_sum_addCharInf_congr_le`](Papers/arxiv_2510_27573/CongruenceCharSum.lean) (re-exported via [`MajorMinorArcs.lean`](Papers/arxiv_2510_27573/MajorMinorArcs.lean)) proves the sharp bound $|S| \le \tau(r)$ directly by splitting the constrained sum modulo $d$ into prime factors via CRT.
