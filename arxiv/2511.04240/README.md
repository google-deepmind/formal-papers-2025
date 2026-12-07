# Formalization of `arxiv-2511.04240` — *A random polynomial with multiplicative coefficients is almost surely irreducible*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Péter P. Varjú and Max Wenqiang Xu, *A random polynomial with multiplicative coefficients is almost surely irreducible* ([arXiv:2511.04240](https://arxiv.org/abs/2511.04240))
- **Source**: `Fekete_Polynomial.tex`
- **Root umbrella**: [`Papers/arxiv_2511_04240.lean`](Papers/arxiv_2511_04240/) (`Papers.arxiv_2511_04240`)
- **Dependencies & conditional hypotheses**:
  - Built strictly over `Mathlib`, `TauCeti`, and `PaperLib` canonical infrastructure (zero cross-paper imports), applying the quantitative narrow-step Green–Tao theorem of Tao–Ziegler (2015) and Shao (2017) (`Nat.tao_ziegler_shao_narrow_prime_ap` via `Nat.exists_disjoint_narrow_prime_ap_finset` in `PaperLib.Dynamics.NilfactorGowers.NarrowPrimeProgression`, Theorem 4.2) in `NumberOfRoots.lean` and downstream in `MainTheorem.lean`.
  - **Open conjectures explicitly assumed as `Prop` hypotheses**: `DedekindRiemannHypothesis` (and per-factor `NumberField.RiemannHypothesis` / rational `RiemannHypothesis`, `GeneralizedRiemannHypothesis` derived under standard Lean axioms in `PaperLib.NumberTheory.ClassFieldHecke.CyclotomicRiemannHypothesis`) from `PaperLib.NumberTheory.RiemannHypothesis.Dedekind`, explicitly assumed on Theorem 1.1, Corollary 1.3, Proposition 2.1, Proposition 2.2, and Theorem 6.1 just as in the paper.
- **Verification**: `0` `sorry`s, `0` warnings, `0` errors.

## Formalization Notes

All mathematical discrepancies discovered while formalizing Péter P. Varjú and Max Wenqiang Xu,
*A random polynomial with multiplicative coefficients is almost surely irreducible*
(`Fekete_Polynomial.tex`) are documented below in accordance with
the formalization notes. Every item cites the exact source location, explains the
mathematical counterexample, points to a compiling Lean counterexample theorem satisfying all
remaining original hypotheses, and points to the sharp amended theorem(s).

### 1. Missing $q \nmid k$ Guard in Lemma 3.2

1. **Source location**: `Fekete_Polynomial.tex`, Section 3,
   Lemma 3.2 (lines 510–521) and proof reduction step (lines 649–653).
2. **Mathematical explanation**: Lemma 3.2 assumes $k \in \mathbb{Z}_{>0}$
   and replaces $(\xi_1, \xi_2)$ by $(\xi_1 a^{j_0} + \xi_2 j_0 a^{j_0 - 1},\, \xi_2 k a^{k + j_0 - 1})$,
   claiming the new pair is not $(0, 0)$ whenever $(\xi_1, \xi_2) \neq (0, 0)$ over $\mathbb{F}_q$.
   When $q \mid k$, taking $k = q$, $j_0 = 0$, $(\xi_1, \xi_2) = (0, 1)$, and any non-exceptional
   residue $a \in \mathbb{F}_q$ makes every term $\xi_1 a^{jk + j_0} + \xi_2 (jk + j_0) a^{jk + j_0 - 1}
   = q j a^{jq - 1} = 0$ in $\mathbb{F}_q$ (in particular smaller than $q^{1 - 2/(l+1)} / (l+1)$),
   while $a^q = a$ is not $l$-exceptional. (In Proposition 3.1, `¬ q ∣ k` holds
   automatically because $k \ge q - 1$ would force $a^{q-1} \in \{0, 1\}$, which is already
   $l$-exceptional.)
3. **Compiling Lean counterexample**: `Papers.arxiv_2511_04240.not_largeElement_without_not_dvd` in
   `Papers/arxiv_2511_04240/ExceptionalPoly.lean`.
4. **Amended Lean theorem**: `Papers.arxiv_2511_04240.exists_exceptionalResidue_of_small_derivPair_ap` in
   `Papers/arxiv_2511_04240/ExceptionalPoly.lean` (requiring `¬ q ∣ k` in addition to `0 < k`).

### 2. Missing $q \nmid \mathrm{lc}(P)$ Guard in Lemma 2.3

1. **Source location**: `Fekete_Polynomial.tex`, Section 2,
   Lemma 2.3 (lines 399–405).
2. **Mathematical explanation**: Lemma 2.3 asserts
   $B_P(q) = \sum_{Q \mid P \text{ irred}} A_{K_Q}(q)$ whenever $q \nmid \Delta_{\widetilde{P}}$,
   omitting $q \nmid \mathrm{lc}(P)$. If $P = 2x + 1$ and $q = 2$, then $\widetilde{P} = 2x + 1$
   has discriminant $\Delta_{\widetilde{P}} = 1$ (coprime to $2$), while $P \equiv 1 \pmod 2$ has
   $B_P(2) = 0$ roots in $\mathbb{F}_2$, whereas $K_P = \mathbb{Q}$ has $A_{\mathbb{Q}}(2) = 1 \neq 0$.
3. **Compiling Lean counterexample**: `Papers.arxiv_2511_04240.not_lm_A_B_without_not_dvd_leadingCoeff` in
   `Papers/arxiv_2511_04240/DiscriminantRoots.lean`.
4. **Amended Lean theorem**: `Papers.arxiv_2511_04240.rootsModCount_eq_sum_natCard_heightOneSpectrum` in
   `Papers/arxiv_2511_04240/DiscriminantRoots.lean` (adding `¬ (q : ℤ) ∣ P.leadingCoeff`).

### 3. Missing Primitivity Guard in Proposition 2.1

1. **Source location**: `Fekete_Polynomial.tex`, Section 2,
   Proposition 2.1 (lines 361–375) and proof (lines 432–441).
2. **Mathematical explanation**: The proof bounds $B_P(q) \le d$ at bad primes $q$ and invokes
   Lemma 2.3 on all other primes. If $P \in \mathbb{Z}[x]$ is not primitive, both steps
   can fail: taking $P = q$ (a large prime, $P \neq 0$, $\deg P = 0 \le d = 2$, coefficients bounded
   by $M = q$), `distinctIrredFactors P = ∅` so the RH hypothesis on all $K_Q$ holds vacuously
   under standard Lean axioms, yet $P \equiv 0 \pmod q$ gives $B_P(q) = q$. At $X = \log q$,
   $\sum_p B_P(p) \log p \cdot h_X(\log p) = 2 \log q \to \infty$, while
   $0 + C d^2 X^2 \log(d M) e^{-X/2} = O((\log q)^3 q^{-1/2}) \to 0$. Requiring `P.IsPrimitive`
   ensures $P \neq 0$, $P \bmod q \neq 0$ (so $B_P(q) \le d$ for all primes $q$), and limits primes
   dividing $\mathrm{lc}(P)$ in $(e^X / 2, e^X]$ to $O(\log M / X)$. Additionally, the bound holds
   for $1 \le M$ (relaxing $M > 1$, as invoked with $M = 1$ in Section 5, line 994).
3. **Compiling Lean counterexample**: `Papers.arxiv_2511_04240.not_pr_number_distinct_factors_without_isPrimitive`
   in `Papers/arxiv_2511_04240/DistinctFactors.lean`.
4. **Amended Lean theorems**:
   `Papers.arxiv_2511_04240.exists_sum_rootsModCount_dyadicWindow_sub_card_distinctIrredFactors_le` and
   `Papers.arxiv_2511_04240.dedekindRH_sum_rootsModCount_dyadicWindow_sub_card_distinctIrredFactors_le` in
   `Papers/arxiv_2511_04240/DistinctFactors.lean`.

### 4. Missing $d \ge 1$ Guard in Theorem 1.1

1. **Source location**: `Fekete_Polynomial.tex`, Section 1,
   lines 157–172 (`For d \in \Z_{\ge 0} ... P_d(X) = X_1 x + \dots + X_d x^d` and Theorem 1.1).
2. **Mathematical explanation**: Line 157 defines $P_d(x)$ for all $d \in \mathbb{Z}_{\ge 0}$,
   whereas Theorem 1.1 requires $d \ge 1$ (indeed Section 5 sets $R(x) = P_{d+1}(x)/x$,
   where $d + 1 \ge 1$). At $d = 0$, $P_0(x) = 0$ and $P_0(x)/x = 0$ is not irreducible in
   $\mathbb{Z}[x]$, so $\mathbb{P}[P_0(x)/x \text{ irreducible}] = 0$; meanwhile, for every
   $\varepsilon > 1/2$ (e.g., $\varepsilon = 1$, where $-1/2 + \varepsilon > 0$ and
   $0^{-1/2 + \varepsilon} = 0$ holds genuinely without any division-by-zero ambiguity), the
   claimed lower bound reduces to $1 - C \cdot 0 = 1 \le 0$, which fails for every $C \in \mathbb{R}$.
   (For $0 < \varepsilon < 1/2$, $0^{-1/2 + \varepsilon}$ is mathematically undefined.)
   For all $d \ge 1$ (including $d = 1$, where $P_1(x)/x = 1$ gives $1 - C \le 0$ for $C \ge 1$),
   Theorem 1.1 holds.
3. **Compiling Lean counterexample**: `Papers.arxiv_2511_04240.not_thm_random_at_zero` in
   `Papers/arxiv_2511_04240/MainTheorem.lean`.
4. **Amended Lean theorems**: `Papers.arxiv_2511_04240.exists_prob_irreducible_randShiftPoly_ge`,
   `Papers.arxiv_2511_04240.exists_prob_irreducible_divX_randPoly_ge`, and
   `Papers.arxiv_2511_04240.exists_prob_irreducible_randShiftPoly_succ_ge` in
   `Papers/arxiv_2511_04240/MainTheorem.lean`.

### 5. Missing Primitivity Guard in Lemma 3.5

1. **Source location**: `Fekete_Polynomial.tex`, Section 3,
   Lemma 3.5 (lines 614–618) and proof (lines 620–635).
2. **Mathematical explanation**: Lemma 3.5 asserts $M(P_1)^r \le M(P_2)$ for any
   nonzero $P_1, P_2 \in \mathbb{Z}[x]$ with $P_1 \mid P_2$, $P_2(x) = Q(x^r)$, and prime
   $r > (\deg P_1)^2$, omitting the hypothesis that $P_1$ is primitive (equivalently, the proof's
   product formula $M(P_1)^r = \prod_v \prod_\alpha \max(1, |\alpha|_v)^r$ misses the leading
   coefficient $|\mathrm{lc}(P_1)|$, which enters as $|\mathrm{lc}(P_1)|^r$ vs $|\mathrm{lc}(P_2)|$
   at finite places). Taking $P_1 = 2(x - 1)$, $Q = 2(x - 1)$, $P_2 = Q(x^2) = 2(x^2 - 1)$, and
   $r = 2 > 1^2$, every remaining hypothesis holds ($P_1 \mid P_2$ since $P_2 = (x + 1) P_1$),
   yet $M(P_2) = 2 < 4 = 2^2 = M(P_1)^2$. Assuming `P₁.IsPrimitive` forces $|\mathrm{lc}(P_1)|_p$
   to be absorbed without an uncompensated $r$-th power (and suffices for the paper's application
   in Lemma 3.2, where one passes to `P₁.primPart` in Lean).
3. **Compiling Lean counterexample**:
   `Polynomial.not_mahlerMeasure_pow_le_of_dvd_comp_pow_without_isPrimitive` in
   `PaperLib/NumberTheory/Transcendental/MahlerCompBound.lean`.
4. **Amended Lean theorem**: `Polynomial.mahlerMeasure_pow_le_of_dvd_comp_pow` in
   `PaperLib/NumberTheory/Transcendental/MahlerCompBound.lean` (adding
   `hP₁_prim : P₁.IsPrimitive`).

## Source & Attribution

- **Title**: *A random polynomial with multiplicative coefficients is almost surely irreducible*
- **Author(s)**: Péter P. Varjú, Max Wenqiang Xu
- **Source**: [https://arxiv.org/abs/2511.04240](https://arxiv.org/abs/2511.04240) (latest arXiv record: [`arXiv:2511.04240v2`](https://arxiv.org/abs/2511.04240v2), 2026-08-13); DOI: [10.1093/imrn/rnag178](https://doi.org/10.1093/imrn/rnag178)
- **Copyright**: Copyright © 2025–2026 Péter P. Varjú, Max Wenqiang Xu (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2511_04240.lean` and `Papers/arxiv_2511_04240/**/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Architectural Highlights

1. **Canonical Probability Spaces, Both Rademacher Models, and Fekete Uniform Sampling**:
   - Models `SampleSpace := ℕ → Bool` equipped with `multMeasure := Measure.infinitePi (fun _ ↦ bernoulliHalf)` (`Models.lean`), formalizing both the completely multiplicative model `multCoeff` and the squarefree-supported model `sqfreeMultCoeff`, unified via `IsRandomMultSeq`.
   - Models the Fekete polynomials `feketePoly d p` and `feketeShiftPoly d p` using Mathlib's `jacobiSym` and uniform prime sampling `uniformOn (primesInRange d N : Set ℕ)` (`FeketeDistribution.lean`, `MainTheorem.lean`), proving `feketeShiftPoly d p = randShiftPoly multCoeff (d - 1) (legendreSample p)` for primes `p > d`.
2. **Reusable Layer 3 Proofs of External Pillars under standard Lean axioms (`PaperLib/`)**:
   - `PaperLib.NumberTheory.ClassFieldHecke.PrimeIdealWindow`: proof under standard Lean axioms (assuming `NumberField.RiemannHypothesis K`) of Proposition 2.2 (`NumberField.exists_sum_primeIdealNormCount_dyadicWindow_le` and `Rat.exists_sum_log_prime_dyadicWindow_le`), using `TauCeti`'s Hecke–Tate explicit formula and trapezoidal contour weights.
   - `PaperLib.NumberTheory.LFunctions.GranvilleSoundararajan` & `PaperLib.NumberTheory.ClassFieldHecke.CyclotomicRiemannHypothesis`: proof (under standard Lean axioms) of Granville–Soundararajan Proposition 9.1 (Theorem 6.1) under `GeneralizedRiemannHypothesis` and derivation `DedekindRiemannHypothesis → GeneralizedRiemannHypothesis`.
   - `PaperLib.Probability.AntiConcentration.FiniteFieldRademacher`, `PaperLib.Algebra.Polynomial.LinearRecurrenceGcd`, and `PaperLib.NumberTheory.Transcendental.MahlerCompBound`: proofs (under standard Lean axioms) of finite-field Rademacher anti-concentration (Proposition 3.6, via Halász–Esseen / CharFun), Konyagin's linear-recurrence gcd lemma (Lemma 3.4), and Mahler measure lower bounds (Lemma 3.5).
3. **Complete Algebraic (under standard Lean axioms) & Analytic Infrastructure**:
   - `DiscriminantRoots.lean` proves Mahler's discriminant bound `natAbs_discr_le_mahlerMeasure`, Nakagawa/Dedekind divisibility `numberField_discr_dvd_polynomial_discr`, and the prime-ideal / modular-root correspondence (Lemma 2.3).
   - `DistinctFactors.lean` proves Proposition 2.1 (requiring `P.IsPrimitive` and relaxing `M > 1` to `1 ≤ M`), `MainTheorem.lean` proves Theorem 1.1 for all `d ≥ 1` and Corollary 1.3 for all `f(d) > 2^{2\pi(d)} d^4`, and all main results carry joint intended-domain non-vacuity witnesses.

## Source-to-Lean Correspondence

| Paper Item (`Fekete_Polynomial.tex`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Rademacher models $X_n$ & $P_d(x)$ (lines 148–161) | `Models.lean` | `Papers.arxiv_2511_04240.SampleSpace`, `Papers.arxiv_2511_04240.multMeasure`, `Papers.arxiv_2511_04240.multCoeff`, `Papers.arxiv_2511_04240.sqfreeMultCoeff`, `Papers.arxiv_2511_04240.IsRandomMultSeq`, `Papers.arxiv_2511_04240.randPoly` |
| Sec. 1 & 5, Theorem 1.1 (lines 167–172, 971–1029) | `MainTheorem.lean` | `Papers.arxiv_2511_04240.exists_prob_irreducible_randShiftPoly_ge`, `Papers.arxiv_2511_04240.exists_prob_irreducible_divX_randPoly_ge`, `Papers.arxiv_2511_04240.exists_prob_irreducible_randShiftPoly_succ_ge`, `Papers.arxiv_2511_04240.not_thm_random_at_zero`, `Papers.arxiv_2511_04240.thm_random_intended_domain_witness` |
| Sec. 1, Eq. (1.1) & Problem 1.2 (lines 193–204) | `FeketeDistribution.lean` | `Papers.arxiv_2511_04240.feketePoly`, `Papers.arxiv_2511_04240.feketeShiftPoly`, `Papers.arxiv_2511_04240.primesInRange`, `Papers.arxiv_2511_04240.primesInRange_nonempty`, `Papers.arxiv_2511_04240.feketeShiftPoly_eq_randShiftPoly` |
| Sec. 1 & 6, Corollary 1.3 (lines 220–230, 1050–1080) | `FeketeDistribution.lean`, `MainTheorem.lean` | `Papers.arxiv_2511_04240.exists_fekete_event_prob_le_multMeasure`, `Papers.arxiv_2511_04240.exists_prob_irreducible_feketeShiftPoly_uniform_ge`, `Papers.arxiv_2511_04240.exists_prob_irreducible_feketeShiftPoly_ge`, `Papers.arxiv_2511_04240.exists_prob_irreducible_divX_feketePoly_ge`, `Papers.arxiv_2511_04240.cr_pd_intended_domain_witness` |
| Sec. 2, Proposition 2.1 (lines 361–375, 415–459) | `DistinctFactors.lean` | `Papers.arxiv_2511_04240.exists_sum_rootsModCount_dyadicWindow_sub_card_distinctIrredFactors_le`, `Papers.arxiv_2511_04240.dedekindRH_sum_rootsModCount_dyadicWindow_sub_card_distinctIrredFactors_le`, `Papers.arxiv_2511_04240.not_pr_number_distinct_factors_without_isPrimitive`, `Papers.arxiv_2511_04240.distinctFactors_intended_domain_witness` |
| Sec. 2, Proposition 2.2 (lines 384–394) | `PaperLib/.../PrimeIdealWindow.lean` | `NumberField.primeIdealNormCount`, `NumberField.dyadicLogWindow`, `NumberField.exists_sum_primeIdealNormCount_dyadicWindow_le`, `Rat.exists_sum_log_prime_dyadicWindow_le` |
| Sec. 2, Lemma 2.3 & discriminant bounds (lines 399–426) | `DiscriminantRoots.lean` | `Papers.arxiv_2511_04240.rootsModCount`, `Papers.arxiv_2511_04240.doubleRootsModCount`, `Papers.arxiv_2511_04240.distinctIrredFactors`, `Papers.arxiv_2511_04240.squarefreeRadical`, `Papers.arxiv_2511_04240.exists_const_log_discr_le`, `Papers.arxiv_2511_04240.rootsModCount_eq_sum_natCard_heightOneSpectrum`, `Papers.arxiv_2511_04240.not_lm_A_B_without_not_dvd_leadingCoeff` |
| Sec. 3, Proposition 3.1 (lines 474–493, 714–764) | `Equidistribution.lean` | `Papers.arxiv_2511_04240.exists_prime_threshold_jet_boolCube_equidistribution`, `Papers.arxiv_2511_04240.exists_prime_threshold_jet_equidistribution`, `Papers.arxiv_2511_04240.exists_unexceptional_equidistribution_witness` |
| Sec. 3, Lemmas 3.2 & 3.3 (lines 510–588, 640–712) | `ExceptionalPoly.lean` | `Papers.arxiv_2511_04240.IsExceptionalPoly`, `Papers.arxiv_2511_04240.IsExceptionalResidue`, `Papers.arxiv_2511_04240.isRoot_of_derivPairRecurrence_zero_one`, `Papers.arxiv_2511_04240.derivPairRecurrence_eq_zero_of_doubleRoot`, `Papers.arxiv_2511_04240.exists_exceptionalResidue_of_small_derivPair_ap`, `Papers.arxiv_2511_04240.not_largeElement_without_not_dvd` |
| Sec. 3, Lemmas 3.4 & 3.5 (lines 602–635) | `PaperLib/.../LinearRecurrenceGcd.lean`, `PaperLib/.../MahlerCompBound.lean` | `Polynomial.Int.annihilatesSeq_gcd`, `Polynomial.annihilatesSeq_gcd`, `Polynomial.mahlerMeasure_pow_le_of_dvd_comp_pow`, `Polynomial.not_mahlerMeasure_pow_le_of_dvd_comp_pow_without_isPrimitive` |
| Sec. 3, Proposition 3.6 (lines 771–805) | `PaperLib/.../FiniteFieldRademacher.lean`, `NumberOfRoots.lean` | `Papers.arxiv_2511_04240.toReal_multMeasure_rademacherSum_zmod_pow_le` |
| Sec. 4, Proposition 4.1 (lines 811–830, 879–966) | `Models.lean`, `NumberOfRoots.lean` | `Papers.arxiv_2511_04240.randShiftPoly`, `Papers.arxiv_2511_04240.exists_expected_roots_and_doubleRoots_bound`, `Papers.arxiv_2511_04240.exists_expected_roots_and_doubleRoots_witness` |
| Sec. 4, Theorem 4.2 (lines 854–860) | `PaperLib/.../NarrowPrimeProgression.lean` | `Nat.tao_ziegler_shao_narrow_prime_ap` (`megatheorem`), `Nat.exists_disjoint_narrow_prime_ap_finset` |
| Sec. 4, Lemma 4.3 (lines 865–877) | `ExceptionalPoly.lean`, `NumberOfRoots.lean` | `Papers.arxiv_2511_04240.exists_card_exceptionalPolys_le`, `Papers.arxiv_2511_04240.exists_card_exceptionalResidues_le`, `Papers.arxiv_2511_04240.exists_card_isPowerExceptional_le` |
| Sec. 6, Theorem 6.1 (lines 1038–1048) | `PaperLib/.../GranvilleSoundararajan.lean` | `DirichletCharacter.exists_sum_log_prime_legendreSym_eq_le` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv-2511.04240/DiscriminantRoots.lean` | 1,327 |
| `Papers/arxiv-2511.04240/DistinctFactors.lean` | 867 |
| `Papers/arxiv-2511.04240/Equidistribution.lean` | 897 |
| `Papers/arxiv-2511.04240/ExceptionalPoly.lean` | 1,191 |
| `Papers/arxiv-2511.04240/FeketeDistribution.lean` | 652 |
| `Papers/arxiv-2511.04240/MainTheorem.lean` | 867 |
| `Papers/arxiv-2511.04240/Models.lean` | 1,126 |
| `Papers/arxiv-2511.04240/NumberOfRoots.lean` | 1,099 |
| `Papers/arxiv-2511.04240.lean` | 90 |
| **Total (9 `.lean` files)** | **8,116** |
