# Galois Groups of Apéry-like Series Modulo Primes (`arXiv:2510.23298v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, intermediate lemmas, propositions, and main
theorems of `arXiv:2510.23298v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2510_23298`.

## Formalization Notes

This document records minor statement discrepancies identified while formalizing
Xavier Caruso, Florian Fürnsinn, Daniel Vargas-Montoya, and Wadim Zudilin,
*"Galois Groups of Apéry-like Series Modulo Primes"* (`arXiv:2510.23298v1`,
DOI: `10.1017/S0004972725100932`, `apery.tex`).

Every discrepancy below is local and repairable: all counterexamples, non-vacuity witnesses,
amended statements, and downstream main results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2510_23298`.

---

### 1. Linear-Term Sign in the Domb Factorization (Theorem 3, `apery.tex:288` & Section 3.1, `apery.tex:500`)

* **Compiled source statement**:
  `apery.tex:249` defines the alternating Domb sequence
  $$\delta_n = (-1)^n \sum_{k=0}^n \binom{2k}{k}\binom{2n-2k}{n-k}\binom{n}{k}^2 = 1, -4, 28, -256, 2716, \dots$$
  with generating series $f_\delta(t) = \sum_{n \ge 0} \delta_n t^n$ satisfying
  $f_\delta(t_\delta) = (1 - 8x) h(x)^2$ under $t_\delta = \frac{x(1 + x)}{1 - 8x}$
  (`apery.tex:274, 500`). Theorem 3 (`apery.tex:288`) states that for
  $p \equiv 5 \pmod 6$, $A_{\delta, p}(t) = (64t^2 - 20t + 1) B_{\delta, p}(t)^2$ in
  $\mathbb{F}_p[t]$, and Section 3.1 (`apery.tex:500`) writes the quadratic
  generator of $\mathbb{F}_p(x)/\mathbb{F}_p(t_\delta)$ as $(64t_\delta^2 - 20t_\delta + 1)^{1/2}$.
* **Mathematical note**:
  Clearing denominators in $t_\delta = \frac{x(1 + x)}{1 - 8x}$ gives
  $x^2 + (8t_\delta + 1)x - t_\delta = 0$, whose discriminant is
  $$(8t_\delta + 1)^2 + 4t_\delta = 64t_\delta^2 + 20t_\delta + 1 = (2x + 8t_\delta + 1)^2.$$
  The sign $-20t$ corresponds instead to the unsigned Domb numbers $|\delta_n| = (-1)^n \delta_n$,
  i.e. $A_{\delta, p}(-t)$.
  - At $p = 5 \equiv 5 \pmod 6$, $20 \equiv -20 \equiv 0 \pmod 5$, so both signs coincide and
    $A_{\delta, 5}(t) = (64t^2 - 20t + 1) B(t)^2$ holds over $\mathbb{F}_5$.
  - At $p = 11 \equiv 5 \pmod 6$, $64 \cdot 3^2 - 20 \cdot 3 + 1 = 517 = 47 \cdot 11 \equiv 0
    \pmod{11}$ whereas $A_{\delta, 11}(3) \equiv 10 \not\equiv 0 \pmod{11}$, so
    $64t^2 - 20t + 1$ does not divide $A_{\delta, 11}(t)$ in $\mathbb{F}_{11}[t]$.
* **Lean formalization (`Papers/arxiv_2510_23298/Domb.lean`)**:
  - Non-vacuity witness at $p = 5$: `Papers.arxiv_2510_23298.dombPoly_five_eq_minus_disc_mul_sq`.
  - Counterexamples at $p = 11$: `Papers.arxiv_2510_23298.not_exists_dombPoly_eleven_eq_minus_disc_mul_sq`
    and `Papers.arxiv_2510_23298.not_forall_dombPoly_minus_disc`.
  - Repaired factorization for all primes $p \equiv 5 \pmod 6$:
    `Papers.arxiv_2510_23298.dombPoly_eq_disc_mul_sq`
    (`dombPoly p = (64 * X^2 + 20 * X + 1) * B^2`), unsigned form
    `Papers.arxiv_2510_23298.dombPoly_comp_neg_X_eq_minus_disc_mul_sq`
    (`(dombPoly p).comp (-X) = (64 * X^2 - 20 * X + 1) * C^2`), and full Theorem 3
    `Papers.arxiv_2510_23298.thm_domb` (whose $p \equiv 1 \pmod 6$ branch and both Galois-group
    conclusions hold verbatim).

---

### 2. Boundary Case $p = 3$ in Section 2 (`apery.tex:318, 321–324, 334–336, 422–440`)

* **Compiled source statement**:
  Section 2 (`apery.tex:318`) fixes an "odd prime number $p$" and sets
  $t = \frac{x(1 - 8x)}{1 + x}$, then states Lemma 5 (`apery.tex:321–324`),
  Lemma 6 (`apery.tex:334–336`), Proposition 8 (`apery.tex:408–410`), Lemma 9
  (`apery.tex:422–424`), and Proposition 10 (`apery.tex:431–440`) under that standing assumption.
* **Mathematical note**:
  At the odd prime $p = 3$, one has $1 - 8x = 1 + x$ in $\mathbb{F}_3[x]$, so:
  - $t = \frac{x(1 - 8x)}{1 + x} = x$ in $\mathbb{F}_3(x)$, giving $[\mathbb{F}_3(x): \mathbb{F}_3(t)]
    = 1 \ne 2$ (Lemma 5).
  - $H_3(x) = x^2 + 2x + 1 = (x + 1)^2$, which is a square in $\mathbb{F}_3[x]$ (Lemma 6).
  - $9 = 0$ in $\mathbb{F}_3$, so $\pm \frac{8}{9}$ is undefined (Lemma 9), and although
    $3 \equiv 3 \pmod 4$, $\mathbb{F}_3(x, h^2) = \mathbb{F}_3(x) = \mathbb{F}_3(t)$ has Galois
    group of order $1 \ne 3 - 1 = 2$ over $\mathbb{F}_3(t)$ (Proposition 10).
  Note that Proposition 8 (`𝔽_p(x, h^2) / 𝔽_p(t)` is abelian Galois) still holds at $p = 3$
  (trivially, of degree $1$), and Theorems 1 and 2 already
  exclude $p = 2, 3$ via the congruence classes modulo $24$.
* **Lean formalization (`Papers/arxiv_2510_23298/Franel.lean` & `Papers/arxiv_2510_23298/Apery.lean`)**:
  - Counterexamples at $p = 3$:
    `Papers.arxiv_2510_23298.not_isQuadraticExtension_aperyFt_three`,
    `Papers.arxiv_2510_23298.not_forall_odd_prime_apery_isQuadraticExtension`,
    `Papers.arxiv_2510_23298.exists_HPoly_eq_pow_at_three`,
    `Papers.arxiv_2510_23298.not_forall_odd_prime_HPoly_not_pow`, and
    `Papers.arxiv_2510_23298.not_apery_gal_card_at_three`.
  - Non-vacuity witnesses:
    `Papers.arxiv_2510_23298.apery_isQuadraticExtension_five` and
    `Papers.arxiv_2510_23298.apery_gal_seven_nonvacuous`.
  - Amended theorems for $p \ne 2, 3$ (and Proposition 8 for all $p \ne 2$):
    `Papers.arxiv_2510_23298.apery_isQuadraticExtension`,
    `Papers.arxiv_2510_23298.aperySigma_X`,
    `Papers.arxiv_2510_23298.HPoly_not_eq_pow`,
    `Papers.arxiv_2510_23298.apery_franelSqField_isAbelianGalois`,
    `Papers.arxiv_2510_23298.apery_liftInvolution_sq_eq_one_iff`,
    `Papers.arxiv_2510_23298.apery_exists_involution_notMem_range_iff`,
    `Papers.arxiv_2510_23298.apery_gal_of_mod_four_eq_three`,
    `Papers.arxiv_2510_23298.apery_gal_of_mod_twentyFour_eq_thirteen_or_seventeen`, and
    `Papers.arxiv_2510_23298.apery_gal_of_mod_twentyFour_eq_one_or_five`.

---

### 3. Generalized Apéry Numbers at $r = 0$ (`apery.tex:490`)

* **Compiled source statement**:
  Section 3 (`apery.tex:490`) states that the generalized Apéry numbers
  $a_n(r, s) = \sum_{k=0}^n \binom{n}{k}^r \binom{n+k}{n}^s$ are $p$-Lucas for all primes $p$, and
  in the next sentence considers $(r, s) \in \{(0, 0), (1, 0), (0, 1), (1, 1), (2, 0)\}$.
* **Mathematical note**:
  For $r = 0$, the factor $\binom{n}{k}^r = 1$ no longer restricts $k \bmod p$: in particular
  $a_n(0, 0) = n + 1$, giving $a_p(0, 0) = p + 1 \equiv 1 \not\equiv 2 = a_1(0, 0) a_0(0, 0)
  \pmod p$, and $a_3(0, 1) = 35 \equiv 2 \not\equiv 0 = a_1(0, 1) a_0(0, 1) \pmod 3$. For all
  $r \ge 1$ and $s \ge 0$, $a_n(r, s)$ is indeed $p$-Lucas for every prime $p$.
* **Lean formalization (`Papers/arxiv_2510_23298/Sequences.lean`)**:
  - Counterexamples at $r = 0$:
    `Papers.arxiv_2510_23298.not_genAperyCoeff_zero_zero_isPLucas` and
    `Papers.arxiv_2510_23298.not_genAperyCoeff_zero_one_isPLucas_three`.
  - Repaired $p$-Lucas theorem for $1 \le r$:
    `Papers.arxiv_2510_23298.genAperyCoeff_isPLucas` and
    `Papers.arxiv_2510_23298.genAperySeries_eq_poly_mul_pow`.

---

### 4. Typographical Congruence Modulus for $-1$ in Section 3.2 (`apery.tex:531`)

* **Compiled source statement**:
  In the proof sketch of Section 3.2 (`apery.tex:531`), the prose states that "$-1$ is a square if
  and only if $p \equiv 1, 3 \pmod 5$" before writing the correct modulo-$8$ Galois classification.
* **Mathematical note**:
  This is a typographical slip for $p \equiv 1 \pmod 4$ (as correctly stated earlier on
  `apery.tex:443`); the displayed Galois-group table (`apery.tex:532–538`) and Theorem 4
  (`apery.tex:292–303`) use $p \equiv 1 \pmod 4$ and hold without change for all
  odd primes $p$. (Similarly, in the proof of Lemma 7 on `apery.tex:403`, the intermediate display
  for $p \equiv 5 \pmod 6$ prints $\binom{p-1}{(p-1)/3}$ in place of $\binom{p-1}{(2p-1)/3} =
  \binom{p-1}{(p-2)/3} \equiv -1 \pmod p$, while its stated value $-1 \pmod p$ is unaffected.)
* **Lean formalization (`Papers/arxiv_2510_23298/QuadraticResidues.lean`)**:
  - Counterexamples at $p = 3, 5, 11$:
    `Papers.arxiv_2510_23298.not_isSquare_neg_one_iff_mod_five_at_three`,
    `Papers.arxiv_2510_23298.not_isSquare_neg_one_iff_mod_five_at_five`,
    `Papers.arxiv_2510_23298.not_isSquare_neg_one_iff_mod_five_at_eleven`, and
    `Papers.arxiv_2510_23298.not_forall_isSquare_neg_one_iff_mod_five`.
  - Amended criterion: `Papers.arxiv_2510_23298.isSquare_neg_one_iff` and
    `Papers.arxiv_2510_23298.eval_one_g27Poly_of_mod_six_eq_five`.

## Source & Attribution

* **Title**: *Galois Groups of Apéry-like Series Modulo Primes*
* **Authors**: Xavier Caruso, Florian Fürnsinn, Daniel Vargas-Montoya, and Wadim Zudilin
* **Copyright**: Copyright © 2025 Xavier Caruso, Florian Fürnsinn, Daniel Vargas-Montoya, and
  Wadim Zudilin (retained under CC BY 4.0 Section 3(a)(1)(A))
* **Source**: `arXiv:2510.23298v1` — <https://arxiv.org/abs/2510.23298>, DOI:
  <https://doi.org/10.1017/S0004972725100932> (Bulletin of the Australian Mathematical Society /
  Cambridge University Press)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, Section
  3(a)) — canonical summary <https://creativecommons.org/licenses/by/4.0/>, full legal code
  <https://creativecommons.org/licenses/by/4.0/legalcode>
* **Disclaimer of Warranties**: The original work is provided "as-is" without representations or
  warranties of any kind, as set forth in Section 5 of CC BY 4.0
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modifications / Adaptation Notice**: Pursuant to CC BY 4.0 Section 3(a)(1)(B), the Lean 4
  modules in `Papers/arxiv_2510_23298/` (together with `README.md`) constitute an AI-generated
  formalization adapted from `arXiv:2510.23298v1` by
  translating its mathematical definitions, statements, and proofs into Lean 4. No endorsement by,
  or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

* **Sections 1, 2, 3.1, and 3.2**: Every numbered theorem, proposition, and lemma in `apery.tex`
  — Theorems 1–4, Lemmas 5–7 and 9 (including the non-power property of $H_p$), Propositions 8
  and 10, and the Domb and Almkvist–Zudilin Galois towers (Sections 3.1 and 3.2) — is formalized
  on canonical `Polynomial`, `PowerSeries`, `LaurentSeries`, `RatFunc`, `IntermediateField`, and
  Galois-group (`≃ₐ`) carriers.
* **Section 3.3**: Section 3.3 presents empirical computer-algebra tables
  (Tables 1 and 2) of observed polynomial factorizations for additional Zagier sporadic and modular
  sequences without stated theorems or proofs (`apery.tex:549–743`, explicitly left to the reader on
  `apery.tex:614, 617`).
* **Statement Discrepancies (`## Formalization Notes`)**: Four local statement discrepancies in `apery.tex`
  (notably `+20t` vs `-20t` in the alternating Domb discriminant factor of Theorem 3, refuted at
  $p = 11$ and non-vacuous at $p = 5$, and the $p = 3$ boundary case in Section 2) are accompanied
  by explicit counterexample theorems, non-vacuity witnesses, and sharp amended theorems; see
  `## Formalization Notes`.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2510_23298/Sequences.lean` | Franel, Apéry, alternating Domb, Almkvist–Zudilin, and generalized Apéry sequences, power series over `ℤ` and `ZMod p`, truncations `HPoly`, `aperyPoly`, `dombPoly`, `azPoly`, and direct $p$-Lucas congruences. |
| `Papers/arxiv_2510_23298/Recurrences.lean` | Creative-telescoping proofs of the exact integer three-term recurrences for the Franel, Apéry, Domb, and Almkvist–Zudilin numbers. |
| `Papers/arxiv_2510_23298/QuadraticResidues.lean` | Unique index-$2$ subgroup `squaresSubgroup p` of `(ZMod p)ˣ`, quadratic-residue congruences modulo $4, 6, 8, 12, 24$, and Chu–Vandermonde evaluation of `g27Poly p` at $1$. |
| `Papers/arxiv_2510_23298/KummerRatio.lean` | Kummer ratio character `kummerRatioHom` into `(ZMod p)ˣ`, degree dichotomy, and squarefree-discriminant factorization descent in `RatFunc K`. |
| `Papers/arxiv_2510_23298/KummerTower.lean` | Prolongations `liftInvolution`, involution criterion, and abelian Galois classification of two-step Kummer towers `Ft ≤ Fx ≤ M`. |
| `Papers/arxiv_2510_23298/Franel.lean` | Picard–Fuchs differential equation for the Franel series and non-power theorem `HPoly_not_eq_pow` for $p \ge 5$ (plus the $p = 3$ counterexample $H_3(x) = (x + 1)^2$). |
| `Papers/arxiv_2510_23298/FranelSymmetries.lean` | Hypergeometric identity $(1 - 2x) h(x) = g(27x^2 / (1 - 2x)^3)$, evaluation $H_p(-1) = \pm 1$, palindromic AZ symmetry, and homogenized Apéry Möbius symmetry. |
| `Papers/arxiv_2510_23298/SeriesRelations.lean` | Third-order Euler differential equations and formal substitution identities $f_\alpha(t) = (1 + x) h(x)^2$, $f_\delta(t_\delta) = (1 - 8x) h(x)^2$, and $f_\xi(t_\xi) = (1 + x)(1 - 8x) h(x)^2$. |
| `Papers/arxiv_2510_23298/LaurentBridge.lean` | Canonical Laurent-series realization `(ZMod p)⸨X⸩` over `RatFunc (ZMod p)`, `franelSqField p`, Laurent substitution homomorphism, and intrinsic Kummer classification. |
| `Papers/arxiv_2510_23298/Apery.lean` | Section 2 tower over `aperyFt p`, $p = 3$ boundary counterexamples, and Theorems 1 and 2 (`thm_apery`, `thm_Ap`). |
| `Papers/arxiv_2510_23298/AlmkvistZudilin.lean` | Section 3.2 tower over `azFt p` and Theorem 4 (`thm_az`) for all odd primes $p$. |
| `Papers/arxiv_2510_23298/Domb.lean` | Section 3.1 tower over `dombFt p`, $p = 11$ counterexample and $p = 5$ witness for `-20t`, and amended Theorem 3 (`thm_domb`). |

## Source-to-Lean Correspondence

| Paper Item (`apery.tex`) | Lean Declarations (`namespace Papers.arxiv_2510_23298`) |
|:--- |:--- |
| Theorem 1 (L217–226) | `thm_apery`, `apery_kummerRange_eq_squaresSubgroup`, `apery_kummerRange_eq_top` |
| Theorem 2 (L232–239) | `thm_Ap`, `aperyPoly_eq_sq`, `aperyPoly_eq_disc_mul_sq` |
| Theorem 3 (L279–290) | `thm_domb`, `dombPoly_eq_sq`, `dombPoly_eq_disc_mul_sq`, `dombPoly_comp_neg_X_eq_minus_disc_mul_sq`, `domb_kummerRange_eq_squaresSubgroup`, `domb_kummerRange_eq_top`, `not_exists_dombPoly_eleven_eq_minus_disc_mul_sq`, `dombPoly_five_eq_minus_disc_mul_sq` |
| Theorem 4 (L292–303) | `thm_az`, `azPoly_eq_sq`, `azPoly_eq_disc_mul_sq`, `az_kummerRange_eq_squaresSubgroup`, `az_kummerRange_eq_top` |
| Lemma 5 (L321–324) | `apery_isQuadraticExtension`, `aperySqrtGen_sq`, `adjoin_aperySqrtGen_eq_top`, `aperySigma_X`, `not_isQuadraticExtension_aperyFt_three` |
| Lemma 6 (non-power of $H_p$, L334–336) | `HPoly_not_eq_pow`, `HPoly_ratFunc_not_eq_pow`, `exists_HPoly_eq_pow_at_three` |
| Lemma 7 (L370–376) | `HPoly_ratFunc_eq_aperySigma_of_mod_six_eq_one`, `HPoly_ratFunc_eq_neg_aperySigma_of_mod_six_eq_five`, `HPoly_eq_eval_neg_one_mul_aperyMobiusPoly` |
| Proposition 8 (abelian Galois, L408–410) | `apery_franelSqField_isAbelianGalois` |
| Lemma 9 (L422–424) | `apery_liftInvolution_sq_eq_one_iff`, `apery_exists_involution_notMem_range_iff` |
| Proposition 10 (L431–440) | `apery_gal_of_mod_four_eq_three`, `apery_gal_of_mod_twentyFour_eq_thirteen_or_seventeen`, `apery_gal_of_mod_twentyFour_eq_one_or_five`, `not_apery_gal_card_at_three` |
| Section 3 (`p`-Lucas for $a_n(r,s)$, L490) | `genAperyCoeff_isPLucas`, `not_genAperyCoeff_zero_zero_isPLucas`, `not_genAperyCoeff_zero_one_isPLucas_three` |
| Section 3.1 (L497–526) | `domb_isQuadraticExtension`, `dombSigma_X`, `HPoly_ratFunc_eq_dombSigma_of_mod_six_eq_one`, `HPoly_ratFunc_eq_neg_dombSigma_of_mod_six_eq_five`, `domb_gal_of_mod_twelve_eq_seven_or_eleven`, `domb_gal_of_mod_twelve_eq_five`, `domb_gal_of_mod_twelve_eq_one` |
| Section 3.2 (L528–547) | `az_isQuadraticExtension`, `azSigma_X`, `HPoly_ratFunc_eq_azSigma_mul_pow`, `az_gal_of_mod_eight_eq_three_or_seven`, `az_gal_of_mod_eight_eq_five`, `az_gal_of_mod_eight_eq_one` |
