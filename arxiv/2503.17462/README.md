# Formalization of *Asymptotic Analysis of Central Binomiacci Numbers* (`arXiv:2503.17462v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the definitions, generating functions, contour
and residue calculations, singularity transfer theorem, and asymptotic estimates in Hebert
Pérez-Rosés, *"Asymptotic Analysis of Central Binomiacci Numbers"*, `arXiv:2503.17462v1` (2025).
All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero external megatheorems or conditional hypotheses.

## Formalization Notes

The following minor typographical discrepancies in the compiled source `Binomiacci1A.tex` of
`arXiv:2503.17462v1` were identified and verified during formalization:

1. **Missing exponent $k$ in Lemma 2.1, equation (2) (`Binomiacci1A.tex:217`)**:
   For $k \ge 2$, equation (2) prints the univariate row generating function $A_k(z) =
   \sum_{n \ge 0} \mathcal{B}_{k,n} z^n$ as
   \[
     \frac{1}{(1 - z)(1 - z - z^2)} + \sum_{i=0}^{k-2} \frac{\mathcal{F}_i}{(1 - z)^{k - 1 - i}},
   \]
   omitting the exponent $k$ on $(1 - z)$ in the first denominator. As used in the paper's own proof
   at equation (4) (`Binomiacci1A.tex:249`), iterating the recurrence
   $A_{j+1}(z) = \frac{A_j(z)}{1 - z} + \frac{\mathcal{F}_{j-1}}{1 - z}$ from $A_0(z) =
   \frac{1}{1 - z - z^2}$ produces $(1 - z)^k$ in the first denominator:
   \[
     A_k(z) = \frac{1}{(1 - z)^k (1 - z - z^2)}
       + \sum_{i=0}^{k-2} \frac{\mathcal{F}_i}{(1 - z)^{k - 1 - i}} \qquad (k \ge 2).
   \]
   - **Counterexamples**: At $k = 2$, the linear coefficient $[z^1] A_2(z) = \mathcal{B}_{2,1} = 4$,
     whereas $\frac{1}{(1 - z)(1 - z - z^2)} + \frac{1}{1 - z}$ has linear coefficient $2 + 1 = 3$
     (`Papers.arxiv_2503_17462.rowGenSeries_two_ne_paper_eq_genfun1`); analytically at $z = 1/4$
     (inside $\lvert z \rvert < (\sqrt{5} - 1)/2$), $A_2(1/4) = 388/99 \neq 108/33 = 36/11 = 324/99$
     (`Papers.arxiv_2503_17462.tsum_binomiacci_two_at_quarter_ne_paper_rhs`).
   - **Amended theorems**: `Papers.arxiv_2503_17462.rowGenSeries_eq_repaired_closedForm` (formal
     power series) and `Papers.arxiv_2503_17462.hasSum_binomiacci_mul_pow` (complex analytic).
     Because the proof of equation (3) already uses $(1 - z)^k$, the bivariate generating function
     $G(z, w)$ and all subsequent results are unaffected.

2. **Minor typographical discrepancies in Table 1 and an intermediate proof display (no theorem
   statements affected)**:
   - **Table 1 (`Binomiacci1A.tex:161`)**: the boundary value
     $\mathcal{B}_{0,8} = \mathcal{F}_8 = F_9$ is printed as `44` instead of `34`
     (`Papers.arxiv_2503_17462.binomiacci_diagonal_table_values`), shifting the $n = 8$ column of
     Table 1 by $+10$ for $0 \le k \le 4$; Table 3 has the exact value
     $\mathcal{B}_{8,8} = 25040$.
   - **Intermediate display for $C(z, w)$ in the proof of Lemma 2.1 (`Binomiacci1A.tex:267-274`)**:
     the convolution display writes $(1 - z - z^2)(1 - w - w^2)(1 - z - w)$ in the denominator of
     $C(z, w)$ in place of $(1 - w - w^2)(1 - z - w)$. At $z = w = 1/4$, the actual series for
     $C(1/4, 1/4)$ sums to $2/11$, whereas the printed display evaluates to $32/121$
     (`Papers.arxiv_2503_17462.bivar_second_summand_at_quarter_ne_extra_factor`). Equation (3)
     itself is exact (`Papers.arxiv_2503_17462.bivarGenSeries_mul_denom`,
     `Papers.arxiv_2503_17462.hasSum_bivar_binomiacci`).

## Source & Attribution

- **Title**: *Asymptotic Analysis of Central Binomiacci Numbers*
- **Author(s)**: Hebert Pérez-Rosés
- **Copyright**: Copyright © 2025 Hebert Pérez-Rosés (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.17462 (`arXiv:2503.17462v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, theorem, and corollary in the compiled source
(`Binomiacci1A.tex`, Sections 1–3) is formalized under **standard Lean axioms**:

1. **Section 1 (`Basic.lean`)**: Defines the shifted Fibonacci sequence $\mathcal{F}_j = F_{j+1}$
   (`fibSeq`) and the bivariate Binomiacci sequence $\mathcal{B}_{k,n}$ (`binomiacci`, OEIS A074829)
   via recurrence `(1)`, proves symmetry, positivity, exponential bounds
   $\mathcal{B}_{k,n} \le 2^{k+n}$ and $\mathcal{B}_{n,n} \le 4^n$, and checks the exact values of
   $\mathcal{B}_{n,n}$ for $0 \le n \le 15$ (Tables 1–3).
2. **Section 2, Lemma 2.1 (`RowGeneratingFunctions.lean`, `GeneratingFunctions.lean`)**:
   Establishes both formal power series identities (`PowerSeries R` and `MvPowerSeries (Fin 2) R`)
   and complex analytic `HasSum` evaluations for the univariate row generating functions $A_k(z)$
   (with the repaired $(1 - z)^k$ denominator for $k \ge 2$; see `## Formalization Notes`) and the bivariate
   generating function
   \[
     G(z, w) = \frac{1 - z - w + zw - z^2 w^2}{(1 - z - z^2)(1 - w - w^2)(1 - z - w)}
   \]
   on its maximal open Reinhardt domain $\lvert z \rvert < (\sqrt{5} - 1)/2$,
   $\lvert w \rvert < (\sqrt{5} - 1)/2$, $\lvert z \rvert + \lvert w \rvert < 1$.
3. **Section 2, Theorem 2.2 (`DiagonalGeneratingFunction.lean`)**: Formalizes Stanley's analytic
   diagonal method via Cauchy contour integration of $z^{-1} G(z, s/z)$ on $\lvert z \rvert = 1/3$
   for $0 < \lvert s \rvert < 1/12$, evaluates the residues at the three enclosed simple poles
   $z_1(s) = \frac{1}{2}(1 - \sqrt{1 - 4s})$ and $z_{2,3}(s) = \frac{1}{2}(1 \pm \sqrt{5}) s$,
   analyzes the removable singularity at $s = \sqrt{5} - 2$, and extends the closed form
   \[
     C(s) = \sum_{n=0}^\infty \mathcal{B}_{n,n} s^n
     = \frac{(s - 1)(\sqrt{1 - 4s} - s)}{(s^2 + 4s - 1)\sqrt{1 - 4s}}
     = \frac{1 - s}{\sqrt{1 - 4s}\,(\sqrt{1 - 4s} + s)}
   \]
   to the full open disc $\lvert s \rvert < 1/4$ by analytic continuation.
4. **Section 3, Theorem 3.1 & Corollary 3.2 (`Asymptotics.lean` and
   `PaperLib/Combinatorics/Analytic/DarbouxTransfer.lean`)**: Proves Darboux's multi-singularity
   algebraic transfer theorem (cited in the paper from Lueker 1980, Theorem 3) from first principles
   under standard Lean axioms, verifies the algebraic branch-point decomposition of $C(s)$ at
   $\alpha = 1/4$ with $\omega = 1/2$ and $g(1/4) = 3$, and deduces the central Binomiacci
   asymptotic formula
   \[
     \mathcal{B}_{n,n} = \frac{3 \cdot 4^n}{\sqrt{\pi n}} + o\!\left(\frac{4^n}{\sqrt{n}}\right)
     \qquad (n \to \infty).
   \]

The floating-point decimal approximations in Table 3 (`Binomiacci1A.tex:398-424`) are illustrative
numerical comparisons; the exact integer values $\mathcal{B}_{n,n}$ ($0 \le n \le 15$) and the
limiting ratio $\to 1$ are proved formally.

## Module Map

- `Papers/arxiv_2503_17462.lean`: Top-level public export module.
- `Papers/arxiv_2503_17462/Basic.lean`: Shifted Fibonacci numbers, Binomiacci recurrence, symmetry,
  growth bounds, and exact table evaluations.
- `Papers/arxiv_2503_17462/RowGeneratingFunctions.lean`: Univariate row generating functions
  $A_k(z)$ (Lemma 2.1, part 1) and counterexamples for the missing exponent in equation (2).
- `Papers/arxiv_2503_17462/GeneratingFunctions.lean`: Bivariate generating function $G(z, w)$
  (Lemma 2.1, part 2) as formal `MvPowerSeries` and convergent complex double series on its maximal
  open Reinhardt domain.
- `Papers/arxiv_2503_17462/DiagonalGeneratingFunction.lean`: Cauchy contour integral, three-pole
  residue evaluation, removable singularity at $\sqrt{5} - 2$, and diagonal generating function
  $C(s)$ on $\lvert s \rvert < 1/4$ (Theorem 2.2).
- `Papers/arxiv_2503_17462/Asymptotics.lean`: Algebraic singularity predicate, Theorem 3.1,
  singular expansion of $C(s)$ at $s = 1/4$, and Corollary 3.2 ($\mathcal{B}_{n,n}$ asymptotics).
- `PaperLib/Combinatorics/Analytic/DarbouxTransfer.lean`: Reusable multi-singularity Darboux
  algebraic transfer theorem under standard Lean axioms.
