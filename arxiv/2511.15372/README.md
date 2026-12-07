# Formalization of `arXiv:2511.15372v1` (*A note on short minimal codes from subgeometries*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A note on short minimal codes from subgeometries*
- **Author(s)**: Sam Adriaensen, Peter Sziklai, Zsuzsa Weiner
- **Copyright**: Copyright © 2025 Sam Adriaensen, Peter Sziklai, Zsuzsa Weiner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.15372 (`arXiv:2511.15372v1`, submitted 2025-11-19); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the results of Adriaensen, Sziklai, and Weiner (`arXiv:2511.15372v1`) in Lean 4 on top of `Mathlib`, `TauCeti`, and `PaperLib`:

- **Axiom scope (standard Lean axioms)**: All definitions, intermediate lemmas, propositions, and main theorems proved in `arXiv:2511.15372v1` — including the two-subgeometry construction in $\mathrm{PG}(2, q^2)$, the coset-subgeometry partition of $\mathrm{PG}(k - 1, q^{k-1})$, the $R$-independence characterization (`Lm:Independent`), the non-blocking reduction (`Prop:Not blocking`), setwise $\mathrm{PGL}$ stabilizer transitivity (`Lm:Stabiliser`), weight-$1$ secant and tangent line counts (`Lm:Weight 1`), the small minimal blocking set property of $B(4, q)$ for $q \ge 7$, the non-blocking proposition for $B(4, q)$ when $q = 7$ or $q > 9$ is odd, the existence of three $\mathbb{F}_q$-subgeometries in $\mathrm{PG}(3, q^3)$ forming a strong blocking set of size $3(q^2+1)(q+1)$, and the resulting $[3(q^2+1)(q+1), 4]_{q^3}$ minimal linear code — as well as the cited external theorems used in their proofs (`[ABN22]`/`[TQLZ21]` on minimal codes and Szőnyi 1997 `Res:Essential`, `Res:Mod`, `res:interval`) are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). The prior theorem `Res:BCMP` (Bartoli, Cossidente, Marino, and Pavese, 2022, Theorem 2.26, covering all prime powers $q$) is cited in Section 1 as motivating background for the paper's alternative proof when $q = 7$ or $q > 9$ is odd and is not used in any proof of `arXiv:2511.15372v1`.

## Module Structure

- [`Papers/arxiv_2511_15372.lean`](Papers/arxiv_2511_15372/): Top-level umbrella re-exporting all modules below.
- [`Papers/arxiv_2511_15372/Defs.lean`](Papers/arxiv_2511_15372/Defs.lean): The subfield product $R = \mathbb{F}_{q^{k-1}} \cdot \mathbb{F}_{q^k}$, multiplicative subgroup $R^*$, $R$-independence, coset subgeometry point sets, $B(k, q)$, point coordinate weights, and secant lines.
- [`Papers/arxiv_2511_15372/Subgeometries.lean`](Papers/arxiv_2511_15372/Subgeometries.lean): Two disjoint subgeometries in $\mathrm{PG}(2, q^2)$, subgeometry structure and cardinality of $\alpha R^*$, cardinalities of $R^*$ and $B(k, q)$, Lemma `Lm:Independent` (both directions), and Proposition `Prop:Not blocking`.
- [`Papers/arxiv_2511_15372/ProductSubfield.lean`](Papers/arxiv_2511_15372/ProductSubfield.lean): Setwise stabilizer transitivity in $\mathrm{PGL}(k - 1, L)$ (`Lm:Stabiliser`) and secant/tangent line structure at weight-$1$ points (`Lm:Weight 1`).
- [`Papers/arxiv_2511_15372/PlanarReduction.lean`](Papers/arxiv_2511_15372/PlanarReduction.lean): Cited planar blocking-set results (`Res:Essential`, `Res:Mod`, `res:interval`), Baer subplane counterexample for the unguarded radical bound, small minimal blocking set property of $B(4, q)$ for $q \ge 7$, and non-blocking proposition for $q = 7$ or $q > 9$ odd.
- [`Papers/arxiv_2511_15372/Main.lean`](Papers/arxiv_2511_15372/Main.lean): Main Corollary for three $\mathbb{F}_q$-subgeometries in $\mathrm{PG}(3, q^3)$ (both intrinsic to `ℙ E V` / `ℙ E (Fin 4 → E)` for `[E : F] = 3` and in coset-subgeometry form over `L`), minimal $[3(q^2+1)(q+1), 4]_{q^3}$ linear codes, concrete $q = 7$ witness, and coset-subgeometry partition of $\mathrm{PG}(k - 1, q^{k-1})$.
- [Formalization Notes](#formalization-notes): Formalization notes and statement discrepancies in cited planar blocking set bounds.

## Reusable `PaperLib` Modules

- `PaperLib.LinearAlgebra.LinearSet.PlanarBlockingSet`: Essential points, minimal and small planar blocking sets, Brouwer–Schrijver affine blocking set lower bound, and Szőnyi (1997, §3) uniqueness of minimal blocking sets of size $\le 2q$.
- `PaperLib.LinearAlgebra.LinearSet.AffineRedeiPolynomial`: Bivariate Rédei polynomials for affine blocking sets over finite fields, polynomial division decomposition, coprimality under minimality, and inductive Hasse–Schmidt derivative vanishing.
- `PaperLib.LinearAlgebra.LinearSet.SmallBlockingModulo`: Szőnyi (1997, Corollary 4.8) $1 \pmod p$ line-intersection congruence, Szőnyi (1997, Theorem 5.6) size interval bounds for small minimal planar blocking sets, and Baer subplane $\mathrm{PG}(2, 2) \subset \mathrm{PG}(2, 4)$ sharpness witness.

## Formalization Notes

This document records statement discrepancies identified between the informal preprint `main.tex` (`arXiv:2511.15372v1`, *"A note on short minimal codes from subgeometries"* by Sam Adriaensen, Peter Sziklai, and Zsuzsa Weiner) and the formal Lean 4 statements.

### 1. Omitted Discriminant Condition ($p^e \ge 4$) in the Radical Upper Bound of Result `res:interval` (`main.tex:366–376`)

- **Compiled source reference**: `main.tex` (`arXiv:2511.15372v1`), Result `res:interval` (lines 366–376, citing T. Szőnyi, *"Blocking sets in Desarguesian affine and projective planes"*, *Finite Fields Appl.* 3(3):187–202, 1997, Theorem 5.6).
- **Source statement**: For a minimal non-trivial blocking set $B$ in $\mathrm{PG}(2, q)$ ($q = p^n$) with $|B| < \frac{3}{2}(q + 1)$, Result `res:interval` states that there exists an integer $e \ge 1$ such that
  $$q + 1 + \frac{q}{p^e + 2} \le |B| \le \frac{q p^e + 1 - \sqrt{(q p^e + 1)^2 - 4 q^2 p^e}}{2}.$$
- **Discrepancy**: The quadratic inequality obtained from line-multiplicity double-counting is
  $$|B|^2 - (q p^e + 1)|B| + q^2 p^e > 0,$$
  whose discriminant $\Delta = (q p^e + 1)^2 - 4 q^2 p^e = q^2 p^e (p^e - 4) + 2 q p^e + 1$ is nonnegative for all $q \ge 1$ when $p^e \ge 4$, whereas for $q \ge p^e$ it is strictly negative when $p^e \in \{2, 3\}$ (specifically, $\Delta = -4q^2 + 4q + 1 \le -7 < 0$ for all $q \ge 2$ when $p^e = 2$, and $\Delta = -3q^2 + 6q + 1 \le -8 < 0$ for all $q \ge 3$ when $p^e = 3$). In particular, whenever $p^e = 2$ (and $q \ge 2$), $\Delta < 0$ leaves the classical real radical undefined over $\mathbb{R}$, and even under Lean's totalized real square root ($\sqrt{x} = 0$ for $x \le 0$) the upper bound becomes $|B| \le q + \frac{1}{2}$, contradicting nontriviality $|B| > q + 1$.
- **Concrete counterexample**: Let $q = 4$ ($p = 2, n = 2$) and let $B \subset \mathrm{PG}(2, 4)$ be a Baer subplane $\mathrm{PG}(2, 2)$ (`Papers.arxiv_2511_15372.baer_subplane_four_counterexample_radical` in `Papers/arxiv_2511_15372/PlanarReduction.lean`, wrapping `Projectivization.exists_baer_subplane_four_counterexample_radical` in `PaperLib.LinearAlgebra.LinearSet.SmallBlockingModulo`). Here $|B| = 7$ satisfies $5 < 7 < \frac{3}{2}(4 + 1) = 7.5$, and $B$ is a minimal non-trivial blocking set in $\mathrm{PG}(2, 4)$ (every line of $\mathrm{PG}(2, 4)$ meets $B$ in $1$ or $3$ points).
  - For $e = 1$ ($p^e = 2$), the discriminant is $(4 \cdot 2 + 1)^2 - 4 \cdot 16 \cdot 2 = 81 - 128 = -47 < 0$, while the quadratic inequality $7^2 - 9 \cdot 7 + 32 = 18 > 0$ holds (and $(9 - 0)/2 = 4.5 < 7$).
  - For $e \ge 2$ ($p^e \ge 4$), $\frac{4 \cdot 2^e + 1 - \sqrt{(4 \cdot 2^e + 1)^2 - 64 \cdot 2^e}}{2} \le \frac{17 - \sqrt{33}}{2} < 6 < 7$.
  Thus no integer $e \ge 1$ satisfies the radical upper bound for $B = \mathrm{PG}(2, 2) \subset \mathrm{PG}(2, 4)$.
- **Formalization resolution**:
  1. `Papers.arxiv_2511_15372.res_interval` (and `Projectivization.exists_pow_small_minimal_blockingSet_bounds` in `PaperLib.LinearAlgebra.LinearSet.SmallBlockingModulo`) states the unconditionally valid quadratic inequality $(q p^e + 1)|B| < |B|^2 + q^2 p^e$ for all $e \ge 1$, together with the radical upper bound under the explicit discriminant condition $4 q^2 p^e \le (q p^e + 1)^2$.
  2. In `Papers.arxiv_2511_15372.bSet_four_not_isBlockingSet`, the upper bound is applied only in the case $p^e = q \ge 7 \ge 4$, where the discriminant is strictly positive and both forms coincide; the formal proof uses the quadratic inequality directly, preserving all downstream results of the paper without additional hypotheses.
