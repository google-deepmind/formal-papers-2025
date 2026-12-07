# Positive Definiteness and Stability of Interval Tensors (`arXiv:2509.11540v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Even order and positive dimension guards:** Section 3 states *"In the following we always assume $m$ is even, since this is only meaningful for even order tensors"* (line 200). Results involving nonzero vectors $x \in \mathbb{R}^n \setminus \{0\}$, the Rayleigh quotient minimum $g(\mathcal{A})$ (whose denominator $\sum_{i=1}^n x_i^m$ is positive on $\mathbb{R}^n \setminus \{0\}$ for even $m \ge 2$ and $n \ge 1$), and extremal H/Z-eigenvalues carry explicit `(hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)` hypotheses so that no statement relies on totalized `0 / 0 = 0` or `sInf ∅ = 0` defaults.
- **Indexing convention in Section 5:** The paper indexes $[3] = \{1, 2, 3\}$; Lean uses `Fin 3` (`0, 1, 2`), so $a_{ijkl}$ corresponds directly to `A ![i - 1, j - 1, k - 1, l - 1]`. In the introductory display for $f_{\mathcal{A}}(x)$ (lines 394–395), the manuscript prints $a_{2333}x_2 x_3^3$ twice in place of $a_{1333}x_1 x_3^3$; `Papers.arxiv_2509_11540.homogForm_four_three_eq` proves the exact 15-monomial expansion containing `A ![0, 2, 2, 2] * x 0 * x 2 ^ 3`.

The notes below record statement discrepancies identified while formalizing Li Ye and Yisheng Song, *"Positive Definiteness and Stability of Interval Tensors"*, `arXiv:2509.11540v1` (`Positive-Definite-Interval_0914.tex`), together with compiling counterexamples on genuine carriers satisfying all standing assumptions and the corresponding sharp amended theorems in Lean 4.

---

### 1. Section 4 (Eq. (4), Lemma 4.1, Theorem 4.1, Theorem 4.2): Complex E-Eigenvalues vs. Real Z-Eigenvalues for Even Order $m \ge 4$

- **Source location:** `Positive-Definite-Interval_0914.tex` (`arXiv:2509.11540v1`), Section 4, Eq. (4) (lines 347–349), Lemma 4.1 (lines 352–355), Theorem 4.1 (lines 361–364), and Theorem 4.2 (lines 375–380), referencing Definition 2.3 (lines 163–175).
- **Statement discrepancy:** Definition 2.3 defines an E-eigenpair $(\lambda, x) \in \mathbb{C} \times \mathbb{C}^n$ of a real tensor $\mathcal{A} \in T_{m,n}$ by
  $$
  \mathcal{A} x^{m-1} = \lambda x, \qquad x^\top x = \sum_{i=1}^n x_i^2 = 1,
  $$
  and defines Hurwitz stability (line 346) by requiring $\mathrm{Re}\,\lambda < 0$ for every complex E-eigenvalue $\lambda$ of $\mathcal{A}$. Section 4 cites Bozorgmanesh et al. (2020) for the Bendixson-type inequality Eq. (4):
  $$
  \lambda_{Z\,\min}(\mathcal{A}_s) \le \mathrm{Re}\,\lambda \le \lambda_{Z\,\max}(\mathcal{A}_s),
  $$
  and uses Eq. (4) to deduce Lemma 4.1 ($\mathcal{A}^I$ Hurwitz stable $\iff -\mathcal{A}^I$ positive definite for symmetric $\mathcal{A}^I$), the sufficiency direction of Theorem 4.1 ($\mathcal{A}^I$ Hurwitz stable $\iff \widetilde{\mathcal{A}}^z$ Hurwitz stable for all $z \in Y$), and Theorem 4.2 ($\mathcal{A}_s^I$ Hurwitz stable $\implies \mathcal{A}^I$ Hurwitz stable).

  At order $m = 2$ (interval matrices), Hermitian inner-product expansion $(u - i v)^\top A (u + i v)$ yields Eq. (4) for all complex eigenvalues and E-eigenvalues because $(u^\top A_s u + v^\top A_s v) / (\|u\|_2^2 + \|v\|_2^2)$ is a convex combination of real Rayleigh quotients. At even orders $m \ge 4$, however, the complex normalization $x_1^2 + \dots + x_n^2 = 1$ allows real and imaginary components of $x$ to cancel in $x^\top x$ while reversing sign in $\mathcal{A} x^m$. Consequently, a symmetric $4$th-order real tensor $\mathcal{A} \in S_{4,2}$ whose negation $-\mathcal{A}$ is strictly positive definite (so $\lambda_{Z\,\max}(\mathcal{A}) < 0$) can nevertheless admit complex E-eigenpairs with $\mathrm{Re}\,\lambda > 0$.
- **Compiling counterexamples (`Papers/arxiv_2509_11540/Stability.lean`):**
  - **Eq. (4):** `Papers.arxiv_2509_11540.bendixsonCounterexample` ($\mathcal{A} \in S_{4,2}$ with $a_{1111} = -3$, $a_{2222} = -37$, all six permutations of $(1,1,2,2)$ equal to $-4$, and odd-multiplicity entries $0$) satisfies `isSymmetric_bendixsonCounterexample`, `isPosDef_neg_bendixsonCounterexample` ($(-\mathcal{A})x^4 = 3x_1^4 + 24x_1^2 x_2^2 + 37x_2^4 > 0$ on $\mathbb{R}^2 \setminus \{0\}$), and `maxZEigenvalue_bendixsonCounterexample` ($\lambda_{Z\,\max}(\mathcal{A}) = -3 < 0$), yet at $x = (5/4, \frac{3}{4}i)^\top \in \mathbb{C}^2$ ($x_1^2 + x_2^2 = 25/16 - 9/16 = 1$) satisfies $\mathcal{A} x^3 = \frac{33}{16} x$ (`isEEigenpair_bendixsonCounterexample`, `maxZEigenvalue_symmetrize_lt_re_bendixsonCounterexample`, `not_isHurwitzStable_bendixsonCounterexample`).
  - **Lemma 4.1 (sufficiency direction):** `Papers.arxiv_2509_11540.lemmaStaCounterexample` (the non-singleton symmetric interval tensor in $T_{4,2}$ centered at `bendixsonCounterexample` with uniform positive entrywise radius $1/16$) satisfies `isSymmetricTensor_lemmaStaCounterexample`, `fst_lt_snd_lemmaStaCounterexample`, and `isIntervalPosDef_neg_lemmaStaCounterexample`, yet fails complex E-eigenvalue Hurwitz stability (`not_isIntervalHurwitzStable_lemmaStaCounterexample`).
  - **Theorem 4.1 (sufficiency direction):** `Papers.arxiv_2509_11540.tildeAuxHurwitzCounterexample` (the non-singleton symmetric interval tensor $[\mathcal{A}, -\mathcal{I}]$ in $T_{4,2}$ with $\mathcal{A} = \mathrm{bendixsonCounterexample}$) satisfies $\widetilde{\mathcal{A}}^z = -\mathcal{I}$ for every $z \in Y$ (`tildeAuxTensor_tildeAuxHurwitzCounterexample`), and every complex E-eigenvalue of $-\mathcal{I} \in S_{4,2}$ belongs to $\{-1, -1/2\}$ (`eq_neg_one_or_neg_half_of_isEEigenvalue_neg_identity_four_two`), so every $\widetilde{\mathcal{A}}^z$ is complex-E Hurwitz stable (`forall_signSet_isHurwitzStable_tildeAuxHurwitzCounterexample`), while $\mathcal{A} \in [\mathcal{A}, -\mathcal{I}]$ has E-eigenvalue $33/16 > 0$ (`not_isIntervalHurwitzStable_tildeAuxHurwitzCounterexample`).
  - **Theorem 4.2:** `Papers.arxiv_2509_11540.symmetrizeHurwitzCounterexample` (a non-symmetric tensor $\mathcal{B} \in T_{4,2}$ whose symmetrization is $\mathcal{B}_s = -\mathcal{I}$, `symmetrize_symmetrizeHurwitzCounterexample`) has complex-E Hurwitz stable symmetrized interval $[\mathcal{B}, \mathcal{B}]_s = [-\mathcal{I}, -\mathcal{I}]$ (`isIntervalHurwitzStable_symmetrizeInterval_symmetrizeHurwitzCounterexample`), yet admits complex E-eigenpair $(\frac{3713}{512}, (\frac{9+7i}{8}, \frac{9-7i}{8})^\top)$ (`isEEigenpair_symmetrizeHurwitzCounterexample`, `not_isIntervalHurwitzStable_pure_symmetrizeHurwitzCounterexample`).
- **Sharp amended statements (`Papers/arxiv_2509_11540/Stability.lean`):**
  - **Order $m = 2$ (complex E-eigenvalues, `IsHurwitzStable` / `IsIntervalHurwitzStable`):** All four results hold verbatim over $\mathbb{C}$: `Papers.arxiv_2509_11540.bendixson_bounds_of_isEEigenvalue` (and `bendixson_bounds_of_isComplexEigenvalue`), `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalHurwitzStable_two_iff_isIntervalPosDef_neg`, `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalHurwitzStable_two_iff_forall_tildeAuxTensor` (plus `halfSignSet` $2^{n-1}$ reduction), and `Papers.arxiv_2509_11540.isIntervalHurwitzStable_two_of_symmetrizeInterval`.
  - **General even order $m \ge 2$, $n \ge 1$ (real Z-eigenvalues, `IsZHurwitzStable` / `IsIntervalZHurwitzStable`, plus complex necessity):** All four results hold for real Z-eigenvalues across all even orders $m \ge 2$: `Papers.arxiv_2509_11540.bendixson_bounds_of_isZEigenvalue`, `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalZHurwitzStable_iff_isIntervalPosDef_neg`, `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalZHurwitzStable_iff_forall_tildeAuxTensor` (plus `halfSignSet` $2^{n-1}$ reduction), and `Papers.arxiv_2509_11540.isIntervalZHurwitzStable_of_symmetrizeInterval`; furthermore, necessity in Lemma 4.1 (`IsSymmetricTensor.isIntervalPosDef_neg_of_isIntervalHurwitzStable`) and Theorem 4.1 (`IsIntervalHurwitzStable.forall_tildeAuxTensor`) holds unconditionally for complex E-eigenvalues at all even orders.

---

### 2. Section 5, Corollary 5.3: Omitted Diagonal Bounds and Equality-Boundary Vanishing in Branch `(a)`

- **Source location:** `Positive-Definite-Interval_0914.tex` (`arXiv:2509.11540v1`), Section 5, Corollary 5.3, lines 568–575.
- **Statement discrepancy:**
  1. Corollary 5.3 rescales a single tensor $\mathcal{A} \in S_{4,3}$ to apply Theorem 5.3, where $\underline{a}_{2222} = \underline{a}_{3333} = 1$. Unlike Corollaries 5.2 and 5.4, which explicitly bound the diagonal entries above the active off-diagonal magnitudes, the printed statement of Corollary 5.3 assumes only $a_{2222}, a_{3333} \ge 1$ (and repeats $a_{iijj} \ge |a_{1123}|$ twice in line 571) without requiring $a_{2222}, a_{3333} \ge |a_{2333}|, |a_{2223}|$ in `(a)` or $a_{2222}, a_{3333} \ge |a_{2333}|, |a_{1223}|$ in `(b)`. When $|a_{2333}| > 1$, rescaling by $M = |a_{2333}|$ makes $a_{2222}/M, a_{3333}/M < 1$, allowing $\mathcal{A} x^4 < 0$.
  2. In the positive-definite clause (*"Moreover, $a_{1111} > 0$ and $a_{2222}, a_{3333} \ge 1$, then $\mathcal{A}$ is positive definite if ... (a) or (b) is satisfied"*), even after restoring weak diagonal dominance $a_{2222}, a_{3333} \ge \max(|a_{2333}|, |a_{2223}|)$, branch `(a)` can vanish on the $(x_2, x_3)$-plane along the equality boundary $a_{2222} = a_{3333} = a_{2233} = a_{2223} = a_{2333} = M \ge 1$, where $\mathcal{A}(0, x_2, x_3)^4 = M(x_2 + x_3)^4$ vanishes at $(0, 1, -1) \ne 0$. (In contrast, branch `(b)` already yields strict positive definiteness under weak diagonal dominance.)
- **Compiling counterexamples (`Papers/arxiv_2509_11540/QuarticCriteria.lean`):**
  - `Papers.arxiv_2509_11540.quarticCor4Counterexample` ($\mathcal{A} \in S_{4,3}$ with $a_{1111} = a_{2222} = a_{3333} = 1$, $a_{2333} = 10$, $a_{1122} = a_{1133} = a_{2233} = 10$, and remaining entries $0$) satisfies all literal hypotheses of both `(a)` and `(b)` including $a_{1111} > 0$ (`quarticCor4Counterexample_satisfies_omitted_diag_hypotheses`), yet $\mathcal{A}(0, -1, 2)^4 = -63 < 0$ (`homogForm_quarticCor4Counterexample_eval`, `not_isPosSemidef_quarticCor4Counterexample`, `not_isPosDef_quarticCor4Counterexample`).
  - `Papers.arxiv_2509_11540.quarticCor4BoundaryCounterexample` ($\mathcal{A} \in S_{4,3}$ with $a_{1111} = a_{2222} = a_{3333} = 1$, $a_{2223} = a_{2333} = 1$, $a_{1122} = a_{1133} = a_{2233} = 1$, and remaining entries $0$) satisfies $a_{1111} > 0$ and all weak diagonal and off-diagonal bounds of repaired branch `(a)` (`quarticCor4BoundaryCounterexample_satisfies_weak_hypotheses`), yet $\mathcal{A}(0, 1, -1)^4 = 0$ (`homogForm_quarticCor4BoundaryCounterexample_eval`, `not_isPosDef_quarticCor4BoundaryCounterexample`).
- **Sharp amended statements (`Papers/arxiv_2509_11540/QuarticCriteria.lean`):**
  - `Papers.arxiv_2509_11540.isPosSemidef_of_quartic_three`: establishes positive semidefiniteness once $a_{2222}, a_{3333} \ge |a_{2333}|, |a_{2223}|$ in `(a)` and $a_{2222}, a_{3333} \ge |a_{2333}|, |a_{1223}|$ in `(b)` are included.
  - `Papers.arxiv_2509_11540.isPosDef_of_quartic_three`: establishes strict positive definiteness when $a_{1111} > 0$ and either repaired `(b)` holds or repaired `(a)` holds with strict dominance $\max(|a_{2333}|, |a_{2223}|) < \max(a_{2222}, a_{3333}, a_{2233})$ (expressed as the sharp three-way disjunction over $a_{2222}$, $a_{3333}$, and $a_{2233}$).

---

### 3. Section 5, Corollary 5.4, Branch `(b)`: Omitted $a_{1333} = 0$ and Transposed $a_{1123}$ / $a_{1233}$ Index

- **Source location:** `Positive-Definite-Interval_0914.tex` (`arXiv:2509.11540v1`), Section 5, Corollary 5.4, lines 641–647.
- **Statement discrepancy:** Branch `(a)` of Corollary 5.4 holds exactly as stated (`Papers.arxiv_2509_11540.isPosDef_of_quartic_four_a`). Branch `(b)` is the single-tensor rescaling corollary of Theorem 5.4(b) (line 582), which sets $\underline{a}_{1333} = \overline{a}_{1333} = 0$, $\underline{a}_{1123} = \underline{a}_{1223} = \overline{a}_{1123} = \overline{a}_{1223} = 0$, and $[\underline{a}_{1233}, \overline{a}_{1233}] = [-1, 1]$. In line 645 of the printed Corollary 5.4(b):
  1. The zero-entry list reads $a_{1113} = a_{1223} = a_{1233} = 0$ (repeating $a_{1113} = 0$ from line 642 instead of $a_{1333} = 0$), leaving $a_{1333}$ unconstrained.
  2. Even with $a_{1333} = 0$ restored, line 645 bounds $|a_{1123}|$ and sets $a_{1233} = 0$ (transposing $a_{1123}$ and $a_{1233}$ relative to Theorem 5.4(b)); unlike the $(x_1^2 - 2 x_1 x_2 + x_3^2)^2 + (x_2^2 - 2 x_2 x_3 + 2 x_1 x_3)^2 + 2(x_2 x_3 - x_1 x_2)^2$ decomposition for $a_{1233}$, a nonzero $a_{1123}$ entry alongside $a_{1112} = a_{2223} = -1$ and unit diagonal/$a_{iijj}$ entries is indefinite.
- **Compiling counterexamples (`Papers/arxiv_2509_11540/QuarticCriteria.lean`):**
  - `Papers.arxiv_2509_11540.quarticCor5bUnconstrainedCounterexample` ($\mathcal{A} \in S_{4,3}$ with $a_{iiii} = a_{iijj} = 1$, $a_{1333} = 10$, and remaining entries $0$) satisfies all literal hypotheses of printed Corollary 5.4(b) (`quarticCor5bUnconstrainedCounterexample_satisfies_literal_hypotheses`), yet $\mathcal{A}(1, 0, -1)^4 = -32 < 0$ (`homogForm_quarticCor5bUnconstrainedCounterexample_eval`, `not_isPosDef_quarticCor5bUnconstrainedCounterexample`).
  - `Papers.arxiv_2509_11540.quarticCor5bSwappedCounterexample` ($\mathcal{A} \in S_{4,3}$ with $a_{iiii} = a_{iijj} = 1$, $a_{1112} = a_{2223} = a_{1123} = -1$, and $a_{1222} = a_{2333} = a_{1113} = a_{1333} = a_{1223} = a_{1233} = 0$) satisfies $a_{1333} = 0$ together with all swapped bounds of printed Corollary 5.4(b) (`quarticCor5bSwappedCounterexample_satisfies_swapped_hypotheses`), yet $\mathcal{A}(2, 2, 1)^4 = -15 < 0$ (`homogForm_quarticCor5bSwappedCounterexample_eval`, `not_isPosDef_quarticCor5bSwappedCounterexample`).
- **Sharp amended statements (`Papers/arxiv_2509_11540/QuarticCriteria.lean`):**
  - `Papers.arxiv_2509_11540.isPosDef_of_quartic_four_a`: proves unmodified Corollary 5.4(a).
  - `Papers.arxiv_2509_11540.isPosDef_of_quartic_four`: proves the combined Corollary 5.4 with branch `(b)` aligned to Theorem 5.4(b) ($a_{1333} = a_{1123} = a_{1223} = 0$ and $a_{iiii}, a_{iijj} \ge |a_{1112}|, |a_{2223}|, |a_{1233}|$).

## Source & Attribution

- **Title:** *Positive Definiteness and Stability of Interval Tensors*
- **Authors:** Li Ye and Yisheng Song (School of Mathematical Sciences, Chongqing Normal University, Chongqing 401331, P.R. China)
- **Copyright:** Copyright © 2025 Li Ye and Yisheng Song, retained under the Creative Commons Attribution 4.0 International License (`CC BY 4.0`).
- **Source:** https://arxiv.org/abs/2509.11540v1 (`arXiv:2509.11540v1`, submitted September 15, 2025; staged TeX source `Positive-Definite-Interval_0914.tex`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, canonical URL https://creativecommons.org/licenses/by/4.0/, full legal code https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Pursuant to Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided as-is and as-available, without warranties or representations of any kind.
- **Modifications / Adaptation Notice:** The Lean 4 modules in `Papers/arxiv_2509_11540/` and `Papers/arxiv_2509_11540.lean`, together with this `README.md`, constitute an AI-generated formalization adapted from `arXiv:2509.11540v1` that translates and formalizes the paper's definitions, lemmas, theorems, corollaries, proofs, and statement repairs in Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

---

## Scope

Every formalizable definition, remark, lemma, theorem, and corollary in Sections 2–5 of `arXiv:2509.11540v1` (stopping strictly at `\end{document}`; Sections 1 and 6 contain introductory and concluding prose) is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no custom axioms, no imported megatheorems, and no conditional open-conjecture hypotheses.

Statement discrepancies identified in Section 4 (regarding complex E-eigenvalues under $x^\top x = 1$ at even orders $m \ge 4$ vs. order $m = 2$ and real Z-eigenvalues) and in Section 5, Corollaries 5.3 and 5.4(b) (omitted scaling bounds and an index transposition) are documented alongside compiling counterexamples and sharp amended formulations in `## Formalization Notes`.

---

## Module Organization

General spectral, symmetrization, positivity, extremal-eigenvalue, and Gershgorin theory for real order-$m$, dimension-$n$ cubic tensors (`CubicTensor m n ℝ := (Fin m → Fin n) → ℝ`) is developed in `PaperLib.LinearAlgebra.StructuredTensor`:

- `PaperLib.LinearAlgebra.StructuredTensor.Basic` — `CubicTensor`, `IsSymmetric`, mode products (`allModeMatrixProd`), homogeneous forms (`homogForm`), vector contractions (`vecContract`), and Fréchet derivatives.
- `PaperLib.LinearAlgebra.StructuredTensor.Positivity` — `IsPosDef`, `IsCopositive`, `IsStrictlyCopositive`, `IsPTensor`, `IsDiagonalizable`, and sphere characterizations.
- `PaperLib.LinearAlgebra.StructuredTensor.Dominance` — `IsPosSemidef`, strict-to-weak positivity (`IsPosDef.isPosSemidef`), and diagonal semidefiniteness criteria.
- `PaperLib.LinearAlgebra.StructuredTensor.Eigenvalue` — real Z-eigenpairs/Z-eigenvalues (`IsZEigenpair`, `IsZEigenvalue`, `minZEigenvalue`), real H-eigenpairs/H-eigenvalues (`IsHEigenpair`, `IsHEigenvalue`, `minHEigenvalue`), and Qi's (2005) spectral characterization of positive definiteness.
- `PaperLib.LinearAlgebra.StructuredTensor.CompletelyPositive` — `isPosSemidef_iff_minZEigenvalue_nonneg` and `isPosSemidef_iff_minHEigenvalue_nonneg`.
- `PaperLib.LinearAlgebra.StructuredTensor.MaxEigenvalue` — complex tensor embedding (`toComplex`), complex E-eigenpairs/E-eigenvalues (`IsEEigenpair`, `IsEEigenvalue`), `maxZEigenvalue`, and negation duality (`maxZEigenvalue_neg`, `minZEigenvalue_neg`).
- `PaperLib.LinearAlgebra.StructuredTensor.Gershgorin` — canonical symmetrization (`symmetrize`) and polarization uniqueness (`existsUnique_isSymmetric_homogForm_eq`), extremal H-eigenvalues (`maxHEigenvalue`, `hSpectralRadius`), complex eigenpairs (`IsComplexEigenpair`, `IsComplexEigenvalue`), and Qi's tensor Gershgorin circle theorem (`exists_norm_sub_diag_le_offDiagSliceSum`, `hSpectralRadius_le_sum_abs`).

Paper-specific interval-tensor definitions, characterizations, stability theorems, and fourth-order three-dimensional criteria are organized in `namespace Papers.arxiv_2509_11540` inside `Papers/arxiv_2509_11540/` and re-exported by `Papers/arxiv_2509_11540.lean` (`Papers.arxiv_2509_11540`):

- [`Defs.lean`](Papers/arxiv_2509_11540/Defs.lean) — Section 2 preliminaries: `Papers.arxiv_2509_11540.IntervalTensor m n := NonemptyInterval (CubicTensor m n ℝ)`, `center`, `radius`, `ofCenterRadius`, `IsSymmetricTensor`, `symmetrizeInterval`, Remark 2.1, `IsIntervalPosSemidef`, `IsIntervalPosDef`, bundled Lemma 2.1 and Lemma 2.2 spectral interfaces, `signSet`, `signDiag`, `auxTensor`, `tildeAuxTensor`, and Hurwitz / Z-Hurwitz stability predicates.
- [`PositiveDefinite.lean`](Papers/arxiv_2509_11540/PositiveDefinite.lean) — Section 3 positive definiteness of interval tensors: `sliceCompletion`, `IsSlicePosDef`, `IsSlicePosSemidef`, Lemma 3.1, `vertexSet` and Corollary 3.1, $2^{n^m}$ and $2^{n-1}$ cardinality theorems (`halfSignSet`), Rayleigh quotient minimum `rayleighMin` (Eq. (3)), Theorem 3.1, Theorem 3.2, and the $65536$-vertex witness `posDefIntervalWitness`.
- [`Stability.lean`](Papers/arxiv_2509_11540/Stability.lean) — Section 4 Hurwitz stability of interval tensors: Eq. (4) Bendixson bounds, Lemma 4.1, Theorem 4.1 (`tildeAuxTensor` criterion), Theorem 4.2 (`symmetrizeInterval` sufficiency), Rohn's $m = 2$ non-converse matrix witness, non-degenerate stability witnesses, and order-4 complex E-eigenvalue counterexamples.
- [`FourthOrderThreeDim.lean`](Papers/arxiv_2509_11540/FourthOrderThreeDim.lean) — Section 5 fourth-order three-dimensional interval tensors: four-sign-vector criterion, 15-orbit quartic expansion `homogForm_four_three_eq`, Theorems 5.1–5.4, and the non-degenerate witness `witnessIntervalFourThree`.
- [`QuarticCriteria.lean`](Papers/arxiv_2509_11540/QuarticCriteria.lean) — Section 5 single-tensor quartic positive (semi-)definiteness criteria (Corollaries 5.1–5.4), counterexamples, and adjusted formulations for Corollaries 5.3 and 5.4(b).

---

## Source-to-Lean Correspondence

All paper-specific declarations reside in `namespace Papers.arxiv_2509_11540`.

| Source Item (`Positive-Definite-Interval_0914.tex`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Sec. 2, Symmetrization $\mathcal{A}_s$ & uniqueness (L97–103) | `CubicTensor.symmetrize`, `CubicTensor.homogForm_symmetrize`, `CubicTensor.existsUnique_isSymmetric_homogForm_eq` | Faithful |
| Sec. 2, Interval tensor $\mathcal{A}^I$, $\mathcal{A}^c$, $\Delta$, $\mathcal{A}_s^I$ (L104–110) | `Papers.arxiv_2509_11540.IntervalTensor`, `Papers.arxiv_2509_11540.center`, `Papers.arxiv_2509_11540.radius`, `Papers.arxiv_2509_11540.ofCenterRadius`, `Papers.arxiv_2509_11540.IsSymmetricTensor`, `Papers.arxiv_2509_11540.symmetrizeInterval` | Faithful |
| Sec. 2, Remark 2.1 (L111–114) | `Papers.arxiv_2509_11540.symmetrize_mem_symmetrizeInterval`, `Papers.arxiv_2509_11540.isSymmetricTensor_iff_eq_symmetrizeInterval`, `Papers.arxiv_2509_11540.isSymmetricTensor_iff_coe_eq_symmetrizeInterval` | Faithful |
| Sec. 2, Mode product & contraction $\mathcal{A}x^{m-1}$ (L115–119) | `CubicTensor.allModeMatrixProd`, `CubicTensor.vecContract` | Faithful |
| Sec. 2, Definition 2.1 (L122–128) | `CubicTensor.IsPosSemidef`, `CubicTensor.IsPosDef`, `Papers.arxiv_2509_11540.IsIntervalPosSemidef`, `Papers.arxiv_2509_11540.IsIntervalPosDef` | Faithful |
| Sec. 2, Definition 2.2 (L153–161) | `CubicTensor.IsComplexEigenpair`, `CubicTensor.IsComplexEigenvalue`, `CubicTensor.IsHEigenpair`, `CubicTensor.IsHEigenvalue` | Faithful |
| Sec. 2, Definition 2.3 (L163–175) | `CubicTensor.IsEEigenpair`, `CubicTensor.IsEEigenvalue`, `CubicTensor.IsZEigenpair`, `CubicTensor.IsZEigenvalue` | Faithful |
| Sec. 2, Lemma 2.1 (L180–186) | `Papers.arxiv_2509_11540.isPosDef_iff_forall_isHEigenvalue_pos_and_minHEigenvalue_pos`, `Papers.arxiv_2509_11540.isPosSemidef_iff_forall_isHEigenvalue_nonneg_and_minHEigenvalue_nonneg`, `Papers.arxiv_2509_11540.isPosDef_iff_forall_isZEigenvalue_pos_and_minZEigenvalue_pos`, `Papers.arxiv_2509_11540.isPosSemidef_iff_forall_isZEigenvalue_nonneg_and_minZEigenvalue_nonneg` | Faithful |
| Sec. 2, Lemma 2.2 (L189–191) | `Papers.arxiv_2509_11540.mem_iUnion_gershgorinClosedBall_of_isComplexEigenvalue`, `Papers.arxiv_2509_11540.mem_iUnion_gershgorinDisk_mode_of_isComplexEigenvalue` | Generalizes |
| Sec. 3, Lemma 3.1 (L203–205) | `Papers.arxiv_2509_11540.sliceCompletion`, `Papers.arxiv_2509_11540.IsSlicePosDef`, `Papers.arxiv_2509_11540.IsSlicePosSemidef`, `Papers.arxiv_2509_11540.isSlicePosDef_iff_extremePoints`, `Papers.arxiv_2509_11540.isSlicePosSemidef_iff_extremePoints` | Faithful |
| Sec. 3, Corollary 3.1 & $2^{n^m}$ / $2^{n-1}$ counts (L209–225) | `Papers.arxiv_2509_11540.vertexSet`, `Papers.arxiv_2509_11540.extremePoints_coe_eq_vertexSet`, `Papers.arxiv_2509_11540.isIntervalPosDef_iff_forall_vertexSet`, `Papers.arxiv_2509_11540.isIntervalPosSemidef_iff_forall_vertexSet`, `Papers.arxiv_2509_11540.natCard_vertexSet_eq_of_lt`, `Papers.arxiv_2509_11540.natCard_image_auxTensor_signSet_le`, `Papers.arxiv_2509_11540.natCard_image_auxTensor_signSet_eq` | Faithful |
| Sec. 3, Eq. (3) & Theorem 3.1 $(\mathrm{i})$–$(\mathrm{vi})$ (L231–254) | `Papers.arxiv_2509_11540.rayleighMin`, `Papers.arxiv_2509_11540.isLeast_rayleighMin`, `Papers.arxiv_2509_11540.rayleighMin_eq_symmetrize`, `Papers.arxiv_2509_11540.rayleighMin_eq_minHEigenvalue`, `Papers.arxiv_2509_11540.abs_rayleighMin_add_sub_le_hSpectralRadius`, `Papers.arxiv_2509_11540.continuous_rayleighMin`, `Papers.arxiv_2509_11540.sInf_rayleighMin_coe_eq_auxTensor`, `Papers.arxiv_2509_11540.sInf_rayleighMin_coe_eq_symmetrizeInterval` | Faithful |
| Sec. 3, Theorem 3.2 (L329–336) | `Papers.arxiv_2509_11540.tfae_isIntervalPosDef`, `Papers.arxiv_2509_11540.tfae_isIntervalPosSemidef`, `Papers.arxiv_2509_11540.isIntervalPosDef_iff_forall_halfSignSet`, `Papers.arxiv_2509_11540.isIntervalPosSemidef_iff_forall_halfSignSet` | Faithful |
| Sec. 4, Eq. (4) (L347–349) | `Papers.arxiv_2509_11540.bendixson_bounds_of_isEEigenvalue` ($m = 2$), `Papers.arxiv_2509_11540.bendixson_bounds_of_isZEigenvalue` (even $m \ge 2$), `Papers.arxiv_2509_11540.bendixsonCounterexample` ($m = 4$ counterexample) | Repaired (see `## Formalization Notes`) |
| Sec. 4, Lemma 4.1 (L352–355) | `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalPosDef_neg_of_isIntervalHurwitzStable`, `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalHurwitzStable_two_iff_isIntervalPosDef_neg`, `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalZHurwitzStable_iff_isIntervalPosDef_neg`, `Papers.arxiv_2509_11540.lemmaStaCounterexample` | Repaired (see `## Formalization Notes`) |
| Sec. 4, Theorem 4.1 (L361–364) | `Papers.arxiv_2509_11540.IsIntervalHurwitzStable.forall_tildeAuxTensor`, `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalHurwitzStable_two_iff_forall_tildeAuxTensor`, `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalZHurwitzStable_iff_forall_tildeAuxTensor`, `Papers.arxiv_2509_11540.tildeAuxHurwitzCounterexample` | Repaired (see `## Formalization Notes`) |
| Sec. 4, Theorem 4.2 & Rohn remark (L375–382) | `Papers.arxiv_2509_11540.isIntervalHurwitzStable_two_of_symmetrizeInterval`, `Papers.arxiv_2509_11540.isIntervalZHurwitzStable_of_symmetrizeInterval`, `Papers.arxiv_2509_11540.symmetrizeHurwitzCounterexample`, `Papers.arxiv_2509_11540.rohnMatrixWitness` | Repaired (see `## Formalization Notes`) |
| Sec. 5, Four-sign reduction & quartic expansion (L388–397) | `Papers.arxiv_2509_11540.isIntervalPosSemidef_four_three_iff`, `Papers.arxiv_2509_11540.isIntervalPosDef_four_three_iff`, `Papers.arxiv_2509_11540.homogForm_four_three_eq` | Faithful |
| Sec. 5, Theorem 5.1 (L400–402) | `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalPosSemidef_of_quartic_one` | Faithful |
| Sec. 5, Corollary 5.1 (L427–429) | `Papers.arxiv_2509_11540.isPosSemidef_of_quartic_one`, `Papers.arxiv_2509_11540.isPosDef_of_quartic_one` | Faithful |
| Sec. 5, Theorem 5.2 (L434–440) | `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalPosSemidef_of_quartic_two` | Faithful |
| Sec. 5, Corollary 5.2 (L489–496) | `Papers.arxiv_2509_11540.isPosSemidef_of_quartic_two`, `Papers.arxiv_2509_11540.isPosDef_of_quartic_two` | Faithful |
| Sec. 5, Theorem 5.3 (L501–507) | `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalPosSemidef_of_quartic_three` | Faithful |
| Sec. 5, Corollary 5.3 (L568–575) | `Papers.arxiv_2509_11540.isPosSemidef_of_quartic_three`, `Papers.arxiv_2509_11540.isPosDef_of_quartic_three`, `Papers.arxiv_2509_11540.quarticCor4Counterexample`, `Papers.arxiv_2509_11540.quarticCor4BoundaryCounterexample` | Repaired (see `## Formalization Notes`) |
| Sec. 5, Theorem 5.4 (L578–584) | `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalPosDef_of_quartic_four` | Faithful |
| Sec. 5, Corollary 5.4 (L641–647) | `Papers.arxiv_2509_11540.isPosDef_of_quartic_four_a` (branch `(a)`), `Papers.arxiv_2509_11540.isPosDef_of_quartic_four` (repaired `(a)`/`(b)`), `Papers.arxiv_2509_11540.quarticCor5bUnconstrainedCounterexample`, `Papers.arxiv_2509_11540.quarticCor5bSwappedCounterexample` | Branch `(a)` Faithful; `(b)` Repaired (see `## Formalization Notes`) |

---

## Joint Non-Vacuity Witnesses

- **`Papers.arxiv_2509_11540.posDefIntervalWitness`** (`PositiveDefinite.lean`): non-singleton $4$th-order, $2$-dimensional interval tensor centered at `identity 4 2` with entrywise positive radius $1/16$, having $2^{2^4} = 65536$ extreme vertex tensors (`natCard_vertexSet_posDefIntervalWitness`), $2^{2-1} = 2$ distinct auxiliary sign tensors (`natCard_image_auxTensor_posDefIntervalWitness`), and verified interval positive definiteness (`isIntervalPosDef_posDefIntervalWitness`).
- **`-Papers.arxiv_2509_11540.posDefIntervalWitness`** and **`Papers.arxiv_2509_11540.hurwitzMatrixIntervalWitness`** (`Stability.lean`): non-singleton $4$th-order ($65536$-vertex) symmetric interval tensor satisfying `IsIntervalZHurwitzStable` (`isIntervalZHurwitzStable_neg_posDefIntervalWitness`) and non-singleton $2$nd-order symmetric interval matrix satisfying complex E-eigenvalue `IsIntervalHurwitzStable` (`isIntervalHurwitzStable_hurwitzMatrixIntervalWitness`), alongside `Papers.arxiv_2509_11540.rohnMatrixWitness` (`isIntervalHurwitzStable_pure_rohnMatrixWitness` vs. `not_isIntervalHurwitzStable_symmetrizeInterval_pure_rohnMatrixWitness`).
- **`Papers.arxiv_2509_11540.witnessIntervalFourThree`** (`FourthOrderThreeDim.lean`): non-singleton symmetric $4$th-order, $3$-dimensional interval tensor (`fst ≠ snd`) satisfying Theorem 5.4 and verified `IsIntervalPosDef` (`witnessIntervalFourThree_isIntervalPosDef`).

---
