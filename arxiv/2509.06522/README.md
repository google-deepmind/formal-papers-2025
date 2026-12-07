# Diophantine Tuples and Integral Ideals of $\mathbb{Q}(\sqrt{d})$ (`arXiv:2509.06522v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kalyan Chakraborty, Shubham Gupta, and Krishnarjun Krishnamoorthy,
*"Diophantine tuples and Integral Ideals of $\mathbb{Q}(\sqrt{d})$"* (`arXiv:2509.06522v1`).

## Source & Attribution

- **Title**: *Diophantine tuples and Integral Ideals of $\mathbb{Q}(\sqrt{d})$*
- **Authors**: Kalyan Chakraborty, Shubham Gupta, Krishnarjun Krishnamoorthy
- **Copyright**: Copyright © 2025 Kalyan Chakraborty, Shubham Gupta, and Krishnarjun
  Krishnamoorthy (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2509.06522 (formalized version: `arXiv:2509.06522v1`,
  submitted September 8, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as
  stated in Section 5 of the CC BY 4.0 legal code
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2509_06522.lean` and
  `Papers/arxiv_2509_06522/*.lean`) together with `README.md` are an AI-generated
  formalization adapted from `arXiv:2509.06522v1` by translating its mathematical definitions,
  theorems, proofs, and examples into Lean 4. No endorsement by, or affiliation with, the original
  authors or copyright holders is implied.

## Scope & Conventions

Every definition, lemma, corollary, main theorem, remark, and concrete example in
`arXiv:2509.06522v1` is formalized inside `namespace Papers.arxiv_2509_06522` and proved
unconditionally under standard Lean axioms.

Following standard conventions in the theory of Diophantine tuples and quadratic number fields:
- A Diophantine $m$-tuple (`Finset.IsDiophantineTuple T n m`, built on the canonical
  `Finset.IsDiophantineSet T n` carrier from `PaperLib.NumberTheory.DiophantineTuple.Basic`) is a
  finite set $T \subset \mathbb{N}$ of $m$ distinct positive integers (`∀ a ∈ T, 0 < a` and
  `T.card = m`) such that $a b + n$ is a perfect square in $\mathbb{Z}$ for all distinct
  $a, b \in T$ (correcting the minor typographical slip $a_i a_j + m$ for $a_i a_j + n$ in the
  introductory prose on line 99 of `KSK.tex`).
- Rational-modulus Diophantine sets $D(q)$ for $q \in \mathbb{Q}$
  (`Papers.arxiv_2509_06522.Finset.IsRatDiophantineSet T q`, used for $D(n / \kappa^2)$ in
  Lemma 3 and $D(n / 4)$ in Theorem 1 when $n$ is odd) require $a b + q$ to be a square in
  $\mathbb{Q}$, which coincides with `Finset.IsDiophantineSet T n` whenever $q = (n : \mathbb{Q})$
  for $n \in \mathbb{Z}$.
- Quadratic extensions $\mathbb{Q}(\sqrt{n})$ are modeled by `QuadraticAlgebra ℚ (n : ℚ) 0` for
  non-square integers $n \in \mathbb{Z}$ (`[Fact (¬ IsSquare n)]`, or `n ≠ 1` when
  `Int.IsFundamentalDiscr n`), with ring of integers `𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)` and
  absolute ideal norm `Ideal.absNorm`.
- In Theorem 1 (`IsDiophantineTuple.isIdealNormTuple_or_even_div_two`, Corollary 3, and
  Corollary 4), the standard Diophantine $m$-tuple hypothesis $m \ge 2$ (`T.card ≥ 2`) is stated
  explicitly because a singleton $\{t_1\}$ ($m = 1$) vacuously satisfies the pairwise $D(n)$
  condition for every $t_1 > 0$.

## Module Structure

| Paper section (`KSK.tex`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| §1 Introduction & §5 Concluding Remarks | `Papers.arxiv_2509_06522.Defs` | `Papers.arxiv_2509_06522.Finset.IsRatDiophantineSet`, `Papers.arxiv_2509_06522.Finset.IsPowerDiophantineSet`, `Papers.arxiv_2509_06522.Finset.IsIdealNormSet`, `Papers.arxiv_2509_06522.Finset.IsPrincipalIdealNormSet`, `Papers.arxiv_2509_06522.Finset.IsIdealNormTuple`, `Papers.arxiv_2509_06522.Finset.IsRatIdealNormSet`, Fermat's $D(1)$ quadruple $\{1, 3, 8, 120\}$, and the $D_3(1)$ and $D_4(1)$ triples $\{2, 171, 25326\}$ and $\{1352, 9539880, 9768370\}$ |
| §2 Preliminary Lemmas | `Papers.arxiv_2509_06522.Defs` | Lemma 1 (`Papers.arxiv_2509_06522.QuadraticAlgebra.mul_add_eq_sq_iff_exists_ringOfIntegers`) and Lemma 2 (`Papers.arxiv_2509_06522.QuadraticAlgebra.pow_inertiaDegIn_dvd_mul_of_mul_add_eq_sq`) |
| §1.1 Theorem 1 & §3 Norm Tuples | `Papers.arxiv_2509_06522.NormSets` | Quadratic ideal-norm valuation criterion (`Papers.arxiv_2509_06522.NumberField.exists_absNorm_eq_iff_forall_isInertRatPrime_even`), Lemma 3 (`Papers.arxiv_2509_06522.Finset.IsDiophantineSet.isIdealNormSet_or_exists_scale`), Corollaries 1–2, Lemma 4 (`Papers.arxiv_2509_06522.Finset.isSplitRatPrime_of_isDiophantineSet_pair`), Remark 3 (`Papers.arxiv_2509_06522.Finset.isDiophantineSet_pair_mul`), Example 1 ($n = -3, 5, 13$), Corollary 3, Theorem 1 (`Papers.arxiv_2509_06522.Finset.IsDiophantineSet.isIdealNormSet_or_even_div_two`, `Papers.arxiv_2509_06522.Finset.IsDiophantineTuple.exists_one_or_two_mul_absNorm`), and Corollary 4 |
| §1.1 Theorem 2, Remark 1 & §4 Explicit Ideals | `Papers.arxiv_2509_06522.ExplicitIdeals` | Explicit ideal $\mathfrak{a}_i = \langle a_i, x + \sqrt{n}\rangle$ (`Papers.arxiv_2509_06522.QuadraticAlgebra.diophantinePairIdeal`), product identity $\mathfrak{a}_1 \mathfrak{a}_2 = \langle x + \sqrt{n}\rangle$ (`Papers.arxiv_2509_06522.QuadraticAlgebra.diophantinePairIdeal_mul_eq_span`), Theorem 2 (`Papers.arxiv_2509_06522.QuadraticAlgebra.absNorm_diophantinePairIdeal_and_isPrincipal_mul`, `Papers.arxiv_2509_06522.QuadraticAlgebra.absNorm_diophantinePairIdeal_of_squarefree`), and Remark 1 pair-dependence witness on $\{1, 4, 7\}$ for $n = -3$ |
| Umbrella export | `Papers.arxiv_2509_06522` | Re-exports `Defs`, `NormSets`, and `ExplicitIdeals` |
