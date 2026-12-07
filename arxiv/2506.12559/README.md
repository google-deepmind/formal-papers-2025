# On the Cross-Correlation Properties of Large-Size Families of Costas Arrays (`arXiv:2506.12559v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *On the cross-correlation properties of large-size families of
Costas arrays* by Runfeng Liu and Qi Wang (`arXiv:2506.12559v2`).

## Formalization Notes

The notes below record minor statement and proof-step discrepancies identified in the compiled source
`fca-rev.tex` (`arXiv:2506.12559v2`, Runfeng Liu and Qi Wang,
*On the cross-correlation properties of large-size families of Costas arrays*), together with
their compiling Lean 4 counterexamples and amended statements.

---

### 1. Scalar factor / algebraic-closure power hypothesis in Lemma 2

* **Source location**: `fca-rev.tex`, Section 2, Lemma 2 (lines 241–247), `arXiv:2506.12559v2`.
* **Source statement**:
  > Let $\mathbb{F}_p$ be a finite field with $p$ elements and let $\psi$ be a multiplicative
  > character of $\mathbb{F}_p$ of order $m > 1$. Suppose that $f \in \mathbb{F}_p[x]$ has
  > precisely $d$ distinct roots in its splitting field over $\mathbb{F}_p$, and suppose that $f$
  > is not an $m$-th power of a polynomial. Then for every $a \in \mathbb{F}_p$, we have
  > $$\left|\sum_{x \in \mathbb{F}_p} \psi(a f(x))\right| \le (d - 1)\sqrt{p}.$$
* **Note**:
  In the cited reference (Lidl and Niederreiter, *Finite Fields*, 1997, Theorem 5.41), the
  hypothesis is that $f(x)$ is not of the form $c g(x)^m$ with $c \in \mathbb{F}_p$ and
  $g(x) \in \mathbb{F}_p[x]$ (or equivalently, $f$ is not an $m$-th power in
  $\overline{\mathbb{F}_p}[x]$). If one interprets "not an $m$-th power of a polynomial" literally
  over $\mathbb{F}_p[x]$ (or even over the splitting field of $f$), a polynomial of the form
  $f(x) = c (x - r)^m$ where $c \in \mathbb{F}_p^\times$ is not an $m$-th power in $\mathbb{F}_p$
  splits over $\mathbb{F}_p$ (so its splitting field is $\mathbb{F}_p$ and $d = 1$), is not an
  $m$-th power of any polynomial in $\mathbb{F}_p[x]$, yet satisfies
  $\left|\sum_{x \in \mathbb{F}_p} \psi(f(x))\right| = p - 1 > 0 = (d - 1)\sqrt{p}$.
* **Compiling Lean counterexamples**:
  * `Papers.arxiv_2506_12559.counterexample_weil_bound_unscaled_power_mod_five`
    (`Papers/arxiv-2506.12559/KummerCover.lean`): exhibits $p = 5$, the quadratic character
    $\psi$ of order $m = 2$, $f(x) = 2(x - 1)^2 \in \mathbb{F}_5[x]$ with $d = 1$ root in its
    splitting field and $\neg \exists g \in \mathbb{F}_5[x],\, f = g^2$, for which
    $\left\|\sum_{x \in \mathbb{F}_5} \psi(1 \cdot f(x))\right\| = 4 > 0 = (1 - 1)\sqrt{5}$.
  * `Papers.arxiv_2506_12559.counterexample_weil_bound_splittingField_power_mod_five`
    (`Papers/arxiv-2506.12559/KummerCover.lean`): verifies that the same witness $f(x) = 2(x - 1)^2$
    is also not a square over `f.SplittingField`.
* **Amended statements**:
  * `Papers.arxiv_2506_12559.norm_sum_mulChar_eval_poly_le_of_not_exists_C_mul_pow`
    (`Papers/arxiv-2506.12559/WeilBound.lean`): proves the bound under the Lidl–Niederreiter
    hypothesis $\neg \exists (c : \mathbb{F}_p) (g : \mathbb{F}_p[x]),\, f = C(c) g^m$.
  * `Papers.arxiv_2506_12559.norm_sum_mulChar_eval_poly_le`
    (`Papers/arxiv-2506.12559/WeilBound.lean`): proves the bound under the equivalent
    algebraic-closure hypothesis
    $\neg \exists g : (\overline{\mathbb{F}_p})[x],\, f.\text{map}(\text{algebraMap } \mathbb{F}_p \overline{\mathbb{F}_p}) = g^m$
    (equivalence proved in
    `Papers.arxiv_2506_12559.exists_C_mul_pow_iff_exists_map_eq_pow_algebraicClosure`).

## Source & Attribution

- **Title**: *On the cross-correlation properties of large-size families of Costas arrays*
- **Author(s)**: Runfeng Liu, Qi Wang
- **Copyright**: Copyright © 2025 Runfeng Liu, Qi Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.12559 (`arXiv:2506.12559v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, example, lemma, theorem, and remark of the compiled source
`fca-rev.tex` (`arXiv:2506.12559v2`) is formalized inside
`namespace Papers.arxiv_2506_12559` and re-exported through `Papers/arxiv-2506.12559.lean`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Preliminaries)**: permutation matrices (`permMatrix`, `transpose_permMatrix`),
  Definition 1 (`crossCorr`, `autoCorr`, `maxCrossCorr`, `maxCrossCorrAtV`, `maxCrossCorrAtU`),
  Definition 2 (`IsCostas`), Example 1 (`examplePerm6`, `isCostas_examplePerm6`), Construction 1
  (`expWelchPerm`, `isCostas_expWelchPerm`), Construction 2 (`logWelchPerm`,
  `isCostas_logWelchPerm`), fixed points and Lemma 1 (`card_lt_cilleruelo_of_isAddSidon`,
  `maxSidonCardIcc_lt_cilleruelo`, `IsCostas.card_fixedPoints_lt`), Construction 3
  (`expWelchFamily`, `card_expWelchFamily`), Construction 4 (`logWelchFamily`,
  `card_logWelchFamily`), Lemma 2 (`norm_sum_mulChar_eval_poly_le_of_not_exists_C_mul_pow`,
  `norm_sum_mulChar_eval_poly_le`, plus $p = 5$ sharpness counterexamples
  `counterexample_weil_bound_unscaled_power_mod_five` and
  `counterexample_weil_bound_splittingField_power_mod_five`), Lemma 3
  (`card_roots_trinomial_le_kelley_owen`, `card_roots_toFinset_trinomial_le_kelley_owen`,
  `card_roots_trinomial_le_of_gcd_eq_one`), and Construction 5 (`powerPerm`, `powerPermFamily`,
  `card_powerPermFamily`).
- **Section 3 (The family of Costas arrays $\mathcal{W}^{el}_p$ and its cross-correlation)**:
  Construction 6 (`expWelchPerm_zero_ne_logWelchPerm_zero`,
  `disjoint_expWelchFamily_logWelchFamily`, `combinedWelchFamily`, `card_combinedWelchFamily`,
  `isCostas_of_mem_combinedWelchFamily`), settled $\mathcal{W}_p$ bounds
  (`maxCrossCorrAtV_expWelchFamily_zero`, `crossCorr_expWelchFamily_ne_zero_le`,
  `maxCrossCorr_expWelchFamily_le_of_isSafePrime`,
  `maxCrossCorr_expWelchFamily_eq_of_not_isSafePrime`), Lemma 4
  (`crossCorr_expWelchPerm_logWelchPerm_step_le_kelley_owen`,
  `crossCorr_expWelchPerm_logWelchPerm_step_le_degree`,
  `crossCorr_expWelchPerm_logWelchPerm_le`), Theorem 1
  (`maxCrossCorr_combinedWelchFamily_le_of_isSafePrime`,
  `maxCrossCorr_combinedWelchFamily_le_of_not_isSafePrime`), and Remark 1
  (`boundedCombinedWelchFamily`, `card_boundedCombinedWelchFamily_bounds`,
  `maxCrossCorr_boundedCombinedWelchFamily_le_of_isSafePrime`,
  `maxCrossCorr_boundedCombinedWelchFamily_le_of_not_isSafePrime`).
- **Section 4 (Bounds on the maximal cross-correlation of $\mathcal{P}_p$ and $\mathcal{PW}_p$)**:
  Construction 7 (`powerExpWelchFamily`, `card_powerExpWelchFamily`), Lemma 5
  (`expWelchPerm_zero_ne_powerPerm`, `disjoint_expWelchFamily_powerPermFamily`), Theorem 2
  (`crossCorr_powerPerm_zero_le`, `maxCrossCorr_powerPermFamily_zero_ne_zero_le`), Lemma 6
  (`crossCorr_powerPerm_expWelchPerm_zero_lt`), Theorem 3
  (`maxCrossCorrAtV_powerExpWelchFamily_zero_le_of_isSafePrime`,
  `maxCrossCorrAtV_powerExpWelchFamily_zero_eq_of_not_isSafePrime`), and Construction 8 & Theorem 4
  (`powerLogWelchFamily`, `powerLogWelchFamily_eq_image_inv`, `card_powerLogWelchFamily`,
  `maxCrossCorrAtU_powerLogWelchFamily_zero_le_of_isSafePrime`,
  `maxCrossCorrAtU_powerLogWelchFamily_zero_eq_of_not_isSafePrime`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) | `Papers/arxiv-2506.12559/CostasArrays.lean` | Permutation matrices, Definition 1 (cross-correlation & auto-correlation), Definition 2 (Costas arrays), Example 1 (order-$6$ Costas array), fixed points, and Lemma 1 (Cilleruelo's Sidon set bound) |
| Section 2 (Preliminaries) | `Papers/arxiv-2506.12559/WelchFamilies.lean` | Primitive elements of $\mathbb{F}_p$, Constructions 1–5 ($W_1^{\exp}$, $W_1^{\log}$, $\mathcal{W}_p$, $\mathcal{W}_p^l$, $\mathcal{P}_p$), and Lemma 3 (Kelley–Owen trinomial root bound) |
| Section 2 (Preliminaries) | `Papers/arxiv-2506.12559/KummerCover.lean` | Lemma 2 sharpness counterexamples at $p = 5$, algebraic-closure power equivalence, splitting-field root count, and Kummer function-field cover irreducibility and constant-field exactness |
| Section 2 (Preliminaries) | `Papers/arxiv-2506.12559/WeilBound.lean` | Lemma 2 (Weil multiplicative character sum bound via Sylvester resultants, CRT polynomiality of monic $L$-series, and Kummer Euler products) |
| Sections 3 & 4 | `Papers/arxiv-2506.12559/CharacterBounds.lean` | Safe primes (`IsSafePrime`), least prime divisor of $(p - 1)/2$ (`minPrimeDivHalfPred`), multiplicative character orthogonality bound for $(x + a)x^{p - 1 - d} = c$, and settled cross-correlation bounds for $\mathcal{W}_p$ |
| Section 3 | `Papers/arxiv-2506.12559/CombinedWelch.lean` | Construction 6 ($\mathcal{W}_p^{el}$), disjointness of $\mathcal{W}_p$ and $\mathcal{W}_p^l$ for $p > 5$, Lemma 4, Theorem 1, and Remark 1 |
| Section 4 | `Papers/arxiv-2506.12559/PowerWelch.lean` | Construction 7 ($\mathcal{PW}_p$), Lemma 5 ($\mathcal{W}_p \cap \mathcal{P}_p = \emptyset$), Theorem 2, Lemma 6, Theorem 3, Construction 8 ($\mathcal{PW}_p^l$), and Theorem 4 |

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Definition 1 (`fca-rev.tex:135-140`, `294`) | `Papers.arxiv_2506_12559.permMatrix`, `Papers.arxiv_2506_12559.crossCorr`, `Papers.arxiv_2506_12559.autoCorr`, `Papers.arxiv_2506_12559.maxCrossCorr`, `Papers.arxiv_2506_12559.maxCrossCorrAtV`, `Papers.arxiv_2506_12559.maxCrossCorrAtU` | Order $n : \mathbb{N}$, permutations $f, g : \mathrm{Equiv.Perm}(\mathrm{Fin}\ n)$, integer shifts $u, v : \mathbb{Z}$, and finite family $F : \mathrm{Finset}(\mathrm{Equiv.Perm}(\mathrm{Fin}\ n))$; all binders match the source with zero extra assumptions. | Cardinality of the intersection of shifted dots $\{(f(i)+v, i+u) : i \in [n]\}$ and $\{(g(i), i) : i \in [n]\}$ in $\mathbb{Z} \times \mathbb{Z}$, together with family maxima over distinct pairs and shifts. | Canonical `Equiv.Perm (Fin n)`, `Matrix (Fin n) (Fin n) ℕ`, and `Finset` intersection cardinality. | 1-indexed dot coordinates $((f i : \mathbb{N}) + 1, (i : \mathbb{N}) + 1)$ match $[n] = \{1, \ldots, n\}$; verified on concrete $n = 6$ permutation. | `FAITHFUL` |
| Definition 2 (`fca-rev.tex:144-147`) | `Papers.arxiv_2506_12559.IsCostas`, `Papers.arxiv_2506_12559.isCostas_iff` | Order $n : \mathbb{N}$ and permutation $f : \mathrm{Equiv.Perm}(\mathrm{Fin}\ n)$; zero additional hypotheses. | $\forall u, v : \mathbb{Z},\ (u, v) \ne (0, 0) \to \Psi_{f, f}(u, v) \le 1$, matching Definition 2 verbatim. | `Papers.arxiv_2506_12559.crossCorr` on `Equiv.Perm (Fin n)`. | Quantifier order and non-trivial shift condition $(u, v) \ne (0, 0)$ match Definition 2; inhabited by `examplePerm6` and `expWelchPerm`. | `FAITHFUL` |
| Example 1 (`fca-rev.tex:149-184`) | `Papers.arxiv_2506_12559.examplePerm6`, `Papers.arxiv_2506_12559.isCostas_examplePerm6` | Concrete order-$6$ permutation $f = [3, 2, 6, 4, 5, 1]$ on $\mathrm{Fin}\ 6$; zero hypotheses. | Proves `IsCostas examplePerm6`, verifying $\Psi_{A, A}(u, v) \le 1$ for all $(u, v) \ne (0, 0)$ and $\Psi_{A, A}(0, 0) = 6$. | `Papers.arxiv_2506_12559.IsCostas` and `Equiv.Perm (Fin 6)`. | Concrete 0-indexed vector `![2, 1, 5, 3, 4, 0]` corresponds to 1-indexed $[3, 2, 6, 4, 5, 1]$; proved under standard Lean axioms. | `FAITHFUL` |
| Construction 1 (`fca-rev.tex:193-197`) | `Papers.arxiv_2506_12559.IsPrimitiveElement`, `Papers.arxiv_2506_12559.expWelchPerm`, `Papers.arxiv_2506_12559.isCostas_expWelchPerm` | Prime $p$ via `[Fact p.Prime]`, primitive element $\alpha : \mathrm{ZMod}\ p$ (`hα : IsPrimitiveElement α`, i.e. $\mathrm{orderOf}(\alpha) = p - 1$), and shift $c : \mathbb{Z}$ (generalizing $0 \le c \le p - 2$). | Constructs the $(p - 1) \times (p - 1)$ exponential Welch permutation $i \equiv \alpha^{j - 1 + c} \pmod p$ on $\mathrm{Fin}(p - 1)$ and proves `IsCostas (expWelchPerm hα c)`. | Canonical `ZMod p`, `(ZMod p)ˣ`, `orderOf`, and `Equiv.Perm (Fin (p - 1))`. | Modular characterization `expWelchPerm_eq_iff` matches $i \equiv \alpha^{j - 1 + c} \pmod p$; non-vacuous for all primes $p \ge 3$. | `FAITHFUL` |
| Construction 2 (`fca-rev.tex:201-204`) | `Papers.arxiv_2506_12559.logWelchPerm`, `Papers.arxiv_2506_12559.isCostas_logWelchPerm` | Prime $p$ via `[Fact p.Prime]`, primitive element $\alpha : \mathrm{ZMod}\ p$ (`hα : IsPrimitiveElement α`), and shift $c : \mathbb{Z}$. | Constructs the logarithmic Welch permutation $W_1^{\log}(p, \alpha, c)$ characterized by $\alpha^{(i - 1) - c} = j \text{ in } \mathbb{F}_p^\times$ and proves `IsCostas (logWelchPerm hα c)`. | `Papers.arxiv_2506_12559.expWelchPerm` inverse and `ZMod p`. | Characterization `logWelchPerm_eq_iff` and inverse relation `inv_expWelchPerm` match $i \equiv 1 + c + \log_\alpha j \pmod{p - 1}$. | `FAITHFUL` |
| Lemma 1 (`fca-rev.tex:206-214`) | `Papers.arxiv_2506_12559.fixedPoints`, `Papers.arxiv_2506_12559.IsCostas.isAddSidon_fixedPoints`, `Papers.arxiv_2506_12559.card_lt_cilleruelo_of_isAddSidon`, `Papers.arxiv_2506_12559.maxSidonCardIcc_lt_cilleruelo`, `Papers.arxiv_2506_12559.IsCostas.card_fixedPoints_lt` | Positive integer $n \ge 1$ (`hn : 1 ≤ n`) and any Sidon subset $S \subseteq [1, n]$ (`IsAddSidon S`) or Costas array $f : \mathrm{Equiv.Perm}(\mathrm{Fin}\ n)$ (`hf : IsCostas f`). | Proves that fixed points of a Costas array form a Sidon set and that $\lvert S \rvert < n^{1/2} + n^{1/4} + 1/2$, hence $F(n) < n^{1/2} + n^{1/4} + 1/2$ and $\lvert\mathrm{fixedPoints}(f)\rvert < n^{1/2} + n^{1/4} + 1/2$. | Canonical `IsAddSidon` from `PaperLib.Combinatorics.Additive.Sidon`, `Int.maxSidonCardIcc`, and `Real.rpow`. | Guarded $n \ge 1$ so $n^{1/2}, n^{1/4} > 0$; proved unconditionally under standard Lean axioms. | `FAITHFUL` |
| Construction 3 (`fca-rev.tex:221-227`) | `Papers.arxiv_2506_12559.expWelchFamily`, `Papers.arxiv_2506_12559.card_expWelchFamily` | Prime $p > 2$ (`[Fact p.Prime]`, `hp : 2 < p`, generalizing $p \ge 5$). | Defines $\mathcal{W}_p = \{W_1^{\exp}(p, \alpha, 0) : \alpha \text{ primitive in } \mathbb{F}_p\}$ and proves $\lvert\mathcal{W}_p\rvert = \phi(p - 1)$ (`Nat.totient (p - 1)`). | `Finset (Equiv.Perm (Fin (p - 1)))`, `Nat.totient`, and `Papers.arxiv_2506_12559.expWelchPerm`. | Injectivity of $\alpha \mapsto W_1^{\exp}(p, \alpha, 0)$ verified for all primes $p > 2$. | `GENERALIZES` |
| Construction 4 (`fca-rev.tex:229-235`) | `Papers.arxiv_2506_12559.logWelchFamily`, `Papers.arxiv_2506_12559.logWelchFamily_eq_image_inv`, `Papers.arxiv_2506_12559.card_logWelchFamily` | Prime $p > 2$ (`[Fact p.Prime]`, `hp : 2 < p`, generalizing $p \ge 5$). | Defines $\mathcal{W}_p^l = \{W_1^{\log}(p, \alpha, 0) : \alpha \text{ primitive in } \mathbb{F}_p\}$, proves $\mathcal{W}_p^l = (\mathcal{W}_p)^{-1}$, and proves $\lvert\mathcal{W}_p^l\rvert = \phi(p - 1)$. | `Finset (Equiv.Perm (Fin (p - 1)))`, `Nat.totient`, and `Papers.arxiv_2506_12559.logWelchPerm`. | Cardinality $\phi(p - 1)$ and transpose/inverse duality proved for all primes $p > 2$. | `GENERALIZES` |
| Lemma 2 (`fca-rev.tex:241-247`) | `Papers.arxiv_2506_12559.norm_sum_mulChar_eval_poly_le_of_not_exists_C_mul_pow`, `Papers.arxiv_2506_12559.norm_sum_mulChar_eval_poly_le`, `Papers.arxiv_2506_12559.counterexample_weil_bound_unscaled_power_mod_five`, `Papers.arxiv_2506_12559.counterexample_weil_bound_splittingField_power_mod_five` | Prime $p$ (`[Fact p.Prime]`), multiplicative character $\psi : \mathrm{MulChar}(\mathrm{ZMod}\ p)\ \mathbb{C}$ of order $m = \mathrm{orderOf}(\psi) > 1$, polynomial $f \in (\mathrm{ZMod}\ p)[X]$ not of the form $c g^m$ in $\mathbb{F}_p[X]$ (equivalently not an $m$-th power over $\overline{\mathbb{F}_p}[X]$), and scalar $a : \mathrm{ZMod}\ p$. | Proves $\left\Vert\sum_{x \in \mathbb{F}_p} \psi(a f(x))\right\Vert \le (d - 1)\sqrt{p}$, where $d$ is the number of distinct roots of $f$ in `f.SplittingField`, together with $p = 5$ counterexamples to the unscaled statement. | Canonical `MulChar (ZMod p) ℂ`, `Polynomial.SplittingField`, `AlgebraicClosure (ZMod p)`, and complex norm `‖·‖`. | Repaired scalar/algebraic-closure power hypothesis from Lidl–Niederreiter (1997, Theorem 5.41) justified with compiling $p = 5$ counterexamples in `## Formalization Notes`. | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Lemma 3 (`fca-rev.tex:253-260`) | `Papers.arxiv_2506_12559.card_roots_trinomial_le_kelley_owen`, `Papers.arxiv_2506_12559.card_roots_toFinset_trinomial_le_kelley_owen`, `Papers.arxiv_2506_12559.card_roots_trinomial_le_of_gcd_eq_one` | Prime $p$ (`[Fact p.Prime]`), positive exponents $n, s > 0$, and nonzero coefficients $a, b \in \mathbb{F}_p^\times$ (`ha : a ≠ 0`, `hb : b ≠ 0`). | Proves that the number of roots in $\mathbb{F}_p$ of $x^n + a x^s + b$ is at most $\delta \lfloor 1/2 + \sqrt{(p - 1)/\delta}\rfloor$ where $\delta = \gcd(\gcd(n, s), p - 1)$. | Canonical `Polynomial (ZMod p)`, `Polynomial.roots`, `Nat.gcd`, `Nat.floor`, and `Real.sqrt`. | Nonzero division $\delta > 0$ guaranteed since $p \ge 2 \implies p - 1 \ge 1$; proved unconditionally under standard Lean axioms. | `FAITHFUL` |
| Construction 5 (`fca-rev.tex:264-270`) | `Papers.arxiv_2506_12559.powerPerm`, `Papers.arxiv_2506_12559.powerPermFamily`, `Papers.arxiv_2506_12559.card_powerPermFamily` | Prime $p \ge 5$ (`[Fact p.Prime]`, `hp : 5 ≤ p`) and exponents $1 < d \le p - 2$ with $\gcd(d, p - 1) = 1$. | Defines power permutations $i \mapsto i^d \bmod p$ on $\mathrm{Fin}(p - 1)$ and the family $\mathcal{P}_p$, proving $\lvert\mathcal{P}_p\rvert = \phi(p - 1) - 1$. | `Equiv.Perm (Fin (p - 1))`, `Finset`, `Nat.Coprime`, and `Nat.totient`. | Bijectivity of $d \mapsto \mathrm{powerPerm}\ d$ on $\{1 < d < p - 1 : \gcd(d, p - 1) = 1\}$ proved for $p \ge 5$. | `FAITHFUL` |
| Construction 6 (`fca-rev.tex:285-291`) | `Papers.arxiv_2506_12559.expWelchPerm_zero_ne_logWelchPerm_zero`, `Papers.arxiv_2506_12559.disjoint_expWelchFamily_logWelchFamily`, `Papers.arxiv_2506_12559.combinedWelchFamily`, `Papers.arxiv_2506_12559.card_combinedWelchFamily`, `Papers.arxiv_2506_12559.isCostas_of_mem_combinedWelchFamily` | Prime $p > 5$ (`[Fact p.Prime]`, `hp : 5 < p`). | Defines $\mathcal{W}_p^{el} = \mathcal{W}_p \cup \mathcal{W}_p^l$, proves $\mathcal{W}_p \cap \mathcal{W}_p^l = \emptyset$ for $p > 5$, proves $\lvert\mathcal{W}_p^{el}\rvert = 2\phi(p - 1)$, and proves every member is Costas. | `Papers.arxiv_2506_12559.expWelchFamily`, `Papers.arxiv_2506_12559.logWelchFamily`, and `Nat.totient`. | Disjointness of $\mathcal{W}_p$ and $\mathcal{W}_p^l$ holds sharply for $p > 5$ (at $p = 5$, $\alpha = \beta = 2$ has $W_1^{\exp} = W_1^{\log}$). | `FAITHFUL` |
| Settled $\mathcal{W}_p$ bounds (`fca-rev.tex:326`, `697-705`) | `Papers.arxiv_2506_12559.IsSafePrime`, `Papers.arxiv_2506_12559.minPrimeDivHalfPred`, `Papers.arxiv_2506_12559.maxCrossCorrAtV_expWelchFamily_zero`, `Papers.arxiv_2506_12559.crossCorr_expWelchFamily_ne_zero_le`, `Papers.arxiv_2506_12559.maxCrossCorr_expWelchFamily_le_of_isSafePrime`, `Papers.arxiv_2506_12559.maxCrossCorr_expWelchFamily_eq_of_not_isSafePrime` | Prime $p \ge 5$ (`[Fact p.Prime]`, `hp : 5 ≤ p`), with safe-prime split `IsSafePrime p` vs `¬ IsSafePrime p`. | Proves $\max_u \max_{f \ne g \in \mathcal{W}_p} \Psi_{f, g}(u, 0) = (p - 1)/t$, $\Psi_{f, g}(u, v) \le 1 + \lfloor(1 - \frac{2}{p - 1})\sqrt{p}\rfloor$ for $v \ne 0$, and the resulting $\mathcal{C}(\mathcal{W}_p)$ bounds. | `Papers.arxiv_2506_12559.expWelchFamily`, `Nat.minFac`, `Nat.floor`, and `Real.sqrt`. | Both Drakakis et al. (2011) at $v = 0$ and Gómez-Pérez–Winterhof (2020) at $v \ne 0$ are proved from multiplicative character orthogonality and Lemma 2. | `FAITHFUL` |
| Lemma 4 (`fca-rev.tex:375-475`) | `Papers.arxiv_2506_12559.crossCorr_expWelchPerm_logWelchPerm_step_le_kelley_owen`, `Papers.arxiv_2506_12559.crossCorr_expWelchPerm_logWelchPerm_step_le_degree`, `Papers.arxiv_2506_12559.crossCorr_expWelchPerm_logWelchPerm_le`, `Papers.arxiv_2506_12559.crossCorr_logWelchPerm_expWelchPerm_le` | Prime $p$ (`[Fact p.Prime]`), primitive elements $\alpha, \beta : \mathrm{ZMod}\ p$ (`hα : IsPrimitiveElement α`, `hβ : IsPrimitiveElement β`), and arbitrary shifts $u, v : \mathbb{Z}$. | Proves the trinomial reduction $\beta^{-k} t^{\alpha^a} \equiv t + \beta^{1 - v} a \pmod p$, the parametric step-size bounds, and $(\Psi_{f, g}(u, v) : \mathbb{R}) \le 4 p \log_p \alpha + 1$. | `Papers.arxiv_2506_12559.expWelchPerm`, `Papers.arxiv_2506_12559.logWelchPerm`, `ZMod.val`, and `Real.logb`. | Base-$p$ real logarithm `Real.logb p α.val` has base $p \ge 2$ and argument $\alpha.\mathrm{val} \ge 2$ for $p > 2$; proved under standard Lean axioms. | `FAITHFUL` |
| Theorem 1 (`fca-rev.tex:477-490`) | `Papers.arxiv_2506_12559.maxPrimitiveVal`, `Papers.arxiv_2506_12559.maxCrossCorr_combinedWelchFamily_le_of_isSafePrime`, `Papers.arxiv_2506_12559.maxCrossCorr_combinedWelchFamily_le_of_not_isSafePrime` | Prime $p \ge 7$ (`[Fact p.Prime]`, `hp : 7 ≤ p`), split by `IsSafePrime p` vs `¬ IsSafePrime p`. | Proves $\mathcal{C}(\mathcal{W}_p^{el}) \le \max\{4 p \log_p \alpha + 1, 1 + \lfloor(1 - \frac{2}{p - 1})p^{1/2}\rfloor\}$ if $p$ is a safe prime and $\mathcal{C}(\mathcal{W}_p^{el}) \le \max\{4 p \log_p \alpha + 1, \frac{p - 1}{t}\}$ otherwise. | `Papers.arxiv_2506_12559.combinedWelchFamily`, `Papers.arxiv_2506_12559.maxCrossCorr`, `Papers.arxiv_2506_12559.maxPrimitiveVal`, and `Papers.arxiv_2506_12559.minPrimeDivHalfPred`. | Non-vacuous for safe primes ($p = 7, 11, 23, \ldots$) and non-safe primes ($p = 13, 17, 19, \ldots$). | `FAITHFUL` |
| Remark 1 (`fca-rev.tex:492-494`) | `Papers.arxiv_2506_12559.boundedCombinedWelchFamily`, `Papers.arxiv_2506_12559.card_boundedCombinedWelchFamily_bounds`, `Papers.arxiv_2506_12559.maxCrossCorr_boundedCombinedWelchFamily_le_of_isSafePrime`, `Papers.arxiv_2506_12559.maxCrossCorr_boundedCombinedWelchFamily_le_of_not_isSafePrime` | Prime $p \ge 7$ (`[Fact p.Prime]`, `hp : 7 ≤ p`) and generator upper bound $M : \mathbb{N}$ with at least one primitive element $\alpha.\mathrm{val} \le M$. | Defines the subfamily combining $\mathcal{W}_p^l$ with $\{W_1^{\exp}(p, \alpha, 0) : \alpha.\mathrm{val} \le M\}$, proves $\phi(p - 1) < \lvert\mathcal{F}\rvert \le 2\phi(p - 1)$, and proves the Theorem 1 bound with $M$ in place of $\alpha_{\max}$. | `Papers.arxiv_2506_12559.boundedCombinedWelchFamily` and `Real.logb`. | Formalizes both the cardinality bounds and the refined cross-correlation bound used in Table 3. | `FAITHFUL` |
| Construction 7 (`fca-rev.tex:537-543`) | `Papers.arxiv_2506_12559.powerExpWelchFamily`, `Papers.arxiv_2506_12559.card_powerExpWelchFamily` | Prime $p \ge 5$ (`[Fact p.Prime]`, `hp : 5 ≤ p`). | Defines $\mathcal{PW}_p = \mathcal{W}_p \cup \mathcal{P}_p$ and proves $\lvert\mathcal{PW}_p\rvert = 2\phi(p - 1) - 1$. | `Papers.arxiv_2506_12559.expWelchFamily`, `Papers.arxiv_2506_12559.powerPermFamily`, and `Nat.totient`. | Guarded $\phi(p - 1) \ge 2$ for $p \ge 5$ so $2\phi(p - 1) - 1$ never underflows in $\mathbb{N}$. | `FAITHFUL` |
| Lemma 5 (`fca-rev.tex:546-560`) | `Papers.arxiv_2506_12559.expWelchPerm_zero_ne_powerPerm`, `Papers.arxiv_2506_12559.disjoint_expWelchFamily_powerPermFamily` | Prime $p \ge 5$ (`[Fact p.Prime]`, `hp : 5 ≤ p`). | Proves $\mathcal{W}_p \cap \mathcal{P}_p = \emptyset$ (`Disjoint (expWelchFamily p) (powerPermFamily p)`). | `Finset.Disjoint`, `Papers.arxiv_2506_12559.expWelchFamily`, and `Papers.arxiv_2506_12559.powerPermFamily`. | Proved for all primes $p \ge 5$ under standard Lean axioms. | `FAITHFUL` |
| Theorem 2 (`fca-rev.tex:612-635`) | `Papers.arxiv_2506_12559.crossCorr_powerPerm_zero_le`, `Papers.arxiv_2506_12559.maxCrossCorr_powerPermFamily_zero_ne_zero_le` | Prime $p$ (`[Fact p.Prime]`), coprime exponents $\gcd(d_1, p - 1) = \gcd(d_2, p - 1) = 1$, horizontal shift $u = 0$, and nonzero vertical shift $v \ne 0$. | Proves $\Psi_{f, g}(0, v) \le 1/2 + \sqrt{p - 1}$ for every pair of power permutations and for the family maximum over $f, g \in \mathcal{P}_p$ and $v \ne 0$. | `Papers.arxiv_2506_12559.powerPerm`, `Papers.arxiv_2506_12559.powerPermFamily`, and `Real.sqrt`. | Reduces $x^{d_1} \bmod p + v = x^{d_2} \bmod p$ to the trinomial $x^{d_2} - x^{d_1} - v = 0$ in $\mathbb{F}_p$ and applies Lemma 3 with $\gcd(d_1, d_2, p - 1) = 1$. | `FAITHFUL` |
| Lemma 6 (`fca-rev.tex:649-682`) | `Papers.arxiv_2506_12559.crossCorr_powerPerm_expWelchPerm_zero_lt`, `Papers.arxiv_2506_12559.crossCorr_expWelchPerm_powerPerm_zero_lt` | Prime $p$ (`[Fact p.Prime]`), primitive element $\alpha : \mathrm{ZMod}\ p$ (`hα : IsPrimitiveElement α`), coprime exponent $\gcd(d, p - 1) = 1$, arbitrary horizontal shift $u : \mathbb{Z}$, and vertical shift $v = 0$. | Proves $\Psi_{f, g}(u, 0) < (p - 1)^{1/2} + (p - 1)^{1/4} + 1/2$. | `Papers.arxiv_2506_12559.powerPerm`, `Papers.arxiv_2506_12559.expWelchPerm`, `Papers.arxiv_2506_12559.fixedPoints`, and `Real.rpow`. | Raises $x^d = \alpha^{x - 1 + u}$ to $e = d^{-1} \bmod (p - 1)$ to identify coincidences with fixed points of $W_1^{\exp}(p, \alpha^e, u)$ and applies Lemma 1. | `FAITHFUL` |
| Theorem 3 (`fca-rev.tex:685-740`) | `Papers.arxiv_2506_12559.maxCrossCorrAtV_powerExpWelchFamily_zero_le_of_isSafePrime`, `Papers.arxiv_2506_12559.maxCrossCorrAtV_powerExpWelchFamily_zero_eq_of_not_isSafePrime` | Prime $p \ge 5$ (`[Fact p.Prime]`, `hp : 5 ≤ p`), split by `IsSafePrime p` vs `¬ IsSafePrime p`. | Proves that at $v = 0$, $\max_u \max_{f \ne g \in \mathcal{PW}_p} \Psi_{f, g}(u, 0) \le (p - 1)^{1/2} + (p - 1)^{1/4} + 1/2$ if $p$ is a safe prime and equals $(p - 1)/t$ otherwise. | `Papers.arxiv_2506_12559.powerExpWelchFamily`, `Papers.arxiv_2506_12559.maxCrossCorrAtV`, and `Papers.arxiv_2506_12559.minPrimeDivHalfPred`. | Combines Case (i) ($\mathcal{W}_p$), Case (ii) ($\mathcal{P}_p$ at $u = 0$ and $u \ne 0$), and Case (iii) (Lemma 6) with the quartic inequality $(p - 1)^{1/2} + (p - 1)^{1/4} - 1/2 < \sqrt{2(p - 1)} \le (p - 1)/t$ for all non-safe primes $p \ge 13$. | `FAITHFUL` |
| Construction 8 & Theorem 4 (`fca-rev.tex:744-760`) | `Papers.arxiv_2506_12559.powerLogWelchFamily`, `Papers.arxiv_2506_12559.powerLogWelchFamily_eq_image_inv`, `Papers.arxiv_2506_12559.card_powerLogWelchFamily`, `Papers.arxiv_2506_12559.maxCrossCorrAtU_powerLogWelchFamily_zero_le_of_isSafePrime`, `Papers.arxiv_2506_12559.maxCrossCorrAtU_powerLogWelchFamily_zero_eq_of_not_isSafePrime` | Prime $p \ge 5$ (`[Fact p.Prime]`, `hp : 5 ≤ p`), split by `IsSafePrime p` vs `¬ IsSafePrime p`. | Defines $\mathcal{PW}_p^l = \mathcal{W}_p^l \cup \mathcal{P}_p$, proves $\mathcal{PW}_p^l = (\mathcal{PW}_p)^{-1}$ and $\lvert\mathcal{PW}_p^l\rvert = 2\phi(p - 1) - 1$, and proves that at $u = 0$, $\max_v \max_{f \ne g \in \mathcal{PW}_p^l} \Psi_{f, g}(0, v) \le (p - 1)^{1/2} + (p - 1)^{1/4} + 1/2$ if $p$ is a safe prime and equals $(p - 1)/t$ otherwise. | `Papers.arxiv_2506_12559.powerLogWelchFamily`, `Papers.arxiv_2506_12559.maxCrossCorrAtU`, and `Papers.arxiv_2506_12559.minPrimeDivHalfPred`. | Deduces Theorem 4 from Theorem 3 via `powerLogWelchFamily_eq_image_inv` and `maxCrossCorrAtU_image_inv`. | `FAITHFUL` |
