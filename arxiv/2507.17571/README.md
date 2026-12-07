# Bounds and Equivalence of Skew Polycyclic Codes over Finite Fields (`arXiv:2507.17571v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Bounds and Equivalence of Skew Polycyclic Codes over Finite Fields*
- **Author(s)**: Hassan Ou-azzou, Anna-Lena Horlemann, Nuh Aydin
- **Copyright**: Copyright © 2025 Hassan Ou-azzou, Anna-Lena Horlemann, Nuh Aydin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.17571 (`arXiv:2507.17571v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, remarks,
and examples in Sections 2–5 and Appendix Sections 6.1–6.5 of the compiled source
`Version_2.tex` (the compiled LaTeX source file in the
`arXiv:2507.17571v2` archive, lines 1–2491, ignoring trailing uncompiled lines after
`\end{document}`). All 21 submodules live strictly inside `namespace Papers.arxiv_2507_17571`
and are verified with zero `sorry`s strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms or postulates.

Where statements in `arXiv:2507.17571v2` fail as literally written (see [Formalization Notes](#formalization-notes)),
the formalization commits both compiling counterexamples on canonical finite-field carriers and the
sharp repaired theorems.

## Canonical Upstream Carriers

All results are stated directly on canonical shared carriers from `Mathlib`, `TauCeti`, and
`PaperLib`:

- **Linear codes, Singleton bound, constacyclic and rank-metric codes**:
  `PaperLib.InformationTheory.Coding.RankMetric`,
  `PaperLib.InformationTheory.Coding.SingletonBound`,
  `PaperLib.InformationTheory.Coding.ConstacyclicCode` (`TauCeti.LinearCode`,
  `TauCeti.IsMonomialEquivalent`, `TauCeti.IsConstacyclicCode`, `TauCeti.IsCyclicCode`,
  `TauCeti.IsMDS`, `RankMetric.IsLinearConstantRankDistSet`),
  `TauCeti.InformationTheory.Coding.Matrix` (`TauCeti.LinearCode.IsGeneratorMatrix`).
- **Skew polynomial rings and Ore UFD theory**:
  `PaperLib.Algebra.OreExtension.Conjugacy` (`TauCeti.OreExtension σ 0`, `normPower`,
  `skewEval`, `RightDvd`, `LeftDvd`, `divByUnit`, `modByUnit`, `rgcd`, `lclm`, `IsSimilar`,
  `IsIrreducible`, `ore_unique_factorization`, `IsWedderburn`, `mapRingHom`).
- **Finite fields, linearized polynomials, and two-sided ideals**:
  `PaperLib.FieldTheory.Galois.CubicNormTrace`,
  `PaperLib.FieldTheory.Finite.LinearizedPolynomial` (`Polynomial.IsQLinearized`,
  `Polynomial.qLinearizedMap`),
  `PaperLib.FieldTheory.Finite.SubfieldLattice` (`IntermediateField.frobeniusPow`,
  `TauCeti.FiniteField.frobeniusAlgHom_pow_apply`,
  `TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap`),
  `TauCeti.RingTheory.TwoSidedIdeal.Quotient` (`TwoSidedIdeal.span`,
  `TwoSidedIdeal.Quotient`), `Mathlib.FieldTheory.Finite.GaloisField`,
  `Mathlib.FieldTheory.Galois.NormalBasis`, and
  `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs`.

## Section-to-Module Mapping

| Source Section | Module | Summary of Formalized Content |
| :--- | :--- | :--- |
| §2.1, §2.3 | `Papers/arxiv_2507_17571/MetricCodes.lean` | Hamming and rank metrics, Singleton bound (Thm. 2.3), matrix isomorphism (Def. 2.4), MRD predicates, and Schur product. |
| §2.1 | `Papers/arxiv_2507_17571/RankSingleton.lean` | $\mathrm{GL}_n(F)$ action, Proposition 2.6, both halves of the Rank-Singleton bound (Thm. 2.5), and Hamming/rank code equivalence (Def. 2.7). |
| §2.2 | `Papers/arxiv_2507_17571/SkewPolynomials.lean` | `SkewPoly σ`, $q$-integers, norm-power identities (Defs. 2.8, 2.13), center (Prop. 2.9), PID, coprimality (Defs. 2.10–2.11), and Ore UFD (Thm. 2.12). |
| §2.2 | `Papers/arxiv_2507_17571/SkewExponents.lean` | Vanishing sets, minimal-polynomial linear-factor decompositions, W-polynomials, $P$-independence, and right/left exponents (Defs. 2.15–2.17). |
| §2.2 | `Papers/arxiv_2507_17571/LinearizedSkew.lean` | Ring of $(p^r)$-linearized polynomials and ring/algebra isomorphism $\Lambda : F[x; \sigma] \simeq \mathcal{L}_{q, \sigma}[x]$ (Rem. 2.14). |
| §2.2–§2.3 | `Papers/arxiv_2507_17571/LinearizedQuotients.lean` | Two-sided and left-module quotient isomorphisms between skew and linearized polynomials (Rems. 2.14 & 2.23(3)). |
| §2.3 | `Papers/arxiv_2507_17571/SkewPolycyclicCodes.lean` | Right/left skew polycyclic shifts, trinomial and constacyclic codes, generator bases and matrices, and central moduli (Def. 2.18, Rem. 2.19, Thms. 2.20–2.21, Cor. 2.22). |
| §3.0–§3.2 | `Papers/arxiv_2507_17571/SkewRootsMatrix.lean` | $\beta$-defining sets, Artin–Dedekind Wronskians, and Roos parity-check matrices (Def. 3.2, Lem. 3.3). |
| §3.1–§3.3 | `Papers/arxiv_2507_17571/ExtensionCodes.lean` | Normal-basis decompositions of $x^n - 1$ and $x^n - N_n^\sigma(\gamma)$ (Rem. 3.1), extension-code lifts, and Hartmann–Tzeng Wronskians. |
| §3.1–§3.2 | `Papers/arxiv_2507_17571/RoosBounds.lean` | Skew Roos, BCH, and Hartmann–Tzeng Hamming and rank bounds (Thms. 3.4 & 3.6, Rem. 3.7, Cors. 3.5 & 3.8) and finite-field $j < r$ counterexample. |
| §3.3 | `Papers/arxiv_2507_17571/MuClosedCodes.lean` | Equivariant root invariance, $\mu$-coset minimal polynomials, $\mu$-closed sets, and base-ring descent (Lem. 3.9, Prop. 3.10, Def. 3.11, Prop. 3.12). |
| §3.3 | `Papers/arxiv_2507_17571/SkewMRDCodes.lean` | End-to-end repaired MRD criteria, $\mu$-closed MRD construction, concrete $\mathbb{F}_{2^6}/\mathbb{F}_{2^3}/\mathbb{F}_2$ tower witnesses (Prop. 3.13), and Example 3.15 analysis. |
| §4.0, §6.1 | `Papers/arxiv_2507_17571/PetitIsometry.lean` | Scaling automorphisms $\tilde{\Psi}_\alpha$, Petit quotient multiplication, isometries, and code transport (Def. 4.1, Prop. 4.2, §6.1). |
| §4.0–§4.3 | `Papers/arxiv_2507_17571/ScaleQuotientIso.lean` | Rank-metric Petit scaling isometries, norm-power homomorphisms, and cyclic product coset bijection ($m = 2$). |
| §4.1 | `Papers/arxiv_2507_17571/HammingTrinomialEquiv.lean` | Hamming $(n, \ell, \sigma)$-equivalence characterizations, orbit counts, representatives, and constacyclic reduction (Def. 4.3, Rem. 4.4, Thm. 4.5, Rem. 4.6, Cor. 4.7, Thm. 4.8, Prop. 4.9). |
| §4.2, §6.2–§6.5 | `Papers/arxiv_2507_17571/RankTrinomialEquiv.lean` | Rank $(n, \ell, \sigma, F_0)$-equivalence over general and fixed subfields, sharp $(n', d_0', d_\ell', d')$ parametrization, and constacyclic reduction (Def. 4.10, Thm. 4.11, Cors. 4.12–4.13, Thm. 4.14, Prop. 4.15, Rem. 4.16, App. Prop. 6.1). |
| §4.3 | `Papers/arxiv_2507_17571/HammingPolycyclicEquiv.lean` | General $m$-support Hamming $(n, \sigma)$-equivalence, orbit counts, and sharp cumulative-lcm parametrization (Def. 4.17, Rem. 4.18, Lem. 4.19, Thm. 4.20, Cor. 4.21). |
| §4.3 | `Papers/arxiv_2507_17571/RankPolycyclicEquiv.lean` | General $m$-support rank $(n, \sigma, F_0)$-equivalence over general and fixed subfields and sharp parametrization (Def. 4.22, Thm. 4.23, Cors. 4.24–4.25). |
| §5.0–§5.1 | `Papers/arxiv_2507_17571/Examples.lean` | General `GaloisField` Frobenius, fixed-subfield, and quotient-counting bridges plus Hamming equivalence over $\mathbb{F}_4$ (Example 5.1). |
| §5.1 | `Papers/arxiv_2507_17571/HammingExamples.lean` | Hamming equivalence classifications, unique coset representatives, and counterexamples over $\mathbb{F}_8$ and $\mathbb{F}_9$ (Examples 5.2–5.3 & Remark 4.6 witness). |
| §5.2 | `Papers/arxiv_2507_17571/RankExamples.lean` | Rank equivalence classifications, unique coset representatives, and counterexamples over $\mathbb{F}_{2^s}$ (Example 5.4). |

## Formalization Notes

This section records verified mathematical discrepancies found while formalizing the compiled
source `Version_2.tex` (`arXiv:2507.17571v2`, lines 1–2491) of
Hassan Ou-azzou, Anna-Lena Horlemann, and Nuh Aydin, *Bounds and Equivalence of Skew Polycyclic
Codes over Finite Fields*. Each entry cites the exact compiled location in `arXiv:2507.17571v2`,
summarizes the discrepancy, and identifies both the compiling Lean counterexample and the sharp
repaired theorem in `Papers/arxiv_2507_17571/`.

### 1. Remark 2.14 (`Version_2.tex:468–485`) & Remark 2.23(3) Notation for Linearized Skew Polynomials

- **Source location**: `arXiv:2507.17571v2`, Section 2.2, Remark 2.14 (`Version_2.tex`, lines
  468–485) and Section 2.3, Remark 2.23(3) (`Version_2.tex`, line 825).
- **Discrepancy**:
  1. Lines 471, 477, 481, and 484 (and line 825) define $\mathcal{L}_{q,\sigma}[x]$ and $\Lambda$
     using $q_0^i$ (where $q_0 = |F^\sigma|$) and write $x^{q_0^\mu} - x$ and $f(x^{q_0})$,
     implicitly assuming $\sigma(a) = a^{q_0}$. Whenever $\sigma(a) = a^{p^r}$ with $p^r \ne q_0$
     (e.g. $\mathbb{F}_8$ with $r = 2$, $\sigma(a) = a^4$, $q_0 = 2$, $\mu = 3$), the literal map
     $x^i \mapsto x^{q_0^i}$ fails the Ore relation $x \cdot a = \sigma(a) x$, and
     $\Lambda(x^\mu - 1) = x^{(p^r)^\mu} - x \ne x^{q_0^\mu} - x$.
  2. Lines 483–484 state that any $f \in \mathbb{F}_{q_0}[x, \sigma]$ of degree $\mu$ generates a
     two-sided ideal giving a ring isomorphism
     $\mathbb{F}_q[x; \sigma]/\langle f(x)\rangle \cong \mathcal{L}_{q,\sigma}[x]/\langle f(x^{q_0})\rangle$.
     In fact, $\mathbb{F}_{q_0}$-coefficients alone do not make $f$ central (nor ensure
     $\langle f \rangle$ is proper), so the ring isomorphism requires two-sided ideals
     (guaranteed when $f$ is central or invariant), while general $f$ yield left-module quotient
     isomorphisms.
- **Lean counterexamples** (`Papers/arxiv_2507_17571/LinearizedQuotients.lean`):
  - `gf8_remark_2_14_q0_vs_pr_counterexample` over `GaloisField 2 3` ($r = 2$, $\sigma(a) = a^4$,
    order $\mu = 3$, fixed subfield $\mathbb{F}_2$ of size $q_0 = 2$) shows that
    $(x^2) \circ (a x) \ne (\sigma(a) x) \circ (x^2)$ for some $a \in \mathbb{F}_8$ and
    $x^{2^3} - x \ne \Lambda(x^3 - 1) = x^{64} - x$.
  - `gf4_trinomial_noncentral_unit_twoSided` over `GaloisField 2 2` ($\sigma(a) = a^2$, $\mu = 2$)
    shows $f = x^2 + x + 1 \in \mathbb{F}_2[x; \sigma]$ is non-central and generates the unit
    two-sided ideal `TwoSidedIdeal.span {f} = ⊤`.
- **Repaired declarations** (`Papers/arxiv_2507_17571/LinearizedSkew.lean`, `LinearizedQuotients.lean`):
  - `LinearizedSkewPoly`, `skewToLinearized`, `skewToLinearizedEquiv`, and
    `skewToLinearizedAlgEquiv` formalize $(p^r)$-linearized polynomials and $\Lambda$.
  - `skewPolyQuotTwoSidedEquivLinearized`, `skewPolyQuotTwoSidedAlgEquivLinearized`, and
    `skewPolyQuotXSubOneEquivLinearized` formalize two-sided ring/algebra quotients, while
    `skewPolyLeftQuotEquivLinearized` and `skewPolyLeftQuotEquivLinearized_smul` formalize the
    left-module quotient isomorphism for arbitrary $f$.

### 2. Theorems 3.4 & 3.6 Column Index Upper Bound

- **Source location**: `arXiv:2507.17571v2`, Section 3.1, Theorem 3.4 (`Version_2.tex`, lines
  918–920) and Section 3.2, Theorem 3.6 (`Version_2.tex`, lines 978–979).
- **Discrepancy**: Both theorem statements introduce $k_0 < k_1 < \cdots < k_r$ with
  $k_r - k_0 \le \delta + r - 2$ and then write the root-membership condition over
  $j = 0, \ldots, r - 1$ instead of $j = 0, \ldots, r$. As in Lemma 3.3 (`Version_2.tex`, lines
  898–902) and Theorem 3.6's own proof (`Version_2.tex`, lines 983, 993), all $r + 1$ columns
  $j \in \{0, \ldots, r\}$ are required: omitting $j = r$ leaves $k_r$ unconstrained, and even
  with $k_r$ constrained by $k_r - k_0 \le \delta + r - 2$, $r$ columns only enforce distance
  $\delta + r - 1$.
- **Lean counterexample** (`Papers/arxiv_2507_17571/RoosBounds.lean`):
  - `roos_j_lt_r_counterexample_gf4` constructs a concrete code over `GaloisField 2 2` / `ZMod 2`
    with $e = n = 2$, $\delta = 2$, $r = 1$, $k = (0, 1)$, and $g = x - \beta \mid_r x^2 - 1$
    satisfying every standing hypothesis and the literal $j < r$ condition, yet having
    $d_H(C_g) = d_R(C_g) = 2 < 3 = \delta + r$.
- **Repaired theorems** (`Papers/arxiv_2507_17571/RoosBounds.lean`):
  - `minHammingDist_ge_roos`, `minHammingDist_extensionCode_ge_roos`, `minRankDist_ge_roos`, and
    `minRankDist_extensionCode_ge_roos` formalize the sharp bounds over `j : Fin (r + 1)`
    ($j = 0, \ldots, r$).

### 3. Pre-Proposition 3.13 Remark, Proposition 3.13, and Example 3.15

- **Source location**: `arXiv:2507.17571v2`, Section 3.3 (`Version_2.tex`, line 1137), Proposition
  3.13 (`Version_2.tex`, lines 1139–1143), and Example 3.15 (`Version_2.tex`, lines 1162–1181).
- **Discrepancy**:
  1. Line 1137 states that any right divisor $g \mid_r f$ in $\mathbb{F}_q[x; \sigma]$ is the
     minimal polynomial of $T_\beta(g)$. This holds only when every right root of $g$ in the
     splitting field lies in the $\sigma$-conjugacy orbit of $\beta$ (i.e., when $f$ itself splits
     into $\sigma$-conjugates of $\beta$); in general, $g$ can have roots outside that orbit.
  2. Proposition 3.13 states $\delta + r \le d_R(C) \le |S_{T_\beta(g)}| + 1$ and concludes that
     $|S_{T_\beta(g)}| = \delta + r - 1$ implies $C$ is an MRD code. Because
     $|T_\beta(g)| = m |S_{T_\beta(g)}|$ where $m = e / \mu$ (Proposition 3.12), the degree-based
     Rank-Singleton bound yields
     $d_R(C) \le \min(m |S_{T_\beta(g)}|, \lfloor m \mu |S_{T_\beta(g)}| / n \rfloor) + 1$,
     missing the factor $m$ in the first term when $m > 1$ and $n < e$. In particular, when
     $m > 1$ and $n < e$, $|S_{T_\beta(g)}| = \delta + r - 1$ does not imply that $C$ is MRD.
  3. In Example 3.15 ($q = 2^6$, $n = 10$, $\mu = 6$, $e = 12$, $m = 2$,
     $T_\beta(g) = \{2, 3, 8, 9\}$, $|S_{T_\beta(g)}| = 2$, $\deg(g) = 4$,
     $\dim_{\mathbb{F}_{2^6}}(C) = 6$), the text states that $T_\beta(g)$ satisfies Theorem 3.4
     and Theorem 3.6 with $a = 2, b = 1, \delta = 3, r = 1$ and that $C$ is a $[10, 6, 4]_{2^6}$
     rank-metric code over $\mathbb{F}_2$. Neither holds: no Roos parameters $(a, b, k_0, k_1)$ with
     $\gcd(b, 12) = 1$, $k_0 < k_1$, and $k_1 - k_0 \le 2$ embed into $\{2, 3, 8, 9\} \pmod{12}$,
     and by the Rank-Singleton bound (Theorem 2.5), $\dim_{\mathbb{F}_2}(C) = 36 \le 10(6 - d_R(C) +
     1)$ forces $d_R(C) \le 3 < 4$.
- **Lean counterexamples** (`Papers/arxiv_2507_17571/SkewMRDCodes.lean`):
  - `not_eq_minimalPolySet_betaDefiningSet_gf8` constructs $g = x - 1 \mid_r x^3 - 1$ over
    `GaloisField 2 3` / `ZMod 2` ($m = 1, n = \mu = e = 3$) with $T_\beta(g) = \emptyset$ and
    $m_{T_\beta(g)} = 1 \ne g$.
  - `not_isMRD_of_muCosetReps_of_m_gt_one` and its unconditional concrete instantiation
    `not_isMRD_gf64_len4_counterexample` over $\mathbb{F}_2 \subseteq \mathbb{F}_{2^3} \subseteq
    \mathbb{F}_{2^6}$ construct an $m = 2, \mu = 3, e = 6, n = 4$ code $C_{g_K}$ with $f_K(0) \ne 0$,
    $\mathrm{rexp}(f_K) = 6$, $g_K = m_{T_\beta(\widehat{g}_K)}$, $|S_{T_\beta}| = 1 = \delta +
    r - 1$ ($\delta = 2, r = 0$), and $d_R(C_{g_K}) = 2$ that is not MRD.
  - `not_exists_roos_params_example_3_15` refutes existence of the Roos parameter triple in
    Example 3.15, and `example_3_15_params_n10_e12` verifies $|S_{T_\beta(g)}| + 1 = 3 < 4 =
    \delta + r$.
  - `not_minRankDist_ge_four_gf64_len10_dim6` proves $d_R(C) \le 3$ and $\neg (4 \le d_R(C))$
    for every $[10, 6]$ linear code over any degree-$6$ field extension $K / F$.
- **Repaired theorems** (`Papers/arxiv_2507_17571/SkewMRDCodes.lean`):
  - `minRankDist_roos_sandwich_of_betaDefiningSet` proves the sharp bound
    $\delta + r \le d_R(C_{g_K}) \le \min(m |S_T|, \lfloor m \mu |S_T| / n \rfloor) + 1$.
  - `isMRD_roos_of_le_finrank`, `isMRD_roos_of_m_eq_one`, `isMRD_roos_of_len_eq_mul_finrank`, and
    `existsUnique_mrd_code_of_muClosed_subset` establish the sharp MRD criteria when $n \le [K : F]$
    (with $m |S_T| = \delta + r - 1$, in particular $m = 1$) and at full length $n = m [K : F]$
    (with $|S_T| = \delta + r - 1$), concretely witnessed at $n = 6$ in `exists_mrd_code_gf64_len6`.

### 4. Remark 4.6 on Central Trinomial Class Counts

- **Source location**: `arXiv:2507.17571v2`, Section 4.1, Remark 4.6 (`Version_2.tex`, lines
  1549–1556).
- **Discrepancy**: For central trinomials ($\mu \mid n$, $\mu \mid \ell$, and $a_0, a_\ell, b_0,
  b_\ell \in (F^\sigma)^\times$) under Definition 4.3 ($\alpha \in F^\times$), Remark 4.6 gives
  the number of Hamming $(n, \ell, \sigma)$-equivalence classes on $(F^\sigma)^\times \times
  (F^\sigma)^\times$ as `centralTrinomialClassCount q₀ n ℓ` ($q_0 = |F^\sigma|$). Because
  $N_n^\sigma(\xi) = \zeta^{n/\mu}$ and $N_{n-\ell}^\sigma(\sigma^\ell(\xi)) =
  \zeta^{(n-\ell)/\mu}$ where $\zeta = N_\mu^\sigma(\xi)$ generates $(F^\sigma)^\times$, scaling
  by all $\alpha \in F^\times$ yields `centralTrinomialClassCount q₀ (n / μ) (ℓ / μ)` classes
  (the unscaled formula with $n, \ell$ applies only when $\alpha$ is restricted to
  $(F^\sigma)^\times$).
- **Lean counterexamples**:
  - `remark_4_6_central_count_mismatch` (`Papers/arxiv_2507_17571/HammingTrinomialEquiv.lean`)
    evaluates the two counts at $q_0 = 3, \mu = 2, n = 4, \ell = 2$ ($4$ vs. $2$).
  - `remark_4_6_galoisField_3_2_equiv` (`Papers/arxiv_2507_17571/HammingExamples.lean`)
    constructs the explicit Hamming $(4, 2, \sigma)$-equivalence between $(1, 1)$ and $(1, -1)$
    over `GaloisField 3 2`.
- **Repaired theorem** (`Papers/arxiv_2507_17571/HammingTrinomialEquiv.lean`):
  - `card_quotient_centralTrinomial_of_full_norm` proves that under $\alpha \in F^\times$ scaling,
    the induced quotient has cardinality `centralTrinomialClassCount q₀ (n / μ) (ℓ / μ)`.

### 5. Theorem 4.14 and Appendix §6.3 Representative Bounds

- **Source location**: `arXiv:2507.17571v2`, Section 4.2, Theorem 4.14 (`Version_2.tex`, line
  1774) and Appendix Section 6.3 (`Version_2.tex`, lines 2407–2410).
- **Discrepancy**: Theorem 4.14 lists coset representatives $(\xi^{i + h n'}, \xi^j)$ with
  $0 \le i < d_0$, $0 \le j < d_\ell$, and $0 \le h < n'^2 d$ where
  $d_i = \gcd([n - i]_r, q' - 1)$, $n' = (q - 1) / (q' - 1)$, and
  $d = \gcd((q' - 1)/d_0, (q' - 1)/d_\ell)$. This omits the $n'$ factor in the upper bounds for
  $i$ and $j$, omits the $[n]_r$ factor multiplying $h n'$ in the first exponent, and exchanges the
  ranges so $h$ runs up to $n'^2 d$ instead of $d$.
- **Lean counterexample** (`Papers/arxiv_2507_17571/RankTrinomialEquiv.lean`):
  - `not_injective_paperRankClassFormula_q4_q'2` shows that at $q = 4, q' = 2$ ($n' = 3$,
    $d_0 = d_\ell = d = 1$), all $9$ tuples in the stated range map to $(1, 1)$ and miss the
    remaining $8$ equivalence classes.
- **Repaired theorem** (`Papers/arxiv_2507_17571/RankTrinomialEquiv.lean`):
  - `existsUnique_rankTrinomialEquiv_rep` establishes the exact bijective representative family
    $(\xi^{i + h n' [n]_r}, \xi^j)$ for $0 \le i < n' d_0'$, $0 \le j < n' d_\ell'$, and
    $0 \le h < d'$.

### 6. Corollary 4.21(2) and Corollary 4.25(2) for General Support Size $m \ge 3$

- **Source location**: `arXiv:2507.17571v2`, Section 4.3, Corollary 4.21(2)
  (`Version_2.tex`, line 1985) and Corollary 4.25(2) (`Version_2.tex`, line 2073).
- **Discrepancy**: For $m$-sparse polycyclic codes with support $S = \{i_0 < \cdots < i_{m-1}\}$,
  both corollaries parametrize representatives using a single global $d$ and constant coordinate
  bounds $k_j \le \gcd(n - i_j, q - 1)$ (or $\gcd(n - i_j, q_0 - 1)$), omitting $[n - i_j]_r$,
  $q' - 1$, $n'$, and the cumulative-lcm dependencies between coordinates. For $m \ge 3$, these
  ranges fail to cover all equivalence classes.
- **Lean counterexamples**:
  - `cor4_21_paper_formula_fails` (`Papers/arxiv_2507_17571/HammingPolycyclicEquiv.lean`)
    constructs explicit counterexamples at $q = 8, p = 2, r = 1, n = 6, S = \{0, 1, 2\}$ (true
    class count $49$ vs. at most $8$ / $7$ representatives, missing $(\xi^2, 1, 1, 0, 0, 0)$ and
    $(1, 1, \xi, 0, 0, 0)$).
  - `cor4_25_paper_formula_fails` (`Papers/arxiv_2507_17571/RankPolycyclicEquiv.lean`) constructs
    counterexamples at $(q, q') = (8, 2)$ (true count $343$, missing $(\xi^2, 1, 1, 0, 0, 0)$)
    and $(q, q', p, r) = (16, 4, 2, 2)$ (true count $1125$, missing $(1, 1, \xi^5, 0, 0, 0)$).
- **Repaired theorems**:
  - `existsUnique_hammingPolycyclicEquiv_rep` (`Papers/arxiv_2507_17571/HammingPolycyclicEquiv.lean`)
    and `existsUnique_rankPolycyclicEquiv_rep` (`Papers/arxiv_2507_17571/RankPolycyclicEquiv.lean`)
    prove bijective parametrizations for all $m \ge 0$ via cumulative-lcm bounds
    $L_j = \mathrm{lcm}_{u < j} (M / \gcd(B_u, M))$ and $D_j = \gcd(L_j B_j, M)$ (scaled by $n'$
    in the rank case).

### 7. Example 5.2 Cases 2(a) and 2(c) over $\mathbb{F}_8$

- **Source location**: `arXiv:2507.17571v2`, Section 5.1, Example 5.2 Case 2 (`Version_2.tex`,
  lines 2176–2181).
- **Discrepancy**:
  1. Case 2(a) (line 2176) deduces $\gcd([n - \ell]_2, 7) = 1$ from $\gcd(n, 3) = \gcd(n, \ell)
     = 1$, which fails whenever $3 \mid n - \ell$ (e.g., $n = 4, \ell = 1$).
  2. Case 2(c) (line 2180) assumes $\gcd(n, 3) = 1$ and $\gcd(n, \ell) = 3$, which is impossible
     since $\gcd(n, \ell) \mid n$.
- **Lean counterexamples** (`Papers/arxiv_2507_17571/HammingExamples.lean`):
  - `example5_2_case2a_counterexample` over `GaloisField 2 3` at $n = 4, \ell = 1$ shows
    $\gcd([4 - 1]_2, 7) = 7 \ne 1$ and proves $(1, \xi)$ is not equivalent to
    $(\xi^{i [4]_2}, 1)$ for any $i$.
  - `example5_2_case2c_vacuous` proves $\gcd(n, 3) = 1 \implies \gcd(n, \ell) \ne 3$.
- **Repaired statements** (`Papers/arxiv_2507_17571/HammingExamples.lean`):
  - `example5_2_class_counts`, `example5_2_galoisField_quotient_card`, and
    `example5_2_galoisField_reps` determine the exact class counts and unique representatives in
    terms of $n \bmod 3$ and $(n - \ell) \bmod 3$.

### 8. Example 5.3 Cases (1) and (2) over $\mathbb{F}_9$

- **Source location**: `arXiv:2507.17571v2`, Section 5.1, Example 5.3 (`Version_2.tex`, lines
  2212–2225).
- **Discrepancy**:
  1. Case (1) (line 2212) asserts that when $n$ and $\ell$ are odd, $\gcd([n - \ell]_1, 8) = 1$
     (and lines 2213–2214 give $d_0 = 3, d_\ell = 1$). Because $n$ and $\ell$ are both odd,
     $n - \ell$ is even, so $\gcd([n - \ell]_1, 8) \in \{4, 8\}$; in particular $N$ is $8$ and the
     constant-$x^\ell$-coefficient representatives $x^n - x^\ell - \xi^{i [n]_1}$ miss classes.
  2. Case (2) (line 2221) gives $N = 16$ and $d = 4$ when $n \equiv n - \ell \equiv 2 \pmod 4$;
     actually $\gcd([n]_1, 8) = \gcd([n - \ell]_1, 8) = 4$, so $d = \gcd(8/4, 8/4) = 2$ and
     $N = 8^2 / \mathrm{lcm}(2, 2) = 32$.
- **Lean counterexamples** (`Papers/arxiv_2507_17571/HammingExamples.lean`):
  - `example5_3_errata_counterexamples` proves $\gcd([n - \ell]_1, 8) \ne 1$ for all odd
    $\ell < n$, refutes equivalence of $(1, \xi)$ to $(\xi^{i [n]_1}, 1)$ at $(n, \ell) = (5, 1)$
    and $(3, 1)$ over `GaloisField 3 2`, and proves that at $n = 6, \ell = 4$ the quotient
    cardinality is $32 \ne 16$ with $d = 2$.
- **Repaired statements** (`Papers/arxiv_2507_17571/HammingExamples.lean`):
  - `example5_3_gcd_qInt_eight`, `example5_3_subcases`, `example5_3_galoisField_quotient_card`,
    and `example5_3_galoisField_reps`.

### 9. Example 5.4 Cases (2), (3)(a), and (3)(b) over $\mathbb{F}_{2^s}$

- **Source location**: `arXiv:2507.17571v2`, Section 5.2, Example 5.4 (`Version_2.tex`, lines
  2254–2280).
- **Discrepancy**:
  1. Case (2) (lines 2254–2261) assumes $\gcd(r, s) = l \ne 1$ and $n, \ell$ even, and deduces
     $\gcd(n, 2^l - 1) = \gcd(n - \ell, 2^l - 1) = 1$, $N = (2^s - 1)^2 / (2^l - 1)$, and
     representatives $x^n - x^\ell - \xi^{h n'}$. Evenness of $n, \ell$ does not ensure
     coprimality with $2^l - 1$ (e.g. $s = 4, r = 2, l = 2, n = 12, \ell = 6$), and even when
     $d_0 = d_\ell = 1$ ($s = 4, r = 2, n = 4, \ell = 2$), Theorem 4.14 requires $0 \le i, j < n'$,
     so fixing the $x^\ell$ coefficient at $1$ misses $(1, \xi)$.
  2. Case (3)(a) (lines 2267–2273) assumes $n, \ell$ odd and $\gcd(n, 2^l - 1) = 1$ and deduces
     $d_\ell = \gcd(n - \ell, 2^l - 1) = 1$, $d = 2^l - 1$, and representatives
     $x^n - x^\ell - \xi^{h n'}$. Since $n$ and $\ell$ are odd, $n - \ell$ is even and need not be
     coprime to $2^l - 1$ (e.g. $s = 4, r = 2, n = 7, \ell = 1$ has $d_\ell = 3, d = 1$, although
     the count $N = (2^s - 1)^2 / (2^l - 1)$ still holds whenever $\gcd(n, 2^l - 1) = 1$); even
     when $d_0 = d_\ell = 1$ ($n = 5, \ell = 3$), fixing the $x^\ell$ coefficient at $1$ misses
     $(1, \xi)$.
  3. Case (3)(b) (lines 2274–2280) writes "$2^\ell - 1$ is a multiple of $n$" (the divisibility
     condition needed for $d_0 = 2^l - 1$ is $2^l - 1 \mid n$), states $d_\ell = 1$ unconditionally
     for odd $n, \ell$ (which fails e.g. at $s = 4, r = 2, n = 9, \ell = 3$ where $d_\ell = 3$ and
     $N = 225 \ne 75$), and lists only $d_0 n'^2$ representatives
     $x^n - x^\ell - \xi^{i + h n'}$ ($0 \le i < d_0$, $j = 0$, $0 \le h < n'^2$) rather than the
     full $(n' d_0) \cdot n' = (2^s - 1)^2 / (2^l - 1)$ representative family
     $x^n - \xi^j x^\ell - \xi^i$ ($0 \le i < n' d_0$, $0 \le j < n'$).
- **Lean counterexamples** (`Papers/arxiv_2507_17571/RankExamples.lean`):
  - `example5_4_case2_counterexample` over `GaloisField 2 4` shows $N = 225 \ne 75$ at
    $n = 12, \ell = 6$ and shows $(1, \xi)$ is not equivalent to $(\xi^{5h}, 1)$ at $n = 4,
    \ell = 2$.
  - `example5_4_case3a_counterexample` over `GaloisField 2 4` shows $d_\ell = 3 \ne 1$,
    $d = 1 \ne 3$ at $n = 7, \ell = 1$, and shows $(1, \xi)$ is not equivalent to $(\xi^{5h}, 1)$
    at both $(7, 1)$ and $(5, 3)$.
  - `example5_4_case3b_d_ell_counterexample` over `GaloisField 2 4` shows $d_\ell = 3 \ne 1$ and
    $N = 225 \ne 75$ at $n = 9, \ell = 3$ ($3 \mid 9$).
  - `example5_4_case3b_counterexample` over `GaloisField 2 8` ($l = 4, 2^l - 1 = 15, n' = 17$) at
    $n = 3, \ell = 1$ ($3 \mid 15$) proves $d_0 = 3 \ne 15$, $d = 5 \ne 1$, and true quotient
    cardinality $4335 > 3 \cdot 17^2 = 867$.
- **Repaired statements**:
  - `example5_4_coprime`, `example5_4_case3a_count_unconditional`, `example5_4_multiple`,
    `example5_4_galoisField_quotient_counts`, and `example5_4_galoisField_reps`
    (`Papers/arxiv_2507_17571/RankExamples.lean`), together with `existsUnique_rankTrinomialEquiv_rep`
    (`Papers/arxiv_2507_17571/RankTrinomialEquiv.lean`).
