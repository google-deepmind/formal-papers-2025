# Modular Properties of Non-Principal and Non-Coprincipal Admissible $C_2^{(1)}$-Modules of Integer Level (`arXiv:2512.10556`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Minoru Wakimoto's preprint on the modular transformation properties under $\Gamma_0(2) \subset \mathrm{SL}(2, \mathbb{Z})$ of non-principal, non-coprincipal admissible $C_2^{(1)}$-module characters of integer level $K \ge -1$ and their minimal quantum Hamiltonian reductions.

All definitions, lemmas, propositions, remarks, both main $\Gamma_0(2)$-invariance theorems, and eight formalization notes counterexamples are proved completely without `sorry` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All theorem, proposition, lemma, equation, and line references below refer to the compiled source `C2admissible.tex` of Minoru Wakimoto, *"A note on modular properties of non-principal and non-coprincipal admissible $C^{(1)}_2$-modules of integer level"* (`arXiv:2512.10556v1`, submitted 2025-12-11). Every discrepancy below is witnessed by a compiling, `sorry`-free counterexample theorem proved under standard Lean axioms in `Papers/arxiv_2512_10556/ErrataCounterexamples.lean` or `Papers/arxiv_2512_10556/ErrataCounterexamplesQHR.lean`.

---

### 1. Omitted Kac Normalization $(\Lambda \mid \Lambda_0) = 0$ in Lemma 2.1(3) and Proposition 2.1(2)

- **Location**: Lemma 2.1(3) (`C2admissible.tex`, L409–L455) and Proposition 2.1(2) (`C2admissible.tex`, L661–L689).
- **Printed statement**: Gives $\Lambda + \rho = (K + 3)\Lambda_0 + \frac{n_1}{2}\alpha_1 + \frac{n_2}{2}(\alpha_1 + \alpha_2)$ as a strict equality in $\widehat{\mathfrak{h}}^*$ for any $\Lambda \in P_K^+(S_{(u)}^\vee)$.
- **Note**: The pairing conditions $\langle \Lambda + \rho, \alpha^\vee \rangle$ fix $\Lambda + \rho$ only modulo $\mathbb{C}\delta$ (the imaginary root), unless the standard Kac normalization $(\Lambda \mid \Lambda_0) = 0$ is imposed. Without this normalization, adding any nonzero multiple $c\delta$ preserves all coroot pairings and level $K$ while shifting the $\delta$-coefficient.
- **Formalization**: State the exact identity $\Lambda + \rho = (K + 3)\Lambda_0 + \frac{n_1}{2}\alpha_1 + \frac{n_2}{2}(\alpha_1 + \alpha_2) + (\Lambda \mid \Lambda_0)\delta$, which reduces to the printed formula whenever $(\Lambda \mid \Lambda_0) = 0$ (`C2AffineRootSystem.lean`).
- **Formal counterexample**: `erratum_lemma_2_1_missing_normalization` (`ErrataCounterexamples.lean`) constructs an explicit weight $\Lambda = \Lambda_{1,2}^{[-1]} + \delta$ satisfying all coroot/level conditions of Lemma 2.1(3) that differs from the printed RHS.

---

### 2. Missing Factor $u$ in Proposition 2.1(3)

- **Location**: Proposition 2.1(3) (`C2admissible.tex`, L690–L698, specifically L695).
- **Printed statement**: Asserts that if $\Lambda_{n_1,n_2}^{[K]} \in P_K^+(S_{(u)}^\vee)$, then $\Lambda_{2u(K+3)-n_1,\, 2(K+3)-n_2}^{[K]} \in P_K^+(S_{(u)}^\vee)$.
- **Note**: The second subscript `2(K+3) - n_2` is missing the factor $u$; the simultaneous reflection of both coordinates is $\Lambda_{2u(K+3)-n_1,\, 2u(K+3)-n_2}^{[K]}$. For $u > 1$, the printed second coordinate $2(K+3) - n_2$ can even fail to be a positive integer.
- **Formalization**: Formalize the reflection with second subscript $2u(K+3) - n_2$ (`C2AffineRootSystem.lean`).
- **Formal counterexample**: `erratum_prop_2_1_missing_u_factor` (`ErrataCounterexamples.lean`) exhibits $u = 3$, $K = -7/3$, $(n_1, n_2) = (1, 2)$, where $\Lambda_{1,2}^{[-7/3]} \in P_{-7/3}^+(S_{(3)}^\vee)$ while $2(K+3) - n_2 = -2/3 \notin \mathbb{Z}_{>0}$.

---

### 3. Time-Variable Doubling ($t \mapsto 2t$) in Propositions 3.1(2) and 3.3(2)

- **Location**: Proposition 3.1(2) (`C2admissible.tex`, L1279–L1355) and Proposition 3.3(2) (`C2admissible.tex`, L1511–L1560).
- **Printed statement**: Evaluates the extended theta factors at $(\tau, z_1, 2t)$ and $(\tau, z_2, 2t)$, doubling the $t$-dependence of the numerator $A_{\Lambda}$ (and correspondingly of the character $\mathrm{ch} L(\Lambda)$), and asserts Kac slash covariance under $ST^2S$ with the $C_2$ quadratic form $Q(z_1, z_2) = z_1^2 + z_2^2$.
- **Note**: Replacing $t$ by $2t$ multiplies the exponential anomaly under $t \mapsto t - \frac{c Q(z)}{2(c\tau + d)}$ by $2$, breaking covariance under $Q(z_1, z_2) = z_1^2 + z_2^2$.
- **Formalization**: Define the canonical covariant numerator `c2WeylNumerator` without doubling $t$ (carrying $e^{2\pi i (K+3) t}$, weight $\ell = 2$) and the canonical covariant character `c2AdmissibleChar = c2WeylNumerator / c2WeylDenominator` (carrying $e^{2\pi i K t}$, weight $\ell = 0$), which satisfy Propositions 3.1(2) and 3.3(2)–(3) verbatim under $Q(z_1, z_2) = z_1^2 + z_2^2$ (`AdmissibleNumerator.lean`, `AdmissibleCharacter.lean`).
- **Formal counterexamples**: `erratum_prop_3_1_time_doubling` and `erratum_prop_3_3_time_doubling` (`ErrataCounterexamples.lean`) refute the printed $ST^2S$-transformation for the time-doubled numerator and character at $K = -1$, $(n_1, n_2) = (1, 2)$, and $(\tau_0, z_0, 0)$ with $\tau_0 = (ST^2S)^{-1}\cdot i$.

---

### 4. Overall Minus Sign in the Weyl Denominator Formula of Proposition 3.2(1)

- **Location**: Proposition 3.2(1), eq. (3.9) (`C2admissible.tex`, L1374–L1388; proof at L1461).
- **Printed statement**: States $R(\tau, z_1, z_2, t) = \frac{e^{6\pi i t}}{\eta(\tau)^2}\vartheta_{11}(\tau, z_1)\vartheta_{11}(\tau, z_2)\vartheta_{11}(\tau, z_1 - z_2)\vartheta_{11}(\tau, z_1 + z_2)$.
- **Note**: In the paper's Cartan coordinates $h = 2\pi i(-\tau \Lambda_0 + z_1 \alpha_1 + z_2(\alpha_1 + \alpha_2) + t\delta)$ (`C2admissible.tex`, L819–L836), the pairings $(\alpha_2 \mid \alpha_1) = -1$ and $(\alpha_2 \mid \alpha_1 + \alpha_2) = 1$ give $e^{\alpha_2(h)} = e^{2\pi i(z_2 - z_1)}$, yielding the factor $\vartheta_{11}(\tau, z_2 - z_1) = -\vartheta_{11}(\tau, z_1 - z_2)$. Replacing $\vartheta_{11}(\tau, z_2 - z_1)$ by $\vartheta_{11}(\tau, z_1 - z_2)$ in the proof (L1461) drops a minus sign.
- **Formalization**: Formalize the exact denominator identity with the factor $\vartheta_{11}(\tau, z_2 - z_1) = -\vartheta_{11}(\tau, z_1 - z_2)$ (`AdmissibleNumerator.lean`). Because $R$ enters both sides of modular transformations homogeneously, Proposition 3.2(2) is unaffected.
- **Formal counterexample**: `erratum_prop_3_2_denominator_sign` (`ErrataCounterexamples.lean`) evaluates the Weyl–Kac denominator at $(\tau, z_1, z_2, t) = (i, 1/4, 1/2, 0)$ and proves it is nonzero and equals the negative of the printed formula.

---

### 5. Quadratic Form / $t$-Prefactor Mismatch in Section 4 (Lemma 4.1) and Proposition 5.4

- **Location**: Section 4 (Lemma 4.1, `C2admissible.tex`, L1672–L1736) and Proposition 5.4 (`C2admissible.tex`, L3596–L3650).
- **Printed statement**: Endows the QHR denominator $\overset{w}{R}{}^{(\pm, *)}$ with the $t$-prefactor $e^{\frac{\pi i t}{2}(\ell + \dim \mathfrak{g}^f)}$ (for minimal $C_2$, $e^{4\pi i t}$) and asserts slash covariance under the standard inner-product quadratic form $Q(H) = |H|^2$ (for minimal $C_2$, $Q(z\alpha_2) = 2z^2$). Additionally, the printed square root $\prod_{\alpha \in \Delta_{1/2}} \vartheta(\tau, \alpha(H))^{1/2}$ requires choosing a canonical half-subset of $\Delta_{1/2}$.
- **Note**: The theta product in $\overset{w}{R}{}^{(\pm, *)}$ has quadratic anomaly $Q_w(H) = \sum_{\alpha \in \Delta_0^+} \alpha(H)^2 + \frac{1}{2}\sum_{\alpha \in \Delta_{1/2}} \alpha(H)^2$. Exact Kac slash covariance holds when the $t$-prefactor matches $Q$ via the relation $\text{coeff}(t) \cdot Q(H) = 2\pi i \cdot 2 Q_w(H)$. For minimal $C_2$, $Q_w(z\alpha_2) = 5z^2$, so the printed prefactor $e^{4\pi i t}$ transforms covariantly under $Q(z) = \frac{5}{2}z^2$, whereas covariance under the exact $C_2$ norm $Q(z\alpha_2) = 2z^2$ requires the prefactor $e^{5\pi i t}$.
- **Formalization**: Formalize Lemma 4.1 using a balanced half-root partition $S_{1/2} \subset \Delta_{1/2}$ (from `PaperLib.Algebra.Lie.Sl2Grading`) with the exact covariance quadratic form $Q = \frac{4}{\ell + \dim\mathfrak{g}^f} Q_w$, and formalize the $C_2$-covariant minimal QHR denominator with $e^{5\pi i t}$ under $Q(z) = 2z^2$ (`GeneralQHRDenominator.lean`).
- **Formal counterexample**: `erratum_prop_5_4_printed_t_factor` (`ErrataCounterexamples.lean`) shows that the printed minimal QHR denominator with $e^{4\pi i t}$ fails Proposition 5.4's $ST^2S$-transformation under $Q(z) = 2z^2$.

---

### 6. Missing Leading Minus Sign in Proposition 5.1(1)

- **Location**: Proposition 5.1(1) (`C2admissible.tex`, L2139–L2148; proof at L2325).
- **Printed statement**: States $\bigl[\overset{w}{R}{}^{(+)} \cdot \overset{w}{\mathrm{ch}}{}^{(+)}_{H(\Lambda_{n_1,n_2}^{[K]})}\bigr](\tau, z\alpha_2, t) = \bigl[\widetilde{\theta}_{n_1+K+3, 2(K+3)} - \widetilde{\theta}_{-n_1+K+3, 2(K+3)}\bigr] \bigl[\widetilde{\theta}_{n_2-K-3, 2(K+3)} - \widetilde{\theta}_{-n_2-K-3, 2(K+3)}\bigr]$ without a leading minus sign.
- **Note**: The proof itself (L2325) correctly derives a leading minus sign, which was dropped when transcribing the statement.
- **Formalization**: Include the leading minus sign in `c2MinQHRNumPlus_eq_extendedKacTheta` and `c2MinPrintedQHRNumPlus_eq_extendedKacTheta` (`MinimalQHRNumerator.lean`).
- **Formal counterexample**: `erratum_prop_5_1_missing_minus_sign` (`ErrataCounterexamplesQHR.lean`) verifies at $K = -1$, $(n_1, n_2) = (1, 2)$, $(\tau, z, t) = (i, 0, 0)$ that the `+`-numerator is nonzero and differs in sign from the printed product.

---

### 7. Sign, Parity, Odd-$K$, and Label Discrepancies in Proposition 5.2

- **Location**: Proposition 5.2(1)–(2) (`C2admissible.tex`, L2391–L2627).
- **Discrepancies**:
  1. **Overall sign**: Relative to the paper's defining QHR numerator equations, both parts (1) and (2) omit an overall minus sign.
  2. **Missing parity condition in (2)**: Part (2) holds only when $n_1$ is odd and $n_2$ is even (matching the parity used in Proposition 5.3); for general $(n_1, n_2) \in P_K^+(S_{(1)}^\vee)$ with opposite parity, the identity fails even after correcting the overall sign.
  3. **Missing odd-$K$ condition in (2)(ii)–(iii)**: The reflected formulas carry the factor $(-1)^{K+3}$, which equals $+1$ only when $K$ is odd; at even integer levels $K$, the printed sign is reversed.
  4. **Misprinted `(+)` label on LHS of (2)(iii)–(iv)**: Lines L2573–L2575 (Proposition 5.2(2)(iii)) and L2600–L2602 (Proposition 5.2(2)(iv)) print $\overset{w}{R}{}^{(+)} \cdot \overset{w}{\mathrm{ch}}{}^{(+)}$ where the derivation and right-hand sides correspond to the `(-)` sector (line L2591 also prints `2(m+3)` for `2(K+3)`).
- **Formalization**: Formalize all eight identities in `MinimalQHRNumerator.lean` with exact signs, the explicit parity condition `(Odd n₁, Even n₂)`, the explicit factor $(-1)^{K+3}$, and the `(-)` sector on (2)(iii)–(iv).
- **Formal counterexamples**: `erratum_prop_5_2_overall_sign`, `erratum_prop_5_2_missing_parity`, `erratum_prop_5_2_missing_odd_K`, and `erratum_prop_5_2_misprinted_plus_lhs` (`ErrataCounterexamplesQHR.lean`).

---

### 8. Odd-$K$ Restriction, Sign discrepancy in $(n_1, k_1)$ Factor, and $t$-Factor Normalization in Propositions 5.3 and 5.5

- **Location**: Proposition 5.3 (`C2admissible.tex`, L3020–L3096, specifically L3063) and Proposition 5.5 (`C2admissible.tex`, L3652–L3777, specifically L3747).
- **Discrepancies**:
  1. **Missing odd-$K$ hypothesis**: The $T$- and $ST^2S$-transformation formulas in Propositions 5.3 and 5.5 require $K$ to be an odd integer ($K \in 2\mathbb{Z} + 1$, $K \ge -1$). At even integer levels such as $K = 0$, the $T$-transformation of the `+`-numerator acquires an extra factor $i$ rather than $\pm 1$.
  2. **Sign discrepancy in (1)(ii) and (2)(ii)**: Both Proposition 5.3(1)(ii) (L3063) and Proposition 5.5(2)(ii) (L3747) print
     $$\bigl(e^{-\frac{\pi i(n_1 + k_1)^2}{8(K+3)}} + e^{-\frac{\pi i(n_1 - k_1)^2}{8(K+3)}}\bigr)$$
     with a `+` sign; the correct factor from the `(-)`-sector odd-index $ST^2S$ transform is a `-` sign:
     $$\bigl(e^{-\frac{\pi i(n_1 + k_1)^2}{8(K+3)}} - e^{-\frac{\pi i(n_1 - k_1)^2}{8(K+3)}}\bigr).$$
  3. **Inconsistent $t$-factor on printed minimal QHR characters**: Combining the printed $t$-doubled numerator ($e^{4\pi i (K+3) t}$) with the printed denominator ($e^{4\pi i t}$) yields a character carrying $e^{4\pi i (K+2) t}$, for which there exists no $K$-independent quadratic form $Q(z)$ making Proposition 5.5(2)(i) hold simultaneously across distinct odd levels (e.g. $K = -1$ and $K = 1$).
- **Formalization**: Formalize Propositions 5.3 and 5.5 with `Odd K`, the corrected `-` sign in the $(n_1, k_1)$ factor of the `(-)`-sector $ST^2S$ formula, and the canonical $C_2$-covariant normalization (numerator $e^{2\pi i (K+3) t}$, denominator $e^{5\pi i t}$, character $e^{2\pi i (K + 1/2) t}$, quadratic form $Q(z) = 2z^2$), under which the span of the minimal QHR characters is strictly $\Gamma_0(2)$-invariant (`MinimalQHRNumerator.lean`, `MinimalQHR.lean`).
- **Formal counterexamples**: `erratum_prop_5_3_missing_odd_K`, `erratum_prop_5_3_and_5_5_minus_sign_error`, and `erratum_prop_5_5_no_K_indep_Q` (`ErrataCounterexamplesQHR.lean`).

## Source & Attribution

- **Title**: *A note on modular properties of non-principal and non-coprincipal admissible $C^{(1)}_2$-modules of integer level*
- **Author(s)**: Minoru Wakimoto
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2512.10556 (`arXiv:2512.10556`); arXiv math.RT (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*Formalized version*: `arXiv:2512.10556v1` (submitted 2025-12-11, single version, `C2admissible.tex`).

## Canonical Carriers & Reusable `PaperLib` Foundations

All paper statements are formalized directly on canonical upstream types (`UpperHalfPlane`, `SL(2, ℤ)`, `CongruenceSubgroup.Gamma0 2`, `ModularForm.eta`, `LieAlgebra.Symplectic.sp (Fin 2) ℂ`, `IsSl2Triple`, `LieAlgebra.IsKilling.rootSystem`) together with four general, paper-independent `PaperLib` leaf modules:

| `PaperLib` Module | Mathematical Content |
| --- | --- |
| `PaperLib.Algebra.Lie.Sl2Grading` | Half-integer $\mathrm{ad}(x)$-grading, $\mathfrak{g}^f$-centralizer dimension formula, and balanced half-root partitions for $\mathfrak{sl}_2$-triples in simple Lie algebras |
| `PaperLib.NumberTheory.Modular.Gamma0TwoGenerators` | Explicit generator presentation $\Gamma_0(2) = \langle T, ST^2S \rangle$ and induction principle on `CongruenceSubgroup.Gamma0 2` |
| `PaperLib.NumberTheory.ModularForms.KacTheta.Basic` | Kac slash operator `ModularForm.kacSlash`, extended Dedekind eta `extendedEta`, Kac theta functions `kacTheta`/`extendedKacTheta`, Mumford theta functions `mumfordTheta`/`extendedMumfordTheta`, and quadratic Gauss sums `kacGaussSum` |
| `PaperLib.NumberTheory.ModularForms.KacTheta.Transform` | $S$-, $T$-, and $ST^2S$-transformation laws for `extendedEta`, `extendedKacTheta`, and `extendedMumfordTheta`, plus even-level Gauss-sum evaluation |

## Paper Module Guide (`namespace Papers.arxiv_2512_10556`)

| Module | Paper Coverage | Headline Declarations |
| --- | --- | --- |
| `C2AffineRootSystem` | Section 2: Lemma 2.1, Prop 2.1 | `admissibleWeight`, `admissibleWeightSet`, `admissibleWeight_add_ρ`, `prop_admissibleWeightSet_symm` |
| `C2SymplecticSl2` | Minimal $\mathfrak{sl}_2$-triple in $\mathfrak{sp}_4(\mathbb{C})$ | `sp4MinTriple`, `sp4Min_finrank_centralizer`, `sp4Min_balanced_halfRoots` |
| `AdmissibleNumerator` | Section 2.2 & 3: Lemma 2.2, Props 3.1(1), 3.2(1), 3.3(1) | `c2WeylNumerator_eq_kacTheta`, `c2WeylDenominator_eq_extendedMumfordTheta`, `c2WeylDenominator_ne_zero_witness` |
| `AdmissibleCharacter` | Section 3: Props 3.1(2), 3.2(2), 3.3(2)–(3), Main Theorem 1 | `c2AdmissibleChar_kacSlash_T`, `c2AdmissibleChar_kacSlash_ST2S`, `c2AdmissibleCharSpan_gamma0Two_invariant` |
| `GeneralQHRDenominator` | Section 4 & 5.2: Lemma 4.1, Prop 5.4 | `qhrDenomPlus_kacSlash_S`, `qhrDenomPlus_kacSlash_T`, `c2MinQHRDenomPlus_kacSlash_ST2S`, `c2MinQHRDenomMinus_kacSlash_ST2S` |
| `FunctionsF` | Section 5.1: Lemmas 5.1–5.2, Remarks 5.1–5.2, 5.4–5.6 | `funcF`, `funcF_kacSlash_ST2S`, `funcComboEvenPlus`, `funcComboOddPlus`, `funcCombo*_kacSlash_ST2S` |
| `MinimalQHRNumerator` | Section 5.2: Props 5.1–5.3, Remark 5.3 | `c2MinQHRNumPlus_eq_extendedKacTheta`, `four_mul_c2MinQHRNum*_eq`, `c2MinQHRNum*_kacSlash_ST2S`, `c2MinQHRNum*_kacSlash_T` |
| `MinimalQHR` | Section 5.2: Prop 5.5, Main Theorem 2 | `c2MinQHRChar*_kacSlash_ST2S`, `c2MinQHRChar*_kacSlash_T`, `c2MinQHRCharSpan_gamma0Two_invariant`, `c2MinQHR_nonvacuity_witness` |
| `ErrataCounterexamples` | Formalization notes 1–5 counterexamples | `erratum_lemma_2_1_missing_normalization`, `erratum_prop_2_1_missing_u_factor`, `erratum_prop_3_1_time_doubling`, `erratum_prop_3_2_denominator_sign`, `erratum_prop_3_3_time_doubling`, `erratum_prop_5_4_printed_t_factor` |
| `ErrataCounterexamplesQHR` | Formalization notes 6–8 counterexamples | `erratum_prop_5_1_missing_minus_sign`, `erratum_prop_5_2_*`, `erratum_prop_5_3_missing_odd_K`, `erratum_prop_5_3_and_5_5_minus_sign_error`, `erratum_prop_5_5_no_K_indep_Q` |

## Scope & Formalization Notes

The paper's statements contain eight sign, normalization, parity, and missing-hypothesis discrepancies (including a `t ↦ 2t` rescaling in Sections 3 and 5.2 that breaks $K$-independent Kac slash covariance, an omitted `K odd` restriction in Propositions 5.2, 5.3, and 5.5, and a `+`/`-` sign typo in Propositions 5.3(1)(ii) and 5.5(2)(ii)). In every case, we formalize the repaired, mathematically sound statements under the exact canonical $C_2$ bilinear form and prove concrete counterexamples to the unamended printed formulas on genuine canonical carriers. Full details with exact TeX line citations appear in [Formalization Notes](#formalization-notes).
